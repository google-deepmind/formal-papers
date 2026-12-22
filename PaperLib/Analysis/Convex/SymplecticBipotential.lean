/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.BipotentialDuality
public import Mathlib.Analysis.SpecialFunctions.Exp
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith

/-!
# Symplectic Subdifferentials, Symplectic Fenchel Polars, and Minimal Symplectic Bipotentials

On a real symplectic vector space `(V, ω)`, contracting in the first slot of `ω` identifies
vectors with linear functionals via `ωᵀ(z, z') = ω(z', z)`. Using `TauCeti.subdifferential` and
`TauCeti.fenchelConjugate` for `ω.toBilinForm.flip`, this file develops symplectic subdifferentials,
symplectic Fenchel polars, and minimal symplectic bipotentials.

## Main definitions

* `PaperLib.Bipotential.symplecticSubdifferential`: the symplectic subdifferential
  `X_ω f(z) = {z' | f z ≠ ⊥ ∧ f z ≠ ⊤ ∧ ∀ z'', f z + ω z' z'' ≤ f (z + z'')}`.
* `PaperLib.Bipotential.symplecticPolar`: the symplectic Fenchel polar
  `f^{*ω}(z') = ⨆ z, (ω z' z - f z)`.
* `PaperLib.Bipotential.maxSymplecticLikelihood`: the maximal symplectic likelihood
  `π_max(z', z'') = exp(min 0 (ω z' z''))`.
* `PaperLib.Bipotential.minimalSymplecticBipotential`: the minimal symplectic bipotential
  `b_min(z', z'') = max 0 (ω z' z'')`.

## Main results

* `PaperLib.Bipotential.sub_le_symplecticPolar`, `PaperLib.Bipotential.le_add_symplecticPolar`,
  `PaperLib.Bipotential.mem_symplecticSubdifferential_iff_add_symplecticPolar_eq`: symplectic
  Fenchel–Young duality and subdifferential characterization.
* `PaperLib.Bipotential.symplecticPolar_symplecticPolar_eq_biconjugate_neg`,
  `PaperLib.Bipotential.symplecticPolar_symplecticPolar_le_neg`,
  `PaperLib.Bipotential.symplecticPolar_symplecticPolar_eq_neg`: antisymmetry of `ω` shifts the
  double symplectic polar to `f⋆⋆(-z)`.
* `PaperLib.Bipotential.hamiltonianVectorField_mem_symplecticSubdifferential` and
  `PaperLib.Bipotential.mem_symplecticSubdifferential_coe_iff_eq_hamiltonianVectorField`: on a
  finite-dimensional real normed space, the symplectic subdifferential of a differentiable convex
  function is the singleton `{ω.hamiltonianVectorField f z}`.
* `PaperLib.Bipotential.maxSymplecticLikelihood_eq_one_iff`,
  `PaperLib.Bipotential.isLikelihoodPair_maxSymplecticLikelihood`,
  `PaperLib.Bipotential.isBipotential_minimalSymplecticBipotential`, and
  `PaperLib.Bipotential.tempered_bipotential_tfae`: minimality and the three-way temperedness
  equivalence for symplectic bipotentials.

## References

* G. de Saxcé and Z.-Q. Feng, *The bipotential method: A constructive approach to design the
  complete contact law with friction and improved numerical algorithms*, Mathematical and Computer
  Modelling (1998), DOI: 10.1016/s0895-7177(98)00119-8.
* M. Buliga and G. de Saxcé, *Existence and Construction of Bipotentials for Graphs of Multivalued
  Laws*, Journal of Convex Analysis (2008), DOI: 10.68381/jca15007.
* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer (1998),
  DOI: 10.1007/978-3-642-02431-3.
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, Oxford University Press (2017),
  DOI: 10.1093/oso/9780198794899.001.0001.
* Marius Buliga, *Dissipation and the information content of the deviation from hamiltonian
  dynamics*, arXiv:2304.14158 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.Bipotential

open TauCeti

section SubdifferentialAndPolar

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The *symplectic subdifferential* of `f : V → EReal` at `z` with respect to `ω`:
`z' ∈ X_ω f(z)` iff `f z` is finite and `f z + ω z' z'' ≤ f (z + z'')` for all `z''`. -/
def symplecticSubdifferential (ω : SymplecticForm V) (f : V → EReal) (z : V) : Set V :=
  subdifferential ω.toBilinForm.flip f z

/-- Defining formula for `symplecticSubdifferential`. -/
theorem symplecticSubdifferential_def (ω : SymplecticForm V) (f : V → EReal) (z : V) :
    symplecticSubdifferential ω f z = subdifferential ω.toBilinForm.flip f z :=
  (rfl)

/-- Membership in `symplecticSubdifferential` expressed via increments `z + z''`. -/
theorem mem_symplecticSubdifferential_iff (ω : SymplecticForm V) {f : V → EReal} {z z' : V} :
    z' ∈ symplecticSubdifferential ω f z ↔
      f z ≠ ⊥ ∧ f z ≠ ⊤ ∧ ∀ z'', f z + (ω z' z'' : EReal) ≤ f (z + z'') := by
  rw [symplecticSubdifferential_def, mem_subdifferential_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h z''
    simpa [LinearMap.flip_apply] using h (z + z'')
  · intro h x'
    simpa [LinearMap.flip_apply] using h (x' - z)

/-- For a real-valued function `f : V → ℝ`, membership in `symplecticSubdifferential` is the
increment inequality `f z + ω z' z'' ≤ f (z + z'')`. -/
theorem mem_symplecticSubdifferential_coe_iff (ω : SymplecticForm V) (f : V → ℝ) {z z' : V} :
    z' ∈ symplecticSubdifferential ω (fun x ↦ (f x : EReal)) z ↔
      ∀ z'', f z + ω z' z'' ≤ f (z + z'') := by
  simp only [mem_symplecticSubdifferential_iff, ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top,
    not_false_eq_true, true_and, ← EReal.coe_add, EReal.coe_le_coe_iff]

/-- The *symplectic Fenchel polar* (symplectic Fenchel transform) of `f : V → EReal` with respect
to `ω`: `f^{*ω}(z') = ⨆ z, (ω z' z - f z)`. -/
def symplecticPolar (ω : SymplecticForm V) (f : V → EReal) (z' : V) : EReal :=
  fenchelConjugate ω.toBilinForm.flip f z'

/-- Defining formula for `symplecticPolar`. -/
theorem symplecticPolar_def (ω : SymplecticForm V) (f : V → EReal) (z' : V) :
    symplecticPolar ω f z' = fenchelConjugate ω.toBilinForm.flip f z' :=
  (rfl)

/-- Supremum evaluation formula for `symplecticPolar`. -/
theorem symplecticPolar_apply (ω : SymplecticForm V) (f : V → EReal) (z' : V) :
    symplecticPolar ω f z' = ⨆ z, ((ω z' z : EReal) - f z) := by
  rw [symplecticPolar_def, fenchelConjugate_apply]
  rfl

/-- Symplectic Fenchel–Young inequality in subtraction form. -/
theorem sub_le_symplecticPolar (ω : SymplecticForm V) (f : V → EReal) (z z' : V) :
    (ω z' z : EReal) - f z ≤ symplecticPolar ω f z' :=
  sub_le_fenchelConjugate ω.toBilinForm.flip f z z'

/-- Symplectic Fenchel–Young inequality in additive form. -/
theorem le_add_symplecticPolar (ω : SymplecticForm V) {f : V → EReal} {z z' : V}
    (hz : f z ≠ ⊥) (hz' : symplecticPolar ω f z' ≠ ⊥) :
    (ω z' z : EReal) ≤ f z + symplecticPolar ω f z' :=
  le_add_fenchelConjugate ω.toBilinForm.flip hz hz'

/-- Symplectic Fenchel–Young equality characterization of `symplecticSubdifferential`. -/
theorem mem_symplecticSubdifferential_iff_add_symplecticPolar_eq (ω : SymplecticForm V)
    {f : V → EReal} {z z' : V} :
    z' ∈ symplecticSubdifferential ω f z ↔ f z + symplecticPolar ω f z' = (ω z' z : EReal) := by
  simpa [symplecticSubdifferential_def, symplecticPolar_def, LinearMap.flip_apply] using
    mem_subdifferential_iff_add_fenchelConjugate_eq ω.toBilinForm.flip (f := f) (x := z) (y := z')

/-- The real epigraph of `symplecticPolar ω f` is convex. -/
theorem convex_epigraph_symplecticPolar (ω : SymplecticForm V) (f : V → EReal) :
    Convex ℝ {p : V × ℝ | symplecticPolar ω f p.1 ≤ (p.2 : EReal)} :=
  convex_epigraph_fenchelConjugate ω.toBilinForm.flip f

/-- The symplectic Fenchel polar is lower semicontinuous whenever each linear functional
`z' ↦ ω z' z` is continuous. -/
theorem lowerSemicontinuous_symplecticPolar [TopologicalSpace V] (ω : SymplecticForm V)
    (hω : ∀ z, Continuous fun z' ↦ ω z' z) (f : V → EReal) :
    LowerSemicontinuous (symplecticPolar ω f) :=
  lowerSemicontinuous_fenchelConjugate ω.toBilinForm.flip hω f

/-- **Antisymmetric double-polar identity.** Because `ω` is alternating (`ω z z' = ω z' (-z)`),
applying `symplecticPolar` twice yields the Fenchel biconjugate evaluated at `-z`. -/
theorem symplecticPolar_symplecticPolar_eq_biconjugate_neg (ω : SymplecticForm V)
    (f : V → EReal) (z : V) :
    symplecticPolar ω (symplecticPolar ω f) z =
      fenchelConjugate ω.toBilinForm (fenchelConjugate ω.toBilinForm.flip f) (-z) := by
  rw [symplecticPolar_apply, fenchelConjugate_apply]
  refine iSup_congr fun z' ↦ ?_
  rw [symplecticPolar_def]
  have hflip : ω z z' = ω.toBilinForm z' (-z) := by
    change ω.toBilinForm z z' = (ω.toBilinForm z') (-z)
    rw [map_neg]
    exact (ω.neg_eq z' z).symm
  change ((ω z z' : EReal) - fenchelConjugate ω.toBilinForm.flip f z') = _
  rw [hflip]

/-- The double symplectic polar lies below `f (-z)`: `(f^{*ω})^{*ω}(z) ≤ f(-z)`. -/
theorem symplecticPolar_symplecticPolar_le_neg (ω : SymplecticForm V) (f : V → EReal) (z : V) :
    symplecticPolar ω (symplecticPolar ω f) z ≤ f (-z) := by
  rw [symplecticPolar_symplecticPolar_eq_biconjugate_neg]
  exact fenchelConjugate_flip_fenchelConjugate_le ω.toBilinForm.flip f (-z)

/-- Symplectic Fenchel–Moreau theorem: when `ω` represents every continuous linear functional on
a locally convex space `V` and `f` is convex, lower semicontinuous, and never `⊥`, then
`(f^{*ω})^{*ω}(z) = f(-z)`. -/
theorem symplecticPolar_symplecticPolar_eq_neg [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] (ω : SymplecticForm V)
    (hωRep : ∀ ℓ : V →L[ℝ] ℝ, ∃ z', ∀ z, ω z' z = ℓ z) {f : V → EReal}
    (hf_conv : Convex ℝ {p : V × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hf_lsc : LowerSemicontinuous f) (hf_bot : ∀ z, f z ≠ ⊥) (z : V) :
    symplecticPolar ω (symplecticPolar ω f) z = f (-z) := by
  rw [symplecticPolar_symplecticPolar_eq_biconjugate_neg]
  have hbic := fenchelConjugate_flip_fenchelConjugate_eq (B := ω.toBilinForm.flip)
    (fun ℓ ↦ hωRep ℓ) hf_conv hf_lsc hf_bot
  exact congrFun hbic (-z)

end SubdifferentialAndPolar

section NormedConvex

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma tendsto_directional_slope {f : V → ℝ} {z : V} (hf : DifferentiableAt ℝ f z)
    (w : V) :
    Filter.Tendsto (fun t : ℝ ↦ (f (z + t • w) - f z) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (fderiv ℝ f z w)) := by
  have hline : HasDerivAt (fun t : ℝ ↦ z + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
  have hf' : HasFDerivAt f (fderiv ℝ f z) (z + (0 : ℝ) • w) := by
    simpa using hf.hasFDerivAt
  have hderiv : HasDerivAt (fun t : ℝ ↦ f (z + t • w)) (fderiv ℝ f z w) 0 :=
    hf'.comp_hasDerivAt 0 hline
  have hlim := (hasDerivAt_iff_tendsto_slope.1 hderiv).mono_left
    (nhdsWithin_mono 0 (fun (t : ℝ) (ht : t ∈ Set.Ioi 0) ↦ ne_of_gt (Set.mem_Ioi.1 ht)))
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  simp [slope_def_field, div_eq_inv_mul]

private lemma fderiv_le_sub_of_convexOn {f : V → ℝ} (hf : ConvexOn ℝ Set.univ f) {z : V}
    (hd : DifferentiableAt ℝ f z) (w : V) :
    fderiv ℝ f z w ≤ f (z + w) - f z := by
  have hslope : ∀ t : ℝ, 0 < t → t ≤ 1 →
      (f (z + t • w) - f z) / t ≤ f (z + w) - f z := by
    intro t ht0 ht1
    have hcomb := hf.2 (Set.mem_univ z) (Set.mem_univ (z + w)) (sub_nonneg.2 ht1) ht0.le
      (sub_add_cancel 1 t)
    have hpt : (1 - t) • z + t • (z + w) = z + t • w := by
      rw [smul_add, sub_smul, one_smul]
      abel
    rw [hpt, smul_eq_mul, smul_eq_mul] at hcomb
    rw [div_le_iff₀ ht0]
    linarith
  refine le_of_tendsto (tendsto_directional_slope hd w) ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
  exact hslope t ht.1 ht.2.le

end NormedConvex

section FiniteDimensional

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- On a finite-dimensional real normed space, the Hamiltonian vector field of a differentiable
convex function `f : V → ℝ` lies in its symplectic subdifferential `X_ω f(z)`. -/
theorem hamiltonianVectorField_mem_symplecticSubdifferential (ω : SymplecticForm V) {f : V → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) {z : V} (hf_diff : DifferentiableAt ℝ f z) :
    ω.hamiltonianVectorField f z ∈ symplecticSubdifferential ω (fun x ↦ (f x : EReal)) z := by
  rw [mem_symplecticSubdifferential_coe_iff]
  intro w
  rw [ω.apply_hamiltonianVectorField]
  linarith [fderiv_le_sub_of_convexOn hf_conv hf_diff w]

/-- On a finite-dimensional real normed space, the symplectic subdifferential of a differentiable
convex function `f : V → ℝ` at `z` is the singleton `{ω.hamiltonianVectorField f z}`. -/
theorem mem_symplecticSubdifferential_coe_iff_eq_hamiltonianVectorField (ω : SymplecticForm V)
    {f : V → ℝ} (hf_conv : ConvexOn ℝ Set.univ f) {z : V} (hf_diff : DifferentiableAt ℝ f z)
    {z' : V} :
    z' ∈ symplecticSubdifferential ω (fun x ↦ (f x : EReal)) z ↔
      z' = ω.hamiltonianVectorField f z := by
  refine ⟨fun hz' ↦ ?_, fun h ↦ h ▸
    hamiltonianVectorField_mem_symplecticSubdifferential ω hf_conv hf_diff⟩
  rw [mem_symplecticSubdifferential_coe_iff] at hz'
  rw [ω.eq_hamiltonianVectorField_iff]
  intro u
  have hle : ∀ w : V, ω z' w ≤ fderiv ℝ f z w := by
    intro w
    have hquot : ∀ t : ℝ, 0 < t → ω z' w ≤ (f (z + t • w) - f z) / t := by
      intro t ht
      have hinc : f z + t * ω z' w ≤ f (z + t • w) := by
        simpa only [LinearMap.map_smul, smul_eq_mul] using hz' (t • w)
      rw [le_div_iff₀ ht]
      linarith
    exact ge_of_tendsto (tendsto_directional_slope hf_diff w)
      (Filter.eventually_of_mem self_mem_nhdsWithin hquot)
  have h1 := hle u
  have h2 := hle (-u)
  have hneg : ω z' (-u) = -ω z' u := (ω.toBilinForm z').map_neg u
  rw [hneg, map_neg] at h2
  linarith

end FiniteDimensional

/-! ### Maximal symplectic likelihood and minimal symplectic bipotential -/

section MinimalSymplectic

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The *maximal symplectic likelihood* `π_max(z', z'') = exp(min 0 (ω z' z''))`. -/
def maxSymplecticLikelihood (ω : SymplecticForm V) (z' z'' : V) : ℝ :=
  Real.exp (min 0 (ω z' z''))

/-- Defining formula for `maxSymplecticLikelihood`. -/
theorem maxSymplecticLikelihood_def (ω : SymplecticForm V) (z' z'' : V) :
    maxSymplecticLikelihood ω z' z'' = Real.exp (min 0 (ω z' z'')) :=
  (rfl)

/-- The maximal symplectic likelihood is strictly positive. -/
theorem maxSymplecticLikelihood_pos (ω : SymplecticForm V) (z' z'' : V) :
    0 < maxSymplecticLikelihood ω z' z'' :=
  Real.exp_pos _

/-- The maximal symplectic likelihood is at most `1`. -/
theorem maxSymplecticLikelihood_le_one (ω : SymplecticForm V) (z' z'' : V) :
    maxSymplecticLikelihood ω z' z'' ≤ 1 :=
  Real.exp_le_one_iff.2 (min_le_left 0 _)

/-- The maximal symplectic likelihood takes values in `[0, 1]`. -/
theorem maxSymplecticLikelihood_mem_Icc (ω : SymplecticForm V) (z' z'' : V) :
    maxSymplecticLikelihood ω z' z'' ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(maxSymplecticLikelihood_pos ω z' z'').le, maxSymplecticLikelihood_le_one ω z' z''⟩

/-- The maximal symplectic likelihood equals `1` if and only if `0 ≤ ω z' z''`. -/
@[simp, grind =]
theorem maxSymplecticLikelihood_eq_one_iff (ω : SymplecticForm V) (z' z'' : V) :
    maxSymplecticLikelihood ω z' z'' = 1 ↔ 0 ≤ ω z' z'' := by
  rw [maxSymplecticLikelihood_def, Real.exp_eq_one_iff, min_eq_left_iff]

/-- Collinear vectors `(z', c • z')` have maximal symplectic likelihood `1`. -/
theorem maxSymplecticLikelihood_smul_right (ω : SymplecticForm V) (z' : V) (c : ℝ) :
    maxSymplecticLikelihood ω z' (c • z') = 1 := by
  rw [maxSymplecticLikelihood_eq_one_iff]
  change 0 ≤ ω.toBilinForm z' (c • z')
  have h0 : ω.toBilinForm z' z' = 0 := ω.self_eq_zero z'
  rw [map_smul, smul_eq_mul, h0, mul_zero]

/-- Collinear vectors `(c • z'', z'')` have maximal symplectic likelihood `1`. -/
theorem maxSymplecticLikelihood_smul_left (ω : SymplecticForm V) (z'' : V) (c : ℝ) :
    maxSymplecticLikelihood ω (c • z'') z'' = 1 := by
  rw [maxSymplecticLikelihood_eq_one_iff]
  change 0 ≤ ω.toBilinForm (c • z'') z''
  have h0 : ω.toBilinForm z'' z'' = 0 := ω.self_eq_zero z''
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, h0, mul_zero]

/-- The *minimal symplectic bipotential* `b_min(z', z'') = max 0 (ω z' z'')`. -/
def minimalSymplecticBipotential (ω : SymplecticForm V) (z' z'' : V) : ℝ :=
  max 0 (ω z' z'')

/-- Defining formula for `minimalSymplecticBipotential`. -/
theorem minimalSymplecticBipotential_def (ω : SymplecticForm V) (z' z'' : V) :
    minimalSymplecticBipotential ω z' z'' = max 0 (ω z' z'') :=
  (rfl)

/-- The minimal symplectic bipotential is nonnegative. -/
theorem minimalSymplecticBipotential_nonneg (ω : SymplecticForm V) (z' z'' : V) :
    0 ≤ minimalSymplecticBipotential ω z' z'' :=
  le_max_left 0 _

/-- The minimal symplectic bipotential bounds the symplectic pairing from above. -/
theorem apply_le_minimalSymplecticBipotential (ω : SymplecticForm V) (z' z'' : V) :
    ω z' z'' ≤ minimalSymplecticBipotential ω z' z'' :=
  le_max_right 0 _

/-- Information content of `maxSymplecticLikelihood` equals `max 0 (-ω z' z'')`. -/
@[simp, grind =]
theorem infoContent_maxSymplecticLikelihood (ω : SymplecticForm V) (z' z'' : V) :
    infoContent (maxSymplecticLikelihood ω) z' z'' = ((max 0 (-ω z' z'') : ℝ) : EReal) := by
  rw [infoContent_of_pos (maxSymplecticLikelihood_pos ω z' z''), maxSymplecticLikelihood_def,
    Real.log_exp]
  congr 1
  rcases le_total 0 (ω z' z'') with h | h <;> simp [h]

/-- The symplectic bipotential associated to `maxSymplecticLikelihood` is
`minimalSymplecticBipotential`. -/
@[simp, grind =]
theorem likelihoodBipotential_maxSymplecticLikelihood (ω : SymplecticForm V) (z' z'' : V) :
    likelihoodBipotential ω.toBilinForm (maxSymplecticLikelihood ω) z' z'' =
      (minimalSymplecticBipotential ω z' z'' : EReal) := by
  rw [likelihoodBipotential_def, infoContent_maxSymplecticLikelihood, ← EReal.coe_add,
    minimalSymplecticBipotential_def]
  congr 1
  rcases le_total 0 (ω z' z'') with h | h
  · simp [h]
  · have hn : 0 ≤ -ω z' z'' := neg_nonneg.2 h
    simp [h, hn]

/-- The maximal symplectic likelihood satisfies `IsLikelihoodPair` whenever `ω` has continuous
slices. -/
theorem isLikelihoodPair_maxSymplecticLikelihood [TopologicalSpace V] (ω : SymplecticForm V)
    (hω : ∀ z', Continuous (ω.toBilinForm z')) :
    IsLikelihoodPair (maxSymplecticLikelihood ω) := by
  have hωL : ∀ z'', Continuous (ω.toBilinForm.flip z'') := fun z'' ↦ by
    refine (hω z'').neg.congr fun z' ↦ ?_
    simp [ω.neg_eq]
  have hmax : ∀ z' z'', IsMaxOn (fun w ↦ maxSymplecticLikelihood ω w z'') Set.univ z' →
      maxSymplecticLikelihood ω z' z'' = 1 := fun z' z'' hm ↦ by
    have h0 := hm (Set.mem_univ (0 : V))
    have h01 : maxSymplecticLikelihood ω 0 z'' = 1 := by simp
    exact le_antisymm (maxSymplecticLikelihood_le_one ω z' z'') (h01 ▸ h0)
  have hmaxR : ∀ z' z'', IsMaxOn (maxSymplecticLikelihood ω z') Set.univ z'' →
      maxSymplecticLikelihood ω z' z'' = 1 := fun z' z'' hm ↦ by
    have h0 := hm (Set.mem_univ (0 : V))
    have h01 : maxSymplecticLikelihood ω z' 0 = 1 := by simp
    exact le_antisymm (maxSymplecticLikelihood_le_one ω z' z'') (h01 ▸ h0)
  have hconvL : ∀ z'',
      Convex ℝ {p : V × ℝ | infoContent (maxSymplecticLikelihood ω) p.1 z'' ≤ (p.2 : EReal)} := by
    intro z''
    have hf : ConvexOn ℝ Set.univ (fun w : V ↦ max 0 (-ω w z'')) := by
      have hlin : ConvexOn ℝ Set.univ (fun w : V ↦ -ω w z'') :=
        (-ω.toBilinForm.flip z'').convexOn convex_univ
      exact (convexOn_const 0 convex_univ).sup hlin
    have heq : {p : V × ℝ | infoContent (maxSymplecticLikelihood ω) p.1 z'' ≤ (p.2 : EReal)} =
        {p : V × ℝ | max 0 (-ω p.1 z'') ≤ p.2} := by
      ext p
      simp [infoContent_maxSymplecticLikelihood]
    rw [heq]
    simpa [Set.univ_inter] using hf.convex_epigraph
  have hconvR : ∀ z',
      Convex ℝ {p : V × ℝ | infoContent (maxSymplecticLikelihood ω) z' p.1 ≤ (p.2 : EReal)} := by
    intro z'
    have hf : ConvexOn ℝ Set.univ (fun w : V ↦ max 0 (-ω z' w)) := by
      have hlin : ConvexOn ℝ Set.univ (fun w : V ↦ -ω z' w) :=
        (-ω.toBilinForm z').convexOn convex_univ
      exact (convexOn_const 0 convex_univ).sup hlin
    have heq : {p : V × ℝ | infoContent (maxSymplecticLikelihood ω) z' p.1 ≤ (p.2 : EReal)} =
        {p : V × ℝ | max 0 (-ω z' p.1) ≤ p.2} := by
      ext p
      simp [infoContent_maxSymplecticLikelihood]
    rw [heq]
    simpa [Set.univ_inter] using hf.convex_epigraph
  rw [isLikelihoodPair_def]
  refine ⟨maxSymplecticLikelihood_mem_Icc ω, fun z' z'' hm ↦ Or.inr (hmax z' z'' hm),
    fun z' z'' hm ↦ Or.inr (hmaxR z' z'' hm), hconvL, fun z'' ↦ ?_, hconvR, fun z' ↦ ?_⟩
  · simp_rw [infoContent_maxSymplecticLikelihood]
    exact (continuous_coe_real_ereal.comp (continuous_const.max (hωL z'').neg)).lowerSemicontinuous
  · simp_rw [infoContent_maxSymplecticLikelihood]
    exact (continuous_coe_real_ereal.comp (continuous_const.max (hω z').neg)).lowerSemicontinuous

/-- The minimal symplectic bipotential `max 0 (ω z' z'')` is a bipotential with respect to `ω`. -/
theorem isBipotential_minimalSymplecticBipotential [TopologicalSpace V] (ω : SymplecticForm V)
    (hω : ∀ z', Continuous (ω.toBilinForm z')) :
    IsBipotential ω.toBilinForm (fun z' z'' ↦ (minimalSymplecticBipotential ω z' z'' : EReal)) := by
  have hωL : ∀ z'', Continuous (ω.toBilinForm.flip z'') := fun z'' ↦ by
    refine (hω z'').neg.congr fun z' ↦ ?_
    simp [ω.neg_eq]
  have hb := (isLikelihoodPair_iff_isBipotential hωL hω (maxSymplecticLikelihood_mem_Icc ω)).1
    (isLikelihoodPair_maxSymplecticLikelihood ω hω)
  have hfun : likelihoodBipotential ω.toBilinForm (maxSymplecticLikelihood ω) =
      fun z' z'' ↦ (minimalSymplecticBipotential ω z' z'' : EReal) :=
    funext fun z' ↦ funext fun z'' ↦ likelihoodBipotential_maxSymplecticLikelihood ω z' z''
  rwa [hfun] at hb

/-- **Tempered symplectic bipotential characterization.** For `π : V → V → [0, 1]`, the
following are equivalent:
1. `π` is tempered (`π z' z'' ≤ π_max(z', z'')`);
2. `b_ω^π(z', z'') = I(z', z'') + ω(z', z'') ≥ 0` everywhere;
3. `b_ω^π(z', z'') ≥ b_min(z', z'') = max 0 (ω z' z'')` everywhere. -/
theorem tempered_bipotential_tfae (ω : SymplecticForm V) {π : V → V → ℝ}
    (hπ : ∀ z' z'', π z' z'' ∈ Set.Icc (0 : ℝ) 1) :
    List.TFAE
      [ ∀ z' z'', π z' z'' ≤ maxSymplecticLikelihood ω z' z'',
        ∀ z' z'', 0 ≤ likelihoodBipotential ω.toBilinForm π z' z'',
        ∀ z' z'', (minimalSymplecticBipotential ω z' z'' : EReal) ≤
          likelihoodBipotential ω.toBilinForm π z' z'' ] := by
  tfae_have 1 → 3 := fun h z' z'' ↦ by
    rw [← likelihoodBipotential_maxSymplecticLikelihood, likelihoodBipotential_def,
      likelihoodBipotential_def]
    exact add_le_add ((infoContent_le_infoContent_iff (maxSymplecticLikelihood_pos ω z' z'').le
      (hπ z' z'').1).2 (h z' z'')) le_rfl
  tfae_have 3 → 2 := fun h z' z'' ↦
    le_trans (EReal.coe_nonneg.2 (minimalSymplecticBipotential_nonneg ω z' z'')) (h z' z'')
  tfae_have 2 → 1 := fun h z' z'' ↦ by
    have h0 := h z' z''
    rw [← infoContent_le_infoContent_iff (maxSymplecticLikelihood_pos ω z' z'').le (hπ z' z'').1,
      infoContent_maxSymplecticLikelihood]
    rw [likelihoodBipotential_def] at h0
    induction hi : infoContent π z' z'' with
    | bot => exact absurd hi (infoContent_ne_bot π z' z'')
    | top => exact le_top
    | coe r =>
      rw [hi, ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h0
      rw [EReal.coe_le_coe_iff, max_le_iff]
      have hnn : 0 ≤ r := by
        have h' := infoContent_nonneg_of_le_one (hπ z' z'').2
        rw [hi, EReal.coe_nonneg] at h'
        exact h'
      exact ⟨hnn, by linarith⟩
  tfae_finish

end MinimalSymplectic

end PaperLib.Bipotential

end
