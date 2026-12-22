module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Tactic.Ring

/-!
# Scalar PDE Coordinate Partials, Point Vector Fields, and 3-Jet Realization

Foundational calculus and jet-bundle building blocks for scalar partial differential equations in
`p` independent variables `(Fin p → ℝ)` and one dependent scalar variable `ℝ`:

- Coordinate partial derivatives `spatialPartial`, `indepPartial`, and `depPartial`, together with
  Fréchet coordinate expansions, regularity, and Clairaut commutativity;
- Scalar PDE point vector fields `ScalarPdeVectorField`, their algebraic structure, canonical
  generators (`coordTrans`, `fieldTrans`, `fieldScale`), base action `actionBase`, Lie bracket
  `lieBracket`, Jacobi identity, and Govinder's invariant-inheritance theorem;
- Canonical scalar jet spaces `ScalarJet1`, `ScalarJet2`, `ScalarJet3`, jet extensions `jet1Ext`,
  `jet2Ext`, `jet3Ext`, the jet symmetry predicate `IsSymmJet3`, and the cubic Taylor realization
  theorem `exists_contDiff_jet3Ext_eq`.

## Main declarations

- `spatialPartial`, `fderiv_eq_spatialPartial_sum`, `contDiff_spatialPartial`,
  `contDiffAt_spatialPartial`, `contDiffOn_spatialPartial`, `spatialPartial_comm`.
- `indepPartial`, `depPartial`, `fderiv_eq_indep_dep_sum`, `contDiff_indepPartial`,
  `contDiff_depPartial`, `indepPartial_comm`, `indepPartial_depPartial_comm`.
- `ScalarPdeVectorField`, `ScalarPdeVectorField.coordTrans`, `ScalarPdeVectorField.fieldTrans`,
  `ScalarPdeVectorField.fieldScale`, `ScalarPdeVectorField.IsSmooth`,
  `ScalarPdeVectorField.actionBase`, `ScalarPdeVectorField.lieBracket`,
  `ScalarPdeVectorField.actionBase_lieBracket`, `ScalarPdeVectorField.lieBracket_jacobi`,
  `ScalarPdeVectorField.actionBase_eq_zero_of_lieBracket_eq_smul`.
- `ScalarJet1`, `ScalarJet2`, `ScalarJet3`, `jet1Ext`, `jet2Ext`, `jet3Ext`, `IsSymmJet3`,
  `isSymmJet3_jet3Ext`, `exists_contDiff_jet3Ext_eq`.

## References

* Andronikos Paliathanasis, *Lie symmetry analysis and similarity solutions for the Camassa-Choi
  equations*, arXiv:2101.11843 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology
open ContinuousLinearMap (comp_apply flip_apply proj_apply coe_fst' coe_snd')
open scoped ContDiff

namespace Manifold

/-! ### Private calculus helpers -/
section PrivateHelpers

lemma fderiv_const_mul_uncond {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (f : E → ℝ) (z : E) : fderiv ℝ (fun p ↦ c * f p) z = c • fderiv ℝ f z := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hf : DifferentiableAt ℝ f z
    · exact (hf.hasFDerivAt.const_mul c).fderiv
    · have hcf : ¬ DifferentiableAt ℝ (fun p ↦ c * f p) z := fun h ↦
        hf ((funext fun p ↦ by field_simp : (fun p ↦ c⁻¹ * (c * f p)) = f) ▸ h.const_mul c⁻¹)
      rw [fderiv_zero_of_not_differentiableAt hcf, fderiv_zero_of_not_differentiableAt hf,
        smul_zero]

lemma hasDerivAt_spatialLine {p : ℕ} (i : Fin p) (z : Fin p → ℝ) :
    HasDerivAt (fun τ : ℝ ↦ z + τ • Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) 0 := by
  simpa only [id_eq, one_smul] using
    ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add z

private theorem hasDerivAt_indepLine {p : ℕ} (i : Fin p) (z : Fin p → ℝ) (u : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (z + τ • Pi.single i (1 : ℝ), u)) (Pi.single i (1 : ℝ), 0) 0 :=
  (hasDerivAt_spatialLine i z).prodMk (hasDerivAt_const (0 : ℝ) u)

private theorem hasDerivAt_depLine {p : ℕ} (z : Fin p → ℝ) (u : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (z, u + τ)) (0, 1) 0 :=
  (hasDerivAt_const (0 : ℝ) z).prodMk ((hasDerivAt_id (0 : ℝ)).const_add u)

lemma decomp_fin_pi {p : ℕ} (δz : Fin p → ℝ) :
    δz = ∑ i : Fin p, δz i • (Pi.single i (1 : ℝ) : Fin p → ℝ) := by
  ext j; simp [Pi.single_apply]

lemma decomp_fin_pi2 {p : ℕ} (M : Fin p → Fin p → ℝ) :
    M = ∑ m : Fin p, ∑ n : Fin p,
      M m n • (Pi.single m (Pi.single n (1 : ℝ) : Fin p → ℝ) : Fin p → Fin p → ℝ) := by
  ext a b
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [Finset.sum_eq_single a]
  · simp [Pi.single_apply]
  · intro m _ hm; simp [hm.symm]
  · intro ha; exact (ha (Finset.mem_univ a)).elim

private theorem decomp_base_prod {p : ℕ} (δz : Fin p → ℝ) (δu : ℝ) :
    (δz, δu) = (∑ i : Fin p, δz i • ((Pi.single i (1 : ℝ) : Fin p → ℝ), (0 : ℝ))) +
      δu • ((0 : Fin p → ℝ), (1 : ℝ)) := by
  ext j
  · simp [Prod.fst_sum, Pi.single_apply]
  · simp [Prod.snd_sum]

private theorem hasFDerivAt_fderiv_dir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (w : E) :
    HasFDerivAt (fun y ↦ fderiv ℝ f y w) ((fderiv ℝ (fderiv ℝ f) x).flip w) x := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  simpa using h1.hasFDerivAt.clm_apply (hasFDerivAt_const w x)

private theorem snd_fderiv_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    fderiv ℝ (fderiv ℝ f) x v w = fderiv ℝ (fderiv ℝ f) x w v :=
  hf.isSymmSndFDerivAt (by simp) v w

end PrivateHelpers

/-! ### 1. Spatial and base coordinate partial derivatives -/
section SpatialPartials
variable {p : ℕ}

/-- Partial derivative `∂_{z^i} u(z)` of a scalar field `u : (Fin p → ℝ) → ℝ` along the `i`-th
coordinate axis. -/
noncomputable def spatialPartial (i : Fin p) (u : (Fin p → ℝ) → ℝ) (z : Fin p → ℝ) : ℝ :=
  deriv (fun τ : ℝ ↦ u (z + τ • Pi.single i (1 : ℝ))) 0

section Basic
variable (i : Fin p) (c : ℝ) (u : (Fin p → ℝ) → ℝ) (z : Fin p → ℝ)
lemma spatialPartial_def :
    spatialPartial i u z = deriv (fun τ : ℝ ↦ u (z + τ • Pi.single i (1 : ℝ))) 0 := by rfl

@[simp] lemma spatialPartial_zero : spatialPartial i (0 : (Fin p → ℝ) → ℝ) z = 0 := by
  simp [spatialPartial_def]

@[simp] lemma spatialPartial_const : spatialPartial i (fun _ : Fin p → ℝ ↦ c) z = 0 := by
  simp [spatialPartial_def]

@[simp] lemma spatialPartial_neg :
    spatialPartial i (fun w ↦ -u w) z = -spatialPartial i u z := deriv.neg

@[simp] lemma spatialPartial_smul :
    spatialPartial i (fun w ↦ c * u w) z = c * spatialPartial i u z := deriv_const_mul_field c
end Basic

variable {u v : (Fin p → ℝ) → ℝ} {z : Fin p → ℝ}

lemma spatialPartial_congr_nhds (i : Fin p) (h : u =ᶠ[𝓝 z] v) :
    spatialPartial i u z = spatialPartial i v z :=
  (h.comp_tendsto (by simpa using (hasDerivAt_spatialLine i z).continuousAt.tendsto)).deriv_eq

lemma spatialPartial_of_hasFDerivAt {L : (Fin p → ℝ) →L[ℝ] ℝ} (i : Fin p)
    (hu : HasFDerivAt u L z) : spatialPartial i u z = L (Pi.single i 1) :=
  (hu.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_spatialLine i z) (by simp)).deriv

lemma spatialPartial_eq_fderiv (i : Fin p) (hu : DifferentiableAt ℝ u z) :
    spatialPartial i u z = fderiv ℝ u z (Pi.single i 1) :=
  spatialPartial_of_hasFDerivAt i hu.hasFDerivAt

/-- Coordinate expansion of the Fréchet derivative of `u : (Fin p → ℝ) → ℝ`. -/
theorem fderiv_eq_spatialPartial_sum (hu : DifferentiableAt ℝ u z) (δz : Fin p → ℝ) :
    fderiv ℝ u z δz = ∑ i : Fin p, spatialPartial i u z * δz i := by
  conv_lhs => rw [decomp_fin_pi δz]
  rw [map_sum]; simp only [map_smul, smul_eq_mul, spatialPartial_eq_fderiv _ hu, mul_comm]

lemma spatialPartial_coord (i j : Fin p) (z : Fin p → ℝ) :
    spatialPartial i (fun w : Fin p → ℝ ↦ w j) z = (Pi.single i (1 : ℝ) : Fin p → ℝ) j :=
  spatialPartial_of_hasFDerivAt i
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) j).hasFDerivAt

@[simp] lemma spatialPartial_coord_self (i : Fin p) (z : Fin p → ℝ) :
    spatialPartial i (fun w : Fin p → ℝ ↦ w i) z = 1 := by simp [spatialPartial_coord]

lemma spatialPartial_sub_const_coord (i j : Fin p) (c : ℝ) (z : Fin p → ℝ) :
    spatialPartial i (fun w : Fin p → ℝ ↦ w j - c) z =
      (Pi.single i (1 : ℝ) : Fin p → ℝ) j := by
  have h := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) j).hasFDerivAt (x := z)
    |>.fun_sub (hasFDerivAt_const c z))
  simpa using spatialPartial_of_hasFDerivAt i h

lemma spatialPartial_add (i : Fin p) (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    spatialPartial i (fun w ↦ u w + v w) z = spatialPartial i u z + spatialPartial i v z := by
  rw [spatialPartial_eq_fderiv i (hu.fun_add hv), spatialPartial_eq_fderiv i hu,
    spatialPartial_eq_fderiv i hv, fderiv_fun_add hu hv, add_apply]

lemma spatialPartial_sub (i : Fin p) (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    spatialPartial i (fun w ↦ u w - v w) z = spatialPartial i u z - spatialPartial i v z := by
  rw [spatialPartial_eq_fderiv i (hu.fun_sub hv), spatialPartial_eq_fderiv i hu,
    spatialPartial_eq_fderiv i hv, fderiv_fun_sub hu hv, sub_apply]

lemma spatialPartial_sum {ι : Type*} (i : Fin p) (t : Finset ι) (f : ι → (Fin p → ℝ) → ℝ)
    (hf : ∀ a ∈ t, DifferentiableAt ℝ (f a) z) :
    spatialPartial i (fun w ↦ ∑ a ∈ t, f a w) z = ∑ a ∈ t, spatialPartial i (f a) z := by
  rw [spatialPartial_eq_fderiv i (DifferentiableAt.fun_sum hf), fderiv_fun_sum hf, sum_apply]
  exact Finset.sum_congr rfl fun a ha ↦ (spatialPartial_eq_fderiv i (hf a ha)).symm

lemma spatialPartial_mul (i : Fin p) (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    spatialPartial i (fun w ↦ u w * v w) z =
      spatialPartial i u z * v z + u z * spatialPartial i v z := by
  rw [spatialPartial_eq_fderiv i (hu.fun_mul hv), fderiv_fun_mul hu hv]
  simp only [add_apply, smul_apply, smul_eq_mul, ← spatialPartial_eq_fderiv i hu,
    ← spatialPartial_eq_fderiv i hv]; ring

lemma spatialPartial_pow (i : Fin p) (n : ℕ) (hu : DifferentiableAt ℝ u z) :
    spatialPartial i (fun w ↦ u w ^ n) z = (n : ℝ) * u z ^ (n - 1) * spatialPartial i u z := by
  have hl : HasDerivAt (fun τ : ℝ ↦ u (z + τ • Pi.single i (1 : ℝ))) (spatialPartial i u z) 0 := by
    rw [spatialPartial_eq_fderiv i hu]
    exact hu.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hasDerivAt_spatialLine i z) (by simp)
  simpa [spatialPartial_def] using (hl.fun_pow n).deriv

/-- If `u` is `C^{n+1}` on `ℝᵖ`, then `spatialPartial i u` is `C^n`. -/
theorem contDiff_spatialPartial_of_succ {n : ℕ∞ω} (i : Fin p) (hu : ContDiff ℝ (n + 1) u) :
    ContDiff ℝ n (spatialPartial i u) := by
  have heq : spatialPartial i u = fun w ↦ fderiv ℝ u w (Pi.single i 1) :=
    funext fun w ↦ spatialPartial_eq_fderiv i (hu.differentiable (by simp) w)
  rw [heq]; exact (hu.fderiv_right (le_refl _)).clm_apply contDiff_const

/-- If `u` is smooth (`C^∞`) on `ℝᵖ`, then `spatialPartial i u` is smooth. -/
theorem contDiff_spatialPartial (i : Fin p) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (spatialPartial i u) := contDiff_spatialPartial_of_succ i (by simpa using hu)

/-- Finite-order germ regularity: if `u` is `C^{n+1}` at `z`, then `spatialPartial i u` is `C^n` at
`z`. -/
theorem contDiffAt_spatialPartial {n : ℕ} (i : Fin p) (hu : ContDiffAt ℝ (n + 1) u z) :
    ContDiffAt ℝ n (spatialPartial i u) z := by
  have h1 : ContDiffAt ℝ n (fun w ↦ fderiv ℝ u w (Pi.single i 1)) z :=
    (hu.fderiv_right (m := n) (by norm_num)).clm_apply contDiffAt_const
  refine h1.congr_of_eventuallyEq ((hu.eventually (by simp)).mono fun w hw ↦ ?_)
  exact spatialPartial_eq_fderiv i (hw.differentiableAt (by positivity))

/-- Open-set regularity: if `u` is `C^{n+1}` on an open set `U`, then `spatialPartial i u` is `C^n`
on `U`. -/
theorem contDiffOn_spatialPartial {n : ℕ∞ω} {U : Set (Fin p → ℝ)} (i : Fin p) (hU : IsOpen U)
    (hu : ContDiffOn ℝ (n + 1) u U) : ContDiffOn ℝ n (spatialPartial i u) U := by
  have h1 : ContDiffOn ℝ n (fun w ↦ fderiv ℝ u w (Pi.single i 1)) U :=
    (hu.fderiv_of_isOpen hU (le_refl _)).clm_apply contDiffOn_const
  refine h1.congr fun w hw ↦ ?_
  exact spatialPartial_eq_fderiv i ((hu.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp))

/-- **Clairaut's symmetry theorem** for spatial partial derivatives of `C²` germs. -/
theorem spatialPartial_comm (i j : Fin p) (hu : ContDiffAt ℝ 2 u z) :
    spatialPartial i (spatialPartial j u) z = spatialPartial j (spatialPartial i u) z := by
  have hev : ∀ k : Fin p, spatialPartial k u =ᶠ[𝓝 z] fun w ↦ fderiv ℝ u w (Pi.single k 1) :=
    fun k ↦ (hu.eventually (by norm_num)).mono fun w hw ↦
      spatialPartial_eq_fderiv k (hw.differentiableAt (by norm_num))
  have hij : spatialPartial i (spatialPartial j u) z =
      fderiv ℝ (fderiv ℝ u) z (Pi.single i 1) (Pi.single j 1) := by
    rw [spatialPartial_congr_nhds i (hev j)]
    exact spatialPartial_of_hasFDerivAt i (hasFDerivAt_fderiv_dir hu (Pi.single j 1))
  have hji : spatialPartial j (spatialPartial i u) z =
      fderiv ℝ (fderiv ℝ u) z (Pi.single j 1) (Pi.single i 1) := by
    rw [spatialPartial_congr_nhds j (hev i)]
    exact spatialPartial_of_hasFDerivAt j (hasFDerivAt_fderiv_dir hu (Pi.single i 1))
  rw [hij, hji, snd_fderiv_comm hu]

end SpatialPartials

section BasePartials
variable {p : ℕ}

/-- Partial derivative `∂_{z^i} F(z, u)` of a base function `F : (Fin p → ℝ) × ℝ → ℝ`. -/
noncomputable def indepPartial (i : Fin p) (F : (Fin p → ℝ) × ℝ → ℝ) (z : Fin p → ℝ) (u : ℝ) : ℝ :=
  deriv (fun τ : ℝ ↦ F (z + τ • Pi.single i (1 : ℝ), u)) 0

/-- Partial derivative `∂_u F(z, u)` of a base function `F : (Fin p → ℝ) × ℝ → ℝ`. -/
noncomputable def depPartial (F : (Fin p → ℝ) × ℝ → ℝ) (z : Fin p → ℝ) (u : ℝ) : ℝ :=
  deriv (fun τ : ℝ ↦ F (z, u + τ)) 0

section Basic
variable (i : Fin p) (c : ℝ) (F : (Fin p → ℝ) × ℝ → ℝ) (z : Fin p → ℝ) (u : ℝ)
lemma indepPartial_def :
    indepPartial i F z u = deriv (fun τ : ℝ ↦ F (z + τ • Pi.single i (1 : ℝ), u)) 0 := by rfl

lemma depPartial_def : depPartial F z u = deriv (fun τ : ℝ ↦ F (z, u + τ)) 0 := by rfl

@[simp] lemma indepPartial_zero : indepPartial i (0 : (Fin p → ℝ) × ℝ → ℝ) z u = 0 := by
  simp [indepPartial_def]

@[simp] lemma indepPartial_const : indepPartial i (fun _ : (Fin p → ℝ) × ℝ ↦ c) z u = 0 := by
  simp [indepPartial_def]

@[simp] lemma indepPartial_neg :
    indepPartial i (fun q ↦ -F q) z u = -indepPartial i F z u := deriv.neg

@[simp] lemma indepPartial_smul :
    indepPartial i (fun q ↦ c * F q) z u = c * indepPartial i F z u := deriv_const_mul_field c

@[simp] lemma depPartial_zero : depPartial (0 : (Fin p → ℝ) × ℝ → ℝ) z u = 0 := by
  simp [depPartial_def]

@[simp] lemma depPartial_const : depPartial (fun _ : (Fin p → ℝ) × ℝ ↦ c) z u = 0 := by
  simp [depPartial_def]

@[simp] lemma depPartial_neg : depPartial (fun q ↦ -F q) z u = -depPartial F z u := deriv.neg

@[simp] lemma depPartial_smul :
    depPartial (fun q ↦ c * F q) z u = c * depPartial F z u := deriv_const_mul_field c
end Basic

variable {F G : (Fin p → ℝ) × ℝ → ℝ} {z : Fin p → ℝ} {u : ℝ}

lemma indepPartial_congr_nhds (i : Fin p) (h : F =ᶠ[𝓝 (z, u)] G) :
    indepPartial i F z u = indepPartial i G z u :=
  (h.comp_tendsto (by simpa using (hasDerivAt_indepLine i z u).continuousAt.tendsto)).deriv_eq

lemma depPartial_congr_nhds (h : F =ᶠ[𝓝 (z, u)] G) : depPartial F z u = depPartial G z u :=
  (h.comp_tendsto (by simpa using (hasDerivAt_depLine z u).continuousAt.tendsto)).deriv_eq

lemma indepPartial_of_hasFDerivAt {L : (Fin p → ℝ) × ℝ →L[ℝ] ℝ} (i : Fin p)
    (hF : HasFDerivAt F L (z, u)) : indepPartial i F z u = L (Pi.single i 1, 0) :=
  (hF.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_indepLine i z u) (by simp)).deriv

lemma depPartial_of_hasFDerivAt {L : (Fin p → ℝ) × ℝ →L[ℝ] ℝ}
    (hF : HasFDerivAt F L (z, u)) : depPartial F z u = L (0, 1) :=
  (hF.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_depLine z u) (by simp)).deriv

lemma indepPartial_eq_fderiv (i : Fin p) (hF : DifferentiableAt ℝ F (z, u)) :
    indepPartial i F z u = fderiv ℝ F (z, u) (Pi.single i 1, 0) :=
  indepPartial_of_hasFDerivAt i hF.hasFDerivAt

lemma depPartial_eq_fderiv (hF : DifferentiableAt ℝ F (z, u)) :
    depPartial F z u = fderiv ℝ F (z, u) (0, 1) := depPartial_of_hasFDerivAt hF.hasFDerivAt

/-- Coordinate expansion of the Fréchet derivative on `(Fin p → ℝ) × ℝ`. -/
theorem fderiv_eq_indep_dep_sum (hF : DifferentiableAt ℝ F (z, u)) (δz : Fin p → ℝ) (δu : ℝ) :
    fderiv ℝ F (z, u) (δz, δu) =
      (∑ i : Fin p, indepPartial i F z u * δz i) + depPartial F z u * δu := by
  conv_lhs => rw [decomp_base_prod δz δu]
  rw [map_add, map_sum]
  simp only [map_smul, smul_eq_mul, indepPartial_eq_fderiv _ hF, depPartial_eq_fderiv hF, mul_comm]

@[simp] lemma indepPartial_fst_only (i : Fin p) (g : (Fin p → ℝ) → ℝ) (z : Fin p → ℝ) (u : ℝ) :
    indepPartial i (fun q : (Fin p → ℝ) × ℝ ↦ g q.1) z u = spatialPartial i g z := by rfl

@[simp] lemma depPartial_fst_only (g : (Fin p → ℝ) → ℝ) (z : Fin p → ℝ) (u : ℝ) :
    depPartial (fun q : (Fin p → ℝ) × ℝ ↦ g q.1) z u = 0 := by simp [depPartial_def]

@[simp] lemma indepPartial_snd_id (i : Fin p) (z : Fin p → ℝ) (u : ℝ) :
    indepPartial i (fun q : (Fin p → ℝ) × ℝ ↦ q.2) z u = 0 := by simp [indepPartial_def]

@[simp] lemma depPartial_snd_id (z : Fin p → ℝ) (u : ℝ) :
    depPartial (fun q : (Fin p → ℝ) × ℝ ↦ q.2) z u = 1 := by simp [depPartial_def]

lemma indepPartial_add (i : Fin p) (hF : DifferentiableAt ℝ F (z, u))
    (hG : DifferentiableAt ℝ G (z, u)) :
    indepPartial i (fun q ↦ F q + G q) z u = indepPartial i F z u + indepPartial i G z u := by
  rw [indepPartial_eq_fderiv i (hF.fun_add hG), indepPartial_eq_fderiv i hF,
    indepPartial_eq_fderiv i hG, fderiv_fun_add hF hG, add_apply]

lemma indepPartial_sub (i : Fin p) (hF : DifferentiableAt ℝ F (z, u))
    (hG : DifferentiableAt ℝ G (z, u)) :
    indepPartial i (fun q ↦ F q - G q) z u = indepPartial i F z u - indepPartial i G z u := by
  rw [indepPartial_eq_fderiv i (hF.fun_sub hG), indepPartial_eq_fderiv i hF,
    indepPartial_eq_fderiv i hG, fderiv_fun_sub hF hG, sub_apply]

lemma indepPartial_mul (i : Fin p) (hF : DifferentiableAt ℝ F (z, u))
    (hG : DifferentiableAt ℝ G (z, u)) :
    indepPartial i (fun q ↦ F q * G q) z u =
      indepPartial i F z u * G (z, u) + F (z, u) * indepPartial i G z u := by
  rw [indepPartial_eq_fderiv i (hF.fun_mul hG), fderiv_fun_mul hF hG]
  simp only [add_apply, smul_apply, smul_eq_mul, ← indepPartial_eq_fderiv i hF,
    ← indepPartial_eq_fderiv i hG]; ring

lemma depPartial_add (hF : DifferentiableAt ℝ F (z, u)) (hG : DifferentiableAt ℝ G (z, u)) :
    depPartial (fun q ↦ F q + G q) z u = depPartial F z u + depPartial G z u := by
  rw [depPartial_eq_fderiv (hF.fun_add hG), depPartial_eq_fderiv hF, depPartial_eq_fderiv hG,
    fderiv_fun_add hF hG, add_apply]

lemma depPartial_sub (hF : DifferentiableAt ℝ F (z, u)) (hG : DifferentiableAt ℝ G (z, u)) :
    depPartial (fun q ↦ F q - G q) z u = depPartial F z u - depPartial G z u := by
  rw [depPartial_eq_fderiv (hF.fun_sub hG), depPartial_eq_fderiv hF, depPartial_eq_fderiv hG,
    fderiv_fun_sub hF hG, sub_apply]

lemma depPartial_mul (hF : DifferentiableAt ℝ F (z, u)) (hG : DifferentiableAt ℝ G (z, u)) :
    depPartial (fun q ↦ F q * G q) z u =
      depPartial F z u * G (z, u) + F (z, u) * depPartial G z u := by
  rw [depPartial_eq_fderiv (hF.fun_mul hG), fderiv_fun_mul hF hG]
  simp only [add_apply, smul_apply, smul_eq_mul, ← depPartial_eq_fderiv hF,
    ← depPartial_eq_fderiv hG]; ring

/-- If `F` is smooth (`C^∞`) on `ℝᵖ × ℝ`, then `indepPartial i F` is smooth. -/
theorem contDiff_indepPartial (i : Fin p) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun q : (Fin p → ℝ) × ℝ ↦ indepPartial i F q.1 q.2) := by
  have heq : (fun q : (Fin p → ℝ) × ℝ ↦ indepPartial i F q.1 q.2) =
      fun q ↦ fderiv ℝ F q (Pi.single i 1, 0) :=
    funext fun q ↦ indepPartial_eq_fderiv i (hF.differentiable (by simp) q)
  rw [heq]; exact (hF.fderiv_right (by simp)).clm_apply contDiff_const

/-- If `F` is smooth (`C^∞`) on `ℝᵖ × ℝ`, then `depPartial F` is smooth. -/
theorem contDiff_depPartial (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun q : (Fin p → ℝ) × ℝ ↦ depPartial F q.1 q.2) := by
  have heq : (fun q : (Fin p → ℝ) × ℝ ↦ depPartial F q.1 q.2) = fun q ↦ fderiv ℝ F q (0, 1) :=
    funext fun q ↦ depPartial_eq_fderiv (hF.differentiable (by simp) q)
  rw [heq]; exact (hF.fderiv_right (by simp)).clm_apply contDiff_const

/-- **Clairaut's symmetry theorem** for two independent-coordinate partials of a `C²` base germ. -/
theorem indepPartial_comm (i j : Fin p) (hF : ContDiffAt ℝ 2 F (z, u)) :
    indepPartial i (fun q ↦ indepPartial j F q.1 q.2) z u =
      indepPartial j (fun q ↦ indepPartial i F q.1 q.2) z u := by
  have hev : ∀ k : Fin p, (fun q : (Fin p → ℝ) × ℝ ↦ indepPartial k F q.1 q.2) =ᶠ[𝓝 (z, u)]
      fun q ↦ fderiv ℝ F q (Pi.single k 1, 0) :=
    fun k ↦ (hF.eventually (by norm_num)).mono fun q hq ↦
      indepPartial_eq_fderiv k (hq.differentiableAt (by norm_num))
  have hij : indepPartial i (fun q ↦ indepPartial j F q.1 q.2) z u =
      fderiv ℝ (fderiv ℝ F) (z, u) (Pi.single i 1, 0) (Pi.single j 1, 0) := by
    rw [indepPartial_congr_nhds i (hev j)]
    exact indepPartial_of_hasFDerivAt i (hasFDerivAt_fderiv_dir hF (Pi.single j 1, 0))
  have hji : indepPartial j (fun q ↦ indepPartial i F q.1 q.2) z u =
      fderiv ℝ (fderiv ℝ F) (z, u) (Pi.single j 1, 0) (Pi.single i 1, 0) := by
    rw [indepPartial_congr_nhds j (hev i)]
    exact indepPartial_of_hasFDerivAt j (hasFDerivAt_fderiv_dir hF (Pi.single i 1, 0))
  rw [hij, hji, snd_fderiv_comm hF]

/-- **Clairaut's symmetry theorem** commuting `indepPartial` and `depPartial` on a `C²` base
germ. -/
theorem indepPartial_depPartial_comm (i : Fin p) (hF : ContDiffAt ℝ 2 F (z, u)) :
    indepPartial i (fun q ↦ depPartial F q.1 q.2) z u =
      depPartial (fun q ↦ indepPartial i F q.1 q.2) z u := by
  have hevD : (fun q : (Fin p → ℝ) × ℝ ↦ depPartial F q.1 q.2) =ᶠ[𝓝 (z, u)]
      fun q ↦ fderiv ℝ F q (0, 1) :=
    (hF.eventually (by norm_num)).mono fun q hq ↦
      depPartial_eq_fderiv (hq.differentiableAt (by norm_num))
  have hevI : (fun q : (Fin p → ℝ) × ℝ ↦ indepPartial i F q.1 q.2) =ᶠ[𝓝 (z, u)]
      fun q ↦ fderiv ℝ F q (Pi.single i 1, 0) :=
    (hF.eventually (by norm_num)).mono fun q hq ↦
      indepPartial_eq_fderiv i (hq.differentiableAt (by norm_num))
  have h1 : indepPartial i (fun q ↦ depPartial F q.1 q.2) z u =
      fderiv ℝ (fderiv ℝ F) (z, u) (Pi.single i 1, 0) (0, 1) := by
    rw [indepPartial_congr_nhds i hevD]
    exact indepPartial_of_hasFDerivAt i (hasFDerivAt_fderiv_dir hF (0, 1))
  have h2 : depPartial (fun q ↦ indepPartial i F q.1 q.2) z u =
      fderiv ℝ (fderiv ℝ F) (z, u) (0, 1) (Pi.single i 1, 0) := by
    rw [depPartial_congr_nhds hevI]
    exact depPartial_of_hasFDerivAt (hasFDerivAt_fderiv_dir hF (Pi.single i 1, 0))
  rw [h1, h2, snd_fderiv_comm hF]

end BasePartials

/-! ### 2. Scalar PDE point vector fields, Lie bracket, and Govinder inheritance -/

/-- A scalar PDE point vector field `∑ i, ξ^i(z, u) ∂_{z^i} + η(z, u) ∂_u` on `(Fin p → ℝ) × ℝ`. -/
@[ext] structure ScalarPdeVectorField (p : ℕ) where
  /-- Components along the independent coordinates `z : Fin p → ℝ`. -/
  xi : (Fin p → ℝ) → ℝ → (Fin p → ℝ)
  /-- Component along the scalar dependent variable `u : ℝ`. -/
  eta : (Fin p → ℝ) → ℝ → ℝ

namespace ScalarPdeVectorField
variable {p : ℕ}

instance instZero : Zero (ScalarPdeVectorField p) := ⟨⟨0, 0⟩⟩

instance instAdd : Add (ScalarPdeVectorField p) := ⟨fun X Y ↦ ⟨X.xi + Y.xi, X.eta + Y.eta⟩⟩

instance instNeg : Neg (ScalarPdeVectorField p) := ⟨fun X ↦ ⟨-X.xi, -X.eta⟩⟩

instance instSub : Sub (ScalarPdeVectorField p) := ⟨fun X Y ↦ ⟨X.xi - Y.xi, X.eta - Y.eta⟩⟩

instance instSMul : SMul ℝ (ScalarPdeVectorField p) := ⟨fun c X ↦ ⟨c • X.xi, c • X.eta⟩⟩

section AlgebraicSimp
variable (c : ℝ) (X Y : ScalarPdeVectorField p) (z : Fin p → ℝ) (u : ℝ)
@[simp] lemma zero_xi : (0 : ScalarPdeVectorField p).xi z u = 0 := by rfl

@[simp] lemma zero_eta : (0 : ScalarPdeVectorField p).eta z u = 0 := by rfl

@[simp] lemma add_xi : (X + Y).xi z u = X.xi z u + Y.xi z u := by rfl

@[simp] lemma add_eta : (X + Y).eta z u = X.eta z u + Y.eta z u := by rfl

@[simp] lemma neg_xi : (-X).xi z u = -X.xi z u := by rfl

@[simp] lemma neg_eta : (-X).eta z u = -X.eta z u := by rfl

@[simp] lemma sub_xi : (X - Y).xi z u = X.xi z u - Y.xi z u := by rfl

@[simp] lemma sub_eta : (X - Y).eta z u = X.eta z u - Y.eta z u := by rfl

@[simp] lemma smul_xi : (c • X).xi z u = c • X.xi z u := by rfl

@[simp] lemma smul_eta : (c • X).eta z u = c * X.eta z u := by rfl
end AlgebraicSimp

/-- Pointwise abelian group structure on `ScalarPdeVectorField p`. -/
instance instAddCommGroup : AddCommGroup (ScalarPdeVectorField p) where
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]

/-- Pointwise `ℝ`-vector space structure on `ScalarPdeVectorField p`. -/
instance instModule : Module ℝ (ScalarPdeVectorField p) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_assoc]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [mul_add]
  add_smul _ _ _ := by ext <;> simp [add_mul]
  zero_smul _ := by ext <;> simp

@[simp] lemma sum_xi {ι : Type*} (t : Finset ι) (f : ι → ScalarPdeVectorField p)
    (z : Fin p → ℝ) (u : ℝ) : (∑ a ∈ t, f a).xi z u = ∑ a ∈ t, (f a).xi z u := by
  induction t using Finset.cons_induction with
  | empty => simp | cons _ _ _ ih => simp [Finset.sum_cons, ih]

@[simp] lemma sum_eta {ι : Type*} (t : Finset ι) (f : ι → ScalarPdeVectorField p)
    (z : Fin p → ℝ) (u : ℝ) : (∑ a ∈ t, f a).eta z u = ∑ a ∈ t, (f a).eta z u := by
  induction t using Finset.cons_induction with
  | empty => simp | cons _ _ _ ih => simp [Finset.sum_cons, ih]

/-- Independent-coordinate translation generator `∂_{z^i}`. -/
@[expose] def coordTrans (i : Fin p) : ScalarPdeVectorField p :=
  ⟨fun _ _ ↦ Pi.single i 1, fun _ _ ↦ 0⟩

/-- Dependent-field translation generator `∂_u`. -/
@[expose] def fieldTrans (p : ℕ) : ScalarPdeVectorField p := ⟨fun _ _ ↦ 0, fun _ _ ↦ 1⟩

/-- Dependent-field scaling generator `u ∂_u`. -/
@[expose] def fieldScale (p : ℕ) : ScalarPdeVectorField p := ⟨fun _ _ ↦ 0, fun _ u ↦ u⟩

section GeneratorSimp
variable (i : Fin p) (z : Fin p → ℝ) (u : ℝ)
@[simp] lemma coordTrans_xi : (coordTrans i).xi z u = Pi.single i 1 := by rfl

@[simp] lemma coordTrans_eta : (coordTrans i).eta z u = 0 := by rfl

@[simp] lemma fieldTrans_xi : (fieldTrans p).xi z u = 0 := by rfl

@[simp] lemma fieldTrans_eta : (fieldTrans p).eta z u = 1 := by rfl

@[simp] lemma fieldScale_xi : (fieldScale p).xi z u = 0 := by rfl

@[simp] lemma fieldScale_eta : (fieldScale p).eta z u = u := by rfl
end GeneratorSimp

/-- Smoothness (`C^∞`) of both components of a scalar PDE point vector field on `ℝᵖ × ℝ`. -/
def IsSmooth (X : ScalarPdeVectorField p) : Prop :=
  ContDiff ℝ ∞ (fun q : (Fin p → ℝ) × ℝ ↦ X.xi q.1 q.2) ∧
    ContDiff ℝ ∞ (fun q : (Fin p → ℝ) × ℝ ↦ X.eta q.1 q.2)

@[simp, grind =] lemma isSmooth_iff {X : ScalarPdeVectorField p} :
    X.IsSmooth ↔
      ContDiff ℝ ∞ (fun q : (Fin p → ℝ) × ℝ ↦ X.xi q.1 q.2) ∧
        ContDiff ℝ ∞ (fun q : (Fin p → ℝ) × ℝ ↦ X.eta q.1 q.2) := by rfl

lemma IsSmooth.contDiff_xi {X : ScalarPdeVectorField p} (hX : X.IsSmooth) :
    ContDiff ℝ ∞ (fun q : (Fin p → ℝ) × ℝ ↦ X.xi q.1 q.2) := hX.1

lemma IsSmooth.contDiff_eta {X : ScalarPdeVectorField p} (hX : X.IsSmooth) :
    ContDiff ℝ ∞ (fun q : (Fin p → ℝ) × ℝ ↦ X.eta q.1 q.2) := hX.2

private def toVec (X : ScalarPdeVectorField p) (q : (Fin p → ℝ) × ℝ) : (Fin p → ℝ) × ℝ :=
  (X.xi q.1 q.2, X.eta q.1 q.2)

private lemma isSmooth_iff_toVec {X : ScalarPdeVectorField p} :
    X.IsSmooth ↔ ContDiff ℝ ∞ X.toVec := ⟨fun h ↦ h.1.prodMk h.2, fun h ↦ ⟨h.fst, h.snd⟩⟩

lemma isSmooth_zero : (0 : ScalarPdeVectorField p).IsSmooth := ⟨contDiff_const, contDiff_const⟩

lemma IsSmooth.add {X Y : ScalarPdeVectorField p} (hX : X.IsSmooth) (hY : Y.IsSmooth) :
    (X + Y).IsSmooth := ⟨hX.1.add hY.1, hX.2.add hY.2⟩

lemma IsSmooth.neg {X : ScalarPdeVectorField p} (hX : X.IsSmooth) : (-X).IsSmooth :=
  ⟨hX.1.neg, hX.2.neg⟩

lemma IsSmooth.sub {X Y : ScalarPdeVectorField p} (hX : X.IsSmooth) (hY : Y.IsSmooth) :
    (X - Y).IsSmooth := ⟨hX.1.sub hY.1, hX.2.sub hY.2⟩

lemma IsSmooth.smul {X : ScalarPdeVectorField p} (hX : X.IsSmooth) (c : ℝ) :
    (c • X).IsSmooth := ⟨hX.1.const_smul c, hX.2.const_smul c⟩

lemma isSmooth_sum {ι : Type*} (t : Finset ι) (f : ι → ScalarPdeVectorField p)
    (hf : ∀ a ∈ t, (f a).IsSmooth) : (∑ a ∈ t, f a).IsSmooth := by
  induction t using Finset.cons_induction with
  | empty => simpa using isSmooth_zero
  | cons a s _ ih =>
    rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

lemma isSmooth_coordTrans (i : Fin p) : (coordTrans i).IsSmooth := ⟨contDiff_const, contDiff_const⟩

lemma isSmooth_fieldTrans : (fieldTrans p).IsSmooth := ⟨contDiff_const, contDiff_const⟩

lemma isSmooth_fieldScale : (fieldScale p).IsSmooth := ⟨contDiff_const, contDiff_snd⟩

lemma IsSmooth.contDiff_xi_coord {X : ScalarPdeVectorField p} (hX : X.IsSmooth) (i : Fin p) :
    ContDiff ℝ ∞ (fun q : (Fin p → ℝ) × ℝ ↦ X.xi q.1 q.2 i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) i).contDiff.comp hX.1

/-- Directional derivative `X(F)(z, u) = dF_(z, u)(ξ(z, u), η(z, u))` on base functions. -/
noncomputable def actionBase (X : ScalarPdeVectorField p) (F : (Fin p → ℝ) × ℝ → ℝ)
    (z : Fin p → ℝ) (u : ℝ) : ℝ := fderiv ℝ F (z, u) (X.xi z u, X.eta z u)

section ActionSimp
variable (c : ℝ) (X Y : ScalarPdeVectorField p) (F : (Fin p → ℝ) × ℝ → ℝ) (z : Fin p → ℝ) (u : ℝ)
lemma actionBase_def : X.actionBase F z u = fderiv ℝ F (z, u) (X.xi z u, X.eta z u) := by rfl

@[simp] lemma actionBase_zero_left : (0 : ScalarPdeVectorField p).actionBase F z u = 0 := by
  rw [actionBase_def, zero_xi, zero_eta]; exact map_zero _

@[simp] lemma actionBase_zero_right : X.actionBase (0 : (Fin p → ℝ) × ℝ → ℝ) z u = 0 := by
  simp [actionBase_def]

@[simp] lemma actionBase_const : X.actionBase (fun _ ↦ c) z u = 0 := by simp [actionBase_def]

@[simp] lemma actionBase_add_left :
    (X + Y).actionBase F z u = X.actionBase F z u + Y.actionBase F z u := by
  simp only [actionBase_def, add_xi, add_eta, ← Prod.mk_add_mk, map_add]

@[simp] lemma actionBase_neg_left : (-X).actionBase F z u = -X.actionBase F z u := by
  simp only [actionBase_def, neg_xi, neg_eta, ← Prod.neg_mk, map_neg]

@[simp] lemma actionBase_sub_left :
    (X - Y).actionBase F z u = X.actionBase F z u - Y.actionBase F z u := by
  simp only [actionBase_def, sub_xi, sub_eta, ← Prod.mk_sub_mk, map_sub]

@[simp] lemma actionBase_smul_left : (c • X).actionBase F z u = c * X.actionBase F z u := by
  simp only [actionBase_def, smul_xi, smul_eta, ← smul_eq_mul, ← Prod.smul_mk, map_smul]

@[simp] lemma actionBase_smul_right :
    X.actionBase (fun q ↦ c * F q) z u = c * X.actionBase F z u := by
  simp only [actionBase_def, fderiv_const_mul_uncond, smul_apply, smul_eq_mul]
end ActionSimp

variable {X Y Z : ScalarPdeVectorField p} {F G : (Fin p → ℝ) × ℝ → ℝ} {z : Fin p → ℝ} {u : ℝ}

/-- Coordinate expansion `X(F) = ∑ i, ξ^i ∂_{z^i} F + η ∂_u F` for differentiable `F`. -/
theorem actionBase_eq_coord_sum (X : ScalarPdeVectorField p) (hF : DifferentiableAt ℝ F (z, u)) :
    X.actionBase F z u =
      (∑ i : Fin p, X.xi z u i * indepPartial i F z u) + X.eta z u * depPartial F z u := by
  rw [actionBase_def, fderiv_eq_indep_dep_sum hF]; simp only [mul_comm]

lemma actionBase_add_right (X : ScalarPdeVectorField p) (hF : DifferentiableAt ℝ F (z, u))
    (hG : DifferentiableAt ℝ G (z, u)) :
    X.actionBase (fun q ↦ F q + G q) z u = X.actionBase F z u + X.actionBase G z u := by
  rw [actionBase_def, fderiv_fun_add hF hG, add_apply]; rfl

lemma IsSmooth.contDiff_actionBase (hX : X.IsSmooth) (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun q : (Fin p → ℝ) × ℝ ↦ X.actionBase F q.1 q.2) :=
  (hF.fderiv_right (by simp)).clm_apply (isSmooth_iff_toVec.mp hX)

/-- Lie bracket `[X, Y]` of two scalar PDE point vector fields on `(Fin p → ℝ) × ℝ`. -/
noncomputable def lieBracket (X Y : ScalarPdeVectorField p) : ScalarPdeVectorField p where
  xi z u i := X.actionBase (fun q ↦ Y.xi q.1 q.2 i) z u -
    Y.actionBase (fun q ↦ X.xi q.1 q.2 i) z u
  eta z u := X.actionBase (fun q ↦ Y.eta q.1 q.2) z u -
    Y.actionBase (fun q ↦ X.eta q.1 q.2) z u

section LieSimp
variable (c : ℝ) (X Y : ScalarPdeVectorField p) (z : Fin p → ℝ) (u : ℝ) (i : Fin p)
@[simp] lemma lieBracket_xi : (X.lieBracket Y).xi z u i =
    X.actionBase (fun q ↦ Y.xi q.1 q.2 i) z u -
      Y.actionBase (fun q ↦ X.xi q.1 q.2 i) z u := by rfl

@[simp] lemma lieBracket_eta : (X.lieBracket Y).eta z u =
    X.actionBase (fun q ↦ Y.eta q.1 q.2) z u -
      Y.actionBase (fun q ↦ X.eta q.1 q.2) z u := by rfl

/-- Skew-symmetry of the Lie bracket: `[X, Y] = -[Y, X]`. -/
theorem lieBracket_skew : X.lieBracket Y = -(Y.lieBracket X) := by ext z u j <;> simp [neg_sub]

@[simp] lemma lieBracket_self : X.lieBracket X = 0 := by ext <;> simp

@[simp] lemma lieBracket_zero_left : (0 : ScalarPdeVectorField p).lieBracket Y = 0 := by
  ext z u j <;> simp

@[simp] lemma lieBracket_zero_right : X.lieBracket 0 = 0 := by
  rw [lieBracket_skew, lieBracket_zero_left, neg_zero]

lemma lieBracket_smul_left : (c • X).lieBracket Y = c • (X.lieBracket Y) := by
  ext z u j <;> simp [mul_sub]

lemma lieBracket_smul_right : X.lieBracket (c • Y) = c • (X.lieBracket Y) := by
  rw [lieBracket_skew, lieBracket_smul_left, ← smul_neg, ← lieBracket_skew]
end LieSimp

/-- Left additivity of `lieBracket` on differentiable scalar PDE point vector fields. -/
theorem lieBracket_add_left
    (hXxi : ∀ i, Differentiable ℝ (fun q : (Fin p → ℝ) × ℝ ↦ X.xi q.1 q.2 i))
    (hYxi : ∀ i, Differentiable ℝ (fun q : (Fin p → ℝ) × ℝ ↦ Y.xi q.1 q.2 i))
    (hXeta : Differentiable ℝ (fun q : (Fin p → ℝ) × ℝ ↦ X.eta q.1 q.2))
    (hYeta : Differentiable ℝ (fun q : (Fin p → ℝ) × ℝ ↦ Y.eta q.1 q.2)) :
    (X + Y).lieBracket Z = X.lieBracket Z + Y.lieBracket Z := by
  ext z u i
  · simp only [lieBracket_xi, add_xi, Pi.add_apply, actionBase_add_left]
    rw [actionBase_add_right Z (hXxi i (z, u)) (hYxi i (z, u))]; ring
  · simp only [lieBracket_eta, add_eta, actionBase_add_left]
    rw [actionBase_add_right Z (hXeta (z, u)) (hYeta (z, u))]; ring

/-- Right additivity of `lieBracket` on differentiable scalar PDE point vector fields. -/
theorem lieBracket_add_right
    (hYxi : ∀ i, Differentiable ℝ (fun q : (Fin p → ℝ) × ℝ ↦ Y.xi q.1 q.2 i))
    (hZxi : ∀ i, Differentiable ℝ (fun q : (Fin p → ℝ) × ℝ ↦ Z.xi q.1 q.2 i))
    (hYeta : Differentiable ℝ (fun q : (Fin p → ℝ) × ℝ ↦ Y.eta q.1 q.2))
    (hZeta : Differentiable ℝ (fun q : (Fin p → ℝ) × ℝ ↦ Z.eta q.1 q.2)) :
    X.lieBracket (Y + Z) = X.lieBracket Y + X.lieBracket Z := by
  rw [lieBracket_skew, lieBracket_add_left hYxi hZxi hYeta hZeta, neg_add, ← lieBracket_skew,
    ← lieBracket_skew]

lemma lieBracket_xi_eq_coord_sum (i : Fin p)
    (hX : DifferentiableAt ℝ (fun q ↦ X.xi q.1 q.2 i) (z, u))
    (hY : DifferentiableAt ℝ (fun q ↦ Y.xi q.1 q.2 i) (z, u)) :
    (X.lieBracket Y).xi z u i =
      ((∑ j : Fin p, X.xi z u j * indepPartial j (fun q ↦ Y.xi q.1 q.2 i) z u) +
        X.eta z u * depPartial (fun q ↦ Y.xi q.1 q.2 i) z u) -
      ((∑ j : Fin p, Y.xi z u j * indepPartial j (fun q ↦ X.xi q.1 q.2 i) z u) +
        Y.eta z u * depPartial (fun q ↦ X.xi q.1 q.2 i) z u) := by
  rw [lieBracket_xi, actionBase_eq_coord_sum X hY, actionBase_eq_coord_sum Y hX]

lemma lieBracket_eta_eq_coord_sum (hX : DifferentiableAt ℝ (fun q ↦ X.eta q.1 q.2) (z, u))
    (hY : DifferentiableAt ℝ (fun q ↦ Y.eta q.1 q.2) (z, u)) :
    (X.lieBracket Y).eta z u =
      ((∑ j : Fin p, X.xi z u j * indepPartial j (fun q ↦ Y.eta q.1 q.2) z u) +
        X.eta z u * depPartial (fun q ↦ Y.eta q.1 q.2) z u) -
      ((∑ j : Fin p, Y.xi z u j * indepPartial j (fun q ↦ X.eta q.1 q.2) z u) +
        Y.eta z u * depPartial (fun q ↦ X.eta q.1 q.2) z u) := by
  rw [lieBracket_eta, actionBase_eq_coord_sum X hY, actionBase_eq_coord_sum Y hX]

private lemma toVec_lieBracket_eq (hX : DifferentiableAt ℝ X.toVec (z, u))
    (hY : DifferentiableAt ℝ Y.toVec (z, u)) :
    (X.lieBracket Y).toVec (z, u) = VectorField.lieBracket ℝ X.toVec Y.toVec (z, u) := by
  have hproj_xi : ∀ (W : ScalarPdeVectorField p) (hW : DifferentiableAt ℝ W.toVec (z, u))
      (i : Fin p) (v : (Fin p → ℝ) × ℝ),
      fderiv ℝ (fun q : (Fin p → ℝ) × ℝ ↦ W.xi q.1 q.2 i) (z, u) v =
        (fderiv ℝ W.toVec (z, u) v).1 i := fun W hW i v ↦ by
    let π : (Fin p → ℝ) × ℝ →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (Fin p → ℝ) ℝ)
    simpa [π, toVec, Function.comp_def] using
      congrArg (· v) (π.hasFDerivAt.comp (z, u) hW.hasFDerivAt).fderiv
  have hproj_eta : ∀ (W : ScalarPdeVectorField p) (hW : DifferentiableAt ℝ W.toVec (z, u))
      (v : (Fin p → ℝ) × ℝ),
      fderiv ℝ (fun q : (Fin p → ℝ) × ℝ ↦ W.eta q.1 q.2) (z, u) v =
        (fderiv ℝ W.toVec (z, u) v).2 := fun W hW v ↦ by
    let π : (Fin p → ℝ) × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (Fin p → ℝ) ℝ
    simpa [π, toVec, Function.comp_def] using
      congrArg (· v) (π.hasFDerivAt.comp (z, u) hW.hasFDerivAt).fderiv
  ext i
  · simp only [toVec, lieBracket_xi, actionBase_def, VectorField.lieBracket, Prod.fst_sub,
      Pi.sub_apply]
    change fderiv ℝ (fun q ↦ Y.xi q.1 q.2 i) (z, u) (X.toVec (z, u)) -
        fderiv ℝ (fun q ↦ X.xi q.1 q.2 i) (z, u) (Y.toVec (z, u)) =
      (fderiv ℝ Y.toVec (z, u) (X.toVec (z, u))).1 i -
        (fderiv ℝ X.toVec (z, u) (Y.toVec (z, u))).1 i
    rw [hproj_xi Y hY i (X.toVec (z, u)), hproj_xi X hX i (Y.toVec (z, u))]
  · simp only [toVec, lieBracket_eta, actionBase_def, VectorField.lieBracket, Prod.snd_sub]
    change fderiv ℝ (fun q ↦ Y.eta q.1 q.2) (z, u) (X.toVec (z, u)) -
        fderiv ℝ (fun q ↦ X.eta q.1 q.2) (z, u) (Y.toVec (z, u)) =
      (fderiv ℝ Y.toVec (z, u) (X.toVec (z, u))).2 -
        (fderiv ℝ X.toVec (z, u) (Y.toVec (z, u))).2
    rw [hproj_eta Y hY (X.toVec (z, u)), hproj_eta X hX (Y.toVec (z, u))]

/-- Smooth scalar PDE point vector fields are closed under `lieBracket`. -/
theorem IsSmooth.lieBracket (hX : X.IsSmooth) (hY : Y.IsSmooth) : (X.lieBracket Y).IsSmooth := by
  rw [isSmooth_iff_toVec] at hX hY ⊢
  have heq : (X.lieBracket Y).toVec = VectorField.lieBracket ℝ X.toVec Y.toVec :=
    funext fun q ↦ toVec_lieBracket_eq (hX.differentiable (by simp) q)
      (hY.differentiable (by simp) q)
  rw [heq]; exact hX.lieBracket_vectorField hY (by simp)

/-- **Action commutator theorem**: `[X, Y](F) = X(Y(F)) - Y(X(F))` for smooth `X, Y` and `C²` `F`.
-/
theorem actionBase_lieBracket (hX : X.IsSmooth) (hY : Y.IsSmooth)
    (hF : ContDiffAt ℝ 2 F (z, u)) :
    (X.lieBracket Y).actionBase F z u =
      X.actionBase (fun q ↦ Y.actionBase F q.1 q.2) z u -
        Y.actionBase (fun q ↦ X.actionBase F q.1 q.2) z u := by
  have hXd := (isSmooth_iff_toVec.mp hX).differentiable (by simp) (z, u)
  have hYd := (isSmooth_iff_toVec.mp hY).differentiable (by simp) (z, u)
  have hbr := toVec_lieBracket_eq hXd hYd
  change fderiv ℝ F (z, u) ((X.lieBracket Y).toVec (z, u)) = _
  rw [hbr, VectorField.fderiv_apply_lieBracket hF (by simp) hXd hYd]; rfl

/-- Smooth specialization of `actionBase_lieBracket` for `ContDiff ℝ ∞ F`. -/
theorem actionBase_lieBracket_of_contDiff (hX : X.IsSmooth) (hY : Y.IsSmooth)
    (hF : ContDiff ℝ ∞ F) (z : Fin p → ℝ) (u : ℝ) :
    (X.lieBracket Y).actionBase F z u =
      X.actionBase (fun q ↦ Y.actionBase F q.1 q.2) z u -
        Y.actionBase (fun q ↦ X.actionBase F q.1 q.2) z u :=
  actionBase_lieBracket hX hY ((hF.of_le (by simp)).contDiffAt)

/-- **Jacobi identity** for smooth scalar PDE point vector fields. -/
theorem lieBracket_jacobi (hX : X.IsSmooth) (hY : Y.IsSmooth) (hZ : Z.IsSmooth) :
    X.lieBracket (Y.lieBracket Z) + Y.lieBracket (Z.lieBracket X) +
      Z.lieBracket (X.lieBracket Y) = 0 := by
  have hYZ := hY.lieBracket hZ; have hZX := hZ.lieBracket hX; have hXY := hX.lieBracket hY
  rw [isSmooth_iff_toVec] at hX hY hZ hYZ hZX hXY
  have hvec : ∀ q : (Fin p → ℝ) × ℝ,
      (X.lieBracket (Y.lieBracket Z)).toVec q + (Y.lieBracket (Z.lieBracket X)).toVec q +
        (Z.lieBracket (X.lieBracket Y)).toVec q = 0 := fun q ↦ by
    have eYZ : (Y.lieBracket Z).toVec = VectorField.lieBracket ℝ Y.toVec Z.toVec :=
      funext fun r ↦ toVec_lieBracket_eq (hY.differentiable (by simp) r)
        (hZ.differentiable (by simp) r)
    have eZX : (Z.lieBracket X).toVec = VectorField.lieBracket ℝ Z.toVec X.toVec :=
      funext fun r ↦ toVec_lieBracket_eq (hZ.differentiable (by simp) r)
        (hX.differentiable (by simp) r)
    have eXY : (X.lieBracket Y).toVec = VectorField.lieBracket ℝ X.toVec Y.toVec :=
      funext fun r ↦ toVec_lieBracket_eq (hX.differentiable (by simp) r)
        (hY.differentiable (by simp) r)
    rw [toVec_lieBracket_eq (hX.differentiable (by simp) q) (hYZ.differentiable (by simp) q),
      toVec_lieBracket_eq (hY.differentiable (by simp) q) (hZX.differentiable (by simp) q),
      toVec_lieBracket_eq (hZ.differentiable (by simp) q) (hXY.differentiable (by simp) q),
      eYZ, eZX, eXY,
      VectorField.leibniz_identity_lieBracket (𝕜 := ℝ) (n := ∞) (by simp) hX.contDiffAt
        hY.contDiffAt hZ.contDiffAt,
      VectorField.lieBracket_swap (V := VectorField.lieBracket ℝ X.toVec Y.toVec) (W := Z.toVec)]
    have hswap : VectorField.lieBracket ℝ X.toVec Z.toVec =
        -VectorField.lieBracket ℝ Z.toVec X.toVec := funext fun r ↦ VectorField.lieBracket_swap
    have hneg : VectorField.lieBracket ℝ Y.toVec (-VectorField.lieBracket ℝ Z.toVec X.toVec) q =
        -VectorField.lieBracket ℝ Y.toVec (VectorField.lieBracket ℝ Z.toVec X.toVec) q := by
      simpa using VectorField.lieBracket_const_smul_right (V := Y.toVec) (c := (-1 : ℝ))
        (eZX ▸ hZX.differentiable (by simp) q)
    rw [hswap, hneg]; abel
  ext z u i
  · simpa [toVec] using congrFun (congrArg Prod.fst (hvec (z, u))) i
  · simpa [toVec] using congrArg Prod.snd (hvec (z, u))

/-- **Govinder's invariant-inheritance theorem**: if `[X, Y] = c • Y` and `F` is a `C²` invariant
of `Y` (`Y(F) = 0`), then `X(F)` is also an invariant of `Y` (`Y(X(F)) = 0`). -/
theorem actionBase_eq_zero_of_lieBracket_eq_smul {c : ℝ} (hX : X.IsSmooth) (hY : Y.IsSmooth)
    (hF : ContDiff ℝ 2 F) (hbr : X.lieBracket Y = c • Y)
    (hinv : ∀ z u, Y.actionBase F z u = 0) :
    ∀ z u, Y.actionBase (fun q ↦ X.actionBase F q.1 q.2) z u = 0 := by
  intro z u
  have hcomm := actionBase_lieBracket hX hY (hF.contDiffAt (x := (z, u)))
  have hYF : (fun q : (Fin p → ℝ) × ℝ ↦ Y.actionBase F q.1 q.2) = 0 :=
    funext fun q ↦ hinv q.1 q.2
  rw [hbr, actionBase_smul_left, hinv z u, mul_zero, hYF, actionBase_zero_right, zero_sub,
    zero_eq_neg] at hcomm
  exact hcomm

/-- Smooth specialization of `actionBase_eq_zero_of_lieBracket_eq_smul` for `ContDiff ℝ ∞ F`. -/
theorem actionBase_eq_zero_of_lieBracket_eq_smul_of_contDiff {c : ℝ} (hX : X.IsSmooth)
    (hY : Y.IsSmooth) (hF : ContDiff ℝ ∞ F) (hbr : X.lieBracket Y = c • Y)
    (hinv : ∀ z u, Y.actionBase F z u = 0) :
    ∀ z u, Y.actionBase (fun q ↦ X.actionBase F q.1 q.2) z u = 0 :=
  actionBase_eq_zero_of_lieBracket_eq_smul hX hY (hF.of_le (by simp)) hbr hinv

end ScalarPdeVectorField

/-! ### 3. Canonical scalar 1/2/3-jets and cubic Taylor polynomial realization -/

/-- Canonical first-order scalar jet space `(z, u, u₁)` in `p` independent variables. -/
abbrev ScalarJet1 (p : ℕ) := (Fin p → ℝ) × ℝ × (Fin p → ℝ)

/-- Canonical second-order scalar jet space `(z, u, u₁, u₂)` in `p` independent variables. -/
abbrev ScalarJet2 (p : ℕ) := (Fin p → ℝ) × ℝ × (Fin p → ℝ) × (Fin p → Fin p → ℝ)

/-- Canonical third-order scalar jet space `(z, u, u₁, u₂, u₃)` in `p` independent variables. -/
abbrev ScalarJet3 (p : ℕ) :=
  (Fin p → ℝ) × ℝ × (Fin p → ℝ) × (Fin p → Fin p → ℝ) × (Fin p → Fin p → Fin p → ℝ)

section ScalarJets
variable {p : ℕ}

/-- First-order jet extension `j¹u(z) = (z, u(z), ∂u(z))` of `u : (Fin p → ℝ) → ℝ`. -/
noncomputable def jet1Ext (u : (Fin p → ℝ) → ℝ) (z : Fin p → ℝ) : ScalarJet1 p :=
  (z, u z, fun i ↦ spatialPartial i u z)

/-- Second-order jet extension `j²u(z) = (z, u(z), ∂u(z), ∂²u(z))` of `u : (Fin p → ℝ) → ℝ`. -/
noncomputable def jet2Ext (u : (Fin p → ℝ) → ℝ) (z : Fin p → ℝ) : ScalarJet2 p :=
  (z, u z, (fun i ↦ spatialPartial i u z), fun i j ↦ spatialPartial i (spatialPartial j u) z)

/-- Third-order jet extension `j³u(z) = (z, u(z), ∂u(z), ∂²u(z), ∂³u(z))` of
`u : (Fin p → ℝ) → ℝ`. -/
noncomputable def jet3Ext (u : (Fin p → ℝ) → ℝ) (z : Fin p → ℝ) : ScalarJet3 p :=
  (z, u z, (fun i ↦ spatialPartial i u z), (fun i j ↦ spatialPartial i (spatialPartial j u) z),
    fun i j k ↦ spatialPartial i (spatialPartial j (spatialPartial k u)) z)

lemma jet1Ext_def (u : (Fin p → ℝ) → ℝ) (z : Fin p → ℝ) :
    jet1Ext u z = (z, u z, fun i ↦ spatialPartial i u z) := by rfl

lemma jet2Ext_def (u : (Fin p → ℝ) → ℝ) (z : Fin p → ℝ) :
    jet2Ext u z = (z, u z, (fun i ↦ spatialPartial i u z),
      fun i j ↦ spatialPartial i (spatialPartial j u) z) := by rfl

lemma jet3Ext_def (u : (Fin p → ℝ) → ℝ) (z : Fin p → ℝ) :
    jet3Ext u z = (z, u z, (fun i ↦ spatialPartial i u z),
      (fun i j ↦ spatialPartial i (spatialPartial j u) z),
      fun i j k ↦ spatialPartial i (spatialPartial j (spatialPartial k u)) z) := by rfl

/-- Symmetry condition on second- and third-order jet arrays `(u₂, u₃)`. -/
def IsSymmJet3 (u₂ : Fin p → Fin p → ℝ) (u₃ : Fin p → Fin p → Fin p → ℝ) : Prop :=
  (∀ i j, u₂ i j = u₂ j i) ∧ (∀ i j k, u₃ i j k = u₃ j i k ∧ u₃ i j k = u₃ i k j)

@[simp, grind =] lemma isSymmJet3_iff {u₂ : Fin p → Fin p → ℝ}
    {u₃ : Fin p → Fin p → Fin p → ℝ} :
    IsSymmJet3 u₂ u₃ ↔
      (∀ i j, u₂ i j = u₂ j i) ∧ (∀ i j k, u₃ i j k = u₃ j i k ∧ u₃ i j k = u₃ i k j) := by rfl

/-- If `u` is `C³` at `z`, then the second- and third-order arrays of `jet3Ext u z` satisfy
`IsSymmJet3`. -/
theorem isSymmJet3_jet3Ext {u : (Fin p → ℝ) → ℝ} {z : Fin p → ℝ} (hu : ContDiffAt ℝ 3 u z) :
    IsSymmJet3 (jet3Ext u z).2.2.2.1 (jet3Ext u z).2.2.2.2 := by
  have hu2 : ContDiffAt ℝ 2 u z := hu.of_le (by norm_num)
  refine ⟨fun i j ↦ spatialPartial_comm i j hu2, fun i j k ↦ ⟨?_, ?_⟩⟩
  · exact spatialPartial_comm i j (contDiffAt_spatialPartial (n := 2) k hu)
  · refine spatialPartial_congr_nhds i ?_
    exact (hu2.eventually (by norm_num)).mono fun w hw ↦ spatialPartial_comm j k hw

private def taylorLin (z₀ : Fin p → ℝ) (v₁ : Fin p → ℝ) (z : Fin p → ℝ) : ℝ :=
  ∑ a : Fin p, v₁ a * (z a - z₀ a)

private noncomputable def taylorQuad (z₀ : Fin p → ℝ) (v₂ : Fin p → Fin p → ℝ)
    (z : Fin p → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, v₂ a b * ((z a - z₀ a) * (z b - z₀ b))

private noncomputable def taylorCubic (z₀ : Fin p → ℝ) (v₃ : Fin p → Fin p → Fin p → ℝ)
    (z : Fin p → ℝ) : ℝ :=
  (1 / 6 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p,
    v₃ a b c * ((z a - z₀ a) * ((z b - z₀ b) * (z c - z₀ c)))

private lemma contDiff_coord_sub (a : Fin p) (z₀ : Fin p → ℝ) :
    ContDiff ℝ ∞ (fun z : Fin p → ℝ ↦ z a - z₀ a) :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) a).contDiff).sub contDiff_const

private lemma contDiff_taylorLin (z₀ : Fin p → ℝ) (v₁ : Fin p → ℝ) :
    ContDiff ℝ ∞ (taylorLin z₀ v₁) :=
  ContDiff.sum fun a _ ↦ contDiff_const.mul (contDiff_coord_sub a z₀)

private lemma contDiff_taylorQuad (z₀ : Fin p → ℝ) (v₂ : Fin p → Fin p → ℝ) :
    ContDiff ℝ ∞ (taylorQuad z₀ v₂) :=
  contDiff_const.mul <| ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦
    contDiff_const.mul ((contDiff_coord_sub a z₀).mul (contDiff_coord_sub b z₀))

private lemma contDiff_taylorCubic (z₀ : Fin p → ℝ) (v₃ : Fin p → Fin p → Fin p → ℝ) :
    ContDiff ℝ ∞ (taylorCubic z₀ v₃) :=
  contDiff_const.mul <| ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦ ContDiff.sum fun c _ ↦
    contDiff_const.mul ((contDiff_coord_sub a z₀).mul
      ((contDiff_coord_sub b z₀).mul (contDiff_coord_sub c z₀)))

private lemma spatialPartial_taylorLin (i : Fin p) (z₀ : Fin p → ℝ) (v₁ : Fin p → ℝ) :
    spatialPartial i (taylorLin z₀ v₁) = fun _ ↦ v₁ i := by
  funext z
  have hd : ∀ a : Fin p, DifferentiableAt ℝ (fun w : Fin p → ℝ ↦ v₁ a * (w a - z₀ a)) z :=
    fun a ↦ (contDiff_const.mul (contDiff_coord_sub a z₀)).differentiable (by simp) z
  change spatialPartial i (fun w ↦ ∑ a : Fin p, v₁ a * (w a - z₀ a)) z = v₁ i
  rw [spatialPartial_sum i Finset.univ _ (fun a _ ↦ hd a)]
  simp only [spatialPartial_smul, spatialPartial_sub_const_coord, Pi.single_apply, mul_ite,
    mul_one, mul_zero]; simp

private lemma spatialPartial_taylorQuad (j : Fin p) (z₀ : Fin p → ℝ) {v₂ : Fin p → Fin p → ℝ}
    (hsym : ∀ a b, v₂ a b = v₂ b a) :
    spatialPartial j (taylorQuad z₀ v₂) = taylorLin z₀ (v₂ j) := by
  funext z
  have hc : ∀ a : Fin p, DifferentiableAt ℝ (fun w : Fin p → ℝ ↦ w a - z₀ a) z :=
    fun a ↦ (contDiff_coord_sub a z₀).differentiable (by simp) z
  have hprod : ∀ a b : Fin p,
      DifferentiableAt ℝ (fun w : Fin p → ℝ ↦ v₂ a b * ((w a - z₀ a) * (w b - z₀ b))) z :=
    fun a b ↦ ((hc a).mul (hc b)).const_mul (v₂ a b)
  change spatialPartial j (fun w ↦ (1 / 2 : ℝ) *
      ∑ a : Fin p, ∑ b : Fin p, v₂ a b * ((w a - z₀ a) * (w b - z₀ b))) z = _
  rw [spatialPartial_smul,
    spatialPartial_sum j Finset.univ _ (fun a _ ↦ DifferentiableAt.fun_sum fun b _ ↦ hprod a b)]
  have hterm : ∀ a b : Fin p,
      spatialPartial j (fun w ↦ v₂ a b * ((w a - z₀ a) * (w b - z₀ b))) z =
        v₂ a b * ((Pi.single j (1 : ℝ) : Fin p → ℝ) a * (z b - z₀ b) +
          (z a - z₀ a) * (Pi.single j (1 : ℝ) : Fin p → ℝ) b) := fun a b ↦ by
    rw [spatialPartial_smul, spatialPartial_mul j (hc a) (hc b),
      spatialPartial_sub_const_coord, spatialPartial_sub_const_coord]
  simp_rw [spatialPartial_sum j Finset.univ _ (fun b _ ↦ hprod _ b), hterm, mul_add,
    Finset.sum_add_distrib]
  have s1 : (∑ a : Fin p, ∑ b : Fin p,
      v₂ a b * ((Pi.single j (1 : ℝ) : Fin p → ℝ) a * (z b - z₀ b))) =
      ∑ b : Fin p, v₂ j b * (z b - z₀ b) := by
    simp [Pi.single_apply]
  have s2 : (∑ a : Fin p, ∑ b : Fin p,
      v₂ a b * ((z a - z₀ a) * (Pi.single j (1 : ℝ) : Fin p → ℝ) b)) =
      ∑ a : Fin p, v₂ j a * (z a - z₀ a) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [Pi.single_apply, hsym a j]
  rw [s1, s2, taylorLin]; ring

private lemma spatialPartial_taylorCubic (k : Fin p) (z₀ : Fin p → ℝ)
    {v₃ : Fin p → Fin p → Fin p → ℝ}
    (hsym : ∀ a b c, v₃ a b c = v₃ b a c ∧ v₃ a b c = v₃ a c b) :
    spatialPartial k (taylorCubic z₀ v₃) = taylorQuad z₀ (v₃ k) := by
  funext z
  have hc : ∀ a : Fin p, DifferentiableAt ℝ (fun w : Fin p → ℝ ↦ w a - z₀ a) z :=
    fun a ↦ (contDiff_coord_sub a z₀).differentiable (by simp) z
  have hprod : ∀ a b c : Fin p, DifferentiableAt ℝ
      (fun w : Fin p → ℝ ↦ v₃ a b c * ((w a - z₀ a) * ((w b - z₀ b) * (w c - z₀ c)))) z :=
    fun a b c ↦ ((hc a).mul ((hc b).mul (hc c))).const_mul (v₃ a b c)
  change spatialPartial k (fun w ↦ (1 / 6 : ℝ) * ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p,
      v₃ a b c * ((w a - z₀ a) * ((w b - z₀ b) * (w c - z₀ c)))) z = _
  rw [spatialPartial_smul,
    spatialPartial_sum k Finset.univ _ (fun a _ ↦ DifferentiableAt.fun_sum fun b _ ↦
      DifferentiableAt.fun_sum fun c _ ↦ hprod a b c)]
  have hterm : ∀ a b c : Fin p,
      spatialPartial k (fun w ↦ v₃ a b c * ((w a - z₀ a) * ((w b - z₀ b) * (w c - z₀ c)))) z =
        v₃ a b c * ((Pi.single k (1 : ℝ) : Fin p → ℝ) a * ((z b - z₀ b) * (z c - z₀ c)) +
          (z a - z₀ a) * ((Pi.single k (1 : ℝ) : Fin p → ℝ) b * (z c - z₀ c) +
            (z b - z₀ b) * (Pi.single k (1 : ℝ) : Fin p → ℝ) c)) := fun a b c ↦ by
    rw [spatialPartial_smul]; congr 1
    have hbc : spatialPartial k (fun w ↦ (w b - z₀ b) * (w c - z₀ c)) z =
        (Pi.single k (1 : ℝ) : Fin p → ℝ) b * (z c - z₀ c) +
          (z b - z₀ b) * (Pi.single k (1 : ℝ) : Fin p → ℝ) c := by
      rw [spatialPartial_mul k (hc b) (hc c), spatialPartial_sub_const_coord,
        spatialPartial_sub_const_coord]
    rw [spatialPartial_mul k (hc a) ((hc b).mul (hc c))
      (v := fun w ↦ (w b - z₀ b) * (w c - z₀ c)), spatialPartial_sub_const_coord, hbc]
  have hterm1 : ∀ a b : Fin p,
      spatialPartial k (fun w ↦ ∑ c : Fin p,
        v₃ a b c * ((w a - z₀ a) * ((w b - z₀ b) * (w c - z₀ c)))) z =
        ∑ c : Fin p, v₃ a b c *
          ((Pi.single k (1 : ℝ) : Fin p → ℝ) a * ((z b - z₀ b) * (z c - z₀ c)) +
          (z a - z₀ a) * ((Pi.single k (1 : ℝ) : Fin p → ℝ) b * (z c - z₀ c) +
            (z b - z₀ b) * (Pi.single k (1 : ℝ) : Fin p → ℝ) c)) := fun a b ↦ by
    rw [spatialPartial_sum k Finset.univ _ fun c _ ↦ hprod a b c]
    exact Finset.sum_congr rfl fun c _ ↦ hterm a b c
  have hterm2 : ∀ a : Fin p,
      spatialPartial k (fun w ↦ ∑ b : Fin p, ∑ c : Fin p,
        v₃ a b c * ((w a - z₀ a) * ((w b - z₀ b) * (w c - z₀ c)))) z =
        ∑ b : Fin p, ∑ c : Fin p, v₃ a b c *
          ((Pi.single k (1 : ℝ) : Fin p → ℝ) a * ((z b - z₀ b) * (z c - z₀ c)) +
          (z a - z₀ a) * ((Pi.single k (1 : ℝ) : Fin p → ℝ) b * (z c - z₀ c) +
            (z b - z₀ b) * (Pi.single k (1 : ℝ) : Fin p → ℝ) c)) := fun a ↦ by
    rw [spatialPartial_sum k Finset.univ _ fun b _ ↦ DifferentiableAt.fun_sum fun c _ ↦ hprod a b c]
    exact Finset.sum_congr rfl fun b _ ↦ hterm1 a b
  simp_rw [hterm2, mul_add, Finset.sum_add_distrib]
  have s1 : (∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p,
      v₃ a b c * ((Pi.single k (1 : ℝ) : Fin p → ℝ) a * ((z b - z₀ b) * (z c - z₀ c)))) =
      ∑ b : Fin p, ∑ c : Fin p, v₃ k b c * ((z b - z₀ b) * (z c - z₀ c)) := by
    simp [Pi.single_apply]
  have s2 : (∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p,
      v₃ a b c * ((z a - z₀ a) * ((Pi.single k (1 : ℝ) : Fin p → ℝ) b * (z c - z₀ c)))) =
      ∑ a : Fin p, ∑ c : Fin p, v₃ k a c * ((z a - z₀ a) * (z c - z₀ c)) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp [Pi.single_apply, (hsym a k c).1]
  have s3 : (∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p,
      v₃ a b c * ((z a - z₀ a) * ((z b - z₀ b) * (Pi.single k (1 : ℝ) : Fin p → ℝ) c))) =
      ∑ a : Fin p, ∑ b : Fin p, v₃ k a b * ((z a - z₀ a) * (z b - z₀ b)) := by
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp [Pi.single_apply, (hsym a b k).2, (hsym a k b).1]
  rw [s1, s2, s3, taylorQuad]; ring

/-- **Cubic Taylor realization theorem**: a point `(z₀, u₀, u₁, u₂, u₃)` in `ScalarJet3 p` is
realized as `jet3Ext u z₀` for a smooth (`C^∞`) field `u : (Fin p → ℝ) → ℝ` if and only if
`IsSymmJet3 u₂ u₃` holds. -/
theorem exists_contDiff_jet3Ext_eq (z₀ : Fin p → ℝ) (u₀ : ℝ) (u₁ : Fin p → ℝ)
    (u₂ : Fin p → Fin p → ℝ) (u₃ : Fin p → Fin p → Fin p → ℝ) :
    (∃ u : (Fin p → ℝ) → ℝ, ContDiff ℝ ∞ u ∧ jet3Ext u z₀ = (z₀, u₀, u₁, u₂, u₃)) ↔
      IsSymmJet3 u₂ u₃ := by
  constructor
  · rintro ⟨u, hu, hext⟩
    have hsym := isSymmJet3_jet3Ext ((hu.of_le (by simp)).contDiffAt (x := z₀))
    simpa [hext] using hsym
  · intro ⟨h2, h3⟩
    let u : (Fin p → ℝ) → ℝ := fun z ↦
      (u₀ + taylorLin z₀ u₁ z + taylorQuad z₀ u₂ z) + taylorCubic z₀ u₃ z
    have hu : ContDiff ℝ ∞ u :=
      ((contDiff_const.add (contDiff_taylorLin z₀ u₁)).add
        (contDiff_taylorQuad z₀ u₂)).add (contDiff_taylorCubic z₀ u₃)
    have hlin0 : ∀ (v₁ : Fin p → ℝ), taylorLin z₀ v₁ z₀ = 0 := fun v₁ ↦ by simp [taylorLin]
    have hquad0 : ∀ (v₂ : Fin p → Fin p → ℝ), taylorQuad z₀ v₂ z₀ = 0 := fun v₂ ↦ by
      simp [taylorQuad]
    have hcub0 : taylorCubic z₀ u₃ z₀ = 0 := by simp [taylorCubic]
    have hd1 : ∀ k : Fin p, spatialPartial k u =
        fun z ↦ u₁ k + taylorLin z₀ (u₂ k) z + taylorQuad z₀ (u₃ k) z := fun k ↦ by
      funext z
      have h01 : DifferentiableAt ℝ (fun w ↦ u₀ + taylorLin z₀ u₁ w) z :=
        (contDiff_const.add (contDiff_taylorLin z₀ u₁)).differentiable (by simp) z
      have h2' : DifferentiableAt ℝ (taylorQuad z₀ u₂) z :=
        (contDiff_taylorQuad z₀ u₂).differentiable (by simp) z
      have h3' : DifferentiableAt ℝ (taylorCubic z₀ u₃) z :=
        (contDiff_taylorCubic z₀ u₃).differentiable (by simp) z
      have h012 : DifferentiableAt ℝ (fun w ↦ u₀ + taylorLin z₀ u₁ w + taylorQuad z₀ u₂ w) z :=
        h01.add h2'
      change spatialPartial k (fun w ↦ (u₀ + taylorLin z₀ u₁ w + taylorQuad z₀ u₂ w) +
        taylorCubic z₀ u₃ w) z = _
      rw [spatialPartial_add k h012 h3', spatialPartial_add k h01 h2',
        spatialPartial_add k (differentiableAt_const u₀)
          ((contDiff_taylorLin z₀ u₁).differentiable (by simp) z),
        spatialPartial_const, zero_add,
        congrFun (spatialPartial_taylorLin k z₀ u₁) z,
        congrFun (spatialPartial_taylorQuad k z₀ h2) z,
        congrFun (spatialPartial_taylorCubic k z₀ h3) z]
    have hd2 : ∀ j k : Fin p, spatialPartial j (spatialPartial k u) =
        fun z ↦ u₂ k j + taylorLin z₀ (u₃ k j) z := fun j k ↦ by
      rw [hd1 k]; funext z
      have h1 : DifferentiableAt ℝ (fun w ↦ u₁ k + taylorLin z₀ (u₂ k) w) z :=
        (contDiff_const.add (contDiff_taylorLin z₀ (u₂ k))).differentiable (by simp) z
      have h2' : DifferentiableAt ℝ (taylorQuad z₀ (u₃ k)) z :=
        (contDiff_taylorQuad z₀ (u₃ k)).differentiable (by simp) z
      rw [spatialPartial_add j h1 h2',
        spatialPartial_add j (differentiableAt_const (u₁ k))
          ((contDiff_taylorLin z₀ (u₂ k)).differentiable (by simp) z),
        spatialPartial_const, zero_add,
        congrFun (spatialPartial_taylorLin j z₀ (u₂ k)) z,
        congrFun (spatialPartial_taylorQuad j z₀ fun a b ↦ (h3 k a b).2) z]
    have hd3 : ∀ i j k : Fin p,
        spatialPartial i (spatialPartial j (spatialPartial k u)) z₀ = u₃ i j k := fun i j k ↦ by
      rw [hd2 j k,
        spatialPartial_add i (differentiableAt_const (u₂ k j))
          ((contDiff_taylorLin z₀ (u₃ k j)).differentiable (by simp) z₀),
        spatialPartial_const, zero_add,
        congrFun (spatialPartial_taylorLin i z₀ (u₃ k j)) z₀,
        (h3 i j k).1, (h3 j i k).2, (h3 j k i).1]
    refine ⟨u, hu, ?_⟩
    simp only [jet3Ext_def, Prod.mk.injEq, true_and]
    refine ⟨by simp [u, hlin0, hquad0, hcub0], ?_, ?_, ?_⟩
    · funext k; rw [hd1 k]; simp [hlin0, hquad0]
    · funext j k; rw [hd2 j k]; simp [hlin0, h2 j k]
    · funext i j k; exact hd3 i j k

end ScalarJets

end Manifold
