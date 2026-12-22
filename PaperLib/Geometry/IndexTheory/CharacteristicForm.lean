/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import TauCeti.Geometry.Manifold.DeRham.Map
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.Riemannian.VolumeForm
public import TauCeti.RingTheory.PowerSeries.CharacteristicSeries
public import TauCeti.RingTheory.PowerSeries.Log.Basic
public import TauCeti.RingTheory.PowerSeries.Log.Eval
public import TauCeti.RingTheory.PowerSeries.Log.PiTopology

import TauCeti.Geometry.Manifold.DeRham.Circle
import TauCeti.Geometry.Manifold.DeRham.NormedSpace
import TauCeti.Geometry.Manifold.DeRham.Sphere
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.LinearAlgebra.ExteriorPower.Basis

/-!
# De Rham Invariants, Chern–Gauss–Bonnet Euler Density, and Chern–Weil Genera

Pure-formalization under standard Lean axioms of de Rham Betti numbers, Euler characteristic, and
Lefschetz numbers; the
`O(2r)`-invariant Chern–Gauss–Bonnet Euler density; and `SO(4k)`-invariant Chern–Weil genus
densities (`L`, `Â`, `p_1`), with concrete evaluations and sharpness witnesses.

## Main declarations

- `TauCeti.deRhamBetti`, `TauCeti.deRhamEulerChar`, `TauCeti.deRhamLefschetzNumber`,
  `TauCeti.contMDiff_circle_neg`, diffeomorphism invariance, `L_dR(id) = χ_dR`, and evaluations
  on normed spaces, `Sⁿ`, `Circle`.
- `TauCeti.chernGaussBonnetDensity`, `O(2r)`-invariance, dims `0` & `2`, constant-curvature /
  sphere formulas, and the non-compact Euclidean counterexample.
- `TauCeti.topExteriorCoeff`, `TauCeti.curvatureTwoFormMatrix`, `TauCeti.chernWeilGenusForm`,
  `TauCeti.chernWeilGenusDensity`, `TauCeti.hirzebruchLDensity`, `TauCeti.aHatDensity`,
  `TauCeti.firstPontryaginDensity`, `SO(4k)`-invariance, orientation reversal, `S^{4k}` vanishing,
  and `L_1 = (1/3) p_1 = -8 Â_1`.
-/

public section
noncomputable section

open Bundle CovariantDerivative MeasureTheory Module
open scoped ContDiff InnerProductSpace Manifold Matrix

namespace TauCeti

/-! ### 1. De Rham Betti numbers, Euler characteristic, and Lefschetz number -/

section DeRhamInvariants
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M]
/-- The `k`-th **de Rham Betti number** `b_k(M) = dim_ℝ H^k_dR(M)` of a `C²` manifold `M`. -/
def deRhamBetti (k : ℕ) : ℕ := Module.finrank ℝ (deRhamCohomology I M k)

/-- Definitional unfolding of `TauCeti.deRhamBetti`. -/
theorem deRhamBetti_def (k : ℕ) : deRhamBetti I M k = finrank ℝ (deRhamCohomology I M k) := by rfl

/-- Above `dim E`, every de Rham Betti number vanishes. -/
theorem deRhamBetti_eq_zero_of_lt [FiniteDimensional ℝ E] {k : ℕ} (hk : Module.finrank ℝ E < k) :
    deRhamBetti I M k = 0 := by
  let _ := subsingleton_deRhamCohomology_of_finrank_lt I M hk; exact finrank_zero_of_subsingleton

/-- The **de Rham Euler characteristic** `χ_dR(M) = ∑_{k=0}^{dim E} (-1)^k b_k(M)`. -/
def deRhamEulerChar : ℤ :=
  ∑ k ∈ Finset.range (Module.finrank ℝ E + 1), (-1 : ℤ) ^ k * (deRhamBetti I M k : ℤ)

/-- Definitional unfolding of `TauCeti.deRhamEulerChar`. -/
theorem deRhamEulerChar_def : deRhamEulerChar I M =
    ∑ k ∈ Finset.range (Module.finrank ℝ E + 1), (-1 : ℤ) ^ k * (deRhamBetti I M k : ℤ) := by rfl

private theorem deRhamEulerChar_eq_sum_of_le [FiniteDimensional ℝ E] {N : ℕ}
    (hN : finrank ℝ E ≤ N) :
    deRhamEulerChar I M = ∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (deRhamBetti I M k : ℤ) :=
  Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ by
    simp [deRhamBetti_eq_zero_of_lt I M (k := k) (by rw [Finset.mem_range] at hk; omega)]

/-- **Diffeomorphism invariance of the de Rham Euler characteristic**. -/
theorem deRhamEulerChar_eq_of_diffeomorph [FiniteDimensional ℝ E]
    {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 2 M'] (Φ : M ≃ₘ⟮I, I'⟯ M') :
    deRhamEulerChar I M = deRhamEulerChar I' M' := by
  rw [deRhamEulerChar_eq_sum_of_le I M (le_max_left _ (finrank ℝ E')),
    deRhamEulerChar_eq_sum_of_le I' M' (le_max_right (finrank ℝ E) _)]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [deRhamBetti_def, deRhamBetti_def, (deRhamCohomology.equivOfDiffeomorph Φ k).finrank_eq]

private theorem deRhamCohomology_map_zero_eq_id [PreconnectedSpace M] (f : M → M)
    (hf : ContMDiff I I ∞ f) : deRhamCohomology.map (I := I) (I' := I) f hf 0 = LinearMap.id := by
  ext c; obtain ⟨r, rfl⟩ := deRhamCohomology.exists_eq_const c
  rw [deRhamCohomology.const_eq_mk, deRhamCohomology.map_mk, LinearMap.id_apply]
  congr 1; apply Subtype.ext; apply Subtype.ext; funext x; ext v; simp [Subsingleton.elim v 0]
end DeRhamInvariants
section DeRhamLefschetz
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M]
/-- The **de Rham Lefschetz number** `L_dR(f) = ∑_{k=0}^{dim E} (-1)^k tr(f^* : H^k_dR(M) → ·)`. -/
def deRhamLefschetzNumber (f : M → M) (hf : ContMDiff I I ∞ f) : ℝ :=
  ∑ k ∈ Finset.range (Module.finrank ℝ E + 1),
    (-1 : ℝ) ^ k * LinearMap.trace ℝ _ (deRhamCohomology.map f hf k)

/-- Definitional unfolding of `TauCeti.deRhamLefschetzNumber`. -/
theorem deRhamLefschetzNumber_def (f : M → M) (hf : ContMDiff I I ∞ f) :
    deRhamLefschetzNumber I f hf = ∑ k ∈ Finset.range (Module.finrank ℝ E + 1),
      (-1 : ℝ) ^ k * LinearMap.trace ℝ _ (deRhamCohomology.map f hf k) := by rfl

/-- When all de Rham cohomology groups are finite-dimensional, `L_dR(id) = χ_dR(M)`. -/
theorem deRhamLefschetzNumber_id
    [∀ k, FiniteDimensional ℝ (deRhamCohomology I M k)] :
    deRhamLefschetzNumber I (id : M → M) contMDiff_id = (deRhamEulerChar I M : ℝ) := by
  rw [deRhamLefschetzNumber_def, deRhamEulerChar_def]; push_cast
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [deRhamCohomology.map_id, LinearMap.trace_id, deRhamBetti_def]
end DeRhamLefschetz
section NormedSpaceInvariants
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Any real normed space has de Rham Euler characteristic `1`. -/
theorem deRhamEulerChar_normedSpace : deRhamEulerChar 𝓘(ℝ, E) E = 1 := by
  rw [deRhamEulerChar_def, Finset.sum_eq_single 0 (fun k _ hk ↦ by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    let _ := subsingleton_deRhamCohomology_normedSpace E j
    simp [deRhamBetti_def, Module.finrank_zero_of_subsingleton]) (by simp)]
  simp [deRhamBetti_def, finrank_deRhamCohomology_zero 𝓘(ℝ, E) E]

/-- Any smooth self-map of a real normed space has de Rham Lefschetz number `1`. -/
theorem deRhamLefschetzNumber_normedSpace (f : E → E) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) :
    deRhamLefschetzNumber 𝓘(ℝ, E) f hf = 1 := by
  rw [deRhamLefschetzNumber_def, Finset.sum_eq_single 0 (fun k _ hk ↦ by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    let _ := subsingleton_deRhamCohomology_normedSpace E j
    rw [show deRhamCohomology.map f hf (j + 1) = 0 from
      LinearMap.ext fun _ ↦ Subsingleton.elim _ _, map_zero, mul_zero]) (by simp)]
  have hdim := finrank_deRhamCohomology_zero 𝓘(ℝ, E) E
  let _ : FiniteDimensional ℝ (deRhamCohomology 𝓘(ℝ, E) E 0) := finite_of_finrank_eq_succ hdim
  rw [deRhamCohomology_map_zero_eq_id 𝓘(ℝ, E) E f hf, LinearMap.trace_id, hdim]; simp
end NormedSpaceInvariants
section SphereAndCircleInvariants
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (Module.finrank ℝ E = n + 1)]
/-- For `n ≥ 1`, the unit sphere `Sⁿ` has de Rham Euler characteristic `1 + (-1)^n`. -/
theorem deRhamEulerChar_sphere (hn : 1 ≤ n) :
    deRhamEulerChar (𝓡 n) (Metric.sphere (0 : E) 1) = 1 + (-1 : ℤ) ^ n := by
  rw [deRhamEulerChar_def, finrank_euclideanSpace_fin, ← Finset.sum_subset (s₁ := {0, n})
      (fun k hk ↦ by simp at hk; rw [Finset.mem_range]; omega) fun k _ hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [deRhamBetti_def, finrank_deRhamCohomology_sphere (E := E) (n := n) (by omega) k, hk],
    Finset.sum_pair (by omega : (0 : ℕ) ≠ n)]
  simp [deRhamBetti_def, finrank_deRhamCohomology_sphere (E := E) (n := n) (by omega)]

/-- Every positive even-dimensional sphere `Sⁿ` has de Rham Euler characteristic `2`. -/
theorem deRhamEulerChar_sphere_even (hn : 1 ≤ n) (heven : Even n) :
    deRhamEulerChar (𝓡 n) (Metric.sphere (0 : E) 1) = 2 := by
  rw [deRhamEulerChar_sphere (E := E) hn, heven.neg_one_pow]; norm_num

/-- Every odd-dimensional sphere `Sⁿ` has de Rham Euler characteristic `0`. -/
theorem deRhamEulerChar_sphere_odd (hodd : Odd n) :
    deRhamEulerChar (𝓡 n) (Metric.sphere (0 : E) 1) = 0 := by
  rw [deRhamEulerChar_sphere (E := E) (by have := hodd.pos; omega), hodd.neg_one_pow]; norm_num

/-- For `n ≥ 1`, the identity map on `Sⁿ` has de Rham Lefschetz number `1 + (-1)^n`. -/
theorem deRhamLefschetzNumber_sphere_id (hn : 1 ≤ n) :
    deRhamLefschetzNumber (𝓡 n) (id : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1)
      contMDiff_id = 1 + (-1 : ℝ) ^ n := by
  let _ : ∀ k, FiniteDimensional ℝ (deRhamCohomology (𝓡 n) (Metric.sphere (0 : E) 1) k) := fun k ↦
    if hk : k = 0 ∨ k = n then finite_of_finrank_eq_succ
      (by rw [finrank_deRhamCohomology_sphere (E := E) (n := n) (by omega) k, ite_eq_left hk])
    else by
      rw [not_or] at hk
      let _ := (lt_or_gt_of_ne hk.2).elim
        (subsingleton_deRhamCohomology_sphere (E := E) (Nat.pos_of_ne_zero hk.1))
        (fun _ ↦ subsingleton_deRhamCohomology_of_finrank_lt (𝓡 n) (Metric.sphere (0 : E) 1)
          (by rwa [finrank_euclideanSpace_fin]))
      exact ⟨⟨∅, Subsingleton.elim _ _⟩⟩
  rw [deRhamLefschetzNumber_id (𝓡 n), deRhamEulerChar_sphere (E := E) hn]; push_cast; rfl
end SphereAndCircleInvariants
section CircleLefschetz
attribute [local instance] finrank_real_complex_fact'
private def circleDiffeomorphSphere : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Metric.sphere (0 : ℂ) 1 where
  toFun z := ⟨z.val, z.property⟩; invFun z := ⟨z.val, z.property⟩; left_inv _ := rfl; right_inv _ :=
    rfl
  contMDiff_toFun := contMDiff_coe_sphere.codRestrict_sphere _
  contMDiff_invFun := contMDiff_coe_sphere.codRestrict_sphere _

/-- The unit circle `S¹` has de Rham Euler characteristic `0`. -/
theorem deRhamEulerChar_circle : deRhamEulerChar (𝓡 1) Circle = 0 := by
  rw [deRhamEulerChar_eq_of_diffeomorph (𝓡 1) Circle circleDiffeomorphSphere,
    deRhamEulerChar_sphere (E := ℂ) (n := 1) le_rfl]; norm_num

/-- The antipodal map `z ↦ -z` on `Circle` is smooth. -/
theorem contMDiff_circle_neg : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun z : Circle ↦ -z) := by
  rw [show (fun z : Circle ↦ -z) = fun z : Circle ↦ (-1 : Circle) * z from funext fun _ ↦ by
    ext; simp]; exact contMDiff_mul_left (I := 𝓡 1) (G := Circle) (n := ∞)

private theorem deRhamLefschetzNumber_circle_of_clm (f : Circle → Circle)
    (hf : ContMDiff (𝓡 1) (𝓡 1) ∞ f) (L : ℂ →L[ℝ] ℂ) (c : ℝ)
    (hL : ∀ z : Circle, (f z : ℂ) = L (z : ℂ)) (hplane : ∀ z w : ℂ,
      (L z).re * (L w).im - (L z).im * (L w).re = c * (z.re * w.im - z.im * w.re)) :
    deRhamLefschetzNumber (𝓡 1) f hf = 1 - c := by
  have hcoe : MDifferentiable (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) :=
    (contMDiff_coe_sphere (m := 1)).mdifferentiable one_ne_zero
  have hform : mpullback (𝓡 1) (𝓡 1) f circleAngularForm = c • circleAngularForm := by
    rw [circleAngularForm_def, ← mpullback_comp (hf.mdifferentiable (by simp)) hcoe,
      show (fun z : Circle ↦ (z : ℂ)) ∘ f = L ∘ (fun z : Circle ↦ (z : ℂ)) from funext hL,
      mpullback_comp hcoe L.differentiable.mdifferentiable,
      show mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) L planeAngularForm = c • planeAngularForm by
        funext z; ext v; let w : Fin 1 → ℂ := v; rw [mpullback_apply, mfderiv_eq_fderiv]
        change planeAngularForm (L z) (fun i ↦ fderiv ℝ L z (w i)) = c * planeAngularForm z w
        rw [L.fderiv, planeAngularForm_apply, planeAngularForm_apply]; exact hplane z (w 0),
      mpullback_smul]
  have h0 := finrank_deRhamCohomology_zero (𝓡 1) Circle
  have h1 : finrank ℝ (deRhamCohomology (𝓡 1) Circle 1) = 1 :=
    (deRhamCohomology.equivOfDiffeomorph circleDiffeomorphSphere 1).finrank_eq.trans
      (finrank_deRhamCohomology_sphere_self (E := ℂ) (n := 1) one_pos)
  let _ : FiniteDimensional ℝ (deRhamCohomology (𝓡 1) Circle 0) := finite_of_finrank_eq_succ h0
  let _ : FiniteDimensional ℝ (deRhamCohomology (𝓡 1) Circle 1) := finite_of_finrank_eq_succ h1
  have hmap1 : deRhamCohomology.map f hf 1 = c • LinearMap.id := by
    set α := deRhamCohomology.mk (𝓡 1) 1 circleAngularClosedForm
    have hspan : Submodule.span ℝ {α} = ⊤ := Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_singleton deRhamCohomology.mk_circleAngularClosedForm_ne_zero, h1])
    ext x; obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top : x ∈ _)
    rw [map_smul, show deRhamCohomology.map f hf 1 α = c • α by
      rw [deRhamCohomology.map_mk, ← map_smul]; congr 1; apply Subtype.ext; apply Subtype.ext
      simpa [SmoothForm.mpullback_apply] using hform,
      LinearMap.smul_apply, LinearMap.id_apply, smul_comm]
  rw [deRhamLefschetzNumber_def, finrank_euclideanSpace_fin, Finset.sum_range_succ,
    Finset.sum_range_one, deRhamCohomology_map_zero_eq_id (𝓡 1) Circle f hf, hmap1,
    LinearMap.trace_id, map_smul, LinearMap.trace_id, h0, h1]; simp [sub_eq_add_neg]

/-- Group inversion `z ↦ z⁻¹` on `Circle` has de Rham Lefschetz number `2`. -/
theorem deRhamLefschetzNumber_circle_inv (hf : ContMDiff (𝓡 1) (𝓡 1) ∞ (·⁻¹ : Circle → Circle)) :
    deRhamLefschetzNumber (𝓡 1) (·⁻¹ : Circle → Circle) hf = 2 := by
  rw [deRhamLefschetzNumber_circle_of_clm _ hf Complex.conjCLE.toContinuousLinearMap (-1)
    Circle.coe_inv_eq_conj (fun z w ↦ by simp; ring)]; norm_num

/-- The antipodal map `z ↦ -z` on `Circle` has de Rham Lefschetz number `0`. -/
theorem deRhamLefschetzNumber_circle_neg (hf : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun z : Circle ↦ -z)) :
    deRhamLefschetzNumber (𝓡 1) (fun z : Circle ↦ -z) hf = 0 := by
  rw [deRhamLefschetzNumber_circle_of_clm _ hf (-ContinuousLinearMap.id ℝ ℂ) 1
    (fun z ↦ by simp) (fun z w ↦ by simp)]; norm_num
end CircleLefschetz

/-! ### 2. Chern–Gauss–Bonnet Euler density -/

section ChernGaussBonnetAlgebra
private def pairEven {r : ℕ} (a : Fin r) : Fin (2 * r) := ⟨2 * a.val, by omega⟩

private def pairOdd {r : ℕ} (a : Fin r) : Fin (2 * r) := ⟨2 * a.val + 1, by omega⟩

private def pairEquiv (r : ℕ) : Fin r × Fin 2 ≃ Fin (2 * r) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm r 2))

private theorem pairEquiv_apply {r : ℕ} (a : Fin r) :
    pairEquiv r (a, 0) = pairEven a ∧ pairEquiv r (a, 1) = pairOdd a :=
  ⟨Fin.ext (by simp [pairEquiv, pairEven, mul_comm]),
    Fin.ext (by simp [pairEquiv, pairOdd, mul_comm, add_comm])⟩

private theorem sign_sq {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign σ : ℝ) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private def pairProdMultilinear {V : Type*} [AddCommGroup V] [Module ℝ V] {r : ℕ}
    (B : Fin r → V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : (Fin (2 * r) → V) →ₘₗ[ℝ] ℝ :=
  let F (v : Fin (2 * r) → V) (a : Fin r) : ℝ := B a (v (pairEven a)) (v (pairOdd a))
  have hsplit [DecidableEq (Fin (2 * r))] (v : Fin (2 * r) → V) (i : Fin (2 * r)) :
      ∃ L : V →ₗ[ℝ] ℝ, ∀ z, (∏ a, F (Function.update v i z) a) = L z := by
    obtain ⟨⟨a₀, j₀⟩, rfl⟩ := (pairEquiv r).surjective i
    let P := ∏ a ∈ Finset.univ.erase a₀, F v a
    have hprod (z) : (∏ a, F (Function.update v (pairEquiv r (a₀, j₀)) z) a) =
        F (Function.update v (pairEquiv r (a₀, j₀)) z) a₀ * P := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a₀)]
      refine congrArg _ (Finset.prod_congr rfl fun a ha ↦ ?_)
      have hne {j : Fin 2} : pairEquiv r (a, j) ≠ pairEquiv r (a₀, j₀) :=
        fun h ↦ Finset.ne_of_mem_erase ha (congrArg Prod.fst ((pairEquiv r).injective h))
      dsimp only [F]; rw [← (pairEquiv_apply a).1, ← (pairEquiv_apply a).2,
        Function.update_of_ne hne, Function.update_of_ne hne]
    have h01 : pairEquiv r (a₀, 0) ≠ pairEquiv r (a₀, 1) :=
      fun h ↦ by simpa using congrArg Prod.snd ((pairEquiv r).injective h)
    obtain rfl | rfl : j₀ = 0 ∨ j₀ = 1 := by fin_cases j₀ <;> simp
    · exact ⟨P • (B a₀).flip (v (pairOdd a₀)), fun z ↦ by
        rw [hprod, mul_comm]; dsimp only [F]; rw [← (pairEquiv_apply a₀).1,
          ← (pairEquiv_apply a₀).2, Function.update_self, Function.update_of_ne h01.symm]; rfl⟩
    · exact ⟨P • B a₀ (v (pairEven a₀)), fun z ↦ by
        rw [hprod, mul_comm]; dsimp only [F]; rw [← (pairEquiv_apply a₀).1,
          ← (pairEquiv_apply a₀).2, Function.update_self, Function.update_of_ne h01]; rfl⟩
  { toFun := fun v ↦ ∏ a, F v a
    map_update_add' := fun v i x y ↦ by obtain ⟨L, hL⟩ := hsplit v i; simp [hL]
    map_update_smul' := fun v i c x ↦ by obtain ⟨L, hL⟩ := hsplit v i; simp [hL] }

private theorem orthogonal_transition_matrix {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {n : ℕ} (e f : OrthonormalBasis (Fin n) ℝ V) :
    let A := e.toBasis.toMatrix f
    Aᵀ * A = 1 ∧ A * Aᵀ = 1 ∧ ∀ j : Fin n, f j = ∑ i : Fin n, A i j • e i := by
  intro A
  have hf (j) : f j = ∑ i, A i j • e i := by
    simpa [A, Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis] using
      (e.toBasis.sum_repr (f j)).symm
  have hAtA : Aᵀ * A = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply, ← orthonormal_iff_ite.mp f.orthonormal]
    conv_rhs => rw [hf i, hf j]
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      orthonormal_iff_ite.mp e.orthonormal, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Finset.sum_eq_single k (fun _ _ h ↦ by simp [h]) (by simp)]; simp [mul_comm]
  exact ⟨hAtA, mul_eq_one_comm.mp hAtA, hf⟩

private theorem sum_perm_constant_curvature_kernel (r : ℕ) :
    (∑ ρ : Equiv.Perm (Fin (2 * r)), (Equiv.Perm.sign ρ : ℝ) * ∏ a : Fin r,
      ((if ρ (pairOdd a) = pairOdd a then (1 : ℝ) else 0) *
        (if ρ (pairEven a) = pairEven a then (1 : ℝ) else 0) -
      (if ρ (pairEven a) = pairOdd a then (1 : ℝ) else 0) *
        (if ρ (pairOdd a) = pairEven a then (1 : ℝ) else 0))) = (2 : ℝ) ^ r := by
  classical
  let φ := pairEquiv r; let L (p : Fin r → Equiv.Perm (Fin 2)) := φ.permCongr (.prodCongrRight p)
  have hprod (ρ : Equiv.Perm (Fin (2 * r))) :
      (∏ a : Fin r, ((if ρ (pairOdd a) = pairOdd a then (1 : ℝ) else 0) *
          (if ρ (pairEven a) = pairEven a then (1 : ℝ) else 0) -
        (if ρ (pairEven a) = pairOdd a then (1 : ℝ) else 0) *
          (if ρ (pairOdd a) = pairEven a then (1 : ℝ) else 0))) =
      ∑ p : Fin r → Equiv.Perm (Fin 2), (Equiv.Perm.sign (L p) : ℝ) *
        if ρ = L p then (1 : ℝ) else 0 := by
    rw [show _ = ∏ a : Fin r, ∑ q : Equiv.Perm (Fin 2), (Equiv.Perm.sign q : ℝ) *
        ∏ j : Fin 2, if ρ (φ (a, j)) = φ (a, q j) then (1 : ℝ) else 0 from
      Finset.prod_congr rfl fun a _ ↦ by
        simp only [φ, Equiv.Perm.univ_fin_two, Fin.prod_univ_two,
          Finset.sum_pair (Ne.symm (Equiv.swap_eq_one_iff.not.mpr Fin.zero_ne_one)),
          (pairEquiv_apply a).1, (pairEquiv_apply a).2, Equiv.Perm.coe_one, id_eq,
          Equiv.Perm.sign_one, Units.val_one, Int.cast_one,
          Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1), Units.val_neg, Int.cast_neg,
          Equiv.swap_apply_left, Equiv.swap_apply_right]; ring, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.prod_mul_distrib, show (Equiv.Perm.sign (L p) : ℝ) =
        ∏ a : Fin r, (Equiv.Perm.sign (p a) : ℝ) by
      simp [L, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_prodCongrRight]]
    congr 1; by_cases h : ρ = L p
    · subst h; simp [L]
    · rw [ite_eq_right h]; obtain ⟨x, hx⟩ := not_forall.mp (mt Equiv.ext h)
      obtain ⟨⟨a, j⟩, rfl⟩ := φ.surjective x
      exact Finset.prod_eq_zero (Finset.mem_univ a) (Finset.prod_eq_zero (Finset.mem_univ j)
        (ite_eq_right (by simpa [L] using hx)))
  simp_rw [hprod, Finset.mul_sum]; rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun p _ ↦ show (∑ ρ, (Equiv.Perm.sign ρ : ℝ) *
      ((Equiv.Perm.sign (L p) : ℝ) * if ρ = L p then (1 : ℝ) else 0)) = 1 by
    rw [Finset.sum_eq_single (L p) (fun _ _ h ↦ by simp [h]) (by simp), ite_eq_left rfl, mul_one,
      sign_sq]]
  simp [Fintype.card_perm]
end ChernGaussBonnetAlgebra

section ChernGaussBonnetDensity
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
/-- The **Chern–Gauss–Bonnet Euler density** `e_CGB(x)` on a smooth Riemannian `2r`-manifold. -/
def chernGaussBonnetDensity (r : ℕ) (hdim : Module.finrank ℝ E = 2 * r) (x : M) : ℝ :=
  let e := (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex
    (finCongr ((TauCeti.finrank_tangentSpace (I := I) x).trans hdim))
  (1 / ((2 : ℝ) ^ (3 * r) * Real.pi ^ r * (r.factorial : ℝ))) *
    ∑ σ : Equiv.Perm (Fin (2 * r)), ∑ τ : Equiv.Perm (Fin (2 * r)), (Equiv.Perm.sign σ : ℝ) *
      (Equiv.Perm.sign τ : ℝ) * ∏ a : Fin r, ⟪(leviCivitaConnection I M).curvatureTensor x
        (e (τ ⟨2 * a.val, by omega⟩)) (e (τ ⟨2 * a.val + 1, by omega⟩))
        (e (σ ⟨2 * a.val + 1, by omega⟩)), e (σ ⟨2 * a.val, by omega⟩)⟫_ℝ

/-- Definitional unfolding of `TauCeti.chernGaussBonnetDensity`. -/
theorem chernGaussBonnetDensity_def (r : ℕ) (hdim : Module.finrank ℝ E = 2 * r) (x : M) :
    chernGaussBonnetDensity I M r hdim x =
      let e := (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex
        (finCongr ((TauCeti.finrank_tangentSpace (I := I) x).trans hdim))
      (1 / ((2 : ℝ) ^ (3 * r) * Real.pi ^ r * (r.factorial : ℝ))) *
        ∑ σ : Equiv.Perm (Fin (2 * r)), ∑ τ : Equiv.Perm (Fin (2 * r)), (Equiv.Perm.sign σ : ℝ) *
          (Equiv.Perm.sign τ : ℝ) * ∏ a : Fin r, ⟪(leviCivitaConnection I M).curvatureTensor x
            (e (τ ⟨2 * a.val, by omega⟩)) (e (τ ⟨2 * a.val + 1, by omega⟩))
            (e (σ ⟨2 * a.val + 1, by omega⟩)), e (σ ⟨2 * a.val, by omega⟩)⟫_ℝ := by rfl

/-- **`O(2r)`-invariance of `chernGaussBonnetDensity`**: holds in any orthonormal basis `e`. -/
theorem chernGaussBonnetDensity_eq_of_orthonormalBasis (r : ℕ)
    (hdim : Module.finrank ℝ E = 2 * r) (x : M)
    (e : OrthonormalBasis (Fin (2 * r)) ℝ (TangentSpace I x)) :
    chernGaussBonnetDensity I M r hdim x =
      (1 / ((2 : ℝ) ^ (3 * r) * Real.pi ^ r * (r.factorial : ℝ))) *
        ∑ σ : Equiv.Perm (Fin (2 * r)), ∑ τ : Equiv.Perm (Fin (2 * r)), (Equiv.Perm.sign σ : ℝ) *
          (Equiv.Perm.sign τ : ℝ) * ∏ a : Fin r, ⟪(leviCivitaConnection I M).curvatureTensor x
            (e (τ ⟨2 * a.val, by omega⟩)) (e (τ ⟨2 * a.val + 1, by omega⟩))
            (e (σ ⟨2 * a.val + 1, by omega⟩)), e (σ ⟨2 * a.val, by omega⟩)⟫_ℝ := by
  let e₀ := (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex
    (finCongr ((TauCeti.finrank_tangentSpace (I := I) x).trans hdim))
  let R := (leviCivitaConnection I M).curvatureTensor x; let D := e₀.toBasis.det e
  let S (σ : Equiv.Perm (Fin (2 * r))) : ℝ := (Equiv.Perm.sign σ : ℝ)
  let Mτ (u : Fin (2 * r) → TangentSpace I x) := pairProdMultilinear fun a ↦ LinearMap.mk₂ ℝ
    (fun y z ↦ ⟪R y z (u (pairOdd a)), u (pairEven a)⟫_ℝ) (fun _ _ _ ↦ by simp [inner_add_left])
    (fun _ _ _ ↦ by simp [real_inner_smul_left]) (fun _ _ _ ↦ by simp [inner_add_left])
    (fun _ _ _ ↦ by simp [real_inner_smul_left])
  let Mσ (v : Fin (2 * r) → TangentSpace I x) := pairProdMultilinear fun a ↦ LinearMap.mk₂ ℝ
    (fun z w ↦ ⟪R (v (pairEven a)) (v (pairOdd a)) w, z⟫_ℝ) (fun _ _ _ ↦ by simp [inner_add_right])
    (fun _ _ _ ↦ by simp [real_inner_smul_right]) (fun _ _ _ ↦ by simp [inner_add_left])
    (fun _ _ _ ↦ by simp [real_inner_smul_left])
  have halt (F : (Fin (2 * r) → TangentSpace I x) →ₘₗ[ℝ] ℝ) :
      (∑ σ, S σ * F (e ∘ σ)) = D * (∑ σ, S σ * F (e₀ ∘ σ)) := by
    have hsum (v) : (∑ σ, S σ * F (v ∘ σ)) = F.alternatization v := by
      rw [MultilinearMap.alternatization_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by
        simp only [S, Units.smul_def, zsmul_eq_mul, MultilinearMap.domDomCongr_apply]; rfl
    rw [hsum, hsum]; have h := congrArg (fun f : (TangentSpace I x) [⋀^Fin (2 * r)]→ₗ[ℝ] ℝ ↦ f e)
      (F.alternatization.eq_smul_basis_det e₀.toBasis)
    change F.alternatization e = F.alternatization e₀ * D at h; rw [h, mul_comm]
  have hstep : (∑ σ, ∑ τ, S σ * S τ * Mτ (e ∘ σ) (e ∘ τ)) =
      D ^ 2 * (∑ σ, ∑ τ, S σ * S τ * Mτ (e₀ ∘ σ) (e₀ ∘ τ)) :=
    calc ∑ σ, ∑ τ, S σ * S τ * Mτ (e ∘ σ) (e ∘ τ)
        = ∑ σ, S σ * ∑ τ, S τ * Mτ (e ∘ σ) (e ∘ τ) :=
          Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]; simp only [mul_assoc]
      _ = D * ∑ τ, S τ * ∑ σ, S σ * Mσ (e₀ ∘ τ) (e ∘ σ) := by
          simp_rw [halt (Mτ _), Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun σ _ ↦ by
            change S σ * (D * (S τ * Mτ (e ∘ σ) (e₀ ∘ τ))) =
              D * (S τ * (S σ * Mτ (e ∘ σ) (e₀ ∘ τ))); ring
      _ = D ^ 2 * ∑ σ, ∑ τ, S σ * S τ * Mτ (e₀ ∘ σ) (e₀ ∘ τ) := by
          simp_rw [halt (Mσ _), Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ by
            change D * (S τ * (D * (S σ * Mτ (e₀ ∘ σ) (e₀ ∘ τ)))) =
              D ^ 2 * (S σ * S τ * Mτ (e₀ ∘ σ) (e₀ ∘ τ)); ring
  rw [show D ^ 2 = 1 by
    have h := congrArg Matrix.det (orthogonal_transition_matrix e₀ e).1
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at h
    simpa [D, Module.Basis.det_apply] using h, one_mul] at hstep
  rw [chernGaussBonnetDensity_def]
  exact congrArg ((1 / ((2 : ℝ) ^ (3 * r) * Real.pi ^ r * (r.factorial : ℝ))) * ·) hstep.symm

/-- In dimension `0` (`r = 0`), `chernGaussBonnetDensity` equals `1`. -/
theorem chernGaussBonnetDensity_zero (hdim : Module.finrank ℝ E = 2 * 0) (x : M) :
    chernGaussBonnetDensity I M 0 hdim x = 1 := by rw [chernGaussBonnetDensity_def]; simp

/-- In dimension `2` (`r = 1`), `chernGaussBonnetDensity` equals `Scal(x) / (4π)`. -/
theorem chernGaussBonnetDensity_one (hdim : Module.finrank ℝ E = 2 * 1) (x : M) :
    chernGaussBonnetDensity I M 1 hdim x =
      (leviCivitaConnection I M).scalarCurvature x / (4 * Real.pi) := by
  let C := leviCivitaConnection I M; let R := C.curvatureTensor x
  let e := (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex
    (finCongr ((TauCeti.finrank_tangentSpace (I := I) x).trans hdim))
  have h10 (w z) : ⟪R (e 1) (e 0) w, z⟫_ℝ = -⟪R (e 0) (e 1) w, z⟫_ℝ := by
    change ⟪C.curvatureTensor x (e 1) (e 0) w, z⟫_ℝ = _
    rw [C.curvatureTensor_antisymm x (e 1) (e 0)]; simp [R, inner_neg_left]
  have hswap2 : ⟪R (e 0) (e 1) (e 0), e 1⟫_ℝ = -⟪R (e 0) (e 1) (e 1), e 0⟫_ℝ := by
    have h := (isMetricCompatible_leviCivitaConnection (I := I) (M := M))
      |>.inner_curvatureTensor_eq_neg x (e 0) (e 1) (e 0) (e 1)
    rwa [real_inner_comm _ (e 0)] at h
  have h01 : ⟪R (e 0) (e 1) (e 1), e 0⟫_ℝ = ⟪R (e 1) (e 0) (e 0), e 1⟫_ℝ := by
    linarith [hswap2, h10 (e 0) (e 1)]
  have hscal : C.scalarCurvature x = 2 * ⟪R (e 0) (e 1) (e 1), e 0⟫_ℝ := by
    rw [C.scalarCurvature_eq_sum_inner_curvatureTensor x e, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [C.curvatureTensor_self, LinearMap.zero_apply, inner_zero_right, zero_add, add_zero]
    rw [real_inner_comm _ (e 0), real_inner_comm _ (e 1)]; linarith [h01]
  rw [chernGaussBonnetDensity_eq_of_orthonormalBasis I M 1 hdim x e]; simp_rw [Fin.prod_univ_one]
  change (1 / ((2 : ℝ) ^ (3 * 1) * Real.pi ^ 1 * ((1 : ℕ).factorial : ℝ))) *
    (∑ σ : Equiv.Perm (Fin 2), ∑ τ : Equiv.Perm (Fin 2), (Equiv.Perm.sign σ : ℝ) *
      (Equiv.Perm.sign τ : ℝ) * ⟪R (e (τ 0)) (e (τ 1)) (e (σ 1)), e (σ 0)⟫_ℝ) = _
  simp only [Equiv.Perm.univ_fin_two, Equiv.Perm.coe_one, id_eq,
    Finset.sum_pair (Ne.symm (Equiv.swap_eq_one_iff.not.mpr Fin.zero_ne_one)),
    Equiv.Perm.sign_one, Units.val_one, Int.cast_one,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1), Units.val_neg, Int.cast_neg,
    Equiv.swap_apply_left, Equiv.swap_apply_right, Nat.factorial_one, Nat.cast_one, mul_one,
    pow_one]; rw [show (leviCivitaConnection I M).scalarCurvature x = C.scalarCurvature x from rfl,
    hscal, h10 (e 1) (e 0), hswap2, ← h01]; ring

/-- **Chern–Gauss–Bonnet density under constant sectional curvature**:
`R_x(u, v) w = c (⟪v, w⟫ u - ⟪u, w⟫ v)` implies `e_CGB(x) = c^r (2r)! / (2^{2r} π^r r!)`. -/
theorem chernGaussBonnetDensity_of_hasConstantSectionalCurvature (r : ℕ)
    (hdim : Module.finrank ℝ E = 2 * r) (x : M) (c : ℝ)
    (hR : ∀ u v w : TangentSpace I x,
      (leviCivitaConnection I M).curvatureTensor x u v w = c • (⟪v, w⟫_ℝ • u - ⟪u, w⟫_ℝ • v)) :
    chernGaussBonnetDensity I M r hdim x =
      c ^ r * ((2 * r).factorial : ℝ) / ((2 : ℝ) ^ (2 * r) * Real.pi ^ r * (r.factorial : ℝ)) := by
  let e := (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex
    (finCongr ((TauCeti.finrank_tangentSpace (I := I) x).trans hdim))
  let R := (leviCivitaConnection I M).curvatureTensor x
  let S (σ : Equiv.Perm (Fin (2 * r))) : ℝ := (Equiv.Perm.sign σ : ℝ)
  let d (i j : Fin (2 * r)) : ℝ := if i = j then 1 else 0
  let δ (σ τ : Equiv.Perm (Fin (2 * r))) : ℝ := ∏ a : Fin r,
    (d (τ (pairOdd a)) (σ (pairOdd a)) * d (τ (pairEven a)) (σ (pairEven a)) -
      d (τ (pairEven a)) (σ (pairOdd a)) * d (τ (pairOdd a)) (σ (pairEven a)))
  have hinner (σ) : (∑ τ, S σ * S τ * ∏ a : Fin r,
      ⟪R (e (τ (pairEven a))) (e (τ (pairOdd a))) (e (σ (pairOdd a))), e (σ (pairEven a))⟫_ℝ) =
      c ^ r * (2 : ℝ) ^ r := by
    simp_rw [show ∀ τ, (∏ a : Fin r, ⟪R (e (τ (pairEven a))) (e (τ (pairOdd a)))
        (e (σ (pairOdd a))), e (σ (pairEven a))⟫_ℝ) = c ^ r * δ σ τ from fun τ ↦ by
      simp_rw [R, hR, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
        orthonormal_iff_ite.mp e.orthonormal, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]; rfl]
    rw [← sum_perm_constant_curvature_kernel r, Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun ρ ↦ ?_).symm
    change c ^ r * (S ρ * δ 1 ρ) = S σ * S (σ * ρ) * (c ^ r * δ σ (σ * ρ))
    rw [show δ σ (σ * ρ) = δ 1 ρ by
      simp only [δ, d, Equiv.Perm.mul_apply, Equiv.Perm.coe_one, id_eq, σ.injective.eq_iff]; rfl]
    dsimp only [S]; rw [map_mul, Units.val_mul, Int.cast_mul]
    linear_combination -(Equiv.Perm.sign ρ : ℝ) * c ^ r * δ 1 ρ * sign_sq σ
  rw [chernGaussBonnetDensity_def]
  change (1 / ((2 : ℝ) ^ (3 * r) * Real.pi ^ r * (r.factorial : ℝ))) *
    (∑ σ, ∑ τ, S σ * S τ * ∏ a : Fin r, ⟪R (e (τ (pairEven a))) (e (τ (pairOdd a)))
      (e (σ (pairOdd a))), e (σ (pairEven a))⟫_ℝ) = _
  simp_rw [hinner]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, show (2 : ℝ) ^ (3 * r) = (2 : ℝ) ^ (2 * r) * (2 : ℝ) ^ r by
      rw [← pow_add]; congr 1; omega]
  field_simp [pow_ne_zero r (two_ne_zero : (2 : ℝ) ≠ 0)]

/-- For `1 ≤ r`, vanishing of the curvature tensor at `x` implies `e_CGB(x) = 0`. -/
theorem chernGaussBonnetDensity_eq_zero_of_curvatureTensor_eq_zero {r : ℕ} (hr : 1 ≤ r)
    (hdim : Module.finrank ℝ E = 2 * r) {x : M}
    (hR : (leviCivitaConnection I M).curvatureTensor x = 0) :
    chernGaussBonnetDensity I M r hdim x = 0 := by
  rw [chernGaussBonnetDensity_of_hasConstantSectionalCurvature I M r hdim x 0
    (fun _ _ _ ↦ by simp [hR]), zero_pow (by omega : r ≠ 0), zero_mul, zero_div]
end ChernGaussBonnetDensity

section ChernGaussBonnetSphereExamples
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- On the unit round sphere `S^{2r}`, `e_CGB(x) = (2r)! / (2^{2r} π^r r!)`. -/
theorem chernGaussBonnetDensity_sphere (r : ℕ) [Fact (Module.finrank ℝ E = 2 * r + 1)]
    (x : Metric.sphere (0 : E) 1) :
    chernGaussBonnetDensity (𝓡 (2 * r)) (Metric.sphere (0 : E) 1) r
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2 * r)) x =
      ((2 * r).factorial : ℝ) / ((2 : ℝ) ^ (2 * r) * Real.pi ^ r * (r.factorial : ℝ)) := by
  simpa using chernGaussBonnetDensity_of_hasConstantSectionalCurvature (𝓡 (2 * r))
    (Metric.sphere (0 : E) 1) r (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2 * r)) x 1
    fun _ _ _ ↦ by rw [curvatureTensor_sphere, one_smul]

/-- On the unit round `2`-sphere `S²`, `e_CGB(x) = 1 / (2π)`. -/
theorem chernGaussBonnetDensity_sphere_two [Fact (Module.finrank ℝ E = 2 * 1 + 1)]
    (x : Metric.sphere (0 : E) 1) :
    chernGaussBonnetDensity (𝓡 2) (Metric.sphere (0 : E) 1) 1
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) x = 1 / (2 * Real.pi) := by
  rw [chernGaussBonnetDensity_sphere (E := E) 1 x]; norm_num [Nat.factorial]; ring

/-- On the unit round `4`-sphere `S⁴`, `e_CGB(x) = 3 / (4π²)`. -/
theorem chernGaussBonnetDensity_sphere_four [Fact (Module.finrank ℝ E = 2 * 2 + 1)]
    (x : Metric.sphere (0 : E) 1) :
    chernGaussBonnetDensity (𝓡 4) (Metric.sphere (0 : E) 1) 2
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)) x = 3 / (4 * Real.pi ^ 2) := by
  rw [chernGaussBonnetDensity_sphere (E := E) 2 x]; norm_num [Nat.factorial]; ring
end ChernGaussBonnetSphereExamples

section ChernGaussBonnetNormedSpace
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
/-- On a flat finite-dimensional real inner product space `E` of dim `2r` (`1 ≤ r`), `e_CGB = 0`. -/
theorem chernGaussBonnetDensity_normedSpace_eq_zero {r : ℕ} (hr : 1 ≤ r)
    (hdim : Module.finrank ℝ E = 2 * r) (x : E) :
    chernGaussBonnetDensity 𝓘(ℝ, E) E r hdim x = 0 :=
  chernGaussBonnetDensity_eq_zero_of_curvatureTensor_eq_zero 𝓘(ℝ, E) E hr hdim
    (TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space x)

/-- **Non-compact CGB sharpness witness**: `∫_E e_CGB dV = 0 ≠ 1 = χ_dR(E)` on flat `ℝ^{2r}`. -/
theorem integral_chernGaussBonnetDensity_normedSpace_ne_deRhamEulerChar
    [MeasurableSpace E] [BorelSpace E]
    [IsContinuousRiemannianBundle E (fun x : E ↦ TangentSpace 𝓘(ℝ, E) x)]
    {r : ℕ} (hr : 1 ≤ r) (hdim : Module.finrank ℝ E = 2 * r) :
    (∫ x, chernGaussBonnetDensity 𝓘(ℝ, E) E r hdim x ∂riemannianVolume 𝓘(ℝ, E) E) ≠
      (deRhamEulerChar 𝓘(ℝ, E) E : ℝ) := by
  simp_rw [chernGaussBonnetDensity_normedSpace_eq_zero E hr hdim]
  rw [integral_zero, deRhamEulerChar_normedSpace E]; norm_num
end ChernGaussBonnetNormedSpace

/-! ### 3. Chern–Weil characteristic genus densities -/

section ExteriorAlgebraHelpers
/-- The **top-degree exterior coefficient** functional extracting `e⁰ ∧ ⋯ ∧ e^{n-1}`. -/
def topExteriorCoeff (n : ℕ) : ExteriorAlgebra ℝ (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  (Pi.basisFun ℝ (Fin n)).ExteriorAlgebra.coord Finset.univ

/-- Definitional unfolding of `TauCeti.topExteriorCoeff`. -/
theorem topExteriorCoeff_def (n : ℕ) :
    topExteriorCoeff n = (Pi.basisFun ℝ (Fin n)).ExteriorAlgebra.coord Finset.univ := by rfl

private theorem topExteriorCoeff_basis (n : ℕ) (s : Finset (Fin n)) :
    topExteriorCoeff n ((Pi.basisFun ℝ (Fin n)).ExteriorAlgebra s) =
      if s = Finset.univ then 1 else 0 := by
  rw [topExteriorCoeff_def, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

private theorem topExteriorCoeff_one (n : ℕ) :
    topExteriorCoeff n (1 : ExteriorAlgebra ℝ (Fin n → ℝ)) = if n = 0 then 1 else 0 := by
  rw [show (1 : ExteriorAlgebra ℝ (Fin n → ℝ)) = (Pi.basisFun ℝ (Fin n)).ExteriorAlgebra ∅ by
    rw [ExteriorAlgebra.basis_apply_ofCard (s_card := Finset.card_empty),
      ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_zero_apply], topExteriorCoeff_basis]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn, show (∅ : Finset (Fin n)) ≠ Finset.univ from
      fun h ↦ hn (by simpa using (congrArg Finset.card h).symm)]

private theorem basis_exteriorAlgebra_univ (n : ℕ) :
    (Pi.basisFun ℝ (Fin n)).ExteriorAlgebra Finset.univ =
      ExteriorAlgebra.ιMulti ℝ n (Pi.basisFun ℝ (Fin n)) := by
  rw [ExteriorAlgebra.basis_apply_ofCard (n := n) (s_card := by simp),
    ExteriorAlgebra.ιMulti_family]; congr 1; funext i
  let e : Fin n ↪o Fin n :=
    Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofCard (s := Finset.univ) (by simp))
  have hsum : ∑ j : Fin n, j.val = ∑ j : Fin n, (e j).val :=
    (Fintype.sum_equiv (Equiv.ofBijective e (Finite.injective_iff_bijective.mp e.injective))
      (fun j ↦ (e j).val) (fun j ↦ j.val) (fun _ ↦ rfl)).symm
  exact congrArg (Pi.basisFun ℝ (Fin n)) (Fin.ext ((Finset.sum_eq_sum_iff_of_le
    (fun j (_ : j ∈ Finset.univ) ↦ show j.val ≤ (e j).val from e.strictMono.id_le j)).mp
      hsum i (Finset.mem_univ i)).symm)

private theorem topExteriorCoeff_map {n : ℕ} (f : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (x : ExteriorAlgebra ℝ (Fin n → ℝ)) :
    topExteriorCoeff n (ExteriorAlgebra.map f x) = LinearMap.det f * topExteriorCoeff n x := by
  let b := Pi.basisFun ℝ (Fin n)
  have hbasis (s : Finset (Fin n)) : topExteriorCoeff n (ExteriorAlgebra.map f
      (b.ExteriorAlgebra s)) = LinearMap.det f * topExteriorCoeff n (b.ExteriorAlgebra s) := by
    by_cases hs : s = Finset.univ
    · subst hs; rw [topExteriorCoeff_basis, ite_eq_left rfl, mul_one, basis_exteriorAlgebra_univ,
        ExteriorAlgebra.map_apply_ιMulti]
      have hdet := congrArg Subtype.val (b.exteriorPower_ιMulti_eq_det_smul (f ∘ ⇑b))
      simp only [exteriorPower.ιMulti_apply_coe, Submodule.coe_smul] at hdet
      rw [hdet, map_smul, ← basis_exteriorAlgebra_univ, topExteriorCoeff_basis, ite_eq_left rfl,
        smul_eq_mul, mul_one, Basis.det_comp, Basis.det_self, mul_one]
    · rw [topExteriorCoeff_basis, ite_eq_right hs, mul_zero,
        ExteriorAlgebra.basis_apply_ofCard (s_card := rfl), ExteriorAlgebra.ιMulti_family,
        ExteriorAlgebra.map_apply_ιMulti, ← exteriorPower.ιMulti_apply_coe]
      set y := exteriorPower.ιMulti ℝ s.card (f ∘ ⇑b ∘ _)
      rw [show (y : ExteriorAlgebra ℝ (Fin n → ℝ)) = ∑ t : Set.powersetCard (Fin n) s.card,
          ((b.exteriorPower s.card).repr y t) • b.ExteriorAlgebra t.val by
        simpa [ExteriorAlgebra.basis_eq_coe_basis] using
          congrArg Subtype.val ((b.exteriorPower s.card).sum_repr y).symm, map_sum]
      exact Finset.sum_eq_zero fun t _ ↦ by
        have htne : t.val ≠ Finset.univ := fun h ↦ hs (Finset.eq_univ_of_card s
          (by simpa [h] using t.property.symm))
        rw [map_smul, topExteriorCoeff_basis, ite_eq_right htne, smul_zero]
  rw [← b.ExteriorAlgebra.sum_repr x, map_sum, map_sum, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [map_smul, map_smul, map_smul, hbasis s, smul_eq_mul, smul_eq_mul]; ring

private theorem trace_conj_map_algebraMap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hAAt : A * Aᵀ = 1) (B : Matrix (Fin n) (Fin n) (ExteriorAlgebra ℝ (Fin n → ℝ))) :
    Matrix.trace ((A.map (algebraMap ℝ _))ᵀ * B * A.map (algebraMap ℝ _)) = Matrix.trace B := by
  set a := algebraMap ℝ (ExteriorAlgebra ℝ (Fin n → ℝ)); set P := A.map a
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm, show (∑ l, ∑ i, P l i * B l j * P j i) = ∑ l, a ((A * Aᵀ) l j) * B l j from
    Finset.sum_congr rfl fun l _ ↦ by
      rw [Matrix.mul_apply, map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [P, Matrix.map_apply, Matrix.transpose_apply]
      rw [mul_assoc, ← Algebra.commutes (A j i), ← mul_assoc, ← map_mul],
    hAAt, Finset.sum_eq_single j (fun _ _ h ↦ by simp [h]) (by simp)]; simp

private theorem pow_conj_of_mul_eq_one {n : ℕ} {R : Type*} [Ring R]
    {P B : Matrix (Fin n) (Fin n) R} (hPPt : P * Pᵀ = 1) (hPtP : Pᵀ * P = 1) :
    ∀ m : ℕ, (Pᵀ * B * P) ^ m = Pᵀ * B ^ m * P
  | 0 => by simp [hPtP]
  | m + 1 => by
    rw [pow_succ, pow_succ, pow_conj_of_mul_eq_one hPPt hPtP m]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P Pᵀ, hPPt, Matrix.one_mul]

private theorem coeff_two_logOf_of_coeff_one_zero (Q : PowerSeries ℚ)
    (h0 : PowerSeries.constantCoeff Q = 1) (h1 : PowerSeries.coeff 1 Q = 0) :
    PowerSeries.coeff 2 (PowerSeries.logOf Q) = PowerSeries.coeff 2 Q := by
  have hmul := PowerSeries.logDeriv_mul Q h0
  have hlog1 : PowerSeries.coeff 1 (PowerSeries.logOf Q) = 0 := by
    simpa [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, PowerSeries.coeff_logDeriv,
      PowerSeries.coeff_derivative, PowerSeries.coeff_zero_eq_constantCoeff, h0, h1] using
      congrArg (PowerSeries.coeff 0) hmul
  have hc1 := congrArg (PowerSeries.coeff 1) hmul
  simp only [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_cons, Finset.sum_map, Finset.sum_singleton, PowerSeries.coeff_logDeriv,
    PowerSeries.coeff_derivative, h1, hlog1, zero_mul, mul_zero, zero_add] at hc1
  norm_num [h0] at hc1; linarith

private theorem sum_sum_comm {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [AddCommMonoid M] (F : α → β → γ → δ → M) :
    (∑ a, ∑ b, ∑ c, ∑ d, F a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d :=
  calc (∑ a, ∑ b, ∑ c, ∑ d, F a b c d)
      = ∑ p : α × β, ∑ q : γ × δ, F p.1 p.2 q.1 q.2 := by simp [Fintype.sum_prod_type]
    _ = ∑ q : γ × δ, ∑ p : α × β, F p.1 p.2 q.1 q.2 := Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by simp [Fintype.sum_prod_type]
end ExteriorAlgebraHelpers

section ChernWeilGenus
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
/-- The **pointwise curvature `2`-form matrix** `Ω(x)` in an orthonormal basis `e` of `T_x M`. -/
def curvatureTwoFormMatrix {n : ℕ} (x : M) (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x)) :
    Matrix (Fin n) (Fin n) (ExteriorAlgebra ℝ (Fin n → ℝ)) :=
  Matrix.of fun p q ↦ (1 / 2 : ℝ) • ∑ a : Fin n, ∑ b : Fin n,
    ⟪(leviCivitaConnection I M).curvatureTensor x (e a) (e b) (e q), e p⟫_ℝ •
      (ExteriorAlgebra.ι ℝ (Pi.single a (1 : ℝ)) * ExteriorAlgebra.ι ℝ (Pi.single b (1 : ℝ)))

/-- Definitional unfolding of `TauCeti.curvatureTwoFormMatrix`. -/
theorem curvatureTwoFormMatrix_def {n : ℕ} (x : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x)) :
    curvatureTwoFormMatrix I M x e = Matrix.of fun p q ↦ (1 / 2 : ℝ) • ∑ a : Fin n, ∑ b : Fin n,
      ⟪(leviCivitaConnection I M).curvatureTensor x (e a) (e b) (e q), e p⟫_ℝ •
        (ExteriorAlgebra.ι ℝ (Pi.single a (1 : ℝ)) *
          ExteriorAlgebra.ι ℝ (Pi.single b (1 : ℝ))) := by rfl

/-- Entrywise evaluation of `TauCeti.curvatureTwoFormMatrix`. -/
@[simp, grind =]
theorem curvatureTwoFormMatrix_apply {n : ℕ} (x : M)
    (e : OrthonormalBasis (Fin n) ℝ (TangentSpace I x)) (p q : Fin n) :
    curvatureTwoFormMatrix I M x e p q = (1 / 2 : ℝ) • ∑ a : Fin n, ∑ b : Fin n,
      ⟪(leviCivitaConnection I M).curvatureTensor x (e a) (e b) (e q), e p⟫_ℝ •
        (ExteriorAlgebra.ι ℝ (Pi.single a (1 : ℝ)) *
          ExteriorAlgebra.ι ℝ (Pi.single b (1 : ℝ))) := by rfl

/-- The **Chern–Weil characteristic genus form** attached to `Q : PowerSeries ℚ` and `Ω`. -/
def chernWeilGenusForm (k : ℕ) (Q : PowerSeries ℚ)
    (Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) (ExteriorAlgebra ℝ (Fin (4 * k) → ℝ))) :
    ExteriorAlgebra ℝ (Fin (4 * k) → ℝ) :=
  ∑ m ∈ Finset.range (k + 1), ((m.factorial : ℝ)⁻¹) • (∑ j ∈ Finset.Icc 1 k,
    ((PowerSeries.coeff (2 * j) (PowerSeries.logOf Q) : ℚ) : ℝ) •
      (((-1 : ℝ) ^ j / (2 * (2 * Real.pi) ^ (2 * j))) • Matrix.trace (Ω ^ (2 * j)))) ^ m

/-- Definitional unfolding of `TauCeti.chernWeilGenusForm`. -/
theorem chernWeilGenusForm_def (k : ℕ) (Q : PowerSeries ℚ)
    (Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) (ExteriorAlgebra ℝ (Fin (4 * k) → ℝ))) :
    chernWeilGenusForm k Q Ω = ∑ m ∈ Finset.range (k + 1), ((m.factorial : ℝ)⁻¹) •
      (∑ j ∈ Finset.Icc 1 k, ((PowerSeries.coeff (2 * j) (PowerSeries.logOf Q) : ℚ) : ℝ) •
        (((-1 : ℝ) ^ j / (2 * (2 * Real.pi) ^ (2 * j))) • Matrix.trace (Ω ^ (2 * j)))) ^ m := by
  rfl

private def posOrthonormalBasis (k : ℕ) (hdim : Module.finrank ℝ E = 4 * k)
    (o : Manifold.Orientation I M (Fin (4 * k))) (x : M) :
    OrthonormalBasis (Fin (4 * k)) ℝ (TangentSpace I x) :=
  let b := (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex
    (finCongr ((TauCeti.finrank_tangentSpace (I := I) x).trans hdim))
  if hk : 0 < k then let _ : Nonempty (Fin (4 * k)) := ⟨⟨0, by omega⟩⟩
    b.adjustToOrientation (o.orientationAt x) else b

/-- The **Chern–Weil characteristic genus density** of an oriented Riemannian `4k`-manifold. -/
def chernWeilGenusDensity (k : ℕ) (hdim : Module.finrank ℝ E = 4 * k)
    (o : Manifold.Orientation I M (Fin (4 * k))) (Q : PowerSeries ℚ) (x : M) : ℝ :=
  let b := (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex
    (finCongr ((TauCeti.finrank_tangentSpace (I := I) x).trans hdim))
  let e := if hk : 0 < k then let _ : Nonempty (Fin (4 * k)) := ⟨⟨0, by omega⟩⟩
    b.adjustToOrientation (o.orientationAt x) else b
  topExteriorCoeff (4 * k) (chernWeilGenusForm k Q (curvatureTwoFormMatrix I M x e))

/-- Definitional unfolding of `TauCeti.chernWeilGenusDensity`. -/
theorem chernWeilGenusDensity_def (k : ℕ) (hdim : Module.finrank ℝ E = 4 * k)
    (o : Manifold.Orientation I M (Fin (4 * k))) (Q : PowerSeries ℚ) (x : M) :
    chernWeilGenusDensity I M k hdim o Q x =
      let b := (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex
        (finCongr ((TauCeti.finrank_tangentSpace (I := I) x).trans hdim))
      let e := if hk : 0 < k then let _ : Nonempty (Fin (4 * k)) := ⟨⟨0, by omega⟩⟩
        b.adjustToOrientation (o.orientationAt x) else b
      topExteriorCoeff (4 * k) (chernWeilGenusForm k Q (curvatureTwoFormMatrix I M x e)) := by rfl

/-- The **Hirzebruch `L`-genus density** of an oriented Riemannian `4k`-manifold. -/
def hirzebruchLDensity (k : ℕ) (hdim : Module.finrank ℝ E = 4 * k)
    (o : Manifold.Orientation I M (Fin (4 * k))) (x : M) : ℝ :=
  chernWeilGenusDensity I M k hdim o (hirzebruchLSeries ℚ) x

/-- Definitional unfolding of `TauCeti.hirzebruchLDensity`. -/
theorem hirzebruchLDensity_def (k : ℕ) (hdim : Module.finrank ℝ E = 4 * k)
    (o : Manifold.Orientation I M (Fin (4 * k))) (x : M) : hirzebruchLDensity I M k hdim o x =
    chernWeilGenusDensity I M k hdim o (hirzebruchLSeries ℚ) x := by rfl

/-- The **Atiyah–Singer `Â`-genus density** of an oriented Riemannian `4k`-manifold. -/
def aHatDensity (k : ℕ) (hdim : Module.finrank ℝ E = 4 * k)
    (o : Manifold.Orientation I M (Fin (4 * k))) (x : M) : ℝ :=
  chernWeilGenusDensity I M k hdim o (aHatSeries ℚ) x

/-- Definitional unfolding of `TauCeti.aHatDensity`. -/
theorem aHatDensity_def (k : ℕ) (hdim : Module.finrank ℝ E = 4 * k)
    (o : Manifold.Orientation I M (Fin (4 * k))) (x : M) :
    aHatDensity I M k hdim o x = chernWeilGenusDensity I M k hdim o (aHatSeries ℚ) x := by rfl

/-- The **first Pontryagin density** `p_1(x)` on an oriented Riemannian `4`-manifold. -/
def firstPontryaginDensity (hdim : Module.finrank ℝ E = 4)
    (o : Manifold.Orientation I M (Fin 4)) (x : M) : ℝ :=
  let e := ((stdOrthonormalBasis ℝ (TangentSpace I x)).reindex (finCongr
    ((TauCeti.finrank_tangentSpace (I := I) x).trans hdim))).adjustToOrientation (o.orientationAt x)
  topExteriorCoeff 4
    (-(1 / (8 * Real.pi ^ 2)) • Matrix.trace ((curvatureTwoFormMatrix I M x e) ^ 2))

/-- Definitional unfolding of `TauCeti.firstPontryaginDensity`. -/
theorem firstPontryaginDensity_def (hdim : Module.finrank ℝ E = 4)
    (o : Manifold.Orientation I M (Fin 4)) (x : M) : firstPontryaginDensity I M hdim o x =
      let e := ((stdOrthonormalBasis ℝ (TangentSpace I x)).reindex (finCongr
        ((TauCeti.finrank_tangentSpace (I := I) x).trans hdim))).adjustToOrientation
          (o.orientationAt x)
      topExteriorCoeff 4
        (-(1 / (8 * Real.pi ^ 2)) • Matrix.trace ((curvatureTwoFormMatrix I M x e) ^ 2)) := by rfl

private theorem curvatureTwoFormMatrix_changeBasis {n : ℕ} (x : M)
    (e f : OrthonormalBasis (Fin n) ℝ (TangentSpace I x)) :
    let A := e.toBasis.toMatrix f; let Φ := ExteriorAlgebra.map (Matrix.mulVecLin Aᵀ)
    let P := A.map (algebraMap ℝ (ExteriorAlgebra ℝ (Fin n → ℝ)))
    curvatureTwoFormMatrix I M x f = Pᵀ * (curvatureTwoFormMatrix I M x e).map Φ * P := by
  intro A Φ P; obtain ⟨_, _, hf⟩ := orthogonal_transition_matrix e f
  let R := (leviCivitaConnection I M).curvatureTensor x
  let θ : Fin n → ExteriorAlgebra ℝ (Fin n → ℝ) := fun i ↦ ExteriorAlgebra.ι ℝ (Pi.single i (1 : ℝ))
  have hΦ (a' : Fin n) : Φ (θ a') = ∑ i, A a' i • θ i := by
    rw [show Φ = ExteriorAlgebra.map (Matrix.mulVecLin Aᵀ) from rfl, ExteriorAlgebra.map_apply_ι,
      show Matrix.mulVecLin Aᵀ (Pi.single a' (1 : ℝ)) = ∑ i, A a' i • Pi.single i (1 : ℝ) from
        by ext j; simp [Pi.single_apply], map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ map_smul _ _ _
  have h2form (w z : TangentSpace I x) : (∑ i, ∑ j, ⟪R (f i) (f j) w, z⟫_ℝ • (θ i * θ j)) =
      Φ (∑ a', ∑ b', ⟪R (e a') (e b') w, z⟫_ℝ • (θ a' * θ b')) := by
    simp_rw [map_sum, map_smul, map_mul, hΦ, Finset.sum_mul, Finset.mul_sum,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Finset.smul_sum]
    simp_rw [show ∀ i j, ⟪R (f i) (f j) w, z⟫_ℝ • (θ i * θ j) =
        ∑ a', ∑ b', ⟪R (e a') (e b') w, z⟫_ℝ • (A a' i • (A b' j • (θ i * θ j))) from fun i j ↦ by
      rw [hf i, hf j]; simp only [R, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        sum_inner, real_inner_smul_left, Finset.mul_sum, Finset.sum_smul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        rw [smul_smul, smul_smul]; congr 1; ring]; exact sum_sum_comm _
  ext p q; rw [curvatureTwoFormMatrix_apply, show (∑ i, ∑ j, ⟪R (f i) (f j) (f q), f p⟫_ℝ •
      (θ i * θ j)) = Φ (∑ a', ∑ b', ⟪R (e a') (e b') (f q), f p⟫_ℝ • (θ a' * θ b')) from
      h2form (f q) (f p), ← map_smul Φ,
    show ((1 / 2 : ℝ) • ∑ a', ∑ b', ⟪R (e a') (e b') (f q), f p⟫_ℝ • (θ a' * θ b')) =
        ∑ l, ∑ j, (A l q * A j p) • curvatureTwoFormMatrix I M x e j l by
      conv_lhs => rw [hf q, hf p]
      simp only [R, map_sum, map_smul, inner_sum, sum_inner, real_inner_smul_left,
        real_inner_smul_right, Finset.sum_smul, Finset.smul_sum, curvatureTwoFormMatrix_apply]
      rw [sum_sum_comm, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
          rw [smul_smul, smul_smul, smul_smul]; congr 1; ring, map_sum]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, P, Finset.sum_mul,
    map_sum, map_smul]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Algebra.smul_def, mul_comm (A l q), map_mul, mul_assoc, Algebra.commutes (A l q), mul_assoc]

private theorem trace_curvatureTwoFormMatrix_pow_changeBasis {n : ℕ} (x : M)
    (e f : OrthonormalBasis (Fin n) ℝ (TangentSpace I x)) (m : ℕ) :
    Matrix.trace ((curvatureTwoFormMatrix I M x f) ^ m) =
      ExteriorAlgebra.map (Matrix.mulVecLin (e.toBasis.toMatrix f)ᵀ)
        (Matrix.trace ((curvatureTwoFormMatrix I M x e) ^ m)) := by
  set A := e.toBasis.toMatrix f; set Φ := ExteriorAlgebra.map (Matrix.mulVecLin Aᵀ)
  set a := algebraMap ℝ (ExteriorAlgebra ℝ (Fin n → ℝ))
  obtain ⟨hAtA, hAAt, _⟩ := orthogonal_transition_matrix e f
  have hmap {X Y : Matrix (Fin n) (Fin n) ℝ} (h : X * Y = 1) : X.map a * Y.map a = 1 := by
    simpa [Matrix.map_mul, Matrix.map_one] using congrArg (Matrix.map · a) h
  have hpow : ((curvatureTwoFormMatrix I M x e).map Φ) ^ m =
      ((curvatureTwoFormMatrix I M x e) ^ m).map Φ.toRingHom := by
    induction m with
    | zero => simp [Matrix.map_one]
    | succ m ih => rw [pow_succ, pow_succ, ih, Matrix.map_mul]; rfl
  rw [curvatureTwoFormMatrix_changeBasis I M x e f,
    pow_conj_of_mul_eq_one (by simpa [Matrix.transpose_map] using hmap hAAt)
      (by simpa [Matrix.transpose_map] using hmap hAtA) m,
    trace_conj_map_algebraMap A hAAt, hpow]; simp [Matrix.trace, map_sum]

private theorem topExteriorCoeff_chernWeilGenusForm_changeBasis {k : ℕ} (x : M) (Q : PowerSeries ℚ)
    (e f : OrthonormalBasis (Fin (4 * k)) ℝ (TangentSpace I x)) :
    topExteriorCoeff (4 * k) (chernWeilGenusForm k Q (curvatureTwoFormMatrix I M x f)) =
      (e.toBasis.toMatrix f).det *
        topExteriorCoeff (4 * k) (chernWeilGenusForm k Q (curvatureTwoFormMatrix I M x e)) := by
  let A := e.toBasis.toMatrix f
  rw [show chernWeilGenusForm k Q (curvatureTwoFormMatrix I M x f) =
      ExteriorAlgebra.map (Matrix.mulVecLin Aᵀ)
        (chernWeilGenusForm k Q (curvatureTwoFormMatrix I M x e)) by
      simp only [chernWeilGenusForm_def, map_sum, map_smul, map_pow]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; congr 2; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [trace_curvatureTwoFormMatrix_pow_changeBasis I M x e f (2 * j)],
    topExteriorCoeff_map, Matrix.det_mulVecLin, Matrix.det_transpose]

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem riemannianVolumeForm_posOrthonormalBasis {k : ℕ} (hk : 1 ≤ k)
    (hdim : Module.finrank ℝ E = 4 * k) (o : Manifold.Orientation I M (Fin (4 * k))) (x : M) :
    riemannianVolumeForm o x (posOrthonormalBasis I M k hdim o x) = 1 := by
  simp only [posOrthonormalBasis, dite_eq_left (by omega : 0 < k)]
  let _ : Nonempty (Fin (4 * k)) := ⟨⟨0, by omega⟩⟩
  exact riemannianVolumeForm_apply_orthonormal o x _
    (OrthonormalBasis.orientation_adjustToOrientation _ _)

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem det_transition_of_riemannianVolumeForm {m : ℕ}
    (o : Manifold.Orientation I M (Fin m)) (x : M)
    (e f : OrthonormalBasis (Fin m) ℝ (TangentSpace I x)) :
    riemannianVolumeForm o x f = (e.toBasis.toMatrix f).det * riemannianVolumeForm o x e := by
  have h := ContinuousAlternatingMap.apply_eq_det_mul (riemannianVolumeForm o x) e.toBasis f
  rw [OrthonormalBasis.coe_toBasis, Basis.det_apply] at h; rw [h, mul_comm]

/-- **`SO(4k)`-invariance of Chern–Weil characteristic genus densities**. -/
theorem chernWeilGenusDensity_eq_of_posOrthonormalBasis (k : ℕ)
    (hdim : Module.finrank ℝ E = 4 * k) (o : Manifold.Orientation I M (Fin (4 * k)))
    (Q : PowerSeries ℚ) (x : M) (e : OrthonormalBasis (Fin (4 * k)) ℝ (TangentSpace I x))
    (he : riemannianVolumeForm o x e = 1) : chernWeilGenusDensity I M k hdim o Q x =
      topExteriorCoeff (4 * k) (chernWeilGenusForm k Q (curvatureTwoFormMatrix I M x e)) := by
  let e₀ := posOrthonormalBasis I M k hdim o x
  change topExteriorCoeff (4 * k) (chernWeilGenusForm k Q (curvatureTwoFormMatrix I M x e₀)) = _
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [chernWeilGenusForm_def]
  · have hdet := det_transition_of_riemannianVolumeForm I M o x e₀ e
    rw [he, riemannianVolumeForm_posOrthonormalBasis I M (by omega : 1 ≤ k) hdim o x,
      mul_one] at hdet
    rw [topExteriorCoeff_chernWeilGenusForm_changeBasis I M x Q e₀ e, ← hdet, one_mul]

/-- **Orientation reversal law**: for `1 ≤ k`, reversing `o` negates `chernWeilGenusDensity`. -/
theorem chernWeilGenusDensity_neg_orientation {k : ℕ} (hk : 1 ≤ k)
    (hdim : Module.finrank ℝ E = 4 * k) (o : Manifold.Orientation I M (Fin (4 * k)))
    (Q : PowerSeries ℚ) (x : M) :
    chernWeilGenusDensity I M k hdim (-o) Q x = -chernWeilGenusDensity I M k hdim o Q x := by
  let e := posOrthonormalBasis I M k hdim o x; let f := posOrthonormalBasis I M k hdim (-o) x
  have hneg := riemannianVolumeForm_posOrthonormalBasis I M hk hdim (-o) x
  have hvol : riemannianVolumeForm (-o) x f = -riemannianVolumeForm o x f := by
    let _ := o.fact_finrank_tangentSpace x
    simp [riemannianVolumeForm_apply]
  have hdet := det_transition_of_riemannianVolumeForm I M o x e f
  rw [riemannianVolumeForm_posOrthonormalBasis I M hk hdim o x, mul_one,
    show riemannianVolumeForm o x f = -1 by linarith] at hdet
  change topExteriorCoeff (4 * k) (chernWeilGenusForm k Q (curvatureTwoFormMatrix I M x f)) =
    -topExteriorCoeff (4 * k) (chernWeilGenusForm k Q (curvatureTwoFormMatrix I M x e))
  rw [topExteriorCoeff_chernWeilGenusForm_changeBasis I M x Q e f, ← hdet, neg_one_mul]

/-- For `1 ≤ k`, reversing orientation negates `hirzebruchLDensity`. -/
theorem hirzebruchLDensity_neg_orientation {k : ℕ} (hk : 1 ≤ k)
    (hdim : Module.finrank ℝ E = 4 * k) (o : Manifold.Orientation I M (Fin (4 * k))) (x : M) :
    hirzebruchLDensity I M k hdim (-o) x = -hirzebruchLDensity I M k hdim o x :=
  chernWeilGenusDensity_neg_orientation I M hk hdim o (hirzebruchLSeries ℚ) x

/-- For `1 ≤ k`, reversing orientation negates `aHatDensity`. -/
theorem aHatDensity_neg_orientation {k : ℕ} (hk : 1 ≤ k)
    (hdim : Module.finrank ℝ E = 4 * k) (o : Manifold.Orientation I M (Fin (4 * k))) (x : M) :
    aHatDensity I M k hdim (-o) x = -aHatDensity I M k hdim o x :=
  chernWeilGenusDensity_neg_orientation I M hk hdim o (aHatSeries ℚ) x

private theorem chernWeilGenusForm_one_topExteriorCoeff (Q : PowerSeries ℚ)
    (Ω : Matrix (Fin 4) (Fin 4) (ExteriorAlgebra ℝ (Fin 4 → ℝ))) :
    topExteriorCoeff 4 (chernWeilGenusForm 1 Q Ω) =
      ((PowerSeries.coeff 2 (PowerSeries.logOf Q) : ℚ) : ℝ) *
        topExteriorCoeff 4 (-(1 / (8 * Real.pi ^ 2)) • Matrix.trace (Ω ^ 2)) := by
  rw [chernWeilGenusForm_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_zero, pow_one, map_add,
    topExteriorCoeff_one 4, show (4 : ℕ) ≠ 0 by decide, ite_false, zero_add,
    show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton, map_smul, smul_eq_mul]; congr 2; ring

private theorem chernWeilGenusDensity_one_eq_mul (hdim : Module.finrank ℝ E = 4)
    (o : Manifold.Orientation I M (Fin 4)) (Q : PowerSeries ℚ)
    (h0 : PowerSeries.constantCoeff Q = 1) (h1 : PowerSeries.coeff 1 Q = 0) (x : M) :
    chernWeilGenusDensity I M 1 hdim o Q x =
      ((PowerSeries.coeff 2 Q : ℚ) : ℝ) * firstPontryaginDensity I M hdim o x := by
  rw [chernWeilGenusDensity_def, firstPontryaginDensity_def]
  simp only [show (0 : ℕ) < 1 by decide, dite_true]
  rw [chernWeilGenusForm_one_topExteriorCoeff, coeff_two_logOf_of_coeff_one_zero Q h0 h1]

/-- In dimension `4`, the Hirzebruch `L`-genus density equals `(1 / 3) * p_1`. -/
theorem hirzebruchLDensity_one (hdim : Module.finrank ℝ E = 4)
    (o : Manifold.Orientation I M (Fin 4)) (x : M) :
    hirzebruchLDensity I M 1 hdim o x = (1 / 3 : ℝ) * firstPontryaginDensity I M hdim o x := by
  rw [hirzebruchLDensity_def, chernWeilGenusDensity_one_eq_mul I M hdim o _
    (constantCoeff_hirzebruchLSeries ℚ) (coeff_hirzebruchLSeries_of_odd ℚ odd_one),
    coeff_two_hirzebruchLSeries]; norm_num

/-- In dimension `4`, the `Â`-genus density equals `-(1 / 24) * p_1`. -/
theorem aHatDensity_one (hdim : Module.finrank ℝ E = 4)
    (o : Manifold.Orientation I M (Fin 4)) (x : M) :
    aHatDensity I M 1 hdim o x = -(1 / 24 : ℝ) * firstPontryaginDensity I M hdim o x := by
  rw [aHatDensity_def, chernWeilGenusDensity_one_eq_mul I M hdim o _ (constantCoeff_aHatSeries ℚ)
    (coeff_aHatSeries_of_odd ℚ odd_one), coeff_two_aHatSeries]; norm_num

/-- In dimension `4`, the Hirzebruch `L`-genus and `Â`-genus densities satisfy `L_1 = -8 Â_1`. -/
theorem hirzebruchLDensity_eq_neg_eight_mul_aHatDensity_one (hdim : Module.finrank ℝ E = 4)
    (o : Manifold.Orientation I M (Fin 4)) (x : M) :
    hirzebruchLDensity I M 1 hdim o x = -8 * aHatDensity I M 1 hdim o x := by
  rw [hirzebruchLDensity_one, aHatDensity_one]; ring

/-- **`SO(4)`-invariance of the first Pontryagin density**. -/
theorem firstPontryaginDensity_eq_of_posOrthonormalBasis (hdim : Module.finrank ℝ E = 4)
    (o : Manifold.Orientation I M (Fin 4)) (x : M)
    (e : OrthonormalBasis (Fin 4) ℝ (TangentSpace I x)) (he : riemannianVolumeForm o x e = 1) :
    firstPontryaginDensity I M hdim o x = topExteriorCoeff 4
      (-(1 / (8 * Real.pi ^ 2)) • Matrix.trace ((curvatureTwoFormMatrix I M x e) ^ 2)) := by
  have hL := chernWeilGenusDensity_eq_of_posOrthonormalBasis I M 1 hdim o (hirzebruchLSeries ℚ) x e
    he
  rw [← hirzebruchLDensity_def, hirzebruchLDensity_one, chernWeilGenusForm_one_topExteriorCoeff,
    coeff_two_logOf_of_coeff_one_zero _ (constantCoeff_hirzebruchLSeries ℚ)
      (coeff_hirzebruchLSeries_of_odd ℚ odd_one), coeff_two_hirzebruchLSeries,
    show ((algebraMap ℚ ℚ (1 / 3) : ℚ) : ℝ) = 1 / 3 by norm_num] at hL; linarith

/-- Reversing orientation on an oriented `4`-manifold negates `firstPontryaginDensity`. -/
theorem firstPontryaginDensity_neg_orientation (hdim : Module.finrank ℝ E = 4)
    (o : Manifold.Orientation I M (Fin 4)) (x : M) :
    firstPontryaginDensity I M hdim (-o) x = -firstPontryaginDensity I M hdim o x := by
  have h := hirzebruchLDensity_neg_orientation I M le_rfl hdim o x
  rw [hirzebruchLDensity_one, hirzebruchLDensity_one] at h; linarith

/-- **Constant sectional curvature vanishing**: `Ω² = 0` implies `chernWeilGenusDensity = 0`. -/
theorem chernWeilGenusDensity_eq_zero_of_hasConstantSectionalCurvature {k : ℕ} (hk : 1 ≤ k)
    (hdim : Module.finrank ℝ E = 4 * k) (o : Manifold.Orientation I M (Fin (4 * k)))
    (Q : PowerSeries ℚ) (x : M) (c : ℝ)
    (hR : ∀ u v w : TangentSpace I x,
      (leviCivitaConnection I M).curvatureTensor x u v w = c • (⟪v, w⟫_ℝ • u - ⟪u, w⟫_ℝ • v)) :
    chernWeilGenusDensity I M k hdim o Q x = 0 := by
  let e := posOrthonormalBasis I M k hdim o x; let Ω := curvatureTwoFormMatrix I M x e
  let θ : Fin (4 * k) → ExteriorAlgebra ℝ (Fin (4 * k) → ℝ) :=
    fun i ↦ ExteriorAlgebra.ι ℝ (Pi.single i (1 : ℝ))
  have hpair (u v : Fin (4 * k)) : (∑ a, ∑ b, (c * ((if a = u then (1 : ℝ) else 0) *
      (if b = v then (1 : ℝ) else 0))) • (θ a * θ b)) = c • (θ u * θ v) := by
    rw [Finset.sum_eq_single u (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [h]) (by simp),
      Finset.sum_eq_single v (fun _ _ h ↦ by simp [h]) (by simp)]; simp
  have hΩ (p q : Fin (4 * k)) : Ω p q = c • (θ p * θ q) := by
    rw [show Ω p q = _ from curvatureTwoFormMatrix_apply I M x e p q]
    simp_rw [hR, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
      orthonormal_iff_ite.mp e.orthonormal, mul_sub, sub_smul, Finset.sum_sub_distrib]
    change (1 / 2 : ℝ) • ((∑ a, ∑ b, _) - ∑ a, ∑ b, _) = _
    rw [show (∑ a, ∑ b, (c * ((if b = q then (1 : ℝ) else 0) *
          (if a = p then (1 : ℝ) else 0))) • (θ a * θ b)) = c • (θ p * θ q) by
        simpa only [mul_comm (if _ = q then (1 : ℝ) else 0)] using hpair p q,
      hpair q p, ← smul_sub, eq_neg_of_add_eq_zero_right (ExteriorAlgebra.ι_add_mul_swap
        (Pi.single (M := fun _ : Fin (4 * k) ↦ ℝ) p 1) (Pi.single q 1)),
      sub_neg_eq_add, ← two_smul ℝ, smul_smul, smul_smul]; congr 1; ring
  have hsq : Ω ^ 2 = 0 := by
    ext p s; rw [sq, Matrix.mul_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun q _ ↦ by
      rw [hΩ p q, hΩ q s, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        show θ p * θ q * (θ q * θ s) = θ p * ((θ q * θ q) * θ s) by simp only [mul_assoc],
        ExteriorAlgebra.ι_sq_zero, zero_mul, mul_zero, smul_zero, smul_zero]
  change topExteriorCoeff (4 * k) (chernWeilGenusForm k Q Ω) = 0; rw [chernWeilGenusForm_def]
  rw [show (∑ j ∈ Finset.Icc 1 k, ((PowerSeries.coeff (2 * j) (PowerSeries.logOf Q) : ℚ) : ℝ) •
      (((-1 : ℝ) ^ j / (2 * (2 * Real.pi) ^ (2 * j))) • Matrix.trace (Ω ^ (2 * j)))) = 0 from
    Finset.sum_eq_zero fun j hj ↦ by
      have := (Finset.mem_Icc.mp hj).1
      rw [pow_mul Ω 2 j, hsq, zero_pow (by omega : j ≠ 0), Matrix.trace_zero, smul_zero, smul_zero],
    Finset.sum_eq_single 0 (fun _ _ hm ↦ by simp [zero_pow hm]) (by simp)]
  simp [topExteriorCoeff_one (4 * k), show 4 * k ≠ 0 by omega]

/-- For `1 ≤ k`, flat curvature at `x` implies `chernWeilGenusDensity = 0` at `x`. -/
theorem chernWeilGenusDensity_eq_zero_of_curvatureTensor_eq_zero {k : ℕ} (hk : 1 ≤ k)
    (hdim : Module.finrank ℝ E = 4 * k) (o : Manifold.Orientation I M (Fin (4 * k)))
    (Q : PowerSeries ℚ) {x : M} (hR : (leviCivitaConnection I M).curvatureTensor x = 0) :
    chernWeilGenusDensity I M k hdim o Q x = 0 :=
  chernWeilGenusDensity_eq_zero_of_hasConstantSectionalCurvature I M hk hdim o Q x 0
    fun _ _ _ ↦ by simp [hR]
end ChernWeilGenus

section ChernWeilSphere
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ}
  [Fact (Module.finrank ℝ E = 4 * k + 1)]
  (o : Manifold.Orientation (𝓡 (4 * k)) (Metric.sphere (0 : E) 1) (Fin (4 * k)))
  (x : Metric.sphere (0 : E) 1)
/-- On any oriented unit round sphere `S^{4k}` (`1 ≤ k`), `hirzebruchLDensity = 0`. -/
theorem hirzebruchLDensity_sphere_eq_zero (hk : 1 ≤ k) :
    hirzebruchLDensity (𝓡 (4 * k)) (Metric.sphere (0 : E) 1) k
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4 * k)) o x = 0 :=
  chernWeilGenusDensity_eq_zero_of_hasConstantSectionalCurvature (𝓡 (4 * k))
    (Metric.sphere (0 : E) 1) hk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4 * k))
    o (hirzebruchLSeries ℚ) x 1 fun _ _ _ ↦ by rw [curvatureTensor_sphere, one_smul]

/-- On any oriented unit round sphere `S^{4k}` (`1 ≤ k`), `aHatDensity = 0`. -/
theorem aHatDensity_sphere_eq_zero (hk : 1 ≤ k) :
    aHatDensity (𝓡 (4 * k)) (Metric.sphere (0 : E) 1) k
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4 * k)) o x = 0 :=
  chernWeilGenusDensity_eq_zero_of_hasConstantSectionalCurvature (𝓡 (4 * k))
    (Metric.sphere (0 : E) 1) hk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4 * k))
    o (aHatSeries ℚ) x 1 fun _ _ _ ↦ by rw [curvatureTensor_sphere, one_smul]
end ChernWeilSphere

end TauCeti
