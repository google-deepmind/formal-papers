module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Data.Finsupp.SMul

import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Continuous Dual of Arbitrary Real Products, Product Constraint Operators, and Normal Cones

This module develops four connected components for infinite-index product constraints in locally
convex and variational analysis:

1. **Bourbaki's dual characterization for arbitrary products**:
   `finsuppToStrongDualPi T : (T →₀ ℝ) →ₗ[ℝ] StrongDual ℝ (T → ℝ)` embeds finitely supported
   families into the continuous dual of the product space `T → ℝ` equipped with the product
   topology, and is a linear isomorphism (`finsuppEquivStrongDualPi` and
   `strongDualPiEquivFinsupp`), extending cleanly to products `F × (T → ℝ)` via
   `prodPiStrongDualEquiv`.
2. **Universal product constraint operators, differentiability, and adjoints**:
   `prodPiMap H g` and `prodPiCLM A g'` satisfy the categorical product characterizations
   `eq_prodPiMap_iff`, `continuous_prodPiMap_iff`, and `eq_prodPiCLM_iff`. In the product topology
   on `F × (T → ℝ)`, both TVS Fréchet differentiability (`hasFDerivAt_prodPiMap_iff`) and the
   norm-normalized and directional limit characterizations (`tendsto_inv_norm_prodPiMap_sub_iff`,
   `tendsto_inv_norm_prodPiMap_sub_iff_hasFDerivAt`, `tendsto_inv_smul_prodPiMap_sub_iff`,
   `HasFDerivAt.tendsto_inv_smul_prodPiMap_sub`, `eq_prodPiCLM_of_tendsto_inv_norm`) reduce
   exactly to componentwise differentiability of `H` and each `g t`. The adjoint `prodPiAdjoint`
   satisfies `prodPiAdjoint A g' (prodPiStrongDualEquiv F T (yStar, μ)) =`
   `yStar.comp A + μ.sum (fun t c ↦ c • g' t)`.
3. **Nonpositive orthant cone and convex normal-cone characterization**:
   `nonposOrthant T` and `eqNonposCone F T = {(0 : F)} ×ˢ nonposOrthant T` are convex and closed
   (when `T1Space F`). For `tvsNormalCone`, we prove the local seminormed equivalence
   `mem_tvsNormalCone_iff_eventually_norm_le_of_convex`, the exact complementarity
   characterization `mem_tvsNormalCone_eqNonposCone_iff`, and the adjoint normal-cone image
   formula `mem_image_prodPiAdjoint_tvsNormalCone_eqNonposCone_iff`.
4. **Non-vacuity and sharpness witnesses on `T = ℕ`**:
   explicit dual representation `2 * x 0 - 3 * x 5` on `ℕ → ℝ`, impossibility of a continuous
   functional evaluating to `1` on all unit basis vectors `Pi.single n 1`
   (`not_exists_strongDual_pi_nat_single_eq_one`), and a nonlinear infinite-constraint witness on
   `ℝ × ℝ → ℝ × (ℕ → ℝ)` with active constraint at `n = 3`.

## Main declarations

- `LocallyConvex.finsuppToStrongDualPi`, `LocallyConvex.finsuppToStrongDualPi_injective`,
  `LocallyConvex.finsuppToStrongDualPi_surjective`,
  `LocallyConvex.finsuppEquivStrongDualPi`, `LocallyConvex.strongDualPiEquivFinsupp`,
  `LocallyConvex.prodPiStrongDualEquiv`.
- `LocallyConvex.prodPiMap`, `LocallyConvex.eq_prodPiMap_iff`,
  `LocallyConvex.continuous_prodPiMap_iff`, `LocallyConvex.prodPiCLM`,
  `LocallyConvex.eq_prodPiCLM_iff`, `LocallyConvex.hasFDerivAtFilter_prodPiMap_iff`,
  `LocallyConvex.hasFDerivAt_prodPiMap_iff`, `LocallyConvex.hasFDerivWithinAt_prodPiMap_iff`,
  `LocallyConvex.hasFDerivAt_prodPiMap_iff'`, `LocallyConvex.eq_prodPiCLM_of_hasFDerivAt`,
  `LocallyConvex.tendsto_inv_norm_prodPiMap_sub_iff`,
  `LocallyConvex.tendsto_inv_norm_prodPiMap_sub_iff_hasFDerivAt`,
  `LocallyConvex.tendsto_inv_smul_prodPiMap_sub_iff`,
  `LocallyConvex.HasFDerivAt.tendsto_inv_smul_prodPiMap_sub`,
  `LocallyConvex.eq_prodPiCLM_of_tendsto_inv_norm`, `LocallyConvex.prodPiAdjoint`,
  `LocallyConvex.prodPiAdjoint_prodPiStrongDualEquiv`.
- `LocallyConvex.nonposOrthant`, `LocallyConvex.eqNonposCone`,
  `LocallyConvex.convex_eqNonposCone`, `LocallyConvex.isClosed_eqNonposCone`,
  `LocallyConvex.tvsNormalCone`, `LocallyConvex.isClosed_tvsNormalCone`,
  `LocallyConvex.mem_tvsNormalCone_iff_eventually_norm_le_of_convex`,
  `LocallyConvex.mem_tvsNormalCone_eqNonposCone_iff`,
  `LocallyConvex.mem_tvsNormalCone_eqNonposCone_iff'`,
  `LocallyConvex.mem_tvsNormalCone_eqNonposCone_prodPiMap_iff`,
  `LocallyConvex.mem_image_prodPiAdjoint_tvsNormalCone_eqNonposCone_pair_iff`,
  `LocallyConvex.mem_image_prodPiAdjoint_tvsNormalCone_eqNonposCone_iff`.
- `LocallyConvex.natTwoZeroSubThreeFive`,
  `LocallyConvex.strongDualPiEquivFinsupp_natTwoZeroSubThreeFive`,
  `LocallyConvex.not_exists_strongDual_pi_nat_single_eq_one`,
  `LocallyConvex.hasFDerivAt_prodPiMap_sample`,
  `LocallyConvex.sampleNormalMultiplier_witness`.

## References

* Ewa M. Bednarczuk, Krzysztof W. Leśniewski, Krzysztof E. Rutkowski,
  *Mangasarian-Fromovitz-type constraint qualification and optimality conditions for smooth
  infinite programming problems*, arXiv:2412.19642 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace LocallyConvex

section ProductDual

/-- The canonical linear map embedding finitely supported real families `T →₀ ℝ` into the
continuous dual `StrongDual ℝ (T → ℝ)` via `μ ↦ (x ↦ μ.sum (fun t c ↦ c * x t))`. -/
def finsuppToStrongDualPi (T : Type*) : (T →₀ ℝ) →ₗ[ℝ] StrongDual ℝ (T → ℝ) where
  toFun μ :=
    { toFun := fun x ↦ μ.sum fun t c ↦ c * x t
      map_add' := fun x y ↦ by
        simp only [Pi.add_apply, mul_add]
        exact Finsupp.sum_add
      map_smul' := fun r x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finsupp.mul_sum]
        refine Finsupp.sum_congr fun t _ ↦ ?_
        ring
      cont := continuous_finsetSum μ.support fun t _ ↦
        continuous_const.mul (continuous_apply t) }
  map_add' μ ν := by
    ext x
    change (μ + ν).sum (fun t c ↦ c * x t) =
      μ.sum (fun t c ↦ c * x t) + ν.sum (fun t c ↦ c * x t)
    exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) fun _ _ _ ↦ add_mul _ _ _
  map_smul' r μ := by
    ext x
    change (r • μ).sum (fun t c ↦ c * x t) = r * μ.sum (fun t c ↦ c * x t)
    rw [Finsupp.sum_smul_index' (fun _ ↦ zero_mul _), Finsupp.mul_sum]
    refine Finsupp.sum_congr fun t _ ↦ ?_
    simp only [smul_eq_mul, mul_assoc]

/-- Definitional unfolding of `LocallyConvex.finsuppToStrongDualPi`. -/
theorem finsuppToStrongDualPi_def (T : Type*) (μ : T →₀ ℝ) :
    finsuppToStrongDualPi T μ =
      { toFun := fun x ↦ μ.sum fun t c ↦ c * x t
        map_add' := fun x y ↦ by
          simp only [Pi.add_apply, mul_add]
          exact Finsupp.sum_add
        map_smul' := fun r x ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          rw [Finsupp.mul_sum]
          refine Finsupp.sum_congr fun t _ ↦ ?_
          ring
        cont := continuous_finsetSum μ.support fun t _ ↦
          continuous_const.mul (continuous_apply t) } := rfl

/-- Evaluation of `LocallyConvex.finsuppToStrongDualPi T μ` at `x : T → ℝ`. -/
@[simp, grind =]
theorem finsuppToStrongDualPi_apply (T : Type*) (μ : T →₀ ℝ) (x : T → ℝ) :
    finsuppToStrongDualPi T μ x = μ.sum fun t c ↦ c * x t := rfl

/-- Evaluation of `LocallyConvex.finsuppToStrongDualPi` on a single-point `Finsupp.single`. -/
@[grind =]
theorem finsuppToStrongDualPi_single (T : Type*) (t : T) (c : ℝ) (x : T → ℝ) :
    finsuppToStrongDualPi T (Finsupp.single t c) x = c * x t := by
  simp [Finsupp.sum_single_index]

/-- `LocallyConvex.finsuppToStrongDualPi T` is injective for every index type `T`. -/
theorem finsuppToStrongDualPi_injective (T : Type*) :
    Function.Injective (finsuppToStrongDualPi T) := by
  classical
  intro μ ν hμν
  ext t
  have h := DFunLike.congr_fun hμν (Pi.single t 1)
  simp only [finsuppToStrongDualPi_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finsupp.sum_ite_eq', Finsupp.mem_support_iff, ne_eq, ite_not] at h
  by_cases hμ : μ t = 0 <;> by_cases hν : ν t = 0 <;> simp_all

/-- `LocallyConvex.finsuppToStrongDualPi T` is surjective onto `StrongDual ℝ (T → ℝ)` for every
index type `T`, realizing every continuous linear functional on `T → ℝ` as a finite coordinate
combination. -/
theorem finsuppToStrongDualPi_surjective (T : Type*) :
    Function.Surjective (finsuppToStrongDualPi T) := by
  classical
  intro φ
  have hpre : φ ⁻¹' Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : T → ℝ) :=
    φ.continuous.continuousAt.preimage_mem_nhds (by
      rw [map_zero]
      exact Metric.ball_mem_nhds 0 zero_lt_one)
  rw [nhds_pi, Filter.mem_pi'] at hpre
  obtain ⟨I, U, hU, hsub⟩ := hpre
  have hvanish : ∀ y : T → ℝ, (∀ t ∈ I, y t = 0) → φ y = 0 := by
    intro y hy
    by_contra hne
    let R : ℝ := |φ y|⁻¹
    have hmem : R • y ∈ Set.pi (I : Set T) U := by
      intro t ht
      have h0 : (0 : ℝ) ∈ U t := mem_of_mem_nhds (hU t)
      simpa [hy t ht] using h0
    have hball : |φ (R • y)| < 1 := by
      simpa [Metric.mem_ball, Real.dist_eq] using hsub hmem
    rw [φ.map_smul, smul_eq_mul, abs_mul, abs_inv, abs_abs,
      inv_mul_cancel₀ (abs_ne_zero.2 hne)] at hball
    exact lt_irrefl (1 : ℝ) hball
  have hsingle : ∀ t ∉ I, φ (Pi.single t (1 : ℝ)) = 0 := by
    intro t htI
    refine hvanish (Pi.single t 1) fun s hs ↦ ?_
    have hst : s ≠ t := fun h ↦ htI (h ▸ hs)
    simp [Pi.single_eq_of_ne hst]
  let μ : T →₀ ℝ := Finsupp.onFinset I (fun t ↦ φ (Pi.single t 1)) fun t ht ↦ by
    by_contra htI
    exact ht (hsingle t htI)
  refine ⟨μ, ?_⟩
  ext x
  have hy : ∀ s ∈ I, (x - ∑ t ∈ I, x t • Pi.single t (1 : ℝ)) s = 0 := by
    intro s hs
    simp [Pi.sub_apply, Finset.sum_apply, Pi.single_apply, hs]
  have hφy : φ (x - ∑ t ∈ I, x t • Pi.single t (1 : ℝ)) = 0 := hvanish _ hy
  rw [map_sub, map_sum, sub_eq_zero] at hφy
  rw [finsuppToStrongDualPi_apply,
    Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset _ (fun _ _ ↦ zero_mul _)]
  rw [hφy]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finsupp.onFinset_apply, φ.map_smul, smul_eq_mul, mul_comm]

/-- Canonical linear equivalence `(T →₀ ℝ) ≃ₗ[ℝ] StrongDual ℝ (T → ℝ)` identifying finitely
supported real families with the continuous dual of the product space `T → ℝ`. -/
def finsuppEquivStrongDualPi (T : Type*) : (T →₀ ℝ) ≃ₗ[ℝ] StrongDual ℝ (T → ℝ) :=
  LinearEquiv.ofBijective (finsuppToStrongDualPi T)
    ⟨finsuppToStrongDualPi_injective T, finsuppToStrongDualPi_surjective T⟩

/-- Definitional unfolding of `LocallyConvex.finsuppEquivStrongDualPi` as a linear map. -/
theorem finsuppEquivStrongDualPi_def (T : Type*) :
    (finsuppEquivStrongDualPi T : (T →₀ ℝ) →ₗ[ℝ] StrongDual ℝ (T → ℝ)) =
      finsuppToStrongDualPi T := rfl

/-- Evaluation of `LocallyConvex.finsuppEquivStrongDualPi T μ` at `x : T → ℝ`. -/
@[simp, grind =]
theorem finsuppEquivStrongDualPi_apply (T : Type*) (μ : T →₀ ℝ) (x : T → ℝ) :
    finsuppEquivStrongDualPi T μ x = μ.sum fun t c ↦ c * x t := rfl

/-- Inverse linear equivalence `StrongDual ℝ (T → ℝ) ≃ₗ[ℝ] (T →₀ ℝ)` sending a continuous linear
functional on `T → ℝ` to its finitely supported coordinate representation. -/
def strongDualPiEquivFinsupp (T : Type*) : StrongDual ℝ (T → ℝ) ≃ₗ[ℝ] (T →₀ ℝ) :=
  (finsuppEquivStrongDualPi T).symm

/-- Definitional unfolding of `LocallyConvex.strongDualPiEquivFinsupp`. -/
theorem strongDualPiEquivFinsupp_def (T : Type*) :
    strongDualPiEquivFinsupp T = (finsuppEquivStrongDualPi T).symm := rfl

/-- Left-inverse cancellation for `LocallyConvex.strongDualPiEquivFinsupp`. -/
@[simp, grind =]
theorem strongDualPiEquivFinsupp_finsuppToStrongDualPi (T : Type*) (μ : T →₀ ℝ) :
    strongDualPiEquivFinsupp T (finsuppToStrongDualPi T μ) = μ :=
  (finsuppEquivStrongDualPi T).symm_apply_apply μ

/-- Right-inverse cancellation for `LocallyConvex.strongDualPiEquivFinsupp`. -/
@[simp, grind =]
theorem finsuppToStrongDualPi_strongDualPiEquivFinsupp (T : Type*) (φ : StrongDual ℝ (T → ℝ)) :
    finsuppToStrongDualPi T (strongDualPiEquivFinsupp T φ) = φ :=
  (finsuppEquivStrongDualPi T).apply_symm_apply φ

/-- Coordinate-sum evaluation of `LocallyConvex.strongDualPiEquivFinsupp T φ` without requiring
`DecidableEq T`. -/
@[simp]
theorem strongDualPiEquivFinsupp_sum_mul (T : Type*) (φ : StrongDual ℝ (T → ℝ)) (x : T → ℝ) :
    (strongDualPiEquivFinsupp T φ).sum (fun t c ↦ c * x t) = φ x :=
  DFunLike.congr_fun (finsuppToStrongDualPi_strongDualPiEquivFinsupp T φ) x

/-- Pointwise coordinate formula for `LocallyConvex.strongDualPiEquivFinsupp T φ` at `t : T`. -/
@[simp, grind =]
theorem strongDualPiEquivFinsupp_apply (T : Type*) [DecidableEq T]
    (φ : StrongDual ℝ (T → ℝ)) (t : T) :
    strongDualPiEquivFinsupp T φ t = φ (Pi.single t 1) := by
  have h := strongDualPiEquivFinsupp_sum_mul T φ (Pi.single t 1)
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finsupp.sum_ite_eq',
    Finsupp.mem_support_iff, ne_eq, ite_not] at h
  by_cases h0 : strongDualPiEquivFinsupp T φ t = 0 <;> simp_all

/-- Evaluation of `(strongDualPiEquivFinsupp T).symm μ` at `x : T → ℝ`. -/
theorem strongDualPiEquivFinsupp_symm_apply (T : Type*) (μ : T →₀ ℝ) (x : T → ℝ) :
    (strongDualPiEquivFinsupp T).symm μ x = μ.sum fun t c ↦ c * x t := rfl

/-- Definitional symmetry between `finsuppEquivStrongDualPi` and `strongDualPiEquivFinsupp`. -/
theorem finsuppEquivStrongDualPi_symm_eq (T : Type*) :
    (finsuppEquivStrongDualPi T).symm = strongDualPiEquivFinsupp T := rfl

/-- Definitional symmetry between `strongDualPiEquivFinsupp` and `finsuppEquivStrongDualPi`. -/
theorem strongDualPiEquivFinsupp_symm_eq (T : Type*) :
    (strongDualPiEquivFinsupp T).symm = finsuppEquivStrongDualPi T := rfl

section ProdPiDual

variable (F T : Type*) [AddCommMonoid F] [Module ℝ F] [TopologicalSpace F] [ContinuousAdd F]

/-- Canonical linear equivalence `(StrongDual ℝ F × (T →₀ ℝ)) ≃ₗ[ℝ] StrongDual ℝ (F × (T → ℝ))`
sending `(yStar, μ)` to `(y, z) ↦ yStar y + μ.sum (fun t c ↦ c * z t)`. -/
def prodPiStrongDualEquiv :
    (StrongDual ℝ F × (T →₀ ℝ)) ≃ₗ[ℝ] StrongDual ℝ (F × (T → ℝ)) :=
  ((LinearEquiv.refl ℝ (StrongDual ℝ F)).prodCongr (finsuppEquivStrongDualPi T)).trans
    ContinuousLinearMap.coprodEquiv

/-- Definitional unfolding of `LocallyConvex.prodPiStrongDualEquiv`. -/
theorem prodPiStrongDualEquiv_def :
    prodPiStrongDualEquiv F T =
      ((LinearEquiv.refl ℝ (StrongDual ℝ F)).prodCongr (finsuppEquivStrongDualPi T)).trans
        ContinuousLinearMap.coprodEquiv := rfl

/-- Evaluation of `LocallyConvex.prodPiStrongDualEquiv F T (yStar, μ)` at `p : F × (T → ℝ)`. -/
@[simp, grind =]
theorem prodPiStrongDualEquiv_apply (yStar : StrongDual ℝ F) (μ : T →₀ ℝ) (p : F × (T → ℝ)) :
    prodPiStrongDualEquiv F T (yStar, μ) p = yStar p.1 + μ.sum fun t c ↦ c * p.2 t := by
  simp [prodPiStrongDualEquiv_def]

/-- Restriction of `LocallyConvex.prodPiStrongDualEquiv F T (yStar, μ)` to the first factor. -/
@[simp, grind =]
theorem prodPiStrongDualEquiv_comp_inl (yStar : StrongDual ℝ F) (μ : T →₀ ℝ) :
    (prodPiStrongDualEquiv F T (yStar, μ)).comp (.inl ℝ F (T → ℝ)) = yStar := by
  ext y
  simp

/-- Restriction of `LocallyConvex.prodPiStrongDualEquiv F T (yStar, μ)` to the second factor. -/
@[simp, grind =]
theorem prodPiStrongDualEquiv_comp_inr (yStar : StrongDual ℝ F) (μ : T →₀ ℝ) :
    (prodPiStrongDualEquiv F T (yStar, μ)).comp (.inr ℝ F (T → ℝ)) = finsuppToStrongDualPi T μ := by
  ext z
  simp

/-- First component of the inverse of `LocallyConvex.prodPiStrongDualEquiv F T`. -/
@[simp, grind =]
theorem prodPiStrongDualEquiv_symm_fst (Λ : StrongDual ℝ (F × (T → ℝ))) :
    ((prodPiStrongDualEquiv F T).symm Λ).1 = Λ.comp (.inl ℝ F (T → ℝ)) := rfl

/-- Second component of the inverse of `LocallyConvex.prodPiStrongDualEquiv F T`. -/
@[simp, grind =]
theorem prodPiStrongDualEquiv_symm_snd (Λ : StrongDual ℝ (F × (T → ℝ))) :
    ((prodPiStrongDualEquiv F T).symm Λ).2 =
      strongDualPiEquivFinsupp T (Λ.comp (.inr ℝ F (T → ℝ))) := rfl

/-- Pointwise evaluation of the first inverse component of `prodPiStrongDualEquiv F T`. -/
theorem prodPiStrongDualEquiv_symm_apply_fst (Λ : StrongDual ℝ (F × (T → ℝ))) (y : F) :
    ((prodPiStrongDualEquiv F T).symm Λ).1 y = Λ (y, 0) := rfl

/-- Coordinate formula for the second inverse component of `prodPiStrongDualEquiv F T`. -/
theorem prodPiStrongDualEquiv_symm_apply_snd [DecidableEq T]
    (Λ : StrongDual ℝ (F × (T → ℝ))) (t : T) :
    ((prodPiStrongDualEquiv F T).symm Λ).2 t = Λ (0, Pi.single t 1) := by
  simp

end ProdPiDual

end ProductDual

section UniversalProductOperator

section Map

variable {E F T : Type*}

/-- The universal product constraint map `x ↦ (H x, fun t ↦ g t x)` into `F × (T → ℝ)`. -/
def prodPiMap (H : E → F) (g : T → E → ℝ) (x : E) : F × (T → ℝ) :=
  (H x, fun t ↦ g t x)

/-- Definitional unfolding of `LocallyConvex.prodPiMap`. -/
theorem prodPiMap_def (H : E → F) (g : T → E → ℝ) :
    prodPiMap H g = fun x ↦ (H x, fun t ↦ g t x) := rfl

/-- Evaluation of `LocallyConvex.prodPiMap` at `x : E`. -/
@[simp, grind =]
theorem prodPiMap_apply (H : E → F) (g : T → E → ℝ) (x : E) :
    prodPiMap H g x = (H x, fun t ↦ g t x) := rfl

/-- Uniqueness characterization of `LocallyConvex.prodPiMap` via `Prod.fst` and coordinate
evaluations `Function.eval t ∘ Prod.snd`. -/
theorem eq_prodPiMap_iff (G : E → F × (T → ℝ)) (H : E → F) (g : T → E → ℝ) :
    G = prodPiMap H g ↔ Prod.fst ∘ G = H ∧ ∀ t, (Function.eval t ∘ Prod.snd) ∘ G = g t := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ ↦ rfl⟩
  · rintro ⟨h1, h2⟩
    ext x
    · exact congrFun h1 x
    · exact congrFun (h2 _) x

/-- Filter convergence equivalence for `LocallyConvex.prodPiMap` in the product topology on
`F × (T → ℝ)`. -/
theorem tendsto_prodPiMap_iff [TopologicalSpace F] {α : Type*} {l : Filter α}
    {φ : α → E} {H : E → F} {g : T → E → ℝ} {y : F} {z : T → ℝ} :
    Tendsto (fun a ↦ prodPiMap H g (φ a)) l (𝓝 (y, z)) ↔
      Tendsto (fun a ↦ H (φ a)) l (𝓝 y) ∧ ∀ t, Tendsto (fun a ↦ g t (φ a)) l (𝓝 (z t)) := by
  rw [nhds_prod_eq, Filter.tendsto_prod_iff', tendsto_pi_nhds]
  rfl

/-- Continuity equivalence for `LocallyConvex.prodPiMap` in the product topology on
`F × (T → ℝ)`. -/
theorem continuous_prodPiMap_iff [TopologicalSpace E] [TopologicalSpace F]
    {H : E → F} {g : T → E → ℝ} :
    Continuous (prodPiMap H g) ↔ Continuous H ∧ ∀ t, Continuous (g t) := by
  simp only [prodPiMap_def, continuous_prodMk, continuous_pi_iff]

/-- Pointwise continuity equivalence for `LocallyConvex.prodPiMap` in the product topology on
`F × (T → ℝ)`. -/
theorem continuousAt_prodPiMap_iff [TopologicalSpace E] [TopologicalSpace F]
    {H : E → F} {g : T → E → ℝ} {xBar : E} :
    ContinuousAt (prodPiMap H g) xBar ↔ ContinuousAt H xBar ∧ ∀ t, ContinuousAt (g t) xBar :=
  tendsto_prodPiMap_iff

end Map

section CLM

variable {E F T : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
  [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F]

/-- The universal continuous linear map `x ↦ (A x, fun t ↦ g' t x)` from `E` into `F × (T → ℝ)`
induced by `A : E →L[ℝ] F` and `g' : T → StrongDual ℝ E`. -/
def prodPiCLM (A : E →L[ℝ] F) (g' : T → StrongDual ℝ E) : E →L[ℝ] F × (T → ℝ) :=
  A.prod (ContinuousLinearMap.pi g')

/-- Definitional unfolding of `LocallyConvex.prodPiCLM`. -/
theorem prodPiCLM_def (A : E →L[ℝ] F) (g' : T → StrongDual ℝ E) :
    prodPiCLM A g' = A.prod (ContinuousLinearMap.pi g') := rfl

/-- Evaluation of `LocallyConvex.prodPiCLM` at `x : E`. -/
@[simp, grind =]
theorem prodPiCLM_apply (A : E →L[ℝ] F) (g' : T → StrongDual ℝ E) (x : E) :
    prodPiCLM A g' x = (A x, fun t ↦ g' t x) := rfl

/-- First projection of `LocallyConvex.prodPiCLM`. -/
@[simp]
theorem fst_comp_prodPiCLM (A : E →L[ℝ] F) (g' : T → StrongDual ℝ E) :
    (ContinuousLinearMap.fst ℝ F (T → ℝ)).comp (prodPiCLM A g') = A := rfl

/-- Coordinate projection of the second factor of `LocallyConvex.prodPiCLM`. -/
@[simp]
theorem proj_comp_snd_comp_prodPiCLM (A : E →L[ℝ] F) (g' : T → StrongDual ℝ E) (t : T) :
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T ↦ ℝ) t).comp
      ((ContinuousLinearMap.snd ℝ F (T → ℝ)).comp (prodPiCLM A g')) = g' t := rfl

/-- Uniqueness characterization of `LocallyConvex.prodPiCLM` via the projections onto `F` and each
coordinate `t : T`. -/
theorem eq_prodPiCLM_iff (L : E →L[ℝ] F × (T → ℝ)) (A : E →L[ℝ] F) (g' : T → StrongDual ℝ E) :
    L = prodPiCLM A g' ↔
      (ContinuousLinearMap.fst ℝ F (T → ℝ)).comp L = A ∧
        ∀ t, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T ↦ ℝ) t).comp
          ((ContinuousLinearMap.snd ℝ F (T → ℝ)).comp L) = g' t := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ ↦ rfl⟩
  · rintro ⟨h1, h2⟩
    ext x
    · exact DFunLike.congr_fun h1 x
    · exact DFunLike.congr_fun (h2 _) x

end CLM

section Differentiability

/-- Componentwise characterization of TVS `HasFDerivAtFilter` for `prodPiMap H g` in the
product topology on `F × (T → ℝ)`. -/
theorem hasFDerivAtFilter_prodPiMap_iff {E F T : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousSMul ℝ F]
    {H : E → F} {g : T → E → ℝ} {A : E →L[ℝ] F} {g' : T → StrongDual ℝ E} {L : Filter (E × E)} :
    HasFDerivAtFilter (prodPiMap H g) (prodPiCLM A g') L ↔
      HasFDerivAtFilter H A L ∧ ∀ t, HasFDerivAtFilter (g t) (g' t) L := by
  simp only [hasFDerivAtFilter_iff_isLittleOTVS]
  have heq :
      (fun p : E × E ↦ prodPiMap H g p.1 - prodPiMap H g p.2 - prodPiCLM A g' (p.1 - p.2)) =
        (fun p : E × E ↦ (H p.1 - H p.2 - A (p.1 - p.2),
          fun t ↦ g t p.1 - g t p.2 - g' t (p.1 - p.2))) := rfl
  rw [heq, Asymptotics.isLittleOTVS_prodMk_left, Asymptotics.isLittleOTVS_pi]

/-- Componentwise characterization of TVS Fréchet differentiability of `prodPiMap H g` in the
product topology on `F × (T → ℝ)`. -/
theorem hasFDerivAt_prodPiMap_iff {E F T : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousSMul ℝ F]
    {H : E → F} {g : T → E → ℝ} {A : E →L[ℝ] F} {g' : T → StrongDual ℝ E} {xBar : E} :
    HasFDerivAt (prodPiMap H g) (prodPiCLM A g') xBar ↔
      HasFDerivAt H A xBar ∧ ∀ t, HasFDerivAt (g t) (g' t) xBar :=
  hasFDerivAtFilter_prodPiMap_iff

/-- Componentwise characterization of TVS Fréchet differentiability within a set `s` for
`prodPiMap H g` in the product topology on `F × (T → ℝ)`. -/
theorem hasFDerivWithinAt_prodPiMap_iff {E F T : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousSMul ℝ F]
    {H : E → F} {g : T → E → ℝ} {A : E →L[ℝ] F} {g' : T → StrongDual ℝ E}
    {s : Set E} {xBar : E} :
    HasFDerivWithinAt (prodPiMap H g) (prodPiCLM A g') s xBar ↔
      HasFDerivWithinAt H A s xBar ∧ ∀ t, HasFDerivWithinAt (g t) (g' t) s xBar :=
  hasFDerivAtFilter_prodPiMap_iff

/-- Componentwise characterization of TVS Fréchet differentiability of `prodPiMap H g` with an
arbitrary candidate continuous linear map `L : E →L[ℝ] F × (T → ℝ)`. -/
theorem hasFDerivAt_prodPiMap_iff' {E F T : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousSMul ℝ F]
    {H : E → F} {g : T → E → ℝ} {L : E →L[ℝ] F × (T → ℝ)} {xBar : E} :
    HasFDerivAt (prodPiMap H g) L xBar ↔
      HasFDerivAt H ((ContinuousLinearMap.fst ℝ F (T → ℝ)).comp L) xBar ∧
        ∀ t, HasFDerivAt (g t)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T ↦ ℝ) t).comp
            ((ContinuousLinearMap.snd ℝ F (T → ℝ)).comp L)) xBar := by
  let A : E →L[ℝ] F := (ContinuousLinearMap.fst ℝ F (T → ℝ)).comp L
  let g' : T → StrongDual ℝ E := fun t ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T ↦ ℝ) t).comp
      ((ContinuousLinearMap.snd ℝ F (T → ℝ)).comp L)
  have hL : L = prodPiCLM A g' := (eq_prodPiCLM_iff L A g').2 ⟨rfl, fun _ ↦ rfl⟩
  conv_lhs => rw [hL]
  exact hasFDerivAt_prodPiMap_iff

/-- Uniqueness of the TVS Fréchet derivative of `prodPiMap H g` forces equality with
`prodPiCLM A g'` when `F` is Hausdorff. -/
theorem eq_prodPiCLM_of_hasFDerivAt {E F T : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousAdd F] [ContinuousSMul ℝ F]
    [T2Space F]
    {H : E → F} {g : T → E → ℝ} {L : E →L[ℝ] F × (T → ℝ)}
    {A : E →L[ℝ] F} {g' : T → StrongDual ℝ E} {xBar : E}
    (hL : HasFDerivAt (prodPiMap H g) L xBar)
    (hH : HasFDerivAt H A xBar) (hg : ∀ t, HasFDerivAt (g t) (g' t) xBar) :
    L = prodPiCLM A g' :=
  hL.unique (hasFDerivAt_prodPiMap_iff.2 ⟨hH, hg⟩)

/-- Product-topology characterization of normalized difference-quotient convergence
`‖h‖⁻¹ • (prodPiMap H g (xBar + h) - prodPiMap H g xBar - prodPiCLM A g' h) → 0` along any
filter `l : Filter E`. -/
theorem tendsto_inv_norm_prodPiMap_sub_iff {E F T : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {l : Filter E} {H : E → F} {g : T → E → ℝ} {A : E →L[ℝ] F} {g' : T → StrongDual ℝ E}
    {xBar : E} :
    Tendsto (fun h : E ↦
        ‖h‖⁻¹ • (prodPiMap H g (xBar + h) - prodPiMap H g xBar - prodPiCLM A g' h)) l (𝓝 0) ↔
      Tendsto (fun h : E ↦ ‖h‖⁻¹ • (H (xBar + h) - H xBar - A h)) l (𝓝 0) ∧
        ∀ t, Tendsto (fun h : E ↦ ‖h‖⁻¹ * (g t (xBar + h) - g t xBar - g' t h)) l (𝓝 0) := by
  have heq : (fun h : E ↦
      ‖h‖⁻¹ • (prodPiMap H g (xBar + h) - prodPiMap H g xBar - prodPiCLM A g' h)) =
      fun h : E ↦ (‖h‖⁻¹ • (H (xBar + h) - H xBar - A h),
        fun t ↦ ‖h‖⁻¹ * (g t (xBar + h) - g t xBar - g' t h)) := rfl
  rw [heq, show (0 : F × (T → ℝ)) = (0, 0) from rfl, nhds_prod_eq, Filter.tendsto_prod_iff',
    tendsto_pi_nhds]
  rfl

private lemma hasFDerivAt_iff_tendsto_inv_norm_smul {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : E → Y} {f' : E →L[ℝ] Y} {xBar : E} :
    HasFDerivAt f f' xBar ↔
      Tendsto (fun h : E ↦ ‖h‖⁻¹ • (f (xBar + h) - f xBar - f' h)) (𝓝[≠] 0) (𝓝 0) := by
  rw [hasFDerivAt_iff_isLittleOTVS, ← map_add_left_nhds_zero xBar,
    Asymptotics.isLittleOTVS_map]
  simp only [Function.comp_def, add_sub_cancel_left]
  have hzero : (fun h : E ↦ f (xBar + h) - f xBar - f' h) 0 = 0 := by simp
  have huniv : insert (0 : E) ({0}ᶜ) = univ := by
    ext z
    simp [em]
  rw [← nhdsWithin_univ, ← huniv,
    Asymptotics.isLittleOTVS_insert (f := fun h : E ↦ f (xBar + h) - f xBar - f' h) hzero,
    Asymptotics.isLittleOTVS_iff_isLittleO]
  have hiff :
      (fun h : E ↦ f (xBar + h) - f xBar - f' h) =o[𝓝[{0}ᶜ] (0 : E)] (fun h : E ↦ h) ↔
        Tendsto (fun h : E ↦ ‖h‖⁻¹ * ‖f (xBar + h) - f xBar - f' h‖) (𝓝[≠] 0) (𝓝 0) := by
    rw [← Asymptotics.isLittleO_norm_left, ← Asymptotics.isLittleO_norm_right,
      Asymptotics.isLittleO_iff_tendsto]
    · simp [div_eq_inv_mul, Set.compl_eq_univ_sdiff]
    · intro x hx
      rw [norm_eq_zero.1 hx]
      simp
  rw [hiff]
  conv_rhs => rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_congr fun h ↦ ?_
  simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg h))]

/-- Exact equivalence between product-topology convergence of the `‖h‖⁻¹`-rescaled remainder and
componentwise Fréchet differentiability of `H` and every `g t` when `F` is seminormed. -/
theorem tendsto_inv_norm_prodPiMap_sub_iff_hasFDerivAt {E F T : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {H : E → F} {g : T → E → ℝ} {A : E →L[ℝ] F} {g' : T → StrongDual ℝ E} {xBar : E} :
    Tendsto (fun h : E ↦
        ‖h‖⁻¹ • (prodPiMap H g (xBar + h) - prodPiMap H g xBar - prodPiCLM A g' h))
        (𝓝[≠] 0) (𝓝 0) ↔
      HasFDerivAt H A xBar ∧ ∀ t, HasFDerivAt (g t) (g' t) xBar := by
  rw [tendsto_inv_norm_prodPiMap_sub_iff, hasFDerivAt_iff_tendsto_inv_norm_smul]
  refine and_congr_right fun _ ↦ forall_congr' fun t ↦ ?_
  simpa [smul_eq_mul] using
    (hasFDerivAt_iff_tendsto_inv_norm_smul (f := g t) (f' := g' t) (xBar := xBar)).symm

/-- Product-topology directional difference-quotient equivalence for `prodPiMap H g`. -/
theorem tendsto_inv_smul_prodPiMap_sub_iff {E F T : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {l : Filter ℝ} {H : E → F} {g : T → E → ℝ} {xBar d : E} {y : F × (T → ℝ)} :
    Tendsto (fun r : ℝ ↦ r⁻¹ • (prodPiMap H g (xBar + r • d) - prodPiMap H g xBar)) l (𝓝 y) ↔
      Tendsto (fun r : ℝ ↦ r⁻¹ • (H (xBar + r • d) - H xBar)) l (𝓝 y.1) ∧
        ∀ t, Tendsto (fun r : ℝ ↦ r⁻¹ * (g t (xBar + r • d) - g t xBar)) l (𝓝 (y.2 t)) := by
  rw [nhds_prod_eq, Filter.tendsto_prod_iff', tendsto_pi_nhds]
  rfl

/-- Componentwise Fréchet differentiability of `H` and every `g t` implies directional
differentiability of `prodPiMap H g` in the product topology on `F × (T → ℝ)`. -/
theorem HasFDerivAt.tendsto_inv_smul_prodPiMap_sub {E F T : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousAdd F] [ContinuousSMul ℝ F]
    {H : E → F} {g : T → E → ℝ} {A : E →L[ℝ] F} {g' : T → StrongDual ℝ E} {xBar : E}
    (hH : HasFDerivAt H A xBar) (hg : ∀ t, HasFDerivAt (g t) (g' t) xBar) (d : E) :
    Tendsto (fun r : ℝ ↦ r⁻¹ • (prodPiMap H g (xBar + r • d) - prodPiMap H g xBar))
      (𝓝[≠] (0 : ℝ)) (𝓝 (prodPiCLM A g' d)) := by
  have hprod : HasFDerivAt (prodPiMap H g) (prodPiCLM A g') xBar :=
    hasFDerivAt_prodPiMap_iff.2 ⟨hH, hg⟩
  have hr₀ : Tendsto (fun r : ℝ ↦ r • d) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : E)) := by
    have hc : Tendsto (fun r : ℝ ↦ r • d) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) • d)) :=
      (continuous_id.smul continuous_const).tendsto 0
    rw [zero_smul] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  have hinv : Tendsto (fun r : ℝ ↦ r⁻¹ • (r • d)) (𝓝[≠] (0 : ℝ)) (𝓝 d) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [smul_smul, inv_mul_cancel₀ hr, one_smul]
  have hw := hprod.hasFDerivWithinAt (s := univ)
  exact hw.lim hr₀ (Eventually.of_forall fun _ ↦ mem_univ _) hinv

/-- Uniqueness of an operator `L : E →L[ℝ] F × (T → ℝ)` satisfying the `‖h‖⁻¹`-normalized limit in
the product topology on `F × (T → ℝ)` when `F` is a Hausdorff topological vector space. -/
theorem eq_prodPiCLM_of_tendsto_inv_norm {E F T : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F] [T2Space F]
    {H : E → F} {g : T → E → ℝ} {L : E →L[ℝ] F × (T → ℝ)}
    {A : E →L[ℝ] F} {g' : T → StrongDual ℝ E} {xBar : E}
    (hL : Tendsto (fun h : E ↦
      ‖h‖⁻¹ • (prodPiMap H g (xBar + h) - prodPiMap H g xBar - L h)) (𝓝[≠] 0) (𝓝 0))
    (hM : Tendsto (fun h : E ↦
      ‖h‖⁻¹ • (prodPiMap H g (xBar + h) - prodPiMap H g xBar - prodPiCLM A g' h))
        (𝓝[≠] 0) (𝓝 0)) :
    L = prodPiCLM A g' := by
  have hdiff : Tendsto (fun h : E ↦ ‖h‖⁻¹ • (prodPiCLM A g' h - L h)) (𝓝[≠] 0) (𝓝 0) := by
    have hsub := hL.sub hM
    simp only [sub_zero] at hsub
    refine hsub.congr fun h ↦ ?_
    rw [← smul_sub]
    congr 1
    abel
  refine ContinuousLinearMap.ext fun d ↦ ?_
  by_cases hd : d = 0
  · simp [hd]
    rfl
  · have hdn : 0 < ‖d‖ := norm_pos_iff.2 hd
    have hray : Tendsto (fun r : ℝ ↦ r • d) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : E)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Tendsto (fun r : ℝ ↦ r • d) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) • d)) :=
          (continuous_id.smul continuous_const).tendsto 0
        rw [zero_smul] at hc
        exact hc.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact smul_ne_zero (ne_of_gt hr) hd
    refine Prod.ext ?_ (funext fun t ↦ ?_)
    · have hconst : Tendsto
          (fun _ : ℝ ↦ ‖d‖⁻¹ • (A d - (L d).1)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : F)) := by
        have hcomp := (continuous_fst.tendsto (0 : F × (T → ℝ))).comp (hdiff.comp hray)
        refine hcomp.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r hr
        have hpos : 0 < r := hr
        simp only [Function.comp_apply, prodPiCLM_apply, map_smul, norm_smul,
          Real.norm_of_nonneg hpos.le, Prod.smul_fst, Prod.fst_sub]
        rw [← smul_sub, smul_smul, mul_inv, mul_comm r⁻¹ ‖d‖⁻¹, mul_assoc,
          inv_mul_cancel₀ hpos.ne', mul_one]
      have hzero : ‖d‖⁻¹ • (A d - (L d).1) = 0 :=
        tendsto_nhds_unique tendsto_const_nhds hconst
      have hsub0 : A d - (L d).1 = 0 := by
        calc
          A d - (L d).1 = ‖d‖ • (‖d‖⁻¹ • (A d - (L d).1)) := by
            rw [smul_smul, mul_inv_cancel₀ hdn.ne', one_smul]
          _ = 0 := by rw [hzero, smul_zero]
      exact (sub_eq_zero.1 hsub0).symm
    · have hconst : Tendsto
          (fun _ : ℝ ↦ ‖d‖⁻¹ * (g' t d - (L d).2 t)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        have hcomp := (((continuous_apply t).comp continuous_snd).tendsto
          (0 : F × (T → ℝ))).comp (hdiff.comp hray)
        refine hcomp.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r hr
        have hpos : 0 < r := hr
        simp only [Function.comp_apply, prodPiCLM_apply, map_smul, norm_smul,
          Real.norm_of_nonneg hpos.le, Prod.smul_snd, Prod.snd_sub, Pi.smul_apply, Pi.sub_apply,
          smul_eq_mul]
        field_simp [hpos.ne', hdn.ne']
      have hzero : ‖d‖⁻¹ * (g' t d - (L d).2 t) = 0 :=
        tendsto_nhds_unique tendsto_const_nhds hconst
      rcases mul_eq_zero.1 hzero with hinv0 | hsub0
      · exact False.elim (inv_ne_zero hdn.ne' hinv0)
      · exact (sub_eq_zero.1 hsub0).symm

end Differentiability

section Adjoint

section AdjointDef

variable {E F T : Type*}
  [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
  [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F]

/-- The dual transpose (adjoint) map `StrongDual ℝ (F × (T → ℝ)) →ₗ[ℝ] StrongDual ℝ E` sending
`Λ` to `Λ.comp (prodPiCLM A g')`. -/
def prodPiAdjoint (A : E →L[ℝ] F) (g' : T → StrongDual ℝ E) :
    StrongDual ℝ (F × (T → ℝ)) →ₗ[ℝ] StrongDual ℝ E where
  toFun Λ := Λ.comp (prodPiCLM A g')
  map_add' Λ₁ Λ₂ := by ext x; simp
  map_smul' r Λ := by ext x; simp

/-- Definitional unfolding of `LocallyConvex.prodPiAdjoint`. -/
theorem prodPiAdjoint_def (A : E →L[ℝ] F) (g' : T → StrongDual ℝ E)
    (Λ : StrongDual ℝ (F × (T → ℝ))) :
    prodPiAdjoint A g' Λ = Λ.comp (prodPiCLM A g') := rfl

/-- Evaluation of `LocallyConvex.prodPiAdjoint` as precomposition with `prodPiCLM`. -/
@[simp, grind =]
theorem prodPiAdjoint_apply (A : E →L[ℝ] F) (g' : T → StrongDual ℝ E)
    (Λ : StrongDual ℝ (F × (T → ℝ))) :
    prodPiAdjoint A g' Λ = Λ.comp (prodPiCLM A g') := rfl

end AdjointDef

/-- Explicit multiplier expansion of `LocallyConvex.prodPiAdjoint` applied to
`prodPiStrongDualEquiv F T (yStar, μ)`. -/
@[grind =]
theorem prodPiAdjoint_prodPiStrongDualEquiv {E F T : Type*}
    [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] [TopologicalSpace F] [ContinuousAdd F]
    (A : E →L[ℝ] F) (g' : T → StrongDual ℝ E)
    (yStar : StrongDual ℝ F) (μ : T →₀ ℝ) :
    prodPiAdjoint A g' (prodPiStrongDualEquiv F T (yStar, μ)) =
      yStar.comp A + μ.sum fun t c ↦ c • g' t := by
  ext x
  simp only [prodPiAdjoint_apply, ContinuousLinearMap.comp_apply, prodPiCLM_apply,
    prodPiStrongDualEquiv_apply, add_apply, Finsupp.sum, FunLike.coe_sum,
    Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

end Adjoint

end UniversalProductOperator

section NormalCone

/-- The nonpositive orthant `{z : T → ℝ | ∀ t, z t ≤ 0}` in the product space `T → ℝ`. -/
def nonposOrthant (T : Type*) : Set (T → ℝ) :=
  {z | ∀ t, z t ≤ 0}

/-- Definitional unfolding of `LocallyConvex.nonposOrthant`. -/
theorem nonposOrthant_def (T : Type*) :
    nonposOrthant T = {z : T → ℝ | ∀ t, z t ≤ 0} := rfl

/-- Membership characterization of `LocallyConvex.nonposOrthant`. -/
@[simp, grind =]
theorem mem_nonposOrthant_iff (T : Type*) (z : T → ℝ) :
    z ∈ nonposOrthant T ↔ ∀ t, z t ≤ 0 := Iff.rfl

/-- Zero belongs to `LocallyConvex.nonposOrthant T`. -/
theorem zero_mem_nonposOrthant (T : Type*) : (0 : T → ℝ) ∈ nonposOrthant T :=
  fun _ ↦ le_rfl

/-- `LocallyConvex.nonposOrthant T` is convex. -/
theorem convex_nonposOrthant (T : Type*) : Convex ℝ (nonposOrthant T) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb _ t
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hz₁ t))
    (mul_nonpos_of_nonneg_of_nonpos hb (hz₂ t))

/-- `LocallyConvex.nonposOrthant T` is closed in the product topology on `T → ℝ`. -/
theorem isClosed_nonposOrthant (T : Type*) : IsClosed (nonposOrthant T) := by
  have heq : nonposOrthant T = ⋂ t : T, (fun z : T → ℝ ↦ z t) ⁻¹' Iic 0 := by
    ext z
    simp
  rw [heq]
  exact isClosed_iInter fun t ↦ isClosed_Iic.preimage (continuous_apply t)

/-- The equality-inequality product cone `{(0 : F)} ×ˢ nonposOrthant T` in `F × (T → ℝ)`. -/
def eqNonposCone (F T : Type*) [Zero F] : Set (F × (T → ℝ)) :=
  {(0 : F)} ×ˢ nonposOrthant T

/-- Definitional unfolding of `LocallyConvex.eqNonposCone`. -/
theorem eqNonposCone_def (F T : Type*) [Zero F] :
    eqNonposCone F T = {(0 : F)} ×ˢ nonposOrthant T := rfl

/-- Membership characterization of `LocallyConvex.eqNonposCone`. -/
@[simp, grind =]
theorem mem_eqNonposCone_iff (F T : Type*) [Zero F] (p : F × (T → ℝ)) :
    p ∈ eqNonposCone F T ↔ p.1 = 0 ∧ ∀ t, p.2 t ≤ 0 := Iff.rfl

/-- Zero belongs to `LocallyConvex.eqNonposCone F T`. -/
theorem zero_mem_eqNonposCone (F T : Type*) [Zero F] : (0 : F × (T → ℝ)) ∈ eqNonposCone F T :=
  ⟨rfl, zero_mem_nonposOrthant T⟩

/-- `LocallyConvex.eqNonposCone F T` is convex. -/
theorem convex_eqNonposCone (F T : Type*) [AddCommMonoid F] [Module ℝ F] :
    Convex ℝ (eqNonposCone F T) :=
  (convex_singleton (0 : F)).prod (convex_nonposOrthant T)

/-- `LocallyConvex.eqNonposCone F T` is closed whenever `F` is a `T1Space`. -/
theorem isClosed_eqNonposCone (F T : Type*) [Zero F] [TopologicalSpace F] [T1Space F] :
    IsClosed (eqNonposCone F T) :=
  isClosed_singleton.prod (isClosed_nonposOrthant T)

/-- The topological-vector-space convex normal cone to `K : Set Y` at `yBar : Y`:
`{Λ : StrongDual ℝ Y | yBar ∈ K ∧ ∀ y ∈ K, Λ (y - yBar) ≤ 0}`. -/
def tvsNormalCone {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    (K : Set Y) (yBar : Y) : Set (StrongDual ℝ Y) :=
  {Λ | yBar ∈ K ∧ ∀ y ∈ K, Λ (y - yBar) ≤ 0}

/-- Definitional unfolding of `LocallyConvex.tvsNormalCone`. -/
theorem tvsNormalCone_def {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    (K : Set Y) (yBar : Y) :
    tvsNormalCone K yBar = {Λ : StrongDual ℝ Y | yBar ∈ K ∧ ∀ y ∈ K, Λ (y - yBar) ≤ 0} := rfl

/-- Membership characterization of `LocallyConvex.tvsNormalCone`. -/
@[simp, grind =]
theorem mem_tvsNormalCone_iff {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    {K : Set Y} {yBar : Y} {Λ : StrongDual ℝ Y} :
    Λ ∈ tvsNormalCone K yBar ↔ yBar ∈ K ∧ ∀ y ∈ K, Λ (y - yBar) ≤ 0 := Iff.rfl

/-- Outside `K`, `LocallyConvex.tvsNormalCone K yBar` is empty. -/
theorem tvsNormalCone_of_notMem {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    {K : Set Y} {yBar : Y} (hy : yBar ∉ K) :
    tvsNormalCone K yBar = ∅ :=
  eq_empty_of_forall_notMem fun _ hΛ ↦ hy hΛ.1

/-- Zero belongs to `LocallyConvex.tvsNormalCone K yBar` if and only if `yBar ∈ K`. -/
@[grind =]
theorem zero_mem_tvsNormalCone_iff {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    {K : Set Y} {yBar : Y} :
    (0 : StrongDual ℝ Y) ∈ tvsNormalCone K yBar ↔ yBar ∈ K := by
  simp

/-- `LocallyConvex.tvsNormalCone K yBar` is closed under addition. -/
theorem add_mem_tvsNormalCone {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    {K : Set Y} {yBar : Y} {Λ₁ Λ₂ : StrongDual ℝ Y}
    (h₁ : Λ₁ ∈ tvsNormalCone K yBar) (h₂ : Λ₂ ∈ tvsNormalCone K yBar) :
    Λ₁ + Λ₂ ∈ tvsNormalCone K yBar :=
  ⟨h₁.1, fun y hy ↦ by
    change Λ₁ (y - yBar) + Λ₂ (y - yBar) ≤ 0
    exact add_nonpos (h₁.2 y hy) (h₂.2 y hy)⟩

/-- `LocallyConvex.tvsNormalCone K yBar` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_tvsNormalCone {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    {K : Set Y} {yBar : Y} {r : ℝ} (hr : 0 ≤ r) {Λ : StrongDual ℝ Y}
    (hΛ : Λ ∈ tvsNormalCone K yBar) :
    r • Λ ∈ tvsNormalCone K yBar :=
  ⟨hΛ.1, fun y hy ↦ by
    change r * Λ (y - yBar) ≤ 0
    exact mul_nonpos_of_nonneg_of_nonpos hr (hΛ.2 y hy)⟩

/-- `LocallyConvex.tvsNormalCone K yBar` is convex. -/
theorem convex_tvsNormalCone {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    (K : Set Y) (yBar : Y) : Convex ℝ (tvsNormalCone K yBar) :=
  fun _ h₁ _ h₂ _ _ ha hb _ ↦ add_mem_tvsNormalCone
    (smul_mem_tvsNormalCone ha h₁) (smul_mem_tvsNormalCone hb h₂)

/-- `LocallyConvex.tvsNormalCone K yBar` is closed in the strong dual `StrongDual ℝ Y` whenever
`[ContinuousSMul ℝ Y]`. -/
theorem isClosed_tvsNormalCone {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]
    [ContinuousSMul ℝ Y] (K : Set Y) (yBar : Y) : IsClosed (tvsNormalCone K yBar) := by
  by_cases hyBar : yBar ∈ K
  · have heq :
        tvsNormalCone K yBar = ⋂ y ∈ K, (fun Λ : StrongDual ℝ Y ↦ Λ (y - yBar)) ⁻¹' Iic 0 := by
      ext Λ
      simp [hyBar]
    rw [heq]
    exact isClosed_biInter fun y _ ↦ isClosed_Iic.preimage (continuous_eval_const (y - yBar))
  · rw [tvsNormalCone_of_notMem hyBar]
    exact isClosed_empty

/-- In a real seminormed space, `tvsNormalCone K yBar` for a convex set `K` coincides with the
local Fréchet normal cone condition `∀ ε > 0, ∀ᶠ y in 𝓝[K] yBar, Λ (y - yBar) ≤ ε * ‖y - yBar‖`. -/
theorem mem_tvsNormalCone_iff_eventually_norm_le_of_convex {Y : Type*}
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : Set Y} (hK : Convex ℝ K) {yBar : Y} {Λ : StrongDual ℝ Y} :
    Λ ∈ tvsNormalCone K yBar ↔
      yBar ∈ K ∧ ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝[K] yBar, Λ (y - yBar) ≤ ε * ‖y - yBar‖ := by
  constructor
  · intro ⟨hyBar, hle⟩
    refine ⟨hyBar, fun ε hε ↦ eventually_nhdsWithin_of_forall fun y hy ↦ ?_⟩
    exact (hle y hy).trans (mul_nonneg hε.le (norm_nonneg _))
  · rintro ⟨hyBar, hloc⟩
    refine ⟨hyBar, fun y hy ↦ ?_⟩
    by_cases hnorm : ‖y - yBar‖ = 0
    · have hev := hloc 1 zero_lt_one
      rw [Metric.nhdsWithin_basis_ball.eventually_iff] at hev
      obtain ⟨δ, hδ, hball⟩ := hev
      have hy_mem : y ∈ Metric.ball yBar δ ∩ K :=
        ⟨by simpa [Metric.mem_ball, dist_eq_norm, hnorm] using hδ, hy⟩
      have hres := hball hy_mem
      rw [hnorm, mul_zero] at hres
      exact hres
    · have hpos : 0 < ‖y - yBar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnorm)
      refine le_of_forall_pos_le_add fun η hη ↦ ?_
      have hev := hloc (η / ‖y - yBar‖) (div_pos hη hpos)
      rw [Metric.nhdsWithin_basis_ball.eventually_iff] at hev
      obtain ⟨δ, hδ, hball⟩ := hev
      let t : ℝ := min 1 (δ / (2 * ‖y - yBar‖))
      have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hδ (by positivity))
      have hyt_mem : (1 - t) • yBar + t • y ∈ K :=
        hK hyBar hy (sub_nonneg.2 (min_le_left _ _)) ht_pos.le (by ring)
      have hyt_sub : (1 - t) • yBar + t • y - yBar = t • (y - yBar) := by
        rw [sub_smul, one_smul, smul_sub]
        abel
      have hyt_norm : ‖(1 - t) • yBar + t • y - yBar‖ < δ := by
        rw [hyt_sub, norm_smul, Real.norm_of_nonneg ht_pos.le]
        calc
          t * ‖y - yBar‖ ≤ (δ / (2 * ‖y - yBar‖)) * ‖y - yBar‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le
          _ = δ / 2 := by field_simp
          _ < δ := half_lt_self hδ
      have hineq := hball ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hyt_norm, hyt_mem⟩
      rw [hyt_sub, Λ.map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht_pos.le] at hineq
      have hineq' : t * Λ (y - yBar) ≤ t * ((η / ‖y - yBar‖) * ‖y - yBar‖) := by linarith
      rw [div_mul_cancel₀ η hpos.ne', mul_le_mul_iff_right₀ ht_pos] at hineq'
      linarith

section EqNonposNormalCone

private lemma sum_mul_update_sub_self {T : Type*} [DecidableEq T] (μ : T →₀ ℝ) (zBar : T → ℝ)
    (t : T) (v : ℝ) :
    μ.sum (fun s c ↦ c * (Function.update zBar t v s - zBar s)) = μ t * (v - zBar t) := by
  rw [Finsupp.sum]
  have hsingle : ∀ s ∈ μ.support,
      μ s * (Function.update zBar t v s - zBar s) =
        if s = t then μ t * (v - zBar t) else 0 := by
    intro s _
    by_cases hst : s = t
    · subst hst; simp
    · simp [hst]
  rw [Finset.sum_congr rfl hsingle]
  by_cases ht : t ∈ μ.support
  · simp [ht]
  · have hμt : μ t = 0 := Finsupp.notMem_support_iff.1 ht
    simp [hμt]

variable {F T : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousAdd F]

/-- Exact KKT-multiplier characterization of membership in
`tvsNormalCone (eqNonposCone F T) (0, zBar)` for `zBar ∈ nonposOrthant T`. -/
theorem mem_tvsNormalCone_eqNonposCone_iff {zBar : T → ℝ} (hzBar : zBar ∈ nonposOrthant T)
    (yStar : StrongDual ℝ F) (μ : T →₀ ℝ) :
    prodPiStrongDualEquiv F T (yStar, μ) ∈ tvsNormalCone (eqNonposCone F T) (0, zBar) ↔
      (∀ t, 0 ≤ μ t) ∧ (∀ t, μ t ≠ 0 → zBar t = 0) := by
  classical
  have hmem0 : ((0 : F), zBar) ∈ eqNonposCone F T := ⟨rfl, hzBar⟩
  constructor
  · intro hΛ
    have hle : ∀ z : T → ℝ, (∀ t, z t ≤ 0) → μ.sum (fun t c ↦ c * (z t - zBar t)) ≤ 0 := by
      intro z hz
      have h := hΛ.2 (0, z) ⟨rfl, hz⟩
      simpa [prodPiStrongDualEquiv_apply, sub_zero, map_zero, zero_add] using h
    have hnonneg : ∀ t, 0 ≤ μ t := by
      intro t
      have hz1 : ∀ s, Function.update zBar t (zBar t - 1) s ≤ 0 := by
        intro s
        by_cases hst : s = t
        · subst hst; simp only [Function.update_self]; linarith [hzBar s]
        · simp [hst, hzBar s]
      have hsum := hle (Function.update zBar t (zBar t - 1)) hz1
      rw [sum_mul_update_sub_self] at hsum
      linarith
    refine ⟨hnonneg, fun t ht0 ↦ ?_⟩
    have hz2 : ∀ s, Function.update zBar t 0 s ≤ 0 := by
      intro s
      by_cases hst : s = t
      · subst hst; simp
      · simp [hst, hzBar s]
    have hsum := hle (Function.update zBar t 0) hz2
    rw [sum_mul_update_sub_self] at hsum
    have hprod : 0 ≤ μ t * zBar t := by linarith
    have hprod' : μ t * zBar t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hnonneg t) (hzBar t)
    exact (mul_eq_zero.1 (le_antisymm hprod' hprod)).resolve_left ht0
  · rintro ⟨hnonneg, hcomp⟩
    refine ⟨hmem0, ?_⟩
    rintro ⟨y, z⟩ ⟨hy, hz⟩
    have hy0 : y = 0 := hy
    subst hy0
    simp only [prodPiStrongDualEquiv_apply, Prod.fst_sub, sub_self, map_zero, Prod.snd_sub,
      Pi.sub_apply, zero_add]
    refine Finset.sum_nonpos fun t ht ↦ ?_
    dsimp only
    have hμt : μ t ≠ 0 := Finsupp.mem_support_iff.1 ht
    rw [hcomp t hμt, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (hnonneg t) (hz t)

/-- Characterization of `Λ ∈ tvsNormalCone (eqNonposCone F T) (0, zBar)` for a general
functional `Λ : StrongDual ℝ (F × (T → ℝ))` via `(prodPiStrongDualEquiv F T).symm Λ`. -/
theorem mem_tvsNormalCone_eqNonposCone_iff' {zBar : T → ℝ} (hzBar : zBar ∈ nonposOrthant T)
    (Λ : StrongDual ℝ (F × (T → ℝ))) :
    Λ ∈ tvsNormalCone (eqNonposCone F T) (0, zBar) ↔
      (∀ t, 0 ≤ ((prodPiStrongDualEquiv F T).symm Λ).2 t) ∧
        (∀ t, ((prodPiStrongDualEquiv F T).symm Λ).2 t ≠ 0 → zBar t = 0) := by
  have hΛ : Λ = prodPiStrongDualEquiv F T
      (((prodPiStrongDualEquiv F T).symm Λ).1, ((prodPiStrongDualEquiv F T).symm Λ).2) := by
    rw [Prod.mk.eta, LinearEquiv.apply_symm_apply]
  conv_lhs => rw [hΛ]
  exact mem_tvsNormalCone_eqNonposCone_iff hzBar _ _

/-- Product-map normal-cone characterization at `prodPiMap H g xBar` when `H xBar = 0` and
`∀ t, g t xBar ≤ 0`. -/
theorem mem_tvsNormalCone_eqNonposCone_prodPiMap_iff {E : Type*}
    {H : E → F} {g : T → E → ℝ} {xBar : E}
    (hH : H xBar = 0) (hg : ∀ t, g t xBar ≤ 0)
    (yStar : StrongDual ℝ F) (μ : T →₀ ℝ) :
    prodPiStrongDualEquiv F T (yStar, μ) ∈ tvsNormalCone (eqNonposCone F T) (prodPiMap H g xBar) ↔
      (∀ t, 0 ≤ μ t) ∧ (∀ t, μ t ≠ 0 → g t xBar = 0) := by
  have heq : prodPiMap H g xBar = (0, fun t ↦ g t xBar) := by
    simp [prodPiMap_apply, hH]
  rw [heq]
  exact mem_tvsNormalCone_eqNonposCone_iff hg yStar μ

end EqNonposNormalCone

section AdjointImage

variable {E F T : Type*}
  [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousAdd F]

/-- Exact characterization of the adjoint image of `tvsNormalCone (eqNonposCone F T) (0, zBar)`
under `prodPiAdjoint A g'`. -/
theorem mem_image_prodPiAdjoint_tvsNormalCone_eqNonposCone_pair_iff
    (A : E →L[ℝ] F) (g' : T → StrongDual ℝ E) {zBar : T → ℝ} (hzBar : zBar ∈ nonposOrthant T)
    {ξ : StrongDual ℝ E} :
    ξ ∈ prodPiAdjoint A g' '' tvsNormalCone (eqNonposCone F T) (0, zBar) ↔
      ∃ (yStar : StrongDual ℝ F) (μ : T →₀ ℝ),
        (∀ t, 0 ≤ μ t) ∧ (∀ t, μ t ≠ 0 → zBar t = 0) ∧
          ξ = yStar.comp A + μ.sum fun t c ↦ c • g' t := by
  constructor
  · rintro ⟨Λ, hΛ, rfl⟩
    obtain ⟨⟨yStar, μ⟩, hrepr⟩ := (prodPiStrongDualEquiv F T).surjective Λ
    rw [← hrepr] at hΛ ⊢
    have hcond := (mem_tvsNormalCone_eqNonposCone_iff hzBar yStar μ).1 hΛ
    exact ⟨yStar, μ, hcond.1, hcond.2, prodPiAdjoint_prodPiStrongDualEquiv A g' yStar μ⟩
  · rintro ⟨yStar, μ, hnonneg, hcomp, rfl⟩
    refine ⟨prodPiStrongDualEquiv F T (yStar, μ), ?_,
      prodPiAdjoint_prodPiStrongDualEquiv A g' yStar μ⟩
    exact (mem_tvsNormalCone_eqNonposCone_iff hzBar yStar μ).2 ⟨hnonneg, hcomp⟩

/-- Exact characterization of `prodPiAdjoint A g' '' tvsNormalCone (eqNonposCone F T)
(prodPiMap H g xBar)` when `H xBar = 0` and `∀ t, g t xBar ≤ 0`. -/
theorem mem_image_prodPiAdjoint_tvsNormalCone_eqNonposCone_iff
    (A : E →L[ℝ] F) (g' : T → StrongDual ℝ E)
    {H : E → F} {g : T → E → ℝ} {xBar : E}
    (hH : H xBar = 0) (hg : ∀ t, g t xBar ≤ 0) {ξ : StrongDual ℝ E} :
    ξ ∈ prodPiAdjoint A g' '' tvsNormalCone (eqNonposCone F T) (prodPiMap H g xBar) ↔
      ∃ (yStar : StrongDual ℝ F) (μ : T →₀ ℝ),
        (∀ t, 0 ≤ μ t) ∧ (∀ t, μ t ≠ 0 → g t xBar = 0) ∧
          ξ = yStar.comp A + μ.sum fun t c ↦ c • g' t := by
  have heq : prodPiMap H g xBar = (0, fun t ↦ g t xBar) := by
    simp [prodPiMap_apply, hH]
  rw [heq]
  exact mem_image_prodPiAdjoint_tvsNormalCone_eqNonposCone_pair_iff A g' hg

end AdjointImage

end NormalCone

section Witnesses

/-- Concrete continuous linear functional `x ↦ 2 * x 0 - 3 * x 5` on the infinite product
`ℕ → ℝ`. -/
def natTwoZeroSubThreeFive : StrongDual ℝ (ℕ → ℝ) :=
  (2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ ↦ ℝ) 0 -
    (3 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ ↦ ℝ) 5

/-- Evaluation of `LocallyConvex.natTwoZeroSubThreeFive`. -/
@[simp]
theorem natTwoZeroSubThreeFive_apply (x : ℕ → ℝ) :
    natTwoZeroSubThreeFive x = 2 * x 0 - 3 * x 5 := by
  simp [natTwoZeroSubThreeFive]

/-- Positive witness for Bourbaki's theorem on `T = ℕ`: `natTwoZeroSubThreeFive` corresponds to
`Finsupp.single 0 2 + Finsupp.single 5 (-3)` with finite support `{0, 5}`. -/
theorem strongDualPiEquivFinsupp_natTwoZeroSubThreeFive :
    strongDualPiEquivFinsupp ℕ natTwoZeroSubThreeFive =
      Finsupp.single 0 2 + Finsupp.single 5 (-3) ∧
      (strongDualPiEquivFinsupp ℕ natTwoZeroSubThreeFive).support = {0, 5} := by
  have hrep : strongDualPiEquivFinsupp ℕ natTwoZeroSubThreeFive =
      Finsupp.single 0 2 + Finsupp.single 5 (-3) := by
    ext n
    rw [strongDualPiEquivFinsupp_apply, natTwoZeroSubThreeFive_apply]
    rcases eq_or_ne n 0 with rfl | h0
    · simp
    · rcases eq_or_ne n 5 with rfl | h5
      · simp
      · simp [Pi.single_eq_of_ne (Ne.symm h0), Pi.single_eq_of_ne (Ne.symm h5),
          Finsupp.single_eq_of_ne h0, Finsupp.single_eq_of_ne h5]
  refine ⟨hrep, ?_⟩
  rw [hrep]
  ext n
  simp only [Finsupp.mem_support_iff, add_apply, Finset.mem_insert,
    Finset.mem_singleton, Finsupp.single_apply]
  by_cases h0 : n = 0 <;> by_cases h5 : n = 5 <;> simp [h0, h5, eq_comm]

/-- Sharpness witness for Bourbaki's theorem on `T = ℕ`: no continuous linear functional on
`ℕ → ℝ` evaluates to `1` on every standard basis vector `Pi.single n 1`. -/
theorem not_exists_strongDual_pi_nat_single_eq_one :
    ¬ ∃ φ : StrongDual ℝ (ℕ → ℝ), ∀ n : ℕ, φ (Pi.single n 1) = 1 := by
  rintro ⟨φ, hφ⟩
  let μ : ℕ →₀ ℝ := strongDualPiEquivFinsupp ℕ φ
  let N : ℕ := μ.support.sup id + 1
  have hN_notMem : N ∉ μ.support := by
    intro hmem
    have hle : N ≤ μ.support.sup id := Finset.le_sup (f := id) hmem
    omega
  have hzero : μ N = 0 := Finsupp.notMem_support_iff.1 hN_notMem
  have hone : μ N = 1 := by
    simpa [μ] using (strongDualPiEquivFinsupp_apply ℕ φ N).trans (hφ N)
  linarith

/-- Sample nonlinear equality map `H (x, y) = x ^ 2 - 1` vanishing at `(1, 0)`. -/
def sampleEqMap (x : ℝ × ℝ) : ℝ :=
  x.1 ^ 2 - 1

/-- Sample infinite inequality constraint family `g n (x, y) = x + y - ((n : ℤ) - 3) ^ 2 - 1`,
active at `n = 3` and strictly negative for all `n ≠ 3` at `(1, 0)`. -/
def sampleIneqMap (n : ℕ) (x : ℝ × ℝ) : ℝ :=
  x.1 + x.2 - ((n : ℤ) - 3 : ℝ) ^ 2 - 1

/-- Fréchet derivative of `LocallyConvex.sampleEqMap` at `(1, 0)`. -/
def sampleEqDeriv : StrongDual ℝ (ℝ × ℝ) :=
  (2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ

/-- Fréchet derivative of `LocallyConvex.sampleIneqMap n` at `(1, 0)`. -/
def sampleIneqDeriv (_ : ℕ) : StrongDual ℝ (ℝ × ℝ) :=
  ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ

/-- Product-topology Fréchet differentiability of `prodPiMap sampleEqMap sampleIneqMap` at
`(1, 0) : ℝ × ℝ`. -/
theorem hasFDerivAt_prodPiMap_sample :
    HasFDerivAt (prodPiMap sampleEqMap sampleIneqMap)
      (prodPiCLM sampleEqDeriv sampleIneqDeriv) (1, 0) := by
  refine hasFDerivAt_prodPiMap_iff.2 ⟨?_, fun n ↦ ?_⟩
  · have hpow : HasFDerivAt (fun x : ℝ × ℝ ↦ x.1 ^ 2 - 1)
        ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (1, 0) := by
      have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((1 : ℝ), (0 : ℝ)))).pow 2)
      have h2 := h1.sub_const (1 : ℝ)
      simpa using h2
    exact hpow
  · have hlin : HasFDerivAt (fun x : ℝ × ℝ ↦ x.1 + x.2 - (((n : ℤ) - 3 : ℝ) ^ 2 + 1))
        (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) (1, 0) :=
      ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((1 : ℝ), (0 : ℝ)))).add
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((1 : ℝ), (0 : ℝ))))).sub_const
          (((n : ℤ) - 3 : ℝ) ^ 2 + 1)
    refine hlin.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
    simp only [sampleIneqMap]
    ring

/-- Concrete non-vacuity witness for the adjoint normal-cone image at `xBar = (1, 0)` with active
constraint at `n = 3`, together with forced vanishing of multipliers for all `n ≠ 3`. -/
theorem sampleNormalMultiplier_witness :
    ((10 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (7 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) ∈
      prodPiAdjoint sampleEqDeriv sampleIneqDeriv ''
        tvsNormalCone (eqNonposCone ℝ ℕ) (prodPiMap sampleEqMap sampleIneqMap (1, 0))) ∧
      ∀ (yStar : StrongDual ℝ ℝ) (μ : ℕ →₀ ℝ),
        prodPiStrongDualEquiv ℝ ℕ (yStar, μ) ∈
          tvsNormalCone (eqNonposCone ℝ ℕ) (prodPiMap sampleEqMap sampleIneqMap (1, 0)) →
        0 ≤ μ 3 ∧ ∀ n : ℕ, n ≠ 3 → μ n = 0 := by
  have hH : sampleEqMap (1, 0) = 0 := by norm_num [sampleEqMap]
  have hg : ∀ n, sampleIneqMap n (1, 0) ≤ 0 := fun n ↦ by
    simp only [sampleIneqMap]
    linarith [sq_nonneg ((n : ℤ) - 3 : ℝ)]
  constructor
  · rw [mem_image_prodPiAdjoint_tvsNormalCone_eqNonposCone_iff _ _ hH hg]
    refine ⟨(5 : ℝ) • ContinuousLinearMap.id ℝ ℝ, Finsupp.single 3 7, fun n ↦ ?_,
      fun n hn ↦ ?_, ?_⟩
    · by_cases hn3 : n = 3
      · subst hn3; simp
      · simp [Finsupp.single_eq_of_ne hn3]
    · by_cases hn3 : n = 3
      · subst hn3; norm_num [sampleIneqMap]
      · exact False.elim (hn (Finsupp.single_eq_of_ne hn3))
    · refine ContinuousLinearMap.ext fun p ↦ ?_
      simp [sampleEqDeriv, sampleIneqDeriv, Finsupp.sum_single_index]
      ring
  · intro yStar μ hmem
    rw [mem_tvsNormalCone_eqNonposCone_prodPiMap_iff hH hg] at hmem
    refine ⟨hmem.1 3, fun n hn3 ↦ ?_⟩
    by_contra hμn
    have hzero : sampleIneqMap n (1, 0) = 0 := hmem.2 n hμn
    have hsq : ((n : ℤ) - 3 : ℝ) ^ 2 = 0 := by
      simp only [sampleIneqMap] at hzero
      linarith
    have hdiff0 : ((n : ℤ) - 3 : ℝ) = 0 := sq_eq_zero_iff.1 hsq
    have hdiffZ : (n : ℤ) - 3 = 0 := by exact_mod_cast hdiff0
    exact hn3 (by omega)

end Witnesses

end LocallyConvex
