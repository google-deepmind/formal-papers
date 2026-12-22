module

public import PaperLib.Geometry.Convex.LpMinkowski.Basic
public import PaperLib.Geometry.Convex.MixedVolume.MinkowskiPolynomial
public import PaperLib.Geometry.Convex.Polytope.NormalCone
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Mixed Surface Area Measure of Convex Bodies

Constructs the Minkowski mixed surface area measure `Convex.mixedSurfaceAreaMeasure` on the unit
sphere $S^n = \mathrm{sphere}(0, 1) \subset \mathbb{R}^{n+1}$ associated to an $n$-tuple of convex
bodies $K_0, \dots, K_{n-1} \in \mathcal{K}^{n+1}$ via lattice Stone--Weierstrass density of
differences of support functions and the Riesz--Markov--Kakutani representation theorem.

## Main declarations

- `Convex.supportFunOnSphere`, `Convex.supportFunDiffSubmodule`,
  `Convex.dense_supportFunDiffSubmodule`: density of differences of support functions in
  `C(Metric.sphere (0 : E) 1, ℝ)` via lattice Stone--Weierstrass.
- `Convex.mixedSurfaceAreaMeasure`, `Convex.isFiniteMeasure_mixedSurfaceAreaMeasure`,
  `Convex.regular_mixedSurfaceAreaMeasure`,
  `Convex.mixedVolume_eq_inv_mul_integral_mixedSurfaceAreaMeasure`,
  `Convex.mixedVolume_eq_inv_mul_integral_mixedSurfaceAreaMeasure_supportFun`,
  `Convex.integral_innerSupportFun_mixedSurfaceAreaMeasure`,
  `Convex.measure_eq_of_integral_innerSupportFun_eq`, `Convex.mixedSurfaceAreaMeasure_unique`:
  existence, finiteness, regularity, integral representation, and uniqueness.
- `Convex.mixedSurfaceAreaMeasure_comp_equiv`, `Convex.mixedSurfaceAreaMeasure_vadd`,
  `Convex.mixedSurfaceAreaMeasure_map_linearIsometryEquiv`,
  `Convex.mixedSurfaceAreaMeasure_update_smul`, `Convex.mixedSurfaceAreaMeasure_update_add`,
  `Convex.mixedSurfaceAreaMeasure_univ`: symmetry, translation invariance, orthogonal equivariance,
  multilinearity, and total mass.
- `Convex.supportFaceSet_eq_vadd_facetShadow`,
  `Convex.mixedSurfaceAreaMeasure_polytope_eq_sum_dirac`,
  `Convex.exists_finset_mixedSurfaceAreaMeasure_polytope_eq_sum_dirac`,
  `Convex.mixedSurfaceAreaMeasure_polytope_singleton`,
  `Convex.mem_support_mixedSurfaceAreaMeasure_polytope_iff`,
  `Convex.support_mixedSurfaceAreaMeasure_polytope`: atomic Dirac representation, singleton weights,
  and explicit support characterization for polytopes.
- `Convex.mixedSurfaceAreaMeasure_fin_zero`, `Convex.mixedSurfaceAreaMeasure_closedBall_univ`,
  `Convex.mixedSurfaceAreaMeasure_singleton_eq_zero`: explicit nontrivial witnesses.
-/

public section

open Filter MeasureTheory Metric Module Set Topology
open scoped CompactlySupported ENNReal Pointwise RealInnerProductSpace

namespace Convex

/-! ### 1. Density of differences of support functions on the unit sphere -/

section SupportFunDiffDensity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The continuous restriction of a convex body's inner support function `K.innerSupportFun` to
the unit sphere `Metric.sphere (0 : E) 1`. -/
noncomputable def supportFunOnSphere (K : ConvexBody E) : C(Metric.sphere (0 : E) 1, ℝ) where
  toFun u := K.innerSupportFun u.val
  continuous_toFun := by
    let g : Metric.sphere (0 : E) 1 → Metric.closedBall (0 : StrongDual ℝ E) 1 := fun u ↦
      ⟨InnerProductSpace.toDual ℝ E u.val, by
        rw [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map,
          mem_sphere_zero_iff_norm.mp u.property]⟩
    have hg : Continuous g := Continuous.subtype_mk
      ((InnerProductSpace.toDual ℝ E).continuous.comp continuous_subtypeVal) _
    exact ((ConvexBody.continuous_supportFun_closedBall K).comp hg).congr fun u ↦
      (ConvexBody.innerSupportFun_eq_supportFun_toDual K u.val).symm

/-- Definitional unfolding of `Convex.supportFunOnSphere`. -/
theorem supportFunOnSphere_def (K : ConvexBody E) :
    (supportFunOnSphere K : Metric.sphere (0 : E) 1 → ℝ) = fun u ↦ K.innerSupportFun u.val := by
  rfl

@[simp, grind =]
theorem supportFunOnSphere_apply (K : ConvexBody E) (u : Metric.sphere (0 : E) 1) :
    supportFunOnSphere K u = K.innerSupportFun u.val := by rw [supportFunOnSphere_def]

@[simp]
theorem supportFunOnSphere_zero : supportFunOnSphere (0 : ConvexBody E) = 0 := by
  ext u; simp [ConvexBody.innerSupportFun_eq_supportFun_toDual, ConvexBody.supportFun_zero]

@[simp]
theorem supportFunOnSphere_add (K L : ConvexBody E) :
    supportFunOnSphere (K + L) = supportFunOnSphere K + supportFunOnSphere L := by
  ext u; simp [ConvexBody.innerSupportFun_eq_supportFun_toDual, ConvexBody.supportFun_add]

theorem supportFunOnSphere_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (K : ConvexBody E) :
    supportFunOnSphere (c • K) = c • supportFunOnSphere K := by
  ext u
  simp [ConvexBody.innerSupportFun_eq_supportFun_toDual,
    ConvexBody.supportFun_smul_eq_mul_of_nonneg hc]

@[simp]
theorem supportFunOnSphere_convexJoin (K L : ConvexBody E) :
    supportFunOnSphere (K.convexJoin L) = supportFunOnSphere K ⊔ supportFunOnSphere L := by
  ext u; simp [ConvexBody.innerSupportFun_convexJoin]

theorem supportFunOnSphere_singleton (x : E) (u : Metric.sphere (0 : E) 1) :
    supportFunOnSphere (ConvexBody.singleton x) u = ⟪x, u.val⟫ := by
  simp [ConvexBody.innerSupportFun_eq_supportFun_toDual, ConvexBody.supportFun_singleton,
    InnerProductSpace.toDual_apply_apply, real_inner_comm]

@[simp]
theorem supportFunOnSphere_closedBall_zero_one :
    supportFunOnSphere (ConvexBody.closedBall (0 : E) 1 zero_le_one) = 1 := by
  ext u
  simp [ConvexBody.innerSupportFun_eq_supportFun_toDual, ConvexBody.supportFun_closedBall,
    mem_sphere_zero_iff_norm.mp u.property]

/-- Comparison on the unit sphere is equivalent to inclusion of convex bodies. -/
theorem supportFunOnSphere_le_iff {K L : ConvexBody E} :
    supportFunOnSphere K ≤ supportFunOnSphere L ↔ K ≤ L := by
  refine ⟨fun hle ↦ ConvexBody.le_iff_forall_supportFun_le.mpr fun φ ↦ ?_,
    fun hKL u ↦ ?_⟩
  · set v : E := (InnerProductSpace.toDual ℝ E).symm φ
    have hφ : φ = InnerProductSpace.toDual ℝ E v :=
      ((InnerProductSpace.toDual ℝ E).apply_symm_apply φ).symm
    rw [hφ, ← ConvexBody.innerSupportFun_eq_supportFun_toDual,
      ← ConvexBody.innerSupportFun_eq_supportFun_toDual]
    by_cases hv : v = 0
    · simp [hv, ConvexBody.innerSupportFun_eq_supportFun_toDual, ConvexBody.supportFun_zero_right]
    · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : Metric.sphere (0 : E) 1 := ⟨‖v‖⁻¹ • v, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          inv_mul_cancel₀ hpos.ne']⟩
      have hv_eq : v = ‖v‖ • u.val := by simp [u, smul_smul, mul_inv_cancel₀ hpos.ne']
      rw [hv_eq, ConvexBody.innerSupportFun_smul_of_nonneg K u.val hpos.le,
        ConvexBody.innerSupportFun_smul_of_nonneg L u.val hpos.le]
      exact mul_le_mul_of_nonneg_left (hle u) hpos.le
  · change supportFunOnSphere K u ≤ supportFunOnSphere L u
    simp only [supportFunOnSphere_apply, ConvexBody.innerSupportFun_eq_supportFun_toDual]
    exact ConvexBody.le_iff_forall_supportFun_le.mp hKL _

/-- Equality of support functions on the unit sphere is equivalent to equality of convex bodies. -/
theorem supportFunOnSphere_injective : Function.Injective (supportFunOnSphere (E := E)) :=
  fun _ _ h ↦ le_antisymm (supportFunOnSphere_le_iff.mp h.le) (supportFunOnSphere_le_iff.mp h.ge)

end SupportFunDiffDensity

/-- The real vector subspace of `C(Metric.sphere (0 : E) 1, ℝ)` consisting of differences
`supportFunOnSphere K - supportFunOnSphere L` of support functions of convex bodies. -/
noncomputable def supportFunDiffSubmodule (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    Submodule ℝ C(Metric.sphere (0 : E) 1, ℝ) where
  carrier := {f | ∃ K L : ConvexBody E, f = supportFunOnSphere K - supportFunOnSphere L}
  add_mem' := by
    rintro _ _ ⟨K₁, L₁, rfl⟩ ⟨K₂, L₂, rfl⟩
    exact ⟨K₁ + K₂, L₁ + L₂, by
      rw [supportFunOnSphere_add, supportFunOnSphere_add]; abel⟩
  zero_mem' := ⟨0, 0, by simp⟩
  smul_mem' := by
    rintro c _ ⟨K, L, rfl⟩
    rcases le_total 0 c with hc | hc
    · exact ⟨c • K, c • L, by
        rw [supportFunOnSphere_smul_of_nonneg hc, supportFunOnSphere_smul_of_nonneg hc, smul_sub]⟩
    · have hmc : 0 ≤ -c := neg_nonneg.mpr hc
      exact ⟨(-c) • L, (-c) • K, by
        rw [supportFunOnSphere_smul_of_nonneg hmc, supportFunOnSphere_smul_of_nonneg hmc,
          neg_smul, neg_smul, sub_neg_eq_add, ← sub_eq_neg_add, smul_sub]⟩

section SupportFunDiffSubmoduleProps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Definitional unfolding of `Convex.supportFunDiffSubmodule`. -/
theorem mem_supportFunDiffSubmodule_iff {f : C(Metric.sphere (0 : E) 1, ℝ)} :
    f ∈ supportFunDiffSubmodule E ↔
      ∃ K L : ConvexBody E, f = supportFunOnSphere K - supportFunOnSphere L := Iff.rfl

private lemma sup_mem_supportFunDiffSubmodule {f g : C(Metric.sphere (0 : E) 1, ℝ)}
    (hf : f ∈ supportFunDiffSubmodule E) (hg : g ∈ supportFunDiffSubmodule E) :
    f ⊔ g ∈ supportFunDiffSubmodule E := by
  rcases hf with ⟨K₁, L₁, rfl⟩; rcases hg with ⟨K₂, L₂, rfl⟩
  refine ⟨(K₁ + L₂).convexJoin (K₂ + L₁), L₁ + L₂, ?_⟩
  ext u
  simp only [ContinuousMap.sup_apply, sub_apply, supportFunOnSphere_convexJoin,
    supportFunOnSphere_add, add_apply]
  have h1 : (supportFunOnSphere K₁ u - supportFunOnSphere L₁ u) ⊔
        (supportFunOnSphere K₂ u - supportFunOnSphere L₂ u) +
        (supportFunOnSphere L₁ u + supportFunOnSphere L₂ u) =
      (supportFunOnSphere K₁ u + supportFunOnSphere L₂ u) ⊔
        (supportFunOnSphere K₂ u + supportFunOnSphere L₁ u) := by rw [sup_add]; congr 1 <;> ring
  linarith

private lemma inf_mem_supportFunDiffSubmodule {f g : C(Metric.sphere (0 : E) 1, ℝ)}
    (hf : f ∈ supportFunDiffSubmodule E) (hg : g ∈ supportFunDiffSubmodule E) :
    f ⊓ g ∈ supportFunDiffSubmodule E := by
  have hneg := sup_mem_supportFunDiffSubmodule ((supportFunDiffSubmodule E).neg_mem hf)
    ((supportFunDiffSubmodule E).neg_mem hg)
  have heq : f ⊓ g = -((-f) ⊔ (-g)) := by
    ext u; simp only [ContinuousMap.inf_apply, neg_apply, ContinuousMap.sup_apply]
    change min (f u) (g u) = -max (-f u) (-g u)
    rcases le_total (f u) (g u) with h | h
    · rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg]
    · rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg]
  rw [heq]; exact (supportFunDiffSubmodule E).neg_mem hneg

private lemma one_mem_supportFunDiffSubmodule :
    (1 : C(Metric.sphere (0 : E) 1, ℝ)) ∈ supportFunDiffSubmodule E :=
  ⟨ConvexBody.closedBall (0 : E) 1 zero_le_one, 0, by simp⟩

/-- **Density of differences of support functions**: on the unit sphere of any finite-dimensional
real inner product space `E`, the real vector space of differences of support functions of convex
bodies is uniformly dense in `C(Metric.sphere (0 : E) 1, ℝ)`. -/
theorem dense_supportFunDiffSubmodule :
    Dense (supportFunDiffSubmodule E : Set C(Metric.sphere (0 : E) 1, ℝ)) := by
  rw [dense_iff_closure_eq]
  change closure (supportFunDiffSubmodule E : Set C(Metric.sphere (0 : E) 1, ℝ)) = ⊤
  refine ContinuousMap.sublattice_closure_eq_top _ ⟨0, (supportFunDiffSubmodule E).zero_mem⟩
    (fun _ hf _ hg ↦ inf_mem_supportFunDiffSubmodule hf hg)
    (fun _ hf _ hg ↦ sup_mem_supportFunDiffSubmodule hf hg) fun v x y ↦ ?_
  by_cases hxy : x = y
  · subst hxy
    exact ⟨v x • 1, (supportFunDiffSubmodule E).smul_mem (v x) one_mem_supportFunDiffSubmodule,
      by simp, by simp⟩
  · have hne : ⟪x.val - y.val, x.val⟫ ≠ ⟪x.val - y.val, y.val⟫ := fun heq ↦ by
      have h0 : ⟪x.val - y.val, x.val - y.val⟫ = 0 := by rw [inner_sub_right, heq, sub_self]
      exact hxy (Subtype.ext (sub_eq_zero.mp (inner_self_eq_zero.mp h0)))
    let φ := supportFunOnSphere (ConvexBody.singleton (x.val - y.val))
    have hφ_mem : φ ∈ supportFunDiffSubmodule E :=
      ⟨ConvexBody.singleton (x.val - y.val), 0, by simp [φ]⟩
    have hφ_ne : φ x - φ y ≠ 0 := by
      dsimp only [φ]
      rw [supportFunOnSphere_singleton, supportFunOnSphere_singleton]
      exact sub_ne_zero.mpr hne
    let c : ℝ := (v x - v y) / (φ x - φ y)
    let d : ℝ := v y - c * φ y
    refine ⟨c • φ + d • 1, (supportFunDiffSubmodule E).add_mem
      ((supportFunDiffSubmodule E).smul_mem c hφ_mem)
      ((supportFunDiffSubmodule E).smul_mem d one_mem_supportFunDiffSubmodule), ?_, by simp [d]⟩
    simp only [c, d, add_apply, smul_apply,
      one_apply, smul_eq_mul, mul_one]
    have : (v x - v y) / (φ x - φ y) * (φ x - φ y) = v x - v y := div_mul_cancel₀ _ hφ_ne
    linarith

end SupportFunDiffSubmoduleProps

/-! ### 2. Construction of the mixed surface area measure -/

section MixedSurfaceAreaMeasureConstruction

private lemma finCons_eq_update_zero {n : ℕ}
    (A C : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
    Fin.cons (C : Set (EuclideanSpace ℝ (Fin (n + 1)))) (fun i ↦ (K i : Set _)) =
      Function.update (fun j ↦ ((Fin.cons A K : Fin (n + 1) → ConvexBody _) j : Set _))
        0 (C : Set _) :=
  funext fun j ↦ Fin.cases (by simp) (fun _ ↦ by simp) j

private lemma mixedVolume_cons_add_left {n : ℕ}
    (A B : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
    mixedVolume (Fin.cons ((A + B : ConvexBody _) : Set _) (fun i ↦ (K i : Set _))) =
      mixedVolume (Fin.cons (A : Set _) (fun i ↦ (K i : Set _))) +
        mixedVolume (Fin.cons (B : Set _) (fun i ↦ (K i : Set _))) := by
  rw [finCons_eq_update_zero A (A + B) K, finCons_eq_update_zero A A K,
    finCons_eq_update_zero A B K]
  exact mixedVolume_update_add (Fin.cons A K) 0 A B

private lemma mixedVolume_cons_smul_left {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (A : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
    mixedVolume (Fin.cons ((c • A : ConvexBody _) : Set _) (fun i ↦ (K i : Set _))) =
      c * mixedVolume (Fin.cons (A : Set _) (fun i ↦ (K i : Set _))) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let M : Fin (n + 1) → ConvexBody E := Fin.cons A K
  have hM : (fun j ↦ (M j : Set E)) = Fin.cons (A : Set E) (fun i ↦ (K i : Set E)) :=
    funext fun j ↦ Fin.cases (by simp [M]) (fun _ ↦ by simp [M]) j
  rw [finCons_eq_update_zero A (c • A) K, ← hM]; exact mixedVolume_update_smul M 0 hc

private lemma mixedVolume_cons_zero_left {n : ℕ}
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
    mixedVolume (Fin.cons ((0 : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) : Set _)
      (fun i ↦ (K i : Set _))) = 0 := by
  let Z : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))) := 0
  have hz : Z = (0 : ℝ) • Z := by ext x; simp [Z]
  change mixedVolume (Fin.cons (Z : Set _) (fun i ↦ (K i : Set _))) = 0
  rw [hz, mixedVolume_cons_smul_left le_rfl, zero_mul]

private lemma mixedVolume_cons_mono_left {n : ℕ}
    {A B : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))} (hAB : A ≤ B)
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
    mixedVolume (Fin.cons (A : Set _) (fun i ↦ (K i : Set _))) ≤
      mixedVolume (Fin.cons (B : Set _) (fun i ↦ (K i : Set _))) := by
  rw [finCons_eq_update_zero A A K, finCons_eq_update_zero A B K]
  exact mixedVolume_mono A B (Fin.cons A K) 0 hAB

private lemma mixedVolume_cons_sub_eq_of_supportFun_sub_eq {n : ℕ}
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    {A₁ B₁ A₂ B₂ : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))}
    (h : supportFunOnSphere A₁ - supportFunOnSphere B₁ =
      supportFunOnSphere A₂ - supportFunOnSphere B₂) :
    mixedVolume (Fin.cons (A₁ : Set _) (fun i ↦ (K i : Set _))) -
        mixedVolume (Fin.cons (B₁ : Set _) (fun i ↦ (K i : Set _))) =
      mixedVolume (Fin.cons (A₂ : Set _) (fun i ↦ (K i : Set _))) -
        mixedVolume (Fin.cons (B₂ : Set _) (fun i ↦ (K i : Set _))) := by
  have hbody : A₁ + B₂ = A₂ + B₁ := supportFunOnSphere_injective <| by
    rw [supportFunOnSphere_add, supportFunOnSphere_add]; ext u
    have hu := congrArg (fun f : C(_, ℝ) ↦ f u) h
    simp only [sub_apply] at hu; simp only [add_apply]; linarith
  have := congrArg (fun C : ConvexBody _ ↦
    mixedVolume (Fin.cons (C : Set _) (fun i ↦ (K i : Set _)))) hbody
  rw [mixedVolume_cons_add_left, mixedVolume_cons_add_left] at this; linarith

private noncomputable def mixedSurfaceAreaSubmoduleLinearMap {n : ℕ}
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
    supportFunDiffSubmodule (EuclideanSpace ℝ (Fin (n + 1))) →ₗ[ℝ] ℝ := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let toFun : supportFunDiffSubmodule E → ℝ := fun f ↦
    ((n + 1 : ℝ)) * (mixedVolume (Fin.cons (f.property.choose : Set E) (fun i ↦ (K i : Set E))) -
      mixedVolume (Fin.cons (f.property.choose_spec.choose : Set E) (fun i ↦ (K i : Set E))))
  have htoFun : ∀ (f : supportFunDiffSubmodule E) (A B : ConvexBody E),
      (f : C(Metric.sphere (0 : E) 1, ℝ)) = supportFunOnSphere A - supportFunOnSphere B →
      toFun f = ((n + 1 : ℝ)) * (mixedVolume (Fin.cons (A : Set E) (fun i ↦ (K i : Set E))) -
        mixedVolume (Fin.cons (B : Set E) (fun i ↦ (K i : Set E)))) := fun f A B h ↦
    congrArg (((n + 1 : ℝ)) * ·)
      (mixedVolume_cons_sub_eq_of_supportFun_sub_eq K
          (f.property.choose_spec.choose_spec.symm.trans h))
  exact
    { toFun := toFun
      map_add' := fun f g ↦ by
        rcases f.property with ⟨A₁, B₁, hf⟩; rcases g.property with ⟨A₂, B₂, hg⟩
        rw [htoFun _ (A₁ + A₂) (B₁ + B₂) (by
            change (f : C(Metric.sphere (0 : E) 1, ℝ)) + (g : C(Metric.sphere (0 : E) 1, ℝ)) = _
            rw [hf, hg, supportFunOnSphere_add, supportFunOnSphere_add]; abel),
          htoFun _ _ _ hf, htoFun _ _ _ hg,
          mixedVolume_cons_add_left, mixedVolume_cons_add_left]; ring
      map_smul' := fun c f ↦ by
        rcases f.property with ⟨A, B, hf⟩
        rw [RingHom.id_apply, smul_eq_mul, htoFun f A B hf]
        rcases le_total 0 c with hc | hc
        · rw [htoFun _ (c • A) (c • B) (by
              change c • (f : C(Metric.sphere (0 : E) 1, ℝ)) = _
              rw [hf, supportFunOnSphere_smul_of_nonneg hc, supportFunOnSphere_smul_of_nonneg hc,
                smul_sub]), mixedVolume_cons_smul_left hc, mixedVolume_cons_smul_left hc]; ring
        · have hmc : 0 ≤ -c := neg_nonneg.mpr hc
          rw [htoFun _ ((-c) • B) ((-c) • A) (by
              change c • (f : C(Metric.sphere (0 : E) 1, ℝ)) = _
              rw [hf, supportFunOnSphere_smul_of_nonneg hmc, supportFunOnSphere_smul_of_nonneg hmc]
              ext u; simp only [smul_apply, sub_apply, smul_eq_mul]
              ring), mixedVolume_cons_smul_left hmc, mixedVolume_cons_smul_left hmc]; ring }

private lemma mixedSurfaceAreaSubmoduleLinearMap_apply {n : ℕ}
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (f : supportFunDiffSubmodule (EuclideanSpace ℝ (Fin (n + 1))))
    (A B : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (hf : (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ)) =
      supportFunOnSphere A - supportFunOnSphere B) :
    mixedSurfaceAreaSubmoduleLinearMap K f =
      ((n + 1 : ℝ)) * (mixedVolume (Fin.cons (A : Set _) (fun i ↦ (K i : Set _))) -
        mixedVolume (Fin.cons (B : Set _) (fun i ↦ (K i : Set _)))) :=
  congrArg (((n + 1 : ℝ)) * ·)
    (mixedVolume_cons_sub_eq_of_supportFun_sub_eq K
        (f.property.choose_spec.choose_spec.symm.trans hf))

private lemma mixedSurfaceAreaSubmoduleLinearMap_nonneg {n : ℕ}
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (f : supportFunDiffSubmodule (EuclideanSpace ℝ (Fin (n + 1))))
    (hf : 0 ≤ (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ))) :
    0 ≤ mixedSurfaceAreaSubmoduleLinearMap K f := by
  rcases f.property with ⟨A, B, hAB⟩
  rw [mixedSurfaceAreaSubmoduleLinearMap_apply K f A B hAB]
  refine mul_nonneg (by positivity)
    (sub_nonneg.mpr (mixedVolume_cons_mono_left (supportFunOnSphere_le_iff.mp fun u ↦ ?_) K))
  have hu : (0 : ℝ) ≤ (f : C(_, ℝ)) u := hf u
  rw [hAB] at hu; simp only [sub_apply] at hu
  change supportFunOnSphere B u ≤ supportFunOnSphere A u; linarith

private lemma norm_mixedSurfaceAreaSubmoduleLinearMap_le {n : ℕ}
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (f : supportFunDiffSubmodule (EuclideanSpace ℝ (Fin (n + 1)))) :
    ‖mixedSurfaceAreaSubmoduleLinearMap K f‖ ≤
      (((n + 1 : ℝ)) * mixedVolume (Fin.cons
        ((ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin (n +
          1))) 1 zero_le_one : ConvexBody _) : Set _) (fun i ↦ (K i : Set _)))) *
        ‖(f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ))‖ := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let B₁ : ConvexBody E := ConvexBody.closedBall (0 : E) 1 zero_le_one
  let oneSub : supportFunDiffSubmodule E := ⟨1, one_mem_supportFunDiffSubmodule⟩
  have hone : mixedSurfaceAreaSubmoduleLinearMap K oneSub =
      ((n + 1 : ℝ)) * mixedVolume (Fin.cons (B₁ : Set E) (fun i ↦ (K i : Set E))) := by
    rw [mixedSurfaceAreaSubmoduleLinearMap_apply K oneSub B₁ 0 (by simp [oneSub, B₁]),
      mixedVolume_cons_zero_left, sub_zero]
  set r : ℝ := ‖(f : C(Metric.sphere (0 : E) 1, ℝ))‖
  have hbound : ∀ u, |(f : C(Metric.sphere (0 : E) 1, ℝ)) u| ≤ r := fun u ↦ by
    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (f : C(_, ℝ)) u
  have h1 := mixedSurfaceAreaSubmoduleLinearMap_nonneg K (r • oneSub - f) fun u ↦ by
    change (0 : ℝ) ≤ r * 1 - (f : C(_, ℝ)) u; linarith [(abs_le.mp (hbound u)).2]
  have h2 := mixedSurfaceAreaSubmoduleLinearMap_nonneg K (r • oneSub + f) fun u ↦ by
    change (0 : ℝ) ≤ r * 1 + (f : C(_, ℝ)) u; linarith [(abs_le.mp (hbound u)).1]
  rw [map_sub, map_smul, smul_eq_mul, hone] at h1
  rw [map_add, map_smul, smul_eq_mul, hone] at h2
  rw [Real.norm_eq_abs, abs_le]; constructor <;> nlinarith

private noncomputable def mixedSurfaceAreaCLM {n : ℕ}
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ) →L[ℝ] ℝ :=
  (mixedSurfaceAreaSubmoduleLinearMap K).extendOfNorm
    (supportFunDiffSubmodule (EuclideanSpace ℝ (Fin (n + 1)))).subtype

private lemma mixedSurfaceAreaCLM_eq_submodule {n : ℕ}
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (g : supportFunDiffSubmodule (EuclideanSpace ℝ (Fin (n + 1)))) :
    mixedSurfaceAreaCLM K (g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ)) =
      mixedSurfaceAreaSubmoduleLinearMap K g :=
  LinearMap.extendOfNorm_eq (by
    change Dense (Set.range (supportFunDiffSubmodule (EuclideanSpace ℝ (Fin (n + 1)))).subtype)
    simpa [Submodule.coe_subtype, Subtype.range_coe] using
      dense_supportFunDiffSubmodule (E := EuclideanSpace ℝ (Fin (n + 1))))
    ⟨_, norm_mixedSurfaceAreaSubmoduleLinearMap_le K⟩ g

private lemma mixedSurfaceAreaCLM_supportFunOnSphere {n : ℕ}
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (L : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
    mixedSurfaceAreaCLM K (supportFunOnSphere L) =
      ((n + 1 : ℝ)) * mixedVolume (Fin.cons (L : Set _) (fun i ↦ (K i : Set _))) := by
  let f : supportFunDiffSubmodule (EuclideanSpace ℝ (Fin (n + 1))) :=
    ⟨supportFunOnSphere L, ⟨L, 0, by simp⟩⟩
  rw [show supportFunOnSphere L = (f : C(_, ℝ)) from rfl, mixedSurfaceAreaCLM_eq_submodule K f,
    mixedSurfaceAreaSubmoduleLinearMap_apply K f L 0 (by simp [f]),
    mixedVolume_cons_zero_left, sub_zero]

private lemma mixedSurfaceAreaCLM_nonneg {n : ℕ}
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    {f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ)} (hf : 0 ≤ f) :
    0 ≤ mixedSurfaceAreaCLM K f := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let S := Metric.sphere (0 : E) 1
  have hpos_approx : ∀ ε > 0, ∃ g : supportFunDiffSubmodule E,
      0 ≤ (g : C(S, ℝ)) ∧ dist (g : C(S, ℝ)) f < ε := fun ε hε ↦ by
    obtain ⟨g₀, hg₀_mem, hg₀_dist⟩ :=
      Metric.mem_closure_iff.mp (dense_supportFunDiffSubmodule (E := E) f) ε hε
    refine ⟨⟨g₀ ⊔ 0, sup_mem_supportFunDiffSubmodule hg₀_mem
      (supportFunDiffSubmodule E).zero_mem⟩, le_sup_right, ?_⟩
    rw [dist_comm] at hg₀_dist; rw [ContinuousMap.dist_lt_iff hε] at hg₀_dist ⊢
    intro u; have hgu := hg₀_dist u; rw [Real.dist_eq] at hgu ⊢
    simp only [ContinuousMap.sup_apply, zero_apply]
    rcases le_total (g₀ u) 0 with h | h
    · have hfu : 0 ≤ f u := hf u
      rw [max_eq_right h, zero_sub, abs_neg, abs_of_nonneg hfu]; rw [abs_lt] at hgu; linarith
    · rwa [max_eq_left h]
  choose g hg_nonneg hg_dist using
    fun k : ℕ ↦ hpos_approx (((k : ℝ) + 1)⁻¹) (by positivity)
  exact ge_of_tendsto ((mixedSurfaceAreaCLM K).continuous.continuousAt.tendsto.comp
    (tendsto_of_dist_le_inv_nat (fun k ↦ (g k : C(S, ℝ))) f fun k ↦ (hg_dist k).le))
    (Eventually.of_forall fun k ↦ by
      dsimp only [Function.comp_apply]; rw [mixedSurfaceAreaCLM_eq_submodule]
      exact mixedSurfaceAreaSubmoduleLinearMap_nonneg K (g k) (hg_nonneg k))

private noncomputable def mixedSurfaceAreaPositiveLinearMap {n : ℕ}
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
    C_c(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ) →ₚ[ℝ] ℝ where
  toFun f := mixedSurfaceAreaCLM K f.toContinuousMap
  map_add' f g := (mixedSurfaceAreaCLM K).map_add f.toContinuousMap g.toContinuousMap
  map_smul' c f := (mixedSurfaceAreaCLM K).map_smul c f.toContinuousMap
  monotone' f g hfg := by
    have h0 := mixedSurfaceAreaCLM_nonneg K (f := g.toContinuousMap - f.toContinuousMap)
      fun u ↦ sub_nonneg.mpr (hfg u)
    rw [map_sub] at h0; linarith

/-- The **mixed surface area measure** $S(K_0, \dots, K_{n-1}; \cdot)$ of an $n$-tuple of convex
bodies in `EuclideanSpace ℝ (Fin (n + 1))`, as a finite regular Borel measure on the unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1`. -/
noncomputable def mixedSurfaceAreaMeasure {n : ℕ}
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  RealRMK.rieszMeasure (mixedSurfaceAreaPositiveLinearMap K)

/-- `Convex.mixedSurfaceAreaMeasure` is a finite Borel measure on the unit sphere. -/
instance isFiniteMeasure_mixedSurfaceAreaMeasure {n : ℕ}
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
    IsFiniteMeasure (mixedSurfaceAreaMeasure K) :=
  inferInstanceAs (IsFiniteMeasure (RealRMK.rieszMeasure (mixedSurfaceAreaPositiveLinearMap K)))

/-- `Convex.mixedSurfaceAreaMeasure` is a regular Borel measure on the unit sphere. -/
instance regular_mixedSurfaceAreaMeasure {n : ℕ}
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
    (mixedSurfaceAreaMeasure K).Regular :=
  inferInstanceAs ((RealRMK.rieszMeasure (mixedSurfaceAreaPositiveLinearMap K)).Regular)

/-- **Integral representation of mixed volumes**: for any convex body `L` and any $n$-tuple
`K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))`,
$$V(L, K_0, \dots, K_{n-1}) = \frac{1}{n + 1} \int_{S^n} h_L(u)\, dS(K_0, \dots, K_{n-1}; u).$$ -/
theorem mixedVolume_eq_inv_mul_integral_mixedSurfaceAreaMeasure {n : ℕ}
    (L : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
    mixedVolume (Fin.cons (L : Set _) (fun i ↦ (K i : Set _))) =
      ((n + 1 : ℝ))⁻¹ *
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          L.innerSupportFun u.val ∂mixedSurfaceAreaMeasure K := by
  have hint : ∫ u, supportFunOnSphere L u ∂mixedSurfaceAreaMeasure K =
      mixedSurfaceAreaCLM K (supportFunOnSphere L) :=
    RealRMK.integral_rieszMeasure (mixedSurfaceAreaPositiveLinearMap K)
      ⟨supportFunOnSphere L, HasCompactSupport.of_compactSpace _⟩
  rw [mixedSurfaceAreaCLM_supportFunOnSphere] at hint
  rw [show (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      L.innerSupportFun u.val ∂mixedSurfaceAreaMeasure K) =
      ∫ u, supportFunOnSphere L u ∂mixedSurfaceAreaMeasure K from rfl,
    hint, inv_mul_cancel_left₀ (by positivity : (n + 1 : ℝ) ≠ 0)]

/-- Set-level `Convex.supportFun` form of the mixed-volume integral representation. -/
theorem mixedVolume_eq_inv_mul_integral_mixedSurfaceAreaMeasure_supportFun {n : ℕ}
    (L : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
    mixedVolume (Fin.cons (L : Set _) (fun i ↦ (K i : Set _))) =
      ((n + 1 : ℝ))⁻¹ *
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          supportFun (L : Set _) u.val ∂mixedSurfaceAreaMeasure K := by
  simp_rw [supportFun_eq_innerSupportFun]
  exact mixedVolume_eq_inv_mul_integral_mixedSurfaceAreaMeasure L K

/-- The integral of a support function against `mixedSurfaceAreaMeasure K` equals
`(n + 1) * V(L, K_0, ..., K_{n-1})`. -/
theorem integral_innerSupportFun_mixedSurfaceAreaMeasure {n : ℕ}
    (L : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        L.innerSupportFun u.val ∂mixedSurfaceAreaMeasure K =
      ((n + 1 : ℝ)) * mixedVolume (Fin.cons (L : Set _) (fun i ↦ (K i : Set _))) := by
  rw [mixedVolume_eq_inv_mul_integral_mixedSurfaceAreaMeasure L K,
    mul_inv_cancel_left₀ (by positivity : (n + 1 : ℝ) ≠ 0)]

/-- **Extensionality of finite Borel measures on the sphere via support functions**: two finite
Borel measures on `Metric.sphere (0 : E) 1` that have the same integral against `L.innerSupportFun`
for every convex body `L : ConvexBody E` are equal. -/
theorem measure_eq_of_integral_innerSupportFun_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure (Metric.sphere (0 : E) 1)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ L : ConvexBody E,
      ∫ u : Metric.sphere (0 : E) 1, L.innerSupportFun u.val ∂μ =
        ∫ u : Metric.sphere (0 : E) 1, L.innerSupportFun u.val ∂ν) :
    μ = ν := by
  let S := Metric.sphere (0 : E) 1
  have _ : μ.Regular := inferInstance; have _ : ν.Regular := inferInstance
  refine Measure.ext_of_integral_eq_on_compactlySupported fun fc ↦ ?_
  let f : C(S, ℝ) := fc.toContinuousMap
  change ∫ u, f u ∂μ = ∫ u, f u ∂ν
  have hcont_int : ∀ (ρ : Measure S) [IsFiniteMeasure ρ],
      Continuous (fun g : C(S, ℝ) ↦ ∫ u, g u ∂ρ) := fun ρ _ ↦ by
    rw [Metric.continuous_iff]; intro g ε hε
    let M : ℝ := ρ.real Set.univ + 1
    have hM_pos : 0 < M := by positivity
    refine ⟨ε / M, div_pos hε hM_pos, fun g' hg' ↦ ?_⟩
    rw [Real.dist_eq, ← Real.norm_eq_abs, ← integral_sub
      (g'.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    calc ‖∫ u, (g' u - g u) ∂ρ‖ ≤ dist g' g * ρ.real Set.univ :=
          (norm_integral_le_of_norm_le_const (C := dist g' g) (Eventually.of_forall fun u ↦ by
            rw [Real.norm_eq_abs, ← Real.dist_eq]
            exact ContinuousMap.dist_apply_le_dist u)).trans (by rw [mul_comm])
      _ ≤ dist g' g * M := mul_le_mul_of_nonneg_left
          (by linarith [measureReal_nonneg (μ := ρ) (s := Set.univ)]) dist_nonneg
      _ < (ε / M) * M := mul_lt_mul_of_pos_right hg' hM_pos
      _ = ε := div_mul_cancel₀ ε hM_pos.ne'
  exact Dense.induction (dense_supportFunDiffSubmodule (E := E)) (fun g hg ↦ by
    rcases hg with ⟨A, B, rfl⟩
    have hInt : ∀ (C : ConvexBody E) (ρ : Measure S) [IsFiniteMeasure ρ],
        Integrable (fun u : S ↦ C.innerSupportFun u.val) ρ := fun C ρ _ ↦
      (supportFunOnSphere C).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    change ∫ u, (A.innerSupportFun u.val - B.innerSupportFun u.val) ∂μ =
      ∫ u, (A.innerSupportFun u.val - B.innerSupportFun u.val) ∂ν
    rw [integral_sub (hInt A μ) (hInt B μ), integral_sub (hInt A ν) (hInt B ν), h A, h B])
    (isClosed_eq (hcont_int μ) (hcont_int ν)) f

/-- **Uniqueness of the mixed surface area measure**: any finite Borel measure `μ` on the unit
sphere satisfying the mixed-volume integral identity for every convex body `L` equals
`Convex.mixedSurfaceAreaMeasure K`. -/
theorem mixedSurfaceAreaMeasure_unique {n : ℕ}
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
    [IsFiniteMeasure μ]
    (hμ : ∀ L : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))),
      mixedVolume (Fin.cons (L : Set _) (fun i ↦ (K i : Set _))) =
        ((n + 1 : ℝ))⁻¹ *
          ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
            L.innerSupportFun u.val ∂μ) :
    μ = mixedSurfaceAreaMeasure K :=
  measure_eq_of_integral_innerSupportFun_eq fun L ↦
    mul_left_cancel₀ (inv_ne_zero (by positivity : (n + 1 : ℝ) ≠ 0))
      ((hμ L).symm.trans (mixedVolume_eq_inv_mul_integral_mixedSurfaceAreaMeasure L K))

/-! ### 3. Symmetry, translation invariance, orthogonal equivariance, and multilinearity -/

/-- `Convex.mixedSurfaceAreaMeasure` is symmetric under permuting its `n` body arguments. -/
theorem mixedSurfaceAreaMeasure_comp_equiv {n : ℕ}
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (e : Equiv.Perm (Fin n)) :
    mixedSurfaceAreaMeasure (K ∘ e) = mixedSurfaceAreaMeasure K := by
  refine mixedSurfaceAreaMeasure_unique K (mixedSurfaceAreaMeasure (K ∘ e)) fun L ↦ ?_
  rw [← mixedVolume_eq_inv_mul_integral_mixedSurfaceAreaMeasure L (K ∘ e)]
  let σ : Equiv.Perm (Fin (n + 1)) :=
    { toFun := Fin.cases 0 fun i ↦ (e i).succ, invFun := Fin.cases 0 fun i ↦ (e.symm i).succ
      left_inv := fun j ↦ Fin.cases (by simp) (fun _ ↦ by simp) j
      right_inv := fun j ↦ Fin.cases (by simp) (fun _ ↦ by simp) j }
  rw [← mixedVolume_comp_equiv (Fin.cons (L : Set _) (fun i ↦ (K i : Set _))) σ]
  congr 1; exact funext fun j ↦ Fin.cases (by simp [σ]) (fun _ ↦ by simp [σ]) j

/-- `Convex.mixedSurfaceAreaMeasure` is invariant under translating each body independently. -/
theorem mixedSurfaceAreaMeasure_vadd {n : ℕ}
    (v : Fin n → EuclideanSpace ℝ (Fin (n + 1)))
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
    mixedSurfaceAreaMeasure (fun i ↦ ConvexBody.singleton (v i) + K i) =
      mixedSurfaceAreaMeasure K := by
  refine mixedSurfaceAreaMeasure_unique K _ fun L ↦ ?_
  rw [← mixedVolume_eq_inv_mul_integral_mixedSurfaceAreaMeasure L,
    ← mixedVolume_vadd (Fin.cons 0 v)]
  congr 1; exact funext fun j ↦
    Fin.cases (by simp) (fun _ ↦ by simp only [Fin.cons_succ, coe_singleton_add_convexBody]) j

/-- Orthogonal equivariance: pushing `mixedSurfaceAreaMeasure K` forward by a linear isometry
equivalence `U` on the unit sphere equals `mixedSurfaceAreaMeasure` of the rotated bodies. -/
theorem mixedSurfaceAreaMeasure_map_linearIsometryEquiv {n : ℕ}
    (U : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
    Measure.map
        (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
          (⟨U u.val, by
            rw [mem_sphere_zero_iff_norm, U.norm_map, mem_sphere_zero_iff_norm.mp u.property]⟩ :
            Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
        (mixedSurfaceAreaMeasure K) =
      mixedSurfaceAreaMeasure
        (fun i ↦ (K i).map U.toContinuousLinearEquiv.toContinuousLinearMap) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let S := Metric.sphere (0 : E) 1
  let fU : S → S := fun u ↦ ⟨U u.val, by
    rw [mem_sphere_zero_iff_norm, U.norm_map, mem_sphere_zero_iff_norm.mp u.property]⟩
  have hfU_cont : Continuous fU :=
    Continuous.subtype_mk (U.continuous.comp continuous_subtypeVal) _
  have : IsFiniteMeasure (Measure.map fU (mixedSurfaceAreaMeasure K)) :=
    Measure.isFiniteMeasure_map (mixedSurfaceAreaMeasure K) fU
  refine mixedSurfaceAreaMeasure_unique _ (Measure.map fU (mixedSurfaceAreaMeasure K)) fun L ↦ ?_
  have hint_map : ∫ u : S, L.innerSupportFun u.val ∂(Measure.map fU (mixedSurfaceAreaMeasure K)) =
      ∫ u : S, (L.map U.symm.toContinuousLinearEquiv.toContinuousLinearMap).innerSupportFun u.val
        ∂mixedSurfaceAreaMeasure K := by
    change ∫ u : S, (supportFunOnSphere L) u ∂(Measure.map fU (mixedSurfaceAreaMeasure K)) = _
    rw [integral_map hfU_cont.aemeasurable (supportFunOnSphere L).continuous.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    change L.innerSupportFun (U u.val) =
      (L.map U.symm.toContinuousLinearEquiv.toContinuousLinearMap).innerSupportFun u.val
    rw [ConvexBody.innerSupportFun_def, ConvexBody.innerSupportFun_def, ConvexBody.coe_map]
    congr 1; ext r; simp only [Set.mem_image]
    exact ⟨fun ⟨x, hx, hr⟩ ↦ ⟨U.symm x, ⟨x, hx, rfl⟩, by
        simpa [LinearIsometryEquiv.apply_symm_apply, ← hr] using
          (U.inner_map_map (U.symm x) u.val).symm⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, hr⟩ ↦ ⟨x, hx, by
        simpa [LinearIsometryEquiv.apply_symm_apply, ← hr] using
          U.inner_map_map (U.symm x) u.val⟩⟩
  rw [hint_map, ← mixedVolume_eq_inv_mul_integral_mixedSurfaceAreaMeasure _ K,
    ← mixedVolume_image_linearIsometryEquiv U.symm]
  congr 1; exact funext fun j ↦ Fin.cases (by simp [ConvexBody.coe_map])
    (fun i ↦ by simp only [Fin.cons_succ, ConvexBody.coe_map]; ext x; simp [Set.mem_image]) j

private lemma finCons_update_succ {n : ℕ}
    (L : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (i : Fin n) (C : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
    Fin.cons (L : Set (EuclideanSpace ℝ (Fin (n + 1))))
        (fun j ↦ (Function.update K i C j : Set (EuclideanSpace ℝ (Fin (n + 1))))) =
      Function.update (fun j ↦ ((Fin.cons L K : Fin (n + 1) → ConvexBody _) j : Set _))
        i.succ (C : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  funext j; refine Fin.cases (by simp [(Fin.succ_ne_zero i).symm]) (fun a ↦ ?_) j
  by_cases ha : a = i
  · subst ha; simp
  · simp [ha, (Fin.succ_injective _).ne ha]

/-- Positive homogeneity of `Convex.mixedSurfaceAreaMeasure` in a single slot. -/
theorem mixedSurfaceAreaMeasure_update_smul {n : ℕ}
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) (i : Fin n)
    {c : ℝ} (hc : 0 ≤ c) :
    mixedSurfaceAreaMeasure (Function.update K i (c • K i)) =
      ENNReal.ofReal c • mixedSurfaceAreaMeasure K := by
  have : IsFiniteMeasure (ENNReal.ofReal c • mixedSurfaceAreaMeasure K) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  refine (mixedSurfaceAreaMeasure_unique (Function.update K i (c • K i))
    (ENNReal.ofReal c • mixedSurfaceAreaMeasure K) fun L ↦ ?_).symm
  rw [integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul, ← mul_assoc,
    mul_comm (((n + 1 : ℝ))⁻¹) c, mul_assoc,
    ← mixedVolume_eq_inv_mul_integral_mixedSurfaceAreaMeasure L K,
    finCons_update_succ L K i (c • K i),
    show Fin.cons (L : Set (EuclideanSpace ℝ (Fin (n + 1))))
        (fun j ↦ (K j : Set (EuclideanSpace ℝ (Fin (n + 1))))) =
      fun j ↦ ((Fin.cons L K : Fin (n + 1) → ConvexBody _) j : Set _) from
        funext fun j ↦ Fin.cases (by simp) (fun _ ↦ by simp) j]
  exact mixedVolume_update_smul (Fin.cons L K) i.succ hc

/-- Additivity of `Convex.mixedSurfaceAreaMeasure` in a single slot. -/
theorem mixedSurfaceAreaMeasure_update_add {n : ℕ}
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) (i : Fin n)
    (A B : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
    mixedSurfaceAreaMeasure (Function.update K i (A + B)) =
      mixedSurfaceAreaMeasure (Function.update K i A) +
        mixedSurfaceAreaMeasure (Function.update K i B) := by
  refine (mixedSurfaceAreaMeasure_unique (Function.update K i (A + B))
    (mixedSurfaceAreaMeasure (Function.update K i A) +
      mixedSurfaceAreaMeasure (Function.update K i B)) fun L ↦ ?_).symm
  have hInt : ∀ C : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))),
      Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
        L.innerSupportFun u.val) (mixedSurfaceAreaMeasure (Function.update K i C)) := fun _ ↦
    (supportFunOnSphere L).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_add_measure (hInt A) (hInt B), mul_add,
    ← mixedVolume_eq_inv_mul_integral_mixedSurfaceAreaMeasure L (Function.update K i A),
    ← mixedVolume_eq_inv_mul_integral_mixedSurfaceAreaMeasure L (Function.update K i B),
    finCons_update_succ L K i (A + B), finCons_update_succ L K i A, finCons_update_succ L K i B]
  exact mixedVolume_update_add (Fin.cons L K) i.succ A B

/-- Total mass of `Convex.mixedSurfaceAreaMeasure K` equals
`(n + 1) * V(B_1, K_0, ..., K_{n-1})`. -/
theorem mixedSurfaceAreaMeasure_univ {n : ℕ}
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
    (mixedSurfaceAreaMeasure K).real Set.univ =
      ((n + 1 : ℝ)) * mixedVolume (Fin.cons
        ((ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin (n +
          1))) 1 zero_le_one : ConvexBody _) : Set _) (fun i ↦ (K i : Set _))) := by
  let B₁ : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))) :=
    ConvexBody.closedBall 0 1 zero_le_one
  have h1 : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      B₁.innerSupportFun u.val = 1 := fun u ↦ by
    rw [← supportFunOnSphere_apply, supportFunOnSphere_closedBall_zero_one]; rfl
  simpa only [h1, integral_const, smul_eq_mul, mul_one] using
    integral_innerSupportFun_mixedSurfaceAreaMeasure B₁ K

/-! ### 4. Atomic Dirac representation and support for polytopes -/

/-- The supporting face `Convex.supportFaceSet (K : Set E) u` of a convex body `K` in unit
direction `u` is the translate by `K.innerSupportFun u • u` of `Convex.facetShadow u K`. -/
theorem supportFaceSet_eq_vadd_facetShadow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (K : ConvexBody E) {u : E} (hu : ‖u‖ = 1) :
    supportFaceSet (K : Set E) u =
      (K.innerSupportFun u • u) +ᵥ
        ((fun y : (ℝ ∙ u)ᗮ ↦ (y : E)) '' facetShadow u (K : Set E)) := by
  ext x; rw [mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun]
  simp only [Set.mem_vadd_set, Set.mem_image, vadd_eq_add]
  refine ⟨fun ⟨hxK, hxu⟩ ↦ ?_, fun ⟨_, ⟨y, hy, rfl⟩, hx⟩ ↦ ?_⟩
  · have hdecomp : (((TauCeti.orthogonalLineEquiv u hu).symm x).1 : E) + ⟪x, u⟫ • u = x := by
      rw [TauCeti.orthogonalLineEquiv_symm_fst, real_inner_comm, sub_add_cancel]
    exact ⟨_, ⟨((TauCeti.orthogonalLineEquiv u hu).symm x).1,
      (mem_facetShadow_convexBody_iff hu).mpr (by rw [← hxu, hdecomp]; exact hxK), rfl⟩,
      by rw [add_comm, ← hxu, hdecomp]⟩
  · rw [← hx]
    refine ⟨by rw [add_comm]; exact (mem_facetShadow_convexBody_iff hu).mp hy, ?_⟩
    rw [add_comm, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow,
      mul_one, show ⟪(y : E), u⟫ = 0 from by
        rw [real_inner_comm]; exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp
            y.property,
      zero_add]

private lemma facetBody_weight_eq_mixedVolume_of_equiv {n : ℕ}
    {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : ‖u‖ = 1)
    (e : (ℝ ∙ u)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
    mixedVolume (fun i : Fin n ↦ e '' facetShadow u (K i : Set _)) =
      mixedVolume (fun i : Fin n ↦ ((facetBody hu (K i) : ConvexBody _) : Set _)) := by
  rw [← mixedVolume_image_linearIsometryEquiv (e.symm.trans (orthogonalHyperplaneEquiv hu))]
  congr 1; funext i; ext y; rw [coe_facetBody]
  simp only [Set.mem_image, LinearIsometryEquiv.trans_apply]
  exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hy⟩ ↦ ⟨z, hz, by simpa using hy⟩,
    fun ⟨z, hz, hy⟩ ↦ ⟨e z, ⟨z, hz, rfl⟩, by simpa using hy⟩⟩

private lemma mixedVolume_facetBody_vadd {n : ℕ} {u : EuclideanSpace ℝ (Fin (n + 1))}
    (hu : ‖u‖ = 1) (v : Fin n → EuclideanSpace ℝ (Fin (n + 1)))
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
    mixedVolume (fun i : Fin n ↦
        ((facetBody hu (ConvexBody.singleton (v i) + K i) :
          ConvexBody (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))) =
      mixedVolume (fun i : Fin n ↦
        ((facetBody hu (K i) : ConvexBody (EuclideanSpace ℝ (Fin n))) :
          Set (EuclideanSpace ℝ (Fin n)))) := by
  simp_rw [facetBody_add, facetBody_singleton, coe_singleton_add_convexBody]
  exact mixedVolume_vadd _ _

private lemma integral_finset_sum_smul_dirac {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (U : Finset X) (w : X → ℝ)
    (hw : ∀ u ∈ U, 0 ≤ w u) (f : X → ℝ) :
    ∫ x, f x ∂(∑ u ∈ U, ENNReal.ofReal (w u) • Measure.dirac u) =
      ∑ u ∈ U, w u * f u := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hInt_s : Integrable f (∑ u ∈ s, ENNReal.ofReal (w u) • Measure.dirac u) := by
      clear ih ha hw
      induction s using Finset.induction_on with
      | empty => simp
      | insert b t hb iht =>
        rw [Finset.sum_insert hb]
        exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure iht
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top) hInt_s,
      ih (fun u hu ↦ hw u (Finset.mem_insert_of_mem hu)), integral_smul_measure,
      ENNReal.toReal_ofReal (hw a (Finset.mem_insert_self a s)), smul_eq_mul, integral_dirac]

private lemma isFiniteMeasure_finset_sum_smul_dirac {X : Type*} [MeasurableSpace X]
    (U : Finset X) (w : X → ℝ) :
    IsFiniteMeasure (∑ u ∈ U, ENNReal.ofReal (w u) • Measure.dirac u) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; infer_instance
  | insert a s ha _ =>
    rw [Finset.sum_insert ha]
    have : IsFiniteMeasure (ENNReal.ofReal (w a) • Measure.dirac a) :=
      Measure.smul_finite _ ENNReal.ofReal_ne_top
    infer_instance

private lemma measure_finset_sum_apply {X : Type*} [MeasurableSpace X]
    (U : Finset X) (μ : X → Measure X) (s : Set X) :
    (∑ u ∈ U, μ u) s = ∑ u ∈ U, μ u s := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih]

private lemma finset_sum_smul_dirac_apply_singleton {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [DecidableEq X] (U : Finset X) (w : X → ℝ≥0∞) (x : X) :
    (∑ u ∈ U, w u • Measure.dirac u) ({x} : Set X) = if x ∈ U then w x else 0 := by
  rw [measure_finset_sum_apply]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton x), Set.indicator_singleton, Pi.one_apply]
  by_cases hx : x ∈ U
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h,
      Finset.sum_eq_single x (fun b _ hbx ↦ by simp [hbx.symm]) (fun h ↦ absurd hx h)]; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx]
    exact Finset.sum_eq_zero fun b hb ↦ by simp [show x ≠ b from fun h ↦ hx (h ▸ hb)]

private lemma support_finset_sum_smul_dirac {X : Type*} [TopologicalSpace X] [T1Space X]
    [MeasurableSpace X] [BorelSpace X] (U : Finset X) (w : X → ℝ≥0∞) :
    (∑ u ∈ U, w u • Measure.dirac u).support = {x : X | x ∈ U ∧ 0 < w x} := by
  classical
  ext x; simp only [Measure.mem_support_iff_forall, Set.mem_ofPred_eq]
  refine ⟨fun hx ↦ ?_, fun ⟨hxU, hwx⟩ V hV ↦ ?_⟩
  · by_contra hnot
    let V : Set X := ((U.filter fun u ↦ u ≠ x : Finset X) : Set X)ᶜ
    have hV_open : IsOpen V := (Finset.finite_toSet _).isClosed.isOpen_compl
    refine (hx V (hV_open.mem_nhds (by simp [V]))).ne' ?_
    rw [measure_finset_sum_apply]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hV_open.measurableSet]
    by_cases hux : u = x
    · subst hux; simp [le_antisymm (not_lt.mp fun hlt ↦ hnot ⟨hu, hlt⟩) zero_le]
    · simp [Set.indicator_of_notMem (by simp [V, hu, hux] : u ∉ V)]
  · refine lt_of_lt_of_le (b := (w x • Measure.dirac x) V) ?_
      (by rw [measure_finset_sum_apply]
          exact Finset.single_le_sum (f := fun u ↦ (w u • Measure.dirac u) V)
            (fun _ _ ↦ zero_le) hxU)
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (mem_of_mem_nhds hV), mul_one]; exact hwx

private lemma multilinear_expand_add {ι α M : Type*} [DecidableEq ι] [Add α] [AddCommMonoid M]
    (Φ : (ι → α) → M) (B : α)
    (hadd : ∀ (N : ι → α) (i : ι) (A₁ A₂ : α),
      Φ (Function.update N i (A₁ + A₂)) =
        Φ (Function.update N i A₁) + Φ (Function.update N i A₂))
    (s : Finset ι) (N : ι → α) :
    Φ (fun a ↦ if a ∈ s then N a + B else N a) =
      ∑ J ∈ s.powerset, Φ (fun a ↦ if a ∈ J then B else N a) := by
  induction s using Finset.induction_on generalizing N with
  | empty => simp
  | insert i t hit ih =>
    let N' : ι → α := fun a ↦ if a ∈ t then N a + B else N a
    have hdisj : Disjoint t.powerset (t.powerset.image (insert i)) := by
      rw [Finset.disjoint_left]; intro J hJ1 hJ2; obtain ⟨K, _, rfl⟩ := Finset.mem_image.mp hJ2
      exact hit (Finset.mem_powerset.mp hJ1 (Finset.mem_insert_self i K))
    have hinj : Set.InjOn (insert i) (t.powerset : Set (Finset ι)) := by
      intro J₁ hJ₁ J₂ hJ₂ h; ext a; by_cases ha : a = i
      · subst ha
        exact iff_of_false (fun hm ↦ hit (Finset.mem_powerset.mp hJ₁ hm))
          (fun hm ↦ hit (Finset.mem_powerset.mp hJ₂ hm))
      · simpa [ha] using congrArg (fun K : Finset _ ↦ a ∈ K) h
    rw [show (fun a ↦ if a ∈ insert i t then N a + B else N a) =
          Function.update N' i (N i + B) from
        funext fun a ↦ by by_cases ha : a = i <;> simp [N', ha],
      hadd N' i (N i) B,
      show Function.update N' i (N i) = N' from
        funext fun a ↦ by by_cases ha : a = i <;> simp [N', ha, hit],
      show Function.update N' i B =
          fun a ↦ if a ∈ t then (Function.update N i B a) + B else Function.update N i B a from
        funext fun a ↦ by by_cases ha : a = i <;> simp [N', ha, hit],
      ih N, ih (Function.update N i B),
      Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj]
    congr 1; refine Finset.sum_congr rfl fun J hJ ↦ congrArg Φ (funext fun a ↦ ?_)
    by_cases ha : a = i
    · subst ha; simp [show a ∉ J from fun hm ↦ hit (Finset.mem_powerset.mp hJ hm)]
    · simp [ha]

/-- **Polytope Dirac representation for a full-dimensional sum**: if `M` is an `n`-tuple of convex
polytopes whose Minkowski sum has nonempty interior and halfspace representation with outward unit
normals `U`, then `Convex.mixedSurfaceAreaMeasure M` is the weighted sum of Dirac measures over `U`
with weights given by the `n`-dimensional mixed volumes of the supporting facet bodies. -/
theorem mixedSurfaceAreaMeasure_polytope_eq_sum_dirac {n : ℕ}
    (M : Fin n → ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (hM : ∀ a, IsPolytope (M a : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hIntM : (interior ((∑ a : Fin n, M a : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
      Set (EuclideanSpace ℝ (Fin (n + 1))))).Nonempty)
    (U : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
    (hU_rep : ((∑ a : Fin n, M a : ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))) :
      Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      {x | ∀ u ∈ U, ⟪x, u.val⟫ ≤ (∑ a : Fin n, M a).innerSupportFun u.val}) :
    mixedSurfaceAreaMeasure M =
      ∑ u ∈ U, ENNReal.ofReal
        (mixedVolume (fun a : Fin n ↦
          ((facetBody (mem_sphere_zero_iff_norm.mp u.property) (M a) : ConvexBody _) : Set _))) •
        Measure.dirac u := by
  classical
  cases n with
  | zero =>
    obtain ⟨p, hp⟩ := hIntM
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
    let v : EuclideanSpace ℝ (Fin 1) := p + (r / 2) • EuclideanSpace.single 0 1
    have hv_ball : v ∈ Metric.ball p r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
        (half_pos hr).le, (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0, mul_one]
      linarith
    have hp0 : p = 0 := Set.mem_singleton_iff.mp (by simpa using interior_subset hp)
    have hv0 : v = 0 := Set.mem_singleton_iff.mp (by simpa using hball hv_ball)
    linarith [show r / 2 = 0 by simpa [v, hp0] using congrFun (congrArg WithLp.ofLp hv0) 0]
  | succ n' =>
    let E := EuclideanSpace ℝ (Fin (n' + 2))
    let S := Metric.sphere (0 : E) 1
    obtain ⟨p, hp⟩ := hIntM
    let v : Fin (n' + 1) → E := fun a ↦ if a = 0 then -p else 0
    let M' : Fin (n' + 1) → ConvexBody E := fun a ↦ ConvexBody.singleton (v a) + M a
    have hsum_M' : (∑ a : Fin (n' + 1), M' a : ConvexBody E) =
        ConvexBody.singleton (-p) + ∑ a : Fin (n' + 1), M a := by
      rw [ConvexBody.eq_iff_supportFun_eq]; ext φ
      simp only [supportFun_finset_sum_convexBody, ConvexBody.supportFun_add,
        ConvexBody.supportFun_singleton, M', Finset.sum_add_distrib]
      rw [Finset.sum_eq_single (0 : Fin (n' + 1)) (fun b _ hb ↦ by simp [v, hb])
        (fun h ↦ absurd (Finset.mem_univ 0) h)]; simp [v]
    have h0M' : (0 : E) ∈ interior ((∑ a : Fin (n' + 1), M' a : ConvexBody E) : Set E) := by
      rw [hsum_M']
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
      exact mem_interior.mpr ⟨Metric.ball 0 r, fun x hx ↦ by
        rw [coe_singleton_add_convexBody, Set.mem_vadd_set]
        exact ⟨x + p, hball (by simpa [Metric.mem_ball, dist_eq_norm] using hx),
          by change -p + (x + p) = x; abel⟩, Metric.isOpen_ball, Metric.mem_ball_self hr⟩
    have hM'_poly : ∀ a, IsPolytope (M' a : Set E) := fun a ↦ by
      rw [ConvexBody.coe_add, ConvexBody.coe_singleton]; exact (isPolytope_singleton _).add (hM a)
    let U₀ : Finset E := U.image Subtype.val
    have hU₀_unit : ∀ u ∈ U₀, ‖u‖ = 1 := fun u hu ↦ by
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hu; exact mem_sphere_zero_iff_norm.mp s.property
    have hU₀_rep : ((∑ a : Fin (n' + 1), M' a : ConvexBody E) : Set E) =
        {x | ∀ u ∈ U₀, ⟪x, u⟫ ≤ (∑ a : Fin (n' + 1), M' a).innerSupportFun u} := by
      rw [hsum_M']; ext x
      simp only [coe_singleton_add_convexBody, Set.mem_vadd_set, vadd_eq_add,
        innerSupportFun_singleton_add_convexBody, mem_ofPred_eq]
      refine ⟨fun ⟨y, hy, hx⟩ u hu ↦ ?_, fun hx ↦
        ⟨x + p, (Set.ext_iff.mp hU_rep (x + p)).mpr fun s hsU ↦ ?_, by abel⟩⟩
      · obtain ⟨s, hsU, rfl⟩ := Finset.mem_image.mp hu
        rw [← hx, inner_add_left]; linarith [(Set.ext_iff.mp hU_rep y).mp hy s hsU]
      · have hxs := hx s.val (Finset.mem_image_of_mem Subtype.val hsU)
        rw [inner_neg_left] at hxs; rw [inner_add_left]; linarith
    let w : S → ℝ := fun u ↦ mixedVolume (fun a : Fin (n' + 1) ↦
      ((facetBody (mem_sphere_zero_iff_norm.mp u.property) (M a) : ConvexBody _) : Set _))
    have : IsFiniteMeasure (∑ u ∈ U, ENNReal.ofReal (w u) • Measure.dirac u) :=
      isFiniteMeasure_finset_sum_smul_dirac U w
    rw [(mixedSurfaceAreaMeasure_vadd v M).symm]
    refine (mixedSurfaceAreaMeasure_unique M'
      (∑ u ∈ U, ENNReal.ofReal (w u) • Measure.dirac u) fun L ↦ ?_).symm
    rw [integral_finset_sum_smul_dirac U w
      (fun u _ ↦ mixedVolume_nonneg fun a ↦ facetBody (mem_sphere_zero_iff_norm.mp u.property)
          (M a)),
      mixedVolume_polytope_eq_sum_innerSupportFun_mul_facet L M' hM'_poly h0M' U₀ hU₀_unit
        hU₀_rep fun u hu ↦ orthogonalHyperplaneEquiv (hU₀_unit u hu)]
    congr 1
    refine Finset.sum_bij (fun (u : {x // x ∈ U₀}) _ ↦
        (⟨u.val, mem_sphere_zero_iff_norm.mpr (hU₀_unit u.val u.property)⟩ : S))
      (fun u _ ↦ by
        obtain ⟨s, hsU, hsu⟩ := Finset.mem_image.mp u.property
        have hseq : s = ⟨u.val, mem_sphere_zero_iff_norm.mpr (hU₀_unit u.val u.property)⟩ :=
          Subtype.ext hsu
        exact hseq ▸ hsU)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun x : S ↦ x.val) h))
      (fun s hsU ↦ ⟨⟨s.val, Finset.mem_image_of_mem Subtype.val hsU⟩, Finset.mem_attach _ _,
        Subtype.ext rfl⟩) fun u _ ↦ ?_
    simp only [w]; rw [mul_comm (L.innerSupportFun u.val)]; congr 1
    rw [facetBody_weight_eq_mixedVolume_of_equiv (hU₀_unit u.val u.property) _ M']
    exact mixedVolume_facetBody_vadd (hU₀_unit u.val u.property) v M

private lemma volume_eq_of_linearIsometryEquiv_image {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] (e : E ≃ₗᵢ[ℝ] F) {s : Set E} {t : Set F}
    (h : e '' s = t) : volume s = volume t := by
  rw [show s = e.toHomeomorph.toMeasurableEquiv ⁻¹' t from
    h ▸ (Set.preimage_image_eq s e.injective).symm]
  exact (e.measurePreserving : MeasurePreserving e.toHomeomorph.toMeasurableEquiv
    volume volume).measure_preimage_equiv t

/-- **One-dimensional witness (`n = 0`)**: on `ℝ¹`, the empty-tuple mixed surface area measure
equals `δ_{e₀} + δ_{-e₀}` on `S⁰`. -/
theorem mixedSurfaceAreaMeasure_fin_zero :
    let e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
      ⟨EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
        mem_sphere_zero_iff_norm.mpr
          ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0)⟩
    let ne₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
      ⟨-EuclideanSpace.single (0 : Fin 1) (1 : ℝ), by
        rw [mem_sphere_zero_iff_norm, norm_neg]
        exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0⟩
    mixedSurfaceAreaMeasure (n := 0) Fin.elim0 = Measure.dirac e₀ + Measure.dirac ne₀ := by
  intro e₀ ne₀
  refine (mixedSurfaceAreaMeasure_unique Fin.elim0 (Measure.dirac e₀ + Measure.dirac ne₀)
    fun L ↦ ?_).symm
  have hmv : mixedVolume (Fin.cons (L : Set _)
      (fun i : Fin 0 ↦ ((Fin.elim0 i : ConvexBody (EuclideanSpace ℝ (Fin (0 + 1)))) : Set _))) =
      volume.real (L : Set (EuclideanSpace ℝ (Fin (0 + 1)))) := by
    convert mixedVolume_const L using 2; funext j; fin_cases j; rfl
  rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac, hmv]
  simp only [Nat.cast_zero, zero_add, inv_one, one_mul]
  let aL : ℝ := -L.innerSupportFun (-e₀.val)
  let bL : ℝ := L.innerSupportFun e₀.val
  let e1 : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
    { toFun := fun x ↦ x 0, invFun := fun t ↦ t • e₀.val
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun x ↦ by ext i; fin_cases i; simp [e₀]
      right_inv := fun t ↦ by simp [e₀]
      norm_map' := fun x ↦ by
        change |x 0| = ‖x‖
        rw [EuclideanSpace.norm_eq]
        simp [Real.sqrt_sq_eq_abs] }
  have he1_apply : ∀ x : EuclideanSpace ℝ (Fin 1), e1 x = x 0 := fun _ ↦ rfl
  have hab : aL ≤ bL := by
    obtain ⟨x₀, hx₀⟩ := L.nonempty
    have h2 := L.inner_le_innerSupportFun (-e₀.val) hx₀; rw [inner_neg_right] at h2
    dsimp only [aL, bL]; linarith [L.inner_le_innerSupportFun e₀.val hx₀]
  have himg : e1 '' (L : Set (EuclideanSpace ℝ (Fin 1))) = Icc aL bL := by
    ext t; simp only [Set.mem_image]
    refine ⟨fun ⟨x, hxL, hxt⟩ ↦ ?_, fun ht ↦ ?_⟩
    · have hinner : ⟪x, e₀.val⟫ = t := by
        rw [← hxt, he1_apply]; simp [e₀, EuclideanSpace.inner_single_right]
      have h2 := L.inner_le_innerSupportFun (-e₀.val) hxL; rw [inner_neg_right] at h2
      dsimp only [aL, bL]; constructor <;> linarith [L.inner_le_innerSupportFun e₀.val hxL]
    · obtain ⟨x₁, hx₁, hx₁_eq⟩ := L.exists_mem_inner_eq_innerSupportFun (-e₀.val)
      obtain ⟨x₂, hx₂, hx₂_eq⟩ := L.exists_mem_inner_eq_innerSupportFun e₀.val
      have h1 : e1 x₁ = aL := by
        rw [inner_neg_right] at hx₁_eq
        have : ⟪x₁, e₀.val⟫ = x₁ 0 := by simp [e₀, EuclideanSpace.inner_single_right]
        rw [he1_apply]; dsimp only [aL]; linarith
      have h2 : e1 x₂ = bL := by
        have : ⟪x₂, e₀.val⟫ = x₂ 0 := by simp [e₀, EuclideanSpace.inner_single_right]
        rw [he1_apply]; dsimp only [bL]; linarith
      let φ : ℝ → ℝ := fun s ↦ e1 ((1 - s) • x₁ + s • x₂)
      have hφ_cont : ContinuousOn φ (Icc 0 1) :=
        (e1.continuous.comp (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))).continuousOn
      have hφ0 : φ 0 = aL := by simp [φ, h1]
      have hφ1 : φ 1 = bL := by simp [φ, h2]
      obtain ⟨s, hs, hst⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hφ_cont
        (by rw [hφ0, hφ1]; exact ht)
      exact ⟨(1 - s) • x₁ + s • x₂,
        L.convex hx₁ hx₂ (sub_nonneg.mpr hs.2) hs.1 (by ring), hst⟩
  rw [Measure.real, volume_eq_of_linearIsometryEquiv_image e1 himg, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  change bL - aL = L.innerSupportFun e₀.val + L.innerSupportFun (-e₀.val); dsimp only [aL, bL]; ring

private lemma mixedSurfaceAreaMeasure_polytope_all_of_succ {n : ℕ}
    (M : Fin (n + 1) → ConvexBody (EuclideanSpace ℝ (Fin (n + 1 + 1))))
    (hM : ∀ a, IsPolytope (M a : Set (EuclideanSpace ℝ (Fin (n + 1 + 1))))) :
    ∃ U : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1),
      mixedSurfaceAreaMeasure M =
        ∑ u ∈ U, ENNReal.ofReal
          (mixedVolume (fun a : Fin (n + 1) ↦
            ((facetBody (mem_sphere_zero_iff_norm.mp u.property) (M a) : ConvexBody _) : Set _))) •
          Measure.dirac u ∧
      ∀ u ∉ U, mixedVolume (fun a : Fin (n + 1) ↦
        ((facetBody (mem_sphere_zero_iff_norm.mp u.property) (M a) : ConvexBody _) : Set _)) =
            0 := by
  classical
  let E := EuclideanSpace ℝ (Fin (n + 2))
  let F := EuclideanSpace ℝ (Fin (n + 1))
  let S := Metric.sphere (0 : E) 1
  obtain ⟨B, hB_poly, h0B⟩ := exists_polytope_zero_mem_interior (n := n + 2)
  have hadd_int : ∀ A C : ConvexBody E, (interior (C : Set E)).Nonempty →
      (interior ((A + C : ConvexBody E) : Set E)).Nonempty := fun A C ⟨p, hp⟩ ↦ by
    obtain ⟨q, hq⟩ := A.nonempty
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
    exact ⟨q + p, mem_interior.mpr ⟨Metric.ball (q + p) r, fun y hy ↦ by
      rw [ConvexBody.coe_add]
      exact ⟨q, hq, y - q, hball (by
        rw [Metric.mem_ball, dist_eq_norm] at hy ⊢; rwa [show y - q - p = y - (q + p) by abel]),
        add_sub_cancel q y⟩, Metric.isOpen_ball, Metric.mem_ball_self hr⟩⟩
  have hsum_int : ∀ (N : Fin (n + 1) → ConvexBody E) (a : Fin (n + 1)),
      (interior (N a : Set E)).Nonempty →
      (interior ((∑ b : Fin (n + 1), N b : ConvexBody E) : Set E)).Nonempty := fun N a ha ↦ by
    have hsplit : (∑ b : Fin (n + 1), N b : ConvexBody E) =
        (∑ b ∈ Finset.univ.erase a, N b) + N a :=
      (Finset.add_sum_erase Finset.univ N (Finset.mem_univ a)).symm.trans (add_comm _ _)
    exact hsplit ▸ hadd_int _ _ ha
  let MJ : Finset (Fin (n + 1)) → Fin (n + 1) → ConvexBody E :=
    fun J a ↦ if a ∈ J then B else M a
  have hMJ_poly : ∀ J a, IsPolytope (MJ J a : Set E) := fun J a ↦ by
    dsimp only [MJ]; split_ifs; exacts [hB_poly, hM a]
  have hMJ_int : ∀ J : Finset (Fin (n + 1)), J.Nonempty →
      (interior ((∑ a : Fin (n + 1), MJ J a : ConvexBody E) : Set E)).Nonempty :=
    fun J ⟨a, ha⟩ ↦ hsum_int (MJ J) a ⟨0, by simp [MJ, ha, h0B]⟩
  have hMB_poly : ∀ a, IsPolytope ((M a + B : ConvexBody E) : Set E) := fun a ↦ by
    rw [ConvexBody.coe_add]; exact (hM a).add hB_poly
  have hMB_int : (interior ((∑ a : Fin (n + 1), (M a + B) : ConvexBody E) : Set E)).Nonempty :=
    hsum_int (fun a ↦ M a + B) 0 (hadd_int (M 0) B ⟨0, h0B⟩)
  have hexists_U : ∀ P : ConvexBody E, IsPolytope (P : Set E) →
      (interior (P : Set E)).Nonempty → ∃ U : Finset S,
        (P : Set E) = {x | ∀ u ∈ U, ⟪x, u.val⟫ ≤ P.innerSupportFun u.val} := fun P hP hInt ↦ by
    obtain ⟨U₀, hU₀_unit, hU₀_rep⟩ := exists_unit_finset_hrep_of_polytope P hP hInt
    let toS : {u : E // u ∈ U₀} → S :=
      fun u ↦ ⟨u.val, mem_sphere_zero_iff_norm.mpr (hU₀_unit u.val u.property)⟩
    refine ⟨U₀.attach.image toS, ?_⟩
    rw [hU₀_rep]; ext x; simp only [mem_ofPred_eq, Finset.mem_image, Finset.mem_attach, true_and]
    exact ⟨fun h _ ⟨v, hv⟩ ↦ by rw [← hv]; exact h v.val v.property,
      fun h v hv ↦ h (toS ⟨v, hv⟩) ⟨⟨v, hv⟩, rfl⟩⟩
  have hrep_mono : ∀ (P : ConvexBody E) {U₁ U₂ : Finset S}, U₁ ⊆ U₂ →
      (P : Set E) = {x | ∀ u ∈ U₁, ⟪x, u.val⟫ ≤ P.innerSupportFun u.val} →
      (P : Set E) = {x | ∀ u ∈ U₂, ⟪x, u.val⟫ ≤ P.innerSupportFun u.val} := fun P _ _ hsub hrep ↦ by
    ext x; simp only [mem_ofPred_eq]
    exact ⟨fun hx u _ ↦ P.inner_le_innerSupportFun u.val hx,
      fun h ↦ (Set.ext_iff.mp hrep x).mpr fun u hu ↦ h u (hsub hu)⟩
  obtain ⟨U_MB, hU_MB⟩ := hexists_U (∑ a : Fin (n + 1), (M a + B))
    (by rw [coe_finset_sum_convexBody]
        exact isPolytope_finset_sum Finset.univ _ fun a _ ↦ hMB_poly a) hMB_int
  choose UJ hUJ using fun J : {J : Finset (Fin (n + 1)) // J.Nonempty} ↦
    hexists_U (∑ a : Fin (n + 1), MJ J.val a)
      (by rw [coe_finset_sum_convexBody]
          exact isPolytope_finset_sum Finset.univ _ fun a _ ↦ hMJ_poly J.val a)
              (hMJ_int J.val J.property)
  let U : Finset S := U_MB ∪ Finset.univ.biUnion UJ
  have hU_MB' := hrep_mono _ (U₂ := U) Finset.subset_union_left hU_MB
  let w : (Fin (n + 1) → ConvexBody E) → S → ℝ := fun N u ↦
    mixedVolume (fun a : Fin (n + 1) ↦
      ((facetBody (mem_sphere_zero_iff_norm.mp u.property) (N a) : ConvexBody F) : Set F))
  have hw_nn : ∀ (N : Fin (n + 1) → ConvexBody E) (u : S), 0 ≤ w N u := fun N u ↦
    mixedVolume_nonneg fun a ↦ facetBody (mem_sphere_zero_iff_norm.mp u.property) (N a)
  have hS_MB := mixedSurfaceAreaMeasure_polytope_eq_sum_dirac (fun a ↦ M a + B) hMB_poly hMB_int
    U hU_MB'
  have hS_J : ∀ J : Finset (Fin (n + 1)), J.Nonempty →
      mixedSurfaceAreaMeasure (MJ J) =
        ∑ u ∈ U, ENNReal.ofReal (w (MJ J) u) • Measure.dirac u :=
    fun J hJ ↦ mixedSurfaceAreaMeasure_polytope_eq_sum_dirac (MJ J) (hMJ_poly J) (hMJ_int J hJ) U
      (hrep_mono _ ((Finset.subset_biUnion_of_mem UJ (Finset.mem_univ ⟨J, hJ⟩)).trans
        Finset.subset_union_right) (hUJ ⟨J, hJ⟩))
  let Pne : Finset (Finset (Fin (n + 1))) := (Finset.univ : Finset (Fin (n + 1))).powerset.erase ∅
  have hS_split : mixedSurfaceAreaMeasure (fun a ↦ M a + B) =
      mixedSurfaceAreaMeasure M + ∑ J ∈ Pne, mixedSurfaceAreaMeasure (MJ J) := by
    have h1 := multilinear_expand_add (mixedSurfaceAreaMeasure (n := n + 1)) B
      mixedSurfaceAreaMeasure_update_add Finset.univ M
    simp only [Finset.mem_univ, ↓reduceIte] at h1
    rw [h1, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _)]; simp [MJ, Pne]
  have hw_split : ∀ u : S,
      w (fun a ↦ M a + B) u = w M u + ∑ J ∈ Pne, w (MJ J) u := fun u ↦ by
    have hu : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
    have h1 := multilinear_expand_add (fun N ↦ w N u) B
      (fun N i A₁ A₂ ↦ by
        have hupd : ∀ C : ConvexBody E,
            (fun a ↦ ((facetBody hu (Function.update N i C a) : ConvexBody F) : Set F)) =
              Function.update (fun a ↦ ((facetBody hu (N a) : ConvexBody F) : Set F)) i
                ((facetBody hu C : ConvexBody F) : Set F) := fun C ↦ funext fun a ↦ by
          by_cases ha : a = i
          · subst ha; simp
          · simp [ha]
        dsimp only [w]; rw [hupd (A₁ + A₂), hupd A₁, hupd A₂, facetBody_add]
        exact mixedVolume_update_add (fun a ↦ facetBody hu (N a)) i (facetBody hu A₁)
          (facetBody hu A₂)) Finset.univ M
    simp only [Finset.mem_univ, ↓reduceIte] at h1
    rw [h1, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _)]; simp [MJ, Pne]
  refine ⟨U, ?_, ?_⟩
  · have : IsFiniteMeasure (∑ u ∈ U, ENNReal.ofReal (w M u) • Measure.dirac u) :=
      isFiniteMeasure_finset_sum_smul_dirac U (w M)
    refine measure_eq_of_integral_innerSupportFun_eq fun L ↦ ?_
    have hInt : ∀ (ρ : Measure S) [IsFiniteMeasure ρ],
        Integrable (fun u : S ↦ L.innerSupportFun u.val) ρ := fun ρ _ ↦
      (supportFunOnSphere L).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsum_meas : ∑ J ∈ Pne, mixedSurfaceAreaMeasure (MJ J) =
        ∑ u ∈ U, ENNReal.ofReal (∑ J ∈ Pne, w (MJ J) u) • Measure.dirac u := by
      rw [Finset.sum_congr rfl fun J hJ ↦
          hS_J J (Finset.ne_empty_iff_nonempty.mp (Finset.mem_erase.mp hJ).1), Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ ↦ by
        rw [← Finset.sum_smul, ENNReal.ofReal_sum_of_nonneg fun J _ ↦ hw_nn (MJ J) u]
    have : IsFiniteMeasure (∑ J ∈ Pne, mixedSurfaceAreaMeasure (MJ J)) := by
      rw [hsum_meas]; exact isFiniteMeasure_finset_sum_smul_dirac U _
    have hLHS := congrArg (fun ρ : Measure S ↦ ∫ u : S, L.innerSupportFun u.val ∂ρ) hS_split
    rw [integral_add_measure (hInt _) (hInt _), hS_MB, hsum_meas,
      integral_finset_sum_smul_dirac U (w (fun a ↦ M a + B)) (fun u _ ↦ hw_nn _ u),
      integral_finset_sum_smul_dirac U _ (fun u _ ↦ Finset.sum_nonneg fun J _ ↦ hw_nn (MJ J) u)]
      at hLHS
    rw [integral_finset_sum_smul_dirac U (w M) (fun u _ ↦ hw_nn M u)]
    have hsum_eq : ∑ u ∈ U, w (fun a ↦ M a + B) u * L.innerSupportFun u.val =
        (∑ u ∈ U, w M u * L.innerSupportFun u.val) +
          ∑ u ∈ U, (∑ J ∈ Pne, w (MJ J) u) * L.innerSupportFun u.val := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ by rw [hw_split u, add_mul]
    linarith
  · intro u₀ hu₀
    have hsing := congrArg (fun ρ : Measure S ↦ ρ ({u₀} : Set S)) (hS_MB.symm.trans
      (mixedSurfaceAreaMeasure_polytope_eq_sum_dirac (fun a ↦ M a + B) hMB_poly hMB_int
        (insert u₀ U) (hrep_mono _ (Finset.subset_insert u₀ U) hU_MB')))
    rw [finset_sum_smul_dirac_apply_singleton, finset_sum_smul_dirac_apply_singleton] at hsing
    simp only [hu₀, Finset.mem_insert_self, ite_false, ite_true] at hsing
    have hwMB0 : w (fun a ↦ M a + B) u₀ = 0 :=
      (ENNReal.ofReal_eq_zero.mp hsing.symm).antisymm (hw_nn _ u₀)
    linarith [hw_split u₀, hw_nn M u₀,
      show 0 ≤ ∑ J ∈ Pne, w (MJ J) u₀ from Finset.sum_nonneg fun J _ ↦ hw_nn (MJ J) u₀]

private lemma sphere_fin_one_pair :
    ∃ e₀ ne₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, e₀ ≠ ne₀ ∧
      (∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, u = e₀ ∨ u = ne₀) ∧
      mixedSurfaceAreaMeasure (n := 0) Fin.elim0 = Measure.dirac e₀ + Measure.dirac ne₀ := by
  let e₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    ⟨EuclideanSpace.single (0 : Fin 1) (1 : ℝ), mem_sphere_zero_iff_norm.mpr
      ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0)⟩
  let ne₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    ⟨-EuclideanSpace.single (0 : Fin 1) (1 : ℝ), by
      rw [mem_sphere_zero_iff_norm, norm_neg]
      exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0⟩
  refine ⟨e₀, ne₀, fun h ↦ ?_, fun u ↦ ?_, mixedSurfaceAreaMeasure_fin_zero⟩
  · have h0 := congrFun (congrArg (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦
      WithLp.ofLp v.val) h) 0
    simp [e₀, ne₀] at h0; norm_num at h0
  · have hn := mem_sphere_zero_iff_norm.mp u.property
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
      Real.sqrt_sq (abs_nonneg _)] at hn
    rcases (abs_eq zero_le_one).mp hn with h1 | h1
    · left; apply Subtype.ext; ext i; fin_cases i; simpa [e₀] using h1
    · right; apply Subtype.ext; ext i; fin_cases i; simpa [ne₀] using h1

/-- **Polytope atomic Dirac representation of the mixed surface area measure**: for any `n`-tuple
of convex polytopes `M : Fin n → ConvexBody (EuclideanSpace ℝ (Fin (n + 1)))`, there exists a
finite set `U` of unit vectors on the sphere such that `mixedSurfaceAreaMeasure M` is the finite
weighted sum of Dirac measures
$$S(M_0, \dots, M_{n-1}; \cdot) = \sum_{u \in U} V_n(F_u(M_0), \dots, F_u(M_{n-1}))\,\delta_u.$$ -/
theorem exists_finset_mixedSurfaceAreaMeasure_polytope_eq_sum_dirac {n : ℕ}
    (M : Fin n → ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (hM : ∀ a, IsPolytope (M a : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    ∃ U : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      mixedSurfaceAreaMeasure M =
        ∑ u ∈ U, ENNReal.ofReal
          (mixedVolume (fun a : Fin n ↦
            ((facetBody (mem_sphere_zero_iff_norm.mp u.property) (M a) : ConvexBody _) : Set _))) •
          Measure.dirac u := by
  classical
  cases n with
  | zero =>
    obtain ⟨e₀, ne₀, hne, _, hmeas⟩ := sphere_fin_one_pair
    have hM0 : M = Fin.elim0 := funext fun a ↦ Fin.elim0 a; subst hM0
    exact ⟨{e₀, ne₀}, by rw [Finset.sum_pair hne]; simpa [mixedVolume_fin_zero] using hmeas⟩
  | succ n' =>
    obtain ⟨U, hU, _⟩ := mixedSurfaceAreaMeasure_polytope_all_of_succ M hM; exact ⟨U, hU⟩

/-- **Singleton mass formula for polytopes**: for any `n`-tuple of convex polytopes `M` and any unit
vector `u`, the `mixedSurfaceAreaMeasure M`-measure of `{u}` equals the `n`-dimensional mixed
volume of the supporting facet bodies `facetBody u (M a)`. -/
theorem mixedSurfaceAreaMeasure_polytope_singleton {n : ℕ}
    (M : Fin n → ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (hM : ∀ a, IsPolytope (M a : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    mixedSurfaceAreaMeasure M ({u} : Set _) =
      ENNReal.ofReal (mixedVolume (fun a : Fin n ↦
        ((facetBody (mem_sphere_zero_iff_norm.mp u.property) (M a) : ConvexBody _) : Set _))) := by
  classical
  cases n with
  | zero =>
    obtain ⟨e₀, ne₀, hne, hall, hmeas⟩ := sphere_fin_one_pair
    have hM0 : M = Fin.elim0 := funext fun a ↦ Fin.elim0 a; subst hM0
    rw [hmeas, mixedVolume_fin_zero, ENNReal.ofReal_one, FunLike.coe_add, Pi.add_apply,
      Measure.dirac_apply' _ (measurableSet_singleton u),
      Measure.dirac_apply' _ (measurableSet_singleton u)]
    rcases hall u with rfl | rfl
    · rw [Set.indicator_of_mem rfl,
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne.symm)]; simp
    · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne),
        Set.indicator_of_mem rfl]; simp
  | succ n' =>
    obtain ⟨U, hU, hzero⟩ := mixedSurfaceAreaMeasure_polytope_all_of_succ M hM
    rw [hU, finset_sum_smul_dirac_apply_singleton]
    by_cases hu : u ∈ U <;> simp [hu, hzero]

/-- **Support membership for polytopes**: a unit vector `u` lies in the topological support of
`Convex.mixedSurfaceAreaMeasure M` for an `n`-tuple of polytopes `M` if and only if the
`n`-dimensional mixed volume of the supporting facet bodies in direction `u` is strictly positive.
-/
theorem mem_support_mixedSurfaceAreaMeasure_polytope_iff {n : ℕ}
    (M : Fin n → ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (hM : ∀ a, IsPolytope (M a : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    u ∈ (mixedSurfaceAreaMeasure M).support ↔
      0 < mixedVolume (fun a : Fin n ↦
        ((facetBody (mem_sphere_zero_iff_norm.mp u.property) (M a) : ConvexBody _) : Set _)) := by
  classical
  obtain ⟨U, hU⟩ := exists_finset_mixedSurfaceAreaMeasure_polytope_eq_sum_dirac M hM
  rw [hU, support_finset_sum_smul_dirac, Set.mem_ofPred_eq]
  refine ⟨fun ⟨_, hpos⟩ ↦ ENNReal.ofReal_pos.mp hpos,
    fun hpos ↦ ⟨?_, ENNReal.ofReal_pos.mpr hpos⟩⟩
  have hsing := mixedSurfaceAreaMeasure_polytope_singleton M hM u
  rw [hU, finset_sum_smul_dirac_apply_singleton] at hsing
  by_contra hu
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu] at hsing
  exact (ENNReal.ofReal_pos.mpr hpos).ne hsing

/-- **Topological support of the polytope mixed surface area measure**: equals the set of unit
directions whose supporting facet bodies have strictly positive `n`-dimensional mixed volume. -/
theorem support_mixedSurfaceAreaMeasure_polytope {n : ℕ}
    (M : Fin n → ConvexBody (EuclideanSpace ℝ (Fin (n + 1))))
    (hM : ∀ a, IsPolytope (M a : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    (mixedSurfaceAreaMeasure M).support =
      {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 |
        0 < mixedVolume (fun a : Fin n ↦
          ((facetBody (mem_sphere_zero_iff_norm.mp u.property) (M a) : ConvexBody _) : Set _))} :=
  Set.ext fun u ↦ mem_support_mixedSurfaceAreaMeasure_polytope_iff M hM u

/-! ### 5. Nontrivial witnesses -/

/-- **Unit ball surface area witness**: for the unit Euclidean ball $B_1 \subset \mathbb{R}^{n+1}$,
the total mass of `Convex.mixedSurfaceAreaMeasure (fun _ ↦ B_1)` equals
$(n + 1) \cdot \mathrm{vol}(B_1)$, and is strictly positive. -/
theorem mixedSurfaceAreaMeasure_closedBall_univ {n : ℕ} :
    let B₁ : ConvexBody (EuclideanSpace ℝ (Fin (n + 1))) :=
      ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 zero_le_one
    (mixedSurfaceAreaMeasure (fun _ : Fin n ↦ B₁)).real Set.univ =
      ((n + 1 : ℝ)) * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∧
    0 < (mixedSurfaceAreaMeasure (fun _ : Fin n ↦ B₁)).real Set.univ := by
  intro B₁
  have heq : (mixedSurfaceAreaMeasure (fun _ : Fin n ↦ B₁)).real Set.univ =
      ((n + 1 : ℝ)) *
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
    rw [mixedSurfaceAreaMeasure_univ,
      show Fin.cons (B₁ : Set (EuclideanSpace ℝ (Fin (n + 1))))
          (fun _ : Fin n ↦ (B₁ : Set _)) = fun _ : Fin (n + 1) ↦ (B₁ : Set _) from
        funext fun j ↦ Fin.cases (by simp) (fun _ ↦ by simp) j,
      mixedVolume_const, ConvexBody.coe_closedBall]
  refine ⟨heq, heq ▸ mul_pos (by positivity) (ENNReal.toReal_pos
    (Measure.measure_pos_of_nonempty_interior volume
      ⟨0, Metric.isOpen_ball.subset_interior_iff.mpr Metric.ball_subset_closedBall
        (Metric.mem_ball_self zero_lt_one)⟩).ne' isBounded_closedBall.measure_lt_top.ne)⟩

/-- **Point-body vanishing witness**: when `n ≥ 1`, the mixed surface area measure of an `n`-tuple
containing a singleton body is identically zero. -/
theorem mixedSurfaceAreaMeasure_singleton_eq_zero {n : ℕ}
    (K : Fin (n + 1) → ConvexBody (EuclideanSpace ℝ (Fin (n + 1 + 1)))) (i : Fin (n + 1))
    (x : EuclideanSpace ℝ (Fin (n + 1 + 1))) :
    mixedSurfaceAreaMeasure (Function.update K i (ConvexBody.singleton x)) = 0 := by
  have h0 : Function.update K i (ConvexBody.singleton x) =
      fun j ↦ ConvexBody.singleton (if j = i then x else 0) +
        Function.update K i ((0 : ℝ) • K i) j := by
    funext j; apply SetLike.coe_injective; by_cases hj : j = i
    · subst hj
      simp [ConvexBody.coe_add, ConvexBody.coe_smul, ConvexBody.coe_singleton,
        zero_smul_set (K j).nonempty]
    · simp [hj]
  rw [h0, mixedSurfaceAreaMeasure_vadd, mixedSurfaceAreaMeasure_update_smul K i le_rfl]; simp

end MixedSurfaceAreaMeasureConstruction

end Convex
