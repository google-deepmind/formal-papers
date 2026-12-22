module

public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Basic
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Chern
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Clutching
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Conjugation
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.FubiniStudy
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Generator
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.HolomorphicSphere
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Hopf.Basic
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Hopf.Principal
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Kahler
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Basic
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Class
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Contracted
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Homotopic
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Incidence
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Map
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.SphereModuli
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Tangent
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.ThreePointed
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Projectivization
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Symplectic
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Unitary
public import TauCeti.Topology.Algebra.Projectivization
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Exact

/-!
# Projectivized Quadric Hypersurfaces and Complex Projective Space

This module develops two foundational geometric constructions in projective geometry following
W. M. Goldman, *Geometric Structures on Manifolds* (AMS GSM 227, 2022), Chapter 2:

- **Projectivized quadric hypersurfaces**: for a nondegenerate real symmetric bilinear form `B`
  of signature `(p, q)` on a real finite-dimensional topological vector space `W`, the projectivized
  level sets `Projectivization.quadricNeg B`, `Projectivization.quadricNull B`, and
  `Projectivization.quadricPos B` partition `ℙ ℝ W` into three pairwise disjoint subsets
  (`Projectivization.projectivized_quadric_hypersurfaces`). In the definite cases (`p = 0` or
  `q = 0`) two strata are empty; in the indefinite case (`0 < p ∧ 0 < q`), `ℙ(Q⁻)` and `ℙ(Q⁺)` are
  nonempty and connected, while the null quadric `ℙ(Q⁰)` is nonempty, connected whenever
  `¬(p = 1 ∧ q = 1)`, homeomorphic to `(S^{p-1} × S^{q-1}) / {±1}` when `1 < p ∧ 1 < q`, and
  homeomorphic to `S^{q-1}` when `p = 1`. We also record the sharp `(1, 1)` witness showing that
  `ℙ(Q⁰)` is disconnected in signature `(1, 1)`
  (`Projectivization.not_isConnected_quadricNull_one_one`).
- **Complex projective space**: we construct the canonical homeomorphism
  `Projectivization.homeomorphComplexProjectiveSpace` identifying the algebraic projectivization
  `ℙ ℂ (EuclideanSpace ℂ (Fin (d + 1)))` with the circle-quotient model
  `TauCeti.ComplexProjectiveSpace d = S^{2d+1} / S¹`, the explicit Hopf homeomorphism
  `Projectivization.cp1HomeomorphSphereTwo : ℙ ℂ (EuclideanSpace ℂ (Fin 2)) ≃ₜ S²`, simple
  connectivity `Projectivization.simplyConnectedSpace_complex`, and the bundled theorem
  `Projectivization.complexProjectiveSpace_quotient_and_properties` combining the sphere-quotient
  homeomorphism, the Riemann sphere identification `ℂℙ¹ ≃ₜ S²`, simple connectivity, and the
  canonical smooth orientable complex manifold structure via `TauCeti.complexManifoldOrientation`.

## Main declarations

- `Projectivization.quadricNeg`, `Projectivization.quadricNull`, `Projectivization.quadricPos`
- `Projectivization.projectivized_quadric_hypersurfaces`
- `Projectivization.not_isConnected_quadricNull_one_one`
- `Projectivization.homeomorphComplexProjectiveSpace`
- `Projectivization.cp1HomeomorphSphereTwo`
- `Projectivization.simplyConnectedSpace_complex`
- `Projectivization.complexProjectiveSpace_quotient_and_properties`

## References

* J. -F. Pommaret, *How Many Structure Constants Do Exist in Riemannian Geometry*,
  arXiv:2105.15126 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Metric Set Topology
open scoped ContDiff LinearAlgebra.Projectivization Manifold TauCeti.ComplexManifold

namespace Projectivization

/-! ### Projectivized quadric hypersurfaces -/

section QuadricHypersurfaces

/-- The negative projectivized quadric `ℙ(Q⁻)` of a real bilinear form `B`, consisting of lines
spanned by vectors `w` with `B w w = -1`. -/
def quadricNeg {W : Type*} [AddCommGroup W] [Module ℝ W] (B : LinearMap.BilinForm ℝ W) :
    Set (ℙ ℝ W) :=
  {x | ∃ (w : W) (hw : w ≠ 0), B w w = -1 ∧ mk ℝ w hw = x}

/-- Definitional unfolding of `Projectivization.quadricNeg`. -/
theorem quadricNeg_def {W : Type*} [AddCommGroup W] [Module ℝ W] (B : LinearMap.BilinForm ℝ W) :
    quadricNeg B = {x | ∃ (w : W) (hw : w ≠ 0), B w w = -1 ∧ mk ℝ w hw = x} := rfl

/-- Membership characterization for `Projectivization.quadricNeg`. -/
@[simp, grind =]
theorem mem_quadricNeg_iff {W : Type*} [AddCommGroup W] [Module ℝ W]
    (B : LinearMap.BilinForm ℝ W) (x : ℙ ℝ W) :
    x ∈ quadricNeg B ↔ ∃ (w : W) (hw : w ≠ 0), B w w = -1 ∧ mk ℝ w hw = x := Iff.rfl

/-- The projectivized null quadric `ℙ(Q⁰)` of a real bilinear form `B`, consisting of isotropic
lines spanned by nonzero vectors `w` with `B w w = 0`. -/
def quadricNull {W : Type*} [AddCommGroup W] [Module ℝ W] (B : LinearMap.BilinForm ℝ W) :
    Set (ℙ ℝ W) :=
  {x | ∃ (w : W) (hw : w ≠ 0), B w w = 0 ∧ mk ℝ w hw = x}

/-- Definitional unfolding of `Projectivization.quadricNull`. -/
theorem quadricNull_def {W : Type*} [AddCommGroup W] [Module ℝ W] (B : LinearMap.BilinForm ℝ W) :
    quadricNull B = {x | ∃ (w : W) (hw : w ≠ 0), B w w = 0 ∧ mk ℝ w hw = x} := rfl

/-- Membership characterization for `Projectivization.quadricNull`. -/
@[simp, grind =]
theorem mem_quadricNull_iff {W : Type*} [AddCommGroup W] [Module ℝ W]
    (B : LinearMap.BilinForm ℝ W) (x : ℙ ℝ W) :
    x ∈ quadricNull B ↔ ∃ (w : W) (hw : w ≠ 0), B w w = 0 ∧ mk ℝ w hw = x := Iff.rfl

/-- The positive projectivized quadric `ℙ(Q⁺)` of a real bilinear form `B`, consisting of lines
spanned by vectors `w` with `B w w = 1`. -/
def quadricPos {W : Type*} [AddCommGroup W] [Module ℝ W] (B : LinearMap.BilinForm ℝ W) :
    Set (ℙ ℝ W) :=
  {x | ∃ (w : W) (hw : w ≠ 0), B w w = 1 ∧ mk ℝ w hw = x}

/-- Definitional unfolding of `Projectivization.quadricPos`. -/
theorem quadricPos_def {W : Type*} [AddCommGroup W] [Module ℝ W] (B : LinearMap.BilinForm ℝ W) :
    quadricPos B = {x | ∃ (w : W) (hw : w ≠ 0), B w w = 1 ∧ mk ℝ w hw = x} := rfl

/-- Membership characterization for `Projectivization.quadricPos`. -/
@[simp, grind =]
theorem mem_quadricPos_iff {W : Type*} [AddCommGroup W] [Module ℝ W]
    (B : LinearMap.BilinForm ℝ W) (x : ℙ ℝ W) :
    x ∈ quadricPos B ↔ ∃ (w : W) (hw : w ≠ 0), B w w = 1 ∧ mk ℝ w hw = x := Iff.rfl

private abbrev RealSphere (k : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1

private noncomputable def unitVec {k : ℕ} (hk : 0 < k) : RealSphere k :=
  ⟨EuclideanSpace.single (⟨0, hk⟩ : Fin k) (1 : ℝ), by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single, Real.norm_eq_abs, abs_one]⟩

private lemma realSphere_eq_or_eq_neg {k : ℕ} (hk : 0 < k) (hk1 : k = 1) (u : RealSphere k) :
    u = unitVec hk ∨ u = -unitVec hk := by
  have hu_norm : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  have hsq : (u.val ⟨0, hk⟩) ^ 2 = 1 := by
    have h1 : ‖u.val‖ ^ 2 = ∑ i : Fin k, (u.val i) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs]
    rw [hu_norm, one_pow] at h1
    have hsum : ∑ i : Fin k, (u.val i) ^ 2 = (u.val ⟨0, hk⟩) ^ 2 := by
      refine Finset.sum_eq_single (⟨0, hk⟩ : Fin k) (fun j _ hj ↦ ?_)
        (fun h ↦ (h (Finset.mem_univ _)).elim)
      exfalso
      apply hj
      ext
      omega
    linarith
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · left
    apply Subtype.ext
    ext i
    have hi : i = ⟨0, hk⟩ := by ext; omega
    subst hi
    simp [unitVec, h1]
  · right
    apply Subtype.ext
    ext i
    have hi : i = ⟨0, hk⟩ := by ext; omega
    subst hi
    simp [unitVec, hm1]

private lemma realSphere_connectedSpace {k : ℕ} (hk : 1 < k) : ConnectedSpace (RealSphere k) := by
  rw [← isConnected_iff_connectedSpace]
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin k)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast hk
  exact isConnected_sphere hrank 0 zero_le_one

private noncomputable def splitEquiv (W : Type*) [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [T2Space W]
    [FiniteDimensional ℝ W] (p q : ℕ) (b : Module.Basis (Fin p ⊕ Fin q) ℝ W) :
    W ≃L[ℝ] EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) :=
  LinearEquiv.toContinuousLinearEquiv
    ((b.equivFun).trans
      ((LinearEquiv.sumArrowLequivProdArrow (Fin p) (Fin q) ℝ ℝ).trans
        ((EuclideanSpace.equiv (Fin p) ℝ).symm.toLinearEquiv.prodCongr
          (EuclideanSpace.equiv (Fin q) ℝ).symm.toLinearEquiv)))

private lemma quadricPos_nonempty_connected {W : Type*} [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] {p q : ℕ} (hq : 0 < q) (B : LinearMap.BilinForm ℝ W)
    (e : W ≃L[ℝ] EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))
    (hB : ∀ w : W, B w w = -‖(e w).1‖ ^ 2 + ‖(e w).2‖ ^ 2) :
    (quadricPos B).Nonempty ∧ IsConnected (quadricPos B) := by
  let v₀ : RealSphere q := unitVec hq
  let φ : EuclideanSpace ℝ (Fin p) × RealSphere q → W :=
    fun ⟨x, v⟩ ↦ e.symm (x, Real.sqrt (1 + ‖x‖ ^ 2) • v.val)
  have hφ_cont : Continuous φ := by
    refine e.symm.continuous.comp (continuous_fst.prodMk ?_)
    exact (Real.continuous_sqrt.comp
      (continuous_const.add ((continuous_norm.comp continuous_fst).pow 2))).smul
        (continuous_subtypeVal.comp continuous_snd)
  have hφ_mem : ∀ z, B (φ z) (φ z) = 1 := by
    rintro ⟨x, v⟩
    rw [hB]
    simp only [φ, ContinuousLinearEquiv.apply_symm_apply, norm_smul, Real.norm_eq_abs,
      mem_sphere_zero_iff_norm.mp v.property, mul_one, sq_abs,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + ‖x‖ ^ 2)]
    ring
  have hφ_ne : ∀ z, φ z ≠ 0 := fun z h0 ↦ by
    have h1 := hφ_mem z
    rw [h0, map_zero] at h1
    norm_num at h1
  let g : EuclideanSpace ℝ (Fin p) × RealSphere q → ℙ ℝ W :=
    fun z ↦ mk ℝ (φ z) (hφ_ne z)
  have hg_cont : Continuous g := continuous_mk hφ_cont hφ_ne
  have hg_range : Set.range g = quadricPos B := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨φ z, hφ_ne z, hφ_mem z, rfl⟩
    · rintro ⟨w, hw, hwp, rfl⟩
      rw [hB] at hwp
      let u := (e w).1
      have hnormy_sq : ‖(e w).2‖ ^ 2 = 1 + ‖u‖ ^ 2 := by linarith
      have hr_pos : 0 < Real.sqrt (1 + ‖u‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hnormy : ‖(e w).2‖ = Real.sqrt (1 + ‖u‖ ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg (e w).2), hnormy_sq]
      let v : RealSphere q := ⟨(Real.sqrt (1 + ‖u‖ ^ 2))⁻¹ • (e w).2, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos hr_pos, hnormy, inv_mul_cancel₀ hr_pos.ne']⟩
      refine ⟨(u, v), ?_⟩
      have heq : φ (u, v) = w := by
        dsimp [φ, u, v]
        rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul, Prod.mk.eta, e.symm_apply_apply]
      simp only [g, heq]
  by_cases hq1 : 1 < q
  · have : ConnectedSpace (RealSphere q) := realSphere_connectedSpace hq1
    have hconn : IsConnected (Set.range g) := isConnected_range hg_cont
    rw [hg_range] at hconn
    exact ⟨hconn.nonempty, hconn⟩
  · have hq_eq : q = 1 := by omega
    have hh_cont : Continuous (fun x : EuclideanSpace ℝ (Fin p) ↦ g (x, v₀)) :=
      hg_cont.comp (continuous_id.prodMk continuous_const)
    have hh_range : Set.range (fun x : EuclideanSpace ℝ (Fin p) ↦ g (x, v₀)) = quadricPos B := by
      ext z
      rw [← hg_range]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨(x, v₀), rfl⟩
      · rintro ⟨⟨x, v⟩, rfl⟩
        rcases realSphere_eq_or_eq_neg hq hq_eq v with rfl | rfl
        · exact ⟨x, rfl⟩
        · refine ⟨-x, ?_⟩
          simp only [g, mk_eq_mk_iff']
          refine ⟨-1, ?_⟩
          dsimp [φ]
          rw [norm_neg, ← map_smul]
          congr 1
          refine Prod.ext ?_ ?_ <;> simp [v₀]
    have hconn : IsConnected (Set.range (fun x : EuclideanSpace ℝ (Fin p) ↦ g (x, v₀))) :=
      isConnected_range hh_cont
    rw [hh_range] at hconn
    exact ⟨hconn.nonempty, hconn⟩

private lemma quadricNeg_nonempty_connected {W : Type*} [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] {p q : ℕ} (hp : 0 < p) (B : LinearMap.BilinForm ℝ W)
    (e : W ≃L[ℝ] EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))
    (hB : ∀ w : W, B w w = -‖(e w).1‖ ^ 2 + ‖(e w).2‖ ^ 2) :
    (quadricNeg B).Nonempty ∧ IsConnected (quadricNeg B) := by
  let e' : W ≃L[ℝ] EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p) :=
    e.trans (ContinuousLinearEquiv.prodComm ℝ _ _)
  have hB' : ∀ w : W, (-B) w w = -‖(e' w).1‖ ^ 2 + ‖(e' w).2‖ ^ 2 := fun w ↦ by
    simp only [LinearMap.neg_apply, hB w, e', ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    ring
  have hPset : quadricPos (-B) = quadricNeg B := by
    ext x
    simp only [mem_quadricPos_iff, mem_quadricNeg_iff, LinearMap.neg_apply, neg_eq_iff_eq_neg]
  simpa only [hPset] using quadricPos_nonempty_connected hp (-B) e' hB'

private lemma quadricNull_sphere_param {W : Type*} [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] {p q : ℕ}
    (B : LinearMap.BilinForm ℝ W)
    (e : W ≃L[ℝ] EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))
    (hB : ∀ w : W, B w w = -‖(e w).1‖ ^ 2 + ‖(e w).2‖ ^ 2) :
    ∃ g : RealSphere p × RealSphere q → ℙ ℝ W,
      Continuous g ∧ Set.range g = quadricNull B ∧
      ∀ z₁ z₂ : RealSphere p × RealSphere q, g z₁ = g z₂ ↔ z₁ = z₂ ∨ z₁ = -z₂ := by
  have hB_symm : ∀ (x : EuclideanSpace ℝ (Fin p)) (y : EuclideanSpace ℝ (Fin q)),
      B (e.symm (x, y)) (e.symm (x, y)) = -‖x‖ ^ 2 + ‖y‖ ^ 2 := fun x y ↦ by
    rw [hB, ContinuousLinearEquiv.apply_symm_apply]
  let φ : RealSphere p × RealSphere q → W := fun ⟨u, v⟩ ↦ e.symm (u.val, v.val)
  have hφ_cont : Continuous φ :=
    e.symm.continuous.comp (continuous_subtypeVal.prodMap continuous_subtypeVal)
  have hφ_ne : ∀ z, φ z ≠ 0 := by
    rintro ⟨u, v⟩ h0
    have heq : (u.val, v.val) = (0 : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) := by
      simpa [φ] using congr_arg e h0
    have hu0 : u.val = 0 := congr_arg Prod.fst heq
    have hu1 : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
    rw [hu0, norm_zero] at hu1
    norm_num at hu1
  have hφ_zero : ∀ z, B (φ z) (φ z) = 0 := fun z ↦ by
    rw [hB_symm, mem_sphere_zero_iff_norm.mp z.1.property, mem_sphere_zero_iff_norm.mp z.2.property]
    norm_num
  refine ⟨fun z ↦ mk ℝ (φ z) (hφ_ne z), continuous_mk hφ_cont hφ_ne, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨φ z, hφ_ne z, hφ_zero z, rfl⟩
    · rintro ⟨w, hw, hwz, rfl⟩
      rw [hB] at hwz
      have hnorm_eq : ‖(e w).1‖ ^ 2 = ‖(e w).2‖ ^ 2 := by linarith
      have hnorm_eq' : ‖(e w).1‖ = ‖(e w).2‖ :=
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm_eq
      let r := ‖(e w).1‖
      have hr_pos : 0 < r := by
        refine lt_of_le_of_ne (norm_nonneg _) (Ne.symm fun h0 ↦ hw ?_)
        apply e.injective
        rw [map_zero]
        exact Prod.ext (norm_eq_zero.mp h0) (norm_eq_zero.mp (hnorm_eq'.symm.trans h0))
      let u : RealSphere p := ⟨r⁻¹ • (e w).1, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos hr_pos, inv_mul_cancel₀ hr_pos.ne']⟩
      let v : RealSphere q := ⟨r⁻¹ • (e w).2, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos hr_pos, ← hnorm_eq', inv_mul_cancel₀ hr_pos.ne']⟩
      refine ⟨(u, v), ?_⟩
      simp only [mk_eq_mk_iff']
      refine ⟨r⁻¹, ?_⟩
      dsimp [φ, u, v]
      have : (r⁻¹ • (e w).1, r⁻¹ • (e w).2) = r⁻¹ • e w := rfl
      rw [this, map_smul, e.symm_apply_apply]
  · intro z₁ z₂
    simp only [mk_eq_mk_iff']
    constructor
    · rintro ⟨c, hc⟩
      have heq : (z₁.1.val, z₁.2.val) = c • (z₂.1.val, z₂.2.val) := by
        simpa [φ, map_smul] using (congr_arg e hc).symm
      have heq1 : z₁.1.val = c • z₂.1.val := congr_arg Prod.fst heq
      have heq2 : z₁.2.val = c • z₂.2.val := congr_arg Prod.snd heq
      have hnorm : |c| = 1 := by
        have h1 : ‖z₁.1.val‖ = ‖c • z₂.1.val‖ := congr_arg norm heq1
        rw [mem_sphere_zero_iff_norm.mp z₁.1.property, norm_smul, Real.norm_eq_abs,
          mem_sphere_zero_iff_norm.mp z₂.1.property, mul_one] at h1
        exact h1.symm
      rcases (abs_eq zero_le_one).mp hnorm with rfl | rfl
      · left; exact Prod.ext (Subtype.ext (by simpa using heq1)) (Subtype.ext (by simpa using heq2))
      · right
        exact Prod.ext (Subtype.ext (by simpa using heq1)) (Subtype.ext (by simpa using heq2))
    · rintro (rfl | rfl)
      · exact ⟨1, one_smul ℝ _⟩
      · refine ⟨-1, ?_⟩
        dsimp [φ]
        rw [← map_smul]
        congr 1
        exact Prod.ext (by simp) (by simp)

private lemma quadricNull_properties {W : Type*} [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] [T2Space (ℙ ℝ W)] {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (B : LinearMap.BilinForm ℝ W)
    (e : W ≃L[ℝ] EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))
    (hB : ∀ w : W, B w w = -‖(e w).1‖ ^ 2 + ‖(e w).2‖ ^ 2) :
    (quadricNull B).Nonempty ∧
    (¬(p = 1 ∧ q = 1) → IsConnected (quadricNull B)) ∧
    (1 < p ∧ 1 < q →
      Nonempty (quadricNull B ≃ₜ Quot (fun x y : RealSphere p × RealSphere q ↦ x = y ∨ x = -y))) ∧
    (p = 1 → Nonempty (quadricNull B ≃ₜ RealSphere q)) := by
  let u₀ : RealSphere p := unitVec hp
  let v₀ : RealSphere q := unitVec hq
  obtain ⟨g, hg_cont, hg_range, hg_eq_iff⟩ := quadricNull_sphere_param B e hB
  have hnonempty : (quadricNull B).Nonempty := ⟨g (u₀, v₀), hg_range ▸ ⟨(u₀, v₀), rfl⟩⟩
  let ψ₀ : RealSphere p × RealSphere q → quadricNull B :=
    fun z ↦ ⟨g z, hg_range ▸ ⟨z, rfl⟩⟩
  have hψ₀_cont : Continuous ψ₀ := hg_cont.subtype_mk _
  have hp1_homeo : p = 1 → Nonempty (quadricNull B ≃ₜ RealSphere q) := by
    intro hp_eq
    let ψ₁ : RealSphere q → quadricNull B := fun v ↦ ψ₀ (u₀, v)
    have hψ₁_cont : Continuous ψ₁ := hψ₀_cont.comp (continuous_const.prodMk continuous_id)
    have hψ₁_bij : Function.Bijective ψ₁ := by
      constructor
      · intro v₁ v₂ h
        rcases (hg_eq_iff (u₀, v₁) (u₀, v₂)).mp (congr_arg Subtype.val h) with heq | heq
        · exact congr_arg Prod.snd heq
        · have hu : u₀.val = -u₀.val := congr_arg (fun z ↦ z.1.val) heq
          have h0 : ‖u₀.val + u₀.val‖ = 0 := by rw [← sub_neg_eq_add, sub_eq_zero.mpr hu, norm_zero]
          rw [← two_smul ℝ u₀.val, norm_smul, Real.norm_eq_abs,
            mem_sphere_zero_iff_norm.mp u₀.property] at h0
          norm_num at h0
      · rintro ⟨x, hx⟩
        rw [← hg_range] at hx
        rcases hx with ⟨⟨u, v⟩, rfl⟩
        rcases realSphere_eq_or_eq_neg hp hp_eq u with rfl | rfl
        · exact ⟨v, rfl⟩
        · refine ⟨-v, Subtype.ext ?_⟩
          exact (hg_eq_iff (u₀, -v) (-unitVec hp, v)).mpr
            (Or.inr (Prod.ext (Subtype.ext (by simp [u₀])) (Subtype.ext (by simp))))
    exact ⟨(hψ₁_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ₁ hψ₁_bij)).symm⟩
  have hquot_homeo : 1 < p ∧ 1 < q →
      Nonempty (quadricNull B ≃ₜ
        Quot (fun x y : RealSphere p × RealSphere q ↦ x = y ∨ x = -y)) := by
    rintro ⟨_, _⟩
    let r := fun x y : RealSphere p × RealSphere q ↦ x = y ∨ x = -y
    let ψbar : Quot r → quadricNull B :=
      Quot.lift ψ₀ fun x y h ↦ Subtype.ext ((hg_eq_iff x y).mpr h)
    have hψbar_cont : Continuous ψbar := continuous_quot_lift _ hψ₀_cont
    have hψbar_bij : Function.Bijective ψbar := by
      constructor
      · intro a b h
        refine Quot.induction_on₂ a b (fun x y h ↦ ?_) h
        exact Quot.sound ((hg_eq_iff x y).mp (congr_arg Subtype.val h))
      · rintro ⟨x, hx⟩
        rw [← hg_range] at hx
        rcases hx with ⟨z, rfl⟩
        exact ⟨Quot.mk r z, rfl⟩
    exact ⟨(hψbar_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψbar hψbar_bij)).symm⟩
  have hconn : ¬(p = 1 ∧ q = 1) → IsConnected (quadricNull B) := by
    intro hnot11
    by_cases hp1 : 1 < p
    · by_cases hq1 : 1 < q
      · have : ConnectedSpace (RealSphere p) := realSphere_connectedSpace hp1
        have : ConnectedSpace (RealSphere q) := realSphere_connectedSpace hq1
        have hc : IsConnected (Set.range g) := isConnected_range hg_cont
        rwa [hg_range] at hc
      · have hq_eq : q = 1 := by omega
        have : ConnectedSpace (RealSphere p) := realSphere_connectedSpace hp1
        have hh_cont : Continuous (fun u : RealSphere p ↦ g (u, v₀)) :=
          hg_cont.comp (continuous_id.prodMk continuous_const)
        have hh_range : Set.range (fun u : RealSphere p ↦ g (u, v₀)) = quadricNull B := by
          ext x
          rw [← hg_range]
          constructor
          · rintro ⟨u, rfl⟩; exact ⟨(u, v₀), rfl⟩
          · rintro ⟨⟨u, v⟩, rfl⟩
            rcases realSphere_eq_or_eq_neg hq hq_eq v with rfl | rfl
            · exact ⟨u, rfl⟩
            · exact ⟨-u, (hg_eq_iff (-u, v₀) (u, -unitVec hq)).mpr
                (Or.inr (Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp [v₀]))))⟩
        have hc : IsConnected (Set.range (fun u : RealSphere p ↦ g (u, v₀))) :=
          isConnected_range hh_cont
        rwa [hh_range] at hc
    · have hp_eq : p = 1 := by omega
      have hq1 : 1 < q := by omega
      have : ConnectedSpace (RealSphere q) := realSphere_connectedSpace hq1
      obtain ⟨homeo⟩ := hp1_homeo hp_eq
      have hc : IsConnected (Set.range (Subtype.val ∘ homeo.symm)) :=
        isConnected_range (continuous_subtypeVal.comp homeo.symm.continuous)
      have hrange : Set.range (Subtype.val ∘ homeo.symm) = quadricNull B := by
        rw [Set.range_comp, homeo.symm.surjective.range_eq, Set.image_univ, Subtype.range_val]
      rwa [hrange] at hc
  exact ⟨hnonempty, hconn, hquot_homeo, hp1_homeo⟩

/-- Classification of projectivized quadric hypersurfaces for a nondegenerate real bilinear form
`B` of signature `(p, q)` on a finite-dimensional real topological vector space `W` (Goldman):
1. `ℙ(W) = ℙ(Q⁻) ⨿ ℙ(Q⁰) ⨿ ℙ(Q⁺)` is a pairwise disjoint union.
2. If `p = 0`, `B` is positive definite, `ℙ(Q⁻) = ℙ(Q⁰) = ∅`, and `ℙ(Q⁺) = univ`.
3. If `0 < p` and `0 < q`, `B` is indefinite, `ℙ(Q⁻)` and `ℙ(Q⁺)` are nonempty and connected, and
   `ℙ(Q⁰)` is nonempty, connected whenever `¬(p = 1 ∧ q = 1)`, homeomorphic to
   `(S^{p-1} × S^{q-1}) / {±1}` when `1 < p ∧ 1 < q`, and homeomorphic to `S^{q-1}` when `p = 1`.
4. If `q = 0`, `B` is negative definite, `ℙ(Q⁺) = ℙ(Q⁰) = ∅`, and `ℙ(Q⁻) = univ`. -/
theorem projectivized_quadric_hypersurfaces
    (W : Type*) [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [T2Space W]
    [FiniteDimensional ℝ W] (p q : ℕ) (B : LinearMap.BilinForm ℝ W)
    (hSig : ∃ b : Module.Basis (Fin p ⊕ Fin q) ℝ W,
      ∀ w : W, B w w = -∑ i : Fin p, (b.repr w (Sum.inl i)) ^ 2 +
        ∑ j : Fin q, (b.repr w (Sum.inr j)) ^ 2) :
    (quadricNeg B ∪ quadricNull B ∪ quadricPos B = Set.univ ∧
      Disjoint (quadricNeg B) (quadricNull B) ∧
      Disjoint (quadricNeg B) (quadricPos B) ∧
      Disjoint (quadricNull B) (quadricPos B)) ∧
    (p = 0 →
      (∀ w : W, w ≠ 0 → 0 < B w w) ∧
      quadricNeg B = ∅ ∧ quadricNull B = ∅ ∧ quadricPos B = Set.univ) ∧
    (0 < p ∧ 0 < q →
      ((∃ w : W, B w w < 0) ∧ (∃ w : W, 0 < B w w)) ∧
      (quadricNeg B).Nonempty ∧ IsConnected (quadricNeg B) ∧
      (quadricPos B).Nonempty ∧ IsConnected (quadricPos B) ∧
      (quadricNull B).Nonempty ∧
      (¬(p = 1 ∧ q = 1) → IsConnected (quadricNull B)) ∧
      (1 < p ∧ 1 < q →
        Nonempty (quadricNull B ≃ₜ
          Quot (fun x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 ×
            Metric.sphere (0 : EuclideanSpace ℝ (Fin q)) 1 ↦ x = y ∨ x = -y))) ∧
      (p = 1 →
        Nonempty (quadricNull B ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin q)) 1))) ∧
    (q = 0 →
      (∀ w : W, w ≠ 0 → B w w < 0) ∧
      quadricPos B = ∅ ∧ quadricNull B = ∅ ∧ quadricNeg B = Set.univ) := by
  obtain ⟨b, hb⟩ := hSig
  obtain ⟨e, hB⟩ : ∃ e : W ≃L[ℝ] EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q),
      ∀ w : W, B w w = -‖(e w).1‖ ^ 2 + ‖(e w).2‖ ^ 2 :=
    ⟨splitEquiv W p q b, fun w ↦ by
      rw [hb w, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs, splitEquiv, LinearEquiv.coe_toContinuousLinearEquiv',
        LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
        ContinuousLinearEquiv.coe_toLinearEquiv, Module.Basis.equivFun_apply]
      rfl⟩
  have hsmul : ∀ (c : ℝ) (w : W), B (c • w) (c • w) = c ^ 2 * B w w := fun c w ↦ by
    rw [hB, hB]
    simp only [map_smul, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hsign_neg : ∀ x ∈ quadricNeg B, ∀ (w : W) (hw : w ≠ 0), mk ℝ w hw = x → B w w < 0 := by
    rintro x ⟨w', hw', hw'_mem, rfl⟩ w hw hmk
    obtain ⟨c, rfl⟩ := (mk_eq_mk_iff' ℝ w w' hw hw').mp hmk
    have hc : c ≠ 0 := fun hc0 ↦ hw (by simp [hc0])
    rw [hsmul, hw'_mem]
    nlinarith [sq_pos_of_ne_zero hc]
  have hsign_zero : ∀ x ∈ quadricNull B, ∀ (w : W) (hw : w ≠ 0), mk ℝ w hw = x → B w w = 0 := by
    rintro x ⟨w', hw', hw'_mem, rfl⟩ w hw hmk
    obtain ⟨c, rfl⟩ := (mk_eq_mk_iff' ℝ w w' hw hw').mp hmk
    rw [hsmul, hw'_mem, mul_zero]
  have hsign_pos : ∀ x ∈ quadricPos B, ∀ (w : W) (hw : w ≠ 0), mk ℝ w hw = x → 0 < B w w := by
    rintro x ⟨w', hw', hw'_mem, rfl⟩ w hw hmk
    obtain ⟨c, rfl⟩ := (mk_eq_mk_iff' ℝ w w' hw hw').mp hmk
    have hc : c ≠ 0 := fun hc0 ↦ hw (by simp [hc0])
    rw [hsmul, hw'_mem]
    nlinarith [sq_pos_of_ne_zero hc]
  have hdecomp : quadricNeg B ∪ quadricNull B ∪ quadricPos B = Set.univ ∧
      Disjoint (quadricNeg B) (quadricNull B) ∧
      Disjoint (quadricNeg B) (quadricPos B) ∧
      Disjoint (quadricNull B) (quadricPos B) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext x
      simp only [Set.mem_univ, iff_true]
      induction x using Projectivization.ind with | h w hw =>
      rcases lt_trichotomy (B w w) 0 with hlt | heq | hgt
      · left; left
        let c : ℝ := (Real.sqrt (-B w w))⁻¹
        have hpos : 0 < -B w w := neg_pos.mpr hlt
        have hc : c ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr hpos)
        have hw' : c • w ≠ 0 := smul_ne_zero hc hw
        refine ⟨c • w, hw', ?_, (mk_eq_mk_iff' ℝ (c • w) w hw' hw).mpr ⟨c, rfl⟩⟩
        rw [hsmul]
        have hcsq : c ^ 2 = (-B w w)⁻¹ := by simp only [c, inv_pow, Real.sq_sqrt hpos.le]
        rw [hcsq]
        field_simp [hlt.ne]
      · left; right
        exact ⟨w, hw, heq, rfl⟩
      · right
        let c : ℝ := (Real.sqrt (B w w))⁻¹
        have hc : c ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr hgt)
        have hw' : c • w ≠ 0 := smul_ne_zero hc hw
        refine ⟨c • w, hw', ?_, (mk_eq_mk_iff' ℝ (c • w) w hw' hw).mpr ⟨c, rfl⟩⟩
        rw [hsmul]
        have hcsq : c ^ 2 = (B w w)⁻¹ := by simp only [c, inv_pow, Real.sq_sqrt hgt.le]
        rw [hcsq, inv_mul_cancel₀ hgt.ne']
    · rw [Set.disjoint_left]
      rintro x hxm hxz
      induction x using Projectivization.ind with | h w hw =>
      linarith [hsign_neg _ hxm w hw rfl, hsign_zero _ hxz w hw rfl]
    · rw [Set.disjoint_left]
      rintro x hxm hxp
      induction x using Projectivization.ind with | h w hw =>
      linarith [hsign_neg _ hxm w hw rfl, hsign_pos _ hxp w hw rfl]
    · rw [Set.disjoint_left]
      rintro x hxz hxp
      induction x using Projectivization.ind with | h w hw =>
      linarith [hsign_zero _ hxz w hw rfl, hsign_pos _ hxp w hw rfl]
  refine ⟨hdecomp, ?_, ?_, ?_⟩
  · intro hp
    have hposdef : ∀ w : W, w ≠ 0 → 0 < B w w := by
      intro w hw
      rw [hB]
      have hfst : (e w).1 = 0 := by ext i; exact (hp ▸ i).elim0
      rw [hfst, norm_zero, zero_pow two_ne_zero, neg_zero, zero_add]
      have hsnd : (e w).2 ≠ 0 :=
        fun h0 ↦ hw (e.injective (by rw [map_zero]; exact Prod.ext hfst h0))
      exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hsnd)
    have hm_empty : quadricNeg B = ∅ := by
      ext x; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨w, hw, hwm, _⟩; linarith [hposdef w hw]
    have hz_empty : quadricNull B = ∅ := by
      ext x; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨w, hw, hwz, _⟩; linarith [hposdef w hw]
    refine ⟨hposdef, hm_empty, hz_empty, ?_⟩
    have huniv := hdecomp.1
    rwa [hm_empty, hz_empty, Set.empty_union, Set.empty_union] at huniv
  · rintro ⟨hp, hq⟩
    let u₀ : RealSphere p := unitVec hp
    let v₀ : RealSphere q := unitVec hq
    have hindef : (∃ w : W, B w w < 0) ∧ (∃ w : W, 0 < B w w) := by
      refine ⟨⟨e.symm (u₀.val, 0), ?_⟩, ⟨e.symm (0, v₀.val), ?_⟩⟩
      · rw [hB]; simp [mem_sphere_zero_iff_norm.mp u₀.property]
      · rw [hB]; simp [mem_sphere_zero_iff_norm.mp v₀.property]
    obtain ⟨hnm, hcm⟩ := quadricNeg_nonempty_connected hp B e hB
    obtain ⟨hnp, hcp⟩ := quadricPos_nonempty_connected hq B e hB
    have : SeparatingDual ℝ W := ⟨fun {w} hw ↦ by
      have hew : e w ≠ 0 := fun h0 ↦ hw (e.injective (by simpa using h0))
      obtain ⟨f, hf⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hew
      exact ⟨f.comp e.toContinuousLinearMap, hf⟩⟩
    obtain ⟨hnz, hcz, hqz, hp1z⟩ := quadricNull_properties hp hq B e hB
    exact ⟨hindef, hnm, hcm, hnp, hcp, hnz, hcz, hqz, hp1z⟩
  · intro hq0
    have hnegdef : ∀ w : W, w ≠ 0 → B w w < 0 := by
      intro w hw
      rw [hB]
      have hsnd : (e w).2 = 0 := by ext j; exact (hq0 ▸ j).elim0
      rw [hsnd, norm_zero, zero_pow two_ne_zero, add_zero]
      have hfst : (e w).1 ≠ 0 :=
        fun h0 ↦ hw (e.injective (by rw [map_zero]; exact Prod.ext h0 hsnd))
      linarith [sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hfst)]
    have hp_empty : quadricPos B = ∅ := by
      ext x; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨w, hw, hwp, _⟩; linarith [hnegdef w hw]
    have hz_empty : quadricNull B = ∅ := by
      ext x; simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨w, hw, hwz, _⟩; linarith [hnegdef w hw]
    refine ⟨hnegdef, hp_empty, hz_empty, ?_⟩
    have huniv := hdecomp.1
    rwa [hp_empty, hz_empty, Set.union_empty, Set.union_empty] at huniv

/-- Sharpness witness for signature `(1, 1)`: the projectivized null quadric of
`B(x, y) = -x₀ y₀ + x₁ y₁` on `ℝ²` consists of the two distinct points `[1 : 1]` and `[1 : -1]`,
hence is disconnected. -/
theorem not_isConnected_quadricNull_one_one :
    let B : LinearMap.BilinForm ℝ (Fin 2 → ℝ) :=
      LinearMap.mk₂ ℝ (fun x y ↦ -x 0 * y 0 + x 1 * y 1)
        (fun x₁ x₂ y ↦ by simp only [Pi.add_apply]; ring)
        (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
        (fun x y₁ y₂ ↦ by simp only [Pi.add_apply]; ring)
        (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    ¬IsConnected (quadricNull B) := by
  intro B hconn
  have h1 : ![1, (1 : ℝ)] ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have h2 : ![1, (-1 : ℝ)] ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  let p₁ : ℙ ℝ (Fin 2 → ℝ) := mk ℝ ![1, 1] h1
  let p₂ : ℙ ℝ (Fin 2 → ℝ) := mk ℝ ![1, -1] h2
  have hp₁_mem : p₁ ∈ quadricNull B := ⟨![1, 1], h1, by simp [B], rfl⟩
  have hp₂_mem : p₂ ∈ quadricNull B := ⟨![1, -1], h2, by simp [B], rfl⟩
  have hne : p₁ ≠ p₂ := by
    intro h
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff' ℝ ![1, 1] ![1, -1] h1 h2).mp h
    have hc0 := congrFun hc 0
    have hc1 := congrFun hc 1
    simp at hc0 hc1
    linarith
  have hsub : quadricNull B ⊆ ({p₁} : Set (ℙ ℝ (Fin 2 → ℝ))) ∪ {p₂} := by
    rintro x ⟨w, hw, hwz, rfl⟩
    have hsq : (w 1) ^ 2 = (w 0) ^ 2 := by
      simp only [B, LinearMap.mk₂_apply] at hwz
      nlinarith
    have hw0 : w 0 ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero] at hsq
      have hw1 : w 1 = 0 := sq_eq_zero_iff.mp hsq
      exact hw (by ext i; fin_cases i <;> assumption)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · left
      rw [mem_singleton_iff, mk_eq_mk_iff']
      exact ⟨w 0, by ext i; fin_cases i <;> simp [hpos]⟩
    · right
      rw [mem_singleton_iff, mk_eq_mk_iff']
      exact ⟨w 0, by ext i; fin_cases i <;> simp [hneg]⟩
  have hdisj : Disjoint ({p₁} : Set (ℙ ℝ (Fin 2 → ℝ))) {p₂} :=
    Set.disjoint_singleton.mpr hne
  have h1_closed : IsClosed ({p₁} : Set (ℙ ℝ (Fin 2 → ℝ))) := isClosed_singleton
  have h2_closed : IsClosed ({p₂} : Set (ℙ ℝ (Fin 2 → ℝ))) := isClosed_singleton
  have hpre := hconn.isPreconnected
  have h1_open : IsOpen ({p₁}ᶜ : Set (ℙ ℝ (Fin 2 → ℝ))) := h1_closed.isOpen_compl
  have h2_open : IsOpen ({p₂}ᶜ : Set (ℙ ℝ (Fin 2 → ℝ))) := h2_closed.isOpen_compl
  have hcov : quadricNull B ⊆ ({p₂}ᶜ : Set (ℙ ℝ (Fin 2 → ℝ))) ∪ {p₁}ᶜ := by
    intro x _
    by_cases hx : x = p₂
    · right; rwa [mem_compl_iff, mem_singleton_iff, hx, eq_comm]
    · left; exact hx
  have hne1 : (quadricNull B ∩ {p₂}ᶜ).Nonempty := ⟨p₁, hp₁_mem, hne⟩
  have hne2 : (quadricNull B ∩ {p₁}ᶜ).Nonempty := ⟨p₂, hp₂_mem, hne.symm⟩
  obtain ⟨x, hxQ, hx2, hx1⟩ := hpre _ _ h2_open h1_open hcov hne1 hne2
  rcases hsub hxQ with rfl | rfl
  · exact hx1 rfl
  · exact hx2 rfl

end QuadricHypersurfaces

/-! ### Complex projective space: quotient model, Hopf sphere `ℂℙ¹ ≃ₜ S²`, and properties -/

section ComplexProjectiveSpace

/-- Canonical homeomorphism between the algebraic projectivization
`ℙ ℂ (EuclideanSpace ℂ (Fin (d + 1)))` and TauCeti's circle-quotient model
`TauCeti.ComplexProjectiveSpace d = S^{2d+1} / S¹`. -/
noncomputable def homeomorphComplexProjectiveSpace (d : ℕ) :
    ℙ ℂ (EuclideanSpace ℂ (Fin (d + 1))) ≃ₜ TauCeti.ComplexProjectiveSpace d := by
  let toFun : ℙ ℂ (EuclideanSpace ℂ (Fin (d + 1))) → TauCeti.ComplexProjectiveSpace d :=
    Quotient.lift
      (fun v : {v : EuclideanSpace ℂ (Fin (d + 1)) // v ≠ 0} ↦
        TauCeti.ComplexProjectiveSpace.mk d ⟨((‖v.val‖ : ℝ) : ℂ)⁻¹ • v.val, by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg _),
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr v.property)]⟩)
      (by
        rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ ⟨c, hc⟩
        have hv₁_eq : v₁ = (c : ℂ) • v₂ := hc.symm
        rw [TauCeti.ComplexProjectiveSpace.mk_eq_mk_iff]
        have hc_norm : ‖(c : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr c.ne_zero
        have hv₂_norm : ‖v₂‖ ≠ 0 := norm_ne_zero_iff.mpr hv₂
        let u : Metric.sphere (0 : ℂ) 1 := ⟨((‖(c : ℂ)‖ : ℝ) : ℂ)⁻¹ * (c : ℂ), by
          rw [mem_sphere_zero_iff_norm, norm_mul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hc_norm]⟩
        refine ⟨u, ?_⟩
        apply Subtype.ext
        change (((‖(c : ℂ)‖ : ℝ) : ℂ)⁻¹ * (c : ℂ)) • (((‖v₂‖ : ℝ) : ℂ)⁻¹ • v₂) =
          ((‖v₁‖ : ℝ) : ℂ)⁻¹ • v₁
        rw [hv₁_eq, norm_smul, Complex.ofReal_mul, mul_inv, smul_smul, smul_smul]
        congr 1
        ring)
  let invFun : TauCeti.ComplexProjectiveSpace d → ℙ ℂ (EuclideanSpace ℂ (Fin (d + 1))) :=
    TauCeti.ComplexProjectiveSpace.lift d
      (fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1 ↦
        mk ℂ x.val (fun h ↦ by
          have := mem_sphere_zero_iff_norm.mp x.property
          rw [h, norm_zero] at this
          norm_num at this))
      (fun u x ↦ by
        rw [mk_eq_mk_iff]
        have hu_ne : (u : ℂ) ≠ 0 := fun h ↦ by
          have := mem_sphere_zero_iff_norm.mp u.property
          rw [h, norm_zero] at this
          norm_num at this
        exact ⟨Units.mk0 (u : ℂ) hu_ne, rfl⟩)
  have hto_cont : Continuous toFun := by
    rw [Projectivization.continuous_iff]
    refine (TauCeti.ComplexProjectiveSpace.isOpenQuotientMap_mk d).continuous.comp ?_
    refine Continuous.subtype_mk ?_ _
    refine ((Complex.continuous_ofReal.comp
      (continuous_norm.comp continuous_subtypeVal)).inv₀ ?_).smul continuous_subtypeVal
    intro v
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr v.property)
  have hinv_cont : Continuous invFun := by
    rw [(TauCeti.ComplexProjectiveSpace.isOpenQuotientMap_mk d).isQuotientMap.continuous_iff]
    have hcomp : invFun ∘ TauCeti.ComplexProjectiveSpace.mk d =
        fun x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1 ↦
          mk ℂ x.val (fun h ↦ by
            have := mem_sphere_zero_iff_norm.mp x.property
            rw [h, norm_zero] at this
            norm_num at this) :=
      funext fun x ↦ TauCeti.ComplexProjectiveSpace.lift_mk d _ _ x
    rw [hcomp]
    exact continuous_mk continuous_subtypeVal _
  have hleft : Function.LeftInverse invFun toFun := by
    intro p
    induction p using Projectivization.ind with | h v hv =>
    dsimp only [toFun, invFun]
    change TauCeti.ComplexProjectiveSpace.lift d _ _ (TauCeti.ComplexProjectiveSpace.mk d _) = _
    rw [TauCeti.ComplexProjectiveSpace.lift_mk, mk_eq_mk_iff]
    refine ⟨Units.mk0 (((‖v‖ : ℝ) : ℂ)⁻¹)
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv))), rfl⟩
  have hright : Function.RightInverse invFun toFun := by
    intro q
    induction q using TauCeti.ComplexProjectiveSpace.inductionOn with | h x =>
    dsimp only [invFun]
    rw [TauCeti.ComplexProjectiveSpace.lift_mk]
    change TauCeti.ComplexProjectiveSpace.mk d ⟨((‖x.val‖ : ℝ) : ℂ)⁻¹ • x.val, _⟩ =
      TauCeti.ComplexProjectiveSpace.mk d x
    congr 1
    apply Subtype.ext
    simp [mem_sphere_zero_iff_norm.mp x.property]
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hto_cont
      continuous_invFun := hinv_cont }

/-- Forward formula for `homeomorphComplexProjectiveSpace`: sends a complex line `[v]` to the
normalized unit-sphere class `[v / ‖v‖]` in `S^{2d+1} / S¹`. -/
@[simp]
theorem homeomorphComplexProjectiveSpace_apply (d : ℕ)
    (v : EuclideanSpace ℂ (Fin (d + 1))) (hv : v ≠ 0) :
    homeomorphComplexProjectiveSpace d (mk ℂ v hv) =
      TauCeti.ComplexProjectiveSpace.mk d ⟨((‖v‖ : ℝ) : ℂ)⁻¹ • v, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩ := rfl

/-- Inverse formula for `homeomorphComplexProjectiveSpace`: sends a unit-sphere class `[x]` in
`S^{2d+1} / S¹` to the complex line `[x]` in `ℙ ℂ (ℂ^{d+1})`. -/
@[simp]
theorem homeomorphComplexProjectiveSpace_symm_apply (d : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℂ (Fin (d + 1))) 1) :
    (homeomorphComplexProjectiveSpace d).symm (TauCeti.ComplexProjectiveSpace.mk d x) =
      mk ℂ x.val (fun h ↦ by
        have := mem_sphere_zero_iff_norm.mp x.property
        rw [h, norm_zero] at this
        norm_num at this) :=
  TauCeti.ComplexProjectiveSpace.lift_mk d _ _ x

/-- For every `d : ℕ`, complex projective space `ℙ ℂ (EuclideanSpace ℂ (Fin (d + 1)))` is simply
connected. -/
theorem simplyConnectedSpace_complex (d : ℕ) :
    SimplyConnectedSpace (ℙ ℂ (EuclideanSpace ℂ (Fin (d + 1)))) :=
  (homeomorphComplexProjectiveSpace d).toHomotopyEquiv.simplyConnectedSpace

/-- The Hopf map sending `(z₀, z₁) ∈ ℂ² \ {0}` to
`(2 Re(z₀ z̄₁), 2 Im(z₀ z̄₁), |z₀|² - |z₁|²) / (|z₀|² + |z₁|²) ∈ S² ⊂ ℝ³`. -/
noncomputable def hopfToSphereTwoVec (v : EuclideanSpace ℂ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  let r := ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2
  WithLp.toLp 2 ![2 * (v 0 * star (v 1)).re / r,
                  2 * (v 0 * star (v 1)).im / r,
                  (‖v 0‖ ^ 2 - ‖v 1‖ ^ 2) / r]

private lemma hopfToSphereTwoVec_norm_sq {v : EuclideanSpace ℂ (Fin 2)} (hv : v ≠ 0) :
    ‖hopfToSphereTwoVec v‖ ^ 2 = 1 := by
  have hr_pos : 0 < ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
    have hnorm : 0 < ‖v‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv)
    rwa [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at hnorm
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  simp only [hopfToSphereTwoVec, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have hreim : (v 0 * star (v 1)).re ^ 2 + (v 0 * star (v 1)).im ^ 2 =
      ‖v 0‖ ^ 2 * ‖v 1‖ ^ 2 := by
    have h1 := Complex.normSq_apply (v 0 * star (v 1))
    rw [Complex.normSq_eq_norm_sq, norm_mul, norm_star, mul_pow] at h1
    linarith
  field_simp [hr_pos.ne']
  nlinarith

private lemma hopfToSphereTwoVec_smul (c : ℂ) (hc : c ≠ 0) (v : EuclideanSpace ℂ (Fin 2)) :
    hopfToSphereTwoVec (c • v) = hopfToSphereTwoVec v := by
  have hcn : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  have hmul : (c * v 0) * star (c * v 1) = (((‖c‖ ^ 2 : ℝ) : ℂ) * (v 0 * star (v 1))) := by
    rw [star_mul']
    have hcc : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    linear_combination (v 0 * star (v 1)) * hcc
  have hre : ((c * v 0) * star (c * v 1)).re = ‖c‖ ^ 2 * (v 0 * star (v 1)).re := by
    rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have him : ((c * v 0) * star (c * v 1)).im = ‖c‖ ^ 2 * (v 0 * star (v 1)).im := by
    rw [hmul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have hn0 : ‖(c • v) 0‖ ^ 2 = ‖c‖ ^ 2 * ‖v 0‖ ^ 2 := by
    simp only [PiLp.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  have hn1 : ‖(c • v) 1‖ ^ 2 = ‖c‖ ^ 2 * ‖v 1‖ ^ 2 := by
    simp only [PiLp.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  ext i
  fin_cases i
  · change 2 * ((c * v 0) * star (c * v 1)).re / (‖(c • v) 0‖ ^ 2 + ‖(c • v) 1‖ ^ 2) =
      2 * (v 0 * star (v 1)).re / (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2)
    rw [hre, hn0, hn1]
    calc 2 * (‖c‖ ^ 2 * (v 0 * star (v 1)).re) / (‖c‖ ^ 2 * ‖v 0‖ ^ 2 + ‖c‖ ^ 2 * ‖v 1‖ ^ 2)
        = (‖c‖ ^ 2 * (2 * (v 0 * star (v 1)).re)) / (‖c‖ ^ 2 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2)) := by ring
      _ = 2 * (v 0 * star (v 1)).re / (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := mul_div_mul_left _ _ hcn
  · change 2 * ((c * v 0) * star (c * v 1)).im / (‖(c • v) 0‖ ^ 2 + ‖(c • v) 1‖ ^ 2) =
      2 * (v 0 * star (v 1)).im / (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2)
    rw [him, hn0, hn1]
    calc 2 * (‖c‖ ^ 2 * (v 0 * star (v 1)).im) / (‖c‖ ^ 2 * ‖v 0‖ ^ 2 + ‖c‖ ^ 2 * ‖v 1‖ ^ 2)
        = (‖c‖ ^ 2 * (2 * (v 0 * star (v 1)).im)) / (‖c‖ ^ 2 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2)) := by ring
      _ = 2 * (v 0 * star (v 1)).im / (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := mul_div_mul_left _ _ hcn
  · change (‖(c • v) 0‖ ^ 2 - ‖(c • v) 1‖ ^ 2) / (‖(c • v) 0‖ ^ 2 + ‖(c • v) 1‖ ^ 2) =
      (‖v 0‖ ^ 2 - ‖v 1‖ ^ 2) / (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2)
    rw [hn0, hn1]
    calc (‖c‖ ^ 2 * ‖v 0‖ ^ 2 - ‖c‖ ^ 2 * ‖v 1‖ ^ 2) / (‖c‖ ^ 2 * ‖v 0‖ ^ 2 + ‖c‖ ^ 2 * ‖v 1‖ ^ 2)
        = (‖c‖ ^ 2 * (‖v 0‖ ^ 2 - ‖v 1‖ ^ 2)) / (‖c‖ ^ 2 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2)) := by ring
      _ = (‖v 0‖ ^ 2 - ‖v 1‖ ^ 2) / (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := mul_div_mul_left _ _ hcn

/-- The Hopf map `hopfToSphereTwoVec` is continuous on `ℂ² \ {0}`. -/
lemma hopfToSphereTwoVec_continuous :
    Continuous (fun v : {v : EuclideanSpace ℂ (Fin 2) // v ≠ 0} ↦ hopfToSphereTwoVec v.val) := by
  have hr_cont : Continuous (fun v : {v : EuclideanSpace ℂ (Fin 2) // v ≠ 0} ↦
      ‖v.val 0‖ ^ 2 + ‖v.val 1‖ ^ 2) :=
    ((continuous_norm.comp ((PiLp.continuous_apply 2 _ 0).comp continuous_subtypeVal)).pow 2).add
      ((continuous_norm.comp ((PiLp.continuous_apply 2 _ 1).comp continuous_subtypeVal)).pow 2)
  have hr_ne : ∀ v : {v : EuclideanSpace ℂ (Fin 2) // v ≠ 0}, ‖v.val 0‖ ^ 2 + ‖v.val 1‖ ^ 2 ≠
    0 := by
    intro v
    have hpos : 0 < ‖v.val‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr v.property)
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at hpos
    exact hpos.ne'
  have hprod_cont : Continuous (fun v : {v : EuclideanSpace ℂ (Fin 2) // v ≠ 0} ↦
      v.val 0 * star (v.val 1)) :=
    ((PiLp.continuous_apply 2 _ 0).comp continuous_subtypeVal).mul
      (continuous_star.comp ((PiLp.continuous_apply 2 _ 1).comp continuous_subtypeVal))
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact (continuous_const.mul (Complex.continuous_re.comp hprod_cont)).div hr_cont hr_ne
  · exact (continuous_const.mul (Complex.continuous_im.comp hprod_cont)).div hr_cont hr_ne
  · exact ((((continuous_norm.comp
      ((PiLp.continuous_apply 2 _ 0).comp continuous_subtypeVal)).pow 2).sub
      ((continuous_norm.comp ((PiLp.continuous_apply 2 _ 1).comp
        continuous_subtypeVal)).pow 2))).div hr_cont hr_ne

/-- Two nonzero vectors in `ℂ²` with the same Hopf image in `S²` represent the same point of
`ℂℙ¹`. -/
lemma hopfToSphereTwoVec_eq_imp_mk_eq {v₁ v₂ : EuclideanSpace ℂ (Fin 2)}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hvec : hopfToSphereTwoVec v₁ = hopfToSphereTwoVec v₂) :
    mk ℂ v₁ hv₁ = mk ℂ v₂ hv₂ := by
  have hr₁ : 0 < ‖v₁ 0‖ ^ 2 + ‖v₁ 1‖ ^ 2 := by
    have hpos : 0 < ‖v₁‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv₁)
    rwa [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at hpos
  have hr₂ : 0 < ‖v₂ 0‖ ^ 2 + ‖v₂ 1‖ ^ 2 := by
    have hpos : 0 < ‖v₂‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv₂)
    rwa [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at hpos
  have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) hvec
  have h1 := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1) hvec
  have h2 := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2) hvec
  simp only [hopfToSphereTwoVec, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  have hcross : ‖v₁ 0‖ ^ 2 * ‖v₂ 1‖ ^ 2 = ‖v₁ 1‖ ^ 2 * ‖v₂ 0‖ ^ 2 := by
    have h2' := (div_eq_div_iff hr₁.ne' hr₂.ne').mp h2
    linarith
  rw [mk_eq_mk_iff']
  by_cases hv₁1 : v₁ 1 = 0
  · have hv₁0 : v₁ 0 ≠ 0 := fun h00 ↦ hv₁ (by ext i; fin_cases i <;> assumption)
    have hv₂1 : v₂ 1 = 0 := by
      rw [hv₁1, norm_zero, zero_pow two_ne_zero, zero_mul] at hcross
      have hpos : 0 < ‖v₁ 0‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv₁0)
      have hz : ‖v₂ 1‖ ^ 2 = 0 := by nlinarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
    have hv₂0 : v₂ 0 ≠ 0 := fun h00 ↦ hv₂ (by ext i; fin_cases i <;> assumption)
    refine ⟨v₁ 0 / v₂ 0, ?_⟩
    ext i; fin_cases i
    · simp [div_mul_cancel₀ _ hv₂0]
    · simp [hv₁1, hv₂1]
  · have hv₂1 : v₂ 1 ≠ 0 := by
      intro h21
      rw [h21, norm_zero, zero_pow two_ne_zero, mul_zero] at hcross
      have hpos : 0 < ‖v₁ 1‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv₁1)
      have hv₂0 : v₂ 0 = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith : ‖v₂ 0‖ ^ 2 = 0))
      exact hv₂ (by ext i; fin_cases i <;> assumption)
    have hre_eq : (v₁ 0 * star (v₁ 1)).re / (‖v₁ 0‖ ^ 2 + ‖v₁ 1‖ ^ 2) =
        (v₂ 0 * star (v₂ 1)).re / (‖v₂ 0‖ ^ 2 + ‖v₂ 1‖ ^ 2) := by
      rw [mul_div_assoc, mul_div_assoc] at h0; linarith
    have him_eq : (v₁ 0 * star (v₁ 1)).im / (‖v₁ 0‖ ^ 2 + ‖v₁ 1‖ ^ 2) =
        (v₂ 0 * star (v₂ 1)).im / (‖v₂ 0‖ ^ 2 + ‖v₂ 1‖ ^ 2) := by
      rw [mul_div_assoc, mul_div_assoc] at h1; linarith
    have hratio : ‖v₁ 1‖ ^ 2 / (‖v₁ 0‖ ^ 2 + ‖v₁ 1‖ ^ 2) =
        ‖v₂ 1‖ ^ 2 / (‖v₂ 0‖ ^ 2 + ‖v₂ 1‖ ^ 2) := by
      rw [div_eq_div_iff hr₁.ne' hr₂.ne']
      linarith
    have hratio_pos : 0 < ‖v₁ 1‖ ^ 2 / (‖v₁ 0‖ ^ 2 + ‖v₁ 1‖ ^ 2) :=
      div_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv₁1)) hr₁
    have hquot_re : (v₁ 0 * star (v₁ 1)).re / ‖v₁ 1‖ ^ 2 =
        (v₂ 0 * star (v₂ 1)).re / ‖v₂ 1‖ ^ 2 := by
      have hA : (v₁ 0 * star (v₁ 1)).re / ‖v₁ 1‖ ^ 2 *
          (‖v₁ 1‖ ^ 2 / (‖v₁ 0‖ ^ 2 + ‖v₁ 1‖ ^ 2)) =
          (v₁ 0 * star (v₁ 1)).re / (‖v₁ 0‖ ^ 2 + ‖v₁ 1‖ ^ 2) := by
        field_simp [norm_ne_zero_iff.mpr hv₁1, hr₁.ne']
      have hB : (v₂ 0 * star (v₂ 1)).re / ‖v₂ 1‖ ^ 2 *
          (‖v₂ 1‖ ^ 2 / (‖v₂ 0‖ ^ 2 + ‖v₂ 1‖ ^ 2)) =
          (v₂ 0 * star (v₂ 1)).re / (‖v₂ 0‖ ^ 2 + ‖v₂ 1‖ ^ 2) := by
        field_simp [norm_ne_zero_iff.mpr hv₂1, hr₂.ne']
      rw [hratio] at hA
      exact mul_right_cancel₀ (hratio ▸ hratio_pos).ne' (by linarith)
    have hquot_im : (v₁ 0 * star (v₁ 1)).im / ‖v₁ 1‖ ^ 2 =
        (v₂ 0 * star (v₂ 1)).im / ‖v₂ 1‖ ^ 2 := by
      have hA : (v₁ 0 * star (v₁ 1)).im / ‖v₁ 1‖ ^ 2 *
          (‖v₁ 1‖ ^ 2 / (‖v₁ 0‖ ^ 2 + ‖v₁ 1‖ ^ 2)) =
          (v₁ 0 * star (v₁ 1)).im / (‖v₁ 0‖ ^ 2 + ‖v₁ 1‖ ^ 2) := by
        field_simp [norm_ne_zero_iff.mpr hv₁1, hr₁.ne']
      have hB : (v₂ 0 * star (v₂ 1)).im / ‖v₂ 1‖ ^ 2 *
          (‖v₂ 1‖ ^ 2 / (‖v₂ 0‖ ^ 2 + ‖v₂ 1‖ ^ 2)) =
          (v₂ 0 * star (v₂ 1)).im / (‖v₂ 0‖ ^ 2 + ‖v₂ 1‖ ^ 2) := by
        field_simp [norm_ne_zero_iff.mpr hv₂1, hr₂.ne']
      rw [hratio] at hA
      exact mul_right_cancel₀ (hratio ▸ hratio_pos).ne' (by linarith)
    have hdiv : v₁ 0 / v₁ 1 = v₂ 0 / v₂ 1 := by
      have hform : ∀ z w : ℂ, w ≠ 0 →
          z / w = (z * star w) / ((‖w‖ ^ 2 : ℝ) : ℂ) := fun z w hw ↦ by
        have hww : w * star w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hwn : ((‖w‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw))
        rw [div_eq_div_iff hw hwn, ← hww]; ring
      rw [hform _ _ hv₁1, hform _ _ hv₂1]
      apply Complex.ext
      · simp only [Complex.div_ofReal_re, hquot_re]
      · simp only [Complex.div_ofReal_im, hquot_im]
    refine ⟨v₁ 1 / v₂ 1, ?_⟩
    ext i; fin_cases i
    · simp only [PiLp.smul_apply, smul_eq_mul]
      calc v₁ 1 / v₂ 1 * v₂ 0 = v₁ 1 * (v₂ 0 / v₂ 1) := by ring
        _ = v₁ 1 * (v₁ 0 / v₁ 1) := by rw [hdiv]
        _ = v₁ 0 := mul_div_cancel₀ _ hv₁1
    · simp [div_mul_cancel₀ _ hv₂1]

/-- The Hopf map `hopfToSphereTwoVec` surjects onto the unit sphere `S² ⊂ ℝ³`. -/
lemma hopfToSphereTwoVec_surj (w : EuclideanSpace ℝ (Fin 3))
    (hw : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (v : EuclideanSpace ℂ (Fin 2)) (_ : v ≠ 0), hopfToSphereTwoVec v = w := by
  have hw_sq : (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 = 1 := by
    have h1 : ‖w‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp hw, one_pow]
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three] at h1
    simpa only [Real.norm_eq_abs, sq_abs] using h1
  by_cases hz : w 2 = 1
  · have hx0 : w 0 = 0 := by nlinarith
    have hy0 : w 1 = 0 := by nlinarith
    let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have hv : v ≠ 0 :=
      fun h ↦ one_ne_zero (congr_arg (fun u : EuclideanSpace ℂ (Fin 2) ↦ u 0) h)
    refine ⟨v, hv, ?_⟩
    ext i; fin_cases i
    · change (hopfToSphereTwoVec v) 0 = w 0; simp [hopfToSphereTwoVec, v, hx0]
    · change (hopfToSphereTwoVec v) 1 = w 1; simp [hopfToSphereTwoVec, v, hy0]
    · change (hopfToSphereTwoVec v) 2 = w 2; simp [hopfToSphereTwoVec, v, hz]
  · have hpos : 0 < 1 - w 2 := by
      have hle : w 2 ≤ 1 := by nlinarith
      exact sub_pos.mpr (lt_of_le_of_ne hle hz)
    let v : EuclideanSpace ℂ (Fin 2) :=
      WithLp.toLp 2 ![⟨w 0, w 1⟩, ((1 - w 2 : ℝ) : ℂ)]
    have hv : v ≠ 0 := fun h ↦ by
      have h1 : ((1 - w 2 : ℝ) : ℂ) = 0 := by
        simpa [v] using congr_arg (fun u : EuclideanSpace ℂ (Fin 2) ↦ u 1) h
      exact hpos.ne' (Complex.ofReal_eq_zero.mp h1)
    have hnv0 : ‖v 0‖ ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 := by
      simp only [v, Matrix.cons_val_zero, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    have hnv1 : ‖v 1‖ ^ 2 = (1 - w 2) ^ 2 := by
      simp only [v, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hr : ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 = 2 * (1 - w 2) := by
      rw [hnv0, hnv1]; nlinarith
    refine ⟨v, hv, ?_⟩
    ext i; fin_cases i
    · change 2 * (v 0 * star (v 1)).re / (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) = w 0
      rw [hr]
      have hre : (v 0 * star (v 1)).re = w 0 * (1 - w 2) := by simp [v]
      rw [hre]
      field_simp [hpos.ne']
    · change 2 * (v 0 * star (v 1)).im / (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) = w 1
      rw [hr]
      have him : (v 0 * star (v 1)).im = w 1 * (1 - w 2) := by simp [v]
      rw [him]
      field_simp [hpos.ne']
    · change (‖v 0‖ ^ 2 - ‖v 1‖ ^ 2) / (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) = w 2
      rw [hr, hnv0, hnv1]
      field_simp [hpos.ne']
      nlinarith

/-- Explicit Hopf homeomorphism `ℂℙ¹ ≃ₜ S²` between `ℙ ℂ (EuclideanSpace ℂ (Fin 2))` and the unit
sphere in `ℝ³`. -/
noncomputable def cp1HomeomorphSphereTwo :
    ℙ ℂ (EuclideanSpace ℂ (Fin 2)) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  let f : ℙ ℂ (EuclideanSpace ℂ (Fin 2)) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    Quotient.lift
      (fun v : {v : EuclideanSpace ℂ (Fin 2) // v ≠ 0} ↦
        ⟨hopfToSphereTwoVec v.val, by
          rw [mem_sphere_zero_iff_norm, ← sq_eq_one_iff.mp (hopfToSphereTwoVec_norm_sq v.property)
            |>.resolve_right (by linarith [norm_nonneg (hopfToSphereTwoVec v.val)])]⟩)
      (by
        rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ ⟨c, hc⟩
        apply Subtype.ext
        dsimp only
        have hv₁_eq : v₁ = (c : ℂ) • v₂ := hc.symm
        rw [hv₁_eq, hopfToSphereTwoVec_smul (c : ℂ) c.ne_zero v₂])
  have hf_cont : Continuous f := by
    rw [Projectivization.continuous_iff]
    exact hopfToSphereTwoVec_continuous.subtype_mk _
  have hf_bij : Function.Bijective f := by
    constructor
    · intro p₁ p₂ h
      induction p₁ using Projectivization.ind with | h v₁ hv₁ =>
      induction p₂ using Projectivization.ind with | h v₂ hv₂ =>
      exact hopfToSphereTwoVec_eq_imp_mk_eq hv₁ hv₂ (congr_arg Subtype.val h)
    · rintro ⟨w, hw⟩
      obtain ⟨v, hv, hvw⟩ := hopfToSphereTwoVec_surj w hw
      exact ⟨mk ℂ v hv, Subtype.ext hvw⟩
  exact hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij)

/-- Forward formula for `cp1HomeomorphSphereTwo`: sends `[v]` to the Hopf vector
`hopfToSphereTwoVec v` on `S²`. -/
@[simp]
theorem cp1HomeomorphSphereTwo_apply (v : EuclideanSpace ℂ (Fin 2)) (hv : v ≠ 0) :
    (cp1HomeomorphSphereTwo (mk ℂ v hv) : EuclideanSpace ℝ (Fin 3)) = hopfToSphereTwoVec v := rfl

/-- Inverse formula for `cp1HomeomorphSphereTwo` at the north pole `(0, 0, 1) ∈ S²`: maps to
`[1 : 0]`. -/
theorem cp1HomeomorphSphereTwo_symm_northPole
    (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hz : w.val 2 = 1) :
    cp1HomeomorphSphereTwo.symm w =
      mk ℂ (WithLp.toLp 2 ![1, 0])
        (fun h ↦ one_ne_zero (congr_arg (fun u : EuclideanSpace ℂ (Fin 2) ↦ u 0) h)) := by
  apply cp1HomeomorphSphereTwo.injective
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  rw [cp1HomeomorphSphereTwo_apply]
  have hw_sq : (w.val 0) ^ 2 + (w.val 1) ^ 2 + (w.val 2) ^ 2 = 1 := by
    have h1 : ‖w.val‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp w.property, one_pow]
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three] at h1
    simpa only [Real.norm_eq_abs, sq_abs] using h1
  have hx0 : w.val 0 = 0 := by nlinarith
  have hy0 : w.val 1 = 0 := by nlinarith
  ext i; fin_cases i <;> simp [hopfToSphereTwoVec, hx0, hy0, hz]

/-- Inverse formula for `cp1HomeomorphSphereTwo` away from the north pole (`w₂ ≠ 1`): maps `w` to
`[w₀ + i w₁ : 1 - w₂]`. -/
theorem cp1HomeomorphSphereTwo_symm_of_ne_one
    (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hz : w.val 2 ≠ 1) :
    cp1HomeomorphSphereTwo.symm w =
      mk ℂ (WithLp.toLp 2 ![⟨w.val 0, w.val 1⟩, ((1 - w.val 2 : ℝ) : ℂ)]) (fun h ↦ by
        have h1 : ((1 - w.val 2 : ℝ) : ℂ) = 0 := by
          simpa using congr_arg (fun u : EuclideanSpace ℂ (Fin 2) ↦ u 1) h
        exact hz (sub_eq_zero.mp (Complex.ofReal_eq_zero.mp h1)).symm) := by
  apply cp1HomeomorphSphereTwo.injective
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  rw [cp1HomeomorphSphereTwo_apply]
  have hw_sq : (w.val 0) ^ 2 + (w.val 1) ^ 2 + (w.val 2) ^ 2 = 1 := by
    have h1 : ‖w.val‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp w.property, one_pow]
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three] at h1
    simpa only [Real.norm_eq_abs, sq_abs] using h1
  have hpos : 0 < 1 - w.val 2 := sub_pos.mpr (lt_of_le_of_ne (by nlinarith) hz)
  let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![⟨w.val 0, w.val 1⟩, ((1 - w.val 2 : ℝ) : ℂ)]
  have hnv0 : ‖v 0‖ ^ 2 = (w.val 0) ^ 2 + (w.val 1) ^ 2 := by
    simp only [v, Matrix.cons_val_zero, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hnv1 : ‖v 1‖ ^ 2 = (1 - w.val 2) ^ 2 := by
    simp only [v, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hr : ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 = 2 * (1 - w.val 2) := by rw [hnv0, hnv1]; nlinarith
  symm
  ext i; fin_cases i
  · change 2 * (v 0 * star (v 1)).re / (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) = w.val 0
    rw [hr, show (v 0 * star (v 1)).re = w.val 0 * (1 - w.val 2) by simp [v]]
    field_simp [hpos.ne']
  · change 2 * (v 0 * star (v 1)).im / (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) = w.val 1
    rw [hr, show (v 0 * star (v 1)).im = w.val 1 * (1 - w.val 2) by simp [v]]
    field_simp [hpos.ne']
  · change (‖v 0‖ ^ 2 - ‖v 1‖ ^ 2) / (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) = w.val 2
    rw [hr, hnv0, hnv1]; field_simp [hpos.ne']; nlinarith

/-- Fundamental topological and differential-geometric properties of complex projective space
(Goldman):
1. For every `d : ℕ`, `ℙ ℂ (EuclideanSpace ℂ (Fin (d + 1)))` is homeomorphic to the circle
   quotient `S^{2d+1} / S¹ = TauCeti.ComplexProjectiveSpace d`.
2. `ℂℙ¹ = ℙ ℂ (EuclideanSpace ℂ (Fin 2))` is homeomorphic to the 2-sphere `S²`.
3. For every `d : ℕ`, `ℙ ℂ (EuclideanSpace ℂ (Fin (d + 1)))` is simply connected, and the
   homeomorphic sphere quotient `TauCeti.ComplexProjectiveSpace d` carries the canonical analytic
   complex manifold structure `IsManifold 𝓘(ℂ, Fin d → ℂ) ω` together with its canonical real
   orientation `TauCeti.complexManifoldOrientation`. -/
theorem complexProjectiveSpace_quotient_and_properties :
    (∀ d : ℕ,
      Nonempty (ℙ ℂ (EuclideanSpace ℂ (Fin (d + 1))) ≃ₜ TauCeti.ComplexProjectiveSpace d)) ∧
    Nonempty (ℙ ℂ (EuclideanSpace ℂ (Fin 2)) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
    (∀ d : ℕ,
      SimplyConnectedSpace (ℙ ℂ (EuclideanSpace ℂ (Fin (d + 1)))) ∧
      IsManifold 𝓘(ℂ, Fin d → ℂ) ω (TauCeti.ComplexProjectiveSpace d) ∧
      Nonempty (TauCeti.Manifold.Orientation 𝓘(ℝ, Fin d → ℂ) (TauCeti.ComplexProjectiveSpace d)
        (Fin (2 * Module.finrank ℂ (Fin d → ℂ))))) :=
  ⟨fun d ↦ ⟨homeomorphComplexProjectiveSpace d⟩,
   ⟨cp1HomeomorphSphereTwo⟩,
   fun d ↦ ⟨simplyConnectedSpace_complex d,
     inferInstance,
     ⟨TauCeti.complexManifoldOrientation (Fin d → ℂ) (TauCeti.ComplexProjectiveSpace d)⟩⟩⟩

end ComplexProjectiveSpace

end Projectivization
