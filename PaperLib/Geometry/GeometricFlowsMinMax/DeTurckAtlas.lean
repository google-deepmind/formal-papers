module

public import PaperLib.Geometry.GeometricFlowsMinMax.DeTurckField
public import PaperLib.Geometry.GeometricFlowsMinMax.ParabolicJets
public import PaperLib.Geometry.GeometricFlowsMinMax.ParabolicPullback
public import PaperLib.Geometry.GeometricFlowsMinMax.ParabolicSlab
public import Mathlib.Geometry.Manifold.PartitionOfUnity
import PaperLib.Analysis.ParabolicEllipticSchauder.Stationary

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Finite Smooth Atlas and Global Parabolic Tensor Banach Spaces for Ricci–DeTurck Flow

This module constructs a finite smooth atlas with a subordinate smooth partition of unity,
three nested families of smooth compactly supported chart cutoffs (`ψ ≺ χ ≺ ζ`), smooth
compactly supported global extensions `ΦExt` of the chart transitions, and globally elliptic
principal coefficients `a₀` on a compact boundaryless smooth Riemannian manifold `(M, g₀)`.
-/

public noncomputable section

open Bundle CovariantDerivative Set Filter Topology Module TauCeti ParabolicSpaceTime
open scoped NNReal ENNReal BoundedContinuousFunction ContDiff Manifold Matrix

namespace TauCeti.Manifold

/-! ### 1. Fixed Hölder Exponent and Smooth Multiplication on `ParabolicC2HolderSpace` -/

/-- Fixed parabolic Hölder exponent `α = 1 / 2 ∈ (0, 1)` used for short-time
Ricci–DeTurck flow. -/
def dtAlpha : ℝ≥0 := ⟨1 / 2, by norm_num⟩

theorem dtAlpha_pos : (0 : ℝ≥0) < dtAlpha := by
  change (0 : ℝ) < 1 / 2; norm_num

theorem dtAlpha_lt_one : dtAlpha < 1 := by
  change (1 / 2 : ℝ) < 1; norm_num

theorem dtAlpha_le_one : dtAlpha ≤ 1 := dtAlpha_lt_one.le

/-- Continuous linear multiplication on `ParabolicC2HolderSpace` by a smooth compactly supported
spatial function `χ : E → ℝ`. -/
def mulSmoothC2L {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ≥0} (hα : α ≤ 1) {a b : ℝ} {hab : a < b}
    {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hsupp : HasCompactSupport χ) :
    ParabolicC2HolderSpace α E ℝ hab →L[ℝ] ParabolicC2HolderSpace α E ℝ hab :=
  (ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ hα
    (ParabolicC2HolderSpace.ofCompactSupportSmooth hα hχ hsupp)

@[simp]
theorem mulSmoothC2L_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ≥0} (hα : α ≤ 1) {a b : ℝ} {hab : a < b}
    {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hsupp : HasCompactSupport χ)
    (u : ParabolicC2HolderSpace α E ℝ hab) (p : slab (E := E) a b) :
    mulSmoothC2L (hab := hab) hα hχ hsupp u p = χ (p : ParabolicSpaceTime E).space * u p := by
  simp [mulSmoothC2L]

theorem mulSmoothC2L_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ≥0} (hα : α ≤ 1) {a b : ℝ} {hab : a < b}
    {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hsupp : HasCompactSupport χ)
    (u : ParabolicC2HolderSpace α E ℝ hab) :
    mulSmoothC2L (hab := hab) hα hχ hsupp u =
      (ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ hα
        (ParabolicC2HolderSpace.ofCompactSupportSmooth hα hχ hsupp) u := by
  rfl

/-- Slab-independent operator-norm bound for `mulSmoothC2L`. -/
theorem exists_norm_mulSmoothC2L_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ≥0} (hα : α ≤ 1) {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hsupp : HasCompactSupport χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b : ℝ} (hab : a < b),
      ‖mulSmoothC2L (α := α) (hab := hab) hα hχ hsupp‖ ≤ C := by
  have hχ3 : ContDiff ℝ 3 χ := hχ.of_le (by simp)
  have hd1' : ContDiff ℝ 2 (fderiv ℝ χ) := hχ3.fderiv_right (m := 2) (by norm_num)
  have hd1 : ContDiff ℝ 1 (fderiv ℝ χ) := hd1'.of_le (by norm_num)
  have hd2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ χ)) := hd1'.fderiv_right (m := 1) (by norm_num)
  let h0 := HolderSpace.ofCompactSupportContDiff hα (hχ3.of_le (by norm_num)) hsupp
  let h1 := HolderSpace.ofCompactSupportContDiff hα hd1 (hsupp.fderiv ℝ)
  let h2 := HolderSpace.ofCompactSupportContDiff hα hd2 ((hsupp.fderiv ℝ).fderiv ℝ)
  let C : ℝ := 1200 * ‖ContinuousLinearMap.mul ℝ ℝ‖ * (‖h0‖ + ‖h1‖ + ‖h2‖)
  refine ⟨C, by positivity, fun {a b} hab ↦ ?_⟩
  let u := ParabolicC2HolderSpace.ofCompactSupportSmooth (hab := hab) hα hχ hsupp
  have hu_val : ParabolicC2HolderSpace.valueL u =
      (HolderSpace.compSlabSpaceL (a := a) (b := b) h0).toBoundedContinuousFunction := by
    ext p
    simp [u, h0, HolderSpace.toBoundedContinuousFunction_apply]
  have hu_fd : ParabolicC2HolderSpace.spatialFDerivL u =
      (HolderSpace.compSlabSpaceL (a := a) (b := b) h1).toBoundedContinuousFunction := by
    ext p
    obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
    have hf : (fun y ↦ u (slabMk y t)) = χ := funext fun y ↦ by
      simp [u]
    have hd := u.hasSpatialFDerivAt t x
    rw [hf] at hd
    rw [← hd.fderiv]
    simp [h1, HolderSpace.toBoundedContinuousFunction_apply]
  have hu_sd : ParabolicC2HolderSpace.spatialSecondFDerivL u =
      HolderSpace.compSlabSpaceL (a := a) (b := b) h2 := by
    ext p
    obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
    have hf : (fun y ↦ ParabolicC2HolderSpace.spatialFDerivL u (slabMk y t)) = fderiv ℝ χ := by
      funext y
      rw [hu_fd]
      simp [h1, HolderSpace.toBoundedContinuousFunction_apply]
    have hd := u.hasSpatialSecondFDerivAt t x
    rw [hf] at hd
    rw [← hd.fderiv]
    simp [h2]
  have hu_td : ParabolicC2HolderSpace.timeDerivL u = 0 := by
    ext p
    obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
    have hf : ParabolicC2HolderSpace.timeExtension hab.le u x = fun _ ↦ χ x := by
      funext τ
      simp [ParabolicC2HolderSpace.timeExtension_def, u]
    have hd := u.hasTimeDerivWithinAt x t
    rw [hf] at hd
    exact (hd.derivWithin (uniqueDiffOn_Icc hab _ t.property)).symm.trans
      ((hasDerivWithinAt_const (t : ℝ) (Icc a b) (χ x)).derivWithin
        (uniqueDiffOn_Icc hab _ t.property))
  have hnorm_chi : ‖u‖ ≤ ‖h0‖ + ‖h1‖ + ‖h2‖ := by
    have h0_td :
        ‖(0 : HolderSpace α (slab (E := E) a b) ℝ).toBoundedContinuousFunction‖ +
          (nnHolderNorm α
            (0 : HolderSpace α (slab (E := E) a b) ℝ).toBoundedContinuousFunction :
              ℝ) = 0 := by
      rw [← HolderSpace.norm_def, norm_zero]
    have h2_eq :
        ‖(HolderSpace.compSlabSpaceL (a := a) (b := b) h2).toBoundedContinuousFunction‖ +
          (nnHolderNorm α
            (HolderSpace.compSlabSpaceL (a := a) (b := b) h2).toBoundedContinuousFunction : ℝ) =
          ‖HolderSpace.compSlabSpaceL (a := a) (b := b) h2‖ :=
      (HolderSpace.norm_def _).symm
    rw [ParabolicC2HolderSpace.norm_def, hu_val, hu_fd, hu_sd, hu_td, h0_td, h2_eq, add_zero]
    have h0_le :
        ‖(HolderSpace.compSlabSpaceL (a := a) (b := b) h0).toBoundedContinuousFunction‖ ≤
        ‖h0‖ :=
      (HolderSpace.norm_toBoundedContinuousFunction_le _).trans
        (HolderSpace.norm_compSlabSpaceL_apply_le_stationary h0)
    have h1_le :
        ‖(HolderSpace.compSlabSpaceL (a := a) (b := b) h1).toBoundedContinuousFunction‖ ≤
        ‖h1‖ :=
      (HolderSpace.norm_toBoundedContinuousFunction_le _).trans
        (HolderSpace.norm_compSlabSpaceL_apply_le_stationary h1)
    have h2_le : ‖HolderSpace.compSlabSpaceL (a := a) (b := b) h2‖ ≤ ‖h2‖ :=
      HolderSpace.norm_compSlabSpaceL_apply_le_stationary h2
    linarith
  have hB := (ContinuousLinearMap.mul ℝ ℝ).norm_compParabolicC2Holder₂_le
    (E := E) (hab := hab) hα
  let B := (ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ (E := E) (hab := hab) hα
  have h1 : ‖mulSmoothC2L (α := α) (hab := hab) hα hχ hsupp‖ ≤ ‖B‖ * ‖u‖ :=
    B.le_opNorm u
  calc ‖mulSmoothC2L (α := α) (hab := hab) hα hχ hsupp‖
      ≤ ‖B‖ * ‖u‖ := h1
    _ ≤ 1200 * ‖ContinuousLinearMap.mul ℝ ℝ‖ * ‖u‖ :=
        mul_le_mul_of_nonneg_right hB (norm_nonneg u)
    _ ≤ C := mul_le_mul_of_nonneg_left hnorm_chi (by positivity)

/-! ### 2. `DeTurckAtlas` Structure and Existence -/

/-- Finite smooth atlas data on a compact boundaryless smooth Riemannian manifold `(M, g₀)` with
a subordinate smooth partition of unity `ρ`, three nested smooth compactly supported chart cutoff
families `ψ ≺ χ ≺ ζ`, and smooth compactly supported extensions `ΦExt` of transitions. -/
structure DeTurckAtlas {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
    [IsManifold I ∞ M]
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) where
  /-- Dimension of the model space `E`. -/
  n : ℕ
  hn : n = finrank ℝ E
  /-- Finite basis of `E`. -/
  b : Basis (Fin n) ℝ E
  /-- Continuous linear equivalence from `E` to `EuclideanSpace ℝ (Fin n)`. -/
  eE : E ≃L[ℝ] EuclideanSpace ℝ (Fin n)
  eE_basis : ∀ i : Fin n, eE (b i) = EuclideanSpace.single i 1
  /-- Number of charts in the finite atlas. -/
  N : ℕ
  /-- Basepoints of the charts in the atlas. -/
  pts : Fin N → M
  hcov : (univ : Set M) ⊆ ⋃ r : Fin N, (extChartAt I (pts r)).source
  /-- Smooth partition of unity subordinate to the atlas. -/
  ρ : SmoothPartitionOfUnity (Fin N) I M univ
  hρ_sub : ρ.IsSubordinate fun r ↦ (extChartAt I (pts r)).source
  /-- Inner smooth compactly supported chart cutoffs (`ψ = 1` near `φ(tsupport ρ)`). -/
  ψ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Middle smooth compactly supported chart cutoffs (`χ = 1` near `tsupport ψ`). -/
  χ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Outer smooth compactly supported chart cutoffs (`ζ = 1` near `tsupport χ`). -/
  ζ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ
  hψ_cd : ∀ r, ContDiff ℝ ∞ (ψ r)
  hψ_rng : ∀ r, range (ψ r) ⊆ Icc 0 1
  hψ_one : ∀ r, (eE ∘ extChartAt I (pts r)) '' tsupport (ρ r) ⊆ interior (ψ r ⁻¹' {1})
  hψ_supp : ∀ r, HasCompactSupport (ψ r)
  hψ_sub : ∀ r, tsupport (ψ r) ⊆ eE.symm ⁻¹' (extChartAt I (pts r)).target
  hχ_cd : ∀ r, ContDiff ℝ ∞ (χ r)
  hχ_rng : ∀ r, range (χ r) ⊆ Icc 0 1
  hχ_one : ∀ r, tsupport (ψ r) ⊆ interior (χ r ⁻¹' {1})
  hχ_supp : ∀ r, HasCompactSupport (χ r)
  hχ_sub : ∀ r, tsupport (χ r) ⊆ eE.symm ⁻¹' (extChartAt I (pts r)).target
  hζ_cd : ∀ r, ContDiff ℝ ∞ (ζ r)
  hζ_rng : ∀ r, range (ζ r) ⊆ Icc 0 1
  hζ_one : ∀ r, tsupport (χ r) ⊆ interior (ζ r ⁻¹' {1})
  hζ_supp : ∀ r, HasCompactSupport (ζ r)
  hζ_sub : ∀ r, tsupport (ζ r) ⊆ eE.symm ⁻¹' (extChartAt I (pts r)).target
  /-- Smooth compactly supported global extensions of chart transition maps. -/
  ΦExt : Fin N → Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  hΦ_cd : ∀ r s, ContDiff ℝ ∞ (ΦExt r s)
  hΦ_supp : ∀ r s, HasCompactSupport (ΦExt r s)
  hΦ_ev : ∀ r s, ∀ z ∈ (eE ∘ extChartAt I (pts s)) ''
      ((((extChartAt I (pts s)).symm ∘ eE.symm) '' tsupport (ζ s)) ∩ tsupport (ρ r)),
    ΦExt r s =ᶠ[𝓝 z]
      (eE ∘ extChartAt I (pts r) ∘ (extChartAt I (pts s)).symm ∘ eE.symm)

section Atlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M]
  [IsManifold I ∞ M]

namespace DeTurckAtlas

variable {g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
  (A : DeTurckAtlas I M g₀)

/-- Open domain of chart `r` in `M`. -/
def U (r : Fin A.N) : Set M := (extChartAt I (A.pts r)).source

/-- Open target of chart `r` in `EuclideanSpace ℝ (Fin A.n)`. -/
def V (r : Fin A.N) : Set (EuclideanSpace ℝ (Fin A.n)) :=
  A.eE.symm ⁻¹' (extChartAt I (A.pts r)).target

/-- Coordinate map `M → EuclideanSpace ℝ (Fin A.n)` of chart `r`. -/
def φ (r : Fin A.N) (y : M) : EuclideanSpace ℝ (Fin A.n) := A.eE (extChartAt I (A.pts r) y)

/-- Inverse coordinate map `EuclideanSpace ℝ (Fin A.n) → M` of chart `r`. -/
def φInv (r : Fin A.N) (z : EuclideanSpace ℝ (Fin A.n)) : M :=
  (extChartAt I (A.pts r)).symm (A.eE.symm z)

/-- Open overlap domain in chart `s` of points also lying in chart `r`. -/
def W (s r : Fin A.N) : Set (EuclideanSpace ℝ (Fin A.n)) := A.V s ∩ A.φInv s ⁻¹' A.U r

/-- Chart transition map `φ r ∘ φInv s` from chart `s` to chart `r`. -/
def Φ (r s : Fin A.N) (z : EuclideanSpace ℝ (Fin A.n)) : EuclideanSpace ℝ (Fin A.n) :=
  A.φ r (A.φInv s z)

/-- Compact support of `ρ r` in chart `r` coordinates. -/
def K₀ (r : Fin A.N) : Set (EuclideanSpace ℝ (Fin A.n)) := A.φ r '' tsupport (A.ρ r)

/-- Compact overlap set `K_{s,r} ⊆ W s r` carrying the weight `ω s r`. -/
def Kov (s r : Fin A.N) : Set (EuclideanSpace ℝ (Fin A.n)) :=
  A.φ s '' ((A.φInv s '' tsupport (A.ζ s)) ∩ tsupport (A.ρ r))

/-- Tangent bundle trivialization at `A.pts r`. -/
abbrev triv (r : Fin A.N) := trivializationAt E (TangentSpace I) (A.pts r)

/-- Coordinate frame vector `i` of chart `r` at `y : M`. -/
def frame (r : Fin A.N) (i : Fin A.n) (y : M) : TangentSpace I y :=
  (A.triv r).localFrame A.b i y

/-- Jacobian `(J r s z)_{a, j} = ∂ (Φ r s)_a / ∂ z_j (z)` of the transition `s → r`. -/
def J (r s : Fin A.N) (z : EuclideanSpace ℝ (Fin A.n)) (a j : Fin A.n) : ℝ :=
  (fderiv ℝ (A.Φ r s) z (EuclideanSpace.single j 1)) a

/-- Background metric matrix `G₀` in chart `r` coordinates. -/
def G₀ (r : Fin A.N) (z : EuclideanSpace ℝ (Fin A.n)) (a c : Fin A.n) : ℝ :=
  g₀.toNondegenerateMetric.chartMetric (A.pts r) (A.eE.symm z) (A.b a) (A.b c)

/-- Background metric matrix `G₀` as a `Matrix`. -/
def G₀Mat (r : Fin A.N) (z : EuclideanSpace ℝ (Fin A.n)) : Matrix (Fin A.n) (Fin A.n) ℝ :=
  Matrix.of (A.G₀ r z)

/-- Smooth compactly supported partition weight `partWgt s r z = ζ_s(z) ρ_r(φ_s⁻¹ z)`. -/
def partWgt (s r : Fin A.N) (z : EuclideanSpace ℝ (Fin A.n)) : ℝ :=
  (A.V s).indicator (fun z' ↦ A.ζ s z' * A.ρ r (A.φInv s z')) z

/-- Global smooth compactly supported tensor transition weight `partWgt_{sr} J_{aj} J_{ck}`. -/
def weight (s r : Fin A.N) (a c j k : Fin A.n) (z : EuclideanSpace ℝ (Fin A.n)) : ℝ :=
  (A.W s r).indicator (fun z' ↦ A.partWgt s r z' * A.J r s z' a j * A.J r s z' c k) z

/-- Globally elliptic principal coefficients
`a0 r p q z = ζ_r(z) (G₀^{(r)})⁻¹_{pq} + (1 - ζ_r) δ`. -/
def a0 (r : Fin A.N) (p q : Fin A.n) (z : EuclideanSpace ℝ (Fin A.n)) : ℝ :=
  (A.V r).indicator (fun z' ↦ A.ζ r z' * (A.G₀Mat r z')⁻¹ p q) z +
    (1 - A.ζ r z) * (if p = q then 1 else 0)

theorem mem_U_iff {r : Fin A.N} {y : M} : y ∈ A.U r ↔ y ∈ (extChartAt I (A.pts r)).source :=
  Iff.rfl

theorem mem_V_iff {r : Fin A.N} {z : EuclideanSpace ℝ (Fin A.n)} :
    z ∈ A.V r ↔ A.eE.symm z ∈ (extChartAt I (A.pts r)).target := Iff.rfl

theorem mem_W_iff {s r : Fin A.N} {z : EuclideanSpace ℝ (Fin A.n)} :
    z ∈ A.W s r ↔ z ∈ A.V s ∧ A.φInv s z ∈ A.U r := Iff.rfl

theorem mem_K₀_iff {r : Fin A.N} {z : EuclideanSpace ℝ (Fin A.n)} :
    z ∈ A.K₀ r ↔ z ∈ A.φ r '' tsupport (A.ρ r) := Iff.rfl

theorem mem_V_of_mem_tsupport_χ {r : Fin A.N} {z : EuclideanSpace ℝ (Fin A.n)}
    (hz : z ∈ tsupport (A.χ r)) : z ∈ A.V r := A.hχ_sub r hz

theorem mem_V_of_mem_tsupport_ζ {r : Fin A.N} {z : EuclideanSpace ℝ (Fin A.n)}
    (hz : z ∈ tsupport (A.ζ r)) : z ∈ A.V r := A.hζ_sub r hz

theorem mem_U_of_mem_tsupport_ρ {r : Fin A.N} {y : M} (hy : y ∈ tsupport (A.ρ r)) :
    y ∈ A.U r := A.hρ_sub r hy

theorem φ_mem_K₀_of_mem_tsupport_ρ {r : Fin A.N} {y : M} (hy : y ∈ tsupport (A.ρ r)) :
    A.φ r y ∈ A.K₀ r := ⟨y, hy, rfl⟩

theorem mem_Kov_iff {s r : Fin A.N} {z : EuclideanSpace ℝ (Fin A.n)} :
    z ∈ A.Kov s r ↔ z ∈ A.φ s '' ((A.φInv s '' tsupport (A.ζ s)) ∩ tsupport (A.ρ r)) :=
  Iff.rfl

theorem ΦExt_eventuallyEq_of_mem_Kov {r s : Fin A.N} {z : EuclideanSpace ℝ (Fin A.n)}
    (hz : z ∈ A.Kov s r) : A.ΦExt r s =ᶠ[𝓝 z] A.Φ r s := A.hΦ_ev r s z hz

theorem partWgt_def (s r : Fin A.N) (z : EuclideanSpace ℝ (Fin A.n)) :
    A.partWgt s r z = (A.V s).indicator (fun w ↦ A.ζ s w * A.ρ r (A.φInv s w)) z := by rfl

theorem weight_def (s r : Fin A.N) (a c j k : Fin A.n) (z : EuclideanSpace ℝ (Fin A.n)) :
    A.weight s r a c j k z =
      (A.W s r).indicator (fun w ↦ A.partWgt s r w * A.J r s w a j * A.J r s w c k) z := by rfl

theorem φ_def (r : Fin A.N) (y : M) : A.φ r y = A.eE (extChartAt I (A.pts r) y) := by rfl

theorem φInv_def (r : Fin A.N) (z : EuclideanSpace ℝ (Fin A.n)) :
    A.φInv r z = (extChartAt I (A.pts r)).symm (A.eE.symm z) := by rfl

theorem Φ_def (r s : Fin A.N) (z : EuclideanSpace ℝ (Fin A.n)) :
    A.Φ r s z = A.φ r (A.φInv s z) := by rfl

theorem frame_def (r : Fin A.N) (i : Fin A.n) (y : M) :
    A.frame r i y = (A.triv r).localFrame A.b i y := by rfl

theorem J_def (r s : Fin A.N) (z : EuclideanSpace ℝ (Fin A.n)) (a j : Fin A.n) :
    A.J r s z a j = (fderiv ℝ (A.Φ r s) z (EuclideanSpace.single j 1)) a := by rfl

theorem G₀_def (r : Fin A.N) (z : EuclideanSpace ℝ (Fin A.n)) (a c : Fin A.n) :
    A.G₀ r z a c =
      g₀.toNondegenerateMetric.chartMetric (A.pts r) (A.eE.symm z) (A.b a) (A.b c) := by rfl

@[simp]
theorem G₀Mat_apply (r : Fin A.N) (z : EuclideanSpace ℝ (Fin A.n)) (a c : Fin A.n) :
    A.G₀Mat r z a c = A.G₀ r z a c := by rfl

theorem a0_eq_G₀Inv_of_ζ_eq_one {r : Fin A.N} {z : EuclideanSpace ℝ (Fin A.n)}
    (hz : z ∈ A.V r) (hζ : A.ζ r z = 1) (p q : Fin A.n) :
    A.a0 r p q z = (A.G₀Mat r z)⁻¹ p q := by
  simp [a0, Set.indicator_of_mem hz, hζ]

theorem eE_symm_single (i : Fin A.n) : A.eE.symm (EuclideanSpace.single i 1) = A.b i := by
  rw [← A.eE_basis i, ContinuousLinearEquiv.symm_apply_apply]

theorem isOpen_U (r : Fin A.N) : IsOpen (A.U r) := isOpen_extChartAt_source (A.pts r)

theorem isOpen_V (r : Fin A.N) : IsOpen (A.V r) :=
  (isOpen_extChartAt_target (A.pts r)).preimage A.eE.symm.continuous

theorem φ_mem_V {r : Fin A.N} {y : M} (hy : y ∈ A.U r) : A.φ r y ∈ A.V r := by
  change A.eE.symm (A.eE (extChartAt I (A.pts r) y)) ∈ (extChartAt I (A.pts r)).target
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact (extChartAt I (A.pts r)).map_source hy

theorem φInv_mem_U {r : Fin A.N} {z : EuclideanSpace ℝ (Fin A.n)} (hz : z ∈ A.V r) :
    A.φInv r z ∈ A.U r :=
  (extChartAt I (A.pts r)).map_target hz

theorem φInv_φ {r : Fin A.N} {y : M} (hy : y ∈ A.U r) : A.φInv r (A.φ r y) = y := by
  simp only [φInv, φ, ContinuousLinearEquiv.symm_apply_apply]
  exact (extChartAt I (A.pts r)).left_inv hy

theorem φ_φInv {r : Fin A.N} {z : EuclideanSpace ℝ (Fin A.n)} (hz : z ∈ A.V r) :
    A.φ r (A.φInv r z) = z := by
  simp only [φ, φInv]
  rw [(extChartAt I (A.pts r)).right_inv hz, ContinuousLinearEquiv.apply_symm_apply]

theorem continuousOn_φ (r : Fin A.N) : ContinuousOn (A.φ r) (A.U r) :=
  A.eE.continuous.comp_continuousOn (continuousOn_extChartAt (A.pts r))

theorem continuousOn_φInv (r : Fin A.N) : ContinuousOn (A.φInv r) (A.V r) :=
  (continuousOn_extChartAt_symm (A.pts r)).comp A.eE.symm.continuous.continuousOn
    (fun _ hz ↦ hz)

theorem isOpen_W (s r : Fin A.N) : IsOpen (A.W s r) :=
  (A.continuousOn_φInv s).isOpen_inter_preimage (A.isOpen_V s) (A.isOpen_U r)

theorem φ_mem_W {s r : Fin A.N} {y : M} (hs : y ∈ A.U s) (hr : y ∈ A.U r) :
    A.φ s y ∈ A.W s r :=
  ⟨A.φ_mem_V hs, by change A.φInv s (A.φ s y) ∈ A.U r; rwa [A.φInv_φ hs]⟩

theorem Φ_apply_φ {r s : Fin A.N} {y : M} (hs : y ∈ A.U s) :
    A.Φ r s (A.φ s y) = A.φ r y := by
  simp only [Φ, A.φInv_φ hs]

theorem contDiffOn_Φ (r s : Fin A.N) : ContDiffOn ℝ ∞ (A.Φ r s) (A.W s r) := by
  intro z hz
  have h1 : A.eE.symm z ∈
      ((extChartAt I (A.pts s)).symm ≫ (extChartAt I (A.pts r))).source := by
    rw [PartialEquiv.trans_source]
    exact ⟨hz.1, hz.2⟩
  have hcd := contDiffWithinAt_ext_coord_change (I := I) (n := ∞) (A.pts r) (A.pts s) h1
  rw [I.range_eq_univ, contDiffWithinAt_univ] at hcd
  exact (A.eE.contDiff.contDiffAt.comp _
    (hcd.comp z A.eE.symm.contDiff.contDiffAt)).contDiffWithinAt

theorem isCompact_K₀ (r : Fin A.N) : IsCompact (A.K₀ r) :=
  (isClosed_tsupport _).isCompact.image_of_continuousOn
    ((A.continuousOn_φ r).mono (A.hρ_sub r))

theorem K₀_subset_V (r : Fin A.N) : A.K₀ r ⊆ A.V r := by
  rintro _ ⟨y, hy, rfl⟩
  exact A.φ_mem_V (A.hρ_sub r hy)

theorem isCompact_Kov (s r : Fin A.N) : IsCompact (A.Kov s r) := by
  have hLs : IsCompact (A.φInv s '' tsupport (A.ζ s)) :=
    (A.hζ_supp s).image_of_continuousOn ((A.continuousOn_φInv s).mono (A.hζ_sub s))
  have hinter : IsCompact ((A.φInv s '' tsupport (A.ζ s)) ∩ tsupport (A.ρ r)) :=
    hLs.inter_right (isClosed_tsupport _)
  have hsub : (A.φInv s '' tsupport (A.ζ s)) ∩ tsupport (A.ρ r) ⊆ A.U s := by
    rintro _ ⟨⟨z, hz, rfl⟩, _⟩
    exact A.φInv_mem_U (A.hζ_sub s hz)
  exact hinter.image_of_continuousOn ((A.continuousOn_φ s).mono hsub)

theorem Kov_subset_W (s r : Fin A.N) : A.Kov s r ⊆ A.W s r := by
  rintro _ ⟨y, ⟨⟨z, hz, rfl⟩, hyr⟩, rfl⟩
  exact A.φ_mem_W (A.φInv_mem_U (A.hζ_sub s hz)) (A.hρ_sub r hyr)

theorem ψ_eq_one_of_mem_K₀ {r : Fin A.N} {z : EuclideanSpace ℝ (Fin A.n)}
    (hz : z ∈ A.K₀ r) : A.ψ r z = 1 :=
  interior_subset (A.hψ_one r hz)

theorem χ_eq_one_of_mem_tsupport_ψ {r : Fin A.N} {z : EuclideanSpace ℝ (Fin A.n)}
    (hz : z ∈ tsupport (A.ψ r)) : A.χ r z = 1 :=
  interior_subset (A.hχ_one r hz)

theorem ζ_eq_one_of_mem_tsupport_χ {r : Fin A.N} {z : EuclideanSpace ℝ (Fin A.n)}
    (hz : z ∈ tsupport (A.χ r)) : A.ζ r z = 1 :=
  interior_subset (A.hζ_one r hz)

theorem χ_eq_one_of_mem_K₀ {r : Fin A.N} {z : EuclideanSpace ℝ (Fin A.n)}
    (hz : z ∈ A.K₀ r) : A.χ r z = 1 :=
  A.χ_eq_one_of_mem_tsupport_ψ (subset_tsupport (A.ψ r) (by simp [A.ψ_eq_one_of_mem_K₀ hz]))

theorem ζ_eq_one_of_mem_K₀ {r : Fin A.N} {z : EuclideanSpace ℝ (Fin A.n)}
    (hz : z ∈ A.K₀ r) : A.ζ r z = 1 :=
  A.ζ_eq_one_of_mem_tsupport_χ (subset_tsupport (A.χ r) (by simp [A.χ_eq_one_of_mem_K₀ hz]))

theorem χ_mul_ζ (r : Fin A.N) (z : EuclideanSpace ℝ (Fin A.n)) :
    A.χ r z * A.ζ r z = A.χ r z := by
  by_cases hz : z ∈ tsupport (A.χ r)
  · rw [A.ζ_eq_one_of_mem_tsupport_χ hz, mul_one]
  · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]

/-! ### 3. Geometric Frame & Transition Identities -/

theorem contDiffOn_J (r s : Fin A.N) (a j : Fin A.n) :
    ContDiffOn ℝ ∞ (fun z ↦ A.J r s z a j) (A.W s r) := by
  have hW := A.isOpen_W s r
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (A.Φ r s)) (A.W s r) := by
    refine ((A.contDiffOn_Φ r s).fderivWithin hW.uniqueDiffOn (m := ∞) (by simp)).congr
      fun z hz ↦ ?_
    rw [fderivWithin_of_isOpen hW hz]
  exact ((EuclideanSpace.proj a).contDiff.comp_contDiffOn
    (hfd.clm_apply (contDiffOn_const (c := EuclideanSpace.single j 1))))

theorem fderiv_Φ_eq_tangentCoordChange {r s : Fin A.N} {y : M}
    (hs : y ∈ A.U s) (hr : y ∈ A.U r) (v : EuclideanSpace ℝ (Fin A.n)) :
    fderiv ℝ (A.Φ r s) (A.φ s y) v =
      A.eE (tangentCoordChange I (A.pts s) (A.pts r) y (A.eE.symm v)) := by
  have h1 : HasFDerivAt (extChartAt I (A.pts r) ∘ (extChartAt I (A.pts s)).symm)
      (tangentCoordChange I (A.pts s) (A.pts r) y) (extChartAt I (A.pts s) y) := by
    have ht := hasFDerivWithinAt_tangentCoordChange (I := I) (x := A.pts s) (y := A.pts r)
      (z := y) ⟨hs, hr⟩
    rwa [I.range_eq_univ, hasFDerivWithinAt_univ] at ht
  have h2 : HasFDerivAt (A.Φ r s)
      ((A.eE.toContinuousLinearMap.comp (tangentCoordChange I (A.pts s) (A.pts r) y)).comp
        A.eE.symm.toContinuousLinearMap) (A.φ s y) := by
    have hc : HasFDerivAt
        (fun z ↦ A.eE ((extChartAt I (A.pts r) ∘ (extChartAt I (A.pts s)).symm)
          (A.eE.symm z)))
        ((A.eE.toContinuousLinearMap.comp (tangentCoordChange I (A.pts s) (A.pts r) y)).comp
          A.eE.symm.toContinuousLinearMap) (A.φ s y) := by
      have hsym : A.eE.symm (A.φ s y) = extChartAt I (A.pts s) y := by
        simp [φ]
      have h1' : HasFDerivAt (extChartAt I (A.pts r) ∘ (extChartAt I (A.pts s)).symm)
          (tangentCoordChange I (A.pts s) (A.pts r) y) (A.eE.symm (A.φ s y)) := by
        rwa [hsym]
      exact (A.eE.hasFDerivAt.comp _ h1').comp (A.φ s y) A.eE.symm.hasFDerivAt
    exact hc
  rw [h2.fderiv]
  rfl

theorem J_eq_repr_tangentCoordChange {r s : Fin A.N} {y : M}
    (hs : y ∈ A.U s) (hr : y ∈ A.U r) (a j : Fin A.n) :
    A.J r s (A.φ s y) a j =
      A.eE (tangentCoordChange I (A.pts s) (A.pts r) y (A.b j)) a := by
  simp only [J, A.fderiv_Φ_eq_tangentCoordChange hs hr, A.eE_symm_single]

theorem J_self {r : Fin A.N} {y : M} (hr : y ∈ A.U r) (a j : Fin A.n) :
    A.J r r (A.φ r y) a j = if a = j then 1 else 0 := by
  rw [A.J_eq_repr_tangentCoordChange hr hr, tangentCoordChange_self hr, A.eE_basis j]
  simp [EuclideanSpace.single]

theorem J_cocycle {m r s : Fin A.N} {y : M}
    (hs : y ∈ A.U s) (hr : y ∈ A.U r) (hm : y ∈ A.U m) (a j : Fin A.n) :
    A.J m s (A.φ s y) a j = ∑ p : Fin A.n, A.J m r (A.φ r y) a p * A.J r s (A.φ s y) p j := by
  have hvec : tangentCoordChange I (A.pts s) (A.pts r) y (A.b j) =
      ∑ p : Fin A.n, A.J r s (A.φ s y) p j • A.b p := by
    apply A.eE.injective
    rw [map_sum]
    ext p
    have hproj := map_sum (EuclideanSpace.proj p : EuclideanSpace ℝ (Fin A.n) →L[ℝ] ℝ)
      (fun x ↦ A.eE (A.J r s (A.φ s y) x j • A.b x)) Finset.univ
    change _ = (EuclideanSpace.proj p) _
    rw [hproj, Finset.sum_eq_single p]
    · rw [map_smul, A.eE_basis, map_smul, smul_eq_mul]
      change A.eE (tangentCoordChange I (A.pts s) (A.pts r) y (A.b j)) p =
        A.J r s (A.φ s y) p j * (EuclideanSpace.single p (1 : ℝ)) p
      rw [A.J_eq_repr_tangentCoordChange hs hr p j]
      simp [EuclideanSpace.single]
    · intro q _ hqp
      rw [map_smul, A.eE_basis, map_smul, smul_eq_mul]
      change A.J r s (A.φ s y) q j * (EuclideanSpace.single q (1 : ℝ)) p = 0
      simp [EuclideanSpace.single, Ne.symm hqp]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  rw [A.J_eq_repr_tangentCoordChange hs hm, ← tangentCoordChange_comp ⟨⟨hs, hr⟩, hm⟩,
    hvec, map_sum, map_sum]
  have hproj := map_sum (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin A.n) →L[ℝ] ℝ)
    (fun p ↦ A.eE (tangentCoordChange I (A.pts r) (A.pts m) y
      (A.J r s (A.φ s y) p j • A.b p))) Finset.univ
  change (EuclideanSpace.proj a) _ = _
  rw [hproj]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_smul, map_smul, map_smul, smul_eq_mul]
  change A.J r s (A.φ s y) p j *
      A.eE (tangentCoordChange I (A.pts r) (A.pts m) y (A.b p)) a = _
  rw [← A.J_eq_repr_tangentCoordChange hr hm a p]
  ring

theorem J_mul_J_inv {r s : Fin A.N} {y : M} (hs : y ∈ A.U s) (hr : y ∈ A.U r) (a j : Fin A.n) :
    ∑ p : Fin A.n, A.J s r (A.φ r y) a p * A.J r s (A.φ s y) p j = if a = j then 1 else 0 := by
  rw [← A.J_cocycle hs hr hs a j, A.J_self hs a j]

theorem frame_change {r s : Fin A.N} {y : M} (hs : y ∈ A.U s) (hr : y ∈ A.U r) (j : Fin A.n) :
    A.frame s j y = ∑ a : Fin A.n, A.J r s (A.φ s y) a j • A.frame r a y := by
  have hbr : y ∈ (A.triv r).baseSet := by simpa [triv, U] using hr
  have hfs : A.frame s j y = (A.triv s).symmL ℝ y (A.b j) := by
    rw [frame, ← symmL_basis_eq_localFrame A.b j]
  have hfr (a : Fin A.n) : A.frame r a y = (A.triv r).symmL ℝ y (A.b a) := by
    rw [frame, ← symmL_basis_eq_localFrame A.b a]
  have htr : (A.triv r).continuousLinearMapAt ℝ y (A.frame s j y) =
      tangentCoordChange I (A.pts s) (A.pts r) y (A.b j) := by
    rw [hfs]
    have hs_ch : y ∈ (chartAt H (A.pts s)).source := by
      simpa [U, extChartAt_source] using hs
    have hr_ch : y ∈ (chartAt H (A.pts r)).source := by
      simpa [U, extChartAt_source] using hr
    change (trivializationAt E (TangentSpace I) (A.pts r)).continuousLinearMapAt ℝ y
        ((trivializationAt E (TangentSpace I) (A.pts s)).symmL ℝ y (A.b j)) = _
    rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hr_ch,
      TangentBundle.symmL_trivializationAt_eq_core hs_ch]
    exact tangentCoordChange_comp ⟨⟨hs, mem_extChartAt_source y⟩, hr⟩
  have hexp : tangentCoordChange I (A.pts s) (A.pts r) y (A.b j) =
      ∑ a : Fin A.n, A.J r s (A.φ s y) a j • A.b a := by
    apply A.eE.injective
    rw [map_sum]
    ext a
    have hproj := map_sum (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin A.n) →L[ℝ] ℝ)
      (fun x ↦ A.eE (A.J r s (A.φ s y) x j • A.b x)) Finset.univ
    change _ = (EuclideanSpace.proj a) _
    rw [hproj, Finset.sum_eq_single a]
    · rw [map_smul, A.eE_basis, map_smul, smul_eq_mul]
      change A.eE (tangentCoordChange I (A.pts s) (A.pts r) y (A.b j)) a =
        A.J r s (A.φ s y) a j * (EuclideanSpace.single a (1 : ℝ)) a
      rw [A.J_eq_repr_tangentCoordChange hs hr a j]
      simp [EuclideanSpace.single]
    · intro q _ hqa
      rw [map_smul, A.eE_basis, map_smul, smul_eq_mul]
      change A.J r s (A.φ s y) q j * (EuclideanSpace.single q (1 : ℝ)) a = 0
      simp [EuclideanSpace.single, Ne.symm hqa]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hback : (A.triv r).symmL ℝ y ((A.triv r).continuousLinearMapAt ℝ y (A.frame s j y)) =
      A.frame s j y :=
    (A.triv r).symmL_continuousLinearMapAt hbr (A.frame s j y)
  rw [← hback, htr, hexp, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul, ← hfr a]

theorem G₀_eq_inner {r : Fin A.N} {y : M} (hr : y ∈ A.U r) (a c : Fin A.n) :
    A.G₀ r (A.φ r y) a c = g₀.inner y (A.frame r a y) (A.frame r c y) := by
  simp only [G₀, φ, ContinuousLinearEquiv.symm_apply_apply]
  simpa only [frame, ContMDiffRiemannianMetric.toNondegenerateMetric_apply] using
    g₀.toNondegenerateMetric.chartMetric_extChartAt_apply_basis A.b hr a c

theorem G₀_symm {r : Fin A.N} {z : EuclideanSpace ℝ (Fin A.n)} (hz : z ∈ A.V r)
    (a c : Fin A.n) : A.G₀ r z a c = A.G₀ r z c a :=
  (g₀.toNondegenerateMetric.isSymm_chartMetric hz).eq (A.b a) (A.b c)

theorem G₀_det_ne_zero {r : Fin A.N} {z : EuclideanSpace ℝ (Fin A.n)} (hz : z ∈ A.V r) :
    (A.G₀Mat r z).det ≠ 0 := by
  have hmat : A.G₀Mat r z = LinearMap.toMatrix₂ A.b A.b
      (g₀.toNondegenerateMetric.chartMetric (A.pts r) (A.eE.symm z)).toBilinForm := by
    ext a c; simp [G₀Mat, G₀]
  rw [hmat]
  exact (LinearMap.nondegenerate_iff_det_ne_zero A.b).1
    (g₀.toNondegenerateMetric.nondegenerate_chartMetric hz)

theorem G₀_posDef {r : Fin A.N} {z : EuclideanSpace ℝ (Fin A.n)} (hz : z ∈ A.V r)
    {ξ : EuclideanSpace ℝ (Fin A.n)} (hξ : ξ ≠ 0) :
    0 < (A.G₀Mat r z).toQuadraticForm' ξ := by
  let y := A.φInv r z
  have hy : y ∈ A.U r := A.φInv_mem_U hz
  have hzy : A.φ r y = z := A.φ_φInv hz
  let v : TangentSpace I y := ∑ a : Fin A.n, ξ a • A.frame r a y
  have hv : v ≠ 0 := by
    intro h0
    have hbs : y ∈ (A.triv r).baseSet := by simpa [triv, U] using hy
    have hlin := ((A.triv r).basisAt A.b hbs).linearIndependent
    have hcoeff : ∀ a : Fin A.n, ξ a = 0 := by
      have heq : ∑ a : Fin A.n, ξ a • ((A.triv r).basisAt A.b hbs) a = 0 := by
        convert h0 using 2 with a
        rw [frame, (A.triv r).localFrame_apply_of_mem_baseSet A.b hbs]
      exact fun a ↦ Fintype.linearIndependent_iff.1 hlin ξ heq a
    exact hξ (by ext a; exact hcoeff a)
  have hq : (A.G₀Mat r z).toQuadraticForm' ξ = g₀.inner y v v := by
    rw [← hzy]
    simp only [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, v,
      map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, G₀Mat, Matrix.of_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [A.G₀_eq_inner hy a c, g₀.symm y]
    ring
  rw [hq]
  exact g₀.pos y v hv

theorem G₀Inv_posDef {r : Fin A.N} {z : EuclideanSpace ℝ (Fin A.n)} (hz : z ∈ A.V r)
    {ξ : EuclideanSpace ℝ (Fin A.n)} (hξ : ξ ≠ 0) :
    0 < (A.G₀Mat r z)⁻¹.toQuadraticForm' ξ := by
  have hdet : (A.G₀Mat r z).det ≠ 0 := A.G₀_det_ne_zero hz
  let η : EuclideanSpace ℝ (Fin A.n) := WithLp.toLp 2 ((A.G₀Mat r z)⁻¹.mulVec ξ)
  have hη : η ≠ 0 := by
    intro h0
    have hm : (A.G₀Mat r z)⁻¹.mulVec ξ.ofLp = 0 := congrArg WithLp.ofLp h0
    have hmul := congrArg ((A.G₀Mat r z).mulVec) hm
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
    exact hξ (by ext i; exact congrFun hmul i)
  have hpos := A.G₀_posDef hz hη
  have heq : (A.G₀Mat r z)⁻¹.toQuadraticForm' ξ = (A.G₀Mat r z).toQuadraticForm' η := by
    simp only [Matrix.toQuadraticForm'_apply, η, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), Matrix.one_mulVec]
    exact dotProduct_comm _ _
  rw [heq]
  exact hpos

theorem G₀_transform {r s : Fin A.N} {y : M} (hs : y ∈ A.U s) (hr : y ∈ A.U r)
    (j k : Fin A.n) :
    A.G₀ s (A.φ s y) j k =
      ∑ a : Fin A.n, ∑ c : Fin A.n,
        A.J r s (A.φ s y) a j * A.J r s (A.φ s y) c k * A.G₀ r (A.φ r y) a c := by
  rw [A.G₀_eq_inner hs j k, A.frame_change hs hr j, A.frame_change hs hr k]
  simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [A.G₀_eq_inner hr c a]; ring

theorem G₀Inv_transform {r s : Fin A.N} {y : M} (hs : y ∈ A.U s) (hr : y ∈ A.U r)
    (α β : Fin A.n) :
    ∑ p : Fin A.n, ∑ q : Fin A.n,
        A.J r s (A.φ s y) α p * (A.G₀Mat s (A.φ s y))⁻¹ p q * A.J r s (A.φ s y) β q =
      (A.G₀Mat r (A.φ r y))⁻¹ α β := by
  let Jm : Matrix (Fin A.n) (Fin A.n) ℝ := Matrix.of fun a j ↦ A.J r s (A.φ s y) a j
  let Jinv : Matrix (Fin A.n) (Fin A.n) ℝ := Matrix.of fun p a ↦ A.J s r (A.φ r y) p a
  have hJJ : Jinv * Jm = 1 := by
    ext a j
    simp only [Matrix.mul_apply, Matrix.one_apply, Jinv, Jm, Matrix.of_apply]
    exact A.J_mul_J_inv hs hr a j
  have hJJ' : Jm * Jinv = 1 := by
    ext a j
    simp only [Matrix.mul_apply, Matrix.one_apply, Jinv, Jm, Matrix.of_apply]
    exact A.J_mul_J_inv hr hs a j
  have hGeq : A.G₀Mat s (A.φ s y) = Jmᵀ * A.G₀Mat r (A.φ r y) * Jm := by
    ext j k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Jm, G₀Mat, Matrix.of_apply]
    rw [A.G₀_transform hs hr j k]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  have hdet_r : IsUnit (A.G₀Mat r (A.φ r y)).det :=
    isUnit_iff_ne_zero.2 (A.G₀_det_ne_zero (A.φ_mem_V hr))
  have hinv_eq :
      (A.G₀Mat s (A.φ s y))⁻¹ = Jinv * (A.G₀Mat r (A.φ r y))⁻¹ * Jinvᵀ := by
    apply Matrix.inv_eq_right_inv
    rw [hGeq]
    calc Jmᵀ * A.G₀Mat r (A.φ r y) * Jm * (Jinv * (A.G₀Mat r (A.φ r y))⁻¹ * Jinvᵀ)
        = Jmᵀ * A.G₀Mat r (A.φ r y) * (Jm * Jinv) *
            (A.G₀Mat r (A.φ r y))⁻¹ * Jinvᵀ := by
          simp only [Matrix.mul_assoc]
      _ = Jmᵀ * (A.G₀Mat r (A.φ r y) * (A.G₀Mat r (A.φ r y))⁻¹) * Jinvᵀ := by
          rw [hJJ', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Jinv * Jm)ᵀ := by
          rw [Matrix.mul_nonsing_inv _ hdet_r, Matrix.mul_one, Matrix.transpose_mul]
      _ = 1 := by rw [hJJ, Matrix.transpose_one]
  have hprod : Jm * (A.G₀Mat s (A.φ s y))⁻¹ * Jmᵀ = (A.G₀Mat r (A.φ r y))⁻¹ := by
    rw [hinv_eq]
    calc Jm * (Jinv * (A.G₀Mat r (A.φ r y))⁻¹ * Jinvᵀ) * Jmᵀ
        = (Jm * Jinv) * (A.G₀Mat r (A.φ r y))⁻¹ * (Jm * Jinv)ᵀ := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (A.G₀Mat r (A.φ r y))⁻¹ := by rw [hJJ', Matrix.transpose_one, Matrix.one_mul,
          Matrix.mul_one]
  have hpt := congrFun (congrFun hprod α) β
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Jm, Matrix.of_apply, Finset.sum_mul,
    mul_assoc] at hpt
  rw [Finset.sum_comm] at hpt
  simpa only [mul_assoc] using hpt

/-! ### 4. Smoothness & Support of Weights `partWgt`, `weight`, and Principal Coefficients `a0` -/

theorem tsupport_partWgt_subset_Kov (s r : Fin A.N) : tsupport (A.partWgt s r) ⊆ A.Kov s r := by
  have hKcl : IsClosed (A.Kov s r) := (A.isCompact_Kov s r).isClosed
  refine closure_minimal (fun z hz ↦ ?_) hKcl
  have hωne : A.partWgt s r z ≠ 0 := hz
  have hzV : z ∈ A.V s := by
    by_contra h
    exact hωne (by simp [partWgt, Set.indicator_of_notMem h])
  simp only [partWgt, Set.indicator_of_mem hzV] at hωne
  have hζne : A.ζ s z ≠ 0 := left_ne_zero_of_mul hωne
  have hρne : A.ρ r (A.φInv s z) ≠ 0 := right_ne_zero_of_mul hωne
  exact ⟨A.φInv s z, ⟨⟨z, subset_tsupport _ hζne, rfl⟩, subset_tsupport _ hρne⟩,
    A.φ_φInv hzV⟩

theorem contDiff_partWgt (s r : Fin A.N) : ContDiff ℝ ∞ (A.partWgt s r) := by
  classical
  have hρ_cd : ContDiffOn ℝ ∞ (fun z ↦ A.ρ r (A.φInv s z)) (A.V s) := by
    intro z hz
    have hcm := (A.ρ r).contMDiff.contMDiffAt (x := A.φInv s z)
    have hch : ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin A.n)) I ∞
        (A.φInv s) (A.V s) z := by
      have h1 := contMDiffOn_extChartAt_symm (I := I) (n := ∞) (A.pts s)
      have h2 : ContMDiffWithinAt 𝓘(ℝ, E) I ∞ (extChartAt I (A.pts s)).symm
          (extChartAt I (A.pts s)).target (A.eE.symm z) := h1 (A.eE.symm z) hz
      exact h2.comp z (A.eE.symm.contDiff.contMDiff z).contMDiffWithinAt (fun _ h ↦ h)
    exact (hcm.comp_contMDiffWithinAt z hch).contDiffWithinAt
  have heq : A.partWgt s r = fun z ↦
      A.ζ s z * (A.V s).indicator (fun z' ↦ A.ρ r (A.φInv s z')) z := by
    funext z; by_cases hz : z ∈ A.V s <;> simp [partWgt, hz]
  have hρ_cd' : ContDiffOn ℝ ∞
      ((A.V s).indicator (fun z' ↦ A.ρ r (A.φInv s z'))) (A.V s) :=
    hρ_cd.congr fun z hz ↦ Set.indicator_of_mem hz _
  rw [heq]
  exact hρ_cd'.contDiff_smul_of_tsupport_subset (A.isOpen_V s) (A.hζ_cd s).contDiffOn
    (A.hζ_sub s)

theorem hasCompactSupport_partWgt (s r : Fin A.N) : HasCompactSupport (A.partWgt s r) :=
  (A.isCompact_Kov s r).of_isClosed_subset (isClosed_tsupport _)
    (A.tsupport_partWgt_subset_Kov s r)

theorem sum_partWgt_eq_ζ (s : Fin A.N) (z : EuclideanSpace ℝ (Fin A.n)) :
    ∑ r : Fin A.N, A.partWgt s r z = A.ζ s z := by
  by_cases hz : z ∈ A.V s
  · simp only [partWgt, Set.indicator_of_mem hz, ← Finset.mul_sum]
    have h1 : ∑ r : Fin A.N, A.ρ r (A.φInv s z) = 1 := by
      have := (A.ρ).sum_eq_one (mem_univ (A.φInv s z))
      rwa [finsum_eq_sum_of_fintype] at this
    rw [h1, mul_one]
  · simp only [partWgt, Set.indicator_of_notMem hz, Finset.sum_const_zero]
    exact (image_eq_zero_of_notMem_tsupport (fun h ↦ hz (A.hζ_sub s h))).symm

theorem tsupport_weight_subset_Kov (s r : Fin A.N) (a c j k : Fin A.n) :
    tsupport (A.weight s r a c j k) ⊆ A.Kov s r := by
  refine (closure_mono fun z hz ↦ ?_).trans (A.tsupport_partWgt_subset_Kov s r)
  have hne : A.weight s r a c j k z ≠ 0 := hz
  by_cases hW : z ∈ A.W s r
  · simp only [weight, Set.indicator_of_mem hW] at hne
    exact left_ne_zero_of_mul (left_ne_zero_of_mul hne)
  · simp [weight, Set.indicator_of_notMem hW] at hne

theorem contDiff_weight (s r : Fin A.N) (a c j k : Fin A.n) :
    ContDiff ℝ ∞ (A.weight s r a c j k) := by
  have hJ2 : ContDiffOn ℝ ∞ (fun z ↦ A.J r s z a j * A.J r s z c k) (A.W s r) :=
    (A.contDiffOn_J r s a j).mul (A.contDiffOn_J r s c k)
  have hJ2' : ContDiffOn ℝ ∞
      ((A.W s r).indicator (fun z ↦ A.J r s z a j * A.J r s z c k)) (A.W s r) :=
    hJ2.congr fun z hz ↦ Set.indicator_of_mem hz _
  have hsub : tsupport (A.partWgt s r) ⊆ A.W s r :=
    (A.tsupport_partWgt_subset_Kov s r).trans (A.Kov_subset_W s r)
  have heq : A.weight s r a c j k = fun z ↦
      A.partWgt s r z * (A.W s r).indicator (fun z' ↦ A.J r s z' a j * A.J r s z' c k) z := by
    funext z; by_cases hW : z ∈ A.W s r <;> simp [weight, hW, mul_assoc]
  rw [heq]
  exact hJ2'.contDiff_smul_of_tsupport_subset (A.isOpen_W s r)
    (A.contDiff_partWgt s r).contDiffOn hsub

theorem hasCompactSupport_weight (s r : Fin A.N) (a c j k : Fin A.n) :
    HasCompactSupport (A.weight s r a c j k) :=
  (A.isCompact_Kov s r).of_isClosed_subset (isClosed_tsupport _)
    (A.tsupport_weight_subset_Kov s r a c j k)

theorem weight_symm (s r : Fin A.N) (a c j k : Fin A.n) (z : EuclideanSpace ℝ (Fin A.n)) :
    A.weight s r a c j k z = A.weight s r c a k j z := by
  by_cases hW : z ∈ A.W s r
  · simp only [weight, Set.indicator_of_mem hW]; ring
  · simp only [weight, Set.indicator_of_notMem hW]

theorem contDiffOn_G₀Inv (r : Fin A.N) (p q : Fin A.n) :
    ContDiffOn ℝ ∞ (fun z ↦ (A.G₀Mat r z)⁻¹ p q) (A.V r) := by
  intro z hz
  have hG (a c : Fin A.n) : ContDiffWithinAt ℝ ∞ (fun z' ↦ A.G₀ r z' a c) (A.V r) z := by
    have h1 := ((g₀.toNondegenerateMetric.contDiffOn_chartMetric (A.pts r)).clm_apply
      (contDiffOn_const (c := A.b a))).clm_apply (contDiffOn_const (c := A.b c))
    exact (h1 (A.eE.symm z) hz).comp z A.eE.symm.contDiff.contDiffWithinAt (fun _ h ↦ h)
  exact contDiffWithinAt_matrix_inv_entry hG (A.G₀_det_ne_zero hz) p q

/-- Compactly supported smooth part of `a0 r p q` (after subtracting `δ_{pq}`). -/
def a0Diff (r : Fin A.N) (p q : Fin A.n) (z : EuclideanSpace ℝ (Fin A.n)) : ℝ :=
  (A.V r).indicator (fun z' ↦ A.ζ r z' * (A.G₀Mat r z')⁻¹ p q) z -
    A.ζ r z * (if p = q then 1 else 0)

theorem a0_eq_const_add_a0Diff (r : Fin A.N) (p q : Fin A.n)
    (z : EuclideanSpace ℝ (Fin A.n)) :
    A.a0 r p q z = (if p = q then (1 : ℝ) else 0) + A.a0Diff r p q z := by
  simp only [a0, a0Diff]; ring

theorem contDiff_a0Diff (r : Fin A.N) (p q : Fin A.n) :
    ContDiff ℝ ∞ (A.a0Diff r p q) := by
  have hG' : ContDiffOn ℝ ∞
      ((A.V r).indicator (fun z ↦ (A.G₀Mat r z)⁻¹ p q)) (A.V r) :=
    (A.contDiffOn_G₀Inv r p q).congr fun z hz ↦ Set.indicator_of_mem hz _
  have h1 : ContDiff ℝ ∞
      (fun z ↦ A.ζ r z * (A.V r).indicator (fun z' ↦ (A.G₀Mat r z')⁻¹ p q) z) :=
    hG'.contDiff_smul_of_tsupport_subset
      (A.isOpen_V r) (A.hζ_cd r).contDiffOn (A.hζ_sub r)
  have heq : (A.V r).indicator (fun z' ↦ A.ζ r z' * (A.G₀Mat r z')⁻¹ p q) =
      fun z ↦ A.ζ r z * (A.V r).indicator (fun z' ↦ (A.G₀Mat r z')⁻¹ p q) z := by
    funext z; by_cases h : z ∈ A.V r <;> simp [h]
  rw [show A.a0Diff r p q = fun z ↦
      (A.V r).indicator (fun z' ↦ A.ζ r z' * (A.G₀Mat r z')⁻¹ p q) z -
        A.ζ r z * (if p = q then 1 else 0) from rfl, heq]
  exact h1.sub ((A.hζ_cd r).mul contDiff_const)

theorem hasCompactSupport_a0Diff (r : Fin A.N) (p q : Fin A.n) :
    HasCompactSupport (A.a0Diff r p q) := by
  have h1 : HasCompactSupport
      ((A.V r).indicator (fun z' ↦ A.ζ r z' * (A.G₀Mat r z')⁻¹ p q)) :=
    (A.hζ_supp r).of_isClosed_subset (isClosed_tsupport _) (closure_mono fun z hz ↦ by
      by_cases hV : z ∈ A.V r
      · simp only [Function.mem_support, Set.indicator_of_mem hV] at hz
        exact left_ne_zero_of_mul hz
      · simp only [Function.mem_support, Set.indicator_of_notMem hV, ne_eq,
          not_true_eq_false] at hz)
  exact h1.sub ((A.hζ_supp r).mul_right)

/-- `a0 r p q` viewed in `HolderSpace dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ`. -/
def a0Holder (r : Fin A.N) (p q : Fin A.n) :
    HolderSpace dtAlpha (EuclideanSpace ℝ (Fin A.n)) ℝ :=
  HolderSpace.const (if p = q then (1 : ℝ) else 0) +
    HolderSpace.ofCompactSupportContDiff dtAlpha_le_one
      ((A.contDiff_a0Diff r p q).of_le (by simp)) (A.hasCompactSupport_a0Diff r p q)

@[simp]
theorem a0Holder_apply (r : Fin A.N) (p q : Fin A.n) (z : EuclideanSpace ℝ (Fin A.n)) :
    A.a0Holder r p q z = A.a0 r p q z := by
  simp [a0Holder, A.a0_eq_const_add_a0Diff]

/-- Uniform strict ellipticity of `a0 r` across all charts `r : Fin A.N` and all `z`. -/
theorem exists_a0_elliptic :
    ∃ lam > 0, ∀ (r : Fin A.N) (z ξ : EuclideanSpace ℝ (Fin A.n)),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun p q ↦ A.a0 r p q z).toQuadraticForm' ξ := by
  have hchart (r : Fin A.N) : ∃ lam_r > 0, ∀ z ∈ tsupport (A.ζ r),
      ∀ ξ : EuclideanSpace ℝ (Fin A.n),
        lam_r * ‖ξ‖ ^ 2 ≤ (A.G₀Mat r z)⁻¹.toQuadraticForm' ξ := by
    let F : EuclideanSpace ℝ (Fin A.n) × (Unit → ℝ) → Fin A.n → Fin A.n → ℝ :=
      fun w p q ↦ (A.G₀Mat r w.1)⁻¹ p q
    have hF_cont (p q : Fin A.n) : ContinuousOn (fun w ↦ F w p q) (A.V r ×ˢ univ) :=
      (A.contDiffOn_G₀Inv r p q).continuousOn.comp continuousOn_fst (fun _ h ↦ h.1)
    have hF_ell : ∀ x ∈ A.V r, ∀ y ∈ (univ : Set (Unit → ℝ)),
        ∀ ξ : EuclideanSpace ℝ (Fin A.n), ξ ≠ 0 →
          0 < (Matrix.of fun p q ↦ F (x, y) p q).toQuadraticForm' ξ :=
      fun x hx _ _ ξ hξ ↦ A.G₀Inv_posDef hx hξ
    let K : Set (EuclideanSpace ℝ (Fin A.n) × (Unit → ℝ)) := tsupport (A.ζ r) ×ˢ {0}
    obtain ⟨lam_r, hlam_r, hle⟩ := exists_uniform_ellipticity_on_isCompact F hF_cont hF_ell
      ((A.hζ_supp r).prod isCompact_singleton) (fun _ h ↦ ⟨A.hζ_sub r h.1, mem_univ _⟩)
    exact ⟨lam_r, hlam_r, fun z hz ξ ↦ hle (z, 0) ⟨hz, rfl⟩ ξ⟩
  choose lam_r hlam_r hle_r using hchart
  let lam : ℝ := (Finset.univ.image lam_r).fold min 1 id
  have hlam_pos : 0 < lam := by
    have hfold : ∀ (s : Finset ℝ), (∀ x ∈ s, 0 < x) → 0 < s.fold min 1 id := by
      intro s
      induction s using Finset.cons_induction with
      | empty => intro _; exact zero_lt_one
      | cons a s ha ih =>
        intro hpos
        rw [Finset.fold_cons]
        exact lt_min (hpos a (Finset.mem_cons_self a s))
          (ih fun x hx ↦ hpos x (Finset.mem_cons_of_mem hx))
    exact hfold _ fun x hx ↦ by
      rcases Finset.mem_image.1 hx with ⟨r, _, rfl⟩
      exact hlam_r r
  have hlam_le_one : lam ≤ 1 := by
    have hfold : ∀ (s : Finset ℝ), s.fold min 1 id ≤ 1 := by
      intro s
      induction s using Finset.cons_induction with
      | empty => exact le_rfl
      | cons a s ha ih => rw [Finset.fold_cons]; exact (min_le_right _ _).trans ih
    exact hfold _
  have hlam_le_r (r : Fin A.N) : lam ≤ lam_r r := by
    have hfold : ∀ (s : Finset ℝ) {y : ℝ}, y ∈ s → s.fold min 1 id ≤ y := by
      intro s
      induction s using Finset.cons_induction with
      | empty => intro _ h; exact absurd h (Finset.notMem_empty _)
      | cons a s ha ih =>
        intro y hy
        rw [Finset.fold_cons]
        rcases Finset.mem_cons.1 hy with rfl | hys
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih hys)
    exact hfold _ (Finset.mem_image_of_mem lam_r (Finset.mem_univ r))
  refine ⟨lam, hlam_pos, fun r z ξ ↦ ?_⟩
  have hζ_mem : A.ζ r z ∈ Icc (0 : ℝ) 1 := A.hζ_rng r ⟨z, rfl⟩
  have hid : (Matrix.of fun p q : Fin A.n ↦ if p = q then (1 : ℝ) else 0).toQuadraticForm' ξ =
      ‖ξ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, Matrix.of_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Real.norm_eq_abs, sq, abs_mul_abs_self]
  by_cases hz : z ∈ tsupport (A.ζ r)
  · have hzV : z ∈ A.V r := A.hζ_sub r hz
    have hsplit : (Matrix.of fun p q ↦ A.a0 r p q z).toQuadraticForm' ξ =
        A.ζ r z * (A.G₀Mat r z)⁻¹.toQuadraticForm' ξ + (1 - A.ζ r z) * ‖ξ‖ ^ 2 := by
      rw [← hid]
      simp only [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, Matrix.of_apply,
        a0, Set.indicator_of_mem hzV, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hsplit]
    have h1 := hle_r r z hz ξ
    have h2 : lam * ‖ξ‖ ^ 2 ≤ (A.G₀Mat r z)⁻¹.toQuadraticForm' ξ :=
      (mul_le_mul_of_nonneg_right (hlam_le_r r) (sq_nonneg _)).trans h1
    have h3 :
        A.ζ r z * (lam * ‖ξ‖ ^ 2) ≤ A.ζ r z * (A.G₀Mat r z)⁻¹.toQuadraticForm' ξ :=
      mul_le_mul_of_nonneg_left h2 hζ_mem.1
    have h4 : (1 - A.ζ r z) * (lam * ‖ξ‖ ^ 2) ≤ (1 - A.ζ r z) * ‖ξ‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) hlam_le_one)
        (sub_nonneg.2 hζ_mem.2)
    linarith
  · have hζ0 : A.ζ r z = 0 := image_eq_zero_of_notMem_tsupport hz
    have hmat : (Matrix.of fun p q ↦ A.a0 r p q z) =
        Matrix.of fun p q : Fin A.n ↦ if p = q then (1 : ℝ) else 0 := by
      ext p q
      by_cases hV : z ∈ A.V r <;> simp [a0, hζ0, hV]
    rw [hmat, hid]
    exact mul_le_of_le_one_left (sq_nonneg _) hlam_le_one

end DeTurckAtlas

/-! ### 7. Construction of a `DeTurckAtlas` on Any Compact Boundaryless Smooth Manifold -/

/-- Every compact Hausdorff boundaryless smooth Riemannian manifold `(M, g₀)` admits a
`DeTurckAtlas`. -/
theorem exists_deTurckAtlas [FiniteDimensional ℝ E]
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    Nonempty (DeTurckAtlas I M g₀) := by
  classical
  let n : ℕ := finrank ℝ E
  let b : Basis (Fin n) ℝ E := Module.finBasis ℝ E
  let eE : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    b.equivFun.toContinuousLinearEquiv.trans (EuclideanSpace.equiv (Fin n) ℝ).symm
  have heE_basis (i : Fin n) : eE (b i) = EuclideanSpace.single i 1 := by
    ext j
    simp [eE, Basis.equivFun_apply, EuclideanSpace.single, Finsupp.single_apply, eq_comm]
  have hcov_all : (univ : Set M) ⊆ ⋃ x : M, (extChartAt I x).source := fun x _ ↦
    mem_iUnion_of_mem x (mem_extChartAt_source x)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : M ↦ (extChartAt I x).source) (fun x ↦ isOpen_extChartAt_source x) hcov_all
  let eFin : Fin t.card ≃ ↥t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  let pts : Fin t.card → M := fun r ↦ (eFin r).val
  have hcov : (univ : Set M) ⊆ ⋃ r : Fin t.card, (extChartAt I (pts r)).source := by
    intro x hx
    obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.1 (ht hx)
    refine mem_iUnion_of_mem (eFin.symm ⟨y, hyt⟩) ?_
    simpa [pts] using hxy
  obtain ⟨ρ, hρ_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := I) isClosed_univ
    (fun r : Fin t.card ↦ (extChartAt I (pts r)).source)
    (fun r ↦ isOpen_extChartAt_source (pts r)) hcov
  let V (r : Fin t.card) : Set (EuclideanSpace ℝ (Fin n)) :=
    eE.symm ⁻¹' (extChartAt I (pts r)).target
  have hV_open (r : Fin t.card) : IsOpen (V r) :=
    (isOpen_extChartAt_target (pts r)).preimage eE.symm.continuous
  have hK₀_cpt (r : Fin t.card) : IsCompact ((eE ∘ extChartAt I (pts r)) '' tsupport (ρ r)) :=
    (isClosed_tsupport _).isCompact.image_of_continuousOn
      ((eE.continuous.comp_continuousOn (continuousOn_extChartAt (pts r))).mono (hρ_sub r))
  have hK₀_sub (r : Fin t.card) : (eE ∘ extChartAt I (pts r)) '' tsupport (ρ r) ⊆ V r := by
    rintro _ ⟨y, hy, rfl⟩
    change eE.symm (eE (extChartAt I (pts r) y)) ∈ (extChartAt I (pts r)).target
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact (extChartAt I (pts r)).map_source (hρ_sub r hy)
  have hψ_ex (r : Fin t.card) :=
    (hK₀_cpt r).exists_contDiff_cutoff (hV_open r) (hK₀_sub r)
  choose ψ hψ_cd hψ_rng hψ_one hψ_supp hψ_sub using hψ_ex
  have hχ_ex (r : Fin t.card) :=
    (hψ_supp r).exists_contDiff_cutoff (hV_open r) (hψ_sub r)
  choose χ hχ_cd hχ_rng hχ_one hχ_supp hχ_sub using hχ_ex
  have hζ_ex (r : Fin t.card) :=
    (hχ_supp r).exists_contDiff_cutoff (hV_open r) (hχ_sub r)
  choose ζ hζ_cd hζ_rng hζ_one hζ_supp hζ_sub using hζ_ex
  let φInv (s : Fin t.card) (z : EuclideanSpace ℝ (Fin n)) : M :=
    (extChartAt I (pts s)).symm (eE.symm z)
  let W (s r : Fin t.card) : Set (EuclideanSpace ℝ (Fin n)) :=
    V s ∩ φInv s ⁻¹' (extChartAt I (pts r)).source
  have hφInv_cont (s : Fin t.card) : ContinuousOn (φInv s) (V s) :=
    (continuousOn_extChartAt_symm (pts s)).comp eE.symm.continuous.continuousOn (fun _ h ↦ h)
  have hW_open (s r : Fin t.card) : IsOpen (W s r) :=
    (hφInv_cont s).isOpen_inter_preimage (hV_open s) (isOpen_extChartAt_source (pts r))
  have hΦ_cd (r s : Fin t.card) :
      ContDiffOn ℝ ∞ (eE ∘ extChartAt I (pts r) ∘ (extChartAt I (pts s)).symm ∘ eE.symm)
        (W s r) := by
    intro z hz
    have h1 : eE.symm z ∈ ((extChartAt I (pts s)).symm ≫ (extChartAt I (pts r))).source := by
      rw [PartialEquiv.trans_source]; exact ⟨hz.1, hz.2⟩
    have hcd := contDiffWithinAt_ext_coord_change (I := I) (n := ∞) (pts r) (pts s) h1
    rw [I.range_eq_univ, contDiffWithinAt_univ] at hcd
    exact (eE.contDiff.contDiffAt.comp _ (hcd.comp z eE.symm.contDiff.contDiffAt)).contDiffWithinAt
  have hKov_cpt (r s : Fin t.card) :
      IsCompact ((eE ∘ extChartAt I (pts s)) ''
        ((φInv s '' tsupport (ζ s)) ∩ tsupport (ρ r))) := by
    have hL : IsCompact (φInv s '' tsupport (ζ s)) :=
      (hζ_supp s).image_of_continuousOn ((hφInv_cont s).mono (hζ_sub s))
    have hsub :
        (φInv s '' tsupport (ζ s)) ∩ tsupport (ρ r) ⊆ (extChartAt I (pts s)).source := by
      rintro _ ⟨⟨z, hz, rfl⟩, _⟩
      exact (extChartAt I (pts s)).map_target (hζ_sub s hz)
    exact (hL.inter_right (isClosed_tsupport _)).image_of_continuousOn
      ((eE.continuous.comp_continuousOn (continuousOn_extChartAt (pts s))).mono hsub)
  have hKov_sub (r s : Fin t.card) :
      (eE ∘ extChartAt I (pts s)) ''
        ((φInv s '' tsupport (ζ s)) ∩ tsupport (ρ r)) ⊆ W s r := by
    rintro _ ⟨y, ⟨⟨z, hz, rfl⟩, hyr⟩, rfl⟩
    have hys : φInv s z ∈ (extChartAt I (pts s)).source :=
      (extChartAt I (pts s)).map_target (hζ_sub s hz)
    have hleft : φInv s (eE (extChartAt I (pts s) (φInv s z))) = φInv s z := by
      simp only [φInv, ContinuousLinearEquiv.symm_apply_apply]
      exact (extChartAt I (pts s)).left_inv hys
    refine ⟨?_, ?_⟩
    · change eE.symm (eE (extChartAt I (pts s) (φInv s z))) ∈ (extChartAt I (pts s)).target
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact (extChartAt I (pts s)).map_source hys
    · change φInv s (eE (extChartAt I (pts s) (φInv s z))) ∈ (extChartAt I (pts r)).source
      rw [hleft]
      exact hρ_sub r hyr
  have hΦ_ex (r s : Fin t.card) :=
    (hΦ_cd r s).exists_contDiff_eventuallyEq_on_isCompact
      (hKov_cpt r s) (hW_open s r) (hKov_sub r s)
  choose ΦExt hΦExt_cd hΦExt_supp _ _ hΦExt_ev using hΦ_ex
  exact ⟨{
    n := n
    hn := rfl
    b := b
    eE := eE
    eE_basis := heE_basis
    N := t.card
    pts := pts
    hcov := hcov
    ρ := ρ
    hρ_sub := hρ_sub
    ψ := ψ
    χ := χ
    ζ := ζ
    hψ_cd := hψ_cd
    hψ_rng := hψ_rng
    hψ_one := hψ_one
    hψ_supp := hψ_supp
    hψ_sub := hψ_sub
    hχ_cd := hχ_cd
    hχ_rng := hχ_rng
    hχ_one := hχ_one
    hχ_supp := hχ_supp
    hχ_sub := hχ_sub
    hζ_cd := hζ_cd
    hζ_rng := hζ_rng
    hζ_one := hζ_one
    hζ_supp := hζ_supp
    hζ_sub := hζ_sub
    ΦExt := ΦExt
    hΦ_cd := hΦExt_cd
    hΦ_supp := hΦExt_supp
    hΦ_ev := hΦExt_ev
  }⟩

end Atlas

end TauCeti.Manifold
