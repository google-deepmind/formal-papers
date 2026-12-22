module

public import PaperLib.Geometry.SubRiemannian.HorizontalConnectivity.HormanderFiltration
public import PaperLib.Geometry.SubRiemannian.HorizontalConnectivity.Submanifold
public import TauCeti.Geometry.Manifold.Distribution.VectorBundle

import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Coordinate-Chart Bridge and Inductive Foliated Dimension Raising

Local-frame involutivity criteria, coordinate-chart bridges, leaf tangent subspaces, and the
inductive `k ↦ k + 1` dimension-raising step for `Manifold.FoliatedHorizontalChart`:

- `Manifold.isInvolutiveDistributionOn_of_local_frame`: local `C^(r+1)` frame criterion for
  `TauCeti.IsInvolutiveDistributionOn`.
- `Manifold.FoliatedHorizontalChart.leafTangentSubspace`, `finrank_leafTangentSubspace`, and
  `leafSlice_props`: `k`-dimensional leaf tangent subspace and slice immersion properties.
- `Manifold.FoliatedHorizontalChart.ofCoordinateMap`, `exists_stepSucc`, `stepSucc`,
  `stepSucc_of_not_isInvolutive`, `stepSucc_of_coordinateMap`,
  `exists_transversal_on_leaf_of_bracketGenerating`, `stepSucc_of_isBracketGenerating`,
  `exists_leafSlide_stepSucc`, and `joined_of_finrank_eq`: coordinate-chart bridge and inductive
  `k ↦ k + 1` dimension raising via transversal fields, leaf sliding, and full-rank joinability.

## Main declarations

- `Manifold.isInvolutiveDistributionOn_of_local_frame`.
- `Manifold.FoliatedHorizontalChart.leafTangentSubspace`, `finrank_leafTangentSubspace`,
  `leafSlice_props`, `ofCoordinateMap`, `exists_stepSucc`, `stepSucc`,
  `stepSucc_of_not_isInvolutive`, `stepSucc_of_coordinateMap`,
  `exists_transversal_on_leaf_of_bracketGenerating`, `stepSucc_of_isBracketGenerating`,
  `exists_leafSlide_stepSucc`, `joined_of_finrank_eq`.

## References

* Der-Chen Chang, Ophir Frieder, Chi-Feng Hung, Hao-Ren Yao, *The Analysis from Nonlinear
  Distance Metric to Kernel-based Drug Prescription Prediction System*, arXiv:2102.02446 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set TopologicalSpace Topology
open scoped Bundle ContDiff ENNReal Manifold NNReal TauCeti

namespace Manifold

section FoliatedDimensionRaising

/-- Local `C^(r+1)` frame criterion for involutivity of a distribution `D` on an open set `O ⊆ E`:
if around each `x ∈ O` there exists a `C^(r+1)` local distribution frame whose pairwise Lie
brackets at `x` lie in `D x`, then `D` is involutive on `O`. -/
theorem isInvolutiveDistributionOn_of_local_frame
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {r : ℕ∞} {D : E → Submodule ℝ E} {k : ℕ} {O : Set E}
    (hframe : ∀ x ∈ O, ∃ (Wf : Set E) (X : Fin k → ∀ y : E, TangentSpace 𝓘(ℝ, E) y),
      IsOpen Wf ∧ x ∈ Wf ∧ Wf ⊆ O ∧
      TauCeti.IsDistributionFrameOn 𝓘(ℝ, E) ((r : ℕ∞ω) + 1) D X Wf ∧
      ∀ i j : Fin k,
        VectorField.lieBracket ℝ (fun y ↦ (X i y : E)) (fun y ↦ (X j y : E)) x ∈ D x) :
    TauCeti.IsInvolutiveDistributionOn 𝓘(ℝ, E) D O := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  apply (TauCeti.isInvolutiveDistributionOn_iff (I := 𝓘(ℝ, E)) (D := D)).mpr
  intro U' hU' hU'sub V W hV hW hVD hWD x hxU'
  obtain ⟨Wf, X, hWf, hxWf, _, hX, hXbr⟩ := hframe x (hU'sub hxU')
  let W₀ := U' ∩ Wf
  have hW₀ : IsOpen W₀ := hU'.inter hWf
  have hxW₀ : x ∈ W₀ := ⟨hxU', hxWf⟩
  have hX₀ := hX.mono (inter_subset_right : W₀ ⊆ Wf)
  obtain ⟨cV, hcV, hV_eq⟩ := hX₀.exists_mdifferentiableAt_coeff (by simp)
    (hW₀.mem_nhds hxW₀) (hV.mdifferentiableAt (hU'.mem_nhds hxU'))
    (eventually_of_mem (hU'.mem_nhds hxU') hVD)
  obtain ⟨cW, hcW, hW_eq⟩ := hX₀.exists_mdifferentiableAt_coeff (by simp)
    (hW₀.mem_nhds hxW₀) (hW.mdifferentiableAt (hU'.mem_nhds hxU'))
    (eventually_of_mem (hU'.mem_nhds hxU') hWD)
  let X_e : Fin k → E → E := fun i y ↦ (X i y : E)
  let V₀ : E → E := fun y ↦ (V y : E)
  let W₀_vf : E → E := fun y ↦ (W y : E)
  let V' : E → E := ∑ i : Fin k, cV i • X_e i
  let W' : E → E := ∑ j : Fin k, cW j • X_e j
  have hV'_eq : V₀ =ᶠ[𝓝 x] V' := hV_eq.mono fun y hy ↦ by
    change V₀ y = (∑ i : Fin k, cV i • X_e i) y
    rw [Finset.sum_apply]; exact hy
  have hW'_eq : W₀_vf =ᶠ[𝓝 x] W' := hW_eq.mono fun y hy ↦ by
    change W₀_vf y = (∑ j : Fin k, cW j • X_e j) y
    rw [Finset.sum_apply]; exact hy
  have hmem : VectorField.mlieBracket 𝓘(ℝ, E)
      (fun y : E ↦ (V' y : TangentSpace 𝓘(ℝ, E) y))
      (fun y : E ↦ (W' y : TangentSpace 𝓘(ℝ, E) y)) x ∈ D x :=
    TauCeti.mlieBracket_sum_smul_mem (X := fun i (y : E) ↦ (X_e i y : TangentSpace 𝓘(ℝ, E) y))
      (fun i _ ↦ ((hX₀.contMDiffOn i).contMDiffAt
        (hW₀.mem_nhds hxW₀)).mdifferentiableAt (by simp))
      (fun i _ ↦ hX₀.isSubbundleFrameOn.apply_mem i hxW₀)
      (fun i _ j _ ↦ by
        rw [congrFun (VectorField.mlieBracket_eq_lieBracket (V := X i) (W := X j)) x]
        exact hXbr i j)
      (fun i _ ↦ hcV i) (fun j _ ↦ hcW j)
  have hbr₁ : (VectorField.mlieBracket 𝓘(ℝ, E) V W x : E) = VectorField.lieBracket ℝ V₀ W₀_vf x :=
    congrFun (VectorField.mlieBracket_eq_lieBracket (V := V) (W := W)) x
  have hbr₂ : (VectorField.mlieBracket 𝓘(ℝ, E)
      (fun y : E ↦ (V' y : TangentSpace 𝓘(ℝ, E) y))
      (fun y : E ↦ (W' y : TangentSpace 𝓘(ℝ, E) y)) x : E) = VectorField.lieBracket ℝ V' W' x :=
    congrFun (VectorField.mlieBracket_eq_lieBracket
      (V := fun y : E ↦ (V' y : TangentSpace 𝓘(ℝ, E) y))
      (W := fun y : E ↦ (W' y : TangentSpace 𝓘(ℝ, E) y))) x
  have hbr₃ : VectorField.lieBracket ℝ V₀ W₀_vf x = VectorField.lieBracket ℝ V' W' x := by
    simp only [VectorField.lieBracket, hW'_eq.fderiv_eq, hV'_eq.fderiv_eq,
      hV'_eq.self_of_nhds, hW'_eq.self_of_nhds]
  have hbr_eq : VectorField.mlieBracket 𝓘(ℝ, E) V W x =
      VectorField.mlieBracket 𝓘(ℝ, E)
        (fun y : E ↦ (V' y : TangentSpace 𝓘(ℝ, E) y))
        (fun y : E ↦ (W' y : TangentSpace 𝓘(ℝ, E) y)) x :=
    hbr₁.trans (hbr₃.trans hbr₂.symm)
  exact hbr_eq ▸ hmem

private lemma contDiffOn_coe_top_add_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set E} {Z : E → E} (hZ : ContDiffOn ℝ ∞ Z W) :
    ContDiffOn ℝ (((⊤ : ℕ∞) : ℕ∞ω) + 1) Z W := by
  have htop1 : ((⊤ : ℕ∞) : ℕ∞ω) + 1 = ((⊤ : ℕ∞) : ℕ∞ω) := by
    change ((⊤ : ℕ∞) : ℕ∞ω) + ((1 : ℕ∞) : ℕ∞ω) = ((⊤ : ℕ∞) : ℕ∞ω)
    rw [← WithTop.coe_add, top_add]
  exact htop1.symm ▸ hZ

namespace FoliatedHorizontalChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {r : ℕ∞} {U : Set E} {D : E → Submodule ℝ E} {k : ℕ}

/-- Every point of `Φ.targetOpen` belongs to the ambient domain `U`. -/
theorem mem_domain_of_mem_targetOpen (Φ : FoliatedHorizontalChart E r U D k)
    {y : E} (hy : y ∈ Φ.targetOpen) : y ∈ U :=
  Φ.right_inv hy ▸ Φ.mapsTo_toFun (Φ.mapsTo_invFun hy)

/-- The `k`-dimensional leaf tangent subspace `D_ξ Φ(c, ξ)(ℝ^k) ≤ E` of a foliated horizontal
chart `Φ` at a point `p ∈ Φ.targetOpen`. -/
noncomputable def leafTangentSubspace (Φ : FoliatedHorizontalChart E r U D k) (p : E) :
    Submodule ℝ E :=
  LinearMap.range ((fderiv ℝ Φ.toFun (Φ.invFun p)).comp
    (ContinuousLinearMap.inr ℝ (Fin (Module.finrank ℝ E - k) → ℝ) (Fin k → ℝ))).toLinearMap

/-- Definitional unfolding of `FoliatedHorizontalChart.leafTangentSubspace`. -/
lemma leafTangentSubspace_def (Φ : FoliatedHorizontalChart E r U D k) (p : E) :
    Φ.leafTangentSubspace p =
      LinearMap.range ((fderiv ℝ Φ.toFun (Φ.invFun p)).comp
        (ContinuousLinearMap.inr ℝ
          (Fin (Module.finrank ℝ E - k) → ℝ) (Fin k → ℝ))).toLinearMap :=
  rfl

/-- Membership characterization for `FoliatedHorizontalChart.leafTangentSubspace`. -/
@[simp, grind =]
lemma mem_leafTangentSubspace_iff (Φ : FoliatedHorizontalChart E r U D k) (p v : E) :
    v ∈ Φ.leafTangentSubspace p ↔
      ∃ η : Fin k → ℝ, fderiv ℝ Φ.toFun (Φ.invFun p) (0, η) = v :=
  Iff.rfl

/-- At every point `p ∈ Φ.targetOpen`, the leaf tangent subspace has dimension `k`. -/
theorem finrank_leafTangentSubspace (Φ : FoliatedHorizontalChart E r U D k)
    {p : E} (hp : p ∈ Φ.targetOpen) :
    Module.finrank ℝ (Φ.leafTangentSubspace p) = k := by
  obtain ⟨e, he⟩ := Φ.fderiv_toFun_isInvertible (Φ.mapsTo_invFun hp)
  let L : (Fin k → ℝ) →ₗ[ℝ] E :=
    ((fderiv ℝ Φ.toFun (Φ.invFun p)).comp
      (ContinuousLinearMap.inr ℝ (Fin (Module.finrank ℝ E - k) → ℝ) (Fin k → ℝ))).toLinearMap
  have hinj : Function.Injective L := fun η₁ η₂ hη ↦
    congrArg Prod.snd <| e.injective <| by change e (0, η₁) = e (0, η₂); simpa [L, ← he] using hη
  rw [leafTangentSubspace_def, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

private theorem exists_orthogonalBasisExtension {m : ℕ}
    {w₀ : Fin (m + 1) → ℝ} (hw₀ : w₀ ≠ 0) :
    ∃ A : ((Fin m → ℝ) × ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ), A (0, 0) = 0 ∧ A (0, 1) = w₀ := by
  let P := Fin (m + 1) → ℝ
  let S₁ : Submodule ℝ P := Submodule.span ℝ {w₀}
  have hS₁ : Module.finrank ℝ S₁ = 1 := finrank_span_singleton hw₀
  obtain ⟨W₁, hSW₁⟩ := Submodule.exists_isCompl S₁
  have hW₁ : Module.finrank ℝ W₁ = m := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hSW₁
    rw [hS₁, Module.finrank_fin_fun] at hsum; omega
  let A₁ : (Fin m → ℝ) ≃L[ℝ] W₁ :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_fin_fun, hW₁])
  let fwd : ((Fin m → ℝ) × ℝ) →ₗ[ℝ] P :=
    { toFun := fun x ↦ (A₁ x.1 : P) + x.2 • w₀
      map_add' := fun x y ↦ by
        simp only [Prod.fst_add, Prod.snd_add, map_add, Submodule.coe_add, add_smul]; abel
      map_smul' := fun c x ↦ by ext i; simp [map_smul, smul_smul] }
  have hbij : Function.Bijective fwd := by
    refine ⟨fun x y hxy ↦ ?_, fun v ↦ ?_⟩
    · rw [← sub_eq_zero, ← map_sub] at hxy
      rcases hxy_d : x - y with ⟨w', τ⟩
      have hxy' : (A₁ w' : P) + τ • w₀ = 0 := by simpa [fwd, hxy_d] using hxy
      have hmemS₁ : (A₁ w' : P) ∈ S₁ := by
        rw [eq_neg_of_add_eq_zero_left hxy', ← neg_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      have hAw0 : (A₁ w' : P) = 0 :=
        (Submodule.mem_bot ℝ).mp (hSW₁.disjoint.le_bot ⟨hmemS₁, (A₁ w').property⟩)
      have hw'0 : w' = 0 := A₁.injective (Subtype.ext (by simpa using hAw0))
      rw [hw'0, map_zero, Submodule.coe_zero, zero_add] at hxy'
      exact sub_eq_zero.mp (hxy_d.trans (Prod.ext hw'0 ((smul_eq_zero.mp hxy').resolve_right hw₀)))
    · obtain ⟨s, hs, w', hw', rfl⟩ :=
        Submodule.mem_sup.mp (hSW₁.sup_eq_top ▸ Submodule.mem_top : v ∈ S₁ ⊔ W₁)
      obtain ⟨τ, rfl⟩ := Submodule.mem_span_singleton.mp hs
      exact ⟨(A₁.symm ⟨w', hw'⟩, τ), by simp [fwd, add_comm]⟩
  exact ⟨(LinearEquiv.ofBijective fwd hbij).toContinuousLinearEquiv,
    by change fwd (0, 0) = 0; simp [fwd], by change fwd (0, 1) = w₀; simp [fwd]⟩

/-- Existence of a `k + 1`-dimensional foliated horizontal chart extending `Φ` along a local
horizontal vector field `Z` transversal to `Φ.leafTangentSubspace p₀`. -/
theorem exists_stepSucc
    (Φ : FoliatedHorizontalChart E r U D k) (hk : k < Module.finrank ℝ E)
    {p₀ : E} (hp₀ : p₀ ∈ Φ.targetOpen) {W : Set E} (hW : IsOpen W) (hp₀W : p₀ ∈ W) (hWU : W ⊆ U)
    (Z : E → E) (hZ : ContDiffOn ℝ (r + 1) Z W) (hZD : ∀ x ∈ W, Z x ∈ D x)
    (htrans : Z p₀ ∉ Φ.leafTangentSubspace p₀) :
    ∃ Φ' : FoliatedHorizontalChart E r U D (k + 1),
      Φ'.basePoint = p₀ ∧ Φ'.targetOpen ⊆ Φ.targetOpen := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  set N := Module.finrank ℝ E
  have hNk_eq : N - (k + 1) + 1 = N - k := by omega
  let eNk : (Fin (N - (k + 1) + 1) → ℝ) ≃L[ℝ] (Fin (N - k) → ℝ) :=
    ContinuousLinearEquiv.piCongrLeft ℝ (fun _ ↦ ℝ) (finCongr hNk_eq)
  set inv₀ := Φ.invFun p₀
  set c₀ : Fin (N - k) → ℝ := inv₀.1
  set ξ₀ : Fin k → ℝ := inv₀.2
  have hinv₀ : (c₀, ξ₀) ∈ Φ.paramOpen ×ˢ Φ.leafOpen := Φ.mapsTo_invFun hp₀
  have hp₀_eq : Φ.toFun (c₀, ξ₀) = p₀ := Φ.right_inv hp₀
  obtain ⟨eL, heL⟩ := Φ.fderiv_toFun_isInvertible hinv₀
  let w₀ : Fin (N - k) → ℝ := (eL.symm (Z p₀)).1
  let ζ₀ : Fin k → ℝ := (eL.symm (Z p₀)).2
  have hZp₀ : fderiv ℝ Φ.toFun (c₀, ξ₀) (w₀, ζ₀) = Z p₀ := by
    rw [← heL]; exact eL.apply_symm_apply (Z p₀)
  have hw₀ : w₀ ≠ 0 := fun hw ↦ htrans <| by
    rw [mem_leafTangentSubspace_iff]
    exact ⟨ζ₀, by change fderiv ℝ Φ.toFun (c₀, ξ₀) (0, ζ₀) = Z p₀; rw [← hw, hZp₀]⟩
  have hu₀ : eNk.symm w₀ ≠ 0 := fun h ↦ hw₀ (eNk.symm.injective (by simpa using h))
  obtain ⟨A₀, hA₀00, hA₀01⟩ := exists_orthogonalBasisExtension hu₀
  let A : ((Fin (N - (k + 1)) → ℝ) × ℝ) ≃L[ℝ] (Fin (N - k) → ℝ) := A₀.trans eNk
  have hA00 : A (0, 0) = 0 := by change eNk (A₀ (0, 0)) = 0; rw [hA₀00, map_zero]
  have hA01 : A (0, 1) = w₀ := by
    change eNk (A₀ (0, 1)) = w₀; rw [hA₀01]; exact eNk.apply_symm_apply w₀
  let C := (Fin (N - (k + 1)) → ℝ) × (Fin k → ℝ)
  let M_slice : C →L[ℝ] (Fin (N - k) → ℝ) × (Fin k → ℝ) :=
    (A.toContinuousLinearMap.comp
      ((ContinuousLinearMap.id ℝ (Fin (N - (k + 1)) → ℝ)).prod
        (0 : (Fin (N - (k + 1)) → ℝ) →L[ℝ] ℝ))).prodMap
      (ContinuousLinearMap.id ℝ (Fin k → ℝ))
  let baseSlice : (Fin (N - k) → ℝ) × (Fin k → ℝ) := (c₀, 0)
  let sliceMap : C → (Fin (N - k) → ℝ) × (Fin k → ℝ) := fun z ↦ baseSlice + M_slice z
  have hslice_eq : sliceMap = fun z ↦ (c₀ + A (z.1, 0), z.2) :=
    funext fun z ↦ Prod.ext rfl (zero_add z.2)
  have hslice_base : sliceMap (0, ξ₀) = (c₀, ξ₀) := by rw [hslice_eq]; simp [hA00]
  let g : C → E := Φ.toFun ∘ sliceMap
  let V : Set C := sliceMap ⁻¹' (Φ.paramOpen ×ˢ Φ.leafOpen)
  have hV : IsOpen V :=
    (Φ.isOpen_paramOpen.prod Φ.isOpen_leafOpen).preimage
      (continuous_const.add M_slice.continuous)
  have hz₀V : ((0 : Fin (N - (k + 1)) → ℝ), ξ₀) ∈ V := by
    change sliceMap (0, ξ₀) ∈ Φ.paramOpen ×ˢ Φ.leafOpen; rw [hslice_base]; exact hinv₀
  have hg : ContDiffOn ℝ (r + 1) g V :=
    Φ.contDiffOn_toFun.comp (contDiff_const.add M_slice.contDiff).contDiffOn fun _ hz ↦ hz
  have hg₀ : g (0, ξ₀) = p₀ := by
    change Φ.toFun (sliceMap (0, ξ₀)) = p₀; rw [hslice_base, hp₀_eq]
  let U' : Set E := Φ.targetOpen ∩ W
  have hU' : IsOpen U' := Φ.isOpen_targetOpen.inter hW
  have hp₀U' : p₀ ∈ U' := ⟨hp₀, hp₀W⟩
  let X₁ : Fin 1 → E → E := fun _ ↦ Z
  obtain ⟨Ψ_ode, _, B_C, B_Λ, hBC_open, hz₀_BC, hBC_V, hBΛ_open, h0_BΛ, hΨ_smooth, hΨ_maps,
    hΨ_zero, hΨ_step, hΨ_fderiv⟩ :=
    ODE.exists_contDiffOn_paramFlow_of_vectorFields (n := r) hU' hV hz₀V hg
      (hg₀.symm ▸ hp₀U') (fun _ ↦ hZ.mono inter_subset_right : ∀ j, ContDiffOn ℝ (r + 1) (X₁ j) U')
  let eCoordLin : ((Fin (N - (k + 1)) → ℝ) × (Fin (k + 1) → ℝ)) ≃ₗ[ℝ] C × (Fin 1 → ℝ) :=
    { toFun := fun x ↦ ((x.1, Fin.init x.2), fun _ : Fin 1 ↦ x.2 (Fin.last k))
      invFun := fun y ↦ (y.1.1, Fin.snoc y.1.2 (y.2 0))
      map_add' := fun _ _ ↦ Prod.ext (Prod.ext rfl rfl) (funext fun _ ↦ rfl)
      map_smul' := fun _ _ ↦ Prod.ext (Prod.ext rfl rfl) (funext fun _ ↦ rfl)
      left_inv := fun x ↦ Prod.ext rfl (Fin.snoc_init_self x.2)
      right_inv := fun y ↦ by
        rcases y with ⟨⟨y₁, y₂⟩, y₃⟩
        refine Prod.ext (Prod.ext rfl (Fin.init_snoc (α := fun _ ↦ ℝ) (y₃ 0) y₂)) ?_
        funext i; fin_cases i; exact Fin.snoc_last (α := fun _ ↦ ℝ) (y₃ 0) y₂ }
  let eCoord : ((Fin (N - (k + 1)) → ℝ) × (Fin (k + 1) → ℝ)) ≃L[ℝ] C × (Fin 1 → ℝ) :=
    eCoordLin.toContinuousLinearEquiv
  let Ψ : (Fin (N - (k + 1)) → ℝ) × (Fin (k + 1) → ℝ) → E := Ψ_ode ∘ eCoord
  let baseLeaf' : Fin (k + 1) → ℝ := Fin.snoc ξ₀ 0
  have heCoord_base : eCoord (0, baseLeaf') = ((0, ξ₀), 0) := by
    dsimp only [eCoord, eCoordLin, baseLeaf', LinearEquiv.coe_toContinuousLinearEquiv,
      LinearEquiv.coe_mk, AddHom.coe_mk]
    refine Prod.ext (Prod.ext rfl (Fin.init_snoc (α := fun _ ↦ ℝ) (0 : ℝ) ξ₀)) ?_
    funext i; fin_cases i; exact Fin.snoc_last (α := fun _ ↦ ℝ) (0 : ℝ) ξ₀
  let S_dom : Set ((Fin (N - (k + 1)) → ℝ) × (Fin (k + 1) → ℝ)) := eCoord ⁻¹' (B_C ×ˢ B_Λ)
  have hS_open : IsOpen S_dom := (hBC_open.prod hBΛ_open).preimage eCoord.continuous
  have hbase_mem : ((0 : Fin (N - (k + 1)) → ℝ), baseLeaf') ∈ S_dom := by
    simp [S_dom, heCoord_base, hz₀_BC, h0_BΛ]
  have hΨ_smooth' : ContDiffOn ℝ (r + 1) Ψ S_dom :=
    hΨ_smooth.comp eCoord.contDiff.contDiffOn fun _ hx ↦ hx
  have hg_hasfderiv : HasFDerivAt g ((fderiv ℝ Φ.toFun (c₀, ξ₀)).comp M_slice) (0, ξ₀) := by
    have hΦ_diff : DifferentiableAt ℝ Φ.toFun (c₀, ξ₀) :=
      (Φ.contDiffOn_toFun.differentiableOn (by simp)).differentiableAt
        ((Φ.isOpen_paramOpen.prod Φ.isOpen_leafOpen).mem_nhds hinv₀)
    have hΦ_has : HasFDerivAt Φ.toFun (fderiv ℝ Φ.toFun (c₀, ξ₀)) (sliceMap (0, ξ₀)) := by
      rw [hslice_base]; exact hΦ_diff.hasFDerivAt
    exact hΦ_has.comp (0, ξ₀) (M_slice.hasFDerivAt.const_add baseSlice)
  let eSplitLin : ((Fin (N - (k + 1)) → ℝ) × (Fin (k + 1) → ℝ)) ≃ₗ[ℝ]
      (((Fin (N - (k + 1)) → ℝ) × ℝ) × (Fin k → ℝ)) :=
    { toFun := fun x ↦ ((x.1, x.2 (Fin.last k)), Fin.init x.2)
      invFun := fun y ↦ (y.1.1, Fin.snoc y.2 y.1.2)
      map_add' := fun _ _ ↦ Prod.ext (Prod.ext rfl rfl) rfl
      map_smul' := fun _ _ ↦ Prod.ext (Prod.ext rfl rfl) rfl
      left_inv := fun x ↦ Prod.ext rfl (Fin.snoc_init_self x.2)
      right_inv := fun ⟨⟨_, y₂⟩, y₃⟩ ↦
        Prod.ext (Prod.ext rfl (Fin.snoc_last (α := fun _ ↦ ℝ) y₂ y₃))
          (Fin.init_snoc (α := fun _ ↦ ℝ) y₂ y₃) }
  let eSplit : ((Fin (N - (k + 1)) → ℝ) × (Fin (k + 1) → ℝ)) ≃L[ℝ]
      (((Fin (N - (k + 1)) → ℝ) × ℝ) × (Fin k → ℝ)) :=
    eSplitLin.toContinuousLinearEquiv
  let eMid : (((Fin (N - (k + 1)) → ℝ) × ℝ) × (Fin k → ℝ)) ≃L[ℝ]
      ((Fin (N - k) → ℝ) × (Fin k → ℝ)) :=
    A.prodCongr (ContinuousLinearEquiv.refl ℝ (Fin k → ℝ))
  let eShear : ((Fin (N - k) → ℝ) × (Fin k → ℝ)) ≃L[ℝ]
      ((Fin (N - k) → ℝ) × (Fin k → ℝ)) :=
    { toFun := fun y ↦ (y.1, y.2 + (A.symm y.1).2 • ζ₀)
      invFun := fun y ↦ (y.1, y.2 - (A.symm y.1).2 • ζ₀)
      map_add' := fun x y ↦ by ext <;> simp [map_add, add_smul]; ring
      map_smul' := fun c x ↦ by ext <;> simp [map_smul, smul_smul]
      left_inv := fun y ↦ Prod.ext rfl (add_sub_cancel_right _ _)
      right_inv := fun y ↦ Prod.ext rfl (sub_add_cancel _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let eΨ : ((Fin (N - (k + 1)) → ℝ) × (Fin (k + 1) → ℝ)) ≃L[ℝ] E :=
    eSplit.trans (eMid.trans (eShear.trans eL))
  have hL_tot : HasFDerivAt Ψ
      (((fderiv ℝ g (0, ξ₀)).comp (ContinuousLinearMap.fst ℝ C (Fin 1 → ℝ)) +
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
          (ContinuousLinearMap.snd ℝ C (Fin 1 → ℝ))).smulRight (Z p₀)).comp
        eCoord.toContinuousLinearMap) (0, baseLeaf') := by
    have h1 : HasFDerivAt Ψ_ode
        ((fderiv ℝ g (0, ξ₀)).comp (ContinuousLinearMap.fst ℝ C (Fin 1 → ℝ)) +
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
            (ContinuousLinearMap.snd ℝ C (Fin 1 → ℝ))).smulRight (Z p₀))
        (eCoord (0, baseLeaf')) := by
      rw [heCoord_base]
      exact hΨ_fderiv.congr_fderiv (by rw [Fin.sum_univ_one]; simp [hg₀])
    exact h1.comp (0, baseLeaf') eCoord.hasFDerivAt
  have heΨ_has : HasFDerivAt Ψ (eΨ : ((Fin (N - (k + 1)) → ℝ) × (Fin (k + 1) → ℝ)) →L[ℝ] E)
      (0, baseLeaf') := by
    refine hL_tot.congr_fderiv (ContinuousLinearMap.ext fun ⟨w', η'⟩ ↦ ?_)
    change (fderiv ℝ g (0, ξ₀)) (eCoord (w', η')).1 + (eCoord (w', η')).2 0 • Z p₀ = eΨ (w', η')
    rw [hg_hasfderiv.fderiv, ContinuousLinearMap.comp_apply, ← hZp₀, ← map_smul, ← heL, ← map_add]
    change eL (M_slice (eCoord (w', η')).1 + (eCoord (w', η')).2 0 • (w₀, ζ₀)) =
      eL (eShear (eMid (eSplit (w', η'))))
    congr 1; refine Prod.ext ?_ ?_
    · have hsmul : η' (Fin.last k) • w₀ = A (0, η' (Fin.last k)) := by
        calc η' (Fin.last k) • w₀ = η' (Fin.last k) • A (0, 1) := by rw [hA01]
          _ = A (η' (Fin.last k) • (0, (1 : ℝ))) := (A.map_smul _ _).symm
          _ = A (0, η' (Fin.last k)) := by simp [Prod.smul_mk]
      change A (w', 0) + η' (Fin.last k) • w₀ = A (w', η' (Fin.last k))
      rw [hsmul, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
    · have hA_snd : (A.symm (A (w', η' (Fin.last k)))).2 = η' (Fin.last k) := by
        rw [A.symm_apply_apply]
      change Fin.init η' + η' (Fin.last k) • ζ₀ =
        Fin.init η' + (A.symm (A (w', η' (Fin.last k)))).2 • ζ₀
      rw [hA_snd]
  obtain ⟨Θ, hΘ, hbaseΘ, hΘsub, hΘinv⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hΨ_smooth' hS_open hbase_mem
      (by simp) heΨ_has.fderiv.symm
  have hbaseΘ_nhds : Θ.source ∈ 𝓝 ((0 : Fin (N - (k + 1)) → ℝ), baseLeaf') :=
    Θ.open_source.mem_nhds hbaseΘ
  rw [nhds_prod_eq] at hbaseΘ_nhds
  obtain ⟨paramOpen, hpar_mem, leafOpen, hleaf_mem, hbox_sub⟩ :=
    Filter.mem_prod_iff.mp hbaseΘ_nhds
  obtain ⟨paramOpen', hpar'sub, hparamOpen, h0par⟩ := mem_nhds_iff.mp hpar_mem
  obtain ⟨leafOpen', hleaf'sub, hleafOpen, hbase_leaf⟩ := mem_nhds_iff.mp hleaf_mem
  have hbox_sub' : paramOpen' ×ˢ leafOpen' ⊆ Θ.source :=
    (Set.prod_mono hpar'sub hleaf'sub).trans hbox_sub
  let Θ' := Θ.restrOpen (paramOpen' ×ˢ leafOpen') (hparamOpen.prod hleafOpen)
  have hΘ'_source : Θ'.source = paramOpen' ×ˢ leafOpen' := inter_eq_right.mpr hbox_sub'
  have hΘ'_target : Θ'.target ⊆ Θ.target := inter_subset_left
  let Φ' : FoliatedHorizontalChart E r U D (k + 1) :=
    { paramOpen := paramOpen', leafOpen := leafOpen', baseParam := 0, baseLeaf := baseLeaf',
      targetOpen := Θ'.target, toFun := Ψ, invFun := Θ'.symm,
      isOpen_paramOpen := hparamOpen, isOpen_leafOpen := hleafOpen,
      isOpen_targetOpen := Θ'.open_target, baseParam_mem := h0par, baseLeaf_mem := hbase_leaf,
      contDiffOn_toFun := hΨ_smooth'.mono (hbox_sub'.trans hΘsub),
      contDiffOn_invFun := hΘinv.mono hΘ'_target,
      mapsTo_toFun_target := fun x hx ↦ hΘ ▸ Θ'.map_source (hΘ'_source ▸ hx),
      mapsTo_invFun := fun y hy ↦ hΘ'_source ▸ Θ'.map_target hy,
      left_inv' := fun x hx ↦ hΘ ▸ Θ'.left_inv (hΘ'_source ▸ hx),
      right_inv' := fun y hy ↦ hΘ ▸ Θ'.right_inv hy,
      mapsTo_toFun := fun x hx ↦ hWU (hΨ_maps (hΘsub (hbox_sub' hx))).2,
      hk_le := hk,
      horizontalJoined := fun c' hc' ξ'₁ hξ'₁ ξ'₂ hξ'₂ ↦ by
        have h1_mem : ((c', Fin.init ξ'₁), fun _ : Fin 1 ↦ ξ'₁ (Fin.last k)) ∈ B_C ×ˢ B_Λ :=
          hΘsub (hbox_sub' (show (c', ξ'₁) ∈ paramOpen' ×ˢ leafOpen' from ⟨hc', hξ'₁⟩))
        have h2_mem : ((c', Fin.init ξ'₂), fun _ : Fin 1 ↦ ξ'₂ (Fin.last k)) ∈ B_C ×ˢ B_Λ :=
          hΘsub (hbox_sub' (show (c', ξ'₂) ∈ paramOpen' ×ˢ leafOpen' from ⟨hc', hξ'₂⟩))
        have hV1 : sliceMap (c', Fin.init ξ'₁) ∈ Φ.paramOpen ×ˢ Φ.leafOpen := hBC_V h1_mem.1
        have hV2 : sliceMap (c', Fin.init ξ'₂) ∈ Φ.paramOpen ×ˢ Φ.leafOpen := hBC_V h2_mem.1
        rw [hslice_eq] at hV1 hV2
        have hstep1 := (hΨ_step _ h1_mem.1 _ h1_mem.2).2.2.2.2.piecewiseHorizontalJoinedIn.mono
          (inter_subset_right.trans hWU) fun x hx ↦ by
            rw [Submodule.span_le]; rintro _ ⟨_, rfl⟩; exact hZD x hx.2
        have hstep2 := (hΨ_step _ h2_mem.1 _ h2_mem.2).2.2.2.2.piecewiseHorizontalJoinedIn.mono
          (inter_subset_right.trans hWU) fun x hx ↦ by
            rw [Submodule.span_le]; rintro _ ⟨_, rfl⟩; exact hZD x hx.2
        have hleaf_join : PiecewiseHorizontalJoinedIn U D
            (g (c', Fin.init ξ'₁)) (g (c', Fin.init ξ'₂)) := by
          change PiecewiseHorizontalJoinedIn U D
            (Φ.toFun (sliceMap (c', Fin.init ξ'₁))) (Φ.toFun (sliceMap (c', Fin.init ξ'₂)))
          rw [hslice_eq]
          exact Φ.horizontalJoined (c₀ + A (c', 0)) hV1.1 (Fin.init ξ'₁) hV1.2 (Fin.init ξ'₂) hV2.2
        exact (hstep1.symm.trans hleaf_join).trans hstep2 }
  refine ⟨Φ', ?_, fun y hy ↦ ?_⟩
  · change Ψ (0, baseLeaf') = p₀
    simp only [Ψ, Function.comp_apply, heCoord_base, hΨ_zero (0, ξ₀) hz₀_BC, hg₀]
  · have hyΘ : y ∈ Θ.target := hΘ'_target hy
    have hΨy : Ψ (Θ.symm y) = y := hΘ ▸ Θ.right_inv hyΘ
    exact hΨy ▸ (hΨ_maps (hΘsub (Θ.map_target hyΘ))).1

/-- **Transversal vector field dimension-raising step (`k ↦ k + 1`)**: constructs a `C^(r+1)`
foliated horizontal chart of slice dimension `k + 1` centered at `p₀` with target inside
`Φ.targetOpen` from a local horizontal field `Z` transversal to `Φ.leafTangentSubspace p₀`. -/
noncomputable def stepSucc
    (Φ : FoliatedHorizontalChart E r U D k) (hk : k < Module.finrank ℝ E)
    {p₀ : E} (hp₀ : p₀ ∈ Φ.targetOpen) {W : Set E} (hW : IsOpen W) (hp₀W : p₀ ∈ W) (hWU : W ⊆ U)
    (Z : E → E) (hZ : ContDiffOn ℝ (r + 1) Z W) (hZD : ∀ x ∈ W, Z x ∈ D x)
    (htrans : Z p₀ ∉ Φ.leafTangentSubspace p₀) :
    FoliatedHorizontalChart E r U D (k + 1) :=
  Classical.choose (Φ.exists_stepSucc hk hp₀ hW hp₀W hWU Z hZ hZD htrans)

/-- The base point of `FoliatedHorizontalChart.stepSucc` is `p₀`. -/
@[simp]
theorem stepSucc_basePoint
    (Φ : FoliatedHorizontalChart E r U D k) (hk : k < Module.finrank ℝ E)
    {p₀ : E} (hp₀ : p₀ ∈ Φ.targetOpen) {W : Set E} (hW : IsOpen W) (hp₀W : p₀ ∈ W) (hWU : W ⊆ U)
    (Z : E → E) (hZ : ContDiffOn ℝ (r + 1) Z W) (hZD : ∀ x ∈ W, Z x ∈ D x)
    (htrans : Z p₀ ∉ Φ.leafTangentSubspace p₀) :
    (Φ.stepSucc hk hp₀ hW hp₀W hWU Z hZ hZD htrans).basePoint = p₀ :=
  (Classical.choose_spec (Φ.exists_stepSucc hk hp₀ hW hp₀W hWU Z hZ hZD htrans)).1

/-- The target open set of `FoliatedHorizontalChart.stepSucc` is contained in `Φ.targetOpen`. -/
theorem stepSucc_targetOpen_subset
    (Φ : FoliatedHorizontalChart E r U D k) (hk : k < Module.finrank ℝ E)
    {p₀ : E} (hp₀ : p₀ ∈ Φ.targetOpen) {W : Set E} (hW : IsOpen W) (hp₀W : p₀ ∈ W) (hWU : W ⊆ U)
    (Z : E → E) (hZ : ContDiffOn ℝ (r + 1) Z W) (hZD : ∀ x ∈ W, Z x ∈ D x)
    (htrans : Z p₀ ∉ Φ.leafTangentSubspace p₀) :
    (Φ.stepSucc hk hp₀ hW hp₀W hWU Z hZ hZD htrans).targetOpen ⊆ Φ.targetOpen :=
  (Classical.choose_spec (Φ.exists_stepSucc hk hp₀ hW hp₀W hWU Z hZ hZD htrans)).2

/-- Construct a `C^(r+1)` foliated horizontal chart of slice dimension `k` directly from an
injective `C^(r+1)` coordinate map `f` with invertible Fréchet derivative on `paramOpen ×ˢ leafOpen`
mapping into `U` with `D`-horizontally connected `c`-slices. -/
noncomputable def ofCoordinateMap
    (hk : k ≤ Module.finrank ℝ E)
    {paramOpen : Set (Fin (Module.finrank ℝ E - k) → ℝ)} (hparam : IsOpen paramOpen)
    {leafOpen : Set (Fin k → ℝ)} (hleaf : IsOpen leafOpen)
    {c₀ : Fin (Module.finrank ℝ E - k) → ℝ} (hc₀ : c₀ ∈ paramOpen)
    {ξ₀ : Fin k → ℝ} (hξ₀ : ξ₀ ∈ leafOpen)
    {f : (Fin (Module.finrank ℝ E - k) → ℝ) × (Fin k → ℝ) → E}
    (hf : ContDiffOn ℝ (r + 1) f (paramOpen ×ˢ leafOpen))
    (hf_inj : InjOn f (paramOpen ×ˢ leafOpen))
    (hf_inv : ∀ x ∈ paramOpen ×ˢ leafOpen, (fderiv ℝ f x).IsInvertible)
    (hf_maps : MapsTo f (paramOpen ×ˢ leafOpen) U)
    (hslice : ∀ c ∈ paramOpen, ∀ ξ₁ ∈ leafOpen, ∀ ξ₂ ∈ leafOpen,
      PiecewiseHorizontalJoinedIn U D (f (c, ξ₁)) (f (c, ξ₂))) :
    FoliatedHorizontalChart E r U D k :=
  let s := paramOpen ×ˢ leafOpen
  let hs : IsOpen s := hparam.prod hleaf
  let invF : E → (Fin (Module.finrank ℝ E - k) → ℝ) × (Fin k → ℝ) := by
    classical
    exact fun y ↦ if hy : y ∈ f '' s then Classical.choose hy else (c₀, ξ₀)
  have hinvF_spec : ∀ {y : E}, y ∈ f '' s → invF y ∈ s ∧ f (invF y) = y := fun {y} hy ↦ by
    dsimp only [invF]; split_ifs; exact Classical.choose_spec hy
  { paramOpen := paramOpen
    leafOpen := leafOpen
    baseParam := c₀
    baseLeaf := ξ₀
    targetOpen := f '' s
    toFun := f
    invFun := invF
    isOpen_paramOpen := hparam
    isOpen_leafOpen := hleaf
    isOpen_targetOpen := by
      rw [isOpen_iff_mem_nhds]
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨e, he⟩ := hf_inv x hx
      obtain ⟨Θ, hΘ, hxΘ, hΘsub, -⟩ :=
        TauCeti.ContDiffOn.exists_openPartialHomeomorph hf hs hx (by simp) he
      refine mem_of_superset (Θ.open_target.mem_nhds (hΘ ▸ Θ.map_source hxΘ)) fun w hw ↦
        ⟨Θ.symm w, hΘsub (Θ.map_target hw), hΘ ▸ Θ.right_inv hw⟩
    baseParam_mem := hc₀
    baseLeaf_mem := hξ₀
    contDiffOn_toFun := hf
    contDiffOn_invFun := fun y hy ↦ by
      obtain ⟨hx, hfx⟩ := hinvF_spec hy
      obtain ⟨e, he⟩ := hf_inv (invF y) hx
      obtain ⟨Θ, hΘ, hxΘ, hΘsub, hΘinv⟩ :=
        TauCeti.ContDiffOn.exists_openPartialHomeomorph hf hs hx (by simp) he
      have hyΘ : y ∈ Θ.target := hfx ▸ hΘ ▸ Θ.map_source hxΘ
      have hev : invF =ᶠ[𝓝 y] Θ.symm := by
        filter_upwards [Θ.open_target.mem_nhds hyΘ] with w hw
        have hw_s : Θ.symm w ∈ s := hΘsub (Θ.map_target hw)
        have hfw : f (Θ.symm w) = w := hΘ ▸ Θ.right_inv hw
        obtain ⟨hw_inv, hfw_inv⟩ := hinvF_spec ⟨Θ.symm w, hw_s, hfw⟩
        exact hf_inj hw_inv hw_s (hfw_inv.trans hfw.symm)
      exact ((hΘinv.contDiffAt (Θ.open_target.mem_nhds hyΘ)).congr_of_eventuallyEq
        hev).contDiffWithinAt
    mapsTo_toFun_target := fun x hx ↦ ⟨x, hx, rfl⟩
    mapsTo_invFun := fun _ hy ↦ (hinvF_spec hy).1
    left_inv' := fun x hx ↦
      let ⟨hmem, heq⟩ := hinvF_spec ⟨x, hx, rfl⟩
      hf_inj hmem hx heq
    right_inv' := fun _ hy ↦ (hinvF_spec hy).2
    mapsTo_toFun := hf_maps
    hk_le := hk
    horizontalJoined := hslice }

/-- The target open set of `FoliatedHorizontalChart.ofCoordinateMap` is
`f '' (paramOpen ×ˢ leafOpen)`. -/
@[simp]
theorem ofCoordinateMap_targetOpen (hk : k ≤ Module.finrank ℝ E)
    {paramOpen : Set (Fin (Module.finrank ℝ E - k) → ℝ)} (hparam : IsOpen paramOpen)
    {leafOpen : Set (Fin k → ℝ)} (hleaf : IsOpen leafOpen)
    {c₀ : Fin (Module.finrank ℝ E - k) → ℝ} (hc₀ : c₀ ∈ paramOpen)
    {ξ₀ : Fin k → ℝ} (hξ₀ : ξ₀ ∈ leafOpen)
    {f : (Fin (Module.finrank ℝ E - k) → ℝ) × (Fin k → ℝ) → E}
    (hf : ContDiffOn ℝ (r + 1) f (paramOpen ×ˢ leafOpen))
    (hf_inj : InjOn f (paramOpen ×ˢ leafOpen))
    (hf_inv : ∀ x ∈ paramOpen ×ˢ leafOpen, (fderiv ℝ f x).IsInvertible)
    (hf_maps : MapsTo f (paramOpen ×ˢ leafOpen) U)
    (hslice : ∀ c ∈ paramOpen, ∀ ξ₁ ∈ leafOpen, ∀ ξ₂ ∈ leafOpen,
      PiecewiseHorizontalJoinedIn U D (f (c, ξ₁)) (f (c, ξ₂))) :
    (ofCoordinateMap hk hparam hleaf hc₀ hξ₀ hf hf_inj hf_inv hf_maps hslice).targetOpen =
      f '' (paramOpen ×ˢ leafOpen) := rfl

/-- The base point of `FoliatedHorizontalChart.ofCoordinateMap` is `f (c₀, ξ₀)`. -/
@[simp]
theorem ofCoordinateMap_basePoint (hk : k ≤ Module.finrank ℝ E)
    {paramOpen : Set (Fin (Module.finrank ℝ E - k) → ℝ)} (hparam : IsOpen paramOpen)
    {leafOpen : Set (Fin k → ℝ)} (hleaf : IsOpen leafOpen)
    {c₀ : Fin (Module.finrank ℝ E - k) → ℝ} (hc₀ : c₀ ∈ paramOpen)
    {ξ₀ : Fin k → ℝ} (hξ₀ : ξ₀ ∈ leafOpen)
    {f : (Fin (Module.finrank ℝ E - k) → ℝ) × (Fin k → ℝ) → E}
    (hf : ContDiffOn ℝ (r + 1) f (paramOpen ×ˢ leafOpen))
    (hf_inj : InjOn f (paramOpen ×ˢ leafOpen))
    (hf_inv : ∀ x ∈ paramOpen ×ˢ leafOpen, (fderiv ℝ f x).IsInvertible)
    (hf_maps : MapsTo f (paramOpen ×ˢ leafOpen) U)
    (hslice : ∀ c ∈ paramOpen, ∀ ξ₁ ∈ leafOpen, ∀ ξ₂ ∈ leafOpen,
      PiecewiseHorizontalJoinedIn U D (f (c, ξ₁)) (f (c, ξ₂))) :
    (ofCoordinateMap hk hparam hleaf hc₀ hξ₀ hf hf_inj hf_inv hf_maps hslice).basePoint =
      f (c₀, ξ₀) := rfl

/-- Smoothness, target inclusion, immersion injectivity, and tangent-range identification for
the `c₀`-slice map `ξ ↦ Φ.toFun (c₀, ξ)` of a foliated horizontal chart `Φ`. -/
theorem leafSlice_props (Φ : FoliatedHorizontalChart E r U D k)
    {c₀ : Fin (Module.finrank ℝ E - k) → ℝ} (hc : c₀ ∈ Φ.paramOpen) :
    ContDiffOn ℝ (r + 1) (fun ξ ↦ Φ.toFun (c₀, ξ)) Φ.leafOpen ∧
    MapsTo (fun ξ ↦ Φ.toFun (c₀, ξ)) Φ.leafOpen Φ.targetOpen ∧
    (∀ ξ ∈ Φ.leafOpen, Function.Injective (fderiv ℝ (fun ξ ↦ Φ.toFun (c₀, ξ)) ξ)) ∧
    ∀ ξ ∈ Φ.leafOpen,
      LinearMap.range (fderiv ℝ (fun ξ ↦ Φ.toFun (c₀, ξ)) ξ).toLinearMap =
        Φ.leafTangentSubspace (Φ.toFun (c₀, ξ)) := by
  let φ : (Fin k → ℝ) → E := fun ξ ↦ Φ.toFun (c₀, ξ)
  have hfderiv : ∀ ξ ∈ Φ.leafOpen, fderiv ℝ φ ξ =
      (fderiv ℝ Φ.toFun (c₀, ξ)).comp
        (ContinuousLinearMap.inr ℝ (Fin (Module.finrank ℝ E - k) → ℝ) (Fin k → ℝ)) :=
    fun ξ hξ ↦ (((Φ.contDiffOn_toFun.differentiableOn (by simp)).differentiableAt
      ((Φ.isOpen_paramOpen.prod Φ.isOpen_leafOpen).mem_nhds
        (show (c₀, ξ) ∈ Φ.paramOpen ×ˢ Φ.leafOpen from ⟨hc, hξ⟩))).hasFDerivAt.comp
      ξ (hasFDerivAt_prodMk_right (𝕜 := ℝ) c₀ ξ)).fderiv
  refine ⟨Φ.contDiffOn_toFun.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun ξ hξ ↦ (⟨hc, hξ⟩ : (c₀, ξ) ∈ Φ.paramOpen ×ˢ Φ.leafOpen)),
    fun ξ hξ ↦ Φ.mapsTo_toFun_target (x := (c₀, ξ)) ⟨hc, hξ⟩,
    fun ξ hξ η₁ η₂ hη ↦ ?_, fun ξ hξ ↦ ?_⟩
  · obtain ⟨e, he⟩ := Φ.fderiv_toFun_isInvertible (x := (c₀, ξ)) ⟨hc, hξ⟩
    rw [hfderiv ξ hξ] at hη
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, ← he] at hη
    exact congrArg Prod.snd (e.injective hη)
  · have hinv : Φ.invFun (φ ξ) = (c₀, ξ) := Φ.left_inv (x := (c₀, ξ)) ⟨hc, hξ⟩
    simp [Φ.leafTangentSubspace_def, hinv, hfderiv ξ hξ, φ]

/-- **Non-involutivity dimension-raising step (`k ↦ k + 1`)**: when `1 ≤ r` and `D` is a
`C^(r+1)` distribution of rank `k` that is not involutive on `Φ.targetOpen`, there exists a
`C^(r+1)` foliated horizontal chart `Φ'` of slice dimension `k + 1` with
`Φ'.targetOpen ⊆ Φ.targetOpen`. -/
theorem stepSucc_of_not_isInvolutive
    (Φ : FoliatedHorizontalChart E r U D k) (hr : 1 ≤ r)
    (hD : TauCeti.IsContMDiffDistribution 𝓘(ℝ, E) ((r : ℕ∞ω) + 1) k D)
    (hni : ¬ TauCeti.IsInvolutiveDistributionOn 𝓘(ℝ, E) D Φ.targetOpen) :
    ∃ Φ' : FoliatedHorizontalChart E r U D (k + 1), Φ'.targetOpen ⊆ Φ.targetOpen := by
  have hk : k < Module.finrank ℝ E := by
    by_contra hk_ge
    have hkeq : k = Module.finrank ℝ E := le_antisymm Φ.hk_le (not_lt.mp hk_ge)
    have hD_top : D = fun _ : E ↦ ⊤ := funext fun x ↦
      Submodule.eq_top_of_finrank_eq ((hD.finrank_eq x).trans hkeq)
    have hinv : TauCeti.IsInvolutiveDistributionOn 𝓘(ℝ, E) D Φ.targetOpen := by
      let s := Φ.targetOpen
      change TauCeti.IsInvolutiveDistributionOn 𝓘(ℝ, E) D s
      rw [hD_top]; exact TauCeti.isInvolutiveDistribution_top.isInvolutiveDistributionOn s
    exact hni hinv
  have htrans_ex : ∃ p₀ ∈ Φ.targetOpen, ¬ (D p₀ ≤ Φ.leafTangentSubspace p₀) := by
    by_contra! hsub
    refine hni (isInvolutiveDistributionOn_of_local_frame (r := r) (k := k) fun p hpT ↦ ?_)
    obtain ⟨Wf, hWf, hpWf, X, hX⟩ := TauCeti.isContMDiffDistribution_iff.mp hD p
    let W₀ := Wf ∩ Φ.targetOpen
    have hW₀ : IsOpen W₀ := hWf.inter Φ.isOpen_targetOpen
    have hpW₀ : p ∈ W₀ := ⟨hpWf, hpT⟩
    have hX₀ := hX.mono (inter_subset_left : W₀ ⊆ Wf)
    refine ⟨W₀, X, hW₀, hpW₀, inter_subset_right, hX₀, fun i j ↦ ?_⟩
    have hDeq : ∀ y ∈ Φ.targetOpen, D y = Φ.leafTangentSubspace y := fun y hy ↦
      Submodule.eq_of_le_of_finrank_eq (hsub y hy)
        ((hD.finrank_eq y).trans (Φ.finrank_leafTangentSubspace hy).symm)
    let c₀ := (Φ.invFun p).1
    let ξ₀ := (Φ.invFun p).2
    have hc : c₀ ∈ Φ.paramOpen := (Φ.mapsTo_invFun hpT).1
    have hξ₀ : ξ₀ ∈ Φ.leafOpen := (Φ.mapsTo_invFun hpT).2
    obtain ⟨hφ_cd, hφ_maps, hφ_inj, hφ_range⟩ := Φ.leafSlice_props hc
    have hφξ₀ : Φ.toFun (c₀, ξ₀) = p := Φ.right_inv hpT
    have hr2 : (2 : ℕ∞) ≤ r + 1 :=
      le_trans (by norm_num : (2 : ℕ∞) ≤ 1 + 1) (add_le_add hr le_rfl)
    have hcoe : ((r + 1 : ℕ∞) : ℕ∞ω) = (r : ℕ∞ω) + 1 := WithTop.coe_add r 1
    have hXi : ContDiffOn ℝ (r + 1) (fun y ↦ (X i y : E)) W₀ :=
      hcoe.symm ▸ contMDiffOn_vectorSpace_iff_contDiffOn.mp (hX₀.contMDiffOn i)
    have hXj : ContDiffOn ℝ (r + 1) (fun y ↦ (X j y : E)) W₀ :=
      hcoe.symm ▸ contMDiffOn_vectorSpace_iff_contDiffOn.mp (hX₀.contMDiffOn j)
    have hmem := contDiffOn_lieBracket_mem_range_fderiv hr2 Φ.isOpen_leafOpen
      (hcoe.symm ▸ hφ_cd) hφ_inj hW₀ hXi hXj
      (fun z hz hzW ↦ by
        rw [hφ_range z hz, ← hDeq _ (hφ_maps hz)]
        exact hX₀.isSubbundleFrameOn.apply_mem i hzW)
      (fun z hz hzW ↦ by
        rw [hφ_range z hz, ← hDeq _ (hφ_maps hz)]
        exact hX₀.isSubbundleFrameOn.apply_mem j hzW)
      hξ₀ (hφξ₀.symm ▸ hpW₀)
    rw [hφ_range ξ₀ hξ₀, hφξ₀, ← hDeq p hpT] at hmem
    exact hmem
  obtain ⟨p₀, hp₀, hnot_le⟩ := htrans_ex
  obtain ⟨v, hvD, hv_not⟩ := not_le_iff_exists_mem_notMem.mp hnot_le
  obtain ⟨W₀, hW₀, hp₀W₀, Z, hZ, hZD, hZp₀⟩ :=
    hD.exists_contMDiffOn_apply_eq (x := p₀) ⟨v, hvD⟩
  let W := W₀ ∩ Φ.targetOpen
  have hW : IsOpen W := hW₀.inter Φ.isOpen_targetOpen
  have hp₀W : p₀ ∈ W := ⟨hp₀W₀, hp₀⟩
  have hWU : W ⊆ U := fun _ hx ↦ Φ.mem_domain_of_mem_targetOpen hx.2
  let Z₀ : E → E := fun y ↦ (Z y : E)
  have hZ_cd : ContDiffOn ℝ (r + 1) Z₀ W := by
    have hcoe : ((r + 1 : ℕ∞) : ℕ∞ω) = (r : ℕ∞ω) + 1 := WithTop.coe_add r 1
    exact hcoe.symm ▸ (contMDiffOn_vectorSpace_iff_contDiffOn.mp hZ).mono inter_subset_left
  have hZ₀p₀ : Z₀ p₀ = v := hZp₀
  exact ⟨Φ.stepSucc hk hp₀ hW hp₀W hWU Z₀ hZ_cd (fun x hx ↦ hZD x hx.1)
      (by simpa [hZ₀p₀] using hv_not),
    Φ.stepSucc_targetOpen_subset hk hp₀ hW hp₀W hWU Z₀ hZ_cd
      (fun x hx ↦ hZD x hx.1) (by simpa [hZ₀p₀] using hv_not)⟩

/-- **Coordinate-map dimension-raising step (`k ↦ k + 1`)**: given an injective `C^(r+1)`
coordinate map `f` (`1 ≤ r`) with invertible derivative on `paramOpen ×ˢ leafOpen` and
`D`-connected `c`-slices, non-involutivity of `D` on `f '' (paramOpen ×ˢ leafOpen)` produces a
`C^(r+1)` foliated chart of slice dimension `k + 1` inside `f '' (paramOpen ×ˢ leafOpen)`. -/
theorem stepSucc_of_coordinateMap (hr : 1 ≤ r) (hk : k ≤ Module.finrank ℝ E)
    {paramOpen : Set (Fin (Module.finrank ℝ E - k) → ℝ)} (hparam : IsOpen paramOpen)
    {leafOpen : Set (Fin k → ℝ)} (hleaf : IsOpen leafOpen)
    {c₀ : Fin (Module.finrank ℝ E - k) → ℝ} (hc₀ : c₀ ∈ paramOpen)
    {ξ₀ : Fin k → ℝ} (hξ₀ : ξ₀ ∈ leafOpen)
    {f : (Fin (Module.finrank ℝ E - k) → ℝ) × (Fin k → ℝ) → E}
    (hf : ContDiffOn ℝ (r + 1) f (paramOpen ×ˢ leafOpen))
    (hf_inj : InjOn f (paramOpen ×ˢ leafOpen))
    (hf_inv : ∀ x ∈ paramOpen ×ˢ leafOpen, (fderiv ℝ f x).IsInvertible)
    (hf_maps : MapsTo f (paramOpen ×ˢ leafOpen) U)
    (hslice : ∀ c ∈ paramOpen, ∀ ξ₁ ∈ leafOpen, ∀ ξ₂ ∈ leafOpen,
      PiecewiseHorizontalJoinedIn U D (f (c, ξ₁)) (f (c, ξ₂)))
    (hD : TauCeti.IsContMDiffDistribution 𝓘(ℝ, E) ((r : ℕ∞ω) + 1) k D)
    (hni : ¬ TauCeti.IsInvolutiveDistributionOn 𝓘(ℝ, E) D (f '' (paramOpen ×ˢ leafOpen))) :
    ∃ Φ' : FoliatedHorizontalChart E r U D (k + 1),
      Φ'.targetOpen ⊆ f '' (paramOpen ×ˢ leafOpen) :=
  (ofCoordinateMap hk hparam hleaf hc₀ hξ₀ hf hf_inj hf_inv hf_maps
    hslice).stepSucc_of_not_isInvolutive hr hD hni

/-- If `bracketGeneratedSubmodule U D (Φ.toFun (c₀, ξ₀)) = ⊤` and `k < Module.finrank ℝ E`, some
point `Φ.toFun (c₀, ξ₁)` on the same `c₀`-leaf admits a smooth local horizontal section `Z`
transversal to `Φ.leafTangentSubspace (Φ.toFun (c₀, ξ₁))`. -/
theorem exists_transversal_on_leaf_of_bracketGenerating
    (Φ : FoliatedHorizontalChart E ⊤ U D k) (hk : k < Module.finrank ℝ E)
    {c₀ : Fin (Module.finrank ℝ E - k) → ℝ} (hc : c₀ ∈ Φ.paramOpen)
    {ξ₀ : Fin k → ℝ} (hξ₀ : ξ₀ ∈ Φ.leafOpen)
    (hp_top : bracketGeneratedSubmodule U D (Φ.toFun (c₀, ξ₀)) = ⊤) :
    ∃ (ξ₁ : Fin k → ℝ) (_ : ξ₁ ∈ Φ.leafOpen) (W : Set E) (_ : IsOpen W)
      (_ : Φ.toFun (c₀, ξ₁) ∈ W) (_ : W ⊆ U) (Z : E → E),
      ContDiffOn ℝ ∞ Z W ∧ (∀ x ∈ W, Z x ∈ D x) ∧
        Z (Φ.toFun (c₀, ξ₁)) ∉ Φ.leafTangentSubspace (Φ.toFun (c₀, ξ₁)) := by
  by_contra! htan
  obtain ⟨hφ_raw, hφ_maps, hφ_inj, hφ_range⟩ := Φ.leafSlice_props hc
  have hle := bracketGeneratedSubmodule_le_range_fderiv (U := U) Φ.isOpen_targetOpen
    (D := D) Φ.isOpen_leafOpen (hφ_raw.of_le le_self_add) hφ_maps hφ_inj
    (fun W hW hWT Z hZ hZD ξ hξ hξW ↦ by
      rw [hφ_range ξ hξ]
      exact htan ξ hξ W hW hξW (fun _ hx ↦ Φ.mem_domain_of_mem_targetOpen (hWT hx)) Z hZ hZD)
    hξ₀
  rw [hp_top, hφ_range ξ₀ hξ₀] at hle
  have hdim : Module.finrank ℝ E = k := by
    rw [← finrank_top ℝ E, ← top_le_iff.mp hle]
    exact Φ.finrank_leafTangentSubspace (Φ.mapsTo_toFun_target (x := (c₀, ξ₀)) ⟨hc, hξ₀⟩)
  omega

/-- **Hörmander bracket-generating dimension-raising step (`k ↦ k + 1`)**: when `k < finrank ℝ E`
and `D` satisfies `bracketGeneratedSubmodule U D p = ⊤` at some point `p ∈ Φ.targetOpen` for a
smooth (`r = ⊤`) foliated horizontal chart `Φ`, there exists a smooth foliated horizontal chart
`Φ'` of slice dimension `k + 1` with `Φ'.targetOpen ⊆ Φ.targetOpen`. -/
theorem stepSucc_of_isBracketGenerating
    (Φ : FoliatedHorizontalChart E ⊤ U D k) (hk : k < Module.finrank ℝ E)
    (hbg : ∃ p ∈ Φ.targetOpen, bracketGeneratedSubmodule U D p = ⊤) :
    ∃ Φ' : FoliatedHorizontalChart E ⊤ U D (k + 1), Φ'.targetOpen ⊆ Φ.targetOpen := by
  obtain ⟨p, hp, hp_top⟩ := hbg
  have hp_eq : Φ.toFun ((Φ.invFun p).1, (Φ.invFun p).2) = p := Φ.right_inv hp
  obtain ⟨ξ₁, hξ₁, W, hW, hp₀W, hWU, Z, hZ, hZD, htrans⟩ :=
    Φ.exists_transversal_on_leaf_of_bracketGenerating hk
      (Φ.mapsTo_invFun hp).1 (Φ.mapsTo_invFun hp).2 (hp_eq.symm ▸ hp_top)
  have hZ' : ContDiffOn ℝ ((⊤ : ℕ∞) + 1) Z W := contDiffOn_coe_top_add_one hZ
  have hp₀ : Φ.toFun ((Φ.invFun p).1, ξ₁) ∈ Φ.targetOpen :=
    Φ.mapsTo_toFun_target ⟨(Φ.mapsTo_invFun hp).1, hξ₁⟩
  exact ⟨Φ.stepSucc hk hp₀ hW hp₀W hWU Z hZ' hZD htrans,
    Φ.stepSucc_targetOpen_subset hk hp₀ hW hp₀W hWU Z hZ' hZD htrans⟩

/-- Leaf-sliding companion to `FoliatedHorizontalChart.stepSucc`: constructs a `(k + 1)`-slice
chart `Φ'`, an open neighborhood `S ⊆ Φ.targetOpen` of `Φ.basePoint`, and a continuous leaf-shift
`σ : E → E` mapping `S` into `Φ'.targetOpen` with `PiecewiseHorizontalJoinedIn U D y (σ y)`. -/
theorem exists_leafSlide_stepSucc
    (Φ : FoliatedHorizontalChart E r U D k) (hk : k < Module.finrank ℝ E)
    {ξ₁ : Fin k → ℝ} (hξ₁ : ξ₁ ∈ Φ.leafOpen)
    {W : Set E} (hW : IsOpen W) (hp₀W : Φ.toFun (Φ.baseParam, ξ₁) ∈ W) (hWU : W ⊆ U)
    (Z : E → E) (hZ : ContDiffOn ℝ (r + 1) Z W) (hZD : ∀ x ∈ W, Z x ∈ D x)
    (htrans : Z (Φ.toFun (Φ.baseParam, ξ₁)) ∉ Φ.leafTangentSubspace (Φ.toFun (Φ.baseParam, ξ₁))) :
    ∃ (Φ' : FoliatedHorizontalChart E r U D (k + 1)) (S : Set E) (σ : E → E),
      IsOpen S ∧ Φ.basePoint ∈ S ∧ S ⊆ Φ.targetOpen ∧
      ContinuousOn σ S ∧ MapsTo σ S Φ'.targetOpen ∧ σ Φ.basePoint = Φ'.basePoint ∧
      ∀ y ∈ S, PiecewiseHorizontalJoinedIn U D y (σ y) := by
  have hp₀ : Φ.toFun (Φ.baseParam, ξ₁) ∈ Φ.targetOpen :=
    Φ.mapsTo_toFun_target ⟨Φ.baseParam_mem, hξ₁⟩
  let Φ' := Φ.stepSucc hk hp₀ hW hp₀W hWU Z hZ hZD htrans
  have hΦ'_base : Φ'.basePoint = Φ.toFun (Φ.baseParam, ξ₁) :=
    Φ.stepSucc_basePoint hk hp₀ hW hp₀W hWU Z hZ hZD htrans
  let shift : E → Fin k → ℝ := fun y ↦ (Φ.invFun y).2 - Φ.baseLeaf + ξ₁
  let σ : E → E := fun y ↦ Φ.toFun ((Φ.invFun y).1, shift y)
  have hinv_cont : ContinuousOn Φ.invFun Φ.targetOpen := Φ.contDiffOn_invFun.continuousOn
  have hshift_cont : ContinuousOn shift Φ.targetOpen :=
    ((continuous_snd.comp_continuousOn hinv_cont).sub continuousOn_const).add continuousOn_const
  let S₀ : Set E := Φ.targetOpen ∩ shift ⁻¹' Φ.leafOpen
  have hS₀_open : IsOpen S₀ :=
    hshift_cont.isOpen_inter_preimage Φ.isOpen_targetOpen Φ.isOpen_leafOpen
  have hσ_cont : ContinuousOn σ S₀ :=
    Φ.contDiffOn_toFun.continuousOn.comp
      ((continuous_fst.comp_continuousOn (hinv_cont.mono inter_subset_left)).prodMk
        (hshift_cont.mono inter_subset_left))
      fun y hy ↦ ⟨(Φ.mapsTo_invFun hy.1).1, hy.2⟩
  let S : Set E := S₀ ∩ σ ⁻¹' Φ'.targetOpen
  have hS_open : IsOpen S := hσ_cont.isOpen_inter_preimage hS₀_open Φ'.isOpen_targetOpen
  have hσ_base : σ Φ.basePoint = Φ'.basePoint := by simp [σ, shift, Φ.invFun_basePoint, hΦ'_base]
  have hbase_S : Φ.basePoint ∈ S :=
    ⟨⟨Φ.basePoint_mem_targetOpen, by simp [shift, Φ.invFun_basePoint, hξ₁]⟩,
      show σ Φ.basePoint ∈ Φ'.targetOpen by rw [hσ_base]; exact Φ'.basePoint_mem_targetOpen⟩
  refine ⟨Φ', S, σ, hS_open, hbase_S, inter_subset_left.trans inter_subset_left,
    hσ_cont.mono inter_subset_left, fun _ hy ↦ hy.2, hσ_base, fun y hy ↦ ?_⟩
  have hyT : y ∈ Φ.targetOpen := hy.1.1
  have hy_eq : Φ.toFun ((Φ.invFun y).1, (Φ.invFun y).2) = y := Φ.right_inv hyT
  simpa [hy_eq] using Φ.horizontalJoined (Φ.invFun y).1 (Φ.mapsTo_invFun hyT).1
    (Φ.invFun y).2 (Φ.mapsTo_invFun hyT).2 (shift y) hy.1.2

/-- When the slice dimension `k` equals `Module.finrank ℝ E`, the parameter space has dimension
zero and any two points `p, q ∈ Φ.targetOpen` are horizontally joined in `U`. -/
theorem joined_of_finrank_eq
    (Φ : FoliatedHorizontalChart E r U D k) (hk : k = Module.finrank ℝ E)
    {p q : E} (hp : p ∈ Φ.targetOpen) (hq : q ∈ Φ.targetOpen) :
    PiecewiseHorizontalJoinedIn U D p q := by
  have hsub0 : Module.finrank ℝ E - k = 0 := by omega
  have hp_par : (Φ.invFun p).1 = Φ.baseParam := funext fun i ↦ Fin.elim0 (Fin.cast hsub0 i)
  have hq_par : (Φ.invFun q).1 = Φ.baseParam := funext fun i ↦ Fin.elim0 (Fin.cast hsub0 i)
  have hp_eq : Φ.toFun (Φ.baseParam, (Φ.invFun p).2) = p := hp_par ▸ Φ.right_inv hp
  have hq_eq : Φ.toFun (Φ.baseParam, (Φ.invFun q).2) = q := hq_par ▸ Φ.right_inv hq
  rw [← hp_eq, ← hq_eq]
  exact Φ.horizontalJoined Φ.baseParam Φ.baseParam_mem
    (Φ.invFun p).2 (Φ.mapsTo_invFun hp).2 (Φ.invFun q).2 (Φ.mapsTo_invFun hq).2

end FoliatedHorizontalChart

end FoliatedDimensionRaising

end Manifold

end
