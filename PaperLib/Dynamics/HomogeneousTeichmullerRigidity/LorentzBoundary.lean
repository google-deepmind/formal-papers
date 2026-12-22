module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.CayleyModel

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Boundary Rigidity, Basepoint Stabilizers, and Stereographic Actions of `O⁺(n, 1)`

This module establishes the boundary and stabilizer foundations for the orthochronous Lorentz
group `TauCeti.OrthochronousLorentz` and its orientation-preserving subgroup
`TauCeti.SpecialOrthochronousLorentz`:

- **Boundary rigidity**: `OrthochronousLorentz.eq_one_of_smul_sphere_eq` and
  `OrthochronousLorentz.ext_on_sphere` (for `2 ≤ Module.finrank ℝ V`).
- **Compact basepoint stabilizers `K`**: `lorentzBaseStabilizer`, `specialLorentzBaseStabilizer`,
  `lorentzBaseStabilizerMulEquiv`, `isCompact_lorentzBaseStabilizer`, and
  `isCompact_specialLorentzBaseStabilizer`.
- **Transitivity on the visual sphere**: `OrthochronousLorentz.exists_smul_sphere_eq` and
  `SpecialOrthochronousLorentz.exists_smul_sphere_eq`.
- **Stereographic actions and `∞`-stabilizers**: group laws for `lorentzSimilarity` and
  `lorentzUnitInversion`, explicit boundary actions on `sphereInfinity`, `sphereZero`, and
  `stereoToSphere`, and the characterization `smul_sphereInfinity_eq_iff`.
-/

@[expose] public section

noncomputable section

open Filter Manifold Metric Set Topology
open scoped InnerProductSpace

namespace TauCeti

/-! ### 1. Boundary Rigidity, Basepoint Stabilizers `K`, and Sphere Transitivity -/

section BoundaryRigidityAndK

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem unit_smul_norm {x : V} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- If `2 ≤ Module.finrank ℝ V`, an element of `O⁺(V)` fixing every point of
`Metric.sphere (0 : V) 1` is the identity. -/
theorem OrthochronousLorentz.eq_one_of_smul_sphere_eq (hdim : 2 ≤ Module.finrank ℝ V)
    {g : OrthochronousLorentz V} (h : ∀ θ : Metric.sphere (0 : V) 1, g • θ = θ) : g = 1 := by
  have _ : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨e₁, he₁⟩ := exists_ne (0 : V)
  have hex_v : ∃ v : V, v ∉ (ℝ ∙ e₁) := by
    by_contra hall
    push Not at hall
    have h1 : Module.finrank ℝ (ℝ ∙ e₁) = 1 := finrank_span_singleton he₁
    rw [Submodule.eq_top_iff'.mpr hall, finrank_top] at h1
    omega
  obtain ⟨v, hv⟩ := hex_v
  have hv0 : v ≠ 0 := fun h0 ↦ hv (h0 ▸ Submodule.zero_mem _)
  let θ₁ : Metric.sphere (0 : V) 1 :=
    ⟨‖e₁‖⁻¹ • e₁, mem_sphere_zero_iff_norm.mpr (unit_smul_norm he₁)⟩
  let θ₂ : Metric.sphere (0 : V) 1 :=
    ⟨-(θ₁ : V), by
      rw [mem_sphere_zero_iff_norm, norm_neg]; exact mem_sphere_zero_iff_norm.mp θ₁.property⟩
  let θ₃ : Metric.sphere (0 : V) 1 :=
    ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr (unit_smul_norm hv0)⟩
  have hθ12 : θ₁ ≠ θ₂ := fun heq ↦ by
    have hval : (θ₁ : V) = -(θ₁ : V) := congrArg Subtype.val heq
    have h2 : (2 : ℝ) • (θ₁ : V) = 0 := by
      rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hval
    have h1 : ‖(θ₁ : V)‖ = 1 := mem_sphere_zero_iff_norm.mp θ₁.property
    rw [(smul_eq_zero.mp h2).resolve_left two_ne_zero, norm_zero] at h1
    exact zero_ne_one h1
  have hθ31 : θ₃ ≠ θ₁ := fun heq ↦ hv <| by
    have hval : ‖v‖⁻¹ • v = ‖e₁‖⁻¹ • e₁ := congrArg Subtype.val heq
    refine Submodule.mem_span_singleton.mpr ⟨‖v‖ * ‖e₁‖⁻¹, ?_⟩
    rw [mul_smul, ← hval, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv0), one_smul]
  have hθ32 : θ₃ ≠ θ₂ := fun heq ↦ hv <| by
    have hval : ‖v‖⁻¹ • v = -(‖e₁‖⁻¹ • e₁) := congrArg Subtype.val heq
    refine Submodule.mem_span_singleton.mpr ⟨-(‖v‖ * ‖e₁‖⁻¹), ?_⟩
    rw [neg_smul, mul_smul, ← smul_neg, ← hval, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv0), one_smul]
  have hscale : ∀ θ : Metric.sphere (0 : V) 1,
      g (1, (θ : V)) = (g (1, (θ : V))).1 • (1, (θ : V)) := fun θ ↦ by
    have hl := g.lightlike_smul_sphere θ
    rw [h θ] at hl
    have h1 := congrArg ((g (1, (θ : V))).1 • ·) hl.symm
    rwa [smul_smul, mul_inv_cancel₀ (g.lightlike_time_pos θ).ne', one_smul] at h1
  have hmul_one : ∀ a b : Metric.sphere (0 : V) 1, a ≠ b →
      (g (1, (a : V))).1 * (g (1, (b : V))).1 = 1 := fun a b hab ↦ by
    have hpair := g.lorentzForm_map (1, (a : V)) (1, (b : V))
    rw [hscale a, hscale b, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul] at hpair
    have hne : lorentzForm ((1 : ℝ), (a : V)) ((1 : ℝ), (b : V)) ≠ 0 := by
      rw [lorentzForm_apply, one_mul]
      intro hzero
      have hsq : ‖(a : V) - (b : V)‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp a.property, mem_sphere_zero_iff_norm.mp
            b.property]
        linarith
      exact hab (Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))))
    have hfac : ((g (1, (a : V))).1 * (g (1, (b : V))).1 - 1) *
        lorentzForm ((1 : ℝ), (a : V)) ((1 : ℝ), (b : V)) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hne)
  have hc12 := hmul_one θ₁ θ₂ hθ12
  have hc13 := hmul_one θ₁ θ₃ hθ31.symm
  have hc23 := hmul_one θ₂ θ₃ hθ32.symm
  have hc2_one : (g (1, (θ₂ : V))).1 = 1 := by
    have h23 : (g (1, (θ₂ : V))).1 = (g (1, (θ₃ : V))).1 :=
      mul_left_cancel₀ (g.lightlike_time_pos θ₁).ne' (hc12.trans hc13.symm)
    rw [← h23] at hc23
    nlinarith [g.lightlike_time_pos θ₂]
  have hfix_light : ∀ θ : Metric.sphere (0 : V) 1,
      g (1, (θ : V)) = (1, (θ : V)) := fun θ ↦ by
    have hc : (g (1, (θ : V))).1 = 1 := by
      by_cases hθ : θ = θ₂
      · rw [hθ, hc2_one]
      · have hp := hmul_one θ θ₂ hθ; rwa [hc2_one, mul_one] at hp
    rw [hscale θ, hc, one_smul]
  have hfix_base : g (1, 0) = (1, 0) := by
    have hadd := congrArg₂ (· + ·) (hfix_light θ₁) (hfix_light θ₂)
    rw [← map_add] at hadd
    have hsum : ((1 : ℝ), (θ₁ : V)) + ((1 : ℝ), (θ₂ : V)) =
        (2 : ℝ) • ((1 : ℝ), (0 : V)) := by
      ext
      · simp; ring
      · simp [θ₂]
    rw [hsum, map_smul] at hadd
    exact smul_right_injective (ℝ × V) two_ne_zero hadd
  have hfix_vec : ∀ x : V, g (0, x) = (0, x) := fun x ↦ by
    by_cases hx : x = 0
    · rw [hx]; exact map_zero g.toEquiv
    · let θ : Metric.sphere (0 : V) 1 :=
        ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (unit_smul_norm hx)⟩
      have h0 : g (0, (θ : V)) = (0, (θ : V)) := by
        have hsub := congrArg₂ (· - ·) (hfix_light θ) hfix_base
        rw [← map_sub] at hsub; simpa using hsub
      have hx_eq : ((0 : ℝ), x) = ‖x‖ • ((0 : ℝ), (θ : V)) := by
        ext
        · simp
        · simp [θ, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx)]
      rw [hx_eq, map_smul, h0]
  apply OrthochronousLorentz.ext
  rintro ⟨t, x⟩
  have hdecomp : (t, x) = t • ((1 : ℝ), (0 : V)) + ((0 : ℝ), x) := by ext <;> simp
  rw [hdecomp, map_add, map_smul, hfix_base, hfix_vec x]
  rfl

/-- **Boundary rigidity**: for `2 ≤ Module.finrank ℝ V`, two elements of `O⁺(V)` with the same
action on `Metric.sphere (0 : V) 1` are equal. -/
theorem OrthochronousLorentz.ext_on_sphere (hdim : 2 ≤ Module.finrank ℝ V)
    {g₁ g₂ : OrthochronousLorentz V}
    (h : ∀ θ : Metric.sphere (0 : V) 1, g₁ • θ = g₂ • θ) : g₁ = g₂ := by
  have h1 : g₂⁻¹ * g₁ = 1 := eq_one_of_smul_sphere_eq hdim fun θ ↦ by
    rw [mul_smul, h θ, inv_smul_smul]
  calc g₁ = g₂ * (g₂⁻¹ * g₁) := by group
    _ = g₂ * 1 := by rw [h1]
    _ = g₂ := mul_one g₂

/-- `O⁺(V)` acts transitively on `Metric.sphere (0 : V) 1`. -/
theorem OrthochronousLorentz.exists_smul_sphere_eq (θ₁ θ₂ : Metric.sphere (0 : V) 1) :
    ∃ g : OrthochronousLorentz V, g • θ₁ = θ₂ := by
  have hnorm : ‖(θ₁ : V)‖ = ‖(θ₂ : V)‖ := by
    rw [mem_sphere_zero_iff_norm.mp θ₁.property, mem_sphere_zero_iff_norm.mp θ₂.property]
  obtain ⟨R, hR⟩ := exists_linearIsometryEquiv_map_eq hnorm
  exact ⟨lorentzOfLinearIsometryEquiv R, Subtype.ext (by
    simp [OrthochronousLorentz.coe_smul_sphere, hR])⟩

variable (V) in
/-- The compact basepoint stabilizer `K = {g ∈ O⁺(V) | g (1, 0) = (1, 0)}`. -/
def lorentzBaseStabilizer : Subgroup (OrthochronousLorentz V) where
  carrier := {g : OrthochronousLorentz V | g (1, 0) = (1, 0)}
  one_mem' := rfl
  mul_mem' {g₁ g₂} h₁ h₂ := by change g₁ (g₂ (1, 0)) = (1, 0); rw [h₂, h₁]
  inv_mem' {g} h := by
    change g⁻¹ (1, 0) = (1, 0)
    calc g⁻¹ (1, 0) = g⁻¹ (g (1, 0)) := by rw [h]
      _ = (1, 0) := g.inv_apply_apply (1, 0)

@[simp] theorem mem_lorentzBaseStabilizer_iff {g : OrthochronousLorentz V} :
    g ∈ lorentzBaseStabilizer V ↔ g (1, 0) = (1, 0) := Iff.rfl

theorem lorentzOfLinearIsometryEquiv_mem_baseStabilizer (R : V ≃ₗᵢ[ℝ] V) :
    lorentzOfLinearIsometryEquiv R ∈ lorentzBaseStabilizer V := by
  simp [mem_lorentzBaseStabilizer_iff]

theorem lorentzBaseStabilizer_snd_time_zero {g : OrthochronousLorentz V}
    (hg : g ∈ lorentzBaseStabilizer V) (x : V) : (g (0, x)).1 = 0 := by
  have h := g.lorentzForm_map (0, x) (1, 0)
  rw [mem_lorentzBaseStabilizer_iff.mp hg] at h
  simpa [lorentzForm_apply] using h

theorem lorentzBaseStabilizer_norm_snd {g : OrthochronousLorentz V}
    (hg : g ∈ lorentzBaseStabilizer V) (x : V) : ‖(g (0, x)).2‖ = ‖x‖ := by
  have h := g.lorentzForm_map (0, x) (0, x)
  have ht := lorentzBaseStabilizer_snd_time_zero hg x
  simp only [lorentzForm_apply, ht, mul_zero, sub_zero, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (g (0, x)).2, norm_nonneg x]

/-- Extract the underlying `V ≃ₗᵢ[ℝ] V` from `g ∈ lorentzBaseStabilizer V`. -/
def lorentzBaseStabilizerToLinearIsometryEquiv (g : lorentzBaseStabilizer V) :
    V ≃ₗᵢ[ℝ] V where
  toFun x := (g.val (0, x)).2
  invFun x := (g.val⁻¹ (0, x)).2
  left_inv x := by
    have h0 : g.val (0, x) = (0, (g.val (0, x)).2) :=
      Prod.ext (lorentzBaseStabilizer_snd_time_zero g.property x) rfl
    have h1 := congrArg Prod.snd (g.val.inv_apply_apply (0, x))
    rw [h0] at h1; exact h1
  right_inv x := by
    have hinv : g.val⁻¹ ∈ lorentzBaseStabilizer V := (lorentzBaseStabilizer V).inv_mem g.property
    have h0 : g.val⁻¹ (0, x) = (0, (g.val⁻¹ (0, x)).2) :=
      Prod.ext (lorentzBaseStabilizer_snd_time_zero hinv x) rfl
    have h1 := congrArg Prod.snd (g.val.apply_inv_apply (0, x))
    rw [h0] at h1; exact h1
  map_add' x y := by
    have h : ((0 : ℝ), x + y) = ((0 : ℝ), x) + ((0 : ℝ), y) := by ext <;> simp
    rw [h, map_add, Prod.snd_add]
  map_smul' r x := by
    have h : ((0 : ℝ), r • x) = r • ((0 : ℝ), x) := by ext <;> simp
    rw [h, map_smul]; rfl
  norm_map' x := lorentzBaseStabilizer_norm_snd g.property x

theorem lorentzOfLinearIsometryEquiv_lorentzBaseStabilizerToLinearIsometryEquiv
    (g : lorentzBaseStabilizer V) :
    lorentzOfLinearIsometryEquiv (lorentzBaseStabilizerToLinearIsometryEquiv g) = g.val := by
  apply OrthochronousLorentz.ext
  rintro ⟨t, x⟩
  have hdecomp : (t, x) = t • ((1 : ℝ), (0 : V)) + ((0 : ℝ), x) := by ext <;> simp
  have ht0 := lorentzBaseStabilizer_snd_time_zero g.property x
  have hbase : g.val (1, 0) = (1, 0) := g.property
  rw [lorentzOfLinearIsometryEquiv_apply]
  conv_rhs => rw [hdecomp, map_add, map_smul, hbase]
  ext
  · simp [ht0]
  · simp [lorentzBaseStabilizerToLinearIsometryEquiv]

/-- Multiplicative equivalence `lorentzBaseStabilizer V ≃* (V ≃ₗᵢ[ℝ] V)`. -/
def lorentzBaseStabilizerMulEquiv : lorentzBaseStabilizer V ≃* (V ≃ₗᵢ[ℝ] V) where
  toFun := lorentzBaseStabilizerToLinearIsometryEquiv
  invFun R :=
    ⟨lorentzOfLinearIsometryEquiv R, lorentzOfLinearIsometryEquiv_mem_baseStabilizer R⟩
  left_inv g := Subtype.ext
    (lorentzOfLinearIsometryEquiv_lorentzBaseStabilizerToLinearIsometryEquiv g)
  right_inv R := LinearIsometryEquiv.ext fun x ↦ by
    change (lorentzOfLinearIsometryEquiv R (0, x)).2 = R x
    rw [lorentzOfLinearIsometryEquiv_apply]
  map_mul' g₁ g₂ := LinearIsometryEquiv.ext fun x ↦ by
    have h0 : g₂.val (0, x) = (0, (g₂.val (0, x)).2) :=
      Prod.ext (lorentzBaseStabilizer_snd_time_zero g₂.property x) rfl
    change ((g₁.val * g₂.val) (0, x)).2 = (g₁.val (0, (g₂.val (0, x)).2)).2
    rw [OrthochronousLorentz.mul_apply, h0]

variable (V) in
/-- The compact basepoint stabilizer in `SO⁺(V)`. -/
def specialLorentzBaseStabilizer : Subgroup (SpecialOrthochronousLorentz V) :=
  (lorentzBaseStabilizer V).comap (specialOrthochronousLorentzSubgroup V).subtype

@[simp] theorem mem_specialLorentzBaseStabilizer_iff {g : SpecialOrthochronousLorentz V} :
    g ∈ specialLorentzBaseStabilizer V ↔ g.val (1, 0) = (1, 0) := Iff.rfl

section CompactAndDet

variable [FiniteDimensional ℝ V]

/-- Continuity criterion into `O⁺(V)` via pointwise evaluation on `ℝ × V`. -/
theorem OrthochronousLorentz.continuous_of_apply {X : Type*} [TopologicalSpace X]
    {f : X → OrthochronousLorentz V} (hf : ∀ v : ℝ × V, Continuous (fun x ↦ f x v)) :
    Continuous f := by
  rw [(OrthochronousLorentz.isInducing_toCLM (V := V)).continuous_iff]
  let b := Module.finBasis ℝ (ℝ × V)
  let Ψ : (Fin (Module.finrank ℝ (ℝ × V)) → (ℝ × V)) →ₗ[ℝ]
      ((ℝ × V) →L[ℝ] (ℝ × V)) :=
    { toFun := fun w ↦ (b.constr ℝ w).toContinuousLinearMap
      map_add' := fun w₁ w₂ ↦ ContinuousLinearMap.ext fun v ↦ by
        simp [LinearMap.coe_toContinuousLinearMap', map_add]
      map_smul' := fun r w ↦ ContinuousLinearMap.ext fun v ↦ by
        simp [LinearMap.coe_toContinuousLinearMap', map_smul] }
  have hfun : (OrthochronousLorentz.toCLM (V := V) ∘ f) = fun x ↦ Ψ (fun i ↦ f x (b i)) := by
    funext x
    apply ContinuousLinearMap.ext
    intro v
    have hlin : (f x).toCLM.toLinearMap = b.constr ℝ (fun i ↦ f x (b i)) :=
      b.ext fun i ↦ by simp
    exact congrArg (fun L : (ℝ × V) →ₗ[ℝ] (ℝ × V) ↦ L v) hlin
  rw [hfun]
  exact Ψ.continuous_of_finiteDimensional.comp (continuous_pi fun i ↦ hf (b i))

/-- The determinant of `lorentzOfLinearIsometryEquiv R` equals `R.toLinearMap.det`. -/
@[simp]
theorem detHom_lorentzOfLinearIsometryEquiv (R : V ≃ₗᵢ[ℝ] V) :
    (OrthochronousLorentz.detHom (lorentzOfLinearIsometryEquiv R) : ℝ) =
      R.toLinearMap.det := by
  rw [OrthochronousLorentz.detHom_apply_val]
  have hpm : (lorentzOfLinearIsometryEquiv R).toCLM.toLinearMap =
      LinearMap.prodMap (LinearMap.id (R := ℝ) (M := ℝ)) R.toLinearMap :=
    LinearMap.ext fun _ ↦ rfl
  rw [hpm, LinearMap.det_prodMap, LinearMap.det_id, one_mul]

/-- The basepoint stabilizer `lorentzBaseStabilizer V` is compact in `O⁺(V)`. -/
theorem isCompact_lorentzBaseStabilizer :
    IsCompact (lorentzBaseStabilizer V : Set (OrthochronousLorentz V)) := by
  have hclosed_K : IsClosed (lorentzBaseStabilizer V : Set (OrthochronousLorentz V)) := by
    have heq : (lorentzBaseStabilizer V : Set (OrthochronousLorentz V)) =
        {g : OrthochronousLorentz V | g.toCLM (1, 0) = (1, 0)} := rfl
    rw [heq]
    exact isClosed_eq
      ((ContinuousLinearMap.apply ℝ (ℝ × V) (1, 0)).continuous.comp
        OrthochronousLorentz.continuous_toCLM)
      continuous_const
  have himg_closed :
      IsClosed (OrthochronousLorentz.toCLM (V := V) ''
        (lorentzBaseStabilizer V : Set (OrthochronousLorentz V))) :=
    (OrthochronousLorentz.isClosedEmbedding_toCLM (V := V)).isClosedMap _ hclosed_K
  have himg_sub :
      OrthochronousLorentz.toCLM (V := V) ''
        (lorentzBaseStabilizer V : Set (OrthochronousLorentz V)) ⊆
        Metric.closedBall (0 : (ℝ × V) →L[ℝ] (ℝ × V)) 1 := by
    rintro _ ⟨g, hg, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul, OrthochronousLorentz.toCLM_apply]
    have hR : lorentzOfLinearIsometryEquiv
        (lorentzBaseStabilizerToLinearIsometryEquiv ⟨g, hg⟩) = g :=
      lorentzOfLinearIsometryEquiv_lorentzBaseStabilizerToLinearIsometryEquiv ⟨g, hg⟩
    rw [← hR, lorentzOfLinearIsometryEquiv_apply, Prod.norm_def, Prod.norm_def,
      LinearIsometryEquiv.norm_map]
  exact (OrthochronousLorentz.isEmbedding_toCLM (V := V)).isCompact_iff.mpr
    ((isCompact_closedBall (0 : (ℝ × V) →L[ℝ] (ℝ × V)) 1).of_isClosed_subset
      himg_closed himg_sub)

instance : CompactSpace (lorentzBaseStabilizer V) :=
  isCompact_iff_compactSpace.mp isCompact_lorentzBaseStabilizer

/-- The basepoint stabilizer `specialLorentzBaseStabilizer V` is compact in `SO⁺(V)`. -/
theorem isCompact_specialLorentzBaseStabilizer :
    IsCompact (specialLorentzBaseStabilizer V : Set (SpecialOrthochronousLorentz V)) := by
  have himg :
      (Subtype.val : SpecialOrthochronousLorentz V → OrthochronousLorentz V) ''
          (specialLorentzBaseStabilizer V : Set (SpecialOrthochronousLorentz V)) =
        (lorentzBaseStabilizer V : Set (OrthochronousLorentz V)) ∩
          (specialOrthochronousLorentzSubgroup V : Set (OrthochronousLorentz V)) := by
    ext g
    simp only [mem_image, SetLike.mem_coe, mem_specialLorentzBaseStabilizer_iff, mem_inter_iff,
      mem_lorentzBaseStabilizer_iff]
    constructor
    · rintro ⟨⟨_, hg'⟩, hf, rfl⟩; exact ⟨hf, hg'⟩
    · rintro ⟨hf, hg'⟩; exact ⟨⟨g, hg'⟩, hf, rfl⟩
  exact Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (by
    rw [himg]
    exact isCompact_lorentzBaseStabilizer.inter_right isClosed_specialOrthochronousLorentzSubgroup)

instance : CompactSpace (specialLorentzBaseStabilizer V) :=
  isCompact_iff_compactSpace.mp isCompact_specialLorentzBaseStabilizer

/-- Any continuous path in `O⁺(V)` starting at `1` stays inside `SO⁺(V)`. -/
theorem mem_specialOrthochronousLorentz_of_continuous_path {f : ℝ → OrthochronousLorentz V}
    (hf : Continuous f) (h0 : f 0 = 1) (t : ℝ) :
    f t ∈ specialOrthochronousLorentzSubgroup V := by
  rw [mem_specialOrthochronousLorentzSubgroup]
  let φ : ℝ → ℝ := fun s ↦ (OrthochronousLorentz.detHom (f s) : ℝ)
  have hφ_cont : Continuous φ := OrthochronousLorentz.continuous_det.comp hf
  have hφ0 : φ 0 = 1 := by simp [φ, h0]
  rcases OrthochronousLorentz.det_eq_one_or_neg_one (f t) with h1 | hm1
  · exact h1
  · exfalso
    have hφt : φ t = -1 := hm1
    have hzero : ∃ s : ℝ, φ s = 0 := by
      rcases le_total 0 t with hle | hle
      · obtain ⟨s, _, hs⟩ := intermediate_value_Icc' hle hφ_cont.continuousOn
          (by rw [hφt, hφ0]; norm_num : (0 : ℝ) ∈ Set.Icc (φ t) (φ 0))
        exact ⟨s, hs⟩
      · obtain ⟨s, _, hs⟩ := intermediate_value_Icc hle hφ_cont.continuousOn
          (by rw [hφt, hφ0]; norm_num : (0 : ℝ) ∈ Set.Icc (φ t) (φ 0))
        exact ⟨s, hs⟩
    obtain ⟨s, hs⟩ := hzero
    rcases OrthochronousLorentz.det_eq_one_or_neg_one (f s) with h1 | hm1'
    · exact one_ne_zero (h1.symm.trans hs)
    · have hne : (-1 : ℝ) = 0 := hm1'.symm.trans hs
      norm_num at hne

/-- For `2 ≤ Module.finrank ℝ V`, `SO⁺(V)` acts transitively on `Metric.sphere (0 : V) 1`. -/
theorem SpecialOrthochronousLorentz.exists_smul_sphere_eq (hdim : 2 ≤ Module.finrank ℝ V)
    (θ₁ θ₂ : Metric.sphere (0 : V) 1) :
    ∃ g : SpecialOrthochronousLorentz V, g.val • θ₁ = θ₂ := by
  have hnorm : ‖(θ₁ : V)‖ = ‖(θ₂ : V)‖ := by
    rw [mem_sphere_zero_iff_norm.mp θ₁.property, mem_sphere_zero_iff_norm.mp θ₂.property]
  obtain ⟨R, hR⟩ := exists_linearIsometryEquiv_map_eq hnorm
  rcases OrthochronousLorentz.det_eq_one_or_neg_one (lorentzOfLinearIsometryEquiv R) with h1 | hm1
  · exact ⟨⟨lorentzOfLinearIsometryEquiv R, mem_specialOrthochronousLorentzSubgroup.mpr h1⟩,
      Subtype.ext (by simp [OrthochronousLorentz.coe_smul_sphere, hR])⟩
  · have hθ₂_ne : (θ₂ : V) ≠ 0 := fun h0 ↦ by
      have hn : ‖(θ₂ : V)‖ = 1 := mem_sphere_zero_iff_norm.mp θ₂.property
      rw [h0, norm_zero] at hn; exact zero_ne_one hn
    have hperp_pos : 0 < Module.finrank ℝ (ℝ ∙ (θ₂ : V))ᗮ := by
      have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (θ₂ : V))
      have h1 : Module.finrank ℝ (ℝ ∙ (θ₂ : V)) = 1 := finrank_span_singleton hθ₂_ne
      omega
    have _ : Nontrivial (ℝ ∙ (θ₂ : V))ᗮ :=
      Module.nontrivial_of_finrank_pos (R := ℝ) hperp_pos
    obtain ⟨u, hu⟩ := exists_ne (0 : (ℝ ∙ (θ₂ : V))ᗮ)
    have hu_ne : (u : V) ≠ 0 := fun h0 ↦ hu (Subtype.ext h0)
    let S : V ≃ₗᵢ[ℝ] V := (ℝ ∙ (u : V))ᗮ.reflection
    have hS_θ₂ : S (θ₂ : V) = (θ₂ : V) := Submodule.reflection_mem_subspace_eq_self <|
      Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        (Submodule.mem_orthogonal_singleton_iff_inner_left.mp u.property)
    have hS_det : S.toLinearMap.det = -1 := by
      have hdet := Submodule.det_reflection (ℝ ∙ (u : V))ᗮ
      rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hu_ne, pow_one] at hdet
      exact hdet
    let R' : V ≃ₗᵢ[ℝ] V := R.trans S
    have hR'_det : (OrthochronousLorentz.detHom (lorentzOfLinearIsometryEquiv R') : ℝ) = 1 := by
      rw [detHom_lorentzOfLinearIsometryEquiv] at hm1 ⊢
      change (S.toLinearMap.comp R.toLinearMap).det = 1
      rw [LinearMap.det_comp, hS_det, hm1]; ring
    exact ⟨⟨lorentzOfLinearIsometryEquiv R',
        mem_specialOrthochronousLorentzSubgroup.mpr hR'_det⟩,
      Subtype.ext (by simp [OrthochronousLorentz.coe_smul_sphere, R', hR, hS_θ₂])⟩

end CompactAndDet

end BoundaryRigidityAndK

/-! ### 2. Stereographic Boundary Action and Similarity Algebra -/

section StereographicAndSimilarity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[simp] theorem coe_sphereInfinity :
    (sphereInfinity (E := E) : WithLp 2 (E × ℝ)) = WithLp.toLp 2 (0, 1) := rfl

@[simp] theorem coe_sphereZero :
    (sphereZero (E := E) : WithLp 2 (E × ℝ)) = WithLp.toLp 2 (0, -1) := rfl

@[simp] theorem coe_stereoToSphere (z : E) :
    (stereoToSphere z : WithLp 2 (E × ℝ)) =
      WithLp.toLp 2 ((2 / (1 + ‖z‖ ^ 2)) • z, (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2)) := rfl

/-- Explicit coordinate formula for `lorentzSimilarity c hc A b`. -/
theorem lorentzSimilarity_apply_eq (c : ℝ) (hc : 0 < c) (A : E ≃ₗᵢ[ℝ] E) (b : E)
    (v : ℝ × WithLp 2 (E × ℝ)) :
    lorentzSimilarity c hc A b v =
      let u := v.1 - v.2.snd
      let w := v.1 + v.2.snd
      let y := v.2.fst
      let u' := c⁻¹ * u
      let w' := c * w + 2 * ⟪A y, b⟫_ℝ + c⁻¹ * ‖b‖ ^ 2 * u
      let y' := A y + (c⁻¹ * u) • b
      ((w' + u') / 2, WithLp.toLp 2 (y', (w' - u') / 2)) := rfl

@[simp] theorem stereoToSphere_zero : stereoToSphere (0 : E) = sphereZero :=
  Subtype.ext ((WithLp.ext_iff 2).mpr (by simp))

theorem stereoToSphere_ne_sphereInfinity (z : E) :
    stereoToSphere z ≠ sphereInfinity := fun h ↦ by
  have hsnd : (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2) = 1 :=
    congrArg (fun θ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1 ↦
      (θ : WithLp 2 (E × ℝ)).snd) h
  have hpos : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have h1 : ‖z‖ ^ 2 - 1 = 1 * (1 + ‖z‖ ^ 2) := (div_eq_iff hpos.ne').mp hsnd
  linarith

theorem sphereZero_ne_sphereInfinity : (sphereZero (E := E)) ≠ sphereInfinity := by
  rw [← stereoToSphere_zero]; exact stereoToSphere_ne_sphereInfinity 0

theorem stereoToSphere_injective : Function.Injective (stereoToSphere (E := E)) := by
  intro z₁ z₂ h
  have hfst : (2 / (1 + ‖z₁‖ ^ 2)) • z₁ = (2 / (1 + ‖z₂‖ ^ 2)) • z₂ :=
    congrArg (fun θ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1 ↦
      (θ : WithLp 2 (E × ℝ)).fst) h
  have hsnd :
      (‖z₁‖ ^ 2 - 1) / (1 + ‖z₁‖ ^ 2) = (‖z₂‖ ^ 2 - 1) / (1 + ‖z₂‖ ^ 2) :=
    congrArg (fun θ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1 ↦
      (θ : WithLp 2 (E × ℝ)).snd) h
  have hp1 : 0 < 1 + ‖z₁‖ ^ 2 := by positivity
  have hp2 : 0 < 1 + ‖z₂‖ ^ 2 := by positivity
  have hnorm_sq : ‖z₁‖ ^ 2 = ‖z₂‖ ^ 2 := by
    have hmul := (div_eq_div_iff hp1.ne' hp2.ne').mp hsnd; linarith
  rw [hnorm_sq] at hfst
  exact smul_right_injective E (div_pos two_pos hp2).ne' hfst

/-- Every point of `Metric.sphere (0 : WithLp 2 (E × ℝ)) 1` other than `sphereInfinity` is of the
form `stereoToSphere z`. -/
theorem exists_stereoToSphere_eq {θ : Metric.sphere (0 : WithLp 2 (E × ℝ)) 1}
    (hθ : θ ≠ sphereInfinity) : ∃ z : E, stereoToSphere z = θ := by
  have hsq : ‖(θ : WithLp 2 (E × ℝ)).fst‖ ^ 2 + (θ : WithLp 2 (E × ℝ)).snd ^ 2 = 1 := by
    have h1 : ‖(θ : WithLp 2 (E × ℝ))‖ ^ 2 = 1 := by
      rw [mem_sphere_zero_iff_norm.mp θ.property, one_pow]
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply] at h1
    simpa [real_inner_self_eq_norm_sq] using h1
  have hsnd_lt : (θ : WithLp 2 (E × ℝ)).snd < 1 := by
    have hle : (θ : WithLp 2 (E × ℝ)).snd ≤ 1 := by
      nlinarith [sq_nonneg ‖(θ : WithLp 2 (E × ℝ)).fst‖]
    refine lt_of_le_of_ne hle fun h1 ↦ hθ ?_
    have hfst0 : (θ : WithLp 2 (E × ℝ)).fst = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith))
    exact Subtype.ext ((WithLp.ext_iff 2).mpr (Prod.ext hfst0 h1))
  have hsub_pos : 0 < 1 - (θ : WithLp 2 (E × ℝ)).snd := sub_pos.mpr hsnd_lt
  let z : E := (1 - (θ : WithLp 2 (E × ℝ)).snd)⁻¹ • (θ : WithLp 2 (E × ℝ)).fst
  have hz_sq : 1 + ‖z‖ ^ 2 = 2 / (1 - (θ : WithLp 2 (E × ℝ)).snd) := by
    have hnz : ‖z‖ ^ 2 =
        ‖(θ : WithLp 2 (E × ℝ)).fst‖ ^ 2 / (1 - (θ : WithLp 2 (E × ℝ)).snd) ^ 2 := by
      simp only [z, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsub_pos), mul_pow,
        inv_pow, div_eq_inv_mul]
    have hf :
        ‖(θ : WithLp 2 (E × ℝ)).fst‖ ^ 2 = 1 - (θ : WithLp 2 (E × ℝ)).snd ^ 2 := by
      linarith
    rw [hnz, hf]; field_simp [hsub_pos.ne']; ring
  refine ⟨z, Subtype.ext ((WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_))⟩
  · change (2 / (1 + ‖z‖ ^ 2)) • z = (θ : WithLp 2 (E × ℝ)).fst
    rw [hz_sq]
    change (2 / (2 / (1 - (θ : WithLp 2 (E × ℝ)).snd))) •
      ((1 - (θ : WithLp 2 (E × ℝ)).snd)⁻¹ • (θ : WithLp 2 (E × ℝ)).fst) = _
    rw [smul_smul, show 2 / (2 / (1 - (θ : WithLp 2 (E × ℝ)).snd)) *
      (1 - (θ : WithLp 2 (E × ℝ)).snd)⁻¹ = 1 by field_simp [hsub_pos.ne'], one_smul]
  · change (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2) = (θ : WithLp 2 (E × ℝ)).snd
    rw [show ‖z‖ ^ 2 - 1 = 2 / (1 - (θ : WithLp 2 (E × ℝ)).snd) - 2 by linarith, hz_sq]
    field_simp [hsub_pos.ne']; ring

@[simp] theorem lorentzSimilarity_one :
    lorentzSimilarity (1 : ℝ) one_pos (LinearIsometryEquiv.refl ℝ E) 0 = 1 := by
  apply lorentzToUpperHalfSpaceIsomHom_injective
  rw [lorentzToUpperHalfSpaceIsomHom_similarity, map_one]
  ext p
  apply (WithLp.ext_iff 2).mpr
  simp

theorem lorentzSimilarity_mul (c₁ : ℝ) (hc₁ : 0 < c₁) (A₁ : E ≃ₗᵢ[ℝ] E) (b₁ : E)
    (c₂ : ℝ) (hc₂ : 0 < c₂) (A₂ : E ≃ₗᵢ[ℝ] E) (b₂ : E) :
    lorentzSimilarity c₁ hc₁ A₁ b₁ * lorentzSimilarity c₂ hc₂ A₂ b₂ =
      lorentzSimilarity (c₁ * c₂) (mul_pos hc₁ hc₂) (A₂.trans A₁)
        (c₁ • A₁ b₂ + b₁) := by
  apply lorentzToUpperHalfSpaceIsomHom_injective
  rw [map_mul, lorentzToUpperHalfSpaceIsomHom_similarity, lorentzToUpperHalfSpaceIsomHom_similarity,
    lorentzToUpperHalfSpaceIsomHom_similarity]
  ext p
  apply (WithLp.ext_iff 2).mpr
  simp only [RiemannianIsometry.mul_apply, UpperHalfSpace.coe_similarity_apply,
    UpperHalfSpace.height_similarity_apply, WithLp.ofLp_toLp, WithLp.toLp_fst,
    LinearIsometryEquiv.trans_apply, map_add, map_smul, smul_add, smul_smul, mul_assoc, add_assoc]

theorem lorentzSimilarity_inv (c : ℝ) (hc : 0 < c) (A : E ≃ₗᵢ[ℝ] E) (b : E) :
    (lorentzSimilarity c hc A b)⁻¹ =
      lorentzSimilarity c⁻¹ (inv_pos.mpr hc) A.symm (-(c⁻¹ • A.symm b)) := by
  apply inv_eq_of_mul_eq_one_right
  rw [lorentzSimilarity_mul]
  have hmul : c * c⁻¹ = 1 := mul_inv_cancel₀ hc.ne'
  have hA : A.symm.trans A = LinearIsometryEquiv.refl ℝ E := LinearIsometryEquiv.symm_trans_self A
  have hb : c • A (-(c⁻¹ • A.symm b)) + b = 0 := by
    rw [map_neg, map_smul, A.apply_symm_apply, smul_neg, smul_smul, hmul, one_smul, neg_add_cancel]
  simp only [hmul, hA, hb, lorentzSimilarity_one]

@[simp] theorem lorentzUnitInversion_mul_self :
    (lorentzUnitInversion (E := E)) * lorentzUnitInversion = 1 :=
  OrthochronousLorentz.ext fun v ↦ by
    simp only [OrthochronousLorentz.mul_apply, lorentzUnitInversion_apply, WithLp.toLp_fst,
      WithLp.toLp_snd, neg_neg, OrthochronousLorentz.one_apply]
    exact Prod.ext rfl ((WithLp.ext_iff 2).mpr (Prod.ext rfl rfl))

@[simp] theorem lorentzUnitInversion_inv :
    (lorentzUnitInversion (E := E))⁻¹ = lorentzUnitInversion :=
  inv_eq_of_mul_eq_one_left lorentzUnitInversion_mul_self

theorem lorentzUnitInversion_conj_similarity_zero (c : ℝ) (hc : 0 < c) (A : E ≃ₗᵢ[ℝ] E) :
    lorentzUnitInversion * lorentzSimilarity c hc A 0 * lorentzUnitInversion =
      lorentzSimilarity c⁻¹ (inv_pos.mpr hc) A 0 := by
  apply OrthochronousLorentz.ext
  intro v
  simp only [OrthochronousLorentz.mul_apply, lorentzUnitInversion_apply,
    lorentzSimilarity_apply_eq, WithLp.toLp_fst, WithLp.toLp_snd, inner_zero_right, mul_zero,
    norm_zero, zero_pow two_ne_zero, zero_mul, add_zero, smul_zero, sub_neg_eq_add,
    ← sub_eq_add_neg, inv_inv]
  exact Prod.ext (by ring) ((WithLp.ext_iff 2).mpr (Prod.ext rfl (by ring)))

theorem lorentzSimilarity_apply_sphereInfinity (c : ℝ) (hc : 0 < c)
    (A : E ≃ₗᵢ[ℝ] E) (b : E) :
    lorentzSimilarity c hc A b (1, (sphereInfinity (E := E) : WithLp 2 (E × ℝ))) =
      c • (1, (sphereInfinity (E := E) : WithLp 2 (E × ℝ))) := by
  rw [lorentzSimilarity_apply_eq]
  simp only [coe_sphereInfinity, WithLp.toLp_fst, WithLp.toLp_snd, sub_self, mul_zero, map_zero,
    inner_zero_left, zero_smul, add_zero, Prod.smul_mk, smul_eq_mul, mul_one]
  exact Prod.ext (by ring) ((WithLp.ext_iff 2).mpr (Prod.ext (by simp) (by simp; ring)))

@[simp] theorem lorentzSimilarity_smul_sphereInfinity (c : ℝ) (hc : 0 < c)
    (A : E ≃ₗᵢ[ℝ] E) (b : E) :
    lorentzSimilarity c hc A b • (sphereInfinity (E := E)) = sphereInfinity := by
  apply Subtype.ext
  rw [OrthochronousLorentz.coe_smul_sphere, lorentzSimilarity_apply_sphereInfinity]
  simp [inv_smul_smul₀ hc.ne']

@[simp] theorem lorentzSimilarity_smul_stereoToSphere (c : ℝ) (hc : 0 < c)
    (A : E ≃ₗᵢ[ℝ] E) (b z : E) :
    lorentzSimilarity c hc A b • stereoToSphere z = stereoToSphere (c • A z + b) := by
  have hden : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have hden' : 0 < 1 + ‖c • A z + b‖ ^ 2 := by positivity
  have hnorm_azb : ‖c • A z + b‖ ^ 2 =
      c ^ 2 * ‖z‖ ^ 2 + 2 * c * ⟪A z, b⟫_ℝ + ‖b‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hc,
      LinearIsometryEquiv.norm_map, inner_smul_left, RCLike.conj_to_real]; ring
  have hu : (1 : ℝ) - (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2) = 2 / (1 + ‖z‖ ^ 2) := by
    field_simp [hden.ne']; ring
  have hw : (1 : ℝ) + (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2) =
      2 * ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) := by field_simp [hden.ne']; ring
  have hv_apply : lorentzSimilarity c hc A b (1, (stereoToSphere z : WithLp 2 (E × ℝ))) =
      ((1 + ‖c • A z + b‖ ^ 2) / (c * (1 + ‖z‖ ^ 2))) •
        (1, (stereoToSphere (c • A z + b) : WithLp 2 (E × ℝ))) := by
    rw [lorentzSimilarity_apply_eq]
    simp only [coe_stereoToSphere, WithLp.toLp_fst, WithLp.toLp_snd, hu, hw, map_smul,
      inner_smul_left, RCLike.conj_to_real, Prod.smul_mk, smul_eq_mul, mul_one]
    refine Prod.ext (by rw [hnorm_azb]; field_simp [hc.ne', hden.ne']; ring)
      ((WithLp.ext_iff 2).mpr (Prod.ext ?_ ?_))
    · change (2 / (1 + ‖z‖ ^ 2)) • A z + (c⁻¹ * (2 / (1 + ‖z‖ ^ 2))) • b =
        ((1 + ‖c • A z + b‖ ^ 2) / (c * (1 + ‖z‖ ^ 2))) •
          ((2 / (1 + ‖c • A z + b‖ ^ 2)) • (c • A z + b))
      simp only [smul_add, smul_smul]
      refine congrArg₂ (· + ·) (congrArg (· • A z) ?_) (congrArg (· • b) ?_)
      · field_simp [hc.ne', hden.ne', hden'.ne']
      · field_simp [hc.ne', hden.ne', hden'.ne']
    · change _ = ((1 + ‖c • A z + b‖ ^ 2) / (c * (1 + ‖z‖ ^ 2))) *
        ((‖c • A z + b‖ ^ 2 - 1) / (1 + ‖c • A z + b‖ ^ 2))
      have hcancel :
          (1 + ‖c • A z + b‖ ^ 2) / (c * (1 + ‖z‖ ^ 2)) *
            ((‖c • A z + b‖ ^ 2 - 1) / (1 + ‖c • A z + b‖ ^ 2)) =
          (‖c • A z + b‖ ^ 2 - 1) / (c * (1 + ‖z‖ ^ 2)) := by
        field_simp [hc.ne', hden.ne', hden'.ne']
      rw [hcancel, hnorm_azb]; field_simp [hc.ne', hden.ne']
  apply Subtype.ext
  rw [OrthochronousLorentz.coe_smul_sphere, hv_apply]
  have hpos : (1 + ‖c • A z + b‖ ^ 2) / (c * (1 + ‖z‖ ^ 2)) ≠ 0 := by positivity
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one]
  exact inv_smul_smul₀ hpos _

@[simp] theorem lorentzSimilarity_smul_sphereZero (c : ℝ) (hc : 0 < c)
    (A : E ≃ₗᵢ[ℝ] E) (b : E) :
    lorentzSimilarity c hc A b • (sphereZero (E := E)) = stereoToSphere b := by
  rw [← stereoToSphere_zero, lorentzSimilarity_smul_stereoToSphere, map_zero, smul_zero, zero_add]

@[simp] theorem lorentzUnitInversion_smul_sphereInfinity :
    (lorentzUnitInversion (E := E)) • (sphereInfinity (E := E)) = sphereZero :=
  Subtype.ext (by simp [OrthochronousLorentz.coe_smul_sphere])

@[simp] theorem lorentzUnitInversion_smul_sphereZero :
    (lorentzUnitInversion (E := E)) • (sphereZero (E := E)) = sphereInfinity :=
  Subtype.ext (by simp [OrthochronousLorentz.coe_smul_sphere])

/-- Lift `A : E ≃ₗᵢ[ℝ] E` to `WithLp 2 (E × ℝ) ≃ₗᵢ[ℝ] WithLp 2 (E × ℝ)` fixing the `ℝ`
coordinate. -/
def linearIsometryEquivProdId (A : E ≃ₗᵢ[ℝ] E) :
    WithLp 2 (E × ℝ) ≃ₗᵢ[ℝ] WithLp 2 (E × ℝ) where
  toFun v := WithLp.toLp 2 (A v.fst, v.snd)
  invFun v := WithLp.toLp 2 (A.symm v.fst, v.snd)
  left_inv v := (WithLp.ext_iff 2).mpr (Prod.ext (A.symm_apply_apply _) rfl)
  right_inv v := (WithLp.ext_iff 2).mpr (Prod.ext (A.apply_symm_apply _) rfl)
  map_add' u v := (WithLp.ext_iff 2).mpr (Prod.ext (map_add A _ _) rfl)
  map_smul' r v := (WithLp.ext_iff 2).mpr (Prod.ext (map_smul A _ _) rfl)
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change ⟪A v.fst, A v.fst⟫_ℝ + ⟪v.snd, v.snd⟫_ℝ =
      ⟪v.fst, v.fst⟫_ℝ + ⟪v.snd, v.snd⟫_ℝ
    rw [LinearIsometryEquiv.inner_map_map]

@[simp] theorem linearIsometryEquivProdId_apply (A : E ≃ₗᵢ[ℝ] E) (v : WithLp 2 (E × ℝ)) :
    linearIsometryEquivProdId A v = WithLp.toLp 2 (A v.fst, v.snd) := rfl

theorem lorentzSimilarity_one_zero (A : E ≃ₗᵢ[ℝ] E) :
    lorentzSimilarity 1 one_pos A 0 =
      lorentzOfLinearIsometryEquiv (linearIsometryEquivProdId A) := by
  apply OrthochronousLorentz.ext
  intro v
  rw [lorentzSimilarity_apply_eq, lorentzOfLinearIsometryEquiv_apply,
    linearIsometryEquivProdId_apply]
  simp only [inv_one, one_mul, inner_zero_right, mul_zero, norm_zero, zero_pow two_ne_zero,
    zero_mul, add_zero, smul_zero]
  exact Prod.ext (by ring) ((WithLp.ext_iff 2).mpr (Prod.ext rfl (by ring)))

/-- In finite dimensions, `g ∈ O⁺(WithLp 2 (E × ℝ))` fixes `sphereInfinity` iff it is a
`lorentzSimilarity`. -/
theorem exists_lorentzSimilarity_of_smul_sphereInfinity [FiniteDimensional ℝ E]
    {g : OrthochronousLorentz (WithLp 2 (E × ℝ))}
    (hg : g • (sphereInfinity (E := E)) = sphereInfinity) :
    ∃ (c : ℝ) (hc : 0 < c) (A : E ≃ₗᵢ[ℝ] E) (b : E),
      g = lorentzSimilarity c hc A b := by
  rcases UpperHalfSpace.exists_eq_similarity_or_exists_eq_inversion_mul_similarity
      (lorentzToUpperHalfSpaceIsomHom g) with
    ⟨c, hc, A, b, hΦ⟩ | ⟨a, R, hR, c, hc, A, b, hΦ⟩
  · refine ⟨c, hc, A, b, lorentzToUpperHalfSpaceIsomHom_injective ?_⟩
    rw [hΦ, lorentzToUpperHalfSpaceIsomHom_similarity]
  · exfalso
    have hg_eq : g = lorentzSimilarity (R ^ 2) (sq_pos_of_ne_zero hR) (.refl ℝ E) a *
        lorentzUnitInversion * lorentzSimilarity 1 one_pos (.refl ℝ E) (-a) *
        lorentzSimilarity c hc A b := by
      apply lorentzToUpperHalfSpaceIsomHom_injective
      rw [hΦ, UpperHalfSpace.inversion_eq_similarity_mul_inversion_mul_similarity a R hR]
      simp only [map_mul, lorentzToUpperHalfSpaceIsomHom_similarity,
        lorentzToUpperHalfSpaceIsomHom_unitInversion]
    rw [hg_eq, mul_smul, mul_smul, mul_smul, lorentzSimilarity_smul_sphereInfinity,
      lorentzSimilarity_smul_sphereInfinity, lorentzUnitInversion_smul_sphereInfinity,
      lorentzSimilarity_smul_sphereZero] at hg
    exact stereoToSphere_ne_sphereInfinity a hg

theorem smul_sphereInfinity_eq_iff [FiniteDimensional ℝ E]
    {g : OrthochronousLorentz (WithLp 2 (E × ℝ))} :
    g • (sphereInfinity (E := E)) = sphereInfinity ↔
      ∃ (c : ℝ) (hc : 0 < c) (A : E ≃ₗᵢ[ℝ] E) (b : E), g = lorentzSimilarity c hc A b :=
  ⟨exists_lorentzSimilarity_of_smul_sphereInfinity, by
    rintro ⟨c, hc, A, b, rfl⟩; exact lorentzSimilarity_smul_sphereInfinity c hc A b⟩

end StereographicAndSimilarity

end TauCeti
end
