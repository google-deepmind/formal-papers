module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.HyperbolicDeformation
public import PaperLib.Geometry.Hyperbolic.KleinBall
public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.Geometry.Hyperbolic.Hyperboloid.Tangent

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Orthochronous Lorentz Group and Hyperboloid / Boundary Actions

This module defines the orthochronous Lorentz group `O⁺(V)` (`TauCeti.OrthochronousLorentz V`)
and its orientation-preserving subgroup `SO⁺(V)` (`TauCeti.SpecialOrthochronousLorentz V`) on
`ℝ × V` for a real inner product space `V`, together with:

1. **Group and topological group structure**: continuous linear equivalences of `ℝ × V` preserving
   `TauCeti.lorentzForm` and mapping `(1, 0)` into the future half-space `t > 0`, equipped with the
   topology induced from `(ℝ × V) →L[ℝ] (ℝ × V)`, explicit adjoint inversion `g⁻¹ = J ∘ g^* ∘ J`,
   closedness in operator space, local compactness, determinant homomorphism `detHom : O⁺(V) →* ℝˣ`,
   and closed special subgroup `SO⁺(V) = ker detHom`.
2. **Hyperboloid and visual-boundary actions**: isometric `MulAction` of `O⁺(V)` on
   `TauCeti.hyperboloid V` preserving `Hyperboloid.hyperboloidDist`, and continuous projective
   conformal `MulAction` on `Metric.sphere (0 : V) 1`.

## Main declarations

- `TauCeti.OrthochronousLorentz`, `TauCeti.SpecialOrthochronousLorentz`: the groups `O⁺(V)` and
  `SO⁺(V)` with topological group and locally compact instances.
- `TauCeti.OrthochronousLorentz.detHom`: the determinant homomorphism `O⁺(V) →* ℝˣ` with image
  contained in `{±1}`.
- `TauCeti.OrthochronousLorentz.hyperboloidDist_smul`: `O⁺(V)` acts by isometries on
  `hyperboloid V`.
- `TauCeti.OrthochronousLorentz.continuous_smul_sphere`: continuous conformal action of `O⁺(V)` on
  `Metric.sphere (0 : V) 1`.
-/

@[expose] public section
open PaperLib.Geometry.Hyperbolic.Hyperboloid

noncomputable section

open Filter Manifold Metric Set Topology
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti
open PaperLib.Geometry.Hyperbolic

/-! ### 1. Orthochronous Lorentz group `O⁺(V)` -/

section OrthochronousLorentzDef

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The reflection `J(t, x) = (-t, x)` on `ℝ × V` realizing the Lorentz form against the product
inner product. -/
def lorentzFlip : (ℝ × V) ≃L[ℝ] (ℝ × V) :=
  (ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ V)

@[simp]
theorem lorentzFlip_apply (v : ℝ × V) : lorentzFlip v = (-v.1, v.2) := rfl

@[simp]
theorem lorentzFlip_symm : (lorentzFlip (V := V)).symm = lorentzFlip :=
  ContinuousLinearEquiv.ext <| funext fun v ↦ by
    simp [lorentzFlip]

theorem lorentzFlip_comp_self (v : ℝ × V) : lorentzFlip (lorentzFlip v) = v := by
  ext <;> simp

/-- Any linear map preserving `lorentzForm` is injective. -/
theorem injective_of_lorentzForm_map {L : (ℝ × V) →L[ℝ] (ℝ × V)}
    (hL : ∀ u v, lorentzForm (L u) (L v) = lorentzForm u v) :
    Function.Injective L := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have h1 : -u.1 = 0 := by
    have := hL u (1, 0)
    rw [hu, map_zero, zero_apply] at this
    simpa [lorentzForm_apply] using this.symm
  have h2 : ‖u.2‖ ^ 2 = 0 := by
    have := hL u (0, u.2)
    rw [hu, map_zero, zero_apply] at this
    simpa [lorentzForm_apply, real_inner_self_eq_norm_sq] using this.symm
  exact Prod.ext (neg_eq_zero.mp h1) (norm_eq_zero.mp (sq_eq_zero_iff.mp h2))

/-- The diagonal polarization lemma: a linear map preserving `lorentzForm v v` preserves
`lorentzForm u v`. -/
theorem lorentzForm_map_of_diag {L : (ℝ × V) →L[ℝ] (ℝ × V)}
    (hdiag : ∀ v, lorentzForm (L v) (L v) = lorentzForm v v) (u v : ℝ × V) :
    lorentzForm (L u) (L v) = lorentzForm u v := by
  have h1 := hdiag (u + v)
  have h2 := hdiag u
  have h3 := hdiag v
  simp only [map_add, add_apply, lorentzForm_comm (L v) (L u), lorentzForm_comm v u] at h1
  linarith

variable (V) in
/-- The **orthochronous Lorentz group** `O⁺(V)`: continuous linear equivalences of `ℝ × V`
preserving `TauCeti.lorentzForm` and mapping the future unit vector `(1, 0)` into the future
half-space `t > 0`. -/
structure OrthochronousLorentz where
  /-- The underlying continuous linear equivalence of `ℝ × V`. -/
  toEquiv : (ℝ × V) ≃L[ℝ] (ℝ × V)
  /-- Preservation of the Lorentz bilinear form. -/
  lorentzForm_map' : ∀ u v : ℝ × V, lorentzForm (toEquiv u) (toEquiv v) = lorentzForm u v
  /-- Future-directedness on the basepoint `(1, 0)`. -/
  future_pos' : 0 < (toEquiv (1, 0)).1

namespace OrthochronousLorentz

instance : CoeFun (OrthochronousLorentz V) (fun _ ↦ (ℝ × V) → (ℝ × V)) :=
  ⟨fun g ↦ g.toEquiv⟩

/-- The underlying continuous linear map of an orthochronous Lorentz transformation. -/
def toCLM (g : OrthochronousLorentz V) : (ℝ × V) →L[ℝ] (ℝ × V) :=
  g.toEquiv.toContinuousLinearMap

@[simp]
theorem toCLM_apply (g : OrthochronousLorentz V) (v : ℝ × V) : g.toCLM v = g v := rfl

@[ext]
theorem ext {g₁ g₂ : OrthochronousLorentz V} (h : ∀ v, g₁ v = g₂ v) : g₁ = g₂ := by
  cases g₁; cases g₂
  congr 1
  exact ContinuousLinearEquiv.ext (funext h)

theorem toCLM_injective : Function.Injective (toCLM (V := V)) := fun _ _ h ↦
  ext fun v ↦ congrArg (fun f : (ℝ × V) →L[ℝ] (ℝ × V) ↦ f v) h

theorem lorentzForm_map (g : OrthochronousLorentz V) (u v : ℝ × V) :
    lorentzForm (g u) (g v) = lorentzForm u v :=
  g.lorentzForm_map' u v

@[simp]
theorem minkowskiNormSq_map (g : OrthochronousLorentz V) (v : ℝ × V) :
    minkowskiNormSq (g v) = minkowskiNormSq v := by
  have h := g.lorentzForm_map v v
  rw [lorentzForm_self, lorentzForm_self] at h
  linarith

theorem future_pos (g : OrthochronousLorentz V) : 0 < (g (1, 0)).1 :=
  g.future_pos'

theorem one_le_base_time (g : OrthochronousLorentz V) : 1 ≤ (g (1, 0)).1 := by
  have hsq : (g (1, 0)).1 ^ 2 = 1 + ‖(g (1, 0)).2‖ ^ 2 := by
    have h := g.minkowskiNormSq_map (1, 0)
    simp only [minkowskiNormSq_def, norm_zero, sq, zero_mul, sub_zero, one_mul] at h
    linarith [sq_nonneg ‖(g (1, 0)).2‖]
  nlinarith [sq_nonneg ‖(g (1, 0)).2‖, g.future_pos]

theorem norm_base_snd_lt_time (g : OrthochronousLorentz V) : ‖(g (1, 0)).2‖ < (g (1, 0)).1 := by
  have h := g.minkowskiNormSq_map (1, 0)
  simp only [minkowskiNormSq_def, norm_zero, sq, zero_mul, sub_zero, one_mul] at h
  nlinarith [norm_nonneg (g (1, 0)).2, g.future_pos]

theorem symm_lorentzForm_map (g : OrthochronousLorentz V) (u v : ℝ × V) :
    lorentzForm (g.toEquiv.symm u) (g.toEquiv.symm v) = lorentzForm u v := by
  have h := g.lorentzForm_map (g.toEquiv.symm u) (g.toEquiv.symm v)
  simpa using h.symm

theorem symm_base_time_eq (g : OrthochronousLorentz V) :
    (g.toEquiv.symm (1, 0)).1 = (g (1, 0)).1 := by
  have h := g.lorentzForm_map (g.toEquiv.symm (1, 0)) (1, 0)
  simp only [ContinuousLinearEquiv.apply_symm_apply, lorentzForm_apply, inner_zero_right,
    inner_zero_left, zero_sub, one_mul, mul_one] at h
  linarith

/-- Any orthochronous Lorentz transformation maps non-zero causal future vectors (`‖v.2‖ ≤ v.1`,
`0 < v.1`) to vectors with strictly positive time coordinate. -/
theorem map_time_pos_of_norm_le {v : ℝ × V} (hvpos : 0 < v.1) (hv : ‖v.2‖ ≤ v.1)
    (g : OrthochronousLorentz V) : 0 < (g v).1 := by
  set w := g.toEquiv.symm (1, 0)
  have hw_pos : 0 < w.1 := by rw [symm_base_time_eq]; exact g.future_pos
  have hw_norm : ‖w.2‖ < w.1 := by
    have h := g.symm_lorentzForm_map (1, 0) (1, 0)
    simp only [lorentzForm_apply, inner_zero_left, mul_one, zero_sub,
      real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg w.2, hw_pos]
  have hpair : -(g v).1 = lorentzForm v w := by
    have h := g.lorentzForm_map v w
    simpa [w, lorentzForm_apply] using h
  have hcs : ⟪v.2, w.2⟫_ℝ ≤ ‖v.2‖ * ‖w.2‖ := real_inner_le_norm v.2 w.2
  have hprod : ‖v.2‖ * ‖w.2‖ < v.1 * w.1 :=
    (mul_le_mul_of_nonneg_right hv (norm_nonneg w.2)).trans_lt
      (mul_lt_mul_of_pos_left hw_norm hvpos)
  rw [lorentzForm_apply] at hpair
  linarith

theorem mapsTo_futureCone (g : OrthochronousLorentz V) :
    MapsTo g (futureCone V) (futureCone V) := by
  intro v hv
  have hv_mem : v ∈ futureCone V := hv
  rw [mem_futureCone] at hv ⊢
  have hvpos : 0 < v.1 := (norm_nonneg v.2).trans_lt hv
  have hgt : 0 < (g v).1 := g.map_time_pos_of_norm_le hvpos hv.le
  have hq : 0 < minkowskiNormSq (g v) := by
    rw [g.minkowskiNormSq_map]
    exact minkowskiNormSq_pos hv_mem
  rw [minkowskiNormSq_def] at hq
  nlinarith [norm_nonneg (g v).2]

theorem map_mem_hyperboloid (g : OrthochronousLorentz V) {v : ℝ × V} (hv : v ∈ hyperboloid V) :
    g v ∈ hyperboloid V := by
  rw [mem_hyperboloid]
  have hv' := (mem_hyperboloid).mp hv
  refine ⟨g.map_time_pos_of_norm_le hv'.1 ?_, ?_⟩
  · exact ((mem_futureCone).mp (hyperboloid_subset_futureCone hv)).le
  · rw [g.minkowskiNormSq_map, hv'.2]

instance : Group (OrthochronousLorentz V) where
  one :=
    { toEquiv := ContinuousLinearEquiv.refl ℝ (ℝ × V)
      lorentzForm_map' := fun _ _ ↦ rfl
      future_pos' := zero_lt_one }
  mul g₁ g₂ :=
    { toEquiv := g₂.toEquiv.trans g₁.toEquiv
      lorentzForm_map' := fun u v ↦ by
        simp only [ContinuousLinearEquiv.trans_apply]
        exact (g₁.lorentzForm_map _ _).trans (g₂.lorentzForm_map u v)
      future_pos' := by
        simp only [ContinuousLinearEquiv.trans_apply]
        exact g₁.map_time_pos_of_norm_le g₂.future_pos g₂.norm_base_snd_lt_time.le }
  inv g :=
    { toEquiv := g.toEquiv.symm
      lorentzForm_map' := g.symm_lorentzForm_map
      future_pos' := by rw [g.symm_base_time_eq]; exact g.future_pos }
  mul_assoc _ _ _ := ext fun _ ↦ rfl
  one_mul _ := ext fun _ ↦ rfl
  mul_one _ := ext fun _ ↦ rfl
  inv_mul_cancel g := ext fun v ↦ g.toEquiv.symm_apply_apply v

@[simp]
theorem one_apply (v : ℝ × V) : (1 : OrthochronousLorentz V) v = v := rfl

@[simp]
theorem mul_apply (g₁ g₂ : OrthochronousLorentz V) (v : ℝ × V) : (g₁ * g₂) v = g₁ (g₂ v) := rfl

@[simp]
theorem inv_apply (g : OrthochronousLorentz V) (v : ℝ × V) : g⁻¹ v = g.toEquiv.symm v := rfl

theorem apply_inv_apply (g : OrthochronousLorentz V) (v : ℝ × V) : g (g⁻¹ v) = v :=
  g.toEquiv.apply_symm_apply v

theorem inv_apply_apply (g : OrthochronousLorentz V) (v : ℝ × V) : g⁻¹ (g v) = v :=
  g.toEquiv.symm_apply_apply v

@[simp]
theorem toCLM_one : (1 : OrthochronousLorentz V).toCLM = ContinuousLinearMap.id ℝ (ℝ × V) := rfl

@[simp]
theorem toCLM_mul (g₁ g₂ : OrthochronousLorentz V) : (g₁ * g₂).toCLM = g₁.toCLM.comp g₂.toCLM := rfl

/-- Two orthochronous Lorentz transformations agreeing on `hyperboloid V` are equal. -/
theorem ext_on_hyperboloid {g₁ g₂ : OrthochronousLorentz V}
    (h : ∀ p : hyperboloid V, g₁ (p : ℝ × V) = g₂ (p : ℝ × V)) : g₁ = g₂ := by
  have h10 : g₁ (1, 0) = g₂ (1, 0) :=
    h ⟨(1, 0), by simp [mem_hyperboloid, minkowskiNormSq_def]⟩
  apply ext
  rintro ⟨t, x⟩
  have hx : g₁ (0, x) = g₂ (0, x) := by
    set s := Real.sqrt (1 + ‖x‖ ^ 2)
    have hpx := h (Hyperboloid.parametrization x)
    simp only [Hyperboloid.coe_parametrization] at hpx
    have hdecomp : (s, x) = s • (1, (0 : V)) + (0, x) := by ext <;> simp
    have h1 := congrArg (fun v : ℝ × V ↦ v - s • g₁ (1, 0)) hpx
    have heq1 : g₁ (s, x) - s • g₁ (1, 0) = g₁ (0, x) := by
      rw [hdecomp, map_add, map_smul, add_sub_cancel_left]
    have heq2 : g₂ (s, x) - s • g₁ (1, 0) = g₂ (0, x) := by
      rw [h10, hdecomp, map_add, map_smul, add_sub_cancel_left]
    exact heq1.symm.trans (h1.trans heq2)
  have hdecomp : (t, x) = t • (1, (0 : V)) + (0, x) := by ext <;> simp
  rw [hdecomp, map_add, map_add, map_smul, map_smul, h10, hx]

/-! ### 2. Topological group structure and `SO⁺(V)` -/

instance : TopologicalSpace (OrthochronousLorentz V) :=
  TopologicalSpace.induced toCLM inferInstance

theorem isInducing_toCLM : IsInducing (toCLM (V := V)) := ⟨rfl⟩

theorem isEmbedding_toCLM : IsEmbedding (toCLM (V := V)) :=
  ⟨isInducing_toCLM, toCLM_injective⟩

instance : T2Space (OrthochronousLorentz V) :=
  isEmbedding_toCLM.t2Space

theorem continuous_toCLM : Continuous (toCLM (V := V)) :=
  isInducing_toCLM.continuous

/-- Continuous linear equivalence identifying `ℝ × V` with the Euclidean Hilbert space
`WithLp 2 (ℝ × V)` for adjoint computations. -/
def prodL2Equiv : (ℝ × V) ≃L[ℝ] WithLp 2 (ℝ × V) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ V).symm

@[simp]
theorem prodL2Equiv_apply (v : ℝ × V) : prodL2Equiv v = WithLp.toLp 2 v := rfl

@[simp]
theorem prodL2Equiv_symm_apply (v : WithLp 2 (ℝ × V)) : prodL2Equiv.symm v = WithLp.ofLp v := rfl

theorem lorentzForm_eq_inner_flip (u v : ℝ × V) :
    lorentzForm u v = ⟪prodL2Equiv (lorentzFlip u), prodL2Equiv v⟫_ℝ := by
  simp [lorentzForm_apply, WithLp.prod_inner_apply]
  ring

section FiniteDim

variable [FiniteDimensional ℝ V]

instance : SecondCountableTopology (OrthochronousLorentz V) :=
  isInducing_toCLM.secondCountableTopology

/-- Explicit linear Lorentz adjoint `L ↦ J ∘ L^* ∘ J` on `(ℝ × V) →L[ℝ] (ℝ × V)`. -/
def lorentzAdjoint (L : (ℝ × V) →L[ℝ] (ℝ × V)) : (ℝ × V) →L[ℝ] (ℝ × V) :=
  let L₂ : WithLp 2 (ℝ × V) →L[ℝ] WithLp 2 (ℝ × V) :=
    (prodL2Equiv.toContinuousLinearMap.comp L).comp prodL2Equiv.symm.toContinuousLinearMap
  let L₂_adj : WithLp 2 (ℝ × V) →L[ℝ] WithLp 2 (ℝ × V) :=
    ContinuousLinearMap.adjoint L₂
  ((lorentzFlip.toContinuousLinearMap.comp prodL2Equiv.symm.toContinuousLinearMap).comp
    L₂_adj).comp (prodL2Equiv.toContinuousLinearMap.comp lorentzFlip.toContinuousLinearMap)

theorem lorentzForm_lorentzAdjoint (L : (ℝ × V) →L[ℝ] (ℝ × V)) (u v : ℝ × V) :
    lorentzForm (lorentzAdjoint L u) v = lorentzForm u (L v) := by
  rw [lorentzForm_eq_inner_flip, lorentzForm_eq_inner_flip]
  simp only [lorentzAdjoint, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, lorentzFlip_comp_self, prodL2Equiv_apply,
    prodL2Equiv_symm_apply]
  have h := ContinuousLinearMap.adjoint_inner_left
    ((prodL2Equiv.toContinuousLinearMap.comp L).comp prodL2Equiv.symm.toContinuousLinearMap)
    (prodL2Equiv v) (prodL2Equiv (lorentzFlip u))
  simpa only [prodL2Equiv_apply, prodL2Equiv_symm_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe] using h

/-- For every `g ∈ O⁺(V)`, its inverse is its Lorentz adjoint `J ∘ g^* ∘ J`. -/
theorem toCLM_inv_eq_lorentzAdjoint (g : OrthochronousLorentz V) :
    g⁻¹.toCLM = lorentzAdjoint g.toCLM := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  have h1 : ∀ v, lorentzForm (g⁻¹ u) v = lorentzForm (lorentzAdjoint g.toCLM u) v := fun v ↦ by
    rw [lorentzForm_lorentzAdjoint, ← g.lorentzForm_map (g⁻¹ u) v, toCLM_apply, apply_inv_apply]
  have hdiff : ∀ v, lorentzForm (g⁻¹ u - lorentzAdjoint g.toCLM u) v = 0 := fun v ↦ by
    rw [map_sub, sub_apply, sub_eq_zero]
    exact h1 v
  have hzero : g⁻¹ u - lorentzAdjoint g.toCLM u = 0 := by
    set d := g⁻¹ u - lorentzAdjoint g.toCLM u
    have hd1 : d.1 = 0 := by
      have := hdiff (1, 0)
      simpa [lorentzForm_apply] using this
    have hd2 : d.2 = 0 := by
      have := hdiff (0, d.2)
      simpa [lorentzForm_apply, real_inner_self_eq_norm_sq] using this
    exact Prod.ext hd1 hd2
  exact sub_eq_zero.mp hzero

theorem continuous_lorentzAdjoint : Continuous (lorentzAdjoint (V := V)) := by
  have hlin : IsLinearMap ℝ (lorentzAdjoint (V := V)) :=
    { map_add := fun L₁ L₂ ↦ ContinuousLinearMap.ext fun u ↦ by
        simp only [lorentzAdjoint, add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.comp_add,
          ContinuousLinearMap.add_comp, map_add]
      map_smul := fun c L ↦ ContinuousLinearMap.ext fun u ↦ by
        simp only [lorentzAdjoint, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.comp_smul,
          ContinuousLinearMap.smul_comp, map_smulₛₗ, RCLike.conj_to_real] }
  exact hlin.mk'.continuous_of_finiteDimensional

instance : IsTopologicalGroup (OrthochronousLorentz V) where
  continuous_mul := by
    rw [(isInducing_toCLM (V := V)).continuous_iff]
    change Continuous (fun p : OrthochronousLorentz V × OrthochronousLorentz V ↦
      p.1.toCLM.comp p.2.toCLM)
    exact (isBoundedBilinearMap_comp (𝕜 := ℝ) (E := ℝ × V) (F := ℝ × V)
      (G := ℝ × V)).continuous.comp (continuous_toCLM.prodMap continuous_toCLM)
  continuous_inv := by
    rw [(isInducing_toCLM (V := V)).continuous_iff]
    change Continuous (fun g : OrthochronousLorentz V ↦ g⁻¹.toCLM)
    have hfun : (fun g : OrthochronousLorentz V ↦ g⁻¹.toCLM) = lorentzAdjoint ∘ toCLM :=
      funext toCLM_inv_eq_lorentzAdjoint
    rw [hfun]
    exact continuous_lorentzAdjoint.comp continuous_toCLM

/-- The range of `toCLM` is closed in `(ℝ × V) →L[ℝ] (ℝ × V)`. -/
theorem isClosed_range_toCLM : IsClosed (range (toCLM (V := V))) := by
  have hr : range (toCLM (V := V)) =
      (⋂ u : ℝ × V, ⋂ v : ℝ × V,
        {L : (ℝ × V) →L[ℝ] (ℝ × V) | lorentzForm (L u) (L v) = lorentzForm u v}) ∩
      {L : (ℝ × V) →L[ℝ] (ℝ × V) | 1 ≤ (L (1, 0)).1} := by
    ext L
    simp only [mem_range, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨fun u v ↦ g.lorentzForm_map u v, g.one_le_base_time⟩
    · rintro ⟨hL, hpos⟩
      have hinj : Function.Injective L := injective_of_lorentzForm_map hL
      have hsurj : Function.Surjective L :=
        LinearMap.surjective_of_injective (f := L.toLinearMap) hinj
      let e : (ℝ × V) ≃L[ℝ] (ℝ × V) :=
        (LinearEquiv.ofBijective L.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv
      exact ⟨⟨e, hL, zero_lt_one.trans_le hpos⟩, rfl⟩
  rw [hr]
  refine (isClosed_iInter fun u ↦ isClosed_iInter fun v ↦ ?_).inter ?_
  · exact isClosed_eq
      ((lorentzForm.continuous₂).comp
        (((ContinuousLinearMap.apply ℝ (ℝ × V) u).continuous).prodMk
          ((ContinuousLinearMap.apply ℝ (ℝ × V) v).continuous)))
      continuous_const
  · exact isClosed_le continuous_const
      (continuous_fst.comp (ContinuousLinearMap.apply ℝ (ℝ × V) (1, 0)).continuous)

theorem isClosedEmbedding_toCLM : IsClosedEmbedding (toCLM (V := V)) :=
  ⟨isEmbedding_toCLM, isClosed_range_toCLM⟩

instance : LocallyCompactSpace (OrthochronousLorentz V) :=
  isClosedEmbedding_toCLM.locallyCompactSpace

/-- Determinant homomorphism `O⁺(V) →* ℝˣ`. -/
def detHom : OrthochronousLorentz V →* ℝˣ where
  toFun g := Units.mkOfMulEqOne g.toCLM.toLinearMap.det g⁻¹.toCLM.toLinearMap.det (by
    rw [← LinearMap.det_comp]
    have h : g.toCLM.toLinearMap.comp g⁻¹.toCLM.toLinearMap = LinearMap.id :=
      LinearMap.ext fun v ↦ g.apply_inv_apply v
    rw [h, LinearMap.det_id])
  map_one' := by
    ext
    simp [toCLM_one]
  map_mul' g₁ g₂ := by
    ext
    simp [toCLM_mul, LinearMap.det_comp]

omit [FiniteDimensional ℝ V] in
theorem detHom_apply_val (g : OrthochronousLorentz V) :
    (detHom g : ℝ) = g.toCLM.toLinearMap.det := rfl

theorem det_sq_eq_one (g : OrthochronousLorentz V) :
    (detHom g : ℝ) ^ 2 = 1 := by
  have h1 : (detHom g : ℝ) * (detHom g⁻¹ : ℝ) = 1 := by
    have := congrArg Units.val (map_mul detHom g g⁻¹)
    rw [mul_inv_cancel, map_one, Units.val_one, Units.val_mul] at this
    exact this.symm
  have hdet_inv : (detHom g⁻¹ : ℝ) = (detHom g : ℝ) := by
    rw [detHom_apply_val, detHom_apply_val, toCLM_inv_eq_lorentzAdjoint]
    let L₂ : WithLp 2 (ℝ × V) →L[ℝ] WithLp 2 (ℝ × V) :=
      (prodL2Equiv.toContinuousLinearMap.comp g.toCLM).comp
        prodL2Equiv.symm.toContinuousLinearMap
    have hadj : (ContinuousLinearMap.adjoint L₂).toLinearMap.det = L₂.toLinearMap.det := by
      let b := stdOrthonormalBasis ℝ (WithLp 2 (ℝ × V))
      rw [← LinearMap.det_toMatrix b.toBasis, ← LinearMap.det_toMatrix b.toBasis]
      have hm : LinearMap.toMatrix b.toBasis b.toBasis
            (ContinuousLinearMap.adjoint L₂).toLinearMap =
          Matrix.transpose (LinearMap.toMatrix b.toBasis b.toBasis L₂.toLinearMap) := by
        ext i j
        rw [Matrix.transpose_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
          b.coe_toBasis, b.coe_toBasis_repr_apply, b.coe_toBasis_repr_apply,
          b.repr_apply_apply, b.repr_apply_apply]
        exact (ContinuousLinearMap.adjoint_inner_right L₂ (b i) (b j)).trans
          (real_inner_comm _ _)
      rw [hm, Matrix.det_transpose]
    have hconj1 : (lorentzAdjoint g.toCLM).toLinearMap.det =
        (ContinuousLinearMap.adjoint L₂).toLinearMap.det := by
      let e : WithLp 2 (ℝ × V) ≃ₗ[ℝ] (ℝ × V) :=
        (lorentzFlip.trans prodL2Equiv).symm.toLinearEquiv
      have hcomp : (lorentzAdjoint g.toCLM).toLinearMap =
          e.toLinearMap.comp
            ((ContinuousLinearMap.adjoint L₂).toLinearMap.comp e.symm.toLinearMap) :=
        LinearMap.ext fun _ ↦ rfl
      rw [hcomp, LinearMap.det_conj]
    have hconj2 : L₂.toLinearMap.det = g.toCLM.toLinearMap.det := by
      let e : (ℝ × V) ≃ₗ[ℝ] WithLp 2 (ℝ × V) := prodL2Equiv.toLinearEquiv
      have hcomp : L₂.toLinearMap =
          e.toLinearMap.comp (g.toCLM.toLinearMap.comp e.symm.toLinearMap) :=
        LinearMap.ext fun _ ↦ rfl
      rw [hcomp, LinearMap.det_conj]
    rw [hconj1, hadj, hconj2]
  calc (detHom g : ℝ) ^ 2 = (detHom g : ℝ) * (detHom g : ℝ) := sq _
    _ = (detHom g : ℝ) * (detHom g⁻¹ : ℝ) := by rw [hdet_inv]
    _ = 1 := h1

theorem det_eq_one_or_neg_one (g : OrthochronousLorentz V) :
    (detHom g : ℝ) = 1 ∨ (detHom g : ℝ) = -1 :=
  sq_eq_one_iff.mp (det_sq_eq_one g)

theorem continuous_det : Continuous (fun g : OrthochronousLorentz V ↦ (detHom g : ℝ)) := by
  let b := Module.finBasis ℝ (ℝ × V)
  have hfun : (fun g : OrthochronousLorentz V ↦ (detHom g : ℝ)) =
      fun g ↦ (LinearMap.toMatrix b b g.toCLM.toLinearMap).det := by
    funext g
    rw [detHom_apply_val, LinearMap.det_toMatrix]
  rw [hfun]
  refine Continuous.matrix_det (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
  have hentry : (fun g : OrthochronousLorentz V ↦
      LinearMap.toMatrix b b g.toCLM.toLinearMap i j) =
      fun g ↦ b.equivFun (g.toCLM (b j)) i := funext fun g ↦ by
    rw [LinearMap.toMatrix_apply, Module.Basis.equivFun_apply]
    rfl
  rw [hentry]
  exact ((continuous_apply i).comp
    b.equivFun.toContinuousLinearEquiv.continuous).comp
    ((ContinuousLinearMap.apply ℝ (ℝ × V) (b j)).continuous.comp continuous_toCLM)

end FiniteDim

/-! ### 3. Actions on `hyperboloid V` and the visual boundary `Metric.sphere 0 1` -/

/-- Action of `O⁺(V)` on `hyperboloid V`. -/
instance : MulAction (OrthochronousLorentz V) (hyperboloid V) where
  smul g p := ⟨g (p : ℝ × V), g.map_mem_hyperboloid p.property⟩
  one_smul _ := Subtype.ext rfl
  mul_smul _ _ _ := Subtype.ext rfl

@[simp]
theorem coe_smul_hyperboloid (g : OrthochronousLorentz V) (p : hyperboloid V) :
    ((g • p : hyperboloid V) : ℝ × V) = g (p : ℝ × V) := rfl

/-- The action of `O⁺(V)` preserves `Hyperboloid.hyperboloidDist`. -/
@[simp]
theorem hyperboloidDist_smul (g : OrthochronousLorentz V) (p q : hyperboloid V) :
    Hyperboloid.hyperboloidDist (g • p) (g • q) = Hyperboloid.hyperboloidDist p q := by
  simp only [Hyperboloid.hyperboloidDist_def, coe_smul_hyperboloid, lorentzForm_map]

/-- Continuous action of `O⁺(V)` on `hyperboloid V`. -/
theorem continuous_smul_hyperboloid :
    Continuous (fun p : OrthochronousLorentz V × hyperboloid V ↦ p.1 • p.2) := by
  refine Continuous.subtype_mk ?_ _
  exact ((isBoundedBilinearMap_apply (E := ℝ × V) (F := ℝ × V)).continuous.comp
    (continuous_toCLM.prodMap continuous_subtypeVal))

/-- For `θ ∈ Metric.sphere (0 : V) 1`, the lightlike vector `(1, θ)` maps to a vector with
strictly positive time coordinate under any `g ∈ O⁺(V)`. -/
theorem lightlike_time_pos (g : OrthochronousLorentz V) (θ : Metric.sphere (0 : V) 1) :
    0 < (g (1, (θ : V))).1 := by
  have hθ : ‖(θ : V)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
  exact g.map_time_pos_of_norm_le zero_lt_one (by simp [hθ])

theorem norm_smul_sphere_aux (g : OrthochronousLorentz V) (θ : Metric.sphere (0 : V) 1) :
    ‖((g (1, (θ : V))).1)⁻¹ • (g (1, (θ : V))).2‖ = 1 := by
  have hθ : ‖(θ : V)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
  have hq : minkowskiNormSq (g (1, (θ : V))) = 0 := by
    rw [g.minkowskiNormSq_map, minkowskiNormSq_def, hθ]
    ring
  rw [minkowskiNormSq_def] at hq
  have ht : 0 < (g (1, (θ : V))).1 := g.lightlike_time_pos θ
  have hnorm : ‖(g (1, (θ : V))).2‖ = (g (1, (θ : V))).1 := by
    nlinarith [norm_nonneg (g (1, (θ : V))).2]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), hnorm, inv_mul_cancel₀ ht.ne']

/-- Projective conformal action of `O⁺(V)` on the unit sphere `Metric.sphere (0 : V) 1`. -/
instance : MulAction (OrthochronousLorentz V) (Metric.sphere (0 : V) 1) where
  smul g θ := ⟨((g (1, (θ : V))).1)⁻¹ • (g (1, (θ : V))).2,
    mem_sphere_zero_iff_norm.mpr (g.norm_smul_sphere_aux θ)⟩
  one_smul θ := by
    apply Subtype.ext
    change (((1 : OrthochronousLorentz V) (1, (θ : V))).1)⁻¹ •
      ((1 : OrthochronousLorentz V) (1, (θ : V))).2 = (θ : V)
    simp
  mul_smul g₁ g₂ θ := by
    apply Subtype.ext
    set t₂ := (g₂ (1, (θ : V))).1
    have ht₂ : 0 < t₂ := g₂.lightlike_time_pos θ
    have hvec : (1, t₂⁻¹ • (g₂ (1, (θ : V))).2) = t₂⁻¹ • g₂ (1, (θ : V)) := by
      ext
      · simp [t₂, inv_mul_cancel₀ ht₂.ne']
      · rfl
    change (((g₁ * g₂) (1, (θ : V))).1)⁻¹ • ((g₁ * g₂) (1, (θ : V))).2 =
      ((g₁ (1, t₂⁻¹ • (g₂ (1, (θ : V))).2)).1)⁻¹ • (g₁ (1, t₂⁻¹ • (g₂ (1, (θ : V))).2)).2
    rw [hvec, map_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_inv, inv_inv, smul_smul]
    have hc : t₂ * (g₁ (g₂ (1, (θ : V)))).1⁻¹ * t₂⁻¹ = (g₁ (g₂ (1, (θ : V)))).1⁻¹ := by
      rw [mul_right_comm, mul_inv_cancel₀ ht₂.ne', one_mul]
    rw [hc]
    rfl

@[simp]
theorem coe_smul_sphere (g : OrthochronousLorentz V) (θ : Metric.sphere (0 : V) 1) :
    ((g • θ : Metric.sphere (0 : V) 1) : V) =
      ((g (1, (θ : V))).1)⁻¹ • (g (1, (θ : V))).2 := rfl

/-- The lightlike vector `(1, g • θ)` is a positive scalar multiple of `g (1, θ)`. -/
theorem lightlike_smul_sphere (g : OrthochronousLorentz V) (θ : Metric.sphere (0 : V) 1) :
    ((1 : ℝ), ((g • θ : Metric.sphere (0 : V) 1) : V)) =
      ((g (1, (θ : V))).1)⁻¹ • g (1, (θ : V)) := by
  have ht : 0 < (g (1, (θ : V))).1 := g.lightlike_time_pos θ
  ext
  · simp [inv_mul_cancel₀ ht.ne']
  · rfl

theorem continuous_smul_sphere :
    Continuous (fun p : OrthochronousLorentz V × Metric.sphere (0 : V) 1 ↦ p.1 • p.2) := by
  refine Continuous.subtype_mk ?_ _
  have hact : Continuous (fun p : OrthochronousLorentz V × Metric.sphere (0 : V) 1 ↦
      p.1 (1, (p.2 : V))) :=
    (isBoundedBilinearMap_apply (E := ℝ × V) (F := ℝ × V)).continuous.comp
      (continuous_toCLM.prodMap (continuous_const.prodMk continuous_subtypeVal))
  exact ((continuous_fst.comp hact).inv₀ fun p ↦ (p.1.lightlike_time_pos p.2).ne').smul
    (continuous_snd.comp hact)

end OrthochronousLorentz

variable (V) in
/-- The **special orthochronous Lorentz group** `SO⁺(V) = ker (detHom)` of orientation-preserving
hyperbolic isometries. -/
def specialOrthochronousLorentzSubgroup :
    Subgroup (OrthochronousLorentz V) :=
  (OrthochronousLorentz.detHom (V := V)).ker

variable (V) in
/-- Bundled type for `SO⁺(V)`. -/
abbrev SpecialOrthochronousLorentz : Type _ :=
  specialOrthochronousLorentzSubgroup V

theorem mem_specialOrthochronousLorentzSubgroup
    {g : OrthochronousLorentz V} :
    g ∈ specialOrthochronousLorentzSubgroup V ↔ (OrthochronousLorentz.detHom g : ℝ) = 1 := by
  rw [specialOrthochronousLorentzSubgroup, MonoidHom.mem_ker, Units.ext_iff]
  rfl

theorem isClosed_specialOrthochronousLorentzSubgroup [FiniteDimensional ℝ V] :
    IsClosed (specialOrthochronousLorentzSubgroup V : Set (OrthochronousLorentz V)) := by
  have heq : (specialOrthochronousLorentzSubgroup V : Set (OrthochronousLorentz V)) =
      {g | (OrthochronousLorentz.detHom g : ℝ) = 1} := by
    ext g; exact mem_specialOrthochronousLorentzSubgroup
  rw [heq]
  exact isClosed_eq OrthochronousLorentz.continuous_det continuous_const

instance [FiniteDimensional ℝ V] : LocallyCompactSpace (SpecialOrthochronousLorentz V) :=
  (isClosed_specialOrthochronousLorentzSubgroup
    (V := V)).isClosedEmbedding_subtypeVal.locallyCompactSpace

end OrthochronousLorentzDef

end TauCeti
end
