module

public import PaperLib.Geometry.Complex.TorusBundle
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Algebra.Module.ZLattice.Quotient
public import TauCeti.Geometry.Manifold.Algebra.Quotient

import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.Module
import TauCeti.Algebra.Module.ZLattice.Basic
import TauCeti.Topology.Algebra.Module.DiscretePreimage
import TauCeti.Topology.Covering.Convex
import TauCeti.Topology.Covering.Quotient

/-!
# Holomorphic Homomorphisms and Duals of Complex Tori

Holomorphic homomorphisms between complex tori `AddAction.orbitRel.Quotient L₁ V₁ →+
AddAction.orbitRel.Quotient L₂ V₂`, the covering-lift theorem producing unique analytic and
rational representations, period matrices and the Hurwitz equation, the isomorphism criterion,
dual complex tori via continuous conjugate-linear functionals, and concrete witnesses on
`TauCeti.GaussianComplexTorus`.

## Main declarations

- `Complex.ComplexTorusHom`, `Complex.ComplexTorusHom.id`, `Complex.ComplexTorusHom.comp`,
  `Complex.ComplexTorusHom.ofLinearMap`: holomorphic group homomorphisms of complex tori,
  their `AddCommGroup` structure, and construction from lattice-preserving $\mathbb{C}$-linear
  maps.
- `Complex.ComplexTorusHom.existsUnique_linearMap_lift`, `Complex.ComplexTorusHom.analyticRep`,
  `Complex.ComplexTorusHom.rationalRep`, `Complex.ComplexTorusHom.equivLinearMap`: covering
  lifting of holomorphic torus homomorphisms, analytic and rational representations, and
  functoriality.
- `Complex.periodMatrix`, `Complex.ComplexTorusHom.hurwitz_equation`: period matrices and the
  Hurwitz relation intertwining the analytic and rational representations.
- `Complex.ComplexTorusHom.bijective_iff`, `Complex.ComplexTorusHom.invOfBijective`:
  characterization of biholomorphic isomorphisms of complex tori.
- `Complex.DualTorusSpace`, `Complex.DualTorusSpace.ofContinuousLinearMap`,
  `Complex.DualTorusSpace.toContinuousLinearMap`, `Complex.DualTorusSpace.ext`,
  `Complex.dualTorusSpaceRealEquiv`, `Complex.dualTorusSpaceRealContinuousEquiv`,
  `Complex.dualLattice`, `Complex.instDiscreteTopologyDualLattice`,
  `Complex.instIsZLatticeRealDualLattice`, `Complex.dualBasis`: the dual complex torus space of
  continuous conjugate-linear functionals, real duality equivalence, discreteness and fullness of
  the dual lattice, and dual lattice basis.
- `Complex.gaussianSpanBasis`, `Complex.gaussianMulOneAddI`, `Complex.gaussianDualPoint`: concrete
  non-vacuity witnesses on `TauCeti.GaussianComplexTorus`.

## References

* Juliana Coelho, *Type of homomorphisms of complex tori*, arXiv:2608.28655 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Function Set
open scoped ContDiff Manifold Matrix

namespace Complex

noncomputable section

/-! ### Part 1: Holomorphic homomorphisms of complex tori -/

/-- A holomorphic homomorphism between complex tori `V₁ / L₁` and `V₂ / L₂`, consisting of an
additive group homomorphism that is complex analytic (`ContMDiff 𝓘(ℂ, V₁) 𝓘(ℂ, V₂) ω`). -/
structure ComplexTorusHom {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [LocallyCompactSpace V₁] [LocallyCompactSpace V₂]
    (L₁ : Submodule ℤ V₁) (L₂ : Submodule ℤ V₂) [DiscreteTopology L₁] [DiscreteTopology L₂]
    extends AddAction.orbitRel.Quotient L₁ V₁ →+ AddAction.orbitRel.Quotient L₂ V₂ where
  contMDiff_toFun : ContMDiff 𝓘(ℂ, V₁) 𝓘(ℂ, V₂) ω toFun

namespace ComplexTorusHom

section Basic

variable {V₁ V₂ V₃ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [LocallyCompactSpace V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [LocallyCompactSpace V₂]
  [NormedAddCommGroup V₃] [NormedSpace ℂ V₃] [LocallyCompactSpace V₃]
  {L₁ : Submodule ℤ V₁} {L₂ : Submodule ℤ V₂} {L₃ : Submodule ℤ V₃}
  [DiscreteTopology L₁] [DiscreteTopology L₂] [DiscreteTopology L₃]

instance : FunLike (ComplexTorusHom L₁ L₂)
    (AddAction.orbitRel.Quotient L₁ V₁) (AddAction.orbitRel.Quotient L₂ V₂) where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact DFunLike.coe_injective h

instance : AddMonoidHomClass (ComplexTorusHom L₁ L₂)
    (AddAction.orbitRel.Quotient L₁ V₁) (AddAction.orbitRel.Quotient L₂ V₂) where
  map_add f := f.map_add'
  map_zero f := f.map_zero'

@[ext]
theorem ext {f g : ComplexTorusHom L₁ L₂} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

theorem toAddMonoidHom_injective :
    Injective (toAddMonoidHom : ComplexTorusHom L₁ L₂ →
      AddAction.orbitRel.Quotient L₁ V₁ →+ AddAction.orbitRel.Quotient L₂ V₂) :=
  fun _ _ h ↦ ext fun x ↦ DFunLike.congr_fun h x

@[simp]
theorem coe_toAddMonoidHom (f : ComplexTorusHom L₁ L₂) : ⇑f.toAddMonoidHom = f := rfl

theorem contMDiff (f : ComplexTorusHom L₁ L₂) :
    ContMDiff 𝓘(ℂ, V₁) 𝓘(ℂ, V₂) ω f :=
  f.contMDiff_toFun

theorem continuous (f : ComplexTorusHom L₁ L₂) : Continuous f :=
  f.contMDiff.continuous

variable (L₁) in
/-- The identity holomorphic homomorphism on `V₁ / L₁`. -/
def id : ComplexTorusHom L₁ L₁ where
  toAddMonoidHom := AddMonoidHom.id _
  contMDiff_toFun := contMDiff_id

@[simp, grind =]
theorem id_apply (x : AddAction.orbitRel.Quotient L₁ V₁) : id L₁ x = x := rfl

@[simp]
theorem id_toAddMonoidHom :
    (id L₁).toAddMonoidHom = AddMonoidHom.id (AddAction.orbitRel.Quotient L₁ V₁) := rfl

/-- Composition of holomorphic homomorphisms of complex tori. -/
def comp (g : ComplexTorusHom L₂ L₃) (f : ComplexTorusHom L₁ L₂) : ComplexTorusHom L₁ L₃ where
  toAddMonoidHom := g.toAddMonoidHom.comp f.toAddMonoidHom
  contMDiff_toFun := g.contMDiff.comp f.contMDiff

@[simp, grind =]
theorem comp_apply (g : ComplexTorusHom L₂ L₃) (f : ComplexTorusHom L₁ L₂)
    (x : AddAction.orbitRel.Quotient L₁ V₁) : comp g f x = g (f x) := rfl

@[simp]
theorem comp_toAddMonoidHom (g : ComplexTorusHom L₂ L₃) (f : ComplexTorusHom L₁ L₂) :
    (comp g f).toAddMonoidHom = g.toAddMonoidHom.comp f.toAddMonoidHom := rfl

@[simp]
theorem comp_id (f : ComplexTorusHom L₁ L₂) : f.comp (id L₁) = f := ext fun _ ↦ rfl

@[simp]
theorem id_comp (f : ComplexTorusHom L₁ L₂) : (id L₂).comp f = f := ext fun _ ↦ rfl

theorem comp_assoc {V₄ : Type*} [NormedAddCommGroup V₄] [NormedSpace ℂ V₄]
    [LocallyCompactSpace V₄] {L₄ : Submodule ℤ V₄} [DiscreteTopology L₄]
    (h : ComplexTorusHom L₃ L₄) (g : ComplexTorusHom L₂ L₃) (f : ComplexTorusHom L₁ L₂) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

instance : Zero (ComplexTorusHom L₁ L₂) where
  zero :=
    { toAddMonoidHom := 0
      contMDiff_toFun := contMDiff_const }

instance : Add (ComplexTorusHom L₁ L₂) where
  add f g :=
    { toAddMonoidHom := f.toAddMonoidHom + g.toAddMonoidHom
      contMDiff_toFun := f.contMDiff.add g.contMDiff }

instance : Neg (ComplexTorusHom L₁ L₂) where
  neg f :=
    { toAddMonoidHom := -f.toAddMonoidHom
      contMDiff_toFun := f.contMDiff.neg }

instance : Sub (ComplexTorusHom L₁ L₂) where
  sub f g :=
    { toAddMonoidHom := f.toAddMonoidHom - g.toAddMonoidHom
      contMDiff_toFun := f.contMDiff.sub g.contMDiff }

@[simp]
theorem zero_toAddMonoidHom :
    (0 : ComplexTorusHom L₁ L₂).toAddMonoidHom = 0 := rfl

@[simp]
theorem add_toAddMonoidHom (f g : ComplexTorusHom L₁ L₂) :
    (f + g).toAddMonoidHom = f.toAddMonoidHom + g.toAddMonoidHom := rfl

@[simp]
theorem neg_toAddMonoidHom (f : ComplexTorusHom L₁ L₂) :
    (-f).toAddMonoidHom = -f.toAddMonoidHom := rfl

@[simp]
theorem sub_toAddMonoidHom (f g : ComplexTorusHom L₁ L₂) :
    (f - g).toAddMonoidHom = f.toAddMonoidHom - g.toAddMonoidHom := rfl

instance : SMul ℕ (ComplexTorusHom L₁ L₂) where
  smul := Nat.rec 0 fun _ f_ih f ↦ f_ih f + f

theorem nsmul_toAddMonoidHom (n : ℕ) (f : ComplexTorusHom L₁ L₂) :
    (n • f).toAddMonoidHom = n • f.toAddMonoidHom := by
  induction n with
  | zero =>
    change (0 : ComplexTorusHom L₁ L₂).toAddMonoidHom = 0 • f.toAddMonoidHom
    simp
  | succ n ih =>
    change (n • f + f).toAddMonoidHom = (n + 1) • f.toAddMonoidHom
    rw [add_toAddMonoidHom, ih, succ_nsmul]

instance : SMul ℤ (ComplexTorusHom L₁ L₂) where
  smul n f := match n with
    | (k : ℕ) => k • f
    | .negSucc k => -((k + 1) • f)

theorem zsmul_toAddMonoidHom (n : ℤ) (f : ComplexTorusHom L₁ L₂) :
    (n • f).toAddMonoidHom = n • f.toAddMonoidHom := by
  cases n with
  | ofNat k =>
    change (k • f).toAddMonoidHom = (k : ℤ) • f.toAddMonoidHom
    rw [nsmul_toAddMonoidHom, natCast_zsmul]
  | negSucc k =>
    change (-((k + 1) • f)).toAddMonoidHom = Int.negSucc k • f.toAddMonoidHom
    rw [neg_toAddMonoidHom, nsmul_toAddMonoidHom, negSucc_zsmul]

instance : AddCommGroup (ComplexTorusHom L₁ L₂) :=
  toAddMonoidHom_injective.addCommGroup toAddMonoidHom rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun f n ↦ nsmul_toAddMonoidHom n f)
    (fun f n ↦ zsmul_toAddMonoidHom n f)

@[simp, grind =]
theorem zero_apply (x : AddAction.orbitRel.Quotient L₁ V₁) :
    (0 : ComplexTorusHom L₁ L₂) x = 0 := rfl

@[simp, grind =]
theorem add_apply (f g : ComplexTorusHom L₁ L₂) (x : AddAction.orbitRel.Quotient L₁ V₁) :
    (f + g) x = f x + g x := rfl

@[simp, grind =]
theorem neg_apply (f : ComplexTorusHom L₁ L₂) (x : AddAction.orbitRel.Quotient L₁ V₁) :
    (-f) x = -f x := rfl

@[simp, grind =]
theorem sub_apply (f g : ComplexTorusHom L₁ L₂) (x : AddAction.orbitRel.Quotient L₁ V₁) :
    (f - g) x = f x - g x := rfl

@[simp]
theorem nsmul_apply (n : ℕ) (f : ComplexTorusHom L₁ L₂)
    (x : AddAction.orbitRel.Quotient L₁ V₁) : (n • f) x = n • f x := by
  rw [← coe_toAddMonoidHom, nsmul_toAddMonoidHom, AddMonoidHom.smul_apply, coe_toAddMonoidHom]

@[simp]
theorem zsmul_apply (n : ℤ) (f : ComplexTorusHom L₁ L₂)
    (x : AddAction.orbitRel.Quotient L₁ V₁) : (n • f) x = n • f x := by
  rw [← coe_toAddMonoidHom, zsmul_toAddMonoidHom, AddMonoidHom.zsmul_apply, coe_toAddMonoidHom]

end Basic

section OfLinearMap

variable {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [NormedSpace ℂ V₁]
  [IsScalarTower ℝ ℂ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [NormedSpace ℂ V₂]
  [IsScalarTower ℝ ℂ V₂] [FiniteDimensional ℝ V₂]
  (L₁ : Submodule ℤ V₁) (L₂ : Submodule ℤ V₂) [DiscreteTopology L₁] [DiscreteTopology L₂]

/-- Construct a holomorphic homomorphism of complex tori from a $\mathbb{C}$-linear map
$F : V_1 \to V_2$ satisfying $F(L_1) \subseteq L_2$. -/
def ofLinearMap (F : V₁ →ₗ[ℂ] V₂) (hF : L₁.map (F.restrictScalars ℤ) ≤ L₂) :
    ComplexTorusHom L₁ L₂ where
  toAddMonoidHom := L₁.orbitRelQuotientMap L₂ (F.restrictScalars ℤ)
    (Submodule.map_le_iff_le_comap.mp hF)
  contMDiff_toFun := by
    have : FiniteDimensional ℂ V₁ := .of_restrictScalars_finite ℝ ℂ V₁
    exact Submodule.contMDiff_orbitRelQuotientMap L₁ L₂ (F.restrictScalars ℤ)
      (Submodule.map_le_iff_le_comap.mp hF) F.toContinuousLinearMap.contDiff

variable {L₁ L₂}

omit [IsScalarTower ℝ ℂ V₂] in
@[grind =]
theorem ofLinearMap_apply_mk (F : V₁ →ₗ[ℂ] V₂) (hF : L₁.map (F.restrictScalars ℤ) ≤ L₂)
    (x : V₁) :
    ofLinearMap L₁ L₂ F hF (Quotient.mk (AddAction.orbitRel L₁ V₁) x) =
      Quotient.mk (AddAction.orbitRel L₂ V₂) (F x) :=
  L₁.orbitRelQuotientMap_mk L₂ (F.restrictScalars ℤ) (Submodule.map_le_iff_le_comap.mp hF) x

omit [IsScalarTower ℝ ℂ V₂] in
@[simp]
theorem ofLinearMap_toAddMonoidHom (F : V₁ →ₗ[ℂ] V₂)
    (hF : L₁.map (F.restrictScalars ℤ) ≤ L₂) :
    (ofLinearMap L₁ L₂ F hF).toAddMonoidHom =
      L₁.orbitRelQuotientMap L₂ (F.restrictScalars ℤ) (Submodule.map_le_iff_le_comap.mp hF) := rfl

omit [IsScalarTower ℝ ℂ V₂] in
@[simp]
theorem ofLinearMap_id :
    ofLinearMap L₁ L₁ (LinearMap.id : V₁ →ₗ[ℂ] V₁) (by simp) = id L₁ := by
  ext x
  induction x using Quotient.inductionOn with | h v =>
  rw [ofLinearMap_apply_mk, LinearMap.id_apply, id_apply]

theorem ofLinearMap_comp {V₃ : Type*} [NormedAddCommGroup V₃] [NormedSpace ℝ V₃]
    [NormedSpace ℂ V₃] [FiniteDimensional ℝ V₃]
    {L₃ : Submodule ℤ V₃} [DiscreteTopology L₃]
    (G : V₂ →ₗ[ℂ] V₃) (hG : L₂.map (G.restrictScalars ℤ) ≤ L₃)
    (F : V₁ →ₗ[ℂ] V₂) (hF : L₁.map (F.restrictScalars ℤ) ≤ L₂)
    (hGF : L₁.map ((G.comp F).restrictScalars ℤ) ≤ L₃ := by
      have : (G.comp F).restrictScalars ℤ = (G.restrictScalars ℤ).comp (F.restrictScalars ℤ) := rfl
      rw [this, ← Submodule.map_comp]
      exact (Submodule.map_mono hF).trans hG) :
    ofLinearMap L₁ L₃ (G.comp F) hGF = (ofLinearMap L₂ L₃ G hG).comp (ofLinearMap L₁ L₂ F hF) := by
  ext x
  induction x using Quotient.inductionOn with | h v =>
  rw [ofLinearMap_apply_mk, LinearMap.comp_apply, comp_apply, ofLinearMap_apply_mk,
    ofLinearMap_apply_mk]

end OfLinearMap

section CoveringLift

variable {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [NormedSpace ℂ V₁]
  [IsScalarTower ℝ ℂ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [NormedSpace ℂ V₂]
  [IsScalarTower ℝ ℂ V₂] [FiniteDimensional ℝ V₂]
  {L₁ : Submodule ℤ V₁} {L₂ : Submodule ℤ V₂} [DiscreteTopology L₁] [DiscreteTopology L₂]

/-- **Covering-lift theorem**: every holomorphic homomorphism $f : V_1 / L_1 \to V_2 / L_2$ lifts
uniquely to a $\mathbb{C}$-linear map $F : V_1 \to V_2$ satisfying $F(L_1) \subseteq L_2$. -/
theorem existsUnique_linearMap_lift (f : ComplexTorusHom L₁ L₂) :
    ∃! F : V₁ →ₗ[ℂ] V₂, L₁.map (F.restrictScalars ℤ) ≤ L₂ ∧
      ∀ x : V₁, f (Quotient.mk (AddAction.orbitRel L₁ V₁) x) =
        Quotient.mk (AddAction.orbitRel L₂ V₂) (F x) := by
  let q₁ : V₁ → AddAction.orbitRel.Quotient L₁ V₁ := Quotient.mk (AddAction.orbitRel L₁ V₁)
  let q₂ : V₂ → AddAction.orbitRel.Quotient L₂ V₂ := Quotient.mk (AddAction.orbitRel L₂ V₂)
  have hq₂ : IsCoveringMap q₂ :=
    (AddSubgroup.isAddQuotientCoveringMap_quotientMk L₂.toAddSubgroup).isCoveringMap
  let fq : C((Set.univ : Set V₁), AddAction.orbitRel.Quotient L₂ V₂) :=
    ⟨fun x ↦ f (q₁ x.val), f.continuous.comp (continuous_quotient_mk'.comp continuous_subtypeVal)⟩
  obtain ⟨F₀, ⟨hF₀_zero, hF₀_comp⟩, -⟩ :=
    hq₂.existsUnique_continuousMap_lifts_of_convex (convex_univ (𝕜 := ℝ) (E := V₁))
      fq ⟨0, trivial⟩ (0 : V₂) (by simp [fq, q₁, q₂])
  let F : C(V₁, V₂) := ⟨fun x ↦ F₀ ⟨x, trivial⟩,
    F₀.continuous.comp (continuous_id.subtype_mk fun _ ↦ trivial)⟩
  have hF_zero : F 0 = 0 := hF₀_zero
  have hF_proj : ∀ x : V₁, q₂ (F x) = f (q₁ x) := fun x ↦ congrFun hF₀_comp ⟨x, trivial⟩
  have hF_add : ∀ x y : V₁, F (x + y) = F x + F y := fun x y ↦ by
    let g : V₁ → V₂ := fun z ↦ F (z + y) - (F z + F y)
    have hg_cont : Continuous g := by fun_prop
    have hg_mem : ∀ z : V₁, g z ∈ L₂ := fun z ↦ by
      rw [← L₂.orbitRelQuotient_mk_eq_zero_iff]
      change q₂ (F (z + y) - (F z + F y)) = 0
      dsimp only [q₂]
      rw [L₂.orbitRelQuotient_mk_sub, L₂.orbitRelQuotient_mk_add]
      change q₂ (F (z + y)) - (q₂ (F z) + q₂ (F y)) = 0
      rw [hF_proj, hF_proj, hF_proj]
      dsimp only [q₁]
      rw [L₁.orbitRelQuotient_mk_add, map_add, sub_self]
    have hg_const : g x = g 0 := isPreconnected_univ.constant_of_mapsTo
      (isDiscrete_iff_discreteTopology.mpr ‹DiscreteTopology L₂›) hg_cont.continuousOn
      (fun z _ ↦ hg_mem z) (mem_univ x) (mem_univ 0)
    have hg_zero : g 0 = 0 := by simp [g, hF_zero]
    rw [hg_zero] at hg_const
    exact sub_eq_zero.mp hg_const
  let F_add : V₁ →+ V₂ := ⟨⟨F, hF_zero⟩, hF_add⟩
  let F_real : V₁ →L[ℝ] V₂ := F_add.toRealLinearMap F.continuous
  have hF_loc : IsLocalDiffeomorphAt 𝓘(ℂ, V₂) 𝓘(ℂ, V₂) ω q₂ (F 0) :=
    TauCeti.isLocalDiffeomorph_addQuotientMk (F 0)
  have hF_eq_loc : F =ᶠ[nhds 0] hF_loc.localInverse ∘ (f ∘ q₁) := by
    have hcont : ContinuousAt F 0 := F.continuous.continuousAt
    filter_upwards [hcont.eventually hF_loc.localInverse_eventuallyEq_left] with z hz
    change F z = hF_loc.localInverse (f (q₁ z))
    rw [← hF_proj z]
    exact hz.symm
  have hF_contMDiff : ContMDiffAt 𝓘(ℂ, V₁) 𝓘(ℂ, V₂) ω F 0 := by
    have hq₁_cm : ContMDiffAt 𝓘(ℂ, V₁) 𝓘(ℂ, V₁) ω q₁ 0 :=
      (TauCeti.isLocalDiffeomorph_addQuotientMk (I := 𝓘(ℂ, V₁)) (n := ω) (0 : V₁)).contMDiffAt
    have hf_cm : ContMDiffAt 𝓘(ℂ, V₁) 𝓘(ℂ, V₂) ω f (q₁ 0) := f.contMDiff (q₁ 0)
    have hinv_cm : ContMDiffAt 𝓘(ℂ, V₂) 𝓘(ℂ, V₂) ω hF_loc.localInverse (f (q₁ 0)) := by
      rw [← hF_proj 0]
      exact hF_loc.localInverse_isLocalDiffeomorphAt.contMDiffAt
    exact (hinv_cm.comp 0 (hf_cm.comp 0 hq₁_cm)).congr_of_eventuallyEq hF_eq_loc
  have hF_diffC : DifferentiableAt ℂ F 0 :=
    mdifferentiableAt_iff_differentiableAt.mp (hF_contMDiff.mdifferentiableAt (by simp))
  have hF_fderiv : F_real = (fderiv ℂ F 0).restrictScalars ℝ :=
    (F_real.hasFDerivAt (x := 0)).unique (hF_diffC.hasFDerivAt.restrictScalars ℝ)
  let F_ℂ : V₁ →ₗ[ℂ] V₂ := (fderiv ℂ F 0).toLinearMap
  have hF_ℂ_apply : ∀ x : V₁, F_ℂ x = F x := fun x ↦ by
    change (fderiv ℂ F 0).restrictScalars ℝ x = F_real x
    rw [← hF_fderiv]
  refine ⟨F_ℂ, ⟨?_, fun x ↦ by dsimp only [q₁, q₂] at hF_proj; rw [hF_ℂ_apply x, hF_proj x]⟩, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [← L₂.orbitRelQuotient_mk_eq_zero_iff]
    change q₂ (F_ℂ x) = 0
    rw [hF_ℂ_apply x, hF_proj x]
    dsimp only [q₁]
    rw [L₁.orbitRelQuotient_mk_eq_zero_iff.mpr hx, map_zero]
  · intro G ⟨_, hG⟩
    have : FiniteDimensional ℂ V₁ := .of_restrictScalars_finite ℝ ℂ V₁
    have hdiff_cont : Continuous (fun x ↦ G x - F_ℂ x) :=
      G.continuous_of_finiteDimensional.sub F_ℂ.continuous_of_finiteDimensional
    have hdiff_mem : ∀ x : V₁, G x - F_ℂ x ∈ L₂ := fun x ↦ by
      rw [← L₂.orbitRelQuotient_mk_eq_mk_iff, ← hG x]
      dsimp only [q₁, q₂] at hF_proj
      rw [hF_ℂ_apply x, hF_proj x]
    ext x
    have hc := isPreconnected_univ.constant_of_mapsTo
      (isDiscrete_iff_discreteTopology.mpr ‹DiscreteTopology L₂›) hdiff_cont.continuousOn
      (fun z _ ↦ hdiff_mem z) (mem_univ x) (mem_univ 0)
    simp only [map_zero, sub_self, sub_eq_zero] at hc
    exact hc

end CoveringLift

section Representations

variable {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [NormedSpace ℂ V₁]
  [IsScalarTower ℝ ℂ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [NormedSpace ℂ V₂]
  [IsScalarTower ℝ ℂ V₂] [FiniteDimensional ℝ V₂]
  {L₁ : Submodule ℤ V₁} {L₂ : Submodule ℤ V₂} [DiscreteTopology L₁] [DiscreteTopology L₂]

/-- The **analytic representation** $\rho_a(f) : V_1 \to_{\mathbb{C}} V_2$ of a holomorphic
homomorphism of complex tori $f : V_1 / L_1 \to V_2 / L_2$: its unique $\mathbb{C}$-linear
covering lift. -/
def analyticRep (f : ComplexTorusHom L₁ L₂) : V₁ →ₗ[ℂ] V₂ :=
  Classical.choose f.existsUnique_linearMap_lift.exists

private theorem analyticRep_spec (f : ComplexTorusHom L₁ L₂) :
    L₁.map ((analyticRep f).restrictScalars ℤ) ≤ L₂ ∧
      ∀ x : V₁, f (Quotient.mk (AddAction.orbitRel L₁ V₁) x) =
        Quotient.mk (AddAction.orbitRel L₂ V₂) (analyticRep f x) :=
  Classical.choose_spec f.existsUnique_linearMap_lift.exists

theorem analyticRep_map_le (f : ComplexTorusHom L₁ L₂) :
    L₁.map ((analyticRep f).restrictScalars ℤ) ≤ L₂ :=
  (analyticRep_spec f).1

@[simp, grind =]
theorem apply_mk_eq_mk_analyticRep (f : ComplexTorusHom L₁ L₂) (x : V₁) :
    f (Quotient.mk (AddAction.orbitRel L₁ V₁) x) =
      Quotient.mk (AddAction.orbitRel L₂ V₂) (analyticRep f x) :=
  (analyticRep_spec f).2 x

theorem eq_analyticRep_of_lift (f : ComplexTorusHom L₁ L₂) {F : V₁ →ₗ[ℂ] V₂}
    (hF_map : L₁.map (F.restrictScalars ℤ) ≤ L₂)
    (hF_mk : ∀ x : V₁, f (Quotient.mk (AddAction.orbitRel L₁ V₁) x) =
      Quotient.mk (AddAction.orbitRel L₂ V₂) (F x)) :
    F = analyticRep f :=
  f.existsUnique_linearMap_lift.unique ⟨hF_map, hF_mk⟩ (analyticRep_spec f)

@[simp]
theorem ofLinearMap_analyticRep (f : ComplexTorusHom L₁ L₂) :
    ofLinearMap L₁ L₂ (analyticRep f) f.analyticRep_map_le = f := by
  ext x
  induction x using Quotient.inductionOn with | h v =>
  rw [ofLinearMap_apply_mk, apply_mk_eq_mk_analyticRep]

@[simp]
theorem analyticRep_ofLinearMap (F : V₁ →ₗ[ℂ] V₂) (hF : L₁.map (F.restrictScalars ℤ) ≤ L₂) :
    analyticRep (ofLinearMap L₁ L₂ F hF) = F :=
  (eq_analyticRep_of_lift _ hF (ofLinearMap_apply_mk F hF)).symm

@[simp]
theorem analyticRep_id :
    analyticRep (id L₁) = (LinearMap.id : V₁ →ₗ[ℂ] V₁) := by
  rw [← ofLinearMap_id (L₁ := L₁), analyticRep_ofLinearMap]

@[simp]
theorem analyticRep_zero : analyticRep (0 : ComplexTorusHom L₁ L₂) = 0 :=
  (eq_analyticRep_of_lift 0 (by simp) fun x ↦ by
    change (0 : AddAction.orbitRel.Quotient L₂ V₂) = _
    rw [LinearMap.zero_apply, L₂.orbitRelQuotient_mk_zero]).symm

@[simp]
theorem analyticRep_add (f g : ComplexTorusHom L₁ L₂) :
    analyticRep (f + g) = analyticRep f + analyticRep g := by
  refine (eq_analyticRep_of_lift (f + g) ?_ fun x ↦ ?_).symm
  · rintro _ ⟨v, hv, rfl⟩
    exact L₂.add_mem (f.analyticRep_map_le ⟨v, hv, rfl⟩) (g.analyticRep_map_le ⟨v, hv, rfl⟩)
  · rw [add_apply, apply_mk_eq_mk_analyticRep, apply_mk_eq_mk_analyticRep,
      LinearMap.add_apply, L₂.orbitRelQuotient_mk_add]

@[simp]
theorem analyticRep_neg (f : ComplexTorusHom L₁ L₂) :
    analyticRep (-f) = -analyticRep f := by
  refine (eq_analyticRep_of_lift (-f) ?_ fun x ↦ ?_).symm
  · rintro _ ⟨v, hv, rfl⟩
    exact L₂.neg_mem (f.analyticRep_map_le ⟨v, hv, rfl⟩)
  · rw [neg_apply, apply_mk_eq_mk_analyticRep, LinearMap.neg_apply,
      L₂.orbitRelQuotient_mk_neg]

@[simp]
theorem analyticRep_sub (f g : ComplexTorusHom L₁ L₂) :
    analyticRep (f - g) = analyticRep f - analyticRep g := by
  rw [sub_eq_add_neg, analyticRep_add, analyticRep_neg, sub_eq_add_neg]

@[simp]
theorem analyticRep_comp {V₃ : Type*} [NormedAddCommGroup V₃] [NormedSpace ℝ V₃]
    [NormedSpace ℂ V₃] [IsScalarTower ℝ ℂ V₃] [FiniteDimensional ℝ V₃]
    {L₃ : Submodule ℤ V₃} [DiscreteTopology L₃]
    (g : ComplexTorusHom L₂ L₃) (f : ComplexTorusHom L₁ L₂) :
    analyticRep (g.comp f) = (analyticRep g).comp (analyticRep f) := by
  refine (eq_analyticRep_of_lift (g.comp f) ?_ fun x ↦ ?_).symm
  · have hcomp : ((analyticRep g).comp (analyticRep f)).restrictScalars ℤ =
        ((analyticRep g).restrictScalars ℤ).comp ((analyticRep f).restrictScalars ℤ) := rfl
    rw [hcomp, Submodule.map_comp]
    exact (Submodule.map_mono f.analyticRep_map_le).trans g.analyticRep_map_le
  · rw [comp_apply, apply_mk_eq_mk_analyticRep, apply_mk_eq_mk_analyticRep, LinearMap.comp_apply]

/-- The **analytic representation** as an injective additive group homomorphism from
`ComplexTorusHom L₁ L₂` to `V₁ →ₗ[ℂ] V₂`. -/
def analyticRepHom : ComplexTorusHom L₁ L₂ →+ (V₁ →ₗ[ℂ] V₂) where
  toFun := analyticRep
  map_zero' := analyticRep_zero
  map_add' := analyticRep_add

@[simp]
theorem coe_analyticRepHom : ⇑(analyticRepHom (L₁ := L₁) (L₂ := L₂)) = analyticRep := rfl

theorem analyticRep_injective : Injective (analyticRep : ComplexTorusHom L₁ L₂ → V₁ →ₗ[ℂ] V₂) :=
  fun f g h ↦ by rw [← f.ofLinearMap_analyticRep, ← g.ofLinearMap_analyticRep]; simp_rw [h]

/-- The additive subgroup `{F : V₁ →ₗ[ℂ] V₂ // F(L₁) ≤ L₂}` of lattice-preserving
$\mathbb{C}$-linear maps. -/
def latticeMapAddSubgroup (L₁ : Submodule ℤ V₁) (L₂ : Submodule ℤ V₂) :
    AddSubgroup (V₁ →ₗ[ℂ] V₂) where
  carrier := {F : V₁ →ₗ[ℂ] V₂ | L₁.map (F.restrictScalars ℤ) ≤ L₂}
  zero_mem' := by simp
  add_mem' {F G} hF hG := by
    rintro _ ⟨v, hv, rfl⟩
    exact L₂.add_mem (hF ⟨v, hv, rfl⟩) (hG ⟨v, hv, rfl⟩)
  neg_mem' {F} hF := by
    rintro _ ⟨v, hv, rfl⟩
    exact L₂.neg_mem (hF ⟨v, hv, rfl⟩)

omit [NormedSpace ℝ V₁] [IsScalarTower ℝ ℂ V₁] [FiniteDimensional ℝ V₁]
  [NormedSpace ℝ V₂] [IsScalarTower ℝ ℂ V₂] [FiniteDimensional ℝ V₂]
  [DiscreteTopology L₁] [DiscreteTopology L₂] in
@[simp]
theorem mem_latticeMapAddSubgroup {F : V₁ →ₗ[ℂ] V₂} :
    F ∈ latticeMapAddSubgroup L₁ L₂ ↔ L₁.map (F.restrictScalars ℤ) ≤ L₂ := Iff.rfl

/-- Equivalence identifying `ComplexTorusHom L₁ L₂` with `latticeMapAddSubgroup L₁ L₂`
as additive commutative groups. -/
def equivLinearMap : ComplexTorusHom L₁ L₂ ≃+ latticeMapAddSubgroup L₁ L₂ where
  toFun f := ⟨analyticRep f, f.analyticRep_map_le⟩
  invFun F := ofLinearMap L₁ L₂ F.val F.property
  left_inv f := f.ofLinearMap_analyticRep
  right_inv F := Subtype.ext (analyticRep_ofLinearMap F.val F.property)
  map_add' f g := Subtype.ext (analyticRep_add f g)

@[simp]
theorem equivLinearMap_apply (f : ComplexTorusHom L₁ L₂) :
    (equivLinearMap f : V₁ →ₗ[ℂ] V₂) = analyticRep f := rfl

@[simp]
theorem equivLinearMap_symm_apply (F : latticeMapAddSubgroup L₁ L₂) :
    equivLinearMap.symm F = ofLinearMap L₁ L₂ F.val F.property := rfl

/-- The **rational representation** $\rho_r(f) : L_1 \to_{\mathbb{Z}} L_2$ of a holomorphic
homomorphism $f : V_1 / L_1 \to V_2 / L_2$, obtained by restricting $\rho_a(f)$ to the lattices. -/
def rationalRep (f : ComplexTorusHom L₁ L₂) : L₁ →ₗ[ℤ] L₂ :=
  (analyticRep f).restrictScalars ℤ |>.restrict fun _ hx ↦ f.analyticRep_map_le ⟨_, hx, rfl⟩

@[simp, grind =]
theorem coe_rationalRep_apply (f : ComplexTorusHom L₁ L₂) (x : L₁) :
    (rationalRep f x : V₂) = analyticRep f (x : V₁) := rfl

@[simp]
theorem rationalRep_id : rationalRep (id L₁) = LinearMap.id := by
  ext x; simp

@[simp]
theorem rationalRep_zero : rationalRep (0 : ComplexTorusHom L₁ L₂) = 0 := by
  ext x; simp

@[simp]
theorem rationalRep_add (f g : ComplexTorusHom L₁ L₂) :
    rationalRep (f + g) = rationalRep f + rationalRep g := by
  ext x; simp

@[simp]
theorem rationalRep_neg (f : ComplexTorusHom L₁ L₂) :
    rationalRep (-f) = -rationalRep f := by
  ext x; simp

@[simp]
theorem rationalRep_sub (f g : ComplexTorusHom L₁ L₂) :
    rationalRep (f - g) = rationalRep f - rationalRep g := by
  ext x; simp

@[simp]
theorem rationalRep_comp {V₃ : Type*} [NormedAddCommGroup V₃] [NormedSpace ℝ V₃]
    [NormedSpace ℂ V₃] [IsScalarTower ℝ ℂ V₃] [FiniteDimensional ℝ V₃]
    {L₃ : Submodule ℤ V₃} [DiscreteTopology L₃]
    (g : ComplexTorusHom L₂ L₃) (f : ComplexTorusHom L₁ L₂) :
    rationalRep (g.comp f) = (rationalRep g).comp (rationalRep f) := by
  ext x; simp

/-- When $L_1$ is a full lattice, the rational representation is injective on `ComplexTorusHom`. -/
theorem rationalRep_injective [IsZLattice ℝ L₁] :
    Injective (rationalRep : ComplexTorusHom L₁ L₂ → L₁ →ₗ[ℤ] L₂) := fun f g h ↦ by
  apply analyticRep_injective
  have hL : ∀ x ∈ L₁, analyticRep f x = analyticRep g x := fun x hx ↦
    congrArg Subtype.val (LinearMap.congr_fun h ⟨x, hx⟩)
  have hℝ : (analyticRep f).restrictScalars ℝ = (analyticRep g).restrictScalars ℝ := by
    refine LinearMap.ext_on (s := (L₁ : Set V₁)) ?_ fun x hx ↦ hL x hx
    rw [IsZLattice.span_top (K := ℝ) (L := L₁)]
  exact LinearMap.ext fun x ↦ LinearMap.congr_fun hℝ x

end Representations

/-! ### Part 2: Period matrices, Hurwitz equation, and isomorphism criterion -/

end ComplexTorusHom

/-- The **period matrix** $\Pi(e, \lambda) \in \mathrm{Mat}_{I \times J}(\mathbb{C})$ of a
$\mathbb{C}$-basis $e$ of $V$ and a $\mathbb{Z}$-basis $\lambda$ of $L \le V$, whose $(i, j)$-entry
is the $i$-th coordinate of $\lambda_j$ in the basis $e$. -/
def periodMatrix {V : Type*} [AddCommGroup V] [Module ℂ V]
    {L : Submodule ℤ V} {ι κ : Type*} (e : Module.Basis ι ℂ V) (lam : Module.Basis κ ℤ L) :
    Matrix ι κ ℂ :=
  fun i j ↦ e.repr (lam j : V) i

theorem periodMatrix_def {V : Type*} [AddCommGroup V] [Module ℂ V]
    {L : Submodule ℤ V} {ι κ : Type*} (e : Module.Basis ι ℂ V) (lam : Module.Basis κ ℤ L) :
    periodMatrix e lam = fun i j ↦ e.repr (lam j : V) i := rfl

@[simp, grind =]
theorem periodMatrix_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    {L : Submodule ℤ V} {ι κ : Type*} (e : Module.Basis ι ℂ V) (lam : Module.Basis κ ℤ L)
    (i : ι) (j : κ) :
    periodMatrix e lam i j = e.repr (lam j : V) i := rfl

namespace ComplexTorusHom

section HurwitzAndIsomorphism

variable {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [NormedSpace ℂ V₁]
  [IsScalarTower ℝ ℂ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [NormedSpace ℂ V₂]
  [IsScalarTower ℝ ℂ V₂] [FiniteDimensional ℝ V₂]
  {L₁ : Submodule ℤ V₁} {L₂ : Submodule ℤ V₂} [DiscreteTopology L₁] [DiscreteTopology L₂]

/-- **Hurwitz equation**: for any $\mathbb{C}$-bases $e_1, e_2$ of $V_1, V_2$ and $\mathbb{Z}$-bases
$\lambda_1, \lambda_2$ of $L_1, L_2$, the analytic and rational matrices of $f$ intertwine the
period matrices via $M_{e_1, e_2}(\rho_a(f)) \, \Pi(e_1, \lambda_1) =
\Pi(e_2, \lambda_2) \, M_{\lambda_1, \lambda_2}(\rho_r(f))_{\mathbb{C}}$. -/
theorem hurwitz_equation {ι₁ ι₂ κ₁ κ₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Finite ι₂] [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂]
    (e₁ : Module.Basis ι₁ ℂ V₁) (e₂ : Module.Basis ι₂ ℂ V₂)
    (lam₁ : Module.Basis κ₁ ℤ L₁) (lam₂ : Module.Basis κ₂ ℤ L₂)
    (f : ComplexTorusHom L₁ L₂) :
    LinearMap.toMatrix e₁ e₂ (analyticRep f) * periodMatrix e₁ lam₁ =
      periodMatrix e₂ lam₂ *
        ((LinearMap.toMatrix lam₁ lam₂ (rationalRep f)).map (Int.castRingHom ℂ)) := by
  classical
  let _ := Fintype.ofFinite ι₂
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hlhs : ∑ k : ι₁, LinearMap.toMatrix e₁ e₂ (analyticRep f) i k *
      periodMatrix e₁ lam₁ k j = e₂.repr (analyticRep f (lam₁ j : V₁)) i := by
    have hmul := LinearMap.toMatrix_mulVec_repr e₁ e₂ (analyticRep f) (lam₁ j : V₁)
    have hi := congrFun hmul i
    simpa [Matrix.mulVec, dotProduct, periodMatrix_apply] using hi
  have hsum_lam : rationalRep f (lam₁ j) =
      ∑ k : κ₂, (LinearMap.toMatrix lam₁ lam₂ (rationalRep f) k j) • lam₂ k := by
    rw [← lam₂.sum_repr (rationalRep f (lam₁ j))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [LinearMap.toMatrix_apply]
  have hcoe_sum : analyticRep f (lam₁ j : V₁) =
      ∑ k : κ₂, ((LinearMap.toMatrix lam₁ lam₂ (rationalRep f) k j : ℤ) : ℂ) • (lam₂ k : V₂) := by
    rw [← coe_rationalRep_apply f (lam₁ j), hsum_lam]
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ← Int.cast_smul_eq_zsmul ℂ]
  have hrhs_sum :
      (e₂.repr (∑ k : κ₂, ((LinearMap.toMatrix lam₁ lam₂ (rationalRep f) k j : ℤ) : ℂ) •
        (lam₂ k : V₂))) i =
      ∑ k : κ₂, (e₂.repr (((LinearMap.toMatrix lam₁ lam₂ (rationalRep f) k j : ℤ) : ℂ) •
        (lam₂ k : V₂))) i := by
    rw [map_sum]
    have hsum : ∀ (s : Finset κ₂) (g : κ₂ → ι₂ →₀ ℂ), (∑ k ∈ s, g k) i = ∑ k ∈ s, g k i := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => simp [Finset.sum_insert ha]
    exact hsum _ _
  rw [hlhs, hcoe_sum, hrhs_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_apply, smul_eq_mul, mul_comm, periodMatrix_apply,
    Matrix.map_apply, Int.coe_castRingHom]

private theorem analyticRep_injective_of_bijective [IsZLattice ℝ L₁]
    {f : ComplexTorusHom L₁ L₂} (hf : Injective f) : Injective (analyticRep f) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hmem : ∀ t : ℝ, t • v ∈ L₁ := fun t ↦ by
    rw [← L₁.orbitRelQuotient_mk_eq_zero_iff]
    apply hf
    rw [map_zero, apply_mk_eq_mk_analyticRep]
    have htv : analyticRep f (t • v) = 0 := by
      have : (analyticRep f).restrictScalars ℝ (t • v) = 0 := by
        rw [LinearMap.map_smul, LinearMap.restrictScalars_apply, hv, smul_zero]
      exact this
    rw [htv, L₂.orbitRelQuotient_mk_zero]
  by_contra hv0
  have hInj : Injective (fun t : ℝ ↦ (⟨t • v, hmem t⟩ : L₁)) := fun s t hst ↦ by
    have hst' : s • v = t • v := congrArg Subtype.val hst
    exact smul_left_injective ℝ hv0 hst'
  have : Countable L₁ := inferInstance
  have : Countable ℝ := hInj.countable
  exact Cardinal.not_countable_real (Set.countable_univ_iff.mpr this)

private theorem analyticRep_surjective_of_surjective [IsZLattice ℝ L₂]
    {f : ComplexTorusHom L₁ L₂} (hf : Surjective f) : Surjective (analyticRep f) := by
  let W : Submodule ℝ V₂ := (LinearMap.range (analyticRep f)).restrictScalars ℝ
  by_contra hnsurj
  have hW_ne : W ≠ ⊤ := fun htop ↦ hnsurj fun y ↦ by
    have hy : y ∈ W := htop ▸ Submodule.mem_top
    exact hy
  obtain ⟨v, hvW⟩ : ∃ v : V₂, v ∉ W := by
    by_contra h
    push Not at h
    exact hW_ne (Submodule.eq_top_iff'.mpr h)
  have hcover : ∀ t : ℝ, ∃ l : L₂, t • v - (l : V₂) ∈ W := fun t ↦ by
    obtain ⟨q, hq⟩ := hf (Quotient.mk (AddAction.orbitRel L₂ V₂) (t • v))
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
    rw [apply_mk_eq_mk_analyticRep, L₂.orbitRelQuotient_mk_eq_mk_iff] at hq
    refine ⟨-⟨analyticRep f x - t • v, hq⟩, ?_⟩
    change t • v - (-(analyticRep f x - t • v)) ∈ W
    rw [sub_neg_eq_add]
    have hsum : t • v + (analyticRep f x - t • v) = analyticRep f x := by abel
    rw [hsum]
    exact ⟨x, rfl⟩
  choose l hl using hcover
  have hInj : Injective l := fun s t hst ↦ by
    have hmemW : (s - t) • v ∈ W := by
      have h1 := W.sub_mem (hl s) (hl t)
      rw [hst] at h1
      simpa [sub_smul] using h1
    by_contra hne
    have hvmem := W.smul_mem (s - t)⁻¹ hmemW
    rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at hvmem
    exact hvW hvmem
  have : Countable L₂ := inferInstance
  have : Countable ℝ := hInj.countable
  exact Cardinal.not_countable_real (Set.countable_univ_iff.mpr this)

/-- **Isomorphism criterion for complex tori**: for full lattices $L_1, L_2$, a holomorphic
homomorphism $f : V_1 / L_1 \to V_2 / L_2$ is bijective if and only if $\rho_a(f)$ is bijective
and $\rho_a(f)(L_1) = L_2$, if and only if $\rho_r(f) : L_1 \to L_2$ is bijective and
$\dim_{\mathbb{C}} V_1 = \dim_{\mathbb{C}} V_2$. -/
theorem bijective_iff [IsZLattice ℝ L₁] [IsZLattice ℝ L₂] (f : ComplexTorusHom L₁ L₂) :
    List.TFAE
      [ Bijective f,
        Bijective (analyticRep f) ∧ L₁.map ((analyticRep f).restrictScalars ℤ) = L₂,
        Bijective (rationalRep f) ∧ Module.finrank ℂ V₁ = Module.finrank ℂ V₂ ] := by
  tfae_have 1 → 2 := fun hf ↦ by
    have hinj : Injective (analyticRep f) := analyticRep_injective_of_bijective hf.injective
    have hsurj : Surjective (analyticRep f) := analyticRep_surjective_of_surjective hf.surjective
    refine ⟨⟨hinj, hsurj⟩, le_antisymm f.analyticRep_map_le fun y hy ↦ ?_⟩
    obtain ⟨x, hx⟩ := hsurj y
    have hq : Quotient.mk (AddAction.orbitRel L₁ V₁) x = 0 := hf.injective <| by
      rw [apply_mk_eq_mk_analyticRep, hx, map_zero, L₂.orbitRelQuotient_mk_eq_zero_iff.mpr hy]
    rw [L₁.orbitRelQuotient_mk_eq_zero_iff] at hq
    exact ⟨x, hq, hx⟩
  tfae_have 2 → 3 := fun ⟨hbij, hmap⟩ ↦ by
    have hdim : Module.finrank ℂ V₁ = Module.finrank ℂ V₂ :=
      (LinearEquiv.ofBijective (analyticRep f) hbij).finrank_eq
    refine ⟨⟨fun a b hab ↦ Subtype.ext (hbij.injective (congrArg Subtype.val hab)), fun y ↦ ?_⟩,
      hdim⟩
    have hy : (y : V₂) ∈ L₁.map ((analyticRep f).restrictScalars ℤ) := by
      rw [hmap]
      exact y.property
    obtain ⟨x, hxL, hx⟩ := hy
    exact ⟨⟨x, hxL⟩, Subtype.ext hx⟩
  tfae_have 3 → 2 := fun ⟨hbij_r, hdim⟩ ↦ by
    have hmap : L₁.map ((analyticRep f).restrictScalars ℤ) = L₂ := by
      refine le_antisymm f.analyticRep_map_le fun y hy ↦ ?_
      obtain ⟨x, hx⟩ := hbij_r.surjective ⟨y, hy⟩
      exact ⟨x.val, x.property, congrArg Subtype.val hx⟩
    have hsurj : Surjective (analyticRep f) := by
      rw [← LinearMap.range_eq_top]
      have hsub : (L₂ : Set V₂) ⊆ LinearMap.range (analyticRep f) := fun y hy ↦ by
        have hy' : y ∈ L₁.map ((analyticRep f).restrictScalars ℤ) := by
          rw [hmap]
          exact hy
        obtain ⟨x, _, hx⟩ := hy'
        exact ⟨x, hx⟩
      have hℝ : (LinearMap.range (analyticRep f)).restrictScalars ℝ = ⊤ := by
        rw [eq_top_iff, ← IsZLattice.span_top (K := ℝ) (L := L₂), Submodule.span_le]
        exact hsub
      rw [eq_top_iff]
      intro y _
      have hy : y ∈ (LinearMap.range (analyticRep f)).restrictScalars ℝ := hℝ ▸ Submodule.mem_top
      exact hy
    have : FiniteDimensional ℂ V₁ := .of_restrictScalars_finite ℝ ℂ V₁
    have : FiniteDimensional ℂ V₂ := .of_restrictScalars_finite ℝ ℂ V₂
    have hbij : Bijective (analyticRep f) :=
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj, hsurj⟩
    exact ⟨hbij, hmap⟩
  tfae_have 2 → 1 := fun ⟨hbij, hmap⟩ ↦ by
    let e := LinearEquiv.ofBijective (analyticRep f) hbij
    let F_inv : V₂ →ₗ[ℂ] V₁ := e.symm.toLinearMap
    have hinv_map : L₂.map (F_inv.restrictScalars ℤ) ≤ L₁ := by
      rintro x ⟨y, hy, rfl⟩
      have hy' : y ∈ L₁.map ((analyticRep f).restrictScalars ℤ) := by
        rw [hmap]
        exact hy
      obtain ⟨u, huL, hu⟩ := hy'
      change F_inv y ∈ L₁
      have heq : F_inv y = u := by
        change e.symm y = u
        rw [← hu]
        exact e.left_inv u
      rwa [heq]
    let g := ofLinearMap L₂ L₁ F_inv hinv_map
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨g y, ?_⟩⟩
    · have hgf : g.comp f = id L₁ := by
        apply analyticRep_injective
        rw [analyticRep_comp, analyticRep_id]
        ext v
        simp only [LinearMap.comp_apply, LinearMap.id_apply, g, analyticRep_ofLinearMap,
          F_inv, LinearEquiv.coe_toLinearMap, e]
        exact (LinearEquiv.ofBijective (analyticRep f) hbij).symm_apply_apply v
      have := congrArg g hxy
      simpa [← comp_apply, hgf] using this
    · have hfg : f.comp g = id L₂ := by
        apply analyticRep_injective
        rw [analyticRep_comp, analyticRep_id]
        ext v
        simp only [LinearMap.comp_apply, LinearMap.id_apply, g, analyticRep_ofLinearMap,
          F_inv, LinearEquiv.coe_toLinearMap, e]
        exact (LinearEquiv.ofBijective (analyticRep f) hbij).apply_symm_apply v
      simp [← comp_apply, hfg]
  tfae_finish

/-- Construct the inverse holomorphic homomorphism $f^{-1} : V_2 / L_2 \to V_1 / L_1$ of a
bijective holomorphic homomorphism of complex tori $f : V_1 / L_1 \to V_2 / L_2$. -/
def invOfBijective [IsZLattice ℝ L₁] [IsZLattice ℝ L₂] (f : ComplexTorusHom L₁ L₂)
    (hf : Bijective f) : ComplexTorusHom L₂ L₁ :=
  have h : Bijective (analyticRep f) ∧ L₁.map ((analyticRep f).restrictScalars ℤ) = L₂ :=
    ((bijective_iff f).out 1 2).mp hf
  let e := LinearEquiv.ofBijective (analyticRep f) h.1
  ofLinearMap L₂ L₁ e.symm.toLinearMap fun x ⟨y, hy, hxy⟩ ↦ by
    have hy' : y ∈ L₁.map ((analyticRep f).restrictScalars ℤ) := by
      rw [h.2]
      exact hy
    obtain ⟨u, huL, hu⟩ := hy'
    have heq : e.symm y = u := by
      rw [← hu]
      exact e.left_inv u
    rw [← hxy]
    change e.symm y ∈ L₁
    rwa [heq]

@[simp]
theorem invOfBijective_comp [IsZLattice ℝ L₁] [IsZLattice ℝ L₂] (f : ComplexTorusHom L₁ L₂)
    (hf : Bijective f) : (invOfBijective f hf).comp f = id L₁ := by
  have h : Bijective (analyticRep f) ∧ L₁.map ((analyticRep f).restrictScalars ℤ) = L₂ :=
    ((bijective_iff f).out 1 2).mp hf
  apply analyticRep_injective
  rw [analyticRep_comp, analyticRep_id, invOfBijective, analyticRep_ofLinearMap]
  ext v
  exact (LinearEquiv.ofBijective (analyticRep f) h.1).symm_apply_apply v

@[simp]
theorem comp_invOfBijective [IsZLattice ℝ L₁] [IsZLattice ℝ L₂] (f : ComplexTorusHom L₁ L₂)
    (hf : Bijective f) : f.comp (invOfBijective f hf) = id L₂ := by
  have h : Bijective (analyticRep f) ∧ L₁.map ((analyticRep f).restrictScalars ℤ) = L₂ :=
    ((bijective_iff f).out 1 2).mp hf
  apply analyticRep_injective
  rw [analyticRep_comp, analyticRep_id, invOfBijective, analyticRep_ofLinearMap]
  ext v
  exact (LinearEquiv.ofBijective (analyticRep f) h.1).apply_symm_apply v

@[simp]
theorem analyticRep_invOfBijective [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : ComplexTorusHom L₁ L₂) (hf : Bijective f) :
    analyticRep (invOfBijective f hf) =
      (LinearEquiv.ofBijective (analyticRep f)
        ((((bijective_iff f).out 1 2) :
          Bijective f ↔
            Bijective (analyticRep f) ∧
              L₁.map ((analyticRep f).restrictScalars ℤ) = L₂).mp hf).1).symm := by
  rw [invOfBijective, analyticRep_ofLinearMap]

end HurwitzAndIsomorphism

end ComplexTorusHom

/-! ### Part 3: Dual complex torus space and dual lattice -/

section DualTorus

/-- The **dual complex torus space**
$\Omega(V) = (V \to_{\mathrm{SL}, \overline{\cdot}} \mathbb{C})$
of continuous conjugate-linear functionals on a complex normed vector space $V$. -/
def DualTorusSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] : Type _ :=
  V →SL[starRingEnd ℂ] ℂ

instance instNormedAddCommGroupDualTorusSpace (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℂ V] : NormedAddCommGroup (DualTorusSpace V) :=
  inferInstanceAs (NormedAddCommGroup (V →SL[starRingEnd ℂ] ℂ))

instance instNormedSpaceRealDualTorusSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] :
    NormedSpace ℝ (DualTorusSpace V) :=
  inferInstanceAs (NormedSpace ℝ (V →SL[starRingEnd ℂ] ℂ))

instance instNormedSpaceComplexDualTorusSpace (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℂ V] : NormedSpace ℂ (DualTorusSpace V) :=
  inferInstanceAs (NormedSpace ℂ (V →SL[starRingEnd ℂ] ℂ))

instance instIsScalarTowerRealComplexDualTorusSpace (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℂ V] : IsScalarTower ℝ ℂ (DualTorusSpace V) :=
  ⟨fun r c ℓ ↦ ContinuousLinearMap.isScalarTower.smul_assoc r c ℓ⟩

instance instCompleteSpaceDualTorusSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] :
    CompleteSpace (DualTorusSpace V) :=
  inferInstanceAs (CompleteSpace (V →SL[starRingEnd ℂ] ℂ))

instance instFunLikeDualTorusSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] :
    FunLike (DualTorusSpace V) V ℂ :=
  inferInstanceAs (FunLike (V →SL[starRingEnd ℂ] ℂ) V ℂ)

instance instContinuousSemilinearMapClassDualTorusSpace (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℂ V] :
    ContinuousSemilinearMapClass (DualTorusSpace V) (starRingEnd ℂ) V ℂ :=
  inferInstanceAs (ContinuousSemilinearMapClass (V →SL[starRingEnd ℂ] ℂ) (starRingEnd ℂ) V ℂ)

instance instIsZeroApplyDualTorusSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] :
    IsZeroApply (DualTorusSpace V) := ⟨fun _ ↦ rfl⟩

instance instIsAddApplyDualTorusSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] :
    IsAddApply (DualTorusSpace V) := ⟨fun _ _ _ ↦ rfl⟩

instance instIsNegApplyDualTorusSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] :
    IsNegApply (DualTorusSpace V) := ⟨fun _ _ ↦ rfl⟩

instance instIsSubApplyDualTorusSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] :
    IsSubApply (DualTorusSpace V) := ⟨fun _ _ _ ↦ rfl⟩

instance instIsSMulApplyRealDualTorusSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] :
    IsSMulApply ℝ (DualTorusSpace V) := ⟨fun _ _ _ ↦ rfl⟩

instance instIsSMulApplyComplexDualTorusSpace (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℂ V] : IsSMulApply ℂ (DualTorusSpace V) := ⟨fun _ _ _ ↦ rfl⟩

instance instIsSMulApplyIntDualTorusSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] :
    IsSMulApply ℤ (DualTorusSpace V) :=
  inferInstanceAs (IsSMulApply ℤ (V →SL[starRingEnd ℂ] ℂ))

instance instIsSMulApplyNatDualTorusSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] :
    IsSMulApply ℕ (DualTorusSpace V) :=
  inferInstanceAs (IsSMulApply ℕ (V →SL[starRingEnd ℂ] ℂ))

/-- Extensionality for elements of `DualTorusSpace V`. -/
@[ext]
theorem DualTorusSpace.ext {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {ℓ₁ ℓ₂ : DualTorusSpace V} (h : ∀ v, ℓ₁ v = ℓ₂ v) : ℓ₁ = ℓ₂ :=
  DFunLike.ext ℓ₁ ℓ₂ h

/-- Interpret a continuous conjugate-linear functional `V →SL[starRingEnd ℂ] ℂ` as an element of
`DualTorusSpace V`. -/
def DualTorusSpace.ofContinuousLinearMap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (f : V →SL[starRingEnd ℂ] ℂ) : DualTorusSpace V := f

/-- Underlying continuous conjugate-linear functional `V →SL[starRingEnd ℂ] ℂ` of an element of
`DualTorusSpace V`. -/
def DualTorusSpace.toContinuousLinearMap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (ℓ : DualTorusSpace V) : V →SL[starRingEnd ℂ] ℂ := ℓ

@[simp, grind =]
theorem DualTorusSpace.ofContinuousLinearMap_apply {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (f : V →SL[starRingEnd ℂ] ℂ) (v : V) :
    DualTorusSpace.ofContinuousLinearMap f v = f v := rfl

@[simp, grind =]
theorem DualTorusSpace.toContinuousLinearMap_apply {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (ℓ : DualTorusSpace V) (v : V) :
    DualTorusSpace.toContinuousLinearMap ℓ v = ℓ v := rfl

section DualEquiv

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V]

private theorem complex_smul_decomp (c : ℂ) (v : V) :
    c • v = c.re • v + c.im • (Complex.I • v) := by
  have h1 : (c.im : ℂ) • (Complex.I • v) = c.im • (Complex.I • v) :=
    algebraMap_smul ℂ c.im (Complex.I • v)
  have h2 : (c.re : ℂ) • v = c.re • v := algebraMap_smul ℂ c.re v
  rw [← h1, ← h2]
  conv_lhs => rw [← Complex.re_add_im c, add_smul, mul_smul]

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] in
private theorem complex_I_smul_I_smul (v : V) : Complex.I • (Complex.I • v) = -v := by
  rw [← mul_smul, Complex.I_mul_I, neg_one_smul]

/-- The canonical $\mathbb{R}$-linear equivalence $\Phi : \Omega(V) \xrightarrow{\sim}
(V \to_L[\mathbb{R}] \mathbb{R})$ sending $\ell \mapsto (v \mapsto \mathrm{Im}\ell(v))$,
with inverse $u \mapsto (v \mapsto -u(i v) + i \, u(v))$. -/
def dualTorusSpaceRealEquiv : DualTorusSpace V ≃ₗ[ℝ] StrongDual ℝ V where
  toFun ℓ :=
    { toFun := fun v ↦ (ℓ v).im
      map_add' := fun x y ↦ by simp
      map_smul' := fun r x ↦ by
        change (ℓ (r • x)).im = r * (ℓ x).im
        rw [← algebraMap_smul ℂ r x, map_smulₛₗ, Complex.coe_algebraMap, Complex.conj_ofReal,
          smul_eq_mul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      cont := Complex.imCLM.continuous.comp (map_continuous ℓ) }
  invFun u := DualTorusSpace.ofContinuousLinearMap
    { toFun := fun v ↦ -(u (Complex.I • v) : ℂ) + (u v : ℂ) * Complex.I
      map_add' := fun x y ↦ by
        simp only [smul_add, map_add, Complex.ofReal_add, add_mul]; ring
      map_smul' := fun c v ↦ by
        rw [complex_smul_decomp V c v, smul_add, map_add, map_add,
          smul_comm Complex.I c.im (Complex.I • v), complex_I_smul_I_smul, smul_neg,
          smul_comm Complex.I c.re v, map_neg]
        have hre : u (c.re • v) = c.re * u v := u.map_smul c.re v
        have him : u (c.im • (Complex.I • v)) = c.im * u (Complex.I • v) := u.map_smul c.im _
        have hreI : u (c.re • (Complex.I • v)) = c.re * u (Complex.I • v) := u.map_smul c.re _
        have himV : u (c.im • v) = c.im * u v := u.map_smul c.im v
        rw [hre, him, hreI, himV, smul_eq_mul, starRingEnd_apply, Complex.star_def]
        conv_rhs =>
          rw [← Complex.re_add_im c, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
        rw [show (starRingEnd ℂ) (c.im : ℂ) = (c.im : ℂ) from Complex.conj_ofReal _]
        push_cast
        ring_nf
        rw [Complex.I_sq]
        ring
      cont := by
        have hI : Continuous (fun v : V ↦ Complex.I • v) := continuous_const.smul continuous_id
        have h1 : Continuous (fun v : V ↦ (u (Complex.I • v) : ℂ)) :=
          Complex.continuous_ofReal.comp (u.continuous.comp hI)
        have h2 : Continuous (fun v : V ↦ (u v : ℂ) * Complex.I) :=
          (Complex.continuous_ofReal.comp u.continuous).mul continuous_const
        exact h1.neg.add h2 }
  left_inv ℓ := by
    ext v
    have hi : (ℓ (Complex.I • v)).im = -(ℓ v).re := by
      rw [map_smulₛₗ, Complex.conj_I, neg_smul, smul_eq_mul]
      simp
    change -(ℓ (Complex.I • v)).im + (ℓ v).im * Complex.I = ℓ v
    rw [hi, Complex.ofReal_neg, neg_neg, Complex.re_add_im]
  right_inv u := by
    ext v
    change (-(u (Complex.I • v) : ℂ) + (u v : ℂ) * Complex.I).im = u v
    rw [Complex.add_im, Complex.neg_im, Complex.ofReal_im, neg_zero, zero_add,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_im, Complex.I_re,
      mul_one, zero_mul, add_zero]
  map_add' ℓ₁ ℓ₂ := by ext v; rfl
  map_smul' r ℓ := by
    ext v
    change ((r • ℓ) v).im = r * (ℓ v).im
    rw [smul_apply, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]

instance instFiniteDimensionalRealDualTorusSpace [FiniteDimensional ℝ V] :
    FiniteDimensional ℝ (DualTorusSpace V) :=
  Module.Finite.equiv (dualTorusSpaceRealEquiv V).symm

instance instFiniteDimensionalComplexDualTorusSpace [FiniteDimensional ℝ V] :
    FiniteDimensional ℂ (DualTorusSpace V) :=
  .of_restrictScalars_finite ℝ ℂ (DualTorusSpace V)

/-- Continuous $\mathbb{R}$-linear equivalence
$\Omega(V) \simeq_{L[\mathbb{R}]} (V \to_L[\mathbb{R}] \mathbb{R})$. -/
def dualTorusSpaceRealContinuousEquiv [FiniteDimensional ℝ V] :
    DualTorusSpace V ≃L[ℝ] StrongDual ℝ V :=
  (dualTorusSpaceRealEquiv V).toContinuousLinearEquiv

variable {V}

@[simp, grind =]
theorem dualTorusSpaceRealEquiv_apply (ℓ : DualTorusSpace V) (v : V) :
    dualTorusSpaceRealEquiv V ℓ v = (ℓ v).im := rfl

@[simp, grind =]
theorem dualTorusSpaceRealEquiv_symm_apply (u : StrongDual ℝ V) (v : V) :
    (dualTorusSpaceRealEquiv V).symm u v =
      -(u (Complex.I • v) : ℂ) + (u v : ℂ) * Complex.I := rfl

@[simp, grind =]
theorem dualTorusSpaceRealContinuousEquiv_apply [FiniteDimensional ℝ V]
    (ℓ : DualTorusSpace V) (v : V) :
    dualTorusSpaceRealContinuousEquiv V ℓ v = (ℓ v).im :=
  dualTorusSpaceRealEquiv_apply ℓ v

@[simp, grind =]
theorem dualTorusSpaceRealContinuousEquiv_symm_apply [FiniteDimensional ℝ V]
    (u : StrongDual ℝ V) (v : V) :
    (dualTorusSpaceRealContinuousEquiv V).symm u v =
      -(u (Complex.I • v) : ℂ) + (u v : ℂ) * Complex.I :=
  dualTorusSpaceRealEquiv_symm_apply u v

end DualEquiv

section DualLattice

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]

/-- The **dual lattice** $L^\vee \subseteq \Omega(V)$ of a $\mathbb{Z}$-submodule $L \le V$,
consisting of continuous conjugate-linear functionals $\ell \in \Omega(V)$ with
$\mathrm{Im}\ell(v) \in \mathbb{Z}$ for all $v \in L$. -/
def dualLattice (L : Submodule ℤ V) : Submodule ℤ (DualTorusSpace V) where
  carrier := {ℓ : DualTorusSpace V | ∀ v ∈ L, ∃ m : ℤ, (ℓ v).im = m}
  zero_mem' _ _ := ⟨0, by simp⟩
  add_mem' ha hb v hv := by
    obtain ⟨m, hm⟩ := ha v hv
    obtain ⟨n, hn⟩ := hb v hv
    exact ⟨m + n, by simp [hm, hn]⟩
  smul_mem' k a ha v hv := by
    obtain ⟨m, hm⟩ := ha v hv
    refine ⟨k * m, ?_⟩
    simp [hm]

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
theorem dualLattice_def (L : Submodule ℤ V) :
    (dualLattice L : Set (DualTorusSpace V)) =
      {ℓ : DualTorusSpace V | ∀ v ∈ L, ∃ m : ℤ, (ℓ v).im = m} := rfl

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] in
@[simp, grind =]
theorem mem_dualLattice_iff {L : Submodule ℤ V} {ℓ : DualTorusSpace V} :
    ℓ ∈ dualLattice L ↔ ∀ v ∈ L, ∃ m : ℤ, (ℓ v).im = m := Iff.rfl

private def realDualLattice (L : Submodule ℤ V) : Submodule ℤ (StrongDual ℝ V) where
  carrier := {u : StrongDual ℝ V | ∀ v ∈ L, ∃ m : ℤ, u v = m}
  zero_mem' _ _ := ⟨0, by simp⟩
  add_mem' ha hb v hv := by
    obtain ⟨m, hm⟩ := ha v hv
    obtain ⟨n, hn⟩ := hb v hv
    exact ⟨m + n, by simp [hm, hn]⟩
  smul_mem' k a ha v hv := by
    obtain ⟨m, hm⟩ := ha v hv
    exact ⟨k * m, by simp [hm]⟩

private theorem dualLattice_eq_comap (L : Submodule ℤ V) :
    dualLattice L = ZLattice.comap ℝ (realDualLattice L)
      (dualTorusSpaceRealContinuousEquiv V).toLinearMap := by
  ext ℓ
  simp [mem_dualLattice_iff, ZLattice.mem_comap, realDualLattice]

omit [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
private theorem realDualLattice_span_basis {ι : Type*} [Finite ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ V) :
    realDualLattice (Submodule.span ℤ (Set.range b)) =
      Submodule.span ℤ (Set.range fun i : ι ↦
        (b.dualBasis i).toContinuousLinearMap) := by
  let _ := Fintype.ofFinite ι
  ext u
  let bL : Module.Basis ι ℝ (StrongDual ℝ V) :=
    b.dualBasis.map (LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] StrongDual ℝ V)
  have hbL_apply (i : ι) : bL i = (b.dualBasis i).toContinuousLinearMap := rfl
  have hrange : (Set.range fun i : ι ↦ (b.dualBasis i).toContinuousLinearMap) = Set.range bL := rfl
  rw [hrange, bL.mem_span_iff_repr_mem ℤ]
  constructor
  · intro hu i
    obtain ⟨m, hm⟩ := hu (b i) (Submodule.subset_span ⟨i, rfl⟩)
    refine ⟨m, ?_⟩
    have hrepr : bL.repr u i = u (b i) := by
      change (b.dualBasis.repr u.toLinearMap) i = _
      exact Module.Basis.dualBasis_repr b u.toLinearMap i
    rw [hrepr, hm, eq_intCast]
  · intro hu v hv
    rw [b.mem_span_iff_repr_mem ℤ] at hv
    choose z hz using hv
    choose w hw using hu
    refine ⟨∑ i, z i * w i, ?_⟩
    have hu_eq : u = ∑ i, (w i : ℝ) • bL i := by
      conv_lhs => rw [← bL.sum_repr u]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hw i, eq_intCast]
    have hv_eq : v = ∑ i, (z i : ℝ) • b i := by
      conv_lhs => rw [← b.sum_repr v]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hz i, eq_intCast]
    rw [hu_eq, hv_eq, sum_apply]
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ((w j : ℝ) • bL j) (∑ i, (z i : ℝ) • b i) = (z j : ℝ) * (w j : ℝ)
    rw [smul_apply, map_sum, smul_eq_mul]
    have hsumj : (∑ i, bL j ((z i : ℝ) • b i)) = z j := by
      simp only [map_smul, smul_eq_mul, hbL_apply, LinearMap.coe_toContinuousLinearMap',
        Module.Basis.dualBasis_apply_self, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
    rw [hsumj, mul_comm]

private theorem dualLattice_span_basis_eq {ι : Type*} [Finite ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ V) :
    dualLattice (Submodule.span ℤ (Set.range b)) =
      Submodule.span ℤ (Set.range fun i : ι ↦
        (dualTorusSpaceRealEquiv V).symm ((b.dualBasis i).toContinuousLinearMap)) := by
  let _ := Fintype.ofFinite ι
  let bL : Module.Basis ι ℝ (StrongDual ℝ V) :=
    b.dualBasis.map (LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] StrongDual ℝ V)
  let bΩ : Module.Basis ι ℝ (DualTorusSpace V) :=
    bL.map (dualTorusSpaceRealEquiv V).symm
  have hbΩ_range :
      (Set.range fun i : ι ↦
        (dualTorusSpaceRealEquiv V).symm ((b.dualBasis i).toContinuousLinearMap)) =
        Set.range bΩ := rfl
  have h1 := realDualLattice_span_basis b
  ext ℓ
  rw [dualLattice_eq_comap, ZLattice.mem_comap, LinearEquiv.coe_toLinearMap,
    ContinuousLinearEquiv.coe_toLinearEquiv, hbΩ_range]
  change dualTorusSpaceRealEquiv V ℓ ∈ realDualLattice (Submodule.span ℤ (Set.range b)) ↔
    ℓ ∈ Submodule.span ℤ (Set.range bΩ)
  rw [h1, bΩ.mem_span_iff_repr_mem ℤ]
  have hrange : (Set.range fun i : ι ↦ (b.dualBasis i).toContinuousLinearMap) = Set.range bL := rfl
  rw [hrange, bL.mem_span_iff_repr_mem ℤ]
  refine forall_congr' fun i ↦ ?_
  rfl

instance instDiscreteTopologyDualLattice (L : Submodule ℤ V) [DiscreteTopology L]
    [IsZLattice ℝ L] : DiscreteTopology (dualLattice L) := by
  obtain ⟨ι, _, _, b, hspan⟩ := ZLattice.exists_basis_span_eq ℝ L
  let bL : Module.Basis ι ℝ (StrongDual ℝ V) :=
    b.dualBasis.map (LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] StrongDual ℝ V)
  let bΩ : Module.Basis ι ℝ (DualTorusSpace V) :=
    bL.map (dualTorusSpaceRealEquiv V).symm
  have heq : dualLattice L = Submodule.span ℤ (Set.range bΩ) := by
    rw [← hspan, dualLattice_span_basis_eq b]
    rfl
  rw [heq]
  infer_instance

instance instIsZLatticeRealDualLattice (L : Submodule ℤ V) [DiscreteTopology L]
    [IsZLattice ℝ L] : IsZLattice ℝ (dualLattice L) := by
  obtain ⟨ι, _, _, b, hspan⟩ := ZLattice.exists_basis_span_eq ℝ L
  let bL : Module.Basis ι ℝ (StrongDual ℝ V) :=
    b.dualBasis.map (LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] StrongDual ℝ V)
  let bΩ : Module.Basis ι ℝ (DualTorusSpace V) :=
    bL.map (dualTorusSpaceRealEquiv V).symm
  have heq : dualLattice L = Submodule.span ℤ (Set.range bΩ) := by
    rw [← hspan, dualLattice_span_basis_eq b]
    rfl
  exact ⟨by rw [heq]; exact IsZLattice.span_top⟩

/-- The **dual $\mathbb{Z}$-basis** of $L^\vee$ associated to a $\mathbb{Z}$-basis $\lambda$ of a
full lattice $L \le V$, satisfying $\mathrm{Im}(\lambda^\vee_i(\lambda_j)) = \delta_{ij}$. -/
def dualBasis {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L] {ι : Type*} [Finite ι]
    (lam : Module.Basis ι ℤ L) : Module.Basis ι ℤ (dualLattice L) :=
  let _ := Fintype.ofFinite ι
  let _ := Classical.decEq ι
  let b := lam.ofZLatticeBasis ℝ L
  let bL : Module.Basis ι ℝ (StrongDual ℝ V) :=
    b.dualBasis.map (LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] StrongDual ℝ V)
  let bΩ : Module.Basis ι ℝ (DualTorusSpace V) :=
    bL.map (dualTorusSpaceRealEquiv V).symm
  have hspan : Submodule.span ℤ (Set.range bΩ) = dualLattice L := by
    rw [← lam.ofZLatticeBasis_span ℝ L, dualLattice_span_basis_eq b]
    rfl
  (bΩ.restrictScalars ℤ).map (LinearEquiv.ofEq _ _ hspan)

@[simp, grind =]
theorem dualBasis_apply_im {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
    {ι : Type*} [Finite ι] [DecidableEq ι] (lam : Module.Basis ι ℤ L) (i j : ι) :
    ((dualBasis lam i : DualTorusSpace V) (lam j : V)).im = if i = j then 1 else 0 := by
  classical
  let _ := Fintype.ofFinite ι
  have hval : (dualBasis lam i : DualTorusSpace V) =
      (dualTorusSpaceRealEquiv V).symm
        (((lam.ofZLatticeBasis ℝ L).dualBasis i).toContinuousLinearMap) := by
    simp [dualBasis, Module.Basis.restrictScalars_apply, LinearEquiv.coe_ofEq_apply]
  rw [hval]
  simp only [dualTorusSpaceRealEquiv_symm_apply, Complex.add_im,
    Complex.neg_im, Complex.ofReal_im, neg_zero, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add,
    LinearMap.coe_toContinuousLinearMap', ← lam.ofZLatticeBasis_apply ℝ L j,
    Module.Basis.dualBasis_apply_self]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := fun h ↦ hij h.symm
    simp [hij, hji]

end DualLattice

end DualTorus

/-! ### Part 4: Non-vacuity and sharpness witnesses on `GaussianComplexTorus` -/

section GaussianWitnesses

private theorem mem_gaussianLattice_iff (z : ℂ) :
    z ∈ (Submodule.span ℤ (Set.range Complex.basisOneI)) ↔
      ∃ a b : ℤ, a • (1 : ℂ) + b • Complex.I = z := by
  have hset : Set.range Complex.basisOneI = {(1 : ℂ), Complex.I} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Complex.coe_basisOneI,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
  rw [hset, Submodule.mem_span_pair]

/-- The Gaussian lattice `ℤ + ℤ i ⊆ ℂ` expressed as the `ℤ`-span of `Complex.basisOneI`. -/
abbrev gaussianSpan : Submodule ℤ ℂ :=
  Submodule.span ℤ (Set.range Complex.basisOneI)

/-- The canonical $\mathbb{Z}$-basis $(1, i)$ of `gaussianSpan`. -/
def gaussianSpanBasis : Module.Basis (Fin 2) ℤ gaussianSpan :=
  (Complex.basisOneI.restrictScalars ℤ).map
    (LinearEquiv.ofEq _ _ rfl)

@[simp]
theorem coe_gaussianSpanBasis_zero : (gaussianSpanBasis 0 : ℂ) = 1 := by
  simp [gaussianSpanBasis, Complex.coe_basisOneI]

@[simp]
theorem coe_gaussianSpanBasis_one : (gaussianSpanBasis 1 : ℂ) = Complex.I := by
  simp [gaussianSpanBasis, Complex.coe_basisOneI]

/-- Multiplication by `1 + i` as a holomorphic endomorphism of `ℂ / (ℤ + ℤ i)`,
with nonzero analytic representation and non-bijective rational representation (degree `2`). -/
def gaussianMulOneAddI : ComplexTorusHom gaussianSpan gaussianSpan :=
  ComplexTorusHom.ofLinearMap gaussianSpan gaussianSpan
    (LinearMap.mulLeft ℂ (1 + Complex.I)) (by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨a, b, rfl⟩ := (mem_gaussianLattice_iff z).mp hz
      refine (mem_gaussianLattice_iff _).mpr ⟨a - b, a + b, ?_⟩
      change (a - b) • (1 : ℂ) + (a + b) • Complex.I =
        (1 + Complex.I) * (a • (1 : ℂ) + b • Complex.I)
      simp only [zsmul_eq_mul]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring)

theorem analyticRep_gaussianMulOneAddI :
    ComplexTorusHom.analyticRep gaussianMulOneAddI = LinearMap.mulLeft ℂ (1 + Complex.I) :=
  ComplexTorusHom.analyticRep_ofLinearMap _ _

theorem not_bijective_gaussianMulOneAddI : ¬ Bijective gaussianMulOneAddI := by
  intro hbij
  have h12 : Bijective gaussianMulOneAddI ↔
      Bijective (ComplexTorusHom.rationalRep gaussianMulOneAddI) ∧
        Module.finrank ℂ ℂ = Module.finrank ℂ ℂ :=
    (ComplexTorusHom.bijective_iff gaussianMulOneAddI).out 1 3
  have hr := (h12.mp hbij).1
  have h1mem : (1 : ℂ) ∈ gaussianSpan := (mem_gaussianLattice_iff 1).mpr ⟨1, 0, by simp⟩
  have hmem : (⟨1, h1mem⟩ : gaussianSpan) ∈
      Set.range (ComplexTorusHom.rationalRep gaussianMulOneAddI) :=
    hr.surjective _
  obtain ⟨⟨z, hz⟩, hz1⟩ := hmem
  have h1 : (1 + Complex.I) * z = 1 := by
    simpa [gaussianMulOneAddI] using congrArg Subtype.val hz1
  obtain ⟨a, b, rfl⟩ := (mem_gaussianLattice_iff z).mp hz
  have hre := congrArg Complex.re h1
  have him := congrArg Complex.im h1
  simp only [zsmul_eq_mul, mul_one, Complex.add_re, Complex.one_re, Complex.I_re, add_zero,
    Complex.mul_re, Complex.intCast_re, Complex.intCast_im, Complex.I_im, zero_mul, sub_zero,
    Complex.add_im, Complex.one_im, zero_add, Complex.mul_im, mul_one] at hre him
  have h2a' : (2 * a : ℤ) = 1 := by
    have : ((2 * a : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    exact Int.cast_injective this
  omega

/-- A nontrivial point of `dualLattice gaussianSpan`, proving non-triviality of the dual torus
of `ℂ / (ℤ + ℤ i)`. -/
def gaussianDualPoint : dualLattice gaussianSpan :=
  dualBasis gaussianSpanBasis 0

theorem gaussianDualPoint_ne_zero : gaussianDualPoint ≠ 0 := fun h ↦ by
  have h0 : ((gaussianDualPoint : DualTorusSpace ℂ) (1 : ℂ)).im = 0 := by
    have := congrArg (fun x : dualLattice gaussianSpan ↦ ((x : DualTorusSpace ℂ) (1 : ℂ)).im) h
    simpa using this
  have h1 : ((gaussianDualPoint : DualTorusSpace ℂ) (1 : ℂ)).im = 1 := by
    simpa [gaussianDualPoint, coe_gaussianSpanBasis_zero] using
      dualBasis_apply_im gaussianSpanBasis 0 0
  linarith

end GaussianWitnesses

end

end Complex
