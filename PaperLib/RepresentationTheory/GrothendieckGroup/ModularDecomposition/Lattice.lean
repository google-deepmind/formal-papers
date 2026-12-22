module

public import Mathlib.Algebra.Module.Lattice.Full
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.RepresentationTheory.BaseChange

import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Module.Lattice
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Lattice
import TauCeti.RepresentationTheory.TorsionBy

/-!
# DVR Lattice Existence and Brauer–Nesbitt Lattice Invariance

Let $(K, R, k)$ be a modular system consisting of a discrete valuation ring $R$, its fraction field
$K$, and a residue field $k$ equipped with a surjective ring homomorphism $R \to k$ whose kernel is
the maximal ideal $\mathfrak{m}_R$ of $R$. For any finite group $G$, this module establishes:

1. **Existence of $G$-stable full $R$-lattices**: every finite-dimensional $K$-representation of $G$
   contains a $G$-stable full $R$-lattice that is finitely generated and free over $R$ and
   rationalizes equivariantly to the ambient representation.
2. **Brauer–Nesbitt lattice invariance**: any two finitely generated torsion-free
   $R[G]$-representations whose $K$-scalar extensions are equivalent have identical modular
   reduction classes in $G_0(k[G])$.

## Main declarations

- `TauCeti.exists_stableLattice_of_finiteDimensional`
- `TauCeti.asModuleFG`
- `TauCeti.dvr_baseChange_exactK0_eq_of_equiv_baseChange`
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits Function TensorProduct
open _root_.Representation (IntertwiningMap)
open scoped _root_.MonoidAlgebra Pointwise

universe u

/-! ### Part 1: DVR Lattice Existence and Brauer–Nesbitt Invariance -/

section LatticeExistence

variable {R K G : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] [Group G] [Finite G]

omit [IsDiscreteValuationRing R] [Finite G] in
private noncomputable def latticeRationalizationEquiv {V : Type u} [AddCommGroup V] [Module R V]
    [Module K V] [IsScalarTower R K V] {ρ : _root_.Representation K G V}
    (L : Subrepresentation (_root_.Representation.restrictScalars R ρ))
    [Module.Free R L.toSubmodule] [L.toSubmodule.IsFullLattice K] :
    (_root_.Representation.baseChange K L.toRepresentation).Equiv ρ where
  toLinearEquiv := Submodule.rationalizationEquiv L.toSubmodule
  isIntertwining' _ := TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ by
    simp [Subrepresentation.toRepresentation_apply]

/-- **Existence of full $G$-stable $R$-lattices.** Every finite-dimensional $K$-representation of a
finite group $G$ contains a $G$-stable full $R$-lattice (constructed as the $R$-span of the
$G$-orbits of a finite $K$-basis), which is finitely generated and free over $R$ and whose
$K$-scalar extension is equivariantly isomorphic to the original representation. -/
theorem exists_stableLattice_of_finiteDimensional {V : Type u} [AddCommGroup V] [Module R V]
    [Module K V] [IsScalarTower R K V] [FiniteDimensional K V] (ρ : _root_.Representation K G V) :
    ∃ L : Subrepresentation (_root_.Representation.restrictScalars R ρ),
      L.toSubmodule.IsLattice K ∧ Module.Finite R L.toSubmodule ∧
      Module.Free R L.toSubmodule ∧
      Nonempty ((_root_.Representation.baseChange K L.toRepresentation).Equiv ρ) := by
  classical
  let _ := Fintype.ofFinite G
  let b := Module.Free.chooseBasis K V
  let s : Set V := Set.range fun p : G × _ ↦ ρ p.1 (b p.2)
  have hinv : ∀ g : G, Submodule.span R s ≤
      (Submodule.span R s).comap (_root_.Representation.restrictScalars R ρ g) := by
    intro g
    rw [Submodule.span_le]
    rintro _ ⟨⟨h, i⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, _root_.Representation.restrictScalars_apply]
    dsimp only
    have hmul : ρ g (ρ h (b i)) = ρ (g * h) (b i) := by simp [map_mul]
    rw [hmul]
    exact Submodule.subset_span ⟨(g * h, i), rfl⟩
  let L : Subrepresentation (_root_.Representation.restrictScalars R ρ) :=
    ⟨Submodule.span R s, hinv⟩
  have hfull : L.toSubmodule.IsFullLattice K := by
    refine Submodule.isFullLattice_span (Set.finite_range fun p : G × _ ↦ ρ p.1 (b p.2)) ?_
    rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨(1, i), by simp⟩
  let _ : L.toSubmodule.IsFullLattice K := hfull
  have hlat : L.toSubmodule.IsLattice K := hfull.toIsLattice
  have hfin : Module.Finite R L.toSubmodule := Submodule.IsLattice.finite K L.toSubmodule
  let _ : Module.Finite R L.toSubmodule := hfin
  have : Module.IsTorsionFree R V := .trans_faithfulSMul R K V
  have hfree : Module.Free R L.toSubmodule := Module.free_of_finite_type_torsion_free'
  let _ : Module.Free R L.toSubmodule := hfree
  exact ⟨L, hlat, hfin, hfree, ⟨latticeRationalizationEquiv L⟩⟩

end LatticeExistence

section BrauerNesbitt

variable {R K k G : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [Field k] [Algebra R k] [Monoid G]

omit [IsDomain R] [IsDiscreteValuationRing R] in
private lemma lTensor_injective_of_annihilator {M₁ M₂ : Type u}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (hπ_surj : Surjective (algebraMap R k))
    (h₁ : RingHom.ker (algebraMap R k) ≤ Module.annihilator R M₁)
    (h₂ : RingHom.ker (algebraMap R k) ≤ Module.annihilator R M₂)
    {f : M₁ →ₗ[R] M₂} (hf : Injective f) :
    Injective (f.lTensor k) := by
  let e₁ := LinearEquiv.ofBijective (TensorProduct.mk R k M₁ 1)
    (TensorProduct.mk_one_bijective_of_ker_le_annihilator hπ_surj h₁)
  let e₂ := LinearEquiv.ofBijective (TensorProduct.mk R k M₂ 1)
    (TensorProduct.mk_one_bijective_of_ker_le_annihilator hπ_surj h₂)
  intro x y hxy
  obtain ⟨a, rfl⟩ := e₁.surjective x
  obtain ⟨b, rfl⟩ := e₁.surjective y
  have hcomm (m : M₁) : f.lTensor k (e₁ m) = e₂ (f m) := by simp [e₁, e₂]
  rw [hcomm, hcomm] at hxy
  exact congrArg e₁ (hf (e₂.injective hxy))

omit [IsDomain R] [IsDiscreteValuationRing R] in
private lemma lTensor_exact_of_annihilator {M₁ M₂ M₃ : Type u}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃]
    (hπ_surj : Surjective (algebraMap R k))
    (h₁ : RingHom.ker (algebraMap R k) ≤ Module.annihilator R M₁)
    (h₂ : RingHom.ker (algebraMap R k) ≤ Module.annihilator R M₂)
    (h₃ : RingHom.ker (algebraMap R k) ≤ Module.annihilator R M₃)
    {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃} (hfg : Exact f g) :
    Exact (f.lTensor k) (g.lTensor k) := by
  let e₁ := LinearEquiv.ofBijective (TensorProduct.mk R k M₁ 1)
    (TensorProduct.mk_one_bijective_of_ker_le_annihilator hπ_surj h₁)
  let e₂ := LinearEquiv.ofBijective (TensorProduct.mk R k M₂ 1)
    (TensorProduct.mk_one_bijective_of_ker_le_annihilator hπ_surj h₂)
  let e₃ := LinearEquiv.ofBijective (TensorProduct.mk R k M₃ 1)
    (TensorProduct.mk_one_bijective_of_ker_le_annihilator hπ_surj h₃)
  intro y
  obtain ⟨x, rfl⟩ := e₂.surjective y
  change e₃ (g x) = 0 ↔ _
  rw [map_eq_zero_iff e₃ e₃.injective, hfg x]
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨e₁ z, ?_⟩, fun ⟨w, hw⟩ ↦ ?_⟩
  · simp [e₁, e₂, hz]
  · obtain ⟨z, rfl⟩ := e₁.surjective w
    exact ⟨z, e₂.injective (by simpa [e₁, e₂] using hw)⟩

private lemma ker_le_annihilator_of_isTorsionBy {M : Type u} [AddCommGroup M] [Module R M]
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    {ϖ : R} (hϖ : Irreducible ϖ) (hM : Module.IsTorsionBy R M ϖ) :
    RingHom.ker (algebraMap R k) ≤ Module.annihilator R M := by
  rw [hπ_ker, hϖ.maximalIdeal_eq, Ideal.span_singleton_le_iff_mem]
  exact (Module.isTorsionBy_iff_mem_annihilator R M).mp hM

/-- A finite-dimensional `F`-representation of `M`, bundled directly in `FGModuleCat F[M]` via
`Representation.asModule`. -/
noncomputable abbrev asModuleFG {F M W : Type u} [CommRing F] [Monoid M] [AddCommGroup W]
    [Module F W] [Module.Finite F W] (ρ : _root_.Representation F M W) : FGModuleCat.{u} F[M] :=
  let _ : Module.Finite F[M] ρ.asModule :=
    Module.Finite.of_restrictScalars_finite F F[M] ρ.asModule
  FGModuleCat.of F[M] ρ.asModule

private noncomputable def modRedK0 {W : Type u} [AddCommGroup W] [Module R W] [Module.Finite R W]
    (ρ : _root_.Representation R G W) : ExactK0 (finiteModulesExactStructure k[G]) :=
  ExactK0.of (asModuleFG (_root_.Representation.baseChange k ρ))

omit [IsDomain R] [IsDiscreteValuationRing R] in
private lemma modRedK0_congr_baseChange {W W' : Type u} [AddCommGroup W] [Module R W]
    [Module.Finite R W] [AddCommGroup W'] [Module R W'] [Module.Finite R W']
    {ρ : _root_.Representation R G W} {σ : _root_.Representation R G W'}
    (e : (_root_.Representation.baseChange k ρ).Equiv (_root_.Representation.baseChange k σ)) :
    modRedK0 (k := k) ρ = modRedK0 (k := k) σ := by
  let _ : Module.Finite k[G] (_root_.Representation.baseChange k ρ).asModule :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  let _ : Module.Finite k[G] (_root_.Representation.baseChange k σ).asModule :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  exact ExactK0.of_congr (Representation.asModuleLinearEquivOfEquiv e).toFGModuleCatIso

omit [IsDomain R] [IsDiscreteValuationRing R] in
private lemma modRedK0_congr {W W' : Type u} [AddCommGroup W] [Module R W]
    [Module.Finite R W] [AddCommGroup W'] [Module R W'] [Module.Finite R W']
    {ρ : _root_.Representation R G W} {σ : _root_.Representation R G W'} (e : ρ.Equiv σ) :
    modRedK0 (k := k) ρ = modRedK0 (k := k) σ :=
  modRedK0_congr_baseChange (e.baseChange k)

omit [IsDomain R] [IsDiscreteValuationRing R] in
private lemma modRedK0_eq_zero_of_subsingleton {W : Type u} [AddCommGroup W] [Module R W]
    [Module.Finite R W] [Subsingleton W] (ρ : _root_.Representation R G W) :
    modRedK0 (k := k) ρ = 0 := by
  let _ : Module.Finite k[G] (_root_.Representation.baseChange k ρ).asModule :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  have : Subsingleton (_root_.Representation.baseChange k ρ).asModule :=
    (_root_.Representation.baseChange k ρ).asModuleEquiv.injective.subsingleton
  exact ExactK0.of_eq_zero_of_isZero <| IsZero.of_full_of_faithful_of_isZero
    (ModuleCat.isFG k[G]).ι _
      (ModuleCat.isZero_of_subsingleton
        (ModuleCat.of k[G] (_root_.Representation.baseChange k ρ).asModule))

private lemma modRedK0_quotSMulTop
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    {ϖ : R} (hϖ : Irreducible ϖ) {W : Type u} [AddCommGroup W] [Module R W] [Module.Finite R W]
    (ρ : _root_.Representation R G W) :
    modRedK0 (k := k) (ρ.quotSMulTop ϖ) = modRedK0 (k := k) ρ := by
  have h0 : algebraMap R k ϖ = 0 := by
    rw [← RingHom.mem_ker, hπ_ker, hϖ.maximalIdeal_eq]
    exact Ideal.mem_span_singleton_self ϖ
  exact modRedK0_congr_baseChange (ρ.baseChangeQuotSMulTopEquiv h0).symm

omit [IsDomain R] [IsDiscreteValuationRing R] in
private lemma coe_equivLinearMapAsModule_baseChange {W W' : Type u}
    [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W']
    {ρ : _root_.Representation R G W} {σ : _root_.Representation R G W'}
    (φ : IntertwiningMap ρ σ) :
    ⇑(IntertwiningMap.equivLinearMapAsModule _ _ (φ.baseChange k)) =
      φ.toLinearMap.lTensor k := by
  have h : ⇑(IntertwiningMap.equivLinearMapAsModule _ _ (φ.baseChange k)) =
      ⇑(φ.baseChange k).toLinearMap := rfl
  rw [h, IntertwiningMap.toLinearMap_baseChange, LinearMap.baseChange_eq_lTensor]

private lemma modRedK0_six_term
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    {ϖ : R} (hϖ : Irreducible ϖ)
    {V₁ V₂ V₃ : Type u} [AddCommGroup V₁] [Module R V₁] [Module.Finite R V₁]
    [AddCommGroup V₂] [Module R V₂] [Module.Finite R V₂]
    [AddCommGroup V₃] [Module R V₃] [Module.Finite R V₃]
    {ρ₁ : _root_.Representation R G V₁} {ρ₂ : _root_.Representation R G V₂}
    {ρ₃ : _root_.Representation R G V₃}
    {f : IntertwiningMap ρ₁ ρ₂} {g : IntertwiningMap ρ₂ ρ₃}
    (hfg : Exact f g) (hf : Injective f) (hg : Surjective g) :
    modRedK0 (k := k) (ρ₁.torsionBy ϖ) + modRedK0 (k := k) (ρ₃.torsionBy ϖ) +
        modRedK0 (k := k) (ρ₂.quotSMulTop ϖ) =
      modRedK0 (k := k) (ρ₂.torsionBy ϖ) + modRedK0 (k := k) (ρ₁.quotSMulTop ϖ) +
        modRedK0 (k := k) (ρ₃.quotSMulTop ϖ) := by
  have htors {M : Type u} [AddCommGroup M] [Module R M] :
      RingHom.ker (algebraMap R k) ≤ Module.annihilator R (Submodule.torsionBy R M ϖ) :=
    ker_le_annihilator_of_isTorsionBy hπ_ker hϖ (Submodule.torsionBy_isTorsionBy _)
  have hquot {M : Type u} [AddCommGroup M] [Module R M] :
      RingHom.ker (algebraMap R k) ≤ Module.annihilator R (QuotSMulTop ϖ M) :=
    ker_le_annihilator_of_isTorsionBy hπ_ker hϖ
      ((Module.isTorsionBy_iff_mem_annihilator R _).mpr (QuotSMulTop.mem_annihilator M ϖ))
  let redMod {W : Type u} [AddCommGroup W] [Module R W]
      (ρ : _root_.Representation R G W) : Type u :=
    (_root_.Representation.baseChange k ρ).asModule
  let redMap {W W' : Type u} [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W']
      {ρ : _root_.Representation R G W} {σ : _root_.Representation R G W'}
      (φ : IntertwiningMap ρ σ) : redMod ρ →ₗ[k[G]] redMod σ :=
    IntertwiningMap.equivLinearMapAsModule _ _ (φ.baseChange k)
  let _ {W : Type u} [AddCommGroup W] [Module R W] [Module.Finite R W]
      (ρ : _root_.Representation R G W) : Module.Finite k[G] (redMod ρ) :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  have h₁ : Injective (redMap (f.torsionBy ϖ)) := by
    rw [coe_equivLinearMapAsModule_baseChange, IntertwiningMap.toLinearMap_torsionBy]
    exact lTensor_injective_of_annihilator hπ_surj htors htors (injective_torsionByMap hf)
  have h₁₂ : Exact (redMap (f.torsionBy ϖ)) (redMap (g.torsionBy ϖ)) := by
    rw [coe_equivLinearMapAsModule_baseChange, coe_equivLinearMapAsModule_baseChange,
      IntertwiningMap.toLinearMap_torsionBy, IntertwiningMap.toLinearMap_torsionBy]
    exact lTensor_exact_of_annihilator hπ_surj htors htors htors (exact_torsionByMap hfg hf)
  have h₂₃ : Exact (redMap (g.torsionBy ϖ))
      (redMap (IntertwiningMap.torsionByδ ϖ hfg hf hg)) := by
    rw [coe_equivLinearMapAsModule_baseChange, coe_equivLinearMapAsModule_baseChange,
      IntertwiningMap.toLinearMap_torsionBy, IntertwiningMap.toLinearMap_torsionByδ]
    exact lTensor_exact_of_annihilator hπ_surj htors htors hquot
      (exact_torsionByMap_torsionByδ hfg hf hg)
  have h₃₄ : Exact (redMap (IntertwiningMap.torsionByδ ϖ hfg hf hg))
      (redMap (f.quotSMulTop ϖ)) := by
    rw [coe_equivLinearMapAsModule_baseChange, coe_equivLinearMapAsModule_baseChange,
      IntertwiningMap.toLinearMap_torsionByδ, IntertwiningMap.toLinearMap_quotSMulTop]
    exact lTensor_exact_of_annihilator hπ_surj htors hquot hquot
      (exact_torsionByδ_quotSMulTop_map hfg hf hg)
  have h₄₅ : Exact (redMap (f.quotSMulTop ϖ)) (redMap (g.quotSMulTop ϖ)) := by
    rw [coe_equivLinearMapAsModule_baseChange, coe_equivLinearMapAsModule_baseChange,
      IntertwiningMap.toLinearMap_quotSMulTop, IntertwiningMap.toLinearMap_quotSMulTop]
    exact lTensor_exact k (QuotSMulTop.map_exact _ hfg hg) (QuotSMulTop.map_surjective _ hg)
  have h₅ : Surjective (redMap (g.quotSMulTop ϖ)) := by
    rw [coe_equivLinearMapAsModule_baseChange, IntertwiningMap.toLinearMap_quotSMulTop]
    exact LinearMap.lTensor_surjective k (QuotSMulTop.map_surjective _ hg)
  exact exactK0_add_add_eq_add_add_of_exact (R := k[G])
    (M₁ := redMod (ρ₁.torsionBy ϖ)) (M₂ := redMod (ρ₂.torsionBy ϖ))
    (M₃ := redMod (ρ₃.torsionBy ϖ)) (M₄ := redMod (ρ₁.quotSMulTop ϖ))
    (M₅ := redMod (ρ₂.quotSMulTop ϖ)) (M₆ := redMod (ρ₃.quotSMulTop ϖ))
    h₁ h₁₂ h₂₃ h₃₄ h₄₅ h₅

private lemma modRedK0_subrepresentation_of_smul_top_le
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    {ϖ : R} (hϖ : Irreducible ϖ)
    {W : Type u} [AddCommGroup W] [Module R W] [Module.Finite R W] [Module.IsTorsionFree R W]
    {σ : _root_.Representation R G W} (N : Subrepresentation σ)
    (hN : ϖ • (⊤ : Submodule R W) ≤ N.toSubmodule) :
    modRedK0 (k := k) N.toRepresentation = modRedK0 (k := k) σ := by
  let Q := W ⧸ N.toSubmodule
  let ρQ : _root_.Representation R G Q := σ.quotient N.toSubmodule N.apply_mem_toSubmodule
  let ι : IntertwiningMap N.toRepresentation σ := N.subtype
  let q : IntertwiningMap σ ρQ :=
    { toLinearMap := N.toSubmodule.mkQ
      isIntertwining' := fun _ ↦ LinearMap.ext fun _ ↦ rfl }
  have hι : Injective ι := N.subtype_injective
  have hq : Surjective q := N.toSubmodule.mkQ_surjective
  have hιq : Exact ι q := fun x ↦ by
    have hqx : q x = Submodule.Quotient.mk (p := N.toSubmodule) x := rfl
    rw [hqx, Submodule.Quotient.mk_eq_zero, Set.mem_range, N.coe_subtype]
    exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.property⟩
  have hsix := modRedK0_six_term hπ_surj hπ_ker hϖ hιq hι hq
  have htors (M : Type u) [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M] :
      Subsingleton (Submodule.torsionBy R M ϖ) :=
    ⟨fun a b ↦ Subtype.ext <| smul_right_injective M hϖ.ne_zero
      (((Submodule.mem_torsionBy_iff _ _).mp a.property).trans
        ((Submodule.mem_torsionBy_iff _ _).mp b.property).symm)⟩
  have hW_tors : Subsingleton (Submodule.torsionBy R W ϖ) := htors W
  have hN_tors : Subsingleton (Submodule.torsionBy R N.toSubmodule ϖ) := htors N.toSubmodule
  have hQ_ann : ∀ x : Q, ϖ • x = 0 := fun x ↦ by
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact hN (Submodule.smul_mem_pointwise_smul w ϖ ⊤ Submodule.mem_top)
  let eQT : (ρQ.torsionBy ϖ).Equiv ρQ :=
    { toLinearEquiv := LinearEquiv.ofBijective (Submodule.torsionBy R Q ϖ).subtype
        ⟨Subtype.coe_injective,
          fun x ↦ ⟨⟨x, (Submodule.mem_torsionBy_iff _ _).mpr (hQ_ann x)⟩, rfl⟩⟩
      isIntertwining' := fun g ↦ LinearMap.ext fun x ↦
        _root_.Representation.coe_torsionBy_apply ρQ ϖ g x }
  have hQ_bot : ϖ • (⊤ : Submodule R Q) = ⊥ := by
    refine eq_bot_iff.mpr fun x hx ↦ ?_
    obtain ⟨y, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists x ϖ ⊤).mp hx
    simpa using hQ_ann y
  let eQQ : (ρQ.quotSMulTop ϖ).Equiv ρQ :=
    { toLinearEquiv := (ϖ • (⊤ : Submodule R Q)).quotEquivOfEqBot hQ_bot
      isIntertwining' := fun _ ↦ LinearMap.ext fun x ↦ by
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        simp }
  rw [modRedK0_eq_zero_of_subsingleton (N.toRepresentation.torsionBy ϖ),
    modRedK0_eq_zero_of_subsingleton (σ.torsionBy ϖ),
    modRedK0_congr eQT, modRedK0_congr eQQ,
    modRedK0_quotSMulTop hπ_ker hϖ N.toRepresentation,
    modRedK0_quotSMulTop hπ_ker hϖ σ] at hsix
  linear_combination (norm := abel) -hsix

private lemma modRedK0_subrepresentation_of_pow_smul_top_le
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    {ϖ : R} (hϖ : Irreducible ϖ) (n : ℕ) :
    ∀ {W : Type u} [AddCommGroup W] [Module R W] [Module.Finite R W] [Module.IsTorsionFree R W]
      {σ : _root_.Representation R G W} (M : Subrepresentation σ),
      ϖ ^ n • (⊤ : Submodule R W) ≤ M.toSubmodule →
      modRedK0 (k := k) M.toRepresentation = modRedK0 (k := k) σ := by
  induction n with
  | zero =>
    intro W _ _ _ _ σ M hM
    have htop : M.toSubmodule = ⊤ := top_unique (by simpa using hM)
    let e : M.toRepresentation.Equiv σ :=
      { toLinearEquiv := LinearEquiv.ofTop M.toSubmodule htop
        isIntertwining' := fun _ ↦ LinearMap.ext fun _ ↦ rfl }
    exact modRedK0_congr e
  | succ n ih =>
    intro W _ _ _ _ σ M hM
    let Nsub : Submodule R W := M.toSubmodule ⊔ ϖ • ⊤
    have hN_inv : ∀ g : G, Nsub ≤ Nsub.comap (σ g) := fun g x hx ↦ by
      rcases Submodule.mem_sup.mp hx with ⟨y, hy, z, hz, rfl⟩
      rw [Submodule.mem_comap, map_add]
      refine Submodule.add_mem_sup (M.apply_mem_toSubmodule g hy) ?_
      obtain ⟨w, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists z ϖ ⊤).mp hz
      rw [map_smul]
      exact Submodule.smul_mem_pointwise_smul (σ g w) ϖ ⊤ Submodule.mem_top
    let N : Subrepresentation σ := ⟨Nsub, hN_inv⟩
    have hN1 : ϖ • (⊤ : Submodule R W) ≤ N.toSubmodule := le_sup_right
    let M_in_N : Subrepresentation N.toRepresentation :=
      { toSubmodule := M.toSubmodule.comap N.toSubmodule.subtype
        apply_mem_toSubmodule := fun g _ hx ↦ M.apply_mem_toSubmodule g hx }
    have hMN_le : ϖ ^ n • (⊤ : Submodule R N.toSubmodule) ≤ M_in_N.toSubmodule := by
      intro x hx
      obtain ⟨y, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists x (ϖ ^ n) ⊤).mp hx
      change ϖ ^ n • (y : W) ∈ M.toSubmodule
      rcases Submodule.mem_sup.mp y.property with ⟨a, ha, b, hb, hab⟩
      rw [← hab, smul_add]
      refine add_mem (M.toSubmodule.smul_mem _ ha) ?_
      obtain ⟨c, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists b ϖ ⊤).mp hb
      rw [← mul_smul, ← pow_succ]
      exact hM (Submodule.smul_mem_pointwise_smul c (ϖ ^ (n + 1)) ⊤ Submodule.mem_top)
    have hle_N : M.toSubmodule ≤ Nsub := le_sup_left
    have hMN_equiv : M_in_N.toRepresentation.Equiv M.toRepresentation :=
      { toLinearEquiv :=
          { toFun := fun x ↦ ⟨(x.val : W), x.property⟩
            invFun := fun y ↦ ⟨⟨(y : W), hle_N y.property⟩, y.property⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        isIntertwining' := fun _ ↦ LinearMap.ext fun _ ↦ rfl }
    have : Module.IsTorsionFree R N.toSubmodule := inferInstance
    rw [← modRedK0_congr hMN_equiv, ih M_in_N hMN_le,
      modRedK0_subrepresentation_of_smul_top_le hπ_surj hπ_ker hϖ N hN1]

/-- **Brauer--Nesbitt lattice invariance over a discrete valuation ring.** Let $R$ be a discrete
valuation ring with fraction field $K$ and residue field $k$ such that $R \to k$ is surjective with
kernel $\mathfrak{m}_R$. Any two finitely generated torsion-free $R$-representations of $G$ whose
$K$-scalar extensions are equivalent have equal modular reduction classes in $G_0(k[G])$. -/
theorem dvr_baseChange_exactK0_eq_of_equiv_baseChange
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    {L₁ L₂ : Type u} [AddCommGroup L₁] [Module R L₁] [Module.Finite R L₁]
    [Module.IsTorsionFree R L₁] [AddCommGroup L₂] [Module R L₂] [Module.Finite R L₂]
    [Module.IsTorsionFree R L₂]
    {ρ₁ : _root_.Representation R G L₁} {ρ₂ : _root_.Representation R G L₂}
    (e : (_root_.Representation.baseChange K ρ₁).Equiv
      (_root_.Representation.baseChange K ρ₂)) :
    (ExactK0.of (asModuleFG (_root_.Representation.baseChange k ρ₁)) :
        ExactK0 (finiteModulesExactStructure k[G])) =
      ExactK0.of (asModuleFG (_root_.Representation.baseChange k ρ₂)) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨f, f', s, hf'f, hff'⟩ := e.exists_intertwiningMap_comp_eq_smul (nonZeroDivisors R)
    (fun c ↦ .of_ne_zero (nonZeroDivisors.coe_ne_zero c))
    (fun c ↦ .of_ne_zero (nonZeroDivisors.coe_ne_zero c))
  have hf_inj : Injective f := fun a b hab ↦
    smul_right_injective L₁ (nonZeroDivisors.coe_ne_zero s)
      (by simpa only [hf'f] using congrArg f' hab)
  obtain ⟨n, ha⟩ := IsDiscreteValuationRing.associated_pow_irreducible
    (nonZeroDivisors.coe_ne_zero s) hϖ
  obtain ⟨u, hu⟩ := ha.symm
  let M : Subrepresentation ρ₂ := f.range
  let ef : ρ₁.Equiv M.toRepresentation :=
    { toLinearEquiv := LinearEquiv.ofInjective f.toLinearMap hf_inj
      isIntertwining' := fun g ↦ LinearMap.ext fun x ↦
        Subtype.ext (IntertwiningMap.isIntertwining ρ₁ ρ₂ f g x) }
  have hle : ϖ ^ n • (⊤ : Submodule R L₂) ≤ M.toSubmodule := by
    intro x hx
    obtain ⟨w, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists x (ϖ ^ n) ⊤).mp hx
    have hw : (s : R) • w ∈ M.toSubmodule := ⟨f' w, hff' w⟩
    have hsw : ϖ ^ n • w = ((u⁻¹ : Rˣ) : R) • ((s : R) • w) := by
      rw [← mul_smul, ← hu, mul_comm _ (ϖ ^ n * (u : R)), Units.mul_inv_cancel_right]
    rw [hsw]
    exact M.toSubmodule.smul_mem ((u⁻¹ : Rˣ) : R) hw
  change modRedK0 (k := k) ρ₁ = modRedK0 (k := k) ρ₂
  rw [modRedK0_congr ef, modRedK0_subrepresentation_of_pow_smul_top_le hπ_surj hπ_ker hϖ n M hle]

end BrauerNesbitt

end TauCeti
