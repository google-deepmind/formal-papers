module

public import Mathlib.RingTheory.Coalgebra.Quotient
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.Basic
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Basic
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Functoriality

import PaperLib.Algebra.Bialgebra.Quotient
import TauCeti.Algebra.Coalgebra.Convolution
import TauCeti.LinearAlgebra.Dual.Annihilator

/-!
# Coideal Lattices, Dual Annihilators, and Sweedler's Finite Dual

This module formalizes orthogonal annihilators in `TauCeti.ConvolutionDual`, closure properties of
coideals in coalgebras, orthogonal annihilator duality between subcoalgebras, coideals, two-sided
convolution ideals, and unital convolution subalgebras, contravariant coalgebra functoriality of
the finite dual of finitely generated projective algebras, and Sweedler's four-way
characterization of Sweedler's finite dual subspace `Algebra.sweedlerFiniteDual` over a field.

## Main declarations

- `Coalgebra.convAnnihilator`, `Coalgebra.convCoannihilator`,
  `Coalgebra.gc_convAnnihilator_convCoannihilator`,
  `Coalgebra.convCoannihilator_convAnnihilator_eq`,
  `Coalgebra.convAnnihilator_convCoannihilator_eq`: dual and primal orthogonal annihilators for
  `TauCeti.ConvolutionDual`, Galois connection, bridges to `Submodule.dualAnnihilator` and
  `Submodule.dualCoannihilator`, and double-annihilator identities over a field.
- `Submodule.IsCoideal.instBot`, `Submodule.IsCoideal.le_ker_counit`,
  `Submodule.IsCoideal.ker_counit_of_surjective`, `Submodule.IsCoideal.instKerCounitField`,
  `Submodule.IsCoideal.sup`, `Submodule.IsCoideal.instSup`, `Submodule.IsCoideal.iSup`,
  `Submodule.IsCoideal.instISup`, `Submodule.IsCoideal.sSup`,
  `TauCeti.Subcoalgebra.isCoideal_inf_ker_counit`: closure of coideals under `⊥`, counit kernels,
  suprema, and counit-kernel intersections of subcoalgebras over a field.
- `TauCeti.Subcoalgebra.convAnnihilatorIdeal`, `Submodule.IsCoideal.convAnnihilatorSubalgebra`,
  `Submodule.IsCoideal.quotientConvDualAlgEquiv`, `Coalgebra.subcoalgebraOfTwoSidedIdeal`,
  `Coalgebra.isCoideal_convCoannihilator_subalgebra`: orthogonal duality between subcoalgebras and
  two-sided convolution ideals and between coideals and unital convolution subalgebras, with the
  canonical convolution-algebra isomorphism `(C ⧸ I)* ≃ₐ[R] I^⊥`.
- `TauCeti.ConvolutionDual.mapAlgEquiv`: contravariant coalgebra equivalence functoriality of
  `TauCeti.ConvolutionDual` on finitely generated projective algebras (over
  `TauCeti.ConvolutionDual.coalgMap`).
- `Algebra.dualLeftHit`, `Algebra.dualRightHit`, `Algebra.leftHitCyclicSubmodule`,
  `Algebra.rightHitCyclicSubmodule`, `Algebra.sweedlerFiniteDual`,
  `Algebra.mem_sweedlerFiniteDual_tfae`, `Algebra.lcoeff_zero_mem_sweedlerFiniteDual`,
  `Algebra.lacunaryPolyFunctional`, `Algebra.lacunaryPolyFunctional_notMem_sweedlerFiniteDual`:
  canonical `(A, A)`-bimodule hit actions on `Module.Dual R A`, Sweedler's finite dual `A°`, its
  four-way equivalence, hit-action stability, and rational polynomial witnesses.
-/

public section

open scoped TensorProduct _root_.Coalgebra

/-! ### 1. Orthogonal annihilators in `TauCeti.ConvolutionDual` -/

namespace Coalgebra

section CommSemiring

universe u v
variable {R : Type u} {C : Type v} [CommSemiring R] [AddCommMonoid C] [Module R C]

/-- Dual orthogonal annihilator `U^⊥ = {f ∈ C* | ∀ x ∈ U, f x = 0}` in `TauCeti.ConvolutionDual`. -/
def convAnnihilator (U : Set C) : Submodule R (TauCeti.ConvolutionDual R C) where
  carrier := {f | ∀ x ∈ U, f.ofConv x = 0}
  add_mem' hf hg x hx := by simp [hf x hx, hg x hx]
  zero_mem' _ _ := rfl
  smul_mem' r _ hf x hx := by simp [hf x hx]

/-- Definitional carrier of `Coalgebra.convAnnihilator`. -/
theorem convAnnihilator_def (U : Set C) :
    (convAnnihilator (R := R) U : Set (TauCeti.ConvolutionDual R C)) =
      {f | ∀ x ∈ U, f.ofConv x = 0} := (rfl)

/-- Membership criterion for `Coalgebra.convAnnihilator`: `f ∈ U^⊥` iff `f` vanishes on `U`. -/
@[simp, grind =] theorem mem_convAnnihilator {U : Set C} {f : TauCeti.ConvolutionDual R C} :
    f ∈ convAnnihilator (R := R) U ↔ ∀ x ∈ U, f.ofConv x = 0 := Iff.rfl

/-- Primal orthogonal annihilator `S^⊤ = {x ∈ C | ∀ f ∈ S, f x = 0}` of
`S : Set (TauCeti.ConvolutionDual R C)`. -/
def convCoannihilator (S : Set (TauCeti.ConvolutionDual R C)) : Submodule R C where
  carrier := {x | ∀ f ∈ S, f.ofConv x = 0}
  add_mem' hx hy f hf := by simp [hx f hf, hy f hf]
  zero_mem' f _ := map_zero f.ofConv
  smul_mem' r _ hx f hf := by simp [hx f hf]

/-- Definitional carrier of `Coalgebra.convCoannihilator`. -/
theorem convCoannihilator_def (S : Set (TauCeti.ConvolutionDual R C)) :
    (convCoannihilator S : Set C) = {x | ∀ f ∈ S, f.ofConv x = 0} := (rfl)

/-- Membership criterion for `Coalgebra.convCoannihilator`: `x ∈ S^⊤` iff every `f ∈ S` kills `x`.
-/
@[simp, grind =] theorem mem_convCoannihilator {S : Set (TauCeti.ConvolutionDual R C)} {x : C} :
    x ∈ convCoannihilator S ↔ ∀ f ∈ S, f.ofConv x = 0 := Iff.rfl

/-- `Coalgebra.convAnnihilator` is antitone with respect to set inclusion. -/
@[gcongr] theorem convAnnihilator_anti {U₁ U₂ : Set C} (h : U₁ ⊆ U₂) :
    convAnnihilator (R := R) U₂ ≤ convAnnihilator (R := R) U₁ := fun _ hf x hx ↦ hf x (h hx)

/-- `Coalgebra.convCoannihilator` is antitone with respect to set inclusion. -/
@[gcongr] theorem convCoannihilator_anti {S₁ S₂ : Set (TauCeti.ConvolutionDual R C)} (h : S₁ ⊆ S₂) :
    convCoannihilator S₂ ≤ convCoannihilator S₁ := fun _ hx f hf ↦ hx f (h hf)

/-- Mutual orthogonality equivalence `S ≤ convAnnihilator U ↔ U ≤ convCoannihilator S`. -/
theorem le_convAnnihilator_iff_le_convCoannihilator
    {S : Submodule R (TauCeti.ConvolutionDual R C)} {U : Submodule R C} :
    S ≤ convAnnihilator (R := R) (U : Set C) ↔
      U ≤ convCoannihilator (S : Set (TauCeti.ConvolutionDual R C)) := by
  simp only [le_iff_mem_imp_mem, mem_convAnnihilator, SetLike.mem_coe, mem_convCoannihilator]
  exact ⟨fun h x hx f hf ↦ @h f hf x hx, fun h f hf x hx ↦ @h x hx f hf⟩

/-- Antitone Galois connection between `Coalgebra.convAnnihilator` and
`Coalgebra.convCoannihilator` on submodules. -/
theorem gc_convAnnihilator_convCoannihilator :
    GaloisConnection
      (OrderDual.toDual ∘ fun U : Submodule R C ↦ convAnnihilator (R := R) (U : Set C))
      (fun S : (Submodule R (TauCeti.ConvolutionDual R C))ᵒᵈ ↦
        convCoannihilator ((OrderDual.ofDual S : Submodule R (TauCeti.ConvolutionDual R C)) :
          Set (TauCeti.ConvolutionDual R C))) :=
  fun _ _ ↦ le_convAnnihilator_iff_le_convCoannihilator

/-- The dual orthogonal annihilator of the empty set is `⊤`. -/
@[simp] theorem convAnnihilator_empty : convAnnihilator (R := R) (∅ : Set C) = ⊤ := by ext; simp

/-- The dual orthogonal annihilator of `Set.univ` is `⊥`. -/
@[simp] theorem convAnnihilator_univ : convAnnihilator (R := R) (Set.univ : Set C) = ⊥ := by
  ext f; simp only [mem_convAnnihilator, Set.mem_univ, forall_const, Submodule.mem_bot]
  exact ⟨fun h ↦ WithConv.ext (LinearMap.ext h), fun h x ↦ by simp [h]⟩

/-- The primal orthogonal annihilator of the empty set is `⊤`. -/
@[simp] theorem convCoannihilator_empty :
    convCoannihilator (∅ : Set (TauCeti.ConvolutionDual R C)) = ⊤ := by ext; simp

/-- For any `R`-module `C`, `convCoannihilator Set.univ` equals `ker (Module.Dual.eval R C)`. -/
theorem convCoannihilator_univ_eq_ker_eval :
    convCoannihilator (Set.univ : Set (TauCeti.ConvolutionDual R C)) =
      LinearMap.ker (Module.Dual.eval R C) := by
  ext x; simp only [mem_convCoannihilator, Set.mem_univ, forall_const, LinearMap.mem_ker,
    LinearMap.ext_iff, Module.Dual.eval_apply, LinearMap.zero_apply]
  exact ⟨fun h g ↦ h (WithConv.toConv g), fun h f ↦ h f.ofConv⟩

/-- For a projective `R`-module `C`, the primal orthogonal annihilator of `Set.univ` is `⊥`. -/
@[simp] theorem convCoannihilator_univ [Module.Projective R C] :
    convCoannihilator (Set.univ : Set (TauCeti.ConvolutionDual R C)) = ⊥ := by
  rw [convCoannihilator_univ_eq_ker_eval, Module.eval_ker]

/-- Dual annihilator of `Submodule.span R U` equals `convAnnihilator U`. -/
@[simp] theorem convAnnihilator_span (U : Set C) :
    convAnnihilator (R := R) (Submodule.span R U : Set C) = convAnnihilator (R := R) U :=
  le_antisymm (convAnnihilator_anti Submodule.subset_span) fun f hf _ hx ↦
    Submodule.span_induction (fun y hy ↦ hf y hy) (map_zero f.ofConv)
      (fun _ _ _ _ hx₁ hx₂ ↦ by rw [map_add, hx₁, hx₂, add_zero])
      (fun _ _ _ hx₁ ↦ by rw [map_smul, hx₁, smul_zero]) hx

/-- Primal annihilator of `Submodule.span R S` equals `convCoannihilator S`. -/
@[simp] theorem convCoannihilator_span (S : Set (TauCeti.ConvolutionDual R C)) :
    convCoannihilator (Submodule.span R S : Set (TauCeti.ConvolutionDual R C)) =
      convCoannihilator S :=
  le_antisymm (convCoannihilator_anti Submodule.subset_span) fun x hx _ hf ↦
    Submodule.span_induction (fun g hg ↦ hx g hg) rfl
      (fun _ _ _ _ hg hh ↦ by simp [hg, hh]) (fun _ _ _ hg ↦ by simp [hg]) hf

/-- Bridge from `Coalgebra.convAnnihilator` to `Submodule.dualAnnihilator` via
`WithConv.linearEquiv`. -/
theorem convAnnihilator_eq_comap_dualAnnihilator (U : Submodule R C) :
    convAnnihilator (R := R) (U : Set C) =
      U.dualAnnihilator.comap (WithConv.linearEquiv R (Module.Dual R C)).toLinearMap := by
  ext; simp

/-- Image of `convAnnihilator (U : Set C)` under `WithConv.linearEquiv` is `U.dualAnnihilator`. -/
@[simp] theorem map_linearEquiv_convAnnihilator (U : Submodule R C) :
    (convAnnihilator (R := R) (U : Set C)).map
      (WithConv.linearEquiv R (Module.Dual R C)).toLinearMap = U.dualAnnihilator := by
  ext g; simp only [Submodule.mem_map, mem_convAnnihilator, SetLike.mem_coe,
      LinearEquiv.coe_toLinearMap,
    WithConv.linearEquiv_apply, Submodule.mem_dualAnnihilator]
  exact ⟨fun ⟨_, hf, hfg⟩ x hx ↦ hfg ▸ hf x hx, fun hg ↦ ⟨WithConv.toConv g, hg, rfl⟩⟩

/-- Bridge from `Coalgebra.convCoannihilator` to `Submodule.dualCoannihilator` via
`WithConv.linearEquiv`. -/
theorem convCoannihilator_eq_dualCoannihilator_map
    (W : Submodule R (TauCeti.ConvolutionDual R C)) :
    convCoannihilator (W : Set (TauCeti.ConvolutionDual R C)) =
      (W.map (WithConv.linearEquiv R (Module.Dual R C)).toLinearMap).dualCoannihilator := by
  ext x; simp only [mem_convCoannihilator, SetLike.mem_coe, Submodule.mem_dualCoannihilator,
    Submodule.mem_map, LinearEquiv.coe_toLinearMap, WithConv.linearEquiv_apply, forall_exists_index,
    and_imp]
  exact ⟨fun h _ f hf hφ ↦ hφ ▸ h f hf, fun h f hf ↦ h f.ofConv f hf rfl⟩

end CommSemiring

section Field

universe u v
variable {K : Type u} {C : Type v} [Field K] [AddCommGroup C] [Module K C]

/-- Over a field `K`, `convCoannihilator (convAnnihilator U) = U` for every `U : Submodule K C`. -/
@[simp] theorem convCoannihilator_convAnnihilator_eq (U : Submodule K C) :
    convCoannihilator
      (convAnnihilator (R := K) (U : Set C) : Set (TauCeti.ConvolutionDual K C)) = U := by
  rw [convCoannihilator_eq_dualCoannihilator_map, map_linearEquiv_convAnnihilator,
    Subspace.dualAnnihilator_dualCoannihilator_eq]

/-- Over a field `K`, `convCoannihilator (convAnnihilator U) = Submodule.span K U`. -/
theorem convCoannihilator_convAnnihilator_set_eq_span (U : Set C) :
    convCoannihilator (convAnnihilator (R := K) U : Set (TauCeti.ConvolutionDual K C)) =
      Submodule.span K U := by rw [← convAnnihilator_span, convCoannihilator_convAnnihilator_eq]

/-- Over a field `K`, `convAnnihilator (convCoannihilator W) = W` for finite-dimensional `W`. -/
theorem convAnnihilator_convCoannihilator_eq_of_finiteDimensional
    (W : Submodule K (TauCeti.ConvolutionDual K C)) [FiniteDimensional K W] :
    convAnnihilator (R := K)
      (convCoannihilator (W : Set (TauCeti.ConvolutionDual K C)) : Set C) = W := by
  rw [convCoannihilator_eq_dualCoannihilator_map, convAnnihilator_eq_comap_dualAnnihilator,
    Subspace.dualCoannihilator_dualAnnihilator_eq]
  ext f; simp only [Submodule.mem_comap, Submodule.mem_map, LinearEquiv.coe_toLinearMap,
    WithConv.linearEquiv_apply]
  exact ⟨fun ⟨_, hg, hgf⟩ ↦ WithConv.ofConv_injective hgf ▸ hg, fun hf ↦ ⟨f, hf, rfl⟩⟩

/-- Over a field `K`, when `C` is finite-dimensional, `convAnnihilator (convCoannihilator W) = W`.
-/
@[simp] theorem convAnnihilator_convCoannihilator_eq [FiniteDimensional K C]
    (W : Submodule K (TauCeti.ConvolutionDual K C)) :
    convAnnihilator (R := K)
      (convCoannihilator (W : Set (TauCeti.ConvolutionDual K C)) : Set C) = W :=
  convAnnihilator_convCoannihilator_eq_of_finiteDimensional W

/-- Over a field `K`, when `C` is finite-dimensional, `convAnnihilator (convCoannihilator S)`
equals `Submodule.span K S`. -/
theorem convAnnihilator_convCoannihilator_set_eq_span [FiniteDimensional K C]
    (S : Set (TauCeti.ConvolutionDual K C)) :
    convAnnihilator (R := K) (convCoannihilator S : Set C) = Submodule.span K S := by
  rw [← convCoannihilator_span, convAnnihilator_convCoannihilator_eq]

end Field

end Coalgebra

/-! ### 2. Coideal lattice closure properties -/

section CoidealLattice

universe u v

section CoalgebraStruct

variable {R : Type u} {C : Type v} [CommRing R] [AddCommGroup C] [Module R C] [CoalgebraStruct R C]

/-- The zero submodule `⊥` of an `R`-coalgebra is a coideal. -/
instance Submodule.IsCoideal.instBot : (⊥ : Submodule R C).IsCoideal where
  counit_eq_zero {_} hx := by rw [(Submodule.mem_bot R).mp hx, map_zero]
  map_mkQ_comul_eq_zero {_} hx := by rw [(Submodule.mem_bot R).mp hx, map_zero, map_zero]

/-- Every coideal `I` of `C` is contained in `ker Coalgebra.counit`. -/
theorem Submodule.IsCoideal.le_ker_counit (I : Submodule R C) [I.IsCoideal] :
    I ≤ LinearMap.ker (Coalgebra.counit (R := R) (A := C)) :=
  fun _ hx ↦ LinearMap.mem_ker.mpr (Submodule.IsCoideal.counit_eq_zero hx)

/-- Any indexed supremum `⨆ i, I i` of coideals of `C` is a coideal of `C`. -/
theorem Submodule.IsCoideal.iSup {ι : Sort*} (I : ι → Submodule R C) [∀ i, (I i).IsCoideal] :
    (⨆ i, I i).IsCoideal where
  counit_eq_zero {_} hx :=
    LinearMap.mem_ker.mp ((iSup_le fun i ↦ Submodule.IsCoideal.le_ker_counit (I i)) hx)
  map_mkQ_comul_eq_zero {_} hx := by
    let M : Submodule R C := ⨆ i, I i
    have hle : M ≤ LinearMap.ker (TensorProduct.map M.mkQ M.mkQ ∘ₗ Coalgebra.comul) :=
      iSup_le fun i c hc ↦ by
        have hfac : M.mkQ = Submodule.factor (le_iSup I i) ∘ₗ (I i).mkQ := by ext; rfl
        rw [LinearMap.mem_ker, LinearMap.comp_apply, hfac, TensorProduct.map_comp,
          LinearMap.comp_apply, Submodule.IsCoideal.map_mkQ_comul_eq_zero hc, map_zero]
    exact LinearMap.mem_ker.mp (hle hx)

/-- Typeclass instance for `Submodule.IsCoideal` on indexed suprema `⨆ i, I i`. -/
instance Submodule.IsCoideal.instISup {ι : Sort*} (I : ι → Submodule R C)
    [∀ i, (I i).IsCoideal] : (⨆ i, I i).IsCoideal := Submodule.IsCoideal.iSup I

/-- Any set-indexed supremum `sSup S` of coideals of `C` is a coideal of `C`. -/
theorem Submodule.IsCoideal.sSup {S : Set (Submodule R C)} (hS : ∀ I ∈ S, I.IsCoideal) :
    (sSup S).IsCoideal := by
  have : ∀ I : S, I.val.IsCoideal := fun I ↦ hS I.val I.property
  rw [sSup_eq_iSup']; exact Submodule.IsCoideal.iSup _

/-- The binary sum `I ⊔ J` of two coideals of `C` is a coideal of `C`. -/
theorem Submodule.IsCoideal.sup (I J : Submodule R C) [I.IsCoideal] [J.IsCoideal] :
    (I ⊔ J).IsCoideal := by
  rw [← sSup_pair]; refine Submodule.IsCoideal.sSup ?_; rintro _ (rfl | rfl) <;> infer_instance

/-- Typeclass instance for `Submodule.IsCoideal` on binary sums `I ⊔ J`. -/
instance Submodule.IsCoideal.instSup (I J : Submodule R C) [I.IsCoideal] [J.IsCoideal] :
    (I ⊔ J).IsCoideal := Submodule.IsCoideal.sup I J

end CoalgebraStruct

section Coalgebra

/-- Whenever `Coalgebra.counit : C →ₗ[R] R` is surjective, `ker Coalgebra.counit` is a coideal. -/
theorem Submodule.IsCoideal.ker_counit_of_surjective {R : Type u} {C : Type v}
    [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]
    (h : Function.Surjective (Coalgebra.counit (R := R) (A := C))) :
    (LinearMap.ker (Coalgebra.counit (R := R) (A := C))).IsCoideal :=
  PaperLib.CoalgHom.isCoideal_ker_of_surjective (f := Coalgebra.counitCoalgHom R C) h

/-- Over a field `K`, the counit kernel `ker Coalgebra.counit` of any `K`-coalgebra is a coideal. -/
instance Submodule.IsCoideal.instKerCounitField {K : Type u} {C : Type v}
    [Field K] [AddCommGroup C] [Module K C] [Coalgebra K C] :
    (LinearMap.ker (Coalgebra.counit (R := K) (A := C))).IsCoideal :=
  PaperLib.CoalgHom.isCoideal_ker (Coalgebra.counitCoalgHom K C)

/-- Over a field `K`, for every subcoalgebra `D : TauCeti.Subcoalgebra K C`, the intersection
`D.toSubmodule ⊓ ker Coalgebra.counit` is a coideal of `C`. -/
theorem TauCeti.Subcoalgebra.isCoideal_inf_ker_counit {K : Type u} {C : Type v}
    [Field K] [AddCommGroup C] [Module K C] [Coalgebra K C] (D : TauCeti.Subcoalgebra K C) :
    (D.toSubmodule ⊓ LinearMap.ker (Coalgebra.counit (R := K) (A := C))).IsCoideal where
  counit_eq_zero {_} hc := LinearMap.mem_ker.mp hc.2
  map_mkQ_comul_eq_zero {c} hc := by
    let J : Submodule K C := D.toSubmodule ⊓ LinearMap.ker (Coalgebra.counit (R := K) (A := C))
    obtain ⟨w, hw⟩ := D.comul_mem hc.1
    by_cases h0 : ∀ d : D.carrier, Coalgebra.counit (R := K) (d : C) = 0
    · have hsub : J.mkQ ∘ₗ D.carrier.subtype = 0 := by
        ext d; exact (Submodule.Quotient.mk_eq_zero J).mpr ⟨d.property, LinearMap.mem_ker.mpr
            (h0 d)⟩
      change TensorProduct.map J.mkQ J.mkQ (Coalgebra.comul c) = 0
      rw [← hw, TensorProduct.map_map, hsub, TensorProduct.map_zero_left, LinearMap.zero_apply]
    · push Not at h0; obtain ⟨d₀, hd₀⟩ := h0
      let e : C := (Coalgebra.counit (R := K) (d₀ : C))⁻¹ • (d₀ : C)
      have heD : e ∈ D.carrier := D.carrier.smul_mem _ d₀.property
      have he1 : Coalgebra.counit (R := K) e = 1 := by simp [e, inv_mul_cancel₀ hd₀]
      have hmk : ∀ x : D.carrier,
          J.mkQ (x : C) = Coalgebra.counit (R := K) (x : C) • J.mkQ e := fun x ↦ by
        rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
        exact ⟨D.carrier.sub_mem x.property (D.carrier.smul_mem _ heD), by simp [he1]⟩
      let g : C ⊗[K] C →ₗ[K] (C ⧸ J) ⊗[K] (C ⧸ J) :=
        TensorProduct.mk K (C ⧸ J) (C ⧸ J) (J.mkQ e) ∘ₗ J.mkQ ∘ₗ
          (TensorProduct.lid K C).toLinearMap ∘ₗ (Coalgebra.counit (R := K) (A := C)).rTensor C
      have hmap : TensorProduct.map (J.mkQ ∘ₗ D.carrier.subtype) (J.mkQ ∘ₗ D.carrier.subtype) =
          g ∘ₗ TensorProduct.map D.carrier.subtype D.carrier.subtype :=
        TensorProduct.ext' fun x y ↦ by
          simp only [LinearMap.comp_apply, TensorProduct.map_tmul, Submodule.subtype_apply, hmk x,
            g, LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul,
                map_smul,
            TensorProduct.mk_apply, TensorProduct.tmul_smul, TensorProduct.smul_tmul]
      change TensorProduct.map J.mkQ J.mkQ (Coalgebra.comul c) = 0
      rw [← hw, TensorProduct.map_map, LinearMap.congr_fun hmap w, LinearMap.comp_apply, hw]
      simp only [g, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul,
          LinearEquiv.coe_toLinearMap,
        TensorProduct.lid_tmul, one_smul, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero J).mpr hc, map_zero]

end Coalgebra

end CoidealLattice

/-! ### 3. Annihilator duality between subcoalgebras, coideals, and convolution ideals -/

section AnnihilatorDuality

universe u v

section SubcoalgebraAnnihilator

variable {R : Type u} {C : Type v} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- For any subcoalgebra `D : TauCeti.Subcoalgebra R C`, its orthogonal annihilator in
`TauCeti.ConvolutionDual R C` is an ideal of the convolution semiring. -/
noncomputable def TauCeti.Subcoalgebra.convAnnihilatorIdeal (D : TauCeti.Subcoalgebra R C) :
    Ideal (TauCeti.ConvolutionDual R C) where
  carrier := (Coalgebra.convAnnihilator (R := R) (D : Set C) : Set (TauCeti.ConvolutionDual R C))
  add_mem' hf hg := (Coalgebra.convAnnihilator (R := R) (D : Set C)).add_mem hf hg
  zero_mem' := (Coalgebra.convAnnihilator (R := R) (D : Set C)).zero_mem
  smul_mem' g {f} hf c hc := by
    obtain ⟨w, hw⟩ := D.comul_mem hc
    have hf0 : f.ofConv ∘ₗ D.carrier.subtype = 0 := by ext d; exact hf d.val d.property
    change LinearMap.mul' R R (TensorProduct.map g.ofConv f.ofConv (Coalgebra.comul c)) = 0
    rw [← hw, TensorProduct.map_map, hf0, TensorProduct.map_zero_right, LinearMap.zero_apply,
      map_zero]

/-- Membership criterion for `TauCeti.Subcoalgebra.convAnnihilatorIdeal`. -/
@[simp, grind =] theorem TauCeti.Subcoalgebra.mem_convAnnihilatorIdeal
    {D : TauCeti.Subcoalgebra R C} {f : TauCeti.ConvolutionDual R C} :
    f ∈ D.convAnnihilatorIdeal ↔ ∀ c ∈ D, f.ofConv c = 0 := Iff.rfl

/-- Restricting scalars of `D.convAnnihilatorIdeal` to `R` recovers `Coalgebra.convAnnihilator`. -/
@[simp] theorem TauCeti.Subcoalgebra.restrictScalars_convAnnihilatorIdeal
    (D : TauCeti.Subcoalgebra R C) :
    D.convAnnihilatorIdeal.restrictScalars R = Coalgebra.convAnnihilator (R := R) (D : Set C) :=
  (rfl)

/-- `D.convAnnihilatorIdeal` is a two-sided ideal of `TauCeti.ConvolutionDual R C`. -/
instance TauCeti.Subcoalgebra.instIsTwoSidedConvAnnihilatorIdeal (D : TauCeti.Subcoalgebra R C) :
    D.convAnnihilatorIdeal.IsTwoSided where
  mul_mem_of_left {f} g hf c hc := by
    obtain ⟨w, hw⟩ := D.comul_mem hc
    have hf0 : f.ofConv ∘ₗ D.carrier.subtype = 0 := by ext d; exact hf d.val d.property
    change LinearMap.mul' R R (TensorProduct.map f.ofConv g.ofConv (Coalgebra.comul c)) = 0
    rw [← hw, TensorProduct.map_map, hf0, TensorProduct.map_zero_left, LinearMap.zero_apply,
      map_zero]

end SubcoalgebraAnnihilator

section CoidealAnnihilator

variable {R : Type u} {C : Type v} [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]

/-- For any coideal `I : Submodule R C`, its orthogonal annihilator in
`TauCeti.ConvolutionDual R C` is a unital `R`-subalgebra of the convolution algebra. -/
noncomputable def Submodule.IsCoideal.convAnnihilatorSubalgebra
    (I : Submodule R C) [I.IsCoideal] : Subalgebra R (TauCeti.ConvolutionDual R C) where
  carrier := (Coalgebra.convAnnihilator (R := R) (I : Set C) : Set (TauCeti.ConvolutionDual R C))
  add_mem' hf hg := (Coalgebra.convAnnihilator (R := R) (I : Set C)).add_mem hf hg
  zero_mem' := (Coalgebra.convAnnihilator (R := R) (I : Set C)).zero_mem
  one_mem' _ hc := Submodule.IsCoideal.counit_eq_zero hc
  algebraMap_mem' r c hc := by
    change (algebraMap R (TauCeti.ConvolutionDual R C) r) c = 0
    rw [LinearMap.convAlgebraMap_apply, Submodule.IsCoideal.counit_eq_zero hc, map_zero, smul_zero]
  mul_mem' {f g} hf hg c hc := by
    have hf' : I ≤ LinearMap.ker f.ofConv := fun x hx ↦ LinearMap.mem_ker.mpr (hf x hx)
    have hg' : I ≤ LinearMap.ker g.ofConv := fun x hx ↦ LinearMap.mem_ker.mpr (hg x hx)
    change LinearMap.mul' R R (TensorProduct.map f.ofConv g.ofConv (Coalgebra.comul c)) = 0
    rw [← I.liftQ_mkQ f.ofConv hf', ← I.liftQ_mkQ g.ofConv hg', TensorProduct.map_comp,
      LinearMap.comp_apply, Submodule.IsCoideal.map_mkQ_comul_eq_zero hc, map_zero, map_zero]

/-- Membership criterion for `Submodule.IsCoideal.convAnnihilatorSubalgebra`. -/
@[simp, grind =] theorem Submodule.IsCoideal.mem_convAnnihilatorSubalgebra
    {I : Submodule R C} [I.IsCoideal] {f : TauCeti.ConvolutionDual R C} :
    f ∈ Submodule.IsCoideal.convAnnihilatorSubalgebra I ↔ ∀ x ∈ I, f.ofConv x = 0 := Iff.rfl

/-- The underlying `R`-submodule of `Submodule.IsCoideal.convAnnihilatorSubalgebra I` is
`Coalgebra.convAnnihilator (I : Set C)`. -/
@[simp] theorem Submodule.IsCoideal.toSubmodule_convAnnihilatorSubalgebra
    (I : Submodule R C) [I.IsCoideal] :
    Subalgebra.toSubmodule (Submodule.IsCoideal.convAnnihilatorSubalgebra I) =
      Coalgebra.convAnnihilator (R := R) (I : Set C) := (rfl)

/-- Canonical `R`-algebra isomorphism `(C ⧸ I)* ≃ₐ[R] I^⊥` between `TauCeti.ConvolutionDual` of the
quotient coalgebra `C ⧸ I` and `Submodule.IsCoideal.convAnnihilatorSubalgebra I`. -/
noncomputable def Submodule.IsCoideal.quotientConvDualAlgEquiv
    (I : Submodule R C) [I.IsCoideal] :
    TauCeti.ConvolutionDual R (C ⧸ I) ≃ₐ[R] Submodule.IsCoideal.convAnnihilatorSubalgebra I :=
  { ((Coalgebra.Quotient.mkQCoalgHom I).convPrecomp).codRestrict
      (Submodule.IsCoideal.convAnnihilatorSubalgebra I) fun φ x hx ↦ by
        simp [(Submodule.Quotient.mk_eq_zero I).mpr hx] with
    invFun := fun ψ ↦ WithConv.toConv (I.liftQ ψ.val.ofConv fun x hx ↦
      LinearMap.mem_ker.mpr (Submodule.IsCoideal.mem_convAnnihilatorSubalgebra.mp ψ.property x hx))
    left_inv := fun _ ↦ WithConv.ext <| LinearMap.ext fun q ↦ by
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective I q; rfl
    right_inv := fun ψ ↦ Subtype.ext <| WithConv.ext <| I.liftQ_mkQ ψ.val.ofConv _ }

/-- Underlying convolution functional of `Submodule.IsCoideal.quotientConvDualAlgEquiv I φ`. -/
@[simp, grind =] theorem Submodule.IsCoideal.coe_quotientConvDualAlgEquiv_apply
    (I : Submodule R C) [I.IsCoideal] (φ : TauCeti.ConvolutionDual R (C ⧸ I)) :
    (Submodule.IsCoideal.quotientConvDualAlgEquiv I φ : TauCeti.ConvolutionDual R C) =
      (Coalgebra.Quotient.mkQCoalgHom I).convPrecomp φ := (rfl)

/-- Inverse formula for `Submodule.IsCoideal.quotientConvDualAlgEquiv` via `Submodule.liftQ`. -/
theorem Submodule.IsCoideal.quotientConvDualAlgEquiv_symm_apply (I : Submodule R C) [I.IsCoideal]
    (ψ : Submodule.IsCoideal.convAnnihilatorSubalgebra I) :
    (Submodule.IsCoideal.quotientConvDualAlgEquiv I).symm ψ =
      WithConv.toConv (I.liftQ ψ.val.ofConv fun x hx ↦
        LinearMap.mem_ker.mpr
            (Submodule.IsCoideal.mem_convAnnihilatorSubalgebra.mp ψ.property x hx)) :=
  (rfl)

/-- Evaluation of `(Submodule.IsCoideal.quotientConvDualAlgEquiv I).symm ψ` on a coset `mk c`. -/
@[simp, grind =] theorem Submodule.IsCoideal.quotientConvDualAlgEquiv_symm_apply_mk
    (I : Submodule R C) [I.IsCoideal] (ψ : Submodule.IsCoideal.convAnnihilatorSubalgebra I)
    (c : C) :
    ((Submodule.IsCoideal.quotientConvDualAlgEquiv I).symm ψ).ofConv (Submodule.Quotient.mk c) =
      ψ.val.ofConv c := (rfl)

end CoidealAnnihilator

section PrimalAnnihilatorField

variable {K : Type u} {C : Type v} [Field K] [AddCommGroup C] [Module K C] [Coalgebra K C]

private lemma tensorComponent_comm_eq_lid_rTensor {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (g : Module.Dual K M) (z : M ⊗[K] N) :
    LinearMap.tensorComponent g (_root_.TensorProduct.comm K M N z) =
      _root_.TensorProduct.lid K N (g.rTensor N z) := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add _ _ hz₁ hz₂ => simp [hz₁, hz₂]

private lemma tensor_eq_zero_of_forall_dual_mul_eq_zero {M N : Type*}
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] (z : M ⊗[K] N)
    (hz : ∀ (α : Module.Dual K M) (β : Module.Dual K N),
      LinearMap.mul' K K (_root_.TensorProduct.map α β z) = 0) : z = 0 := by
  have hαβ : ∀ (α : Module.Dual K M) (β : Module.Dual K N),
      α ∘ₗ LinearMap.tensorComponent β = LinearMap.mul' K K ∘ₗ _root_.TensorProduct.map α β :=
    fun _ _ ↦ _root_.TensorProduct.ext' fun _ _ ↦ by simp [mul_comm]
  have hβα : ∀ (α : Module.Dual K M) (β : Module.Dual K N),
      β ∘ₗ LinearMap.tensorComponent α ∘ₗ (_root_.TensorProduct.comm K M N).toLinearMap =
        LinearMap.mul' K K ∘ₗ _root_.TensorProduct.map α β :=
    fun _ _ ↦ _root_.TensorProduct.ext' fun _ _ ↦ by simp
  have hmem : z ∈ LinearMap.range
      (_root_.TensorProduct.mapIncl (⊥ : Submodule K M) (⊥ : Submodule K N)) := by
    rw [Submodule.mem_range_mapIncl_iff_forall_dual]
    exact ⟨fun β ↦ (Submodule.mem_bot K).mpr ((Module.forall_dual_apply_eq_zero_iff K _).mp
        fun α ↦ (LinearMap.congr_fun (hαβ α β) z).trans (hz α β)),
      fun α ↦ (Submodule.mem_bot K).mpr ((Module.forall_dual_apply_eq_zero_iff K _).mp
        fun β ↦ (LinearMap.congr_fun (hβα α β) z).trans (hz α β))⟩
  obtain ⟨w, rfl⟩ := hmem
  have hbotM : (⊥ : Submodule K M).subtype = 0 := by ext ⟨_, hx⟩; exact (Submodule.mem_bot K).mp hx
  rw [_root_.TensorProduct.mapIncl, hbotM, _root_.TensorProduct.map_zero_left, LinearMap.zero_apply]

/-- Over a field `K`, the primal annihilator `𝔞^⊤ = convCoannihilator 𝔞` of any two-sided ideal
`𝔞` of `TauCeti.ConvolutionDual K C` is a subcoalgebra of `C`. -/
noncomputable def Coalgebra.subcoalgebraOfTwoSidedIdeal (𝔞 : Ideal (TauCeti.ConvolutionDual K C))
    [𝔞.IsTwoSided] : TauCeti.Subcoalgebra K C where
  carrier := Coalgebra.convCoannihilator (𝔞 : Set (TauCeti.ConvolutionDual K C))
  comul_mem' {c} hc := by
    change Coalgebra.comul (R := K) c ∈ LinearMap.range (_root_.TensorProduct.mapIncl
      (Coalgebra.convCoannihilator (𝔞 : Set (TauCeti.ConvolutionDual K C)))
      (Coalgebra.convCoannihilator (𝔞 : Set (TauCeti.ConvolutionDual K C))))
    rw [Submodule.mem_range_mapIncl_iff_forall_dual]
    refine ⟨fun g f hf ↦ ?_, fun g f hf ↦ ?_⟩
    · have hmul := LinearMap.congr_fun
        (LinearMap.convMul_eq_comp_tensorComponent f (WithConv.toConv g)) c
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at hmul
      exact hmul.symm.trans (hc (f * WithConv.toConv g) (𝔞.mul_mem_right (WithConv.toConv g) hf))
    · rw [tensorComponent_comm_eq_lid_rTensor]
      exact (TauCeti.ConvolutionDual.mul_apply_eq_rTensor (WithConv.toConv g) f c).symm.trans
        (hc (WithConv.toConv g * f) (𝔞.mul_mem_left (WithConv.toConv g) hf))

/-- Membership criterion for `Coalgebra.subcoalgebraOfTwoSidedIdeal`. -/
@[simp, grind =] theorem Coalgebra.mem_subcoalgebraOfTwoSidedIdeal
    {𝔞 : Ideal (TauCeti.ConvolutionDual K C)} [𝔞.IsTwoSided] {c : C} :
    c ∈ Coalgebra.subcoalgebraOfTwoSidedIdeal 𝔞 ↔ ∀ f ∈ 𝔞, f.ofConv c = 0 := Iff.rfl

/-- The underlying `K`-submodule of `Coalgebra.subcoalgebraOfTwoSidedIdeal 𝔞` is
`Coalgebra.convCoannihilator (𝔞 : Set (TauCeti.ConvolutionDual K C))`. -/
@[simp] theorem Coalgebra.toSubmodule_subcoalgebraOfTwoSidedIdeal
    (𝔞 : Ideal (TauCeti.ConvolutionDual K C)) [𝔞.IsTwoSided] :
    (Coalgebra.subcoalgebraOfTwoSidedIdeal 𝔞).toSubmodule =
      Coalgebra.convCoannihilator (𝔞 : Set (TauCeti.ConvolutionDual K C)) := (rfl)

/-- Over a field `K`, for any unital `K`-subalgebra `B` of `TauCeti.ConvolutionDual K C` (without
assuming `C` is finite-dimensional), `B^⊤ = convCoannihilator B` is a coideal of `C`. -/
theorem Coalgebra.isCoideal_convCoannihilator_subalgebra
    (B : Subalgebra K (TauCeti.ConvolutionDual K C)) :
    (Coalgebra.convCoannihilator (B : Set (TauCeti.ConvolutionDual K C))).IsCoideal where
  counit_eq_zero {c} hc := by simpa [LinearMap.ofConv_one_eq_counit] using hc 1 B.one_mem
  map_mkQ_comul_eq_zero {c} hc := by
    classical
    let I : Submodule K C := Coalgebra.convCoannihilator (B : Set (TauCeti.ConvolutionDual K C))
    refine tensor_eq_zero_of_forall_dual_mul_eq_zero
      (_root_.TensorProduct.map I.mkQ I.mkQ (Coalgebra.comul (R := K) c)) fun α β ↦ ?_
    let R_c := ℛ K c
    let S₀ : Finset C := R_c.index.image R_c.left ∪ R_c.index.image R_c.right
    let V : Submodule K C := Submodule.span K (S₀ : Set C)
    have : FiniteDimensional K V := Module.Finite.span_of_finite K S₀.finite_toSet
    have : FiniteDimensional K (Module.Dual K V) := Subspace.instModuleDualFiniteDimensional
    let res : TauCeti.ConvolutionDual K C →ₗ[K] Module.Dual K V :=
      V.dualRestrict ∘ₗ (WithConv.linearEquiv K (Module.Dual K C)).toLinearMap
    let W : Submodule K (Module.Dual K V) := (Subalgebra.toSubmodule B).map res
    have : FiniteDimensional K W := Submodule.finiteDimensional_of_le (le_top : W ≤ ⊤)
    have hWann : ∀ φ : Module.Dual K C, φ ∈ I.dualAnnihilator →
        ∃ b ∈ B, ∀ v ∈ V, b.ofConv v = φ v := fun φ hφ ↦ by
      have hmem : V.dualRestrict φ ∈ W.dualCoannihilator.dualAnnihilator :=
        (Submodule.mem_dualAnnihilator _).mpr fun v hv ↦
          (Submodule.mem_dualAnnihilator φ).mp hφ (v : C) fun b hb ↦
            (Submodule.mem_dualCoannihilator v).mp hv (res b) ⟨b, hb, rfl⟩
      rw [Subspace.dualCoannihilator_dualAnnihilator_eq] at hmem
      obtain ⟨b, hbB, hb_eq⟩ := hmem
      exact ⟨b, hbB, fun v hv ↦ DFunLike.congr_fun hb_eq ⟨v, hv⟩⟩
    obtain ⟨b₁, hb₁, hφ₁⟩ := hWann (α ∘ₗ I.mkQ) (I.comp_mkQ_mem_dualAnnihilator α)
    obtain ⟨b₂, hb₂, hφ₂⟩ := hWann (β ∘ₗ I.mkQ) (I.comp_mkQ_mem_dualAnnihilator β)
    have hL : ∀ i ∈ R_c.index, R_c.left i ∈ V := fun i hi ↦
      Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ hi)))
    have hR : ∀ i ∈ R_c.index, R_c.right i ∈ V := fun i hi ↦
      Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ hi)))
    calc
      LinearMap.mul' K K (_root_.TensorProduct.map α β (_root_.TensorProduct.map I.mkQ I.mkQ
          (Coalgebra.comul (R := K) c)))
        = (WithConv.toConv (α ∘ₗ I.mkQ) * WithConv.toConv (β ∘ₗ I.mkQ)).ofConv c := by
            rw [_root_.TensorProduct.map_map]; rfl
      _ = ∑ i ∈ R_c.index, (α ∘ₗ I.mkQ) (R_c.left i) * (β ∘ₗ I.mkQ) (R_c.right i) :=
            R_c.convMul_apply _ _
      _ = ∑ i ∈ R_c.index, b₁.ofConv (R_c.left i) * b₂.ofConv (R_c.right i) :=
            Finset.sum_congr rfl fun i hi ↦ by rw [hφ₁ _ (hL i hi), hφ₂ _ (hR i hi)]
      _ = (b₁ * b₂).ofConv c := (R_c.convMul_apply b₁ b₂).symm
      _ = 0 := hc (b₁ * b₂) (B.mul_mem hb₁ hb₂)

end PrimalAnnihilatorField

end AnnihilatorDuality

/-! ### 4. Contravariant coalgebra functoriality on finite projective algebras -/

namespace TauCeti.ConvolutionDual

universe u v w w'

section MapAlgEquiv

variable (R : Type u) [CommSemiring R] {A : Type v} {B : Type w}
  [Semiring A] [Algebra R A] [Module.Finite R A] [Module.Projective R A]
  [Semiring B] [Algebra R B] [Module.Finite R B] [Module.Projective R B]

/-- Every `R`-algebra equivalence `e : A ≃ₐ[R] B` between finitely generated projective
`R`-algebras induces a contravariant `R`-coalgebra equivalence `B* ≃ₗc[R] A*`. -/
noncomputable def mapAlgEquiv (e : A ≃ₐ[R] B) :
    ConvolutionDual R B ≃ₗc[R] ConvolutionDual R A :=
  CoalgEquiv.ofCoalgHom (coalgMap R e.toAlgHom) (coalgMap R e.symm.toAlgHom)
    (by ext f a; simp) (by ext f b; simp)

/-- Definitional underlying coalgebra homomorphism of `TauCeti.ConvolutionDual.mapAlgEquiv`. -/
theorem mapAlgEquiv_def (e : A ≃ₐ[R] B) :
    (mapAlgEquiv R e).toCoalgHom = coalgMap R e.toAlgHom :=
  (rfl)

/-- Evaluation of `TauCeti.ConvolutionDual.mapAlgEquiv` agrees with `coalgMap`. -/
@[simp, grind =] theorem mapAlgEquiv_apply (e : A ≃ₐ[R] B) (f : ConvolutionDual R B) :
    mapAlgEquiv R e f = coalgMap R e.toAlgHom f := (rfl)

/-- Inverse of `TauCeti.ConvolutionDual.mapAlgEquiv R e` is `mapAlgEquiv R e.symm`. -/
@[simp] theorem mapAlgEquiv_symm (e : A ≃ₐ[R] B) :
    (mapAlgEquiv R e).symm = mapAlgEquiv R e.symm := (rfl)

/-- `TauCeti.ConvolutionDual.mapAlgEquiv` sends `AlgEquiv.refl` to `CoalgEquiv.refl`. -/
@[simp] theorem mapAlgEquiv_refl :
    mapAlgEquiv R (AlgEquiv.refl : A ≃ₐ[R] A) = CoalgEquiv.refl R (ConvolutionDual R A) := by
  ext; simp

/-- Contravariant functoriality of `TauCeti.ConvolutionDual.mapAlgEquiv` on transitivity. -/
@[simp] theorem mapAlgEquiv_trans {C : Type w'} [Semiring C] [Algebra R C]
    [Module.Finite R C] [Module.Projective R C] (e₁ : A ≃ₐ[R] B) (e₂ : B ≃ₐ[R] C) :
    mapAlgEquiv R (e₁.trans e₂) = (mapAlgEquiv R e₂).trans (mapAlgEquiv R e₁) := by ext; simp

end MapAlgEquiv

end TauCeti.ConvolutionDual

/-! ### 5. Hit actions, Sweedler's finite dual `A°`, and four-way characterization -/

namespace Algebra

section HitActions

universe u v
variable (R : Type u) (A : Type v) [CommSemiring R] [Semiring A] [Algebra R A]

/-- Canonical left hit action `a ↦ (f ↦ (x ↦ f (x * a)))` of an `R`-algebra `A` on
`Module.Dual R A`, bundled as `A →ₐ[R] Module.End R (Module.Dual R A)`. -/
def dualLeftHit : A →ₐ[R] Module.End R (Module.Dual R A) where
  toFun a := { toFun := fun f ↦ f ∘ₗ LinearMap.mulRight R a
               map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl
               map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl }
  map_one' := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp
  map_mul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [mul_assoc]
  map_zero' := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [mul_add]
  commutes' r := LinearMap.ext fun f ↦ LinearMap.ext fun x ↦ by
    change f (x * algebraMap R A r) = r • f x; rw [← Algebra.commutes, ← Algebra.smul_def, map_smul]

/-- Definitional unfolding of `Algebra.dualLeftHit`. -/
theorem dualLeftHit_def (a : A) (f : Module.Dual R A) :
    dualLeftHit R A a f = f ∘ₗ LinearMap.mulRight R a := (rfl)

/-- Evaluation of the left hit action: `(dualLeftHit R A a f) x = f (x * a)`. -/
@[simp, grind =] theorem dualLeftHit_apply_apply (a : A) (f : Module.Dual R A) (x : A) :
    dualLeftHit R A a f x = f (x * a) := (rfl)

/-- Canonical right hit action `op a ↦ (f ↦ (x ↦ f (a * x)))` of `Aᵐᵒᵖ` on `Module.Dual R A`,
bundled as `Aᵐᵒᵖ →ₐ[R] Module.End R (Module.Dual R A)`. -/
def dualRightHit : Aᵐᵒᵖ →ₐ[R] Module.End R (Module.Dual R A) where
  toFun u := { toFun := fun f ↦ f ∘ₗ LinearMap.mulLeft R u.unop
               map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl
               map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl }
  map_one' := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp
  map_mul' u v := LinearMap.ext fun f ↦ LinearMap.ext fun x ↦ by
    change f ((u * v).unop * x) = f (v.unop * (u.unop * x)); rw [MulOpposite.unop_mul, mul_assoc]
  map_zero' := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [add_mul]
  commutes' r := LinearMap.ext fun f ↦ LinearMap.ext fun x ↦ by
    change f ((algebraMap R Aᵐᵒᵖ r).unop * x) = r • f x
    have halg : (algebraMap R Aᵐᵒᵖ r).unop = algebraMap R A r := rfl
    rw [halg, ← Algebra.smul_def, map_smul]

/-- Definitional unfolding of `Algebra.dualRightHit`. -/
theorem dualRightHit_def (u : Aᵐᵒᵖ) (f : Module.Dual R A) :
    dualRightHit R A u f = f ∘ₗ LinearMap.mulLeft R u.unop := (rfl)

/-- Evaluation of the right hit action: `(dualRightHit R A (op a) f) x = f (a * x)`. -/
@[simp, grind =] theorem dualRightHit_apply_apply (a : A) (f : Module.Dual R A) (x : A) :
    dualRightHit R A (MulOpposite.op a) f x = f (a * x) := (rfl)

/-- Left and right hit actions on `Module.Dual R A` commute. -/
theorem dualLeftHit_dualRightHit_comm (a b : A) (f : Module.Dual R A) :
    dualLeftHit R A a (dualRightHit R A (MulOpposite.op b) f) =
      dualRightHit R A (MulOpposite.op b) (dualLeftHit R A a f) :=
  LinearMap.ext fun _ ↦ by simp [mul_assoc]

/-- Cyclic `R`-submodule `A · f = {dualLeftHit R A a f | a : A}` generated by `f`. -/
def leftHitCyclicSubmodule (f : Module.Dual R A) : Submodule R (Module.Dual R A) :=
  LinearMap.range ((dualLeftHit R A).toLinearMap.flip f)

/-- Definitional unfolding of `Algebra.leftHitCyclicSubmodule`. -/
theorem leftHitCyclicSubmodule_def (f : Module.Dual R A) :
    leftHitCyclicSubmodule R A f = LinearMap.range ((dualLeftHit R A).toLinearMap.flip f) := (rfl)

/-- Membership criterion for `Algebra.leftHitCyclicSubmodule`. -/
@[simp, grind =] theorem mem_leftHitCyclicSubmodule {f g : Module.Dual R A} :
    g ∈ leftHitCyclicSubmodule R A f ↔ ∃ a : A, dualLeftHit R A a f = g := Iff.rfl

/-- Every functional `f` belongs to `leftHitCyclicSubmodule R A f`. -/
theorem self_mem_leftHitCyclicSubmodule (f : Module.Dual R A) :
    f ∈ leftHitCyclicSubmodule R A f := ⟨1, LinearMap.ext fun _ ↦ by simp⟩

/-- `leftHitCyclicSubmodule R A f` is invariant under `dualLeftHit R A a`. -/
theorem dualLeftHit_mem_leftHitCyclicSubmodule (a : A) {f g : Module.Dual R A}
    (hg : g ∈ leftHitCyclicSubmodule R A f) :
    dualLeftHit R A a g ∈ leftHitCyclicSubmodule R A f := by
  obtain ⟨b, rfl⟩ := hg; exact ⟨a * b, LinearMap.ext fun _ ↦ by simp [mul_assoc]⟩

/-- Cyclic `R`-submodule `f · A = {dualRightHit R A (op a) f | a : A}` generated by `f`. -/
def rightHitCyclicSubmodule (f : Module.Dual R A) : Submodule R (Module.Dual R A) :=
  LinearMap.range (((dualRightHit R A).toLinearMap ∘ₗ
    (MulOpposite.opLinearEquiv R).toLinearMap).flip f)

/-- Definitional unfolding of `Algebra.rightHitCyclicSubmodule`. -/
theorem rightHitCyclicSubmodule_def (f : Module.Dual R A) :
    rightHitCyclicSubmodule R A f = LinearMap.range (((dualRightHit R A).toLinearMap ∘ₗ
      (MulOpposite.opLinearEquiv R).toLinearMap).flip f) := (rfl)

/-- Membership criterion for `Algebra.rightHitCyclicSubmodule`. -/
@[simp, grind =] theorem mem_rightHitCyclicSubmodule {f g : Module.Dual R A} :
    g ∈ rightHitCyclicSubmodule R A f ↔ ∃ a : A, dualRightHit R A (MulOpposite.op a) f = g :=
  Iff.rfl

/-- Every functional `f` belongs to `rightHitCyclicSubmodule R A f`. -/
theorem self_mem_rightHitCyclicSubmodule (f : Module.Dual R A) :
    f ∈ rightHitCyclicSubmodule R A f := ⟨1, LinearMap.ext fun _ ↦ by simp⟩

/-- `rightHitCyclicSubmodule R A f` is invariant under `dualRightHit R A u`. -/
theorem dualRightHit_mem_rightHitCyclicSubmodule (u : Aᵐᵒᵖ) {f g : Module.Dual R A}
    (hg : g ∈ rightHitCyclicSubmodule R A f) :
    dualRightHit R A u g ∈ rightHitCyclicSubmodule R A f := by
  obtain ⟨b, rfl⟩ := hg
  exact ⟨b * u.unop, LinearMap.ext fun x ↦ congrArg f (mul_assoc b u.unop x)⟩

end HitActions

section SweedlerFiniteDual

universe u v

private lemma finiteDimensional_quotient_of_ker_le {K : Type u} {A : Type v} {V : Type*}
    [Field K] [Ring A] [Algebra K A] [AddCommMonoid V] [Module K V] [Module.Finite K V]
    (I : Ideal A) (φ : A →ₗ[K] V) (hker : LinearMap.ker φ ≤ I.restrictScalars K) :
    FiniteDimensional K (A ⧸ I) := by
  let _ : AddCommGroup V := Module.addCommMonoidToAddCommGroup K
  let ι := (LinearMap.ker φ).liftQ φ le_rfl
  have hι : Function.Injective ι :=
    LinearMap.ker_eq_bot.mp ((LinearMap.ker φ).ker_liftQ_eq_bot' φ rfl)
  have : Module.Finite K (A ⧸ LinearMap.ker φ) := FiniteDimensional.of_injective ι hι
  have : Module.Finite K (A ⧸ I.restrictScalars K) :=
    Module.Finite.of_surjective (Submodule.factor hker) (Submodule.factor_surjective hker)
  exact Module.Finite.equiv (Submodule.Quotient.restrictScalarsEquiv K I)

variable (K : Type u) (A : Type v) [Field K] [Ring A] [Algebra K A]

/-- Sweedler's finite dual `A° ⊆ A*` of a `K`-algebra `A` over a field `K`: linear functionals
`f : Module.Dual K A` vanishing on some two-sided ideal `I` of `A` with `FiniteDimensional K (A⧸I)`.
-/
def sweedlerFiniteDual : Submodule K (Module.Dual K A) where
  carrier := {f | ∃ I : Ideal A,
    I.IsTwoSided ∧ I.restrictScalars K ≤ LinearMap.ker f ∧ FiniteDimensional K (A ⧸ I)}
  zero_mem' := ⟨⊤, inferInstance, fun _ _ ↦ rfl,
    finiteDimensional_quotient_of_ker_le ⊤ (0 : A →ₗ[K] K) fun _ _ ↦ trivial⟩
  add_mem' {f g} := by
    rintro ⟨I, hI₂, hIf, hIfd⟩ ⟨J, hJ₂, hJg, hJfd⟩
    have : Module.Finite K (A ⧸ I) := hIfd; have : Module.Finite K (A ⧸ J) := hJfd
    have hIJ₂ : (I ⊓ J).IsTwoSided :=
      ⟨fun {_} b hx ↦ ⟨@Ideal.IsTwoSided.mul_mem_of_left _ _ I hI₂ _ b hx.1,
        @Ideal.IsTwoSided.mul_mem_of_left _ _ J hJ₂ _ b hx.2⟩⟩
    refine ⟨I ⊓ J, hIJ₂, fun x hx ↦ ?_,
      finiteDimensional_quotient_of_ker_le (I ⊓ J)
        ((I.mkQ.restrictScalars K).prod (J.mkQ.restrictScalars K)) fun x hx ↦
        ⟨(Submodule.Quotient.mk_eq_zero I).mp (Prod.mk.inj hx).1,
         (Submodule.Quotient.mk_eq_zero J).mp (Prod.mk.inj hx).2⟩⟩
    change f x + g x = 0
    rw [LinearMap.mem_ker.mp (hIf hx.1), LinearMap.mem_ker.mp (hJg hx.2), add_zero]
  smul_mem' r {f} := by
    rintro ⟨I, hI₂, hIf, hIfd⟩; refine ⟨I, hI₂, fun x hx ↦ ?_, hIfd⟩
    change r • f x = 0; rw [LinearMap.mem_ker.mp (hIf hx), smul_zero]

/-- Definitional carrier of `Algebra.sweedlerFiniteDual`. -/
theorem sweedlerFiniteDual_def :
    (sweedlerFiniteDual K A : Set (Module.Dual K A)) =
      {f | ∃ I : Ideal A, I.IsTwoSided ∧ I.restrictScalars K ≤ LinearMap.ker f ∧
        FiniteDimensional K (A ⧸ I)} := (rfl)

/-- Membership criterion for `Algebra.sweedlerFiniteDual`. -/
@[simp, grind =] theorem mem_sweedlerFiniteDual {f : Module.Dual K A} :
    f ∈ sweedlerFiniteDual K A ↔
      ∃ I : Ideal A, I.IsTwoSided ∧ I.restrictScalars K ≤ LinearMap.ker f ∧
        FiniteDimensional K (A ⧸ I) := Iff.rfl

variable {K A}

/-- `Algebra.sweedlerFiniteDual K A` is stable under `dualLeftHit K A a`. -/
theorem dualLeftHit_mem_sweedlerFiniteDual (a : A) {f : Module.Dual K A}
    (hf : f ∈ sweedlerFiniteDual K A) : dualLeftHit K A a f ∈ sweedlerFiniteDual K A := by
  obtain ⟨I, hI₂, hIf, hIfd⟩ := hf
  exact ⟨I, hI₂, fun _ hx ↦ hIf (@Ideal.IsTwoSided.mul_mem_of_left _ _ I hI₂ _ a hx), hIfd⟩

/-- `Algebra.sweedlerFiniteDual K A` is stable under `dualRightHit K A u`. -/
theorem dualRightHit_mem_sweedlerFiniteDual (u : Aᵐᵒᵖ) {f : Module.Dual K A}
    (hf : f ∈ sweedlerFiniteDual K A) : dualRightHit K A u f ∈ sweedlerFiniteDual K A := by
  obtain ⟨I, hI₂, hIf, hIfd⟩ := hf
  exact ⟨I, hI₂, fun _ hx ↦ hIf (I.mul_mem_left u.unop hx), hIfd⟩

variable (K A)

/-- When `A` is finite-dimensional over `K`, `sweedlerFiniteDual K A = ⊤`. -/
theorem sweedlerFiniteDual_eq_top_of_finiteDimensional [FiniteDimensional K A] :
    sweedlerFiniteDual K A = ⊤ := by
  ext f; simp only [mem_sweedlerFiniteDual, Submodule.mem_top, iff_true]
  have hbot₂ : (⊥ : Ideal A).IsTwoSided :=
    ⟨fun {_} b hx ↦ by rw [(Submodule.mem_bot A).mp hx, zero_mul]; exact (⊥ : Ideal A).zero_mem⟩
  exact ⟨⊥, hbot₂, fun x hx ↦ LinearMap.mem_ker.mpr (by rw [(Submodule.mem_bot A).mp hx, map_zero]),
    finiteDimensional_quotient_of_ker_le ⊥ LinearMap.id le_rfl⟩

private lemma finiteDimensional_leftHit_of_exists_leftIdeal {f : Module.Dual K A}
    (h : ∃ L : Ideal A, L.restrictScalars K ≤ LinearMap.ker f ∧ FiniteDimensional K (A ⧸ L)) :
    FiniteDimensional K (leftHitCyclicSubmodule K A f) := by
  obtain ⟨L, hLf, hLfd⟩ := h
  have : Module.Finite K (A ⧸ L) := hLfd
  have : Module.Finite K (A ⧸ L.restrictScalars K) :=
    Module.Finite.equiv (Submodule.Quotient.restrictScalarsEquiv K L).symm
  let θ : A →ₗ[K] Module.Dual K A := (dualLeftHit K A).toLinearMap.flip f
  have hker : L.restrictScalars K ≤ LinearMap.ker θ := fun a ha ↦
    LinearMap.ext fun x ↦ hLf (L.mul_mem_left x ha)
  let q : (A ⧸ L.restrictScalars K) →ₗ[K] Module.Dual K A := (L.restrictScalars K).liftQ θ hker
  have hrange : LinearMap.range q = leftHitCyclicSubmodule K A f := by
    rw [Submodule.range_liftQ]; rfl
  rw [← hrange]; exact LinearMap.finiteDimensional_range q

private lemma mem_sweedlerFiniteDual_of_finiteDimensional_leftHit {f : Module.Dual K A}
    (hfd : FiniteDimensional K (leftHitCyclicSubmodule K A f)) :
    f ∈ sweedlerFiniteDual K A := by
  classical
  let M := leftHitCyclicSubmodule K A f
  have : FiniteDimensional K M := hfd
  let ρ : A →ₐ[K] Module.End K M :=
    { toFun := fun a ↦
        { toFun := fun g ↦ ⟨dualLeftHit K A a g.val, dualLeftHit_mem_leftHitCyclicSubmodule K A a
            g.property⟩
          map_add' := fun _ _ ↦ Subtype.ext (map_add (dualLeftHit K A a) _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (map_smul (dualLeftHit K A a) _ _) }
      map_one' := LinearMap.ext fun _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ by simp
      map_mul' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ by
        simp [mul_assoc]
      map_zero' := LinearMap.ext fun _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ by simp
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ by simp
      commutes' := fun r ↦ LinearMap.ext fun g ↦ Subtype.ext <| LinearMap.ext fun x ↦ by
        change g.val (x * algebraMap K A r) = r • g.val x
        rw [← Algebra.commutes, ← Algebra.smul_def, map_smul] }
  have hIf : (RingHom.ker ρ.toRingHom).restrictScalars K ≤ LinearMap.ker f := fun a ha ↦ by
    have h0 := LinearMap.congr_fun (RingHom.mem_ker.mp ha)
      ⟨f, self_mem_leftHitCyclicSubmodule K A f⟩
    have h1 : (dualLeftHit K A a f) 1 = 0 := DFunLike.congr_fun (congrArg Subtype.val h0) 1
    rw [dualLeftHit_apply_apply, one_mul] at h1
    exact LinearMap.mem_ker.mpr h1
  exact ⟨RingHom.ker ρ.toRingHom, inferInstance, hIf,
    finiteDimensional_quotient_of_ker_le (RingHom.ker ρ.toRingHom) ρ.toLinearMap fun _ ha ↦ ha⟩

private def idealToMulOpposite (I : Ideal A) [I.IsTwoSided] : Ideal Aᵐᵒᵖ where
  carrier := {u | u.unop ∈ I}
  add_mem' ha hb := I.add_mem ha hb
  zero_mem' := I.zero_mem
  smul_mem' u {_} hx := Ideal.IsTwoSided.mul_mem_of_left u.unop hx

private instance instIsTwoSidedIdealToMulOpposite (I : Ideal A) [I.IsTwoSided] :
    (idealToMulOpposite A I).IsTwoSided := ⟨fun {_} u hx ↦ I.mul_mem_left u.unop hx⟩

private def idealOfMulOpposite (J : Ideal Aᵐᵒᵖ) [J.IsTwoSided] : Ideal A where
  carrier := {a | MulOpposite.op a ∈ J}
  add_mem' ha hb := J.add_mem ha hb
  zero_mem' := J.zero_mem
  smul_mem' a {_} hx := Ideal.IsTwoSided.mul_mem_of_left (MulOpposite.op a) hx

private instance instIsTwoSidedIdealOfMulOpposite (J : Ideal Aᵐᵒᵖ) [J.IsTwoSided] :
    (idealOfMulOpposite A J).IsTwoSided := ⟨fun {_} b hx ↦ J.mul_mem_left (MulOpposite.op b) hx⟩

private lemma mem_sweedlerFiniteDual_op_iff (f : Module.Dual K A) :
    f ∘ₗ (MulOpposite.opLinearEquiv K).symm.toLinearMap ∈ sweedlerFiniteDual K Aᵐᵒᵖ ↔
      f ∈ sweedlerFiniteDual K A := by
  constructor
  · rintro ⟨J, hJ₂, hJf, hJfd⟩
    have := hJ₂; have : Module.Finite K (Aᵐᵒᵖ ⧸ J) := hJfd
    exact ⟨idealOfMulOpposite A J, inferInstance, fun _ ha ↦ hJf ha,
      finiteDimensional_quotient_of_ker_le (idealOfMulOpposite A J)
        (J.mkQ.restrictScalars K ∘ₗ (MulOpposite.opLinearEquiv K).toLinearMap) fun _ ha ↦
        (Submodule.Quotient.mk_eq_zero J).mp ha⟩
  · rintro ⟨I, hI₂, hIf, hIfd⟩
    have := hI₂; have : Module.Finite K (A ⧸ I) := hIfd
    exact ⟨idealToMulOpposite A I, inferInstance, fun _ hu ↦ hIf hu,
      finiteDimensional_quotient_of_ker_le (idealToMulOpposite A I)
        (I.mkQ.restrictScalars K ∘ₗ (MulOpposite.opLinearEquiv K).symm.toLinearMap) fun _ hu ↦
        (Submodule.Quotient.mk_eq_zero I).mp hu⟩

/-- Left-ideal characterization of `Algebra.sweedlerFiniteDual`. -/
theorem mem_sweedlerFiniteDual_iff_exists_leftIdeal (f : Module.Dual K A) :
    f ∈ sweedlerFiniteDual K A ↔
      ∃ L : Ideal A, L.restrictScalars K ≤ LinearMap.ker f ∧ FiniteDimensional K (A ⧸ L) :=
  ⟨fun ⟨I, _, hIf, hIfd⟩ ↦ ⟨I, hIf, hIfd⟩,
    fun h ↦ mem_sweedlerFiniteDual_of_finiteDimensional_leftHit K A
      (finiteDimensional_leftHit_of_exists_leftIdeal K A h)⟩

/-- Cyclic left-hit characterization of `Algebra.sweedlerFiniteDual`. -/
theorem mem_sweedlerFiniteDual_iff_finiteDimensional_leftHitCyclicSubmodule
    (f : Module.Dual K A) :
    f ∈ sweedlerFiniteDual K A ↔ FiniteDimensional K (leftHitCyclicSubmodule K A f) :=
  ⟨fun ⟨I, _, hIf, hIfd⟩ ↦ finiteDimensional_leftHit_of_exists_leftIdeal K A ⟨I, hIf, hIfd⟩,
    mem_sweedlerFiniteDual_of_finiteDimensional_leftHit K A⟩

/-- Right-ideal characterization of `Algebra.sweedlerFiniteDual` via ideals of `Aᵐᵒᵖ`. -/
theorem mem_sweedlerFiniteDual_iff_exists_rightIdeal (f : Module.Dual K A) :
    f ∈ sweedlerFiniteDual K A ↔
      ∃ R₀ : Ideal Aᵐᵒᵖ,
        R₀.restrictScalars K ≤ LinearMap.ker (f ∘ₗ (MulOpposite.opLinearEquiv K).symm.toLinearMap) ∧
          FiniteDimensional K (Aᵐᵒᵖ ⧸ R₀) :=
  (mem_sweedlerFiniteDual_op_iff K A f).symm.trans
    (mem_sweedlerFiniteDual_iff_exists_leftIdeal K Aᵐᵒᵖ _)

/-- Cyclic right-hit characterization of `Algebra.sweedlerFiniteDual`. -/
theorem mem_sweedlerFiniteDual_iff_finiteDimensional_rightHitCyclicSubmodule
    (f : Module.Dual K A) :
    f ∈ sweedlerFiniteDual K A ↔ FiniteDimensional K (rightHitCyclicSubmodule K A f) := by
  let f' : Module.Dual K Aᵐᵒᵖ := f ∘ₗ (MulOpposite.opLinearEquiv K).symm.toLinearMap
  let e : Module.Dual K A ≃ₗ[K] Module.Dual K Aᵐᵒᵖ :=
    (MulOpposite.opLinearEquiv K).symm.dualMap
  have hsub : rightHitCyclicSubmodule K A f =
      (leftHitCyclicSubmodule K Aᵐᵒᵖ f').comap e.toLinearMap := by
    ext g; simp only [mem_rightHitCyclicSubmodule, Submodule.mem_comap, mem_leftHitCyclicSubmodule]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨MulOpposite.op a, LinearMap.ext fun v ↦ DFunLike.congr_fun ha v.unop⟩,
      fun ⟨u, hu⟩ ↦ ⟨u.unop, LinearMap.ext fun x ↦ DFunLike.congr_fun hu (MulOpposite.op x)⟩⟩
  let eM : rightHitCyclicSubmodule K A f ≃ₗ[K] leftHitCyclicSubmodule K Aᵐᵒᵖ f' :=
    { toFun := fun g ↦ ⟨e g.val, (SetLike.ext_iff.mp hsub g.val).mp g.property⟩
      invFun := fun h ↦ ⟨e.symm h.val, (SetLike.ext_iff.mp hsub (e.symm h.val)).mpr <| by
        rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, e.apply_symm_apply]; exact h.property⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul e _ _)
      left_inv := fun g ↦ Subtype.ext (e.symm_apply_apply g.val)
      right_inv := fun h ↦ Subtype.ext (e.apply_symm_apply h.val) }
  exact (mem_sweedlerFiniteDual_op_iff K A f).symm.trans
    ((mem_sweedlerFiniteDual_iff_finiteDimensional_leftHitCyclicSubmodule K Aᵐᵒᵖ f').trans
      ⟨fun h ↦ by have : Module.Finite K _ := h; exact Module.Finite.equiv eM.symm,
       fun h ↦ by have : Module.Finite K _ := h; exact Module.Finite.equiv eM⟩)

/-- **Sweedler's four-way characterization of the finite dual `A°`** over a field `K`. -/
theorem mem_sweedlerFiniteDual_tfae (f : Module.Dual K A) :
    List.TFAE
      [f ∈ sweedlerFiniteDual K A,
       ∃ L : Ideal A, L.restrictScalars K ≤ LinearMap.ker f ∧ FiniteDimensional K (A ⧸ L),
       ∃ R₀ : Ideal Aᵐᵒᵖ,
         R₀.restrictScalars K ≤
           LinearMap.ker (f ∘ₗ (MulOpposite.opLinearEquiv K).symm.toLinearMap) ∧
           FiniteDimensional K (Aᵐᵒᵖ ⧸ R₀),
       FiniteDimensional K (leftHitCyclicSubmodule K A f)] := by
  tfae_have 1 ↔ 2 := mem_sweedlerFiniteDual_iff_exists_leftIdeal K A f
  tfae_have 1 ↔ 3 := mem_sweedlerFiniteDual_iff_exists_rightIdeal K A f
  tfae_have 1 ↔ 4 := mem_sweedlerFiniteDual_iff_finiteDimensional_leftHitCyclicSubmodule K A f
  tfae_finish

end SweedlerFiniteDual

/-! ### 6. Non-vacuity witnesses on `Polynomial ℚ` -/

section PolynomialWitnesses

/-- Positive `[Nontrivial]` witness: `Polynomial.lcoeff ℚ 0 ∈ sweedlerFiniteDual ℚ (Polynomial ℚ)`.
-/
theorem lcoeff_zero_mem_sweedlerFiniteDual :
    Polynomial.lcoeff ℚ 0 ∈ sweedlerFiniteDual ℚ (Polynomial ℚ) := by
  let ε₀ : Polynomial ℚ →ₐ[ℚ] ℚ := Polynomial.aeval 0
  let I : Ideal (Polynomial ℚ) := RingHom.ker ε₀.toRingHom
  refine ⟨I, inferInstance, fun P hP ↦ ?_,
    finiteDimensional_quotient_of_ker_le I ε₀.toLinearMap fun _ h ↦ h⟩
  have h0 : ε₀ P = 0 := RingHom.mem_ker.mp hP
  simp only [ε₀, Polynomial.aeval_def, Polynomial.eval₂_at_zero, Algebra.algebraMap_self,
    RingHom.id_apply] at h0
  exact LinearMap.mem_ker.mpr h0

/-- Lacunary linear functional on `Polynomial ℚ` sending `X ^ n` to `1` when `n ∈ Set.range (2 ^ ·)`
and to `0` otherwise. -/
noncomputable def lacunaryPolyFunctional : Module.Dual ℚ (Polynomial ℚ) := by
  classical
  exact Polynomial.lsum fun n ↦ if n ∈ Set.range (2 ^ · : ℕ → ℕ) then LinearMap.id else 0

/-- Definitional expansion of `Algebra.lacunaryPolyFunctional` via `Polynomial.sum`. -/
theorem lacunaryPolyFunctional_def (P : Polynomial ℚ) :
    lacunaryPolyFunctional P = P.sum fun n r ↦
      have := Classical.propDecidable (n ∈ Set.range (2 ^ · : ℕ → ℕ))
      if n ∈ Set.range (2 ^ · : ℕ → ℕ) then r else 0 := by
  classical
  change (Polynomial.lsum fun n ↦
    if n ∈ Set.range (2 ^ · : ℕ → ℕ) then (LinearMap.id : ℚ →ₗ[ℚ] ℚ) else 0) P = _
  rw [Polynomial.lsum_apply]; congr! 2 with n r; split_ifs <;> rfl

/-- Evaluation of `Algebra.lacunaryPolyFunctional` on a single monomial `Polynomial.monomial n r`.
-/
@[simp, grind =] theorem lacunaryPolyFunctional_monomial (n : ℕ) (r : ℚ) :
    lacunaryPolyFunctional (Polynomial.monomial n r) =
      have := Classical.propDecidable (n ∈ Set.range (2 ^ · : ℕ → ℕ))
      if n ∈ Set.range (2 ^ · : ℕ → ℕ) then r else 0 := by
  rw [lacunaryPolyFunctional_def, Polynomial.sum_monomial_index]; split_ifs <;> rfl

/-- Evaluation of `Algebra.lacunaryPolyFunctional` on monomials `X ^ n`. -/
@[simp, grind =] theorem lacunaryPolyFunctional_X_pow (n : ℕ) :
    lacunaryPolyFunctional (Polynomial.X ^ n) =
      have := Classical.propDecidable (n ∈ Set.range (2 ^ · : ℕ → ℕ))
      if n ∈ Set.range (2 ^ · : ℕ → ℕ) then 1 else 0 := by
  rw [← Polynomial.monomial_one_right_eq_X_pow, lacunaryPolyFunctional_monomial]

/-- Negative `[Nontrivial]` witness: `Algebra.lacunaryPolyFunctional` does **not** belong to
`sweedlerFiniteDual ℚ (Polynomial ℚ)`. -/
theorem lacunaryPolyFunctional_notMem_sweedlerFiniteDual :
    lacunaryPolyFunctional ∉ sweedlerFiniteDual ℚ (Polynomial ℚ) := by
  intro ⟨I, _, hIf, hIfd⟩
  have hI_ne_bot : I ≠ ⊥ := fun hbot ↦ by
    rw [hbot] at hIfd
    have : Module.Finite ℚ (Polynomial ℚ ⧸ (⊥ : Ideal (Polynomial ℚ))) := hIfd
    have hker : LinearMap.ker ((⊥ : Ideal (Polynomial ℚ)).mkQ.restrictScalars ℚ) = ⊥ := by ext; simp
    have : FiniteDimensional ℚ (Polynomial ℚ) :=
      FiniteDimensional.of_injective ((⊥ : Ideal (Polynomial ℚ)).mkQ.restrictScalars ℚ)
        (LinearMap.ker_eq_bot.mp hker)
    have : Fintype ℕ := FiniteDimensional.fintypeBasisIndex (Polynomial.basisMonomials ℚ)
    exact not_finite ℕ
  obtain ⟨P, hPI, hP0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI_ne_bot
  let d := P.natDegree
  have hd_lt : d < 2 ^ (d + 1) :=
    lt_of_lt_of_le d.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega))
  have hpow_succ : 2 ^ (d + 2) = 2 ^ (d + 1) + 2 ^ (d + 1) := by ring
  let m := 2 ^ (d + 2) - d
  have hmd : m + d = 2 ^ (d + 2) := by omega
  have hm_gt : 2 ^ (d + 1) < m := by omega
  let Q : Polynomial ℚ := Polynomial.monomial m 1 * P
  have hQ0 : lacunaryPolyFunctional Q = 0 :=
    LinearMap.mem_ker.mp (hIf (I.mul_mem_left (Polynomial.monomial m 1) hPI))
  have hQ_eq : Q = ∑ i ∈ Finset.range (d + 1), Polynomial.monomial (m + i) (P.coeff i) := by
    change Polynomial.monomial m 1 * P = _
    conv_lhs => rw [Polynomial.as_sum_range P]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Polynomial.monomial_mul_monomial, one_mul]
  rw [hQ_eq, map_sum, Finset.sum_range_succ] at hQ0
  have hlow : ∑ x ∈ Finset.range d,
      lacunaryPolyFunctional (Polynomial.monomial (m + x) (P.coeff x)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [Finset.mem_range] at hi; rw [lacunaryPolyFunctional_monomial]
      split_ifs with h
      · obtain ⟨k, hk⟩ := h; dsimp only at hk
        have hk_gt : d + 1 < k := (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).mp (by omega)
        have hk_lt : k < d + 2 := (Nat.pow_lt_pow_iff_right (a := 2) (by norm_num)).mp (by omega)
        omega
      · rfl
  have htop : lacunaryPolyFunctional (Polynomial.monomial (m + d) (P.coeff d)) =
      P.leadingCoeff := by
    rw [lacunaryPolyFunctional_monomial]; split_ifs with h
    · rfl
    · exact False.elim (h ⟨d + 2, hmd.symm⟩)
  rw [hlow, zero_add, htop] at hQ0
  exact Polynomial.leadingCoeff_ne_zero.mpr hP0 hQ0

end PolynomialWitnesses

end Algebra
