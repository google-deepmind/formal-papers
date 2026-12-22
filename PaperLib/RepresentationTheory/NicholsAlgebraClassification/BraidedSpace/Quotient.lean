module

public import PaperLib.LinearAlgebra.TensorAlgebra.Conjugation
public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.BraidedSpace.Radical

import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# General Braided Nichols Algebra Quotient, Functoriality, and Universal Surjection

The Woronowicz braided Nichols algebra `BraidedNicholsAlgebra K V` as the quotient
`TensorAlgebra K V ⧸ braidedNicholsIdeal K V`, its universal lifting and counit API, functorial
algebra morphisms and equivalences induced by braided linear maps, finite-dimensionality descent
along injective braided linear maps, and the universal radical inclusion for augmented algebras
with a braided left differential.

## Main declarations

* `NicholsAlgebra.BraidedNicholsAlgebra`, `NicholsAlgebra.BraidedNicholsAlgebra.mk`,
  `NicholsAlgebra.BraidedNicholsAlgebra.ι`, `NicholsAlgebra.BraidedNicholsAlgebra.ι_injective`,
  `NicholsAlgebra.BraidedNicholsAlgebra.lift`, `NicholsAlgebra.BraidedNicholsAlgebra.counit`.
* `NicholsAlgebra.BraidedNicholsAlgebra.tensorMap_mem_braidedNicholsRadical`,
  `NicholsAlgebra.BraidedNicholsAlgebra.map`, `NicholsAlgebra.BraidedNicholsAlgebra.map_injective`,
  `NicholsAlgebra.BraidedNicholsAlgebra.mapEquiv`.
* `NicholsAlgebra.finite_of_injective_braided`, `NicholsAlgebra.not_finite_of_injective_braided`,
  `NicholsAlgebra.ker_lift_le_braidedNicholsRadical`,
  `NicholsAlgebra.finite_braidedNicholsAlgebra_of_leftDiff_algebra`.
-/

@[expose] public section

open scoped TensorProduct

namespace NicholsAlgebra

/-! ### 1. General braided Nichols algebra and functoriality -/

/-- The Woronowicz Nichols algebra `NicholsAlgebra.BraidedNicholsAlgebra K V` of a braided vector
space `(V, c)` over a field `K`. -/
def BraidedNicholsAlgebra (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    [BraidedVectorSpace K V] : Type _ := TensorAlgebra K V ⧸ braidedNicholsIdeal K V

namespace BraidedNicholsAlgebra

section BasicAPI

variable {K V W U : Type*} [Field K] [AddCommGroup V] [Module K V] [BraidedVectorSpace K V]
variable [AddCommGroup W] [Module K W] [BraidedVectorSpace K W]
variable [AddCommGroup U] [Module K U] [BraidedVectorSpace K U]

/-- Ring structure on `BraidedNicholsAlgebra K V`. -/
noncomputable instance instRing : Ring (BraidedNicholsAlgebra K V) :=
  Ideal.Quotient.ring (braidedNicholsIdeal K V)

/-- `K`-algebra structure on `BraidedNicholsAlgebra K V`. -/
noncomputable instance instAlgebra : Algebra K (BraidedNicholsAlgebra K V) :=
  Ideal.Quotient.algebra K

/-- `Inhabited` instance on `BraidedNicholsAlgebra K V`. -/
noncomputable instance instInhabited : Inhabited (BraidedNicholsAlgebra K V) := ⟨0⟩

/-- `BraidedNicholsAlgebra K V` is nontrivial over every field `K`. -/
instance instNontrivial : Nontrivial (BraidedNicholsAlgebra K V) := by
  change Nontrivial (TensorAlgebra K V ⧸ braidedNicholsIdeal K V)
  rw [Ideal.Quotient.nontrivial_iff]; intro htop
  have h1 : (1 : TensorAlgebra K V) ∈ braidedNicholsRadical K V := by
    rw [← mem_braidedNicholsIdeal_iff, htop]; exact Submodule.mem_top
  exact (one_ne_zero : (1 : K) ≠ 0)
    (by simpa using algebraMapInv_eq_zero_of_mem_braidedNicholsRadical h1)

variable (K V) in
/-- Canonical surjective `K`-algebra quotient map `T(V) →ₐ[K] BraidedNicholsAlgebra K V`. -/
noncomputable def mk : TensorAlgebra K V →ₐ[K] BraidedNicholsAlgebra K V :=
  Ideal.Quotient.mkₐ K (braidedNicholsIdeal K V)

theorem mk_def : mk K V = Ideal.Quotient.mkₐ K (braidedNicholsIdeal K V) := rfl

/-- The canonical quotient morphism `BraidedNicholsAlgebra.mk K V` is surjective. -/
theorem mk_surjective : Function.Surjective (mk K V) :=
  Ideal.Quotient.mkₐ_surjective K (braidedNicholsIdeal K V)

@[simp, grind =] theorem mk_eq_zero_iff {u : TensorAlgebra K V} :
    mk K V u = 0 ↔ u ∈ braidedNicholsRadical K V := Ideal.Quotient.eq_zero_iff_mem

theorem mk_eq_mk_iff {u v : TensorAlgebra K V} :
    mk K V u = mk K V v ↔ u - v ∈ braidedNicholsRadical K V :=
  Ideal.Quotient.mk_eq_mk_iff_sub_mem u v

@[ext] theorem algHom_ext {A : Type*} [Semiring A] [Algebra K A]
    {f g : BraidedNicholsAlgebra K V →ₐ[K] A} (h : f.comp (mk K V) = g.comp (mk K V)) : f = g :=
  Ideal.Quotient.algHom_ext _ h

variable (K V) in
/-- Canonical `K`-linear embedding of degree-`1` generators `V →ₗ[K] BraidedNicholsAlgebra K V`. -/
noncomputable def ι : V →ₗ[K] BraidedNicholsAlgebra K V :=
  (mk K V).toLinearMap.comp (TensorAlgebra.ι K)

theorem ι_def : ι K V = (mk K V).toLinearMap.comp (TensorAlgebra.ι K) := rfl

@[simp, grind =] theorem mk_ι (v : V) : mk K V (TensorAlgebra.ι K v) = ι K V v := rfl

/-- The generator embedding `BraidedNicholsAlgebra.ι K V` is injective. -/
theorem ι_injective : Function.Injective (ι K V) := by
  rw [injective_iff_map_eq_zero]; intro v hv
  rw [← mk_ι, mk_eq_zero_iff] at hv
  let b := Module.Basis.ofVectorSpace K V
  apply b.repr.injective; ext i
  simpa [iteratedBraidedSkewDeriv_cons, TensorAlgebra.algebraMap_leftInverse] using hv [b.coord i]

section LiftAPI
variable {A : Type*} [Semiring A] [Algebra K A]
/-- Universal `K`-algebra lift from `BraidedNicholsAlgebra K V`. -/
noncomputable def lift (f : TensorAlgebra K V →ₐ[K] A)
    (hf : ∀ u ∈ braidedNicholsRadical K V, f u = 0) : BraidedNicholsAlgebra K V →ₐ[K] A :=
  Ideal.Quotient.liftₐ (braidedNicholsIdeal K V) f hf

theorem lift_def (f : TensorAlgebra K V →ₐ[K] A) (hf : ∀ u ∈ braidedNicholsRadical K V, f u = 0) :
    lift f hf = Ideal.Quotient.liftₐ (braidedNicholsIdeal K V) f hf := rfl

@[simp, grind =] theorem lift_mk (f : TensorAlgebra K V →ₐ[K] A)
    (hf : ∀ u ∈ braidedNicholsRadical K V, f u = 0) (u : TensorAlgebra K V) :
    lift f hf (mk K V u) = f u := rfl

@[simp, grind =] theorem lift_ι (f : TensorAlgebra K V →ₐ[K] A)
    (hf : ∀ u ∈ braidedNicholsRadical K V, f u = 0) (v : V) :
    lift f hf (ι K V v) = f (TensorAlgebra.ι K v) := rfl

/-- Uniqueness of `BraidedNicholsAlgebra.lift`. -/
theorem lift_unique (f : TensorAlgebra K V →ₐ[K] A) (hf : ∀ u ∈ braidedNicholsRadical K V, f u = 0)
    (g : BraidedNicholsAlgebra K V →ₐ[K] A) (hg : g.comp (mk K V) = f) : g = lift f hf := by
  apply algHom_ext; rw [hg]; ext _; rfl
end LiftAPI

variable (K V) in
/-- Augmentation counit `BraidedNicholsAlgebra K V →ₐ[K] K`. -/
noncomputable def counit : BraidedNicholsAlgebra K V →ₐ[K] K :=
  lift TensorAlgebra.algebraMapInv fun _ hu ↦ algebraMapInv_eq_zero_of_mem_braidedNicholsRadical hu

theorem counit_def : counit K V = lift TensorAlgebra.algebraMapInv
    (fun _ hu ↦ algebraMapInv_eq_zero_of_mem_braidedNicholsRadical hu) := rfl

@[simp, grind =] theorem counit_mk (u : TensorAlgebra K V) :
    counit K V (mk K V u) = TensorAlgebra.algebraMapInv u := rfl

/-- `BraidedNicholsAlgebra.counit K V` is left inverse to `algebraMap K`. -/
@[grind =] theorem counit_algebraMap (r : K) :
    counit K V (algebraMap K (BraidedNicholsAlgebra K V) r) = r := by
  rw [← AlgHom.commutes (mk K V), counit_mk, TensorAlgebra.algebraMap_leftInverse]

@[simp, grind =] theorem counit_ι (v : V) : counit K V (ι K V v) = 0 := by
  rw [← mk_ι, counit_mk]; simp [TensorAlgebra.algebraMapInv]

private theorem tensorMap_braidShift {f : V →ₗ[K] W} (hf : IsBraidedLinearMap K f)
    (u : TensorAlgebra K V) (ξ : V ⊗[K] TensorAlgebra K V) :
    TensorProduct.map f (TensorAlgebra.map f).toLinearMap (braidShift K V u ξ) =
      braidShift K W (TensorAlgebra.map f u)
        (TensorProduct.map f (TensorAlgebra.map f).toLinearMap ξ) := by
  induction u using TensorAlgebra.induction generalizing ξ with
  | algebraMap _ => simp
  | ι v =>
    rw [braidShift_ι, TensorAlgebra.map_apply_ι, braidShift_ι]
    induction ξ using TensorProduct.inductionOn with
    | tmul w _ =>
      simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, braidStep_tmul,
        isBraidedLinearMap_iff_tmul.mp hf v w]
      induction BraidedVectorSpace.braid (v ⊗ₜ[K] w) using TensorProduct.inductionOn with
      | tmul _ _ => simp | add _ _ h₁ h₂ => simp [TensorProduct.add_tmul, map_add, h₁, h₂]
    | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  | mul _ _ ihx ihy => rw [braidShift_mul, map_mul, braidShift_mul, ihx, ihy]
  | add _ _ ihx ihy => simp [map_add, ihx, ihy]

private theorem iteratedBraidedSkewDeriv_tensorMap {f : V →ₗ[K] W} (hf : IsBraidedLinearMap K f)
    (w : List (Module.Dual K W)) (u : TensorAlgebra K V) :
    iteratedBraidedSkewDeriv w (TensorAlgebra.map f u) =
      TensorAlgebra.map f (iteratedBraidedSkewDeriv (w.map fun ψ ↦ ψ.comp f) u) := by
  have hdiff : ∀ x : TensorAlgebra K V,
      TensorProduct.map f (TensorAlgebra.map f).toLinearMap (leftDiff K V x) =
        leftDiff K W (TensorAlgebra.map f x) := fun x ↦ by
    induction x using TensorAlgebra.induction with
    | algebraMap _ => simp | ι _ => simp
    | mul a _ iha ihb =>
      rw [leftDiff_mul, map_add, map_mul, leftDiff_mul, tensorMap_braidShift hf, ihb]; congr 1
      rw [← iha]
      induction leftDiff K V a using TensorProduct.inductionOn with
      | tmul _ _ => simp | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
    | add _ _ iha ihb => simp [map_add, iha, ihb]
  have h1 : ∀ (ψ : Module.Dual K W) (x : TensorAlgebra K V),
      braidedSkewDeriv ψ (TensorAlgebra.map f x) =
        TensorAlgebra.map f (braidedSkewDeriv (ψ.comp f) x) := fun ψ x ↦ by
    rw [braidedSkewDeriv_apply, braidedSkewDeriv_apply, ← hdiff]
    induction leftDiff K V x using TensorProduct.inductionOn with
    | tmul _ _ => simp | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  induction w with | nil => simp | cons _ _ ih => simp [ih, h1]

/-- A braided linear map maps `braidedNicholsRadical K V` into `braidedNicholsRadical K W`. -/
theorem tensorMap_mem_braidedNicholsRadical {f : V →ₗ[K] W} (hf : IsBraidedLinearMap K f)
    {u : TensorAlgebra K V} (hu : u ∈ braidedNicholsRadical K V) :
    TensorAlgebra.map f u ∈ braidedNicholsRadical K W := fun w ↦ by
  rw [iteratedBraidedSkewDeriv_tensorMap hf, TensorAlgebra.algebraMapInv_map]
  exact hu (w.map fun ψ ↦ ψ.comp f)

/-- Functorial `K`-algebra morphism induced by a braided linear map `f : V →ₗ[K] W`. -/
noncomputable def map {f : V →ₗ[K] W} (hf : IsBraidedLinearMap K f) :
    BraidedNicholsAlgebra K V →ₐ[K] BraidedNicholsAlgebra K W :=
  lift ((mk K W).comp (TensorAlgebra.map f)) fun _ hu ↦
    mk_eq_zero_iff.mpr (tensorMap_mem_braidedNicholsRadical hf hu)

theorem map_def {f : V →ₗ[K] W} (hf : IsBraidedLinearMap K f) :
    map hf = lift ((mk K W).comp (TensorAlgebra.map f))
      (fun _ hu ↦ mk_eq_zero_iff.mpr (tensorMap_mem_braidedNicholsRadical hf hu)) := rfl

@[simp, grind =] theorem map_mk {f : V →ₗ[K] W} (hf : IsBraidedLinearMap K f)
    (u : TensorAlgebra K V) : map hf (mk K V u) = mk K W (TensorAlgebra.map f u) := rfl

@[simp, grind =] theorem map_ι {f : V →ₗ[K] W} (hf : IsBraidedLinearMap K f) (v : V) :
    map hf (ι K V v) = ι K W (f v) := by rw [← mk_ι, map_mk, TensorAlgebra.map_apply_ι, mk_ι]

@[simp] theorem map_id :
    map (IsBraidedLinearMap.id (K := K) (V := V)) = AlgHom.id K (BraidedNicholsAlgebra K V) := by
  apply algHom_ext; ext _; simp

/-- Functoriality of `BraidedNicholsAlgebra.map` with respect to composition. -/
theorem map_comp {g : W →ₗ[K] U} {f : V →ₗ[K] W}
    (hg : IsBraidedLinearMap K g) (hf : IsBraidedLinearMap K f) :
    map (hg.comp hf) = (map hg).comp (map hf) := by apply algHom_ext; ext _; simp

/-- An injective braided linear map over a field reflects membership in `braidedNicholsRadical`. -/
theorem tensorMap_mem_braidedNicholsRadical_iff {f : V →ₗ[K] W}
    (hf : IsBraidedLinearMap K f) (hinj : Function.Injective f) {u : TensorAlgebra K V} :
    TensorAlgebra.map f u ∈ braidedNicholsRadical K W ↔ u ∈ braidedNicholsRadical K V := by
  refine ⟨fun hfu w ↦ ?_, tensorMap_mem_braidedNicholsRadical hf⟩
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  have hcomp : (w.map fun φ ↦ φ.comp r).map (fun ψ ↦ ψ.comp f) = w := by
    rw [List.map_map]
    exact List.map_id'' (fun φ ↦ by ext v; exact congrArg φ (LinearMap.congr_fun hr v)) w
  have h0 := hfu (w.map fun φ ↦ φ.comp r)
  rw [iteratedBraidedSkewDeriv_tensorMap hf, TensorAlgebra.algebraMapInv_map, hcomp] at h0; exact h0

/-- An injective braided linear map induces an injective `K`-algebra morphism. -/
theorem map_injective {f : V →ₗ[K] W} (hf : IsBraidedLinearMap K f)
    (hinj : Function.Injective f) : Function.Injective (map hf) := by
  rw [injective_iff_map_eq_zero]; intro x hx
  obtain ⟨u, rfl⟩ := mk_surjective x
  rw [map_mk, mk_eq_zero_iff, tensorMap_mem_braidedNicholsRadical_iff hf hinj] at hx
  exact mk_eq_zero_iff.mpr hx

/-- Bundled `K`-algebra equivalence induced by a braided linear equivalence `e : V ≃ₗ[K] W`. -/
noncomputable def mapEquiv (e : V ≃ₗ[K] W) (he : IsBraidedLinearMap K e.toLinearMap) :
    BraidedNicholsAlgebra K V ≃ₐ[K] BraidedNicholsAlgebra K W :=
  AlgEquiv.ofAlgHom (map he) (map he.symm)
    (by apply algHom_ext; ext _; simp) (by apply algHom_ext; ext _; simp)

@[simp, grind =] theorem mapEquiv_apply (e : V ≃ₗ[K] W) (he : IsBraidedLinearMap K e.toLinearMap)
    (x : BraidedNicholsAlgebra K V) : mapEquiv e he x = map he x := rfl

@[simp, grind =] theorem mapEquiv_symm_apply (e : V ≃ₗ[K] W)
    (he : IsBraidedLinearMap K e.toLinearMap) (y : BraidedNicholsAlgebra K W) :
    (mapEquiv e he).symm y = map he.symm y := rfl

end BasicAPI

end BraidedNicholsAlgebra

/-! ### 2. Finiteness descent and universal surjection -/

section FinitenessAndUniversalSurjection

private theorem finite_of_injective_alg {K A B : Type*} [Field K]
    [Ring A] [Algebra K A] [Ring B] [Algebra K B] [Module.Finite K B]
    (f : A →ₗ[K] B) (hf : Function.Injective f) : Module.Finite K A := by
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  exact Module.Finite.of_surjective r (Function.LeftInverse.surjective (LinearMap.congr_fun hr))

private theorem finite_of_ker_le_ker {K T A B : Type*} [Field K]
    [Ring T] [Algebra K T] [Ring A] [Algebra K A] [Ring B] [Algebra K B] [Module.Finite K A]
    (f : T →ₗ[K] A) (g : T →ₗ[K] B) (hg : Function.Surjective g) (hker : ∀ t, f t = 0 → g t = 0) :
    Module.Finite K B := by
  let q₁ : (T ⧸ LinearMap.ker f) →ₗ[K] B := Submodule.liftQ (LinearMap.ker f) g fun t ht ↦ hker t ht
  obtain ⟨r, hr⟩ := (LinearMap.range f).subtype.exists_leftInverse_of_injective
    (LinearMap.range f).ker_subtype
  have _ : Module.Finite K (LinearMap.range f) :=
    Module.Finite.of_surjective r (Function.LeftInverse.surjective (LinearMap.congr_fun hr))
  refine Module.Finite.of_surjective (q₁.comp f.quotKerEquivRange.symm.toLinearMap) fun b ↦ ?_
  obtain ⟨t, rfl⟩ := hg b
  exact ⟨f.quotKerEquivRange (Submodule.Quotient.mk t), by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply];
        rfl⟩

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [BraidedVectorSpace K V]
variable [AddCommGroup W] [Module K W] [BraidedVectorSpace K W]

/-- Finite-dimensionality of `BraidedNicholsAlgebra` descends along injective braided maps. -/
theorem finite_of_injective_braided {f : V →ₗ[K] W} (hf : IsBraidedLinearMap K f)
    (hinj : Function.Injective f) [Module.Finite K (BraidedNicholsAlgebra K W)] :
    Module.Finite K (BraidedNicholsAlgebra K V) :=
  finite_of_injective_alg (BraidedNicholsAlgebra.map hf).toLinearMap
    (BraidedNicholsAlgebra.map_injective hf hinj)

/-- Infinite-dimensionality of `BraidedNicholsAlgebra` ascends along injective braided maps. -/
theorem not_finite_of_injective_braided {f : V →ₗ[K] W} (hf : IsBraidedLinearMap K f)
    (hinj : Function.Injective f) (hinf : ¬ Module.Finite K (BraidedNicholsAlgebra K V)) :
    ¬ Module.Finite K (BraidedNicholsAlgebra K W) :=
  fun _ ↦ hinf (finite_of_injective_braided hf hinj)

/-- Universal Woronowicz radical inclusion for an augmented `K`-algebra `A` with `j : V →ₗ[K] A`
and braided left differential `D_A : A →ₗ[K] V ⊗[K] A`. -/
theorem ker_lift_le_braidedNicholsRadical {A : Type*} [Ring A] [Algebra K A]
    (ε_A : A →ₐ[K] K) (j : V →ₗ[K] A) (D_A : A →ₗ[K] V ⊗[K] A)
    (hεj : ∀ v : V, ε_A (j v) = 0) (hD1 : D_A 1 = 0)
    (hDmul : ∀ (v : V) (a : A), D_A (j v * a) = v ⊗ₜ[K] a + braidStepAlg j v (D_A a)) :
    ∀ u : TensorAlgebra K V, TensorAlgebra.lift K j u = 0 → u ∈ braidedNicholsRadical K V := by
  let F : TensorAlgebra K V →ₐ[K] A := TensorAlgebra.lift K j
  let actA : TensorAlgebra K V →ₐ[K] Module.End K (A × (V ⊗[K] A)) :=
    TensorAlgebra.lift K (diffStepAlg j)
  have hεF : ∀ u : TensorAlgebra K V, ε_A (F u) = TensorAlgebra.algebraMapInv u :=
    AlgHom.congr_fun (φ₁ := ε_A.comp F) (φ₂ := TensorAlgebra.algebraMapInv)
      (TensorAlgebra.hom_ext (LinearMap.ext fun _ ↦ by simp [F, hεj, TensorAlgebra.algebraMapInv]))
  have hactA : ∀ (u : TensorAlgebra K V) (a : A), actA u (a, D_A a) = (F u * a, D_A (F u * a)) := by
    intro u; induction u using TensorAlgebra.induction with
    | algebraMap _ =>
      intro _; ext
      · simp [actA, F, AlgHom.commutes, Algebra.smul_def]
      · simp [actA, F, AlgHom.commutes, ← Algebra.smul_def]
    | ι _ => intro _; ext <;> simp [actA, F, hDmul]
    | mul x _ ihx ihy =>
      intro a; rw [map_mul]; change actA x (actA _ (a, D_A a)) = _
      rw [ihy, ihx, ← mul_assoc, ← map_mul F]
    | add _ _ ihx ihy => intro _; simp [map_add, ihx, ihy, add_mul]
  have hinter : ∀ (u x : TensorAlgebra K V) (ξ : V ⊗[K] TensorAlgebra K V),
      (F (diffAction K V u (x, ξ)).1, (F.toLinearMap.lTensor V) (diffAction K V u (x, ξ)).2) =
        actA u (F x, (F.toLinearMap.lTensor V) ξ) := fun u ↦ by
    induction u using TensorAlgebra.induction with
    | algebraMap _ => intro _ _; ext <;> simp [diffAction_def, actA, AlgHom.commutes]
    | ι v =>
      intro _ ξ; ext
      · simp [diffAction_def, actA, F]
      · simp only [diffAction_def, actA, TensorAlgebra.lift_ι_apply, diffStepAlg_apply,
          map_add, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply]; congr 1
        induction ξ using TensorProduct.inductionOn with
        | tmul w _ =>
          simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, braidStepAlg_tmul]
          induction BraidedVectorSpace.braid (v ⊗ₜ[K] w) using TensorProduct.inductionOn with
          | tmul _ _ => simp [F] | add _ _ h₁ h₂ => simp [TensorProduct.add_tmul, map_add, h₁, h₂]
        | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul a b iha ihb =>
      intro x ξ; rw [map_mul, map_mul]
      change (F (diffAction K V a (diffAction K V b (x, ξ))).1,
        (F.toLinearMap.lTensor V) (diffAction K V a (diffAction K V b (x, ξ))).2) =
        actA a (actA b (F x, (F.toLinearMap.lTensor V) ξ))
      rw [← ihb, iha]
    | add _ _ iha ihb => intro _ _; ext <;> simp [map_add, ← iha, ← ihb]
  have hDF : ∀ u : TensorAlgebra K V,
      D_A (F u) = (F.toLinearMap.lTensor V) (leftDiff K V u) := fun u ↦ by
    have h1 := congrArg Prod.snd (hinter u 1 0); have h2 := congrArg Prod.snd (hactA u 1)
    simp only [map_one, map_zero, mul_one, hD1] at h1 h2; exact h2.symm.trans h1.symm
  have hderiv : ∀ (φ : Module.Dual K V) (u : TensorAlgebra K V),
      evalDual φ (D_A (F u)) = F (braidedSkewDeriv φ u) := fun φ u ↦ by
    rw [hDF, braidedSkewDeriv_apply]
    induction leftDiff K V u using TensorProduct.inductionOn with
    | tmul _ _ => simp | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  intro u hu w
  have hw0 : F (iteratedBraidedSkewDeriv w u) = 0 := by
    induction w with
    | nil => simpa using hu
    | cons _ _ ih =>
      rw [iteratedBraidedSkewDeriv_cons, LinearMap.comp_apply, ← hderiv, ih, map_zero, map_zero]
  rw [← hεF, hw0, map_zero]

/-- If `A` is a finite-dimensional augmented `K`-algebra with `j : V →ₗ[K] A` and braided left
differential `D_A : A →ₗ[K] V ⊗[K] A`, then `BraidedNicholsAlgebra K V` is finite-dimensional. -/
theorem finite_braidedNicholsAlgebra_of_leftDiff_algebra {A : Type*} [Ring A] [Algebra K A]
    [Module.Finite K A] (ε_A : A →ₐ[K] K) (j : V →ₗ[K] A) (D_A : A →ₗ[K] V ⊗[K] A)
    (hεj : ∀ v : V, ε_A (j v) = 0) (hD1 : D_A 1 = 0)
    (hDmul : ∀ (v : V) (a : A), D_A (j v * a) = v ⊗ₜ[K] a + braidStepAlg j v (D_A a)) :
    Module.Finite K (BraidedNicholsAlgebra K V) :=
  finite_of_ker_le_ker (TensorAlgebra.lift K j).toLinearMap
    (BraidedNicholsAlgebra.mk K V).toLinearMap BraidedNicholsAlgebra.mk_surjective fun u hu ↦
      BraidedNicholsAlgebra.mk_eq_zero_iff.mpr
        (ker_lift_le_braidedNicholsRadical ε_A j D_A hεj hD1 hDmul u hu)

end FinitenessAndUniversalSurjection

end NicholsAlgebra
