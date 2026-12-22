module

public import Mathlib.Topology.Instances.TrivSqZeroExt
public import TauCeti.RingTheory.Huber.Kaehler.Basic
public import TauCeti.RingTheory.Huber.Kaehler.Map
public import TauCeti.RingTheory.Huber.TensorProduct.Map.Basic
public import TauCeti.RingTheory.Huber.TensorProduct.Map.Pair

/-!
# Continuous Kähler Differentials: Universal Lifts, Functoriality, and Base-Ring Invariance

For an adic ring homomorphism `A → B` from a commutative topological ring `A` into a complete
Hausdorff nonarchimedean commutative ring `B`, `TauCeti.Huber.ContinuousKaehlerDifferential A B`
(`Ωᶜ[B⁄A] := I_{B/A} ⧸ I_{B/A}²`, where `I_{B/A} = ker(m_{B/A} : B ⊗̂_A B →+* B)`) is Huber's
module of continuous Kähler differentials. Without assuming `A` or `B` to be Noetherian, the square
`I_{B/A}²` need not be closed in `B ⊗̂_A B`; nevertheless, equipping the trivial square-zero
extension `TrivSqZeroExt B M` with its symmetric `B`-bimodule structure and product uniformity
yields an unconditional universal lifting property for continuous `A`-derivations into complete
Hausdorff nonarchimedean `B`-modules, alongside unconditional functoriality along commutative
squares and base-ring invariance under dense-image and localization extensions.

## Main declarations

* `TrivSqZeroExt.instNonarchimedeanAddGroup`, `TrivSqZeroExt.instNonarchimedeanRing`,
  `TrivSqZeroExt.symmOpModule`, `TrivSqZeroExt.isCentralScalar_symmOpModule`,
  `TrivSqZeroExt.continuousSMul_symmOpModule`: nonarchimedean additive group and ring structures on
  `TrivSqZeroExt R M`, together with the canonical symmetric `Rᵐᵒᵖ`-module structure associated to
  a commutative semiring `R`.
* `TauCeti.Huber.ContinuousKaehlerDifferential.quotientIdealEquiv`,
  `TauCeti.Huber.ContinuousKaehlerDifferential.denseRange_idealFromKaehler`,
  `TauCeti.Huber.ContinuousKaehlerDifferential.closure_image_kaehlerIdeal`: the diagonal
  splitting `B ≃+* (B ⊗̂_A B) ⧸ I_{B/A}` and density of the algebraic diagonal ideal inside
  `I_{B/A}`.
* `TauCeti.Huber.ContinuousKaehlerDifferential.liftFromIdeal`,
  `TauCeti.Huber.ContinuousKaehlerDifferential.lift`,
  `TauCeti.Huber.ContinuousKaehlerDifferential.continuous_lift_comp_fromIdeal`,
  `TauCeti.Huber.ContinuousKaehlerDifferential.lift_D`,
  `TauCeti.Huber.ContinuousKaehlerDifferential.existsUnique_lift`: universal lifting of continuous
  `A`-derivations `B → M` to `B`-linear maps `Ωᶜ[B⁄A] →ₗ[B] M` continuous on `I_{B/A}`.
* `TauCeti.Huber.ContinuousKaehlerDifferential.mapSemilinear_fromKaehler`,
  `TauCeti.Huber.ContinuousKaehlerDifferential.mapSemilinear_id_eq`,
  `TauCeti.Huber.ContinuousKaehlerDifferential.mapCongr`: compatibility of
  `TauCeti.Huber.ContinuousKaehlerDifferential.mapSemilinear` with `fromKaehler`, identity squares,
  and topological ring isomorphisms.
* `TauCeti.Huber.CompletedTensor.baseChangeRingEquivOfEq`,
  `TauCeti.Huber.CompletedTensor.baseChangeRingEquivOfDenseRange`,
  `TauCeti.Huber.CompletedTensor.baseChangeRingEquivOfIsLocalization`,
  `TauCeti.Huber.ContinuousKaehlerDifferential.baseChangeEquivOfDenseRange`,
  `TauCeti.Huber.ContinuousKaehlerDifferential.baseChangeEquivOfIsLocalization`: base-ring
  invariance `B ⊗̂_A B ≃+* B ⊗̂_{A'} B` and `Ωᶜ[B⁄A] ≃ₗ[B] Ωᶜ[B⁄A']` when `A → A'` has dense range
  or is a localization.
* `TauCeti.Huber.ContinuousKaehlerDifferential.nontrivial_trivSqZeroExt`: `[Nontrivial]`
  non-vacuity and separation witness on `TrivSqZeroExt A A`.

## References

* Martin Kreuzer, Florian Walsh, *Computing the unit group of a commutative finite
  $\mathbb{Z}$-algebra*, arXiv:2405.07002 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter TensorProduct Topology UniformSpace

/-! ### Nonarchimedean and symmetric-bimodule structure on `TrivSqZeroExt` -/

namespace TrivSqZeroExt

/-- When `R` and `M` are nonarchimedean topological additive groups, their trivial square-zero
extension `TrivSqZeroExt R M` is a nonarchimedean topological additive group for the product
topology. -/
instance instNonarchimedeanAddGroup {R M : Type*} [AddGroup R] [AddGroup M]
    [TopologicalSpace R] [TopologicalSpace M]
    [NonarchimedeanAddGroup R] [NonarchimedeanAddGroup M] :
    NonarchimedeanAddGroup (TrivSqZeroExt R M) where
  is_nonarchimedean U hU := by
    rw [nhds_def, fst_zero, snd_zero] at hU
    obtain ⟨V, hV, W, hW, hVW⟩ := Filter.mem_prod_iff.mp hU
    obtain ⟨GR, hGR⟩ := NonarchimedeanAddGroup.is_nonarchimedean V hV
    obtain ⟨GM, hGM⟩ := NonarchimedeanAddGroup.is_nonarchimedean W hW
    let G : AddSubgroup (TrivSqZeroExt R M) :=
      GR.toAddSubgroup.comap (AddMonoidHom.mk' fst fst_add) ⊓
        GM.toAddSubgroup.comap (AddMonoidHom.mk' snd snd_add)
    have hG_open : IsOpen (G : Set (TrivSqZeroExt R M)) :=
      (GR.isOpen.preimage continuous_fst).inter (GM.isOpen.preimage continuous_snd)
    exact ⟨⟨G, hG_open⟩, fun x hx ↦ hVW ⟨hGR hx.1, hGM hx.2⟩⟩

/-- When `R` is a nonarchimedean topological ring and `M` is a nonarchimedean topological
`(R, R)`-bimodule with continuous scalar multiplications, `TrivSqZeroExt R M` is a nonarchimedean
topological ring. -/
instance instNonarchimedeanRing {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]
    [TopologicalSpace R] [TopologicalSpace M]
    [NonarchimedeanRing R] [NonarchimedeanAddGroup M]
    [ContinuousSMul R M] [ContinuousSMul Rᵐᵒᵖ M] :
    NonarchimedeanRing (TrivSqZeroExt R M) where
  is_nonarchimedean := NonarchimedeanAddGroup.is_nonarchimedean

/-- Canonical symmetric right `Rᵐᵒᵖ`-module structure on an `R`-module `M` over a commutative
semiring `R`, used locally to endow `TrivSqZeroExt R M` with its commutative ring structure without
requiring callers to carry explicit `[Module Rᵐᵒᵖ M] [IsCentralScalar R M]` binders. -/
@[expose, instance_reducible]
def symmOpModule (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M] :
    Module Rᵐᵒᵖ M :=
  Module.compHom M ((RingHom.id R).fromOpposite fun x y ↦ Commute.all x y)

/-- Scalar multiplication under `TrivSqZeroExt.symmOpModule R M` acts via `r.unop • m`. -/
theorem symmOpModule_smul {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (r : Rᵐᵒᵖ) (m : M) :
    @SMul.smul Rᵐᵒᵖ M (symmOpModule R M).toSMul r m = r.unop • m :=
  rfl

/-- Under `TrivSqZeroExt.symmOpModule R M`, left and right scalar actions of `R` on `M` agree. -/
theorem isCentralScalar_symmOpModule (R M : Type*) [CommSemiring R] [AddCommMonoid M]
    [Module R M] :
    @IsCentralScalar R M _ (symmOpModule R M).toSMul :=
  let _ := symmOpModule R M
  ⟨fun _ _ ↦ rfl⟩

/-- Continuity of `R`-scalar multiplication on `M` transfers to `TrivSqZeroExt.symmOpModule R M`. -/
theorem continuousSMul_symmOpModule (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]
    [TopologicalSpace R] [TopologicalSpace M] [ContinuousSMul R M] :
    @ContinuousSMul Rᵐᵒᵖ M (symmOpModule R M).toSMul _ _ :=
  let _ := symmOpModule R M
  ⟨(MulOpposite.continuous_unop.comp continuous_fst).smul continuous_snd⟩

end TrivSqZeroExt

namespace TauCeti.Huber

open CompletedTensor

/-! ### Diagonal splitting, algebraic density, and universal derivation lifting -/

namespace ContinuousKaehlerDifferential

section UniversalLift

variable (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] [TopologicalSpace A]
  [IsTopologicalRing A] [UniformSpace B] [IsUniformAddGroup B] [NonarchimedeanRing B]
  [CompleteSpace B] [T0Space B] [IsAdicHom (algebraMap A B)]

/-- Semilinear universal descent out of `ContinuousKaehlerDifferential A B`: any additive
homomorphism `f : ideal A B →+ M` satisfying `f (inl b * z) = σ b • f z` and vanishing on
`ideal A B ^ 2` descends to a `σ`-semilinear map `Ωᶜ[B⁄A] →ₛₗ[σ] M`. -/
noncomputable def liftFromIdeal {B' M : Type*} [CommRing B'] [AddCommGroup M] [Module B' M]
    (σ : B →+* B') (f : ideal A B →+ M)
    (hf_smul : ∀ (b : B) (z : ideal A B),
      f ⟨CompletedTensor.inl A B B b * z.val, Ideal.mul_mem_left _ _ z.property⟩ = σ b • f z)
    (hf_sq : ∀ z : ideal A B, (z.val : CompletedTensor A B B) ∈ ideal A B ^ 2 → f z = 0) :
    ContinuousKaehlerDifferential A B →ₛₗ[σ] M :=
  let hker : (fromIdeal A B).toAddMonoidHom.ker ≤ f.ker :=
    fun z hz ↦ hf_sq z (fromIdeal_eq_zero_iff.mp hz)
  let eAdd : (ideal A B).toAddSubgroup ⧸ (fromIdeal A B).toAddMonoidHom.ker ≃+
      ContinuousKaehlerDifferential A B :=
    QuotientAddGroup.quotientKerEquivOfSurjective (fromIdeal A B).toAddMonoidHom
      (fromIdeal_surjective A B)
  let LAdd : ContinuousKaehlerDifferential A B →+ M :=
    (QuotientAddGroup.lift (fromIdeal A B).toAddMonoidHom.ker f hker).comp
      eAdd.symm.toAddMonoidHom
  { toFun := LAdd
    map_add' := LAdd.map_add
    map_smul' := fun b ω ↦ by
      obtain ⟨z, rfl⟩ := fromIdeal_surjective A B ω
      have happ : ∀ u : ideal A B, LAdd (fromIdeal A B u) = f u := fun u ↦ by
        have he : eAdd.symm (fromIdeal A B u) =
            QuotientAddGroup.mk' (fromIdeal A B).toAddMonoidHom.ker u := by
          apply eAdd.injective
          rw [AddEquiv.apply_symm_apply]
          rfl
        change QuotientAddGroup.lift _ f hker (eAdd.symm (fromIdeal A B u)) = f u
        rw [he]
        rfl
      rw [← inl_smul, ← map_smul, happ, happ]
      exact hf_smul b z }

/-- Evaluating `liftFromIdeal` on `fromIdeal A B z` recovers `f z`. -/
@[simp]
theorem liftFromIdeal_fromIdeal {B' M : Type*} [CommRing B'] [AddCommGroup M] [Module B' M]
    (σ : B →+* B') (f : ideal A B →+ M)
    (hf_smul : ∀ (b : B) (z : ideal A B),
      f ⟨CompletedTensor.inl A B B b * z.val, Ideal.mul_mem_left _ _ z.property⟩ = σ b • f z)
    (hf_sq : ∀ z : ideal A B, (z.val : CompletedTensor A B B) ∈ ideal A B ^ 2 → f z = 0)
    (z : ideal A B) :
    liftFromIdeal A B σ f hf_smul hf_sq (fromIdeal A B z) = f z := by
  let hker : (fromIdeal A B).toAddMonoidHom.ker ≤ f.ker :=
    fun u hu ↦ hf_sq u (fromIdeal_eq_zero_iff.mp hu)
  let eAdd := QuotientAddGroup.quotientKerEquivOfSurjective (fromIdeal A B).toAddMonoidHom
    (fromIdeal_surjective A B)
  have he : eAdd.symm (fromIdeal A B z) =
      QuotientAddGroup.mk' (fromIdeal A B).toAddMonoidHom.ker z := by
    apply eAdd.injective
    rw [AddEquiv.apply_symm_apply]
    rfl
  change QuotientAddGroup.lift _ f hker (eAdd.symm (fromIdeal A B z)) = f z
  rw [he]
  rfl

/-- Multiplication `m_{B/A} : B ⊗̂_A B →+* B` is surjective, with section `inl A B B`. -/
theorem mulRingHom_surjective : Function.Surjective (mulRingHom A B) :=
  fun b ↦ ⟨inl A B B b, mulRingHom_inl A B b⟩

/-- `ideal A B` coincides as an ideal with `RingHom.ker (mulRingHom A B)`. -/
theorem ideal_eq_ker_mulRingHom : ideal A B = RingHom.ker (mulRingHom A B) :=
  Ideal.ext fun _ ↦ mem_ideal_iff

/-- The left coprojection `inl : B →+* B ⊗̂_A B` induces a canonical ring isomorphism
`B ≃+* (B ⊗̂_A B) ⧸ I_{B/A}` inverse to the quotient lift of `m_{B/A}`. -/
@[expose]
noncomputable def quotientIdealEquiv :
    B ≃+* (CompletedTensor A B B ⧸ ideal A B) :=
  (RingHom.quotientKerEquivOfSurjective (mulRingHom_surjective A B)).symm.trans
    (Ideal.quotEquivOfEq (ideal_eq_ker_mulRingHom A B).symm)

/-- Unfolding equation for `quotientIdealEquiv`. -/
theorem quotientIdealEquiv_def :
    quotientIdealEquiv A B =
      (RingHom.quotientKerEquivOfSurjective (mulRingHom_surjective A B)).symm.trans
        (Ideal.quotEquivOfEq (ideal_eq_ker_mulRingHom A B).symm) :=
  rfl

/-- The inverse `(quotientIdealEquiv A B).symm` sends the class of `z` modulo `I_{B/A}` to
`mulRingHom A B z`. -/
@[simp]
theorem quotientIdealEquiv_symm_mk (z : CompletedTensor A B B) :
    (quotientIdealEquiv A B).symm (Ideal.Quotient.mk (ideal A B) z) = mulRingHom A B z := by
  rw [quotientIdealEquiv_def, RingEquiv.symm_trans_apply, Ideal.quotEquivOfEq_symm,
    Ideal.quotEquivOfEq_mk]
  rfl

/-- `quotientIdealEquiv A B` sends `b : B` to the class of `inl A B B b` modulo `I_{B/A}`. -/
@[simp]
theorem quotientIdealEquiv_apply (b : B) :
    quotientIdealEquiv A B b = Ideal.Quotient.mk (ideal A B) (inl A B B b) := by
  apply (quotientIdealEquiv A B).symm.injective
  rw [RingEquiv.symm_apply_apply, quotientIdealEquiv_symm_mk, mulRingHom_inl]

/-- Continuous additive retraction `z ↦ z - inl(m_{B/A}(z))` of `B ⊗̂_A B` onto the completed
diagonal ideal `I_{B/A}`. -/
@[expose]
noncomputable def toIdealRetraction (z : CompletedTensor A B B) : ideal A B :=
  ⟨z - inl A B B (mulRingHom A B z), by simp⟩

/-- Unfolding equation for `toIdealRetraction`. -/
theorem toIdealRetraction_def (z : CompletedTensor A B B) :
    toIdealRetraction A B z = ⟨z - inl A B B (mulRingHom A B z), by simp⟩ :=
  rfl

/-- Underlying element of `toIdealRetraction A B z` in `B ⊗̂_A B`. -/
@[simp]
theorem coe_toIdealRetraction (z : CompletedTensor A B B) :
    (toIdealRetraction A B z : CompletedTensor A B B) = z - inl A B B (mulRingHom A B z) :=
  rfl

/-- `toIdealRetraction A B` fixes elements already belonging to `ideal A B`. -/
theorem toIdealRetraction_of_mem {z : CompletedTensor A B B} (hz : z ∈ ideal A B) :
    toIdealRetraction A B z = ⟨z, hz⟩ := by
  ext
  simp [mem_ideal_iff.mp hz]

/-- The diagonal retraction `toIdealRetraction A B : B ⊗̂_A B → I_{B/A}` is continuous. -/
theorem continuous_toIdealRetraction : Continuous (toIdealRetraction A B) :=
  (continuous_id.sub ((continuous_inl A B B).comp (continuous_mulRingHom A B))).subtype_mk _

/-- The canonical map of diagonal ideals `KaehlerDifferential.ideal A B → ideal A B` induced by
`toCompletion A B B : B ⊗[A] B →+* B ⊗̂_A B`. -/
@[expose]
noncomputable def idealFromKaehler (x : KaehlerDifferential.ideal A B) : ideal A B :=
  ⟨toCompletion A B B x, by simpa using RingHom.mem_ker.mp x.property⟩

/-- Unfolding equation for `idealFromKaehler`. -/
theorem idealFromKaehler_def (x : KaehlerDifferential.ideal A B) :
    idealFromKaehler A B x = ⟨toCompletion A B B x, by simpa using RingHom.mem_ker.mp x.property⟩ :=
  rfl

/-- Coercing `idealFromKaehler A B x` to `B ⊗̂_A B` yields `toCompletion A B B x`. -/
@[simp]
theorem coe_idealFromKaehler (x : KaehlerDifferential.ideal A B) :
    (idealFromKaehler A B x : CompletedTensor A B B) = toCompletion A B B x :=
  rfl

/-- **Density of the algebraic diagonal ideal in the completed diagonal ideal**: the image of
`ker(B ⊗[A] B → B)` under `toCompletion A B B` is dense in `I_{B/A}` for the subspace topology. -/
theorem denseRange_idealFromKaehler : DenseRange (idealFromKaehler A B) := by
  have hsurj : Function.Surjective (toIdealRetraction A B) :=
    fun z ↦ ⟨z.val, toIdealRetraction_of_mem A B z.property⟩
  have hdense : DenseRange (toIdealRetraction A B ∘ toCompletion A B B) :=
    hsurj.denseRange.comp (denseRange_toCompletion A B B) (continuous_toIdealRetraction A B)
  refine hdense.mono ?_
  rintro _ ⟨x, rfl⟩
  let x' : KaehlerDifferential.ideal A B :=
    ⟨x - (Algebra.TensorProduct.lmul' A x) ⊗ₜ[A] (1 : B), by
      rw [RingHom.mem_ker, map_sub, AlgHom.coe_toRingHom, Algebra.TensorProduct.lmul'_apply_tmul,
        mul_one, sub_self]⟩
  refine ⟨x', ?_⟩
  ext
  have h1 : toCompletion A B B ((Algebra.TensorProduct.lmul' A x) ⊗ₜ[A] (1 : B)) =
      inl A B B (Algebra.TensorProduct.lmul' A x) := by
    rw [toCompletion_tmul, map_one, mul_one]
  simp [x', h1]

/-- Set-level formulation of `denseRange_idealFromKaehler`: `toCompletion A B B` maps the algebraic
diagonal ideal to a subset whose closure in `B ⊗̂_A B` is `I_{B/A}`. -/
theorem closure_image_kaehlerIdeal :
    closure (toCompletion A B B '' (KaehlerDifferential.ideal A B : Set (B ⊗[A] B))) =
      (ideal A B : Set (CompletedTensor A B B)) := by
  refine Set.Subset.antisymm (closure_minimal ?_ (isClosed_ideal A B)) fun z hz ↦ ?_
  · rintro _ ⟨x, hx, rfl⟩
    simpa using RingHom.mem_ker.mp hx
  · rw [mem_closure_iff]
    intro U hU hzU
    have hz_cl : (⟨z, hz⟩ : ideal A B) ∈ closure (Set.range (idealFromKaehler A B)) :=
      denseRange_idealFromKaehler A B ⟨z, hz⟩
    obtain ⟨y, hyU, x, rfl⟩ := mem_closure_iff.mp hz_cl
      ((Subtype.val : ideal A B → CompletedTensor A B B) ⁻¹' U)
      (hU.preimage continuous_subtypeVal) hzU
    exact ⟨toCompletion A B B x, hyU, x.val, x.property, rfl⟩

end UniversalLift

section DerivationLift

private noncomputable def derivationGraphHom
    {A B N : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup N] [Module A N] [Module B N]
    (δ : Derivation A B N) :
    @RingHom B (TrivSqZeroExt B N) _
      (@TrivSqZeroExt.commRing B N _ _ _ (TrivSqZeroExt.symmOpModule B N)
        (TrivSqZeroExt.isCentralScalar_symmOpModule B N)
          ).toCommSemiring.toSemiring.toNonAssocSemiring := by
  let _ := TrivSqZeroExt.symmOpModule B N
  have _ := TrivSqZeroExt.isCentralScalar_symmOpModule B N
  exact
    { toFun := fun b ↦ (b, δ b)
      map_one' := TrivSqZeroExt.ext rfl δ.map_one_eq_zero
      map_mul' := fun b₁ b₂ ↦ TrivSqZeroExt.ext rfl (by
        change δ (b₁ * b₂) = b₁ • δ b₂ + b₂ • δ b₁
        rw [δ.leibniz, add_comm])
      map_zero' := TrivSqZeroExt.ext rfl δ.map_zero
      map_add' := fun b₁ b₂ ↦ TrivSqZeroExt.ext rfl (δ.map_add b₁ b₂) }

@[simp]
private theorem fst_derivationGraphHom
    {A B N : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup N] [Module A N] [Module B N]
    (δ : Derivation A B N) (b : B) :
    (derivationGraphHom δ b).fst = b :=
  rfl

@[simp]
private theorem snd_derivationGraphHom
    {A B N : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup N] [Module A N] [Module B N]
    (δ : Derivation A B N) (b : B) :
    (derivationGraphHom δ b).snd = δ b :=
  rfl

private theorem continuous_derivationGraphHom
    {A B N : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup N] [Module A N] [Module B N]
    [TopologicalSpace B] [TopologicalSpace N] {δ : Derivation A B N} (hδ : Continuous δ) :
    Continuous (derivationGraphHom δ) :=
  continuous_id.prodMk hδ

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [TopologicalSpace A]
  [IsTopologicalRing A] [UniformSpace B] [IsUniformAddGroup B] [NonarchimedeanRing B]
  [CompleteSpace B] [T0Space B] [IsAdicHom (algebraMap A B)]

variable {M : Type*} [AddCommGroup M] [Module A M] [Module B M]
  [UniformSpace M] [IsUniformAddGroup M] [NonarchimedeanAddGroup M] [CompleteSpace M] [T0Space M]
  [ContinuousSMul B M]

private noncomputable def completedTensorToSqZero {δ : Derivation A B M} (hδ : Continuous δ) :
    @RingHom (CompletedTensor A B B) (TrivSqZeroExt B M) _
      (@TrivSqZeroExt.commRing B M _ _ _ (TrivSqZeroExt.symmOpModule B M)
        (TrivSqZeroExt.isCentralScalar_symmOpModule B M)
          ).toCommSemiring.toSemiring.toNonAssocSemiring := by
  let _ := TrivSqZeroExt.symmOpModule B M
  have _ := TrivSqZeroExt.isCentralScalar_symmOpModule B M
  have _ := TrivSqZeroExt.continuousSMul_symmOpModule B M
  exact CompletedTensor.lift (TrivSqZeroExt.inlHom B M) (derivationGraphHom δ)
    (RingHom.ext fun a ↦ TrivSqZeroExt.ext rfl (δ.map_algebraMap a).symm)
    TrivSqZeroExt.continuous_inl (continuous_derivationGraphHom hδ)

private theorem completedTensorToSqZero_inl {δ : Derivation A B M} (hδ : Continuous δ) (b : B) :
    completedTensorToSqZero hδ (inl A B B b) = TrivSqZeroExt.inl b := by
  let _ := TrivSqZeroExt.symmOpModule B M
  have _ := TrivSqZeroExt.isCentralScalar_symmOpModule B M
  have _ := TrivSqZeroExt.continuousSMul_symmOpModule B M
  exact CompletedTensor.lift_inl _ _ _ _ _ b

private theorem completedTensorToSqZero_inr {δ : Derivation A B M} (hδ : Continuous δ) (b : B) :
    completedTensorToSqZero hδ (inr A B B b) = derivationGraphHom δ b := by
  let _ := TrivSqZeroExt.symmOpModule B M
  have _ := TrivSqZeroExt.isCentralScalar_symmOpModule B M
  have _ := TrivSqZeroExt.continuousSMul_symmOpModule B M
  exact CompletedTensor.lift_inr _ _ _ _ _ b

private theorem continuous_completedTensorToSqZero {δ : Derivation A B M} (hδ : Continuous δ) :
    Continuous (completedTensorToSqZero hδ) := by
  let _ := TrivSqZeroExt.symmOpModule B M
  have _ := TrivSqZeroExt.isCentralScalar_symmOpModule B M
  have _ := TrivSqZeroExt.continuousSMul_symmOpModule B M
  exact CompletedTensor.continuous_lift _ _ _ _ _

private theorem fst_completedTensorToSqZero {δ : Derivation A B M} (hδ : Continuous δ)
    (z : CompletedTensor A B B) :
    (completedTensorToSqZero hδ z).fst = mulRingHom A B z := by
  let _ := TrivSqZeroExt.symmOpModule B M
  have _ := TrivSqZeroExt.isCentralScalar_symmOpModule B M
  have _ := TrivSqZeroExt.continuousSMul_symmOpModule B M
  let fstRingHom : TrivSqZeroExt B M →+* B := (TrivSqZeroExt.fstHom B B M).toRingHom
  have heq : fstRingHom.comp (completedTensorToSqZero hδ) = mulRingHom A B := by
    refine CompletedTensor.hom_ext
      (TrivSqZeroExt.continuous_fst.comp (continuous_completedTensorToSqZero hδ))
      (continuous_mulRingHom A B) ?_ ?_
    · ext b
      change (completedTensorToSqZero hδ (inl A B B b)).fst = mulRingHom A B (inl A B B b)
      rw [completedTensorToSqZero_inl, TrivSqZeroExt.fst_inl, mulRingHom_inl]
    · ext b
      change (completedTensorToSqZero hδ (inr A B B b)).fst = mulRingHom A B (inr A B B b)
      rw [completedTensorToSqZero_inr, fst_derivationGraphHom, mulRingHom_inr]
  exact RingHom.congr_fun heq z

private theorem snd_completedTensorToSqZero_mul_of_mem_left {δ : Derivation A B M}
    (hδ : Continuous δ) (x : CompletedTensor A B B) (z : ideal A B) :
    (completedTensorToSqZero hδ (x * z.val)).snd =
      mulRingHom A B x • (completedTensorToSqZero hδ z.val).snd := by
  let _ := TrivSqZeroExt.symmOpModule B M
  have _ := TrivSqZeroExt.isCentralScalar_symmOpModule B M
  rw [map_mul, TrivSqZeroExt.snd_mul, fst_completedTensorToSqZero hδ x,
    fst_completedTensorToSqZero hδ z.val, mem_ideal_iff.mp z.property]
  change mulRingHom A B x • (completedTensorToSqZero hδ z.val).snd +
    (0 : B) • (completedTensorToSqZero hδ x).snd = _
  rw [zero_smul, add_zero]

private theorem snd_completedTensorToSqZero_eq_zero_of_mem_sq {δ : Derivation A B M}
    (hδ : Continuous δ) {z : CompletedTensor A B B} (hz : z ∈ ideal A B ^ 2) :
    (completedTensorToSqZero hδ z).snd = 0 := by
  let _ := TrivSqZeroExt.symmOpModule B M
  have _ := TrivSqZeroExt.isCentralScalar_symmOpModule B M
  rw [pow_two] at hz
  refine Submodule.mul_induction_on hz (fun x hx y hy ↦ ?_) (fun x y hx hy ↦ ?_)
  · rw [snd_completedTensorToSqZero_mul_of_mem_left hδ x ⟨y, hy⟩, mem_ideal_iff.mp hx, zero_smul]
  · change (completedTensorToSqZero hδ (x + y)).snd = 0
    rw [map_add, TrivSqZeroExt.snd_add, hx, hy, add_zero]

/-- **Universal derivation lift on `Ωᶜ[B⁄A]`**: every continuous `A`-derivation `δ : B → M` into a
complete Hausdorff nonarchimedean topological `B`-module factors through a canonical `B`-linear map
`Ωᶜ[B⁄A] →ₗ[B] M` whose composite with `fromIdeal A B : I_{B/A} → Ωᶜ[B⁄A]` is continuous for the
subspace topology on `I_{B/A}`. -/
noncomputable def lift {δ : Derivation A B M} (hδ : Continuous δ) :
    ContinuousKaehlerDifferential A B →ₗ[B] M :=
  liftFromIdeal A B (RingHom.id B)
    (AddMonoidHom.mk' (fun z : ideal A B ↦ (completedTensorToSqZero hδ z.val).snd) fun z₁ z₂ ↦ by
      let _ := TrivSqZeroExt.symmOpModule B M
      have _ := TrivSqZeroExt.isCentralScalar_symmOpModule B M
      change (completedTensorToSqZero hδ (z₁.val + z₂.val)).snd = _
      rw [map_add, TrivSqZeroExt.snd_add])
    (fun b z ↦ by
      simp only [RingHom.id_apply, AddMonoidHom.mk'_apply]
      rw [snd_completedTensorToSqZero_mul_of_mem_left hδ (inl A B B b) z, mulRingHom_inl])
    (fun z hz ↦ by
      simp only [AddMonoidHom.mk'_apply]
      exact snd_completedTensorToSqZero_eq_zero_of_mem_sq hδ hz)

private theorem lift_fromIdeal_eq_snd {δ : Derivation A B M} (hδ : Continuous δ) (z : ideal A B) :
    lift hδ (fromIdeal A B z) = (completedTensorToSqZero hδ z.val).snd := by
  dsimp only [lift]
  rw [liftFromIdeal_fromIdeal]
  rfl

/-- The composite `lift hδ ∘ fromIdeal A B : I_{B/A} → M` is continuous for the subspace topology
of `I_{B/A} ⊆ B ⊗̂_A B`. -/
theorem continuous_lift_comp_fromIdeal {δ : Derivation A B M} (hδ : Continuous δ) :
    Continuous (fun z : ideal A B ↦ lift hδ (fromIdeal A B z)) := by
  have heq : (fun z : ideal A B ↦ lift hδ (fromIdeal A B z)) =
      TrivSqZeroExt.snd ∘ ⇑(completedTensorToSqZero hδ) ∘ Subtype.val :=
    funext (lift_fromIdeal_eq_snd hδ)
  rw [heq]
  exact TrivSqZeroExt.continuous_snd.comp
    ((continuous_completedTensorToSqZero hδ).comp continuous_subtypeVal)

/-- `lift hδ` sends `D A B b` to `δ b` for every `b : B`. -/
@[simp]
theorem lift_D {δ : Derivation A B M} (hδ : Continuous δ) (b : B) :
    lift hδ (D A B b) = δ b := by
  let _ := TrivSqZeroExt.symmOpModule B M
  have _ := TrivSqZeroExt.isCentralScalar_symmOpModule B M
  rw [D_apply, lift_fromIdeal_eq_snd]
  change (completedTensorToSqZero hδ (inr A B B b - inl A B B b)).snd = δ b
  rw [map_sub, TrivSqZeroExt.snd_sub, completedTensorToSqZero_inr, completedTensorToSqZero_inl,
    snd_derivationGraphHom, TrivSqZeroExt.snd_inl, sub_zero]

/-- Precomposing `lift hδ` with the comparison map `fromKaehler A B` recovers the algebraic
Kähler differential lift `δ.liftKaehlerDifferential`. -/
@[simp]
theorem lift_comp_fromKaehler [IsScalarTower A B M] {δ : Derivation A B M} (hδ : Continuous δ) :
    (lift hδ).comp (fromKaehler A B) = δ.liftKaehlerDifferential := by
  apply Derivation.liftKaehlerDifferential_unique
  ext b
  simp

/-- Two `B`-linear maps `Ωᶜ[B⁄A] →ₗ[B] N` into a Hausdorff space `N` whose composites with
`fromIdeal A B` are continuous on `I_{B/A}` and that agree on `D A B` are equal. -/
theorem hom_ext {N : Type*} [AddCommGroup N] [Module B N] [TopologicalSpace N] [T2Space N]
    {L₁ L₂ : ContinuousKaehlerDifferential A B →ₗ[B] N}
    (h₁ : Continuous (fun z : ideal A B ↦ L₁ (fromIdeal A B z)))
    (h₂ : Continuous (fun z : ideal A B ↦ L₂ (fromIdeal A B z)))
    (hD : ∀ b : B, L₁ (D A B b) = L₂ (D A B b)) : L₁ = L₂ := by
  have hK : L₁.comp (fromKaehler A B) = L₂.comp (fromKaehler A B) := by
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨f, rfl⟩ := KaehlerDifferential.linearCombination_surjective A B x
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp [map_add, hf, hg]
    | single b c => simp [hD b]
  have hId : (fun z : ideal A B ↦ L₁ (fromIdeal A B z)) =
      (fun z : ideal A B ↦ L₂ (fromIdeal A B z)) := by
    refine DenseRange.equalizer (denseRange_idealFromKaehler A B) h₁ h₂ (funext fun x ↦ ?_)
    have hx := LinearMap.congr_fun hK (KaehlerDifferential.fromIdeal A B x)
    simp only [LinearMap.comp_apply, fromKaehler_fromIdeal] at hx
    exact hx
  refine LinearMap.ext fun ω ↦ ?_
  obtain ⟨z, rfl⟩ := fromIdeal_surjective A B ω
  exact congrFun hId z

/-- **Universal property of `Ωᶜ[B⁄A]`**: for every continuous `A`-derivation `δ : B → M` into a
complete Hausdorff nonarchimedean topological `B`-module, there exists a unique `B`-linear map
`L : Ωᶜ[B⁄A] →ₗ[B] M` such that `L ∘ fromIdeal A B` is continuous on `I_{B/A}` and `L (D A B b) =
δ b` for all `b ∈ B`. -/
theorem existsUnique_lift {δ : Derivation A B M} (hδ : Continuous δ) :
    ∃! L : ContinuousKaehlerDifferential A B →ₗ[B] M,
      Continuous (fun z : ideal A B ↦ L (fromIdeal A B z)) ∧
        ∀ b : B, L (D A B b) = δ b := by
  refine ⟨lift hδ, ⟨continuous_lift_comp_fromIdeal hδ, lift_D hδ⟩, ?_⟩
  rintro L ⟨hLc, hLD⟩
  exact hom_ext hLc (continuous_lift_comp_fromIdeal hδ) fun b ↦ (hLD b).trans (lift_D hδ b).symm

end DerivationLift

/-! ### Functoriality along commutative squares -/

section Functoriality

variable {A B A' B' A'' B'' : Type*}
  [CommRing A] [CommRing B] [CommRing A'] [CommRing B'] [CommRing A''] [CommRing B'']
  [Algebra A B] [Algebra A' B'] [Algebra A'' B'']
  [TopologicalSpace A] [IsTopologicalRing A]
  [TopologicalSpace A'] [IsTopologicalRing A']
  [TopologicalSpace A''] [IsTopologicalRing A'']
  [UniformSpace B] [IsUniformAddGroup B] [NonarchimedeanRing B] [CompleteSpace B] [T0Space B]
  [UniformSpace B'] [IsUniformAddGroup B'] [NonarchimedeanRing B'] [CompleteSpace B'] [T0Space B']
  [UniformSpace B''] [IsUniformAddGroup B''] [NonarchimedeanRing B''] [CompleteSpace B'']
  [T0Space B'']
  [IsAdicHom (algebraMap A B)] [IsAdicHom (algebraMap A' B')] [IsAdicHom (algebraMap A'' B'')]

/-- Naturality of `CompletedTensor.mulRingHom` along a commutative square `(α : A →+* A', φ : B →+*
B')` with `φ` continuous. -/
theorem mulRingHom_comp_map (α : A →+* A') (φ : B →+* B')
    (hsq : φ.comp (algebraMap A B) = (algebraMap A' B').comp α) (hφ : Continuous φ) :
    (mulRingHom A' B').comp (CompletedTensor.map α φ φ hsq hsq hφ hφ) =
      φ.comp (mulRingHom A B) := by
  refine CompletedTensor.hom_ext
    ((continuous_mulRingHom A' B').comp (CompletedTensor.continuous_map ..))
    (hφ.comp (continuous_mulRingHom A B)) ?_ ?_
  · ext b; simp
  · ext b; simp

/-- Pointwise naturality of `CompletedTensor.mulRingHom` along `CompletedTensor.map`. -/
theorem mulRingHom_map_apply (α : A →+* A') (φ : B →+* B')
    (hsq : φ.comp (algebraMap A B) = (algebraMap A' B').comp α) (hφ : Continuous φ)
    (z : CompletedTensor A B B) :
    mulRingHom A' B' (CompletedTensor.map α φ φ hsq hsq hφ hφ z) =
      φ (mulRingHom A B z) :=
  RingHom.congr_fun (mulRingHom_comp_map α φ hsq hφ) z

/-- The completed tensor map `B ⊗̂_A B →+* B' ⊗̂_{A'} B'` carries `I_{B/A}` into `I_{B'/A'}`. -/
theorem map_mem_ideal (α : A →+* A') (φ : B →+* B')
    (hsq : φ.comp (algebraMap A B) = (algebraMap A' B').comp α) (hφ : Continuous φ)
    {z : CompletedTensor A B B} (hz : z ∈ ideal A B) :
    CompletedTensor.map α φ φ hsq hsq hφ hφ z ∈ ideal A' B' := by
  rw [mem_ideal_iff, mulRingHom_map_apply, mem_ideal_iff.mp hz, map_zero]

/-- Compatibility of `ContinuousKaehlerDifferential.mapSemilinear` with the algebraic Kähler
differential comparison `fromKaehler` along a scalar tower square. -/
theorem mapSemilinear_fromKaehler [Algebra A A'] [Algebra B B'] [Algebra A B']
    [IsScalarTower A B B'] [IsScalarTower A A' B'] (hφ : Continuous (algebraMap B B'))
    (x : Ω[B⁄A]) :
    mapSemilinear (algebraMap A A') (algebraMap B B')
        (by rw [← IsScalarTower.algebraMap_eq A B B', ← IsScalarTower.algebraMap_eq A A' B'])
        hφ (fromKaehler A B x) =
      fromKaehler A' B' (KaehlerDifferential.map A A' B B' x) := by
  obtain ⟨f, rfl⟩ := KaehlerDifferential.linearCombination_surjective A B x
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single b c =>
    simp only [Finsupp.linearCombination_single, map_smulₛₗ, fromKaehler_D, mapSemilinear_D,
      KaehlerDifferential.map_D, RingHom.id_apply]
    have hsmul : c • KaehlerDifferential.D A' B' (algebraMap B B' b) =
        algebraMap B B' c • KaehlerDifferential.D A' B' (algebraMap B B' b) :=
      (IsScalarTower.algebraMap_smul B' c _).symm
    rw [hsmul, LinearMap.map_smul, fromKaehler_D]

/-- `ContinuousKaehlerDifferential.mapSemilinear` sends the identity square to `LinearMap.id`. -/
theorem mapSemilinear_id_eq :
    mapSemilinear (RingHom.id A) (RingHom.id B) rfl continuous_id =
      LinearMap.id :=
  LinearMap.ext mapSemilinear_id

/-- Semilinear isomorphism `Ωᶜ[B⁄A] ≃ₛₗ[eB] Ωᶜ[B'⁄A']` induced by a ring isomorphism `eA : A ≃+* A'`
and a topological ring isomorphism `eB : B ≃+* B'` commuting with the structure maps. -/
@[expose]
noncomputable def mapCongr (eA : A ≃+* A') (eB : B ≃+* B')
    (hsq : (eB : B →+* B').comp (algebraMap A B) = (algebraMap A' B').comp (eA : A →+* A'))
    (heB : Continuous eB) (heB_symm : Continuous eB.symm) :
    @LinearEquiv B B' _ _ (eB : B →+* B') (eB.symm : B' →+* B)
      (RingHomInvPair.of_ringEquiv eB) (RingHomInvPair.of_ringEquiv_symm eB)
      (ContinuousKaehlerDifferential A B) (ContinuousKaehlerDifferential A' B') _ _ _ _ :=
  let _ := RingHomInvPair.of_ringEquiv eB
  let _ := RingHomInvPair.of_ringEquiv_symm eB
  have hsq_symm :
      (eB.symm : B' →+* B).comp (algebraMap A' B') =
        (algebraMap A B).comp (eA.symm : A' →+* A) := by
    ext a'
    apply eB.injective
    have ha := RingHom.congr_fun hsq (eA.symm a')
    simpa [RingHom.comp_apply] using ha.symm
  have heB' : Continuous (eB : B →+* B') := heB
  have heB_symm' : Continuous (eB.symm : B' →+* B) := heB_symm
  { __ := mapSemilinear (eA : A →+* A') (eB : B →+* B') hsq heB'
    invFun := mapSemilinear (eA.symm : A' →+* A) (eB.symm : B' →+* B) hsq_symm heB_symm'
    left_inv := fun ω ↦ by
      change mapSemilinear (eA.symm : A' →+* A) (eB.symm : B' →+* B) hsq_symm heB_symm'
        (mapSemilinear (eA : A →+* A') (eB : B →+* B') hsq heB' ω) = ω
      rw [mapSemilinear_comp]
      have hA_id : (eA.symm : A' →+* A).comp (eA : A →+* A') = RingHom.id A := by ext; simp
      have hB_id : (eB.symm : B' →+* B).comp (eB : B →+* B') = RingHom.id B := by ext; simp
      obtain ⟨z, rfl⟩ := fromIdeal_surjective A B ω
      rw [mapSemilinear_fromIdeal]
      have hF : CompletedTensor.map ((eA.symm : A' →+* A).comp (eA : A →+* A'))
          ((eB.symm : B' →+* B).comp (eB : B →+* B'))
          ((eB.symm : B' →+* B).comp (eB : B →+* B'))
          (by rw [hA_id, hB_id, RingHom.id_comp, RingHom.comp_id])
          (by rw [hA_id, hB_id, RingHom.id_comp, RingHom.comp_id])
          (heB_symm'.comp heB') (heB_symm'.comp heB') = RingHom.id (CompletedTensor A B B) := by
        symm
        refine (CompletedTensor.eq_map_iff
          (f := RingHom.id (CompletedTensor A B B)) continuous_id).mpr ⟨?_, ?_⟩ <;>
          (ext b; simp)
      congr 1; ext
      exact RingHom.congr_fun hF z.val
    right_inv := fun ω' ↦ by
      change mapSemilinear (eA : A →+* A') (eB : B →+* B') hsq heB'
        (mapSemilinear (eA.symm : A' →+* A) (eB.symm : B' →+* B) hsq_symm heB_symm' ω') = ω'
      rw [mapSemilinear_comp]
      have hA_id : (eA : A →+* A').comp (eA.symm : A' →+* A) = RingHom.id A' := by ext; simp
      have hB_id : (eB : B →+* B').comp (eB.symm : B' →+* B) = RingHom.id B' := by ext; simp
      obtain ⟨z, rfl⟩ := fromIdeal_surjective A' B' ω'
      rw [mapSemilinear_fromIdeal]
      have hF : CompletedTensor.map ((eA : A →+* A').comp (eA.symm : A' →+* A))
          ((eB : B →+* B').comp (eB.symm : B' →+* B))
          ((eB : B →+* B').comp (eB.symm : B' →+* B))
          (by rw [hA_id, hB_id, RingHom.id_comp, RingHom.comp_id])
          (by rw [hA_id, hB_id, RingHom.id_comp, RingHom.comp_id])
          (heB'.comp heB_symm') (heB'.comp heB_symm') = RingHom.id (CompletedTensor A' B' B') := by
        symm
        refine (CompletedTensor.eq_map_iff
          (f := RingHom.id (CompletedTensor A' B' B')) continuous_id).mpr ⟨?_, ?_⟩ <;>
          (ext b; simp)
      congr 1; ext
      exact RingHom.congr_fun hF z.val }

/-- The forward linear map of `mapCongr eA eB` is
`ContinuousKaehlerDifferential.mapSemilinear eA eB`. -/
theorem mapCongr_toLinearMap (eA : A ≃+* A') (eB : B ≃+* B')
    (hsq : (eB : B →+* B').comp (algebraMap A B) = (algebraMap A' B').comp (eA : A →+* A'))
    (heB : Continuous eB) (heB_symm : Continuous eB.symm) :
    let _ := RingHomInvPair.of_ringEquiv eB
    let _ := RingHomInvPair.of_ringEquiv_symm eB
    (mapCongr eA eB hsq heB heB_symm).toLinearMap =
      mapSemilinear (eA : A →+* A') (eB : B →+* B') hsq heB :=
  rfl

/-- The inverse linear map of `mapCongr eA eB` is
`ContinuousKaehlerDifferential.mapSemilinear eA.symm eB.symm`. -/
theorem mapCongr_symm_toLinearMap (eA : A ≃+* A') (eB : B ≃+* B')
    (hsq : (eB : B →+* B').comp (algebraMap A B) = (algebraMap A' B').comp (eA : A →+* A'))
    (heB : Continuous eB) (heB_symm : Continuous eB.symm) :
    let _ := RingHomInvPair.of_ringEquiv eB
    let _ := RingHomInvPair.of_ringEquiv_symm eB
    (mapCongr eA eB hsq heB heB_symm).symm.toLinearMap =
      mapSemilinear (eA.symm : A' →+* A) (eB.symm : B' →+* B)
        (by
          ext a'
          apply eB.injective
          have ha := RingHom.congr_fun hsq (eA.symm a')
          simpa [RingHom.comp_apply] using ha.symm)
        heB_symm :=
  rfl

end Functoriality

end ContinuousKaehlerDifferential

/-! ### Base-ring invariance of completed tensor rings and continuous differentials -/

namespace CompletedTensor

section BaseRingInvariance

variable (A A' B : Type*) [CommRing A] [CommRing A'] [CommRing B]
  [Algebra A A'] [Algebra A B] [Algebra A' B] [IsScalarTower A A' B]
  [TopologicalSpace A] [IsTopologicalRing A]
  [TopologicalSpace A'] [IsTopologicalRing A']
  [UniformSpace B] [IsUniformAddGroup B] [NonarchimedeanRing B] [CompleteSpace B] [T0Space B]
  [IsAdicHom (algebraMap A B)] [IsAdicHom (algebraMap A' B)]

omit [IsUniformAddGroup B] [CompleteSpace B] [T0Space B] in
/-- Whenever `(inl A B B) ∘ algebraMap A' B = (inr A B B) ∘ algebraMap A' B`, the canonical map
`B ⊗̂_A B →+* B ⊗̂_{A'} B` is a topological ring isomorphism. -/
@[expose]
noncomputable def baseChangeRingEquivOfEq
    (heq : (inl A B B).comp (algebraMap A' B) = (inr A B B).comp (algebraMap A' B)) :
    CompletedTensor A B B ≃+* CompletedTensor A' B B :=
  let F : CompletedTensor A B B →+* CompletedTensor A' B B :=
    map (algebraMap A A') (RingHom.id B) (RingHom.id B)
      (by rw [RingHom.id_comp, ← IsScalarTower.algebraMap_eq])
      (by rw [RingHom.id_comp, ← IsScalarTower.algebraMap_eq])
      continuous_id continuous_id
  let G : CompletedTensor A' B B →+* CompletedTensor A B B :=
    lift (inl A B B) (inr A B B) heq (continuous_inl A B B) (continuous_inr A B B)
  RingEquiv.ofRingHom F G
    (hom_ext ((continuous_map ..).comp (continuous_lift ..)) continuous_id
      (by ext b; simp [F, G]) (by ext b; simp [F, G]))
    (hom_ext ((continuous_lift ..).comp (continuous_map ..)) continuous_id
      (by ext b; simp [F, G]) (by ext b; simp [F, G]))

omit [IsUniformAddGroup B] [CompleteSpace B] [T0Space B] in
/-- Coercing `baseChangeRingEquivOfEq` to a ring homomorphism yields the canonical
`CompletedTensor.map`. -/
@[simp]
theorem coe_baseChangeRingEquivOfEq
    (heq : (inl A B B).comp (algebraMap A' B) = (inr A B B).comp (algebraMap A' B)) :
    (baseChangeRingEquivOfEq A A' B heq :
      CompletedTensor A B B →+* CompletedTensor A' B B) =
      map (algebraMap A A') (RingHom.id B) (RingHom.id B)
        (by rw [RingHom.id_comp, ← IsScalarTower.algebraMap_eq])
        (by rw [RingHom.id_comp, ← IsScalarTower.algebraMap_eq])
        continuous_id continuous_id :=
  rfl

omit [IsUniformAddGroup B] [CompleteSpace B] [T0Space B] in
/-- `baseChangeRingEquivOfEq A A' B heq` is a homeomorphism. -/
theorem isHomeomorph_baseChangeRingEquivOfEq
    (heq : (inl A B B).comp (algebraMap A' B) = (inr A B B).comp (algebraMap A' B)) :
    IsHomeomorph (baseChangeRingEquivOfEq A A' B heq) :=
  (baseChangeRingEquivOfEq A A' B heq).toEquiv.isHomeomorph_iff.mpr
    ⟨continuous_map .., continuous_lift ..⟩

omit [IsUniformAddGroup B] [CompleteSpace B] [T0Space B] in
/-- **Base-ring invariance of `B ⊗̂_A B` along a dense-range extension `A → A'`** (including
surjections and separated uniform completions `A → Completion A`). -/
@[expose]
noncomputable def baseChangeRingEquivOfDenseRange
    (hdense : DenseRange (algebraMap A A')) :
    CompletedTensor A B B ≃+* CompletedTensor A' B B :=
  baseChangeRingEquivOfEq A A' B <| by
    have hcB : Continuous (algebraMap A' B) :=
      (inferInstance : IsAdicHom (algebraMap A' B)).continuous
    have heq_fn : ⇑((inl A B B).comp (algebraMap A' B)) = ⇑((inr A B B).comp (algebraMap A' B)) :=
      hdense.equalizer ((continuous_inl A B B).comp hcB) ((continuous_inr A B B).comp hcB) <|
        funext fun a ↦ by
          simp only [Function.comp_apply, RingHom.coe_comp, ← IsScalarTower.algebraMap_apply A A' B,
            inl_algebraMap, inr_algebraMap]
    exact RingHom.ext (congrFun heq_fn)

omit [IsUniformAddGroup B] [CompleteSpace B] [T0Space B] in
/-- `baseChangeRingEquivOfDenseRange A A' B hdense` is a homeomorphism. -/
theorem isHomeomorph_baseChangeRingEquivOfDenseRange
    (hdense : DenseRange (algebraMap A A')) :
    IsHomeomorph (baseChangeRingEquivOfDenseRange A A' B hdense) :=
  isHomeomorph_baseChangeRingEquivOfEq A A' B _

omit [IsUniformAddGroup B] [CompleteSpace B] [T0Space B] in
/-- **Base-ring invariance of `B ⊗̂_A B` along an algebraic localization `S⁻¹ A`**. -/
@[expose]
noncomputable def baseChangeRingEquivOfIsLocalization (S : Submonoid A) [IsLocalization S A'] :
    CompletedTensor A B B ≃+* CompletedTensor A' B B :=
  baseChangeRingEquivOfEq A A' B <| by
    refine IsLocalization.ringHom_ext S ?_
    ext a
    simp [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply A A' B]

omit [IsUniformAddGroup B] [CompleteSpace B] [T0Space B] in
/-- `baseChangeRingEquivOfIsLocalization A A' B S` is a homeomorphism. -/
theorem isHomeomorph_baseChangeRingEquivOfIsLocalization (S : Submonoid A) [IsLocalization S A'] :
    IsHomeomorph (baseChangeRingEquivOfIsLocalization A A' B S) :=
  isHomeomorph_baseChangeRingEquivOfEq A A' B _

end BaseRingInvariance

end CompletedTensor

namespace ContinuousKaehlerDifferential

section BaseRingInvariance

variable (A A' B : Type*) [CommRing A] [CommRing A'] [CommRing B]
  [Algebra A A'] [Algebra A B] [Algebra A' B] [IsScalarTower A A' B]
  [TopologicalSpace A] [IsTopologicalRing A]
  [TopologicalSpace A'] [IsTopologicalRing A']
  [UniformSpace B] [IsUniformAddGroup B] [NonarchimedeanRing B] [CompleteSpace B] [T0Space B]
  [IsAdicHom (algebraMap A B)] [IsAdicHom (algebraMap A' B)]

/-- Whenever `(inl A B B) ∘ algebraMap A' B = (inr A B B) ∘ algebraMap A' B`, the base-ring change
map `Ωᶜ[B⁄A] →ₗ[B] Ωᶜ[B⁄A']` is a `B`-linear isomorphism. -/
@[expose]
noncomputable def baseChangeEquivOfEq
    (heq : (inl A B B).comp (algebraMap A' B) = (inr A B B).comp (algebraMap A' B)) :
    ContinuousKaehlerDifferential A B ≃ₗ[B] ContinuousKaehlerDifferential A' B :=
  let E := CompletedTensor.baseChangeRingEquivOfEq A A' B heq
  let fwd : ContinuousKaehlerDifferential A B →ₗ[B] ContinuousKaehlerDifferential A' B :=
    mapSemilinear (algebraMap A A') (RingHom.id B)
      (by rw [RingHom.id_comp, ← IsScalarTower.algebraMap_eq]) continuous_id
  have hmulG : ∀ w : CompletedTensor A' B B, mulRingHom A B (E.symm w) = mulRingHom A' B w := by
    intro w
    have hw := mulRingHom_map_apply (A := A) (B := B) (A' := A') (B' := B)
      (algebraMap A A') (RingHom.id B)
      (by rw [RingHom.id_comp, ← IsScalarTower.algebraMap_eq]) continuous_id (E.symm w)
    have hFE : CompletedTensor.map (algebraMap A A') (RingHom.id B) (RingHom.id B)
        (by rw [RingHom.id_comp, ← IsScalarTower.algebraMap_eq])
        (by rw [RingHom.id_comp, ← IsScalarTower.algebraMap_eq])
        continuous_id continuous_id (E.symm w) = w := E.apply_symm_apply w
    rw [hFE, RingHom.id_apply] at hw
    exact hw.symm
  have hmemG : ∀ {w : CompletedTensor A' B B}, w ∈ ideal A' B → E.symm w ∈ ideal A B :=
    fun hw ↦ by rw [mem_ideal_iff, hmulG, mem_ideal_iff.mp hw]
  have hIdG : ideal A' B ≤ (ideal A B).comap E.symm.toRingHom := fun _ hw ↦ hmemG hw
  let inv : ContinuousKaehlerDifferential A' B →ₗ[B] ContinuousKaehlerDifferential A B :=
    liftFromIdeal A' B (RingHom.id B)
      (AddMonoidHom.mk' (fun w : ideal A' B ↦ fromIdeal A B ⟨E.symm w.val, hmemG w.property⟩)
        fun w₁ w₂ ↦ by
          rw [← map_add]; congr 1; ext; simp)
      (fun b w ↦ by
        simp only [RingHom.id_apply, AddMonoidHom.mk'_apply]
        have hinl : E.symm (inl A' B B b) = inl A B B b := by
          apply E.injective
          rw [E.apply_symm_apply]
          change inl A' B B b = (baseChangeRingEquivOfEq A A' B heq :
            CompletedTensor A B B →+* CompletedTensor A' B B) (inl A B B b)
          rw [coe_baseChangeRingEquivOfEq, CompletedTensor.map_inl, RingHom.id_apply]
        rw [← inl_smul, ← map_smul]
        congr 1; ext; simp [hinl])
      (fun w hw ↦ by
        simp only [AddMonoidHom.mk'_apply, fromIdeal_eq_zero_iff]
        have hmem := Ideal.mem_map_of_mem E.symm.toRingHom
          (Ideal.pow_right_mono hIdG 2 hw)
        have hle : ((ideal A B).comap E.symm.toRingHom ^ 2).map E.symm.toRingHom ≤
            ideal A B ^ 2 := by
          rw [Ideal.map_pow]
          exact Ideal.pow_right_mono Ideal.map_comap_le 2
        exact hle hmem)
  LinearEquiv.ofLinearMap fwd inv
    (LinearMap.ext fun ω' ↦ by
      obtain ⟨w, rfl⟩ := fromIdeal_surjective A' B ω'
      rw [LinearMap.comp_apply, LinearMap.id_apply]
      dsimp only [inv, fwd]
      rw [liftFromIdeal_fromIdeal, AddMonoidHom.mk'_apply, mapSemilinear_fromIdeal]
      congr 1; ext
      exact E.apply_symm_apply w.val)
    (LinearMap.ext fun ω ↦ by
      obtain ⟨z, rfl⟩ := fromIdeal_surjective A B ω
      rw [LinearMap.comp_apply, LinearMap.id_apply]
      dsimp only [inv, fwd]
      rw [mapSemilinear_fromIdeal, liftFromIdeal_fromIdeal, AddMonoidHom.mk'_apply]
      congr 1; ext
      exact E.symm_apply_apply z.val)

/-- The underlying `B`-linear map of `baseChangeEquivOfEq` is the canonical base-change map. -/
@[simp]
theorem baseChangeEquivOfEq_toLinearMap
    (heq : (inl A B B).comp (algebraMap A' B) = (inr A B B).comp (algebraMap A' B)) :
    (baseChangeEquivOfEq A A' B heq).toLinearMap =
      mapSemilinear (algebraMap A A') (RingHom.id B)
        (by rw [RingHom.id_comp, ← IsScalarTower.algebraMap_eq]) continuous_id :=
  rfl

/-- **Base-ring invariance of `Ωᶜ[B⁄A]` along a dense-range extension `A → A'`**: when `A → A'` has
dense range (for instance when `A → A'` is surjective or `A' = Completion A`), the canonical map
`Ωᶜ[B⁄A] →ₗ[B] Ωᶜ[B⁄A']` is a `B`-linear isomorphism. -/
@[expose]
noncomputable def baseChangeEquivOfDenseRange (hdense : DenseRange (algebraMap A A')) :
    ContinuousKaehlerDifferential A B ≃ₗ[B] ContinuousKaehlerDifferential A' B :=
  baseChangeEquivOfEq A A' B <| by
    have hcB : Continuous (algebraMap A' B) :=
      (inferInstance : IsAdicHom (algebraMap A' B)).continuous
    have heq_fn : ⇑((inl A B B).comp (algebraMap A' B)) = ⇑((inr A B B).comp (algebraMap A' B)) :=
      hdense.equalizer ((continuous_inl A B B).comp hcB) ((continuous_inr A B B).comp hcB) <|
        funext fun a ↦ by
          simp only [Function.comp_apply, RingHom.coe_comp, ← IsScalarTower.algebraMap_apply A A' B,
            inl_algebraMap, inr_algebraMap]
    exact RingHom.ext (congrFun heq_fn)

/-- Pointwise evaluation of `baseChangeEquivOfDenseRange A A' B hdense` agrees with
`ContinuousKaehlerDifferential.mapSemilinear`. -/
@[simp]
theorem baseChangeEquivOfDenseRange_apply (hdense : DenseRange (algebraMap A A'))
    (ω : ContinuousKaehlerDifferential A B) :
    baseChangeEquivOfDenseRange A A' B hdense ω =
      mapSemilinear (algebraMap A A') (RingHom.id B)
        (by rw [RingHom.id_comp, ← IsScalarTower.algebraMap_eq]) continuous_id ω :=
  rfl

/-- **Base-ring invariance of `Ωᶜ[B⁄A]` along a localization `A' = S⁻¹ A`**. -/
@[expose]
noncomputable def baseChangeEquivOfIsLocalization (S : Submonoid A) [IsLocalization S A'] :
    ContinuousKaehlerDifferential A B ≃ₗ[B] ContinuousKaehlerDifferential A' B :=
  baseChangeEquivOfEq A A' B <| by
    refine IsLocalization.ringHom_ext S ?_
    ext a
    simp [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply A A' B]

/-- Pointwise evaluation of `baseChangeEquivOfIsLocalization A A' B S` agrees with
`ContinuousKaehlerDifferential.mapSemilinear`. -/
@[simp]
theorem baseChangeEquivOfIsLocalization_apply (S : Submonoid A) [IsLocalization S A']
    (ω : ContinuousKaehlerDifferential A B) :
    baseChangeEquivOfIsLocalization A A' B S ω =
      mapSemilinear (algebraMap A A') (RingHom.id B)
        (by rw [RingHom.id_comp, ← IsScalarTower.algebraMap_eq]) continuous_id ω :=
  rfl

end BaseRingInvariance

/-! ### Non-vacuity witness via dual numbers `TrivSqZeroExt A A` -/

section NonVacuityWitness

/-- Non-vacuity and separation witness for `ContinuousKaehlerDifferential` and `lift`: for any
nontrivial complete Hausdorff nonarchimedean commutative ring `A` such that `A → TrivSqZeroExt A A`
is adic (for example, any nontrivial discrete uniform commutative ring), the continuous Euler
derivation `(a, x) ↦ (0, x)` lifts via `ContinuousKaehlerDifferential.lift` to separate
`D A (TrivSqZeroExt A A) (inr 1)` from `0`, witnessing
`Nontrivial (ContinuousKaehlerDifferential A (TrivSqZeroExt A A))` in every characteristic. -/
theorem nontrivial_trivSqZeroExt (A : Type*) [CommRing A] [Nontrivial A]
    [UniformSpace A] [IsUniformAddGroup A] [NonarchimedeanRing A] [CompleteSpace A] [T0Space A]
    [IsAdicHom (algebraMap A (TrivSqZeroExt A A))] :
    Nontrivial (ContinuousKaehlerDifferential A (TrivSqZeroExt A A)) ∧
      D A (TrivSqZeroExt A A) (TrivSqZeroExt.inr 1) ≠ 0 ∧
      D A (TrivSqZeroExt A A) 1 = 0 := by
  let δ : Derivation A (TrivSqZeroExt A A) (TrivSqZeroExt A A) :=
    { toFun := fun z ↦ TrivSqZeroExt.inr z.snd
      map_add' := fun x y ↦ by
        rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.inr_add]
      map_smul' := fun a x ↦ by
        rw [RingHom.id_apply, TrivSqZeroExt.snd_smul, TrivSqZeroExt.inr_smul]
      map_one_eq_zero' := by
        change TrivSqZeroExt.inr (TrivSqZeroExt.snd (1 : TrivSqZeroExt A A)) = 0
        rw [TrivSqZeroExt.snd_one, TrivSqZeroExt.inr_zero]
      leibniz' := fun x y ↦ by
        apply TrivSqZeroExt.ext
        · simp
        · simp [smul_eq_mul, add_comm, mul_comm] }
  have hδ : Continuous δ := TrivSqZeroExt.continuous_inr.comp TrivSqZeroExt.continuous_snd
  have hD_ne : D A (TrivSqZeroExt A A) (TrivSqZeroExt.inr 1) ≠ 0 := by
    intro h0
    have hL : lift hδ (D A (TrivSqZeroExt A A) (TrivSqZeroExt.inr 1)) = 0 := by
      rw [h0, map_zero]
    rw [lift_D] at hL
    have hsnd := congrArg TrivSqZeroExt.snd hL
    simp [δ] at hsnd
  exact ⟨⟨⟨D A (TrivSqZeroExt A A) (TrivSqZeroExt.inr 1), 0, hD_ne⟩⟩, hD_ne,
    (D A (TrivSqZeroExt A A)).map_one_eq_zero⟩

end NonVacuityWitness

end ContinuousKaehlerDifferential

end TauCeti.Huber

end
