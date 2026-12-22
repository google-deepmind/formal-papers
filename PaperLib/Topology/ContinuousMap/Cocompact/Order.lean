module

public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Pointwise Order, Lattice Structure, and Real-Part Splitting on $C_0$

This module develops the pointwise order, distributive lattice structure, and real-part splitting
on continuous maps vanishing at infinity $C_0(X, E)$:

1. **Order and distributive lattice structure**: Pointwise order and continuous binary lattice
   operations lift to $C_0(X, L)$, inducing modulus (`abs`) and positive/negative part
   decompositions (`posPart`, `negPart`) with $\| |f| \| = \|f\|$ on $C_0(X, \mathbb{R})$.
2. **Real-part splitting**: Over an `RCLike` scalar field $\mathbb{K}$, postcomposition with
   $\mathbb{R} \hookrightarrow \mathbb{K}$ yields a linear isometric, order, and non-unital
   $^*$-algebra embedding $C_0(X, \mathbb{R}) \hookrightarrow C_0(X, \mathbb{K})$ onto the
   self-adjoint subspace `selfAdjoint C₀(X, 𝕜)`, with contractive left inverse given by the
   pointwise real-part map `reCLM`.

## Main declarations

- `ZeroAtInftyContinuousMap.instPartialOrder`, `ZeroAtInftyContinuousMap.le_def`,
  `ZeroAtInftyContinuousMap.lt_def`, `ZeroAtInftyContinuousMap.instAddLeftMono`,
  `ZeroAtInftyContinuousMap.instAddRightMono`, `ZeroAtInftyContinuousMap.instIsOrderedAddMonoid`,
  `ZeroAtInftyContinuousMap.instSemilatticeSup`, `ZeroAtInftyContinuousMap.instSemilatticeInf`,
  `ZeroAtInftyContinuousMap.instLattice`, `ZeroAtInftyContinuousMap.instDistribLattice`,
  `ZeroAtInftyContinuousMap.posPart_sub_negPart_eq`,
  `ZeroAtInftyContinuousMap.posPart_add_negPart_eq_abs`, `ZeroAtInftyContinuousMap.norm_abs`
- `ZeroAtInftyContinuousMap.ofRealLI`, `ZeroAtInftyContinuousMap.ofRealNonUnitalStarAlgHom`,
  `ZeroAtInftyContinuousMap.ofRealLI_le_ofRealLI_iff`,
  `ZeroAtInftyContinuousMap.ofRealOrderEmbedding`, `ZeroAtInftyContinuousMap.reCLM`,
  `ZeroAtInftyContinuousMap.opNorm_reCLM_le`, `ZeroAtInftyContinuousMap.reCLM_ofRealLI`,
  `ZeroAtInftyContinuousMap.range_ofRealLI`,
  `ZeroAtInftyContinuousMap.range_ofRealLI_eq_setOf_star_eq`,
  `ZeroAtInftyContinuousMap.selfAdjointLinearIsometryEquiv`

## References

* Etienne Bernard, *Loskot-Rudnicki's inequality and General Relative Entropy inequality for
  Cauchy problems preserving positivity*, arXiv:2206.12249 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology ZeroAtInfty

namespace ZeroAtInftyContinuousMap

/-! ### Pointwise order and distributive lattice structure on `C₀` -/

section OrderAndLattice

variable {X : Type*} [TopologicalSpace X]

section PartialOrder

variable {L : Type*} [TopologicalSpace L] [Zero L] [PartialOrder L]

/-- Pointwise partial order on `C₀(X, L)`. -/
instance instPartialOrder : PartialOrder C₀(X, L) :=
  PartialOrder.lift (⇑) DFunLike.coe_injective

/-- Pointwise characterization of `≤` on `C₀(X, L)`. -/
theorem le_def {f g : C₀(X, L)} : f ≤ g ↔ ∀ x, f x ≤ g x :=
  Pi.le_def

/-- Pointwise characterization of `<` on `C₀(X, L)`. -/
theorem lt_def {f g : C₀(X, L)} : f < g ↔ (∀ x, f x ≤ g x) ∧ ∃ x, f x < g x :=
  Pi.lt_def

end PartialOrder

section OrderedAddMonoid

variable {L : Type*} [TopologicalSpace L]

/-- Pointwise `AddLeftMono` structure on `C₀(X, L)`. -/
instance instAddLeftMono [AddZeroClass L] [ContinuousAdd L] [PartialOrder L] [AddLeftMono L] :
    AddLeftMono C₀(X, L) :=
  ⟨fun c _ _ hfg x ↦ add_le_add_right (hfg x) (c x)⟩

/-- Pointwise `AddRightMono` structure on `C₀(X, L)`. -/
instance instAddRightMono [AddZeroClass L] [ContinuousAdd L] [PartialOrder L] [AddRightMono L] :
    AddRightMono C₀(X, L) :=
  ⟨fun c _ _ hfg x ↦ add_le_add_left (hfg x) (c x)⟩

/-- When `L` is an ordered topological additive commutative monoid, `C₀(X, L)` is an ordered
additive commutative monoid under the pointwise order. -/
instance instIsOrderedAddMonoid [AddCommMonoid L] [ContinuousAdd L] [PartialOrder L]
    [IsOrderedAddMonoid L] : IsOrderedAddMonoid C₀(X, L) where
  add_le_add_left _ _ hfg c x := add_le_add_left (hfg x) (c x)

end OrderedAddMonoid

section SemilatticeSup

variable {L : Type*} [TopologicalSpace L] [Zero L] [SemilatticeSup L] [ContinuousSup L]

/-- Pointwise binary supremum on `C₀(X, L)`. -/
instance instSup : Max C₀(X, L) where
  max f g :=
    { toFun := ⇑f ⊔ ⇑g
      continuous_toFun := by
        rw [Pi.sup_def]
        exact (map_continuous f).sup (map_continuous g)
      zero_at_infty' := by
        rw [Pi.sup_def]
        simpa only [sup_idem] using (zero_at_infty f).sup_nhds (zero_at_infty g) }

/-- Coercion of `f ⊔ g` in `C₀(X, L)` to a function equals `⇑f ⊔ ⇑g`. -/
@[simp, norm_cast, grind =]
theorem coe_sup (f g : C₀(X, L)) : ⇑(f ⊔ g) = ⇑f ⊔ ⇑g :=
  rfl

/-- Pointwise evaluation of `f ⊔ g` in `C₀(X, L)`. -/
@[simp, grind =]
theorem sup_apply (f g : C₀(X, L)) (x : X) : (f ⊔ g) x = f x ⊔ g x :=
  Pi.sup_apply ⇑f ⇑g x

/-- Pointwise `SemilatticeSup` structure on `C₀(X, L)`. -/
instance instSemilatticeSup : SemilatticeSup C₀(X, L) :=
  DFunLike.coe_injective.semilatticeSup _ .rfl .rfl coe_sup

end SemilatticeSup

section SemilatticeInf

variable {L : Type*} [TopologicalSpace L] [Zero L] [SemilatticeInf L] [ContinuousInf L]

/-- Pointwise binary infimum on `C₀(X, L)`. -/
instance instInf : Min C₀(X, L) where
  min f g :=
    { toFun := ⇑f ⊓ ⇑g
      continuous_toFun := by
        rw [Pi.inf_def]
        exact (map_continuous f).inf (map_continuous g)
      zero_at_infty' := by
        rw [Pi.inf_def]
        simpa only [inf_idem] using (zero_at_infty f).inf_nhds (zero_at_infty g) }

/-- Coercion of `f ⊓ g` in `C₀(X, L)` to a function equals `⇑f ⊓ ⇑g`. -/
@[simp, norm_cast, grind =]
theorem coe_inf (f g : C₀(X, L)) : ⇑(f ⊓ g) = ⇑f ⊓ ⇑g :=
  rfl

/-- Pointwise evaluation of `f ⊓ g` in `C₀(X, L)`. -/
@[simp, grind =]
theorem inf_apply (f g : C₀(X, L)) (x : X) : (f ⊓ g) x = f x ⊓ g x :=
  Pi.inf_apply ⇑f ⇑g x

/-- Pointwise `SemilatticeInf` structure on `C₀(X, L)`. -/
instance instSemilatticeInf : SemilatticeInf C₀(X, L) :=
  DFunLike.coe_injective.semilatticeInf _ .rfl .rfl coe_inf

end SemilatticeInf

section Lattice

variable {L : Type*} [TopologicalSpace L] [Zero L]

/-- Pointwise `Lattice` structure on `C₀(X, L)` for a topological lattice `L` with `0`. -/
instance instLattice [Lattice L] [TopologicalLattice L] : Lattice C₀(X, L) :=
  DFunLike.coe_injective.lattice _ .rfl .rfl coe_sup coe_inf

/-- Pointwise `DistribLattice` structure on `C₀(X, L)` for a distributive topological lattice `L`
with `0`. -/
instance instDistribLattice [DistribLattice L] [TopologicalLattice L] :
    DistribLattice C₀(X, L) :=
  DFunLike.coe_injective.distribLattice _ .rfl .rfl coe_sup coe_inf

end Lattice

section PosNegPartAndAbs

variable {L : Type*} [TopologicalSpace L] [AddGroup L] [IsTopologicalAddGroup L]
  [Lattice L] [TopologicalLattice L]

/-- Pointwise evaluation of `|f|` in `C₀(X, L)`. -/
@[simp, grind =]
theorem abs_apply (f : C₀(X, L)) (x : X) : |f| x = |f x| := by
  change (f ⊔ -f) x = f x ⊔ -f x
  simp

/-- Coercion of `|f|` in `C₀(X, L)` to a function equals `|⇑f|`. -/
@[simp, norm_cast, grind =]
theorem coe_abs (f : C₀(X, L)) : ⇑|f| = |⇑f| := by
  ext x
  exact (abs_apply f x).trans (Pi.abs_apply (⇑f) x).symm

/-- Coercion of `f⁺` in `C₀(X, L)` to a function equals `(⇑f)⁺`. -/
@[simp, norm_cast, grind =]
theorem coe_posPart (f : C₀(X, L)) : ⇑f⁺ = (⇑f)⁺ := by
  ext x
  simp [posPart_def]

/-- Pointwise evaluation of `f⁺` in `C₀(X, L)`. -/
@[simp, grind =]
theorem posPart_apply (f : C₀(X, L)) (x : X) : f⁺ x = (f x)⁺ := by
  simp [posPart_def]

/-- Coercion of `f⁻` in `C₀(X, L)` to a function equals `(⇑f)⁻`. -/
@[simp, norm_cast, grind =]
theorem coe_negPart (f : C₀(X, L)) : ⇑f⁻ = (⇑f)⁻ := by
  ext x
  simp [negPart_def]

/-- Pointwise evaluation of `f⁻` in `C₀(X, L)`. -/
@[simp, grind =]
theorem negPart_apply (f : C₀(X, L)) (x : X) : f⁻ x = (f x)⁻ := by
  simp [negPart_def]

/-- Every element of `C₀(X, L)` decomposes as the difference of its positive and negative parts. -/
theorem posPart_sub_negPart_eq [AddLeftMono L] (f : C₀(X, L)) : f⁺ - f⁻ = f :=
  posPart_sub_negPart f

/-- In `C₀(X, L)`, the sum of the positive and negative parts of `f` equals `|f|`. -/
theorem posPart_add_negPart_eq_abs [AddLeftMono L] [AddRightMono L] (f : C₀(X, L)) :
    f⁺ + f⁻ = |f| :=
  posPart_add_negPart f

end PosNegPartAndAbs

/-- Taking the pointwise modulus on `C₀(X, ℝ)` preserves the supremum norm. -/
@[simp, grind =]
theorem norm_abs (f : C₀(X, ℝ)) : ‖|f|‖ = ‖f‖ := by
  simp only [norm_eq_iSup_norm, abs_apply, Real.norm_eq_abs, abs_abs]

end OrderAndLattice

/-! ### Real-part splitting and self-adjoint elements on `C₀` -/

section RealPartSplitting

variable (X 𝕜 : Type*) [TopologicalSpace X] [RCLike 𝕜]

/-- Canonical `ℝ`-linear isometric embedding `C₀(X, ℝ) →ₗᵢ[ℝ] C₀(X, 𝕜)` induced by postcomposition
with `ℝ ↪ 𝕜`. -/
noncomputable def ofRealLI : C₀(X, ℝ) →ₗᵢ[ℝ] C₀(X, 𝕜) where
  toFun f :=
    { toFun := fun x ↦ (f x : 𝕜)
      continuous_toFun := RCLike.continuous_ofReal.comp (map_continuous f)
      zero_at_infty' :=
        (RCLike.continuous_ofReal.tendsto' 0 0 RCLike.ofReal_zero).comp (zero_at_infty f) }
  map_add' f g := by ext x; exact RCLike.ofReal_add (f x) (g x)
  map_smul' r f := by ext x; simp [RCLike.real_smul_eq_coe_mul]
  norm_map' f := by
    simp only [norm_eq_iSup_norm]
    congr 1 with x
    exact RCLike.norm_ofReal (f x)

/-- Definitional unfolding of `ZeroAtInftyContinuousMap.ofRealLI`. -/
lemma ofRealLI_def :
    ofRealLI X 𝕜 =
      { toFun := fun f ↦
          { toFun := fun x ↦ (f x : 𝕜)
            continuous_toFun := RCLike.continuous_ofReal.comp (map_continuous f)
            zero_at_infty' :=
              (RCLike.continuous_ofReal.tendsto' 0 0 RCLike.ofReal_zero).comp (zero_at_infty f) }
        map_add' := fun f g ↦ by ext x; exact RCLike.ofReal_add (f x) (g x)
        map_smul' := fun r f ↦ by ext x; simp [RCLike.real_smul_eq_coe_mul]
        norm_map' := fun f ↦ by
          simp only [norm_eq_iSup_norm]
          congr 1 with x
          exact RCLike.norm_ofReal (f x) } :=
  rfl

/-- Pointwise evaluation of `ofRealLI X 𝕜 f` coerces `f x` from `ℝ` to `𝕜`. -/
@[simp, grind =]
theorem ofRealLI_apply (f : C₀(X, ℝ)) (x : X) : ofRealLI X 𝕜 f x = (f x : 𝕜) := by
  simp only [ofRealLI_def, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, coe_mk]

/-- Canonical inclusion `C₀(X, ℝ) →⋆ₙₐ[ℝ] C₀(X, 𝕜)` as a non-unital `⋆`-algebra homomorphism. -/
noncomputable def ofRealNonUnitalStarAlgHom : C₀(X, ℝ) →⋆ₙₐ[ℝ] C₀(X, 𝕜) where
  toFun := ofRealLI X 𝕜
  map_smul' r f := (ofRealLI X 𝕜).map_smul r f
  map_zero' := (ofRealLI X 𝕜).map_zero
  map_add' f g := (ofRealLI X 𝕜).map_add f g
  map_mul' f g := by ext x; simp
  map_star' f := by ext x; simp [star_apply]

/-- Definitional unfolding of `ZeroAtInftyContinuousMap.ofRealNonUnitalStarAlgHom`. -/
lemma ofRealNonUnitalStarAlgHom_def :
    ofRealNonUnitalStarAlgHom X 𝕜 =
      { toFun := ofRealLI X 𝕜
        map_smul' := fun r f ↦ (ofRealLI X 𝕜).map_smul r f
        map_zero' := (ofRealLI X 𝕜).map_zero
        map_add' := fun f g ↦ (ofRealLI X 𝕜).map_add f g
        map_mul' := fun f g ↦ by ext x; simp
        map_star' := fun f ↦ by ext x; simp [star_apply] } :=
  rfl

/-- Application of `ofRealNonUnitalStarAlgHom X 𝕜` agrees with `ofRealLI X 𝕜`. -/
@[simp, grind =]
theorem ofRealNonUnitalStarAlgHom_apply (f : C₀(X, ℝ)) :
    ofRealNonUnitalStarAlgHom X 𝕜 f = ofRealLI X 𝕜 f :=
  rfl

section OrderEmbedding

open scoped ComplexOrder

variable {X 𝕜} in
/-- The scalar-inclusion isometry `ofRealLI X 𝕜` reflects and preserves the pointwise order. -/
@[simp, grind =]
theorem ofRealLI_le_ofRealLI_iff {f g : C₀(X, ℝ)} :
    ofRealLI X 𝕜 f ≤ ofRealLI X 𝕜 g ↔ f ≤ g := by
  rw [le_def, le_def]
  refine forall_congr' fun x ↦ ?_
  rw [ofRealLI_apply, ofRealLI_apply, RCLike.le_iff_re_im]
  simp

/-- Scalar inclusion `C₀(X, ℝ) ↪o C₀(X, 𝕜)` bundled as an order embedding. -/
noncomputable def ofRealOrderEmbedding : C₀(X, ℝ) ↪o C₀(X, 𝕜) :=
  OrderEmbedding.ofMapLEIff (ofRealLI X 𝕜) fun f g ↦ ofRealLI_le_ofRealLI_iff (f := f) (g := g)

/-- Definitional unfolding of `ZeroAtInftyContinuousMap.ofRealOrderEmbedding`. -/
lemma ofRealOrderEmbedding_def :
    ofRealOrderEmbedding X 𝕜 =
      OrderEmbedding.ofMapLEIff (ofRealLI X 𝕜)
        (fun f g ↦ ofRealLI_le_ofRealLI_iff (f := f) (g := g)) :=
  rfl

/-- Application of `ofRealOrderEmbedding X 𝕜` agrees with `ofRealLI X 𝕜`. -/
@[simp, grind =]
theorem ofRealOrderEmbedding_apply (f : C₀(X, ℝ)) :
    ofRealOrderEmbedding X 𝕜 f = ofRealLI X 𝕜 f :=
  rfl

end OrderEmbedding

/-- Pointwise real-part projection `C₀(X, 𝕜) →L[ℝ] C₀(X, ℝ)` as a continuous `ℝ`-linear map. -/
noncomputable def reCLM : C₀(X, 𝕜) →L[ℝ] C₀(X, ℝ) :=
  compLeft (α := X) (R := ℝ) RCLike.reCLM
    ⟨1, fun z ↦ by simpa only [RCLike.reCLM_apply, Real.norm_eq_abs, one_mul] using
      RCLike.abs_re_le_norm z⟩

/-- Definitional unfolding of `ZeroAtInftyContinuousMap.reCLM`. -/
lemma reCLM_def :
    reCLM X 𝕜 =
      compLeft (α := X) (R := ℝ) RCLike.reCLM
        ⟨1, fun z ↦ by simpa only [RCLike.reCLM_apply, Real.norm_eq_abs, one_mul] using
          RCLike.abs_re_le_norm z⟩ :=
  rfl

/-- Pointwise evaluation of `reCLM X 𝕜 f` equals `RCLike.re (f x)`. -/
@[simp, grind =]
theorem reCLM_apply (f : C₀(X, 𝕜)) (x : X) : reCLM X 𝕜 f x = RCLike.re (f x) := by
  rw [reCLM_def, compLeft_apply, RCLike.reCLM_apply]

/-- Taking the pointwise real part on `C₀(X, 𝕜)` is norm-contractive (`‖reCLM X 𝕜‖ ≤ 1`). -/
theorem opNorm_reCLM_le : ‖reCLM X 𝕜‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa only [reCLM_def] using
      norm_compLeft_apply_le (α := X) (R := ℝ) RCLike.reCLM
        (fun z ↦ by simpa only [RCLike.reCLM_apply, Real.norm_eq_abs, one_mul] using
          RCLike.abs_re_le_norm z) f

variable {X 𝕜}

/-- `reCLM X 𝕜` is a left inverse to `ofRealLI X 𝕜`. -/
@[simp, grind =]
theorem reCLM_ofRealLI (f : C₀(X, ℝ)) : reCLM X 𝕜 (ofRealLI X 𝕜 f) = f := by
  ext x
  simp

/-- Every element in the image of `ofRealLI X 𝕜` is self-adjoint. -/
theorem isSelfAdjoint_ofRealLI (f : C₀(X, ℝ)) : IsSelfAdjoint (ofRealLI X 𝕜 f) := by
  rw [isSelfAdjoint_iff]
  ext x
  simp [star_apply]

/-- Applying `ofRealLI X 𝕜 ∘ reCLM X 𝕜` to a self-adjoint element recovers it. -/
theorem ofRealLI_reCLM_of_isSelfAdjoint {f : C₀(X, 𝕜)} (hf : IsSelfAdjoint f) :
    ofRealLI X 𝕜 (reCLM X 𝕜 f) = f := by
  ext x
  have hx : star (f x) = f x := congr($(hf.star_eq) x)
  simpa only [ofRealLI_apply, reCLM_apply] using RCLike.conj_eq_iff_re.mp hx

/-- The range of `ofRealLI X 𝕜` is the subspace of self-adjoint elements of `C₀(X, 𝕜)`. -/
theorem range_ofRealLI : Set.range (ofRealLI X 𝕜) = {f : C₀(X, 𝕜) | IsSelfAdjoint f} := by
  ext f
  refine ⟨?_, fun hf ↦ ⟨reCLM X 𝕜 f, ofRealLI_reCLM_of_isSelfAdjoint hf⟩⟩
  rintro ⟨g, rfl⟩
  exact isSelfAdjoint_ofRealLI g

/-- Explicit involution form of `range_ofRealLI`. -/
theorem range_ofRealLI_eq_setOf_star_eq :
    Set.range (ofRealLI X 𝕜) = {f : C₀(X, 𝕜) | star f = f} :=
  range_ofRealLI

variable (X 𝕜) in
/-- Linear isometric equivalence between `C₀(X, ℝ)` and the real Banach space `selfAdjoint C₀(X, 𝕜)`
of self-adjoint functions in `C₀(X, 𝕜)`. -/
noncomputable def selfAdjointLinearIsometryEquiv : C₀(X, ℝ) ≃ₗᵢ[ℝ] selfAdjoint C₀(X, 𝕜) where
  toFun f := ⟨ofRealLI X 𝕜 f, isSelfAdjoint_ofRealLI f⟩
  invFun g := reCLM X 𝕜 (g : C₀(X, 𝕜))
  left_inv f := reCLM_ofRealLI f
  right_inv g := Subtype.ext (ofRealLI_reCLM_of_isSelfAdjoint g.prop)
  map_add' f g := Subtype.ext ((ofRealLI X 𝕜).map_add f g)
  map_smul' r f := Subtype.ext ((ofRealLI X 𝕜).map_smul r f)
  norm_map' f := (ofRealLI X 𝕜).norm_map f

/-- Definitional unfolding of `ZeroAtInftyContinuousMap.selfAdjointLinearIsometryEquiv`. -/
lemma selfAdjointLinearIsometryEquiv_def :
    selfAdjointLinearIsometryEquiv X 𝕜 =
      { toFun := fun f ↦ ⟨ofRealLI X 𝕜 f, isSelfAdjoint_ofRealLI f⟩
        invFun := fun g ↦ reCLM X 𝕜 (g : C₀(X, 𝕜))
        left_inv := fun f ↦ reCLM_ofRealLI f
        right_inv := fun g ↦ Subtype.ext (ofRealLI_reCLM_of_isSelfAdjoint g.prop)
        map_add' := fun f g ↦ Subtype.ext ((ofRealLI X 𝕜).map_add f g)
        map_smul' := fun r f ↦ Subtype.ext ((ofRealLI X 𝕜).map_smul r f)
        norm_map' := fun f ↦ (ofRealLI X 𝕜).norm_map f } :=
  rfl

/-- Forward application of `selfAdjointLinearIsometryEquiv X 𝕜`. -/
@[simp, grind =]
theorem selfAdjointLinearIsometryEquiv_apply (f : C₀(X, ℝ)) :
    selfAdjointLinearIsometryEquiv X 𝕜 f = ⟨ofRealLI X 𝕜 f, isSelfAdjoint_ofRealLI f⟩ :=
  rfl

/-- Coercing `selfAdjointLinearIsometryEquiv X 𝕜 f` to `C₀(X, 𝕜)` equals `ofRealLI X 𝕜 f`. -/
theorem coe_selfAdjointLinearIsometryEquiv_apply (f : C₀(X, ℝ)) :
    (selfAdjointLinearIsometryEquiv X 𝕜 f : C₀(X, 𝕜)) = ofRealLI X 𝕜 f :=
  rfl

/-- Inverse application of `selfAdjointLinearIsometryEquiv X 𝕜`. -/
@[simp, grind =]
theorem selfAdjointLinearIsometryEquiv_symm_apply (g : selfAdjoint C₀(X, 𝕜)) :
    (selfAdjointLinearIsometryEquiv X 𝕜).symm g = reCLM X 𝕜 (g : C₀(X, 𝕜)) :=
  rfl

end RealPartSplitting

end ZeroAtInftyContinuousMap
