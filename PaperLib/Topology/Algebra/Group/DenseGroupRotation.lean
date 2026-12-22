module

public import PaperLib.Combinatorics.BohrRank.CompactConvolution
public import PaperLib.Topology.Algebra.Group.BohrCompactification
public import TauCeti.Topology.Algebra.PontryaginDual

import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Dense Embeddings, Group Rotations, and Second-Countable Quotients

Pontryagin-dual framework for dense homomorphisms into compact abelian groups, induced compact
endomorphisms, group-rotation spectra, countable-Fourier-support second-countable quotient
reductions, and finite-index subgroup closure exactness in the additive Bohr compactification.

## Main declarations

* `TopologicalAddGroup.dualMap`, `TopologicalAddGroup.evalPontryagin`,
  `TopologicalAddGroup.pontryaginDual_map_dualMap_evalPontryagin`: dual pullback continuity and
  double-dual naturality.
* `TopologicalAddGroup.WithDiscrete`, `TopologicalAddGroup.DiscreteDual`,
  `TopologicalAddGroup.evalChar`, `TopologicalAddGroup.evalCharEquiv`: discrete wrapper, compact
  Hausdorff additive dual (`SecondCountableTopology` and `MeasurableAdd₂` when `[Countable Λ]`),
  and character identification `Λ ≃* PontryaginDual (Multiplicative (DiscreteDual Λ))`.
* `TopologicalAddGroup.evalToDual`, `TopologicalAddGroup.denseRange_evalToDual`,
  `TopologicalAddGroup.surjective_evalToDual_of_compactSpace`,
  `TopologicalAddGroup.inducedDualEndo`, `TopologicalAddGroup.inducedDualEndoDiscrete`: dense
  evaluation into `DiscreteDual Λ` and induced endomorphisms preserving composition, commutativity,
  `ℤ`-linear relations, and finite-index bounds.
* `TopologicalAddGroup.IsRotationEigenvalue`, `TopologicalAddGroup.isRotationEigenvalue_iff`,
  `TopologicalAddGroup.rotation_eigenfunction_ae_eq_smul`,
  `TopologicalAddGroup.mem_span_evalChar_iff_rotation_eigenfunction`,
  `TopologicalAddGroup.restrictDual`, `TopologicalAddGroup.surjective_restrictDual`,
  `TopologicalAddGroup.measurePreserving_restrictDual`,
  `TopologicalAddGroup.restrictDual_add_evalToDual`: group-rotation spectrum and factor maps.
* `TopologicalAddGroup.exists_secondCountable_quotient_of_memLp`: countable-Fourier-support
  second-countable quotient reduction for compact abelian groups.
* `TopologicalAddGroup.finiteIndex_topologicalClosure_map_addBohrCompactification`,
  `TopologicalAddGroup.index_topologicalClosure_map_addBohrCompactification_eq`: Bohr
  compactification finite-index subgroup closure exactness.
* Concrete `[Nontrivial]` witnesses on `ZMod 2` and `ℤ`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped InnerProductSpace Pointwise

namespace TopologicalAddGroup

/-! ### 1. Dual Pullback Continuity and Double-Dual Naturality -/

section DualPullback
variable {G H L : Type*} [AddCommGroup G] [TopologicalSpace G]
  [AddCommGroup H] [TopologicalSpace H] [AddCommGroup L] [TopologicalSpace L]

/-- Continuous contravariant pullback on Pontryagin duals induced by `φ : G →ₜ+ H`, sending a
character `χ` to `compChar φ.toAddMonoidHom φ.continuous χ`. -/
def dualMap (φ : G →ₜ+ H) :
    PontryaginDual (Multiplicative H) →ₜ* PontryaginDual (Multiplicative G) where
  toFun χ := compChar φ.toAddMonoidHom φ.continuous χ
  map_one' := PontryaginDual.ext fun _ ↦ rfl
  map_mul' _ _ := PontryaginDual.ext fun _ ↦ rfl
  continuous_toFun :=
    let f : Multiplicative G →ₜ* Multiplicative H :=
      { toFun := fun x ↦ Multiplicative.ofAdd (φ (Multiplicative.toAdd x))
        map_one' := by simp
        map_mul' := fun x y ↦ by simp [toAdd_mul, map_add, ofAdd_add]
        continuous_toFun := continuous_ofAdd.comp (φ.continuous.comp continuous_toAdd) }
    (PontryaginDual.map f).continuous

/-- Definitional unfolding of `TopologicalAddGroup.dualMap`. -/
theorem dualMap_def (φ : G →ₜ+ H) (χ : PontryaginDual (Multiplicative H)) :
    dualMap φ χ = compChar φ.toAddMonoidHom φ.continuous χ := rfl

@[simp, grind =] theorem dualMap_apply (φ : G →ₜ+ H) (χ : PontryaginDual (Multiplicative H))
    (x : Multiplicative G) :
    dualMap φ χ x = χ (Multiplicative.ofAdd (φ (Multiplicative.toAdd x))) := rfl

@[simp] theorem dualMap_id :
    dualMap (ContinuousAddMonoidHom.id G) =
      ContinuousMonoidHom.id (PontryaginDual (Multiplicative G)) :=
  ContinuousMonoidHom.ext fun _ ↦ PontryaginDual.ext fun _ ↦ rfl

@[simp] theorem dualMap_comp (ψ : H →ₜ+ L) (φ : G →ₜ+ H) :
    dualMap (ψ.comp φ) = (dualMap φ).comp (dualMap ψ) :=
  ContinuousMonoidHom.ext fun _ ↦ PontryaginDual.ext fun _ ↦ rfl

/-- Canonical evaluation character `χ ↦ χ (Multiplicative.ofAdd x)` in the double Pontryagin dual
of `G`. -/
def evalPontryagin (x : G) : PontryaginDual (PontryaginDual (Multiplicative G)) where
  toFun χ := χ (Multiplicative.ofAdd x)
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun :=
    continuous_eval_const (F := Multiplicative G →ₜ* Circle) (Multiplicative.ofAdd x)

/-- Definitional unfolding of `TopologicalAddGroup.evalPontryagin`. -/
theorem evalPontryagin_def (x : G) :
    evalPontryagin x =
      { toFun := fun χ ↦ χ (Multiplicative.ofAdd x)
        map_one' := rfl, map_mul' := fun _ _ ↦ rfl
        continuous_toFun :=
          continuous_eval_const (F := Multiplicative G →ₜ* Circle) (Multiplicative.ofAdd x) } := rfl

@[simp, grind =] theorem evalPontryagin_apply (x : G) (χ : PontryaginDual (Multiplicative G)) :
    evalPontryagin x χ = χ (Multiplicative.ofAdd x) := rfl

@[simp] theorem evalPontryagin_zero : evalPontryagin (0 : G) = 1 :=
  PontryaginDual.ext fun χ ↦ by simp

@[simp] theorem evalPontryagin_add (x y : G) :
    evalPontryagin (x + y) = evalPontryagin x * evalPontryagin y :=
  PontryaginDual.ext fun χ ↦ by simp [ofAdd_add, map_mul]

@[simp] theorem evalPontryagin_neg (x : G) : evalPontryagin (-x) = (evalPontryagin x)⁻¹ :=
  PontryaginDual.ext fun χ ↦ by simp [ofAdd_neg, map_inv]

/-- **Double-dual naturality**: applying `PontryaginDual.map (dualMap φ)` to `evalPontryagin x`
recovers `evalPontryagin (φ x)`. -/
@[simp] theorem pontryaginDual_map_dualMap_evalPontryagin (φ : G →ₜ+ H) (x : G) :
    PontryaginDual.map (dualMap φ) (evalPontryagin x) = evalPontryagin (φ x) :=
  PontryaginDual.ext fun _ ↦ rfl

end DualPullback

/-! ### 2. The Discrete Wrapper `WithDiscrete` and Compact Dual `DiscreteDual` -/

/-- Minimal type alias equipping `α` with the discrete topology `⊥`. -/
def WithDiscrete (α : Type*) : Type _ := α

namespace WithDiscrete
variable {α : Type*}

/-- Canonical bijection from `α` to `WithDiscrete α`. -/
def toDiscrete : α ≃ WithDiscrete α := Equiv.refl α

/-- Canonical bijection from `WithDiscrete α` to `α`. -/
def ofDiscrete : WithDiscrete α ≃ α := Equiv.refl α

/-- Definitional unfolding of `WithDiscrete.toDiscrete`. -/
theorem toDiscrete_def : (toDiscrete : α ≃ WithDiscrete α) = Equiv.refl α := rfl

/-- Definitional unfolding of `WithDiscrete.ofDiscrete`. -/
theorem ofDiscrete_def : (ofDiscrete : WithDiscrete α ≃ α) = Equiv.refl α := rfl

@[simp, grind =] theorem toDiscrete_ofDiscrete (x : WithDiscrete α) :
    toDiscrete (ofDiscrete x) = x := rfl

@[simp, grind =] theorem ofDiscrete_toDiscrete (x : α) : ofDiscrete (toDiscrete x) = x := rfl

@[simp] theorem toDiscrete_symm : (toDiscrete : α ≃ WithDiscrete α).symm = ofDiscrete := rfl

@[simp] theorem ofDiscrete_symm : (ofDiscrete : WithDiscrete α ≃ α).symm = toDiscrete := rfl

/-- Discrete topology `⊥` on `WithDiscrete α`. -/
instance instTopologicalSpace (α : Type*) : TopologicalSpace (WithDiscrete α) := ⊥

/-- `WithDiscrete α` always carries the discrete topology. -/
instance instDiscreteTopology (α : Type*) : DiscreteTopology (WithDiscrete α) := ⟨rfl⟩

/-- `WithDiscrete α` inherits `Inhabited` from `α`. -/
instance instInhabited [Inhabited α] : Inhabited (WithDiscrete α) := ⟨toDiscrete default⟩

/-- `WithDiscrete α` inherits `Countable` from `α`. -/
instance instCountable [Countable α] : Countable (WithDiscrete α) := inferInstanceAs (Countable α)

/-- `WithDiscrete α` inherits `Finite` from `α`. -/
instance instFinite [Finite α] : Finite (WithDiscrete α) := inferInstanceAs (Finite α)

/-- `WithDiscrete α` inherits `Nontrivial` from `α`. -/
instance instNontrivial [Nontrivial α] : Nontrivial (WithDiscrete α) :=
  inferInstanceAs (Nontrivial α)

/-- `WithDiscrete α` inherits `Subsingleton` from `α`. -/
instance instSubsingleton [Subsingleton α] : Subsingleton (WithDiscrete α) :=
  inferInstanceAs (Subsingleton α)

/-- `WithDiscrete α` inherits `CommGroup` identically from `α`. -/
instance instCommGroup [CommGroup α] : CommGroup (WithDiscrete α) := inferInstanceAs (CommGroup α)

/-- `WithDiscrete α` is a topological group because it is discrete. -/
instance instIsTopologicalGroup [CommGroup α] : IsTopologicalGroup (WithDiscrete α) := inferInstance

@[simp] theorem toDiscrete_one [CommGroup α] : toDiscrete (1 : α) = 1 := rfl

@[simp] theorem toDiscrete_mul [CommGroup α] (a b : α) :
    toDiscrete (a * b) = toDiscrete a * toDiscrete b := rfl

@[simp] theorem toDiscrete_inv [CommGroup α] (a : α) : toDiscrete a⁻¹ = (toDiscrete a)⁻¹ := rfl

@[simp] theorem ofDiscrete_one [CommGroup α] : ofDiscrete (1 : WithDiscrete α) = 1 := rfl

@[simp] theorem ofDiscrete_mul [CommGroup α] (a b : WithDiscrete α) :
    ofDiscrete (a * b) = ofDiscrete a * ofDiscrete b := rfl

@[simp] theorem ofDiscrete_inv [CommGroup α] (a : WithDiscrete α) :
    ofDiscrete a⁻¹ = (ofDiscrete a)⁻¹ := rfl

end WithDiscrete

/-- The compact Hausdorff additive abelian dual group `Additive (PontryaginDual (WithDiscrete Λ))`
of a commutative group `Λ` endowed with the discrete topology. -/
def DiscreteDual (Λ : Type*) [CommGroup Λ] : Type _ :=
  Additive (PontryaginDual (WithDiscrete Λ))

namespace DiscreteDual
variable {Λ : Type*} [CommGroup Λ]

/-- Additive commutative group structure on `DiscreteDual Λ`. -/
instance instAddCommGroup : AddCommGroup (DiscreteDual Λ) :=
  inferInstanceAs (AddCommGroup (Additive (PontryaginDual (WithDiscrete Λ))))

/-- Zero element of `DiscreteDual Λ`. -/
instance instInhabited : Inhabited (DiscreteDual Λ) := ⟨0⟩

/-- Compact Hausdorff topology on `DiscreteDual Λ`, inherited from `PontryaginDual`. -/
instance instTopologicalSpace : TopologicalSpace (DiscreteDual Λ) :=
  inferInstanceAs (TopologicalSpace (Additive (PontryaginDual (WithDiscrete Λ))))

/-- `DiscreteDual Λ` is a topological additive group. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (DiscreteDual Λ) :=
  inferInstanceAs (IsTopologicalAddGroup (Additive (PontryaginDual (WithDiscrete Λ))))

/-- `DiscreteDual Λ` is compact, being the Pontryagin dual of a discrete group. -/
instance instCompactSpace : CompactSpace (DiscreteDual Λ) :=
  inferInstanceAs (CompactSpace (Additive (PontryaginDual (WithDiscrete Λ))))

/-- `DiscreteDual Λ` is Hausdorff. -/
instance instT2Space : T2Space (DiscreteDual Λ) :=
  inferInstanceAs (T2Space (PontryaginDual (WithDiscrete Λ)))

/-- Canonical Borel measurable space on `DiscreteDual Λ`. -/
instance instMeasurableSpace : MeasurableSpace (DiscreteDual Λ) := borel (DiscreteDual Λ)

/-- `DiscreteDual Λ` carries its Borel $\sigma$-algebra. -/
instance instBorelSpace : BorelSpace (DiscreteDual Λ) := ⟨rfl⟩

/-- Function-like evaluation of `ψ : DiscreteDual Λ` on elements of `Λ`. -/
instance instFunLike : FunLike (DiscreteDual Λ) Λ Circle where
  coe ψ χ := (Additive.toMul (α := PontryaginDual (WithDiscrete Λ)) ψ) (WithDiscrete.toDiscrete χ)
  coe_injective _ _ h :=
    (Additive.toMul (α := PontryaginDual (WithDiscrete Λ))).injective <|
      PontryaginDual.ext fun x ↦ congrFun h (WithDiscrete.ofDiscrete x)

/-- Extensionality for `DiscreteDual Λ`: elements agree iff they agree at every `χ : Λ`. -/
@[ext] theorem ext {ψ₁ ψ₂ : DiscreteDual Λ} (h : ∀ χ : Λ, ψ₁ χ = ψ₂ χ) : ψ₁ = ψ₂ :=
  DFunLike.ext _ _ h

/-- Construct an element of `DiscreteDual Λ` from an algebraic homomorphism `Λ →* Circle`. -/
def mk (f : Λ →* Circle) : DiscreteDual Λ :=
  Additive.ofMul
    ({ toFun := fun x ↦ f (WithDiscrete.ofDiscrete x)
       map_one' := map_one f
       map_mul' := fun x y ↦ map_mul f (WithDiscrete.ofDiscrete x) (WithDiscrete.ofDiscrete y)
       continuous_toFun := continuous_of_discreteTopology } :
      PontryaginDual (WithDiscrete Λ))

@[simp, grind =] theorem mk_apply (f : Λ →* Circle) (χ : Λ) : mk f χ = f χ := rfl

@[simp, grind =] theorem zero_apply (χ : Λ) : (0 : DiscreteDual Λ) χ = 1 := rfl

@[simp, grind =] theorem add_apply (ψ₁ ψ₂ : DiscreteDual Λ) (χ : Λ) :
    (ψ₁ + ψ₂) χ = ψ₁ χ * ψ₂ χ := rfl

@[simp, grind =] theorem neg_apply (ψ : DiscreteDual Λ) (χ : Λ) : (-ψ) χ = (ψ χ)⁻¹ := rfl

@[simp, grind =] theorem sub_apply (ψ₁ ψ₂ : DiscreteDual Λ) (χ : Λ) :
    (ψ₁ - ψ₂) χ = ψ₁ χ * (ψ₂ χ)⁻¹ := by rw [sub_eq_add_neg, add_apply, neg_apply]

@[simp, grind =] theorem zsmul_apply (k : ℤ) (ψ : DiscreteDual Λ) (χ : Λ) :
    (k • ψ) χ = (ψ χ) ^ k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ _ ih => rw [add_zsmul, one_zsmul, add_apply, ih, zpow_add_one]
  | pred _ ih =>
    rw [sub_zsmul, one_zsmul, sub_eq_add_neg, add_apply, neg_apply, ih, ← zpow_neg_one, ← zpow_add]

@[simp, grind =] theorem apply_one (ψ : DiscreteDual Λ) : ψ 1 = 1 :=
  map_one (Additive.toMul (α := PontryaginDual (WithDiscrete Λ)) ψ)

@[simp, grind =] theorem apply_mul (ψ : DiscreteDual Λ) (χ₁ χ₂ : Λ) :
    ψ (χ₁ * χ₂) = ψ χ₁ * ψ χ₂ :=
  map_mul (Additive.toMul (α := PontryaginDual (WithDiscrete Λ)) ψ)
    (WithDiscrete.toDiscrete χ₁) (WithDiscrete.toDiscrete χ₂)

@[simp, grind =] theorem apply_inv (ψ : DiscreteDual Λ) (χ : Λ) : ψ χ⁻¹ = (ψ χ)⁻¹ :=
  map_inv (Additive.toMul (α := PontryaginDual (WithDiscrete Λ)) ψ) (WithDiscrete.toDiscrete χ)

@[simp, grind =] theorem apply_zpow (ψ : DiscreteDual Λ) (χ : Λ) (k : ℤ) :
    ψ (χ ^ k) = (ψ χ) ^ k :=
  map_zpow (Additive.toMul (α := PontryaginDual (WithDiscrete Λ)) ψ) (WithDiscrete.toDiscrete χ) k

/-- The evaluation map `DiscreteDual Λ → (Λ → Circle)` is a closed topological embedding. -/
theorem isClosedEmbedding_coeFn : IsClosedEmbedding (fun (ψ : DiscreteDual Λ) (χ : Λ) ↦ ψ χ) := by
  have hce := ContinuousMonoidHom.isClosedEmbedding_coe (A := WithDiscrete Λ) (B := Circle)
  let hpi := Homeomorph.piCongrLeft (Y := fun _ ↦ Circle) (WithDiscrete.ofDiscrete (α := Λ))
  have hcomp : (fun (ψ : DiscreteDual Λ) (χ : Λ) ↦ ψ χ) =
      hpi ∘ (fun (f : PontryaginDual (WithDiscrete Λ)) (x : WithDiscrete Λ) ↦ f x) ∘
        (Additive.toMul (α := PontryaginDual (WithDiscrete Λ))) := funext fun ψ ↦ funext fun χ ↦
    (Homeomorph.piCongrLeft_apply_apply (Y := fun _ ↦ Circle) (WithDiscrete.ofDiscrete (α := Λ))
      (fun x : WithDiscrete Λ ↦ (Additive.toMul (α := PontryaginDual (WithDiscrete Λ)) ψ) x)
      (WithDiscrete.toDiscrete χ)).symm
  rw [hcomp]
  exact hpi.isClosedEmbedding.comp (hce.comp (Homeomorph.refl _).isClosedEmbedding)

/-- Evaluation at any fixed `χ : Λ` is continuous on `DiscreteDual Λ`. -/
theorem continuous_eval (χ : Λ) : Continuous (fun ψ : DiscreteDual Λ ↦ ψ χ) :=
  (continuous_apply χ).comp isClosedEmbedding_coeFn.continuous

/-- A map into `DiscreteDual Λ` is continuous iff its evaluation at every `χ : Λ` is continuous. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → DiscreteDual Λ} :
    Continuous f ↔ ∀ χ : Λ, Continuous (fun x ↦ f x χ) :=
  isClosedEmbedding_coeFn.isInducing.continuous_iff.trans continuous_pi_iff

/-- When `Λ` is countable, `DiscreteDual Λ` is second-countable (embedding into `Λ → Circle`). -/
instance instSecondCountableTopology [Countable Λ] : SecondCountableTopology (DiscreteDual Λ) :=
  isClosedEmbedding_coeFn.isInducing.secondCountableTopology

/-- When `Λ` is countable, addition on `DiscreteDual Λ` is jointly Borel measurable. -/
instance instMeasurableAdd₂ [Countable Λ] : MeasurableAdd₂ (DiscreteDual Λ) := inferInstance

/-- If `Λ` is a subsingleton, then `DiscreteDual Λ` is a subsingleton. -/
instance instSubsingleton [Subsingleton Λ] : Subsingleton (DiscreteDual Λ) :=
  ⟨fun _ _ ↦ ext fun χ ↦ by rw [Subsingleton.elim χ 1, apply_one, apply_one]⟩

private lemma exists_discreteDual_apply_ne_one {χ : Λ} (hχ : χ ≠ 1) :
    ∃ ψ : DiscreteDual Λ, ψ χ ≠ 1 := by
  obtain ⟨f, hf⟩ := AddCommGroup.exists_addMonoidHom_unitAddCircle_apply_ne_zero
    (show Additive.ofMul χ ≠ (0 : Additive Λ) from fun h ↦ hχ (Additive.ofMul.injective h))
  let g : Λ →* Circle :=
    { toFun := fun a ↦ Additive.toMul (unitAddCircleEquivAdditiveCircle (f (Additive.ofMul a)))
      map_one' := by
        change Additive.toMul (unitAddCircleEquivAdditiveCircle (f 0)) = 1
        rw [map_zero, map_zero]; rfl
      map_mul' := fun a b ↦ by
        change Additive.toMul (unitAddCircleEquivAdditiveCircle
          (f (Additive.ofMul a + Additive.ofMul b))) = _
        rw [map_add, map_add]; rfl }
  exact ⟨mk g, fun h1 ↦ hf <| unitAddCircleEquivAdditiveCircle.injective
    ((Additive.toMul.injective h1).trans (map_zero unitAddCircleEquivAdditiveCircle).symm)⟩

/-- If `Λ` is nontrivial, then `DiscreteDual Λ` is nontrivial. -/
instance instNontrivial [Nontrivial Λ] : Nontrivial (DiscreteDual Λ) := by
  obtain ⟨χ, hχ⟩ := exists_ne (1 : Λ)
  obtain ⟨ψ, hψ⟩ := exists_discreteDual_apply_ne_one hχ
  exact ⟨⟨ψ, 0, fun h ↦ hψ (by simp [h])⟩⟩

end DiscreteDual

/-! ### 3. Characters of `DiscreteDual Λ` and Dense Evaluation Embeddings -/

section EvalChar
variable (Λ : Type*) [CommGroup Λ]

/-- Evaluation at `χ : Λ` viewed as a continuous character of `DiscreteDual Λ`. -/
def evalChar (χ : Λ) : PontryaginDual (Multiplicative (DiscreteDual Λ)) where
  toFun z := (Multiplicative.toAdd z) χ
  map_one' := DiscreteDual.zero_apply χ
  map_mul' z₁ z₂ := DiscreteDual.add_apply (Multiplicative.toAdd z₁) (Multiplicative.toAdd z₂) χ
  continuous_toFun := (DiscreteDual.continuous_eval χ).comp continuous_toAdd

@[simp, grind =] theorem evalChar_apply (χ : Λ) (z : Multiplicative (DiscreteDual Λ)) :
    evalChar Λ χ z = (Multiplicative.toAdd z) χ := rfl

@[simp] theorem evalChar_one : evalChar Λ 1 = 1 :=
  PontryaginDual.ext fun z ↦ DiscreteDual.apply_one (Multiplicative.toAdd z)

@[simp] theorem evalChar_mul (χ₁ χ₂ : Λ) : evalChar Λ (χ₁ * χ₂) = evalChar Λ χ₁ * evalChar Λ χ₂ :=
  PontryaginDual.ext fun z ↦ DiscreteDual.apply_mul (Multiplicative.toAdd z) χ₁ χ₂

@[simp] theorem evalChar_inv (χ : Λ) : evalChar Λ χ⁻¹ = (evalChar Λ χ)⁻¹ :=
  PontryaginDual.ext fun z ↦ DiscreteDual.apply_inv (Multiplicative.toAdd z) χ

/-- `evalChar Λ` is injective by algebraic character separation into `UnitAddCircle`. -/
theorem injective_evalChar : Injective (evalChar Λ) := fun χ₁ χ₂ h ↦ by
  by_contra hne
  obtain ⟨ψ, hψ⟩ := DiscreteDual.exists_discreteDual_apply_ne_one
    (show χ₁ * χ₂⁻¹ ≠ 1 from fun h1 ↦ hne (mul_inv_eq_one.mp h1))
  have heq : ψ χ₁ = ψ χ₂ := DFunLike.congr_fun h (Multiplicative.ofAdd ψ)
  exact hψ (by rw [DiscreteDual.apply_mul, DiscreteDual.apply_inv, heq, mul_inv_cancel])

/-- Every continuous character of `DiscreteDual Λ` is evaluation at some `χ : Λ`, proved via
Stone–Weierstrass on `C(DiscreteDual Λ, ℂ)` and character orthogonality. -/
theorem surjective_evalChar : Surjective (evalChar Λ) := fun Φ ↦ by
  let mon : Λ → C(DiscreteDual Λ, ℂ) := fun χ ↦ haarCharacterCMap (evalChar Λ χ)
  let A : StarSubalgebra ℂ C(DiscreteDual Λ, ℂ) :=
    { toSubalgebra := Algebra.adjoin ℂ (Set.range mon)
      star_mem' := by
        change Algebra.adjoin ℂ (Set.range mon) ≤ star (Algebra.adjoin ℂ (Set.range mon))
        exact Algebra.adjoin_le fun _ ⟨χ, hχ⟩ ↦ hχ ▸ Algebra.subset_adjoin ⟨χ⁻¹,
          ContinuousMap.ext fun _ ↦ by
            simp [mon, haarCharacterCMap_apply, evalChar_inv, ← Circle.coe_inv_eq_conj]⟩ }
  have hA_span : Subalgebra.toSubmodule A.toSubalgebra = Submodule.span ℂ (Set.range mon) := by
    apply Algebra.adjoin_eq_span_of_subset
    refine Subset.trans (fun x hx ↦ ?_) Submodule.subset_span
    refine Submonoid.closure_induction (fun _ ↦ id)
      ⟨1, ContinuousMap.ext fun _ ↦ by simp [mon, haarCharacterCMap_apply, evalChar_one]⟩ ?_ hx
    rintro _ _ _ _ ⟨χ₁, rfl⟩ ⟨χ₂, rfl⟩
    exact ⟨χ₁ * χ₂, ContinuousMap.ext fun _ ↦ by simp [mon, haarCharacterCMap_apply, evalChar_mul]⟩
  have hA_dense : A.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A fun z₁ z₂ hne ↦ by
      have hex : ∃ χ : Λ, z₁ χ ≠ z₂ χ := by
        by_contra hall; push Not at hall; exact hne (DiscreteDual.ext hall)
      rcases hex with ⟨χ, hχ⟩
      exact ⟨_, ⟨mon χ, Algebra.subset_adjoin ⟨χ, rfl⟩, rfl⟩, fun heq ↦
        hχ (Circle.coe_injective (by simpa [mon, haarCharacterCMap_apply] using heq))⟩
  by_contra hno; push Not at hno
  have horth_span : ∀ f ∈ Submodule.span ℂ (Set.range mon),
      haarFourierCoeff (f : DiscreteDual Λ → ℂ) Φ = 0 := fun f hf ↦ by
    induction hf using Submodule.span_induction with
    | mem _ hx => rcases hx with ⟨χ, rfl⟩; exact haarFourierCoeff_char_of_ne (hno χ)
    | zero => exact haarFourierCoeff_zero Φ
    | add x y _ _ hx hy =>
      rw [show ((x + y : C(DiscreteDual Λ, ℂ)) : DiscreteDual Λ → ℂ) =
          (x : DiscreteDual Λ → ℂ) + (y : DiscreteDual Λ → ℂ) from rfl,
        haarFourierCoeff_add (x.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
          (y.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)), hx, hy, add_zero]
    | smul c x _ hx =>
      rw [show ((c • x : C(DiscreteDual Λ, ℂ)) : DiscreteDual Λ → ℂ) =
          c • (x : DiscreteDual Λ → ℂ) from rfl, haarFourierCoeff_smul, hx, mul_zero]
  let ΦC : C(DiscreteDual Λ, ℂ) := haarCharacterCMap Φ
  have hmem_cl : ΦC ∈ closure (A : Set C(DiscreteDual Λ, ℂ)) := by
    have htop : ΦC ∈ A.topologicalClosure := hA_dense ▸ StarSubalgebra.mem_top
    rwa [← SetLike.mem_coe, StarSubalgebra.topologicalClosure_coe] at htop
  obtain ⟨f, hfA, hdist⟩ := Metric.mem_closure_iff.mp hmem_cl (1 / 2) (by norm_num)
  rw [dist_eq_norm] at hdist
  have hdiff_coeff : haarFourierCoeff ((ΦC - f : C(DiscreteDual Λ, ℂ)) : DiscreteDual Λ → ℂ) Φ =
      1 := by
    have hsub : ((ΦC - f : C(DiscreteDual Λ, ℂ)) : DiscreteDual Λ → ℂ) =
        (ΦC : DiscreteDual Λ → ℂ) + ((-1 : ℂ) • (f : DiscreteDual Λ → ℂ)) :=
      funext fun _ ↦ by simp [sub_eq_add_neg]
    have hΦ_int : Integrable (ΦC : DiscreteDual Λ → ℂ) (addHaarProb (DiscreteDual Λ)) :=
      ΦC.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hf_int : Integrable ((-1 : ℂ) • (f : DiscreteDual Λ → ℂ)) (addHaarProb (DiscreteDual Λ)) :=
      (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)).smul (-1 : ℂ)
    rw [hsub, haarFourierCoeff_add hΦ_int hf_int, haarFourierCoeff_smul,
      horth_span f (hA_span ▸ hfA), mul_zero, add_zero, haarFourierCoeff_char_self]
  have hle : (1 : ℝ) ≤ ‖ΦC - f‖ := by
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := by norm_num
      _ = ‖haarFourierCoeff ((ΦC - f : C(DiscreteDual Λ, ℂ)) : DiscreteDual Λ → ℂ) Φ‖ := by
          rw [hdiff_coeff]
      _ ≤ ∫ z, ‖(ΦC - f) z‖ ∂(addHaarProb (DiscreteDual Λ)) :=
          norm_haarFourierCoeff_le_integral_norm _ Φ
      _ ≤ ∫ _z, ‖ΦC - f‖ ∂(addHaarProb (DiscreteDual Λ)) :=
          integral_mono ((ΦC - f).continuous.norm.integrable_of_hasCompactSupport
            (.of_compactSpace _)) (integrable_const _) fun z ↦ (ΦC - f).norm_coe_le_norm z
      _ = ‖ΦC - f‖ := by simp
  linarith

/-- Canonical group isomorphism `Λ ≃* PontryaginDual (Multiplicative (DiscreteDual Λ))` sending
`χ` to evaluation `evalChar Λ χ`. -/
def evalCharEquiv : Λ ≃* PontryaginDual (Multiplicative (DiscreteDual Λ)) :=
  MulEquiv.ofBijective
    ({ toFun := evalChar Λ, map_one' := evalChar_one Λ, map_mul' := evalChar_mul Λ } :
      Λ →* PontryaginDual (Multiplicative (DiscreteDual Λ)))
    ⟨injective_evalChar Λ, surjective_evalChar Λ⟩

@[simp, grind =] theorem evalCharEquiv_apply (χ : Λ) : evalCharEquiv Λ χ = evalChar Λ χ := rfl

@[simp] theorem evalChar_evalCharEquiv_symm (γ : PontryaginDual (Multiplicative (DiscreteDual Λ))) :
    evalChar Λ ((evalCharEquiv Λ).symm γ) = γ := (evalCharEquiv Λ).apply_symm_apply γ

end EvalChar

/-! ### 4. Dense Embeddings and Induced Endomorphisms on `DiscreteDual Λ` -/

section DenseEmbeddingAndEndos
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]

private lemma t2Space_quotient_of_isClosed {K : Type*} [AddCommGroup K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] {S : AddSubgroup K} (hS : IsClosed (S : Set K)) :
    T2Space (K ⧸ S) :=
  IsTopologicalAddGroup.t2Space_iff_zero_closed.mpr <|
    (QuotientAddGroup.isQuotientMap_mk S).isClosed_preimage.mp <| by
      rwa [show (QuotientAddGroup.mk : K → K ⧸ S) ⁻¹' {0} = (S : Set K) by
        ext z; simp [QuotientAddGroup.eq_zero_iff]]

private lemma surjective_quotient_map_of_denseRange {K : Type*} [AddCommGroup K]
    [TopologicalSpace K] [IsTopologicalAddGroup K] {τ : G →ₜ+ K} (hτ : DenseRange τ)
    {H : AddSubgroup G} [H.FiniteIndex] {S : AddSubgroup K} (hS : IsClosed (S : Set K))
    (hle : H.map τ.toAddMonoidHom ≤ S) :
    Surjective (QuotientAddGroup.map H S τ.toAddMonoidHom
      (AddSubgroup.map_le_iff_le_comap.mp hle)) := by
  have _ : T2Space (K ⧸ S) := t2Space_quotient_of_isClosed hS
  let q := QuotientAddGroup.map H S τ.toAddMonoidHom (AddSubgroup.map_le_iff_le_comap.mp hle)
  have hrange : Set.range q = Set.range (QuotientAddGroup.mk ∘ τ) := by
    ext y; refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨g, hg⟩ ↦ ⟨QuotientAddGroup.mk g, hg⟩⟩
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective x; exact ⟨g, hx⟩
  have hdense : Dense (Set.range q) :=
    hrange ▸ QuotientAddGroup.mk_surjective.denseRange.comp hτ QuotientAddGroup.continuous_mk
  rw [← range_eq_univ, ← (Set.finite_range q).isClosed.closure_eq, hdense.closure_eq]

/-- Canonical continuous evaluation homomorphism `G →ₜ+ DiscreteDual Λ` sending `g` to
`χ ↦ χ.1 (Multiplicative.ofAdd g)`. -/
def evalToDual (Λ : Subgroup (PontryaginDual (Multiplicative G))) : G →ₜ+ DiscreteDual Λ where
  toFun g := DiscreteDual.mk
    { toFun := fun χ ↦ χ.val (Multiplicative.ofAdd g)
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  map_zero' := DiscreteDual.ext fun χ ↦ by simp [DiscreteDual.mk_apply]
  map_add' g₁ g₂ := DiscreteDual.ext fun χ ↦ by
    change χ.val (Multiplicative.ofAdd (g₁ + g₂)) =
      χ.val (Multiplicative.ofAdd g₁) * χ.val (Multiplicative.ofAdd g₂)
    rw [ofAdd_add, map_mul]
  continuous_toFun := DiscreteDual.continuous_iff.mpr fun χ ↦
    (map_continuous χ.val).comp continuous_ofAdd

@[simp, grind =] theorem evalToDual_apply (Λ : Subgroup (PontryaginDual (Multiplicative G)))
    (g : G) (χ : Λ) : evalToDual Λ g χ = χ.val (Multiplicative.ofAdd g) := rfl

/-- **Dense range of canonical evaluation**: for any subgroup `Λ` of continuous characters on `G`,
the evaluation homomorphism `evalToDual Λ : G →ₜ+ DiscreteDual Λ` has dense range. -/
theorem denseRange_evalToDual (Λ : Subgroup (PontryaginDual (Multiplicative G))) :
    DenseRange (evalToDual Λ) := by
  let H : AddSubgroup (DiscreteDual Λ) := (evalToDual Λ).toAddMonoidHom.range.topologicalClosure
  have _ : T2Space (DiscreteDual Λ ⧸ H) :=
    t2Space_quotient_of_isClosed (AddSubgroup.isClosed_topologicalClosure _)
  have _ : T1Space (Multiplicative (DiscreteDual Λ ⧸ H)) :=
    inferInstanceAs (T1Space (DiscreteDual Λ ⧸ H))
  have _ : CompactSpace (DiscreteDual Λ ⧸ H) := isCompact_univ_iff.mp <| by
    rw [← QuotientAddGroup.mk_surjective.range_eq]
    exact isCompact_range QuotientAddGroup.continuous_mk
  intro ψ; by_contra hnot
  have hnotH : ψ ∉ H := fun hmem ↦ hnot <|
    (show (H : Set (DiscreteDual Λ)) = closure (Set.range (evalToDual Λ)) by
      simp [H, AddMonoidHom.coe_range]) ▸ hmem
  have hmk_ne : (QuotientAddGroup.mk ψ : DiscreteDual Λ ⧸ H) ≠ 0 :=
    fun h0 ↦ hnotH ((QuotientAddGroup.eq_zero_iff ψ).mp h0)
  obtain ⟨β, hβ⟩ := TopologicalGroup.exists_character_apply_ne_of_compactSpace
    (K := Multiplicative (DiscreteDual Λ ⧸ H))
    (show Multiplicative.ofAdd (QuotientAddGroup.mk ψ : DiscreteDual Λ ⧸ H) ≠ 1 from
      fun h1 ↦ hmk_ne (Multiplicative.ofAdd.injective h1))
  let qHom : DiscreteDual Λ →ₜ+ DiscreteDual Λ ⧸ H :=
    ⟨QuotientAddGroup.mk' H, QuotientAddGroup.continuous_mk⟩
  let α : PontryaginDual (Multiplicative (DiscreteDual Λ)) := dualMap qHom β
  obtain ⟨χ, hχ⟩ := surjective_evalChar Λ α
  have hχ_one : χ = 1 := Subtype.ext <| PontryaginDual.ext fun x ↦ by
    have hmk0 : qHom (evalToDual Λ (Multiplicative.toAdd x)) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr
        (AddSubgroup.le_topologicalClosure _ ⟨Multiplicative.toAdd x, rfl⟩)
    have hev : χ.val x = α (Multiplicative.ofAdd (evalToDual Λ (Multiplicative.toAdd x))) :=
      DFunLike.congr_fun hχ (Multiplicative.ofAdd (evalToDual Λ (Multiplicative.toAdd x)))
    rw [hev]
    change β (Multiplicative.ofAdd (qHom (evalToDual Λ (Multiplicative.toAdd x)))) = 1
    rw [hmk0]; exact map_one β
  have hα_one : α = 1 := hχ.symm.trans (hχ_one ▸ evalChar_one Λ)
  exact hβ ((show α (Multiplicative.ofAdd ψ) = 1 by rw [hα_one]; rfl).trans (map_one β).symm)

/-- When `G` is compact, `evalToDual Λ : G →ₜ+ DiscreteDual Λ` is surjective. -/
theorem surjective_evalToDual_of_compactSpace [CompactSpace G]
    (Λ : Subgroup (PontryaginDual (Multiplicative G))) : Surjective (evalToDual Λ) := by
  have hclosed : IsClosed (Set.range (evalToDual Λ)) :=
    (isCompact_range (evalToDual Λ).continuous).isClosed
  rw [← range_eq_univ, ← hclosed.closure_eq]
  exact (denseRange_evalToDual Λ).closure_eq

/-- For a dense-range continuous homomorphism `τ : G →ₜ+ K`, any closed subgroup `S ≤ K`
containing the image of a finite-index subgroup `H ≤ G` has finite index at most `H.index`. -/
theorem finiteIndex_and_index_le_of_denseRange_closed {K : Type*} [AddCommGroup K]
    [TopologicalSpace K] [IsTopologicalAddGroup K]
    {τ : G →ₜ+ K} (hτ : DenseRange τ) {H : AddSubgroup G} [H.FiniteIndex]
    {S : AddSubgroup K} (hS : IsClosed (S : Set K)) (hle : H.map τ.toAddMonoidHom ≤ S) :
    S.FiniteIndex ∧ S.index ≤ H.index := by
  have hq_surj := surjective_quotient_map_of_denseRange hτ hS hle
  have _ : Finite (K ⧸ S) := Finite.of_surjective _ hq_surj
  exact ⟨AddSubgroup.finiteIndex_of_finite_quotient,
    by rw [AddSubgroup.index, AddSubgroup.index]; exact Nat.card_le_card_of_surjective _ hq_surj⟩

/-- Continuous endomorphism of `DiscreteDual Λ` induced by a continuous endomorphism `φ : G →ₜ+ G`
preserving the character subgroup `Λ`. -/
def inducedDualEndo (Λ : Subgroup (PontryaginDual (Multiplicative G)))
    (φ : G →ₜ+ G) (hΛ : ∀ χ ∈ Λ, dualMap φ χ ∈ Λ) :
    DiscreteDual Λ →ₜ+ DiscreteDual Λ where
  toFun ψ := DiscreteDual.mk
    { toFun := fun χ ↦ ψ ⟨dualMap φ χ.val, hΛ χ.val χ.property⟩
      map_one' := by
        rw [show (⟨dualMap φ (1 : Λ).val, hΛ (1 : Λ).val (1 : Λ).property⟩ : Λ) = 1 from
          Subtype.ext (map_one (dualMap φ)), DiscreteDual.apply_one]
      map_mul' := fun χ₁ χ₂ ↦
        (congrArg ψ (Subtype.ext (map_mul (dualMap φ) χ₁.val χ₂.val) :
          (⟨dualMap φ (χ₁ * χ₂).val, hΛ (χ₁ * χ₂).val (χ₁ * χ₂).property⟩ : Λ) =
            ⟨dualMap φ χ₁.val, hΛ χ₁.val χ₁.property⟩ * ⟨dualMap φ χ₂.val,
              hΛ χ₂.val χ₂.property⟩)).trans
          (DiscreteDual.apply_mul ψ _ _) }
  map_zero' := DiscreteDual.ext fun _ ↦ rfl
  map_add' _ _ := DiscreteDual.ext fun _ ↦ rfl
  continuous_toFun := DiscreteDual.continuous_iff.mpr fun χ ↦
    DiscreteDual.continuous_eval (⟨dualMap φ χ.val, hΛ χ.val χ.property⟩ : Λ)

@[simp, grind =] theorem inducedDualEndo_apply (Λ : Subgroup (PontryaginDual (Multiplicative G)))
    (φ : G →ₜ+ G) (hΛ : ∀ χ ∈ Λ, dualMap φ χ ∈ Λ) (ψ : DiscreteDual Λ) (χ : Λ) :
    inducedDualEndo Λ φ hΛ ψ χ = ψ ⟨dualMap φ χ.val, hΛ χ.val χ.property⟩ := rfl

@[simp] theorem inducedDualEndo_evalToDual (Λ : Subgroup (PontryaginDual (Multiplicative G)))
    (φ : G →ₜ+ G) (hΛ : ∀ χ ∈ Λ, dualMap φ χ ∈ Λ) (g : G) :
    inducedDualEndo Λ φ hΛ (evalToDual Λ g) = evalToDual Λ (φ g) := DiscreteDual.ext fun _ ↦ rfl

/-- Bundled intertwining identity `(inducedDualEndo Λ φ hΛ).comp (evalToDual Λ) =
(evalToDual Λ).comp φ`. -/
theorem inducedDualEndo_comp_evalToDual (Λ : Subgroup (PontryaginDual (Multiplicative G)))
    (φ : G →ₜ+ G) (hΛ : ∀ χ ∈ Λ, dualMap φ χ ∈ Λ) :
    (inducedDualEndo Λ φ hΛ).comp (evalToDual Λ) = (evalToDual Λ).comp φ :=
  ContinuousAddMonoidHom.ext (inducedDualEndo_evalToDual Λ φ hΛ)

/-- Covariant functoriality of `inducedDualEndo` under composition. -/
theorem inducedDualEndo_comp (Λ : Subgroup (PontryaginDual (Multiplicative G)))
    (φ₁ φ₂ : G →ₜ+ G) (h₁ : ∀ χ ∈ Λ, dualMap φ₁ χ ∈ Λ) (h₂ : ∀ χ ∈ Λ, dualMap φ₂ χ ∈ Λ)
    (h₁₂ : ∀ χ ∈ Λ, dualMap (φ₁.comp φ₂) χ ∈ Λ) :
    (inducedDualEndo Λ φ₁ h₁).comp (inducedDualEndo Λ φ₂ h₂) =
      inducedDualEndo Λ (φ₁.comp φ₂) h₁₂ :=
  ContinuousAddMonoidHom.ext fun ψ ↦ DiscreteDual.ext fun χ ↦ by
    change inducedDualEndo Λ φ₁ h₁ (inducedDualEndo Λ φ₂ h₂ ψ) χ = _
    rw [inducedDualEndo_apply, inducedDualEndo_apply, inducedDualEndo_apply]; congr 1

/-- `inducedDualEndo` preserves commutativity of endomorphisms. -/
theorem inducedDualEndo_comm (Λ : Subgroup (PontryaginDual (Multiplicative G)))
    {φ₁ φ₂ : G →ₜ+ G} (h₁ : ∀ χ ∈ Λ, dualMap φ₁ χ ∈ Λ) (h₂ : ∀ χ ∈ Λ, dualMap φ₂ χ ∈ Λ)
    (hcomm : φ₁.comp φ₂ = φ₂.comp φ₁) :
    (inducedDualEndo Λ φ₁ h₁).comp (inducedDualEndo Λ φ₂ h₂) =
      (inducedDualEndo Λ φ₂ h₂).comp (inducedDualEndo Λ φ₁ h₁) :=
  ContinuousAddMonoidHom.ext fun ψ ↦ DiscreteDual.ext fun χ ↦ by
    change inducedDualEndo Λ φ₁ h₁ (inducedDualEndo Λ φ₂ h₂ ψ) χ =
      inducedDualEndo Λ φ₂ h₂ (inducedDualEndo Λ φ₁ h₁ ψ) χ
    rw [inducedDualEndo_apply, inducedDualEndo_apply, inducedDualEndo_apply, inducedDualEndo_apply]
    congr 1; apply Subtype.ext
    have h12 : dualMap (φ₁.comp φ₂) χ.val = dualMap (φ₂.comp φ₁) χ.val := by rw [hcomm]
    simpa [dualMap_comp] using h12

/-- `inducedDualEndo` preserves finite `ℤ`-linear relations among endomorphisms. -/
theorem inducedDualEndo_sum_zsmul_eq_zero {ι : Type*} [Fintype ι]
    (Λ : Subgroup (PontryaginDual (Multiplicative G)))
    (φ : ι → (G →ₜ+ G)) (hΛ : ∀ j, ∀ χ ∈ Λ, dualMap (φ j) χ ∈ Λ)
    (c : ι → ℤ) (hrel : ∀ x : G, ∑ j, c j • φ j x = 0) (ψ : DiscreteDual Λ) :
    ∑ j, c j • inducedDualEndo Λ (φ j) (hΛ j) ψ = 0 := by
  have hcont : Continuous (fun z : DiscreteDual Λ ↦
      ∑ j, c j • inducedDualEndo Λ (φ j) (hΛ j) z) := by
    classical
    have hsum : ∀ s : Finset ι, Continuous (fun z : DiscreteDual Λ ↦
        ∑ j ∈ s, c j • inducedDualEndo Λ (φ j) (hΛ j) z) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((continuous_zsmul (c a)).comp (inducedDualEndo Λ (φ a) (hΛ a)).continuous).add ih
    exact hsum Finset.univ
  refine (denseRange_evalToDual Λ).induction_on ψ (isClosed_eq hcont continuous_const) fun g ↦ ?_
  simp only [inducedDualEndo_evalToDual]
  calc ∑ j, c j • evalToDual Λ (φ j g)
      = ∑ j, evalToDual Λ (c j • φ j g) :=
        Finset.sum_congr rfl fun j _ ↦ (map_zsmul (evalToDual Λ) (c j) (φ j g)).symm
    _ = evalToDual Λ (∑ j, c j • φ j g) := (map_sum (evalToDual Λ) _ _).symm
    _ = 0 := by rw [hrel g, map_zero]

/-- If `φ` has finite-index range in `G`, then `inducedDualEndo Λ φ hΛ` has finite-index range
of index at most `φ.toAddMonoidHom.range.index`. -/
theorem inducedDualEndo_finiteIndex_and_index_range_le
    (Λ : Subgroup (PontryaginDual (Multiplicative G)))
    (φ : G →ₜ+ G) (hΛ : ∀ χ ∈ Λ, dualMap φ χ ∈ Λ) [φ.toAddMonoidHom.range.FiniteIndex] :
    (inducedDualEndo Λ φ hΛ).toAddMonoidHom.range.FiniteIndex ∧
      (inducedDualEndo Λ φ hΛ).toAddMonoidHom.range.index ≤ φ.toAddMonoidHom.range.index := by
  refine finiteIndex_and_index_le_of_denseRange_closed (denseRange_evalToDual Λ) ?_ ?_
  · simpa [AddMonoidHom.coe_range] using
      (isCompact_range (inducedDualEndo Λ φ hΛ).continuous).isClosed
  · rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩; exact ⟨evalToDual Λ g, inducedDualEndo_evalToDual Λ φ hΛ g⟩

/-- Discrete-domain specialization of `inducedDualEndo` for an algebraic endomorphism `φ : G →+ G`
preserving `Λ`. -/
def inducedDualEndoDiscrete [DiscreteTopology G]
    (Λ : Subgroup (PontryaginDual (Multiplicative G))) (φ : G →+ G)
    (hΛ : ∀ χ ∈ Λ, compChar φ continuous_of_discreteTopology χ ∈ Λ) :
    DiscreteDual Λ →ₜ+ DiscreteDual Λ :=
  inducedDualEndo Λ ⟨φ, continuous_of_discreteTopology⟩ hΛ

/-- Definitional unfolding of `TopologicalAddGroup.inducedDualEndoDiscrete`. -/
theorem inducedDualEndoDiscrete_def [DiscreteTopology G]
    (Λ : Subgroup (PontryaginDual (Multiplicative G))) (φ : G →+ G)
    (hΛ : ∀ χ ∈ Λ, compChar φ continuous_of_discreteTopology χ ∈ Λ) :
    inducedDualEndoDiscrete Λ φ hΛ = inducedDualEndo Λ ⟨φ, continuous_of_discreteTopology⟩ hΛ := rfl

@[simp, grind =] theorem inducedDualEndoDiscrete_apply [DiscreteTopology G]
    (Λ : Subgroup (PontryaginDual (Multiplicative G))) (φ : G →+ G)
    (hΛ : ∀ χ ∈ Λ, compChar φ continuous_of_discreteTopology χ ∈ Λ)
    (ψ : DiscreteDual Λ) (χ : Λ) :
    inducedDualEndoDiscrete Λ φ hΛ ψ χ =
      ψ ⟨compChar φ continuous_of_discreteTopology χ.val, hΛ χ.val χ.property⟩ := rfl

@[simp] theorem inducedDualEndoDiscrete_evalToDual [DiscreteTopology G]
    (Λ : Subgroup (PontryaginDual (Multiplicative G))) (φ : G →+ G)
    (hΛ : ∀ χ ∈ Λ, compChar φ continuous_of_discreteTopology χ ∈ Λ) (g : G) :
    inducedDualEndoDiscrete Λ φ hΛ (evalToDual Λ g) = evalToDual Λ (φ g) :=
  DiscreteDual.ext fun _ ↦ rfl

/-- `inducedDualEndoDiscrete` preserves commutativity of algebraic endomorphisms on discrete `G`. -/
theorem inducedDualEndoDiscrete_comm [DiscreteTopology G]
    (Λ : Subgroup (PontryaginDual (Multiplicative G))) {φ₁ φ₂ : G →+ G}
    (h₁ : ∀ χ ∈ Λ, compChar φ₁ continuous_of_discreteTopology χ ∈ Λ)
    (h₂ : ∀ χ ∈ Λ, compChar φ₂ continuous_of_discreteTopology χ ∈ Λ)
    (hcomm : φ₁.comp φ₂ = φ₂.comp φ₁) :
    (inducedDualEndoDiscrete Λ φ₁ h₁).comp (inducedDualEndoDiscrete Λ φ₂ h₂) =
      (inducedDualEndoDiscrete Λ φ₂ h₂).comp (inducedDualEndoDiscrete Λ φ₁ h₁) :=
  inducedDualEndo_comm Λ (φ₁ := ⟨φ₁, continuous_of_discreteTopology⟩)
    (φ₂ := ⟨φ₂, continuous_of_discreteTopology⟩) h₁ h₂
    (ContinuousAddMonoidHom.ext fun g ↦ DFunLike.congr_fun hcomm g)

/-- `inducedDualEndoDiscrete` preserves finite `ℤ`-linear relations on discrete `G`. -/
theorem inducedDualEndoDiscrete_sum_zsmul_eq_zero {ι : Type*} [Fintype ι] [DiscreteTopology G]
    (Λ : Subgroup (PontryaginDual (Multiplicative G))) (φ : ι → (G →+ G))
    (hΛ : ∀ j, ∀ χ ∈ Λ, compChar (φ j) continuous_of_discreteTopology χ ∈ Λ)
    (c : ι → ℤ) (hrel : ∀ x : G, ∑ j, c j • φ j x = 0) (ψ : DiscreteDual Λ) :
    ∑ j, c j • inducedDualEndoDiscrete Λ (φ j) (hΛ j) ψ = 0 :=
  inducedDualEndo_sum_zsmul_eq_zero Λ (fun j ↦ ⟨φ j, continuous_of_discreteTopology⟩) hΛ c hrel ψ

/-- Finite-index preservation and index bound for `inducedDualEndoDiscrete`. -/
theorem inducedDualEndoDiscrete_finiteIndex_and_index_range_le [DiscreteTopology G]
    (Λ : Subgroup (PontryaginDual (Multiplicative G))) (φ : G →+ G)
    (hΛ : ∀ χ ∈ Λ, compChar φ continuous_of_discreteTopology χ ∈ Λ) [φ.range.FiniteIndex] :
    (inducedDualEndoDiscrete Λ φ hΛ).toAddMonoidHom.range.FiniteIndex ∧
      (inducedDualEndoDiscrete Λ φ hΛ).toAddMonoidHom.range.index ≤ φ.range.index :=
  inducedDualEndo_finiteIndex_and_index_range_le Λ ⟨φ, continuous_of_discreteTopology⟩ hΛ

end DenseEmbeddingAndEndos

/-! ### 5. Group-Rotation Spectrum and Factor Projections -/

section GroupRotationSpectrum
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]

/-- A continuous character `ξ` is an `L²` eigenvalue of the group rotation `z ↦ z + evalToDual Λ g`
on `(DiscreteDual Λ, addHaarProb)` if there exists nonzero `f ∈ L²(DiscreteDual Λ)` with
`f (z + evalToDual Λ g) = ξ(g) * f(z)` a.e. for all `g : G`. -/
def IsRotationEigenvalue (Λ : Subgroup (PontryaginDual (Multiplicative G)))
    (ξ : PontryaginDual (Multiplicative G)) : Prop :=
  ∃ f : Lp ℂ 2 (addHaarProb (DiscreteDual Λ)), f ≠ 0 ∧
    ∀ g : G, (fun z ↦ f (z + evalToDual Λ g)) =ᵐ[addHaarProb (DiscreteDual Λ)]
      fun z ↦ (ξ (Multiplicative.ofAdd g) : ℂ) * f z

/-- Definitional unfolding of `TopologicalAddGroup.IsRotationEigenvalue`. -/
theorem isRotationEigenvalue_def (Λ : Subgroup (PontryaginDual (Multiplicative G)))
    (ξ : PontryaginDual (Multiplicative G)) :
    IsRotationEigenvalue Λ ξ ↔
      ∃ f : Lp ℂ 2 (addHaarProb (DiscreteDual Λ)), f ≠ 0 ∧
        ∀ g : G, (fun z ↦ f (z + evalToDual Λ g)) =ᵐ[addHaarProb (DiscreteDual Λ)]
          fun z ↦ (ξ (Multiplicative.ofAdd g) : ℂ) * f z := Iff.rfl

private lemma haarFourierCoeff_eq_zero_of_rotation_eigenfunction
    {Λ : Subgroup (PontryaginDual (Multiplicative G))} {ξ : PontryaginDual (Multiplicative G)}
    {f : DiscreteDual Λ → ℂ}
    (heig : ∀ g : G, (fun z ↦ f (z + evalToDual Λ g)) =ᵐ[addHaarProb (DiscreteDual Λ)]
      fun z ↦ (ξ (Multiplicative.ofAdd g) : ℂ) * f z)
    {γ : PontryaginDual (Multiplicative (DiscreteDual Λ))}
    (hne : ((evalCharEquiv Λ).symm γ).val ≠ ξ) : haarFourierCoeff f γ = 0 := by
  by_contra hcoeff; apply hne; refine PontryaginDual.ext fun x ↦ ?_
  set g : G := Multiplicative.toAdd x
  have h1 : haarFourierCoeff (fun z ↦ f (z + evalToDual Λ g)) γ =
      (ξ (Multiplicative.ofAdd g) : ℂ) * haarFourierCoeff f γ := by
    rw [haarFourierCoeff_congr_ae (heig g) γ]
    exact haarFourierCoeff_smul (ξ (Multiplicative.ofAdd g) : ℂ) f γ
  have h2 : haarFourierCoeff (fun z ↦ f (z + evalToDual Λ g)) γ =
      haarFourierCoeff f γ * (γ (Multiplicative.ofAdd (evalToDual Λ g)) : ℂ) := by
    rw [show (fun z : DiscreteDual Λ ↦ f (z + evalToDual Λ g)) =
      fun z ↦ f (evalToDual Λ g + z) from funext fun z ↦ by rw [add_comm],
      haarFourierCoeff_translate_add]
  have hγ : γ (Multiplicative.ofAdd (evalToDual Λ g)) =
      ((evalCharEquiv Λ).symm γ).val (Multiplicative.ofAdd g) :=
    calc γ (Multiplicative.ofAdd (evalToDual Λ g))
        = evalChar Λ ((evalCharEquiv Λ).symm γ) (Multiplicative.ofAdd (evalToDual Λ g)) := by
          rw [evalChar_evalCharEquiv_symm]
      _ = ((evalCharEquiv Λ).symm γ).val (Multiplicative.ofAdd g) := rfl
  have hmul : (((evalCharEquiv Λ).symm γ).val (Multiplicative.ofAdd g) : ℂ) * haarFourierCoeff f γ =
      (ξ (Multiplicative.ofAdd g) : ℂ) * haarFourierCoeff f γ := by rw [← hγ, mul_comm, ← h2, h1]
  exact Circle.coe_injective (by simpa [g] using mul_right_cancel₀ hcoeff hmul)

/-- Any `L²` eigenfunction for `ξ ∈ Λ` under the group rotation `z ↦ z + evalToDual Λ g` equals
the scalar multiple `haarFourierCoeff f (evalChar Λ ⟨ξ, hξ⟩) • evalChar Λ ⟨ξ, hξ⟩` a.e. -/
theorem rotation_eigenfunction_ae_eq_smul
    {Λ : Subgroup (PontryaginDual (Multiplicative G))} {ξ : PontryaginDual (Multiplicative G)}
    (hξ : ξ ∈ Λ) {f : DiscreteDual Λ → ℂ} (hf : MemLp f 2 (addHaarProb (DiscreteDual Λ)))
    (heig : ∀ g : G, (fun z ↦ f (z + evalToDual Λ g)) =ᵐ[addHaarProb (DiscreteDual Λ)]
      fun z ↦ (ξ (Multiplicative.ofAdd g) : ℂ) * f z) :
    f =ᵐ[addHaarProb (DiscreteDual Λ)]
      fun z ↦ haarFourierCoeff f (evalChar Λ ⟨ξ, hξ⟩) *
        (evalChar Λ ⟨ξ, hξ⟩ (Multiplicative.ofAdd z) : ℂ) := by
  let c : ℂ := haarFourierCoeff f (evalChar Λ ⟨ξ, hξ⟩)
  let v := c • haarCharacterBasis (DiscreteDual Λ) (evalChar Λ ⟨ξ, hξ⟩)
  have hEq : hf.toLp f = v := (haarCharacterBasis (DiscreteDual Λ)).repr.injective <|
    lp.ext <| funext fun γ ↦ by
      rw [(haarCharacterBasis (DiscreteDual Λ)).repr_apply_apply,
        (haarCharacterBasis (DiscreteDual Λ)).repr_apply_apply,
        inner_haarCharacterBasis_toLp hf γ, inner_smul_right]
      by_cases hγ : γ = evalChar Λ ⟨ξ, hξ⟩
      · subst hγ
        rw [inner_self_eq_norm_sq_to_K, (haarCharacterBasis (DiscreteDual Λ)).orthonormal.1]
        simp [c]
      · have hne : ((evalCharEquiv Λ).symm γ).val ≠ ξ := fun hval ↦ hγ <| by
          rw [← evalChar_evalCharEquiv_symm Λ γ,
            show (evalCharEquiv Λ).symm γ = ⟨ξ, hξ⟩ from Subtype.ext hval]
        rw [haarFourierCoeff_eq_zero_of_rotation_eigenfunction heig hne,
          (haarCharacterBasis (DiscreteDual Λ)).orthonormal.2 hγ, mul_zero]
  filter_upwards [hf.coeFn_toLp,
    Lp.coeFn_smul c (haarCharacterBasis (DiscreteDual Λ) (evalChar Λ ⟨ξ, hξ⟩)),
    coeFn_haarCharacterBasis (evalChar Λ ⟨ξ, hξ⟩)] with z hz1 hz2 hz3
  rw [← hz1, hEq, hz2, Pi.smul_apply, smul_eq_mul, hz3, haarCharacterCMap_apply]

/-- **One-dimensional eigenspace characterization**: for `ξ ∈ Λ`, `f ∈ L²(DiscreteDual Λ)` is a
`ξ`-eigenfunction of `z ↦ z + evalToDual Λ g` iff `f` lies in the complex line spanned by
`haarCharacterBasis (DiscreteDual Λ) (evalChar Λ ⟨ξ, hξ⟩)`. -/
theorem mem_span_evalChar_iff_rotation_eigenfunction
    {Λ : Subgroup (PontryaginDual (Multiplicative G))} {ξ : PontryaginDual (Multiplicative G)}
    (hξ : ξ ∈ Λ) (f : Lp ℂ 2 (addHaarProb (DiscreteDual Λ))) :
    (∀ g : G, (fun z ↦ f (z + evalToDual Λ g)) =ᵐ[addHaarProb (DiscreteDual Λ)]
        fun z ↦ (ξ (Multiplicative.ofAdd g) : ℂ) * f z) ↔
      f ∈ Submodule.span ℂ {haarCharacterBasis (DiscreteDual Λ) (evalChar Λ ⟨ξ, hξ⟩)} := by
  rw [Submodule.mem_span_singleton]; constructor
  · intro heig; refine ⟨haarFourierCoeff f (evalChar Λ ⟨ξ, hξ⟩), Lp.ext ?_⟩
    filter_upwards [rotation_eigenfunction_ae_eq_smul hξ (Lp.memLp f) heig,
      Lp.coeFn_smul (haarFourierCoeff f (evalChar Λ ⟨ξ, hξ⟩))
        (haarCharacterBasis (DiscreteDual Λ) (evalChar Λ ⟨ξ, hξ⟩)),
      coeFn_haarCharacterBasis (evalChar Λ ⟨ξ, hξ⟩)] with z h1 h2 h3
    rw [h2, Pi.smul_apply, smul_eq_mul, h3, haarCharacterCMap_apply, ← h1]
  · rintro ⟨c, rfl⟩ g
    let v := c • haarCharacterBasis (DiscreteDual Λ) (evalChar Λ ⟨ξ, hξ⟩)
    have hbase : (v : DiscreteDual Λ → ℂ) =ᵐ[addHaarProb (DiscreteDual Λ)]
        fun z ↦ c * (evalChar Λ ⟨ξ, hξ⟩ (Multiplicative.ofAdd z) : ℂ) := by
      filter_upwards [Lp.coeFn_smul c (haarCharacterBasis (DiscreteDual Λ) (evalChar Λ ⟨ξ, hξ⟩)),
        coeFn_haarCharacterBasis (evalChar Λ ⟨ξ, hξ⟩)] with z hz1 hz2
      exact hz1.trans (by rw [Pi.smul_apply, smul_eq_mul, hz2, haarCharacterCMap_apply])
    filter_upwards [hbase, (measurePreserving_add_right (addHaarProb (DiscreteDual Λ))
      (evalToDual Λ g)).quasiMeasurePreserving.ae_eq_comp hbase] with z hz hzg
    have hzg' : (v : DiscreteDual Λ → ℂ) (z + evalToDual Λ g) =
        c * (evalChar Λ ⟨ξ, hξ⟩ (Multiplicative.ofAdd (z + evalToDual Λ g)) : ℂ) := hzg
    have hmul : (evalChar Λ ⟨ξ, hξ⟩ (Multiplicative.ofAdd (z + evalToDual Λ g)) : ℂ) =
        (evalChar Λ ⟨ξ, hξ⟩ (Multiplicative.ofAdd z) : ℂ) * (ξ (Multiplicative.ofAdd g) : ℂ) := by
      rw [evalChar_apply, evalChar_apply, toAdd_ofAdd, toAdd_ofAdd, DiscreteDual.add_apply,
        evalToDual_apply, Circle.coe_mul]
    calc (v : DiscreteDual Λ → ℂ) (z + evalToDual Λ g)
        = c * (evalChar Λ ⟨ξ, hξ⟩ (Multiplicative.ofAdd (z + evalToDual Λ g)) : ℂ) := hzg'
      _ = (ξ (Multiplicative.ofAdd g) : ℂ) *
            (c * (evalChar Λ ⟨ξ, hξ⟩ (Multiplicative.ofAdd z) : ℂ)) := by rw [hmul]; ring
      _ = (ξ (Multiplicative.ofAdd g) : ℂ) * (v : DiscreteDual Λ → ℂ) z := by rw [hz]

/-- **Spectrum of the group rotation**: a continuous character `ξ` of `G` is an `L²` eigenvalue
of `z ↦ z + evalToDual Λ g` on `(DiscreteDual Λ, addHaarProb)` if and only if `ξ ∈ Λ`. -/
@[simp, grind =] theorem isRotationEigenvalue_iff
    (Λ : Subgroup (PontryaginDual (Multiplicative G)))
    (ξ : PontryaginDual (Multiplicative G)) : IsRotationEigenvalue Λ ξ ↔ ξ ∈ Λ := by
  constructor
  · rintro ⟨f, hf0, heig⟩; by_contra hnot; apply hf0
    apply (haarCharacterBasis (DiscreteDual Λ)).repr.injective
    refine lp.ext (funext fun γ ↦ ?_)
    have hne : ((evalCharEquiv Λ).symm γ).val ≠ ξ :=
      fun hval ↦ hnot (hval ▸ ((evalCharEquiv Λ).symm γ).property)
    rw [map_zero, FunLike.coe_zero, Pi.zero_apply,
      (haarCharacterBasis (DiscreteDual Λ)).repr_apply_apply,
      ← Lp.toLp_coeFn f (Lp.memLp f), inner_haarCharacterBasis_toLp (Lp.memLp f) γ]
    exact haarFourierCoeff_eq_zero_of_rotation_eigenfunction heig hne
  · intro hξ
    refine ⟨haarCharacterBasis (DiscreteDual Λ) (evalChar Λ ⟨ξ, hξ⟩), fun h0 ↦ ?_,
      (mem_span_evalChar_iff_rotation_eigenfunction hξ _).mpr (Submodule.subset_span rfl)⟩
    have hnorm := (haarCharacterBasis (DiscreteDual Λ)).orthonormal.1 (evalChar Λ ⟨ξ, hξ⟩)
    rw [h0, norm_zero] at hnorm; norm_num at hnorm

end GroupRotationSpectrum

/-! ### 6. Factor Projections `restrictDual` for Subgroup Inclusions -/

section RestrictDual
variable {M : Type*} [CommGroup M]

/-- Canonical restriction homomorphism `DiscreteDual Λ₂ →ₜ+ DiscreteDual Λ₁` associated with a
subgroup inclusion `h : Λ₁ ≤ Λ₂`. -/
def restrictDual {Λ₁ Λ₂ : Subgroup M} (h : Λ₁ ≤ Λ₂) : DiscreteDual Λ₂ →ₜ+ DiscreteDual Λ₁ where
  toFun ψ := DiscreteDual.mk
    { toFun := fun χ ↦ ψ ⟨χ.val, h χ.property⟩
      map_one' := DiscreteDual.apply_one ψ
      map_mul' := fun χ₁ χ₂ ↦
        DiscreteDual.apply_mul ψ (⟨χ₁.val, h χ₁.property⟩ : Λ₂) (⟨χ₂.val, h χ₂.property⟩ : Λ₂) }
  map_zero' := DiscreteDual.ext fun _ ↦ rfl
  map_add' _ _ := DiscreteDual.ext fun _ ↦ rfl
  continuous_toFun := DiscreteDual.continuous_iff.mpr fun χ ↦
    DiscreteDual.continuous_eval (⟨χ.val, h χ.property⟩ : Λ₂)

@[simp, grind =] theorem restrictDual_apply {Λ₁ Λ₂ : Subgroup M} (h : Λ₁ ≤ Λ₂)
    (ψ : DiscreteDual Λ₂) (χ : Λ₁) : restrictDual h ψ χ = ψ ⟨χ.val, h χ.property⟩ := rfl

@[simp] theorem restrictDual_refl (Λ : Subgroup M) :
    restrictDual (le_refl Λ) = ContinuousAddMonoidHom.id (DiscreteDual Λ) :=
  ContinuousAddMonoidHom.ext fun _ ↦ DiscreteDual.ext fun _ ↦ rfl

@[simp] theorem restrictDual_comp {Λ₁ Λ₂ Λ₃ : Subgroup M} (h₁₂ : Λ₁ ≤ Λ₂) (h₂₃ : Λ₂ ≤ Λ₃) :
    (restrictDual h₁₂).comp (restrictDual h₂₃) = restrictDual (h₁₂.trans h₂₃) :=
  ContinuousAddMonoidHom.ext fun _ ↦ DiscreteDual.ext fun _ ↦ rfl

/-- **Surjectivity of character restriction**: for any subgroup inclusion `Λ₁ ≤ Λ₂`, the restriction
homomorphism `restrictDual h : DiscreteDual Λ₂ →ₜ+ DiscreteDual Λ₁` is surjective (via Baer
extension into `UnitAddCircle`). -/
theorem surjective_restrictDual {Λ₁ Λ₂ : Subgroup M} (h : Λ₁ ≤ Λ₂) :
    Surjective (restrictDual h) := fun ψ₁ ↦ by
  let ι : Additive Λ₁ →+ Additive Λ₂ :=
    { toFun := fun x ↦ Additive.ofMul ⟨(Additive.toMul x).val, h (Additive.toMul x).property⟩
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hι_inj : Injective ι := fun _ _ hxy ↦ Additive.toMul.injective
    (Subtype.ext (congrArg (fun z : Additive Λ₂ ↦ (Additive.toMul z).val) hxy))
  let f₁ : Additive Λ₁ →+ UnitAddCircle :=
    { toFun := fun x ↦
        unitAddCircleEquivAdditiveCircle.symm (Additive.ofMul (ψ₁ (Additive.toMul x)))
      map_zero' := by
        change unitAddCircleEquivAdditiveCircle.symm (Additive.ofMul (ψ₁ 1)) = 0
        rw [DiscreteDual.apply_one]; exact map_zero unitAddCircleEquivAdditiveCircle.symm
      map_add' := fun x y ↦ by
        change unitAddCircleEquivAdditiveCircle.symm
          (Additive.ofMul (ψ₁ (Additive.toMul x * Additive.toMul y))) = _
        rw [DiscreteDual.apply_mul]; exact map_add unitAddCircleEquivAdditiveCircle.symm _ _ }
  obtain ⟨f₂, hf₂⟩ := AddCommGroup.exists_addMonoidHom_unitAddCircle_comp_eq hι_inj f₁
  let ψ₂ : DiscreteDual Λ₂ := DiscreteDual.mk
    { toFun := fun χ ↦ Additive.toMul (unitAddCircleEquivAdditiveCircle (f₂ (Additive.ofMul χ)))
      map_one' := by
        change Additive.toMul (unitAddCircleEquivAdditiveCircle (f₂ 0)) = 1
        rw [map_zero, map_zero]; rfl
      map_mul' := fun χ₁ χ₂ ↦ by
        change Additive.toMul (unitAddCircleEquivAdditiveCircle
          (f₂ (Additive.ofMul χ₁ + Additive.ofMul χ₂))) = _
        rw [map_add, map_add]; rfl }
  refine ⟨ψ₂, DiscreteDual.ext fun χ ↦ ?_⟩
  rw [restrictDual_apply]
  change Additive.toMul (unitAddCircleEquivAdditiveCircle (f₂ (ι (Additive.ofMul χ)))) = ψ₁ χ
  have hcomp : f₂ (ι (Additive.ofMul χ)) = f₁ (Additive.ofMul χ) :=
    DFunLike.congr_fun hf₂ (Additive.ofMul χ)
  rw [hcomp]
  exact congrArg Additive.toMul
    (unitAddCircleEquivAdditiveCircle.apply_symm_apply (Additive.ofMul (ψ₁ χ)))

/-- Pushforward of `addHaarProb` along `restrictDual h` equals `addHaarProb`. -/
theorem map_addHaarProb_restrictDual {Λ₁ Λ₂ : Subgroup M} (h : Λ₁ ≤ Λ₂) :
    Measure.map (restrictDual h) (addHaarProb (DiscreteDual Λ₂)) =
      addHaarProb (DiscreteDual Λ₁) :=
  map_addHaarProb_eq (restrictDual h) (surjective_restrictDual h)

/-- `restrictDual h` is Haar-measure-preserving. -/
theorem measurePreserving_restrictDual {Λ₁ Λ₂ : Subgroup M} (h : Λ₁ ≤ Λ₂) :
    MeasurePreserving (restrictDual h) (addHaarProb (DiscreteDual Λ₂))
      (addHaarProb (DiscreteDual Λ₁)) :=
  ⟨(restrictDual h).continuous.measurable, map_addHaarProb_restrictDual h⟩

@[simp] theorem restrictDual_evalToDual {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    {Λ₁ Λ₂ : Subgroup (PontryaginDual (Multiplicative G))} (h : Λ₁ ≤ Λ₂) (g : G) :
    restrictDual h (evalToDual Λ₂ g) = evalToDual Λ₁ g := DiscreteDual.ext fun _ ↦ rfl

/-- Rotation equivariance of `restrictDual h`. -/
theorem restrictDual_add_evalToDual {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    {Λ₁ Λ₂ : Subgroup (PontryaginDual (Multiplicative G))} (h : Λ₁ ≤ Λ₂)
    (z : DiscreteDual Λ₂) (g : G) :
    restrictDual h (z + evalToDual Λ₂ g) = restrictDual h z + evalToDual Λ₁ g := by
  rw [map_add, restrictDual_evalToDual]

end RestrictDual

/-! ### 7. Countable-Fourier-Support Second-Countable Quotient Reduction -/

section SecondCountableReduction

private lemma countable_subgroup_closure {M : Type*} [CommGroup M] {T : Set M}
    (hT : T.Countable) : Countable (Subgroup.closure T) := by
  have _ : Countable T := hT.to_subtype
  let evalList : List (T ⊕ T) → M :=
    fun l ↦ (l.map fun s ↦ Sum.elim Subtype.val (fun x : T ↦ x.val⁻¹) s).prod
  let S : Subgroup M :=
    { carrier := Set.range evalList, one_mem' := ⟨[], rfl⟩
      mul_mem' := by rintro _ _ ⟨l₁, rfl⟩ ⟨l₂, rfl⟩; exact ⟨l₁ ++ l₂, by simp [evalList]⟩
      inv_mem' := by
        rintro _ ⟨l, rfl⟩; refine ⟨l.reverse.map Sum.swap, ?_⟩
        induction l with
        | nil => simp [evalList]
        | cons a l ih =>
          have hcons : evalList (List.map Sum.swap (a :: l).reverse) =
              evalList (List.map Sum.swap l.reverse) *
                Sum.elim Subtype.val (fun x : T ↦ x.val⁻¹) a.swap := by
            simp [evalList, List.map_append, List.prod_append]
          rw [hcons, ih]; cases a <;> simp [evalList, mul_comm] }
  exact ((Set.countable_range evalList).mono
    ((Subgroup.closure_le S).mpr fun x hx ↦ ⟨[Sum.inl ⟨x, hx⟩], by simp [evalList]⟩)).to_subtype

private lemma exists_measurable_factor_of_fourier_support
    {K : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (Λ₀ : Subgroup (PontryaginDual (Multiplicative K)))
    {f : K → ℝ} (hf_meas : AEStronglyMeasurable f (addHaarProb K))
    (hf_mem : ∀ᵐ x ∂(addHaarProb K), f x ∈ Set.Icc (0 : ℝ) 1)
    (hsupp : ∀ γ : PontryaginDual (Multiplicative K), γ ∉ Λ₀ →
      haarFourierCoeff (fun x ↦ (f x : ℂ)) γ = 0) :
    ∃ g : DiscreteDual Λ₀ → ℝ, Measurable g ∧ (∀ y, g y ∈ Set.Icc (0 : ℝ) 1) ∧
      (fun x ↦ g (evalToDual Λ₀ x)) =ᵐ[addHaarProb K] f := by
  let fC : K → ℂ := fun x ↦ (f x : ℂ)
  have hfC_lp : MemLp fC 2 (addHaarProb K) := Complex.ofRealCLM.comp_memLp' <|
    MemLp.of_bound hf_meas 1 (hf_mem.mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2)
  let π : K →ₜ+ DiscreteDual Λ₀ := evalToDual Λ₀
  have hmp : MeasurePreserving π (addHaarProb K) (addHaarProb (DiscreteDual Λ₀)) :=
    ⟨π.continuous.measurable, map_addHaarProb_eq π (surjective_evalToDual_of_compactSpace Λ₀)⟩
  let U := Lp.compMeasurePreservingₗᵢ ℂ (E := ℂ) (p := 2) π hmp
  have hU_basis : ∀ γ₀ : PontryaginDual (Multiplicative (DiscreteDual Λ₀)),
      U (haarCharacterBasis (DiscreteDual Λ₀) γ₀) =
        haarCharacterBasis K ((evalCharEquiv Λ₀).symm γ₀).val := fun γ₀ ↦ by
    rw [haarCharacterBasis_apply, haarCharacterBasis_apply]; refine Lp.ext ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving
        (ContinuousMap.toLp 2 (addHaarProb (DiscreteDual Λ₀)) ℂ (haarCharacterCMap γ₀)) hmp,
      hmp.quasiMeasurePreserving.ae_eq_comp
        (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (addHaarProb (DiscreteDual Λ₀))
          (haarCharacterCMap γ₀)),
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (addHaarProb K)
        (haarCharacterCMap ((evalCharEquiv Λ₀).symm γ₀).val)] with x hx1 hx2 hx3
    have h1 : (U (ContinuousMap.toLp 2 (addHaarProb (DiscreteDual Λ₀)) ℂ (haarCharacterCMap γ₀)) :
        K → ℂ) x =
        (ContinuousMap.toLp 2 (addHaarProb (DiscreteDual Λ₀)) ℂ (haarCharacterCMap γ₀)) (π x) := hx1
    have h2 : (ContinuousMap.toLp 2 (addHaarProb (DiscreteDual Λ₀)) ℂ (haarCharacterCMap γ₀))
        (π x) = haarCharacterCMap γ₀ (π x) := hx2
    rw [h1, h2, hx3, haarCharacterCMap_apply, haarCharacterCMap_apply]
    calc (γ₀ (Multiplicative.ofAdd (π x)) : ℂ)
        = (evalChar Λ₀ ((evalCharEquiv Λ₀).symm γ₀) (Multiplicative.ofAdd (π x)) : ℂ) := by
          rw [evalChar_evalCharEquiv_symm]
      _ = (((evalCharEquiv Λ₀).symm γ₀).val (Multiplicative.ofAdd x) : ℂ) := rfl
  let coeffFun : PontryaginDual (Multiplicative (DiscreteDual Λ₀)) → ℂ :=
    fun γ₀ ↦ haarFourierCoeff fC ((evalCharEquiv Λ₀).symm γ₀).val
  have hmem_lp : Memℓp coeffFun 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    simp only [ENNReal.toReal_ofNat]
    exact ((summable_norm_haarFourierCoeff_sq hfC_lp).comp_injective
      (Subtype.val_injective.comp (evalCharEquiv Λ₀).symm.injective)).congr fun _ ↦ by
        simp only [Function.comp_apply, coeffFun, Real.rpow_two]
  let G := (haarCharacterBasis (DiscreteDual Λ₀)).repr.symm ⟨coeffFun, hmem_lp⟩
  have hUG : U G = hfC_lp.toLp fC := (haarCharacterBasis K).repr.injective <| lp.ext <|
    funext fun γ ↦ by
      rw [(haarCharacterBasis K).repr_apply_apply, (haarCharacterBasis K).repr_apply_apply,
        inner_haarCharacterBasis_toLp hfC_lp γ]
      have hG_sum : HasSum (fun γ₀ ↦ coeffFun γ₀ • haarCharacterBasis (DiscreteDual Λ₀) γ₀) G := by
        simpa [G] using (haarCharacterBasis (DiscreteDual Λ₀)).hasSum_repr G
      let L : Lp ℂ 2 (addHaarProb (DiscreteDual Λ₀)) →L[ℂ] ℂ :=
        (innerSL ℂ (haarCharacterBasis K γ)).comp U.toContinuousLinearMap
      have hUG_sum : HasSum (fun γ₀ ↦ ⟪haarCharacterBasis K γ,
          coeffFun γ₀ • U (haarCharacterBasis (DiscreteDual Λ₀) γ₀)⟫_ℂ)
          ⟪haarCharacterBasis K γ, U G⟫_ℂ := by
        have hm := hG_sum.map L L.continuous
        have hfun : (L ∘ fun γ₀ ↦ coeffFun γ₀ • haarCharacterBasis (DiscreteDual Λ₀) γ₀) =
            fun γ₀ ↦ ⟪haarCharacterBasis K γ,
              coeffFun γ₀ • U (haarCharacterBasis (DiscreteDual Λ₀) γ₀)⟫_ℂ :=
          funext fun γ₀ ↦ by
            change ⟪haarCharacterBasis K γ, U (coeffFun γ₀ • _)⟫_ℂ = _; rw [map_smul]
        rwa [hfun] at hm
      by_cases hγ : γ ∈ Λ₀
      · let γ₀ := evalChar Λ₀ ⟨γ, hγ⟩
        have hval : ((evalCharEquiv Λ₀).symm γ₀).val = γ :=
          congrArg Subtype.val ((evalCharEquiv Λ₀).symm_apply_apply ⟨γ, hγ⟩)
        have hdiag : ⟪haarCharacterBasis K γ,
            coeffFun γ₀ • U (haarCharacterBasis (DiscreteDual Λ₀) γ₀)⟫_ℂ =
            haarFourierCoeff fC γ := by
          rw [inner_smul_right, hU_basis γ₀, hval, inner_self_eq_norm_sq_to_K,
            (haarCharacterBasis K).orthonormal.1]; simp [coeffFun, hval]
        exact hUG_sum.unique <| hdiag ▸ hasSum_single γ₀ fun ξ hξ ↦ by
          rw [inner_smul_right, hU_basis ξ, (haarCharacterBasis K).orthonormal.2 (fun heq ↦ hξ <| by
            rw [← evalChar_evalCharEquiv_symm Λ₀ ξ]
            exact congrArg (evalChar Λ₀) (Subtype.ext heq.symm)), mul_zero]
      · have hzero : HasSum (fun ξ ↦ ⟪haarCharacterBasis K γ,
            coeffFun ξ • U (haarCharacterBasis (DiscreteDual Λ₀) ξ)⟫_ℂ) 0 := by
          have hall : ∀ ξ, ⟪haarCharacterBasis K γ,
              coeffFun ξ • U (haarCharacterBasis (DiscreteDual Λ₀) ξ)⟫_ℂ = 0 := fun ξ ↦ by
            rw [inner_smul_right, hU_basis ξ,
              (haarCharacterBasis K).orthonormal.2 (fun (heq : γ =
                ((evalCharEquiv Λ₀).symm ξ).val) ↦
                hγ (heq ▸ ((evalCharEquiv Λ₀).symm ξ).property)), mul_zero]
          simp [hall]
        exact (hUG_sum.unique hzero).trans (hsupp γ hγ).symm
  let gRaw : DiscreteDual Λ₀ → ℂ := (Lp.aestronglyMeasurable G).mk G
  let g : DiscreteDual Λ₀ → ℝ := fun y ↦ max 0 (min 1 (gRaw y).re)
  refine ⟨g, measurable_const.max (measurable_const.min
      (Complex.measurable_re.comp (Lp.aestronglyMeasurable G).stronglyMeasurable_mk.measurable)),
    fun y ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, ?_⟩
  have hcomp_ae : (fun x ↦ gRaw (π x)) =ᵐ[addHaarProb K] fC := by
    filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp (Lp.aestronglyMeasurable G).ae_eq_mk,
      Lp.coeFn_compMeasurePreserving G hmp, hfC_lp.coeFn_toLp] with x h1 h2 h3
    have hUGx : (U G : K → ℂ) x = (hfC_lp.toLp fC : K → ℂ) x := by rw [hUG]
    have h1' : (G : DiscreteDual Λ₀ → ℂ) (π x) = gRaw (π x) := h1
    have h2' : (U G : K → ℂ) x = (G : DiscreteDual Λ₀ → ℂ) (π x) := h2
    exact h1'.symm.trans (h2'.symm.trans (hUGx.trans h3))
  filter_upwards [hcomp_ae, hf_mem] with x hx hmem
  dsimp only [g, fC] at hx ⊢
  rw [hx, Complex.ofReal_re, min_eq_right hmem.2, max_eq_right hmem.1]

/-- **Countable-Fourier-support second-countable quotient reduction**: given any compact Borel
additive abelian group `K`, finitely many continuous endomorphisms `φ : Fin s → (K →ₜ+ K)`,
and bounded `[0, 1]`-valued a.e. strongly measurable functions `f : Fin r → K → ℝ`, there exists a
countable subgroup `Λ₀ ≤ PontryaginDual (Multiplicative K)` such that `K₀ := DiscreteDual Λ₀` is
second-countable with `MeasurableAdd₂ K₀`, the canonical quotient `π : K →ₜ+ K₀` is surjective,
each `φ j` descends to `φbar j : K₀ →ₜ+ K₀` preserving commutativity, `ℤ`-linear relations, and
finite-index bounds, and each `f i` factors a.e. through measurable `[0, 1]`-valued `fbar i`. -/
theorem exists_secondCountable_quotient_of_memLp
    {K : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {s r : ℕ} (φ : Fin s → (K →ₜ+ K)) (f : Fin r → K → ℝ)
    (hf_meas : ∀ i, AEStronglyMeasurable (f i) (addHaarProb K))
    (hf_mem : ∀ i, ∀ᵐ x ∂(addHaarProb K), f i x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (Λ₀ : Subgroup (PontryaginDual (Multiplicative K)))
      (π : K →ₜ+ DiscreteDual Λ₀)
      (φbar : Fin s → (DiscreteDual Λ₀ →ₜ+ DiscreteDual Λ₀))
      (fbar : Fin r → DiscreteDual Λ₀ → ℝ),
      Countable Λ₀ ∧ SecondCountableTopology (DiscreteDual Λ₀) ∧
      MeasurableAdd₂ (DiscreteDual Λ₀) ∧ Surjective π ∧
      (∀ j, (φbar j).comp π = π.comp (φ j)) ∧
      (∀ j, (φ j).toAddMonoidHom.range.FiniteIndex →
        (φbar j).toAddMonoidHom.range.FiniteIndex ∧
          (φbar j).toAddMonoidHom.range.index ≤ (φ j).toAddMonoidHom.range.index) ∧
      (∀ j₁ j₂, (φ j₁).comp (φ j₂) = (φ j₂).comp (φ j₁) →
        (φbar j₁).comp (φbar j₂) = (φbar j₂).comp (φbar j₁)) ∧
      (∀ (c : Fin s → ℤ), (∀ x, ∑ j, c j • φ j x = 0) → (∀ y, ∑ j, c j • φbar j y = 0)) ∧
      (∀ i, Measurable (fbar i)) ∧ (∀ i y, fbar i y ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, (fun x ↦ fbar i (π x)) =ᵐ[addHaarProb K] f i) := by
  let S : Set (PontryaginDual (Multiplicative K)) :=
    ⋃ i : Fin r, {γ | haarFourierCoeff (fun x ↦ (f i x : ℂ)) γ ≠ 0}
  have hS_count : S.Countable := Set.countable_iUnion fun i ↦ by
    have hfC_lp : MemLp (fun x ↦ (f i x : ℂ)) 2 (addHaarProb K) :=
      Complex.ofRealCLM.comp_memLp' <| MemLp.of_bound (hf_meas i) 1 ((hf_mem i).mono fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2)
    have hsup : {γ : PontryaginDual (Multiplicative K) |
        haarFourierCoeff (fun x ↦ (f i x : ℂ)) γ ≠ 0} =
        Function.support (fun γ ↦ ‖haarFourierCoeff (fun x ↦ (f i x : ℂ)) γ‖ ^ 2) := by
      ext γ; simp [Function.mem_support]
    exact hsup ▸ (summable_norm_haarFourierCoeff_sq hfC_lp).countable_support
  let step : ℕ → Set (PontryaginDual (Multiplicative K)) :=
    Nat.rec S fun _ T ↦ T ∪ ⋃ j : Fin s, dualMap (φ j) '' T
  have hstep_count : ∀ n, (step n).Countable := fun n ↦ by
    induction n with
    | zero => exact hS_count
    | succ _ ih => exact ih.union (Set.countable_iUnion fun _ ↦ ih.image _)
  let T : Set (PontryaginDual (Multiplicative K)) := ⋃ n : ℕ, step n
  have hT_inv : ∀ j, ∀ γ ∈ T, dualMap (φ j) γ ∈ T := fun j γ hγ ↦ by
    rcases Set.mem_iUnion.mp hγ with ⟨n, hn⟩
    exact Set.mem_iUnion.mpr ⟨n + 1, Or.inr (Set.mem_iUnion.mpr ⟨j, ⟨γ, hn, rfl⟩⟩)⟩
  let Λ₀ : Subgroup (PontryaginDual (Multiplicative K)) := Subgroup.closure T
  have _ : Countable Λ₀ := countable_subgroup_closure (Set.countable_iUnion hstep_count)
  have hΛ₀_inv : ∀ j, ∀ χ ∈ Λ₀, dualMap (φ j) χ ∈ Λ₀ := fun j ↦ by
    change Λ₀ ≤ Λ₀.comap (dualMap (φ j)).toMonoidHom
    exact (Subgroup.closure_le _).mpr fun γ hγ ↦ Subgroup.subset_closure (hT_inv j γ hγ)
  choose fbar hfbar_meas hfbar_mem hfbar_ae using fun i : Fin r ↦
    exists_measurable_factor_of_fourier_support Λ₀ (hf_meas i) (hf_mem i) fun γ hγ ↦ by
      by_contra hne
      exact hγ (Subgroup.subset_closure (Set.subset_iUnion step 0 (Set.mem_iUnion.mpr ⟨i, hne⟩)))
  refine ⟨Λ₀, evalToDual Λ₀, fun j ↦ inducedDualEndo Λ₀ (φ j) (hΛ₀_inv j), fbar,
    inferInstance, inferInstance, inferInstance, surjective_evalToDual_of_compactSpace Λ₀,
    fun j ↦ inducedDualEndo_comp_evalToDual Λ₀ (φ j) (hΛ₀_inv j),
    fun j hj ↦ @inducedDualEndo_finiteIndex_and_index_range_le _ _ _ Λ₀ (φ j) (hΛ₀_inv j) hj,
    fun j₁ j₂ hcomm ↦ inducedDualEndo_comm Λ₀ (hΛ₀_inv j₁) (hΛ₀_inv j₂) hcomm,
    fun c hrel y ↦ inducedDualEndo_sum_zsmul_eq_zero Λ₀ φ hΛ₀_inv c hrel y,
    hfbar_meas, hfbar_mem, hfbar_ae⟩

end SecondCountableReduction

/-! ### 8. Bohr Compactification Finite-Index Subgroup Closure Exactness -/

section BohrFiniteIndexClosure
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]

/-- For any topological additive abelian group `G` and finite-index subgroup `H ≤ G`, the
topological closure of `H.map (AddBohrCompactification.of G)` has finite index in
`AddBohrCompactification G`. -/
theorem finiteIndex_topologicalClosure_map_addBohrCompactification
    (H : AddSubgroup G) [H.FiniteIndex] :
    (H.map (AddBohrCompactification.of G).toAddMonoidHom).topologicalClosure.FiniteIndex :=
  (finiteIndex_and_index_le_of_denseRange_closed (AddBohrCompactification.denseRange_of G)
    (AddSubgroup.isClosed_topologicalClosure _) (AddSubgroup.le_topologicalClosure _)).1

private lemma bijective_quotient_map_addBohrCompactification [DiscreteTopology G]
    (H : AddSubgroup G) [H.FiniteIndex] :
    Bijective (QuotientAddGroup.map H
      (H.map (AddBohrCompactification.of G).toAddMonoidHom).topologicalClosure
      (AddBohrCompactification.of G).toAddMonoidHom
      (AddSubgroup.map_le_iff_le_comap.mp (AddSubgroup.le_topologicalClosure _))) := by
  let K_H := (H.map (AddBohrCompactification.of G).toAddMonoidHom).topologicalClosure
  let q := QuotientAddGroup.map H K_H (AddBohrCompactification.of G).toAddMonoidHom
    (AddSubgroup.map_le_iff_le_comap.mp (AddSubgroup.le_topologicalClosure _))
  refine ⟨?_, surjective_quotient_map_of_denseRange (AddBohrCompactification.denseRange_of G)
    (AddSubgroup.isClosed_topologicalClosure _) (AddSubgroup.le_topologicalClosure _)⟩
  have _ : DiscreteTopology (G ⧸ H) := discreteTopology_iff_forall_isOpen.mpr fun _ ↦
    (QuotientAddGroup.isQuotientMap_mk H).isOpen_preimage.mp (isOpen_discrete _)
  have _ : CompactSpace (G ⧸ H) := Finite.compactSpace
  let ψ := AddBohrCompactification.liftDiscrete (QuotientAddGroup.mk' H)
  have hK_le : K_H ≤ ψ.toAddMonoidHom.ker :=
    AddSubgroup.topologicalClosure_minimal _ (by
      rintro _ ⟨h, hh, rfl⟩; change ψ (AddBohrCompactification.of G h) = 0
      rw [AddBohrCompactification.liftDiscrete_of]; exact (QuotientAddGroup.eq_zero_iff h).mpr hh)
      (isClosed_singleton.preimage ψ.continuous)
  refine (injective_iff_map_eq_zero q).mpr fun x hx ↦ ?_
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective x
  simpa [ψ] using hK_le ((QuotientAddGroup.eq_zero_iff _).mp hx)

/-- **Bohr compactification finite-index subgroup closure exactness**: for any discrete additive
abelian group `G` and finite-index subgroup `H ≤ G`, the topological closure
`K_H := (H.map (AddBohrCompactification.of G).toAddMonoidHom).topologicalClosure` satisfies
`K_H.index = H.index`. -/
theorem index_topologicalClosure_map_addBohrCompactification_eq [DiscreteTopology G]
    (H : AddSubgroup G) [H.FiniteIndex] :
    (H.map (AddBohrCompactification.of G).toAddMonoidHom).topologicalClosure.index = H.index := by
  rw [AddSubgroup.index, AddSubgroup.index]
  exact (Nat.card_congr (Equiv.ofBijective _
    (bijective_quotient_map_addBohrCompactification H))).symm

end BohrFiniteIndexClosure

/-! ### 9. Concrete `[Nontrivial]` Witnesses on `ZMod 2` and `ℤ` -/

section Witnesses

/-- The nontrivial sign character `x ↦ (-1)^x` on `ZMod 2`. -/
def signCharZModTwo : PontryaginDual (Multiplicative (ZMod 2)) where
  toFun g := if Multiplicative.toAdd g = 0 then 1 else -1
  map_one' := rfl
  map_mul' a b := by
    have hzmod : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases hzmod (Multiplicative.toAdd a) with ha | ha <;>
      rcases hzmod (Multiplicative.toAdd b) with hb | hb <;>
      · apply Circle.ext
        simp [toAdd_mul, ha, hb, (by decide : (1 : ZMod 2) + 1 = 0),
          (by decide : (1 : ZMod 2) ≠ 0)]
  continuous_toFun := continuous_of_discreteTopology

/-- `signCharZModTwo` is nontrivial (`signCharZModTwo ≠ 1`). -/
theorem signCharZModTwo_ne_one : signCharZModTwo ≠ 1 := fun h ↦ by
  have hval : (signCharZModTwo (Multiplicative.ofAdd (1 : ZMod 2)) : ℂ) = -1 := by
    change ((if (1 : ZMod 2) = 0 then (1 : Circle) else -1) : ℂ) = -1
    simp [(by decide : (1 : ZMod 2) ≠ 0)]
  have hcoe : ((-1 : ℂ)) = 1 := hval.symm.trans <|
    congrArg Subtype.val (DFunLike.congr_fun h (Multiplicative.ofAdd (1 : ZMod 2)))
  norm_num at hcoe

/-- Concrete `[Nontrivial]` witness: `DiscreteDual (⊤ : Subgroup (PontryaginDual
(Multiplicative (ZMod 2))))` is nontrivial. -/
theorem nontrivial_discreteDual_top_zmodTwo :
    Nontrivial (DiscreteDual (⊤ : Subgroup (PontryaginDual (Multiplicative (ZMod 2))))) := by
  have _ : Nontrivial (⊤ : Subgroup (PontryaginDual (Multiplicative (ZMod 2)))) :=
    ⟨⟨⟨signCharZModTwo, trivial⟩, 1, fun h ↦ signCharZModTwo_ne_one (congrArg Subtype.val h)⟩⟩
  infer_instance

/-- Positive eigenvalue witness on `ZMod 2`: `signCharZModTwo` is an `L²` eigenvalue for `Λ = ⊤`. -/
theorem isRotationEigenvalue_top_signCharZModTwo :
    IsRotationEigenvalue (⊤ : Subgroup (PontryaginDual (Multiplicative (ZMod 2))))
      signCharZModTwo := (isRotationEigenvalue_iff _ _).mpr trivial

/-- Negative eigenvalue witness on `ZMod 2`: `signCharZModTwo` is not an `L²` eigenvalue for
`Λ = ⊥`. -/
theorem not_isRotationEigenvalue_bot_signCharZModTwo :
    ¬ IsRotationEigenvalue (⊥ : Subgroup (PontryaginDual (Multiplicative (ZMod 2))))
      signCharZModTwo := by rw [isRotationEigenvalue_iff]; exact signCharZModTwo_ne_one

/-- Negative injectivity witness for `restrictDual`: projecting from `Λ₂ = ⊤` to `Λ₁ = ⊥` on
`ZMod 2` is not injective. -/
theorem not_injective_restrictDual_bot_top_zmodTwo :
    ¬ Injective (restrictDual
      (bot_le : (⊥ : Subgroup (PontryaginDual (Multiplicative (ZMod 2)))) ≤ ⊤)) := fun hinj ↦ by
  have _ := nontrivial_discreteDual_top_zmodTwo
  obtain ⟨x, y, hxy⟩ := exists_pair_ne
    (DiscreteDual (⊤ : Subgroup (PontryaginDual (Multiplicative (ZMod 2)))))
  exact hxy (hinj (Subsingleton.elim _ _))

/-- The order-2 parity character `n ↦ (-1)^n` on `ℤ`. -/
def parityCharInt : PontryaginDual (Multiplicative ℤ) :=
  TauCeti.circleEquivPontryaginDualInt (-1 : Circle)

/-- `parityCharInt` is nontrivial (`parityCharInt ≠ 1`). -/
theorem parityCharInt_ne_one : parityCharInt ≠ 1 := fun h ↦ by
  have hcoe : ((-1 : Circle) : ℂ) = ((1 : Circle) : ℂ) := by
    simpa [parityCharInt] using
      congrArg Subtype.val (DFunLike.congr_fun h (Multiplicative.ofAdd (1 : ℤ)))
  norm_num at hcoe

/-- Positive eigenvalue witness on `ℤ`: `parityCharInt` is an `L²` eigenvalue for
`Λ = Subgroup.zpowers parityCharInt`. -/
theorem isRotationEigenvalue_zpowers_parityCharInt :
    IsRotationEigenvalue (Subgroup.zpowers parityCharInt) parityCharInt :=
  (isRotationEigenvalue_iff _ _).mpr (Subgroup.mem_zpowers parityCharInt)

/-- Negative eigenvalue witness on `ℤ`: `parityCharInt` is not an `L²` eigenvalue for `Λ = ⊥`. -/
theorem not_isRotationEigenvalue_bot_parityCharInt :
    ¬ IsRotationEigenvalue (⊥ : Subgroup (PontryaginDual (Multiplicative ℤ))) parityCharInt := by
  rw [isRotationEigenvalue_iff]; exact parityCharInt_ne_one

/-- Concrete `[Nontrivial]` sharpness witness on `ℤ`: for `φ(n) = 3 * n` (`[ℤ : 3ℤ] = 3`) and
`Λ = Subgroup.zpowers parityCharInt`, `Λ` is `φ`-invariant and `inducedDualEndoDiscrete` is the
identity on the nontrivial compact group `DiscreteDual Λ`, giving strict index drop `1 < 3`. -/
theorem exists_strict_index_inducedDualEndo_int :
    let Λ := Subgroup.zpowers parityCharInt
    let φ : ℤ →+ ℤ := zsmulAddGroupHom 3
    ∃ (hΛ : ∀ χ ∈ Λ, compChar φ continuous_of_discreteTopology χ ∈ Λ),
      Nontrivial (DiscreteDual Λ) ∧
      φ.range.index = 3 ∧
      (inducedDualEndoDiscrete Λ φ hΛ).toAddMonoidHom.range.index = 1 ∧
      (inducedDualEndoDiscrete Λ φ hΛ).toAddMonoidHom.range.index < φ.range.index := by
  let Λ := Subgroup.zpowers parityCharInt
  let φ : ℤ →+ ℤ := zsmulAddGroupHom 3
  have hcomp_par : compChar φ continuous_of_discreteTopology parityCharInt = parityCharInt :=
    PontryaginDual.ext fun n ↦ by
      have h1 : compChar φ continuous_of_discreteTopology parityCharInt n =
          parityCharInt (Multiplicative.ofAdd (φ (Multiplicative.toAdd n))) :=
        compChar_apply φ continuous_of_discreteTopology parityCharInt (Multiplicative.toAdd n)
      rw [h1]
      simp only [parityCharInt, TauCeti.circleEquivPontryaginDualInt_apply_apply, toAdd_ofAdd, φ,
        zsmulAddGroupHom_apply, zsmul_eq_mul, Int.cast_id]
      rw [zpow_mul, show (-1 : Circle) ^ (3 : ℤ) = -1 from Circle.ext (by norm_num)]
  have hcomp_id : ∀ χ ∈ Λ, compChar φ continuous_of_discreteTopology χ = χ := fun χ hχ ↦ by
    rcases Subgroup.mem_zpowers_iff.mp hχ with ⟨k, rfl⟩
    have hzpow : ∀ (j : ℤ) (m : Multiplicative ℤ), (parityCharInt ^ j) m = (parityCharInt m) ^ j :=
      fun j m ↦ by
        induction j using Int.induction_on with
        | zero => simp
        | succ _ ih => rw [zpow_add_one, PontryaginDual.mul_apply, ih, zpow_add_one]
        | pred _ ih =>
          rw [zpow_sub_one, PontryaginDual.mul_apply, PontryaginDual.inv_apply, ih, zpow_sub_one]
    refine PontryaginDual.ext fun n ↦ ?_
    have h1 : compChar φ continuous_of_discreteTopology (parityCharInt ^ k) n =
        (parityCharInt ^ k) (Multiplicative.ofAdd (φ (Multiplicative.toAdd n))) :=
      compChar_apply φ continuous_of_discreteTopology (parityCharInt ^ k) (Multiplicative.toAdd n)
    have hpar := (compChar_apply φ continuous_of_discreteTopology parityCharInt
      (Multiplicative.toAdd n)).symm.trans (DFunLike.congr_fun hcomp_par n)
    rw [h1, hzpow, hzpow, hpar]
  have hΛ : ∀ χ ∈ Λ, compChar φ continuous_of_discreteTopology χ ∈ Λ := fun χ hχ ↦ by
    rwa [hcomp_id χ hχ]
  have hidx_φ : φ.range.index = 3 := by
    have hrange_eq : φ.range = AddSubgroup.zmultiples (3 : ℤ) := by
      ext n
      simp only [AddMonoidHom.mem_range, AddSubgroup.mem_zmultiples_iff, φ, zsmulAddGroupHom_apply,
        zsmul_eq_mul, Int.cast_id]
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, by linarith⟩, fun ⟨x, hx⟩ ↦ ⟨x, by linarith⟩⟩
    rw [hrange_eq, Int.index_zmultiples]; norm_num
  have hinduced_id : inducedDualEndoDiscrete Λ φ hΛ = ContinuousAddMonoidHom.id (DiscreteDual Λ) :=
    ContinuousAddMonoidHom.ext fun ψ ↦ DiscreteDual.ext fun χ ↦ by
      rw [inducedDualEndoDiscrete_apply]
      change ψ ⟨compChar φ continuous_of_discreteTopology χ.val, hΛ χ.val χ.property⟩ = ψ χ
      congr 1; exact Subtype.ext (hcomp_id χ.val χ.property)
  have hidx_tilde : (inducedDualEndoDiscrete Λ φ hΛ).toAddMonoidHom.range.index = 1 := by
    rw [show (inducedDualEndoDiscrete Λ φ hΛ).toAddMonoidHom.range = ⊤ from by
      ext ψ; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨ψ, DFunLike.congr_fun hinduced_id ψ⟩⟩]
    exact AddSubgroup.index_top
  have _ : Nontrivial Λ :=
    ⟨⟨⟨parityCharInt, Subgroup.mem_zpowers _⟩, 1,
      fun h ↦ parityCharInt_ne_one (congrArg Subtype.val h)⟩⟩
  exact ⟨hΛ, inferInstance, hidx_φ, hidx_tilde, by rw [hidx_tilde, hidx_φ]; norm_num⟩

/-- Concrete `[Nontrivial]` witness of Bohr compactification finite-index closure exactness on `ℤ`:
the closure of `2ℤ` in `AddBohrCompactification ℤ` has index exactly `2`. -/
theorem index_topologicalClosure_two_zmultiples_addBohrCompactification_int :
    ((AddSubgroup.zmultiples (2 : ℤ)).map
        (AddBohrCompactification.of ℤ).toAddMonoidHom).topologicalClosure.index = 2 := by
  have hidx : (AddSubgroup.zmultiples (2 : ℤ)).index = 2 := by
    rw [Int.index_zmultiples]; norm_num
  have _ : (AddSubgroup.zmultiples (2 : ℤ)).FiniteIndex :=
    AddSubgroup.finiteIndex_iff.mpr (by rw [hidx]; norm_num)
  rw [index_topologicalClosure_map_addBohrCompactification_eq, hidx]

end Witnesses

end TopologicalAddGroup

end
