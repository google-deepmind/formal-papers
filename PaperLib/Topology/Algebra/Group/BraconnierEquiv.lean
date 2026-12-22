module

public import PaperLib.Topology.Algebra.Group.Braconnier
public import PaperLib.Topology.Homeomorph.CompactOpen
public import PaperLib.Topology.Instances.AddCircle

import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The Braconnier Topology on `ContinuousMulEquiv` and `ContinuousAddEquiv`

Given a topological group `G`, the group `G ≃ₜ* G` of multiplicative topological automorphisms
(respectively, `G ≃ₜ+ G` of additive topological automorphisms) carries the **Braconnier topology**
induced from Arens's bilateral compact-open topology on `G ≃ₜ G` along the forgetful map
`toHomeomorph`. Under this topology, inversion is unconditionally continuous, evaluation at a fixed
point is unconditionally continuous, joint evaluation and multiplication are continuous whenever
`(G, G)` is a locally compact pair (in particular, whenever `G` is locally compact), and
`G ≃ₜ* G` is second-countable whenever `G` is locally compact and second-countable.

Moreover, `ContinuousMulEquiv.braconnierAutEquiv` identifies `(G ≃ₜ* G)` equipped with the
Braconnier topology canonically with `TopologicalGroup.BraconnierAut G` from
`PaperLib.Topology.Algebra.Group.Braconnier` as a topological group isomorphism.

Declarations are placed directly in the upstream `ContinuousMulEquiv` and `ContinuousAddEquiv`
namespaces for dot-notation ergonomics alongside Mathlib's API. To avoid global typeclass and
`@[simp]`/`@[fun_prop]` pollution on upstream types, all topology and topological-group instances
on `G ≃ₜ* G` and `G ≃ₜ+ G`, as well as `@[simp]`/`@[fun_prop]` lemmas with upstream heads, are
registered in `scoped[Braconnier]` (building on the global `Group` instances imported via
`PaperLib.Topology.Algebra.Group.Braconnier` and `PaperLib.Topology.Instances.AddCircle`).

## Main declarations

- `ContinuousMulEquiv.toHomeomorph_one`, `ContinuousMulEquiv.toHomeomorph_mul`,
  `ContinuousMulEquiv.toHomeomorph_inv`, `ContinuousMulEquiv.toHomeomorph_injective`,
  `ContinuousMulEquiv.toHomeomorphMonoidHom`, `ContinuousMulEquiv.toHomeomorphMonoidHom_apply`
  (and `ContinuousAddEquiv` counterparts)
- `ContinuousMulEquiv.braconnierTopology`, `ContinuousAddEquiv.braconnierTopology`,
  `ContinuousMulEquiv.braconnierTopology_def`, `ContinuousAddEquiv.braconnierTopology_def`,
  `ContinuousMulEquiv.instTopologicalSpace`, `ContinuousAddEquiv.instTopologicalSpace`,
  `ContinuousMulEquiv.isInducing_toHomeomorph`, `ContinuousMulEquiv.isEmbedding_toHomeomorph`,
  `ContinuousMulEquiv.continuous_toHomeomorph`, `ContinuousMulEquiv.continuous_symm`,
  `ContinuousMulEquiv.instContinuousEvalConst`, `ContinuousMulEquiv.continuous_evalConst`,
  `ContinuousMulEquiv.instContinuousEval`, `ContinuousMulEquiv.continuous_eval`,
  `ContinuousMulEquiv.instT2Space`, `ContinuousMulEquiv.instIsTopologicalGroup`,
  `ContinuousMulEquiv.instSecondCountableTopology` (and their `ContinuousAddEquiv` counterparts)
- `ContinuousMulEquiv.braconnierTopology_eq_induced_braconnierAut`,
  `ContinuousMulEquiv.braconnierAutHomeomorph`, `ContinuousMulEquiv.braconnierAutEquiv`

## References

* A. R. Mirotin, *Boundedness of Hausdorff-type operators with two-variable kernels on Lebesgue
  spaces*, arXiv:2506.14333 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Topology TopologicalSpace

/-! ### 1. Group compatibility along `toHomeomorph` -/

namespace ContinuousMulEquiv

section Group

variable {M : Type*} [TopologicalSpace M] [Mul M]

/-- `ContinuousMulEquiv.toHomeomorph` maps the identity automorphism to `1 : M ≃ₜ M`. -/
theorem toHomeomorph_one : (1 : M ≃ₜ* M).toHomeomorph = (1 : M ≃ₜ M) := rfl

/-- `ContinuousMulEquiv.toHomeomorph` preserves group multiplication. -/
theorem toHomeomorph_mul (φ ψ : M ≃ₜ* M) :
    (φ * ψ).toHomeomorph = φ.toHomeomorph * ψ.toHomeomorph := rfl

/-- `ContinuousMulEquiv.toHomeomorph` preserves group inversion. -/
theorem toHomeomorph_inv (φ : M ≃ₜ* M) :
    (φ⁻¹).toHomeomorph = φ.toHomeomorph⁻¹ := rfl

/-- `ContinuousMulEquiv.toHomeomorph` is injective on `M ≃ₜ* N`. -/
theorem toHomeomorph_injective {N : Type*} [TopologicalSpace N] [Mul N] :
    Function.Injective (toHomeomorph : (M ≃ₜ* N) → (M ≃ₜ N)) :=
  fun _ _ h ↦ ext fun x ↦ congrArg (fun f : M ≃ₜ N ↦ f x) h

/-- Bundled group monomorphism `(M ≃ₜ* M) →* (M ≃ₜ M)` forgetting multiplicativity. -/
def toHomeomorphMonoidHom : (M ≃ₜ* M) →* (M ≃ₜ M) where
  toFun := toHomeomorph
  map_one' := toHomeomorph_one
  map_mul' := toHomeomorph_mul

/-- Evaluation of `ContinuousMulEquiv.toHomeomorphMonoidHom`. -/
@[simp, grind =]
theorem toHomeomorphMonoidHom_apply (φ : M ≃ₜ* M) :
    toHomeomorphMonoidHom φ = φ.toHomeomorph := rfl

end Group

end ContinuousMulEquiv

scoped[Braconnier] attribute [simp]
  ContinuousMulEquiv.toHomeomorph_one ContinuousMulEquiv.toHomeomorph_mul
  ContinuousMulEquiv.toHomeomorph_inv

namespace ContinuousAddEquiv

section Group

variable {M : Type*} [TopologicalSpace M] [Add M]

/-- `ContinuousAddEquiv.toHomeomorph` maps the identity automorphism to `1 : M ≃ₜ M`. -/
theorem toHomeomorph_one : (1 : M ≃ₜ+ M).toHomeomorph = (1 : M ≃ₜ M) := rfl

/-- `ContinuousAddEquiv.toHomeomorph` preserves group multiplication. -/
theorem toHomeomorph_mul (φ ψ : M ≃ₜ+ M) :
    (φ * ψ).toHomeomorph = φ.toHomeomorph * ψ.toHomeomorph := rfl

/-- `ContinuousAddEquiv.toHomeomorph` preserves group inversion. -/
theorem toHomeomorph_inv (φ : M ≃ₜ+ M) :
    (φ⁻¹).toHomeomorph = φ.toHomeomorph⁻¹ := rfl

/-- `ContinuousAddEquiv.toHomeomorph` is injective on `M ≃ₜ+ N`. -/
theorem toHomeomorph_injective {N : Type*} [TopologicalSpace N] [Add N] :
    Function.Injective (toHomeomorph : (M ≃ₜ+ N) → (M ≃ₜ N)) :=
  fun _ _ h ↦ ext fun x ↦ congrArg (fun f : M ≃ₜ N ↦ f x) h

/-- Bundled group monomorphism `(M ≃ₜ+ M) →* (M ≃ₜ M)` forgetting additivity. -/
def toHomeomorphMonoidHom : (M ≃ₜ+ M) →* (M ≃ₜ M) where
  toFun := toHomeomorph
  map_one' := toHomeomorph_one
  map_mul' := toHomeomorph_mul

/-- Evaluation of `ContinuousAddEquiv.toHomeomorphMonoidHom`. -/
@[simp, grind =]
theorem toHomeomorphMonoidHom_apply (φ : M ≃ₜ+ M) :
    toHomeomorphMonoidHom φ = φ.toHomeomorph := rfl

end Group

end ContinuousAddEquiv

scoped[Braconnier] attribute [simp]
  ContinuousAddEquiv.toHomeomorph_one ContinuousAddEquiv.toHomeomorph_mul
  ContinuousAddEquiv.toHomeomorph_inv

/-! ### 2. The Braconnier topology on `G ≃ₜ* G` and `G ≃ₜ+ G` -/

namespace ContinuousMulEquiv

section BraconnierTopologyDef

variable (G : Type*) [Mul G] [TopologicalSpace G]

/-- The **Braconnier topology** on `G ≃ₜ* G`, induced along `ContinuousMulEquiv.toHomeomorph`
from Arens's bilateral compact-open topology `Homeomorph.bilateralCompactOpen` on `G ≃ₜ G`. -/
@[to_additive (attr := instance_reducible)
  /-- The **Braconnier topology** on `G ≃ₜ+ G`, induced along `ContinuousAddEquiv.toHomeomorph`
  from Arens's bilateral compact-open topology `Homeomorph.bilateralCompactOpen` on `G ≃ₜ G`. -/]
def braconnierTopology : TopologicalSpace (G ≃ₜ* G) :=
  TopologicalSpace.induced
    (ContinuousMulEquiv.toHomeomorph : (G ≃ₜ* G) → (G ≃ₜ G))
    Homeomorph.bilateralCompactOpen

/-- Definitional unfolding of `ContinuousMulEquiv.braconnierTopology`. -/
@[to_additive /-- Definitional unfolding of `ContinuousAddEquiv.braconnierTopology`. -/]
theorem braconnierTopology_def :
    braconnierTopology G =
      TopologicalSpace.induced
        (ContinuousMulEquiv.toHomeomorph : (G ≃ₜ* G) → (G ≃ₜ G))
        Homeomorph.bilateralCompactOpen := rfl

/-- Equip `G ≃ₜ* G` with the Braconnier topology. -/
@[to_additive (attr := instance_reducible) /-- Equip `G ≃ₜ+ G` with the Braconnier topology. -/]
def instTopologicalSpace : TopologicalSpace (G ≃ₜ* G) :=
  braconnierTopology G

end BraconnierTopologyDef

end ContinuousMulEquiv

scoped[Braconnier] attribute [instance]
  ContinuousMulEquiv.instTopologicalSpace ContinuousAddEquiv.instTopologicalSpace

namespace ContinuousMulEquiv

section BraconnierTopology

open scoped Braconnier

variable {G : Type*} [Mul G] [TopologicalSpace G]

/-- `ContinuousMulEquiv.toHomeomorph` is topology-inducing for the Braconnier topology. -/
@[to_additive
  /-- `ContinuousAddEquiv.toHomeomorph` is topology-inducing for the Braconnier topology. -/]
theorem isInducing_toHomeomorph :
    IsInducing (toHomeomorph : (G ≃ₜ* G) → (G ≃ₜ G)) := ⟨rfl⟩

/-- `ContinuousMulEquiv.toHomeomorph` is a topological embedding into `(G ≃ₜ G)`. -/
@[to_additive
  /-- `ContinuousAddEquiv.toHomeomorph` is a topological embedding into `(G ≃ₜ G)`. -/]
theorem isEmbedding_toHomeomorph :
    IsEmbedding (toHomeomorph : (G ≃ₜ* G) → (G ≃ₜ G)) :=
  ⟨isInducing_toHomeomorph, toHomeomorph_injective⟩

/-- The forgetful map `ContinuousMulEquiv.toHomeomorph : (G ≃ₜ* G) → (G ≃ₜ G)` is continuous. -/
@[to_additive
  /-- The forgetful map `ContinuousAddEquiv.toHomeomorph : (G ≃ₜ+ G) → (G ≃ₜ G)` is
  continuous. -/]
theorem continuous_toHomeomorph :
    Continuous (toHomeomorph : (G ≃ₜ* G) → (G ≃ₜ G)) :=
  isInducing_toHomeomorph.continuous

/-- Inversion `φ ↦ φ.symm` on `G ≃ₜ* G` is unconditionally continuous in the Braconnier
topology. -/
@[to_additive
  /-- Inversion `φ ↦ φ.symm` on `G ≃ₜ+ G` is unconditionally continuous in the Braconnier
  topology. -/]
theorem continuous_symm :
    Continuous (ContinuousMulEquiv.symm : (G ≃ₜ* G) → (G ≃ₜ* G)) := by
  rw [isInducing_toHomeomorph.continuous_iff]
  exact Homeomorph.continuous_symm_bilateral.comp continuous_toHomeomorph

/-- Pointwise evaluation `φ ↦ φ x` at a fixed `x : G` is unconditionally continuous on `G ≃ₜ* G`
with the Braconnier topology. -/
@[to_additive
  /-- Pointwise evaluation `φ ↦ φ x` at a fixed `x : G` is unconditionally continuous on `G ≃ₜ+ G`
  with the Braconnier topology. -/]
theorem instContinuousEvalConst : ContinuousEvalConst (G ≃ₜ* G) G G :=
  .of_continuous_forget continuous_toHomeomorph

/-- Pointwise evaluation `φ ↦ φ x` is continuous for every `x : G`. -/
@[to_additive /-- Pointwise evaluation `φ ↦ φ x` is continuous for every `x : G`. -/]
theorem continuous_evalConst (x : G) :
    Continuous (fun φ : G ≃ₜ* G ↦ φ x) :=
  let _ := instContinuousEvalConst (G := G)
  continuous_eval_const x

/-- Joint evaluation `(φ, x) ↦ φ x` on `(G ≃ₜ* G) × G` is continuous whenever `(G, G)` is a
locally compact pair. -/
@[to_additive
  /-- Joint evaluation `(φ, x) ↦ φ x` on `(G ≃ₜ+ G) × G` is continuous whenever `(G, G)` is a
  locally compact pair. -/]
theorem instContinuousEval [LocallyCompactPair G G] : ContinuousEval (G ≃ₜ* G) G G :=
  .of_continuous_forget continuous_toHomeomorph

/-- Joint evaluation `(φ, x) ↦ φ x` on `(G ≃ₜ* G) × G` is continuous whenever `(G, G)` is a
locally compact pair. -/
@[to_additive
  /-- Joint evaluation `(φ, x) ↦ φ x` on `(G ≃ₜ+ G) × G` is continuous whenever `(G, G)` is a
  locally compact pair. -/]
theorem continuous_eval [LocallyCompactPair G G] :
    Continuous (fun p : (G ≃ₜ* G) × G ↦ p.1 p.2) :=
  let _ := instContinuousEval (G := G)
  ContinuousEval.continuous_eval

/-- `G ≃ₜ* G` with the Braconnier topology is Hausdorff whenever `G` is Hausdorff. -/
@[to_additive
  /-- `G ≃ₜ+ G` with the Braconnier topology is Hausdorff whenever `G` is Hausdorff. -/]
theorem instT2Space [T2Space G] : T2Space (G ≃ₜ* G) :=
  isEmbedding_toHomeomorph.t2Space

/-- Whenever `(G, G)` is a locally compact pair, `G ≃ₜ* G` with the Braconnier topology is a
topological group. -/
theorem instIsTopologicalGroup [LocallyCompactPair G G] : IsTopologicalGroup (G ≃ₜ* G) where
  continuous_mul := by
    rw [isInducing_toHomeomorph.continuous_iff]
    exact continuous_mul.comp (continuous_toHomeomorph.prodMap continuous_toHomeomorph)
  continuous_inv := continuous_symm

/-- `G ≃ₜ* G` with the Braconnier topology is second-countable whenever `G` is locally compact and
second-countable. -/
@[to_additive
  /-- `G ≃ₜ+ G` with the Braconnier topology is second-countable whenever `G` is locally compact
  and second-countable. -/]
theorem instSecondCountableTopology [LocallyCompactSpace G] [SecondCountableTopology G] :
    SecondCountableTopology (G ≃ₜ* G) :=
  (Homeomorph.isEmbedding_bilateralEmbedding.comp isEmbedding_toHomeomorph).secondCountableTopology

end BraconnierTopology

end ContinuousMulEquiv

namespace ContinuousAddEquiv

section TopologicalGroup

open scoped Braconnier

variable {G : Type*} [Add G] [TopologicalSpace G]

/-- Whenever `(G, G)` is a locally compact pair, `G ≃ₜ+ G` with the Braconnier topology is a
topological group. -/
theorem instIsTopologicalGroup [LocallyCompactPair G G] : IsTopologicalGroup (G ≃ₜ+ G) where
  continuous_mul := by
    rw [isInducing_toHomeomorph.continuous_iff]
    exact continuous_mul.comp (continuous_toHomeomorph.prodMap continuous_toHomeomorph)
  continuous_inv := continuous_symm

end TopologicalGroup

end ContinuousAddEquiv

scoped[Braconnier] attribute [instance]
  ContinuousMulEquiv.instContinuousEvalConst ContinuousAddEquiv.instContinuousEvalConst
  ContinuousMulEquiv.instContinuousEval ContinuousAddEquiv.instContinuousEval
  ContinuousMulEquiv.instT2Space ContinuousAddEquiv.instT2Space
  ContinuousMulEquiv.instIsTopologicalGroup ContinuousAddEquiv.instIsTopologicalGroup
  ContinuousMulEquiv.instSecondCountableTopology ContinuousAddEquiv.instSecondCountableTopology

scoped[Braconnier] attribute [fun_prop]
  ContinuousMulEquiv.continuous_toHomeomorph ContinuousAddEquiv.continuous_toHomeomorph
  ContinuousMulEquiv.continuous_symm ContinuousAddEquiv.continuous_symm
  ContinuousMulEquiv.continuous_evalConst ContinuousAddEquiv.continuous_evalConst
  ContinuousMulEquiv.continuous_eval ContinuousAddEquiv.continuous_eval

/-! ### 3. Canonical isomorphism with `TopologicalGroup.BraconnierAut` -/

namespace ContinuousMulEquiv

section BraconnierAutBridge

variable (G : Type*) [Mul G] [TopologicalSpace G]

/-- The Braconnier topology `ContinuousMulEquiv.braconnierTopology G` on `G ≃ₜ* G` coincides
with the pullback of `TopologicalGroup.BraconnierAut.braconnierTopology` along `φ ↦ ⟨φ⟩`. -/
theorem braconnierTopology_eq_induced_braconnierAut :
    braconnierTopology G =
      TopologicalSpace.induced
        (fun φ : G ≃ₜ* G ↦ (⟨φ⟩ : TopologicalGroup.BraconnierAut G))
        TopologicalGroup.BraconnierAut.braconnierTopology := by
  rw [braconnierTopology_def, Homeomorph.bilateralCompactOpen_def,
    TopologicalGroup.BraconnierAut.braconnierTopology_def, induced_compose, induced_compose]
  congr 1
  funext φ
  refine Prod.ext (ContinuousMap.ext fun x ↦ ?_) (ContinuousMap.ext fun x ↦ ?_)
  · simp only [Function.comp_apply, Homeomorph.bilateralEmbedding_fst,
      Homeomorph.toContinuousMap_apply,
      TopologicalGroup.BraconnierAut.bilateralEmbedding_fst,
      TopologicalGroup.BraconnierAut.toContinuousMap_apply]
    rfl
  · simp only [Function.comp_apply, Homeomorph.bilateralEmbedding_snd,
      Homeomorph.toContinuousMap_apply,
      TopologicalGroup.BraconnierAut.bilateralEmbedding_snd,
      TopologicalGroup.BraconnierAut.toContinuousMap_apply]
    rfl

section

open scoped Braconnier

/-- Canonical homeomorphism `(G ≃ₜ* G) ≃ₜ TopologicalGroup.BraconnierAut G` identifying
`G ≃ₜ* G` equipped with the Braconnier topology (`open scoped Braconnier`) with
`TopologicalGroup.BraconnierAut G`. -/
def braconnierAutHomeomorph : (G ≃ₜ* G) ≃ₜ TopologicalGroup.BraconnierAut G where
  toFun φ := ⟨φ⟩
  invFun A := A.toContinuousMulEquiv
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    change Continuous[braconnierTopology G, TopologicalGroup.BraconnierAut.braconnierTopology] _
    rw [braconnierTopology_eq_induced_braconnierAut]
    exact continuous_induced_dom
  continuous_invFun := by
    change Continuous[TopologicalGroup.BraconnierAut.braconnierTopology, braconnierTopology G] _
    rw [braconnierTopology_eq_induced_braconnierAut, continuous_induced_rng]
    exact continuous_id

/-- Canonical topological multiplicative group isomorphism
`(G ≃ₜ* G) ≃ₜ* TopologicalGroup.BraconnierAut G` (`open scoped Braconnier`). -/
def braconnierAutEquiv : (G ≃ₜ* G) ≃ₜ* TopologicalGroup.BraconnierAut G where
  __ := braconnierAutHomeomorph G
  map_mul' _ _ := rfl

variable {G}

/-- Definitional unfolding of `ContinuousMulEquiv.braconnierAutHomeomorph`. -/
theorem braconnierAutHomeomorph_def (φ : G ≃ₜ* G) :
    braconnierAutHomeomorph G φ = ⟨φ⟩ := rfl

/-- Pointwise evaluation of `ContinuousMulEquiv.braconnierAutHomeomorph`. -/
@[simp, grind =]
theorem braconnierAutHomeomorph_coe_apply (φ : G ≃ₜ* G) (x : G) :
    (braconnierAutHomeomorph G φ) x = φ x := rfl

/-- Inverse evaluation of `ContinuousMulEquiv.braconnierAutHomeomorph`. -/
@[simp, grind =]
theorem braconnierAutHomeomorph_symm_apply (A : TopologicalGroup.BraconnierAut G) :
    (braconnierAutHomeomorph G).symm A = A.toContinuousMulEquiv := rfl

/-- `ContinuousMulEquiv.braconnierAutHomeomorph` preserves the identity automorphism. -/
@[simp]
theorem braconnierAutHomeomorph_one :
    braconnierAutHomeomorph G 1 = 1 := rfl

/-- `ContinuousMulEquiv.braconnierAutHomeomorph` preserves group multiplication. -/
@[simp]
theorem braconnierAutHomeomorph_mul (φ ψ : G ≃ₜ* G) :
    braconnierAutHomeomorph G (φ * ψ) =
      braconnierAutHomeomorph G φ * braconnierAutHomeomorph G ψ := rfl

/-- `ContinuousMulEquiv.braconnierAutHomeomorph` preserves group inversion. -/
@[simp]
theorem braconnierAutHomeomorph_inv (φ : G ≃ₜ* G) :
    braconnierAutHomeomorph G φ⁻¹ = (braconnierAutHomeomorph G φ)⁻¹ := rfl

/-- Definitional unfolding of `ContinuousMulEquiv.braconnierAutEquiv`. -/
theorem braconnierAutEquiv_def (φ : G ≃ₜ* G) :
    braconnierAutEquiv G φ = ⟨φ⟩ := rfl

/-- Forgetting multiplicativity on `ContinuousMulEquiv.braconnierAutEquiv` recovers
`ContinuousMulEquiv.braconnierAutHomeomorph`. -/
theorem braconnierAutEquiv_toHomeomorph :
    (braconnierAutEquiv G).toHomeomorph = braconnierAutHomeomorph G := rfl

/-- Pointwise evaluation of `ContinuousMulEquiv.braconnierAutEquiv`. -/
@[simp, grind =]
theorem braconnierAutEquiv_coe_apply (φ : G ≃ₜ* G) (x : G) :
    (braconnierAutEquiv G φ) x = φ x := rfl

/-- Inverse evaluation of `ContinuousMulEquiv.braconnierAutEquiv`. -/
@[simp, grind =]
theorem braconnierAutEquiv_symm_apply (A : TopologicalGroup.BraconnierAut G) :
    (braconnierAutEquiv G).symm A = A.toContinuousMulEquiv := rfl

end

end BraconnierAutBridge

end ContinuousMulEquiv
