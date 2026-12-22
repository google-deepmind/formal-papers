module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.PartitionOfUnity

/-!
# The Nachbin–Prolla Stone–Weierstrass Theorem for Modules

Let $X$ be a compact topological space and let $V$ be a locally convex (polynormable) or
seminormed vector space over $\mathbb{R}$ or $\mathbb{C}$. This module develops the
Nachbin–Prolla Stone–Weierstrass theorem characterizing the compact-open (uniform) closure of a
linear subspace $W \subseteq C(X, V)$ that is a module over a (unital or non-unital) scalar
subalgebra $\mathcal{A} \subseteq C(X, \mathbb{K})$: a continuous map $f \in C(X, V)$ lies in
$\overline{W}$ if and only if $f$ can be approximated uniformly by elements of $W$ on each
equivalence class $[x]_{\mathcal{A}}$ of $X$ modulo $\mathcal{A}$. No Hausdorff assumption on $X$
is needed, as evaluation into $\mathbb{R}^{\mathcal{A}}$ factors $X$ onto a compact Hausdorff range.

## Main declarations

* Equivalence modulo a continuous-function family: `ContinuousMap.EquivMod`,
  `ContinuousMap.equivSetoidMod`, `ContinuousMap.equivClassMod`,
  `ContinuousMap.isClosed_equivClassMod`, `ContinuousMap.equivMod_closure_iff`,
  `ContinuousMap.equivMod_nonUnitalAdjoin_iff`, `ContinuousMap.equivMod_adjoin_iff`,
  `ContinuousMap.equivClassMod_eq_singleton_of_separatesPoints`,
  `ContinuousMap.forall_equivClassMod_eq_singleton_iff_separatesPoints`.
* Subalgebra modules and unital lifting: `ContinuousMap.IsSubalgebraModule`,
  `ContinuousMap.isSubalgebraModule_nonUnitalAdjoin_iff`,
  `ContinuousMap.isSubalgebraModule_adjoin_iff`.
* Seminorm, norm, and guarded-supremum localizability: `ContinuousMap.IsLocalizableBy`,
  `ContinuousMap.IsNormLocalizableBy`, `ContinuousMap.sSup_norm_sub_equivClassMod_lt_iff`,
  `ContinuousMap.isNormLocalizableBy_iff_sSup_lt`,
  `ContinuousMap.isLocalizableBy_iff_isNormLocalizableBy`.
* Prolla's Stone–Weierstrass theorem for real modules: `ContinuousMap.mem_closure_iff_seminorm`,
  `ContinuousMap.mem_closure_iff_isLocalizableBy_of_isSubalgebraModule`,
  `ContinuousMap.mem_closure_iff_isLocalizableBy`,
  `ContinuousMap.mem_closure_iff_isLocalizableBy_nonUnital`,
  `ContinuousMap.mem_closure_iff_isNormLocalizableBy_of_isSubalgebraModule`,
  `ContinuousMap.mem_closure_iff_isNormLocalizableBy`,
  `ContinuousMap.mem_closure_iff_isNormLocalizableBy_nonUnital`,
  `ContinuousMap.topologicalClosure_eq_top_of_separatesPoints_of_const_mem`,
  `ContinuousMap.topologicalClosure_eq_top_of_separatesPoints_of_one_mem`.
* Self-adjoint complex reduction and complex module Stone–Weierstrass:
  `ContinuousMap.reContinuousMap`, `ContinuousMap.ofRealContinuousMap`,
  `ContinuousMap.realPartSet`, `ContinuousMap.realPartNonUnitalSubalgebra`,
  `ContinuousMap.realPartSubalgebra`, `ContinuousMap.IsSubalgebraModule.realPartSet_of_star_mem`,
  `ContinuousMap.isSubalgebraModule_iff_realPartSet`, `ContinuousMap.equivMod_realPartSet_iff`,
  `ContinuousMap.mem_closure_iff_isLocalizableBy_realPartSet_of_star_mem`,
  `ContinuousMap.mem_closure_iff_isLocalizableBy_realPartSet_nonUnital_of_star_mem`,
  `ContinuousMap.mem_closure_iff_isNormLocalizableBy_realPartSet_of_star_mem`,
  `ContinuousMap.mem_closure_iff_isNormLocalizableBy_realPartSet_nonUnital_of_star_mem`,
  `ContinuousMap.mem_closure_iff_isLocalizableBy_realPartSet`,
  `ContinuousMap.mem_closure_iff_isNormLocalizableBy_realPartSet`,
  `ContinuousMap.mem_closure_iff_isLocalizableBy_starSubalgebra`,
  `ContinuousMap.mem_closure_iff_isNormLocalizableBy_starSubalgebra`.
* Positive and sharpness witnesses on $[0, 1]$: `ContinuousMap.unitIntervalSymmetricSubalgebra`,
  `ContinuousMap.mem_closure_unitIntervalSymmetricSubalgebra_iff`,
  `ContinuousMap.unitIntervalDiscExpSubalgebra`,
  `ContinuousMap.one_le_norm_star_unitIntervalExpMap_sub`,
  `ContinuousMap.not_isSubalgebraModule_realPartSet_unitIntervalDiscExpSubalgebra`,
  `ContinuousMap.exists_isNormLocalizableBy_realPartSet_and_notMem_closure`.

## References

* Wei Miao, Gong Cheng, Jr-Shin Li, *On Uniform Ensemble Controllability of Diagonalizable
  Linear Ensemble Systems*, arXiv:2112.14301 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function Set Topology
open scoped Topology Polynomial

namespace ContinuousMap

/-! ### 1. Equivalence modulo a continuous-function family -/

section EquivMod

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]

/-- Two points `x, y : X` are equivalent modulo `S : Set C(X, E)` if every `f ∈ S` satisfies
`f x = f y`. -/
def EquivMod (S : Set C(X, E)) (x y : X) : Prop := ∀ f ∈ S, f x = f y

theorem equivMod_def (S : Set C(X, E)) (x y : X) : EquivMod S x y = (∀ f ∈ S, f x = f y) := rfl

theorem equivMod_iff {S : Set C(X, E)} {x y : X} : EquivMod S x y ↔ ∀ f ∈ S, f x = f y := Iff.rfl

/-- Equivalence modulo `S` is reflexive. -/
@[refl]
theorem EquivMod.refl (S : Set C(X, E)) (x : X) : EquivMod S x x := fun _ _ ↦ rfl

/-- Equivalence modulo `S` is symmetric. -/
@[symm]
theorem EquivMod.symm {S : Set C(X, E)} {x y : X} (h : EquivMod S x y) : EquivMod S y x :=
  fun f hf ↦ (h f hf).symm

/-- Equivalence modulo `S` is transitive. -/
@[trans]
theorem EquivMod.trans {S : Set C(X, E)} {x y z : X}
    (hxy : EquivMod S x y) (hyz : EquivMod S y z) : EquivMod S x z :=
  fun f hf ↦ (hxy f hf).trans (hyz f hf)

/-- Symmetry of `EquivMod` as an equivalence. -/
theorem equivMod_comm {S : Set C(X, E)} {x y : X} : EquivMod S x y ↔ EquivMod S y x :=
  ⟨EquivMod.symm, EquivMod.symm⟩

/-- The `Setoid` on `X` induced by indistinguishability under `S : Set C(X, E)`. -/
def equivSetoidMod (S : Set C(X, E)) : Setoid X where
  r := EquivMod S
  iseqv := ⟨EquivMod.refl S, EquivMod.symm, EquivMod.trans⟩

theorem equivSetoidMod_rel {S : Set C(X, E)} {x y : X} :
    (equivSetoidMod S).r x y ↔ ∀ f ∈ S, f x = f y := Iff.rfl

/-- The equivalence class `[x]_S = {y : X | EquivMod S y x}` of `x` modulo `S`. -/
def equivClassMod (S : Set C(X, E)) (x : X) : Set X := {y : X | EquivMod S y x}

theorem equivClassMod_def (S : Set C(X, E)) (x : X) :
    equivClassMod S x = {y : X | EquivMod S y x} := rfl

@[simp, grind =]
theorem mem_equivClassMod_iff {S : Set C(X, E)} {x y : X} :
    y ∈ equivClassMod S x ↔ EquivMod S y x := Iff.rfl

/-- Every point belongs to its own equivalence class modulo `S`. -/
theorem self_mem_equivClassMod (S : Set C(X, E)) (x : X) : x ∈ equivClassMod S x :=
  EquivMod.refl S x

/-- Every equivalence class modulo `S` is nonempty. -/
theorem equivClassMod_nonempty (S : Set C(X, E)) (x : X) : (equivClassMod S x).Nonempty :=
  ⟨x, self_mem_equivClassMod S x⟩

/-- Two equivalence classes modulo `S` coincide iff their representatives are equivalent. -/
theorem equivClassMod_eq_iff {S : Set C(X, E)} {x y : X} :
    equivClassMod S x = equivClassMod S y ↔ EquivMod S x y := by
  refine ⟨fun h ↦ by have hx := self_mem_equivClassMod S x; rw [h] at hx; exact hx, fun hxy ↦ ?_⟩
  ext z
  exact ⟨fun hzx ↦ hzx.trans hxy, fun hzy ↦ hzy.trans hxy.symm⟩

/-- Equivalence modulo `S` is antitone in `S`. -/
theorem equivMod_antitone {S₁ S₂ : Set C(X, E)} (hS : S₁ ⊆ S₂) {x y : X}
    (h : EquivMod S₂ x y) : EquivMod S₁ x y :=
  fun f hf ↦ h f (hS hf)

/-- Equivalence classes modulo `S` shrink as `S` grows. -/
theorem equivClassMod_antitone {S₁ S₂ : Set C(X, E)} (hS : S₁ ⊆ S₂) (x : X) :
    equivClassMod S₂ x ⊆ equivClassMod S₁ x :=
  fun _ hy ↦ equivMod_antitone hS hy

/-- Representation of `[x]_S` as the intersection of fibers `f ⁻¹' {f x}` over `f ∈ S`. -/
theorem equivClassMod_eq_iInter (S : Set C(X, E)) (x : X) :
    equivClassMod S x = ⋂ f ∈ S, f ⁻¹' {f x} := by ext y; simp [equivMod_iff]

/-- When `E` is $T_1$, every equivalence class modulo `S` is closed in `X`. -/
theorem isClosed_equivClassMod [T1Space E] (S : Set C(X, E)) (x : X) :
    IsClosed (equivClassMod S x) := by
  rw [equivClassMod_eq_iInter]
  exact isClosed_biInter fun f _ ↦ isClosed_singleton.preimage f.continuous

/-- When `E` is Hausdorff, equivalence modulo `closure S` coincides with equivalence modulo `S`. -/
theorem equivMod_closure_iff [T2Space E] {S : Set C(X, E)} {x y : X} :
    EquivMod (closure S) x y ↔ EquivMod S x y := by
  refine ⟨equivMod_antitone subset_closure, fun h f hf ↦ ?_⟩
  exact closure_minimal h (isClosed_eq (continuous_eval_const x) (continuous_eval_const y)) hf

/-- When `E` is Hausdorff, `closure S` and `S` determine identical equivalence classes. -/
theorem equivClassMod_closure [T2Space E] (S : Set C(X, E)) (x : X) :
    equivClassMod (closure S) x = equivClassMod S x := by
  ext y; exact equivMod_closure_iff

/-- If `S` separates points of `X`, then every equivalence class modulo `S` is a singleton. -/
theorem equivClassMod_eq_singleton_of_separatesPoints {S : Set C(X, E)}
    (hS : ((fun f : C(X, E) ↦ (f : X → E)) '' S).SeparatesPoints) (x : X) :
    equivClassMod S x = {x} := by
  ext y
  refine ⟨fun hy ↦ ?_, fun hy ↦ (Set.mem_singleton_iff.mp hy).symm ▸ self_mem_equivClassMod S x⟩
  by_contra hne
  obtain ⟨_, ⟨f, hfS, rfl⟩, hne_val⟩ := hS hne
  exact hne_val (hy f hfS)

/-- Every equivalence class modulo `S` is a singleton iff `S` separates points of `X`. -/
theorem forall_equivClassMod_eq_singleton_iff_separatesPoints {S : Set C(X, E)} :
    (∀ x : X, equivClassMod S x = {x}) ↔
      ((fun f : C(X, E) ↦ (f : X → E)) '' S).SeparatesPoints := by
  refine ⟨fun h x y hxy ↦ ?_, equivClassMod_eq_singleton_of_separatesPoints⟩
  have hx : x ∉ equivClassMod S y := by rw [h y, Set.mem_singleton_iff]; exact hxy
  rw [mem_equivClassMod_iff, equivMod_iff] at hx
  push Not at hx
  obtain ⟨f, hfS, hne⟩ := hx
  exact ⟨f, ⟨f, hfS, rfl⟩, hne⟩

end EquivMod

section EquivModAlgebra

/-- Equivalence modulo `NonUnitalAlgebra.adjoin R S` coincides with equivalence modulo `S`. -/
theorem equivMod_nonUnitalAdjoin_iff {R X E : Type*} [CommSemiring R]
    [TopologicalSpace X] [TopologicalSpace E] [Semiring E] [IsTopologicalSemiring E]
    [Module R E] [ContinuousConstSMul R E] [IsScalarTower R E E] [SMulCommClass R E E]
    {S : Set C(X, E)} {x y : X} :
    EquivMod (NonUnitalAlgebra.adjoin R S : Set C(X, E)) x y ↔ EquivMod S x y := by
  refine ⟨equivMod_antitone (NonUnitalAlgebra.subset_adjoin R), fun h f hf ↦ ?_⟩
  induction hf using NonUnitalAlgebra.adjoin_induction with
  | mem g hg => exact h g hg
  | zero => rfl
  | add g₁ g₂ _ _ hg₁ hg₂ => simp [hg₁, hg₂]
  | mul g₁ g₂ _ _ hg₁ hg₂ => simp [hg₁, hg₂]
  | smul r g _ hg => simp [hg]

/-- Equivalence classes modulo `NonUnitalAlgebra.adjoin R S` coincide with those modulo `S`. -/
theorem equivClassMod_nonUnitalAdjoin {R X E : Type*} [CommSemiring R]
    [TopologicalSpace X] [TopologicalSpace E] [Semiring E] [IsTopologicalSemiring E]
    [Module R E] [ContinuousConstSMul R E] [IsScalarTower R E E] [SMulCommClass R E E]
    (S : Set C(X, E)) (x : X) :
    equivClassMod (NonUnitalAlgebra.adjoin R S : Set C(X, E)) x = equivClassMod S x := by
  ext y; exact equivMod_nonUnitalAdjoin_iff

/-- Equivalence modulo `Algebra.adjoin R S` coincides with equivalence modulo `S` because constant
algebra-map functions never separate points. -/
theorem equivMod_adjoin_iff {R X E : Type*} [CommSemiring R]
    [TopologicalSpace X] [TopologicalSpace E] [Semiring E] [IsTopologicalSemiring E] [Algebra R E]
    {S : Set C(X, E)} {x y : X} :
    EquivMod (Algebra.adjoin R S : Set C(X, E)) x y ↔ EquivMod S x y := by
  refine ⟨equivMod_antitone Algebra.subset_adjoin, fun h f hf ↦ ?_⟩
  induction hf using Algebra.adjoin_induction with
  | mem g hg => exact h g hg
  | algebraMap r => simp
  | add g₁ g₂ _ _ hg₁ hg₂ => simp [hg₁, hg₂]
  | mul g₁ g₂ _ _ hg₁ hg₂ => simp [hg₁, hg₂]

/-- Equivalence classes modulo `Algebra.adjoin R S` coincide with those modulo `S`. -/
theorem equivClassMod_adjoin {R X E : Type*} [CommSemiring R]
    [TopologicalSpace X] [TopologicalSpace E] [Semiring E] [IsTopologicalSemiring E] [Algebra R E]
    (S : Set C(X, E)) (x : X) :
    equivClassMod (Algebra.adjoin R S : Set C(X, E)) x = equivClassMod S x := by
  ext y; exact equivMod_adjoin_iff

end EquivModAlgebra

/-! ### 2. Subalgebra modules and unital lifting -/

section SubalgebraModule

variable {𝕜 X V : Type*} [TopologicalSpace X] [TopologicalSpace 𝕜] [Semiring 𝕜]
  [TopologicalSpace V] [AddCommMonoid V] [Module 𝕜 V] [ContinuousSMul 𝕜 V]

/-- A subset `W : Set C(X, V)` is an `A`-module (for `A : Set C(X, 𝕜)`) if `W` is closed under
pointwise scalar multiplication `a • g` (`x ↦ a x • g x`) by elements `a ∈ A`. -/
def IsSubalgebraModule (A : Set C(X, 𝕜)) (W : Set C(X, V)) : Prop :=
  ∀ a ∈ A, ∀ g ∈ W, a • g ∈ W

theorem isSubalgebraModule_def (A : Set C(X, 𝕜)) (W : Set C(X, V)) :
    IsSubalgebraModule A W = (∀ a ∈ A, ∀ g ∈ W, a • g ∈ W) := rfl

theorem isSubalgebraModule_iff {A : Set C(X, 𝕜)} {W : Set C(X, V)} :
    IsSubalgebraModule A W ↔ ∀ a ∈ A, ∀ g ∈ W, a • g ∈ W := Iff.rfl

/-- Antitonicity of `IsSubalgebraModule` in the scalar family `A`. -/
theorem IsSubalgebraModule.antitone_left {A₁ A₂ : Set C(X, 𝕜)} {W : Set C(X, V)}
    (hA : A₁ ⊆ A₂) (h : IsSubalgebraModule A₂ W) : IsSubalgebraModule A₁ W :=
  fun a ha g hg ↦ h a (hA ha) g hg

/-- Every subset `W ⊆ C(X, V)` is vacuously invariant under the empty scalar family. -/
theorem IsSubalgebraModule.empty_left (W : Set C(X, V)) :
    IsSubalgebraModule (∅ : Set C(X, 𝕜)) W :=
  fun _ ha ↦ False.elim ha

/-- Union of two scalar families preserving `W` still preserves `W`. -/
theorem IsSubalgebraModule.union_left {A₁ A₂ : Set C(X, 𝕜)} {W : Set C(X, V)}
    (h₁ : IsSubalgebraModule A₁ W) (h₂ : IsSubalgebraModule A₂ W) :
    IsSubalgebraModule (A₁ ∪ A₂) W := by
  rintro a (ha | ha) g hg
  · exact h₁ a ha g hg
  · exact h₂ a ha g hg

end SubalgebraModule

section UnitalLift

variable {R X : Type*} [TopologicalSpace X] [CommSemiring R] [TopologicalSpace R]
  [IsTopologicalSemiring R]

/-- Every unital subalgebra `A : Subalgebra R C(X, R)` is a module over itself. -/
theorem isSubalgebraModule_self_subalgebra (A : Subalgebra R C(X, R)) :
    IsSubalgebraModule (A : Set C(X, R)) (A : Set C(X, R)) :=
  fun _ ha _ hg ↦ A.mul_mem ha hg

/-- Every non-unital subalgebra `A : NonUnitalSubalgebra R C(X, R)` is a module over itself. -/
theorem isSubalgebraModule_self_nonUnitalSubalgebra (A : NonUnitalSubalgebra R C(X, R)) :
    IsSubalgebraModule (A : Set C(X, R)) (A : Set C(X, R)) :=
  fun _ ha _ hg ↦ A.mul_mem ha hg

variable {V : Type*} [TopologicalSpace V] [AddCommMonoid V] [ContinuousAdd V]
  [Module R V] [ContinuousSMul R V]

/-- An `R`-submodule `W : Submodule R C(X, V)` is invariant under `NonUnitalAlgebra.adjoin R S`
iff it is invariant under `S`. -/
theorem isSubalgebraModule_nonUnitalAdjoin_iff {S : Set C(X, R)} {W : Submodule R C(X, V)} :
    IsSubalgebraModule (NonUnitalAlgebra.adjoin R S : Set C(X, R)) (W : Set C(X, V)) ↔
      IsSubalgebraModule S (W : Set C(X, V)) := by
  refine ⟨IsSubalgebraModule.antitone_left (NonUnitalAlgebra.subset_adjoin R), fun h a ha ↦ ?_⟩
  induction ha using NonUnitalAlgebra.adjoin_induction with
  | mem s hs => exact fun g hg ↦ h s hs g hg
  | zero => intro g _; rw [zero_smul]; exact W.zero_mem
  | add a₁ a₂ _ _ h₁ h₂ => intro g hg; rw [add_smul]; exact W.add_mem (h₁ g hg) (h₂ g hg)
  | mul a₁ a₂ _ _ h₁ h₂ => intro g hg; rw [mul_smul]; exact h₁ (a₂ • g) (h₂ g hg)
  | smul r a _ ha =>
    intro g hg
    have hsmul : (r • a) • g = r • (a • g) := by ext x; exact mul_smul r (a x) (g x)
    rw [hsmul]; exact W.smul_mem r (ha g hg)

/-- Unital-lifting equivalence: an `R`-submodule `W : Submodule R C(X, V)` is invariant under the
unital subalgebra `Algebra.adjoin R S` iff it is invariant under `S`. -/
theorem isSubalgebraModule_adjoin_iff {S : Set C(X, R)} {W : Submodule R C(X, V)} :
    IsSubalgebraModule (Algebra.adjoin R S : Set C(X, R)) (W : Set C(X, V)) ↔
      IsSubalgebraModule S (W : Set C(X, V)) := by
  refine ⟨IsSubalgebraModule.antitone_left Algebra.subset_adjoin, fun h a ha ↦ ?_⟩
  induction ha using Algebra.adjoin_induction with
  | mem s hs => exact fun g hg ↦ h s hs g hg
  | algebraMap r =>
    intro g hg
    have halg : (algebraMap R C(X, R) r) • g = r • g := by
      ext x; simp [ContinuousMap.smul_apply']
    rw [halg]; exact W.smul_mem r hg
  | add a₁ a₂ _ _ h₁ h₂ => intro g hg; rw [add_smul]; exact W.add_mem (h₁ g hg) (h₂ g hg)
  | mul a₁ a₂ _ _ h₁ h₂ => intro g hg; rw [mul_smul]; exact h₁ (a₂ • g) (h₂ g hg)

end UnitalLift

/-! ### 3. Localizability in polynormable and seminormed targets -/

section SeminormLocalizability

variable {X E V : Type*} [TopologicalSpace X] [TopologicalSpace E]
  [AddCommGroup V] [TopologicalSpace V] [Module ℝ V]

/-- Continuous-seminorm localizability of `f : C(X, V)` by `W : Set C(X, V)` modulo
`A : Set C(X, E)`: for every continuous `ℝ`-seminorm `p` on `V`, every `ε > 0`, and every
`[x]_A`, some `g ∈ W` satisfies `p (f y - g y) < ε` for all `y ∈ [x]_A`. -/
def IsLocalizableBy (A : Set C(X, E)) (W : Set C(X, V)) (f : C(X, V)) : Prop :=
  ∀ p : Seminorm ℝ V, Continuous p → ∀ ε > 0, ∀ x : X,
    ∃ g ∈ W, ∀ y ∈ equivClassMod A x, p (f y - g y) < ε

theorem isLocalizableBy_def (A : Set C(X, E)) (W : Set C(X, V)) (f : C(X, V)) :
    IsLocalizableBy A W f =
      (∀ p : Seminorm ℝ V, Continuous p → ∀ ε > 0, ∀ x : X,
        ∃ g ∈ W, ∀ y ∈ equivClassMod A x, p (f y - g y) < ε) := rfl

theorem isLocalizableBy_iff {A : Set C(X, E)} {W : Set C(X, V)} {f : C(X, V)} :
    IsLocalizableBy A W f ↔
      ∀ p : Seminorm ℝ V, Continuous p → ∀ ε > 0, ∀ x : X,
        ∃ g ∈ W, ∀ y ∈ equivClassMod A x, p (f y - g y) < ε := Iff.rfl

/-- `IsLocalizableBy` depends on `A` only through `x ↦ equivClassMod A x`. -/
theorem isLocalizableBy_congr_equivClassMod {E₂ : Type*} [TopologicalSpace E₂]
    {A₁ : Set C(X, E)} {A₂ : Set C(X, E₂)}
    (hEq : ∀ x : X, equivClassMod A₁ x = equivClassMod A₂ x)
    {W : Set C(X, V)} {f : C(X, V)} :
    IsLocalizableBy A₁ W f ↔ IsLocalizableBy A₂ W f := by
  simp only [isLocalizableBy_iff, hEq]

/-- Localizability modulo `Algebra.adjoin R S` coincides with localizability modulo `S`. -/
theorem isLocalizableBy_adjoin_iff {R : Type*} [CommSemiring R] [Semiring E]
    [IsTopologicalSemiring E] [Algebra R E]
    {S : Set C(X, E)} {W : Set C(X, V)} {f : C(X, V)} :
    IsLocalizableBy (Algebra.adjoin R S : Set C(X, E)) W f ↔ IsLocalizableBy S W f :=
  isLocalizableBy_congr_equivClassMod (equivClassMod_adjoin S)

/-- When `S` separates points of `X` and `W` contains all constant maps into `V`, every
`f : C(X, V)` is localizable by `W` under `S`. -/
theorem isLocalizableBy_of_separatesPoints_of_const_mem
    {S : Set C(X, E)} (hS : ((fun f : C(X, E) ↦ (f : X → E)) '' S).SeparatesPoints)
    {W : Set C(X, V)} (hconst : ∀ v : V, const X v ∈ W) (f : C(X, V)) :
    IsLocalizableBy S W f := by
  intro p _ ε hε x
  refine ⟨const X (f x), hconst (f x), fun y hy ↦ ?_⟩
  rw [equivClassMod_eq_singleton_of_separatesPoints hS x, Set.mem_singleton_iff] at hy
  subst hy; simp [hε]

end SeminormLocalizability

section NormLocalizability

variable {X E V : Type*} [TopologicalSpace X] [TopologicalSpace E] [SeminormedAddCommGroup V]

/-- Norm localizability of `f : C(X, V)` by `W : Set C(X, V)` modulo `A : Set C(X, E)` for a
seminormed target `V`. -/
def IsNormLocalizableBy (A : Set C(X, E)) (W : Set C(X, V)) (f : C(X, V)) : Prop :=
  ∀ ε > 0, ∀ x : X, ∃ g ∈ W, ∀ y ∈ equivClassMod A x, ‖f y - g y‖ < ε

theorem isNormLocalizableBy_def (A : Set C(X, E)) (W : Set C(X, V)) (f : C(X, V)) :
    IsNormLocalizableBy A W f =
      (∀ ε > 0, ∀ x : X, ∃ g ∈ W, ∀ y ∈ equivClassMod A x, ‖f y - g y‖ < ε) := rfl

@[simp, grind =]
theorem isNormLocalizableBy_iff {A : Set C(X, E)} {W : Set C(X, V)} {f : C(X, V)} :
    IsNormLocalizableBy A W f ↔
      ∀ ε > 0, ∀ x : X, ∃ g ∈ W, ∀ y ∈ equivClassMod A x, ‖f y - g y‖ < ε := Iff.rfl

/-- `IsNormLocalizableBy` depends on `A` only through `x ↦ equivClassMod A x`. -/
theorem isNormLocalizableBy_congr_equivClassMod {E₂ : Type*} [TopologicalSpace E₂]
    {A₁ : Set C(X, E)} {A₂ : Set C(X, E₂)}
    (hEq : ∀ x : X, equivClassMod A₁ x = equivClassMod A₂ x)
    {W : Set C(X, V)} {f : C(X, V)} :
    IsNormLocalizableBy A₁ W f ↔ IsNormLocalizableBy A₂ W f := by
  simp only [isNormLocalizableBy_iff, hEq]

/-- Norm localizability modulo `Algebra.adjoin R S` coincides with norm localizability modulo
`S`. -/
theorem isNormLocalizableBy_adjoin_iff {R : Type*} [CommSemiring R] [Semiring E]
    [IsTopologicalSemiring E] [Algebra R E]
    {S : Set C(X, E)} {W : Set C(X, V)} {f : C(X, V)} :
    IsNormLocalizableBy (Algebra.adjoin R S : Set C(X, E)) W f ↔ IsNormLocalizableBy S W f :=
  isNormLocalizableBy_congr_equivClassMod (equivClassMod_adjoin S)

/-- On compact `X` with a $T_1$ target `E`, each equivalence class `equivClassMod A x` is nonempty
and compact, so `sSup ((fun y ↦ ‖f y - g y‖) '' equivClassMod A x) < ε` holds iff
`‖f y - g y‖ < ε` holds pointwise on `equivClassMod A x`. -/
theorem sSup_norm_sub_equivClassMod_lt_iff [CompactSpace X] [T1Space E]
    (A : Set C(X, E)) (f g : C(X, V)) (x : X) (ε : ℝ) :
    sSup ((fun y ↦ ‖f y - g y‖) '' equivClassMod A x) < ε ↔
      ∀ y ∈ equivClassMod A x, ‖f y - g y‖ < ε := by
  have hImgCompact : IsCompact ((fun y ↦ ‖f y - g y‖) '' equivClassMod A x) :=
    (isClosed_equivClassMod A x).isCompact.image
      (continuous_norm.comp (f.continuous.sub g.continuous))
  have hImgNonempty : ((fun y ↦ ‖f y - g y‖) '' equivClassMod A x).Nonempty :=
    (equivClassMod_nonempty A x).image _
  refine ⟨fun hlt y hy ↦ (le_csSup hImgCompact.bddAbove (Set.mem_image_of_mem _ hy)).trans_lt hlt,
    fun hpt ↦ ?_⟩
  obtain ⟨y₀, hy₀, hsup⟩ := hImgCompact.sSup_mem hImgNonempty
  exact hsup ▸ hpt y₀ hy₀

/-- On compact `X` with a $T_1$ target `E`, `IsNormLocalizableBy` is equivalent to the guarded
supremum bound `sSup ((fun y ↦ ‖f y - g y‖) '' equivClassMod A x) < ε`. -/
theorem isNormLocalizableBy_iff_sSup_lt [CompactSpace X] [T1Space E]
    {A : Set C(X, E)} {W : Set C(X, V)} {f : C(X, V)} :
    IsNormLocalizableBy A W f ↔
      ∀ ε > 0, ∀ x : X, ∃ g ∈ W,
        sSup ((fun y ↦ ‖f y - g y‖) '' equivClassMod A x) < ε := by
  simp only [isNormLocalizableBy_iff, sSup_norm_sub_equivClassMod_lt_iff]

/-- When `V` is a seminormed `ℝ`-vector space, `IsLocalizableBy` and `IsNormLocalizableBy` are
equivalent. -/
theorem isLocalizableBy_iff_isNormLocalizableBy [NormedSpace ℝ V]
    {A : Set C(X, E)} {W : Set C(X, V)} {f : C(X, V)} :
    IsLocalizableBy A W f ↔ IsNormLocalizableBy A W f := by
  constructor
  · intro h ε hε x
    simpa only [coe_normSeminorm] using h (normSeminorm ℝ V) continuous_norm ε hε x
  · intro h p hp ε hε x
    obtain ⟨C, hC, hCp⟩ := Seminorm.bound_of_continuous_normedSpace p hp
    obtain ⟨g, hgW, hg⟩ := h (ε / C) (div_pos hε hC) x
    refine ⟨g, hgW, fun y hy ↦ ?_⟩
    calc
      p (f y - g y) ≤ C * ‖f y - g y‖ := hCp (f y - g y)
      _ < C * (ε / C) := mul_lt_mul_of_pos_left (hg y hy) hC
      _ = ε := mul_div_cancel₀ ε hC.ne'

end NormLocalizability

/-! ### 4. Prolla's Stone–Weierstrass theorem for real-valued modules -/

section RealModulePolynormable

private lemma seminorm_sum_le {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    (p : Seminorm ℝ V) (s : Finset ι) (v : ι → V) :
    p (∑ i ∈ s, v i) ≤ ∑ i ∈ s, p (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi hs =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    linarith [map_add_le_add p (v i) (∑ j ∈ s, v j), hs]

variable {X V : Type*} [TopologicalSpace X] [CompactSpace X]
  [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [Module ℝ V] [PolynormableSpace ℝ V]

/-- On compact `X`, `f ∈ closure W` in `C(X, V)` (for polynormable `V`) iff `f` can be uniformly
approximated on `X` within every `ε > 0` in every continuous `ℝ`-seminorm `p` on `V`. -/
theorem mem_closure_iff_seminorm {W : Set C(X, V)} {f : C(X, V)} :
    f ∈ closure W ↔
      ∀ p : Seminorm ℝ V, Continuous p → ∀ ε > 0, ∃ g ∈ W, ∀ x : X, p (f x - g x) < ε := by
  constructor
  · intro hf p hp ε hε
    let U₀ : Set C(X, V) := {h : C(X, V) | MapsTo h Set.univ {v : V | p v < ε}}
    have hU_open : IsOpen ((fun g : C(X, V) ↦ f - g) ⁻¹' U₀) :=
      (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ
        (isOpen_lt hp continuous_const)).preimage (continuous_const.sub continuous_id)
    have hf_mem : f ∈ (fun g : C(X, V) ↦ f - g) ⁻¹' U₀ := fun x _ ↦ by
      simp [Set.mem_ofPred_eq, hε]
    obtain ⟨g, hgU, hgW⟩ := mem_closure_iff.mp hf _ hU_open hf_mem
    exact ⟨g, hgW, fun x ↦ hgU (Set.mem_univ x)⟩
  · intro h
    rw [mem_closure_iff_nhds]
    intro N hN
    have hsub_cont : Continuous (fun k : C(X, V) ↦ f - k) := by fun_prop
    have hN' : N ∈ 𝓝 (f - const X (0 : V)) := by rw [const_zero, sub_zero]; exact hN
    have hN₀ : (fun k : C(X, V) ↦ f - k) ⁻¹' N ∈ 𝓝 (const X (0 : V)) :=
      hsub_cont.continuousAt.preimage_mem_nhds hN'
    obtain ⟨⟨_, p⟩, ⟨_, hp⟩, hKp⟩ :=
      ((PolynormableSpace.hasBasis_zero_ball ℝ V).nhds_continuousMapConst (X := X)).mem_iff.mp hN₀
    obtain ⟨g, hgW, hg⟩ := h p hp 1 one_pos
    have hfg : f - g ∈ (fun k : C(X, V) ↦ f - k) ⁻¹' N := hKp fun x _ ↦ by
      simpa only [Seminorm.mem_ball_zero, sub_apply] using hg x
    exact ⟨g, by simpa only [Set.mem_preimage, sub_sub_cancel] using hfg, hgW⟩

private theorem mem_closure_of_isLocalizableBy_subalgebra
    {A : Subalgebra ℝ C(X, ℝ)} {W : Submodule ℝ C(X, V)}
    (hAW : IsSubalgebraModule (A : Set C(X, ℝ)) (W : Set C(X, V)))
    {f : C(X, V)} (hf : IsLocalizableBy (A : Set C(X, ℝ)) (W : Set C(X, V)) f) :
    f ∈ closure (W : Set C(X, V)) := by
  classical
  rw [mem_closure_iff_seminorm]
  intro p hp ε hε
  rcases isEmpty_or_nonempty X with hEmpty | _
  · exact ⟨0, W.zero_mem, fun x ↦ hEmpty.elim x⟩
  let Φ : X → (A → ℝ) := fun x a ↦ (a : C(X, ℝ)) x
  have hΦ : Continuous Φ := continuous_pi fun a ↦ (a : C(X, ℝ)).continuous
  let Y := Set.range Φ
  have : CompactSpace Y := isCompact_iff_compactSpace.mp (isCompact_range hΦ)
  let q : C(X, Y) := ⟨Set.rangeFactorization Φ, hΦ.rangeFactorization⟩
  have hq_surj : Function.Surjective q := fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
  have hq_closed : IsClosedMap q := q.continuous.isClosedMap
  have hq_equiv : ∀ x₁ x₂ : X, q x₁ = q x₂ ↔ EquivMod (A : Set C(X, ℝ)) x₁ x₂ := by
    intro x₁ x₂
    simp only [q, Subtype.ext_iff, funext_iff, Φ, equivMod_iff, SetLike.mem_coe, Subtype.forall]
    rfl
  let ψ : C(Y, ℝ) →ₐ[ℝ] C(X, ℝ) := ContinuousMap.compRightAlgHom ℝ ℝ q
  let AY : Subalgebra ℝ C(Y, ℝ) := A.comap ψ
  have hAY_sep : AY.SeparatesPoints := by
    intro y₁ y₂ hy
    have hne : ∃ a : A, y₁.val a ≠ y₂.val a := by
      by_contra h_all; push Not at h_all; exact hy (Subtype.ext (funext h_all))
    obtain ⟨a, ha⟩ := hne
    let πa : C(Y, ℝ) := ⟨fun y ↦ y.val a, (continuous_apply a).comp continuous_subtypeVal⟩
    exact ⟨πa, ⟨πa, a.property, rfl⟩, ha⟩
  have hhalf : 0 < ε / 2 := half_pos hε
  have hlocal : ∀ y : Y, ∃ g ∈ W, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧
      ∀ x : X, q x ∈ U → p (f x - g x) < ε / 2 := by
    intro y
    obtain ⟨xy, hxy⟩ := hq_surj y
    obtain ⟨gy, hgyW, hgy⟩ := hf p hp (ε / 2) hhalf xy
    let Fy : Set X := {z : X | ε / 2 ≤ p (f z - gy z)}
    have hFy : IsClosed Fy :=
      isClosed_le continuous_const (hp.comp (f.continuous.sub gy.continuous))
    refine ⟨gy, hgyW, (q '' Fy)ᶜ, (hq_closed Fy hFy).isOpen_compl, ?_, fun x hxU ↦ ?_⟩
    · rintro ⟨z, hzFy, hqz⟩
      exact not_lt_of_ge hzFy (hgy z ((hq_equiv z xy).mp (hqz.trans hxy.symm)))
    · by_contra hx_ge; exact hxU ⟨x, le_of_not_gt hx_ge, rfl⟩
  choose gY hgYW U hU_open hyU hU_est using hlocal
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open
    (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, hyU y⟩)
  obtain ⟨ρ, hρ_sub, _⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite_t2space
    isCompact_univ (fun i : s ↦ U i.val) (fun i ↦ hU_open i.val) (locallyFinite_of_finite _)
    (fun y hy ↦ by
      obtain ⟨y₀, hy₀s, hyU₀⟩ := Set.mem_iUnion₂.mp (hs hy)
      exact Set.mem_iUnion.mpr ⟨⟨y₀, hy₀s⟩, hyU₀⟩)
  have hPOU_est : ∀ x : X, p (f x - ∑ i : s, ρ i (q x) • gY i.val x) < ε / 2 := by
    intro x
    have hsum_one : ∑ i : s, ρ i (q x) = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (Set.mem_univ (q x))
    have hfx_eq : f x - ∑ i : s, ρ i (q x) • gY i.val x =
        ∑ i : s, ρ i (q x) • (f x - gY i.val x) := by
      have hf1 : ∑ i : s, ρ i (q x) • f x = f x := by rw [← Finset.sum_smul, hsum_one, one_smul]
      simp only [smul_sub, Finset.sum_sub_distrib, hf1]
    rw [hfx_eq]
    obtain ⟨i₀, hi₀_pos⟩ := ρ.exists_pos (Set.mem_univ (q x))
    calc
      p (∑ i : s, ρ i (q x) • (f x - gY i.val x))
          ≤ ∑ i : s, p (ρ i (q x) • (f x - gY i.val x)) := seminorm_sum_le p _ _
      _ < ∑ i : s, ρ i (q x) * (ε / 2) := by
          refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
          · by_cases hi : ρ i (q x) = 0
            · simp [hi]
            · have hi_pos : 0 < ρ i (q x) := lt_of_le_of_ne (ρ.nonneg i (q x)) (Ne.symm hi)
              rw [map_smul_eq_mul, Real.norm_of_nonneg hi_pos.le]
              exact (mul_lt_mul_of_pos_left (hU_est i.val x (hρ_sub i
                (subset_closure hi))) hi_pos).le
          · rw [map_smul_eq_mul, Real.norm_of_nonneg hi₀_pos.le]
            exact mul_lt_mul_of_pos_left
              (hU_est i₀.val x (hρ_sub i₀ (subset_closure hi₀_pos.ne'))) hi₀_pos
      _ = ε / 2 := by rw [← Finset.sum_mul, hsum_one, one_mul]
  have hBound : ∀ i : s, ∃ B : ℝ, 0 < B ∧ ∀ x : X, p (gY i.val x) ≤ B := by
    intro i
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
      (hp.comp (gY i.val).continuous).continuousOn
    refine ⟨max M 0 + 1, by positivity, fun x ↦ ?_⟩
    have hpx : p (gY i.val x) ≤ M :=
      (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hM x (Set.mem_univ x))
    linarith [le_max_left M 0]
  choose B hB_pos hB_le using hBound
  have hApprox : ∀ i : s, ∃ a ∈ A, ∀ x : X,
      |a x - ρ i (q x)| < (ε / 2) / (((Fintype.card s : ℝ) + 1) * B i) := by
    intro i
    have hδ : 0 < (ε / 2) / (((Fintype.card s : ℝ) + 1) * B i) := by
      have := hB_pos i; positivity
    obtain ⟨b, hb⟩ := exists_mem_subalgebra_near_continuous_of_separatesPoints
      AY hAY_sep (ρ i) (ρ i).continuous _ hδ
    exact ⟨ψ b.val, b.property, fun x ↦ by
      simpa only [ψ, compRightAlgHom_apply, comp_apply, Real.norm_eq_abs] using hb (q x)⟩
  choose a haA ha_approx using hApprox
  refine ⟨∑ i : s, a i • gY i.val,
    Submodule.sum_mem W (fun i _ ↦ hAW (a i) (haA i) (gY i.val) (hgYW i.val)), fun x ↦ ?_⟩
  have hsum_apply : (∑ i : s, a i • gY i.val) x = ∑ i : s, a i x • gY i.val x := by
    simp
  rw [hsum_apply]
  have hsplit : f x - ∑ i : s, a i x • gY i.val x =
      (f x - ∑ i : s, ρ i (q x) • gY i.val x) +
        ∑ i : s, (ρ i (q x) - a i x) • gY i.val x := by
    simp only [sub_smul, Finset.sum_sub_distrib, sub_add_sub_cancel]
  rw [hsplit]
  have hrem : p (∑ i : s, (ρ i (q x) - a i x) • gY i.val x) ≤ ε / 2 := by
    calc
      p (∑ i : s, (ρ i (q x) - a i x) • gY i.val x)
          ≤ ∑ i : s, p ((ρ i (q x) - a i x) • gY i.val x) := seminorm_sum_le p _ _
      _ ≤ ∑ _i : s, (ε / 2) / ((Fintype.card s : ℝ) + 1) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [map_smul_eq_mul, Real.norm_eq_abs, abs_sub_comm]
          have h₁ : |a i x - ρ i (q x)| * p (gY i.val x) ≤
              ((ε / 2) / (((Fintype.card s : ℝ) + 1) * B i)) * B i :=
            mul_le_mul (ha_approx i x).le (hB_le i x) (apply_nonneg p _)
              (by have := hB_pos i; positivity)
          have hBi_ne : B i ≠ 0 := (hB_pos i).ne'
          have h₂ : ((ε / 2) / (((Fintype.card s : ℝ) + 1) * B i)) * B i =
              (ε / 2) / ((Fintype.card s : ℝ) + 1) := by
            field_simp [hBi_ne]
          exact h₁.trans_eq h₂
      _ = (Fintype.card s : ℝ) * ((ε / 2) / ((Fintype.card s : ℝ) + 1)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ε / 2 := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
  calc
    p ((f x - ∑ i : s, ρ i (q x) • gY i.val x) + ∑ i : s, (ρ i (q x) - a i x) • gY i.val x)
        ≤ p (f x - ∑ i : s, ρ i (q x) • gY i.val x) +
            p (∑ i : s, (ρ i (q x) - a i x) • gY i.val x) := map_add_le_add p _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le (hPOU_est x) hrem
    _ = ε := add_halves ε

/-- **Nachbin–Prolla Stone–Weierstrass theorem for real modules** (generating-set form): on
compact `X`, if `V` is a polynormable `ℝ`-vector space and `W : Submodule ℝ C(X, V)` is invariant
under `S : Set C(X, ℝ)`, then `f ∈ closure W` iff `f` is localizable by `W` under `S`. -/
theorem mem_closure_iff_isLocalizableBy_of_isSubalgebraModule
    {S : Set C(X, ℝ)} {W : Submodule ℝ C(X, V)}
    (hSW : IsSubalgebraModule S (W : Set C(X, V))) (f : C(X, V)) :
    f ∈ closure (W : Set C(X, V)) ↔ IsLocalizableBy S (W : Set C(X, V)) f := by
  refine ⟨fun hf p hp ε hε x ↦ ?_, fun hf ↦
    mem_closure_of_isLocalizableBy_subalgebra
      (isSubalgebraModule_adjoin_iff.mpr hSW) (isLocalizableBy_adjoin_iff.mpr hf)⟩
  obtain ⟨g, hgW, hg⟩ := (mem_closure_iff_seminorm.mp hf) p hp ε hε
  exact ⟨g, hgW, fun y _ ↦ hg y⟩

/-- **Nachbin–Prolla Stone–Weierstrass theorem for real modules** (unital `Subalgebra` form). -/
theorem mem_closure_iff_isLocalizableBy {A : Subalgebra ℝ C(X, ℝ)} {W : Submodule ℝ C(X, V)}
    (hAW : IsSubalgebraModule (A : Set C(X, ℝ)) (W : Set C(X, V))) (f : C(X, V)) :
    f ∈ closure (W : Set C(X, V)) ↔ IsLocalizableBy (A : Set C(X, ℝ)) (W : Set C(X, V)) f :=
  mem_closure_iff_isLocalizableBy_of_isSubalgebraModule hAW f

/-- **Nachbin–Prolla Stone–Weierstrass theorem for real modules** (`NonUnitalSubalgebra` form). -/
theorem mem_closure_iff_isLocalizableBy_nonUnital {A : NonUnitalSubalgebra ℝ C(X, ℝ)}
    {W : Submodule ℝ C(X, V)}
    (hAW : IsSubalgebraModule (A : Set C(X, ℝ)) (W : Set C(X, V))) (f : C(X, V)) :
    f ∈ closure (W : Set C(X, V)) ↔ IsLocalizableBy (A : Set C(X, ℝ)) (W : Set C(X, V)) f :=
  mem_closure_iff_isLocalizableBy_of_isSubalgebraModule hAW f

/-- Whole-space density criterion for an `S`-invariant `W : Submodule ℝ C(X, V)` on compact `X`. -/
theorem topologicalClosure_eq_top_iff_forall_isLocalizableBy
    {S : Set C(X, ℝ)} {W : Submodule ℝ C(X, V)}
    (hSW : IsSubalgebraModule S (W : Set C(X, V))) :
    W.topologicalClosure = ⊤ ↔ ∀ f : C(X, V), IsLocalizableBy S (W : Set C(X, V)) f := by
  rw [Submodule.eq_top_iff']
  refine forall_congr' fun f ↦ ?_
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe,
    mem_closure_iff_isLocalizableBy_of_isSubalgebraModule hSW]

/-- On compact `X`, if `S : Set C(X, ℝ)` separates points and `W : Submodule ℝ C(X, V)` is an
`S`-module containing all constant maps into `V`, then `W` is dense in `C(X, V)`. -/
theorem topologicalClosure_eq_top_of_separatesPoints_of_const_mem
    {S : Set C(X, ℝ)} (hS : ((fun f : C(X, ℝ) ↦ (f : X → ℝ)) '' S).SeparatesPoints)
    {W : Submodule ℝ C(X, V)} (hSW : IsSubalgebraModule S (W : Set C(X, V)))
    (hconst : ∀ v : V, const X v ∈ W) :
    W.topologicalClosure = ⊤ :=
  (topologicalClosure_eq_top_iff_forall_isLocalizableBy hSW).mpr
    (isLocalizableBy_of_separatesPoints_of_const_mem hS hconst)

end RealModulePolynormable

section RealModuleNormed

variable {X V : Type*} [TopologicalSpace X] [CompactSpace X]
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- Normed-target Nachbin–Prolla Stone–Weierstrass theorem (generating-set form). -/
theorem mem_closure_iff_isNormLocalizableBy_of_isSubalgebraModule
    {S : Set C(X, ℝ)} {W : Submodule ℝ C(X, V)}
    (hSW : IsSubalgebraModule S (W : Set C(X, V))) (f : C(X, V)) :
    f ∈ closure (W : Set C(X, V)) ↔ IsNormLocalizableBy S (W : Set C(X, V)) f := by
  rw [mem_closure_iff_isLocalizableBy_of_isSubalgebraModule hSW,
    isLocalizableBy_iff_isNormLocalizableBy]

/-- Normed-target Nachbin–Prolla Stone–Weierstrass theorem (unital `Subalgebra` form). -/
theorem mem_closure_iff_isNormLocalizableBy {A : Subalgebra ℝ C(X, ℝ)} {W : Submodule ℝ C(X, V)}
    (hAW : IsSubalgebraModule (A : Set C(X, ℝ)) (W : Set C(X, V))) (f : C(X, V)) :
    f ∈ closure (W : Set C(X, V)) ↔
      IsNormLocalizableBy (A : Set C(X, ℝ)) (W : Set C(X, V)) f :=
  mem_closure_iff_isNormLocalizableBy_of_isSubalgebraModule hAW f

/-- Normed-target Nachbin–Prolla Stone–Weierstrass theorem (`NonUnitalSubalgebra` form). -/
theorem mem_closure_iff_isNormLocalizableBy_nonUnital
    {A : NonUnitalSubalgebra ℝ C(X, ℝ)} {W : Submodule ℝ C(X, V)}
    (hAW : IsSubalgebraModule (A : Set C(X, ℝ)) (W : Set C(X, V))) (f : C(X, V)) :
    f ∈ closure (W : Set C(X, V)) ↔
      IsNormLocalizableBy (A : Set C(X, ℝ)) (W : Set C(X, V)) f :=
  mem_closure_iff_isNormLocalizableBy_of_isSubalgebraModule hAW f

/-- Whole-space density criterion in `C(X, V)` for seminormed `ℝ`-vector spaces `V`. -/
theorem topologicalClosure_eq_top_iff_forall_isNormLocalizableBy
    {S : Set C(X, ℝ)} {W : Submodule ℝ C(X, V)}
    (hSW : IsSubalgebraModule S (W : Set C(X, V))) :
    W.topologicalClosure = ⊤ ↔ ∀ f : C(X, V), IsNormLocalizableBy S (W : Set C(X, V)) f := by
  simp only [topologicalClosure_eq_top_iff_forall_isLocalizableBy hSW,
    isLocalizableBy_iff_isNormLocalizableBy]

end RealModuleNormed

section ClassicalRecovery

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- Scalar point-separating module theorem: on compact `X`, if `S : Set C(X, ℝ)` separates points
and `W : Submodule ℝ C(X, ℝ)` is an `S`-module containing `1`, then `W` is dense in `C(X, ℝ)`. -/
theorem topologicalClosure_eq_top_of_separatesPoints_of_one_mem
    {S : Set C(X, ℝ)} (hS : ((fun f : C(X, ℝ) ↦ (f : X → ℝ)) '' S).SeparatesPoints)
    {W : Submodule ℝ C(X, ℝ)} (hSW : IsSubalgebraModule S (W : Set C(X, ℝ)))
    (hone : (1 : C(X, ℝ)) ∈ W) :
    W.topologicalClosure = ⊤ := by
  refine topologicalClosure_eq_top_of_separatesPoints_of_const_mem hS hSW fun r ↦ ?_
  have hr : const X r = r • (1 : C(X, ℝ)) := by ext x; simp
  exact hr ▸ W.smul_mem r hone

/-- Recovery of the classical real Stone–Weierstrass theorem directly as the `V = ℝ`, `W = A`
specialization of Prolla's Stone–Weierstrass theorem for modules. -/
theorem subalgebra_topologicalClosure_eq_top_of_separatesPoints_via_module
    (A : Subalgebra ℝ C(X, ℝ)) (hA : A.SeparatesPoints) :
    A.topologicalClosure = ⊤ := by
  ext f
  refine ⟨fun _ ↦ Algebra.mem_top, fun _ ↦ ?_⟩
  have hW := topologicalClosure_eq_top_of_separatesPoints_of_one_mem hA
    (W := A.toSubmodule) (isSubalgebraModule_self_subalgebra A) A.one_mem
  have hf : f ∈ A.toSubmodule.topologicalClosure := hW.symm ▸ Submodule.mem_top
  rw [← SetLike.mem_coe, Subalgebra.topologicalClosure_coe,
    ← Subalgebra.coe_toSubmodule, ← Submodule.topologicalClosure_coe, SetLike.mem_coe]
  exact hf

end ClassicalRecovery

/-! ### 5. Complex self-adjoint reduction and complex module Stone–Weierstrass -/

section RealPartSet

variable {X : Type*} [TopologicalSpace X]

/-- Pointwise real part of `a : C(X, ℂ)`, bundled in `C(X, ℝ)`. -/
def reContinuousMap (a : C(X, ℂ)) : C(X, ℝ) :=
  ⟨fun x ↦ (a x).re, Complex.continuous_re.comp a.continuous⟩

theorem reContinuousMap_def (a : C(X, ℂ)) :
    reContinuousMap a = ⟨fun x ↦ (a x).re, Complex.continuous_re.comp a.continuous⟩ := rfl

@[simp, grind =]
theorem reContinuousMap_apply (a : C(X, ℂ)) (x : X) : reContinuousMap a x = (a x).re := rfl

/-- Canonical inclusion of `b : C(X, ℝ)` into `C(X, ℂ)`. -/
def ofRealContinuousMap (b : C(X, ℝ)) : C(X, ℂ) :=
  ⟨fun x ↦ (b x : ℂ), Complex.continuous_ofReal.comp b.continuous⟩

theorem ofRealContinuousMap_def (b : C(X, ℝ)) :
    ofRealContinuousMap b = ⟨fun x ↦ (b x : ℂ), Complex.continuous_ofReal.comp b.continuous⟩ := rfl

@[simp, grind =]
theorem ofRealContinuousMap_apply (b : C(X, ℝ)) (x : X) :
    ofRealContinuousMap b x = (b x : ℂ) := rfl

@[simp]
theorem reContinuousMap_ofRealContinuousMap (b : C(X, ℝ)) :
    reContinuousMap (ofRealContinuousMap b) = b := by ext x; simp

/-- The family of pointwise real parts `Re(A) = reContinuousMap '' A ⊆ C(X, ℝ)`. -/
def realPartSet (A : Set C(X, ℂ)) : Set C(X, ℝ) := reContinuousMap '' A

theorem realPartSet_def (A : Set C(X, ℂ)) : realPartSet A = reContinuousMap '' A := rfl

@[simp, grind =]
theorem mem_realPartSet_iff {A : Set C(X, ℂ)} {b : C(X, ℝ)} :
    b ∈ realPartSet A ↔ ∃ a ∈ A, reContinuousMap a = b := Iff.rfl

/-- Polarization identity `ofReal(Re(a)) = (1 / 2 : ℝ) • (a + star a)` in `C(X, ℂ)`. -/
theorem ofReal_reContinuousMap_eq (a : C(X, ℂ)) :
    ofRealContinuousMap (reContinuousMap a) = (1 / 2 : ℝ) • (a + star a) := by
  ext x
  simp only [ofRealContinuousMap_apply, reContinuousMap_apply, smul_apply,
    add_apply, ContinuousMap.star_apply, RCLike.star_def, Complex.add_conj]
  rw [Complex.real_smul]; push_cast; ring

/-- In any conjugation-invariant `ℝ`-submodule (or subalgebra) `A` of `C(X, ℂ)`, every
`b ∈ realPartSet A` satisfies `ofRealContinuousMap b ∈ A`. -/
theorem ofRealContinuousMap_mem_of_mem_realPartSet {S : Type*}
    [SetLike S C(X, ℂ)] [AddSubmonoidClass S C(X, ℂ)] [SMulMemClass S ℝ C(X, ℂ)]
    {A : S} (hA : ∀ a ∈ A, star a ∈ A) {b : C(X, ℝ)}
    (hb : b ∈ realPartSet (A : Set C(X, ℂ))) :
    ofRealContinuousMap b ∈ A := by
  obtain ⟨a, haA, rfl⟩ := hb
  rw [ofReal_reContinuousMap_eq]
  exact SMulMemClass.smul_mem (1 / 2 : ℝ) (add_mem haA (hA a haA))

/-- For a conjugation-invariant `A : NonUnitalSubalgebra ℝ C(X, ℂ)`, `realPartSet A` forms a
`NonUnitalSubalgebra ℝ C(X, ℝ)`. -/
def realPartNonUnitalSubalgebra (A : NonUnitalSubalgebra ℝ C(X, ℂ))
    (hA : ∀ a ∈ A, star a ∈ A) : NonUnitalSubalgebra ℝ C(X, ℝ) where
  carrier := realPartSet (A : Set C(X, ℂ))
  zero_mem' := ⟨0, A.zero_mem, by ext x; simp⟩
  add_mem' := by
    rintro _ _ ⟨a₁, ha₁, rfl⟩ ⟨a₂, ha₂, rfl⟩
    exact ⟨a₁ + a₂, A.add_mem ha₁ ha₂, by ext x; simp⟩
  smul_mem' := by
    rintro r _ ⟨a, ha, rfl⟩
    exact ⟨r • a, SMulMemClass.smul_mem r ha, by ext x; simp⟩
  mul_mem' := by
    intro b₁ b₂ hb₁ hb₂
    refine ⟨ofRealContinuousMap b₁ * ofRealContinuousMap b₂,
      A.mul_mem (ofRealContinuousMap_mem_of_mem_realPartSet hA hb₁)
        (ofRealContinuousMap_mem_of_mem_realPartSet hA hb₂), ?_⟩
    ext x; simp

@[simp]
theorem coe_realPartNonUnitalSubalgebra (A : NonUnitalSubalgebra ℝ C(X, ℂ))
    (hA : ∀ a ∈ A, star a ∈ A) :
    (realPartNonUnitalSubalgebra A hA : Set C(X, ℝ)) = realPartSet (A : Set C(X, ℂ)) := rfl

/-- For a conjugation-invariant `A : Subalgebra ℝ C(X, ℂ)`, `realPartSet A` forms a unital
`Subalgebra ℝ C(X, ℝ)`. -/
def realPartSubalgebra (A : Subalgebra ℝ C(X, ℂ))
    (hA : ∀ a ∈ A, star a ∈ A) : Subalgebra ℝ C(X, ℝ) where
  carrier := realPartSet (A : Set C(X, ℂ))
  algebraMap_mem' r := ⟨algebraMap ℝ C(X, ℂ) r, A.algebraMap_mem r, by ext x; simp⟩
  add_mem' := by
    rintro _ _ ⟨a₁, ha₁, rfl⟩ ⟨a₂, ha₂, rfl⟩
    exact ⟨a₁ + a₂, A.add_mem ha₁ ha₂, by ext x; simp⟩
  mul_mem' := by
    intro b₁ b₂ hb₁ hb₂
    refine ⟨ofRealContinuousMap b₁ * ofRealContinuousMap b₂,
      A.mul_mem (ofRealContinuousMap_mem_of_mem_realPartSet hA hb₁)
        (ofRealContinuousMap_mem_of_mem_realPartSet hA hb₂), ?_⟩
    ext x; simp

@[simp]
theorem coe_realPartSubalgebra (A : Subalgebra ℝ C(X, ℂ)) (hA : ∀ a ∈ A, star a ∈ A) :
    (realPartSubalgebra A hA : Set C(X, ℝ)) = realPartSet (A : Set C(X, ℂ)) := rfl

/-- For any `ℂ`-scalar-closed family `A`, equivalence modulo `realPartSet A` coincides with
equivalence modulo `A`. -/
theorem equivMod_realPartSet_iff {S : Type*} [SetLike S C(X, ℂ)] [SMulMemClass S ℂ C(X, ℂ)]
    {A : S} {x y : X} :
    EquivMod (realPartSet (A : Set C(X, ℂ))) x y ↔ EquivMod (A : Set C(X, ℂ)) x y := by
  constructor
  · intro h a ha
    have hre : (a x).re = (a y).re := h (reContinuousMap a) ⟨a, ha, rfl⟩
    have him_eq : reContinuousMap ((-Complex.I : ℂ) • a) x =
        reContinuousMap ((-Complex.I : ℂ) • a) y :=
      h (reContinuousMap ((-Complex.I : ℂ) • a))
        ⟨(-Complex.I : ℂ) • a, SMulMemClass.smul_mem (-Complex.I : ℂ) ha, rfl⟩
    exact Complex.ext hre (by simpa [reContinuousMap_apply] using him_eq)
  · rintro h _ ⟨a, ha, rfl⟩
    exact congrArg Complex.re (h a ha)

/-- Equivalence classes modulo `realPartSet A` and modulo `A` coincide for any `ℂ`-scalar-closed
family `A`. -/
theorem equivClassMod_realPartSet {S : Type*} [SetLike S C(X, ℂ)] [SMulMemClass S ℂ C(X, ℂ)]
    (A : S) (x : X) :
    equivClassMod (realPartSet (A : Set C(X, ℂ))) x = equivClassMod (A : Set C(X, ℂ)) x := by
  ext y; exact equivMod_realPartSet_iff

end RealPartSet

section ComplexModuleReduction

variable {X V : Type*} [TopologicalSpace X]
  [AddCommGroup V] [TopologicalSpace V] [Module ℂ V] [ContinuousSMul ℂ V] [ContinuousSMul ℝ V]

/-- **Real-subspace sufficiency**: if `A` is a conjugation-invariant `ℝ`-submodule of `C(X, ℂ)` and
`W ⊆ C(X, V)` is invariant under `A`, then `W` is invariant under `realPartSet A`. -/
theorem IsSubalgebraModule.realPartSet_of_star_mem {S : Type*}
    [SetLike S C(X, ℂ)] [AddSubmonoidClass S C(X, ℂ)] [SMulMemClass S ℝ C(X, ℂ)]
    {A : S} (hA : ∀ a ∈ A, star a ∈ A) {W : Set C(X, V)}
    (hAW : IsSubalgebraModule (A : Set C(X, ℂ)) W) :
    IsSubalgebraModule (realPartSet (A : Set C(X, ℂ))) W := by
  intro b hb g hg
  have hsmul : b • g = ofRealContinuousMap b • g := by ext x; rfl
  rw [hsmul]
  exact hAW (ofRealContinuousMap b) (ofRealContinuousMap_mem_of_mem_realPartSet hA hb) g hg

/-- Complex-subspace module equivalence for any conjugation-invariant `ℂ`-submodule `A` and
`W : Submodule ℂ C(X, V)`. -/
theorem isSubalgebraModule_iff_realPartSet_of_star_mem [IsTopologicalAddGroup V] {S : Type*}
    [SetLike S C(X, ℂ)] [AddSubmonoidClass S C(X, ℂ)] [SMulMemClass S ℂ C(X, ℂ)]
    {A : S} (hA : ∀ a ∈ A, star a ∈ A) {W : Submodule ℂ C(X, V)} :
    IsSubalgebraModule (A : Set C(X, ℂ)) (W : Set C(X, V)) ↔
      IsSubalgebraModule (realPartSet (A : Set C(X, ℂ))) (W : Set C(X, V)) := by
  refine ⟨?_, fun hBW a ha g hg ↦ ?_⟩
  · have : SMulMemClass S ℝ C(X, ℂ) :=
      ⟨fun r _ ha ↦ by simpa only [Complex.coe_smul] using SMulMemClass.smul_mem (r : ℂ) ha⟩
    exact IsSubalgebraModule.realPartSet_of_star_mem hA
  · let u : C(X, ℝ) := reContinuousMap a
    let v : C(X, ℝ) := reContinuousMap ((-Complex.I : ℂ) • a)
    have hu : u ∈ realPartSet (A : Set C(X, ℂ)) := ⟨a, ha, rfl⟩
    have hv : v ∈ realPartSet (A : Set C(X, ℂ)) :=
      ⟨(-Complex.I : ℂ) • a, SMulMemClass.smul_mem (-Complex.I : ℂ) ha, rfl⟩
    have hdecomp : a • g = u • g + (Complex.I : ℂ) • (v • g) := by
      ext x
      have hax : a x = (u x : ℂ) + Complex.I * (v x : ℂ) := by
        have him : (v x : ℂ) = (a x).im := by simp [v]
        have hre : (u x : ℂ) = (a x).re := rfl
        rw [hre, him]
        exact (Complex.re_add_im (a x)).symm.trans (by ring)
      calc
        (a • g) x = ((u x : ℂ) + Complex.I * (v x : ℂ)) • g x := by rw [← hax]; rfl
        _ = (u x : ℝ) • g x + Complex.I • ((v x : ℝ) • g x) := by rw [add_smul, mul_smul]; rfl
        _ = (u • g + (Complex.I : ℂ) • (v • g)) x := rfl
    rw [hdecomp]
    exact W.add_mem (hBW u hu g hg) (W.smul_mem Complex.I (hBW v hv g hg))

/-- For `A : StarSubalgebra ℂ C(X, ℂ)` and `W : Submodule ℂ C(X, V)`, `W` is an `A`-module iff `W`
is a `realPartSet A`-module. -/
theorem isSubalgebraModule_iff_realPartSet [IsTopologicalAddGroup V]
    (A : StarSubalgebra ℂ C(X, ℂ)) (W : Submodule ℂ C(X, V)) :
    IsSubalgebraModule (A : Set C(X, ℂ)) (W : Set C(X, V)) ↔
      IsSubalgebraModule (realPartSet (A : Set C(X, ℂ))) (W : Set C(X, V)) :=
  isSubalgebraModule_iff_realPartSet_of_star_mem (fun _ ha ↦ star_mem ha)

/-- Non-unital star-subalgebra counterpart of `isSubalgebraModule_iff_realPartSet`. -/
theorem isSubalgebraModule_nonUnitalStarSubalgebra_iff_realPartSet [IsTopologicalAddGroup V]
    (A : NonUnitalStarSubalgebra ℂ C(X, ℂ)) (W : Submodule ℂ C(X, V)) :
    IsSubalgebraModule (A : Set C(X, ℂ)) (W : Set C(X, V)) ↔
      IsSubalgebraModule (realPartSet (A : Set C(X, ℂ))) (W : Set C(X, V)) :=
  isSubalgebraModule_iff_realPartSet_of_star_mem (fun _ ha ↦ star_mem ha)

end ComplexModuleReduction

section ComplexModulePolynormable

/-- Every polynormable `ℂ`-vector space is also polynormable as an `ℝ`-vector space. -/
theorem polynormableSpace_real_of_complex {V : Type*} [AddCommGroup V] [TopologicalSpace V]
    [Module ℂ V] [PolynormableSpace ℂ V] : PolynormableSpace ℝ V := by
  have : IsTopologicalAddGroup V := PolynormableSpace.isTopologicalAddGroup ℂ V
  let q : SeminormFamily ℝ V {p : Seminorm ℂ V // Continuous p} := fun p ↦ p.val.restrictScalars ℝ
  have hq : WithSeminorms q := by
    have hp := PolynormableSpace.withSeminorms ℂ V
    rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf] at hp ⊢
    exact hp
  exact hq.toPolynormableSpace

variable {X V : Type*} [TopologicalSpace X] [CompactSpace X]
  [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [Module ℂ V] [ContinuousSMul ℂ V] [PolynormableSpace ℝ V]

/-- **Complex self-adjoint module Stone–Weierstrass theorem** (self-adjoint `Subalgebra ℝ C(X, ℂ)`
acting on `Submodule ℝ C(X, V)`). -/
theorem mem_closure_iff_isLocalizableBy_realPartSet_of_star_mem
    {A : Subalgebra ℝ C(X, ℂ)} (hA : ∀ a ∈ A, star a ∈ A) {W : Submodule ℝ C(X, V)}
    (hAW : IsSubalgebraModule (A : Set C(X, ℂ)) (W : Set C(X, V))) (f : C(X, V)) :
    f ∈ closure (W : Set C(X, V)) ↔
      IsLocalizableBy (realPartSet (A : Set C(X, ℂ))) (W : Set C(X, V)) f :=
  mem_closure_iff_isLocalizableBy_of_isSubalgebraModule (hAW.realPartSet_of_star_mem hA) f

/-- **Complex self-adjoint module Stone–Weierstrass theorem** (self-adjoint
`NonUnitalSubalgebra ℝ C(X, ℂ)` acting on `Submodule ℝ C(X, V)`). -/
theorem mem_closure_iff_isLocalizableBy_realPartSet_nonUnital_of_star_mem
    {A : NonUnitalSubalgebra ℝ C(X, ℂ)} (hA : ∀ a ∈ A, star a ∈ A) {W : Submodule ℝ C(X, V)}
    (hAW : IsSubalgebraModule (A : Set C(X, ℂ)) (W : Set C(X, V))) (f : C(X, V)) :
    f ∈ closure (W : Set C(X, V)) ↔
      IsLocalizableBy (realPartSet (A : Set C(X, ℂ))) (W : Set C(X, V)) f :=
  mem_closure_iff_isLocalizableBy_of_isSubalgebraModule (hAW.realPartSet_of_star_mem hA) f

/-- **Complex module Stone–Weierstrass theorem** for `A : StarSubalgebra ℂ C(X, ℂ)` and
`W : Submodule ℂ C(X, V)` via `realPartSet A`. -/
theorem mem_closure_iff_isLocalizableBy_realPartSet
    {A : StarSubalgebra ℂ C(X, ℂ)} {W : Submodule ℂ C(X, V)}
    (hAW : IsSubalgebraModule (A : Set C(X, ℂ)) (W : Set C(X, V))) (f : C(X, V)) :
    f ∈ closure (W : Set C(X, V)) ↔
      IsLocalizableBy (realPartSet (A : Set C(X, ℂ))) (W : Set C(X, V)) f :=
  mem_closure_iff_isLocalizableBy_of_isSubalgebraModule (W := W.restrictScalars ℝ)
    ((isSubalgebraModule_iff_realPartSet A W).mp hAW) f

/-- **Complex module Stone–Weierstrass theorem** for `A : StarSubalgebra ℂ C(X, ℂ)` and
`W : Submodule ℂ C(X, V)` directly modulo `A`. -/
theorem mem_closure_iff_isLocalizableBy_starSubalgebra
    {A : StarSubalgebra ℂ C(X, ℂ)} {W : Submodule ℂ C(X, V)}
    (hAW : IsSubalgebraModule (A : Set C(X, ℂ)) (W : Set C(X, V))) (f : C(X, V)) :
    f ∈ closure (W : Set C(X, V)) ↔ IsLocalizableBy (A : Set C(X, ℂ)) (W : Set C(X, V)) f := by
  rw [mem_closure_iff_isLocalizableBy_realPartSet hAW,
    isLocalizableBy_congr_equivClassMod (equivClassMod_realPartSet A)]

end ComplexModulePolynormable

section ComplexModuleNormed

variable {X V : Type*} [TopologicalSpace X] [CompactSpace X]
  [SeminormedAddCommGroup V] [NormedSpace ℂ V]

/-- Normed-target complex module Stone–Weierstrass theorem for a self-adjoint
`Subalgebra ℝ C(X, ℂ)` acting on `Submodule ℝ C(X, V)`. -/
theorem mem_closure_iff_isNormLocalizableBy_realPartSet_of_star_mem
    {A : Subalgebra ℝ C(X, ℂ)} (hA : ∀ a ∈ A, star a ∈ A) {W : Submodule ℝ C(X, V)}
    (hAW : IsSubalgebraModule (A : Set C(X, ℂ)) (W : Set C(X, V))) (f : C(X, V)) :
    f ∈ closure (W : Set C(X, V)) ↔
      IsNormLocalizableBy (realPartSet (A : Set C(X, ℂ))) (W : Set C(X, V)) f := by
  rw [mem_closure_iff_isLocalizableBy_realPartSet_of_star_mem hA hAW,
    isLocalizableBy_iff_isNormLocalizableBy]

/-- Normed-target complex module Stone–Weierstrass theorem for a self-adjoint
`NonUnitalSubalgebra ℝ C(X, ℂ)` acting on `Submodule ℝ C(X, V)`. -/
theorem mem_closure_iff_isNormLocalizableBy_realPartSet_nonUnital_of_star_mem
    {A : NonUnitalSubalgebra ℝ C(X, ℂ)} (hA : ∀ a ∈ A, star a ∈ A) {W : Submodule ℝ C(X, V)}
    (hAW : IsSubalgebraModule (A : Set C(X, ℂ)) (W : Set C(X, V))) (f : C(X, V)) :
    f ∈ closure (W : Set C(X, V)) ↔
      IsNormLocalizableBy (realPartSet (A : Set C(X, ℂ))) (W : Set C(X, V)) f := by
  rw [mem_closure_iff_isLocalizableBy_realPartSet_nonUnital_of_star_mem hA hAW,
    isLocalizableBy_iff_isNormLocalizableBy]

/-- Normed-target complex module Stone–Weierstrass theorem for `A : StarSubalgebra ℂ C(X, ℂ)` and
`W : Submodule ℂ C(X, V)` via `realPartSet A`. -/
theorem mem_closure_iff_isNormLocalizableBy_realPartSet
    {A : StarSubalgebra ℂ C(X, ℂ)} {W : Submodule ℂ C(X, V)}
    (hAW : IsSubalgebraModule (A : Set C(X, ℂ)) (W : Set C(X, V))) (f : C(X, V)) :
    f ∈ closure (W : Set C(X, V)) ↔
      IsNormLocalizableBy (realPartSet (A : Set C(X, ℂ))) (W : Set C(X, V)) f := by
  rw [mem_closure_iff_isLocalizableBy_realPartSet hAW, isLocalizableBy_iff_isNormLocalizableBy]

/-- Normed-target complex module Stone–Weierstrass theorem directly modulo
`A : StarSubalgebra ℂ C(X, ℂ)`. -/
theorem mem_closure_iff_isNormLocalizableBy_starSubalgebra
    {A : StarSubalgebra ℂ C(X, ℂ)} {W : Submodule ℂ C(X, V)}
    (hAW : IsSubalgebraModule (A : Set C(X, ℂ)) (W : Set C(X, V))) (f : C(X, V)) :
    f ∈ closure (W : Set C(X, V)) ↔ IsNormLocalizableBy (A : Set C(X, ℂ)) (W : Set C(X, V)) f := by
  rw [mem_closure_iff_isLocalizableBy_starSubalgebra hAW, isLocalizableBy_iff_isNormLocalizableBy]

end ComplexModuleNormed

/-! ### 6. Positive non-injective witness and non-self-adjoint sharpness witness on `[0, 1]` -/

section Witnesses

/-- Midpoint reflection `t ↦ 1 - t` on `Set.Icc (0 : ℝ) 1` as a bundled continuous map. -/
def unitIntervalReflect : C(Set.Icc (0 : ℝ) 1, Set.Icc (0 : ℝ) 1) where
  toFun t := ⟨1 - t.val, ⟨by linarith [t.property.2], by linarith [t.property.1]⟩⟩
  continuous_toFun := (continuous_const.sub continuous_subtypeVal).subtype_mk _

@[simp, grind =]
theorem coe_unitIntervalReflect_apply (t : Set.Icc (0 : ℝ) 1) :
    (unitIntervalReflect t : ℝ) = 1 - t.val := rfl

/-- The non-injective symmetric quadratic map `t ↦ (t - 1 / 2) ^ 2` on `[0, 1]`. -/
def unitIntervalSymmQuad : C(Set.Icc (0 : ℝ) 1, ℝ) where
  toFun t := (t.val - 1 / 2) ^ 2
  continuous_toFun := (continuous_subtypeVal.sub continuous_const).pow 2

@[simp, grind =]
theorem unitIntervalSymmQuad_apply (t : Set.Icc (0 : ℝ) 1) :
    unitIntervalSymmQuad t = (t.val - 1 / 2) ^ 2 := rfl

/-- The unital `ℝ`-subalgebra of `C([0, 1], ℝ)` generated by `t ↦ (t - 1 / 2) ^ 2`. -/
def unitIntervalSymmetricSubalgebra : Subalgebra ℝ C(Set.Icc (0 : ℝ) 1, ℝ) :=
  Algebra.adjoin ℝ {unitIntervalSymmQuad}

/-- `unitIntervalSymmetricSubalgebra` does not separate the endpoints `0` and `1` of `[0, 1]`. -/
theorem not_separatesPoints_unitIntervalSymmetricSubalgebra :
    ¬ unitIntervalSymmetricSubalgebra.SeparatesPoints := by
  intro hsep
  let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  let x₁ : Set.Icc (0 : ℝ) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩⟩
  have hne : x₀ ≠ x₁ := fun h ↦ by have : (0 : ℝ) = 1 := congrArg Subtype.val h; norm_num at this
  have heq : EquivMod (unitIntervalSymmetricSubalgebra : Set C(Set.Icc (0 : ℝ) 1, ℝ)) x₀ x₁ := by
    rw [unitIntervalSymmetricSubalgebra, equivMod_adjoin_iff]
    intro f hf; rw [Set.mem_singleton_iff.mp hf]; simp [x₀, x₁]; norm_num
  obtain ⟨_, ⟨f, hfA, rfl⟩, hne_val⟩ := hsep hne
  exact hne_val (heq f hfA)

/-- Two points `s, t ∈ [0, 1]` are equivalent modulo `unitIntervalSymmetricSubalgebra` iff
`s = t` or `s + t = 1`. -/
theorem equivMod_unitIntervalSymmetricSubalgebra_iff (s t : Set.Icc (0 : ℝ) 1) :
    EquivMod (unitIntervalSymmetricSubalgebra : Set C(Set.Icc (0 : ℝ) 1, ℝ)) s t ↔
      (s.val = t.val ∨ s.val + t.val = 1) := by
  rw [unitIntervalSymmetricSubalgebra, equivMod_adjoin_iff, equivMod_iff]
  simp only [Set.mem_singleton_iff, forall_eq, unitIntervalSymmQuad_apply,
    sq_eq_sq_iff_eq_or_eq_neg]
  constructor <;> (rintro (h | h) <;> [left; right] <;> linarith)

/-- Positive non-injective witness for Prolla's theorem: the uniform closure of
`unitIntervalSymmetricSubalgebra` in `C([0, 1], ℝ)` consists precisely of those continuous
functions satisfying `f (1 - t) = f t` for all `t ∈ [0, 1]`. -/
theorem mem_closure_unitIntervalSymmetricSubalgebra_iff (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    f ∈ closure (unitIntervalSymmetricSubalgebra : Set C(Set.Icc (0 : ℝ) 1, ℝ)) ↔
      ∀ t : Set.Icc (0 : ℝ) 1, f (unitIntervalReflect t) = f t := by
  have hmod : IsSubalgebraModule
      (unitIntervalSymmetricSubalgebra : Set C(Set.Icc (0 : ℝ) 1, ℝ))
      (unitIntervalSymmetricSubalgebra.toSubmodule : Set C(Set.Icc (0 : ℝ) 1, ℝ)) :=
    isSubalgebraModule_self_subalgebra unitIntervalSymmetricSubalgebra
  change f ∈ closure (unitIntervalSymmetricSubalgebra.toSubmodule : Set C(Set.Icc (0 : ℝ) 1, ℝ)) ↔ _
  rw [mem_closure_iff_isNormLocalizableBy hmod]
  constructor
  · intro hloc t
    by_contra hne
    have hpos : 0 < |f (unitIntervalReflect t) - f t| := abs_sub_pos.mpr hne
    obtain ⟨g, hgA, hg⟩ := hloc (|f (unitIntervalReflect t) - f t| / 2) (half_pos hpos) t
    have hr_mem : unitIntervalReflect t ∈ equivClassMod
        (unitIntervalSymmetricSubalgebra : Set C(Set.Icc (0 : ℝ) 1, ℝ)) t := by
      rw [mem_equivClassMod_iff, equivMod_unitIntervalSymmetricSubalgebra_iff]; right; simp
    have hgt : g (unitIntervalReflect t) = g t := hr_mem g hgA
    have h₁ : |f t - g t| < |f (unitIntervalReflect t) - f t| / 2 := by
      simpa only [Real.norm_eq_abs] using hg t (self_mem_equivClassMod _ t)
    have h₂ : |f (unitIntervalReflect t) - g (unitIntervalReflect t)| <
        |f (unitIntervalReflect t) - f t| / 2 := by
      simpa only [Real.norm_eq_abs] using hg (unitIntervalReflect t) hr_mem
    have htri : |f (unitIntervalReflect t) - f t| ≤
        |f (unitIntervalReflect t) - g (unitIntervalReflect t)| + |f t - g t| := by
      rw [hgt, abs_sub_comm (f t) (g t)]
      exact abs_sub_le (f (unitIntervalReflect t)) (g t) (f t)
    linarith
  · intro hsym ε hε x
    refine ⟨algebraMap ℝ C(Set.Icc (0 : ℝ) 1, ℝ) (f x),
      unitIntervalSymmetricSubalgebra.algebraMap_mem (f x), fun y hy ↦ ?_⟩
    rw [mem_equivClassMod_iff, equivMod_unitIntervalSymmetricSubalgebra_iff] at hy
    have hfy : f y = f x := by
      rcases hy with heq | hsum
      · exact congrArg f (Subtype.ext heq)
      · have hyr : y = unitIntervalReflect x := Subtype.ext (by simp; linarith)
        rw [hyr, hsym x]
    simp [hfy, hε]

/-- Boundary-exponential generator `t ↦ exp (2 * π * I * t)` on `[0, 1]`. -/
def unitIntervalExpMap : C(Set.Icc (0 : ℝ) 1, ℂ) where
  toFun t := Complex.exp (2 * Real.pi * Complex.I * t.val)
  continuous_toFun := Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp continuous_subtypeVal))

@[simp, grind =]
theorem unitIntervalExpMap_apply (t : Set.Icc (0 : ℝ) 1) :
    unitIntervalExpMap t = Complex.exp (2 * Real.pi * Complex.I * t.val) := rfl

/-- The non-self-adjoint unital `ℂ`-subalgebra of `C([0, 1], ℂ)` generated by
`t ↦ exp (2 * π * I * t)`. -/
def unitIntervalDiscExpSubalgebra : Subalgebra ℂ C(Set.Icc (0 : ℝ) 1, ℂ) :=
  Algebra.adjoin ℂ {unitIntervalExpMap}

/-- Discrete root-of-unity orthogonality bound: every `g ∈ unitIntervalDiscExpSubalgebra` has
uniform distance at least `1` from `star unitIntervalExpMap`. -/
theorem one_le_norm_star_unitIntervalExpMap_sub {g : C(Set.Icc (0 : ℝ) 1, ℂ)}
    (hg : g ∈ unitIntervalDiscExpSubalgebra) :
    1 ≤ ‖star unitIntervalExpMap - g‖ := by
  have hex_poly : ∃ P : ℂ[X], g = Polynomial.aeval unitIntervalExpMap P := by
    induction hg using Algebra.adjoin_induction with
    | mem f hf => exact ⟨Polynomial.X, by simp [Set.mem_singleton_iff.mp hf]⟩
    | algebraMap c => exact ⟨Polynomial.C c, by simp⟩
    | add _ _ _ _ h₁ h₂ =>
      obtain ⟨P₁, rfl⟩ := h₁; obtain ⟨P₂, rfl⟩ := h₂; exact ⟨P₁ + P₂, by simp⟩
    | mul _ _ _ _ h₁ h₂ =>
      obtain ⟨P₁, rfl⟩ := h₁; obtain ⟨P₂, rfl⟩ := h₂; exact ⟨P₁ * P₂, by simp⟩
  obtain ⟨P, rfl⟩ := hex_poly
  let N : ℕ := P.natDegree + 2
  have hN_pos : 0 < N := by omega
  have hN_pos_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let tk : ℕ → Set.Icc (0 : ℝ) 1 := fun k ↦
    if hk : k < N then
      ⟨(k : ℝ) / N, ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hk.le) hN_pos_real.le⟩⟩
    else ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  have htk_val : ∀ k ∈ Finset.range N, (tk k : ℝ) = (k : ℝ) / N :=
    fun k hk ↦ by simp [tk, Finset.mem_range.mp hk]
  have hmono_zero : ∀ m ∈ Finset.range (P.natDegree + 1),
      ∑ k ∈ Finset.range N, (unitIntervalExpMap (tk k)) ^ m * unitIntervalExpMap (tk k) = 0 := by
    intro m hm
    have hm_lt : m + 1 < N := by have := Finset.mem_range.mp hm; omega
    let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((m + 1 : ℕ) : ℝ) / N))
    have hterm : ∀ k ∈ Finset.range N,
        (unitIntervalExpMap (tk k)) ^ m * unitIntervalExpMap (tk k) = z ^ k := by
      intro k hk
      rw [← pow_succ, unitIntervalExpMap_apply, htk_val k hk]
      simp only [z, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
    rw [Finset.sum_congr rfl hterm]
    have hzN : z ^ N = 1 := by
      have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
      rw [← Complex.exp_natCast_mul]
      have hexp : (N : ℂ) * (2 * ↑Real.pi * Complex.I * (↑(m + 1) / ↑N)) =
          ((m + 1 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by field_simp [hN_ne]
      exact hexp ▸ Complex.exp_nat_mul_two_pi_mul_I (m + 1)
    have hz_ne_one : z ≠ 1 := by
      intro hz1
      rw [Complex.exp_eq_one_iff] at hz1
      obtain ⟨n, hn⟩ := hz1
      have h2pi_ne : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hrat : ((((m + 1 : ℕ) : ℝ) / N : ℝ) : ℂ) = (n : ℂ) := by
        apply mul_right_cancel₀ h2pi_ne
        calc
          ((((m + 1 : ℕ) : ℝ) / N : ℝ) : ℂ) * (2 * Real.pi * Complex.I)
              = 2 * Real.pi * Complex.I * (((m + 1 : ℕ) : ℝ) / N) := by push_cast; ring
          _ = n * (2 * Real.pi * Complex.I) := hn
      have hreal : ((m + 1 : ℕ) : ℝ) / N = (n : ℝ) := Complex.ofReal_inj.mp (by simpa using hrat)
      have hmul : ((m + 1 : ℕ) : ℝ) = (n : ℝ) * N := (div_eq_iff hN_pos_real.ne').mp hreal
      have hint : ((m + 1 : ℕ) : ℤ) = n * (N : ℤ) := by exact_mod_cast hmul
      have hm_lt_int : ((m + 1 : ℕ) : ℤ) < (N : ℤ) := by exact_mod_cast hm_lt
      rcases le_or_gt n 0 with hn_le | hn_gt
      · have : n * (N : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn_le (by positivity)
        omega
      · have : (N : ℤ) ≤ n * (N : ℤ) := le_mul_of_one_le_left (by positivity) hn_gt
        omega
    have hgeom := geom_sum_mul z N
    rw [hzN, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hz_ne_one)
  have hpoly_zero : ∑ k ∈ Finset.range N,
      (Polynomial.aeval unitIntervalExpMap P) (tk k) * unitIntervalExpMap (tk k) = 0 := by
    have hP_eval : ∀ x : Set.Icc (0 : ℝ) 1,
        (Polynomial.aeval unitIntervalExpMap P) x =
          ∑ m ∈ Finset.range (P.natDegree + 1), P.coeff m * (unitIntervalExpMap x) ^ m := by
      intro x
      conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
      simp [map_sum]
    simp_rw [hP_eval, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hpull : ∑ k ∈ Finset.range N,
        P.coeff m * unitIntervalExpMap (tk k) ^ m * unitIntervalExpMap (tk k) =
        P.coeff m * ∑ k ∈ Finset.range N,
          unitIntervalExpMap (tk k) ^ m * unitIntervalExpMap (tk k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
    rw [hpull, hmono_zero m hm, mul_zero]
  have hnorm_exp : ∀ x : Set.Icc (0 : ℝ) 1, ‖unitIntervalExpMap x‖ = 1 := by
    intro x
    have hexp : (2 : ℂ) * Real.pi * Complex.I * x.val =
        ((2 * Real.pi * x.val : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [unitIntervalExpMap_apply, hexp]
    exact Complex.norm_exp_ofReal_mul_I _
  have hstar_sum : ∑ k ∈ Finset.range N,
      (star unitIntervalExpMap) (tk k) * unitIntervalExpMap (tk k) = (N : ℂ) := by
    have h1 : ∀ k ∈ Finset.range N,
        (star unitIntervalExpMap) (tk k) * unitIntervalExpMap (tk k) = 1 := fun k _ ↦ by
      rw [ContinuousMap.star_apply, RCLike.star_def, mul_comm, Complex.mul_conj', hnorm_exp]
      norm_num
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_one]
  have hN_le :
      (N : ℝ) ≤ (N : ℝ) * ‖star unitIntervalExpMap - Polynomial.aeval unitIntervalExpMap P‖ := by
    calc
      (N : ℝ) = ‖(N : ℂ) - 0‖ := by simp
      _ = ‖(∑ k ∈ Finset.range N, (star unitIntervalExpMap) (tk k) * unitIntervalExpMap (tk k)) -
            ∑ k ∈ Finset.range N,
              (Polynomial.aeval unitIntervalExpMap P) (tk k) * unitIntervalExpMap (tk k)‖ := by
          rw [hstar_sum, hpoly_zero]
      _ = ‖∑ k ∈ Finset.range N,
            ((star unitIntervalExpMap - Polynomial.aeval unitIntervalExpMap P) (tk k)) *
              unitIntervalExpMap (tk k)‖ := by
          rw [← Finset.sum_sub_distrib]
          exact congrArg norm (Finset.sum_congr rfl fun k _ ↦ by
            rw [sub_apply, sub_mul])
      _ ≤ ∑ k ∈ Finset.range N,
            ‖((star unitIntervalExpMap - Polynomial.aeval unitIntervalExpMap P) (tk k)) *
              unitIntervalExpMap (tk k)‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range N,
            ‖star unitIntervalExpMap - Polynomial.aeval unitIntervalExpMap P‖ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_mul, hnorm_exp (tk k), mul_one]
          exact ContinuousMap.norm_coe_le_norm _ (tk k)
      _ = (N : ℝ) * ‖star unitIntervalExpMap - Polynomial.aeval unitIntervalExpMap P‖ := by
          simp [Finset.sum_const, nsmul_eq_mul]
  exact le_of_mul_le_mul_left (by simpa only [mul_one] using hN_le) hN_pos_real

/-- `star unitIntervalExpMap` does not lie in the uniform closure of
`unitIntervalDiscExpSubalgebra`. -/
theorem star_unitIntervalExpMap_notMem_closure :
    star unitIntervalExpMap ∉
      closure (unitIntervalDiscExpSubalgebra : Set C(Set.Icc (0 : ℝ) 1, ℂ)) := by
  intro hmem
  obtain ⟨g, hgA, hdist⟩ := Metric.mem_closure_iff.mp hmem (1 / 2) (by norm_num)
  rw [dist_eq_norm] at hdist
  linarith [one_le_norm_star_unitIntervalExpMap_sub hgA]

/-- `unitIntervalDiscExpSubalgebra` is not closed under `star` (not self-adjoint). -/
theorem not_star_mem_unitIntervalDiscExpSubalgebra :
    star unitIntervalExpMap ∉ unitIntervalDiscExpSubalgebra :=
  fun hmem ↦ star_unitIntervalExpMap_notMem_closure (subset_closure hmem)

/-- Sharpness of self-adjointness in `isSubalgebraModule_iff_realPartSet`: although
`unitIntervalDiscExpSubalgebra` is a `ℂ`-submodule invariant under itself, it is *not* invariant
under `realPartSet unitIntervalDiscExpSubalgebra`. -/
theorem not_isSubalgebraModule_realPartSet_unitIntervalDiscExpSubalgebra :
    ¬ IsSubalgebraModule
        (realPartSet (unitIntervalDiscExpSubalgebra : Set C(Set.Icc (0 : ℝ) 1, ℂ)))
        (unitIntervalDiscExpSubalgebra : Set C(Set.Icc (0 : ℝ) 1, ℂ)) := by
  intro hmod
  have hre_mem : reContinuousMap unitIntervalExpMap ∈
      realPartSet (unitIntervalDiscExpSubalgebra : Set C(Set.Icc (0 : ℝ) 1, ℂ)) :=
    ⟨unitIntervalExpMap, Algebra.subset_adjoin (Set.mem_singleton _), rfl⟩
  have hprod : reContinuousMap unitIntervalExpMap • (1 : C(Set.Icc (0 : ℝ) 1, ℂ)) ∈
      unitIntervalDiscExpSubalgebra :=
    hmod _ hre_mem 1 unitIntervalDiscExpSubalgebra.one_mem
  have hprod_eq : reContinuousMap unitIntervalExpMap • (1 : C(Set.Icc (0 : ℝ) 1, ℂ)) =
      (1 / 2 : ℝ) • (unitIntervalExpMap + star unitIntervalExpMap) := by
    rw [← ofReal_reContinuousMap_eq]; ext x; simp [ContinuousMap.smul_apply']
  rw [hprod_eq] at hprod
  have h2_eq : (2 : ℂ) • ((1 / 2 : ℝ) • (unitIntervalExpMap + star unitIntervalExpMap)) =
      unitIntervalExpMap + star unitIntervalExpMap := by
    ext x
    simp only [smul_apply, add_apply, Complex.real_smul]
    push_cast; ring
  have hsum : unitIntervalExpMap + star unitIntervalExpMap ∈ unitIntervalDiscExpSubalgebra :=
    h2_eq ▸ unitIntervalDiscExpSubalgebra.toSubmodule.smul_mem (2 : ℂ) hprod
  have hstar_mem : star unitIntervalExpMap ∈ unitIntervalDiscExpSubalgebra := by
    simpa only [add_sub_cancel_left] using unitIntervalDiscExpSubalgebra.sub_mem hsum
      (Algebra.subset_adjoin (Set.mem_singleton unitIntervalExpMap))
  exact not_star_mem_unitIntervalDiscExpSubalgebra hstar_mem

/-- `star unitIntervalExpMap` is norm-localizable by `unitIntervalDiscExpSubalgebra` under
`realPartSet unitIntervalDiscExpSubalgebra`. -/
theorem isNormLocalizableBy_realPartSet_star_unitIntervalExpMap :
    IsNormLocalizableBy
      (realPartSet (unitIntervalDiscExpSubalgebra : Set C(Set.Icc (0 : ℝ) 1, ℂ)))
      (unitIntervalDiscExpSubalgebra : Set C(Set.Icc (0 : ℝ) 1, ℂ))
      (star unitIntervalExpMap) := by
  intro ε hε x
  refine ⟨algebraMap ℂ C(Set.Icc (0 : ℝ) 1, ℂ) (star (unitIntervalExpMap x)),
    unitIntervalDiscExpSubalgebra.algebraMap_mem _, fun y hy ↦ ?_⟩
  rw [equivClassMod_realPartSet unitIntervalDiscExpSubalgebra, mem_equivClassMod_iff] at hy
  have hyx : unitIntervalExpMap y = unitIntervalExpMap x :=
    hy unitIntervalExpMap (Algebra.subset_adjoin (Set.mem_singleton _))
  simp [hyx, hε]

/-- Sharpness of self-adjointness in the complex module Stone–Weierstrass theorem: there exist a
unital `ℂ`-subalgebra `A ⊆ C([0, 1], ℂ)` (viewed as `W = A.toSubmodule`) and `f ∈ C([0, 1], ℂ)`
that is norm-localizable by `W` under `realPartSet A` and under `A`, yet `f ∉ closure W`. -/
theorem exists_isNormLocalizableBy_realPartSet_and_notMem_closure :
    ∃ (A : Subalgebra ℂ C(Set.Icc (0 : ℝ) 1, ℂ)) (f : C(Set.Icc (0 : ℝ) 1, ℂ)),
      IsSubalgebraModule (A : Set C(Set.Icc (0 : ℝ) 1, ℂ))
        (A.toSubmodule : Set C(Set.Icc (0 : ℝ) 1, ℂ)) ∧
      IsNormLocalizableBy (realPartSet (A : Set C(Set.Icc (0 : ℝ) 1, ℂ)))
        (A.toSubmodule : Set C(Set.Icc (0 : ℝ) 1, ℂ)) f ∧
      IsNormLocalizableBy (A : Set C(Set.Icc (0 : ℝ) 1, ℂ))
        (A.toSubmodule : Set C(Set.Icc (0 : ℝ) 1, ℂ)) f ∧
      f ∉ closure (A.toSubmodule : Set C(Set.Icc (0 : ℝ) 1, ℂ)) := by
  refine ⟨unitIntervalDiscExpSubalgebra, star unitIntervalExpMap,
    isSubalgebraModule_self_subalgebra unitIntervalDiscExpSubalgebra,
    isNormLocalizableBy_realPartSet_star_unitIntervalExpMap, ?_,
    star_unitIntervalExpMap_notMem_closure⟩
  exact (isNormLocalizableBy_congr_equivClassMod
    (equivClassMod_realPartSet unitIntervalDiscExpSubalgebra)).mp
      isNormLocalizableBy_realPartSet_star_unitIntervalExpMap

end Witnesses

end ContinuousMap
