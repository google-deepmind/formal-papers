module

public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import PaperLib.GroupTheory.QuotientGroup.CentralQuotient
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.GroupTheory.Perm.FinThree.Basic

/-!
# Exactness, Perfectness, Nilpotent Generation, and Ambient-Commutator Sequences of Abelianization

This module develops the foundational kernel, image, right-exactness, perfectness, nilpotent
generation, and normal-subgroup five-term exactness theory of the group abelianization functor
`Abelianization`:

1. **Ambient-commutator subgroups and quotients**:
   For any subgroup `N ≤ G`, `Subgroup.ambientCommutator N := (⁅(⊤ : Subgroup G), N⁆).subgroupOf N`
   is normal in `N` and satisfies `_root_.commutator N ≤ N.ambientCommutator ≤
   (_root_.commutator G).subgroupOf N`, making `Subgroup.AmbientCommutatorQuotient N :=
   N ⧸ N.ambientCommutator` a commutative group equipped with canonical projection
   `Subgroup.ambientCommutatorMk` and universal lift `Subgroup.ambientCommutatorLift`.
2. **Surjectivity, kernel, image, and right-exactness of `Abelianization.map`**:
   Coset equality criteria for `Abelianization.of`, subgroup lattice preimage formula
   `(S.map of).comap of = S ⊔ commutator G`, kernel and image formulas for `Abelianization.map f`,
   necessary and sufficient conditions for surjectivity and injectivity of `Abelianization.map f`,
   and right-exactness `(map f).range = (map g).ker` when `f.range = g.ker` and `g` is surjective.
3. **Commutativity, perfectness, nilpotent generation, and concrete witnesses**:
   Injectivity and bijectivity characterizations of `Abelianization.of` via `IsMulCommutative G`,
   triviality characterizations via `Group.IsPerfect G`, triviality of solvable groups with trivial
   abelianization, P. Hall's nilpotent surjectivity and generation criteria for
   `[Group.IsNilpotent H]`, and concrete witnesses on `alternatingGroup (Fin 5)` and
   `Equiv.Perm (Fin 3)` (`Abelianization (Equiv.Perm (Fin 3)) ≃* ℤˣ`).
4. **Normal-subgroup exact sequence and Hopf's intersection-commutator kernel**:
   Identification `↥(map N.subtype).range ≃* N ⧸ (commutator G).subgroupOf N`, canonical
   surjections `Abelianization N ↠ N.AmbientCommutatorQuotient ↠ N ⧸ (commutator G).subgroupOf N`,
   exactness of `N.AmbientCommutatorQuotient →* Abelianization G →* Abelianization (G ⧸ N) → 1`
   for `N ◁ G`, and Hopf's kernel isomorphism `kerAmbientCommutatorQuotientMulEquiv`.

## Main declarations

- `Subgroup.ambientCommutator`, `Subgroup.commutator_le_ambientCommutator`,
  `Subgroup.ambientCommutator_le_commutator_subgroupOf`, `Subgroup.map_subtype_ambientCommutator`,
  `Subgroup.AmbientCommutatorQuotient`, `Subgroup.ambientCommutatorMk`,
  `Subgroup.ambientCommutatorLift`, `Subgroup.ambientCommutatorLiftEquiv`
- `Abelianization.of_surjective`, `Abelianization.of_eq_of_iff`,
  `Abelianization.of_eq_of_iff_mul_inv`, `Abelianization.comap_of_map`,
  `Abelianization.map_of_eq_top_iff`, `Abelianization.of_mem_ker_map_iff`,
  `Abelianization.comap_of_ker_map`, `Abelianization.range_map`,
  `Abelianization.map_surjective_iff`, `Abelianization.map_surjective`,
  `Abelianization.map_injective_iff`, `Abelianization.map_injective_iff_eq`,
  `Abelianization.range_map_le_ker_map`, `Abelianization.range_map_eq_ker_map`
- `Abelianization.of_injective_iff`, `Abelianization.of_bijective_iff`,
  `Abelianization.subsingleton_iff_isPerfect`, `Abelianization.subsingleton_iff_commutator_eq_top`,
  `Abelianization.nontrivial_iff_not_isPerfect`,
  `Abelianization.nontrivial_iff_commutator_ne_top`, `Abelianization.instSubsingletonOfIsPerfect`,
  `Abelianization.subsingleton_of_isSolvable`, `Abelianization.surjective_iff_map_surjective`,
  `Abelianization.closure_eq_top_iff_closure_image_of_eq_top`,
  `Abelianization.permFinThreeAbelianizationMulEquiv`
- `Abelianization.ker_of_comp_subtype`, `Abelianization.of_mem_ker_map_subtype_iff`,
  `Abelianization.rangeMapSubtypeMulEquiv`,
  `Abelianization.abelianizationToAmbientCommutatorQuotient`,
  `Abelianization.ambientCommutatorQuotientToModCommutator`,
  `Abelianization.ambientCommutatorQuotientToAbelianization`,
  `Abelianization.range_ambientCommutatorQuotientToAbelianization_eq_ker_map_mk'`,
  `Abelianization.kerAmbientCommutatorQuotientMulEquiv`
-/

@[expose] public section

open scoped commutatorElement

universe u v w

/-! ### Ambient-commutator subgroups and quotients -/

namespace Subgroup

section AmbientCommutator

variable {G : Type u} [Group G]

/-- For a subgroup `N ≤ G`, the ambient-commutator subgroup `N.ambientCommutator` of `N` in `G` is
`(⁅(⊤ : Subgroup G), N⁆).subgroupOf N`, representing `N ∩ [G, N]` as a subgroup of `N`. -/
def ambientCommutator (N : Subgroup G) : Subgroup N :=
  (⁅(⊤ : Subgroup G), N⁆).subgroupOf N

/-- Definitional unfolding of `Subgroup.ambientCommutator`. -/
theorem ambientCommutator_def (N : Subgroup G) :
    N.ambientCommutator = (⁅(⊤ : Subgroup G), N⁆).subgroupOf N :=
  rfl

/-- Membership criterion for `Subgroup.ambientCommutator`: `x : N` lies in `N.ambientCommutator`
if and only if `(x : G) ∈ ⁅(⊤ : Subgroup G), N⁆`. -/
@[simp, grind =]
theorem mem_ambientCommutator_iff {N : Subgroup G} {x : N} :
    x ∈ N.ambientCommutator ↔ (x : G) ∈ ⁅(⊤ : Subgroup G), N⁆ :=
  Iff.rfl

/-- For every subgroup `N ≤ G`, `N.ambientCommutator` is a normal subgroup of `N` because `N`
normalizes `⁅⊤, N⁆` inside `G`. -/
instance instNormalAmbientCommutator (N : Subgroup G) : N.ambientCommutator.Normal :=
  normal_subgroupOf_of_le_normalizer (normalizer_commutator_ge_right ⊤ N)

/-- The intrinsic commutator subgroup `_root_.commutator N` lies in `N.ambientCommutator`. -/
theorem commutator_le_ambientCommutator (N : Subgroup G) :
    _root_.commutator N ≤ N.ambientCommutator := by
  intro x hx
  rw [mem_ambientCommutator_iff]
  have hmem : (x : G) ∈ (_root_.commutator N).map N.subtype := mem_map_of_mem N.subtype hx
  rw [N.map_subtype_commutator] at hmem
  exact commutator_mono le_top le_rfl hmem

/-- For `N ≤ G`, `N.ambientCommutator ≤ (_root_.commutator G).subgroupOf N` (`N ∩ [G, G]`). -/
theorem ambientCommutator_le_commutator_subgroupOf (N : Subgroup G) :
    N.ambientCommutator ≤ (_root_.commutator G).subgroupOf N :=
  subgroupOf_mono N (commutator_mono le_rfl le_top)

/-- When `N ◁ G`, `⁅⊤, N⁆ ≤ N`, so pushing `N.ambientCommutator` forward along `N.subtype`
recovers `⁅(⊤ : Subgroup G), N⁆`. -/
@[simp]
theorem map_subtype_ambientCommutator (N : Subgroup G) [N.Normal] :
    N.ambientCommutator.map N.subtype = ⁅(⊤ : Subgroup G), N⁆ :=
  (subgroupOf_map_subtype ⁅(⊤ : Subgroup G), N⁆ N).trans
    (inf_eq_left.mpr (commutator_le_right ⊤ N))

/-- For `N ◁ G`, every ambient conjugation displacement `MulAut.conjNormal g n * n⁻¹` belongs to
`N.ambientCommutator`. -/
theorem conjNormal_mul_inv_mem_ambientCommutator (N : Subgroup G) [N.Normal] (g : G) (n : N) :
    MulAut.conjNormal g n * n⁻¹ ∈ N.ambientCommutator := by
  rw [mem_ambientCommutator_iff]
  have hval : ((MulAut.conjNormal g n * n⁻¹ : N) : G) = ⁅g, (n : G)⁆ := by
    simp [commutatorElement_def, mul_assoc]
  rw [hval]
  exact commutator_mem_commutator (mem_top g) n.property

/-- For `N ◁ G`, `N.ambientCommutator` is generated inside `N` by the conjugation displacements
`MulAut.conjNormal g n * n⁻¹` for `g : G` and `n : N`. -/
theorem ambientCommutator_eq_closure (N : Subgroup G) [N.Normal] :
    N.ambientCommutator =
      closure {x : N | ∃ (g : G) (n : N), MulAut.conjNormal g n * n⁻¹ = x} := by
  rw [← map_subtype_inj, N.map_subtype_ambientCommutator, MonoidHom.map_closure, commutator_def]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, mem_top, true_and]
  constructor
  · rintro ⟨g, y, hy, rfl⟩
    refine ⟨MulAut.conjNormal g ⟨y, hy⟩ * (⟨y, hy⟩ : N)⁻¹, ⟨g, ⟨y, hy⟩, rfl⟩, ?_⟩
    simp [commutatorElement_def, mul_assoc]
  · rintro ⟨z, ⟨g, n, rfl⟩, rfl⟩
    refine ⟨g, n, n.property, ?_⟩
    simp [commutatorElement_def, mul_assoc]

/-- For `N ◁ G` and any subgroup `K ≤ N`, `N.ambientCommutator ≤ K` if and only if every
conjugation displacement `MulAut.conjNormal g n * n⁻¹` lies in `K`. -/
theorem ambientCommutator_le_iff {N : Subgroup G} [N.Normal] {K : Subgroup N} :
    N.ambientCommutator ≤ K ↔ ∀ (g : G) (n : N), MulAut.conjNormal g n * n⁻¹ ∈ K := by
  rw [N.ambientCommutator_eq_closure, closure_le]
  constructor
  · exact fun h g n ↦ h ⟨g, n, rfl⟩
  · rintro h _ ⟨g, n, rfl⟩
    exact h g n

/-- For `N ◁ G` and any group homomorphism `f : N →* A`, `N.ambientCommutator ≤ f.ker` if and only
if `f` is invariant under ambient `G`-conjugation (`f (MulAut.conjNormal g n) = f n`). -/
theorem ambientCommutator_le_ker_iff (N : Subgroup G) [N.Normal] {A : Type v} [Group A]
    (f : N →* A) :
    N.ambientCommutator ≤ f.ker ↔ ∀ (g : G) (n : N), f (MulAut.conjNormal g n) = f n := by
  rw [N.ambientCommutator_le_iff]
  refine forall₂_congr fun g n ↦ ?_
  rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]

/-- Because `_root_.commutator N ≤ N.ambientCommutator`, the quotient `N ⧸ N.ambientCommutator`
always has commutative multiplication. -/
instance instIsMulCommutativeQuotientAmbientCommutator (N : Subgroup G) :
    IsMulCommutative (N ⧸ N.ambientCommutator) :=
  Normal.quotient_commutative_iff_commutator_le.mpr N.commutator_le_ambientCommutator

/-- Because `_root_.commutator N ≤ (_root_.commutator G).subgroupOf N`, the quotient
`N ⧸ (_root_.commutator G).subgroupOf N` always has commutative multiplication. -/
instance instIsMulCommutativeQuotientCommutatorSubgroupOf (N : Subgroup G) :
    IsMulCommutative (N ⧸ (_root_.commutator G).subgroupOf N) :=
  Normal.quotient_commutative_iff_commutator_le.mpr
    (N.commutator_le_ambientCommutator.trans N.ambientCommutator_le_commutator_subgroupOf)

/-- The ambient-commutator quotient `N.AmbientCommutatorQuotient := N ⧸ N.ambientCommutator` of a
subgroup `N ≤ G`, representing `N / (N ∩ [G, N])` as a commutative group. -/
def AmbientCommutatorQuotient (N : Subgroup G) : Type u :=
  N ⧸ N.ambientCommutator

open scoped IsMulCommutative in
/-- The ambient-commutator quotient `N.AmbientCommutatorQuotient` is a commutative group. -/
instance instCommGroupAmbientCommutatorQuotient (N : Subgroup G) :
    CommGroup N.AmbientCommutatorQuotient :=
  inferInstanceAs (CommGroup (N ⧸ N.ambientCommutator))

/-- The ambient-commutator quotient `N.AmbientCommutatorQuotient` is inhabited by `1`. -/
instance instInhabitedAmbientCommutatorQuotient (N : Subgroup G) :
    Inhabited N.AmbientCommutatorQuotient :=
  inferInstanceAs (Inhabited (N ⧸ N.ambientCommutator))

/-- The canonical quotient homomorphism `N →* N.AmbientCommutatorQuotient`. -/
def ambientCommutatorMk (N : Subgroup G) : N →* N.AmbientCommutatorQuotient where
  toFun := QuotientGroup.mk
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Definitional unfolding of `Subgroup.ambientCommutatorMk` as `QuotientGroup.mk'`. -/
theorem ambientCommutatorMk_def (N : Subgroup G) :
    N.ambientCommutatorMk = QuotientGroup.mk' N.ambientCommutator :=
  rfl

/-- Identifies raw quotient classes in `N.AmbientCommutatorQuotient` with
`N.ambientCommutatorMk`. -/
@[simp, grind =]
theorem quotientMk_eq_ambientCommutatorMk {N : Subgroup G} (x : N) :
    (Quot.mk _ x : N.AmbientCommutatorQuotient) = N.ambientCommutatorMk x :=
  rfl

/-- The canonical projection `Subgroup.ambientCommutatorMk N` is surjective. -/
theorem ambientCommutatorMk_surjective (N : Subgroup G) :
    Function.Surjective N.ambientCommutatorMk :=
  QuotientGroup.mk_surjective

/-- The kernel of `Subgroup.ambientCommutatorMk N` is `N.ambientCommutator`. -/
@[simp, grind =]
theorem ker_ambientCommutatorMk (N : Subgroup G) :
    N.ambientCommutatorMk.ker = N.ambientCommutator :=
  QuotientGroup.ker_mk' N.ambientCommutator

/-- An element `x : N` maps to `1` in `N.AmbientCommutatorQuotient` if and only if
`x ∈ N.ambientCommutator`. -/
@[simp, grind =]
theorem ambientCommutatorMk_eq_one_iff {N : Subgroup G} {x : N} :
    N.ambientCommutatorMk x = 1 ↔ x ∈ N.ambientCommutator := by
  rw [← MonoidHom.mem_ker, ker_ambientCommutatorMk]

/-- Two elements of `N` have equal images in `N.AmbientCommutatorQuotient` if and only if
`x⁻¹ * y ∈ N.ambientCommutator`. -/
theorem ambientCommutatorMk_eq_iff {N : Subgroup G} {x y : N} :
    N.ambientCommutatorMk x = N.ambientCommutatorMk y ↔ x⁻¹ * y ∈ N.ambientCommutator := by
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul, ambientCommutatorMk_eq_one_iff]

/-- For `N ◁ G`, `N.ambientCommutatorMk` is invariant under ambient conjugation by any `g : G`. -/
@[simp, grind =]
theorem ambientCommutatorMk_conjNormal (N : Subgroup G) [N.Normal] (g : G) (n : N) :
    N.ambientCommutatorMk (MulAut.conjNormal g n) = N.ambientCommutatorMk n := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, ambientCommutatorMk_eq_one_iff]
  exact N.conjNormal_mul_inv_mem_ambientCommutator g n

/-- Homomorphisms out of `N.AmbientCommutatorQuotient` are uniquely determined by their
precomposition with `N.ambientCommutatorMk`. -/
@[ext (iff := false)]
theorem AmbientCommutatorQuotient.hom_ext {N : Subgroup G} {M : Type v} [Monoid M]
    {φ ψ : N.AmbientCommutatorQuotient →* M}
    (h : φ.comp N.ambientCommutatorMk = ψ.comp N.ambientCommutatorMk) :
    φ = ψ :=
  MonoidHom.ext fun x ↦ QuotientGroup.induction_on x (DFunLike.congr_fun h)

/-- Two monoid homomorphisms out of `N.AmbientCommutatorQuotient` are equal if and only if their
precompositions with `N.ambientCommutatorMk` are equal. -/
theorem AmbientCommutatorQuotient.hom_ext_iff {N : Subgroup G} {M : Type v} [Monoid M]
    {φ ψ : N.AmbientCommutatorQuotient →* M} :
    φ = ψ ↔ φ.comp N.ambientCommutatorMk = ψ.comp N.ambientCommutatorMk :=
  ⟨fun h ↦ h ▸ rfl, AmbientCommutatorQuotient.hom_ext⟩

/-- Universal lift of a group homomorphism `f : N →* A` satisfying `N.ambientCommutator ≤ f.ker`
to `N.AmbientCommutatorQuotient →* A`. -/
def ambientCommutatorLift (N : Subgroup G) {A : Type v} [Group A] (f : N →* A)
    (hf : N.ambientCommutator ≤ f.ker) : N.AmbientCommutatorQuotient →* A :=
  QuotientGroup.lift N.ambientCommutator f hf

/-- Definitional unfolding of `Subgroup.ambientCommutatorLift`. -/
theorem ambientCommutatorLift_def (N : Subgroup G) {A : Type v} [Group A] (f : N →* A)
    (hf : N.ambientCommutator ≤ f.ker) :
    N.ambientCommutatorLift f hf = QuotientGroup.lift N.ambientCommutator f hf :=
  rfl

/-- Evaluating `N.ambientCommutatorLift f hf` on a class `N.ambientCommutatorMk x` gives `f x`. -/
@[simp, grind =]
theorem ambientCommutatorLift_mk (N : Subgroup G) {A : Type v} [Group A] (f : N →* A)
    (hf : N.ambientCommutator ≤ f.ker) (x : N) :
    N.ambientCommutatorLift f hf (N.ambientCommutatorMk x) = f x :=
  rfl

/-- Composing `N.ambientCommutatorLift f hf` with `N.ambientCommutatorMk` recovers `f`. -/
@[simp]
theorem ambientCommutatorLift_comp_ambientCommutatorMk (N : Subgroup G) {A : Type v} [Group A]
    (f : N →* A) (hf : N.ambientCommutator ≤ f.ker) :
    (N.ambientCommutatorLift f hf).comp N.ambientCommutatorMk = f :=
  rfl

/-- Uniqueness of the universal lift out of `N.AmbientCommutatorQuotient`. -/
theorem ambientCommutatorLift_unique (N : Subgroup G) {A : Type v} [Group A] (f : N →* A)
    (hf : N.ambientCommutator ≤ f.ker) (φ : N.AmbientCommutatorQuotient →* A)
    (hφ : ∀ x : N, φ (N.ambientCommutatorMk x) = f x) :
    φ = N.ambientCommutatorLift f hf :=
  AmbientCommutatorQuotient.hom_ext (MonoidHom.ext hφ)

/-- Bundled universal property of `N.AmbientCommutatorQuotient`: homomorphisms
`N.AmbientCommutatorQuotient →* A` correspond bijectively to homomorphisms `f : N →* A` whose
kernel contains `N.ambientCommutator`. -/
def ambientCommutatorLiftEquiv (N : Subgroup G) {A : Type v} [Group A] :
    {f : N →* A // N.ambientCommutator ≤ f.ker} ≃ (N.AmbientCommutatorQuotient →* A) where
  toFun f := N.ambientCommutatorLift f.val f.property
  invFun φ := ⟨φ.comp N.ambientCommutatorMk, fun x hx ↦ by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply,
      ambientCommutatorMk_eq_one_iff.mpr hx, map_one]⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := AmbientCommutatorQuotient.hom_ext rfl

/-- Definitional unfolding of `Subgroup.ambientCommutatorLiftEquiv`. -/
theorem ambientCommutatorLiftEquiv_def (N : Subgroup G) {A : Type v} [Group A]
    (f : {f : N →* A // N.ambientCommutator ≤ f.ker}) :
    N.ambientCommutatorLiftEquiv f = N.ambientCommutatorLift f.val f.property :=
  rfl

/-- Evaluating `N.ambientCommutatorLiftEquiv f` on `N.ambientCommutatorMk x` gives `f.1 x`. -/
@[simp, grind =]
theorem ambientCommutatorLiftEquiv_apply_mk (N : Subgroup G) {A : Type v} [Group A]
    (f : {f : N →* A // N.ambientCommutator ≤ f.ker}) (x : N) :
    N.ambientCommutatorLiftEquiv f (N.ambientCommutatorMk x) = f.val x :=
  rfl

/-- Applying `N.ambientCommutatorLiftEquiv.symm` to `φ` returns `φ.comp N.ambientCommutatorMk`. -/
@[simp, grind =]
theorem ambientCommutatorLiftEquiv_symm_apply (N : Subgroup G) {A : Type v} [Group A]
    (φ : N.AmbientCommutatorQuotient →* A) :
    (N.ambientCommutatorLiftEquiv.symm φ : N →* A) = φ.comp N.ambientCommutatorMk :=
  rfl

end AmbientCommutator

end Subgroup

/-! ### Surjectivity, kernel, image, and right-exactness of induced abelianization maps -/

namespace Abelianization

section Exactness

variable {G : Type u} [Group G] {H : Type v} [Group H] {K : Type w} [Group K]

/-- The canonical projection `Abelianization.of : G →* Abelianization G` is surjective. -/
theorem of_surjective : Function.Surjective (Group.Abelianization.of : G →* Group.Abelianization G)
    :=
  QuotientGroup.mk_surjective

/-- Two elements `x, y : G` have equal images in `Abelianization G` if and only if
`x⁻¹ * y ∈ commutator G`. -/
theorem of_eq_of_iff {x y : G} : Group.Abelianization.of x = Group.Abelianization.of y ↔
    x⁻¹ * y ∈ commutator G := by
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul, Group.Abelianization.of_eq_one_iff]

/-- Two elements `x, y : G` have equal images in `Abelianization G` if and only if
`x * y⁻¹ ∈ commutator G`. -/
theorem of_eq_of_iff_mul_inv {x y : G} : Group.Abelianization.of x = Group.Abelianization.of y ↔
    x * y⁻¹ ∈ commutator G := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, Group.Abelianization.of_eq_one_iff]

/-- For every subgroup `S ≤ G`, pulling `S.map of` back along `of : G →* Abelianization G` gives
`S ⊔ commutator G`. -/
@[simp, grind =]
theorem comap_of_map (S : Subgroup G) :
    (S.map (Group.Abelianization.of : G →* Group.Abelianization G)).comap Group.Abelianization.of =
      S ⊔ commutator G := by
  rw [Subgroup.comap_map_eq, Group.Abelianization.ker_of]

/-- For every subgroup `S ≤ G`, `S.map of = ⊤` in `Abelianization G` if and only if
`S ⊔ commutator G = ⊤` in `G`. -/
@[simp, grind =]
theorem map_of_eq_top_iff {S : Subgroup G} :
    S.map (Group.Abelianization.of : G →* Group.Abelianization G) = ⊤ ↔ S ⊔ commutator G = ⊤ := by
  rw [← Subgroup.comap_injective of_surjective |>.eq_iff, comap_of_map, Subgroup.comap_top]

/-- For `f : G →* H`, a class `of x` lies in `(map f).ker` if and only if `f x ∈ commutator H`. -/
@[grind =]
theorem of_mem_ker_map_iff {f : G →* H} {x : G} :
    Group.Abelianization.of x ∈ (Group.Abelianization.map f).ker ↔ f x ∈ commutator H := by
  rw [MonoidHom.mem_ker, Group.Abelianization.map_of, Group.Abelianization.of_eq_one_iff]

/-- Pulling `(map f).ker` back along `of : G →* Abelianization G` yields
`(commutator H).comap f`. -/
@[simp, grind =]
theorem comap_of_ker_map (f : G →* H) :
    (Group.Abelianization.map f).ker.comap Group.Abelianization.of = (commutator H).comap f := by
  ext x
  exact of_mem_ker_map_iff

/-- The range of `Abelianization.map f` is `f.range.map of`. -/
@[simp, grind =]
theorem range_map (f : G →* H) :
    (Group.Abelianization.map f).range = f.range.map Group.Abelianization.of := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨g, rfl⟩ := of_surjective x
    exact ⟨f g, ⟨g, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨Group.Abelianization.of g, rfl⟩

/-- The induced homomorphism `Abelianization.map f : Abelianization G →* Abelianization H` is
surjective if and only if `f.range ⊔ commutator H = ⊤`. -/
theorem map_surjective_iff {f : G →* H} :
    Function.Surjective (Group.Abelianization.map f) ↔ f.range ⊔ commutator H = ⊤ := by
  rw [← MonoidHom.range_eq_top, range_map, map_of_eq_top_iff]

/-- If `f : G →* H` is surjective, then `Abelianization.map f` is surjective. -/
theorem map_surjective {f : G →* H} (hf : Function.Surjective f) :
    Function.Surjective (Group.Abelianization.map f) :=
  map_surjective_iff.mpr (by rw [f.range_eq_top_of_surjective hf, top_sup_eq])

/-- Every group homomorphism `f : G →* H` satisfies `commutator G ≤ (commutator H).comap f`. -/
theorem commutator_le_comap_commutator (f : G →* H) :
    commutator G ≤ (commutator H).comap f := fun x hx ↦ by
  rw [Subgroup.mem_comap, ← Group.Abelianization.of_eq_one_iff]
  exact MonoidHom.mem_ker.mp
    (Group.Abelianization.commutator_le_ker (Group.Abelianization.of.comp f) hx)

/-- The induced homomorphism `Abelianization.map f` is injective if and only if
`(commutator H).comap f ≤ commutator G`. -/
theorem map_injective_iff {f : G →* H} :
    Function.Injective (Group.Abelianization.map f) ↔ (commutator H).comap f ≤ commutator G := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff,
    ← Subgroup.comap_le_comap_of_surjective of_surjective, comap_of_ker_map]
  change (commutator H).comap f ≤ Group.Abelianization.of.ker ↔ (commutator H).comap f ≤
    commutator G
  rw [Group.Abelianization.ker_of]

/-- The induced homomorphism `Abelianization.map f` is injective if and only if
`(commutator H).comap f = commutator G`. -/
theorem map_injective_iff_eq {f : G →* H} :
    Function.Injective (Group.Abelianization.map f) ↔ (commutator H).comap f = commutator G := by
  rw [map_injective_iff, le_antisymm_iff]
  exact (and_iff_left (commutator_le_comap_commutator f)).symm

/-- If `f : G →* H` and `g : H →* K` satisfy `f.range ≤ g.ker`, then
`(map f).range ≤ (map g).ker`. -/
theorem range_map_le_ker_map {f : G →* H} {g : H →* K} (hfg : f.range ≤ g.ker) :
    (Group.Abelianization.map f).range ≤ (Group.Abelianization.map g).ker := by
  rw [range_map, Subgroup.map_le_iff_le_comap, comap_of_ker_map]
  intro h hh
  rw [Subgroup.mem_comap, MonoidHom.mem_ker.mp (hfg hh)]
  exact one_mem _

/-- **Right-exactness of abelianization**: if `f : G →* H` and `g : H →* K` satisfy
`f.range = g.ker` and `g` is surjective, then `(map f).range = (map g).ker`. -/
theorem range_map_eq_ker_map {f : G →* H} {g : H →* K} (hfg : f.range = g.ker)
    (hg : Function.Surjective g) :
    (Group.Abelianization.map f).range = (Group.Abelianization.map g).ker := by
  refine le_antisymm (range_map_le_ker_map hfg.le) fun y hy ↦ ?_
  obtain ⟨h, rfl⟩ := of_surjective y
  have hgh : g h ∈ commutator K := of_mem_ker_map_iff.mp hy
  rw [← map_commutator_of_surjective hg] at hgh
  obtain ⟨c, hc_mem, hc_eq⟩ := hgh
  have hker : h * c⁻¹ ∈ g.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hc_eq, mul_inv_cancel]
  rw [← hfg] at hker
  obtain ⟨x, hx⟩ := hker
  refine ⟨Group.Abelianization.of x, ?_⟩
  rw [Group.Abelianization.map_of, hx, map_mul, map_inv,
    Group.Abelianization.of_eq_one_iff.mpr hc_mem, inv_one, mul_one]

end Exactness

/-! ### Commutativity, perfectness, nilpotent generation, and concrete witnesses -/

section PerfectAndNilpotent

variable {G : Type u} [Group G] {H : Type v} [Group H]

/-- The canonical projection `of : G →* Abelianization G` is injective if and only if `G` has
commutative multiplication. -/
theorem of_injective_iff :
    Function.Injective (Group.Abelianization.of : G →* Group.Abelianization G) ↔
      IsMulCommutative G := by
  rw [← MonoidHom.ker_eq_bot_iff, Group.Abelianization.ker_of, commutator_eq_bot_iff]

/-- The canonical projection `of : G →* Abelianization G` is bijective if and only if `G` has
commutative multiplication. -/
theorem of_bijective_iff :
    Function.Bijective (Group.Abelianization.of : G →* Group.Abelianization G) ↔
      IsMulCommutative G :=
  ⟨fun h ↦ of_injective_iff.mp h.1, fun h ↦ ⟨of_injective_iff.mpr h, of_surjective⟩⟩

/-- `Abelianization G` is a subsingleton if and only if `commutator G = ⊤`. -/
theorem subsingleton_iff_commutator_eq_top :
    Subsingleton (Group.Abelianization G) ↔ commutator G = ⊤ :=
  QuotientGroup.subsingleton_iff

/-- `Abelianization G` is a subsingleton if and only if `G` is perfect (`Group.IsPerfect G`). -/
theorem subsingleton_iff_isPerfect :
    Subsingleton (Group.Abelianization G) ↔ Group.IsPerfect G :=
  subsingleton_iff_commutator_eq_top.trans Group.isPerfect_def.symm

/-- `Abelianization G` is nontrivial if and only if `commutator G ≠ ⊤`. -/
theorem nontrivial_iff_commutator_ne_top :
    Nontrivial (Group.Abelianization G) ↔ commutator G ≠ ⊤ :=
  QuotientGroup.nontrivial_iff

/-- `Abelianization G` is nontrivial if and only if `G` is not perfect (`¬ Group.IsPerfect G`). -/
theorem nontrivial_iff_not_isPerfect :
    Nontrivial (Group.Abelianization G) ↔ ¬ Group.IsPerfect G :=
  nontrivial_iff_commutator_ne_top.trans Group.isPerfect_def.symm.not

/-- Every perfect group has trivial abelianization. -/
instance instSubsingletonOfIsPerfect [Group.IsPerfect G] : Subsingleton (Group.Abelianization G) :=
  subsingleton_iff_isPerfect.mpr inferInstance

/-- Every solvable group whose abelianization is a subsingleton is itself a subsingleton. -/
theorem subsingleton_of_isSolvable [Group.IsSolvable G] [Subsingleton (Group.Abelianization G)] :
    Subsingleton G := by
  by_contra! h
  have : Group.IsPerfect G := subsingleton_iff_isPerfect.mp inferInstance
  exact Group.IsPerfect.not_isSolvable G inferInstance

/-- **Nilpotent abelianization surjectivity criterion**: for any nilpotent group `H` and group
homomorphism `f : G →* H`, `f` is surjective if and only if `Abelianization.map f` is
surjective. -/
theorem surjective_iff_map_surjective [Group.IsNilpotent H] {f : G →* H} :
    Function.Surjective f ↔ Function.Surjective (Group.Abelianization.map f) := by
  refine ⟨map_surjective, fun hf ↦ ?_⟩
  rw [← MonoidHom.range_eq_top]
  exact Subgroup.eq_top_of_sup_commutator_eq_top (map_surjective_iff.mp hf)

/-- **Nilpotent abelianization generation criterion**: a subset `S` of a nilpotent group `H`
generates `H` if and only if its image `of '' S` generates `Abelianization H`. -/
theorem closure_eq_top_iff_closure_image_of_eq_top [Group.IsNilpotent H] {S : Set H} :
    Subgroup.closure S = ⊤ ↔
      Subgroup.closure ((Group.Abelianization.of : H →* Group.Abelianization H) '' S) = ⊤ := by
  rw [← MonoidHom.map_closure, map_of_eq_top_iff, Subgroup.sup_commutator_eq_top_iff]

end PerfectAndNilpotent

section ConcreteWitnesses

/-- The alternating group `alternatingGroup (Fin 5)` has trivial abelianization. -/
instance instSubsingletonAbelianizationAlternatingFinFive :
    Subsingleton (Group.Abelianization (alternatingGroup (Fin 5))) :=
  subsingleton_iff_commutator_eq_top.mpr (commutator_alternatingGroup_eq_top (by simp))

/-- `alternatingGroup (Fin 5)` is a nontrivial group whose abelianization is trivial. -/
theorem nontrivial_and_subsingleton_abelianization_alternating_fin_five :
    Nontrivial (alternatingGroup (Fin 5)) ∧
      Subsingleton (Group.Abelianization (alternatingGroup (Fin 5))) :=
  ⟨inferInstance, inferInstance⟩

/-- The symmetric group `Equiv.Perm (Fin 3)` is non-commutative. -/
theorem not_isMulCommutative_perm_fin_three : ¬ IsMulCommutative (Equiv.Perm (Fin 3)) := by
  rw [← commutator_eq_bot_iff, TauCeti.commutator_perm_fin_three_eq_alternatingGroup]
  intro hbot
  have hmem : finRotate 3 ∈ alternatingGroup (Fin 3) :=
    Equiv.Perm.mem_alternatingGroup.mpr (by decide)
  rw [hbot, Subgroup.mem_bot] at hmem
  revert hmem
  decide

/-- Explicit inverse homomorphism `ℤˣ →* Abelianization (Equiv.Perm (Fin 3))` sending `-1` to the
abelianization class of `Equiv.swap 0 1`. -/
def permFinThreeAbelianizationInvHom : ℤˣ →* Group.Abelianization (Equiv.Perm (Fin 3)) where
  toFun u := if u = 1 then 1 else Group.Abelianization.of (Equiv.swap 0 1)
  map_one' := rfl
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl
    · simp
    · simp
    · simp
    · have hswap : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 1 = 1 := Equiv.swap_mul_self 0 1
      simp [← map_mul, hswap]

/-- Definitional unfolding of `Abelianization.permFinThreeAbelianizationInvHom`. -/
theorem permFinThreeAbelianizationInvHom_def :
    permFinThreeAbelianizationInvHom =
      { toFun := fun u ↦ if u = 1 then 1 else Group.Abelianization.of (Equiv.swap 0 1)
        map_one' := rfl
        map_mul' := permFinThreeAbelianizationInvHom.map_mul' } :=
  rfl

/-- Pointwise evaluation of `Abelianization.permFinThreeAbelianizationInvHom`. -/
@[simp, grind =]
theorem permFinThreeAbelianizationInvHom_apply (u : ℤˣ) :
    permFinThreeAbelianizationInvHom u = if u =
      1 then 1 else Group.Abelianization.of (Equiv.swap 0 1) :=
  rfl

/-- Canonical isomorphism `Abelianization (Equiv.Perm (Fin 3)) ≃* ℤˣ` induced by `Equiv.Perm.sign`,
with inverse sending `-1` to `of (Equiv.swap 0 1)`. -/
def permFinThreeAbelianizationMulEquiv : Group.Abelianization (Equiv.Perm (Fin 3)) ≃* ℤˣ :=
  MonoidHom.toMulEquiv (Group.Abelianization.lift Equiv.Perm.sign) permFinThreeAbelianizationInvHom
    (by
      apply Group.Abelianization.hom_ext
      ext σ
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, Group.Abelianization.lift_apply_of,
        permFinThreeAbelianizationInvHom_apply]
      have hswap_sign : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 :=
        Equiv.Perm.sign_swap (by decide)
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsign | hsign
      · rw [hsign, ite_eq_left rfl, eq_comm, Group.Abelianization.of_eq_one_iff,
          TauCeti.commutator_perm_fin_three_eq_alternatingGroup, Equiv.Perm.mem_alternatingGroup]
        exact hsign
      · have hne : (-1 : ℤˣ) ≠ 1 := by decide
        rw [hsign, ite_eq_right hne, of_eq_of_iff,
          TauCeti.commutator_perm_fin_three_eq_alternatingGroup, Equiv.Perm.mem_alternatingGroup,
          map_mul, map_inv, hswap_sign, hsign]
        decide)
    (by
      have hswap_sign : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 :=
        Equiv.Perm.sign_swap (by decide)
      ext u
      rcases Int.units_eq_one_or u with rfl | rfl
      · rfl
      · have hne : (-1 : ℤˣ) ≠ 1 := by decide
        simp [hne, hswap_sign])

/-- Definitional unfolding of `Abelianization.permFinThreeAbelianizationMulEquiv` on classes. -/
theorem permFinThreeAbelianizationMulEquiv_def :
    permFinThreeAbelianizationMulEquiv.toMonoidHom = Group.Abelianization.lift Equiv.Perm.sign :=
  rfl

/-- Evaluating `Abelianization.permFinThreeAbelianizationMulEquiv` on `of σ` gives
`Equiv.Perm.sign σ`. -/
@[simp, grind =]
theorem permFinThreeAbelianizationMulEquiv_of (σ : Equiv.Perm (Fin 3)) :
    permFinThreeAbelianizationMulEquiv (Group.Abelianization.of σ) = Equiv.Perm.sign σ :=
  rfl

/-- Pointwise evaluation of `Abelianization.permFinThreeAbelianizationMulEquiv.symm`. -/
@[simp, grind =]
theorem permFinThreeAbelianizationMulEquiv_symm_apply (u : ℤˣ) :
    permFinThreeAbelianizationMulEquiv.symm u = if u =
      1 then 1 else Group.Abelianization.of (Equiv.swap 0 1) :=
  rfl

/-- `(permFinThreeAbelianizationMulEquiv).symm` sends `-1 : ℤˣ` to `of (Equiv.swap 0 1)`. -/
theorem permFinThreeAbelianizationMulEquiv_symm_neg_one :
    permFinThreeAbelianizationMulEquiv.symm (-1) = Group.Abelianization.of (Equiv.swap 0 1) :=
  rfl

/-- `Abelianization (Equiv.Perm (Fin 3))` is nontrivial. -/
instance instNontrivialAbelianizationPermFinThree :
    Nontrivial (Group.Abelianization (Equiv.Perm (Fin 3))) := by
  have : Nontrivial ℤˣ := ⟨1, -1, by decide⟩
  exact permFinThreeAbelianizationMulEquiv.toEquiv.nontrivial

/-- Concrete non-degenerate witness on `Equiv.Perm (Fin 3)`: `S₃` is non-commutative, its
abelianization is nontrivial of cardinality `2`, and `lift Equiv.Perm.sign` realizes
`Abelianization (Equiv.Perm (Fin 3)) ≃* ℤˣ`. -/
theorem perm_fin_three_abelianization_witness :
    ¬ IsMulCommutative (Equiv.Perm (Fin 3)) ∧
      Nontrivial (Group.Abelianization (Equiv.Perm (Fin 3))) ∧
      Nat.card (Group.Abelianization (Equiv.Perm (Fin 3))) = 2 :=
  ⟨not_isMulCommutative_perm_fin_three, inferInstance, TauCeti.card_abelianization_perm_fin_three⟩

end ConcreteWitnesses

/-! ### Exact sequence of a subgroup and Hopf's ambient-commutator kernel -/

section NormalExactSequence

variable {G : Type u} [Group G]

/-- The kernel of `(of : G →* Abelianization G).comp N.subtype` is `(commutator G).subgroupOf N`
(`N ∩ [G, G]`). -/
@[simp, grind =]
theorem ker_of_comp_subtype (N : Subgroup G) :
    ((Group.Abelianization.of : G →* Group.Abelianization G).comp N.subtype).ker =
      (commutator G).subgroupOf N := by
  ext x
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
    Group.Abelianization.of_eq_one_iff, Subgroup.mem_subgroupOf]

/-- The range of `(of : G →* Abelianization G).comp N.subtype` coincides with
`(map N.subtype).range`. -/
theorem range_of_comp_subtype (N : Subgroup G) :
    ((Group.Abelianization.of : G →* Group.Abelianization G).comp N.subtype).range =
      (Group.Abelianization.map N.subtype).range := by
  rw [MonoidHom.range_comp, range_map]

/-- An element `of n` of `Abelianization N` lies in `(map N.subtype).ker` if and only if
`n ∈ (commutator G).subgroupOf N`. -/
@[grind =]
theorem of_mem_ker_map_subtype_iff {N : Subgroup G} {n : N} :
    Group.Abelianization.of n ∈ (Group.Abelianization.map N.subtype).ker ↔
      n ∈ (commutator G).subgroupOf N := by
  rw [of_mem_ker_map_iff, Subgroup.mem_subgroupOf, Subgroup.coe_subtype]

/-- Canonical isomorphism `↥(map N.subtype).range ≃* N ⧸ (commutator G).subgroupOf N` identifying
the image of `N^{\mathrm{ab}} → G^{\mathrm{ab}}` with `N / (N ∩ [G, G])`. -/
noncomputable def rangeMapSubtypeMulEquiv (N : Subgroup G) :
    ↥(Group.Abelianization.map N.subtype).range ≃* N ⧸ (commutator G).subgroupOf N :=
  (MulEquiv.subgroupCongr (range_of_comp_subtype N).symm).trans <|
    (QuotientGroup.quotientKerEquivRange
        ((Group.Abelianization.of : G →* Group.Abelianization G).comp N.subtype)).symm.trans
      (QuotientGroup.quotientMulEquivOfEq (ker_of_comp_subtype N))

/-- Definitional unfolding of `Abelianization.rangeMapSubtypeMulEquiv`. -/
theorem rangeMapSubtypeMulEquiv_def (N : Subgroup G) :
    rangeMapSubtypeMulEquiv N =
      (MulEquiv.subgroupCongr (range_of_comp_subtype N).symm).trans
        ((QuotientGroup.quotientKerEquivRange
            ((Group.Abelianization.of : G →* Group.Abelianization G).comp N.subtype)).symm.trans
          (QuotientGroup.quotientMulEquivOfEq (ker_of_comp_subtype N))) :=
  rfl

/-- Underlying value in `Abelianization G` of `(rangeMapSubtypeMulEquiv N).symm` applied to
`QuotientGroup.mk n`. -/
@[simp, grind =]
theorem coe_rangeMapSubtypeMulEquiv_symm_mk (N : Subgroup G) (n : N) :
    ((rangeMapSubtypeMulEquiv N).symm (QuotientGroup.mk n) : Group.Abelianization G)
      = Group.Abelianization.of (n : G) :=
  rfl

/-- Subtype-valued evaluation of `(rangeMapSubtypeMulEquiv N).symm` on `QuotientGroup.mk n`. -/
theorem rangeMapSubtypeMulEquiv_symm_mk (N : Subgroup G) (n : N) :
    (rangeMapSubtypeMulEquiv N).symm (QuotientGroup.mk n) = ⟨Group.Abelianization.of (n : G),
      ⟨Group.Abelianization.of n, rfl⟩⟩ :=
  rfl

/-- Evaluating `Abelianization.rangeMapSubtypeMulEquiv N` on `⟨of (n : G), hn⟩` gives
`QuotientGroup.mk n`. -/
@[simp, grind =]
theorem rangeMapSubtypeMulEquiv_apply_of (N : Subgroup G) (n : N)
    {hn : Group.Abelianization.of (n : G) ∈ (Group.Abelianization.map N.subtype).range} :
    rangeMapSubtypeMulEquiv N ⟨Group.Abelianization.of (n : G), hn⟩ = QuotientGroup.mk n :=
  (rangeMapSubtypeMulEquiv N).symm.injective <| by
    ext
    simp

/-- Canonical surjective homomorphism `Abelianization N →* N.AmbientCommutatorQuotient` induced by
the identity on `N` via `_root_.commutator N ≤ N.ambientCommutator`. -/
def abelianizationToAmbientCommutatorQuotient (N : Subgroup G) :
    Group.Abelianization N →* N.AmbientCommutatorQuotient :=
  Group.Abelianization.lift N.ambientCommutatorMk

/-- Definitional unfolding of `Abelianization.abelianizationToAmbientCommutatorQuotient`. -/
theorem abelianizationToAmbientCommutatorQuotient_def (N : Subgroup G) :
    abelianizationToAmbientCommutatorQuotient N = Group.Abelianization.lift N.ambientCommutatorMk :=
  rfl

/-- Evaluating `abelianizationToAmbientCommutatorQuotient N` on `of n` gives
`N.ambientCommutatorMk n`. -/
@[simp, grind =]
theorem abelianizationToAmbientCommutatorQuotient_of (N : Subgroup G) (n : N) :
    abelianizationToAmbientCommutatorQuotient N (Group.Abelianization.of n)
      = N.ambientCommutatorMk n :=
  rfl

/-- `abelianizationToAmbientCommutatorQuotient N` is surjective. -/
theorem abelianizationToAmbientCommutatorQuotient_surjective (N : Subgroup G) :
    Function.Surjective (abelianizationToAmbientCommutatorQuotient N) := fun q ↦ by
  obtain ⟨n, rfl⟩ := N.ambientCommutatorMk_surjective q
  exact ⟨Group.Abelianization.of n, rfl⟩

/-- Canonical surjective homomorphism
`N.AmbientCommutatorQuotient →* N ⧸ (commutator G).subgroupOf N`
induced by the inclusion `N.ambientCommutator ≤ (commutator G).subgroupOf N`. -/
def ambientCommutatorQuotientToModCommutator (N : Subgroup G) :
    N.AmbientCommutatorQuotient →* N ⧸ (commutator G).subgroupOf N :=
  N.ambientCommutatorLift (QuotientGroup.mk' ((commutator G).subgroupOf N)) <| by
    rw [QuotientGroup.ker_mk']
    exact N.ambientCommutator_le_commutator_subgroupOf

/-- Definitional unfolding of `Abelianization.ambientCommutatorQuotientToModCommutator`. -/
theorem ambientCommutatorQuotientToModCommutator_def (N : Subgroup G) :
    ambientCommutatorQuotientToModCommutator N =
      N.ambientCommutatorLift (QuotientGroup.mk' ((commutator G).subgroupOf N))
        (by rw [QuotientGroup.ker_mk']; exact N.ambientCommutator_le_commutator_subgroupOf) :=
  rfl

/-- Evaluating `ambientCommutatorQuotientToModCommutator N` on `N.ambientCommutatorMk n` gives
`QuotientGroup.mk n`. -/
@[simp, grind =]
theorem ambientCommutatorQuotientToModCommutator_mk (N : Subgroup G) (n : N) :
    ambientCommutatorQuotientToModCommutator N (N.ambientCommutatorMk n) = QuotientGroup.mk n :=
  rfl

/-- `ambientCommutatorQuotientToModCommutator N` is surjective. -/
theorem ambientCommutatorQuotientToModCommutator_surjective (N : Subgroup G) :
    Function.Surjective (ambientCommutatorQuotientToModCommutator N) := fun q ↦ by
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨N.ambientCommutatorMk n, rfl⟩

/-- Composing `ambientCommutatorQuotientToModCommutator N` with
`abelianizationToAmbientCommutatorQuotient N` yields the canonical lift of
`QuotientGroup.mk' ((commutator G).subgroupOf N)`. -/
@[simp]
theorem modCommutator_comp_toAmbientCommutatorQuotient (N : Subgroup G) :
    (ambientCommutatorQuotientToModCommutator N).comp
      (abelianizationToAmbientCommutatorQuotient N) =
        Group.Abelianization.lift (QuotientGroup.mk' ((commutator G).subgroupOf N)) := by
  apply Group.Abelianization.hom_ext
  ext n
  rfl

/-- Canonical homomorphism `N.AmbientCommutatorQuotient →* Abelianization G` descending
`(of : G →* Abelianization G).comp N.subtype` across `N.ambientCommutator`. -/
def ambientCommutatorQuotientToAbelianization (N : Subgroup G) :
    N.AmbientCommutatorQuotient →* Group.Abelianization G :=
  N.ambientCommutatorLift ((Group.Abelianization.of : G →* Group.Abelianization G).comp N.subtype)
    <| by
    rw [ker_of_comp_subtype]
    exact N.ambientCommutator_le_commutator_subgroupOf

/-- Definitional unfolding of `Abelianization.ambientCommutatorQuotientToAbelianization`. -/
theorem ambientCommutatorQuotientToAbelianization_def (N : Subgroup G) :
    ambientCommutatorQuotientToAbelianization N =
      N.ambientCommutatorLift
        ((Group.Abelianization.of : G →* Group.Abelianization G).comp N.subtype)
        (by rw [ker_of_comp_subtype]; exact N.ambientCommutator_le_commutator_subgroupOf) :=
  rfl

/-- Evaluating `ambientCommutatorQuotientToAbelianization N` on `N.ambientCommutatorMk n` gives
`of (n : G)`. -/
@[simp, grind =]
theorem ambientCommutatorQuotientToAbelianization_mk (N : Subgroup G) (n : N) :
    ambientCommutatorQuotientToAbelianization N (N.ambientCommutatorMk n)
      = Group.Abelianization.of (n : G) :=
  rfl

/-- Factoring `map N.subtype` through `N.AmbientCommutatorQuotient`. -/
@[simp]
theorem comp_abelianizationToAmbientCommutatorQuotient (N : Subgroup G) :
    (ambientCommutatorQuotientToAbelianization N).comp
      (abelianizationToAmbientCommutatorQuotient N) = Group.Abelianization.map N.subtype := by
  apply Group.Abelianization.hom_ext
  ext n
  rfl

/-- The range of `ambientCommutatorQuotientToAbelianization N` is `N.map of`. -/
@[simp, grind =]
theorem range_ambientCommutatorQuotientToAbelianization (N : Subgroup G) :
    (ambientCommutatorQuotientToAbelianization N).range = N.map Group.Abelianization.of := by
  ext y
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨n, rfl⟩ := N.ambientCommutatorMk_surjective q
    exact ⟨n, n.property, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨N.ambientCommutatorMk ⟨g, hg⟩, rfl⟩

/-- For `N ◁ G`, the kernel of `map (QuotientGroup.mk' N)` in `Abelianization G` is `N.map of`. -/
@[simp, grind =]
theorem ker_map_mk' (N : Subgroup G) [N.Normal] :
    (Group.Abelianization.map (QuotientGroup.mk' N)).ker = N.map Group.Abelianization.of := by
  have hexact : (Group.Abelianization.map N.subtype).range =
    (Group.Abelianization.map (QuotientGroup.mk' N)).ker :=
    range_map_eq_ker_map (N.range_subtype.trans (QuotientGroup.ker_mk' N).symm)
      (QuotientGroup.mk'_surjective N)
  rw [← hexact, range_map, N.range_subtype]

/-- **Exactness at `G^{\mathrm{ab}}` for a normal subgroup `N ◁ G`**: the image of
`ambientCommutatorQuotientToAbelianization N : N.AmbientCommutatorQuotient →* Abelianization G`
equals `(map (QuotientGroup.mk' N)).ker`. -/
theorem range_ambientCommutatorQuotientToAbelianization_eq_ker_map_mk' (N : Subgroup G)
    [N.Normal] :
    (ambientCommutatorQuotientToAbelianization N).range =
      (Group.Abelianization.map (QuotientGroup.mk' N)).ker := by
  rw [range_ambientCommutatorQuotientToAbelianization, ker_map_mk']

/-- A class `N.ambientCommutatorMk n` lies in `(ambientCommutatorQuotientToAbelianization N).ker`
if and only if `n ∈ (commutator G).subgroupOf N`. -/
@[grind =]
theorem mem_ker_ambientCommutatorQuotientToAbelianization_iff {N : Subgroup G} {n : N} :
    N.ambientCommutatorMk n ∈ (ambientCommutatorQuotientToAbelianization N).ker ↔
      n ∈ (commutator G).subgroupOf N := by
  rw [MonoidHom.mem_ker, ambientCommutatorQuotientToAbelianization_mk,
    Group.Abelianization.of_eq_one_iff, Subgroup.mem_subgroupOf]

/-- The kernel of `ambientCommutatorQuotientToAbelianization N` is the image of
`(commutator G).subgroupOf N` under `N.ambientCommutatorMk`. -/
theorem ker_ambientCommutatorQuotientToAbelianization (N : Subgroup G) :
    (ambientCommutatorQuotientToAbelianization N).ker =
      ((commutator G).subgroupOf N).map N.ambientCommutatorMk := by
  ext q
  obtain ⟨n, rfl⟩ := N.ambientCommutatorMk_surjective q
  rw [mem_ker_ambientCommutatorQuotientToAbelianization_iff, Subgroup.mem_map]
  refine ⟨fun hn ↦ ⟨n, hn, rfl⟩, ?_⟩
  rintro ⟨m, hm, hmn⟩
  have hdiff : m⁻¹ * n ∈ (commutator G).subgroupOf N :=
    N.ambientCommutator_le_commutator_subgroupOf (Subgroup.ambientCommutatorMk_eq_iff.mp hmn)
  simpa [mul_assoc] using ((commutator G).subgroupOf N).mul_mem hm hdiff

/-- Canonical homomorphism from `↥((commutator G).subgroupOf N)` onto
`↥(ambientCommutatorQuotientToAbelianization N).ker` induced by `N.ambientCommutatorMk`. -/
def kerAmbientCommutatorHom (N : Subgroup G) :
    ↥((commutator G).subgroupOf N) →* ↥(ambientCommutatorQuotientToAbelianization N).ker :=
  (N.ambientCommutatorMk.domRestrict ((commutator G).subgroupOf N)).codRestrict
    (ambientCommutatorQuotientToAbelianization N).ker fun x ↦
      mem_ker_ambientCommutatorQuotientToAbelianization_iff.mpr x.property

/-- Definitional unfolding of `Abelianization.kerAmbientCommutatorHom`. -/
theorem kerAmbientCommutatorHom_def (N : Subgroup G) :
    kerAmbientCommutatorHom N =
      (N.ambientCommutatorMk.domRestrict ((commutator G).subgroupOf N)).codRestrict
        (ambientCommutatorQuotientToAbelianization N).ker
        (fun x ↦ mem_ker_ambientCommutatorQuotientToAbelianization_iff.mpr x.property) :=
  rfl

/-- Underlying value in `N.AmbientCommutatorQuotient` of `kerAmbientCommutatorHom N x`. -/
@[simp, grind =]
theorem coe_kerAmbientCommutatorHom_apply (N : Subgroup G) (x : ↥((commutator G).subgroupOf N)) :
    (kerAmbientCommutatorHom N x : N.AmbientCommutatorQuotient) = N.ambientCommutatorMk x.val :=
  rfl

/-- The kernel of `kerAmbientCommutatorHom N` is
`N.ambientCommutator.subgroupOf ((commutator G).subgroupOf N)`. -/
@[simp, grind =]
theorem ker_kerAmbientCommutatorHom (N : Subgroup G) :
    (kerAmbientCommutatorHom N).ker =
      N.ambientCommutator.subgroupOf ((commutator G).subgroupOf N) := by
  ext x
  rw [MonoidHom.mem_ker, Subtype.ext_iff, coe_kerAmbientCommutatorHom_apply, Subgroup.coe_one,
    Subgroup.ambientCommutatorMk_eq_one_iff, Subgroup.mem_subgroupOf]

/-- `kerAmbientCommutatorHom N` is surjective onto
`↥(ambientCommutatorQuotientToAbelianization N).ker`. -/
theorem kerAmbientCommutatorHom_surjective (N : Subgroup G) :
    Function.Surjective (kerAmbientCommutatorHom N) := by
  rintro ⟨q, hq⟩
  obtain ⟨n, rfl⟩ := N.ambientCommutatorMk_surjective q
  exact ⟨⟨n, mem_ker_ambientCommutatorQuotientToAbelianization_iff.mp hq⟩, rfl⟩

/-- **Hopf's intersection-commutator kernel isomorphism**: the kernel of
`ambientCommutatorQuotientToAbelianization N : N.AmbientCommutatorQuotient →* Abelianization G` is
canonically isomorphic to `(N ∩ [G, G]) / (N ∩ [G, N])`. -/
noncomputable def kerAmbientCommutatorQuotientMulEquiv (N : Subgroup G) :
    ↥((commutator G).subgroupOf N) ⧸
      (N.ambientCommutator.subgroupOf ((commutator G).subgroupOf N)) ≃*
        ↥(ambientCommutatorQuotientToAbelianization N).ker :=
  (QuotientGroup.quotientMulEquivOfEq (ker_kerAmbientCommutatorHom N).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (kerAmbientCommutatorHom N)
      (kerAmbientCommutatorHom_surjective N))

/-- Definitional unfolding of `Abelianization.kerAmbientCommutatorQuotientMulEquiv`. -/
theorem kerAmbientCommutatorQuotientMulEquiv_def (N : Subgroup G) :
    kerAmbientCommutatorQuotientMulEquiv N =
      (QuotientGroup.quotientMulEquivOfEq (ker_kerAmbientCommutatorHom N).symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective (kerAmbientCommutatorHom N)
          (kerAmbientCommutatorHom_surjective N)) :=
  rfl

/-- Underlying value in `N.AmbientCommutatorQuotient` of
`kerAmbientCommutatorQuotientMulEquiv N (QuotientGroup.mk x)`. -/
@[simp, grind =]
theorem coe_kerAmbientCommutatorQuotientMulEquiv_mk (N : Subgroup G)
    (x : ↥((commutator G).subgroupOf N)) :
    (kerAmbientCommutatorQuotientMulEquiv N (QuotientGroup.mk x) : N.AmbientCommutatorQuotient) =
      N.ambientCommutatorMk x.val :=
  rfl

/-- Subtype-valued formula for `kerAmbientCommutatorQuotientMulEquiv N (QuotientGroup.mk x)`. -/
theorem kerAmbientCommutatorQuotientMulEquiv_mk (N : Subgroup G)
    (x : ↥((commutator G).subgroupOf N)) :
    kerAmbientCommutatorQuotientMulEquiv N (QuotientGroup.mk x) = kerAmbientCommutatorHom N x :=
  rfl

/-- Evaluating `(kerAmbientCommutatorQuotientMulEquiv N).symm` on `⟨N.ambientCommutatorMk x.1, hx⟩`
gives `QuotientGroup.mk x`. -/
@[simp, grind =]
theorem kerAmbientCommutatorQuotientMulEquiv_symm_mk (N : Subgroup G)
    (x : ↥((commutator G).subgroupOf N))
    {hx : N.ambientCommutatorMk x.val ∈ (ambientCommutatorQuotientToAbelianization N).ker} :
    (kerAmbientCommutatorQuotientMulEquiv N).symm ⟨N.ambientCommutatorMk x.val, hx⟩ =
      QuotientGroup.mk x := by
  apply (MulEquiv.symm_apply_eq _).mpr
  ext
  rfl

end NormalExactSequence

end Abelianization
