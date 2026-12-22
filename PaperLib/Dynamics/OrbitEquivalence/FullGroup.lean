module

public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.Topology.LocallyConstant.Algebra
public import TauCeti.Topology.LocallyConstant.Fiber

/-!
# Topological Full Groups and Continuous Orbit Equivalence

We formalize topologically free group actions, locally constant orbit cocycles, topological full
groups, clopen fiber decompositions and invariant-measure preservation on compact spaces, and
functoriality of topological full groups under continuous orbit equivalence.

## Main declarations

- `LocallyConstant.bind`: monadic dependent evaluation `x ↦ f (c x) x` of locally constant maps.
- `LocallyConstant.pairwiseDisjoint_fiberClopens`: clopen fibers of a locally constant map are
  pairwise disjoint.
- `LocallyConstant.biUnion_toFinset_range_fiberClopens`: on a compact space, the finitely many
  nonempty clopen fibers of a locally constant map cover `Set.univ`.
- `MulAction.IsTopologicallyFree`: topological freeness of a group action (`interior (fixedBy X g)`
  is empty for all `g ≠ 1`).
- `MulAction.IsOrbitCocycle`: predicate that `c : LocallyConstant X G` witnesses `φ x = c x • x`.
- `MulAction.topologicalFullGroup`: subgroup of `X ≃ₜ X` of homeomorphisms admitting a locally
  constant orbit cocycle.
- `MulAction.toTopologicalFullGroup`: canonical homomorphism `G →* topologicalFullGroup G X`.
- `MulAction.orbitCocycle`: unique locally constant orbit cocycle for `φ ∈ topologicalFullGroup G X`
  when the action is topologically free.
- `MulAction.measure_preimage_of_mem_topologicalFullGroup`: elements of `topologicalFullGroup G X`
  on a compact `[OpensMeasurableSpace X]` preserve preimage measures under any `G`-invariant
  measure.
- `MulAction.measurePreserving_of_mem_topologicalFullGroup`: elements of `topologicalFullGroup G X`
  on a compact Borel space preserve every `G`-invariant measure.
- `ContinuousOrbitEquiv`: continuous orbit equivalence between two group actions by homeomorphisms.
- `ContinuousOrbitEquiv.topologicalFullGroupMulEquiv`: group isomorphism between topological full
  groups induced by conjugation along a continuous orbit equivalence.
-/

public section

open scoped Pointwise Topology
open TopologicalSpace

namespace LocallyConstant

section Bind

variable {X α β : Type*} [TopologicalSpace X]

/-- Dependent composition (`bind`) of a locally constant map `c : LocallyConstant X α` with a
family `f : α → LocallyConstant X β`, sending `x ↦ f (c x) x`. -/
def bind (c : LocallyConstant X α) (f : α → LocallyConstant X β) : LocallyConstant X β where
  toFun x := f (c x) x
  isLocallyConstant :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun x ↦
      (c.isLocallyConstant.eventually_eq x).mp <|
        ((f (c x)).isLocallyConstant.eventually_eq x).mono fun _ hfy hcy ↦ by
          simp only [toFun_eq_coe] at hfy hcy
          rw [hcy, hfy]

/-- Underlying function of `LocallyConstant.bind`. -/
theorem bind_def (c : LocallyConstant X α) (f : α → LocallyConstant X β) :
    (c.bind f : X → β) = fun x ↦ f (c x) x := by
  rfl

/-- Pointwise evaluation of `LocallyConstant.bind`. -/
@[simp, grind =]
theorem bind_apply (c : LocallyConstant X α) (f : α → LocallyConstant X β) (x : X) :
    c.bind f x = f (c x) x := by
  rfl

end Bind

section FiberPartition

variable {X α : Type*} [TopologicalSpace X]

/-- The clopen fibers `c.fiberClopens a` of a locally constant map are pairwise disjoint. -/
theorem pairwiseDisjoint_fiberClopens (c : LocallyConstant X α) :
    (Set.univ : Set α).PairwiseDisjoint c.fiberClopens :=
  c.pairwise_disjoint_fiberClopens.set_pairwise Set.univ

/-- The underlying sets of the clopen fibers `c.fiberClopens a` are pairwise disjoint. -/
theorem pairwiseDisjoint_coe_fiberClopens (c : LocallyConstant X α) :
    (Set.univ : Set α).PairwiseDisjoint fun a ↦ (c.fiberClopens a : Set X) := fun _ ha _ hb hab ↦
  Clopens.coe_disjoint.mpr (c.pairwiseDisjoint_fiberClopens ha hb hab)

/-- On a compact space, the clopen fibers over `c.range_finite.toFinset` cover `Set.univ`. -/
theorem biUnion_toFinset_range_fiberClopens [CompactSpace X] (c : LocallyConstant X α) :
    (⋃ a ∈ c.range_finite.toFinset, (c.fiberClopens a : Set X)) = Set.univ := by
  rw [← Clopens.coe_finset_sup, c.finset_sup_fiberClopens, Clopens.coe_top]

end FiberPartition

end LocallyConstant

namespace MulAction

section TopologicallyFree

/-- An action of a group `G` on a topological space `X` is topologically free if for every
non-identity element `g ≠ 1`, the fixed-point set `MulAction.fixedBy X g` has empty interior. -/
class IsTopologicallyFree (G X : Type*) [Group G] [TopologicalSpace X] [MulAction G X] :
    Prop where
  /-- Every non-identity group element fixes a set with empty interior. -/
  interior_fixedBy_eq_empty : ∀ g : G, g ≠ 1 → interior (MulAction.fixedBy X g) = ∅

/-- Under a topologically free action, every `g ≠ 1` has fixed-point set with empty interior. -/
theorem interior_fixedBy_eq_empty {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
    [IsTopologicallyFree G X] {g : G} (hg : g ≠ 1) :
    interior (fixedBy X g) = ∅ :=
  IsTopologicallyFree.interior_fixedBy_eq_empty g hg

/-- Characterization of `MulAction.IsTopologicallyFree` in terms of fixed-point interiors. -/
theorem isTopologicallyFree_iff {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X] :
    IsTopologicallyFree G X ↔ ∀ g : G, g ≠ 1 → interior (fixedBy X g) = ∅ :=
  ⟨fun h ↦ h.interior_fixedBy_eq_empty, fun h ↦ ⟨h⟩⟩

/-- Every free action (`IsCancelSMul G X`) is topologically free because `fixedBy X g = ∅` for
all `g ≠ 1`. -/
instance instIsTopologicallyFreeOfIsCancelSMul {G X : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] [IsCancelSMul G X] : IsTopologicallyFree G X where
  interior_fixedBy_eq_empty g hg := by
    have hfix : fixedBy X g = ∅ := by
      ext x
      simp only [mem_fixedBy, Set.mem_empty_iff_false, iff_false]
      exact fun hx ↦ hg (IsCancelSMul.eq_one_of_smul hx)
    rw [hfix, interior_empty]

/-- Positive witness on `[Nontrivial ℤ]`: translation of `Multiplicative ℤ` on discrete `ℤ` is
topologically free. -/
instance instIsTopologicallyFreeMultiplicativeInt :
    IsTopologicallyFree (Multiplicative ℤ) ℤ where
  interior_fixedBy_eq_empty g hg := by
    have hfix : fixedBy ℤ g = ∅ := by
      ext x
      simp only [mem_fixedBy, Set.mem_empty_iff_false, iff_false]
      intro hx
      have hadd : Multiplicative.toAdd g + x = x := hx
      have hg0 : Multiplicative.toAdd g = 0 := by omega
      exact hg (Multiplicative.toAdd.injective hg0)
    rw [hfix, interior_empty]

/-- Negative witness on `[Nontrivial (Fin 3)]`: the cyclic subgroup generated by swapping `0` and
`1` on discrete `Fin 3` fixes `2` on an open singleton, hence is not topologically free. -/
theorem not_isTopologicallyFree_zpowers_swap_fin_three :
    ¬ IsTopologicallyFree (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) (Fin 3) := by
  intro h
  let g : Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) :=
    ⟨Equiv.swap (0 : Fin 3) 1, Subgroup.mem_zpowers _⟩
  have hg : g ≠ 1 := by
    intro hg1
    have h0 : (g : Equiv.Perm (Fin 3)) 0 = (1 : Equiv.Perm (Fin 3)) 0 :=
      congr(($hg1 : Equiv.Perm (Fin 3)) 0)
    simp [g] at h0
  have hmem : (2 : Fin 3) ∈ interior (fixedBy (Fin 3) g) := by
    rw [(isOpen_discrete _).interior_eq, mem_fixedBy]
    decide
  rw [interior_fixedBy_eq_empty hg] at hmem
  exact Set.notMem_empty _ hmem

end TopologicallyFree

section OrbitCocycleDefs

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]

/-- A locally constant map `c : LocallyConstant X G` is an orbit cocycle for `φ : X ≃ₜ X` if
`φ x = c x • x` for every `x : X`. -/
def IsOrbitCocycle (c : LocallyConstant X G) (φ : X ≃ₜ X) : Prop :=
  ∀ x : X, φ x = c x • x

/-- Definitional unfolding of `MulAction.IsOrbitCocycle`. -/
theorem isOrbitCocycle_def (c : LocallyConstant X G) (φ : X ≃ₜ X) :
    IsOrbitCocycle c φ = ∀ x : X, φ x = c x • x := by
  rfl

/-- Characterization of `MulAction.IsOrbitCocycle` by pointwise equality `φ x = c x • x`. -/
@[simp, grind =]
theorem isOrbitCocycle_iff {c : LocallyConstant X G} {φ : X ≃ₜ X} :
    IsOrbitCocycle c φ ↔ ∀ x : X, φ x = c x • x :=
  Iff.rfl

/-- The constant map `1` is an orbit cocycle for the identity homeomorphism `1`. -/
theorem IsOrbitCocycle.one : IsOrbitCocycle (1 : LocallyConstant X G) (1 : X ≃ₜ X) :=
  fun x ↦ by simp

/-- The cocycle product `c.comap ψ * d` is an orbit cocycle for the composition `φ * ψ`. -/
theorem IsOrbitCocycle.mul {c d : LocallyConstant X G} {φ ψ : X ≃ₜ X}
    (hc : IsOrbitCocycle c φ) (hd : IsOrbitCocycle d ψ) :
    IsOrbitCocycle (c.comap ψ.toContinuousMap * d) (φ * ψ) := fun x ↦ by
  calc
    (φ * ψ) x = φ (ψ x) := rfl
    _ = c (ψ x) • (d x • x) := by rw [hc (ψ x), hd x]
    _ = (c (ψ x) * d x) • x := (mul_smul (c (ψ x)) (d x) x).symm
    _ = ((c.comap ψ.toContinuousMap * d) x) • x := rfl

/-- The pulled-back inverse `(c.comap φ.symm.toContinuousMap)⁻¹` is an orbit cocycle for `φ⁻¹`. -/
theorem IsOrbitCocycle.inv {c : LocallyConstant X G} {φ : X ≃ₜ X}
    (hc : IsOrbitCocycle c φ) :
    IsOrbitCocycle (c.comap φ.symm.toContinuousMap)⁻¹ φ⁻¹ := fun x ↦ by
  have hx : φ (φ.symm x) = c (φ.symm x) • φ.symm x := hc (φ.symm x)
  rw [φ.apply_symm_apply] at hx
  calc
    (φ⁻¹ : X ≃ₜ X) x = φ.symm x := rfl
    _ = (c (φ.symm x))⁻¹ • (c (φ.symm x) • φ.symm x) := (inv_smul_smul _ _).symm
    _ = ((c.comap φ.symm.toContinuousMap)⁻¹ x) • x := by rw [← hx]; rfl

/-- Constant cocycle `LocallyConstant.const X g` witnesses `Homeomorph.smul g`. -/
theorem IsOrbitCocycle.smul [ContinuousConstSMul G X] (g : G) :
    IsOrbitCocycle (LocallyConstant.const X g) (Homeomorph.smul g) :=
  fun _ ↦ rfl

/-- On the clopen fiber `c.fiberClopens g`, any homeomorphism with orbit cocycle `c` acts as
scalar multiplication by `g`. -/
theorem IsOrbitCocycle.apply_of_mem_fiberClopens {c : LocallyConstant X G} {φ : X ≃ₜ X}
    (hc : IsOrbitCocycle c φ) {g : G} {x : X} (hx : x ∈ c.fiberClopens g) :
    φ x = g • x := by
  rw [hc x, LocallyConstant.mem_fiberClopens.mp hx]

/-- Image of a clopen fiber `c.fiberClopens g` under `φ` equals `g • (c.fiberClopens g : Set X)`. -/
theorem IsOrbitCocycle.image_fiberClopens {c : LocallyConstant X G} {φ : X ≃ₜ X}
    (hc : IsOrbitCocycle c φ) (g : G) :
    φ '' (c.fiberClopens g : Set X) = g • (c.fiberClopens g : Set X) := by
  ext y
  simp only [Set.mem_image, SetLike.mem_coe, Set.mem_smul_set]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, ?_⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, ?_⟩⟩
  · rwa [hc.apply_of_mem_fiberClopens hx] at hxy
  · rwa [hc.apply_of_mem_fiberClopens hx]

/-- Under a topologically free action, the locally constant orbit cocycle of a homeomorphism is
unique. -/
theorem IsOrbitCocycle.eq_of_isTopologicallyFree [IsTopologicallyFree G X]
    {c c' : LocallyConstant X G} {φ : X ≃ₜ X}
    (hc : IsOrbitCocycle c φ) (hc' : IsOrbitCocycle c' φ) : c = c' := by
  ext x₀
  by_contra hne
  let V : Set X := c ⁻¹' {c x₀} ∩ c' ⁻¹' {c' x₀}
  have hV_open : IsOpen V :=
    (c.isLocallyConstant.isOpen_fiber (c x₀)).inter (c'.isLocallyConstant.isOpen_fiber (c' x₀))
  have hx₀ : x₀ ∈ V := ⟨rfl, rfl⟩
  have hγ : (c' x₀)⁻¹ * c x₀ ≠ 1 := by
    intro h1
    exact hne (inv_mul_eq_one.mp h1).symm
  have hV_sub : V ⊆ fixedBy X ((c' x₀)⁻¹ * c x₀) := by
    rintro x ⟨hcx, hc'x⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hcx hc'x
    have hsmul : c x₀ • x = c' x₀ • x := by
      rw [← hcx, ← hc x, hc' x, hc'x]
    rw [mem_fixedBy, mul_smul, hsmul, inv_smul_smul]
  have hmem : x₀ ∈ interior (fixedBy X ((c' x₀)⁻¹ * c x₀)) :=
    mem_interior.mpr ⟨V, hV_sub, hV_open, hx₀⟩
  rw [interior_fixedBy_eq_empty hγ] at hmem
  exact Set.notMem_empty _ hmem

end OrbitCocycleDefs

/-- Negative witness on `[Nontrivial ℤ]`: the constant cocycle `1` is not an orbit cocycle for the
unit translation `Homeomorph.addRight 1` on discrete `ℤ`. -/
theorem not_isOrbitCocycle_one_addRight_int :
    ¬ IsOrbitCocycle (1 : LocallyConstant ℤ (Multiplicative ℤ)) (Homeomorph.addRight (1 : ℤ)) :=
  fun h ↦ by
    have h0 := h 0
    simp at h0

section TopologicalFullGroup

/-- The topological full group of an action of `G` on `X`, consisting of all homeomorphisms
`φ : X ≃ₜ X` that admit a locally constant orbit cocycle `c : LocallyConstant X G`. -/
def topologicalFullGroup (G X : Type*) [Group G] [TopologicalSpace X] [MulAction G X] :
    Subgroup (X ≃ₜ X) where
  carrier := {φ : X ≃ₜ X | ∃ c : LocallyConstant X G, IsOrbitCocycle c φ}
  one_mem' := ⟨1, IsOrbitCocycle.one⟩
  mul_mem' := fun ⟨c, hc⟩ ⟨d, hd⟩ ↦ ⟨c.comap _ * d, hc.mul hd⟩
  inv_mem' := fun ⟨c, hc⟩ ↦ ⟨(c.comap _)⁻¹, hc.inv⟩

/-- Carrier set of `MulAction.topologicalFullGroup`. -/
theorem topologicalFullGroup_def (G X : Type*) [Group G] [TopologicalSpace X] [MulAction G X] :
    (topologicalFullGroup G X : Set (X ≃ₜ X)) =
      {φ : X ≃ₜ X | ∃ c : LocallyConstant X G, IsOrbitCocycle c φ} := by
  rfl

/-- Membership characterization for `MulAction.topologicalFullGroup G X`. -/
@[simp, grind =]
theorem mem_topologicalFullGroup_iff {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
    {φ : X ≃ₜ X} :
    φ ∈ topologicalFullGroup G X ↔ ∃ c : LocallyConstant X G, IsOrbitCocycle c φ :=
  Iff.rfl

/-- Canonical group homomorphism embedding `G` into `MulAction.topologicalFullGroup G X` via
`g ↦ Homeomorph.smul g`. -/
def toTopologicalFullGroup {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] : G →* topologicalFullGroup G X where
  toFun g := ⟨Homeomorph.smul g, ⟨LocallyConstant.const X g, IsOrbitCocycle.smul g⟩⟩
  map_one' := Subtype.ext <| Homeomorph.ext fun x ↦ one_smul G x
  map_mul' g h := Subtype.ext <| Homeomorph.ext fun x ↦ mul_smul g h x

/-- Underlying homeomorphism of `MulAction.toTopologicalFullGroup g`. -/
theorem toTopologicalFullGroup_def {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (g : G) :
    (toTopologicalFullGroup (X := X) g : X ≃ₜ X) = Homeomorph.smul g := by
  rfl

/-- Pointwise evaluation of `MulAction.toTopologicalFullGroup g` as scalar multiplication. -/
@[simp, grind =]
theorem coe_toTopologicalFullGroup_apply {G X : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (g : G) (x : X) :
    ((toTopologicalFullGroup (X := X) g : X ≃ₜ X) x) = g • x := by
  rfl

/-- Negative witness on `[Nontrivial (Fin 3)]`: swapping `0` and `2` on discrete `Fin 3` does not
belong to the topological full group of `Subgroup.zpowers (Equiv.swap 0 1)` because `2` is fixed
by the entire group. -/
theorem not_mem_topologicalFullGroup_zpowers_swap_fin_three :
    (Equiv.swap (0 : Fin 3) 2).toHomeomorphOfDiscrete ∉
      topologicalFullGroup (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) (Fin 3) := by
  rintro ⟨c, hc⟩
  have h2 := hc 2
  rcases hc2 : c 2 with ⟨g, hg⟩
  rw [hc2] at h2
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  have hnat : ∀ k : ℕ, (Equiv.swap (0 : Fin 3) 1 ^ k) 2 = 2 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      decide
  have hfix : (Equiv.swap (0 : Fin 3) 1 ^ n) 2 = 2 := by
    cases n with
    | ofNat k => exact hnat k
    | negSucc k =>
      rw [zpow_negSucc, Equiv.Perm.inv_eq_iff_eq]
      exact (hnat (k + 1)).symm
  simp only [Equiv.toHomeomorphOfDiscrete, Equiv.coe_toHomeomorph, Subgroup.mk_smul,
    Equiv.Perm.smul_def, hfix] at h2
  exact absurd h2 (by decide)

end TopologicalFullGroup

section UniqueOrbitCocycle

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [IsTopologicallyFree G X]

/-- Existence and uniqueness of the locally constant orbit cocycle of `φ ∈ topologicalFullGroup G X`
under a topologically free action. -/
theorem existsUnique_isOrbitCocycle (φ : topologicalFullGroup G X) :
    ∃! c : LocallyConstant X G, IsOrbitCocycle c (φ : X ≃ₜ X) :=
  existsUnique_of_exists_of_unique φ.property fun _ _ ↦ IsOrbitCocycle.eq_of_isTopologicallyFree

/-- The unique locally constant orbit cocycle associated to an element of
`MulAction.topologicalFullGroup G X` when the action of `G` on `X` is topologically free. -/
noncomputable def orbitCocycle (φ : topologicalFullGroup G X) : LocallyConstant X G :=
  (existsUnique_isOrbitCocycle φ).choose

/-- `MulAction.orbitCocycle φ` is an orbit cocycle for `(φ : X ≃ₜ X)`. -/
theorem orbitCocycle_spec (φ : topologicalFullGroup G X) :
    IsOrbitCocycle (orbitCocycle φ) (φ : X ≃ₜ X) :=
  (existsUnique_isOrbitCocycle φ).choose_spec.1

/-- Acting by `MulAction.orbitCocycle φ x` reproduces `(φ : X ≃ₜ X) x`. -/
@[simp, grind =]
theorem orbitCocycle_smul (φ : topologicalFullGroup G X) (x : X) :
    orbitCocycle φ x • x = (φ : X ≃ₜ X) x :=
  (orbitCocycle_spec φ x).symm

/-- Uniqueness characterization of `MulAction.orbitCocycle φ`. -/
theorem orbitCocycle_eq_iff {φ : topologicalFullGroup G X} {c : LocallyConstant X G} :
    orbitCocycle φ = c ↔ IsOrbitCocycle c (φ : X ≃ₜ X) :=
  (existsUnique_isOrbitCocycle φ).choose_eq_iff

/-- The orbit cocycle of the identity element `1` is the constant map `1`. -/
@[simp, grind =]
theorem orbitCocycle_one : orbitCocycle (1 : topologicalFullGroup G X) = 1 :=
  orbitCocycle_eq_iff.mpr IsOrbitCocycle.one

/-- Point-free `1`-cocycle identity for `MulAction.orbitCocycle` on a product. -/
theorem orbitCocycle_mul_eq (φ ψ : topologicalFullGroup G X) :
    orbitCocycle (φ * ψ) =
      (orbitCocycle φ).comap (ψ : X ≃ₜ X).toContinuousMap * orbitCocycle ψ :=
  orbitCocycle_eq_iff.mpr ((orbitCocycle_spec φ).mul (orbitCocycle_spec ψ))

/-- Pointwise `1`-cocycle identity for `MulAction.orbitCocycle` on a product. -/
@[simp, grind =]
theorem orbitCocycle_mul (φ ψ : topologicalFullGroup G X) (x : X) :
    orbitCocycle (φ * ψ) x = orbitCocycle φ ((ψ : X ≃ₜ X) x) * orbitCocycle ψ x :=
  congr($(orbitCocycle_mul_eq φ ψ) x)

/-- Point-free inversion identity for `MulAction.orbitCocycle`. -/
theorem orbitCocycle_inv_eq (φ : topologicalFullGroup G X) :
    orbitCocycle φ⁻¹ = ((orbitCocycle φ).comap (φ : X ≃ₜ X).symm.toContinuousMap)⁻¹ :=
  orbitCocycle_eq_iff.mpr (orbitCocycle_spec φ).inv

/-- Pointwise inversion identity for `MulAction.orbitCocycle`. -/
theorem orbitCocycle_inv (φ : topologicalFullGroup G X) (x : X) :
    orbitCocycle φ⁻¹ x = (orbitCocycle φ ((φ : X ≃ₜ X).symm x))⁻¹ :=
  congr($(orbitCocycle_inv_eq φ) x)

/-- The orbit cocycle of `MulAction.toTopologicalFullGroup g` is constantly `g`. -/
@[simp, grind =]
theorem orbitCocycle_toTopologicalFullGroup [ContinuousConstSMul G X] (g : G) (x : X) :
    orbitCocycle (toTopologicalFullGroup g) x = g := by
  have h : orbitCocycle (toTopologicalFullGroup (X := X) g) = LocallyConstant.const X g :=
    orbitCocycle_eq_iff.mpr (IsOrbitCocycle.smul g)
  exact congr($h x)

end UniqueOrbitCocycle

section MeasurePreserving

private lemma measure_inter_biUnion_finset {α X : Type*} [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) (s : Finset α) (U : α → Set X)
    (hdisj : (s : Set α).PairwiseDisjoint U) (hmeas : ∀ a ∈ s, MeasurableSet (U a))
    (B : Set X) :
    μ (B ∩ ⋃ a ∈ s, U a) = ∑ a ∈ s, μ (U a ∩ B) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have hdisj_t : (t : Set α).PairwiseDisjoint U :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a t))
    have hmeas_t : ∀ b ∈ t, MeasurableSet (U b) :=
      fun b hb ↦ hmeas b (Finset.mem_insert_of_mem hb)
    have hmeas_a : MeasurableSet (U a) := hmeas a (Finset.mem_insert_self a t)
    have hdisj_a : Disjoint (U a) (⋃ b ∈ t, U b) := by
      refine Set.disjoint_iUnion₂_right.mpr fun b hb ↦ ?_
      exact hdisj (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hb)
        (fun h ↦ hat (h ▸ hb))
    rw [Finset.set_biUnion_insert, Finset.sum_insert hat, ← ih hdisj_t hmeas_t,
      ← MeasureTheory.measure_inter_add_sdiff (B ∩ (U a ∪ ⋃ b ∈ t, U b)) hmeas_a]
    congr 2
    · ext x
      simp only [Set.mem_inter_iff, Set.mem_union]
      tauto
    · ext x
      simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union]
      refine ⟨fun ⟨⟨hxB, hxu⟩, hxna⟩ ↦ ⟨hxB, hxu.resolve_left hxna⟩,
        fun ⟨hxB, hxt⟩ ↦ ⟨⟨hxB, Or.inr hxt⟩, Set.disjoint_right.mp hdisj_a hxt⟩⟩

/-- On a compact `[OpensMeasurableSpace X]`, any homeomorphism admitting a locally constant orbit
cocycle preserves the outer/preimage measure of every set under any `G`-invariant measure. -/
theorem IsOrbitCocycle.measure_preimage {G X : Type*} [Group G] [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [MulAction G X]
    {μ : MeasureTheory.Measure X} [MeasureTheory.SMulInvariantMeasure G X μ]
    {c : LocallyConstant X G} {φ : X ≃ₜ X} (hc : IsOrbitCocycle c φ) (B : Set X) :
    μ (φ ⁻¹' B) = μ B := by
  let F : Finset G := c.range_finite.toFinset
  let U : G → Set X := fun g ↦ (c.fiberClopens g : Set X)
  have hU_meas : ∀ g ∈ F, MeasurableSet (U g) := fun g _ ↦ (c.fiberClopens g).isOpen.measurableSet
  have hU_disj : (F : Set G).PairwiseDisjoint U :=
    c.pairwiseDisjoint_coe_fiberClopens.subset (Set.subset_univ _)
  have hU_univ : (⋃ g ∈ F, U g) = Set.univ := c.biUnion_toFinset_range_fiberClopens
  have himg_meas : ∀ g ∈ F, MeasurableSet (φ '' U g) := fun g _ ↦ by
    rw [φ.image_eq_preimage_symm]
    exact ((c.fiberClopens g).isOpen.preimage φ.symm.continuous).measurableSet
  have himg_disj : (F : Set G).PairwiseDisjoint fun g ↦ φ '' U g := by
    intro g₁ hg₁ g₂ hg₂ hne
    change Disjoint (φ '' U g₁) (φ '' U g₂)
    rw [φ.image_eq_preimage_symm, φ.image_eq_preimage_symm]
    exact (hU_disj hg₁ hg₂ hne).preimage φ.symm
  have himg_univ : (⋃ g ∈ F, φ '' U g) = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
    refine ⟨c (φ.symm y), (c.range_finite.mem_toFinset).mpr ⟨φ.symm y, rfl⟩, φ.symm y, ?_,
      φ.apply_symm_apply y⟩
    exact LocallyConstant.mem_fiberClopens.mpr rfl
  have h1 : μ (φ ⁻¹' B) = ∑ g ∈ F, μ (U g ∩ φ ⁻¹' B) := by
    calc
      μ (φ ⁻¹' B) = μ (φ ⁻¹' B ∩ ⋃ g ∈ F, U g) := by rw [hU_univ, Set.inter_univ]
      _ = ∑ g ∈ F, μ (U g ∩ φ ⁻¹' B) := measure_inter_biUnion_finset μ F U hU_disj hU_meas _
  have h2 : μ B = ∑ g ∈ F, μ (φ '' U g ∩ B) := by
    calc
      μ B = μ (B ∩ ⋃ g ∈ F, φ '' U g) := by rw [himg_univ, Set.inter_univ]
      _ = ∑ g ∈ F, μ (φ '' U g ∩ B) :=
        measure_inter_biUnion_finset μ F (fun g ↦ φ '' U g) himg_disj himg_meas _
  rw [h1, h2]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hset : (g • ·) ⁻¹' (φ '' U g ∩ B) = U g ∩ φ ⁻¹' B := by
    ext x
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_image]
    refine ⟨fun ⟨⟨y, hyU, hyx⟩, hgxB⟩ ↦ ?_, fun ⟨hxU, hφxB⟩ ↦ ?_⟩
    · rw [hc.apply_of_mem_fiberClopens hyU] at hyx
      have hy_eq : y = x := MulAction.injective g hyx
      subst hy_eq
      rw [hc.apply_of_mem_fiberClopens hyU]
      exact ⟨hyU, hgxB⟩
    · have hφx : φ x = g • x := hc.apply_of_mem_fiberClopens hxU
      exact ⟨⟨x, hxU, hφx⟩, hφx ▸ hφxB⟩
  rw [← hset, MeasureTheory.measure_preimage_smul]

/-- Every element of `MulAction.topologicalFullGroup G X` on a compact `[OpensMeasurableSpace X]`
preserves preimage measures under any `G`-invariant measure. -/
theorem measure_preimage_of_mem_topologicalFullGroup {G X : Type*} [Group G]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MulAction G X] {μ : MeasureTheory.Measure X} [MeasureTheory.SMulInvariantMeasure G X μ]
    {φ : X ≃ₜ X} (hφ : φ ∈ topologicalFullGroup G X) (B : Set X) :
    μ (φ ⁻¹' B) = μ B := by
  rcases hφ with ⟨c, hc⟩
  exact hc.measure_preimage B

/-- Every element of `MulAction.topologicalFullGroup G X` on a compact `[OpensMeasurableSpace X]`
preserves image measures under any `G`-invariant measure. -/
theorem measure_image_of_mem_topologicalFullGroup {G X : Type*} [Group G]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MulAction G X] {μ : MeasureTheory.Measure X} [MeasureTheory.SMulInvariantMeasure G X μ]
    {φ : X ≃ₜ X} (hφ : φ ∈ topologicalFullGroup G X) (B : Set X) :
    μ (φ '' B) = μ B := by
  rw [φ.image_eq_preimage_symm]
  exact measure_preimage_of_mem_topologicalFullGroup ((topologicalFullGroup G X).inv_mem hφ) B

/-- Any `G`-invariant measure on a compact `[OpensMeasurableSpace X]` is invariant under the action
of `MulAction.topologicalFullGroup G X`. -/
instance instSMulInvariantMeasureTopologicalFullGroup {G X : Type*} [Group G]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MulAction G X] {μ : MeasureTheory.Measure X} [MeasureTheory.SMulInvariantMeasure G X μ] :
    MeasureTheory.SMulInvariantMeasure (topologicalFullGroup G X) X μ where
  measure_preimage_smul φ B _ := measure_preimage_of_mem_topologicalFullGroup φ.property B

/-- Any homeomorphism admitting a locally constant orbit cocycle on a compact Borel space is
measure-preserving for every `G`-invariant measure. -/
theorem IsOrbitCocycle.measurePreserving {G X : Type*} [Group G] [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [MulAction G X]
    {μ : MeasureTheory.Measure X} [MeasureTheory.SMulInvariantMeasure G X μ]
    {c : LocallyConstant X G} {φ : X ≃ₜ X} (hc : IsOrbitCocycle c φ) :
    MeasureTheory.MeasurePreserving φ μ μ where
  measurable := φ.continuous.measurable
  map_eq := MeasureTheory.Measure.ext fun B hB ↦ by
    rw [MeasureTheory.Measure.map_apply φ.continuous.measurable hB, hc.measure_preimage B]

/-- Every element of `MulAction.topologicalFullGroup G X` on a compact Borel space preserves any
`G`-invariant measure on `X`. -/
theorem measurePreserving_of_mem_topologicalFullGroup {G X : Type*} [Group G]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] {μ : MeasureTheory.Measure X} [MeasureTheory.SMulInvariantMeasure G X μ]
    {φ : X ≃ₜ X} (hφ : φ ∈ topologicalFullGroup G X) :
    MeasureTheory.MeasurePreserving φ μ μ := by
  rcases hφ with ⟨c, hc⟩
  exact hc.measurePreserving

/-- Every element of `MulAction.topologicalFullGroup G X` on a compact `[OpensMeasurableSpace X]`
with `[MeasurableConstSMul G X]` is measurable and preserves any `G`-invariant measure on `X`. -/
theorem measurePreserving_of_mem_topologicalFullGroup_of_measurableConstSMul {G X : Type*}
    [Group G] [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MulAction G X] [MeasurableConstSMul G X] {μ : MeasureTheory.Measure X}
    [MeasureTheory.SMulInvariantMeasure G X μ] {φ : X ≃ₜ X}
    (hφ : φ ∈ topologicalFullGroup G X) :
    MeasureTheory.MeasurePreserving φ μ μ := by
  rcases hφ with ⟨c, hc⟩
  have hmeas : Measurable φ := fun B hB ↦ by
    have hpre : φ ⁻¹' B =
        ⋃ g ∈ c.range_finite.toFinset, (c.fiberClopens g : Set X) ∩ (g • ·) ⁻¹' B := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.Finite.mem_toFinset, Set.mem_range,
        Set.mem_inter_iff, SetLike.mem_coe, LocallyConstant.mem_fiberClopens]
      exact ⟨fun hφx ↦ ⟨c x, ⟨x, rfl⟩, rfl, hc x ▸ hφx⟩,
        fun ⟨g, _, hcx, hgx⟩ ↦ by rwa [hc x, hcx]⟩
    rw [hpre]
    exact Finset.measurableSet_biUnion _ fun g _ ↦
      (c.fiberClopens g).isOpen.measurableSet.inter (measurable_const_smul g hB)
  exact ⟨hmeas, MeasureTheory.Measure.ext fun B hB ↦ by
    rw [MeasureTheory.Measure.map_apply hmeas hB, hc.measure_preimage B]⟩

/-- Counterexample on `Fin 4` (`[Nontrivial (Fin 4)]`): `[OpensMeasurableSpace X]` alone (without
`[BorelSpace X]` or `[MeasurableConstSMul G X]`) does not imply that elements of
`MulAction.topologicalFullGroup G X` on a compact space satisfy
`MeasureTheory.MeasurePreserving`, even for a probability measure and continuous group action. -/
theorem exists_opensMeasurableSpace_not_measurePreserving_of_mem_topologicalFullGroup :
    ∃ (τ : TopologicalSpace (Fin 4)) (m : MeasurableSpace (Fin 4))
      (μ : @MeasureTheory.Measure (Fin 4) m)
      (φ : @Homeomorph (Fin 4) (Fin 4) τ τ),
      @CompactSpace (Fin 4) τ ∧
        @OpensMeasurableSpace (Fin 4) τ m ∧
        @ContinuousConstSMul (Subgroup.zpowers (Equiv.swap (0 : Fin 4) 1)) (Fin 4) τ _ ∧
        μ Set.univ = 1 ∧
        @MeasureTheory.SMulInvariantMeasure
          (Subgroup.zpowers (Equiv.swap (0 : Fin 4) 1)) (Fin 4) _ m μ ∧
        φ ∈ @topologicalFullGroup
          (Subgroup.zpowers (Equiv.swap (0 : Fin 4) 1)) (Fin 4) _ τ _ ∧
        ¬ @MeasureTheory.MeasurePreserving (Fin 4) (Fin 4) m m φ μ μ := by
  classical
  let τ : TopologicalSpace (Fin 4) :=
    { IsOpen := fun s ↦ s = ∅ ∨ s = Set.univ
      isOpen_univ := Or.inr rfl
      isOpen_inter := by rintro s t (rfl | rfl) (rfl | rfl) <;> simp
      isOpen_sUnion := fun S hS ↦ by
        by_cases h : Set.univ ∈ S
        · exact Or.inr (Set.eq_univ_of_univ_subset (Set.subset_sUnion_of_mem h))
        · refine Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun x ⟨s, hsS, hxs⟩ ↦ ?_)
          rcases hS s hsS with rfl | rfl
          · exact hxs
          · exact h hsS }
  let m : MeasurableSpace (Fin 4) :=
    { MeasurableSet' := fun s ↦ ((1 : Fin 4) ∈ s ↔ (2 : Fin 4) ∈ s)
      measurableSet_empty := by simp
      measurableSet_compl := fun s hs ↦ not_iff_not.mpr hs
      measurableSet_iUnion := fun f hf ↦ by simp [exists_congr hf] }
  let μ : @MeasureTheory.Measure (Fin 4) m := @MeasureTheory.Measure.dirac (Fin 4) m 3
  let s3c : Set (Fin 4) := ({(3 : Fin 4)} : Set (Fin 4))ᶜ
  have hbij_cont : ∀ e : Fin 4 ≃ Fin 4, @Continuous (Fin 4) (Fin 4) τ τ e := fun e ↦
    { isOpen_preimage := fun s hs ↦ by rcases hs with rfl | rfl <;> simp [τ] }
  let φ : @Homeomorph (Fin 4) (Fin 4) τ τ :=
    { toEquiv := Equiv.swap (0 : Fin 4) 1
      continuous_toFun := hbij_cont _
      continuous_invFun := hbij_cont (Equiv.swap (0 : Fin 4) 1).symm }
  have hcomp : @CompactSpace (Fin 4) τ := @Finite.compactSpace (Fin 4) τ _
  have hopens : @OpensMeasurableSpace (Fin 4) τ m := by
    refine @OpensMeasurableSpace.mk (Fin 4) τ m ?_
    refine MeasurableSpace.generateFrom_le fun s hs ↦ ?_
    rcases hs with rfl | rfl <;> simp [m]
  have hcont : @ContinuousConstSMul (Subgroup.zpowers (Equiv.swap (0 : Fin 4) 1)) (Fin 4) τ _ :=
    { continuous_const_smul := fun g ↦ hbij_cont (MulAction.toPerm g) }
  have hprob : μ Set.univ = 1 :=
    @MeasureTheory.Measure.dirac_apply_of_mem (Fin 4) m Set.univ 3 trivial
  have hmeas3c : @MeasurableSet (Fin 4) m s3c :=
    show (1 : Fin 4) ∈ s3c ↔ (2 : Fin 4) ∈ s3c by simp [s3c]
  have hμ_eval : ∀ t : Set (Fin 4), μ t = if (3 : Fin 4) ∈ t then 1 else 0 := by
    intro t
    split_ifs with h3
    · exact @MeasureTheory.Measure.dirac_apply_of_mem (Fin 4) m t 3 h3
    · refine nonpos_iff_eq_zero.mp ?_
      calc
        μ t ≤ μ s3c := MeasureTheory.measure_mono fun x hxt hx3 ↦
          h3 (Set.mem_singleton_iff.mp hx3 ▸ hxt)
        _ = 0 := by
          rw [@MeasureTheory.Measure.dirac_apply' (Fin 4) m s3c 3 hmeas3c]
          simp [s3c]
  have hfix3 : ∀ g : Subgroup.zpowers (Equiv.swap (0 : Fin 4) 1), g • (3 : Fin 4) = 3 := by
    rintro ⟨g, hg⟩
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    have hnat : ∀ k : ℕ, (Equiv.swap (0 : Fin 4) 1 ^ k) 3 = 3 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih]
        decide
    cases n with
    | ofNat k => exact hnat k
    | negSucc k =>
      change (Equiv.swap (0 : Fin 4) 1 ^ Int.negSucc k) 3 = 3
      rw [zpow_negSucc, Equiv.Perm.inv_eq_iff_eq]
      exact (hnat (k + 1)).symm
  have hinv : @MeasureTheory.SMulInvariantMeasure
      (Subgroup.zpowers (Equiv.swap (0 : Fin 4) 1)) (Fin 4) _ m μ :=
    { measure_preimage_smul := fun g s _ ↦ by
        rw [hμ_eval, hμ_eval, Set.mem_preimage, hfix3 g] }
  have hφ_mem : φ ∈ @topologicalFullGroup
      (Subgroup.zpowers (Equiv.swap (0 : Fin 4) 1)) (Fin 4) _ τ _ :=
    ⟨@LocallyConstant.const (Fin 4) _ τ
      ⟨Equiv.swap (0 : Fin 4) 1, Subgroup.mem_zpowers _⟩, fun _ ↦ rfl⟩
  have hnot_mp : ¬ @MeasureTheory.MeasurePreserving (Fin 4) (Fin 4) m m φ μ μ := by
    intro hmp
    have h0 : @MeasurableSet (Fin 4) m ({(0 : Fin 4)} : Set (Fin 4)) :=
      show (1 : Fin 4) ∈ ({(0 : Fin 4)} : Set (Fin 4)) ↔
        (2 : Fin 4) ∈ ({(0 : Fin 4)} : Set (Fin 4)) by decide
    have h1 : @MeasurableSet (Fin 4) m (φ ⁻¹' {(0 : Fin 4)}) := hmp.measurable h0
    have h1_iff : ((1 : Fin 4) ∈ φ ⁻¹' ({(0 : Fin 4)} : Set (Fin 4)) ↔
        (2 : Fin 4) ∈ φ ⁻¹' ({(0 : Fin 4)} : Set (Fin 4))) := h1
    have h1_in : (1 : Fin 4) ∈ φ ⁻¹' ({(0 : Fin 4)} : Set (Fin 4)) :=
      show Equiv.swap (0 : Fin 4) 1 1 = 0 by decide
    have h2_notin : (2 : Fin 4) ∉ φ ⁻¹' ({(0 : Fin 4)} : Set (Fin 4)) :=
      show Equiv.swap (0 : Fin 4) 1 2 ≠ 0 by decide
    exact h2_notin (h1_iff.mp h1_in)
  exact ⟨τ, m, μ, φ, hcomp, hopens, hcont, hprob, hinv, hφ_mem, hnot_mp⟩

end MeasurePreserving

end MulAction

/-- A continuous orbit equivalence between an action of `G` on `X` and an action of `H` on `Y`
consists of a homeomorphism `toHomeomorph : X ≃ₜ Y` together with locally constant forward and
backward orbit cocycles intertwining the two actions orbitwise. -/
structure ContinuousOrbitEquiv (G X H Y : Type*) [Group G] [TopologicalSpace X] [MulAction G X]
    [Group H] [TopologicalSpace Y] [MulAction H Y] extends X ≃ₜ Y where
  /-- Forward locally constant orbit cocycle mapping each `g : G` to `LocallyConstant X H`. -/
  forwardCocycle : G → LocallyConstant X H
  /-- Forward orbit-cocycle identity
  `toHomeomorph (g • x) = forwardCocycle g x • toHomeomorph x`. -/
  map_smul' : ∀ (g : G) (x : X), toHomeomorph (g • x) = forwardCocycle g x • toHomeomorph x
  /-- Backward locally constant orbit cocycle mapping each `δ : H` to `LocallyConstant Y G`. -/
  backwardCocycle : H → LocallyConstant Y G
  /-- Backward orbit-cocycle identity
  `toHomeomorph.symm (δ • y) = backwardCocycle δ y • toHomeomorph.symm y`. -/
  symm_map_smul' :
    ∀ (δ : H) (y : Y), toHomeomorph.symm (δ • y) = backwardCocycle δ y • toHomeomorph.symm y

namespace ContinuousOrbitEquiv

section Basic

variable {G X H Y : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  [Group H] [TopologicalSpace Y] [MulAction H Y]

/-- Extensionality for `ContinuousOrbitEquiv` by its underlying homeomorphism and cocycles. -/
@[ext]
theorem ext {e₁ e₂ : ContinuousOrbitEquiv G X H Y}
    (h : ∀ x, e₁.toHomeomorph x = e₂.toHomeomorph x)
    (hf : ∀ g x, e₁.forwardCocycle g x = e₂.forwardCocycle g x)
    (hb : ∀ δ y, e₁.backwardCocycle δ y = e₂.backwardCocycle δ y) : e₁ = e₂ := by
  rcases e₁ with ⟨h₁, f₁, _, b₁, _⟩
  rcases e₂ with ⟨h₂, f₂, _, b₂, _⟩
  congr
  · exact Homeomorph.ext h
  · ext g x; exact hf g x
  · ext δ y; exact hb δ y

/-- Forward orbit-cocycle identity
`e.toHomeomorph (g • x) = e.forwardCocycle g x • e.toHomeomorph x`. -/
@[simp, grind =]
theorem map_smul (e : ContinuousOrbitEquiv G X H Y) (g : G) (x : X) :
    e.toHomeomorph (g • x) = e.forwardCocycle g x • e.toHomeomorph x :=
  e.map_smul' g x

/-- Backward orbit-cocycle identity for `e.toHomeomorph.symm`. -/
@[simp, grind =]
theorem symm_map_smul (e : ContinuousOrbitEquiv G X H Y) (δ : H) (y : Y) :
    e.toHomeomorph.symm (δ • y) = e.backwardCocycle δ y • e.toHomeomorph.symm y :=
  e.symm_map_smul' δ y

variable (G X) in
/-- Identity continuous orbit equivalence on `(G, X)`. -/
protected def refl : ContinuousOrbitEquiv G X G X where
  toHomeomorph := Homeomorph.refl X
  forwardCocycle g := LocallyConstant.const X g
  map_smul' _ _ := rfl
  backwardCocycle g := LocallyConstant.const X g
  symm_map_smul' _ _ := rfl

/-- Underlying homeomorphism of `ContinuousOrbitEquiv.refl G X`. -/
@[simp, grind =]
theorem refl_toHomeomorph :
    (ContinuousOrbitEquiv.refl G X).toHomeomorph = Homeomorph.refl X := by
  rfl

/-- Forward cocycle of `ContinuousOrbitEquiv.refl G X`. -/
@[simp, grind =]
theorem refl_forwardCocycle (g : G) :
    (ContinuousOrbitEquiv.refl G X).forwardCocycle g = LocallyConstant.const X g := by
  rfl

/-- Backward cocycle of `ContinuousOrbitEquiv.refl G X`. -/
@[simp, grind =]
theorem refl_backwardCocycle (g : G) :
    (ContinuousOrbitEquiv.refl G X).backwardCocycle g = LocallyConstant.const X g := by
  rfl

/-- Inverse of a continuous orbit equivalence, swapping forward and backward cocycles. -/
@[symm]
protected def symm (e : ContinuousOrbitEquiv G X H Y) : ContinuousOrbitEquiv H Y G X where
  toHomeomorph := e.toHomeomorph.symm
  forwardCocycle := e.backwardCocycle
  map_smul' := e.symm_map_smul'
  backwardCocycle := e.forwardCocycle
  symm_map_smul' := e.map_smul'

/-- Underlying homeomorphism of `e.symm`. -/
@[simp, grind =]
theorem symm_toHomeomorph (e : ContinuousOrbitEquiv G X H Y) :
    e.symm.toHomeomorph = e.toHomeomorph.symm := by
  rfl

/-- Forward cocycle of `e.symm` equals the backward cocycle of `e`. -/
@[simp, grind =]
theorem symm_forwardCocycle (e : ContinuousOrbitEquiv G X H Y) (δ : H) :
    e.symm.forwardCocycle δ = e.backwardCocycle δ := by
  rfl

/-- Backward cocycle of `e.symm` equals the forward cocycle of `e`. -/
@[simp, grind =]
theorem symm_backwardCocycle (e : ContinuousOrbitEquiv G X H Y) (g : G) :
    e.symm.backwardCocycle g = e.forwardCocycle g := by
  rfl

/-- Inversion on `ContinuousOrbitEquiv` is involutive. -/
@[simp]
theorem symm_symm (e : ContinuousOrbitEquiv G X H Y) : e.symm.symm = e := by
  rfl

/-- The identity continuous orbit equivalence is self-inverse. -/
@[simp]
theorem refl_symm :
    (ContinuousOrbitEquiv.refl G X).symm = ContinuousOrbitEquiv.refl G X := by
  rfl

end Basic

section Trans

variable {G X H Y K Z L W : Type*}
  [Group G] [TopologicalSpace X] [MulAction G X]
  [Group H] [TopologicalSpace Y] [MulAction H Y]
  [Group K] [TopologicalSpace Z] [MulAction K Z]
  [Group L] [TopologicalSpace W] [MulAction L W]

/-- Composition of two continuous orbit equivalences. -/
@[trans]
protected def trans (e₁ : ContinuousOrbitEquiv G X H Y) (e₂ : ContinuousOrbitEquiv H Y K Z) :
    ContinuousOrbitEquiv G X K Z where
  toHomeomorph := e₁.toHomeomorph.trans e₂.toHomeomorph
  forwardCocycle g :=
    (e₁.forwardCocycle g).bind fun h ↦ (e₂.forwardCocycle h).comap e₁.toHomeomorph.toContinuousMap
  map_smul' g x := by
    simp only [Homeomorph.trans_apply, map_smul, LocallyConstant.bind_apply,
      LocallyConstant.coe_comap, Function.comp_apply, Homeomorph.coe_toContinuousMap]
  backwardCocycle κ :=
    (e₂.backwardCocycle κ).bind fun h ↦
      (e₁.backwardCocycle h).comap e₂.toHomeomorph.symm.toContinuousMap
  symm_map_smul' κ z := by
    simp only [Homeomorph.symm_trans_apply, symm_map_smul, LocallyConstant.bind_apply,
      LocallyConstant.coe_comap, Function.comp_apply, Homeomorph.coe_toContinuousMap]

/-- Underlying homeomorphism of the composition `e₁.trans e₂`. -/
@[simp, grind =]
theorem trans_toHomeomorph (e₁ : ContinuousOrbitEquiv G X H Y)
    (e₂ : ContinuousOrbitEquiv H Y K Z) :
    (e₁.trans e₂).toHomeomorph = e₁.toHomeomorph.trans e₂.toHomeomorph := by
  rfl

/-- Pointwise evaluation of the forward cocycle of `e₁.trans e₂`. -/
@[simp, grind =]
theorem trans_forwardCocycle_apply (e₁ : ContinuousOrbitEquiv G X H Y)
    (e₂ : ContinuousOrbitEquiv H Y K Z) (g : G) (x : X) :
    (e₁.trans e₂).forwardCocycle g x =
      e₂.forwardCocycle (e₁.forwardCocycle g x) (e₁.toHomeomorph x) := by
  rfl

/-- Pointwise evaluation of the backward cocycle of `e₁.trans e₂`. -/
@[simp, grind =]
theorem trans_backwardCocycle_apply (e₁ : ContinuousOrbitEquiv G X H Y)
    (e₂ : ContinuousOrbitEquiv H Y K Z) (κ : K) (z : Z) :
    (e₁.trans e₂).backwardCocycle κ z =
      e₁.backwardCocycle (e₂.backwardCocycle κ z) (e₂.toHomeomorph.symm z) := by
  rfl

/-- Left identity law for `ContinuousOrbitEquiv.trans`. -/
@[simp]
theorem refl_trans (e : ContinuousOrbitEquiv G X H Y) :
    (ContinuousOrbitEquiv.refl G X).trans e = e := by
  ext <;> rfl

/-- Right identity law for `ContinuousOrbitEquiv.trans`. -/
@[simp]
theorem trans_refl (e : ContinuousOrbitEquiv G X H Y) :
    e.trans (ContinuousOrbitEquiv.refl H Y) = e := by
  ext <;> rfl

/-- Inversion reverses composition of continuous orbit equivalences. -/
@[simp]
theorem symm_trans (e₁ : ContinuousOrbitEquiv G X H Y) (e₂ : ContinuousOrbitEquiv H Y K Z) :
    (e₁.trans e₂).symm = e₂.symm.trans e₁.symm := by
  rfl

/-- Associativity of composition for continuous orbit equivalences. -/
theorem trans_assoc (e₁ : ContinuousOrbitEquiv G X H Y) (e₂ : ContinuousOrbitEquiv H Y K Z)
    (e₃ : ContinuousOrbitEquiv K Z L W) :
    (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) := by
  ext <;> rfl

end Trans

section FullGroupIso

variable {G X H Y K Z : Type*}
  [Group G] [TopologicalSpace X] [MulAction G X]
  [Group H] [TopologicalSpace Y] [MulAction H Y]
  [Group K] [TopologicalSpace Z] [MulAction K Z]

/-- Conjugating a homeomorphism `φ` with orbit cocycle `c` by `e : ContinuousOrbitEquiv G X H Y`
yields a homeomorphism with orbit cocycle
`(c.bind e.forwardCocycle).comap e.toHomeomorph.symm.toContinuousMap`. -/
theorem isOrbitCocycle_conj (e : ContinuousOrbitEquiv G X H Y) {c : LocallyConstant X G}
    {φ : X ≃ₜ X} (hc : MulAction.IsOrbitCocycle c φ) :
    MulAction.IsOrbitCocycle
      ((c.bind e.forwardCocycle).comap e.toHomeomorph.symm.toContinuousMap)
      (e.toHomeomorph.symm.trans (φ.trans e.toHomeomorph)) := fun y ↦ by
  simp only [Homeomorph.trans_apply, hc (e.toHomeomorph.symm y), map_smul,
    e.toHomeomorph.apply_symm_apply, LocallyConstant.coe_comap, Function.comp_apply,
    LocallyConstant.bind_apply, Homeomorph.coe_toContinuousMap]

/-- Conjugation by `e.toHomeomorph` restricts to a group isomorphism between the topological full
groups `MulAction.topologicalFullGroup G X` and `MulAction.topologicalFullGroup H Y`. -/
def topologicalFullGroupMulEquiv (e : ContinuousOrbitEquiv G X H Y) :
    MulAction.topologicalFullGroup G X ≃* MulAction.topologicalFullGroup H Y where
  toFun φ :=
    ⟨e.toHomeomorph.symm.trans ((φ : X ≃ₜ X).trans e.toHomeomorph),
      let ⟨c, hc⟩ := φ.property
      ⟨(c.bind e.forwardCocycle).comap e.toHomeomorph.symm.toContinuousMap,
        e.isOrbitCocycle_conj hc⟩⟩
  invFun ψ :=
    ⟨e.toHomeomorph.trans ((ψ : Y ≃ₜ Y).trans e.toHomeomorph.symm),
      let ⟨d, hd⟩ := ψ.property
      ⟨(d.bind e.backwardCocycle).comap e.toHomeomorph.toContinuousMap,
        e.symm.isOrbitCocycle_conj hd⟩⟩
  left_inv φ := Subtype.ext <| Homeomorph.ext fun x ↦ by simp
  right_inv ψ := Subtype.ext <| Homeomorph.ext fun y ↦ by simp
  map_mul' φ₁ φ₂ := Subtype.ext <| Homeomorph.ext fun y ↦ by simp

/-- The inverse of `e.topologicalFullGroupMulEquiv` agrees with the isomorphism induced by
`e.symm`. -/
theorem topologicalFullGroupMulEquiv_symm (e : ContinuousOrbitEquiv G X H Y) :
    e.topologicalFullGroupMulEquiv.symm = e.symm.topologicalFullGroupMulEquiv := by
  rfl

/-- Pointwise evaluation of `e.topologicalFullGroupMulEquiv φ` by conjugation. -/
@[simp, grind =]
theorem coe_topologicalFullGroupMulEquiv_apply (e : ContinuousOrbitEquiv G X H Y)
    (φ : MulAction.topologicalFullGroup G X) (y : Y) :
    ((e.topologicalFullGroupMulEquiv φ : Y ≃ₜ Y) y) =
      e.toHomeomorph ((φ : X ≃ₜ X) (e.toHomeomorph.symm y)) := by
  rfl

/-- Pointwise evaluation of `e.topologicalFullGroupMulEquiv.symm ψ` by inverse conjugation. -/
@[simp, grind =]
theorem coe_topologicalFullGroupMulEquiv_symm_apply (e : ContinuousOrbitEquiv G X H Y)
    (ψ : MulAction.topologicalFullGroup H Y) (x : X) :
    ((e.topologicalFullGroupMulEquiv.symm ψ : X ≃ₜ X) x) =
      e.toHomeomorph.symm ((ψ : Y ≃ₜ Y) (e.toHomeomorph x)) := by
  rfl

/-- The identity continuous orbit equivalence induces `MulEquiv.refl` on the topological full
group. -/
@[simp]
theorem topologicalFullGroupMulEquiv_refl :
    (ContinuousOrbitEquiv.refl G X).topologicalFullGroupMulEquiv =
      MulEquiv.refl (MulAction.topologicalFullGroup G X) := by
  ext φ x
  rfl

/-- `ContinuousOrbitEquiv.topologicalFullGroupMulEquiv` preserves composition. -/
@[simp]
theorem topologicalFullGroupMulEquiv_trans (e₁ : ContinuousOrbitEquiv G X H Y)
    (e₂ : ContinuousOrbitEquiv H Y K Z) :
    (e₁.trans e₂).topologicalFullGroupMulEquiv =
      e₁.topologicalFullGroupMulEquiv.trans e₂.topologicalFullGroupMulEquiv := by
  ext φ z
  rfl

/-- Cocycle transformation formula under conjugation by a continuous orbit equivalence between
topologically free actions. -/
@[simp, grind =]
theorem orbitCocycle_topologicalFullGroupMulEquiv [MulAction.IsTopologicallyFree G X]
    [MulAction.IsTopologicallyFree H Y] (e : ContinuousOrbitEquiv G X H Y)
    (φ : MulAction.topologicalFullGroup G X) (y : Y) :
    MulAction.orbitCocycle (e.topologicalFullGroupMulEquiv φ) y =
      e.forwardCocycle (MulAction.orbitCocycle φ (e.toHomeomorph.symm y))
        (e.toHomeomorph.symm y) := by
  have h : MulAction.orbitCocycle (e.topologicalFullGroupMulEquiv φ) =
      ((MulAction.orbitCocycle φ).bind e.forwardCocycle).comap
        e.toHomeomorph.symm.toContinuousMap :=
    MulAction.orbitCocycle_eq_iff.mpr (e.isOrbitCocycle_conj (MulAction.orbitCocycle_spec φ))
  exact congr($h y)

/-- Inverse cocycle transformation formula under `e.topologicalFullGroupMulEquiv.symm` between
topologically free actions. -/
@[simp, grind =]
theorem orbitCocycle_topologicalFullGroupMulEquiv_symm [MulAction.IsTopologicallyFree G X]
    [MulAction.IsTopologicallyFree H Y] (e : ContinuousOrbitEquiv G X H Y)
    (ψ : MulAction.topologicalFullGroup H Y) (x : X) :
    MulAction.orbitCocycle (e.topologicalFullGroupMulEquiv.symm ψ) x =
      e.backwardCocycle (MulAction.orbitCocycle ψ (e.toHomeomorph x)) (e.toHomeomorph x) :=
  e.symm.orbitCocycle_topologicalFullGroupMulEquiv ψ x

end FullGroupIso

end ContinuousOrbitEquiv

end
