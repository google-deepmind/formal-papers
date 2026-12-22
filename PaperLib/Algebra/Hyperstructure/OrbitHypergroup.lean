module

public import PaperLib.Algebra.Hyperstructure.Basic
public import Mathlib.Data.Nat.Dist
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient

import Mathlib.Algebra.Ring.Int.Units

/-!
# Automorphism-Orbit Canonical Hypergroups and Sign Identification on `ℕ`

For an additive commutative group `G` acted upon by a group `U` of additive automorphisms
(`[DistribMulAction U G]`), the orbit space `MulAction.orbitRel.Quotient U G` carries a canonical
hypergroup structure whose hyperaddition sends the orbits `[x]` and `[y]` to the set of orbits
`{[u • x + v • y] | u, v : U}`, with scalar zero `[0]` and negation `-[x] = [-x]`. When `G = ℤ`
and `U = ℤˣ = {1, -1}` acts by unit multiplication, the orbit space `ℤ / ℤˣ` identifies via
`Int.natAbs` with the sign-identification canonical hypergroup `NatSignHyper` on `ℕ`, where
`⟨m⟩ + ⟨n⟩ = {⟨m + n⟩, ⟨Nat.dist m n⟩}`, `0 = ⟨0⟩`, and `-⟨m⟩ = ⟨m⟩`.

## Main declarations
- `MulAction.orbitQuotientMk`: canonical projection `G → MulAction.orbitRel.Quotient U G`, with
  `MulAction.orbitQuotientMk_surjective`, `MulAction.orbitQuotientMk_eq_iff`, and
  `MulAction.orbitQuotientMk_smul`.
- `MulAction.instZeroOrbitQuotient`, `MulAction.instNegOrbitQuotient`,
  `MulAction.instHyperAddOrbitQuotient`, `MulAction.instCanonicalHypergroupOrbitQuotient`:
  automorphism-orbit `AddCanonicalHypergroup` structure on `MulAction.orbitRel.Quotient U G`,
  characterized by `MulAction.mem_hadd_orbitQuotientMk_iff` and
  `MulAction.mem_hadd_orbitQuotientMk_iff_exists_smul`.
- `MulAction.orbitQuotientInclHom`: surjective `HypergroupInclHom` from `DiscreteHyper G` onto
  `MulAction.orbitRel.Quotient U G`.
- `MulAction.orbitBotHypergroupEquiv`: `HypergroupEquiv` identifying the trivial-subgroup orbit
  quotient `MulAction.orbitRel.Quotient (⊥ : Subgroup U) G` with `DiscreteHyper G` via
  `TauCeti.MulAction.orbitRelQuotientBotEquiv`.
- `NatSignHyper`: type wrapper equipping `ℕ` with its multiplicative `CommMonoidWithZero`
  structure, self-inverse negation `-x = x`, and sign-identification hyperaddition
  `hadd ⟨m⟩ ⟨n⟩ = {⟨m + n⟩, ⟨Nat.dist m n⟩}`, together with `NatSignHyper.equiv` and
  `NatSignHyper.instCanonicalHypergroup`.
- `orbitIntUnits_mk_eq_iff_natAbs_eq`, `orbitIntUnitsHypergroupEquiv`: characterization of
  `ℤˣ`-orbits on `ℤ` by `Int.natAbs` and canonical `HypergroupEquiv` between
  `MulAction.orbitRel.Quotient ℤˣ ℤ` and `NatSignHyper`.
- `NatSignHyper.hadd_one_one`, `NatSignHyper.nontrivial_hadd_one_one`,
  `NatSignHyper.hadd_one_one_ne_univ`, `not_exists_hypergroupHom_orbitQuotientMk_intUnits`:
  genuine multivaluedness and properness of `1 + 1 = {⟨2⟩, 0}` on `NatSignHyper`, and proof that
  the canonical projection `ℤ → ℤ / ℤˣ` is not a good homomorphism.
- `exists_multivalued_canonicalHypergroup`, `exists_multivalued_martyHypergroup`,
  `exists_hypergroupInclHom_not_good`, `exists_not_hypergroupEquiv`: nontrivial multi-valued,
  inclusion-vs-good morphism separation, and non-equivalence witnesses.
-/

@[expose] public section

/-! ### Section 1: Automorphism-Orbit Canonical Hypergroup on `MulAction.orbitRel.Quotient U G` -/

namespace MulAction

section OrbitQuotientMk
variable (U : Type*) {G : Type*} [Group U] [MulAction U G]

/-- Canonical projection `G → MulAction.orbitRel.Quotient U G` sending `x` to its `U`-orbit. -/
def orbitQuotientMk (x : G) : MulAction.orbitRel.Quotient U G := Quotient.mk'' x

/-- Definitional unfolding of `MulAction.orbitQuotientMk`. -/
lemma orbitQuotientMk_def (x : G) :
    orbitQuotientMk U x = (Quotient.mk'' x : MulAction.orbitRel.Quotient U G) := rfl

/-- The canonical orbit projection `MulAction.orbitQuotientMk U` is surjective. -/
theorem orbitQuotientMk_surjective :
    Function.Surjective (orbitQuotientMk U : G → MulAction.orbitRel.Quotient U G) :=
  Quotient.mk''_surjective

end OrbitQuotientMk

section OrbitQuotientMkLemmas
variable {U G : Type*} [Group U] [MulAction U G]

/-- Two elements of `G` project to the same `U`-orbit class if and only if one is a `U`-translate
of the other (`∃ u : U, u • y = x`). -/
@[grind =] theorem orbitQuotientMk_eq_iff {x y : G} :
    orbitQuotientMk U x = orbitQuotientMk U y ↔ ∃ u : U, u • y = x := by
  simp only [orbitQuotientMk_def, Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff]

/-- Acting by any element `u : U` preserves the `U`-orbit quotient class. -/
@[simp, grind =] theorem orbitQuotientMk_smul (u : U) (x : G) :
    orbitQuotientMk U (u • x) = orbitQuotientMk U x :=
  orbitQuotientMk_eq_iff.mpr ⟨u, rfl⟩

end OrbitQuotientMkLemmas

section OrbitCanonicalHypergroup
variable {U G : Type*} [Group U] [AddCommGroup G] [DistribMulAction U G]

/-- Scalar zero `[0]` on the automorphism-orbit quotient `MulAction.orbitRel.Quotient U G`. -/
scoped instance instZeroOrbitQuotient : Zero (MulAction.orbitRel.Quotient U G) where
  zero := orbitQuotientMk U 0

/-- The orbit class of `0 : G` is `0` in `MulAction.orbitRel.Quotient U G`. -/
@[simp, grind =] theorem orbitQuotientMk_zero :
    orbitQuotientMk U (0 : G) = 0 := rfl

/-- Unary negation `-[x] = [-x]` on `MulAction.orbitRel.Quotient U G`. -/
scoped instance instNegOrbitQuotient : Neg (MulAction.orbitRel.Quotient U G) where
  neg := Quotient.map' (- ·) fun _ y hxy ↦ by
    rcases MulAction.mem_orbit_iff.mp hxy with ⟨u, rfl⟩
    exact MulAction.mem_orbit_iff.mpr ⟨u, smul_neg u y⟩

/-- Negating the `U`-orbit class of `x` yields the `U`-orbit class of `-x`. -/
@[simp, grind =] theorem neg_orbitQuotientMk (x : G) :
    -(orbitQuotientMk U x) = orbitQuotientMk U (-x) := rfl

/-- Orbit hyperaddition `[x] ⊞ [y] = {[u • x + v • y] | u, v : U}` on
`MulAction.orbitRel.Quotient U G`. -/
scoped instance instHyperAddOrbitQuotient : HyperAdd (MulAction.orbitRel.Quotient U G) where
  hadd := Quotient.lift₂
    (fun x y : G ↦ {q : MulAction.orbitRel.Quotient U G |
      ∃ u v : U, q = orbitQuotientMk U (u • x + v • y)})
    fun _ _ x₂ y₂ hx hy ↦ by
      rcases MulAction.mem_orbit_iff.mp hx with ⟨a, rfl⟩
      rcases MulAction.mem_orbit_iff.mp hy with ⟨b, rfl⟩
      ext q
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun ⟨u, v, hq⟩ ↦ ⟨u * a, v * b, by rwa [mul_smul, mul_smul]⟩,
        fun ⟨u, v, hq⟩ ↦ ⟨u * a⁻¹, v * b⁻¹, by
          simpa only [mul_smul, inv_smul_smul] using hq⟩⟩

/-- Double-unit characterization of orbit hyperaddition: `[z] ∈ [x] ⊞ [y]` if and only if
`z = u • x + v • y` for some `u, v : U`. -/
@[grind =] theorem mem_hadd_orbitQuotientMk_iff {x y z : G} :
    orbitQuotientMk U z ∈
      HyperAdd.hadd (orbitQuotientMk U x) (orbitQuotientMk U y) ↔
      ∃ u v : U, z = u • x + v • y := by
  change orbitQuotientMk U z ∈
    {q | ∃ u v : U, q = orbitQuotientMk U (u • x + v • y)} ↔ _
  simp only [Set.mem_ofPred_eq, orbitQuotientMk_eq_iff]
  exact ⟨fun ⟨u, v, t, ht⟩ ↦ ⟨t * u, t * v, by rw [← ht, smul_add, mul_smul, mul_smul]⟩,
    fun ⟨u, v, hz⟩ ↦ ⟨u, v, 1, by rw [one_smul, hz]⟩⟩

/-- Single-unit characterization of orbit hyperaddition: `[z] ∈ [x] ⊞ [y]` if and only if
`[z] = [x + w • y]` for some `w : U`. -/
theorem mem_hadd_orbitQuotientMk_iff_exists_smul {x y z : G} :
    orbitQuotientMk U z ∈
      HyperAdd.hadd (orbitQuotientMk U x) (orbitQuotientMk U y) ↔
      ∃ w : U, orbitQuotientMk U z = orbitQuotientMk U (x + w • y) := by
  simp only [mem_hadd_orbitQuotientMk_iff, orbitQuotientMk_eq_iff]
  exact ⟨fun ⟨u, v, hz⟩ ↦ ⟨u⁻¹ * v, u, by rw [smul_add, mul_smul, smul_inv_smul, hz]⟩,
    fun ⟨w, t, ht⟩ ↦ ⟨t, t * w, by rw [← ht, smul_add, mul_smul]⟩⟩

/-- For all `x, y : G`, the orbit `[x + y]` belongs to `[x] ⊞ [y]`. -/
theorem orbitQuotientMk_add_mem_hadd (x y : G) :
    orbitQuotientMk U (x + y) ∈
      HyperAdd.hadd (orbitQuotientMk U x) (orbitQuotientMk U y) :=
  mem_hadd_orbitQuotientMk_iff.mpr ⟨1, 1, by simp⟩

/-- Automorphism-orbit canonical hypergroup structure on `MulAction.orbitRel.Quotient U G` for a
group `U` acting by additive automorphisms on an additive commutative group `G` (inducing
`Polygroup` and `AddMartyHypergroup` instances automatically). -/
scoped instance instCanonicalHypergroupOrbitQuotient :
    AddCanonicalHypergroup (MulAction.orbitRel.Quotient U G) := by
  have hcomm : ∀ q₁ q₂ : MulAction.orbitRel.Quotient U G,
      HyperAdd.hadd q₁ q₂ = HyperAdd.hadd q₂ q₁ := fun q₁ q₂ ↦ by
    obtain ⟨x, rfl⟩ := orbitQuotientMk_surjective U q₁
    obtain ⟨y, rfl⟩ := orbitQuotientMk_surjective U q₂
    ext q
    obtain ⟨z, rfl⟩ := orbitQuotientMk_surjective U q
    simp only [mem_hadd_orbitQuotientMk_iff]
    exact ⟨fun ⟨u, v, hz⟩ ↦ ⟨v, u, by rw [hz, add_comm]⟩,
      fun ⟨v, u, hz⟩ ↦ ⟨u, v, by rw [hz, add_comm]⟩⟩
  have hzero : ∀ q : MulAction.orbitRel.Quotient U G,
      HyperAdd.hadd (0 : MulAction.orbitRel.Quotient U G) q = {q} := fun q ↦ by
    obtain ⟨x, rfl⟩ := orbitQuotientMk_surjective U q
    ext q'
    obtain ⟨z, rfl⟩ := orbitQuotientMk_surjective U q'
    rw [← orbitQuotientMk_zero, mem_hadd_orbitQuotientMk_iff, Set.mem_singleton_iff,
      orbitQuotientMk_eq_iff]
    simp only [smul_zero, zero_add]
    exact ⟨fun ⟨_, v, hz⟩ ↦ ⟨v, hz.symm⟩, fun ⟨v, hz⟩ ↦ ⟨1, v, hz.symm⟩⟩
  exact
    { hadd_nonempty := fun q₁ q₂ ↦ by
        obtain ⟨x, rfl⟩ := orbitQuotientMk_surjective U q₁
        obtain ⟨y, rfl⟩ := orbitQuotientMk_surjective U q₂
        exact ⟨orbitQuotientMk U (x + y), orbitQuotientMk_add_mem_hadd x y⟩
      hadd_assoc := fun q₁ q₂ q₃ ↦ by
        obtain ⟨x, rfl⟩ := orbitQuotientMk_surjective U q₁
        obtain ⟨y, rfl⟩ := orbitQuotientMk_surjective U q₂
        obtain ⟨z, rfl⟩ := orbitQuotientMk_surjective U q₃
        ext q
        obtain ⟨w, rfl⟩ := orbitQuotientMk_surjective U q
        simp only [mem_haddRight_iff, mem_haddLeft_iff]
        constructor
        · rintro ⟨q', hq', hw⟩
          obtain ⟨s, rfl⟩ := orbitQuotientMk_surjective U q'
          rcases mem_hadd_orbitQuotientMk_iff.mp hq' with ⟨u₁, v₁, rfl⟩
          rcases mem_hadd_orbitQuotientMk_iff.mp hw with ⟨u₂, t, rfl⟩
          refine ⟨orbitQuotientMk U ((u₂ * v₁) • y + t • z),
            mem_hadd_orbitQuotientMk_iff.mpr ⟨u₂ * v₁, t, rfl⟩,
            mem_hadd_orbitQuotientMk_iff.mpr ⟨u₂ * u₁, 1, ?_⟩⟩
          rw [smul_add, mul_smul, mul_smul, one_smul, add_assoc]
        · rintro ⟨q', hq', hw⟩
          obtain ⟨s, rfl⟩ := orbitQuotientMk_surjective U q'
          rcases mem_hadd_orbitQuotientMk_iff.mp hq' with ⟨v₁, t₁, rfl⟩
          rcases mem_hadd_orbitQuotientMk_iff.mp hw with ⟨u, v₂, rfl⟩
          refine ⟨orbitQuotientMk U (u • x + (v₂ * v₁) • y),
            mem_hadd_orbitQuotientMk_iff.mpr ⟨u, v₂ * v₁, rfl⟩,
            mem_hadd_orbitQuotientMk_iff.mpr ⟨1, v₂ * t₁, ?_⟩⟩
          rw [smul_add, mul_smul, mul_smul, one_smul, add_assoc]
      zero_hadd := hzero
      hadd_zero := fun q ↦ (hcomm q 0).trans (hzero q)
      mem_hadd_rev := fun {q₁ q₂ q₃} hq ↦ by
        obtain ⟨x, rfl⟩ := orbitQuotientMk_surjective U q₁
        obtain ⟨y, rfl⟩ := orbitQuotientMk_surjective U q₂
        obtain ⟨z, rfl⟩ := orbitQuotientMk_surjective U q₃
        rw [neg_orbitQuotientMk, neg_orbitQuotientMk, mem_hadd_orbitQuotientMk_iff,
          mem_hadd_orbitQuotientMk_iff]
        rcases mem_hadd_orbitQuotientMk_iff.mp hq with ⟨u, v, rfl⟩
        refine ⟨⟨u⁻¹, u⁻¹ * v, ?_⟩, ⟨v⁻¹ * u, v⁻¹, ?_⟩⟩
        · rw [smul_add, smul_neg, mul_smul, inv_smul_smul, add_neg_cancel_right]
        · rw [smul_add, smul_neg, mul_smul, inv_smul_smul, neg_add_cancel_left]
      hadd_comm := hcomm }

end OrbitCanonicalHypergroup

section OrbitQuotientMorphism
variable (U G : Type*) [Group U] [AddCommGroup G] [DistribMulAction U G]

/-- Canonical surjective inclusion homomorphism `DiscreteHyper G → MulAction.orbitRel.Quotient U G`
sending `⟨x⟩` to its `U`-orbit `[x]`. -/
def orbitQuotientInclHom :
    HypergroupInclHom (DiscreteHyper G) (MulAction.orbitRel.Quotient U G) where
  toFun x := orbitQuotientMk U x.val
  map_zero' := rfl
  image_hadd_subset' x y := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩
    rw [DiscreteHyper.hadd_mk, Set.image_singleton, Set.singleton_subset_iff]
    exact orbitQuotientMk_add_mem_hadd x y

/-- Definitional unfolding of `MulAction.orbitQuotientInclHom`. -/
lemma orbitQuotientInclHom_def :
    orbitQuotientInclHom U G =
      ⟨fun x ↦ orbitQuotientMk U x.val, rfl, fun x y ↦ by
        rcases x with ⟨x⟩; rcases y with ⟨y⟩
        rw [DiscreteHyper.hadd_mk, Set.image_singleton, Set.singleton_subset_iff]
        exact orbitQuotientMk_add_mem_hadd x y⟩ := rfl

/-- Evaluation of `MulAction.orbitQuotientInclHom` on a wrapped element. -/
@[simp, grind =] theorem orbitQuotientInclHom_apply (x : DiscreteHyper G) :
    orbitQuotientInclHom U G x = orbitQuotientMk U x.val := rfl

/-- Surjectivity of `MulAction.orbitQuotientInclHom U G`. -/
theorem orbitQuotientInclHom_surjective :
    Function.Surjective (orbitQuotientInclHom U G) := fun q ↦ by
  obtain ⟨x, rfl⟩ := orbitQuotientMk_surjective U q
  exact ⟨⟨x⟩, rfl⟩

/-- Canonical hypergroup isomorphism between the orbit quotient modulo the trivial subgroup
`(⊥ : Subgroup U)` and the discrete canonical hypergroup `DiscreteHyper G`, built on
`TauCeti.MulAction.orbitRelQuotientBotEquiv`. -/
noncomputable def orbitBotHypergroupEquiv :
    HypergroupEquiv (MulAction.orbitRel.Quotient (⊥ : Subgroup U) G) (DiscreteHyper G) where
  toEquiv :=
    (TauCeti.MulAction.orbitRelQuotientBotEquiv (G := U) (X := G)).trans DiscreteHyper.equiv
  map_zero' := by
    change DiscreteHyper.equiv (TauCeti.MulAction.orbitRelQuotientBotEquiv
      (G := U) (X := G) (Quotient.mk'' (0 : G))) = 0
    simp
  image_hadd' q₁ q₂ := by
    obtain ⟨x, rfl⟩ := orbitQuotientMk_surjective (⊥ : Subgroup U) q₁
    obtain ⟨y, rfl⟩ := orbitQuotientMk_surjective (⊥ : Subgroup U) q₂
    let e := (TauCeti.MulAction.orbitRelQuotientBotEquiv (G := U) (X := G)).trans
      DiscreteHyper.equiv
    have hex : e (orbitQuotientMk (⊥ : Subgroup U) x) = ⟨x⟩ := by
      simp [e, orbitQuotientMk_def]
    have hey : e (orbitQuotientMk (⊥ : Subgroup U) y) = ⟨y⟩ := by
      simp [e, orbitQuotientMk_def]
    change e '' HyperAdd.hadd (orbitQuotientMk (⊥ : Subgroup U) x)
        (orbitQuotientMk (⊥ : Subgroup U) y) =
      HyperAdd.hadd (e (orbitQuotientMk (⊥ : Subgroup U) x))
        (e (orbitQuotientMk (⊥ : Subgroup U) y))
    rw [hex, hey, DiscreteHyper.hadd_mk]
    ext ⟨z⟩
    simp only [Set.mem_image, Set.mem_singleton_iff, DiscreteHyper.mk.injEq]
    constructor
    · rintro ⟨q, hq, hqz⟩
      obtain ⟨w, rfl⟩ := orbitQuotientMk_surjective (⊥ : Subgroup U) q
      have hwz : w = z := by
        simpa [e, orbitQuotientMk_def] using hqz
      subst hwz
      rcases mem_hadd_orbitQuotientMk_iff.mp hq with ⟨u, v, rfl⟩
      have hu : (u : U) = 1 := Subgroup.mem_bot.mp u.property
      have hv : (v : U) = 1 := Subgroup.mem_bot.mp v.property
      change (u : U) • x + (v : U) • y = x + y
      rw [hu, hv, one_smul, one_smul]
    · rintro rfl
      exact ⟨orbitQuotientMk (⊥ : Subgroup U) (x + y), orbitQuotientMk_add_mem_hadd x y,
        by simp [e, orbitQuotientMk_def]⟩

/-- `MulAction.orbitBotHypergroupEquiv` sends the `(⊥ : Subgroup U)`-orbit of `x` to `⟨x⟩`. -/
@[simp, grind =] theorem orbitBotHypergroupEquiv_mk (x : G) :
    orbitBotHypergroupEquiv U G (orbitQuotientMk (⊥ : Subgroup U) x) = ⟨x⟩ := by
  change DiscreteHyper.equiv (TauCeti.MulAction.orbitRelQuotientBotEquiv
    (G := U) (X := G) (Quotient.mk'' x)) = ⟨x⟩
  simp

/-- The inverse of `MulAction.orbitBotHypergroupEquiv` sends `x : DiscreteHyper G` to the
`(⊥ : Subgroup U)`-orbit of `x.val`. -/
@[simp, grind =] theorem orbitBotHypergroupEquiv_symm_apply (x : DiscreteHyper G) :
    (orbitBotHypergroupEquiv U G).symm x = orbitQuotientMk (⊥ : Subgroup U) x.val := by
  change (TauCeti.MulAction.orbitRelQuotientBotEquiv (G := U) (X := G)).symm
    (DiscreteHyper.equiv.symm x) = Quotient.mk'' x.val
  simp

end OrbitQuotientMorphism

end MulAction

/-! ### Section 2: Sign-Identification Canonical Hypergroup `NatSignHyper` and `ℤ / ℤˣ ≃ ℕ` -/

/-- Type wrapper equipping `ℕ` with the sign-identification canonical hypergroup structure
`⟨m⟩ + ⟨n⟩ = {⟨m + n⟩, ⟨Nat.dist m n⟩}`, self-inverse negation `-x = x`, and standard natural
number multiplication. -/
@[ext] structure NatSignHyper where
  /-- Underlying natural number. -/
  val : ℕ

namespace NatSignHyper

/-- Canonical bijection `NatSignHyper ≃ ℕ`. -/
def equiv : NatSignHyper ≃ ℕ where
  toFun := NatSignHyper.val
  invFun := NatSignHyper.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `NatSignHyper.equiv`. -/
@[simp, grind =] theorem equiv_apply (x : NatSignHyper) : equiv x = x.val := rfl

/-- Inverse evaluation of `NatSignHyper.equiv`. -/
@[simp, grind =] theorem equiv_symm_apply (n : ℕ) : equiv.symm n = ⟨n⟩ := rfl

/-- `NatSignHyper` is nontrivial (`⟨0⟩ ≠ ⟨1⟩`). -/
instance instNontrivial : Nontrivial NatSignHyper := equiv.nontrivial

/-- Scalar zero `⟨0⟩` on `NatSignHyper`. -/
instance instZero : Zero NatSignHyper := ⟨⟨0⟩⟩

/-- Multiplicative identity `⟨1⟩` on `NatSignHyper`. -/
instance instOne : One NatSignHyper := ⟨⟨1⟩⟩

/-- Self-inverse additive negation `-x = x` on `NatSignHyper`. -/
instance instNeg : Neg NatSignHyper := ⟨fun x ↦ x⟩

/-- Multiplication `⟨m⟩ * ⟨n⟩ = ⟨m * n⟩` on `NatSignHyper`. -/
instance instMul : Mul NatSignHyper := ⟨fun x y ↦ ⟨x.val * y.val⟩⟩

/-- Sign-identification hyperaddition `hadd ⟨m⟩ ⟨n⟩ = {⟨m + n⟩, ⟨Nat.dist m n⟩}` on
`NatSignHyper`. -/
instance instHyperAdd : HyperAdd NatSignHyper where
  hadd x y := {⟨x.val + y.val⟩, ⟨Nat.dist x.val y.val⟩}

/-- Underlying natural number of `0 : NatSignHyper`. -/
@[simp, grind =] theorem val_zero : (0 : NatSignHyper).val = 0 := rfl

/-- Underlying natural number of `1 : NatSignHyper`. -/
@[simp, grind =] theorem val_one : (1 : NatSignHyper).val = 1 := rfl

/-- Negation on `NatSignHyper` is the identity map (`-x = x`). -/
@[simp, grind =] theorem neg_eq_self (x : NatSignHyper) : -x = x := rfl

/-- Underlying natural number of `x * y` in `NatSignHyper`. -/
@[simp, grind =] theorem val_mul (x y : NatSignHyper) : (x * y).val = x.val * y.val := rfl

/-- Wrapping `0 : ℕ` yields `0 : NatSignHyper`. -/
@[simp, grind =] theorem mk_zero : (⟨0⟩ : NatSignHyper) = 0 := rfl

/-- Wrapping `1 : ℕ` yields `1 : NatSignHyper`. -/
@[simp, grind =] theorem mk_one : (⟨1⟩ : NatSignHyper) = 1 := rfl

/-- Wrapping `m * n` equals `⟨m⟩ * ⟨n⟩` in `NatSignHyper`. -/
@[simp, grind =] theorem mk_mul (m n : ℕ) : (⟨m * n⟩ : NatSignHyper) = ⟨m⟩ * ⟨n⟩ := rfl

/-- Sign-identification hyperaddition on wrapped natural numbers `⟨m⟩` and `⟨n⟩`. -/
@[simp, grind =] theorem hadd_mk (m n : ℕ) :
    HyperAdd.hadd (⟨m⟩ : NatSignHyper) ⟨n⟩ = {⟨m + n⟩, ⟨Nat.dist m n⟩} := rfl

/-- Commutative monoid-with-zero structure on `NatSignHyper` inherited from `ℕ`. -/
instance instCommMonoidWithZero : CommMonoidWithZero NatSignHyper where
  mul_assoc a b c := NatSignHyper.ext (mul_assoc a.val b.val c.val)
  one_mul a := NatSignHyper.ext (one_mul a.val)
  mul_one a := NatSignHyper.ext (mul_one a.val)
  npow n a := ⟨a.val ^ n⟩
  npow_zero a := NatSignHyper.ext (pow_zero a.val)
  npow_succ n a := NatSignHyper.ext (pow_succ a.val n)
  mul_comm a b := NatSignHyper.ext (mul_comm a.val b.val)
  zero_mul a := NatSignHyper.ext (zero_mul a.val)
  mul_zero a := NatSignHyper.ext (mul_zero a.val)

end NatSignHyper

open scoped MulAction

/-- Two integers lie in the same `ℤˣ`-orbit if and only if their `Int.natAbs` values coincide. -/
theorem orbitIntUnits_mk_eq_iff_natAbs_eq {x y : ℤ} :
    MulAction.orbitQuotientMk ℤˣ x = MulAction.orbitQuotientMk ℤˣ y ↔
      x.natAbs = y.natAbs := by
  rw [MulAction.orbitQuotientMk_eq_iff]
  constructor
  · rintro ⟨u, rfl⟩
    rcases Int.units_eq_one_or u with rfl | rfl
    · rw [one_smul]
    · simp only [Units.smul_def, Units.val_neg, Units.val_one, smul_eq_mul, neg_one_mul,
        Int.natAbs_neg]
  · intro h
    rcases Int.natAbs_eq_natAbs_iff.mp h with rfl | rfl
    · exact ⟨1, one_smul ℤˣ x⟩
    · exact ⟨-1, by simp [Units.smul_def]⟩

/-- Canonical hypergroup isomorphism `ℤ / ℤˣ ≃ NatSignHyper` sending the `ℤˣ`-orbit of `z : ℤ` to
`⟨z.natAbs⟩` and mapping `x : NatSignHyper` back to the `ℤˣ`-orbit of `(x.val : ℤ)`. -/
def orbitIntUnitsHypergroupEquiv :
    HypergroupEquiv (MulAction.orbitRel.Quotient ℤˣ ℤ) NatSignHyper where
  toEquiv :=
    { toFun := Quotient.lift (fun z : ℤ ↦ (⟨z.natAbs⟩ : NatSignHyper)) fun _ _ hxy ↦
        NatSignHyper.ext (orbitIntUnits_mk_eq_iff_natAbs_eq.mp (Quotient.sound hxy))
      invFun := fun x ↦ MulAction.orbitQuotientMk ℤˣ (x.val : ℤ)
      left_inv := fun q ↦ by
        obtain ⟨z, rfl⟩ := MulAction.orbitQuotientMk_surjective ℤˣ q
        exact orbitIntUnits_mk_eq_iff_natAbs_eq.mpr (Int.natAbs_natCast z.natAbs)
      right_inv := fun x ↦ NatSignHyper.ext (Int.natAbs_natCast x.val) }
  map_zero' := rfl
  image_hadd' q₁ q₂ := by
    let f : MulAction.orbitRel.Quotient ℤˣ ℤ → NatSignHyper :=
      Quotient.lift (fun z : ℤ ↦ (⟨z.natAbs⟩ : NatSignHyper)) fun _ _ hxy ↦
        NatSignHyper.ext (orbitIntUnits_mk_eq_iff_natAbs_eq.mp (Quotient.sound hxy))
    have hf_mk : ∀ z : ℤ, f (MulAction.orbitQuotientMk ℤˣ z) = ⟨z.natAbs⟩ := fun _ ↦ rfl
    obtain ⟨z₁, rfl⟩ := MulAction.orbitQuotientMk_surjective ℤˣ q₁
    obtain ⟨z₂, rfl⟩ := MulAction.orbitQuotientMk_surjective ℤˣ q₂
    set m := z₁.natAbs
    set n := z₂.natAbs
    have hz₁ : MulAction.orbitQuotientMk ℤˣ z₁ = MulAction.orbitQuotientMk ℤˣ (m : ℤ) :=
      orbitIntUnits_mk_eq_iff_natAbs_eq.mpr (Int.natAbs_natCast m).symm
    have hz₂ : MulAction.orbitQuotientMk ℤˣ z₂ = MulAction.orbitQuotientMk ℤˣ (n : ℤ) :=
      orbitIntUnits_mk_eq_iff_natAbs_eq.mpr (Int.natAbs_natCast n).symm
    change f '' HyperAdd.hadd (MulAction.orbitQuotientMk ℤˣ z₁)
        (MulAction.orbitQuotientMk ℤˣ z₂) =
      HyperAdd.hadd (f (MulAction.orbitQuotientMk ℤˣ z₁))
        (f (MulAction.orbitQuotientMk ℤˣ z₂))
    rw [hz₁, hz₂, hf_mk, hf_mk]
    simp only [Int.natAbs_natCast, NatSignHyper.hadd_mk]
    ext ⟨k⟩
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, NatSignHyper.mk.injEq]
    constructor
    · rintro ⟨q, hq, hqk⟩
      obtain ⟨z, rfl⟩ := MulAction.orbitQuotientMk_surjective ℤˣ q
      rw [hf_mk, NatSignHyper.mk.injEq] at hqk
      subst hqk
      rcases MulAction.mem_hadd_orbitQuotientMk_iff.mp hq with ⟨u, v, rfl⟩
      rcases Int.units_eq_one_or u with rfl | rfl <;>
        rcases Int.units_eq_one_or v with rfl | rfl <;>
        simp only [Units.smul_def, Units.val_one, Units.val_neg, smul_eq_mul, one_mul, neg_one_mul,
          Nat.dist] <;>
        omega
    · rintro (rfl | rfl)
      · refine ⟨MulAction.orbitQuotientMk ℤˣ ((m + n : ℕ) : ℤ),
          MulAction.mem_hadd_orbitQuotientMk_iff.mpr ⟨1, 1, ?_⟩, ?_⟩
        · simp only [one_smul, Nat.cast_add]
        · rw [hf_mk]; exact congrArg NatSignHyper.mk (Int.natAbs_natCast (m + n))
      · refine ⟨MulAction.orbitQuotientMk ℤˣ ((m : ℤ) - (n : ℤ)),
          MulAction.mem_hadd_orbitQuotientMk_iff.mpr ⟨1, -1, ?_⟩, ?_⟩
        · simp only [Units.smul_def, Units.val_one, Units.val_neg, smul_eq_mul, one_mul,
            neg_one_mul, sub_eq_add_neg]
        · rw [hf_mk]; apply congrArg NatSignHyper.mk; rw [Nat.dist]; omega

/-- `orbitIntUnitsHypergroupEquiv` sends the `ℤˣ`-orbit of `z : ℤ` to `⟨z.natAbs⟩`. -/
@[simp, grind =] theorem orbitIntUnitsHypergroupEquiv_mk (z : ℤ) :
    orbitIntUnitsHypergroupEquiv (MulAction.orbitQuotientMk ℤˣ z) = ⟨z.natAbs⟩ := rfl

/-- `orbitIntUnitsHypergroupEquiv.symm` sends `x : NatSignHyper` to the `ℤˣ`-orbit of
`(x.val : ℤ)`. -/
@[simp, grind =] theorem orbitIntUnitsHypergroupEquiv_symm_apply (x : NatSignHyper) :
    orbitIntUnitsHypergroupEquiv.symm x = MulAction.orbitQuotientMk ℤˣ (x.val : ℤ) := rfl

namespace NatSignHyper

/-- `NatSignHyper` is an `AddCanonicalHypergroup` (transported along `orbitIntUnitsHypergroupEquiv`
from `MulAction.orbitRel.Quotient ℤˣ ℤ`), and hence also a `Polygroup` and `AddMartyHypergroup`. -/
instance instCanonicalHypergroup : AddCanonicalHypergroup NatSignHyper := by
  let e := orbitIntUnitsHypergroupEquiv.toEquiv
  let C := e.canonicalHypergroup
  have hzero : C.zero = (0 : NatSignHyper) := rfl
  have hneg : ∀ x : NatSignHyper, C.neg x = -x := fun x ↦ by
    change orbitIntUnitsHypergroupEquiv (-orbitIntUnitsHypergroupEquiv.symm x) = -x
    simp [orbitIntUnitsHypergroupEquiv_symm_apply]
  have hhadd : ∀ x y : NatSignHyper, C.hadd x y = HyperAdd.hadd x y := fun x y ↦ by
    change ⇑orbitIntUnitsHypergroupEquiv ''
        HyperAdd.hadd (orbitIntUnitsHypergroupEquiv.symm x)
          (orbitIntUnitsHypergroupEquiv.symm y) =
      HyperAdd.hadd x y
    rw [orbitIntUnitsHypergroupEquiv.image_hadd,
      orbitIntUnitsHypergroupEquiv.apply_symm_apply,
      orbitIntUnitsHypergroupEquiv.apply_symm_apply]
  have hhadd_eq : C.hadd = (HyperAdd.hadd : NatSignHyper → NatSignHyper → Set NatSignHyper) :=
    funext₂ hhadd
  exact
    { hadd_nonempty := fun x y ↦ hhadd x y ▸ C.hadd_nonempty x y
      hadd_assoc := fun a b c ↦ by
        have h := C.hadd_assoc a b c
        simpa only [haddRight_def, haddLeft_def, hhadd_eq] using h
      zero_hadd := fun x ↦ by rw [← hhadd 0 x, ← hzero]; exact C.zero_hadd x
      hadd_zero := fun x ↦ by rw [← hhadd x 0, ← hzero]; exact C.hadd_zero x
      mem_hadd_rev := fun {x y z} hz ↦ by
        rw [← hhadd x y] at hz
        have hrev := @Polygroup.mem_hadd_rev NatSignHyper C.toPolygroup x y z hz
        rwa [hneg y, hneg x, hhadd z (-y), hhadd (-x) z] at hrev
      hadd_comm := fun x y ↦ by rw [← hhadd x y, ← hhadd y x]; exact C.hadd_comm x y }

/-- In `NatSignHyper`, `1 + 1 = {⟨2⟩, 0}`. -/
theorem hadd_one_one : HyperAdd.hadd (1 : NatSignHyper) 1 = {⟨2⟩, 0} := by
  change HyperAdd.hadd (⟨1⟩ : NatSignHyper) ⟨1⟩ = {⟨2⟩, 0}
  rw [hadd_mk]
  simp

/-- In `NatSignHyper`, the binary sum `1 + 1` contains at least two distinct elements (`⟨2⟩` and
`0`). -/
theorem nontrivial_hadd_one_one : (HyperAdd.hadd (1 : NatSignHyper) 1).Nontrivial := by
  rw [hadd_one_one]
  exact ⟨⟨2⟩, by simp, 0, by simp, fun h ↦ absurd (congrArg NatSignHyper.val h) (by decide)⟩

/-- In `NatSignHyper`, the binary sum `1 + 1` is a proper subset of `NatSignHyper` (`1 ∉ 1 + 1`). -/
theorem hadd_one_one_ne_univ : HyperAdd.hadd (1 : NatSignHyper) 1 ≠ Set.univ := by
  intro h
  have h1 : (1 : NatSignHyper) ∈ HyperAdd.hadd (1 : NatSignHyper) 1 := h ▸ Set.mem_univ 1
  rw [hadd_one_one, Set.mem_insert_iff, Set.mem_singleton_iff] at h1
  rcases h1 with h12 | h10
  · exact absurd (congrArg NatSignHyper.val h12) (by decide)
  · exact absurd (congrArg NatSignHyper.val h10) (by decide)

end NatSignHyper

/-- The canonical inclusion homomorphism `ℤ → ℤ / ℤˣ` (`MulAction.orbitQuotientInclHom ℤˣ ℤ`) does
not lift to a good hypergroup homomorphism `HypergroupHom`, since `[1] ⊞ [1] = {[2], [0]}` whereas
the image of `{1 + 1}` is `{[2]}`. -/
theorem not_exists_hypergroupHom_orbitQuotientMk_intUnits :
    ¬ ∃ φ : HypergroupHom (DiscreteHyper ℤ) (MulAction.orbitRel.Quotient ℤˣ ℤ),
      ∀ x : DiscreteHyper ℤ, φ x = MulAction.orbitQuotientInclHom ℤˣ ℤ x := by
  rintro ⟨φ, hφ⟩
  have himg := φ.image_hadd 1 1
  have h1 : HyperAdd.hadd (1 : DiscreteHyper ℤ) 1 = {⟨2⟩} := rfl
  rw [h1, Set.image_singleton, hφ ⟨2⟩, hφ 1] at himg
  simp only [MulAction.orbitQuotientInclHom_apply, DiscreteHyper.val_one] at himg
  have h0 : MulAction.orbitQuotientMk ℤˣ (0 : ℤ) ∈
      HyperAdd.hadd (MulAction.orbitQuotientMk ℤˣ (1 : ℤ))
        (MulAction.orbitQuotientMk ℤˣ (1 : ℤ)) :=
    MulAction.mem_hadd_orbitQuotientMk_iff.mpr ⟨1, -1, by simp [Units.smul_def]⟩
  rw [← himg, Set.mem_singleton_iff, orbitIntUnits_mk_eq_iff_natAbs_eq] at h0
  exact absurd h0 (by decide)

/-! ### Section 3: Nontrivial Multi-Valued and Separation Witnesses -/

/-- Genuine multi-valued `AddCanonicalHypergroup` witness on a nontrivial carrier (`NatSignHyper`).
-/
theorem exists_multivalued_canonicalHypergroup :
    ∃ (H : Type) (hch : AddCanonicalHypergroup H), Nontrivial H ∧
      ∃ x y : H, (@HyperAdd.hadd H hch.toHyperAdd x y).Nontrivial :=
  ⟨NatSignHyper, inferInstance, inferInstance, 1, 1, NatSignHyper.nontrivial_hadd_one_one⟩

/-- Genuine proper multi-valued `AddMartyHypergroup` witness on a nontrivial carrier
(`NatSignHyper`) whose binary products are neither all singletons nor `Set.univ`. -/
theorem exists_multivalued_martyHypergroup :
    ∃ (H : Type) (hm : AddMartyHypergroup H), Nontrivial H ∧
      ∃ x y : H, (@HyperAdd.hadd H hm.toHyperAdd x y).Nontrivial ∧
        @HyperAdd.hadd H hm.toHyperAdd x y ≠ Set.univ :=
  ⟨NatSignHyper, inferInstance, inferInstance, 1, 1,
    NatSignHyper.nontrivial_hadd_one_one, NatSignHyper.hadd_one_one_ne_univ⟩

/-- Nontrivial separation witness between `HypergroupInclHom` and `HypergroupHom`: there exist two
nontrivial canonical hypergroups and a surjective inclusion homomorphism between them that does not
arise from any good homomorphism. -/
theorem exists_hypergroupInclHom_not_good :
    ∃ (H H' : Type) (hch : AddCanonicalHypergroup H) (hch' : AddCanonicalHypergroup H')
      (f : @HypergroupInclHom H H' hch.toHyperAdd hch.toZero hch'.toHyperAdd hch'.toZero),
      Nontrivial H ∧ Nontrivial H' ∧ Function.Surjective f ∧
        ¬ ∃ φ : @HypergroupHom H H' hch.toHyperAdd hch.toZero hch'.toHyperAdd hch'.toZero,
          ∀ x : H, φ x = f x :=
  ⟨DiscreteHyper ℤ, MulAction.orbitRel.Quotient ℤˣ ℤ, inferInstance, inferInstance,
    MulAction.orbitQuotientInclHom ℤˣ ℤ, inferInstance,
    orbitIntUnitsHypergroupEquiv.symm.injective.nontrivial,
    MulAction.orbitQuotientInclHom_surjective ℤˣ ℤ,
    not_exists_hypergroupHom_orbitQuotientMk_intUnits⟩

/-- Non-tautology witness for `HypergroupEquiv`: there exist two nontrivial canonical hypergroups
(e.g. `DiscreteHyper ℤ` and `NatSignHyper`) with no `HypergroupEquiv` between them, because every
binary sum in `DiscreteHyper ℤ` is a singleton while `1 + 1` in `NatSignHyper` is nontrivial. -/
theorem exists_not_hypergroupEquiv :
    ∃ (H H' : Type) (hch : AddCanonicalHypergroup H) (hch' : AddCanonicalHypergroup H'),
      Nontrivial H ∧ Nontrivial H' ∧
        IsEmpty (@HypergroupEquiv H H' hch.toHyperAdd hch.toZero hch'.toHyperAdd hch'.toZero) := by
  refine ⟨DiscreteHyper ℤ, NatSignHyper, inferInstance, inferInstance, inferInstance,
    inferInstance, ⟨fun e ↦ ?_⟩⟩
  obtain ⟨u, hu, v, hv, hne⟩ := NatSignHyper.nontrivial_hadd_one_one
  have himg := e.symm.image_hadd 1 1
  have h11 : HyperAdd.hadd (e.symm 1) (e.symm 1) =
      {⟨(e.symm 1).val + (e.symm 1).val⟩} := rfl
  rw [h11] at himg
  have hu' : e.symm u = ⟨(e.symm 1).val + (e.symm 1).val⟩ := by
    have hm : e.symm u ∈ ⇑e.symm '' HyperAdd.hadd 1 1 := ⟨u, hu, rfl⟩
    rw [himg] at hm
    exact Set.mem_singleton_iff.mp hm
  have hv' : e.symm v = ⟨(e.symm 1).val + (e.symm 1).val⟩ := by
    have hm : e.symm v ∈ ⇑e.symm '' HyperAdd.hadd 1 1 := ⟨v, hv, rfl⟩
    rw [himg] at hm
    exact Set.mem_singleton_iff.mp hm
  exact hne (e.symm.injective (hu'.trans hv'.symm))

end
