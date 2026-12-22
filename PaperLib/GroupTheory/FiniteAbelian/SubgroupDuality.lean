module

public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.GroupTheory.Frattini
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.QuotientGroup.Simple
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.GroupTheory.ExponentPrime.Automorphisms
import TauCeti.GroupTheory.ExponentPrime.Basic

/-!
# Character Exactness, Subgroup--Quotient Duality, Converse of Lagrange, and Frattini Structure

This module develops contravariant character duality for finite abelian groups, subgroup--quotient
self-duality (Hall--Macdonald duality), subgroup rank monotonicity, the converse of Lagrange's
theorem, the prime-power intersection formula for the Frattini subgroup of arbitrary abelian groups
and abelian `p`-groups, and the quaternion non-abelian sharpness counterexample `QuaternionGroup 2`.

## Main declarations

- `MonoidHom.dualHom`: contravariant dual homomorphism `(K →* Mˣ) →* (G →* Mˣ)` induced by
  precomposing characters with `f : G →* K`, with `MonoidHom.dualHom_def`,
  `MonoidHom.dualHom_apply`,
  `MonoidHom.dualHom_id`, `MonoidHom.dualHom_comp`, `MonoidHom.dualHom_one`,
  `MonoidHom.dualHom_mul`, `MonoidHom.dualHom_inv`, `MonoidHom.dualHom_pow`, and
  `MonoidHom.mem_ker_dualHom_iff`.
- `MulEquiv.dualMulEquiv`: contravariant character-group isomorphism `(K →* Mˣ) ≃* (G →* Mˣ)`
  induced by `e : G ≃* K`.
- `CommGroup.quotientAnnihilatorMulEquiv`: canonical group isomorphism
  `((G →* Mˣ) ⧸ (subgroupOrderIsoSubgroupMonoidHom G M H).ofDual) ≃* (H →* Mˣ)` induced by
  character restriction to `H ≤ G`, with `CommGroup.quotientAnnihilatorMulEquiv_mk`,
  `CommGroup.quotientAnnihilatorMulEquiv_symm_domRestrict`, and
  `CommGroup.domRestrict_quotientAnnihilatorMulEquiv_symm`.
- `CommGroup.annihilatorMulEquivQuotientDual`: canonical group isomorphism
  `(subgroupOrderIsoSubgroupMonoidHom G M H).ofDual ≃* ((G ⧸ H) →* Mˣ)` identifying the annihilator
  of `H` with the character group of `G ⧸ H`, with
  `CommGroup.annihilatorMulEquivQuotientDual_apply_mk` and
  `CommGroup.coe_annihilatorMulEquivQuotientDual_symm_apply`.
- `MonoidHom.ker_dualHom_eq_annihilator_range`, `MonoidHom.range_dualHom_eq_annihilator_ker`,
  `MonoidHom.surjective_dualHom_iff_injective`, `MonoidHom.injective_dualHom_iff_surjective`, and
  `MonoidHom.mulExact_dualHom_iff`: kernel--image annihilator adjointness and Pontryagin exactness
  for homomorphisms between finite abelian groups.
- `CommGroup.annihilator_pow_range_eq_pow_ker` and `CommGroup.annihilator_pow_ker_eq_pow_range`:
  annihilator duality between `n`-th power subgroups and `n`-torsion subgroups.
- `CommGroup.nonempty_subgroupOrderIsoDual`, `AddCommGroup.nonempty_addSubgroupOrderIsoDual`:
  self-duality of the subgroup lattice of any finite abelian group.
- `CommGroup.exists_subgroup_mulEquiv_quotient_and_quotient_mulEquiv`,
  `AddCommGroup.exists_addSubgroup_addEquiv_quotient_and_quotient_addEquiv`:
  Hall--Macdonald subgroup--quotient duality (`K ≃* G ⧸ H` and `G ⧸ K ≃* H` simultaneously).
- `Group.rank_subgroup_le`, `AddGroup.rank_addSubgroup_le`, `Group.rank_le_of_injective`,
  `AddGroup.rank_le_of_injective`: monotonicity of minimal generator rank for subgroups and
  injective homomorphisms of finite abelian groups.
- `Group.IsNilpotent.exists_normal_card_eq_of_dvd_card`,
  `AddCommGroup.exists_addSubgroup_card_eq_of_dvd`: converse of Lagrange's theorem for finite
  abelian groups.
- `CommGroup.frattini_eq_iInf_pow_prime`, `AddCommGroup.frattini_eq_iInf_nsmul_prime`:
  `frattini G = ⨅ (p : ℕ) (_ : p.Prime), (powMonoidHom p).range` for arbitrary (not necessarily
  finite) abelian groups `G`.
- `IsPGroup.frattini_eq_pow_prime` and `CommGroup.annihilator_frattini_eq_pow_ker`:
  `frattini G = (powMonoidHom p).range` for arbitrary abelian `p`-groups and its dual `p`-torsion
  characterization in the finite case.
- `QuaternionGroup.exists_normal_subgroup_not_exists_subgroup_mulEquiv_quotient`:
  in `QuaternionGroup 2` (order `8`), the central subgroup `Z` of order `2` has Klein-four quotient
  `QuaternionGroup 2 ⧸ Z` isomorphic to no subgroup of `QuaternionGroup 2`, showing commutativity
  is sharp in Hall--Macdonald duality.

## References

* Evan E. Franchere, Kyle Ormsby, Angélica M Osorno, Weihang Qin, Riley Waugh, *Self-duality of
  the lattice of transfer systems via weak factorization systems*, arXiv:2102.04415 (2021)
  (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Contravariant Dual Homomorphisms -/

namespace MonoidHom

section DualHomMonoid

variable (M : Type*) [CommMonoid M] {G K L : Type*} [Monoid G] [Monoid K] [Monoid L]

/-- Contravariant dual homomorphism `(K →* Mˣ) →* (G →* Mˣ)` sending each character `χ : K →* Mˣ`
to its precomposition `χ.comp f` along `f : G →* K`. -/
def dualHom (f : G →* K) : (K →* Mˣ) →* (G →* Mˣ) where
  toFun χ := χ.comp f
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

/-- Evaluating `f.dualHom M` at a character `χ` gives `χ.comp f`. -/
theorem dualHom_def (f : G →* K) (χ : K →* Mˣ) : f.dualHom M χ = χ.comp f := by rfl

/-- Pointwise evaluation of `f.dualHom M χ` at `x : G`. -/
@[simp, grind =]
theorem dualHom_apply (f : G →* K) (χ : K →* Mˣ) (x : G) : f.dualHom M χ x = χ (f x) := by rfl

/-- The dual homomorphism of the identity monoid homomorphism `MonoidHom.id G` is the identity on
`G →* Mˣ`. -/
@[simp]
theorem dualHom_id : (MonoidHom.id G).dualHom M = MonoidHom.id (G →* Mˣ) := by
  ext; rfl

/-- Contravariant functoriality of `MonoidHom.dualHom` with respect to composition of monoid
homomorphisms. -/
@[simp]
theorem dualHom_comp (g : K →* L) (f : G →* K) :
    (g.comp f).dualHom M = (f.dualHom M).comp (g.dualHom M) := by
  ext; rfl

/-- The dual homomorphism of the trivial homomorphism is trivial. -/
@[simp]
theorem dualHom_one : (1 : G →* K).dualHom M = 1 := by
  ext; simp

/-- A character `χ : K →* Mˣ` lies in the kernel of `f.dualHom M` if and only if `χ` vanishes on
every element of the form `f x`. -/
theorem mem_ker_dualHom_iff (f : G →* K) (χ : K →* Mˣ) :
    χ ∈ (f.dualHom M).ker ↔ ∀ x : G, χ (f x) = 1 := by
  simp [MonoidHom.ext_iff]

/-- If `f : G →* K` is surjective, then the dual map `f.dualHom M` is injective without any
finiteness or roots-of-unity assumption. -/
theorem injective_dualHom_of_surjective {f : G →* K} (hf : Function.Surjective f) :
    Function.Injective (f.dualHom M) := by
  intro χ₁ χ₂ h
  refine MonoidHom.ext fun y ↦ ?_
  obtain ⟨x, rfl⟩ := hf y
  exact DFunLike.congr_fun h x

end DualHomMonoid

section DualHomCommMonoid

variable (M : Type*) [CommMonoid M] {G K : Type*} [Monoid G] [CommMonoid K]

/-- Dualizing a pointwise product of homomorphisms yields the pointwise product of duals. -/
@[simp]
theorem dualHom_mul (f g : G →* K) :
    (f * g).dualHom M = f.dualHom M * g.dualHom M := by
  ext; simp

/-- Dualizing an `n`-th pointwise power of a homomorphism yields the `n`-th power of its dual. -/
@[simp]
theorem dualHom_pow (f : G →* K) (n : ℕ) :
    (f ^ n).dualHom M = (f.dualHom M) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, dualHom_mul, ih, pow_succ]

end DualHomCommMonoid

section DualHomCommGroup

variable (M : Type*) [CommMonoid M] {G K : Type*} [Monoid G] [CommGroup K]

/-- Dualizing the pointwise inverse of a homomorphism yields the inverse of its dual. -/
@[simp]
theorem dualHom_inv (f : G →* K) :
    f⁻¹.dualHom M = (f.dualHom M)⁻¹ := by
  ext; simp

/-- Dualizing a pointwise quotient of homomorphisms yields the quotient of their duals. -/
@[simp]
theorem dualHom_div (f g : G →* K) :
    (f / g).dualHom M = f.dualHom M / g.dualHom M := by
  ext; simp [div_eq_mul_inv]

/-- Dualizing an integer pointwise power of a homomorphism yields the corresponding power of its
dual. -/
@[simp]
theorem dualHom_zpow (f : G →* K) (n : ℤ) :
    (f ^ n).dualHom M = (f.dualHom M) ^ n := by
  cases n with
  | ofNat n => simp
  | negSucc n => simp

end DualHomCommGroup

section DualPow

variable (M : Type*) [CommMonoid M] {G : Type*} [CommMonoid G]

/-- Precomposing characters with the `n`-th power endomorphism `powMonoidHom n` on a commutative
monoid `G` yields the `n`-th power endomorphism on `G →* Mˣ`. -/
@[simp]
theorem dualHom_powMonoidHom (n : ℕ) :
    (powMonoidHom (α := G) n).dualHom M = powMonoidHom (α := G →* Mˣ) n := by
  ext χ g
  simp

end DualPow

end MonoidHom

namespace MulEquiv

section DualMulEquiv

variable (M : Type*) [CommMonoid M] {G K L : Type*} [Monoid G] [Monoid K] [Monoid L]

/-- Contravariant isomorphism `(K →* Mˣ) ≃* (G →* Mˣ)` induced by precomposing characters along a
multiplicative equivalence `e : G ≃* K`. -/
def dualMulEquiv (e : G ≃* K) : (K →* Mˣ) ≃* (G →* Mˣ) where
  toFun := e.toMonoidHom.dualHom M
  invFun := e.symm.toMonoidHom.dualHom M
  left_inv χ := by ext y; simp
  right_inv ψ := by ext x; simp
  map_mul' := (e.toMonoidHom.dualHom M).map_mul

/-- Evaluating `e.dualMulEquiv M` at `χ` precomposes `χ` with `e`. -/
theorem dualMulEquiv_def (e : G ≃* K) (χ : K →* Mˣ) :
    e.dualMulEquiv M χ = χ.comp e.toMonoidHom := by rfl

/-- Pointwise evaluation of `e.dualMulEquiv M χ` at `x : G`. -/
@[simp, grind =]
theorem dualMulEquiv_apply (e : G ≃* K) (χ : K →* Mˣ) (x : G) :
    e.dualMulEquiv M χ x = χ (e x) := by rfl

/-- The inverse of `e.dualMulEquiv M` is `e.symm.dualMulEquiv M`. -/
@[simp]
theorem dualMulEquiv_symm (e : G ≃* K) :
    (e.dualMulEquiv M).symm = e.symm.dualMulEquiv M := by rfl

/-- Dualizing `MulEquiv.refl G` yields `MulEquiv.refl (G →* Mˣ)`. -/
@[simp]
theorem dualMulEquiv_refl :
    (MulEquiv.refl G).dualMulEquiv M = MulEquiv.refl (G →* Mˣ) := by
  ext; rfl

/-- Contravariant functoriality of `MulEquiv.dualMulEquiv` under equivalence composition. -/
@[simp]
theorem dualMulEquiv_trans (e₁ : G ≃* K) (e₂ : K ≃* L) :
    (e₁.trans e₂).dualMulEquiv M = (e₂.dualMulEquiv M).trans (e₁.dualMulEquiv M) := by
  ext; rfl

/-- Coercing `e.dualMulEquiv M` to a monoid homomorphism yields `(e : G →* K).dualHom M`. -/
@[simp]
theorem coe_dualMulEquiv_toMonoidHom (e : G ≃* K) :
    (e.dualMulEquiv M : (K →* Mˣ) →* (G →* Mˣ)) = (e : G →* K).dualHom M := by rfl

end DualMulEquiv

end MulEquiv

/-! ### 2. Quotient--Subgroup Dual Isomorphisms, Pontryagin Exactness, and Power--Torsion Duality -/

namespace CommGroup

section AnnihilatorSimp

variable (G M : Type*) [CommGroup G] [Finite G] [CommMonoid M]
  [HasEnoughRootsOfUnity M (Monoid.exponent G)]

/-- The annihilator `(subgroupOrderIsoSubgroupMonoidHom G M H).ofDual` of `H ≤ G` equals the kernel
of the character restriction homomorphism `MonoidHom.domRestrictHom H Mˣ`. -/
theorem subgroupOrderIsoSubgroupMonoidHom_ofDual_eq_ker (H : Subgroup G) :
    (subgroupOrderIsoSubgroupMonoidHom G M H).ofDual = (MonoidHom.domRestrictHom H Mˣ).ker := by
  ext φ
  simp

end AnnihilatorSimp

section QuotientAnnihilator

variable (M : Type*) [CommMonoid M] {G : Type*} [CommGroup G] [Finite G]
  [HasEnoughRootsOfUnity M (Monoid.exponent G)]

/-- Canonical group isomorphism `((G →* Mˣ) ⧸ H^⊥) ≃* (H →* Mˣ)` between the quotient of the
character group `G →* Mˣ` by the annihilator `(subgroupOrderIsoSubgroupMonoidHom G M H).ofDual` of
`H ≤ G` and the character group of `H`, constructed via the first isomorphism theorem for the
surjective restriction homomorphism `MonoidHom.domRestrictHom H Mˣ`. -/
noncomputable def quotientAnnihilatorMulEquiv (H : Subgroup G) :
    ((G →* Mˣ) ⧸ (subgroupOrderIsoSubgroupMonoidHom G M H).ofDual) ≃* (H →* Mˣ) :=
  (QuotientGroup.quotientMulEquivOfEq
    (subgroupOrderIsoSubgroupMonoidHom_ofDual_eq_ker G M H)).trans
    (QuotientGroup.quotientKerEquivOfSurjective (MonoidHom.domRestrictHom H Mˣ)
      (MonoidHom.domRestrict_surjective M H))

/-- Evaluating `quotientAnnihilatorMulEquiv` on the coset of `χ : G →* Mˣ` restricts `χ` to `H`. -/
theorem quotientAnnihilatorMulEquiv_def (H : Subgroup G) :
    quotientAnnihilatorMulEquiv M H =
      (QuotientGroup.quotientMulEquivOfEq
        (subgroupOrderIsoSubgroupMonoidHom_ofDual_eq_ker G M H)).trans
        (QuotientGroup.quotientKerEquivOfSurjective (MonoidHom.domRestrictHom H Mˣ)
          (MonoidHom.domRestrict_surjective M H)) := by rfl

/-- Evaluating `quotientAnnihilatorMulEquiv M H` on the coset of `χ` yields `χ.domRestrict H`. -/
@[simp, grind =]
theorem quotientAnnihilatorMulEquiv_mk (H : Subgroup G) (χ : G →* Mˣ) :
    quotientAnnihilatorMulEquiv M H (QuotientGroup.mk χ) = χ.domRestrict H := by rfl

/-- Applying `(quotientAnnihilatorMulEquiv M H).symm` to `χ.domRestrict H` recovers the coset of
`χ`. -/
@[simp]
theorem quotientAnnihilatorMulEquiv_symm_domRestrict (H : Subgroup G) (χ : G →* Mˣ) :
    (quotientAnnihilatorMulEquiv M H).symm (χ.domRestrict H) = QuotientGroup.mk χ := by
  rw [MulEquiv.symm_apply_eq, quotientAnnihilatorMulEquiv_mk]

/-- Any representative `χ : G →* Mˣ` of the inverse coset
`(quotientAnnihilatorMulEquiv M H).symm ψ` restricts on `H` to `ψ`. -/
@[simp]
theorem domRestrict_quotientAnnihilatorMulEquiv_symm (H : Subgroup G) (ψ : H →* Mˣ) (χ : G →* Mˣ)
    (hχ : QuotientGroup.mk χ = (quotientAnnihilatorMulEquiv M H).symm ψ) :
    χ.domRestrict H = ψ := by
  rw [← quotientAnnihilatorMulEquiv_mk M H χ, hχ, MulEquiv.apply_symm_apply]

/-- Canonical group isomorphism `H^⊥ ≃* ((G ⧸ H) →* Mˣ)` identifying the annihilator subgroup
`(subgroupOrderIsoSubgroupMonoidHom G M H).ofDual` with the character group of `G ⧸ H` via
`MonoidHom.domRestrictHomKerEquiv`. -/
noncomputable def annihilatorMulEquivQuotientDual (H : Subgroup G) :
    (subgroupOrderIsoSubgroupMonoidHom G M H).ofDual ≃* ((G ⧸ H) →* Mˣ) :=
  (MulEquiv.subgroupCongr (subgroupOrderIsoSubgroupMonoidHom_ofDual_eq_ker G M H)).trans
    (MonoidHom.domRestrictHomKerEquiv Mˣ H)

/-- Definition of `annihilatorMulEquivQuotientDual` via `MonoidHom.domRestrictHomKerEquiv`. -/
theorem annihilatorMulEquivQuotientDual_def (H : Subgroup G) :
    annihilatorMulEquivQuotientDual M H =
      (MulEquiv.subgroupCongr (subgroupOrderIsoSubgroupMonoidHom_ofDual_eq_ker G M H)).trans
        (MonoidHom.domRestrictHomKerEquiv Mˣ H) := by rfl

/-- Evaluation of `annihilatorMulEquivQuotientDual M H χ` on a coset `QuotientGroup.mk g`. -/
@[simp, grind =]
theorem annihilatorMulEquivQuotientDual_apply_mk (H : Subgroup G)
    (χ : (subgroupOrderIsoSubgroupMonoidHom G M H).ofDual) (g : G) :
    annihilatorMulEquivQuotientDual M H χ (QuotientGroup.mk g) = χ.val g := by rfl

/-- Pointwise evaluation of `(annihilatorMulEquivQuotientDual M H).symm ψ` on `g : G`. -/
@[simp, grind =]
theorem coe_annihilatorMulEquivQuotientDual_symm_apply (H : Subgroup G)
    (ψ : (G ⧸ H) →* Mˣ) (g : G) :
    ((annihilatorMulEquivQuotientDual M H).symm ψ : G →* Mˣ) g = ψ (QuotientGroup.mk g) := by rfl

/-- The underlying character of `(annihilatorMulEquivQuotientDual M H).symm ψ` equals the dual
inflation `(QuotientGroup.mk' H).dualHom M ψ`. -/
theorem coe_annihilatorMulEquivQuotientDual_symm (H : Subgroup G) (ψ : (G ⧸ H) →* Mˣ) :
    ((annihilatorMulEquivQuotientDual M H).symm ψ : G →* Mˣ) =
      (QuotientGroup.mk' H).dualHom M ψ := by
  ext g
  rfl

end QuotientAnnihilator

end CommGroup

namespace MonoidHom

section PontryaginExactness

variable (M : Type*) [CommMonoid M] {G K L : Type*} [CommGroup G] [CommGroup K] [CommGroup L]

/-- The kernel of the dual homomorphism `f.dualHom M` equals the annihilator of `f.range` in
`K →* Mˣ`. -/
theorem ker_dualHom_eq_annihilator_range [Finite K]
    [HasEnoughRootsOfUnity M (Monoid.exponent K)] (f : G →* K) :
    (f.dualHom M).ker = (CommGroup.subgroupOrderIsoSubgroupMonoidHom K M f.range).ofDual := by
  ext χ
  rw [mem_ker_dualHom_iff]
  simp

/-- For a homomorphism `f : G →* K` between finite abelian groups over a commutative monoid `M`
with enough roots of unity, the image of `f.dualHom M` equals the annihilator of `f.ker` in
`G →* Mˣ`. -/
theorem range_dualHom_eq_annihilator_ker [Finite G] [Finite K]
    [HasEnoughRootsOfUnity M (Monoid.exponent G)]
    [HasEnoughRootsOfUnity M (Monoid.exponent K)] (f : G →* K) :
    (f.dualHom M).range = (CommGroup.subgroupOrderIsoSubgroupMonoidHom G M f.ker).ofDual := by
  ext ψ
  simp only [mem_range, CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff]
  refine ⟨?_, fun hψ ↦ ?_⟩
  · rintro ⟨χ, rfl⟩ g hg
    rw [dualHom_apply, mem_ker.mp hg, map_one]
  · let e : G ⧸ f.ker ≃* f.range := QuotientGroup.quotientKerEquivRange f
    let ψ₀ : f.range →* Mˣ := (QuotientGroup.lift f.ker ψ hψ).comp e.symm.toMonoidHom
    obtain ⟨χ, hχ⟩ := MonoidHom.domRestrict_surjective M f.range ψ₀
    refine ⟨χ, MonoidHom.ext fun x ↦ ?_⟩
    have h1 : χ (f x) = ψ₀ ⟨f x, ⟨x, rfl⟩⟩ := DFunLike.congr_fun hχ ⟨f x, ⟨x, rfl⟩⟩
    have he : e.symm ⟨f x, ⟨x, rfl⟩⟩ = QuotientGroup.mk x := by
      rw [MulEquiv.symm_apply_eq]
      rfl
    rw [dualHom_apply, h1]
    exact congrArg (QuotientGroup.lift f.ker ψ hψ) he

/-- For a homomorphism `f : G →* K` between finite abelian groups over `M` with enough roots of
unity, the dual homomorphism `f.dualHom M` is surjective if and only if `f` is injective. -/
theorem surjective_dualHom_iff_injective [Finite G] [Finite K]
    [HasEnoughRootsOfUnity M (Monoid.exponent G)]
    [HasEnoughRootsOfUnity M (Monoid.exponent K)] (f : G →* K) :
    Function.Surjective (f.dualHom M) ↔ Function.Injective f := by
  rw [← range_eq_top, range_dualHom_eq_annihilator_ker, ← ker_eq_bot_iff,
    ← OrderDual.ofDual_bot, OrderDual.ofDual_inj,
    ← map_bot (CommGroup.subgroupOrderIsoSubgroupMonoidHom G M),
    EmbeddingLike.apply_eq_iff_eq]

/-- For a homomorphism `f : G →* K` into a finite abelian group `K` over `M` with enough roots of
unity, the dual homomorphism `f.dualHom M` is injective if and only if `f` is surjective. -/
theorem injective_dualHom_iff_surjective [Finite K]
    [HasEnoughRootsOfUnity M (Monoid.exponent K)] (f : G →* K) :
    Function.Injective (f.dualHom M) ↔ Function.Surjective f := by
  rw [← ker_eq_bot_iff, ker_dualHom_eq_annihilator_range, ← range_eq_top,
    ← OrderDual.ofDual_top, OrderDual.ofDual_inj,
    ← map_top (CommGroup.subgroupOrderIsoSubgroupMonoidHom K M),
    EmbeddingLike.apply_eq_iff_eq]

/-- **Pontryagin exactness**: for composable homomorphisms `G →* K →* L` with `K, L` finite abelian
groups and `M` possessing enough roots of unity for `Monoid.exponent K` and `Monoid.exponent L`, the
contravariant dual sequence `(L →* Mˣ) →* (K →* Mˣ) →* (G →* Mˣ)` is exact at `K →* Mˣ` if and only
if `G →* K →* L` is exact at `K`. -/
theorem mulExact_dualHom_iff [Finite K] [Finite L]
    [HasEnoughRootsOfUnity M (Monoid.exponent K)]
    [HasEnoughRootsOfUnity M (Monoid.exponent L)] (f : G →* K) (g : K →* L) :
    Function.MulExact (g.dualHom M) (f.dualHom M) ↔ Function.MulExact f g := by
  rw [mulExact_iff, mulExact_iff, ker_dualHom_eq_annihilator_range,
    range_dualHom_eq_annihilator_ker, OrderDual.ofDual_inj, EmbeddingLike.apply_eq_iff_eq, eq_comm]

end PontryaginExactness

end MonoidHom

namespace CommGroup

section PowTorsionDuality

variable (M : Type*) [CommMonoid M] {G : Type*} [CommGroup G] [Finite G]
  [HasEnoughRootsOfUnity M (Monoid.exponent G)]

/-- **Power--torsion annihilator duality (range)**: the annihilator of the `n`-th power subgroup
`(powMonoidHom n).range` ($G^n$) in `G →* Mˣ` is the `n`-torsion subgroup `(powMonoidHom n).ker`
($\mathrm{Hom}(G, M^\times)[n]$). -/
theorem annihilator_pow_range_eq_pow_ker (n : ℕ) :
    (subgroupOrderIsoSubgroupMonoidHom G M (powMonoidHom n).range).ofDual =
      (powMonoidHom n).ker := by
  rw [← MonoidHom.ker_dualHom_eq_annihilator_range, MonoidHom.dualHom_powMonoidHom]

/-- **Power--torsion annihilator duality (kernel)**: the annihilator of the `n`-torsion subgroup
`(powMonoidHom n).ker` ($G[n]$) in `G →* Mˣ` is the `n`-th power subgroup `(powMonoidHom n).range`
($\mathrm{Hom}(G, M^\times)^n$). -/
theorem annihilator_pow_ker_eq_pow_range (n : ℕ) :
    (subgroupOrderIsoSubgroupMonoidHom G M (powMonoidHom n).ker).ofDual =
      (powMonoidHom n).range := by
  rw [← MonoidHom.range_dualHom_eq_annihilator_ker, MonoidHom.dualHom_powMonoidHom]

end PowTorsionDuality

/-! ### 3. Lattice Self-Duality, Hall--Macdonald Duality, Rank Monotonicity, and Lagrange -/

/-- **Subgroup lattice self-duality**: the subgroup lattice `Subgroup G` of any finite abelian
group `G` admits an order-reversing bijection `Subgroup G ≃o (Subgroup G)ᵒᵈ` onto its order dual. -/
theorem nonempty_subgroupOrderIsoDual (G : Type*) [CommGroup G] [Finite G] :
    Nonempty (Subgroup G ≃o (Subgroup G)ᵒᵈ) := by
  obtain ⟨α⟩ := monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G (AlgebraicClosure ℚ)
  exact ⟨(subgroupOrderIsoSubgroupMonoidHom G (AlgebraicClosure ℚ)).trans α.mapSubgroup.dual⟩

/-- **Hall--Macdonald subgroup--quotient duality**: for every subgroup `H` of a finite abelian
group `G`, there exists a subgroup `K ≤ G` such that simultaneously `K ≃* (G ⧸ H)` and
`(G ⧸ K) ≃* H`. -/
theorem exists_subgroup_mulEquiv_quotient_and_quotient_mulEquiv {G : Type*} [CommGroup G]
    [Finite G] (H : Subgroup G) :
    ∃ K : Subgroup G, Nonempty (K ≃* (G ⧸ H)) ∧ Nonempty ((G ⧸ K) ≃* H) := by
  obtain ⟨α⟩ := monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G (AlgebraicClosure ℚ)
  obtain ⟨eQ⟩ := monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (G ⧸ H) (AlgebraicClosure ℚ)
  obtain ⟨eH⟩ := monoidHom_mulEquiv_of_hasEnoughRootsOfUnity H (AlgebraicClosure ℚ)
  let K : Subgroup G :=
    ((subgroupOrderIsoSubgroupMonoidHom G (AlgebraicClosure ℚ) H).ofDual).map α.toMonoidHom
  refine ⟨K, ?_, ?_⟩
  · exact ⟨(α.subgroupMap _).symm.trans
      ((annihilatorMulEquivQuotientDual (AlgebraicClosure ℚ) H).trans eQ)⟩
  · exact ⟨(QuotientGroup.congr _ K α rfl).symm.trans
      ((quotientAnnihilatorMulEquiv (AlgebraicClosure ℚ) H).trans eH)⟩

end CommGroup

namespace AddCommGroup

private noncomputable def multiplicativeQuotientAddEquiv {G : Type*} [AddCommGroup G]
    (H : AddSubgroup G) :
    Additive (Multiplicative G ⧸ Subgroup.toAddSubgroup'.symm H) ≃+ G ⧸ H := by
  let f : Multiplicative G →* Multiplicative (G ⧸ H) :=
    AddMonoidHom.toMultiplicative (QuotientAddGroup.mk' H)
  have hf : Function.Surjective f := fun q ↦ by
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective H (Multiplicative.toAdd q)
    exact ⟨Multiplicative.ofAdd g, rfl⟩
  have hker : Subgroup.toAddSubgroup'.symm H = f.ker := by
    ext x
    change Multiplicative.toAdd x ∈ H ↔ QuotientAddGroup.mk' H (Multiplicative.toAdd x) = 0
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  exact ((QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hf)).toAdditive

/-- **Additive subgroup lattice self-duality**: the additive subgroup lattice `AddSubgroup G` of any
finite additive abelian group `G` admits an order-reversing bijection
`AddSubgroup G ≃o (AddSubgroup G)ᵒᵈ` onto its order dual. -/
theorem nonempty_addSubgroupOrderIsoDual (G : Type*) [AddCommGroup G] [Finite G] :
    Nonempty (AddSubgroup G ≃o (AddSubgroup G)ᵒᵈ) := by
  obtain ⟨e⟩ := CommGroup.nonempty_subgroupOrderIsoDual (Multiplicative G)
  exact ⟨Subgroup.toAddSubgroup'.symm.trans (e.trans Subgroup.toAddSubgroup'.dual)⟩

/-- **Additive Hall--Macdonald subgroup--quotient duality**: for every additive subgroup `H` of a
finite additive abelian group `G`, there exists an additive subgroup `K ≤ G` such that
simultaneously `K ≃+ (G ⧸ H)` and `(G ⧸ K) ≃+ H`. -/
theorem exists_addSubgroup_addEquiv_quotient_and_quotient_addEquiv {G : Type*} [AddCommGroup G]
    [Finite G] (H : AddSubgroup G) :
    ∃ K : AddSubgroup G, Nonempty (K ≃+ (G ⧸ H)) ∧ Nonempty ((G ⧸ K) ≃+ H) := by
  obtain ⟨Km, ⟨e1⟩, ⟨e2⟩⟩ :=
    CommGroup.exists_subgroup_mulEquiv_quotient_and_quotient_mulEquiv
      (Subgroup.toAddSubgroup'.symm H)
  let K : AddSubgroup G := Subgroup.toAddSubgroup' Km
  have hKm : Km = Subgroup.toAddSubgroup'.symm K :=
    (Subgroup.toAddSubgroup'.symm_apply_apply Km).symm
  refine ⟨K, ?_, ?_⟩
  · have eK : K ≃+ Additive Km :=
      { toFun := fun x ↦ Additive.ofMul ⟨Multiplicative.ofAdd x.val, x.property⟩
        invFun := fun y ↦ ⟨Multiplicative.toAdd (Additive.toMul y).val, (Additive.toMul y).property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    exact ⟨eK.trans (e1.toAdditive.trans (multiplicativeQuotientAddEquiv H))⟩
  · have eH : Additive (Subgroup.toAddSubgroup'.symm H) ≃+ H :=
      { toFun := fun y ↦ ⟨Multiplicative.toAdd (Additive.toMul y).val, (Additive.toMul y).property⟩
        invFun := fun x ↦ Additive.ofMul ⟨Multiplicative.ofAdd x.val, x.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    have eQK : Additive (Multiplicative G ⧸ Km) ≃+ G ⧸ K :=
      (QuotientGroup.quotientMulEquivOfEq hKm).toAdditive.trans (multiplicativeQuotientAddEquiv K)
    exact ⟨eQK.symm.trans (e2.toAdditive.trans eH)⟩

/-- **Converse of Lagrange's theorem** for finite additive abelian groups: for every natural number
`d` dividing `Nat.card G`, there exists an additive subgroup `H ≤ G` with `Nat.card H = d`. -/
theorem exists_addSubgroup_card_eq_of_dvd {G : Type*} [AddCommGroup G] [Finite G] {d : ℕ}
    (hd : d ∣ Nat.card G) : ∃ H : AddSubgroup G, Nat.card H = d := by
  have hd' : d ∣ Nat.card (Multiplicative G) := by rwa [Nat.card_congr Multiplicative.toAdd]
  obtain ⟨Hm, hHm, -⟩ := Group.IsNilpotent.exists_normal_card_eq_of_dvd_card hd'
  exact ⟨Subgroup.toAddSubgroup' Hm,
    (Nat.card_congr (Equiv.subtypeEquiv Multiplicative.ofAdd fun _ ↦ Iff.rfl)).trans hHm⟩

end AddCommGroup

attribute [to_additive existing] CommGroup.nonempty_subgroupOrderIsoDual
attribute [to_additive existing] CommGroup.exists_subgroup_mulEquiv_quotient_and_quotient_mulEquiv

namespace Group

/-- **Subgroup rank monotonicity**: every subgroup `H` of a finite multiplicative abelian group `G`
satisfies `Group.rank H ≤ Group.rank G`, proved via Hall--Macdonald duality (`G ⧸ K ≃* H`) and
surjective rank monotonicity `Group.rank_le_of_surjective`. -/
theorem rank_subgroup_le {G : Type*} [CommGroup G] [Finite G] (H : Subgroup G) :
    Group.rank H ≤ Group.rank G := by
  obtain ⟨K, -, ⟨e⟩⟩ := CommGroup.exists_subgroup_mulEquiv_quotient_and_quotient_mulEquiv H
  rw [← Group.rank_congr e]
  exact Group.rank_le_of_surjective (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K)

/-- Monotonicity of minimal generator rank along an injective homomorphism into a finite
multiplicative abelian group. -/
theorem rank_le_of_injective {H G : Type*} [Group H] [Group.FG H] [CommGroup G] [Finite G]
    (f : H →* G) (hf : Function.Injective f) :
    Group.rank H ≤ Group.rank G := by
  rw [Group.rank_congr (MulEquiv.ofBijective f.rangeRestrict
    ⟨f.rangeRestrict_injective_iff.mpr hf, f.rangeRestrict_surjective⟩)]
  exact rank_subgroup_le f.range

end Group

namespace AddGroup

/-- **Additive subgroup rank monotonicity**: every additive subgroup `H` of a finite additive
abelian group `G` satisfies `AddGroup.rank H ≤ AddGroup.rank G`. -/
theorem rank_addSubgroup_le {G : Type*} [AddCommGroup G] [Finite G] (H : AddSubgroup G) :
    AddGroup.rank H ≤ AddGroup.rank G := by
  obtain ⟨K, -, ⟨e⟩⟩ :=
    AddCommGroup.exists_addSubgroup_addEquiv_quotient_and_quotient_addEquiv H
  rw [← AddGroup.rank_congr e]
  exact AddGroup.rank_le_of_surjective (QuotientAddGroup.mk' K) (QuotientAddGroup.mk'_surjective K)

/-- Monotonicity of minimal generator rank along an injective homomorphism into a finite additive
abelian group. -/
theorem rank_le_of_injective {H G : Type*} [AddGroup H] [AddGroup.FG H] [AddCommGroup G] [Finite G]
    (f : H →+ G) (hf : Function.Injective f) :
    AddGroup.rank H ≤ AddGroup.rank G := by
  rw [AddGroup.rank_congr (AddEquiv.ofBijective f.rangeRestrict
    ⟨f.rangeRestrict_injective_iff.mpr hf, f.rangeRestrict_surjective⟩)]
  exact rank_addSubgroup_le f.range

end AddGroup

attribute [to_additive existing] Group.rank_subgroup_le
attribute [to_additive existing] Group.rank_le_of_injective

/-! ### 4. Frattini Subgroup of Abelian Groups, Abelian `p`-Groups, and `Q_8` Sharpness -/

namespace CommGroup

/-- For any (not necessarily finite) multiplicative abelian group `G`, the Frattini subgroup
`frattini G` equals the intersection `⨅ (p : ℕ) (_ : p.Prime), (powMonoidHom p).range` of all
prime-power subgroups $G^p$. -/
theorem frattini_eq_iInf_pow_prime (G : Type*) [CommGroup G] :
    frattini G = ⨅ (p : ℕ) (_ : p.Prime), (powMonoidHom (α := G) p).range := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun p hp g hg ↦ ?_
    by_contra hgpow
    let R : Subgroup G := (powMonoidHom (α := G) p).range
    have hexp : Monoid.exponent (G ⧸ R) ∣ p := by
      refine Monoid.exponent_dvd_of_forall_pow_eq_one fun q ↦ ?_
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective R q
      rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact ⟨x, rfl⟩
    have hgbar : QuotientGroup.mk' R g ≠ 1 := by
      rw [ne_eq, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact hgpow
    obtain ⟨Nbar, hNbar_idx, hgbar_not⟩ :=
      TauCeti.exists_index_eq_notMem_of_exponent_dvd hp hexp hgbar
    let N : Subgroup G := Nbar.comap (QuotientGroup.mk' R)
    have hN_idx : N.index = p := by
      rw [Subgroup.index_comap_of_surjective Nbar (QuotientGroup.mk'_surjective R), hNbar_idx]
    have hN_max : IsCoatom N := Subgroup.isCoatom_of_index_prime (hN_idx ▸ hp)
    exact hgbar_not (frattini_le_coatom hN_max hg)
  · rw [frattini, Order.radical, le_iInf₂_iff]
    intro M hM
    have hsimple : IsSimpleGroup (G ⧸ M) := CommGroup.isSimpleGroup_iff_isCoatom.mpr hM
    have hp : (Nat.card (G ⧸ M)).Prime := CommGroup.is_simple_iff_prime_card.mp hsimple
    refine (iInf₂_le (Nat.card (G ⧸ M)) hp).trans ?_
    rintro _ ⟨g, rfl⟩
    rw [powMonoidHom_apply, ← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
    have : Finite (G ⧸ M) := Nat.finite_of_card_ne_zero hp.ne_zero
    exact pow_card_eq_one'

end CommGroup

namespace AddCommGroup

/-- For any (not necessarily finite) additive abelian group `G`, the additive Frattini subgroup
`Order.radical (AddSubgroup G)` equals the intersection
`⨅ (p : ℕ) (_ : p.Prime), (nsmulAddMonoidHom p).range` of all prime-multiple subgroups $p G$. -/
theorem frattini_eq_iInf_nsmul_prime (G : Type*) [AddCommGroup G] :
    Order.radical (AddSubgroup G) =
      ⨅ (p : ℕ) (_ : p.Prime), (nsmulAddMonoidHom (α := G) p).range := by
  have hrad : Order.radical (AddSubgroup G) =
      Subgroup.toAddSubgroup' (frattini (Multiplicative G)) :=
    (Subgroup.toAddSubgroup'.map_radical).symm
  rw [hrad, CommGroup.frattini_eq_iInf_pow_prime, map_iInf]
  refine iInf_congr fun p ↦ ?_
  rw [map_iInf]
  refine iInf_congr fun _ ↦ ?_
  ext x
  simp [Subgroup.toAddSubgroup', ← ofAdd_nsmul]

end AddCommGroup

namespace IsPGroup

/-- For any prime `p` and any (not necessarily finite) multiplicative abelian `p`-group `G`, the
Frattini subgroup `frattini G` equals the `p`-th power subgroup `(powMonoidHom p).range` ($G^p$). -/
theorem frattini_eq_pow_prime {p : ℕ} (hp : p.Prime) {G : Type*} [CommGroup G]
    (hG : IsPGroup p G) :
    frattini G = (powMonoidHom (α := G) p).range := by
  rw [CommGroup.frattini_eq_iInf_pow_prime]
  refine le_antisymm (iInf₂_le p hp) (le_iInf₂ fun q hq ↦ ?_)
  by_cases hqp : q = p
  · subst hqp
    exact le_rfl
  · intro g _
    obtain ⟨k, hk⟩ := hG g
    have hcop : Nat.Coprime q (p ^ k) :=
      ((Nat.coprime_primes hq hp).mpr hqp).pow_right k
    have hbez := Nat.gcd_eq_gcd_ab q (p ^ k)
    rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
    refine ⟨g ^ Nat.gcdA q (p ^ k), ?_⟩
    have h1 : g ^ ((p ^ k : ℕ) : ℤ) = 1 := by
      rw [zpow_natCast, hk]
    calc
      (g ^ Nat.gcdA q (p ^ k)) ^ q
        = g ^ ((q : ℤ) * Nat.gcdA q (p ^ k)) := by
            rw [← zpow_natCast, ← zpow_mul, mul_comm]
      _ = g ^ ((q : ℤ) * Nat.gcdA q (p ^ k)) *
            (g ^ ((p ^ k : ℕ) : ℤ)) ^ Nat.gcdB q (p ^ k) := by
            rw [h1, one_zpow, mul_one]
      _ = g ^ ((q : ℤ) * Nat.gcdA q (p ^ k) +
            ((p ^ k : ℕ) : ℤ) * Nat.gcdB q (p ^ k)) := by
            rw [← zpow_mul, ← zpow_add]
      _ = g := by rw [← hbez, zpow_one]

end IsPGroup

namespace CommGroup

/-- For a finite abelian `p`-group `G` (`p` prime) and a commutative monoid `M` with enough roots of
unity for `Monoid.exponent G`, the annihilator of `frattini G` in `G →* Mˣ` equals the `p`-torsion
subgroup `(powMonoidHom p).ker` ($\mathrm{Hom}(G, M^\times)[p]$). -/
theorem annihilator_frattini_eq_pow_ker (M : Type*) [CommMonoid M] {p : ℕ} (hp : p.Prime)
    {G : Type*} [CommGroup G] [Finite G] [HasEnoughRootsOfUnity M (Monoid.exponent G)]
    (hG : IsPGroup p G) :
    (subgroupOrderIsoSubgroupMonoidHom G M (frattini G)).ofDual = (powMonoidHom p).ker := by
  rw [hG.frattini_eq_pow_prime hp, annihilator_pow_range_eq_pow_ker]

end CommGroup

namespace QuaternionGroup

private lemma sq_mem_zpowers_a_two (x : QuaternionGroup 2) :
    x ^ 2 ∈ Subgroup.zpowers (a 2 : QuaternionGroup 2) := by
  rcases x with i | i
  · fin_cases i <;>
      first
      | exact ⟨0, by decide⟩
      | exact ⟨1, by decide⟩
  · rw [xa_sq]
    exact ⟨1, by simp⟩

private lemma eq_a_two_of_pow_two_eq_one {x : QuaternionGroup 2} (hx2 : x ^ 2 = 1) (hx1 : x ≠ 1) :
    x = a 2 := by
  revert hx2 hx1
  rcases x with i | i <;> fin_cases i <;> decide

/-- **Non-abelian failure of Hall--Macdonald subgroup--quotient duality**: in the quaternion group
`QuaternionGroup 2` ($Q_8$, of order `8`), there exists a normal subgroup `Z` (namely the central
subgroup of order `2` generated by `a 2`) whose quotient `QuaternionGroup 2 ⧸ Z` (isomorphic to the
Klein four-group) is not isomorphic to any subgroup `K ≤ QuaternionGroup 2`. -/
theorem exists_normal_subgroup_not_exists_subgroup_mulEquiv_quotient :
    ∃ (Z : Subgroup (QuaternionGroup 2)) (_ : Z.Normal),
      ¬ ∃ K : Subgroup (QuaternionGroup 2), Nonempty (K ≃* (QuaternionGroup 2 ⧸ Z)) := by
  let Z : Subgroup (QuaternionGroup 2) := Subgroup.zpowers (a 2)
  have hZ_norm : Z.Normal := by
    refine Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr ?_)
    rw [Subgroup.mem_center_iff]
    intro g
    rcases g with i | i <;> fin_cases i <;> decide
  refine ⟨Z, hZ_norm, ?_⟩
  rintro ⟨K, ⟨e⟩⟩
  have hcardZ : Nat.card Z = 2 := by
    rw [Nat.card_zpowers, orderOf_a]
    decide
  have hcardG : Nat.card (QuaternionGroup 2) = 8 := by
    rw [Nat.card_eq_fintype_card, card]
  have hcardQ : Nat.card (QuaternionGroup 2 ⧸ Z) = 4 := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
    rw [hcardG, hcardZ] at hmul
    omega
  have hcardK : Nat.card K = 4 := (Nat.card_congr e.toEquiv).trans hcardQ
  have hexpQ : ∀ q : QuaternionGroup 2 ⧸ Z, q ^ 2 = 1 := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective Z q
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact sq_mem_zpowers_a_two x
  have hexpK : ∀ y : K, y ^ 2 = 1 := fun y ↦
    e.injective (by rw [map_pow, map_one, hexpQ])
  have hsub : Subsingleton {y : K // y ≠ 1} := by
    refine ⟨fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ ↦ ?_⟩
    have hy1_2 : (y₁ : QuaternionGroup 2) ^ 2 = 1 := congrArg Subtype.val (hexpK y₁)
    have hy1_1 : (y₁ : QuaternionGroup 2) ≠ 1 := fun h ↦ hy₁ (Subtype.ext h)
    have hy2_2 : (y₂ : QuaternionGroup 2) ^ 2 = 1 := congrArg Subtype.val (hexpK y₂)
    have hy2_1 : (y₂ : QuaternionGroup 2) ≠ 1 := fun h ↦ hy₂ (Subtype.ext h)
    ext
    exact (eq_a_two_of_pow_two_eq_one hy1_2 hy1_1).trans
      (eq_a_two_of_pow_two_eq_one hy2_2 hy2_1).symm
  have hK_le : Nat.card K ≤ 2 := by
    have : Fintype K := Fintype.ofFinite K
    have hcard_compl : Fintype.card {y : K // y ≠ 1} ≤ 1 :=
      Fintype.card_le_one_iff_subsingleton.mpr hsub
    have hcard_eq :
        Fintype.card {y : K // y ≠ 1} = Fintype.card K - Fintype.card {y : K // y = 1} :=
      Fintype.card_subtype_compl (fun y : K ↦ y = 1)
    have hcard_one : Fintype.card {y : K // y = 1} = 1 := Fintype.card_unique
    rw [Nat.card_eq_fintype_card]
    omega
  omega

end QuaternionGroup

end
