module

public import PaperLib.Algebra.VectorLattice.Band
public import PaperLib.Algebra.VectorLattice.RieszEquiv

/-!
# Riesz Subspaces and Principal Order Ideals

Foundational theory of Riesz subspaces (`VectorLattice.RieszSubspace`), generated Riesz subspaces
(`VectorLattice.RieszSubspace.span`), and principal order ideals
(`VectorLattice.principalOrderIdeal`):

1. **Riesz subspaces (`VectorLattice.RieszSubspace`)**:
   real linear subspaces closed under binary joins `⊔`, with `SetLike`, `AddSubgroupClass`,
   `SMulMemClass`, `CompleteLattice`, induced lattice-ordered vector-space and Archimedean
   instances, `subtype`, `inclusion`, `range`, `comap`, `map`, and `rangeEquiv`.
2. **Generated Riesz subspaces (`VectorLattice.RieszSubspace.span`)**:
   universal property, Galois insertion, `span_induction`, uniqueness of Riesz homomorphisms on
   generators (`eqOn_span_iff`), and image stability (`map_span`).
3. **Principal order ideals (`VectorLattice.principalOrderIdeal`)**:
   the principal ideal `{x : E | ∃ c : ℝ, 0 ≤ c ∧ |x| ≤ c • |u|}` as a `RieszSubspace E` and
   `VectorLattice.IsOrderIdeal`, monotonicity, strong order unit property of `⟨u, _⟩` when
   `0 ≤ u`, upper bounds for `principalOrderIdeal (u ⊔ v)`, and a separation witness on `ℝ × ℝ`.

Birkhoff/Jameson `⋁⋀` and `⋀⋁` normal forms and cofinality for `RieszSubspace.span` live in
`PaperLib.Algebra.VectorLattice.BirkhoffNormalForm`.

## Main declarations

- `VectorLattice.RieszSubspace`, `VectorLattice.RieszSubspace.subtype`,
  `VectorLattice.RieszSubspace.inclusion`, `VectorLattice.RieszSubspace.range`,
  `VectorLattice.RieszSubspace.comap`, `VectorLattice.RieszSubspace.map`,
  `VectorLattice.RieszSubspace.rangeEquiv`
- `VectorLattice.RieszSubspace.span`, `VectorLattice.RieszSubspace.span_induction`,
  `VectorLattice.RieszSubspace.eqOn_span_iff`, `VectorLattice.RieszSubspace.map_span`
- `VectorLattice.principalOrderIdeal`, `VectorLattice.mem_principalOrderIdeal_iff_of_nonneg`,
  `VectorLattice.isOrderIdeal_principalOrderIdeal`, `VectorLattice.principalOrderIdeal_mono`,
  `VectorLattice.mem_principalOrderIdeal_self`,
  `VectorLattice.isStrongOrderUnit_principalOrderIdeal`,
  `VectorLattice.principalOrderIdeal_le_sup_left`,
  `VectorLattice.principalOrderIdeal_le_sup_right`,
  `VectorLattice.bot_lt_principalOrderIdeal_fst_lt_top`

## References

* Anthony W. Wickstead, *Tensor Products of Archimedean Riesz Spaces: a Representational
  Approach*, arXiv:2402.04934 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace VectorLattice

open PaperLib (RieszHom)

/-! ### Section 1: Riesz Subspaces (`VectorLattice.RieszSubspace`) -/

/-- A *Riesz subspace* (vector sublattice) of a lattice-ordered real vector space `E` is an
`ℝ`-submodule of `E` closed under binary joins `⊔`. -/
structure RieszSubspace (E : Type*) [AddCommGroup E] [Lattice E] [Module ℝ E] extends
    Submodule ℝ E where
  /-- Closure under binary suprema `⊔`. -/
  sup_mem' : ∀ ⦃x y : E⦄, x ∈ carrier → y ∈ carrier → x ⊔ y ∈ carrier

/-- The underlying `Submodule ℝ E` of a `RieszSubspace E`. -/
add_decl_doc RieszSubspace.toSubmodule

namespace RieszSubspace

section Basic

variable {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]

instance instSetLike : SetLike (RieszSubspace E) E where
  coe S := S.carrier
  coe_injective S₁ S₂ h := by
    cases S₁; cases S₂; congr
    exact SetLike.coe_injective h

instance instPartialOrder : PartialOrder (RieszSubspace E) :=
  .ofSetLike (RieszSubspace E)

/-- Extensionality for `RieszSubspace E`. -/
@[ext] theorem ext {S T : RieszSubspace E} (h : ∀ x : E, x ∈ S ↔ x ∈ T) : S = T :=
  SetLike.ext h

instance instAddSubgroupClass : AddSubgroupClass (RieszSubspace E) E where
  add_mem {S _ _} hx hy := S.add_mem' hx hy
  zero_mem S := S.zero_mem'
  neg_mem {S _} hx := S.toSubmodule.neg_mem hx

instance instSMulMemClass : SMulMemClass (RieszSubspace E) ℝ E where
  smul_mem {S} r _ hx := S.smul_mem' r hx

/-- Coercion of `S.toSubmodule` to a set equals `(S : Set E)`. -/
@[simp, grind =] lemma coe_toSubmodule (S : RieszSubspace E) :
    (S.toSubmodule : Set E) = S := rfl

/-- Membership in `S.toSubmodule` agrees with membership in `S`. -/
@[simp, grind =] lemma mem_toSubmodule {S : RieszSubspace E} {x : E} :
    x ∈ S.toSubmodule ↔ x ∈ S := Iff.rfl

/-- Membership in `RieszSubspace.mk p hsup` agrees with membership in `p`. -/
@[simp, grind =] lemma mem_mk {p : Submodule ℝ E} (hsup) {x : E} :
    x ∈ (⟨p, hsup⟩ : RieszSubspace E) ↔ x ∈ p := Iff.rfl

/-- Coercion of `RieszSubspace.mk p hsup` to a set equals `(p : Set E)`. -/
@[simp, grind =] lemma coe_mk (p : Submodule ℝ E) (hsup) :
    ((⟨p, hsup⟩ : RieszSubspace E) : Set E) = p := rfl

/-- Injectivity of `RieszSubspace.toSubmodule`. -/
theorem toSubmodule_injective :
    Function.Injective (toSubmodule : RieszSubspace E → Submodule ℝ E) :=
  fun _ _ h ↦ ext fun x ↦ by rw [← mem_toSubmodule, h, mem_toSubmodule]

/-- Equivalence `S.toSubmodule = T.toSubmodule ↔ S = T`. -/
@[simp, grind =] theorem toSubmodule_inj {S T : RieszSubspace E} :
    S.toSubmodule = T.toSubmodule ↔ S = T :=
  toSubmodule_injective.eq_iff

/-- Monotonicity of `toSubmodule`: `S.toSubmodule ≤ T.toSubmodule ↔ S ≤ T`. -/
@[simp, grind =] theorem toSubmodule_le {S T : RieszSubspace E} :
    S.toSubmodule ≤ T.toSubmodule ↔ S ≤ T := Iff.rfl

/-- Copy of a `RieszSubspace` with a new `carrier` equal to the old one. -/
protected def copy (S : RieszSubspace E) (s : Set E) (hs : s = S) : RieszSubspace E where
  toSubmodule := S.toSubmodule.copy s hs
  sup_mem' {x y} hx hy := by
    have hmem : ∀ z, z ∈ (S.toSubmodule.copy s hs).carrier ↔ z ∈ s := fun z ↦
      by rw [Submodule.mem_carrier, Submodule.coe_copy]
    rw [hmem] at hx hy ⊢
    rw [hs] at hx hy ⊢
    exact S.sup_mem' hx hy

/-- Coercion of `S.copy s hs` to `Set E` equals `s`. -/
@[simp, grind =] lemma coe_copy (S : RieszSubspace E) (s : Set E) (hs : s = S) :
    (S.copy s hs : Set E) = s := rfl

/-- `S.copy s hs = S`. -/
theorem copy_eq (S : RieszSubspace E) (s : Set E) (hs : s = S) : S.copy s hs = S :=
  SetLike.coe_injective hs

/-- Every Riesz subspace contains `0`. -/
protected theorem zero_mem (S : RieszSubspace E) : (0 : E) ∈ S := S.zero_mem'

/-- Every Riesz subspace is closed under addition. -/
protected theorem add_mem {S : RieszSubspace E} {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    x + y ∈ S := S.add_mem' hx hy

/-- Every Riesz subspace is closed under negation. -/
protected theorem neg_mem {S : RieszSubspace E} {x : E} (hx : x ∈ S) : -x ∈ S :=
  S.toSubmodule.neg_mem hx

/-- Every Riesz subspace is closed under subtraction. -/
protected theorem sub_mem {S : RieszSubspace E} {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    x - y ∈ S := S.toSubmodule.sub_mem hx hy

/-- Every Riesz subspace is closed under scalar multiplication by `ℝ`. -/
protected theorem smul_mem {S : RieszSubspace E} (r : ℝ) {x : E} (hx : x ∈ S) :
    r • x ∈ S := S.smul_mem' r hx

/-- Every Riesz subspace is closed under binary joins `⊔`. -/
theorem sup_mem {S : RieszSubspace E} {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    x ⊔ y ∈ S := S.sup_mem' hx hy

/-- Every Riesz subspace is closed under positive parts `x⁺`. -/
theorem posPart_mem {S : RieszSubspace E} {x : E} (hx : x ∈ S) : x⁺ ∈ S :=
  S.sup_mem hx S.zero_mem

/-- Every Riesz subspace is closed under negative parts `x⁻`. -/
theorem negPart_mem {S : RieszSubspace E} {x : E} (hx : x ∈ S) : x⁻ ∈ S :=
  S.sup_mem (S.neg_mem hx) S.zero_mem

/-- Every Riesz subspace is closed under lattice moduli `|x|`. -/
theorem abs_mem {S : RieszSubspace E} {x : E} (hx : x ∈ S) : |x| ∈ S :=
  S.sup_mem hx (S.neg_mem hx)

/-- In a lattice-ordered real vector space, every Riesz subspace is closed under binary
meets `⊓`. -/
theorem inf_mem [IsOrderedAddMonoid E] {S : RieszSubspace E} {x y : E}
    (hx : x ∈ S) (hy : y ∈ S) : x ⊓ y ∈ S := by
  have h : -((-x) ⊔ (-y)) ∈ S := S.neg_mem (S.sup_mem (S.neg_mem hx) (S.neg_mem hy))
  rwa [← neg_inf, neg_neg] at h

/-! #### Complete Lattice Structure on `RieszSubspace E` -/

/-- The whole space `E` as the top `RieszSubspace E`. -/
instance instTop : Top (RieszSubspace E) where
  top :=
    { toSubmodule := ⊤
      sup_mem' := fun _ _ _ _ ↦ trivial }

/-- Every element of `E` belongs to `⊤ : RieszSubspace E`. -/
@[simp] lemma mem_top (x : E) : x ∈ (⊤ : RieszSubspace E) := trivial

/-- Coercion of `⊤ : RieszSubspace E` to `Set E` is `Set.univ`. -/
@[simp, grind =] lemma coe_top : ((⊤ : RieszSubspace E) : Set E) = Set.univ := rfl

/-- `(⊤ : RieszSubspace E).toSubmodule = ⊤`. -/
@[simp, grind =] lemma top_toSubmodule : (⊤ : RieszSubspace E).toSubmodule = ⊤ := rfl

/-- The trivial subspace `{0}` as the bottom `RieszSubspace E`. -/
instance instBot : Bot (RieszSubspace E) where
  bot :=
    { toSubmodule := ⊥
      sup_mem' := fun {x y} hx hy ↦ by
        change x = 0 at hx
        change y = 0 at hy
        change x ⊔ y = 0
        rw [hx, hy, sup_idem] }

/-- Membership in `⊥ : RieszSubspace E` is equality with `0`. -/
@[simp, grind =] lemma mem_bot {x : E} : x ∈ (⊥ : RieszSubspace E) ↔ x = 0 :=
  Submodule.mem_bot ℝ

/-- Coercion of `⊥ : RieszSubspace E` to `Set E` is `{0}`. -/
@[simp, grind =] lemma coe_bot : ((⊥ : RieszSubspace E) : Set E) = {0} := rfl

/-- `(⊥ : RieszSubspace E).toSubmodule = ⊥`. -/
@[simp, grind =] lemma bot_toSubmodule : (⊥ : RieszSubspace E).toSubmodule = ⊥ := rfl

/-- `RieszSubspace E` is inhabited by `⊥`. -/
instance instInhabited : Inhabited (RieszSubspace E) := ⟨⊥⟩

/-- Binary intersection of Riesz subspaces. -/
instance instMin : Min (RieszSubspace E) where
  min S T :=
    { toSubmodule := S.toSubmodule ⊓ T.toSubmodule
      sup_mem' := fun {x y} hx hy ↦ by
        change x ∈ S ∧ x ∈ T at hx
        change y ∈ S ∧ y ∈ T at hy
        exact ⟨S.sup_mem hx.1 hy.1, T.sup_mem hx.2 hy.2⟩ }

/-- Membership in `S ⊓ T : RieszSubspace E`. -/
@[simp, grind =] lemma mem_inf {S T : RieszSubspace E} {x : E} :
    x ∈ S ⊓ T ↔ x ∈ S ∧ x ∈ T := Iff.rfl

/-- Coercion of `S ⊓ T` to `Set E` is `S ∩ T`. -/
@[simp, grind =] lemma coe_inf (S T : RieszSubspace E) :
    ((S ⊓ T : RieszSubspace E) : Set E) = (S : Set E) ∩ T := rfl

/-- `(S ⊓ T).toSubmodule = S.toSubmodule ⊓ T.toSubmodule`. -/
@[simp, grind =] lemma inf_toSubmodule (S T : RieszSubspace E) :
    (S ⊓ T).toSubmodule = S.toSubmodule ⊓ T.toSubmodule := rfl

/-- Arbitrary intersection (`sInf`) of Riesz subspaces. -/
instance instInfSet : InfSet (RieszSubspace E) where
  sInf 𝒮 :=
    { toSubmodule := sInf (toSubmodule '' 𝒮)
      sup_mem' := fun {x y} hx hy ↦ by
        change x ∈ sInf (toSubmodule '' 𝒮) at hx
        change y ∈ sInf (toSubmodule '' 𝒮) at hy
        change x ⊔ y ∈ sInf (toSubmodule '' 𝒮)
        exact Submodule.mem_sInf.mpr fun _ ⟨S, hS, hEq⟩ ↦
          hEq ▸ S.sup_mem (Submodule.mem_sInf.mp hx S.toSubmodule ⟨S, hS, rfl⟩)
            (Submodule.mem_sInf.mp hy S.toSubmodule ⟨S, hS, rfl⟩) }

/-- Membership in `sInf 𝒮` for `𝒮 : Set (RieszSubspace E)`. -/
@[simp, grind =] lemma mem_sInf {𝒮 : Set (RieszSubspace E)} {x : E} :
    x ∈ sInf 𝒮 ↔ ∀ S ∈ 𝒮, x ∈ S := by
  change x ∈ sInf (toSubmodule '' 𝒮) ↔ _
  simp only [Submodule.mem_sInf, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, mem_toSubmodule]

/-- Coercion of `sInf 𝒮` to `Set E`. -/
@[simp, grind =] lemma coe_sInf (𝒮 : Set (RieszSubspace E)) :
    ((sInf 𝒮 : RieszSubspace E) : Set E) = ⋂ S ∈ 𝒮, (S : Set E) := by
  ext x; simp

/-- `(sInf 𝒮).toSubmodule = sInf (toSubmodule '' 𝒮)`. -/
@[simp, grind =] lemma sInf_toSubmodule (𝒮 : Set (RieszSubspace E)) :
    (sInf 𝒮).toSubmodule = sInf (toSubmodule '' 𝒮) := rfl

/-- Complete lattice structure on `RieszSubspace E`. -/
instance instCompleteLattice : CompleteLattice (RieszSubspace E) where
  __ := completeLatticeOfInf (RieszSubspace E) fun _ ↦
    ⟨fun _ hS _ hx ↦ mem_sInf.mp hx _ hS, fun _ hM _ hx ↦ mem_sInf.mpr fun _ hS ↦ hM hS hx⟩
  le := (· ≤ ·)
  lt := (· < ·)
  top := ⊤
  le_top _ _ _ := trivial
  bot := ⊥
  bot_le S _ hx := (mem_bot.mp hx) ▸ S.zero_mem
  inf := (· ⊓ ·)
  le_inf _ _ _ h₁ h₂ _ hx := ⟨h₁ hx, h₂ hx⟩
  inf_le_left _ _ _ hx := hx.1
  inf_le_right _ _ _ hx := hx.2

/-- Membership in `iInf S` for `S : ι → RieszSubspace E`. -/
@[simp, grind =] lemma mem_iInf {ι : Sort*} (S : ι → RieszSubspace E) {x : E} :
    x ∈ ⨅ i, S i ↔ ∀ i, x ∈ S i := by
  simp [iInf]

/-! #### Induced Structures on the Subtype `(S : Type*)` -/

/-- Additive commutative group structure inherited by a Riesz subspace `S`. -/
instance instAddCommGroupCoe (S : RieszSubspace E) : AddCommGroup S :=
  AddSubgroupClass.toAddCommGroup S

/-- Real vector space structure inherited by a Riesz subspace `S`. -/
instance instModuleRealCoe (S : RieszSubspace E) : Module ℝ S :=
  SMulMemClass.toModule S

/-- Coercion of `0 : S` to `E` is `0`. -/
@[simp] lemma coe_zero (S : RieszSubspace E) : ((0 : S) : E) = 0 := rfl

/-- Coercion of `x + y : S` to `E` is `(x : E) + (y : E)`. -/
@[simp, grind =] lemma coe_add {S : RieszSubspace E} (x y : S) :
    ((x + y : S) : E) = (x : E) + (y : E) := rfl

/-- Coercion of `-x : S` to `E` is `-(x : E)`. -/
@[simp, grind =] lemma coe_neg {S : RieszSubspace E} (x : S) : ((-x : S) : E) = -(x : E) := rfl

/-- Coercion of `x - y : S` to `E` is `(x : E) - (y : E)`. -/
@[simp, grind =] lemma coe_sub {S : RieszSubspace E} (x y : S) :
    ((x - y : S) : E) = (x : E) - (y : E) := rfl

/-- Coercion of `r • x : S` to `E` is `r • (x : E)`. -/
@[simp, grind =] lemma coe_smul {S : RieszSubspace E} (r : ℝ) (x : S) :
    ((r • x : S) : E) = r • (x : E) := rfl

/-- Binary join on a Riesz subspace `S`, inherited from `E`. -/
instance instMaxCoe (S : RieszSubspace E) : Max S where
  max x y := ⟨(x : E) ⊔ (y : E), S.sup_mem x.property y.property⟩

/-- Coercion of `x ⊔ y : S` to `E` is `(x : E) ⊔ (y : E)`. -/
@[simp, grind =] lemma coe_sup {S : RieszSubspace E} (x y : S) :
    ((x ⊔ y : S) : E) = (x : E) ⊔ (y : E) := rfl

/-- `⟨x, hx⟩ ⊔ ⟨y, hy⟩ = ⟨x ⊔ y, _⟩` in `S`. -/
@[simp] lemma mk_sup_mk {S : RieszSubspace E} {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    (⟨x, hx⟩ ⊔ ⟨y, hy⟩ : S) = ⟨x ⊔ y, S.sup_mem hx hy⟩ := rfl

/-- Binary meet on a Riesz subspace `S` (under `[IsOrderedAddMonoid E]`), inherited from `E`. -/
instance instMinCoe [IsOrderedAddMonoid E] (S : RieszSubspace E) : Min S where
  min x y := ⟨(x : E) ⊓ (y : E), S.inf_mem x.property y.property⟩

/-- Coercion of `x ⊓ y : S` to `E` is `(x : E) ⊓ (y : E)`. -/
@[simp, grind =] lemma coe_inf_val [IsOrderedAddMonoid E] {S : RieszSubspace E} (x y : S) :
    ((x ⊓ y : S) : E) = (x : E) ⊓ (y : E) := rfl

/-- `⟨x, hx⟩ ⊓ ⟨y, hy⟩ = ⟨x ⊓ y, _⟩` in `S`. -/
@[simp] lemma mk_inf_mk [IsOrderedAddMonoid E] {S : RieszSubspace E} {x y : E}
    (hx : x ∈ S) (hy : y ∈ S) :
    (⟨x, hx⟩ ⊓ ⟨y, hy⟩ : S) = ⟨x ⊓ y, S.inf_mem hx hy⟩ := rfl

/-- Lattice structure inherited by a Riesz subspace `S`. -/
instance instLatticeCoe [IsOrderedAddMonoid E] (S : RieszSubspace E) : Lattice S :=
  Subtype.coe_injective.lattice Subtype.val .rfl .rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Translation-monotone ordered additive monoid structure inherited by `S`. -/
instance instIsOrderedAddMonoidCoe [IsOrderedAddMonoid E] (S : RieszSubspace E) :
    IsOrderedAddMonoid S :=
  Function.Injective.isOrderedAddMonoid Subtype.val (fun _ _ ↦ rfl) .rfl

/-- Positive scalar monotonicity inherited by `S`. -/
instance instPosSMulMonoCoe [PosSMulMono ℝ E] (S : RieszSubspace E) :
    PosSMulMono ℝ S where
  smul_le_smul_of_nonneg_left _ hr _ _ h := smul_le_smul_of_nonneg_left (α := ℝ) (β := E) h hr

/-- Positive-vector scalar monotonicity inherited by `S`. -/
instance instSMulPosMonoCoe [SMulPosMono ℝ E] (S : RieszSubspace E) :
    SMulPosMono ℝ S where
  smul_le_smul_of_nonneg_right _ hx _ _ h := smul_le_smul_of_nonneg_right (α := ℝ) (β := E) h hx

/-- Archimedeanness inherited by a Riesz subspace `S` of an Archimedean space `E`. -/
instance instIsArchimedeanLatticeGroupCoe [IsArchimedeanLatticeGroup E] (S : RieszSubspace E) :
    IsArchimedeanLatticeGroup S where
  eq_zero_of_forall_nsmul_le _ _ hx hy hb :=
    Subtype.ext (IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le hx hy fun n ↦ hb n)

/-- Coercion of `x⁺ : S` to `E` is `(x : E)⁺`. -/
@[simp, grind =] lemma coe_posPart [IsOrderedAddMonoid E] {S : RieszSubspace E} (x : S) :
    ((x⁺ : S) : E) = (x : E)⁺ := rfl

/-- Coercion of `x⁻ : S` to `E` is `(x : E)⁻`. -/
@[simp, grind =] lemma coe_negPart [IsOrderedAddMonoid E] {S : RieszSubspace E} (x : S) :
    ((x⁻ : S) : E) = (x : E)⁻ := rfl

/-- Coercion of `|x| : S` to `E` is `|(x : E)|`. -/
@[simp, grind =] lemma coe_abs [IsOrderedAddMonoid E] {S : RieszSubspace E} (x : S) :
    ((|x| : S) : E) = |(x : E)| := rfl

/-! #### Subtype Embedding and Inclusion -/

section Morphisms

variable [IsOrderedAddMonoid E]

/-- Canonical embedding `S → E` as a bundled `RieszHom ℝ S E`. -/
protected def subtype (S : RieszSubspace E) : RieszHom ℝ S E where
  toLinearMap := S.toSubmodule.subtype
  map_sup' _ _ := rfl

/-- Definitional unfolding of `RieszSubspace.subtype`. -/
lemma subtype_def (S : RieszSubspace E) :
    S.subtype = ⟨S.toSubmodule.subtype, fun _ _ ↦ rfl⟩ := rfl

/-- Evaluating `S.subtype` at `x` returns `(x : E)`. -/
@[simp] lemma subtype_apply (S : RieszSubspace E) (x : S) : S.subtype x = x := rfl

/-- `S.subtype` is injective. -/
theorem subtype_injective (S : RieszSubspace E) : Function.Injective S.subtype :=
  Subtype.coe_injective

/-- Canonical inclusion `S → T` for `S ≤ T` as a bundled `RieszHom ℝ S T`. -/
def inclusion {S T : RieszSubspace E} (h : S ≤ T) : RieszHom ℝ S T where
  toLinearMap := Submodule.inclusion h
  map_sup' _ _ := rfl

/-- Definitional unfolding of `RieszSubspace.inclusion`. -/
lemma inclusion_def {S T : RieszSubspace E} (h : S ≤ T) :
    inclusion h = ⟨Submodule.inclusion h, fun _ _ ↦ rfl⟩ := rfl

/-- Evaluating `RieszSubspace.inclusion h` at `x` returns `⟨x, h x.2⟩`. -/
@[simp] lemma inclusion_apply {S T : RieszSubspace E} (h : S ≤ T) (x : S) :
    (inclusion h x : E) = x := rfl

/-- `RieszSubspace.inclusion h` is injective. -/
theorem inclusion_injective {S T : RieszSubspace E} (h : S ≤ T) :
    Function.Injective (inclusion h) :=
  Set.inclusion_injective h

/-- Composing `T.subtype` with `inclusion h` yields `S.subtype`. -/
@[simp, grind =] lemma subtype_comp_inclusion {S T : RieszSubspace E} (h : S ≤ T) :
    T.subtype.comp (inclusion h) = S.subtype := rfl

/-- `inclusion le_rfl = RieszHom.id ℝ S`. -/
@[simp, grind =] lemma inclusion_rfl (S : RieszSubspace E) :
    inclusion (le_refl S) = RieszHom.id ℝ S := rfl

end Morphisms

end Basic

section MapComapRange

variable {E F G : Type*}
  [AddCommGroup E] [Lattice E] [Module ℝ E]
  [AddCommGroup F] [Lattice F] [Module ℝ F]
  [AddCommGroup G] [Lattice G] [Module ℝ G]

/-- Preimage of a Riesz subspace under a bundled `RieszHom`. -/
def comap (f : RieszHom ℝ E F) (T : RieszSubspace F) : RieszSubspace E where
  toSubmodule := T.toSubmodule.comap f.toLinearMap
  sup_mem' {x y} hx hy := by
    change f (x ⊔ y) ∈ T
    rw [map_sup f]
    exact T.sup_mem hx hy

/-- Definitional unfolding of `RieszSubspace.comap`. -/
lemma comap_def (f : RieszHom ℝ E F) (T : RieszSubspace F) :
    comap f T = ⟨T.toSubmodule.comap f.toLinearMap, fun _ _ hx hy ↦
      by change f _ ∈ T; rw [map_sup f]; exact T.sup_mem hx hy⟩ := rfl

/-- Membership in `T.comap f` is equivalent to `f x ∈ T`. -/
@[simp, grind =] lemma mem_comap {f : RieszHom ℝ E F} {T : RieszSubspace F} {x : E} :
    x ∈ T.comap f ↔ f x ∈ T := Iff.rfl

/-- Coercion of `T.comap f` to `Set E` is `f ⁻¹' T`. -/
@[simp, grind =] lemma coe_comap (f : RieszHom ℝ E F) (T : RieszSubspace F) :
    ((T.comap f : RieszSubspace E) : Set E) = f ⁻¹' T := rfl

/-- `(T.comap f).toSubmodule = T.toSubmodule.comap f.toLinearMap`. -/
@[simp, grind =] lemma comap_toSubmodule (f : RieszHom ℝ E F) (T : RieszSubspace F) :
    (T.comap f).toSubmodule = T.toSubmodule.comap f.toLinearMap := rfl

/-- `comap` under `RieszHom.id ℝ E` is the identity. -/
@[simp, grind =] lemma comap_id (S : RieszSubspace E) : S.comap (RieszHom.id ℝ E) = S := rfl

/-- Composition law for `comap`. -/
@[simp, grind =] lemma comap_comap (T : RieszSubspace G) (g : RieszHom ℝ F G)
    (f : RieszHom ℝ E F) : (T.comap g).comap f = T.comap (g.comp f) := rfl

/-- Monotonicity of `comap`. -/
theorem comap_mono {f : RieszHom ℝ E F} {T₁ T₂ : RieszSubspace F} (h : T₁ ≤ T₂) :
    T₁.comap f ≤ T₂.comap f := Set.preimage_mono h

/-- `comap` preserves `⊤`. -/
@[simp, grind =] lemma comap_top (f : RieszHom ℝ E F) : (⊤ : RieszSubspace F).comap f = ⊤ := rfl

/-- `comap` preserves `⊓`. -/
@[simp, grind =] lemma comap_inf (f : RieszHom ℝ E F) (T₁ T₂ : RieszSubspace F) :
    (T₁ ⊓ T₂).comap f = T₁.comap f ⊓ T₂.comap f := rfl

/-- Direct image of a Riesz subspace under a bundled `RieszHom`. -/
def map (f : RieszHom ℝ E F) (S : RieszSubspace E) : RieszSubspace F where
  toSubmodule := S.toSubmodule.map f.toLinearMap
  sup_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x ⊔ y, S.sup_mem hx hy, map_sup f x y⟩

/-- Definitional unfolding of `RieszSubspace.map`. -/
lemma map_def (f : RieszHom ℝ E F) (S : RieszSubspace E) :
    map f S = ⟨S.toSubmodule.map f.toLinearMap, by
      rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨x ⊔ y, S.sup_mem hx hy, map_sup f x y⟩⟩ := rfl

/-- Membership in `S.map f`. -/
@[simp, grind =] lemma mem_map {f : RieszHom ℝ E F} {S : RieszSubspace E} {y : F} :
    y ∈ S.map f ↔ ∃ x ∈ S, f x = y := Iff.rfl

/-- Coercion of `S.map f` to `Set F` is `f '' S`. -/
@[simp, grind =] lemma coe_map (f : RieszHom ℝ E F) (S : RieszSubspace E) :
    ((S.map f : RieszSubspace F) : Set F) = f '' S := rfl

/-- `(S.map f).toSubmodule = S.toSubmodule.map f.toLinearMap`. -/
@[simp, grind =] lemma map_toSubmodule (f : RieszHom ℝ E F) (S : RieszSubspace E) :
    (S.map f).toSubmodule = S.toSubmodule.map f.toLinearMap := rfl

/-- Image of a member lies in `S.map f`. -/
theorem mem_map_of_mem (f : RieszHom ℝ E F) {S : RieszSubspace E} {x : E} (hx : x ∈ S) :
    f x ∈ S.map f := Set.mem_image_of_mem f hx

/-- `map` under `RieszHom.id ℝ E` is the identity. -/
@[simp, grind =] lemma map_id (S : RieszSubspace E) : S.map (RieszHom.id ℝ E) = S :=
  toSubmodule_injective (Submodule.map_id S.toSubmodule)

/-- Composition law for `map`. -/
@[simp, grind =] lemma map_map (g : RieszHom ℝ F G) (f : RieszHom ℝ E F) (S : RieszSubspace E) :
    (S.map f).map g = S.map (g.comp f) :=
  toSubmodule_injective (Submodule.map_comp f.toLinearMap g.toLinearMap S.toSubmodule).symm

/-- Monotonicity of `map`. -/
theorem map_mono {f : RieszHom ℝ E F} {S₁ S₂ : RieszSubspace E} (h : S₁ ≤ S₂) :
    S₁.map f ≤ S₂.map f := Set.image_mono h

/-- Galois connection between `map f` and `comap f`. -/
theorem gc_map_comap (f : RieszHom ℝ E F) : GaloisConnection (map f) (comap f) :=
  fun _ _ ↦ Set.image_subset_iff

/-- `map f S ≤ T ↔ S ≤ comap f T`. -/
theorem map_le_iff_le_comap {f : RieszHom ℝ E F} {S : RieszSubspace E} {T : RieszSubspace F} :
    S.map f ≤ T ↔ S ≤ T.comap f := gc_map_comap f S T

/-- `map f ⊥ = ⊥`. -/
@[simp, grind =] lemma map_bot (f : RieszHom ℝ E F) : (⊥ : RieszSubspace E).map f = ⊥ :=
  (gc_map_comap f).l_bot

/-- The range of a bundled Riesz homomorphism `f : RieszHom ℝ E F` as a `RieszSubspace F`. -/
def range (f : RieszHom ℝ E F) : RieszSubspace F :=
  (map f ⊤).copy (Set.range f) Set.image_univ.symm

/-- Definitional unfolding of `RieszSubspace.range`. -/
lemma range_def (f : RieszHom ℝ E F) :
    range f = (map f ⊤).copy (Set.range f) Set.image_univ.symm := rfl

/-- Coercion of `RieszSubspace.range f` to `Set F` is `Set.range f`. -/
@[simp, grind =] lemma coe_range (f : RieszHom ℝ E F) :
    ((range f : RieszSubspace F) : Set F) = Set.range f := rfl

/-- Membership in `RieszSubspace.range f` is `∃ x, f x = y`. -/
@[simp, grind =] lemma mem_range {f : RieszHom ℝ E F} {y : F} :
    y ∈ range f ↔ ∃ x : E, f x = y := Iff.rfl

/-- `(range f).toSubmodule = LinearMap.range f.toLinearMap`. -/
@[simp, grind =] lemma range_toSubmodule (f : RieszHom ℝ E F) :
    (range f).toSubmodule = LinearMap.range f.toLinearMap :=
  Submodule.ext fun y ↦ by
    change (∃ x : E, f x = y) ↔ y ∈ LinearMap.range f.toLinearMap
    simp only [LinearMap.mem_range, RieszHom.coe_toLinearMap]

/-- `f x` always lies in `RieszSubspace.range f`. -/
theorem mem_range_self (f : RieszHom ℝ E F) (x : E) : f x ∈ range f := ⟨x, rfl⟩

/-- `RieszSubspace.range f = (⊤ : RieszSubspace E).map f`. -/
theorem range_eq_map (f : RieszHom ℝ E F) : range f = (⊤ : RieszSubspace E).map f := by
  ext y; simp

end MapComapRange

section RangeEquiv

variable {E F : Type*}
  [AddCommGroup E] [Lattice E] [Module ℝ E]
  [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [Module ℝ F]

/-- Any injective `RieszHom ℝ E F` yields a `RieszEquiv` from `E` onto `RieszSubspace.range f`. -/
noncomputable def rangeEquiv (f : RieszHom ℝ E F) (hf : Function.Injective f) :
    RieszEquiv ℝ E (range f) :=
  let fR : RieszHom ℝ E (range f) :=
    { toFun := fun x ↦ ⟨f x, mem_range_self f x⟩
      map_add' := fun x y ↦ Subtype.ext (map_add f x y)
      map_smul' := fun r x ↦ Subtype.ext (map_smul f r x)
      map_sup' := fun x y ↦ Subtype.ext (map_sup f x y) }
  RieszEquiv.ofBijective fR
    ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩

/-- Forward evaluation of `RieszSubspace.rangeEquiv`. -/
@[simp, grind =] lemma coe_rangeEquiv_apply (f : RieszHom ℝ E F) (hf : Function.Injective f)
    (x : E) : ((rangeEquiv f hf x : range f) : F) = f x := rfl

/-- Evaluating `f` on `(rangeEquiv f hf).symm y` recovers `(y : F)`. -/
@[simp, grind =] lemma apply_rangeEquiv_symm (f : RieszHom ℝ E F) (hf : Function.Injective f)
    (y : range f) : f ((rangeEquiv f hf).symm y) = y :=
  congrArg Subtype.val ((rangeEquiv f hf).apply_symm_apply y)

end RangeEquiv

/-! ### Section 2: Generated Riesz Subspaces (`RieszSubspace.span`) -/

section Span

variable {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]

/-- The smallest Riesz subspace of `E` containing a subset `s : Set E`. -/
def span (s : Set E) : RieszSubspace E :=
  sInf {L : RieszSubspace E | s ⊆ L}

/-- Definitional unfolding of `RieszSubspace.span`. -/
lemma span_def (s : Set E) : span s = sInf {L : RieszSubspace E | s ⊆ L} := rfl

/-- Characterization of membership in `RieszSubspace.span s`. -/
theorem mem_span {s : Set E} {x : E} :
    x ∈ span s ↔ ∀ L : RieszSubspace E, s ⊆ L → x ∈ L := by
  rw [span_def, mem_sInf]; rfl

/-- Every element of `s` belongs to `RieszSubspace.span s`. -/
@[simp] theorem subset_span {s : Set E} : s ⊆ (span s : Set E) :=
  fun _ hx ↦ mem_span.mpr fun _ hL ↦ hL hx

/-- Membership in `RieszSubspace.span s` from membership in `s`. -/
theorem mem_span_of_mem {s : Set E} {x : E} (hx : x ∈ s) : x ∈ span s := subset_span hx

/-- Universal property of `RieszSubspace.span`: `span s ≤ L ↔ s ⊆ L`. -/
theorem span_le {s : Set E} {L : RieszSubspace E} : span s ≤ L ↔ s ⊆ L :=
  ⟨fun h ↦ subset_span.trans h, fun h ↦ sInf_le h⟩

/-- Monotonicity of `RieszSubspace.span`. -/
@[gcongr] theorem span_mono {s t : Set E} (h : s ⊆ t) : span s ≤ span t :=
  span_le.mpr (h.trans subset_span)

/-- For any Riesz subspace `L`, `span (L : Set E) = L`. -/
@[simp, grind =] theorem span_eq (L : RieszSubspace E) : span (L : Set E) = L :=
  le_antisymm (span_le.mpr Set.Subset.rfl) subset_span

section
variable (E)
/-- Galois insertion between `RieszSubspace.span` and coercion to `Set E`. -/
protected def gi :
    GaloisInsertion (span : Set E → RieszSubspace E) (↑) where
  choice s _ := span s
  gc _ _ := span_le
  le_l_u _ := subset_span
  choice_eq _ _ := rfl
end

/-- `RieszSubspace.span ∅ = ⊥`. -/
@[simp, grind =] theorem span_empty : span (∅ : Set E) = ⊥ :=
  (RieszSubspace.gi E).gc.l_bot

/-- `RieszSubspace.span Set.univ = ⊤`. -/
@[simp, grind =] theorem span_univ : span (Set.univ : Set E) = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ subset_span (Set.mem_univ _)

/-- `RieszSubspace.span (s ∪ t) = span s ⊔ span t`. -/
@[simp] theorem span_union (s t : Set E) : span (s ∪ t) = span s ⊔ span t :=
  (RieszSubspace.gi E).gc.l_sup

/-- `Submodule.span ℝ s ≤ (RieszSubspace.span s).toSubmodule`. -/
theorem submodule_span_le_span (s : Set E) :
    Submodule.span ℝ s ≤ (span s).toSubmodule :=
  Submodule.span_le.mpr subset_span

/-- The Riesz span of `s` equals the Riesz span of `Submodule.span ℝ s`. -/
@[simp] theorem span_submodule_span (s : Set E) :
    span (Submodule.span ℝ s : Set E) = span s :=
  le_antisymm (span_le.mpr (submodule_span_le_span s))
    (span_mono Submodule.subset_span)

/-- Induction principle for membership in `RieszSubspace.span s`. -/
@[elab_as_elim]
theorem span_induction {s : Set E} {p : (x : E) → x ∈ span s → Prop}
    (mem : ∀ (x) (h : x ∈ s), p x (subset_span h))
    (zero : p 0 (span s).zero_mem)
    (add : ∀ x y hx hy, p x hx → p y hy → p (x + y) ((span s).add_mem hx hy))
    (smul : ∀ (r : ℝ) x hx, p x hx → p (r • x) ((span s).smul_mem r hx))
    (sup : ∀ x y hx hy, p x hx → p y hy → p (x ⊔ y) ((span s).sup_mem hx hy))
    {x : E} (hx : x ∈ span s) : p x hx := by
  let L : RieszSubspace E :=
    { carrier := {y : E | ∃ hy : y ∈ span s, p y hy}
      zero_mem' := ⟨(span s).zero_mem, zero⟩
      add_mem' := fun ⟨hx₁, hpx⟩ ⟨hy₁, hpy⟩ ↦ ⟨(span s).add_mem hx₁ hy₁, add _ _ hx₁ hy₁ hpx hpy⟩
      smul_mem' := fun r _ ⟨hx₁, hpx⟩ ↦ ⟨(span s).smul_mem r hx₁, smul r _ hx₁ hpx⟩
      sup_mem' := fun _ _ ⟨hx₁, hpx⟩ ⟨hy₁, hpy⟩ ↦
        ⟨(span s).sup_mem hx₁ hy₁, sup _ _ hx₁ hy₁ hpx hpy⟩ }
  have hle : span s ≤ L := span_le.mpr fun y hy ↦ ⟨subset_span hy, mem y hy⟩
  exact (hle hx).elim fun _ hp ↦ hp

/-- Two `RieszHom ℝ E F` maps agree on `RieszSubspace.span s` if and only if they agree on `s`. -/
theorem eqOn_span_iff {F : Type*} [AddCommGroup F] [Lattice F] [Module ℝ F]
    {s : Set E} {f g : RieszHom ℝ E F} :
    Set.EqOn f g (span s : Set E) ↔ Set.EqOn f g s := by
  refine ⟨fun h x hx ↦ h (subset_span hx), fun h x hx ↦ ?_⟩
  induction hx using span_induction with
  | mem y hy => exact h hy
  | zero => rw [map_zero, map_zero]
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz]
  | smul r y _ hy => rw [map_smul, map_smul, hy]
  | sup y z _ _ hy hz => rw [map_sup, map_sup, hy, hz]

/-- If two `RieszHom ℝ E F` maps agree on `s : Set E`, they agree on `RieszSubspace.span s`. -/
theorem eqOn_span {F : Type*} [AddCommGroup F] [Lattice F] [Module ℝ F]
    {s : Set E} {f g : RieszHom ℝ E F} (h : Set.EqOn f g s) ⦃x : E⦄ (hx : x ∈ span s) :
    f x = g x :=
  eqOn_span_iff.mpr h hx

/-- Image of a generated Riesz subspace under a `RieszHom`:
`RieszSubspace.map f (RieszSubspace.span s) = RieszSubspace.span (f '' s)`. -/
@[simp] theorem map_span {F : Type*} [AddCommGroup F] [Lattice F] [Module ℝ F]
    (f : RieszHom ℝ E F) (s : Set E) :
    (span s).map f = span (f '' s) :=
  le_antisymm
    (map_le_iff_le_comap.mpr (span_le.mpr fun _ hx ↦ subset_span (Set.mem_image_of_mem f hx)))
    (span_le.mpr (Set.image_subset_iff.mpr fun _ hx ↦ mem_map_of_mem f (subset_span hx)))

end Span

end RieszSubspace

/-! ### Section 3: Principal Order Ideals (`VectorLattice.principalOrderIdeal`) -/

section PrincipalOrderIdeal

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E]

/-- The principal order ideal generated by `u : E`, bundled as a `RieszSubspace E` with carrier
`{x : E | ∃ c : ℝ, 0 ≤ c ∧ |x| ≤ c • |u|}`. -/
def principalOrderIdeal (u : E) : RieszSubspace E where
  carrier := {x : E | ∃ c : ℝ, 0 ≤ c ∧ |x| ≤ c • |u|}
  zero_mem' := ⟨0, le_rfl, by simp⟩
  add_mem' {x y} := by
    rintro ⟨c₁, hc₁, hx⟩ ⟨c₂, hc₂, hy⟩
    refine ⟨c₁ + c₂, add_nonneg hc₁ hc₂, ?_⟩
    rw [add_smul]
    exact (abs_add_le x y).trans (add_le_add hx hy)
  smul_mem' r {x} := by
    rintro ⟨c, hc, hx⟩
    refine ⟨|r| * c, mul_nonneg (abs_nonneg r) hc, ?_⟩
    rw [VectorLattice.abs_smul, mul_smul]
    exact smul_le_smul_of_nonneg_left hx (abs_nonneg r)
  sup_mem' {x y} := by
    rintro ⟨c₁, hc₁, hx⟩ ⟨c₂, hc₂, hy⟩
    refine ⟨max c₁ c₂, le_max_of_le_left hc₁, ?_⟩
    have hsmul1 : c₁ • |u| ≤ max c₁ c₂ • |u| :=
      smul_le_smul_of_nonneg_right (le_max_left c₁ c₂) (abs_nonneg u)
    have hsmul2 : c₂ • |u| ≤ max c₁ c₂ • |u| :=
      smul_le_smul_of_nonneg_right (le_max_right c₁ c₂) (abs_nonneg u)
    have hle_sup : |x ⊔ y| ≤ |x| ⊔ |y| := by
      refine sup_le (sup_le (le_sup_of_le_left (le_abs_self x))
        (le_sup_of_le_right (le_abs_self y))) ?_
      rw [neg_sup]
      exact inf_le_left.trans (le_sup_of_le_left (neg_le_abs x))
    exact hle_sup.trans (sup_le (hx.trans hsmul1) (hy.trans hsmul2))

/-- Definitional unfolding of `VectorLattice.principalOrderIdeal`. -/
lemma principalOrderIdeal_def (u : E) :
    (principalOrderIdeal u : Set E) = {x : E | ∃ c : ℝ, 0 ≤ c ∧ |x| ≤ c • |u|} := rfl

/-- Membership characterization for `VectorLattice.principalOrderIdeal u`. -/
@[simp, grind =]
theorem mem_principalOrderIdeal_iff {u x : E} :
    x ∈ principalOrderIdeal u ↔ ∃ c : ℝ, 0 ≤ c ∧ |x| ≤ c • |u| := Iff.rfl

/-- Simplified membership characterization for `principalOrderIdeal u` when `0 ≤ u`. -/
theorem mem_principalOrderIdeal_iff_of_nonneg {u : E} (hu : 0 ≤ u) {x : E} :
    x ∈ principalOrderIdeal u ↔ ∃ c : ℝ, 0 ≤ c ∧ |x| ≤ c • u := by
  simp only [mem_principalOrderIdeal_iff, abs_of_nonneg hu]

/-- `principalOrderIdeal u` is an order ideal (`VectorLattice.IsOrderIdeal`). -/
theorem isOrderIdeal_principalOrderIdeal (u : E) :
    IsOrderIdeal (principalOrderIdeal u).toSubmodule := by
  rintro x y hxy ⟨c, hc, hy⟩
  exact ⟨c, hc, hxy.trans hy⟩

/-- Every element belongs to the principal order ideal it generates. -/
theorem mem_principalOrderIdeal_self (u : E) : u ∈ principalOrderIdeal u :=
  ⟨1, zero_le_one, by rw [one_smul]⟩

/-- Monotonicity of `principalOrderIdeal` on nonnegative elements. -/
theorem principalOrderIdeal_mono {u v : E} (hu : 0 ≤ u) (huv : u ≤ v) :
    principalOrderIdeal u ≤ principalOrderIdeal v := by
  intro x hx
  obtain ⟨c, hc, hxc⟩ := (mem_principalOrderIdeal_iff_of_nonneg hu).mp hx
  rw [mem_principalOrderIdeal_iff_of_nonneg (hu.trans huv)]
  exact ⟨c, hc, hxc.trans (smul_le_smul_of_nonneg_left huv hc)⟩

/-- `principalOrderIdeal u ≤ principalOrderIdeal (u ⊔ v)` for `0 ≤ u, v`. -/
theorem principalOrderIdeal_le_sup_left {u v : E} (hu : 0 ≤ u) (_hv : 0 ≤ v) :
    principalOrderIdeal u ≤ principalOrderIdeal (u ⊔ v) :=
  principalOrderIdeal_mono hu le_sup_left

/-- `principalOrderIdeal v ≤ principalOrderIdeal (u ⊔ v)` for `0 ≤ u, v`. -/
theorem principalOrderIdeal_le_sup_right {u v : E} (_hu : 0 ≤ u) (hv : 0 ≤ v) :
    principalOrderIdeal v ≤ principalOrderIdeal (u ⊔ v) :=
  principalOrderIdeal_mono hv le_sup_right

/-- For `0 ≤ u`, `⟨u, mem_principalOrderIdeal_self u⟩` is a strong order unit of the Riesz
subspace `principalOrderIdeal u`. -/
theorem isStrongOrderUnit_principalOrderIdeal {u : E} (hu : 0 ≤ u) :
    Order.IsStrongOrderUnit (⟨u, mem_principalOrderIdeal_self u⟩ : principalOrderIdeal u) := by
  refine ⟨Subtype.coe_le_coe.mp hu, fun x ↦ ?_⟩
  obtain ⟨c, hc, hxc⟩ := (mem_principalOrderIdeal_iff_of_nonneg hu).mp x.property
  obtain ⟨n, hn⟩ := exists_nat_ge c
  refine ⟨n, Subtype.coe_le_coe.mp ?_⟩
  change |(x : E)| ≤ n • u
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  exact hxc.trans (smul_le_smul_of_nonneg_right hn hu)

/-- `principalOrderIdeal u` is unchanged when `u` is replaced by `|u|`. -/
@[simp] theorem principalOrderIdeal_abs (u : E) :
    principalOrderIdeal |u| = principalOrderIdeal u := by
  ext x
  simp only [mem_principalOrderIdeal_iff, abs_abs]

/-- `principalOrderIdeal 0 = ⊥`. -/
@[simp] theorem principalOrderIdeal_zero : principalOrderIdeal (0 : E) = ⊥ := by
  ext x
  simp only [mem_principalOrderIdeal_iff, abs_zero, smul_zero]
  constructor
  · rintro ⟨_, _, hle⟩
    rw [RieszSubspace.mem_bot]
    exact le_antisymm ((le_abs_self x).trans hle) (neg_nonpos.mp ((neg_le_abs x).trans hle))
  · intro hx
    rw [RieszSubspace.mem_bot] at hx
    subst hx
    exact ⟨0, le_rfl, by simp⟩

/-- Positive witness: the principal order ideal generated by `(1, 0)` in `ℝ × ℝ` is strictly
between `⊥` and `⊤`. -/
theorem bot_lt_principalOrderIdeal_fst_lt_top :
    (⊥ : RieszSubspace (ℝ × ℝ)) < principalOrderIdeal ((1, 0) : ℝ × ℝ) ∧
    principalOrderIdeal ((1, 0) : ℝ × ℝ) < ⊤ := by
  refine ⟨lt_of_le_of_ne bot_le fun h ↦ ?_, lt_of_le_of_ne le_top fun h ↦ ?_⟩
  · have hmem : ((1, 0) : ℝ × ℝ) ∈ (⊥ : RieszSubspace (ℝ × ℝ)) := by
      rw [h]
      exact mem_principalOrderIdeal_self _
    rw [RieszSubspace.mem_bot] at hmem
    exact one_ne_zero (congrArg Prod.fst hmem)
  · have hmem : ((0, 1) : ℝ × ℝ) ∈ principalOrderIdeal ((1, 0) : ℝ × ℝ) := by
      rw [h]
      trivial
    obtain ⟨c, _, hc⟩ := (mem_principalOrderIdeal_iff_of_nonneg
      (show (0 : ℝ × ℝ) ≤ (1, 0) by exact ⟨zero_le_one, le_rfl⟩)).mp hmem
    have h2 : |(1 : ℝ)| ≤ c * (0 : ℝ) := hc.2
    norm_num at h2

end PrincipalOrderIdeal

end VectorLattice
