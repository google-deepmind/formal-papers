module

public import PaperLib.Algebra.VectorLattice.OrderCauchy
public import PaperLib.Algebra.VectorLattice.OrthogonallyAdditive
public import PaperLib.Analysis.Normed.BanachLattice.OrderConvergence
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Dedekind Completeness Bridges, Regular Riesz Sublattices, and Unbounded Order Convergence

Reusable Riesz-space completeness bridges, regular vector sublattices, unbounded order (`uo`-)
convergence (extending `PaperLib.Analysis.Normed.BanachLattice.OrderConvergence`), and relatively
uniform (`ru`-) convergence built on
`PaperLib.Algebra.VectorLattice.OrderConvergence`,
`PaperLib.Algebra.VectorLattice.OrderCauchy`,
`PaperLib.Algebra.VectorLattice.OrthogonallyAdditive`, and
`PaperLib.Analysis.Normed.BanachLattice.OrderConvergence`:

1. **Dedekind completeness and Dedekind $\sigma$-completeness bridges**: building on
   `PaperLib.VectorLattice.IsDedekindComplete` and `PaperLib.VectorLattice.IsDedekindSigmaComplete`
   from `PaperLib.Algebra.VectorLattice.OrderCauchy`, we provide the sequential characterization
   `PaperLib.VectorLattice.isDedekindSigmaComplete_iff_forall_nat`, dual greatest-lower-bound
   lemmas in ordered abelian groups (`PaperLib.VectorLattice.exists_isGLB_of_isDedekindComplete`,
   `PaperLib.VectorLattice.exists_isGLB_countable_of_isDedekindSigmaComplete`),
   Abramovich–Sirotkin strong order convergence equivalence
   (`PaperLib.VectorLattice.orderTendsto_iff_strongOrderTendsto_of_isDedekindComplete`), bridge
   from `ConditionallyCompleteLattice`
   (`PaperLib.VectorLattice.IsDedekindComplete.of_conditionallyCompleteLattice`), and the function
   space instance `PaperLib.VectorLattice.instIsDedekindCompletePi` on `X → E` (including `X → ℝ`).
2. **Riesz sublattices and regular vector sublattices**: bundled sublattices
   `PaperLib.VectorLattice.RieszSublattice` extending `Submodule ℝ E` (with
   `RieszSublattice.mkOfSup` and `RieszSublattice.ofIsOrderIdeal`), canonical vector-lattice and
   Archimedean instances on `↥L`, regularity (`PaperLib.VectorLattice.IsRegularSublattice`),
   lifting of suprema, infima, decreasing nets, and order convergence, the
   Azouzi / Gao–Troitsky–Xanthos sequential lifting theorem
   (`PaperLib.VectorLattice.IsRegularSublattice.orderTendsto_nat_iff_coe`), regularity of order
   ideals, and a non-regular sublattice witness in `(ℕ → ℝ) × ℝ`.
3. **Unbounded order (`UoTendsto`) extensions and relatively uniform (`RuTendsto`) convergence**:
   building on `PaperLib.VectorLattice.UoTendsto` from
   `PaperLib.Analysis.Normed.BanachLattice.OrderConvergence`, we establish equivalence of net and
   sequential `UoTendsto` under `IsDedekindSigmaComplete`
   (`PaperLib.VectorLattice.uoTendsto_nat_iff_seq`), equivalence of `UoTendsto` and `OrderTendsto`
   on order-bounded sets (`PaperLib.VectorLattice.uoTendsto_iff_orderTendsto_of_isOrderBoundedSet`),
   the Gao–Troitsky–Xanthos pointwise characterization on `X → ℝ`
   (`PaperLib.VectorLattice.uoTendsto_pi_real_iff`,
   `PaperLib.VectorLattice.exists_uoTendsto_pi_real_iff`), Archimedean implication
   `PaperLib.VectorLattice.RuTendsto.orderTendsto`, and non-Archimedean sharpness on `ℝ ×ₗ ℝ`
   (`PaperLib.VectorLattice.exists_ruTendsto_and_not_orderTendsto_realLexProd`).

## Main declarations

- `PaperLib.VectorLattice.isDedekindSigmaComplete_iff_forall_nat`,
  `PaperLib.VectorLattice.exists_isGLB_of_isDedekindComplete`,
  `PaperLib.VectorLattice.exists_isGLB_countable_of_isDedekindSigmaComplete`,
  `PaperLib.VectorLattice.IsDedekindComplete.of_conditionallyCompleteLattice`,
  `PaperLib.VectorLattice.instIsDedekindCompletePi`,
  `PaperLib.VectorLattice.orderTendsto_iff_strongOrderTendsto_of_isDedekindComplete`
- `PaperLib.VectorLattice.RieszSublattice`, `PaperLib.VectorLattice.RieszSublattice.mkOfSup`,
  `PaperLib.VectorLattice.RieszSublattice.ofIsOrderIdeal`,
  `PaperLib.VectorLattice.IsRegularSublattice`,
  `PaperLib.VectorLattice.isRegularSublattice_iff_isGLB_zero`,
  `PaperLib.VectorLattice.IsRegularSublattice.isLUB_image_coe_of_nontrivial`,
  `PaperLib.VectorLattice.IsRegularSublattice.isGLB_image_coe`,
  `PaperLib.VectorLattice.IsRegularSublattice.tendstoDown_coe_iff`,
  `PaperLib.VectorLattice.IsRegularSublattice.orderTendsto_coe`,
  `PaperLib.VectorLattice.IsRegularSublattice.orderTendsto_nat_iff_coe`
- `PaperLib.VectorLattice.uoTendsto_nat_iff_seq`,
  `PaperLib.VectorLattice.uoTendsto_iff_orderTendsto_of_isOrderBoundedSet`,
  `PaperLib.VectorLattice.uoTendsto_pi_real_iff`,
  `PaperLib.VectorLattice.exists_uoTendsto_pi_real_iff`,
  `PaperLib.VectorLattice.exists_uoTendsto_and_not_orderTendsto`
- `PaperLib.VectorLattice.RuTendsto`, `PaperLib.VectorLattice.RuTendsto.orderTendsto`,
  `PaperLib.VectorLattice.exists_ruTendsto_and_not_orderTendsto_realLexProd`

## References

* Youssef Azouzi, Mohamed Amine Ben Amor, *On compact operators between lattice normed spaces*,
  arXiv:1903.00370 (2019) (source licensed under CC BY 4.0).
-/

public section

open scoped Topology
open VectorLattice

namespace PaperLib

namespace VectorLattice

/-! ### Section 1: Dedekind Completeness and Dedekind $\sigma$-Completeness Bridges -/

section DedekindCompleteness

/-- Sequential characterization: `E` is Dedekind $\sigma$-complete if and only if every sequence
`g : ℕ → E` with bounded-above range admits a least upper bound. Compatibility alias for
`PaperLib.VectorLattice.isDedekindSigmaComplete_iff_seq`. -/
theorem isDedekindSigmaComplete_iff_forall_nat {E : Type*} [PartialOrder E] :
    IsDedekindSigmaComplete E ↔
      ∀ g : ℕ → E, BddAbove (Set.range g) → ∃ x : E, IsLUB (Set.range g) x :=
  isDedekindSigmaComplete_iff_seq

namespace IsDedekindComplete

/-- Every `ConditionallyCompleteLattice` is Dedekind complete via `sSup`. Compatibility alias
for `PaperLib.VectorLattice.instIsDedekindCompleteOfConditionallyCompleteLattice`. -/
theorem of_conditionallyCompleteLattice (E : Type*) [ConditionallyCompleteLattice E] :
    IsDedekindComplete E :=
  instIsDedekindCompleteOfConditionallyCompleteLattice

end IsDedekindComplete

/-- In a Dedekind complete ordered abelian group, every nonempty subset bounded below admits a
greatest lower bound. Compatibility alias for
`PaperLib.VectorLattice.IsDedekindComplete.exists_isGLB`. -/
theorem exists_isGLB_of_isDedekindComplete {E : Type*} [AddCommGroup E] [PartialOrder E]
    [IsOrderedAddMonoid E] [IsDedekindComplete E] {S : Set E}
    (hne : S.Nonempty) (hbdd : BddBelow S) : ∃ x : E, IsGLB S x :=
  IsDedekindComplete.exists_isGLB hne hbdd

/-- In a Dedekind $\sigma$-complete ordered abelian group, every nonempty countable subset bounded
below admits a greatest lower bound. Compatibility alias for
`PaperLib.VectorLattice.IsDedekindSigmaComplete.exists_isGLB_countable`. -/
theorem exists_isGLB_countable_of_isDedekindSigmaComplete {E : Type*} [AddCommGroup E]
    [PartialOrder E] [IsOrderedAddMonoid E] [IsDedekindSigmaComplete E] {S : Set E}
    (hne : S.Nonempty) (hcnt : S.Countable) (hbdd : BddBelow S) : ∃ x : E, IsGLB S x :=
  IsDedekindSigmaComplete.exists_isGLB_countable hne hcnt hbdd

/-- Function spaces `X → E` into a Dedekind complete partial order `E` are Dedekind complete
(including `X → ℝ`). -/
@[expose] instance instIsDedekindCompletePi {X E : Type*} [PartialOrder E] [IsDedekindComplete E] :
    IsDedekindComplete (X → E) where
  exists_isLUB S hne hbdd := by
    obtain ⟨b, hb⟩ := hbdd
    have hex : ∀ x : X, ∃ y : E, IsLUB ((fun f : X → E ↦ f x) '' S) y := fun x ↦
      IsDedekindComplete.exists_isLUB (hne.image (fun f ↦ f x))
        ⟨b x, by rintro _ ⟨f, hf, rfl⟩; exact hb hf x⟩
    refine ⟨fun x ↦ (hex x).choose,
      ⟨fun f hf x ↦ (hex x).choose_spec.1 ⟨f, hf, rfl⟩, fun g hg x ↦ ?_⟩⟩
    exact (hex x).choose_spec.2 (by rintro _ ⟨f, hf, rfl⟩; exact hg hf x)

/-- **Abramovich–Sirotkin equivalence** under `IsDedekindComplete`: in a Dedekind complete
lattice-ordered abelian group, `OrderTendsto` and `StrongOrderTendsto` coincide on every nonempty
directed index set. -/
theorem orderTendsto_iff_strongOrderTendsto_of_isDedekindComplete {Γ E : Type*} [Preorder Γ]
    [Nonempty Γ] [IsDirectedOrder Γ] [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [IsDedekindComplete E] {x : Γ → E} {a : E} : OrderTendsto x a ↔ StrongOrderTendsto x a := by
  refine ⟨fun h ↦ ?_, StrongOrderTendsto.orderTendsto⟩
  classical
  obtain ⟨S, ⟨s₀, hs₀⟩, _, hglb, hbound⟩ := orderTendsto_iff.mp h
  obtain ⟨α₀, hα₀⟩ := hbound s₀ hs₀
  let f : Γ → E := fun β ↦ |x β - a|
  have hne : ∀ α : Γ, (f '' Set.Ici α).Nonempty := fun α ↦ ⟨f α, α, le_rfl, rfl⟩
  have hex : ∀ α : Γ, α₀ ≤ α → ∃ y : E, IsLUB (f '' Set.Ici α) y := fun α hα ↦
    IsDedekindComplete.exists_isLUB (hne α)
      ⟨s₀, by rintro _ ⟨β, hβ, rfl⟩; exact hα₀ β (hα.trans hβ)⟩
  let z : Γ → E := fun α ↦ if hα : α₀ ≤ α then (hex α hα).choose else s₀
  refine strongOrderTendsto_iff.mpr ⟨z, ⟨?_, ?_, ?_⟩, α₀, fun α hα ↦ ?_⟩
  · intro α₁ α₂ hle
    by_cases h₁ : α₀ ≤ α₁
    · have h₂ : α₀ ≤ α₂ := h₁.trans hle
      simp only [z, h₁, h₂, dite_true]
      exact (hex α₂ h₂).choose_spec.2 (by
        rintro _ ⟨β, hβ, rfl⟩; exact (hex α₁ h₁).choose_spec.1 ⟨β, hle.trans hβ, rfl⟩)
    · by_cases h₂ : α₀ ≤ α₂
      · simp only [z, h₁, h₂, dite_false, dite_true]
        exact (hex α₂ h₂).choose_spec.2 (by rintro _ ⟨β, hβ, rfl⟩; exact hα₀ β (h₂.trans hβ))
      · simp [z, h₁, h₂]
  · rintro _ ⟨α, rfl⟩
    by_cases hα : α₀ ≤ α
    · simp only [z, hα, dite_true]
      exact (abs_nonneg (x α - a)).trans ((hex α hα).choose_spec.1 ⟨α, le_rfl, rfl⟩)
    · simpa [z, hα] using hglb.1 hs₀
  · intro w hw
    refine hglb.2 fun s hs ↦ ?_
    obtain ⟨α₁, hα₁⟩ := hbound s hs
    obtain ⟨γ, hγ₀, hγ₁⟩ := exists_ge_ge α₀ α₁
    have hzγ : z γ ≤ s := by
      simp only [z, hγ₀, dite_true]
      exact (hex γ hγ₀).choose_spec.2 (by rintro _ ⟨β, hβ, rfl⟩; exact hα₁ β (hγ₁.trans hβ))
    exact (hw ⟨γ, rfl⟩).trans hzγ
  · simp only [z, hα, dite_true]
    exact (hex α hα).choose_spec.1 ⟨α, le_rfl, rfl⟩

end DedekindCompleteness

/-! ### Section 2: Riesz Sublattices and Regular Vector Sublattices -/

/-- A *Riesz sublattice* (vector sublattice) of a real vector lattice `E` is a real linear subspace
closed under binary suprema `⊔` and binary infima `⊓`. -/
structure RieszSublattice (E : Type*) [AddCommGroup E] [Lattice E] [Module ℝ E]
    extends Submodule ℝ E where
  /-- Closure of the underlying subspace under binary suprema. -/
  sup_mem' : ∀ {x y : E}, x ∈ carrier → y ∈ carrier → x ⊔ y ∈ carrier
  /-- Closure of the underlying subspace under binary infima. -/
  inf_mem' : ∀ {x y : E}, x ∈ carrier → y ∈ carrier → x ⊓ y ∈ carrier

namespace RieszSublattice
section Basic
variable {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]

/-- `SetLike` instance viewing a `RieszSublattice E` as a subset of `E`. -/
instance instSetLike : SetLike (RieszSublattice E) E where
  coe L := L.carrier
  coe_injective L M h := by cases L; cases M; congr; exact SetLike.coe_injective h

/-- Partial order on `RieszSublattice E` given by set inclusion. -/
instance instPartialOrder : PartialOrder (RieszSublattice E) :=
  .ofSetLike (RieszSublattice E)

/-- Two Riesz sublattices are equal if and only if they contain the same elements. -/
@[ext] theorem ext {L M : RieszSublattice E} (h : ∀ x, x ∈ L ↔ x ∈ M) : L = M := SetLike.ext h

@[grind =] lemma mem_carrier {L : RieszSublattice E} {x : E} : x ∈ L.carrier ↔ x ∈ L :=
  Iff.rfl

@[simp, grind =] lemma mem_toSubmodule {L : RieszSublattice E} {x : E} :
    x ∈ L.toSubmodule ↔ x ∈ L := Iff.rfl

@[simp] lemma coe_toSubmodule (L : RieszSublattice E) : (L.toSubmodule : Set E) = L := rfl

@[simp, grind =] lemma mem_mk (S : Submodule ℝ E) (hsup hinf) {x : E} :
    x ∈ (⟨S, hsup, hinf⟩ : RieszSublattice E) ↔ x ∈ S := Iff.rfl

@[simp] lemma coe_mk (S : Submodule ℝ E) (hsup hinf) :
    ((⟨S, hsup, hinf⟩ : RieszSublattice E) : Set E) = S := rfl

/-- `AddSubgroupClass` instance on `RieszSublattice E`. -/
@[expose] instance instAddSubgroupClass : AddSubgroupClass (RieszSublattice E) E where
  add_mem {L} := L.add_mem'
  zero_mem L := L.zero_mem'
  neg_mem {L} := L.toSubmodule.neg_mem

/-- `SMulMemClass` instance for real scalar multiplication on `RieszSublattice E`. -/
@[expose] instance instSMulMemClass : SMulMemClass (RieszSublattice E) ℝ E where
  smul_mem {L} r _ hx := L.smul_mem' r hx

/-- A Riesz sublattice is closed under binary suprema `⊔`. -/
theorem sup_mem (L : RieszSublattice E) {x y : E} (hx : x ∈ L) (hy : y ∈ L) : x ⊔ y ∈ L :=
  L.sup_mem' hx hy

/-- A Riesz sublattice is closed under binary infima `⊓`. -/
theorem inf_mem (L : RieszSublattice E) {x y : E} (hx : x ∈ L) (hy : y ∈ L) : x ⊓ y ∈ L :=
  L.inf_mem' hx hy

/-- A Riesz sublattice is closed under lattice modulus `|·|`. -/
theorem abs_mem (L : RieszSublattice E) {x : E} (hx : x ∈ L) : |x| ∈ L :=
  L.sup_mem hx (neg_mem hx)

/-- A Riesz sublattice is closed under positive parts `x⁺`. -/
theorem posPart_mem (L : RieszSublattice E) {x : E} (hx : x ∈ L) : x⁺ ∈ L :=
  L.sup_mem hx (zero_mem L)

/-- A Riesz sublattice is closed under negative parts `x⁻`. -/
theorem negPart_mem (L : RieszSublattice E) {x : E} (hx : x ∈ L) : x⁻ ∈ L :=
  L.sup_mem (neg_mem hx) (zero_mem L)

/-- The whole space `⊤` as a `RieszSublattice E`. -/
instance instTop : Top (RieszSublattice E) where
  top := ⟨⊤, fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- Every element belongs to `⊤ : RieszSublattice E`. -/
@[simp] lemma mem_top (x : E) : x ∈ (⊤ : RieszSublattice E) := trivial

@[simp, norm_cast] lemma coe_top : ((⊤ : RieszSublattice E) : Set E) = Set.univ := rfl

/-- Construct a `RieszSublattice E` from a real subspace closed under `⊔`, deducing `⊓`-closure
from `x ⊓ y = -((-x) ⊔ (-y))` when `[IsOrderedAddMonoid E]`. -/
@[expose] def mkOfSup [IsOrderedAddMonoid E] (S : Submodule ℝ E)
    (hsup : ∀ {x y : E}, x ∈ S → y ∈ S → x ⊔ y ∈ S) : RieszSublattice E where
  toSubmodule := S
  sup_mem' hx hy := hsup hx hy
  inf_mem' {x y} hx hy := by
    have h : -((-x) ⊔ (-y)) ∈ S := S.neg_mem (hsup (S.neg_mem hx) (S.neg_mem hy))
    rwa [← neg_inf, neg_neg] at h

/-- Definitional unfolding of `RieszSublattice.mkOfSup`. -/
lemma mkOfSup_def [IsOrderedAddMonoid E] (S : Submodule ℝ E)
    (hsup : ∀ {x y : E}, x ∈ S → y ∈ S → x ⊔ y ∈ S) : (mkOfSup S hsup).toSubmodule = S := rfl

@[simp, grind =] lemma mem_mkOfSup [IsOrderedAddMonoid E] (S : Submodule ℝ E)
    (hsup : ∀ {x y : E}, x ∈ S → y ∈ S → x ⊔ y ∈ S) {x : E} : x ∈ mkOfSup S hsup ↔ x ∈ S := Iff.rfl

@[simp] lemma coe_mkOfSup [IsOrderedAddMonoid E] (S : Submodule ℝ E)
    (hsup : ∀ {x y : E}, x ∈ S → y ∈ S → x ⊔ y ∈ S) : (mkOfSup S hsup : Set E) = S := rfl

/-- Every order ideal `I : Submodule ℝ E` (`IsOrderIdeal I`) in a real vector lattice defines a
Riesz sublattice. -/
@[expose] def ofIsOrderIdeal [IsOrderedAddMonoid E] (I : Submodule ℝ E) (hI : IsOrderIdeal I) :
    RieszSublattice E := mkOfSup I fun hx hy ↦ hI.sup_mem hx hy

/-- Definitional unfolding of `RieszSublattice.ofIsOrderIdeal`. -/
lemma ofIsOrderIdeal_def [IsOrderedAddMonoid E] (I : Submodule ℝ E) (hI : IsOrderIdeal I) :
    ofIsOrderIdeal I hI = mkOfSup I (fun hx hy ↦ hI.sup_mem hx hy) := rfl

@[simp, grind =] lemma mem_ofIsOrderIdeal [IsOrderedAddMonoid E] (I : Submodule ℝ E)
    (hI : IsOrderIdeal I) {x : E} : x ∈ ofIsOrderIdeal I hI ↔ x ∈ I := Iff.rfl

@[simp] lemma coe_ofIsOrderIdeal [IsOrderedAddMonoid E] (I : Submodule ℝ E) (hI : IsOrderIdeal I) :
    (ofIsOrderIdeal I hI : Set E) = I := rfl

/-- Canonical `AddCommGroup` structure on `↥L` inherited from `AddSubgroupClass`. -/
instance instAddCommGroupCoe (L : RieszSublattice E) : AddCommGroup ↥L :=
  AddSubgroupClass.toAddCommGroup L

/-- Canonical real `Module` structure on `↥L` inherited from `SMulMemClass`. -/
instance instModuleCoe (L : RieszSublattice E) : Module ℝ ↥L := SubmoduleClass.module L

/-- Binary supremum on `↥L` induced from `E`. -/
instance instSupCoe (L : RieszSublattice E) : Max ↥L where
  max a b := ⟨(a : E) ⊔ (b : E), L.sup_mem a.property b.property⟩

/-- Binary infimum on `↥L` induced from `E`. -/
instance instInfCoe (L : RieszSublattice E) : Min ↥L where
  min a b := ⟨(a : E) ⊓ (b : E), L.inf_mem a.property b.property⟩

/-- Canonical `Lattice` structure on `↥L` sharing `Subtype.instPartialOrder` definitionally. -/
instance instLatticeCoe (L : RieszSublattice E) : Lattice ↥L :=
  Subtype.coe_injective.lattice _ .rfl .rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp, norm_cast] lemma coe_sup (L : RieszSublattice E) (a b : ↥L) :
    ((a ⊔ b : ↥L) : E) = (a : E) ⊔ (b : E) := rfl

@[simp, norm_cast] lemma coe_inf (L : RieszSublattice E) (a b : ↥L) :
    ((a ⊓ b : ↥L) : E) = (a : E) ⊓ (b : E) := rfl

@[simp, norm_cast] lemma coe_abs (L : RieszSublattice E) (a : ↥L) :
    ((|a| : ↥L) : E) = |(a : E)| := rfl

@[simp, norm_cast] lemma coe_posPart (L : RieszSublattice E) (a : ↥L) :
    ((a⁺ : ↥L) : E) = (a : E)⁺ := rfl

@[simp, norm_cast] lemma coe_negPart (L : RieszSublattice E) (a : ↥L) :
    ((a⁻ : ↥L) : E) = (a : E)⁻ := rfl

/-- Order preservation and reflection of the subtype coercion `↥L → E`. -/
lemma coe_le_coe (L : RieszSublattice E) {a b : ↥L} : (a : E) ≤ (b : E) ↔ a ≤ b := Iff.rfl

/-- Canonical `IsOrderedAddMonoid` instance on `↥L`. -/
@[expose] instance instIsOrderedAddMonoidCoe [IsOrderedAddMonoid E] (L : RieszSublattice E) :
    IsOrderedAddMonoid ↥L where
  add_le_add_left _ _ hab c := add_le_add_left (Subtype.coe_le_coe.mpr hab) (c : E)

/-- Canonical `PosSMulMono ℝ ↥L` instance on `↥L`. -/
@[expose] instance instPosSMulMonoCoe [PosSMulMono ℝ E] (L : RieszSublattice E) :
    PosSMulMono ℝ ↥L where
  smul_le_smul_of_nonneg_left _ hr _ _ hab :=
    Subtype.coe_le_coe.mp (smul_le_smul_of_nonneg_left (Subtype.coe_le_coe.mpr hab) hr)

/-- Canonical `IsArchimedeanLatticeGroup` instance on `↥L`. -/
@[expose] instance instIsArchimedeanLatticeGroupCoe [IsArchimedeanLatticeGroup E]
    (L : RieszSublattice E) : IsArchimedeanLatticeGroup ↥L where
  eq_zero_of_forall_nsmul_le _ _ hx hy hb :=
    Subtype.ext <| IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le (G := E) hx hy hb

end Basic
end RieszSublattice

section RegularSublattice

variable {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E]

/-- A Riesz sublattice `L : RieszSublattice E` is *regular* if every nonempty subset `A ⊆ ↥L` that
admits a least upper bound `y` in `↥L` has `(y : E)` as its least upper bound in `E`. -/
@[expose] def IsRegularSublattice (L : RieszSublattice E) : Prop :=
  ∀ ⦃A : Set ↥L⦄ ⦃y : ↥L⦄, A.Nonempty → IsLUB A y → IsLUB ((Subtype.val : ↥L → E) '' A) (y : E)

lemma isRegularSublattice_def (L : RieszSublattice E) :
    IsRegularSublattice L = (∀ ⦃A : Set ↥L⦄ ⦃y : ↥L⦄, A.Nonempty → IsLUB A y →
      IsLUB ((Subtype.val : ↥L → E) '' A) (y : E)) := rfl

lemma isRegularSublattice_iff {L : RieszSublattice E} :
    IsRegularSublattice L ↔ ∀ ⦃A : Set ↥L⦄ ⦃y : ↥L⦄, A.Nonempty → IsLUB A y →
      IsLUB ((Subtype.val : ↥L → E) '' A) (y : E) := Iff.rfl

/-- The whole space `⊤ : RieszSublattice E` is a regular sublattice. -/
theorem isRegularSublattice_top : IsRegularSublattice (⊤ : RieszSublattice E) := by
  intro A y _ hy
  refine ⟨by rintro _ ⟨a, ha, rfl⟩; exact hy.1 ha, fun u hu ↦ ?_⟩
  have hub : (⟨u, trivial⟩ : ↥(⊤ : RieszSublattice E)) ∈ upperBounds A := fun a ha ↦ hu ⟨a, ha, rfl⟩
  exact hy.2 hub

section OrderedRegular
variable [IsOrderedAddMonoid E]

/-- In a nontrivial regular Riesz sublattice `↥L`, coercion to `E` preserves `IsLUB` for *every*
subset `A : Set ↥L` (with no `A.Nonempty` hypothesis, since `∅` admits no `IsLUB` in `↥L`). -/
theorem IsRegularSublattice.isLUB_image_coe_of_nontrivial {L : RieszSublattice E}
    [Nontrivial ↥L] (hL : IsRegularSublattice L) {A : Set ↥L} {y : ↥L} (hy : IsLUB A y) :
    IsLUB ((Subtype.val : ↥L → E) '' A) (y : E) := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exfalso
    obtain ⟨w, hw⟩ := exists_ne (0 : ↥L)
    have hub₁ : y + w ∈ upperBounds (∅ : Set ↥L) := fun _ h ↦ h.elim
    have hub₂ : y + -w ∈ upperBounds (∅ : Set ↥L) := fun _ h ↦ h.elim
    have hpos : (0 : ↥L) ≤ w := le_of_add_le_add_left (a := y) (by simpa using hy.2 hub₁)
    have hneg : w ≤ 0 := neg_nonneg.mp <| le_of_add_le_add_left (a := y) (by simpa using hy.2 hub₂)
    exact hw (le_antisymm hneg hpos)
  · exact hL hne hy

/-- Coercion from a regular Riesz sublattice `↥L` to `E` preserves greatest lower bounds of
nonempty subsets. -/
theorem IsRegularSublattice.isGLB_image_coe {L : RieszSublattice E}
    (hL : IsRegularSublattice L) {A : Set ↥L} {y : ↥L} (hne : A.Nonempty) (hy : IsGLB A y) :
    IsGLB ((Subtype.val : ↥L → E) '' A) (y : E) := by
  have hlub : IsLUB ((Subtype.val : ↥L → E) '' (Neg.neg '' A)) ((-y : ↥L) : E) :=
    hL (hne.image Neg.neg) (isLUB_neg_iff_isGLB.mpr hy)
  have himg : (Subtype.val : ↥L → E) '' (Neg.neg '' A) =
      Neg.neg '' ((Subtype.val : ↥L → E) '' A) := by
    ext z; simp only [Set.mem_image, exists_exists_and_eq_and, NegMemClass.coe_neg]
  rw [himg, NegMemClass.coe_neg] at hlub
  exact isLUB_neg_iff_isGLB.mp hlub

/-- Zero-infimum characterization of regularity: `L` is regular in `E` if and only if every
nonempty subset `B ⊆ ↥L` with `inf B = 0` in `↥L` also has `inf B = 0` in `E`. -/
theorem isRegularSublattice_iff_isGLB_zero {L : RieszSublattice E} :
    IsRegularSublattice L ↔ ∀ ⦃B : Set ↥L⦄, B.Nonempty → IsGLB B 0 →
      IsGLB ((Subtype.val : ↥L → E) '' B) (0 : E) := by
  refine ⟨fun hL _ hne hglb ↦ hL.isGLB_image_coe hne hglb, fun h0 A y hne hy ↦ ?_⟩
  let B : Set ↥L := (fun a : ↥L ↦ y + -a) '' A
  have hB_eq : B = (y + ·) '' (Neg.neg '' A) := by
    ext b; exact ⟨by rintro ⟨a, ha, rfl⟩; exact ⟨-a, ⟨a, ha, rfl⟩, rfl⟩,
      by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩⟩
  have hB_glb : IsGLB B 0 := by
    rw [hB_eq, ← add_neg_cancel y]; exact isGLB_image_add_left (isGLB_neg_iff_isLUB.mpr hy) y
  have hE_glb : IsGLB ((Subtype.val : ↥L → E) '' B) (0 : E) := h0 (hne.image _) hB_glb
  have hE_img : (Subtype.val : ↥L → E) '' B =
      ((y : E) + ·) '' (Neg.neg '' ((Subtype.val : ↥L → E) '' A)) := by
    ext z; exact ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact
      ⟨-(a : E), ⟨(a : E), ⟨a, ha, rfl⟩, rfl⟩, rfl⟩,
      by rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩; exact ⟨y + -a, ⟨a, ha, rfl⟩, rfl⟩⟩
  rw [hE_img] at hE_glb
  have hneg_glb := isGLB_image_add_left hE_glb (-(y : E))
  rw [Set.image_image] at hneg_glb
  simp only [neg_add_cancel_left, Set.image_id', add_zero] at hneg_glb
  exact isGLB_neg_iff_isLUB.mp hneg_glb

/-- Every order ideal `I` (`IsOrderIdeal I`) gives a regular Riesz sublattice of `E`. -/
theorem IsOrderIdeal.isRegularSublattice {I : Submodule ℝ E} (hI : IsOrderIdeal I) :
    IsRegularSublattice (RieszSublattice.ofIsOrderIdeal I hI) := by
  refine isRegularSublattice_iff_isGLB_zero.mpr fun B ⟨b₀, hb₀⟩ hglb ↦
    ⟨by rintro _ ⟨b, hb, rfl⟩; exact hglb.1 hb, fun w hw ↦ ?_⟩
  have hw_le : ∀ b ∈ B, w⁺ ≤ (b : E) := fun b hb ↦ sup_le (hw ⟨b, hb, rfl⟩) (hglb.1 hb)
  have hw_mem : w⁺ ∈ I := hI.mem_of_nonneg_of_le (posPart_nonneg w) (hw_le b₀ hb₀) b₀.property
  have hw_le_zero : (⟨w⁺, hw_mem⟩ : ↥(RieszSublattice.ofIsOrderIdeal I hI)) ≤ 0 :=
    hglb.2 fun b hb ↦ hw_le b hb
  exact (le_posPart w).trans hw_le_zero

/-- For a nonempty index set `ι` and a regular Riesz sublattice `L`, downward convergence
`x_i ↓ a` in `E` and in `↥L` are equivalent. -/
theorem IsRegularSublattice.tendstoDown_coe_iff {ι : Type*} [Preorder ι] [Nonempty ι]
    {L : RieszSublattice E} (hL : IsRegularSublattice L) {x : ι → ↥L} {a : ↥L} :
    TendstoDown (fun i ↦ (x i : E)) (a : E) ↔ TendstoDown x a := by
  refine ⟨fun h ↦ ⟨fun i j hij ↦ h.antitone hij, ⟨by rintro _ ⟨i, rfl⟩; exact h.ge i,
    fun w hw ↦ h.isGLB.2 (by rintro _ ⟨i, rfl⟩; exact hw ⟨i, rfl⟩)⟩⟩,
    fun h ↦ ⟨fun i j hij ↦ h.antitone hij, ?_⟩⟩
  rw [show (fun i ↦ (x i : E)) = Subtype.val ∘ x from rfl, Set.range_comp]
  exact hL.isGLB_image_coe (Set.range_nonempty x) h.isGLB

/-- Coercion from a regular Riesz sublattice `↥L` to `E` preserves order convergence of nets. -/
theorem IsRegularSublattice.orderTendsto_coe {Γ : Type*} [Preorder Γ]
    {L : RieszSublattice E} (hL : IsRegularSublattice L) {x : Γ → ↥L} {a : ↥L}
    (hx : OrderTendsto x a) : OrderTendsto (fun i ↦ (x i : E)) (a : E) := by
  obtain ⟨S, hne, hdir, hglb, hbound⟩ := orderTendsto_iff.mp hx
  refine orderTendsto_iff.mpr ⟨(Subtype.val : ↥L → E) '' S, hne.image _, ?_,
    hL.isGLB_image_coe hne hglb, ?_⟩
  · rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
    obtain ⟨s₃, hs₃, h₁, h₂⟩ := hdir _ hs₁ _ hs₂
    exact ⟨(s₃ : E), ⟨s₃, hs₃, rfl⟩, h₁, h₂⟩
  · rintro _ ⟨s, hs, rfl⟩; obtain ⟨α₀, hα₀⟩ := hbound s hs; exact ⟨α₀, fun α hα ↦ hα₀ α hα⟩

private lemma abs_sub_le_of_abs_le {F : Type*} [AddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]
    {x a b : F} (hx : |x| ≤ b) : |x - a| ≤ b + |a| := by
  calc |x - a| = |x + (-a)| := by rw [sub_eq_add_neg]
    _ ≤ |x| + |-a| := abs_add_le _ _
    _ = |x| + |a| := by rw [abs_neg]
    _ ≤ b + |a| := add_le_add_left hx |a|

/-- **Azouzi / Gao–Troitsky–Xanthos sequential lifting**: in a Dedekind $\sigma$-complete regular
Riesz sublattice `↥L`, an order-bounded sequence `x : ℕ → ↥L` order-converges to `a : ↥L` in `↥L`
if and only if its coercion order-converges to `(a : E)` in `E`. -/
theorem IsRegularSublattice.orderTendsto_nat_iff_coe {L : RieszSublattice E}
    [IsDedekindSigmaComplete ↥L] (hL : IsRegularSublattice L) {x : ℕ → ↥L} {a : ↥L}
    (hbdd : IsOrderBoundedSet (Set.range x)) :
    OrderTendsto x a ↔ OrderTendsto (fun n ↦ (x n : E)) (a : E) := by
  refine ⟨hL.orderTendsto_coe, fun hcoe ↦ ?_⟩
  obtain ⟨u, _, hu⟩ := isOrderBoundedSet_iff_exists_abs_le.mp hbdd
  let d : ℕ → ↥L := fun n ↦ |x n - a|
  have hne : ∀ n : ℕ, (d '' Set.Ici n).Nonempty := fun n ↦ ⟨d n, n, Set.mem_Ici.mpr le_rfl, rfl⟩
  have hcnt : ∀ n : ℕ, (d '' Set.Ici n).Countable :=
    fun n ↦ (Set.to_countable (Set.Ici n)).image d
  have hex : ∀ n : ℕ, ∃ y : ↥L, IsLUB (d '' Set.Ici n) y := fun n ↦
    IsDedekindSigmaComplete.exists_isLUB_countable (hne n) (hcnt n)
      ⟨u + |a|, by rintro _ ⟨k, _, rfl⟩; exact abs_sub_le_of_abs_le (hu (x k) ⟨k, rfl⟩)⟩
  let z : ℕ → ↥L := fun n ↦ (hex n).choose
  have hz_lub : ∀ n : ℕ, IsLUB (d '' Set.Ici n) (z n) := fun n ↦ (hex n).choose_spec
  have hz_down : TendstoDown z 0 := by
    refine ⟨fun m n hmn ↦ (hz_lub n).2 ?_, ?_, fun w hw ↦ ?_⟩
    · rintro _ ⟨k, hk, rfl⟩; exact (hz_lub m).1 ⟨k, hmn.trans hk, rfl⟩
    · rintro _ ⟨n, rfl⟩
      exact (abs_nonneg (x n - a)).trans ((hz_lub n).1 ⟨n, Set.mem_Ici.mpr le_rfl, rfl⟩)
    · obtain ⟨S, _, _, hSglb, hSbound⟩ := orderTendsto_iff.mp hcoe
      change (w : E) ≤ 0
      refine hSglb.2 fun s hs ↦ ?_
      obtain ⟨N, hN⟩ := hSbound s hs
      have hzN_le : (z N : E) ≤ s := (hL (hne N) (hz_lub N)).2
        (by rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩; exact hN k hk)
      exact (show (w : E) ≤ (z N : E) from hw ⟨N, rfl⟩).trans hzN_le
  exact (strongOrderTendsto_iff.mpr
    ⟨z, hz_down, 0, fun n _ ↦ (hz_lub n).1 ⟨n, Set.mem_Ici.mpr le_rfl, rfl⟩⟩).orderTendsto

end OrderedRegular

/-- Separation witness: there exists a Riesz sublattice of `(ℕ → ℝ) × ℝ` (consisting of pairs
`(f, c)` where `f` is eventually equal to `c`) that is *not* regular. -/
theorem exists_not_isRegularSublattice :
    ∃ L : RieszSublattice ((ℕ → ℝ) × ℝ), ¬ IsRegularSublattice L := by
  let S : Submodule ℝ ((ℕ → ℝ) × ℝ) :=
    { carrier := {p | ∃ N : ℕ, ∀ n ≥ N, p.1 n = p.2}
      zero_mem' := ⟨0, fun _ _ ↦ rfl⟩
      add_mem' := fun ⟨N₁, h₁⟩ ⟨N₂, h₂⟩ ↦ ⟨max N₁ N₂, fun n hn ↦ by
        simp [h₁ n ((le_max_left N₁ N₂).trans hn), h₂ n ((le_max_right N₁ N₂).trans hn)]⟩
      smul_mem' := fun r _ ⟨N, hN⟩ ↦ ⟨N, fun n hn ↦ by simp [hN n hn]⟩ }
  let L : RieszSublattice ((ℕ → ℝ) × ℝ) := RieszSublattice.mkOfSup S (by
    intro p q ⟨N₁, h₁⟩ ⟨N₂, h₂⟩
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    change max (p.1 n) (q.1 n) = max p.2 q.2
    rw [h₁ n ((le_max_left N₁ N₂).trans hn), h₂ n ((le_max_right N₁ N₂).trans hn)])
  refine ⟨L, fun hL ↦ ?_⟩
  let seq : ℕ → ↥L := fun m ↦ ⟨(fun n ↦ if n < m then 1 else 0, 0), m, fun n hn ↦ by
    simp [Nat.not_lt.mpr hn]⟩
  let y : ↥L := ⟨(fun _ ↦ 1, 1), 0, fun _ _ ↦ rfl⟩
  have hy : IsLUB (Set.range seq) y := ⟨by
      rintro _ ⟨m, rfl⟩; refine ⟨fun n ↦ ?_, zero_le_one⟩
      by_cases hnm : n < m <;> simp [seq, y, hnm],
    fun u hu ↦ by
      have hu1 : ∀ n : ℕ, (1 : ℝ) ≤ (u : (ℕ → ℝ) × ℝ).1 n := fun n ↦ by
        simpa [seq] using (hu ⟨n + 1, rfl⟩).1 n
      obtain ⟨N, hN⟩ := u.property; exact ⟨hu1, hN N le_rfl ▸ hu1 N⟩⟩
  have hE := hL (Set.range_nonempty seq) hy
  have hub : ((fun _ : ℕ ↦ (1 : ℝ), (0 : ℝ)) : (ℕ → ℝ) × ℝ) ∈
      upperBounds ((Subtype.val : ↥L → (ℕ → ℝ) × ℝ) '' Set.range seq) := by
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩; refine ⟨fun n ↦ ?_, le_rfl⟩
    by_cases hnm : n < m <;> simp [seq, hnm]
  linarith [(hE.2 hub).2]

end RegularSublattice

/-! ### Section 3: Unbounded Order (`UoTendsto`) Extensions and Pointwise Characterization -/

section UoConvergence

section OrderedGroupUo

variable {Γ E : Type*} [Preorder Γ] [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]

/-- In a Dedekind $\sigma$-complete lattice-ordered abelian group, net unbounded-order convergence
`PaperLib.VectorLattice.UoTendsto` and sequential unbounded-order convergence `_root_.UoTendsto`
coincide for sequences `x : ℕ → E`. -/
theorem uoTendsto_nat_iff_seq [IsDedekindSigmaComplete E] {x : ℕ → E} {l : E} :
    UoTendsto x l ↔ _root_.UoTendsto x l := by
  refine ⟨fun h u hu ↦ ?_, uoTendsto_of_seq⟩
  let d : ℕ → E := fun n ↦ |x n - l| ⊓ u
  have hd_nn : ∀ n, 0 ≤ d n := fun n ↦ le_inf (abs_nonneg _) hu
  have hne : ∀ k : ℕ, (d '' Set.Ici k).Nonempty :=
    fun k ↦ ⟨d k, k, Set.mem_Ici.mpr le_rfl, rfl⟩
  have hcnt : ∀ k : ℕ, (d '' Set.Ici k).Countable :=
    fun k ↦ (Set.to_countable (Set.Ici k)).image d
  have hbdd : ∀ k : ℕ, BddAbove (d '' Set.Ici k) :=
    fun k ↦ ⟨u, by rintro _ ⟨n, _, rfl⟩; exact inf_le_right⟩
  have hex : ∀ k : ℕ, ∃ y : E, IsLUB (d '' Set.Ici k) y := fun k ↦
    IsDedekindSigmaComplete.exists_isLUB_countable (hne k) (hcnt k) (hbdd k)
  let z : ℕ → E := fun k ↦ (hex k).choose
  have hz_lub : ∀ k : ℕ, IsLUB (d '' Set.Ici k) (z k) := fun k ↦ (hex k).choose_spec
  refine ⟨z, fun k₁ k₂ hk ↦ (hz_lub k₂).2 ?_, ⟨?_, fun w hw ↦ ?_⟩, fun k ↦ ⟨k, fun n hn ↦ ?_⟩⟩
  · rintro _ ⟨n, hn, rfl⟩
    exact (hz_lub k₁).1 ⟨n, hk.trans hn, rfl⟩
  · rintro _ ⟨k, rfl⟩
    exact (hd_nn k).trans ((hz_lub k).1 ⟨k, Set.mem_Ici.mpr le_rfl, rfl⟩)
  · obtain ⟨S, _, _, hSglb, hSbound⟩ := orderTendsto_iff.mp (h hu)
    refine hSglb.2 fun s hs ↦ ?_
    obtain ⟨N, hN⟩ := hSbound s hs
    have hzN_le : z N ≤ s := (hz_lub N).2 (by
      rintro _ ⟨n, hn, rfl⟩
      have hns := hN n hn
      rwa [sub_zero, abs_of_nonneg (hd_nn n)] at hns)
    exact (hw ⟨N, rfl⟩).trans hzN_le
  · dsimp only
    rw [sub_zero, abs_of_nonneg (hd_nn n)]
    exact (hz_lub k).1 ⟨n, hn, rfl⟩

/-- For any net whose range is an order-bounded subset of `E`, `UoTendsto` and `OrderTendsto`
coincide. -/
theorem uoTendsto_iff_orderTendsto_of_isOrderBoundedSet {x : Γ → E} {a : E}
    (hbdd : IsOrderBoundedSet (Set.range x)) :
    UoTendsto x a ↔ OrderTendsto x a := by
  refine ⟨fun huo ↦ ?_, OrderTendsto.uoTendsto⟩
  obtain ⟨b, hb, hrange⟩ := isOrderBoundedSet_iff_exists_abs_le.mp hbdd
  obtain ⟨S, hne, hdir, hglb, hbound⟩ := orderTendsto_iff.mp (huo (add_nonneg hb (abs_nonneg a)))
  refine orderTendsto_iff.mpr ⟨S, hne, hdir, hglb, fun s hs ↦ ?_⟩
  obtain ⟨α₀, hα₀⟩ := hbound s hs
  refine ⟨α₀, fun α hα ↦ ?_⟩
  have heq : |x α - a| ⊓ (b + |a|) = |x α - a| :=
    inf_eq_left.mpr (abs_sub_le_of_abs_le (hrange (x α) ⟨α, rfl⟩))
  have hs_le := hα₀ α hα
  rwa [sub_zero, heq, abs_of_nonneg (abs_nonneg (x α - a))] at hs_le

end OrderedGroupUo

section PointwisePiReal

/-- **Gao–Troitsky–Xanthos pointwise characterization of `uo`-convergence on `X → ℝ`**:
for any nonempty directed preorder `A`, a net `f : A → (X → ℝ)` `uo`-converges to `g : X → ℝ` if
and only if `f α x` converges to `g x` in `ℝ` along `Filter.atTop` for every `x : X`. -/
theorem uoTendsto_pi_real_iff {A X : Type*} [Preorder A] [Nonempty A] [IsDirectedOrder A]
    {f : A → X → ℝ} {g : X → ℝ} :
    UoTendsto f g ↔ ∀ x : X, Filter.Tendsto (fun α ↦ f α x) Filter.atTop (𝓝 (g x)) := by
  refine ⟨fun huo x ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ Filter.eventually_atTop.mpr ?_,
    fun hpt u hu ↦ ?_⟩
  · let e1 : X → ℝ := fun _ ↦ 1
    obtain ⟨S, _, _, hglb, hbound⟩ :=
      orderTendsto_iff.mp (huo (u := e1) (fun _ ↦ zero_le_one))
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδ_lt_one : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hδ_lt_ε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have hex_s : ∃ s ∈ S, s x < δ := by
      by_contra! hall
      classical
      let w : X → ℝ := fun y ↦ if y = x then δ else 0
      have hw_lb : w ∈ lowerBounds S := fun s hs y ↦ by
        by_cases hy : y = x
        · simpa [w, hy] using hall s hs
        · simpa [w, hy] using (hglb.1 hs) y
      have hw0 : w x ≤ 0 := hglb.2 hw_lb x
      simp only [w, ite_true] at hw0
      linarith
    obtain ⟨s, hs, hsx⟩ := hex_s
    obtain ⟨α₀, hα₀⟩ := hbound s hs
    refine ⟨α₀, fun α hα ↦ ?_⟩
    have hle := hα₀ α hα x
    have hmin : min |f α x - g x| 1 ≤ s x := by
      have hnn : (0 : ℝ) ≤ min |f α x - g x| 1 := le_min (abs_nonneg _) zero_le_one
      simpa [e1, sub_zero, abs_of_nonneg hnn] using hle
    have hlt_one : min |f α x - g x| 1 < 1 := hmin.trans_lt (hsx.trans hδ_lt_one)
    have habs_lt_one : |f α x - g x| < 1 := by
      by_contra hge
      have h1 : min |f α x - g x| 1 = 1 := min_eq_right (not_lt.mp hge)
      linarith
    have heq : min |f α x - g x| 1 = |f α x - g x| := min_eq_left habs_lt_one.le
    rw [Real.dist_eq]
    linarith
  · let d : A → X → ℝ := fun α ↦ |f α - g| ⊓ u
    have hne : ∀ (α : A) (x : X), ((fun β ↦ d β x) '' Set.Ici α).Nonempty :=
      fun α x ↦ ⟨d α x, α, Set.mem_Ici.mpr le_rfl, rfl⟩
    have hbdd : ∀ (α : A) (x : X), BddAbove ((fun β ↦ d β x) '' Set.Ici α) :=
      fun α x ↦ ⟨u x, by rintro _ ⟨β, _, rfl⟩; exact inf_le_right⟩
    let z : A → X → ℝ := fun α x ↦ sSup ((fun β ↦ d β x) '' Set.Ici α)
    have hz_down : TendstoDown z 0 := by
      refine ⟨fun α₁ α₂ hle x ↦
        csSup_le_csSup (hbdd α₁ x) (hne α₂ x) (Set.image_mono (Set.Ici_subset_Ici.mpr hle)),
        ?_, fun w hw x ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
      · rintro _ ⟨α, rfl⟩ x
        exact (le_min (abs_nonneg _) (hu x)).trans
          (le_csSup (hbdd α x) ⟨α, Set.mem_Ici.mpr le_rfl, rfl⟩)
      · rw [Pi.zero_apply, zero_add]
        obtain ⟨α₀, hα₀⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp (hpt x) ε hε)
        have hz_le : z α₀ x ≤ ε := csSup_le (hne α₀ x) (by
          rintro _ ⟨β, hβ, rfl⟩
          have hlt := hα₀ β hβ
          rw [Real.dist_eq] at hlt
          exact (min_le_left _ _).trans hlt.le)
        exact (hw ⟨α₀, rfl⟩ x).trans hz_le
    refine (strongOrderTendsto_iff.mpr
      ⟨z, hz_down, Classical.arbitrary A, fun α _ x ↦ ?_⟩).orderTendsto
    change |(d α - 0) x| ≤ z α x
    have hnn : (0 : ℝ) ≤ d α x := le_min (abs_nonneg _) (hu x)
    rw [Pi.sub_apply, Pi.zero_apply, sub_zero, abs_of_nonneg hnn]
    exact le_csSup (hbdd α x) ⟨α, Set.mem_Ici.mpr le_rfl, rfl⟩

/-- **Existence form of the pointwise `uo`-convergence characterization on `X → ℝ`**:
a net `f : A → (X → ℝ)` is `uo`-convergent in `X → ℝ` if and only if every coordinate net
`α ↦ f α x` converges in `ℝ`. -/
theorem exists_uoTendsto_pi_real_iff {A X : Type*} [Preorder A] [Nonempty A] [IsDirectedOrder A]
    {f : A → X → ℝ} :
    (∃ g : X → ℝ, UoTendsto f g) ↔
      ∀ x : X, ∃ l : ℝ, Filter.Tendsto (fun α ↦ f α x) Filter.atTop (𝓝 l) :=
  ⟨fun ⟨g, hg⟩ x ↦ ⟨g x, (uoTendsto_pi_real_iff.mp hg) x⟩,
   fun h ↦ ⟨fun x ↦ (h x).choose, uoTendsto_pi_real_iff.mpr fun x ↦ (h x).choose_spec⟩⟩

/-- Separation witness: in the Riesz sublattice `c₀₀` of finitely supported sequences inside
`ℕ → ℝ`, the standard unit vectors `e_n` `uo`-converge to `0` yet fail to order-converge to `0`. -/
theorem exists_uoTendsto_and_not_orderTendsto :
    ∃ (L : RieszSublattice (ℕ → ℝ)) (e : ℕ → ↥L),
      UoTendsto e 0 ∧ ¬ OrderTendsto e 0 := by
  classical
  let S : Submodule ℝ (ℕ → ℝ) :=
    { carrier := {f | ∃ N : ℕ, ∀ k ≥ N, f k = 0}
      zero_mem' := ⟨0, fun _ _ ↦ rfl⟩
      add_mem' := fun ⟨N₁, h₁⟩ ⟨N₂, h₂⟩ ↦ ⟨max N₁ N₂, fun k hk ↦ by
        simp [h₁ k ((le_max_left N₁ N₂).trans hk), h₂ k ((le_max_right N₁ N₂).trans hk)]⟩
      smul_mem' := fun r _ ⟨N, hN⟩ ↦ ⟨N, fun k hk ↦ by simp [hN k hk]⟩ }
  let L : RieszSublattice (ℕ → ℝ) := RieszSublattice.mkOfSup S (by
    intro f g ⟨N₁, h₁⟩ ⟨N₂, h₂⟩
    refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
    change max (f k) (g k) = 0
    simp [h₁ k ((le_max_left N₁ N₂).trans hk), h₂ k ((le_max_right N₁ N₂).trans hk)])
  let e : ℕ → ↥L := fun n ↦
    ⟨fun k ↦ if k = n then 1 else 0, n + 1, fun k hk ↦ by simp [Nat.ne_of_gt hk]⟩
  refine ⟨L, e, fun u hu ↦ ?_, fun ho ↦ ?_⟩
  · obtain ⟨N, hN⟩ := u.property
    refine orderTendsto_iff.mpr ⟨{0}, Set.singleton_nonempty 0, directedOn_singleton 0,
      isGLB_singleton, ?_⟩
    rintro _ rfl
    refine ⟨N, fun n hn ↦ ?_⟩
    have hzero : |e n - 0| ⊓ u = 0 := by
      ext k
      change min |(if k = n then (1 : ℝ) else 0) - 0| ((u : ℕ → ℝ) k) = 0
      by_cases hkn : k = n
      · subst hkn
        have huk : (u : ℕ → ℝ) k = 0 := hN k hn
        simp [huk]
      · have huk : (0 : ℝ) ≤ (u : ℕ → ℝ) k := hu k
        simp [hkn, min_eq_left huk]
    rw [hzero, sub_zero, abs_zero]
  · obtain ⟨N, b, _, hb⟩ := ho.eventually_bdd
    obtain ⟨M, hM⟩ := b.property
    let m : ℕ := max N M
    have hle : (1 : ℝ) ≤ (b : ℕ → ℝ) m := by
      have hm := (hb m (le_max_left N M)) m
      simpa [e] using hm
    have hzero : (b : ℕ → ℝ) m = 0 := hM m (le_max_right N M)
    linarith

end PointwisePiReal

end UoConvergence

/-! ### Section 4: Relatively Uniform (`RuTendsto`) Convergence -/

section RuConvergence

/-- Relatively uniform convergence (`ru`-convergence) of a net `x : Γ → E` to `a` (`x_α →^{ru} a`):
existence of a regulator `e ≥ 0` in `E` such that `|x α - a| ≤ ε • e` eventually for every
`ε > 0`. -/
@[expose] def RuTendsto {Γ E : Type*} [Preorder Γ] [AddCommGroup E] [Lattice E] [Module ℝ E]
    (x : Γ → E) (a : E) : Prop :=
  ∃ e : E, 0 ≤ e ∧ ∀ ε : ℝ, 0 < ε → ∃ α₀ : Γ, ∀ α ≥ α₀, |x α - a| ≤ ε • e

lemma ruTendsto_def {Γ E : Type*} [Preorder Γ] [AddCommGroup E] [Lattice E] [Module ℝ E]
    (x : Γ → E) (a : E) :
    RuTendsto x a =
      (∃ e : E, 0 ≤ e ∧ ∀ ε : ℝ, 0 < ε → ∃ α₀ : Γ, ∀ α ≥ α₀, |x α - a| ≤ ε • e) := rfl

lemma ruTendsto_iff {Γ E : Type*} [Preorder Γ] [AddCommGroup E] [Lattice E]
    [Module ℝ E] {x : Γ → E} {a : E} :
    RuTendsto x a ↔
      ∃ e : E, 0 ≤ e ∧ ∀ ε : ℝ, 0 < ε → ∃ α₀ : Γ, ∀ α ≥ α₀, |x α - a| ≤ ε • e := Iff.rfl

/-- A constant net on a nonempty preorder `ru`-converges to its value. -/
theorem ruTendsto_const {Γ E : Type*} [Preorder Γ] [Nonempty Γ] [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] (a : E) : RuTendsto (fun _ : Γ ↦ a) a :=
  ⟨0, le_rfl, fun _ _ ↦ ⟨Classical.arbitrary Γ, fun _ _ ↦ by simp⟩⟩

/-- In an Archimedean real vector lattice, relatively uniform convergence implies order
convergence. -/
theorem RuTendsto.orderTendsto {Γ E : Type*} [Preorder Γ] [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] [IsArchimedeanLatticeGroup E]
    {x : Γ → E} {a : E} (h : RuTendsto x a) : OrderTendsto x a := by
  obtain ⟨e, he, hε⟩ := h
  exact OrderTendsto.of_forall_pos_nat_inv_smul he fun n hn ↦
    hε (n : ℝ)⁻¹ (inv_pos.mpr (Nat.cast_pos.mpr hn))

/-- In an Archimedean real vector lattice, limits under `RuTendsto` on a directed index set are
unique. -/
theorem RuTendsto.unique {Γ E : Type*} [Preorder Γ] [IsDirectedOrder Γ] [AddCommGroup E]
    [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E]
    [IsArchimedeanLatticeGroup E] {x : Γ → E} {a b : E}
    (ha : RuTendsto x a) (hb : RuTendsto x b) : a = b :=
  ha.orderTendsto.unique hb.orderTendsto

/-- **Non-Archimedean sharpness on `ℝ ×ₗ ℝ`**: without the Archimedean hypothesis, relatively
uniform convergence need not imply order convergence — in the lexicographic real plane `ℝ ×ₗ ℝ`,
`x n = (((n + 1 : ℕ) : ℝ)⁻¹, 0)` `ru`-converges to `0` (with regulator `(1, 0)`) yet fails to
order-converge to `0`. -/
theorem exists_ruTendsto_and_not_orderTendsto_realLexProd :
    ∃ (x : ℕ → ℝ ×ₗ ℝ) (a : ℝ ×ₗ ℝ), RuTendsto x a ∧ ¬ OrderTendsto x a := by
  let x : ℕ → ℝ ×ₗ ℝ := fun n ↦ toLex (((n + 1 : ℕ) : ℝ)⁻¹, 0)
  refine ⟨x, 0, ?_, ?_⟩
  · refine ⟨toLex (1, 0), Prod.Lex.toLex_le_toLex.mpr (Or.inl zero_lt_one), fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))
    have hx_nn : (0 : ℝ ×ₗ ℝ) ≤ x n := Prod.Lex.toLex_le_toLex.mpr (Or.inl hpos)
    have hle_inv : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ ((N + 1 : ℕ) : ℝ)⁻¹ :=
      (inv_le_inv₀ (Nat.cast_pos.mpr (Nat.succ_pos n))
        (Nat.cast_pos.mpr (Nat.succ_pos N))).mpr (Nat.cast_le.mpr (Nat.add_le_add_right hn 1))
    have hlt_ε : ((n + 1 : ℕ) : ℝ)⁻¹ < ε :=
      hle_inv.trans_lt (by simpa [one_div] using hN)
    rw [sub_zero, abs_of_nonneg hx_nn]
    have hsmul : ε • (toLex ((1 : ℝ), (0 : ℝ)) : ℝ ×ₗ ℝ) = toLex (ε, 0) := by
      change toLex (ε • (1 : ℝ), ε • (0 : ℝ)) = _
      simp
    rw [hsmul]
    exact Prod.Lex.toLex_le_toLex.mpr (Or.inl hlt_ε)
  · intro ho
    obtain ⟨S, _, _, hglb, hbound⟩ := orderTendsto_iff.mp ho
    let b : ℝ ×ₗ ℝ := toLex (0, 1)
    have hb_lb : b ∈ lowerBounds S := fun s hs ↦ by
      obtain ⟨N, hN⟩ := hbound s hs
      have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ)⁻¹ :=
        inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos N))
      have hx_nn : (0 : ℝ ×ₗ ℝ) ≤ x N := Prod.Lex.toLex_le_toLex.mpr (Or.inl hpos)
      have hxs : x N ≤ s := by simpa [sub_zero, abs_of_nonneg hx_nn] using hN N le_rfl
      have hbx : b ≤ x N := Prod.Lex.toLex_le_toLex.mpr (Or.inl hpos)
      exact hbx.trans hxs
    rcases Prod.Lex.toLex_le_toLex.mp (hglb.2 hb_lb) with hlt | ⟨_, hle⟩
    · exact lt_irrefl (0 : ℝ) hlt
    · linarith

end RuConvergence

end VectorLattice

end PaperLib
