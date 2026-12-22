module

public import PaperLib.RingTheory.EtaleOrder.Conductor
public import Mathlib.Algebra.Field.ZMod
public import TauCeti.RingTheory.Node.BranchSequence
import Mathlib.RingTheory.Polynomial.IsIntegral

/-!
# Root Closure, Traverso--Swan Seminormality, and Radical Conductors

For a commutative $R$-algebra $S$, this module develops relative and absolute root closedness,
Traverso--Swan seminormality, the root-closure and seminormalization closure operators on
`Subalgebra R S`, Swan's cubic identity and uniqueness criterion, comparison across reduced von
Neumann regular extensions and fraction fields, permanence under intersections, binary products, and
localizations, Traverso's radical conductor theorem, and strict hierarchy separation witnesses.

## Main declarations

- `IsRootClosedIn`, `IsRootClosed`, `rootClosure`, `Subalgebra.rootClosureOperator`,
  `IsSeminormalIn`, `seminormalClosure`, `Subalgebra.seminormalClosureOperator`, `IsSeminormal`:
  root closedness, seminormality, closure subalgebras, and closure operators.
- `seminormalClosure_le_rootClosure`, `rootClosure_le_integralClosure`, `swan_sub_cube_eq`,
  `eq_of_sq_eq_of_cube_eq`, `isSeminormal_iff_existsUnique`: closure hierarchy and Swan uniqueness.
- `IsSeminormal.isSeminormalIn`, `isSeminormal_iff_isSeminormalIn_of_vonNeumannRegular`,
  `isSeminormal_iff_isSeminormalIn_fractionRing`, `isSeminormal_iff_isSeminormalIn_integralClosure`,
  `IsRootClosed.isSeminormal`, `IsSeminormal.of_isLocalization`: comparison and permanence.
- `Subalgebra.conductorIdeal_isRadical`, `Subalgebra.comap_conductorIdeal_isRadical`,
  `TauCeti.Algebra.conductor_isRadical`: Traverso's radical conductor theorem.
- `cuspidalRatSubalgebra`, `pinchedNodalSubalgebra`, `isIntegrallyClosed_zmod_four`,
  `cuspidalRatSubalgebra_conductorIdeal`, `isSeminormal_pinchedNodalSubalgebra_rat`,
  `isSeminormal_nodeAlgebra_int`, `isRootClosed_pinchedNodalSubalgebra_zmod_two`,
  `not_isIntegrallyClosed_pinchedNodalSubalgebra_zmod_two`: strict separation witnesses.
-/

@[expose] public section

open Polynomial
open scoped nonZeroDivisors

/-! ### Relative and absolute root closedness, seminormality, and closure operators -/

section Definitions

variable (R S : Type*) [CommRing R] [CommRing S]

section RelativeDefs

variable [Algebra R S]

/-- $R$ is root-closed in $S$ if $R \to S$ is injective and every $x \in S$ with
$x^n \in \mathrm{im}(R \to S)$ for some $n > 0$ lies in $\mathrm{im}(R \to S)$. -/
class IsRootClosedIn : Prop where
  /-- The structure homomorphism $R \to S$ is injective. -/
  algebraMap_injective : Function.Injective (algebraMap R S)
  /-- Positive root powers lying in $\mathrm{im}(R \to S)$ descend to $\mathrm{im}(R \to S)$. -/
  mem_range_of_pow_mem_range :
    ∀ ⦃x : S⦄ ⦃n : ℕ⦄, 0 < n → x ^ n ∈ Set.range (algebraMap R S) →
      x ∈ Set.range (algebraMap R S)

/-- The root closure $R^{\mathrm{rc}}_S$ of $R$ in $S$, as the infimum of root-closed
$R$-subalgebras of $S$. -/
def rootClosure : Subalgebra R S :=
  sInf {A : Subalgebra R S | ∀ ⦃x : S⦄ ⦃n : ℕ⦄, 0 < n → x ^ n ∈ A → x ∈ A}

/-- Definitional unfolding of `rootClosure` as an infimum of $R$-subalgebras. -/
lemma rootClosure_def :
    rootClosure R S =
      sInf {A : Subalgebra R S |
        ∀ ⦃x : S⦄ ⦃n : ℕ⦄, 0 < n → x ^ n ∈ A → x ∈ A} := rfl

/-- $R$ is seminormal in $S$ if $R \to S$ is injective and every $x \in S$ with
$x^2, x^3 \in \mathrm{im}(R \to S)$ lies in $\mathrm{im}(R \to S)$. -/
class IsSeminormalIn : Prop where
  /-- The structure homomorphism $R \to S$ is injective. -/
  algebraMap_injective : Function.Injective (algebraMap R S)
  /-- Elements of $S$ whose square and cube lie in $\mathrm{im}(R \to S)$ descend to $R$. -/
  mem_range_of_sq_mem_of_cube_mem :
    ∀ ⦃x : S⦄, x ^ 2 ∈ Set.range (algebraMap R S) →
      x ^ 3 ∈ Set.range (algebraMap R S) → x ∈ Set.range (algebraMap R S)

/-- The seminormalization $R^{\mathrm{sn}}_S$ of $R$ in $S$, as the infimum of $R$-subalgebras
$A \subseteq S$ closed under $x^2, x^3 \in A \implies x \in A$. -/
def seminormalClosure : Subalgebra R S :=
  sInf {A : Subalgebra R S | ∀ ⦃x : S⦄, x ^ 2 ∈ A → x ^ 3 ∈ A → x ∈ A}

/-- Definitional unfolding of `seminormalClosure` as an infimum of $R$-subalgebras. -/
lemma seminormalClosure_def :
    seminormalClosure R S =
      sInf {A : Subalgebra R S | ∀ ⦃x : S⦄, x ^ 2 ∈ A → x ^ 3 ∈ A → x ∈ A} := rfl

end RelativeDefs

/-- A commutative ring $R$ is absolutely root-closed if it is root-closed in `FractionRing R`. -/
abbrev IsRootClosed : Prop := IsRootClosedIn R (FractionRing R)

/-- Swan's intrinsic seminormality: $R$ is reduced and every pair $b, c \in R$ with $b^3 = c^2$
admits $a \in R$ satisfying $a^2 = b$ and $a^3 = c$. -/
class IsSeminormal : Prop extends IsReduced R where
  /-- Every relation $b^3 = c^2$ in $R$ is solved by some $a \in R$ with $a^2 = b$ and $a^3 = c$. -/
  exists_sq_eq_and_cube_eq : ∀ ⦃b c : R⦄, b ^ 3 = c ^ 2 → ∃ a : R, a ^ 2 = b ∧ a ^ 3 = c

end Definitions

section BasicAPI

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- A subring-class carrier $A \subseteq S$ is root-closed in $S$ iff positive powers descend. -/
theorem Subring.isRootClosedIn_iff {C : Type*} [SetLike C S] [SubringClass C S] {A : C} :
    IsRootClosedIn A S ↔ ∀ ⦃x : S⦄ ⦃n : ℕ⦄, 0 < n → x ^ n ∈ A → x ∈ A := by
  refine ⟨fun ⟨_, h⟩ x n hn hx ↦ ?_,
    fun h ↦ ⟨FaithfulSMul.algebraMap_injective A S, ?_⟩⟩
  · obtain ⟨a, ha⟩ := h hn ⟨⟨x ^ n, hx⟩, rfl⟩; exact ha ▸ a.property
  · rintro x n hn ⟨a, ha⟩; exact ⟨⟨x, h hn (ha ▸ a.property)⟩, rfl⟩

/-- A subring-class carrier $A \subseteq S$ is seminormal in $S$ iff $x^2, x^3 \in A$ implies
$x \in A$. -/
theorem Subring.isSeminormalIn_iff {C : Type*} [SetLike C S] [SubringClass C S] {A : C} :
    IsSeminormalIn A S ↔ ∀ ⦃x : S⦄, x ^ 2 ∈ A → x ^ 3 ∈ A → x ∈ A := by
  refine ⟨fun ⟨_, h⟩ x hx₂ hx₃ ↦ ?_,
    fun h ↦ ⟨FaithfulSMul.algebraMap_injective A S, ?_⟩⟩
  · obtain ⟨a, ha⟩ := h ⟨⟨x ^ 2, hx₂⟩, rfl⟩ ⟨⟨x ^ 3, hx₃⟩, rfl⟩
    exact ha ▸ a.property
  · rintro x ⟨b, hb⟩ ⟨c, hc⟩; exact ⟨⟨x, h (hb ▸ b.property) (hc ▸ c.property)⟩, rfl⟩

/-- Unfolding characterization of intrinsic seminormality `IsSeminormal R`. -/
@[simp, grind =] theorem isSeminormal_iff :
    IsSeminormal R ↔
      IsReduced R ∧ ∀ ⦃b c : R⦄, b ^ 3 = c ^ 2 → ∃ a : R, a ^ 2 = b ∧ a ^ 3 = c :=
  ⟨fun h ↦ ⟨h.toIsReduced, h.exists_sq_eq_and_cube_eq⟩, fun ⟨_, h₂⟩ ↦ ⟨h₂⟩⟩

section AlgebraRS

variable [Algebra R S]

/-- Unfolding characterization of `IsRootClosedIn R S`. -/
@[simp, grind =] theorem isRootClosedIn_iff :
    IsRootClosedIn R S ↔ Function.Injective (algebraMap R S) ∧
      ∀ ⦃x : S⦄ ⦃n : ℕ⦄, 0 < n → x ^ n ∈ Set.range (algebraMap R S) →
        x ∈ Set.range (algebraMap R S) :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Unfolding characterization of `IsSeminormalIn R S`. -/
@[simp, grind =] theorem isSeminormalIn_iff :
    IsSeminormalIn R S ↔ Function.Injective (algebraMap R S) ∧
      ∀ ⦃x : S⦄, x ^ 2 ∈ Set.range (algebraMap R S) →
        x ^ 3 ∈ Set.range (algebraMap R S) → x ∈ Set.range (algebraMap R S) :=
  ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

namespace IsRootClosedIn

/-- Every commutative ring is root-closed in itself. -/
instance self : IsRootClosedIn R R :=
  ⟨Function.injective_id, fun _ _ _ _ ↦ ⟨_, rfl⟩⟩

end IsRootClosedIn

namespace IsSeminormalIn

/-- Every commutative ring is seminormal in itself. -/
instance self : IsSeminormalIn R R :=
  ⟨Function.injective_id, fun _ _ _ ↦ ⟨_, rfl⟩⟩

end IsSeminormalIn

/-- Membership characterization for `rootClosure R S`. -/
lemma mem_rootClosure_iff {x : S} :
    x ∈ rootClosure R S ↔
      ∀ A : Subalgebra R S,
        (∀ ⦃y : S⦄ ⦃n : ℕ⦄, 0 < n → y ^ n ∈ A → y ∈ A) → x ∈ A :=
  Algebra.mem_sInf

private lemma mem_rootClosure_of_pow_mem {x : S} {n : ℕ} (hn : 0 < n)
    (hx : x ^ n ∈ rootClosure R S) : x ∈ rootClosure R S :=
  mem_rootClosure_iff.mpr fun A hA ↦ hA hn (mem_rootClosure_iff.mp hx A hA)

/-- Membership characterization for `seminormalClosure R S`. -/
lemma mem_seminormalClosure_iff {x : S} :
    x ∈ seminormalClosure R S ↔
      ∀ A : Subalgebra R S,
        (∀ ⦃y : S⦄, y ^ 2 ∈ A → y ^ 3 ∈ A → y ∈ A) → x ∈ A :=
  Algebra.mem_sInf

private lemma mem_seminormalClosure_of_sq_mem_of_cube_mem {x : S}
    (hx₂ : x ^ 2 ∈ seminormalClosure R S) (hx₃ : x ^ 3 ∈ seminormalClosure R S) :
    x ∈ seminormalClosure R S :=
  mem_seminormalClosure_iff.mpr fun A hA ↦
    hA (mem_seminormalClosure_iff.mp hx₂ A hA) (mem_seminormalClosure_iff.mp hx₃ A hA)

/-- An $R$-subalgebra $A \subseteq S$ is root-closed in $S$ iff positive powers in $A$ descend. -/
theorem Subalgebra.isRootClosedIn_iff (A : Subalgebra R S) :
    IsRootClosedIn A S ↔ ∀ ⦃x : S⦄ ⦃n : ℕ⦄, 0 < n → x ^ n ∈ A → x ∈ A :=
  Subring.isRootClosedIn_iff

/-- An $R$-subalgebra $A \subseteq S$ is seminormal in $S$ iff $x^2, x^3 \in A \implies x \in A$. -/
theorem Subalgebra.isSeminormalIn_iff (A : Subalgebra R S) :
    IsSeminormalIn A S ↔ ∀ ⦃x : S⦄, x ^ 2 ∈ A → x ^ 3 ∈ A → x ∈ A :=
  Subring.isSeminormalIn_iff

end AlgebraRS

section Transfer

variable [Algebra R S] [Algebra R T]

private theorem algHom_isRootClosedIn (f : S →ₐ[R] T) (hf : Function.Injective f)
    [IsRootClosedIn R T] : IsRootClosedIn R S := by
  refine ⟨Function.Injective.of_comp (f := f) ?_, fun {x n} hn ⟨r, hr⟩ ↦ ?_⟩
  · convert IsRootClosedIn.algebraMap_injective (R := R) (S := T); ext y; exact f.commutes y
  · obtain ⟨a, ha⟩ := IsRootClosedIn.mem_range_of_pow_mem_range (R := R) (S := T) (x := f x) hn
      ⟨r, by rw [← f.commutes, hr, map_pow]⟩
    exact ⟨a, hf (by rw [f.commutes, ha])⟩

private theorem algHom_isSeminormalIn (f : S →ₐ[R] T) (hf : Function.Injective f)
    [IsSeminormalIn R T] : IsSeminormalIn R S := by
  refine ⟨Function.Injective.of_comp (f := f) ?_, fun {x} ⟨b, hb⟩ ⟨c, hc⟩ ↦ ?_⟩
  · convert IsSeminormalIn.algebraMap_injective (R := R) (S := T); ext y; exact f.commutes y
  · obtain ⟨a, ha⟩ :=
      IsSeminormalIn.mem_range_of_sq_mem_of_cube_mem (R := R) (S := T) (x := f x)
        ⟨b, by rw [← f.commutes, hb, map_pow]⟩ ⟨c, by rw [← f.commutes, hc, map_pow]⟩
    exact ⟨a, hf (by rw [f.commutes, ha])⟩

end Transfer

/-- $R$ is absolutely root-closed iff it is root-closed in any localization $K$ at $R^0$. -/
theorem isRootClosed_iff_isRootClosedIn (K : Type*) [CommRing K] [Algebra R K]
    [IsFractionRing R K] : IsRootClosed R ↔ IsRootClosedIn R K :=
  let e := IsLocalization.algEquiv R⁰ (FractionRing R) K
  ⟨fun _ ↦ algHom_isRootClosedIn e.symm.toAlgHom e.symm.injective,
    fun _ ↦ algHom_isRootClosedIn e.toAlgHom e.injective⟩

/-- Explicit elementwise criterion for `IsRootClosed R` inside any total ring of fractions $K$. -/
theorem isRootClosed_iff (K : Type*) [CommRing K] [Algebra R K] [IsFractionRing R K] :
    IsRootClosed R ↔
      ∀ ⦃x : K⦄ ⦃n : ℕ⦄, 0 < n → x ^ n ∈ Set.range (algebraMap R K) →
        x ∈ Set.range (algebraMap R K) := by
  rw [isRootClosed_iff_isRootClosedIn K, isRootClosedIn_iff,
    and_iff_right (IsFractionRing.injective R K)]

end BasicAPI

/-! ### Closure operators, subalgebra hierarchy, and Swan's cubic identity -/

section ClosureAndHierarchy

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

namespace Subalgebra

/-- Arbitrary intersections (`sInf`) of root-closed $R$-subalgebras of $S$ remain root-closed. -/
theorem isRootClosedIn_sInf {𝒜 : Set (Subalgebra R S)}
    (h : ∀ A ∈ 𝒜, IsRootClosedIn A S) : IsRootClosedIn (sInf 𝒜 : Subalgebra R S) S :=
  (isRootClosedIn_iff _).mpr fun _ _ hn hx ↦ Algebra.mem_sInf.mpr fun A hA ↦
    (isRootClosedIn_iff A).mp (h A hA) hn (Algebra.mem_sInf.mp hx A hA)

/-- Indexed intersections (`iInf`) of root-closed $R$-subalgebras of $S$ remain root-closed. -/
instance isRootClosedIn_iInf {ι : Sort*} {A : ι → Subalgebra R S}
    [h : ∀ i, IsRootClosedIn (A i) S] : IsRootClosedIn (⨅ i, A i : Subalgebra R S) S :=
  isRootClosedIn_sInf (Set.forall_mem_range.mpr h)

/-- Arbitrary intersections (`sInf`) of seminormal $R$-subalgebras of $S$ remain seminormal. -/
theorem isSeminormalIn_sInf {𝒜 : Set (Subalgebra R S)}
    (h : ∀ A ∈ 𝒜, IsSeminormalIn A S) : IsSeminormalIn (sInf 𝒜 : Subalgebra R S) S :=
  (isSeminormalIn_iff _).mpr fun _ hx₂ hx₃ ↦ Algebra.mem_sInf.mpr fun A hA ↦
    (isSeminormalIn_iff A).mp (h A hA)
      (Algebra.mem_sInf.mp hx₂ A hA) (Algebra.mem_sInf.mp hx₃ A hA)

/-- Indexed intersections (`iInf`) of seminormal $R$-subalgebras of $S$ remain seminormal. -/
instance isSeminormalIn_iInf {ι : Sort*} {A : ι → Subalgebra R S}
    [h : ∀ i, IsSeminormalIn (A i) S] : IsSeminormalIn (⨅ i, A i : Subalgebra R S) S :=
  isSeminormalIn_sInf (Set.forall_mem_range.mpr h)

end Subalgebra

namespace rootClosure

/-- The root closure $R^{\mathrm{rc}}_S$ is root-closed in $S$. -/
instance instIsRootClosedIn : IsRootClosedIn (rootClosure R S) S :=
  (Subalgebra.isRootClosedIn_iff (rootClosure R S)).mpr fun _ _ ↦ mem_rootClosure_of_pow_mem

end rootClosure

namespace seminormalClosure

/-- The seminormal closure $R^{\mathrm{sn}}_S$ is seminormal in $S$. -/
instance instIsSeminormalIn : IsSeminormalIn (seminormalClosure R S) S :=
  (Subalgebra.isSeminormalIn_iff (seminormalClosure R S)).mpr fun _ ↦
    mem_seminormalClosure_of_sq_mem_of_cube_mem

end seminormalClosure

private lemma rootClosure_le_of_isRootClosedIn (A : Subalgebra R S) [IsRootClosedIn A S] :
    rootClosure R S ≤ A := sInf_le ((Subalgebra.isRootClosedIn_iff A).mp inferInstance)

private lemma seminormalClosure_le_of_isSeminormalIn (A : Subalgebra R S) [IsSeminormalIn A S] :
    seminormalClosure R S ≤ A := sInf_le ((Subalgebra.isSeminormalIn_iff A).mp inferInstance)

variable (R S) in
/-- Closure operator sending each $R$-subalgebra $A \subseteq S$ to its root closure in $S$. -/
def Subalgebra.rootClosureOperator : ClosureOperator (Subalgebra R S) :=
  .ofCompletePred (fun A : Subalgebra R S ↦ IsRootClosedIn A S) fun _ ↦
    Subalgebra.isRootClosedIn_sInf

variable (R S) in
/-- Definitional unfolding of `Subalgebra.rootClosureOperator`. -/
lemma Subalgebra.rootClosureOperator_def :
    Subalgebra.rootClosureOperator R S = .ofCompletePred
      (fun A : Subalgebra R S ↦ IsRootClosedIn A S) fun _ ↦
        Subalgebra.isRootClosedIn_sInf := rfl

/-- Closed elements of `Subalgebra.rootClosureOperator R S` are the root-closed subalgebras. -/
@[simp, grind =] lemma Subalgebra.isClosed_rootClosureOperator_iff {A : Subalgebra R S} :
    (Subalgebra.rootClosureOperator R S).IsClosed A ↔ IsRootClosedIn A S := Iff.rfl

/-- Evaluating `Subalgebra.rootClosureOperator R S` at $\bot$ recovers `rootClosure R S`. -/
@[simp, grind =] lemma Subalgebra.rootClosureOperator_bot :
    Subalgebra.rootClosureOperator R S ⊥ = rootClosure R S := by
  refine le_antisymm (ClosureOperator.closure_min bot_le
    (isClosed_rootClosureOperator_iff.mpr inferInstance)) ?_
  have : IsRootClosedIn (Subalgebra.rootClosureOperator R S ⊥) S :=
    isClosed_rootClosureOperator_iff.mp ((Subalgebra.rootClosureOperator R S).isClosed_closure ⊥)
  exact rootClosure_le_of_isRootClosedIn _

variable (R S) in
/-- Closure operator sending each $R$-subalgebra $A \subseteq S$ to its seminormalization in $S$. -/
def Subalgebra.seminormalClosureOperator : ClosureOperator (Subalgebra R S) :=
  .ofCompletePred (fun A : Subalgebra R S ↦ IsSeminormalIn A S) fun _ ↦
    Subalgebra.isSeminormalIn_sInf

variable (R S) in
/-- Definitional unfolding of `Subalgebra.seminormalClosureOperator`. -/
lemma Subalgebra.seminormalClosureOperator_def :
    Subalgebra.seminormalClosureOperator R S = .ofCompletePred
      (fun A : Subalgebra R S ↦ IsSeminormalIn A S) fun _ ↦
        Subalgebra.isSeminormalIn_sInf := rfl

/-- Closed elements of `Subalgebra.seminormalClosureOperator R S` are the seminormal subalgebras. -/
@[simp, grind =] lemma Subalgebra.isClosed_seminormalClosureOperator_iff {A : Subalgebra R S} :
    (Subalgebra.seminormalClosureOperator R S).IsClosed A ↔ IsSeminormalIn A S := Iff.rfl

/-- Evaluating `Subalgebra.seminormalClosureOperator R S` at $\bot$ recovers
`seminormalClosure R S`. -/
@[simp, grind =] lemma Subalgebra.seminormalClosureOperator_bot :
    Subalgebra.seminormalClosureOperator R S ⊥ = seminormalClosure R S := by
  refine le_antisymm (ClosureOperator.closure_min bot_le
    (isClosed_seminormalClosureOperator_iff.mpr inferInstance)) ?_
  have : IsSeminormalIn (Subalgebra.seminormalClosureOperator R S ⊥) S :=
    isClosed_seminormalClosureOperator_iff.mp
      ((Subalgebra.seminormalClosureOperator R S).isClosed_closure ⊥)
  exact seminormalClosure_le_of_isSeminormalIn _

namespace IsIntegrallyClosedIn

/-- Every integrally closed commutative ring extension is root-closed. -/
instance (priority := 100) isRootClosedIn [IsIntegrallyClosedIn R S] :
    IsRootClosedIn R S :=
  ⟨IsIntegralClosure.algebraMap_injective R R S, fun _ _ hn ⟨_, hr⟩ ↦
    IsIntegrallyClosedIn.exists_algebraMap_eq_of_isIntegral_pow hn (hr ▸ isIntegral_algebraMap)⟩

end IsIntegrallyClosedIn

namespace IsRootClosedIn

/-- Every root-closed commutative ring extension is seminormal. -/
instance (priority := 100) isSeminormalIn [IsRootClosedIn R S] :
    IsSeminormalIn R S :=
  ⟨IsRootClosedIn.algebraMap_injective,
    fun _ hx₂ _ ↦ IsRootClosedIn.mem_range_of_pow_mem_range two_pos hx₂⟩

end IsRootClosedIn

/-- Every integrally closed commutative ring is absolutely root-closed. -/
theorem IsIntegrallyClosed.isRootClosed [IsIntegrallyClosed R] : IsRootClosed R := inferInstance

/-- The image of $R \to S$ is contained in `seminormalClosure R S`. -/
theorem bot_le_seminormalClosure : (⊥ : Subalgebra R S) ≤ seminormalClosure R S := bot_le

/-- The seminormalization `seminormalClosure R S` is contained in `rootClosure R S`. -/
theorem seminormalClosure_le_rootClosure : seminormalClosure R S ≤ rootClosure R S :=
  seminormalClosure_le_of_isSeminormalIn (rootClosure R S)

/-- The root closure `rootClosure R S` is contained in `integralClosure R S`. -/
theorem rootClosure_le_integralClosure : rootClosure R S ≤ integralClosure R S :=
  rootClosure_le_of_isRootClosedIn (integralClosure R S)

/-- When $R \to S$ is injective, $R$ is root-closed in $S$ iff `rootClosure R S = ⊥`. -/
theorem isRootClosedIn_iff_rootClosure_eq_bot (hRS : Function.Injective (algebraMap R S)) :
    IsRootClosedIn R S ↔ rootClosure R S = ⊥ := by
  refine ⟨fun _ ↦ eq_bot_iff.mpr ?_, fun h ↦ ⟨hRS, fun {x n} hn hx ↦ ?_⟩⟩
  · have : IsRootClosedIn (⊥ : Subalgebra R S) S :=
      (Subalgebra.isRootClosedIn_iff ⊥).mpr fun _ _ hm hy ↦
        Algebra.mem_bot.mpr (IsRootClosedIn.mem_range_of_pow_mem_range hm (Algebra.mem_bot.mp hy))
    exact rootClosure_le_of_isRootClosedIn (⊥ : Subalgebra R S)
  · exact Algebra.mem_bot.mp (h ▸ mem_rootClosure_of_pow_mem hn (h ▸ Algebra.mem_bot.mpr hx))

/-- If $R$ is root-closed in $S$, then `rootClosure R S = ⊥`. -/
@[simp] theorem rootClosure_eq_bot [IsRootClosedIn R S] : rootClosure R S = ⊥ :=
  (isRootClosedIn_iff_rootClosure_eq_bot IsRootClosedIn.algebraMap_injective).mp inferInstance

/-- When $R \to S$ is injective, $R$ is seminormal in $S$ iff `seminormalClosure R S = ⊥`. -/
theorem isSeminormalIn_iff_seminormalClosure_eq_bot (hRS : Function.Injective (algebraMap R S)) :
    IsSeminormalIn R S ↔ seminormalClosure R S = ⊥ := by
  refine ⟨fun _ ↦ eq_bot_iff.mpr ?_, fun h ↦ ⟨hRS, fun {x} hx₂ hx₃ ↦ ?_⟩⟩
  · have : IsSeminormalIn (⊥ : Subalgebra R S) S :=
      (Subalgebra.isSeminormalIn_iff ⊥).mpr fun _ hy₂ hy₃ ↦
        Algebra.mem_bot.mpr (IsSeminormalIn.mem_range_of_sq_mem_of_cube_mem
          (Algebra.mem_bot.mp hy₂) (Algebra.mem_bot.mp hy₃))
    exact seminormalClosure_le_of_isSeminormalIn (⊥ : Subalgebra R S)
  · exact Algebra.mem_bot.mp (h ▸ mem_seminormalClosure_of_sq_mem_of_cube_mem
      (h ▸ Algebra.mem_bot.mpr hx₂) (h ▸ Algebra.mem_bot.mpr hx₃))

/-- If $R$ is seminormal in $S$, then `seminormalClosure R S = ⊥`. -/
@[simp] theorem seminormalClosure_eq_bot [IsSeminormalIn R S] : seminormalClosure R S = ⊥ :=
  (isSeminormalIn_iff_seminormalClosure_eq_bot IsSeminormalIn.algebraMap_injective).mp inferInstance

end ClosureAndHierarchy

/-- Swan's universal cubic difference identity in any commutative ring:
$(a_1 - a_2)^3 = 4(a_1^3 - a_2^3) - 3(a_1 + a_2)(a_1^2 - a_2^2)$. -/
theorem swan_sub_cube_eq {R : Type*} [CommRing R] (a₁ a₂ : R) :
    (a₁ - a₂) ^ 3 = 4 * (a₁ ^ 3 - a₂ ^ 3) - 3 * (a₁ + a₂) * (a₁ ^ 2 - a₂ ^ 2) := by
  ring

/-- In any reduced commutative ring, elements with equal squares and equal cubes coincide. -/
theorem eq_of_sq_eq_of_cube_eq {R : Type*} [CommRing R] [IsReduced R] {a₁ a₂ : R}
    (h₂ : a₁ ^ 2 = a₂ ^ 2) (h₃ : a₁ ^ 3 = a₂ ^ 3) : a₁ = a₂ := by
  refine sub_eq_zero.mp (IsNilpotent.eq_zero ⟨3, ?_⟩)
  rw [swan_sub_cube_eq, h₂, h₃, sub_self, sub_self, mul_zero, mul_zero, sub_zero]

/-- Swan's unique-witness criterion: $R$ is intrinsically seminormal iff every relation $b^3 = c^2$
in $R$ admits a unique $a \in R$ with $a^2 = b$ and $a^3 = c$. -/
theorem isSeminormal_iff_existsUnique {R : Type*} [CommRing R] :
    IsSeminormal R ↔ ∀ b c : R, b ^ 3 = c ^ 2 → ∃! a : R, a ^ 2 = b ∧ a ^ 3 = c := by
  refine ⟨fun h b c hbc ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨a, ha₂, ha₃⟩ := h.exists_sq_eq_and_cube_eq hbc
    exact ⟨a, ⟨ha₂, ha₃⟩, fun a' ⟨ha'₂, ha'₃⟩ ↦
      eq_of_sq_eq_of_cube_eq (ha'₂.trans ha₂.symm) (ha'₃.trans ha₃.symm)⟩
  · have : IsReduced R := (isReduced_iff_pow_one_lt 2 one_lt_two).mpr fun x hx₂ ↦
      (h 0 0 (by simp)).unique ⟨hx₂, by rw [pow_succ, hx₂, zero_mul]⟩ ⟨by simp, by simp⟩
    exact ⟨fun {b c} hbc ↦ (h b c hbc).exists⟩

/-! ### Swan--Traverso comparison and permanence properties -/

/-- An intrinsically seminormal ring is seminormal in every reduced extension into which it embeds
injectively. -/
theorem IsSeminormal.isSeminormalIn {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [IsSeminormal R] [IsReduced S] (hinj : Function.Injective (algebraMap R S)) :
    IsSeminormalIn R S := by
  refine ⟨hinj, fun {x} ⟨b, hb⟩ ⟨c, hc⟩ ↦ ?_⟩
  have hbc : b ^ 3 = c ^ 2 := hinj (by rw [map_pow, map_pow, hb, hc, ← pow_mul, ← pow_mul])
  obtain ⟨a, ha₂, ha₃⟩ := IsSeminormal.exists_sq_eq_and_cube_eq hbc
  exact ⟨a, eq_of_sq_eq_of_cube_eq
    (by rw [← map_pow, ha₂, hb]) (by rw [← map_pow, ha₃, hc])⟩

/-- $R$ is seminormal in $\overline{R}_S$ iff $R$ is seminormal in $S$. -/
theorem isSeminormalIn_integralClosure_iff {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] :
    IsSeminormalIn R (integralClosure R S) ↔ IsSeminormalIn R S := by
  refine ⟨fun ⟨hinj, hsn⟩ ↦ ⟨Subtype.val_injective.comp hinj, ?_⟩,
    fun _ ↦ algHom_isSeminormalIn (integralClosure R S).val Subtype.val_injective⟩
  rintro x ⟨b, hb⟩ ⟨c, hc⟩
  have hx_int : x ∈ integralClosure R S := (hb ▸ isIntegral_algebraMap).of_pow two_pos
  obtain ⟨a, ha⟩ := hsn (x := ⟨x, hx_int⟩) ⟨b, Subtype.ext hb⟩ ⟨c, Subtype.ext hc⟩
  exact ⟨a, congrArg Subtype.val ha⟩

/-- If $R$ is seminormal in a reduced von Neumann regular commutative ring $Q$ (satisfying
$\forall y \in Q,\; \exists u \in Q,\; y^2 u = y$), then $R$ is intrinsically seminormal. -/
theorem IsSeminormalIn.isSeminormal_of_vonNeumannRegular {R Q : Type*} [CommRing R] [CommRing Q]
    [Algebra R Q] [IsReduced Q] [IsSeminormalIn R Q]
    (hvNR : ∀ y : Q, ∃ u : Q, y ^ 2 * u = y) : IsSeminormal R := by
  have hinj : Function.Injective (algebraMap R Q) := IsSeminormalIn.algebraMap_injective
  have : IsReduced R := isReduced_of_injective (algebraMap R Q) hinj
  refine ⟨fun {b c} hbc ↦ ?_⟩
  let b' : Q := algebraMap R Q b; let c' : Q := algebraMap R Q c
  have hbc' : b' ^ 3 = c' ^ 2 := by dsimp [b', c']; rw [← map_pow, ← map_pow, hbc]
  obtain ⟨u, hu⟩ := hvNR b'
  let v : Q := u ^ 2 * b'; let e : Q := b' * v
  have hb₂v : b' ^ 2 * v = b' := by dsimp [v]; linear_combination (b' * u + 1) * hu
  have hbv₂ : b' * v ^ 2 = v := by dsimp [v]; linear_combination u ^ 2 * (b' * u + 1) * hu
  have he₂ : e ^ 2 = e := by dsimp [e, v]; linear_combination b' * u ^ 2 * (b' * u + 1) * hu
  have hbe : b' * e = b' := by dsimp [e]; linear_combination hb₂v
  have hce : c' * e = c' := by
    have h0 : c' * (1 - e) = 0 := IsNilpotent.eq_zero ⟨2, by
      calc (c' * (1 - e)) ^ 2 = b' ^ 3 * (1 - 2 * e + e ^ 2) := by
            linear_combination (1 - e) ^ 2 * hbc'.symm
        _ = b' ^ 2 * (b' - b' * e) := by rw [he₂]; ring
        _ = 0 := by rw [hbe, sub_self, mul_zero]⟩
    linear_combination -h0
  let x : Q := c' * v
  have hx₂ : x ^ 2 = b' := by
    calc (c' * v) ^ 2 = b' ^ 2 * (b' * v ^ 2) := by linear_combination v ^ 2 * hbc'.symm
      _ = b' := by rw [hbv₂, hb₂v]
  have hx₃ : x ^ 3 = c' := by
    have he_mul : e * e = e := by rw [← sq, he₂]
    calc (c' * v) ^ 3 = c' * ((b' * v) ^ 2 * (b' * v)) := by
          linear_combination c' * v ^ 3 * hbc'.symm
      _ = c' * e := by change c' * (e ^ 2 * e) = _; rw [he₂, he_mul]
      _ = c' := hce
  obtain ⟨a, ha⟩ := IsSeminormalIn.mem_range_of_sq_mem_of_cube_mem
    (R := R) (S := Q) (x := x) ⟨b, hx₂.symm⟩ ⟨c, hx₃.symm⟩
  exact ⟨a, hinj (by rw [map_pow, ha, hx₂]), hinj (by rw [map_pow, ha, hx₃])⟩

/-- Over an injective homomorphism $R \to Q$ into a reduced von Neumann regular ring $Q$, $R$ is
intrinsically seminormal iff $R$ is seminormal in $Q$. -/
theorem isSeminormal_iff_isSeminormalIn_of_vonNeumannRegular {R Q : Type*} [CommRing R]
    [CommRing Q] [Algebra R Q] [IsReduced Q] (hinj : Function.Injective (algebraMap R Q))
    (hvNR : ∀ y : Q, ∃ u : Q, y ^ 2 * u = y) : IsSeminormal R ↔ IsSeminormalIn R Q :=
  ⟨fun _ ↦ IsSeminormal.isSeminormalIn hinj,
    fun _ ↦ IsSeminormalIn.isSeminormal_of_vonNeumannRegular hvNR⟩

/-- A commutative ring $R$ admitting a fraction field $K$ is intrinsically seminormal iff $R$ is
seminormal in $K$. -/
theorem isSeminormal_iff_isSeminormalIn_fractionRing {R : Type*} [CommRing R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] :
    IsSeminormal R ↔ IsSeminormalIn R K :=
  isSeminormal_iff_isSeminormalIn_of_vonNeumannRegular (IsFractionRing.injective R K)
    fun y ↦ ⟨y⁻¹, by by_cases hy : y = 0 <;> simp [hy, sq]⟩

/-- A commutative ring $R$ admitting a fraction field $K$ is intrinsically seminormal iff $R$ is
seminormal in $\overline{R}_K$. -/
theorem isSeminormal_iff_isSeminormalIn_integralClosure {R : Type*} [CommRing R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] :
    IsSeminormal R ↔ IsSeminormalIn R (integralClosure R K) :=
  (isSeminormal_iff_isSeminormalIn_fractionRing K).trans isSeminormalIn_integralClosure_iff.symm

/-- Every root-closed integral domain is intrinsically seminormal. -/
theorem IsRootClosed.isSeminormal {R : Type*} [CommRing R] [IsDomain R] [IsRootClosed R] :
    IsSeminormal R :=
  (isSeminormal_iff_isSeminormalIn_fractionRing (FractionRing R)).mpr inferInstance

namespace IsIntegrallyClosed

/-- Every integrally closed integral domain is intrinsically seminormal. -/
instance (priority := 100) isSeminormal {R : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] : IsSeminormal R :=
  IsRootClosed.isSeminormal

end IsIntegrallyClosed

section ProdPermanence

variable (R₁ R₂ S₁ S₂ : Type*) [CommRing R₁] [CommRing R₂]
  [CommRing S₁] [CommRing S₂] [Algebra R₁ S₁] [Algebra R₂ S₂]

/-- Binary direct products preserve and reflect relative root closedness coordinatewise. -/
theorem isRootClosedIn_prod_iff :
    let _ : Algebra (R₁ × R₂) (S₁ × S₂) :=
      ((algebraMap R₁ S₁).prodMap (algebraMap R₂ S₂)).toAlgebra
    IsRootClosedIn (R₁ × R₂) (S₁ × S₂) ↔
      IsRootClosedIn R₁ S₁ ∧ IsRootClosedIn R₂ S₂ := by
  let _ : Algebra (R₁ × R₂) (S₁ × S₂) :=
    ((algebraMap R₁ S₁).prodMap (algebraMap R₂ S₂)).toAlgebra
  change IsRootClosedIn (R₁ × R₂) (S₁ × S₂) ↔ _
  refine ⟨fun ⟨hinj, hpow⟩ ↦ ⟨⟨fun a b hab ↦ congrArg Prod.fst (@hinj (a, 0) (b, 0)
      (Prod.ext hab rfl)), fun {x₁ n} hn ⟨r₁, hr₁⟩ ↦ ?_⟩,
    ⟨fun a b hab ↦ congrArg Prod.snd (@hinj (0, a) (0, b) (Prod.ext rfl hab)),
      fun {x₂ n} hn ⟨r₂, hr₂⟩ ↦ ?_⟩⟩,
    fun ⟨⟨hinj₁, hpow₁⟩, ⟨hinj₂, hpow₂⟩⟩ ↦
      ⟨Prod.map_injective.mpr ⟨hinj₁, hinj₂⟩, fun {x n} hn ⟨r, hr⟩ ↦ ?_⟩⟩
  · have h₀ : algebraMap R₂ S₂ 0 = ((0 : S₂) ^ n) := by simp [zero_pow hn.ne']
    obtain ⟨⟨a₁, _⟩, ha⟩ := hpow (x := (x₁, 0)) hn ⟨(r₁, 0), Prod.ext hr₁ h₀⟩
    exact ⟨a₁, congrArg Prod.fst ha⟩
  · have h₀ : algebraMap R₁ S₁ 0 = ((0 : S₁) ^ n) := by simp [zero_pow hn.ne']
    obtain ⟨⟨_, a₂⟩, ha⟩ := hpow (x := (0, x₂)) hn ⟨(0, r₂), Prod.ext h₀ hr₂⟩
    exact ⟨a₂, congrArg Prod.snd ha⟩
  · obtain ⟨a₁, ha₁⟩ := hpow₁ hn ⟨r.1, congrArg Prod.fst hr⟩
    obtain ⟨a₂, ha₂⟩ := hpow₂ hn ⟨r.2, congrArg Prod.snd hr⟩
    exact ⟨(a₁, a₂), Prod.ext ha₁ ha₂⟩

/-- Binary direct products preserve and reflect relative seminormality coordinatewise. -/
theorem isSeminormalIn_prod_iff :
    let _ : Algebra (R₁ × R₂) (S₁ × S₂) :=
      ((algebraMap R₁ S₁).prodMap (algebraMap R₂ S₂)).toAlgebra
    IsSeminormalIn (R₁ × R₂) (S₁ × S₂) ↔
      IsSeminormalIn R₁ S₁ ∧ IsSeminormalIn R₂ S₂ := by
  let _ : Algebra (R₁ × R₂) (S₁ × S₂) :=
    ((algebraMap R₁ S₁).prodMap (algebraMap R₂ S₂)).toAlgebra
  change IsSeminormalIn (R₁ × R₂) (S₁ × S₂) ↔ _
  refine ⟨fun ⟨hinj, hsn⟩ ↦ ⟨⟨fun a b hab ↦ congrArg Prod.fst (@hinj (a, 0) (b, 0)
      (Prod.ext hab rfl)), fun {x₁} ⟨b₁, hb₁⟩ ⟨c₁, hc₁⟩ ↦ ?_⟩,
    ⟨fun a b hab ↦ congrArg Prod.snd (@hinj (0, a) (0, b) (Prod.ext rfl hab)),
      fun {x₂} ⟨b₂, hb₂⟩ ⟨c₂, hc₂⟩ ↦ ?_⟩⟩,
    fun ⟨⟨hinj₁, hsn₁⟩, ⟨hinj₂, hsn₂⟩⟩ ↦
      ⟨Prod.map_injective.mpr ⟨hinj₁, hinj₂⟩, fun {x} ⟨b, hb⟩ ⟨c, hc⟩ ↦ ?_⟩⟩
  · obtain ⟨⟨a₁, _⟩, ha⟩ := hsn (x := (x₁, 0))
      ⟨(b₁, 0), Prod.ext hb₁ (by change algebraMap R₂ S₂ 0 = 0 ^ 2; simp)⟩
      ⟨(c₁, 0), Prod.ext hc₁ (by change algebraMap R₂ S₂ 0 = 0 ^ 3; simp)⟩
    exact ⟨a₁, congrArg Prod.fst ha⟩
  · obtain ⟨⟨_, a₂⟩, ha⟩ := hsn (x := (0, x₂))
      ⟨(0, b₂), Prod.ext (by change algebraMap R₁ S₁ 0 = 0 ^ 2; simp) hb₂⟩
      ⟨(0, c₂), Prod.ext (by change algebraMap R₁ S₁ 0 = 0 ^ 3; simp) hc₂⟩
    exact ⟨a₂, congrArg Prod.snd ha⟩
  · obtain ⟨a₁, ha₁⟩ := hsn₁ ⟨b.1, (Prod.mk.inj hb).1⟩ ⟨c.1, (Prod.mk.inj hc).1⟩
    obtain ⟨a₂, ha₂⟩ := hsn₂ ⟨b.2, (Prod.mk.inj hb).2⟩ ⟨c.2, (Prod.mk.inj hc).2⟩
    exact ⟨(a₁, a₂), Prod.ext ha₁ ha₂⟩

end ProdPermanence

/-- A binary direct product $R_1 \times R_2$ is intrinsically seminormal iff both factors are. -/
theorem isSeminormal_prod_iff {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] :
    IsSeminormal (R₁ × R₂) ↔ IsSeminormal R₁ ∧ IsSeminormal R₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ ⟨fun {b c} hbc ↦ ?_⟩⟩
  · have : IsReduced R₁ := (isReduced_iff_pow_one_lt 2 one_lt_two).mpr fun x hx ↦
      congrArg Prod.fst (h.toIsReduced.eq_zero (x, 0) ⟨2, Prod.ext hx (by simp)⟩)
    have : IsReduced R₂ := (isReduced_iff_pow_one_lt 2 one_lt_two).mpr fun x hx ↦
      congrArg Prod.snd (h.toIsReduced.eq_zero (0, x) ⟨2, Prod.ext (by simp) hx⟩)
    refine ⟨⟨fun {b₁ c₁} h₁ ↦ ?_⟩, ⟨fun {b₂ c₂} h₂ ↦ ?_⟩⟩
    · obtain ⟨⟨a₁, _⟩, ha₂, ha₃⟩ := h.exists_sq_eq_and_cube_eq
        (show (b₁, (0 : R₂)) ^ 3 = (c₁, 0) ^ 2 from Prod.ext h₁ (by simp))
      exact ⟨a₁, congrArg Prod.fst ha₂, congrArg Prod.fst ha₃⟩
    · obtain ⟨⟨_, a₂⟩, ha₂, ha₃⟩ := h.exists_sq_eq_and_cube_eq
        (show ((0 : R₁), b₂) ^ 3 = (0, c₂) ^ 2 from Prod.ext (by simp) h₂)
      exact ⟨a₂, congrArg Prod.snd ha₂, congrArg Prod.snd ha₃⟩
  · obtain ⟨a₁, ha₁₂, ha₁₃⟩ := h₁.exists_sq_eq_and_cube_eq (congrArg Prod.fst hbc)
    obtain ⟨a₂, ha₂₂, ha₂₃⟩ := h₂.exists_sq_eq_and_cube_eq (congrArg Prod.snd hbc)
    exact ⟨(a₁, a₂), Prod.ext ha₁₂ ha₂₂, Prod.ext ha₁₃ ha₂₃⟩

namespace Prod

/-- Binary products of intrinsically seminormal commutative rings are intrinsically seminormal. -/
instance instIsSeminormal {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    [IsSeminormal R₁] [IsSeminormal R₂] : IsSeminormal (R₁ × R₂) :=
  isSeminormal_prod_iff.mpr ⟨inferInstance, inferInstance⟩

end Prod

/-- Intrinsic seminormality is preserved by localization at any submonoid $M \subseteq R$. -/
theorem IsSeminormal.of_isLocalization {R : Type*} (S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [IsSeminormal R] (M : Submonoid R) [IsLocalization M S] :
    IsSeminormal S := by
  have : IsReduced S := (isReduced_iff_pow_one_lt 2 one_lt_two).mpr fun x hx ↦ by
    obtain ⟨⟨y, s⟩, hs⟩ := IsLocalization.surj M x
    dsimp only at hs
    obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists M S).mp
      (show algebraMap R S (y ^ 2) = algebraMap R S 0 by
        rw [map_zero, map_pow, ← hs, mul_pow, hx, zero_mul])
    have hty : (t : R) * y = 0 := IsNilpotent.eq_zero ⟨2, by
      calc ((t : R) * y) ^ 2 = (t : R) * ((t : R) * y ^ 2) := by ring
        _ = 0 := by rw [ht, mul_zero, mul_zero]⟩
    exact (IsLocalization.map_units S s).mul_left_inj.mp
      (by rw [hs, zero_mul, IsLocalization.map_eq_zero_iff M]; exact ⟨t, hty⟩)
  refine ⟨fun {p q} hpq ↦ ?_⟩
  obtain ⟨⟨b, s⟩, hb⟩ := IsLocalization.surj M p
  obtain ⟨⟨c, t⟩, hc⟩ := IsLocalization.surj M q; dsimp only at hb hc
  let m : M := s * t; let b₁ : R := b * (s : R) * (t : R) ^ 2
  let c₁ : R := c * (s : R) ^ 3 * (t : R) ^ 2
  have hpb₁ : p * algebraMap R S ((m : R) ^ 2) = algebraMap R S b₁ := by
    simp only [m, b₁, Submonoid.coe_mul, map_mul, map_pow]
    linear_combination (algebraMap R S s * algebraMap R S t ^ 2) * hb
  have hqc₁ : q * algebraMap R S ((m : R) ^ 3) = algebraMap R S c₁ := by
    simp only [m, c₁, Submonoid.coe_mul, map_mul, map_pow]
    linear_combination (algebraMap R S s ^ 3 * algebraMap R S t ^ 2) * hc
  have heqS : algebraMap R S (b₁ ^ 3) = algebraMap R S (c₁ ^ 2) := by
    calc algebraMap R S (b₁ ^ 3)
        = (p * algebraMap R S ((m : R) ^ 2)) ^ 3 := by rw [map_pow, hpb₁]
      _ = p ^ 3 * algebraMap R S ((m : R) ^ 6) := by simp only [mul_pow, map_pow]; ring
      _ = (q * algebraMap R S ((m : R) ^ 3)) ^ 2 := by rw [hpq]; simp only [mul_pow, map_pow]; ring
      _ = algebraMap R S (c₁ ^ 2) := by rw [hqc₁, map_pow]
  obtain ⟨k, hk⟩ := (IsLocalization.eq_iff_exists M S).mp heqS
  obtain ⟨a, ha₂, ha₃⟩ := IsSeminormal.exists_sq_eq_and_cube_eq
    (show ((k : R) ^ 2 * b₁) ^ 3 = ((k : R) ^ 3 * c₁) ^ 2 by
      linear_combination (k : R) ^ 5 * hk)
  let z : S := IsLocalization.mk' S a (k * m)
  have hz : z * algebraMap R S (k * m : M) = algebraMap R S a := IsLocalization.mk'_spec S a (k * m)
  let u : Sˣ := (IsLocalization.map_units S (k * m)).unit
  have hu : (u : S) = algebraMap R S (k * m : M) := rfl
  refine ⟨z, (u ^ 2).mul_left_inj.mp ?_, (u ^ 3).mul_left_inj.mp ?_⟩
  · calc z ^ 2 * ↑(u ^ 2) = algebraMap R S (k : R) ^ 2 * (p * algebraMap R S ((m : R) ^ 2)) := by
          rw [Units.val_pow_eq_pow_val, hu, ← mul_pow, hz, ← map_pow, ha₂,
            hpb₁, map_mul, map_pow]
      _ = p * ↑(u ^ 2) := by
          rw [Units.val_pow_eq_pow_val, hu]; simp only [Submonoid.coe_mul, map_mul, map_pow]; ring
  · calc z ^ 3 * ↑(u ^ 3) = algebraMap R S (k : R) ^ 3 * (q * algebraMap R S ((m : R) ^ 3)) := by
          rw [Units.val_pow_eq_pow_val, hu, ← mul_pow, hz, ← map_pow, ha₃,
            hqc₁, map_mul, map_pow]
      _ = q * ↑(u ^ 3) := by
          rw [Units.val_pow_eq_pow_val, hu]; simp only [Submonoid.coe_mul, map_mul, map_pow]; ring

/-! ### Traverso's radical conductor theorem -/

section RadicalConductor

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]

/-- Traverso's radical conductor theorem: for any $R$-subalgebra $A \subseteq B$ seminormal in $B$,
the ambient conductor ideal $\mathfrak{f}(A, B) \subseteq B$ is radical (without assuming $B$ is
reduced). -/
theorem Subalgebra.conductorIdeal_isRadical (A : Subalgebra R B) [IsSeminormalIn A B] :
    A.conductorIdeal.IsRadical := by
  refine (Ideal.isRadical_iff_pow_one_lt 2 one_lt_two).mpr fun x hx ↦ ?_
  rw [Subalgebra.mem_conductorIdeal_iff] at hx ⊢
  intro y
  refine (Subalgebra.isSeminormalIn_iff A).mp inferInstance
    (by simpa only [mul_pow] using hx (y ^ 2)) ?_
  have h₃ : (x * y) ^ 3 = x ^ 2 * (x * y ^ 3) := by ring
  exact h₃ ▸ hx (x * y ^ 3)

/-- If $A \subseteq B$ is seminormal in $B$, the contracted conductor $\mathfrak{f}(A, B) \cap A$
is a radical ideal of $A$. -/
theorem Subalgebra.comap_conductorIdeal_isRadical (A : Subalgebra R B) [IsSeminormalIn A B] :
    (A.conductorIdeal.comap A.val.toRingHom).IsRadical :=
  A.conductorIdeal_isRadical.comap A.val.toRingHom

/-- If $R$ is seminormal in $B$, the base conductor ideal `TauCeti.Algebra.conductor R B` is
radical. -/
theorem TauCeti.Algebra.conductor_isRadical [IsSeminormalIn R B] :
    (TauCeti.Algebra.conductor R B).IsRadical := by
  refine (Ideal.isRadical_iff_pow_one_lt 2 one_lt_two).mpr fun r hr ↦ ?_
  rw [TauCeti.Algebra.mem_conductor_iff] at hr ⊢
  intro y
  obtain ⟨b, hb⟩ := hr (y ^ 2); obtain ⟨c, hc⟩ := hr (algebraMap R B r * y ^ 3)
  exact IsSeminormalIn.mem_range_of_sq_mem_of_cube_mem
    (R := R) (S := B) (x := algebraMap R B r * y)
    ⟨b, by rw [hb, map_pow]; ring⟩ ⟨c, by rw [hc, map_pow]; ring⟩

end RadicalConductor

/-! ### Strict separation witnesses across the seminormality hierarchy -/

private lemma zmod_four_nonZeroDivisors_le_isUnit : (ZMod 4)⁰ ≤ IsUnit.submonoid (ZMod 4) := by
  intro x hx; fin_cases x
  · exact absurd (mem_nonZeroDivisors_iff_left.mp hx 1 (zero_mul 1)) (by decide)
  · exact isUnit_one
  · exact absurd (mem_nonZeroDivisors_iff_left.mp hx 2 (by decide)) (by decide)
  · exact ⟨⟨3, 3, by decide, by decide⟩, rfl⟩

/-- The ring $\mathbb{Z} / 4\mathbb{Z}$ is integrally closed in its total ring of fractions. -/
theorem isIntegrallyClosed_zmod_four : IsIntegrallyClosed (ZMod 4) :=
  (IsLocalization.atUnits (ZMod 4) (ZMod 4)⁰
    zmod_four_nonZeroDivisors_le_isUnit).isIntegrallyClosedIn.mp inferInstance

/-- The ring $\mathbb{Z} / 4\mathbb{Z}$ is root-closed in its total ring of fractions. -/
theorem isRootClosed_zmod_four : IsRootClosed (ZMod 4) :=
  have : IsIntegrallyClosed (ZMod 4) := isIntegrallyClosed_zmod_four
  IsIntegrallyClosed.isRootClosed

/-- The ring $\mathbb{Z} / 4\mathbb{Z}$ is not reduced ($2 \neq 0$ while $2^2 = 0$). -/
theorem not_isReduced_zmod_four : ¬ IsReduced (ZMod 4) :=
  fun h ↦ absurd (h.eq_zero (2 : ZMod 4) ⟨2, by decide⟩) (by decide)

/-- The ring $\mathbb{Z} / 4\mathbb{Z}$ is not intrinsically seminormal. -/
theorem not_isSeminormal_zmod_four : ¬ IsSeminormal (ZMod 4) :=
  fun h ↦ not_isReduced_zmod_four h.toIsReduced

/-- The cuspidal $\mathbb{Q}$-subalgebra $\{f \in \mathbb{Q}[X] \mid c_1(f) = 0\} =
\mathbb{Q}[X^2, X^3] \subseteq \mathbb{Q}[X]$. -/
def cuspidalRatSubalgebra : Subalgebra ℚ ℚ[X] where
  carrier := {f : ℚ[X] | f.coeff 1 = 0}
  mul_mem' {f g} hf hg := by
    change f.coeff 1 = 0 at hf; change g.coeff 1 = 0 at hg; change (f * g).coeff 1 = 0
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero]; simp [hf, hg]
  one_mem' := by simp [coeff_one]
  add_mem' {f g} hf hg := by
    change f.coeff 1 = 0 at hf; change g.coeff 1 = 0 at hg; change (f + g).coeff 1 = 0
    rw [coeff_add, hf, hg, add_zero]
  zero_mem' := by simp
  algebraMap_mem' _ := by simp

/-- Underlying carrier characterization of `cuspidalRatSubalgebra`. -/
lemma cuspidalRatSubalgebra_def :
    (cuspidalRatSubalgebra : Set ℚ[X]) = {f : ℚ[X] | f.coeff 1 = 0} := rfl

/-- Membership characterization for `cuspidalRatSubalgebra`. -/
@[simp, grind =] lemma mem_cuspidalRatSubalgebra_iff {f : ℚ[X]} :
    f ∈ cuspidalRatSubalgebra ↔ f.coeff 1 = 0 := Iff.rfl

/-- The cuspidal subalgebra $\mathbb{Q}[X^2, X^3] \subseteq \mathbb{Q}[X]$ is an integral domain. -/
theorem isDomain_cuspidalRatSubalgebra : IsDomain cuspidalRatSubalgebra := inferInstance

/-- The cuspidal subalgebra `cuspidalRatSubalgebra` is not seminormal in $\mathbb{Q}[X]$. -/
theorem not_isSeminormalIn_cuspidalRatSubalgebra : ¬ IsSeminormalIn cuspidalRatSubalgebra ℚ[X] := by
  intro h
  have hX : (X : ℚ[X]) ∈ cuspidalRatSubalgebra :=
    (Subalgebra.isSeminormalIn_iff cuspidalRatSubalgebra).mp h
      (by simp [coeff_X_pow]) (by simp [coeff_X_pow])
  simp [mem_cuspidalRatSubalgebra_iff] at hX

/-- The cuspidal domain `cuspidalRatSubalgebra` is not intrinsically seminormal. -/
theorem not_isSeminormal_cuspidalRatSubalgebra : ¬ IsSeminormal cuspidalRatSubalgebra :=
  fun h ↦ not_isSeminormalIn_cuspidalRatSubalgebra (h.isSeminormalIn Subtype.val_injective)

/-- The ambient conductor ideal of `cuspidalRatSubalgebra` in $\mathbb{Q}[X]$ is $(X^2)$. -/
theorem cuspidalRatSubalgebra_conductorIdeal :
    cuspidalRatSubalgebra.conductorIdeal = Ideal.span {Polynomial.X ^ 2} := by
  apply le_antisymm
  · intro f hf
    rw [Subalgebra.mem_conductorIdeal_iff] at hf
    obtain ⟨g, rfl⟩ := X_dvd_iff.mpr (show f.coeff 0 = 0 by simpa [coeff_mul_X] using hf X)
    obtain ⟨h, rfl⟩ := X_dvd_iff.mpr
      (show g.coeff 0 = 0 by simpa [mul_comm X g, coeff_mul_X] using hf 1)
    exact Ideal.mem_span_singleton.mpr ⟨h, by ring⟩
  · rw [Ideal.span_singleton_le_iff_mem, Subalgebra.mem_conductorIdeal_iff]
    intro g; rw [mem_cuspidalRatSubalgebra_iff, mul_comm, coeff_mul_X_pow']; simp

/-- The ambient conductor ideal of `cuspidalRatSubalgebra` in $\mathbb{Q}[X]$ is not radical. -/
theorem not_isRadical_conductorIdeal_cuspidalRatSubalgebra :
    ¬ cuspidalRatSubalgebra.conductorIdeal.IsRadical := by
  intro hrad
  have hX₂ : (X : ℚ[X]) ^ 2 ∈ cuspidalRatSubalgebra.conductorIdeal :=
    cuspidalRatSubalgebra_conductorIdeal ▸ Ideal.subset_span rfl
  have hX : (X : ℚ[X]) ∈ cuspidalRatSubalgebra :=
    cuspidalRatSubalgebra.conductorIdeal_subset (hrad ⟨2, hX₂⟩)
  simp [mem_cuspidalRatSubalgebra_iff] at hX

/-- The pinched nodal $k$-subalgebra $\{f \in k[X] \mid f(0) = f(1)\} \subseteq k[X]$. -/
def pinchedNodalSubalgebra (k : Type*) [CommRing k] : Subalgebra k k[X] where
  carrier := {f : k[X] | f.eval 0 = f.eval 1}
  mul_mem' {f g} hf hg := by
    change f.eval 0 = f.eval 1 at hf; change g.eval 0 = g.eval 1 at hg
    change (f * g).eval 0 = (f * g).eval 1; rw [eval_mul, eval_mul, hf, hg]
  one_mem' := by change (1 : k[X]).eval 0 = (1 : k[X]).eval 1; simp
  add_mem' {f g} hf hg := by
    change f.eval 0 = f.eval 1 at hf; change g.eval 0 = g.eval 1 at hg
    change (f + g).eval 0 = (f + g).eval 1; rw [eval_add, eval_add, hf, hg]
  zero_mem' := by change (0 : k[X]).eval 0 = (0 : k[X]).eval 1; simp
  algebraMap_mem' r := by change (algebraMap k k[X] r).eval 0 = (algebraMap k k[X] r).eval 1; simp

/-- Underlying carrier characterization of `pinchedNodalSubalgebra`. -/
lemma pinchedNodalSubalgebra_def (k : Type*) [CommRing k] :
    (pinchedNodalSubalgebra k : Set k[X]) = {f : k[X] | f.eval 0 = f.eval 1} := rfl

/-- Membership characterization for `pinchedNodalSubalgebra k`. -/
@[simp, grind =] lemma mem_pinchedNodalSubalgebra_iff {k : Type*} [CommRing k] {f : k[X]} :
    f ∈ pinchedNodalSubalgebra k ↔ f.eval 0 = f.eval 1 := Iff.rfl

/-- The $\mathbb{Q}$-pinched nodal subalgebra is an integral domain. -/
theorem isDomain_pinchedNodalSubalgebra_rat : IsDomain (pinchedNodalSubalgebra ℚ) := inferInstance

private theorem isFractionRing_pinchedNodalSubalgebra (k : Type*) [Field k] :
    IsFractionRing (pinchedNodalSubalgebra k) (FractionRing k[X]) := by
  have hu₀ : (X * (X - 1) : k[X]) ≠ 0 := mul_ne_zero X_ne_zero (X_sub_C_ne_zero 1)
  have hmul_mem : ∀ h : k[X], h * (X * (X - 1)) ∈ pinchedNodalSubalgebra k := fun h ↦ by
    simp [mem_pinchedNodalSubalgebra_iff]
  refine ⟨fun y ↦ ?_, fun z ↦ ?_, ?_⟩
  · have hy : y.val.val ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero y.property (Subtype.ext h0)
    exact IsLocalization.map_units (FractionRing k[X])
      ⟨y.val.val, mem_nonZeroDivisors_iff_ne_zero.mpr hy⟩
  · obtain ⟨⟨p, g⟩, hz⟩ := IsLocalization.surj (k[X])⁰ z
    dsimp only at hz
    have hg₀ : (g : k[X]) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp g.property
    let den : pinchedNodalSubalgebra k := ⟨(g : k[X]) * (X * (X - 1)), hmul_mem g⟩
    have hden : den ∈ (pinchedNodalSubalgebra k)⁰ :=
      mem_nonZeroDivisors_iff_ne_zero.mpr fun h0 ↦
        mul_ne_zero hg₀ hu₀ (congrArg Subtype.val h0)
    refine ⟨⟨⟨p * (X * (X - 1)), hmul_mem p⟩, ⟨den, hden⟩⟩, ?_⟩
    change z * algebraMap k[X] (FractionRing k[X]) ((g : k[X]) * (X * (X - 1))) =
      algebraMap k[X] (FractionRing k[X]) (p * (X * (X - 1)))
    rw [map_mul, ← mul_assoc, hz, ← map_mul]
  · intro x y hxy; refine ⟨1, ?_⟩; rw [Submonoid.coe_one, one_mul, one_mul]
    exact Subtype.ext (IsFractionRing.injective k[X] (FractionRing k[X]) hxy)

private lemma exists_poly_of_pow_mem_pinchedNodal {k : Type*} [Field k]
    {q : FractionRing k[X]} {n : ℕ} (hn : 0 < n)
    (hq : q ^ n ∈ Set.range (algebraMap (pinchedNodalSubalgebra k) (FractionRing k[X]))) :
    ∃ f : k[X], algebraMap k[X] (FractionRing k[X]) f = q ∧
      (f.eval 0) ^ n = (f.eval 1) ^ n := by
  rcases hq with ⟨g, hg⟩
  have hqn : algebraMap k[X] (FractionRing k[X]) g.val = q ^ n := hg
  obtain ⟨f, hf⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    ((hqn ▸ isIntegral_algebraMap).of_pow hn)
  have hfg : f ^ n = g.val := IsFractionRing.injective k[X] (FractionRing k[X])
    (by rw [map_pow, hf, hqn])
  exact ⟨f, hf, by
    rw [← eval_pow, ← eval_pow]; exact mem_pinchedNodalSubalgebra_iff.mp (hfg ▸ g.property)⟩

/-- The $\mathbb{Q}$-pinched nodal domain `pinchedNodalSubalgebra ℚ` is seminormal. -/
theorem isSeminormal_pinchedNodalSubalgebra_rat : IsSeminormal (pinchedNodalSubalgebra ℚ) := by
  have : IsFractionRing (pinchedNodalSubalgebra ℚ) (FractionRing ℚ[X]) :=
    isFractionRing_pinchedNodalSubalgebra ℚ
  refine (isSeminormal_iff_isSeminormalIn_fractionRing (FractionRing ℚ[X])).mpr
    ⟨IsFractionRing.injective _ _, fun {q} hq₂ hq₃ ↦ ?_⟩
  obtain ⟨f, hf, hf₂⟩ := exists_poly_of_pow_mem_pinchedNodal two_pos hq₂
  obtain ⟨f', hf', hf₃⟩ := exists_poly_of_pow_mem_pinchedNodal (Nat.succ_pos 2) hq₃
  rw [IsFractionRing.injective ℚ[X] (FractionRing ℚ[X]) (hf'.trans hf.symm)] at hf₃
  exact ⟨⟨f, mem_pinchedNodalSubalgebra_iff.mpr (eq_of_sq_eq_of_cube_eq hf₂ hf₃)⟩, hf⟩

/-- The $\mathbb{Q}$-pinched nodal subalgebra is seminormal in $\mathbb{Q}[X]$. -/
theorem isSeminormalIn_pinchedNodalSubalgebra_rat :
    IsSeminormalIn (pinchedNodalSubalgebra ℚ) ℚ[X] :=
  have : IsSeminormal (pinchedNodalSubalgebra ℚ) := isSeminormal_pinchedNodalSubalgebra_rat
  IsSeminormal.isSeminormalIn Subtype.val_injective

/-- The $\mathbb{Q}$-pinched nodal domain `pinchedNodalSubalgebra ℚ` is not root-closed. -/
theorem not_isRootClosed_pinchedNodalSubalgebra_rat :
    ¬ IsRootClosed (pinchedNodalSubalgebra ℚ) := by
  have : IsFractionRing (pinchedNodalSubalgebra ℚ) (FractionRing ℚ[X]) :=
    isFractionRing_pinchedNodalSubalgebra ℚ
  rw [isRootClosed_iff (FractionRing ℚ[X])]; intro hrc; let h : ℚ[X] := 2 * X - 1
  have hh₂ : h ^ 2 ∈ pinchedNodalSubalgebra ℚ := by
    simp only [h, mem_pinchedNodalSubalgebra_iff, eval_pow, eval_sub, eval_mul, eval_ofNat,
      eval_X, eval_one]; norm_num
  obtain ⟨g, hg⟩ := hrc (x := algebraMap ℚ[X] (FractionRing ℚ[X]) h) two_pos
    ⟨⟨h ^ 2, hh₂⟩, by change algebraMap ℚ[X] _ (h ^ 2) = _; rw [map_pow]⟩
  have hgh : g.val = h := IsFractionRing.injective ℚ[X] (FractionRing ℚ[X]) hg
  have heval : h.eval 0 = h.eval 1 := mem_pinchedNodalSubalgebra_iff.mp (hgh ▸ g.property)
  norm_num [h] at heval

/-- The split nodal ring $\mathbb{Z}[X, Y] / (X Y)$ (`TauCeti.NodeAlgebra ℤ 0`) is intrinsically
seminormal. -/
theorem isSeminormal_nodeAlgebra_int : IsSeminormal (TauCeti.NodeAlgebra ℤ 0) := by
  have : IsReduced (TauCeti.NodeAlgebra ℤ 0) :=
    isReduced_of_injective (TauCeti.NodeAlgebra.branchMap ℤ)
      (TauCeti.NodeAlgebra.branchMap_injective ℤ)
  refine ⟨fun {b c} hbc ↦ ?_⟩
  have hbc_map : (TauCeti.NodeAlgebra.branchMap ℤ b) ^ 3 =
      (TauCeti.NodeAlgebra.branchMap ℤ c) ^ 2 := by rw [← map_pow, ← map_pow, hbc]
  have hsn : IsSeminormal (ℤ[X] × ℤ[X]) := inferInstance
  obtain ⟨a, ha₂, ha₃⟩ := hsn.exists_sq_eq_and_cube_eq hbc_map
  have hb_mem := (TauCeti.NodeAlgebra.mem_range_branchMap_iff ℤ _).mp ⟨b, rfl⟩
  have hc_mem := (TauCeti.NodeAlgebra.mem_range_branchMap_iff ℤ _).mp ⟨c, rfl⟩
  have ha_sq : (a.1.coeff 0) ^ 2 = (a.2.coeff 0) ^ 2 := by
    simpa only [Prod.pow_fst, Prod.pow_snd, coeff_zero_eq_eval_zero, eval_pow] using
      (congrArg (fun p : ℤ[X] × ℤ[X] ↦ p.1.coeff 0) ha₂).trans
        (hb_mem.trans (congrArg (fun p : ℤ[X] × ℤ[X] ↦ p.2.coeff 0) ha₂).symm)
  have ha_cube : (a.1.coeff 0) ^ 3 = (a.2.coeff 0) ^ 3 := by
    simpa only [Prod.pow_fst, Prod.pow_snd, coeff_zero_eq_eval_zero, eval_pow] using
      (congrArg (fun p : ℤ[X] × ℤ[X] ↦ p.1.coeff 0) ha₃).trans
        (hc_mem.trans (congrArg (fun p : ℤ[X] × ℤ[X] ↦ p.2.coeff 0) ha₃).symm)
  obtain ⟨z, hz⟩ := (TauCeti.NodeAlgebra.mem_range_branchMap_iff ℤ a).mpr
    (eq_of_sq_eq_of_cube_eq ha_sq ha_cube)
  have hz' : TauCeti.NodeAlgebra.branchMap ℤ z = a := hz
  exact ⟨z, TauCeti.NodeAlgebra.branchMap_injective ℤ (by rw [map_pow, hz', ha₂]),
    TauCeti.NodeAlgebra.branchMap_injective ℤ (by rw [map_pow, hz', ha₃])⟩

/-- The split nodal ring $\mathbb{Z}[X, Y] / (X Y)$ (`TauCeti.NodeAlgebra ℤ 0`) is not root-closed
in its branch normalization $\mathbb{Z}[X] \times \mathbb{Z}[X]$. -/
theorem not_isRootClosedIn_nodeAlgebra_int :
    let _ : Algebra (TauCeti.NodeAlgebra ℤ 0) (ℤ[X] × ℤ[X]) :=
      (TauCeti.NodeAlgebra.branchMap ℤ).toRingHom.toAlgebra
    ¬ IsRootClosedIn (TauCeti.NodeAlgebra ℤ 0) (ℤ[X] × ℤ[X]) := by
  dsimp only; rintro ⟨_, hpow⟩
  obtain ⟨z, hz⟩ := hpow (x := ((1 : ℤ[X]), (-1 : ℤ[X]))) two_pos
    ⟨1, by change TauCeti.NodeAlgebra.branchMap ℤ 1 = _; rw [map_one]; ext <;> simp⟩
  have hcoeff := (TauCeti.NodeAlgebra.mem_range_branchMap_iff ℤ _).mp ⟨z, hz⟩
  simp at hcoeff

/-- The $\mathbb{F}_2$-pinched nodal subalgebra is an integral domain. -/
theorem isDomain_pinchedNodalSubalgebra_zmod_two : IsDomain (pinchedNodalSubalgebra (ZMod 2)) :=
  inferInstance

private lemma zmod_two_pow_eq_self (z : ZMod 2) {n : ℕ} (hn : 0 < n) : z ^ n = z := by
  fin_cases z; exacts [zero_pow hn.ne', one_pow n]

/-- The $\mathbb{F}_2$-pinched nodal domain `pinchedNodalSubalgebra (ZMod 2)` is root-closed. -/
theorem isRootClosed_pinchedNodalSubalgebra_zmod_two :
    IsRootClosed (pinchedNodalSubalgebra (ZMod 2)) := by
  have : IsFractionRing (pinchedNodalSubalgebra (ZMod 2)) (FractionRing (ZMod 2)[X]) :=
    isFractionRing_pinchedNodalSubalgebra (ZMod 2)
  refine (isRootClosed_iff (FractionRing (ZMod 2)[X])).mpr fun {q n} hn hqn ↦ ?_
  obtain ⟨f, hf, hpow⟩ := exists_poly_of_pow_mem_pinchedNodal hn hqn
  rw [zmod_two_pow_eq_self _ hn, zmod_two_pow_eq_self _ hn] at hpow
  exact ⟨⟨f, mem_pinchedNodalSubalgebra_iff.mpr hpow⟩, hf⟩

/-- The $\mathbb{F}_2$-pinched nodal domain `pinchedNodalSubalgebra (ZMod 2)` is not integrally
closed. -/
theorem not_isIntegrallyClosed_pinchedNodalSubalgebra_zmod_two :
    ¬ IsIntegrallyClosed (pinchedNodalSubalgebra (ZMod 2)) := by
  let R := pinchedNodalSubalgebra (ZMod 2); let K := FractionRing (ZMod 2)[X]
  have : IsFractionRing R K := isFractionRing_pinchedNodalSubalgebra (ZMod 2)
  rw [isIntegrallyClosed_iff K]; intro hic
  let u : R := ⟨X ^ 2 + X, by
    rw [mem_pinchedNodalSubalgebra_iff]
    simp only [eval_add, eval_pow, eval_X, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, one_pow]; decide⟩
  let q : K := algebraMap (ZMod 2)[X] K X
  have hq_int : IsIntegral R q := by
    refine ⟨X ^ 2 + (X - C u), monic_X_pow_add (by compute_degree!), ?_⟩
    simp only [eval₂_add, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C]
    change (algebraMap (ZMod 2)[X] K X) ^ 2 +
      (algebraMap (ZMod 2)[X] K X - algebraMap (ZMod 2)[X] K (X ^ 2 + X)) = 0
    rw [map_add, map_pow]; ring
  obtain ⟨g, hg⟩ := hic hq_int
  have hgX : g.val = X := IsFractionRing.injective (ZMod 2)[X] K hg
  have heval : (X : (ZMod 2)[X]).eval 0 = (X : (ZMod 2)[X]).eval 1 :=
    mem_pinchedNodalSubalgebra_iff.mp (hgX ▸ g.property)
  simp at heval

end
