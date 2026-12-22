module

public import PaperLib.GroupTheory.Semigroup.ReesMatrix
public import PaperLib.GroupTheory.Semigroup.Stability

/-!
# Bi-Ideals, One-Sided Ideals, Minimal Ideals, Kernels, and Completely Simple Semigroups

This module develops bi-ideals and one-sided ideals of arbitrary semigroups:

1. **Local right identities (`Semigroup.HasLocalRightIdentity`)**: elements $a \in a S$, their
   existence in monoids, regular semigroups, and right simple semigroups, and inheritance of
   $\le_{\mathcal{R}}$ and $\mathcal{R}$ along bi-ideals
   (`Semigroup.BiIdeal.greenRLE_iff_of_hasLocalRightIdentity`).
2. **One-sided ideals and bi-ideals (`Semigroup.LeftIdeal`, `Semigroup.RightIdeal`,
   `Semigroup.BiIdeal`, `Semigroup.IsBiIdealSet`)**: sets satisfying $B S^1 B \subseteq B$,
   bundled ideal structures extending `Subsemigroup`, generated ideals (`LeftIdeal.span`,
   `RightIdeal.span`, `BiIdeal.span` $= X \cup X S^1 X$), and $\mathcal{R}$-class containment
   inside right ideals.
3. **Minimal ideals and Clifford's 1948 structure theorems**: minimal right, left, and two-sided
   ideals (`Semigroup.IsMinimalRightIdealSet`, `Semigroup.IsMinimalLeftIdealSet`,
   `Semigroup.IsMinimalTwoSidedIdeal`), the kernel $K(S)$ (`Semigroup.IsKernel`) and its
   uniqueness, Clifford's theorems that minimal two-sided ideals are simple and minimal
   right/left ideals are right/left simple, realization of $K(S)$ as the union of all minimal
   right (or left) ideals, equivalence of `Semigroup.IsCompletelySimple` with simplicity plus
   existence of minimal right and left ideals, and regularity of completely simple semigroups.
4. **`[Nontrivial]` witnesses**: nontrivial separation between bi-ideals and one-sided ideals on
   `ReesMatrix Unit (Fin 2) (Fin 2) (fun _ _ ↦ ())`.

## Main declarations

- `Semigroup.HasLocalRightIdentity`, `Semigroup.IsBiIdealSet`, `Semigroup.LeftIdeal`,
  `Semigroup.RightIdeal`, `Semigroup.BiIdeal`, `Semigroup.biIdealGen`, `Semigroup.BiIdeal.span`.
- `Semigroup.BiIdeal.greenRLE_iff_of_hasLocalRightIdentity`,
  `Semigroup.IsRightIdealSet.greenRClass_subset`.
- `Semigroup.IsMinimalRightIdealSet`, `Semigroup.IsMinimalLeftIdealSet`,
  `Semigroup.IsMinimalTwoSidedIdeal`, `Semigroup.IsKernel`,
  `Semigroup.IsMinimalTwoSidedIdeal.isSimple`, `Semigroup.IsMinimalRightIdealSet.isRightSimple`,
  `Semigroup.IsMinimalLeftIdealSet.isLeftSimple`,
  `Semigroup.sUnion_minimalRightIdeals_isMinimalTwoSidedIdeal`,
  `Semigroup.isCompletelySimple_iff_isSimple_and_exists_minimal_ideals`,
  `Semigroup.IsCompletelySimple.isRegular`.

## References

* Craig Miller, *The $\mathcal{R}$-height of semigroups and their bi-ideals*, arXiv:2204.03377
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Semigroup

/-! ### 1. Local Right Identities -/

section LocalRightIdentity

variable {S : Type*} [Semigroup S]

/-- An element $a \in S$ has a *local right identity* in $S$ if $a \in a S$ (there exists $b \in S$
with $a b = a$). -/
def HasLocalRightIdentity (a : S) : Prop := ∃ b : S, a * b = a

/-- Definitional unfolding of `Semigroup.HasLocalRightIdentity`. -/
lemma hasLocalRightIdentity_def (a : S) :
    HasLocalRightIdentity a = ∃ b : S, a * b = a := rfl

/-- Characterization of `Semigroup.HasLocalRightIdentity`. -/
@[simp, grind =] theorem hasLocalRightIdentity_iff {a : S} :
    HasLocalRightIdentity a ↔ ∃ b : S, a * b = a := Iff.rfl

/-- Every element of a monoid has a local right identity. -/
theorem hasLocalRightIdentity_of_monoid {M : Type*} [Monoid M] (a : M) :
    HasLocalRightIdentity a := ⟨1, mul_one a⟩

/-- In a regular semigroup, every element has a local right identity. -/
theorem IsRegular.hasLocalRightIdentity (hS : IsRegular S) (a : S) :
    HasLocalRightIdentity a :=
  let ⟨x, hx⟩ := hS a
  ⟨x * a, by rw [← mul_assoc, hx.eq]⟩

/-- In a right simple semigroup, every element has a local right identity. -/
theorem IsRightSimple.hasLocalRightIdentity (hS : IsRightSimple S) (a : S) :
    HasLocalRightIdentity a :=
  isRightSimple_iff_forall_exists_mul.mp hS a a

end LocalRightIdentity

/-! ### 2. Bi-Ideals and Bundled Ideal Types -/

section IdealPredicates

variable {S : Type*} [Semigroup S]

/-- A subset $B \subseteq S$ is a *bi-ideal* of $S$ if $B S^1 B \subseteq B$, i.e., $B$ is a
subsemigroup satisfying $b_1 s b_2 \in B$ for all $b_1, b_2 \in B$ and $s \in S$. -/
def IsBiIdealSet (B : Set S) : Prop :=
  (∀ b₁ b₂ : S, b₁ ∈ B → b₂ ∈ B → b₁ * b₂ ∈ B) ∧
    ∀ b₁ s b₂ : S, b₁ ∈ B → b₂ ∈ B → b₁ * s * b₂ ∈ B

/-- Definitional unfolding of `Semigroup.IsBiIdealSet`. -/
lemma isBiIdealSet_def (B : Set S) :
    IsBiIdealSet B =
      ((∀ b₁ b₂ : S, b₁ ∈ B → b₂ ∈ B → b₁ * b₂ ∈ B) ∧
        ∀ b₁ s b₂ : S, b₁ ∈ B → b₂ ∈ B → b₁ * s * b₂ ∈ B) := rfl

/-- Characterization of `Semigroup.IsBiIdealSet`. -/
@[simp, grind =] theorem isBiIdealSet_iff {B : Set S} :
    IsBiIdealSet B ↔
      (∀ b₁ b₂ : S, b₁ ∈ B → b₂ ∈ B → b₁ * b₂ ∈ B) ∧
        ∀ b₁ s b₂ : S, b₁ ∈ B → b₂ ∈ B → b₁ * s * b₂ ∈ B := Iff.rfl

/-- `WithOne` characterization of bi-ideals: $b_1 u b_2 \in B$ for all $b_1, b_2 \in B$ and
$u \in S^1$. -/
theorem isBiIdealSet_iff_withOne {B : Set S} :
    IsBiIdealSet B ↔
      ∀ b₁ ∈ B, ∀ u : WithOne S, ∀ b₂ ∈ B,
        ∃ c ∈ B, (b₁ : WithOne S) * u * b₂ = (c : WithOne S) := by
  refine ⟨fun h b₁ hb₁ u b₂ hb₂ ↦ ?_, fun h ↦ ⟨fun b₁ b₂ hb₁ hb₂ ↦ ?_, fun b₁ s b₂ hb₁ hb₂ ↦ ?_⟩⟩
  · cases u with
    | one => exact ⟨b₁ * b₂, h.1 b₁ b₂ hb₁ hb₂, by rw [mul_one, WithOne.coe_mul]⟩
    | coe s => exact ⟨b₁ * s * b₂, h.2 b₁ s b₂ hb₁ hb₂, by rw [WithOne.coe_mul, WithOne.coe_mul]⟩
  · obtain ⟨c, hc, hEq⟩ := h b₁ hb₁ 1 b₂ hb₂
    rw [mul_one, ← WithOne.coe_mul, WithOne.coe_inj] at hEq
    exact hEq ▸ hc
  · obtain ⟨c, hc, hEq⟩ := h b₁ hb₁ s b₂ hb₂
    rw [← WithOne.coe_mul, ← WithOne.coe_mul, WithOne.coe_inj] at hEq
    exact hEq ▸ hc

theorem IsBiIdealSet.mul_mem {B : Set S} (hB : IsBiIdealSet B) {b₁ b₂ : S}
    (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) : b₁ * b₂ ∈ B := hB.1 b₁ b₂ hb₁ hb₂

theorem IsBiIdealSet.mul_mul_mem {B : Set S} (hB : IsBiIdealSet B) {b₁ b₂ : S} (s : S)
    (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) : b₁ * s * b₂ ∈ B := hB.2 b₁ s b₂ hb₁ hb₂

/-- Every left ideal is a bi-ideal. -/
theorem IsLeftIdealSet.isBiIdealSet {L : Set S} (hL : IsLeftIdealSet L) : IsBiIdealSet L :=
  ⟨fun b₁ _ _ hb₂ ↦ hL b₁ _ hb₂, fun b₁ s _ _ hb₂ ↦ hL (b₁ * s) _ hb₂⟩

/-- Every right ideal is a bi-ideal. -/
theorem IsRightIdealSet.isBiIdealSet {R : Set S} (hR : IsRightIdealSet R) : IsBiIdealSet R :=
  ⟨fun _ b₂ hb₁ _ ↦ hR _ b₂ hb₁, fun _ s b₂ hb₁ _ ↦ hR _ b₂ (hR _ s hb₁)⟩

/-- Every two-sided ideal is a bi-ideal. -/
theorem IsTwoSidedIdeal.isBiIdealSet {I : Set S} (hI : IsTwoSidedIdeal I) : IsBiIdealSet I :=
  ((isTwoSidedIdeal_iff_isLeftIdealSet_and_isRightIdealSet.mp hI).1).isBiIdealSet

theorem isBiIdealSet_univ : IsBiIdealSet (Set.univ : Set S) :=
  ⟨fun _ _ _ _ ↦ trivial, fun _ _ _ _ _ ↦ trivial⟩

theorem isBiIdealSet_empty : IsBiIdealSet (∅ : Set S) :=
  ⟨fun _ _ h _ ↦ False.elim h, fun _ _ _ h _ ↦ False.elim h⟩

theorem IsBiIdealSet.inter {B₁ B₂ : Set S} (h₁ : IsBiIdealSet B₁) (h₂ : IsBiIdealSet B₂) :
    IsBiIdealSet (B₁ ∩ B₂) :=
  ⟨fun _ _ ha hb ↦ ⟨h₁.mul_mem ha.1 hb.1, h₂.mul_mem ha.2 hb.2⟩,
    fun _ s _ ha hb ↦ ⟨h₁.mul_mul_mem s ha.1 hb.1, h₂.mul_mul_mem s ha.2 hb.2⟩⟩

theorem isBiIdealSet_sInter {𝒞 : Set (Set S)} (h : ∀ B ∈ 𝒞, IsBiIdealSet B) :
    IsBiIdealSet (⋂₀ 𝒞) :=
  ⟨fun _ _ ha hb B hB ↦ (h B hB).mul_mem (ha B hB) (hb B hB),
    fun _ s _ ha hb B hB ↦ (h B hB).mul_mul_mem s (ha B hB) (hb B hB)⟩

/-- Every $\mathcal{R}$-class intersecting a right ideal $A \subseteq S$ is contained in $A$. -/
theorem IsRightIdealSet.greenRClass_subset {A : Set S} (hA : IsRightIdealSet A)
    {a : S} (ha : a ∈ A) : greenRClass a ⊆ A := fun x hx ↦ by
  obtain ⟨u, hu⟩ := (mem_greenRClass_iff.mp hx).1
  cases u with
  | one => rw [mul_one, WithOne.coe_inj] at hu; exact hu ▸ ha
  | coe s => rw [← WithOne.coe_mul, WithOne.coe_inj] at hu; exact hu ▸ hA a s ha

/-- Any two elements of a nonempty right ideal `A` have a common right-contained product iff they
witness `IsRightIdealSet` intersection. -/
theorem IsRightIdealSet.isTwoSidedIdeal_sInter_nonempty {I R : Set S}
    (hI : IsTwoSidedIdeal I) (hR : IsRightIdealSet R) (hIne : I.Nonempty) (hRne : R.Nonempty) :
    (R ∩ I).Nonempty :=
  let ⟨r, hr⟩ := hRne
  let ⟨x, hx⟩ := hIne
  ⟨r * x, hR r x hr, hI.mul_left r hx⟩

end IdealPredicates

/-- A bundled *left ideal* of a semigroup $S$: a subsemigroup closed under left multiplication by
arbitrary elements of $S$. -/
structure LeftIdeal (S : Type*) [Semigroup S] extends Subsemigroup S where
  /-- Left ideal absorption: $x \in L \implies s x \in L$ for all $s \in S$. -/
  mul_left_mem' : ∀ (s : S) ⦃x : S⦄, x ∈ carrier → s * x ∈ carrier

namespace LeftIdeal

variable {S : Type*} [Semigroup S]

/-- Constructs a bundled `Semigroup.LeftIdeal S` from a set satisfying `IsLeftIdealSet`. -/
def ofSet (L : Set S) (hL : IsLeftIdealSet L) : LeftIdeal S where
  carrier := L
  mul_mem' {a b} _ hb := hL a b hb
  mul_left_mem' s {_} hx := hL s _ hx

instance instSetLike : SetLike (LeftIdeal S) S where
  coe L := L.carrier
  coe_injective L₁ L₂ h := by cases L₁; cases L₂; congr; exact SetLike.coe_injective h

instance instPartialOrder : PartialOrder (LeftIdeal S) := .ofSetLike (LeftIdeal S)

instance instMulMemClass : MulMemClass (LeftIdeal S) S where
  mul_mem {L _ _} ha hb := L.mul_mem' ha hb

@[ext] theorem ext {L₁ L₂ : LeftIdeal S} (h : ∀ x : S, x ∈ L₁ ↔ x ∈ L₂) : L₁ = L₂ :=
  SetLike.ext h

theorem mem_carrier {L : LeftIdeal S} {x : S} : x ∈ L.carrier ↔ x ∈ L := Iff.rfl

@[simp, grind =] theorem mem_toSubsemigroup {L : LeftIdeal S} {x : S} :
    x ∈ L.toSubsemigroup ↔ x ∈ L := Iff.rfl

@[simp] theorem coe_toSubsemigroup (L : LeftIdeal S) : (L.toSubsemigroup : Set S) = L := rfl

@[simp, norm_cast] theorem coe_ofSet (L : Set S) (hL : IsLeftIdealSet L) :
    (ofSet L hL : Set S) = L := rfl

@[simp, grind =] theorem mem_ofSet (L : Set S) (hL : IsLeftIdealSet L) {x : S} :
    x ∈ ofSet L hL ↔ x ∈ L := Iff.rfl

/-- Left ideal absorption for a bundled `LeftIdeal`. -/
theorem mul_left_mem (L : LeftIdeal S) (s : S) {x : S} (hx : x ∈ L) : s * x ∈ L :=
  L.mul_left_mem' s hx

/-- The underlying set of a bundled `LeftIdeal` satisfies `Semigroup.IsLeftIdealSet`. -/
theorem isLeftIdealSet (L : LeftIdeal S) : IsLeftIdealSet (L : Set S) :=
  fun s _ hx ↦ L.mul_left_mem s hx

/-- The principal left ideal $S^1 a$ generated by $a \in S$. -/
def principal (a : S) : LeftIdeal S :=
  ofSet (leftPrincipalIdeal a) fun s x hx ↦
    mem_leftPrincipalIdeal_iff.mpr
      ((greenLLE_mul_left s x).trans (mem_leftPrincipalIdeal_iff.mp hx))

@[simp, grind =] theorem mem_principal_iff {a x : S} : x ∈ principal a ↔ GreenLLE x a := Iff.rfl

end LeftIdeal

/-- A bundled *right ideal* of a semigroup $S$: a subsemigroup closed under right multiplication by
arbitrary elements of $S$. -/
structure RightIdeal (S : Type*) [Semigroup S] extends Subsemigroup S where
  /-- Right ideal absorption: $x \in R \implies x s \in R$ for all $s \in S$. -/
  mul_right_mem' : ∀ ⦃x : S⦄ (s : S), x ∈ carrier → x * s ∈ carrier

namespace RightIdeal

variable {S : Type*} [Semigroup S]

/-- Constructs a bundled `Semigroup.RightIdeal S` from a set satisfying `IsRightIdealSet`. -/
def ofSet (R : Set S) (hR : IsRightIdealSet R) : RightIdeal S where
  carrier := R
  mul_mem' {a b} ha _ := hR a b ha
  mul_right_mem' {_} s hx := hR _ s hx

instance instSetLike : SetLike (RightIdeal S) S where
  coe R := R.carrier
  coe_injective R₁ R₂ h := by cases R₁; cases R₂; congr; exact SetLike.coe_injective h

instance instPartialOrder : PartialOrder (RightIdeal S) := .ofSetLike (RightIdeal S)

instance instMulMemClass : MulMemClass (RightIdeal S) S where
  mul_mem {R _ _} ha hb := R.mul_mem' ha hb

@[ext] theorem ext {R₁ R₂ : RightIdeal S} (h : ∀ x : S, x ∈ R₁ ↔ x ∈ R₂) : R₁ = R₂ :=
  SetLike.ext h

theorem mem_carrier {R : RightIdeal S} {x : S} : x ∈ R.carrier ↔ x ∈ R := Iff.rfl

@[simp, grind =] theorem mem_toSubsemigroup {R : RightIdeal S} {x : S} :
    x ∈ R.toSubsemigroup ↔ x ∈ R := Iff.rfl

@[simp] theorem coe_toSubsemigroup (R : RightIdeal S) : (R.toSubsemigroup : Set S) = R := rfl

@[simp, norm_cast] theorem coe_ofSet (R : Set S) (hR : IsRightIdealSet R) :
    (ofSet R hR : Set S) = R := rfl

@[simp, grind =] theorem mem_ofSet (R : Set S) (hR : IsRightIdealSet R) {x : S} :
    x ∈ ofSet R hR ↔ x ∈ R := Iff.rfl

/-- Right ideal absorption for a bundled `RightIdeal`. -/
theorem mul_right_mem (R : RightIdeal S) {x : S} (hx : x ∈ R) (s : S) : x * s ∈ R :=
  R.mul_right_mem' s hx

/-- The underlying set of a bundled `RightIdeal` satisfies `Semigroup.IsRightIdealSet`. -/
theorem isRightIdealSet (R : RightIdeal S) : IsRightIdealSet (R : Set S) :=
  fun _ s hx ↦ R.mul_right_mem hx s

/-- The principal right ideal $a S^1$ generated by $a \in S$. -/
def principal (a : S) : RightIdeal S :=
  ofSet (rightPrincipalIdeal a) fun x s hx ↦
    mem_rightPrincipalIdeal_iff.mpr
      ((greenRLE_mul_right x s).trans (mem_rightPrincipalIdeal_iff.mp hx))

@[simp, grind =] theorem mem_principal_iff {a x : S} : x ∈ principal a ↔ GreenRLE x a := Iff.rfl

end RightIdeal

/-- A bundled *bi-ideal* of a semigroup $S$: a subsemigroup satisfying $B S^1 B \subseteq B$. -/
structure BiIdeal (S : Type*) [Semigroup S] extends Subsemigroup S where
  /-- Bi-ideal absorption: $a, b \in B,\, s \in S \implies a s b \in B$. -/
  mul_mul_mem' : ∀ ⦃a : S⦄ (s : S) ⦃b : S⦄, a ∈ carrier → b ∈ carrier → a * s * b ∈ carrier

namespace BiIdeal

variable {S : Type*} [Semigroup S]

/-- Constructs a bundled `Semigroup.BiIdeal S` from a set satisfying `IsBiIdealSet`. -/
def ofSet (B : Set S) (hB : IsBiIdealSet B) : BiIdeal S where
  carrier := B
  mul_mem' {_ _} ha hb := hB.mul_mem ha hb
  mul_mul_mem' {_} s {_} ha hb := hB.mul_mul_mem s ha hb

instance instSetLike : SetLike (BiIdeal S) S where
  coe B := B.carrier
  coe_injective B₁ B₂ h := by cases B₁; cases B₂; congr; exact SetLike.coe_injective h

instance instPartialOrder : PartialOrder (BiIdeal S) := .ofSetLike (BiIdeal S)

instance instMulMemClass : MulMemClass (BiIdeal S) S where
  mul_mem {B _ _} ha hb := B.mul_mem' ha hb

@[ext] theorem ext {B₁ B₂ : BiIdeal S} (h : ∀ x : S, x ∈ B₁ ↔ x ∈ B₂) : B₁ = B₂ :=
  SetLike.ext h

theorem mem_carrier {B : BiIdeal S} {x : S} : x ∈ B.carrier ↔ x ∈ B := Iff.rfl

@[simp, grind =] theorem mem_toSubsemigroup {B : BiIdeal S} {x : S} :
    x ∈ B.toSubsemigroup ↔ x ∈ B := Iff.rfl

@[simp] theorem coe_toSubsemigroup (B : BiIdeal S) : (B.toSubsemigroup : Set S) = B := rfl

@[simp, norm_cast] theorem coe_ofSet (B : Set S) (hB : IsBiIdealSet B) :
    (ofSet B hB : Set S) = B := rfl

@[simp, grind =] theorem mem_ofSet (B : Set S) (hB : IsBiIdealSet B) {x : S} :
    x ∈ ofSet B hB ↔ x ∈ B := Iff.rfl

/-- Bi-ideal absorption for a bundled `BiIdeal`. -/
theorem mul_mul_mem (B : BiIdeal S) {a : S} (s : S) {b : S} (ha : a ∈ B) (hb : b ∈ B) :
    a * s * b ∈ B := B.mul_mul_mem' s ha hb

/-- The underlying set of a bundled `BiIdeal` satisfies `Semigroup.IsBiIdealSet`. -/
theorem isBiIdealSet (B : BiIdeal S) : IsBiIdealSet (B : Set S) :=
  ⟨fun _ _ ha hb ↦ B.mul_mem' ha hb, fun _ s _ ha hb ↦ B.mul_mul_mem s ha hb⟩

/-- Every bi-ideal absorbs products `b₁ * u * b₂` with `u : WithOne S`. -/
theorem mul_withOne_mul_mem (B : BiIdeal S) {b₁ b₂ : S} (hb₁ : b₁ ∈ B) (u : WithOne S)
    (hb₂ : b₂ ∈ B) : ∃ c ∈ B, (b₁ : WithOne S) * u * b₂ = (c : WithOne S) :=
  (isBiIdealSet_iff_withOne.mp B.isBiIdealSet) b₁ hb₁ u b₂ hb₂

end BiIdeal

section IdealConversions

variable {S : Type*} [Semigroup S]

/-- View a bundled `LeftIdeal S` as a `BiIdeal S`. -/
def LeftIdeal.toBiIdeal (L : LeftIdeal S) : BiIdeal S :=
  BiIdeal.ofSet (L : Set S) L.isLeftIdealSet.isBiIdealSet

@[simp, grind =] theorem LeftIdeal.coe_toBiIdeal (L : LeftIdeal S) :
    (L.toBiIdeal : Set S) = L := rfl

@[simp, grind =] theorem LeftIdeal.mem_toBiIdeal {L : LeftIdeal S} {x : S} :
    x ∈ L.toBiIdeal ↔ x ∈ L := Iff.rfl

/-- View a bundled `RightIdeal S` as a `BiIdeal S`. -/
def RightIdeal.toBiIdeal (R : RightIdeal S) : BiIdeal S :=
  BiIdeal.ofSet (R : Set S) R.isRightIdealSet.isBiIdealSet

@[simp, grind =] theorem RightIdeal.coe_toBiIdeal (R : RightIdeal S) :
    (R.toBiIdeal : Set S) = R := rfl

@[simp, grind =] theorem RightIdeal.mem_toBiIdeal {R : RightIdeal S} {x : S} :
    x ∈ R.toBiIdeal ↔ x ∈ R := Iff.rfl

/-- View a bundled `TwoSidedIdeal S` as a `LeftIdeal S`. -/
def TwoSidedIdeal.toLeftIdeal (I : TwoSidedIdeal S) : LeftIdeal S :=
  LeftIdeal.ofSet (I : Set S) (isTwoSidedIdeal_iff_isLeftIdealSet_and_isRightIdealSet.mp
    I.isTwoSidedIdeal).1

@[simp, grind =] theorem TwoSidedIdeal.coe_toLeftIdeal (I : TwoSidedIdeal S) :
    (I.toLeftIdeal : Set S) = I := rfl

@[simp, grind =] theorem TwoSidedIdeal.mem_toLeftIdeal {I : TwoSidedIdeal S} {x : S} :
    x ∈ I.toLeftIdeal ↔ x ∈ I := Iff.rfl

/-- View a bundled `TwoSidedIdeal S` as a `RightIdeal S`. -/
def TwoSidedIdeal.toRightIdeal (I : TwoSidedIdeal S) : RightIdeal S :=
  RightIdeal.ofSet (I : Set S) (isTwoSidedIdeal_iff_isLeftIdealSet_and_isRightIdealSet.mp
    I.isTwoSidedIdeal).2

@[simp, grind =] theorem TwoSidedIdeal.coe_toRightIdeal (I : TwoSidedIdeal S) :
    (I.toRightIdeal : Set S) = I := rfl

@[simp, grind =] theorem TwoSidedIdeal.mem_toRightIdeal {I : TwoSidedIdeal S} {x : S} :
    x ∈ I.toRightIdeal ↔ x ∈ I := Iff.rfl

/-- View a bundled `TwoSidedIdeal S` as a `BiIdeal S`. -/
def TwoSidedIdeal.toBiIdeal (I : TwoSidedIdeal S) : BiIdeal S := I.toRightIdeal.toBiIdeal

@[simp, grind =] theorem TwoSidedIdeal.coe_toBiIdeal (I : TwoSidedIdeal S) :
    (I.toBiIdeal : Set S) = I := rfl

@[simp, grind =] theorem TwoSidedIdeal.mem_toBiIdeal {I : TwoSidedIdeal S} {x : S} :
    x ∈ I.toBiIdeal ↔ x ∈ I := Iff.rfl

/-- Principal two-sided ideal $S^1 a S^1$ as a bundled `TwoSidedIdeal S`. -/
def TwoSidedIdeal.principal (a : S) : TwoSidedIdeal S :=
  TwoSidedIdeal.ofSet (twoSidedPrincipalIdeal a) (isTwoSidedIdeal_twoSidedPrincipalIdeal a)

@[simp, grind =] theorem TwoSidedIdeal.mem_principal_iff {a x : S} :
    x ∈ TwoSidedIdeal.principal a ↔ GreenJLE x a := Iff.rfl

end IdealConversions

/-- The whole semigroup `Set.univ` as a `TwoSidedIdeal S`. -/
def TwoSidedIdeal.top (S : Type*) [Semigroup S] : TwoSidedIdeal S :=
  TwoSidedIdeal.ofSet Set.univ isTwoSidedIdeal_univ

@[simp] theorem TwoSidedIdeal.mem_top {S : Type*} [Semigroup S] (x : S) :
    x ∈ TwoSidedIdeal.top S := trivial

/-! ### 3. Generated Ideals (`S¹ X`, `X S¹`, `X ∪ X S¹ X`) -/

section IdealGeneration

variable {S : Type*} [Semigroup S]

/-- The left ideal $S^1 X$ generated by a subset $X \subseteq S$. -/
def leftIdealGen (X : Set S) : Set S :=
  {z : S | ∃ x ∈ X, ∃ u : WithOne S, u * (x : WithOne S) = (z : WithOne S)}

lemma leftIdealGen_def (X : Set S) :
    leftIdealGen X = {z : S | ∃ x ∈ X, ∃ u : WithOne S, u * (x : WithOne S) = (z : WithOne S)} :=
  rfl

@[simp, grind =] theorem mem_leftIdealGen_iff {X : Set S} {z : S} :
    z ∈ leftIdealGen X ↔ ∃ x ∈ X, ∃ u : WithOne S, u * (x : WithOne S) = (z : WithOne S) := Iff.rfl

theorem mem_leftIdealGen_iff_greenLLE {X : Set S} {z : S} :
    z ∈ leftIdealGen X ↔ ∃ x ∈ X, GreenLLE z x :=
  ⟨fun ⟨x, hx, u, hu⟩ ↦ ⟨x, hx, u, hu⟩, fun ⟨x, hx, u, hu⟩ ↦ ⟨x, hx, u, hu⟩⟩

theorem subset_leftIdealGen (X : Set S) : X ⊆ leftIdealGen X :=
  fun x hx ↦ ⟨x, hx, 1, one_mul _⟩

theorem isLeftIdealSet_leftIdealGen (X : Set S) : IsLeftIdealSet (leftIdealGen X) := by
  rintro s z ⟨x, hx, u, hu⟩
  exact ⟨x, hx, (s : WithOne S) * u, by rw [mul_assoc, hu, WithOne.coe_mul]⟩

theorem leftIdealGen_subset_of_isLeftIdealSet {X L : Set S} (hL : IsLeftIdealSet L)
    (hXL : X ⊆ L) : leftIdealGen X ⊆ L := by
  rintro z ⟨x, hx, u, hu⟩
  cases u with
  | one => rw [one_mul, WithOne.coe_inj] at hu; exact hu ▸ hXL hx
  | coe s => rw [← WithOne.coe_mul, WithOne.coe_inj] at hu; exact hu ▸ hL s x (hXL hx)

/-- Bundled smallest `LeftIdeal S` containing $X \subseteq S$. -/
def LeftIdeal.span (X : Set S) : LeftIdeal S :=
  LeftIdeal.ofSet (leftIdealGen X) (isLeftIdealSet_leftIdealGen X)

@[simp, grind =] theorem LeftIdeal.mem_span_iff {X : Set S} {z : S} :
    z ∈ LeftIdeal.span X ↔ ∃ x ∈ X, GreenLLE z x := mem_leftIdealGen_iff_greenLLE

theorem LeftIdeal.subset_span (X : Set S) : X ⊆ LeftIdeal.span X := subset_leftIdealGen X

theorem LeftIdeal.span_le {X : Set S} {L : LeftIdeal S} :
    LeftIdeal.span X ≤ L ↔ X ⊆ L :=
  ⟨fun h ↦ (LeftIdeal.subset_span X).trans h,
    fun h ↦ leftIdealGen_subset_of_isLeftIdealSet L.isLeftIdealSet h⟩

@[simp] theorem LeftIdeal.span_singleton (a : S) :
    LeftIdeal.span {a} = LeftIdeal.principal a := by
  ext z; simp only [LeftIdeal.mem_span_iff, Set.mem_singleton_iff, exists_eq_left,
    LeftIdeal.mem_principal_iff]

/-- The right ideal $X S^1$ generated by a subset $X \subseteq S$. -/
def rightIdealGen (X : Set S) : Set S :=
  {z : S | ∃ x ∈ X, ∃ u : WithOne S, (x : WithOne S) * u = (z : WithOne S)}

lemma rightIdealGen_def (X : Set S) :
    rightIdealGen X = {z : S | ∃ x ∈ X, ∃ u : WithOne S, (x : WithOne S) * u = (z : WithOne S)} :=
  rfl

@[simp, grind =] theorem mem_rightIdealGen_iff {X : Set S} {z : S} :
    z ∈ rightIdealGen X ↔ ∃ x ∈ X, ∃ u : WithOne S, (x : WithOne S) * u = (z : WithOne S) :=
  Iff.rfl

theorem mem_rightIdealGen_iff_greenRLE {X : Set S} {z : S} :
    z ∈ rightIdealGen X ↔ ∃ x ∈ X, GreenRLE z x :=
  ⟨fun ⟨x, hx, u, hu⟩ ↦ ⟨x, hx, u, hu⟩, fun ⟨x, hx, u, hu⟩ ↦ ⟨x, hx, u, hu⟩⟩

theorem subset_rightIdealGen (X : Set S) : X ⊆ rightIdealGen X :=
  fun x hx ↦ ⟨x, hx, 1, mul_one _⟩

theorem isRightIdealSet_rightIdealGen (X : Set S) : IsRightIdealSet (rightIdealGen X) := by
  rintro z s ⟨x, hx, u, hu⟩
  exact ⟨x, hx, u * (s : WithOne S), by rw [← mul_assoc, hu, WithOne.coe_mul]⟩

theorem rightIdealGen_subset_of_isRightIdealSet {X R : Set S} (hR : IsRightIdealSet R)
    (hXR : X ⊆ R) : rightIdealGen X ⊆ R := by
  rintro z ⟨x, hx, u, hu⟩
  cases u with
  | one => rw [mul_one, WithOne.coe_inj] at hu; exact hu ▸ hXR hx
  | coe s => rw [← WithOne.coe_mul, WithOne.coe_inj] at hu; exact hu ▸ hR x s (hXR hx)

/-- Bundled smallest `RightIdeal S` containing $X \subseteq S$. -/
def RightIdeal.span (X : Set S) : RightIdeal S :=
  RightIdeal.ofSet (rightIdealGen X) (isRightIdealSet_rightIdealGen X)

@[simp, grind =] theorem RightIdeal.mem_span_iff {X : Set S} {z : S} :
    z ∈ RightIdeal.span X ↔ ∃ x ∈ X, GreenRLE z x := mem_rightIdealGen_iff_greenRLE

theorem RightIdeal.subset_span (X : Set S) : X ⊆ RightIdeal.span X := subset_rightIdealGen X

theorem RightIdeal.span_le {X : Set S} {R : RightIdeal S} :
    RightIdeal.span X ≤ R ↔ X ⊆ R :=
  ⟨fun h ↦ (RightIdeal.subset_span X).trans h,
    fun h ↦ rightIdealGen_subset_of_isRightIdealSet R.isRightIdealSet h⟩

@[simp] theorem RightIdeal.span_singleton (a : S) :
    RightIdeal.span {a} = RightIdeal.principal a := by
  ext z; simp only [RightIdeal.mem_span_iff, Set.mem_singleton_iff, exists_eq_left,
    RightIdeal.mem_principal_iff]

/-- The bi-ideal $X \cup X S^1 X$ generated by a subset $X \subseteq S$. -/
def biIdealGen (X : Set S) : Set S :=
  X ∪ {z : S | ∃ x₁ ∈ X, ∃ u : WithOne S, ∃ x₂ ∈ X,
    (x₁ : WithOne S) * u * (x₂ : WithOne S) = (z : WithOne S)}

lemma biIdealGen_def (X : Set S) :
    biIdealGen X = X ∪ {z : S | ∃ x₁ ∈ X, ∃ u : WithOne S, ∃ x₂ ∈ X,
      (x₁ : WithOne S) * u * (x₂ : WithOne S) = (z : WithOne S)} := rfl

@[simp, grind =] theorem mem_biIdealGen_iff {X : Set S} {z : S} :
    z ∈ biIdealGen X ↔
      z ∈ X ∨ ∃ x₁ ∈ X, ∃ u : WithOne S, ∃ x₂ ∈ X,
        (x₁ : WithOne S) * u * (x₂ : WithOne S) = (z : WithOne S) := Iff.rfl

theorem subset_biIdealGen (X : Set S) : X ⊆ biIdealGen X := fun _ hx ↦ Or.inl hx

private lemma biIdealGen_mul_withOne_left {X : Set S} {b : S} (hb : b ∈ biIdealGen X) :
    ∃ x₁ ∈ X, ∃ u₁ : WithOne S, (x₁ : WithOne S) * u₁ = (b : WithOne S) := by
  rcases hb with hbX | ⟨x₁, hx₁, u, x₂, _, hu⟩
  · exact ⟨b, hbX, 1, mul_one _⟩
  · exact ⟨x₁, hx₁, u * (x₂ : WithOne S), by rw [← mul_assoc, hu]⟩

private lemma biIdealGen_mul_withOne_right {X : Set S} {b : S} (hb : b ∈ biIdealGen X) :
    ∃ x₂ ∈ X, ∃ u₂ : WithOne S, u₂ * (x₂ : WithOne S) = (b : WithOne S) := by
  rcases hb with hbX | ⟨x₁, _, u, x₂, hx₂, hu⟩
  · exact ⟨b, hbX, 1, one_mul _⟩
  · exact ⟨x₂, hx₂, (x₁ : WithOne S) * u, hu⟩

/-- For any subset $X \subseteq S$, $X \cup X S^1 X$ is a bi-ideal of $S$. -/
theorem isBiIdealSet_biIdealGen (X : Set S) : IsBiIdealSet (biIdealGen X) := by
  rw [isBiIdealSet_iff_withOne]
  intro b₁ hb₁ u b₂ hb₂
  obtain ⟨x₁, hx₁, u₁, hu₁⟩ := biIdealGen_mul_withOne_left hb₁
  obtain ⟨x₂, hx₂, u₂, hu₂⟩ := biIdealGen_mul_withOne_right hb₂
  refine ⟨b₁ * (WithOne.recOneCoe b₂ (fun s ↦ s * b₂) u), ?_, ?_⟩
  · cases u with
    | one =>
      refine Or.inr ⟨x₁, hx₁, u₁ * u₂, x₂, hx₂, ?_⟩
      change (x₁ : WithOne S) * (u₁ * u₂) * (x₂ : WithOne S) =
        ((b₁ * b₂ : S) : WithOne S)
      calc (x₁ : WithOne S) * (u₁ * u₂) * (x₂ : WithOne S)
          = ((x₁ : WithOne S) * u₁) * (u₂ * (x₂ : WithOne S)) := by simp only [mul_assoc]
        _ = (b₁ : WithOne S) * (b₂ : WithOne S) := by rw [hu₁, hu₂]
        _ = ((b₁ * b₂ : S) : WithOne S) := WithOne.coe_mul b₁ b₂
    | coe s =>
      refine Or.inr ⟨x₁, hx₁, u₁ * (s : WithOne S) * u₂, x₂, hx₂, ?_⟩
      change (x₁ : WithOne S) * (u₁ * (s : WithOne S) * u₂) * (x₂ : WithOne S) =
        ((b₁ * (s * b₂) : S) : WithOne S)
      calc (x₁ : WithOne S) * (u₁ * (s : WithOne S) * u₂) * (x₂ : WithOne S)
          = ((x₁ : WithOne S) * u₁) * ((s : WithOne S) * (u₂ * (x₂ : WithOne S))) := by
              simp only [mul_assoc]
        _ = (b₁ : WithOne S) * ((s : WithOne S) * (b₂ : WithOne S)) := by rw [hu₁, hu₂]
        _ = ((b₁ * (s * b₂) : S) : WithOne S) := by rw [WithOne.coe_mul, WithOne.coe_mul]
  · cases u with
    | one => simp only [mul_one, ← WithOne.coe_mul]; rfl
    | coe s => simp only [WithOne.coe_mul, mul_assoc]; rfl

theorem biIdealGen_subset_of_isBiIdealSet {X B : Set S} (hB : IsBiIdealSet B) (hXB : X ⊆ B) :
    biIdealGen X ⊆ B := by
  rintro z (hzX | ⟨x₁, hx₁, u, x₂, hx₂, hu⟩)
  · exact hXB hzX
  · obtain ⟨c, hc, hEq⟩ := (isBiIdealSet_iff_withOne.mp hB) x₁ (hXB hx₁) u x₂ (hXB hx₂)
    rw [WithOne.coe_inj.mp (hu.symm.trans hEq)]
    exact hc

/-- Bundled smallest `BiIdeal S` containing $X \subseteq S$, with carrier $X \cup X S^1 X$. -/
def BiIdeal.span (X : Set S) : BiIdeal S :=
  BiIdeal.ofSet (biIdealGen X) (isBiIdealSet_biIdealGen X)

@[simp, grind =] theorem BiIdeal.mem_span_iff {X : Set S} {z : S} :
    z ∈ BiIdeal.span X ↔ z ∈ X ∨ ∃ x₁ ∈ X, ∃ u : WithOne S, ∃ x₂ ∈ X,
      (x₁ : WithOne S) * u * (x₂ : WithOne S) = (z : WithOne S) := Iff.rfl

theorem BiIdeal.subset_span (X : Set S) : X ⊆ BiIdeal.span X := subset_biIdealGen X

theorem BiIdeal.span_le {X : Set S} {B : BiIdeal S} : BiIdeal.span X ≤ B ↔ X ⊆ B :=
  ⟨fun h ↦ (BiIdeal.subset_span X).trans h,
    fun h ↦ biIdealGen_subset_of_isBiIdealSet B.isBiIdealSet h⟩

end IdealGeneration

/-! ### 4. Inheritance of $\le_{\mathcal{R}}$ via Local Right Identities -/

section BiIdealLocalRightIdentity

variable {S : Type*} [Semigroup S]

/-- On a bi-ideal $B$ of $S$, two elements having local right identities in $B$ satisfy
$b \le_B c \iff b \le_S c$. -/
theorem BiIdeal.greenRLE_iff_of_hasLocalRightIdentity (B : BiIdeal S) {b c : B}
    (hb : HasLocalRightIdentity b) (hc : HasLocalRightIdentity c) :
    GreenRLE b c ↔ GreenRLE (b : S) (c : S) := by
  refine ⟨fun h ↦ h.map ({ toFun := Subtype.val, map_mul' := fun _ _ ↦ rfl } : B →ₙ* S),
    fun h ↦ ?_⟩
  obtain ⟨u, hu⟩ := hb
  obtain ⟨v, hv⟩ := hc
  have hu' : (b : S) * (u : S) = (b : S) := congrArg Subtype.val hu
  have hv' : (c : S) * (v : S) = (c : S) := congrArg Subtype.val hv
  obtain ⟨w, hw⟩ := greenRLE_iff.mp h
  have hsu : (c : S) * (WithOne.recOneCoe (u : S) (fun s ↦ s * (u : S)) w) = (b : S) := by
    cases w with
    | one =>
      have hbc : (c : S) = (b : S) := WithOne.coe_inj.mp ((mul_one _).symm.trans hw)
      change (c : S) * (u : S) = (b : S)
      rw [hbc]
      exact hu'
    | coe s =>
      have hcs : (c : S) * s = (b : S) := WithOne.coe_inj.mp ((WithOne.coe_mul _ _).trans hw)
      change (c : S) * (s * (u : S)) = (b : S)
      rw [← mul_assoc, hcs]
      exact hu'
  have hmem : WithOne.recOneCoe ((v : S) * (u : S)) (fun s ↦ (v : S) * s * (u : S)) w ∈ B := by
    cases w with
    | one => exact B.mul_mem' v.property u.property
    | coe s => exact B.mul_mul_mem s v.property u.property
  refine greenRLE_iff.mpr ⟨(⟨_, hmem⟩ : B), ?_⟩
  rw [← WithOne.coe_mul, WithOne.coe_inj]
  apply Subtype.ext
  change (c : S) * _ = (b : S)
  cases w with
  | one =>
    change (c : S) * ((v : S) * (u : S)) = (b : S)
    rw [← mul_assoc, hv']
    exact hsu
  | coe s =>
    change (c : S) * ((v : S) * s * (u : S)) = (b : S)
    calc (c : S) * ((v : S) * s * (u : S))
        = ((c : S) * (v : S)) * (s * (u : S)) := by simp only [mul_assoc]
      _ = (c : S) * (s * (u : S)) := by rw [hv']
      _ = (b : S) := hsu

/-- On a bi-ideal $B$ of $S$, two elements having local right identities in $B$ satisfy
$b \mathrel{\mathcal{R}}_B c \iff b \mathrel{\mathcal{R}}_S c$. -/
theorem BiIdeal.greenR_iff_of_hasLocalRightIdentity (B : BiIdeal S) {b c : B}
    (hb : HasLocalRightIdentity b) (hc : HasLocalRightIdentity c) :
    GreenR b c ↔ GreenR (b : S) (c : S) :=
  and_congr (B.greenRLE_iff_of_hasLocalRightIdentity hb hc)
    (B.greenRLE_iff_of_hasLocalRightIdentity hc hb)

/-- On a bi-ideal $B$ of $S$, two elements having local right identities in $B$ satisfy
$b <_B c \iff b <_S c$. -/
theorem BiIdeal.greenRLT_iff_of_hasLocalRightIdentity (B : BiIdeal S) {b c : B}
    (hb : HasLocalRightIdentity b) (hc : HasLocalRightIdentity c) :
    (GreenRLE b c ∧ ¬ GreenRLE c b) ↔ (GreenRLE (b : S) (c : S) ∧ ¬ GreenRLE (c : S) (b : S)) :=
  and_congr (B.greenRLE_iff_of_hasLocalRightIdentity hb hc)
    (not_congr (B.greenRLE_iff_of_hasLocalRightIdentity hc hb))

end BiIdealLocalRightIdentity

/-! ### 5. Minimal Ideals, Clifford's 1948 Theorems, Kernels, and Completely Simple Semigroups -/

section MinimalIdealsAndKernel

variable {S : Type*} [Semigroup S]

/-- A subset $A \subseteq S$ is a *minimal right ideal* if it is a nonempty right ideal containing
no strictly smaller nonempty right ideal. -/
def IsMinimalRightIdealSet (A : Set S) : Prop :=
  IsRightIdealSet A ∧ A.Nonempty ∧ ∀ R : Set S, IsRightIdealSet R → R.Nonempty → R ⊆ A → R = A

lemma isMinimalRightIdealSet_def (A : Set S) :
    IsMinimalRightIdealSet A =
      (IsRightIdealSet A ∧ A.Nonempty ∧
        ∀ R : Set S, IsRightIdealSet R → R.Nonempty → R ⊆ A → R = A) :=
  rfl

@[simp, grind =] theorem isMinimalRightIdealSet_iff {A : Set S} :
    IsMinimalRightIdealSet A ↔
      IsRightIdealSet A ∧ A.Nonempty ∧
        ∀ R : Set S, IsRightIdealSet R → R.Nonempty → R ⊆ A → R = A :=
  Iff.rfl

/-- A subset $A \subseteq S$ is a *minimal left ideal* if it is a nonempty left ideal containing
no strictly smaller nonempty left ideal. -/
def IsMinimalLeftIdealSet (A : Set S) : Prop :=
  IsLeftIdealSet A ∧ A.Nonempty ∧ ∀ L : Set S, IsLeftIdealSet L → L.Nonempty → L ⊆ A → L = A

lemma isMinimalLeftIdealSet_def (A : Set S) :
    IsMinimalLeftIdealSet A =
      (IsLeftIdealSet A ∧ A.Nonempty ∧
        ∀ L : Set S, IsLeftIdealSet L → L.Nonempty → L ⊆ A → L = A) :=
  rfl

@[simp, grind =] theorem isMinimalLeftIdealSet_iff {A : Set S} :
    IsMinimalLeftIdealSet A ↔
      IsLeftIdealSet A ∧ A.Nonempty ∧ ∀ L : Set S, IsLeftIdealSet L → L.Nonempty → L ⊆ A → L = A :=
  Iff.rfl

/-- A subset $K \subseteq S$ is a *minimal two-sided ideal* if it is a nonempty two-sided ideal
containing no strictly smaller nonempty two-sided ideal. -/
def IsMinimalTwoSidedIdeal (K : Set S) : Prop :=
  IsTwoSidedIdeal K ∧ K.Nonempty ∧ ∀ I : Set S, IsTwoSidedIdeal I → I.Nonempty → I ⊆ K → I = K

lemma isMinimalTwoSidedIdeal_def (K : Set S) :
    IsMinimalTwoSidedIdeal K =
      (IsTwoSidedIdeal K ∧ K.Nonempty ∧
        ∀ I : Set S, IsTwoSidedIdeal I → I.Nonempty → I ⊆ K → I = K) := rfl

@[simp, grind =] theorem isMinimalTwoSidedIdeal_iff {K : Set S} :
    IsMinimalTwoSidedIdeal K ↔
      IsTwoSidedIdeal K ∧ K.Nonempty ∧
        ∀ I : Set S, IsTwoSidedIdeal I → I.Nonempty → I ⊆ K → I = K :=
  Iff.rfl

end MinimalIdealsAndKernel

section KernelDef

/-- $K \subseteq S$ is the *kernel* of $S$ if it is the minimal (nonempty) two-sided ideal of
$S$. -/
def IsKernel (S : Type*) [Semigroup S] (K : Set S) : Prop := IsMinimalTwoSidedIdeal K

lemma isKernel_def {S : Type*} [Semigroup S] (K : Set S) :
    IsKernel S K = IsMinimalTwoSidedIdeal K := rfl

@[simp, grind =] theorem isKernel_iff {S : Type*} [Semigroup S] {K : Set S} :
    IsKernel S K ↔ IsMinimalTwoSidedIdeal K := Iff.rfl

end KernelDef

section MinimalIdealsAndKernel

variable {S : Type*} [Semigroup S]

/-- Any minimal two-sided ideal is contained in every nonempty two-sided ideal of $S$. -/
theorem IsMinimalTwoSidedIdeal.subset_of_isTwoSidedIdeal {K I : Set S}
    (hK : IsMinimalTwoSidedIdeal K) (hI : IsTwoSidedIdeal I) (hIne : I.Nonempty) : K ⊆ I := by
  obtain ⟨k, hk⟩ := hK.2.1
  obtain ⟨i, hi⟩ := hIne
  have hKIne : (K ∩ I).Nonempty := ⟨k * i, hK.1.mul_right hk i, hI.mul_left k hi⟩
  have hEq : K ∩ I = K := hK.2.2 (K ∩ I) (hK.1.inter hI) hKIne Set.inter_subset_left
  exact hEq ▸ Set.inter_subset_right

/-- A semigroup has at most one minimal two-sided ideal (the kernel $K(S)$). -/
theorem IsMinimalTwoSidedIdeal.unique {K₁ K₂ : Set S}
    (h₁ : IsMinimalTwoSidedIdeal K₁) (h₂ : IsMinimalTwoSidedIdeal K₂) : K₁ = K₂ :=
  Set.Subset.antisymm (h₁.subset_of_isTwoSidedIdeal h₂.1 h₂.2.1)
    (h₂.subset_of_isTwoSidedIdeal h₁.1 h₁.2.1)

/-- Uniqueness of the kernel of a semigroup $S$. -/
theorem IsKernel.unique {K₁ K₂ : Set S} (h₁ : IsKernel S K₁) (h₂ : IsKernel S K₂) : K₁ = K₂ :=
  IsMinimalTwoSidedIdeal.unique h₁ h₂

/-- **Clifford (1948), Theorem 1.1**: every minimal two-sided ideal of $S$, regarded as a semigroup,
is simple. -/
theorem IsMinimalTwoSidedIdeal.isSimple (K : TwoSidedIdeal S)
    (hK : IsMinimalTwoSidedIdeal (K : Set S)) : IsSimple K := by
  refine isSimple_iff_forall_exists_mul_mul.mpr fun a b ↦ ?_
  let Kak : Set S := {z : S | ∃ x ∈ K, ∃ y ∈ K, x * (a : S) * y = z}
  have hKak_id : IsTwoSidedIdeal Kak :=
    ⟨fun s _ ⟨x, hx, y, hy, hxy⟩ ↦ ⟨s * x, K.mul_left_mem s hx, y, hy, by
        simpa only [mul_assoc] using congrArg (s * ·) hxy⟩,
     fun _ s ⟨x, hx, y, hy, hxy⟩ ↦ ⟨x, hx, y * s, K.mul_right_mem hy s, by
        simpa only [mul_assoc] using congrArg (· * s) hxy⟩⟩
  have hKak_ne : Kak.Nonempty := ⟨a.val * a.val * a.val, a.val, a.property, a.val, a.property, rfl⟩
  have hKak_sub : Kak ⊆ K := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact K.mul_right_mem (K.mul_left_mem x a.property) y
  have hEq : Kak = K := hK.2.2 Kak hKak_id hKak_ne hKak_sub
  have hb : (b : S) ∈ Kak := hEq ▸ b.property
  obtain ⟨x, hx, y, hy, hxy⟩ := hb
  exact ⟨⟨x, hx⟩, ⟨y, hy⟩, Subtype.ext hxy⟩

/-- **Clifford (1948), Theorem 2.4**: every minimal right ideal of $S$, regarded as a semigroup,
is right simple. -/
theorem IsMinimalRightIdealSet.isRightSimple (R : RightIdeal S)
    (hR : IsMinimalRightIdealSet (R : Set S)) : IsRightSimple R := by
  refine isRightSimple_iff_forall_exists_mul.mpr fun a b ↦ ?_
  let aR : Set S := {z : S | ∃ x ∈ R, (a : S) * x = z}
  have haR_id : IsRightIdealSet aR := fun _ s ⟨x, hx, hax⟩ ↦
    ⟨x * s, R.mul_right_mem hx s, by rw [← mul_assoc, hax]⟩
  have haR_ne : aR.Nonempty := ⟨a.val * a.val, a.val, a.property, rfl⟩
  have haR_sub : aR ⊆ R := by rintro _ ⟨x, hx, rfl⟩; exact R.mul_right_mem a.property x
  have hEq : aR = R := hR.2.2 aR haR_id haR_ne haR_sub
  obtain ⟨x, hx, hax⟩ := (hEq ▸ b.property : (b : S) ∈ aR)
  exact ⟨⟨x, hx⟩, Subtype.ext hax⟩

/-- Dual of Clifford (1948), Theorem 2.4: every minimal left ideal of $S$, regarded as a semigroup,
is left simple. -/
theorem IsMinimalLeftIdealSet.isLeftSimple (L : LeftIdeal S)
    (hL : IsMinimalLeftIdealSet (L : Set S)) : IsLeftSimple L := by
  refine isLeftSimple_iff_forall_exists_mul.mpr fun a b ↦ ?_
  let La : Set S := {z : S | ∃ x ∈ L, x * (a : S) = z}
  have hLa_id : IsLeftIdealSet La := fun s _ ⟨x, hx, hxa⟩ ↦
    ⟨s * x, L.mul_left_mem s hx, by rw [mul_assoc, hxa]⟩
  have hLa_ne : La.Nonempty := ⟨a.val * a.val, a.val, a.property, rfl⟩
  have hLa_sub : La ⊆ L := by rintro _ ⟨x, hx, rfl⟩; exact L.mul_left_mem x a.property
  have hEq : La = L := hL.2.2 La hLa_id hLa_ne hLa_sub
  obtain ⟨x, hx, hxa⟩ := (hEq ▸ b.property : (b : S) ∈ La)
  exact ⟨⟨x, hx⟩, Subtype.ext hxa⟩

/-- Every minimal right ideal of $S$ contained in a right ideal $A$ of $S$ restricts to a minimal
right ideal of $A$. -/
theorem IsMinimalRightIdealSet.isMinimalRightIdealSet_subtype {A : RightIdeal S} {R : Set S}
    (hR : IsMinimalRightIdealSet R) (hRA : R ⊆ A) :
    IsMinimalRightIdealSet ((Subtype.val : A → S) ⁻¹' R) := by
  refine ⟨fun x s hx ↦ hR.1 x.val s.val hx, ?_, fun T hT hTne hTR ↦ ?_⟩
  · obtain ⟨r, hr⟩ := hR.2.1; exact ⟨⟨r, hRA hr⟩, hr⟩
  · have hR_rs : IsRightSimple (RightIdeal.ofSet R hR.1) :=
      IsMinimalRightIdealSet.isRightSimple _ hR
    obtain ⟨t, htT⟩ := hTne
    ext r
    refine ⟨fun hr ↦ hTR hr, fun hrR ↦ ?_⟩
    obtain ⟨y, hy⟩ := isRightSimple_iff_forall_exists_mul.mp hR_rs
      ⟨t.val, hTR htT⟩ ⟨r.val, hrR⟩
    have hyA : y.val ∈ A := hRA y.property
    have hmem : t * ⟨y.val, hyA⟩ ∈ T := hT t ⟨y.val, hyA⟩ htT
    have hEq : t * ⟨y.val, hyA⟩ = r :=
      Subtype.ext (congrArg (fun z : RightIdeal.ofSet R hR.1 ↦ z.val) hy)
    exact hEq ▸ hmem

private lemma isRightIdealSet_rightPrincipalIdeal_local (a : S) :
    IsRightIdealSet (rightPrincipalIdeal a) :=
  fun _ s hx ↦ mem_rightPrincipalIdeal_iff.mpr
    ((greenRLE_mul_right _ s).trans (mem_rightPrincipalIdeal_iff.mp hx))

private lemma rightPrincipalIdeal_subset_of_mem_local {R : Set S} (hR : IsRightIdealSet R)
    {a : S} (ha : a ∈ R) : rightPrincipalIdeal a ⊆ R := fun _ hb ↦ by
  rcases greenRLE_iff.mp (mem_rightPrincipalIdeal_iff.mp hb) with ⟨u, hu⟩
  cases u with
  | one => rw [mul_one, WithOne.coe_inj] at hu; exact hu ▸ ha
  | coe s => rw [← WithOne.coe_mul, WithOne.coe_inj] at hu; exact hu ▸ hR a s ha

private lemma isLeftIdealSet_leftPrincipalIdeal_local (a : S) :
    IsLeftIdealSet (leftPrincipalIdeal a) :=
  fun s _ hx ↦ mem_leftPrincipalIdeal_iff.mpr
    ((greenLLE_mul_left s _).trans (mem_leftPrincipalIdeal_iff.mp hx))

private lemma leftPrincipalIdeal_subset_of_mem_local {L : Set S} (hL : IsLeftIdealSet L)
    {a : S} (ha : a ∈ L) : leftPrincipalIdeal a ⊆ L := fun _ hb ↦ by
  rcases greenLLE_iff.mp (mem_leftPrincipalIdeal_iff.mp hb) with ⟨u, hu⟩
  cases u with
  | one => rw [one_mul, WithOne.coe_inj] at hu; exact hu ▸ ha
  | coe s => rw [← WithOne.coe_mul, WithOne.coe_inj] at hu; exact hu ▸ hL s a ha

/-- A minimal right ideal equals $a S^1$ for every $a \in R$. -/
theorem IsMinimalRightIdealSet.eq_rightPrincipalIdeal {R : Set S} (hR : IsMinimalRightIdealSet R)
    {a : S} (ha : a ∈ R) : R = rightPrincipalIdeal a :=
  (hR.2.2 (rightPrincipalIdeal a) (isRightIdealSet_rightPrincipalIdeal_local a)
    ⟨a, GreenRLE.refl a⟩ (rightPrincipalIdeal_subset_of_mem_local hR.1 ha)).symm

/-- Every minimal right ideal of $S$ is a single $\mathcal{R}$-class $R_a$ ($a \in R$). -/
theorem IsMinimalRightIdealSet.eq_greenRClass {R : Set S} (hR : IsMinimalRightIdealSet R)
    {a : S} (ha : a ∈ R) : R = greenRClass a := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ hR.1.greenRClass_subset ha hx⟩
  have hxa : GreenRLE x a := mem_rightPrincipalIdeal_iff.mp
    ((hR.eq_rightPrincipalIdeal ha ▸ hx : x ∈ rightPrincipalIdeal a))
  have hax : GreenRLE a x := mem_rightPrincipalIdeal_iff.mp
    ((hR.eq_rightPrincipalIdeal hx ▸ ha : a ∈ rightPrincipalIdeal x))
  exact ⟨hxa, hax⟩

/-- The principal right ideal $a S^1$ is minimal iff $R_a$ is minimal in `GreenRPoset S`. -/
theorem isMinimalRightIdealSet_rightPrincipalIdeal_iff_isMin (a : S) :
    IsMinimalRightIdealSet (rightPrincipalIdeal a) ↔ IsMin (GreenRPoset.mk a) := by
  refine ⟨fun hR x hx ↦ ?_, fun hmin ↦ ?_⟩
  · induction x using GreenRPoset.inductionOn with | h b =>
    have hb : b ∈ rightPrincipalIdeal a := mem_rightPrincipalIdeal_iff.mpr hx
    have hEq := hR.eq_rightPrincipalIdeal hb
    have ha : a ∈ rightPrincipalIdeal b := hEq ▸ (GreenRLE.refl a : a ∈ rightPrincipalIdeal a)
    exact GreenRPoset.le_iff.mpr (mem_rightPrincipalIdeal_iff.mp ha)
  · refine ⟨isRightIdealSet_rightPrincipalIdeal_local a, ⟨a, GreenRLE.refl a⟩,
      fun R hR hRne hRa ↦ Set.Subset.antisymm hRa ?_⟩
    obtain ⟨b, hb⟩ := hRne
    have hba : GreenRLE b a := mem_rightPrincipalIdeal_iff.mp (hRa hb)
    have hab : GreenRLE a b := GreenRPoset.le_iff.mp (hmin (GreenRPoset.le_iff.mpr hba))
    exact (greenRLE_iff_rightPrincipalIdeal_subset.mp hab).trans
      (rightPrincipalIdeal_subset_of_mem_local hR hb)

/-- Left multiplication of a minimal right ideal yields another minimal right ideal. -/
theorem IsMinimalRightIdealSet.mul_left {R : Set S} (hR : IsMinimalRightIdealSet R) (s : S) :
    IsMinimalRightIdealSet ((s * ·) '' R) := by
  refine ⟨?_, hR.2.1.image (s * ·), fun R' hR' hR'ne hR'sub ↦ Set.Subset.antisymm hR'sub ?_⟩
  · rintro _ t ⟨r, hr, rfl⟩; exact ⟨r * t, hR.1 r t hr, (mul_assoc s r t).symm⟩
  · let T : Set S := {r ∈ R | s * r ∈ R'}
    have hTid : IsRightIdealSet T := fun x t ⟨hxR, hxs⟩ ↦
      ⟨hR.1 x t hxR, by rw [← mul_assoc]; exact hR' (s * x) t hxs⟩
    have hTne : T.Nonempty := by
      obtain ⟨_, hyR'⟩ := hR'ne
      obtain ⟨r, hr, rfl⟩ := hR'sub hyR'
      exact ⟨r, hr, hyR'⟩
    have hEq : T = R := hR.2.2 T hTid hTne (fun _ hx ↦ hx.1)
    rintro _ ⟨r, hr, rfl⟩
    exact (hEq ▸ hr).2

/-- Right multiplication of a minimal left ideal yields another minimal left ideal. -/
theorem IsMinimalLeftIdealSet.mul_right {L : Set S} (hL : IsMinimalLeftIdealSet L) (s : S) :
    IsMinimalLeftIdealSet ((· * s) '' L) := by
  refine ⟨?_, hL.2.1.image (· * s), fun L' hL' hL'ne hL'sub ↦ Set.Subset.antisymm hL'sub ?_⟩
  · rintro t _ ⟨l, hl, rfl⟩; exact ⟨t * l, hL.1 t l hl, mul_assoc t l s⟩
  · let T : Set S := {l ∈ L | l * s ∈ L'}
    have hTid : IsLeftIdealSet T := fun t x ⟨hxL, hxs⟩ ↦
      ⟨hL.1 t x hxL, by rw [mul_assoc]; exact hL' t (x * s) hxs⟩
    have hTne : T.Nonempty := by
      obtain ⟨_, hyL'⟩ := hL'ne
      obtain ⟨l, hl, rfl⟩ := hL'sub hyL'
      exact ⟨l, hl, hyL'⟩
    have hEq : T = L := hL.2.2 T hTid hTne (fun _ hx ↦ hx.1)
    rintro _ ⟨l, hl, rfl⟩
    exact (hEq ▸ hl).2

/-- **Clifford (1948), Theorem 2.1**: if $S$ possesses a minimal right ideal, then the union of all
minimal right ideals of $S$ is the minimal two-sided ideal (kernel) of $S$. -/
theorem sUnion_minimalRightIdeals_isMinimalTwoSidedIdeal
    (hex : ∃ R : Set S, IsMinimalRightIdealSet R) :
    IsMinimalTwoSidedIdeal (⋃₀ {R : Set S | IsMinimalRightIdealSet R}) := by
  let K : Set S := ⋃₀ {R : Set S | IsMinimalRightIdealSet R}
  have hKid : IsTwoSidedIdeal K := by
    rw [isTwoSidedIdeal_iff_isLeftIdealSet_and_isRightIdealSet]
    refine ⟨fun s _ ⟨R, hR, hx⟩ ↦ ⟨(s * ·) '' R, hR.mul_left s, ⟨_, hx, rfl⟩⟩,
      fun _ s ⟨R, hR, hx⟩ ↦ ⟨R, hR, hR.1 _ s hx⟩⟩
  have hKne : K.Nonempty := by
    obtain ⟨R, hR⟩ := hex
    obtain ⟨r, hr⟩ := hR.2.1
    exact ⟨r, R, hR, hr⟩
  refine ⟨hKid, hKne, fun I hI hIne hIK ↦ Set.Subset.antisymm hIK ?_⟩
  rintro x ⟨R, hR, hx⟩
  obtain ⟨y, hy⟩ := IsRightIdealSet.isTwoSidedIdeal_sInter_nonempty hI hR.1 hIne hR.2.1
  have hEq : R ∩ I = R := hR.2.2 (R ∩ I) (fun a b ⟨haR, haI⟩ ↦ ⟨hR.1 a b haR, hI.mul_right haI b⟩)
    ⟨y, hy⟩ Set.inter_subset_left
  exact (hEq ▸ hx).2

/-- Dual of Clifford (1948), Theorem 2.1: if $S$ possesses a minimal left ideal, then the union of
all minimal left ideals of $S$ is the kernel of $S$. -/
theorem sUnion_minimalLeftIdeals_isMinimalTwoSidedIdeal
    (hex : ∃ L : Set S, IsMinimalLeftIdealSet L) :
    IsMinimalTwoSidedIdeal (⋃₀ {L : Set S | IsMinimalLeftIdealSet L}) := by
  let K : Set S := ⋃₀ {L : Set S | IsMinimalLeftIdealSet L}
  have hKid : IsTwoSidedIdeal K := by
    rw [isTwoSidedIdeal_iff_isLeftIdealSet_and_isRightIdealSet]
    refine ⟨fun s _ ⟨L, hL, hx⟩ ↦ ⟨L, hL, hL.1 s _ hx⟩,
      fun _ s ⟨L, hL, hx⟩ ↦ ⟨(· * s) '' L, hL.mul_right s, ⟨_, hx, rfl⟩⟩⟩
  have hKne : K.Nonempty := by
    obtain ⟨L, hL⟩ := hex
    obtain ⟨l, hl⟩ := hL.2.1
    exact ⟨l, L, hL, hl⟩
  refine ⟨hKid, hKne, fun I hI hIne hIK ↦ Set.Subset.antisymm hIK ?_⟩
  rintro x ⟨L, hL, hx⟩
  obtain ⟨l, hl⟩ := hL.2.1
  obtain ⟨i, hi⟩ := hIne
  have hLIne : (L ∩ I).Nonempty := ⟨i * l, hL.1 i l hl, hI.mul_right hi l⟩
  have hEq : L ∩ I = L := hL.2.2 (L ∩ I) (fun a b ⟨haL, haI⟩ ↦ ⟨hL.1 a b haL, hI.mul_left a haI⟩)
    hLIne Set.inter_subset_left
  exact (hEq ▸ hx).2

/-- If $S$ has a minimal right ideal, its kernel equals the union of all minimal right ideals. -/
theorem IsMinimalTwoSidedIdeal.eq_sUnion_minimalRightIdeals {K : Set S}
    (hK : IsMinimalTwoSidedIdeal K) (hex : ∃ R : Set S, IsMinimalRightIdealSet R) :
    K = ⋃₀ {R : Set S | IsMinimalRightIdealSet R} :=
  hK.unique (sUnion_minimalRightIdeals_isMinimalTwoSidedIdeal hex)

/-- Every element of $K(S)$ has a minimal $\mathcal{R}_S$-class whenever $S$ has a minimal right
ideal. -/
theorem IsMinimalTwoSidedIdeal.isMin_greenRPoset_of_exists_isMinimalRightIdealSet {K : Set S}
    (hK : IsMinimalTwoSidedIdeal K) (hex : ∃ R : Set S, IsMinimalRightIdealSet R)
    {k : S} (hk : k ∈ K) : IsMin (GreenRPoset.mk k) := by
  rw [hK.eq_sUnion_minimalRightIdeals hex] at hk
  obtain ⟨R, hR, hkR⟩ := hk
  rw [← isMinimalRightIdealSet_rightPrincipalIdeal_iff_isMin, ← hR.eq_rightPrincipalIdeal hkR]
  exact hR

/-- Characterization of completely simple semigroups: `Semigroup.IsCompletelySimple S` holds iff $S$
is simple and possesses both a minimal right ideal and a minimal left ideal. -/
theorem isCompletelySimple_iff_isSimple_and_exists_minimal_ideals :
    IsCompletelySimple S ↔
      Nonempty S ∧ IsSimple S ∧
        (∃ R : Set S, IsMinimalRightIdealSet R) ∧ (∃ L : Set S, IsMinimalLeftIdealSet L) := by
  constructor
  · rintro ⟨hne, hSimp, e, he_idem, he_prim⟩
    refine ⟨hne, hSimp, ⟨rightPrincipalIdeal e, ?_⟩, ⟨leftPrincipalIdeal e, ?_⟩⟩
    · refine ⟨isRightIdealSet_rightPrincipalIdeal_local e, ⟨e, GreenRLE.refl e⟩,
        fun R hR hRne hRe ↦ Set.Subset.antisymm hRe ?_⟩
      obtain ⟨a, ha⟩ := hRne
      have hea : e * a = a :=
        he_idem.mul_eq_right_of_greenRLE (mem_rightPrincipalIdeal_iff.mp (hRe ha))
      obtain ⟨x, y, hxy⟩ := isSimple_iff_forall_exists_mul_mul.mp hSimp a e
      let u := e * x
      let v := y * e
      have huv : u * a * v = e := by
        calc (e * x) * a * (y * e) = e * (x * a * y) * e := by simp only [mul_assoc]
          _ = e := by rw [hxy, he_idem.eq, he_idem.eq]
      let f := a * v * u
      have hf_idem : IsIdempotentElem f := by
        change (a * v * u) * (a * v * u) = a * v * u
        calc a * v * u * (a * v * u) = a * v * (u * a * v) * u := by simp only [mul_assoc]
          _ = a * (y * e * e * u) := by rw [huv]; simp only [v, mul_assoc]
          _ = a * v * u := by rw [mul_assoc y e e, he_idem.eq]; simp only [v, mul_assoc]
      have hef : e * f = f := by
        change e * (a * v * u) = a * v * u
        calc e * (a * v * u) = (e * a) * v * u := by simp only [mul_assoc]
          _ = a * v * u := by rw [hea]
      let g := f * e
      have hg_idem : IsIdempotentElem g := by
        change (f * e) * (f * e) = f * e
        calc (f * e) * (f * e) = f * (e * f) * e := by simp only [mul_assoc]
          _ = f * f * e := by rw [hef]
          _ = f * e := by rw [hf_idem.eq]
      have hge : g * e = g := by change f * e * e = f * e; rw [mul_assoc, he_idem.eq]
      have heg : e * g = g := by change e * (f * e) = f * e; rw [← mul_assoc, hef]
      have hg_eq : g = e := he_prim hg_idem hge heg
      have he_mem_R : e ∈ R := by
        rw [← hg_eq]
        change a * v * u * e ∈ R
        exact hR _ e (hR _ u (hR a v ha))
      exact rightPrincipalIdeal_subset_of_mem_local hR he_mem_R
    · refine ⟨isLeftIdealSet_leftPrincipalIdeal_local e, ⟨e, GreenLLE.refl e⟩,
        fun L hL hLne hLe ↦ Set.Subset.antisymm hLe ?_⟩
      obtain ⟨a, ha⟩ := hLne
      have hae : a * e = a :=
        he_idem.mul_eq_left_of_greenLLE (mem_leftPrincipalIdeal_iff.mp (hLe ha))
      obtain ⟨x, y, hxy⟩ := isSimple_iff_forall_exists_mul_mul.mp hSimp a e
      let u := e * x
      let v := y * e
      have huv : u * a * v = e := by
        calc (e * x) * a * (y * e) = e * (x * a * y) * e := by simp only [mul_assoc]
          _ = e := by rw [hxy, he_idem.eq, he_idem.eq]
      let f := v * u * a
      have hf_idem : IsIdempotentElem f := by
        change (v * u * a) * (v * u * a) = v * u * a
        calc (v * u * a) * (v * u * a) = v * (u * a * v) * (u * a) := by simp only [mul_assoc]
          _ = y * e * e * (u * a) := by rw [huv]
          _ = v * u * a := by rw [mul_assoc y e e, he_idem.eq]; simp only [v, mul_assoc]
      have hfe : f * e = f := by
        change v * u * a * e = v * u * a
        rw [mul_assoc (v * u) a e, hae]
      let g := e * f
      have hg_idem : IsIdempotentElem g := by
        change (e * f) * (e * f) = e * f
        calc (e * f) * (e * f) = e * (f * e) * f := by simp only [mul_assoc]
          _ = e * f * f := by rw [hfe]
          _ = e * (f * f) := by simp only [mul_assoc]
          _ = e * f := by rw [hf_idem.eq]
      have hge : g * e = g := by change e * f * e = e * f; rw [mul_assoc, hfe]
      have heg : e * g = g := by change e * (e * f) = e * f; rw [← mul_assoc, he_idem.eq]
      have hg_eq : g = e := he_prim hg_idem hge heg
      have he_mem_L : e ∈ L := by
        rw [← hg_eq]
        change e * (v * u * a) ∈ L
        rw [← mul_assoc e (v * u) a]
        exact hL (e * (v * u)) a ha
      exact leftPrincipalIdeal_subset_of_mem_local hL he_mem_L
  · rintro ⟨hne, hSimp, ⟨R, hR⟩, ⟨L, hL⟩⟩
    obtain ⟨r₀, hr₀⟩ := hR.2.1
    obtain ⟨l₀, hl₀⟩ := hL.2.1
    let a := r₀ * l₀
    have haR : a ∈ R := hR.1 r₀ l₀ hr₀
    have haL : a ∈ L := hL.1 r₀ l₀ hl₀
    let Rb : RightIdeal S := RightIdeal.ofSet R hR.1
    let Lb : LeftIdeal S := LeftIdeal.ofSet L hL.1
    have hR_rs : IsRightSimple Rb := IsMinimalRightIdealSet.isRightSimple Rb hR
    have hL_ls : IsLeftSimple Lb := IsMinimalLeftIdealSet.isLeftSimple Lb hL
    obtain ⟨r, hr⟩ := isRightSimple_iff_forall_exists_mul.mp hR_rs
      (⟨a, haR⟩ * ⟨a, haR⟩) ⟨a, haR⟩
    obtain ⟨l, hl⟩ := isLeftSimple_iff_forall_exists_mul.mp hL_ls
      (⟨a, haL⟩ * ⟨a, haL⟩) ⟨a, haL⟩
    have haar : a * a * r.val = a := congrArg Subtype.val hr
    have hlaa : l.val * (a * a) = a := congrArg Subtype.val hl
    have he_eq : a * r.val = l.val * a := by
      calc a * r.val = (l.val * (a * a)) * r.val := by rw [hlaa]
        _ = l.val * (a * a * r.val) := by simp only [mul_assoc]
        _ = l.val * a := by rw [haar]
    let e := a * r.val
    have hea : e * a = a := by
      calc e * a = (a * r.val) * a := rfl
        _ = (l.val * a) * a := by rw [he_eq]
        _ = l.val * (a * a) := mul_assoc _ _ _
        _ = a := hlaa
    have hae : a * e = a := by change a * (a * r.val) = a; rw [← mul_assoc]; exact haar
    have he_idem : IsIdempotentElem e := by
      change e * (a * r.val) = e; rw [← mul_assoc, hea]
    have heR : e ∈ R := hR.1 a r.val haR
    refine ⟨hne, hSimp, e, he_idem, fun f hf hfe_id hef ↦ ?_⟩
    have hfR : f ∈ R := hef ▸ hR.1 e f heR
    obtain ⟨y, hy⟩ := isRightSimple_iff_forall_exists_mul.mp hR_rs ⟨f, hfR⟩ ⟨e, heR⟩
    have hfy : f * y.val = e := congrArg Subtype.val hy
    calc f = f * e := hfe_id.symm
      _ = f * (f * y.val) := by rw [hfy]
      _ = (f * f) * y.val := by rw [mul_assoc]
      _ = f * y.val := by rw [hf.eq]
      _ = e := hfy

/-- Every completely simple semigroup is regular. -/
theorem IsCompletelySimple.isRegular (hCS : IsCompletelySimple S) : IsRegular S := by
  intro a
  obtain ⟨_, hSimp, hexR, hexL⟩ := isCompletelySimple_iff_isSimple_and_exists_minimal_ideals.mp hCS
  have htop : IsMinimalTwoSidedIdeal (Set.univ : Set S) :=
    ⟨isTwoSidedIdeal_univ, let ⟨x⟩ := hCS.1; ⟨x, trivial⟩, fun I hI hIne _ ↦
      (isSimple_iff_forall_isTwoSidedIdeal_eq_univ.mp hSimp) I hI hIne⟩
  have hEqR := htop.eq_sUnion_minimalRightIdeals hexR
  have hEqL := htop.unique (sUnion_minimalLeftIdeals_isMinimalTwoSidedIdeal hexL)
  obtain ⟨R, hR, haR⟩ := (Set.ext_iff.mp hEqR a).mp trivial
  obtain ⟨L, hL, haL⟩ := (Set.ext_iff.mp hEqL a).mp trivial
  let Rb : RightIdeal S := RightIdeal.ofSet R hR.1
  let Lb : LeftIdeal S := LeftIdeal.ofSet L hL.1
  obtain ⟨r, hr⟩ :=
    isRightSimple_iff_forall_exists_mul.mp (IsMinimalRightIdealSet.isRightSimple Rb hR)
      (⟨a, haR⟩ * ⟨a, haR⟩) ⟨a, haR⟩
  obtain ⟨l, hl⟩ :=
    isLeftSimple_iff_forall_exists_mul.mp (IsMinimalLeftIdealSet.isLeftSimple Lb hL)
      (⟨a, haL⟩ * ⟨a, haL⟩) ⟨a, haL⟩
  have haar : a * a * r.val = a := congrArg Subtype.val hr
  have hlaa : l.val * (a * a) = a := congrArg Subtype.val hl
  have he_eq : a * r.val = l.val * a := by
    calc a * r.val = (l.val * (a * a)) * r.val := by rw [hlaa]
      _ = l.val * (a * a * r.val) := by simp only [mul_assoc]
      _ = l.val * a := by rw [haar]
  refine ⟨r.val * l.val * a, ?_⟩
  change a * (r.val * l.val * a) * a = a
  calc a * (r.val * l.val * a) * a = (a * r.val) * (l.val * (a * a)) := by simp only [mul_assoc]
    _ = (l.val * a) * a := by rw [he_eq, hlaa]
    _ = a := by rw [mul_assoc]; exact hlaa

/-- If $K$ is a completely simple two-sided ideal of $S$ and $B$ is a bi-ideal of $S$, then every
element of $B \cap K$ has a local right identity in $B$. -/
theorem BiIdeal.hasLocalRightIdentity_of_mem_kernel_cs {K : TwoSidedIdeal S}
    (hCS : IsCompletelySimple K) (B : BiIdeal S) {b : B}
    (hbK : (b : S) ∈ K) : HasLocalRightIdentity b := by
  have hRegK : IsRegular K := hCS.isRegular
  obtain ⟨x, hx⟩ := hRegK ⟨b.val, hbK⟩
  have hxb : (b : S) * x.val * (b : S) = (b : S) := congrArg Subtype.val hx.eq
  have hexR : ∃ R : Set K, IsMinimalRightIdealSet R :=
    (isCompletelySimple_iff_isSimple_and_exists_minimal_ideals.mp hCS).2.2.1
  have hKmin : IsMinimalTwoSidedIdeal (Set.univ : Set K) :=
    ⟨isTwoSidedIdeal_univ, let ⟨y⟩ := hCS.1; ⟨y, trivial⟩, fun I hI hIne _ ↦
      (isSimple_iff_forall_isTwoSidedIdeal_eq_univ.mp hCS.isSimple) I hI hIne⟩
  have hMinB : IsMin (GreenRPoset.mk (⟨b.val, hbK⟩ : K)) :=
    hKmin.isMin_greenRPoset_of_exists_isMinimalRightIdealSet hexR trivial
  have hsq : GreenRLE (⟨b.val, hbK⟩ * ⟨b.val, hbK⟩ : K) ⟨b.val, hbK⟩ := greenRLE_mul_right _ _
  have hb_sq : GreenRLE (⟨b.val, hbK⟩ : K) (⟨b.val, hbK⟩ * ⟨b.val, hbK⟩) :=
    GreenRPoset.le_iff.mp (hMinB (GreenRPoset.le_iff.mpr hsq))
  obtain ⟨u, hu⟩ := greenRLE_iff.mp hb_sq
  let s : S := WithOne.recOneCoe x.val (fun t : K ↦ t.val * x.val) u
  have hbsb : (b : S) * ((b : S) * s * (b : S)) = (b : S) := by
    cases u with
    | one =>
      have hbb : (b : S) * (b : S) = (b : S) :=
        congrArg Subtype.val (WithOne.coe_inj.mp ((mul_one _).symm.trans hu))
      change (b : S) * ((b : S) * x.val * (b : S)) = (b : S)
      rw [hxb]
      exact hbb
    | coe t =>
      have hbbt : (b : S) * (b : S) * t.val = (b : S) := by
        have hEq := WithOne.coe_inj.mp ((WithOne.coe_mul
            (⟨b.val, hbK⟩ * ⟨b.val, hbK⟩ : K) t).trans hu)
        exact congrArg Subtype.val hEq
      change (b : S) * ((b : S) * (t.val * x.val) * (b : S)) = (b : S)
      calc (b : S) * ((b : S) * (t.val * x.val) * (b : S))
          = ((b : S) * (b : S) * t.val) * x.val * (b : S) := by simp only [mul_assoc]
        _ = (b : S) * x.val * (b : S) := by rw [hbbt]
        _ = (b : S) := hxb
  exact ⟨⟨(b : S) * s * (b : S), B.mul_mul_mem s b.property b.property⟩, Subtype.ext hbsb⟩

/-- **Corollary**: If $K = K(S)$ is a completely simple two-sided ideal (kernel) of $S$ and $B$ is a
bi-ideal of $S$, then for all $b, c \in B \cap K$ we have $b \le_B c \iff b \le_S c$. -/
theorem BiIdeal.greenRLE_iff_of_kernel_cs {K : TwoSidedIdeal S}
    (hCS : IsCompletelySimple K) (B : BiIdeal S) {b c : B}
    (hbK : (b : S) ∈ K) (hcK : (c : S) ∈ K) :
    GreenRLE b c ↔ GreenRLE (b : S) (c : S) :=
  B.greenRLE_iff_of_hasLocalRightIdentity
    (B.hasLocalRightIdentity_of_mem_kernel_cs hCS hbK)
    (B.hasLocalRightIdentity_of_mem_kernel_cs hCS hcK)

end MinimalIdealsAndKernel

/-! ### 6. `[Nontrivial]` Witnesses -/

section NontrivialWitnesses

/-- Positive `[Nontrivial]` witness: in the $2 \times 2$ rectangular band
`ReesMatrix Unit (Fin 2) (Fin 2) (fun _ _ ↦ ())`, the singleton `{(0, (), 0)}` is a nontrivial
bi-ideal that is neither a left ideal nor a right ideal. -/
theorem exists_nontrivial_biIdeal_not_oneSided :
    let M := ReesMatrix Unit (Fin 2) (Fin 2) (fun _ _ ↦ ())
    let B : Set M := {⟨0, (), 0⟩}
    IsBiIdealSet B ∧ ¬ IsLeftIdealSet B ∧ ¬ IsRightIdealSet B := by
  intro M B
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rintro a b rfl rfl
    change (⟨0, (), 0⟩ : M) * ⟨0, (), 0⟩ ∈ B
    simp only [B, ReesMatrix.mk_mul_mk, PUnit.mul_eq, Set.mem_singleton_iff]
  · rintro a s b rfl rfl
    change (⟨0, (), 0⟩ : M) * s * ⟨0, (), 0⟩ ∈ B
    simp only [B, ReesMatrix.mul_def, Set.mem_singleton_iff]
    exact ReesMatrix.ext rfl rfl rfl
  · intro hL
    have hmem : (⟨1, (), 0⟩ : M) * ⟨0, (), 0⟩ ∈ B := hL _ _ rfl
    simp only [B, ReesMatrix.mk_mul_mk, Set.mem_singleton_iff] at hmem
    exact absurd (congrArg ReesMatrix.row hmem) (by decide)
  · intro hR
    have hmem : (⟨0, (), 0⟩ : M) * ⟨0, (), 1⟩ ∈ B := hR _ _ rfl
    simp only [B, ReesMatrix.mk_mul_mk, Set.mem_singleton_iff] at hmem
    exact absurd (congrArg ReesMatrix.col hmem) (by decide)

end NontrivialWitnesses

end Semigroup

