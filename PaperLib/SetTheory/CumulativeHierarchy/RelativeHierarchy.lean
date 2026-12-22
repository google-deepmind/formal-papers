module

public import Mathlib.SetTheory.ZFC.Basic

/-!
# The Relative Cumulative Hierarchy $R(\alpha, A)$ and Well-Founded Models of $\mathrm{ZF}^-$

This module formalizes Kunen's construction of the relative cumulative hierarchy $R(\alpha, A)$ and
the class $\mathbf{WF}(A)$ inside an arbitrary universe `(V : Type u) [Membership V V]` satisfying
$\mathrm{ZF}^-$ (Zermelo–Fraenkel set theory without the Axiom of Foundation), following Kunen,
*Set Theory: An Introduction to Independence Proofs*, Chapter III, §4:

1. **Axioms of $\mathrm{ZF}^-$, Foundation, and $\mathrm{AC}$ on classes**: for any class
   `M : Set V` inside `(V, ∈)`, we define transitivity (`SetTheory.IsTransitiveClass`),
   extensionality, empty set, pairing, union, powerset, infinity, comprehension, replacement,
   foundation, and choice (`SetTheory.SatisfiesZFMinus`, `SetTheory.SatisfiesFoundation`,
   `SetTheory.SatisfiesAC`).
2. **Internal set-forming operations and transitive closures without Foundation**: under
   `SatisfiesZFMinus (Set.univ : Set V)`, we derive canonical set-forming operations (`emptySet`,
   `pairSet`, `singletonSet`, `sUnionSet`, `unionSet`, `succSet`, `powersetSet`, `sepSet`,
   `imageSet`, `kuratowskiPair`), prove injectivity of the finite von Neumann numerals
   `natEmbed : ℕ → V` without ambient Foundation, and construct the transitive closure
   `SetTheory.trcl A` of any `A : V` using the least inductive set `SetTheory.omegaSet`.
3. **Internal ordinals and well-founded recursion**: we define internal von Neumann ordinals
   `SetTheory.IsInternalOrdinal`, prove trichotomy, successor and union closure, ordinality of
   `omegaSet`, and external well-foundedness of `(· ∈ ·)` on internal ordinals.
4. **The relative hierarchy $R(\alpha, A)$ and $\mathbf{WF}(A)$**: using well-founded recursion on
   internal ordinals, we define
   $$R(\alpha, A) = \mathrm{trcl}(A) \cup \bigcup_{\beta \in \alpha} \mathcal{P}(R(\beta, A))$$
   (`SetTheory.relStage`), establish the boundary and step equations
   $R(0, A) = \mathrm{trcl}(A)$, $R(\alpha + 1, A) = \mathcal{P}(R(\alpha, A))$, and
   $R(\lambda, A) = \bigcup_{\beta \in \lambda} R(\beta, A)$ for limit $\lambda > 0$, prove
   transitivity and monotonicity of $R(\alpha, A)$, and define $\mathbf{WF}(A)$
   (`SetTheory.wfClass`).
5. **Kunen's theorem**: for every `A : V`, $\mathbf{WF}(A)$ is a transitive class containing `A`
   that satisfies $\mathrm{ZF}^-$ (`SetTheory.satisfiesZFMinus_wfClass`) and preserves the Axiom
   of Choice (`SetTheory.satisfiesAC_wfClass`); moreover, $\mathbf{WF}(\emptyset)$ satisfies full
   Foundation (`SetTheory.satisfiesFoundation_wfClass_empty`).
6. **Concrete witnesses on `ZFSet.{u}`**: `Set.univ : Set ZFSet.{u}` satisfies both
   `SatisfiesZFMinus` and `SatisfiesAC`, while `{∅}` fails `SatisfiesZFMinus` and `{{∅}}` is not
   a transitive class.

## Main declarations

- `SetTheory.IsTransitiveClass`, `SetTheory.RelKuratowskiPair`, `SetTheory.SatisfiesZFMinus`,
  `SetTheory.SatisfiesFoundation`, `SetTheory.SatisfiesAC`
- `SetTheory.trcl`, `SetTheory.omegaSet`, `SetTheory.IsInternalOrdinal`,
  `SetTheory.wf_internalOrdinal`
- `SetTheory.relStage`, `SetTheory.relStage_zero`, `SetTheory.relStage_mem_of_mem`,
  `SetTheory.relStage_succ`, `SetTheory.relStage_limit`, `SetTheory.wfClass`
- `SetTheory.isTransitiveClass_wfClass`, `SetTheory.mem_wfClass_self`,
  `SetTheory.internalOrdinal_mem_wfClass`, `SetTheory.relStage_mem_wfClass`,
  `SetTheory.satisfiesZFMinus_wfClass`, `SetTheory.satisfiesAC_wfClass`,
  `SetTheory.satisfiesFoundation_wfClass_empty`
- `SetTheory.satisfiesZFMinus_zfset_univ`, `SetTheory.satisfiesAC_zfset_univ`,
  `SetTheory.not_isTransitiveClass_singleton_singleton_empty`,
  `SetTheory.not_satisfiesZFMinus_singleton_empty`
-/

@[expose] public section

open Set

universe u

namespace SetTheory

/-! ### Axioms of $\mathrm{ZF}^-$, Foundation, and $\mathrm{AC}$ on classes -/

section Axioms

variable {V : Type u} [Membership V V]

/-- A set `x : V` is *transitive* if every element of an element of `x` belongs to `x`. -/
def IsTransitiveSet (x : V) : Prop :=
  ∀ ⦃y z : V⦄, y ∈ x → z ∈ y → z ∈ x

theorem isTransitiveSet_def (x : V) :
    IsTransitiveSet x = ∀ ⦃y z : V⦄, y ∈ x → z ∈ y → z ∈ x := rfl

@[grind =]
theorem isTransitiveSet_iff {x : V} :
    IsTransitiveSet x ↔ ∀ ⦃y z : V⦄, y ∈ x → z ∈ y → z ∈ x := Iff.rfl

/-- A class `M : Set V` is *transitive* if `x ∈ M` and `y ∈ x` imply `y ∈ M`. -/
def IsTransitiveClass (M : Set V) : Prop :=
  ∀ ⦃x y : V⦄, x ∈ M → y ∈ x → y ∈ M

theorem isTransitiveClass_def (M : Set V) :
    IsTransitiveClass M = ∀ ⦃x y : V⦄, x ∈ M → y ∈ x → y ∈ M := rfl

@[grind =]
theorem isTransitiveClass_iff {M : Set V} :
    IsTransitiveClass M ↔ ∀ ⦃x y : V⦄, x ∈ M → y ∈ x → y ∈ M := Iff.rfl

/-- `p : V` is the Kuratowski ordered pair `{{a}, {a, b}}` in `V`. -/
def IsKuratowskiPair (p a b : V) : Prop :=
  ∃ s t : V,
    (∀ z : V, z ∈ s ↔ z = a) ∧
    (∀ z : V, z ∈ t ↔ z = a ∨ z = b) ∧
    (∀ z : V, z ∈ p ↔ z = s ∨ z = t)

theorem isKuratowskiPair_def (p a b : V) :
    IsKuratowskiPair p a b =
      ∃ s t : V,
        (∀ z : V, z ∈ s ↔ z = a) ∧
        (∀ z : V, z ∈ t ↔ z = a ∨ z = b) ∧
        (∀ z : V, z ∈ p ↔ z = s ∨ z = t) := rfl

/-- `p : V` represents the Kuratowski ordered pair `{{a}, {a, b}}` relativized to `M : Set V`. -/
def RelKuratowskiPair (M : Set V) (p a b : V) : Prop :=
  ∃ s ∈ M, ∃ t ∈ M,
    (∀ z ∈ M, z ∈ s ↔ z = a) ∧
    (∀ z ∈ M, z ∈ t ↔ z = a ∨ z = b) ∧
    (∀ z ∈ M, z ∈ p ↔ z = s ∨ z = t)

theorem relKuratowskiPair_def (M : Set V) (p a b : V) :
    RelKuratowskiPair M p a b =
      ∃ s ∈ M, ∃ t ∈ M,
        (∀ z ∈ M, z ∈ s ↔ z = a) ∧
        (∀ z ∈ M, z ∈ t ↔ z = a ∨ z = b) ∧
        (∀ z ∈ M, z ∈ p ↔ z = s ∨ z = t) := rfl

@[grind =]
theorem relKuratowskiPair_iff {M : Set V} {p a b : V} :
    RelKuratowskiPair M p a b ↔
      ∃ s ∈ M, ∃ t ∈ M,
        (∀ z ∈ M, z ∈ s ↔ z = a) ∧
        (∀ z ∈ M, z ∈ t ↔ z = a ∨ z = b) ∧
        (∀ z ∈ M, z ∈ p ↔ z = s ∨ z = t) := Iff.rfl

/-- On `Set.univ`, relativized Kuratowski pairs coincide with ambient `IsKuratowskiPair`. -/
theorem relKuratowskiPair_univ_iff {p a b : V} :
    RelKuratowskiPair (univ : Set V) p a b ↔ IsKuratowskiPair p a b := by
  simp [RelKuratowskiPair, IsKuratowskiPair]

/-- On any transitive class `M`, relativized and ambient Kuratowski pairs coincide for elements of
`M`. -/
theorem relKuratowskiPair_iff_isKuratowskiPair {M : Set V} (hM : IsTransitiveClass M)
    {p a b : V} (hpM : p ∈ M) (haM : a ∈ M) (hbM : b ∈ M) :
    RelKuratowskiPair M p a b ↔ IsKuratowskiPair p a b := by
  constructor
  · rintro ⟨s, hsM, t, htM, hs, ht, hp⟩
    refine ⟨s, t,
      fun z ↦ ⟨fun hzs ↦ (hs z (hM hsM hzs)).mp hzs, fun hza ↦ (hs z (hza ▸ haM)).mpr hza⟩,
      fun z ↦ ⟨fun hzt ↦ (ht z (hM htM hzt)).mp hzt,
        fun hz ↦ (ht z (hz.elim (· ▸ haM) (· ▸ hbM))).mpr hz⟩,
      fun z ↦ ⟨fun hzp ↦ (hp z (hM hpM hzp)).mp hzp,
        fun hz ↦ (hp z (hz.elim (· ▸ hsM) (· ▸ htM))).mpr hz⟩⟩
  · rintro ⟨s, t, hs, ht, hp⟩
    exact ⟨s, hM hpM ((hp s).mpr (Or.inl rfl)), t, hM hpM ((hp t).mpr (Or.inr rfl)),
      fun z _ ↦ hs z, fun z _ ↦ ht z, fun z _ ↦ hp z⟩

/-- Relativized Axiom of Extensionality on a class `M : Set V`. -/
def SatisfiesExtensionality (M : Set V) : Prop :=
  ∀ x ∈ M, ∀ y ∈ M, (∀ z ∈ M, z ∈ x ↔ z ∈ y) → x = y

/-- Relativized Axiom of Empty Set on a class `M : Set V`. -/
def SatisfiesEmpty (M : Set V) : Prop :=
  ∃ e ∈ M, ∀ z ∈ M, z ∉ e

/-- Relativized Axiom of Pairing on a class `M : Set V`. -/
def SatisfiesPairing (M : Set V) : Prop :=
  ∀ x ∈ M, ∀ y ∈ M, ∃ p ∈ M, ∀ z ∈ M, z ∈ p ↔ z = x ∨ z = y

/-- Relativized Axiom of Union on a class `M : Set V`. -/
def SatisfiesUnion (M : Set V) : Prop :=
  ∀ x ∈ M, ∃ u ∈ M, ∀ z ∈ M, z ∈ u ↔ ∃ y ∈ M, y ∈ x ∧ z ∈ y

/-- Relativized Axiom of Powerset on a class `M : Set V`. -/
def SatisfiesPowerset (M : Set V) : Prop :=
  ∀ x ∈ M, ∃ p ∈ M, ∀ z ∈ M, z ∈ p ↔ ∀ w ∈ M, w ∈ z → w ∈ x

/-- Relativized Axiom of Infinity on a class `M : Set V`: there exists an inductive set in `M`
containing an empty set and closed under `x ↦ x ∪ {x}`. -/
def SatisfiesInfinity (M : Set V) : Prop :=
  ∃ I ∈ M,
    (∃ e ∈ M, e ∈ I ∧ ∀ z ∈ M, z ∉ e) ∧
    ∀ x ∈ M, x ∈ I → ∃ s ∈ M, s ∈ I ∧ ∀ z ∈ M, z ∈ s ↔ z ∈ x ∨ z = x

/-- Relativized Comprehension (Separation) schema on a class `M : Set V`. -/
def SatisfiesComprehension (M : Set V) : Prop :=
  ∀ a ∈ M, ∀ P : V → Prop, ∃ b ∈ M, ∀ z ∈ M, z ∈ b ↔ z ∈ a ∧ P z

/-- Relativized Replacement schema on a class `M : Set V`. -/
def SatisfiesReplacement (M : Set V) : Prop :=
  ∀ a ∈ M, ∀ F : V → V → Prop,
    (∀ x ∈ M, x ∈ a → ∀ y₁ ∈ M, ∀ y₂ ∈ M, F x y₁ → F x y₂ → y₁ = y₂) →
    ∃ b ∈ M, ∀ y ∈ M, y ∈ b ↔ ∃ x ∈ M, x ∈ a ∧ F x y

/-- A class `M : Set V` satisfies $\mathrm{ZF}^-$ (Zermelo–Fraenkel set theory without the Axiom
of Foundation). -/
structure SatisfiesZFMinus (M : Set V) : Prop where
  /-- Relativized Axiom of Extensionality on `M`. -/
  extensionality : SatisfiesExtensionality M
  /-- Relativized Axiom of Empty Set on `M`. -/
  empty : SatisfiesEmpty M
  /-- Relativized Axiom of Pairing on `M`. -/
  pairing : SatisfiesPairing M
  /-- Relativized Axiom of Union on `M`. -/
  union : SatisfiesUnion M
  /-- Relativized Axiom of Powerset on `M`. -/
  powerset : SatisfiesPowerset M
  /-- Relativized Axiom of Infinity on `M`. -/
  infinity : SatisfiesInfinity M
  /-- Relativized Comprehension (Separation) schema on `M`. -/
  comprehension : SatisfiesComprehension M
  /-- Relativized Replacement schema on `M`. -/
  replacement : SatisfiesReplacement M

theorem satisfiesZFMinus_iff {M : Set V} :
    SatisfiesZFMinus M ↔
      SatisfiesExtensionality M ∧ SatisfiesEmpty M ∧ SatisfiesPairing M ∧
      SatisfiesUnion M ∧ SatisfiesPowerset M ∧ SatisfiesInfinity M ∧
      SatisfiesComprehension M ∧ SatisfiesReplacement M :=
  ⟨fun h ↦ ⟨h.extensionality, h.empty, h.pairing, h.union, h.powerset, h.infinity, h.comprehension,
    h.replacement⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-- Relativized Axiom of Foundation (Regularity) on a class `M : Set V`. -/
def SatisfiesFoundation (M : Set V) : Prop :=
  ∀ x ∈ M, (∃ y ∈ M, y ∈ x) → ∃ y ∈ M, y ∈ x ∧ ∀ z ∈ M, z ∈ y → z ∉ x

theorem satisfiesFoundation_def (M : Set V) :
    SatisfiesFoundation M =
      ∀ x ∈ M, (∃ y ∈ M, y ∈ x) → ∃ y ∈ M, y ∈ x ∧ ∀ z ∈ M, z ∈ y → z ∉ x :=
  rfl

/-- Relativized Axiom of Choice on a class `M : Set V`: every family `x ∈ M` of nonempty sets
admits a choice function `f ∈ M` encoded as a set of relativized Kuratowski ordered pairs `⟨y, z⟩`
with `y ∈ x` and `z ∈ y`. -/
def SatisfiesAC (M : Set V) : Prop :=
  ∀ x ∈ M, (∀ y ∈ M, y ∈ x → ∃ z ∈ M, z ∈ y) →
    ∃ f ∈ M,
      (∀ p ∈ M, p ∈ f → ∃ y ∈ M, y ∈ x ∧ ∃ z ∈ M, z ∈ y ∧ RelKuratowskiPair M p y z) ∧
      (∀ y ∈ M, y ∈ x → ∃ z ∈ M, z ∈ y ∧ ∃ p ∈ M, p ∈ f ∧ RelKuratowskiPair M p y z) ∧
      (∀ y ∈ M, ∀ z₁ ∈ M, ∀ z₂ ∈ M, ∀ p₁ ∈ M, ∀ p₂ ∈ M,
        p₁ ∈ f → p₂ ∈ f → RelKuratowskiPair M p₁ y z₁ → RelKuratowskiPair M p₂ y z₂ → z₁ = z₂)

theorem satisfiesAC_def (M : Set V) :
    SatisfiesAC M =
      ∀ x ∈ M, (∀ y ∈ M, y ∈ x → ∃ z ∈ M, z ∈ y) →
        ∃ f ∈ M,
          (∀ p ∈ M, p ∈ f → ∃ y ∈ M, y ∈ x ∧ ∃ z ∈ M, z ∈ y ∧ RelKuratowskiPair M p y z) ∧
          (∀ y ∈ M, y ∈ x → ∃ z ∈ M, z ∈ y ∧ ∃ p ∈ M, p ∈ f ∧ RelKuratowskiPair M p y z) ∧
          (∀ y ∈ M, ∀ z₁ ∈ M, ∀ z₂ ∈ M, ∀ p₁ ∈ M, ∀ p₂ ∈ M,
            p₁ ∈ f → p₂ ∈ f →
              RelKuratowskiPair M p₁ y z₁ → RelKuratowskiPair M p₂ y z₂ → z₁ = z₂) :=
  rfl

end Axioms

/-! ### Internal operations, transitive closures, and internal ordinals in a $\mathrm{ZF}^-$
universe -/

section InternalZFMinus

variable {V : Type u} [Membership V V] (hV : SatisfiesZFMinus (univ : Set V))

include hV in
/-- Ambient extensionality in a $\mathrm{ZF}^-$ universe `V`. -/
theorem ext_univ {x y : V} (h : ∀ z : V, z ∈ x ↔ z ∈ y) : x = y :=
  hV.extensionality x trivial y trivial fun z _ ↦ h z

/-- The unique empty set in a $\mathrm{ZF}^-$ universe `V`. -/
noncomputable def emptySet : V :=
  Classical.choose hV.empty

/-- No element belongs to `emptySet hV`. -/
theorem notMem_emptySet (z : V) : z ∉ emptySet hV :=
  (Classical.choose_spec hV.empty).2 z trivial

/-- The unordered pair `{x, y}` in a $\mathrm{ZF}^-$ universe `V`. -/
noncomputable def pairSet (x y : V) : V :=
  Classical.choose (hV.pairing x trivial y trivial)

@[simp]
theorem mem_pairSet_iff {x y z : V} : z ∈ pairSet hV x y ↔ z = x ∨ z = y :=
  (Classical.choose_spec (hV.pairing x trivial y trivial)).2 z trivial

/-- The singleton `{x}` in a $\mathrm{ZF}^-$ universe `V`. -/
noncomputable def singletonSet (x : V) : V :=
  pairSet hV x x

@[simp]
theorem mem_singletonSet_iff {x z : V} : z ∈ singletonSet hV x ↔ z = x := by
  simp [singletonSet]

/-- The union `⋃ x` in a $\mathrm{ZF}^-$ universe `V`. -/
noncomputable def sUnionSet (x : V) : V :=
  Classical.choose (hV.union x trivial)

@[simp]
theorem mem_sUnionSet_iff {x z : V} : z ∈ sUnionSet hV x ↔ ∃ y : V, y ∈ x ∧ z ∈ y := by
  simpa [sUnionSet] using (Classical.choose_spec (hV.union x trivial)).2 z trivial

/-- The binary union `x ∪ y` in a $\mathrm{ZF}^-$ universe `V`. -/
noncomputable def unionSet (x y : V) : V :=
  sUnionSet hV (pairSet hV x y)

@[simp]
theorem mem_unionSet_iff {x y z : V} : z ∈ unionSet hV x y ↔ z ∈ x ∨ z ∈ y := by
  simp [unionSet]

/-- The successor `x ∪ {x}` in a $\mathrm{ZF}^-$ universe `V`. -/
noncomputable def succSet (x : V) : V :=
  unionSet hV x (singletonSet hV x)

@[simp]
theorem mem_succSet_iff {x z : V} : z ∈ succSet hV x ↔ z ∈ x ∨ z = x := by
  simp [succSet]

/-- The powerset $\mathcal{P}(x)$ in a $\mathrm{ZF}^-$ universe `V`. -/
noncomputable def powersetSet (x : V) : V :=
  Classical.choose (hV.powerset x trivial)

@[simp]
theorem mem_powersetSet_iff {x z : V} : z ∈ powersetSet hV x ↔ ∀ w : V, w ∈ z → w ∈ x := by
  simpa [powersetSet] using (Classical.choose_spec (hV.powerset x trivial)).2 z trivial

/-- Separation `{z ∈ a | P z}` in a $\mathrm{ZF}^-$ universe `V`. -/
noncomputable def sepSet (a : V) (P : V → Prop) : V :=
  Classical.choose (hV.comprehension a trivial P)

@[simp]
theorem mem_sepSet_iff {a : V} {P : V → Prop} {z : V} : z ∈ sepSet hV a P ↔ z ∈ a ∧ P z :=
  (Classical.choose_spec (hV.comprehension a trivial P)).2 z trivial

/-- Functional image `{f x | x ∈ a}` in a $\mathrm{ZF}^-$ universe `V`, constructed via
Replacement. -/
noncomputable def imageSet (a : V) (f : V → V) : V :=
  Classical.choose (hV.replacement a trivial (fun x y ↦ y = f x)
    fun _ _ _ _ _ _ _ h1 h2 ↦ h1.trans h2.symm)

@[simp]
theorem mem_imageSet_iff {a : V} {f : V → V} {y : V} :
    y ∈ imageSet hV a f ↔ ∃ x : V, x ∈ a ∧ f x = y := by
  have h := (Classical.choose_spec (hV.replacement a trivial (fun x y ↦ y = f x)
    fun _ _ _ _ _ _ _ h1 h2 ↦ h1.trans h2.symm)).2 y trivial
  simpa [imageSet, eq_comm] using h

/-- The Kuratowski ordered pair `{{a}, {a, b}}` inside `V`. -/
noncomputable def kuratowskiPair (a b : V) : V :=
  pairSet hV (singletonSet hV a) (pairSet hV a b)

/-- `kuratowskiPair hV a b` satisfies the ambient Kuratowski ordered-pair predicate. -/
theorem isKuratowskiPair_kuratowskiPair (a b : V) :
    IsKuratowskiPair (kuratowskiPair hV a b) a b :=
  ⟨singletonSet hV a, pairSet hV a b,
    fun _ ↦ mem_singletonSet_iff hV,
    fun _ ↦ mem_pairSet_iff hV,
    fun _ ↦ mem_pairSet_iff hV⟩

theorem isKuratowskiPair_iff_eq {p a b : V} :
    IsKuratowskiPair p a b ↔ p = kuratowskiPair hV a b := by
  constructor
  · rintro ⟨s, t, hs, ht, hp⟩
    have hs_eq : s = singletonSet hV a := ext_univ hV fun z ↦ by simp [hs]
    have ht_eq : t = pairSet hV a b := ext_univ hV fun z ↦ by simp [ht]
    exact ext_univ hV fun z ↦ by simp [hp, hs_eq, ht_eq, kuratowskiPair]
  · rintro rfl
    exact isKuratowskiPair_kuratowskiPair hV a b

/-- The finite von Neumann numerals embedded into a $\mathrm{ZF}^-$ universe `V`. -/
noncomputable def natEmbed : ℕ → V
  | 0 => emptySet hV
  | n + 1 => succSet hV (natEmbed n)

theorem mem_natEmbed_iff : ∀ {n : ℕ} {z : V}, z ∈ natEmbed hV n ↔ ∃ k < n, z = natEmbed hV k
  | 0, z => by
    simp only [natEmbed, Nat.not_lt_zero, false_and, exists_false, iff_false]
    exact notMem_emptySet hV z
  | n + 1, z => by
    rw [natEmbed, mem_succSet_iff, mem_natEmbed_iff]
    constructor
    · rintro (⟨k, hkn, rfl⟩ | rfl)
      · exact ⟨k, Nat.lt_succ_of_lt hkn, rfl⟩
      · exact ⟨n, Nat.lt_succ_self n, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact Or.inl ⟨k, hlt, rfl⟩
      · exact Or.inr rfl

private theorem natEmbed_ne_and_notMem :
    ∀ n : ℕ, (∀ k < n, natEmbed hV k ≠ natEmbed hV n) ∧ natEmbed hV n ∉ natEmbed hV n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hne : ∀ k < n, natEmbed hV k ≠ natEmbed hV n := by
      intro k hkn heq
      have hmem : natEmbed hV k ∈ natEmbed hV n := (mem_natEmbed_iff hV).mpr ⟨k, hkn, rfl⟩
      rw [← heq] at hmem
      exact (ih k hkn).2 hmem
    refine ⟨hne, fun hself ↦ ?_⟩
    obtain ⟨k, hkn, heq⟩ := (mem_natEmbed_iff hV).mp hself
    exact hne k hkn heq.symm

/-- The embedding `natEmbed hV : ℕ → V` of finite von Neumann numerals is injective without assuming
ambient Foundation. -/
theorem natEmbed_injective : Function.Injective (natEmbed hV) := by
  intro m n h
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exact ((natEmbed_ne_and_notMem hV n).1 m hlt h).elim
  · rfl
  · exact ((natEmbed_ne_and_notMem hV m).1 n hgt h.symm).elim

/-- The least inductive set $\omega$ in a $\mathrm{ZF}^-$ universe `V`. -/
noncomputable def omegaSet : V :=
  let I := Classical.choose hV.infinity
  sepSet hV I fun x ↦ ∀ J : V, emptySet hV ∈ J → (∀ y : V, y ∈ J → succSet hV y ∈ J) → x ∈ J

/-- The empty set belongs to `omegaSet hV`. -/
theorem emptySet_mem_omegaSet : emptySet hV ∈ omegaSet hV := by
  have hI := Classical.choose_spec hV.infinity
  obtain ⟨e, -, heI, he_empty⟩ := hI.2.1
  have he_eq : e = emptySet hV := ext_univ hV fun z ↦ by
    simp only [notMem_emptySet, iff_false]
    exact he_empty z trivial
  rw [omegaSet, mem_sepSet_iff]
  exact ⟨he_eq ▸ heI, fun _ h0 _ ↦ h0⟩

/-- `omegaSet hV` is closed under the von Neumann successor `succSet hV`. -/
theorem succSet_mem_omegaSet {x : V} (hx : x ∈ omegaSet hV) : succSet hV x ∈ omegaSet hV := by
  have hI := Classical.choose_spec hV.infinity
  rw [omegaSet, mem_sepSet_iff] at hx ⊢
  refine ⟨?_, fun J h0 hstep ↦ hstep x (hx.2 J h0 hstep)⟩
  obtain ⟨s, -, hsI, hs_mem⟩ := hI.2.2 x trivial hx.1
  have hs_eq : s = succSet hV x := ext_univ hV fun z ↦ by
    simpa [mem_succSet_iff] using hs_mem z trivial
  exact hs_eq ▸ hsI

/-- Induction principle on the least inductive set `omegaSet hV`. -/
theorem omegaSet_induction {P : V → Prop} (h0 : P (emptySet hV))
    (hstep : ∀ x : V, x ∈ omegaSet hV → P x → P (succSet hV x)) :
    ∀ x : V, x ∈ omegaSet hV → P x := by
  intro x hx
  let J := sepSet hV (omegaSet hV) P
  have hxJ : x ∈ J := by
    have hmem := (mem_sepSet_iff hV).mp hx
    refine hmem.2 J ?_ ?_
    · exact (mem_sepSet_iff hV).mpr ⟨emptySet_mem_omegaSet hV, h0⟩
    · intro y hyJ
      obtain ⟨hy_om, hyP⟩ := (mem_sepSet_iff hV).mp hyJ
      exact (mem_sepSet_iff hV).mpr ⟨succSet_mem_omegaSet hV hy_om, hstep y hy_om hyP⟩
  exact ((mem_sepSet_iff hV).mp hxJ).2

/-- Every embedded natural number `natEmbed hV n` belongs to `omegaSet hV`. -/
theorem natEmbed_mem_omegaSet : ∀ n : ℕ, natEmbed hV n ∈ omegaSet hV
  | 0 => emptySet_mem_omegaSet hV
  | n + 1 => succSet_mem_omegaSet hV (natEmbed_mem_omegaSet n)

/-- Iterated union $U^n(A)$ used to form the transitive closure $\mathrm{trcl}(A)$ in `V`. -/
noncomputable def iterUnion (A : V) : ℕ → V
  | 0 => A
  | n + 1 => sUnionSet hV (iterUnion A n)

/-- The transitive closure $\mathrm{trcl}(A) = \bigcup_{n < \omega} \bigcup^n A$ inside a
$\mathrm{ZF}^-$ universe `V`. -/
noncomputable def trcl (A : V) : V :=
  sUnionSet hV (imageSet hV (omegaSet hV) fun x ↦
    @dite _ (∃ n : ℕ, x = natEmbed hV n) (Classical.dec _)
      (fun h ↦ iterUnion hV A (Classical.choose h))
      (fun _ ↦ emptySet hV))

theorem mem_trcl_iff {A z : V} : z ∈ trcl hV A ↔ ∃ n : ℕ, z ∈ iterUnion hV A n := by
  rw [trcl, mem_sUnionSet_iff]
  constructor
  · rintro ⟨y, hy, hzy⟩
    obtain ⟨x, -, rfl⟩ := (mem_imageSet_iff hV).mp hy
    by_cases h : ∃ n : ℕ, x = natEmbed hV n
    · rw [dite_eq_left h] at hzy
      exact ⟨Classical.choose h, hzy⟩
    · rw [dite_eq_right h] at hzy
      exact (notMem_emptySet hV z hzy).elim
  · rintro ⟨n, hzn⟩
    have hex : ∃ k : ℕ, natEmbed hV n = natEmbed hV k := ⟨n, rfl⟩
    have hch : Classical.choose hex = n := natEmbed_injective hV (Classical.choose_spec hex).symm
    refine ⟨iterUnion hV A n, (mem_imageSet_iff hV).mpr
      ⟨natEmbed hV n, natEmbed_mem_omegaSet hV n, by simp [hch]⟩, hzn⟩

/-- Every element of `A` belongs to `trcl hV A`. -/
theorem mem_trcl_of_mem {A z : V} (hz : z ∈ A) : z ∈ trcl hV A :=
  (mem_trcl_iff hV).mpr ⟨0, hz⟩

/-- The transitive closure `trcl hV A` is a transitive set in `V`. -/
theorem isTransitiveSet_trcl (A : V) : IsTransitiveSet (trcl hV A) := by
  intro x y hx hyx
  obtain ⟨n, hxn⟩ := (mem_trcl_iff hV).mp hx
  exact (mem_trcl_iff hV).mpr ⟨n + 1, (mem_sUnionSet_iff hV).mpr ⟨x, hxn, hyx⟩⟩

/-- Any transitive set `A` equals its own transitive closure `trcl hV A`. -/
theorem trcl_eq_self_of_isTransitiveSet {A : V} (hA : IsTransitiveSet A) : trcl hV A = A := by
  apply ext_univ hV
  intro z
  rw [mem_trcl_iff]
  refine ⟨?_, fun hz ↦ ⟨0, hz⟩⟩
  rintro ⟨n, hzn⟩
  induction n generalizing z with
  | zero => exact hzn
  | succ n ih =>
    obtain ⟨y, hyn, hzy⟩ := (mem_sUnionSet_iff hV).mp hzn
    exact hA (ih y hyn) hzy

/-- The transitive closure of the empty set is empty. -/
theorem trcl_emptySet : trcl hV (emptySet hV) = emptySet hV :=
  trcl_eq_self_of_isTransitiveSet hV fun _ _ hy _ ↦ (notMem_emptySet hV _ hy).elim

/-- An element `α : V` is an *internal von Neumann ordinal* if it is transitive, strictly
connected by `∈`, and well-founded with respect to `∈`. -/
def IsInternalOrdinal (α : V) : Prop :=
  IsTransitiveSet α ∧
    (∀ x : V, x ∈ α → ∀ y : V, y ∈ α → x ∈ y ∨ x = y ∨ y ∈ x) ∧
    ∀ P : V → Prop, (∃ x : V, x ∈ α ∧ P x) → ∃ m : V, m ∈ α ∧ P m ∧ ∀ z : V, z ∈ α → z ∈ m → ¬ P z

/-- The empty set is an internal von Neumann ordinal. -/
theorem isInternalOrdinal_emptySet : IsInternalOrdinal (emptySet hV) :=
  ⟨fun _ _ h ↦ (notMem_emptySet hV _ h).elim,
   fun _ h ↦ (notMem_emptySet hV _ h).elim,
   fun _ ⟨_, h, _⟩ ↦ (notMem_emptySet hV _ h).elim⟩

/-- No internal von Neumann ordinal is a member of itself. -/
theorem IsInternalOrdinal.notMem_self {α : V} (hα : IsInternalOrdinal α) : α ∉ α := by
  intro hself
  obtain ⟨m, hmα, hmeq, hmin⟩ := hα.2.2 (fun x ↦ x = α) ⟨α, hself, rfl⟩
  subst hmeq
  exact hmin m hmα hmα rfl

/-- Every element of an internal von Neumann ordinal is an internal von Neumann ordinal. -/
theorem IsInternalOrdinal.mem_isInternalOrdinal {α β : V} (hα : IsInternalOrdinal α)
    (hβα : β ∈ α) : IsInternalOrdinal β := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxβ hyx
    have hxα : x ∈ α := hα.1 hβα hxβ
    have hyα : y ∈ α := hα.1 hxα hyx
    rcases hα.2.1 y hyα β hβα with hyβ | rfl | hβy
    · exact hyβ
    · obtain ⟨m, hmα, hmP, hmin⟩ := hα.2.2 (fun z ↦ z = x ∨ z = y) ⟨x, hxα, Or.inl rfl⟩
      rcases hmP with rfl | rfl
      · exact (hmin y hyα hyx (Or.inr rfl)).elim
      · exact (hmin x hxα hxβ (Or.inl rfl)).elim
    · obtain ⟨m, hmα, hmP, hmin⟩ :=
        hα.2.2 (fun z ↦ z = x ∨ z = y ∨ z = β) ⟨x, hxα, Or.inl rfl⟩
      rcases hmP with rfl | rfl | rfl
      · exact (hmin y hyα hyx (Or.inr (Or.inl rfl))).elim
      · exact (hmin β hβα hβy (Or.inr (Or.inr rfl))).elim
      · exact (hmin x hxα hxβ (Or.inl rfl)).elim
  · intro x hx y hy
    exact hα.2.1 x (hα.1 hβα hx) y (hα.1 hβα hy)
  · intro P ⟨x, hxβ, hPx⟩
    obtain ⟨m, hmα, ⟨hmβ, hPm⟩, hmin⟩ :=
      hα.2.2 (fun z ↦ z ∈ β ∧ P z) ⟨x, hα.1 hβα hxβ, hxβ, hPx⟩
    exact ⟨m, hmβ, hPm, fun z hzβ hzm hPz ↦ hmin z (hα.1 hβα hzβ) hzm ⟨hzβ, hPz⟩⟩

/-- The successor of an internal von Neumann ordinal is an internal von Neumann ordinal. -/
theorem isInternalOrdinal_succSet {α : V} (hα : IsInternalOrdinal α) :
    IsInternalOrdinal (succSet hV α) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hx hyx
    rw [mem_succSet_iff] at hx ⊢
    rcases hx with hxα | rfl
    · exact Or.inl (hα.1 hxα hyx)
    · exact Or.inl hyx
  · intro x hx y hy
    rw [mem_succSet_iff] at hx hy
    rcases hx with hxα | rfl
    · rcases hy with hyα | rfl
      · exact hα.2.1 x hxα y hyα
      · exact Or.inl hxα
    · rcases hy with hyα | rfl
      · exact Or.inr (Or.inr hyα)
      · exact Or.inr (Or.inl rfl)
  · intro P ⟨x, hx, hPx⟩
    by_cases hex : ∃ y : V, y ∈ α ∧ P y
    · obtain ⟨m, hmα, hPm, hmin⟩ := hα.2.2 P hex
      refine ⟨m, (mem_succSet_iff hV).mpr (Or.inl hmα), hPm, fun z hz hzm ↦ ?_⟩
      rcases (mem_succSet_iff hV).mp hz with hzα | rfl
      · exact hmin z hzα hzm
      · exact (hα.notMem_self (hα.1 hmα hzm)).elim
    · push Not at hex
      rcases (mem_succSet_iff hV).mp hx with hxα | hxα
      · exact (hex x hxα hPx).elim
      · refine ⟨α, (mem_succSet_iff hV).mpr (Or.inr rfl), hxα ▸ hPx, fun z _ hzα ↦ hex z hzα⟩

include hV in
private theorem internalOrdinal_mem_of_ssubset {α β : V} (hα : IsInternalOrdinal α)
    (hβ : IsInternalOrdinal β) (hsub : ∀ x : V, x ∈ α → x ∈ β)
    (hne : ∃ y : V, y ∈ β ∧ y ∉ α) : α ∈ β := by
  obtain ⟨m, hmβ, hmα, hmin⟩ := hβ.2.2 (fun y ↦ y ∉ α) hne
  have hm_eq : m = α := ext_univ hV fun z ↦
    ⟨fun hzm ↦ by_contra fun hzα ↦ hmin z (hβ.1 hmβ hzm) hzm hzα,
     fun hzα ↦ (hβ.2.1 z (hsub z hzα) m hmβ).elim id fun h ↦
       h.elim (fun hzm ↦ (hmα (hzm ▸ hzα)).elim) (fun hmz ↦ (hmα (hα.1 hzα hmz)).elim)⟩
  exact hm_eq ▸ hmβ

include hV in
/-- Trichotomy of membership on internal von Neumann ordinals. -/
theorem internalOrdinal_trichotomy {α β : V} (hα : IsInternalOrdinal α)
    (hβ : IsInternalOrdinal β) : α ∈ β ∨ α = β ∨ β ∈ α := by
  by_cases hαβ : ∀ x : V, x ∈ α → x ∈ β
  · by_cases hβα : ∀ y : V, y ∈ β → y ∈ α
    · exact Or.inr (Or.inl (ext_univ hV fun z ↦ ⟨hαβ z, hβα z⟩))
    · push Not at hβα
      exact Or.inl (internalOrdinal_mem_of_ssubset hV hα hβ hαβ hβα)
  · push Not at hαβ
    obtain ⟨m, hmα, hmβ, hmin⟩ := hα.2.2 (fun x ↦ x ∉ β) hαβ
    have hm_sub : ∀ z : V, z ∈ m → z ∈ β :=
      fun z hzm ↦ by_contra fun hzβ ↦ hmin z (hα.1 hmα hzm) hzm hzβ
    by_cases hβm : ∀ y : V, y ∈ β → y ∈ m
    · exact Or.inr (Or.inr ((ext_univ hV fun z ↦ ⟨hm_sub z, hβm z⟩) ▸ hmα))
    · push Not at hβm
      exact (hmβ (internalOrdinal_mem_of_ssubset hV (hα.mem_isInternalOrdinal hmα) hβ
        hm_sub hβm)).elim

/-- The union of any set of internal von Neumann ordinals is an internal von Neumann ordinal. -/
theorem isInternalOrdinal_sUnionSet {s : V} (hs : ∀ α : V, α ∈ s → IsInternalOrdinal α) :
    IsInternalOrdinal (sUnionSet hV s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hx hyx
    obtain ⟨α, hαs, hxα⟩ := (mem_sUnionSet_iff hV).mp hx
    exact (mem_sUnionSet_iff hV).mpr ⟨α, hαs, (hs α hαs).1 hxα hyx⟩
  · intro x hx y hy
    obtain ⟨α, hαs, hxα⟩ := (mem_sUnionSet_iff hV).mp hx
    obtain ⟨β, hβs, hyβ⟩ := (mem_sUnionSet_iff hV).mp hy
    exact internalOrdinal_trichotomy hV
      ((hs α hαs).mem_isInternalOrdinal hxα) ((hs β hβs).mem_isInternalOrdinal hyβ)
  · intro P ⟨x, hx, hPx⟩
    obtain ⟨α, hαs, hxα⟩ := (mem_sUnionSet_iff hV).mp hx
    obtain ⟨m, hmα, hPm, hmin⟩ := (hs α hαs).2.2 P ⟨x, hxα, hPx⟩
    exact ⟨m, (mem_sUnionSet_iff hV).mpr ⟨α, hαs, hmα⟩, hPm,
      fun z _ hzm ↦ hmin z ((hs α hαs).1 hmα hzm) hzm⟩

/-- The least inductive set `omegaSet hV` is an internal von Neumann ordinal. -/
theorem isInternalOrdinal_omegaSet : IsInternalOrdinal (omegaSet hV) := by
  have hall_ord : ∀ x : V, x ∈ omegaSet hV → IsInternalOrdinal x :=
    omegaSet_induction hV (isInternalOrdinal_emptySet hV)
      fun _ _ ih ↦ isInternalOrdinal_succSet hV ih
  have htrans : IsTransitiveSet (omegaSet hV) := by
    intro x y hx hy
    exact omegaSet_induction hV (P := fun a ↦ ∀ b : V, b ∈ a → b ∈ omegaSet hV)
      (fun _ h ↦ (notMem_emptySet hV _ h).elim)
      (fun a ha ih b hb ↦ ((mem_succSet_iff hV).mp hb).elim (ih b) (· ▸ ha)) x hx y hy
  refine ⟨htrans, fun x hx y hy ↦ internalOrdinal_trichotomy hV (hall_ord x hx) (hall_ord y hy),
    fun P ⟨x, hx, hPx⟩ ↦ ?_⟩
  by_cases hex : ∃ y : V, y ∈ x ∧ P y
  · obtain ⟨m, hmx, hPm, hmin⟩ := (hall_ord x hx).2.2 P hex
    exact ⟨m, htrans hx hmx, hPm, fun z _ hzm ↦ hmin z ((hall_ord x hx).1 hmx hzm) hzm⟩
  · push Not at hex
    exact ⟨x, hx, hPx, fun z _ hzx ↦ hex z hzx⟩

/-- External well-foundedness of `(· ∈ ·)` on internal ordinals of `V`. -/
theorem wf_internalOrdinal :
    WellFounded (fun α β : {x : V // IsInternalOrdinal x} ↦ α.val ∈ β.val) := by
  refine ⟨fun ⟨α, hα⟩ ↦ ?_⟩
  have hbelow : ∀ β : V, ∀ hβα : β ∈ α,
      Acc (fun a b : {x : V // IsInternalOrdinal x} ↦ a.val ∈ b.val)
        ⟨β, hα.mem_isInternalOrdinal hβα⟩ := by
    by_contra hnot
    push Not at hnot
    obtain ⟨m, hmα, hm_nacc, hmin⟩ := hα.2.2
      (fun β ↦ ∃ hβ : IsInternalOrdinal β,
        ¬ Acc (fun a b : {x : V // IsInternalOrdinal x} ↦ a.val ∈ b.val) ⟨β, hβ⟩)
      (let ⟨β, hβα, hna⟩ := hnot; ⟨β, hβα, hα.mem_isInternalOrdinal hβα, hna⟩)
    obtain ⟨hm_ord, hm_na⟩ := hm_nacc
    apply hm_na
    refine Acc.intro _ fun ⟨z, hz_ord⟩ hzm ↦ ?_
    by_contra hz_na
    exact hmin z (hα.1 hmα hzm) hzm ⟨hz_ord, hz_na⟩
  exact Acc.intro _ fun ⟨β, hβ⟩ hβα ↦ hbelow β hβα

/-- Every nonempty class of internal ordinals has an `∈`-least element. -/
theorem exists_min_internalOrdinal {P : V → Prop}
    (hex : ∃ α : V, IsInternalOrdinal α ∧ P α) :
    ∃ α : V, IsInternalOrdinal α ∧ P α ∧ ∀ β : V, IsInternalOrdinal β → β ∈ α → ¬ P β := by
  obtain ⟨α, hα, hPα⟩ := hex
  by_cases hlt : ∃ β : V, β ∈ α ∧ P β
  · obtain ⟨m, hmα, hPm, hmin⟩ := hα.2.2 P hlt
    exact ⟨m, hα.mem_isInternalOrdinal hmα, hPm, fun β _ hβm ↦ hmin β (hα.1 hmα hβm) hβm⟩
  · push Not at hlt
    exact ⟨α, hα, hPα, fun β _ hβα ↦ hlt β hβα⟩

end InternalZFMinus

/-! ### The relative cumulative hierarchy $R(\alpha, A)$ and $\mathbf{WF}(A)$ -/

section RelativeStages

variable {V : Type u} [Membership V V] (hV : SatisfiesZFMinus (univ : Set V))

/-- The relative cumulative stage $R(\alpha, A)$ for an internal ordinal $\alpha$ in `V`:
$R(\alpha, A) = \mathrm{trcl}(A) \cup \bigcup_{\beta \in \alpha} \mathcal{P}(R(\beta, A))$
(defaulting to $\emptyset$ for non-ordinals). -/
noncomputable def relStage (A α : V) : V :=
  @dite _ (IsInternalOrdinal α) (Classical.dec _)
    (fun hα ↦ (wf_internalOrdinal (V := V)).fix (fun γ f ↦
      unionSet hV (trcl hV A)
        (sUnionSet hV (imageSet hV γ.val fun β ↦
          @dite _ (β ∈ γ.val) (Classical.dec _)
            (fun hβ ↦ powersetSet hV (f ⟨β, γ.property.mem_isInternalOrdinal hβ⟩ hβ))
            (fun _ ↦ emptySet hV)))) ⟨α, hα⟩)
    (fun _ ↦ emptySet hV)

theorem mem_relStage_iff {A α x : V} (hα : IsInternalOrdinal α) :
    x ∈ relStage hV A α ↔
      x ∈ trcl hV A ∨ ∃ β : V, β ∈ α ∧ ∀ w : V, w ∈ x → w ∈ relStage hV A β := by
  have hstep : relStage hV A α =
      unionSet hV (trcl hV A)
        (sUnionSet hV (imageSet hV α fun β ↦
          @dite _ (β ∈ α) (Classical.dec _)
            (fun hβ ↦ powersetSet hV (relStage hV A β))
            (fun _ ↦ emptySet hV))) := by
    rw [relStage, dite_eq_left hα, WellFounded.fix_eq]
    congr 2
    apply ext_univ hV
    intro p
    simp only [mem_imageSet_iff]
    refine exists_congr fun β ↦ and_congr_right fun hβα ↦ ?_
    have hβ : IsInternalOrdinal β := hα.mem_isInternalOrdinal hβα
    simp only [dite_eq_left hβα]
    rw [relStage, dite_eq_left hβ]
  rw [hstep, mem_unionSet_iff, mem_sUnionSet_iff]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨p, hp, hxp⟩
    obtain ⟨β, hβα, rfl⟩ := (mem_imageSet_iff hV).mp hp
    simp only [dite_eq_left hβα, mem_powersetSet_iff] at hxp
    exact ⟨β, hβα, hxp⟩
  · rintro ⟨β, hβα, hsub⟩
    exact ⟨powersetSet hV (relStage hV A β),
      (mem_imageSet_iff hV).mpr ⟨β, hβα, by simp [dite_eq_left hβα]⟩,
      (mem_powersetSet_iff hV).mpr hsub⟩

/-- Base stage equation: $R(0, A) = \mathrm{trcl}(A)$. -/
theorem relStage_zero (A : V) : relStage hV A (emptySet hV) = trcl hV A := by
  apply ext_univ hV
  intro x
  rw [mem_relStage_iff hV (isInternalOrdinal_emptySet hV)]
  simp only [notMem_emptySet, false_and, exists_false, or_false]

/-- Monotonicity (inclusion) of relative stages: $\beta \in \alpha$ implies
$R(\beta, A) \subseteq R(\alpha, A)$. -/
theorem relStage_mono_of_mem {A α β : V} (hα : IsInternalOrdinal α) (hβα : β ∈ α) :
    ∀ x : V, x ∈ relStage hV A β → x ∈ relStage hV A α := by
  intro x hx
  have hβ : IsInternalOrdinal β := hα.mem_isInternalOrdinal hβα
  rw [mem_relStage_iff hV hβ] at hx
  rw [mem_relStage_iff hV hα]
  rcases hx with htr | ⟨γ, hγβ, hsub⟩
  · exact Or.inl htr
  · exact Or.inr ⟨γ, hα.1 hβα hγβ, hsub⟩

/-- Strict stage membership: $\beta \in \alpha$ implies $R(\beta, A) \in R(\alpha, A)$. -/
theorem relStage_mem_of_mem {A α β : V} (hα : IsInternalOrdinal α) (hβα : β ∈ α) :
    relStage hV A β ∈ relStage hV A α :=
  (mem_relStage_iff hV hα).mpr (Or.inr ⟨β, hβα, fun _ hw ↦ hw⟩)

/-- Every relative stage $R(\alpha, A)$ is a transitive set in `V`. -/
theorem isTransitiveSet_relStage (A : V) {α : V} (hα : IsInternalOrdinal α) :
    IsTransitiveSet (relStage hV A α) := by
  intro x y hx hyx
  rcases (mem_relStage_iff hV hα).mp hx with htr | ⟨β, hβα, hsub⟩
  · exact (mem_relStage_iff hV hα).mpr (Or.inl (isTransitiveSet_trcl hV A htr hyx))
  · exact relStage_mono_of_mem hV hα hβα y (hsub y hyx)

/-- Any set whose elements all lie in $R(\alpha, A)$ belongs to the next stage
$R(\alpha + 1, A)$. -/
theorem mem_relStage_succ_of_subset {A α x : V} (hα : IsInternalOrdinal α)
    (hsub : ∀ w : V, w ∈ x → w ∈ relStage hV A α) :
    x ∈ relStage hV A (succSet hV α) := by
  rw [mem_relStage_iff hV (isInternalOrdinal_succSet hV hα)]
  exact Or.inr ⟨α, (mem_succSet_iff hV).mpr (Or.inr rfl), hsub⟩

/-- Successor stage equation: $R(\alpha + 1, A) = \mathcal{P}(R(\alpha, A))$. -/
theorem relStage_succ (A : V) {α : V} (hα : IsInternalOrdinal α) :
    relStage hV A (succSet hV α) = powersetSet hV (relStage hV A α) := by
  apply ext_univ hV
  intro x
  rw [mem_relStage_iff hV (isInternalOrdinal_succSet hV hα), mem_powersetSet_iff]
  constructor
  · rintro (htr | ⟨β, hβs, hsub⟩)
    · intro w hw
      exact (mem_relStage_iff hV hα).mpr (Or.inl (isTransitiveSet_trcl hV A htr hw))
    · rcases (mem_succSet_iff hV).mp hβs with hβα | rfl
      · exact fun w hw ↦ relStage_mono_of_mem hV hα hβα w (hsub w hw)
      · exact hsub
  · intro hsub
    exact Or.inr ⟨α, (mem_succSet_iff hV).mpr (Or.inr rfl), hsub⟩

/-- Limit stage equation: for any nonzero limit internal ordinal $\lambda$,
$R(\lambda, A) = \bigcup_{\beta \in \lambda} R(\beta, A)$. -/
theorem relStage_limit (A : V) {lam : V} (hlam : IsInternalOrdinal lam)
    (hne : ∃ β : V, β ∈ lam) (hlim : ∀ β : V, β ∈ lam → succSet hV β ∈ lam) :
    ∀ x : V, x ∈ relStage hV A lam ↔ ∃ β : V, β ∈ lam ∧ x ∈ relStage hV A β := by
  intro x
  constructor
  · intro hx
    rcases (mem_relStage_iff hV hlam).mp hx with htr | ⟨β, hβlam, hsub⟩
    · obtain ⟨β₀, hβ₀⟩ := hne
      exact ⟨β₀, hβ₀, (mem_relStage_iff hV (hlam.mem_isInternalOrdinal hβ₀)).mpr (Or.inl htr)⟩
    · refine ⟨succSet hV β, hlim β hβlam, ?_⟩
      exact mem_relStage_succ_of_subset hV (hlam.mem_isInternalOrdinal hβlam) hsub
  · rintro ⟨β, hβlam, hxβ⟩
    exact relStage_mono_of_mem hV hlam hβlam x hxβ

/-- Monotonicity of relative stages under inclusion of internal ordinals. -/
theorem relStage_mono_of_subset_ord {A α β : V} (hα : IsInternalOrdinal α)
    (hβ : IsInternalOrdinal β) (hsub : ∀ γ : V, γ ∈ α → γ ∈ β) :
    ∀ x : V, x ∈ relStage hV A α → x ∈ relStage hV A β := by
  intro x hx
  rcases (mem_relStage_iff hV hα).mp hx with htr | ⟨γ, hγα, hxsub⟩
  · exact (mem_relStage_iff hV hβ).mpr (Or.inl htr)
  · exact (mem_relStage_iff hV hβ).mpr (Or.inr ⟨γ, hsub γ hγα, hxsub⟩)

/-- Every element of an internal ordinal $\alpha$ lies in $R(\alpha, A)$. -/
theorem internalOrdinal_subset_relStage (A : V) {α : V} (hα : IsInternalOrdinal α) :
    ∀ β : V, β ∈ α → β ∈ relStage hV A α := by
  have hmain : ∀ a : {x : V // IsInternalOrdinal x},
      ∀ β : V, β ∈ a.val → β ∈ relStage hV A a.val := by
    intro a
    refine (wf_internalOrdinal (V := V)).induction a (C := fun a ↦
      ∀ β : V, β ∈ a.val → β ∈ relStage hV A a.val) ?_
    intro a ih β hβα
    rw [mem_relStage_iff hV a.property]
    exact Or.inr ⟨β, hβα, ih ⟨β, a.property.mem_isInternalOrdinal hβα⟩ hβα⟩
  exact hmain ⟨α, hα⟩

/-- The relative well-founded class $\mathbf{WF}(A) = \bigcup_{\alpha \in \mathrm{Ord}} R(\alpha,
A)$ inside a $\mathrm{ZF}^-$ universe `V`. -/
def wfClass (A : V) : Set V :=
  {x : V | ∃ α : V, IsInternalOrdinal α ∧ x ∈ relStage hV A α}

theorem mem_wfClass_iff {A x : V} :
    x ∈ wfClass hV A ↔ ∃ α : V, IsInternalOrdinal α ∧ x ∈ relStage hV A α :=
  Iff.rfl

/-- The parameter set `A` belongs to $\mathbf{WF}(A)$. -/
theorem mem_wfClass_self (A : V) : A ∈ wfClass hV A := by
  refine ⟨succSet hV (emptySet hV),
    isInternalOrdinal_succSet hV (isInternalOrdinal_emptySet hV), ?_⟩
  rw [relStage_succ hV A (isInternalOrdinal_emptySet hV), relStage_zero hV A, mem_powersetSet_iff]
  exact fun w hw ↦ mem_trcl_of_mem hV hw

/-- Every internal von Neumann ordinal belongs to $\mathbf{WF}(A)$. -/
theorem internalOrdinal_mem_wfClass (A : V) {α : V} (hα : IsInternalOrdinal α) :
    α ∈ wfClass hV A :=
  ⟨succSet hV α, isInternalOrdinal_succSet hV hα,
    mem_relStage_succ_of_subset hV hα (internalOrdinal_subset_relStage hV A hα)⟩

/-- Every relative cumulative hierarchy stage $R(\alpha, A)$ belongs to $\mathbf{WF}(A)$. -/
theorem relStage_mem_wfClass (A : V) {α : V} (hα : IsInternalOrdinal α) :
    relStage hV A α ∈ wfClass hV A :=
  ⟨succSet hV α, isInternalOrdinal_succSet hV hα,
    mem_relStage_succ_of_subset hV hα fun _ h ↦ h⟩

/-- $\mathbf{WF}(A)$ is a transitive class in `V`. -/
theorem isTransitiveClass_wfClass (A : V) : IsTransitiveClass (wfClass hV A) := by
  intro x y hx hyx
  obtain ⟨α, hα, hxα⟩ := hx
  exact ⟨α, hα, isTransitiveSet_relStage hV A hα hxα hyx⟩

/-- **Kunen's Relative Hierarchy Theorem ($\mathrm{ZF}^-$)**: inside any $\mathrm{ZF}^-$ universe
`(V, ∈)`, for every set `A : V`, the class $\mathbf{WF}(A)$ is a transitive model of
$\mathrm{ZF}^-$. -/
theorem satisfiesZFMinus_wfClass (A : V) : SatisfiesZFMinus (wfClass hV A) where
  extensionality := by
    intro x hx y hy hxy
    exact ext_univ hV fun z ↦
      ⟨fun hzx ↦ (hxy z (isTransitiveClass_wfClass hV A hx hzx)).mp hzx,
       fun hzy ↦ (hxy z (isTransitiveClass_wfClass hV A hy hzy)).mpr hzy⟩
  empty := by
    refine ⟨emptySet hV, internalOrdinal_mem_wfClass hV A (isInternalOrdinal_emptySet hV),
      fun z _ ↦ notMem_emptySet hV z⟩
  pairing := by
    rintro x ⟨α, hα, hxα⟩ y ⟨β, hβ, hyβ⟩
    obtain ⟨γ, hγ, hxγ, hyγ⟩ :
        ∃ γ, IsInternalOrdinal γ ∧ x ∈ relStage hV A γ ∧ y ∈ relStage hV A γ :=
      (internalOrdinal_trichotomy hV hα hβ).elim
        (fun h ↦ ⟨β, hβ, relStage_mono_of_mem hV hβ h x hxα, hyβ⟩)
        (fun h ↦ h.elim (fun he ↦ ⟨α, hα, hxα, he ▸ hyβ⟩)
          (fun h ↦ ⟨α, hα, hxα, relStage_mono_of_mem hV hα h y hyβ⟩))
    exact ⟨pairSet hV x y, ⟨succSet hV γ, isInternalOrdinal_succSet hV hγ,
      mem_relStage_succ_of_subset hV hγ fun w hw ↦
        ((mem_pairSet_iff hV).mp hw).elim (· ▸ hxγ) (· ▸ hyγ)⟩, fun _ _ ↦ mem_pairSet_iff hV⟩
  union := by
    rintro x ⟨α, hα, hxα⟩
    refine ⟨sUnionSet hV x, ⟨succSet hV α, isInternalOrdinal_succSet hV hα,
      mem_relStage_succ_of_subset hV hα fun z hz ↦ ?_⟩, fun z _ ↦ ?_⟩
    · obtain ⟨y, hyx, hzy⟩ := (mem_sUnionSet_iff hV).mp hz
      exact isTransitiveSet_relStage hV A hα (isTransitiveSet_relStage hV A hα hxα hyx) hzy
    · rw [mem_sUnionSet_iff]
      exact ⟨fun ⟨y, hyx, hzy⟩ ↦ ⟨y, isTransitiveClass_wfClass hV A ⟨α, hα, hxα⟩ hyx, hyx, hzy⟩,
        fun ⟨y, _, hyx, hzy⟩ ↦ ⟨y, hyx, hzy⟩⟩
  powerset := by
    rintro x ⟨α, hα, hxα⟩
    refine ⟨powersetSet hV x, ⟨succSet hV (succSet hV α),
      isInternalOrdinal_succSet hV (isInternalOrdinal_succSet hV hα),
      mem_relStage_succ_of_subset hV (isInternalOrdinal_succSet hV hα) fun y hy ↦
        mem_relStage_succ_of_subset hV hα fun w hw ↦
          isTransitiveSet_relStage hV A hα hxα ((mem_powersetSet_iff hV).mp hy w hw)⟩,
      fun z hz ↦ by
        rw [mem_powersetSet_iff]
        exact ⟨fun h w _ hwz ↦ h w hwz,
          fun h w hwz ↦ h w (isTransitiveClass_wfClass hV A hz hwz) hwz⟩⟩
  infinity :=
    ⟨omegaSet hV, internalOrdinal_mem_wfClass hV A (isInternalOrdinal_omegaSet hV),
      ⟨emptySet hV, internalOrdinal_mem_wfClass hV A (isInternalOrdinal_emptySet hV),
        emptySet_mem_omegaSet hV, fun z _ ↦ notMem_emptySet hV z⟩,
      fun x _ hx ↦ ⟨succSet hV x,
        isTransitiveClass_wfClass hV A
          (internalOrdinal_mem_wfClass hV A (isInternalOrdinal_omegaSet hV))
          (succSet_mem_omegaSet hV hx),
        succSet_mem_omegaSet hV hx, fun _ _ ↦ mem_succSet_iff hV⟩⟩
  comprehension := by
    rintro a ⟨α, hα, haα⟩ P
    refine ⟨sepSet hV a P, ⟨succSet hV α, isInternalOrdinal_succSet hV hα,
      mem_relStage_succ_of_subset hV hα fun w hw ↦
        isTransitiveSet_relStage hV A hα haα ((mem_sepSet_iff hV).mp hw).1⟩,
      fun z _ ↦ mem_sepSet_iff hV⟩
  replacement := by
    intro a ha F hF
    have htrans := isTransitiveClass_wfClass hV A
    let F' : V → V → Prop := fun x y ↦ y ∈ wfClass hV A ∧ F x y
    have hF' : ∀ x ∈ (univ : Set V), x ∈ a → ∀ y₁ ∈ (univ : Set V), ∀ y₂ ∈ (univ : Set V),
        F' x y₁ → F' x y₂ → y₁ = y₂ :=
      fun x _ hxa y₁ _ y₂ _ h1 h2 ↦ hF x (htrans ha hxa) hxa y₁ h1.1 y₂ h2.1 h1.2 h2.2
    obtain ⟨b, -, hb_mem⟩ := hV.replacement a trivial F' hF'
    let rk : V → V := fun y ↦ @dite _ (y ∈ wfClass hV A) (Classical.dec _)
      (fun h ↦ Classical.choose h) (fun _ ↦ emptySet hV)
    let S : V := imageSet hV b rk
    have hS_ord : ∀ α : V, α ∈ S → IsInternalOrdinal α := by
      intro α hαS
      obtain ⟨y, _, rfl⟩ := (mem_imageSet_iff hV).mp hαS
      by_cases hy : y ∈ wfClass hV A
      · simpa [rk, dite_eq_left hy] using (Classical.choose_spec hy).1
      · simpa [rk, dite_eq_right hy] using isInternalOrdinal_emptySet hV
    let supOrd : V := sUnionSet hV S
    have hsup : IsInternalOrdinal supOrd := isInternalOrdinal_sUnionSet hV hS_ord
    have hb_sub : ∀ y : V, y ∈ b → y ∈ relStage hV A supOrd := by
      intro y hyb
      obtain ⟨_, -, _, hyF'⟩ := (hb_mem y trivial).mp hyb
      have hα : IsInternalOrdinal (Classical.choose hyF'.1) := (Classical.choose_spec hyF'.1).1
      have hαS : Classical.choose hyF'.1 ∈ S :=
        (mem_imageSet_iff hV).mpr ⟨y, hyb, by simp [rk, dite_eq_left hyF'.1]⟩
      exact relStage_mono_of_subset_ord hV hα hsup
        (fun γ hγα ↦ (mem_sUnionSet_iff hV).mpr ⟨_, hαS, hγα⟩) y (Classical.choose_spec hyF'.1).2
    refine ⟨b, ⟨succSet hV supOrd, isInternalOrdinal_succSet hV hsup,
      mem_relStage_succ_of_subset hV hsup hb_sub⟩, fun y hy ↦ ?_⟩
    rw [hb_mem y trivial]
    exact ⟨fun ⟨x, _, hxa, _, hFxy⟩ ↦ ⟨x, htrans ha hxa, hxa, hFxy⟩,
      fun ⟨x, _, hxa, hFxy⟩ ↦ ⟨x, trivial, hxa, hy, hFxy⟩⟩

/-- **Kunen's Relative Hierarchy Theorem ($\mathrm{AC}$)**: if the ambient $\mathrm{ZF}^-$ universe
`V` satisfies the Axiom of Choice, then $\mathbf{WF}(A)$ also satisfies the Axiom of Choice for
every `A : V`. -/
theorem satisfiesAC_wfClass (hAC : SatisfiesAC (univ : Set V)) (A : V) :
    SatisfiesAC (wfClass hV A) := by
  have htrans := isTransitiveClass_wfClass hV A
  intro x ⟨α, hα, hxα⟩ hne
  obtain ⟨f, -, hf_dom, hf_ex, hf_uniq⟩ := hAC x trivial fun y _ hyx ↦
    let ⟨z, _, hzy⟩ := hne y (htrans ⟨α, hα, hxα⟩ hyx) hyx; ⟨z, trivial, hzy⟩
  have hα₁ := isInternalOrdinal_succSet hV hα
  have hα₂ := isInternalOrdinal_succSet hV hα₁
  have hf_sub : ∀ p : V, p ∈ f → p ∈ relStage hV A (succSet hV (succSet hV α)) := by
    intro p hpf
    obtain ⟨y, -, hyx, z, -, hzy, hp_pair⟩ := hf_dom p trivial hpf
    have hyα : y ∈ relStage hV A α := isTransitiveSet_relStage hV A hα hxα hyx
    have hzα : z ∈ relStage hV A α := isTransitiveSet_relStage hV A hα hyα hzy
    rw [(isKuratowskiPair_iff_eq hV).mp (relKuratowskiPair_univ_iff.mp hp_pair), kuratowskiPair]
    refine mem_relStage_succ_of_subset hV hα₁ fun u hu ↦ ?_
    rcases (mem_pairSet_iff hV).mp hu with rfl | rfl
    · exact mem_relStage_succ_of_subset hV hα fun w hw ↦
        (mem_singletonSet_iff hV).mp hw ▸ hyα
    · exact mem_relStage_succ_of_subset hV hα fun w hw ↦
        ((mem_pairSet_iff hV).mp hw).elim (· ▸ hyα) (· ▸ hzα)
  have hf_wf : f ∈ wfClass hV A :=
    ⟨succSet hV (succSet hV (succSet hV α)), isInternalOrdinal_succSet hV hα₂,
      mem_relStage_succ_of_subset hV hα₂ hf_sub⟩
  refine ⟨f, hf_wf, fun p hp_wf hpf ↦ ?_, fun y hy_wf hyx ↦ ?_,
    fun y hy_wf z₁ hz₁ z₂ hz₂ p₁ hp₁ p₂ hp₂ h1 h2 hp1 hp2 ↦
      hf_uniq y trivial z₁ trivial z₂ trivial p₁ trivial p₂ trivial h1 h2
        (relKuratowskiPair_univ_iff.mpr
          ((relKuratowskiPair_iff_isKuratowskiPair htrans hp₁ hy_wf hz₁).mp hp1))
        (relKuratowskiPair_univ_iff.mpr
          ((relKuratowskiPair_iff_isKuratowskiPair htrans hp₂ hy_wf hz₂).mp hp2))⟩
  · obtain ⟨y, -, hyx, z, -, hzy, hp⟩ := hf_dom p trivial hpf
    have hy_wf : y ∈ wfClass hV A := htrans ⟨α, hα, hxα⟩ hyx
    have hz_wf : z ∈ wfClass hV A := htrans hy_wf hzy
    exact ⟨y, hy_wf, hyx, z, hz_wf, hzy,
      (relKuratowskiPair_iff_isKuratowskiPair htrans hp_wf hy_wf hz_wf).mpr
        (relKuratowskiPair_univ_iff.mp hp)⟩
  · obtain ⟨z, -, hzy, p, -, hpf, hp⟩ := hf_ex y trivial hyx
    have hz_wf : z ∈ wfClass hV A := htrans hy_wf hzy
    have hp_wf : p ∈ wfClass hV A := htrans hf_wf hpf
    exact ⟨z, hz_wf, hzy, p, hp_wf, hpf,
      (relKuratowskiPair_iff_isKuratowskiPair htrans hp_wf hy_wf hz_wf).mpr
        (relKuratowskiPair_univ_iff.mp hp)⟩

/-- **Kunen's Relative Consistency of Foundation**: inside any $\mathrm{ZF}^-$ universe `V`,
the pure well-founded class $\mathbf{WF}(\emptyset)$ satisfies the Axiom of Foundation (in addition
to $\mathrm{ZF}^-$). -/
theorem satisfiesFoundation_wfClass_empty :
    SatisfiesFoundation (wfClass hV (emptySet hV)) := by
  intro x hx ⟨y₀, hy₀_wf, hy₀x⟩
  have htrans := isTransitiveClass_wfClass hV (emptySet hV)
  obtain ⟨α, hα, ⟨y, hyx, hyα⟩, hmin⟩ :=
    exists_min_internalOrdinal (V := V)
      (P := fun α ↦ ∃ y : V, y ∈ x ∧ y ∈ relStage hV (emptySet hV) α)
      (let ⟨α₀, hα₀, hy₀α₀⟩ := hy₀_wf; ⟨α₀, hα₀, y₀, hy₀x, hy₀α₀⟩)
  refine ⟨y, htrans hx hyx, hyx, fun z _ hzy hzx ↦ ?_⟩
  rcases (mem_relStage_iff hV hα).mp hyα with htr | ⟨β, hβα, hsub⟩
  · rw [trcl_emptySet hV] at htr
    exact notMem_emptySet hV y htr
  · exact hmin β (hα.mem_isInternalOrdinal hβα) hβα ⟨z, hzx, hsub z hzy⟩

end RelativeStages

/-! ### Concrete positive and negative witnesses on `ZFSet.{u}` -/

section Witnesses

/-- Positive witness: `Set.univ : Set ZFSet.{u}` satisfies $\mathrm{ZF}^-$. -/
theorem satisfiesZFMinus_zfset_univ : SatisfiesZFMinus (univ : Set ZFSet.{u}) where
  extensionality x _ y _ h := ZFSet.ext fun z ↦ h z trivial
  empty := ⟨∅, trivial, fun z _ ↦ ZFSet.notMem_empty z⟩
  pairing x _ y _ := ⟨({x, y} : ZFSet.{u}), trivial, fun z _ ↦ by simp⟩
  union x _ := ⟨ZFSet.sUnion x, trivial, fun z _ ↦ by simp⟩
  powerset x _ := ⟨ZFSet.powerset x, trivial, fun z _ ↦ by
    simp [ZFSet.mem_powerset, ZFSet.subset_def]⟩
  infinity := ⟨ZFSet.omega, trivial, ⟨∅, trivial, ZFSet.omega_zero, fun z _ ↦ ZFSet.notMem_empty z⟩,
    fun x _ hx ↦ ⟨insert x x, trivial, ZFSet.omega_succ hx, fun z _ ↦ by
      rw [ZFSet.mem_insert_iff, or_comm]⟩⟩
  comprehension a _ P := ⟨ZFSet.sep P a, trivial, fun z _ ↦ ZFSet.mem_sep⟩
  replacement a _ F hF := by
    let g : ZFSet.{u} → ZFSet.{u} := fun x ↦
      @dite _ (∃ y, F x y) (Classical.dec _) (fun h ↦ Classical.choose h) (fun _ ↦ ∅)
    refine ⟨@ZFSet.image g (Classical.allZFSetDefinable _) (ZFSet.sep (fun x ↦ ∃ y, F x y) a),
      trivial, fun y _ ↦ ?_⟩
    rw [@ZFSet.mem_image g (Classical.allZFSetDefinable _)]
    refine ⟨fun ⟨x, hx', hgx⟩ ↦ ?_, fun ⟨x, _, hxa, hFxy⟩ ↦ ?_⟩
    · obtain ⟨hxa, hex⟩ := ZFSet.mem_sep.mp hx'
      exact ⟨x, trivial, hxa, by simpa [g, dite_eq_left hex, ← hgx] using Classical.choose_spec hex⟩
    · have hex : ∃ y', F x y' := ⟨y, hFxy⟩
      refine ⟨x, ZFSet.mem_sep.mpr ⟨hxa, hex⟩, ?_⟩
      simpa [g, dite_eq_left hex] using
        hF x trivial hxa _ trivial y trivial (Classical.choose_spec hex) hFxy

/-- Positive witness: `Set.univ : Set ZFSet.{u}` satisfies the Axiom of Choice. -/
theorem satisfiesAC_zfset_univ : SatisfiesAC (univ : Set ZFSet.{u}) := by
  intro x _ hne
  let c : ZFSet.{u} → ZFSet.{u} := fun y ↦
    @dite _ (∃ z, z ∈ y) (Classical.dec _) (fun h ↦ Classical.choose h) (fun _ ↦ ∅)
  have hc : ∀ y ∈ x, c y ∈ y := fun y hyx ↦ by
    have hex : ∃ z, z ∈ y := let ⟨z, _, hzy⟩ := hne y trivial hyx; ⟨z, hzy⟩
    simpa [c, dite_eq_left hex] using Classical.choose_spec hex
  have hpair_iff : ∀ {p a b : ZFSet.{u}},
      RelKuratowskiPair (univ : Set ZFSet.{u}) p a b ↔ p = ZFSet.pair a b := by
    refine fun {p a b} ↦ relKuratowskiPair_univ_iff.trans ⟨fun ⟨s, t, hs, ht, hp⟩ ↦ ?_,
      fun h ↦ h ▸ ⟨{a}, {a, b},
        fun _ ↦ ZFSet.mem_singleton, fun _ ↦ by simp, fun _ ↦ by simp [ZFSet.pair]⟩⟩
    have hs' : s = ({a} : ZFSet.{u}) := ZFSet.ext fun z ↦ by simp [hs]
    have ht' : t = ({a, b} : ZFSet.{u}) := ZFSet.ext fun z ↦ by simp [ht]
    exact ZFSet.ext fun z ↦ by simp [hp, hs', ht', ZFSet.pair]
  let mkPair : ZFSet.{u} → ZFSet.{u} := fun y ↦ ZFSet.pair y (c y)
  refine ⟨@ZFSet.image mkPair (Classical.allZFSetDefinable _) x, trivial, ?_, ?_, ?_⟩
  · intro p _ hpf
    obtain ⟨y, hyx, rfl⟩ := (@ZFSet.mem_image mkPair (Classical.allZFSetDefinable _)).mp hpf
    exact ⟨y, trivial, hyx, c y, trivial, hc y hyx, hpair_iff.mpr rfl⟩
  · intro y _ hyx
    exact ⟨c y, trivial, hc y hyx, mkPair y, trivial,
      (@ZFSet.mem_image mkPair (Classical.allZFSetDefinable _)).mpr ⟨y, hyx, rfl⟩,
      hpair_iff.mpr rfl⟩
  · intro y _ z₁ _ z₂ _ p₁ _ p₂ _ hp₁ hp₂ h1 h2
    obtain ⟨y₁, -, rfl⟩ := (@ZFSet.mem_image mkPair (Classical.allZFSetDefinable _)).mp hp₁
    obtain ⟨y₂, -, rfl⟩ := (@ZFSet.mem_image mkPair (Classical.allZFSetDefinable _)).mp hp₂
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp (hpair_iff.mp h1).symm
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp (hpair_iff.mp h2).symm
    rfl

/-- Negative witness: `{{∅}} : Set ZFSet.{u}` is not a transitive class. -/
theorem not_isTransitiveClass_singleton_singleton_empty :
    ¬ IsTransitiveClass ({({∅} : ZFSet.{u})} : Set ZFSet.{u}) := by
  intro htrans
  have hmem : (∅ : ZFSet.{u}) ∈ ({({∅} : ZFSet.{u})} : Set ZFSet.{u}) :=
    htrans rfl (ZFSet.mem_singleton.mpr rfl)
  have heq : (∅ : ZFSet.{u}) = {∅} := hmem
  have h0 : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := ZFSet.mem_singleton.mpr rfl
  rw [← heq] at h0
  exact ZFSet.notMem_empty ∅ h0

/-- Negative witness: `{∅} : Set ZFSet.{u}` fails $\mathrm{ZF}^-$ (already failing Pairing). -/
theorem not_satisfiesZFMinus_singleton_empty :
    ¬ SatisfiesZFMinus ({(∅ : ZFSet.{u})} : Set ZFSet.{u}) := by
  intro h
  obtain ⟨p, hp_mem, hp⟩ := h.pairing ∅ rfl ∅ rfl
  have hp_eq : p = ∅ := hp_mem
  exact ZFSet.notMem_empty ∅ (hp_eq ▸ (hp ∅ rfl).mpr (Or.inl rfl))

end Witnesses

end SetTheory
