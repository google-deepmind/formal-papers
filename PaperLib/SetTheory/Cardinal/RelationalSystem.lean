module

public import PaperLib.Topology.SelectionPrinciples.BaireCardinals

/-!
# Relational Systems, Galois–Tukey Connections, and Cardinal Characteristics

This module formalizes Vojtáš's relational-system framework for cardinal characteristics of the
continuum on binary relations `r : X → Y → Prop`, Galois–Tukey duality, and its identification
with `Cardinal.boundingNumber` ($\mathfrak{b}$) and `Cardinal.dominatingNumber` ($\mathfrak{d}$):

1. **Boundedness, dominance, dual relations, and cardinal invariants**:
   `SetTheory.IsRelBounded`, `SetTheory.IsRelUnbounded`, `SetTheory.IsRelDominating`,
   `SetTheory.relDual` ($y \sqsubset^\perp x \iff \neg(x \sqsubset y)$), dual swapping identities
   (`isRelUnbounded_relDual_iff`, `isRelDominating_relDual_iff`), and the invariants
   `SetTheory.relBoundingNumber` ($\mathfrak{b}(r)$) and `SetTheory.relDominatingNumber`
   ($\mathfrak{d}(r)$) satisfying `relBoundingNumber_relDual`
   ($\mathfrak{b}(r^\perp) = \mathfrak{d}(r)$) and `relDominatingNumber_relDual`
   ($\mathfrak{d}(r^\perp) = \mathfrak{b}(r)$).
2. **Galois–Tukey connections and Tukey reducibility**: `SetTheory.IsTukeyConnection`,
   `SetTheory.RelTukeyLe` ($r_1 \preceq_T r_2$), and `SetTheory.RelTukeyEquiv`
   ($r_1 \cong_T r_2$), with preorder/equivalence laws, dual equivalence
   (`relTukeyLe_relDual_iff`), and cardinal monotonicity (`RelTukeyLe.relBoundingNumber_le`,
   `RelTukeyLe.relDominatingNumber_le`).
3. **Canonical Baire dominance relations**: `SetTheory.eventuallyLeNat` on $\mathbb{N}^{\mathbb{N}}$
   and `SetTheory.eventuallyLeStrictMono` on strictly increasing sequences $\omega^{\uparrow\omega}$
   under eventual dominance $\le^*$, proving Tukey equivalence and identifying their invariants
   with `Cardinal.boundingNumber` and `Cardinal.dominatingNumber`.

## Main declarations

- `SetTheory.relDual`, `SetTheory.relDual_relDual`
- `SetTheory.IsRelBounded`, `SetTheory.IsRelUnbounded`, `SetTheory.IsRelDominating`,
  `SetTheory.isRelUnbounded_relDual_iff`, `SetTheory.isRelDominating_relDual_iff`
- `SetTheory.relBoundingNumber`, `SetTheory.relDominatingNumber`,
  `SetTheory.relBoundingNumber_relDual`, `SetTheory.relDominatingNumber_relDual`
- `SetTheory.IsTukeyConnection`, `SetTheory.RelTukeyLe`, `SetTheory.RelTukeyEquiv`,
  `SetTheory.relTukeyLe_relDual_iff`, `SetTheory.RelTukeyLe.relBoundingNumber_le`,
  `SetTheory.RelTukeyLe.relDominatingNumber_le`, `SetTheory.RelTukeyEquiv.relBoundingNumber_eq`,
  `SetTheory.RelTukeyEquiv.relDominatingNumber_eq`
- `SetTheory.eventuallyLeNat`, `SetTheory.relBoundingNumber_eventuallyLeNat`,
  `SetTheory.relDominatingNumber_eventuallyLeNat`, `SetTheory.eventuallyLeStrictMono`,
  `SetTheory.relTukeyEquiv_eventuallyLeStrictMono_eventuallyLeNat`,
  `SetTheory.relBoundingNumber_eventuallyLeStrictMono`,
  `SetTheory.relDominatingNumber_eventuallyLeStrictMono`
- `SetTheory.not_relTukeyLe_eventuallyLeNat_unit`

## References

* Miguel A. Cardona, Adam Marton, *Revisiting $\mathfrak b$ and $\mathfrak d$ through Interval
  Structures*, arXiv:2605.21215 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Set
open scoped Cardinal

namespace SetTheory

universe u v u' v' u'' v''

/-! ### Dual relations, boundedness, dominance, and cardinal invariants -/

/-- The **dual relation** $r^\perp : Y \to X \to \mathrm{Prop}$ of $r : X \to Y \to
\mathrm{Prop}$, defined by $r^\perp(y, x) \iff \neg r(x, y)$. -/
def relDual {X : Type u} {Y : Type v} (r : X → Y → Prop) (y : Y) (x : X) : Prop :=
  ¬ r x y

/-- Definitional formula for `SetTheory.relDual`. -/
theorem relDual_def {X : Type u} {Y : Type v} (r : X → Y → Prop) :
    relDual r = fun y x ↦ ¬ r x y :=
  rfl

/-- Characterization of `SetTheory.relDual`. -/
@[simp, grind =]
theorem relDual_iff {X : Type u} {Y : Type v} (r : X → Y → Prop) (y : Y) (x : X) :
    relDual r y x ↔ ¬ r x y :=
  Iff.rfl

/-- Double dualization returns the original relation: $(r^\perp)^\perp = r$. -/
@[simp, grind =]
theorem relDual_relDual {X : Type u} {Y : Type v} (r : X → Y → Prop) :
    relDual (relDual r) = r := by
  funext x y
  exact propext not_not

/-- A subset `F : Set X` is **$r$-bounded** if some `y : Y` satisfies `r x y` for all `x ∈ F`. -/
def IsRelBounded {X : Type u} {Y : Type v} (r : X → Y → Prop) (F : Set X) : Prop :=
  ∃ y : Y, ∀ x ∈ F, r x y

/-- Definitional formula for `SetTheory.IsRelBounded`. -/
theorem isRelBounded_def {X : Type u} {Y : Type v} (r : X → Y → Prop) (F : Set X) :
    IsRelBounded r F = (∃ y : Y, ∀ x ∈ F, r x y) :=
  rfl

/-- Characterization of `SetTheory.IsRelBounded`. -/
@[simp, grind =]
theorem isRelBounded_iff {X : Type u} {Y : Type v} (r : X → Y → Prop) (F : Set X) :
    IsRelBounded r F ↔ ∃ y : Y, ∀ x ∈ F, r x y :=
  Iff.rfl

/-- A subset `F : Set X` is **$r$-unbounded** if it is not $r$-bounded. -/
def IsRelUnbounded {X : Type u} {Y : Type v} (r : X → Y → Prop) (F : Set X) : Prop :=
  ¬ IsRelBounded r F

/-- Definitional formula for `SetTheory.IsRelUnbounded`. -/
theorem isRelUnbounded_def {X : Type u} {Y : Type v} (r : X → Y → Prop) (F : Set X) :
    IsRelUnbounded r F = (¬ IsRelBounded r F) :=
  rfl

/-- Characterization of `SetTheory.IsRelUnbounded`. -/
@[simp, grind =]
theorem isRelUnbounded_iff {X : Type u} {Y : Type v} (r : X → Y → Prop) (F : Set X) :
    IsRelUnbounded r F ↔ ∀ y : Y, ∃ x ∈ F, ¬ r x y := by
  simp only [IsRelUnbounded, isRelBounded_iff, not_exists, not_forall, exists_prop]

/-- A subset `D : Set Y` is **$r$-dominating** if for every `x : X` there exists `y ∈ D` with
`r x y`. -/
def IsRelDominating {X : Type u} {Y : Type v} (r : X → Y → Prop) (D : Set Y) : Prop :=
  ∀ x : X, ∃ y ∈ D, r x y

/-- Definitional formula for `SetTheory.IsRelDominating`. -/
theorem isRelDominating_def {X : Type u} {Y : Type v} (r : X → Y → Prop) (D : Set Y) :
    IsRelDominating r D = (∀ x : X, ∃ y ∈ D, r x y) :=
  rfl

/-- Characterization of `SetTheory.IsRelDominating`. -/
@[simp, grind =]
theorem isRelDominating_iff {X : Type u} {Y : Type v} (r : X → Y → Prop) (D : Set Y) :
    IsRelDominating r D ↔ ∀ x : X, ∃ y ∈ D, r x y :=
  Iff.rfl

/-- Subsets of $r$-bounded sets are $r$-bounded. -/
theorem IsRelBounded.mono {X : Type u} {Y : Type v} {r : X → Y → Prop} {F₁ F₂ : Set X}
    (h : IsRelBounded r F₂) (hsub : F₁ ⊆ F₂) : IsRelBounded r F₁ :=
  let ⟨y, hy⟩ := h; ⟨y, fun x hx ↦ hy x (hsub hx)⟩

/-- Supersets of $r$-unbounded sets are $r$-unbounded. -/
theorem IsRelUnbounded.mono {X : Type u} {Y : Type v} {r : X → Y → Prop} {F₁ F₂ : Set X}
    (h : IsRelUnbounded r F₁) (hsub : F₁ ⊆ F₂) : IsRelUnbounded r F₂ :=
  fun hb ↦ h (hb.mono hsub)

/-- Supersets of $r$-dominating sets are $r$-dominating. -/
theorem IsRelDominating.mono {X : Type u} {Y : Type v} {r : X → Y → Prop} {D₁ D₂ : Set Y}
    (h : IsRelDominating r D₁) (hsub : D₁ ⊆ D₂) : IsRelDominating r D₂ :=
  fun x ↦ let ⟨y, hy, hxy⟩ := h x; ⟨y, hsub hy, hxy⟩

/-- An $r$-unbounded set is nonempty whenever `Y` is nonempty. -/
theorem IsRelUnbounded.nonempty {X : Type u} {Y : Type v} [Nonempty Y] {r : X → Y → Prop}
    {F : Set X} (h : IsRelUnbounded r F) : F.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  subst hemp
  obtain ⟨y⟩ := ‹Nonempty Y›
  exact h ⟨y, fun _ hx ↦ False.elim hx⟩

/-- An $r$-dominating set is nonempty whenever `X` is nonempty. -/
theorem IsRelDominating.nonempty {X : Type u} {Y : Type v} [Nonempty X] {r : X → Y → Prop}
    {D : Set Y} (h : IsRelDominating r D) : D.Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y, hy, _⟩ := h x
  exact ⟨y, hy⟩

/-- A subset `D : Set Y` is $r^\perp$-unbounded iff it is $r$-dominating. -/
theorem isRelUnbounded_relDual_iff {X : Type u} {Y : Type v} (r : X → Y → Prop) (D : Set Y) :
    IsRelUnbounded (relDual r) D ↔ IsRelDominating r D := by
  simp only [isRelUnbounded_iff, relDual_iff, not_not, isRelDominating_iff]

/-- A subset `F : Set X` is $r^\perp$-dominating iff it is $r$-unbounded. -/
theorem isRelDominating_relDual_iff {X : Type u} {Y : Type v} (r : X → Y → Prop) (F : Set X) :
    IsRelDominating (relDual r) F ↔ IsRelUnbounded r F := by
  simp only [isRelDominating_iff, relDual_iff, isRelUnbounded_iff]

/-- The **bounding number** $\mathfrak{b}(r)$ of a binary relation `r : X → Y → Prop`: the
minimum cardinality of an $r$-unbounded subset of `X` (or `0` via `sInf ∅` when `Set.univ` is
$r$-bounded). -/
noncomputable def relBoundingNumber {X : Type u} {Y : Type v} (r : X → Y → Prop) : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | ∃ F : Set X, IsRelUnbounded r F ∧ #F = κ}

/-- Definitional formula for `SetTheory.relBoundingNumber`. -/
theorem relBoundingNumber_def {X : Type u} {Y : Type v} (r : X → Y → Prop) :
    relBoundingNumber r = sInf {κ : Cardinal.{u} | ∃ F : Set X, IsRelUnbounded r F ∧ #F = κ} :=
  rfl

/-- The **dominating number** $\mathfrak{d}(r)$ of a binary relation `r : X → Y → Prop`: the
minimum cardinality of an $r$-dominating subset of `Y` (or `0` via `sInf ∅` when no dominating set
exists). -/
noncomputable def relDominatingNumber {X : Type u} {Y : Type v} (r : X → Y → Prop) : Cardinal.{v} :=
  sInf {κ : Cardinal.{v} | ∃ D : Set Y, IsRelDominating r D ∧ #D = κ}

/-- Definitional formula for `SetTheory.relDominatingNumber`. -/
theorem relDominatingNumber_def {X : Type u} {Y : Type v} (r : X → Y → Prop) :
    relDominatingNumber r = sInf {κ : Cardinal.{v} | ∃ D : Set Y, IsRelDominating r D ∧ #D = κ} :=
  rfl

/-- Any $r$-unbounded set `F` witnesses `relBoundingNumber r ≤ #F`. -/
theorem relBoundingNumber_le_of_isRelUnbounded {X : Type u} {Y : Type v} {r : X → Y → Prop}
    {F : Set X} (hF : IsRelUnbounded r F) : relBoundingNumber r ≤ #F :=
  csInf_le' ⟨F, hF, rfl⟩

/-- Any $r$-dominating set `D` witnesses `relDominatingNumber r ≤ #D`. -/
theorem relDominatingNumber_le_of_isRelDominating {X : Type u} {Y : Type v} {r : X → Y → Prop}
    {D : Set Y} (hD : IsRelDominating r D) : relDominatingNumber r ≤ #D :=
  csInf_le' ⟨D, hD, rfl⟩

/-- Whenever an $r$-unbounded set exists, there is one of cardinality `relBoundingNumber r`. -/
theorem exists_isRelUnbounded_card_eq {X : Type u} {Y : Type v} {r : X → Y → Prop}
    (hunb : ∃ F : Set X, IsRelUnbounded r F) :
    ∃ F : Set X, IsRelUnbounded r F ∧ #F = relBoundingNumber r := by
  obtain ⟨F₀, hF₀⟩ := hunb
  have hne : {κ : Cardinal.{u} | ∃ F : Set X, IsRelUnbounded r F ∧ #F = κ}.Nonempty :=
    ⟨#F₀, F₀, hF₀, rfl⟩
  rw [relBoundingNumber_def]
  exact csInf_mem hne

/-- Whenever an $r$-dominating set exists, there is one of cardinality `relDominatingNumber r`. -/
theorem exists_isRelDominating_card_eq {X : Type u} {Y : Type v} {r : X → Y → Prop}
    (hdom : ∃ D : Set Y, IsRelDominating r D) :
    ∃ D : Set Y, IsRelDominating r D ∧ #D = relDominatingNumber r := by
  obtain ⟨D₀, hD₀⟩ := hdom
  have hne : {κ : Cardinal.{v} | ∃ D : Set Y, IsRelDominating r D ∧ #D = κ}.Nonempty :=
    ⟨#D₀, D₀, hD₀, rfl⟩
  rw [relDominatingNumber_def]
  exact csInf_mem hne

/-- Sharp lower-bound characterization of `relBoundingNumber r` when an unbounded set exists. -/
theorem le_relBoundingNumber_iff {X : Type u} {Y : Type v} {r : X → Y → Prop}
    (hunb : ∃ F : Set X, IsRelUnbounded r F) {κ : Cardinal.{u}} :
    κ ≤ relBoundingNumber r ↔ ∀ F : Set X, IsRelUnbounded r F → κ ≤ #F := by
  refine ⟨fun h F hF ↦ h.trans (relBoundingNumber_le_of_isRelUnbounded hF), fun h ↦ ?_⟩
  obtain ⟨F, hF, hcard⟩ := exists_isRelUnbounded_card_eq hunb
  exact hcard ▸ h F hF

/-- Sharp lower-bound characterization of `relDominatingNumber r` when a dominating set exists. -/
theorem le_relDominatingNumber_iff {X : Type u} {Y : Type v} {r : X → Y → Prop}
    (hdom : ∃ D : Set Y, IsRelDominating r D) {κ : Cardinal.{v}} :
    κ ≤ relDominatingNumber r ↔ ∀ D : Set Y, IsRelDominating r D → κ ≤ #D := by
  refine ⟨fun h D hD ↦ h.trans (relDominatingNumber_le_of_isRelDominating hD), fun h ↦ ?_⟩
  obtain ⟨D, hD, hcard⟩ := exists_isRelDominating_card_eq hdom
  exact hcard ▸ h D hD

/-- Duality for the bounding number: $\mathfrak{b}(r^\perp) = \mathfrak{d}(r)$. -/
@[simp, grind =]
theorem relBoundingNumber_relDual {X : Type u} {Y : Type v} (r : X → Y → Prop) :
    relBoundingNumber (relDual r) = relDominatingNumber r := by
  simp only [relBoundingNumber_def, relDominatingNumber_def, isRelUnbounded_relDual_iff]

/-- Duality for the dominating number: $\mathfrak{d}(r^\perp) = \mathfrak{b}(r)$. -/
@[simp, grind =]
theorem relDominatingNumber_relDual {X : Type u} {Y : Type v} (r : X → Y → Prop) :
    relDominatingNumber (relDual r) = relBoundingNumber r := by
  simp only [relBoundingNumber_def, relDominatingNumber_def, isRelDominating_relDual_iff]

/-! ### Galois–Tukey connections and Tukey reducibility -/

/-- A pair of maps $(\Psi_-, \Psi_+)$ is a **Tukey connection** from $r_1 : X_1 \to Y_1 \to
\mathrm{Prop}$ into $r_2 : X_2 \to Y_2 \to \mathrm{Prop}$ if $r_2(\Psi_-(x), y')$ implies
$r_1(x, \Psi_+(y'))$ for all $x \in X_1$ and $y' \in Y_2$. -/
def IsTukeyConnection {X₁ : Type u} {Y₁ : Type v} {X₂ : Type u'} {Y₂ : Type v'}
    (r₁ : X₁ → Y₁ → Prop) (r₂ : X₂ → Y₂ → Prop)
    (ψMinus : X₁ → X₂) (ψPlus : Y₂ → Y₁) : Prop :=
  ∀ (x : X₁) (y' : Y₂), r₂ (ψMinus x) y' → r₁ x (ψPlus y')

/-- Definitional formula for `SetTheory.IsTukeyConnection`. -/
theorem isTukeyConnection_def {X₁ : Type u} {Y₁ : Type v} {X₂ : Type u'} {Y₂ : Type v'}
    (r₁ : X₁ → Y₁ → Prop) (r₂ : X₂ → Y₂ → Prop)
    (ψMinus : X₁ → X₂) (ψPlus : Y₂ → Y₁) :
    IsTukeyConnection r₁ r₂ ψMinus ψPlus =
      (∀ (x : X₁) (y' : Y₂), r₂ (ψMinus x) y' → r₁ x (ψPlus y')) :=
  rfl

/-- Characterization of `SetTheory.IsTukeyConnection`. -/
@[simp, grind =]
theorem isTukeyConnection_iff {X₁ : Type u} {Y₁ : Type v} {X₂ : Type u'} {Y₂ : Type v'}
    (r₁ : X₁ → Y₁ → Prop) (r₂ : X₂ → Y₂ → Prop)
    (ψMinus : X₁ → X₂) (ψPlus : Y₂ → Y₁) :
    IsTukeyConnection r₁ r₂ ψMinus ψPlus ↔
      ∀ (x : X₁) (y' : Y₂), r₂ (ψMinus x) y' → r₁ x (ψPlus y') :=
  Iff.rfl

/-- **Tukey reducibility** $r_1 \preceq_T r_2$: there exists a Tukey connection from $r_1$ into
$r_2$. -/
def RelTukeyLe {X₁ : Type u} {Y₁ : Type v} {X₂ : Type u'} {Y₂ : Type v'}
    (r₁ : X₁ → Y₁ → Prop) (r₂ : X₂ → Y₂ → Prop) : Prop :=
  ∃ (ψMinus : X₁ → X₂) (ψPlus : Y₂ → Y₁), IsTukeyConnection r₁ r₂ ψMinus ψPlus

/-- Definitional formula for `SetTheory.RelTukeyLe`. -/
theorem relTukeyLe_def {X₁ : Type u} {Y₁ : Type v} {X₂ : Type u'} {Y₂ : Type v'}
    (r₁ : X₁ → Y₁ → Prop) (r₂ : X₂ → Y₂ → Prop) :
    RelTukeyLe r₁ r₂ =
      ∃ (ψMinus : X₁ → X₂) (ψPlus : Y₂ → Y₁), IsTukeyConnection r₁ r₂ ψMinus ψPlus :=
  rfl

/-- Characterization of `SetTheory.RelTukeyLe`. -/
@[simp, grind =]
theorem relTukeyLe_iff {X₁ : Type u} {Y₁ : Type v} {X₂ : Type u'} {Y₂ : Type v'}
    (r₁ : X₁ → Y₁ → Prop) (r₂ : X₂ → Y₂ → Prop) :
    RelTukeyLe r₁ r₂ ↔
      ∃ (ψMinus : X₁ → X₂) (ψPlus : Y₂ → Y₁), IsTukeyConnection r₁ r₂ ψMinus ψPlus :=
  Iff.rfl

/-- **Tukey equivalence** $r_1 \cong_T r_2$: $r_1 \preceq_T r_2$ and $r_2 \preceq_T r_1$. -/
def RelTukeyEquiv {X₁ : Type u} {Y₁ : Type v} {X₂ : Type u'} {Y₂ : Type v'}
    (r₁ : X₁ → Y₁ → Prop) (r₂ : X₂ → Y₂ → Prop) : Prop :=
  RelTukeyLe r₁ r₂ ∧ RelTukeyLe r₂ r₁

/-- Definitional formula for `SetTheory.RelTukeyEquiv`. -/
theorem relTukeyEquiv_def {X₁ : Type u} {Y₁ : Type v} {X₂ : Type u'} {Y₂ : Type v'}
    (r₁ : X₁ → Y₁ → Prop) (r₂ : X₂ → Y₂ → Prop) :
    RelTukeyEquiv r₁ r₂ = (RelTukeyLe r₁ r₂ ∧ RelTukeyLe r₂ r₁) :=
  rfl

/-- Characterization of `SetTheory.RelTukeyEquiv`. -/
@[simp, grind =]
theorem relTukeyEquiv_iff {X₁ : Type u} {Y₁ : Type v} {X₂ : Type u'} {Y₂ : Type v'}
    (r₁ : X₁ → Y₁ → Prop) (r₂ : X₂ → Y₂ → Prop) :
    RelTukeyEquiv r₁ r₂ ↔ RelTukeyLe r₁ r₂ ∧ RelTukeyLe r₂ r₁ :=
  Iff.rfl

/-- Reflexivity of `SetTheory.RelTukeyLe`. -/
theorem RelTukeyLe.refl {X : Type u} {Y : Type v} (r : X → Y → Prop) : RelTukeyLe r r :=
  ⟨id, id, fun _ _ h ↦ h⟩

/-- Transitivity of `SetTheory.RelTukeyLe`. -/
theorem RelTukeyLe.trans {X₁ : Type u} {Y₁ : Type v} {X₂ : Type u'} {Y₂ : Type v'}
    {X₃ : Type u''} {Y₃ : Type v''} {r₁ : X₁ → Y₁ → Prop} {r₂ : X₂ → Y₂ → Prop}
    {r₃ : X₃ → Y₃ → Prop} (h₁₂ : RelTukeyLe r₁ r₂) (h₂₃ : RelTukeyLe r₂ r₃) :
    RelTukeyLe r₁ r₃ := by
  obtain ⟨f₁, g₁, h₁⟩ := h₁₂
  obtain ⟨f₂, g₂, h₂⟩ := h₂₃
  exact ⟨f₂ ∘ f₁, g₁ ∘ g₂, fun x z h ↦ h₁ x (g₂ z) (h₂ (f₁ x) z h)⟩

/-- Reflexivity of `SetTheory.RelTukeyEquiv`. -/
theorem RelTukeyEquiv.refl {X : Type u} {Y : Type v} (r : X → Y → Prop) : RelTukeyEquiv r r :=
  ⟨RelTukeyLe.refl r, RelTukeyLe.refl r⟩

/-- Symmetry of `SetTheory.RelTukeyEquiv`. -/
theorem RelTukeyEquiv.symm {X₁ : Type u} {Y₁ : Type v} {X₂ : Type u'} {Y₂ : Type v'}
    {r₁ : X₁ → Y₁ → Prop} {r₂ : X₂ → Y₂ → Prop} (h : RelTukeyEquiv r₁ r₂) :
    RelTukeyEquiv r₂ r₁ :=
  ⟨h.2, h.1⟩

/-- Transitivity of `SetTheory.RelTukeyEquiv`. -/
theorem RelTukeyEquiv.trans {X₁ : Type u} {Y₁ : Type v} {X₂ : Type u'} {Y₂ : Type v'}
    {X₃ : Type u''} {Y₃ : Type v''} {r₁ : X₁ → Y₁ → Prop} {r₂ : X₂ → Y₂ → Prop}
    {r₃ : X₃ → Y₃ → Prop} (h₁₂ : RelTukeyEquiv r₁ r₂) (h₂₃ : RelTukeyEquiv r₂ r₃) :
    RelTukeyEquiv r₁ r₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₂₃.2.trans h₁₂.2⟩

/-- Contrapositive duality for Tukey connections: $(\Psi_-, \Psi_+)$ is a Tukey connection from
$r_1$ into $r_2$ iff $(\Psi_+, \Psi_-)$ is a Tukey connection from $r_2^\perp$ into $r_1^\perp$. -/
theorem isTukeyConnection_relDual_iff {X₁ : Type u} {Y₁ : Type v} {X₂ : Type u'} {Y₂ : Type v'}
    (r₁ : X₁ → Y₁ → Prop) (r₂ : X₂ → Y₂ → Prop)
    (ψMinus : X₁ → X₂) (ψPlus : Y₂ → Y₁) :
    IsTukeyConnection (relDual r₂) (relDual r₁) ψPlus ψMinus ↔
      IsTukeyConnection r₁ r₂ ψMinus ψPlus := by
  simp only [isTukeyConnection_iff, relDual_iff]
  refine ⟨fun h x y' hrel ↦ ?_, fun h y' x hnot hrel ↦ hnot (h x y' hrel)⟩
  by_contra hnot
  exact h y' x hnot hrel

/-- Dual equivalence for Tukey reducibility: $r_2^\perp \preceq_T r_1^\perp \iff
r_1 \preceq_T r_2$. -/
theorem relTukeyLe_relDual_iff {X₁ : Type u} {Y₁ : Type v} {X₂ : Type u'} {Y₂ : Type v'}
    (r₁ : X₁ → Y₁ → Prop) (r₂ : X₂ → Y₂ → Prop) :
    RelTukeyLe (relDual r₂) (relDual r₁) ↔ RelTukeyLe r₁ r₂ := by
  simp only [relTukeyLe_iff, isTukeyConnection_relDual_iff]
  exact ⟨fun ⟨g, f, h⟩ ↦ ⟨f, g, h⟩, fun ⟨f, g, h⟩ ↦ ⟨g, f, h⟩⟩

/-- Dual equivalence for Tukey equivalence: $r_1^\perp \cong_T r_2^\perp \iff r_1 \cong_T r_2$. -/
theorem relTukeyEquiv_relDual_iff {X₁ : Type u} {Y₁ : Type v} {X₂ : Type u'} {Y₂ : Type v'}
    (r₁ : X₁ → Y₁ → Prop) (r₂ : X₂ → Y₂ → Prop) :
    RelTukeyEquiv (relDual r₁) (relDual r₂) ↔ RelTukeyEquiv r₁ r₂ := by
  simp only [relTukeyEquiv_iff, relTukeyLe_relDual_iff, and_comm]

/-- Forward image under $\Psi_-$ of an $r_1$-unbounded set is $r_2$-unbounded. -/
theorem IsTukeyConnection.image_isRelUnbounded {X₁ : Type u} {Y₁ : Type v}
    {X₂ : Type u'} {Y₂ : Type v'} {r₁ : X₁ → Y₁ → Prop} {r₂ : X₂ → Y₂ → Prop}
    {ψMinus : X₁ → X₂} {ψPlus : Y₂ → Y₁} (h : IsTukeyConnection r₁ r₂ ψMinus ψPlus)
    {F : Set X₁} (hF : IsRelUnbounded r₁ F) : IsRelUnbounded r₂ (ψMinus '' F) := by
  rintro ⟨y', hy'⟩
  exact hF ⟨ψPlus y', fun x hx ↦ h x y' (hy' (ψMinus x) (Set.mem_image_of_mem ψMinus hx))⟩

/-- Forward image under $\Psi_+$ of an $r_2$-dominating set is $r_1$-dominating. -/
theorem IsTukeyConnection.image_isRelDominating {X₁ : Type u} {Y₁ : Type v}
    {X₂ : Type u'} {Y₂ : Type v'} {r₁ : X₁ → Y₁ → Prop} {r₂ : X₂ → Y₂ → Prop}
    {ψMinus : X₁ → X₂} {ψPlus : Y₂ → Y₁} (h : IsTukeyConnection r₁ r₂ ψMinus ψPlus)
    {D' : Set Y₂} (hD' : IsRelDominating r₂ D') : IsRelDominating r₁ (ψPlus '' D') := by
  intro x
  obtain ⟨y', hy', hrel⟩ := hD' (ψMinus x)
  exact ⟨ψPlus y', Set.mem_image_of_mem ψPlus hy', h x y' hrel⟩

/-- Cross-universe Tukey monotonicity for bounding numbers: if $r_1 \preceq_T r_2$ and $r_1$
admits an unbounded set, then `Cardinal.lift.{u} (relBoundingNumber r₂) ≤
Cardinal.lift.{u'} (relBoundingNumber r₁)`. -/
theorem RelTukeyLe.lift_relBoundingNumber_le {X₁ : Type u} {Y₁ : Type v} {X₂ : Type u'}
    {Y₂ : Type v'} {r₁ : X₁ → Y₁ → Prop} {r₂ : X₂ → Y₂ → Prop} (h : RelTukeyLe r₁ r₂)
    (hunb : ∃ F : Set X₁, IsRelUnbounded r₁ F) :
    Cardinal.lift.{u} (relBoundingNumber r₂) ≤ Cardinal.lift.{u'} (relBoundingNumber r₁) := by
  obtain ⟨ψMinus, ψPlus, hconn⟩ := h
  obtain ⟨F, hF, hcard⟩ := exists_isRelUnbounded_card_eq hunb
  have h1 : relBoundingNumber r₂ ≤ #(ψMinus '' F) :=
    relBoundingNumber_le_of_isRelUnbounded (hconn.image_isRelUnbounded hF)
  have h2 : Cardinal.lift.{u} #(ψMinus '' F) ≤ Cardinal.lift.{u'} #F :=
    Cardinal.mk_image_le_lift
  exact (Cardinal.lift_le.mpr h1).trans (hcard ▸ h2)

/-- Cross-universe Tukey monotonicity for dominating numbers: if $r_1 \preceq_T r_2$ and $r_2$
admits a dominating set, then `Cardinal.lift.{v'} (relDominatingNumber r₁) ≤
Cardinal.lift.{v} (relDominatingNumber r₂)`. -/
theorem RelTukeyLe.lift_relDominatingNumber_le {X₁ : Type u} {Y₁ : Type v} {X₂ : Type u'}
    {Y₂ : Type v'} {r₁ : X₁ → Y₁ → Prop} {r₂ : X₂ → Y₂ → Prop} (h : RelTukeyLe r₁ r₂)
    (hdom : ∃ D : Set Y₂, IsRelDominating r₂ D) :
    Cardinal.lift.{v'} (relDominatingNumber r₁) ≤ Cardinal.lift.{v} (relDominatingNumber r₂) := by
  have hdual : RelTukeyLe (relDual r₂) (relDual r₁) := (relTukeyLe_relDual_iff r₁ r₂).mpr h
  have hunb : ∃ D : Set Y₂, IsRelUnbounded (relDual r₂) D := by
    simpa only [isRelUnbounded_relDual_iff] using hdom
  simpa only [relBoundingNumber_relDual] using hdual.lift_relBoundingNumber_le hunb

/-- If $r_1 \preceq_T r_2$ and $r_1$ admits an unbounded set, then $\mathfrak{b}(r_2) \le
\mathfrak{b}(r_1)$. -/
theorem RelTukeyLe.relBoundingNumber_le {X₁ X₂ : Type u} {Y₁ : Type v} {Y₂ : Type v'}
    {r₁ : X₁ → Y₁ → Prop} {r₂ : X₂ → Y₂ → Prop} (h : RelTukeyLe r₁ r₂)
    (hunb : ∃ F : Set X₁, IsRelUnbounded r₁ F) :
    relBoundingNumber r₂ ≤ relBoundingNumber r₁ := by
  simpa only [Cardinal.lift_id] using h.lift_relBoundingNumber_le hunb

/-- If $r_1 \preceq_T r_2$ and $r_2$ admits a dominating set, then $\mathfrak{d}(r_1) \le
\mathfrak{d}(r_2)$. -/
theorem RelTukeyLe.relDominatingNumber_le {X₁ : Type u} {X₂ : Type u'} {Y₁ Y₂ : Type v}
    {r₁ : X₁ → Y₁ → Prop} {r₂ : X₂ → Y₂ → Prop} (h : RelTukeyLe r₁ r₂)
    (hdom : ∃ D : Set Y₂, IsRelDominating r₂ D) :
    relDominatingNumber r₁ ≤ relDominatingNumber r₂ := by
  simpa only [Cardinal.lift_id] using h.lift_relDominatingNumber_le hdom

/-- Cross-universe Tukey equivalent relations with unbounded sets have equal lifted bounding
numbers. -/
theorem RelTukeyEquiv.lift_relBoundingNumber_eq {X₁ : Type u} {Y₁ : Type v} {X₂ : Type u'}
    {Y₂ : Type v'} {r₁ : X₁ → Y₁ → Prop} {r₂ : X₂ → Y₂ → Prop} (h : RelTukeyEquiv r₁ r₂)
    (hunb₁ : ∃ F : Set X₁, IsRelUnbounded r₁ F)
    (hunb₂ : ∃ F : Set X₂, IsRelUnbounded r₂ F) :
    Cardinal.lift.{u'} (relBoundingNumber r₁) = Cardinal.lift.{u} (relBoundingNumber r₂) :=
  le_antisymm (h.2.lift_relBoundingNumber_le hunb₂) (h.1.lift_relBoundingNumber_le hunb₁)

/-- Cross-universe Tukey equivalent relations with dominating sets have equal lifted dominating
numbers. -/
theorem RelTukeyEquiv.lift_relDominatingNumber_eq {X₁ : Type u} {Y₁ : Type v} {X₂ : Type u'}
    {Y₂ : Type v'} {r₁ : X₁ → Y₁ → Prop} {r₂ : X₂ → Y₂ → Prop} (h : RelTukeyEquiv r₁ r₂)
    (hdom₁ : ∃ D : Set Y₁, IsRelDominating r₁ D)
    (hdom₂ : ∃ D : Set Y₂, IsRelDominating r₂ D) :
    Cardinal.lift.{v'} (relDominatingNumber r₁) = Cardinal.lift.{v} (relDominatingNumber r₂) :=
  le_antisymm (h.1.lift_relDominatingNumber_le hdom₂) (h.2.lift_relDominatingNumber_le hdom₁)

/-- Tukey equivalent relations with unbounded sets have equal bounding numbers. -/
theorem RelTukeyEquiv.relBoundingNumber_eq {X₁ X₂ : Type u} {Y₁ : Type v} {Y₂ : Type v'}
    {r₁ : X₁ → Y₁ → Prop} {r₂ : X₂ → Y₂ → Prop} (h : RelTukeyEquiv r₁ r₂)
    (hunb₁ : ∃ F : Set X₁, IsRelUnbounded r₁ F)
    (hunb₂ : ∃ F : Set X₂, IsRelUnbounded r₂ F) :
    relBoundingNumber r₁ = relBoundingNumber r₂ :=
  le_antisymm (h.2.relBoundingNumber_le hunb₂) (h.1.relBoundingNumber_le hunb₁)

/-- Tukey equivalent relations with dominating sets have equal dominating numbers. -/
theorem RelTukeyEquiv.relDominatingNumber_eq {X₁ : Type u} {X₂ : Type u'} {Y₁ Y₂ : Type v}
    {r₁ : X₁ → Y₁ → Prop} {r₂ : X₂ → Y₂ → Prop} (h : RelTukeyEquiv r₁ r₂)
    (hdom₁ : ∃ D : Set Y₁, IsRelDominating r₁ D)
    (hdom₂ : ∃ D : Set Y₂, IsRelDominating r₂ D) :
    relDominatingNumber r₁ = relDominatingNumber r₂ :=
  le_antisymm (h.1.relDominatingNumber_le hdom₂) (h.2.relDominatingNumber_le hdom₁)

/-! ### Canonical Baire dominance relations -/

/-- Eventual dominance $f \le^* g$ on $\mathbb{N}^{\mathbb{N}}$. -/
def eventuallyLeNat (f g : ℕ → ℕ) : Prop :=
  ∀ᶠ n in Filter.atTop, f n ≤ g n

/-- Definitional formula for `SetTheory.eventuallyLeNat`. -/
theorem eventuallyLeNat_def (f g : ℕ → ℕ) :
    eventuallyLeNat f g = (∀ᶠ n in Filter.atTop, f n ≤ g n) :=
  rfl

/-- Characterization of `SetTheory.eventuallyLeNat`. -/
@[simp, grind =]
theorem eventuallyLeNat_iff (f g : ℕ → ℕ) :
    eventuallyLeNat f g ↔ ∀ᶠ n in Filter.atTop, f n ≤ g n :=
  Iff.rfl

/-- Characterization of `eventuallyLeNat`-bounded sets via `Topology.IsEventuallyBoundedSeq`. -/
theorem isRelBounded_eventuallyLeNat_iff (F : Set (ℕ → ℕ)) :
    IsRelBounded eventuallyLeNat F ↔ Topology.IsEventuallyBoundedSeq F :=
  (Topology.isEventuallyBoundedSeq_iff).symm

/-- Characterization of `eventuallyLeNat`-dominating sets via `Topology.IsDominatingSeq`. -/
theorem isRelDominating_eventuallyLeNat_iff (D : Set (ℕ → ℕ)) :
    IsRelDominating eventuallyLeNat D ↔ Topology.IsDominatingSeq D :=
  (Topology.isDominatingSeq_iff_le).symm

/-- `eventuallyLeNat` admits an unbounded set (`Set.univ`). -/
theorem exists_isRelUnbounded_eventuallyLeNat :
    ∃ F : Set (ℕ → ℕ), IsRelUnbounded eventuallyLeNat F :=
  ⟨Set.univ, by
    rw [IsRelUnbounded, isRelBounded_eventuallyLeNat_iff]
    exact Topology.not_isEventuallyBoundedSeq_univ_nat⟩

/-- `eventuallyLeNat` admits a dominating set (`Set.univ`). -/
theorem exists_isRelDominating_eventuallyLeNat :
    ∃ D : Set (ℕ → ℕ), IsRelDominating eventuallyLeNat D :=
  ⟨Set.univ, by
    rw [isRelDominating_eventuallyLeNat_iff]
    exact Topology.isDominatingSeq_univ_nat⟩

/-- The bounding number of `eventuallyLeNat` equals `Cardinal.boundingNumber` ($\mathfrak{b}$). -/
@[simp, grind =]
theorem relBoundingNumber_eventuallyLeNat :
    relBoundingNumber eventuallyLeNat = Cardinal.boundingNumber := by
  simp only [relBoundingNumber_def, Cardinal.boundingNumber_def,
    IsRelUnbounded, isRelBounded_eventuallyLeNat_iff]

/-- The dominating number of `eventuallyLeNat` equals `Cardinal.dominatingNumber`
($\mathfrak{d}$). -/
@[simp, grind =]
theorem relDominatingNumber_eventuallyLeNat :
    relDominatingNumber eventuallyLeNat = Cardinal.dominatingNumber := by
  simp only [relDominatingNumber_def, Cardinal.dominatingNumber_def,
    Cardinal.dominatingSeqCards_def, isRelDominating_eventuallyLeNat_iff]
  congr 1
  ext κ
  simp only [mem_ofPred_eq, exists_prop]

/-- Canonical strictly increasing majorant of a sequence `f : ℕ → ℕ`:
`strictMonoMajorant f 0 = f 0` and
`strictMonoMajorant f (n + 1) = max (strictMonoMajorant f n + 1) (f (n + 1))`. -/
def strictMonoMajorant (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | n + 1 => max (strictMonoMajorant f n + 1) (f (n + 1))

/-- `strictMonoMajorant f` is strictly monotone. -/
theorem strictMono_strictMonoMajorant (f : ℕ → ℕ) : StrictMono (strictMonoMajorant f) :=
  strictMono_nat_of_lt_succ fun _ ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)

/-- `strictMonoMajorant f` dominates `f` at every coordinate. -/
theorem le_strictMonoMajorant (f : ℕ → ℕ) (n : ℕ) : f n ≤ strictMonoMajorant f n := by
  cases n with
  | zero => exact le_rfl
  | succ k => exact Nat.le_max_right _ _

/-- Eventual dominance $f \le^* g$ restricted to strictly increasing sequences
$\omega^{\uparrow\omega}$ (`{f : ℕ → ℕ // StrictMono f}`). -/
def eventuallyLeStrictMono (f g : {f : ℕ → ℕ // StrictMono f}) : Prop :=
  ∀ᶠ n in Filter.atTop, f.val n ≤ g.val n

/-- Definitional formula for `SetTheory.eventuallyLeStrictMono`. -/
theorem eventuallyLeStrictMono_def (f g : {f : ℕ → ℕ // StrictMono f}) :
    eventuallyLeStrictMono f g = (∀ᶠ n in Filter.atTop, f.val n ≤ g.val n) :=
  rfl

/-- Characterization of `SetTheory.eventuallyLeStrictMono`. -/
@[simp, grind =]
theorem eventuallyLeStrictMono_iff (f g : {f : ℕ → ℕ // StrictMono f}) :
    eventuallyLeStrictMono f g ↔ ∀ᶠ n in Filter.atTop, f.val n ≤ g.val n :=
  Iff.rfl

/-- Eventual dominance on $\omega^{\uparrow\omega}$ is Tukey equivalent to eventual dominance on
$\mathbb{N}^{\mathbb{N}}$. -/
theorem relTukeyEquiv_eventuallyLeStrictMono_eventuallyLeNat :
    RelTukeyEquiv eventuallyLeStrictMono eventuallyLeNat := by
  let maj : (ℕ → ℕ) → {f : ℕ → ℕ // StrictMono f} :=
    fun f ↦ ⟨strictMonoMajorant f, strictMono_strictMonoMajorant f⟩
  refine ⟨⟨Subtype.val, maj, fun x y h ↦ ?_⟩, ⟨maj, Subtype.val, fun f y h ↦ ?_⟩⟩
  · exact h.mono fun n hn ↦ hn.trans (le_strictMonoMajorant y n)
  · exact h.mono fun n hn ↦ (le_strictMonoMajorant f n).trans hn

/-- `eventuallyLeStrictMono` admits an unbounded set. -/
theorem exists_isRelUnbounded_eventuallyLeStrictMono :
    ∃ F : Set {f : ℕ → ℕ // StrictMono f}, IsRelUnbounded eventuallyLeStrictMono F := by
  obtain ⟨ψMinus, ψPlus, hconn⟩ := relTukeyEquiv_eventuallyLeStrictMono_eventuallyLeNat.2
  obtain ⟨F, hF⟩ := exists_isRelUnbounded_eventuallyLeNat
  exact ⟨ψMinus '' F, hconn.image_isRelUnbounded hF⟩

/-- `eventuallyLeStrictMono` admits a dominating set. -/
theorem exists_isRelDominating_eventuallyLeStrictMono :
    ∃ D : Set {f : ℕ → ℕ // StrictMono f}, IsRelDominating eventuallyLeStrictMono D := by
  obtain ⟨ψMinus, ψPlus, hconn⟩ := relTukeyEquiv_eventuallyLeStrictMono_eventuallyLeNat.1
  obtain ⟨D, hD⟩ := exists_isRelDominating_eventuallyLeNat
  exact ⟨ψPlus '' D, hconn.image_isRelDominating hD⟩

/-- The bounding number of `eventuallyLeStrictMono` equals `Cardinal.boundingNumber`
($\mathfrak{b}$). -/
@[simp, grind =]
theorem relBoundingNumber_eventuallyLeStrictMono :
    relBoundingNumber eventuallyLeStrictMono = Cardinal.boundingNumber :=
  (relTukeyEquiv_eventuallyLeStrictMono_eventuallyLeNat.relBoundingNumber_eq
    exists_isRelUnbounded_eventuallyLeStrictMono exists_isRelUnbounded_eventuallyLeNat).trans
    relBoundingNumber_eventuallyLeNat

/-- The dominating number of `eventuallyLeStrictMono` equals `Cardinal.dominatingNumber`
($\mathfrak{d}$). -/
@[simp, grind =]
theorem relDominatingNumber_eventuallyLeStrictMono :
    relDominatingNumber eventuallyLeStrictMono = Cardinal.dominatingNumber :=
  (relTukeyEquiv_eventuallyLeStrictMono_eventuallyLeNat.relDominatingNumber_eq
    exists_isRelDominating_eventuallyLeStrictMono exists_isRelDominating_eventuallyLeNat).trans
    relDominatingNumber_eventuallyLeNat

/-! ### Positive and negative sanity witnesses -/

/-- `eventuallyLeNat` is not Tukey reducible to the trivial always-true relation on `Unit`
(since `eventuallyLeNat` admits an unbounded domain whereas `Unit` is bounded). -/
theorem not_relTukeyLe_eventuallyLeNat_unit :
    ¬ RelTukeyLe eventuallyLeNat (fun (_ _ : Unit) ↦ True) := by
  rintro ⟨ψMinus, ψPlus, hconn⟩
  obtain ⟨F, hF⟩ := exists_isRelUnbounded_eventuallyLeNat
  exact (hconn.image_isRelUnbounded hF) ⟨(), fun _ _ ↦ trivial⟩

end SetTheory
