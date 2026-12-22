module

public import Mathlib.SetTheory.Cardinal.Cofinality.Basic

/-!
# Relative and Absolute Tukey Reducibility and Galois–Tukey Duality

This module develops relative and absolute Tukey quotients, Tukey maps (unbounded-set-preserving
maps), relative and absolute Galois–Tukey connections, Schmidt–Galois–Tukey duality, the relative
and absolute Tukey preorders and equivalences, cofinality monotonicity (`Order.cof`), boundedness
invariance, and nontrivial separation witnesses.

## Main declarations

- `PaperLib.Order.IsRelativeTukeyQuotient`, `PaperLib.Order.IsTukeyQuotient`: relative and absolute
  Tukey quotients preserving cofinal subsets.
- `PaperLib.Order.IsRelativeTukeyMap`, `PaperLib.Order.IsTukeyMap`: relative and absolute Tukey maps
  reflecting bounded-above subsets.
- `PaperLib.Order.IsRelativeGaloisTukeyConnection`, `PaperLib.Order.IsGaloisTukeyConnection`:
  relative and absolute Galois–Tukey connections and Schmidt–Galois–Tukey duality
  (`PaperLib.Order.relTukeyGe_tfae`, `PaperLib.Order.tukeyGe_tfae`).
- `PaperLib.Order.RelTukeyGe`, `PaperLib.Order.RelTukeyLe`, `PaperLib.Order.RelTukeyEquiv`,
  `PaperLib.Order.RelTukeyLt`, `PaperLib.Order.TukeyGe`, `PaperLib.Order.TukeyLe`,
  `PaperLib.Order.TukeyEquiv`, `PaperLib.Order.TukeyLt`: relative and absolute Tukey preorders,
  equivalences, and strict orders.
- `PaperLib.Order.IsTukeyQuotient.cof_le_lift`, `PaperLib.Order.TukeyGe.cof_le_lift`,
  `PaperLib.Order.TukeyGe.cof_le`, `PaperLib.Order.TukeyEquiv.lift_cof_congr`,
  `PaperLib.Order.TukeyEquiv.cof_congr`: monotonicity and invariance of cardinal cofinality
  `Order.cof`.

## Source correspondence

- `PaperLib.Order.IsRelativeTukeyQuotient`,
  `PaperLib.Order.IsTukeyQuotient`,
  `PaperLib.Order.isTukeyQuotient_iff_isRelativeTukeyQuotient_univ`.
- `PaperLib.Order.isCofinalFor_empty_iff` (together with
  Mathlib's `IsCofinalFor.rfl`, `IsCofinalFor.of_subset`, `IsCofinalFor.mono_left`,
  `IsCofinalFor.mono_right`, `IsCofinalFor.trans`).
- `PaperLib.Order.IsRelativeTukeyMap`,
  `PaperLib.Order.IsTukeyMap`, `PaperLib.Order.isTukeyMap_iff_isRelativeTukeyMap_univ`,
  `PaperLib.Order.IsRelativeGaloisTukeyConnection`, `PaperLib.Order.IsGaloisTukeyConnection`,
  `PaperLib.Order.isGaloisTukeyConnection_iff_isRelativeGaloisTukeyConnection_univ`.
- `PaperLib.Order.RelTukeyGe`, `PaperLib.Order.RelTukeyLe`,
  `PaperLib.Order.RelTukeyEquiv`, `PaperLib.Order.RelTukeyLt`, `PaperLib.Order.TukeyGe`,
  `PaperLib.Order.TukeyLe`, `PaperLib.Order.TukeyEquiv`, `PaperLib.Order.TukeyLt`.
-
  `PaperLib.Order.isRelativeTukeyQuotient_iff_forall_exists_le`,
  `PaperLib.Order.isTukeyQuotient_iff_forall_exists_le`,
  `PaperLib.Order.relTukeyGe_iff_exists_forall_exists_le`,
  `PaperLib.Order.tukeyGe_iff_exists_forall_exists_le`.
-
  `PaperLib.Order.IsRelativeGaloisTukeyConnection.isRelativeTukeyQuotient`,
  `PaperLib.Order.IsRelativeGaloisTukeyConnection.isRelativeTukeyMap`,
  `PaperLib.Order.IsGaloisTukeyConnection.isTukeyQuotient`,
  `PaperLib.Order.IsGaloisTukeyConnection.isTukeyMap`,
  `PaperLib.Order.isRelativeTukeyMap_iff_exists_isRelativeGaloisTukeyConnection`,
  `PaperLib.Order.isTukeyMap_iff_exists_isGaloisTukeyConnection`,
  `PaperLib.Order.isTukeyMap_iff_forall_exists_le`,
  `PaperLib.Order.isRelativeTukeyQuotient_iff_exists_isRelativeGaloisTukeyConnection`,
  `PaperLib.Order.isTukeyQuotient_iff_exists_isGaloisTukeyConnection`,
  `PaperLib.Order.isRelativeTukeyQuotient_tfae`,
  `PaperLib.Order.relTukeyGe_iff_exists_isRelativeGaloisTukeyConnection`,
  `PaperLib.Order.relTukeyGe_iff_exists_isRelativeTukeyMap`, `PaperLib.Order.relTukeyGe_tfae`,
  `PaperLib.Order.tukeyGe_iff_exists_isGaloisTukeyConnection`,
  `PaperLib.Order.tukeyGe_iff_exists_isTukeyMap`, `PaperLib.Order.tukeyGe_tfae`,
  `PaperLib.Order.GaloisConnection.isGaloisTukeyConnection`, `PaperLib.Order.OrderIso.tukeyEquiv`.
-
  `PaperLib.Order.relTukeyGe_empty_and_not_exists_isRelativeTukeyMap`,
  `PaperLib.Order.isEmpty_of_tukeyGe`, `PaperLib.Order.tukeyGe_tfae`.
- `PaperLib.Order.IsRelativeTukeyQuotient.id`,
  `PaperLib.Order.IsRelativeTukeyQuotient.comp`, `PaperLib.Order.IsRelativeTukeyMap.id`,
  `PaperLib.Order.IsRelativeTukeyMap.comp`, `PaperLib.Order.IsRelativeGaloisTukeyConnection.id`,
  `PaperLib.Order.IsRelativeGaloisTukeyConnection.comp`, `PaperLib.Order.RelTukeyGe.refl`,
  `PaperLib.Order.RelTukeyGe.trans`, `PaperLib.Order.RelTukeyEquiv.refl`,
  `PaperLib.Order.RelTukeyEquiv.symm`, `PaperLib.Order.RelTukeyEquiv.trans`,
  `PaperLib.Order.RelTukeyLt.irrefl`, `PaperLib.Order.RelTukeyLt.asymm`,
  `PaperLib.Order.RelTukeyLt.trans`, `PaperLib.Order.RelTukeyLt.congr_left`,
  `PaperLib.Order.RelTukeyLt.congr_right`, `PaperLib.Order.TukeyGe.refl`,
  `PaperLib.Order.TukeyGe.trans`, `PaperLib.Order.TukeyEquiv.refl`,
  `PaperLib.Order.TukeyEquiv.symm`, `PaperLib.Order.TukeyEquiv.trans`,
  `PaperLib.Order.TukeyLt.irrefl`, `PaperLib.Order.TukeyLt.asymm`, `PaperLib.Order.TukeyLt.trans`.
- `PaperLib.Order.IsTukeyQuotient.cof_le_lift`,
  `PaperLib.Order.TukeyGe.cof_le_lift`, `PaperLib.Order.TukeyGe.cof_le`,
  `PaperLib.Order.TukeyEquiv.lift_cof_congr`, `PaperLib.Order.TukeyEquiv.cof_congr`,
  `PaperLib.Order.RelTukeyGe.of_bddAbove`, `PaperLib.Order.BddAbove.of_relTukeyGe`,
  `PaperLib.Order.tukeyGe_of_orderTop`, `PaperLib.Order.tukeyEquiv_of_orderTop`,
  `PaperLib.Order.not_tukeyGe_of_orderTop_of_noTopOrder`,
  `PaperLib.Order.tukeyLt_of_orderTop_of_noTopOrder`.

## References

* Boriša Kuzeljević, Stepan Milošević, Stevo Todorčević, *Topological groups from matrices of
  sets*, arXiv:2506.17716 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Order

universe u v

private lemma isCofinalFor_univ_iff {P : Type*} [LE P] {C : Set P} :
    IsCofinalFor (Set.univ : Set P) C ↔ IsCofinal C :=
  ⟨fun h p ↦ h (Set.mem_univ p), fun h p _ ↦ h p⟩

/-- The empty subset is cofinal for $P'$ in $P$ if and only if $P' = \emptyset$. -/
@[simp]
theorem isCofinalFor_empty_iff {P : Type*} [LE P] {P' : Set P} :
    IsCofinalFor P' (∅ : Set P) ↔ P' = ∅ :=
  ⟨fun h ↦ Set.eq_empty_of_forall_notMem fun _ hp' ↦
    let ⟨_, hb, _⟩ := h hp'; Set.notMem_empty _ hb,
    fun h _ hp' ↦ False.elim (Set.notMem_empty _ (h ▸ hp'))⟩

section Definitions

variable {P Q : Type*} [Preorder P] [Preorder Q]

/-- Let $(P, \le)$ and $(Q, \le)$ be preorders with $P' \subseteq P$ and $Q' \subseteq Q$. A map
$\varphi : P \to Q$ is a *relative Tukey quotient* from $(P', P)$ to $(Q', Q)$ if for every subset
$C \subseteq P$ that is cofinal for $P'$ in $P$, the image $\varphi '' C$ is cofinal for $Q'$ in
$Q$. -/
@[expose] def IsRelativeTukeyQuotient (P' : Set P) (Q' : Set Q) (φ : P → Q) : Prop :=
  ∀ C : Set P, IsCofinalFor P' C → IsCofinalFor Q' (φ '' C)

/-- Definitional unfolding of `IsRelativeTukeyQuotient`. -/
lemma isRelativeTukeyQuotient_def (P' : Set P) (Q' : Set Q) (φ : P → Q) :
    IsRelativeTukeyQuotient P' Q' φ =
      ∀ C : Set P, IsCofinalFor P' C → IsCofinalFor Q' (φ '' C) := rfl

/-- Characterization of `IsRelativeTukeyQuotient` via preservation of relative cofinality. -/
@[grind =]
lemma isRelativeTukeyQuotient_iff {P' : Set P} {Q' : Set Q} {φ : P → Q} :
    IsRelativeTukeyQuotient P' Q' φ ↔
      ∀ C : Set P, IsCofinalFor P' C → IsCofinalFor Q' (φ '' C) := Iff.rfl

/-- A map $\varphi : P \to Q$ between preorders is a *Tukey quotient* (cofinal map) if the image
$\varphi '' C$ of every cofinal subset $C \subseteq P$ is cofinal in $Q$. -/
@[expose] def IsTukeyQuotient (φ : P → Q) : Prop :=
  ∀ C : Set P, IsCofinal C → IsCofinal (φ '' C)

/-- Definitional unfolding of `IsTukeyQuotient`. -/
lemma isTukeyQuotient_def (φ : P → Q) :
    IsTukeyQuotient φ = ∀ C : Set P, IsCofinal C → IsCofinal (φ '' C) := rfl

/-- Characterization of `IsTukeyQuotient` via preservation of cofinal subsets. -/
@[grind =]
lemma isTukeyQuotient_iff {φ : P → Q} :
    IsTukeyQuotient φ ↔ ∀ C : Set P, IsCofinal C → IsCofinal (φ '' C) := Iff.rfl

/-- A map $\varphi : P \to Q$ is an absolute Tukey quotient if and only if it is a relative Tukey
quotient from $(\mathrm{univ}, P)$ to $(\mathrm{univ}, Q)$. -/
lemma isTukeyQuotient_iff_isRelativeTukeyQuotient_univ {φ : P → Q} :
    IsTukeyQuotient φ ↔ IsRelativeTukeyQuotient (Set.univ : Set P) (Set.univ : Set Q) φ := by
  simp only [isTukeyQuotient_iff, isRelativeTukeyQuotient_iff, isCofinalFor_univ_iff]

/-- A map $\psi : Q \to P$ is a *relative Tukey map* from $(Q', Q)$ to $(P', P)$ if
$\psi '' Q' \subseteq P'$ and for every subset $D \subseteq Q'$, if $\psi '' D$ is bounded above in
$P$ then $D$ is bounded above in $Q$. -/
@[expose] def IsRelativeTukeyMap (P' : Set P) (Q' : Set Q) (ψ : Q → P) : Prop :=
  (∀ q' ∈ Q', ψ q' ∈ P') ∧ ∀ D : Set Q, D ⊆ Q' → BddAbove (ψ '' D) → BddAbove D

/-- Definitional unfolding of `IsRelativeTukeyMap`. -/
lemma isRelativeTukeyMap_def (P' : Set P) (Q' : Set Q) (ψ : Q → P) :
    IsRelativeTukeyMap P' Q' ψ =
      ((∀ q' ∈ Q', ψ q' ∈ P') ∧ ∀ D : Set Q, D ⊆ Q' → BddAbove (ψ '' D) → BddAbove D) := rfl

/-- Characterization of `IsRelativeTukeyMap` via mapping $Q'$ into $P'$ and reflecting
boundedness. -/
@[grind =]
lemma isRelativeTukeyMap_iff {P' : Set P} {Q' : Set Q} {ψ : Q → P} :
    IsRelativeTukeyMap P' Q' ψ ↔
      (∀ q' ∈ Q', ψ q' ∈ P') ∧ ∀ D : Set Q, D ⊆ Q' → BddAbove (ψ '' D) → BddAbove D := Iff.rfl

/-- A map $\psi : Q \to P$ between preorders is a *Tukey map* (unbounded-set-preserving map) if the
preimage $\psi^{-1}(B)$ of every bounded-above subset $B \subseteq P$ is bounded above in $Q$. -/
@[expose] def IsTukeyMap (ψ : Q → P) : Prop :=
  ∀ B : Set P, BddAbove B → BddAbove (ψ ⁻¹' B)

/-- Definitional unfolding of `IsTukeyMap`. -/
lemma isTukeyMap_def (ψ : Q → P) :
    IsTukeyMap ψ = ∀ B : Set P, BddAbove B → BddAbove (ψ ⁻¹' B) := rfl

/-- Characterization of `IsTukeyMap` via bounded preimages of bounded-above subsets. -/
@[grind =]
lemma isTukeyMap_iff {ψ : Q → P} :
    IsTukeyMap ψ ↔ ∀ B : Set P, BddAbove B → BddAbove (ψ ⁻¹' B) := Iff.rfl

/-- A map $\psi : Q \to P$ is an absolute Tukey map if and only if it is a relative Tukey map from
$(\mathrm{univ}, Q)$ to $(\mathrm{univ}, P)$. -/
lemma isTukeyMap_iff_isRelativeTukeyMap_univ {ψ : Q → P} :
    IsTukeyMap ψ ↔ IsRelativeTukeyMap (Set.univ : Set P) (Set.univ : Set Q) ψ :=
  ⟨fun h ↦ ⟨fun _ _ ↦ Set.mem_univ _,
      fun D _ hD ↦ (h (ψ '' D) hD).mono fun _ hq ↦ Set.mem_image_of_mem ψ hq⟩,
    fun h B hB ↦ h.2 (ψ ⁻¹' B) (Set.subset_univ _) (hB.mono (by rintro _ ⟨_, hq, rfl⟩; exact hq))⟩

/-- A pair of maps $(\psi : Q \to P, \varphi : P \to Q)$ is a *relative Galois–Tukey connection*
from $(P', P)$ to $(Q', Q)$ if $\psi '' Q' \subseteq P'$ and for all $q' \in Q'$ and $p \in P$,
$\psi(q') \le p$ implies $q' \le \varphi(p)$. -/
@[expose] def IsRelativeGaloisTukeyConnection (P' : Set P) (Q' : Set Q) (ψ : Q → P) (φ : P → Q) :
    Prop :=
  (∀ q' ∈ Q', ψ q' ∈ P') ∧ ∀ q' ∈ Q', ∀ p : P, ψ q' ≤ p → q' ≤ φ p

/-- Definitional unfolding of `IsRelativeGaloisTukeyConnection`. -/
lemma isRelativeGaloisTukeyConnection_def (P' : Set P) (Q' : Set Q) (ψ : Q → P) (φ : P → Q) :
    IsRelativeGaloisTukeyConnection P' Q' ψ φ =
      ((∀ q' ∈ Q', ψ q' ∈ P') ∧ ∀ q' ∈ Q', ∀ p : P, ψ q' ≤ p → q' ≤ φ p) := rfl

/-- Characterization of `IsRelativeGaloisTukeyConnection`. -/
@[grind =]
lemma isRelativeGaloisTukeyConnection_iff {P' : Set P} {Q' : Set Q} {ψ : Q → P} {φ : P → Q} :
    IsRelativeGaloisTukeyConnection P' Q' ψ φ ↔
      (∀ q' ∈ Q', ψ q' ∈ P') ∧ ∀ q' ∈ Q', ∀ p : P, ψ q' ≤ p → q' ≤ φ p := Iff.rfl

/-- A pair of maps $(\psi : Q \to P, \varphi : P \to Q)$ is a *Galois–Tukey connection* between
preorders $P$ and $Q$ if for all $q \in Q$ and $p \in P$, $\psi(q) \le p$ implies
$q \le \varphi(p)$. -/
@[expose] def IsGaloisTukeyConnection (ψ : Q → P) (φ : P → Q) : Prop :=
  ∀ q : Q, ∀ p : P, ψ q ≤ p → q ≤ φ p

/-- Definitional unfolding of `IsGaloisTukeyConnection`. -/
lemma isGaloisTukeyConnection_def (ψ : Q → P) (φ : P → Q) :
    IsGaloisTukeyConnection ψ φ = ∀ q : Q, ∀ p : P, ψ q ≤ p → q ≤ φ p := rfl

/-- Characterization of `IsGaloisTukeyConnection`. -/
@[grind =]
lemma isGaloisTukeyConnection_iff {ψ : Q → P} {φ : P → Q} :
    IsGaloisTukeyConnection ψ φ ↔ ∀ q : Q, ∀ p : P, ψ q ≤ p → q ≤ φ p := Iff.rfl

/-- A pair $(\psi, \varphi)$ is an absolute Galois–Tukey connection if and only if it is a relative
Galois–Tukey connection from $(\mathrm{univ}, P)$ to $(\mathrm{univ}, Q)$. -/
lemma isGaloisTukeyConnection_iff_isRelativeGaloisTukeyConnection_univ {ψ : Q → P} {φ : P → Q} :
    IsGaloisTukeyConnection ψ φ ↔
      IsRelativeGaloisTukeyConnection (Set.univ : Set P) (Set.univ : Set Q) ψ φ :=
  ⟨fun h ↦ ⟨fun _ _ ↦ Set.mem_univ _, fun q _ ↦ h q⟩, fun h q ↦ h.2 q (Set.mem_univ q)⟩

/-- Relative Tukey dominance $(P', P) \ge_T (Q', Q)$, holding when there exists a relative Tukey
quotient $\varphi : P \to Q$ from $(P', P)$ to $(Q', Q)$. -/
@[expose] def RelTukeyGe (P' : Set P) (Q' : Set Q) : Prop :=
  ∃ φ : P → Q, IsRelativeTukeyQuotient P' Q' φ

/-- Definitional unfolding of `RelTukeyGe`. -/
lemma relTukeyGe_def (P' : Set P) (Q' : Set Q) :
    RelTukeyGe P' Q' = ∃ φ : P → Q, IsRelativeTukeyQuotient P' Q' φ := rfl

/-- Characterization of `RelTukeyGe` by existence of a relative Tukey quotient. -/
@[grind =]
lemma relTukeyGe_iff {P' : Set P} {Q' : Set Q} :
    RelTukeyGe P' Q' ↔ ∃ φ : P → Q, IsRelativeTukeyQuotient P' Q' φ := Iff.rfl

/-- Converse relative Tukey reducibility $(P', P) \le_T (Q', Q)$, defined as
$(Q', Q) \ge_T (P', P)$. -/
@[expose] def RelTukeyLe (P' : Set P) (Q' : Set Q) : Prop := RelTukeyGe Q' P'

/-- Definitional unfolding of `RelTukeyLe`. -/
lemma relTukeyLe_def (P' : Set P) (Q' : Set Q) : RelTukeyLe P' Q' = RelTukeyGe Q' P' := rfl

/-- Characterization of `RelTukeyLe` in terms of `RelTukeyGe`. -/
@[simp, grind =]
lemma relTukeyLe_iff {P' : Set P} {Q' : Set Q} : RelTukeyLe P' Q' ↔ RelTukeyGe Q' P' := Iff.rfl

/-- Relative Tukey equivalence $(P', P) \equiv_T (Q', Q)$, holding when $(P', P) \ge_T (Q', Q)$ and
$(Q', Q) \ge_T (P', P)$. -/
@[expose] def RelTukeyEquiv (P' : Set P) (Q' : Set Q) : Prop :=
  RelTukeyGe P' Q' ∧ RelTukeyGe Q' P'

/-- Definitional unfolding of `RelTukeyEquiv`. -/
lemma relTukeyEquiv_def (P' : Set P) (Q' : Set Q) :
    RelTukeyEquiv P' Q' = (RelTukeyGe P' Q' ∧ RelTukeyGe Q' P') := rfl

/-- Characterization of `RelTukeyEquiv` as mutual relative Tukey dominance. -/
@[simp, grind =]
lemma relTukeyEquiv_iff {P' : Set P} {Q' : Set Q} :
    RelTukeyEquiv P' Q' ↔ RelTukeyGe P' Q' ∧ RelTukeyGe Q' P' := Iff.rfl

/-- Strict relative Tukey reducibility $(P', P) <_T (Q', Q)$, holding when $(Q', Q) \ge_T (P', P)$
and $(P', P) \not\ge_T (Q', Q)$. -/
@[expose] def RelTukeyLt (P' : Set P) (Q' : Set Q) : Prop :=
  RelTukeyGe Q' P' ∧ ¬ RelTukeyGe P' Q'

/-- Definitional unfolding of `RelTukeyLt`. -/
lemma relTukeyLt_def (P' : Set P) (Q' : Set Q) :
    RelTukeyLt P' Q' = (RelTukeyGe Q' P' ∧ ¬ RelTukeyGe P' Q') := rfl

/-- Characterization of `RelTukeyLt` via strict relative Tukey dominance. -/
@[simp, grind =]
lemma relTukeyLt_iff {P' : Set P} {Q' : Set Q} :
    RelTukeyLt P' Q' ↔ RelTukeyGe Q' P' ∧ ¬ RelTukeyGe P' Q' := Iff.rfl

variable (P Q) in
/-- Absolute Tukey dominance $P \ge_T Q$ on preorders, defined via `RelTukeyGe` on the universal
subsets of $P$ and $Q$. -/
@[expose] def TukeyGe : Prop := RelTukeyGe (Set.univ : Set P) (Set.univ : Set Q)

variable (P Q) in
/-- Definitional unfolding of `TukeyGe`. -/
lemma tukeyGe_def : TukeyGe P Q = RelTukeyGe (Set.univ : Set P) (Set.univ : Set Q) := rfl

/-- Characterization of `TukeyGe` in terms of `RelTukeyGe` on universal subsets. -/
@[simp, grind =]
lemma tukeyGe_iff : TukeyGe P Q ↔ RelTukeyGe (Set.univ : Set P) (Set.univ : Set Q) := Iff.rfl

/-- Absolute Tukey dominance $P \ge_T Q$ holds if and only if there exists a Tukey quotient
$\varphi : P \to Q$. -/
lemma tukeyGe_iff_exists_isTukeyQuotient : TukeyGe P Q ↔ ∃ φ : P → Q, IsTukeyQuotient φ := by
  simp only [tukeyGe_iff, relTukeyGe_iff, isTukeyQuotient_iff_isRelativeTukeyQuotient_univ]

variable (P Q) in
/-- Converse absolute Tukey reducibility $P \le_T Q$, defined as $Q \ge_T P$. -/
@[expose] def TukeyLe : Prop := TukeyGe Q P

variable (P Q) in
/-- Definitional unfolding of `TukeyLe`. -/
lemma tukeyLe_def : TukeyLe P Q = TukeyGe Q P := rfl

/-- Characterization of `TukeyLe` in terms of `TukeyGe`. -/
@[simp, grind =]
lemma tukeyLe_iff : TukeyLe P Q ↔ TukeyGe Q P := Iff.rfl

variable (P Q) in
/-- Absolute Tukey equivalence $P \equiv_T Q$ on preorders, defined via `RelTukeyEquiv` on the
universal subsets of $P$ and $Q$. -/
@[expose] def TukeyEquiv : Prop := RelTukeyEquiv (Set.univ : Set P) (Set.univ : Set Q)

variable (P Q) in
/-- Definitional unfolding of `TukeyEquiv`. -/
lemma tukeyEquiv_def : TukeyEquiv P Q = RelTukeyEquiv (Set.univ : Set P) (Set.univ : Set Q) := rfl

/-- Characterization of `TukeyEquiv` in terms of `RelTukeyEquiv` on universal subsets. -/
@[simp, grind =]
lemma tukeyEquiv_iff : TukeyEquiv P Q ↔ RelTukeyEquiv (Set.univ : Set P) (Set.univ : Set Q) :=
  Iff.rfl

/-- Absolute Tukey equivalence $P \equiv_T Q$ holds if and only if $P \ge_T Q$ and $Q \ge_T P$. -/
lemma tukeyEquiv_iff_tukeyGe : TukeyEquiv P Q ↔ TukeyGe P Q ∧ TukeyGe Q P := Iff.rfl

variable (P Q) in
/-- Strict absolute Tukey reducibility $P <_T Q$, defined via `RelTukeyLt` on the universal subsets
of $P$ and $Q$. -/
@[expose] def TukeyLt : Prop := RelTukeyLt (Set.univ : Set P) (Set.univ : Set Q)

variable (P Q) in
/-- Definitional unfolding of `TukeyLt`. -/
lemma tukeyLt_def : TukeyLt P Q = RelTukeyLt (Set.univ : Set P) (Set.univ : Set Q) := rfl

/-- Characterization of `TukeyLt` in terms of `RelTukeyLt` on universal subsets. -/
@[simp, grind =]
lemma tukeyLt_iff : TukeyLt P Q ↔ RelTukeyLt (Set.univ : Set P) (Set.univ : Set Q) := Iff.rfl

/-- Strict absolute Tukey reducibility $P <_T Q$ holds if and only if $Q \ge_T P$ and
$P \not\ge_T Q$. -/
lemma tukeyLt_iff_tukeyGe : TukeyLt P Q ↔ TukeyGe Q P ∧ ¬ TukeyGe P Q := Iff.rfl

end Definitions

section PointwiseAndDuality

variable {P Q : Type*} [Preorder P] [Preorder Q]

/-- Pointwise contrapositive characterization of relative Tukey quotients: $\varphi : P \to Q$ is a
relative Tukey quotient from $(P', P)$ to $(Q', Q)$ if and only if for every $q' \in Q'$ there
exists $p' \in P'$ such that $q' \le \varphi(p)$ for all $p \ge p'$. -/
theorem isRelativeTukeyQuotient_iff_forall_exists_le {P' : Set P} {Q' : Set Q} {φ : P → Q} :
    IsRelativeTukeyQuotient P' Q' φ ↔
      ∀ q' ∈ Q', ∃ p' ∈ P', ∀ p : P, p' ≤ p → q' ≤ φ p := by
  refine ⟨fun hφ q' hq' ↦ ?_, fun h C hC q' hq' ↦ ?_⟩
  · by_contra! h_contra
    have hC : IsCofinalFor P' {p : P | ¬ q' ≤ φ p} := fun p' hp' ↦ by
      rcases h_contra p' hp' with ⟨p, hle, hnot⟩
      exact ⟨p, hnot, hle⟩
    rcases hφ {p : P | ¬ q' ≤ φ p} hC hq' with ⟨_, ⟨c, hc, rfl⟩, hle⟩
    exact hc hle
  · rcases h q' hq' with ⟨p', hp', hp'_le⟩
    rcases hC hp' with ⟨c, hc, hp'c⟩
    exact ⟨φ c, Set.mem_image_of_mem φ hc, hp'_le c hp'c⟩

/-- Pointwise characterization of absolute Tukey quotients: $\varphi : P \to Q$ is a Tukey quotient
if and only if for every $q \in Q$ there exists $p_0 \in P$ such that $q \le \varphi(p)$ for all
$p \ge p_0$. -/
theorem isTukeyQuotient_iff_forall_exists_le {φ : P → Q} :
    IsTukeyQuotient φ ↔ ∀ q : Q, ∃ p₀ : P, ∀ p : P, p₀ ≤ p → q ≤ φ p := by
  rw [isTukeyQuotient_iff_isRelativeTukeyQuotient_univ,
    isRelativeTukeyQuotient_iff_forall_exists_le]
  simp

/-- Pointwise characterization of relative Tukey dominance `RelTukeyGe P' Q'`. -/
theorem relTukeyGe_iff_exists_forall_exists_le {P' : Set P} {Q' : Set Q} :
    RelTukeyGe P' Q' ↔ ∃ φ : P → Q, ∀ q' ∈ Q', ∃ p' ∈ P', ∀ p : P, p' ≤ p → q' ≤ φ p := by
  simp only [relTukeyGe_iff, isRelativeTukeyQuotient_iff_forall_exists_le]

/-- Pointwise characterization of absolute Tukey dominance `TukeyGe P Q`. -/
theorem tukeyGe_iff_exists_forall_exists_le :
    TukeyGe P Q ↔ ∃ φ : P → Q, ∀ q : Q, ∃ p₀ : P, ∀ p : P, p₀ ≤ p → q ≤ φ p := by
  simp only [tukeyGe_iff_exists_isTukeyQuotient, isTukeyQuotient_iff_forall_exists_le]

/-- The second component $\varphi$ of a relative Galois–Tukey connection $(\psi, \varphi)$ from
$(P', P)$ to $(Q', Q)$ is a relative Tukey quotient. -/
theorem IsRelativeGaloisTukeyConnection.isRelativeTukeyQuotient
    {P' : Set P} {Q' : Set Q} {ψ : Q → P} {φ : P → Q}
    (h : IsRelativeGaloisTukeyConnection P' Q' ψ φ) : IsRelativeTukeyQuotient P' Q' φ :=
  isRelativeTukeyQuotient_iff_forall_exists_le.mpr fun q' hq' ↦ ⟨ψ q', h.1 q' hq', h.2 q' hq'⟩

/-- The first component $\psi$ of a relative Galois–Tukey connection $(\psi, \varphi)$ from
$(P', P)$ to $(Q', Q)$ is a relative Tukey map from $(Q', Q)$ to $(P', P)$. -/
theorem IsRelativeGaloisTukeyConnection.isRelativeTukeyMap
    {P' : Set P} {Q' : Set Q} {ψ : Q → P} {φ : P → Q}
    (h : IsRelativeGaloisTukeyConnection P' Q' ψ φ) : IsRelativeTukeyMap P' Q' ψ :=
  ⟨h.1, fun _ hDQ' ⟨p, hp⟩ ↦ ⟨φ p, fun q hq ↦ h.2 q (hDQ' hq) p (hp (Set.mem_image_of_mem ψ hq))⟩⟩

/-- The second component $\varphi$ of an absolute Galois–Tukey connection $(\psi, \varphi)$ is a
Tukey quotient. -/
theorem IsGaloisTukeyConnection.isTukeyQuotient {ψ : Q → P} {φ : P → Q}
    (h : IsGaloisTukeyConnection ψ φ) : IsTukeyQuotient φ :=
  isTukeyQuotient_iff_forall_exists_le.mpr fun q ↦ ⟨ψ q, h q⟩

/-- The second component $\varphi$ of an absolute Galois–Tukey connection $(\psi, \varphi)$ is a
relative Tukey quotient on the universal subsets. -/
theorem IsGaloisTukeyConnection.isRelativeTukeyQuotient {ψ : Q → P} {φ : P → Q}
    (h : IsGaloisTukeyConnection ψ φ) :
    IsRelativeTukeyQuotient (Set.univ : Set P) (Set.univ : Set Q) φ :=
  isTukeyQuotient_iff_isRelativeTukeyQuotient_univ.mp h.isTukeyQuotient

/-- The first component $\psi$ of an absolute Galois–Tukey connection $(\psi, \varphi)$ is a Tukey
map. -/
theorem IsGaloisTukeyConnection.isTukeyMap {ψ : Q → P} {φ : P → Q}
    (h : IsGaloisTukeyConnection ψ φ) : IsTukeyMap ψ :=
  fun _ ⟨p, hp⟩ ↦ ⟨φ p, fun q hq ↦ h q p (hp hq)⟩

/-- Unconditional Schmidt–Galois–Tukey map duality: $\psi : Q \to P$ is a relative Tukey map from
$(Q', Q)$ to $(P', P)$ if and only if there exists $\varphi : P \to Q$ forming a relative
Galois–Tukey connection $(\psi, \varphi)$ from $(P', P)$ to $(Q', Q)$. -/
theorem isRelativeTukeyMap_iff_exists_isRelativeGaloisTukeyConnection
    {P' : Set P} {Q' : Set Q} {ψ : Q → P} :
    IsRelativeTukeyMap P' Q' ψ ↔
      ∃ φ : P → Q, IsRelativeGaloisTukeyConnection P' Q' ψ φ := by
  refine ⟨fun h ↦ ?_, fun ⟨_, h⟩ ↦ h.isRelativeTukeyMap⟩
  have hbdd : ∀ p : P, ∃ q₀ : Q, ∀ q' ∈ Q', ψ q' ≤ p → q' ≤ q₀ := fun p ↦ by
    rcases h.2 {q' ∈ Q' | ψ q' ≤ p} (fun _ hq ↦ hq.1)
      ⟨p, by rintro _ ⟨_, ⟨_, hle⟩, rfl⟩; exact hle⟩ with ⟨q₀, hq₀⟩
    exact ⟨q₀, fun q' hq' hle ↦ hq₀ ⟨hq', hle⟩⟩
  exact ⟨fun p ↦ (hbdd p).choose, h.1, fun q' hq' p hle ↦ (hbdd p).choose_spec q' hq' hle⟩

/-- Pointwise characterization of absolute Tukey maps: $\psi : Q \to P$ is a Tukey map if and only
if for every $p \in P$ there exists $q_0 \in Q$ such that $\psi(q) \le p$ implies $q \le q_0$ for
all $q \in Q$. -/
theorem isTukeyMap_iff_forall_exists_le {ψ : Q → P} :
    IsTukeyMap ψ ↔ ∀ p : P, ∃ q₀ : Q, ∀ q : Q, ψ q ≤ p → q ≤ q₀ :=
  ⟨fun h p ↦ let ⟨q₀, hq₀⟩ := h (Set.Iic p) ⟨p, fun _ hx ↦ hx⟩; ⟨q₀, fun _ hle ↦ hq₀ hle⟩,
    fun h _ ⟨p, hp⟩ ↦ let ⟨q₀, hq₀⟩ := h p; ⟨q₀, fun q hq ↦ hq₀ q (hp hq)⟩⟩

/-- Unconditional Schmidt–Galois–Tukey map duality: $\psi : Q \to P$ is a Tukey map if and only if
there exists $\varphi : P \to Q$ forming a Galois–Tukey connection $(\psi, \varphi)$. -/
theorem isTukeyMap_iff_exists_isGaloisTukeyConnection {ψ : Q → P} :
    IsTukeyMap ψ ↔ ∃ φ : P → Q, IsGaloisTukeyConnection ψ φ :=
  ⟨fun h ↦
      have h' := isTukeyMap_iff_forall_exists_le.mp h
      ⟨fun p ↦ (h' p).choose, fun q p ↦ (h' p).choose_spec q⟩,
    fun ⟨_, h⟩ ↦ h.isTukeyMap⟩

section NonemptySource

variable [Nonempty P]

/-- When $P$ is nonempty, $\varphi : P \to Q$ is a relative Tukey quotient from $(P', P)$ to
$(Q', Q)$ if and only if there exists $\psi : Q \to P$ forming a relative Galois–Tukey connection
$(\psi, \varphi)$. -/
theorem isRelativeTukeyQuotient_iff_exists_isRelativeGaloisTukeyConnection
    {P' : Set P} {Q' : Set Q} {φ : P → Q} :
    IsRelativeTukeyQuotient P' Q' φ ↔
      ∃ ψ : Q → P, IsRelativeGaloisTukeyConnection P' Q' ψ φ := by
  refine ⟨fun hφ ↦ ?_, fun ⟨_, h⟩ ↦ h.isRelativeTukeyQuotient⟩
  rw [isRelativeTukeyQuotient_iff_forall_exists_le] at hφ
  rcases ‹Nonempty P› with ⟨p₀⟩
  classical
  let ψ : Q → P := fun q ↦ if hq : q ∈ Q' then (hφ q hq).choose else p₀
  refine ⟨ψ, fun q' hq' ↦ ?_, fun q' hq' p hp ↦ ?_⟩
  · simp only [ψ, hq', ↓reduceDIte]
    exact (hφ q' hq').choose_spec.1
  · simp only [ψ, hq', ↓reduceDIte] at hp
    exact (hφ q' hq').choose_spec.2 p hp

/-- When $P$ is nonempty, $\varphi : P \to Q$ is a Tukey quotient if and only if there exists
$\psi : Q \to P$ forming a Galois–Tukey connection $(\psi, \varphi)$. -/
theorem isTukeyQuotient_iff_exists_isGaloisTukeyConnection {φ : P → Q} :
    IsTukeyQuotient φ ↔ ∃ ψ : Q → P, IsGaloisTukeyConnection ψ φ := by
  rw [isTukeyQuotient_iff_isRelativeTukeyQuotient_univ,
    isRelativeTukeyQuotient_iff_exists_isRelativeGaloisTukeyConnection]
  exact exists_congr fun _ ↦ isGaloisTukeyConnection_iff_isRelativeGaloisTukeyConnection_univ.symm

/-- Three-way equivalence (`List.TFAE`) for a relative Tukey quotient $\varphi : P \to Q$ out of a
nonempty preorder $P$. -/
theorem isRelativeTukeyQuotient_tfae {P' : Set P} {Q' : Set Q} {φ : P → Q} :
    [IsRelativeTukeyQuotient P' Q' φ,
      ∀ q' ∈ Q', ∃ p' ∈ P', ∀ p : P, p' ≤ p → q' ≤ φ p,
      ∃ ψ : Q → P, IsRelativeGaloisTukeyConnection P' Q' ψ φ].TFAE := by
  tfae_have 1 ↔ 2 := isRelativeTukeyQuotient_iff_forall_exists_le
  tfae_have 1 ↔ 3 := isRelativeTukeyQuotient_iff_exists_isRelativeGaloisTukeyConnection
  tfae_finish

/-- When $P$ is nonempty, $(P', P) \ge_T (Q', Q)$ if and only if there exists a relative
Galois–Tukey connection $(\psi, \varphi)$ from $(P', P)$ to $(Q', Q)$. -/
theorem relTukeyGe_iff_exists_isRelativeGaloisTukeyConnection {P' : Set P} {Q' : Set Q} :
    RelTukeyGe P' Q' ↔
      ∃ (ψ : Q → P) (φ : P → Q), IsRelativeGaloisTukeyConnection P' Q' ψ φ := by
  rw [relTukeyGe_iff,
    exists_congr (fun _ ↦ isRelativeTukeyQuotient_iff_exists_isRelativeGaloisTukeyConnection),
    exists_comm]

/-- When $P$ is nonempty, $(P', P) \ge_T (Q', Q)$ if and only if there exists a relative Tukey map
$\psi : Q \to P$ from $(Q', Q)$ to $(P', P)$. -/
theorem relTukeyGe_iff_exists_isRelativeTukeyMap {P' : Set P} {Q' : Set Q} :
    RelTukeyGe P' Q' ↔ ∃ ψ : Q → P, IsRelativeTukeyMap P' Q' ψ := by
  rw [relTukeyGe_iff_exists_isRelativeGaloisTukeyConnection]
  exact exists_congr fun _ ↦ isRelativeTukeyMap_iff_exists_isRelativeGaloisTukeyConnection.symm

/-- Schmidt–Galois–Tukey duality (`List.TFAE`) for relative Tukey dominance $(P', P) \ge_T (Q', Q)$
when $P$ is nonempty. -/
theorem relTukeyGe_tfae {P' : Set P} {Q' : Set Q} :
    [RelTukeyGe P' Q',
      ∃ (ψ : Q → P) (φ : P → Q), IsRelativeGaloisTukeyConnection P' Q' ψ φ,
      ∃ ψ : Q → P, IsRelativeTukeyMap P' Q' ψ].TFAE := by
  tfae_have 1 ↔ 2 := relTukeyGe_iff_exists_isRelativeGaloisTukeyConnection
  tfae_have 1 ↔ 3 := relTukeyGe_iff_exists_isRelativeTukeyMap
  tfae_finish

end NonemptySource

/-- If an empty preorder $P$ Tukey dominates $Q$ ($P \ge_T Q$), then $Q$ is also empty. -/
theorem isEmpty_of_tukeyGe [IsEmpty P] (h : TukeyGe P Q) : IsEmpty Q :=
  let ⟨φ, hφ⟩ := tukeyGe_iff_exists_isTukeyQuotient.mp h
  isCofinal_empty_iff.mp (Set.image_empty φ ▸ hφ ∅ .of_isEmpty)

/-- Unconditional absolute Galois–Tukey duality: $P \ge_T Q$ if and only if there exists a
Galois–Tukey connection $(\psi, \varphi)$ between $P$ and $Q$. -/
theorem tukeyGe_iff_exists_isGaloisTukeyConnection :
    TukeyGe P Q ↔ ∃ (ψ : Q → P) (φ : P → Q), IsGaloisTukeyConnection ψ φ := by
  refine ⟨fun h ↦ ?_,
    fun ⟨_, φ, h⟩ ↦ tukeyGe_iff_exists_isTukeyQuotient.mpr ⟨φ, h.isTukeyQuotient⟩⟩
  rcases isEmpty_or_nonempty P with hP | hP
  · have hQ : IsEmpty Q := isEmpty_of_tukeyGe h
    exact ⟨hQ.elim, hP.elim, fun q ↦ hQ.elim q⟩
  · rcases tukeyGe_iff_exists_isTukeyQuotient.mp h with ⟨φ, hφ⟩
    rcases isTukeyQuotient_iff_exists_isGaloisTukeyConnection.mp hφ with ⟨ψ, hψφ⟩
    exact ⟨ψ, φ, hψφ⟩

/-- Unconditional absolute Tukey map duality: $P \ge_T Q$ if and only if there exists a Tukey map
$\psi : Q \to P$. -/
theorem tukeyGe_iff_exists_isTukeyMap :
    TukeyGe P Q ↔ ∃ ψ : Q → P, IsTukeyMap ψ := by
  rw [tukeyGe_iff_exists_isGaloisTukeyConnection]
  exact exists_congr fun _ ↦ isTukeyMap_iff_exists_isGaloisTukeyConnection.symm

/-- Unconditional Schmidt–Galois–Tukey duality (`List.TFAE`) for absolute Tukey dominance
$P \ge_T Q$. -/
theorem tukeyGe_tfae :
    [TukeyGe P Q,
      ∃ (ψ : Q → P) (φ : P → Q), IsGaloisTukeyConnection ψ φ,
      ∃ ψ : Q → P, IsTukeyMap ψ].TFAE := by
  tfae_have 1 ↔ 2 := tukeyGe_iff_exists_isGaloisTukeyConnection
  tfae_have 1 ↔ 3 := tukeyGe_iff_exists_isTukeyMap
  tfae_finish

/-- When $P$ is empty and $Q$ is nonempty, $(\emptyset, P) \ge_T (\emptyset, Q)$ holds vacuously
even though no relative Tukey map $\psi : Q \to P$ exists, showing that `[Nonempty P]` cannot be
omitted from relative Galois–Tukey duality. -/
theorem relTukeyGe_empty_and_not_exists_isRelativeTukeyMap [IsEmpty P] [Nonempty Q] :
    RelTukeyGe (∅ : Set P) (∅ : Set Q) ∧
      ¬ ∃ ψ : Q → P, IsRelativeTukeyMap (∅ : Set P) (∅ : Set Q) ψ :=
  ⟨⟨isEmptyElim, fun _ _ _ hq' ↦ False.elim (Set.notMem_empty _ hq')⟩,
    fun ⟨ψ, _⟩ ↦ ‹Nonempty Q›.elim fun q ↦ isEmptyElim (ψ q)⟩

/-- Every monotone Galois connection $\psi \dashv \varphi$ (`GaloisConnection ψ φ`) is a
Galois–Tukey connection. -/
theorem GaloisConnection.isGaloisTukeyConnection {ψ : Q → P} {φ : P → Q}
    (gc : GaloisConnection ψ φ) : IsGaloisTukeyConnection ψ φ :=
  fun q p hle ↦ (gc q p).mp hle

/-- The upper adjoint $\varphi$ of a Galois connection $\psi \dashv \varphi$ is a Tukey quotient. -/
theorem GaloisConnection.isTukeyQuotient {ψ : Q → P} {φ : P → Q}
    (gc : GaloisConnection ψ φ) : IsTukeyQuotient φ :=
  (GaloisConnection.isGaloisTukeyConnection gc).isTukeyQuotient

/-- The lower adjoint $\psi$ of a Galois connection $\psi \dashv \varphi$ is a Tukey map. -/
theorem GaloisConnection.isTukeyMap {ψ : Q → P} {φ : P → Q}
    (gc : GaloisConnection ψ φ) : IsTukeyMap ψ :=
  (GaloisConnection.isGaloisTukeyConnection gc).isTukeyMap

/-- Any Galois connection $\psi : Q \to P \dashv \varphi : P \to Q$ witnesses $P \ge_T Q$. -/
theorem GaloisConnection.tukeyGe {ψ : Q → P} {φ : P → Q}
    (gc : GaloisConnection ψ φ) : TukeyGe P Q :=
  tukeyGe_iff_exists_isTukeyQuotient.mpr ⟨φ, GaloisConnection.isTukeyQuotient gc⟩

/-- Any order isomorphism $P \simeq_o Q$ witnesses $P \ge_T Q$. -/
theorem OrderIso.tukeyGe (e : P ≃o Q) : TukeyGe P Q :=
  GaloisConnection.tukeyGe e.symm.to_galoisConnection

/-- Order-isomorphic preorders $P \simeq_o Q$ are Tukey equivalent ($P \equiv_T Q$). -/
theorem OrderIso.tukeyEquiv (e : P ≃o Q) : TukeyEquiv P Q :=
  tukeyEquiv_iff_tukeyGe.mpr ⟨OrderIso.tukeyGe e, OrderIso.tukeyGe e.symm⟩

end PointwiseAndDuality

section PreorderAndCongruenceLaws

variable {P Q R : Type*} [Preorder P] [Preorder Q] [Preorder R]

/-- The identity map on $P$ is a relative Tukey quotient from $(P', P)$ to $(P', P)$. -/
theorem IsRelativeTukeyQuotient.id (P' : Set P) : IsRelativeTukeyQuotient P' P' id :=
  fun _ hC ↦ by simpa using hC

/-- Composition of relative Tukey quotients is a relative Tukey quotient. -/
theorem IsRelativeTukeyQuotient.comp {P' : Set P} {Q' : Set Q} {R' : Set R}
    {φ : P → Q} {χ : Q → R}
    (hχ : IsRelativeTukeyQuotient Q' R' χ) (hφ : IsRelativeTukeyQuotient P' Q' φ) :
    IsRelativeTukeyQuotient P' R' (χ ∘ φ) :=
  fun C hC ↦ Set.image_comp χ φ C ▸ hχ (φ '' C) (hφ C hC)

/-- Upward monotonicity of `IsRelativeTukeyQuotient` in the source subset $P'$. -/
theorem IsRelativeTukeyQuotient.mono_left {P₁' P₂' : Set P} {Q' : Set Q} {φ : P → Q}
    (h : P₁' ⊆ P₂') (hφ : IsRelativeTukeyQuotient P₁' Q' φ) :
    IsRelativeTukeyQuotient P₂' Q' φ :=
  fun C hC ↦ hφ C (hC.mono_left h)

/-- Downward monotonicity of `IsRelativeTukeyQuotient` in the target subset $Q'$. -/
theorem IsRelativeTukeyQuotient.mono_right {P' : Set P} {Q₁' Q₂' : Set Q} {φ : P → Q}
    (h : Q₂' ⊆ Q₁') (hφ : IsRelativeTukeyQuotient P' Q₁' φ) :
    IsRelativeTukeyQuotient P' Q₂' φ :=
  fun C hC ↦ (hφ C hC).mono_left h

/-- The identity map on $P$ is an absolute Tukey quotient. -/
theorem IsTukeyQuotient.id : IsTukeyQuotient (id : P → P) :=
  fun _ hC ↦ by simpa using hC

/-- Composition of absolute Tukey quotients is an absolute Tukey quotient. -/
theorem IsTukeyQuotient.comp {φ : P → Q} {χ : Q → R}
    (hχ : IsTukeyQuotient χ) (hφ : IsTukeyQuotient φ) : IsTukeyQuotient (χ ∘ φ) :=
  fun C hC ↦ Set.image_comp χ φ C ▸ hχ (φ '' C) (hφ C hC)

/-- The identity map on $P$ is a relative Tukey map from $(P', P)$ to $(P', P)$. -/
theorem IsRelativeTukeyMap.id (P' : Set P) : IsRelativeTukeyMap P' P' id :=
  ⟨fun _ h ↦ h, fun _ _ hD ↦ by rwa [Set.image_id] at hD⟩

/-- Composition of relative Tukey maps is a relative Tukey map. -/
theorem IsRelativeTukeyMap.comp {P' : Set P} {Q' : Set Q} {R' : Set R}
    {ψ₁ : Q → P} {ψ₂ : R → Q}
    (h₁ : IsRelativeTukeyMap P' Q' ψ₁) (h₂ : IsRelativeTukeyMap Q' R' ψ₂) :
    IsRelativeTukeyMap P' R' (ψ₁ ∘ ψ₂) :=
  ⟨fun r' hr' ↦ h₁.1 (ψ₂ r') (h₂.1 r' hr'), fun E hE hbdd ↦
    h₂.2 E hE (h₁.2 (ψ₂ '' E) (by rintro _ ⟨r, hr, rfl⟩; exact h₂.1 r (hE hr))
      (Set.image_comp ψ₁ ψ₂ E ▸ hbdd))⟩

/-- Upward monotonicity of `IsRelativeTukeyMap` in the target-carrier subset $P'$. -/
theorem IsRelativeTukeyMap.mono_left {P₁' P₂' : Set P} {Q' : Set Q} {ψ : Q → P}
    (h : P₁' ⊆ P₂') (hψ : IsRelativeTukeyMap P₁' Q' ψ) : IsRelativeTukeyMap P₂' Q' ψ :=
  ⟨fun q' hq' ↦ h (hψ.1 q' hq'), hψ.2⟩

/-- Downward monotonicity of `IsRelativeTukeyMap` in the domain subset $Q'$. -/
theorem IsRelativeTukeyMap.mono_right {P' : Set P} {Q₁' Q₂' : Set Q} {ψ : Q → P}
    (h : Q₂' ⊆ Q₁') (hψ : IsRelativeTukeyMap P' Q₁' ψ) : IsRelativeTukeyMap P' Q₂' ψ :=
  ⟨fun q' hq' ↦ hψ.1 q' (h hq'), fun D hD ↦ hψ.2 D (hD.trans h)⟩

/-- The identity map on $P$ is an absolute Tukey map. -/
theorem IsTukeyMap.id : IsTukeyMap (id : P → P) := fun _ hB ↦ hB

/-- Composition of absolute Tukey maps is an absolute Tukey map. -/
theorem IsTukeyMap.comp {ψ₁ : Q → P} {ψ₂ : R → Q}
    (h₁ : IsTukeyMap ψ₁) (h₂ : IsTukeyMap ψ₂) : IsTukeyMap (ψ₁ ∘ ψ₂) :=
  fun B hB ↦ h₂ (ψ₁ ⁻¹' B) (h₁ B hB)

/-- The pair of identity maps $(\mathrm{id}, \mathrm{id})$ is a relative Galois–Tukey connection on
$(P', P)$. -/
theorem IsRelativeGaloisTukeyConnection.id (P' : Set P) :
    IsRelativeGaloisTukeyConnection P' P' id id :=
  ⟨fun _ h ↦ h, fun _ _ _ hle ↦ hle⟩

/-- Composition of relative Galois–Tukey connections is a relative Galois–Tukey connection. -/
theorem IsRelativeGaloisTukeyConnection.comp {P' : Set P} {Q' : Set Q} {R' : Set R}
    {ψ₁ : Q → P} {φ₁ : P → Q} {ψ₂ : R → Q} {φ₂ : Q → R}
    (h₁ : IsRelativeGaloisTukeyConnection P' Q' ψ₁ φ₁)
    (h₂ : IsRelativeGaloisTukeyConnection Q' R' ψ₂ φ₂) :
    IsRelativeGaloisTukeyConnection P' R' (ψ₁ ∘ ψ₂) (φ₂ ∘ φ₁) :=
  ⟨fun r' hr' ↦ h₁.1 (ψ₂ r') (h₂.1 r' hr'),
    fun r' hr' p hle ↦ h₂.2 r' hr' (φ₁ p) (h₁.2 (ψ₂ r') (h₂.1 r' hr') p hle)⟩

/-- The pair of identity maps $(\mathrm{id}, \mathrm{id})$ is an absolute Galois–Tukey
connection. -/
theorem IsGaloisTukeyConnection.id : IsGaloisTukeyConnection (id : P → P) id :=
  fun _ _ hle ↦ hle

/-- Composition of absolute Galois–Tukey connections is an absolute Galois–Tukey connection. -/
theorem IsGaloisTukeyConnection.comp {ψ₁ : Q → P} {φ₁ : P → Q} {ψ₂ : R → Q} {φ₂ : Q → R}
    (h₁ : IsGaloisTukeyConnection ψ₁ φ₁) (h₂ : IsGaloisTukeyConnection ψ₂ φ₂) :
    IsGaloisTukeyConnection (ψ₁ ∘ ψ₂) (φ₂ ∘ φ₁) :=
  fun r p hle ↦ h₂ r (φ₁ p) (h₁ (ψ₂ r) p hle)

/-- Reflexivity of relative Tukey dominance `RelTukeyGe`. -/
theorem RelTukeyGe.refl (P' : Set P) : RelTukeyGe P' P' :=
  ⟨id, IsRelativeTukeyQuotient.id P'⟩

/-- Transitivity of relative Tukey dominance `RelTukeyGe`. -/
theorem RelTukeyGe.trans {P' : Set P} {Q' : Set Q} {R' : Set R}
    (hPQ : RelTukeyGe P' Q') (hQR : RelTukeyGe Q' R') : RelTukeyGe P' R' :=
  let ⟨φ, hφ⟩ := hPQ; let ⟨χ, hχ⟩ := hQR; ⟨χ ∘ φ, hχ.comp hφ⟩

/-- Upward monotonicity of `RelTukeyGe` in the first subset argument. -/
theorem RelTukeyGe.mono_left {P₁' P₂' : Set P} {Q' : Set Q}
    (h : P₁' ⊆ P₂') (hPQ : RelTukeyGe P₁' Q') : RelTukeyGe P₂' Q' :=
  let ⟨φ, hφ⟩ := hPQ; ⟨φ, hφ.mono_left h⟩

/-- Downward monotonicity of `RelTukeyGe` in the second subset argument. -/
theorem RelTukeyGe.mono_right {P' : Set P} {Q₁' Q₂' : Set Q}
    (h : Q₂' ⊆ Q₁') (hPQ : RelTukeyGe P' Q₁') : RelTukeyGe P' Q₂' :=
  let ⟨φ, hφ⟩ := hPQ; ⟨φ, hφ.mono_right h⟩

/-- Reflexivity of converse relative Tukey reducibility `RelTukeyLe`. -/
theorem RelTukeyLe.refl (P' : Set P) : RelTukeyLe P' P' := RelTukeyGe.refl P'

/-- Transitivity of converse relative Tukey reducibility `RelTukeyLe`. -/
theorem RelTukeyLe.trans {P' : Set P} {Q' : Set Q} {R' : Set R}
    (hPQ : RelTukeyLe P' Q') (hQR : RelTukeyLe Q' R') : RelTukeyLe P' R' :=
  RelTukeyGe.trans hQR hPQ

/-- Reflexivity of relative Tukey equivalence `RelTukeyEquiv`. -/
theorem RelTukeyEquiv.refl (P' : Set P) : RelTukeyEquiv P' P' :=
  ⟨RelTukeyGe.refl P', RelTukeyGe.refl P'⟩

/-- Symmetry of relative Tukey equivalence `RelTukeyEquiv`. -/
theorem RelTukeyEquiv.symm {P' : Set P} {Q' : Set Q} (h : RelTukeyEquiv P' Q') :
    RelTukeyEquiv Q' P' := ⟨h.2, h.1⟩

/-- Transitivity of relative Tukey equivalence `RelTukeyEquiv`. -/
theorem RelTukeyEquiv.trans {P' : Set P} {Q' : Set Q} {R' : Set R}
    (hPQ : RelTukeyEquiv P' Q') (hQR : RelTukeyEquiv Q' R') : RelTukeyEquiv P' R' :=
  ⟨hPQ.1.trans hQR.1, hQR.2.trans hPQ.2⟩

/-- Irreflexivity of strict relative Tukey reducibility `RelTukeyLt`. -/
theorem RelTukeyLt.irrefl (P' : Set P) : ¬ RelTukeyLt P' P' :=
  fun h ↦ h.2 (RelTukeyGe.refl P')

/-- Asymmetry of strict relative Tukey reducibility `RelTukeyLt`. -/
theorem RelTukeyLt.asymm {P' : Set P} {Q' : Set Q} (h : RelTukeyLt P' Q') :
    ¬ RelTukeyLt Q' P' := fun h' ↦ h.2 h'.1

/-- Transitivity of strict relative Tukey reducibility `RelTukeyLt`. -/
theorem RelTukeyLt.trans {P' : Set P} {Q' : Set Q} {R' : Set R}
    (hPQ : RelTukeyLt P' Q') (hQR : RelTukeyLt Q' R') : RelTukeyLt P' R' :=
  ⟨hQR.1.trans hPQ.1, fun hPR ↦ hPQ.2 (hPR.trans hQR.1)⟩

/-- Left congruence of strict relative Tukey reducibility `RelTukeyLt` under `RelTukeyEquiv`. -/
theorem RelTukeyLt.congr_left {P' : Set P} {Q' : Set Q} {R' : Set R}
    (heq : RelTukeyEquiv P' Q') (hlt : RelTukeyLt P' R') : RelTukeyLt Q' R' :=
  ⟨hlt.1.trans heq.1, fun hge ↦ hlt.2 (heq.1.trans hge)⟩

/-- Right congruence of strict relative Tukey reducibility `RelTukeyLt` under `RelTukeyEquiv`. -/
theorem RelTukeyLt.congr_right {P' : Set P} {Q' : Set Q} {R' : Set R}
    (heq : RelTukeyEquiv Q' R') (hlt : RelTukeyLt P' Q') : RelTukeyLt P' R' :=
  ⟨heq.2.trans hlt.1, fun hge ↦ hlt.2 (hge.trans heq.2)⟩

/-- Left invariance of `RelTukeyLt` under relative Tukey equivalence. -/
theorem RelTukeyEquiv.relTukeyLt_iff_left {P' : Set P} {Q' : Set Q} {R' : Set R}
    (heq : RelTukeyEquiv P' Q') : RelTukeyLt P' R' ↔ RelTukeyLt Q' R' :=
  ⟨fun h ↦ h.congr_left heq, fun h ↦ h.congr_left heq.symm⟩

/-- Right invariance of `RelTukeyLt` under relative Tukey equivalence. -/
theorem RelTukeyEquiv.relTukeyLt_iff_right {P' : Set P} {Q' : Set Q} {R' : Set R}
    (heq : RelTukeyEquiv Q' R') : RelTukeyLt P' Q' ↔ RelTukeyLt P' R' :=
  ⟨fun h ↦ h.congr_right heq, fun h ↦ h.congr_right heq.symm⟩

variable (P) in
/-- Reflexivity of absolute Tukey dominance `TukeyGe`. -/
theorem TukeyGe.refl : TukeyGe P P := RelTukeyGe.refl (Set.univ : Set P)

/-- Transitivity of absolute Tukey dominance `TukeyGe`. -/
theorem TukeyGe.trans (hPQ : TukeyGe P Q) (hQR : TukeyGe Q R) : TukeyGe P R :=
  RelTukeyGe.trans hPQ hQR

variable (P) in
/-- Reflexivity of converse absolute Tukey reducibility `TukeyLe`. -/
theorem TukeyLe.refl : TukeyLe P P := TukeyGe.refl P

/-- Transitivity of converse absolute Tukey reducibility `TukeyLe`. -/
theorem TukeyLe.trans (hPQ : TukeyLe P Q) (hQR : TukeyLe Q R) : TukeyLe P R :=
  TukeyGe.trans hQR hPQ

variable (P) in
/-- Reflexivity of absolute Tukey equivalence `TukeyEquiv`. -/
theorem TukeyEquiv.refl : TukeyEquiv P P := RelTukeyEquiv.refl (Set.univ : Set P)

/-- Symmetry of absolute Tukey equivalence `TukeyEquiv`. -/
theorem TukeyEquiv.symm (h : TukeyEquiv P Q) : TukeyEquiv Q P := RelTukeyEquiv.symm h

/-- Transitivity of absolute Tukey equivalence `TukeyEquiv`. -/
theorem TukeyEquiv.trans (hPQ : TukeyEquiv P Q) (hQR : TukeyEquiv Q R) : TukeyEquiv P R :=
  RelTukeyEquiv.trans hPQ hQR

variable (P) in
/-- Irreflexivity of strict absolute Tukey reducibility `TukeyLt`. -/
theorem TukeyLt.irrefl : ¬ TukeyLt P P := RelTukeyLt.irrefl (Set.univ : Set P)

/-- Asymmetry of strict absolute Tukey reducibility `TukeyLt`. -/
theorem TukeyLt.asymm (h : TukeyLt P Q) : ¬ TukeyLt Q P := RelTukeyLt.asymm h

/-- Transitivity of strict absolute Tukey reducibility `TukeyLt`. -/
theorem TukeyLt.trans (hPQ : TukeyLt P Q) (hQR : TukeyLt Q R) : TukeyLt P R :=
  RelTukeyLt.trans hPQ hQR

/-- Left congruence of strict absolute Tukey reducibility `TukeyLt` under `TukeyEquiv`. -/
theorem TukeyLt.congr_left (heq : TukeyEquiv P Q) (hlt : TukeyLt P R) : TukeyLt Q R :=
  RelTukeyLt.congr_left heq hlt

/-- Right congruence of strict absolute Tukey reducibility `TukeyLt` under `TukeyEquiv`. -/
theorem TukeyLt.congr_right (heq : TukeyEquiv Q R) (hlt : TukeyLt P Q) : TukeyLt P R :=
  RelTukeyLt.congr_right heq hlt

/-- Left invariance of `TukeyLt` under absolute Tukey equivalence. -/
theorem TukeyEquiv.tukeyLt_iff_left (heq : TukeyEquiv P Q) : TukeyLt P R ↔ TukeyLt Q R :=
  RelTukeyEquiv.relTukeyLt_iff_left heq

/-- Right invariance of `TukeyLt` under absolute Tukey equivalence. -/
theorem TukeyEquiv.tukeyLt_iff_right (heq : TukeyEquiv Q R) : TukeyLt P Q ↔ TukeyLt P R :=
  RelTukeyEquiv.relTukeyLt_iff_right heq

end PreorderAndCongruenceLaws

section CofinalityAndTop

/-- Universe-lifted cofinality monotonicity for Tukey quotients: if $\varphi : P \to Q$ is a Tukey
quotient, then $\mathrm{cof}(Q) \le \mathrm{cof}(P)$ up to `Cardinal.lift`. -/
theorem IsTukeyQuotient.cof_le_lift {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    {φ : P → Q} (hφ : IsTukeyQuotient φ) :
    Cardinal.lift.{u} (Order.cof Q) ≤ Cardinal.lift.{v} (Order.cof P) := by
  rw [Order.le_lift_cof_iff]
  exact fun C hC ↦ (Cardinal.lift_le.2 <| Order.cof_le (hφ C hC)).trans Cardinal.mk_image_le_lift

/-- Universe-lifted cofinality monotonicity under $P \ge_T Q$. -/
theorem TukeyGe.cof_le_lift {P : Type u} {Q : Type v} [Preorder P] [Preorder Q] (h : TukeyGe P Q) :
    Cardinal.lift.{u} (Order.cof Q) ≤ Cardinal.lift.{v} (Order.cof P) :=
  let ⟨_, hφ⟩ := tukeyGe_iff_exists_isTukeyQuotient.mp h; hφ.cof_le_lift

/-- Same-universe cofinality monotonicity: $P \ge_T Q$ implies
$\mathrm{cof}(Q) \le \mathrm{cof}(P)$. -/
theorem TukeyGe.cof_le {P Q : Type u} [Preorder P] [Preorder Q] (h : TukeyGe P Q) :
    Order.cof Q ≤ Order.cof P := by
  simpa using h.cof_le_lift

/-- Universe-lifted cofinality invariance under Tukey equivalence $P \equiv_T Q$. -/
theorem TukeyEquiv.lift_cof_congr {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    (h : TukeyEquiv P Q) : Cardinal.lift.{v} (Order.cof P) = Cardinal.lift.{u} (Order.cof Q) :=
  let ⟨hPQ, hQP⟩ := tukeyEquiv_iff_tukeyGe.mp h; le_antisymm hQP.cof_le_lift hPQ.cof_le_lift

/-- Same-universe cofinality invariance under Tukey equivalence $P \equiv_T Q$. -/
theorem TukeyEquiv.cof_congr {P Q : Type u} [Preorder P] [Preorder Q] (h : TukeyEquiv P Q) :
    Order.cof P = Order.cof Q := by
  simpa using h.lift_cof_congr

/-- If $Q' \subseteq Q$ is bounded above in $Q$ and $Q' \neq \emptyset \implies P' \neq \emptyset$,
then $(P', P) \ge_T (Q', Q)$. -/
theorem RelTukeyGe.of_bddAbove {P Q : Type*} [Preorder P] [Preorder Q]
    {P' : Set P} {Q' : Set Q} (hPQ' : Q'.Nonempty → P'.Nonempty) (hQ' : BddAbove Q') :
    RelTukeyGe P' Q' :=
  let ⟨u, hu⟩ := hQ'
  relTukeyGe_iff_exists_forall_exists_le.mpr ⟨fun _ ↦ u, fun q' hq' ↦
    let ⟨p₀, hp₀⟩ := hPQ' ⟨q', hq'⟩; ⟨p₀, hp₀, fun _ _ ↦ hu hq'⟩⟩

/-- If $P'$ is nonempty and $Q'$ is bounded above in $Q$, then $(P', P) \ge_T (Q', Q)$. -/
theorem RelTukeyGe.of_nonempty_of_bddAbove {P Q : Type*} [Preorder P] [Preorder Q]
    {P' : Set P} {Q' : Set Q} (hP' : P'.Nonempty) (hQ' : BddAbove Q') :
    RelTukeyGe P' Q' :=
  RelTukeyGe.of_bddAbove (fun _ ↦ hP') hQ'

/-- Boundedness transfers along `RelTukeyGe`: if $P'$ is bounded above in $P$ and
$(P', P) \ge_T (Q', Q)$, then $Q'$ is bounded above in $Q$. -/
theorem BddAbove.of_relTukeyGe {P Q : Type*} [Preorder P] [Preorder Q]
    {P' : Set P} {Q' : Set Q} (hP' : BddAbove P') (hPQ : RelTukeyGe P' Q') : BddAbove Q' := by
  rcases hP' with ⟨p₀, hp₀⟩
  rcases hPQ with ⟨φ, hφ⟩
  refine ⟨φ p₀, fun q' hq' ↦ ?_⟩
  rcases hφ {p₀} (fun _ hp' ↦ ⟨p₀, Set.mem_singleton p₀, hp₀ hp'⟩) hq' with ⟨_, ⟨c, hc, rfl⟩, hle⟩
  exact Set.mem_singleton_iff.mp hc ▸ hle

/-- Every nonempty preorder $P$ Tukey dominates any preorder $Q$ with a top element (`OrderTop Q`).
-/
theorem tukeyGe_of_orderTop (P Q : Type*) [Preorder P] [Preorder Q] [Nonempty P] [OrderTop Q] :
    TukeyGe P Q :=
  RelTukeyGe.of_nonempty_of_bddAbove Set.univ_nonempty ⟨⊤, fun _ _ ↦ le_top⟩

/-- Any two preorders possessing top elements are Tukey equivalent. -/
theorem tukeyEquiv_of_orderTop (P Q : Type*) [Preorder P] [Preorder Q] [OrderTop P] [OrderTop Q] :
    TukeyEquiv P Q :=
  have : Nonempty P := ⟨⊤⟩
  have : Nonempty Q := ⟨⊤⟩
  ⟨tukeyGe_of_orderTop P Q, tukeyGe_of_orderTop Q P⟩

/-- A preorder $P$ with a top element cannot Tukey dominate a preorder $Q$ with no top element
(`NoTopOrder Q`). -/
theorem not_tukeyGe_of_orderTop_of_noTopOrder (P Q : Type*)
    [Preorder P] [Preorder Q] [OrderTop P] [NoTopOrder Q] : ¬ TukeyGe P Q := fun h ↦
  let ⟨u, hu⟩ := BddAbove.of_relTukeyGe ⟨⊤, fun _ _ ↦ le_top⟩ h
  let ⟨q, hq⟩ := exists_not_le u
  hq (hu (Set.mem_univ q))

/-- A preorder $P$ with a top element is strictly Tukey reducible to any nonempty preorder $Q$
with no top element ($P <_T Q$). -/
theorem tukeyLt_of_orderTop_of_noTopOrder (P Q : Type*)
    [Preorder P] [Preorder Q] [OrderTop P] [Nonempty Q] [NoTopOrder Q] : TukeyLt P Q :=
  tukeyLt_iff_tukeyGe.mpr ⟨tukeyGe_of_orderTop Q P, not_tukeyGe_of_orderTop_of_noTopOrder P Q⟩

end CofinalityAndTop

section NontrivialWitnesses

/-- Non-vacuity witness: `IsRelativeTukeyQuotient` holds for the doubling map on `ℕ`. -/
theorem exists_isRelativeTukeyQuotient_nontrivial :
    ∃ (P : Type) (_ : Preorder P) (_ : Nontrivial P) (P' : Set P) (φ : P → P),
      P'.Nonempty ∧ IsRelativeTukeyQuotient P' P' φ :=
  ⟨ℕ, inferInstance, inferInstance, Set.univ, fun n ↦ 2 * n, Set.univ_nonempty,
    isRelativeTukeyQuotient_iff_forall_exists_le.mpr
      fun q' _ ↦ ⟨q', Set.mem_univ q', fun _ hp ↦ by omega⟩⟩

/-- Non-tautology witness: `IsRelativeTukeyQuotient` fails for a constant map on `(univ, ℕ)`. -/
theorem exists_not_isRelativeTukeyQuotient_nontrivial :
    ∃ (P : Type) (_ : Preorder P) (_ : Nontrivial P) (P' : Set P) (φ : P → P),
      ¬ IsRelativeTukeyQuotient P' P' φ :=
  ⟨ℕ, inferInstance, inferInstance, Set.univ, fun _ ↦ 0, fun h ↦
    let ⟨p', _, hp'⟩ := isRelativeTukeyQuotient_iff_forall_exists_le.mp h 1 (Set.mem_univ 1)
    Nat.succ_ne_zero 0 (Nat.le_zero.mp (hp' p' le_rfl))⟩

/-- Non-vacuity witness: `IsTukeyQuotient` holds for `fun n ↦ n + 1` on `ℕ`. -/
theorem exists_isTukeyQuotient_nontrivial :
    ∃ (P : Type) (_ : Preorder P) (_ : Nontrivial P) (φ : P → P), IsTukeyQuotient φ :=
  ⟨ℕ, inferInstance, inferInstance, fun n ↦ n + 1,
    isTukeyQuotient_iff_forall_exists_le.mpr fun q ↦ ⟨q, fun _ ↦ Nat.le_succ_of_le⟩⟩

/-- Non-tautology witness: `IsTukeyQuotient` fails for `fun _ ↦ 0` on `ℕ`. -/
theorem exists_not_isTukeyQuotient_nontrivial :
    ∃ (P : Type) (_ : Preorder P) (_ : Nontrivial P) (φ : P → P), ¬ IsTukeyQuotient φ :=
  ⟨ℕ, inferInstance, inferInstance, fun _ ↦ 0, fun h ↦
    let ⟨p₀, hp₀⟩ := isTukeyQuotient_iff_forall_exists_le.mp h 1
    Nat.succ_ne_zero 0 (Nat.le_zero.mp (hp₀ p₀ le_rfl))⟩

/-- Non-vacuity witness: `IsRelativeTukeyMap` holds for `fun n ↦ n + 1` on `(univ, ℕ)`. -/
theorem exists_isRelativeTukeyMap_nontrivial :
    ∃ (P : Type) (_ : Preorder P) (_ : Nontrivial P) (P' Q' : Set P) (ψ : P → P),
      Q'.Nonempty ∧ IsRelativeTukeyMap P' Q' ψ :=
  ⟨ℕ, inferInstance, inferInstance, Set.univ, Set.univ, fun n ↦ n + 1, Set.univ_nonempty,
    isTukeyMap_iff_isRelativeTukeyMap_univ.mp
      (isTukeyMap_iff_forall_exists_le.mpr fun p ↦ ⟨p, fun _ hle ↦ by omega⟩)⟩

/-- Non-tautology witness: `IsRelativeTukeyMap` fails for `fun _ ↦ 0` on `(univ, ℕ)`. -/
theorem exists_not_isRelativeTukeyMap_nontrivial :
    ∃ (P : Type) (_ : Preorder P) (_ : Nontrivial P) (P' Q' : Set P) (ψ : P → P),
      ¬ IsRelativeTukeyMap P' Q' ψ :=
  ⟨ℕ, inferInstance, inferInstance, Set.univ, Set.univ, fun _ ↦ 0, fun h ↦
    let ⟨q₀, hq₀⟩ := isTukeyMap_iff_forall_exists_le.mp
      (isTukeyMap_iff_isRelativeTukeyMap_univ.mpr h) 0
    Nat.not_succ_le_self q₀ (hq₀ (q₀ + 1) le_rfl)⟩

/-- Non-vacuity witness: `IsTukeyMap` holds for `fun n ↦ n + 1` on `ℕ`. -/
theorem exists_isTukeyMap_nontrivial :
    ∃ (P : Type) (_ : Preorder P) (_ : Nontrivial P) (ψ : P → P), IsTukeyMap ψ :=
  ⟨ℕ, inferInstance, inferInstance, fun n ↦ n + 1,
    isTukeyMap_iff_forall_exists_le.mpr fun p ↦ ⟨p, fun _ hle ↦ by omega⟩⟩

/-- Non-tautology witness: `IsTukeyMap` fails for `fun _ ↦ 0` on `ℕ`. -/
theorem exists_not_isTukeyMap_nontrivial :
    ∃ (P : Type) (_ : Preorder P) (_ : Nontrivial P) (ψ : P → P), ¬ IsTukeyMap ψ :=
  ⟨ℕ, inferInstance, inferInstance, fun _ ↦ 0, fun h ↦
    let ⟨q₀, hq₀⟩ := isTukeyMap_iff_forall_exists_le.mp h 0
    Nat.not_succ_le_self q₀ (hq₀ (q₀ + 1) le_rfl)⟩

/-- Non-vacuity witness: `IsRelativeGaloisTukeyConnection` holds for `(id, fun n ↦ n + 1)` on
`(univ, ℕ)`. -/
theorem exists_isRelativeGaloisTukeyConnection_nontrivial :
    ∃ (P : Type) (_ : Preorder P) (_ : Nontrivial P) (P' Q' : Set P) (ψ φ : P → P),
      Q'.Nonempty ∧ IsRelativeGaloisTukeyConnection P' Q' ψ φ :=
  ⟨ℕ, inferInstance, inferInstance, Set.univ, Set.univ, id, fun n ↦ n + 1, Set.univ_nonempty,
    fun _ _ ↦ Set.mem_univ _, fun _ _ _ hle ↦ Nat.le_succ_of_le hle⟩

/-- Non-tautology witness: `IsRelativeGaloisTukeyConnection` fails for `(fun _ ↦ 0, fun _ ↦ 0)` on
`(univ, ℕ)`. -/
theorem exists_not_isRelativeGaloisTukeyConnection_nontrivial :
    ∃ (P : Type) (_ : Preorder P) (_ : Nontrivial P) (P' Q' : Set P) (ψ φ : P → P),
      ¬ IsRelativeGaloisTukeyConnection P' Q' ψ φ :=
  ⟨ℕ, inferInstance, inferInstance, Set.univ, Set.univ, fun _ ↦ 0, fun _ ↦ 0, fun h ↦
    Nat.succ_ne_zero 0 (Nat.le_zero.mp (h.2 1 (Set.mem_univ 1) 0 le_rfl))⟩

/-- Non-vacuity witness: `IsGaloisTukeyConnection` holds for `(id, fun n ↦ n + 1)` on `ℕ`. -/
theorem exists_isGaloisTukeyConnection_nontrivial :
    ∃ (P : Type) (_ : Preorder P) (_ : Nontrivial P) (ψ φ : P → P),
      IsGaloisTukeyConnection ψ φ :=
  ⟨ℕ, inferInstance, inferInstance, id, fun n ↦ n + 1, fun _ _ hle ↦ Nat.le_succ_of_le hle⟩

/-- Non-tautology witness: `IsGaloisTukeyConnection` fails for `(fun _ ↦ 0, fun _ ↦ 0)` on `ℕ`. -/
theorem exists_not_isGaloisTukeyConnection_nontrivial :
    ∃ (P : Type) (_ : Preorder P) (_ : Nontrivial P) (ψ φ : P → P),
      ¬ IsGaloisTukeyConnection ψ φ :=
  ⟨ℕ, inferInstance, inferInstance, fun _ ↦ 0, fun _ ↦ 0, fun h ↦
    Nat.succ_ne_zero 0 (Nat.le_zero.mp (h 1 0 le_rfl))⟩

/-- Strict relative Tukey separation witness: `({0}, ℕ) <_T (univ, ℕ)`. -/
theorem relTukeyLt_singleton_univ_nat : RelTukeyLt ({0} : Set ℕ) (Set.univ : Set ℕ) := by
  refine ⟨RelTukeyGe.of_nonempty_of_bddAbove Set.univ_nonempty ⟨0, by simp⟩, fun hge ↦ ?_⟩
  rcases BddAbove.of_relTukeyGe ⟨0, by simp⟩ hge with ⟨u, hu⟩
  exact Nat.not_succ_le_self u (hu (Set.mem_univ (u + 1)))

/-- Strict absolute Tukey separation witness: `Bool <_T ℕ`. -/
theorem tukeyLt_bool_nat : TukeyLt Bool ℕ :=
  tukeyLt_of_orderTop_of_noTopOrder Bool ℕ

end NontrivialWitnesses

end PaperLib.Order
