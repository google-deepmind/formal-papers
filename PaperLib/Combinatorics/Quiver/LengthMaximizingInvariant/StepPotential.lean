module

public import Mathlib.Combinatorics.Quiver.Path.Weight
public import TauCeti.RepresentationTheory.Quiver.Acyclic.Basic
public import TauCeti.RepresentationTheory.Quiver.Reflection.Basic

import TauCeti.Combinatorics.Quiver.Path.Weight

/-!
# Weighted Step Potentials, Decreasing Invariants, and Tight Trajectories

This module develops arrow-weighted step potentials, unit-step decreasing vertex invariants, tight
steps and tight paths, and exact path-length gradings on universe-polymorphic quivers:

- **Weighted step potentials** (`PaperLib.Quiver.IsPotentialFor`): functions `Φ : V → M` into a
  preordered additive commutative monoid satisfying `Φ b + w e ≤ Φ a` along every arrow
  `e : a ⟶ b`, together with telescoping path-weight and constant-weight path-length bounds
  (`PaperLib.Quiver.IsPotentialFor.add_addWeight_le`,
  `PaperLib.Quiver.IsPotentialFor.add_length_nsmul_le`) and algebraic and prefunctorial closure
  laws.
- **Unit-step decreasing invariants** (`PaperLib.Quiver.IsStepDecreasing`): natural-valued vertex
  functions `Φ : V → ℕ` dropping by at least `1` along every arrow, yielding path-length upper
  bounds (`PaperLib.Quiver.IsStepDecreasing.add_length_le`,
  `PaperLib.Quiver.IsStepDecreasing.length_le_sub`,
  `PaperLib.Quiver.IsStepDecreasing.length_le`), sink detection at zero
  (`PaperLib.Quiver.IsStepDecreasing.isSink_of_eq_zero`), directed acyclicity
  (`PaperLib.Quiver.IsStepDecreasing.isAcyclic`), well-foundedness of the arrow relation
  (`PaperLib.Quiver.IsStepDecreasing.wellFounded_hom`), and lattice/arithmetic/prefunctorial
  closure.
- **Tight steps, tight paths, and exact gradings** (`PaperLib.Quiver.HasTightStep`,
  `PaperLib.Quiver.IsTightPath`, `PaperLib.Quiver.IsExactGrading`): paths attaining equality
  `Φ b + p.length = Φ a` and exact potential drop `p.length = Φ a - Φ b`, compositional
  characterizations under `PaperLib.Quiver.IsStepDecreasing`
  (`PaperLib.Quiver.IsStepDecreasing.isTightPath_cons_iff`,
  `PaperLib.Quiver.IsStepDecreasing.isTightPath_comp_iff`), and uniform path-length invariance
  under `PaperLib.Quiver.IsExactGrading` (`PaperLib.Quiver.IsExactGrading.length_eq_sub`,
  `PaperLib.Quiver.IsExactGrading.length_eq_length`).
- **Nontrivial finite separation witnesses**: concrete quivers on `Fin 3` (directed chain with and
  without a shortcut arrow) and cyclic `Fin 2` separating step-decreasing invariants, non-tight vs
  tight trajectories, and exact gradings.

## Main declarations

- `PaperLib.Quiver.IsPotentialFor`, `PaperLib.Quiver.IsPotentialFor.add_addWeight_le`,
  `PaperLib.Quiver.IsPotentialFor.add_length_nsmul_le`: weighted step potentials and telescoping
  path inequalities.
- `PaperLib.Quiver.IsStepDecreasing`, `PaperLib.Quiver.IsStepDecreasing.add_length_le`,
  `PaperLib.Quiver.IsStepDecreasing.isSink_of_eq_zero`,
  `PaperLib.Quiver.IsStepDecreasing.isAcyclic`,
  `PaperLib.Quiver.IsStepDecreasing.wellFounded_hom`: unit-step decreasing invariants, sink
  criterion, acyclicity, and well-foundedness.
- `PaperLib.Quiver.HasTightStep`, `PaperLib.Quiver.IsTightPath`,
  `PaperLib.Quiver.IsTightPath.le`, `PaperLib.Quiver.IsTightPath.length_eq_sub`,
  `PaperLib.Quiver.IsStepDecreasing.isTightPath_cons_iff`,
  `PaperLib.Quiver.IsStepDecreasing.isTightPath_comp_iff`: tight steps, exact tight-path potential
  drop, and compositional tight-path characterizations.
- `PaperLib.Quiver.IsExactGrading`, `PaperLib.Quiver.IsExactGrading.isStepDecreasing`,
  `PaperLib.Quiver.IsExactGrading.isTightPath`,
  `PaperLib.Quiver.IsExactGrading.length_eq_sub`,
  `PaperLib.Quiver.IsExactGrading.length_eq_length`: exact arrow gradings and endpoint-determined
  path lengths.
- `PaperLib.Quiver.exists_nontrivial_isPotentialFor_and_not_isPotentialFor`,
  `PaperLib.Quiver.exists_nontrivial_isStepDecreasing`,
  `PaperLib.Quiver.exists_nontrivial_not_isStepDecreasing`,
  `PaperLib.Quiver.exists_nontrivial_hasTightStep_and_not_hasTightStep`,
  `PaperLib.Quiver.exists_nontrivial_isTightPath_and_not_isTightPath`,
  `PaperLib.Quiver.exists_nontrivial_isStepDecreasing_not_isExactGrading`,
  `PaperLib.Quiver.exists_nontrivial_isExactGrading`: nontrivial finite separation witnesses.

## References

* Hao Wu, *A Stochastic Gradient Descent Theorem and the Back-Propagation Algorithm*,
  arXiv:2104.00539 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Quiver

open _root_.Quiver

universe u v

section WeightedStepPotential

variable {V : Type u} [Quiver.{v} V]

/-- A function $\Phi : V \to M$ into a preordered additive commutative monoid $M$ is a weighted
step potential for an arrow weight $w$ if $\Phi(b) + w(e) \le \Phi(a)$ for every arrow
$e : a \longrightarrow b$. -/
def IsPotentialFor {M : Type*} [AddCommMonoid M] [Preorder M]
    (w : ∀ {a b : V}, (a ⟶ b) → M) (Φ : V → M) : Prop :=
  ∀ ⦃a b : V⦄ (e : a ⟶ b), Φ b + w e ≤ Φ a

/-- Definitional equality for `PaperLib.Quiver.IsPotentialFor`. -/
lemma isPotentialFor_def {M : Type*} [AddCommMonoid M] [Preorder M]
    (w : ∀ {a b : V}, (a ⟶ b) → M) (Φ : V → M) :
    IsPotentialFor w Φ = ∀ ⦃a b : V⦄ (e : a ⟶ b), Φ b + w e ≤ Φ a := by rfl

/-- Unfolding equivalence characterizing `PaperLib.Quiver.IsPotentialFor` by
$\Phi(b) + w(e) \le \Phi(a)$. -/
@[grind =]
lemma isPotentialFor_iff {M : Type*} [AddCommMonoid M] [Preorder M]
    {w : ∀ {a b : V}, (a ⟶ b) → M} {Φ : V → M} :
    IsPotentialFor w Φ ↔ ∀ ⦃a b : V⦄ (e : a ⟶ b), Φ b + w e ≤ Φ a := Iff.rfl

/-- Evaluating a weighted step potential $\Phi$ along $e : a \longrightarrow b$ gives
$\Phi(b) + w(e) \le \Phi(a)$. -/
lemma IsPotentialFor.apply_hom {M : Type*} [AddCommMonoid M] [Preorder M]
    {w : ∀ {a b : V}, (a ⟶ b) → M} {Φ : V → M} (hΦ : IsPotentialFor w Φ)
    {a b : V} (e : a ⟶ b) : Φ b + w e ≤ Φ a := hΦ e

/-- Telescoping path-weight bound: if $\Phi : V \to M$ is a weighted step potential for $w$ into a
preordered additive commutative monoid with translation-invariant order, then
$\Phi(b) + \mathrm{addWeight}_w(p) \le \Phi(a)$ for every path $p : \mathrm{Path}\, a\, b$. -/
theorem IsPotentialFor.add_addWeight_le {M : Type*} [AddCommMonoid M] [Preorder M] [AddLeftMono M]
    {w : ∀ {a b : V}, (a ⟶ b) → M} {Φ : V → M} (hΦ : IsPotentialFor w Φ)
    {a b : V} (p : Path a b) : Φ b + p.addWeight w ≤ Φ a := by
  induction p with
  | nil => simp
  | @cons b c q e ih =>
    calc Φ c + (q.cons e).addWeight w
        = (Φ c + w e) + q.addWeight w := by
          rw [Path.addWeight_cons, ← add_assoc, add_right_comm]
      _ ≤ Φ b + q.addWeight w := add_le_add_left (hΦ e) (q.addWeight w)
      _ ≤ Φ a := ih

/-- Constant-weight path-length bound: if $\Phi(b) + c \le \Phi(a)$ along every arrow
$e : a \longrightarrow b$, then $\Phi(b) + \mathrm{length}(p) \cdot c \le \Phi(a)$ for every
path $p : \mathrm{Path}\, a\, b$. -/
theorem IsPotentialFor.add_length_nsmul_le {M : Type*} [AddCommMonoid M] [Preorder M]
    [AddLeftMono M] {c : M} {Φ : V → M}
    (hΦ : IsPotentialFor (fun {a b : V} ↦ Function.const (a ⟶ b) c) Φ)
    {a b : V} (p : Path a b) : Φ b + p.length • c ≤ Φ a := by
  rw [← Path.addWeight_const c p]
  exact hΦ.add_addWeight_le p

variable (V) in
/-- Any constant function on $V$ is a weighted step potential for the zero arrow weight. -/
theorem isPotentialFor_zero_const {M : Type*} [AddCommMonoid M] [Preorder M] (c : M) :
    IsPotentialFor (fun {a b : V} ↦ Function.const (a ⟶ b) (0 : M)) (Function.const V c) := by
  simp [isPotentialFor_iff]

/-- Pointwise addition of weighted step potentials adds their corresponding arrow weights. -/
theorem IsPotentialFor.add {M : Type*} [AddCommMonoid M] [Preorder M] [AddLeftMono M]
    {w₁ w₂ : ∀ {a b : V}, (a ⟶ b) → M} {Φ₁ Φ₂ : V → M}
    (h₁ : IsPotentialFor w₁ Φ₁) (h₂ : IsPotentialFor w₂ Φ₂) :
    IsPotentialFor (w₁ + w₂) (Φ₁ + Φ₂) :=
  fun a b (e : a ⟶ b) ↦ by
    calc (Φ₁ b + Φ₂ b) + (w₁ e + w₂ e)
        = (Φ₁ b + w₁ e) + (Φ₂ b + w₂ e) := add_add_add_comm (Φ₁ b) (Φ₂ b) (w₁ e) (w₂ e)
      _ ≤ Φ₁ a + Φ₂ a := add_le_add (h₁ e) (h₂ e)

/-- Natural scalar multiplication of a weighted step potential scales its arrow weight by the same
natural multiple. -/
theorem IsPotentialFor.nsmul {M : Type*} [AddCommMonoid M] [Preorder M] [AddLeftMono M]
    {w : ∀ {a b : V}, (a ⟶ b) → M} {Φ : V → M} (hΦ : IsPotentialFor w Φ) (n : ℕ) :
    IsPotentialFor (n • w) (n • Φ) := by
  induction n with
  | zero => simp [isPotentialFor_iff]
  | succ k ih => simpa only [succ_nsmul] using ih.add hΦ

/-- Translating a weighted step potential by a constant $c \in M$ preserves
`PaperLib.Quiver.IsPotentialFor` for the same arrow weight $w$. -/
theorem IsPotentialFor.add_const {M : Type*} [AddCommMonoid M] [Preorder M] [AddLeftMono M]
    {w : ∀ {a b : V}, (a ⟶ b) → M} {Φ : V → M} (hΦ : IsPotentialFor w Φ) (c : M) :
    IsPotentialFor w (fun x ↦ Φ x + c) :=
  fun a b (e : a ⟶ b) ↦ by
    simpa only [add_right_comm] using add_le_add_left (hΦ e) c

/-- Pulling back a weighted step potential along a prefunctor $F : U \⥤_q V$ yields a weighted
step potential for the pulled-back arrow weight $e \mapsto w(F(e))$. -/
theorem IsPotentialFor.comp_prefunctor {M : Type*} [AddCommMonoid M] [Preorder M]
    {w : ∀ {a b : V}, (a ⟶ b) → M} {Φ : V → M} (hΦ : IsPotentialFor w Φ)
    {U : Type*} [Quiver U] (F : U ⥤q V) :
    IsPotentialFor (fun {a b : U} (e : a ⟶ b) ↦ w (F.map e)) (Φ ∘ F.obj) :=
  fun a b (e : a ⟶ b) ↦ hΦ (F.map e)

end WeightedStepPotential

section StepDecreasing

variable {V : Type u} [Quiver.{v} V]

/-- A natural-valued vertex function $\Phi : V \to \mathbb{N}$ is unit-step decreasing if
$\Phi(b) + 1 \le \Phi(a)$ for every arrow $e : a \longrightarrow b$. -/
def IsStepDecreasing (Φ : V → ℕ) : Prop :=
  ∀ ⦃a b : V⦄, (a ⟶ b) → Φ b + 1 ≤ Φ a

/-- Definitional equality for `PaperLib.Quiver.IsStepDecreasing`. -/
lemma isStepDecreasing_def (Φ : V → ℕ) :
    IsStepDecreasing Φ = ∀ ⦃a b : V⦄, (a ⟶ b) → Φ b + 1 ≤ Φ a := by rfl

/-- Unfolding equivalence characterizing `PaperLib.Quiver.IsStepDecreasing`. -/
@[grind =]
lemma isStepDecreasing_iff {Φ : V → ℕ} :
    IsStepDecreasing Φ ↔ ∀ ⦃a b : V⦄, (a ⟶ b) → Φ b + 1 ≤ Φ a := Iff.rfl

/-- Characterization of `PaperLib.Quiver.IsStepDecreasing` via `Nonempty (a ⟶ b)`. -/
theorem isStepDecreasing_iff_nonempty {Φ : V → ℕ} :
    IsStepDecreasing Φ ↔ ∀ ⦃a b : V⦄, Nonempty (a ⟶ b) → Φ b + 1 ≤ Φ a :=
  ⟨fun hΦ a b (h : Nonempty (a ⟶ b)) ↦ h.elim fun e ↦ hΦ e,
    fun hΦ a b (e : a ⟶ b) ↦ hΦ ⟨e⟩⟩

/-- A vertex function $\Phi : V \to \mathbb{N}$ is unit-step decreasing if and only if it is a
weighted step potential for the constant arrow weight $1$. -/
theorem isStepDecreasing_iff_isPotentialFor_one {Φ : V → ℕ} :
    IsStepDecreasing Φ ↔ IsPotentialFor (fun {a b : V} ↦ Function.const (a ⟶ b) (1 : ℕ)) Φ :=
  Iff.rfl

/-- Along any arrow $e : a \longrightarrow b$, a unit-step decreasing invariant satisfies
$\Phi(b) + 1 \le \Phi(a)$. -/
lemma IsStepDecreasing.step_le {Φ : V → ℕ} (hΦ : IsStepDecreasing Φ) {a b : V} (e : a ⟶ b) :
    Φ b + 1 ≤ Φ a := hΦ e

/-- Along any arrow $e : a \longrightarrow b$, a unit-step decreasing invariant strictly
decreases: $\Phi(b) < \Phi(a)$. -/
lemma IsStepDecreasing.lt {Φ : V → ℕ} (hΦ : IsStepDecreasing Φ) {a b : V} (e : a ⟶ b) :
    Φ b < Φ a := hΦ e

/-- For any directed path $p : \mathrm{Path}\, a\, b$, a unit-step decreasing invariant satisfies
$\Phi(b) + \mathrm{length}(p) \le \Phi(a)$. -/
theorem IsStepDecreasing.add_length_le {Φ : V → ℕ} (hΦ : IsStepDecreasing Φ)
    {a b : V} (p : Path a b) : Φ b + p.length ≤ Φ a := by
  have hp := (isStepDecreasing_iff_isPotentialFor_one.mp hΦ).add_length_nsmul_le p
  rwa [nsmul_eq_mul, mul_one] at hp

/-- A unit-step decreasing invariant is non-increasing along directed paths:
$\Phi(b) \le \Phi(a)$ whenever a path $p : \mathrm{Path}\, a\, b$ exists. -/
theorem IsStepDecreasing.le_of_path {Φ : V → ℕ} (hΦ : IsStepDecreasing Φ)
    {a b : V} (p : Path a b) : Φ b ≤ Φ a :=
  (Nat.le_add_right (Φ b) p.length).trans (hΦ.add_length_le p)

/-- For any directed path $p : \mathrm{Path}\, a\, b$, the path length is bounded above by the
potential drop $\Phi(a) - \Phi(b)$ (where $\Phi(b) \le \Phi(a)$ holds by `le_of_path`). -/
theorem IsStepDecreasing.length_le_sub {Φ : V → ℕ} (hΦ : IsStepDecreasing Φ)
    {a b : V} (p : Path a b) : p.length ≤ Φ a - Φ b :=
  Nat.le_sub_of_add_le' (hΦ.add_length_le p)

/-- Every directed path $p : \mathrm{Path}\, a\, b$ starting at $a$ has length at most
$\Phi(a)$. -/
theorem IsStepDecreasing.length_le {Φ : V → ℕ} (hΦ : IsStepDecreasing Φ)
    {a b : V} (p : Path a b) : p.length ≤ Φ a :=
  (Nat.le_add_left p.length (Φ b)).trans (hΦ.add_length_le p)

/-- Under a unit-step decreasing invariant $\Phi : V \to \mathbb{N}$, any vertex $a$ with
$\Phi(a) = 0$ is a sink (`TauCeti.Quiver.IsSink a`). -/
theorem IsStepDecreasing.isSink_of_eq_zero {Φ : V → ℕ} (hΦ : IsStepDecreasing Φ)
    {a : V} (ha : Φ a = 0) : TauCeti.Quiver.IsSink a :=
  (TauCeti.Quiver.isSink_iff a).mpr fun b ↦
    ⟨fun e ↦ Nat.not_succ_le_zero (Φ b) (ha ▸ hΦ.step_le e)⟩

/-- Any quiver admitting a unit-step decreasing invariant $\Phi : V \to \mathbb{N}$ is acyclic
(`TauCeti.Quiver.IsAcyclic V`). -/
theorem IsStepDecreasing.isAcyclic {Φ : V → ℕ} (hΦ : IsStepDecreasing Φ) :
    TauCeti.Quiver.IsAcyclic V :=
  TauCeti.Quiver.isAcyclic_iff_forall_length_eq_zero.mpr fun a (p : Path a a) ↦ by
    have hp := hΦ.add_length_le p
    omega

/-- Under a unit-step decreasing invariant $\Phi : V \to \mathbb{N}$, the arrow relation
$(b, a) \mapsto \mathrm{Nonempty}(a \longrightarrow b)$ is well-founded. -/
theorem IsStepDecreasing.wellFounded_hom {Φ : V → ℕ} (hΦ : IsStepDecreasing Φ) :
    WellFounded (fun b a : V ↦ Nonempty (a ⟶ b)) :=
  Subrelation.wf (r := InvImage (· < ·) Φ)
    (fun {b a} (h : Nonempty (a ⟶ b)) ↦ h.elim fun e ↦ hΦ.lt e)
    (InvImage.wf Φ wellFounded_lt)

/-- The pointwise minimum $\Phi_1 \sqcap \Phi_2$ of two unit-step decreasing invariants is
unit-step decreasing. -/
theorem IsStepDecreasing.inf {Φ₁ Φ₂ : V → ℕ}
    (h₁ : IsStepDecreasing Φ₁) (h₂ : IsStepDecreasing Φ₂) :
    IsStepDecreasing (Φ₁ ⊓ Φ₂) :=
  fun a b (e : a ⟶ b) ↦
    le_inf ((Nat.add_le_add_right (inf_le_left (a := Φ₁ b) (b := Φ₂ b)) 1).trans (h₁ e))
      ((Nat.add_le_add_right (inf_le_right (a := Φ₁ b) (b := Φ₂ b)) 1).trans (h₂ e))

/-- The pointwise maximum $\Phi_1 \sqcup \Phi_2$ of two unit-step decreasing invariants is
unit-step decreasing. -/
theorem IsStepDecreasing.sup {Φ₁ Φ₂ : V → ℕ}
    (h₁ : IsStepDecreasing Φ₁) (h₂ : IsStepDecreasing Φ₂) :
    IsStepDecreasing (Φ₁ ⊔ Φ₂) :=
  fun a b (e : a ⟶ b) ↦ by
    have he₁ := h₁ e
    have he₂ := h₂ e
    change max (Φ₁ b) (Φ₂ b) + 1 ≤ max (Φ₁ a) (Φ₂ a)
    omega

/-- The pointwise sum $\Phi_1 + \Phi_2$ of two unit-step decreasing invariants is unit-step
decreasing. -/
theorem IsStepDecreasing.add {Φ₁ Φ₂ : V → ℕ}
    (h₁ : IsStepDecreasing Φ₁) (h₂ : IsStepDecreasing Φ₂) :
    IsStepDecreasing (Φ₁ + Φ₂) :=
  fun a b (e : a ⟶ b) ↦ by
    calc (Φ₁ b + Φ₂ b) + 1
        = (Φ₁ b + 1) + Φ₂ b := Nat.add_right_comm (Φ₁ b) (Φ₂ b) 1
      _ ≤ Φ₁ a + Φ₂ a := Nat.add_le_add (h₁ e) (Nat.le_of_lt (h₂.lt e))

/-- Adding a constant $c \in \mathbb{N}$ to a unit-step decreasing invariant preserves
`IsStepDecreasing`. -/
theorem IsStepDecreasing.add_const {Φ : V → ℕ} (hΦ : IsStepDecreasing Φ) (c : ℕ) :
    IsStepDecreasing (fun x ↦ Φ x + c) :=
  fun a b (e : a ⟶ b) ↦ by
    simpa only [Nat.add_right_comm] using Nat.add_le_add_right (hΦ e) c

/-- Scaling a unit-step decreasing invariant on the left by a positive integer $k > 0$ preserves
`IsStepDecreasing`. -/
theorem IsStepDecreasing.mul_left {Φ : V → ℕ} (hΦ : IsStepDecreasing Φ) {k : ℕ} (hk : 0 < k) :
    IsStepDecreasing (fun x ↦ k * Φ x) :=
  fun a b (e : a ⟶ b) ↦ by
    calc k * Φ b + 1
        ≤ k * Φ b + k := Nat.add_le_add_left hk (k * Φ b)
      _ = k * (Φ b + 1) := (Nat.mul_succ k (Φ b)).symm
      _ ≤ k * Φ a := Nat.mul_le_mul_left k (hΦ e)

/-- Pulling back a unit-step decreasing invariant along a prefunctor $F : U \⥤_q V$ yields a
unit-step decreasing invariant on $U$. -/
theorem IsStepDecreasing.comp_prefunctor {Φ : V → ℕ} (hΦ : IsStepDecreasing Φ)
    {U : Type*} [Quiver U] (F : U ⥤q V) : IsStepDecreasing (Φ ∘ F.obj) :=
  fun a b (e : a ⟶ b) ↦ hΦ (F.map e)

end StepDecreasing

section TightPathsAndExactGrading

variable {V : Type u} [Quiver.{v} V]

/-- A pair of vertices $(a, b)$ admits a $\Phi$-tight step if there is an arrow
$a \longrightarrow b$ and $\Phi(b) + 1 = \Phi(a)$. -/
def HasTightStep (Φ : V → ℕ) (a b : V) : Prop :=
  Nonempty (a ⟶ b) ∧ Φ b + 1 = Φ a

/-- Definitional equality for `PaperLib.Quiver.HasTightStep`. -/
lemma hasTightStep_def (Φ : V → ℕ) (a b : V) :
    HasTightStep Φ a b = (Nonempty (a ⟶ b) ∧ Φ b + 1 = Φ a) := by rfl

/-- Unfolding equivalence characterizing `PaperLib.Quiver.HasTightStep`. -/
@[simp, grind =]
lemma hasTightStep_iff {Φ : V → ℕ} {a b : V} :
    HasTightStep Φ a b ↔ Nonempty (a ⟶ b) ∧ Φ b + 1 = Φ a := Iff.rfl

/-- A $\Phi$-tight step from $a$ to $b$ witnesses the existence of an arrow
$a \longrightarrow b$. -/
lemma HasTightStep.nonempty_hom {Φ : V → ℕ} {a b : V} (h : HasTightStep Φ a b) :
    Nonempty (a ⟶ b) := h.1

/-- Along a $\Phi$-tight step from $a$ to $b$, $\Phi(b) + 1 = \Phi(a)$. -/
lemma HasTightStep.step_eq {Φ : V → ℕ} {a b : V} (h : HasTightStep Φ a b) :
    Φ b + 1 = Φ a := h.2

/-- A directed path $p : \mathrm{Path}\, a\, b$ is $\Phi$-tight if its length equals the exact
potential drop: $\Phi(b) + \mathrm{length}(p) = \Phi(a)$. -/
def IsTightPath (Φ : V → ℕ) {a b : V} (p : Path a b) : Prop :=
  Φ b + p.length = Φ a

/-- Definitional equality for `PaperLib.Quiver.IsTightPath`. -/
lemma isTightPath_def (Φ : V → ℕ) {a b : V} (p : Path a b) :
    IsTightPath Φ p = (Φ b + p.length = Φ a) := by rfl

/-- Unfolding equivalence characterizing `PaperLib.Quiver.IsTightPath`. -/
@[simp, grind =]
lemma isTightPath_iff {Φ : V → ℕ} {a b : V} {p : Path a b} :
    IsTightPath Φ p ↔ Φ b + p.length = Φ a := Iff.rfl

/-- Along any $\Phi$-tight path $p : \mathrm{Path}\, a\, b$, $\Phi(b) \le \Phi(a)$. -/
theorem IsTightPath.le {Φ : V → ℕ} {a b : V} {p : Path a b} (hp : IsTightPath Φ p) :
    Φ b ≤ Φ a :=
  Nat.le.intro hp

/-- For any $\Phi$-tight path $p : \mathrm{Path}\, a\, b$, the path length equals the exact
difference $\Phi(a) - \Phi(b)$ (where $\Phi(b) \le \Phi(a)$ holds by `IsTightPath.le`). -/
theorem IsTightPath.length_eq_sub {Φ : V → ℕ} {a b : V} {p : Path a b} (hp : IsTightPath Φ p) :
    p.length = Φ a - Φ b :=
  Nat.eq_sub_of_add_eq' hp

/-- The trivial path `Path.nil` at any vertex $a$ is $\Phi$-tight. -/
theorem isTightPath_nil (Φ : V → ℕ) (a : V) :
    IsTightPath Φ (Path.nil : Path a a) := by simp

/-- A single-arrow path `e.toPath` is $\Phi$-tight if and only if $\Phi(b) + 1 = \Phi(a)$. -/
theorem isTightPath_toPath_iff {Φ : V → ℕ} {a b : V} {e : a ⟶ b} :
    IsTightPath Φ e.toPath ↔ Φ b + 1 = Φ a := by simp

/-- A pair $(a, b)$ admits a $\Phi$-tight step if and only if some arrow $e : a \longrightarrow b$
gives a $\Phi$-tight single-arrow path `e.toPath`. -/
theorem hasTightStep_iff_exists_isTightPath_toPath {Φ : V → ℕ} {a b : V} :
    HasTightStep Φ a b ↔ ∃ e : a ⟶ b, IsTightPath Φ e.toPath :=
  ⟨fun ⟨⟨e⟩, he⟩ ↦ ⟨e, isTightPath_toPath_iff.mpr he⟩,
    fun ⟨e, he⟩ ↦ ⟨⟨e⟩, isTightPath_toPath_iff.mp he⟩⟩

/-- A vertex $a$ admits an outgoing $\Phi$-tight step if and only if some outgoing arrow
$e : a \longrightarrow b$ has a $\Phi$-tight single-arrow path `e.toPath`. -/
theorem exists_hasTightStep_iff {Φ : V → ℕ} {a : V} :
    (∃ b : V, HasTightStep Φ a b) ↔ ∃ (b : V) (e : a ⟶ b), IsTightPath Φ e.toPath :=
  exists_congr fun b ↦ hasTightStep_iff_exists_isTightPath_toPath (b := b)

/-- Under a unit-step decreasing invariant $\Phi$, a composite path `p.comp q` is $\Phi$-tight if
and only if both `p` and `q` are $\Phi$-tight. -/
theorem IsStepDecreasing.isTightPath_comp_iff {Φ : V → ℕ} (hΦ : IsStepDecreasing Φ)
    {a b c : V} {p : Path a b} {q : Path b c} :
    IsTightPath Φ (p.comp q) ↔ IsTightPath Φ p ∧ IsTightPath Φ q := by
  rw [isTightPath_iff, isTightPath_iff, isTightPath_iff, Path.length_comp]
  refine ⟨fun hpq ↦ ?_, fun ⟨hp, hq⟩ ↦ ?_⟩
  · have hp_le : Φ b + p.length ≤ Φ a := hΦ.add_length_le p
    have hq_le : Φ c + q.length ≤ Φ b := hΦ.add_length_le q
    have hsum : (Φ c + q.length) + p.length = Φ a := by
      calc (Φ c + q.length) + p.length
          = Φ c + (p.length + q.length) := by rw [Nat.add_assoc, Nat.add_comm q.length p.length]
        _ = Φ a := hpq
    have hp_eq : Φ b + p.length = Φ a :=
      le_antisymm hp_le (hsum ▸ Nat.add_le_add_right hq_le p.length)
    exact ⟨hp_eq, Nat.add_right_cancel (hsum.trans hp_eq.symm)⟩
  · calc Φ c + (p.length + q.length)
        = (Φ c + q.length) + p.length := by rw [Nat.add_assoc, Nat.add_comm q.length p.length]
      _ = Φ b + p.length := by rw [hq]
      _ = Φ a := hp

/-- Under a unit-step decreasing invariant $\Phi$, an extended path `p.cons e` is $\Phi$-tight if
and only if `p` is $\Phi$-tight and $\Phi(c) + 1 = \Phi(b)$. -/
theorem IsStepDecreasing.isTightPath_cons_iff {Φ : V → ℕ} (hΦ : IsStepDecreasing Φ)
    {a b c : V} {p : Path a b} {e : b ⟶ c} :
    IsTightPath Φ (p.cons e) ↔ IsTightPath Φ p ∧ Φ c + 1 = Φ b := by
  rw [← Path.comp_toPath_eq_cons, hΦ.isTightPath_comp_iff, isTightPath_toPath_iff]

/-- Under a unit-step decreasing invariant $\Phi$, a vertex $a$ admits an outgoing $\Phi$-tight
step if and only if there exists a positive-length $\Phi$-tight path starting at $a$. -/
theorem IsStepDecreasing.exists_hasTightStep_iff_exists_isTightPath_pos
    {Φ : V → ℕ} (hΦ : IsStepDecreasing Φ) {a : V} :
    (∃ b : V, HasTightStep Φ a b) ↔
      ∃ (b : V) (p : Path a b), 0 < p.length ∧ IsTightPath Φ p := by
  refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun ⟨b, p, hp_pos, hp_tight⟩ ↦ ?_⟩
  · obtain ⟨e, he⟩ := hasTightStep_iff_exists_isTightPath_toPath.mp hb
    exact ⟨b, e.toPath, by simp, he⟩
  · induction p with
    | nil => simp at hp_pos
    | @cons c d q e ih =>
      cases q with
      | nil => exact ⟨d, ⟨⟨e⟩, isTightPath_toPath_iff.mp hp_tight⟩⟩
      | cons r f => exact ih (Nat.succ_pos r.length) (hΦ.isTightPath_cons_iff.mp hp_tight).1

/-- A natural-valued vertex function $\Phi : V \to \mathbb{N}$ is an exact arrow grading if
$\Phi(b) + 1 = \Phi(a)$ for every arrow $e : a \longrightarrow b$. -/
def IsExactGrading (Φ : V → ℕ) : Prop :=
  ∀ ⦃a b : V⦄, (a ⟶ b) → Φ b + 1 = Φ a

/-- Definitional equality for `PaperLib.Quiver.IsExactGrading`. -/
lemma isExactGrading_def (Φ : V → ℕ) :
    IsExactGrading Φ = ∀ ⦃a b : V⦄, (a ⟶ b) → Φ b + 1 = Φ a := by rfl

/-- Unfolding equivalence characterizing `PaperLib.Quiver.IsExactGrading`. -/
@[grind =]
lemma isExactGrading_iff {Φ : V → ℕ} :
    IsExactGrading Φ ↔ ∀ ⦃a b : V⦄, (a ⟶ b) → Φ b + 1 = Φ a := Iff.rfl

/-- Along any arrow $e : a \longrightarrow b$, an exact grading satisfies
$\Phi(b) + 1 = \Phi(a)$. -/
lemma IsExactGrading.step_eq {Φ : V → ℕ} (hΦ : IsExactGrading Φ) {a b : V} (e : a ⟶ b) :
    Φ b + 1 = Φ a := hΦ e

/-- Every exact arrow grading is unit-step decreasing. -/
theorem IsExactGrading.isStepDecreasing {Φ : V → ℕ} (hΦ : IsExactGrading Φ) :
    IsStepDecreasing Φ :=
  fun a b (e : a ⟶ b) ↦ (hΦ e).le

/-- Under an exact arrow grading $\Phi$, every directed path is $\Phi$-tight. -/
theorem IsExactGrading.isTightPath {Φ : V → ℕ} (hΦ : IsExactGrading Φ)
    {a b : V} (p : Path a b) : IsTightPath Φ p := by
  induction p with
  | nil => exact isTightPath_nil Φ a
  | @cons b c q e ih => exact hΦ.isStepDecreasing.isTightPath_cons_iff.mpr ⟨ih, hΦ e⟩

/-- Under an exact arrow grading $\Phi$, every directed path $p : \mathrm{Path}\, a\, b$ has length
equal to the exact difference $\Phi(a) - \Phi(b)$ (where $\Phi(b) \le \Phi(a)$ holds by
`IsTightPath.le`). -/
theorem IsExactGrading.length_eq_sub {Φ : V → ℕ} (hΦ : IsExactGrading Φ)
    {a b : V} (p : Path a b) : p.length = Φ a - Φ b :=
  (hΦ.isTightPath p).length_eq_sub

/-- Under an exact arrow grading $\Phi$, any two directed paths sharing the same endpoints have
equal length. -/
theorem IsExactGrading.length_eq_length {Φ : V → ℕ} (hΦ : IsExactGrading Φ)
    {a b : V} (p q : Path a b) : p.length = q.length :=
  Nat.add_left_cancel ((hΦ.isTightPath p).trans (hΦ.isTightPath q).symm)

end TightPathsAndExactGrading

section SeparationWitnesses

/-- Finite vertex type `Fin 3` equipped with arrows $2 \to 1 \to 0$ and shortcut $2 \to 0$. -/
private structure ShortcutQuiver where
  val : Fin 3

private instance instQuiverShortcutQuiver : Quiver.{0} ShortcutQuiver where
  Hom a b := PLift (b.val < a.val)

private instance instNontrivialShortcutQuiver : Nontrivial ShortcutQuiver :=
  ⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ by cases h⟩⟩

private instance instFiniteShortcutQuiver : Finite ShortcutQuiver :=
  Finite.of_injective ShortcutQuiver.val fun a b h ↦ by cases a; cases b; cases h; rfl

private def sqPhi (x : ShortcutQuiver) : ℕ := x.val.val

private lemma isStepDecreasing_sqPhi : IsStepDecreasing sqPhi :=
  fun a b (e : a ⟶ b) ↦ e.down

private lemma not_isExactGrading_shortcutQuiver (Ψ : ShortcutQuiver → ℕ) :
    ¬ IsExactGrading Ψ := fun hΨ ↦ by
  let e21 : (⟨2⟩ : ShortcutQuiver) ⟶ ⟨1⟩ := ⟨by decide⟩
  let e10 : (⟨1⟩ : ShortcutQuiver) ⟶ ⟨0⟩ := ⟨by decide⟩
  let e20 : (⟨2⟩ : ShortcutQuiver) ⟶ ⟨0⟩ := ⟨by decide⟩
  have hlen := hΨ.length_eq_length (e21.toPath.cons e10) e20.toPath
  cases hlen

/-- Finite vertex type `Fin 3` equipped with the linear chain $2 \to 1 \to 0$. -/
private structure ChainQuiver where
  val : Fin 3

private instance instQuiverChainQuiver : Quiver.{0} ChainQuiver where
  Hom a b := PLift (b.val.val + 1 = a.val.val)

private instance instNontrivialChainQuiver : Nontrivial ChainQuiver :=
  ⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ by cases h⟩⟩

private instance instFiniteChainQuiver : Finite ChainQuiver :=
  Finite.of_injective ChainQuiver.val fun a b h ↦ by cases a; cases b; cases h; rfl

private def cqPhi (x : ChainQuiver) : ℕ := x.val.val

private lemma isExactGrading_cqPhi : IsExactGrading cqPhi :=
  fun a b (e : a ⟶ b) ↦ e.down

/-- Finite vertex type `Fin 2` equipped with the two-cycle $0 \leftrightarrows 1$. -/
private structure CycleQuiver where
  val : Fin 2

private instance instQuiverCycleQuiver : Quiver.{0} CycleQuiver where
  Hom a b := PLift (a.val ≠ b.val)

private instance instNontrivialCycleQuiver : Nontrivial CycleQuiver :=
  ⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ by cases h⟩⟩

private instance instFiniteCycleQuiver : Finite CycleQuiver :=
  Finite.of_injective CycleQuiver.val fun a b h ↦ by cases a; cases b; cases h; rfl

private lemma not_isStepDecreasing_cycleQuiver (Φ : CycleQuiver → ℕ) :
    ¬ IsStepDecreasing Φ := fun hΦ ↦ by
  let e01 : (⟨0⟩ : CycleQuiver) ⟶ ⟨1⟩ := ⟨by decide⟩
  let e10 : (⟨1⟩ : CycleQuiver) ⟶ ⟨0⟩ := ⟨by decide⟩
  have hlen : (e01.toPath.cons e10).length = 0 :=
    hΦ.isAcyclic.length_eq_zero (e01.toPath.cons e10)
  cases hlen

/-- Nontrivial finite separation witness for `PaperLib.Quiver.IsPotentialFor`: on `Fin 3`
($2 \to 1 \to 0$ with shortcut $2 \to 0$) equipped with constant arrow weight $w \equiv 2$, the
function $v \mapsto 2 v$ is a weighted step potential for $w$ whereas $v \mapsto v$ is not. -/
theorem exists_nontrivial_isPotentialFor_and_not_isPotentialFor :
    ∃ (V : Type) (inst : Quiver.{0} V) (w : ∀ {a b : V}, @Quiver.Hom V inst a b → ℕ)
      (Φ₁ Φ₂ : V → ℕ),
      Nontrivial V ∧ Finite V ∧
        (∃ (a b : V) (e : @Quiver.Hom V inst a b), 0 < w e) ∧
        @IsPotentialFor V inst ℕ _ _ w Φ₁ ∧ ¬ @IsPotentialFor V inst ℕ _ _ w Φ₂ := by
  let w : ∀ {a b : ShortcutQuiver}, (a ⟶ b) → ℕ := fun {_ _} _ ↦ 2
  let e21 : (⟨2⟩ : ShortcutQuiver) ⟶ ⟨1⟩ := ⟨by decide⟩
  refine ⟨ShortcutQuiver, inferInstance, w, fun x ↦ 2 * sqPhi x, sqPhi,
    inferInstance, inferInstance, ⟨⟨2⟩, ⟨1⟩, e21, by decide⟩, ?_, ?_⟩
  · intro a b e
    have he : b.val.val + 1 ≤ a.val.val := e.down
    change 2 * b.val.val + 2 ≤ 2 * a.val.val
    omega
  · intro hΦ
    have he := hΦ e21
    change 1 + 2 ≤ 2 at he
    omega

/-- Positive nontrivial finite witness for `PaperLib.Quiver.IsStepDecreasing` with at least one
arrow (`Fin 3` with $2 \to 1 \to 0$ and shortcut $2 \to 0$). -/
theorem exists_nontrivial_isStepDecreasing :
    ∃ (V : Type) (inst : Quiver.{0} V) (Φ : V → ℕ),
      Nontrivial V ∧ Finite V ∧ (∃ a b : V, Nonempty (@Quiver.Hom V inst a b)) ∧
        @IsStepDecreasing V inst Φ :=
  ⟨ShortcutQuiver, inferInstance, sqPhi, inferInstance, inferInstance,
    ⟨⟨2⟩, ⟨1⟩, ⟨(⟨by decide⟩ : (⟨2⟩ : ShortcutQuiver) ⟶ ⟨1⟩)⟩⟩, isStepDecreasing_sqPhi⟩

/-- Negative nontrivial finite witness for `PaperLib.Quiver.IsStepDecreasing`: the cyclic quiver on
`Fin 2` with $0 \leftrightarrows 1$ admits no unit-step decreasing invariant. -/
theorem exists_nontrivial_not_isStepDecreasing :
    ∃ (V : Type) (inst : Quiver.{0} V),
      Nontrivial V ∧ Finite V ∧ ∀ Φ : V → ℕ, ¬ @IsStepDecreasing V inst Φ :=
  ⟨CycleQuiver, inferInstance, inferInstance, inferInstance, not_isStepDecreasing_cycleQuiver⟩

/-- Nontrivial finite separation witness for `PaperLib.Quiver.HasTightStep`: on `Fin 3`
($2 \to 1 \to 0$ with shortcut $2 \to 0$) under the unit-step decreasing invariant $\Phi(v) = v$,
vertex $2$ emits both a $\Phi$-tight step to $1$ and an active non-tight arrow to $0$. -/
theorem exists_nontrivial_hasTightStep_and_not_hasTightStep :
    ∃ (V : Type) (inst : Quiver.{0} V) (Φ : V → ℕ) (a b c : V),
      Nontrivial V ∧ Finite V ∧ @IsStepDecreasing V inst Φ ∧
        @HasTightStep V inst Φ a b ∧
        Nonempty (@Quiver.Hom V inst a c) ∧ ¬ @HasTightStep V inst Φ a c := by
  let e21 : (⟨2⟩ : ShortcutQuiver) ⟶ ⟨1⟩ := ⟨by decide⟩
  let e20 : (⟨2⟩ : ShortcutQuiver) ⟶ ⟨0⟩ := ⟨by decide⟩
  exact ⟨ShortcutQuiver, inferInstance, sqPhi, ⟨2⟩, ⟨1⟩, ⟨0⟩,
    inferInstance, inferInstance, isStepDecreasing_sqPhi,
    ⟨⟨e21⟩, rfl⟩, ⟨e20⟩, fun h ↦ by cases h.2⟩

/-- Nontrivial finite separation witness on `Fin 3` ($2 \to 1 \to 0$ with shortcut $2 \to 0$)
exhibiting both a $\Phi$-tight path and a non-$\Phi$-tight path between the same endpoints under a
unit-step decreasing invariant $\Phi$. -/
theorem exists_nontrivial_isTightPath_and_not_isTightPath :
    ∃ (V : Type) (inst : Quiver.{0} V) (Φ : V → ℕ) (a b : V)
      (p q : @Path V inst a b),
      Nontrivial V ∧ Finite V ∧ @IsStepDecreasing V inst Φ ∧
        @IsTightPath V inst Φ a b p ∧ ¬ @IsTightPath V inst Φ a b q := by
  let e21 : (⟨2⟩ : ShortcutQuiver) ⟶ ⟨1⟩ := ⟨by decide⟩
  let e10 : (⟨1⟩ : ShortcutQuiver) ⟶ ⟨0⟩ := ⟨by decide⟩
  let e20 : (⟨2⟩ : ShortcutQuiver) ⟶ ⟨0⟩ := ⟨by decide⟩
  exact ⟨ShortcutQuiver, inferInstance, sqPhi, ⟨2⟩, ⟨0⟩,
    e21.toPath.cons e10, e20.toPath, inferInstance, inferInstance,
    isStepDecreasing_sqPhi, rfl, fun h ↦ by cases h⟩

/-- Nontrivial finite separation witness separating `PaperLib.Quiver.IsStepDecreasing` from
`PaperLib.Quiver.IsExactGrading`: `Fin 3` with $2 \to 1 \to 0$ and shortcut $2 \to 0$ carries a
unit-step decreasing invariant $\Phi$, whereas neither $\Phi$ nor any other function is an exact
grading. -/
theorem exists_nontrivial_isStepDecreasing_not_isExactGrading :
    ∃ (V : Type) (inst : Quiver.{0} V) (Φ : V → ℕ),
      Nontrivial V ∧ Finite V ∧ @IsStepDecreasing V inst Φ ∧
        ¬ @IsExactGrading V inst Φ ∧ ∀ Ψ : V → ℕ, ¬ @IsExactGrading V inst Ψ :=
  ⟨ShortcutQuiver, inferInstance, sqPhi, inferInstance, inferInstance,
    isStepDecreasing_sqPhi, not_isExactGrading_shortcutQuiver sqPhi,
    not_isExactGrading_shortcutQuiver⟩

/-- Positive nontrivial finite witness for `PaperLib.Quiver.IsExactGrading` with at least one arrow
(`Fin 3` with linear chain $2 \to 1 \to 0$). -/
theorem exists_nontrivial_isExactGrading :
    ∃ (V : Type) (inst : Quiver.{0} V) (Φ : V → ℕ),
      Nontrivial V ∧ Finite V ∧ (∃ a b : V, Nonempty (@Quiver.Hom V inst a b)) ∧
        @IsExactGrading V inst Φ :=
  ⟨ChainQuiver, inferInstance, cqPhi, inferInstance, inferInstance,
    ⟨⟨2⟩, ⟨1⟩, ⟨(⟨rfl⟩ : (⟨2⟩ : ChainQuiver) ⟶ ⟨1⟩)⟩⟩, isExactGrading_cqPhi⟩

end SeparationWitnesses

end PaperLib.Quiver
