module

public import PaperLib.Combinatorics.Quiver.LengthMaximizingInvariant.MaxPathLength
public import PaperLib.Combinatorics.Quiver.LengthMaximizingInvariant.StepPotential
public import TauCeti.Combinatorics.Quiver.Line

import TauCeti.RepresentationTheory.Quiver.Acyclic.FinitePaths

/-!
# Length-Maximizing Invariants, Strong Duality, and Acyclicity Criteria

This module develops length-maximizing vertex invariants, strong min-invariant / max-length
duality, finite-branching König termination criteria, finite acyclic quiver equivalences, and
concrete realizations and infinite separation witnesses on universe-polymorphic quivers:

- **Length-maximizing invariants and truncated outgoing length**
  (`PaperLib.Quiver.IsLengthMaximizingInvariant`, `PaperLib.Quiver.maxPathLengthNat`):
  step-decreasing invariants `Φ : V → ℕ` admitting a `Φ`-tight step out of every vertex of nonzero
  potential, together with the natural-valued truncation `(maxPathLengthFrom a).toNat` and its
  explicit infinity/sink guards (`PaperLib.Quiver.coe_maxPathLengthNat_of_ne_top`,
  `PaperLib.Quiver.maxPathLengthNat_eq_zero_of_eq_top`,
  `PaperLib.Quiver.maxPathLengthNat_eq_zero_iff`).
- **Bellman exactness, uniqueness, and greedy optimality**
  (`PaperLib.Quiver.isLengthMaximizingInvariant_iff_coe_eq_maxPathLengthFrom`,
  `PaperLib.Quiver.isLengthMaximizingInvariant_iff_sink_and_tight`,
  `PaperLib.Quiver.IsLengthMaximizingInvariant.eq_of_isLengthMaximizingInvariant`,
  `PaperLib.Quiver.IsLengthMaximizingInvariant.exists_isTightPath_and_isSink`,
  `PaperLib.Quiver.IsLengthMaximizingInvariant.length_eq_iff_isTightPath_and_isSink`): exact
  agreement with `PaperLib.Quiver.maxPathLengthFrom` in `ℕ∞`, uniqueness on any quiver, and
  characterization of maximum outgoing paths as `Φ`-tight paths terminating at sinks.
- **Min-invariant / max-length strong duality**
  (`PaperLib.Quiver.IsStepDecreasing.maxPathLengthFrom_le`,
  `PaperLib.Quiver.exists_isStepDecreasing_iff`,
  `PaperLib.Quiver.exists_isLengthMaximizingInvariant_iff`,
  `PaperLib.Quiver.existsUnique_isLengthMaximizingInvariant_iff`,
  `PaperLib.Quiver.tfae_maxPathLengthFrom_ne_top`,
  `PaperLib.Quiver.IsLengthMaximizingInvariant.isLeast_setOf_isStepDecreasing`,
  `PaperLib.Quiver.isLeast_maxPathLengthNat_setOf_isStepDecreasing`): equivalence between
  pointwise finiteness of `PaperLib.Quiver.maxPathLengthFrom` and existence of decreasing or
  length-maximizing invariants, realizing `PaperLib.Quiver.maxPathLengthNat` as the pointwise
  least step-decreasing invariant.
- **König finite-branching and finite acyclic quiver equivalences**
  (`PaperLib.Quiver.wellFounded_hom_iff_forall_maxPathLengthFrom_ne_top`,
  `PaperLib.Quiver.wellFounded_hom_iff_exists_isLengthMaximizingInvariant`,
  `PaperLib.Quiver.tfae_wellFounded_hom`, `PaperLib.Quiver.tfae_finite_isAcyclic`,
  `PaperLib.Quiver.isAcyclic_iff_exists_isLengthMaximizingInvariant`,
  `PaperLib.Quiver.IsLengthMaximizingInvariant.lt_natCard`): collapse of well-foundedness and
  finite maximum path length under finite out-branching `[∀ a : V, Finite (Σ b : V, a ⟶ b)]`, and
  five-way equivalence with `TauCeti.Quiver.IsAcyclic` on finite vertex sets `[Finite V]`.
- **Line-quiver realization and infinite counterexamples**
  (`PaperLib.Quiver.lineQuiverLengthInvariant`,
  `PaperLib.Quiver.isLengthMaximizingInvariant_lineQuiverLengthInvariant`,
  `PaperLib.Quiver.exists_nontrivial_isLengthMaximizingInvariant`,
  `PaperLib.Quiver.exists_nontrivial_isStepDecreasing_not_isLengthMaximizingInvariant`,
  `PaperLib.Quiver.exists_infinite_isAcyclic_not_exists_isStepDecreasing`,
  `PaperLib.Quiver.exists_infinite_wellFounded_isAcyclic_not_exists_isStepDecreasing`):
  closed-form unique length-maximizing invariant `n - 1 - i` on `TauCeti.LineQuiver n` for all
  `n : ℕ`, plus finite and infinite separation witnesses proving sharpness of vertex-finiteness
  and finite out-branching.

## Main declarations

- `PaperLib.Quiver.IsLengthMaximizingInvariant`, `PaperLib.Quiver.maxPathLengthNat`,
  `PaperLib.Quiver.coe_maxPathLengthNat_of_ne_top`: length-maximizing invariants and truncated
  maximum outgoing path length with finiteness guard.
- `PaperLib.Quiver.isLengthMaximizingInvariant_iff_coe_eq_maxPathLengthFrom`,
  `PaperLib.Quiver.isLengthMaximizingInvariant_iff_sink_and_tight`,
  `PaperLib.Quiver.IsLengthMaximizingInvariant.eq_of_isLengthMaximizingInvariant`,
  `PaperLib.Quiver.IsLengthMaximizingInvariant.length_eq_iff_isTightPath_and_isSink`: Bellman
  exactness, uniqueness, and greedy optimal-path characterization.
- `PaperLib.Quiver.IsStepDecreasing.maxPathLengthFrom_le`,
  `PaperLib.Quiver.tfae_maxPathLengthFrom_ne_top`,
  `PaperLib.Quiver.IsLengthMaximizingInvariant.isLeast_setOf_isStepDecreasing`,
  `PaperLib.Quiver.isLeast_maxPathLengthNat_setOf_isStepDecreasing`: weak and strong
  min-invariant / max-length duality.
- `PaperLib.Quiver.wellFounded_hom_iff_forall_maxPathLengthFrom_ne_top`,
  `PaperLib.Quiver.wellFounded_hom_iff_exists_isLengthMaximizingInvariant`,
  `PaperLib.Quiver.tfae_finite_isAcyclic`,
  `PaperLib.Quiver.IsLengthMaximizingInvariant.lt_natCard`: König finite-branching criterion and
  finite acyclic quiver equivalences.
- `PaperLib.Quiver.lineQuiverLengthInvariant`,
  `PaperLib.Quiver.isLengthMaximizingInvariant_lineQuiverLengthInvariant`,
  `PaperLib.Quiver.exists_nontrivial_isStepDecreasing_not_isLengthMaximizingInvariant`,
  `PaperLib.Quiver.exists_infinite_isAcyclic_not_exists_isStepDecreasing`,
  `PaperLib.Quiver.exists_infinite_wellFounded_isAcyclic_not_exists_isStepDecreasing`: realization
  on `TauCeti.LineQuiver n` and sharpness counterexamples.

## References

* Hao Wu, *A Stochastic Gradient Descent Theorem and the Back-Propagation Algorithm*,
  arXiv:2104.00539 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Quiver

open _root_.Quiver

universe u v

section DefsAndBellmanExactness

variable {V : Type u} [Quiver.{v} V]

/-! ### Length-maximizing invariants and truncated maximum outgoing path length -/

/-- A vertex function $\Phi : V \to \mathbb{N}$ is a length-maximizing invariant on $V$ if it is
unit-step decreasing and every vertex $a$ with $\Phi(a) \neq 0$ admits an outgoing $\Phi$-tight
step to some vertex $b$. -/
def IsLengthMaximizingInvariant (Φ : V → ℕ) : Prop :=
  IsStepDecreasing Φ ∧ ∀ a : V, Φ a ≠ 0 → ∃ b : V, HasTightStep Φ a b

/-- Definitional equality for `PaperLib.Quiver.IsLengthMaximizingInvariant`. -/
lemma isLengthMaximizingInvariant_def (Φ : V → ℕ) :
    IsLengthMaximizingInvariant Φ =
      (IsStepDecreasing Φ ∧ ∀ a : V, Φ a ≠ 0 → ∃ b : V, HasTightStep Φ a b) := by rfl

/-- Unfolding equivalence characterizing `PaperLib.Quiver.IsLengthMaximizingInvariant`. -/
@[grind =]
lemma isLengthMaximizingInvariant_iff {Φ : V → ℕ} :
    IsLengthMaximizingInvariant Φ ↔
      IsStepDecreasing Φ ∧ ∀ a : V, Φ a ≠ 0 → ∃ b : V, HasTightStep Φ a b := Iff.rfl

/-- Every length-maximizing invariant is unit-step decreasing. -/
lemma IsLengthMaximizingInvariant.isStepDecreasing {Φ : V → ℕ}
    (hΦ : IsLengthMaximizingInvariant Φ) : IsStepDecreasing Φ := hΦ.1

/-- Every vertex $a$ of nonzero potential under a length-maximizing invariant $\Phi$ emits at least
one $\Phi$-tight step. -/
lemma IsLengthMaximizingInvariant.exists_hasTightStep_of_ne_zero {Φ : V → ℕ}
    (hΦ : IsLengthMaximizingInvariant Φ) {a : V} (ha : Φ a ≠ 0) :
    ∃ b : V, HasTightStep Φ a b := hΦ.2 a ha

/-- The truncated maximum outgoing path length from `a`, valued in `ℕ`, obtained from
`PaperLib.Quiver.maxPathLengthFrom a : ℕ∞` via `ENat.toNat` (mapping `⊤` to `0`). -/
noncomputable def maxPathLengthNat (a : V) : ℕ :=
  (maxPathLengthFrom a).toNat

/-- Definitional expansion of `PaperLib.Quiver.maxPathLengthNat`. -/
theorem maxPathLengthNat_def (a : V) :
    maxPathLengthNat a = (maxPathLengthFrom a).toNat := by rfl

/-- Finiteness guard for `PaperLib.Quiver.maxPathLengthNat`: when `maxPathLengthFrom a ≠ ⊤`,
coercing `maxPathLengthNat a` back to `ℕ∞` recovers `maxPathLengthFrom a` without truncation. -/
theorem coe_maxPathLengthNat_of_ne_top {a : V} (h : maxPathLengthFrom a ≠ ⊤) :
    (maxPathLengthNat a : ℕ∞) = maxPathLengthFrom a :=
  ENat.natCast_toNat h

/-- Totalized-value guard at infinity: when `maxPathLengthFrom a = ⊤`, `maxPathLengthNat a` takes
the truncated default value `0`. -/
@[simp]
theorem maxPathLengthNat_eq_zero_of_eq_top {a : V} (h : maxPathLengthFrom a = ⊤) :
    maxPathLengthNat a = 0 := by
  rw [maxPathLengthNat_def, h, ENat.toNat_top]

/-- At any sink vertex `a`, `PaperLib.Quiver.maxPathLengthNat a` vanishes. -/
theorem maxPathLengthNat_eq_zero_of_isSink {a : V} (h : TauCeti.Quiver.IsSink a) :
    maxPathLengthNat a = 0 := by
  rw [maxPathLengthNat_def, maxPathLengthFrom_eq_zero_of_isSink h, ENat.toNat_zero]

/-- `PaperLib.Quiver.maxPathLengthNat a` vanishes if and only if either `a` is a genuine sink or
`maxPathLengthFrom a = ⊤` (the truncation sentinel). -/
theorem maxPathLengthNat_eq_zero_iff {a : V} :
    maxPathLengthNat a = 0 ↔ TauCeti.Quiver.IsSink a ∨ maxPathLengthFrom a = ⊤ := by
  rw [maxPathLengthNat_def, ENat.toNat_eq_zero, maxPathLengthFrom_eq_zero_iff]

/-! ### Exactness, uniqueness, and greedy optimality -/

/-- Greedy optimal trajectory construction: under a length-maximizing invariant $\Phi$, every
vertex $a$ is the source of a $\Phi$-tight path of length $\Phi(a)$ terminating at a sink. -/
theorem IsLengthMaximizingInvariant.exists_isTightPath_and_isSink {Φ : V → ℕ}
    (hΦ : IsLengthMaximizingInvariant Φ) (a : V) :
    ∃ (b : V) (p : Path a b), p.length = Φ a ∧ IsTightPath Φ p ∧ TauCeti.Quiver.IsSink b := by
  suffices ∀ n : ℕ, ∀ x : V, Φ x = n →
      ∃ (b : V) (p : Path x b), p.length = n ∧ IsTightPath Φ p ∧ TauCeti.Quiver.IsSink b from
    this (Φ a) a rfl
  intro n
  induction n with
  | zero =>
    intro x hx
    exact ⟨x, Path.nil, Path.length_nil, isTightPath_nil Φ x,
      hΦ.isStepDecreasing.isSink_of_eq_zero hx⟩
  | succ k ih =>
    intro x hx
    obtain ⟨c, hc⟩ := hΦ.exists_hasTightStep_of_ne_zero (by omega : Φ x ≠ 0)
    obtain ⟨e⟩ := hc.nonempty_hom
    have hstep : Φ c + 1 = Φ x := hc.step_eq
    obtain ⟨b, q, hq_len, hq_tight, hb_sink⟩ := ih c (by omega)
    refine ⟨b, e.toPath.comp q, ?_, ?_, hb_sink⟩
    · rw [Path.length_comp, Path.length_toPath, hq_len]
      omega
    · exact hΦ.isStepDecreasing.isTightPath_comp_iff.mpr
        ⟨isTightPath_toPath_iff.mpr hstep, hq_tight⟩

/-- Every length-maximizing invariant $\Phi$ agrees pointwise in $\mathbb{N}_\infty$ with the
maximum outgoing path length `PaperLib.Quiver.maxPathLengthFrom`. -/
theorem IsLengthMaximizingInvariant.coe_eq_maxPathLengthFrom {Φ : V → ℕ}
    (hΦ : IsLengthMaximizingInvariant Φ) (a : V) :
    (Φ a : ℕ∞) = maxPathLengthFrom a := by
  apply le_antisymm
  · obtain ⟨b, p, hp_len, -, -⟩ := hΦ.exists_isTightPath_and_isSink a
    exact coe_le_maxPathLengthFrom_iff.mpr ⟨b, p, hp_len⟩
  · exact maxPathLengthFrom_le_iff.mpr fun b p ↦
      Nat.cast_le.mpr (hΦ.isStepDecreasing.length_le (b := b) p)

private theorem sink_and_tight_of_coe_eq_maxPathLengthFrom {Φ : V → ℕ}
    (h : ∀ a : V, (Φ a : ℕ∞) = maxPathLengthFrom a) :
    (∀ a : V, TauCeti.Quiver.IsSink a → Φ a = 0) ∧
      IsStepDecreasing Φ ∧
      (∀ a : V, ¬ TauCeti.Quiver.IsSink a → ∃ b : V, HasTightStep Φ a b) := by
  have hsink : ∀ a : V, TauCeti.Quiver.IsSink a → Φ a = 0 := fun a ha ↦ by
    have h0 : (Φ a : ℕ∞) = 0 := (h a).trans (maxPathLengthFrom_eq_zero_of_isSink ha)
    exact Nat.cast_eq_zero.mp h0
  have hdec : IsStepDecreasing Φ := isStepDecreasing_iff.mpr fun a b e ↦ by
    have hle : ((Φ b + 1 : ℕ) : ℕ∞) ≤ (Φ a : ℕ∞) := by
      rw [Nat.cast_add, Nat.cast_one, h b, h a]
      exact succ_maxPathLengthFrom_le e
    exact Nat.cast_le.mp hle
  refine ⟨hsink, hdec, fun a hna ↦ ?_⟩
  have ha_ne : Φ a ≠ 0 := by
    intro ha0
    have hmax0 : maxPathLengthFrom a = 0 := by
      rw [← h a, ha0, Nat.cast_zero]
    exact hna (maxPathLengthFrom_eq_zero_iff.mp hmax0)
  by_contra hno
  have hbound : maxPathLengthFrom a ≤ ((Φ a - 1 : ℕ) : ℕ∞) := by
    rw [maxPathLengthFrom_eq_iSup_succ]
    refine iSup_le fun b ↦ ?_
    obtain ⟨e⟩ := b.property
    have hle : Φ b.val + 1 ≤ Φ a := hdec.step_le e
    have hne : Φ b.val + 1 ≠ Φ a := fun heq ↦ hno ⟨b.val, hasTightStep_iff.mpr ⟨⟨e⟩, heq⟩⟩
    have hlt : Φ b.val + 1 ≤ Φ a - 1 := by omega
    rw [← h b.val, ← Nat.cast_one, ← Nat.cast_add]
    exact Nat.cast_le.mpr hlt
  rw [← h a, Nat.cast_le] at hbound
  omega

/-- A function $\Phi : V \to \mathbb{N}$ is a length-maximizing invariant if and only if
$(\Phi(a) : \mathbb{N}_\infty) = \mathrm{maxPathLengthFrom}(a)$ for every vertex $a \in V$. -/
theorem isLengthMaximizingInvariant_iff_coe_eq_maxPathLengthFrom {Φ : V → ℕ} :
    IsLengthMaximizingInvariant Φ ↔ ∀ a : V, (Φ a : ℕ∞) = maxPathLengthFrom a := by
  refine ⟨fun hΦ a ↦ hΦ.coe_eq_maxPathLengthFrom a, fun h ↦ ?_⟩
  obtain ⟨hsink, hdec, htight⟩ := sink_and_tight_of_coe_eq_maxPathLengthFrom h
  exact isLengthMaximizingInvariant_iff.mpr
    ⟨hdec, fun a ha ↦ htight a fun hs ↦ ha (hsink a hs)⟩

/-- Bellman sink/non-sink characterization: $\Phi : V \to \mathbb{N}$ is a length-maximizing
invariant if and only if $\Phi$ vanishes on sinks, is unit-step decreasing, and admits a
$\Phi$-tight outgoing step from every non-sink vertex. -/
theorem isLengthMaximizingInvariant_iff_sink_and_tight {Φ : V → ℕ} :
    IsLengthMaximizingInvariant Φ ↔
      (∀ a : V, TauCeti.Quiver.IsSink a → Φ a = 0) ∧
        IsStepDecreasing Φ ∧
        (∀ a : V, ¬ TauCeti.Quiver.IsSink a → ∃ b : V, HasTightStep Φ a b) := by
  refine ⟨fun hΦ ↦ sink_and_tight_of_coe_eq_maxPathLengthFrom hΦ.coe_eq_maxPathLengthFrom, ?_⟩
  rintro ⟨hsink, hdec, htight⟩
  exact isLengthMaximizingInvariant_iff.mpr
    ⟨hdec, fun a ha ↦ htight a fun hs ↦ ha (hsink a hs)⟩

/-- Three-way equivalence (`List.TFAE`) characterizing length-maximizing invariants via
`PaperLib.Quiver.maxPathLengthFrom` and via Bellman sink/non-sink conditions. -/
theorem tfae_isLengthMaximizingInvariant (Φ : V → ℕ) :
    List.TFAE [
      IsLengthMaximizingInvariant Φ,
      ∀ a : V, (Φ a : ℕ∞) = maxPathLengthFrom a,
      (∀ a : V, TauCeti.Quiver.IsSink a → Φ a = 0) ∧
        IsStepDecreasing Φ ∧
        (∀ a : V, ¬ TauCeti.Quiver.IsSink a → ∃ b : V, HasTightStep Φ a b)] := by
  tfae_have 1 ↔ 2 := isLengthMaximizingInvariant_iff_coe_eq_maxPathLengthFrom
  tfae_have 1 ↔ 3 := isLengthMaximizingInvariant_iff_sink_and_tight
  tfae_finish

/-- Uniqueness of length-maximizing invariants: at most one length-maximizing invariant can exist
on any quiver. -/
theorem IsLengthMaximizingInvariant.eq_of_isLengthMaximizingInvariant {Φ₁ Φ₂ : V → ℕ}
    (hΦ₁ : IsLengthMaximizingInvariant Φ₁) (hΦ₂ : IsLengthMaximizingInvariant Φ₂) :
    Φ₁ = Φ₂ :=
  funext fun a ↦
    ENat.natCast_inj.mp ((hΦ₁.coe_eq_maxPathLengthFrom a).trans
      (hΦ₂.coe_eq_maxPathLengthFrom a).symm)

/-- Any length-maximizing invariant $\Phi$ on $V$ coincides with
`PaperLib.Quiver.maxPathLengthNat`. -/
theorem IsLengthMaximizingInvariant.eq_maxPathLengthNat {Φ : V → ℕ}
    (hΦ : IsLengthMaximizingInvariant Φ) :
    Φ = maxPathLengthNat (V := V) :=
  funext fun a ↦ by
    rw [maxPathLengthNat_def, ← hΦ.coe_eq_maxPathLengthFrom a, ENat.toNat_natCast]

/-- Under a length-maximizing invariant $\Phi$, a vertex has potential zero if and only if it is a
sink. -/
theorem IsLengthMaximizingInvariant.eq_zero_iff_isSink {Φ : V → ℕ}
    (hΦ : IsLengthMaximizingInvariant Φ) {a : V} :
    Φ a = 0 ↔ TauCeti.Quiver.IsSink a := by
  rw [← Nat.cast_eq_zero (R := ℕ∞), hΦ.coe_eq_maxPathLengthFrom a, maxPathLengthFrom_eq_zero_iff]

/-- Greedy optimality characterization: under a length-maximizing invariant $\Phi$, an outgoing
path $p : \mathrm{Path}\, a\, b$ attains the maximum length $\Phi(a)$ if and only if $p$ is
$\Phi$-tight and its endpoint $b$ is a sink. -/
theorem IsLengthMaximizingInvariant.length_eq_iff_isTightPath_and_isSink {Φ : V → ℕ}
    {a b : V} {p : Path a b} (hΦ : IsLengthMaximizingInvariant Φ) :
    p.length = Φ a ↔ IsTightPath Φ p ∧ TauCeti.Quiver.IsSink b := by
  rw [isTightPath_iff, ← hΦ.eq_zero_iff_isSink]
  refine ⟨fun hp ↦ ?_, fun ⟨htight, hb0⟩ ↦ by rw [hb0, zero_add] at htight; exact htight⟩
  have hle : Φ b + p.length ≤ Φ a := hΦ.isStepDecreasing.add_length_le p
  omega

end DefsAndBellmanExactness

section StrongDuality

variable {V : Type u} [Quiver.{v} V]

/-! ### Min-invariant / max-length strong duality -/

/-- Weak duality: every unit-step decreasing invariant $\Psi : V \to \mathbb{N}$ bounds
`PaperLib.Quiver.maxPathLengthFrom` from above at every vertex. -/
theorem IsStepDecreasing.maxPathLengthFrom_le {Ψ : V → ℕ} (hΨ : IsStepDecreasing Ψ) (a : V) :
    maxPathLengthFrom a ≤ (Ψ a : ℕ∞) :=
  maxPathLengthFrom_le_iff.mpr fun b p ↦ Nat.cast_le.mpr (hΨ.length_le (b := b) p)

/-- Under any unit-step decreasing invariant $\Psi : V \to \mathbb{N}$,
`PaperLib.Quiver.maxPathLengthFrom` is finite at every vertex. -/
theorem IsStepDecreasing.maxPathLengthFrom_ne_top {Ψ : V → ℕ} (hΨ : IsStepDecreasing Ψ) (a : V) :
    maxPathLengthFrom a ≠ ⊤ :=
  ne_top_of_le_ne_top (ENat.natCast_ne_top (Ψ a)) (hΨ.maxPathLengthFrom_le a)

/-- Every unit-step decreasing invariant $\Psi : V \to \mathbb{N}$ dominates
`PaperLib.Quiver.maxPathLengthNat` pointwise. -/
theorem IsStepDecreasing.maxPathLengthNat_le {Ψ : V → ℕ} (hΨ : IsStepDecreasing Ψ) (a : V) :
    maxPathLengthNat a ≤ Ψ a := by
  have hle := hΨ.maxPathLengthFrom_le a
  rw [← coe_maxPathLengthNat_of_ne_top (hΨ.maxPathLengthFrom_ne_top a), Nat.cast_le] at hle
  exact hle

/-- Whenever `PaperLib.Quiver.maxPathLengthFrom` is finite at every vertex,
`PaperLib.Quiver.maxPathLengthNat` is a length-maximizing invariant on `V`. -/
theorem isLengthMaximizingInvariant_maxPathLengthNat (h : ∀ a : V, maxPathLengthFrom a ≠ ⊤) :
    IsLengthMaximizingInvariant (maxPathLengthNat (V := V)) :=
  isLengthMaximizingInvariant_iff_coe_eq_maxPathLengthFrom.mpr fun a ↦
    coe_maxPathLengthNat_of_ne_top (h a)

/-- A quiver admits a unit-step decreasing invariant if and only if
`PaperLib.Quiver.maxPathLengthFrom` is finite at every vertex. -/
theorem exists_isStepDecreasing_iff :
    (∃ Ψ : V → ℕ, IsStepDecreasing Ψ) ↔ ∀ a : V, maxPathLengthFrom a ≠ ⊤ :=
  ⟨fun ⟨Ψ, hΨ⟩ a ↦ hΨ.maxPathLengthFrom_ne_top (Ψ := Ψ) a,
    fun h ↦ ⟨maxPathLengthNat, (isLengthMaximizingInvariant_maxPathLengthNat h).isStepDecreasing⟩⟩

/-- A quiver admits a length-maximizing invariant if and only if
`PaperLib.Quiver.maxPathLengthFrom` is finite at every vertex. -/
theorem exists_isLengthMaximizingInvariant_iff :
    (∃ Φ : V → ℕ, IsLengthMaximizingInvariant Φ) ↔ ∀ a : V, maxPathLengthFrom a ≠ ⊤ :=
  ⟨fun ⟨Φ, hΦ⟩ a ↦ hΦ.isStepDecreasing.maxPathLengthFrom_ne_top (Ψ := Φ) a,
    fun h ↦ ⟨maxPathLengthNat, isLengthMaximizingInvariant_maxPathLengthNat h⟩⟩

/-- A quiver admits a unique length-maximizing invariant if and only if
`PaperLib.Quiver.maxPathLengthFrom` is finite at every vertex. -/
theorem existsUnique_isLengthMaximizingInvariant_iff :
    (∃! Φ : V → ℕ, IsLengthMaximizingInvariant Φ) ↔ ∀ a : V, maxPathLengthFrom a ≠ ⊤ := by
  refine ⟨?_, fun h ↦ ⟨maxPathLengthNat, isLengthMaximizingInvariant_maxPathLengthNat h,
    fun Φ hΦ ↦ hΦ.eq_maxPathLengthNat (Φ := Φ)⟩⟩
  rintro ⟨Φ, hΦ, -⟩ a
  exact hΦ.isStepDecreasing.maxPathLengthFrom_ne_top (Ψ := Φ) a

variable (V) in
/-- Four-way strong duality equivalence (`List.TFAE`) between pointwise finiteness of
`PaperLib.Quiver.maxPathLengthFrom` and existence / unique existence of decreasing and
length-maximizing invariants. -/
theorem tfae_maxPathLengthFrom_ne_top :
    List.TFAE [
      ∀ a : V, maxPathLengthFrom a ≠ ⊤,
      ∃ Ψ : V → ℕ, IsStepDecreasing Ψ,
      ∃ Φ : V → ℕ, IsLengthMaximizingInvariant Φ,
      ∃! Φ : V → ℕ, IsLengthMaximizingInvariant Φ] := by
  tfae_have 2 ↔ 1 := exists_isStepDecreasing_iff
  tfae_have 3 ↔ 1 := exists_isLengthMaximizingInvariant_iff
  tfae_have 4 ↔ 1 := existsUnique_isLengthMaximizingInvariant_iff
  tfae_finish

/-- Any length-maximizing invariant $\Phi$ is pointwise bounded above by every unit-step decreasing
invariant $\Psi$. -/
theorem IsLengthMaximizingInvariant.le_of_isStepDecreasing {Φ Ψ : V → ℕ}
    (hΦ : IsLengthMaximizingInvariant Φ) (hΨ : IsStepDecreasing Ψ) (a : V) :
    Φ a ≤ Ψ a := by
  rw [hΦ.eq_maxPathLengthNat]
  exact hΨ.maxPathLengthNat_le a

/-- Strong duality (pointwise minimum form): any length-maximizing invariant $\Phi$ is the least
element of `{Ψ : V → ℕ | IsStepDecreasing Ψ}` under the pointwise order. -/
theorem IsLengthMaximizingInvariant.isLeast_setOf_isStepDecreasing {Φ : V → ℕ}
    (hΦ : IsLengthMaximizingInvariant Φ) :
    IsLeast {Ψ : V → ℕ | IsStepDecreasing Ψ} Φ :=
  ⟨hΦ.isStepDecreasing, fun Ψ hΨ a ↦ hΦ.le_of_isStepDecreasing (Ψ := Ψ) hΨ a⟩

/-- When `PaperLib.Quiver.maxPathLengthFrom` is finite everywhere,
`PaperLib.Quiver.maxPathLengthNat` is the least element of `{Ψ : V → ℕ | IsStepDecreasing Ψ}`
under the pointwise order. -/
theorem isLeast_maxPathLengthNat_setOf_isStepDecreasing
    (h : ∀ a : V, maxPathLengthFrom a ≠ ⊤) :
    IsLeast {Ψ : V → ℕ | IsStepDecreasing Ψ} (maxPathLengthNat (V := V)) :=
  (isLengthMaximizingInvariant_maxPathLengthNat h).isLeast_setOf_isStepDecreasing

end StrongDuality

section KonigAndFiniteAcyclic

variable {V : Type u} [Quiver.{v} V]

/-! ### König finite-branching criterion and finite acyclic quiver equivalences -/

private lemma transGen_of_length_pos {a b : V} (p : Path a b) (hp : 0 < p.length) :
    Relation.TransGen (fun y x : V ↦ Nonempty (x ⟶ y)) b a := by
  induction p with
  | nil => cases hp
  | @cons c d q e ih =>
    cases q with
    | nil => exact Relation.TransGen.single ⟨e⟩
    | cons r f => exact Relation.TransGen.head ⟨e⟩ (ih (Nat.succ_pos r.length))

/-- Any quiver whose reverse step relation `(b, a) ↦ Nonempty (a ⟶ b)` is well-founded is
directed-acyclic (`TauCeti.Quiver.IsAcyclic V`). -/
theorem isAcyclic_of_wellFounded_hom
    (hwf : WellFounded (fun b a : V ↦ Nonempty (a ⟶ b))) :
    TauCeti.Quiver.IsAcyclic V := by
  rw [TauCeti.Quiver.isAcyclic_iff_forall_not_length_pos]
  intro a p hp
  exact (WellFounded.irrefl hwf.transGen).irrefl a (transGen_of_length_pos p hp)

/-- König finite-branching criterion: when every vertex `a : V` has finitely many outgoing arrows
`[∀ a : V, Finite (Σ b : V, a ⟶ b)]`, the reverse step relation `(b, a) ↦ Nonempty (a ⟶ b)` is
well-founded if and only if `PaperLib.Quiver.maxPathLengthFrom a ≠ ⊤` for all `a : V`. -/
theorem wellFounded_hom_iff_forall_maxPathLengthFrom_ne_top
    [∀ a : V, Finite (Σ b : V, a ⟶ b)] :
    WellFounded (fun b a : V ↦ Nonempty (a ⟶ b)) ↔ ∀ a : V, maxPathLengthFrom a ≠ ⊤ := by
  refine ⟨fun hwf a ↦ ?_, fun h ↦
    (isLengthMaximizingInvariant_maxPathLengthNat h).isStepDecreasing.wellFounded_hom⟩
  induction a using hwf.induction with
  | h a ih =>
    have hfin : Finite {b : V // Nonempty (a ⟶ b)} :=
      Finite.of_surjective (fun x : Σ b : V, a ⟶ b ↦ ⟨x.1, ⟨x.2⟩⟩) fun ⟨b, ⟨e⟩⟩ ↦ ⟨⟨b, e⟩, rfl⟩
    let g : {b : V // Nonempty (a ⟶ b)} → ℕ := fun b ↦ maxPathLengthNat b.val + 1
    have hsup : maxPathLengthFrom a = ⨆ b : {b : V // Nonempty (a ⟶ b)}, (g b : ℕ∞) := by
      rw [maxPathLengthFrom_eq_iSup_succ]
      refine iSup_congr fun b ↦ ?_
      rw [Nat.cast_add, Nat.cast_one, coe_maxPathLengthNat_of_ne_top (ih b.val b.property)]
    rw [hsup]
    exact ENat.iSup_natCast_ne_top.mpr (Set.finite_range g).bddAbove

/-- Under finite out-branching `[∀ a : V, Finite (Σ b : V, a ⟶ b)]`, the reverse step relation is
well-founded if and only if `V` admits a length-maximizing invariant. -/
theorem wellFounded_hom_iff_exists_isLengthMaximizingInvariant
    [∀ a : V, Finite (Σ b : V, a ⟶ b)] :
    WellFounded (fun b a : V ↦ Nonempty (a ⟶ b)) ↔
      ∃ Φ : V → ℕ, IsLengthMaximizingInvariant Φ :=
  wellFounded_hom_iff_forall_maxPathLengthFrom_ne_top.trans
    exists_isLengthMaximizingInvariant_iff.symm

variable (V) in
/-- Three-way König finite-branching equivalence (`List.TFAE`) under
`[∀ a : V, Finite (Σ b : V, a ⟶ b)]`. -/
theorem tfae_wellFounded_hom [∀ a : V, Finite (Σ b : V, a ⟶ b)] :
    List.TFAE [
      WellFounded (fun b a : V ↦ Nonempty (a ⟶ b)),
      ∀ a : V, maxPathLengthFrom a ≠ ⊤,
      ∃ Φ : V → ℕ, IsLengthMaximizingInvariant Φ] := by
  tfae_have 1 ↔ 2 := wellFounded_hom_iff_forall_maxPathLengthFrom_ne_top
  tfae_have 3 ↔ 2 := exists_isLengthMaximizingInvariant_iff
  tfae_finish

/-- In any finite acyclic quiver `[Finite V]`, every directed path has length strictly less than
`Nat.card V` (with no finiteness assumption on parallel arrow types). -/
theorem isAcyclic_length_lt_natCard [Finite V] (h : TauCeti.Quiver.IsAcyclic V)
    {a b : V} (p : Path a b) : p.length < Nat.card V := by
  obtain ⟨inst⟩ := nonempty_fintype V
  rw [Nat.card_eq_fintype_card]
  exact h.length_lt_card p

/-- On a finite vertex type `[Finite V]`, `TauCeti.Quiver.IsAcyclic V` holds if and only if
`PaperLib.Quiver.maxPathLengthFrom a ≠ ⊤` for all `a : V`. -/
theorem isAcyclic_iff_forall_maxPathLengthFrom_ne_top [Finite V] :
    TauCeti.Quiver.IsAcyclic V ↔ ∀ a : V, maxPathLengthFrom a ≠ ⊤ := by
  refine ⟨fun h a ↦ ?_, fun h ↦
    (isLengthMaximizingInvariant_maxPathLengthNat h).isStepDecreasing.isAcyclic⟩
  have hle : maxPathLengthFrom a ≤ (Nat.card V : ℕ∞) :=
    maxPathLengthFrom_le_iff.mpr fun b p ↦
      Nat.cast_le.mpr (isAcyclic_length_lt_natCard h (b := b) p).le
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top (Nat.card V)) hle

/-- On a finite vertex type `[Finite V]`, `TauCeti.Quiver.IsAcyclic V` holds if and only if `V`
admits a unit-step decreasing invariant. -/
theorem isAcyclic_iff_exists_isStepDecreasing [Finite V] :
    TauCeti.Quiver.IsAcyclic V ↔ ∃ Ψ : V → ℕ, IsStepDecreasing Ψ :=
  isAcyclic_iff_forall_maxPathLengthFrom_ne_top.trans exists_isStepDecreasing_iff.symm

/-- On a finite vertex type `[Finite V]`, `TauCeti.Quiver.IsAcyclic V` holds if and only if `V`
admits a length-maximizing invariant. -/
theorem isAcyclic_iff_exists_isLengthMaximizingInvariant [Finite V] :
    TauCeti.Quiver.IsAcyclic V ↔ ∃ Φ : V → ℕ, IsLengthMaximizingInvariant Φ :=
  isAcyclic_iff_forall_maxPathLengthFrom_ne_top.trans exists_isLengthMaximizingInvariant_iff.symm

variable (V) in
/-- Five-way equivalence (`List.TFAE`) characterizing acyclicity of quivers on a finite vertex type
`[Finite V]` without any finiteness restriction on arrow sets. -/
theorem tfae_finite_isAcyclic [Finite V] :
    List.TFAE [
      TauCeti.Quiver.IsAcyclic V,
      ∀ (a b : V) (p : Path a b), p.length < Nat.card V,
      ∀ a : V, maxPathLengthFrom a ≠ ⊤,
      ∃ Ψ : V → ℕ, IsStepDecreasing Ψ,
      ∃ Φ : V → ℕ, IsLengthMaximizingInvariant Φ] := by
  tfae_have 1 → 2 := fun h a b p ↦ isAcyclic_length_lt_natCard h p
  tfae_have 2 → 3 := fun h a ↦
    ne_top_of_le_ne_top (ENat.natCast_ne_top (Nat.card V))
      (maxPathLengthFrom_le_iff.mpr fun b p ↦ Nat.cast_le.mpr (h a b p).le)
  tfae_have 3 ↔ 4 := exists_isStepDecreasing_iff.symm
  tfae_have 3 ↔ 5 := exists_isLengthMaximizingInvariant_iff.symm
  tfae_have 4 → 1 := fun ⟨Ψ, hΨ⟩ ↦ hΨ.isAcyclic (Φ := Ψ)
  tfae_finish

/-- On a finite vertex type `[Finite V]`, any length-maximizing invariant $\Phi$ takes values
strictly less than `Nat.card V` at every vertex. -/
theorem IsLengthMaximizingInvariant.lt_natCard [Finite V] {Φ : V → ℕ}
    (hΦ : IsLengthMaximizingInvariant Φ) (a : V) :
    Φ a < Nat.card V := by
  obtain ⟨b, p, hp_len, -, -⟩ := hΦ.exists_isTightPath_and_isSink a
  rw [← hp_len]
  exact isAcyclic_length_lt_natCard hΦ.isStepDecreasing.isAcyclic p

end KonigAndFiniteAcyclic

section LineQuiverAndCounterexamples

/-! ### Realization on `TauCeti.LineQuiver n` and sharpness counterexamples -/

/-- The explicit vertex invariant $i \mapsto n - 1 - i$ on the linearly oriented type-$A$ quiver
`TauCeti.LineQuiver n`. -/
def lineQuiverLengthInvariant (n : ℕ) (i : TauCeti.LineQuiver n) : ℕ :=
  n - 1 - ((TauCeti.DoubledQuiver.OrientedQuiver.vertexEquiv (SimpleGraph.pathGraph n)
    (TauCeti.DoubledQuiver.Orientation.ofLinearOrder _)).symm i).val

/-- Definitional expansion of `PaperLib.Quiver.lineQuiverLengthInvariant`. -/
theorem lineQuiverLengthInvariant_def (n : ℕ) (i : TauCeti.LineQuiver n) :
    lineQuiverLengthInvariant n i =
      n - 1 - ((TauCeti.DoubledQuiver.OrientedQuiver.vertexEquiv (SimpleGraph.pathGraph n)
        (TauCeti.DoubledQuiver.Orientation.ofLinearOrder _)).symm i).val := by rfl

/-- Evaluating `PaperLib.Quiver.lineQuiverLengthInvariant n` on the image of `k : Fin n` yields
`n - 1 - k.val`. -/
@[simp, grind =]
theorem lineQuiverLengthInvariant_vertex (n : ℕ) (k : Fin n) :
    lineQuiverLengthInvariant n
      (TauCeti.DoubledQuiver.OrientedQuiver.vertex (SimpleGraph.pathGraph n)
        (TauCeti.DoubledQuiver.Orientation.ofLinearOrder _) k) = n - 1 - k.val := by
  rw [lineQuiverLengthInvariant_def,
    TauCeti.DoubledQuiver.OrientedQuiver.vertexEquiv_symm_vertex]

/-- For every `n : ℕ`, `PaperLib.Quiver.lineQuiverLengthInvariant n` is an exact arrow grading on
`TauCeti.LineQuiver n`. -/
theorem isExactGrading_lineQuiverLengthInvariant (n : ℕ) :
    IsExactGrading (lineQuiverLengthInvariant n) :=
  isExactGrading_iff.mpr fun i j e ↦ by
    have he := TauCeti.LineQuiver.index_add_one_eq e
    have _hj := ((TauCeti.DoubledQuiver.OrientedQuiver.vertexEquiv (SimpleGraph.pathGraph n)
      (TauCeti.DoubledQuiver.Orientation.ofLinearOrder _)).symm j).isLt
    rw [lineQuiverLengthInvariant_def, lineQuiverLengthInvariant_def]
    omega

/-- For every `n : ℕ`, `PaperLib.Quiver.lineQuiverLengthInvariant n` ($i \mapsto n - 1 - i$) is a
length-maximizing invariant on `TauCeti.LineQuiver n`. -/
theorem isLengthMaximizingInvariant_lineQuiverLengthInvariant (n : ℕ) :
    IsLengthMaximizingInvariant (lineQuiverLengthInvariant n) := by
  refine isLengthMaximizingInvariant_iff.mpr
    ⟨(isExactGrading_lineQuiverLengthInvariant n).isStepDecreasing, fun i hi ↦ ?_⟩
  let eqv := TauCeti.DoubledQuiver.OrientedQuiver.vertexEquiv (SimpleGraph.pathGraph n)
    (TauCeti.DoubledQuiver.Orientation.ofLinearOrder _)
  have hi_val : n - 1 - (eqv.symm i).val ≠ 0 := hi
  have hi_lt : (eqv.symm i).val < n := (eqv.symm i).isLt
  let k : Fin n := ⟨(eqv.symm i).val + 1, by omega⟩
  let j : TauCeti.LineQuiver n := eqv k
  have hhom : Nonempty (i ⟶ j) := by
    rw [TauCeti.LineQuiver.nonempty_hom_iff]
    change (eqv.symm i).val + 1 = (eqv.symm (eqv k)).val
    rw [Equiv.symm_apply_apply]
  obtain ⟨e⟩ := hhom
  exact ⟨j, hasTightStep_iff.mpr
    ⟨⟨e⟩, (isExactGrading_lineQuiverLengthInvariant n).step_eq e⟩⟩

/-- Uniqueness characterization on `TauCeti.LineQuiver n`: $\Phi$ is a length-maximizing invariant
on `TauCeti.LineQuiver n` if and only if $\Phi = \mathrm{lineQuiverLengthInvariant}\, n$. -/
theorem isLengthMaximizingInvariant_lineQuiver_iff (n : ℕ) {Φ : TauCeti.LineQuiver n → ℕ} :
    IsLengthMaximizingInvariant Φ ↔ Φ = lineQuiverLengthInvariant n :=
  ⟨fun hΦ ↦ hΦ.eq_of_isLengthMaximizingInvariant
      (isLengthMaximizingInvariant_lineQuiverLengthInvariant n),
    fun h ↦ h ▸ isLengthMaximizingInvariant_lineQuiverLengthInvariant n⟩

/-- Closed-form evaluation of `PaperLib.Quiver.maxPathLengthFrom` on `TauCeti.LineQuiver n`. -/
@[simp]
theorem maxPathLengthFrom_lineQuiver (n : ℕ) (i : TauCeti.LineQuiver n) :
    maxPathLengthFrom i = (lineQuiverLengthInvariant n i : ℕ∞) :=
  ((isLengthMaximizingInvariant_lineQuiverLengthInvariant n).coe_eq_maxPathLengthFrom i).symm

/-- Closed-form evaluation of `PaperLib.Quiver.maxPathLengthNat` on `TauCeti.LineQuiver n`. -/
@[simp]
theorem maxPathLengthNat_lineQuiver (n : ℕ) (i : TauCeti.LineQuiver n) :
    maxPathLengthNat i = lineQuiverLengthInvariant n i :=
  congrFun (isLengthMaximizingInvariant_lineQuiverLengthInvariant n).eq_maxPathLengthNat.symm i

/-- Positive nontrivial finite witness for `PaperLib.Quiver.IsLengthMaximizingInvariant` with an
active arrow, realized by `TauCeti.LineQuiver 2`. -/
theorem exists_nontrivial_isLengthMaximizingInvariant :
    ∃ (V : Type) (inst : Quiver.{0} V) (Φ : V → ℕ),
      Nontrivial V ∧ Finite V ∧ (∃ a b : V, Nonempty (@Quiver.Hom V inst a b)) ∧
        @IsLengthMaximizingInvariant V inst Φ := by
  let eqv := TauCeti.DoubledQuiver.OrientedQuiver.vertexEquiv (SimpleGraph.pathGraph 2)
    (TauCeti.DoubledQuiver.Orientation.ofLinearOrder _)
  have hnt : Nontrivial (TauCeti.LineQuiver 2) := ⟨⟨eqv 0, eqv 1, fun h ↦ by cases eqv.injective h⟩⟩
  have hfin : Finite (TauCeti.LineQuiver 2) := Finite.of_equiv (Fin 2) eqv
  have hhom : Nonempty (eqv 0 ⟶ eqv 1) := by
    rw [TauCeti.LineQuiver.nonempty_hom_iff]
    change (eqv.symm (eqv 0)).val + 1 = (eqv.symm (eqv 1)).val
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rfl
  exact ⟨TauCeti.LineQuiver 2, inferInstance, lineQuiverLengthInvariant 2,
    hnt, hfin, ⟨eqv 0, eqv 1, hhom⟩, isLengthMaximizingInvariant_lineQuiverLengthInvariant 2⟩

/-- Nontrivial finite witness separating `PaperLib.Quiver.IsStepDecreasing` from
`PaperLib.Quiver.IsLengthMaximizingInvariant`: on `TauCeti.LineQuiver 2` ($0 \to 1$), scaling the
unique length-maximizing invariant by $2$ yields a unit-step decreasing invariant ($\Psi(0) = 2$,
$\Psi(1) = 0$) that is not length-maximizing. -/
theorem exists_nontrivial_isStepDecreasing_not_isLengthMaximizingInvariant :
    ∃ (V : Type) (inst : Quiver.{0} V) (Ψ : V → ℕ),
      Nontrivial V ∧ Finite V ∧ @IsStepDecreasing V inst Ψ ∧
        ¬ @IsLengthMaximizingInvariant V inst Ψ := by
  let eqv := TauCeti.DoubledQuiver.OrientedQuiver.vertexEquiv (SimpleGraph.pathGraph 2)
    (TauCeti.DoubledQuiver.Orientation.ofLinearOrder _)
  have hnt : Nontrivial (TauCeti.LineQuiver 2) := ⟨⟨eqv 0, eqv 1, fun h ↦ by cases eqv.injective h⟩⟩
  have hfin : Finite (TauCeti.LineQuiver 2) := Finite.of_equiv (Fin 2) eqv
  let Ψ : TauCeti.LineQuiver 2 → ℕ := fun i ↦ 2 * lineQuiverLengthInvariant 2 i
  have hdec : IsStepDecreasing Ψ :=
    (isLengthMaximizingInvariant_lineQuiverLengthInvariant 2).isStepDecreasing.mul_left
      (by decide : 0 < 2)
  have hnot : ¬ IsLengthMaximizingInvariant Ψ := fun hΨ ↦ by
    have heq := congrFun (hΨ.eq_of_isLengthMaximizingInvariant
      (isLengthMaximizingInvariant_lineQuiverLengthInvariant 2)) (eqv 0)
    have hv0 : lineQuiverLengthInvariant 2 (eqv 0) = 1 := by
      rw [lineQuiverLengthInvariant_def]
      change 2 - 1 - (eqv.symm (eqv 0)).val = 1
      rw [Equiv.symm_apply_apply]
      rfl
    change 2 * lineQuiverLengthInvariant 2 (eqv 0) = lineQuiverLengthInvariant 2 (eqv 0) at heq
    rw [hv0] at heq
    omega
  exact ⟨TauCeti.LineQuiver 2, inferInstance, Ψ, hnt, hfin, hdec, hnot⟩

/-- Infinite upward ray quiver $n \to n + 1$ on $\mathbb{N}$. -/
private structure RayQuiver where
  val : ℕ

private instance instQuiverRayQuiver : Quiver.{0} RayQuiver where
  Hom a b := PLift (a.val + 1 = b.val)

private instance instInfiniteRayQuiver : Infinite RayQuiver :=
  Infinite.of_injective (fun n : ℕ ↦ (⟨n⟩ : RayQuiver)) fun a b h ↦ by cases h; rfl

private lemma rayQuiver_val_add_length {a b : RayQuiver} (p : Path a b) :
    a.val + p.length = b.val := by
  induction p with
  | nil => simp
  | @cons c d q e ih =>
    have he : c.val + 1 = d.val := e.down
    rw [Path.length_cons]
    omega

private lemma rayQuiver_exists_path (a : RayQuiver) (n : ℕ) :
    ∃ (b : RayQuiver) (p : Path a b), p.length = n := by
  induction n with
  | zero => exact ⟨a, Path.nil, Path.length_nil⟩
  | succ k ih =>
    obtain ⟨b, p, hp⟩ := ih
    exact ⟨⟨b.val + 1⟩, p.cons ⟨rfl⟩, by rw [Path.length_cons, hp]⟩

/-- Sharpness of vertex-finiteness: the infinite upward ray quiver $n \to n + 1$ on $\mathbb{N}$ is
directed-acyclic and finitely out-branching, yet satisfies `maxPathLengthFrom a = ⊤` at every
vertex and admits no unit-step decreasing invariant. -/
theorem exists_infinite_isAcyclic_not_exists_isStepDecreasing :
    ∃ (V : Type) (inst : Quiver.{0} V),
      Infinite V ∧ @TauCeti.Quiver.IsAcyclic V inst ∧
        (∀ a : V, Finite (Σ b : V, @Quiver.Hom V inst a b)) ∧
        (∀ a : V, @maxPathLengthFrom V inst a = ⊤) ∧
        ¬ ∃ Ψ : V → ℕ, @IsStepDecreasing V inst Ψ := by
  have hacyc : TauCeti.Quiver.IsAcyclic RayQuiver :=
    TauCeti.Quiver.isAcyclic_iff_forall_length_eq_zero.mpr fun a p ↦ by
      have hp := rayQuiver_val_add_length (a := a) p
      omega
  have hsub : ∀ a : RayQuiver, Subsingleton (Σ b : RayQuiver, a ⟶ b) := fun a ↦
    ⟨by
      rintro ⟨⟨b₁⟩, ⟨hb₁⟩⟩ ⟨⟨b₂⟩, ⟨hb₂⟩⟩
      change a.val + 1 = b₁ at hb₁
      change a.val + 1 = b₂ at hb₂
      subst hb₁
      subst hb₂
      rfl⟩
  have hfin : ∀ a : RayQuiver, Finite (Σ b : RayQuiver, a ⟶ b) := fun a ↦
    @Finite.of_subsingleton (Σ b : RayQuiver, a ⟶ b) (hsub a)
  have htop : ∀ a : RayQuiver, maxPathLengthFrom a = ⊤ := fun a ↦
    maxPathLengthFrom_eq_top_iff.mpr (rayQuiver_exists_path a)
  have hno : ¬ ∃ Ψ : RayQuiver → ℕ, IsStepDecreasing Ψ := fun hΨ ↦
    exists_isStepDecreasing_iff.mp hΨ ⟨0⟩ (htop ⟨0⟩)
  exact ⟨RayQuiver, inferInstance, inferInstance, hacyc, hfin, htop, hno⟩

/-- Transition predicate for the infinitely branching fan of finite chains of unbounded length. -/
private def FanStep : Option (Σ k : ℕ, Fin (k + 1)) → Option (Σ k : ℕ, Fin (k + 1)) → Prop
  | none, some ⟨k, i⟩ => i = Fin.last k
  | some ⟨k₁, i⟩, some ⟨k₂, j⟩ => k₁ = k₂ ∧ j.val + 1 = i.val
  | _, none => False

/-- Infinite fan quiver with a root emitting arrows to the top of finite chains of every positive
length. -/
private structure FanQuiver where
  val : Option (Σ k : ℕ, Fin (k + 1))

private instance instQuiverFanQuiver : Quiver.{0} FanQuiver where
  Hom a b := PLift (FanStep a.val b.val)

private instance instInfiniteFanQuiver : Infinite FanQuiver :=
  Infinite.of_injective (fun k : ℕ ↦ (⟨some ⟨k, 0⟩⟩ : FanQuiver)) fun a b h ↦ by
    cases h
    rfl

private lemma acc_fanQuiver_some (k : ℕ) :
    ∀ n : ℕ, ∀ i : Fin (k + 1), i.val = n →
      Acc (fun b a : FanQuiver ↦ Nonempty (a ⟶ b)) ⟨some ⟨k, i⟩⟩ := by
  intro n
  induction n with
  | zero =>
    intro i hi
    apply Acc.intro
    rintro ⟨yval⟩ ⟨e⟩
    have hy := e.down
    cases yval with
    | none => cases hy
    | some p =>
      rcases p with ⟨k₂, j⟩
      have hk : k = k₂ := hy.1
      have hj : j.val + 1 = i.val := hy.2
      subst hk
      omega
  | succ m ih =>
    intro i hi
    apply Acc.intro
    rintro ⟨yval⟩ ⟨e⟩
    have hy := e.down
    cases yval with
    | none => cases hy
    | some p =>
      rcases p with ⟨k₂, j⟩
      have hk : k = k₂ := hy.1
      have hj : j.val + 1 = i.val := hy.2
      subst hk
      exact ih j (by omega)

private lemma wellFounded_fanQuiver :
    WellFounded (fun b a : FanQuiver ↦ Nonempty (a ⟶ b)) := by
  refine ⟨fun x ↦ ?_⟩
  rcases x with ⟨xval⟩
  cases xval with
  | none =>
    apply Acc.intro
    rintro ⟨yval⟩ ⟨e⟩
    have hy := e.down
    cases yval with
    | none => cases hy
    | some p =>
      rcases p with ⟨k, i⟩
      have hi : i = Fin.last k := hy
      exact hi ▸ acc_fanQuiver_some k (Fin.last k).val (Fin.last k) rfl
  | some p =>
    rcases p with ⟨k, i⟩
    exact acc_fanQuiver_some k i.val i rfl

private lemma fanQuiver_chain_path (k : ℕ) :
    ∀ m : ℕ, (hm : m < k + 1) →
      ∃ p : Path (⟨some ⟨k, ⟨m, hm⟩⟩⟩ : FanQuiver) ⟨some ⟨k, 0⟩⟩, p.length = m := by
  intro m
  induction m with
  | zero =>
    intro hm
    exact ⟨Path.nil, Path.length_nil⟩
  | succ r ih =>
    intro hm
    obtain ⟨q, hq⟩ := ih (Nat.lt_of_succ_lt hm)
    let e : (⟨some ⟨k, ⟨r + 1, hm⟩⟩⟩ : FanQuiver) ⟶ ⟨some ⟨k, ⟨r, Nat.lt_of_succ_lt hm⟩⟩⟩ :=
      ⟨⟨rfl, rfl⟩⟩
    refine ⟨e.toPath.comp q, ?_⟩
    rw [Path.length_comp, Path.length_toPath, hq]
    omega

/-- Sharpness of finite out-branching in König's criterion: the infinite fan quiver is
directed-acyclic and has a well-founded reverse step relation `(b, a) ↦ Nonempty (a ⟶ b)`, yet has
`maxPathLengthFrom root = ⊤` and admits no unit-step decreasing invariant. -/
theorem exists_infinite_wellFounded_isAcyclic_not_exists_isStepDecreasing :
    ∃ (V : Type) (inst : Quiver.{0} V),
      Infinite V ∧ @TauCeti.Quiver.IsAcyclic V inst ∧
        WellFounded (fun b a : V ↦ Nonempty (@Quiver.Hom V inst a b)) ∧
        (∃ a : V, @maxPathLengthFrom V inst a = ⊤) ∧
        ¬ ∃ Ψ : V → ℕ, @IsStepDecreasing V inst Ψ := by
  have hwf := wellFounded_fanQuiver
  have hacyc : TauCeti.Quiver.IsAcyclic FanQuiver := isAcyclic_of_wellFounded_hom hwf
  have htop : maxPathLengthFrom (⟨none⟩ : FanQuiver) = ⊤ := by
    rw [maxPathLengthFrom_eq_top_iff]
    intro n
    cases n with
    | zero => exact ⟨⟨none⟩, Path.nil, Path.length_nil⟩
    | succ k =>
      obtain ⟨q, hq⟩ := fanQuiver_chain_path k k (Nat.lt_succ_self k)
      let e0 : (⟨none⟩ : FanQuiver) ⟶ ⟨some ⟨k, Fin.last k⟩⟩ := ⟨rfl⟩
      refine ⟨⟨some ⟨k, 0⟩⟩, e0.toPath.comp q, ?_⟩
      rw [Path.length_comp, Path.length_toPath, hq]
      omega
  have hno : ¬ ∃ Ψ : FanQuiver → ℕ, IsStepDecreasing Ψ := fun hΨ ↦
    exists_isStepDecreasing_iff.mp hΨ ⟨none⟩ htop
  exact ⟨FanQuiver, inferInstance, inferInstance, hacyc, hwf, ⟨⟨none⟩, htop⟩, hno⟩

end LineQuiverAndCounterexamples

end PaperLib.Quiver
