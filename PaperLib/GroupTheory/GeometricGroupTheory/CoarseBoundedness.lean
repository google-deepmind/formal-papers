module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Connected.Basic

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.Group
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Rosendal Coarse Boundedness in Topological Groups

This module develops Rosendal's framework of coarse boundedness in groups equipped with a topology
(`namespace Group`), providing the topological foundation for extending word-metric generation
bounds and the Milnor--Schwarz lemma beyond locally compact groups:

1. **Continuous left-invariant pseudometrics and coarse boundedness**: continuous left-invariant
   pseudometrics (`Group.IsContLeftInvPseudoMetric`), coarse boundedness of subsets
   (`Group.IsCoarselyBounded`), local coarse boundedness (`Group.IsLocallyCoarselyBounded`),
   neighborhood word-boundedness (`Group.IsCoarselyBoundedNhds`), and open-subgroup neighborhood
   bases at the identity (`Group.HasOpenSubgroupNhdsBasis`), with projection, hereditary,
   algebraic-closure, discrete-topology, and preconnected-obstruction properties.
2. **Word-power generation bounds and the Rosendal--Birkhoff--Kakutani characterization**:
   implication from neighborhood word-boundedness to coarse boundedness, finite and compact
   sufficiency criteria (`Set.Finite.isCoarselyBoundedNhds`, `IsCompact.isCoarselyBoundedNhds`),
   word-power inclusions into $(B \cup B^{-1} \cup \{1\})^n$ from identity-neighborhood powers or
   open subgroups via coset-graph shortest-walk pseudometrics, and equivalence of coarse
   boundedness with neighborhood word-boundedness on separable topological groups and separable
   groups with continuous multiplication and an open-subgroup neighborhood basis.
3. **Domain-authentic `[Nontrivial]` witnesses**: concrete and existential positive and negative
   witnesses across discrete `Multiplicative ℤ`, `ℕ → Multiplicative ℤ`, and `Multiplicative ℝ`.

## Main declarations

* `Group.IsContLeftInvPseudoMetric`, `Group.isContLeftInvPseudoMetric_def`,
  `Group.isContLeftInvPseudoMetric_iff`, `Group.IsContLeftInvPseudoMetric.self_eq_zero`,
  `Group.IsContLeftInvPseudoMetric.comm`, `Group.IsContLeftInvPseudoMetric.triangle`,
  `Group.IsContLeftInvPseudoMetric.mul_left`, `Group.IsContLeftInvPseudoMetric.ball_mem_nhds`,
  `Group.IsContLeftInvPseudoMetric.nonneg`, `Group.IsContLeftInvPseudoMetric.one_inv`,
  `Group.IsContLeftInvPseudoMetric.one_mul_le`, `Group.isContLeftInvPseudoMetric_zero`.
* `Group.IsCoarselyBounded`, `Group.isCoarselyBounded_def`, `Group.isCoarselyBounded_iff`,
  `Group.IsCoarselyBounded.mono`, `Group.IsCoarselyBounded.empty`,
  `Group.IsCoarselyBounded.singleton`, `Group.IsCoarselyBounded.union`,
  `Group.IsCoarselyBounded.inv`, `Group.IsCoarselyBounded.mul`.
* `Group.IsLocallyCoarselyBounded`, `Group.isLocallyCoarselyBounded_iff`,
  `Group.instIsLocallyCoarselyBoundedOfDiscreteTopology`.
* `Group.IsCoarselyBoundedNhds`, `Group.isCoarselyBoundedNhds_def`,
  `Group.isCoarselyBoundedNhds_iff`, `Group.IsCoarselyBoundedNhds.mono`.
* `Group.HasOpenSubgroupNhdsBasis`, `Group.hasOpenSubgroupNhdsBasis_def`,
  `Group.hasOpenSubgroupNhdsBasis_iff`, `Group.hasOpenSubgroupNhdsBasis_of_discreteTopology`,
  `Group.not_hasOpenSubgroupNhdsBasis_of_preconnectedSpace`.
* `Group.IsCoarselyBoundedNhds.isCoarselyBounded`, `Set.Finite.isCoarselyBoundedNhds`,
  `Set.Finite.isCoarselyBounded`, `IsCompact.isCoarselyBoundedNhds`, `IsCompact.isCoarselyBounded`,
  `Group.IsCoarselyBoundedNhds.exists_subset_symmUnit_pow`,
  `Group.IsCoarselyBounded.exists_subset_symmUnit_pow_of_openSubgroup`,
  `Group.IsCoarselyBounded.isCoarselyBoundedNhds`,
  `Group.isCoarselyBounded_iff_isCoarselyBoundedNhds`,
  `Group.isCoarselyBounded_iff_isCoarselyBoundedNhds_of_hasOpenSubgroupNhdsBasis`.
* `Group.isContLeftInvPseudoMetric_abs_sub_multiplicative_int`,
  `Group.not_isContLeftInvPseudoMetric_const_one`,
  `Group.not_isCoarselyBounded_univ_multiplicative_int`,
  `Group.not_isCoarselyBoundedNhds_univ_multiplicative_int`,
  `Group.not_isLocallyCoarselyBounded_pi_multiplicative_int`,
  `Group.exists_nontrivial_isContLeftInvPseudoMetric`,
  `Group.exists_nontrivial_not_isContLeftInvPseudoMetric`,
  `Group.exists_nontrivial_isCoarselyBounded`, `Group.exists_nontrivial_not_isCoarselyBounded`,
  `Group.exists_nontrivial_isCoarselyBoundedNhds`,
  `Group.exists_nontrivial_not_isCoarselyBoundedNhds`,
  `Group.exists_nontrivial_isLocallyCoarselyBounded`,
  `Group.exists_nontrivial_not_isLocallyCoarselyBounded`,
  `Group.exists_nontrivial_hasOpenSubgroupNhdsBasis`,
  `Group.exists_nontrivial_not_hasOpenSubgroupNhdsBasis`.
-/

@[expose] public section

open Set
open scoped NNReal Pointwise

namespace Group

section PureGroupHelpers

variable {G : Type*} [Group G]

private lemma symmUnit_inv_eq (B : Set G) : (B ∪ B⁻¹ ∪ {1})⁻¹ = B ∪ B⁻¹ ∪ {1} := by
  ext x; simp only [mem_inv, mem_union, mem_singleton_iff, inv_inv, inv_eq_one]; tauto

private lemma symmUnit_pow_inv_eq (B : Set G) :
    ∀ k : ℕ, ((B ∪ B⁻¹ ∪ {1}) ^ k)⁻¹ = (B ∪ B⁻¹ ∪ {1}) ^ k
  | 0 => by simp
  | k + 1 => by
    nth_rw 1 [pow_succ]
    rw [mul_inv_rev, symmUnit_inv_eq, symmUnit_pow_inv_eq B k, ← pow_succ']

private lemma exists_mem_symmUnit_pow_of_closure_eq_top {B : Set G}
    (hgenB : Subgroup.closure B = ⊤) (g : G) : ∃ k : ℕ, g ∈ (B ∪ B⁻¹ ∪ {1}) ^ k := by
  let S : Set G := B ∪ B⁻¹ ∪ {1}
  let L : Subgroup G :=
    { carrier := ⋃ k : ℕ, S ^ k
      one_mem' := mem_iUnion.mpr ⟨0, by simp⟩
      mul_mem' := fun hx hy ↦ by
        obtain ⟨k₁, hk₁⟩ := mem_iUnion.mp hx; obtain ⟨k₂, hk₂⟩ := mem_iUnion.mp hy
        exact mem_iUnion.mpr ⟨k₁ + k₂, by rw [pow_add]; exact mul_mem_mul hk₁ hk₂⟩
      inv_mem' := fun hx ↦ by
        obtain ⟨k, hk⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨k, by rw [← symmUnit_pow_inv_eq B k]; exact inv_mem_inv.mpr hk⟩ }
  have hBL : B ⊆ (L : Set G) := fun b hb ↦
    mem_iUnion.mpr ⟨1, by rw [pow_one]; exact Or.inl (Or.inl hb)⟩
  have htop : (⊤ : Subgroup G) ≤ L := hgenB ▸ (Subgroup.closure_le L).mpr hBL
  exact mem_iUnion.mp (htop (Subgroup.mem_top g))

private def cosetSymmGraph (H : Subgroup G) (B : Set G) : SimpleGraph (G ⧸ H) where
  Adj q₁ q₂ :=
    q₁ ≠ q₂ ∧ ∃ x y : G, QuotientGroup.mk x = q₁ ∧ QuotientGroup.mk y = q₂ ∧
      x⁻¹ * y ∈ B ∪ B⁻¹ ∪ {1}
  symm := ⟨by
    rintro q₁ q₂ ⟨hne, x, y, rfl, rfl, hxy⟩
    refine ⟨hne.symm, y, x, rfl, rfl, ?_⟩
    rw [← symmUnit_inv_eq B, mem_inv, mul_inv_rev, inv_inv]; exact hxy⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private def cosetSymmGraphLeftIso (H : Subgroup G) (B : Set G) (g : G) :
    cosetSymmGraph H B ≃g cosetSymmGraph H B where
  toEquiv := MulAction.toPerm g
  map_rel_iff' := by
    intro q₁ q₂
    change (g • q₁ ≠ g • q₂ ∧ _) ↔ _
    rw [(MulAction.injective g).ne_iff]
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨x, y, hx, hy, hxy⟩
      rw [MulAction.toPerm_apply] at hx hy
      refine ⟨g⁻¹ * x, g⁻¹ * y, ?_, ?_, by rwa [show (g⁻¹ * x)⁻¹ * (g⁻¹ * y) = x⁻¹ * y by group]⟩
      · change g⁻¹ • QuotientGroup.mk x = q₁; exact inv_smul_eq_iff.mpr hx
      · change g⁻¹ • QuotientGroup.mk y = q₂; exact inv_smul_eq_iff.mpr hy
    · rintro ⟨x, y, rfl, rfl, hxy⟩
      exact ⟨g * x, g * y, rfl, rfl, by rwa [show (g * x)⁻¹ * (g * y) = x⁻¹ * y by group]⟩

private lemma cosetSymmGraph_connected {H : Subgroup G} {B : Set G}
    (hgenB : Subgroup.closure B = ⊤) : (cosetSymmGraph H B).Connected := by
  have hreach : ∀ {k : ℕ} {g : G}, g ∈ (B ∪ B⁻¹ ∪ {1}) ^ k →
      (cosetSymmGraph H B).Reachable (QuotientGroup.mk 1) (QuotientGroup.mk g) := by
    intro k; induction k with
    | zero => intro g hg; rw [pow_zero, mem_one] at hg; rw [hg]
    | succ k ih =>
      intro g hg; rw [pow_succ] at hg; rcases mem_mul.mp hg with ⟨x, hx, s, hs, rfl⟩
      refine (ih hx).trans ?_
      by_cases heq : QuotientGroup.mk (s := H) x = QuotientGroup.mk (x * s)
      · rw [heq]
      · exact SimpleGraph.Adj.reachable ⟨heq, x, x * s, rfl, rfl, by simpa using hs⟩
  refine ⟨fun q₁ q₂ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q₁
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q₂
  obtain ⟨kx, hkx⟩ := exists_mem_symmUnit_pow_of_closure_eq_top hgenB x
  obtain ⟨ky, hky⟩ := exists_mem_symmUnit_pow_of_closure_eq_top hgenB y
  exact (hreach hkx).symm.trans (hreach hky)

private def palinMul (A B : Set G) : Set G := A * B * A * B * A

private lemma one_mem_palinMul {A B : Set G} (hA : (1 : G) ∈ A) (hB : (1 : G) ∈ B) :
    (1 : G) ∈ palinMul A B :=
  mem_mul.mpr ⟨1, mem_mul.mpr ⟨1, mem_mul.mpr ⟨1,
    mem_mul.mpr ⟨1, hA, 1, hB, mul_one 1⟩, 1, hA, mul_one 1⟩, 1, hB, mul_one 1⟩, 1, hA, mul_one 1⟩

private lemma inv_palinMul {A B : Set G} (hA : A⁻¹ = A) (hB : B⁻¹ = B) :
    (palinMul A B)⁻¹ = palinMul A B := by simp only [palinMul, mul_inv_rev, hA, hB, mul_assoc]

private lemma cube_subset_palinMul {A B : Set G} (hB : (1 : G) ∈ B) :
    A * A * A ⊆ palinMul A B := by
  intro z hz
  rcases mem_mul.mp hz with ⟨xy, hxy, c, hc, rfl⟩
  rcases mem_mul.mp hxy with ⟨a, ha, b, hb, rfl⟩
  rw [palinMul, show a * b * c = a * 1 * b * 1 * c by group]
  exact mem_mul.mpr ⟨_, mem_mul.mpr ⟨_, mem_mul.mpr ⟨_,
    mem_mul.mpr ⟨a, ha, 1, hB, rfl⟩, b, hb, rfl⟩, 1, hB, rfl⟩, c, hc, rfl⟩

end PureGroupHelpers

section Definitions

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- A function $d : G \to G \to \mathbb{R}$ on a group $G$ equipped with a topology is a continuous
left-invariant pseudometric if $d(x, x) = 0$, $d(x, y) = d(y, x)$, $d(x, z) \le d(x, y) + d(y, z)$,
$d(g x, g y) = d(x, y)$ for all $g, x, y \in G$, and $\{ y \in G \mid d(1, y) < \varepsilon \}$ is a
neighborhood of $1$ for every $\varepsilon > 0$. -/
def IsContLeftInvPseudoMetric (d : G → G → ℝ) : Prop :=
  (∀ x, d x x = 0) ∧ (∀ x y, d x y = d y x) ∧ (∀ x y z, d x z ≤ d x y + d y z) ∧
    (∀ g x y, d (g * x) (g * y) = d x y) ∧ ∀ ε : ℝ, 0 < ε → {y : G | d 1 y < ε} ∈ nhds (1 : G)

/-- Equational unfolding of `Group.IsContLeftInvPseudoMetric`. -/
theorem isContLeftInvPseudoMetric_def (d : G → G → ℝ) :
    IsContLeftInvPseudoMetric d =
      ((∀ x, d x x = 0) ∧ (∀ x y, d x y = d y x) ∧ (∀ x y z, d x z ≤ d x y + d y z) ∧
        (∀ g x y, d (g * x) (g * y) = d x y) ∧
          ∀ ε : ℝ, 0 < ε → {y : G | d 1 y < ε} ∈ nhds (1 : G)) := rfl

/-- Logical characterization of `Group.IsContLeftInvPseudoMetric`. -/
@[grind =]
theorem isContLeftInvPseudoMetric_iff {d : G → G → ℝ} :
    IsContLeftInvPseudoMetric d ↔
      (∀ x, d x x = 0) ∧ (∀ x y, d x y = d y x) ∧ (∀ x y z, d x z ≤ d x y + d y z) ∧
        (∀ g x y, d (g * x) (g * y) = d x y) ∧
          ∀ ε : ℝ, 0 < ε → {y : G | d 1 y < ε} ∈ nhds (1 : G) := Iff.rfl

/-- Every continuous left-invariant pseudometric vanishes on the diagonal. -/
theorem IsContLeftInvPseudoMetric.self_eq_zero {d : G → G → ℝ} (hd : IsContLeftInvPseudoMetric d)
    (x : G) : d x x = 0 := hd.1 x

/-- Every continuous left-invariant pseudometric is symmetric. -/
theorem IsContLeftInvPseudoMetric.comm {d : G → G → ℝ} (hd : IsContLeftInvPseudoMetric d)
    (x y : G) : d x y = d y x := hd.2.1 x y

/-- Every continuous left-invariant pseudometric satisfies the triangle inequality. -/
theorem IsContLeftInvPseudoMetric.triangle {d : G → G → ℝ} (hd : IsContLeftInvPseudoMetric d)
    (x y z : G) : d x z ≤ d x y + d y z := hd.2.2.1 x y z

/-- Every continuous left-invariant pseudometric is invariant under left group multiplication. -/
theorem IsContLeftInvPseudoMetric.mul_left {d : G → G → ℝ} (hd : IsContLeftInvPseudoMetric d)
    (g x y : G) : d (g * x) (g * y) = d x y := hd.2.2.2.1 g x y

/-- Open balls centered at $1$ of positive radius in a continuous left-invariant pseudometric are
identity neighborhoods. -/
theorem IsContLeftInvPseudoMetric.ball_mem_nhds {d : G → G → ℝ}
    (hd : IsContLeftInvPseudoMetric d) {ε : ℝ} (hε : 0 < ε) :
    {y : G | d 1 y < ε} ∈ nhds (1 : G) := hd.2.2.2.2 ε hε

/-- Every continuous left-invariant pseudometric takes nonnegative values. -/
theorem IsContLeftInvPseudoMetric.nonneg {d : G → G → ℝ} (hd : IsContLeftInvPseudoMetric d)
    (x y : G) : 0 ≤ d x y := by
  have htri : d x x ≤ d x y + d y x := hd.triangle x y x
  rw [hd.self_eq_zero x, hd.comm y x] at htri; linarith

/-- Distance from $1$ in a continuous left-invariant pseudometric is inversion-invariant. -/
theorem IsContLeftInvPseudoMetric.one_inv {d : G → G → ℝ} (hd : IsContLeftInvPseudoMetric d)
    (x : G) : d 1 x⁻¹ = d 1 x := by
  rw [← hd.mul_left x 1 x⁻¹, mul_one, mul_inv_cancel, hd.comm x 1]

/-- Subadditivity of $x \mapsto d(1, x)$ under group multiplication for any continuous
left-invariant pseudometric. -/
theorem IsContLeftInvPseudoMetric.one_mul_le {d : G → G → ℝ}
    (hd : IsContLeftInvPseudoMetric d) (x y : G) : d 1 (x * y) ≤ d 1 x + d 1 y := by
  have hmul := hd.mul_left x 1 y; rw [mul_one] at hmul; linarith [hd.triangle 1 x (x * y)]

/-- The zero function is a continuous left-invariant pseudometric on any group with a topology. -/
theorem isContLeftInvPseudoMetric_zero : IsContLeftInvPseudoMetric (fun _ _ : G ↦ (0 : ℝ)) :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ by norm_num, fun _ _ _ ↦ rfl,
    fun _ hε ↦ Filter.univ_mem' fun _ ↦ hε⟩

/-- A subset $A \subseteq G$ of a group with a topology is coarsely bounded in the sense of Rosendal
if $d(1, \cdot)$ is bounded above on $A$ for every continuous left-invariant pseudometric $d$ on
$G$. -/
def IsCoarselyBounded (A : Set G) : Prop :=
  ∀ d : G → G → ℝ, IsContLeftInvPseudoMetric d → ∃ M : ℝ, ∀ a ∈ A, d 1 a ≤ M

/-- Equational unfolding of `Group.IsCoarselyBounded`. -/
theorem isCoarselyBounded_def (A : Set G) :
    IsCoarselyBounded A =
      ∀ d : G → G → ℝ, IsContLeftInvPseudoMetric d → ∃ M : ℝ, ∀ a ∈ A, d 1 a ≤ M := rfl

/-- Logical characterization of `Group.IsCoarselyBounded`. -/
@[grind =]
theorem isCoarselyBounded_iff {A : Set G} :
    IsCoarselyBounded A ↔
      ∀ d : G → G → ℝ, IsContLeftInvPseudoMetric d → ∃ M : ℝ, ∀ a ∈ A, d 1 a ≤ M := Iff.rfl

/-- Coarse boundedness is hereditary under taking subsets. -/
theorem IsCoarselyBounded.mono {A B : Set G} (hA : IsCoarselyBounded A) (hBA : B ⊆ A) :
    IsCoarselyBounded B :=
  fun d hd ↦ let ⟨M, hM⟩ := hA d hd; ⟨M, fun b hb ↦ hM b (hBA hb)⟩

/-- The empty subset of $G$ is coarsely bounded. -/
@[simp]
theorem IsCoarselyBounded.empty : IsCoarselyBounded (∅ : Set G) :=
  fun _ _ ↦ ⟨0, fun _ ha ↦ False.elim ha⟩

/-- Every singleton subset $\{g\} \subseteq G$ is coarsely bounded. -/
@[simp]
theorem IsCoarselyBounded.singleton (g : G) : IsCoarselyBounded ({g} : Set G) :=
  fun d _ ↦ ⟨d 1 g, fun _ ha ↦ by rw [mem_singleton_iff.mp ha]⟩

/-- The union of two coarsely bounded subsets of $G$ is coarsely bounded. -/
theorem IsCoarselyBounded.union {A B : Set G} (hA : IsCoarselyBounded A)
    (hB : IsCoarselyBounded B) : IsCoarselyBounded (A ∪ B) := fun d hd ↦
  let ⟨M₁, hM₁⟩ := hA d hd; let ⟨M₂, hM₂⟩ := hB d hd
  ⟨max M₁ M₂, fun x hx ↦ hx.elim (fun h ↦ (hM₁ x h).trans (le_max_left _ _))
    (fun h ↦ (hM₂ x h).trans (le_max_right _ _))⟩

/-- Coarse boundedness is preserved under pointwise inversion. -/
theorem IsCoarselyBounded.inv {A : Set G} (hA : IsCoarselyBounded A) : IsCoarselyBounded A⁻¹ :=
  fun d hd ↦ let ⟨M, hM⟩ := hA d hd
  ⟨M, fun a ha ↦ by rw [← inv_inv a, hd.one_inv]; exact hM a⁻¹ (mem_inv.mp ha)⟩

/-- The pointwise product of two coarsely bounded subsets of $G$ is coarsely bounded. -/
theorem IsCoarselyBounded.mul {A B : Set G} (hA : IsCoarselyBounded A)
    (hB : IsCoarselyBounded B) : IsCoarselyBounded (A * B) := by
  intro d hd; obtain ⟨M₁, hM₁⟩ := hA d hd; obtain ⟨M₂, hM₂⟩ := hB d hd
  refine ⟨M₁ + M₂, fun z hz ↦ ?_⟩; rcases mem_mul.mp hz with ⟨a, ha, b, hb, rfl⟩
  exact (hd.one_mul_le a b).trans (add_le_add (hM₁ a ha) (hM₂ b hb))

variable (G) in
/-- A group $G$ equipped with a topology is locally coarsely bounded if the identity $1 \in G$
admits a coarsely bounded neighborhood. -/
class IsLocallyCoarselyBounded : Prop where
  /-- Existence of a coarsely bounded neighborhood of $1$ in $G$. -/
  exists_coarselyBounded_mem_nhds : ∃ A ∈ nhds (1 : G), IsCoarselyBounded A

/-- Logical characterization of `Group.IsLocallyCoarselyBounded`. -/
@[grind =]
theorem isLocallyCoarselyBounded_iff :
    IsLocallyCoarselyBounded G ↔ ∃ A ∈ nhds (1 : G), IsCoarselyBounded A :=
  ⟨fun h ↦ h.exists_coarselyBounded_mem_nhds, fun h ↦ ⟨h⟩⟩

/-- Every group equipped with the discrete topology is locally coarsely bounded, witnessed by the
singleton identity neighborhood $\{1\}$. -/
instance instIsLocallyCoarselyBoundedOfDiscreteTopology [DiscreteTopology G] :
    IsLocallyCoarselyBounded G :=
  ⟨⟨{1}, by rw [nhds_discrete]; exact Filter.mem_pure.mpr rfl, IsCoarselyBounded.singleton 1⟩⟩

/-- A subset $A \subseteq G$ is neighborhood word-bounded if for every identity neighborhood
$V \in \mathcal{N}(1)$ there exist a finite subset $F \subseteq G$ and $k \in \mathbb{N}$ such that
$A \subseteq (F \cdot V)^k$. -/
def IsCoarselyBoundedNhds (A : Set G) : Prop :=
  ∀ V ∈ nhds (1 : G), ∃ (F : Finset G) (k : ℕ), A ⊆ ((F : Set G) * V) ^ k

/-- Equational unfolding of `Group.IsCoarselyBoundedNhds`. -/
theorem isCoarselyBoundedNhds_def (A : Set G) :
    IsCoarselyBoundedNhds A =
      ∀ V ∈ nhds (1 : G), ∃ (F : Finset G) (k : ℕ), A ⊆ ((F : Set G) * V) ^ k := rfl

/-- Logical characterization of `Group.IsCoarselyBoundedNhds`. -/
@[grind =]
theorem isCoarselyBoundedNhds_iff {A : Set G} :
    IsCoarselyBoundedNhds A ↔
      ∀ V ∈ nhds (1 : G), ∃ (F : Finset G) (k : ℕ), A ⊆ ((F : Set G) * V) ^ k := Iff.rfl

/-- Neighborhood word-boundedness is hereditary under taking subsets. -/
theorem IsCoarselyBoundedNhds.mono {A B : Set G} (hA : IsCoarselyBoundedNhds A) (hBA : B ⊆ A) :
    IsCoarselyBoundedNhds B :=
  fun V hV ↦ let ⟨F, k, hAF⟩ := hA V hV; ⟨F, k, hBA.trans hAF⟩

variable (G) in
/-- A group $G$ equipped with a topology has an open-subgroup neighborhood basis at $1$ if every
identity neighborhood $V \in \mathcal{N}(1)$ contains an open subgroup $H \le G$. -/
def HasOpenSubgroupNhdsBasis : Prop :=
  ∀ V ∈ nhds (1 : G), ∃ H : Subgroup G, IsOpen (H : Set G) ∧ (H : Set G) ⊆ V

variable (G) in
/-- Equational unfolding of `Group.HasOpenSubgroupNhdsBasis`. -/
theorem hasOpenSubgroupNhdsBasis_def :
    HasOpenSubgroupNhdsBasis G =
      ∀ V ∈ nhds (1 : G), ∃ H : Subgroup G, IsOpen (H : Set G) ∧ (H : Set G) ⊆ V := rfl

/-- Logical characterization of `Group.HasOpenSubgroupNhdsBasis`. -/
@[grind =]
theorem hasOpenSubgroupNhdsBasis_iff :
    HasOpenSubgroupNhdsBasis G ↔
      ∀ V ∈ nhds (1 : G), ∃ H : Subgroup G, IsOpen (H : Set G) ∧ (H : Set G) ⊆ V := Iff.rfl

/-- Every group equipped with the discrete topology has an open-subgroup neighborhood basis at $1$,
witnessed by the trivial subgroup $\bot$. -/
theorem hasOpenSubgroupNhdsBasis_of_discreteTopology [DiscreteTopology G] :
    HasOpenSubgroupNhdsBasis G := fun V hV ↦
  ⟨⊥, isOpen_discrete _, fun x hx ↦ by
    rw [Subgroup.coe_bot, mem_singleton_iff] at hx; exact hx ▸ mem_of_mem_nhds hV⟩

/-- No nontrivial preconnected $T_1$ group with continuous multiplication admits an open-subgroup
neighborhood basis at $1$. -/
theorem not_hasOpenSubgroupNhdsBasis_of_preconnectedSpace [ContinuousMul G]
    [PreconnectedSpace G] [T1Space G] [Nontrivial G] : ¬ HasOpenSubgroupNhdsBasis G := by
  intro hbasis
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have hnhds : ({g}ᶜ : Set G) ∈ nhds (1 : G) :=
    isOpen_compl_singleton.mem_nhds (mem_compl_singleton_iff.mpr hg.symm)
  obtain ⟨H, hH_open, hH_sub⟩ := hbasis {g}ᶜ hnhds
  have hH_compl_open : IsOpen ((H : Set G)ᶜ) := by
    have hcov : ((H : Set G)ᶜ) = ⋃ (x : G) (_ : x ∉ H), (fun y : G ↦ x⁻¹ * y) ⁻¹' (H : Set G) := by
      ext z; simp only [mem_compl_iff, SetLike.mem_coe, mem_iUnion, mem_preimage]
      refine ⟨fun hz ↦ ⟨z, hz, by simp [H.one_mem]⟩, ?_⟩
      rintro ⟨x, hx, hxz⟩ hz
      have hx_mem : z * (x⁻¹ * z)⁻¹ ∈ H := H.mul_mem hz (H.inv_mem hxz)
      rw [show z * (x⁻¹ * z)⁻¹ = x by group] at hx_mem; exact hx hx_mem
    rw [hcov]
    exact isOpen_iUnion fun x ↦ isOpen_iUnion fun _ ↦ hH_open.preimage (continuous_const_mul x⁻¹)
  have hH_univ : (H : Set G) = Set.univ :=
    IsClopen.eq_univ ⟨isOpen_compl_iff.mp hH_compl_open, hH_open⟩ ⟨1, H.one_mem⟩
  exact hH_sub (hH_univ ▸ mem_univ g) rfl

end Definitions

section WordPowerAndBirkhoffKakutani

variable {G : Type*} [Group G] [TopologicalSpace G]

private lemma dist_one_le_of_mem_pow {d : G → G → ℝ} (hd : IsContLeftInvPseudoMetric d)
    {S : Set G} {M : ℝ} (hM : 0 ≤ M) (hS : ∀ s ∈ S, d 1 s ≤ M) :
    ∀ {k : ℕ} {x : G}, x ∈ S ^ k → d 1 x ≤ (k : ℝ) * M
  | 0, _, hx => by rw [pow_zero, mem_one] at hx; rw [hx, hd.self_eq_zero 1, Nat.cast_zero, zero_mul]
  | k + 1, _, hx => by
    rw [pow_succ] at hx; rcases mem_mul.mp hx with ⟨a, ha, b, hb, rfl⟩; push_cast
    linarith [dist_one_le_of_mem_pow hd hM hS ha, hS b hb, hd.one_mul_le a b, hM]

/-- Every neighborhood word-bounded subset of a group with a topology is coarsely bounded. -/
theorem IsCoarselyBoundedNhds.isCoarselyBounded {A : Set G} (hA : IsCoarselyBoundedNhds A) :
    IsCoarselyBounded A := by
  intro d hd
  obtain ⟨F, k, hAF⟩ := hA {y : G | d 1 y < 1} (hd.ball_mem_nhds zero_lt_one)
  let R : ℝ := ∑ f ∈ F, d 1 f
  have hR : 0 ≤ R := Finset.sum_nonneg fun f _ ↦ hd.nonneg 1 f
  have hFV : ∀ z ∈ (F : Set G) * {y : G | d 1 y < 1}, d 1 z ≤ R + 1 := by
    intro z hz; rcases mem_mul.mp hz with ⟨f, hf, v, hv, rfl⟩
    have hf_le := Finset.single_le_sum (fun x _ ↦ hd.nonneg 1 x) (Finset.mem_coe.mp hf)
    have hv_lt : d 1 v < 1 := hv
    linarith [hd.one_mul_le f v]
  exact ⟨(k : ℝ) * (R + 1), fun a ha ↦ dist_one_le_of_mem_pow hd (by linarith) hFV (hAF ha)⟩

end WordPowerAndBirkhoffKakutani

end Group

namespace Set.Finite

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Every finite subset of a group with a topology is neighborhood word-bounded. -/
theorem isCoarselyBoundedNhds {A : Set G} (hA : A.Finite) :
    Group.IsCoarselyBoundedNhds A := fun V hV ↦
  ⟨hA.toFinset, 1, by
    rw [pow_one]
    exact fun a ha ↦ mem_mul.mpr ⟨a, by simpa using ha, 1, mem_of_mem_nhds hV, mul_one a⟩⟩

/-- Every finite subset of a group with a topology is coarsely bounded. -/
theorem isCoarselyBounded {A : Set G} (hA : A.Finite) :
    Group.IsCoarselyBounded A := hA.isCoarselyBoundedNhds.isCoarselyBounded

end Set.Finite

namespace IsCompact

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Every compact subset of a topological group is neighborhood word-bounded. -/
theorem isCoarselyBoundedNhds [IsTopologicalGroup G] {K : Set G}
    (hK : IsCompact K) : Group.IsCoarselyBoundedNhds K := by
  intro V hV
  obtain ⟨U, hUV, hU_open, h1U⟩ := mem_nhds_iff.mp hV
  have hcov : K ⊆ ⋃ x ∈ K, (fun z : G ↦ x⁻¹ * z) ⁻¹' U := fun x hx ↦
    mem_iUnion₂.mpr ⟨x, hx, by simpa only [mem_preimage, inv_mul_cancel] using h1U⟩
  obtain ⟨t, _, ht_fin, hKt⟩ :=
    hK.elim_finite_subcover_image (fun x _ ↦ hU_open.preimage (continuous_const_mul x⁻¹)) hcov
  refine ⟨ht_fin.toFinset, 1, ?_⟩; rw [pow_one]
  intro z hz; obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.mp (hKt hz)
  exact mem_mul.mpr ⟨x, by simpa using hxt, x⁻¹ * z, hUV hzx, mul_inv_cancel_left x z⟩

/-- Every compact subset of a topological group is coarsely bounded. -/
theorem isCoarselyBounded [IsTopologicalGroup G] {K : Set G}
    (hK : IsCompact K) : Group.IsCoarselyBounded K := hK.isCoarselyBoundedNhds.isCoarselyBounded

end IsCompact

namespace Group

section WordPowerAndBirkhoffKakutani

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- If $A \subseteq G$ is neighborhood word-bounded, $B$ generates $G$, and
$(B \cup B^{-1} \cup \{1\})^m$ is a neighborhood of $1$, then $A \subseteq
(B \cup B^{-1} \cup \{1\})^n$ for some $n \in \mathbb{N}$. -/
theorem IsCoarselyBoundedNhds.exists_subset_symmUnit_pow {A B : Set G} {m : ℕ}
    (hA : IsCoarselyBoundedNhds A) (hgenB : Subgroup.closure B = ⊤)
    (hB_nhds : (B ∪ B⁻¹ ∪ {1}) ^ m ∈ nhds (1 : G)) :
    ∃ n : ℕ, A ⊆ (B ∪ B⁻¹ ∪ {1}) ^ n := by
  classical
  let S : Set G := B ∪ B⁻¹ ∪ {1}
  obtain ⟨F, k, hAF⟩ := hA (S ^ m) hB_nhds
  let idx : G → ℕ := fun g ↦ Classical.choose (exists_mem_symmUnit_pow_of_closure_eq_top hgenB g)
  have hidx : ∀ g : G, g ∈ S ^ idx g :=
    fun g ↦ Classical.choose_spec (exists_mem_symmUnit_pow_of_closure_eq_top hgenB g)
  let R : ℕ := ∑ f ∈ F, idx f
  have hFS : (F : Set G) ⊆ S ^ R := fun f hf ↦
    Set.pow_subset_pow_right (Or.inr (mem_singleton 1))
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_coe.mp hf)) (hidx f)
  refine ⟨(R + m) * k, hAF.trans ?_⟩
  rw [pow_mul, pow_add]
  exact Set.pow_subset_pow_left (mul_subset_mul_right hFS)

/-- If $A \subseteq G$ is coarsely bounded, $H \le G$ is an open subgroup contained in
$(B \cup B^{-1} \cup \{1\})^m$, and $B$ generates $G$, then $A \subseteq
(B \cup B^{-1} \cup \{1\})^n$ for some $n \in \mathbb{N}$. -/
theorem IsCoarselyBounded.exists_subset_symmUnit_pow_of_openSubgroup {A B : Set G} {m : ℕ}
    (hA : IsCoarselyBounded A) {H : Subgroup G} (hH : IsOpen (H : Set G))
    (hgenB : Subgroup.closure B = ⊤) (hH_sub : (H : Set G) ⊆ (B ∪ B⁻¹ ∪ {1}) ^ m) :
    ∃ n : ℕ, A ⊆ (B ∪ B⁻¹ ∪ {1}) ^ n := by
  let S : Set G := B ∪ B⁻¹ ∪ {1}
  have hconn := cosetSymmGraph_connected (H := H) hgenB
  let d : G → G → ℝ :=
    fun x y ↦ ((cosetSymmGraph H B).dist (QuotientGroup.mk x) (QuotientGroup.mk y) : ℝ)
  have hd : IsContLeftInvPseudoMetric d := by
    refine ⟨fun x ↦ by simp [d], fun x y ↦ by simp [d, SimpleGraph.dist_comm],
      fun x y z ↦ ?_, fun g x y ↦ ?_, fun ε hε ↦ ?_⟩
    · simp only [d]
      exact_mod_cast hconn.dist_triangle (u := QuotientGroup.mk x)
        (v := QuotientGroup.mk y) (w := QuotientGroup.mk z)
    · simp only [d]; congr 1
      exact (cosetSymmGraphLeftIso H B g).dist_eq (QuotientGroup.mk x) (QuotientGroup.mk y)
    · refine Filter.mem_of_superset (hH.mem_nhds H.one_mem) fun y hy ↦ ?_
      have hmk : QuotientGroup.mk (s := H) y = QuotientGroup.mk 1 :=
        QuotientGroup.eq.mpr (by simpa using H.inv_mem hy)
      simpa [d, hmk] using hε
  obtain ⟨M, hM⟩ := hA d hd
  let k : ℕ := ⌊max M 0⌋₊
  have hK_sub : (H : Set G) * S * (H : Set G) ⊆ S ^ (2 * m + 1) := by
    rw [show 2 * m + 1 = m + 1 + m by omega, pow_add, pow_add, pow_one]
    exact mul_subset_mul (mul_subset_mul_right hH_sub) hH_sub
  have hwalk_sub : ∀ {q₁ q₂ : G ⧸ H} (p : (cosetSymmGraph H B).Walk q₁ q₂) {x y : G},
      QuotientGroup.mk x = q₁ → QuotientGroup.mk y = q₂ →
      x⁻¹ * y ∈ S ^ ((2 * m + 1) * p.length + m) := by
    intro q₁ q₂ p; induction p with
    | nil =>
      intro x y hx hy; rw [SimpleGraph.Walk.length_nil, mul_zero, zero_add]
      exact hH_sub (QuotientGroup.eq.mp (hx.trans hy.symm))
    | @cons u v w hadj p' ih =>
      intro x y hx hw; rw [SimpleGraph.Walk.length_cons]
      obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective v
      rcases hadj with ⟨_, x', z', hx', hz', hx'z'⟩
      have hxz : x⁻¹ * z ∈ S ^ (2 * m + 1) := by
        rw [show x⁻¹ * z = (x⁻¹ * x') * (x'⁻¹ * z') * (z'⁻¹ * z) by group]
        exact hK_sub (mem_mul.mpr ⟨_, mem_mul.mpr ⟨_, QuotientGroup.eq.mp (hx.trans hx'.symm),
          _, hx'z', rfl⟩, _, QuotientGroup.eq.mp hz', rfl⟩)
      rw [show (2 * m + 1) * (p'.length + 1) + m = (2 * m + 1) + ((2 * m + 1) * p'.length + m)
        by ring, pow_add, show x⁻¹ * y = (x⁻¹ * z) * (z⁻¹ * y) by group]
      exact mul_mem_mul hxz (ih rfl hw)
  refine ⟨(2 * m + 1) * k + m, fun a ha ↦ ?_⟩
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist (QuotientGroup.mk 1) (QuotientGroup.mk a)
  have hp_le : p.length ≤ k := hp.trans_le (Nat.le_floor ((hM a ha).trans (le_max_left M 0)))
  have ha_mem : (1 : G)⁻¹ * a ∈ S ^ ((2 * m + 1) * p.length + m) := hwalk_sub p rfl rfl
  rw [inv_one, one_mul] at ha_mem
  exact Set.pow_subset_pow_right (Or.inr (mem_singleton 1))
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hp_le) m) ha_mem

private lemma birkhoff_kakutani_of_bi_chain {A : Set G} (hA : IsCoarselyBounded A)
    (W : ℤ → Set G) (hW_open_neg : ∀ m : ℕ, IsOpen (W (Int.negSucc m)))
    (hW_one : ∀ z : ℤ, (1 : G) ∈ W z) (hW_inv : ∀ z : ℤ, (W z)⁻¹ = W z)
    (hW_mul3 : ∀ z : ℤ, W z * W z * W z ⊆ W (z + 1))
    (hW_cover : ∀ g : G, ∃ n : ℕ, g ∈ W (n : ℤ)) :
    ∃ n : ℕ, A ⊆ W (n : ℤ) := by
  have hW_add_nat : ∀ (k : ℕ) (z : ℤ), W z ⊆ W (z + (k : ℤ)) := by
    intro k; induction k with
    | zero => intro z; simp
    | succ k ih =>
      intro z; rw [Nat.cast_succ, ← add_assoc]
      exact (ih z).trans fun x hx ↦ hW_mul3 _
        (mem_mul.mpr ⟨x * 1, mem_mul.mpr ⟨x, hx, 1, hW_one _, rfl⟩, 1, hW_one _, by simp⟩)
  have hW_mono : ∀ {z₁ z₂ : ℤ}, z₁ ≤ z₂ → W z₁ ⊆ W z₂ := fun {z₁ z₂} hle ↦ by
    obtain ⟨k, hk⟩ := Int.le.dest hle; exact hk ▸ hW_add_nat k z₁
  let SSet : G → Set ℝ≥0 := fun g ↦ {(2 : ℝ≥0) ^ z | (z : ℤ) (_ : g ∈ W z)}
  have hSSet_ne : ∀ g : G, (SSet g).Nonempty := fun g ↦
    let ⟨n, hn⟩ := hW_cover g; ⟨(2 : ℝ≥0) ^ (n : ℤ), n, hn, rfl⟩
  let c : G → ℝ≥0 := fun g ↦ sInf (SSet g)
  have hc_le : ∀ {g : G} {z : ℤ}, g ∈ W z → c g ≤ (2 : ℝ≥0) ^ z :=
    fun hg ↦ csInf_le (OrderBot.bddBelow _) ⟨_, hg, rfl⟩
  have hmem_W_of_c_lt : ∀ {g : G} {z : ℤ}, c g < (2 : ℝ≥0) ^ (z + 1) → g ∈ W z := by
    intro g z hlt
    obtain ⟨_, ⟨w, hw, rfl⟩, hw_lt⟩ := exists_lt_of_csInf_lt (hSSet_ne g) hlt
    have hwz1 : w < z + 1 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ≥0) < 2)).mp hw_lt
    exact hW_mono (by omega) hw
  have hc_one : c 1 = 0 := by
    by_contra hne
    have hpos : 0 < c 1 := pos_iff_ne_zero.mpr hne
    obtain ⟨m, hm⟩ := exists_nat_gt (c 1)⁻¹
    have hpow : (m : ℝ≥0) < (2 : ℝ≥0) ^ (m + 1) := by
      exact_mod_cast Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by omega) (by omega))
    have hle : c 1 ≤ ((2 : ℝ≥0) ^ (m + 1))⁻¹ := by
      simpa only [Int.negSucc_eq, ← Nat.cast_add_one, zpow_neg, zpow_natCast] using
        hc_le (hW_one (Int.negSucc m))
    exact hle.not_gt (inv_lt_of_inv_lt₀ hpos (hm.trans hpow))
  have hc_inv : ∀ g : G, c g⁻¹ = c g := fun g ↦ by
    have h_eq : SSet g⁻¹ = SSet g := by ext r; simp only [SSet, mem_ofPred_eq, ← mem_inv, hW_inv]
    simp only [c, h_eq]
  have hc_mul3_le : ∀ {a b e g₀ : G}, c a ≤ c g₀ → c b ≤ c g₀ → c e ≤ c g₀ →
      c (a * b * e) ≤ 2 * c g₀ := by
    intro a b e g₀ ha hb he
    refine (div_le_iff₀' (by norm_num : (0 : ℝ≥0) < 2)).mp (le_csInf (hSSet_ne g₀) ?_)
    rintro _ ⟨z, hz, rfl⟩
    have hlt : c g₀ < (2 : ℝ≥0) ^ (z + 1) :=
      (hc_le hz).trans_lt ((zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ≥0) < 2)).mpr (by omega))
    have habe : a * b * e ∈ W (z + 1) := hW_mul3 z (mem_mul.mpr
      ⟨a * b, mem_mul.mpr ⟨a, hmem_W_of_c_lt (ha.trans_lt hlt),
        b, hmem_W_of_c_lt (hb.trans_lt hlt), rfl⟩, e, hmem_W_of_c_lt (he.trans_lt hlt), rfl⟩)
    have h2z : (2 : ℝ≥0) ^ (z + 1) = 2 * (2 : ℝ≥0) ^ z := by
      rw [zpow_add₀ (two_ne_zero : (2 : ℝ≥0) ≠ 0), zpow_one, mul_comm]
    exact (div_le_iff₀' (by norm_num : (0 : ℝ≥0) < 2)).mpr (h2z ▸ hc_le habe)
  have hc_mul3 : ∀ a b e : G, c (a * b * e) ≤ 2 * max (c a) (max (c b) (c e)) := by
    intro a b e
    have ha : c a ≤ max (c a) (max (c b) (c e)) := le_max_left _ _
    have hb : c b ≤ max (c a) (max (c b) (c e)) := (le_max_left _ _).trans (le_max_right _ _)
    have he : c e ≤ max (c a) (max (c b) (c e)) := (le_max_right _ _).trans (le_max_right _ _)
    rcases max_choice (c a) (max (c b) (c e)) with h1 | h2
    · rw [h1] at ha hb he ⊢; exact hc_mul3_le ha hb he
    · rcases max_choice (c b) (c e) with h3 | h4
      · rw [h2, h3] at ha hb he ⊢; exact hc_mul3_le ha hb he
      · rw [h2, h4] at ha hb he ⊢; exact hc_mul3_le ha hb he
  let d₀ : G → G → ℝ≥0 := fun x y ↦ c (x⁻¹ * y)
  have hd₀_self : ∀ x : G, d₀ x x = 0 := fun x ↦ by simp [d₀, hc_one]
  have hd₀_comm : ∀ x y : G, d₀ x y = d₀ y x :=
    fun x y ↦ by simpa [d₀, mul_inv_rev] using (hc_inv (x⁻¹ * y)).symm
  have hd₀_tri4 : ∀ x₁ x₂ x₃ x₄ : G,
      d₀ x₁ x₄ ≤ 2 * max (d₀ x₁ x₂) (max (d₀ x₂ x₃) (d₀ x₃ x₄)) := fun x₁ x₂ x₃ x₄ ↦ by
    simpa only [d₀, show (x₁⁻¹ * x₂) * (x₂⁻¹ * x₃) * (x₃⁻¹ * x₄) = x₁⁻¹ * x₄ by group] using
      hc_mul3 (x₁⁻¹ * x₂) (x₂⁻¹ * x₃) (x₃⁻¹ * x₄)
  let instPM : PseudoMetricSpace G := PseudoMetricSpace.ofPreNNDist d₀ hd₀_self hd₀_comm
  let d : G → G → ℝ := @dist G instPM.toDist
  have hd : IsContLeftInvPseudoMetric d := by
    refine ⟨instPM.dist_self, instPM.dist_comm, instPM.dist_triangle, fun g x y ↦ ?_,
      fun ε hε ↦ ?_⟩
    · simp only [d, PseudoMetricSpace.dist_ofPreNNDist]; congr 1
      refine (Equiv.listEquivOfEquiv (Equiv.mulLeft g⁻¹)).surjective.iInf_congr _ fun l ↦ ?_
      have hmap : (Equiv.listEquivOfEquiv (Equiv.mulLeft g⁻¹)) l = List.map (g⁻¹ * ·) l := by
        induction l with | nil => rfl | cons u tl ih => exact congrArg (g⁻¹ * u :: ·) ih
      rw [hmap, show x :: List.map (g⁻¹ * ·) l = List.map (g⁻¹ * ·) ((g * x) :: l) by simp,
        show List.map (g⁻¹ * ·) l ++ [y] = List.map (g⁻¹ * ·) (l ++ [g * y]) by simp,
        List.zipWith_map]
      congr 1; ext u v : 2; simp [d₀, mul_inv_rev, mul_assoc]
    · obtain ⟨m, hm⟩ := exists_nat_gt ε⁻¹
      have hpow : (m : ℝ) < (2 : ℝ) ^ (m + 1) := by
        exact_mod_cast Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by omega) (by omega))
      refine Filter.mem_of_superset ((hW_open_neg m).mem_nhds (hW_one _)) fun y hy ↦ ?_
      have hle1 := PseudoMetricSpace.dist_ofPreNNDist_le d₀ hd₀_self hd₀_comm 1 y
      have hnn : c y ≤ ((2 : ℝ≥0) ^ (m + 1))⁻¹ := by
        simpa only [Int.negSucc_eq, ← Nat.cast_add_one, zpow_neg, zpow_natCast] using hc_le hy
      have hle2 : (d₀ 1 y : ℝ) ≤ ((2 : ℝ) ^ (m + 1))⁻¹ := by
        simpa [d₀] using NNReal.coe_le_coe.mpr hnn
      exact (hle1.trans hle2).trans_lt (inv_lt_of_inv_lt₀ hε (hm.trans hpow))
  obtain ⟨M, hM⟩ := hA d hd
  obtain ⟨n, hn⟩ := exists_nat_gt (max (2 * M) 0)
  have h2M_lt : 2 * M < (2 : ℝ) ^ (n + 1) := by
    have hpow : (n : ℝ) < (2 : ℝ) ^ (n + 1) := by
      exact_mod_cast Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by omega) (by omega))
    exact (le_max_left (2 * M) 0).trans_lt (hn.trans hpow)
  refine ⟨n, fun a ha ↦ hmem_W_of_c_lt ?_⟩
  have hca_real : (c a : ℝ) ≤ 2 * M := by
    have hle := PseudoMetricSpace.le_two_mul_dist_ofPreNNDist d₀ hd₀_self hd₀_comm hd₀_tri4 1 a
    simpa [d₀, d] using hle.trans (mul_le_mul_of_nonneg_left (hM a ha) zero_le_two)
  rw [← NNReal.coe_lt_coe, ← Nat.cast_add_one, zpow_natCast]; push_cast
  exact hca_real.trans_lt h2M_lt

private theorem isCoarselyBoundedNhds_of_nhds_chain [ContinuousMul G]
    [TopologicalSpace.SeparableSpace G] {A V : Set G} (hA : IsCoarselyBounded A)
    (hV : V ∈ nhds (1 : G)) (U : ℕ → Set G)
    (hU_open : ∀ m, IsOpen (U m)) (hU_one : ∀ m, (1 : G) ∈ U m)
    (hU_inv : ∀ m, (U m)⁻¹ = U m) (hU0 : U 0 ⊆ V)
    (hU_mul : ∀ m, U (m + 1) * U (m + 1) * U (m + 1) ⊆ U m) :
    ∃ (F : Finset G) (k : ℕ), A ⊆ ((F : Set G) * V) ^ k := by
  classical
  let gSeq : ℕ → G := TopologicalSpace.denseSeq G
  have hdense : DenseRange gSeq := TopologicalSpace.denseRange_denseSeq G
  let FFin : ℕ → Finset G := fun r ↦
    (Finset.range (r + 1)).image gSeq ∪ ((Finset.range (r + 1)).image gSeq)⁻¹ ∪ {1}
  let F : ℕ → Set G := fun r ↦ (FFin r : Set G)
  have hF_one : ∀ r, (1 : G) ∈ F r := fun r ↦ by simp [F, FFin]
  have hF_inv : ∀ r, (F r)⁻¹ = F r := fun r ↦ by
    ext x
    simp only [F, FFin, Finset.coe_union, Finset.coe_inv, Finset.coe_singleton,
      mem_inv, mem_union, mem_singleton_iff, inv_inv, inv_eq_one]
    tauto
  let VStep : ℕ → Set G := fun n ↦ Nat.rec (U 0) (fun m Vm ↦ palinMul Vm (F (m + 1))) n
  have hV_succ : ∀ n, VStep (n + 1) = palinMul (VStep n) (F (n + 1)) := fun _ ↦ rfl
  have hV_one : ∀ n, (1 : G) ∈ VStep n := fun n ↦ by
    induction n with | zero => exact hU_one 0 | succ n ih => exact one_mem_palinMul ih (hF_one _)
  have hV_inv : ∀ n, (VStep n)⁻¹ = VStep n := fun n ↦ by
    induction n with | zero => exact hU_inv 0 | succ n ih => exact inv_palinMul ih (hF_inv _)
  have hV_mul3 : ∀ n, VStep n * VStep n * VStep n ⊆ VStep (n + 1) :=
    fun n ↦ cube_subset_palinMul (hF_one (n + 1))
  have hU0_sub : ∀ n, U 0 ⊆ VStep n := fun n ↦ by
    induction n with
    | zero => exact Subset.rfl
    | succ n ih =>
      exact fun x hx ↦ hV_mul3 n (mem_mul.mpr ⟨x * 1,
        mem_mul.mpr ⟨x, ih hx, 1, hV_one n, rfl⟩, 1, hV_one n, by simp⟩)
  have hV_cover : ∀ x : G, ∃ n : ℕ, x ∈ VStep n := by
    intro x
    obtain ⟨r, hr⟩ := hdense.exists_mem_open ((hU_open 0).preimage (continuous_const_mul x⁻¹))
      ⟨x, by simpa only [mem_preimage, inv_mul_cancel] using hU_one 0⟩
    have hf : gSeq r ∈ F (r + 1) := by
      simp only [F, FFin, Finset.coe_union, Finset.coe_image, Finset.coe_range,
        mem_union, mem_image, mem_Iio]
      exact Or.inl (Or.inl ⟨r, by omega, rfl⟩)
    have hu : (gSeq r)⁻¹ * x ∈ U 0 := by rw [← hU_inv 0, mem_inv, mul_inv_rev, inv_inv]; exact hr
    refine ⟨r + 1, ?_⟩
    rw [hV_succ, palinMul, show x = 1 * gSeq r * ((gSeq r)⁻¹ * x) * 1 * 1 by group]
    exact mem_mul.mpr ⟨_, mem_mul.mpr ⟨_, mem_mul.mpr ⟨_,
      mem_mul.mpr ⟨1, hV_one r, gSeq r, hf, rfl⟩,
      _, hU0_sub r hu, rfl⟩, 1, hF_one _, rfl⟩, 1, hV_one r, rfl⟩
  let W : ℤ → Set G
    | Int.ofNat n => VStep n
    | Int.negSucc m => U (m + 1)
  have hW_mul3 : ∀ z : ℤ, W z * W z * W z ⊆ W (z + 1)
    | Int.ofNat n => by change VStep n * VStep n * VStep n ⊆ VStep (n + 1); exact hV_mul3 n
    | Int.negSucc 0 => hU_mul 0
    | Int.negSucc (m + 1) => hU_mul (m + 1)
  obtain ⟨n, hnA⟩ := birkhoff_kakutani_of_bi_chain hA W (fun m ↦ hU_open (m + 1))
    (fun | Int.ofNat k => hV_one k | Int.negSucc m => hU_one (m + 1))
    (fun | Int.ofNat k => hV_inv k | Int.negSucc m => hU_inv (m + 1)) hW_mul3 hV_cover
  suffices ∀ m : ℕ, ∃ (E : Finset G) (k : ℕ), VStep m ⊆ ((E : Set G) * V) ^ k by
    obtain ⟨E, k, hEk⟩ := this n; exact ⟨E, k, hnA.trans hEk⟩
  intro m; induction m with
  | zero =>
    refine ⟨{1}, 1, fun x hx ↦ ?_⟩
    rw [pow_one]; exact mem_mul.mpr ⟨1, by simp, x, hU0 hx, one_mul x⟩
  | succ m ih =>
    obtain ⟨Em, km, hEm⟩ := ih
    let E : Finset G := Em ∪ FFin (m + 1)
    have hSubV : VStep m ⊆ ((E : Set G) * V) ^ km := hEm.trans (Set.pow_subset_pow_left
      (mul_subset_mul_right (Finset.coe_subset.mpr Finset.subset_union_left)))
    have hSubF : F (m + 1) ⊆ ((E : Set G) * V) ^ 1 := by
      rw [pow_one]
      exact fun f hf ↦ mem_mul.mpr ⟨f, Finset.coe_subset.mpr Finset.subset_union_right hf,
        1, mem_of_mem_nhds hV, mul_one f⟩
    refine ⟨E, km + 1 + km + 1 + km, ?_⟩
    rw [hV_succ, palinMul, pow_add, pow_add, pow_add, pow_add]
    exact mul_subset_mul (mul_subset_mul (mul_subset_mul
      (mul_subset_mul hSubV hSubF) hSubV) hSubF) hSubV

private lemma exists_open_symm_cube_subset [IsTopologicalGroup G] {W : Set G}
    (hW : W ∈ nhds (1 : G)) :
    ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧ U⁻¹ = U ∧ U * U * U ⊆ W := by
  have hcont : Continuous (fun p : G × G × G ↦ p.1 * p.2.1 * p.2.2) :=
    ((continuous_fst.mul (continuous_fst.comp continuous_snd)).mul
      (continuous_snd.comp continuous_snd))
  have hpre : (fun p : G × G × G ↦ p.1 * p.2.1 * p.2.2) ⁻¹' W ∈ nhds ((1, 1, 1) : G × G × G) :=
    hcont.continuousAt.preimage_mem_nhds (by simpa using hW)
  rw [nhds_prod_eq, nhds_prod_eq] at hpre
  rcases Filter.mem_prod_iff.mp hpre with ⟨A, hA, B, hB, hAB⟩
  rcases Filter.mem_prod_iff.mp hB with ⟨B₁, hB₁, B₂, hB₂, hB₁₂⟩
  obtain ⟨O, hOV, hO_open, h1O⟩ := mem_nhds_iff.mp (Filter.inter_mem hA (Filter.inter_mem hB₁ hB₂))
  refine ⟨O ∩ O⁻¹, hO_open.inter hO_open.inv, ⟨h1O, by simpa using h1O⟩,
    by ext x; simp [and_comm], fun z hz ↦ ?_⟩
  rcases mem_mul.mp hz with ⟨xy, hxy, c, hc, rfl⟩
  rcases mem_mul.mp hxy with ⟨a, ha, b, hb, rfl⟩
  exact hAB (mk_mem_prod (hOV ha.1).1 (hB₁₂ (mk_mem_prod (hOV hb.1).2.1 (hOV hc.1).2.2)))

/-- On a separable topological group, every coarsely bounded subset is neighborhood
word-bounded. -/
theorem IsCoarselyBounded.isCoarselyBoundedNhds [IsTopologicalGroup G]
    [TopologicalSpace.SeparableSpace G] {A : Set G} (hA : IsCoarselyBounded A) :
    IsCoarselyBoundedNhds A := by
  classical
  intro V hV
  let step : {W : Set G // W ∈ nhds (1 : G)} → {W : Set G // W ∈ nhds (1 : G)} := fun W ↦
    let h := exists_open_symm_cube_subset W.property
    ⟨Classical.choose h, (Classical.choose_spec h).1.mem_nhds (Classical.choose_spec h).2.1⟩
  let chain : ℕ → {W : Set G // W ∈ nhds (1 : G)} :=
    fun m ↦ Nat.rec (step ⟨V, hV⟩) (fun _ Wm ↦ step Wm) m
  let U : ℕ → Set G := fun m ↦ (chain m).val
  have hspec0 := Classical.choose_spec (exists_open_symm_cube_subset hV)
  exact isCoarselyBoundedNhds_of_nhds_chain hA hV U
    (fun
      | 0 => hspec0.1
      | m + 1 => (Classical.choose_spec (exists_open_symm_cube_subset (chain m).property)).1)
    (fun
      | 0 => hspec0.2.1
      | m + 1 => (Classical.choose_spec (exists_open_symm_cube_subset (chain m).property)).2.1)
    (fun
      | 0 => hspec0.2.2.1
      | m + 1 => (Classical.choose_spec (exists_open_symm_cube_subset (chain m).property)).2.2.1)
    (fun x hx ↦ hspec0.2.2.2 (mem_mul.mpr ⟨x * 1,
      mem_mul.mpr ⟨x, hx, 1, hspec0.2.1, rfl⟩, 1, hspec0.2.1, by simp⟩))
    (fun m ↦ (Classical.choose_spec (exists_open_symm_cube_subset (chain m).property)).2.2.2)

/-- Rosendal--Birkhoff--Kakutani characterization on separable topological groups: a subset $A
\subseteq G$ is coarsely bounded if and only if it is neighborhood word-bounded. -/
theorem isCoarselyBounded_iff_isCoarselyBoundedNhds [IsTopologicalGroup G]
    [TopologicalSpace.SeparableSpace G] {A : Set G} :
    IsCoarselyBounded A ↔ IsCoarselyBoundedNhds A :=
  ⟨IsCoarselyBounded.isCoarselyBoundedNhds, IsCoarselyBoundedNhds.isCoarselyBounded⟩

/-- Equivalence of coarse boundedness and neighborhood word-boundedness on separable groups with
continuous multiplication and an open-subgroup neighborhood basis at $1$. -/
theorem isCoarselyBounded_iff_isCoarselyBoundedNhds_of_hasOpenSubgroupNhdsBasis
    [ContinuousMul G] [TopologicalSpace.SeparableSpace G]
    (hbasis : HasOpenSubgroupNhdsBasis G) {A : Set G} :
    IsCoarselyBounded A ↔ IsCoarselyBoundedNhds A := by
  refine ⟨fun hA V hV ↦ ?_, IsCoarselyBoundedNhds.isCoarselyBounded⟩
  obtain ⟨H, hH_open, hHV⟩ := hbasis V hV
  have hH_inv : ((H : Set G))⁻¹ = (H : Set G) := by ext x; simp
  refine isCoarselyBoundedNhds_of_nhds_chain hA hV (fun _ ↦ (H : Set G))
    (fun _ ↦ hH_open) (fun _ ↦ H.one_mem) (fun _ ↦ hH_inv) hHV fun _ z hz ↦ ?_
  rcases mem_mul.mp hz with ⟨xy, hxy, c, hc, rfl⟩
  rcases mem_mul.mp hxy with ⟨a, ha, b, hb, rfl⟩
  exact H.mul_mem (H.mul_mem ha hb) hc

end WordPowerAndBirkhoffKakutani

section Witnesses

private def multiplicativeIntDist (x y : Multiplicative ℤ) : ℝ :=
  |((Multiplicative.toAdd x : ℤ) : ℝ) - ((Multiplicative.toAdd y : ℤ) : ℝ)|

private lemma isContLeftInvPseudoMetric_multiplicativeIntDist :
    IsContLeftInvPseudoMetric multiplicativeIntDist := by
  refine ⟨fun x ↦ by simp [multiplicativeIntDist], fun x y ↦ abs_sub_comm _ _,
    fun x y z ↦ abs_sub_le _ _ _, fun g x y ↦ ?_, fun ε hε ↦ ?_⟩
  · simp only [multiplicativeIntDist]; congr 1
    change (((Multiplicative.toAdd g + Multiplicative.toAdd x : ℤ) : ℝ) -
      ((Multiplicative.toAdd g + Multiplicative.toAdd y : ℤ) : ℝ)) = _
    push_cast; ring
  · rw [nhds_discrete, Filter.mem_pure]; simpa [multiplicativeIntDist] using hε

private lemma exists_multiplicativeIntDist_gt (M : ℝ) :
    ∃ z : Multiplicative ℤ, M < multiplicativeIntDist 1 z := by
  let n : ℤ := max 0 (⌊M⌋ + 1)
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_left 0 (⌊M⌋ + 1)
  have hnM : M < (n : ℝ) :=
    (by push_cast; exact Int.lt_floor_add_one M : M < ((⌊M⌋ + 1 : ℤ) : ℝ)).trans_le
      (Int.cast_le.mpr (le_max_right _ _))
  refine ⟨Multiplicative.ofAdd n, ?_⟩
  simpa only [multiplicativeIntDist, toAdd_one, Int.cast_zero, toAdd_ofAdd, zero_sub, abs_neg,
    abs_of_nonneg hn0] using hnM

/-- Positive `[Nontrivial]` witness for `Group.IsContLeftInvPseudoMetric` on discrete
`Multiplicative ℤ`. -/
theorem isContLeftInvPseudoMetric_abs_sub_multiplicative_int :
    IsContLeftInvPseudoMetric (fun x y : Multiplicative ℤ ↦
      |((Multiplicative.toAdd x : ℤ) : ℝ) - ((Multiplicative.toAdd y : ℤ) : ℝ)|) :=
  isContLeftInvPseudoMetric_multiplicativeIntDist

/-- Negative `[Nontrivial]` witness for `Group.IsContLeftInvPseudoMetric` on
`Multiplicative ℤ`. -/
theorem not_isContLeftInvPseudoMetric_const_one :
    ¬ IsContLeftInvPseudoMetric (fun _ _ : Multiplicative ℤ ↦ (1 : ℝ)) :=
  fun hd ↦ one_ne_zero (hd.self_eq_zero 1)

/-- Negative `[Nontrivial]` witness: on the discrete infinite cyclic group `Multiplicative ℤ`, the
whole group `Set.univ` is not coarsely bounded. -/
theorem not_isCoarselyBounded_univ_multiplicative_int :
    ¬ IsCoarselyBounded (Set.univ : Set (Multiplicative ℤ)) := by
  intro huniv
  obtain ⟨M, hM⟩ := huniv multiplicativeIntDist isContLeftInvPseudoMetric_multiplicativeIntDist
  obtain ⟨z, hz⟩ := exists_multiplicativeIntDist_gt M
  exact (hM z (mem_univ z)).not_gt hz

/-- Negative `[Nontrivial]` witness: on the discrete infinite cyclic group `Multiplicative ℤ`, the
whole group `Set.univ` is not neighborhood word-bounded. -/
theorem not_isCoarselyBoundedNhds_univ_multiplicative_int :
    ¬ IsCoarselyBoundedNhds (Set.univ : Set (Multiplicative ℤ)) :=
  fun h ↦ not_isCoarselyBounded_univ_multiplicative_int h.isCoarselyBounded

/-- Negative `[Nontrivial]` witness for `Group.IsLocallyCoarselyBounded`: the countable product
`ℕ → Multiplicative ℤ` with the product topology of discrete `Multiplicative ℤ` is not locally
coarsely bounded. -/
theorem not_isLocallyCoarselyBounded_pi_multiplicative_int :
    ¬ IsLocallyCoarselyBounded (ℕ → Multiplicative ℤ) := by
  rintro ⟨A, hA_nhds, hA_cb⟩
  rw [nhds_pi, Filter.mem_pi'] at hA_nhds
  rcases hA_nhds with ⟨I, t, ht_nhds, hIt_sub⟩
  let k : ℕ := I.sup id + 1
  have hk_not_mem : k ∉ I := fun hk ↦ by
    have hle : k ≤ I.sup id := Finset.le_sup (f := id) hk; omega
  let d : (ℕ → Multiplicative ℤ) → (ℕ → Multiplicative ℤ) → ℝ :=
    fun f g ↦ multiplicativeIntDist (f k) (g k)
  have hd : IsContLeftInvPseudoMetric d :=
    ⟨fun f ↦ isContLeftInvPseudoMetric_multiplicativeIntDist.self_eq_zero (f k),
      fun f g ↦ isContLeftInvPseudoMetric_multiplicativeIntDist.comm (f k) (g k),
      fun f g h ↦ isContLeftInvPseudoMetric_multiplicativeIntDist.triangle (f k) (g k) (h k),
      fun u f g ↦ isContLeftInvPseudoMetric_multiplicativeIntDist.mul_left (u k) (f k) (g k),
      fun ε hε ↦ by
        have hpre := ((continuous_apply k).continuousAt
          (x := (1 : ℕ → Multiplicative ℤ))).preimage_mem_nhds
          (isContLeftInvPseudoMetric_multiplicativeIntDist.ball_mem_nhds hε)
        simpa [d] using hpre⟩
  obtain ⟨M, hM⟩ := hA_cb d hd
  obtain ⟨z, hz⟩ := exists_multiplicativeIntDist_gt M
  let f : ℕ → Multiplicative ℤ := fun i ↦ if i = k then z else 1
  have hf_mem : f ∈ A := hIt_sub fun i hi ↦ by
    have hik : i ≠ k := fun h ↦ hk_not_mem (h ▸ Finset.mem_coe.mp hi)
    simpa [f, hik] using mem_of_mem_nhds (ht_nhds i)
  have hdf : d 1 f = multiplicativeIntDist 1 z := by simp [d, f]
  exact (hM f hf_mem).not_gt (hdf ▸ hz)

/-- Positive existential `[Nontrivial]` witness for `Group.IsContLeftInvPseudoMetric`. -/
theorem exists_nontrivial_isContLeftInvPseudoMetric :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : Nontrivial G) (d : G → G → ℝ), d ≠ 0 ∧ IsContLeftInvPseudoMetric d := by
  refine ⟨Multiplicative ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
    multiplicativeIntDist, ?_, isContLeftInvPseudoMetric_multiplicativeIntDist⟩
  intro h0; have h1 : multiplicativeIntDist 1 (Multiplicative.ofAdd 1) = 0 := by simp [h0]
  norm_num [multiplicativeIntDist] at h1

/-- Negative existential `[Nontrivial]` witness for `Group.IsContLeftInvPseudoMetric`. -/
theorem exists_nontrivial_not_isContLeftInvPseudoMetric :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : Nontrivial G) (d : G → G → ℝ), ¬ IsContLeftInvPseudoMetric d :=
  ⟨Multiplicative ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
    fun _ _ ↦ 1, not_isContLeftInvPseudoMetric_const_one⟩

/-- Positive existential `[Nontrivial]` witness for `Group.IsCoarselyBounded`. -/
theorem exists_nontrivial_isCoarselyBounded :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : Nontrivial G) (A : Set G), A.Nonempty ∧ IsCoarselyBounded A :=
  ⟨Multiplicative ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
    {1}, singleton_nonempty 1, (finite_singleton 1).isCoarselyBounded⟩

/-- Negative existential `[Nontrivial]` witness for `Group.IsCoarselyBounded`. -/
theorem exists_nontrivial_not_isCoarselyBounded :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : Nontrivial G) (A : Set G), ¬ IsCoarselyBounded A :=
  ⟨Multiplicative ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
    Set.univ, not_isCoarselyBounded_univ_multiplicative_int⟩

/-- Positive existential `[Nontrivial]` witness for `Group.IsCoarselyBoundedNhds`. -/
theorem exists_nontrivial_isCoarselyBoundedNhds :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : Nontrivial G) (A : Set G), A.Nonempty ∧ IsCoarselyBoundedNhds A :=
  ⟨Multiplicative ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
    {1}, singleton_nonempty 1, (finite_singleton 1).isCoarselyBoundedNhds⟩

/-- Negative existential `[Nontrivial]` witness for `Group.IsCoarselyBoundedNhds`. -/
theorem exists_nontrivial_not_isCoarselyBoundedNhds :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : Nontrivial G) (A : Set G), ¬ IsCoarselyBoundedNhds A :=
  ⟨Multiplicative ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
    Set.univ, not_isCoarselyBoundedNhds_univ_multiplicative_int⟩

/-- Positive existential `[Nontrivial]` witness for `Group.IsLocallyCoarselyBounded`. -/
theorem exists_nontrivial_isLocallyCoarselyBounded :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : Nontrivial G), IsLocallyCoarselyBounded G :=
  ⟨Multiplicative ℤ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Negative existential `[Nontrivial]` witness for `Group.IsLocallyCoarselyBounded`. -/
theorem exists_nontrivial_not_isLocallyCoarselyBounded :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : Nontrivial G), ¬ IsLocallyCoarselyBounded G :=
  ⟨ℕ → Multiplicative ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
    not_isLocallyCoarselyBounded_pi_multiplicative_int⟩

/-- Positive existential `[Nontrivial]` witness for `Group.HasOpenSubgroupNhdsBasis`. -/
theorem exists_nontrivial_hasOpenSubgroupNhdsBasis :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : Nontrivial G), HasOpenSubgroupNhdsBasis G :=
  ⟨Multiplicative ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
    hasOpenSubgroupNhdsBasis_of_discreteTopology⟩

/-- Negative existential `[Nontrivial]` witness for `Group.HasOpenSubgroupNhdsBasis`, witnessed by
the connected topological group `Multiplicative ℝ`. -/
theorem exists_nontrivial_not_hasOpenSubgroupNhdsBasis :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : Nontrivial G), ¬ HasOpenSubgroupNhdsBasis G := by
  refine ⟨Multiplicative ℝ, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  intro hbasis
  let g₁ : Multiplicative ℝ := Multiplicative.ofAdd 1
  have hg₁ : g₁ ≠ 1 := fun h ↦ by
    have h0 : (1 : ℝ) = 0 := by simpa [g₁] using congrArg Multiplicative.toAdd h
    norm_num at h0
  obtain ⟨H, hH_open, hH_sub⟩ := hbasis {g₁}ᶜ
    (isOpen_compl_singleton.mem_nhds (mem_compl_singleton_iff.mpr hg₁.symm))
  have h0_nhds : Multiplicative.ofAdd ⁻¹' (H : Set (Multiplicative ℝ)) ∈ nhds (0 : ℝ) :=
    (hH_open.preimage continuous_ofAdd).mem_nhds H.one_mem
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp h0_nhds
  obtain ⟨n, hn⟩ := exists_nat_gt ε⁻¹
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hstep_lt : (1 : ℝ) / ((n : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ hn_pos]; linarith [(inv_lt_iff_one_lt_mul₀' hε).mp hn]
  have hmem_ball : (1 : ℝ) / ((n : ℝ) + 1) ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (div_pos one_pos hn_pos)]
    exact hstep_lt
  have hpow_mem : Multiplicative.ofAdd ((1 : ℝ) / ((n : ℝ) + 1)) ^ (n + 1) ∈ H :=
    H.pow_mem (hball hmem_ball) (n + 1)
  have hpow_eq : Multiplicative.ofAdd ((1 : ℝ) / ((n : ℝ) + 1)) ^ (n + 1) = g₁ := by
    apply Multiplicative.toAdd.injective
    simp only [g₁, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      mul_one_div_cancel hn_pos.ne']
  exact hH_sub (hpow_eq ▸ hpow_mem) rfl

end Witnesses

end Group
