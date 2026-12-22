module

public import PaperLib.SetTheory.InnerModel.Defs

/-!
# Hereditarily Cardinal-Bounded Sets

This module develops the Zermelo–Fraenkel theory of hereditarily cardinal-bounded sets $H(\kappa)$
and their ambient classes $H_{\mathrm{cls}}(\kappa)$ over `ZFSet` and `ZFClass`:

1. **Core definitions and basic API (`ZFSet.IsHereditarilyLT`, `ZFSet.hereditarilyLTClass`,
   `ZFSet.hereditarilyLT`)**:
   recursive hereditary cardinality bounds `< κ`, the class $H_{\mathrm{cls}}(\kappa)$ of all sets
   of hereditary cardinality `< κ`, and the rank-bounded set
   $H(\kappa) = \{x \in V_{\mathrm{ord}(\kappa)} \mid x \in H_{\mathrm{cls}}(\kappa)\}$.
2. **General cardinal properties, ordinal containment, and small-cardinal evaluations**:
   monotonicity in `κ`, transitivity, downward closure under subsets, separation, binary
   intersections, and set differences, unconditional ordinal containment
   `α.toZFSet ∈ hereditarilyLT κ ↔ α < κ.ord` and foundation rank
   `(hereditarilyLT κ).rank = κ.ord`, exact evaluations at `0` and `1`
   (`hereditarilyLT 0 = ∅`, `hereditarilyLT 1 = {∅}`), and nontrivial positive and negative
   witnesses at `ℵ₀`.
3. **Structure of $H(\kappa)$ for regular infinite cardinals**:
   equivalence between `IsHereditarilyLT κ x` and the iterated-union transitive-closure size bound
   `(⋃ n : ℕ, ZFSet.sUnion^[n] x).card < κ`, automatic foundation-rank bound `x.rank < κ.ord` and
   class identity `(hereditarilyLT κ : ZFClass) = hereditarilyLTClass κ`, the `< κ`-sized subset
   criterion `x ∈ hereditarilyLT κ ↔ x ⊆ hereditarilyLT κ ∧ x.card < κ`, and closure of
   `hereditarilyLT κ` under `∅`, singletons, `insert`, binary unions, Kuratowski ordered pairs,
   unary unions `ZFSet.sUnion`, and `< κ`-indexed `range` and `⋃`.
4. **Von Neumann stage identifications and cardinalities**:
   equality `hereditarilyLT κ = vonNeumann κ.ord` whenever `κ` is a regular strong limit cardinal,
   yielding both `hereditarilyLT ℵ₀ = vonNeumann Ordinal.omega0` ($H(\aleph_0) = V_\omega$) with
   `(hereditarilyLT ℵ₀).card = ℵ₀` and `hereditarilyLT κ = vonNeumann κ.ord` with
   `(hereditarilyLT κ).card = κ` for strongly inaccessible cardinals `κ`.

## Main declarations

- `ZFSet.IsHereditarilyLT`, `ZFSet.isHereditarilyLT_def`, `ZFSet.isHereditarilyLT_iff`:
  hereditary `< κ` cardinality predicate on `ZFSet`.
- `ZFSet.hereditarilyLTClass`, `ZFSet.hereditarilyLTClass_def`, `ZFSet.mem_hereditarilyLTClass_iff`:
  the class $H_{\mathrm{cls}}(\kappa)$ of all sets of hereditary cardinality `< κ`.
- `ZFSet.hereditarilyLT`, `ZFSet.hereditarilyLT_def`, `ZFSet.mem_hereditarilyLT_iff`:
  the ZFC set $H(\kappa) = \{x \in V_{\mathrm{ord}(\kappa)} \mid x \in H_{\mathrm{cls}}(\kappa)\}$.
- `ZFSet.IsHereditarilyLT.mono`, `ZFSet.hereditarilyLTClass_mono`, `ZFSet.hereditarilyLT_mono`,
  `ZFSet.IsHereditarilyLT.of_mem`, `ZFSet.IsHereditarilyLT.of_subset`,
  `ZFSet.isTransitive_hereditarilyLT`: monotonicity, transitivity, and downward subset closure.
- `ZFSet.not_isHereditarilyLT_zero`, `ZFSet.hereditarilyLT_zero`,
  `ZFSet.isHereditarilyLT_one_iff`, `ZFSet.hereditarilyLT_one`: boundary evaluations at `0` and `1`.
- `ZFSet.toZFSet_mem_hereditarilyLT_iff`, `ZFSet.rank_hereditarilyLT`,
  `ZFSet.le_card_hereditarilyLT`: ordinal membership, exact foundation rank, and cardinal lower
  bound for `hereditarilyLT κ`.
- `ZFSet.isTransitiveClass_hereditarilyLTClass`,
  `ZFSet.isHereditarilyLT_iff_card_transitiveClosure_lt`,
  `ZFSet.isHereditarilyLT_iff_card_iUnion_iterate_sUnion_lt`: transitivity of
  `hereditarilyLTClass κ` and characterization of `IsHereditarilyLT κ x` for regular `κ` via
  `x.transitiveClosure.card < κ`.
- `ZFSet.IsHereditarilyLT.rank_lt_ord`, `ZFSet.mem_hereditarilyLT_iff_of_isRegular`,
  `ZFSet.coe_hereditarilyLT_eq_hereditarilyLTClass`,
  `ZFSet.mem_hereditarilyLT_iff_subset_and_card_lt`: regular-cardinal rank bound, set-sizedness of
  `hereditarilyLTClass κ`, and `< κ`-sized subset characterization.
- `ZFSet.hereditarilyLT_eq_vonNeumann_of_isRegular_of_isStrongLimit`,
  `ZFSet.hereditarilyLT_aleph0`, `ZFSet.card_hereditarilyLT_aleph0`,
  `ZFSet.hereditarilyLT_of_isInaccessible`, `ZFSet.card_hereditarilyLT_of_isInaccessible`:
  exact identifications $H(\aleph_0) = V_\omega$ and $H(\kappa) = V_{\mathrm{ord}(\kappa)}$ for
  strongly inaccessible `κ`, together with their cardinalities.
-/

@[expose] public section

universe u

open Cardinal Order Ordinal

namespace ZFSet

/-! ### Core definitions and basic API -/

section Defs

variable {κ μ : Cardinal.{u}} {x y : ZFSet.{u}}

/-- A ZFC set `x` has hereditary cardinality strictly less than `κ` if `x.card < κ` and every
element of `x` recursively has hereditary cardinality strictly less than `κ`. -/
def IsHereditarilyLT (κ : Cardinal.{u}) (x : ZFSet.{u}) : Prop :=
  x.Hereditarily fun y ↦ y.card < κ

/-- Definitional formula for `ZFSet.IsHereditarilyLT`. -/
theorem isHereditarilyLT_def (κ : Cardinal.{u}) (x : ZFSet.{u}) :
    IsHereditarilyLT κ x = x.Hereditarily (fun y ↦ y.card < κ) :=
  rfl

/-- Recursive unfolding of `ZFSet.IsHereditarilyLT`: `x` has hereditary cardinality `< κ` if and
only if `x.card < κ` and every `y ∈ x` has hereditary cardinality `< κ`. -/
theorem isHereditarilyLT_iff :
    IsHereditarilyLT κ x ↔ x.card < κ ∧ ∀ y ∈ x, IsHereditarilyLT κ y :=
  hereditarily_iff

/-- The class $H_{\mathrm{cls}}(\kappa)$ of all ZFC sets of hereditary cardinality strictly less
than `κ`. -/
def hereditarilyLTClass (κ : Cardinal.{u}) : ZFClass.{u} :=
  {x : ZFSet.{u} | IsHereditarilyLT κ x}

/-- Definitional formula for `ZFSet.hereditarilyLTClass`. -/
theorem hereditarilyLTClass_def (κ : Cardinal.{u}) :
    hereditarilyLTClass κ = {x : ZFSet.{u} | IsHereditarilyLT κ x} :=
  rfl

/-- Membership in `ZFSet.hereditarilyLTClass κ` is equivalent to `ZFSet.IsHereditarilyLT κ`. -/
@[simp, grind =]
theorem mem_hereditarilyLTClass_iff : x ∈ hereditarilyLTClass κ ↔ IsHereditarilyLT κ x :=
  Iff.rfl

/-- The ZFC set $H(\kappa)$ consisting of all sets of foundation rank `< κ.ord` and hereditary
cardinality `< κ`. When `κ` is a regular infinite cardinal, the rank bound holds automatically for
every set of hereditary cardinality `< κ`. -/
noncomputable def hereditarilyLT (κ : Cardinal.{u}) : ZFSet.{u} :=
  (vonNeumann κ.ord).sep (IsHereditarilyLT κ)

/-- Definitional formula for `ZFSet.hereditarilyLT`. -/
theorem hereditarilyLT_def (κ : Cardinal.{u}) :
    hereditarilyLT κ = (vonNeumann κ.ord).sep (IsHereditarilyLT κ) :=
  rfl

/-- A set belongs to `ZFSet.hereditarilyLT κ` if and only if its foundation rank is strictly below
`κ.ord` and its hereditary cardinality is strictly below `κ`. -/
@[simp, grind =]
theorem mem_hereditarilyLT_iff :
    x ∈ hereditarilyLT κ ↔ x.rank < κ.ord ∧ IsHereditarilyLT κ x := by
  rw [hereditarilyLT_def, mem_sep, mem_vonNeumann]

/-- As a class, `hereditarilyLT κ` is the intersection of `vonNeumann κ.ord` and
`hereditarilyLTClass κ`. -/
theorem coe_hereditarilyLT (κ : Cardinal.{u}) :
    (hereditarilyLT κ : ZFClass.{u}) =
      (vonNeumann κ.ord : ZFClass.{u}) ∩ hereditarilyLTClass κ := by
  ext z
  simp [mem_vonNeumann]

end Defs

/-! ### General cardinal properties, ordinal containment, and boundary evaluations -/

section GeneralProperties

variable {κ μ : Cardinal.{u}} {x y : ZFSet.{u}}

/-- Every set of hereditary cardinality `< κ` has cardinality `< κ`. -/
theorem IsHereditarilyLT.card_lt (hx : IsHereditarilyLT κ x) : x.card < κ :=
  hx.self

/-- If there exists a set of hereditary cardinality `< κ`, then `0 < κ`. -/
theorem IsHereditarilyLT.pos (hx : IsHereditarilyLT κ x) : 0 < κ :=
  (zero_le : 0 ≤ x.card).trans_lt hx.card_lt

/-- Every member of a set of hereditary cardinality `< κ` has hereditary cardinality `< κ`. -/
theorem IsHereditarilyLT.of_mem (hx : IsHereditarilyLT κ x) (hy : y ∈ x) : IsHereditarilyLT κ y :=
  hx.mem hy

/-- Downward subset closure of `ZFSet.IsHereditarilyLT`: every subset of a set of hereditary
cardinality `< κ` has hereditary cardinality `< κ`. -/
theorem IsHereditarilyLT.of_subset (hx : IsHereditarilyLT κ x) (hyx : y ⊆ x) :
    IsHereditarilyLT κ y :=
  isHereditarilyLT_iff.2 ⟨(card_mono hyx).trans_lt hx.card_lt, fun _ hz ↦ hx.of_mem (hyx hz)⟩

/-- Every subset of a transitive set of cardinality `< κ` has hereditary cardinality `< κ`. -/
theorem IsTransitive.isHereditarilyLT_of_subset {t : ZFSet.{u}} (ht : t.IsTransitive)
    (hcard : t.card < κ) (hxt : x ⊆ t) : IsHereditarilyLT κ x := by
  induction x using ZFSet.inductionOn with
  | h x ih =>
    exact isHereditarilyLT_iff.2
      ⟨(card_mono hxt).trans_lt hcard, fun z hz ↦ ih z hz (ht.subset_of_mem (hxt hz))⟩

/-- Monotonicity of `ZFSet.IsHereditarilyLT` in the cardinal bound. -/
theorem IsHereditarilyLT.mono (hκμ : κ ≤ μ) (hx : IsHereditarilyLT κ x) : IsHereditarilyLT μ x := by
  induction x using ZFSet.inductionOn with
  | h x ih =>
    exact isHereditarilyLT_iff.2 ⟨hx.card_lt.trans_le hκμ, fun z hz ↦ ih z hz (hx.of_mem hz)⟩

/-- Monotonicity of `ZFSet.hereditarilyLTClass` with respect to the cardinal bound. -/
@[gcongr]
theorem hereditarilyLTClass_mono (hκμ : κ ≤ μ) : hereditarilyLTClass κ ⊆ hereditarilyLTClass μ :=
  fun _ hx ↦ hx.mono hκμ

/-- Monotonicity of `ZFSet.hereditarilyLT` with respect to the cardinal bound. -/
@[gcongr]
theorem hereditarilyLT_mono (hκμ : κ ≤ μ) : hereditarilyLT κ ⊆ hereditarilyLT μ := by
  intro z hz
  obtain ⟨hrank, hcard⟩ := mem_hereditarilyLT_iff.1 hz
  exact mem_hereditarilyLT_iff.2 ⟨hrank.trans_le (ord_mono hκμ), hcard.mono hκμ⟩

/-- For every cardinal `κ`, `hereditarilyLTClass κ` is a transitive class. -/
theorem isTransitiveClass_hereditarilyLTClass (κ : Cardinal.{u}) :
    ZFClass.IsTransitiveClass (hereditarilyLTClass κ) :=
  fun _ hx _ hy ↦ hx.of_mem hy

/-- Transitivity of the class `hereditarilyLTClass κ`. -/
theorem mem_hereditarilyLTClass_of_mem (hx : x ∈ hereditarilyLTClass κ) (hy : y ∈ x) :
    y ∈ hereditarilyLTClass κ :=
  hx.of_mem hy

/-- Downward subset closure of the class `hereditarilyLTClass κ`. -/
theorem mem_hereditarilyLTClass_of_subset (hx : x ∈ hereditarilyLTClass κ) (hyx : y ⊆ x) :
    y ∈ hereditarilyLTClass κ :=
  hx.of_subset hyx

/-- `hereditarilyLT κ` is contained in stage `κ.ord` of the von Neumann hierarchy. -/
theorem hereditarilyLT_subset_vonNeumann (κ : Cardinal.{u}) :
    hereditarilyLT κ ⊆ vonNeumann κ.ord :=
  sep_subset

/-- As a class, `hereditarilyLT κ` is contained in `hereditarilyLTClass κ`. -/
theorem coe_hereditarilyLT_subset_hereditarilyLTClass (κ : Cardinal.{u}) :
    (hereditarilyLT κ : ZFClass.{u}) ⊆ hereditarilyLTClass κ :=
  fun _ hx ↦ (mem_hereditarilyLT_iff.1 hx).2

/-- For every cardinal `κ`, the set `hereditarilyLT κ` is transitive. -/
theorem isTransitive_hereditarilyLT (κ : Cardinal.{u}) : (hereditarilyLT κ).IsTransitive := by
  intro z hz w hw
  obtain ⟨hrank, hcard⟩ := mem_hereditarilyLT_iff.1 hz
  exact mem_hereditarilyLT_iff.2 ⟨(rank_lt_of_mem hw).trans hrank, hcard.of_mem hw⟩

/-- Transitivity of membership in `hereditarilyLT κ`. -/
theorem mem_hereditarilyLT_of_mem (hx : x ∈ hereditarilyLT κ) (hy : y ∈ x) :
    y ∈ hereditarilyLT κ :=
  isTransitive_hereditarilyLT κ x hx hy

/-- Downward subset closure of `hereditarilyLT κ` for an arbitrary cardinal `κ`. -/
theorem mem_hereditarilyLT_of_subset (hx : x ∈ hereditarilyLT κ) (hyx : y ⊆ x) :
    y ∈ hereditarilyLT κ := by
  obtain ⟨hrank, hcard⟩ := mem_hereditarilyLT_iff.1 hx
  exact mem_hereditarilyLT_iff.2 ⟨(rank_mono hyx).trans_lt hrank, hcard.of_subset hyx⟩

/-- Separation preserves membership in `hereditarilyLT κ` for every cardinal `κ`. -/
theorem sep_mem_hereditarilyLT (p : ZFSet.{u} → Prop) (hx : x ∈ hereditarilyLT κ) :
    x.sep p ∈ hereditarilyLT κ :=
  mem_hereditarilyLT_of_subset hx sep_subset

/-- Binary intersection preserves membership in `hereditarilyLT κ` in the left argument. -/
theorem inter_mem_hereditarilyLT_left (hx : x ∈ hereditarilyLT κ) :
    x ∩ y ∈ hereditarilyLT κ :=
  mem_hereditarilyLT_of_subset hx fun _ hz ↦ (mem_inter.1 hz).1

/-- Binary intersection preserves membership in `hereditarilyLT κ` in the right argument. -/
theorem inter_mem_hereditarilyLT_right (hy : y ∈ hereditarilyLT κ) :
    x ∩ y ∈ hereditarilyLT κ :=
  mem_hereditarilyLT_of_subset hy fun _ hz ↦ (mem_inter.1 hz).2

/-- Set difference preserves membership in `hereditarilyLT κ` in the first argument. -/
theorem sdiff_mem_hereditarilyLT (hx : x ∈ hereditarilyLT κ) :
    x \ y ∈ hereditarilyLT κ :=
  mem_hereditarilyLT_of_subset hx fun _ hz ↦ (mem_sdiff.1 hz).1

/-- The empty set has hereditary cardinality `< κ` if and only if `0 < κ`. -/
@[simp]
theorem isHereditarilyLT_empty_iff : IsHereditarilyLT κ ∅ ↔ 0 < κ := by
  rw [isHereditarilyLT_iff]
  simp

/-- The empty set belongs to `hereditarilyLT κ` if and only if `0 < κ`. -/
theorem empty_mem_hereditarilyLT_iff : ∅ ∈ hereditarilyLT κ ↔ 0 < κ := by
  simp [lt_ord]

/-- No set has hereditary cardinality strictly less than `0`. -/
@[simp]
theorem not_isHereditarilyLT_zero (x : ZFSet.{u}) : ¬ IsHereditarilyLT 0 x :=
  fun hx ↦ (zero_le : 0 ≤ x.card).not_gt hx.card_lt

/-- The class $H_{\mathrm{cls}}(0)$ is empty. -/
@[simp]
theorem hereditarilyLTClass_zero : hereditarilyLTClass (0 : Cardinal.{u}) = ∅ :=
  Set.eq_empty_of_forall_notMem not_isHereditarilyLT_zero

/-- At cardinal `0`, $H(0) = \emptyset$. -/
@[simp]
theorem hereditarilyLT_zero : hereditarilyLT (0 : Cardinal.{u}) = ∅ := by
  ext z
  simp

/-- A set has hereditary cardinality strictly less than `1` if and only if it is empty. -/
@[simp]
theorem isHereditarilyLT_one_iff : IsHereditarilyLT 1 x ↔ x = ∅ := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · by_contra hne
    obtain ⟨z, hz⟩ := (eq_empty_or_nonempty x).resolve_left hne
    have hle : (1 : Cardinal.{u}) ≤ x.card := by
      rw [← card_singleton (x := z)]
      exact card_mono fun w hw ↦ mem_singleton.1 hw ▸ hz
    exact hle.not_gt hx.card_lt
  · rintro rfl
    simp

/-- The class $H_{\mathrm{cls}}(1)$ consists solely of the empty set. -/
@[simp]
theorem hereditarilyLTClass_one : hereditarilyLTClass (1 : Cardinal.{u}) = ({∅} : ZFSet.{u}) := by
  ext z
  simp

/-- At cardinal `1`, $H(1) = \{\emptyset\}$. -/
@[simp]
theorem hereditarilyLT_one : hereditarilyLT (1 : Cardinal.{u}) = {∅} := by
  ext z
  simp +contextual [ord_one]

/-- A von Neumann ordinal `α.toZFSet` has hereditary cardinality `< κ` if and only if `α < κ.ord`.
-/
@[simp]
theorem isHereditarilyLT_toZFSet_iff {α : Ordinal.{u}} :
    IsHereditarilyLT κ α.toZFSet ↔ α < κ.ord := by
  refine ⟨fun h ↦ lt_ord.2 (by simpa using h.card_lt), fun h ↦ ?_⟩
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    refine isHereditarilyLT_iff.2 ⟨by simpa using lt_ord.1 h, fun z hz ↦ ?_⟩
    obtain ⟨β, hβα, rfl⟩ := mem_toZFSet_iff.1 hz
    exact ih β hβα (hβα.trans h)

/-- A von Neumann ordinal `α.toZFSet` belongs to `hereditarilyLT κ` if and only if `α < κ.ord`. -/
theorem toZFSet_mem_hereditarilyLT_iff {α : Ordinal.{u}} :
    α.toZFSet ∈ hereditarilyLT κ ↔ α < κ.ord := by
  simp

/-- Every von Neumann ordinal `α < κ.ord` belongs to `hereditarilyLT κ`. -/
theorem toZFSet_mem_hereditarilyLT {α : Ordinal.{u}} (hα : α < κ.ord) :
    α.toZFSet ∈ hereditarilyLT κ :=
  toZFSet_mem_hereditarilyLT_iff.2 hα

/-- The initial von Neumann ordinal `κ.ord.toZFSet` is a subset of `hereditarilyLT κ`. -/
theorem ord_toZFSet_subset_hereditarilyLT (κ : Cardinal.{u}) :
    κ.ord.toZFSet ⊆ hereditarilyLT κ := by
  intro z hz
  obtain ⟨α, hα, rfl⟩ := mem_toZFSet_iff.1 hz
  exact toZFSet_mem_hereditarilyLT hα

/-- The initial von Neumann ordinal `κ.ord.toZFSet` does not have hereditary cardinality `< κ`. -/
theorem not_isHereditarilyLT_ord_toZFSet (κ : Cardinal.{u}) :
    ¬ IsHereditarilyLT κ κ.ord.toZFSet := by
  simp

/-- The initial von Neumann ordinal `κ.ord.toZFSet` does not belong to `hereditarilyLT κ`. -/
theorem ord_toZFSet_notMem_hereditarilyLT (κ : Cardinal.{u}) :
    κ.ord.toZFSet ∉ hereditarilyLT κ := by
  simp

/-- For every cardinal `κ`, the foundation rank of `hereditarilyLT κ` equals `κ.ord`. -/
@[simp]
theorem rank_hereditarilyLT (κ : Cardinal.{u}) : (hereditarilyLT κ).rank = κ.ord := by
  refine le_antisymm ?_ (le_of_forall_lt fun α hα ↦ ?_)
  · simpa using rank_mono (hereditarilyLT_subset_vonNeumann κ)
  · simpa using rank_lt_of_mem (toZFSet_mem_hereditarilyLT hα)

/-- For every cardinal `κ`, `hereditarilyLT κ` has cardinality at least `κ`. -/
theorem le_card_hereditarilyLT (κ : Cardinal.{u}) : κ ≤ (hereditarilyLT κ).card := by
  simpa using card_mono (ord_toZFSet_subset_hereditarilyLT κ)

/-- Positive witness: `∅` belongs to `hereditarilyLT ℵ₀`. -/
theorem empty_mem_hereditarilyLT_aleph0 : (∅ : ZFSet.{u}) ∈ hereditarilyLT (ℵ₀ : Cardinal.{u}) :=
  empty_mem_hereditarilyLT_iff.2 aleph0_pos

/-- Nonempty positive witness: `{∅}` belongs to `hereditarilyLT ℵ₀`. -/
theorem singleton_empty_mem_hereditarilyLT_aleph0 :
    ({∅} : ZFSet.{u}) ∈ hereditarilyLT (ℵ₀ : Cardinal.{u}) := by
  have h : ((0 : Ordinal.{u}) + 1).toZFSet ∈ hereditarilyLT (ℵ₀ : Cardinal.{u}) :=
    toZFSet_mem_hereditarilyLT (by simp [ord_aleph0])
  rwa [Ordinal.toZFSet_add_one, Ordinal.toZFSet_zero, insert_empty_eq] at h

/-- Negative witness: the infinite von Neumann ordinal `ω` does not have hereditary cardinality
`< ℵ₀`. -/
theorem not_isHereditarilyLT_aleph0_omega0 :
    ¬ IsHereditarilyLT (ℵ₀ : Cardinal.{u}) (Ordinal.omega0 : Ordinal.{u}).toZFSet := by
  simp [ord_aleph0]

/-- Negative witness: the infinite von Neumann ordinal `ω` does not belong to `hereditarilyLT ℵ₀`.
-/
theorem omega0_toZFSet_notMem_hereditarilyLT_aleph0 :
    (Ordinal.omega0 : Ordinal.{u}).toZFSet ∉ hereditarilyLT (ℵ₀ : Cardinal.{u}) := by
  simp [ord_aleph0]

/-- Non-vacuity witness: there exists a nonempty ZFC set of hereditary cardinality `< ℵ₀`. -/
theorem exists_nonempty_isHereditarilyLT_aleph0 :
    ∃ x : ZFSet.{u}, x.Nonempty ∧ IsHereditarilyLT (ℵ₀ : Cardinal.{u}) x :=
  ⟨{∅}, singleton_nonempty ∅,
    (mem_hereditarilyLT_iff.1 singleton_empty_mem_hereditarilyLT_aleph0).2⟩

/-- Non-tautology witness: there exists a ZFC set that does not have hereditary cardinality `< ℵ₀`.
-/
theorem exists_not_isHereditarilyLT_aleph0 :
    ∃ x : ZFSet.{u}, ¬ IsHereditarilyLT (ℵ₀ : Cardinal.{u}) x :=
  ⟨(Ordinal.omega0 : Ordinal.{u}).toZFSet, not_isHereditarilyLT_aleph0_omega0⟩

end GeneralProperties

/-! ### Regular infinite cardinals -/

section RegularCardinals

variable {κ : Cardinal.{u}} {x y : ZFSet.{u}}

private lemma mk_shrink_eq_card (x : ZFSet.{u}) : #(Shrink.{u} x) = x.card :=
  rfl

/-- For a regular infinite cardinal `κ`, a set `x` has hereditary cardinality `< κ` if and only if
its transitive closure `x.transitiveClosure` has cardinality `< κ`. -/
theorem isHereditarilyLT_iff_card_transitiveClosure_lt (hκ : κ.IsRegular) :
    IsHereditarilyLT κ x ↔ x.transitiveClosure.card < κ := by
  refine ⟨fun hx ↦ ?_, fun hcard ↦ ?_⟩
  · induction x using ZFSet.inductionOn with
    | h x ih =>
      let g : Shrink.{u} x → ZFSet.{u} :=
        fun i ↦ ((equivShrink.{u} x).symm i).val.transitiveClosure
      have heq : (⋃ y : x, y.val.transitiveClosure) = ⋃ i, g i := by
        ext z
        simp only [mem_iUnion, g]
        exact ⟨fun ⟨y, hy⟩ ↦ ⟨equivShrink.{u} x y, by simpa using hy⟩,
          fun ⟨i, hi⟩ ↦ ⟨(equivShrink.{u} x).symm i, hi⟩⟩
      have hsum : (Cardinal.sum fun i ↦ (g i).card) < κ :=
        sum_lt_of_isRegular hκ (mk_shrink_eq_card x ▸ hx.card_lt) fun i ↦
          ih _ ((equivShrink.{u} x).symm i).property (hx.of_mem
              ((equivShrink.{u} x).symm i).property)
      have hiUnion : (⋃ i, g i).card < κ :=
        (Cardinal.lift_id _ ▸ lift_card_iUnion_le_sum_card.{u, u} (f := g)).trans_lt hsum
      rw [transitiveClosure_eq_self_union_iUnion, heq]
      exact card_union_le.trans_lt (add_lt_of_lt hκ.aleph0_le hx.card_lt hiUnion)
  · exact (isTransitive_transitiveClosure x).isHereditarilyLT_of_subset hcard
      (subset_transitiveClosure x)

/-- For a regular infinite cardinal `κ`, a set `x` has hereditary cardinality `< κ` if and only if
its iterated-union transitive closure `⋃ n : ℕ, ZFSet.sUnion^[n] x` has cardinality `< κ`. -/
theorem isHereditarilyLT_iff_card_iUnion_iterate_sUnion_lt (hκ : κ.IsRegular) :
    IsHereditarilyLT κ x ↔ (ZFSet.iUnion fun n : ℕ ↦ ZFSet.sUnion^[n] x).card < κ := by
  rw [← transitiveClosure_eq_iUnion_iterate_sUnion]
  exact isHereditarilyLT_iff_card_transitiveClosure_lt hκ

/-- For a regular infinite cardinal `κ`, every set of hereditary cardinality `< κ` has foundation
rank strictly less than `κ.ord`. -/
theorem IsHereditarilyLT.rank_lt_ord (hκ : κ.IsRegular) (hx : IsHereditarilyLT κ x) :
    x.rank < κ.ord := by
  induction x using ZFSet.inductionOn with
  | h x ih =>
    let f : Shrink.{u} x → Ordinal.{u} :=
      fun i ↦ Order.succ (((equivShrink.{u} x).symm i).val.rank)
    have hle : x.rank ≤ ⨆ i, f i := by
      refine rank_le_iff.2 fun y hy ↦ ?_
      have hlt : y.rank < f (equivShrink.{u} x ⟨y, hy⟩) := by
        simp [f]
      exact hlt.trans_le (Ordinal.le_iSup f (equivShrink.{u} x ⟨y, hy⟩))
    refine hle.trans_lt (Ordinal.iSup_lt_of_lt_cof ?_ fun i ↦ ?_)
    · rw [hκ.cof_ord, mk_shrink_eq_card]
      exact hx.card_lt
    · exact (isSuccLimit_ord hκ.aleph0_le).succ_lt
        (ih _ ((equivShrink.{u} x).symm i).property (hx.of_mem
            ((equivShrink.{u} x).symm i).property))

/-- For a regular infinite cardinal `κ`, membership in `hereditarilyLT κ` is equivalent to
`IsHereditarilyLT κ` without an auxiliary rank hypothesis. -/
theorem mem_hereditarilyLT_iff_of_isRegular (hκ : κ.IsRegular) :
    x ∈ hereditarilyLT κ ↔ IsHereditarilyLT κ x :=
  ⟨fun hx ↦ (mem_hereditarilyLT_iff.1 hx).2,
    fun hx ↦ mem_hereditarilyLT_iff.2 ⟨hx.rank_lt_ord hκ, hx⟩⟩

/-- For a regular infinite cardinal `κ`, the set `hereditarilyLT κ` represents the entire class
`hereditarilyLTClass κ`. -/
theorem coe_hereditarilyLT_eq_hereditarilyLTClass (hκ : κ.IsRegular) :
    (hereditarilyLT κ : ZFClass.{u}) = hereditarilyLTClass κ :=
  Set.ext fun _ ↦ mem_hereditarilyLT_iff_of_isRegular hκ

/-- For a regular infinite cardinal `κ`, the class `hereditarilyLTClass κ` is set-sized. -/
theorem hereditarilyLTClass_cmem_univ (hκ : κ.IsRegular) :
    ZFClass.CMem (hereditarilyLTClass κ) (.univ : ZFClass.{u}) :=
  ZFClass.cmem_univ.2 ⟨hereditarilyLT κ, coe_hereditarilyLT_eq_hereditarilyLTClass hκ⟩

/-- For a regular infinite cardinal `κ`, a set `x` belongs to `hereditarilyLT κ` if and only if
`x ⊆ hereditarilyLT κ` and `x.card < κ`. -/
theorem mem_hereditarilyLT_iff_subset_and_card_lt (hκ : κ.IsRegular) :
    x ∈ hereditarilyLT κ ↔ x ⊆ hereditarilyLT κ ∧ x.card < κ := by
  rw [mem_hereditarilyLT_iff_of_isRegular hκ, isHereditarilyLT_iff, and_comm]
  exact and_congr_left' (forall₂_congr fun _ _ ↦ (mem_hereditarilyLT_iff_of_isRegular hκ).symm)

/-- For a regular infinite cardinal `κ`, every subset of `hereditarilyLT κ` of cardinality `< κ` is
an element of `hereditarilyLT κ`. -/
theorem mem_hereditarilyLT_of_subset_of_card_lt (hκ : κ.IsRegular)
    (hsub : x ⊆ hereditarilyLT κ) (hcard : x.card < κ) : x ∈ hereditarilyLT κ :=
  (mem_hereditarilyLT_iff_subset_and_card_lt hκ).2 ⟨hsub, hcard⟩

/-- For a regular infinite cardinal `κ`, the empty set belongs to `hereditarilyLT κ`. -/
theorem empty_mem_hereditarilyLT_of_isRegular (hκ : κ.IsRegular) :
    (∅ : ZFSet.{u}) ∈ hereditarilyLT κ :=
  empty_mem_hereditarilyLT_iff.2 hκ.pos

/-- For a regular infinite cardinal `κ`, `{x} ∈ hereditarilyLT κ` if and only if
`x ∈ hereditarilyLT κ`. -/
theorem singleton_mem_hereditarilyLT_iff (hκ : κ.IsRegular) :
    {x} ∈ hereditarilyLT κ ↔ x ∈ hereditarilyLT κ := by
  refine ⟨fun hx ↦ mem_hereditarilyLT_of_mem hx (mem_singleton.2 rfl), fun hx ↦ ?_⟩
  refine mem_hereditarilyLT_of_subset_of_card_lt hκ (fun z hz ↦ ?_) ?_
  · exact mem_singleton.1 hz ▸ hx
  · rw [card_singleton]
    exact hκ.nat_lt 1

/-- Closure of `hereditarilyLT κ` under singletons for regular `κ`. -/
theorem singleton_mem_hereditarilyLT (hκ : κ.IsRegular) (hx : x ∈ hereditarilyLT κ) :
    {x} ∈ hereditarilyLT κ :=
  (singleton_mem_hereditarilyLT_iff hκ).2 hx

/-- For a regular infinite cardinal `κ`, `insert x y ∈ hereditarilyLT κ` if and only if both `x`
and `y` belong to `hereditarilyLT κ`. -/
theorem insert_mem_hereditarilyLT_iff (hκ : κ.IsRegular) :
    insert x y ∈ hereditarilyLT κ ↔ x ∈ hereditarilyLT κ ∧ y ∈ hereditarilyLT κ := by
  refine ⟨fun hxy ↦ ⟨mem_hereditarilyLT_of_mem hxy (mem_insert x y),
      mem_hereditarilyLT_of_subset hxy fun _ hz ↦ mem_insert_of_mem x hz⟩, ?_⟩
  rintro ⟨hx, hy⟩
  refine mem_hereditarilyLT_of_subset_of_card_lt hκ (fun z hz ↦ ?_) ?_
  · rcases mem_insert_iff.1 hz with rfl | hzy
    · exact hx
    · exact mem_hereditarilyLT_of_mem hy hzy
  · exact card_insert_le.trans_lt
      (add_lt_of_lt hκ.aleph0_le (mem_hereditarilyLT_iff.1 hy).2.card_lt (hκ.nat_lt 1))

/-- Closure of `hereditarilyLT κ` under `insert` for regular `κ`. -/
theorem insert_mem_hereditarilyLT (hκ : κ.IsRegular) (hx : x ∈ hereditarilyLT κ)
    (hy : y ∈ hereditarilyLT κ) : insert x y ∈ hereditarilyLT κ :=
  (insert_mem_hereditarilyLT_iff hκ).2 ⟨hx, hy⟩

/-- For a regular infinite cardinal `κ`, `x ∪ y ∈ hereditarilyLT κ` if and only if both `x` and `y`
belong to `hereditarilyLT κ`. -/
theorem union_mem_hereditarilyLT_iff (hκ : κ.IsRegular) :
    x ∪ y ∈ hereditarilyLT κ ↔ x ∈ hereditarilyLT κ ∧ y ∈ hereditarilyLT κ := by
  refine ⟨fun hxy ↦ ⟨mem_hereditarilyLT_of_subset hxy fun _ hz ↦ mem_union.2 (Or.inl hz),
      mem_hereditarilyLT_of_subset hxy fun _ hz ↦ mem_union.2 (Or.inr hz)⟩, ?_⟩
  rintro ⟨hx, hy⟩
  refine mem_hereditarilyLT_of_subset_of_card_lt hκ (fun z hz ↦ ?_) ?_
  · rcases mem_union.1 hz with hzx | hzy
    · exact mem_hereditarilyLT_of_mem hx hzx
    · exact mem_hereditarilyLT_of_mem hy hzy
  · exact card_union_le.trans_lt (add_lt_of_lt hκ.aleph0_le
      (mem_hereditarilyLT_iff.1 hx).2.card_lt (mem_hereditarilyLT_iff.1 hy).2.card_lt)

/-- Closure of `hereditarilyLT κ` under binary union for regular `κ`. -/
theorem union_mem_hereditarilyLT (hκ : κ.IsRegular) (hx : x ∈ hereditarilyLT κ)
    (hy : y ∈ hereditarilyLT κ) : x ∪ y ∈ hereditarilyLT κ :=
  (union_mem_hereditarilyLT_iff hκ).2 ⟨hx, hy⟩

/-- For a regular infinite cardinal `κ`, the Kuratowski ordered pair `pair x y` belongs to
`hereditarilyLT κ` if and only if both `x` and `y` belong to `hereditarilyLT κ`. -/
theorem pair_mem_hereditarilyLT_iff (hκ : κ.IsRegular) :
    pair x y ∈ hereditarilyLT κ ↔ x ∈ hereditarilyLT κ ∧ y ∈ hereditarilyLT κ := by
  rw [pair, insert_mem_hereditarilyLT_iff hκ, singleton_mem_hereditarilyLT_iff hκ,
    singleton_mem_hereditarilyLT_iff hκ, insert_mem_hereditarilyLT_iff hκ,
    singleton_mem_hereditarilyLT_iff hκ]
  tauto

/-- Closure of `hereditarilyLT κ` under Kuratowski ordered pairs for regular `κ`. -/
theorem pair_mem_hereditarilyLT (hκ : κ.IsRegular) (hx : x ∈ hereditarilyLT κ)
    (hy : y ∈ hereditarilyLT κ) : pair x y ∈ hereditarilyLT κ :=
  (pair_mem_hereditarilyLT_iff hκ).2 ⟨hx, hy⟩

/-- Closure of `hereditarilyLT κ` under unary union `⋃₀` for regular `κ`. -/
theorem sUnion_mem_hereditarilyLT (hκ : κ.IsRegular) (hx : x ∈ hereditarilyLT κ) :
    ⋃₀ x ∈ hereditarilyLT κ := by
  have hx' : IsHereditarilyLT κ x := (mem_hereditarilyLT_iff.1 hx).2
  refine mem_hereditarilyLT_of_subset_of_card_lt hκ (fun z hz ↦ ?_) ?_
  · obtain ⟨w, hwx, hzw⟩ := mem_sUnion.1 hz
    exact mem_hereditarilyLT_of_mem (mem_hereditarilyLT_of_mem hx hwx) hzw
  · have heq : ⋃₀ x = ⋃ i : Shrink.{u} x, ((equivShrink.{u} x).symm i).val := by
      ext z
      simp only [mem_sUnion, mem_iUnion]
      exact ⟨fun ⟨w, hwx, hzw⟩ ↦ ⟨equivShrink.{u} x ⟨w, hwx⟩, by simpa using hzw⟩,
        fun ⟨i, hi⟩ ↦ ⟨((equivShrink.{u} x).symm i).val, ((equivShrink.{u} x).symm i).property, hi⟩⟩
    rw [heq]
    exact (Cardinal.lift_id _ ▸ lift_card_iUnion_le_sum_card.{u, u}).trans_lt <|
      sum_lt_of_isRegular hκ (mk_shrink_eq_card x ▸ hx'.card_lt) fun i ↦
        (hx'.of_mem ((equivShrink.{u} x).symm i).property).card_lt

/-- Closure of `hereditarilyLT κ` under `< κ`-sized `ZFSet.range` families for regular `κ`. -/
theorem range_mem_hereditarilyLT {α : Type*} [Small.{u} α] {f : α → ZFSet.{u}}
    (hκ : κ.IsRegular) (hα : #(Shrink.{u} α) < κ) (hf : ∀ a, f a ∈ hereditarilyLT κ) :
    range f ∈ hereditarilyLT κ := by
  refine mem_hereditarilyLT_of_subset_of_card_lt hκ ?_ ?_
  · intro z hz
    obtain ⟨a, rfl⟩ := mem_range.1 hz
    exact hf a
  · have hrange : range f = range (f ∘ (equivShrink.{u} α).symm) := by
      ext z
      simp only [mem_range, Function.comp_apply]
      exact ⟨fun ⟨a, ha⟩ ↦ ⟨equivShrink.{u} α a, by simpa using ha⟩, fun ⟨i, hi⟩ ↦ ⟨_, hi⟩⟩
    have hcard : (range (f ∘ (equivShrink.{u} α).symm)).card ≤ #(Shrink.{u} α) := by
      simpa using lift_card_range_le.{u, u} (f := f ∘ (equivShrink.{u} α).symm)
    rw [hrange]
    exact hcard.trans_lt hα

/-- Closure of `hereditarilyLT κ` under `< κ`-sized indexed unions `⋃` for regular `κ`. -/
theorem iUnion_mem_hereditarilyLT {α : Type*} [Small.{u} α] {f : α → ZFSet.{u}}
    (hκ : κ.IsRegular) (hα : #(Shrink.{u} α) < κ) (hf : ∀ a, f a ∈ hereditarilyLT κ) :
    (⋃ a, f a) ∈ hereditarilyLT κ :=
  sUnion_mem_hereditarilyLT hκ (range_mem_hereditarilyLT hκ hα hf)

end RegularCardinals

/-! ### Exact identifications: $H(\aleph_0) = V_\omega$ and inaccessible $H(\kappa)$ -/

section VonNeumannIdentifications

variable {κ : Cardinal.{u}} {x : ZFSet.{u}}

/-- When `κ` is a regular strong limit cardinal, `hereditarilyLT κ` is closed under `powerset`. -/
theorem powerset_mem_hereditarilyLT (hreg : κ.IsRegular) (hlim : κ.IsStrongLimit)
    (hx : x ∈ hereditarilyLT κ) : powerset x ∈ hereditarilyLT κ := by
  refine mem_hereditarilyLT_of_subset_of_card_lt hreg (fun z hz ↦ ?_) ?_
  · exact mem_hereditarilyLT_of_subset hx (mem_powerset.1 hz)
  · rw [card_powerset]
    exact hlim.isStrongPrelimit (mem_hereditarilyLT_iff.1 hx).2.card_lt

/-- When `κ` is a regular strong limit cardinal, every von Neumann stage `vonNeumann α` with
`α < κ.ord` belongs to `hereditarilyLT κ`. -/
theorem vonNeumann_mem_hereditarilyLT {α : Ordinal.{u}} (hreg : κ.IsRegular)
    (hlim : κ.IsStrongLimit) (hα : α < κ.ord) : vonNeumann α ∈ hereditarilyLT κ := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    rw [vonNeumann_zero]
    exact empty_mem_hereditarilyLT_of_isRegular hreg
  | add_one β ih =>
    rw [vonNeumann_add_one]
    exact powerset_mem_hereditarilyLT hreg hlim (ih ((lt_add_of_pos_right β zero_lt_one).trans hα))
  | limit β hβ ih =>
    rw [vonNeumann_of_isSuccPrelimit hβ.isSuccPrelimit]
    have hshrink : #(Shrink.{u} (Set.Iio β)) < κ := by
      have heq : #(Shrink.{u} (Set.Iio β)) = β.card := by
        rw [← Cardinal.lift_inj.{u, u + 1}, lift_mk_shrink'', cardinalMk_Iio]
      exact heq ▸ lt_ord.1 hα
    exact iUnion_mem_hereditarilyLT hreg hshrink fun γ ↦ ih γ.val γ.property (γ.property.trans hα)

/-- If `κ` is a regular strong limit cardinal, then `hereditarilyLT κ` coincides with stage
`κ.ord` of the von Neumann hierarchy. -/
theorem hereditarilyLT_eq_vonNeumann_of_isRegular_of_isStrongLimit (hreg : κ.IsRegular)
    (hlim : κ.IsStrongLimit) : hereditarilyLT κ = vonNeumann κ.ord := by
  refine subset_antisymm (hereditarilyLT_subset_vonNeumann κ) fun z hz ↦ ?_
  have hsucc : Order.succ z.rank < κ.ord :=
    (isSuccLimit_ord hreg.aleph0_le).succ_lt (mem_vonNeumann.1 hz)
  exact mem_hereditarilyLT_of_mem
    (vonNeumann_mem_hereditarilyLT hreg hlim hsucc) (mem_vonNeumann_succ z)

/-- The hereditarily finite sets coincide with stage `ω` of the von Neumann hierarchy:
$H(\aleph_0) = V_\omega$. -/
theorem hereditarilyLT_aleph0 :
    hereditarilyLT (ℵ₀ : Cardinal.{u}) = vonNeumann Ordinal.omega0 := by
  simpa [ord_aleph0] using
    hereditarilyLT_eq_vonNeumann_of_isRegular_of_isStrongLimit
      (isRegular_aleph0 : (ℵ₀ : Cardinal.{u}).IsRegular) isStrongLimit_aleph0

/-- As a class, `hereditarilyLTClass ℵ₀` coincides with `vonNeumann Ordinal.omega0`. -/
theorem hereditarilyLTClass_aleph0 :
    hereditarilyLTClass (ℵ₀ : Cardinal.{u}) = (vonNeumann Ordinal.omega0 : ZFClass.{u}) := by
  rw [← coe_hereditarilyLT_eq_hereditarilyLTClass isRegular_aleph0, hereditarilyLT_aleph0]

/-- The set $H(\aleph_0)$ of hereditarily finite sets has cardinality `ℵ₀`. -/
@[simp]
theorem card_hereditarilyLT_aleph0 : (hereditarilyLT (ℵ₀ : Cardinal.{u})).card = ℵ₀ := by
  rw [hereditarilyLT_aleph0, card_vonNeumann, preBeth_omega]

/-- If `κ` is a strongly inaccessible cardinal, then $H(\kappa) = V_{\mathrm{ord}(\kappa)}$. -/
theorem hereditarilyLT_of_isInaccessible (hκ : κ.IsInaccessible) :
    hereditarilyLT κ = vonNeumann κ.ord :=
  hereditarilyLT_eq_vonNeumann_of_isRegular_of_isStrongLimit hκ.isRegular hκ.isStrongLimit

/-- If `κ` is a strongly inaccessible cardinal, then the class $H_{\mathrm{cls}}(\kappa)$ coincides
with $V_{\mathrm{ord}(\kappa)}$. -/
theorem hereditarilyLTClass_of_isInaccessible (hκ : κ.IsInaccessible) :
    hereditarilyLTClass κ = (vonNeumann κ.ord : ZFClass.{u}) := by
  rw [← coe_hereditarilyLT_eq_hereditarilyLTClass hκ.isRegular,
    hereditarilyLT_of_isInaccessible hκ]

/-- If `κ` is a strongly inaccessible cardinal, then $H(\kappa)$ has cardinality `κ`. -/
theorem card_hereditarilyLT_of_isInaccessible (hκ : κ.IsInaccessible) :
    (hereditarilyLT κ).card = κ := by
  rw [hereditarilyLT_of_isInaccessible hκ, card_vonNeumann, hκ.preBeth_ord]

end VonNeumannIdentifications

end ZFSet
