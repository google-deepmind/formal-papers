module

public import PaperLib.Dynamics.OrbitEquivalence.BorelEquivalence
public import Mathlib.Basic.PEquiv
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Borel Equivalence Relations, Bounded-to-One Maps, and Borel Graphs

This module develops foundational descriptive combinatorics and invariant descriptive set theory
infrastructure on canonical `Setoid`, `Function`, `SimpleGraph`, and `PartialEquiv` carriers,
building directly on `TauCeti.SetTheory.Descriptive.BorelReducibility`,
`TauCeti.SetTheory.Descriptive.EZero`, and
`PaperLib.Dynamics.OrbitEquivalence.BorelEquivalence`:

1. **Borel, finite, countable, and hyperfinite equivalence relations (`Setoid`)**:
   `Setoid.IsBorel`, `Setoid.IsFiniteBorel`, `Setoid.IsCountableBorel`,
   `Setoid.HasFiniteBorelExhaustion`, and `Setoid.IsHyperfiniteBorel`, together with pullback
   along `Setoid.BorelReducible`, the smoothness-to-Borel bridge (`Setoid.IsSmooth.isBorel`),
   subtype restriction, exhaustion hierarchy implications, and verification that Cantor eventual
   equality `TauCeti.eZero` is countable Borel and hyperfinite Borel.
2. **Bounded-to-one functions (`Function`)**:
   `Function.IsBoundedToOne` (`k`-to-one fiber bound `(f ⁻¹' {y}).encard ≤ k`), equivalence with
   finite fibers of `Set.ncard ≤ k`, monotonicity in `k`, identity and injective `1`-to-one rules,
   and multiplicative fiber bounds under composition (`Function.IsBoundedToOne.comp`).
3. **Borel simple graphs and Borel partial bijections (`SimpleGraph`, `PartialEquiv`)**:
   `SimpleGraph.IsBorelGraph`, `SimpleGraph.IsLocallyFiniteBorelGraph`,
   `SimpleGraph.HasBoundedDegree`, `SimpleGraph.IsHyperfiniteBorelGraph`, and
   `SimpleGraph.IsBorelPartialBijection` on `PartialEquiv X X`, with symmetry, graph measurability
   (`Set.graphOn`), and canonical partial-equivalence conversion (`PartialEquiv.toPEquiv`).
4. **Domain-authentic witnesses (`Descriptive`)**:
   explicit positive and negative witnesses on `ℕ`, `ℤ`, and Cantor space `ℕ → Bool`
   (`Descriptive.paritySetoid`, `Descriptive.matchingGraph`, `Descriptive.parityGraph`,
   `Descriptive.intSingleEdgeGraph`).

## Main declarations

- `Setoid.IsBorel`, `Setoid.IsFiniteBorel`, `Setoid.IsCountableBorel`,
  `Setoid.HasFiniteBorelExhaustion`, `Setoid.IsHyperfiniteBorel`: Borel, finite, countable, and
  hyperfinite equivalence relations on measurable spaces.
- `Setoid.IsSmooth.isBorel`, `Setoid.BorelReducible.isBorel`,
  `Setoid.IsFiniteBorel.isCountableBorel`, `Setoid.IsFiniteBorel.isHyperfiniteBorel`,
  `Setoid.HasFiniteBorelExhaustion.isCountableBorel`,
  `Setoid.IsHyperfiniteBorel.isCountableBorel`, `Setoid.isBorel_eZero`,
  `Setoid.isHyperfiniteBorel_eZero`: hierarchy implications and `E₀` witnesses.
- `Function.IsBoundedToOne`, `Function.isBoundedToOne_iff_finite_ncard_le`,
  `Function.Injective.isBoundedToOne_one`, `Function.IsBoundedToOne.comp`: `k`-to-one maps and
  composition closure.
- `SimpleGraph.IsBorelGraph`, `SimpleGraph.IsLocallyFiniteBorelGraph`,
  `SimpleGraph.HasBoundedDegree`, `SimpleGraph.IsHyperfiniteBorelGraph`,
  `SimpleGraph.IsBorelPartialBijection`, `PartialEquiv.toPEquiv`: Borel graph classes, Borel
  partial bijections, and `PEquiv` conversion.
- `Descriptive.paritySetoid`, `Descriptive.matchingGraph`, `Descriptive.parityGraph`,
  `Descriptive.intSingleEdgeGraph`: concrete witnesses on `ℕ` and `ℤ`.
-/

@[expose] public section

open Filter Function MeasureTheory Set

namespace Setoid

section BorelEquivalence

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- An equivalence relation `E : Setoid X` on a measurable space `X` is **Borel** (`E.IsBorel`)
if its graph `{p : X × X | E p.1 p.2}` is measurable in the product measurable space `X × X`. -/
def IsBorel (E : Setoid X) : Prop :=
  MeasurableSet {p : X × X | E p.1 p.2}

lemma isBorel_def (E : Setoid X) : E.IsBorel = MeasurableSet {p : X × X | E p.1 p.2} := rfl

@[simp, grind =]
lemma isBorel_iff {E : Setoid X} : E.IsBorel ↔ MeasurableSet {p : X × X | E p.1 p.2} := Iff.rfl

/-- The graph `{p : X × X | E p.1 p.2}` of a Borel equivalence relation is measurable. -/
lemma IsBorel.measurableSet_setOf {E : Setoid X} (hE : E.IsBorel) :
    MeasurableSet {p : X × X | E p.1 p.2} := hE

/-- Every equivalence class `{y : X | E x y}` of a Borel equivalence relation is measurable. -/
lemma IsBorel.measurableSet_equivClass {E : Setoid X} (hE : E.IsBorel) (x : X) :
    MeasurableSet {y : X | E x y} :=
  hE.preimage (measurable_const.prodMk measurable_id)

/-- The total equivalence relation `⊤ : Setoid X` is Borel on every measurable space `X`. -/
@[grind .]
lemma isBorel_top : (⊤ : Setoid X).IsBorel := by simp [isBorel_iff]

/-- In a measurable space with measurable diagonal (`[MeasurableEq X]`), the equality relation
`⊥ : Setoid X` is Borel. -/
@[grind .]
lemma isBorel_bot [MeasurableEq X] : (⊥ : Setoid X).IsBorel := by
  simpa [isBorel_iff, bot_def] using measurableSet_eq_fun measurable_fst measurable_snd

/-- Pullback of Borelness along a Borel reduction: if `E` is Borel reducible to `F` and `F` is
Borel, then `E` is Borel. -/
theorem BorelReducible.isBorel {E : Setoid X} {F : Setoid Y} (h : E.BorelReducible F)
    (hF : F.IsBorel) : E.IsBorel :=
  h.measurableSet_setOf hF

/-- Every Borel-bireducible partner of a Borel equivalence relation is Borel. -/
theorem BorelBireducible.isBorel_iff {E : Setoid X} {F : Setoid Y} (h : E.BorelBireducible F) :
    E.IsBorel ↔ F.IsBorel :=
  let ⟨hEF, hFE⟩ := borelBireducible_iff.mp h
  ⟨hFE.isBorel, hEF.isBorel⟩

/-- Every smooth equivalence relation (`Setoid.IsSmooth`) is Borel. -/
theorem IsSmooth.isBorel {E : Setoid X} (hE : E.IsSmooth) : E.IsBorel :=
  hE.measurableSet_setOf

/-- Preimage of a Borel equivalence relation along a measurable map is Borel. -/
lemma IsBorel.comap {F : Setoid Y} (hF : F.IsBorel) {f : X → Y} (hf : Measurable f) :
    (F.comap f).IsBorel :=
  (borelReducible_comap hf F).isBorel hF

/-- Restriction of a Borel equivalence relation `E` on `X` to a subset `s : Set X` is Borel. -/
lemma IsBorel.subtype {E : Setoid X} (hE : E.IsBorel) (s : Set X) :
    (E.comap (Subtype.val : s → X)).IsBorel :=
  hE.comap measurable_subtypeVal

/-- An equivalence relation `E : Setoid X` is **finite Borel** (`E.IsFiniteBorel`) if it is Borel
and every `E`-equivalence class `{y : X | E x y}` is finite. -/
def IsFiniteBorel (E : Setoid X) : Prop :=
  E.IsBorel ∧ ∀ x : X, {y : X | E x y}.Finite

lemma isFiniteBorel_def (E : Setoid X) :
    E.IsFiniteBorel = (E.IsBorel ∧ ∀ x : X, {y : X | E x y}.Finite) := rfl

@[simp, grind =]
lemma isFiniteBorel_iff {E : Setoid X} :
    E.IsFiniteBorel ↔ E.IsBorel ∧ ∀ x : X, {y : X | E x y}.Finite := Iff.rfl

/-- Every finite Borel equivalence relation is Borel. -/
lemma IsFiniteBorel.isBorel {E : Setoid X} (hE : E.IsFiniteBorel) : E.IsBorel := hE.1

/-- Every equivalence class `{y : X | E x y}` of a finite Borel equivalence relation is finite. -/
lemma IsFiniteBorel.finite_equivClass {E : Setoid X} (hE : E.IsFiniteBorel) (x : X) :
    {y : X | E x y}.Finite := hE.2 x

/-- In a measurable space with measurable diagonal, equality `⊥ : Setoid X` is finite Borel. -/
@[grind .]
lemma isFiniteBorel_bot [MeasurableEq X] : (⊥ : Setoid X).IsFiniteBorel :=
  ⟨isBorel_bot, fun _ ↦ by simp⟩

/-- Restriction of a finite Borel equivalence relation to a subset `s : Set X` is finite Borel. -/
lemma IsFiniteBorel.subtype {E : Setoid X} (hE : E.IsFiniteBorel) (s : Set X) :
    (E.comap (Subtype.val : s → X)).IsFiniteBorel :=
  ⟨hE.isBorel.subtype s, fun x ↦ (hE.finite_equivClass x.val).preimage Subtype.coe_injective.injOn⟩

/-- Bridge from `Setoid.IsCountableBorel` (`PaperLib.Dynamics.OrbitEquivalence.BorelEquivalence`)
to `Setoid.IsBorel`. -/
lemma IsCountableBorel.isBorel {E : Setoid X} (hE : E.IsCountableBorel) : E.IsBorel :=
  hE.measurableSet_graph

/-- Every finite Borel equivalence relation is countable Borel. -/
theorem IsFiniteBorel.isCountableBorel {E : Setoid X} (hE : E.IsFiniteBorel) :
    E.IsCountableBorel :=
  ⟨hE.isBorel, fun x ↦ (hE.finite_equivClass x).countable⟩

/-- Restriction of a countable Borel equivalence relation to a subset `s : Set X` is countable
Borel. -/
lemma IsCountableBorel.subtype {E : Setoid X} (hE : E.IsCountableBorel) (s : Set X) :
    (E.comap (Subtype.val : s → X)).IsCountableBorel :=
  ⟨hE.isBorel.subtype s, fun x ↦ (hE.countable_equivClass x.val).preimage Subtype.coe_injective⟩

/-- A sequence `F : ℕ → Setoid X` is an increasing **finite Borel exhaustion**
(`E.HasFiniteBorelExhaustion F`) of `E : Setoid X` if every `F n` is a finite Borel equivalence
relation, `F` is monotone (`F m ≤ F n` for `m ≤ n`), and `E x y ↔ ∃ n, F n x y` for all `x, y`. -/
def HasFiniteBorelExhaustion (E : Setoid X) (F : ℕ → Setoid X) : Prop :=
  (∀ n : ℕ, (F n).IsFiniteBorel) ∧ Monotone F ∧ ∀ x y : X, E x y ↔ ∃ n : ℕ, F n x y

lemma hasFiniteBorelExhaustion_def (E : Setoid X) (F : ℕ → Setoid X) :
    E.HasFiniteBorelExhaustion F =
      ((∀ n : ℕ, (F n).IsFiniteBorel) ∧ Monotone F ∧ ∀ x y : X, E x y ↔ ∃ n : ℕ, F n x y) := rfl

@[simp, grind =]
lemma hasFiniteBorelExhaustion_iff {E : Setoid X} {F : ℕ → Setoid X} :
    E.HasFiniteBorelExhaustion F ↔
      (∀ n : ℕ, (F n).IsFiniteBorel) ∧ Monotone F ∧ ∀ x y : X, E x y ↔ ∃ n : ℕ, F n x y := Iff.rfl

/-- Every stage `F n` of a finite Borel exhaustion is finite Borel. -/
lemma HasFiniteBorelExhaustion.isFiniteBorel {E : Setoid X} {F : ℕ → Setoid X}
    (h : E.HasFiniteBorelExhaustion F) (n : ℕ) : (F n).IsFiniteBorel := h.1 n

/-- A finite Borel exhaustion `F : ℕ → Setoid X` is monotone in `n`. -/
lemma HasFiniteBorelExhaustion.monotone {E : Setoid X} {F : ℕ → Setoid X}
    (h : E.HasFiniteBorelExhaustion F) : Monotone F := h.2.1

/-- Stagewise inclusion for a finite Borel exhaustion: `m ≤ n` and `F m x y` imply `F n x y`. -/
lemma HasFiniteBorelExhaustion.mono {E : Setoid X} {F : ℕ → Setoid X}
    (h : E.HasFiniteBorelExhaustion F) {m n : ℕ} (hmn : m ≤ n) {x y : X} (hxy : F m x y) :
    F n x y :=
  h.monotone hmn hxy

/-- Union characterization of a finite Borel exhaustion: `E x y ↔ ∃ n, F n x y`. -/
lemma HasFiniteBorelExhaustion.rel_iff {E : Setoid X} {F : ℕ → Setoid X}
    (h : E.HasFiniteBorelExhaustion F) (x y : X) : E x y ↔ ∃ n : ℕ, F n x y := h.2.2 x y

/-- Any equivalence relation admitting a finite Borel exhaustion is Borel. -/
theorem HasFiniteBorelExhaustion.isBorel {E : Setoid X} {F : ℕ → Setoid X}
    (h : E.HasFiniteBorelExhaustion F) : E.IsBorel := by
  have hgraph : {p : X × X | E p.1 p.2} = ⋃ n : ℕ, {p : X × X | F n p.1 p.2} := by
    ext ⟨x, y⟩; simp [h.rel_iff x y]
  rw [isBorel_iff, hgraph]
  exact MeasurableSet.iUnion fun n ↦ (h.isFiniteBorel n).isBorel

/-- Any equivalence relation admitting a finite Borel exhaustion is countable Borel. -/
theorem HasFiniteBorelExhaustion.isCountableBorel {E : Setoid X} {F : ℕ → Setoid X}
    (h : E.HasFiniteBorelExhaustion F) : E.IsCountableBorel := by
  refine ⟨h.isBorel, fun x ↦ ?_⟩
  have hcls : {y : X | E x y} = ⋃ n : ℕ, {y : X | F n x y} := by ext y; simp [h.rel_iff x y]
  rw [hcls]
  exact countable_iUnion fun n ↦ ((h.isFiniteBorel n).finite_equivClass x).countable

/-- Restriction of a finite Borel exhaustion to a subset `s : Set X`. -/
lemma HasFiniteBorelExhaustion.subtype {E : Setoid X} {F : ℕ → Setoid X}
    (h : E.HasFiniteBorelExhaustion F) (s : Set X) :
    (E.comap (Subtype.val : s → X)).HasFiniteBorelExhaustion
      (fun n ↦ (F n).comap (Subtype.val : s → X)) :=
  ⟨fun n ↦ (h.isFiniteBorel n).subtype s,
    fun _ _ hmn _ _ hxy ↦ h.mono hmn hxy, fun x y ↦ h.rel_iff x.val y.val⟩

/-- An equivalence relation `E : Setoid X` is **hyperfinite Borel** (`E.IsHyperfiniteBorel`) if it
is Borel and admits an increasing finite Borel exhaustion `F : ℕ → Setoid X`. -/
def IsHyperfiniteBorel (E : Setoid X) : Prop :=
  E.IsBorel ∧ ∃ F : ℕ → Setoid X, E.HasFiniteBorelExhaustion F

lemma isHyperfiniteBorel_def (E : Setoid X) :
    E.IsHyperfiniteBorel = (E.IsBorel ∧ ∃ F : ℕ → Setoid X, E.HasFiniteBorelExhaustion F) := rfl

@[simp, grind =]
lemma isHyperfiniteBorel_iff {E : Setoid X} :
    E.IsHyperfiniteBorel ↔ E.IsBorel ∧ ∃ F : ℕ → Setoid X, E.HasFiniteBorelExhaustion F := Iff.rfl

/-- Every hyperfinite Borel equivalence relation is Borel. -/
lemma IsHyperfiniteBorel.isBorel {E : Setoid X} (hE : E.IsHyperfiniteBorel) : E.IsBorel := hE.1

/-- Every hyperfinite Borel equivalence relation admits a finite Borel exhaustion. -/
lemma IsHyperfiniteBorel.exists_hasFiniteBorelExhaustion {E : Setoid X}
    (hE : E.IsHyperfiniteBorel) : ∃ F : ℕ → Setoid X, E.HasFiniteBorelExhaustion F := hE.2

/-- Any equivalence relation admitting a finite Borel exhaustion is hyperfinite Borel. -/
theorem HasFiniteBorelExhaustion.isHyperfiniteBorel {E : Setoid X} {F : ℕ → Setoid X}
    (h : E.HasFiniteBorelExhaustion F) : E.IsHyperfiniteBorel := ⟨h.isBorel, ⟨F, h⟩⟩

/-- Characterization of `Setoid.IsHyperfiniteBorel` solely by existence of a finite Borel
exhaustion (since Borelness of `E` follows from countable union of the Borel graphs `F n`). -/
theorem isHyperfiniteBorel_iff_exists_hasFiniteBorelExhaustion {E : Setoid X} :
    E.IsHyperfiniteBorel ↔ ∃ F : ℕ → Setoid X, E.HasFiniteBorelExhaustion F :=
  ⟨fun h ↦ h.2, fun ⟨_, hF⟩ ↦ hF.isHyperfiniteBorel⟩

/-- Every hyperfinite Borel equivalence relation is countable Borel. -/
theorem IsHyperfiniteBorel.isCountableBorel {E : Setoid X} (hE : E.IsHyperfiniteBorel) :
    E.IsCountableBorel :=
  let ⟨_, hF⟩ := hE.2; hF.isCountableBorel

/-- Every finite Borel equivalence relation is hyperfinite Borel, exhausted by `fun _ ↦ E`. -/
theorem IsFiniteBorel.isHyperfiniteBorel {E : Setoid X} (hE : E.IsFiniteBorel) :
    E.IsHyperfiniteBorel :=
  HasFiniteBorelExhaustion.isHyperfiniteBorel
    (F := fun _ ↦ E) ⟨fun _ ↦ hE, monotone_const, fun _ _ ↦ ⟨fun h ↦ ⟨0, h⟩, fun ⟨_, h⟩ ↦ h⟩⟩

/-- Restriction of a hyperfinite Borel equivalence relation to a subset `s : Set X` is hyperfinite
Borel. -/
theorem IsHyperfiniteBorel.subtype {E : Setoid X} (hE : E.IsHyperfiniteBorel) (s : Set X) :
    (E.comap (Subtype.val : s → X)).IsHyperfiniteBorel :=
  let ⟨_, hF⟩ := hE.2; (hF.subtype s).isHyperfiniteBorel

/-! ### Eventual equality `TauCeti.eZero` -/

/-- Eventual equality `TauCeti.eZero` on Cantor space `ℕ → Bool` is Borel. -/
theorem isBorel_eZero : TauCeti.eZero.IsBorel := TauCeti.measurableSet_eZero

private def eZeroStage (n : ℕ) : Setoid (ℕ → Bool) :=
  Setoid.comap (fun x : ℕ → Bool ↦ fun k : {k : ℕ // n ≤ k} ↦ x k.val) ⊥

private lemma isFiniteBorel_eZeroStage (n : ℕ) : (eZeroStage n).IsFiniteBorel := by
  have hmeas : Measurable (fun x : ℕ → Bool ↦ fun k : {k : ℕ // n ≤ k} ↦ x k.val) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply k.val
  refine ⟨isBorel_bot.comap hmeas, fun x ↦ ?_⟩
  let g : (Fin n → Bool) → (ℕ → Bool) := fun f m ↦ if h : m < n then f ⟨m, h⟩ else x m
  refine (finite_range g).subset fun y hy ↦ ?_
  have hy' : ∀ m, n ≤ m → x m = y m := fun m hm ↦ congr_fun hy ⟨m, hm⟩
  refine ⟨fun i ↦ y i.val, funext fun m ↦ ?_⟩
  dsimp [g]; split_ifs with h
  · rfl
  · exact hy' m (Nat.le_of_not_lt h)

/-- Eventual equality `TauCeti.eZero` on Cantor space `ℕ → Bool` is hyperfinite Borel. -/
theorem isHyperfiniteBorel_eZero : TauCeti.eZero.IsHyperfiniteBorel := by
  refine HasFiniteBorelExhaustion.isHyperfiniteBorel (F := eZeroStage) ⟨isFiniteBorel_eZeroStage,
    fun m n hmn x y hxy ↦ funext fun k ↦ congr_fun hxy ⟨k.val, hmn.trans k.property⟩, fun x y ↦ ?_⟩
  rw [TauCeti.eZero_iff, eventually_atTop]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, funext fun k ↦ hn k.val k.property⟩,
    fun ⟨n, hn⟩ ↦ ⟨n, fun k hk ↦ congr_fun hn ⟨k, hk⟩⟩⟩

end BorelEquivalence

end Setoid

namespace Function

section BoundedToOne

variable {X Y Z : Type*}

/-- A map `f : X → Y` is **`k`-to-one** (`Function.IsBoundedToOne k f`) if every fiber
`f ⁻¹' {y}` has extended cardinality `(f ⁻¹' {y}).encard ≤ k`. -/
def IsBoundedToOne (k : ℕ) (f : X → Y) : Prop :=
  ∀ y : Y, (f ⁻¹' {y}).encard ≤ k

lemma isBoundedToOne_def (k : ℕ) (f : X → Y) :
    IsBoundedToOne k f = (∀ y : Y, (f ⁻¹' {y}).encard ≤ k) := rfl

@[simp, grind =]
lemma isBoundedToOne_iff {k : ℕ} {f : X → Y} :
    IsBoundedToOne k f ↔ ∀ y : Y, (f ⁻¹' {y}).encard ≤ k := Iff.rfl

/-- Characterization of `Function.IsBoundedToOne k f` via finite fibers of `Set.ncard ≤ k`. -/
lemma isBoundedToOne_iff_finite_ncard_le {k : ℕ} {f : X → Y} :
    IsBoundedToOne k f ↔ ∀ y : Y, (f ⁻¹' {y}).Finite ∧ (f ⁻¹' {y}).ncard ≤ k := by
  simp only [isBoundedToOne_iff, encard_le_coe_iff_finite_ncard_le]

/-- Fiber cardinality bound `(f ⁻¹' {y}).encard ≤ k` for a `k`-to-one map `f`. -/
lemma IsBoundedToOne.encard_preimage_singleton_le {k : ℕ} {f : X → Y}
    (hf : IsBoundedToOne k f) (y : Y) : (f ⁻¹' {y}).encard ≤ k := hf y

/-- Every fiber of a `k`-to-one map is finite. -/
lemma IsBoundedToOne.finite_fiber {k : ℕ} {f : X → Y} (hf : IsBoundedToOne k f) (y : Y) :
    (f ⁻¹' {y}).Finite := (encard_le_coe_iff_finite_ncard_le.mp (hf y)).1

/-- Every fiber of a `k`-to-one map has `Set.ncard ≤ k`. -/
lemma IsBoundedToOne.ncard_fiber_le {k : ℕ} {f : X → Y} (hf : IsBoundedToOne k f) (y : Y) :
    (f ⁻¹' {y}).ncard ≤ k := (encard_le_coe_iff_finite_ncard_le.mp (hf y)).2

/-- Monotonicity of `Function.IsBoundedToOne` in the fiber-size bound `k`. -/
lemma IsBoundedToOne.mono {k₁ k₂ : ℕ} {f : X → Y} (hf : IsBoundedToOne k₁ f) (hk : k₁ ≤ k₂) :
    IsBoundedToOne k₂ f := fun y ↦ (hf y).trans (Nat.cast_le.mpr hk)

/-- A map is `0`-to-one if and only if its domain is empty. -/
@[grind =]
lemma isBoundedToOne_zero_iff {f : X → Y} : IsBoundedToOne 0 f ↔ IsEmpty X := by
  refine ⟨fun hf ↦ ⟨fun x ↦ ?_⟩, fun _ _ ↦ by simp [eq_empty_of_isEmpty (f ⁻¹' _)]⟩
  have h0 := hf (f x)
  simp only [Nat.cast_zero, nonpos_iff_eq_zero, encard_eq_zero, eq_empty_iff_forall_notMem] at h0
  exact h0 x rfl

/-- Every injective function is `1`-to-one (`Function.IsBoundedToOne 1 f`). -/
theorem Injective.isBoundedToOne_one {f : X → Y} (hf : Injective f) : IsBoundedToOne 1 f := by
  intro y
  rcases (f ⁻¹' {y}).eq_empty_or_nonempty with hemp | ⟨x, hx⟩
  · simp [hemp]
  · have hsub : f ⁻¹' {y} ⊆ {x} := fun x' hx' ↦ hf (hx'.trans hx.symm)
    exact (encard_le_encard hsub).trans (by simp)

/-- A map is `1`-to-one if and only if it is injective. -/
theorem isBoundedToOne_one_iff_injective {f : X → Y} : IsBoundedToOne 1 f ↔ Injective f := by
  refine ⟨fun hf x₁ x₂ h ↦ ?_, Injective.isBoundedToOne_one⟩
  by_contra hne
  have hpair : ({x₁, x₂} : Set X) ⊆ f ⁻¹' {f x₁} := fun z hz ↦ by
    rcases mem_insert_iff.mp hz with rfl | hz'
    · rfl
    · rw [mem_singleton_iff.mp hz']
      exact h.symm
  have hle : (2 : ℕ∞) ≤ 1 :=
    (encard_pair hne).symm.trans_le ((encard_le_encard hpair).trans (hf (f x₁)))
  norm_num at hle

/-- The identity function `id : X → X` is `1`-to-one. -/
@[grind .]
lemma isBoundedToOne_id : IsBoundedToOne 1 (id : X → X) := injective_id.isBoundedToOne_one

private lemma ncard_biUnion_le_mul {α β : Type*} {s : Set α} (hs : s.Finite) {M k : ℕ}
    (hM : s.ncard ≤ M) (t : α → Set β) (ht : ∀ i ∈ s, (t i).ncard ≤ k) :
    (⋃ i ∈ s, t i).ncard ≤ M * k := by
  classical
  have hfinset : ∀ u : Finset α, (∀ i ∈ u, (t i).ncard ≤ k) →
      (⋃ i ∈ u, t i).ncard ≤ u.card * k := fun u ↦ by
    induction u using Finset.induction with
    | empty => simp
    | insert a u hau ih =>
      intro hcard
      rw [Finset.set_biUnion_insert]
      calc (t a ∪ ⋃ x ∈ u, t x).ncard
          ≤ (t a).ncard + (⋃ x ∈ u, t x).ncard := ncard_union_le _ _
        _ ≤ k + u.card * k := Nat.add_le_add (hcard a (Finset.mem_insert_self a u))
            (ih fun x hx ↦ hcard x (Finset.mem_insert_of_mem hx))
        _ = (insert a u).card * k := by
          rw [Finset.card_insert_of_notMem hau, Nat.succ_mul, add_comm]
  have heq : (⋃ i ∈ s, t i) = ⋃ i ∈ hs.toFinset, t i := by simp
  rw [heq]
  exact (hfinset hs.toFinset (by simpa using ht)).trans
    (ncard_eq_toFinset_card s hs ▸ Nat.mul_le_mul_right k hM)

/-- Composition of bounded-to-one maps: if `g : Y → Z` is `k₂`-to-one and `f : X → Y` is
`k₁`-to-one, then `g ∘ f : X → Z` is `(k₂ * k₁)`-to-one. -/
theorem IsBoundedToOne.comp {k₁ k₂ : ℕ} {g : Y → Z} {f : X → Y}
    (hg : IsBoundedToOne k₂ g) (hf : IsBoundedToOne k₁ f) :
    IsBoundedToOne (k₂ * k₁) (g ∘ f) := by
  rw [isBoundedToOne_iff_finite_ncard_le]
  intro z
  have hpre : (g ∘ f) ⁻¹' {z} = ⋃ y ∈ g ⁻¹' {z}, f ⁻¹' {y} := by ext x; simp
  rw [hpre]
  exact ⟨(hg.finite_fiber z).biUnion fun y _ ↦ hf.finite_fiber y,
    ncard_biUnion_le_mul (hg.finite_fiber z) (hg.ncard_fiber_le z) (fun y ↦ f ⁻¹' {y})
      fun y _ ↦ hf.ncard_fiber_le y⟩

end BoundedToOne

end Function

/-- Convert a `PartialEquiv X Y` (with explicit `source` and `target` sets) into a `PEquiv X Y`
sending points in `φ.source` to `some (φ x)` and points outside `φ.source` to `none`. -/
noncomputable def PartialEquiv.toPEquiv {X Y : Type*} (φ : PartialEquiv X Y) : PEquiv X Y where
  toFun x :=
    let _ := Classical.propDecidable (x ∈ φ.source)
    if x ∈ φ.source then some (φ x) else none
  invFun y :=
    let _ := Classical.propDecidable (y ∈ φ.target)
    if y ∈ φ.target then some (φ.symm y) else none
  inv x y := by
    classical
    by_cases hx : x ∈ φ.source <;> by_cases hy : y ∈ φ.target <;>
      simp only [hx, hy, ↓reduceIte, Option.some.injEq, reduceCtorEq]
    · exact ⟨fun hyx ↦ hyx ▸ φ.right_inv hy, fun hxy ↦ hxy ▸ φ.left_inv hx⟩
    · exact ⟨False.elim, fun hxy ↦ hy (hxy ▸ φ.map_source hx)⟩
    · exact ⟨fun hyx ↦ hx (hyx ▸ φ.map_target hy), False.elim⟩

namespace PartialEquiv

variable {X Y : Type*}

lemma toPEquiv_def (φ : PartialEquiv X Y) (x : X) :
    φ.toPEquiv x =
      (let _ := Classical.propDecidable (x ∈ φ.source)
       if x ∈ φ.source then some (φ x) else none) := rfl

/-- Membership characterization for `PartialEquiv.toPEquiv`. -/
@[grind =]
lemma mem_toPEquiv_iff {φ : PartialEquiv X Y} {x : X} {y : Y} :
    y ∈ φ.toPEquiv x ↔ x ∈ φ.source ∧ φ x = y := by
  classical
  dsimp [PartialEquiv.toPEquiv]
  by_cases hx : x ∈ φ.source <;> simp [hx, Option.mem_def]

@[simp, grind =]
lemma toPEquiv_apply_of_mem {φ : PartialEquiv X Y} {x : X} (hx : x ∈ φ.source) :
    φ.toPEquiv x = some (φ x) := by classical dsimp [PartialEquiv.toPEquiv]; simp [hx]

@[simp, grind =]
lemma toPEquiv_apply_of_notMem {φ : PartialEquiv X Y} {x : X} (hx : x ∉ φ.source) :
    φ.toPEquiv x = none := by classical dsimp [PartialEquiv.toPEquiv]; simp [hx]

@[simp, grind =]
lemma toPEquiv_symm (φ : PartialEquiv X Y) : φ.symm.toPEquiv = φ.toPEquiv.symm := by
  ext y; classical dsimp [PartialEquiv.toPEquiv, PEquiv.symm]; rfl

end PartialEquiv

namespace SimpleGraph

section BorelGraph

variable {X : Type*}

/-- A simple graph `G : SimpleGraph X` on a measurable space `X` is a **Borel graph**
(`G.IsBorelGraph`) if its adjacency set `{p : X × X | G.Adj p.1 p.2}` is measurable in `X × X`. -/
def IsBorelGraph [MeasurableSpace X] (G : SimpleGraph X) : Prop :=
  MeasurableSet {p : X × X | G.Adj p.1 p.2}

lemma isBorelGraph_def [MeasurableSpace X] (G : SimpleGraph X) :
    G.IsBorelGraph = MeasurableSet {p : X × X | G.Adj p.1 p.2} := rfl

@[simp, grind =]
lemma isBorelGraph_iff [MeasurableSpace X] {G : SimpleGraph X} :
    G.IsBorelGraph ↔ MeasurableSet {p : X × X | G.Adj p.1 p.2} := Iff.rfl

/-- The adjacency set `{p : X × X | G.Adj p.1 p.2}` of a Borel graph is measurable. -/
lemma IsBorelGraph.measurableSet_adj [MeasurableSpace X] {G : SimpleGraph X}
    (hG : G.IsBorelGraph) : MeasurableSet {p : X × X | G.Adj p.1 p.2} := hG

/-- Every vertex neighborhood `G.neighborSet x` in a Borel graph is measurable. -/
lemma IsBorelGraph.measurableSet_neighborSet [MeasurableSpace X] {G : SimpleGraph X}
    (hG : G.IsBorelGraph) (x : X) : MeasurableSet (G.neighborSet x) :=
  hG.preimage (measurable_const.prodMk measurable_id)

/-- The empty graph `⊥ : SimpleGraph X` is a Borel graph on every measurable space `X`. -/
@[grind .]
lemma isBorelGraph_bot [MeasurableSpace X] : (⊥ : SimpleGraph X).IsBorelGraph := by
  simp [isBorelGraph_iff]

/-- In a measurable space with measurable diagonal, the complete graph `⊤ : SimpleGraph X` is a
Borel graph. -/
@[grind .]
lemma isBorelGraph_top [MeasurableSpace X] [MeasurableEq X] : (⊤ : SimpleGraph X).IsBorelGraph := by
  have heq : {p : X × X | (⊤ : SimpleGraph X).Adj p.1 p.2} = {p : X × X | p.1 = p.2}ᶜ := by
    ext p
    simp
  rw [isBorelGraph_iff, heq]
  exact (measurableSet_eq_fun measurable_fst measurable_snd).compl

/-- A simple graph `G : SimpleGraph X` on a measurable space `X` is a **locally finite Borel graph**
(`G.IsLocallyFiniteBorelGraph`) if `G` is a Borel graph and every vertex `x` has a finite neighbor
set `G.neighborSet x`. -/
def IsLocallyFiniteBorelGraph [MeasurableSpace X] (G : SimpleGraph X) : Prop :=
  G.IsBorelGraph ∧ ∀ x : X, (G.neighborSet x).Finite

lemma isLocallyFiniteBorelGraph_def [MeasurableSpace X] (G : SimpleGraph X) :
    G.IsLocallyFiniteBorelGraph = (G.IsBorelGraph ∧ ∀ x : X, (G.neighborSet x).Finite) := rfl

@[simp, grind =]
lemma isLocallyFiniteBorelGraph_iff [MeasurableSpace X] {G : SimpleGraph X} :
    G.IsLocallyFiniteBorelGraph ↔ G.IsBorelGraph ∧ ∀ x : X, (G.neighborSet x).Finite := Iff.rfl

/-- Every locally finite Borel graph is a Borel graph. -/
lemma IsLocallyFiniteBorelGraph.isBorelGraph [MeasurableSpace X] {G : SimpleGraph X}
    (hG : G.IsLocallyFiniteBorelGraph) : G.IsBorelGraph := hG.1

/-- Every vertex in a locally finite Borel graph has a finite neighbor set. -/
lemma IsLocallyFiniteBorelGraph.finite_neighborSet [MeasurableSpace X] {G : SimpleGraph X}
    (hG : G.IsLocallyFiniteBorelGraph) (x : X) : (G.neighborSet x).Finite := hG.2 x

/-- The empty graph `⊥ : SimpleGraph X` is a locally finite Borel graph. -/
@[grind .]
lemma isLocallyFiniteBorelGraph_bot [MeasurableSpace X] :
    (⊥ : SimpleGraph X).IsLocallyFiniteBorelGraph := ⟨isBorelGraph_bot, fun _ ↦ by simp⟩

/-- A simple graph `G : SimpleGraph X` has **bounded degree** `d` (`G.HasBoundedDegree d`) if every
neighbor set `G.neighborSet x` has extended cardinality `(G.neighborSet x).encard ≤ d`. -/
def HasBoundedDegree (G : SimpleGraph X) (d : ℕ) : Prop :=
  ∀ x : X, (G.neighborSet x).encard ≤ d

lemma hasBoundedDegree_def (G : SimpleGraph X) (d : ℕ) :
    G.HasBoundedDegree d = (∀ x : X, (G.neighborSet x).encard ≤ d) := rfl

@[simp, grind =]
lemma hasBoundedDegree_iff {G : SimpleGraph X} {d : ℕ} :
    G.HasBoundedDegree d ↔ ∀ x : X, (G.neighborSet x).encard ≤ d := Iff.rfl

/-- Equivalent `Finite` and `Set.ncard` characterization of `SimpleGraph.HasBoundedDegree`. -/
lemma hasBoundedDegree_iff_finite_ncard_le {G : SimpleGraph X} {d : ℕ} :
    G.HasBoundedDegree d ↔ ∀ x : X, (G.neighborSet x).Finite ∧ (G.neighborSet x).ncard ≤ d := by
  simp only [hasBoundedDegree_iff, encard_le_coe_iff_finite_ncard_le]

/-- Degree bound `(G.neighborSet x).encard ≤ d` for a graph of bounded degree `d`. -/
lemma HasBoundedDegree.encard_neighborSet_le {G : SimpleGraph X} {d : ℕ}
    (hG : G.HasBoundedDegree d) (x : X) : (G.neighborSet x).encard ≤ d := hG x

/-- Every vertex of a bounded-degree graph has a finite neighbor set. -/
lemma HasBoundedDegree.finite_neighborSet {G : SimpleGraph X} {d : ℕ}
    (hG : G.HasBoundedDegree d) (x : X) : (G.neighborSet x).Finite :=
  (encard_le_coe_iff_finite_ncard_le.mp (hG x)).1

/-- Every vertex of a graph of bounded degree `d` has `(G.neighborSet x).ncard ≤ d`. -/
lemma HasBoundedDegree.ncard_neighborSet_le {G : SimpleGraph X} {d : ℕ}
    (hG : G.HasBoundedDegree d) (x : X) : (G.neighborSet x).ncard ≤ d :=
  (encard_le_coe_iff_finite_ncard_le.mp (hG x)).2

/-- Monotonicity of `SimpleGraph.HasBoundedDegree` in the degree bound `d`. -/
lemma HasBoundedDegree.mono {G : SimpleGraph X} {d₁ d₂ : ℕ}
    (hG : G.HasBoundedDegree d₁) (hd : d₁ ≤ d₂) : G.HasBoundedDegree d₂ :=
  fun x ↦ (hG x).trans (Nat.cast_le.mpr hd)

/-- Every Borel graph of bounded degree is a locally finite Borel graph. -/
lemma IsBorelGraph.isLocallyFiniteBorelGraph_of_hasBoundedDegree [MeasurableSpace X]
    {G : SimpleGraph X} {d : ℕ} (hB : G.IsBorelGraph) (hd : G.HasBoundedDegree d) :
    G.IsLocallyFiniteBorelGraph := ⟨hB, hd.finite_neighborSet⟩

/-- A simple graph `G : SimpleGraph X` on a measurable space `X` is a **hyperfinite Borel graph**
(`G.IsHyperfiniteBorelGraph`) if `G` is a Borel graph and its connected-component equivalence
relation `G.reachableSetoid` is a hyperfinite Borel equivalence relation. -/
def IsHyperfiniteBorelGraph [MeasurableSpace X] (G : SimpleGraph X) : Prop :=
  G.IsBorelGraph ∧ G.reachableSetoid.IsHyperfiniteBorel

lemma isHyperfiniteBorelGraph_def [MeasurableSpace X] (G : SimpleGraph X) :
    G.IsHyperfiniteBorelGraph = (G.IsBorelGraph ∧ G.reachableSetoid.IsHyperfiniteBorel) := rfl

@[simp, grind =]
lemma isHyperfiniteBorelGraph_iff [MeasurableSpace X] {G : SimpleGraph X} :
    G.IsHyperfiniteBorelGraph ↔ G.IsBorelGraph ∧ G.reachableSetoid.IsHyperfiniteBorel := Iff.rfl

/-- Every hyperfinite Borel graph is a Borel graph. -/
lemma IsHyperfiniteBorelGraph.isBorelGraph [MeasurableSpace X] {G : SimpleGraph X}
    (hG : G.IsHyperfiniteBorelGraph) : G.IsBorelGraph := hG.1

/-- The connected-component equivalence relation of a hyperfinite Borel graph is hyperfinite Borel.
-/
lemma IsHyperfiniteBorelGraph.isHyperfiniteBorel_reachableSetoid [MeasurableSpace X]
    {G : SimpleGraph X} (hG : G.IsHyperfiniteBorelGraph) :
    G.reachableSetoid.IsHyperfiniteBorel := hG.2

/-! ### Borel partial bijections on `PartialEquiv X X` -/

/-- A partial equivalence `φ : PartialEquiv X X` is a **Borel partial bijection** of a simple graph
`G : SimpleGraph X` (`G.IsBorelPartialBijection φ`) if `φ.source` and `φ.target` are measurable,
`φ` and `φ.symm` are measurable as maps `X → X`, and `G.Adj x (φ x)` for every `x ∈ φ.source`. -/
def IsBorelPartialBijection [MeasurableSpace X] (G : SimpleGraph X) (φ : PartialEquiv X X) : Prop :=
  MeasurableSet φ.source ∧ MeasurableSet φ.target ∧ Measurable φ ∧ Measurable φ.symm ∧
    ∀ x ∈ φ.source, G.Adj x (φ x)

lemma isBorelPartialBijection_def [MeasurableSpace X] (G : SimpleGraph X) (φ : PartialEquiv X X) :
    G.IsBorelPartialBijection φ =
      (MeasurableSet φ.source ∧ MeasurableSet φ.target ∧ Measurable φ ∧ Measurable φ.symm ∧
        ∀ x ∈ φ.source, G.Adj x (φ x)) := rfl

@[simp, grind =]
lemma isBorelPartialBijection_iff [MeasurableSpace X] {G : SimpleGraph X} {φ : PartialEquiv X X} :
    G.IsBorelPartialBijection φ ↔
      MeasurableSet φ.source ∧ MeasurableSet φ.target ∧ Measurable φ ∧ Measurable φ.symm ∧
        ∀ x ∈ φ.source, G.Adj x (φ x) := Iff.rfl

/-- The source set of a Borel partial bijection is measurable. -/
lemma IsBorelPartialBijection.measurableSet_source [MeasurableSpace X] {G : SimpleGraph X}
    {φ : PartialEquiv X X} (h : G.IsBorelPartialBijection φ) : MeasurableSet φ.source := h.1

/-- The target set of a Borel partial bijection is measurable. -/
lemma IsBorelPartialBijection.measurableSet_target [MeasurableSpace X] {G : SimpleGraph X}
    {φ : PartialEquiv X X} (h : G.IsBorelPartialBijection φ) : MeasurableSet φ.target := h.2.1

/-- The forward map of a Borel partial bijection is measurable. -/
lemma IsBorelPartialBijection.measurable [MeasurableSpace X] {G : SimpleGraph X}
    {φ : PartialEquiv X X} (h : G.IsBorelPartialBijection φ) : Measurable φ := h.2.2.1

/-- The inverse map of a Borel partial bijection is measurable. -/
lemma IsBorelPartialBijection.measurable_symm [MeasurableSpace X] {G : SimpleGraph X}
    {φ : PartialEquiv X X} (h : G.IsBorelPartialBijection φ) : Measurable φ.symm := h.2.2.2.1

/-- Every point `x ∈ φ.source` is adjacent to `φ x` under a Borel partial bijection `φ` of `G`. -/
lemma IsBorelPartialBijection.adj [MeasurableSpace X] {G : SimpleGraph X}
    {φ : PartialEquiv X X} (h : G.IsBorelPartialBijection φ) {x : X} (hx : x ∈ φ.source) :
    G.Adj x (φ x) := h.2.2.2.2 x hx

/-- Monotonicity of `SimpleGraph.IsBorelPartialBijection` with respect to subgraph inclusion. -/
lemma IsBorelPartialBijection.mono [MeasurableSpace X] {G H : SimpleGraph X} (hGH : G ≤ H)
    {φ : PartialEquiv X X} (hφ : G.IsBorelPartialBijection φ) : H.IsBorelPartialBijection φ :=
  ⟨hφ.measurableSet_source, hφ.measurableSet_target, hφ.measurable, hφ.measurable_symm,
    fun _ hx ↦ hGH (hφ.adj hx)⟩

/-- Symmetry of `SimpleGraph.IsBorelPartialBijection` under `PartialEquiv.symm`. -/
theorem IsBorelPartialBijection.symm [MeasurableSpace X] {G : SimpleGraph X}
    {φ : PartialEquiv X X} (h : G.IsBorelPartialBijection φ) :
    G.IsBorelPartialBijection φ.symm := by
  refine ⟨h.measurableSet_target, h.measurableSet_source, h.measurable_symm, h.measurable,
    fun y hy ↦ ?_⟩
  have hadj := h.adj (φ.map_target hy)
  rw [φ.right_inv hy] at hadj
  exact hadj.symm

/-- `φ.symm` is a Borel partial bijection of `G` if and only if `φ` is. -/
@[grind =]
lemma isBorelPartialBijection_symm_iff [MeasurableSpace X] {G : SimpleGraph X}
    {φ : PartialEquiv X X} :
    G.IsBorelPartialBijection φ.symm ↔ G.IsBorelPartialBijection φ :=
  ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

/-- In a measurable space with measurable diagonal (`[MeasurableEq X]`), the restricted graph
`φ.source.graphOn φ = {(x, φ x) | x ∈ φ.source}` of a Borel partial bijection is measurable in
`X × X`. -/
theorem IsBorelPartialBijection.measurableSet_graphOn [MeasurableSpace X] [MeasurableEq X]
    {G : SimpleGraph X} {φ : PartialEquiv X X} (h : G.IsBorelPartialBijection φ) :
    MeasurableSet (φ.source.graphOn φ) :=
  h.measurableSet_source.graphOn (h.measurable.comp measurable_subtypeVal)

/-- Every pair `(x, y)` with `y ∈ φ.toPEquiv x` for a Borel partial bijection `φ` of `G` forms an
edge `G.Adj x y`. -/
lemma IsBorelPartialBijection.adj_of_mem_toPEquiv [MeasurableSpace X] {G : SimpleGraph X}
    {φ : PartialEquiv X X} (h : G.IsBorelPartialBijection φ) {x y : X} (hy : y ∈ φ.toPEquiv x) :
    G.Adj x y := by
  obtain ⟨hx, rfl⟩ := PartialEquiv.mem_toPEquiv_iff.mp hy
  exact h.adj hx

end BorelGraph

end SimpleGraph

namespace Descriptive

/-! ### Domain-authentic witnesses on `ℕ`, `ℤ`, and Cantor space `ℕ → Bool` -/

/-- Equivalence relation on `ℕ` identifying numbers of equal parity modulo `2`. -/
def paritySetoid : Setoid ℕ :=
  Setoid.comap (fun n : ℕ ↦ n % 2) ⊥

lemma paritySetoid_def : paritySetoid = Setoid.comap (fun n : ℕ ↦ n % 2) ⊥ := rfl

@[simp, grind =]
lemma paritySetoid_rel {x y : ℕ} : paritySetoid x y ↔ x % 2 = y % 2 := Iff.rfl

/-- `Descriptive.paritySetoid` on discrete `ℕ` is smooth. -/
lemma isSmooth_paritySetoid : paritySetoid.IsSmooth := by
  refine Setoid.isSmooth_iff.mpr ⟨fun n _ ↦ decide (n % 2 = 1), measurable_of_countable _,
    fun x y ↦ ?_⟩
  simp only [paritySetoid_rel, funext_iff, forall_const, decide_eq_decide]; omega

/-- `Descriptive.paritySetoid` on `ℕ` is Borel. -/
lemma isBorel_paritySetoid : paritySetoid.IsBorel := isSmooth_paritySetoid.isBorel

/-- `Descriptive.paritySetoid` on `ℕ` is countable Borel. -/
lemma isCountableBorel_paritySetoid : paritySetoid.IsCountableBorel :=
  ⟨isBorel_paritySetoid, fun _ ↦ to_countable _⟩

/-- `Descriptive.paritySetoid` on `ℕ` is not finite Borel because the even class is infinite. -/
lemma not_isFiniteBorel_paritySetoid : ¬ paritySetoid.IsFiniteBorel := by
  intro h
  have hinf : {y : ℕ | paritySetoid 0 y}.Infinite :=
    infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 2 * k)
      (fun a b hab ↦ by dsimp at hab; omega) fun k ↦ by simp
  exact hinf (h.finite_equivClass 0)

private def parityStageSetoid (n : ℕ) : Setoid ℕ where
  r x y := x = y ∨ (x % 2 = y % 2 ∧ x ≤ n ∧ y ≤ n)
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro x y (rfl | ⟨hp, hx, hy⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hp.symm, hy, hx⟩
      trans := by
        rintro x y z (rfl | ⟨hp₁, hx, hy⟩) h₂
        · exact h₂
        rcases h₂ with rfl | ⟨hp₂, -, hz⟩
        · exact Or.inr ⟨hp₁, hx, hy⟩
        · exact Or.inr ⟨hp₁.trans hp₂, hx, hz⟩ }

private lemma isFiniteBorel_parityStageSetoid (n : ℕ) : (parityStageSetoid n).IsFiniteBorel := by
  refine ⟨MeasurableSet.of_discrete, fun x ↦ ((finite_Iic n).insert x).subset ?_⟩
  rintro y (rfl | ⟨-, -, hy⟩)
  · exact mem_insert x _
  · exact mem_insert_of_mem x (mem_Iic.mpr hy)

/-- `Descriptive.paritySetoid` on `ℕ` is hyperfinite Borel. -/
theorem isHyperfiniteBorel_paritySetoid : paritySetoid.IsHyperfiniteBorel := by
  refine Setoid.HasFiniteBorelExhaustion.isHyperfiniteBorel (F := parityStageSetoid)
    ⟨isFiniteBorel_parityStageSetoid, ?_, ?_⟩
  · intro m n hmn x y hxy
    rcases hxy with rfl | ⟨hp, hx, hy⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hp, hx.trans hmn, hy.trans hmn⟩
  · intro x y
    refine ⟨fun hp ↦ ⟨max x y, Or.inr ⟨hp, le_max_left x y, le_max_right x y⟩⟩, ?_⟩
    rintro ⟨_, rfl | ⟨hp, -, -⟩⟩
    · rfl
    · exact hp

/-- On `(ℕ, ⊥)` equipped with the indiscrete σ-algebra, `Descriptive.paritySetoid` is not Borel. -/
lemma not_isBorel_paritySetoid_bot : ¬ @Setoid.IsBorel ℕ ⊥ paritySetoid := by
  intro h
  have hsup : MeasurableSpace.prod (⊥ : MeasurableSpace ℕ) (⊥ : MeasurableSpace ℕ) ≤ ⊥ :=
    sup_le (by rw [MeasurableSpace.comap_bot]) (by rw [MeasurableSpace.comap_bot])
  rcases MeasurableSpace.measurableSet_bot_iff.mp (hsup _ h) with hemp | huniv
  · have h00 : ((0 : ℕ), (0 : ℕ)) ∈ {p : ℕ × ℕ | paritySetoid p.1 p.2} := rfl
    rw [hemp] at h00; exact notMem_empty _ h00
  · have h01 : ((0 : ℕ), (1 : ℕ)) ∈ {p : ℕ × ℕ | paritySetoid p.1 p.2} := by
      rw [huniv]; exact mem_univ _
    simp at h01

/-- The total equivalence relation `⊤ : Setoid (ℕ → Bool)` on Cantor space is not countable
Borel. -/
lemma not_isCountableBorel_top_cantor : ¬ (⊤ : Setoid (ℕ → Bool)).IsCountableBorel := by
  intro h
  have hc : Countable (ℕ → Bool) :=
    countable_univ_iff.mp (by simpa using h.countable_equivClass (fun _ ↦ false))
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hf fun k ↦ !(f k k)
  exact Bool.not_ne_self (f n n) (congr_fun hn n).symm

/-- The total equivalence relation `⊤ : Setoid (ℕ → Bool)` on Cantor space is not hyperfinite
Borel. -/
lemma not_isHyperfiniteBorel_top_cantor : ¬ (⊤ : Setoid (ℕ → Bool)).IsHyperfiniteBorel :=
  fun h ↦ not_isCountableBorel_top_cantor h.isCountableBorel

/-- `1`-regular matching graph on `ℕ` pairing `2 * k` with `2 * k + 1`. -/
def matchingGraph : SimpleGraph ℕ where
  Adj x y := x / 2 = y / 2 ∧ x ≠ y
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

lemma matchingGraph_def (x y : ℕ) : matchingGraph.Adj x y = (x / 2 = y / 2 ∧ x ≠ y) := rfl

@[simp, grind =]
lemma matchingGraph_adj {x y : ℕ} : matchingGraph.Adj x y ↔ x / 2 = y / 2 ∧ x ≠ y := Iff.rfl

/-- `Descriptive.matchingGraph` is a Borel graph on discrete `ℕ`. -/
lemma isBorelGraph_matchingGraph : matchingGraph.IsBorelGraph := MeasurableSet.of_discrete

/-- `Descriptive.matchingGraph` has bounded degree `1`. -/
lemma hasBoundedDegree_matchingGraph : matchingGraph.HasBoundedDegree 1 := by
  rw [SimpleGraph.hasBoundedDegree_iff_finite_ncard_le]
  intro x
  have hsub : matchingGraph.neighborSet x ⊆ {if x % 2 = 0 then x + 1 else x - 1} := by
    intro y hy
    simp only [SimpleGraph.mem_neighborSet, matchingGraph_adj, mem_singleton_iff] at hy ⊢
    split_ifs <;> omega
  exact ⟨(finite_singleton _).subset hsub, (ncard_le_ncard hsub).trans (by simp)⟩

/-- `Descriptive.matchingGraph` is a locally finite Borel graph. -/
lemma isLocallyFiniteBorelGraph_matchingGraph : matchingGraph.IsLocallyFiniteBorelGraph :=
  isBorelGraph_matchingGraph.isLocallyFiniteBorelGraph_of_hasBoundedDegree
    hasBoundedDegree_matchingGraph

/-- Simple graph on `ℕ` joining distinct natural numbers of the same parity modulo `2`. -/
def parityGraph : SimpleGraph ℕ where
  Adj x y := x ≠ y ∧ x % 2 = y % 2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma parityGraph_def (x y : ℕ) : parityGraph.Adj x y = (x ≠ y ∧ x % 2 = y % 2) := rfl

@[simp, grind =]
lemma parityGraph_adj {x y : ℕ} : parityGraph.Adj x y ↔ x ≠ y ∧ x % 2 = y % 2 := Iff.rfl

/-- Reachability in `Descriptive.parityGraph` equals `Descriptive.paritySetoid`. -/
lemma reachableSetoid_parityGraph : parityGraph.reachableSetoid = paritySetoid := by
  ext x y; constructor
  · rintro ⟨w⟩
    induction w with
    | nil => rfl
    | cons hadj _ ih => exact hadj.2.trans ih
  · intro h
    obtain rfl | hne := eq_or_ne x y
    · exact SimpleGraph.Reachable.refl x
    · exact SimpleGraph.Adj.reachable ⟨hne, h⟩

/-- `Descriptive.parityGraph` is a hyperfinite Borel graph on `ℕ`. -/
lemma isHyperfiniteBorelGraph_parityGraph : parityGraph.IsHyperfiniteBorelGraph := by
  refine ⟨MeasurableSet.of_discrete, ?_⟩
  rw [reachableSetoid_parityGraph]; exact isHyperfiniteBorel_paritySetoid

/-- `Descriptive.parityGraph` is not locally finite. -/
lemma not_isLocallyFiniteBorelGraph_parityGraph : ¬ parityGraph.IsLocallyFiniteBorelGraph := by
  intro h
  have hinf : (parityGraph.neighborSet 0).Infinite :=
    infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 2 * (k + 1))
      (fun a b hab ↦ by dsimp at hab; omega)
      fun k ↦ by simp only [SimpleGraph.mem_neighborSet, parityGraph_adj]; omega
  exact hinf (h.finite_neighborSet 0)

/-- `Descriptive.parityGraph` does not have bounded degree `d` for any `d : ℕ`. -/
lemma not_hasBoundedDegree_parityGraph (d : ℕ) : ¬ parityGraph.HasBoundedDegree d :=
  fun h ↦ not_isLocallyFiniteBorelGraph_parityGraph
    ⟨MeasurableSet.of_discrete, h.finite_neighborSet⟩

/-- The simple graph on `ℤ` with a single undirected edge joining `0` and `1`. -/
def intSingleEdgeGraph : SimpleGraph ℤ where
  Adj x y := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
  symm := ⟨fun _ _ h ↦ h.symm.imp (fun ⟨h₁, h₂⟩ ↦ ⟨h₂, h₁⟩) (fun ⟨h₁, h₂⟩ ↦ ⟨h₂, h₁⟩)⟩
  loopless := ⟨by rintro x (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> omega⟩

lemma intSingleEdgeGraph_def (x y : ℤ) :
    intSingleEdgeGraph.Adj x y = ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)) := rfl

@[simp, grind =]
lemma intSingleEdgeGraph_adj {x y : ℤ} :
    intSingleEdgeGraph.Adj x y ↔ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := Iff.rfl

/-- `Descriptive.intSingleEdgeGraph` is a Borel graph on discrete `ℤ`. -/
lemma isBorelGraph_intSingleEdgeGraph : intSingleEdgeGraph.IsBorelGraph :=
  MeasurableSet.of_discrete

/-- `Descriptive.intSingleEdgeGraph` has bounded degree `1` on `ℤ`. -/
lemma hasBoundedDegree_intSingleEdgeGraph : intSingleEdgeGraph.HasBoundedDegree 1 := by
  rw [SimpleGraph.hasBoundedDegree_iff_finite_ncard_le]
  intro x
  have hsub : intSingleEdgeGraph.neighborSet x ⊆ {if x = 0 then (1 : ℤ) else 0} := by
    rintro y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  exact ⟨(finite_singleton _).subset hsub, (ncard_le_ncard hsub).trans (by simp)⟩

/-- On `(ℤ, ⊥)`, `Descriptive.intSingleEdgeGraph` is not a Borel graph. -/
lemma not_isBorelGraph_intSingleEdgeGraph_bot :
    ¬ @SimpleGraph.IsBorelGraph ℤ ⊥ intSingleEdgeGraph := by
  intro h
  have hsup : MeasurableSpace.prod (⊥ : MeasurableSpace ℤ) (⊥ : MeasurableSpace ℤ) ≤ ⊥ :=
    sup_le (by rw [MeasurableSpace.comap_bot]) (by rw [MeasurableSpace.comap_bot])
  rcases MeasurableSpace.measurableSet_bot_iff.mp (hsup _ h) with hemp | huniv
  · have h01 : ((0 : ℤ), (1 : ℤ)) ∈ {p : ℤ × ℤ | intSingleEdgeGraph.Adj p.1 p.2} :=
      Or.inl ⟨rfl, rfl⟩
    rw [hemp] at h01; exact notMem_empty _ h01
  · have h00 : ((0 : ℤ), (0 : ℤ)) ∈ {p : ℤ × ℤ | intSingleEdgeGraph.Adj p.1 p.2} := by
      rw [huniv]; exact mem_univ _
    exact intSingleEdgeGraph.loopless.irrefl 0 h00

/-- Positive witness for `SimpleGraph.IsBorelPartialBijection` on `ℤ`: the partial equivalence
sending `0` to `1` on source `{0}` is a Borel partial bijection of `intSingleEdgeGraph`. -/
lemma isBorelPartialBijection_single_intSingleEdgeGraph :
    intSingleEdgeGraph.IsBorelPartialBijection (PartialEquiv.single (0 : ℤ) 1) := by
  refine ⟨MeasurableSet.of_discrete, MeasurableSet.of_discrete, measurable_of_countable _,
    measurable_of_countable _, ?_⟩
  rintro x rfl; simp

/-- Negative witness for `SimpleGraph.IsBorelPartialBijection` on `ℤ`: `PartialEquiv.single 0 1`
is not a Borel partial bijection of the empty graph `⊥ : SimpleGraph ℤ`. -/
lemma not_isBorelPartialBijection_single_bot_int :
    ¬ (⊥ : SimpleGraph ℤ).IsBorelPartialBijection (PartialEquiv.single (0 : ℤ) 1) :=
  fun h ↦ h.adj (by simp : (0 : ℤ) ∈ (PartialEquiv.single (0 : ℤ) 1).source)

/-- Positive witness for `Function.IsBoundedToOne`: `Int.natAbs : ℤ → ℕ` is `2`-to-one. -/
lemma isBoundedToOne_two_natAbs : Function.IsBoundedToOne 2 Int.natAbs := by
  rw [Function.isBoundedToOne_iff_finite_ncard_le]
  intro n
  have hsub : Int.natAbs ⁻¹' {n} ⊆ ({(n : ℤ), -(n : ℤ)} : Set ℤ) := by
    intro x hx
    simp only [mem_preimage, mem_singleton_iff] at hx
    rcases Int.natAbs_eq x with h | h
    · exact mem_insert_iff.mpr (Or.inl (by omega))
    · exact mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr (by omega)))
  have hfin : ({(n : ℤ), -(n : ℤ)} : Set ℤ).Finite := (finite_singleton _).insert _
  exact ⟨hfin.subset hsub,
    (ncard_le_ncard hsub hfin).trans ((ncard_insert_le _ _).trans (by simp))⟩

/-- Negative witness for `Function.IsBoundedToOne`: `fun z : ℤ ↦ z % 2` is not `k`-to-one for any
`k : ℕ`. -/
lemma not_isBoundedToOne_emod_two_int (k : ℕ) :
    ¬ Function.IsBoundedToOne k (fun z : ℤ ↦ z % 2) := by
  intro hk
  have hinf : (range fun n : ℕ ↦ (2 * n : ℤ)).Infinite :=
    infinite_range_of_injective fun m n (hmn : (2 * m : ℤ) = 2 * n) ↦ by omega
  have hsub : range (fun n : ℕ ↦ (2 * n : ℤ)) ⊆ (fun z : ℤ ↦ z % 2) ⁻¹' {0} := by
    rintro _ ⟨n, rfl⟩; simp
  exact hinf ((hk.finite_fiber 0).subset hsub)

end Descriptive
