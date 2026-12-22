module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Cover
public import Mathlib.Order.Interval.Finset.Defs
public import TauCeti.Order.Chain

import Mathlib.Data.Finset.Grade

/-!
# Saturated Based Paths, Endpoint Projections, and Poset Lifts

This module develops the order theory of finite saturated based paths `Order.BasedPath x₀` on an
arbitrary partially ordered set `P` anchored at `x₀ : P` (with specialization `Order.BotPath P` at
`⊥`), ordered by vertex-set inclusion:

1. **Carrier, order, and finiteness instances**: `Order.BasedPath`, `Order.BotPath`, `SetLike`,
   `PartialOrder`, `OrderBot`, `DecidableEq`, `DecidableLE`, `DecidableLT`, `Finite`, and
   `Fintype`.
2. **Endpoint projection, prefix structure, and covering steps**: greatest-element projection
   `Order.BasedPath.endpoint`, strict monotonicity `Order.BasedPath.endpoint_strictMono`, the
   prefix recovery property `Order.BasedPath.mem_of_le_of_le_endpoint` and
   `Order.BasedPath.le_iff_eq_filter_le`, tree-poset down-set chains
   `Order.BasedPath.isChain_Iic`, single-step covering extension `Order.BasedPath.extend` with
   covering characterization `Order.BasedPath.covBy_iff_extend`, path concatenation
   `Order.BasedPath.append`, and structural induction `Order.BasedPath.induction`.
3. **Locally finite surjectivity, covering-list equivalences, and maximal flags**: endpoint
   surjectivity `Order.BasedPath.endpoint_surjective_of_locallyFinite` onto `Set.Ici x₀`,
   equivalences `Order.BasedPath.equivCoveringList` and `Order.BasedPath.equivCoveringChain` with
   saturated covering lists, maximality characterization
   `Order.BasedPath.isMax_iff_endpoint_eq_top`, and the bijection
   `Order.BasedPath.maxBotPathEquivFlag` between maximal `BotPath`s and `Flag P`.
4. **Monotone lifts of poset homomorphisms**: cover-or-collapse functorial pushforward
   `Order.BasedPath.map`, endpoint compatibility `Order.BasedPath.endpoint_map`, global uniqueness
   `Order.BasedPath.eq_map_of_endpoint_eq`, strict monotonicity and cardinality preservation
   (`Order.BasedPath.strictMono_map`, `Order.BasedPath.card_map`), and general monotone lift
   existence `Order.BasedPath.exists_monotone_lift` when the codomain is locally finite.
5. **Sharpness counterexamples and concrete witnesses**: failure of literal order-convex based
   chains to reach `⊤` on `Finset (Fin 2)`
   (`Order.not_exists_ordConnected_chain_top_finset_fin_two`), non-uniqueness of monotone lifts for
   a bounded lattice homomorphism `Finset (Fin 1) →o Finset (Fin 2)` violating cover-or-collapse
   (`Order.exists_ne_monotone_lift_finset_fin_one_two`), and a positive witness of
   `Order.BasedPath.map` on `Finset (Fin 2)` (`Order.map_inter_singleton_finset_fin_two`).

## Main declarations

- `Order.BasedPath`, `Order.BotPath`, `Order.BasedPath.endpoint`, `Order.BasedPath.truncate`,
  `Order.BasedPath.extend`, `Order.BasedPath.append`, `Order.BasedPath.induction`.
- `Order.BasedPath.endpoint_mono`, `Order.BasedPath.endpoint_strictMono`,
  `Order.BasedPath.mem_of_le_of_le_endpoint`, `Order.BasedPath.le_iff_eq_filter_le`,
  `Order.BasedPath.isChain_Iic`, `Order.BasedPath.covBy_iff_extend`.
- `Order.BasedPath.endpoint_surjective_of_locallyFinite`,
  `Order.BasedPath.endpoint_surjective_bot`, `Order.BasedPath.IsCoveringChain`,
  `Order.BasedPath.toList`, `Order.BasedPath.ofCoveringList`,
  `Order.BasedPath.equivCoveringList`, `Order.BasedPath.equivCoveringChain`,
  `Order.BasedPath.isMax_iff_endpoint_eq_top`, `Order.BasedPath.maxBotPathEquivFlag`.
- `Order.BasedPath.map`, `Order.BasedPath.endpoint_map`,
  `Order.BasedPath.eq_map_of_endpoint_eq`, `Order.BasedPath.strictMono_map`,
  `Order.BasedPath.card_map`, `Order.BasedPath.exists_monotone_lift`.
- `Order.not_exists_ordConnected_chain_top_finset_fin_two`,
  `Order.exists_ne_monotone_lift_finset_fin_one_two`,
  `Order.map_inter_singleton_finset_fin_two`.

## References

* Brendan Mallery, Adélie Garin, Justin Curry, *A Lattice-Theoretic Perspective on the
  Persistence Map*, arXiv:2203.00643 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Order

/-! ### Saturated Based Paths and Basic Instances -/

/-- A finite saturated based path in a partially ordered set `P` anchored at `x₀ : P` is a finite
chain `carrier : Finset P` with least element `x₀` in which every consecutive pair (admitting no
strictly intermediate element in `carrier`) is a covering relation `p ⋖ q` in `P`. -/
structure BasedPath {P : Type*} [PartialOrder P] (x₀ : P) where
  /-- The underlying finite set of vertices visited by the based path. -/
  carrier : Finset P
  /-- The underlying set of vertices is totally ordered. -/
  isChain' : IsChain (· ≤ ·) (carrier : Set P)
  /-- The anchor `x₀` is the least element of the based path. -/
  isLeast' : IsLeast (carrier : Set P) x₀
  /-- Consecutive vertices in `carrier` form a covering relation in `P`. -/
  covBy_of_consecutive' :
    ∀ p ∈ carrier, ∀ q ∈ carrier, p < q → (∀ r ∈ carrier, ¬ (p < r ∧ r < q)) → p ⋖ q

/-- A finite saturated path anchored at `⊥` in a bounded-below partial order `P`. -/
abbrev BotPath (P : Type*) [PartialOrder P] [OrderBot P] := BasedPath (⊥ : P)

namespace BasedPath

section Basic

variable {P : Type*} [PartialOrder P] {x₀ : P}

/-- Membership and coercion to `Set P` for `Order.BasedPath x₀`. -/
instance instSetLike : SetLike (BasedPath x₀) P where
  coe γ := (γ.carrier : Set P)
  coe_injective γ₁ γ₂ h := by
    cases γ₁; cases γ₂; simpa only [Finset.coe_inj, mk.injEq] using h

@[simp, grind =]
theorem mem_carrier {γ : BasedPath x₀} {x : P} : x ∈ γ.carrier ↔ x ∈ γ := Iff.rfl

@[simp]
theorem coe_carrier (γ : BasedPath x₀) : (γ.carrier : Set P) = (γ : Set P) := rfl

@[simp]
theorem coe_mk (c : Finset P) (h₁ h₂ h₃) : ((⟨c, h₁, h₂, h₃⟩ : BasedPath x₀) : Set P) = c := rfl

@[simp, grind =]
theorem mem_mk {c : Finset P} {h₁ h₂ h₃} {x : P} :
    x ∈ (⟨c, h₁, h₂, h₃⟩ : BasedPath x₀) ↔ x ∈ c := Iff.rfl

/-- Extensionality for `Order.BasedPath x₀` by pointwise membership. -/
@[ext]
theorem ext {γ₁ γ₂ : BasedPath x₀} (h : ∀ x, x ∈ γ₁ ↔ x ∈ γ₂) : γ₁ = γ₂ := SetLike.ext h

/-- Equality of `carrier` finsets characterizes equality of based paths. -/
theorem ext_carrier {γ₁ γ₂ : BasedPath x₀} (h : γ₁.carrier = γ₂.carrier) : γ₁ = γ₂ :=
  ext fun x ↦ by rw [← mem_carrier, ← mem_carrier, h]

@[simp]
theorem carrier_inj {γ₁ γ₂ : BasedPath x₀} : γ₁.carrier = γ₂.carrier ↔ γ₁ = γ₂ :=
  ⟨ext_carrier, congrArg carrier⟩

/-- The underlying set of any based path is a chain. -/
theorem isChain (γ : BasedPath x₀) : IsChain (· ≤ ·) (γ : Set P) := γ.isChain'

/-- The anchor `x₀` is the least element of `γ`. -/
theorem isLeast_base (γ : BasedPath x₀) : IsLeast (γ : Set P) x₀ := γ.isLeast'

/-- The anchor `x₀` belongs to every based path anchored at `x₀`. -/
@[simp]
theorem base_mem (γ : BasedPath x₀) : x₀ ∈ γ := γ.isLeast'.1

/-- Every element of a based path anchored at `x₀` is greater than or equal to `x₀`. -/
theorem base_le {γ : BasedPath x₀} {x : P} (hx : x ∈ γ) : x₀ ≤ x := γ.isLeast'.2 hx

/-- The vertex finset of a based path is nonempty. -/
theorem carrier_nonempty (γ : BasedPath x₀) : γ.carrier.Nonempty := ⟨x₀, γ.base_mem⟩

/-- The underlying vertex set of a based path is nonempty. -/
theorem coe_nonempty (γ : BasedPath x₀) : (γ : Set P).Nonempty := ⟨x₀, γ.base_mem⟩

/-- Consecutive vertices in a based path satisfy `p ⋖ q` in `P`. -/
theorem covBy_of_consecutive (γ : BasedPath x₀) {p q : P} (hp : p ∈ γ) (hq : q ∈ γ)
    (hpq : p < q) (h : ∀ r ∈ γ, ¬ (p < r ∧ r < q)) : p ⋖ q :=
  γ.covBy_of_consecutive' p hp q hq hpq h

/-- Inclusion partial order on `Order.BasedPath x₀`. -/
instance instPartialOrder : PartialOrder (BasedPath x₀) := PartialOrder.ofSetLike (BasedPath x₀)

/-- Definitional unfolding of `≤` on `Order.BasedPath x₀` as vertex-set inclusion. -/
theorem le_def {γ₁ γ₂ : BasedPath x₀} : γ₁ ≤ γ₂ ↔ ∀ ⦃x⦄, x ∈ γ₁ → x ∈ γ₂ := Iff.rfl

@[simp, grind =]
theorem carrier_subset_carrier {γ₁ γ₂ : BasedPath x₀} : γ₁.carrier ⊆ γ₂.carrier ↔ γ₁ ≤ γ₂ :=
  Iff.rfl

@[simp, grind =]
theorem carrier_ssubset_carrier {γ₁ γ₂ : BasedPath x₀} : γ₁.carrier ⊂ γ₂.carrier ↔ γ₁ < γ₂ :=
  Iff.rfl

/-- Characterization of strict inequality `<` on `Order.BasedPath x₀` as strict finset subset. -/
theorem lt_def {γ₁ γ₂ : BasedPath x₀} : γ₁ < γ₂ ↔ γ₁.carrier ⊂ γ₂.carrier := Iff.rfl

/-- The singleton path `{x₀}` is the bottom element of `Order.BasedPath x₀`. -/
instance instOrderBot : OrderBot (BasedPath x₀) where
  bot :=
    { carrier := {x₀}
      isChain' := by rw [Finset.coe_singleton]; exact IsChain.singleton
      isLeast' := by
        rw [Finset.coe_singleton]
        exact ⟨Set.mem_singleton x₀, fun _ hx ↦ (Set.eq_of_mem_singleton hx).ge⟩
      covBy_of_consecutive' := fun p hp q hq hpq _ ↦ by
        rw [Finset.mem_singleton] at hp hq; subst hp hq; exact (lt_irrefl _ hpq).elim }
  bot_le γ _ hx := by
    change _ ∈ ({x₀} : Finset P) at hx
    exact (Finset.mem_singleton.mp hx) ▸ γ.base_mem

/-- `Order.BasedPath x₀` is inhabited by `⊥ = {x₀}`. -/
instance instInhabited : Inhabited (BasedPath x₀) := ⟨⊥⟩

@[simp, grind =]
theorem carrier_bot : (⊥ : BasedPath x₀).carrier = {x₀} := rfl

@[simp]
theorem coe_bot : ((⊥ : BasedPath x₀) : Set P) = {x₀} := Finset.coe_singleton x₀

@[simp, grind =]
theorem mem_bot {x : P} : x ∈ (⊥ : BasedPath x₀) ↔ x = x₀ := Finset.mem_singleton

@[grind =]
theorem card_carrier_bot : (⊥ : BasedPath x₀).carrier.card = 1 := Finset.card_singleton x₀

/-- Decidable membership in a based path from decidable equality on `P`. -/
instance instDecidableMem [DecidableEq P] (γ : BasedPath x₀) (x : P) : Decidable (x ∈ γ) :=
  inferInstanceAs (Decidable (x ∈ γ.carrier))

/-- Decidable equality on `Order.BasedPath x₀` from decidable equality on `P`. -/
instance instDecidableEq [DecidableEq P] : DecidableEq (BasedPath x₀) :=
  fun γ₁ γ₂ ↦ decidable_of_iff (γ₁.carrier = γ₂.carrier) carrier_inj

/-- Decidable `≤` on `Order.BasedPath x₀` from decidable equality on `P`. -/
instance instDecidableLE [DecidableEq P] : DecidableLE (BasedPath x₀) :=
  fun γ₁ γ₂ ↦ decidable_of_iff (γ₁.carrier ⊆ γ₂.carrier) carrier_subset_carrier

/-- Decidable `<` on `Order.BasedPath x₀` from decidable equality on `P`. -/
instance instDecidableLT [DecidableEq P] : DecidableLT (BasedPath x₀) :=
  fun γ₁ γ₂ ↦ decidable_of_iff (γ₁.carrier ⊂ γ₂.carrier) carrier_ssubset_carrier

/-- `Order.BasedPath x₀` is finite whenever `P` is finite. -/
instance instFinite [Finite P] : Finite (BasedPath x₀) :=
  Finite.of_injective (SetLike.coe : BasedPath x₀ → Set P) SetLike.coe_injective

/-- `Order.BasedPath x₀` is a `Fintype` whenever `P` is a `Fintype`. -/
noncomputable instance instFintype [Fintype P] : Fintype (BasedPath x₀) :=
  Fintype.ofInjective carrier fun _ _ ↦ ext_carrier

/-! ### Endpoints, Prefix Property, Down-Set Chains, and Step Extensions -/

/-- The endpoint (greatest element) of a finite saturated based path `γ`. -/
noncomputable def endpoint (γ : BasedPath x₀) : P :=
  (IsChain.exists_isGreatest γ.isChain γ.carrier.finite_toSet γ.coe_nonempty).choose

/-- `γ.endpoint` is the greatest element of `(γ : Set P)`. -/
theorem isGreatest_endpoint (γ : BasedPath x₀) : IsGreatest (γ : Set P) γ.endpoint :=
  (IsChain.exists_isGreatest γ.isChain γ.carrier.finite_toSet γ.coe_nonempty).choose_spec

/-- The endpoint of a based path belongs to the path. -/
@[simp]
theorem endpoint_mem (γ : BasedPath x₀) : γ.endpoint ∈ γ := γ.isGreatest_endpoint.1

/-- Every vertex of a based path is less than or equal to its endpoint. -/
theorem le_endpoint {γ : BasedPath x₀} {x : P} (hx : x ∈ γ) : x ≤ γ.endpoint :=
  γ.isGreatest_endpoint.2 hx

/-- The anchor `x₀` is less than or equal to the endpoint of any path anchored at `x₀`. -/
theorem base_le_endpoint (γ : BasedPath x₀) : x₀ ≤ γ.endpoint := γ.le_endpoint γ.base_mem

/-- Characterization of `γ.endpoint` via `IsGreatest`. -/
theorem endpoint_eq_iff {γ : BasedPath x₀} {y : P} :
    γ.endpoint = y ↔ IsGreatest (γ : Set P) y :=
  ⟨fun h ↦ h ▸ γ.isGreatest_endpoint, fun hy ↦ γ.isGreatest_endpoint.unique hy⟩

@[simp, grind =]
theorem endpoint_bot : (⊥ : BasedPath x₀).endpoint = x₀ :=
  endpoint_eq_iff.mpr (by simp [coe_bot, IsGreatest, upperBounds])

@[simp]
theorem endpoint_eq_base_iff {γ : BasedPath x₀} : γ.endpoint = x₀ ↔ γ = ⊥ := by
  refine ⟨fun h ↦ ext fun x ↦ ⟨fun hx ↦ mem_bot.mpr ?_, fun hx ↦ ?_⟩, fun h ↦ h ▸ endpoint_bot⟩
  · exact le_antisymm (h ▸ γ.le_endpoint hx) (γ.base_le hx)
  · exact (mem_bot.mp hx) ▸ γ.base_mem

/-- The endpoint map `γ ↦ γ.endpoint` is monotone with respect to path inclusion. -/
theorem endpoint_mono : Monotone (endpoint (x₀ := x₀)) :=
  fun _ γ₂ h ↦ γ₂.le_endpoint (h (endpoint_mem _))

/-- Prefix property of saturated based paths: if `γ₁ ≤ γ₂`, then `γ₁` contains every vertex of
`γ₂` lying at or below `γ₁.endpoint`. -/
theorem mem_of_le_of_le_endpoint {γ₁ γ₂ : BasedPath x₀} (hle : γ₁ ≤ γ₂) {x : P}
    (hx₂ : x ∈ γ₂) (hx_le : x ≤ γ₁.endpoint) : x ∈ γ₁ := by
  by_contra hx₁
  have hx0_lt : x₀ < x := (γ₂.base_le hx₂).lt_of_ne fun h ↦ hx₁ (h ▸ γ₁.base_mem)
  have hx_lt_end : x < γ₁.endpoint := hx_le.lt_of_ne fun h ↦ hx₁ (h ▸ γ₁.endpoint_mem)
  let L : Set P := {p : P | p ∈ γ₁ ∧ p < x}
  let U : Set P := {q : P | q ∈ γ₁ ∧ x < q}
  have hL_sub : L ⊆ (γ₁ : Set P) := fun _ hp ↦ hp.1
  have hU_sub : U ⊆ (γ₁ : Set P) := fun _ hq ↦ hq.1
  obtain ⟨p, ⟨hp₁, hpx⟩, hp_max⟩ :=
    IsChain.exists_isGreatest (γ₁.isChain.mono hL_sub) (γ₁.carrier.finite_toSet.subset hL_sub)
      ⟨x₀, γ₁.base_mem, hx0_lt⟩
  obtain ⟨q, ⟨hq₁, hxq⟩, hq_min⟩ :=
    IsChain.exists_isLeast (γ₁.isChain.mono hU_sub) (γ₁.carrier.finite_toSet.subset hU_sub)
      ⟨γ₁.endpoint, γ₁.endpoint_mem, hx_lt_end⟩
  have hpq_cov : p ⋖ q := by
    refine γ₁.covBy_of_consecutive hp₁ hq₁ (hpx.trans hxq) fun r hr₁ ⟨hpr, hrq⟩ ↦ ?_
    have hrx_ne : r ≠ x := fun h ↦ hx₁ (h ▸ hr₁)
    rcases γ₂.isChain.lt_of_le (hle hr₁) hx₂ hrx_ne with hrx | hxr
    · exact hpr.not_ge (hp_max ⟨hr₁, hrx⟩)
    · exact hrq.not_ge (hq_min ⟨hr₁, hxr⟩)
  exact hpq_cov.2 hpx hxq

/-- Two comparable based paths with equal endpoints are equal. -/
theorem eq_of_le_of_endpoint_eq {γ₁ γ₂ : BasedPath x₀} (hle : γ₁ ≤ γ₂)
    (hend : γ₁.endpoint = γ₂.endpoint) : γ₁ = γ₂ :=
  le_antisymm hle fun _ hx₂ ↦ mem_of_le_of_le_endpoint hle hx₂ (hend.symm ▸ γ₂.le_endpoint hx₂)

/-- The endpoint map `γ ↦ γ.endpoint` is strictly monotone with respect to strict path inclusion. -/
theorem endpoint_strictMono : StrictMono (endpoint (x₀ := x₀)) :=
  fun _ _ hlt ↦ (endpoint_mono hlt.le).lt_of_ne fun hend ↦
    hlt.ne (eq_of_le_of_endpoint_eq hlt.le hend)

/-- Set-level prefix characterization of `γ₁ ≤ γ₂`. -/
theorem le_iff_coe_eq_sep_le {γ₁ γ₂ : BasedPath x₀} :
    γ₁ ≤ γ₂ ↔ (γ₁ : Set P) = {x : P | x ∈ γ₂ ∧ x ≤ γ₁.endpoint} :=
  ⟨fun hle ↦ Set.ext fun _ ↦ ⟨fun hx₁ ↦ ⟨hle hx₁, γ₁.le_endpoint hx₁⟩,
    fun ⟨hx₂, hx_le⟩ ↦ mem_of_le_of_le_endpoint hle hx₂ hx_le⟩,
    fun h x hx₁ ↦ ((Set.ext_iff.mp h x).mp hx₁).1⟩

/-- Finset-filter prefix characterization of `γ₁ ≤ γ₂`: `γ₁` is a sub-path of `γ₂` if and only if
`γ₁.carrier` is obtained from `γ₂.carrier` by filtering vertices `≤ γ₁.endpoint`. -/
theorem le_iff_eq_filter_le [DecidableLE P] {γ₁ γ₂ : BasedPath x₀} :
    γ₁ ≤ γ₂ ↔ γ₁.carrier = γ₂.carrier.filter (· ≤ γ₁.endpoint) := by
  rw [le_iff_coe_eq_sep_le, ← Finset.coe_inj, Finset.coe_filter]; rfl

/-- Every principal order ideal `Set.Iic γ` in `Order.BasedPath x₀` is a chain. -/
theorem isChain_Iic (γ : BasedPath x₀) : IsChain (· ≤ ·) (Set.Iic γ) := by
  intro γ₁ hγ₁ γ₂ hγ₂ _
  rcases γ.isChain.total (hγ₁ γ₁.endpoint_mem) (hγ₂ γ₂.endpoint_mem) with h12 | h21
  · exact Or.inl fun x hx₁ ↦ mem_of_le_of_le_endpoint hγ₂ (hγ₁ hx₁)
      ((γ₁.le_endpoint hx₁).trans h12)
  · exact Or.inr fun x hx₂ ↦ mem_of_le_of_le_endpoint hγ₁ (hγ₂ hx₂)
      ((γ₂.le_endpoint hx₂).trans h21)

/-- Below a common upper bound `γ`, path inclusion is equivalent to endpoint inequality. -/
theorem le_iff_endpoint_le_of_le {γ₁ γ₂ γ : BasedPath x₀} (h₁ : γ₁ ≤ γ) (h₂ : γ₂ ≤ γ) :
    γ₁ ≤ γ₂ ↔ γ₁.endpoint ≤ γ₂.endpoint :=
  ⟨fun h ↦ endpoint_mono h, fun hend _ hx₁ ↦
    mem_of_le_of_le_endpoint h₂ (h₁ hx₁) ((γ₁.le_endpoint hx₁).trans hend)⟩

/-- Truncate a based path `γ` at any visited vertex `z ∈ γ`, retaining vertices `≤ z`. -/
noncomputable def truncate (γ : BasedPath x₀) {z : P} (hz : z ∈ γ) : BasedPath x₀ := by
  classical
  refine
    { carrier := γ.carrier.filter (· ≤ z)
      isChain' := γ.isChain.mono fun _ hx ↦ by
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx; exact hx.1
      isLeast' := ⟨by simp [γ.base_mem, γ.base_le hz], fun ⦃_⦄ hx ↦ by
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx; exact γ.base_le hx.1⟩
      covBy_of_consecutive' := fun p hp q hq hpq hconsec ↦ ?_ }
  simp only [Finset.mem_filter] at hp hq
  exact γ.covBy_of_consecutive hp.1 hq.1 hpq fun r hr ⟨hpr, hrq⟩ ↦
    hconsec r (Finset.mem_filter.mpr ⟨hr, hrq.le.trans hq.2⟩) ⟨hpr, hrq⟩

@[simp, grind =]
theorem mem_truncate {γ : BasedPath x₀} {z x : P} {hz : z ∈ γ} :
    x ∈ γ.truncate hz ↔ x ∈ γ ∧ x ≤ z := by
  classical
  change x ∈ @Finset.filter P (· ≤ z) _ γ.carrier ↔ x ∈ γ.carrier ∧ x ≤ z
  exact Finset.mem_filter

/-- Any truncation `γ.truncate hz` is a sub-path of `γ`. -/
theorem truncate_le (γ : BasedPath x₀) {z : P} (hz : z ∈ γ) : γ.truncate hz ≤ γ :=
  fun _ hx ↦ (mem_truncate.mp hx).1

@[simp, grind =]
theorem endpoint_truncate (γ : BasedPath x₀) {z : P} (hz : z ∈ γ) :
    (γ.truncate hz).endpoint = z :=
  endpoint_eq_iff.mpr ⟨mem_truncate.mpr ⟨hz, le_rfl⟩, fun _ hx ↦ (mem_truncate.mp hx).2⟩

/-- Extend a based path `γ` by one covering step `γ.endpoint ⋖ y`. -/
def extend (γ : BasedPath x₀) (y : P) (h : γ.endpoint ⋖ y) : BasedPath x₀ where
  carrier := γ.carrier.cons y fun hy ↦ h.lt.not_ge (γ.le_endpoint hy)
  isChain' := by
    rw [Finset.coe_cons]
    exact γ.isChain.insert fun z hz _ ↦ Or.inr ((γ.le_endpoint hz).trans h.le)
  isLeast' := by
    rw [Finset.coe_cons]
    refine ⟨Set.mem_insert_of_mem _ γ.base_mem, fun z hz ↦ ?_⟩
    rcases Set.mem_insert_iff.mp hz with rfl | hz'
    · exact γ.base_le_endpoint.trans h.le
    · exact γ.base_le hz'
  covBy_of_consecutive' p hp q hq hpq hconsec := by
    simp only [Finset.mem_cons] at hp hq
    have hp_mem : p ∈ γ := hp.resolve_left fun hpy ↦ by
      subst hpy
      rcases hq with rfl | hq'
      · exact lt_irrefl _ hpq
      · exact lt_irrefl _ (h.lt.trans (hpq.trans_le (γ.le_endpoint hq')))
    rcases hq with rfl | hq_mem
    · have hp_eq : p = γ.endpoint := (γ.le_endpoint hp_mem).eq_of_not_lt fun hplt ↦
        hconsec γ.endpoint (Finset.mem_cons.mpr (Or.inr γ.endpoint_mem)) ⟨hplt, h.lt⟩
      exact hp_eq ▸ h
    · exact γ.covBy_of_consecutive hp_mem hq_mem hpq fun r hr ↦
        hconsec r (Finset.mem_cons.mpr (Or.inr hr))

@[simp]
theorem coe_extend (γ : BasedPath x₀) (y : P) (h : γ.endpoint ⋖ y) :
    ((γ.extend y h : BasedPath x₀) : Set P) = insert y (γ : Set P) := by
  simp [extend]

@[simp, grind =]
theorem mem_extend {γ : BasedPath x₀} {y z : P} {h : γ.endpoint ⋖ y} :
    z ∈ γ.extend y h ↔ z = y ∨ z ∈ γ := by
  simp [extend]

@[simp, grind =]
theorem carrier_extend [DecidableEq P] (γ : BasedPath x₀) (y : P) (h : γ.endpoint ⋖ y) :
    (γ.extend y h).carrier = insert y γ.carrier := by
  simp [extend]

@[simp, grind =]
theorem card_carrier_extend (γ : BasedPath x₀) (y : P) (h : γ.endpoint ⋖ y) :
    (γ.extend y h).carrier.card = γ.carrier.card + 1 := by
  simp [extend]

@[simp, grind =]
theorem endpoint_extend (γ : BasedPath x₀) (y : P) (h : γ.endpoint ⋖ y) :
    (γ.extend y h).endpoint = y := by
  refine endpoint_eq_iff.mpr ⟨mem_extend.mpr (Or.inl rfl), fun z hz ↦ ?_⟩
  rcases mem_extend.mp hz with rfl | hz'
  · exact le_rfl
  · exact (γ.le_endpoint hz').trans h.le

/-- Extending a based path yields a path strictly above it. -/
theorem lt_extend (γ : BasedPath x₀) (y : P) (h : γ.endpoint ⋖ y) : γ < γ.extend y h := by
  refine lt_of_le_of_ne (fun z hz ↦ mem_extend.mpr (Or.inr hz)) fun heq ↦ ?_
  exact h.lt.not_ge (γ.le_endpoint (heq.symm ▸ mem_extend.mpr (Or.inl rfl)))

/-- Every based path `γ` is less than or equal to any covering extension `γ.extend y h`. -/
theorem le_extend (γ : BasedPath x₀) (y : P) (h : γ.endpoint ⋖ y) : γ ≤ γ.extend y h :=
  (γ.lt_extend y h).le

@[simp]
theorem extend_ne_bot (γ : BasedPath x₀) (y : P) (h : γ.endpoint ⋖ y) : γ.extend y h ≠ ⊥ :=
  (bot_le.trans_lt (γ.lt_extend y h)).ne'

/-- Single-step extension `γ.extend y h` covers `γ` in `Order.BasedPath x₀`. -/
theorem covBy_extend (γ : BasedPath x₀) (y : P) (h : γ.endpoint ⋖ y) : γ ⋖ γ.extend y h := by
  refine ⟨γ.lt_extend y h, fun δ hγδ hδext ↦ ?_⟩
  by_cases hy : y ∈ δ
  · exact hδext.not_ge fun z hz ↦ (mem_extend.mp hz).elim (fun hzy ↦ hzy ▸ hy) (hγδ.le ·)
  · exact hγδ.not_ge fun z hz ↦
      (mem_extend.mp (hδext.le hz)).elim (fun hzy ↦ (hy (hzy ▸ hz)).elim) id

/-- If `γ₁ ≤ γ₂` and `γ₁.endpoint ⋖ γ₂.endpoint`, then `γ₂` is the single-step extension of `γ₁`
by `γ₂.endpoint`. -/
theorem eq_extend_of_le_of_endpoint_covBy {γ₁ γ₂ : BasedPath x₀} (hle : γ₁ ≤ γ₂)
    (hcov : γ₁.endpoint ⋖ γ₂.endpoint) : γ₂ = γ₁.extend γ₂.endpoint hcov := by
  ext z; rw [mem_extend]
  refine ⟨fun hz₂ ↦ ?_, ?_⟩
  · rcases (γ₂.le_endpoint hz₂).eq_or_lt with rfl | hzlt
    · exact Or.inl rfl
    · exact Or.inr (mem_of_le_of_le_endpoint hle hz₂
        (γ₂.isChain.le_of_not_gt (hle γ₁.endpoint_mem) hz₂ fun hgt ↦ hcov.2 hgt hzlt))
  · rintro (rfl | hz₁)
    · exact γ₂.endpoint_mem
    · exact hle hz₁

/-- Covering relations in `Order.BasedPath x₀` are precisely single covering extensions. -/
theorem covBy_iff_extend {γ₁ γ₂ : BasedPath x₀} :
    γ₁ ⋖ γ₂ ↔ ∃ (y : P) (h : γ₁.endpoint ⋖ y), γ₂ = γ₁.extend y h := by
  refine ⟨fun hcov ↦ ?_, fun ⟨y, h, hγ⟩ ↦ hγ ▸ γ₁.covBy_extend y h⟩
  have hlt_end : γ₁.endpoint < γ₂.endpoint := endpoint_strictMono hcov.lt
  let U : Set P := {z : P | z ∈ γ₂ ∧ γ₁.endpoint < z}
  have hU_sub : U ⊆ (γ₂ : Set P) := fun _ hz ↦ hz.1
  obtain ⟨y, ⟨hy₂, hy_gt⟩, hy_min⟩ :=
    IsChain.exists_isLeast (γ₂.isChain.mono hU_sub) (γ₂.carrier.finite_toSet.subset hU_sub)
      ⟨γ₂.endpoint, γ₂.endpoint_mem, hlt_end⟩
  have hy_cov : γ₁.endpoint ⋖ y :=
    γ₂.covBy_of_consecutive (hcov.le γ₁.endpoint_mem) hy₂ hy_gt fun r hr₂ ⟨hr₁, hr₂'⟩ ↦
      hr₂'.not_ge (hy_min ⟨hr₂, hr₁⟩)
  have hext_le : γ₁.extend y hy_cov ≤ γ₂ := fun z hz ↦
    (mem_extend.mp hz).elim (fun hzy ↦ hzy ▸ hy₂) (hcov.le ·)
  exact ⟨y, hy_cov, (hext_le.eq_of_not_lt (hcov.2 (γ₁.lt_extend y hy_cov))).symm⟩

/-- Injectivity of `Order.BasedPath.extend` in both the base path and the new endpoint. -/
theorem extend_inj {γ₁ γ₂ : BasedPath x₀} {y₁ y₂ : P} {h₁ : γ₁.endpoint ⋖ y₁}
    {h₂ : γ₂.endpoint ⋖ y₂} (heq : γ₁.extend y₁ h₁ = γ₂.extend y₂ h₂) :
    γ₁ = γ₂ ∧ y₁ = y₂ := by
  have hy : y₁ = y₂ := by simpa only [endpoint_extend] using congrArg endpoint heq
  subst hy
  refine ⟨ext fun z ↦ ?_, rfl⟩
  by_cases hzy : z = y₁
  · subst hzy
    exact ⟨fun hz₁ ↦ (h₁.lt.not_ge (γ₁.le_endpoint hz₁)).elim,
      fun hz₂ ↦ (h₂.lt.not_ge (γ₂.le_endpoint hz₂)).elim⟩
  · simpa only [mem_extend, hzy, false_or] using SetLike.ext_iff.mp heq z

/-- Every non-bottom based path `γ ≠ ⊥` decomposes as a single covering extension of a strictly
smaller based path. -/
theorem exists_extend_of_ne_bot {γ : BasedPath x₀} (hγ : γ ≠ ⊥) :
    ∃ (γ₀ : BasedPath x₀) (h : γ₀.endpoint ⋖ γ.endpoint), γ = γ₀.extend γ.endpoint h := by
  have hlt : x₀ < γ.endpoint :=
    γ.base_le_endpoint.lt_of_ne (Ne.symm (endpoint_eq_base_iff.not.mpr hγ))
  let S : Set P := {z : P | z ∈ γ ∧ z < γ.endpoint}
  have hS_sub : S ⊆ (γ : Set P) := fun _ hz ↦ hz.1
  obtain ⟨z, ⟨hz_mem, hz_lt⟩, hz_max⟩ :=
    IsChain.exists_isGreatest (γ.isChain.mono hS_sub) (γ.carrier.finite_toSet.subset hS_sub)
      ⟨x₀, γ.base_mem, hlt⟩
  have hcov : (γ.truncate hz_mem).endpoint ⋖ γ.endpoint := by
    rw [γ.endpoint_truncate hz_mem]
    exact γ.covBy_of_consecutive hz_mem γ.endpoint_mem hz_lt fun r hr ⟨hzr, hrend⟩ ↦
      hzr.not_ge (hz_max ⟨hr, hrend⟩)
  exact ⟨γ.truncate hz_mem, hcov, eq_extend_of_le_of_endpoint_covBy (γ.truncate_le hz_mem) hcov⟩

/-- Structural induction on `Order.BasedPath x₀`: any property holding at `⊥` and preserved under
single covering extensions `γ.extend y h` holds for all based paths. -/
theorem induction {motive : BasedPath x₀ → Prop} (bot : motive ⊥)
    (extend : ∀ (γ : BasedPath x₀) (y : P) (h : γ.endpoint ⋖ y), motive γ → motive (γ.extend y h))
    (γ : BasedPath x₀) : motive γ := by
  suffices ∀ n (δ : BasedPath x₀), δ.carrier.card = n → motive δ from this _ γ rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro δ hcard
    by_cases hbot : δ = ⊥
    · exact hbot ▸ bot
    · obtain ⟨δ₀, hcov, hδ_eq⟩ := exists_extend_of_ne_bot hbot
      have hlt : δ₀.carrier.card < n := by rw [← hcard, hδ_eq, card_carrier_extend]; omega
      exact hδ_eq ▸ extend δ₀ δ.endpoint hcov (ih _ hlt δ₀ rfl)

/-- Concatenate `δ : BasedPath x₀` with `σ : BasedPath z₀` along `h : δ.endpoint = z₀`. -/
noncomputable def append (δ : BasedPath x₀) {z₀ : P} (σ : BasedPath z₀) (h : δ.endpoint = z₀) :
    BasedPath x₀ := by
  classical
  refine
    { carrier := δ.carrier ∪ σ.carrier
      isChain' := ?_
      isLeast' := ?_
      covBy_of_consecutive' := ?_ }
  · rw [Finset.coe_union, coe_carrier, coe_carrier, isChain_union]
    exact ⟨δ.isChain, σ.isChain, fun a ha b hb _ ↦
      Or.inl ((h ▸ δ.le_endpoint ha).trans (σ.base_le hb))⟩
  · rw [Finset.coe_union, coe_carrier, coe_carrier]
    refine ⟨Or.inl δ.base_mem, ?_⟩
    rintro z (hz | hz)
    · exact δ.base_le hz
    · exact (h ▸ δ.base_le_endpoint).trans (σ.base_le hz)
  · intro p hp q hq hpq hconsec
    rw [Finset.mem_union] at hp hq
    by_cases hq_le : q ≤ z₀
    · have hp_δ : p ∈ δ := hp.elim id fun hpσ ↦
        (lt_irrefl _ ((σ.base_le hpσ).trans_lt (hpq.trans_le hq_le))).elim
      have hq_δ : q ∈ δ := hq.elim id fun hqσ ↦
        (le_antisymm hq_le (σ.base_le hqσ)) ▸ h ▸ δ.endpoint_mem
      exact δ.covBy_of_consecutive hp_δ hq_δ hpq fun r hr ↦
        hconsec r (Finset.mem_union.mpr (Or.inl hr))
    · have hq_σ : q ∈ σ := hq.resolve_left fun hqδ ↦ hq_le (h ▸ δ.le_endpoint hqδ)
      have hq_gt : z₀ < q := (σ.base_le hq_σ).lt_of_ne fun heq ↦ hq_le heq.symm.le
      have hp_σ : p ∈ σ := by
        rcases hp with hpδ | hpσ
        · have hp_eq : p = z₀ := (h ▸ δ.le_endpoint hpδ).eq_of_not_lt fun hplt ↦
            hconsec z₀ (Finset.mem_union.mpr (Or.inl (h ▸ δ.endpoint_mem))) ⟨hplt, hq_gt⟩
          exact hp_eq ▸ σ.base_mem
        · exact hpσ
      exact σ.covBy_of_consecutive hp_σ hq_σ hpq fun r hr ↦
        hconsec r (Finset.mem_union.mpr (Or.inr hr))

@[simp]
theorem coe_append (δ : BasedPath x₀) {z₀ : P} (σ : BasedPath z₀) (h : δ.endpoint = z₀) :
    ((δ.append σ h : BasedPath x₀) : Set P) = (δ : Set P) ∪ (σ : Set P) := by
  classical
  rw [append, coe_mk, Finset.coe_union, coe_carrier, coe_carrier]

@[simp, grind =]
theorem mem_append {δ : BasedPath x₀} {z₀ : P} {σ : BasedPath z₀} {h : δ.endpoint = z₀} {z : P} :
    z ∈ δ.append σ h ↔ z ∈ δ ∨ z ∈ σ := by
  rw [← SetLike.mem_coe, coe_append, Set.mem_union, SetLike.mem_coe, SetLike.mem_coe]

/-- The initial prefix `δ` is less than or equal to the concatenated path `δ.append σ h`. -/
theorem le_append (δ : BasedPath x₀) {z₀ : P} (σ : BasedPath z₀) (h : δ.endpoint = z₀) :
    δ ≤ δ.append σ h :=
  fun _ hz ↦ mem_append.mpr (Or.inl hz)

@[simp, grind =]
theorem endpoint_append (δ : BasedPath x₀) {z₀ : P} (σ : BasedPath z₀) (h : δ.endpoint = z₀) :
    (δ.append σ h).endpoint = σ.endpoint := by
  refine endpoint_eq_iff.mpr ⟨mem_append.mpr (Or.inr σ.endpoint_mem), fun z hz ↦ ?_⟩
  rcases mem_append.mp hz with hzδ | hzσ
  · exact (h ▸ δ.le_endpoint hzδ).trans σ.base_le_endpoint
  · exact σ.le_endpoint hzσ

end Basic

/-! ### Locally Finite Surjectivity, Covering Chains, and Flag Equivalence -/

section LocallyFiniteAndChains

variable {P : Type*} [PartialOrder P] {x₀ : P}

/-- In a locally finite poset `P`, every element `y ≥ x₀` is the endpoint of some saturated based
path anchored at `x₀`. -/
theorem endpoint_surjective_of_locallyFinite [LocallyFiniteOrder P] {y : P} (hy : x₀ ≤ y) :
    ∃ γ : BasedPath x₀, γ.endpoint = y := by
  suffices ∀ n (b : P), x₀ ≤ b → (Finset.Icc x₀ b).card = n →
      ∃ γ : BasedPath x₀, γ.endpoint = b from this _ y hy rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro b hb hcard
    rcases hb.eq_or_lt with rfl | hlt
    · exact ⟨⊥, endpoint_bot⟩
    · obtain ⟨z, hz_max⟩ :=
        (Finset.Ico x₀ b).exists_maximal ⟨x₀, Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩⟩
      obtain ⟨hxz, hzb⟩ := Finset.mem_Ico.mp hz_max.prop
      have hz_cov : z ⋖ b := ⟨hzb, fun w hzw hwb ↦
        hzw.not_ge (hz_max.le_of_ge (Finset.mem_Ico.mpr ⟨hxz.trans hzw.le, hwb⟩) hzw.le)⟩
      have hsub : Finset.Icc x₀ z ⊂ Finset.Icc x₀ b := by
        rw [Finset.ssubset_iff_of_subset fun w hw ↦
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hw).1, (Finset.mem_Icc.mp hw).2.trans hzb.le⟩]
        exact ⟨b, Finset.mem_Icc.mpr ⟨hb, le_rfl⟩,
          fun hb' ↦ hzb.not_ge (Finset.mem_Icc.mp hb').2⟩
      obtain ⟨γ₀, hγ₀⟩ := ih _ (hcard ▸ Finset.card_lt_card hsub) z hxz rfl
      exact ⟨γ₀.extend b (hγ₀ ▸ hz_cov), γ₀.endpoint_extend b (hγ₀ ▸ hz_cov)⟩

/-- In a bounded-below locally finite poset `P`, `Order.BasedPath.endpoint : BotPath P → P` is
surjective. -/
theorem endpoint_surjective_bot [OrderBot P] [LocallyFiniteOrder P] :
    Function.Surjective (endpoint : BotPath P → P) :=
  fun _ ↦ endpoint_surjective_of_locallyFinite bot_le

/-- A list `l : List P` is a saturated covering chain from `a` to `b` if consecutive elements form
covering relations `· ⋖ ·`, the head is `a`, and the last element is `b`. -/
def IsCoveringChain (a b : P) (l : List P) : Prop :=
  l.IsChain (· ⋖ ·) ∧ l.head? = some a ∧ l.getLast? = some b

/-- Definitional unfolding of `Order.BasedPath.IsCoveringChain`. -/
theorem isCoveringChain_def {a b : P} {l : List P} :
    IsCoveringChain a b l = (l.IsChain (· ⋖ ·) ∧ l.head? = some a ∧ l.getLast? = some b) := rfl

@[simp, grind =]
theorem isCoveringChain_iff {a b : P} {l : List P} :
    IsCoveringChain a b l ↔ l.IsChain (· ⋖ ·) ∧ l.head? = some a ∧ l.getLast? = some b := Iff.rfl

private lemma pairwise_lt_of_isChain_covBy {l : List P} (hl : l.IsChain (· ⋖ ·)) :
    l.Pairwise (· < ·) :=
  (hl.imp fun _ _ (h : _ ⋖ _) ↦ h.lt).pairwise

private lemma eq_of_pairwise_lt_of_mem_iff {l₁ l₂ : List P} (h₁ : l₁.Pairwise (· < ·))
    (h₂ : l₂.Pairwise (· < ·)) (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b _ => exact (List.not_mem_nil ((hmem b).mpr List.mem_cons_self)).elim
  | cons a as ih =>
    cases l₂ with
    | nil => exact (List.not_mem_nil ((hmem a).mp List.mem_cons_self)).elim
    | cons b bs =>
      rw [List.pairwise_cons] at h₁ h₂
      have hab : a = b := by
        rcases List.mem_cons.mp ((hmem a).mp List.mem_cons_self) with rfl | ha_bs
        · rfl
        · rcases List.mem_cons.mp ((hmem b).mpr List.mem_cons_self) with rfl | hb_as
          · rfl
          · exact (asymm (h₁.1 b hb_as) (h₂.1 a ha_bs)).elim
      subst hab; congr 1
      refine ih h₁.2 h₂.2 fun x ↦ ?_
      have hxa : x ∈ as → x ≠ a := fun hx h ↦ lt_irrefl a (h ▸ h₁.1 x hx)
      have hxb : x ∈ bs → x ≠ a := fun hx h ↦ lt_irrefl a (h ▸ h₂.1 x hx)
      exact ⟨fun hx ↦ (List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx))).resolve_left
        (hxa hx),
        fun hx ↦ (List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx))).resolve_left
        (hxb hx)⟩

/-- Convert a saturated based path `γ : BasedPath x₀` into its strictly increasing `List P` of
vertices. -/
noncomputable def toList : BasedPath x₀ → List P :=
  WellFounded.fix (measure (fun γ : BasedPath x₀ ↦ γ.carrier.card)).wf fun γ rec ↦ by
    classical
    exact if hbot : γ = ⊥ then [x₀]
    else
      let hex := exists_extend_of_ne_bot hbot
      have hlt : hex.choose.carrier.card < γ.carrier.card := by
        have hcard := congrArg (fun η ↦ η.carrier.card) hex.choose_spec.choose_spec
        rw [card_carrier_extend] at hcard; omega
      rec hex.choose hlt ++ [γ.endpoint]

@[simp, grind =]
theorem toList_bot : (⊥ : BasedPath x₀).toList = [x₀] := by
  rw [toList, WellFounded.fix_eq]; simp

@[simp, grind =]
theorem toList_extend (γ : BasedPath x₀) (y : P) (h : γ.endpoint ⋖ y) :
    (γ.extend y h).toList = γ.toList ++ [y] := by
  classical
  have hne : γ.extend y h ≠ ⊥ := γ.extend_ne_bot y h
  conv_lhs => rw [toList, WellFounded.fix_eq]
  simp only [hne, ↓reduceDIte]
  set hex := exists_extend_of_ne_bot hne
  obtain ⟨hγ₀, _⟩ := extend_inj hex.choose_spec.choose_spec.symm
  rw [hγ₀, γ.endpoint_extend y h]; rfl

@[simp, grind =]
theorem mem_toList {γ : BasedPath x₀} {x : P} : x ∈ γ.toList ↔ x ∈ γ := by
  induction γ using BasedPath.induction with
  | bot => simp
  | extend γ y h ih =>
    rw [toList_extend, List.mem_append, List.mem_singleton, ih, mem_extend, or_comm]

@[simp, grind =]
theorem length_toList (γ : BasedPath x₀) : γ.toList.length = γ.carrier.card := by
  induction γ using BasedPath.induction with
  | bot => simp
  | extend γ y h ih =>
    rw [toList_extend, List.length_append, List.length_singleton, card_carrier_extend, ih]

/-- The sorted vertex list `γ.toList` of a based path is nonempty. -/
theorem toList_ne_nil (γ : BasedPath x₀) : γ.toList ≠ [] := by
  intro h; have := γ.base_mem; rw [← mem_toList, h] at this; exact List.not_mem_nil this

@[simp, grind =]
theorem head?_toList (γ : BasedPath x₀) : γ.toList.head? = some x₀ := by
  induction γ using BasedPath.induction with
  | bot => simp
  | extend γ y h ih => rw [toList_extend, List.head?_append_of_ne_nil _ γ.toList_ne_nil, ih]

@[simp, grind =]
theorem getLast?_toList (γ : BasedPath x₀) : γ.toList.getLast? = some γ.endpoint := by
  induction γ using BasedPath.induction with
  | bot => simp
  | extend γ y h _ =>
    rw [toList_extend, endpoint_extend, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil y [])]
    simp

/-- Consecutive elements of `γ.toList` form covering relations in `P`. -/
theorem isChain_covBy_toList (γ : BasedPath x₀) : γ.toList.IsChain (· ⋖ ·) := by
  induction γ using BasedPath.induction with
  | bot => simp
  | extend γ y h ih =>
    rw [toList_extend, List.isChain_append]
    refine ⟨ih, List.isChain_singleton y, fun a ha b hb ↦ ?_⟩
    rw [γ.getLast?_toList, Option.mem_def, Option.some.injEq] at ha
    rw [List.head?_singleton, Option.mem_def, Option.some.injEq] at hb
    exact ha ▸ hb ▸ h

/-- Elements of `γ.toList` are pairwise strictly increasing. -/
theorem pairwise_lt_toList (γ : BasedPath x₀) : γ.toList.Pairwise (· < ·) :=
  pairwise_lt_of_isChain_covBy γ.isChain_covBy_toList

/-- The vertex list `γ.toList` has no duplicate elements. -/
theorem nodup_toList (γ : BasedPath x₀) : γ.toList.Nodup :=
  γ.pairwise_lt_toList.imp ne_of_lt

/-- `γ.toList` is a saturated covering chain from `x₀` to `γ.endpoint`. -/
theorem isCoveringChain_toList (γ : BasedPath x₀) : IsCoveringChain x₀ γ.endpoint γ.toList :=
  ⟨γ.isChain_covBy_toList, γ.head?_toList, γ.getLast?_toList⟩

/-- Construct a `BasedPath x₀` from a covering list starting at `x₀`. -/
def ofCoveringList (l : List P) (hl : l.IsChain (· ⋖ ·)) (hhead : l.head? = some x₀) :
    BasedPath x₀ where
  carrier := ⟨↑l, (hl.imp fun _ _ (h : _ ⋖ _) ↦ h.lt).pairwise.imp ne_of_lt⟩
  isChain' := by
    intro a ha b hb hne
    change a ∈ l at ha; change b ∈ l at hb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    rcases Nat.lt_or_gt_of_ne (fun h : i = j ↦ hne (by simp [h])) with hlt | hgt
    · exact Or.inl (List.pairwise_iff_getElem.mp (pairwise_lt_of_isChain_covBy hl) i j hi hj hlt).le
    · exact Or.inr (List.pairwise_iff_getElem.mp (pairwise_lt_of_isChain_covBy hl) j i hj hi hgt).le
  isLeast' := by
    cases l with
    | nil => simp at hhead
    | cons a as =>
      simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
      have hp := pairwise_lt_of_isChain_covBy hl; rw [List.pairwise_cons] at hp
      exact ⟨List.mem_cons_self, fun z hz ↦
        (List.mem_cons.mp hz).elim (fun h ↦ h.ge) fun h ↦ (hp.1 z h).le⟩
  covBy_of_consecutive' p hp q hq hpq hconsec := by
    change p ∈ l at hp; change q ∈ l at hq
    have hp_lt := List.pairwise_iff_getElem.mp (pairwise_lt_of_isChain_covBy hl)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
    have hij : i < j := Nat.lt_of_not_ge fun hji ↦ by
      rcases Nat.eq_or_lt_of_le hji with rfl | hlt
      · exact lt_irrefl _ hpq
      · exact asymm hpq (hp_lt j i hj hi hlt)
    have hj_eq : j = i + 1 := by
      by_contra hne
      exact hconsec l[i + 1] (List.getElem_mem (by omega))
        ⟨hp_lt i (i + 1) hi (by omega) (by omega), hp_lt (i + 1) j (by omega) hj (by omega)⟩
    subst hj_eq; exact List.isChain_iff_getElem.mp hl i hj

@[simp, grind =]
theorem mem_ofCoveringList {l : List P} {hl : l.IsChain (· ⋖ ·)} {hhead : l.head? = some x₀}
    {x : P} : x ∈ ofCoveringList l hl hhead ↔ x ∈ l := Iff.rfl

@[simp, grind =]
theorem toList_ofCoveringList (l : List P) (hl : l.IsChain (· ⋖ ·)) (hhead : l.head? = some x₀) :
    (ofCoveringList l hl hhead).toList = l :=
  eq_of_pairwise_lt_of_mem_iff (ofCoveringList l hl hhead).pairwise_lt_toList
    (pairwise_lt_of_isChain_covBy hl) fun _ ↦ mem_toList.trans mem_ofCoveringList

@[simp, grind =]
theorem ofCoveringList_toList (γ : BasedPath x₀) :
    ofCoveringList γ.toList γ.isChain_covBy_toList γ.head?_toList = γ :=
  ext fun _ ↦ mem_ofCoveringList.trans mem_toList

/-- The endpoint of `ofCoveringList` on a covering chain from `x₀` to `y` is `y`. -/
theorem endpoint_ofCoveringList {y : P} {l : List P} (hl : IsCoveringChain x₀ y l) :
    (ofCoveringList l hl.1 hl.2.1).endpoint = y := by
  let γ := ofCoveringList l hl.1 hl.2.1
  have hlast : γ.toList.getLast? = some γ.endpoint := γ.getLast?_toList
  have htl : γ.toList = l := toList_ofCoveringList l hl.1 hl.2.1
  rw [htl, hl.2.2, Option.some.injEq] at hlast
  exact hlast.symm

/-- Equivalence between `Order.BasedPath x₀` and finite covering lists starting at `x₀`. -/
noncomputable def equivCoveringList :
    BasedPath x₀ ≃ {l : List P // l.IsChain (· ⋖ ·) ∧ l.head? = some x₀} where
  toFun γ := ⟨γ.toList, γ.isChain_covBy_toList, γ.head?_toList⟩
  invFun l := ofCoveringList l.val l.property.1 l.property.2
  left_inv γ := γ.ofCoveringList_toList
  right_inv l := Subtype.ext (toList_ofCoveringList l.val l.property.1 l.property.2)

@[simp, grind =]
theorem equivCoveringList_apply_coe (γ : BasedPath x₀) :
    (equivCoveringList γ).val = γ.toList := by rw [equivCoveringList]; rfl

/-- Bridge equivalence between `Order.BasedPath x₀` and endpoint-indexed saturated covering chains
`{p : Σ y : Set.Ici x₀, List P // IsCoveringChain x₀ p.1.1 p.2}`. -/
noncomputable def equivCoveringChain :
    BasedPath x₀ ≃ {p : Σ _ : Set.Ici x₀, List P // IsCoveringChain x₀ p.1.val p.2} where
  toFun γ := ⟨⟨⟨γ.endpoint, γ.base_le_endpoint⟩, γ.toList⟩, γ.isCoveringChain_toList⟩
  invFun p := ofCoveringList p.val.2 p.property.1 p.property.2.1
  left_inv γ := γ.ofCoveringList_toList
  right_inv p := by
    rcases p with ⟨⟨⟨_, _⟩, l⟩, hl⟩
    refine Subtype.ext (Sigma.ext (Subtype.ext (endpoint_ofCoveringList hl)) ?_)
    exact heq_of_eq (toList_ofCoveringList l hl.1 hl.2.1)

@[simp, grind =]
theorem equivCoveringChain_fst (γ : BasedPath x₀) :
    (equivCoveringChain γ).val.1.val = γ.endpoint := by rw [equivCoveringChain]; rfl

@[simp, grind =]
theorem equivCoveringChain_snd (γ : BasedPath x₀) :
    (equivCoveringChain γ).val.2 = γ.toList := by rw [equivCoveringChain]; rfl

/-- Any based path with endpoint `⊤` is a maximal element of `Order.BasedPath x₀`. -/
theorem isMax_of_endpoint_eq_top [OrderTop P] {γ : BasedPath x₀} (h : γ.endpoint = ⊤) :
    IsMax γ := fun _ hγδ ↦
  (eq_of_le_of_endpoint_eq hγδ (le_antisymm (h ▸ le_top) (endpoint_mono hγδ)).symm).ge

/-- In a locally finite poset with `⊤`, a based path is maximal if and only if its endpoint is
`⊤`. -/
@[simp, grind =]
theorem isMax_iff_endpoint_eq_top [OrderTop P] [LocallyFiniteOrder P] {γ : BasedPath x₀} :
    IsMax γ ↔ γ.endpoint = ⊤ := by
  refine ⟨fun hmax ↦ ?_, isMax_of_endpoint_eq_top⟩
  by_contra hne
  have hlt : γ.endpoint < ⊤ := lt_top_iff_ne_top.mpr hne
  obtain ⟨y, hy_min⟩ :=
    (Finset.Ioc γ.endpoint ⊤).exists_minimal ⟨⊤, Finset.mem_Ioc.mpr ⟨hlt, le_rfl⟩⟩
  have hy_cov : γ.endpoint ⋖ y := ⟨(Finset.mem_Ioc.mp hy_min.prop).1, fun w hgw hwy ↦
    hwy.not_ge (hy_min.le_of_le (Finset.mem_Ioc.mpr ⟨hgw, le_top⟩) hwy.le)⟩
  exact hmax.not_lt (γ.lt_extend y hy_cov)

/-- In a finite poset with `⊤`, a based path is maximal if and only if its endpoint is `⊤`. -/
theorem isMax_iff_endpoint_eq_top_of_finite [OrderTop P] [Finite P] {γ : BasedPath x₀} :
    IsMax γ ↔ γ.endpoint = ⊤ := by
  refine ⟨fun hmax ↦ ?_, isMax_of_endpoint_eq_top⟩
  by_contra hne
  obtain ⟨y, hy_min⟩ := ({z : P | γ.endpoint < z}.toFinite).exists_minimal
    ⟨⊤, lt_top_iff_ne_top.mpr hne⟩
  exact hmax.not_lt (γ.lt_extend y ⟨hy_min.prop, fun w hgw hwy ↦
    hwy.not_ge (hy_min.le_of_le hgw hwy.le)⟩)

/-- Every `BotPath P` whose endpoint is `⊤` forms a maximal chain in `P`. -/
theorem isMaxChain_of_endpoint_eq_top [BoundedOrder P] {γ : BotPath P} (h : γ.endpoint = ⊤) :
    IsMaxChain (· ≤ ·) (γ : Set P) := by
  refine ⟨γ.isChain, fun s hs hγs ↦ Set.Subset.antisymm hγs fun x hx_s ↦ ?_⟩
  by_contra hx_γ
  have hbot_lt : (⊥ : P) < x := bot_le.lt_of_ne fun heq ↦ hx_γ (heq ▸ γ.base_mem)
  have htop_gt : x < (⊤ : P) := le_top.lt_of_ne fun heq ↦ hx_γ (heq ▸ h ▸ γ.endpoint_mem)
  let L : Set P := {p : P | p ∈ γ ∧ p < x}
  let U : Set P := {q : P | q ∈ γ ∧ x < q}
  have hL_sub : L ⊆ (γ : Set P) := fun _ hp ↦ hp.1
  have hU_sub : U ⊆ (γ : Set P) := fun _ hq ↦ hq.1
  obtain ⟨p, ⟨hpγ, hpx⟩, hp_max⟩ :=
    IsChain.exists_isGreatest (γ.isChain.mono hL_sub) (γ.carrier.finite_toSet.subset hL_sub)
      ⟨⊥, γ.base_mem, hbot_lt⟩
  obtain ⟨q, ⟨hqγ, hxq⟩, hq_min⟩ :=
    IsChain.exists_isLeast (γ.isChain.mono hU_sub) (γ.carrier.finite_toSet.subset hU_sub)
      ⟨⊤, h ▸ γ.endpoint_mem, htop_gt⟩
  have hpq_cov : p ⋖ q := by
    refine γ.covBy_of_consecutive hpγ hqγ (hpx.trans hxq) fun r hrγ ⟨hpr, hrq⟩ ↦ ?_
    rcases hs.lt_of_le (hγs hrγ) hx_s (fun heq ↦ hx_γ (heq ▸ hrγ)) with hrx | hxr
    · exact hpr.not_ge (hp_max ⟨hrγ, hrx⟩)
    · exact hrq.not_ge (hq_min ⟨hrγ, hxr⟩)
  exact hpq_cov.2 hpx hxq

/-- Canonical equivalence between maximal `BotPath`s on a finite bounded poset `P` and flags
(maximal chains) `Flag P`. -/
noncomputable def maxBotPathEquivFlag [BoundedOrder P] [Finite P] :
    {γ : BotPath P // IsMax γ} ≃ Flag P where
  toFun γ := Flag.ofIsMaxChain (γ.val : Set P)
    (isMaxChain_of_endpoint_eq_top (isMax_iff_endpoint_eq_top_of_finite.mp γ.property))
  invFun F :=
    let hfin : (F : Set P).Finite := (F : Set P).toFinite
    ⟨{ carrier := hfin.toFinset
       isChain' := by simpa only [Set.Finite.coe_toFinset] using F.chain_le
       isLeast' := by
         rw [Set.Finite.coe_toFinset]
         exact ⟨F.bot_mem, fun ⦃_⦄ _ ↦ bot_le⟩
       covBy_of_consecutive' := fun p hp q hq hpq hconsec ↦ by
         rw [Set.Finite.mem_toFinset] at hp hq
         refine ⟨hpq, fun z hpz hzq ↦ ?_⟩
         have hz_mem : z ∈ F := Flag.mem_iff_forall_le_or_ge.mpr fun w hw ↦ by
           rcases F.le_or_le hw hp with hwp | hpw
           · exact Or.inr (hwp.trans hpz.le)
           · rcases hpw.eq_or_lt with rfl | hpltw
             · exact Or.inr hpz.le
             · exact Or.inl (hzq.le.trans (F.chain_le.le_of_not_gt hw hq fun hwltq ↦
                 hconsec w (hfin.mem_toFinset.mpr hw) ⟨hpltw, hwltq⟩))
         exact hconsec z (hfin.mem_toFinset.mpr hz_mem) ⟨hpz, hzq⟩ },
     isMax_of_endpoint_eq_top <| endpoint_eq_iff.mpr <|
       ⟨hfin.mem_toFinset.mpr F.top_mem, fun ⦃_⦄ _ ↦ le_top⟩⟩
  left_inv γ := Subtype.ext <| ext fun x ↦ by
    change x ∈ ((Flag.ofIsMaxChain (γ.val : Set P) _ : Set P).toFinite).toFinset ↔ x ∈ γ.val
    rw [Set.Finite.mem_toFinset]; rfl
  right_inv F := Flag.ext <| Set.Finite.coe_toFinset (F : Set P).toFinite

@[simp]
theorem coe_maxBotPathEquivFlag [BoundedOrder P] [Finite P] (γ : {γ : BotPath P // IsMax γ}) :
    (maxBotPathEquivFlag γ : Set P) = (γ.val : Set P) := by rw [maxBotPathEquivFlag]; rfl

@[simp]
theorem coe_maxBotPathEquivFlag_symm [BoundedOrder P] [Finite P] (F : Flag P) :
    (((maxBotPathEquivFlag.symm F).val : BotPath P) : Set P) = (F : Set P) := by
  rw [maxBotPathEquivFlag]; exact Set.Finite.coe_toFinset _

end LocallyFiniteAndChains

/-! ### Monotone Lifts of Poset Homomorphisms -/

section MapAndLifts

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

/-- Push forward based paths along a monotone map `f : P →o Q` sending `x₀` to `y₀` such that every
covering relation in `P` either collapses (`f a = f b`) or maps to a covering relation
(`f a ⋖ f b`) in `Q`. -/
noncomputable def map (f : P →o Q) {x₀ : P} {y₀ : Q} (hx₀ : f x₀ = y₀)
    (hcov : ∀ a b, a ⋖ b → f a = f b ∨ f a ⋖ f b) : BasedPath x₀ →o BasedPath y₀ where
  toFun γ := by
    classical
    refine
      { carrier := γ.carrier.image f
        isChain' := ?_
        isLeast' := ?_
        covBy_of_consecutive' := ?_ }
    · rw [Finset.coe_image, coe_carrier]; exact f.monotone.isChain_image γ.isChain
    · rw [Finset.coe_image, coe_carrier]
      refine ⟨⟨x₀, γ.base_mem, hx₀⟩, ?_⟩
      rintro _ ⟨x, hx, rfl⟩; exact hx₀ ▸ f.monotone (γ.base_le hx)
    · intro u hu v hv huv hconsec
      rw [Finset.mem_image] at hu hv
      obtain ⟨x₁, hx₁, rfl⟩ := hu
      obtain ⟨y₁, hy₁, rfl⟩ := hv
      let A : Set P := {x : P | x ∈ γ ∧ f x = f x₁}
      let B : Set P := {y : P | y ∈ γ ∧ f y = f y₁}
      have hA_sub : A ⊆ (γ : Set P) := fun _ hx ↦ hx.1
      have hB_sub : B ⊆ (γ : Set P) := fun _ hy ↦ hy.1
      obtain ⟨a, ⟨haγ, hfa⟩, ha_max⟩ :=
        IsChain.exists_isGreatest (γ.isChain.mono hA_sub) (γ.carrier.finite_toSet.subset hA_sub)
          ⟨x₁, hx₁, rfl⟩
      obtain ⟨b, ⟨hbγ, hfb⟩, hb_min⟩ :=
        IsChain.exists_isLeast (γ.isChain.mono hB_sub) (γ.carrier.finite_toSet.subset hB_sub)
          ⟨y₁, hy₁, rfl⟩
      have hab_lt : a < b := γ.isChain.lt_of_not_ge hbγ haγ fun hba ↦
        huv.not_ge (hfb ▸ hfa ▸ f.monotone hba)
      have hab_cov : a ⋖ b := by
        refine γ.covBy_of_consecutive haγ hbγ hab_lt fun r hrγ ⟨har, hrb⟩ ↦ ?_
        have hfr_gt : f x₁ < f r := (hfa ▸ f.monotone har.le).lt_of_ne fun heq ↦
          har.not_ge (ha_max ⟨hrγ, heq.symm⟩)
        have hfr_lt : f r < f y₁ := (hfb ▸ f.monotone hrb.le).lt_of_ne fun heq ↦
          hrb.not_ge (hb_min ⟨hrγ, heq⟩)
        exact hconsec (f r) (Finset.mem_image.mpr ⟨r, hrγ, rfl⟩) ⟨hfr_gt, hfr_lt⟩
      exact hfa ▸ hfb ▸ (hcov a b hab_cov).resolve_left (hfa.symm ▸ hfb.symm ▸ huv.ne)
  monotone' _ _ hle := by
    classical
    exact carrier_subset_carrier.mp (Finset.image_subset_image hle)

@[simp]
theorem coe_map (f : P →o Q) {x₀ : P} {y₀ : Q} (hx₀ : f x₀ = y₀)
    (hcov : ∀ a b, a ⋖ b → f a = f b ∨ f a ⋖ f b) (γ : BasedPath x₀) :
    ((map f hx₀ hcov γ : BasedPath y₀) : Set Q) = f '' (γ : Set P) := by
  classical
  change ((@Finset.image P Q _ f γ.carrier : Finset Q) : Set Q) = f '' (γ.carrier : Set P)
  exact Finset.coe_image

@[simp, grind =]
theorem mem_map {f : P →o Q} {x₀ : P} {y₀ : Q} {hx₀ : f x₀ = y₀}
    {hcov : ∀ a b, a ⋖ b → f a = f b ∨ f a ⋖ f b} {γ : BasedPath x₀} {q : Q} :
    q ∈ map f hx₀ hcov γ ↔ ∃ p ∈ γ, f p = q := by
  rw [← SetLike.mem_coe, coe_map, Set.mem_image]; rfl

@[simp, grind =]
theorem carrier_map [DecidableEq Q] (f : P →o Q) {x₀ : P} {y₀ : Q} (hx₀ : f x₀ = y₀)
    (hcov : ∀ a b, a ⋖ b → f a = f b ∨ f a ⋖ f b) (γ : BasedPath x₀) :
    (map f hx₀ hcov γ).carrier = γ.carrier.image f := by ext q; simp

/-- The endpoint of `BasedPath.map f hx₀ hcov γ` is `f γ.endpoint`. -/
@[simp, grind =]
theorem endpoint_map (f : P →o Q) {x₀ : P} {y₀ : Q} (hx₀ : f x₀ = y₀)
    (hcov : ∀ a b, a ⋖ b → f a = f b ∨ f a ⋖ f b) (γ : BasedPath x₀) :
    (map f hx₀ hcov γ).endpoint = f γ.endpoint := by
  refine endpoint_eq_iff.mpr ⟨mem_map.mpr ⟨γ.endpoint, γ.endpoint_mem, rfl⟩, fun q hq ↦ ?_⟩
  obtain ⟨p, hp, rfl⟩ := mem_map.mp hq; exact f.monotone (γ.le_endpoint hp)

@[simp, grind =]
theorem map_bot (f : P →o Q) {x₀ : P} {y₀ : Q} (hx₀ : f x₀ = y₀)
    (hcov : ∀ a b, a ⋖ b → f a = f b ∨ f a ⋖ f b) :
    map f hx₀ hcov (⊥ : BasedPath x₀) = ⊥ :=
  endpoint_eq_base_iff.mp (by rw [endpoint_map, endpoint_bot, hx₀])

/-- Action of `BasedPath.map` on a collapsing covering extension (`f γ.endpoint = f y`). -/
theorem map_extend_of_eq (f : P →o Q) {x₀ : P} {y₀ : Q} (hx₀ : f x₀ = y₀)
    (hcov : ∀ a b, a ⋖ b → f a = f b ∨ f a ⋖ f b) (γ : BasedPath x₀) {y : P}
    (h : γ.endpoint ⋖ y) (heq : f γ.endpoint = f y) :
    map f hx₀ hcov (γ.extend y h) = map f hx₀ hcov γ :=
  (eq_of_le_of_endpoint_eq ((map f hx₀ hcov).monotone (γ.le_extend y h))
    (by rw [endpoint_map, endpoint_map, endpoint_extend, heq])).symm

/-- Action of `BasedPath.map` on a cover-preserving extension (`f γ.endpoint ⋖ f y`). -/
theorem map_extend_of_covBy (f : P →o Q) {x₀ : P} {y₀ : Q} (hx₀ : f x₀ = y₀)
    (hcov : ∀ a b, a ⋖ b → f a = f b ∨ f a ⋖ f b) (γ : BasedPath x₀) {y : P}
    (h : γ.endpoint ⋖ y) (hfy : f γ.endpoint ⋖ f y) :
    map f hx₀ hcov (γ.extend y h) =
      (map f hx₀ hcov γ).extend (f y) ((endpoint_map f hx₀ hcov γ).symm ▸ hfy) := by
  have hle := (map f hx₀ hcov).monotone (γ.le_extend y h)
  have hend : (map f hx₀ hcov γ).endpoint ⋖ (map f hx₀ hcov (γ.extend y h)).endpoint := by
    rwa [endpoint_map, endpoint_map, endpoint_extend]
  ext q
  rw [eq_extend_of_le_of_endpoint_covBy hle hend, mem_extend, mem_extend, endpoint_map,
    endpoint_extend]

/-- Uniqueness of monotone lifts under the cover-or-collapse condition: any monotone map
`g : BasedPath x₀ →o BasedPath y₀` satisfying `(g γ).endpoint = f γ.endpoint` for all `γ` equals
`BasedPath.map f hx₀ hcov`. -/
theorem eq_map_of_endpoint_eq (f : P →o Q) {x₀ : P} {y₀ : Q} (hx₀ : f x₀ = y₀)
    (hcov : ∀ a b, a ⋖ b → f a = f b ∨ f a ⋖ f b) (g : BasedPath x₀ →o BasedPath y₀)
    (hg : ∀ γ, (g γ).endpoint = f γ.endpoint) :
    g = map f hx₀ hcov := by
  ext γ q
  suffices g γ = map f hx₀ hcov γ by rw [this]
  induction γ using BasedPath.induction with
  | bot =>
    have hg0 : g ⊥ = ⊥ := endpoint_eq_base_iff.mp (by rw [hg, endpoint_bot, hx₀])
    rw [hg0, map_bot]
  | extend γ y h ih =>
    have hg_le : g γ ≤ g (γ.extend y h) := g.monotone (γ.le_extend y h)
    have hm_le : map f hx₀ hcov γ ≤ map f hx₀ hcov (γ.extend y h) :=
      (map f hx₀ hcov).monotone (γ.le_extend y h)
    rcases hcov γ.endpoint y h with heq | hfy
    · have hg_eq : g γ = g (γ.extend y h) :=
        eq_of_le_of_endpoint_eq hg_le (by rw [hg, hg, endpoint_extend, heq])
      rw [← hg_eq, map_extend_of_eq f hx₀ hcov γ h heq, ih]
    · have hg_cov : (g γ).endpoint ⋖ (g (γ.extend y h)).endpoint := by
        rwa [hg, hg, endpoint_extend]
      have hm_cov : (map f hx₀ hcov γ).endpoint ⋖ (map f hx₀ hcov (γ.extend y h)).endpoint := by
        rwa [endpoint_map, endpoint_map, endpoint_extend]
      ext z
      rw [eq_extend_of_le_of_endpoint_covBy hg_le hg_cov,
        eq_extend_of_le_of_endpoint_covBy hm_le hm_cov, mem_extend, mem_extend, hg, endpoint_map,
        ih]

/-- When `f` strictly preserves covering relations (`a ⋖ b → f a ⋖ f b`), `BasedPath.map` preserves
vertex cardinality. -/
theorem card_map {f : P →o Q} {x₀ : P} {y₀ : Q} {hx₀ : f x₀ = y₀}
    {hcov : ∀ a b, a ⋖ b → f a = f b ∨ f a ⋖ f b}
    (hstrict : ∀ a b, a ⋖ b → f a ⋖ f b) (γ : BasedPath x₀) :
    (map f hx₀ hcov γ).carrier.card = γ.carrier.card := by
  induction γ using BasedPath.induction with
  | bot => rw [map_bot, card_carrier_bot, card_carrier_bot]
  | extend γ y h ih =>
    rw [map_extend_of_covBy f hx₀ hcov γ h (hstrict γ.endpoint y h),
      card_carrier_extend, card_carrier_extend, ih]

/-- When `f` strictly preserves covering relations (`a ⋖ b → f a ⋖ f b`), `BasedPath.map` is
strictly monotone. -/
theorem strictMono_map {f : P →o Q} {x₀ : P} {y₀ : Q} {hx₀ : f x₀ = y₀}
    {hcov : ∀ a b, a ⋖ b → f a = f b ∨ f a ⋖ f b}
    (hstrict : ∀ a b, a ⋖ b → f a ⋖ f b) :
    StrictMono (map f hx₀ hcov) := by
  intro γ₁ γ₂ hlt
  refine lt_of_le_of_ne ((map f hx₀ hcov).monotone hlt.le) fun heq ↦ ?_
  have hcard := congrArg (fun δ ↦ δ.carrier.card) heq
  rw [card_map hstrict, card_map hstrict] at hcard
  exact (Finset.card_lt_card (carrier_ssubset_carrier.mpr hlt)).ne hcard

private noncomputable def liftAux (f : P →o Q) {x₀ : P} {y₀ : Q}
    (δ₀ : BasedPath y₀) (hδ₀ : δ₀.endpoint = f x₀)
    (step : (a : P) → P → BasedPath (f a))
    (hstep : ∀ a b : P, a ⋖ b → (step a b).endpoint = f b) :
    (γ : BasedPath x₀) → {δ : BasedPath y₀ // δ.endpoint = f γ.endpoint} :=
  WellFounded.fix (measure (fun γ : BasedPath x₀ ↦ γ.carrier.card)).wf fun γ rec ↦ by
    classical
    exact if hbot : γ = ⊥ then
      ⟨δ₀, by rw [hbot, endpoint_bot, hδ₀]⟩
    else
      let hex := exists_extend_of_ne_bot hbot
      have hlt : hex.choose.carrier.card < γ.carrier.card := by
        have hcard := congrArg (fun η ↦ η.carrier.card) hex.choose_spec.choose_spec
        rw [card_carrier_extend] at hcard; omega
      let prev := rec hex.choose hlt
      ⟨prev.val.append (step hex.choose.endpoint γ.endpoint) prev.property,
        by rw [endpoint_append, hstep _ _ hex.choose_spec.choose]⟩

private lemma liftAux_extend (f : P →o Q) {x₀ : P} {y₀ : Q}
    (δ₀ : BasedPath y₀) (hδ₀ : δ₀.endpoint = f x₀)
    (step : (a : P) → P → BasedPath (f a))
    (hstep : ∀ a b : P, a ⋖ b → (step a b).endpoint = f b)
    (γ : BasedPath x₀) (y : P) (h : γ.endpoint ⋖ y) :
    (liftAux f δ₀ hδ₀ step hstep (γ.extend y h)).val =
      (liftAux f δ₀ hδ₀ step hstep γ).val.append (step γ.endpoint y)
        (liftAux f δ₀ hδ₀ step hstep γ).property := by
  classical
  have hne : γ.extend y h ≠ ⊥ := γ.extend_ne_bot y h
  conv_lhs => rw [liftAux, WellFounded.fix_eq]
  simp only [hne, ↓reduceDIte]
  set hex := exists_extend_of_ne_bot hne
  obtain ⟨hγ₀, _⟩ := extend_inj hex.choose_spec.choose_spec.symm
  have hend : (γ.extend y h).endpoint = y := γ.endpoint_extend y h
  change ((liftAux f δ₀ hδ₀ step hstep hex.choose).val.append
      (step hex.choose.endpoint (γ.extend y h).endpoint)
      (liftAux f δ₀ hδ₀ step hstep hex.choose).property) = _
  ext q
  rw [mem_append, mem_append, hγ₀, hend]

/-- General monotone lift existence: for any monotone map `f : P →o Q` into a locally finite poset
`Q` and anchors `x₀ : P`, `y₀ : Q` satisfying `y₀ ≤ f x₀`, there exists a monotone map
`g : BasedPath x₀ →o BasedPath y₀` lifting `f` along `endpoint`. -/
theorem exists_monotone_lift [LocallyFiniteOrder Q] (f : P →o Q) {x₀ : P} {y₀ : Q}
    (hy₀ : y₀ ≤ f x₀) :
    ∃ g : BasedPath x₀ →o BasedPath y₀, ∀ γ, (g γ).endpoint = f γ.endpoint := by
  classical
  let δ₀ : BasedPath y₀ := (endpoint_surjective_of_locallyFinite hy₀).choose
  have hδ₀ : δ₀.endpoint = f x₀ := (endpoint_surjective_of_locallyFinite hy₀).choose_spec
  let step (a b : P) : BasedPath (f a) :=
    if hab : f a ≤ f b then (endpoint_surjective_of_locallyFinite hab).choose else ⊥
  have hstep (a b : P) (hab : a ⋖ b) : (step a b).endpoint = f b := by
    have hle : f a ≤ f b := f.monotone hab.le
    dsimp only [step]
    simp only [hle, ↓reduceDIte]
    exact (endpoint_surjective_of_locallyFinite hle).choose_spec
  refine ⟨⟨fun γ ↦ (liftAux f δ₀ hδ₀ step hstep γ).val, ?_⟩,
    fun γ ↦ (liftAux f δ₀ hδ₀ step hstep γ).property⟩
  intro γ₁ γ₂ hle
  induction γ₂ using BasedPath.induction with
  | bot => rw [le_bot_iff.mp hle]
  | extend γ y h ih =>
    rcases mem_extend.mp (hle γ₁.endpoint_mem) with hend_eq | hend_mem
    · rw [eq_of_le_of_endpoint_eq hle (hend_eq.trans (γ.endpoint_extend y h).symm)]
    · have hγ₁_le : γ₁ ≤ γ := fun z hz₁ ↦
        (mem_extend.mp (hle hz₁)).resolve_left fun hzy ↦
          h.lt.not_ge ((hzy ▸ γ₁.le_endpoint hz₁).trans (γ.le_endpoint hend_mem))
      refine (ih hγ₁_le).trans ?_
      dsimp only
      rw [liftAux_extend]
      exact le_append _ _ _

end MapAndLifts

end BasedPath

/-! ### Sharpness Counterexamples and Concrete Witnesses on Subset Lattices -/

section CounterexamplesAndWitnesses

private def maxPathFinTwoLeft : BotPath (Finset (Fin 2)) :=
  let hc0 : (⊥ : BotPath (Finset (Fin 2))).endpoint ⋖ ({0} : Finset (Fin 2)) := by
    rw [BasedPath.endpoint_bot]; exact Finset.empty_covBy_singleton 0
  let p0 := (⊥ : BotPath (Finset (Fin 2))).extend {0} hc0
  let hc01 : p0.endpoint ⋖ ({0, 1} : Finset (Fin 2)) := by
    rw [BasedPath.endpoint_extend]
    have h1 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
    have hins : insert (1 : Fin 2) {0} = ({0, 1} : Finset (Fin 2)) := by decide
    exact hins ▸ Finset.covBy_insert h1
  p0.extend {0, 1} hc01

private def maxPathFinTwoRight : BotPath (Finset (Fin 2)) :=
  let hc1 : (⊥ : BotPath (Finset (Fin 2))).endpoint ⋖ ({1} : Finset (Fin 2)) := by
    rw [BasedPath.endpoint_bot]; exact Finset.empty_covBy_singleton 1
  let p1 := (⊥ : BotPath (Finset (Fin 2))).extend {1} hc1
  let hc10 : p1.endpoint ⋖ ({0, 1} : Finset (Fin 2)) := by
    rw [BasedPath.endpoint_extend]
    have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
    exact Finset.covBy_insert h0
  p1.extend {0, 1} hc10

private lemma maxPathFinTwoLeft_endpoint : maxPathFinTwoLeft.endpoint = {0, 1} := by
  rw [maxPathFinTwoLeft, BasedPath.endpoint_extend]

private lemma maxPathFinTwoRight_endpoint : maxPathFinTwoRight.endpoint = {0, 1} := by
  rw [maxPathFinTwoRight, BasedPath.endpoint_extend]

private lemma maxPathFinTwoLeft_ne_right : maxPathFinTwoLeft ≠ maxPathFinTwoRight := by
  intro heq
  have h0 : ({0} : Finset (Fin 2)) ∈ maxPathFinTwoLeft := by
    simp [maxPathFinTwoLeft]
  have h0' : ({0} : Finset (Fin 2)) ∈ maxPathFinTwoRight := heq ▸ h0
  simp only [maxPathFinTwoRight, BasedPath.mem_extend, BasedPath.mem_bot] at h0'
  rcases h0' with h | h | h <;> exact absurd h (by decide)

/-- In `Finset (Fin 2)`, no subset `c` is simultaneously a chain, order-connected (`OrdConnected`),
has least element `⊥ = ∅`, and contains `⊤ = {0, 1}`: literal order-convexity forces both
incomparable atoms `{0}` and `{1}` into `c`. -/
theorem not_exists_ordConnected_chain_top_finset_fin_two :
    ¬ ∃ c : Set (Finset (Fin 2)),
      IsChain (· ≤ ·) c ∧ c.OrdConnected ∧ IsLeast c ⊥ ∧ ⊤ ∈ c := by
  rintro ⟨c, hchain, hord, hleast, htop⟩
  have h0_mem : ({0} : Finset (Fin 2)) ∈ c := hord.out hleast.1 htop ⟨bot_le, le_top⟩
  have h1_mem : ({1} : Finset (Fin 2)) ∈ c := hord.out hleast.1 htop ⟨bot_le, le_top⟩
  have hne : ({0} : Finset (Fin 2)) ≠ {1} := by decide
  rcases hchain h0_mem h1_mem hne with h01 | h10
  · exact absurd h01 (by decide)
  · exact absurd h10 (by decide)

/-- The bounded lattice homomorphism `f : Finset (Fin 1) →o Finset (Fin 2)` sending `∅ ↦ ∅` and
`{0} ↦ {0, 1}` violates the cover-or-collapse condition and admits two distinct monotone lifts
`g₁ ≠ g₂ : BotPath (Finset (Fin 1)) →o BotPath (Finset (Fin 2))` satisfying
`(gᵢ γ).endpoint = f γ.endpoint` for all `γ`. -/
theorem exists_ne_monotone_lift_finset_fin_one_two :
    ∃ (f : Finset (Fin 1) →o Finset (Fin 2))
      (g₁ g₂ : BotPath (Finset (Fin 1)) →o BotPath (Finset (Fin 2))),
      f ∅ = ∅ ∧ f {0} = {0, 1} ∧
      (∀ a b, f (a ⊔ b) = f a ⊔ f b) ∧ (∀ a b, f (a ⊓ b) = f a ⊓ f b) ∧
      g₁ ≠ g₂ ∧
      (∀ γ, (g₁ γ).endpoint = f γ.endpoint) ∧
      (∀ γ, (g₂ γ).endpoint = f γ.endpoint) := by
  let f : Finset (Fin 1) →o Finset (Fin 2) :=
    { toFun s := if (0 : Fin 1) ∈ s then {0, 1} else ∅
      monotone' a b hab := by
        dsimp only
        by_cases ha : (0 : Fin 1) ∈ a
        · have hb : (0 : Fin 1) ∈ b := hab ha; simp [ha, hb]
        · simp [ha] }
  let g₁ : BotPath (Finset (Fin 1)) →o BotPath (Finset (Fin 2)) :=
    { toFun γ := if ({0} : Finset (Fin 1)) ∈ γ then maxPathFinTwoLeft else ⊥
      monotone' γa γb hab := by
        dsimp only
        by_cases ha : ({0} : Finset (Fin 1)) ∈ γa
        · have hb : ({0} : Finset (Fin 1)) ∈ γb := hab ha; simp [ha, hb]
        · simp [ha] }
  let g₂ : BotPath (Finset (Fin 1)) →o BotPath (Finset (Fin 2)) :=
    { toFun γ := if ({0} : Finset (Fin 1)) ∈ γ then maxPathFinTwoRight else ⊥
      monotone' γa γb hab := by
        dsimp only
        by_cases ha : ({0} : Finset (Fin 1)) ∈ γa
        · have hb : ({0} : Finset (Fin 1)) ∈ γb := hab ha; simp [ha, hb]
        · simp [ha] }
  have hfin1 : ∀ s : Finset (Fin 1), s = ∅ ∨ s = {0} := by decide
  have hend_eq : ∀ γ : BotPath (Finset (Fin 1)),
      ({0} : Finset (Fin 1)) ∈ γ ↔ γ.endpoint = {0} := fun γ ↦ by
    refine ⟨fun h0 ↦ ?_, fun hend ↦ hend ▸ γ.endpoint_mem⟩
    rcases hfin1 γ.endpoint with hend | hend
    · rw [BasedPath.endpoint_eq_base_iff.mp hend, BasedPath.mem_bot] at h0
      exact absurd h0 (by decide)
    · exact hend
  refine ⟨f, g₁, g₂, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b; rcases hfin1 a with rfl | rfl <;> rcases hfin1 b with rfl | rfl <;> decide
  · intro a b; rcases hfin1 a with rfl | rfl <;> rcases hfin1 b with rfl | rfl <;> decide
  · intro h12
    have hc_one : (⊥ : BotPath (Finset (Fin 1))).endpoint ⋖ ({0} : Finset (Fin 1)) := by
      rw [BasedPath.endpoint_bot]; exact Finset.empty_covBy_singleton 0
    let γ_top := (⊥ : BotPath (Finset (Fin 1))).extend {0} hc_one
    have hmem_top : ({0} : Finset (Fin 1)) ∈ γ_top := BasedPath.mem_extend.mpr (Or.inl rfl)
    have hval : (if ({0} : Finset (Fin 1)) ∈ γ_top then maxPathFinTwoLeft else ⊥) =
        (if ({0} : Finset (Fin 1)) ∈ γ_top then maxPathFinTwoRight else ⊥) :=
      DFunLike.congr_fun h12 γ_top
    simp only [hmem_top, ↓reduceIte] at hval
    exact maxPathFinTwoLeft_ne_right hval
  · intro γ
    change (if ({0} : Finset (Fin 1)) ∈ γ then maxPathFinTwoLeft else ⊥).endpoint = f γ.endpoint
    by_cases h0 : ({0} : Finset (Fin 1)) ∈ γ
    · simp only [h0, ↓reduceIte, maxPathFinTwoLeft_endpoint, (hend_eq γ).mp h0]; decide
    · simp only [h0, ↓reduceIte, BasedPath.endpoint_bot]
      rcases hfin1 γ.endpoint with hend | hend
      · rw [hend]; decide
      · exact (h0 ((hend_eq γ).mpr hend)).elim
  · intro γ
    change (if ({0} : Finset (Fin 1)) ∈ γ then maxPathFinTwoRight else ⊥).endpoint = f γ.endpoint
    by_cases h0 : ({0} : Finset (Fin 1)) ∈ γ
    · simp only [h0, ↓reduceIte, maxPathFinTwoRight_endpoint, (hend_eq γ).mp h0]; decide
    · simp only [h0, ↓reduceIte, BasedPath.endpoint_bot]
      rcases hfin1 γ.endpoint with hend | hend
      · rw [hend]; decide
      · exact (h0 ((hend_eq γ).mpr hend)).elim

/-- Positive witness of `Order.BasedPath.map` on `Finset (Fin 2)`: the monotone restriction map
`s ↦ s ∩ {0}` satisfies the cover-or-collapse condition (exercising both cover preservation and
step collapse) and induces a unique monotone lift on `BotPath (Finset (Fin 2))` mapping both
maximal paths `{∅, {0}, {0, 1}}` and `{∅, {1}, {0, 1}}` to `{∅, {0}}`. -/
theorem map_inter_singleton_finset_fin_two :
    ∃ (f : Finset (Fin 2) →o Finset (Fin 2)) (hf₀ : f ⊥ = ⊥)
      (hcov : ∀ a b, a ⋖ b → f a = f b ∨ f a ⋖ f b)
      (δ₁ δ₂ : BotPath (Finset (Fin 2))),
      δ₁ ≠ δ₂ ∧ IsMax δ₁ ∧ IsMax δ₂ ∧
      (BasedPath.map f hf₀ hcov δ₁).carrier = {∅, {0}} ∧
      (BasedPath.map f hf₀ hcov δ₂).carrier = {∅, {0}} ∧
      ∀ g : BotPath (Finset (Fin 2)) →o BotPath (Finset (Fin 2)),
        (∀ γ, (g γ).endpoint = f γ.endpoint) → g = BasedPath.map f hf₀ hcov := by
  let f : Finset (Fin 2) →o Finset (Fin 2) :=
    { toFun s := s ∩ {0}
      monotone' _ _ hab := Finset.inter_subset_inter_right hab }
  have hf₀ : f ⊥ = ⊥ := by decide
  have hcov : ∀ a b : Finset (Fin 2), a ⋖ b → f a = f b ∨ f a ⋖ f b := by
    have hall : ∀ a b : Finset (Fin 2), a ⊂ b →
        (∀ c : Finset (Fin 2), ¬ (a ⊂ c ∧ c ⊂ b)) →
        a ∩ {0} = b ∩ {0} ∨
          (a ∩ {0} ⊂ b ∩ {0} ∧ ∀ c : Finset (Fin 2), ¬ (a ∩ {0} ⊂ c ∧ c ⊂ b ∩ {0})) := by decide
    intro a b ⟨hab, hnb⟩
    rcases hall a b hab (fun c ⟨h1, h2⟩ ↦ hnb h1 h2) with heq | ⟨hlt, hnc⟩
    · exact Or.inl heq
    · exact Or.inr ⟨hlt, fun c h1 h2 ↦ hnc c ⟨h1, h2⟩⟩
  have htop : ({0, 1} : Finset (Fin 2)) = ⊤ := by decide
  refine ⟨f, hf₀, hcov, maxPathFinTwoLeft, maxPathFinTwoRight, maxPathFinTwoLeft_ne_right,
    BasedPath.isMax_of_endpoint_eq_top (maxPathFinTwoLeft_endpoint.trans htop),
    BasedPath.isMax_of_endpoint_eq_top (maxPathFinTwoRight_endpoint.trans htop), ?_, ?_,
    fun g hg ↦ BasedPath.eq_map_of_endpoint_eq f hf₀ hcov g hg⟩
  · rw [BasedPath.carrier_map]
    have hcar : maxPathFinTwoLeft.carrier = {∅, {0}, {0, 1}} := by
      simp only [maxPathFinTwoLeft, BasedPath.carrier_extend, BasedPath.carrier_bot]; decide
    rw [hcar]; decide
  · rw [BasedPath.carrier_map]
    have hcar : maxPathFinTwoRight.carrier = {∅, {1}, {0, 1}} := by
      simp only [maxPathFinTwoRight, BasedPath.carrier_extend, BasedPath.carrier_bot]; decide
    rw [hcar]; decide

end CounterexamplesAndWitnesses

end Order
