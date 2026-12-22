module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.List.Chain
public import Mathlib.GroupTheory.Perm.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FinCases

/-!
# Discrete Morse Theory and Gradient Path Cancellation on Abstract Simplicial Complexes

Combinatorial discrete Morse theory and Hersh's simultaneous multi-pair gradient path cancellation
on `AbstractSimplicialComplex ι` over arbitrary vertex universes `ι : Type u` under standard Lean
axioms:

1. **Discrete vector fields**: `IsCodimOneFace`, `DiscreteVectorField`, `IsCritical`,
   `criticalSimplices`, `criticalCount`, and `IsOptimal`.
2. **Gradient paths and height rankings**: `GradStep`, `IsGradientPath`, `IsGradientVectorField`,
   `IsFaceToCritPath`, `IsGradientVectorField.of_height`, and `IsGradientVectorField.exists_height`.
3. **Forman's single-pair cancellation (`reversePath`)**: `reversePath`,
   `isCritical_reversePath_iff`, `criticalCount_reversePath_{succ,base,of_ne}`,
   `IsGradientVectorField.reversePath`, and sink invariance `isFaceToCritPath_reversePath_iff`.
4. **Hersh's simultaneous multi-pair cancellation (`cancelPairs`)**: `cancelPairs`,
   `IsGradientVectorField.cancelPairs`, `isCritical_cancelPairs_iff`,
   `criticalCount_cancelPairs_{succ,base,of_ne}`, and the `Fin 3` witness
   `exists_cancelPairs_two_fin_three`.

## References

* Anupam Mondal, Sajal Mukherjee, Kuldeep Saha, *Corrigendum to "Topology of matching complexes
  of complete graphs via discrete Morse theory'' [arXiv:2305.02973, Discrete Math. Theor.
  Comput. Sci. 26:3#13 (2024)]*, arXiv:2505.01477 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset

universe u

namespace AbstractSimplicialComplex

/-! ### 1. Codimension-one faces and discrete vector fields -/

section DiscreteVectorField

variable {ι : Type u}

/-- A finite set `α` is a **codimension-one face** of `β` if `α ⊂ β` and `β.card = α.card + 1`. -/
@[expose]
def IsCodimOneFace (α β : Finset ι) : Prop :=
  α ⊂ β ∧ β.card = α.card + 1

/-- Definitional unfolding of `AbstractSimplicialComplex.IsCodimOneFace`. -/
theorem isCodimOneFace_def (α β : Finset ι) :
    IsCodimOneFace α β ↔ α ⊂ β ∧ β.card = α.card + 1 :=
  Iff.rfl

/-- Equivalence characterization of `AbstractSimplicialComplex.IsCodimOneFace` for `grind`. -/
@[grind =]
theorem isCodimOneFace_iff {α β : Finset ι} :
    IsCodimOneFace α β ↔ α ⊂ β ∧ β.card = α.card + 1 :=
  Iff.rfl

/-- Strict inclusion projection from `IsCodimOneFace`. -/
theorem IsCodimOneFace.ssubset {α β : Finset ι} (h : IsCodimOneFace α β) : α ⊂ β :=
  h.1

/-- Cardinality equation from `IsCodimOneFace`. -/
theorem IsCodimOneFace.card_eq {α β : Finset ι} (h : IsCodimOneFace α β) :
    β.card = α.card + 1 :=
  h.2

/-- `IsCodimOneFace α β` holds iff `α = β.erase x` for some `x ∈ β`. -/
theorem isCodimOneFace_iff_exists_erase [DecidableEq ι] {α β : Finset ι} :
    IsCodimOneFace α β ↔ ∃ x ∈ β, α = β.erase x := by
  constructor
  · rintro ⟨hsub, hcard⟩
    obtain ⟨x, hxβ, hxα⟩ := Finset.exists_of_ssubset hsub
    refine ⟨x, hxβ, Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_⟩
    · exact Finset.mem_erase.mpr ⟨fun hyx ↦ hxα (hyx ▸ hy), hsub.1 hy⟩
    · rw [Finset.card_erase_of_mem hxβ]; omega
  · rintro ⟨x, hxβ, rfl⟩
    refine ⟨Finset.erase_ssubset hxβ, ?_⟩
    rw [Finset.card_erase_of_mem hxβ]
    have := Finset.card_pos.mpr ⟨x, hxβ⟩; omega

/-- Inserting a fresh vertex `x ∉ α` exhibits `α` as a codimension-one face of `insert x α`. -/
theorem isCodimOneFace_insert [DecidableEq ι] {α : Finset ι} {x : ι} (hx : x ∉ α) :
    IsCodimOneFace α (insert x α) :=
  ⟨Finset.ssubset_insert hx, Finset.card_insert_of_notMem hx⟩

/-- A codimension-one face of a simplex in `K` with at least two vertices belongs to `K`. -/
theorem IsCodimOneFace.mem_of_mem {K : AbstractSimplicialComplex ι} {α β : Finset ι}
    (hαβ : IsCodimOneFace α β) (hβ : β ∈ K) (hcard : 2 ≤ β.card) : α ∈ K := by
  have hαne : α.Nonempty := Finset.card_pos.mp (by have := hαβ.2; omega)
  exact (K.isRelLowerSet_faces hβ).2 hαβ.1.1 hαne

/-- A **discrete vector field** on an abstract simplicial complex `K` is a partial matching
pairing simplices `α ∈ K` with codimension-one cofaces `β ∈ K` such that every simplex belongs to
at most one matched pair. -/
@[ext]
structure DiscreteVectorField (K : AbstractSimplicialComplex ι) where
  /-- Upward partner `β` of a lower simplex `α` in a matched pair `(α, β)`. -/
  up : Finset ι → Option (Finset ι)
  /-- Downward partner `α` of an upper simplex `β` in a matched pair `(α, β)`. -/
  down : Finset ι → Option (Finset ι)
  /-- Every upward match `(α, β)` consists of faces of `K` with `α` a codimension-1 face of `β`. -/
  up_mem : ∀ {α β}, up α = some β → α ∈ K ∧ β ∈ K ∧ IsCodimOneFace α β
  /-- Upward and downward partner maps are mutual partial inverses. -/
  up_iff_down : ∀ {α β}, up α = some β ↔ down β = some α
  /-- No simplex is simultaneously an upper element and a lower element of matched pairs. -/
  up_none_of_down_some : ∀ {σ α}, down σ = some α → up σ = none
  /-- Simplices outside `K` have no upward partner. -/
  up_eq_none_of_notMem : ∀ {σ}, σ ∉ K → up σ = none
  /-- Simplices outside `K` have no downward partner. -/
  down_eq_none_of_notMem : ∀ {σ}, σ ∉ K → down σ = none

namespace DiscreteVectorField

variable {K : AbstractSimplicialComplex ι}

/-- The empty discrete vector field on `K`, in which every simplex of `K` is critical. -/
def empty (K : AbstractSimplicialComplex ι) : DiscreteVectorField K where
  up _ := none
  down _ := none
  up_mem h := by cases h
  up_iff_down := by simp
  up_none_of_down_some h := by cases h
  up_eq_none_of_notMem _ := rfl
  down_eq_none_of_notMem _ := rfl

@[simp, grind =]
theorem empty_up (K : AbstractSimplicialComplex ι) (σ : Finset ι) :
    (empty K).up σ = none := by rfl

@[simp, grind =]
theorem empty_down (K : AbstractSimplicialComplex ι) (σ : Finset ι) :
    (empty K).down σ = none := by rfl

/-- If `V.up α = some β`, then `V.down β = some α`. -/
theorem down_of_up {V : DiscreteVectorField K} {α β : Finset ι} (h : V.up α = some β) :
    V.down β = some α := V.up_iff_down.mp h

/-- If `V.down β = some α`, then `V.up α = some β`. -/
theorem up_of_down {V : DiscreteVectorField K} {α β : Finset ι} (h : V.down β = some α) :
    V.up α = some β := V.up_iff_down.mpr h

/-- Every downward match `(β, α)` consists of faces of `K` with `α` a codimension-one face of
`β`. -/
theorem down_mem {V : DiscreteVectorField K} {β α : Finset ι} (h : V.down β = some α) :
    α ∈ K ∧ β ∈ K ∧ IsCodimOneFace α β := V.up_mem (V.up_of_down h)

/-- `V.up` is injective on matched simplices. -/
theorem up_injective {V : DiscreteVectorField K} {α₁ α₂ β : Finset ι}
    (h₁ : V.up α₁ = some β) (h₂ : V.up α₂ = some β) : α₁ = α₂ := by
  have d₁ := V.down_of_up h₁; have d₂ := V.down_of_up h₂; rw [d₁] at d₂; exact Option.some.inj d₂

/-- `V.down` is injective on matched simplices. -/
theorem down_injective {V : DiscreteVectorField K} {α β₁ β₂ : Finset ι}
    (h₁ : V.down β₁ = some α) (h₂ : V.down β₂ = some α) : β₁ = β₂ := by
  have u₁ := V.up_of_down h₁; have u₂ := V.up_of_down h₂; rw [u₁] at u₂; exact Option.some.inj u₂

/-- A simplex with an upward partner has no downward partner. -/
theorem down_none_of_up_some {V : DiscreteVectorField K} {σ β : Finset ι}
    (h : V.up σ = some β) : V.down σ = none := by
  cases hd : V.down σ with
  | none => rfl
  | some α => rw [V.up_none_of_down_some hd] at h; cases h

/-- A simplex `σ ∈ K` is **critical** with respect to `V` if it is unmatched both upward and
downward. -/
@[expose]
def IsCritical (V : DiscreteVectorField K) (σ : Finset ι) : Prop :=
  σ ∈ K ∧ V.up σ = none ∧ V.down σ = none

/-- Definitional unfolding of `DiscreteVectorField.IsCritical`. -/
theorem isCritical_def (V : DiscreteVectorField K) (σ : Finset ι) :
    V.IsCritical σ ↔ σ ∈ K ∧ V.up σ = none ∧ V.down σ = none := Iff.rfl

/-- Equivalence characterization of `DiscreteVectorField.IsCritical` for `grind`. -/
@[grind =]
theorem isCritical_iff {V : DiscreteVectorField K} {σ : Finset ι} :
    V.IsCritical σ ↔ σ ∈ K ∧ V.up σ = none ∧ V.down σ = none := Iff.rfl

/-- Every critical simplex belongs to `K`. -/
theorem IsCritical.mem {V : DiscreteVectorField K} {σ : Finset ι} (h : V.IsCritical σ) :
    σ ∈ K := h.1

/-- A critical simplex has no upward partner. -/
theorem IsCritical.up_eq_none {V : DiscreteVectorField K} {σ : Finset ι} (h : V.IsCritical σ) :
    V.up σ = none := h.2.1

/-- A critical simplex has no downward partner. -/
theorem IsCritical.down_eq_none {V : DiscreteVectorField K} {σ : Finset ι} (h : V.IsCritical σ) :
    V.down σ = none := h.2.2

@[simp, grind =]
theorem isCritical_empty_iff (K : AbstractSimplicialComplex ι) (σ : Finset ι) :
    (empty K).IsCritical σ ↔ σ ∈ K := by simp [IsCritical]

section FiniteCounts

variable [Finite ι]

/-- The finite set of critical `p`-simplices (`σ.card = p + 1`) of `V` on `K`. -/
noncomputable def criticalSimplices (V : DiscreteVectorField K) (p : ℕ) : Finset (Finset ι) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  exact Finset.univ.filter fun σ ↦ σ.card = p + 1 ∧ V.IsCritical σ

/-- Membership characterization for `DiscreteVectorField.criticalSimplices`. -/
@[simp, grind =]
theorem mem_criticalSimplices_iff {V : DiscreteVectorField K} {p : ℕ} {σ : Finset ι} :
    σ ∈ V.criticalSimplices p ↔ σ.card = p + 1 ∧ V.IsCritical σ := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  simp [criticalSimplices]

/-- The number `c_p(V)` of critical `p`-simplices of `V` on `K`. -/
noncomputable def criticalCount (V : DiscreteVectorField K) (p : ℕ) : ℕ :=
  (V.criticalSimplices p).card

/-- Definitional formula for `DiscreteVectorField.criticalCount`. -/
theorem criticalCount_def (V : DiscreteVectorField K) (p : ℕ) :
    V.criticalCount p = (V.criticalSimplices p).card := by rfl

end FiniteCounts

/-! ### 2. Gradient steps, gradient paths, acyclicity, and height rankings -/

/-- One-step gradient transition `α ↗ β ↘ α'` in `V`: `V.up α = some β` and `α'` is a
codimension-one face of `β` distinct from `α`. -/
@[expose]
def GradStep (V : DiscreteVectorField K) (α α' : Finset ι) : Prop :=
  ∃ β, V.up α = some β ∧ IsCodimOneFace α' β ∧ α' ≠ α

/-- Definitional unfolding of `DiscreteVectorField.GradStep`. -/
theorem gradStep_def (V : DiscreteVectorField K) (α α' : Finset ι) :
    V.GradStep α α' ↔ ∃ β, V.up α = some β ∧ IsCodimOneFace α' β ∧ α' ≠ α := Iff.rfl

/-- Equivalence characterization of `DiscreteVectorField.GradStep` for `grind`. -/
@[grind =]
theorem gradStep_iff {V : DiscreteVectorField K} {α α' : Finset ι} :
    V.GradStep α α' ↔ ∃ β, V.up α = some β ∧ IsCodimOneFace α' β ∧ α' ≠ α := Iff.rfl

/-- A gradient step preserves simplex cardinality (dimension) and keeps simplices inside `K`. -/
theorem GradStep.mem_and_card_eq {V : DiscreteVectorField K} {α α' : Finset ι}
    (h : V.GradStep α α') : α ∈ K ∧ α' ∈ K ∧ α'.card = α.card := by
  obtain ⟨β, hup, hface, _⟩ := h
  obtain ⟨hαK, hβK, hαβ⟩ := V.up_mem hup
  have hβ2 : 2 ≤ β.card := by
    have := Finset.card_pos.mpr (K.isRelLowerSet_faces hαK).1; have := hαβ.2; omega
  exact ⟨hαK, hface.mem_of_mem hβK hβ2, by have := hface.2; have := hαβ.2; omega⟩

/-- A `V`-**gradient path** is a nonempty list of simplices in `K` consecutive pairs of which are
related by `V.GradStep`. -/
@[expose]
def IsGradientPath (V : DiscreteVectorField K) (γ : List (Finset ι)) : Prop :=
  γ ≠ [] ∧ (∀ α ∈ γ, α ∈ K) ∧ γ.IsChain V.GradStep

/-- Definitional unfolding of `DiscreteVectorField.IsGradientPath`. -/
theorem isGradientPath_def (V : DiscreteVectorField K) (γ : List (Finset ι)) :
    V.IsGradientPath γ ↔ γ ≠ [] ∧ (∀ α ∈ γ, α ∈ K) ∧ γ.IsChain V.GradStep := Iff.rfl

/-- Every singleton `[α]` with `α ∈ K` is a trivial `V`-gradient path. -/
theorem isGradientPath_singleton {V : DiscreteVectorField K} {α : Finset ι} (hα : α ∈ K) :
    V.IsGradientPath [α] :=
  ⟨List.cons_ne_nil _ _, by simpa using hα, List.isChain_singleton _⟩

/-- Every simplex along a `V`-gradient path has the same cardinality as its head. -/
theorem IsGradientPath.card_eq_head {V : DiscreteVectorField K} {γ : List (Finset ι)}
    (hγ : V.IsGradientPath γ) {α : Finset ι} (hα : α ∈ γ) :
    α.card = (γ.head hγ.1).card := by
  have haux : ∀ {l : List (Finset ι)} (hl : l ≠ []), l.IsChain V.GradStep →
      ∀ a ∈ l, a.card = (l.head hl).card := by
    intro l; induction l with
    | nil => intro hl; exact (hl rfl).elim
    | cons x xs ih =>
      intro _ hchain a ha; simp only [List.head_cons]
      rcases List.mem_cons.mp ha with rfl | hxs
      · rfl
      · cases xs with
        | nil => cases hxs
        | cons y ys =>
          rw [List.isChain_cons_cons] at hchain
          have hyx := (hchain.1.mem_and_card_eq).2.2
          have hrec := ih (List.cons_ne_nil y ys) hchain.2 a hxs
          simp only [List.head_cons] at hrec; omega
  exact haux hγ.1 hγ.2.2 α hα

/-- A discrete vector field `V` is a **gradient vector field** if it admits no non-trivial closed
gradient path. -/
@[expose]
def IsGradientVectorField (V : DiscreteVectorField K) : Prop :=
  ∀ γ, V.IsGradientPath γ → (h : 2 ≤ γ.length) →
    γ.getLast (List.ne_nil_of_length_pos (by omega)) ≠
      γ.head (List.ne_nil_of_length_pos (by omega))

/-- Definitional unfolding of `DiscreteVectorField.IsGradientVectorField`. -/
theorem isGradientVectorField_def (V : DiscreteVectorField K) :
    V.IsGradientVectorField ↔
      ∀ γ, V.IsGradientPath γ → (h : 2 ≤ γ.length) →
        γ.getLast (List.ne_nil_of_length_pos (by omega)) ≠
          γ.head (List.ne_nil_of_length_pos (by omega)) := Iff.rfl

/-- The empty discrete vector field is a gradient vector field. -/
theorem isGradientVectorField_empty (K : AbstractSimplicialComplex ι) :
    (empty K).IsGradientVectorField := by
  intro γ hγ hlen
  rcases γ with _ | ⟨x, _ | ⟨y, ys⟩⟩
  · simp at hlen
  · simp at hlen
  · obtain ⟨β, hup, _⟩ := (List.isChain_cons_cons.mp hγ.2.2).1; simp at hup

private lemma isChain_gradStep_lt_of_height {V : DiscreteVectorField K} {f : Finset ι → ℕ}
    (hf : ∀ ⦃α α'⦄, V.GradStep α α' → f α' < f α) :
    ∀ {γ : List (Finset ι)}, γ.IsChain V.GradStep → (h : 2 ≤ γ.length) →
      f (γ.getLast (List.ne_nil_of_length_pos (by omega))) <
        f (γ.head (List.ne_nil_of_length_pos (by omega)))
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | x :: y :: ys, hchain, _ => by
    rw [List.isChain_cons_cons] at hchain; have hxy : f y < f x := hf hchain.1
    cases ys with
    | nil => simpa using hxy
    | cons z zs =>
      have hrec := isChain_gradStep_lt_of_height hf hchain.2 (by simp)
      simp only [List.getLast_cons (List.cons_ne_nil y (z :: zs)), List.head_cons] at hrec ⊢
      exact Nat.lt_trans hrec hxy

/-- Sufficient criterion for acyclicity: if `f : Finset ι → ℕ` strictly decreases along every
`V.GradStep`, then `V` is a gradient vector field. -/
theorem IsGradientVectorField.of_height {V : DiscreteVectorField K} (f : Finset ι → ℕ)
    (hf : ∀ ⦃α α'⦄, V.GradStep α α' → f α' < f α) : V.IsGradientVectorField := by
  intro γ hγ hlen heq
  have hlt := isChain_gradStep_lt_of_height hf hγ.2.2 hlen
  rw [heq] at hlt; exact Nat.lt_irrefl _ hlt

/-- Converse height characterization on finite vertex sets: every gradient vector field admits an
`ℕ`-valued rank function strictly decreasing along all gradient steps. -/
theorem IsGradientVectorField.exists_height [Finite ι] {V : DiscreteVectorField K}
    (hV : V.IsGradientVectorField) :
    ∃ f : Finset ι → ℕ, ∀ ⦃α α'⦄, V.GradStep α α' → f α' < f α := by
  classical
  cases nonempty_fintype ι
  let Reach (α τ : Finset ι) : Prop :=
    ∃ γ : List (Finset ι), ∃ hne : γ ≠ [],
      V.IsGradientPath γ ∧ γ.head hne = α ∧ γ.getLast hne = τ
  have hcons : ∀ {α α' : Finset ι} {γ : List (Finset ι)} (hne : γ ≠ []),
      α ∈ K → V.GradStep α α' → V.IsGradientPath γ → γ.head hne = α' →
      V.IsGradientPath (α :: γ) := by
    intro α α' γ hne hαK hstep hpath hhead
    refine ⟨List.cons_ne_nil _ _, fun x hx ↦ ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact hαK
      · exact hpath.2.1 x hx'
    · cases γ with
      | nil => exact (hne rfl).elim
      | cons y ys =>
        simp only [List.head_cons] at hhead; subst hhead
        exact List.isChain_cons_cons.mpr ⟨hstep, hpath.2.2⟩
  refine ⟨fun α ↦ (Finset.univ.filter (Reach α)).card, fun α α' hstep ↦ ?_⟩
  obtain ⟨hαK, _, _⟩ := hstep.mem_and_card_eq
  apply Finset.card_lt_card; rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun τ hτ ↦ ?_, fun heq ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    obtain ⟨γ, hne, hpath, hhead, hlast⟩ := hτ
    exact ⟨α :: γ, List.cons_ne_nil _ _, hcons hne hαK hstep hpath hhead, rfl,
      by simp [List.getLast_cons hne, hlast]⟩
  · have hα_mem : α ∈ Finset.univ.filter (Reach α) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨[α], List.cons_ne_nil _ _, isGradientPath_singleton hαK, rfl, rfl⟩
    rw [← heq] at hα_mem; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα_mem
    obtain ⟨γ, hne, hpath, hhead, hlast⟩ := hα_mem
    have hlen : 2 ≤ (α :: γ).length := by
      have := List.length_pos_of_ne_nil hne; simp only [List.length_cons]; omega
    exact hV (α :: γ) (hcons hne hαK hstep hpath hhead) hlen
      (by simp [List.getLast_cons hne, hlast])

/-- A gradient vector field `V` is **optimal** on `K` if it minimizes the number of critical
simplices simultaneously in every dimension among all gradient vector fields on `K`. -/
def IsOptimal [Finite ι] (V : DiscreteVectorField K) : Prop :=
  V.IsGradientVectorField ∧
    ∀ W : DiscreteVectorField K, W.IsGradientVectorField →
      ∀ p, V.criticalCount p ≤ W.criticalCount p

/-- Definitional unfolding of `DiscreteVectorField.IsOptimal`. -/
theorem isOptimal_def [Finite ι] (V : DiscreteVectorField K) :
    V.IsOptimal ↔
      V.IsGradientVectorField ∧
        ∀ W : DiscreteVectorField K, W.IsGradientVectorField →
          ∀ p, V.criticalCount p ≤ W.criticalCount p := by rfl

/-- A `V`-gradient path `γ` starting from a codimension-one face of `η` and ending at `σ`. -/
@[expose]
def IsFaceToCritPath (V : DiscreteVectorField K) (η σ : Finset ι) (γ : List (Finset ι)) : Prop :=
  ∃ hne : γ ≠ [], V.IsGradientPath γ ∧ IsCodimOneFace (γ.head hne) η ∧ γ.getLast hne = σ

/-- Definitional unfolding of `DiscreteVectorField.IsFaceToCritPath`. -/
theorem isFaceToCritPath_def (V : DiscreteVectorField K) (η σ : Finset ι) (γ : List (Finset ι)) :
    V.IsFaceToCritPath η σ γ ↔
      ∃ hne : γ ≠ [], V.IsGradientPath γ ∧ IsCodimOneFace (γ.head hne) η ∧ γ.getLast hne = σ :=
  Iff.rfl

/-- Every simplex along an `IsFaceToCritPath η σ γ` has cardinality `η.card - 1`, and
`η.card = σ.card + 1`. -/
theorem IsFaceToCritPath.card_eq {V : DiscreteVectorField K} {η σ : Finset ι}
    {γ : List (Finset ι)} (h : V.IsFaceToCritPath η σ γ) :
    η.card = σ.card + 1 ∧ ∀ α ∈ γ, η.card = α.card + 1 := by
  obtain ⟨hne, hγ, hhead, hlast⟩ := h
  have hσcard : σ.card = (γ.head hne).card := hlast ▸ hγ.card_eq_head (List.getLast_mem hne)
  refine ⟨by have := hhead.2; omega, fun α hα ↦ ?_⟩
  have := hγ.card_eq_head hα; have := hhead.2; omega

/-! ### 3. Forman's single-pair cancellation (`reversePath`) -/

private lemma isGradientPath_take {V : DiscreteVectorField K} {γ : List (Finset ι)}
    (hγ : V.IsGradientPath γ) {n : ℕ} (hn : 1 ≤ n) :
    V.IsGradientPath (γ.take n) := by
  rcases hγ with ⟨hne, hmem, hchain⟩
  refine ⟨?_, fun α hα ↦ hmem α (List.mem_of_mem_take hα), hchain.take n⟩
  intro hnil
  have hlen := congrArg List.length hnil
  simp only [List.length_take, List.length_nil] at hlen
  have := List.length_pos_of_ne_nil hne; omega

private lemma isGradientPath_drop {V : DiscreteVectorField K} {γ : List (Finset ι)}
    (hγ : V.IsGradientPath γ) {n : ℕ} (hn : n < γ.length) :
    V.IsGradientPath (γ.drop n) := by
  rcases hγ with ⟨_, hmem, hchain⟩
  refine ⟨?_, fun α hα ↦ hmem α (List.mem_of_mem_drop hα), hchain.drop n⟩
  intro hnil
  have hlen := congrArg List.length hnil
  simp only [List.length_drop, List.length_nil] at hlen; omega

private lemma isGradientPath_append {V : DiscreteVectorField K} {γ₁ γ₂ : List (Finset ι)}
    (h₁ : V.IsGradientPath γ₁) (h₂ : V.IsGradientPath γ₂)
    (hlink : V.GradStep (γ₁.getLast h₁.1) (γ₂.head h₂.1)) :
    V.IsGradientPath (γ₁ ++ γ₂) := by
  refine ⟨List.append_ne_nil_of_left_ne_nil h₁.1 _, fun α hα ↦ ?_, ?_⟩
  · rcases List.mem_append.mp hα with h | h
    · exact h₁.2.1 α h
    · exact h₂.2.1 α h
  · exact h₁.2.2.append h₂.2.2 (fun _ hx _ hy ↦ by
      rw [List.getLast?_eq_some_getLast h₁.1] at hx
      rw [List.head?_eq_some_head h₂.1] at hy
      cases hx; cases hy; exact hlink)

private lemma isGradientPath_nodup {V : DiscreteVectorField K} (hV : V.IsGradientVectorField)
    {γ : List (Finset ι)} (hγ : V.IsGradientPath γ) : γ.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  have haux : ∀ (i j : Fin γ.length), γ[i.val] = γ[j.val] → i.val < j.val → False := by
    intro i j hij hlt
    let sub := (γ.drop i.val).take (j.val - i.val + 1)
    have hsub : V.IsGradientPath sub :=
      isGradientPath_take (isGradientPath_drop hγ i.isLt) (by omega)
    have hsub_len : 2 ≤ sub.length := by
      simp only [sub, List.length_take, List.length_drop]; have := j.isLt; omega
    have hhead_eq : sub.head (List.ne_nil_of_length_pos (by omega)) = γ[i.val] := by
      simp [sub, List.head_take, List.head_drop]
    have hlast_eq : sub.getLast (List.ne_nil_of_length_pos (by omega)) = γ[j.val] := by
      rw [List.getLast_eq_getElem]
      simp only [sub, List.length_take, List.length_drop, List.getElem_take, List.getElem_drop]
      have hidx : i.val + (min (j.val - i.val + 1) (γ.length - i.val) - 1) = j.val := by
        have := j.isLt; omega
      simp_rw [hidx]
    exact hV sub hsub hsub_len (hlast_eq.trans (hij.symm.trans hhead_eq.symm))
  intro i j (hij : γ[i.val] = γ[j.val])
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact haux i j hij hlt
  · exact haux j i hij.symm hgt

private abbrev CanReversePath (V : DiscreteVectorField K) (η : Finset ι) (γ : List (Finset ι)) :
    Prop :=
  V.IsGradientVectorField ∧ V.IsCritical η ∧ ∃ σ, V.IsCritical σ ∧ V.IsFaceToCritPath η σ γ

private noncomputable def revHigh (V : DiscreteVectorField K) (η : Finset ι)
    (γ : List (Finset ι)) (hchain : γ.IsChain V.GradStep) : Fin γ.length → Finset ι
  | ⟨0, _⟩ => η
  | ⟨k + 1, hk⟩ => Classical.choose (List.isChain_iff_getElem.mp hchain k hk)

private lemma revHigh_zero {V : DiscreteVectorField K} {η : Finset ι} {γ : List (Finset ι)}
    (hchain : γ.IsChain V.GradStep) (h0 : 0 < γ.length) :
    revHigh V η γ hchain ⟨0, h0⟩ = η := rfl

private lemma revHigh_succ_spec {V : DiscreteVectorField K} {η : Finset ι} {γ : List (Finset ι)}
    (hchain : γ.IsChain V.GradStep) (k : ℕ) (hk : k + 1 < γ.length) :
    V.up γ[k] = some (revHigh V η γ hchain ⟨k + 1, hk⟩) ∧
      IsCodimOneFace γ[k + 1] (revHigh V η γ hchain ⟨k + 1, hk⟩) ∧
      γ[k + 1] ≠ γ[k] :=
  Classical.choose_spec (List.isChain_iff_getElem.mp hchain k hk)

private lemma revHigh_mem_and_face {V : DiscreteVectorField K} {η σ : Finset ι}
    (hη : V.IsCritical η) {γ : List (Finset ι)} (hγ : V.IsFaceToCritPath η σ γ)
    (i : Fin γ.length) :
    γ[i] ∈ K ∧ revHigh V η γ hγ.choose_spec.1.2.2 i ∈ K ∧
      IsCodimOneFace γ[i] (revHigh V η γ hγ.choose_spec.1.2.2 i) := by
  rcases i with ⟨_ | k, hi⟩
  · refine ⟨hγ.choose_spec.1.2.1 _ (List.getElem_mem hi), hη.1, ?_⟩
    simpa [revHigh, List.head_eq_getElem_zero] using hγ.choose_spec.2.1
  · obtain ⟨hup, hface, _⟩ := revHigh_succ_spec (η := η) hγ.choose_spec.1.2.2 k hi
    exact ⟨hγ.choose_spec.1.2.1 _ (List.getElem_mem hi), (V.up_mem hup).2.1, hface⟩

private lemma revHigh_injective {V : DiscreteVectorField K} (hV : V.IsGradientVectorField)
    {η σ : Finset ι} (hη : V.IsCritical η) {γ : List (Finset ι)}
    (hγ : V.IsFaceToCritPath η σ γ) :
    Function.Injective (revHigh V η γ hγ.choose_spec.1.2.2) := by
  have hnodup := List.nodup_iff_injective_getElem.mp (isGradientPath_nodup hV hγ.choose_spec.1)
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  cases i with
  | zero =>
    cases j with
    | zero => rfl
    | succ k =>
      obtain ⟨hup, _, _⟩ := revHigh_succ_spec (η := η) hγ.choose_spec.1.2.2 k hj
      rw [revHigh_zero] at heq; rw [← heq] at hup
      have hd := V.down_of_up hup; rw [hη.2.2] at hd; cases hd
  | succ k =>
    cases j with
    | zero =>
      obtain ⟨hup, _, _⟩ := revHigh_succ_spec (η := η) hγ.choose_spec.1.2.2 k hi
      rw [revHigh_zero] at heq; rw [heq] at hup
      have hd := V.down_of_up hup; rw [hη.2.2] at hd; cases hd
    | succ l =>
      obtain ⟨hup_k, _, _⟩ := revHigh_succ_spec (η := η) hγ.choose_spec.1.2.2 k hi
      obtain ⟨hup_l, _, _⟩ := revHigh_succ_spec (η := η) hγ.choose_spec.1.2.2 l hj
      rw [heq] at hup_k
      have hfin : (⟨k, by omega⟩ : Fin γ.length) = ⟨l, by omega⟩ :=
        hnodup (V.up_injective hup_k hup_l)
      exact Fin.ext (by simpa using congrArg Fin.val hfin)

private lemma revLow_ne_revHigh {V : DiscreteVectorField K} {η σ : Finset ι}
    {γ : List (Finset ι)} (hγ : V.IsFaceToCritPath η σ γ) (i j : Fin γ.length) :
    γ[i] ≠ revHigh V η γ hγ.choose_spec.1.2.2 j := by
  intro heq
  have hi_card := (hγ.card_eq).2 γ[i] (List.getElem_mem i.isLt)
  rcases j with ⟨_ | k, hj⟩
  · simp only [revHigh] at heq; rw [heq] at hi_card; omega
  · obtain ⟨hup, _, _⟩ := revHigh_succ_spec (η := η) hγ.choose_spec.1.2.2 k hj
    have hk_card := (hγ.card_eq).2 γ[k] (List.getElem_mem (by omega))
    have hβ_card := (V.up_mem hup).2.2.2; rw [← heq] at hβ_card; omega

private lemma revHigh_up_eq_none {V : DiscreteVectorField K} {η σ : Finset ι}
    (hη : V.IsCritical η) {γ : List (Finset ι)} (hγ : V.IsFaceToCritPath η σ γ)
    (i : Fin γ.length) :
    V.up (revHigh V η γ hγ.choose_spec.1.2.2 i) = none := by
  rcases i with ⟨_ | k, hi⟩
  · exact hη.2.1
  · obtain ⟨hup, _, _⟩ := revHigh_succ_spec (η := η) hγ.choose_spec.1.2.2 k hi
    exact V.up_none_of_down_some (V.down_of_up hup)

private lemma getElem_eq_getLast {l : List (Finset ι)} (hne : l ≠ []) {k : ℕ}
    (hk : k < l.length) (hlast : k = l.length - 1) : l[k] = l.getLast hne := by
  rw [List.getLast_eq_getElem]; congr 1

private lemma revLow_down_eq_none {V : DiscreteVectorField K} {η σ : Finset ι}
    (hσ : V.IsCritical σ) {γ : List (Finset ι)} (hγ : V.IsFaceToCritPath η σ γ)
    (i : Fin γ.length) :
    V.down γ[i] = none := by
  by_cases hlt : i.val + 1 < γ.length
  · obtain ⟨hup, _, _⟩ := revHigh_succ_spec (η := η) hγ.choose_spec.1.2.2 i.val hlt
    exact V.down_none_of_up_some hup
  · have hget : γ[i] = σ :=
      (getElem_eq_getLast hγ.choose i.isLt (by have := i.isLt; omega)).trans hγ.choose_spec.2.2
    rw [hget]; exact hσ.2.2

private noncomputable def reversePathValid (V : DiscreteVectorField K) (η : Finset ι)
    (γ : List (Finset ι)) (h : CanReversePath V η γ) : DiscreteVectorField K := by
  classical
  have hV := h.1; have hη := h.2.1
  let σ := Classical.choose h.2.2
  have hσ := (Classical.choose_spec h.2.2).1
  have hγ := (Classical.choose_spec h.2.2).2
  let high := revHigh V η γ hγ.choose_spec.1.2.2
  exact
    { up := fun τ ↦
        if hlow : ∃ i : Fin γ.length, γ[i] = τ then some (high (Classical.choose hlow))
        else V.up τ
      down := fun τ ↦
        if hhigh : ∃ i : Fin γ.length, high i = τ then some γ[Classical.choose hhigh]
        else V.down τ
      up_mem := by
        intro α β hup; split_ifs at hup with hlow
        · cases hup; set i := Classical.choose hlow
          have hi : γ[i] = α := Classical.choose_spec hlow
          obtain ⟨h1, h2, h3⟩ := revHigh_mem_and_face hη hγ i
          exact ⟨hi ▸ h1, h2, hi ▸ h3⟩
        · exact V.up_mem hup
      up_iff_down := by
        intro α β
        have hnodup := List.nodup_iff_injective_getElem.mp
          (isGradientPath_nodup hV hγ.choose_spec.1)
        have hinj_high := revHigh_injective hV hη hγ
        constructor
        · intro hup; split_ifs at hup with hlow
          · cases hup; set i := Classical.choose hlow
            have hi : γ[i] = α := Classical.choose_spec hlow
            split_ifs with hhigh
            · exact (congrArg (fun k : Fin γ.length ↦ some γ[k])
                (hinj_high (Classical.choose_spec hhigh))).trans (congrArg some hi)
            · exact (hhigh ⟨i, rfl⟩).elim
          · split_ifs with hhigh
            · exfalso; obtain ⟨⟨_ | k, hj⟩, rfl⟩ := hhigh
              · have hd := V.down_of_up hup; dsimp only [high, revHigh] at hd
                rw [hη.2.2] at hd; cases hd
              · obtain ⟨hup_k, _, _⟩ := revHigh_succ_spec (η := η) hγ.choose_spec.1.2.2 k hj
                exact hlow ⟨⟨k, by omega⟩, (V.up_injective hup hup_k).symm⟩
            · exact V.down_of_up hup
        · intro hdown; split_ifs at hdown with hhigh
          · cases hdown; set i := Classical.choose hhigh
            have hi : high i = β := Classical.choose_spec hhigh
            split_ifs with hlow
            · exact (congrArg (fun k : Fin γ.length ↦ some (high k))
                (hnodup (Classical.choose_spec hlow))).trans (congrArg some hi)
            · exact (hlow ⟨i, rfl⟩).elim
          · split_ifs with hlow
            · exfalso; obtain ⟨j, rfl⟩ := hlow
              have hup_j : V.up γ[j] = some β := V.up_of_down hdown
              by_cases hlt : j.val + 1 < γ.length
              · obtain ⟨hup_k, _, _⟩ := revHigh_succ_spec (η := η) hγ.choose_spec.1.2.2 j.val hlt
                have hup_j' : V.up γ[j.val] = some β := hup_j; rw [hup_j'] at hup_k
                exact hhigh ⟨⟨j.val + 1, hlt⟩, (Option.some.inj hup_k).symm⟩
              · have hget : γ[j] = σ :=
                  (getElem_eq_getLast hγ.choose j.isLt (by have := j.isLt; omega)).trans
                    hγ.choose_spec.2.2
                rw [hget, hσ.2.1] at hup_j; cases hup_j
            · exact V.up_of_down hdown
      up_none_of_down_some := by
        intro τ α hdown; split_ifs at hdown with hhigh
        · obtain ⟨i, rfl⟩ := hhigh; split_ifs with hlow
          · obtain ⟨j, hj⟩ := hlow; exact (revLow_ne_revHigh hγ j i hj).elim
          · exact revHigh_up_eq_none hη hγ i
        · split_ifs with hlow
          · obtain ⟨j, rfl⟩ := hlow; rw [revLow_down_eq_none hσ hγ j] at hdown; cases hdown
          · exact V.up_none_of_down_some hdown
      up_eq_none_of_notMem := by
        intro τ hτ; split_ifs with hlow
        · obtain ⟨i, rfl⟩ :=
          hlow; exact (hτ (hγ.choose_spec.1.2.1 _ (List.getElem_mem i.isLt))).elim
        · exact V.up_eq_none_of_notMem hτ
      down_eq_none_of_notMem := by
        intro τ hτ; split_ifs with hhigh
        · obtain ⟨i, rfl⟩ := hhigh; exact (hτ (revHigh_mem_and_face hη hγ i).2.1).elim
        · exact V.down_eq_none_of_notMem hτ }

/-- Reversal of a gradient path `η ↘ γ` in a discrete vector field `V` (Forman's cancellation
construction), returning `V` unchanged when the cancellation preconditions do not hold. -/
noncomputable def reversePath (V : DiscreteVectorField K) (η : Finset ι)
    (γ : List (Finset ι)) : DiscreteVectorField K := by
  classical
  exact if h : CanReversePath V η γ then reversePathValid V η γ h else V

private lemma reversePath_eq_valid {V : DiscreteVectorField K} {η : Finset ι}
    {γ : List (Finset ι)} (h : CanReversePath V η γ) :
    V.reversePath η γ = reversePathValid V η γ h := by
  classical
  dsimp only [reversePath]; split_ifs; rfl

private lemma reversePath_up_of_valid {V : DiscreteVectorField K} (hV : V.IsGradientVectorField)
    {η σ : Finset ι} (hη : V.IsCritical η) (hσ : V.IsCritical σ)
    {γ : List (Finset ι)} (hγ : V.IsFaceToCritPath η σ γ) :
    (∀ i : Fin γ.length,
      (V.reversePath η γ).up γ[i] = some (revHigh V η γ hγ.choose_spec.1.2.2 i)) ∧
    (∀ τ, τ ∉ γ → (V.reversePath η γ).up τ = V.up τ) := by
  classical
  have hcan : CanReversePath V η γ := ⟨hV, hη, σ, hσ, hγ⟩
  have hnodup := List.nodup_iff_injective_getElem.mp (isGradientPath_nodup hV hγ.choose_spec.1)
  refine ⟨fun i ↦ ?_, fun τ hτ ↦ ?_⟩
  · rw [reversePath_eq_valid hcan]; dsimp only [reversePathValid]; split_ifs with hex
    · exact congrArg (fun k : Fin γ.length ↦ some (revHigh V η γ _ k))
        (hnodup (Classical.choose_spec hex))
    · exact (hex ⟨i, rfl⟩).elim
  · rw [reversePath_eq_valid hcan]; dsimp only [reversePathValid]; split_ifs with hex
    · obtain ⟨j, rfl⟩ := hex; exact (hτ (List.getElem_mem j.isLt)).elim
    · rfl

private lemma reversePath_gradStep_iff {V : DiscreteVectorField K} (hV : V.IsGradientVectorField)
    {η σ : Finset ι} (hη : V.IsCritical η) (hσ : V.IsCritical σ)
    {γ : List (Finset ι)} (hγ : V.IsFaceToCritPath η σ γ) :
    (∀ x, x ∉ γ → ∀ y, (V.reversePath η γ).GradStep x y ↔ V.GradStep x y) ∧
    (∀ (h0 : 0 < γ.length) (y : Finset ι),
      (V.reversePath η γ).GradStep γ[0] y ↔ IsCodimOneFace y η ∧ y ≠ γ[0]) ∧
    (∀ (k : ℕ) (hk : k + 1 < γ.length) (y : Finset ι),
      (V.reversePath η γ).GradStep γ[k + 1] y →
        y ≠ γ[k + 1] ∧ (y ≠ γ[k] → V.GradStep γ[k] y)) := by
  obtain ⟨hup_mem, hup_not⟩ := reversePath_up_of_valid hV hη hσ hγ
  refine ⟨fun x hx y ↦ by simp only [GradStep, hup_not x hx],
    fun h0 y ↦ by
      have hup0 : (V.reversePath η γ).up (γ[0]'h0) = some η := hup_mem ⟨0, h0⟩
      simp [GradStep, hup0],
    fun k hk y ⟨β, hup_y, hface_y, hy_ne⟩ ↦ ?_⟩
  have hup_k1 : (V.reversePath η γ).up (γ[k + 1]'hk) =
      some (revHigh V η γ hγ.choose_spec.1.2.2 ⟨k + 1, hk⟩) := hup_mem ⟨k + 1, hk⟩
  rw [hup_k1] at hup_y; cases hup_y
  obtain ⟨hup_k, _, _⟩ := revHigh_succ_spec (η := η) hγ.choose_spec.1.2.2 k hk
  exact ⟨hy_ne, fun hyk ↦ ⟨_, hup_k, hface_y, hyk⟩⟩

/-- Critical simplices after reversing a gradient path `γ` from `η` to `σ` are precisely the
critical simplices of `V` distinct from `η` and `σ`. -/
theorem isCritical_reversePath_iff {V : DiscreteVectorField K} (hV : V.IsGradientVectorField)
    {η σ : Finset ι} (hη : V.IsCritical η) (hσ : V.IsCritical σ)
    {γ : List (Finset ι)} (hγ : V.IsFaceToCritPath η σ γ) (τ : Finset ι) :
    (V.reversePath η γ).IsCritical τ ↔ V.IsCritical τ ∧ τ ≠ η ∧ τ ≠ σ := by
  classical
  have hcan : CanReversePath V η γ := ⟨hV, hη, σ, hσ, hγ⟩
  obtain ⟨hup_mem, hup_not⟩ := reversePath_up_of_valid hV hη hσ hγ
  have hlen_pos : 0 < γ.length := List.length_pos_of_ne_nil hγ.choose
  by_cases hlow : ∃ i : Fin γ.length, γ[i] = τ
  · obtain ⟨i, rfl⟩ := hlow
    refine ⟨fun hc ↦ (by have h1 := hc.2.1; rw [hup_mem i] at h1; cases h1),
      fun ⟨hc, _, hne_σ⟩ ↦ ?_⟩
    exfalso; by_cases hlt : i.val + 1 < γ.length
    · obtain ⟨hup_i, _, _⟩ := revHigh_succ_spec (η := η) hγ.choose_spec.1.2.2 i.val hlt
      have hc1 : V.up γ[i.val] = none := hc.2.1; rw [hc1] at hup_i; cases hup_i
    · exact hne_σ ((getElem_eq_getLast hγ.choose i.isLt (by have := i.isLt; omega)).trans
        hγ.choose_spec.2.2)
  · have hτ_not_γ : τ ∉ γ := fun hmem ↦ by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem; exact hlow ⟨⟨i, hi⟩, rfl⟩
    by_cases hhigh : ∃ i : Fin γ.length, revHigh V η γ hγ.choose_spec.1.2.2 i = τ
    · obtain ⟨i, rfl⟩ := hhigh
      have hdown_some := (V.reversePath η γ).down_of_up (hup_mem i)
      refine ⟨fun hc ↦ (by have h2 := hc.2.2; rw [hdown_some] at h2; cases h2),
        fun ⟨hc, hne_η, _⟩ ↦ ?_⟩
      exfalso; rcases i with ⟨_ | k, hi⟩
      · exact hne_η rfl
      · obtain ⟨hup_k, _, _⟩ := revHigh_succ_spec (η := η) hγ.choose_spec.1.2.2 k hi
        have hd := V.down_of_up hup_k; rw [hc.2.2] at hd; cases hd
    · have hdown_eq : (V.reversePath η γ).down τ = V.down τ := by
        rw [reversePath_eq_valid hcan]; dsimp only [reversePathValid]; split_ifs with hh
        · exact (hhigh hh).elim
        · rfl
      have hne_η : τ ≠ η := fun h ↦ hhigh ⟨⟨0, hlen_pos⟩, h.symm⟩
      have hne_σ : τ ≠ σ := fun h ↦ hτ_not_γ (h ▸ hγ.choose_spec.2.2 ▸ List.getLast_mem hγ.choose)
      simp [IsCritical, hup_not τ hτ_not_γ, hdown_eq, hne_η, hne_σ]

/-- Reversing a gradient path from a critical `(p + 1)`-simplex `η` (`η.card = p + 2`) to a
critical `p`-simplex `σ` decrements `c_{p + 1}` by `1`. -/
theorem criticalCount_reversePath_succ [Finite ι] {V : DiscreteVectorField K}
    (hV : V.IsGradientVectorField) {η σ : Finset ι} (hη : V.IsCritical η)
    (hσ : V.IsCritical σ) {γ : List (Finset ι)} (hγ : V.IsFaceToCritPath η σ γ)
    {p : ℕ} (hcard : η.card = p + 2) :
    (V.reversePath η γ).criticalCount (p + 1) + 1 = V.criticalCount (p + 1) := by
  classical
  have hσ_card : σ.card = p + 1 := by have := hγ.card_eq.1; omega
  have hset : (V.reversePath η γ).criticalSimplices (p + 1) =
      (V.criticalSimplices (p + 1)).erase η := by
    ext τ; simp only [mem_criticalSimplices_iff, Finset.mem_erase,
      isCritical_reversePath_iff hV hη hσ hγ]
    exact ⟨fun ⟨hc, h1, h2, _⟩ ↦ ⟨h2, hc, h1⟩,
      fun ⟨h2, hc, h1⟩ ↦ ⟨hc, h1, h2, fun h ↦ by subst h; omega⟩⟩
  rw [criticalCount_def, criticalCount_def, hset,
    Finset.card_erase_add_one (mem_criticalSimplices_iff.mpr ⟨hcard, hη⟩)]

/-- Reversing a gradient path from a critical `(p + 1)`-simplex `η` (`η.card = p + 2`) to a
critical `p`-simplex `σ` decrements `c_p` by `1`. -/
theorem criticalCount_reversePath_base [Finite ι] {V : DiscreteVectorField K}
    (hV : V.IsGradientVectorField) {η σ : Finset ι} (hη : V.IsCritical η)
    (hσ : V.IsCritical σ) {γ : List (Finset ι)} (hγ : V.IsFaceToCritPath η σ γ)
    {p : ℕ} (hcard : η.card = p + 2) :
    (V.reversePath η γ).criticalCount p + 1 = V.criticalCount p := by
  classical
  have hσ_card : σ.card = p + 1 := by have := hγ.card_eq.1; omega
  have hset : (V.reversePath η γ).criticalSimplices p = (V.criticalSimplices p).erase σ := by
    ext τ; simp only [mem_criticalSimplices_iff, Finset.mem_erase,
      isCritical_reversePath_iff hV hη hσ hγ]
    exact ⟨fun ⟨hc, h1, _, h3⟩ ↦ ⟨h3, hc, h1⟩,
      fun ⟨h3, hc, h1⟩ ↦ ⟨hc, h1, fun h ↦ by subst h; omega, h3⟩⟩
  rw [criticalCount_def, criticalCount_def, hset,
    Finset.card_erase_add_one (mem_criticalSimplices_iff.mpr ⟨hσ_card, hσ⟩)]

/-- Reversing a gradient path from a critical `(p + 1)`-simplex `η` (`η.card = p + 2`) to a
critical `p`-simplex `σ` leaves `c_q` unchanged for all `q ∉ {p, p + 1}`. -/
theorem criticalCount_reversePath_of_ne [Finite ι] {V : DiscreteVectorField K}
    (hV : V.IsGradientVectorField) {η σ : Finset ι} (hη : V.IsCritical η)
    (hσ : V.IsCritical σ) {γ : List (Finset ι)} (hγ : V.IsFaceToCritPath η σ γ)
    {p q : ℕ} (hcard : η.card = p + 2) (hqp : q ≠ p) (hqp1 : q ≠ p + 1) :
    (V.reversePath η γ).criticalCount q = V.criticalCount q := by
  have hσ_card : σ.card = p + 1 := by have := hγ.card_eq.1; omega
  rw [criticalCount_def, criticalCount_def]; congr 1; ext τ
  simp only [mem_criticalSimplices_iff, isCritical_reversePath_iff hV hη hσ hγ]
  refine ⟨fun ⟨hc, h1, _, _⟩ ↦ ⟨hc, h1⟩, fun ⟨hc, h1⟩ ↦ ⟨hc, h1, ?_, ?_⟩⟩ <;> (rintro rfl; omega)

private lemma isGradientPath_append_drop_tail {V : DiscreteVectorField K} {γ P : List (Finset ι)}
    (hγ : V.IsGradientPath γ) (hP : V.IsGradientPath P) {j : ℕ} (hj : j < γ.length)
    (hlastP : P.getLast hP.1 = γ[j]) :
    V.IsGradientPath (P ++ γ.drop (j + 1)) ∧
      (P ++ γ.drop (j + 1)).head (List.append_ne_nil_of_left_ne_nil hP.1 _) = P.head hP.1 ∧
      (P ++ γ.drop (j + 1)).getLast (List.append_ne_nil_of_left_ne_nil hP.1 _) =
        γ.getLast hγ.1 := by
  by_cases hj1 : j + 1 < γ.length
  · have hQ : V.IsGradientPath (γ.drop (j + 1)) := isGradientPath_drop hγ hj1
    have hheadQ : (γ.drop (j + 1)).head hQ.1 = γ[j + 1] := by simp [List.head_drop]
    have hstep : V.GradStep (P.getLast hP.1) ((γ.drop (j + 1)).head hQ.1) := by
      rw [hlastP, hheadQ]; exact List.isChain_iff_getElem.mp hγ.2.2 j hj1
    refine ⟨isGradientPath_append hP hQ hstep, by simp [List.head_append_of_ne_nil hP.1], ?_⟩
    rw [List.getLast_append_of_ne_nil _ hQ.1, List.getLast_drop]
  · have hdrop_nil : γ.drop (j + 1) = [] := List.drop_eq_nil_of_le (by omega)
    have hhead_eq : (P ++ γ.drop (j + 1)).head (List.append_ne_nil_of_left_ne_nil hP.1 _) =
        P.head hP.1 := by simp [List.head_append_of_ne_nil hP.1]
    have hlast_eq : (P ++ γ.drop (j + 1)).getLast (List.append_ne_nil_of_left_ne_nil hP.1 _) =
        γ.getLast hγ.1 := by
      simp only [hdrop_nil, List.append_nil, hlastP]
      exact getElem_eq_getLast hγ.1 hj (by omega)
    refine ⟨by simpa [hdrop_nil] using hP, hhead_eq, hlast_eq⟩

private lemma isGradientPath_map_range {V : DiscreteVectorField K} {c : ℕ → Finset ι}
    {d : ℕ} (hd : 1 ≤ d) (hcK : ∀ s < d, c s ∈ K)
    (hstep : ∀ s, s + 1 < d → V.GradStep (c s) (c (s + 1))) :
    V.IsGradientPath ((List.range d).map c) := by
  have hne : (List.range d).map c ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  refine ⟨hne, fun x hx ↦ ?_, ?_⟩
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx; exact hcK s (List.mem_range.mp hs)
  · rw [List.isChain_iff_getElem]; intro s hs
    simp only [List.length_map, List.length_range] at hs
    simp only [List.getElem_map, List.getElem_range]; exact hstep s hs

/-- **Forman's gradient path cancellation theorem**: reversing the unique face-to-critical
gradient path `γ` from a critical simplex `η` to a critical simplex `σ` preserves
`IsGradientVectorField`. -/
theorem IsGradientVectorField.reversePath {V : DiscreteVectorField K}
    (hV : V.IsGradientVectorField) {η σ : Finset ι} (hη : V.IsCritical η)
    (hσ : V.IsCritical σ) {γ : List (Finset ι)} (hγ : V.IsFaceToCritPath η σ γ)
    (huniq : ∀ γ', V.IsFaceToCritPath η σ γ' → γ' = γ) :
    (V.reversePath η γ).IsGradientVectorField := by
  classical
  set V' := V.reversePath η γ
  obtain ⟨hstep_out, hstep_zero, hstep_succ⟩ := reversePath_gradStep_iff hV hη hσ hγ
  intro C hC hC_len hC_closed
  set m := C.length - 1
  have hm : 1 ≤ m := by omega
  have hCm : C[m]'(by omega) = C[0]'(by omega) := by
    have hl := hC_closed; rw [List.getLast_eq_getElem, List.head_eq_getElem_zero] at hl; exact hl
  let c : ℕ → Finset ι := fun t ↦ C[t % m]'(Nat.lt_of_lt_of_le (Nat.mod_lt t (by omega)) (by omega))
  have hc_per : ∀ t, c (t + m) = c t := fun t ↦ by simp [c, Nat.add_mod_right]
  have hc_mem : ∀ t, c t ∈ K := fun t ↦ hC.2.1 _ (List.getElem_mem _)
  have hc_step : ∀ t, V'.GradStep (c t) (c (t + 1)) := by
    intro t
    have hrm : t % m < m := Nat.mod_lt t (by omega)
    by_cases hr1 : t % m + 1 < m
    · have hmod : (t + 1) % m = t % m + 1 := by rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt hr1]
      dsimp only [c]; simp only [hmod]
      exact List.isChain_iff_getElem.mp hC.2.2 (t % m) (by omega)
    · have hr_eq : t % m = m - 1 := by omega
      have hmod : (t + 1) % m = 0 := by
        rw [← Nat.mod_add_mod, hr_eq, Nat.sub_add_cancel hm, Nat.mod_self]
      dsimp only [c]; simp only [hr_eq, hmod]; rw [← hCm]
      convert List.isChain_iff_getElem.mp hC.2.2 (m - 1) (by omega) using 2; omega
  have hex_visit : ∃ i, ∃ hi : i < γ.length, ∃ t, c t = γ[i]'hi := by
    by_contra hno; push Not at hno
    have hnot_mem : ∀ t, c t ∉ γ := fun t ht ↦ by
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem ht; exact hno i hi t heq.symm
    have hV_path : V.IsGradientPath ((List.range (m + 1)).map c) :=
      isGradientPath_map_range (by omega) (fun s _ ↦ hc_mem s)
        (fun s _ ↦ (hstep_out (c s) (hnot_mem s) (c (s + 1))).mp (hc_step s))
    refine hV _ hV_path (by simp; omega) ?_
    rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
    simp only [List.length_map, List.length_range, Nat.add_sub_cancel, List.getElem_map,
      List.getElem_range]
    simpa [Nat.zero_add] using hc_per 0
  set i₀ := Nat.find hex_visit
  have hi₀_spec : ∃ hi : i₀ < γ.length, ∃ t, c t = γ[i₀]'hi := Nat.find_spec hex_visit
  obtain ⟨hi₀, t₀, ht₀⟩ := hi₀_spec
  have hi₀_min : ∀ i (hi : i < γ.length) t, c t = γ[i]'hi → i₀ ≤ i :=
    fun i hi t ht ↦ Nat.find_min' hex_visit ⟨hi, t, ht⟩
  have hex_ret : ∃ d, 1 ≤ d ∧ c (t₀ + d) ∈ γ :=
    ⟨m, hm, by rw [hc_per, ht₀]; exact List.getElem_mem hi₀⟩
  set d := Nat.find hex_ret
  have hd_spec : 1 ≤ d ∧ c (t₀ + d) ∈ γ := Nat.find_spec hex_ret
  obtain ⟨hd1, hd_mem⟩ := hd_spec
  have hd_min : ∀ s, 1 ≤ s → s < d → c (t₀ + s) ∉ γ :=
    fun s hs1 hslt hmem ↦ Nat.find_min hex_ret hslt ⟨hs1, hmem⟩
  let seg := (List.range d).map (fun s ↦ c (t₀ + 1 + s))
  have hseg : V.IsGradientPath seg := by
    refine isGradientPath_map_range hd1 (fun s _ ↦ hc_mem _) (fun s hs ↦ ?_)
    have hnot : c (t₀ + 1 + s) ∉ γ := by
      have harg : t₀ + 1 + s = t₀ + (s + 1) := by omega
      rw [harg]; exact hd_min (s + 1) (by omega) (by omega)
    have hnext : t₀ + 1 + (s + 1) = (t₀ + 1 + s) + 1 := by omega
    rw [hnext]; exact (hstep_out _ hnot _).mp (hc_step (t₀ + 1 + s))
  have hseg_head : seg.head hseg.1 = c (t₀ + 1) := by rw [List.head_eq_getElem_zero]; simp [seg]
  have hseg_last : seg.getLast hseg.1 = c (t₀ + d) := by
    rw [List.getLast_eq_getElem]
    simp only [seg, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
    congr 1; omega
  obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hd_mem
  obtain ⟨hPQ, hPQ_head, hPQ_last⟩ :=
    isGradientPath_append_drop_tail hγ.choose_spec.1 hseg hj (hseg_last.trans hj_eq.symm)
  set y := c (t₀ + 1)
  cases hi₀_zero_or_succ : i₀ with
  | zero =>
    have hc_t0 : c t₀ = γ[0]'(by omega) := by simpa [hi₀_zero_or_succ] using ht₀
    obtain ⟨hy_face, hy_ne⟩ := (hstep_zero (by omega) y).mp (hc_t0 ▸ hc_step t₀)
    have hftc : V.IsFaceToCritPath η σ (seg ++ γ.drop (j + 1)) :=
      ⟨hPQ.1, hPQ, by rw [hPQ_head, hseg_head]; exact hy_face,
        hPQ_last.trans hγ.choose_spec.2.2⟩
    have hhead_eq := congrArg List.head? (huniq _ hftc)
    rw [List.head?_eq_some_head hPQ.1, List.head?_eq_some_head hγ.choose, hPQ_head, hseg_head,
      List.head_eq_getElem_zero] at hhead_eq
    exact hy_ne (Option.some.inj hhead_eq)
  | succ k =>
    have hk1 : k + 1 < γ.length := hi₀_zero_or_succ ▸ hi₀
    have hc_t0 : c t₀ = γ[k + 1] := by simpa [hi₀_zero_or_succ] using ht₀
    have hy_ne_k : y ≠ γ[k] := fun hyk ↦ by have := hi₀_min k (by omega) (t₀ + 1) hyk; omega
    obtain ⟨hy_ne_k1, hy_vstep⟩ := hstep_succ k hk1 y (hc_t0 ▸ hc_step t₀)
    let pref := γ.take (k + 1)
    have hpref : V.IsGradientPath pref := isGradientPath_take hγ.choose_spec.1 (by omega)
    have hpref_last : pref.getLast hpref.1 = γ[k] := by
      rw [List.getLast_eq_getElem]
      simp only [pref, List.length_take, List.getElem_take]; congr 1; omega
    have hpref_head : pref.head hpref.1 = γ.head hγ.choose := by
      simp [pref, List.head_eq_getElem_zero]
    let γ' := pref ++ (seg ++ γ.drop (j + 1))
    have hγ'_path : V.IsGradientPath γ' := isGradientPath_append hpref hPQ
      (by rw [hpref_last, hPQ_head, hseg_head]; exact hy_vstep hy_ne_k)
    have hftc : V.IsFaceToCritPath η σ γ' :=
      ⟨hγ'_path.1, hγ'_path,
        by rw [List.head_append_of_ne_nil hpref.1, hpref_head]; exact hγ.choose_spec.2.1,
        by rw [List.getLast_append_of_ne_nil _ hPQ.1, hPQ_last]; exact hγ.choose_spec.2.2⟩
    have hdrop_eq := congrArg (fun l ↦ (l.drop (k + 1)).head?) (huniq γ' hftc)
    have hpref_len : pref.length = k + 1 := by simp [pref]; omega
    have hlhs : (γ'.drop (k + 1)).head? = some y := by
      dsimp only [γ']
      rw [← hpref_len, List.drop_left, List.head?_eq_some_head hPQ.1, hPQ_head, hseg_head]
    have hrhs : (γ.drop (k + 1)).head? = some γ[k + 1] := by
      have hdk : V.IsGradientPath (γ.drop (k + 1)) := isGradientPath_drop hγ.choose_spec.1 hk1
      rw [List.head?_eq_some_head hdk.1, List.head_drop]
    rw [hlhs, hrhs] at hdrop_eq
    exact hy_ne_k1 (Option.some.inj hdrop_eq)

/-- **Sink path-invariance lemma**: if `η₀` admits no `V`-face-to-critical path to a critical
simplex `σ₁`, then reversing a path `γ₀` from `η₀` to `σ₀` neither creates nor destroys any
face-to-critical path from any `η₁` to `σ₁`. -/
theorem isFaceToCritPath_reversePath_iff {V : DiscreteVectorField K}
    (hV : V.IsGradientVectorField) {η₀ σ₀ : Finset ι} (hη₀ : V.IsCritical η₀)
    (hσ₀ : V.IsCritical σ₀) {γ₀ : List (Finset ι)} (hγ₀ : V.IsFaceToCritPath η₀ σ₀ γ₀)
    (η₁ : Finset ι) {σ₁ : Finset ι} (hσ₁ : V.IsCritical σ₁)
    (hsink : ∀ δ, ¬ V.IsFaceToCritPath η₀ σ₁ δ) (δ : List (Finset ι)) :
    (V.reversePath η₀ γ₀).IsFaceToCritPath η₁ σ₁ δ ↔ V.IsFaceToCritPath η₁ σ₁ δ := by
  obtain ⟨hstep_out, hstep_zero, hstep_succ⟩ := reversePath_gradStep_iff hV hη₀ hσ₀ hγ₀
  constructor
  · rintro ⟨hne, hδ', hhead, hlast⟩
    have hdisj : ∀ a (ha : a < δ.length), δ[a] ∉ γ₀ := by
      by_contra hex; push Not at hex
      have hex_r : ∃ r, ∃ hr : r < δ.length, δ[δ.length - 1 - r]'(by omega) ∈ γ₀ := by
        obtain ⟨a, ha, hmem⟩ := hex
        refine ⟨δ.length - 1 - a, by omega, ?_⟩; convert hmem using 2; omega
      classical
      set r := Nat.find hex_r
      have hr_spec : ∃ hr : r < δ.length, δ[δ.length - 1 - r]'(by omega) ∈ γ₀ :=
        Nat.find_spec hex_r
      obtain ⟨hr_lt, hr_mem⟩ := hr_spec
      set a := δ.length - 1 - r
      have ha_lt : a < δ.length := by omega
      have ha_max : ∀ t (ht : t < δ.length), a < t → δ[t] ∉ γ₀ := by
        intro t ht hat hmem
        refine Nat.find_min hex_r (m := δ.length - 1 - t) (by omega) ⟨by omega, ?_⟩
        convert hmem using 2; omega
      obtain ⟨b, hb_lt, hb_eq⟩ := List.getElem_of_mem hr_mem
      have ha_not_last : a + 1 < δ.length := by
        by_contra hlast_idx
        have hδa : δ[a] = σ₁ := (getElem_eq_getLast hne ha_lt (by omega)).trans hlast
        rw [hδa] at hb_eq
        by_cases hb1 : b + 1 < γ₀.length
        · obtain ⟨hup_b, _, _⟩ := revHigh_succ_spec (η := η₀) hγ₀.choose_spec.1.2.2 b hb1
          rw [hb_eq, hσ₁.2.1] at hup_b; cases hup_b
        · have hγb : γ₀[b] = σ₀ :=
            (getElem_eq_getLast hγ₀.choose hb_lt (by omega)).trans hγ₀.choose_spec.2.2
          rw [hγb] at hb_eq; exact hsink γ₀ (hb_eq ▸ hγ₀)
      let suf := δ.drop (a + 1)
      have hsuf_ne : suf ≠ [] := by
        intro hnil; have := congrArg List.length hnil; simp [suf] at this; omega
      have hsuf_V : V.IsGradientPath suf := by
        refine ⟨hsuf_ne, fun x hx ↦ hδ'.2.1 x (List.mem_of_mem_drop hx), ?_⟩
        rw [List.isChain_iff_getElem]; intro s hs
        simp only [suf, List.length_drop] at hs; simp only [suf, List.getElem_drop]
        have hnot : δ[a + 1 + s] ∉ γ₀ := ha_max (a + 1 + s) (by omega) (by omega)
        have hv' : (V.reversePath η₀ γ₀).GradStep δ[a + 1 + s] δ[a + 1 + (s + 1)] := by
          convert List.isChain_iff_getElem.mp hδ'.2.2 (a + 1 + s) (by omega) using 2
        exact (hstep_out _ hnot _).mp hv'
      have hsuf_head : suf.head hsuf_ne = δ[a + 1] := by simp [suf, List.head_drop]
      have hsuf_last : suf.getLast hsuf_ne = σ₁ := by rw [← hlast]; simp [suf, List.getLast_drop]
      have hstep_ab : (V.reversePath η₀ γ₀).GradStep γ₀[b] δ[a + 1] :=
        hb_eq ▸ List.isChain_iff_getElem.mp hδ'.2.2 a ha_not_last
      cases b with
      | zero =>
        obtain ⟨hy_face, _⟩ := (hstep_zero hb_lt δ[a + 1]).mp hstep_ab
        exact hsink suf ⟨hsuf_ne, hsuf_V, hsuf_head.symm ▸ hy_face, hsuf_last⟩
      | succ k =>
        have hy_ne_k : δ[a + 1] ≠ γ₀[k] := fun heq ↦
          ha_max (a + 1) ha_not_last (by omega) (heq ▸ List.getElem_mem (by omega))
        have hv_step : V.GradStep γ₀[k] δ[a + 1] :=
          (hstep_succ k hb_lt δ[a + 1] hstep_ab).2 hy_ne_k
        let pref := γ₀.take (k + 1)
        have hpref : V.IsGradientPath pref := isGradientPath_take hγ₀.choose_spec.1 (by omega)
        have hpref_last : pref.getLast hpref.1 = γ₀[k] := by
          rw [List.getLast_eq_getElem]
          simp only [pref, List.length_take, List.getElem_take]; congr 1; omega
        have hcomb : V.IsGradientPath (pref ++ suf) :=
          isGradientPath_append hpref hsuf_V (by rw [hpref_last, hsuf_head]; exact hv_step)
        refine hsink (pref ++ suf) ⟨hcomb.1, hcomb, ?_, ?_⟩
        · rw [List.head_append_of_ne_nil hpref.1]
          simpa [pref, List.head_eq_getElem_zero] using hγ₀.choose_spec.2.1
        · rw [List.getLast_append_of_ne_nil _ hsuf_ne, hsuf_last]
    refine ⟨hne, ⟨hne, hδ'.2.1, ?_⟩, hhead, hlast⟩
    rw [List.isChain_iff_getElem]; intro a ha
    exact (hstep_out δ[a] (hdisj a (by omega)) δ[a + 1]).mp
      (List.isChain_iff_getElem.mp hδ'.2.2 a ha)
  · rintro ⟨hne, hδ, hhead, hlast⟩
    have hdisj : ∀ a (ha : a < δ.length), δ[a] ∉ γ₀ := by
      intro a ha hmem
      obtain ⟨b, hb, hb_eq⟩ := List.getElem_of_mem hmem
      let pref := γ₀.take (b + 1)
      have hpref : V.IsGradientPath pref := isGradientPath_take hγ₀.choose_spec.1 (by omega)
      have hpref_head : pref.head hpref.1 = γ₀.head hγ₀.choose := by
        simp [pref, List.head_eq_getElem_zero]
      have hpref_last : pref.getLast hpref.1 = δ[a] := by
        rw [← hb_eq, List.getLast_eq_getElem]
        simp only [pref, List.length_take, List.getElem_take]; congr 1; omega
      obtain ⟨hcomb, _, hcomb_last⟩ := isGradientPath_append_drop_tail hδ hpref ha hpref_last
      refine hsink (pref ++ δ.drop (a + 1)) ⟨hcomb.1, hcomb, ?_, hcomb_last.trans hlast⟩
      rw [List.head_append_of_ne_nil hpref.1, hpref_head]
      exact hγ₀.choose_spec.2.1
    refine ⟨hne, ⟨hne, hδ.2.1, ?_⟩, hhead, hlast⟩
    rw [List.isChain_iff_getElem]; intro a ha
    exact (hstep_out δ[a] (hdisj a (by omega)) δ[a + 1]).mpr
      (List.isChain_iff_getElem.mp hδ.2.2 a ha)

/-! ### 4. Hersh's simultaneous multi-pair cancellation (`cancelPairs`) -/

private abbrev IsPairSink (V : DiscreteVectorField K) {k : ℕ} (η σ : Fin k → Finset ι)
    (s : Fin k) : Prop :=
  ∀ j : Fin k, j ≠ s → ∀ δ, ¬ V.IsFaceToCritPath (η s) (σ j) δ

/-- Simultaneous multi-pair gradient path cancellation (`cancelPairs`): recursively selects the
smallest-index sink pair `(η_s, σ_s)` in the reachability graph and reverses `γ_s` via
`reversePath`, leaving `V` unchanged if no sink exists. -/
noncomputable def cancelPairs {k : ℕ} (V : DiscreteVectorField K) (η σ : Fin k → Finset ι)
    (γ : Fin k → List (Finset ι)) : DiscreteVectorField K := by
  classical
  match k with
  | 0 => exact V
  | m + 1 =>
    exact if hex : ∃ i : ℕ, ∃ hi : i < m + 1, IsPairSink V η σ ⟨i, hi⟩ then
      let i := Nat.find hex
      let s : Fin (m + 1) := ⟨i, (Nat.find_spec hex).1⟩
      cancelPairs (V.reversePath (η s) (γ s)) (η ∘ s.succAbove) (σ ∘ s.succAbove)
        (γ ∘ s.succAbove)
    else V

@[simp, grind =]
theorem cancelPairs_zero (V : DiscreteVectorField K) (η σ : Fin 0 → Finset ι)
    (γ : Fin 0 → List (Finset ι)) :
    V.cancelPairs η σ γ = V := by
  rfl

private noncomputable def extendPermAlongEmbedding {α β : Type*} (e : α ↪ β)
    (p : Equiv.Perm α) : Equiv.Perm β := by
  classical
  exact
    { toFun := fun x ↦ if h : ∃ r, e r = x then e (p (Classical.choose h)) else x
      invFun := fun x ↦ if h : ∃ r, e r = x then e (p.symm (Classical.choose h)) else x
      left_inv := fun x ↦ by
        dsimp only; split_ifs with h₁ h₂
        · rw [e.injective (Classical.choose_spec h₂), p.symm_apply_apply, Classical.choose_spec h₁]
        · exact (h₂ ⟨p (Classical.choose h₁), rfl⟩).elim
        · rfl
      right_inv := fun x ↦ by
        dsimp only; split_ifs with h₁ h₂
        · rw [e.injective (Classical.choose_spec h₂), p.apply_symm_apply, Classical.choose_spec h₁]
        · exact (h₂ ⟨p.symm (Classical.choose h₁), rfl⟩).elim
        · rfl }

private lemma extendPermAlongEmbedding_apply_mem {α β : Type*} (e : α ↪ β)
    (p : Equiv.Perm α) (r : α) : extendPermAlongEmbedding e p (e r) = e (p r) := by
  classical
  dsimp only [extendPermAlongEmbedding, Equiv.coe_fn_mk]; split_ifs with h
  · rw [e.injective (Classical.choose_spec h)]
  · exact (h ⟨r, rfl⟩).elim

private lemma extendPermAlongEmbedding_apply_notMem {α β : Type*} (e : α ↪ β)
    (p : Equiv.Perm α) {x : β} (hx : ¬ ∃ r, e r = x) : extendPermAlongEmbedding e p x = x := by
  classical
  dsimp only [extendPermAlongEmbedding, Equiv.coe_fn_mk]
  exact dite_eq_right_iff.mpr fun h ↦ (hx h).elim

private lemma exists_isPairSink {m : ℕ} {V : DiscreteVectorField K}
    {η σ : Fin (m + 1) → Finset ι} {γ : Fin (m + 1) → List (Finset ι)}
    (hγ : ∀ i, V.IsFaceToCritPath (η i) (σ i) (γ i))
    (huniq_perm : ∀ π : Equiv.Perm (Fin (m + 1)),
      (∀ i, ∃ δ, V.IsFaceToCritPath (η i) (σ (π i)) δ) → π = 1) :
    ∃ i : ℕ, ∃ hi : i < m + 1, IsPairSink V η σ ⟨i, hi⟩ := by
  classical
  by_contra hno
  have hnext_ex : ∀ x : Fin (m + 1),
      ∃ y : Fin (m + 1), y ≠ x ∧ ∃ δ, V.IsFaceToCritPath (η x) (σ y) δ := fun x ↦ by
    by_contra hx; push Not at hx; exact hno ⟨x.val, x.isLt, hx⟩
  let next : Fin (m + 1) → Fin (m + 1) := fun x ↦ Classical.choose (hnext_ex x)
  have hnext_ne : ∀ x, next x ≠ x := fun x ↦ (Classical.choose_spec (hnext_ex x)).1
  have hnext_path : ∀ x, ∃ δ, V.IsFaceToCritPath (η x) (σ (next x)) δ :=
    fun x ↦ (Classical.choose_spec (hnext_ex x)).2
  have hex_per : ∃ L, 1 ≤ L ∧ ∃ x : Fin (m + 1), (next^[L]) x = x := by
    obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun t : Fin (m + 2) ↦ (next^[t.val]) 0) (by simp)
    wlog hlt : a.val < b.val generalizing a b
    · exact this b a hab.symm heq.symm (by omega)
    refine ⟨b.val - a.val, by omega, (next^[a.val]) 0, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]; exact heq.symm
  set L := Nat.find hex_per
  obtain ⟨hL1, x₀, hx₀⟩ := Nat.find_spec hex_per
  change 1 ≤ L at hL1; change (next^[L]) x₀ = x₀ at hx₀
  have hL2 : 2 ≤ L := by
    by_contra hlt2; have hL_eq : L = 1 := by omega
    rw [hL_eq, Function.iterate_one] at hx₀; exact hnext_ne x₀ hx₀
  have hinj_orb : Function.Injective (fun r : Fin L ↦ (next^[r.val]) x₀) := by
    intro ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ (heq : (next^[r₁]) x₀ = (next^[r₂]) x₀)
    by_contra hne; have hne_val : r₁ ≠ r₂ := fun h ↦ hne (Fin.ext h)
    wlog hlt : r₁ < r₂ generalizing r₁ r₂
    · exact this r₂ hr₂ r₁ hr₁ heq.symm (fun h ↦ hne h.symm) hne_val.symm (by omega)
    refine Nat.find_min hex_per (m := r₂ - r₁) (by omega) ⟨by omega, (next^[r₁]) x₀, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]; exact heq.symm
  let rot : Equiv.Perm (Fin L) :=
    { toFun := fun r ↦ ⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩
      invFun := fun r ↦ ⟨(r.val + (L - 1)) % L, Nat.mod_lt _ (by omega)⟩
      left_inv := fun ⟨r, hr⟩ ↦ Fin.ext (by
        dsimp; rw [Nat.mod_add_mod, show r + 1 + (L - 1) = r + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hr])
      right_inv := fun ⟨r, hr⟩ ↦ Fin.ext (by
        dsimp; rw [Nat.mod_add_mod, show r + (L - 1) + 1 = r + L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hr]) }
  let e : Fin L ↪ Fin (m + 1) := ⟨fun r ↦ (next^[r.val]) x₀, hinj_orb⟩
  let π := extendPermAlongEmbedding e rot
  have hπ_orb : ∀ r : Fin L, π (e r) = next (e r) := fun r ↦ by
    rw [extendPermAlongEmbedding_apply_mem]
    change (next^[(r.val + 1) % L]) x₀ = next ((next^[r.val]) x₀)
    by_cases hr1 : r.val + 1 < L
    · rw [Nat.mod_eq_of_lt hr1, Function.iterate_succ_apply']
    · have hr_eq : r.val + 1 = L := by have := r.isLt; omega
      rw [hr_eq, Nat.mod_self, Function.iterate_zero_apply,
        ← Function.iterate_succ_apply' next r.val]
      exact (congrArg (fun n ↦ (next^[n]) x₀) hr_eq).trans hx₀ |>.symm
  have hπ_valid : ∀ y : Fin (m + 1), ∃ δ, V.IsFaceToCritPath (η y) (σ (π y)) δ := fun y ↦ by
    by_cases hy : ∃ r : Fin L, e r = y
    · obtain ⟨r, rfl⟩ := hy; rw [hπ_orb r]; exact hnext_path (e r)
    · rw [extendPermAlongEmbedding_apply_notMem e rot hy]; exact ⟨γ y, hγ y⟩
  have h0 := congrArg (fun p : Equiv.Perm (Fin (m + 1)) ↦ p (e ⟨0, by omega⟩))
    (huniq_perm π hπ_valid)
  rw [hπ_orb ⟨0, by omega⟩, Equiv.Perm.one_apply] at h0
  exact hnext_ne (e ⟨0, by omega⟩) h0

private lemma cancelPairs_spec {k : ℕ} {V : DiscreteVectorField K} (hV : V.IsGradientVectorField)
    {η σ : Fin k → Finset ι} {γ : Fin k → List (Finset ι)}
    (hη : ∀ i, V.IsCritical (η i)) (hη_inj : Function.Injective η)
    (hσ : ∀ i, V.IsCritical (σ i)) (hσ_inj : Function.Injective σ)
    (hdisj : ∀ i j, η i ≠ σ j)
    (hγ : ∀ i, V.IsFaceToCritPath (η i) (σ i) (γ i))
    (huniq_path : ∀ i δ, V.IsFaceToCritPath (η i) (σ i) δ → δ = γ i)
    (huniq_perm : ∀ π : Equiv.Perm (Fin k),
      (∀ i, ∃ δ, V.IsFaceToCritPath (η i) (σ (π i)) δ) → π = 1) :
    (V.cancelPairs η σ γ).IsGradientVectorField ∧
      ∀ τ, (V.cancelPairs η σ γ).IsCritical τ ↔
        V.IsCritical τ ∧ (∀ i, τ ≠ η i) ∧ (∀ i, τ ≠ σ i) := by
  classical
  induction k generalizing V with
  | zero => exact ⟨by simpa using hV, fun _ ↦ by simp⟩
  | succ m ih =>
    have hex := exists_isPairSink hγ huniq_perm
    set idx := Nat.find hex
    set s : Fin (m + 1) := ⟨idx, (Nat.find_spec hex).1⟩
    have hs_sink : IsPairSink V η σ s := (Nat.find_spec hex).2
    have hstep_eq : V.cancelPairs η σ γ =
        (V.reversePath (η s) (γ s)).cancelPairs (η ∘ s.succAbove) (σ ∘ s.succAbove)
          (γ ∘ s.succAbove) := by
      conv_lhs => unfold cancelPairs
      split_ifs; rfl
    rw [hstep_eq]
    set V' := V.reversePath (η s) (γ s)
    have hV' : V'.IsGradientVectorField :=
      hV.reversePath (hη s) (hσ s) (hγ s) (huniq_path s)
    have hη' : ∀ i : Fin m, V'.IsCritical ((η ∘ s.succAbove) i) := fun i ↦
      (isCritical_reversePath_iff hV (hη s) (hσ s) (hγ s) _).mpr
        ⟨hη (s.succAbove i), fun h ↦ s.succAbove_ne i (hη_inj h), hdisj (s.succAbove i) s⟩
    have hσ' : ∀ i : Fin m, V'.IsCritical ((σ ∘ s.succAbove) i) := fun i ↦
      (isCritical_reversePath_iff hV (hη s) (hσ s) (hγ s) _).mpr
        ⟨hσ (s.succAbove i), fun h ↦ hdisj s (s.succAbove i) h.symm,
          fun h ↦ s.succAbove_ne i (hσ_inj h)⟩
    have hpath_iff : ∀ (i j : Fin m) (δ : List (Finset ι)),
        V'.IsFaceToCritPath (η (s.succAbove i)) (σ (s.succAbove j)) δ ↔
          V.IsFaceToCritPath (η (s.succAbove i)) (σ (s.succAbove j)) δ :=
      fun i j δ ↦ isFaceToCritPath_reversePath_iff hV (hη s) (hσ s) (hγ s)
        (η (s.succAbove i)) (hσ (s.succAbove j)) (hs_sink (s.succAbove j) (s.succAbove_ne j)) δ
    have huniq_perm' : ∀ π' : Equiv.Perm (Fin m),
        (∀ i : Fin m, ∃ δ,
          V'.IsFaceToCritPath ((η ∘ s.succAbove) i) ((σ ∘ s.succAbove) (π' i)) δ) → π' = 1 := by
      intro π' hπ'
      let e : Fin m ↪ Fin (m + 1) := ⟨s.succAbove, Fin.succAbove_right_injective⟩
      let π := extendPermAlongEmbedding e π'
      have hπ_succ : ∀ i : Fin m, π (s.succAbove i) = s.succAbove (π' i) :=
        fun i ↦ extendPermAlongEmbedding_apply_mem e π' i
      have hπ_s : π s = s :=
        extendPermAlongEmbedding_apply_notMem e π' fun ⟨j, hj⟩ ↦ s.succAbove_ne j hj
      have hπ_valid : ∀ x : Fin (m + 1), ∃ δ, V.IsFaceToCritPath (η x) (σ (π x)) δ := by
        rw [Fin.forall_iff_succAbove s]
        refine ⟨by rw [hπ_s]; exact ⟨γ s, hγ s⟩, fun i ↦ ?_⟩
        rw [hπ_succ i]; obtain ⟨δ, hδ⟩ := hπ' i; exact ⟨δ, (hpath_iff i (π' i) δ).mp hδ⟩
      ext i
      have hi := congrArg (fun p : Equiv.Perm (Fin (m + 1)) ↦ p (s.succAbove i))
        (huniq_perm π hπ_valid)
      rw [hπ_succ i, Equiv.Perm.one_apply] at hi
      exact congrArg Fin.val (Fin.succAbove_right_injective hi)
    obtain ⟨hgrad_res, hcrit_res⟩ := ih hV' (η := η ∘ s.succAbove) (σ := σ ∘ s.succAbove)
      (γ := γ ∘ s.succAbove) hη' (hη_inj.comp Fin.succAbove_right_injective)
      hσ' (hσ_inj.comp Fin.succAbove_right_injective)
      (fun i j ↦ hdisj (s.succAbove i) (s.succAbove j))
      (fun i ↦ (hpath_iff i i _).mpr (hγ (s.succAbove i)))
      (fun i δ hδ ↦ huniq_path (s.succAbove i) δ ((hpath_iff i i δ).mp hδ)) huniq_perm'
    refine ⟨hgrad_res, fun τ ↦ ?_⟩
    rw [hcrit_res τ, isCritical_reversePath_iff hV (hη s) (hσ s) (hγ s) τ,
      Fin.forall_iff_succAbove s, Fin.forall_iff_succAbove s]
    dsimp only [Function.comp_apply]; tauto

/-- **Hersh's simultaneous multi-pair cancellation theorem (acyclicity)**: if `k` pairs of
critical simplices `(η_i, σ_i)` admit unique face-to-critical `V`-gradient paths `γ_i` and the
identity permutation is the unique reachability bijection in `Equiv.Perm (Fin k)`, then
`V.cancelPairs η σ γ` is a gradient vector field. -/
theorem IsGradientVectorField.cancelPairs {k : ℕ} {V : DiscreteVectorField K}
    (hV : V.IsGradientVectorField) {η σ : Fin k → Finset ι} {γ : Fin k → List (Finset ι)}
    (hη : ∀ i, V.IsCritical (η i)) (hη_inj : Function.Injective η)
    (hσ : ∀ i, V.IsCritical (σ i)) (hσ_inj : Function.Injective σ)
    (hdisj : ∀ i j, η i ≠ σ j)
    (hγ : ∀ i, V.IsFaceToCritPath (η i) (σ i) (γ i))
    (huniq_path : ∀ i δ, V.IsFaceToCritPath (η i) (σ i) δ → δ = γ i)
    (huniq_perm : ∀ π : Equiv.Perm (Fin k),
      (∀ i, ∃ δ, V.IsFaceToCritPath (η i) (σ (π i)) δ) → π = 1) :
    (V.cancelPairs η σ γ).IsGradientVectorField :=
  (cancelPairs_spec hV hη hη_inj hσ hσ_inj hdisj hγ huniq_path huniq_perm).1

/-- **Hersh's simultaneous multi-pair cancellation theorem (critical simplices)**: the critical
simplices of `V.cancelPairs η σ γ` are precisely the critical simplices of `V` outside the `k`
cancelled pairs `{η_i}` and `{σ_i}`. -/
theorem isCritical_cancelPairs_iff {k : ℕ} {V : DiscreteVectorField K}
    (hV : V.IsGradientVectorField) {η σ : Fin k → Finset ι} {γ : Fin k → List (Finset ι)}
    (hη : ∀ i, V.IsCritical (η i)) (hη_inj : Function.Injective η)
    (hσ : ∀ i, V.IsCritical (σ i)) (hσ_inj : Function.Injective σ)
    (hdisj : ∀ i j, η i ≠ σ j)
    (hγ : ∀ i, V.IsFaceToCritPath (η i) (σ i) (γ i))
    (huniq_path : ∀ i δ, V.IsFaceToCritPath (η i) (σ i) δ → δ = γ i)
    (huniq_perm : ∀ π : Equiv.Perm (Fin k),
      (∀ i, ∃ δ, V.IsFaceToCritPath (η i) (σ (π i)) δ) → π = 1)
    (τ : Finset ι) :
    (V.cancelPairs η σ γ).IsCritical τ ↔
      V.IsCritical τ ∧ (∀ i, τ ≠ η i) ∧ (∀ i, τ ≠ σ i) :=
  (cancelPairs_spec hV hη hη_inj hσ hσ_inj hdisj hγ huniq_path huniq_perm).2 τ

private lemma criticalCount_sdiff_image [Finite ι] {k d : ℕ} {V W : DiscreteVectorField K}
    {f : Fin k → Finset ι} (hf_inj : Function.Injective f)
    (hf_mem : ∀ i, f i ∈ V.criticalSimplices d)
    (hset : ∀ τ, τ ∈ W.criticalSimplices d ↔ τ ∈ V.criticalSimplices d ∧ ∀ i, τ ≠ f i) :
    W.criticalCount d + k = V.criticalCount d := by
  classical
  have heq : W.criticalSimplices d = V.criticalSimplices d \ Finset.univ.image f := by
    ext τ
    simp only [hset, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun ⟨i, hi⟩ ↦ h2 i hi.symm⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun i hi ↦ h2 ⟨i, hi.symm⟩⟩⟩
  have hsub : Finset.univ.image f ⊆ V.criticalSimplices d := by
    intro τ hτ; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hτ; exact hf_mem i
  have himg : (Finset.univ.image f).card = k := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  have hle := Finset.card_le_card hsub
  rw [criticalCount_def, criticalCount_def, heq, Finset.card_sdiff_of_subset hsub]; omega

private lemma isCritical_cancelPairs_of_card {k p : ℕ} {V : DiscreteVectorField K}
    (hV : V.IsGradientVectorField) {η σ : Fin k → Finset ι} {γ : Fin k → List (Finset ι)}
    (hη : ∀ i, V.IsCritical (η i)) (hη_inj : Function.Injective η)
    (hσ : ∀ i, V.IsCritical (σ i)) (hσ_inj : Function.Injective σ)
    (hγ : ∀ i, V.IsFaceToCritPath (η i) (σ i) (γ i))
    (huniq_path : ∀ i δ, V.IsFaceToCritPath (η i) (σ i) δ → δ = γ i)
    (huniq_perm : ∀ π : Equiv.Perm (Fin k),
      (∀ i, ∃ δ, V.IsFaceToCritPath (η i) (σ (π i)) δ) → π = 1)
    (hcard : ∀ i, (η i).card = p + 2) :
    (∀ j, (σ j).card = p + 1) ∧
      ∀ τ, (V.cancelPairs η σ γ).IsCritical τ ↔
        V.IsCritical τ ∧ (∀ i, τ ≠ η i) ∧ (∀ i, τ ≠ σ i) := by
  have hσ_card : ∀ j, (σ j).card = p + 1 := fun j ↦ by
    have := (hγ j).card_eq.1; have := hcard j; omega
  have hdisj : ∀ i j, η i ≠ σ j := fun i j h ↦ by
    have := hcard i; have := hσ_card j; rw [h] at *; omega
  exact ⟨hσ_card, isCritical_cancelPairs_iff hV hη hη_inj hσ hσ_inj hdisj hγ huniq_path huniq_perm⟩

/-- Simultaneous cancellation of `k` critical `(p + 1, p)`-pairs decrements `c_{p + 1}` by `k`. -/
theorem criticalCount_cancelPairs_succ [Finite ι] {k p : ℕ} {V : DiscreteVectorField K}
    (hV : V.IsGradientVectorField) {η σ : Fin k → Finset ι} {γ : Fin k → List (Finset ι)}
    (hη : ∀ i, V.IsCritical (η i)) (hη_inj : Function.Injective η)
    (hσ : ∀ i, V.IsCritical (σ i)) (hσ_inj : Function.Injective σ)
    (hγ : ∀ i, V.IsFaceToCritPath (η i) (σ i) (γ i))
    (huniq_path : ∀ i δ, V.IsFaceToCritPath (η i) (σ i) δ → δ = γ i)
    (huniq_perm : ∀ π : Equiv.Perm (Fin k),
      (∀ i, ∃ δ, V.IsFaceToCritPath (η i) (σ (π i)) δ) → π = 1)
    (hcard : ∀ i, (η i).card = p + 2) :
    (V.cancelPairs η σ γ).criticalCount (p + 1) + k = V.criticalCount (p + 1) := by
  obtain ⟨hσ_card, hcrit⟩ :=
    isCritical_cancelPairs_of_card hV hη hη_inj hσ hσ_inj hγ huniq_path huniq_perm hcard
  refine criticalCount_sdiff_image hη_inj (fun i ↦ mem_criticalSimplices_iff.mpr ⟨hcard i, hη i⟩)
    fun τ ↦ ?_
  simp only [mem_criticalSimplices_iff, hcrit]
  exact ⟨fun ⟨hc, hv, h1, _⟩ ↦ ⟨⟨hc, hv⟩, h1⟩,
    fun ⟨⟨hc, hv⟩, h1⟩ ↦ ⟨hc, hv, h1, fun j hj ↦ by subst hj; have := hσ_card j; omega⟩⟩

/-- Simultaneous cancellation of `k` critical `(p + 1, p)`-pairs decrements `c_p` by `k`. -/
theorem criticalCount_cancelPairs_base [Finite ι] {k p : ℕ} {V : DiscreteVectorField K}
    (hV : V.IsGradientVectorField) {η σ : Fin k → Finset ι} {γ : Fin k → List (Finset ι)}
    (hη : ∀ i, V.IsCritical (η i)) (hη_inj : Function.Injective η)
    (hσ : ∀ i, V.IsCritical (σ i)) (hσ_inj : Function.Injective σ)
    (hγ : ∀ i, V.IsFaceToCritPath (η i) (σ i) (γ i))
    (huniq_path : ∀ i δ, V.IsFaceToCritPath (η i) (σ i) δ → δ = γ i)
    (huniq_perm : ∀ π : Equiv.Perm (Fin k),
      (∀ i, ∃ δ, V.IsFaceToCritPath (η i) (σ (π i)) δ) → π = 1)
    (hcard : ∀ i, (η i).card = p + 2) :
    (V.cancelPairs η σ γ).criticalCount p + k = V.criticalCount p := by
  obtain ⟨hσ_card, hcrit⟩ :=
    isCritical_cancelPairs_of_card hV hη hη_inj hσ hσ_inj hγ huniq_path huniq_perm hcard
  refine criticalCount_sdiff_image hσ_inj
    (fun i ↦ mem_criticalSimplices_iff.mpr ⟨hσ_card i, hσ i⟩) fun τ ↦ ?_
  simp only [mem_criticalSimplices_iff, hcrit]
  exact ⟨fun ⟨hc, hv, _, h2⟩ ↦ ⟨⟨hc, hv⟩, h2⟩,
    fun ⟨⟨hc, hv⟩, h2⟩ ↦ ⟨hc, hv, fun i hi ↦ by subst hi; have := hcard i; omega, h2⟩⟩

/-- Simultaneous cancellation of `k` critical `(p + 1, p)`-pairs leaves `c_q` unchanged for all
`q ∉ {p, p + 1}`. -/
theorem criticalCount_cancelPairs_of_ne [Finite ι] {k p q : ℕ} {V : DiscreteVectorField K}
    (hV : V.IsGradientVectorField) {η σ : Fin k → Finset ι} {γ : Fin k → List (Finset ι)}
    (hη : ∀ i, V.IsCritical (η i)) (hη_inj : Function.Injective η)
    (hσ : ∀ i, V.IsCritical (σ i)) (hσ_inj : Function.Injective σ)
    (hγ : ∀ i, V.IsFaceToCritPath (η i) (σ i) (γ i))
    (huniq_path : ∀ i δ, V.IsFaceToCritPath (η i) (σ i) δ → δ = γ i)
    (huniq_perm : ∀ π : Equiv.Perm (Fin k),
      (∀ i, ∃ δ, V.IsFaceToCritPath (η i) (σ (π i)) δ) → π = 1)
    (hcard : ∀ i, (η i).card = p + 2) (hqp : q ≠ p) (hqp1 : q ≠ p + 1) :
    (V.cancelPairs η σ γ).criticalCount q = V.criticalCount q := by
  obtain ⟨hσ_card, hcrit⟩ :=
    isCritical_cancelPairs_of_card hV hη hη_inj hσ hσ_inj hγ huniq_path huniq_perm hcard
  rw [criticalCount_def, criticalCount_def]; congr 1; ext τ
  simp only [mem_criticalSimplices_iff, hcrit]
  exact ⟨fun ⟨hc, hv, _, _⟩ ↦ ⟨hc, hv⟩,
    fun ⟨hc, hv⟩ ↦ ⟨hc, hv, fun i hi ↦ by subst hi; have := hcard i; omega,
      fun j hj ↦ by subst hj; have := hσ_card j; omega⟩⟩

end DiscreteVectorField

/-! ### 5. Non-vacuity witness for two-pair simultaneous cancellation on `Fin 3` -/

/-- Non-vacuity witness on `Fin 3`: on the two-edge path complex `{0, 1}, {1, 2}`, simultaneous
cancellation of `2` critical `(1, 0)`-pairs from `empty K` produces a gradient vector field with
`c_0 = 1` and `c_1 = 0`. -/
theorem exists_cancelPairs_two_fin_three :
    ∃ (K : AbstractSimplicialComplex (Fin 3))
      (η σ : Fin 2 → Finset (Fin 3)) (γ : Fin 2 → List (Finset (Fin 3))),
      let V := (DiscreteVectorField.empty K).cancelPairs η σ γ
      V.IsGradientVectorField ∧ V.criticalCount 0 = 1 ∧ V.criticalCount 1 = 0 := by
  let K : AbstractSimplicialComplex (Fin 3) :=
    { faces := {τ : Finset (Fin 3) | τ.Nonempty ∧ (2 : Fin 3) ∉ τ ∨
        τ.Nonempty ∧ (0 : Fin 3) ∉ τ}
      isRelLowerSet_faces := by
        rintro τ (⟨hne, h2⟩ | ⟨hne, h0⟩)
        · exact ⟨hne, fun ρ hρτ hρne ↦ Or.inl ⟨hρne, fun h ↦ h2 (hρτ h)⟩⟩
        · exact ⟨hne, fun ρ hρτ hρne ↦ Or.inr ⟨hρne, fun h ↦ h0 (hρτ h)⟩⟩
      singleton_mem := fun v ↦ by fin_cases v <;> simp }
  let η : Fin 2 → Finset (Fin 3) := fun i ↦ if i = 0 then {0, 1} else {1, 2}
  let σ : Fin 2 → Finset (Fin 3) := fun i ↦ if i = 0 then {0} else {2}
  let γ : Fin 2 → List (Finset (Fin 3)) := fun i ↦ [σ i]
  have hη : ∀ i, (DiscreteVectorField.empty K).IsCritical (η i) := fun i ↦ by
    fin_cases i
    · exact (DiscreteVectorField.isCritical_empty_iff K _).mpr (Or.inl ⟨by decide, by decide⟩)
    · exact (DiscreteVectorField.isCritical_empty_iff K _).mpr (Or.inr ⟨by decide, by decide⟩)
  have hη_inj : Function.Injective η := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · rfl
  have hσ : ∀ i, (DiscreteVectorField.empty K).IsCritical (σ i) := fun i ↦ by
    fin_cases i
    · exact (DiscreteVectorField.isCritical_empty_iff K _).mpr (K.singleton_mem 0)
    · exact (DiscreteVectorField.isCritical_empty_iff K _).mpr (K.singleton_mem 2)
  have hσ_inj : Function.Injective σ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · rfl
  have hcard : ∀ i, (η i).card = 0 + 2 := fun i ↦ by fin_cases i <;> decide
  have hdisj : ∀ i j, η i ≠ σ j := fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  have hγ : ∀ i, (DiscreteVectorField.empty K).IsFaceToCritPath (η i) (σ i) (γ i) := fun i ↦
    ⟨List.cons_ne_nil _ _, DiscreteVectorField.isGradientPath_singleton (hσ i).1,
      by fin_cases i <;> exact ⟨by decide, by decide⟩, rfl⟩
  have hempty_s : ∀ {a b : Finset (Fin 3)} {δ : List (Finset (Fin 3))},
      (DiscreteVectorField.empty K).IsFaceToCritPath a b δ → δ = [b] ∧ IsCodimOneFace b a := by
    rintro a b δ ⟨hne, ⟨_, _, hchain⟩, hhead, hlast⟩
    rcases δ with _ | ⟨x, _ | ⟨y, ys⟩⟩
    · exact (hne rfl).elim
    · simp only [List.getLast_singleton, List.head_cons] at hlast hhead
      subst hlast; exact ⟨rfl, hhead⟩
    · obtain ⟨β, hup, _⟩ := (List.isChain_cons_cons.mp hchain).1; simp at hup
  have huniq_path : ∀ i δ,
      (DiscreteVectorField.empty K).IsFaceToCritPath (η i) (σ i) δ → δ = γ i :=
    fun _ _ hδ ↦ (hempty_s hδ).1
  have huniq_perm : ∀ π : Equiv.Perm (Fin 2),
      (∀ i, ∃ δ, (DiscreteVectorField.empty K).IsFaceToCritPath (η i) (σ (π i)) δ) → π = 1 := by
    intro π hπ; obtain ⟨δ0, hδ0⟩ := hπ 0
    have hsub0 : σ (π 0) ⊆ η 0 := (hempty_s hδ0).2.1.1
    have hπ0 : π 0 = 0 := by
      rcases Fin.exists_fin_two.mp ⟨π 0, rfl⟩ with h0 | h1
      · exact h0
      · rw [h1] at hsub0; simp [σ, η] at hsub0
    ext i; fin_cases i
    · simp [hπ0]
    · rcases Fin.exists_fin_two.mp ⟨π 1, rfl⟩ with h0 | h1
      · exact absurd (π.injective (h0.trans hπ0.symm)) (by decide)
      · simp [h1]
  have hg := DiscreteVectorField.isGradientVectorField_empty K
  have hgrad := hg.cancelPairs hη hη_inj hσ hσ_inj hdisj hγ huniq_path huniq_perm
  have hc0 := DiscreteVectorField.criticalCount_cancelPairs_base hg hη hη_inj hσ hσ_inj
    hγ huniq_path huniq_perm hcard
  have hc1 := DiscreteVectorField.criticalCount_cancelPairs_succ hg hη hη_inj hσ hσ_inj
    hγ huniq_path huniq_perm hcard
  have he0 : (DiscreteVectorField.empty K).criticalCount 0 = 3 := by
    have hset : (DiscreteVectorField.empty K).criticalSimplices 0 = {{0}, {1}, {2}} := by
      ext τ; simp only [DiscreteVectorField.mem_criticalSimplices_iff,
        DiscreteVectorField.isCritical_empty_iff]
      refine ⟨fun ⟨hc, _⟩ ↦ ?_, fun hm ↦ ?_⟩
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc; fin_cases v <;> simp
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl <;> exact ⟨by decide, K.singleton_mem _⟩
    rw [DiscreteVectorField.criticalCount_def, hset]; decide
  have he1 : (DiscreteVectorField.empty K).criticalCount 1 = 2 := by
    have hset : (DiscreteVectorField.empty K).criticalSimplices 1 = {{0, 1}, {1, 2}} := by
      ext τ; simp only [DiscreteVectorField.mem_criticalSimplices_iff,
        DiscreteVectorField.isCritical_empty_iff]
      refine ⟨fun ⟨hc, hmem⟩ ↦ ?_, fun hm ↦ ?_⟩
      · rcases hmem with ⟨_, h2⟩ | ⟨_, h0⟩
        · have hsub : τ ⊆ {0, 1} := fun x hx ↦ by fin_cases x <;> simp_all
          rw [Finset.eq_of_subset_of_card_le hsub (by rw [hc]; decide)]; simp
        · have hsub : τ ⊆ {1, 2} := fun x hx ↦ by fin_cases x <;> simp_all
          rw [Finset.eq_of_subset_of_card_le hsub (by rw [hc]; decide)]; simp
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact ⟨by decide, Or.inl ⟨by decide, by decide⟩⟩
        · exact ⟨by decide, Or.inr ⟨by decide, by decide⟩⟩
    rw [DiscreteVectorField.criticalCount_def, hset]; decide
  exact ⟨K, η, σ, γ, hgrad, by omega, by simpa [he1] using hc1⟩

end DiscreteVectorField

end AbstractSimplicialComplex
