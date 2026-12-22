module

public import Mathlib.Order.Zorn

/-!
# Beth Frames, Maximal Chain Extensions, and Beth vs. Kripke Valuations

Order-theoretic maximal-chain (`Flag`) tail extension, Beth closures on posets, relativization of
Beth closures from the ambient frame to principal upper sets `Set.Ici w`, and the comparison
between Beth and Kripke valuations on trees versus general partially ordered frames.

## Main definitions

- `PaperLib.Order.bethClosure`: Beth bar closure of a predicate on a partial order.
- `PaperLib.Order.IsBethValuation`: Beth bar-closed valuation on a partially ordered frame.
- `PaperLib.Order.IsKripkeValuation`: upward-persistent Kripke valuation on a partial order.

## Main results

- `PaperLib.Order.exists_flag_tail_extension`: extending a maximal chain above `w` to pass through
  a predecessor `v ≤ w` while agreeing with the original maximal chain on `Set.Ici w`.
- `PaperLib.Order.bethClosure_iff`, `PaperLib.Order.self_imp_bethClosure`,
  `PaperLib.Order.bethClosure.mono`, `PaperLib.Order.bethClosure_iff_flag_Ici`: characterization,
  monotonicity for monotone predicates, and relativization to principal upper sets.
- `PaperLib.Order.IsBethValuation.isKripkeValuation_of_downwardLinear`: every Beth valuation on a
  downward-linear (tree) partial order is a Kripke valuation.
- `PaperLib.Order.isKripkeValuation_bool_top`, `PaperLib.Order.not_isBethValuation_bool_top`,
  `PaperLib.Order.isBethValuation_prod_bool_true_false`,
  `PaperLib.Order.not_isKripkeValuation_prod_bool_true_false`: separating examples on `Bool` and
  `Bool × Bool`.

## References

- A. S. Troelstra and D. van Dalen, *Constructivism in Mathematics: An Introduction*, Studies in
  Logic and the Foundations of Mathematics, North-Holland, 1988, DOI
  `10.1016/s0049-237x(09)x7019-9`.
- D. van Dalen, *Logic and Structure*, Universitext, Springer, 1980, DOI
  `10.1007/978-1-4471-4558-5`.
* Victor Barroso-Nascimento, Joaquim T. Waddington, and Elaine Pimentel (2026), Connecting
  Base-Extension Semantics, Beth Semantics, and Ecumenical Logic, arXiv:2610.38871 (CC-BY-4.0) —
  originating paper introducing the consistent-BeS + Flag/Beth-bar synthesis and bridge
  theorems.
* Tor Sandqvist (2015), Base-extension semantics for intuitionistic logic (cited as
  Sandqvist2015-SANBSF in Ecumenical_Pts.tex) — foundational base-extension semantics reference
  omitted from Defs.lean.
* Pimentel et al. (2025) (cited as Pimentel2025-PIMAEV in Ecumenical_Pts.tex) — prior
  formulation of consistent BeS with bot as a basic sentence in bases.
-/

public section

universe u v

namespace PaperLib.Order

section FlagExtension

variable {W : Type u} [PartialOrder W]

private lemma flag_mem_of_forall_comparable (α : Flag W)
    {z : W} (hcomp : ∀ u ∈ (α : Set W), z ≤ u ∨ u ≤ z) : z ∈ α := by
  have hins : (α : Set W) = insert z (α : Set W) :=
    α.maxChain.2 (α.chain_le.insert fun u hu _ ↦ hcomp u hu) (Set.subset_insert z _)
  change z ∈ (α : Set W)
  rw [hins]
  exact Set.mem_insert z _

/-- Given `v ≤ w` and a maximal chain `α : Flag W` containing `w`, there exists a maximal chain
`θ : Flag W` containing `v` that agrees with `α` on all elements `z ≥ w`. -/
theorem exists_flag_tail_extension {v w : W} (hvw : v ≤ w) {α : Flag W} (hw : w ∈ α) :
    ∃ θ : Flag W, v ∈ θ ∧ (∀ z ∈ α, w ≤ z → z ∈ θ) ∧ (∀ z ∈ θ, w ≤ z → z ∈ α) := by
  let β : Set W := insert v {z ∈ (α : Set W) | w ≤ z}
  have hβ : IsChain (· ≤ ·) β := by
    intro x hx y hy _
    rcases hx with rfl | ⟨hxα, hwx⟩ <;> rcases hy with rfl | ⟨hyα, hwy⟩
    · exact Or.inl le_rfl
    · exact Or.inl (hvw.trans hwy)
    · exact Or.inr (hvw.trans hwx)
    · exact α.le_or_le hxα hyα
  obtain ⟨θ, hβθ⟩ := hβ.exists_subset_flag
  refine ⟨θ, hβθ (Set.mem_insert v _),
    fun z hzα hwz ↦ hβθ (Set.mem_insert_of_mem v ⟨hzα, hwz⟩), fun z hzθ hwz ↦ ?_⟩
  refine flag_mem_of_forall_comparable α (fun u huα ↦ ?_)
  rcases α.le_or_le huα hw with huw | hwu
  · exact Or.inr (huw.trans hwz)
  · exact θ.le_or_le hzθ (hβθ (Set.mem_insert_of_mem v ⟨huα, hwu⟩))

/-- The Beth bar closure of a predicate `P : W → Prop`: `bethClosure P w` holds iff every maximal
chain through `w` meets `{w' | P w'}`. -/
@[expose]
def bethClosure (P : W → Prop) (w : W) : Prop :=
  ∀ α : Flag W, w ∈ α → ∃ w' ∈ α, P w'

/-- Characterization of `bethClosure P w` via maximal chains through `w`. -/
theorem bethClosure_iff (P : W → Prop) (w : W) :
    bethClosure P w ↔ ∀ α : Flag W, w ∈ α → ∃ w' ∈ α, P w' := Iff.rfl

/-- Any world satisfying `P` satisfies `bethClosure P`. -/
theorem self_imp_bethClosure {P : W → Prop} {w : W} (hw : P w) : bethClosure P w :=
  fun _ hmem ↦ ⟨w, hmem, hw⟩

/-- The Beth bar closure of the constantly true predicate holds at every world. -/
@[simp]
theorem bethClosure_true (w : W) : bethClosure (fun _ : W ↦ True) w :=
  self_imp_bethClosure trivial

/-- The Beth bar closure of the constantly false predicate never holds. -/
@[simp]
theorem bethClosure_false (w : W) : ¬ bethClosure (fun _ : W ↦ False) w := by
  intro h
  obtain ⟨α, hsub⟩ :=
    ((Set.subsingleton_singleton (a := w)).isChain (r := (· ≤ ·))).exists_subset_flag
  obtain ⟨_, _, hf⟩ := h α (hsub (Set.mem_singleton w))
  exact hf

/-- Monotonicity of the Beth closure for monotone predicates on any partial order. -/
theorem bethClosure.mono {P : W → Prop} (hP : Monotone P) {v w : W} (hvw : v ≤ w)
    (hv : bethClosure P v) : bethClosure P w := by
  intro α hwα
  obtain ⟨θ, hvθ, hfwd, hback⟩ := exists_flag_tail_extension hvw hwα
  obtain ⟨z, hzθ, hPz⟩ := hv θ hvθ
  have hwθ : w ∈ θ := hfwd w hwα le_rfl
  rcases θ.le_or_le hwθ hzθ with hwz | hzw
  · exact ⟨z, hback z hzθ hwz, hPz⟩
  · exact ⟨w, hwα, hP hzw hPz⟩

/-- Relativization of Beth closure from ambient maximal chains (`Flag W`) to maximal chains in
the principal upper set `Flag (Set.Ici w)` for monotone predicates. -/
theorem bethClosure_iff_flag_Ici {P : W → Prop} (hP : Monotone P) (w : W) :
    bethClosure P w ↔ ∀ β : Flag (Set.Ici w), ∃ x ∈ β, P x.val := by
  let botIci : Set.Ici w := ⟨w, le_rfl⟩
  have hbot_mem : ∀ β : Flag (Set.Ici w), botIci ∈ β := by
    intro β
    exact flag_mem_of_forall_comparable β (fun y _ ↦ Or.inl y.property)
  constructor
  · intro h wβ
    have hchain : IsChain (· ≤ ·) (Subtype.val '' (wβ : Set (Set.Ici w))) := by
      intro a ha b hb _
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨y, hy, rfl⟩ := hb
      exact wβ.le_or_le hx hy
    obtain ⟨α, hsub⟩ := hchain.exists_subset_flag
    have hwα : w ∈ α := hsub ⟨botIci, hbot_mem wβ, rfl⟩
    obtain ⟨z, hzα, hPz⟩ := h α hwα
    rcases α.le_or_le hwα hzα with hwz | hzw
    · let x : Set.Ici w := ⟨z, hwz⟩
      refine ⟨x, flag_mem_of_forall_comparable wβ (fun y hy ↦ ?_), hPz⟩
      exact α.le_or_le hzα (hsub ⟨y, hy, rfl⟩)
    · exact ⟨botIci, hbot_mem wβ, hP hzw hPz⟩
  · intro h α hwα
    let β₀ : Set (Set.Ici w) := {x | x.val ∈ α}
    have hchain : IsChain (· ≤ ·) β₀ := by
      intro x hx y hy _
      exact α.le_or_le hx hy
    obtain ⟨β, hβsub⟩ := hchain.exists_subset_flag
    obtain ⟨x, hxβ, hPx⟩ := h β
    refine ⟨x.val, flag_mem_of_forall_comparable α (fun y hyα ↦ ?_), hPx⟩
    rcases α.le_or_le hyα hwα with hyw | hwy
    · exact Or.inr (hyw.trans x.property)
    · exact β.le_or_le hxβ (hβsub (show (⟨y, hwy⟩ : Set.Ici w) ∈ β₀ from hyα))

end FlagExtension

section Valuations

/-- A Beth valuation `V : W → Set At` on a partial order `W`: whenever every maximal chain through
`w` meets `V · p`, we already have `p ∈ V w`. -/
@[expose]
def IsBethValuation {W : Type u} [PartialOrder W] {At : Type v} (V : W → Set At) : Prop :=
  ∀ w p, bethClosure (fun u ↦ p ∈ V u) w → p ∈ V w

/-- Characterization of `IsBethValuation V` via maximal chains. -/
theorem isBethValuation_iff {W : Type u} [PartialOrder W] {At : Type v} (V : W → Set At) :
    IsBethValuation V ↔ ∀ w p, (∀ α : Flag W, w ∈ α → ∃ w' ∈ α, p ∈ V w') → p ∈ V w := Iff.rfl

/-- A Kripke valuation `V : W → Set At` on a partial order `W`: atomic truth is persistent upward
along `≤`. -/
@[expose]
def IsKripkeValuation {W : Type u} [PartialOrder W] {At : Type v} (V : W → Set At) : Prop :=
  ∀ ⦃w w' : W⦄, w ≤ w' → ∀ p, p ∈ V w → p ∈ V w'

/-- Characterization of `IsKripkeValuation V` via upward persistence along `≤`. -/
theorem isKripkeValuation_iff {W : Type u} [PartialOrder W] {At : Type v} (V : W → Set At) :
    IsKripkeValuation V ↔ ∀ ⦃w w' : W⦄, w ≤ w' → ∀ p, p ∈ V w → p ∈ V w' := Iff.rfl

/-- On a downward-linear partial order (every principal lower set is a chain, as in Beth trees),
every Beth valuation is a Kripke valuation. -/
theorem IsBethValuation.isKripkeValuation_of_downwardLinear
    {W : Type u} [PartialOrder W] (hdown : ∀ a b c : W, a ≤ c → b ≤ c → a ≤ b ∨ b ≤ a)
    {At : Type v} {V : W → Set At} (hV : IsBethValuation V) :
    IsKripkeValuation V := by
  intro v w hvw p hpv
  refine hV w p (fun α hwα ↦ ⟨v, flag_mem_of_forall_comparable α (fun u huα ↦ ?_), hpv⟩)
  rcases α.le_or_le huα hwα with huw | hwu
  · exact hdown v u w hvw huw
  · exact Or.inl (hvw.trans hwu)

/-- Separating witness on `Bool` (`false < true`): the valuation holding only at `true` is a Kripke
valuation. -/
theorem isKripkeValuation_bool_top :
    IsKripkeValuation (fun b : Bool ↦ if b then ({()} : Set Unit) else ∅) := by
  intro x y hxy p hp
  cases x <;> cases y
  · exact hp
  · simp only [↓reduceIte, Set.mem_singleton_iff]
  · exfalso
    revert hxy
    decide
  · exact hp

/-- Separating witness on `Bool` (`false < true`): the valuation holding only at `true` is not a
Beth valuation, since `{false, true}` is the unique maximal chain through `false`. -/
theorem not_isBethValuation_bool_top :
    ¬ IsBethValuation (fun b : Bool ↦ if b then ({()} : Set Unit) else ∅) := by
  intro h
  have hmem : () ∈ (if false then ({()} : Set Unit) else ∅) := by
    refine h false () (fun α _ ↦ ⟨true, α.top_mem, ?_⟩)
    simp
  simp at hmem

/-- Separating witness on the diamond poset `Bool × Bool`: without downward linearity or prior
monotonicity, the valuation holding solely at `(true, false)` satisfies the Beth bar condition on
all maximal chains. -/
theorem isBethValuation_prod_bool_true_false :
    IsBethValuation (fun x : Bool × Bool ↦ if x = (true, false) then ({()} : Set Unit) else ∅) := by
  intro w p h
  by_cases hw : w = (true, false)
  · subst hw
    simp
  · exfalso
    let c : Set (Bool × Bool) := {(false, false), (false, true), (true, true)}
    have hc : IsChain (· ≤ ·) c := by
      intro x hx y hy _
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> decide
    obtain ⟨α, hcα⟩ := hc.exists_subset_flag
    have hwα : w ∈ α := by
      rcases w with ⟨a, b⟩
      cases a <;> cases b
      · exact hcα (by simp [c])
      · exact hcα (by simp [c])
      · exact absurd rfl hw
      · exact hcα (by simp [c])
    obtain ⟨w', hw'α, hpw'⟩ := h α hwα
    have hw'eq : w' = (true, false) := by
      by_contra hne
      simp [hne] at hpw'
    subst hw'eq
    have hft : (false, true) ∈ α := hcα (by simp [c])
    rcases α.le_or_le hw'α hft with hle | hge
    · revert hle; decide
    · revert hge; decide

/-- Separating witness on the diamond poset `Bool × Bool`: the Beth valuation holding solely at
`(true, false)` is not upward persistent along `≤` at `(true, false) ≤ (true, true)`. -/
theorem not_isKripkeValuation_prod_bool_true_false :
    ¬ IsKripkeValuation
      (fun x : Bool × Bool ↦ if x = (true, false) then ({()} : Set Unit) else ∅) := by
  intro h
  have hle : ((true, false) : Bool × Bool) ≤ (true, true) := by decide
  have hmem := h hle () (by simp)
  simp at hmem

end Valuations

end PaperLib.Order
