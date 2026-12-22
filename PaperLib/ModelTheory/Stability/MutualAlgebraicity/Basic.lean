module

public import Mathlib.ModelTheory.Order
public import Mathlib.Data.Set.Card
public import PaperLib.ModelTheory.Interpretation.PrenexHierarchy
public import PaperLib.ModelTheory.UniversalAlgebra.Jonsson
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Lattice

/-!
# Mutual Algebraicity of First-Order Formulas and Structures

Foundations of Laskowski's theory of mutual algebraicity for first-order formulas and structures
over an arbitrary language `L`:
- Mutually algebraic formulas (`Formula.IsMutuallyAlgebraicWithBound`,
  `Formula.IsMutuallyAlgebraic`) and closure under subsingleton variable types, `⊥`, `⊔`, `⊓`,
  surjective relabelings, constant substitutions, and existential projection (`exs`, `iExs`).
- Boolean combinations (`Formula.IsBooleanCombinationOfMutuallyAlgebraic`), arbitrary relabelings,
  DNF into mutually algebraic literals, and `Structure.IsMutuallyAlgebraic`.
- Benchmark witnesses: unary relational/constant structures (`isMutuallyAlgebraic_of_unary`),
  `(ℕ, Succ)` on `unarySuccLanguage` (`isMutuallyAlgebraic_nat_succ`), and `(ℚ, ≤)`
  (`not_isMutuallyAlgebraic_rat_order`).

## Main declarations

- `PaperLib.FirstOrder.Language.Formula.IsMutuallyAlgebraicWithBound`,
  `PaperLib.FirstOrder.Language.Formula.IsMutuallyAlgebraic`,
  `PaperLib.FirstOrder.Language.Formula.IsBooleanCombinationOfMutuallyAlgebraic`,
  `PaperLib.FirstOrder.Language.Structure.IsMutuallyAlgebraic`
- `PaperLib.FirstOrder.Language.exists_dnf_of_isQF`,
  `PaperLib.FirstOrder.Language.exists_qf_of_elim_literal_conj`,
  `PaperLib.FirstOrder.Language.Structure.isMutuallyAlgebraic_of_qf_of_atomic`
- `PaperLib.FirstOrder.Language.Structure.isMutuallyAlgebraic_of_unary`,
  `PaperLib.FirstOrder.Language.succPow`,
  `PaperLib.FirstOrder.Language.Structure.isMutuallyAlgebraic_nat_succ`,
  `PaperLib.FirstOrder.Language.Structure.not_isMutuallyAlgebraic_rat_order`

## References

* Patrick Lutz, James Walsh, *A theory satisfying a strong version of Tennenbaum's theorem*,
  arXiv:2309.11598 (2023) (source licensed under CC BY 4.0).
-/

public section

universe u v u' u'' w

open FirstOrder FirstOrder.Language

namespace PaperLib.FirstOrder.Language

/-! ### 1. Mutually Algebraic Formulas and Closure Properties -/

namespace Formula

section Definitions
variable {L : Language.{u, v}}

/-- Helper choosing between `a₀ : S → M` and `a₁ : (Sᶜ : Set α) → M` on `α`. -/
noncomputable def patchTuple {α : Type u'} {M : Type w} (S : Set α)
    (a₀ : ↥S → M) (a₁ : ↥(Sᶜ : Set α) → M) (i : α) : M :=
  let _ := Classical.propDecidable (i ∈ S)
  if hi : i ∈ S then a₀ ⟨i, hi⟩ else a₁ ⟨i, hi⟩

/-- `patchTuple` evaluates to `a₀ ⟨i, hi⟩` when `i ∈ S`. -/
@[simp] lemma patchTuple_of_mem {α : Type u'} {M : Type w} {S : Set α}
    (a₀ : ↥S → M) (a₁ : ↥(Sᶜ : Set α) → M) {i : α} (hi : i ∈ S) :
    patchTuple S a₀ a₁ i = a₀ ⟨i, hi⟩ := by classical simp [patchTuple, hi]

/-- `patchTuple` evaluates to `a₁ ⟨i, hi⟩` when `i ∉ S`. -/
@[simp] lemma patchTuple_of_notMem {α : Type u'} {M : Type w} {S : Set α}
    (a₀ : ↥S → M) (a₁ : ↥(Sᶜ : Set α) → M) {i : α} (hi : i ∉ S) :
    patchTuple S a₀ a₁ i = a₁ ⟨i, hi⟩ := by classical simp [patchTuple, hi]

/-- A formula `φ : L[[M]].Formula α` is *mutually algebraic with bound `k`* in `M` if for every
nonempty proper partition `S ⊔ Sᶜ` of `α` and every `a₀ : S → M`, at most `k` tuples `a₁ : Sᶜ → M`
extend `a₀` to a realization of `φ`. -/
@[expose] def IsMutuallyAlgebraicWithBound (M : Type w) [L.Structure M] {α : Type u'}
    (φ : L[[M]].Formula α) (k : ℕ) : Prop :=
  ∀ S : Set α, S.Nonempty → (Sᶜ : Set α).Nonempty → ∀ a₀ : ↥S → M,
    ({a₁ : ↥(Sᶜ : Set α) → M | φ.Realize (patchTuple S a₀ a₁)}).encard ≤ k

/-- Definitional unfolding of `Formula.IsMutuallyAlgebraicWithBound`. -/
lemma isMutuallyAlgebraicWithBound_def (M : Type w) [L.Structure M] {α : Type u'}
    (φ : L[[M]].Formula α) (k : ℕ) :
    IsMutuallyAlgebraicWithBound M φ k =
      (∀ S : Set α, S.Nonempty → (Sᶜ : Set α).Nonempty → ∀ a₀ : ↥S → M,
        ({a₁ : ↥(Sᶜ : Set α) → M | φ.Realize (patchTuple S a₀ a₁)}).encard ≤ k) := rfl

/-- Characterization of `Formula.IsMutuallyAlgebraicWithBound`. -/
@[grind =] lemma isMutuallyAlgebraicWithBound_iff (M : Type w) [L.Structure M] {α : Type u'}
    (φ : L[[M]].Formula α) (k : ℕ) :
    IsMutuallyAlgebraicWithBound M φ k ↔
      ∀ S : Set α, S.Nonempty → (Sᶜ : Set α).Nonempty → ∀ a₀ : ↥S → M,
        ({a₁ : ↥(Sᶜ : Set α) → M | φ.Realize (patchTuple S a₀ a₁)}).encard ≤ k := Iff.rfl

/-- A formula `φ : L[[M]].Formula α` is *mutually algebraic* in `M` if it is mutually algebraic
with some finite bound `k : ℕ`. -/
@[expose] def IsMutuallyAlgebraic (M : Type w) [L.Structure M] {α : Type u'}
    (φ : L[[M]].Formula α) : Prop := ∃ k : ℕ, IsMutuallyAlgebraicWithBound M φ k

/-- Definitional unfolding of `Formula.IsMutuallyAlgebraic`. -/
lemma isMutuallyAlgebraic_def (M : Type w) [L.Structure M] {α : Type u'} (φ : L[[M]].Formula α) :
    IsMutuallyAlgebraic M φ = (∃ k : ℕ, IsMutuallyAlgebraicWithBound M φ k) := rfl

/-- Characterization of `Formula.IsMutuallyAlgebraic`. -/
@[grind =] lemma isMutuallyAlgebraic_iff (M : Type w) [L.Structure M] {α : Type u'}
    (φ : L[[M]].Formula α) :
    IsMutuallyAlgebraic M φ ↔ ∃ k : ℕ, IsMutuallyAlgebraicWithBound M φ k := Iff.rfl
end Definitions

section ClosureProperties
variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {α : Type u'} {β : Type u''}

/-- Bounded mutual algebraicity implies mutual algebraicity. -/
theorem IsMutuallyAlgebraicWithBound.isMutuallyAlgebraic {φ : L[[M]].Formula α} {k : ℕ}
    (h : IsMutuallyAlgebraicWithBound M φ k) : IsMutuallyAlgebraic M φ := ⟨k, h⟩

/-- Monotonicity of `IsMutuallyAlgebraicWithBound` in the bound `k`. -/
theorem IsMutuallyAlgebraicWithBound.mono {φ : L[[M]].Formula α} {k₁ k₂ : ℕ}
    (h : IsMutuallyAlgebraicWithBound M φ k₁) (hk : k₁ ≤ k₂) :
    IsMutuallyAlgebraicWithBound M φ k₂ :=
  fun S hS hSc a₀ ↦ (h S hS hSc a₀).trans (Nat.cast_le.mpr hk)

/-- If `φ` implies `ψ` in `M` and `ψ` is mutually algebraic with bound `k`, so is `φ`. -/
theorem IsMutuallyAlgebraicWithBound.of_imp {φ ψ : L[[M]].Formula α} {k : ℕ}
    (himp : ∀ a : α → M, φ.Realize a → ψ.Realize a)
    (hψ : IsMutuallyAlgebraicWithBound M ψ k) : IsMutuallyAlgebraicWithBound M φ k :=
  fun S hS hSc a₀ ↦ (Set.encard_mono fun _ ha₁ ↦ himp _ ha₁).trans (hψ S hS hSc a₀)

/-- Congruence of `IsMutuallyAlgebraicWithBound` under semantic equivalence in `M`. -/
theorem IsMutuallyAlgebraicWithBound.congr {φ ψ : L[[M]].Formula α} {k : ℕ}
    (heq : ∀ a : α → M, φ.Realize a ↔ ψ.Realize a) :
    IsMutuallyAlgebraicWithBound M φ k ↔ IsMutuallyAlgebraicWithBound M ψ k :=
  ⟨fun h ↦ h.of_imp fun a ha ↦ (heq a).mpr ha, fun h ↦ h.of_imp fun a ha ↦ (heq a).mp ha⟩

/-- If `φ` implies `ψ` in `M` and `ψ` is mutually algebraic, so is `φ`. -/
theorem IsMutuallyAlgebraic.of_imp {φ ψ : L[[M]].Formula α}
    (himp : ∀ a : α → M, φ.Realize a → ψ.Realize a) (hψ : IsMutuallyAlgebraic M ψ) :
    IsMutuallyAlgebraic M φ := let ⟨k, hk⟩ := hψ; ⟨k, hk.of_imp himp⟩

/-- Congruence of `IsMutuallyAlgebraic` under semantic equivalence in `M`. -/
theorem IsMutuallyAlgebraic.congr {φ ψ : L[[M]].Formula α}
    (heq : ∀ a : α → M, φ.Realize a ↔ ψ.Realize a) :
    IsMutuallyAlgebraic M φ ↔ IsMutuallyAlgebraic M ψ :=
  ⟨fun h ↦ h.of_imp fun a ha ↦ (heq a).mpr ha, fun h ↦ h.of_imp fun a ha ↦ (heq a).mp ha⟩

/-- Every formula over a `Subsingleton` variable type is mutually algebraic with bound `0`. -/
theorem isMutuallyAlgebraicWithBound_of_subsingleton [Subsingleton α] (φ : L[[M]].Formula α) :
    IsMutuallyAlgebraicWithBound M φ 0 :=
  fun _ ⟨x, hx⟩ ⟨y, hy⟩ _ ↦ False.elim (hy (Subsingleton.elim x y ▸ hx))

/-- Every formula over a `Subsingleton` variable type is mutually algebraic. -/
theorem isMutuallyAlgebraic_of_subsingleton [Subsingleton α] (φ : L[[M]].Formula α) :
    IsMutuallyAlgebraic M φ := ⟨0, isMutuallyAlgebraicWithBound_of_subsingleton φ⟩

/-- Falsum `⊥` is mutually algebraic with bound `0`. -/
theorem isMutuallyAlgebraicWithBound_bot :
    IsMutuallyAlgebraicWithBound M (⊥ : L[[M]].Formula α) 0 := fun _ _ _ _ ↦ by simp

/-- Falsum `⊥` is mutually algebraic. -/
theorem isMutuallyAlgebraic_bot : IsMutuallyAlgebraic M (⊥ : L[[M]].Formula α) :=
  ⟨0, isMutuallyAlgebraicWithBound_bot⟩

/-- Disjunction of mutually algebraic formulas preserves finite fiber bounds additively. -/
theorem IsMutuallyAlgebraicWithBound.sup {φ ψ : L[[M]].Formula α} {k₁ k₂ : ℕ}
    (hφ : IsMutuallyAlgebraicWithBound M φ k₁) (hψ : IsMutuallyAlgebraicWithBound M ψ k₂) :
    IsMutuallyAlgebraicWithBound M (φ ⊔ ψ) (k₁ + k₂) := by
  intro S hS hSc a₀
  have hsub : {a₁ | (φ ⊔ ψ).Realize (patchTuple S a₀ a₁)} ⊆
      {a₁ | φ.Realize (patchTuple S a₀ a₁)} ∪ {a₁ | ψ.Realize (patchTuple S a₀ a₁)} :=
    fun _ ha₁ ↦ (_root_.FirstOrder.Language.Formula.realize_sup.mp ha₁).imp id id
  refine (Set.encard_mono hsub).trans ((Set.encard_union_le _ _).trans ?_)
  exact_mod_cast add_le_add (hφ S hS hSc a₀) (hψ S hS hSc a₀)

/-- Disjunction of two mutually algebraic formulas is mutually algebraic. -/
theorem IsMutuallyAlgebraic.sup {φ ψ : L[[M]].Formula α}
    (hφ : IsMutuallyAlgebraic M φ) (hψ : IsMutuallyAlgebraic M ψ) :
    IsMutuallyAlgebraic M (φ ⊔ ψ) := let ⟨k₁, h₁⟩ := hφ; let ⟨k₂, h₂⟩ := hψ; ⟨k₁ + k₂, h₁.sup h₂⟩

/-- Conjunction on the left preserves `IsMutuallyAlgebraicWithBound`. -/
theorem IsMutuallyAlgebraicWithBound.inf_left {φ : L[[M]].Formula α} (ψ : L[[M]].Formula α)
    {k : ℕ} (hφ : IsMutuallyAlgebraicWithBound M φ k) :
    IsMutuallyAlgebraicWithBound M (φ ⊓ ψ) k :=
  hφ.of_imp fun _ h ↦ (_root_.FirstOrder.Language.Formula.realize_inf.mp h).1

/-- Conjunction on the right preserves `IsMutuallyAlgebraicWithBound`. -/
theorem IsMutuallyAlgebraicWithBound.inf_right (φ : L[[M]].Formula α) {ψ : L[[M]].Formula α}
    {k : ℕ} (hψ : IsMutuallyAlgebraicWithBound M ψ k) :
    IsMutuallyAlgebraicWithBound M (φ ⊓ ψ) k :=
  hψ.of_imp fun _ h ↦ (_root_.FirstOrder.Language.Formula.realize_inf.mp h).2

/-- Conjunction on the left preserves `IsMutuallyAlgebraic`. -/
theorem IsMutuallyAlgebraic.inf_left {φ : L[[M]].Formula α} (ψ : L[[M]].Formula α)
    (hφ : IsMutuallyAlgebraic M φ) : IsMutuallyAlgebraic M (φ ⊓ ψ) :=
  let ⟨k, hk⟩ := hφ; ⟨k, hk.inf_left ψ⟩

/-- Conjunction on the right preserves `IsMutuallyAlgebraic`. -/
theorem IsMutuallyAlgebraic.inf_right (φ : L[[M]].Formula α) {ψ : L[[M]].Formula α}
    (hψ : IsMutuallyAlgebraic M ψ) : IsMutuallyAlgebraic M (φ ⊓ ψ) :=
  let ⟨k, hk⟩ := hψ; ⟨k, hk.inf_right φ⟩

/-- Finite list disjunction of mutually algebraic formulas is mutually algebraic. -/
theorem isMutuallyAlgebraic_listSup {fs : List (L[[M]].Formula α)}
    (hfs : ∀ φ ∈ fs, IsMutuallyAlgebraic M φ) :
    IsMutuallyAlgebraic M (BoundedFormula.listSup fs : L[[M]].Formula α) := by
  induction fs with
  | nil => exact isMutuallyAlgebraic_bot
  | cons φ fs ih =>
    exact (hfs φ List.mem_cons_self).sup (ih fun ψ h ↦ hfs ψ (List.mem_cons_of_mem φ h))

/-- Relabeling along a surjective variable map preserves `IsMutuallyAlgebraicWithBound`. -/
theorem IsMutuallyAlgebraicWithBound.relabel_of_surjective {φ : L[[M]].Formula α} {k : ℕ}
    {f : α → β} (hf : Function.Surjective f) (hφ : IsMutuallyAlgebraicWithBound M φ k) :
    IsMutuallyAlgebraicWithBound M (φ.relabel f) k := by
  intro S ⟨y₀, hy₀⟩ ⟨y₁, hy₁⟩ a₀; obtain ⟨x₀, rfl⟩ := hf y₀; obtain ⟨x₁, rfl⟩ := hf y₁
  let lift : (↥(Sᶜ : Set β) → M) → (↥((f ⁻¹' S)ᶜ : Set α) → M) := fun a₁ ⟨i, hi⟩ ↦ a₁ ⟨f i, hi⟩
  have hlift : Function.Injective lift := fun _ _ hab ↦ by
    ext ⟨y, hy⟩; obtain ⟨i, rfl⟩ := hf y; exact congrFun hab ⟨i, hy⟩
  rw [← hlift.encard_image]
  refine (Set.encard_mono ?_).trans
    (hφ (f ⁻¹' S) ⟨x₀, hy₀⟩ ⟨x₁, hy₁⟩ fun ⟨i, hi⟩ ↦ a₀ ⟨f i, hi⟩)
  rintro _ ⟨a₁, ha₁, rfl⟩; simp only [Set.mem_ofPred_eq, Formula.realize_relabel] at ha₁ ⊢
  have hEq : (patchTuple S a₀ a₁ ∘ f) =
      patchTuple (f ⁻¹' S) (fun ⟨i, hi⟩ ↦ a₀ ⟨f i, hi⟩) (lift a₁) := by
    ext i; by_cases hi : f i ∈ S <;>
      [simp [patchTuple_of_mem _ _ hi, patchTuple_of_mem _ _ (show i ∈ f ⁻¹' S from hi)];
       simp [patchTuple_of_notMem _ _ hi,
        patchTuple_of_notMem _ _ (show i ∉ f ⁻¹' S from hi), lift] ]
  rwa [← hEq]

/-- Relabeling along a surjective variable map preserves `IsMutuallyAlgebraic`. -/
theorem IsMutuallyAlgebraic.relabel_of_surjective {φ : L[[M]].Formula α}
    {f : α → β} (hf : Function.Surjective f) (hφ : IsMutuallyAlgebraic M φ) :
    IsMutuallyAlgebraic M (φ.relabel f) := let ⟨k, hk⟩ := hφ; ⟨k, hk.relabel_of_surjective hf⟩

/-- Equivalence relabeling preserves `IsMutuallyAlgebraicWithBound`. -/
theorem isMutuallyAlgebraicWithBound_relabel_equiv (e : α ≃ β) (φ : L[[M]].Formula α) (k : ℕ) :
    IsMutuallyAlgebraicWithBound M (φ.relabel e) k ↔ IsMutuallyAlgebraicWithBound M φ k :=
  ⟨fun h ↦ (IsMutuallyAlgebraicWithBound.congr fun _ ↦ by
    simp [Formula.realize_relabel, Function.comp_def]).mpr
      (h.relabel_of_surjective e.symm.surjective), fun h ↦ h.relabel_of_surjective e.surjective⟩

/-- Equivalence relabeling preserves `IsMutuallyAlgebraic`. -/
theorem isMutuallyAlgebraic_relabel_equiv (e : α ≃ β) (φ : L[[M]].Formula α) :
    IsMutuallyAlgebraic M (φ.relabel e) ↔ IsMutuallyAlgebraic M φ :=
  ⟨fun ⟨k, hk⟩ ↦ ⟨k, (isMutuallyAlgebraicWithBound_relabel_equiv e φ k).mp hk⟩,
   fun ⟨k, hk⟩ ↦ ⟨k, (isMutuallyAlgebraicWithBound_relabel_equiv e φ k).mpr hk⟩⟩

/-- If `ψ : L[[M]].Formula α` implies `φ(·, c)` for fixed `c : β → M` and `φ` is mutually algebraic
with bound `k`, then `ψ` is mutually algebraic with bound `k`. -/
theorem IsMutuallyAlgebraicWithBound.of_realize_sum_const {φ : L[[M]].Formula (α ⊕ β)}
    {ψ : L[[M]].Formula α} {k : ℕ} (c : β → M)
    (himp : ∀ a : α → M, ψ.Realize a → φ.Realize (Sum.elim a c))
    (hφ : IsMutuallyAlgebraicWithBound M φ k) : IsMutuallyAlgebraicWithBound M ψ k := by
  intro S ⟨x₀, hx₀⟩ ⟨x₁, hx₁⟩ a₀
  let S' : Set (α ⊕ β) := Sum.inl '' S ∪ Set.range Sum.inr
  let a₀' : ↥S' → M := fun ⟨u, hu⟩ ↦ match u with
    | Sum.inl i => a₀ ⟨i, by rcases hu with ⟨_, hi', h⟩ | ⟨_, h⟩ <;> cases h; exact hi'⟩
    | Sum.inr b => c b
  let lift : (↥(Sᶜ : Set α) → M) → (↥(S'ᶜ : Set (α ⊕ β)) → M) := fun a₁ ⟨u, hu⟩ ↦ match u with
    | Sum.inl i => a₁ ⟨i, fun hi ↦ hu (Or.inl ⟨i, hi, rfl⟩)⟩
    | Sum.inr b => False.elim (hu (Or.inr ⟨b, rfl⟩))
  have hlift : Function.Injective lift := fun _ _ hab ↦ by
    ext ⟨i, hi⟩
    exact congrFun hab ⟨Sum.inl i, fun h ↦ by rcases h with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp_all⟩
  rw [← hlift.encard_image]
  refine (Set.encard_mono ?_).trans (hφ S' ⟨Sum.inl x₀, Or.inl ⟨x₀, hx₀, rfl⟩⟩
    ⟨Sum.inl x₁, fun h ↦ by rcases h with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp_all⟩ a₀')
  rintro _ ⟨a₁, ha₁, rfl⟩
  have hEq : Sum.elim (patchTuple S a₀ a₁) c = patchTuple S' a₀' (lift a₁) := by
    ext u; rcases u with i | b
    · by_cases hi : i ∈ S <;>
        [simp [patchTuple_of_mem _ _ hi, patchTuple_of_mem _ _ (show Sum.inl i ∈ S' from
          Or.inl ⟨i, hi, rfl⟩), a₀'];
         simp [patchTuple_of_notMem _ _ hi, patchTuple_of_notMem _ _ (show Sum.inl i ∉ S' from
          fun h ↦ by rcases h with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp_all), lift] ]
    · simp [patchTuple_of_mem _ _ (show Sum.inr b ∈ S' from Or.inr ⟨b, rfl⟩), a₀']
  simpa [hEq] using himp (patchTuple S a₀ a₁) ha₁

/-- Substituting constants from `M` for `β`-variables preserves `IsMutuallyAlgebraicWithBound`. -/
theorem IsMutuallyAlgebraicWithBound.subst_sum_const {φ : L[[M]].Formula (α ⊕ β)} {k : ℕ}
    (c : β → M) (hφ : IsMutuallyAlgebraicWithBound M φ k) :
    IsMutuallyAlgebraicWithBound M
      (φ.subst (Sum.elim Term.var fun b ↦ (L.con (c b)).term) : L[[M]].Formula α) k :=
  hφ.of_realize_sum_const c fun a ha ↦ by
    rw [Formula.Realize, BoundedFormula.realize_subst] at ha
    have hEq : (fun u ↦ Term.realize a (Sum.elim Term.var (fun b ↦ (L.con (c b)).term) u)) =
        Sum.elim a c := by ext u; rcases u with i | b <;> [simp; (simp [Constants.term]; rfl)]
    change φ.Realize (Sum.elim a c); rwa [← hEq]

/-- Substituting constants from `M` for `β`-variables preserves `IsMutuallyAlgebraic`. -/
theorem IsMutuallyAlgebraic.subst_sum_const {φ : L[[M]].Formula (α ⊕ β)}
    (c : β → M) (hφ : IsMutuallyAlgebraic M φ) :
    IsMutuallyAlgebraic M
      (φ.subst (Sum.elim Term.var fun b ↦ (L.con (c b)).term) : L[[M]].Formula α) :=
  let ⟨k, hk⟩ := hφ; ⟨k, hk.subst_sum_const c⟩

/-- Existential projection preserves `IsMutuallyAlgebraicWithBound` with the same bound. -/
theorem IsMutuallyAlgebraicWithBound.of_realize_exists {φ : L[[M]].Formula (α ⊕ β)}
    {ψ : L[[M]].Formula α} {k : ℕ}
    (himp : ∀ a : α → M, ψ.Realize a → ∃ b : β → M, φ.Realize (Sum.elim a b))
    (hφ : IsMutuallyAlgebraicWithBound M φ k) : IsMutuallyAlgebraicWithBound M ψ k := by
  intro S ⟨x₀, hx₀⟩ ⟨x₁, hx₁⟩ a₀
  let S' : Set (α ⊕ β) := Sum.inl '' S
  let a₀' : ↥S' → M := fun ⟨u, hu⟩ ↦ match u with
    | Sum.inl i => a₀ ⟨i, by rcases hu with ⟨_, hi', h⟩; cases h; exact hi'⟩
    | Sum.inr _ => False.elim (by rcases hu with ⟨_, _, h⟩; cases h)
  let proj : (↥(S'ᶜ : Set (α ⊕ β)) → M) → (↥(Sᶜ : Set α) → M) :=
    fun a₁' ⟨i, hi⟩ ↦ a₁' ⟨Sum.inl i, fun ⟨_, hi', h⟩ ↦ by cases h; exact hi hi'⟩
  refine (Set.encard_mono ?_).trans ((Set.encard_image_le proj _).trans
    (hφ S' ⟨Sum.inl x₀, ⟨x₀, hx₀, rfl⟩⟩
      ⟨Sum.inl x₁, fun ⟨_, _, h⟩ ↦ by cases h; contradiction⟩ a₀'))
  intro a₁ ha₁; obtain ⟨b, hb⟩ := himp (patchTuple S a₀ a₁) ha₁
  let a₁' : ↥(S'ᶜ : Set (α ⊕ β)) → M := fun ⟨u, hu⟩ ↦ match u with
    | Sum.inl i => a₁ ⟨i, fun hi ↦ hu ⟨i, hi, rfl⟩⟩
    | Sum.inr j => b j
  refine ⟨a₁', ?_, by ext ⟨i, hi⟩; rfl⟩
  have hEq : Sum.elim (patchTuple S a₀ a₁) b = patchTuple S' a₀' a₁' := by
    ext u; rcases u with i | j
    · by_cases hi : i ∈ S <;>
        [simp [patchTuple_of_mem _ _ hi, patchTuple_of_mem _ _ (show Sum.inl i ∈ S' from
          ⟨i, hi, rfl⟩), a₀'];
         simp [patchTuple_of_notMem _ _ hi, patchTuple_of_notMem _ _ (show Sum.inl i ∉ S' from
          fun ⟨_, hi', h⟩ ↦ by cases h; exact hi hi'), a₁'] ]
    · simp [patchTuple_of_notMem _ _ (show Sum.inr j ∉ S' from fun ⟨_, _, h⟩ ↦ by cases h), a₁']
  change φ.Realize (patchTuple S' a₀' a₁'); rwa [← hEq]

/-- Existential closure `BoundedFormula.exs` preserves `IsMutuallyAlgebraicWithBound`. -/
theorem IsMutuallyAlgebraicWithBound.exs {m : ℕ} {θ : L[[M]].BoundedFormula α m} {k : ℕ}
    (hθ : IsMutuallyAlgebraicWithBound M θ.toFormula k) :
    IsMutuallyAlgebraicWithBound M (θ.exs : L[[M]].Formula α) k :=
  hθ.of_realize_exists fun a ha ↦ by
    rw [BoundedFormula.realize_exs] at ha; obtain ⟨b, hb⟩ := ha
    exact ⟨b, by simpa [BoundedFormula.realize_toFormula] using hb⟩

/-- Existential closure `BoundedFormula.exs` preserves mutual algebraicity. -/
theorem IsMutuallyAlgebraic.exs {m : ℕ} {θ : L[[M]].BoundedFormula α m}
    (hθ : IsMutuallyAlgebraic M θ.toFormula) :
    IsMutuallyAlgebraic M (θ.exs : L[[M]].Formula α) := let ⟨k, hk⟩ := hθ; ⟨k, hk.exs⟩

/-- Indexed existential quantification `Formula.iExs` preserves `IsMutuallyAlgebraicWithBound`. -/
theorem IsMutuallyAlgebraicWithBound.iExs [Finite β] {φ : L[[M]].Formula (α ⊕ β)} {k : ℕ}
    (hφ : IsMutuallyAlgebraicWithBound M φ k) :
    IsMutuallyAlgebraicWithBound M (φ.iExs β : L[[M]].Formula α) k :=
  hφ.of_realize_exists fun _ ha ↦ Formula.realize_iExs.mp ha

/-- Indexed existential quantification `Formula.iExs` preserves `IsMutuallyAlgebraic`. -/
theorem IsMutuallyAlgebraic.iExs [Finite β] {φ : L[[M]].Formula (α ⊕ β)}
    (hφ : IsMutuallyAlgebraic M φ) :
    IsMutuallyAlgebraic M (φ.iExs β : L[[M]].Formula α) := let ⟨k, hk⟩ := hφ; ⟨k, hk.iExs⟩

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨_|_|_, h⟩ <;> [exact Or.inl (Fin.ext rfl); exact Or.inr (Fin.ext rfl); omega]

/-- Any formula on `Fin 2` in which each variable functionally determines the other is mutually
algebraic with bound `1`. -/
theorem fin2_unique_isMutuallyAlgebraicWithBound {φ : L[[M]].Formula (Fin 2)} (f g : M → M)
    (hf : ∀ a : Fin 2 → M, φ.Realize a → a 1 = f (a 0))
    (hg : ∀ a : Fin 2 → M, φ.Realize a → a 0 = g (a 1)) :
    IsMutuallyAlgebraicWithBound M φ 1 := by
  intro S ⟨i₀, hi₀⟩ ⟨_, _⟩ a₀
  let target : M := if i₀ = 0 then f (a₀ ⟨i₀, hi₀⟩) else g (a₀ ⟨i₀, hi₀⟩)
  have hsub : {a₁ : ↥(Sᶜ : Set (Fin 2)) → M | φ.Realize (patchTuple S a₀ a₁)} ⊆
      {fun _ ↦ target} := fun a₁ ha₁ ↦ by
    ext ⟨j, hj⟩; rcases fin2_cases i₀ with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
    · exact False.elim (hj hi₀)
    · simpa [target, patchTuple_of_mem _ _ hi₀, patchTuple_of_notMem _ _ hj] using hf _ ha₁
    · simpa [target, patchTuple_of_mem _ _ hi₀, patchTuple_of_notMem _ _ hj] using hg _ ha₁
    · exact False.elim (hj hi₀)
  exact (Set.encard_mono hsub).trans (by rw [Set.encard_singleton]; rfl)

/-- Variable equality `var 0 =' var 1` on `Fin 2` is mutually algebraic with bound `1`. -/
theorem eq_fin2_isMutuallyAlgebraicWithBound :
    IsMutuallyAlgebraicWithBound M
      ((Term.var (0 : Fin 2) : L[[M]].Term (Fin 2)).equal (Term.var 1)) 1 :=
  fin2_unique_isMutuallyAlgebraicWithBound id id
    (fun _ ha ↦ by simpa [Formula.Realize, Term.equal] using ha.symm)
    (fun _ ha ↦ by simpa [Formula.Realize, Term.equal] using ha)
end ClosureProperties

/-! ### 2. Boolean Combinations and Mutually Algebraic Structures -/

section BooleanCombinations

variable {L : Language.{u, v}}

/-- Relabeling a formula by `_root_.id` yields the same formula. -/
lemma relabel_id {α : Type u'} (φ : L.Formula α) : φ.relabel _root_.id = φ := by
  change BoundedFormula.relabel (Sum.inl : α → α ⊕ Fin 0) φ = φ
  rw [BoundedFormula.relabel_sumInl]; simp

private lemma boundedFormula_relabel_sumInl_comp {α : Type u'} {β : Type u''} {γ : Type*}
    (f : α → β) (g : β → γ) {k : ℕ} (φ : L.BoundedFormula α k) :
    (φ.relabel (Sum.inl ∘ f : α → β ⊕ Fin 0)).relabel (Sum.inl ∘ g : β → γ ⊕ Fin 0) =
      (φ.relabel (Sum.inl ∘ (g ∘ f) : α → γ ⊕ Fin 0)).castLE (by omega) := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [BoundedFormula.relabel, BoundedFormula.mapTermRel, BoundedFormula.castLE,
      Term.relabel_relabel]
    congr 1 <;> congr 1 <;> ext x <;> rcases x with a | i <;>
      simp [BoundedFormula.relabelAux, Fin.ext_iff]
  | rel R ts =>
    simp only [BoundedFormula.relabel, BoundedFormula.mapTermRel, BoundedFormula.castLE]
    congr 1; funext i; simp only [Function.comp_apply, Term.relabel_relabel]
    congr 1; ext x; rcases x with a | j <;> simp [BoundedFormula.relabelAux, Fin.ext_iff]
  | imp _ _ ih₁ ih₂ => simp only [BoundedFormula.relabel_imp, ih₁, ih₂]; rfl
  | all _ ih => simp only [BoundedFormula.relabel_all, ih]; rfl

/-- Composition law for `Formula.relabel`. -/
lemma relabel_relabel {α : Type u'} {β : Type u''} {γ : Type*}
    (f : α → β) (g : β → γ) (φ : L.Formula α) :
    (φ.relabel f).relabel g = φ.relabel (g ∘ f) := by
  change BoundedFormula.relabel (Sum.inl ∘ g : β → γ ⊕ Fin 0)
    (BoundedFormula.relabel (Sum.inl ∘ f : α → β ⊕ Fin 0) φ) =
    BoundedFormula.relabel (Sum.inl ∘ (g ∘ f) : α → γ ⊕ Fin 0) φ
  rw [boundedFormula_relabel_sumInl_comp]; simp

private inductive GenBool {L' : Language.{u, v}} {α : Type u'} (Atom : L'.Formula α → Prop) :
    L'.Formula α → Prop
  | of_atom {φ : L'.Formula α} (h : Atom φ) : GenBool Atom φ
  | bot : GenBool Atom ⊥
  | imp {φ₁ φ₂ : L'.Formula α} : GenBool Atom φ₁ → GenBool Atom φ₂ → GenBool Atom (φ₁.imp φ₂)

private theorem genBool_exists_dnf {L' : Language.{u, v}} {M' : Type w} [L'.Structure M']
    {α : Type u'} {Atom : L'.Formula α → Prop} {φ : L'.Formula α} (hφ : GenBool Atom φ) :
    ∃ clauses : List (List (L'.Formula α)),
      (∀ a : α → M', φ.Realize a ↔
        Formula.Realize (BoundedFormula.listSup (clauses.map BoundedFormula.listInf)) a) ∧
      (∀ cl ∈ clauses, ∀ lit ∈ cl, ∃ ψ : L'.Formula α, Atom ψ ∧ (lit = ψ ∨ lit = ∼ψ)) := by
  have hboth : ∃ pos neg : List (List (L'.Formula α)),
      (∀ a : α → M', φ.Realize a ↔
        Formula.Realize (BoundedFormula.listSup (pos.map BoundedFormula.listInf)) a) ∧
      (∀ a : α → M', Formula.Realize (∼φ) a ↔
        Formula.Realize (BoundedFormula.listSup (neg.map BoundedFormula.listInf)) a) ∧
      (∀ cl ∈ pos, ∀ lit ∈ cl, ∃ ψ, Atom ψ ∧ (lit = ψ ∨ lit = ∼ψ)) ∧
      (∀ cl ∈ neg, ∀ lit ∈ cl, ∃ ψ, Atom ψ ∧ (lit = ψ ∨ lit = ∼ψ)) := by
    induction hφ with
    | of_atom hψ =>
      rename_i ψ
      refine ⟨[([ψ])], [([∼ψ])], fun _ ↦ by simp [Formula.Realize],
        fun _ ↦ by simp [Formula.Realize], ?_, ?_⟩
      · intro cl hc lit hl; rw [List.mem_singleton] at hc; rw [hc, List.mem_singleton] at hl
        exact ⟨ψ, hψ, Or.inl hl⟩
      · intro cl hc lit hl; rw [List.mem_singleton] at hc; rw [hc, List.mem_singleton] at hl
        exact ⟨ψ, hψ, Or.inr hl⟩
    | bot =>
      refine ⟨[], [([])], fun _ ↦ by simp [Formula.Realize], fun _ ↦ by simp [Formula.Realize],
        fun _ h ↦ by simp at h, fun cl hc _ hl ↦ by
          rw [List.mem_singleton] at hc; subst hc; simp at hl⟩
    | @imp φ₁ φ₂ _ _ ih₁ ih₂ =>
      obtain ⟨p₁, n₁, hp₁, hn₁, hpg₁, hng₁⟩ := ih₁
      obtain ⟨p₂, n₂, hp₂, hn₂, hpg₂, hng₂⟩ := ih₂
      refine ⟨n₁.append p₂, p₁.flatMap fun c₁ ↦ n₂.map fun c₂ ↦ c₁ ++ c₂, ?_, ?_, ?_, ?_⟩
      · intro a
        simp only [Formula.Realize, BoundedFormula.realize_not, BoundedFormula.realize_imp,
          BoundedFormula.realize_listSup, List.mem_map, exists_exists_and_eq_and] at hn₁ hp₂ ⊢
        simp only [List.append_eq, List.mem_append]; rw [imp_iff_not_or, hn₁ a, hp₂ a]
        exact ⟨fun h ↦ h.elim (fun ⟨c, hc, hs⟩ ↦ ⟨c, Or.inl hc, hs⟩)
            (fun ⟨c, hc, hs⟩ ↦ ⟨c, Or.inr hc, hs⟩),
          fun ⟨c, hc, hs⟩ ↦ hc.elim (fun h ↦ Or.inl ⟨c, h, hs⟩) (fun h ↦ Or.inr ⟨c, h, hs⟩)⟩
      · intro a
        simp only [Formula.Realize, BoundedFormula.realize_not, BoundedFormula.realize_imp,
          not_imp, BoundedFormula.realize_listSup, List.mem_map, exists_exists_and_eq_and]
          at hp₁ hn₂ ⊢
        rw [hp₁ a, hn₂ a]
        simp only [List.mem_flatMap, List.mem_map, BoundedFormula.realize_listInf]
        exact ⟨fun ⟨⟨c₁, hc₁, hs₁⟩, ⟨c₂, hc₂, hs₂⟩⟩ ↦ ⟨c₁ ++ c₂, ⟨c₁, hc₁, c₂, hc₂, rfl⟩,
            fun l hl ↦ (List.mem_append.mp hl).elim (hs₁ l) (hs₂ l)⟩,
          fun ⟨_, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, hs⟩ ↦
            ⟨⟨c₁, hc₁, fun l hl ↦ hs l (List.mem_append_left _ hl)⟩,
              ⟨c₂, hc₂, fun l hl ↦ hs l (List.mem_append_right _ hl)⟩⟩⟩
      · exact fun cl hc lit hl ↦
          (List.mem_append.mp hc).elim (fun h ↦ hng₁ cl h lit hl) (fun h ↦ hpg₂ cl h lit hl)
      · intro cl hc lit hl; simp only [List.mem_flatMap, List.mem_map] at hc
        rcases hc with ⟨c₁, hc₁, c₂, hc₂, rfl⟩
        exact (List.mem_append.mp hl).elim (hpg₁ c₁ hc₁ lit) (hng₂ c₂ hc₂ lit)
  obtain ⟨pos, _, hpos, _, hlit, _⟩ := hboth; exact ⟨pos, hpos, hlit⟩

/-- `IsBooleanCombinationOfMutuallyAlgebraic M φ` holds when `φ : L[[M]].Formula (Fin n)` lies in
the Boolean closure of relabelings `ψ.relabel ι` (`ι : Fin m ↪ Fin n`) of mutually algebraic
formulas `ψ : L[[M]].Formula (Fin m)`. -/
inductive IsBooleanCombinationOfMutuallyAlgebraic (M : Type w) [L.Structure M] :
    ∀ {n : ℕ}, L[[M]].Formula (Fin n) → Prop
  /-- A relabeling of a mutually algebraic formula along an embedding `ι : Fin m ↪ Fin n`. -/
  | of_relabel {n m : ℕ} {ψ : L[[M]].Formula (Fin m)} (hψ : IsMutuallyAlgebraic M ψ)
      (ι : Fin m ↪ Fin n) : IsBooleanCombinationOfMutuallyAlgebraic M (ψ.relabel ι)
  /-- Falsum `⊥` is a Boolean combination of mutually algebraic formulas. -/
  | bot {n : ℕ} : IsBooleanCombinationOfMutuallyAlgebraic M (⊥ : L[[M]].Formula (Fin n))
  /-- Implication preserves Boolean combinations of mutually algebraic formulas. -/
  | imp {n : ℕ} {φ₁ φ₂ : L[[M]].Formula (Fin n)} :
      IsBooleanCombinationOfMutuallyAlgebraic M φ₁ →
      IsBooleanCombinationOfMutuallyAlgebraic M φ₂ →
      IsBooleanCombinationOfMutuallyAlgebraic M (φ₁.imp φ₂)

namespace IsBooleanCombinationOfMutuallyAlgebraic

variable {M : Type w} [L.Structure M] {n : ℕ}

/-- Negation preserves `IsBooleanCombinationOfMutuallyAlgebraic`. -/
lemma not {φ : L[[M]].Formula (Fin n)} (h : IsBooleanCombinationOfMutuallyAlgebraic M φ) :
    IsBooleanCombinationOfMutuallyAlgebraic M (∼φ) := h.imp bot

/-- Verum `⊤` belongs to `IsBooleanCombinationOfMutuallyAlgebraic`. -/
lemma top : IsBooleanCombinationOfMutuallyAlgebraic M (⊤ : L[[M]].Formula (Fin n)) := bot.not

/-- Disjunction preserves `IsBooleanCombinationOfMutuallyAlgebraic`. -/
lemma sup {φ₁ φ₂ : L[[M]].Formula (Fin n)} (h₁ : IsBooleanCombinationOfMutuallyAlgebraic M φ₁)
    (h₂ : IsBooleanCombinationOfMutuallyAlgebraic M φ₂) :
    IsBooleanCombinationOfMutuallyAlgebraic M (φ₁ ⊔ φ₂) := h₁.not.imp h₂

/-- Conjunction preserves `IsBooleanCombinationOfMutuallyAlgebraic`. -/
lemma inf {φ₁ φ₂ : L[[M]].Formula (Fin n)} (h₁ : IsBooleanCombinationOfMutuallyAlgebraic M φ₁)
    (h₂ : IsBooleanCombinationOfMutuallyAlgebraic M φ₂) :
    IsBooleanCombinationOfMutuallyAlgebraic M (φ₁ ⊓ φ₂) := (h₁.imp h₂.not).not

/-- Equivalence `iff` preserves `IsBooleanCombinationOfMutuallyAlgebraic`. -/
lemma iff {φ₁ φ₂ : L[[M]].Formula (Fin n)} (h₁ : IsBooleanCombinationOfMutuallyAlgebraic M φ₁)
    (h₂ : IsBooleanCombinationOfMutuallyAlgebraic M φ₂) :
    IsBooleanCombinationOfMutuallyAlgebraic M (φ₁.iff φ₂) := (h₁.imp h₂).inf (h₂.imp h₁)

/-- Finite list conjunction preserves `IsBooleanCombinationOfMutuallyAlgebraic`. -/
lemma listInf {fs : List (L[[M]].Formula (Fin n))}
    (hfs : ∀ φ ∈ fs, IsBooleanCombinationOfMutuallyAlgebraic M φ) :
    IsBooleanCombinationOfMutuallyAlgebraic M (BoundedFormula.listInf fs) := by
  induction fs with
  | nil => exact top
  | cons φ fs ih =>
    exact (hfs φ List.mem_cons_self).inf (ih fun ψ h ↦ hfs ψ (List.mem_cons_of_mem φ h))

/-- Finite list disjunction preserves `IsBooleanCombinationOfMutuallyAlgebraic`. -/
lemma listSup {fs : List (L[[M]].Formula (Fin n))}
    (hfs : ∀ φ ∈ fs, IsBooleanCombinationOfMutuallyAlgebraic M φ) :
    IsBooleanCombinationOfMutuallyAlgebraic M (BoundedFormula.listSup fs) := by
  induction fs with
  | nil => exact bot
  | cons φ fs ih =>
    exact (hfs φ List.mem_cons_self).sup (ih fun ψ h ↦ hfs ψ (List.mem_cons_of_mem φ h))

/-- Every mutually algebraic formula on `Fin n` is a Boolean combination of mutually algebraic
formulas. -/
lemma of_isMutuallyAlgebraic {φ : L[[M]].Formula (Fin n)} (hφ : IsMutuallyAlgebraic M φ) :
    IsBooleanCombinationOfMutuallyAlgebraic M φ := by
  simpa only [Function.Embedding.coe_refl, relabel_id] using
    of_relabel hφ (Function.Embedding.refl (Fin n))

/-- Arbitrary variable relabeling `f : Fin n → Fin k` preserves
`IsBooleanCombinationOfMutuallyAlgebraic` by factoring `f` through its image. -/
lemma relabel {k : ℕ} (f : Fin n → Fin k) {φ : L[[M]].Formula (Fin n)}
    (hφ : IsBooleanCombinationOfMutuallyAlgebraic M φ) :
    IsBooleanCombinationOfMutuallyAlgebraic M (φ.relabel f) := by
  induction hφ with
  | @of_relabel m ψ hψ ι =>
    classical
    let s : Finset (Fin k) := Finset.univ.image (f ∘ ι)
    let e : ↥s ≃ Fin s.card := s.equivFin
    let ι' : Fin s.card ↪ Fin k :=
      ⟨fun j ↦ (e.symm j).val, fun _ _ h ↦ e.symm.injective (Subtype.ext h)⟩
    let g : Fin m → Fin s.card :=
      fun i ↦ e ⟨f (ι i), Finset.mem_image_of_mem (f ∘ ι) (Finset.mem_univ i)⟩
    have hg_surj : Function.Surjective g := fun j ↦ by
      have hj := (e.symm j).property; rw [Finset.mem_image] at hj; obtain ⟨i, _, hi⟩ := hj
      refine ⟨i, e.symm.injective (Subtype.ext ?_)⟩; dsimp [g]; simpa using hi
    have hcomp : f ∘ ι = ι' ∘ g := by
      funext i; dsimp only [Function.comp_apply, g]
      change f (ι i) = (e.symm (e ⟨f (ι i), _⟩)).val; simp
    have hrel : (ψ.relabel ι).relabel f = (ψ.relabel g).relabel ι' := by
      rw [relabel_relabel, relabel_relabel, hcomp]
    rw [hrel]; exact of_relabel (hψ.relabel_of_surjective hg_surj) ι'
  | bot => exact bot
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

end IsBooleanCombinationOfMutuallyAlgebraic

/-- Disjunctive normal form for Boolean combinations of mutually algebraic formulas. -/
theorem IsBooleanCombinationOfMutuallyAlgebraic.exists_dnf {M : Type w} [L.Structure M] {n : ℕ}
    {φ : L[[M]].Formula (Fin n)} (hφ : IsBooleanCombinationOfMutuallyAlgebraic M φ) :
    ∃ clauses : List (List (L[[M]].Formula (Fin n))),
      (∀ a : Fin n → M, φ.Realize a ↔
        Formula.Realize (BoundedFormula.listSup (clauses.map BoundedFormula.listInf)) a) ∧
      (∀ cl ∈ clauses, ∀ lit ∈ cl,
        ∃ (m : ℕ) (ψ : L[[M]].Formula (Fin m)) (ι : Fin m ↪ Fin n),
          IsMutuallyAlgebraic M ψ ∧ (lit = ψ.relabel ι ∨ lit = ∼(ψ.relabel ι))) := by
  have hg : GenBool (fun χ ↦ ∃ (m : ℕ) (ψ : L[[M]].Formula (Fin m)) (ι : Fin m ↪ Fin n),
      IsMutuallyAlgebraic M ψ ∧ χ = ψ.relabel ι) φ := by
    induction hφ with
    | @of_relabel m ψ hψ ι => exact GenBool.of_atom ⟨m, ψ, ι, hψ, rfl⟩
    | bot => exact GenBool.bot
    | imp _ _ ih₁ ih₂ => exact GenBool.imp ih₁ ih₂
  obtain ⟨cls, hcls, hlit⟩ := genBool_exists_dnf (M' := M) hg
  refine ⟨cls, hcls, fun cl hcl lit hl ↦ ?_⟩
  obtain ⟨χ, ⟨m, ψ, ι, hψ, rfl⟩, rfl | rfl⟩ := hlit cl hcl lit hl <;>
    [exact ⟨m, ψ, ι, hψ, Or.inl rfl⟩; exact ⟨m, ψ, ι, hψ, Or.inr rfl⟩]

end BooleanCombinations

end Formula

namespace Structure

variable {L : Language.{u, v}}

/-- An `L`-structure `M` is *mutually algebraic* if for every `n : ℕ`, every formula
`φ : L[[M]].Formula (Fin n)` is equivalent in `M` to a Boolean combination of mutually algebraic
formulas in `L[[M]]`. -/
@[expose] def IsMutuallyAlgebraic (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∀ (n : ℕ) (φ : L[[M]].Formula (Fin n)),
    ∃ ψ : L[[M]].Formula (Fin n),
      (∀ a : Fin n → M, φ.Realize a ↔ ψ.Realize a) ∧
        Formula.IsBooleanCombinationOfMutuallyAlgebraic M ψ

/-- Definitional unfolding of `Structure.IsMutuallyAlgebraic`. -/
lemma isMutuallyAlgebraic_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    IsMutuallyAlgebraic L M =
      (∀ (n : ℕ) (φ : L[[M]].Formula (Fin n)),
        ∃ ψ : L[[M]].Formula (Fin n),
          (∀ a : Fin n → M, φ.Realize a ↔ ψ.Realize a) ∧
            Formula.IsBooleanCombinationOfMutuallyAlgebraic M ψ) := rfl

/-- Characterization of `Structure.IsMutuallyAlgebraic`. -/
@[grind =] lemma isMutuallyAlgebraic_iff (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    IsMutuallyAlgebraic L M ↔
      ∀ (n : ℕ) (φ : L[[M]].Formula (Fin n)),
        ∃ ψ : L[[M]].Formula (Fin n),
          (∀ a : Fin n → M, φ.Realize a ↔ ψ.Realize a) ∧
            Formula.IsBooleanCombinationOfMutuallyAlgebraic M ψ := Iff.rfl

end Structure

/-! ### 3. Quantifier-Free Reduction Helper and Benchmark Structures -/

section QFDNFHelper

variable {L : Language.{u, v}}

private def dropFin0 {α : Type u'} (t : L.Term (α ⊕ Fin 0)) : L.Term α :=
  t.relabel (Sum.elim _root_.id Fin.elim0)

@[simp] private lemma realize_dropFin0 {M : Type w} [L.Structure M] {α : Type u'}
    (t : L.Term (α ⊕ Fin 0)) (a : α → M) :
    (dropFin0 t).realize a = t.realize (Sum.elim a default) := by
  simp only [dropFin0, Term.realize_relabel]
  congr 1; ext x; rcases x with i | j <;> [rfl; exact j.elim0]

private lemma isQF_formula_relabel {α : Type u'} {β : Type u''} (f : α → β) {φ : L.Formula α}
    (hφ : φ.IsQF) : (φ.relabel f).IsQF := by
  induction hφ with
  | falsum => exact BoundedFormula.IsQF.falsum
  | of_isAtomic h => cases h <;>
      [exact (BoundedFormula.IsAtomic.equal _ _).isQF;
       exact (BoundedFormula.IsAtomic.rel _ _).isQF]
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

private lemma realize_listInf_cons {M : Type w} [L.Structure M] {α : Type u'}
    (lit : L.Formula α) (rest : List (L.Formula α)) (a : α → M) :
    Formula.Realize (BoundedFormula.listInf (lit :: rest)) a ↔
      lit.Realize a ∧ Formula.Realize (BoundedFormula.listInf rest) a := by
  simp [Formula.Realize, BoundedFormula.realize_listInf]

private lemma realize_inf_formula {M : Type w} [L.Structure M] {α : Type u'}
    (φ₁ φ₂ : L.Formula α) (a : α → M) :
    Formula.Realize (φ₁ ⊓ φ₂) a ↔ φ₁.Realize a ∧ φ₂.Realize a := BoundedFormula.realize_inf

private lemma realize_not_formula {M : Type w} [L.Structure M] {α : Type u'}
    (φ : L.Formula α) (a : α → M) :
    Formula.Realize (∼φ) a ↔ ¬ φ.Realize a := BoundedFormula.realize_not

private lemma realize_equal_formula {M : Type w} [L.Structure M] {α : Type u'}
    (t₁ t₂ : L.Term α) (a : α → M) :
    Formula.Realize (t₁.equal t₂) a ↔ t₁.realize a = t₂.realize a := by
  simp [Formula.Realize, Term.equal]

/-- Every quantifier-free formula `φ : L.Formula α` is equivalent in every structure `M` to a DNF
of atomic and negated atomic formulas. -/
theorem exists_dnf_of_isQF {M : Type w} [L.Structure M] {α : Type u'} {φ : L.Formula α}
    (hφ : φ.IsQF) :
    ∃ clauses : List (List (L.Formula α)),
      (∀ a : α → M, φ.Realize a ↔
        Formula.Realize (BoundedFormula.listSup (clauses.map BoundedFormula.listInf)) a) ∧
      (∀ cl ∈ clauses, ∀ lit ∈ cl,
        ∃ ψ : L.Formula α, ψ.IsAtomic ∧ (lit = ψ ∨ lit = ∼ψ)) :=
  Formula.genBool_exists_dnf (M' := M) (by
    induction hφ with
    | falsum => exact Formula.GenBool.bot
    | of_isAtomic h => exact Formula.GenBool.of_atom h
    | imp _ _ ih₁ ih₂ => exact Formula.GenBool.imp ih₁ ih₂)

private lemma split_literal_conj {M : Type w} [L.Structure M] {m : ℕ} {E U : Type*}
    {eval : E → (Fin m → M) → M → Prop} {upred : U → M → Prop}
    (lits : List (L.Formula (Fin m ⊕ Fin 1)))
    (hlits : ∀ lit ∈ lits, ∃ ψ : L.Formula (Fin m ⊕ Fin 1), ψ.IsAtomic ∧ (lit = ψ ∨ lit = ∼ψ))
    (hatom : ∀ ψ₀ : L.Formula (Fin m ⊕ Fin 1), ψ₀.IsAtomic →
      (∃ f : L.Formula (Fin m), f.IsQF ∧
        ∀ (a : Fin m → M) (y : M), ψ₀.Realize (Sum.elim a fun _ ↦ y) ↔ f.Realize a) ∨
      (∃ e : E, ∀ (a : Fin m → M) (y : M), ψ₀.Realize (Sum.elim a fun _ ↦ y) ↔ eval e a y) ∨
      (∃ u : U, ∀ (a : Fin m → M) (y : M), ψ₀.Realize (Sum.elim a fun _ ↦ y) ↔ upred u y)) :
    ∃ (allFree : L.Formula (Fin m)) (allEqs allNeqs : List E)
      (allPosU allNegU : List U), allFree.IsQF ∧
      ∀ (a : Fin m → M) (y : M),
        Formula.Realize (BoundedFormula.listInf lits) (Sum.elim a fun _ ↦ y) ↔
          allFree.Realize a ∧ (∀ e ∈ allEqs, eval e a y) ∧ (∀ e ∈ allNeqs, ¬ eval e a y) ∧
            (∀ u ∈ allPosU, upred u y) ∧ (∀ u ∈ allNegU, ¬ upred u y) := by
  induction lits with
  | nil =>
    exact ⟨⊤, [], [], [], [], BoundedFormula.IsQF.top, fun _ _ ↦ by simp [Formula.Realize]⟩
  | cons lit rest ih =>
    obtain ⟨fR, eR, nR, pR, qR, hfqf, hR⟩ := ih fun l hl ↦ hlits l (List.mem_cons_of_mem _ hl)
    rcases hlits lit List.mem_cons_self with ⟨ψ, hψ, hlit | hlit⟩ <;>
      rcases hatom ψ hψ with ⟨f, hqf, hf⟩ | ⟨e, he⟩ | ⟨u, hu⟩
    · exact ⟨f ⊓ fR, eR, nR, pR, qR, hqf.inf hfqf, fun a y ↦ by
        rw [realize_listInf_cons, hlit, realize_inf_formula, hf a y, hR a y]; tauto⟩
    · exact ⟨fR, e :: eR, nR, pR, qR, hfqf, fun a y ↦ by
        rw [realize_listInf_cons, hlit, he a y, hR a y]; simp [List.mem_cons]; tauto⟩
    · exact ⟨fR, eR, nR, u :: pR, qR, hfqf, fun a y ↦ by
        rw [realize_listInf_cons, hlit, hu a y, hR a y]; simp [List.mem_cons]; tauto⟩
    · exact ⟨(∼f) ⊓ fR, eR, nR, pR, qR, hqf.not.inf hfqf, fun a y ↦ by
        rw [realize_listInf_cons, hlit, realize_not_formula, realize_inf_formula,
          realize_not_formula, hf a y, hR a y]; tauto⟩
    · exact ⟨fR, eR, e :: nR, pR, qR, hfqf, fun a y ↦ by
        rw [realize_listInf_cons, hlit, realize_not_formula, he a y, hR a y]
        simp [List.mem_cons]; tauto⟩
    · exact ⟨fR, eR, nR, pR, u :: qR, hfqf, fun a y ↦ by
        rw [realize_listInf_cons, hlit, realize_not_formula, hu a y, hR a y]
        simp [List.mem_cons]; tauto⟩

/-- If every existential projection of a finite conjunction of literals on `Fin n ⊕ Fin 1` is
equivalent in `M` to a quantifier-free formula on `Fin n`, then every `L.BoundedFormula (Fin n) k`
is equivalent in `M` to a quantifier-free formula on `Fin n ⊕ Fin k`. -/
theorem exists_qf_of_elim_literal_conj {M : Type w} [L.Structure M]
    (helim : ∀ (n : ℕ) (lits : List (L.Formula (Fin n ⊕ Fin 1))),
      (∀ lit ∈ lits, ∃ ψ : L.Formula (Fin n ⊕ Fin 1), ψ.IsAtomic ∧ (lit = ψ ∨ lit = ∼ψ)) →
      ∃ χ : L.Formula (Fin n), χ.IsQF ∧
        ∀ a : Fin n → M,
          (∃ y : M, Formula.Realize (BoundedFormula.listInf lits) (Sum.elim a fun _ ↦ y)) ↔
            χ.Realize a) :
    ∀ (n k : ℕ) (φ : L.BoundedFormula (Fin n) k),
      ∃ ψ : L.Formula (Fin n ⊕ Fin k), ψ.IsQF ∧
        ∀ (a : Fin n → M) (b : Fin k → M), φ.Realize a b ↔ ψ.Realize (Sum.elim a b) := by
  intro n k φ; induction φ with
  | falsum => exact ⟨⊥, BoundedFormula.isQF_bot, fun _ _ ↦ Iff.rfl⟩
  | equal t₁ t₂ =>
    exact ⟨t₁.equal t₂, (BoundedFormula.IsAtomic.equal _ _).isQF,
      fun a b ↦ by simp [BoundedFormula.Realize]⟩
  | rel R ts =>
    exact ⟨R.formula ts, (BoundedFormula.IsAtomic.rel _ _).isQF,
      fun a b ↦ by simp [BoundedFormula.Realize]⟩
  | imp _ _ ih₁ ih₂ =>
    obtain ⟨ψ₁, hq₁, he₁⟩ := ih₁; obtain ⟨ψ₂, hq₂, he₂⟩ := ih₂
    exact ⟨ψ₁.imp ψ₂, hq₁.imp hq₂, fun a b ↦ by simp [BoundedFormula.realize_imp, he₁ a b, he₂ a b]⟩
  | @all k' θ ih =>
    obtain ⟨ψ, hq, he⟩ := ih
    let e₁ : Fin n ⊕ Fin (k' + 1) ≃ (Fin n ⊕ Fin k') ⊕ Fin 1 :=
      { toFun := Sum.elim (Sum.inl ∘ Sum.inl)
          (Fin.lastCases (Sum.inr 0) fun j ↦ Sum.inl (Sum.inr j))
        invFun := Sum.elim (Sum.elim Sum.inl fun j ↦ Sum.inr j.castSucc)
          fun _ ↦ Sum.inr (Fin.last k')
        left_inv := fun x ↦ by
          rcases x with i | j
          · rfl
          · refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
              simp [Fin.lastCases_last, Fin.lastCases_castSucc]
        right_inv := fun x ↦ by
          rcases x with (i | j) | r <;>
            [rfl; simp [Fin.lastCases_castSucc]; simp [Fin.eq_zero r] ] }
    let e₂ : Fin n ⊕ Fin k' ≃ Fin (n + k') := finSumFinEquiv
    let negψ : L.Formula (Fin n ⊕ Fin (k' + 1)) := ∼ψ
    let ψ' : L.Formula (Fin (n + k') ⊕ Fin 1) := negψ.relabel (Sum.map e₂ id ∘ e₁)
    obtain ⟨clauses, hdnf, hlits⟩ := exists_dnf_of_isQF (M := M) (isQF_formula_relabel _ hq.not)
    choose χ hχqf hχeq using fun cl (hcl : cl ∈ clauses) ↦ helim (n + k') cl (hlits cl hcl)
    let χall : L.Formula (Fin (n + k')) :=
      ∼(BoundedFormula.listSup (clauses.attach.map fun ⟨cl, hcl⟩ ↦ χ cl hcl))
    refine ⟨χall.relabel e₂.symm, isQF_formula_relabel _ (BoundedFormula.IsQF.listSup fun _ hf ↦ by
      rw [List.mem_map] at hf; obtain ⟨⟨cl, hcl⟩, _, rfl⟩ := hf; exact hχqf cl hcl).not,
      fun a b ↦ ?_⟩
    have hveq : ∀ y : M,
        (Sum.elim (Sum.elim a b ∘ e₂.symm) (fun _ ↦ y) ∘ (Sum.map e₂ id ∘ e₁)) =
          Sum.elim a (Fin.snoc b y) := fun y ↦ by
      ext x; rcases x with i | j
      · simp [e₁]
      · refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
          simp [e₁, Fin.lastCases_last, Fin.lastCases_castSucc]
    rw [BoundedFormula.realize_all]
    have hiff : (∀ y : M, θ.Realize a (Fin.snoc b y)) ↔
        ¬ (∃ y : M, ψ'.Realize (Sum.elim (Sum.elim a b ∘ e₂.symm) fun _ ↦ y)) := by
      have hψ' : ∀ y : M, ψ'.Realize (Sum.elim (Sum.elim a b ∘ e₂.symm) fun _ ↦ y) ↔
          ¬ ψ.Realize (Sum.elim a (Fin.snoc b y)) := fun y ↦ by
        dsimp only [ψ']; rw [Formula.realize_relabel, hveq y]; rfl
      simp_rw [hψ', he]
      exact ⟨fun h ⟨y, hy⟩ ↦ hy (h y), fun h y ↦ by_contra fun hny ↦ h ⟨y, hny⟩⟩
    rw [hiff]
    change (¬ ∃ y, ψ'.Realize _) ↔ Formula.Realize (χall.relabel e₂.symm) (Sum.elim a b)
    rw [Formula.realize_relabel]
    simp only [χall, Formula.Realize, BoundedFormula.realize_not, BoundedFormula.realize_listSup,
      List.mem_map, List.mem_attach, true_and, Subtype.exists]
    refine not_congr ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨_, ⟨cl, hcl, rfl⟩, hs⟩ ↦ ?_⟩
    · have hy' := (hdnf _).mp hy
      simp only [Formula.Realize, BoundedFormula.realize_listSup, List.mem_map] at hy'
      obtain ⟨_, ⟨cl, hcl, rfl⟩, hsat⟩ := hy'
      exact ⟨χ cl hcl, ⟨cl, hcl, rfl⟩, (hχeq cl hcl _).mp ⟨y, hsat⟩⟩
    · obtain ⟨y, hy⟩ := (hχeq cl hcl _).mpr hs
      refine ⟨y, (hdnf _).mpr ?_⟩
      simp only [Formula.Realize, BoundedFormula.realize_listSup, List.mem_map]
      exact ⟨BoundedFormula.listInf cl, ⟨cl, hcl, rfl⟩, hy⟩

/-- If every `L[[M]]`-formula is equivalent in `M` to a quantifier-free `L[[M]]`-formula and every
atomic `L[[M]]`-formula on `Fin n` is equivalent in `M` to a Boolean combination of mutually
algebraic formulas, then `M` is mutually algebraic. -/
theorem Structure.isMutuallyAlgebraic_of_qf_of_atomic {M : Type w} [L.Structure M]
    (hqf : ∀ (n : ℕ) (φ : L[[M]].Formula (Fin n)),
      ∃ ψ : L[[M]].Formula (Fin n), ψ.IsQF ∧ ∀ a : Fin n → M, φ.Realize a ↔ ψ.Realize a)
    (hatom : ∀ (n : ℕ) (φ : L[[M]].Formula (Fin n)), φ.IsAtomic →
      ∃ ψ : L[[M]].Formula (Fin n),
        (∀ a : Fin n → M, φ.Realize a ↔ ψ.Realize a) ∧
          Formula.IsBooleanCombinationOfMutuallyAlgebraic M ψ) :
    Structure.IsMutuallyAlgebraic L M := by
  intro n φ; obtain ⟨ψ, hψqf, hψeq⟩ := hqf n φ
  have hbc : ∀ θ : L[[M]].Formula (Fin n), θ.IsQF →
      ∃ χ : L[[M]].Formula (Fin n), (∀ a : Fin n → M, θ.Realize a ↔ χ.Realize a) ∧
        Formula.IsBooleanCombinationOfMutuallyAlgebraic M χ := by
    intro θ hθ; induction hθ with
    | falsum => exact ⟨⊥, fun _ ↦ Iff.rfl, Formula.IsBooleanCombinationOfMutuallyAlgebraic.bot⟩
    | of_isAtomic h => exact hatom n _ h
    | imp _ _ ih₁ ih₂ =>
      obtain ⟨χ₁, he₁, hb₁⟩ := ih₁; obtain ⟨χ₂, he₂, hb₂⟩ := ih₂
      refine ⟨χ₁.imp χ₂, fun a ↦ ?_, hb₁.imp hb₂⟩
      change (Formula.Realize _ a → Formula.Realize _ a) ↔
        (Formula.Realize χ₁ a → Formula.Realize χ₂ a)
      rw [he₁ a, he₂ a]
  obtain ⟨χ, hχeq, hχbc⟩ := hbc ψ hψqf; exact ⟨χ, fun a ↦ (hψeq a).trans (hχeq a), hχbc⟩
end QFDNFHelper

/-! ### 4. Benchmark Witnesses -/

section BenchmarkUnary
variable {L : Language.{u, v}}

private lemma unary_term_cases {M : Type w} [L.Structure M]
    (hfun : ∀ k : ℕ, 1 ≤ k → IsEmpty (L.Functions k)) {α : Type u'} (t : L[[M]].Term α) :
    (∃ i : α, ∀ v : α → M, t.realize v = v i) ∨
      (∃ c : M, ∀ v : α → M, t.realize v = c) := by
  induction t with
  | var i => exact Or.inl ⟨i, fun _ ↦ rfl⟩
  | @func l f ts =>
    cases l with
    | zero =>
      refine Or.inr ⟨Structure.funMap f ![], fun v ↦ ?_⟩
      simp only [Term.realize_func]; congr 1; ext i; exact i.elim0
    | succ k =>
      rcases f with fL | fM <;>
        [exact (hfun (k + 1) (Nat.succ_pos k)).elim fL; exact PEmpty.elim fM]

private lemma unary_atom_isBC {M : Type w} [L.Structure M]
    (hfun : ∀ k : ℕ, 1 ≤ k → IsEmpty (L.Functions k))
    (hrel : ∀ k : ℕ, 2 ≤ k → IsEmpty (L.Relations k))
    {n : ℕ} (φ : L[[M]].Formula (Fin n)) (hφ : φ.IsAtomic) :
    ∃ ψ : L[[M]].Formula (Fin n),
      (∀ a : Fin n → M, φ.Realize a ↔ ψ.Realize a) ∧
        Formula.IsBooleanCombinationOfMutuallyAlgebraic M ψ := by
  classical
  let emb1 (idx : Fin n) : Fin 1 ↪ Fin n := ⟨fun _ ↦ idx, fun a b _ ↦ Subsingleton.elim a b⟩
  let mkConstEq (idx : Fin n) (c : M) : L[[M]].Formula (Fin n) :=
    ((Term.var 0 : L[[M]].Term (Fin 1)).equal (L.con c).term).relabel (emb1 idx)
  let hmkConstEq (idx : Fin n) (c : M) :
      Formula.IsBooleanCombinationOfMutuallyAlgebraic M (mkConstEq idx c) :=
    Formula.IsBooleanCombinationOfMutuallyAlgebraic.of_relabel
      (Formula.isMutuallyAlgebraic_of_subsingleton _) (emb1 idx)
  let hrealConstEq (idx : Fin n) (c : M) (a : Fin n → M) :
      (mkConstEq idx c).Realize a ↔ a idx = c := by
    dsimp only [mkConstEq]; rw [Formula.realize_relabel]
    simp [Formula.Realize, Term.equal, Constants.term, emb1]; rfl
  cases hφ with
  | equal t₁ t₂ =>
    rcases unary_term_cases hfun (dropFin0 t₁) with ⟨i, hi⟩ | ⟨c₁, hc₁⟩ <;>
      rcases unary_term_cases hfun (dropFin0 t₂) with ⟨j, hj⟩ | ⟨c₂, hc₂⟩
    · by_cases hij : i = j
      · exact ⟨⊤, fun a ↦ by
          simp [Formula.Realize, ← realize_dropFin0 t₁ a, ← realize_dropFin0 t₂ a, hi a, hj a, hij],
          Formula.IsBooleanCombinationOfMutuallyAlgebraic.top⟩
      · let ι : Fin 2 ↪ Fin n := ⟨![i, j], fun a b hab ↦ by
          rcases Formula.fin2_cases a with rfl | rfl <;>
            rcases Formula.fin2_cases b with rfl | rfl <;> simp_all⟩
        let ψ₀ : L[[M]].Formula (Fin 2) := (Term.var 0).equal (Term.var 1)
        refine ⟨ψ₀.relabel ι, fun a ↦ ?_,
          Formula.IsBooleanCombinationOfMutuallyAlgebraic.of_relabel
            ⟨1, Formula.eq_fin2_isMutuallyAlgebraicWithBound⟩ ι⟩
        rw [Formula.realize_relabel]
        simp [ψ₀, Formula.Realize, Term.equal, ← realize_dropFin0 t₁ a, ← realize_dropFin0 t₂ a,
          hi a, hj a, show ι 0 = i from rfl, show ι 1 = j from rfl]
    · exact ⟨mkConstEq i c₂, fun a ↦ by
        rw [hrealConstEq i c₂ a, Formula.Realize, BoundedFormula.realize_bdEqual,
          ← realize_dropFin0 t₁ a, ← realize_dropFin0 t₂ a, hi a, hc₂ a], hmkConstEq i c₂⟩
    · exact ⟨mkConstEq j c₁, fun a ↦ by
        rw [hrealConstEq j c₁ a, Formula.Realize, BoundedFormula.realize_bdEqual,
          ← realize_dropFin0 t₁ a, ← realize_dropFin0 t₂ a, hc₁ a, hj a, eq_comm], hmkConstEq j c₁⟩
    · by_cases hcc : c₁ = c₂
      · exact ⟨⊤, fun a ↦ by
          simp [Formula.Realize, ← realize_dropFin0 t₁ a, ← realize_dropFin0 t₂ a, hc₁ a, hc₂ a,
            hcc], Formula.IsBooleanCombinationOfMutuallyAlgebraic.top⟩
      · exact ⟨⊥, fun a ↦ by
          simp [Formula.Realize, ← realize_dropFin0 t₁ a, ← realize_dropFin0 t₂ a, hc₁ a, hc₂ a,
            hcc], Formula.IsBooleanCombinationOfMutuallyAlgebraic.bot⟩
  | @rel l R ts =>
    match l, R, ts with
    | 0, R, _ =>
      by_cases hR : Structure.RelMap (M := M) R ![]
      · exact ⟨⊤, fun a ↦ by
          simp only [Formula.Realize, BoundedFormula.realize_rel, BoundedFormula.realize_top,
            iff_true]; convert hR, Formula.IsBooleanCombinationOfMutuallyAlgebraic.top⟩
      · exact ⟨⊥, fun a ↦ by
          simp only [Formula.Realize, BoundedFormula.realize_rel, BoundedFormula.realize_bot,
            iff_false]; intro h; apply hR; convert h,
          Formula.IsBooleanCombinationOfMutuallyAlgebraic.bot⟩
    | 1, R, ts =>
      rcases unary_term_cases hfun (dropFin0 (ts 0)) with ⟨i, hi⟩ | ⟨c, hc⟩
      · let ψ₀ : L[[M]].Formula (Fin 1) := R.formula ![Term.var 0]
        refine ⟨ψ₀.relabel (emb1 i), fun a ↦ ?_,
          Formula.IsBooleanCombinationOfMutuallyAlgebraic.of_relabel
            (Formula.isMutuallyAlgebraic_of_subsingleton ψ₀) (emb1 i)⟩
        rw [Formula.realize_relabel]
        simp only [Formula.Realize, BoundedFormula.realize_rel, Relations.formula, ψ₀]
        refine Eq.to_iff (congrArg (Structure.RelMap R) ?_)
        ext j; rw [Subsingleton.elim j 0, ← realize_dropFin0 (M := M) (ts 0) a, hi a]
        simp [emb1]; rfl
      · by_cases hR : Structure.RelMap (M := M) R ![c]
        · exact ⟨⊤, fun a ↦ by
            simp only [Formula.Realize, BoundedFormula.realize_rel,
              BoundedFormula.realize_top, iff_true]
            refine Eq.mp (congrArg (Structure.RelMap R) ?_) hR
            ext j; rw [Subsingleton.elim j 0, ← realize_dropFin0 (M := M) (ts 0) a, hc a]; rfl,
            Formula.IsBooleanCombinationOfMutuallyAlgebraic.top⟩
        · exact ⟨⊥, fun a ↦ by
            simp only [Formula.Realize, BoundedFormula.realize_rel,
              BoundedFormula.realize_bot, iff_false]
            intro h; apply hR; refine Eq.mp (congrArg (Structure.RelMap R) ?_) h
            ext j; rw [Subsingleton.elim j 0, ← realize_dropFin0 (M := M) (ts 0) a, hc a]; rfl,
            Formula.IsBooleanCombinationOfMutuallyAlgebraic.bot⟩
    | k + 2, Sum.inl RL, _ => exact (hrel (k + 2) (by omega)).elim RL
    | _ + 2, Sum.inr RM, _ => exact Empty.elim RM

private lemma unary_elim_literal_conj {M : Type w} [L.Structure M]
    (hfun : ∀ k : ℕ, 1 ≤ k → IsEmpty (L.Functions k))
    (hrel : ∀ k : ℕ, 2 ≤ k → IsEmpty (L.Relations k))
    (m : ℕ) (lits : List (L[[M]].Formula (Fin m ⊕ Fin 1)))
    (hlits : ∀ lit ∈ lits, ∃ ψ : L[[M]].Formula (Fin m ⊕ Fin 1),
      ψ.IsAtomic ∧ (lit = ψ ∨ lit = ∼ψ)) :
    ∃ χ : L[[M]].Formula (Fin m), χ.IsQF ∧
      ∀ a : Fin m → M,
        (∃ y : M, Formula.Realize (BoundedFormula.listInf lits) (Sum.elim a fun _ ↦ y)) ↔
          χ.Realize a := by
  classical
  have hterm : ∀ t : L[[M]].Term (Fin m ⊕ Fin 1),
      (∀ v : Fin m ⊕ Fin 1 → M, t.realize v = v (Sum.inr 0)) ∨
        ∃ u : L[[M]].Term (Fin m),
          ∀ (a : Fin m → M) (y : M), t.realize (Sum.elim a fun _ ↦ y) = u.realize a := fun t ↦ by
    rcases unary_term_cases hfun t with ⟨i | r, hi⟩ | ⟨c, hc⟩
    · exact Or.inr ⟨Term.var i, fun _ _ ↦ hi _⟩
    · rw [Fin.eq_zero r] at hi; exact Or.inl hi
    · exact Or.inr ⟨(L.con c).term, fun _ _ ↦ by
        rw [hc _]; simp [Constants.term, Language.con]; rfl⟩
  have hatom : ∀ ψ₀ : L[[M]].Formula (Fin m ⊕ Fin 1), ψ₀.IsAtomic →
      (∃ f : L[[M]].Formula (Fin m), f.IsQF ∧
        ∀ (a : Fin m → M) (y : M), ψ₀.Realize (Sum.elim a fun _ ↦ y) ↔ f.Realize a) ∨
      (∃ u : L[[M]].Term (Fin m),
        ∀ (a : Fin m → M) (y : M), ψ₀.Realize (Sum.elim a fun _ ↦ y) ↔ y = u.realize a) ∨
      (∃ P : M → Prop,
        ∀ (a : Fin m → M) (y : M), ψ₀.Realize (Sum.elim a fun _ ↦ y) ↔ P y) := fun ψ₀ hψ₀ ↦ by
    cases hψ₀ with
    | equal t₁ t₂ =>
      rcases hterm (dropFin0 t₁) with ht₁ | ⟨u₁, hu₁⟩ <;>
        rcases hterm (dropFin0 t₂) with ht₂ | ⟨u₂, hu₂⟩
      · exact Or.inl ⟨⊤, BoundedFormula.IsQF.top, fun a y ↦ by
          simp [Formula.Realize, ← realize_dropFin0 t₁, ← realize_dropFin0 t₂, ht₁, ht₂]⟩
      · exact Or.inr (Or.inl ⟨u₂, fun a y ↦ by
          simp [Formula.Realize, ← realize_dropFin0 t₁, ← realize_dropFin0 t₂, ht₁, hu₂]⟩)
      · exact Or.inr (Or.inl ⟨u₁, fun a y ↦ by
          simp [Formula.Realize, ← realize_dropFin0 t₁, ← realize_dropFin0 t₂, hu₁, ht₂, eq_comm]⟩)
      · exact Or.inl ⟨u₁.equal u₂, (BoundedFormula.IsAtomic.equal _ _).isQF, fun a y ↦ by
          rw [realize_equal_formula, Formula.Realize, BoundedFormula.realize_bdEqual,
            ← realize_dropFin0 t₁, ← realize_dropFin0 t₂, hu₁, hu₂]⟩
    | @rel l R ts =>
      match l, R, ts with
      | 0, R, _ =>
        exact Or.inl ⟨R.boundedFormula ![], (BoundedFormula.IsAtomic.rel _ _).isQF, fun a y ↦ by
          simp only [Formula.Realize, BoundedFormula.realize_rel]
          exact Eq.to_iff (congrArg (Structure.RelMap R) (funext fun i ↦ i.elim0))⟩
      | 1, R, ts =>
        rcases unary_term_cases hfun (dropFin0 (ts 0)) with ⟨i | _, hi⟩ | ⟨c, hc⟩
        · exact Or.inl ⟨R.formula ![Term.var i], (BoundedFormula.IsAtomic.rel _ _).isQF,
            fun a y ↦ by
              simp only [Formula.Realize, BoundedFormula.realize_rel, Relations.formula]
              refine Eq.to_iff (congrArg (Structure.RelMap R) ?_); ext j; rw [Subsingleton.elim j 0]
              rw [← realize_dropFin0 (M := M) (ts 0) (Sum.elim a fun _ ↦ y), hi]; rfl⟩
        · exact Or.inr (Or.inr ⟨fun y ↦ Structure.RelMap R ![y], fun a y ↦ by
            simp only [Formula.Realize, BoundedFormula.realize_rel]
            refine Eq.to_iff (congrArg (Structure.RelMap R) ?_); ext j; rw [Subsingleton.elim j 0]
            rw [← realize_dropFin0 (M := M) (ts 0) (Sum.elim a fun _ ↦ y), hi]; rfl⟩)
        · exact Or.inl ⟨R.formula ![(L.con c).term], (BoundedFormula.IsAtomic.rel _ _).isQF,
            fun a y ↦ by
              simp only [Formula.Realize, BoundedFormula.realize_rel, Relations.formula]
              refine Eq.to_iff (congrArg (Structure.RelMap R) ?_); ext j; rw [Subsingleton.elim j 0]
              rw [← realize_dropFin0 (M := M) (ts 0) (Sum.elim a fun _ ↦ y), hc]; rfl⟩
      | k + 2, Sum.inl RL, _ => exact (hrel (k + 2) (by omega)).elim RL
      | _ + 2, Sum.inr RM, _ => exact Empty.elim RM
  obtain ⟨allFree, allEqs, allNeqs, posP, negP, hFreeQF, hmaster⟩ := split_literal_conj
    (eval := fun u a y ↦ y = Term.realize a u) (upred := fun (P : M → Prop) y ↦ P y)
    lits hlits hatom
  let P : M → Prop := fun y ↦ (∀ p ∈ posP, p y) ∧ (∀ p ∈ negP, ¬ p y)
  cases heq : allEqs with
  | cons t₀ ts =>
    let substLits := lits.map fun lit ↦ lit.subst (Sum.elim Term.var fun _ ↦ t₀)
    have hSubstQF : (BoundedFormula.listInf substLits : L[[M]].Formula (Fin m)).IsQF :=
      BoundedFormula.IsQF.listInf fun _ hφ ↦ by
        rw [List.mem_map] at hφ; obtain ⟨lit, hlit, rfl⟩ := hφ
        obtain ⟨ψ, hψ, rfl | rfl⟩ := hlits lit hlit <;> cases hψ <;> first
          | exact (BoundedFormula.IsAtomic.equal _ _).isQF
          | exact (BoundedFormula.IsAtomic.rel _ _).isQF
          | exact (BoundedFormula.IsAtomic.equal _ _).isQF.not
          | exact (BoundedFormula.IsAtomic.rel _ _).isQF.not
    refine ⟨BoundedFormula.listInf substLits, hSubstQF, fun a ↦ ?_⟩
    have hsub : ∀ lit ∈ lits, Formula.Realize (lit.subst (Sum.elim Term.var fun _ ↦ t₀)) a ↔
        lit.Realize (Sum.elim a fun _ ↦ t₀.realize a) := fun lit _ ↦ by
      rw [Formula.Realize, BoundedFormula.realize_subst]
      rw [show (fun u ↦ Term.realize a (Sum.elim Term.var (fun _ ↦ t₀) u)) =
        Sum.elim a (fun _ ↦ t₀.realize a) from by ext u; rcases u <;> simp]; rfl
    refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun h ↦ ⟨t₀.realize a, ?_⟩⟩
    · have hyt₀ : y = t₀.realize a :=
        ((hmaster a y).mp hy).2.1 t₀ (by rw [heq]; exact List.mem_cons_self)
      simp only [Formula.Realize, BoundedFormula.realize_listInf, List.mem_map, substLits]
      rintro _ ⟨lit, hlit, rfl⟩; change Formula.Realize (lit.subst (Sum.elim Term.var fun _ ↦ t₀)) a
      rw [hsub lit hlit, ← hyt₀]; rw [Formula.Realize, BoundedFormula.realize_listInf] at hy
      exact hy lit hlit
    · simp only [Formula.Realize, BoundedFormula.realize_listInf, List.mem_map, substLits] at h ⊢
      exact fun lit hlit ↦ (hsub lit hlit).mp (by
        change Formula.Realize (lit.subst (Sum.elim Term.var fun _ ↦ t₀)) a
        exact h _ ⟨lit, hlit, rfl⟩)
  | nil =>
    rcases Set.finite_or_infinite {y : M | P y} with hfin | hinf
    · let branch (y₀ : M) : L[[M]].Formula (Fin m) :=
        BoundedFormula.listInf (allNeqs.map fun t ↦ ∼((L.con y₀).term.equal t))
      have hcon : ∀ (y₀ : M) (a : Fin m → M), (L.con y₀).term.realize a = y₀ := fun y₀ _ ↦ by
        simp [Constants.term, Language.con]; rfl
      have hbranch : ∀ (y₀ : M) (a : Fin m → M),
          Formula.Realize (branch y₀) a ↔ ∀ t ∈ allNeqs, y₀ ≠ t.realize a := fun y₀ a ↦ by
        simp only [branch, Formula.Realize, BoundedFormula.realize_listInf, List.mem_map]
        refine ⟨fun h t ht ↦ ?_, fun h _ hmem ↦ ?_⟩
        · have h1 := h _ ⟨t, ht, rfl⟩; change Formula.Realize (∼((L.con y₀).term.equal t)) a at h1
          rwa [realize_not_formula, realize_equal_formula, hcon y₀ a] at h1
        · obtain ⟨t, ht, rfl⟩ := hmem; change Formula.Realize (∼((L.con y₀).term.equal t)) a
          rw [realize_not_formula, realize_equal_formula, hcon y₀ a]; exact h t ht
      refine ⟨allFree ⊓ BoundedFormula.listSup (hfin.toFinset.toList.map branch),
        hFreeQF.inf (BoundedFormula.IsQF.listSup fun _ hφ ↦ by
          rw [List.mem_map] at hφ; obtain ⟨y₀, _, rfl⟩ := hφ
          exact BoundedFormula.IsQF.listInf fun _ hψ ↦ by
            rw [List.mem_map] at hψ; obtain ⟨t, _, rfl⟩ := hψ
            exact (BoundedFormula.IsAtomic.equal _ _).isQF.not), fun a ↦ ?_⟩
      rw [realize_inf_formula]
      simp only [Formula.Realize, BoundedFormula.realize_listSup, List.mem_map,
        Finset.mem_toList, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨hf, _, ⟨y₀, hy₀, rfl⟩, hby⟩ ↦
        ⟨y₀, (hmaster a y₀).mpr ⟨hf, fun t ht ↦ by rw [heq] at ht; simp at ht,
          (hbranch y₀ a).mp hby, hy₀.1, hy₀.2⟩⟩⟩
      obtain ⟨hf, _, hneq, hp, hnp⟩ := (hmaster a y).mp hy
      exact ⟨hf, branch y, ⟨y, ⟨hp, hnp⟩, rfl⟩, (hbranch y a).mpr hneq⟩
    · refine ⟨allFree, hFreeQF, fun a ↦ ⟨fun ⟨y, hy⟩ ↦ ((hmaster a y).mp hy).1, fun hf ↦ ?_⟩⟩
      obtain ⟨y, hyP, hyBad⟩ := (hinf.sdiff ((allNeqs.finite_toSet).image
        fun t : L[[M]].Term (Fin m) ↦ t.realize a)).nonempty
      exact ⟨y, (hmaster a y).mpr ⟨hf, fun t ht ↦ by rw [heq] at ht; simp at ht,
        fun t ht heqt ↦ hyBad ⟨t, ht, heqt.symm⟩, hyP.1, hyP.2⟩⟩

/-- Every structure in a unary relational/constant language is mutually algebraic. -/
theorem Structure.isMutuallyAlgebraic_of_unary (M : Type w) [L.Structure M]
    (hfun : ∀ k : ℕ, 1 ≤ k → IsEmpty (L.Functions k))
    (hrel : ∀ k : ℕ, 2 ≤ k → IsEmpty (L.Relations k)) :
    Structure.IsMutuallyAlgebraic L M := by
  refine Structure.isMutuallyAlgebraic_of_qf_of_atomic (L := L) (M := M) (fun n φ ↦ ?_)
    (fun n φ hφ ↦ unary_atom_isBC hfun hrel φ hφ)
  obtain ⟨ψ, hψqf, hψeq⟩ := exists_qf_of_elim_literal_conj (L := L[[M]]) (M := M)
    (unary_elim_literal_conj hfun hrel) n 0 φ
  refine ⟨ψ.relabel (Sum.elim _root_.id Fin.elim0), isQF_formula_relabel _ hψqf, fun a ↦ ?_⟩
  have hcomp : Sum.elim a (Fin.elim0 : Fin 0 → M) = a ∘ Sum.elim _root_.id Fin.elim0 := by
    ext x; rcases x with i | j <;> [rfl; exact j.elim0]
  rw [Formula.realize_relabel, ← hcomp, ← hψeq a Fin.elim0]
  exact Eq.to_iff (congrArg (BoundedFormula.Realize φ a) (Subsingleton.elim _ _))
end BenchmarkUnary

section BenchmarkNatSucc

/-- `k`-fold application of `unarySuccLanguage`'s successor symbol to a term. -/
def succPow {α : Type u'} :
    ℕ → unarySuccLanguage[[ℕ]].Term α → unarySuccLanguage[[ℕ]].Term α
  | 0, t => t
  | k + 1, t =>
    Term.func ((unarySuccLanguage.lhomWithConstants ℕ).onFunction (n := 1) PUnit.unit)
      ![succPow k t]

@[simp] private lemma realize_succPow {α : Type u'} (k : ℕ) (t : unarySuccLanguage[[ℕ]].Term α)
    (v : α → ℕ) : (succPow k t).realize v = t.realize v + k := by
  induction k with
  | zero => simp [succPow]
  | succ k ih =>
    simp only [succPow, Term.realize_func]
    change (succPow k t).realize v + 1 = t.realize v + (k + 1)
    rw [ih, Nat.add_assoc]

private lemma unarySuccLanguage_term_cases {α : Type u'} (t : unarySuccLanguage[[ℕ]].Term α) :
    (∃ (i : α) (k : ℕ), ∀ v : α → ℕ, t.realize v = v i + k) ∨
      (∃ c : ℕ, ∀ v : α → ℕ, t.realize v = c) := by
  induction t with
  | var i => exact Or.inl ⟨i, 0, fun _ ↦ rfl⟩
  | @func l f ts ih =>
    match l, f, ts, ih with
    | 0, f, _, _ =>
      refine Or.inr ⟨Structure.funMap f ![], fun v ↦ ?_⟩
      simp only [Term.realize_func]; congr 1; ext i; exact i.elim0
    | 1, Sum.inl fL, ts, ih =>
      have hf : fL = PUnit.unit := rfl; subst hf
      have hmap : ∀ v : α → ℕ,
          Structure.funMap
            ((unarySuccLanguage.lhomWithConstants ℕ).onFunction (n := 1) PUnit.unit)
            (fun j ↦ (ts j).realize v) = (ts 0).realize v + 1 := fun v ↦ by
        rw [(unarySuccLanguage.lhomWithConstants ℕ).map_onFunction (n := 1) PUnit.unit]; rfl
      rcases ih 0 with ⟨i, k, hk⟩ | ⟨c, hc⟩
      · exact Or.inl ⟨i, k + 1, fun v ↦ by
          change Structure.funMap
            ((unarySuccLanguage.lhomWithConstants ℕ).onFunction (n := 1) PUnit.unit) _ = _
          rw [hmap v, hk v, Nat.add_assoc]⟩
      · exact Or.inr ⟨c + 1, fun v ↦ by
          change Structure.funMap
            ((unarySuccLanguage.lhomWithConstants ℕ).onFunction (n := 1) PUnit.unit) _ = _
          rw [hmap v, hc v]⟩
    | 1, Sum.inr fM, _, _ => exact PEmpty.elim fM
    | _ + 2, Sum.inl fL, _, _ => exact PEmpty.elim fL
    | _ + 2, Sum.inr fM, _, _ => exact PEmpty.elim fM

private lemma succ_atom_isBC {n : ℕ} (φ : unarySuccLanguage[[ℕ]].Formula (Fin n))
    (hφ : φ.IsAtomic) :
    ∃ ψ : unarySuccLanguage[[ℕ]].Formula (Fin n),
      (∀ a : Fin n → ℕ, φ.Realize a ↔ ψ.Realize a) ∧
        Formula.IsBooleanCombinationOfMutuallyAlgebraic ℕ ψ := by
  classical
  let emb1 (idx : Fin n) : Fin 1 ↪ Fin n := ⟨fun _ ↦ idx, fun a b _ ↦ Subsingleton.elim a b⟩
  let mkConstEq (idx : Fin n) (k c : ℕ) : unarySuccLanguage[[ℕ]].Formula (Fin n) :=
    ((succPow k (Term.var 0)).equal (unarySuccLanguage.con c).term).relabel (emb1 idx)
  let hmkConstEq (idx : Fin n) (k c : ℕ) :
      Formula.IsBooleanCombinationOfMutuallyAlgebraic ℕ (mkConstEq idx k c) :=
    Formula.IsBooleanCombinationOfMutuallyAlgebraic.of_relabel
      (Formula.isMutuallyAlgebraic_of_subsingleton _) (emb1 idx)
  let hrealConstEq (idx : Fin n) (k c : ℕ) (a : Fin n → ℕ) :
      (mkConstEq idx k c).Realize a ↔ a idx + k = c := by
    dsimp only [mkConstEq]; rw [Formula.realize_relabel]
    simp [Formula.Realize, Term.equal, Constants.term, emb1]; rfl
  cases hφ with
  | equal t₁ t₂ =>
    rcases unarySuccLanguage_term_cases (dropFin0 t₁) with ⟨i, k, hi⟩ | ⟨c₁, hc₁⟩ <;>
      rcases unarySuccLanguage_term_cases (dropFin0 t₂) with ⟨j, l, hj⟩ | ⟨c₂, hc₂⟩
    · by_cases hij : i = j
      · by_cases hkl : k = l
        · exact ⟨⊤, fun a ↦ by
            simp [Formula.Realize, ← realize_dropFin0 t₁, ← realize_dropFin0 t₂, hi a, hj a,
              hij, hkl], Formula.IsBooleanCombinationOfMutuallyAlgebraic.top⟩
        · exact ⟨⊥, fun a ↦ by
            simp [Formula.Realize, ← realize_dropFin0 t₁, ← realize_dropFin0 t₂, hi a, hj a, hij]
            omega, Formula.IsBooleanCombinationOfMutuallyAlgebraic.bot⟩
      · let ι : Fin 2 ↪ Fin n := ⟨![i, j], fun a b hab ↦ by
          rcases Formula.fin2_cases a with rfl | rfl <;>
            rcases Formula.fin2_cases b with rfl | rfl <;> simp_all⟩
        let ψ₀ : unarySuccLanguage[[ℕ]].Formula (Fin 2) :=
          (succPow k (Term.var 0)).equal (succPow l (Term.var 1))
        refine ⟨ψ₀.relabel ι, fun a ↦ ?_,
          Formula.IsBooleanCombinationOfMutuallyAlgebraic.of_relabel
            ⟨1, Formula.fin2_unique_isMutuallyAlgebraicWithBound (· + k - l) (· + l - k)
              (fun x hx ↦ by simp only [ψ₀, Formula.Realize, Term.equal,
                BoundedFormula.realize_bdEqual, Term.realize_relabel, realize_succPow,
                Term.realize_var, Sum.elim_inl, Function.comp_apply] at hx; omega)
              (fun x hx ↦ by simp only [ψ₀, Formula.Realize, Term.equal,
                BoundedFormula.realize_bdEqual, Term.realize_relabel, realize_succPow,
                Term.realize_var, Sum.elim_inl, Function.comp_apply] at hx; omega)⟩ ι⟩
        rw [Formula.realize_relabel]
        simp [ψ₀, Formula.Realize, Term.equal, ← realize_dropFin0 t₁, ← realize_dropFin0 t₂,
          hi a, hj a, show ι 0 = i from rfl, show ι 1 = j from rfl]
    · exact ⟨mkConstEq i k c₂, fun a ↦ by
        rw [hrealConstEq i k c₂ a, Formula.Realize, BoundedFormula.realize_bdEqual,
          ← realize_dropFin0 t₁, ← realize_dropFin0 t₂, hi a, hc₂ a], hmkConstEq i k c₂⟩
    · exact ⟨mkConstEq j l c₁, fun a ↦ by
        rw [hrealConstEq j l c₁ a, Formula.Realize, BoundedFormula.realize_bdEqual,
          ← realize_dropFin0 t₁, ← realize_dropFin0 t₂, hc₁ a, hj a, eq_comm], hmkConstEq j l c₁⟩
    · by_cases hcc : c₁ = c₂
      · exact ⟨⊤, fun a ↦ by
          simp [Formula.Realize, ← realize_dropFin0 t₁, ← realize_dropFin0 t₂, hc₁ a, hc₂ a, hcc],
          Formula.IsBooleanCombinationOfMutuallyAlgebraic.top⟩
      · exact ⟨⊥, fun a ↦ by
          simp [Formula.Realize, ← realize_dropFin0 t₁, ← realize_dropFin0 t₂, hc₁ a, hc₂ a, hcc],
          Formula.IsBooleanCombinationOfMutuallyAlgebraic.bot⟩
  | @rel _ R _ => cases R with
    | inl RL => exact PEmpty.elim RL
    | inr RM => exact Empty.elim RM

private lemma succ_elim_literal_conj (m : ℕ)
    (lits : List (unarySuccLanguage[[ℕ]].Formula (Fin m ⊕ Fin 1)))
    (hlits : ∀ lit ∈ lits, ∃ ψ : unarySuccLanguage[[ℕ]].Formula (Fin m ⊕ Fin 1),
      ψ.IsAtomic ∧ (lit = ψ ∨ lit = ∼ψ)) :
    ∃ χ : unarySuccLanguage[[ℕ]].Formula (Fin m), χ.IsQF ∧
      ∀ a : Fin m → ℕ,
        (∃ y : ℕ, Formula.Realize (BoundedFormula.listInf lits) (Sum.elim a fun _ ↦ y)) ↔
          χ.Realize a := by
  classical
  have hterm : ∀ t : unarySuccLanguage[[ℕ]].Term (Fin m ⊕ Fin 1),
      (∃ k : ℕ, ∀ (a : Fin m → ℕ) (y : ℕ), t.realize (Sum.elim a fun _ ↦ y) = y + k) ∨
        (∃ u : unarySuccLanguage[[ℕ]].Term (Fin m),
          ∀ (a : Fin m → ℕ) (y : ℕ), t.realize (Sum.elim a fun _ ↦ y) = u.realize a) := fun t ↦ by
    rcases unarySuccLanguage_term_cases t with ⟨i | _, k, hk⟩ | ⟨c, hc⟩
    · exact Or.inr ⟨succPow k (Term.var i), fun _ _ ↦ by simp [hk _]⟩
    · exact Or.inl ⟨k, fun _ _ ↦ hk _⟩
    · exact Or.inr ⟨(unarySuccLanguage.con c).term, fun _ _ ↦ by
        rw [hc _]; simp [Constants.term, Language.con]; rfl⟩
  have hatom : ∀ ψ₀ : unarySuccLanguage[[ℕ]].Formula (Fin m ⊕ Fin 1), ψ₀.IsAtomic →
      (∃ f : unarySuccLanguage[[ℕ]].Formula (Fin m), f.IsQF ∧
        ∀ (a : Fin m → ℕ) (y : ℕ), ψ₀.Realize (Sum.elim a fun _ ↦ y) ↔ f.Realize a) ∨
      (∃ p : ℕ × unarySuccLanguage[[ℕ]].Term (Fin m),
        ∀ (a : Fin m → ℕ) (y : ℕ), ψ₀.Realize (Sum.elim a fun _ ↦ y) ↔ y + p.1 = p.2.realize a) ∨
      (∃ u : Empty, ∀ (a : Fin m → ℕ) (y : ℕ),
        ψ₀.Realize (Sum.elim a fun _ ↦ y) ↔ False) := fun ψ₀ hψ₀ ↦ by
    cases hψ₀ with
    | equal t₁ t₂ =>
      rcases hterm (dropFin0 t₁) with ⟨k₁, hk₁⟩ | ⟨u₁, hu₁⟩ <;>
        rcases hterm (dropFin0 t₂) with ⟨k₂, hk₂⟩ | ⟨u₂, hu₂⟩
      · by_cases hkk : k₁ = k₂
        · exact Or.inl ⟨⊤, BoundedFormula.IsQF.top, fun a y ↦ by
            simp [Formula.Realize, ← realize_dropFin0 t₁, ← realize_dropFin0 t₂, hk₁, hk₂, hkk]⟩
        · exact Or.inl ⟨⊥, BoundedFormula.isQF_bot, fun a y ↦ by
            simp [Formula.Realize, ← realize_dropFin0 t₁, ← realize_dropFin0 t₂, hk₁, hk₂]; omega⟩
      · exact Or.inr (Or.inl ⟨(k₁, u₂), fun a y ↦ by
          simp [Formula.Realize, ← realize_dropFin0 t₁, ← realize_dropFin0 t₂, hk₁, hu₂]⟩)
      · exact Or.inr (Or.inl ⟨(k₂, u₁), fun a y ↦ by
          simp [Formula.Realize, ← realize_dropFin0 t₁, ← realize_dropFin0 t₂, hu₁, hk₂, eq_comm]⟩)
      · exact Or.inl ⟨u₁.equal u₂, (BoundedFormula.IsAtomic.equal _ _).isQF, fun a y ↦ by
          rw [realize_equal_formula, Formula.Realize, BoundedFormula.realize_bdEqual,
            ← realize_dropFin0 t₁, ← realize_dropFin0 t₂, hu₁, hu₂]⟩
    | @rel _ R _ => cases R with
      | inl RL => exact PEmpty.elim RL
      | inr RM => exact Empty.elim RM
  obtain ⟨allFree, allEqs, allNeqs, _, _, hFreeQF, hmaster⟩ := split_literal_conj
    (eval := fun (p : ℕ × unarySuccLanguage[[ℕ]].Term (Fin m)) a y ↦
      y + p.1 = Term.realize a p.2)
    (upred := fun (_ : Empty) (_ : ℕ) ↦ False) lits hlits hatom
  cases heq : allEqs with
  | nil =>
    refine ⟨allFree, hFreeQF, fun a ↦ ⟨fun ⟨y, hy⟩ ↦ ((hmaster a y).mp hy).1, fun hf ↦ ?_⟩⟩
    let Mmax := (allNeqs.map fun p ↦ p.2.realize a).foldr max 0 + 1
    refine ⟨Mmax, (hmaster a Mmax).mpr ⟨hf, fun p hp ↦ by rw [heq] at hp; simp at hp,
      fun p hp ↦ ?_, fun u _ ↦ u.elim, fun u _ ↦ u.elim⟩⟩
    have hle : p.2.realize a < Mmax := by
      suffices h : ∀ (xs : List ℕ) (x : ℕ), x ∈ xs → x ≤ xs.foldr max 0 from
        Nat.lt_succ_of_le (h _ _ (List.mem_map_of_mem hp))
      intro xs x hx; induction xs with
      | nil => simp at hx
      | cons z zs ih =>
        rcases List.mem_cons.mp hx with rfl | hzs
        · exact le_max_left _ _
        · exact (ih hzs).trans (le_max_right _ _)
    omega
  | cons p₀ ps =>
    let geCond := BoundedFormula.listInf
      ((List.range p₀.1).map fun r ↦ ∼(p₀.2.equal (unarySuccLanguage.con r).term))
    let eqConds := BoundedFormula.listInf
      (allEqs.map fun p ↦ (succPow p.1 p₀.2).equal (succPow p₀.1 p.2))
    let neqConds := BoundedFormula.listInf
      (allNeqs.map fun p ↦ ∼((succPow p.1 p₀.2).equal (succPow p₀.1 p.2)))
    have hcon : ∀ (r : ℕ) (a : Fin m → ℕ),
        (unarySuccLanguage.con r).term.realize a = r := fun r _ ↦ by
      simp [Constants.term, Language.con]; rfl
    have hqf_res : (allFree ⊓ (geCond ⊓ (eqConds ⊓ neqConds))).IsQF :=
      hFreeQF.inf ((BoundedFormula.IsQF.listInf fun _ h ↦ by
          rw [List.mem_map] at h; obtain ⟨r, _, rfl⟩ := h
          exact (BoundedFormula.IsAtomic.equal _ _).isQF.not).inf
        ((BoundedFormula.IsQF.listInf fun _ h ↦ by
            rw [List.mem_map] at h; obtain ⟨p, _, rfl⟩ := h
            exact (BoundedFormula.IsAtomic.equal _ _).isQF).inf
          (BoundedFormula.IsQF.listInf fun _ h ↦ by
            rw [List.mem_map] at h; obtain ⟨p, _, rfl⟩ := h
            exact (BoundedFormula.IsAtomic.equal _ _).isQF.not)))
    refine ⟨allFree ⊓ (geCond ⊓ (eqConds ⊓ neqConds)), hqf_res, fun a ↦ ?_⟩
    rw [realize_inf_formula, realize_inf_formula, realize_inf_formula]
    constructor
    · rintro ⟨y, hy⟩; obtain ⟨hf, heq', hneq', _, _⟩ := (hmaster a y).mp hy
      have hy0 : y + p₀.1 = p₀.2.realize a := heq' p₀ (by rw [heq]; exact List.mem_cons_self)
      refine ⟨hf, ?_, ?_, ?_⟩
      · simp only [Formula.Realize, BoundedFormula.realize_listInf, List.mem_map,
          List.mem_range, geCond]; rintro _ ⟨r, hr, rfl⟩
        change Formula.Realize (∼(p₀.2.equal (unarySuccLanguage.con r).term)) a
        rw [realize_not_formula, realize_equal_formula, hcon r a]; omega
      · simp only [Formula.Realize, BoundedFormula.realize_listInf, List.mem_map, eqConds]
        rintro _ ⟨p, hp, rfl⟩; have hp' := heq' p hp
        change Formula.Realize ((succPow p.1 p₀.2).equal (succPow p₀.1 p.2)) a
        rw [realize_equal_formula, realize_succPow, realize_succPow]; omega
      · simp only [Formula.Realize, BoundedFormula.realize_listInf, List.mem_map, neqConds]
        rintro _ ⟨p, hp, rfl⟩; have hp' := hneq' p hp
        change Formula.Realize (∼((succPow p.1 p₀.2).equal (succPow p₀.1 p.2))) a
        rw [realize_not_formula, realize_equal_formula, realize_succPow, realize_succPow]; omega
    · rintro ⟨hf, hge, heq', hneq'⟩
      have hk0 : p₀.1 ≤ p₀.2.realize a := by
        by_contra hlt
        simp only [Formula.Realize, BoundedFormula.realize_listInf, List.mem_map,
          List.mem_range, geCond] at hge
        have hc := hge _ ⟨p₀.2.realize a, Nat.lt_of_not_ge hlt, rfl⟩
        change Formula.Realize
          (∼(p₀.2.equal (unarySuccLanguage.con (p₀.2.realize a)).term)) a at hc
        rw [realize_not_formula, realize_equal_formula, hcon _ a] at hc; exact hc rfl
      refine ⟨p₀.2.realize a - p₀.1,
        (hmaster a _).mpr ⟨hf, fun p hp ↦ ?_, fun p hp ↦ ?_, fun u _ ↦ u.elim, fun u _ ↦ u.elim⟩⟩
      · simp only [Formula.Realize, BoundedFormula.realize_listInf, List.mem_map, eqConds] at heq'
        have hpp := heq' _ ⟨p, hp, rfl⟩
        change Formula.Realize ((succPow p.1 p₀.2).equal (succPow p₀.1 p.2)) a at hpp
        rw [realize_equal_formula, realize_succPow, realize_succPow] at hpp; omega
      · simp only [Formula.Realize, BoundedFormula.realize_listInf,
          List.mem_map, neqConds] at hneq'
        have hpp := hneq' _ ⟨p, hp, rfl⟩
        change Formula.Realize (∼((succPow p.1 p₀.2).equal (succPow p₀.1 p.2))) a at hpp
        rw [realize_not_formula, realize_equal_formula, realize_succPow, realize_succPow] at hpp
        omega

/-- `(ℕ, Succ)` in `unarySuccLanguage` is mutually algebraic. -/
theorem Structure.isMutuallyAlgebraic_nat_succ :
    Structure.IsMutuallyAlgebraic unarySuccLanguage ℕ := by
  refine Structure.isMutuallyAlgebraic_of_qf_of_atomic (L := unarySuccLanguage) (M := ℕ)
    (fun n φ ↦ ?_) (fun n φ hφ ↦ succ_atom_isBC φ hφ)
  obtain ⟨ψ, hψqf, hψeq⟩ := exists_qf_of_elim_literal_conj (L := unarySuccLanguage[[ℕ]]) (M := ℕ)
    succ_elim_literal_conj n 0 φ
  refine ⟨ψ.relabel (Sum.elim _root_.id Fin.elim0), isQF_formula_relabel _ hψqf, fun a ↦ ?_⟩
  have hcomp : Sum.elim a (Fin.elim0 : Fin 0 → ℕ) = a ∘ Sum.elim _root_.id Fin.elim0 := by
    ext x; rcases x with i | j <;> [rfl; exact j.elim0]
  rw [Formula.realize_relabel, ← hcomp, ← hψeq a Fin.elim0]
  exact Eq.to_iff (congrArg (BoundedFormula.Realize φ a) (Subsingleton.elim _ _))

end BenchmarkNatSucc

section BenchmarkRatOrder

/-- `(ℚ, ≤)` in `Language.order` is not mutually algebraic. -/
theorem Structure.not_isMutuallyAlgebraic_rat_order :
    ¬ @Structure.IsMutuallyAlgebraic Language.order ℚ (Language.orderStructure ℚ) := by
  classical
  let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
  intro hMA
  let ltForm : Language.order[[ℚ]].Formula (Fin 2) :=
    ((Language.order.lhomWithConstants ℚ).onFormula
      (Language.leSymb.formula ![Term.var 0, Term.var 1])) ⊓ ∼((Term.var 0).equal (Term.var 1))
  have hlt : ∀ a : Fin 2 → ℚ, ltForm.Realize a ↔ a 0 < a 1 := fun a ↦ by
    simp only [ltForm, Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_not,
      Term.equal, BoundedFormula.realize_bdEqual, Term.realize_relabel, Term.realize_var,
      Sum.elim_inl, Function.comp_apply, LHom.onFormula, LHom.realize_onBoundedFormula,
      BoundedFormula.realize_rel, Relations.formula]
    exact lt_iff_le_and_ne.symm
  obtain ⟨ψ, hψeq, hψbc⟩ := hMA 2 ltForm
  have hstruct :
      ∀ {θ : Language.order[[ℚ]].Formula (Fin 2)},
        Formula.IsBooleanCombinationOfMutuallyAlgebraic ℚ θ →
        ∃ (colors : List (ℚ → Bool)) (K : ℕ) (bad : ℚ → Set ℚ),
          (∀ q, (bad q).encard ≤ K) ∧
          (∀ q r q' r', (∀ f ∈ colors, f q = f q' ∧ f r = f r') →
            r ∉ bad q → r' ∉ bad q' → (θ.Realize ![q, r] ↔ θ.Realize ![q', r'])) := by
    intro θ hθ; induction hθ with
    | @of_relabel m χ hχ ι =>
      match m, χ, hχ, ι with
      | 0, χ, _, ι =>
        refine ⟨[], 0, fun _ ↦ ∅, fun _ ↦ by simp, fun q r q' r' _ _ _ ↦ ?_⟩
        rw [Formula.realize_relabel, Formula.realize_relabel,
          Subsingleton.elim (![q, r] ∘ ⇑ι) Fin.elim0,
          Subsingleton.elim (![q', r'] ∘ ⇑ι) Fin.elim0]
      | 1, χ, _, ι =>
        refine ⟨[fun x ↦ decide (χ.Realize fun _ ↦ x)], 0, fun _ ↦ ∅, fun _ ↦ by simp,
          fun q r q' r' hc _ _ ↦ ?_⟩
        have hfg := hc _ List.mem_cons_self
        rw [Formula.realize_relabel, Formula.realize_relabel]
        rcases Formula.fin2_cases (ι 0) with h0 | h1
        · have e1 : ![q, r] ∘ ⇑ι = fun _ ↦ q := by
            ext j; rw [Fin.eq_zero j, Function.comp_apply, h0]; rfl
          have e2 : ![q', r'] ∘ ⇑ι = fun _ ↦ q' := by
            ext j; rw [Fin.eq_zero j, Function.comp_apply, h0]; rfl
          rw [e1, e2]; simpa using congrArg (· = true) hfg.1
        · have e1 : ![q, r] ∘ ⇑ι = fun _ ↦ r := by
            ext j; rw [Fin.eq_zero j, Function.comp_apply, h1]; rfl
          have e2 : ![q', r'] ∘ ⇑ι = fun _ ↦ r' := by
            ext j; rw [Fin.eq_zero j, Function.comp_apply, h1]; rfl
          rw [e1, e2]; simpa using congrArg (· = true) hfg.2
      | 2, χ, hχ, ι =>
        obtain ⟨k, hk⟩ := hχ
        have hk' := (Formula.isMutuallyAlgebraicWithBound_relabel_equiv
          (Equiv.ofBijective ι (Finite.injective_iff_bijective.mp ι.injective)) χ k).mpr hk
        refine ⟨[], k, fun q ↦ {r | (χ.relabel ι).Realize ![q, r]}, fun q ↦ ?_,
          fun q r q' r' _ h1 h2 ↦ iff_of_false h1 h2⟩
        have hS0 := hk' {0} ⟨0, rfl⟩ ⟨1, by simp⟩ (fun _ ↦ q)
        let injR : ℚ → (↥(({0} : Set (Fin 2))ᶜ) → ℚ) := fun r _ ↦ r
        have hinj : Function.Injective injR := fun _ _ h ↦ congrFun h ⟨1, by simp⟩
        rw [← hinj.encard_image]; refine (Set.encard_mono ?_).trans hS0
        rintro _ ⟨r, hr, rfl⟩
        have hEq : ![q, r] = Formula.patchTuple ({0} : Set (Fin 2)) (fun _ ↦ q) (injR r) := by
          ext i; rcases Formula.fin2_cases i with rfl | rfl <;> simp [injR]
        change (χ.relabel ι).Realize (Formula.patchTuple ({0} : Set (Fin 2)) (fun _ ↦ q) (injR r))
        rw [← hEq]; exact hr
      | k' + 3, _, _, ι =>
        have hle := Fintype.card_le_of_injective ι ι.injective
        simp only [Fintype.card_fin] at hle; omega
    | bot => exact ⟨[], 0, fun _ ↦ ∅, fun _ ↦ by simp, fun _ _ _ _ _ _ _ ↦ Iff.rfl⟩
    | imp _ _ ih₁ ih₂ =>
      obtain ⟨c₁, K₁, b₁, hb₁, he₁⟩ := ih₁; obtain ⟨c₂, K₂, b₂, hb₂, he₂⟩ := ih₂
      refine ⟨c₁ ++ c₂, K₁ + K₂, fun q ↦ b₁ q ∪ b₂ q, fun q ↦ ?_, fun q r q' r' hc h1 h2 ↦ ?_⟩
      · refine (Set.encard_union_le _ _).trans ?_; exact_mod_cast add_le_add (hb₁ q) (hb₂ q)
      · change (Formula.Realize _ ![q, r] → Formula.Realize _ ![q, r]) ↔
          (Formula.Realize _ ![q', r'] → Formula.Realize _ ![q', r'])
        rw [he₁ q r q' r' (fun f hf ↦ hc f (List.mem_append_left _ hf))
            (fun h ↦ h1 (Or.inl h)) (fun h ↦ h2 (Or.inl h)),
          he₂ q r q' r' (fun f hf ↦ hc f (List.mem_append_right _ hf))
            (fun h ↦ h1 (Or.inr h)) (fun h ↦ h2 (Or.inr h))]
  obtain ⟨colors, K, bad, hbad, hinv⟩ := hstruct hψbc
  let colMap : ℚ → (Fin colors.length → Bool) := fun q i ↦ colors.get i q
  have hRatInf : Infinite ℚ := Infinite.of_injective (Nat.cast : ℕ → ℚ) Nat.cast_injective
  obtain ⟨σ, hW_inf⟩ : ∃ σ, ({q : ℚ | colMap q = σ} : Set ℚ).Infinite := by
    by_contra hnone; push Not at hnone
    exact Set.infinite_univ (by
      rw [show (Set.univ : Set ℚ) = ⋃ σ, {q | colMap q = σ} by ext q; simp]
      exact Set.finite_iUnion hnone)
  obtain ⟨s, hsW, hscard⟩ := hW_inf.exists_subset_card_eq (K + 3)
  have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
  let a := s.min' hs_ne; let b := s.max' hs_ne
  have hcol_eq : ∀ x ∈ s, ∀ y ∈ s, ∀ f ∈ colors, f x = f y := fun x hx y hy f hf ↦ by
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hf
    exact (congrFun (hsW hx) i).trans (congrFun (hsW hy) i).symm
  have find_good : ∀ q : ℚ, ∃ r ∈ s, r ≠ q ∧ r ∉ bad q := fun q ↦ by
    by_contra hnone; push Not at hnone
    have hle : ((s.erase q).card : ℕ∞) ≤ K := by
      rw [← Set.encard_coe_eq_coe_finsetCard]
      exact (Set.encard_mono fun r hr ↦ by
        rw [Finset.mem_coe, Finset.mem_erase] at hr; exact hnone r hr.2 hr.1).trans (hbad q)
    have hcard_erase : K + 2 ≤ (s.erase q).card := by
      have := Finset.pred_card_le_card_erase (s := s) (a := q); omega
    have hle' : (K + 2 : ℕ) ≤ K := Nat.cast_le.mp ((Nat.cast_le.mpr hcard_erase).trans hle)
    omega
  obtain ⟨r₁, hr₁s, hr₁ne, hr₁bad⟩ := find_good a; obtain ⟨r₂, hr₂s, hr₂ne, hr₂bad⟩ := find_good b
  have h1 : ψ.Realize ![a, r₁] :=
    (hψeq ![a, r₁]).mp ((hlt ![a, r₁]).mpr (lt_of_le_of_ne (Finset.min'_le s r₁ hr₁s) hr₁ne.symm))
  have h2 : ¬ ψ.Realize ![b, r₂] := fun h ↦
    not_lt_of_gt (lt_of_le_of_ne (Finset.le_max' s r₂ hr₂s) hr₂ne)
      ((hlt ![b, r₂]).mp ((hψeq ![b, r₂]).mpr h))
  exact h2 ((hinv a r₁ b r₂
    (fun f hf ↦ ⟨hcol_eq a (Finset.min'_mem s hs_ne) b (Finset.max'_mem s hs_ne) f hf,
      hcol_eq r₁ hr₁s r₂ hr₂s f hf⟩) hr₁bad hr₂bad).mp h1)

end BenchmarkRatOrder

end PaperLib.FirstOrder.Language
