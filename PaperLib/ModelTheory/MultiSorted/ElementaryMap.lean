module

public import PaperLib.ModelTheory.MultiSorted.Preservation

/-!
# Multi-Sorted Elementary Equivalence, Elementary Embeddings, and the Tarski-Vaught Test

This module proves finite-support bound-variable factorization for multi-sorted terms and bounded
formulas without decidable equality on sorts, and develops elementary equivalence, elementary
embeddings, elementary substructures, and the multi-sorted Tarski-Vaught criterion allowing empty
sort carriers.

## Main declarations

- `FirstOrder.MSLanguage.BVar.sigmaEquivFin`,
  `FirstOrder.MSLanguage.MSTerm.exists_bvar_relabel`,
  `FirstOrder.MSLanguage.MSBoundedFormula.exists_bvar_relabelFree`: finite-support factorization
  through `BVar Δ`.
- `FirstOrder.MSLanguage.ElementarilyEquivalent`, `FirstOrder.MSLanguage.ElementaryEmbedding`,
  `FirstOrder.MSLanguage.ElementarySubstructure`: elementary equivalence, bundled elementary
  embeddings `M ↪ₑ[L] N`, and elementary substructures (together with the universe-polymorphic
  carrier witness `FirstOrder.MSLanguage.nontrivial_ulift_bool`).
- `FirstOrder.MSLanguage.ElementaryEmbedding.map_boundedFormula`,
  `FirstOrder.MSLanguage.Embedding.toElementaryOfExists`,
  `FirstOrder.MSLanguage.ElementarySubstructure.ofExists`: bounded-formula preservation and the
  multi-sorted Tarski-Vaught test.
-/

@[expose] public section

section FiniteSupportFactorization

/- Explicit universe variables parameterize symbol, sort, and variable universes. -/
universe u v w z₁ z₂ z₃

namespace FirstOrder.MSLanguage

open scoped FirstOrder.MSLanguage

variable {S : Type w}

/-- Composition of two variable relabelings on a multi-sorted term. -/
@[simp, grind =] lemma MSTerm.relabel_relabel {L : MSLanguage.{u, v, w} S}
    {α : S → Type z₁} {β : S → Type z₂} {γ : S → Type z₃}
    (g : ∀ ⦃s⦄, α s → β s) (h : ∀ ⦃s⦄, β s → γ s) {s : S} (t : L.MSTerm α s) :
    (t.relabel g).relabel h = t.relabel (fun ⦃_⦄ a ↦ h (g a)) := by
  induction t with
  | var => rfl
  | func _ _ ih => simp [ih]

namespace BVar

/-- Left embedding of `BVar Δ₁` into `BVar (Δ₁ ++ Δ₂)`. -/
def inlAppend : ∀ {Δ₁ Δ₂ : List S} {s : S}, BVar Δ₁ s → BVar (Δ₁ ++ Δ₂) s
  | _ :: _, _, _, .zero => .zero
  | _ :: _, _, _, .succ u => .succ (inlAppend u)

/-- Left embedding `inlAppend` maps `BVar.zero` to `BVar.zero`. -/
@[simp, grind =] lemma inlAppend_zero {s : S} {Δ₁ Δ₂ : List S} :
    inlAppend (Δ₁ := s :: Δ₁) (Δ₂ := Δ₂) BVar.zero = BVar.zero := rfl

/-- Left embedding `inlAppend` commutes with `BVar.succ`. -/
@[simp, grind =] lemma inlAppend_succ {s s' : S} {Δ₁ Δ₂ : List S} (u : BVar Δ₁ s) :
    inlAppend (Δ₁ := s' :: Δ₁) (Δ₂ := Δ₂) u.succ = (inlAppend u).succ := rfl

/-- Right embedding of `BVar Δ₂` into `BVar (Δ₁ ++ Δ₂)`. -/
def inrAppend : ∀ (Δ₁ : List S) {Δ₂ : List S} {s : S}, BVar Δ₂ s → BVar (Δ₁ ++ Δ₂) s
  | [], _, _, u => u
  | _ :: Δ₁, _, _, u => .succ (inrAppend Δ₁ u)

/-- Right embedding `inrAppend` over an empty prefix is the identity. -/
@[simp, grind =] lemma inrAppend_nil {Δ₂ : List S} {s : S} (u : BVar Δ₂ s) :
    inrAppend [] u = u := rfl

/-- Right embedding `inrAppend` over a cons prefix adds one `BVar.succ`. -/
@[simp, grind =] lemma inrAppend_cons (s' : S) (Δ₁ : List S) {Δ₂ : List S} {s : S}
    (u : BVar Δ₂ s) : inrAppend (s' :: Δ₁) u = (inrAppend Δ₁ u).succ := rfl

/-- Concatenation of valuations on `BVar Δ₁` and `BVar Δ₂` to `BVar (Δ₁ ++ Δ₂)`. -/
def appendVals {α : S → Type z₁} :
    ∀ {Δ₁ Δ₂ : List S}, (∀ s, BVar Δ₁ s → α s) → (∀ s, BVar Δ₂ s → α s) →
      ∀ s, BVar (Δ₁ ++ Δ₂) s → α s
  | [], _, _, v₂, s, u => v₂ s u
  | _ :: _, _, v₁, _, _, .zero => v₁ _ .zero
  | _ :: _, _, v₁, v₂, s, .succ u => appendVals (fun r w ↦ v₁ r (.succ w)) v₂ s u

/-- Concatenating with an empty left context yields the right valuation `v₂`. -/
@[simp, grind =] lemma appendVals_nil {α : S → Type z₁} {Δ₂ : List S}
    (v₁ : ∀ s, BVar ([] : List S) s → α s) (v₂ : ∀ s, BVar Δ₂ s → α s)
    (s : S) (u : BVar Δ₂ s) :
    appendVals v₁ v₂ s u = v₂ s u := rfl

/-- Evaluating `appendVals v₁ v₂` on `BVar.zero` recovers `v₁ s₀ BVar.zero`. -/
@[simp, grind =] lemma appendVals_zero {α : S → Type z₁} {s₀ : S} {Δ₁ Δ₂ : List S}
    (v₁ : ∀ s, BVar (s₀ :: Δ₁) s → α s) (v₂ : ∀ s, BVar Δ₂ s → α s) :
    appendVals v₁ v₂ s₀ BVar.zero = v₁ s₀ BVar.zero := rfl

/-- Evaluating `appendVals v₁ v₂` on `u.succ` shifts `v₁` by one step. -/
@[simp, grind =] lemma appendVals_succ {α : S → Type z₁} {s₀ : S} {Δ₁ Δ₂ : List S}
    (v₁ : ∀ s, BVar (s₀ :: Δ₁) s → α s) (v₂ : ∀ s, BVar Δ₂ s → α s)
    (s : S) (u : BVar (Δ₁ ++ Δ₂) s) :
    appendVals v₁ v₂ s u.succ = appendVals (fun r w ↦ v₁ r (.succ w)) v₂ s u := rfl

/-- Evaluating `appendVals v₁ v₂` on a left-embedded variable `inlAppend u` returns `v₁ s u`. -/
@[simp, grind =] lemma appendVals_inlAppend {α : S → Type z₁} {Δ₁ Δ₂ : List S}
    (v₁ : ∀ s, BVar Δ₁ s → α s) (v₂ : ∀ s, BVar Δ₂ s → α s) {s : S} (u : BVar Δ₁ s) :
    appendVals v₁ v₂ s (inlAppend u) = v₁ s u := by
  induction Δ₁ with
  | nil => cases u
  | cons _ _ ih => cases u with
    | zero => rfl
    | succ w => exact ih (fun r z ↦ v₁ r (.succ z)) w

/-- Evaluating `appendVals v₁ v₂` on a right-embedded variable `inrAppend Δ₁ u` returns `v₂ s u`. -/
@[simp, grind =] lemma appendVals_inrAppend {α : S → Type z₁} (Δ₁ : List S) {Δ₂ : List S}
    (v₁ : ∀ s, BVar Δ₁ s → α s) (v₂ : ∀ s, BVar Δ₂ s → α s) {s : S} (u : BVar Δ₂ s) :
    appendVals v₁ v₂ s (inrAppend Δ₁ u) = v₂ s u := by
  induction Δ₁ with
  | nil => rfl
  | cons _ Δ₁ ih => exact ih (fun r z ↦ v₁ r (.succ z))

/-- Maps a sigma bound variable `⟨s, u⟩ : Σ s, BVar Δ s` to its position in `Fin Δ.length`. -/
@[simp] def sigmaToFin : ∀ {Δ : List S}, (Σ s, BVar Δ s) → Fin Δ.length
  | _ :: _, ⟨_, .zero⟩ => 0
  | _ :: _, ⟨_, .succ w⟩ => (sigmaToFin ⟨_, w⟩).succ

/-- Maps an index `i : Fin Δ.length` to the corresponding `Σ s, BVar Δ s`. -/
@[simp] def finToSigma : ∀ (Δ : List S), Fin Δ.length → Σ s, BVar Δ s
  | [], i => i.elim0
  | t :: Δ, i => Fin.cases ⟨t, .zero⟩ (fun j ↦ ⟨(finToSigma Δ j).1, .succ (finToSigma Δ j).2⟩) i

/-- Canonical bijection `(Σ s, BVar Δ s) ≃ Fin Δ.length`. -/
@[simps] def sigmaEquivFin (Δ : List S) : (Σ s, BVar Δ s) ≃ Fin Δ.length where
  toFun := sigmaToFin
  invFun := finToSigma Δ
  left_inv := by
    induction Δ with
    | nil => rintro ⟨_, u⟩; cases u
    | cons _ Δ ih => rintro ⟨_, u⟩; cases u with
      | zero => rfl
      | succ w => rw [sigmaToFin, finToSigma, Fin.cases_succ, ih ⟨_, w⟩]
  right_inv := by
    induction Δ with
    | nil => intro i; exact i.elim0
    | cons _ Δ ih => exact Fin.cases rfl fun j ↦ by simp [ih j]

/-- The total space `Σ s, BVar Δ s` of bound variables in any context `Δ : List S` is finite. -/
instance instFiniteSigma (Δ : List S) : Finite (Σ s, BVar Δ s) :=
  Finite.of_equiv (Fin Δ.length) (sigmaEquivFin Δ).symm

end BVar

variable {L : MSLanguage.{u, v, w} S} {α : S → Type z₁}

/-- Any finite tuple of terms whose components factor through finite bound contexts admits a common
finite bound context `Δ` through which all components factor simultaneously. -/
lemma MSTerm.exists_bvar_relabel_tuple {Γ : List S} :
    ∀ (m : ℕ) (τ : Fin m → S) (us : ∀ i, L.MSTerm (fun r ↦ α r ⊕ BVar Γ r) (τ i)),
      (∀ i, ∃ (Δ : List S) (g : ∀ r, BVar Δ r → α r)
        (u₀ : L.MSTerm (fun r ↦ BVar Δ r ⊕ BVar Γ r) (τ i)),
        us i = u₀.relabel (fun ⦃r⦄ ↦ Sum.map (g r) id)) →
      ∃ (Δ : List S) (g : ∀ r, BVar Δ r → α r)
        (us₀ : ∀ i, L.MSTerm (fun r ↦ BVar Δ r ⊕ BVar Γ r) (τ i)),
        ∀ i, us i = (us₀ i).relabel (fun ⦃r⦄ ↦ Sum.map (g r) id)
  | 0, _, _, _ =>
    ⟨[], fun _ u ↦ BVar.elimNil u, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | m + 1, τ, us, hus => by
    obtain ⟨Δ₁, g₁, u₀, hu₀⟩ := hus 0
    obtain ⟨Δ₂, g₂, us₀, hus₀⟩ :=
      exists_bvar_relabel_tuple m (fun i ↦ τ i.succ) (fun i ↦ us i.succ) (fun i ↦ hus i.succ)
    refine ⟨Δ₁ ++ Δ₂, BVar.appendVals g₁ g₂,
      Fin.cases (u₀.relabel (fun ⦃_⦄ ↦ Sum.map BVar.inlAppend id))
        (fun i ↦ (us₀ i).relabel (fun ⦃_⦄ ↦ Sum.map (BVar.inrAppend Δ₁) id)),
      Fin.cases ?_ fun j ↦ ?_⟩
    · rw [hu₀]; simp only [Fin.cases_zero, MSTerm.relabel_relabel]
      congr 1; funext r x; cases x <;> simp
    · rw [hus₀ j]; simp only [Fin.cases_succ, MSTerm.relabel_relabel]
      congr 1; funext r x; cases x <;> simp

/-- Every term over `α ⊕ BVar Γ` factors via `MSTerm.relabel` through a finite sort context `Δ`. -/
theorem MSTerm.exists_bvar_relabel {Γ : List S} {s : S}
    (t : L.MSTerm (fun r ↦ α r ⊕ BVar Γ r) s) :
    ∃ (Δ : List S) (g : ∀ r, BVar Δ r → α r)
      (t₀ : L.MSTerm (fun r ↦ BVar Δ r ⊕ BVar Γ r) s),
      t = t₀.relabel (fun ⦃r⦄ ↦ Sum.map (g r) id) := by
  induction t with
  | @var s₀ x =>
    cases x with
    | inl a =>
      exact ⟨[s₀], fun _ u ↦ match u with | .zero => a, MSTerm.var (Sum.inl BVar.zero), rfl⟩
    | inr b =>
      exact ⟨[], fun _ u ↦ BVar.elimNil u, MSTerm.var (Sum.inr b), rfl⟩
  | @func n σ _ sym ts ih =>
    obtain ⟨Δ, g, ts₀, hts₀⟩ := MSTerm.exists_bvar_relabel_tuple n σ ts ih
    exact ⟨Δ, g, MSTerm.func sym ts₀, congrArg (MSTerm.func sym) (funext hts₀)⟩

/-- Lifting a free-variable map `Sum.map h id` under a binder leaves it unchanged. -/
lemma BVar.liftVarMap_sum_map_id {β₁ : S → Type z₁} {β₂ : S → Type z₂} {s₀ : S} {Ξ : List S}
    (h : ∀ ⦃r⦄, β₁ r → β₂ r) :
    BVar.liftVarMap (α := β₁) (β := β₂) (s₀ := s₀) (Γ := Ξ) (Δ := Ξ)
      (fun ⦃_⦄ ↦ Sum.map (fun a ↦ h a) id) =
      fun ⦃_⦄ ↦ Sum.map (fun a ↦ h a) id := by
  funext r x; rcases x with _ | (_ | _) <;> rfl

/-- Free-variable relabeling fixes `MSBoundedFormula.falsum`. -/
@[simp, grind =] lemma MSBoundedFormula.relabelFree_falsum {β : S → Type z₂}
    (g : ∀ ⦃r⦄, α r → β r) {Γ : List S} :
    (MSBoundedFormula.falsum : L.MSBoundedFormula α Γ).relabelFree g =
      MSBoundedFormula.falsum := rfl

/-- Free-variable relabeling distributes over term equality `MSBoundedFormula.equal`. -/
@[simp, grind =] lemma MSBoundedFormula.relabelFree_equal {β : S → Type z₂}
    (g : ∀ ⦃r⦄, α r → β r) {Γ : List S}
    {s : S} (t₁ t₂ : L.MSTerm (fun r ↦ α r ⊕ BVar Γ r) s) :
    (MSBoundedFormula.equal t₁ t₂).relabelFree g =
      MSBoundedFormula.equal (t₁.relabel fun ⦃_⦄ ↦ Sum.map (fun a ↦ g a) id)
        (t₂.relabel fun ⦃_⦄ ↦ Sum.map (fun a ↦ g a) id) := rfl

/-- Free-variable relabeling distributes over relation atoms `MSBoundedFormula.rel`. -/
@[simp, grind =] lemma MSBoundedFormula.relabelFree_rel {β : S → Type z₂}
    (g : ∀ ⦃r⦄, α r → β r) {Γ : List S}
    {n : ℕ} {σ : Fin n → S} (R : L.Relations n σ)
    (ts : ∀ i, L.MSTerm (fun r ↦ α r ⊕ BVar Γ r) (σ i)) :
    (MSBoundedFormula.rel R ts).relabelFree g =
      MSBoundedFormula.rel R (fun i ↦ (ts i).relabel fun ⦃_⦄ ↦ Sum.map (fun a ↦ g a) id) := rfl

/-- Free-variable relabeling commutes with universal quantification `MSBoundedFormula.all`. -/
@[simp, grind =] lemma MSBoundedFormula.relabelFree_all {β : S → Type z₂}
    (g : ∀ ⦃r⦄, α r → β r) {Γ : List S} (s₀ : S) (θ : L.MSBoundedFormula α (s₀ :: Γ)) :
    (θ.all s₀).relabelFree g = (θ.relabelFree g).all s₀ :=
  congrArg (MSBoundedFormula.all s₀)
    (congrArg (fun f ↦ θ.mapVars f) (BVar.liftVarMap_sum_map_id g))

/-- Free-variable relabeling distributes over implication `MSBoundedFormula.imp`. -/
@[simp, grind =] lemma MSBoundedFormula.relabelFree_imp {β : S → Type z₂}
    (g : ∀ ⦃r⦄, α r → β r) {Γ : List S} (φ₁ φ₂ : L.MSBoundedFormula α Γ) :
    (φ₁.imp φ₂).relabelFree g = (φ₁.relabelFree g).imp (φ₂.relabelFree g) := rfl

/-- Composition of two free-variable relabelings on a bounded formula. -/
@[simp, grind =] lemma MSBoundedFormula.relabelFree_relabelFree
    {β : S → Type z₂} {γ : S → Type z₃}
    (g : ∀ ⦃r⦄, α r → β r) (h : ∀ ⦃r⦄, β r → γ r) {Γ : List S}
    (φ : L.MSBoundedFormula α Γ) :
    (φ.relabelFree g).relabelFree h = φ.relabelFree (fun ⦃_⦄ a ↦ h (g a)) := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [relabelFree_equal, MSTerm.relabel_relabel]
    exact congrArg₂ MSBoundedFormula.equal
      (by congr 1; funext r x; cases x <;> rfl)
      (by congr 1; funext r x; cases x <;> rfl)
  | rel R ts =>
    simp only [relabelFree_rel, MSTerm.relabel_relabel]
    exact congrArg (MSBoundedFormula.rel R) (funext fun i ↦ by
      congr 1; funext r x; cases x <;> rfl)
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | all s₀ _ ih => simp [ih]

/-- Every bounded formula over `α` factors via `relabelFree` through `BVar Δ` for a finite sort
list `Δ : List S` (with zero `DecidableEq` assumptions). -/
theorem MSBoundedFormula.exists_bvar_relabelFree {Γ : List S} (φ : L.MSBoundedFormula α Γ) :
    ∃ (Δ : List S) (g : ∀ ⦃r⦄, BVar Δ r → α r) (φ₀ : L.MSBoundedFormula (BVar Δ) Γ),
      φ = φ₀.relabelFree g := by
  induction φ with
  | falsum => exact ⟨[], fun ⦃_⦄ u ↦ BVar.elimNil u, MSBoundedFormula.falsum, rfl⟩
  | equal t₁ t₂ =>
    obtain ⟨Δ₁, g₁, t₁₀, rfl⟩ := MSTerm.exists_bvar_relabel t₁
    obtain ⟨Δ₂, g₂, t₂₀, rfl⟩ := MSTerm.exists_bvar_relabel t₂
    refine ⟨Δ₁ ++ Δ₂, fun ⦃r⦄ u ↦ BVar.appendVals g₁ g₂ r u,
      MSBoundedFormula.equal (t₁₀.relabel (fun ⦃_⦄ ↦ Sum.map BVar.inlAppend id))
        (t₂₀.relabel (fun ⦃_⦄ ↦ Sum.map (BVar.inrAppend Δ₁) id)), ?_⟩
    simp only [relabelFree_equal, MSTerm.relabel_relabel]
    exact congrArg₂ MSBoundedFormula.equal
      (by congr 1; funext r x; cases x <;> simp)
      (by congr 1; funext r x; cases x <;> simp)
  | @rel _ n σ R ts =>
    obtain ⟨Δ, g, ts₀, hts₀⟩ :=
      MSTerm.exists_bvar_relabel_tuple n σ ts fun i ↦ MSTerm.exists_bvar_relabel (ts i)
    refine ⟨Δ, fun ⦃r⦄ u ↦ g r u, MSBoundedFormula.rel R ts₀, ?_⟩
    simp only [relabelFree_rel]
    exact congrArg (MSBoundedFormula.rel R) (funext hts₀)
  | imp φ₁ φ₂ ih₁ ih₂ =>
    obtain ⟨Δ₁, g₁, φ₁₀, rfl⟩ := ih₁
    obtain ⟨Δ₂, g₂, φ₂₀, rfl⟩ := ih₂
    refine ⟨Δ₁ ++ Δ₂, fun ⦃r⦄ u ↦ BVar.appendVals (fun _ w ↦ g₁ w) (fun _ w ↦ g₂ w) r u,
      MSBoundedFormula.imp (φ₁₀.relabelFree fun ⦃_⦄ ↦ BVar.inlAppend)
        (φ₂₀.relabelFree fun ⦃_⦄ ↦ BVar.inrAppend Δ₁), ?_⟩
    simp only [relabelFree_imp, relabelFree_relabelFree]
    have h1 : (fun ⦃r⦄ (u : BVar Δ₁ r) ↦
        BVar.appendVals (fun _ w ↦ g₁ w) (fun _ w ↦ g₂ w) r (BVar.inlAppend u)) = g₁ := by
      funext r u; simp
    have h2 : (fun ⦃r⦄ (u : BVar Δ₂ r) ↦
        BVar.appendVals (fun _ w ↦ g₁ w) (fun _ w ↦ g₂ w) r (BVar.inrAppend Δ₁ u)) = g₂ := by
      funext r u; simp
    rw [h1, h2]
  | all s₀ θ ih =>
    obtain ⟨Δ, g, θ₀, rfl⟩ := ih
    exact ⟨Δ, g, θ₀.all s₀, (relabelFree_all g s₀ θ₀).symm⟩

end FirstOrder.MSLanguage

end FiniteSupportFactorization

section ElementaryMapsAndSubstructures

/- Explicit universe variables parameterize symbol, sort, carrier, and variable universes. -/
universe u v w w₁ w₂ w₃ w₄ z₁

namespace FirstOrder

namespace MSLanguage

open scoped FirstOrder.MSLanguage

variable {S : Type w}

variable (L : MSLanguage.{u, v, w} S) (M : S → Type w₁) (N : S → Type w₂)
  [L.MSStructure M] [L.MSStructure N]

/-- Two multi-sorted `L`-structures are elementarily equivalent (`M ≅[L] N`) when they satisfy the
exact same `L`-sentences. -/
def ElementarilyEquivalent : Prop := L.completeTheory M = L.completeTheory N

@[inherit_doc FirstOrder.MSLanguage.ElementarilyEquivalent]
scoped[FirstOrder.MSLanguage] notation:50 (name := msElemEquivNotation)
  A " ≅[" L "] " B => FirstOrder.MSLanguage.ElementarilyEquivalent L A B

/-- An elementary embedding `M ↪ₑ[L] N` between multi-sorted `L`-structures is a family of maps
`∀ s, M s → N s` preserving and reflecting satisfaction of all formulas (allowing empty sorts). -/
@[ext] structure ElementaryEmbedding : Type (max u v w w₁ w₂) where
  /-- Underlying sort-indexed map `∀ s, M s → N s`. -/
  toFun : ∀ s, M s → N s
  /-- Preservation and reflection of formulas over all finite sort contexts `Δ : List S`. -/
  map_formula' : ∀ {Δ : List S} (φ : L.MSFormula (BVar Δ)) (v : ∀ s, BVar Δ s → M s),
    φ.Realize (fun s u ↦ toFun s (v s u)) ↔ φ.Realize v

@[inherit_doc FirstOrder.MSLanguage.ElementaryEmbedding]
scoped[FirstOrder.MSLanguage] notation:25 (name := msElemEmbeddingNotation)
  A " ↪ₑ[" L "] " B => FirstOrder.MSLanguage.ElementaryEmbedding L A B

variable {L M N} {P : S → Type w₃} [L.MSStructure P]

/-- Characterization of elementary equivalence `M ≅[L] N` as agreement on all `L`-sentences. -/
@[grind =] lemma elementarilyEquivalent_iff :
    (M ≅[L] N) ↔ ∀ φ : L.MSSentence, M ⊨ φ ↔ N ⊨ φ := by
  simp [ElementarilyEquivalent, Set.ext_iff]

/-- Elementary equivalence is reflexive. -/
@[refl] theorem ElementarilyEquivalent.refl : M ≅[L] M := rfl

/-- Elementary equivalence is symmetric. -/
@[symm] theorem ElementarilyEquivalent.symm (h : M ≅[L] N) : N ≅[L] M := Eq.symm h

/-- Elementary equivalence is transitive. -/
@[trans] theorem ElementarilyEquivalent.trans (h₁ : M ≅[L] N) (h₂ : N ≅[L] P) : M ≅[L] P :=
  Eq.trans h₁ h₂

/-- Isomorphic multi-sorted structures are elementarily equivalent. -/
theorem Equiv.elementarilyEquivalent (g : M ≃[L] N) : M ≅[L] N :=
  elementarilyEquivalent_iff.mpr g.realize_sentence

namespace ElementaryEmbedding

/- Global `CoeFun` instance on `ElementaryEmbedding L M N`. -/
/-- Coercion of an elementary embedding to `∀ s, M s → N s`. -/
instance instCoeFun : CoeFun (M ↪ₑ[L] N) (fun _ ↦ ∀ s, M s → N s) := ⟨ElementaryEmbedding.toFun⟩

/-- Evaluation of `ElementaryEmbedding.mk toFun h` on an element `x : M s`. -/
@[simp] lemma mk_apply (toFun : ∀ s, M s → N s)
    (h : ∀ {Δ : List S} (φ : L.MSFormula (BVar Δ)) (v : ∀ s, BVar Δ s → M s),
      φ.Realize (fun s u ↦ toFun s (v s u)) ↔ φ.Realize v)
    (s : S) (x : M s) :
    (ElementaryEmbedding.mk toFun h : M ↪ₑ[L] N) s x = toFun s x := rfl

/-- Elementary embeddings preserve and reflect all bounded formulas over arbitrary free-variable
families `α : S → Type z₁` and bound-variable contexts `Γ : List S` (allowing empty sorts). -/
@[simp] theorem map_boundedFormula (f : M ↪ₑ[L] N) {α : S → Type z₁} {Γ : List S}
    (φ : L.MSBoundedFormula α Γ) (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    φ.Realize (fun s a ↦ f s (v s a)) (fun ⦃s⦄ u ↦ f s (xs u)) ↔ φ.Realize v xs := by
  let ψ : L.MSFormula (fun s ↦ α s ⊕ BVar Γ s) := φ.mapVars (fun ⦃_⦄ x ↦ Sum.inl x)
  have h1 : ψ.Realize (fun s ↦ Sum.elim (v s) (@xs s)) ↔ φ.Realize v xs := by
    simp [ψ, MSFormula.realize_iff]
  have h2 : ψ.Realize (fun s ↦ Sum.elim (fun a ↦ f s (v s a)) (fun u ↦ f s (xs u))) ↔
      φ.Realize (fun s a ↦ f s (v s a)) (fun ⦃s⦄ u ↦ f s (xs u)) := by
    simp [ψ, MSFormula.realize_iff]
  rw [← h1, ← h2]
  obtain ⟨Δ, g, ψ₀, hψ₀⟩ := MSBoundedFormula.exists_bvar_relabelFree ψ
  rw [MSFormula.realize_iff, MSFormula.realize_iff, hψ₀,
    MSBoundedFormula.realize_relabelFree, MSBoundedFormula.realize_relabelFree]
  have hcomp : (fun s u ↦ Sum.elim (fun a ↦ f s (v s a)) (fun w ↦ f s (xs w)) (g u)) =
      fun s u ↦ f s (Sum.elim (v s) (@xs s) (g u)) := by
    funext s u; cases g u <;> rfl
  rw [hcomp]
  exact f.map_formula' ψ₀ (fun s u ↦ Sum.elim (v s) (@xs s) (g u))

/-- Elementary embeddings preserve and reflect satisfaction of `L`-formulas. -/
@[simp] theorem map_formula (f : M ↪ₑ[L] N) {α : S → Type z₁}
    (φ : L.MSFormula α) (v : ∀ s, α s → M s) :
    φ.Realize (fun s a ↦ f s (v s a)) ↔ φ.Realize v := by
  simpa [MSFormula.realize_iff, BVar.eq_elimNil (fun ⦃s⦄ u ↦ f s (BVar.elimNil u))] using
    f.map_boundedFormula φ v BVar.elimNil

/-- Elementary embeddings preserve and reflect satisfaction of `L`-sentences. -/
theorem map_sentence (f : M ↪ₑ[L] N) (φ : L.MSSentence) : M ⊨ φ ↔ N ⊨ φ := by
  have h := f.map_formula φ (fun _ ↦ Empty.elim)
  have hv : (fun s (a : Empty) ↦ f s (Empty.elim a)) = fun _ ↦ Empty.elim :=
    funext fun _ ↦ funext fun a ↦ a.elim
  rw [hv] at h
  exact h.symm

/-- The domain and codomain of an elementary embedding are elementarily equivalent. -/
theorem elementarilyEquivalent (f : M ↪ₑ[L] N) : M ≅[L] N :=
  elementarilyEquivalent_iff.mpr f.map_sentence

/-- Every elementary embedding is injective in every sort. -/
theorem injective (f : M ↪ₑ[L] N) (s : S) : Function.Injective (f s) := by
  intro x y hxy
  let φ : L.MSFormula (BVar [s, s]) :=
    .equal (.var (Sum.inl .zero)) (.var (Sum.inl (.succ .zero)))
  let v : ∀ r, BVar [s, s] r → M r := fun _ u ↦
    match u with
    | .zero => x
    | .succ .zero => y
  have h := (f.map_formula' φ v).mp
  simp only [φ, v, MSFormula.realize_iff, MSBoundedFormula.realize_equal, MSTerm.realize_var,
    Sum.elim_inl] at h
  exact h hxy

/-- Elementary embeddings commute with function symbol interpretations. -/
@[simp, grind =] theorem map_fun (f : M ↪ₑ[L] N) {n : ℕ} {σ : Fin n → S} {s : S}
    (sym : L.Functions n σ s) (x : ∀ i, M (σ i)) :
    f s (MSStructure.funMap sym x) = MSStructure.funMap sym (fun i ↦ f (σ i) (x i)) := by
  let φ : L.MSFormula (fun r ↦ BVar [s] r ⊕ IndexedVar σ r) :=
    .equal (.var (Sum.inl (Sum.inl BVar.zero)))
      (.func sym (fun i ↦ .var (Sum.inl (Sum.inr (.mk i)))))
  let v : ∀ r, (BVar [s] r ⊕ IndexedVar σ r) → M r := fun _ w ↦
    match w with
    | Sum.inl .zero => MSStructure.funMap sym x
    | Sum.inr (.mk i) => x i
  have h := (f.map_formula φ v).mpr
  rw [MSFormula.realize_iff, MSFormula.realize_iff] at h
  simp only [φ, v, MSBoundedFormula.realize_equal, MSTerm.realize_var, MSTerm.realize_func,
    Sum.elim_inl] at h
  exact h trivial

/-- Elementary embeddings preserve and reflect relation symbol interpretations. -/
@[simp] theorem map_rel (f : M ↪ₑ[L] N) {n : ℕ} {σ : Fin n → S}
    (r : L.Relations n σ) (x : ∀ i, M (σ i)) :
    (fun i ↦ f (σ i) (x i)) ∈ MSStructure.relMap r ↔ x ∈ MSStructure.relMap r := by
  let φ : L.MSFormula (IndexedVar σ) := .rel r (fun i ↦ .var (Sum.inl (.mk i)))
  let v : ∀ s, IndexedVar σ s → M s := fun _ w ↦ w.casesOn x
  simpa [φ, v, MSFormula.realize_iff] using f.map_formula φ v

/-- Underlying `L`-embedding of an elementary embedding. -/
def toEmbedding (f : M ↪ₑ[L] N) : M ↪[L] N where
  toEmbedding s := ⟨f s, f.injective s⟩
  map_fun' sym x := f.map_fun sym x
  map_rel' r x := f.map_rel r x

/-- Evaluation of `f.toEmbedding` on `x : M s`. -/
@[simp] lemma toEmbedding_apply (f : M ↪ₑ[L] N) (s : S) (x : M s) :
    f.toEmbedding s x = f s x := rfl

/-- Definitional unfolding of `ElementaryEmbedding.toEmbedding`. -/
lemma toEmbedding_def (f : M ↪ₑ[L] N) :
    f.toEmbedding = ⟨fun s ↦ ⟨f s, f.injective s⟩, f.map_fun, f.map_rel⟩ := rfl

/-- Underlying `L`-homomorphism of an elementary embedding. -/
def toHom (f : M ↪ₑ[L] N) : M →[L] N := f.toEmbedding.toHom

/-- Evaluation of `f.toHom` on `x : M s`. -/
@[simp] lemma toHom_apply (f : M ↪ₑ[L] N) (s : S) (x : M s) :
    f.toHom s x = f s x := rfl

/-- Definitional unfolding of `ElementaryEmbedding.toHom`. -/
lemma toHom_def (f : M ↪ₑ[L] N) : f.toHom = f.toEmbedding.toHom := rfl

variable (L M) in
/-- Identity elementary embedding on `M`. -/
protected def refl : M ↪ₑ[L] M := ⟨fun _ ↦ id, fun _ _ ↦ Iff.rfl⟩

/-- Evaluation of `ElementaryEmbedding.refl L M` on `x : M s`. -/
@[simp] lemma refl_apply (s : S) (x : M s) :
    ElementaryEmbedding.refl L M s x = x := rfl

/-- Definitional unfolding of `ElementaryEmbedding.refl`. -/
lemma refl_def : ElementaryEmbedding.refl L M = ⟨fun _ ↦ id, fun _ _ ↦ Iff.rfl⟩ := rfl

/-- Composition of elementary embeddings. -/
def comp (g : N ↪ₑ[L] P) (f : M ↪ₑ[L] N) : M ↪ₑ[L] P where
  toFun s x := g s (f s x)
  map_formula' φ v := (g.map_formula' φ (fun s u ↦ f s (v s u))).trans (f.map_formula' φ v)

/-- Evaluation of `g.comp f` on `x : M s`. -/
@[simp] lemma comp_apply (g : N ↪ₑ[L] P) (f : M ↪ₑ[L] N) (s : S) (x : M s) :
    g.comp f s x = g s (f s x) := rfl

/-- Definitional unfolding of `ElementaryEmbedding.comp`. -/
lemma comp_def (g : N ↪ₑ[L] P) (f : M ↪ₑ[L] N) :
    g.comp f = ⟨fun s x ↦ g s (f s x),
      fun φ v ↦ (g.map_formula' φ (fun s u ↦ f s (v s u))).trans (f.map_formula' φ v)⟩ := rfl

/-- Left identity law for composition of elementary embeddings. -/
@[simp, grind =] lemma refl_comp (f : M ↪ₑ[L] N) :
    (ElementaryEmbedding.refl L N).comp f = f := rfl

/-- Right identity law for composition of elementary embeddings. -/
@[simp, grind =] lemma comp_refl (f : M ↪ₑ[L] N) :
    f.comp (ElementaryEmbedding.refl L M) = f := rfl

/-- Associativity of composition of elementary embeddings. -/
@[simp, grind =] lemma comp_assoc {Q : S → Type w₄} [L.MSStructure Q]
    (h : P ↪ₑ[L] Q) (g : N ↪ₑ[L] P) (f : M ↪ₑ[L] N) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

end ElementaryEmbedding

/-- Every multi-sorted `L`-isomorphism is an elementary embedding. -/
def Equiv.toElementaryEmbedding (g : M ≃[L] N) : M ↪ₑ[L] N where
  toFun := g
  map_formula' φ v := by
    simpa [MSFormula.realize_iff, BVar.eq_elimNil (fun ⦃s⦄ u ↦ g s (BVar.elimNil u))] using
      g.realize_boundedFormula φ v BVar.elimNil

/-- Evaluation of `g.toElementaryEmbedding` on `x : M s`. -/
@[simp] lemma Equiv.toElementaryEmbedding_apply (g : M ≃[L] N) (s : S) (x : M s) :
    g.toElementaryEmbedding s x = g s x := rfl

/-- Underlying sort-indexed function of `g.toElementaryEmbedding`. -/
lemma Equiv.toElementaryEmbedding_toFun (g : M ≃[L] N) :
    (g.toElementaryEmbedding : ∀ s, M s → N s) = g := rfl

/-- **Multi-Sorted Tarski-Vaught Test**: an `L`-embedding `f : M ↪[L] N` is elementary whenever
every existential witness in `N` over parameters from `f(M)` can be found inside `f(M)` (allowing
empty sort carriers unconditionally). -/
def Embedding.toElementaryOfExists (f : M ↪[L] N)
    (htv : ∀ (s₀ : S) {Δ : List S} (φ : L.MSBoundedFormula (BVar Δ) [s₀])
      (v : ∀ s, BVar Δ s → M s),
      (∃ b : N s₀, φ.Realize (fun s u ↦ f s (v s u)) (BVar.cons b BVar.elimNil)) →
        ∃ a : M s₀, φ.Realize (fun s u ↦ f s (v s u)) (BVar.cons (f s₀ a) BVar.elimNil)) :
    M ↪ₑ[L] N where
  toFun := f
  map_formula' := by
    suffices ∀ {Δ Γ : List S} (φ : L.MSBoundedFormula (BVar Δ) Γ)
        (v : ∀ s, BVar Δ s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s),
        φ.Realize (fun s u ↦ f s (v s u)) (fun ⦃s⦄ u ↦ f s (xs u)) ↔ φ.Realize v xs from
      fun {Δ} φ v ↦ by
        simpa [MSFormula.realize_iff, BVar.eq_elimNil (fun ⦃s⦄ u ↦ f s (BVar.elimNil u))] using
          this φ v BVar.elimNil
    intro Δ Γ φ
    induction φ with
    | falsum => intro _ _; rfl
    | equal t₁ t₂ =>
      intro v xs
      exact f.realize_of_isQF (MSBoundedFormula.isAtomic_equal t₁ t₂).isQF v xs
    | rel R ts =>
      intro v xs
      exact f.realize_of_isQF (MSBoundedFormula.isAtomic_rel R ts).isQF v xs
    | imp _ _ ih₁ ih₂ => intro v xs; simp [ih₁ v xs, ih₂ v xs]
    | @all Γ' s₀ θ ih =>
      intro v xs
      simp only [MSBoundedFormula.realize_all]
      refine ⟨fun h a ↦ (ih v (BVar.cons a xs)).mp ?_, fun h b ↦ ?_⟩
      · rw [BVar.comp_cons (fun s x ↦ f s x) a xs]; exact h (f s₀ a)
      · by_contra hb
        let ψ : L.MSBoundedFormula (BVar (Γ' ++ Δ)) [s₀] :=
          (∼θ).mapVars fun ⦃_⦄ x ↦
            match x with
            | Sum.inl u => Sum.inl (BVar.inrAppend Γ' u)
            | Sum.inr .zero => Sum.inr .zero
            | Sum.inr (.succ w) => Sum.inl (BVar.inlAppend w)
        let w : ∀ s, BVar (Γ' ++ Δ) s → M s := BVar.appendVals (fun s u ↦ xs u) v
        have hψb : ψ.Realize (fun s u ↦ f s (w s u)) (BVar.cons b BVar.elimNil) := by
          rw [MSBoundedFormula.realize_mapVars]
          exact Eq.mp (congrArg₂ (MSBoundedFormula.Realize (M := N) (∼θ))
            (by funext r u; simp [w])
            (by funext r u; cases u with | zero => rfl | succ z => simp [w])) hb
        obtain ⟨a, ha⟩ := htv s₀ ψ w ⟨b, hψb⟩
        rw [MSBoundedFormula.realize_mapVars] at ha
        have ha' : (∼θ).Realize (fun s u ↦ f s (v s u))
            (BVar.cons (f s₀ a) (fun ⦃s⦄ u ↦ f s (xs u))) :=
          Eq.mp (congrArg₂ (MSBoundedFormula.Realize (M := N) (∼θ))
            (by funext r u; simp [w])
            (by funext r u; cases u with | zero => rfl | succ z => simp [w])) ha
        rw [MSBoundedFormula.realize_not, ← BVar.comp_cons (fun s x ↦ f s x) a xs,
          ih v (BVar.cons a xs)] at ha'
        exact ha' (h a)

/-- Evaluation of `f.toElementaryOfExists htv` on `x : M s`. -/
@[simp] lemma Embedding.toElementaryOfExists_apply (f : M ↪[L] N)
    (htv : ∀ (s₀ : S) {Δ : List S} (φ : L.MSBoundedFormula (BVar Δ) [s₀])
      (v : ∀ s, BVar Δ s → M s),
      (∃ b : N s₀, φ.Realize (fun s u ↦ f s (v s u)) (BVar.cons b BVar.elimNil)) →
        ∃ a : M s₀, φ.Realize (fun s u ↦ f s (v s u)) (BVar.cons (f s₀ a) BVar.elimNil))
    (s : S) (x : M s) :
    f.toElementaryOfExists htv s x = f s x := rfl

/-- Underlying sort-indexed function of `f.toElementaryOfExists htv`. -/
lemma Embedding.toElementaryOfExists_toFun (f : M ↪[L] N)
    (htv : ∀ (s₀ : S) {Δ : List S} (φ : L.MSBoundedFormula (BVar Δ) [s₀])
      (v : ∀ s, BVar Δ s → M s),
      (∃ b : N s₀, φ.Realize (fun s u ↦ f s (v s u)) (BVar.cons b BVar.elimNil)) →
        ∃ a : M s₀, φ.Realize (fun s u ↦ f s (v s u)) (BVar.cons (f s₀ a) BVar.elimNil)) :
    (f.toElementaryOfExists htv : ∀ s, M s → N s) = f := rfl

variable (L M) in
/-- An elementary substructure `S ≼[L] M` of a multi-sorted `L`-structure `M`. -/
@[ext] structure ElementarySubstructure extends L.Substructure M where
  /-- Inclusion of `toSubstructure.Carrier` into `M` preserves and reflects all formulas. -/
  isElementary' : ∀ {Δ : List S} (φ : L.MSFormula (BVar Δ))
    (v : ∀ s, BVar Δ s → toSubstructure.Carrier s),
    φ.Realize (fun s u ↦ (v s u).val) ↔ φ.Realize v

namespace ElementarySubstructure

/-- Underlying sort-indexed subtype carrier of an elementary substructure. -/
abbrev Carrier (A : L.ElementarySubstructure M) : S → Type w₁ := A.toSubstructure.Carrier

/-- The underlying substructure of `ElementarySubstructure.mk A h` is `A`. -/
@[simp] lemma mk_toSubstructure (A : L.Substructure M)
    (h : ∀ {Δ : List S} (φ : L.MSFormula (BVar Δ))
      (v : ∀ s, BVar Δ s → A.Carrier s),
      φ.Realize (fun s u ↦ (v s u).val) ↔ φ.Realize v) :
    (ElementarySubstructure.mk A h).toSubstructure = A := rfl

/-- Canonical elementary embedding `A.Carrier ↪ₑ[L] M` of an elementary substructure. -/
def subtype (A : L.ElementarySubstructure M) : A.Carrier ↪ₑ[L] M :=
  ⟨fun _ x ↦ x.val, A.isElementary'⟩

/-- Evaluation of `A.subtype` on `x : A.Carrier s`. -/
@[simp] lemma subtype_apply (A : L.ElementarySubstructure M) (s : S) (x : A.Carrier s) :
    A.subtype s x = x.val := rfl

/-- Definitional unfolding of `ElementarySubstructure.subtype`. -/
lemma subtype_def (A : L.ElementarySubstructure M) :
    A.subtype = ⟨fun _ x ↦ x.val, A.isElementary'⟩ := rfl

variable (L M) in
/-- The ambient structure `M` as the top elementary substructure of itself. -/
protected def top : L.ElementarySubstructure M where
  toSubstructure := ⊤
  isElementary' φ v := by
    have h := (Substructure.topEquiv L M).realize_boundedFormula φ v BVar.elimNil
    rwa [BVar.eq_elimNil (fun ⦃s⦄ u ↦ Substructure.topEquiv L M s (BVar.elimNil u))] at h

/-- The underlying substructure of `ElementarySubstructure.top L M` is `⊤`. -/
@[simp, grind =] lemma top_toSubstructure :
    (ElementarySubstructure.top L M).toSubstructure = ⊤ := rfl

/-- The carrier of `ElementarySubstructure.top L M` at sort `s` is `Set.univ`. -/
lemma top_carrier (s : S) :
    (ElementarySubstructure.top L M).carrier s = Set.univ :=
  Substructure.top_carrier s

/-- Inhabited instance witnessing `⊤` as the canonical elementary substructure of `M`. -/
instance instInhabited : Inhabited (L.ElementarySubstructure M) := ⟨ElementarySubstructure.top L M⟩

/-- Partial order on `ElementarySubstructure` by inclusion of underlying substructures. -/
instance instPartialOrder : PartialOrder (L.ElementarySubstructure M) :=
  PartialOrder.lift ElementarySubstructure.toSubstructure fun A B h ↦ by
    cases A; cases B; cases h; rfl

/-- Order characterization on `ElementarySubstructure`: `A ≤ B` iff
`A.toSubstructure ≤ B.toSubstructure`. -/
@[simp] lemma le_iff {A B : L.ElementarySubstructure M} :
    A ≤ B ↔ A.toSubstructure ≤ B.toSubstructure := Iff.rfl

/-- Construct an `ElementarySubstructure` via the Tarski-Vaught existential criterion. -/
def ofExists (A : L.Substructure M)
    (htv : ∀ (s₀ : S) {Δ : List S} (φ : L.MSBoundedFormula (BVar Δ) [s₀])
      (v : ∀ s, BVar Δ s → A.Carrier s),
      (∃ b : M s₀, φ.Realize (fun s u ↦ (v s u).val) (BVar.cons b BVar.elimNil)) →
        ∃ a ∈ A.carrier s₀, φ.Realize (fun s u ↦ (v s u).val) (BVar.cons a BVar.elimNil)) :
    L.ElementarySubstructure M where
  toSubstructure := A
  isElementary' :=
    (A.subtype.toElementaryOfExists fun s₀ {_} φ v hex ↦ by
      obtain ⟨a, haA, ha⟩ := htv s₀ φ v hex
      exact ⟨⟨a, haA⟩, ha⟩).map_formula'

/-- The underlying substructure of `ElementarySubstructure.ofExists A htv` is `A`. -/
@[simp, grind =] lemma ofExists_toSubstructure (A : L.Substructure M)
    (htv : ∀ (s₀ : S) {Δ : List S} (φ : L.MSBoundedFormula (BVar Δ) [s₀])
      (v : ∀ s, BVar Δ s → A.Carrier s),
      (∃ b : M s₀, φ.Realize (fun s u ↦ (v s u).val) (BVar.cons b BVar.elimNil)) →
        ∃ a ∈ A.carrier s₀, φ.Realize (fun s u ↦ (v s u).val) (BVar.cons a BVar.elimNil)) :
    (ofExists A htv).toSubstructure = A := rfl

/-- The sort-`s` carrier of `ElementarySubstructure.ofExists A htv` is `A.carrier s`. -/
lemma ofExists_carrier (A : L.Substructure M)
    (htv : ∀ (s₀ : S) {Δ : List S} (φ : L.MSBoundedFormula (BVar Δ) [s₀])
      (v : ∀ s, BVar Δ s → A.Carrier s),
      (∃ b : M s₀, φ.Realize (fun s u ↦ (v s u).val) (BVar.cons b BVar.elimNil)) →
        ∃ a ∈ A.carrier s₀, φ.Realize (fun s u ↦ (v s u).val) (BVar.cons a BVar.elimNil))
    (s : S) :
    (ofExists A htv).carrier s = A.carrier s := rfl

end ElementarySubstructure

/-- Universe-lifted `Bool` is nontrivial. -/
lemma nontrivial_ulift_bool : Nontrivial (ULift.{w₁} Bool) :=
  ⟨⟨ULift.up true, ULift.up false, fun h ↦ Bool.noConfusion (ULift.up.inj h)⟩⟩

@[instance_reducible]
private def constRelStructure (k : ℕ) :
    (binaryRelLang.{u, v, w} (ULift.{w} ℕ)).MSStructure (fun _ ↦ ULift.{w₁} ℕ) :=
  ⟨fun {_ _ _} f ↦ f.elim, fun {_ _} _ ↦ { x | ∀ i, x i = ULift.up k }⟩

private lemma constRelStructure_zero_ne_one :
    constRelStructure.{u, v, w, w₁} 0 ≠ constRelStructure.{u, v, w, w₁} 1 := fun heq ↦ by
  let L₀ := binaryRelLang.{u, v, w} (ULift.{w} ℕ)
  let M₀ : ULift.{w} ℕ → Type w₁ := fun _ ↦ ULift.{w₁} ℕ
  have hmem := congrArg (fun (st : L₀.MSStructure M₀) ↦
    (fun _ : Fin 2 ↦ ULift.up 0) ∈
      @MSStructure.relMap _ L₀ M₀ st 2 (fun _ ↦ ULift.up 0) ⟨PLift.up rfl⟩) heq
  have ht : (fun _ : Fin 2 ↦ ULift.up 0) ∈
      @MSStructure.relMap _ L₀ M₀ (constRelStructure 0) 2 (fun _ ↦ ULift.up 0)
        ⟨PLift.up rfl⟩ := fun _ ↦ rfl
  have hf : (fun _ : Fin 2 ↦ ULift.up 0) ∉
      @MSStructure.relMap _ L₀ M₀ (constRelStructure 1) 2 (fun _ ↦ ULift.up 0)
        ⟨PLift.up rfl⟩ :=
    fun h0 ↦ Nat.zero_ne_one (ULift.up.inj (h0 0))
  exact hf (Eq.mp hmem ht)

private def swapZeroEquiv (m : ℕ) : ULift.{w₁} ℕ ≃ ULift.{w₁} ℕ where
  toFun x := ULift.up (_root_.Equiv.swap 0 m x.down)
  invFun x := ULift.up (_root_.Equiv.swap 0 m x.down)
  left_inv x := ULift.ext (_root_.Equiv.swap_apply_self 0 m x.down)
  right_inv x := ULift.ext (_root_.Equiv.swap_apply_self 0 m x.down)

private def constRelZeroEquivOne :
    @Equiv (ULift.{w} ℕ) (binaryRelLang.{u, v, w} (ULift.{w} ℕ))
      (fun _ ↦ ULift.{w₁} ℕ) (fun _ ↦ ULift.{w₁} ℕ)
      (constRelStructure 0) (constRelStructure 1) :=
  @Equiv.mk (ULift.{w} ℕ) (binaryRelLang.{u, v, w} (ULift.{w} ℕ))
    (fun _ ↦ ULift.{w₁} ℕ) (fun _ ↦ ULift.{w₁} ℕ)
    (constRelStructure 0) (constRelStructure 1)
    (fun _ ↦ swapZeroEquiv 1)
    (fun {_ _ _} f _ ↦ f.elim)
    (fun {_ _} _ x ↦
      ⟨fun hx i ↦ by
          have h : _root_.Equiv.swap 0 1 (x i).down = 1 := ULift.up.inj (hx i)
          have h' := _root_.Equiv.swap_apply_self 0 1 (x i).down
          rw [h, _root_.Equiv.swap_apply_right] at h'
          exact ULift.ext h'.symm,
        fun hx i ↦ by
          have hxi : (x i).down = 0 := congrArg ULift.down (hx i)
          exact congrArg ULift.up
            ((congrArg (_root_.Equiv.swap 0 1) hxi).trans
              (_root_.Equiv.swap_apply_left 0 1))⟩)

private def posNatSubstructure {L₀ : MSLanguage.{u, v, w} (ULift.{w} ℕ)}
    [L₀.MSStructure (fun _ ↦ ULift.{w₁} ℕ)]
    (hrel : L₀.IsRelational) : L₀.Substructure (fun _ ↦ ULift.{w₁} ℕ) where
  carrier _ := { x | 1 ≤ x.down }
  fun_mem {n σ s} f _ _ := (hrel n σ s).elim f

private lemma mem_posNatSubstructure {L₀ : MSLanguage.{u, v, w} (ULift.{w} ℕ)}
    [L₀.MSStructure (fun _ ↦ ULift.{w₁} ℕ)]
    (hrel : L₀.IsRelational) {s : ULift.{w} ℕ} {x : ULift.{w₁} ℕ} :
    x ∈ (posNatSubstructure.{u, v, w, w₁} (L₀ := L₀) hrel).carrier s ↔ 1 ≤ x.down := Iff.rfl

private lemma nontrivial_posNatCarrier {L₀ : MSLanguage.{u, v, w} (ULift.{w} ℕ)}
    [L₀.MSStructure (fun _ ↦ ULift.{w₁} ℕ)]
    (hrel : L₀.IsRelational) (s : ULift.{w} ℕ) :
    Nontrivial ((posNatSubstructure.{u, v, w, w₁} (L₀ := L₀) hrel).Carrier s) :=
  ⟨⟨⟨ULift.up 1, Nat.le_refl 1⟩, ⟨ULift.up 2, Nat.succ_le_succ (Nat.zero_le 1)⟩,
    fun h ↦ by cases ULift.up.inj (Subtype.ext_iff.mp h)⟩⟩

/-- Positive witness for `ElementarilyEquivalent` between two distinct structures on a nontrivial
sort-indexed arithmetic carrier family `ULift ℕ`. -/
theorem exists_elementarilyEquivalent :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (M : S → Type w₁) (_ : ∀ s, Nontrivial (M s))
      (instM instN : L.MSStructure M) (_ : instM ≠ instN),
      @ElementarilyEquivalent _ L M M instM instN :=
  ⟨ULift.{w} ℕ, nontrivial_ulift_nat, binaryRelLang.{u, v, w} _, fun _ ↦ ULift.{w₁} ℕ,
    fun _ ↦ nontrivial_ulift_nat, constRelStructure 0, constRelStructure 1,
    constRelStructure_zero_ne_one,
    @Equiv.elementarilyEquivalent _ _ _ _ (constRelStructure 0) (constRelStructure 1)
      constRelZeroEquivOne⟩

/-- Negative witness for `ElementarilyEquivalent` on nontrivial arithmetic carriers `ULift ℕ`:
full vs empty binary relation interpretations are not elementarily equivalent. -/
theorem exists_not_elementarilyEquivalent :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (M N : S → Type w₁) (_ : ∀ s, Nontrivial (M s)) (_ : ∀ s, Nontrivial (N s))
      (_ : L.MSStructure M) (_ : L.MSStructure N), ¬ (M ≅[L] N) := by
  let S₀ := ULift.{w} ℕ
  let L₀ := binaryRelLang.{u, v, w} S₀
  let M₀ : S₀ → Type w₁ := fun _ ↦ ULift.{w₁} ℕ
  let instM : L₀.MSStructure M₀ := ⟨fun {_ _ _} f ↦ f.elim, fun {_ _} _ ↦ Set.univ⟩
  let instN : L₀.MSStructure M₀ := ⟨fun {_ _ _} f ↦ f.elim, fun {_ _} _ ↦ ∅⟩
  refine ⟨S₀, nontrivial_ulift_nat, L₀, M₀, M₀, fun _ ↦ nontrivial_ulift_nat,
    fun _ ↦ nontrivial_ulift_nat, instM, instN, fun h ↦ ?_⟩
  let s₀ : S₀ := ULift.up 0
  let R₀ : L₀.Relations 2 (fun _ ↦ s₀) := ⟨PLift.up rfl⟩
  let φ : L₀.MSSentence :=
    (MSBoundedFormula.rel (L := L₀) (α := fun _ ↦ Empty) (Γ := [s₀])
      (σ := fun _ ↦ s₀) R₀ (fun _ ↦ .var (Sum.inr .zero))).all s₀
  have hM : @MSSentence.Realize _ L₀ M₀ instM φ := fun _ ↦ trivial
  have hN : ¬ @MSSentence.Realize _ L₀ M₀ instN φ := fun h' ↦ h' (ULift.up 0)
  exact hN ((@elementarilyEquivalent_iff _ L₀ M₀ M₀ instM instN).mp h φ |>.mp hM)

/-- Positive witness for `ElementaryEmbedding`: non-identity elementary embedding on `ULift ℕ`
swapping `0` and `1` across distinct multi-sorted structures. -/
theorem exists_elementaryEmbedding :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (M : S → Type w₁) (_ : ∀ s, Nontrivial (M s))
      (instM instN : L.MSStructure M) (_ : instM ≠ instN)
      (f : @ElementaryEmbedding _ L M M instM instN),
      ∀ s, f s ≠ id := by
  let f := @Equiv.toElementaryEmbedding _ _ _ _
    (constRelStructure.{u, v, w, w₁} 0) (constRelStructure.{u, v, w, w₁} 1)
    constRelZeroEquivOne
  refine ⟨ULift.{w} ℕ, nontrivial_ulift_nat, binaryRelLang.{u, v, w} _, fun _ ↦ ULift.{w₁} ℕ,
    fun _ ↦ nontrivial_ulift_nat, constRelStructure 0, constRelStructure 1,
    constRelStructure_zero_ne_one, f, fun s hs ↦ ?_⟩
  have h0 : f s (ULift.up 0) = ULift.up 0 := congrFun hs (ULift.up 0)
  have h1 : f s (ULift.up 0) = ULift.up 1 :=
    congrArg ULift.up (_root_.Equiv.swap_apply_left 0 1)
  exact Nat.one_ne_zero (ULift.up.inj (h1.symm.trans h0))

/-- Non-tautology witness for `ElementaryEmbedding`: two structures on `ULift ℕ` with full vs
empty binary relations admit no `ElementaryEmbedding` between them. -/
theorem exists_isEmpty_elementaryEmbedding :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (M N : S → Type w₁) (_ : ∀ s, Nontrivial (M s)) (_ : ∀ s, Nontrivial (N s))
      (_ : L.MSStructure M) (_ : L.MSStructure N), IsEmpty (M ↪ₑ[L] N) := by
  obtain ⟨S₀, hS₀, L₀, M₀, N₀, hM₀, hN₀, instM, instN, hnot⟩ :=
    exists_not_elementarilyEquivalent.{u, v, w, w₁}
  exact ⟨S₀, hS₀, L₀, M₀, N₀, hM₀, hN₀, instM, instN,
    ⟨fun f ↦ hnot (@ElementaryEmbedding.elementarilyEquivalent _ L₀ M₀ N₀ instM instN f)⟩⟩

/-- Positive witness for `ElementarySubstructure`: a proper (`E ≠ ⊤`), nontrivial elementary
substructure of a pure-equality multi-sorted structure on `ULift ℕ` via Tarski-Vaught. -/
theorem exists_proper_elementarySubstructure :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (M : S → Type w₁) (_ : ∀ s, Nontrivial (M s)) (_ : L.MSStructure M)
      (E : L.ElementarySubstructure M) (_ : ∀ s, Nontrivial (E.Carrier s)),
      E ≠ ElementarySubstructure.top L M := by
  let S₀ := ULift.{w} ℕ
  let L₀ := MSLanguage.empty.{u, v, w} S₀
  let M₀ : S₀ → Type w₁ := fun _ ↦ ULift.{w₁} ℕ
  let instM : L₀.MSStructure M₀ := ⟨fun {_ _ _} f ↦ f.elim, fun {_ _} r ↦ r.elim⟩
  let hrel : L₀.IsRelational := fun _ _ _ ↦ ⟨PEmpty.elim⟩
  let A : @Substructure S₀ L₀ M₀ instM :=
    @posNatSubstructure.{u, v, w, w₁} L₀ instM hrel
  have htv : ∀ (s₀ : S₀) {Δ : List S₀} (φ : L₀.MSBoundedFormula (BVar Δ) [s₀])
      (v : ∀ s, BVar Δ s → A.Carrier s),
      (∃ b : M₀ s₀, @MSBoundedFormula.Realize S₀ L₀ M₀ instM _ _ φ
        (fun s u ↦ (v s u).val) (BVar.cons (M := M₀) b BVar.elimNil)) →
        ∃ a ∈ A.carrier s₀, @MSBoundedFormula.Realize S₀ L₀ M₀ instM _ _ φ
          (fun s u ↦ (v s u).val) (BVar.cons (M := M₀) a BVar.elimNil) := by
    intro s₀ Δ φ v ⟨b, hb⟩
    by_cases hbA : b ∈ A.carrier s₀
    · exact ⟨b, hbA, hb⟩
    · have hb0 : b = ULift.up 0 := by
        have hnotpos : ¬ 1 ≤ b.down := fun hge ↦
          hbA ((@mem_posNatSubstructure.{u, v, w, w₁} L₀ instM hrel s₀ b).mpr hge)
        exact ULift.ext (Nat.eq_zero_of_not_pos hnotpos)
      let valDown : (Σ s, BVar Δ s) → ℕ := fun p ↦ (v p.1 p.2).val.down
      let B : Finset ℕ := Finset.univ.image fun i : Fin Δ.length ↦ valDown (BVar.finToSigma Δ i)
      let m : ℕ := B.sup id + 1
      have hm_pos : 1 ≤ m := Nat.le_add_left 1 _
      have hm_not_mem : ∀ (r : S₀) (u : BVar Δ r), (v r u).val ≠ ULift.up m := by
        intro r u hvu
        have hmem : m ∈ B := by
          refine Finset.mem_image.mpr ⟨BVar.sigmaToFin ⟨r, u⟩, Finset.mem_univ _, ?_⟩
          have heq : BVar.finToSigma Δ (BVar.sigmaToFin ⟨r, u⟩) = ⟨r, u⟩ :=
            (BVar.sigmaEquivFin Δ).left_inv ⟨r, u⟩
          rw [congrArg valDown heq]
          exact congrArg ULift.down hvu
        exact Nat.lt_irrefl m (Nat.lt_succ_of_le (Finset.le_sup (f := id) hmem))
      let g : @Equiv S₀ L₀ M₀ M₀ instM instM :=
        @Equiv.mk S₀ L₀ M₀ M₀ instM instM
          (fun _ ↦ swapZeroEquiv m) (fun f _ ↦ f.elim) (fun r _ ↦ r.elim)
      have hgv : (fun s u ↦ g s (v s u).val) = fun s u ↦ (v s u).val := by
        funext r u
        have hge : 1 ≤ (v r u).val.down :=
          (@mem_posNatSubstructure.{u, v, w, w₁} L₀ instM hrel r (v r u).val).mp (v r u).property
        have h0 : (v r u).val.down ≠ 0 := by omega
        have hm : (v r u).val.down ≠ m := fun heq ↦ hm_not_mem r u (ULift.ext heq)
        exact congrArg ULift.up (_root_.Equiv.swap_apply_of_ne_of_ne h0 hm)
      have hgb : (fun ⦃s⦄ (u : BVar [s₀] s) ↦ g s (BVar.cons (M := M₀) b BVar.elimNil u)) =
          BVar.cons (M := M₀) (ULift.up m) BVar.elimNil := by
        funext r u; cases u with
        | zero =>
          rw [BVar.cons_zero, BVar.cons_zero, hb0]
          exact congrArg ULift.up (_root_.Equiv.swap_apply_left 0 m)
        | succ w => cases w
      have hreal := (@Equiv.realize_boundedFormula S₀ L₀ M₀ M₀ instM instM _ g _ φ
        (fun s u ↦ (v s u).val) (BVar.cons (M := M₀) b BVar.elimNil)).mpr hb
      rw [hgv, hgb] at hreal
      exact ⟨ULift.up m,
        (@mem_posNatSubstructure.{u, v, w, w₁} L₀ instM hrel s₀ (ULift.up m)).mpr hm_pos, hreal⟩
  let E : @ElementarySubstructure S₀ L₀ M₀ instM :=
    @ElementarySubstructure.ofExists S₀ L₀ M₀ instM A htv
  have hE_ne_top : E ≠ @ElementarySubstructure.top S₀ L₀ M₀ instM := fun htop ↦ by
    have hmem : ULift.up 0 ∈ E.carrier (ULift.up 0) := by
      rw [htop]
      exact (@Substructure.top_carrier S₀ L₀ M₀ instM (ULift.up 0)).symm ▸ trivial
    have hge : 1 ≤ (0 : ℕ) :=
      (@mem_posNatSubstructure.{u, v, w, w₁} L₀ instM hrel (ULift.up 0) (ULift.up 0)).mp hmem
    exact Nat.not_succ_le_zero 0 hge
  exact ⟨S₀, nontrivial_ulift_nat, L₀, M₀, fun _ ↦ nontrivial_ulift_nat,
    instM, E, @nontrivial_posNatCarrier.{u, v, w, w₁} L₀ instM hrel, hE_ne_top⟩

/-- Non-tautology witness for `ElementarySubstructure`: a nontrivial substructure `A ⊆ M` on
`ULift ℕ` whose inclusion fails to be elementary. -/
theorem exists_substructure_not_elementary :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (M : S → Type w₁) (_ : ∀ s, Nontrivial (M s)) (_ : L.MSStructure M)
      (A : L.Substructure M) (_ : ∀ s, Nontrivial (A.Carrier s)),
      ¬ ∃ E : L.ElementarySubstructure M, E.toSubstructure = A := by
  let S₀ := ULift.{w} ℕ
  let L₀ := binaryRelLang.{u, v, w} S₀
  let M₀ : S₀ → Type w₁ := fun _ ↦ ULift.{w₁} ℕ
  let instM : L₀.MSStructure M₀ := constRelStructure 0
  let hrel : L₀.IsRelational := fun _ _ _ ↦ ⟨PEmpty.elim⟩
  let A : @Substructure S₀ L₀ M₀ instM :=
    @posNatSubstructure.{u, v, w, w₁} L₀ instM hrel
  refine ⟨S₀, nontrivial_ulift_nat, L₀, M₀, fun _ ↦ nontrivial_ulift_nat,
    instM, A, @nontrivial_posNatCarrier.{u, v, w, w₁} L₀ instM hrel, ?_⟩
  rintro ⟨E, hEA⟩
  let s₀ : S₀ := ULift.up 0
  let R₀ : L₀.Relations 2 (fun _ ↦ s₀) := ⟨PLift.up rfl⟩
  let φ : L₀.MSFormula (BVar []) :=
    (MSBoundedFormula.rel (L := L₀) (α := BVar []) (Γ := [s₀])
      (σ := fun _ ↦ s₀) R₀ (fun _ ↦ .var (Sum.inr .zero))).ex s₀
  have hM : @MSFormula.Realize S₀ L₀ M₀ instM _ φ (fun _ u ↦ BVar.elimNil u) := by
    rw [@MSFormula.realize_iff S₀ L₀ M₀ instM, @MSBoundedFormula.realize_ex S₀ L₀ M₀ instM]
    refine ⟨ULift.up 0, ?_⟩
    rw [@MSBoundedFormula.realize_rel S₀ L₀ M₀ instM]
    intro i; rfl
  let instE : L₀.MSStructure E.Carrier :=
    @Substructure.instMSStructureCarrier S₀ L₀ M₀ instM E.toSubstructure
  have hE_not : ¬ @MSFormula.Realize S₀ L₀ E.Carrier instE _ φ (fun _ u ↦ BVar.elimNil u) := by
    rw [@MSFormula.realize_iff S₀ L₀ E.Carrier instE,
      @MSBoundedFormula.realize_ex S₀ L₀ E.Carrier instE]
    rintro ⟨a, ha⟩
    rw [@MSBoundedFormula.realize_rel S₀ L₀ E.Carrier instE] at ha
    have ha0 : a.val = ULift.up 0 := ha 0
    have hmem : a.val ∈ A.carrier s₀ :=
        Eq.mp (congrArg (fun B ↦ a.val ∈ B.carrier s₀) hEA) a.property
    rw [ha0] at hmem
    have hge : 1 ≤ (0 : ℕ) :=
      (@mem_posNatSubstructure.{u, v, w, w₁} L₀ instM hrel s₀ (ULift.up 0)).mp hmem
    exact Nat.not_succ_le_zero 0 hge
  have helem := E.isElementary' φ (fun _ u ↦ BVar.elimNil u)
  have hv : (fun s (u : BVar [] s) ↦ (BVar.elimNil (M := E.Carrier) u).val) =
      fun _ u ↦ BVar.elimNil u :=
    funext fun _ ↦ funext fun u ↦ nomatch u
  rw [hv] at helem
  exact hE_not (helem.mp hM)

end MSLanguage

end FirstOrder

end ElementaryMapsAndSubstructures
