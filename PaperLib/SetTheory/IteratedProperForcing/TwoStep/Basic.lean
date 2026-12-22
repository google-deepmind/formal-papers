module

public import PaperLib.SetTheory.Forcing.ChainCondition

/-!
# Fibered Forcing Families, Two-Step Iterations, and Generic Fibers

This module defines contravariant fibered forcing families `Forcing.FiberedForcing P Q`, their
antichain-mixing, forced chain-condition, and chain-bound properties, the two-step iterated
forcing poset `Forcing.TwoStep F` (`P * Q`) with its canonical base embedding `TwoStep.inl` and
constant-fiber isomorphism `TwoStep.constOrderIso`, and the generic fiber preorder
`Forcing.GenericFiber F G` (`Q / G`) over an order filter `G : Order.PFilter P`.

## Main declarations

- `Forcing.FiberedForcing`, `Forcing.FiberedForcing.const`,
  `Forcing.FiberedForcing.HasAntichainMixing`, `Forcing.FiberedForcing.HasForcedChainCondition`,
  `Forcing.FiberedForcing.HasOmegaChainBounds`, `Forcing.FiberedForcing.HasChainBoundsBelow`
- `Forcing.TwoStep`, `Forcing.TwoStep.instPreorder`, `Forcing.TwoStep.instOrderTop`,
  `Forcing.TwoStep.inl`, `Forcing.TwoStep.inl_le_inl_iff`, `Forcing.TwoStep.compat_inl_iff`,
  `Forcing.TwoStep.compat_inl_of_le_fst`, `Forcing.TwoStep.constOrderIso`
- `Forcing.GenericFiber`, `Forcing.GenericFiber.mkQuot`, `Forcing.GenericFiber.instPreorder`,
  `Forcing.GenericFiber.instOrderTop`
-/

@[expose] public section

open scoped Cardinal Ordinal

universe u v

namespace Forcing

/-! ### Fibered forcing families and the two-step iteration `TwoStep F` -/

/-- Contravariant fibered forcing family over `(P, ≤)`, assigning to each `p : P` a fiber preorder
`(Q p, ≤, ⊤)` and monotone restrictions `res : p' ≤ p → Q p →o Q p'` preserving identities,
composition, and `⊤`. -/
@[ext]
structure FiberedForcing (P : Type u) [Preorder P] (Q : P → Type v)
    [∀ p, Preorder (Q p)] [∀ p, OrderTop (Q p)] where
  /-- Contravariant monotone restriction map along a base strengthening `p' ≤ p`. -/
  res : ∀ ⦃p' p : P⦄, p' ≤ p → Q p →o Q p'
  /-- Identity law `res le_rfl x = x`. -/
  res_refl : ∀ (p : P) (x : Q p), res (le_refl p) x = x
  /-- Contravariant functoriality `res h₂ (res h₁ x) = res (h₂.trans h₁) x`. -/
  res_trans : ∀ {p'' p' p : P} (h₂ : p'' ≤ p') (h₁ : p' ≤ p) (x : Q p),
    res h₂ (res h₁ x) = res (h₂.trans h₁) x
  /-- Preservation of greatest elements `res h ⊤ = ⊤`. -/
  res_top : ∀ {p' p : P} (h : p' ≤ p), res h ⊤ = ⊤

attribute [simp, grind =] FiberedForcing.res_refl FiberedForcing.res_trans FiberedForcing.res_top

namespace FiberedForcing
section Basic
variable {P : Type u} [Preorder P] {Q : P → Type v}
  [∀ p, Preorder (Q p)] [∀ p, OrderTop (Q p)] (F : FiberedForcing P Q)

/-- **Antichain Mixing**: for every `p : P`, `x : Q p`, forcing antichain `A ⊆ {a | a ≤ p}`, and
family `y : ∀ a : A, Q a.1` with `y a ≤ F.res _ x`, some `z ≤ x` in `Q p` restricts to `y a` up to
mutual inequality on every `a ∈ A`. -/
def HasAntichainMixing : Prop :=
  ∀ (p : P) (x : Q p) (A : Set P) (hA : ∀ a ∈ A, a ≤ p), IsAntichain Compat A →
    ∀ y : ∀ a : A, Q a.val, (∀ a : A, y a ≤ F.res (hA a.val a.property) x) →
      ∃ z : Q p, z ≤ x ∧ ∀ a : A, F.res (hA a.val a.property) z ≤ y a ∧
          y a ≤ F.res (hA a.val a.property) z

theorem hasAntichainMixing_def : F.HasAntichainMixing =
    ∀ (p : P) (x : Q p) (A : Set P) (hA : ∀ a ∈ A, a ≤ p), IsAntichain Compat A →
      ∀ y : ∀ a : A, Q a.val, (∀ a : A, y a ≤ F.res (hA a.val a.property) x) →
        ∃ z : Q p, z ≤ x ∧ ∀ a : A, F.res (hA a.val a.property) z ≤ y a ∧
            y a ≤ F.res (hA a.val a.property) z := rfl

@[grind =] theorem hasAntichainMixing_iff : F.HasAntichainMixing ↔
    ∀ (p : P) (x : Q p) (A : Set P) (hA : ∀ a ∈ A, a ≤ p), IsAntichain Compat A →
      ∀ y : ∀ a : A, Q a.val, (∀ a : A, y a ≤ F.res (hA a.val a.property) x) →
        ∃ z : Q p, z ≤ x ∧ ∀ a : A, F.res (hA a.val a.property) z ≤ y a ∧
            y a ≤ F.res (hA a.val a.property) z :=
  Iff.rfl

/-- Fiber descending `ω`-chain lower-bound property over `P`. -/
def HasOmegaChainBounds : Prop :=
  ∀ (p : ℕ → P) (hp : Antitone p) (q : P) (hq : ∀ n : ℕ, q ≤ p n) (x : ∀ n : ℕ, Q (p n)),
    (∀ n : ℕ, x (n + 1) ≤ F.res (hp (Nat.le_succ n)) (x n)) →
    ∃ y : Q q, ∀ n : ℕ, y ≤ F.res (hq n) (x n)

theorem hasOmegaChainBounds_def : F.HasOmegaChainBounds =
    ∀ (p : ℕ → P) (hp : Antitone p) (q : P) (hq : ∀ n : ℕ, q ≤ p n) (x : ∀ n : ℕ, Q (p n)),
      (∀ n : ℕ, x (n + 1) ≤ F.res (hp (Nat.le_succ n)) (x n)) →
      ∃ y : Q q, ∀ n : ℕ, y ≤ F.res (hq n) (x n) := rfl

@[grind =] theorem hasOmegaChainBounds_iff : F.HasOmegaChainBounds ↔
    ∀ (p : ℕ → P) (hp : Antitone p) (q : P) (hq : ∀ n : ℕ, q ≤ p n) (x : ∀ n : ℕ, Q (p n)),
      (∀ n : ℕ, x (n + 1) ≤ F.res (hp (Nat.le_succ n)) (x n)) →
      ∃ y : Q q, ∀ n : ℕ, y ≤ F.res (hq n) (x n) := Iff.rfl
end Basic

section Const
/-- Constant fibered forcing family over `P` with fixed fiber preorder `R`. -/
def const (P : Type u) [Preorder P] (R : Type v) [Preorder R] [OrderTop R] :
    FiberedForcing P (fun _ ↦ R) :=
  ⟨fun _ _ _ ↦ OrderHom.id, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =]
theorem const_res_apply {P : Type u} [Preorder P] {R : Type v} [Preorder R] [OrderTop R]
    {p' p : P} (h : p' ≤ p) (x : R) : (const P R).res h x = x := rfl

/-- Constant fiber `const P R` satisfies `HasOmegaChainBounds` whenever `R` is `ω`-closed. -/
theorem hasOmegaChainBounds_const {P : Type u} [Preorder P] {R : Type v}
    [Preorder R] [OrderTop R] [IsOmegaClosed R] : (const P R).HasOmegaChainBounds :=
  fun _ _ _ _ x hx ↦ IsOmegaClosed.exists_lowerBound_nat x (antitone_nat_of_succ_le hx)
end Const

section SameUniverse
variable {P : Type u} [Preorder P] {Q : P → Type u}
  [∀ p, Preorder (Q p)] [∀ p, OrderTop (Q p)] (F : FiberedForcing P Q)

/-- **Forced `κ`-Chain Condition**: for every `p : P` and family `z : κ.ord.ToType → Q p`, some
strengthening `r ≤ p` makes two distinct restricted entries compatible in `Q r`. -/
def HasForcedChainCondition (κ : Cardinal.{u}) : Prop :=
  ∀ (p : P) (z : κ.ord.ToType → Q p),
    ∃ (r : P) (hr : r ≤ p) (ξ ζ : κ.ord.ToType), ξ ≠ ζ ∧ Compat (F.res hr (z ξ)) (F.res hr (z ζ))

theorem hasForcedChainCondition_def (κ : Cardinal.{u}) : F.HasForcedChainCondition κ =
    ∀ (p : P) (z : κ.ord.ToType → Q p),
      ∃ (r : P) (hr : r ≤ p) (ξ ζ : κ.ord.ToType),
        ξ ≠ ζ ∧ Compat (F.res hr (z ξ)) (F.res hr (z ζ)) := rfl

@[grind =] theorem hasForcedChainCondition_iff {κ : Cardinal.{u}} : F.HasForcedChainCondition κ ↔
    ∀ (p : P) (z : κ.ord.ToType → Q p),
      ∃ (r : P) (hr : r ≤ p) (ξ ζ : κ.ord.ToType),
        ξ ≠ ζ ∧ Compat (F.res hr (z ξ)) (F.res hr (z ζ)) := Iff.rfl

/-- Fiber descending `< κ`-ordinal chain lower-bound property over `P`. -/
def HasChainBoundsBelow (κ : Cardinal.{u}) : Prop :=
  ∀ ⦃γ : Ordinal.{u}⦄, 0 < γ → γ.card < κ →
    ∀ (p : Set.Iio γ → P) (hp : Antitone p) (q : P) (hq : ∀ α : Set.Iio γ, q ≤ p α)
      (x : ∀ α : Set.Iio γ, Q (p α)),
      (∀ ⦃α β : Set.Iio γ⦄ (hαβ : α ≤ β), x β ≤ F.res (hp hαβ) (x α)) →
      ∃ y : Q q, ∀ α : Set.Iio γ, y ≤ F.res (hq α) (x α)

theorem hasChainBoundsBelow_def (κ : Cardinal.{u}) : F.HasChainBoundsBelow κ =
    ∀ ⦃γ : Ordinal.{u}⦄, 0 < γ → γ.card < κ →
      ∀ (p : Set.Iio γ → P) (hp : Antitone p) (q : P) (hq : ∀ α : Set.Iio γ, q ≤ p α)
        (x : ∀ α : Set.Iio γ, Q (p α)),
        (∀ ⦃α β : Set.Iio γ⦄ (hαβ : α ≤ β), x β ≤ F.res (hp hαβ) (x α)) →
        ∃ y : Q q, ∀ α : Set.Iio γ, y ≤ F.res (hq α) (x α) := rfl

@[grind =] theorem hasChainBoundsBelow_iff {κ : Cardinal.{u}} : F.HasChainBoundsBelow κ ↔
    ∀ ⦃γ : Ordinal.{u}⦄, 0 < γ → γ.card < κ →
      ∀ (p : Set.Iio γ → P) (hp : Antitone p) (q : P) (hq : ∀ α : Set.Iio γ, q ≤ p α)
        (x : ∀ α : Set.Iio γ, Q (p α)),
        (∀ ⦃α β : Set.Iio γ⦄ (hαβ : α ≤ β), x β ≤ F.res (hp hαβ) (x α)) →
        ∃ y : Q q, ∀ α : Set.Iio γ, y ≤ F.res (hq α) (x α) := Iff.rfl
end SameUniverse

section ConstSameUniverse
/-- Constant fiber `const P R` satisfies `HasForcedChainCondition κ` under
`[HasChainCondition R κ]`. -/
theorem hasForcedChainCondition_const {P R : Type u} [Preorder P] [Preorder R] [OrderTop R]
    {κ : Cardinal.{u}} [HasChainCondition R κ] : (const P R).HasForcedChainCondition κ := by
  intro p z; by_contra! hincompat
  have hinj : Function.Injective z := fun ξ ζ heq ↦ by
    by_contra hne; exact hincompat p le_rfl ξ ζ hne (heq ▸ Compat.refl (z ξ))
  have hanti : IsAntichain Compat (Set.range z) := by
    rw [isAntichain_compat_iff]; rintro _ ⟨ξ, rfl⟩ _ ⟨ζ, rfl⟩ hne
    exact hincompat p le_rfl ξ ζ (fun h ↦ hne (congrArg z h))
  have hle : #(κ.ord.ToType) ≤ #(Set.range z) :=
    Cardinal.mk_le_of_injective (Set.rangeFactorization_injective.mpr hinj)
  rw [Cardinal.mk_toType, Cardinal.card_ord] at hle
  exact not_lt_of_ge hle (HasChainCondition.card_lt hanti)

/-- Constant fiber `const P R` satisfies `HasChainBoundsBelow κ` whenever `R` is `κ`-closed. -/
theorem hasChainBoundsBelow_const {P R : Type u} [Preorder P] [Preorder R] [OrderTop R]
    {κ : Cardinal.{u}} [IsClosedBelow R κ] : (const P R).HasChainBoundsBelow κ :=
  fun _ hγ0 hγ _ _ _ _ x hx ↦ IsClosedBelow.exists_lowerBound_ord hγ0 hγ x hx
end ConstSameUniverse
end FiberedForcing

/-- The two-step iterated forcing poset `P * Q` associated to `F : FiberedForcing P Q`, consisting
of dependent pairs `⟨fst, snd⟩` with `fst : P` and `snd : Q fst`. -/
structure TwoStep {P : Type u} [Preorder P] {Q : P → Type v}
    [∀ p, Preorder (Q p)] [∀ p, OrderTop (Q p)]
    (F : FiberedForcing P Q) : Type (max u v) where
  /-- First-stage base condition in `P`. -/
  fst : P
  /-- Second-stage fiber condition in `Q fst`. -/
  snd : Q fst

namespace TwoStep
section Basic
variable {P : Type u} [Preorder P] {Q : P → Type v}
  [∀ p, Preorder (Q p)] [∀ p, OrderTop (Q p)] (F : FiberedForcing P Q)

/-- Two-step forcing preorder: `q' ≤ q` iff `∃ h : q'.fst ≤ q.fst, q'.snd ≤ F.res h q.snd`. -/
instance instPreorder : Preorder (TwoStep F) where
  le q' q := ∃ h : q'.fst ≤ q.fst, q'.snd ≤ F.res h q.snd
  le_refl _ := ⟨le_rfl, by simp⟩
  le_trans _ _ q := fun ⟨h₂, hy₂⟩ ⟨h₁, hy₁⟩ ↦
    ⟨h₂.trans h₁, hy₂.trans (((F.res h₂).monotone hy₁).trans_eq (F.res_trans h₂ h₁ q.snd))⟩

@[simp, grind =] theorem le_iff {F : FiberedForcing P Q} {q' q : TwoStep F} :
    q' ≤ q ↔ ∃ h : q'.fst ≤ q.fst, q'.snd ≤ F.res h q.snd := Iff.rfl

theorem le_def {F : FiberedForcing P Q} {q' q : TwoStep F} :
    (q' ≤ q) = ∃ h : q'.fst ≤ q.fst, q'.snd ≤ F.res h q.snd := rfl

/-- Monotonicity of the first-stage projection `TwoStep.fst`. -/
theorem fst_mono {F : FiberedForcing P Q} {q' q : TwoStep F} (h : q' ≤ q) : q'.fst ≤ q.fst := h.1

/-- Greatest element `⟨⊤, ⊤⟩` of `TwoStep F` when `P` has a greatest element. -/
instance instOrderTop [OrderTop P] : OrderTop (TwoStep F) where
  top := ⟨⊤, ⊤⟩
  le_top _ := ⟨le_top, by simp⟩

@[simp] theorem top_fst [OrderTop P] : (⊤ : TwoStep F).fst = ⊤ := rfl

@[simp] theorem top_snd [OrderTop P] : (⊤ : TwoStep F).snd = ⊤ := rfl

/-- `TwoStep F` is nontrivial whenever the base preorder `P` is nontrivial. -/
instance instNontrivialOfLeft [Nontrivial P] : Nontrivial (TwoStep F) :=
  let ⟨p₁, p₂, hne⟩ := exists_pair_ne P; ⟨⟨p₁, ⊤⟩, ⟨p₂, ⊤⟩, fun h ↦ hne (congrArg TwoStep.fst h)⟩

/-- `TwoStep F` is nontrivial whenever some fiber `Q p₀` is nontrivial. -/
theorem nontrivial_of_fiber (p₀ : P) [Nontrivial (Q p₀)] : Nontrivial (TwoStep F) :=
  let ⟨x₁, x₂, hne⟩ := exists_pair_ne (Q p₀); ⟨⟨p₀, x₁⟩, ⟨p₀, x₂⟩, fun h ↦ hne (by cases h; rfl)⟩

/-- Canonical base order-embedding `inl F : P ↪o TwoStep F` sending `p ↦ ⟨p, ⊤⟩`. -/
def inl : P ↪o TwoStep F where
  toFun p := { fst := p, snd := ⊤ }
  inj' p₁ p₂ h := congrArg TwoStep.fst
    (show ({ fst := p₁, snd := (⊤ : Q p₁) } : TwoStep F) = { fst := p₂, snd := ⊤ } from h)
  map_rel_iff' {p' p} :=
    show ({ fst := p', snd := (⊤ : Q p') } : TwoStep F) ≤ { fst := p, snd := ⊤ } ↔ p' ≤ p from
      ⟨fun h ↦ h.1, fun h ↦ ⟨h, (F.res_top h).ge⟩⟩

@[simp, grind =] theorem inl_fst (p : P) : (inl F p).fst = p := rfl

@[simp, grind =] theorem inl_snd (p : P) : (inl F p).snd = ⊤ := rfl

/-- `inl F` preserves and reflects the base forcing order. -/
@[grind =]
theorem inl_le_inl_iff {p' p : P} : inl F p' ≤ inl F p ↔ p' ≤ p := (inl F).le_iff_le

/-- Every two-step condition `q` strengthens `inl F q.fst`. -/
theorem le_inl_fst {F : FiberedForcing P Q} (q : TwoStep F) : q ≤ inl F q.fst :=
  ⟨le_rfl, (F.res_top le_rfl).symm ▸ le_top⟩

/-- Compatibility of `inl F p₁` and `inl F p₂` in `TwoStep F` coincides with compatibility in
`P`. -/
@[simp, grind =]
theorem compat_inl_iff {p₁ p₂ : P} : Compat (inl F p₁) (inl F p₂) ↔ Compat p₁ p₂ := by
  rw [compat_iff, compat_iff]; exact ⟨fun ⟨r, hr₁, hr₂⟩ ↦ ⟨r.fst, hr₁.1, hr₂.1⟩,
    fun ⟨r, hr₁, hr₂⟩ ↦ ⟨inl F r, (inl F).monotone hr₁, (inl F).monotone hr₂⟩⟩

/-- Explicit reduct witness: for every `q : TwoStep F` and `p' ≤ q.fst`, `inl F p'` is compatible
with `q` via `⟨p', F.res h q.snd⟩`. -/
theorem compat_inl_of_le_fst (q : TwoStep F) (p' : P) (h : p' ≤ q.fst) : Compat (inl F p') q :=
  compat_iff.mpr ⟨⟨p', F.res h q.snd⟩, ⟨le_rfl, (F.res_top le_rfl).symm ▸ le_top⟩, ⟨h, le_rfl⟩⟩
end Basic

section ConstIso
/-- Canonical order isomorphism `TwoStep (FiberedForcing.const P R) ≃o P × R`. -/
def constOrderIso (P : Type u) [Preorder P] (R : Type v) [Preorder R] [OrderTop R] :
    TwoStep (FiberedForcing.const P R) ≃o P × R where
  toFun q := (q.fst, q.snd)
  invFun z := ⟨z.1, z.2⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl
  map_rel_iff' := by
    simp only [le_iff, FiberedForcing.const_res_apply]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

@[simp, grind =]
theorem constOrderIso_apply {P : Type u} [Preorder P] {R : Type v} [Preorder R] [OrderTop R]
    (q : TwoStep (FiberedForcing.const P R)) : constOrderIso P R q = (q.fst, q.snd) := rfl

@[simp, grind =]
theorem constOrderIso_symm_apply {P : Type u} [Preorder P] {R : Type v} [Preorder R] [OrderTop R]
    (z : P × R) : (constOrderIso P R).symm z = ⟨z.1, z.2⟩ := rfl
end ConstIso
end TwoStep

/-! ### Generic fiber `GenericFiber F G` (`Q / G`) -/

section GenericFiber
variable {P : Type u} [Preorder P] {Q : P → Type v}
  [∀ p, Preorder (Q p)] [∀ p, OrderTop (Q p)]

/-- Eventual-agreement setoid on `(p : G) × Q p.1` along an order filter `G : Order.PFilter P`. -/
def genericFiberSetoid (F : FiberedForcing P Q) (G : Order.PFilter P) :
    Setoid ((p : (G : Set P)) × Q p.val) where
  r u v := ∃ r ∈ G, ∃ (hr₁ : r ≤ u.1.val) (hr₂ : r ≤ v.1.val), F.res hr₁ u.2 = F.res hr₂ v.2
  iseqv :=
    { refl u := ⟨u.1.val, u.1.property, le_rfl, le_rfl, rfl⟩
      symm := fun ⟨r, hrG, hr₁, hr₂, heq⟩ ↦ ⟨r, hrG, hr₂, hr₁, heq.symm⟩
      trans := fun {u v w} ⟨r₁, hr₁G, hru, hrv₁, heq₁⟩ ⟨r₂, hr₂G, hrv₂, hrw, heq₂⟩ ↦ by
        obtain ⟨r, hrG, hrr₁, hrr₂⟩ := G.directed r₁ hr₁G r₂ hr₂G
        refine ⟨r, hrG, hrr₁.trans hru, hrr₂.trans hrw, ?_⟩
        rw [← F.res_trans hrr₁ hru, heq₁, F.res_trans hrr₁ hrv₁,
          ← F.res_trans hrr₂ hrw, ← heq₂, F.res_trans hrr₂ hrv₂] }

/-- The generic fiber `Q / G` of `F : FiberedForcing P Q` over `G : Order.PFilter P`, constructed
as the quotient of `(p : G) × Q p.1` by eventual agreement on `G`. -/
def GenericFiber (F : FiberedForcing P Q) (G : Order.PFilter P) : Type (max u v) :=
  Quotient (genericFiberSetoid F G)

namespace GenericFiber
/-- Quotient constructor sending `p : P` (`hp : p ∈ G`) and `x : Q p` to `[(p, x)]_G`. -/
def mkQuot (F : FiberedForcing P Q) (G : Order.PFilter P)
    (p : P) (hp : p ∈ G) (x : Q p) : GenericFiber F G := Quotient.mk'' ⟨⟨p, hp⟩, x⟩

/-- Surjectivity eliminator for `GenericFiber F G`. -/
theorem exists_rep {F : FiberedForcing P Q} {G : Order.PFilter P} (u : GenericFiber F G) :
    ∃ (p : P) (hp : p ∈ G) (x : Q p), mkQuot F G p hp x = u :=
  let ⟨⟨⟨p, hp⟩, x⟩, h⟩ := Quotient.exists_rep u; ⟨p, hp, x, h⟩

@[simp, grind =]
theorem mkQuot_eq_mkQuot_iff {F : FiberedForcing P Q} {G : Order.PFilter P}
    {p₁ p₂ : P} {hp₁ : p₁ ∈ G} {hp₂ : p₂ ∈ G} {x₁ : Q p₁} {x₂ : Q p₂} :
    mkQuot F G p₁ hp₁ x₁ = mkQuot F G p₂ hp₂ x₂ ↔
      ∃ r ∈ G, ∃ (hr₁ : r ≤ p₁) (hr₂ : r ≤ p₂), F.res hr₁ x₁ = F.res hr₂ x₂ := Quotient.eq''

@[simp]
theorem mkQuot_res (F : FiberedForcing P Q) (G : Order.PFilter P)
    {p' p : P} (hp' : p' ∈ G) (hp : p ∈ G) (h : p' ≤ p) (x : Q p) :
    mkQuot F G p' hp' (F.res h x) = mkQuot F G p hp x :=
  mkQuot_eq_mkQuot_iff.mpr ⟨p', hp', le_rfl, h, by simp⟩

/-- Eventual fiber inequality on representatives in `(p : G) × Q p.1`. -/
def RelLe (F : FiberedForcing P Q) (G : Order.PFilter P)
    (v u : (p : (G : Set P)) × Q p.val) : Prop :=
  ∃ r ∈ G, ∃ (hr₂ : r ≤ v.1.val) (hr₁ : r ≤ u.1.val), F.res hr₂ v.2 ≤ F.res hr₁ u.2

/-- Congruence of `RelLe` under eventual agreement on `G`. -/
theorem relLe_congr (F : FiberedForcing P Q) (G : Order.PFilter P)
    {v₁ v₂ u₁ u₂ : (p : (G : Set P)) × Q p.val}
    (hv : (genericFiberSetoid F G).r v₁ v₂) (hu : (genericFiberSetoid F G).r u₁ u₂) :
    RelLe F G v₁ u₁ ↔ RelLe F G v₂ u₂ := by
  have aux : ∀ {a₁ a₂ b₁ b₂ : (p : (G : Set P)) × Q p.val},
      (genericFiberSetoid F G).r a₁ a₂ → (genericFiberSetoid F G).r b₁ b₂ →
      RelLe F G a₁ b₁ → RelLe F G a₂ b₂ := by
    rintro a₁ a₂ b₁ b₂ ⟨r₁, hr₁G, hra₁, hra₂, heqa⟩ ⟨r₂, hr₂G, hrb₁, hrb₂, heqb⟩
      ⟨r₃, hr₃G, h₃a₁, h₃b₁, hle⟩
    obtain ⟨r₄, hr₄G, hr₄₁, hr₄₂⟩ := G.directed r₁ hr₁G r₂ hr₂G
    obtain ⟨r, hrG, hrr₄, hrr₃⟩ := G.directed r₄ hr₄G r₃ hr₃G
    have hr_r₁ : r ≤ r₁ := hrr₄.trans hr₄₁; have hr_r₂ : r ≤ r₂ := hrr₄.trans hr₄₂
    refine ⟨r, hrG, hr_r₁.trans hra₂, hr_r₂.trans hrb₂, ?_⟩
    rw [← F.res_trans hr_r₁ hra₂, ← heqa, F.res_trans hr_r₁ hra₁,
      ← F.res_trans hr_r₂ hrb₂, ← heqb, F.res_trans hr_r₂ hrb₁,
      ← F.res_trans hrr₃ h₃a₁, ← F.res_trans hrr₃ h₃b₁]
    exact (F.res hrr₃).monotone hle
  exact ⟨aux hv hu, aux ((genericFiberSetoid F G).symm hv) ((genericFiberSetoid F G).symm hu)⟩

/-- Preorder on `GenericFiber F G` defined by eventual fiber inequality on `G`. -/
instance instPreorder (F : FiberedForcing P Q) (G : Order.PFilter P) :
    Preorder (GenericFiber F G) where
  le := Quotient.lift₂ (RelLe F G) fun _ _ _ _ hv hu ↦ propext (relLe_congr F G hv hu)
  le_refl := Quotient.ind fun u ↦ ⟨u.1.val, u.1.property, le_rfl, le_rfl, le_rfl⟩
  le_trans := Quotient.ind fun w ↦ Quotient.ind fun v ↦ Quotient.ind fun u
      ⟨r₁, hr₁G, hr₁w, hr₁v, hle₁⟩ ⟨r₂, hr₂G, hr₂v, hr₂u, hle₂⟩ ↦ by
    obtain ⟨r, hrG, hrr₁, hrr₂⟩ := G.directed r₁ hr₁G r₂ hr₂G
    refine ⟨r, hrG, hrr₁.trans hr₁w, hrr₂.trans hr₂u, ?_⟩
    have h₁ : F.res (hrr₁.trans hr₁w) w.2 ≤ F.res (hrr₁.trans hr₁v) v.2 := by
      rw [← F.res_trans hrr₁ hr₁w, ← F.res_trans hrr₁ hr₁v]; exact (F.res hrr₁).monotone hle₁
    have h₂ : F.res (hrr₂.trans hr₂v) v.2 ≤ F.res (hrr₂.trans hr₂u) u.2 := by
      rw [← F.res_trans hrr₂ hr₂v, ← F.res_trans hrr₂ hr₂u]; exact (F.res hrr₂).monotone hle₂
    exact h₁.trans h₂

@[simp, grind =]
theorem mkQuot_le_mkQuot_iff {F : FiberedForcing P Q} {G : Order.PFilter P}
    {p₁ p₂ : P} {hp₁ : p₁ ∈ G} {hp₂ : p₂ ∈ G} {x₁ : Q p₁} {x₂ : Q p₂} :
    mkQuot F G p₂ hp₂ x₂ ≤ mkQuot F G p₁ hp₁ x₁ ↔
      ∃ r ∈ G, ∃ (hr₂ : r ≤ p₂) (hr₁ : r ≤ p₁), F.res hr₂ x₂ ≤ F.res hr₁ x₁ := Iff.rfl

/-- Greatest element of `GenericFiber F G` represented by `(p, ⊤)` for any `p ∈ G`. -/
noncomputable instance instOrderTop (F : FiberedForcing P Q) (G : Order.PFilter P) :
    OrderTop (GenericFiber F G) where
  top := mkQuot F G (Classical.choose G.nonempty) (Classical.choose_spec G.nonempty) ⊤
  le_top := Quotient.ind fun u ↦
    let ⟨r, hrG, hru, hrp₀⟩ := G.directed u.1.val u.1.property _ (Classical.choose_spec G.nonempty)
    ⟨r, hrG, hru, hrp₀, by simp⟩

@[simp]
theorem mkQuot_top (F : FiberedForcing P Q) (G : Order.PFilter P) (p : P) (hp : p ∈ G) :
    mkQuot F G p hp ⊤ = ⊤ :=
  let ⟨r, hrG, hrp, hrp₀⟩ := G.directed p hp _ (Classical.choose_spec G.nonempty)
  mkQuot_eq_mkQuot_iff.mpr ⟨r, hrG, hrp, hrp₀, by simp⟩
end GenericFiber
end GenericFiber

end Forcing
