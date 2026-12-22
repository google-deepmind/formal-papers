module

public import PaperLib.Order.Lattice.ZeroOneCongruence
public import Mathlib.Order.Irreducible
public import Mathlib.Order.PrimeIdeal

/-!
# Lattice Congruence Quotients, the Funayama–Nakayama Frame Theorem, and Prime Congruences

This module constructs quotient lattices $L / c$ (`LatticeCon.Quotient`) of lattices by lattice
congruences, establishes preservation of bounded, distributive, and modular lattice structures,
proves the universal property and first isomorphism theorem (`LatticeCon.quotientKerOrderIsoRange`),
proves the Funayama–Nakayama theorem equipping `LatticeCon L` with a complete Heyting algebra
(`Order.Frame`) structure, and develops general and distributive prime congruences
(`LatticeCon.IsPrime`, `LatticeCon.PrimeSpec`, `LatticeCon.distribPrimeSpecEquivPrimeIdeal`). It
also re-exports `PaperLib.Order.Lattice.ZeroOneCongruence`.

## Main declarations

- `LatticeCon.Quotient`, `LatticeCon.instLatticeQuotient`, `LatticeCon.instBoundedOrderQuotient`,
  `LatticeCon.instDistribLatticeQuotient`, `LatticeCon.instIsModularLatticeQuotient`: the quotient
  lattice $L / c$ and its inherited bounded, distributive, and modular lattice instances.
- `LatticeCon.mkHom`, `LatticeCon.mkBoundedHom`, `LatticeCon.lift`, `LatticeCon.liftBounded`,
  `LatticeCon.quotientKerOrderIsoRange`: canonical quotient projections, universal lifting
  homomorphisms, and the first isomorphism theorem $L / \ker(f) \simeq_o \mathrm{im}(f)$.
- `LatticeCon.instFrame`: Funayama–Nakayama frame structure on `LatticeCon L`.
- `LatticeCon.IsPrime`, `LatticeCon.PrimeSpec`, `LatticeCon.isCoatom_of_card_quotient_eq_two`,
  `LatticeCon.isPrime_of_card_quotient_eq_two`, `LatticeCon.distribPrimeSpecEquivPrimeIdeal`:
  prime lattice congruences, the prime congruence spectrum $\mathrm{Spec}_{\mathrm{Con}}(L)$,
  two-element quotient characterizations, and the bijection with prime ideals on bounded
  distributive lattices.
-/

@[expose] public section

section LatticeQuotient

namespace LatticeCon

variable {L M : Type*} [Lattice L] [Lattice M]

/-- The quotient $L / c$ of a lattice `L` by a lattice congruence `c : LatticeCon L`. -/
def Quotient (c : LatticeCon L) : Type _ := _root_.Quotient c.toSetoid

/-- Definitional equality identifying `LatticeCon.Quotient` with `_root_.Quotient c.toSetoid`. -/
lemma quotient_def (c : LatticeCon L) : c.Quotient = _root_.Quotient c.toSetoid := rfl

/-- Canonical projection $L \to L / c$ onto the quotient by `c : LatticeCon L`. -/
def mkQuotient (c : LatticeCon L) (x : L) : c.Quotient :=
  _root_.Quotient.mk c.toSetoid x

/-- Definitional equality identifying `LatticeCon.mkQuotient` with `_root_.Quotient.mk`. -/
lemma mkQuotient_def (c : LatticeCon L) (x : L) :
    c.mkQuotient x = _root_.Quotient.mk c.toSetoid x := rfl

/-- The canonical projection `LatticeCon.mkQuotient` is surjective. -/
theorem mkQuotient_surjective (c : LatticeCon L) : Function.Surjective c.mkQuotient :=
  fun q ↦ let ⟨x, hx⟩ := _root_.Quotient.mk_surjective (quotient_def c ▸ q)
    ⟨x, (mkQuotient_def c x).trans hx⟩

/-- Induction principle for `LatticeCon.Quotient`. -/
@[elab_as_elim]
lemma Quotient.ind {c : LatticeCon L} {motive : c.Quotient → Prop}
    (h : ∀ a : L, motive (c.mkQuotient a)) (q : c.Quotient) : motive q :=
  _root_.Quotient.ind h q

/-- Two quotient classes `c.mkQuotient x` and `c.mkQuotient y` are equal if and only if `c x y`. -/
@[simp, grind =]
lemma mkQuotient_eq_iff {c : LatticeCon L} {x y : L} :
    c.mkQuotient x = c.mkQuotient y ↔ c x y :=
  _root_.Quotient.eq

/-- Quotient lattice structure on `LatticeCon.Quotient` induced by a lattice congruence `c`. -/
instance instLatticeQuotient (c : LatticeCon L) : Lattice c.Quotient where
  sup := _root_.Quotient.map₂ (· ⊔ ·) fun _ _ h₁ _ _ h₂ ↦ c.sup h₁ h₂
  inf := _root_.Quotient.map₂ (· ⊓ ·) fun _ _ h₁ _ _ h₂ ↦ c.inf h₁ h₂
  le := _root_.Quotient.lift₂ (fun a b ↦ c (a ⊔ b) b) fun a₁ b₁ a₂ b₂ ha hb ↦
    propext ⟨fun h ↦ c.trans (c.symm (c.sup ha hb)) (c.trans h hb),
      fun h ↦ c.trans (c.sup ha hb) (c.trans h (c.symm hb))⟩
  le_refl x := Quotient.ind (fun a ↦ by change c (a ⊔ a) a; rw [sup_idem]; exact c.refl a) x
  le_trans x y z := Quotient.ind (fun a ↦ Quotient.ind (fun b ↦ Quotient.ind (fun d hab hbd ↦ by
    change c (a ⊔ d) d
    have h1 : c (a ⊔ (b ⊔ d)) (a ⊔ d) := c.sup (c.refl a) hbd
    have h2 : c ((a ⊔ b) ⊔ d) (b ⊔ d) := c.sup hab (c.refl d)
    exact c.trans (c.symm h1) (c.trans (sup_assoc a b d ▸ h2) hbd)) z) y) x
  le_antisymm x y := Quotient.ind (fun a ↦ Quotient.ind (fun b hab hba ↦
    mkQuotient_eq_iff.mpr (c.trans (c.symm hba) (sup_comm a b ▸ hab))) y) x
  le_sup_left x y := Quotient.ind (fun a ↦ Quotient.ind (fun b ↦ by
    change c (a ⊔ (a ⊔ b)) (a ⊔ b)
    rw [← sup_assoc, sup_idem]
    exact c.refl (a ⊔ b)) y) x
  le_sup_right x y := Quotient.ind (fun a ↦ Quotient.ind (fun b ↦ by
    change c (b ⊔ (a ⊔ b)) (a ⊔ b)
    rw [sup_comm b, sup_assoc, sup_idem]
    exact c.refl (a ⊔ b)) y) x
  sup_le x y z := Quotient.ind (fun a ↦ Quotient.ind (fun b ↦ Quotient.ind (fun d had hbd ↦ by
    change c ((a ⊔ b) ⊔ d) d
    rw [sup_assoc]
    exact c.trans (c.sup (c.refl a) hbd) had) z) y) x
  inf_le_left x y := Quotient.ind (fun a ↦ Quotient.ind (fun b ↦ by
    change c (a ⊓ b ⊔ a) a
    rw [sup_comm, sup_inf_self]
    exact c.refl a) y) x
  inf_le_right x y := Quotient.ind (fun a ↦ Quotient.ind (fun b ↦ by
    change c (a ⊓ b ⊔ b) b
    rw [inf_comm, sup_comm, sup_inf_self]
    exact c.refl b) y) x
  le_inf x y z := Quotient.ind (fun a ↦ Quotient.ind (fun b ↦ Quotient.ind (fun d hab had ↦ by
    change c (a ⊔ b ⊓ d) (b ⊓ d)
    have h1 : c ((a ⊔ b) ⊓ (a ⊔ d)) (b ⊓ d) := c.inf hab had
    have hle : a ⊔ b ⊓ d ≤ (a ⊔ b) ⊓ (a ⊔ d) :=
      sup_le (le_inf le_sup_left le_sup_left) (inf_le_inf le_sup_right le_sup_right)
    have h2 : c ((a ⊔ b ⊓ d) ⊓ (b ⊓ d)) ((a ⊔ b ⊓ d) ⊓ ((a ⊔ b) ⊓ (a ⊔ d))) :=
      c.inf (c.refl (a ⊔ b ⊓ d)) (c.symm h1)
    rw [inf_eq_right.mpr le_sup_right, inf_eq_left.mpr hle] at h2
    exact c.symm h2) z) y) x

/-- The quotient map `LatticeCon.mkQuotient` preserves binary joins. -/
@[simp, grind =]
lemma mkQuotient_sup (c : LatticeCon L) (x y : L) :
    c.mkQuotient (x ⊔ y) = c.mkQuotient x ⊔ c.mkQuotient y := rfl

/-- The quotient map `LatticeCon.mkQuotient` preserves binary meets. -/
@[simp, grind =]
lemma mkQuotient_inf (c : LatticeCon L) (x y : L) :
    c.mkQuotient (x ⊓ y) = c.mkQuotient x ⊓ c.mkQuotient y := rfl

/-- Join characterization of the quotient order on `LatticeCon.Quotient`:
`c.mkQuotient x ≤ c.mkQuotient y` if and only if `c (x ⊔ y) y`. -/
@[simp, grind =]
lemma mkQuotient_le_iff {c : LatticeCon L} {x y : L} :
    c.mkQuotient x ≤ c.mkQuotient y ↔ c (x ⊔ y) y := Iff.rfl

/-- Alternative meet characterization of the quotient order on `LatticeCon.Quotient`. -/
lemma mkQuotient_le_iff_inf {c : LatticeCon L} {x y : L} :
    c.mkQuotient x ≤ c.mkQuotient y ↔ c (x ⊓ y) x := by
  rw [mkQuotient_le_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := c.inf (c.refl x) (c.symm h)
    rwa [inf_sup_self] at h1
  · have h1 := c.sup (c.symm h) (c.refl y)
    rwa [sup_comm (x ⊓ y) y, inf_comm, sup_inf_self] at h1

/-- Bottom element on `LatticeCon.Quotient` when `L` has `⊥`. -/
instance instOrderBotQuotient [OrderBot L] (c : LatticeCon L) : OrderBot c.Quotient where
  bot := c.mkQuotient ⊥
  bot_le q := Quotient.ind (fun a ↦ by change c (⊥ ⊔ a) a; rw [bot_sup_eq]; exact c.refl a) q

/-- Top element on `LatticeCon.Quotient` when `L` has `⊤`. -/
instance instOrderTopQuotient [OrderTop L] (c : LatticeCon L) : OrderTop c.Quotient where
  top := c.mkQuotient ⊤
  le_top q := Quotient.ind (fun a ↦ by change c (a ⊔ ⊤) ⊤; rw [sup_top_eq]; exact c.refl ⊤) q

/-- Bounded order structure on `LatticeCon.Quotient` when `L` is a bounded lattice. -/
instance instBoundedOrderQuotient [BoundedOrder L] (c : LatticeCon L) :
    BoundedOrder c.Quotient where
  __ := instOrderBotQuotient c
  __ := instOrderTopQuotient c

/-- `LatticeCon.mkQuotient` maps `⊥` to `⊥`. -/
@[simp, grind =]
lemma mkQuotient_bot [OrderBot L] (c : LatticeCon L) :
    c.mkQuotient ⊥ = (⊥ : c.Quotient) := rfl

/-- `LatticeCon.mkQuotient` maps `⊤` to `⊤`. -/
@[simp, grind =]
lemma mkQuotient_top [OrderTop L] (c : LatticeCon L) :
    c.mkQuotient ⊤ = (⊤ : c.Quotient) := rfl

/-- Quotient of a distributive lattice by any lattice congruence is a distributive lattice. -/
instance instDistribLatticeQuotient {D : Type*} [DistribLattice D] (c : LatticeCon D) :
    DistribLattice c.Quotient where
  le_sup_inf x y z := Quotient.ind (fun a ↦ Quotient.ind (fun b ↦ Quotient.ind (fun d ↦ by
    rw [← mkQuotient_sup, ← mkQuotient_sup, ← mkQuotient_inf, ← mkQuotient_inf, ← mkQuotient_sup,
      sup_inf_left]) z) y) x

/-- Quotient of a modular lattice by any lattice congruence is a modular lattice. -/
instance instIsModularLatticeQuotient [IsModularLattice L] (c : LatticeCon L) :
    IsModularLattice c.Quotient where
  sup_inf_le_assoc_of_le {x} y {z} :=
    Quotient.ind (fun a ↦ Quotient.ind (fun b ↦ Quotient.ind (fun d hxz ↦ by
      have ha : c.mkQuotient (a ⊓ d) = c.mkQuotient a := by
        rw [mkQuotient_inf, inf_eq_left.mpr hxz]
      have hmod : ((a ⊓ d) ⊔ b) ⊓ d ≤ (a ⊓ d) ⊔ b ⊓ d :=
        sup_inf_le_assoc_of_le b inf_le_right
      rw [← ha, ← mkQuotient_sup, ← mkQuotient_inf, ← mkQuotient_inf, ← mkQuotient_sup,
        mkQuotient_le_iff, sup_eq_right.mpr hmod]
      exact c.refl _) z) y) x

/-- Canonical surjective lattice homomorphism $L \to L / c$. -/
def mkHom (c : LatticeCon L) : LatticeHom L c.Quotient where
  toFun := c.mkQuotient
  map_sup' := c.mkQuotient_sup
  map_inf' := c.mkQuotient_inf

/-- Underlying function of `LatticeCon.mkHom` as `LatticeCon.mkQuotient`. -/
lemma mkHom_def (c : LatticeCon L) : (c.mkHom : L → c.Quotient) = c.mkQuotient := rfl

/-- Evaluation of `LatticeCon.mkHom` as `LatticeCon.mkQuotient`. -/
@[simp, grind =]
lemma mkHom_apply (c : LatticeCon L) (x : L) : c.mkHom x = c.mkQuotient x :=
  congrFun (mkHom_def c) x

/-- The kernel of `LatticeCon.mkHom` at `c` is `c`. -/
@[simp, grind =]
theorem ker_mkHom (c : LatticeCon L) : LatticeCon.ker c.mkHom = c :=
  LatticeCon.ext fun _ _ ↦ mkQuotient_eq_iff

/-- Canonical surjective bounded lattice homomorphism $L \to L / c$ for a bounded lattice `L`. -/
def mkBoundedHom [BoundedOrder L] (c : LatticeCon L) : BoundedLatticeHom L c.Quotient where
  toFun := c.mkQuotient
  map_sup' := c.mkQuotient_sup
  map_inf' := c.mkQuotient_inf
  map_top' := rfl
  map_bot' := rfl

/-- Underlying function of `LatticeCon.mkBoundedHom` as `LatticeCon.mkQuotient`. -/
lemma mkBoundedHom_def [BoundedOrder L] (c : LatticeCon L) :
    (c.mkBoundedHom : L → c.Quotient) = c.mkQuotient := rfl

/-- Evaluation of `LatticeCon.mkBoundedHom` as `LatticeCon.mkQuotient`. -/
@[simp, grind =]
lemma mkBoundedHom_apply [BoundedOrder L] (c : LatticeCon L) (x : L) :
    c.mkBoundedHom x = c.mkQuotient x :=
  congrFun (mkBoundedHom_def c) x

/-- The kernel of `LatticeCon.mkBoundedHom` at `c` is `c`. -/
@[simp, grind =]
theorem ker_mkBoundedHom [BoundedOrder L] (c : LatticeCon L) :
    LatticeCon.ker c.mkBoundedHom = c :=
  LatticeCon.ext fun _ _ ↦ mkQuotient_eq_iff

/-- Universal property of `LatticeCon.Quotient`: a lattice homomorphism `f : LatticeHom L M` with
`c ≤ LatticeCon.ker f` descends to `c.Quotient`. -/
def lift (c : LatticeCon L) (f : LatticeHom L M) (hc : c ≤ LatticeCon.ker f) :
    LatticeHom c.Quotient M where
  toFun := _root_.Quotient.lift f fun _ _ h ↦ hc h
  map_sup' x y := Quotient.ind (fun a ↦ Quotient.ind (fun b ↦ map_sup f a b) y) x
  map_inf' x y := Quotient.ind (fun a ↦ Quotient.ind (fun b ↦ map_inf f a b) y) x

/-- Underlying function of `LatticeCon.lift` via `_root_.Quotient.lift`. -/
lemma lift_def (c : LatticeCon L) (f : LatticeHom L M) (hc : c ≤ LatticeCon.ker f) :
    (c.lift f hc : c.Quotient → M) = _root_.Quotient.lift f fun _ _ h ↦ hc h := rfl

/-- Evaluation of `LatticeCon.lift` on `LatticeCon.mkQuotient`. -/
@[simp, grind =]
lemma lift_mkQuotient (c : LatticeCon L) (f : LatticeHom L M) (hc : c ≤ LatticeCon.ker f)
    (x : L) : c.lift f hc (c.mkQuotient x) = f x := by
  rw [lift_def]; rfl

/-- Universal property of `LatticeCon.Quotient` for bounded lattice homomorphisms. -/
def liftBounded [BoundedOrder L] [BoundedOrder M] (c : LatticeCon L)
    (f : BoundedLatticeHom L M) (hc : c ≤ LatticeCon.ker f) :
    BoundedLatticeHom c.Quotient M where
  toFun := _root_.Quotient.lift f fun _ _ h ↦ hc h
  map_sup' x y := Quotient.ind (fun a ↦ Quotient.ind (fun b ↦ map_sup f a b) y) x
  map_inf' x y := Quotient.ind (fun a ↦ Quotient.ind (fun b ↦ map_inf f a b) y) x
  map_top' := map_top f
  map_bot' := map_bot f

/-- Underlying function of `LatticeCon.liftBounded` via `_root_.Quotient.lift`. -/
lemma liftBounded_def [BoundedOrder L] [BoundedOrder M] (c : LatticeCon L)
    (f : BoundedLatticeHom L M) (hc : c ≤ LatticeCon.ker f) :
    (c.liftBounded f hc : c.Quotient → M) = _root_.Quotient.lift f fun _ _ h ↦ hc h := rfl

/-- Evaluation of `LatticeCon.liftBounded` on `LatticeCon.mkQuotient`. -/
@[simp, grind =]
lemma liftBounded_mkQuotient [BoundedOrder L] [BoundedOrder M] (c : LatticeCon L)
    (f : BoundedLatticeHom L M) (hc : c ≤ LatticeCon.ker f) (x : L) :
    c.liftBounded f hc (c.mkQuotient x) = f x := by
  rw [liftBounded_def]; rfl

/-- First isomorphism theorem for lattices: the quotient by `LatticeCon.ker f` is order-isomorphic
to `Set.range f`. -/
noncomputable def quotientKerOrderIsoRange (f : LatticeHom L M) :
    (LatticeCon.ker f).Quotient ≃o Set.range f where
  toFun := _root_.Quotient.lift (fun x ↦ ⟨f x, x, rfl⟩) fun _ _ h ↦ Subtype.ext h
  invFun y := (LatticeCon.ker f).mkQuotient y.property.choose
  left_inv q := Quotient.ind (fun x ↦ mkQuotient_eq_iff.mpr
    (Exists.choose_spec (⟨x, rfl⟩ : f x ∈ Set.range f))) q
  right_inv y := Subtype.ext y.property.choose_spec
  map_rel_iff' {q₁ q₂} := Quotient.ind (fun a ↦ Quotient.ind (fun b ↦ by
    change f a ≤ f b ↔ (LatticeCon.ker f) (a ⊔ b) b
    rw [← sup_eq_right, ← map_sup]
    rfl) q₂) q₁

/-- Underlying function of `LatticeCon.quotientKerOrderIsoRange` via `_root_.Quotient.lift`. -/
lemma quotientKerOrderIsoRange_def (f : LatticeHom L M) :
    (quotientKerOrderIsoRange f : (LatticeCon.ker f).Quotient → Set.range f) =
      _root_.Quotient.lift (fun x ↦ ⟨f x, x, rfl⟩) fun _ _ h ↦ Subtype.ext h := rfl

/-- Forward evaluation of `LatticeCon.quotientKerOrderIsoRange` on `LatticeCon.mkQuotient`. -/
@[simp, grind =]
lemma quotientKerOrderIsoRange_apply_mkQuotient (f : LatticeHom L M) (x : L) :
    (quotientKerOrderIsoRange f ((LatticeCon.ker f).mkQuotient x) : M) = f x :=
  congrArg Subtype.val
    (congrFun (quotientKerOrderIsoRange_def f) ((LatticeCon.ker f).mkQuotient x))

/-- Inverse evaluation of `LatticeCon.quotientKerOrderIsoRange` on elements of `Set.range f`. -/
@[simp, grind =]
lemma mkQuotient_quotientKerOrderIsoRange_symm (f : LatticeHom L M) (x : L) :
    (quotientKerOrderIsoRange f).symm ⟨f x, x, rfl⟩ = (LatticeCon.ker f).mkQuotient x :=
  (quotientKerOrderIsoRange f).symm_apply_eq.mpr rfl

/-- Intersecting `LatticeCon.SupChain s` with a congruence `a` lands inside
`⨆ b ∈ s, a ⊓ b`. -/
lemma supChain_inf_sSup {a : LatticeCon L} {s : Set (LatticeCon L)} {x y : L}
    (hchain : SupChain s x y) (ha : a x y) :
    (⨆ b ∈ s, a ⊓ b) x y := by
  induction hchain with
  | refl z => exact (⨆ b ∈ s, a ⊓ b).refl z
  | @step u v w c huv hvw hc hrel _ ih =>
    have hauv : a u v := by
      have h1 := a.inf ha (a.refl v)
      rwa [inf_eq_left.mpr huv, inf_eq_right.mpr hvw] at h1
    have havw : a v w := by
      have h1 := a.sup ha (a.refl v)
      rwa [sup_eq_right.mpr huv, sup_eq_left.mpr hvw] at h1
    have hle : a ⊓ c ≤ ⨆ b ∈ s, a ⊓ b := le_biSup (fun b ↦ a ⊓ b) hc
    exact (⨆ b ∈ s, a ⊓ b).trans (hle ((inf_rel a c u v).mpr ⟨hauv, hrel⟩)) (ih havw)

variable (L) in
/-- Funayama–Nakayama theorem: for every lattice `L`, its congruence lattice `LatticeCon L` is a
frame (`Order.Frame`), and in particular a distributive lattice. -/
noncomputable instance instFrame : Order.Frame (LatticeCon L) :=
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun a s _ _ ⟨ha, hs⟩ ↦
        ((⨆ b ∈ s, a ⊓ b).r_inf_sup_iff).mp <|
          supChain_inf_sSup ((sSup_iff_chain s).mp hs) (a.r_inf_sup_iff.mpr ha) }

end LatticeCon

end LatticeQuotient

section GeneralPrimeCongruences

namespace LatticeCon

variable {L : Type*} [Lattice L]

/-- A lattice congruence `θ : LatticeCon L` is prime (`LatticeCon.IsPrime`) if it is meet-prime
(`InfPrime`), i.e., `θ ≠ ⊤` and `α ⊓ β ≤ θ → α ≤ θ ∨ β ≤ θ`. -/
def IsPrime (θ : LatticeCon L) : Prop :=
  InfPrime θ

/-- Definitional bridge between `LatticeCon.IsPrime` and `InfPrime`. -/
lemma isPrime_def (θ : LatticeCon L) : θ.IsPrime ↔ InfPrime θ :=
  Iff.rfl

/-- Explicit characterization of `LatticeCon.IsPrime`. -/
@[simp, grind =]
theorem isPrime_iff {θ : LatticeCon L} :
    θ.IsPrime ↔ θ ≠ ⊤ ∧ ∀ ⦃α β : LatticeCon L⦄, α ⊓ β ≤ θ → α ≤ θ ∨ β ≤ θ := by
  rw [IsPrime, InfPrime, isMax_iff_eq_top]

/-- The top congruence `⊤` in `LatticeCon L` is never prime. -/
theorem not_isPrime_top : ¬ (⊤ : LatticeCon L).IsPrime :=
  not_infPrime_top

/-- Because `LatticeCon L` is a frame, `LatticeCon.IsPrime` is equivalent to `InfIrred`. -/
theorem isPrime_iff_infIrred {θ : LatticeCon L} : θ.IsPrime ↔ InfIrred θ :=
  infPrime_iff_infIrred

/-- Every coatom (`IsCoatom`) of `LatticeCon L` satisfies `LatticeCon.IsPrime`. -/
theorem IsCoatom.isPrime {θ : LatticeCon L} (hθ : IsCoatom θ) : θ.IsPrime := by
  rw [isPrime_iff]
  refine ⟨hθ.1, fun α β h ↦ ?_⟩
  by_contra! hnot
  have hα : θ ⊔ α = ⊤ := hθ.2 (θ ⊔ α) (lt_of_le_of_ne le_sup_left
    (fun heq ↦ hnot.1 (le_sup_right.trans heq.symm.le)))
  have hβ : θ ⊔ β = ⊤ := hθ.2 (θ ⊔ β) (lt_of_le_of_ne le_sup_left
    (fun heq ↦ hnot.2 (le_sup_right.trans heq.symm.le)))
  have htop : (θ ⊔ α) ⊓ (θ ⊔ β) = ⊤ := by rw [hα, hβ, top_inf_eq]
  rw [← sup_inf_left, sup_eq_left.mpr h] at htop
  exact hθ.1 htop

/-- When `LatticeCon L` is a complemented lattice, `LatticeCon.IsPrime` holds if and only if
`IsCoatom` holds. -/
theorem isPrime_iff_isCoatom_of_complemented [ComplementedLattice (LatticeCon L)]
    {θ : LatticeCon L} : θ.IsPrime ↔ IsCoatom θ := by
  refine ⟨fun hθ ↦ ?_, IsCoatom.isPrime⟩
  rw [isPrime_iff] at hθ
  refine ⟨hθ.1, fun α hθα ↦ ?_⟩
  obtain ⟨β, hβ⟩ := exists_isCompl α
  rcases hθ.2 (hβ.inf_eq_bot ▸ bot_le : α ⊓ β ≤ θ) with hle | hle
  · exact (hθα.not_ge hle).elim
  · exact top_le_iff.mp (hβ.sup_eq_top ▸ sup_le le_rfl (hle.trans hθα.le))

/-- If `θ.Quotient` has cardinality `2`, then `θ` is a coatom of `LatticeCon L`. -/
theorem isCoatom_of_card_quotient_eq_two {θ : LatticeCon L}
    (hcard : Cardinal.mk θ.Quotient = 2) : IsCoatom θ := by
  have heq_two : Cardinal.mk θ.Quotient = Cardinal.mk (ULift Bool) :=
    hcard.trans (by simp : (2 : Cardinal) = Cardinal.mk (ULift Bool))
  obtain ⟨e₀⟩ := Cardinal.eq.mp heq_two
  let e : θ.Quotient ≃ Bool := e₀.trans Equiv.ulift
  obtain ⟨x₀, hx₀⟩ := θ.mkQuotient_surjective (e.symm false)
  obtain ⟨x₁, hx₁⟩ := θ.mkQuotient_surjective (e.symm true)
  have hne_q : θ.mkQuotient x₀ ≠ θ.mkQuotient x₁ := by
    rw [hx₀, hx₁]
    exact e.symm.injective.ne Bool.false_ne_true
  have hne_top : θ ≠ ⊤ := fun htop ↦ hne_q (mkQuotient_eq_iff.mpr (htop ▸ trivial))
  refine ⟨hne_top, fun α hθα ↦ ?_⟩
  obtain ⟨u, v, huv_α, huv_θ⟩ : ∃ u v : L, α u v ∧ ¬ θ u v := by
    by_contra! hle
    exact hθα.not_ge fun x y hxy ↦ hle x y hxy
  have hquv : e (θ.mkQuotient u) ≠ e (θ.mkQuotient v) :=
    e.injective.ne fun h ↦ huv_θ (mkQuotient_eq_iff.mp h)
  have huniv : ∀ q : θ.Quotient, q = θ.mkQuotient u ∨ q = θ.mkQuotient v := fun q ↦ by
    cases hqu : e (θ.mkQuotient u) <;> cases hqv : e (θ.mkQuotient v)
    · exact (hquv (hqu.trans hqv.symm)).elim
    · cases hq : e q
      · exact Or.inl (e.injective (hq.trans hqu.symm))
      · exact Or.inr (e.injective (hq.trans hqv.symm))
    · cases hq : e q
      · exact Or.inr (e.injective (hq.trans hqv.symm))
      · exact Or.inl (e.injective (hq.trans hqu.symm))
    · exact (hquv (hqu.trans hqv.symm)).elim
  ext a b
  simp only [top_apply, iff_true]
  have hqa : α a u ∨ α a v :=
    (huniv (θ.mkQuotient a)).imp (fun h ↦ hθα.le (mkQuotient_eq_iff.mp h))
      (fun h ↦ hθα.le (mkQuotient_eq_iff.mp h))
  have hqb : α b u ∨ α b v :=
    (huniv (θ.mkQuotient b)).imp (fun h ↦ hθα.le (mkQuotient_eq_iff.mp h))
      (fun h ↦ hθα.le (mkQuotient_eq_iff.mp h))
  rcases hqa with hau | hav <;> rcases hqb with hbu | hbv
  · exact α.trans hau (α.symm hbu)
  · exact α.trans hau (α.trans huv_α (α.symm hbv))
  · exact α.trans hav (α.trans (α.symm huv_α) (α.symm hbu))
  · exact α.trans hav (α.symm hbv)

/-- If `θ.Quotient` has cardinality `2`, then `θ` is a prime lattice congruence. -/
theorem isPrime_of_card_quotient_eq_two {θ : LatticeCon L}
    (hcard : Cardinal.mk θ.Quotient = 2) : θ.IsPrime :=
  IsCoatom.isPrime (isCoatom_of_card_quotient_eq_two hcard)

/-- Non-vacuity witness: `LatticeCon.IsPrime` holds for `⊥` on `Bool`. -/
theorem exists_isPrime :
    ∃ (L : Type) (_ : Nontrivial L) (_ : Lattice L) (θ : LatticeCon L), θ.IsPrime := by
  refine ⟨Bool, inferInstance, inferInstance, ⊥, ?_⟩
  apply isPrime_of_card_quotient_eq_two
  have heq : (⊥ : LatticeCon Bool).Quotient ≃ Bool :=
    { toFun := _root_.Quotient.lift id fun _ _ h ↦ h
      invFun := (⊥ : LatticeCon Bool).mkQuotient
      left_inv := fun q ↦ Quotient.ind (fun _ ↦ rfl) q
      right_inv := fun _ ↦ rfl }
  exact (Cardinal.mk_congr heq).trans Cardinal.mk_bool

/-- Non-tautology witness: `LatticeCon.IsPrime` does not hold for `⊤` on `Bool`. -/
theorem exists_not_isPrime :
    ∃ (L : Type) (_ : Nontrivial L) (_ : Lattice L) (θ : LatticeCon L), ¬ θ.IsPrime :=
  ⟨Bool, inferInstance, inferInstance, ⊤, not_isPrime_top⟩

variable (L) in
/-- The prime congruence spectrum $\mathrm{Spec}_{\mathrm{Con}}(L)$ of a lattice `L`, ordered by
inclusion of congruence relations. -/
abbrev PrimeSpec : Type _ :=
  {θ : LatticeCon L // θ.IsPrime}

end LatticeCon

end GeneralPrimeCongruences

section DistribPrimeCongruences

namespace LatticeCon

variable {D : Type*} [DistribLattice D]

/-- In a distributive lattice `D`, `x ⊓ a = y ⊓ a` defines a lattice congruence. -/
def infPrincipalCon (a : D) : LatticeCon D where
  r x y := x ⊓ a = y ⊓ a
  iseqv := ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩
  inf {w x y z} (h₁ : w ⊓ a = x ⊓ a) (h₂ : y ⊓ a = z ⊓ a) := by
    calc (w ⊓ y) ⊓ a = (w ⊓ a) ⊓ (y ⊓ a) := by ac_rfl
      _ = (x ⊓ a) ⊓ (z ⊓ a) := by rw [h₁, h₂]
      _ = (x ⊓ z) ⊓ a := by ac_rfl
  sup {w x y z} (h₁ : w ⊓ a = x ⊓ a) (h₂ : y ⊓ a = z ⊓ a) :=
    (inf_sup_right w y a).trans ((congrArg₂ (· ⊔ ·) h₁ h₂).trans (inf_sup_right x z a).symm)

/-- Underlying relation of `LatticeCon.infPrincipalCon a` on a distributive lattice. -/
lemma infPrincipalCon_def (a : D) :
    (infPrincipalCon a : D → D → Prop) = fun x y ↦ x ⊓ a = y ⊓ a := rfl

/-- Relation criterion for `LatticeCon.infPrincipalCon a`: `x` and `y` are related if and only if
`x ⊓ a = y ⊓ a`. -/
@[simp, grind =]
lemma infPrincipalCon_apply (a x y : D) :
    infPrincipalCon a x y ↔ x ⊓ a = y ⊓ a :=
  of_eq (congrFun₂ (infPrincipalCon_def a) x y)

/-- In a distributive lattice `D`, `x ⊔ a = y ⊔ a` defines a lattice congruence. -/
def supPrincipalCon (a : D) : LatticeCon D where
  r x y := x ⊔ a = y ⊔ a
  iseqv := ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩
  inf {w x y z} (h₁ : w ⊔ a = x ⊔ a) (h₂ : y ⊔ a = z ⊔ a) :=
    (sup_inf_right w y a).trans ((congrArg₂ (· ⊓ ·) h₁ h₂).trans (sup_inf_right x z a).symm)
  sup {w x y z} (h₁ : w ⊔ a = x ⊔ a) (h₂ : y ⊔ a = z ⊔ a) := by
    calc (w ⊔ y) ⊔ a = (w ⊔ a) ⊔ (y ⊔ a) := by ac_rfl
      _ = (x ⊔ a) ⊔ (z ⊔ a) := by rw [h₁, h₂]
      _ = (x ⊔ z) ⊔ a := by ac_rfl

/-- Underlying relation of `LatticeCon.supPrincipalCon a` on a distributive lattice. -/
lemma supPrincipalCon_def (a : D) :
    (supPrincipalCon a : D → D → Prop) = fun x y ↦ x ⊔ a = y ⊔ a := rfl

/-- Relation criterion for `LatticeCon.supPrincipalCon a`: `x` and `y` are related if and only if
`x ⊔ a = y ⊔ a`. -/
@[simp, grind =]
lemma supPrincipalCon_apply (a x y : D) :
    supPrincipalCon a x y ↔ x ⊔ a = y ⊔ a :=
  of_eq (congrFun₂ (supPrincipalCon_def a) x y)

/-- In a distributive lattice `D`, `LatticeCon.infPrincipalCon a` and
`LatticeCon.supPrincipalCon a` meet to `⊥`. -/
lemma infPrincipalCon_inf_supPrincipalCon (a : D) :
    infPrincipalCon a ⊓ supPrincipalCon a = ⊥ :=
  LatticeCon.ext fun x y ↦ by
    rw [inf_rel, infPrincipalCon_apply, supPrincipalCon_apply, bot_apply]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ eq_of_inf_eq_sup_eq h₁ h₂, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

/-- Congruence on a distributive lattice `D` associated to a prime ideal `I : Order.Ideal D`,
relating `x` and `y` if and only if `x ∈ I ↔ y ∈ I`. -/
def conOfPrimeIdeal (I : Order.Ideal D) [hI : I.IsPrime] : LatticeCon D where
  r x y := (x ∈ I ↔ y ∈ I)
  iseqv := ⟨fun _ ↦ Iff.rfl, Iff.symm, Iff.trans⟩
  inf {w x y z} h₁ h₂ := by
    have hmem : ∀ a b : D, a ⊓ b ∈ I ↔ a ∈ I ∨ b ∈ I := fun a b ↦
      ⟨fun h ↦ hI.mem_or_mem h,
       fun h ↦ h.elim (fun ha ↦ I.lower inf_le_left ha) (fun hb ↦ I.lower inf_le_right hb)⟩
    rw [hmem, hmem, h₁, h₂]
  sup {w x y z} h₁ h₂ := by
    rw [Order.Ideal.sup_mem_iff, Order.Ideal.sup_mem_iff, h₁, h₂]

/-- Underlying relation of `LatticeCon.conOfPrimeIdeal I` on a distributive lattice. -/
lemma conOfPrimeIdeal_def (I : Order.Ideal D) [I.IsPrime] :
    (conOfPrimeIdeal I : D → D → Prop) = fun x y ↦ (x ∈ I ↔ y ∈ I) := rfl

/-- Relation criterion for `LatticeCon.conOfPrimeIdeal I`: `x` and `y` are related if and only if
`x ∈ I ↔ y ∈ I`. -/
@[simp, grind =]
lemma conOfPrimeIdeal_apply (I : Order.Ideal D) [I.IsPrime] (x y : D) :
    conOfPrimeIdeal I x y ↔ (x ∈ I ↔ y ∈ I) :=
  of_eq (congrFun₂ (conOfPrimeIdeal_def I) x y)

variable [BoundedOrder D]

/-- Every prime congruence on a bounded distributive lattice `D` partitions elements into the
`⊥`-class and `⊤`-class, with `¬ θ ⊥ ⊤`. -/
theorem distrib_isPrime_dichotomy {θ : LatticeCon D} (hθ : θ.IsPrime) :
    ¬ θ ⊥ ⊤ ∧ ∀ a : D, θ a ⊥ ∨ θ a ⊤ := by
  rw [isPrime_iff] at hθ
  refine ⟨fun hbt ↦ hθ.1 (LatticeCon.ext fun x y ↦ iff_of_true ?_ trivial), fun a ↦ ?_⟩
  · have hx : θ ⊥ x := by simpa using θ.inf hbt (θ.refl x)
    have hy : θ ⊥ y := by simpa using θ.inf hbt (θ.refl y)
    exact θ.trans (θ.symm hx) hy
  · rcases hθ.2 ((infPrincipalCon_inf_supPrincipalCon a).symm ▸ bot_le) with hle | hle
    · have ha : infPrincipalCon a a ⊤ := (inf_idem a).trans (top_inf_eq a).symm
      exact Or.inr (hle ha)
    · have ha : supPrincipalCon a a ⊥ := (sup_idem a).trans (bot_sup_eq a).symm
      exact Or.inl (hle ha)

/-- On a bounded distributive lattice `D`, `LatticeCon.IsPrime` holds if and only if
`θ.Quotient` has cardinality `2`. -/
theorem distrib_isPrime_iff_card_quotient_eq_two {θ : LatticeCon D} :
    θ.IsPrime ↔ Cardinal.mk θ.Quotient = 2 := by
  refine ⟨fun hθ ↦ ?_, isPrime_of_card_quotient_eq_two⟩
  classical
  obtain ⟨hbt, hdich⟩ := distrib_isPrime_dichotomy hθ
  let decTop : D → Bool := fun x ↦ decide (θ x ⊤)
  have heq : θ.Quotient ≃ Bool :=
    { toFun := _root_.Quotient.lift decTop fun x y hxy ↦ by
        simp only [decTop, decide_eq_decide]
        exact ⟨fun hx ↦ θ.trans (θ.symm hxy) hx, fun hy ↦ θ.trans hxy hy⟩
      invFun := fun b ↦ cond b (θ.mkQuotient ⊤) (θ.mkQuotient ⊥)
      left_inv := fun q ↦ Quotient.ind (fun a ↦ by
        change cond (decTop a) (θ.mkQuotient ⊤) (θ.mkQuotient ⊥) = θ.mkQuotient a
        rcases hdich a with ha | ha
        · have hnot : ¬ θ a ⊤ := fun hat ↦ hbt (θ.trans (θ.symm ha) hat)
          dsimp only [decTop]; rw [decide_eq_false hnot]
          exact mkQuotient_eq_iff.mpr (θ.symm ha)
        · dsimp only [decTop]; rw [decide_eq_true ha]
          exact mkQuotient_eq_iff.mpr (θ.symm ha)) q
      right_inv := fun b ↦ by
        cases b
        · exact decide_eq_false hbt
        · exact decide_eq_true (θ.refl ⊤) }
  exact (Cardinal.mk_congr (heq.trans Equiv.ulift.symm)).trans (by simp)

/-- On a bounded distributive lattice `D`, `LatticeCon.IsPrime` is equivalent to `IsCoatom`. -/
theorem distrib_isPrime_iff_isCoatom {θ : LatticeCon D} :
    θ.IsPrime ↔ IsCoatom θ := by
  refine ⟨fun hθ ↦ ?_, IsCoatom.isPrime⟩
  obtain ⟨hbt, hdich⟩ := distrib_isPrime_dichotomy hθ
  refine ⟨fun htop ↦ hbt (htop ▸ trivial), fun α hθα ↦ ?_⟩
  obtain ⟨u, v, huv_α, huv_θ⟩ : ∃ u v : D, α u v ∧ ¬ θ u v := by
    by_contra! hle
    exact hθα.not_ge fun x y hxy ↦ hle x y hxy
  have hbt_α : α ⊥ ⊤ := by
    rcases hdich u with hu | hu <;> rcases hdich v with hv | hv
    · exact (huv_θ (θ.trans hu (θ.symm hv))).elim
    · exact α.trans (hθα.le (θ.symm hu)) (α.trans huv_α (hθα.le hv))
    · exact α.trans (hθα.le (θ.symm hv)) (α.trans (α.symm huv_α) (hθα.le hu))
    · exact (huv_θ (θ.trans hu (θ.symm hv))).elim
  ext x y
  simp only [top_apply, iff_true]
  exact α.trans (by simpa using α.symm (α.inf hbt_α (α.refl x)))
    (by simpa using α.inf hbt_α (α.refl y))

/-- The `⊥`-class `{x | θ x ⊥}` of a congruence `θ` on a bounded distributive lattice as an
`Order.Ideal`. -/
def botIdeal (θ : LatticeCon D) : Order.Ideal D where
  carrier := {x : D | θ x ⊥}
  lower' {x y} hxy (hx : θ x ⊥) := by
    have h1 := θ.inf (θ.refl y) hx
    rwa [inf_eq_left.mpr hxy, inf_bot_eq] at h1
  nonempty' := ⟨⊥, θ.refl ⊥⟩
  directed' x hx y hy :=
    ⟨x ⊔ y, by simpa using θ.sup hx hy, le_sup_left, le_sup_right⟩

/-- Carrier set of `LatticeCon.botIdeal θ` as `{x : D | θ x ⊥}`. -/
lemma botIdeal_def (θ : LatticeCon D) : (botIdeal θ : Set D) = {x : D | θ x ⊥} := rfl

/-- Membership in `LatticeCon.botIdeal θ` holds if and only if `θ x ⊥`. -/
@[simp, grind =]
lemma mem_botIdeal_iff (θ : LatticeCon D) (x : D) :
    x ∈ botIdeal θ ↔ θ x ⊥ :=
  Set.ext_iff.mp (botIdeal_def θ) x

/-- For `θ` in `LatticeCon.PrimeSpec D`, `LatticeCon.botIdeal θ.1` is a prime ideal. -/
theorem isPrime_botIdeal (θ : PrimeSpec D) : (botIdeal θ.val).IsPrime := by
  obtain ⟨hbt, hdich⟩ := distrib_isPrime_dichotomy θ.property
  have hprop : (botIdeal θ.val).IsProper :=
    Order.Ideal.isProper_of_notMem (p := ⊤) fun (h : θ.val ⊤ ⊥) ↦ hbt (θ.val.symm h)
  refine @Order.Ideal.IsPrime.of_mem_or_mem D _ (botIdeal θ.val) hprop fun {x y} hxy ↦ ?_
  by_contra! hnot
  have hx : θ.val x ⊤ := (hdich x).resolve_left hnot.1
  have hy : θ.val y ⊤ := (hdich y).resolve_left hnot.2
  have hxy_top : θ.val (x ⊓ y) ⊤ := by simpa using θ.val.inf hx hy
  exact hbt (θ.val.trans (θ.val.symm hxy) hxy_top)

variable (D) in
/-- Canonical bijection between the prime congruence spectrum `LatticeCon.PrimeSpec D` of a bounded
distributive lattice `D` and the subtype `{I : Order.Ideal D // I.IsPrime}` of prime ideals. -/
def distribPrimeSpecEquivPrimeIdeal :
    PrimeSpec D ≃ {I : Order.Ideal D // I.IsPrime} where
  toFun θ := ⟨botIdeal θ.val, isPrime_botIdeal θ⟩
  invFun I := ⟨@conOfPrimeIdeal D _ I.val I.property, by
    have hI : I.val.IsPrime := I.property
    rw [distrib_isPrime_iff_isCoatom]
    have htop_notMem : (⊤ : D) ∉ I.val := hI.toIsProper.top_notMem
    have hbot_mem : (⊥ : D) ∈ I.val := I.val.bot_mem
    have hbt : ¬ (@conOfPrimeIdeal D _ I.val hI) ⊥ ⊤ := by
      rw [@conOfPrimeIdeal_apply D _ I.val hI]
      simp [hbot_mem, htop_notMem]
    refine ⟨fun htop ↦ hbt (htop ▸ trivial), fun α hα ↦ ?_⟩
    obtain ⟨u, v, huv_α, huv_c⟩ : ∃ u v : D, α u v ∧ ¬ (u ∈ I.val ↔ v ∈ I.val) := by
      by_contra! hle
      exact hα.not_ge fun x y hxy ↦ hle x y hxy
    have hbt_α : α ⊥ ⊤ := by
      by_cases hu : u ∈ I.val <;> by_cases hv : v ∈ I.val
      · exact (huv_c (iff_of_true hu hv)).elim
      · have hu0 : α ⊥ u := hα.le (iff_of_true hbot_mem hu)
        have hv1 : α v ⊤ := hα.le (iff_of_false hv htop_notMem)
        exact α.trans hu0 (α.trans huv_α hv1)
      · have hv0 : α ⊥ v := hα.le (iff_of_true hbot_mem hv)
        have hu1 : α u ⊤ := hα.le (iff_of_false hu htop_notMem)
        exact α.trans hv0 (α.trans (α.symm huv_α) hu1)
      · exact (huv_c (iff_of_false hu hv)).elim
    ext x y
    simp only [top_apply, iff_true]
    exact α.trans (by simpa using α.symm (α.inf hbt_α (α.refl x)))
      (by simpa using α.inf hbt_α (α.refl y))⟩
  left_inv θ := by
    obtain ⟨hbt, hdich⟩ := distrib_isPrime_dichotomy θ.property
    refine Subtype.ext (LatticeCon.ext fun x y ↦ ?_)
    rw [@conOfPrimeIdeal_apply D _ (botIdeal θ.val) (isPrime_botIdeal θ),
      mem_botIdeal_iff, mem_botIdeal_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ⟨fun hx ↦ θ.val.trans (θ.val.symm h) hx, fun hy ↦ θ.val.trans h hy⟩⟩
    rcases hdich x with hx | hx
    · exact θ.val.trans hx (θ.val.symm (h.mp hx))
    · have hxnot : ¬ θ.val x ⊥ := fun h0 ↦ hbt (θ.val.trans (θ.val.symm h0) hx)
      have hynot : ¬ θ.val y ⊥ := fun h0 ↦ hxnot (h.mpr h0)
      exact θ.val.trans hx (θ.val.symm ((hdich y).resolve_left hynot))
  right_inv I := by
    refine Subtype.ext (SetLike.ext fun x ↦ ?_)
    rw [mem_botIdeal_iff, @conOfPrimeIdeal_apply D _ I.val I.property]
    simp [I.val.bot_mem]

/-- Underlying function of `LatticeCon.distribPrimeSpecEquivPrimeIdeal`. -/
lemma distribPrimeSpecEquivPrimeIdeal_def :
    (distribPrimeSpecEquivPrimeIdeal D : PrimeSpec D → {I : Order.Ideal D // I.IsPrime}) =
      fun θ ↦ ⟨botIdeal θ.val, isPrime_botIdeal θ⟩ := rfl

/-- Forward underlying ideal of `LatticeCon.distribPrimeSpecEquivPrimeIdeal`. -/
@[simp, grind =]
lemma distribPrimeSpecEquivPrimeIdeal_apply_coe (θ : PrimeSpec D) :
    (distribPrimeSpecEquivPrimeIdeal D θ).val = botIdeal θ.val :=
  congrArg Subtype.val (congrFun (distribPrimeSpecEquivPrimeIdeal_def (D := D)) θ)

/-- Inverse underlying congruence of `LatticeCon.distribPrimeSpecEquivPrimeIdeal`. -/
@[simp, grind =]
lemma distribPrimeSpecEquivPrimeIdeal_symm_apply_coe (I : {I : Order.Ideal D // I.IsPrime}) :
    ((distribPrimeSpecEquivPrimeIdeal D).symm I).val = @conOfPrimeIdeal D _ I.val I.property := rfl

end LatticeCon

end DistribPrimeCongruences
