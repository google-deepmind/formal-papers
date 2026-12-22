module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Order.Quantale
public import Mathlib.Order.Hom.Order
public import PaperLib.Order.CompleteLattice.ValueQuantale.WellBelow

/-!
# Value Distributive Lattices, Integral and Value Quantales, and Quantale Constructions

This file develops Flagg's (1997) value distributive lattices
(`PaperLib.Order.IsValueDistribLattice`), integral quantales
(`PaperLib.Quantale.IsIntegralQuantale`), and value quantales
(`PaperLib.Quantale.IsValueQuantale`), together with general quantale constructions and Flagg's key
interpolation lemma for open-ball topologies over value quantales, proved on standard Lean axioms.

## Main definitions

- `PaperLib.Order.IsValueDistribLattice`: completely distributive lattices in which `⊥` is well
  below `⊤` and the set of elements well below `⊤` is closed under binary joins `⊔`.
- `PaperLib.Quantale.IsIntegralQuantale`: unital quantales satisfying `(1 : Q) = ⊤`.
- `PaperLib.Quantale.IsValueQuantale`: quantales whose underlying complete lattice is a value
  distributive lattice.
- `PaperLib.Pi.instIsQuantale`: pointwise `IsQuantale` on dependent function spaces `∀ i, Q i`.
- `PaperLib.OrderHom.instCompletelyDistribLattice`: pointwise `CompletelyDistribLattice` on
  `α →o L`.
- `PaperLib.Quantale.PointwiseOrderHom`: wrapper around `α →o Q` carrying pointwise `Semigroup`,
  `Monoid`, `CommMonoid`, `CompleteLattice`, `CompletelyDistribLattice`, and `IsQuantale` instances
  without colliding with composition on `α →o α`, together with
  `PaperLib.Quantale.PointwiseOrderHom.orderIso`.
- `PaperLib.Quantale.FrameQuantale`: wrapper turning any frame `L` into a commutative integral
  quantale `(L, ⊓, ⊤)` (preserving `CompletelyDistribLattice` and `IsValueDistribLattice`),
  together with `PaperLib.Quantale.FrameQuantale.orderIso`.
- `PaperLib.Quantale.AddQuantaleMul`: wrapper turning any additive quantale `(Q, +)` into a
  multiplicative quantale (preserving `Monoid`, `CommMonoid`, `CompleteLattice`,
  `CompletelyDistribLattice`, and `IsValueDistribLattice`), together with
  `PaperLib.Quantale.AddQuantaleMul.orderIso`.

## Main results

- `PaperLib.Order.isValueDistribLattice_iff`, `PaperLib.Order.IsValueDistribLattice.nontrivial`,
  `PaperLib.Order.IsValueDistribLattice.directedOn_wellBelow_top`,
  `PaperLib.Order.IsValueDistribLattice.of_orderIso`,
  `PaperLib.Order.isValueDistribLattice_of_completeLinearOrder`,
  `PaperLib.Order.not_isValueDistribLattice_set`.
- `PaperLib.Quantale.isIntegralQuantale_iff`, `PaperLib.Quantale.IsIntegralQuantale.mul_le_left`,
  `PaperLib.Quantale.IsIntegralQuantale.mul_le_right`,
  `PaperLib.Quantale.IsIntegralQuantale.mul_le_inf`.
- `PaperLib.Quantale.exists_wellBelow_mul_of_wellBelow`,
  `PaperLib.Quantale.exists_mul_wellBelow_of_wellBelow`: Flagg's multiplicative interpolation lemma
  in unital completely distributive quantales.

## References

- R. C. Flagg, *Quantales and continuity spaces*, Algebra Universalis 37 (1997), 257–276,
  DOI: 10.1007/s000120050018.
- F. W. Lawvere, *Metric spaces, generalized logic, and closed categories*, Rend. Sem. Mat. Fis.
  Milano 43 (1973), 135–166, DOI: 10.1007/bf02924844.
- G. N. Raney, *Completely Distributive Complete Lattices*, Proc. Amer. Math. Soc. 3 (1952),
  677–680, DOI: 10.1090/s0002-9939-1952-0052392-3.
- D. Hofmann, G. J. Seal, and W. Tholen (eds.), *Monoidal Topology: A Categorical Approach to
  Order, Metric, and Topology*, Encyclopedia of Mathematics and its Applications 153, Cambridge
  University Press, 2014, DOI: 10.1017/cbo9781107517288.
- G. Gierz, K. H. Hofmann, K. Keimel, J. D. Lawson, M. W. Mislove, and D. S. Scott, *A Compendium
  of Continuous Lattices*, Springer-Verlag, Berlin–New York, 1980, ISBN: 3-540-10111-X,
  DOI: 10.1007/978-3-642-67678-9, MR614752.
- G. Grätzer, *Lattice Theory: Foundation*, Springer, Basel, 2011, ISBN: 978-3-0348-0018-1,
  DOI: 10.1007/978-3-0348-0018-1, MR2768581.
* César López-Pastor, Tatiana Pedraza, Jesús Rodríguez-López, *Quasi-pseudometric modular spaces
  as $\mathscr{Q}$-categories*, arXiv:2604.27588 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace Order

/-- A completely distributive lattice `L` is a **value distributive lattice** (Flagg 1997) if `⊥`
is well below `⊤` and the elements well below `⊤` are closed under binary joins. -/
class IsValueDistribLattice (L : Type*) [CompletelyDistribLattice L] : Prop where
  /-- The bottom element is well below the top element. -/
  bot_wellBelow_top : WellBelow (⊥ : L) (⊤ : L)
  /-- Binary joins of elements well below `⊤` remain well below `⊤`. -/
  sup_wellBelow_top {a b : L} : WellBelow a (⊤ : L) → WellBelow b (⊤ : L) →
    WellBelow (a ⊔ b) (⊤ : L)

/-- Characterization of `PaperLib.Order.IsValueDistribLattice`. -/
theorem isValueDistribLattice_iff {L : Type*} [CompletelyDistribLattice L] :
    IsValueDistribLattice L ↔
      WellBelow (⊥ : L) (⊤ : L) ∧
        ∀ a b : L, WellBelow a (⊤ : L) → WellBelow b (⊤ : L) → WellBelow (a ⊔ b) (⊤ : L) :=
  ⟨fun h ↦ ⟨h.bot_wellBelow_top, fun _ _ ↦ h.sup_wellBelow_top⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun ha hb ↦ h2 _ _ ha hb⟩⟩

/-- Every value distributive lattice is nontrivial. -/
theorem IsValueDistribLattice.nontrivial {L : Type*} [CompletelyDistribLattice L]
    [IsValueDistribLattice L] : Nontrivial L :=
  bot_wellBelow_top_iff.mp IsValueDistribLattice.bot_wellBelow_top

/-- In a value distributive lattice, `{a : L | WellBelow a ⊤}` is upward-directed. -/
theorem IsValueDistribLattice.directedOn_wellBelow_top {L : Type*} [CompletelyDistribLattice L]
    [IsValueDistribLattice L] : DirectedOn (· ≤ ·) {a : L | WellBelow a (⊤ : L)} :=
  fun a ha b hb ↦ ⟨a ⊔ b, IsValueDistribLattice.sup_wellBelow_top ha hb, le_sup_left, le_sup_right⟩

/-- Value distributive lattices are preserved under order isomorphisms. -/
theorem IsValueDistribLattice.of_orderIso {L M : Type*} [CompletelyDistribLattice L]
    [CompletelyDistribLattice M] [IsValueDistribLattice L] (e : L ≃o M) :
    IsValueDistribLattice M where
  bot_wellBelow_top := by
    rw [← e.map_bot, ← e.map_top, PaperLib.OrderIso.wellBelow_iff]
    exact IsValueDistribLattice.bot_wellBelow_top
  sup_wellBelow_top {a b} ha hb := by
    have ha' : WellBelow (e.symm a) (⊤ : L) := by
      rw [← e.symm.map_top, PaperLib.OrderIso.wellBelow_iff]
      exact ha
    have hb' : WellBelow (e.symm b) (⊤ : L) := by
      rw [← e.symm.map_top, PaperLib.OrderIso.wellBelow_iff]
      exact hb
    have hab : WellBelow (e.symm a ⊔ e.symm b) (⊤ : L) :=
      IsValueDistribLattice.sup_wellBelow_top ha' hb'
    rw [← e.map_top, ← e.apply_symm_apply a, ← e.apply_symm_apply b, ← e.map_sup,
      PaperLib.OrderIso.wellBelow_iff]
    exact hab

/-- Every nontrivial complete linear order is a value distributive lattice. -/
instance isValueDistribLattice_of_completeLinearOrder {L : Type*} [CompleteLinearOrder L]
    [Nontrivial L] : IsValueDistribLattice L where
  bot_wellBelow_top := bot_wellBelow_top_iff.mpr inferInstance
  sup_wellBelow_top {a b} ha hb := by
    rcases le_total a b with h | h
    · rwa [sup_eq_right.mpr h]
    · rwa [sup_eq_left.mpr h]

/-- The powerset `Set α` is not a value distributive lattice whenever `α` is nontrivial. -/
theorem not_isValueDistribLattice_set {α : Type*} [Nontrivial α] :
    ¬ IsValueDistribLattice (Set α) := by
  intro h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  have hx : WellBelow ({x} : Set α) (⊤ : Set α) :=
    (wellBelow_set_iff (Set.singleton_nonempty x)).mpr ⟨x, trivial, rfl⟩
  have hy : WellBelow ({y} : Set α) (⊤ : Set α) :=
    (wellBelow_set_iff (Set.singleton_nonempty y)).mpr ⟨y, trivial, rfl⟩
  have hxy_wb : WellBelow ({x} ⊔ {y} : Set α) (⊤ : Set α) := h.sup_wellBelow_top hx hy
  have hne : ({x} ⊔ {y} : Set α).Nonempty := ⟨x, Or.inl rfl⟩
  obtain ⟨b, -, hEq⟩ := (wellBelow_set_iff hne).mp hxy_wb
  have hxb : x = b := Set.mem_singleton_iff.mp (hEq ▸ Or.inl rfl)
  have hyb : y = b := Set.mem_singleton_iff.mp (hEq ▸ Or.inr rfl)
  exact hxy (hxb.trans hyb.symm)

end Order

namespace Pi

/-- Pointwise `IsQuantale` instance on a dependent product `∀ i, Q i` of quantales. -/
scoped instance instIsQuantale {ι : Type*} {Q : ι → Type*} [∀ i, Semigroup (Q i)]
    [∀ i, CompleteLattice (Q i)] [∀ i, IsQuantale (Q i)] : IsQuantale (∀ i, Q i) where
  mul_sSup_distrib f s := funext fun i ↦ by
    simp only [_root_.Pi.mul_apply, sSup_apply, iSup_apply]
    rw [_root_.Quantale.mul_iSup_distrib, iSup_subtype']
  sSup_mul_distrib s f := funext fun i ↦ by
    simp only [_root_.Pi.mul_apply, sSup_apply, iSup_apply]
    rw [_root_.Quantale.iSup_mul_distrib, iSup_subtype']

end Pi

namespace OrderHom

/-- Pointwise `CompletelyDistribLattice` structure on `α →o L` when `L` is completely
distributive. -/
scoped instance instCompletelyDistribLattice {α L : Type*} [Preorder α]
    [CompletelyDistribLattice L] : CompletelyDistribLattice (α →o L) :=
  CompletelyDistribLattice.ofMinimalAxioms
    { iInf_iSup_eq := fun f ↦ by
        ext x
        simp only [_root_.OrderHom.iInf_apply, _root_.OrderHom.iSup_apply, iInf_iSup_eq] }

end OrderHom

namespace Quantale

/-- A unital quantale `Q` is **integral** if its multiplicative identity equals the top element:
`(1 : Q) = ⊤`. -/
class IsIntegralQuantale (Q : Type*) [Monoid Q] [CompleteLattice Q] [IsQuantale Q] : Prop where
  /-- The multiplicative identity equals the top element `⊤`. -/
  one_eq_top : (1 : Q) = ⊤

/-- Characterization of `PaperLib.Quantale.IsIntegralQuantale`. -/
theorem isIntegralQuantale_iff {Q : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q] :
    IsIntegralQuantale Q ↔ (1 : Q) = ⊤ :=
  ⟨fun h ↦ h.one_eq_top, fun h ↦ ⟨h⟩⟩

section Integral

variable {Q : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q] [IsIntegralQuantale Q]

/-- In an integral quantale, `u * v ≤ u`. -/
theorem IsIntegralQuantale.mul_le_left (u v : Q) : u * v ≤ u :=
  (mul_le_mul_right (le_top : v ≤ ⊤) u).trans_eq (by rw [← IsIntegralQuantale.one_eq_top, mul_one])

/-- In an integral quantale, `u * v ≤ v`. -/
theorem IsIntegralQuantale.mul_le_right (u v : Q) : u * v ≤ v :=
  (mul_le_mul_left (le_top : u ≤ ⊤) v).trans_eq (by rw [← IsIntegralQuantale.one_eq_top, one_mul])

/-- In an integral quantale, `u * v ≤ u ⊓ v`. -/
theorem IsIntegralQuantale.mul_le_inf (u v : Q) : u * v ≤ u ⊓ v :=
  le_inf (IsIntegralQuantale.mul_le_left u v) (IsIntegralQuantale.mul_le_right u v)

end Integral

/-- A **value quantale** (Flagg 1997) is a quantale whose underlying lattice is a value
distributive lattice. -/
class IsValueQuantale (Q : Type*) [Semigroup Q] [CompletelyDistribLattice Q]
    [IsQuantale Q] : Prop extends Order.IsValueDistribLattice Q

section FlaggInterpolation

variable {Q : Type*} [Monoid Q] [CompletelyDistribLattice Q] [IsQuantale Q]

/-- **Flagg's interpolation lemma (refined form).** In any unital completely distributive quantale,
whenever `r` is well below `a`, there exist `r'` and `s` such that `r` is well below `r'`, `s` is
well below `⊤`, and `r' ≤ a * s`. -/
theorem exists_wellBelow_mul_of_wellBelow {r a : Q} (hra : Order.WellBelow r a) :
    ∃ r' s : Q, Order.WellBelow r r' ∧ Order.WellBelow s (⊤ : Q) ∧ r' ≤ a * s := by
  obtain ⟨r', hrr', hr'a⟩ := hra.exists_between
  have ha_le : a ≤ sSup ((fun s : Q ↦ a * s) '' {s : Q | Order.WellBelow s (⊤ : Q)}) := by
    calc a = a * 1 := (mul_one a).symm
      _ ≤ a * ⊤ := mul_le_mul_right le_top a
      _ = a * sSup {s : Q | Order.WellBelow s (⊤ : Q)} := by
        rw [← Order.eq_sSup_wellBelow (⊤ : Q)]
      _ = ⨆ s ∈ {s : Q | Order.WellBelow s (⊤ : Q)}, a * s := mul_sSup_distrib
      _ = sSup ((fun s : Q ↦ a * s) '' {s : Q | Order.WellBelow s (⊤ : Q)}) :=
        (sSup_image ..).symm
  obtain ⟨t, ⟨s, hs, rfl⟩, hr's⟩ := hr'a _ ha_le
  exact ⟨r', s, hrr', hs, hr's⟩

/-- **Flagg's interpolation lemma.** In any unital completely distributive quantale, whenever `r` is
well below `a`, there exists `s` well below `⊤` such that `r` is well below `a * s`. -/
theorem exists_mul_wellBelow_of_wellBelow {r a : Q} (hra : Order.WellBelow r a) :
    ∃ s : Q, Order.WellBelow s (⊤ : Q) ∧ Order.WellBelow r (a * s) := by
  obtain ⟨r', s, hrr', hs, hr's⟩ := exists_wellBelow_mul_of_wellBelow hra
  exact ⟨s, hs, hrr'.trans_le hr's⟩

end FlaggInterpolation

section PointwiseOrderHom

/-- Wrapper around `α →o Q` equipping monotone maps into a quantale with **pointwise**
multiplication (avoiding collision with the composition `Monoid` on `α →o α`). -/
@[ext]
structure PointwiseOrderHom (α Q : Type*) [Preorder α] [Preorder Q] where
  /-- The underlying monotone function `α →o Q`. -/
  toOrderHom : α →o Q

namespace PointwiseOrderHom

variable {α Q : Type*} [Preorder α]

section PreorderQ

variable [Preorder Q]

/-- Evaluation of a `PointwiseOrderHom` at a point. -/
instance instFunLike : FunLike (PointwiseOrderHom α Q) α Q where
  coe f := f.toOrderHom
  coe_injective f g h := by
    cases f
    cases g
    congr 1
    exact DFunLike.coe_injective h

/-- Coercion to function agrees with `toOrderHom`. -/
@[simp, grind =]
theorem coe_toOrderHom (f : PointwiseOrderHom α Q) : ⇑f.toOrderHom = f := rfl

/-- Evaluation of `PointwiseOrderHom.mk`. -/
@[simp, grind =]
theorem coe_mk (f : α →o Q) : ⇑(mk f) = f := rfl

/-- Monotonicity of a `PointwiseOrderHom`. -/
theorem monotone (f : PointwiseOrderHom α Q) : Monotone f := f.toOrderHom.monotone

/-- Pointwise `LE` on `PointwiseOrderHom α Q`. -/
instance instLE : LE (PointwiseOrderHom α Q) := ⟨fun f g ↦ f.toOrderHom ≤ g.toOrderHom⟩

/-- Pointwise `LT` on `PointwiseOrderHom α Q`. -/
instance instLT : LT (PointwiseOrderHom α Q) := ⟨fun f g ↦ f.toOrderHom < g.toOrderHom⟩

/-- Characterization of `≤` on `PointwiseOrderHom α Q`. -/
@[grind =]
theorem le_iff {f g : PointwiseOrderHom α Q} : f ≤ g ↔ ∀ x, f x ≤ g x := Iff.rfl

/-- Order isomorphism between `PointwiseOrderHom α Q` and `α →o Q`. -/
@[expose]
def orderIso : PointwiseOrderHom α Q ≃o (α →o Q) where
  toFun := toOrderHom
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Definitional formula for `PointwiseOrderHom.orderIso`. -/
theorem orderIso_def :
    (orderIso : PointwiseOrderHom α Q ≃o (α →o Q)) =
      { toFun := toOrderHom, invFun := mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_rel_iff' := Iff.rfl } := rfl

/-- Evaluation of `PointwiseOrderHom.orderIso`. -/
@[simp, grind =]
theorem orderIso_apply (f : PointwiseOrderHom α Q) : orderIso f = f.toOrderHom := rfl

/-- Evaluation of `PointwiseOrderHom.orderIso.symm`. -/
@[simp, grind =]
theorem orderIso_symm_apply (f : α →o Q) : orderIso.symm f = mk f := rfl

end PreorderQ

/-- Pointwise `PartialOrder` on `PointwiseOrderHom α Q`. -/
instance instPartialOrder [PartialOrder Q] : PartialOrder (PointwiseOrderHom α Q) where
  le_refl a := le_refl a.toOrderHom
  le_trans a b c h1 h2 :=
    le_trans (a := a.toOrderHom) (b := b.toOrderHom) (c := c.toOrderHom) h1 h2
  lt_iff_le_not_ge a b := lt_iff_le_not_ge (a := a.toOrderHom) (b := b.toOrderHom)
  le_antisymm a b h1 h2 :=
    PointwiseOrderHom.ext (le_antisymm (a := a.toOrderHom) (b := b.toOrderHom) h1 h2)

section LatticeQ

variable [CompleteLattice Q]

/-- Pointwise binary join on `PointwiseOrderHom α Q`. -/
instance instMax : Max (PointwiseOrderHom α Q) := ⟨fun f g ↦ ⟨f.toOrderHom ⊔ g.toOrderHom⟩⟩

/-- Pointwise binary meet on `PointwiseOrderHom α Q`. -/
instance instMin : Min (PointwiseOrderHom α Q) := ⟨fun f g ↦ ⟨f.toOrderHom ⊓ g.toOrderHom⟩⟩

/-- Pointwise `sSup` on `PointwiseOrderHom α Q`. -/
instance instSupSet : SupSet (PointwiseOrderHom α Q) :=
  ⟨fun s ↦ ⟨⨆ f ∈ s, f.toOrderHom⟩⟩

/-- Pointwise `sInf` on `PointwiseOrderHom α Q`. -/
instance instInfSet : InfSet (PointwiseOrderHom α Q) :=
  ⟨fun s ↦ ⟨⨅ f ∈ s, f.toOrderHom⟩⟩

/-- Top element of `PointwiseOrderHom α Q`. -/
instance instTop : Top (PointwiseOrderHom α Q) := ⟨⟨⊤⟩⟩

/-- Bottom element of `PointwiseOrderHom α Q`. -/
instance instBot : Bot (PointwiseOrderHom α Q) := ⟨⟨⊥⟩⟩

/-- Pointwise `CompleteLattice` on `PointwiseOrderHom α Q`. -/
instance instCompleteLattice : CompleteLattice (PointwiseOrderHom α Q) :=
  Function.Injective.completeLattice toOrderHom (fun _ _ ↦ PointwiseOrderHom.ext)
    (fun {_ _} ↦ Iff.rfl) (fun {_ _} ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) rfl rfl

/-- Pointwise formula for `sSup` in `PointwiseOrderHom α Q`. -/
@[simp, grind =]
theorem sSup_apply (s : Set (PointwiseOrderHom α Q)) (x : α) :
    sSup s x = ⨆ f ∈ s, f x := by
  change (⨆ f ∈ s, f.toOrderHom) x = ⨆ f ∈ s, f x
  simp only [_root_.OrderHom.iSup_apply, coe_toOrderHom]

/-- Pointwise formula for `iSup` in `PointwiseOrderHom α Q`. -/
@[simp, grind =]
theorem iSup_apply {ι : Sort*} (f : ι → PointwiseOrderHom α Q) (x : α) :
    (⨆ i, f i) x = ⨆ i, f i x := by
  rw [iSup, sSup_apply, iSup_range]

/-- Pointwise formula for `sInf` in `PointwiseOrderHom α Q`. -/
@[simp, grind =]
theorem sInf_apply (s : Set (PointwiseOrderHom α Q)) (x : α) :
    sInf s x = ⨅ f ∈ s, f x := by
  change (⨅ f ∈ s, f.toOrderHom) x = ⨅ f ∈ s, f x
  simp only [_root_.OrderHom.iInf_apply, coe_toOrderHom]

/-- Pointwise formula for `iInf` in `PointwiseOrderHom α Q`. -/
@[simp, grind =]
theorem iInf_apply {ι : Sort*} (f : ι → PointwiseOrderHom α Q) (x : α) :
    (⨅ i, f i) x = ⨅ i, f i x := by
  rw [iInf, sInf_apply, iInf_range]

/-- Evaluation of `⊤` in `PointwiseOrderHom α Q`. -/
@[simp, grind =]
theorem top_apply (x : α) : (⊤ : PointwiseOrderHom α Q) x = ⊤ := rfl

/-- Evaluation of `⊥` in `PointwiseOrderHom α Q`. -/
@[simp, grind =]
theorem bot_apply (x : α) : (⊥ : PointwiseOrderHom α Q) x = ⊥ := rfl

end LatticeQ

/-- Pointwise `CompletelyDistribLattice` on `PointwiseOrderHom α Q`. -/
instance instCompletelyDistribLattice [CompletelyDistribLattice Q] :
    CompletelyDistribLattice (PointwiseOrderHom α Q) :=
  CompletelyDistribLattice.ofMinimalAxioms
    { iInf_iSup_eq := fun f ↦ DFunLike.ext _ _ fun x ↦ by
        simp only [iInf_apply, iSup_apply, iInf_iSup_eq] }

section QuantaleQ

/-- Pointwise multiplication on `PointwiseOrderHom α Q` when multiplication on `Q` is monotone. -/
instance instMul [Preorder Q] [Mul Q] [MulLeftMono Q] [MulRightMono Q] :
    Mul (PointwiseOrderHom α Q) :=
  ⟨fun f g ↦ ⟨⟨fun x ↦ f x * g x, fun _ _ h ↦ mul_le_mul' (f.monotone h) (g.monotone h)⟩⟩⟩

/-- Pointwise formula for multiplication in `PointwiseOrderHom α Q`. -/
@[simp, grind =]
theorem mul_apply [Preorder Q] [Mul Q] [MulLeftMono Q] [MulRightMono Q]
    (f g : PointwiseOrderHom α Q) (x : α) : (f * g) x = f x * g x := rfl

/-- Pointwise `Semigroup` on `PointwiseOrderHom α Q`. -/
instance instSemigroup [Preorder Q] [Semigroup Q] [MulLeftMono Q] [MulRightMono Q] :
    Semigroup (PointwiseOrderHom α Q) where
  mul_assoc f g h := DFunLike.ext _ _ fun x ↦ mul_assoc (f x) (g x) (h x)

/-- Pointwise `One` on `PointwiseOrderHom α Q`. -/
instance instOne [Preorder Q] [One Q] : One (PointwiseOrderHom α Q) :=
  ⟨⟨_root_.OrderHom.const α (1 : Q)⟩⟩

/-- Pointwise formula for `1` in `PointwiseOrderHom α Q`. -/
@[simp, grind =]
theorem one_apply [Preorder Q] [One Q] (x : α) : (1 : PointwiseOrderHom α Q) x = 1 := rfl

/-- Pointwise `Monoid` on `PointwiseOrderHom α Q`. -/
instance instMonoid [Preorder Q] [Monoid Q] [MulLeftMono Q] [MulRightMono Q] :
    Monoid (PointwiseOrderHom α Q) where
  one_mul f := DFunLike.ext _ _ fun x ↦ one_mul (f x)
  mul_one f := DFunLike.ext _ _ fun x ↦ mul_one (f x)

/-- Pointwise `CommMonoid` on `PointwiseOrderHom α Q`. -/
instance instCommMonoid [Preorder Q] [CommMonoid Q] [MulLeftMono Q] [MulRightMono Q] :
    CommMonoid (PointwiseOrderHom α Q) where
  mul_comm f g := DFunLike.ext _ _ fun x ↦ mul_comm (f x) (g x)

/-- Pointwise `IsQuantale` on `PointwiseOrderHom α Q`. -/
instance instIsQuantale [Semigroup Q] [CompleteLattice Q] [IsQuantale Q] :
    IsQuantale (PointwiseOrderHom α Q) where
  mul_sSup_distrib f s := DFunLike.ext _ _ fun x ↦ by
    rw [mul_apply, sSup_apply, ← sSup_image, mul_sSup_distrib, iSup_image]
    simp only [iSup_apply, mul_apply]
  sSup_mul_distrib s f := DFunLike.ext _ _ fun x ↦ by
    rw [mul_apply, sSup_apply, ← sSup_image, sSup_mul_distrib, iSup_image]
    simp only [iSup_apply, mul_apply]

/-- Pointwise `IsIntegralQuantale` on `PointwiseOrderHom α Q`. -/
instance instIsIntegralQuantale [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    [IsIntegralQuantale Q] : IsIntegralQuantale (PointwiseOrderHom α Q) where
  one_eq_top := DFunLike.ext _ _ fun _ ↦ by
    rw [one_apply, top_apply, IsIntegralQuantale.one_eq_top]

end QuantaleQ

end PointwiseOrderHom

end PointwiseOrderHom

section FrameQuantale

/-- Wrapper turning any frame `L` into a commutative integral quantale with multiplication `⊓`
and unit `⊤` (avoiding typeclass diamonds with existing `Monoid` structures on `L`). -/
@[ext]
structure FrameQuantale (L : Type*) where
  /-- The underlying element of the frame `L`. -/
  val : L

namespace FrameQuantale

variable {L : Type*}

/-- Pointwise `LE` on `FrameQuantale L`. -/
instance instLE [LE L] : LE (FrameQuantale L) := ⟨fun a b ↦ a.val ≤ b.val⟩

/-- Pointwise `LT` on `FrameQuantale L`. -/
instance instLT [LT L] : LT (FrameQuantale L) := ⟨fun a b ↦ a.val < b.val⟩

/-- Characterization of `≤` on `FrameQuantale L`. -/
@[simp, grind =]
theorem le_iff [LE L] {a b : FrameQuantale L} : a ≤ b ↔ a.val ≤ b.val := Iff.rfl

/-- Characterization of `<` on `FrameQuantale L`. -/
@[simp, grind =]
theorem lt_iff [LT L] {a b : FrameQuantale L} : a < b ↔ a.val < b.val := Iff.rfl

/-- Order isomorphism between `FrameQuantale L` and `L`. -/
@[expose]
def orderIso [LE L] : FrameQuantale L ≃o L where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Definitional formula for `FrameQuantale.orderIso`. -/
theorem orderIso_def [LE L] :
    (orderIso : FrameQuantale L ≃o L) =
      { toFun := val, invFun := mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_rel_iff' := Iff.rfl } := rfl

/-- Evaluation of `FrameQuantale.orderIso`. -/
@[simp, grind =]
theorem orderIso_apply [LE L] (a : FrameQuantale L) : orderIso a = a.val := rfl

/-- Evaluation of `FrameQuantale.orderIso.symm`. -/
@[simp, grind =]
theorem orderIso_symm_apply [LE L] (a : L) : orderIso.symm a = mk a := rfl

section CompleteLatticeL

variable [CompleteLattice L]

/-- Binary join on `FrameQuantale L`. -/
instance instMax : Max (FrameQuantale L) := ⟨fun a b ↦ ⟨a.val ⊔ b.val⟩⟩

/-- Binary meet on `FrameQuantale L`. -/
instance instMin : Min (FrameQuantale L) := ⟨fun a b ↦ ⟨a.val ⊓ b.val⟩⟩

/-- `sSup` on `FrameQuantale L`. -/
instance instSupSet : SupSet (FrameQuantale L) := ⟨fun s ↦ ⟨⨆ a ∈ s, a.val⟩⟩

/-- `sInf` on `FrameQuantale L`. -/
instance instInfSet : InfSet (FrameQuantale L) := ⟨fun s ↦ ⟨⨅ a ∈ s, a.val⟩⟩

/-- Top element of `FrameQuantale L`. -/
instance instTop : Top (FrameQuantale L) := ⟨⟨⊤⟩⟩

/-- Bottom element of `FrameQuantale L`. -/
instance instBot : Bot (FrameQuantale L) := ⟨⟨⊥⟩⟩

/-- `CompleteLattice` structure on `FrameQuantale L`. -/
instance instCompleteLattice : CompleteLattice (FrameQuantale L) :=
  Function.Injective.completeLattice val (fun _ _ ↦ FrameQuantale.ext)
    (fun {_ _} ↦ Iff.rfl) (fun {_ _} ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) rfl rfl

/-- `val` of `⊤`. -/
@[simp, grind =]
theorem val_top : (⊤ : FrameQuantale L).val = ⊤ := rfl

/-- `val` of `⊥`. -/
@[simp, grind =]
theorem val_bot : (⊥ : FrameQuantale L).val = ⊥ := rfl

/-- `val` of `⊔`. -/
@[simp, grind =]
theorem val_sup (a b : FrameQuantale L) : (a ⊔ b).val = a.val ⊔ b.val := rfl

/-- `val` of `⊓`. -/
@[simp, grind =]
theorem val_inf (a b : FrameQuantale L) : (a ⊓ b).val = a.val ⊓ b.val := rfl

/-- `val` of `sSup`. -/
@[simp, grind =]
theorem val_sSup (s : Set (FrameQuantale L)) : (sSup s).val = ⨆ a ∈ s, a.val := rfl

/-- `val` of `iSup`. -/
@[simp, grind =]
theorem val_iSup {ι : Sort*} (f : ι → FrameQuantale L) : (⨆ i, f i).val = ⨆ i, (f i).val := by
  rw [iSup, val_sSup, iSup_range]

/-- `val` of `sInf`. -/
@[simp, grind =]
theorem val_sInf (s : Set (FrameQuantale L)) : (sInf s).val = ⨅ a ∈ s, a.val := rfl

/-- `val` of `iInf`. -/
@[simp, grind =]
theorem val_iInf {ι : Sort*} (f : ι → FrameQuantale L) : (⨅ i, f i).val = ⨅ i, (f i).val := by
  rw [iInf, val_sInf, iInf_range]

end CompleteLatticeL

/-- Multiplication in `FrameQuantale L` is binary meet `⊓`. -/
instance instMul [Min L] : Mul (FrameQuantale L) := ⟨fun a b ↦ ⟨a.val ⊓ b.val⟩⟩

/-- Multiplicative unit in `FrameQuantale L` is `⊤`. -/
instance instOne [Top L] : One (FrameQuantale L) := ⟨⟨⊤⟩⟩

/-- `val` of multiplication in `FrameQuantale L`. -/
@[simp, grind =]
theorem val_mul [Min L] (a b : FrameQuantale L) : (a * b).val = a.val ⊓ b.val := rfl

/-- `val` of `1` in `FrameQuantale L`. -/
@[simp, grind =]
theorem val_one [Top L] : (1 : FrameQuantale L).val = ⊤ := rfl

/-- `CommMonoid` structure on `FrameQuantale L` for any complete lattice `L`. -/
instance instCommMonoid [CompleteLattice L] : CommMonoid (FrameQuantale L) where
  mul_assoc _ _ _ := FrameQuantale.ext (inf_assoc ..)
  one_mul _ := FrameQuantale.ext (top_inf_eq _)
  mul_one _ := FrameQuantale.ext (inf_top_eq _)
  mul_comm _ _ := FrameQuantale.ext (inf_comm ..)

/-- Every frame `L` yields a commutative quantale `FrameQuantale L` under `⊓`. -/
instance instIsQuantale [_root_.Order.Frame L] : IsQuantale (FrameQuantale L) where
  mul_sSup_distrib a s := FrameQuantale.ext <| by
    rw [val_mul, val_sSup, ← sSup_image, inf_sSup_eq, iSup_image]
    simp only [val_iSup, val_mul]
  sSup_mul_distrib s a := FrameQuantale.ext <| by
    rw [val_mul, val_sSup, ← sSup_image, sSup_inf_eq, iSup_image]
    simp only [val_iSup, val_mul]

/-- `FrameQuantale L` is always an integral quantale. -/
instance instIsIntegralQuantale [_root_.Order.Frame L] :
    IsIntegralQuantale (FrameQuantale L) where
  one_eq_top := FrameQuantale.ext rfl

/-- `CompletelyDistribLattice` lifts from `L` to `FrameQuantale L`. -/
instance instCompletelyDistribLattice [CompletelyDistribLattice L] :
    CompletelyDistribLattice (FrameQuantale L) :=
  CompletelyDistribLattice.ofMinimalAxioms
    { iInf_iSup_eq := fun f ↦ FrameQuantale.ext <| by
        simp only [val_iInf, val_iSup, iInf_iSup_eq] }

/-- `PaperLib.Order.IsValueDistribLattice` lifts from `L` to `FrameQuantale L`. -/
instance instIsValueDistribLattice [CompletelyDistribLattice L] [Order.IsValueDistribLattice L] :
    Order.IsValueDistribLattice (FrameQuantale L) :=
  Order.IsValueDistribLattice.of_orderIso
    { toFun := mk, invFun := val, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_rel_iff' := Iff.rfl }

/-- `IsValueQuantale` lifts from a value distributive lattice `L` to `FrameQuantale L`. -/
instance instIsValueQuantale [CompletelyDistribLattice L] [Order.IsValueDistribLattice L] :
    IsValueQuantale (FrameQuantale L) where

end FrameQuantale

end FrameQuantale

section AddQuantaleMul

/-- Wrapper turning an additive quantale `(Q, +)` into a multiplicative quantale `(Q, *)` while
preserving its order, complete lattice, complete distributivity, and value-lattice structures. -/
@[ext]
structure AddQuantaleMul (Q : Type*) where
  /-- The underlying element of the additive quantale `Q`. -/
  val : Q

namespace AddQuantaleMul

variable {Q : Type*}

/-- Pointwise `LE` on `AddQuantaleMul Q`. -/
instance instLE [LE Q] : LE (AddQuantaleMul Q) := ⟨fun a b ↦ a.val ≤ b.val⟩

/-- Pointwise `LT` on `AddQuantaleMul Q`. -/
instance instLT [LT Q] : LT (AddQuantaleMul Q) := ⟨fun a b ↦ a.val < b.val⟩

/-- Characterization of `≤` on `AddQuantaleMul Q`. -/
@[simp, grind =]
theorem le_iff [LE Q] {a b : AddQuantaleMul Q} : a ≤ b ↔ a.val ≤ b.val := Iff.rfl

/-- Characterization of `<` on `AddQuantaleMul Q`. -/
@[simp, grind =]
theorem lt_iff [LT Q] {a b : AddQuantaleMul Q} : a < b ↔ a.val < b.val := Iff.rfl

/-- Order isomorphism between `AddQuantaleMul Q` and `Q`. -/
@[expose]
def orderIso [LE Q] : AddQuantaleMul Q ≃o Q where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Definitional formula for `AddQuantaleMul.orderIso`. -/
theorem orderIso_def [LE Q] :
    (orderIso : AddQuantaleMul Q ≃o Q) =
      { toFun := val, invFun := mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_rel_iff' := Iff.rfl } := rfl

/-- Evaluation of `AddQuantaleMul.orderIso`. -/
@[simp, grind =]
theorem orderIso_apply [LE Q] (a : AddQuantaleMul Q) : orderIso a = a.val := rfl

/-- Evaluation of `AddQuantaleMul.orderIso.symm`. -/
@[simp, grind =]
theorem orderIso_symm_apply [LE Q] (a : Q) : orderIso.symm a = mk a := rfl

section CompleteLatticeQ

variable [CompleteLattice Q]

/-- Binary join on `AddQuantaleMul Q`. -/
instance instMax : Max (AddQuantaleMul Q) := ⟨fun a b ↦ ⟨a.val ⊔ b.val⟩⟩

/-- Binary meet on `AddQuantaleMul Q`. -/
instance instMin : Min (AddQuantaleMul Q) := ⟨fun a b ↦ ⟨a.val ⊓ b.val⟩⟩

/-- `sSup` on `AddQuantaleMul Q`. -/
instance instSupSet : SupSet (AddQuantaleMul Q) := ⟨fun s ↦ ⟨⨆ a ∈ s, a.val⟩⟩

/-- `sInf` on `AddQuantaleMul Q`. -/
instance instInfSet : InfSet (AddQuantaleMul Q) := ⟨fun s ↦ ⟨⨅ a ∈ s, a.val⟩⟩

/-- Top element of `AddQuantaleMul Q`. -/
instance instTop : Top (AddQuantaleMul Q) := ⟨⟨⊤⟩⟩

/-- Bottom element of `AddQuantaleMul Q`. -/
instance instBot : Bot (AddQuantaleMul Q) := ⟨⟨⊥⟩⟩

/-- `CompleteLattice` structure on `AddQuantaleMul Q`. -/
instance instCompleteLattice : CompleteLattice (AddQuantaleMul Q) :=
  Function.Injective.completeLattice val (fun _ _ ↦ AddQuantaleMul.ext)
    (fun {_ _} ↦ Iff.rfl) (fun {_ _} ↦ Iff.rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) rfl rfl

/-- `val` of `⊤`. -/
@[simp, grind =]
theorem val_top : (⊤ : AddQuantaleMul Q).val = ⊤ := rfl

/-- `val` of `⊥`. -/
@[simp, grind =]
theorem val_bot : (⊥ : AddQuantaleMul Q).val = ⊥ := rfl

/-- `val` of `sSup`. -/
@[simp, grind =]
theorem val_sSup (s : Set (AddQuantaleMul Q)) : (sSup s).val = ⨆ a ∈ s, a.val := rfl

/-- `val` of `iSup`. -/
@[simp, grind =]
theorem val_iSup {ι : Sort*} (f : ι → AddQuantaleMul Q) : (⨆ i, f i).val = ⨆ i, (f i).val := by
  rw [iSup, val_sSup, iSup_range]

/-- `val` of `sInf`. -/
@[simp, grind =]
theorem val_sInf (s : Set (AddQuantaleMul Q)) : (sInf s).val = ⨅ a ∈ s, a.val := rfl

/-- `val` of `iInf`. -/
@[simp, grind =]
theorem val_iInf {ι : Sort*} (f : ι → AddQuantaleMul Q) : (⨅ i, f i).val = ⨅ i, (f i).val := by
  rw [iInf, val_sInf, iInf_range]

end CompleteLatticeQ

/-- Multiplication on `AddQuantaleMul Q` is addition in `Q`. -/
instance instMul [Add Q] : Mul (AddQuantaleMul Q) := ⟨fun a b ↦ ⟨a.val + b.val⟩⟩

/-- Unit on `AddQuantaleMul Q` is `0` in `Q`. -/
instance instOne [Zero Q] : One (AddQuantaleMul Q) := ⟨⟨0⟩⟩

/-- `val` of multiplication on `AddQuantaleMul Q`. -/
@[simp, grind =]
theorem val_mul [Add Q] (a b : AddQuantaleMul Q) : (a * b).val = a.val + b.val := rfl

/-- `val` of `1` on `AddQuantaleMul Q`. -/
@[simp, grind =]
theorem val_one [Zero Q] : (1 : AddQuantaleMul Q).val = 0 := rfl

/-- `Semigroup` on `AddQuantaleMul Q` from `AddSemigroup Q`. -/
instance instSemigroup [AddSemigroup Q] : Semigroup (AddQuantaleMul Q) where
  mul_assoc _ _ _ := AddQuantaleMul.ext (add_assoc ..)

/-- `Monoid` on `AddQuantaleMul Q` from `AddMonoid Q`. -/
instance instMonoid [AddMonoid Q] : Monoid (AddQuantaleMul Q) where
  one_mul _ := AddQuantaleMul.ext (zero_add _)
  mul_one _ := AddQuantaleMul.ext (add_zero _)

/-- `CommMonoid` on `AddQuantaleMul Q` from `AddCommMonoid Q`. -/
instance instCommMonoid [AddCommMonoid Q] : CommMonoid (AddQuantaleMul Q) where
  mul_comm _ _ := AddQuantaleMul.ext (add_comm ..)

/-- `IsQuantale` on `AddQuantaleMul Q` from `IsAddQuantale Q`. -/
instance instIsQuantale [AddSemigroup Q] [CompleteLattice Q] [IsAddQuantale Q] :
    IsQuantale (AddQuantaleMul Q) where
  mul_sSup_distrib a s := AddQuantaleMul.ext <| by
    rw [val_mul, val_sSup, ← sSup_image, add_sSup_distrib, iSup_image]
    simp only [val_iSup, val_mul]
  sSup_mul_distrib s a := AddQuantaleMul.ext <| by
    rw [val_mul, val_sSup, ← sSup_image, sSup_add_distrib, iSup_image]
    simp only [val_iSup, val_mul]

/-- `CompletelyDistribLattice` lifts from `Q` to `AddQuantaleMul Q`. -/
instance instCompletelyDistribLattice [CompletelyDistribLattice Q] :
    CompletelyDistribLattice (AddQuantaleMul Q) :=
  CompletelyDistribLattice.ofMinimalAxioms
    { iInf_iSup_eq := fun f ↦ AddQuantaleMul.ext <| by
        simp only [val_iInf, val_iSup, iInf_iSup_eq] }

/-- `PaperLib.Order.IsValueDistribLattice` lifts from `Q` to `AddQuantaleMul Q`. -/
instance instIsValueDistribLattice [CompletelyDistribLattice Q] [Order.IsValueDistribLattice Q] :
    Order.IsValueDistribLattice (AddQuantaleMul Q) :=
  Order.IsValueDistribLattice.of_orderIso
    { toFun := mk, invFun := val, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_rel_iff' := Iff.rfl }

/-- `IsValueQuantale` lifts from an additive value quantale `Q` to `AddQuantaleMul Q`. -/
instance instIsValueQuantale [AddSemigroup Q] [CompletelyDistribLattice Q] [IsAddQuantale Q]
    [Order.IsValueDistribLattice Q] : IsValueQuantale (AddQuantaleMul Q) where

end AddQuantaleMul

end AddQuantaleMul

end Quantale

end PaperLib
