module

public import PaperLib.Order.FreeLattice.Bounded
public import PaperLib.Order.Lattice.CongruenceQuotient
public import Mathlib.Data.Bool.Basic
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Order.Antichain

/-!
# Alan Day's Interval Doubling Construction and Boundedness Preservation

This module formalizes Alan Day's interval doubling construction `Lattice.IntervalDoubling L a b`
on any lattice `L` for a closed interval `Set.Icc a b`, proving:

1. `Lattice.IntervalDoubling L a b` is a `Lattice` with canonical surjective lattice epimorphism
   `Lattice.IntervalDoubling.proj: LatticeHom (IntervalDoubling L a b) L`
.
2. Exact characterization of `SupIrred` elements and the `JoinDep` relation in `IntervalDoubling`
   (`IntervalDoubling.supIrred_liftFalse_iff`, `IntervalDoubling.joinDep_liftFalse_iff`,
   `IntervalDoubling.exists_infinite_joinDep_chain_iff`).
3. Finite-cardinality preservation (`IntervalDoubling.instFinite`) and Day's boundedness
   preservation and reflection under interval doubling (`IntervalDoubling.lowerD_eq_univ_iff`,
   `IntervalDoubling.upperD_eq_univ_iff`, `IntervalDoubling.isBoundedLattice_iff`).

## Main declarations

- `Lattice.IntervalDoubling`, `Lattice.IntervalDoubling.val`,
  `Lattice.IntervalDoubling.instLattice`, `Lattice.IntervalDoubling.proj`,
  `Lattice.IntervalDoubling.proj_surjective`, `Lattice.IntervalDoubling.dualOrderIso`:
  Day's doubled lattice `L[I]` on an interval `I = [a, b]`, canonical epimorphism `L[I] ↠ L`,
  and order-dual isomorphism `(L[a, b])ᵒᵈ ≃o Lᵒᵈ[b, a]`.
- `Lattice.IntervalDoubling.instFinite`,
  `Lattice.IntervalDoubling.supIrred_liftFalse_iff`,
  `Lattice.IntervalDoubling.joinDep_liftFalse_iff`,
  `Lattice.IntervalDoubling.exists_infinite_joinDep_chain_iff`,
  `Lattice.IntervalDoubling.lowerD_eq_univ_iff`,
  `Lattice.IntervalDoubling.upperD_eq_univ_iff`,
  `Lattice.IntervalDoubling.isBoundedLattice_iff`: finiteness, `JoinDep` transfer, and
  preservation/reflection of `D(L) = Set.univ`, `D^d(L) = Set.univ`, and boundedness.

## References

* J. B. Nation, Gianluca Paolini, *Elementary properties of free lattices II: Decidability of
  the universal theory*, arXiv:2504.09128 (2025) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace Lattice

section IntervalDoubling

/-- Carrier of Alan Day's interval doubling `L[a, b]`: elements outside `Set.Icc a b` remain
singletons, while elements of `Set.Icc a b` are doubled into `Set.Icc a b × Bool`. -/
inductive IntervalDoubling (L : Type*) [Preorder L] (a b : L) : Type _
  | outside (x : L) (hx : x ∉ Set.Icc a b) : IntervalDoubling L a b
  | inIcc (x : L) (hx : x ∈ Set.Icc a b) (j : Bool) : IntervalDoubling L a b
  deriving DecidableEq

namespace IntervalDoubling

variable {L : Type*}

section Preorder

variable [Preorder L] {a b : L}

/-- Natural projection `λ : L[a, b] → L` forgetting the doubling bit on `[a, b]`. -/
def val : IntervalDoubling L a b → L
  | outside x _ => x
  | inIcc x _ _ => x

@[simp, grind =]
lemma val_outside {x : L} (hx : x ∉ Set.Icc a b) : (outside x hx).val = x := rfl

@[simp, grind =]
lemma val_inIcc {x : L} (hx : x ∈ Set.Icc a b) (j : Bool) : (inIcc x hx j).val = x := rfl

lemma val_surjective : Function.Surjective (val : IntervalDoubling L a b → L) := fun x ↦ by
  by_cases hx : x ∈ Set.Icc a b
  · exact ⟨inIcc x hx false, rfl⟩
  · exact ⟨outside x hx, rfl⟩

/-- Day's partial order on `L[a, b]`. -/
protected def le (p q : IntervalDoubling L a b) : Prop :=
  match p, q with
  | outside x _, outside y _ => x ≤ y
  | inIcc x _ i, inIcc y _ j => x ≤ y ∧ i ≤ j
  | outside x _, inIcc y _ _ => x ≤ y
  | inIcc x _ _, outside y _ => x ≤ y

/-- Order relation `≤` on `IntervalDoubling L a b`. -/
instance instLE : LE (IntervalDoubling L a b) := ⟨IntervalDoubling.le⟩

lemma le_def {p q : IntervalDoubling L a b} :
    p ≤ q ↔ match p, q with
      | outside x _, outside y _ => x ≤ y
      | inIcc x _ i, inIcc y _ j => x ≤ y ∧ i ≤ j
      | outside x _, inIcc y _ _ => x ≤ y
      | inIcc x _ _, outside y _ => x ≤ y := Iff.rfl

@[simp, grind =]
lemma outside_le_outside {x y : L} (hx : x ∉ Set.Icc a b) (hy : y ∉ Set.Icc a b) :
    outside x hx ≤ outside y hy ↔ x ≤ y := Iff.rfl

@[simp, grind =]
lemma inIcc_le_inIcc {x y : L} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (i j : Bool) :
    inIcc x hx i ≤ inIcc y hy j ↔ x ≤ y ∧ i ≤ j := Iff.rfl

@[simp, grind =]
lemma outside_le_inIcc {x y : L} (hx : x ∉ Set.Icc a b) (hy : y ∈ Set.Icc a b) (j : Bool) :
    outside x hx ≤ inIcc y hy j ↔ x ≤ y := Iff.rfl

@[simp, grind =]
lemma inIcc_le_outside {x y : L} (hx : x ∈ Set.Icc a b) (hy : y ∉ Set.Icc a b) (i : Bool) :
    inIcc x hx i ≤ outside y hy ↔ x ≤ y := Iff.rfl

lemma val_le_val_of_le {p q : IntervalDoubling L a b} (h : p ≤ q) : p.val ≤ q.val := by
  cases p <;> cases q <;> simp only [le_def, val_outside, val_inIcc] at h ⊢
  · exact h
  · exact h
  · exact h
  · exact h.1

/-- Preorder structure on `IntervalDoubling L a b`. -/
instance instPreorder : Preorder (IntervalDoubling L a b) where
  le := (· ≤ ·)
  le_refl p := by cases p <;> simp
  le_trans p q r hpq hqr := by
    cases p with
    | outside x hx =>
      cases q with
      | outside y hy =>
        cases r with
        | outside z hz => exact hpq.trans hqr
        | inIcc z hz k => exact hpq.trans hqr
      | inIcc y hy j =>
        cases r with
        | outside z hz => exact hpq.trans hqr
        | inIcc z hz k => exact hpq.trans hqr.1
    | inIcc x hx i =>
      cases q with
      | outside y hy =>
        cases r with
        | outside z hz => exact hpq.trans hqr
        | inIcc z hz k =>
          exfalso; exact hy ⟨hx.1.trans hpq, hqr.trans hz.2⟩
      | inIcc y hy j =>
        cases r with
        | outside z hz => exact hpq.1.trans hqr
        | inIcc z hz k => exact ⟨hpq.1.trans hqr.1, hpq.2.trans hqr.2⟩

end Preorder

/-- Order-dual isomorphism `(L[a, b])ᵒᵈ ≃o Lᵒᵈ[toDual b, toDual a]`. -/
def dualOrderIso (L : Type*) [Preorder L] (a b : L) :
    (IntervalDoubling L a b)ᵒᵈ ≃o
      IntervalDoubling Lᵒᵈ (OrderDual.toDual b) (OrderDual.toDual a) where
  toFun p := match OrderDual.ofDual p with
    | outside x hx => outside (OrderDual.toDual x) fun h ↦ hx ⟨h.2, h.1⟩
    | inIcc x hx j => inIcc (OrderDual.toDual x) ⟨hx.2, hx.1⟩ (!j)
  invFun q := OrderDual.toDual (match q with
    | outside x hx => outside (OrderDual.ofDual x) fun h ↦ hx ⟨h.2, h.1⟩
    | inIcc x hx j => inIcc (OrderDual.ofDual x) ⟨hx.2, hx.1⟩ (!j))
  left_inv p := by
    cases p using OrderDual.rec with
    | toDual p => cases p <;> simp
  right_inv q := by cases q <;> simp
  map_rel_iff' {p q} := by
    cases p using OrderDual.rec with
    | toDual p =>
      cases q using OrderDual.rec with
      | toDual q =>
        cases p with
        | outside x hx =>
          cases q with
          | outside y hy => rfl
          | inIcc y hy j => rfl
        | inIcc x hx i =>
          cases q with
          | outside y hy => rfl
          | inIcc y hy j =>
            cases i <;> cases j <;>
              exact Iff.trans (inIcc_le_inIcc (L := Lᵒᵈ) _ _ _ _)
                (by simp [OrderDual.toDual_le_toDual])

section PartialOrder

variable [PartialOrder L] {a b : L}

/-- Partial order structure on `IntervalDoubling L a b`. -/
instance instPartialOrder : PartialOrder (IntervalDoubling L a b) where
  le_antisymm p q hpq hqp := by
    cases p with
    | outside x hx =>
      cases q with
      | outside y hy =>
        have hxy : x = y := le_antisymm hpq hqp
        subst hxy; rfl
      | inIcc y hy j =>
        have hxy : x = y := le_antisymm hpq hqp
        exact absurd (hxy ▸ hy) hx
    | inIcc x hx i =>
      cases q with
      | outside y hy =>
        have hxy : x = y := le_antisymm hpq hqp
        exact absurd (hxy ▸ hx) hy
      | inIcc y hy j =>
        have hxy : x = y := le_antisymm hpq.1 hqp.1
        have hij : i = j := le_antisymm hpq.2 hqp.2
        subst hxy hij; rfl

end PartialOrder

section Lattice

variable [Lattice L] {a b : L}

/-- Auxiliary join on `L[a, b]`. -/
noncomputable def supAux (p q : IntervalDoubling L a b) : IntervalDoubling L a b := by
  classical
  exact if h : p.val ⊔ q.val ∈ Set.Icc a b then
    inIcc (p.val ⊔ q.val) h
      (match p, q with
      | inIcc _ _ i, inIcc _ _ j => i || j
      | inIcc _ _ i, outside _ _ => i
      | outside _ _, inIcc _ _ j => j
      | outside _ _, outside _ _ => false)
  else
    outside (p.val ⊔ q.val) h

/-- Auxiliary meet on `L[a, b]`. -/
noncomputable def infAux (p q : IntervalDoubling L a b) : IntervalDoubling L a b := by
  classical
  exact if h : p.val ⊓ q.val ∈ Set.Icc a b then
    inIcc (p.val ⊓ q.val) h
      (match p, q with
      | inIcc _ _ i, inIcc _ _ j => i && j
      | inIcc _ _ i, outside _ _ => i
      | outside _ _, inIcc _ _ j => j
      | outside _ _, outside _ _ => true)
  else
    outside (p.val ⊓ q.val) h

@[simp]
lemma val_supAux (p q : IntervalDoubling L a b) : (supAux p q).val = p.val ⊔ q.val := by
  dsimp [supAux]; split_ifs <;> rfl

@[simp]
lemma val_infAux (p q : IntervalDoubling L a b) : (infAux p q).val = p.val ⊓ q.val := by
  dsimp [infAux]; split_ifs <;> rfl

private lemma bool_le_or_left (i j : Bool) : i ≤ (i || j) := by cases i <;> cases j <;> decide

private lemma bool_le_or_right (i j : Bool) : j ≤ (i || j) := by cases i <;> cases j <;> decide

private lemma bool_or_le {i j k : Bool} (hi : i ≤ k) (hj : j ≤ k) : (i || j) ≤ k := by
  cases i <;> cases j <;> cases k <;> simp_all

private lemma bool_and_le_left (i j : Bool) : (i && j) ≤ i := by cases i <;> cases j <;> decide

private lemma bool_and_le_right (i j : Bool) : (i && j) ≤ j := by cases i <;> cases j <;> decide

private lemma bool_le_and {i j k : Bool} (hi : k ≤ i) (hj : k ≤ j) : k ≤ (i && j) := by
  cases i <;> cases j <;> cases k <;> simp_all

lemma le_supAux_left (p q : IntervalDoubling L a b) : p ≤ supAux p q := by
  dsimp [supAux]; split_ifs with h
  · cases p with
    | outside x hx => exact le_sup_left
    | inIcc x hx i =>
      cases q with
      | outside y hy => exact ⟨le_sup_left, le_rfl⟩
      | inIcc y hy j => exact ⟨le_sup_left, bool_le_or_left i j⟩
  · cases p <;> exact le_sup_left

lemma le_supAux_right (p q : IntervalDoubling L a b) : q ≤ supAux p q := by
  dsimp [supAux]; split_ifs with h
  · cases q with
    | outside y hy => exact le_sup_right
    | inIcc y hy j =>
      cases p with
      | outside x hx => exact ⟨le_sup_right, le_rfl⟩
      | inIcc x hx i => exact ⟨le_sup_right, bool_le_or_right i j⟩
  · cases q <;> exact le_sup_right

lemma supAux_le {p q r : IntervalDoubling L a b} (hp : p ≤ r) (hq : q ≤ r) :
    supAux p q ≤ r := by
  have hval : p.val ⊔ q.val ≤ r.val := sup_le (val_le_val_of_le hp) (val_le_val_of_le hq)
  dsimp [supAux]; split_ifs with h
  · cases r with
    | outside z hz => exact hval
    | inIcc z hz k =>
      refine ⟨hval, ?_⟩
      cases p with
      | outside x hx =>
        cases q with
        | outside y hy => exact Bool.false_le k
        | inIcc y hy j => exact hq.2
      | inIcc x hx i =>
        cases q with
        | outside y hy => exact hp.2
        | inIcc y hy j => exact bool_or_le hp.2 hq.2
  · cases r <;> exact hval

lemma infAux_le_left (p q : IntervalDoubling L a b) : infAux p q ≤ p := by
  dsimp [infAux]; split_ifs with h
  · cases p with
    | outside x hx => exact inf_le_left
    | inIcc x hx i =>
      cases q with
      | outside y hy => exact ⟨inf_le_left, le_rfl⟩
      | inIcc y hy j => exact ⟨inf_le_left, bool_and_le_left i j⟩
  · cases p <;> exact inf_le_left

lemma infAux_le_right (p q : IntervalDoubling L a b) : infAux p q ≤ q := by
  dsimp [infAux]; split_ifs with h
  · cases q with
    | outside y hy => exact inf_le_right
    | inIcc y hy j =>
      cases p with
      | outside x hx => exact ⟨inf_le_right, le_rfl⟩
      | inIcc x hx i => exact ⟨inf_le_right, bool_and_le_right i j⟩
  · cases q <;> exact inf_le_right

lemma le_infAux {p q r : IntervalDoubling L a b} (hp : r ≤ p) (hq : r ≤ q) :
    r ≤ infAux p q := by
  have hval : r.val ≤ p.val ⊓ q.val := le_inf (val_le_val_of_le hp) (val_le_val_of_le hq)
  dsimp [infAux]; split_ifs with h
  · cases r with
    | outside z hz => exact hval
    | inIcc z hz k =>
      refine ⟨hval, ?_⟩
      cases p with
      | outside x hx =>
        cases q with
        | outside y hy => exact Bool.le_true k
        | inIcc y hy j => exact hq.2
      | inIcc x hx i =>
        cases q with
        | outside y hy => exact hp.2
        | inIcc y hy j => exact bool_le_and hp.2 hq.2
  · cases r <;> exact hval

/-- Alan Day's lattice structure on `IntervalDoubling L a b`. -/
noncomputable instance instLattice : Lattice (IntervalDoubling L a b) where
  sup := supAux
  le_sup_left := le_supAux_left
  le_sup_right := le_supAux_right
  sup_le _ _ _ := supAux_le
  inf := infAux
  inf_le_left := infAux_le_left
  inf_le_right := infAux_le_right
  le_inf _ _ _ := le_infAux

/-- Canonical surjective lattice homomorphism `λ : L[a, b] ↠ L`. -/
noncomputable def proj : LatticeHom (IntervalDoubling L a b) L where
  toFun := val
  map_sup' := val_supAux
  map_inf' := val_infAux

@[simp, grind =]
lemma proj_apply (p : IntervalDoubling L a b) : (proj (L := L) (a := a) (b := b)) p = p.val := rfl

/-- Canonical projection from `IntervalDoubling L a b` onto `L` is surjective. -/
theorem proj_surjective : Function.Surjective (proj (L := L) (a := a) (b := b)) :=
  val_surjective

@[simp]
lemma inIcc_sup_inIcc {x y : L} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (i j : Bool) :
    inIcc x hx i ⊔ inIcc y hy j =
      inIcc (x ⊔ y) ⟨hx.1.trans le_sup_left, sup_le hx.2 hy.2⟩ (i || j) := by
  change supAux (inIcc x hx i) (inIcc y hy j) = _
  dsimp [supAux]
  exact dite_eq_left_of_eq_true (eq_true ⟨hx.1.trans le_sup_left, sup_le hx.2 hy.2⟩)

@[simp]
lemma inIcc_inf_inIcc {x y : L} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (i j : Bool) :
    inIcc x hx i ⊓ inIcc y hy j =
      inIcc (x ⊓ y) ⟨le_inf hx.1 hy.1, inf_le_left.trans hx.2⟩ (i && j) := by
  change infAux (inIcc x hx i) (inIcc y hy j) = _
  dsimp [infAux]
  exact dite_eq_left_of_eq_true (eq_true ⟨le_inf hx.1 hy.1, inf_le_left.trans hx.2⟩)

lemma inIcc_false_sup_true {x : L} (hx : x ∈ Set.Icc a b) :
    inIcc x hx false ⊔ inIcc x hx true = inIcc x hx true := by
  simp

lemma inIcc_false_inf_true {x : L} (hx : x ∈ Set.Icc a b) :
    inIcc x hx false ⊓ inIcc x hx true = inIcc x hx false := by
  simp

/-- `IntervalDoubling L a b` is finite whenever `L` is finite. -/
instance instFinite [Finite L] : Finite (IntervalDoubling L a b) := by
  let f : IntervalDoubling L a b → L × Bool := fun p ↦ match p with
    | outside x _ => (x, false)
    | inIcc x _ j => (x, j)
  exact Finite.of_injective f fun p q hpq ↦ by
    cases p with
    | outside x hx =>
      cases q with
      | outside y hy =>
        have hxy : x = y := by simpa [f] using hpq
        subst hxy; rfl
      | inIcc y hy j =>
        have hxy : x = y := (Prod.ext_iff.mp hpq).1
        exact absurd (hxy ▸ hy) hx
    | inIcc x hx i =>
      cases q with
      | outside y hy =>
        have hxy : x = y := (Prod.ext_iff.mp hpq).1
        exact absurd (hxy ▸ hx) hy
      | inIcc y hy j =>
        rcases Prod.ext_iff.mp hpq with ⟨hxy, hij⟩
        dsimp [f] at hxy hij; subst hxy hij; rfl

section JoinDepTransfer

/-- Lifting `x : L` to the lower representative in `IntervalDoubling L a b` (`inIcc x false` if
`x ∈ [a, b]`, else `outside x`). -/
noncomputable def liftFalse (x : L) : IntervalDoubling L a b := by
  classical
  exact if hx : x ∈ Set.Icc a b then inIcc x hx false else outside x hx

@[simp, grind =]
lemma val_liftFalse (x : L) : (liftFalse (a := a) (b := b) x).val = x := by
  dsimp [liftFalse]; split_ifs <;> rfl

lemma liftFalse_injective : Function.Injective (liftFalse (L := L) (a := a) (b := b)) :=
  fun x y h ↦ by simpa [val_liftFalse] using congrArg val h

lemma liftFalse_le_iff {x : L} {p : IntervalDoubling L a b} :
    liftFalse (a := a) (b := b) x ≤ p ↔ x ≤ p.val := by
  refine ⟨fun h ↦ by simpa only [val_liftFalse] using val_le_val_of_le h, fun h ↦ ?_⟩
  dsimp [liftFalse]; split_ifs with hx
  · cases p with
    | outside y hy => exact h
    | inIcc y hy j => exact ⟨h, Bool.false_le j⟩
  · cases p <;> exact h

lemma liftFalse_lt_iff_lt {x y : L} :
    liftFalse (a := a) (b := b) x < liftFalse (a := a) (b := b) y ↔ x < y := by
  simp only [lt_iff_le_not_ge, liftFalse_le_iff, val_liftFalse]

lemma liftFalse_sup (x y : L) :
    liftFalse (a := a) (b := b) (x ⊔ y) =
      liftFalse (a := a) (b := b) x ⊔ liftFalse (a := a) (b := b) y := by
  apply le_antisymm
  · rw [liftFalse_le_iff, ← proj_apply, map_sup]; simp
  · refine sup_le ?_ ?_
    · dsimp [liftFalse]; split_ifs with hx hxy <;> simp [le_sup_left]
    · dsimp [liftFalse]; split_ifs with hy hxy <;> simp [le_sup_right]

/-- `liftFalse x` is join-irreducible in `IntervalDoubling L a b` iff `x` is join-irreducible in
`L`. -/
lemma supIrred_liftFalse_iff {x : L} :
    SupIrred (liftFalse (a := a) (b := b) x) ↔ SupIrred x := by
  refine ⟨fun ⟨hnmin, hjoin⟩ ↦ ⟨fun hmin ↦ hnmin fun p hpx ↦ ?_, fun {u v} huv ↦ ?_⟩,
    fun ⟨hnmin, hjoin⟩ ↦ ⟨fun hmin ↦ hnmin fun y hyx ↦ ?_, fun {p q} hpq ↦ ?_⟩⟩
  · have hpx' : p.val ≤ x := by simpa only [val_liftFalse] using val_le_val_of_le hpx
    exact liftFalse_le_iff.mpr (hmin hpx')
  · have hsup : liftFalse (a := a) (b := b) u ⊔ liftFalse (a := a) (b := b) v =
        liftFalse (a := a) (b := b) x := by rw [← liftFalse_sup, huv]
    rcases hjoin hsup with h | h
    · exact Or.inl (liftFalse_injective h)
    · exact Or.inr (liftFalse_injective h)
  · have hyx' : liftFalse (a := a) (b := b) y ≤ liftFalse (a := a) (b := b) x :=
      liftFalse_le_iff.mpr (by simpa only [val_liftFalse] using hyx)
    simpa only [val_liftFalse] using val_le_val_of_le (hmin hyx')
  · have hval : p.val ⊔ q.val = x := by
      have := congrArg val hpq
      rwa [← proj_apply, map_sup, proj_apply, proj_apply, val_liftFalse] at this
    rcases hjoin hval with hp | hq
    · refine Or.inl (le_antisymm (hpq ▸ le_sup_left) ?_)
      exact liftFalse_le_iff.mpr hp.symm.le
    · refine Or.inr (le_antisymm (hpq ▸ le_sup_right) ?_)
      exact liftFalse_le_iff.mpr hq.symm.le

lemma not_supIrred_inIcc_true_of_lt {x : L} (hx : x ∈ Set.Icc a b) (hax : a < x) :
    ¬ SupIrred (inIcc x hx true) := by
  intro ⟨_, hjoin⟩
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hx.1.trans hx.2⟩
  have heq : inIcc x hx false ⊔ inIcc a ha_mem true = inIcc x hx true := by
    rw [inIcc_sup_inIcc]; simp [sup_eq_left.mpr hax.le]
  rcases hjoin heq with h1 | h2
  · have := congrArg (fun p ↦ match p with | outside _ _ => false | inIcc _ _ j => j) h1
    simp at this
  · exact hax.ne ((by simpa using congrArg val h2 : a = x))

lemma supIrred_eq_liftFalse_or_inIcc_a_true {p : IntervalDoubling L a b} (hp : SupIrred p) :
    (∃ x : L, p = liftFalse (a := a) (b := b) x) ∨
      ∃ ha : a ∈ Set.Icc a b, p = inIcc a ha true := by
  cases p with
  | outside x hx =>
    exact Or.inl ⟨x, by dsimp [liftFalse]; split_ifs; rfl⟩
  | inIcc x hx j =>
    cases j with
    | false =>
      exact Or.inl ⟨x, by dsimp [liftFalse]; split_ifs; rfl⟩
    | true =>
      rcases eq_or_lt_of_le hx.1 with rfl | hax
      · exact Or.inr ⟨hx, rfl⟩
      · exact (not_supIrred_inIcc_true_of_lt hx hax hp).elim

lemma eq_liftFalse_of_joinDep_liftFalse {u : L} {q : IntervalDoubling L a b}
    (h : JoinDep (IntervalDoubling L a b) (liftFalse (a := a) (b := b) u) q) :
    ∃ v : L, q = liftFalse (a := a) (b := b) v := by
  rcases supIrred_eq_liftFalse_or_inIcc_a_true h.2.1 with hv | ⟨ha, rfl⟩
  · exact hv
  · exfalso
    obtain ⟨_, _, r, hle, hstrict⟩ := h
    have hs : inIcc a ha false < inIcc a ha true := by
      refine lt_of_le_of_ne (by simp) ?_
      intro heq
      have := congrArg (fun p ↦ match p with | outside _ _ => false | inIcc _ _ j => j) heq
      simp at this
    apply hstrict (inIcc a ha false) hs
    rw [liftFalse_le_iff] at hle ⊢
    change u ≤ (inIcc a ha true ⊔ r).val at hle
    rw [← proj_apply, map_sup, proj_apply, val_inIcc] at hle ⊢
    exact hle

/-- Exact equivalence for `JoinDep` on lower representatives under interval doubling. -/
theorem joinDep_liftFalse_iff {u v : L} :
    JoinDep (IntervalDoubling L a b) (liftFalse (a := a) (b := b) u)
      (liftFalse (a := a) (b := b) v) ↔ JoinDep L u v := by
  refine ⟨fun ⟨hne, hsup, r, hle, hstrict⟩ ↦ ⟨fun heq ↦ hne (congrArg _ heq),
      supIrred_liftFalse_iff.mp hsup, r.val, ?_, fun s hs hus ↦ ?_⟩,
    fun ⟨hne, hsup, q, hle, hstrict⟩ ↦ ⟨fun heq ↦ hne (liftFalse_injective heq),
      supIrred_liftFalse_iff.mpr hsup, liftFalse q, ?_, fun s hs hus ↦ ?_⟩⟩
  · rw [liftFalse_le_iff, ← proj_apply, map_sup, proj_apply, val_liftFalse] at hle; exact hle
  · apply hstrict (liftFalse s) (liftFalse_lt_iff_lt.mpr hs)
    rw [liftFalse_le_iff, ← proj_apply, map_sup, proj_apply, val_liftFalse]; exact hus
  · rw [← liftFalse_sup, liftFalse_le_iff, val_liftFalse]; exact hle
  · have hsval : s.val < v := by
      have hsv : s.val ≤ v := by simpa only [val_liftFalse] using val_le_val_of_le hs.le
      refine hsv.lt_of_ne fun heq ↦ hs.not_ge ?_
      exact liftFalse_le_iff.mpr heq.symm.le
    apply hstrict s.val hsval
    rw [liftFalse_le_iff, ← proj_apply, map_sup, proj_apply, proj_apply, val_liftFalse] at hus
    exact hus

/-- Equivalence of infinite `JoinDep` chains between `L[a, b]` and `L`. -/
theorem exists_infinite_joinDep_chain_iff :
    (∃ f : ℕ → IntervalDoubling L a b,
        ∀ n : ℕ, JoinDep (IntervalDoubling L a b) (f n) (f (n + 1))) ↔
      ∃ g : ℕ → L, ∀ n : ℕ, JoinDep L (g n) (g (n + 1)) := by
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun ⟨g, hg⟩ ↦
    ⟨fun n ↦ liftFalse (g n), fun n ↦ joinDep_liftFalse_iff.mpr (hg n)⟩⟩
  have hk0 : ∃ k₀ : ℕ, ∃ v₀ : L, f k₀ = liftFalse (a := a) (b := b) v₀ := by
    rcases supIrred_eq_liftFalse_or_inIcc_a_true (hf 0).2.1 with ⟨v₁, hv₁⟩ | ⟨ha, h1⟩
    · exact ⟨1, v₁, hv₁⟩
    · rcases supIrred_eq_liftFalse_or_inIcc_a_true (hf 1).2.1 with ⟨v₂, hv₂⟩ | ⟨ha', h2⟩
      · exact ⟨2, v₂, hv₂⟩
      · exfalso; exact (hf 1).1 (h1.trans h2.symm)
  obtain ⟨k₀, v₀, hk₀⟩ := hk0
  have hchain : ∀ m : ℕ, ∃ v : L, f (k₀ + m) = liftFalse (a := a) (b := b) v := by
    intro m; induction m with
    | zero => exact ⟨v₀, hk₀⟩
    | succ m ih =>
      obtain ⟨u, hu⟩ := ih
      exact eq_liftFalse_of_joinDep_liftFalse (hu ▸ hf (k₀ + m))
  choose g hg using hchain
  refine ⟨g, fun n ↦ ?_⟩
  have hstep := hf (k₀ + n)
  rw [hg n, show k₀ + n + 1 = k₀ + (n + 1) by omega, hg (n + 1)] at hstep
  exact joinDep_liftFalse_iff.mp hstep

end JoinDepTransfer

end Lattice

end IntervalDoubling

section FiniteBoundedness

private lemma exists_supIrred_finset_of_not_isMin {L : Type*} [Lattice L] [Finite L]
    {x : L} (hx : ¬ IsMin x) :
    ∃ S : Finset L, ∃ hS : S.Nonempty, S.sup' hS id = x ∧ ∀ s ∈ S, SupIrred s := by
  classical
  have := Fintype.ofFinite L
  have wf := InvImage.wf (fun y : L ↦ (Finset.univ.filter (· ≤ y)).card) Nat.lt_wfRel.wf
  induction x using wf.induction with
  | h x ih =>
    by_cases hsp : SupIrred x
    · exact ⟨{x}, Finset.singleton_nonempty x, by simp,
        fun s hs ↦ (Finset.mem_singleton.mp hs) ▸ hsp⟩
    · have hred : ∃ u v : L, u < x ∧ v < x ∧ u ⊔ v = x := by
        by_contra hnone; push Not at hnone
        apply hsp ⟨hx, fun {a b} hab ↦ ?_⟩
        by_contra hne; push Not at hne
        exact hnone a b (lt_of_le_of_ne (hab ▸ le_sup_left) hne.1)
          (lt_of_le_of_ne (hab ▸ le_sup_right) hne.2) hab
      obtain ⟨u, v, hux, hvx, huv⟩ := hred
      have hcard_lt : ∀ {y : L}, y < x →
          (Finset.univ.filter (· ≤ y)).card < (Finset.univ.filter (· ≤ x)).card := by
        intro y hy
        refine Finset.card_lt_card ⟨fun z hz ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2.trans hy.le⟩, fun hsub ↦ ?_⟩
        exact hy.not_ge
          (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_rfl⟩))).2
      have humin : ¬ IsMin u := fun hu ↦ by
        have hle : u ≤ v := (hu (inf_le_left : u ⊓ v ≤ u)).trans inf_le_right
        rw [← huv, sup_eq_right.mpr hle] at hvx; exact hvx.false
      have hvmin : ¬ IsMin v := fun hv ↦ by
        have hle : v ≤ u := (hv (inf_le_right : u ⊓ v ≤ v)).trans inf_le_left
        rw [← huv, sup_eq_left.mpr hle] at hux; exact hux.false
      obtain ⟨Su, hSu, hSu_eq, hSu_sp⟩ := ih u (hcard_lt hux) humin
      obtain ⟨Sv, hSv, hSv_eq, hSv_sp⟩ := ih v (hcard_lt hvx) hvmin
      refine ⟨Su ∪ Sv, hSu.mono Finset.subset_union_left, ?_, fun s hs ↦ ?_⟩
      · rw [Finset.sup'_union hSu hSv, hSu_eq, hSv_eq, huv]
      · rcases Finset.mem_union.mp hs with h | h
        · exact hSu_sp s h
        · exact hSv_sp s h

private lemma exists_minimalJoinCover_refines_finite {L : Type*} [Lattice L] [Finite L]
    (a : L) {V : Finset L} (hV : IsJoinCover a V) :
    ∃ U : Finset L, IsMinimalJoinCover a U ∧ JoinCoverRefines U V := by
  classical
  have := Fintype.ofFinite L
  let isRedAnti : Finset L → Prop := fun A ↦
    IsJoinCover a A ∧ JoinCoverRefines A V ∧ IsAntichain (· ≤ ·) (A : Set L)
  have htrim : ∀ B : Finset L, IsJoinCover a B →
      ∃ B' : Finset L, B' ⊆ B ∧ IsJoinCover a B' ∧ IsAntichain (· ≤ ·) (B' : Set L) := by
    intro B hB
    induction B using Finset.strongInduction with
    | H B ih =>
      by_cases hanti : IsAntichain (· ≤ ·) (B : Set L)
      · exact ⟨B, Finset.Subset.rfl, hB, hanti⟩
      · simp only [IsAntichain, Set.Pairwise, Finset.mem_coe, not_forall] at hanti
        obtain ⟨x, hx, y, hy, hne, hxy⟩ := hanti
        have hxy' : x ≤ y := by simpa using hxy
        have hcov : IsJoinCover a (B.erase x) := fun u hu ↦ hB u fun z hz ↦
          if hzx : z = x then hzx ▸ hxy'.trans (hu y (Finset.mem_erase.mpr ⟨hne.symm, hy⟩))
          else hu z (Finset.mem_erase.mpr ⟨hzx, hz⟩)
        obtain ⟨B', hB'sub, hB'cov, hB'anti⟩ := ih (B.erase x) (Finset.erase_ssubset hx) hcov
        exact ⟨B', hB'sub.trans (Finset.erase_subset x B), hB'cov, hB'anti⟩
  let fam : Finset (Finset L) := Finset.univ.powerset.filter isRedAnti
  obtain ⟨V', hV'sub, hV'cov, hV'anti⟩ := htrim V hV
  have hV'mem : V' ∈ fam := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.subset_univ V'),
      hV'cov, JoinCoverRefines.of_subset hV'sub, hV'anti⟩
  let score : Finset L → ℕ := fun X ↦ (fam.filter fun Y ↦ JoinCoverRefines Y X).card
  have hex : ∃ n : ℕ, ∃ X ∈ fam, score X = n := ⟨score V', V', hV'mem, rfl⟩
  obtain ⟨U, hUfam, hUsum⟩ := Nat.find_spec hex
  have hUmin : ∀ X ∈ fam, score U ≤ score X := fun X hX ↦ hUsum ▸ Nat.find_min' hex ⟨X, hX, rfl⟩
  have hUspec := (Finset.mem_filter.mp hUfam).2
  refine ⟨U, ⟨hUspec.1, fun B hBcov hBref ↦ ?_⟩, hUspec.2.1⟩
  obtain ⟨B', hB'sub, hB'cov, hB'anti⟩ := htrim B hBcov
  have hB'fam : B' ∈ fam := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.subset_univ B'), hB'cov,
      ((JoinCoverRefines.of_subset hB'sub).trans hBref).trans hUspec.2.1, hB'anti⟩
  have hB'refU : JoinCoverRefines B' U := (JoinCoverRefines.of_subset hB'sub).trans hBref
  have heq : (fam.filter fun Y ↦ JoinCoverRefines Y B') =
      (fam.filter fun Y ↦ JoinCoverRefines Y U) :=
    Finset.eq_of_subset_of_card_le (fun Y hY ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hY).1, (Finset.mem_filter.mp hY).2.trans hB'refU⟩)
      (hUmin B' hB'fam)
  have hUrefB' : JoinCoverRefines U B' := by
    have hmem : U ∈ fam.filter fun Y ↦ JoinCoverRefines Y U :=
      Finset.mem_filter.mpr ⟨hUfam, JoinCoverRefines.refl U⟩
    rw [← heq] at hmem; exact (Finset.mem_filter.mp hmem).2
  intro u hu
  obtain ⟨b, hb, hub⟩ := hUrefB' u hu
  obtain ⟨u', hu', hbu'⟩ := hB'refU b hb
  exact hB'sub (le_antisymm hub ((hUspec.2.2.eq hu hu' (hub.trans hbu')) ▸ hbu') ▸ hb)

private lemma isMinimalJoinCover.supIrred_of_mem {L : Type*} [Lattice L] {a b : L}
    {U : Finset L} (hmin : IsMinimalJoinCover a U) (hb : b ∈ U) : SupIrred b := by
  classical
  refine ⟨fun hbmin ↦ ?_, fun {x y} hxy ↦ ?_⟩
  · by_cases hsingle : U = {b}
    · subst hsingle
      have hab : a ≤ b := (isJoinCover_singleton_iff a b).mp hmin.1
      have hBcov : IsJoinCover a ∅ := (isJoinCover_empty_iff a).mpr fun z hz ↦
        hab.trans (hbmin (hz.trans hab))
      have hUsub := hmin.2 ∅ hBcov fun z hz ↦ (Finset.notMem_empty z hz).elim
      exact (Finset.notMem_empty b (hUsub hb)).elim
    · have herase : (U.erase b).Nonempty := Finset.ne_empty_iff_nonempty.mp fun hemp ↦
        hsingle (Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨⟨b, hb⟩, fun z hz ↦ by_contra
          fun hne ↦ Finset.notMem_empty z (hemp ▸ Finset.mem_erase.mpr ⟨hne, hz⟩)⟩)
      have hBcov : IsJoinCover a (U.erase b) := fun u hu ↦ hmin.1 u fun z hz ↦
        if hzb : z = b then
          let ⟨w, hw⟩ := herase
          hzb ▸ (hbmin (inf_le_right : w ⊓ b ≤ b)).trans (inf_le_left.trans (hu w hw))
        else hu z (Finset.mem_erase.mpr ⟨hzb, hz⟩)
      have hUsub := hmin.2 (U.erase b) hBcov (JoinCoverRefines.of_subset (Finset.erase_subset b U))
      exact (Finset.notMem_erase b U (hUsub hb)).elim
  · let B : Finset L := insert x (insert y (U.erase b))
    have hBcov : IsJoinCover a B := fun u hu ↦ hmin.1 u fun z hz ↦
      if hzb : z = b then by
        subst hzb; rw [← hxy]
        exact sup_le (hu x (Finset.mem_insert_self _ _))
          (hu y (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      else hu z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨hzb, hz⟩)))
    have hBref : JoinCoverRefines B U := fun z hz ↦ by
      simp only [B, Finset.mem_insert, Finset.mem_erase] at hz
      rcases hz with rfl | rfl | ⟨_, hzU⟩
      · exact ⟨b, hb, hxy ▸ le_sup_left⟩
      · exact ⟨b, hb, hxy ▸ le_sup_right⟩
      · exact ⟨z, hzU, le_rfl⟩
    have hbu := hmin.2 B hBcov hBref hb
    simp only [B, Finset.mem_insert, Finset.mem_erase] at hbu
    rcases hbu with rfl | rfl | ⟨hne, _⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (hne rfl).elim

private lemma exists_infinite_joinDep_chain_of_lowerD_ne_univ {L : Type*} [Lattice L] [Finite L]
    (hne : lowerD L ≠ Set.univ) :
    ∃ f : ℕ → L, ∀ n : ℕ, JoinDep L (f n) (f (n + 1)) := by
  classical
  have := Fintype.ofFinite L
  have hmem_k0 : ∃ k₀ : ℕ, ∀ a ∈ lowerD L, a ∈ lowerDSet L k₀ := by
    have hex : ∀ x : L, ∃ k : ℕ, x ∈ lowerD L → x ∈ lowerDSet L k := fun x ↦
      if h : x ∈ lowerD L then let ⟨k, hk⟩ := mem_lowerD_iff.mp h; ⟨k, fun _ ↦ hk⟩
      else ⟨0, fun h' ↦ (h h').elim⟩
    choose kf hkf using hex
    refine ⟨Finset.univ.sup kf, fun a ha ↦ lowerDSet_mono L (Finset.le_sup (Finset.mem_univ a))
      (hkf a ha)⟩
  obtain ⟨k₀, hk₀⟩ := hmem_k0
  have hex_sp : ∃ u : L, SupIrred u ∧ u ∉ lowerD L := by
    by_contra hall; push Not at hall
    apply hne; ext x; simp only [Set.mem_univ, iff_true]
    by_cases hmin : IsMin x
    · exact mem_lowerD_iff.mpr ⟨1, isMin_mem_lowerDSet_one hmin⟩
    · obtain ⟨S, hS, hSsup, hSsp⟩ := exists_supIrred_finset_of_not_isMin hmin
      have hSin : ∀ s ∈ S, s ∈ lowerDSet L k₀ := fun s hs ↦ hk₀ s (hall s (hSsp s hs))
      have hsup_mem : ∀ (T : Finset L) (hT : T.Nonempty),
          (∀ t ∈ T, t ∈ lowerDSet L k₀) → ∃ m, T.sup' hT id ∈ lowerDSet L m := by
        intro T hT hTD
        induction hT using Finset.Nonempty.cons_induction with
        | singleton a => exact ⟨k₀, hTD a (Finset.mem_singleton_self a)⟩
        | cons a s _ hs ih =>
          rw [Finset.sup'_cons hs, id_eq]
          obtain ⟨m, hm⟩ := ih fun z hz ↦ hTD z (Finset.mem_cons_of_mem hz)
          exact ⟨max k₀ m + 1, sup_mem_lowerDSet_succ
            (lowerDSet_mono L (le_max_left k₀ m) (hTD a (Finset.mem_cons_self a s)))
            (lowerDSet_mono L (le_max_right k₀ m) hm)⟩
      obtain ⟨m, hm⟩ := hsup_mem S hS hSin
      exact mem_lowerD_iff.mpr ⟨m, hSsup ▸ hm⟩
  have hstep : ∀ u : L, SupIrred u → u ∉ lowerD L →
      ∃ v : L, SupIrred v ∧ v ∉ lowerD L ∧ JoinDep L u v := by
    intro u _ huD
    have hu_not : u ∉ lowerDSet L (k₀ + 1) := fun h ↦ huD (mem_lowerD_iff.mpr ⟨k₀ + 1, h⟩)
    simp only [mem_lowerDSet_succ_iff, not_forall, not_exists, not_and] at hu_not
    obtain ⟨V, hVnt, hVno⟩ := hu_not
    obtain ⟨U, hUmin, hUref⟩ := exists_minimalJoinCover_refines_finite u hVnt.1
    have hUnt : IsNontrivialJoinCover u U := ⟨hUmin.1, fun b hb hub ↦
      let ⟨v, hv, hbv⟩ := hUref b hb; hVnt.2 v hv (hub.trans hbv)⟩
    have hUnotsub : ¬ (↑U : Set L) ⊆ lowerDSet L k₀ :=
      fun hsub ↦ hVno U hsub hUmin.1 hUref
    rw [Set.not_subset] at hUnotsub
    obtain ⟨v, hvU, hvnot⟩ := hUnotsub
    have hvsp : SupIrred v := isMinimalJoinCover.supIrred_of_mem hUmin hvU
    exact ⟨v, hvsp, fun hvD ↦ hvnot (hk₀ v hvD), hUmin.joinDep_of_mem hUnt hvU hvsp⟩
  obtain ⟨u₀, hu₀_sp, hu₀_not⟩ := hex_sp
  let P : Type _ := {u : L // SupIrred u ∧ u ∉ lowerD L}
  have hnext : ∀ p : P, ∃ q : P, JoinDep L p.val q.val := fun ⟨u, h1, h2⟩ ↦
    let ⟨v, hv1, hv2, hjd⟩ := hstep u h1 h2; ⟨⟨v, hv1, hv2⟩, hjd⟩
  choose next hnext_spec using hnext
  let seq : ℕ → P := Nat.rec ⟨u₀, hu₀_sp, hu₀_not⟩ fun _ p ↦ next p
  exact ⟨fun n ↦ (seq n).val, fun n ↦ hnext_spec (seq n)⟩

/-- In any finite lattice `L`, `D(L) = Set.univ` holds iff `L` has no infinite `JoinDep` chain. -/
theorem lowerD_eq_univ_iff_not_exists_infinite_joinDep_chain {L : Type*} [Lattice L] [Finite L] :
    lowerD L = Set.univ ↔ ¬ ∃ f : ℕ → L, ∀ n : ℕ, JoinDep L (f n) (f (n + 1)) :=
  ⟨not_exists_infinite_joinDep_chain, fun hnot ↦
    by_contra fun hne ↦ hnot (exists_infinite_joinDep_chain_of_lowerD_ne_univ hne)⟩

/-- Alan Day's theorem for finite lattices: `D(L[a, b]) = Set.univ` if and only if
`D(L) = Set.univ`. -/
theorem IntervalDoubling.lowerD_eq_univ_iff {L : Type*} [Lattice L] [Finite L] (a b : L) :
    lowerD (IntervalDoubling L a b) = Set.univ ↔ lowerD L = Set.univ := by
  rw [lowerD_eq_univ_iff_not_exists_infinite_joinDep_chain,
    lowerD_eq_univ_iff_not_exists_infinite_joinDep_chain,
    IntervalDoubling.exists_infinite_joinDep_chain_iff]

/-- Dual theorem for finite lattices: `D^d(L[a, b]) = Set.univ` if and only if
`D^d(L) = Set.univ`. -/
theorem IntervalDoubling.upperD_eq_univ_iff {L : Type*} [Lattice L] [Finite L] (a b : L) :
    upperD (IntervalDoubling L a b) = Set.univ ↔ upperD L = Set.univ := by
  rw [upperD_eq_univ_iff_lowerD_dual, upperD_eq_univ_iff_lowerD_dual]
  have e := IntervalDoubling.dualOrderIso L a b
  have h1 : lowerD (IntervalDoubling L a b)ᵒᵈ = Set.univ ↔
      lowerD (IntervalDoubling Lᵒᵈ (OrderDual.toDual b) (OrderDual.toDual a)) = Set.univ := by
    rw [lowerD_eq_univ_iff_not_exists_infinite_joinDep_chain,
      lowerD_eq_univ_iff_not_exists_infinite_joinDep_chain]
    refine not_congr ⟨fun ⟨f, hf⟩ ↦ ⟨fun n ↦ e (f n), fun n ↦ ?_⟩,
      fun ⟨g, hg⟩ ↦ ⟨fun n ↦ e.symm (g n), fun n ↦ ?_⟩⟩
    · obtain ⟨hne, hsup, q, hle, hstrict⟩ := hf n
      refine ⟨fun heq ↦ hne (e.injective heq),
        ⟨fun hmin ↦ hsup.1 fun x hx ↦ e.map_rel_iff.mp (hmin (e.map_rel_iff.mpr hx)),
          fun {x y} hxy ↦ ?_⟩, e q, ?_, fun s hs hus ↦ ?_⟩
      · have hsup' : e.symm x ⊔ e.symm y = f (n + 1) := by
          apply e.injective
          rw [e.map_sup, e.apply_symm_apply, e.apply_symm_apply, hxy]
        rcases hsup.2 hsup' with h | h
        · exact Or.inl (by simpa using congrArg e h)
        · exact Or.inr (by simpa using congrArg e h)
      · simpa [e.map_sup] using e.map_rel_iff.mpr hle
      · have hs' : e.symm s < f (n + 1) := by
          simpa using (OrderIso.lt_iff_lt e.symm).mpr hs
        apply hstrict (e.symm s) hs'
        rw [← e.map_rel_iff, e.map_sup, e.apply_symm_apply]; exact hus
    · obtain ⟨hne, hsup, q, hle, hstrict⟩ := hg n
      refine ⟨fun heq ↦ hne (e.symm.injective heq),
        ⟨fun hmin ↦ hsup.1 fun x hx ↦ e.symm.map_rel_iff.mp (hmin (e.symm.map_rel_iff.mpr hx)),
          fun {x y} hxy ↦ ?_⟩, e.symm q, ?_, fun s hs hus ↦ ?_⟩
      · have hsup' : e x ⊔ e y = g (n + 1) := by
          apply e.symm.injective
          rw [e.symm.map_sup, e.symm_apply_apply, e.symm_apply_apply, hxy]
        rcases hsup.2 hsup' with h | h
        · exact Or.inl (by simpa using congrArg e.symm h)
        · exact Or.inr (by simpa using congrArg e.symm h)
      · simpa [e.symm.map_sup] using e.symm.map_rel_iff.mpr hle
      · have hs' : e s < g (n + 1) := by
          simpa using (OrderIso.lt_iff_lt e).mpr hs
        apply hstrict (e s) hs'
        rw [← e.symm.map_rel_iff, e.symm.map_sup, e.symm_apply_apply]; exact hus
  rw [h1, IntervalDoubling.lowerD_eq_univ_iff]

/-- A finite lattice `L` is bounded if and only if `IntervalDoubling L a b` is bounded (for any
`a b : L`, in particular any interval `[a, b]`). -/
theorem IntervalDoubling.isBoundedLattice_iff {L : Type*} [Lattice L] [Finite L] (a b : L) :
    IsBoundedLattice (IntervalDoubling L a b) ↔ IsBoundedLattice L := by
  have hfg₁ : IsFinitelyGenerated (IntervalDoubling L a b) := IsFinitelyGenerated.of_finite
  have hfg₂ : IsFinitelyGenerated L := IsFinitelyGenerated.of_finite
  have hlb₁ : IsLowerBoundedLattice (IntervalDoubling L a b) ↔
      lowerD (IntervalDoubling L a b) = Set.univ := (lowerBoundedLattice_tfae hfg₁).out 2 3
  have hlb₂ : IsLowerBoundedLattice L ↔ lowerD L = Set.univ :=
    (lowerBoundedLattice_tfae hfg₂).out 2 3
  have hub₁ : IsUpperBoundedLattice (IntervalDoubling L a b) ↔
      upperD (IntervalDoubling L a b) = Set.univ := (upperBoundedLattice_tfae hfg₁).out 2 3
  have hub₂ : IsUpperBoundedLattice L ↔ upperD L = Set.univ :=
    (upperBoundedLattice_tfae hfg₂).out 2 3
  rw [isBoundedLattice_def, isBoundedLattice_def, hlb₁, hlb₂, hub₁, hub₂,
    IntervalDoubling.lowerD_eq_univ_iff, IntervalDoubling.upperD_eq_univ_iff]

end FiniteBoundedness

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness: doubling `[false, true]` in `Bool` yields a bounded finite lattice. -/
theorem IntervalDoubling.exists_bounded_doubling :
    ∃ (L : Type) (_ : Lattice L) (_ : Finite L) (a b : L),
      IsBoundedLattice (IntervalDoubling L a b) := by
  have hfg : IsFinitelyGenerated Bool := IsFinitelyGenerated.of_finite
  have hD : lowerD Bool = Set.univ := by
    ext x; simp only [Set.mem_univ, iff_true, mem_lowerD_iff]
    cases x
    · exact ⟨1, isMin_mem_lowerDSet_one (fun y _ ↦ Bool.false_le y)⟩
    · exact ⟨0, mem_lowerDSet_zero_iff.mpr
        ⟨fun h ↦ Bool.false_ne_true (le_antisymm (Bool.false_le true) (h (Bool.false_le true))),
          fun {a b} hab ↦ by cases a <;> cases b <;> simp_all⟩⟩
  have hDd : upperD Bool = Set.univ := by
    rw [upperD_eq_univ_iff_lowerD_dual]; ext x; simp only [Set.mem_univ, iff_true, mem_lowerD_iff]
    cases x using OrderDual.rec with
    | toDual b =>
      cases b
      · exact ⟨0, mem_lowerDSet_zero_iff.mpr
          ⟨fun h ↦ Bool.false_ne_true (le_antisymm (Bool.false_le true)
            (OrderDual.toDual_le_toDual.mp
              (h (OrderDual.toDual_le_toDual.mpr (Bool.false_le true))))),
           fun {u v} huv ↦ by
             cases u using OrderDual.rec with | toDual u =>
             cases v using OrderDual.rec with | toDual v =>
             cases u <;> cases v <;> simp_all⟩⟩
      · exact ⟨1, isMin_mem_lowerDSet_one (fun y _ ↦
          OrderDual.toDual_le_toDual.mpr (Bool.le_true (OrderDual.ofDual y)))⟩
  have hb : IsBoundedLattice Bool :=
    ⟨((lowerBoundedLattice_tfae hfg).out 3 2).mp hD,
     ((upperBoundedLattice_tfae hfg).out 3 2).mp hDd⟩
  exact ⟨Bool, inferInstance, inferInstance, false, true,
    (IntervalDoubling.isBoundedLattice_iff false true).mpr hb⟩

end Witnesses

end IntervalDoubling

end Lattice

