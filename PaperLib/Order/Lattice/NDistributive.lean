/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.ModelTheory.Algebra.Lattice
public import PaperLib.Order.Lattice.ForbiddenSublattice
public import PaperLib.Order.Lattice.ModularIntervalLength

/-!
# Huhn's $n$-Distributive Lattices, Frame Characterization, and Breadth

This module develops Huhn's hierarchy of $n$-distributive lattices, Birkhoff's $2^k$-independence
construction for modular lattices, Huhn's forbidden-frame characterization and self-duality
theorem, and the Boolean-cube order-embedding characterization of finite lattice breadth, all
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Order.IsNDistributive`: Huhn's $n$-distributivity predicate (`Subsingleton L` at `n = 0`, and
  modularity plus the $(n + 1)$-tuple join-meet identity at `n = k + 1`).
- `Order.boolAtom`, `Order.boolCoatom`: atoms and coatoms of the Boolean cube `Fin k → Bool`.
- `Order.latticeHomBoolOfIndependent`, `Order.latticeHomBoolOfEraseIndependent`: Birkhoff's
  $2^k$-independence lattice homomorphisms `(Fin k → Bool) → L` in modular lattices.

## Main results

- `Order.isNDistributive_one_iff`, `Order.IsNDistributive.isModularLattice`,
  `Order.IsNDistributive.mono`: equivalence with `IsDistribLattice` at `n = 1`, modularity, and
  monotonicity in `n`.
- `Order.IsNDistributive.{of_surjective,orderIso,sublattice,pi,prod,icc}`,
  `OrderIso.isNDistributive_iff`, `Order.isNDistributive_of_krullDim_le`: permanence under
  surjective lattice homomorphisms, order isomorphisms, sublattices, intervals, and products, and
  sufficiency of Krull dimension at most `n`.
- `Order.latticeHomBoolOfIndependent_injective`,
  `Order.latticeHomBoolOfEraseIndependent_injective`: injectivity in Birkhoff's independence lemma.
- `Order.isNDistributive_iff_not_exists_frame`,
  `Order.isNDistributive_iff_not_exists_sublattice_frame`, `Order.isNDistributive_orderDual_iff`:
  Huhn's forbidden-frame characterization and self-duality of $n$-distributivity.
- `FirstOrder.Lattice.hasBreadthLe_iff_isEmpty_orderEmbedding`,
  `FirstOrder.Lattice.hasBreadthLe_iff_not_exists_orderEmbedding`,
  `Order.isEmpty_orderEmbedding_bool_one_iff`: Boolean-cube characterization of breadth.
- `Order.krullDim_modularM_le_two`, `Order.modularM_fin_three_isNDistributive_two`,
  `Order.bool_isNDistributive_one_and_not_zero`: Krull-dimension bound and sharpness examples.

## References

- András P. Huhn, *Schwach distributive Verbände. I*, Acta Scientiarum Mathematicarum (Szeged)
  33 (1972), 297–305, MR0337710.
- George Grätzer, *Lattice Theory: Foundation*, Springer, Basel, 2011,
  ISBN `978-3-0348-0018-1`, `doi:10.1007/978-3-0348-0018-1`, MR2768581.
- Garrett Birkhoff, *Lattice Theory*, Colloquium Publications 25, American Mathematical Society,
  1940.
* Christian Herrmann, Dale R. Worley, *S-Glued sums of lattices*, arXiv:2409.10738 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open PaperLib (IsDistribLattice isDistribLattice_iff_inf_sup_left)

namespace Order

/-! ### 1. $n$-Distributive Lattices, Monotonicity, and Permanence -/

/-- For `j : Fin (k + 2)`, the finset `Finset.univ.erase j` is nonempty. -/
theorem finEraseNonempty {k : ℕ} (j : Fin (k + 2)) : (Finset.univ.erase j).Nonempty :=
  Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]; omega)

/-- A lattice `L` is *$n$-distributive* when `L` is a subsingleton (`n = 0`), or modular and
satisfying `x ⊓ ⨆ i, y i = ⨆ j, (x ⊓ ⨆ i ≠ j, y i)` (`n = k + 1`, `y : Fin (k + 2) → L`). -/
def IsNDistributive (L : Type*) [Lattice L] : ℕ → Prop
  | 0 => Subsingleton L
  | k + 1 =>
    IsModularLattice L ∧
      ∀ (x : L) (y : Fin (k + 2) → L),
        x ⊓ (Finset.univ.sup' Finset.univ_nonempty y) =
          Finset.univ.sup' Finset.univ_nonempty fun j ↦
            x ⊓ ((Finset.univ.erase j).sup' (finEraseNonempty j) y)

/-- Definitional unfolding of `Order.IsNDistributive`. -/
theorem isNDistributive_def (L : Type*) [Lattice L] (n : ℕ) :
    IsNDistributive L n =
      (match n with
      | 0 => Subsingleton L
      | k + 1 =>
        IsModularLattice L ∧
          ∀ (x : L) (y : Fin (k + 2) → L),
            x ⊓ (Finset.univ.sup' Finset.univ_nonempty y) =
              Finset.univ.sup' Finset.univ_nonempty fun j ↦
                x ⊓ ((Finset.univ.erase j).sup' (finEraseNonempty j) y)) := by
  cases n <;> rfl

/-- A lattice is $0$-distributive if and only if it is a subsingleton. -/
@[simp, grind =] theorem isNDistributive_zero_iff (L : Type*) [Lattice L] :
    IsNDistributive L 0 ↔ Subsingleton L := by rfl

/-- Characterization of $(k + 1)$-distributivity. -/
theorem isNDistributive_succ_iff (L : Type*) [Lattice L] (k : ℕ) :
    IsNDistributive L (k + 1) ↔
      IsModularLattice L ∧
        ∀ (x : L) (y : Fin (k + 2) → L),
          x ⊓ (Finset.univ.sup' Finset.univ_nonempty y) =
            Finset.univ.sup' Finset.univ_nonempty fun j ↦
              x ⊓ ((Finset.univ.erase j).sup' (finEraseNonempty j) y) := by rfl

private lemma fin_two_sup' {L : Type*} [Lattice L] (y : Fin 2 → L) :
    Finset.univ.sup' Finset.univ_nonempty y = y 0 ⊔ y 1 :=
  le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> simp)
    (sup_le (Finset.le_sup' y (Finset.mem_univ 0)) (Finset.le_sup' y (Finset.mem_univ 1)))

private lemma fin_two_erase {L : Type*} [Lattice L] (y : Fin 2 → L) (j : Fin 2) :
    (Finset.univ.erase j).sup' (finEraseNonempty j) y = y (1 - j) :=
  le_antisymm (Finset.sup'_le _ _ fun i hi ↦ by
    fin_cases j <;> fin_cases i <;>
      first | exact absurd rfl (Finset.mem_erase.mp hi).1 | exact le_rfl)
    (Finset.le_sup' y (by fin_cases j <;> decide))

/-- A lattice is $1$-distributive if and only if it is distributive (`IsDistribLattice`). -/
@[simp, grind =] theorem isNDistributive_one_iff (L : Type*) [Lattice L] :
    IsNDistributive L 1 ↔ IsDistribLattice L := by
  rw [isNDistributive_succ_iff, isDistribLattice_iff_inf_sup_left]
  refine ⟨fun ⟨_, h⟩ x a b ↦ ?_, fun h ↦ ?_⟩
  · have hxy := h x ![a, b]
    rw [fin_two_sup', fin_two_sup' (fun j : Fin 2 ↦ x ⊓ _), fin_two_erase, fin_two_erase] at hxy
    dsimp at hxy; exact hxy.trans (sup_comm _ _)
  · have _ : IsDistribLattice L := isDistribLattice_iff_inf_sup_left.mpr h
    refine ⟨inferInstance, fun x y ↦ ?_⟩
    rw [fin_two_sup', h x (y 0) (y 1), fin_two_sup' (fun j : Fin 2 ↦ x ⊓ _),
      fin_two_erase, fin_two_erase, sup_comm]; rfl

/-- Every $n$-distributive lattice is modular. -/
theorem IsNDistributive.isModularLattice {L : Type*} [Lattice L] {n : ℕ}
    (h : IsNDistributive L n) : IsModularLattice L := by
  cases n with
  | zero => rw [isNDistributive_zero_iff] at h; exact ⟨fun _ _ _ ↦ le_of_eq (Subsingleton.elim _ _)⟩
  | succ k => exact ((isNDistributive_succ_iff L k).mp h).1

private lemma inf_sup'_ge {L : Type*} [Lattice L] {k : ℕ} (x : L) (y : Fin (k + 2) → L) :
    (Finset.univ.sup' Finset.univ_nonempty fun j ↦
        x ⊓ ((Finset.univ.erase j).sup' (finEraseNonempty j) y)) ≤
      x ⊓ Finset.univ.sup' Finset.univ_nonempty y :=
  Finset.sup'_le _ _ fun _ _ ↦
    inf_le_inf_left x (Finset.sup'_le _ _ fun i _ ↦ Finset.le_sup' y (Finset.mem_univ i))

private lemma isNDistributive_succ_of {L : Type*} [Lattice L] {n : ℕ}
    (h : IsNDistributive L n) : IsNDistributive L (n + 1) := by
  cases n with
  | zero =>
    rw [isNDistributive_zero_iff] at h
    exact (isNDistributive_one_iff L).mpr ⟨fun _ _ _ ↦ le_of_eq (Subsingleton.elim _ _)⟩
  | succ k =>
    obtain ⟨hmod, hk⟩ := (isNDistributive_succ_iff L k).mp h
    refine (isNDistributive_succ_iff L (k + 1)).mpr
      ⟨hmod, fun x y ↦ le_antisymm ?_ (inf_sup'_ge x y)⟩
    let last := Fin.last (k + 1)
    let z : Fin (k + 2) → L := fun i ↦
      if i = last then y last.castSucc ⊔ y (Fin.last (k + 2)) else y i.castSucc
    have hz_last : z last = y last.castSucc ⊔ y (Fin.last (k + 2)) := ite_eq_left rfl
    have hz_sup : Finset.univ.sup' Finset.univ_nonempty z =
        Finset.univ.sup' Finset.univ_nonempty y := by
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by
        dsimp only [z]; split_ifs
        exacts [sup_le (Finset.le_sup' y (Finset.mem_univ _))
          (Finset.le_sup' y (Finset.mem_univ _)), Finset.le_sup' y (Finset.mem_univ _)])
        (Finset.sup'_le _ _ fun i _ ↦ ?_)
      rcases Fin.eq_castSucc_or_eq_last i with ⟨m, rfl⟩ | rfl
      · by_cases hm : m = last
        · subst hm; exact le_sup_left.trans (hz_last ▸ Finset.le_sup' z (Finset.mem_univ _))
        · exact (ite_eq_right hm : z m = y m.castSucc) ▸ Finset.le_sup' z (Finset.mem_univ m)
      · exact le_sup_right.trans (hz_last ▸ Finset.le_sup' z (Finset.mem_univ _))
    rw [← hz_sup, hk x z]
    refine Finset.sup'_le _ _ fun j _ ↦ (inf_le_inf_left x (Finset.sup'_le _ _ fun i hi ↦ ?_)).trans
      (Finset.le_sup' (fun m ↦ x ⊓ ((Finset.univ.erase m).sup' (finEraseNonempty m) y))
        (Finset.mem_univ j.castSucc))
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    dsimp only [z]; split_ifs with hil
    · exact sup_le (Finset.le_sup' y (Finset.mem_erase.mpr
        ⟨fun heq ↦ hij (hil.trans (Fin.castSucc_injective _ heq)), Finset.mem_univ _⟩))
        (Finset.le_sup' y (Finset.mem_erase.mpr ⟨(Fin.castSucc_lt_last j).ne', Finset.mem_univ _⟩))
    · exact Finset.le_sup' y (Finset.mem_erase.mpr
        ⟨fun heq ↦ hij (Fin.castSucc_injective _ heq), Finset.mem_univ _⟩)

/-- Monotonicity of $n$-distributivity in `n`. -/
theorem IsNDistributive.mono {L : Type*} [Lattice L] {m n : ℕ}
    (hmn : m ≤ n) (h : IsNDistributive L m) : IsNDistributive L n := by
  induction n with
  | zero => obtain rfl : m = 0 := Nat.le_zero.mp hmn; exact h
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    exacts [h, isNDistributive_succ_of (ih (Nat.lt_succ_iff.mp hlt))]

private lemma isModularLattice_of_surjective {L M F : Type*} [Lattice L] [Lattice M]
    [FunLike F L M] [LatticeHomClass F L M] (_ : IsModularLattice L)
    (f : F) (hf : Function.Surjective f) : IsModularLattice M := by
  rw [isModularLattice_iff_inf_sup_inf_assoc]
  intro x y z
  obtain ⟨a, rfl⟩ := hf x
  obtain ⟨b, rfl⟩ := hf y
  obtain ⟨c, rfl⟩ := hf z
  simp only [← map_inf, ← map_sup]
  exact congrArg f IsModularLattice.inf_sup_inf_assoc

/-- Surjective lattice homomorphisms preserve $n$-distributivity. -/
theorem IsNDistributive.of_surjective {L M F : Type*} [Lattice L] [Lattice M]
    [FunLike F L M] [LatticeHomClass F L M] {n : ℕ} (h : IsNDistributive L n)
    (f : F) (hf : Function.Surjective f) : IsNDistributive M n := by
  cases n with
  | zero => rw [isNDistributive_zero_iff] at h ⊢; exact hf.subsingleton
  | succ k =>
    obtain ⟨hmod, hk⟩ := (isNDistributive_succ_iff L k).mp h
    refine (isNDistributive_succ_iff M k).mpr
      ⟨isModularLattice_of_surjective hmod f hf, fun x y ↦ ?_⟩
    obtain ⟨a, rfl⟩ := hf x; choose b hb using fun i ↦ hf (y i)
    rw [show y = f ∘ b from funext fun i ↦ (hb i).symm,
      ← map_finset_sup' f Finset.univ_nonempty b, ← map_inf, hk a b, map_finset_sup' f]
    exact Finset.sup'_congr Finset.univ_nonempty rfl fun j _ ↦ by simp [map_inf, map_finset_sup' f]

/-- Order isomorphisms preserve $n$-distributivity. -/
theorem IsNDistributive.orderIso {L M : Type*} [Lattice L] [Lattice M] {n : ℕ}
    (h : IsNDistributive L n) (e : L ≃o M) : IsNDistributive M n :=
  h.of_surjective e e.surjective

end Order

/-- Order isomorphisms preserve and reflect $n$-distributivity. -/
theorem OrderIso.isNDistributive_iff {L M : Type*} [Lattice L] [Lattice M]
    (e : L ≃o M) {n : ℕ} : Order.IsNDistributive L n ↔ Order.IsNDistributive M n :=
  ⟨fun h ↦ h.orderIso e, fun h ↦ h.orderIso e.symm⟩

namespace Order

/-- Every sublattice of an $n$-distributive lattice is $n$-distributive. -/
theorem IsNDistributive.sublattice {L : Type*} [Lattice L] {n : ℕ}
    (h : IsNDistributive L n) (K : Sublattice L) : IsNDistributive K n := by
  cases n with
  | zero => rw [isNDistributive_zero_iff] at h ⊢; exact inferInstance
  | succ k =>
    obtain ⟨hmod, hk⟩ := (isNDistributive_succ_iff L k).mp h; let _ := hmod
    refine (isNDistributive_succ_iff K k).mpr ⟨inferInstance, fun x y ↦ Subtype.ext ?_⟩
    have hcoe (s : Finset (Fin (k + 2))) (hs : s.Nonempty) (g : Fin (k + 2) → K) :
        ((s.sup' hs g : K) : L) = s.sup' hs fun i ↦ (g i : L) := map_finset_sup' K.subtype hs g
    rw [Sublattice.coe_inf, hcoe _ _ y, hk (x : L) (fun i ↦ (y i : L)),
      hcoe _ _ (fun j ↦ x ⊓ ((Finset.univ.erase j).sup' (finEraseNonempty j) y))]
    exact Finset.sup'_congr Finset.univ_nonempty rfl fun j _ ↦ by rw [Sublattice.coe_inf, hcoe]

/-- Dependent products of $n$-distributive lattices are $n$-distributive. -/
theorem IsNDistributive.pi {ι : Type*} {L : ι → Type*} [∀ i, Lattice (L i)] {n : ℕ}
    (h : ∀ i, IsNDistributive (L i) n) : IsNDistributive (∀ i, L i) n := by
  cases n with
  | zero =>
    have := fun i ↦ (isNDistributive_zero_iff (L i)).mp (h i)
    exact (isNDistributive_zero_iff _).mpr inferInstance
  | succ k =>
    refine (isNDistributive_succ_iff _ k).mpr ⟨⟨fun {x} y {z} hxz i ↦ by
      let _ := ((isNDistributive_succ_iff (L i) k).mp (h i)).1
      exact sup_inf_le_assoc_of_le (y i) (hxz i)⟩, fun x y ↦ ?_⟩
    ext i; simpa only [Pi.inf_apply, Finset.sup'_apply] using
      ((isNDistributive_succ_iff (L i) k).mp (h i)).2 (x i) (fun m ↦ y m i)

/-- Binary products of $n$-distributive lattices are $n$-distributive. -/
theorem IsNDistributive.prod {L M : Type*} [Lattice L] [Lattice M] {n : ℕ}
    (hL : IsNDistributive L n) (hM : IsNDistributive M n) : IsNDistributive (L × M) n := by
  cases n with
  | zero =>
    have := (isNDistributive_zero_iff L).mp hL; have := (isNDistributive_zero_iff M).mp hM
    exact (isNDistributive_zero_iff _).mpr inferInstance
  | succ k =>
    obtain ⟨hmodL, hkL⟩ := (isNDistributive_succ_iff L k).mp hL
    obtain ⟨hmodM, hkM⟩ := (isNDistributive_succ_iff M k).mp hM
    refine (isNDistributive_succ_iff _ k).mpr ⟨⟨fun {x} y {z} hxz ↦
      ⟨by let _ := hmodL; exact sup_inf_le_assoc_of_le y.1 hxz.1,
        by let _ := hmodM; exact sup_inf_le_assoc_of_le y.2 hxz.2⟩⟩, fun x y ↦ Prod.ext ?_ ?_⟩
    · have h1 (s : Finset (Fin (k + 2))) (hs : s.Nonempty) (g : Fin (k + 2) → L × M) :
          (s.sup' hs g).1 = s.sup' hs fun m ↦ (g m).1 :=
        map_finset_sup' (LatticeHom.fst : LatticeHom (L × M) L) hs g
      simpa only [Prod.fst_inf, h1] using hkL x.1 (fun m ↦ (y m).1)
    · have h2 (s : Finset (Fin (k + 2))) (hs : s.Nonempty) (g : Fin (k + 2) → L × M) :
          (s.sup' hs g).2 = s.sup' hs fun m ↦ (g m).2 :=
        map_finset_sup' (LatticeHom.snd : LatticeHom (L × M) M) hs g
      simpa only [Prod.snd_inf, h2] using hkM x.2 (fun m ↦ (y m).2)

/-- Closed intervals `Set.Icc a b` in an $n$-distributive lattice are $n$-distributive. -/
theorem IsNDistributive.icc {L : Type*} [Lattice L] {n : ℕ}
    (h : IsNDistributive L n) (a b : L) : IsNDistributive (Set.Icc a b) n :=
  (h.sublattice { carrier := Set.Icc a b
                  supClosed' := fun _ hx _ hy ↦ ⟨le_sup_of_le_left hx.1, sup_le hx.2 hy.2⟩
                  infClosed' := fun _ hx _ hy ↦ ⟨le_inf hx.1 hy.1, inf_le_left.trans hx.2⟩ }
    ).orderIso ⟨⟨fun x ↦ ⟨x.val, x.property⟩, fun x ↦ ⟨x.val, x.property⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩

/-- Any bounded modular lattice of Krull dimension at most `n` is $n$-distributive. -/
theorem isNDistributive_of_krullDim_le {L : Type*} [Lattice L] [BoundedOrder L]
    [IsModularLattice L] {n : ℕ} (h : Order.krullDim L ≤ n) : IsNDistributive L n := by
  cases n with
  | zero =>
    rw [isNDistributive_zero_iff, ← Order.krullDim_eq_zero_iff_of_orderBot]
    exact le_antisymm (by simpa using h) Order.krullDim_nonneg
  | succ k =>
    refine (isNDistributive_succ_iff L k).mpr
      ⟨inferInstance, fun x y ↦ le_antisymm ?_ (inf_sup'_ge x y)⟩
    let pref : Fin (k + 3) → L := fun m ↦
      (Finset.univ.filter fun i : Fin (k + 2) ↦ i.val < m.val).sup y
    have hmono : ∀ m : Fin (k + 2), pref m.castSucc ≤ pref m.succ := fun m ↦
      Finset.sup_mono fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, Fin.val_succ]
          at hi ⊢; omega
    obtain ⟨m, hm⟩ : ∃ m : Fin (k + 2), pref m.castSucc = pref m.succ := by
      by_contra! hne
      let p : LTSeries L := ⟨k + 2, pref, fun m ↦ lt_of_le_of_ne (hmono m) (hne m)⟩
      exact absurd (by simpa [p] using (Order.LTSeries.length_le_krullDim p).trans h :
        ((k + 2 : ℕ) : WithBot ℕ∞) ≤ ((k + 1 : ℕ) : WithBot ℕ∞)) (by norm_cast; omega)
    have hym_le : y m ≤ (Finset.univ.erase m).sup' (finEraseNonempty m) y := by
      have h1 : y m ≤ pref m.succ := Finset.le_sup (f := y)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ m, by simp [Fin.val_succ]⟩)
      rw [← hm] at h1
      exact h1.trans (Finset.sup_le fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc] at hi
        exact Finset.le_sup' y (Finset.mem_erase.mpr
          ⟨fun h ↦ by subst h; omega, Finset.mem_univ i⟩))
    have hsup_eq : Finset.univ.sup' Finset.univ_nonempty y =
        (Finset.univ.erase m).sup' (finEraseNonempty m) y :=
      le_antisymm (Finset.sup'_le _ _ fun i _ ↦ if him : i = m then him ▸ hym_le
        else Finset.le_sup' y (Finset.mem_erase.mpr ⟨him, Finset.mem_univ i⟩))
        (Finset.sup'_le _ _ fun i _ ↦ Finset.le_sup' y (Finset.mem_univ i))
    exact hsup_eq ▸ Finset.le_sup'
      (fun j ↦ x ⊓ ((Finset.univ.erase j).sup' (finEraseNonempty j) y)) (Finset.mem_univ m)

/-! ### 2. Boolean Cubes and Birkhoff's $2^k$-Independence Lemma -/

/-- The `i`-th atom in `Fin k → Bool`. -/
def boolAtom {k : ℕ} (i : Fin k) : Fin k → Bool := fun j ↦ decide (j = i)

/-- Definitional unfolding of `Order.boolAtom`. -/
theorem boolAtom_def {k : ℕ} (i : Fin k) : boolAtom i = fun j ↦ decide (j = i) := by rfl

/-- Pointwise evaluation of `Order.boolAtom i`. -/
@[simp, grind =] theorem boolAtom_apply {k : ℕ} (i j : Fin k) :
    boolAtom i j = decide (j = i) := by rfl

/-- Evaluating `Order.boolAtom i` at `i` gives `true`. -/
theorem boolAtom_self {k : ℕ} (i : Fin k) : boolAtom i i = true := by simp

/-- Evaluating `Order.boolAtom i` at `j ≠ i` gives `false`. -/
theorem boolAtom_ne {k : ℕ} {i j : Fin k} (h : j ≠ i) :
    boolAtom i j = false := by simp [h]

/-- `Order.boolAtom` is injective. -/
theorem boolAtom_injective {k : ℕ} : Function.Injective (boolAtom (k := k)) :=
  fun i _ h ↦ by simpa using (congrFun h i).symm

/-- The `i`-th coatom in `Fin k → Bool`. -/
def boolCoatom {k : ℕ} (i : Fin k) : Fin k → Bool := fun j ↦ decide (j ≠ i)

/-- Definitional unfolding of `Order.boolCoatom`. -/
theorem boolCoatom_def {k : ℕ} (i : Fin k) : boolCoatom i = fun j ↦ decide (j ≠ i) := by rfl

/-- Pointwise evaluation of `Order.boolCoatom i`. -/
@[simp, grind =] theorem boolCoatom_apply {k : ℕ} (i j : Fin k) :
    boolCoatom i j = decide (j ≠ i) := by rfl

private lemma compl_boolAtom {k : ℕ} (i : Fin k) :
    (fun j ↦ !(boolAtom i j)) = boolCoatom i := by ext j; by_cases h : j = i <;> simp [h]

private lemma compl_boolCoatom {k : ℕ} (i : Fin k) :
    (fun j ↦ !(boolCoatom i j)) = boolAtom i := by ext j; by_cases h : j = i <;> simp [h]

private lemma finset_sup_boolAtom_apply {k : ℕ} (S : Finset (Fin k)) (j : Fin k) :
    (S.sup boolAtom) j = decide (j ∈ S) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a s _ ih =>
    simp only [Finset.sup_insert, Pi.sup_apply, ih, boolAtom_apply, Finset.mem_insert]
    by_cases hja : j = a <;> by_cases hjs : j ∈ s <;> simp [hja, hjs]

private lemma erase_sup'_boolAtom {k : ℕ} (i : Fin (k + 2)) :
    (Finset.univ.erase i).sup' (finEraseNonempty i) boolAtom = boolCoatom i := by
  rw [Finset.sup'_eq_sup]; ext j; rw [finset_sup_boolAtom_apply, boolCoatom_apply]; simp

private lemma univ_sup'_boolAtom {k : ℕ} :
    Finset.univ.sup' Finset.univ_nonempty (boolAtom (k := k + 1)) = ⊤ := by
  rw [Finset.sup'_eq_sup]; ext j; rw [finset_sup_boolAtom_apply]; simp

private def boolSetJoin {L : Type*} [Lattice L] {k : ℕ} (u : L) (a : Fin k → L)
    (S : Finset (Fin k)) : L :=
  if hS : S.Nonempty then S.sup' hS a else u

private lemma boolSetJoin_nonempty {L : Type*} [Lattice L] {k : ℕ} {u : L} {a : Fin k → L}
    {S : Finset (Fin k)} (hS : S.Nonempty) : boolSetJoin u a S = S.sup' hS a :=
  dite_eq_left hS

private lemma boolSetJoin_empty {L : Type*} [Lattice L] {k : ℕ} (u : L) (a : Fin k → L) :
    boolSetJoin u a ∅ = u :=
  dite_eq_right Finset.not_nonempty_empty

private lemma le_boolSetJoin {L : Type*} [Lattice L] {k : ℕ} {u : L} {a : Fin k → L}
    (hle : ∀ i, u ≤ a i) (S : Finset (Fin k)) : u ≤ boolSetJoin u a S := by
  by_cases hS : S.Nonempty
  · rw [boolSetJoin_nonempty hS]; exact (hle hS.choose).trans (Finset.le_sup' a hS.choose_spec)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, boolSetJoin_empty]

private lemma boolSetJoin_mono {L : Type*} [Lattice L] {k : ℕ} {u : L} {a : Fin k → L}
    (hle : ∀ i, u ≤ a i) {S T : Finset (Fin k)} (hST : S ⊆ T) :
    boolSetJoin u a S ≤ boolSetJoin u a T := by
  by_cases hS : S.Nonempty
  · rw [boolSetJoin_nonempty hS, boolSetJoin_nonempty (hS.mono hST)]
    exact Finset.sup'_le hS _ fun _ hi ↦ Finset.le_sup' a (hST hi)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, boolSetJoin_empty]; exact le_boolSetJoin hle T

private lemma boolSetJoin_union {L : Type*} [Lattice L] {k : ℕ} {u : L} {a : Fin k → L}
    (hle : ∀ i, u ≤ a i) (S T : Finset (Fin k)) :
    boolSetJoin u a (S ∪ T) = boolSetJoin u a S ⊔ boolSetJoin u a T := by
  by_cases hS : S.Nonempty <;> by_cases hT : T.Nonempty
  · rw [boolSetJoin_nonempty (hS.mono Finset.subset_union_left), boolSetJoin_nonempty hS,
      boolSetJoin_nonempty hT, Finset.sup'_union]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT, Finset.union_empty, boolSetJoin_empty]
    exact (sup_of_le_left (le_boolSetJoin hle S)).symm
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.empty_union, boolSetJoin_empty]
    exact (sup_of_le_right (le_boolSetJoin hle T)).symm
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.not_nonempty_iff_eq_empty.mp hT,
      Finset.empty_union, boolSetJoin_empty, sup_idem]

private lemma inf_sup_eq_of_indep {L : Type*} [Lattice L] [IsModularLattice L]
    {u a b c : L} (hua : u ≤ a) (hub : u ≤ b) (huc : u ≤ c)
    (hbc : b ⊓ c = u) (habc : a ⊓ (b ⊔ c) = u) : (a ⊔ b) ⊓ c = u := by
  let w := (a ⊔ b) ⊓ (b ⊔ c); have hbw : b ≤ w := le_inf le_sup_right le_sup_left
  have hmod := sup_inf_assoc_of_le a hbw
  rw [inf_eq_right.mpr (sup_comm a b ▸ inf_le_left : w ≤ b ⊔ a)] at hmod
  have haw : a ⊓ w = u :=
    le_antisymm ((inf_le_inf_left a inf_le_right).trans habc.le) (le_inf hua (hub.trans hbw))
  have hwb : w = b := by rw [hmod, haw, sup_of_le_left hub]
  exact le_antisymm ((le_inf ((inf_le_inf_left (a ⊔ b) le_sup_right).trans hwb.le)
    inf_le_right).trans hbc.le) (le_inf (hua.trans le_sup_left) huc)

private lemma boolSetJoin_disjoint_inf_bounded {L : Type*} [Lattice L] [IsModularLattice L]
    {k : ℕ} {u : L} {a : Fin k → L} (hle : ∀ i, u ≤ a i)
    (hind : ∀ (j : Fin k) (hj : (Finset.Iio j).Nonempty), a j ⊓ (Finset.Iio j).sup' hj a = u)
    (m : ℕ) :
    ∀ S T : Finset (Fin k), (∀ x ∈ S, x.val < m) → (∀ x ∈ T, x.val < m) → Disjoint S T →
      boolSetJoin u a S ⊓ boolSetJoin u a T = u := by
  induction m with
  | zero =>
    intro S T hS hT _
    rw [Finset.eq_empty_of_forall_notMem fun x hx ↦ Nat.not_lt_zero _ (hS x hx),
      Finset.eq_empty_of_forall_notMem fun x hx ↦ Nat.not_lt_zero _ (hT x hx),
      boolSetJoin_empty, inf_idem]
  | succ m ih =>
    intro S T hS hT hST
    by_cases hm : m < k
    · let j : Fin k := ⟨m, hm⟩; let S' := S.erase j; let T' := T.erase j
      have hlt : ∀ U : Finset (Fin k), (∀ x ∈ U, x.val < m + 1) → ∀ x ∈ U.erase j, x.val < m :=
        fun U hU x hx ↦ by
          rcases Finset.mem_erase.mp hx with ⟨hxj, hxU⟩
          have := hU x hxU; have hne : x.val ≠ m := fun h ↦ hxj (Fin.ext h); omega
      have hS'_lt := hlt S hS; have hT'_lt := hlt T hT
      have hIH :=
        ih S' T' hS'_lt hT'_lt (hST.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _))
      have hj_union : S' ∪ T' ⊆ Finset.Iio j := fun x hx ↦ Finset.mem_Iio.mpr <| Fin.lt_def.mpr <|
        (Finset.mem_union.mp hx).elim (hS'_lt x) (hT'_lt x)
      have haj_inf : a j ⊓ (boolSetJoin u a S' ⊔ boolSetJoin u a T') = u := by
        rw [← boolSetJoin_union hle S' T']
        refine le_antisymm ?_ (le_inf (hle j) (le_boolSetJoin hle _))
        by_cases hne : (S' ∪ T').Nonempty
        · have hIio : (Finset.Iio j).Nonempty := hne.mono hj_union
          have hsub := boolSetJoin_mono hle hj_union; rw [boolSetJoin_nonempty hIio] at hsub
          exact (inf_le_inf_left (a j) hsub).trans (hind j hIio).le
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, boolSetJoin_empty, inf_of_le_right (hle j)]
      have hjoin : ∀ U : Finset (Fin k), j ∈ U →
          boolSetJoin u a U = a j ⊔ boolSetJoin u a (U.erase j) := fun U hjU ↦ by
        conv_lhs => rw [← Finset.insert_erase hjU, ← Finset.singleton_union]
        rw [boolSetJoin_union hle, boolSetJoin_nonempty (Finset.singleton_nonempty j),
          Finset.sup'_singleton]
      by_cases hjS : j ∈ S
      · rw [hjoin S hjS, ← Finset.erase_eq_of_notMem (Finset.disjoint_left.mp hST hjS)]
        exact inf_sup_eq_of_indep (hle j) (le_boolSetJoin hle S') (le_boolSetJoin hle T')
          hIH haj_inf
      · by_cases hjT : j ∈ T
        · rw [hjoin T hjT, ← Finset.erase_eq_of_notMem hjS, inf_comm]
          rw [inf_comm] at hIH; rw [sup_comm] at haj_inf
          exact inf_sup_eq_of_indep (hle j) (le_boolSetJoin hle T') (le_boolSetJoin hle S')
            hIH haj_inf
        · dsimp only [S', T'] at hIH
          rwa [Finset.erase_eq_of_notMem hjS, Finset.erase_eq_of_notMem hjT] at hIH
    · exact ih S T (fun x _ ↦ Nat.lt_of_lt_of_le x.isLt (not_lt.mp hm))
        (fun x _ ↦ Nat.lt_of_lt_of_le x.isLt (not_lt.mp hm)) hST

private lemma boolSetJoin_inf {L : Type*} [Lattice L] [IsModularLattice L]
    {k : ℕ} {u : L} {a : Fin k → L} (hle : ∀ i, u ≤ a i)
    (hind : ∀ (j : Fin k) (hj : (Finset.Iio j).Nonempty), a j ⊓ (Finset.Iio j).sup' hj a = u)
    (S T : Finset (Fin k)) :
    boolSetJoin u a (S ∩ T) = boolSetJoin u a S ⊓ boolSetJoin u a T := by
  let A := boolSetJoin u a (S ∩ T); let B := boolSetJoin u a (S \ T)
  let C := boolSetJoin u a (T \ S)
  have hS_eq : boolSetJoin u a S = A ⊔ B := by
    rw [show S = (S ∩ T) ∪ (S \ T) by ext; simp, boolSetJoin_union hle]
  have hT_eq : boolSetJoin u a T = A ⊔ C := by
    rw [show T = (S ∩ T) ∪ (T \ S) by rw [Finset.inter_comm]; ext; simp, boolSetJoin_union hle]
  have hmod := sup_inf_assoc_of_le C (le_sup_left : A ≤ A ⊔ B)
  rw [inf_comm (A ⊔ C) (A ⊔ B), inf_comm C (A ⊔ B)] at hmod
  have hABC : (A ⊔ B) ⊓ C = u := hS_eq ▸ boolSetJoin_disjoint_inf_bounded hle hind k S (T \ S)
    (fun x _ ↦ x.isLt) (fun x _ ↦ x.isLt)
    (Finset.disjoint_iff_ne.mpr fun x hx y hy hxy ↦ (Finset.mem_sdiff.mp hy).2 (hxy ▸ hx))
  rw [hS_eq, hT_eq, hmod, hABC, sup_of_le_left (le_boolSetJoin hle (S ∩ T))]

/-- Birkhoff's $2^k$-independence construction for modular lattices: given `u ≤ a i` (`i : Fin k`)
with `a j ⊓ (Finset.Iio j).sup' hj a = u`, the join map sending `s` to `⨆_{s i = true} a i` (or
`u` when `s = ⊥`) defines a `LatticeHom (Fin k → Bool) L`. -/
def latticeHomBoolOfIndependent {L : Type*} [Lattice L] [IsModularLattice L] {k : ℕ}
    (u : L) (a : Fin k → L) (hle : ∀ i, u ≤ a i)
    (hind : ∀ (j : Fin k) (hj : (Finset.Iio j).Nonempty), a j ⊓ (Finset.Iio j).sup' hj a = u) :
    LatticeHom (Fin k → Bool) L where
  toFun s := boolSetJoin u a (Finset.univ.filter fun i ↦ s i = true)
  map_sup' s t := by
    rw [show (Finset.univ.filter fun i ↦ (s ⊔ t) i = true) = (Finset.univ.filter fun i ↦
      s i = true) ∪ (Finset.univ.filter fun i ↦ t i = true) by ext; simp [Bool.or_eq_true]]
    exact boolSetJoin_union hle _ _
  map_inf' s t := by
    rw [show (Finset.univ.filter fun i ↦ (s ⊓ t) i = true) = (Finset.univ.filter fun i ↦
      s i = true) ∩ (Finset.univ.filter fun i ↦ t i = true) by ext; simp [Bool.and_eq_true]]
    exact boolSetJoin_inf hle hind _ _

/-- Evaluation formula for `Order.latticeHomBoolOfIndependent`. -/
theorem latticeHomBoolOfIndependent_apply {L : Type*} [Lattice L]
    [IsModularLattice L] {k : ℕ} (u : L) (a : Fin k → L) (hle : ∀ i, u ≤ a i)
    (hind : ∀ (j : Fin k) (hj : (Finset.Iio j).Nonempty), a j ⊓ (Finset.Iio j).sup' hj a = u)
    (s : Fin k → Bool) :
    latticeHomBoolOfIndependent u a hle hind s =
      if h : (Finset.univ.filter fun i ↦ s i = true).Nonempty then
        (Finset.univ.filter fun i ↦ s i = true).sup' h a
      else u := by rfl

/-- `Order.latticeHomBoolOfIndependent` maps `⊥` to `u`. -/
@[simp, grind =] theorem latticeHomBoolOfIndependent_bot {L : Type*} [Lattice L]
    [IsModularLattice L] {k : ℕ} (u : L) (a : Fin k → L) (hle : ∀ i, u ≤ a i)
    (hind : ∀ (j : Fin k) (hj : (Finset.Iio j).Nonempty), a j ⊓ (Finset.Iio j).sup' hj a = u) :
    latticeHomBoolOfIndependent u a hle hind ⊥ = u := by simp [latticeHomBoolOfIndependent_apply]

/-- `Order.latticeHomBoolOfIndependent` maps `Order.boolAtom i` to `a i`. -/
@[simp, grind =] theorem latticeHomBoolOfIndependent_boolAtom {L : Type*} [Lattice L]
    [IsModularLattice L] {k : ℕ} (u : L) (a : Fin k → L) (hle : ∀ i, u ≤ a i)
    (hind : ∀ (j : Fin k) (hj : (Finset.Iio j).Nonempty), a j ⊓ (Finset.Iio j).sup' hj a = u)
    (i : Fin k) :
    latticeHomBoolOfIndependent u a hle hind (boolAtom i) = a i := by
  rw [latticeHomBoolOfIndependent_apply,
    show (Finset.univ.filter fun j ↦ boolAtom i j = true) = {i} by ext; simp [boolAtom_apply]]
  simp

/-- Injectivity in Birkhoff's $2^k$-independence lemma when `u < a i` for all `i : Fin k`. -/
theorem latticeHomBoolOfIndependent_injective {L : Type*} [Lattice L] [IsModularLattice L] {k : ℕ}
    (u : L) (a : Fin k → L) (hle : ∀ i, u ≤ a i)
    (hind : ∀ (j : Fin k) (hj : (Finset.Iio j).Nonempty), a j ⊓ (Finset.Iio j).sup' hj a = u)
    (hlt : ∀ i, u < a i) :
    Function.Injective (latticeHomBoolOfIndependent u a hle hind) := by
  let φ := latticeHomBoolOfIndependent u a hle hind
  have hsep : ∀ {x y : Fin k → Bool} {i : Fin k},
      φ x = φ y → x i = true → y i = false → False := fun {x y i} hxy hxi hyi ↦ by
    have h1 : a i ≤ φ x := (latticeHomBoolOfIndependent_boolAtom u a hle hind i) ▸
      OrderHomClass.mono φ fun j hj ↦ if hji : j = i then by subst hji; simp [hxi]
        else by simp [boolAtom_apply, hji] at hj
    have h2 : a i ⊓ φ y = u := by
      rw [← latticeHomBoolOfIndependent_boolAtom u a hle hind i, ← map_inf, show boolAtom i ⊓ y = ⊥
        from by ext j; by_cases hji : j = i <;> simp [boolAtom_apply, hji, hyi],
        latticeHomBoolOfIndependent_bot]
    exact (hlt i).ne' ((inf_of_le_left h1).symm.trans (hxy ▸ h2))
  intro s t hst; ext i; cases hs : s i <;> cases ht : t i
  exacts [rfl, absurd (hsep hst.symm ht hs) False.elim, absurd (hsep hst hs ht) False.elim, rfl]

/-- Symmetric `Fin (k + 2)` variant of Birkhoff's $2^k$-independence construction from
`a j ⊓ (Finset.univ.erase j).sup' _ a = u`. -/
def latticeHomBoolOfEraseIndependent {L : Type*} [Lattice L] [IsModularLattice L] {k : ℕ}
    (u : L) (a : Fin (k + 2) → L) (hle : ∀ i, u ≤ a i)
    (hind : ∀ j : Fin (k + 2),
      a j ⊓ ((Finset.univ.erase j).sup' (finEraseNonempty j) a) = u) :
    LatticeHom (Fin (k + 2) → Bool) L :=
  latticeHomBoolOfIndependent u a hle fun j hj ↦ le_antisymm
    ((inf_le_inf_left (a j) (Finset.sup'_le hj a fun i hi ↦ Finset.le_sup' a (Finset.mem_erase.mpr
      ⟨(Finset.mem_Iio.mp hi).ne, Finset.mem_univ i⟩))).trans (hind j).le)
    (le_inf (hle j) (Finset.le_sup' a hj.choose_spec |>.trans' (hle _)))

/-- Injectivity of `Order.latticeHomBoolOfEraseIndependent` when `u < a i` for all `i`. -/
theorem latticeHomBoolOfEraseIndependent_injective {L : Type*} [Lattice L] [IsModularLattice L]
    {k : ℕ} (u : L) (a : Fin (k + 2) → L) (hle : ∀ i, u ≤ a i)
    (hind : ∀ j : Fin (k + 2),
      a j ⊓ ((Finset.univ.erase j).sup' (finEraseNonempty j) a) = u)
    (hlt : ∀ i, u < a i) :
    Function.Injective (latticeHomBoolOfEraseIndependent u a hle hind) :=
  latticeHomBoolOfIndependent_injective u a hle _ hlt

/-! ### 3. Huhn's Forbidden-Frame Characterization and Self-Duality -/

private lemma inf'_erase_zero_sup_boolAtom {k : ℕ} :
    (Finset.univ.erase (0 : Fin (k + 2))).inf' (finEraseNonempty 0)
      (fun m ↦ ((Finset.univ.erase 0).erase m).sup boolAtom) = ⊥ := by
  ext r
  apply le_antisymm _ bot_le
  let m : Fin (k + 2) := if r = 0 then ⟨1, by omega⟩ else r
  have hm0 : m ≠ 0 := by dsimp [m]; split_ifs with h <;> simp [h]
  exact (Finset.inf'_le (fun m ↦ ((Finset.univ.erase 0).erase m).sup boolAtom)
    (Finset.mem_erase.mpr ⟨hm0, Finset.mem_univ m⟩) r).trans_eq
    (by rw [finset_sup_boolAtom_apply]; dsimp [m]; split_ifs with h <;> simp [h])

private lemma exists_coatomFrame_of_atomFrame {L : Type*} [Lattice L] [IsModularLattice L]
    {k : ℕ} (f : LatticeHom (Fin (k + 2) → Bool) L) (w : L)
    (hw : ∀ i : Fin (k + 2), f (boolAtom i) ⊓ w = f ⊥ ∧ f (boolAtom i) ⊔ w = f ⊤) :
    ∃ w' : L, ∀ i : Fin (k + 2),
      f (boolCoatom i) ⊓ w' = f ⊥ ∧ f (boolCoatom i) ⊔ w' = f ⊤ := by
  -- Step 1: Define the auxiliary elements `t m` and their meet `w' = ⨅_{m ≠ 0} t m`.
  let e : Fin (k + 2) → L := fun i ↦ f (boolAtom i)
  let c : Fin (k + 2) → L := fun i ↦ f (boolCoatom i)
  let S : Fin (k + 2) → Finset (Fin (k + 2)) := fun m ↦ (Finset.univ.erase 0).erase m
  let t : Fin (k + 2) → L := fun m ↦ (w ⊓ (e 0 ⊔ e m)) ⊔ f ((S m).sup boolAtom)
  let w' : L := (Finset.univ.erase 0).inf' (finEraseNonempty 0) t
  have ht_top : ∀ m, t m ≤ f ⊤ := fun m ↦ sup_le (inf_le_right.trans (sup_le
    (OrderHomClass.mono f le_top) (OrderHomClass.mono f le_top))) (OrderHomClass.mono f le_top)
  have hbot_w' : f ⊥ ≤ w' :=
    Finset.le_inf' _ _ fun _ _ ↦ le_sup_of_le_right (OrderHomClass.mono f bot_le)
  have he_Sm : ∀ m j, j ≠ 0 → j ≠ m → e j ≤ f ((S m).sup boolAtom) := fun m j hj0 hjm ↦
    OrderHomClass.mono f (Finset.le_sup (f := boolAtom)
      (Finset.mem_erase.mpr ⟨hjm, Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩⟩))
  have he_c : ∀ r i, r ≠ i → e r ≤ c i := fun r i hri ↦ OrderHomClass.mono f fun q ↦ by
    rw [boolAtom_apply, boolCoatom_apply]; by_cases hqr : q = r <;> simp [hqr, hri]
  have hSm_c : ∀ m i, i = 0 ∨ i = m → f ((S m).sup boolAtom) ≤ c i := fun m i hi ↦ by
    apply OrderHomClass.mono f; intro r; rw [finset_sup_boolAtom_apply, boolCoatom_apply]
    rcases hi with rfl | rfl <;> [by_cases hr : r = 0; by_cases hr : r = i] <;> simp [S, hr]
  -- Step 2: Establish modular join/meet identities for `t m` with `e i` and `c i`.
  have ht_sup : ∀ m i, i = 0 ∨ i = m → t m ⊔ e i = f ⊤ := fun m i hi ↦ by
    have hmod := sup_inf_assoc_of_le w
      (hi.elim (fun h ↦ h ▸ le_sup_left) (fun h ↦ h ▸ le_sup_right) : e i ≤ e 0 ⊔ e m)
    rw [(hw i).2, inf_of_le_right (sup_le (OrderHomClass.mono f le_top)
      (OrderHomClass.mono f le_top))] at hmod
    have h2 : (e 0 ⊔ e m) ⊔ f ((S m).sup boolAtom) = f ⊤ := by
      rw [← map_sup, ← map_sup, show (boolAtom 0 ⊔ boolAtom m) ⊔ (S m).sup boolAtom = ⊤ by
        ext r; rw [Pi.sup_apply, Pi.sup_apply, finset_sup_boolAtom_apply]
        by_cases hr0 : r = 0 <;> by_cases hrm : r = m <;> simp [S, hr0, hrm]]
    rw [show t m ⊔ e i = ((w ⊓ (e 0 ⊔ e m)) ⊔ e i) ⊔ f ((S m).sup boolAtom) by
      simp only [t, sup_right_comm], sup_comm _ (e i), ← hmod, h2]
  have ht_inf : ∀ m i, i = 0 ∨ i = m → m ≠ 0 → t m ⊓ c i = f ((S m).sup boolAtom) :=
    fun m i hi hm0 ↦ by
      have hmod := sup_inf_assoc_of_le (w ⊓ (e 0 ⊔ e m)) (hSm_c m i hi)
      rw [sup_comm (f ((S m).sup boolAtom)) _] at hmod
      have hprod : (e 0 ⊔ e m) ⊓ c i = e (if i = 0 then m else 0) := by
        rw [← map_sup, ← map_inf]; congr 1; ext r; rcases hi with hi0 | him
        · by_cases hr0 : r = 0 <;> by_cases hrm : r = m <;> simp [hi0, hr0, hrm, hm0, hm0.symm]
        · subst him; by_cases hr0 : r = 0 <;> by_cases hrm : r = i <;>
            simp [hr0, hrm, hm0, hm0.symm]
      have hbot : (w ⊓ (e 0 ⊔ e m)) ⊓ c i = f ⊥ := by
        rw [inf_assoc, hprod, inf_comm]; exact (hw _).1
      change t m ⊓ c i = f ((S m).sup boolAtom) ⊔ ((w ⊓ (e 0 ⊔ e m)) ⊓ c i) at hmod
      rw [hmod, hbot, sup_of_le_left (OrderHomClass.mono f bot_le)]
  -- Step 3: Verify `c i ⊓ w' = f ⊥` and `c i ⊔ w' = f ⊤` for all `i`.
  have hw'0 : c 0 ⊓ w' = f ⊥ := by
    refine le_antisymm ?_ (le_inf (OrderHomClass.mono f bot_le) hbot_w')
    calc c 0 ⊓ w' ≤ (Finset.univ.erase 0).inf' (finEraseNonempty 0) (fun m ↦ t m ⊓ c 0) :=
          Finset.le_inf' _ _ fun m hm ↦
            le_inf (inf_le_right.trans (Finset.inf'_le t hm)) inf_le_left
      _ = (Finset.univ.erase 0).inf' (finEraseNonempty 0) (fun m ↦ f ((S m).sup boolAtom)) :=
          Finset.inf'_congr (finEraseNonempty 0) rfl fun m hm ↦
            ht_inf m 0 (Or.inl rfl) (Finset.mem_erase.mp hm).1
      _ = f ⊥ := by
          rw [← inf'_erase_zero_sup_boolAtom, map_finset_inf' f]
          rfl
  have hw'_inf : ∀ i : Fin (k + 2), c i ⊓ w' = f ⊥ := fun i ↦
    if hi0 : i = 0 then hi0 ▸ hw'0 else le_antisymm
      ((le_inf ((inf_le_inf_left (c i) (Finset.inf'_le t (Finset.mem_erase.mpr
        ⟨hi0, Finset.mem_univ i⟩))).trans ((inf_comm (c i) (t i) ▸
        (ht_inf i i (Or.inr rfl) hi0).le).trans (hSm_c i 0 (Or.inl rfl)))) inf_le_right).trans
        hw'0.le) (le_inf (OrderHomClass.mono f bot_le) hbot_w')
  have hw'_sup : ∀ i : Fin (k + 2), c i ⊔ w' = f ⊤ := fun i ↦ by
    rw [sup_comm]
    let b : Fin (k + 2) := if i = 0 then (⟨1, by omega⟩ : Fin (k + 2)) else i
    have hb0 : b ≠ 0 := by dsimp only [b]; split_ifs with hi0; exacts [by simp, hi0]
    have hbase : t b ⊔ c i = f ⊤ := by
      by_cases hi0 : i = 0
      · subst hi0; rw [← sup_of_le_right (he_c b 0 hb0), ← sup_assoc, ht_sup b b (Or.inr rfl),
          sup_of_le_left (OrderHomClass.mono f le_top)]
      · rw [show b = i from ite_eq_right hi0, ← sup_of_le_right (he_c 0 i (Ne.symm hi0)),
          ← sup_assoc, ht_sup i 0 (Or.inl rfl), sup_of_le_left (OrderHomClass.mono f le_top)]
    have hind_sub : ∀ M ⊆ (Finset.univ.erase 0).erase b,
        (insert b M).inf' (Finset.insert_nonempty b M) t ⊔ c i = f ⊤ := by
      intro M
      induction M using Finset.induction with
      | empty =>
        intro _
        rw [Finset.inf'_congr (Finset.insert_nonempty b ∅) (rfl : insert b ∅ = {b})
            (fun _ _ ↦ rfl),
          Finset.inf'_singleton]
        exact hbase
      | insert m s hm ih =>
        intro hsub
        have hm_mem := hsub (Finset.mem_insert_self m s)
        have hmb : m ≠ b := (Finset.mem_erase.mp hm_mem).1
        have hm0 : m ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hm_mem).2).1
        have hmi : m ≠ i := by
          dsimp only [b] at hmb; split_ifs at hmb with hi0; exacts [hi0 ▸ hm0, hmb]
        let M' := insert b s
        have hM' : M'.Nonempty := Finset.insert_nonempty b s
        have hem_M : e m ≤ M'.inf' hM' t := Finset.le_inf' hM' _ fun r hr ↦
          (he_Sm r m hm0 (fun h ↦ (Finset.mem_insert.mp (h ▸ hr)).elim hmb hm)).trans le_sup_right
        have hmod := sup_inf_assoc_of_le (t m) hem_M
        rw [sup_comm (e m) (t m), ht_sup m m (Or.inr rfl),
          inf_of_le_right ((Finset.inf'_le t hM'.choose_spec).trans (ht_top hM'.choose))] at hmod
        rw [Finset.inf'_congr (Finset.insert_nonempty b (insert m s)) (Finset.insert_comm b m s)
            (fun _ _ ↦ rfl),
          Finset.inf'_insert hM' t, inf_comm (t m), ← sup_of_le_right (he_c m i hmi),
          ← sup_assoc, sup_comm _ (e m), inf_comm (M'.inf' hM' t) (t m), ← hmod]
        exact ih ((Finset.subset_insert m s).trans hsub)
    dsimp only [w']
    rw [← Finset.inf'_congr (Finset.insert_nonempty b _)
      (Finset.insert_erase (Finset.mem_erase.mpr ⟨hb0, Finset.mem_univ b⟩)) (fun _ _ ↦ rfl)]
    exact hind_sub _ Finset.Subset.rfl
  exact ⟨w', fun i ↦ ⟨hw'_inf i, hw'_sup i⟩⟩

private def boolComplHom (k : ℕ) : LatticeHom (Fin k → Bool) (Fin k → Bool)ᵒᵈ where
  toFun s := OrderDual.toDual fun j ↦ !(s j)
  map_sup' _ _ := OrderDual.ofDual.injective (funext fun _ ↦ by simp [Bool.not_or])
  map_inf' _ _ := OrderDual.ofDual.injective (funext fun _ ↦ by simp [Bool.not_and])

private lemma boolComplHom_injective (k : ℕ) : Function.Injective (boolComplHom k) :=
  fun _ _ h ↦ funext fun j ↦ by
    simpa [boolComplHom] using congrFun (congrArg OrderDual.ofDual h) j

private lemma exists_atomFrame_of_coatomFrame {L : Type*} [Lattice L] [IsModularLattice L]
    {k : ℕ} (f : LatticeHom (Fin (k + 2) → Bool) L) (x : L)
    (hx : ∀ i : Fin (k + 2), f (boolCoatom i) ⊓ x = f ⊥ ∧ f (boolCoatom i) ⊔ x = f ⊤) :
    ∃ w : L, ∀ i : Fin (k + 2), f (boolAtom i) ⊓ w = f ⊥ ∧ f (boolAtom i) ⊔ w = f ⊤ := by
  let g : LatticeHom (Fin (k + 2) → Bool) Lᵒᵈ := f.dual.comp (boolComplHom (k + 2))
  obtain ⟨w', hw'⟩ := exists_coatomFrame_of_atomFrame g (OrderDual.toDual x) fun i ↦ by
    have ha : g (boolAtom i) = OrderDual.toDual (f (boolCoatom i)) :=
      congrArg OrderDual.toDual (by change f (fun j ↦ !(boolAtom i j)) = _; rw [compl_boolAtom])
    rw [ha]; exact ⟨congrArg OrderDual.toDual (hx i).2, congrArg OrderDual.toDual (hx i).1⟩
  refine ⟨OrderDual.ofDual w', fun i ↦ ?_⟩
  have hc : g (boolCoatom i) = OrderDual.toDual (f (boolAtom i)) :=
    congrArg OrderDual.toDual (by change f (fun j ↦ !(boolCoatom i j)) = _; rw [compl_boolCoatom])
  obtain ⟨h1, h2⟩ := hw' i
  rw [hc] at h1 h2
  exact ⟨congrArg OrderDual.ofDual h2, congrArg OrderDual.ofDual h1⟩

private lemma not_isNDistributive_of_exists_frame {L : Type*} [Lattice L] {n : ℕ}
    (h : ∃ (f : LatticeHom (Fin (n + 1) → Bool) L) (w : L), Function.Injective f ∧
        ∀ i : Fin (n + 1), f (boolAtom i) ⊓ w = f ⊥ ∧ f (boolAtom i) ⊔ w = f ⊤) :
    ¬ IsNDistributive L n := by
  obtain ⟨f, w, hf, hw⟩ := h
  intro hnd
  cases n with
  | zero =>
    rw [isNDistributive_zero_iff] at hnd
    exact (fun heq ↦ Bool.false_ne_true (congrFun heq 0)) (hf (Subsingleton.elim (f ⊥) (f ⊤)))
  | succ k =>
    let _ : IsModularLattice L := hnd.isModularLattice
    obtain ⟨w', hw'⟩ := exists_coatomFrame_of_atomFrame f w hw
    have hk := ((isNDistributive_succ_iff L k).mp hnd).2 w' (fun i ↦ f (boolAtom i))
    have hmap : ∀ (s : Finset (Fin (k + 2))) (hs : s.Nonempty),
        s.sup' hs (fun i ↦ f (boolAtom i)) = f (s.sup' hs boolAtom) :=
      fun s hs ↦ (map_finset_sup' f hs (boolAtom (k := k + 2))).symm
    have h0 := Finset.le_sup' (fun j ↦ w' ⊓ ((Finset.univ.erase j).sup' (finEraseNonempty j)
      fun i ↦ f (boolAtom i))) (Finset.mem_univ (0 : Fin (k + 2)))
    rw [hmap _ Finset.univ_nonempty, univ_sup'_boolAtom, inf_of_le_left ((hw' 0).2 ▸ le_sup_right),
      le_antisymm (Finset.sup'_le _ _ fun j _ ↦ by
        rw [hmap _ (finEraseNonempty j), erase_sup'_boolAtom j, inf_comm, (hw' j).1])
        (by rwa [hmap _ (finEraseNonempty 0), erase_sup'_boolAtom 0, inf_comm, (hw' 0).1] at h0)]
      at hk
    exact (fun heq ↦ by have := congrFun heq 0; simp at this) (hf <|
      ((hw' 0).2.symm.trans (by rw [hk])).trans (sup_of_le_left (OrderHomClass.mono f bot_le)))

private lemma exists_boolOneHom_of_nontrivial {L : Type*} [Lattice L] (h : Nontrivial L) :
    ∃ f : LatticeHom (Fin 1 → Bool) L, Function.Injective f ∧ f ⊥ < f ⊤ := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne L
  let u := a ⊓ b
  let v := a ⊔ b
  have huv : u < v := lt_of_le_of_ne inf_le_sup fun heq ↦ hab (le_antisymm
    (le_sup_left.trans (heq.symm.trans_le inf_le_right))
    (le_sup_right.trans (heq.symm.trans_le inf_le_left)))
  let f : LatticeHom (Fin 1 → Bool) L :=
    { toFun := fun s ↦ if s 0 then v else u
      map_sup' := fun s t ↦ by cases hs : s 0 <;> cases ht : t 0 <;>
        simp [Pi.sup_apply, hs, ht, sup_of_le_left huv.le, sup_of_le_right huv.le]
      map_inf' := fun s t ↦ by cases hs : s 0 <;> cases ht : t 0 <;>
        simp [Pi.inf_apply, hs, ht, inf_of_le_left huv.le, inf_of_le_right huv.le] }
  refine ⟨f, fun s t hst ↦ funext fun i ↦ ?_, by simpa [f] using huv⟩
  fin_cases i
  cases hs : s 0 <;> cases ht : t 0
  exacts [hs.trans ht.symm, absurd (by simpa [f, hs, ht] using hst) huv.ne,
    absurd (by simpa [f, hs, ht] using hst) huv.ne', hs.trans ht.symm]

private lemma sup'_erase_split {L : Type*} [Lattice L] {k : ℕ} {d : L}
    {g : Fin (k + 2) → L} (hd : ∀ j, d ≤ g j) {m i : Fin (k + 2)} (hmi : m ≠ i) :
    (Finset.univ.erase m).sup' (finEraseNonempty m) g =
      g i ⊔ boolSetJoin d g ((Finset.univ.erase m).erase i) := by
  have hmem : i ∈ Finset.univ.erase m := Finset.mem_erase.mpr ⟨hmi.symm, Finset.mem_univ i⟩
  rw [← boolSetJoin_nonempty (u := d) (finEraseNonempty m)]
  conv_lhs => rw [show Finset.univ.erase m = {i} ∪ ((Finset.univ.erase m).erase i) by
    ext j; by_cases hji : j = i <;> simp [hji, hmem]]
  rw [boolSetJoin_union hd, boolSetJoin_nonempty (Finset.singleton_nonempty i),
    Finset.sup'_singleton]

private lemma exists_normalized_ndist_failure {L : Type*} [Lattice L] [IsModularLattice L]
    {k : ℕ} (x : L) (y : Fin (k + 2) → L)
    (hneq : x ⊓ Finset.univ.sup' Finset.univ_nonempty y ≠
      Finset.univ.sup' Finset.univ_nonempty fun j ↦
        x ⊓ ((Finset.univ.erase j).sup' (finEraseNonempty j) y)) :
    ∃ (d x₂ : L) (y₂ : Fin (k + 2) → L),
      d < x₂ ∧
      (∀ i, d ≤ y₂ i) ∧
      (∀ j, x₂ ⊓ ((Finset.univ.erase j).sup' (finEraseNonempty j) y₂) = d) ∧
      (∀ i, y₂ i ⊓ ((Finset.univ.erase i).sup' (finEraseNonempty i) y₂) = d) ∧
      x₂ ≤ Finset.univ.sup' Finset.univ_nonempty y₂ := by
  let B : Fin (k + 2) → L := fun j ↦ (Finset.univ.erase j).sup' (finEraseNonempty j) y
  let d₀ : L := Finset.univ.sup' Finset.univ_nonempty fun j ↦ x ⊓ B j
  let x₁ : L := x ⊓ Finset.univ.sup' Finset.univ_nonempty y
  have hd₀_lt : d₀ < x₁ := lt_of_le_of_ne (inf_sup'_ge x y) hneq.symm
  have hx₁_inf_B : ∀ j, x₁ ⊓ (d₀ ⊔ B j) = d₀ := fun j ↦ le_antisymm (by
    have h1 := (inf_le_inf_right (d₀ ⊔ B j) (inf_le_left : x₁ ≤ x)).trans (inf_comm _ _).le
    rw [sup_inf_assoc_of_le (B j) (Finset.sup'_le _ _ fun _ _ ↦ inf_le_left)] at h1
    exact h1.trans (sup_le le_rfl (inf_comm x (B j) ▸
      Finset.le_sup' (fun m ↦ x ⊓ B m) (Finset.mem_univ j)))) (le_inf hd₀_lt.le le_sup_left)
  let y' : Fin (k + 2) → L := fun i ↦ d₀ ⊔ y i
  have hy'_erase : ∀ j, (Finset.univ.erase j).sup' (finEraseNonempty j) y' = d₀ ⊔ B j :=
    fun j ↦ le_antisymm (Finset.sup'_le _ _ fun _ hi ↦
      sup_le le_sup_left ((Finset.le_sup' y hi).trans le_sup_right)) (sup_le (le_sup_left.trans
      (Finset.le_sup' y' (finEraseNonempty j).choose_spec))
      (Finset.sup'_le _ _ fun _ hi ↦ le_sup_right.trans (Finset.le_sup' y' hi)))
  let u : Fin (k + 2) → L := fun i ↦ y' i ⊓ ((Finset.univ.erase i).sup' (finEraseNonempty i) y')
  let d : L := Finset.univ.sup' Finset.univ_nonempty u
  let x₂ : L := x₁ ⊔ d
  let y₂ : Fin (k + 2) → L := fun i ↦ y' i ⊔ d
  have hd_y' : ∀ j, d ≤ (Finset.univ.erase j).sup' (finEraseNonempty j) y' := fun j ↦
    Finset.sup'_le _ _ fun i _ ↦ if hij : i = j then hij ▸ inf_le_right else
      inf_le_left.trans (Finset.le_sup' y' (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩))
  have hd₀_d : d₀ ≤ d := (le_inf le_sup_left (le_sup_left.trans (Finset.le_sup' y'
    (finEraseNonempty (0 : Fin (k + 2))).choose_spec))).trans
    (Finset.le_sup' u (Finset.mem_univ 0))
  have hy₂_erase : ∀ j, (Finset.univ.erase j).sup' (finEraseNonempty j) y₂ =
      (Finset.univ.erase j).sup' (finEraseNonempty j) y' := fun j ↦
    le_antisymm (Finset.sup'_le _ _ fun _ hi ↦ sup_le (Finset.le_sup' y' hi) (hd_y' j))
      (Finset.sup'_le _ _ fun _ hi ↦ le_sup_left.trans (Finset.le_sup' y₂ hi))
  have hx₂_inf : ∀ j, x₂ ⊓ ((Finset.univ.erase j).sup' (finEraseNonempty j) y₂) = d := fun j ↦ by
    have hmod := sup_inf_assoc_of_le x₁ (hd_y' j)
    rw [hy₂_erase j]
    rw [sup_comm d x₁] at hmod
    rw [hmod, hy'_erase j, hx₁_inf_B j, sup_of_le_left hd₀_d]
  have hd_lt_x₂ : d < x₂ := lt_of_le_of_ne le_sup_right fun heq ↦ hd₀_lt.ne' <|
    (inf_eq_left.mpr (hy'_erase 0 ▸ le_sup_left.trans
      (heq.symm.le.trans (hd_y' 0)))).symm.trans (hx₁_inf_B 0)
  have hy₂_indep : ∀ i, y₂ i ⊓ ((Finset.univ.erase i).sup' (finEraseNonempty i) y₂) = d :=
    fun i ↦ by
      have hmod := sup_inf_assoc_of_le (y' i) (hd_y' i)
      rw [hy₂_erase i]
      rw [sup_comm d (y' i)] at hmod
      exact hmod.trans (sup_of_le_left (Finset.le_sup' u (Finset.mem_univ i)))
  have hx₂_le_sup : x₂ ≤ Finset.univ.sup' Finset.univ_nonempty y₂ := sup_le
    (inf_le_right.trans (Finset.sup'_le _ _ fun i _ ↦
      (le_sup_right.trans le_sup_left).trans (Finset.le_sup' y₂ (Finset.mem_univ i))))
    ((hd_y' 0).trans (Finset.sup'_le _ _ fun _ _ ↦ le_sup_left.trans
      (Finset.le_sup' y₂ (Finset.mem_univ _))))
  exact ⟨d, x₂, y₂, hd_lt_x₂, fun _ ↦ le_sup_right, hx₂_inf, hy₂_indep, hx₂_le_sup⟩

private lemma exists_shrunk_frame_generators {L : Type*} [Lattice L] [IsModularLattice L]
    {k : ℕ} {d x₂ : L} {y₂ : Fin (k + 2) → L} (hd_le_x₂ : d ≤ x₂) (hd_le_y₂ : ∀ i, d ≤ y₂ i)
    (hx₂_le_sup : x₂ ≤ Finset.univ.sup' Finset.univ_nonempty y₂) (r : ℕ) :
    ∃ a : Fin (k + 2) → L,
      (∀ i, d ≤ a i ∧ a i ≤ y₂ i) ∧
      x₂ ≤ Finset.univ.sup' Finset.univ_nonempty a ∧
      (∀ m : Fin (k + 2), m.val < r →
        a m ≤ x₂ ⊔ ((Finset.univ.erase m).sup' (finEraseNonempty m) a)) := by
  induction r with
  | zero => exact ⟨y₂, fun i ↦ ⟨hd_le_y₂ i, le_rfl⟩, hx₂_le_sup, fun _ hm ↦ by omega⟩
  | succ r ih =>
    obtain ⟨a, ha_bnd, hx₂_a, ha_shrunk⟩ := ih
    by_cases hr : r < k + 2
    · let i : Fin (k + 2) := ⟨r, hr⟩
      let Si := (Finset.univ.erase i).sup' (finEraseNonempty i) a
      let a' : Fin (k + 2) → L := fun j ↦ if j = i then a i ⊓ (x₂ ⊔ Si) else a j
      have h_erase_i : (Finset.univ.erase i).sup' (finEraseNonempty i) a' = Si :=
        Finset.sup'_congr (finEraseNonempty i) rfl fun j hj ↦ by
          simp [a', (Finset.mem_erase.mp hj).1]
      have ha'i_eq : a' i = a i ⊓ (x₂ ⊔ Si) := ite_eq_left rfl
      have ha'_bnd : ∀ j, d ≤ a' j ∧ a' j ≤ y₂ j := fun j ↦ by
        dsimp only [a']; split_ifs with hji
        · subst hji
          exact ⟨le_inf (ha_bnd i).1 (le_sup_of_le_left hd_le_x₂),
            inf_le_left.trans (ha_bnd i).2⟩
        · exact ha_bnd j
      refine ⟨a', ha'_bnd, ?_, fun m hm ↦ ?_⟩
      · have hsup_a' : Finset.univ.sup' Finset.univ_nonempty a' = a' i ⊔ Si := le_antisymm
          (Finset.sup'_le _ _ fun j _ ↦ if hji : j = i then hji ▸ le_sup_left else
            (Finset.le_sup' a' (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)).trans
              (h_erase_i ▸ le_sup_right)) (sup_le (Finset.le_sup' a' (Finset.mem_univ i))
            (h_erase_i ▸ Finset.sup'_le _ _ fun _ hj ↦
              Finset.le_sup' a' (Finset.mem_erase.mp hj).2))
        have hmod := inf_sup_assoc_of_le (a i) (le_sup_right : Si ≤ x₂ ⊔ Si)
        rw [inf_comm (x₂ ⊔ Si) (a i)] at hmod
        rw [hsup_a', ha'i_eq, hmod]
        exact le_inf le_sup_left (hx₂_a.trans (Finset.sup'_le _ _ fun j _ ↦
          if hji : j = i then hji ▸ le_sup_left else (Finset.le_sup' a (Finset.mem_erase.mpr
            ⟨hji, Finset.mem_univ j⟩)).trans le_sup_right))
      · by_cases hmi : m = i
        · subst hmi; rw [h_erase_i]; exact ha'i_eq.le.trans inf_le_right
        · have hm_lt : m.val < r := by
            have hne : m.val ≠ r := fun h ↦ hmi (Fin.ext h); omega
          let T := (Finset.univ.erase m).erase i
          let Tm : L := boolSetJoin d a T
          have hTm_eq : boolSetJoin d a' T = Tm := by
            dsimp only [Tm, boolSetJoin]; split_ifs with hT
            exacts [Finset.sup'_congr hT rfl fun j hj ↦
              ite_eq_right (Finset.mem_erase.mp hj).1, rfl]
          have hSm_eq := sup'_erase_split (fun j ↦ (ha_bnd j).1) hmi
          have hSm'_eq : (Finset.univ.erase m).sup' (finEraseNonempty m) a' = a' i ⊔ Tm :=
            hTm_eq ▸ sup'_erase_split (fun j ↦ (ha'_bnd j).1) hmi
          have hSi_eq : Si = a m ⊔ Tm := by
            dsimp only [Si]
            rw [sup'_erase_split (fun j ↦ (ha_bnd j).1) (Ne.symm hmi), Finset.erase_right_comm]
          have hle_t : x₂ ⊔ Tm ≤ x₂ ⊔ Si := sup_le_sup_left ((boolSetJoin_mono
            (fun j ↦ (ha_bnd j).1) fun _ hj ↦ Finset.mem_erase.mpr
              ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ _⟩).trans_eq
            (boolSetJoin_nonempty (finEraseNonempty i))) x₂
          have hmod := sup_inf_assoc_of_le (a i) hle_t
          rw [show a' m = a m from ite_eq_right hmi, hSm'_eq,
            show x₂ ⊔ (a' i ⊔ Tm) = (x₂ ⊔ Tm) ⊔ a' i by ac_rfl, ha'i_eq, ← hmod]
          refine le_inf ?_ (hSi_eq ▸ le_sup_left.trans le_sup_right)
          rw [show (x₂ ⊔ Tm) ⊔ a i = x₂ ⊔ (a i ⊔ Tm) by ac_rfl, ← hSm_eq]
          exact ha_shrunk m hm_lt
    · exact ⟨a, ha_bnd, hx₂_a, fun m _ ↦ ha_shrunk m (lt_of_lt_of_le m.isLt (not_lt.mp hr))⟩

private lemma exists_frame_of_not_isNDistributive {L : Type*} [Lattice L] [IsModularLattice L]
    {n : ℕ} (h : ¬ IsNDistributive L n) :
    ∃ (f : LatticeHom (Fin (n + 1) → Bool) L) (w : L), Function.Injective f ∧
        ∀ i : Fin (n + 1), f (boolAtom i) ⊓ w = f ⊥ ∧ f (boolAtom i) ⊔ w = f ⊤ := by
  cases n with
  | zero =>
    rw [isNDistributive_zero_iff, not_subsingleton_iff_nontrivial] at h
    obtain ⟨f, hf, huv⟩ := exists_boolOneHom_of_nontrivial h
    refine ⟨f, f ⊥, hf, fun i ↦ ?_⟩
    obtain rfl : i = 0 := Fin.ext (by omega)
    rw [show boolAtom (0 : Fin 1) = ⊤ from
      funext fun j ↦ by obtain rfl : j = 0 := Fin.ext (by omega); rfl]
    exact ⟨inf_of_le_right huv.le, sup_of_le_left huv.le⟩
  | succ k =>
    -- Step 1: Extract a normalized counterexample `(d, x₂, y₂)` and shrink generators to `a`.
    rw [isNDistributive_succ_iff] at h
    push Not at h
    obtain ⟨x, y, hneq⟩ := h inferInstance
    obtain ⟨d, x₂, y₂, hd_lt_x₂, hd_le_y₂, hx₂_inf, hy₂_indep, hx₂_le_sup⟩ :=
      exists_normalized_ndist_failure x y hneq
    obtain ⟨a, ha_bnd, hx₂_a, ha_shrunk⟩ :=
      exists_shrunk_frame_generators hd_lt_x₂.le hd_le_y₂ hx₂_le_sup (k + 2)
    -- Step 2: Verify erase-independence and strictness `d < a i` for Birkhoff's construction.
    have ha_indep : ∀ j, a j ⊓ ((Finset.univ.erase j).sup' (finEraseNonempty j) a) = d := fun j ↦
      le_antisymm ((inf_le_inf (ha_bnd j).2 (Finset.sup'_le _ _ fun i hi ↦
        (ha_bnd i).2.trans (Finset.le_sup' y₂ hi))).trans (hy₂_indep j).le) (le_inf (ha_bnd j).1
        ((ha_bnd _).1.trans (Finset.le_sup' a (finEraseNonempty j).choose_spec)))
    have hd_lt_a : ∀ i, d < a i := fun i ↦ lt_of_le_of_ne (ha_bnd i).1 fun heq ↦ hd_lt_x₂.ne <| by
      have hsup_eq : Finset.univ.sup' Finset.univ_nonempty a =
          (Finset.univ.erase i).sup' (finEraseNonempty i) a :=
        le_antisymm (Finset.sup'_le _ _ fun j _ ↦ if hji : j = i then hji ▸ heq.symm.le.trans
          ((ha_bnd _).1.trans (Finset.le_sup' a (finEraseNonempty i).choose_spec)) else
          Finset.le_sup' a (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩))
          (Finset.sup'_le _ _ fun j _ ↦ Finset.le_sup' a (Finset.mem_univ j))
      exact ((inf_eq_left.mpr (hx₂_a.trans (hsup_eq.le.trans (Finset.sup'_le _ _ fun j hj ↦
        (ha_bnd j).2.trans (Finset.le_sup' y₂ hj))))).symm.trans (hx₂_inf i)).symm
    -- Step 3: Build the injective Boolean cube `f`, verify the coatom frame `x₂`, and dualize.
    let f := latticeHomBoolOfEraseIndependent d a (fun i ↦ (ha_bnd i).1) ha_indep
    have hmap_atom : ∀ (s : Finset (Fin (k + 2))) (hs : s.Nonempty),
        f (s.sup' hs boolAtom) = s.sup' hs a := fun s hs ↦
      (map_finset_sup' f hs (boolAtom (k := k + 2))).trans (Finset.sup'_congr hs rfl fun i _ ↦
        latticeHomBoolOfIndependent_boolAtom d a _ _ i)
    obtain ⟨w, hw⟩ := exists_atomFrame_of_coatomFrame f x₂ fun j ↦ by
      rw [← erase_sup'_boolAtom j, ← univ_sup'_boolAtom, hmap_atom _ (finEraseNonempty j),
        hmap_atom _ Finset.univ_nonempty]
      refine ⟨?_, le_antisymm (sup_le (Finset.sup'_le _ _ fun i _ ↦
        Finset.le_sup' a (Finset.mem_univ i)) hx₂_a) (Finset.sup'_le _ _ fun i _ ↦
        if hij : i = j then hij ▸ (ha_shrunk i i.isLt).trans (sup_comm x₂ _ ▸ le_rfl) else
          (Finset.le_sup' a (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)).trans le_sup_left)⟩
      rw [show f ⊥ = d from latticeHomBoolOfIndependent_bot d a _ _, inf_comm]
      exact le_antisymm ((inf_le_inf_left x₂ (Finset.sup'_le _ _ fun i hi ↦
        (ha_bnd i).2.trans (Finset.le_sup' y₂ hi))).trans (hx₂_inf j).le) (le_inf hd_lt_x₂.le
        ((ha_bnd _).1.trans (Finset.le_sup' a (finEraseNonempty j).choose_spec)))
    exact ⟨f, w, latticeHomBoolOfEraseIndependent_injective d a (fun i ↦ (ha_bnd i).1)
      ha_indep hd_lt_a, hw⟩

/-- **Huhn's Theorem**: a modular lattice `L` is $n$-distributive if and only if there is no
injective lattice homomorphism `f : LatticeHom (Fin (n + 1) → Bool) L` together with `w : L`
satisfying `f (boolAtom i) ⊓ w = f ⊥` and `f (boolAtom i) ⊔ w = f ⊤` for every
`i : Fin (n + 1)`. -/
theorem isNDistributive_iff_not_exists_frame {L : Type*} [Lattice L] [IsModularLattice L]
    (n : ℕ) :
    IsNDistributive L n ↔
      ¬ ∃ (f : LatticeHom (Fin (n + 1) → Bool) L) (w : L),
        Function.Injective f ∧
          ∀ i : Fin (n + 1), f (boolAtom i) ⊓ w = f ⊥ ∧ f (boolAtom i) ⊔ w = f ⊤ :=
  ⟨fun hnd hex ↦ not_isNDistributive_of_exists_frame hex hnd,
    fun hno ↦ by_contra fun hnot ↦ hno (exists_frame_of_not_isNDistributive hnot)⟩

/-- Sublattice variant of Huhn's theorem: a modular lattice `L` is $n$-distributive if and only
if there is no sublattice `U : Sublattice L` order-isomorphic to `Fin (n + 1) → Bool` via `e`
together with `w : L` satisfying `(e.symm (boolAtom i) : L) ⊓ w = (e.symm ⊥ : L)` and
`(e.symm (boolAtom i) : L) ⊔ w = (e.symm ⊤ : L)` for all `i : Fin (n + 1)`. -/
theorem isNDistributive_iff_not_exists_sublattice_frame {L : Type*} [Lattice L]
    [IsModularLattice L] (n : ℕ) :
    IsNDistributive L n ↔
      ¬ ∃ (U : Sublattice L) (e : U ≃o (Fin (n + 1) → Bool)) (w : L),
        ∀ i : Fin (n + 1),
          (e.symm (boolAtom i) : L) ⊓ w = (e.symm ⊥ : L) ∧
            (e.symm (boolAtom i) : L) ⊔ w = (e.symm ⊤ : L) := by
  rw [isNDistributive_iff_not_exists_frame]; refine not_congr ⟨?_, ?_⟩
  · rintro ⟨f, w, hf, hw⟩
    let U : Sublattice L := (⊤ : Sublattice (Fin (n + 1) → Bool)).map f
    let g : (Fin (n + 1) → Bool) → U :=
      fun s ↦ ⟨f s, Sublattice.mem_map.mpr ⟨s, Sublattice.mem_top s, rfl⟩⟩
    have hg : Function.Bijective g :=
      ⟨fun _ _ hxy ↦ hf (Subtype.ext_iff.mp hxy), fun ⟨_, s, _, hs⟩ ↦ ⟨s, Subtype.ext hs⟩⟩
    let e : U ≃o (Fin (n + 1) → Bool) := OrderIso.symm ⟨Equiv.ofBijective g hg, fun {x y} ↦ by
      simp only [Equiv.ofBijective_apply]; change f x ≤ f y ↔ x ≤ y
      rw [← sup_eq_right, ← map_sup, hf.eq_iff, sup_eq_right]⟩
    exact ⟨U, e, w, fun i ↦ by simpa [e, g] using hw i⟩
  · rintro ⟨U, e, w, hw⟩
    let f : LatticeHom (Fin (n + 1) → Bool) L :=
      U.subtype.comp (LatticeHom.mk ⟨e.symm, e.symm.map_sup⟩ e.symm.map_inf)
    exact ⟨f, w, U.subtype_injective.comp e.symm.injective,
      fun i ↦ by simpa [f, Sublattice.subtype_apply] using hw i⟩

private lemma exists_dual_frame {L : Type*} [Lattice L] [IsModularLattice L] {k : ℕ}
    (h : ∃ (f : LatticeHom (Fin (k + 2) → Bool) L) (w : L), Function.Injective f ∧
      ∀ i : Fin (k + 2), f (boolAtom i) ⊓ w = f ⊥ ∧ f (boolAtom i) ⊔ w = f ⊤) :
    ∃ (f : LatticeHom (Fin (k + 2) → Bool) Lᵒᵈ) (w : Lᵒᵈ), Function.Injective f ∧
      ∀ i : Fin (k + 2), f (boolAtom i) ⊓ w = f ⊥ ∧ f (boolAtom i) ⊔ w = f ⊤ := by
  obtain ⟨f, w, hf, hw⟩ := h; obtain ⟨w', hw'⟩ := exists_coatomFrame_of_atomFrame f w hw
  let g : LatticeHom (Fin (k + 2) → Bool) Lᵒᵈ := f.dual.comp (boolComplHom (k + 2))
  refine ⟨g, OrderDual.toDual w', (OrderDual.toDual.injective.comp
    (hf.comp OrderDual.ofDual.injective)).comp (boolComplHom_injective (k + 2)), fun i ↦ ?_⟩
  have ha : g (boolAtom i) = OrderDual.toDual (f (boolCoatom i)) :=
    congrArg OrderDual.toDual (by change f (fun j ↦ !(boolAtom i j)) = _; rw [compl_boolAtom])
  change g (boolAtom i) ⊓ OrderDual.toDual w' = g ⊥ ∧ g (boolAtom i) ⊔ OrderDual.toDual w' = g ⊤
  rw [ha]; exact ⟨congrArg OrderDual.toDual (hw' i).2, congrArg OrderDual.toDual (hw' i).1⟩

/-- **Self-duality of $n$-distributivity**: a lattice `L` is $n$-distributive if and only if its
order dual `Lᵒᵈ` is $n$-distributive. -/
theorem isNDistributive_orderDual_iff (L : Type*) [Lattice L] (n : ℕ) :
    IsNDistributive Lᵒᵈ n ↔ IsNDistributive L n := by
  cases n with
  | zero =>
    simp only [isNDistributive_zero_iff]
    exact ⟨fun _ ↦ OrderDual.toDual.injective.subsingleton,
      fun _ ↦ OrderDual.ofDual.injective.subsingleton⟩
  | succ k =>
    by_cases hmod : IsModularLattice L
    · let _ : IsModularLattice L := hmod
      rw [isNDistributive_iff_not_exists_frame, isNDistributive_iff_not_exists_frame]
      exact not_congr ⟨exists_dual_frame (L := Lᵒᵈ), exists_dual_frame (L := L)⟩
    · have hmod' : ¬ IsModularLattice Lᵒᵈ := fun _ ↦ hmod (inferInstanceAs (IsModularLattice Lᵒᵈᵒᵈ))
      exact iff_of_false (fun h ↦ hmod' h.isModularLattice) (fun h ↦ hmod h.isModularLattice)

end Order

/-! ### 4. Breadth Equivalence via Boolean-Cube Order Embeddings -/

namespace FirstOrder.Lattice

/-- For `1 ≤ n`, a lattice `L` has breadth at most `n` (`HasBreadthLe L n`) if and only if
there is no order embedding `(Fin (n + 1) → Bool) ↪o L`. -/
theorem hasBreadthLe_iff_isEmpty_orderEmbedding {L : Type*} [_root_.Lattice L] {n : ℕ}
    (hn : 1 ≤ n) :
    HasBreadthLe L n ↔ IsEmpty ((Fin (n + 1) → Bool) ↪o L) := by
  classical
  cases n with
  | zero => omega
  | succ m =>
    rw [hasBreadthLe_iff_tupleRedundancy L hn]
    refine ⟨fun h ↦ ⟨fun φ ↦ ?_⟩, fun hempty f ↦ ?_⟩
    · obtain ⟨i, hi⟩ := h fun j ↦ φ (Order.boolAtom j)
      have hne := Order.finEraseNonempty (k := m) i
      have hle : Order.boolAtom i ≤ Order.boolCoatom i := (Order.erase_sup'_boolAtom i) ▸
        φ.le_iff_le.mp (hi.trans (Finset.sup'_le hne _ fun j hj ↦
          φ.monotone (Finset.le_sup' Order.boolAtom hj)))
      exact absurd (by simpa using hle i : true ≤ false) (by decide)
    · by_contra hnot; simp only [not_exists] at hnot
      let S : (Fin (m + 2) → Bool) → Finset (Fin (m + 2)) :=
        fun s ↦ Finset.univ.filter fun i ↦ s i = true
      let φFun : (Fin (m + 2) → Bool) → L := fun s ↦
        if hs : (S s).Nonempty then (S s).sup' hs f else Finset.univ.inf' Finset.univ_nonempty f
      have hle_iff : ∀ s t : Fin (m + 2) → Bool, φFun s ≤ φFun t ↔ s ≤ t := fun s t ↦ by
        refine ⟨fun hst ↦ ?_, fun hst ↦ ?_⟩
        · by_contra hns
          obtain ⟨i, hsi, hti⟩ : ∃ i, s i = true ∧ t i = false := by
            by_contra! hall; exact hns fun i ↦ by cases hs : s i <;> simp [hs, hall i]
          have hi_mem : i ∈ S s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsi⟩
          have hfi : f i ≤ φFun s := by
            dsimp only [φFun]; split_ifs with hs
            exacts [Finset.le_sup' f hi_mem, absurd ⟨i, hi_mem⟩ hs]
          have hne_i := Order.finEraseNonempty (k := m) i
          have hft : φFun t ≤ (Finset.univ.erase i).sup' hne_i f := by
            dsimp only [φFun]; split_ifs with ht
            · exact Finset.sup'_le ht _ fun j hj ↦ Finset.le_sup' f (Finset.mem_erase.mpr
                ⟨fun hEq ↦ by subst hEq; simp [S, hti] at hj, Finset.mem_univ j⟩)
            · exact (Finset.inf'_le f (Finset.mem_univ hne_i.choose)).trans
                (Finset.le_sup' f hne_i.choose_spec)
          exact hnot i (hfi.trans (hst.trans hft))
        · have hsub : S s ⊆ S t := fun i hi ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ i, le_antisymm (Bool.le_true _) ((Finset.mem_filter.mp hi).2 ▸ hst i)⟩
          dsimp only [φFun]; split_ifs with hs ht1 ht2
          exacts [Finset.sup'_le hs _ fun i hi ↦ Finset.le_sup' f (hsub hi),
            absurd (hs.mono hsub) ht1,
            (Finset.inf'_le f (Finset.mem_univ ht2.choose)).trans
              (Finset.le_sup' f ht2.choose_spec), le_rfl]
      exact hempty.false
        { toFun := φFun
          inj' := fun s t h ↦ le_antisymm ((hle_iff s t).mp h.le) ((hle_iff t s).mp h.ge)
          map_rel_iff' := fun {s t} ↦ hle_iff s t }

/-- For `1 ≤ n`, a lattice `L` has breadth at most `n` (`HasBreadthLe L n`) if and only if
no order embedding `(Fin (n + 1) → Bool) ↪o L` exists. -/
theorem hasBreadthLe_iff_not_exists_orderEmbedding {L : Type*} [_root_.Lattice L] {n : ℕ}
    (hn : 1 ≤ n) :
    HasBreadthLe L n ↔ ¬ Nonempty ((Fin (n + 1) → Bool) ↪o L) := by
  rw [hasBreadthLe_iff_isEmpty_orderEmbedding hn, not_nonempty_iff]

end FirstOrder.Lattice

namespace Order

/-- There is no order embedding `(Fin 1 → Bool) ↪o L` if and only if `L` is a subsingleton. -/
theorem isEmpty_orderEmbedding_bool_one_iff {L : Type*} [Lattice L] :
    IsEmpty ((Fin 1 → Bool) ↪o L) ↔ Subsingleton L := by
  refine ⟨fun hempty ↦ ?_, fun _ ↦
    ⟨fun φ ↦ Bool.false_ne_true (congrFun (φ.injective (Subsingleton.elim (φ ⊥) (φ ⊤))) 0)⟩⟩
  rw [← not_nontrivial_iff_subsingleton]; intro hnot
  obtain ⟨f, hf, _⟩ := exists_boolOneHom_of_nontrivial hnot
  exact hempty.false
    { toFun := f, inj' := hf
      map_rel_iff' := fun {s t} ↦ by
        change f s ≤ f t ↔ s ≤ t; rw [← sup_eq_right, ← map_sup, hf.eq_iff, sup_eq_right] }

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

/-- The height-two modular lattice `ModularM I` has Krull dimension at most `2`. -/
theorem krullDim_modularM_le_two (I : Type*) : Order.krullDim (ModularM I) ≤ 2 := by
  rw [Order.krullDim]
  refine iSup_le fun p ↦ WithBot.coe_le_coe.mpr ?_
  norm_cast
  by_contra! hgt
  have hp0 := p.step ⟨0, by omega⟩
  have hp1 := p.step ⟨1, by omega⟩
  have hp2 := p.step ⟨2, by omega⟩
  have hle : ∀ x : ModularM I, ModularM.bot ≤ x ∧ x ≤ ModularM.top :=
    fun x ↦ by simp [ModularM.le_def]
  rcases h1 : p ⟨1, by omega⟩ with _ | x₁ | _ <;> rcases h2 : p ⟨2, by omega⟩ with _ | x₂ | _
  all_goals try first | exact hp0.not_ge (h1 ▸ (hle _).1) |
    exact hp1.not_ge (h2 ▸ (hle _).1) | exact hp2.not_ge (h2 ▸ (hle _).2) |
    exact hp1.not_ge (h1 ▸ (hle _).2)
  have h12 : ModularM.atom x₁ ≤ ModularM.atom x₂ := h1 ▸ h2 ▸ hp1.le
  simp only [ModularM.le_def, reduceCtorEq, false_or] at h12
  exact hp1.ne (h1.trans (h12.trans h2.symm))

/-- The five-element diamond `ModularM (Fin 3)` is $2$-distributive but not $1$-distributive. -/
theorem modularM_fin_three_isNDistributive_two :
    IsNDistributive (ModularM (Fin 3)) 2 ∧ ¬ IsNDistributive (ModularM (Fin 3)) 1 :=
  ⟨isNDistributive_of_krullDim_le (krullDim_modularM_le_two (Fin 3)),
    fun h ↦ ModularM.not_isDistribLattice_fin_three ((isNDistributive_one_iff _).mp h)⟩

/-- `Bool` is $1$-distributive but not $0$-distributive. -/
theorem bool_isNDistributive_one_and_not_zero :
    IsNDistributive Bool 1 ∧ ¬ IsNDistributive Bool 0 :=
  ⟨(isNDistributive_one_iff Bool).mpr inferInstance,
    fun h ↦ Bool.false_ne_true (@Subsingleton.elim _ ((isNDistributive_zero_iff _).mp h) _ _)⟩

end Order
