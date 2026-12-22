module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Order.Setoid.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Enumeration of Equivalence, Reflexive, and Reflexive Symmetric Relations

This module establishes enumerative identities counting equivalence relations (`Setoid`),
reflexive binary relations (`Std.Refl`), and reflexive symmetric binary relations (`Std.Refl` and
`Std.Symm`) on finite types in terms of Bell numbers (`Nat.bell`) and powers of $2$, together with
refinements below a fixed equivalence relation and resulting exponential upper bounds on Bell
numbers. All proofs rely only on standard Lean axioms, and all cardinality statements are
formulated via `Nat.card` to avoid introducing orphan `Fintype` or `Finite` instances on `Setoid`.

## Main declarations

- `Setoid.natCard_eq_bell`, `Setoid.card_eq_bell`: the number of equivalence relations on a finite
  type $\alpha$ equals $\mathrm{Bell}(|\alpha|)$.
- `Setoid.natCard_le_eq_prod_bell`, `Setoid.card_le_eq_prod_bell`: the number of equivalence
  relations refining a fixed equivalence relation $r$ on $\alpha$ equals the product of
  $\mathrm{Bell}(|C|)$ over the equivalence classes $C$ of $r$.
- `Setoid.natCard_reflexive_eq`, `Setoid.card_reflexive_eq`: the number of reflexive relations on
  a finite type $\alpha$ equals $2^{|\alpha|^2 - |\alpha|}$.
- `Setoid.natCard_reflexive_le_eq_prod`, `Setoid.card_reflexive_le_eq_prod`: the number of
  reflexive relations contained in a fixed equivalence relation $s$ equals the product of
  $2^{|C|^2 - |C|}$ over the equivalence classes $C$ of $s$.
- `Setoid.natCard_reflexive_symmetric_eq`, `Setoid.card_reflexive_symmetric_eq`: the number of
  reflexive symmetric relations on a finite type $\alpha$ equals $2^{(|\alpha|^2 - |\alpha|)/2}$.
- `Nat.bell_le_two_pow_half`, `Nat.bell_lt_two_pow_sub`, `Nat.bell_add_le_mul_two_pow`: upper
  bounds on Bell numbers obtained from embeddings into reflexive symmetric relations and split
  equivalence-relation decompositions.
- `Setoid.card_fin_three`, `Setoid.card_reflexive_fin_three`,
  `Setoid.card_reflexive_symmetric_fin_three`: concrete evaluations on `Fin 3`.

## References

* Callum Barber, Nik Ruškuc, *Comparing Numbers of Diagonal Subsemigroups and Congruences for
  Semigroups*, arXiv:2602.17286 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Setoid

/-! ### Private bijections and finiteness helpers -/

private theorem finite_setoid {α : Type*} [Finite α] : Finite (Setoid α) :=
  Finite.of_injective (fun r : Setoid α ↦ (r : α → α → Prop)) (fun _ _ h ↦ Setoid.ext (by
    intro x y
    exact eq_iff_iff.mp (congr_fun (congr_fun h x) y)))

private def equivCongr {α β : Type*} (e : α ≃ β) : Setoid α ≃ Setoid β where
  toFun r := r.comap e.symm
  invFun s := s.comap e
  left_inv r := by
    ext x y
    simp [Setoid.comap_rel]
  right_inv s := by
    ext x y
    simp [Setoid.comap_rel]

private def optionSetoid {α : Type*} (t : Setoid α) : Setoid (Option α) where
  r a b :=
    match a, b with
    | none, none => True
    | some x, some y => t x y
    | _, _ => False
  iseqv :=
    { refl := fun a ↦ by
        cases a with
        | none => trivial
        | some x => exact t.refl x
      symm := fun {a b} h ↦ by
        cases a <;> cases b <;> first | exact h | exact t.symm h
      trans := fun {a b c} h₁ h₂ ↦ by
        cases a <;> cases b <;> cases c <;>
          first | exact h₁ | exact h₂ | exact False.elim h₁ | exact t.trans h₁ h₂ }

private def collapseLast {n : ℕ} (s : Finset (Fin n)) (x : Fin (n + 1)) :
    Option {i : Fin n // i ∉ s} :=
  Fin.lastCases none (fun i ↦ if hi : i ∈ s then none else some ⟨i, hi⟩) x

private theorem collapseLast_last {n : ℕ} (s : Finset (Fin n)) :
    collapseLast s (Fin.last n) = none :=
  Fin.lastCases_last

private theorem collapseLast_castSucc {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    collapseLast s i.castSucc = if hi : i ∈ s then none else some ⟨i, hi⟩ :=
  Fin.lastCases_castSucc i

private theorem collapseLast_castSucc_of_mem {n : ℕ} (s : Finset (Fin n)) {i : Fin n}
    (hi : i ∈ s) : collapseLast s i.castSucc = none := by
  simp [collapseLast_castSucc, hi]

private theorem collapseLast_castSucc_of_notMem {n : ℕ} (s : Finset (Fin n)) {i : Fin n}
    (hi : i ∉ s) : collapseLast s i.castSucc = some ⟨i, hi⟩ := by
  simp [collapseLast_castSucc, hi]

private def restrictOutside {n : ℕ} (r : Setoid (Fin (n + 1))) (s : Finset (Fin n)) :
    Setoid {i : Fin n // i ∉ s} :=
  r.comap (fun x ↦ x.val.castSucc)

private noncomputable def finSuccEquiv (n : ℕ) :
    Setoid (Fin (n + 1)) ≃ Σ s : Finset (Fin n), Setoid {i : Fin n // i ∉ s} := by
  classical
  refine
    { toFun := fun r ↦
        let s : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ r i.castSucc (Fin.last n))
        ⟨s, restrictOutside r s⟩
      invFun := fun p ↦ (optionSetoid p.2).comap (collapseLast p.1)
      left_inv := fun r ↦ ?_
      right_inv := fun ⟨s, t⟩ ↦ ?_ }
  · set s : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ r i.castSucc (Fin.last n))
    have hmem : ∀ i : Fin n, i ∈ s ↔ r i.castSucc (Fin.last n) := fun i ↦ by
      simp [s]
    ext x y
    change (optionSetoid (restrictOutside r s)) (collapseLast s x) (collapseLast s y) ↔ r x y
    induction x using Fin.lastCases with
    | last =>
      rw [collapseLast_last]
      induction y using Fin.lastCases with
      | last =>
        rw [collapseLast_last]
        exact ⟨fun _ ↦ r.refl _, fun _ ↦ trivial⟩
      | cast j =>
        by_cases hj : j ∈ s
        · rw [collapseLast_castSucc_of_mem s hj]
          exact ⟨fun _ ↦ r.symm ((hmem j).mp hj), fun _ ↦ trivial⟩
        · rw [collapseLast_castSucc_of_notMem s hj]
          exact ⟨False.elim, fun h ↦ hj ((hmem j).mpr (r.symm h))⟩
    | cast i =>
      induction y using Fin.lastCases with
      | last =>
        rw [collapseLast_last]
        by_cases hi : i ∈ s
        · rw [collapseLast_castSucc_of_mem s hi]
          exact ⟨fun _ ↦ (hmem i).mp hi, fun _ ↦ trivial⟩
        · rw [collapseLast_castSucc_of_notMem s hi]
          exact ⟨False.elim, fun h ↦ hi ((hmem i).mpr h)⟩
      | cast j =>
        by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
        · rw [collapseLast_castSucc_of_mem s hi, collapseLast_castSucc_of_mem s hj]
          exact ⟨fun _ ↦ r.trans ((hmem i).mp hi) (r.symm ((hmem j).mp hj)), fun _ ↦ trivial⟩
        · rw [collapseLast_castSucc_of_mem s hi, collapseLast_castSucc_of_notMem s hj]
          exact ⟨False.elim, fun h ↦ hj ((hmem j).mpr (r.trans (r.symm h) ((hmem i).mp hi)))⟩
        · rw [collapseLast_castSucc_of_notMem s hi, collapseLast_castSucc_of_mem s hj]
          exact ⟨False.elim, fun h ↦ hi ((hmem i).mpr (r.trans h ((hmem j).mp hj)))⟩
        · rw [collapseLast_castSucc_of_notMem s hi, collapseLast_castSucc_of_notMem s hj]
          exact Iff.rfl
  · set r : Setoid (Fin (n + 1)) := (optionSetoid t).comap (collapseLast s)
    set s' : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ r i.castSucc (Fin.last n))
    have hs : s' = s := by
      ext i
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      change (optionSetoid t) (collapseLast s i.castSucc) (collapseLast s (Fin.last n)) ↔ i ∈ s
      rw [collapseLast_last]
      by_cases hi : i ∈ s
      · rw [collapseLast_castSucc_of_mem s hi]
        exact ⟨fun _ ↦ hi, fun _ ↦ trivial⟩
      · rw [collapseLast_castSucc_of_notMem s hi]
        exact ⟨False.elim, fun h ↦ (hi h).elim⟩
    refine Sigma.ext hs ?_
    have hcast : ∀ (u : Finset (Fin n)), u = s →
        (restrictOutside r u ≍ t ↔ restrictOutside r s = t) := by
      rintro u rfl
      exact heq_iff_eq
    rw [hcast s' hs]
    ext x y
    change (optionSetoid t) (collapseLast s x.val.castSucc) (collapseLast s y.val.castSucc) ↔ t x y
    rw [collapseLast_castSucc_of_notMem s x.property, collapseLast_castSucc_of_notMem s y.property]
    exact Iff.rfl

private theorem card_fin_eq_bell (n : ℕ) : Nat.card (Setoid (Fin n)) = Nat.bell n := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      have : Subsingleton (Setoid (Fin 0)) :=
        ⟨fun r₁ r₂ ↦ Setoid.ext (fun x ↦ Fin.elim0 x)⟩
      have : Nonempty (Setoid (Fin 0)) := ⟨⊥⟩
      rw [Nat.card_unique, Nat.bell_zero]
    | succ n =>
      have : ∀ s : Finset (Fin n), Finite (Setoid {i : Fin n // i ∉ s}) :=
        fun _ ↦ finite_setoid
      rw [Nat.card_congr (finSuccEquiv n), Nat.card_sigma]
      have hterm : ∀ s : Finset (Fin n),
          Nat.card (Setoid {i : Fin n // i ∉ s}) = Nat.bell (n - s.card) := by
        intro s
        have hcard : Fintype.card {i : Fin n // i ∉ s} = n - s.card := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
        rw [Nat.card_congr (equivCongr (Fintype.equivFinOfCardEq hcard))]
        exact ih (n - s.card) (Nat.lt_succ_of_le (Nat.sub_le n s.card))
      simp_rw [hterm]
      rw [← Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (Finset (Fin n))))
        (t := Finset.Iic n)
        (g := Finset.card)
        (fun s _ ↦ Finset.mem_Iic.mpr (by simpa using s.card_le_univ))]
      rw [Nat.bell_succ]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      have hfilt : (Finset.univ : Finset (Finset (Fin n))).filter (fun s ↦ s.card = i) =
          (Finset.univ : Finset (Fin n)).powersetCard i := by
        ext s
        simp [Finset.mem_powersetCard]
      rw [Finset.sum_congr rfl (fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2])]
      rw [hfilt, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, smul_eq_mul]

/-! ### Counting equivalence relations via Bell numbers -/

/-- The number of equivalence relations on a finite type `α` equals the Bell number
`Nat.bell (Nat.card α)`. -/
theorem natCard_eq_bell {α : Type*} [Finite α] :
    Nat.card (Setoid α) = Nat.bell (Nat.card α) := by
  have := Fintype.ofFinite α
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  rw [Nat.card_congr (equivCongr e), card_fin_eq_bell, Nat.card_eq_fintype_card]

/-- `Fintype` formulation of `Setoid.natCard_eq_bell`: the number of equivalence relations on a
`Fintype` `α` equals `Nat.bell (Fintype.card α)`. -/
theorem card_eq_bell {α : Type*} [Fintype α] :
    Nat.card (Setoid α) = Nat.bell (Fintype.card α) := by
  rw [natCard_eq_bell, Nat.card_eq_fintype_card]

/-! ### Counting equivalence relations refining a fixed equivalence relation -/

private def leEquivPi {α : Type*} (r : Setoid α) :
    {s : Setoid α // s ≤ r} ≃ ∀ q : Quotient r, Setoid {x : α // Quotient.mk r x = q} where
  toFun s q := s.val.comap Subtype.val
  invFun f :=
    ⟨{ r := fun x y ↦ ∃ (q : Quotient r) (hx : Quotient.mk r x = q) (hy : Quotient.mk r y = q),
         f q ⟨x, hx⟩ ⟨y, hy⟩
       iseqv :=
         { refl := fun x ↦ ⟨Quotient.mk r x, rfl, rfl, (f _).refl ⟨x, rfl⟩⟩
           symm := fun ⟨q, hx, hy, h⟩ ↦ ⟨q, hy, hx, (f q).symm h⟩
           trans := fun ⟨q₁, hx, hy₁, h₁⟩ ⟨q₂, hy₂, hz, h₂⟩ ↦ by
             cases hy₁.symm.trans hy₂
             exact ⟨q₁, hx, hz, (f q₁).trans h₁ h₂⟩ } },
     fun {x y} ⟨_, hx, hy, _⟩ ↦ Quotient.exact (hx.trans hy.symm)⟩
  left_inv s := by
    ext x y
    constructor
    · rintro ⟨_, _, _, h⟩
      exact h
    · intro h
      exact ⟨Quotient.mk r x, rfl, (Quotient.sound (s.property h)).symm, h⟩
  right_inv f := by
    funext q
    ext ⟨x, hx⟩ ⟨y, hy⟩
    constructor
    · rintro ⟨q', hx', hy', h⟩
      cases hx.symm.trans hx'
      exact h
    · intro h
      exact ⟨q, hx, hy, h⟩

/-- The number of equivalence relations refining a fixed equivalence relation `r` on a finite
type `α` equals the product over equivalence classes of `r` of the Bell numbers of the class
sizes. -/
theorem card_le_eq_prod_bell {α : Type*} [Finite α] (r : Setoid α) [Fintype (Quotient r)] :
    Nat.card {s : Setoid α // s ≤ r} =
      ∏ q : Quotient r, Nat.bell (Nat.card {x : α // Quotient.mk r x = q}) := by
  rw [Nat.card_congr (leEquivPi r), Nat.card_pi]
  refine Finset.prod_congr rfl (fun q _ ↦ ?_)
  exact natCard_eq_bell

/-- The number of equivalence relations refining a fixed equivalence relation `r` on a finite
type `α` equals the `finprod` over equivalence classes of `r` of the Bell numbers of the class
sizes. -/
theorem natCard_le_eq_prod_bell {α : Type*} [Finite α] (r : Setoid α) :
    Nat.card {s : Setoid α // s ≤ r} =
      ∏ᶠ q : Quotient r, Nat.bell (Nat.card {x : α // Quotient.mk r x = q}) := by
  have : Finite (Quotient r) := Finite.of_surjective _ Quotient.mk_surjective
  have := Fintype.ofFinite (Quotient r)
  rw [finprod_eq_prod_of_fintype, card_le_eq_prod_bell]

/-! ### Counting reflexive relations -/

private noncomputable def reflexiveEquiv {α : Type*} :
    {r : α → α → Prop // Std.Refl r} ≃ ({p : α × α // p.1 ≠ p.2} → Bool) := by
  classical
  exact
    { toFun := fun r p ↦ decide (r.val p.val.1 p.val.2)
      invFun := fun f ↦
        ⟨fun x y ↦ if h : x = y then True else f ⟨(x, y), h⟩ = true,
         ⟨fun x ↦ by simp⟩⟩
      left_inv := fun ⟨r, hr⟩ ↦ by
        ext x y
        by_cases h : x = y
        · subst h
          simp [hr.refl x]
        · simp [h]
      right_inv := fun f ↦ by
        ext ⟨⟨x, y⟩, h⟩
        simp [h] }

private theorem natCard_offDiag {α : Type*} [Finite α] :
    Nat.card {p : α × α // p.1 ≠ p.2} = Nat.card α ^ 2 - Nat.card α := by
  classical
  have := Fintype.ofFinite α
  have hdiag : {p : α × α // p.1 = p.2} ≃ α :=
    { toFun := fun p ↦ p.val.1
      invFun := fun x ↦ ⟨(x, x), rfl⟩
      left_inv := fun ⟨⟨x, y⟩, h⟩ ↦ by
        cases h
        rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_congr hdiag, sq]

/-- The number of reflexive binary relations on a finite type `α` equals
`2 ^ (Nat.card α ^ 2 - Nat.card α)`. -/
theorem natCard_reflexive_eq {α : Type*} [Finite α] :
    Nat.card {r : α → α → Prop // Std.Refl r} = 2 ^ (Nat.card α ^ 2 - Nat.card α) := by
  rw [Nat.card_congr reflexiveEquiv, Nat.card_fun, natCard_offDiag]
  simp

/-- `Fintype` formulation of `Setoid.natCard_reflexive_eq`: the number of reflexive binary
relations on a `Fintype` `α` equals `2 ^ (Fintype.card α ^ 2 - Fintype.card α)`. -/
theorem card_reflexive_eq {α : Type*} [Fintype α] :
    Nat.card {r : α → α → Prop // Std.Refl r} = 2 ^ (Fintype.card α ^ 2 - Fintype.card α) := by
  rw [natCard_reflexive_eq, Nat.card_eq_fintype_card]

/-! ### Counting reflexive relations contained in an equivalence relation -/

private def reflexiveLeEquivPi {α : Type*} (s : Setoid α) :
    {r : α → α → Prop // Std.Refl r ∧ ∀ x y, r x y → s x y} ≃
      ∀ q : Quotient s,
        {r : {x : α // Quotient.mk s x = q} → {x : α // Quotient.mk s x = q} → Prop //
          Std.Refl r} where
  toFun r q := ⟨fun x y ↦ r.val x.val y.val, ⟨fun x ↦ r.property.1.refl x.val⟩⟩
  invFun f :=
    ⟨fun x y ↦ ∃ (q : Quotient s) (hx : Quotient.mk s x = q) (hy : Quotient.mk s y = q),
       (f q).val ⟨x, hx⟩ ⟨y, hy⟩,
     ⟨⟨fun x ↦ ⟨Quotient.mk s x, rfl, rfl, (f _).property.refl ⟨x, rfl⟩⟩⟩,
      fun _ _ ⟨_, hx, hy, _⟩ ↦ Quotient.exact (hx.trans hy.symm)⟩⟩
  left_inv r := by
    ext x y
    constructor
    · rintro ⟨_, _, _, h⟩
      exact h
    · intro h
      exact ⟨Quotient.mk s x, rfl, (Quotient.sound (r.property.2 x y h)).symm, h⟩
  right_inv f := by
    funext q
    ext ⟨x, hx⟩ ⟨y, hy⟩
    constructor
    · rintro ⟨q', hx', hy', h⟩
      cases hx.symm.trans hx'
      exact h
    · intro h
      exact ⟨q, hx, hy, h⟩

/-- The number of reflexive binary relations contained in an equivalence relation `s` on a finite
type `α` equals the product of `2 ^ (c ^ 2 - c)` over the equivalence classes of `s`. -/
theorem card_reflexive_le_eq_prod {α : Type*} [Finite α] (s : Setoid α)
    [Fintype (Quotient s)] :
    Nat.card {r : α → α → Prop // Std.Refl r ∧ ∀ x y, r x y → s x y} =
      ∏ q : Quotient s,
        2 ^ (Nat.card {x : α // Quotient.mk s x = q} ^ 2 -
          Nat.card {x : α // Quotient.mk s x = q}) := by
  rw [Nat.card_congr (reflexiveLeEquivPi s), Nat.card_pi]
  refine Finset.prod_congr rfl (fun q _ ↦ ?_)
  exact natCard_reflexive_eq

/-- The number of reflexive binary relations contained in an equivalence relation `s` on a finite
type `α` equals the `finprod` of `2 ^ (c ^ 2 - c)` over the equivalence classes of `s`. -/
theorem natCard_reflexive_le_eq_prod {α : Type*} [Finite α] (s : Setoid α) :
    Nat.card {r : α → α → Prop // Std.Refl r ∧ ∀ x y, r x y → s x y} =
      ∏ᶠ q : Quotient s,
        2 ^ (Nat.card {x : α // Quotient.mk s x = q} ^ 2 -
          Nat.card {x : α // Quotient.mk s x = q}) := by
  have : Finite (Quotient s) := Finite.of_surjective _ Quotient.mk_surjective
  have := Fintype.ofFinite (Quotient s)
  rw [finprod_eq_prod_of_fintype, card_reflexive_le_eq_prod]

/-! ### Counting reflexive symmetric relations -/

private def reflSymmCongr {α β : Type*} (e : α ≃ β) :
    {r : α → α → Prop // Std.Refl r ∧ Std.Symm r} ≃
      {r : β → β → Prop // Std.Refl r ∧ Std.Symm r} where
  toFun r :=
    ⟨fun x y ↦ r.val (e.symm x) (e.symm y),
     ⟨⟨fun x ↦ r.property.1.refl (e.symm x)⟩, ⟨fun _ _ h ↦ r.property.2.symm _ _ h⟩⟩⟩
  invFun r :=
    ⟨fun x y ↦ r.val (e x) (e y),
     ⟨⟨fun x ↦ r.property.1.refl (e x)⟩, ⟨fun _ _ h ↦ r.property.2.symm _ _ h⟩⟩⟩
  left_inv r := by
    ext x y
    simp
  right_inv r := by
    ext x y
    simp

private noncomputable def reflSymmFinEquiv (n : ℕ) :
    {r : Fin n → Fin n → Prop // Std.Refl r ∧ Std.Symm r} ≃
      ({p : Fin n × Fin n // p.1 < p.2} → Bool) := by
  classical
  refine
    { toFun := fun r p ↦ decide (r.val p.val.1 p.val.2)
      invFun := fun f ↦
        ⟨fun i j ↦
          if hij : i < j then f ⟨(i, j), hij⟩ = true
          else if hji : j < i then f ⟨(j, i), hji⟩ = true
          else True,
         ⟨⟨fun i ↦ by simp⟩, ⟨fun i j h ↦ ?_⟩⟩⟩
      left_inv := fun ⟨r, hr, hs⟩ ↦ ?_
      right_inv := fun f ↦ ?_ }
  · rcases lt_trichotomy i j with hij | rfl | hji
    · simp only [hij, ↓reduceDIte, not_lt_of_gt hij] at h ⊢
      exact h
    · simp
    · simp only [hji, ↓reduceDIte, not_lt_of_gt hji] at h ⊢
      exact h
  · ext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij]
    · simp [hr.refl i]
    · simp only [not_lt_of_gt hji, ↓reduceDIte, hji, decide_eq_true_eq]
      exact ⟨fun h ↦ hs.symm _ _ h, fun h ↦ hs.symm _ _ h⟩
  · ext ⟨⟨i, j⟩, hij⟩
    simp [hij]

private theorem natCard_lt_pairs (n : ℕ) :
    Nat.card {p : Fin n × Fin n // p.1 < p.2} = (n ^ 2 - n) / 2 := by
  let e : {p : Fin n × Fin n // p.1 ≠ p.2} ≃
      {p : Fin n × Fin n // p.1 < p.2} ⊕ {p : Fin n × Fin n // p.1 < p.2} :=
    { toFun := fun ⟨⟨i, j⟩, h⟩ ↦
        if hij : i < j then Sum.inl ⟨(i, j), hij⟩
        else Sum.inr ⟨(j, i), lt_of_le_of_ne (not_lt.mp hij) h.symm⟩
      invFun := fun x ↦
        match x with
        | Sum.inl ⟨⟨i, j⟩, hij⟩ => ⟨(i, j), ne_of_lt hij⟩
        | Sum.inr ⟨⟨i, j⟩, hij⟩ => ⟨(j, i), ne_of_gt hij⟩
      left_inv := fun ⟨⟨i, j⟩, h⟩ ↦ by
        by_cases hij : i < j <;> simp [hij]
      right_inv := fun x ↦ by
        rcases x with ⟨⟨i, j⟩, hij⟩ | ⟨⟨i, j⟩, hij⟩
        · simp [hij]
        · simp [not_lt_of_gt hij] }
  have hsum : Nat.card {p : Fin n × Fin n // p.1 ≠ p.2} =
      2 * Nat.card {p : Fin n × Fin n // p.1 < p.2} := by
    rw [Nat.card_congr e, Nat.card_sum, two_mul]
  have hoff : Nat.card {p : Fin n × Fin n // p.1 ≠ p.2} = n ^ 2 - n := by
    simpa [Nat.card_fin] using natCard_offDiag (α := Fin n)
  omega

/-- The number of reflexive symmetric binary relations on a finite type `α` equals
`2 ^ ((Nat.card α ^ 2 - Nat.card α) / 2)`. -/
theorem natCard_reflexive_symmetric_eq {α : Type*} [Finite α] :
    Nat.card {r : α → α → Prop // Std.Refl r ∧ Std.Symm r} =
      2 ^ ((Nat.card α ^ 2 - Nat.card α) / 2) := by
  have := Fintype.ofFinite α
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  rw [Nat.card_congr (reflSymmCongr e), Nat.card_congr (reflSymmFinEquiv _),
    Nat.card_fun, natCard_lt_pairs, Nat.card_eq_fintype_card]
  simp

/-- `Fintype` formulation of `Setoid.natCard_reflexive_symmetric_eq`: the number of reflexive
symmetric binary relations on a `Fintype` `α` equals
`2 ^ ((Fintype.card α ^ 2 - Fintype.card α) / 2)`. -/
theorem card_reflexive_symmetric_eq {α : Type*} [Fintype α] :
    Nat.card {r : α → α → Prop // Std.Refl r ∧ Std.Symm r} =
      2 ^ ((Fintype.card α ^ 2 - Fintype.card α) / 2) := by
  rw [natCard_reflexive_symmetric_eq, Nat.card_eq_fintype_card]

/-! ### Concrete non-degenerate evaluations on `Fin 3` -/

/-- There are exactly $5$ equivalence relations on a $3$-element type. -/
theorem card_fin_three : Nat.card (Setoid (Fin 3)) = 5 := by
  rw [natCard_eq_bell, Nat.card_fin, Nat.bell_succ, show Finset.Iic 2 = {0, 1, 2} by decide]
  simp [Nat.bell_zero, Nat.bell_one, Nat.bell_two]

/-- There are exactly $64$ reflexive binary relations on a $3$-element type. -/
theorem card_reflexive_fin_three :
    Nat.card {r : Fin 3 → Fin 3 → Prop // Std.Refl r} = 64 := by
  rw [natCard_reflexive_eq, Nat.card_fin]
  decide

/-- There are exactly $8$ reflexive symmetric binary relations on a $3$-element type. -/
theorem card_reflexive_symmetric_fin_three :
    Nat.card {r : Fin 3 → Fin 3 → Prop // Std.Refl r ∧ Std.Symm r} = 8 := by
  rw [natCard_reflexive_symmetric_eq, Nat.card_fin]
  decide

end Setoid

namespace Nat

/-! ### Exponential upper bounds on Bell numbers -/

/-- Every Bell number satisfies $\mathrm{Bell}(n) \le 2^{(n^2 - n) / 2}$, since every equivalence
relation on `Fin n` is reflexive and symmetric. -/
theorem bell_le_two_pow_half (n : ℕ) : Nat.bell n ≤ 2 ^ ((n ^ 2 - n) / 2) := by
  let f : Setoid (Fin n) → {r : Fin n → Fin n → Prop // Std.Refl r ∧ Std.Symm r} :=
    fun s ↦ ⟨s.r, ⟨s.refl⟩, ⟨fun _ _ h ↦ s.symm h⟩⟩
  have hf : Function.Injective f := fun s₁ s₂ h ↦ Setoid.ext (fun x y ↦ by
    have h' := congr_arg Subtype.val h
    exact eq_iff_iff.mp (congr_fun (congr_fun h' x) y))
  have hle := Nat.card_le_card_of_injective f hf
  rwa [Setoid.natCard_eq_bell, Setoid.natCard_reflexive_symmetric_eq, Nat.card_fin] at hle

/-- For $n \ge 2$, the Bell number satisfies the strict bound $\mathrm{Bell}(n) < 2^{n^2 - n}$. -/
theorem bell_lt_two_pow_sub {n : ℕ} (hn : 2 ≤ n) : Nat.bell n < 2 ^ (n ^ 2 - n) := by
  have hsq : n + 2 ≤ n ^ 2 := by
    calc
      n + 2 ≤ n + n := by omega
      _ = 2 * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n hn
      _ = n ^ 2 := (sq n).symm
  have hpos : 0 < n ^ 2 - n := by omega
  have hlt : (n ^ 2 - n) / 2 < n ^ 2 - n := Nat.div_lt_self hpos (by omega)
  exact lt_of_le_of_lt (bell_le_two_pow_half n) (Nat.pow_lt_pow_right (by omega) hlt)

/-- Submultiplicative exponential bound $\mathrm{Bell}(s + t) \le \mathrm{Bell}(s) \cdot
\mathrm{Bell}(t) \cdot 2^{s t}$, obtained by recording the two induced equivalence relations on
`Fin s` and `Fin t` together with the cross-relation indicator matrix. -/
theorem bell_add_le_mul_two_pow (s t : ℕ) :
    Nat.bell (s + t) ≤ Nat.bell s * Nat.bell t * 2 ^ (s * t) := by
  classical
  have : Finite (Setoid (Fin s)) := Setoid.finite_setoid
  have : Finite (Setoid (Fin t)) := Setoid.finite_setoid
  let f : Setoid (Fin s ⊕ Fin t) →
      Setoid (Fin s) × Setoid (Fin t) × (Fin s → Fin t → Bool) :=
    fun r ↦ (r.comap Sum.inl, r.comap Sum.inr, fun i j ↦ decide (r (Sum.inl i) (Sum.inr j)))
  have hf : Function.Injective f := by
    intro r₁ r₂ h
    have h₁ : r₁.comap Sum.inl = r₂.comap Sum.inl := congr_arg Prod.fst h
    have h₂ : r₁.comap Sum.inr = r₂.comap Sum.inr := congr_arg (fun p ↦ p.2.1) h
    have h₃ : (fun i j ↦ decide (r₁ (Sum.inl i) (Sum.inr j))) =
        (fun i j ↦ decide (r₂ (Sum.inl i) (Sum.inr j))) := congr_arg (fun p ↦ p.2.2) h
    ext x y
    rcases x with i | j <;> rcases y with i' | j'
    · exact Setoid.ext_iff.mp h₁ i i'
    · have hij := congr_fun (congr_fun h₃ i) j'
      simpa using hij
    · have hij := congr_fun (congr_fun h₃ i') j
      have hiff : r₁ (Sum.inl i') (Sum.inr j) ↔ r₂ (Sum.inl i') (Sum.inr j) := by
        simpa using hij
      exact ⟨fun hx ↦ r₂.symm (hiff.mp (r₁.symm hx)), fun hx ↦ r₁.symm (hiff.mpr (r₂.symm hx))⟩
    · exact Setoid.ext_iff.mp h₂ j j'
  have hle := Nat.card_le_card_of_injective f hf
  rw [Setoid.natCard_eq_bell, Nat.card_sum, Nat.card_fin, Nat.card_fin] at hle
  rw [Nat.card_prod, Nat.card_prod, Setoid.natCard_eq_bell, Setoid.natCard_eq_bell,
    Nat.card_fin, Nat.card_fin, Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin] at hle
  have hbool : Nat.card Bool = 2 := by simp
  rw [hbool, ← pow_mul, mul_comm t s, ← mul_assoc] at hle
  exact hle

end Nat
