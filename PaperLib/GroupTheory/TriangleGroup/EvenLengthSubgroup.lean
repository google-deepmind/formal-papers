module

public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.GroupTheory.Coxeter.Length

import Mathlib.Tactic.Group
import TauCeti.Data.ZMod.Pow
import TauCeti.Data.ZMod.Two

/-!
# Even-Length Rotation Subgroup of a Coxeter System

For any Coxeter system `cs : CoxeterSystem M W` on an index type `B`, this module defines the
even-length (rotation) normal subgroup `cs.evenLengthSubgroup := cs.lengthParity.ker`, proves its
word-length parity characterization, establishes its index `2` and explicit semidirect product
splitting `cs.evenLengthSubgroup ⋊[cs.evenLengthConjAct i₀] Multiplicative (ZMod 2) ≃* W` for any
base index `i₀ : B`, and proves generation by pairwise reflection products
`cs.simple i₀ * cs.simple j` and `cs.simple i * cs.simple j`.

## Main declarations

* `CoxeterSystem.evenLengthSubgroup`, `CoxeterSystem.mem_evenLengthSubgroup_iff`,
  `CoxeterSystem.index_evenLengthSubgroup`: the normal subgroup of even-length elements and its
  index `2` under `[Nonempty B]`.
* `CoxeterSystem.evenLengthConjAut`, `CoxeterSystem.evenLengthConjAct`,
  `CoxeterSystem.evenLengthSemidirectEquiv`: conjugation action by a chosen simple reflection and
  the explicit semidirect splitting `cs.evenLengthSubgroup ⋊ Multiplicative (ZMod 2) ≃* W`.
* `CoxeterSystem.closure_simple_mul_simple`, `CoxeterSystem.closure_simple_mul_range`: generation
  of `cs.evenLengthSubgroup` by pairwise products of simple reflections.
-/

public section

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The even-length (rotation) subgroup of a Coxeter system `cs`, defined as the kernel of the
length-parity homomorphism `cs.lengthParity : W →* Multiplicative (ZMod 2)`. -/
def evenLengthSubgroup : Subgroup W := cs.lengthParity.ker

/-- Defining formula for `cs.evenLengthSubgroup` as `cs.lengthParity.ker`. -/
theorem evenLengthSubgroup_def : cs.evenLengthSubgroup = cs.lengthParity.ker := (rfl)

/-- The even-length subgroup of a Coxeter system is normal in `W`. -/
instance instNormalEvenLengthSubgroup : cs.evenLengthSubgroup.Normal :=
  cs.lengthParity.normal_ker

/-- An element `w : W` lies in `cs.evenLengthSubgroup` if and only if `cs.length w` is even. -/
@[simp, grind =]
theorem mem_evenLengthSubgroup_iff {w : W} :
    w ∈ cs.evenLengthSubgroup ↔ Even (cs.length w) := by
  rw [evenLengthSubgroup_def, MonoidHom.mem_ker, cs.lengthParity_eq_ofAdd_length,
    ofAdd_eq_one, ZMod.natCast_eq_zero_iff_even]

/-- No simple reflection lies in the even-length subgroup. -/
theorem simple_notMem_evenLengthSubgroup (i : B) :
    cs.simple i ∉ cs.evenLengthSubgroup := by
  simp

/-- Every product of two simple reflections lies in the even-length subgroup. -/
theorem simple_mul_simple_mem_evenLengthSubgroup (i j : B) :
    cs.simple i * cs.simple j ∈ cs.evenLengthSubgroup := by
  rw [mem_evenLengthSubgroup_iff, cs.even_length_simple_mul_iff, cs.length_simple]
  exact odd_one

/-- When the index type `B` is nonempty, the length-parity homomorphism is surjective. -/
theorem lengthParity_surjective [Nonempty B] : Function.Surjective cs.lengthParity := by
  obtain ⟨i₀⟩ := ‹Nonempty B›
  intro k
  rcases k.eq_one_or_eq_ofAdd_one with rfl | rfl
  · exact ⟨1, map_one _⟩
  · exact ⟨cs.simple i₀, cs.lengthParity_simple i₀⟩

/-- When the index type `B` is nonempty, the even-length subgroup has index `2` in `W`. -/
theorem index_evenLengthSubgroup [Nonempty B] : cs.evenLengthSubgroup.index = 2 := by
  rw [evenLengthSubgroup_def, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr cs.lengthParity_surjective, Subgroup.card_top,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- When the index type `B` is nonempty, the even-length subgroup has finite index in `W`. -/
instance instFiniteIndexEvenLengthSubgroup [Nonempty B] :
    cs.evenLengthSubgroup.FiniteIndex :=
  ⟨by rw [cs.index_evenLengthSubgroup]; decide⟩

/-- Conjugating an element of `cs.evenLengthSubgroup` by a simple reflection preserves
membership in `cs.evenLengthSubgroup`. -/
theorem conj_simple_mem_evenLengthSubgroup (i₀ : B) {u : W}
    (hu : u ∈ cs.evenLengthSubgroup) :
    cs.simple i₀ * u * cs.simple i₀ ∈ cs.evenLengthSubgroup := by
  have hnorm := cs.instNormalEvenLengthSubgroup.conj_mem u hu (cs.simple i₀)
  rwa [cs.inv_simple] at hnorm

/-- Conjugation by a fixed simple reflection `cs.simple i₀`, as a multiplicative automorphism of
the even-length subgroup `cs.evenLengthSubgroup`. -/
def evenLengthConjAut (i₀ : B) : MulAut cs.evenLengthSubgroup where
  toFun u := ⟨cs.simple i₀ * (u : W) * cs.simple i₀,
    cs.conj_simple_mem_evenLengthSubgroup i₀ u.property⟩
  invFun u := ⟨cs.simple i₀ * (u : W) * cs.simple i₀,
    cs.conj_simple_mem_evenLengthSubgroup i₀ u.property⟩
  left_inv u := by
    ext
    simp [mul_assoc]
  right_inv u := by
    ext
    simp [mul_assoc]
  map_mul' u v := by
    ext
    simp [mul_assoc]

/-- Defining formula for `cs.evenLengthConjAut i₀` on elements of `cs.evenLengthSubgroup`. -/
theorem evenLengthConjAut_def (i₀ : B) (u : cs.evenLengthSubgroup) :
    cs.evenLengthConjAut i₀ u =
      ⟨cs.simple i₀ * (u : W) * cs.simple i₀,
        cs.conj_simple_mem_evenLengthSubgroup i₀ u.property⟩ := (rfl)

/-- Coercion of `cs.evenLengthConjAut i₀ u` to `W` equals `cs.simple i₀ * u * cs.simple i₀`. -/
@[simp, grind =]
theorem coe_evenLengthConjAut_apply (i₀ : B) (u : cs.evenLengthSubgroup) :
    (cs.evenLengthConjAut i₀ u : W) = cs.simple i₀ * (u : W) * cs.simple i₀ := (rfl)

/-- The inverse of `cs.evenLengthConjAut i₀` is itself. -/
@[simp, grind =]
theorem evenLengthConjAut_symm (i₀ : B) :
    (cs.evenLengthConjAut i₀).symm = cs.evenLengthConjAut i₀ := (rfl)

/-- Applying `cs.evenLengthConjAut i₀` twice is the identity on `cs.evenLengthSubgroup`. -/
@[simp, grind =]
theorem evenLengthConjAut_apply_evenLengthConjAut (i₀ : B) (u : cs.evenLengthSubgroup) :
    cs.evenLengthConjAut i₀ (cs.evenLengthConjAut i₀ u) = u :=
  (cs.evenLengthConjAut i₀).left_inv u

/-- Conjugation `cs.evenLengthConjAut i₀` is an involution in `MulAut cs.evenLengthSubgroup`. -/
theorem evenLengthConjAut_mul_self (i₀ : B) :
    cs.evenLengthConjAut i₀ * cs.evenLengthConjAut i₀ = 1 := by
  ext u
  exact congrArg Subtype.val (cs.evenLengthConjAut_apply_evenLengthConjAut i₀ u)

/-- The square of `cs.evenLengthConjAut i₀` is `1`. -/
theorem evenLengthConjAut_sq (i₀ : B) : cs.evenLengthConjAut i₀ ^ 2 = 1 := by
  rw [sq, cs.evenLengthConjAut_mul_self i₀]

/-- The action of `Multiplicative (ZMod 2)` on `cs.evenLengthSubgroup` in which the nontrivial
element acts by conjugation `cs.evenLengthConjAut i₀`. -/
def evenLengthConjAct (i₀ : B) : Multiplicative (ZMod 2) →* MulAut cs.evenLengthSubgroup where
  toFun k := cs.evenLengthConjAut i₀ ^ (Multiplicative.toAdd k).val
  map_one' := by simp
  map_mul' k₁ k₂ :=
    TauCeti.pow_val_add (cs.evenLengthConjAut_sq i₀) (Multiplicative.toAdd k₁)
      (Multiplicative.toAdd k₂)

/-- Defining formula for `cs.evenLengthConjAct i₀` on `k : Multiplicative (ZMod 2)`. -/
theorem evenLengthConjAct_def (i₀ : B) (k : Multiplicative (ZMod 2)) :
    cs.evenLengthConjAct i₀ k = cs.evenLengthConjAut i₀ ^ (Multiplicative.toAdd k).val := (rfl)

/-- The nontrivial element `Multiplicative.ofAdd 1` acts via `cs.evenLengthConjAut i₀`. -/
@[simp, grind =]
theorem evenLengthConjAct_ofAdd_one (i₀ : B) :
    cs.evenLengthConjAct i₀ (Multiplicative.ofAdd 1) = cs.evenLengthConjAut i₀ :=
  TauCeti.pow_val_one (cs.evenLengthConjAut_sq i₀)

private theorem coe_evenLengthConjAct_apply (i₀ : B) (k : Multiplicative (ZMod 2))
    (u : cs.evenLengthSubgroup) :
    (cs.evenLengthConjAct i₀ k u : W) =
      cs.simple i₀ ^ (Multiplicative.toAdd k).val * (u : W) *
        cs.simple i₀ ^ (Multiplicative.toAdd k).val := by
  rcases k.eq_one_or_eq_ofAdd_one with rfl | rfl
  · simp
  · simp [TauCeti.pow_val_one (cs.simple_sq i₀)]

/-- For every `w : W`, multiplying `w` by `cs.simple i₀ ^ (cs.lengthParity w)` cancels its length
parity and lands in `cs.evenLengthSubgroup`. -/
theorem mul_simple_pow_lengthParity_mem_evenLengthSubgroup (i₀ : B) (w : W) :
    w * cs.simple i₀ ^ (Multiplicative.toAdd (cs.lengthParity w)).val ∈
      cs.evenLengthSubgroup := by
  rw [evenLengthSubgroup_def, MonoidHom.mem_ker, map_mul, map_pow, cs.lengthParity_simple]
  rcases (cs.lengthParity w).eq_one_or_eq_ofAdd_one with hw | hw
  · simp [hw]
  · rw [hw]
    decide

/-- The index-two semidirect product splitting
`cs.evenLengthSubgroup ⋊[cs.evenLengthConjAct i₀] Multiplicative (ZMod 2) ≃* W` sending `(u, k)`
to `(u : W) * cs.simple i₀ ^ k`. -/
def evenLengthSemidirectEquiv (i₀ : B) :
    cs.evenLengthSubgroup ⋊[cs.evenLengthConjAct i₀] Multiplicative (ZMod 2) ≃* W where
  toFun p := (p.left : W) * cs.simple i₀ ^ (Multiplicative.toAdd p.right).val
  invFun w := ⟨⟨w * cs.simple i₀ ^ (Multiplicative.toAdd (cs.lengthParity w)).val,
    cs.mul_simple_pow_lengthParity_mem_evenLengthSubgroup i₀ w⟩, cs.lengthParity w⟩
  left_inv p := by
    obtain ⟨u, k⟩ := p
    have hu : cs.lengthParity (u : W) = 1 := MonoidHom.mem_ker.mp u.property
    ext1
    · ext
      rcases k.eq_one_or_eq_ofAdd_one with rfl | rfl
      · simp [hu]
      · simp [TauCeti.pow_val_one (cs.simple_sq i₀), hu, cs.lengthParity_simple, mul_assoc]
    · rcases k.eq_one_or_eq_ofAdd_one with rfl | rfl
      · simp [hu]
      · simp [TauCeti.pow_val_one (cs.simple_sq i₀), hu, cs.lengthParity_simple]
  right_inv w := by
    dsimp only
    rcases (cs.lengthParity w).eq_one_or_eq_ofAdd_one with hw | hw
    · simp [hw]
    · simp [hw, TauCeti.pow_val_one (cs.simple_sq i₀), mul_assoc]
  map_mul' p q := by
    obtain ⟨u, k⟩ := p
    obtain ⟨v, l⟩ := q
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, Subgroup.coe_mul,
      cs.coe_evenLengthConjAct_apply i₀ k v, toAdd_mul,
      TauCeti.pow_val_add (cs.simple_sq i₀)]
    have hcancel :
        cs.simple i₀ ^ (Multiplicative.toAdd k).val *
            cs.simple i₀ ^ (Multiplicative.toAdd k).val = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, cs.simple_sq, one_pow]
    calc
      (u : W) * (cs.simple i₀ ^ (Multiplicative.toAdd k).val * (v : W) *
          cs.simple i₀ ^ (Multiplicative.toAdd k).val) *
          (cs.simple i₀ ^ (Multiplicative.toAdd k).val *
            cs.simple i₀ ^ (Multiplicative.toAdd l).val)
        = (u : W) * cs.simple i₀ ^ (Multiplicative.toAdd k).val * (v : W) *
            (cs.simple i₀ ^ (Multiplicative.toAdd k).val *
              cs.simple i₀ ^ (Multiplicative.toAdd k).val) *
            cs.simple i₀ ^ (Multiplicative.toAdd l).val := by group
      _ = ((u : W) * cs.simple i₀ ^ (Multiplicative.toAdd k).val) *
            ((v : W) * cs.simple i₀ ^ (Multiplicative.toAdd l).val) := by
          rw [hcancel, mul_one]; group

/-- Defining formula for `cs.evenLengthSemidirectEquiv i₀`. -/
theorem evenLengthSemidirectEquiv_def (i₀ : B)
    (p : cs.evenLengthSubgroup ⋊[cs.evenLengthConjAct i₀] Multiplicative (ZMod 2)) :
    cs.evenLengthSemidirectEquiv i₀ p =
      (p.left : W) * cs.simple i₀ ^ (Multiplicative.toAdd p.right).val := (rfl)

/-- Evaluation of `cs.evenLengthSemidirectEquiv i₀` on a pair `⟨u, k⟩`. -/
theorem evenLengthSemidirectEquiv_apply (i₀ : B) (u : cs.evenLengthSubgroup)
    (k : Multiplicative (ZMod 2)) :
    cs.evenLengthSemidirectEquiv i₀ ⟨u, k⟩ =
      (u : W) * cs.simple i₀ ^ (Multiplicative.toAdd k).val := (rfl)

/-- Evaluation of `cs.evenLengthSemidirectEquiv i₀` on `SemidirectProduct.inr k`. -/
theorem evenLengthSemidirectEquiv_inr (i₀ : B) (k : Multiplicative (ZMod 2)) :
    cs.evenLengthSemidirectEquiv i₀ (SemidirectProduct.inr k) =
      cs.simple i₀ ^ (Multiplicative.toAdd k).val := by
  rw [evenLengthSemidirectEquiv_def, SemidirectProduct.left_inr, SemidirectProduct.right_inr]
  simp

/-- Evaluation of `cs.evenLengthSemidirectEquiv i₀` on `SemidirectProduct.inl u`. -/
@[simp, grind =]
theorem evenLengthSemidirectEquiv_inl (i₀ : B) (u : cs.evenLengthSubgroup) :
    cs.evenLengthSemidirectEquiv i₀ (SemidirectProduct.inl u) = (u : W) := by
  rw [evenLengthSemidirectEquiv_def, SemidirectProduct.left_inl, SemidirectProduct.right_inl]
  simp

/-- `cs.evenLengthSemidirectEquiv i₀` sends `SemidirectProduct.inr (Multiplicative.ofAdd 1)` to
`cs.simple i₀`. -/
@[simp, grind =]
theorem evenLengthSemidirectEquiv_inr_ofAdd_one (i₀ : B) :
    cs.evenLengthSemidirectEquiv i₀ (SemidirectProduct.inr (Multiplicative.ofAdd 1)) =
      cs.simple i₀ := by
  rw [evenLengthSemidirectEquiv_inr, toAdd_ofAdd, TauCeti.pow_val_one (cs.simple_sq i₀)]

/-- Explicit formula for `(cs.evenLengthSemidirectEquiv i₀).symm w`. -/
@[simp, grind =]
theorem evenLengthSemidirectEquiv_symm_apply (i₀ : B) (w : W) :
    (cs.evenLengthSemidirectEquiv i₀).symm w =
      ⟨⟨w * cs.simple i₀ ^ (Multiplicative.toAdd (cs.lengthParity w)).val,
        cs.mul_simple_pow_lengthParity_mem_evenLengthSubgroup i₀ w⟩, cs.lengthParity w⟩ := (rfl)

private theorem wordProd_mem_closure_simple_mul_simple (n : ℕ) :
    ∀ {ω : List B}, ω.length = 2 * n →
      cs.wordProd ω ∈ Subgroup.closure {w : W | ∃ i j : B, w = cs.simple i * cs.simple j} := by
  induction n with
  | zero =>
    intro ω hω
    rw [List.eq_nil_of_length_eq_zero hω, wordProd_nil]
    exact Subgroup.one_mem _
  | succ n ih =>
    intro ω hω
    match ω with
    | [] => simp at hω
    | [_] => simp at hω; omega
    | i :: j :: ω' =>
      rw [wordProd_cons, wordProd_cons, ← mul_assoc]
      refine mul_mem (Subgroup.subset_closure ⟨i, j, rfl⟩) (ih ?_)
      simp only [List.length_cons] at hω
      omega

/-- The even-length subgroup of a Coxeter system is generated by all pairwise products
`cs.simple i * cs.simple j` of simple reflections. -/
theorem closure_simple_mul_simple :
    Subgroup.closure {w : W | ∃ i j : B, w = cs.simple i * cs.simple j} =
      cs.evenLengthSubgroup := by
  refine le_antisymm ?_ ?_
  · rw [Subgroup.closure_le]
    rintro _ ⟨i, j, rfl⟩
    exact cs.simple_mul_simple_mem_evenLengthSubgroup i j
  · intro w hw
    rw [mem_evenLengthSubgroup_iff] at hw
    obtain ⟨n, hn⟩ := hw
    obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
    exact cs.wordProd_mem_closure_simple_mul_simple n (by rw [← hω.eq, hn]; ring)

/-- For any fixed base index `i₀ : B`, the even-length subgroup of a Coxeter system is generated
by the pairwise products `cs.simple i₀ * cs.simple j` as `j` ranges over `B`. -/
theorem closure_simple_mul_range (i₀ : B) :
    Subgroup.closure (Set.range fun j ↦ cs.simple i₀ * cs.simple j) =
      cs.evenLengthSubgroup := by
  rw [← cs.closure_simple_mul_simple]
  refine le_antisymm (Subgroup.closure_mono ?_) ?_
  · rintro _ ⟨j, rfl⟩
    exact ⟨i₀, j, rfl⟩
  · rw [Subgroup.closure_le]
    rintro _ ⟨i, j, rfl⟩
    have hi : cs.simple i₀ * cs.simple i ∈
        Subgroup.closure (Set.range fun k ↦ cs.simple i₀ * cs.simple k) :=
      Subgroup.subset_closure ⟨i, rfl⟩
    have hj : cs.simple i₀ * cs.simple j ∈
        Subgroup.closure (Set.range fun k ↦ cs.simple i₀ * cs.simple k) :=
      Subgroup.subset_closure ⟨j, rfl⟩
    have hprod := mul_mem (inv_mem hi) hj
    simpa [mul_assoc] using hprod

end CoxeterSystem

end
