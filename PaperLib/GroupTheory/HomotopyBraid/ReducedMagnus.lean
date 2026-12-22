module

public import PaperLib.GroupTheory.HomotopyBraid.ReducedFreeGroup
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Torsion
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.List.FinRange
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# The Reduced Magnus Algebra and Milnor's Injectivity Theorem

This module constructs Milnor's reduced Magnus algebra $\mathcal{A}_n$ over $\mathbb{Z}$ on
duplicate-free words `NodupeWord n`, defines `ReducedFreeGroup.magnusHom`, and proves in Lean with
standard axioms:
1. `ReducedFreeGroup.magnusHom_injective` (Milnor's Injectivity Theorem).
2. `ReducedFreeGroup.isMulTorsionFree`, `ReducedFreeGroup.conj_of_last_eq_self_iff`,
   `ReducedFreeGroup.conj_of_eq_self_of_mem_closure_ne`, and non-vacuity witnesses.
3. `ReducedMagnusAlg.topDegSum`, `ReducedMagnusAlg.permAlgAut`,
   `ReducedMagnusAlg.dvd_topDegSum_of_permAlgAut_eq`, `ReducedFreeGroup.graffArtinAut`, and
   `ReducedMagnusAlg.artinAlgEnd` preserving `topDegSum`.

## Main declarations

`NodupeWord`, `ReducedMagnusAlg`, `ReducedMagnusAlg.basis`, `ReducedMagnusAlg.var`,
`ReducedMagnusAlg.HasLetter`, `ReducedMagnusAlg.mul_eq_zero_of_hasLetter`,
`ReducedMagnusAlg.var_mul_var_self`, `ReducedMagnusAlg.genUnit`, `ReducedMagnusAlg.constTerm`,
`ReducedFreeGroup.magnusHom`, `ReducedFreeGroup.magnusHom_of`,
`ReducedFreeGroup.constTerm_magnusHom`, `ReducedFreeGroup.magnusHom_injective`,
`ReducedFreeGroup.isMulTorsionFree`, `ReducedFreeGroup.conj_of_last_eq_self_iff`,
`ReducedFreeGroup.conj_of_eq_self_of_mem_closure_ne`, `ReducedFreeGroup.of_ne_one`,
`ReducedFreeGroup.not_commute_of_two`, `ReducedMagnusAlg.permWord`, `ReducedMagnusAlg.topDegSum`,
`ReducedMagnusAlg.topDegSum_magnusHom_orderedGenProd`, `ReducedMagnusAlg.permAlgAut`,
`ReducedMagnusAlg.magnusHom_permAut`, `ReducedMagnusAlg.topDegSum_permAlgAut`,
`ReducedMagnusAlg.dvd_topDegSum_of_permAlgAut_eq`, `ReducedFreeGroup.graffArtinAut`,
`ReducedMagnusAlg.artinAlgEnd`, `ReducedMagnusAlg.topDegSum_artinAlgEnd`,
`ReducedMagnusAlg.artinAlgEnd_magnusHom`.

## References

* Emmanuel Graff, *Homotopy braid groups are torsion-free*, arXiv:2405.04422 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open scoped commutatorElement

/-- Duplicate-free words over the alphabet `Fin n`. -/
abbrev NodupeWord (n : ℕ) : Type := { l : List (Fin n) // l.Nodup }

namespace NodupeWord
/-- A duplicate-free word on `Fin n` has length at most `n`, giving `Fintype (NodupeWord n)`. -/
noncomputable instance instFintype (n : ℕ) : Fintype (NodupeWord n) := by
  refine Fintype.ofInjective (fun (w : NodupeWord n) (i : Fin (n + 1)) ↦ w.val[i.val]?)
    fun w₁ w₂ h ↦ Subtype.ext (List.ext_getElem? fun i ↦ ?_)
  by_cases hi : i < n + 1; · exact congrFun h ⟨i, hi⟩
  have hlen : ∀ w : NodupeWord n, w.val.length ≤ i := fun w ↦ by
    have hl := w.property.length_le_card; simp only [Fintype.card_fin] at hl; omega
  rw [List.getElem?_eq_none (hlen w₁), List.getElem?_eq_none (hlen w₂)]
end NodupeWord

/-- Milnor's reduced Magnus algebra $\mathcal{A}_n$ over $\mathbb{Z}$, represented by its
coefficient function on duplicate-free words `NodupeWord n`. -/
@[ext]
structure ReducedMagnusAlg (n : ℕ) where
  /-- Coefficient of the duplicate-free word `w`. -/
  coeff : NodupeWord n → ℤ

namespace ReducedMagnusAlg
/-! ### 1. Ring Structure, Basis Elements, and Letter-Support Vanishing -/
section RingStructure
private abbrev takeW {n : ℕ} (w : NodupeWord n) (i : ℕ) : NodupeWord n :=
  ⟨w.val.take i, w.property.sublist (List.take_sublist _ _)⟩

private abbrev dropW {n : ℕ} (w : NodupeWord n) (i : ℕ) : NodupeWord n :=
  ⟨w.val.drop i, w.property.sublist (List.drop_sublist _ _)⟩

instance (n : ℕ) : Zero (ReducedMagnusAlg n) := ⟨⟨fun _ ↦ 0⟩⟩

instance (n : ℕ) : One (ReducedMagnusAlg n) := ⟨⟨fun w ↦ if w.val = [] then 1 else 0⟩⟩

instance (n : ℕ) : Add (ReducedMagnusAlg n) := ⟨fun a b ↦ ⟨fun w ↦ a.coeff w + b.coeff w⟩⟩

instance (n : ℕ) : Neg (ReducedMagnusAlg n) := ⟨fun a ↦ ⟨fun w ↦ -a.coeff w⟩⟩

instance (n : ℕ) : SMul ℤ (ReducedMagnusAlg n) := ⟨fun k a ↦ ⟨fun w ↦ k * a.coeff w⟩⟩

instance (n : ℕ) : Mul (ReducedMagnusAlg n) := ⟨fun a b ↦ ⟨fun w ↦ ∑ i : Fin (w.val.length + 1),
  a.coeff ⟨w.val.take i, w.property.sublist (List.take_sublist _ _)⟩ *
    b.coeff ⟨w.val.drop i, w.property.sublist (List.drop_sublist _ _)⟩⟩⟩

@[simp] lemma coeff_zero (n : ℕ) (w : NodupeWord n) : (0 : ReducedMagnusAlg n).coeff w = 0 := rfl

@[simp] lemma coeff_one (n : ℕ) (w : NodupeWord n) :
    (1 : ReducedMagnusAlg n).coeff w = if w.val = [] then 1 else 0 := rfl

@[simp] lemma coeff_add {n : ℕ} (a b : ReducedMagnusAlg n) (w : NodupeWord n) :
    (a + b).coeff w = a.coeff w + b.coeff w := rfl

@[simp] lemma coeff_neg {n : ℕ} (a : ReducedMagnusAlg n) (w : NodupeWord n) :
    (-a).coeff w = -a.coeff w := rfl

@[simp] lemma coeff_zsmul {n : ℕ} (k : ℤ) (a : ReducedMagnusAlg n) (w : NodupeWord n) :
    (k • a).coeff w = k * a.coeff w := rfl

lemma coeff_mul {n : ℕ} (a b : ReducedMagnusAlg n) (w : NodupeWord n) :
    (a * b).coeff w = ∑ i : Fin (w.val.length + 1),
      a.coeff ⟨w.val.take i, w.property.sublist (List.take_sublist _ _)⟩ *
        b.coeff ⟨w.val.drop i, w.property.sublist (List.drop_sublist _ _)⟩ := rfl

private def assocEquiv (L : ℕ) :
    (Σ k : Fin (L + 1), Fin (k.val + 1)) ≃ (Σ j : Fin (L + 1), Fin (L - j.val + 1)) where
  toFun p := ⟨⟨p.2.val, by omega⟩, ⟨p.1.val - p.2.val, by dsimp; omega⟩⟩
  invFun q := ⟨⟨q.1.val + q.2.val, by omega⟩, ⟨q.1.val, by dsimp; omega⟩⟩
  left_inv := fun ⟨⟨k, _⟩, ⟨j, hj⟩⟩ ↦ by
    have h1 : j + (k - j) = k := by change j < k + 1 at hj; omega
    exact Sigma.ext (Fin.ext h1) ((Fin.heq_ext_iff (congrArg (· + 1) h1)).mpr rfl)
  right_inv := fun ⟨⟨j, _⟩, ⟨l, _⟩⟩ ↦
    Sigma.ext (Fin.ext rfl) ((Fin.heq_ext_iff rfl).mpr (by dsimp; omega))

/-- Ring structure on `ReducedMagnusAlg n` with pointwise addition and truncated concatenation
multiplication. -/
instance instRing (n : ℕ) : Ring (ReducedMagnusAlg n) where
  nsmul := nsmulRec; zsmul := (· • ·)
  zsmul_zero' _ := by ext; simp
  zsmul_succ' _ _ := by ext; simp [add_mul]
  zsmul_neg' _ _ := by ext; simp [Int.negSucc_eq]; ring
  add_assoc _ _ _ := by ext; simp [add_assoc]
  zero_add _ := by ext; simp
  add_zero _ := by ext; simp
  neg_add_cancel _ := by ext; simp
  add_comm _ _ := by ext; simp [add_comm]
  left_distrib _ _ _ := by ext; simp [coeff_mul, mul_add, Finset.sum_add_distrib]
  right_distrib _ _ _ := by ext; simp [coeff_mul, add_mul, Finset.sum_add_distrib]
  zero_mul _ := by ext; simp [coeff_mul]
  mul_zero _ := by ext; simp [coeff_mul]
  one_mul a := by
    ext w; rw [coeff_mul, Finset.sum_eq_single (0 : Fin (w.val.length + 1)) (fun i _ hi ↦ by
      simp [show w.val.take i.val ≠ [] from fun h ↦ by
        have hl := congrArg List.length h; rw [List.length_take, List.length_nil] at hl
        have := i.isLt; have hi0 : i.val ≠ 0 := fun h' ↦ hi (Fin.ext h'); omega]) (by simp)]; simp
  mul_one a := by
    ext w; rw [coeff_mul, Finset.sum_eq_single (Fin.last w.val.length) (fun i _ hi ↦ by
      simp [show w.val.drop i.val ≠ [] from fun h ↦ by
        have hl := congrArg List.length h; rw [List.length_drop, List.length_nil] at hl
        have := i.isLt; have hil : i.val ≠ w.val.length := fun h' ↦ hi (Fin.ext h'); omega])
      (by simp)]; simp
  mul_assoc a b c := by
    ext w; simp only [coeff_mul, Finset.sum_mul, Finset.mul_sum]
    have hL : (∑ k : Fin (w.val.length + 1), ∑ j : Fin ((w.val.take k).length + 1),
        (a.coeff (takeW (takeW w k) j) * b.coeff (dropW (takeW w k) j)) * c.coeff (dropW w k)) =
        ∑ p : (Σ k : Fin (w.val.length + 1), Fin (k.val + 1)), (a.coeff (takeW (takeW w p.1) p.2) *
          b.coeff (dropW (takeW w p.1) p.2)) * c.coeff (dropW w p.1) := by
      rw [Fintype.sum_sigma]; exact Finset.sum_congr rfl fun k _ ↦ Fintype.sum_equiv
        (finCongr (by rw [List.length_take_of_le (Nat.lt_succ_iff.mp k.isLt)])) _ _ fun _ ↦ rfl
    have hR : (∑ j : Fin (w.val.length + 1), ∑ l : Fin ((w.val.drop j).length + 1),
        a.coeff (takeW w j) * (b.coeff (takeW (dropW w j) l) * c.coeff (dropW (dropW w j) l))) =
        ∑ q : (Σ j : Fin (w.val.length + 1), Fin (w.val.length - j.val +
            1)), a.coeff (takeW w q.1) *
          (b.coeff (takeW (dropW w q.1) q.2) * c.coeff (dropW (dropW w q.1) q.2)) := by
      rw [Fintype.sum_sigma]; exact Finset.sum_congr rfl fun j _ ↦
        Fintype.sum_equiv (finCongr (by rw [List.length_drop])) _ _ fun _ ↦ rfl
    rw [hL, hR]; refine Fintype.sum_equiv (assocEquiv w.val.length) _ _ fun ⟨k, j⟩ ↦ ?_
    have hjk : j.val ≤ k.val := Nat.lt_succ_iff.mp j.isLt
    have hd : (w.val.drop j.val).drop (k.val - j.val) = w.val.drop k.val := by
      rw [List.drop_drop, Nat.add_sub_cancel' hjk]
    simp only [assocEquiv, Equiv.coe_fn_mk, mul_assoc]
    exact congrArg₂ (· * ·) (congrArg a.coeff (Subtype.ext (List.take_take.trans (by simp [hjk]))))
      (congrArg₂ (· * ·) (congrArg b.coeff (Subtype.ext List.drop_take))
        (congrArg c.coeff (Subtype.ext hd.symm)))

@[simp] lemma coeff_sub {n : ℕ} (a b : ReducedMagnusAlg n) (w : NodupeWord n) :
    (a - b).coeff w = a.coeff w - b.coeff w := by
  rw [sub_eq_add_neg, coeff_add, coeff_neg, sub_eq_add_neg]

private lemma coeff_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → ReducedMagnusAlg n)
    (w : NodupeWord n) : (∑ x ∈ s, f x).coeff w = ∑ x ∈ s, (f x).coeff w := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, coeff_add, ih]

/-- Standard basis element corresponding to a duplicate-free word `w : NodupeWord n`. -/
@[expose] def basis {n : ℕ} (w : NodupeWord n) : ReducedMagnusAlg n where
  coeff u := if u = w then 1 else 0

@[simp] lemma coeff_basis {n : ℕ} (w u : NodupeWord n) :
    (basis w).coeff u = if u = w then 1 else 0 := rfl

@[simp] lemma basis_nil (n : ℕ) : basis (⟨[], List.nodup_nil⟩ : NodupeWord n) = 1 := by
  ext u; simp [Subtype.ext_iff]

/-- Every element of `ReducedMagnusAlg n` expands as the finite sum of its basis coefficients. -/
theorem eq_sum_coeff_smul_basis {n : ℕ} (a : ReducedMagnusAlg n) :
    a = ∑ w : NodupeWord n, a.coeff w • basis w := by
  ext u; rw [coeff_sum, Finset.sum_eq_single u (fun v _ hv ↦ by
    simp only [coeff_zsmul, coeff_basis]; split_ifs with h; exacts [absurd h.symm hv, mul_zero _])
    (by simp)]; simp only [coeff_zsmul, coeff_basis, ↓reduceIte, mul_one]

/-- Product of two basis elements whose underlying lists are disjoint. -/
theorem basis_mul_basis_of_disjoint {n : ℕ} {u v : NodupeWord n} (h : u.val.Disjoint v.val) :
    basis u * basis v =
      basis ⟨u.val ++ v.val, List.nodup_append.mpr ⟨u.property, v.property,
          List.disjoint_iff_ne.mp h⟩⟩ := by
  ext w; rw [coeff_mul, coeff_basis]; by_cases hw : w.val = u.val ++ v.val
  · have hweq : w =
      ⟨u.val ++ v.val, List.nodup_append.mpr ⟨u.property, v.property, List.disjoint_iff_ne.mp h⟩⟩ :=
      Subtype.ext hw
    rw [Finset.sum_eq_single ⟨u.val.length, by rw [hw, List.length_append]; omega⟩ (fun i _ hi ↦ by
      have hne : i.val ≠ u.val.length := fun hlen ↦ hi (Fin.ext hlen)
      simp [show takeW w i ≠ u from fun ht ↦ by
        have hl := congrArg (List.length ∘ Subtype.val) ht
        have hwl : w.val.length = u.val.length + v.val.length := by rw [hw, List.length_append]
        simp only [Function.comp_apply, List.length_take] at hl; omega]) (by simp)]; simp [hweq]
  simp only [show w ≠ ⟨u.val ++ v.val, _⟩ from fun heq ↦ hw (congrArg Subtype.val heq), ↓reduceIte]
  refine Finset.sum_eq_zero fun i _ ↦ ?_; by_cases ht : w.val.take i.val = u.val
  · simp [show dropW w i ≠ v from fun hd ↦ hw (by
      have hd' : w.val.drop i.val = v.val := congrArg Subtype.val hd
      rw [← List.take_append_drop i.val w.val, ht, hd'])]
  simp [show takeW w i ≠ u from fun htu ↦ ht (congrArg Subtype.val htu)]

/-- Product of two basis elements sharing at least one letter vanishes. -/
theorem basis_mul_basis_of_not_disjoint {n : ℕ} {u v : NodupeWord n} (h : ¬ u.val.Disjoint v.val) :
    basis u * basis v = 0 := by
  ext w; rw [coeff_mul, coeff_zero]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases ht : w.val.take i.val = u.val
  · by_cases hd : w.val.drop i.val = v.val
    · exfalso; have hnd : (u.val ++ v.val).Nodup := by
        rw [← ht, ← hd, List.take_append_drop]; exact w.property
      exact h (List.disjoint_iff_ne.mpr (List.nodup_append.mp hnd).2.2)
    simp [show dropW w i ≠ v from fun hdv ↦ hd (congrArg Subtype.val hdv)]
  simp [show takeW w i ≠ u from fun htu ↦ ht (congrArg Subtype.val htu)]

/-- Degree-one basis element `X_i` in `ReducedMagnusAlg n`. -/
@[expose] def var {n : ℕ} (i : Fin n) : ReducedMagnusAlg n := basis ⟨[i], List.nodup_singleton i⟩

@[simp] lemma coeff_var {n : ℕ} (i : Fin n) (u : NodupeWord n) :
    (var i).coeff u = if u.val = [i] then 1 else 0 := by simp [var, Subtype.ext_iff]

/-- Prepending a fresh letter `i ∉ w.1` multiplies `basis w` on the left by `var i`. -/
theorem basis_cons {n : ℕ} (i : Fin n) (w : NodupeWord n) (hi : i ∉ w.val) :
    basis ⟨i :: w.val, List.nodup_cons.mpr ⟨hi, w.property⟩⟩ = var i * basis w :=
  (basis_mul_basis_of_disjoint (u := ⟨[i], List.nodup_singleton i⟩) (v := w) (by simp [hi])).symm

private lemma coeff_var_mul_cons {n : ℕ} (i a : Fin n) (u : List (Fin n)) (hu : (a :: u).Nodup)
    (b : ReducedMagnusAlg n) : (var i * b).coeff ⟨a :: u, hu⟩ =
      if a = i then b.coeff ⟨u, (List.nodup_cons.mp hu).2⟩ else 0 := by
  rw [coeff_mul, Finset.sum_eq_single (1 : Fin ((a :: u).length + 1)) (fun k _ hk ↦ by
    have hk1 : k.val ≠ 1 := fun h ↦ hk (Fin.ext h)
    have hlen : ((a :: u).take k.val).length ≠ 1 := by rw [List.length_take]; simp; omega
    simp [show (a :: u).take k.val ≠ [i] from fun h ↦ hlen (by simp [h])]) (by simp)]
  change (var i).coeff (takeW ⟨a :: u, hu⟩ 1) * b.coeff (dropW ⟨a :: u, hu⟩ 1) = _
  rw [show takeW ⟨a :: u, hu⟩ 1 = ⟨[a], List.nodup_singleton a⟩ from Subtype.ext (by simp),
    show dropW ⟨a :: u, hu⟩ 1 = ⟨u, (List.nodup_cons.mp hu).2⟩ from Subtype.ext (by simp),
    coeff_var]; by_cases hai : a = i <;> simp [hai]
end RingStructure

/-! ### 2. Letter-Support Predicate, Generator Units, and the Reduced Magnus Expansion -/
section MagnusHom
/-- `HasLetter i a` holds when every duplicate-free word appearing with nonzero coefficient in `a`
contains the letter `i`. -/
@[expose] def HasLetter {n : ℕ} (i : Fin n) (a : ReducedMagnusAlg n) : Prop :=
  ∀ w : NodupeWord n, a.coeff w ≠ 0 → i ∈ w.val

lemma hasLetter_zero {n : ℕ} (i : Fin n) : HasLetter i (0 : ReducedMagnusAlg n) := fun _ h ↦ by
  simp at h

lemma hasLetter_var {n : ℕ} (i : Fin n) : HasLetter i (var i) := fun w hw ↦ by
  rw [coeff_var] at hw; split_ifs at hw with h; exacts [by simp [h], False.elim (hw rfl)]

lemma hasLetter_add {n : ℕ} {i : Fin n} {a b : ReducedMagnusAlg n}
    (ha : HasLetter i a) (hb : HasLetter i b) : HasLetter i (a + b) := fun w hw ↦ by
  rw [coeff_add] at hw; by_cases ha0 : a.coeff w = 0; exacts [hb w (by omega), ha w ha0]

lemma hasLetter_neg {n : ℕ} {i : Fin n} {a : ReducedMagnusAlg n} (ha : HasLetter i a) :
    HasLetter i (-a) := fun w hw ↦ ha w (by simpa using hw)

lemma hasLetter_sub {n : ℕ} {i : Fin n} {a b : ReducedMagnusAlg n}
    (ha : HasLetter i a) (hb : HasLetter i b) : HasLetter i (a - b) :=
  hasLetter_add ha (hasLetter_neg hb)

/-- Left-factor letter support propagates to products. -/
theorem hasLetter_mul_left {n : ℕ} {i : Fin n} {a b : ReducedMagnusAlg n} (ha : HasLetter i a) :
    HasLetter i (a * b) := fun w hw ↦ by
  rw [coeff_mul] at hw; obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  exact List.mem_of_mem_take (ha _ (left_ne_zero_of_mul hk))

/-- Right-factor letter support propagates to products. -/
theorem hasLetter_mul_right {n : ℕ} {i : Fin n} {a b : ReducedMagnusAlg n} (hb : HasLetter i b) :
    HasLetter i (a * b) := fun w hw ↦ by
  rw [coeff_mul] at hw; obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  exact List.mem_of_mem_drop (hb _ (right_ne_zero_of_mul hk))

/-- Two elements sharing a guaranteed letter have zero product in `ReducedMagnusAlg n`. -/
theorem mul_eq_zero_of_hasLetter {n : ℕ} {i : Fin n} {a b : ReducedMagnusAlg n}
    (ha : HasLetter i a) (hb : HasLetter i b) : a * b = 0 := by
  ext w; rw [coeff_mul, coeff_zero]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases ha0 : a.coeff (takeW w k) = 0; · simp [ha0]
  by_cases hb0 : b.coeff (dropW w k) = 0; · simp [hb0]
  have hnd : (w.val.take k ++ w.val.drop k).Nodup := by rw [List.take_append_drop]; exact w.property
  exact absurd rfl ((List.nodup_append.mp hnd).2.2 i (ha _ ha0) i (hb _ hb0))

/-- Every generator variable `var i` squares to zero in `ReducedMagnusAlg n`. -/
@[simp] theorem var_mul_var_self {n : ℕ} (i : Fin n) : var i * var i = 0 :=
  mul_eq_zero_of_hasLetter (hasLetter_var i) (hasLetter_var i)

/-- The Magnus generator unit `1 + var i` in `(ReducedMagnusAlg n)ˣ`, with inverse `1 - var i`. -/
@[expose] def genUnit {n : ℕ} (i : Fin n) : (ReducedMagnusAlg n)ˣ where
  val := 1 + var i; inv := 1 - var i
  val_inv := by simp only [add_mul, mul_sub, one_mul, mul_one, var_mul_var_self]; abel
  inv_val := by simp only [sub_mul, mul_add, one_mul, mul_one, var_mul_var_self]; abel

@[simp] lemma val_genUnit {n : ℕ} (i : Fin n) : (genUnit i).val = 1 + var i := rfl

@[simp] lemma inv_genUnit {n : ℕ} (i : Fin n) : ((genUnit i)⁻¹).val = 1 - var i := rfl

/-- Constant-term ring homomorphism `ReducedMagnusAlg n →+* ℤ`. -/
@[expose] def constTerm (n : ℕ) : ReducedMagnusAlg n →+* ℤ where
  toFun a := a.coeff ⟨[], List.nodup_nil⟩
  map_one' := rfl; map_mul' a b := by rw [coeff_mul]; simp
  map_zero' := rfl; map_add' _ _ := rfl

@[simp] lemma constTerm_apply {n : ℕ} (a : ReducedMagnusAlg n) :
    constTerm n a = a.coeff ⟨[], List.nodup_nil⟩ := rfl
end MagnusHom
end ReducedMagnusAlg

namespace ReducedFreeGroup
open ReducedMagnusAlg
/-- Milnor's reduced Magnus expansion `ReducedFreeGroup n →* (ReducedMagnusAlg n)ˣ`, sending
each generator `of i` to `1 + var i`. -/
def magnusHom (n : ℕ) : ReducedFreeGroup n →* (ReducedMagnusAlg n)ˣ :=
  lift genUnit fun i w ↦ by
    set u := FreeGroup.lift genUnit w
    have hmul : u.val * (u⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have h12 : (u * genUnit i * u⁻¹).val - 1 = u.val * var i * (u⁻¹).val := by
      rw [Units.val_mul, Units.val_mul, val_genUnit, mul_add, add_mul, mul_one, hmul]; abel
    have ha : HasLetter i ((u * genUnit i * u⁻¹).val - 1) :=
      h12 ▸ hasLetter_mul_left (hasLetter_mul_right (hasLetter_var i))
    have h0a := mul_eq_zero_of_hasLetter ha (hasLetter_var i)
    have h0b := mul_eq_zero_of_hasLetter (hasLetter_var i) ha
    apply Units.ext; set v := u * genUnit i * u⁻¹
    rw [Units.val_mul v (genUnit i), Units.val_mul (genUnit i) v,
      show v.val = 1 + (v.val - 1) by abel, show (genUnit i).val = 1 + var i from rfl]
    simp only [add_mul, mul_add, one_mul, mul_one, h0a, h0b]; abel

/-- Evaluating `magnusHom n` on the generator `of i` gives `genUnit i`. -/
@[simp, grind =] theorem magnusHom_of {n : ℕ} (i : Fin n) : magnusHom n (of i) = genUnit i := by
  rw [magnusHom, lift_of]

/-- Every reduced Magnus image has constant term `1`. -/
@[grind =] theorem constTerm_magnusHom {n : ℕ} (g : ReducedFreeGroup n) :
    constTerm n (magnusHom n g).val = 1 := by
  have h : (Units.map (constTerm n).toMonoidHom).comp (magnusHom n) = 1 := by
    apply hom_ext; intro i; apply Units.ext; simp
  exact congrArg Units.val (DFunLike.congr_fun h g)

/-! ### 3. Milnor's Injectivity Theorem -/
section Injectivity
private noncomputable def evalWord {m n : ℕ} (f : Fin m → ReducedMagnusAlg n) :
    List (Fin m) → ReducedMagnusAlg n
  | [] => 1 | a :: t => f a * evalWord f t

private lemma evalWord_append {m n : ℕ} (f : Fin m → ReducedMagnusAlg n) (l₁ l₂ : List (Fin m)) :
    evalWord f (l₁ ++ l₂) = evalWord f l₁ * evalWord f l₂ := by
  induction l₁ with | nil => simp [evalWord] | cons a t ih => simp [evalWord, ih, mul_assoc]

private lemma hasLetter_evalWord {m n : ℕ} {ι : Fin m → Fin n} {f : Fin m → ReducedMagnusAlg n}
    (hf : ∀ k, HasLetter (ι k) (f k)) {l : List (Fin m)} {k : Fin m} (hk : k ∈ l) :
    HasLetter (ι k) (evalWord f l) := by
  induction l with | nil => simp at hk | cons a t ih =>
    rcases List.mem_cons.mp hk with rfl | hkt
    exacts [hasLetter_mul_left (hf k), hasLetter_mul_right (ih hkt)]

private noncomputable def liftAlg {m n : ℕ} (ι : Fin m → Fin n) (f : Fin m → ReducedMagnusAlg n)
    (hf : ∀ k, HasLetter (ι k) (f k)) : ReducedMagnusAlg m →+* ReducedMagnusAlg n :=
  let F : ReducedMagnusAlg m →+ ReducedMagnusAlg n :=
    { toFun := fun a ↦ ∑ w : NodupeWord m, a.coeff w • evalWord f w.val
      map_zero' := by simp
      map_add' := fun a b ↦ by simp [coeff_add, add_smul, Finset.sum_add_distrib] }
  have hF : ∀ w : NodupeWord m, F (basis w) = evalWord f w.val := fun w ↦ by
    change (∑ u : NodupeWord m, (basis w).coeff u • evalWord f u.val) = _
    rw [Finset.sum_eq_single w (fun u _ hu ↦ by simp [hu]) (by simp)]; simp
  { toFun := F, map_zero' := F.map_zero', map_add' := F.map_add'
    map_one' := by rw [← basis_nil m, hF]; simp [evalWord]
    map_mul' := fun a b ↦ by
      have hmul : ∀ u v : NodupeWord m, F (basis u * basis v) =
          evalWord f u.val * evalWord f v.val :=
        fun u v ↦ by
          by_cases h : u.val.Disjoint v.val
          · rw [basis_mul_basis_of_disjoint h, hF, evalWord_append]
          rw [basis_mul_basis_of_not_disjoint h, map_zero, List.disjoint_left] at *; push Not at h
          obtain ⟨k, hk₁, hk₂⟩ := h
          exact (mul_eq_zero_of_hasLetter (hasLetter_evalWord hf hk₁)
            (hasLetter_evalWord hf hk₂)).symm
      conv_lhs => rw [eq_sum_coeff_smul_basis a, eq_sum_coeff_smul_basis b]
      rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, smul_mul_smul_comm, map_sum, map_zsmul, hmul]
      conv_rhs => rw [eq_sum_coeff_smul_basis a, eq_sum_coeff_smul_basis b]
      simp_rw [map_sum, map_zsmul, hF, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm] }

private lemma liftAlg_basis {m n : ℕ} {ι : Fin m → Fin n} {f : Fin m → ReducedMagnusAlg n}
    (hf : ∀ k, HasLetter (ι k) (f k)) (w : NodupeWord m) :
    liftAlg ι f hf (basis w) = evalWord f w.val := by
  change (∑ u : NodupeWord m, (basis w).coeff u • evalWord f u.val) = evalWord f w.val
  rw [Finset.sum_eq_single w (fun u _ hu ↦ by simp [hu]) (by simp)]; simp

private lemma liftAlg_var {m n : ℕ} {ι : Fin m → Fin n} {f : Fin m → ReducedMagnusAlg n}
    (hf : ∀ k, HasLetter (ι k) (f k)) (k : Fin m) : liftAlg ι f hf (var k) = f k := by
  simpa [var, evalWord] using liftAlg_basis hf ⟨[k], List.nodup_singleton k⟩

private def comapAlg {m n : ℕ} (f : Fin m → Fin n) (hf : Function.Injective f) :
    ReducedMagnusAlg n →+* ReducedMagnusAlg m where
  toFun a := ⟨fun u ↦ a.coeff ⟨u.val.map f, u.property.map hf⟩⟩
  map_one' := by ext; simp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
  map_mul' a b := by
    ext u; simp only [coeff_mul]
    exact Fintype.sum_equiv (finCongr (by simp : (u.val.map f).length + 1 = u.val.length + 1)) _ _
      fun i ↦ congrArg₂ (· * ·) (congrArg a.coeff (Subtype.ext List.map_take.symm))
        (congrArg b.coeff (Subtype.ext List.map_drop.symm))

private lemma killLastAlg_magnusHom (m : ℕ) (g : ReducedFreeGroup (m + 1)) :
    comapAlg Fin.castSucc (Fin.castSucc_injective m) (magnusHom (m + 1) g).val =
      (magnusHom m (killLast m g)).val := by
  have h : (Units.map (comapAlg Fin.castSucc (Fin.castSucc_injective m)).toMonoidHom).comp
      (magnusHom (m + 1)) = (magnusHom m).comp (killLast m) := by
    apply hom_ext; intro j; apply Units.ext; ext u; refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [MonoidHom.comp_apply, Units.coe_map, RingHom.toMonoidHom_eq_coe,
        MonoidHom.coe_ofClass, magnusHom_of, val_genUnit, killLast_of_last, map_one, Units.val_one]
      change (1 + var (Fin.last m)).coeff ⟨u.val.map Fin.castSucc, _⟩ = _
      simp [show u.val.map Fin.castSucc ≠ [Fin.last m] from fun h ↦ by
        obtain ⟨k, _, hk⟩ := List.mem_map.mp (h ▸ List.mem_cons_self)
        exact Fin.castSucc_ne_last k hk]
    · simp only [MonoidHom.comp_apply, Units.coe_map, RingHom.toMonoidHom_eq_coe,
        MonoidHom.coe_ofClass, magnusHom_of, val_genUnit, killLast_of_castSucc]
      change (1 + var i.castSucc).coeff ⟨u.val.map Fin.castSucc, _⟩ = (1 + var i).coeff u
      simp [show u.val.map Fin.castSucc = [i.castSucc] ↔ u.val = [i] from
        ⟨fun h ↦ List.map_injective_iff.mpr (Fin.castSucc_injective m) (by simpa using h),
          fun h ↦ by simp [h]⟩]
  exact congrArg Units.val (DFunLike.congr_fun h g)

private noncomputable def delta {m : ℕ} (k : ReducedFreeGroup (m + 1)) :
    ReducedMagnusAlg (m + 1) := (magnusHom (m + 1) k).val - 1

private lemma delta_mul_of_hasLetter {m : ℕ} {x y : ReducedFreeGroup (m + 1)}
    (hx : HasLetter (Fin.last m) (delta x)) (hy : HasLetter (Fin.last m) (delta y)) :
    delta (x * y) = delta x + delta y := by
  have h0 := mul_eq_zero_of_hasLetter hx hy
  rw [delta, map_mul, Units.val_mul, show (magnusHom (m + 1) x).val = 1 + delta x by simp [delta],
    show (magnusHom (m + 1) y).val = 1 + delta y by simp [delta]]
  simp only [add_mul, mul_add, one_mul, mul_one, h0]; abel

private lemma hasLetter_delta {m : ℕ} {k : ReducedFreeGroup (m + 1)}
    (hk : k ∈ (killLast m).ker) : HasLetter (Fin.last m) (delta k) := by
  rw [ker_killLast_eq_normalClosure] at hk
  refine Subgroup.closure_induction (fun x hx ↦ ?_) (by simp [delta, hasLetter_zero])
    (fun x y _ _ ihx ihy ↦ by rw [delta_mul_of_hasLetter ihx ihy]; exact hasLetter_add ihx ihy)
    (fun x _ ihx ↦ ?_) hk
  · obtain ⟨z, hz, hzx⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    rw [Set.mem_singleton_iff] at hz; subst hz; obtain ⟨u, rfl⟩ := isConj_iff.mp hzx
    have hmul : (magnusHom (m + 1) u).val * ((magnusHom (m + 1) u)⁻¹).val = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [show delta (u * of (Fin.last m) * u⁻¹) =
        (magnusHom (m + 1) u).val * var (Fin.last m) * ((magnusHom (m + 1) u)⁻¹).val by
      rw [delta, map_mul, map_mul, map_inv, magnusHom_of, Units.val_mul, Units.val_mul,
        val_genUnit, mul_add, add_mul, mul_one, hmul]; abel]
    exact hasLetter_mul_left (hasLetter_mul_right (hasLetter_var (Fin.last m)))
  · have hmul : (1 + delta x) * (1 - delta x) = 1 := by
      simp [mul_sub, add_mul, mul_eq_zero_of_hasLetter ihx ihx]
    have hinv : ((magnusHom (m + 1) x)⁻¹).val = 1 - delta x := by
      have hv := congrArg (· * (1 - delta x)) (by rw [← Units.val_mul, inv_mul_cancel,
        Units.val_one] : ((magnusHom (m + 1) x)⁻¹).val * (magnusHom (m + 1) x).val = 1)
      rwa [show (magnusHom (m + 1) x).val = 1 + delta x by simp [delta], mul_assoc, hmul, mul_one,
        one_mul] at hv
    rw [show delta x⁻¹ = -delta x by rw [delta, map_inv, hinv]; abel]; exact hasLetter_neg ihx

private lemma delta_mul {m : ℕ} {k₁ k₂ : ReducedFreeGroup (m + 1)}
    (h₁ : k₁ ∈ (killLast m).ker) (h₂ : k₂ ∈ (killLast m).ker) :
    delta (k₁ * k₂) = delta k₁ + delta k₂ :=
  delta_mul_of_hasLetter (hasLetter_delta h₁) (hasLetter_delta h₂)

private lemma delta_inv {m : ℕ} {k : ReducedFreeGroup (m + 1)} (hk : k ∈ (killLast m).ker) :
    delta k⁻¹ = -delta k := by
  have h := delta_mul (Subgroup.inv_mem _ hk) hk
  rw [inv_mul_cancel, show delta (1 : ReducedFreeGroup (m + 1)) = 0 by simp [delta]] at h
  exact eq_neg_of_add_eq_zero_left h.symm

private lemma delta_zpow {m : ℕ} {k : ReducedFreeGroup (m + 1)} (hk : k ∈ (killLast m).ker)
    (z : ℤ) : delta (k ^ z) = z • delta k := by
  have hnat : ∀ n : ℕ, delta (k ^ n) = (n : ℤ) • delta k := fun n ↦ by
    induction n with | zero => simp [delta] | succ n ih =>
      rw [pow_succ, delta_mul (Subgroup.pow_mem _ hk n) hk, ih]; push_cast; rw [add_smul, one_smul]
  cases z with | ofNat n => exact hnat n | negSucc n =>
    rw [zpow_negSucc, delta_inv (Subgroup.pow_mem _ hk (n + 1)), hnat (n + 1), Int.negSucc_eq]
    push_cast; rw [neg_smul]

private lemma castSucc_append_last_nodup {m : ℕ} (u : NodupeWord m) :
    (u.val.map Fin.castSucc ++ [Fin.last m]).Nodup := by
  refine List.nodup_append.mpr ⟨u.property.map
      (Fin.castSucc_injective m), List.nodup_singleton _, ?_⟩
  intro x hx₁ y hy hxy; subst hxy; rw [List.mem_singleton] at hy; subst hy
  obtain ⟨k, _, hk⟩ := List.mem_map.mp hx₁; exact Fin.castSucc_ne_last k hk

private def projEnd (m : ℕ) : ReducedMagnusAlg (m + 1) →+ ReducedMagnusAlg m where
  toFun b := ⟨fun u ↦ b.coeff ⟨u.val.map Fin.castSucc ++ [Fin.last m], castSucc_append_last_nodup
      u⟩⟩
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

private lemma projEnd_mul_var_castSucc {m : ℕ} (b : ReducedMagnusAlg (m + 1)) (i : Fin m) :
    projEnd m (b * var i.castSucc) = 0 := by
  ext v; let wv : NodupeWord (m + 1) :=
    ⟨v.val.map Fin.castSucc ++ [Fin.last m], castSucc_append_last_nodup v⟩
  change (b * var i.castSucc).coeff wv = 0; rw [coeff_mul]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hne : dropW wv j.val ≠ ⟨[i.castSucc], List.nodup_singleton _⟩ := fun h ↦ by
    have heq : wv.val.drop j.val = [i.castSucc] := congrArg Subtype.val h
    by_cases hj : j.val ≤ (v.val.map Fin.castSucc).length
    · have hm : Fin.last m ∈ [i.castSucc] := by
        rw [← heq]; simp [wv, List.drop_append_of_le_length hj]
      exact Fin.castSucc_ne_last i (List.mem_singleton.mp hm).symm
    · have hjl : wv.val.length ≤ j.val := by
        simp only [wv, List.length_append, List.length_map, List.length_singleton] at hj ⊢; omega
      rw [List.drop_eq_nil_of_le hjl] at heq; simp at heq
  simp [var, hne]

private lemma projEnd_var_castSucc_mul {m : ℕ} (i : Fin m) (b : ReducedMagnusAlg (m + 1)) :
    projEnd m (var i.castSucc * b) = var i * projEnd m b := by
  ext ⟨vl, hvl⟩; cases vl with
  | nil =>
    change (var i.castSucc * b).coeff ⟨[Fin.last m], List.nodup_singleton _⟩ = _
    rw [coeff_var_mul_cons, ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Fin.castSucc_ne_last i)]
    simp [coeff_mul]
  | cons a u =>
    have hu := castSucc_append_last_nodup ⟨a :: u, hvl⟩
    change (var i.castSucc * b).coeff ⟨a.castSucc :: (u.map Fin.castSucc ++ [Fin.last m]), hu⟩ = _
    rw [coeff_var_mul_cons, coeff_var_mul_cons]
    by_cases hai : a = i; · subst hai; simp [projEnd]
    · simp [hai, Fin.castSucc_inj]

private lemma projEnd_delta_conj {m : ℕ} (w : ReducedFreeGroup m)
    {k : ReducedFreeGroup (m + 1)} (hk : k ∈ (killLast m).ker) :
    projEnd m (delta (castSucc m w * k * (castSucc m w)⁻¹)) =
      (magnusHom m w).val * projEnd m (delta k) := by
  have hstep : ∀ (k' : ReducedFreeGroup (m + 1)) (i : Fin m) (s : ℤ) (g : ReducedFreeGroup (m + 1)),
      (magnusHom (m + 1) g).val = 1 + s • var i.castSucc →
      ((magnusHom (m + 1) g)⁻¹).val = 1 - s • var i.castSucc →
      projEnd m (delta (g * k' * g⁻¹)) = (1 + s • var i) * projEnd m (delta k') := by
    intro k' i s g hg hginv
    have h1 : (1 + s • var i.castSucc) * (1 - s • var i.castSucc) =
        (1 : ReducedMagnusAlg (m + 1)) := by
      simp only [add_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
        var_mul_var_self, smul_zero, add_zero, add_sub_cancel_right]
    have hδ : delta (g * k' * g⁻¹) =
        (1 + s • var i.castSucc) * delta k' * (1 - s • var i.castSucc) := by
      rw [delta, map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, hg, hginv,
        show (1 + s • var i.castSucc) * (magnusHom (m + 1) k').val * (1 - s • var i.castSucc) - 1 =
          (1 + s • var i.castSucc) * delta k' * (1 - s • var i.castSucc) +
            ((1 + s • var i.castSucc) * (1 - s • var i.castSucc) - 1) by
          simp only [delta, mul_sub, sub_mul, mul_one]; abel, h1, sub_self, add_zero]
    have hR : ∀ x, projEnd m (x * (1 - s • var i.castSucc)) = projEnd m x := fun x ↦ by
      rw [mul_sub, mul_one, mul_smul_comm, map_sub, map_zsmul, projEnd_mul_var_castSucc, smul_zero,
        sub_zero]
    rw [hδ, hR, add_mul, one_mul, smul_mul_assoc, map_add, map_zsmul, projEnd_var_castSucc_mul,
      ← smul_mul_assoc, add_mul (1 : ReducedMagnusAlg m), one_mul]
  induction w using ReducedFreeGroup.induction_on with | h z =>
  induction z using FreeGroup.induction_on generalizing k with
  | one => simp
  | mul z₁ z₂ ih₁ ih₂ =>
    have hk₂ : castSucc m (mk m z₂) * k * (castSucc m (mk m z₂))⁻¹ ∈ (killLast m).ker :=
      (MonoidHom.normal_ker _).conj_mem k hk _
    rw [show castSucc m (mk m (z₁ * z₂)) * k * (castSucc m (mk m (z₁ * z₂)))⁻¹ =
      castSucc m (mk m z₁) * (castSucc m (mk m z₂) * k * (castSucc m (mk m z₂))⁻¹) *
        (castSucc m (mk m z₁))⁻¹ by simp only [map_mul, mul_inv_rev, mul_assoc],
      ih₁ hk₂, ih₂ hk]; simp only [map_mul, Units.val_mul, mul_assoc]
  | of i =>
    change projEnd m (delta (of i.castSucc * k * (of i.castSucc)⁻¹)) =
      (magnusHom m (of i)).val * projEnd m (delta k)
    rw [hstep k i 1 (of i.castSucc) (by simp) (by simp)]; simp
  | inv_of i =>
    change projEnd m (delta ((of i.castSucc)⁻¹ * k * ((of i.castSucc)⁻¹)⁻¹)) =
      (magnusHom m (of i)⁻¹).val * projEnd m (delta k)
    rw [hstep k i (-1) (of i.castSucc)⁻¹ (by simp [sub_eq_add_neg])
      (by simp [sub_eq_add_neg])]; simp [sub_eq_add_neg]

private def commList {m : ℕ} : List (Fin m) → ReducedFreeGroup (m + 1)
  | [] => of (Fin.last m) | i :: t => ⁅of i.castSucc, commList t⁆

private lemma commList_mem_ker {m : ℕ} (l : List (Fin m)) : commList l ∈ (killLast m).ker := by
  induction l with | nil => simp [commList, MonoidHom.mem_ker] | cons i t ih =>
    rw [commList, commutatorElement_def]
    exact Subgroup.mul_mem _ ((MonoidHom.normal_ker (killLast m)).conj_mem (commList t) ih _)
      (Subgroup.inv_mem _ ih)

private lemma projEnd_delta_commList {m : ℕ} (u : NodupeWord m) :
    projEnd m (delta (commList u.val)) = basis u := by
  rcases u with ⟨l, hl⟩; induction l with
  | nil =>
    ext v; simp only [commList, delta, magnusHom_of, val_genUnit, add_sub_cancel_left]
    change (var (Fin.last m)).coeff ⟨v.val.map Fin.castSucc ++ [Fin.last m], _⟩ =
      (basis ⟨[], List.nodup_nil⟩).coeff v
    simp only [coeff_var, coeff_basis, Subtype.ext_iff]
    by_cases hv : v.val = []; · simp [hv]
    simp [hv, show v.val.map Fin.castSucc ++ [Fin.last m] ≠ [Fin.last m] from fun h ↦ by
      have hl := congrArg List.length h
      simp only [List.length_append, List.length_map, List.length_singleton] at hl
      exact hv (List.eq_nil_of_length_eq_zero (by omega))]
  | cons i t ih =>
    have hit := (List.nodup_cons.mp hl).1; have ht := (List.nodup_cons.mp hl).2
    have hmem := commList_mem_ker t
    rw [show commList (i :: t) = (castSucc m (of i) * commList t * (castSucc m (of i))⁻¹) *
        (commList t)⁻¹ by simp [commList, commutatorElement_def, mul_assoc],
      delta_mul ((MonoidHom.normal_ker (killLast m)).conj_mem (commList t) hmem _)
        (Subgroup.inv_mem _ hmem), map_add, delta_inv hmem, map_neg,
      projEnd_delta_conj (of i) hmem, ih ht, magnusHom_of, val_genUnit, add_mul, one_mul,
      show basis ⟨t, ht⟩ + var i * basis ⟨t, ht⟩ + -basis ⟨t, ht⟩ = var i * basis ⟨t, ht⟩ by abel,
      ← basis_cons i ⟨t, ht⟩ hit]

private instance instCommGroupKerKillLast (m : ℕ) : CommGroup (killLast m).ker where
  mul_comm a b := Subtype.ext (commute_of_mem_ker_killLast a.property b.property).eq

private noncomputable def commAlpha (m : ℕ) : ReducedMagnusAlg m → (killLast m).ker :=
  fun a ↦ ∏ u : NodupeWord m, (⟨commList u.val, commList_mem_ker u.val⟩ :
      (killLast m).ker) ^ a.coeff u

private lemma projEnd_delta_commAlpha (m : ℕ) (a : ReducedMagnusAlg m) :
    projEnd m (delta (commAlpha m a).val) = a := by
  have hprod : ∀ (s : Finset (NodupeWord m)) (f : NodupeWord m → (killLast m).ker),
      delta (∏ u ∈ s, f u).val = ∑ u ∈ s, delta (f u).val := fun s f ↦ by
    classical
    induction s using Finset.induction_on with | empty => simp [delta] | insert u s hu ih =>
      rw [Finset.prod_insert hu, Finset.sum_insert hu, Subgroup.coe_mul,
        delta_mul (f u).property (∏ v ∈ s, f v).property, ih]
  rw [commAlpha, hprod, map_sum]; conv_rhs => rw [eq_sum_coeff_smul_basis a]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [SubgroupClass.coe_zpow, delta_zpow
      (commList_mem_ker u.val), map_zsmul, projEnd_delta_commList]

private lemma commute_conj_commutator_self {n : ℕ} (i : Fin n) (g k : ReducedFreeGroup n) :
    Commute (of i) (g * ⁅of i, k⁆ * g⁻¹) := by
  rw [show g * ⁅of i, k⁆ * g⁻¹ = (g * of i * g⁻¹) * ((g * k) * of i * (g * k)⁻¹)⁻¹ by
    rw [commutatorElement_def]; group]
  exact ((commute_conj_of i g).symm).mul_right ((commute_conj_of i (g * k)).symm.inv_right)

private lemma commute_of_mem_commList {m : ℕ} (i : Fin m) {l : List (Fin m)} (hi : i ∈ l) :
    ∀ g : ReducedFreeGroup (m + 1), Commute (of i.castSucc) (g * commList l * g⁻¹) := by
  induction l with | nil => simp at hi | cons a t ih =>
    intro g; rcases List.mem_cons.mp hi with rfl | hit
    · exact commute_conj_commutator_self i.castSucc g (commList t)
    · rw [show g * commList (a :: t) * g⁻¹ =
        ((g * of a.castSucc) * commList t * (g * of a.castSucc)⁻¹) * (g * commList t * g⁻¹)⁻¹ by
        rw [commList, commutatorElement_def]; group]
      exact (ih hit (g * of a.castSucc)).mul_right ((ih hit g).inv_right)

private lemma commAlpha_surjective (m : ℕ) : Function.Surjective (commAlpha m) := by
  intro ⟨k, hk⟩
  let c : NodupeWord m → (killLast m).ker := fun u ↦ ⟨commList u.val, commList_mem_ker u.val⟩
  have hadd : ∀ a b, commAlpha m (a + b) = commAlpha m a * commAlpha m b := fun a b ↦ by
    simp only [commAlpha, coeff_add, zpow_add, Finset.prod_mul_distrib]
  have hzero : commAlpha m 0 = 1 := by simp [commAlpha]
  let S : Subgroup (ReducedFreeGroup (m + 1)) := Subgroup.map (killLast m).ker.subtype
    { carrier := Set.range (commAlpha m), one_mem' := ⟨0, hzero⟩
      mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, hadd a b⟩
      inv_mem' := by
        rintro _ ⟨a, rfl⟩
        exact ⟨-a, eq_inv_of_mul_eq_one_left (by rw [← hadd, neg_add_cancel, hzero])⟩ }
  have hcomm : ∀ u : NodupeWord m, commList u.val ∈ S := fun u ↦ Subgroup.mem_map.mpr
    ⟨c u, ⟨basis u, by simp only [commAlpha]; rw [Finset.prod_eq_single u (fun v _ hv ↦ by
      simp [hv]) (by simp)]; simp [c]⟩, rfl⟩
  have hpos : ∀ (i : Fin m) {y : ReducedFreeGroup (m + 1)}, y ∈ S →
      of i.castSucc * y * (of i.castSucc)⁻¹ ∈ S := by
    intro i y hy; obtain ⟨⟨_, _⟩, ⟨a, ha⟩, rfl⟩ := Subgroup.mem_map.mp hy; rw [← ha]
    have hgen : ∀ u : NodupeWord m,
        of i.castSucc * commList u.val * (of i.castSucc)⁻¹ ∈ S := fun u ↦ by
      by_cases hi : i ∈ u.val
      · have hc := commute_of_mem_commList i hi 1; simp only [one_mul, inv_one, mul_one] at hc
        rw [hc.eq, mul_inv_cancel_right]; exact hcomm u
      rw [show of i.castSucc * commList u.val * (of i.castSucc)⁻¹ =
        commList (⟨i :: u.val, List.nodup_cons.mpr ⟨hi, u.property⟩⟩ : NodupeWord m).val *
            commList u.val by
        simp [commList, commutatorElement_def]]
      exact S.mul_mem (hcomm _) (hcomm u)
    have hprod : ∀ s : Finset (NodupeWord m),
        of i.castSucc * (∏ u ∈ s, c u ^ a.coeff u).val * (of i.castSucc)⁻¹ ∈ S := fun s ↦ by
      classical
      induction s using Finset.induction_on with | empty => simp | insert u s hu ih =>
        rw [Finset.prod_insert hu, Subgroup.coe_mul, SubgroupClass.coe_zpow,
          show of i.castSucc * ((c u).val ^ a.coeff u * (∏ v ∈ s, c v ^ a.coeff v).val) *
            (of i.castSucc)⁻¹ = (of i.castSucc * (c u).val * (of i.castSucc)⁻¹) ^ a.coeff u *
              (of i.castSucc * (∏ v ∈ s, c v ^ a.coeff v).val * (of i.castSucc)⁻¹) by
          rw [conj_zpow]; group]
        exact S.mul_mem (S.zpow_mem (hgen u) _) ih
    simpa [commAlpha] using hprod Finset.univ
  have hlast : ∀ {y : ReducedFreeGroup (m + 1)}, y ∈ S → Commute (of (Fin.last m)) y := by
    rintro y hy; obtain ⟨⟨_, hy0⟩, _, rfl⟩ := Subgroup.mem_map.mp hy
    exact commute_of_mem_ker_killLast (by simp [MonoidHom.mem_ker]) hy0
  have hS_norm : S.Normal := ⟨fun x hx g ↦ by
    induction g using ReducedFreeGroup.induction_on with | h w =>
    suffices ∀ z, ∀ y ∈ S, mk (m + 1) z * y * (mk (m + 1) z)⁻¹ ∈ S from this w x hx
    intro z; induction z using FreeGroup.induction_on with
    | one => intro y hy; simpa using hy
    | mul _ _ ih₁ ih₂ =>
      intro y hy; rw [map_mul, mul_inv_rev]; simpa [mul_assoc] using ih₁ _ (ih₂ y hy)
    | of j =>
      intro y hy; refine Fin.lastCases ?_ (fun i ↦ hpos i hy) j
      change of (Fin.last m) * y * (of (Fin.last m))⁻¹ ∈ S
      rw [(hlast hy).eq, mul_inv_cancel_right]; exact hy
    | inv_of j =>
      intro y hy; rw [map_inv, inv_inv]; refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · change (of (Fin.last m))⁻¹ * y * of (Fin.last m) ∈ S
        rw [mul_assoc, ← (hlast hy).eq, inv_mul_cancel_left]; exact hy
      have h1 : of i.castSucc * y * (of i.castSucc)⁻¹ * y⁻¹ =
          y * (of i.castSucc)⁻¹ * y⁻¹ * of i.castSucc := by
        simpa [commutatorElement_def, mul_assoc] using
          congrArg ((of i.castSucc)⁻¹ * ·) (commute_conj_commutator_self i.castSucc 1 y).eq
      change (of i.castSucc)⁻¹ * y * of i.castSucc ∈ S
      rw [show (of i.castSucc)⁻¹ * y * of i.castSucc =
        y * (of i.castSucc * y * (of i.castSucc)⁻¹)⁻¹ * y by
        simpa [mul_assoc] using (congrArg (·⁻¹ * y) h1).symm]
      exact S.mul_mem (S.mul_mem hy (S.inv_mem (hpos i hy))) hy⟩
  have hle : (killLast m).ker ≤ S := by
    rw [ker_killLast_eq_normalClosure]
    exact Subgroup.normalClosure_le_normal (by rintro _ rfl; exact hcomm ⟨[], List.nodup_nil⟩)
  obtain ⟨⟨y, _⟩, ⟨a, ha⟩, hyk⟩ := Subgroup.mem_map.mp (hle hk)
  exact ⟨a, by rw [ha]; exact Subtype.ext hyk⟩

/-- **Milnor's Injectivity Theorem**: the reduced Magnus expansion `magnusHom n` is injective
for every `n : ℕ`. -/
theorem magnusHom_injective (n : ℕ) : Function.Injective (magnusHom n) := by
  induction n with
  | zero => have := subsingleton_zero; exact Function.injective_of_subsingleton (magnusHom 0)
  | succ m ih =>
    rw [injective_iff_map_eq_one]; intro g hg
    have hg_ker : g ∈ (killLast m).ker := by
      rw [MonoidHom.mem_ker]; refine (map_eq_one_iff (magnusHom m) ih).mp (Units.ext ?_)
      rw [← killLastAlg_magnusHom, hg, Units.val_one, map_one, Units.val_one]
    obtain ⟨a, ha⟩ := commAlpha_surjective m ⟨g, hg_ker⟩
    have ha0 : a = 0 := by
      calc a = projEnd m (delta (commAlpha m a).val) := (projEnd_delta_commAlpha m a).symm
        _ = projEnd m (delta g) := by rw [ha]
        _ = 0 := by simp [delta, hg]
    rw [ha0, show commAlpha m 0 = 1 by simp [commAlpha]] at ha; exact congrArg Subtype.val ha.symm
end Injectivity

/-! ### 4. Torsion-Freeness, Centralizer Rigidity, and Non-Vacuity Witnesses -/
section Corollaries
private def HasMinLength {n : ℕ} (d : ℕ) (a : ReducedMagnusAlg n) : Prop :=
  ∀ w : NodupeWord n, a.coeff w ≠ 0 → d ≤ w.val.length

private lemma hasMinLength_add {n d : ℕ} {a b : ReducedMagnusAlg n}
    (ha : HasMinLength d a) (hb : HasMinLength d b) : HasMinLength d (a + b) := fun w hw ↦ by
  rw [coeff_add] at hw; by_cases ha0 : a.coeff w = 0; exacts [hb w (by omega), ha w ha0]

private lemma hasMinLength_mul {n d₁ d₂ : ℕ} {a b : ReducedMagnusAlg n}
    (ha : HasMinLength d₁ a) (hb : HasMinLength d₂ b) : HasMinLength (d₁ + d₂) (a * b) := by
  intro w hw; rw [coeff_mul] at hw; obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  have h1 := ha _ (left_ne_zero_of_mul hk); have h2 := hb _ (right_ne_zero_of_mul hk)
  simp only [List.length_take, List.length_drop] at h1 h2; omega

private lemma augUnits_pow_ne_one {n : ℕ} {u : (ReducedMagnusAlg n)ˣ}
    (hconst : constTerm n u.val = 1) (hu : u ≠ 1) {k : ℕ} (hk : k ≠ 0) : u ^ k ≠ 1 := by
  set a : ReducedMagnusAlg n := u.val - 1
  have ha0 : a ≠ 0 := fun h ↦ hu (Units.ext (by simpa [a, sub_eq_zero] using h))
  have hne : (Finset.univ.filter fun w : NodupeWord n ↦ a.coeff w ≠ 0).Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    exact ha0 (by ext w; by_contra hw; exact h (Finset.mem_univ w) hw)
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ :=
    (Finset.univ.filter fun w : NodupeWord n ↦ a.coeff w ≠ 0).exists_min_image
      (fun w ↦ w.val.length) hne
  have hw₀_ne : a.coeff w₀ ≠ 0 := (Finset.mem_filter.mp hw₀_mem).2; set d := w₀.val.length
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have hnil : w₀ = ⟨[], List.nodup_nil⟩ := Subtype.ext (List.eq_nil_of_length_eq_zero (by omega))
    rw [hnil] at hw₀_ne; exact hw₀_ne (by simp [a, ← constTerm_apply, hconst])
  have had : HasMinLength d a := fun w hw ↦
    hw₀_min w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)
  have hpow : ∀ m : ℕ, m ≠ 0 → ∃ r : ReducedMagnusAlg n,
      (u ^ m).val = 1 + (m : ℤ) • a + r ∧ HasMinLength (d + 1) r := by
    intro m hm; induction m with | zero => contradiction | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm0; · exact ⟨0, by simp [a], fun _ hw ↦ by simp at hw⟩
      obtain ⟨r, hr_eq, hr_min⟩ := ih hm0
      refine ⟨a * ((m : ℤ) • a + r) + r, ?_, hasMinLength_add (fun w hw ↦ le_trans (by omega)
        (hasMinLength_mul had (hasMinLength_add
          (fun u hu ↦ had u (right_ne_zero_of_mul (by rwa [coeff_zsmul] at hu)))
          (fun u hu ↦ le_trans (by omega) (hr_min u hu))) w hw)) hr_min⟩
      rw [pow_succ', Units.val_mul, show u.val = 1 + a by simp [a], hr_eq]
      simp only [add_mul, mul_add, one_mul, mul_one, Nat.cast_add, Nat.cast_one, add_smul,
        one_smul]; abel
  obtain ⟨r, hr_eq, hr_min⟩ := hpow k hk
  intro h1; have hc := congrArg (fun x : (ReducedMagnusAlg n)ˣ ↦ x.val.coeff w₀) h1
  rw [hr_eq, Units.val_one, coeff_add, coeff_add, coeff_one, coeff_zsmul] at hc
  have hr0 : r.coeff w₀ = 0 := by by_contra hne0; have := hr_min w₀ hne0; omega
  have h10 : w₀.val ≠ [] := fun h ↦ by
    have hlen : w₀.val.length = 0 := by simp [h]
    change 1 ≤ w₀.val.length at hd_pos; omega
  simp only [h10, ↓reduceIte, zero_add, hr0, add_zero] at hc
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hk) hw₀_ne hc

/-- `ReducedFreeGroup n` is torsion-free for every `n : ℕ`. -/
theorem isMulTorsionFree (n : ℕ) : IsMulTorsionFree (ReducedFreeGroup n) where
  eq_of_pow_eq_pow_of_commute k hk a b hab hpow := by
    have hmul : (a * b⁻¹) ^ k = 1 := by rw [hab.inv_right.mul_pow, inv_pow, hpow, mul_inv_cancel]
    by_contra hne; exact augUnits_pow_ne_one (constTerm_magnusHom (a * b⁻¹))
      (fun h ↦ hne (eq_of_mul_inv_eq_one (magnusHom_injective n (by simpa using h))))
      hk (by rw [← map_pow, hmul, map_one])

/-- In `ReducedFreeGroup (m + 1)`, `castSucc m w` centralizes `of (Fin.last m)` iff `w = 1`. -/
theorem conj_of_last_eq_self_iff {m : ℕ} (w : ReducedFreeGroup m) :
    castSucc m w * of (Fin.last m) * (castSucc m w)⁻¹ = of (Fin.last m) ↔ w = 1 := by
  constructor
  · intro h; apply magnusHom_injective m; apply Units.ext
    have hd := congrArg (fun g ↦ projEnd m (delta g)) h
    rw [projEnd_delta_conj w (by simp [MonoidHom.mem_ker]),
      show projEnd m (delta (of (Fin.last m))) = 1 from by
        simpa [commList] using projEnd_delta_commList (⟨[], List.nodup_nil⟩ : NodupeWord m),
      mul_one] at hd; simpa using hd
  · rintro rfl; simp

/-- General centralizer rigidity: if `w` lies in the subgroup generated by `{of j | j ≠ i}` and
conjugates `of i` to itself, then `w = 1`. -/
theorem conj_of_eq_self_of_mem_closure_ne {n : ℕ} (i : Fin n) {w : ReducedFreeGroup n}
    (hw : w ∈ Subgroup.closure { x | ∃ j ≠ i, x = of j }) (hconj : w⁻¹ * of i * w = of i) :
    w = 1 := by
  cases n with | zero => exact i.elim0 | succ m =>
    let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap i (Fin.last m)
    have hrange : Subgroup.closure { x | ∃ j ≠ i, x = of j } ≤
        ((castSucc m).range).comap (permAut σ).toMonoidHom := by
      rw [Subgroup.closure_le]; rintro _ ⟨j, hj, rfl⟩
      obtain ⟨k, hk⟩ := Fin.exists_castSucc_eq.mpr (fun h ↦
        hj (σ.injective (h.trans (Equiv.swap_apply_left i (Fin.last m)).symm)))
      exact ⟨of k, by simp [castSucc_of, permAut_of, hk]⟩
    obtain ⟨u, hu⟩ := hrange hw; have hu_eq : permAut σ w = castSucc m u := hu.symm
    have himg := congrArg (permAut σ) (show w * of i * w⁻¹ = of i by
      simpa [mul_assoc] using (congrArg (fun x ↦ w * x * w⁻¹) hconj).symm)
    simp only [map_mul, map_inv, permAut_of, hu_eq, σ, Equiv.swap_apply_left] at himg
    rw [(conj_of_last_eq_self_iff u).mp himg, map_one] at hu_eq
    exact (permAut σ).injective (by simpa using hu_eq)

/-- Non-vacuity witness: every standard generator `of i` is nontrivial in `ReducedFreeGroup n`. -/
theorem of_ne_one {n : ℕ} (i : Fin n) : of i ≠ 1 := fun h ↦ by
  simpa using congrArg (fun g : ReducedFreeGroup n ↦
    (magnusHom n g).val.coeff ⟨[i], List.nodup_singleton i⟩) h

/-- Non-vacuity witness: `ReducedFreeGroup 2` is non-abelian (`of 0` and `of 1` do not commute). -/
theorem not_commute_of_two : ¬ Commute (of (0 : Fin 2)) (of (1 : Fin 2)) := fun h ↦ by
  have hm := congrArg (fun g : ReducedFreeGroup 2 ↦
    (magnusHom 2 g).val.coeff ⟨[0, 1], by decide⟩) h.eq
  simp [coeff_mul, Fin.sum_univ_three] at hm
end Corollaries
end ReducedFreeGroup

/-! ### 5. Top-Degree Coefficient Sum, Permutation Automorphisms, and Artin Invariance -/

namespace ReducedMagnusAlg

open ReducedFreeGroup

/-- The duplicate-free word of length `n` associated to a permutation `σ : Equiv.Perm (Fin n)`. -/
@[expose] def permWord {n : ℕ} (σ : Equiv.Perm (Fin n)) : NodupeWord n :=
  ⟨(List.finRange n).map σ, (List.nodup_finRange n).map σ.injective⟩

/-- `permWord` is injective on `Equiv.Perm (Fin n)`. -/
lemma permWord_injective (n : ℕ) : Function.Injective (permWord (n := n)) := fun σ τ h ↦
  Equiv.ext fun i ↦ by simpa [permWord] using congrArg (fun w : NodupeWord n ↦ w.val[i.val]?) h

/-- Sum of the top-degree coefficients `a.coeff (permWord σ)` over all `σ : Equiv.Perm (Fin n)`. -/
@[expose] def topDegSum (n : ℕ) : ReducedMagnusAlg n →+ ℤ where
  toFun a := ∑ σ : Equiv.Perm (Fin n), a.coeff (permWord σ)
  map_zero' := by simp
  map_add' _ _ := by simp [Finset.sum_add_distrib]

/-- Definitional formula for `topDegSum`. -/
lemma topDegSum_apply {n : ℕ} (a : ReducedMagnusAlg n) :
    topDegSum n a = ∑ σ : Equiv.Perm (Fin n), a.coeff (permWord σ) := rfl

private lemma coeff_prod_one_add_var {n : ℕ} (l : List (Fin n)) (hl : l.Nodup)
    (w : NodupeWord n) :
    ((l.map fun i ↦ 1 + var i).prod).coeff w = if w.val.Sublist l then 1 else 0 := by
  classical
  induction l generalizing w with
  | nil => simp [List.sublist_nil]
  | cons i t ih =>
    have hit : i ∉ t := (List.nodup_cons.mp hl).1; have ht : t.Nodup := (List.nodup_cons.mp hl).2
    rw [List.map_cons, List.prod_cons, add_mul, one_mul, coeff_add, ih ht w]
    have hvarP : (var i * (t.map fun j ↦ 1 + var j).prod).coeff w =
        if ∃ u, w.val = i :: u ∧ u.Sublist t then 1 else 0 := by
      rcases w with ⟨wl, hwl⟩; cases wl with
      | nil => simp [coeff_mul]
      | cons a u =>
        rw [coeff_var_mul_cons, ih ht ⟨u, (List.nodup_cons.mp hwl).2⟩]
        by_cases hai : a = i; · subst hai; simp
        · simp [hai]
    rw [hvarP]; by_cases hsub : w.val.Sublist (i :: t)
    · rcases List.sublist_cons_iff.mp hsub with hsubt | ⟨u, hwu, hus⟩
      · simp [hsub, hsubt, show ¬ ∃ u, w.val = i :: u ∧ u.Sublist t from
          fun ⟨u, hwu, _⟩ ↦ hit (hsubt.subset (by simp [hwu]))]
      · simp [hsub, show ¬ w.val.Sublist t from fun h ↦ hit (h.subset (by simp [hwu])),
          show ∃ u, w.val = i :: u ∧ u.Sublist t from ⟨u, hwu, hus⟩]
    · simp [hsub, show ¬ w.val.Sublist t from fun h ↦ hsub (h.trans (List.sublist_cons_self i t)),
        show ¬ ∃ u, w.val = i :: u ∧ u.Sublist t from
          fun ⟨u, hwu, hus⟩ ↦ hsub (hwu ▸ List.Sublist.cons_cons i hus)]

/-- The top-degree coefficient sum of `magnusHom n (orderedGenProd n)` is `1`. -/
theorem topDegSum_magnusHom_orderedGenProd (n : ℕ) :
    topDegSum n (magnusHom n (orderedGenProd n)).val = 1 := by
  have hmap : ∀ l : List (Fin n),
      (magnusHom n (l.map of).prod).val = (l.map fun i ↦ 1 + var i).prod := fun l ↦ by
    induction l with | nil => simp | cons a t ih => simp [ih]
  rw [topDegSum_apply, orderedGenProd_def, hmap, Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · rw [coeff_prod_one_add_var _ (List.nodup_finRange n)]; simp [permWord]
  · intro σ _ hσ; rw [coeff_prod_one_add_var _ (List.nodup_finRange n)]
    simp [show ¬ (permWord σ).val.Sublist (List.finRange n) from fun hsub ↦ hσ (permWord_injective n
      (Subtype.ext (by simpa [permWord] using hsub.eq_of_length (by simp [permWord]))))]
  · simp

/-- Ring automorphism of `ReducedMagnusAlg n` induced by a permutation `σ : Equiv.Perm (Fin n)`. -/
def permAlgAut {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ReducedMagnusAlg n ≃+* ReducedMagnusAlg n where
  toFun := comapAlg (σ.symm : Fin n → Fin n) σ.symm.injective
  invFun := comapAlg (σ : Fin n → Fin n) σ.injective
  left_inv a := by ext w; simp [comapAlg, List.map_map]
  right_inv a := by ext w; simp [comapAlg, List.map_map]
  map_mul' := (comapAlg (σ.symm : Fin n → Fin n) σ.symm.injective).map_mul
  map_add' := (comapAlg (σ.symm : Fin n → Fin n) σ.symm.injective).map_add

private lemma coeff_permAlgAut {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : ReducedMagnusAlg n)
    (w : NodupeWord n) :
    (permAlgAut σ a).coeff w = a.coeff ⟨w.val.map σ.symm, w.property.map σ.symm.injective⟩ := rfl

@[simp] lemma permAlgAut_var {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    permAlgAut σ (var i) = var (σ i) := by
  ext w; rw [coeff_permAlgAut]
  simp [show w.val.map σ.symm = [i] ↔ w.val = [σ i] from
    ⟨fun h ↦ by simpa [List.map_map] using congrArg (List.map σ) h, fun h ↦ by simp [h]⟩]

/-- `permAlgAut σ` intertwines `magnusHom n` with `permAut σ`. -/
theorem magnusHom_permAut {n : ℕ} (σ : Equiv.Perm (Fin n)) (g : ReducedFreeGroup n) :
    (magnusHom n (permAut σ g)).val = permAlgAut σ (magnusHom n g).val := by
  have h : (magnusHom n).comp (permAut σ).toMonoidHom =
      (Units.map (permAlgAut σ).toRingHom.toMonoidHom).comp (magnusHom n) := by
    apply hom_ext; intro i; apply Units.ext; simp
  exact congrArg Units.val (DFunLike.congr_fun h g)

private lemma permWord_map {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    (⟨(permWord τ).val.map σ, (permWord τ).property.map σ.injective⟩ : NodupeWord n) =
      permWord (σ * τ) := by ext1; simp [permWord, List.map_map, Equiv.Perm.mul_def]

/-- `permAlgAut σ` preserves the top-degree coefficient sum `topDegSum n`. -/
theorem topDegSum_permAlgAut {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : ReducedMagnusAlg n) :
    topDegSum n (permAlgAut σ a) = topDegSum n a := by
  simp only [topDegSum_apply]; simp_rw [show ∀ τ : Equiv.Perm (Fin n),
      (permAlgAut σ a).coeff (permWord τ) = a.coeff (permWord (σ⁻¹ * τ)) from
    fun τ ↦ by rw [coeff_permAlgAut, show σ.symm = (σ⁻¹ : Equiv.Perm (Fin n)) from rfl,
      permWord_map σ⁻¹ τ]]
  exact Fintype.sum_equiv (Equiv.mulLeft σ⁻¹) _ _ fun _ ↦ rfl

private lemma permAlgAut_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (a : ReducedMagnusAlg n) :
    permAlgAut (σ * τ) a = permAlgAut σ (permAlgAut τ a) := by
  ext w; simp only [coeff_permAlgAut]; congr 1; ext1; simp [List.map_map, Equiv.Perm.mul_def]

/-- If `a : ReducedMagnusAlg n` is fixed by `permAlgAut σ`, then `orderOf σ` divides
`topDegSum n a`. -/
theorem dvd_topDegSum_of_permAlgAut_eq {n : ℕ} {σ : Equiv.Perm (Fin n)} {a : ReducedMagnusAlg n}
    (h : permAlgAut σ a = a) : (orderOf σ : ℤ) ∣ topDegSum n a := by
  have hone : ∀ x : ReducedMagnusAlg n, permAlgAut 1 x = x := fun x ↦ by
    ext w; rw [coeff_permAlgAut]; congr 1; ext1; simp [Equiv.Perm.one_def]
  have hpow : ∀ z : ℤ, permAlgAut (σ ^ z) a = a := fun z ↦ by
    have hnat : ∀ k : ℕ, permAlgAut (σ ^ k) a = a := fun k ↦ by
      induction k with | zero => exact hone a | succ k ih => rw [pow_succ', permAlgAut_mul, ih, h]
    cases z with | ofNat k => exact hnat k | negSucc k =>
      rw [zpow_negSucc]; conv_lhs => rw [← hnat (k + 1)]
      rw [← permAlgAut_mul, inv_mul_cancel]; exact hone a
  let e : Equiv.Perm (Fin n) ≃ (Equiv.Perm (Fin n) ⧸ Subgroup.zpowers σ) × Subgroup.zpowers σ :=
    { toFun := fun τ ↦ (QuotientGroup.mk τ⁻¹, ⟨(Quotient.out (QuotientGroup.mk τ⁻¹))⁻¹ * τ⁻¹,
        QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk τ⁻¹))⟩)
      invFun := fun p ↦ (Quotient.out p.1 * p.2.val)⁻¹
      left_inv := fun τ ↦ by dsimp; rw [mul_inv_cancel_left, inv_inv]
      right_inv := fun ⟨q, g⟩ ↦ by
        have hq : QuotientGroup.mk (Quotient.out q * g.val) = q :=
          (QuotientGroup.eq.mpr (by simp)).symm.trans (QuotientGroup.out_eq' q)
        ext; · dsimp; rw [inv_inv]; exact hq
        · simp [hq] }
  rw [topDegSum_apply, Fintype.sum_equiv e _ (fun p ↦ a.coeff (permWord (e.symm p)))
    (fun _ ↦ by simp), Fintype.sum_prod_type]
  have hconst : ∀ q (g : Subgroup.zpowers σ),
      a.coeff (permWord (e.symm (q, g))) = a.coeff (permWord (Quotient.out q)⁻¹) := by
    intro q g; obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp g.property
    have he : e.symm (q, g) = σ ^ (-z) * (Quotient.out q)⁻¹ := by
      change (Quotient.out q * g.val)⁻¹ = _; rw [mul_inv_rev, ← hz, zpow_neg]
    have hfix := congrArg (fun x : ReducedMagnusAlg n ↦ x.coeff (permWord (Quotient.out q)⁻¹))
      (hpow z)
    rw [coeff_permAlgAut, show (σ ^ z).symm = σ ^ (-z) from by rw [← Equiv.Perm.inv_def, zpow_neg],
      permWord_map] at hfix
    rwa [he]
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_zpowers, nsmul_eq_mul,
    ← Finset.mul_sum]; exact dvd_mul_right _ _

end ReducedMagnusAlg

namespace ReducedFreeGroup

/-- Graff's Artin automorphism on `ReducedFreeGroup n` associated to crossing `i : Fin (n - 1)`,
sending `of i ↦ of (i + 1)`, `of (i + 1) ↦ (of (i + 1))⁻¹ * of i * of (i + 1)`, and fixing all
other generators. -/
def graffArtinAut {n : ℕ} (i : Fin (n - 1)) : MulAut (ReducedFreeGroup n) :=
  let i₀ : Fin n := ⟨i.val, by omega⟩; let i₁ : Fin n := ⟨i.val + 1, by omega⟩
  have hi01 : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₀, i₁])
  let f : Fin n → ReducedFreeGroup n := fun k ↦
    if k = i₀ then of i₁ else if k = i₁ then (of i₁)⁻¹ * of i₀ * of i₁ else of k
  let g : Fin n → ReducedFreeGroup n := fun k ↦
    if k = i₀ then of i₀ * of i₁ * (of i₀)⁻¹ else if k = i₁ then of i₀ else of k
  let fwd := lift f fun k w ↦ by
    dsimp only [f]; split_ifs
    · exact commute_conj_of i₁ _
    · have hc := congrArg (MulAut.conj (of i₁)⁻¹)
        (commute_conj_of i₀ (of i₁ * FreeGroup.lift f w * (of i₁)⁻¹)).eq
      dsimp only [f] at hc; simpa [Commute, SemiconjBy, MulAut.conj_apply, mul_assoc] using hc
    · exact commute_conj_of k _
  let inv := lift g fun k w ↦ by
    dsimp only [g]; split_ifs
    · have hc := congrArg (MulAut.conj (of i₀))
        (commute_conj_of i₁ ((of i₀)⁻¹ * FreeGroup.lift g w * of i₀)).eq
      dsimp only [g] at hc; simpa [Commute, SemiconjBy, MulAut.conj_apply, mul_assoc] using hc
    · exact commute_conj_of i₀ _
    · exact commute_conj_of k _
  MonoidHom.toMulEquiv fwd inv
    (by apply hom_ext; intro k; rw [MonoidHom.comp_apply, MonoidHom.id_apply, lift_of]
        dsimp only [f]; split_ifs with h1 h2
        · subst h1; simp [inv, g, hi01.symm]
        · subst h2; simp [inv, g, hi01.symm]; group
        · simp [inv, g, h1, h2])
    (by apply hom_ext; intro k; rw [MonoidHom.comp_apply, MonoidHom.id_apply, lift_of]
        dsimp only [g]; split_ifs with h1 h2
        · subst h1; simp [fwd, f, hi01.symm]; group
        · subst h2; simp [fwd, f]
        · simp [fwd, f, h1, h2])

/-- Action of `graffArtinAut i` on standard generators `of k`. -/
@[simp] theorem graffArtinAut_of {n : ℕ} (i : Fin (n - 1)) (k : Fin n) :
    graffArtinAut i (of k) =
      if k = ⟨i.val, by omega⟩ then of ⟨i.val + 1, by omega⟩
      else if k = ⟨i.val + 1, by omega⟩ then
        (of ⟨i.val + 1, by omega⟩)⁻¹ * of ⟨i.val, by omega⟩ * of ⟨i.val + 1, by omega⟩
      else of k := by
  dsimp only [graffArtinAut]; rw [MonoidHom.toMulEquiv_apply, lift_of]

end ReducedFreeGroup

namespace ReducedMagnusAlg
open ReducedFreeGroup

private def shearVar {n : ℕ} (i : Fin (n - 1)) (k : Fin n) : ReducedMagnusAlg n :=
  if k = ⟨i.val, by omega⟩ then
    var ⟨i.val, by omega⟩ + var ⟨i.val, by omega⟩ * var ⟨i.val + 1, by omega⟩ -
      var ⟨i.val + 1, by omega⟩ * var ⟨i.val, by omega⟩
  else var k

private noncomputable def shearAlgEnd {n : ℕ} (i : Fin (n - 1)) :
    ReducedMagnusAlg n →+* ReducedMagnusAlg n :=
  liftAlg id (shearVar i) fun k ↦ by
    dsimp only [shearVar]; split_ifs with hk
    · rw [hk]; exact hasLetter_sub
        (hasLetter_add (hasLetter_var _) (hasLetter_mul_left (hasLetter_var _)))
        (hasLetter_mul_right (hasLetter_var _))
    · exact hasLetter_var k

private lemma topDegSum_basis {n : ℕ} (w : NodupeWord n) :
    topDegSum n (basis w) = if w.val.length = n then 1 else 0 := by
  rw [topDegSum_apply]; by_cases hlen : w.val.length = n
  · let f : Fin n → Fin n := fun i ↦ w.val[i.val]'(by omega)
    have hf : Function.Injective f := fun i j hij ↦ Fin.ext
      (congrArg (Fin.val (n := w.val.length)) ((List.nodup_iff_injective_get.mp w.property) hij :
        (⟨i.val, by omega⟩ : Fin w.val.length) = ⟨j.val, by omega⟩))
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
    have hσw : permWord σ = w := Subtype.ext
      (List.ext_get (by simp [permWord, hlen]) fun i _ _ ↦ by simp [permWord, σ, f])
    rw [Finset.sum_eq_single σ (fun τ _ hτ ↦ by
      simp [show permWord τ ≠ w from fun h ↦ hτ (permWord_injective n (h.trans hσw.symm))])
      (by simp)]; simp [hlen, hσw]
  · simp only [hlen, ↓reduceIte]; exact Finset.sum_eq_zero fun σ _ ↦ by
      simp [show permWord σ ≠ w from fun h ↦
        hlen (by simpa [permWord] using (congrArg (List.length ∘ Subtype.val) h).symm)]

private lemma evalWord_shearVar_eq_basis {n : ℕ} (i : Fin (n - 1)) {l : List (Fin n)}
    (hl : l.Nodup) (hi0 : (⟨i.val, by omega⟩ : Fin n) ∉ l) :
    evalWord (shearVar i) l = basis ⟨l, hl⟩ := by
  induction l with | nil => simp [evalWord] | cons a t ih =>
    have ha0 : a ≠ ⟨i.val, by omega⟩ := fun h ↦ hi0 (h ▸ List.mem_cons_self)
    rw [evalWord, shearVar]; simp only [ha0, ↓reduceIte]
    rw [ih (List.nodup_cons.mp hl).2 (fun h ↦ hi0 (List.mem_cons_of_mem a h)),
      basis_cons a ⟨t, (List.nodup_cons.mp hl).2⟩ (List.nodup_cons.mp hl).1]

private lemma topDegSum_basis_sandwich_pair {n : ℕ} {l₁ l₂ : List (Fin n)} (hl₁ : l₁.Nodup)
    (hl₂ : l₂.Nodup) (hdisj : l₁.Disjoint l₂) {x y : Fin n} (hxy : x ≠ y)
    (hx₁ : x ∉ l₁) (hx₂ : x ∉ l₂) (hy₁ : y ∉ l₁) (hy₂ : y ∉ l₂) :
    topDegSum n (basis ⟨l₁, hl₁⟩ * (var x * var y) * basis ⟨l₂, hl₂⟩) =
      if (l₁.length + l₂.length + 2 = n) then 1 else 0 := by
  have hnd : (l₁ ++ x :: y :: l₂).Nodup := List.nodup_append.mpr ⟨hl₁, List.nodup_cons.mpr
    ⟨by simp [hxy, hx₂], List.nodup_cons.mpr ⟨hy₂, hl₂⟩⟩, fun a ha b hb hab ↦ by
      subst hab; rcases List.mem_cons.mp hb with rfl | hb; · exact hx₁ ha
      · rcases List.mem_cons.mp hb with rfl | hb; exacts [hy₁ ha, hdisj ha hb]⟩
  rw [mul_assoc, mul_assoc, ← basis_cons y ⟨l₂, hl₂⟩ hy₂,
    ← basis_cons x ⟨y :: l₂, _⟩ (by simp [hxy, hx₂]),
    basis_mul_basis_of_disjoint (List.disjoint_iff_ne.mpr (List.nodup_append.mp hnd).2.2),
    topDegSum_basis]; simp [Nat.add_assoc]

private lemma topDegSum_shearAlgEnd {n : ℕ} (i : Fin (n - 1)) (a : ReducedMagnusAlg n) :
    topDegSum n (shearAlgEnd i a) = topDegSum n a := by
  conv_lhs => rw [eq_sum_coeff_smul_basis a]
  conv_rhs => rw [eq_sum_coeff_smul_basis a]
  simp only [map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun w _ ↦ ?_; congr 1; rw [shearAlgEnd, liftAlg_basis]
  let i₀ : Fin n := ⟨i.val, by omega⟩; let i₁ : Fin n := ⟨i.val + 1, by omega⟩
  have hi01 : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₀, i₁])
  by_cases h0 : i₀ ∈ w.val
  · obtain ⟨l₁, l₂, hw⟩ := List.append_of_mem h0
    have hnd : (l₁ ++ i₀ :: l₂).Nodup := hw ▸ w.property
    have hdisj : l₁.Disjoint (i₀ :: l₂) := List.disjoint_iff_ne.mpr (List.nodup_append.mp hnd).2.2
    have hl₁ := (List.nodup_append.mp hnd).1
    have hl₂ := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).2
    have hi0₁ : i₀ ∉ l₁ := fun h ↦ hdisj h List.mem_cons_self
    have hi0₂ := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
    have hbase : basis ⟨l₁, hl₁⟩ * var i₀ * basis ⟨l₂, hl₂⟩ = basis w := by
      rw [mul_assoc, ← basis_cons i₀ ⟨l₂, hl₂⟩ hi0₂, basis_mul_basis_of_disjoint hdisj]
      exact congrArg basis (Subtype.ext hw.symm)
    rw [show evalWord (shearVar i) w.val = evalWord (shearVar i) l₁ * shearVar i i₀ *
        evalWord (shearVar i) l₂ by rw [hw, evalWord_append, evalWord, mul_assoc],
      evalWord_shearVar_eq_basis i hl₁ hi0₁, evalWord_shearVar_eq_basis i hl₂ hi0₂,
      show shearVar i i₀ = var i₀ + (var i₀ * var i₁ - var i₁ * var i₀) from by
        dsimp only [shearVar, i₀, i₁]; simp only [↓reduceIte]; abel, mul_add, add_mul, hbase]
    by_cases h1mem : i₁ ∈ w.val
    · have h1_side : i₁ ∈ l₁ ∨ i₁ ∈ l₂ := by
        rw [hw, List.mem_append, List.mem_cons] at h1mem
        rcases h1mem with h | h | h; exacts [Or.inl h, absurd h.symm hi01, Or.inr h]
      have hc : HasLetter i₁ (var i₀ * var i₁ - var i₁ * var i₀) :=
        hasLetter_sub (hasLetter_mul_right (hasLetter_var i₁))
          (hasLetter_mul_left (hasLetter_var i₁))
      have hzero : basis ⟨l₁, hl₁⟩ * (var i₀ * var i₁ - var i₁ * var i₀) * basis ⟨l₂, hl₂⟩ = 0 := by
        rcases h1_side with hm | hm
        · rw [mul_eq_zero_of_hasLetter (fun u hu ↦ by
            rw [coeff_basis] at hu; split_ifs at hu with h; exacts [h ▸ hm, absurd rfl hu]) hc,
            zero_mul]
        · rw [mul_assoc, mul_eq_zero_of_hasLetter hc (fun u hu ↦ by
            rw [coeff_basis] at hu; split_ifs at hu with h; exacts [h ▸ hm, absurd rfl hu]),
            mul_zero]
      rw [hzero, add_zero]
    · have hi1₁ : i₁ ∉ l₁ := fun h ↦ h1mem (hw ▸ List.mem_append_left _ h)
      have hi1₂ : i₁ ∉ l₂ := fun h ↦ h1mem (hw ▸ List.mem_append_right _ (List.mem_cons_of_mem _ h))
      have hdisj12 : l₁.Disjoint l₂ := fun x hx₁ hx₂ ↦ hdisj hx₁ (List.mem_cons_of_mem _ hx₂)
      simp only [mul_sub, sub_mul, map_add, map_sub,
        topDegSum_basis_sandwich_pair hl₁ hl₂ hdisj12 hi01 hi0₁ hi0₂ hi1₁ hi1₂,
        topDegSum_basis_sandwich_pair hl₁ hl₂ hdisj12 hi01.symm hi1₁ hi1₂ hi0₁ hi0₂,
        sub_self, add_zero]
  · rw [evalWord_shearVar_eq_basis i w.property h0]

/-- Graff's Artin algebra endomorphism `ReducedMagnusAlg n →+* ReducedMagnusAlg n` associated
to crossing `i : Fin (n - 1)`, sending `var i ↦ var (i + 1)`,
`var (i + 1) ↦ var i + var i * var (i + 1) - var (i + 1) * var i`, and fixing all other
variables. -/
noncomputable def artinAlgEnd {n : ℕ} (i : Fin (n - 1)) :
    ReducedMagnusAlg n →+* ReducedMagnusAlg n :=
  (shearAlgEnd i).comp (permAlgAut (Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩)).toRingHom

/-- Action of `artinAlgEnd i` on degree-one generators `var k`. -/
@[simp] theorem artinAlgEnd_var {n : ℕ} (i : Fin (n - 1)) (k : Fin n) :
    artinAlgEnd i (var k) =
      if k = ⟨i.val, by omega⟩ then var ⟨i.val + 1, by omega⟩
      else if k = ⟨i.val + 1, by omega⟩ then
        var ⟨i.val, by omega⟩ + var ⟨i.val, by omega⟩ * var ⟨i.val + 1, by omega⟩ -
          var ⟨i.val + 1, by omega⟩ * var ⟨i.val, by omega⟩
      else var k := by
  let i₀ : Fin n := ⟨i.val, by omega⟩; let i₁ : Fin n := ⟨i.val + 1, by omega⟩
  have hi01 : i₀ ≠ i₁ := Fin.ne_of_val_ne (by simp [i₀, i₁])
  rw [artinAlgEnd, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    permAlgAut_var, shearAlgEnd, liftAlg_var]; dsimp only [shearVar]
  by_cases h1 : k = i₀; · subst h1; simp [i₀, i₁, hi01.symm]
  · by_cases h2 : k = i₁; · subst h2; simp [i₀, i₁, hi01.symm]
    · simp [i₀, i₁, h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- Graff's Artin algebra endomorphism `artinAlgEnd i` preserves `topDegSum n`. -/
theorem topDegSum_artinAlgEnd {n : ℕ} (i : Fin (n - 1)) (a : ReducedMagnusAlg n) :
    topDegSum n (artinAlgEnd i a) = topDegSum n a := by
  rw [artinAlgEnd, RingHom.comp_apply, topDegSum_shearAlgEnd, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, topDegSum_permAlgAut]

/-- `artinAlgEnd i` intertwines `magnusHom n` with Graff's Artin automorphism
`graffArtinAut i`. -/
theorem artinAlgEnd_magnusHom {n : ℕ} (i : Fin (n - 1)) (g : ReducedFreeGroup n) :
    (magnusHom n (graffArtinAut i g)).val = artinAlgEnd i (magnusHom n g).val := by
  have h : (magnusHom n).comp (graffArtinAut i).toMonoidHom =
      (Units.map (artinAlgEnd i).toMonoidHom).comp (magnusHom n) := by
    apply hom_ext; intro k; apply Units.ext
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, graffArtinAut_of, MonoidHom.comp_apply,
      Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, magnusHom_of,
      val_genUnit, map_add, map_one, artinAlgEnd_var]
    let i₀ : Fin n := ⟨i.val, by omega⟩; let i₁ : Fin n := ⟨i.val + 1, by omega⟩
    by_cases h1 : k = i₀; · subst h1; simp [i₀]
    · by_cases h2 : k = i₁
      · subst h2; have hi01 : i₁ ≠ i₀ := Fin.ne_of_val_ne (by simp [i₀, i₁])
        have h101 : var i₁ * var i₀ * var i₁ = 0 :=
          mul_eq_zero_of_hasLetter (hasLetter_mul_left (hasLetter_var i₁)) (hasLetter_var i₁)
        dsimp only [i₀, i₁] at hi01 h101 ⊢
        simp only [hi01, ↓reduceIte, map_mul, map_inv, magnusHom_of,
          Units.val_mul, val_genUnit, inv_genUnit]
        simp only [add_mul, mul_add, sub_mul, one_mul, mul_one, var_mul_var_self, h101]; abel
      · dsimp only [i₀, i₁] at h1 h2; simp [h1, h2]
  exact congrArg Units.val (DFunLike.congr_fun h g)

end ReducedMagnusAlg
