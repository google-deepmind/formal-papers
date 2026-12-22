module

public import PaperLib.RepresentationTheory.Crystal.SymplecticDemazureWord
public import PaperLib.RepresentationTheory.Crystal.SymplecticWeyl

import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.RootSystem.Inversions.Basic
import TauCeti.LinearAlgebra.RootSystem.Inversions.Length
import TauCeti.LinearAlgebra.RootSystem.Positive
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.B.Model

/-!
# Reducedness and Longest-Element Extensions of the Symplectic Demazure Word

Explicit inversion-set proof that the Cleusters--Fourier--Lerner Demazure word
`DemazureString.cflDemazureWord n` is reduced in both simply connected types `B_{2n-1}` and
`C_{2n-1}`, and therefore admits reduced extensions to `PaperLib.LSPath.longestWeyl`:

1. **Signed-basis Weyl action**: explicit computation of the inverse Weyl group element
   `w_n⁻¹` on signed basis weights `TypeB.weight (2 * n - 1) k`.
2. **Inversion witness map**: injective family `c : FFLVIdx n ↦ α_c` of `n ^ 2` distinct positive
   roots of `B_{2n-1}` sent to negative roots by `w_n⁻¹`.
3. **Reducedness and longest extensions (`DemazureString.isReduced_typeBWord_cflDemazureWord`,
   `DemazureString.isReduced_typeCWord_cflDemazureWord`,
   `DemazureString.exists_longest_extension_typeB_cflDemazureWord`,
   `DemazureString.exists_longest_extension_typeC_cflDemazureWord`)**: cardinality comparison yields
   reducedness in `B_{2n-1}`, transfers to `C_{2n-1}` via `SymplecticWeyl`, and produces
   longest-element extensions in both types.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `DemazureString.isReduced_typeBWord_cflDemazureWord`: reducedness of
  `typeBWord (2 * n - 1) (cflDemazureWord n)` in type `B_{2n-1}`.
* `DemazureString.isReduced_typeCWord_cflDemazureWord`: reducedness of
  `typeCWord (2 * n - 1) (cflDemazureWord n)` in type `C_{2n-1}`.
* `DemazureString.exists_longest_extension_typeB_cflDemazureWord`: existence of a reduced
  longest-element extension in type `B_{2n-1}`.
* `DemazureString.exists_longest_extension_typeC_cflDemazureWord`: existence of a reduced
  longest-element extension in type `C_{2n-1}`.

## References

* Ghislain Fourier, *Makhlin polytopes are Demazure string polytopes*, arXiv:2608.23431 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open RootPairing TauCeti TauCeti.DynkinType TauCeti.LSPath PaperLib.LSPath LatticePolytope

namespace DemazureString

section DemazureWordReduced

private def typeBSignedBasisToWeight (m : ℕ) (v : Fin m × Bool) : Fin m → ℤ :=
  if v.2 then TypeB.weight m v.1 else -TypeB.weight m v.1

private def typeBSignedStep (m : ℕ) (i : Fin m) (v : Fin m × Bool) : Fin m × Bool :=
  if h : (i : ℕ) + 1 < m then
    (if (v.1 : ℕ) = i then ⟨(i : ℕ) + 1, h⟩
     else if (v.1 : ℕ) = (i : ℕ) + 1 then i else v.1, v.2)
  else if (v.1 : ℕ) = m - 1 then (v.1, !v.2) else v

private lemma root_typeBSimpleIndex_eq_weight_sub (m : ℕ) (i : Fin m) :
    (typeBSimplyConnectedRootDatum m).root (typeBSimpleIndex m i) =
      TypeB.weight m (i : ℕ) - TypeB.weight m ((i : ℕ) + 1) := by
  ext k
  have hk := k.isLt
  have hi := i.isLt
  rw [root_typeBSimpleIndex]
  simp only [Pi.sub_apply, TypeB.weight_apply, CartanMatrix.B, Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> omega

private lemma coroot'_typeBSimpleIndex_weight (m : ℕ) (i : Fin m) (k : Fin m) :
    (typeBSimplyConnectedRootDatum m).coroot' (typeBSimpleIndex m i) (TypeB.weight m k.val) =
      if k.val = i.val then (if i.val + 1 = m then 2 else 1)
      else if k.val = i.val + 1 ∧ i.val + 1 < m then -1 else 0 := by
  rw [LinearMap.flip_apply, toLinearMap_typeBSimplyConnectedRootDatum, coroot_typeBSimpleIndex,
    dotProduct_single, mul_one, TypeB.weight_apply]
  split_ifs <;> omega

private lemma simple_smul_typeBSignedBasis (m : ℕ) (i : Fin m) (v : Fin m × Bool) :
    (weylCoxeterSystem (typeBSimplyConnectedRootDatum m) (typeBSimplyConnectedBase m)).simple
        (typeBSimpleSupport m i) •
      typeBSignedBasisToWeight m v =
    typeBSignedBasisToWeight m (typeBSignedStep m i v) := by
  let P := typeBSimplyConnectedRootDatum m
  let b := typeBSimplyConnectedBase m
  have hsmul : ∀ u : Fin m,
      (weylCoxeterSystem P b).simple (typeBSimpleSupport m i) • TypeB.weight m u.val =
        TypeB.weight m (typeBSignedStep m i (u, true)).1.val *
          (if (typeBSignedStep m i (u, true)).2 then 1 else -1) := by
    intro u
    rw [weylCoxeterSystem_simple, coe_typeBSimpleSupport,
      RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
      RootPairing.reflection_apply, coroot'_typeBSimpleIndex_weight m i u,
      root_typeBSimpleIndex_eq_weight_sub m i]
    have hi := i.isLt
    have hu := u.isLt
    by_cases hlt : i.val + 1 < m
    · simp only [typeBSignedStep, hlt, ↓reduceDIte, ↓reduceIte, mul_one]
      by_cases hui : u.val = i.val
      · have hnot : i.val + 1 ≠ m := by omega
        rw [ite_eq_left hui, ite_eq_right hnot, ite_eq_left hui, one_smul, hui, sub_sub_cancel]
      · by_cases hui1 : u.val = i.val + 1
        · rw [ite_eq_right hui, ite_eq_left (⟨hui1, trivial⟩ : u.val = i.val + 1 ∧ True),
            ite_eq_right hui, ite_eq_left hui1, neg_one_smul, sub_neg_eq_add, hui1]
          abel
        · rw [ite_eq_right hui, ite_eq_right (show ¬ (u.val = i.val + 1 ∧ True) by simp [hui1]),
            ite_eq_right hui, ite_eq_right hui1, zero_smul, sub_zero]
    · have hlast : i.val + 1 = m := by omega
      have him : i.val = m - 1 := by omega
      have hw0 : TypeB.weight m (i.val + 1) = 0 := TypeB.weight_eq_zero_of_le (le_of_eq hlast.symm)
      simp only [typeBSignedStep, hlt, ↓reduceDIte, hw0, sub_zero]
      by_cases hum : u.val = m - 1
      · simp only [hum, ↓reduceIte, him, Bool.not_true, Bool.false_eq_true]
        rw [ite_eq_left (show m - 1 + 1 = m by omega)]
        ext k
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.one_apply,
          Pi.neg_apply, mul_neg, mul_one]
        ring
      · have hui : u.val ≠ i.val := by omega
        simp [hum, hui]
  cases hb : v.2
  · simp only [typeBSignedBasisToWeight, hb, Bool.false_eq_true, ↓reduceIte, smul_neg]
    have hs := hsmul v.1
    change (weylCoxeterSystem (typeBSimplyConnectedRootDatum m)
      (typeBSimplyConnectedBase m)).simple (typeBSimpleSupport m i) •
      TypeB.weight m v.1.val = _ at hs
    rw [hs]
    have hstep : typeBSignedStep m i (v.1, false) =
        ((typeBSignedStep m i (v.1, true)).1, !(typeBSignedStep m i (v.1, true)).2) := by
      dsimp only [typeBSignedStep]
      split_ifs <;> rfl
    have hv_eq : v = (v.1, false) := Prod.ext rfl hb
    rw [hv_eq, hstep]
    cases hb' : (typeBSignedStep m i (v.1, true)).2 <;> ext k <;> simp
  · simp only [typeBSignedBasisToWeight, hb, ↓reduceIte]
    have hs := hsmul v.1
    change (weylCoxeterSystem (typeBSimplyConnectedRootDatum m)
      (typeBSimplyConnectedBase m)).simple (typeBSimpleSupport m i) •
      TypeB.weight m v.1.val = _ at hs
    rw [hs]
    have hv_eq : v = (v.1, true) := Prod.ext rfl hb
    rw [hv_eq]
    cases hb' : (typeBSignedStep m i (v.1, true)).2 <;> ext k <;> simp

private lemma wordProd_inv_smul_typeBSignedBasis (m : ℕ) (ω : List (Fin m)) (v : Fin m × Bool) :
    ((weylCoxeterSystem (typeBSimplyConnectedRootDatum m)
      (typeBSimplyConnectedBase m)).wordProd (typeBWord m ω))⁻¹ •
      typeBSignedBasisToWeight m v =
    typeBSignedBasisToWeight m (ω.foldl (fun acc i ↦ typeBSignedStep m i acc) v) := by
  induction ω generalizing v with
  | nil => simp [typeBWord_def]
  | cons i ω ih =>
    rw [typeBWord_def, List.map_cons, CoxeterSystem.wordProd_cons, mul_inv_rev,
      CoxeterSystem.inv_simple, ← typeBWord_def, mul_smul, simple_smul_typeBSignedBasis,
      List.foldl_cons, ih]

private lemma foldl_typeBSignedStep_range_from {m : ℕ} (a l : ℕ) (hal : a + l < m)
    (v : Fin m × Bool) :
    ((List.finRange l).map fun t : Fin l ↦
        (⟨a + t.val, by have := t.isLt; omega⟩ : Fin m)).foldl
        (fun acc i ↦ typeBSignedStep m i acc) v =
      if v.1.val < a then v
      else if v.1.val = a then (⟨a + l, by omega⟩, v.2)
      else if v.1.val ≤ a + l then (⟨v.1.val - 1, by omega⟩, v.2)
      else v := by
  induction l generalizing a v with
  | zero =>
    simp only [List.finRange_zero, List.map_nil, List.foldl_nil, add_zero]
    split_ifs with h1 h2 h3
    · rfl
    · exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
    · exfalso; omega
    · rfl
  | succ l ih =>
    have h1 : (List.finRange (l + 1)).map (fun t : Fin (l + 1) ↦
        (⟨a + t.val, by have := t.isLt; omega⟩ : Fin m)) =
        ⟨a, by omega⟩ :: (List.finRange l).map
          fun t : Fin l ↦ (⟨a + 1 + t.val, by have := t.isLt; omega⟩ : Fin m) := by
      refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
      cases k with
      | zero => simp
      | succ k' =>
        simp only [List.getElem_map, List.getElem_finRange, List.getElem_cons_succ]
        exact Fin.ext (by dsimp; omega)
    rw [h1, List.foldl_cons]
    have ha_lt : a + 1 < m := by omega
    by_cases hlt : v.1.val < a
    · have hstep : typeBSignedStep m ⟨a, by omega⟩ v = v := by
        simp [typeBSignedStep, ha_lt, show v.1.val ≠ a by omega, show v.1.val ≠ a + 1 by omega]
      rw [hstep, ih (a + 1) (by omega) v, ite_eq_left (by omega : v.1.val < a + 1), ite_eq_left hlt]
    · by_cases heq : v.1.val = a
      · have hstep : typeBSignedStep m ⟨a, by omega⟩ v = (⟨a + 1, ha_lt⟩, v.2) := by
          simp [typeBSignedStep, ha_lt, heq]
        rw [hstep, ih (a + 1) (by omega) _]
        dsimp only
        rw [ite_eq_right (by omega : ¬ a + 1 < a + 1), ite_eq_left rfl,
          ite_eq_right hlt, ite_eq_left heq]
        exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
      · by_cases heq1 : v.1.val = a + 1
        · have hstep : typeBSignedStep m ⟨a, by omega⟩ v = (⟨a, by omega⟩, v.2) := by
            simp [typeBSignedStep, ha_lt, heq1]
          rw [hstep, ih (a + 1) (by omega) _]
          dsimp only
          rw [ite_eq_left (by omega : a < a + 1), ite_eq_right hlt, ite_eq_right heq,
            ite_eq_left (by omega : v.1.val ≤ a + (l + 1))]
          exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
        · have hstep : typeBSignedStep m ⟨a, by omega⟩ v = v := by
            simp [typeBSignedStep, ha_lt, heq, heq1]
          rw [hstep, ih (a + 1) (by omega) v, ite_eq_right (by omega : ¬ v.1.val < a + 1),
            ite_eq_right heq1, ite_eq_right hlt, ite_eq_right heq]
          by_cases hle : v.1.val ≤ a + (l + 1)
          · rw [ite_eq_left (by omega : v.1.val ≤ a + 1 + l), ite_eq_left hle]
          · rw [ite_eq_right (by omega : ¬ v.1.val ≤ a + 1 + l), ite_eq_right hle]

private lemma foldl_typeBSignedStep_tauBlock {m : ℕ} (j : ℕ) (hj : j + 1 ≤ m)
    (v : Fin m × Bool) :
    ((List.finRange (m - j)).map fun a : Fin (m - j) ↦
        (⟨j + a.val, by have := a.isLt; omega⟩ : Fin m)).foldl
        (fun acc i ↦ typeBSignedStep m i acc) v =
      if v.1.val < j then v
      else if v.1.val = j then (⟨m - 1, by omega⟩, !v.2)
      else (⟨v.1.val - 1, by omega⟩, v.2) := by
  let l' := m - 1 - j
  have hdecomp :
      ((List.finRange (m - j)).map fun a : Fin (m - j) ↦
        (⟨j + a.val, by have := a.isLt; omega⟩ : Fin m)) =
      ((List.finRange l').map fun t : Fin l' ↦ (⟨j + t.val, by have := t.isLt; omega⟩ : Fin m)) ++
        [⟨m - 1, by omega⟩] := by
    refine List.ext_getElem (by simp [l']; omega) fun t ht₁ ht₂ ↦ ?_
    by_cases htl : t < l'
    · rw [List.getElem_append_left (by simpa)]
      simp only [List.getElem_map, List.getElem_finRange]
      rfl
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.length_finRange] at ht₁
      have ht_eq : t = l' := by omega
      subst ht_eq
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_singleton, l']
      exact Fin.ext (by dsimp; omega)
  rw [hdecomp, List.foldl_append, List.foldl_cons, List.foldl_nil,
    foldl_typeBSignedStep_range_from j l' (by omega)]
  simp only [typeBSignedStep, show ¬ ((⟨m - 1, by omega⟩ : Fin m).val + 1 < m) by simp; omega,
    ↓reduceDIte]
  by_cases h1 : v.1.val < j
  · have hnot : ¬ v.1.val = m - 1 := by omega
    rw [ite_eq_left h1, ite_eq_left h1]
    exact ite_eq_right hnot
  · by_cases h2 : v.1.val = j
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]
      dsimp only
      rw [ite_eq_left (show j + l' = m - 1 by omega)]
      exact Prod.ext (Fin.ext (by dsimp [l']; omega)) rfl
    · have h3 : v.1.val ≤ j + l' := by have := v.1.isLt; omega
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, ite_eq_right h1, ite_eq_right h2]
      dsimp only
      rw [ite_eq_right (show ¬ v.1.val - 1 = m - 1 by omega)]

private lemma foldl_typeBSignedStep_tauTake {n : ℕ} (hn : 0 < n) (s : ℕ) (hs : s ≤ n - 1)
    (v : Fin (2 * n - 1) × Bool) :
    (((List.finRange (n - 1)).reverse.take s).flatMap fun r : Fin (n - 1) ↦
      (List.finRange (n - 1 - r.val)).map fun a : Fin (n - 1 - r.val) ↦
        (⟨n + r.val + a.val, by have := r.isLt; have := a.isLt; omega⟩ : Fin (2 * n - 1))).foldl
        (fun acc i ↦ typeBSignedStep (2 * n - 1) i acc) v =
      if hv : v.1.val < 2 * n - 1 - s then v
      else (⟨(2 * n - 1 - s) + (2 * n - 2 - v.1.val), by omega⟩, !v.2) := by
  induction s generalizing v with
  | zero =>
    simp only [List.take_zero, List.flatMap_nil, List.foldl_nil, Nat.sub_zero]
    rw [dite_eq_left v.1.isLt]
  | succ s ih =>
    have hlt : s < (List.finRange (n - 1)).reverse.length := by simp; omega
    have hget_r : ((List.finRange (n - 1)).reverse)[s]'hlt =
        ⟨n - 2 - s, by omega⟩ := by
      rw [List.getElem_reverse]
      simp only [List.length_finRange, List.getElem_finRange]
      exact Fin.ext (by dsimp; omega)
    have htake : (List.finRange (n - 1)).reverse.take (s + 1) =
        (List.finRange (n - 1)).reverse.take s ++ [⟨n - 2 - s, by omega⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlt, hget_r]
      rfl
    rw [htake, List.flatMap_append, List.flatMap_singleton, List.foldl_append, ih (by omega)]
    let j := 2 * n - 1 - (s + 1)
    have hblock_eq :
        ((List.finRange (n - 1 - (n - 2 - s))).map fun a : Fin (n - 1 - (n - 2 - s)) ↦
          (⟨n + (n - 2 - s) + a.val, by have := a.isLt; omega⟩ : Fin (2 * n - 1))) =
        ((List.finRange ((2 * n - 1) - j)).map fun a : Fin ((2 * n - 1) - j) ↦
          (⟨j + a.val, by have := a.isLt; omega⟩ : Fin (2 * n - 1))) := by
      refine List.ext_getElem (by simp [j]; omega) fun t ht₁ ht₂ ↦ ?_
      simp only [List.getElem_map, List.getElem_finRange]
      exact Fin.ext (by dsimp [j]; omega)
    rw [hblock_eq, foldl_typeBSignedStep_tauBlock j (by omega)]
    by_cases hv1 : v.1.val < j
    · rw [dite_eq_left (by omega), ite_eq_left hv1, dite_eq_left hv1]
    · by_cases hv2 : v.1.val = j
      · rw [dite_eq_left (by omega), ite_eq_right hv1, ite_eq_left hv2, dite_eq_right hv1]
        exact Prod.ext (Fin.ext (by dsimp [j]; omega)) rfl
      · have hge : 2 * n - 1 - s ≤ v.1.val := by omega
        rw [dite_eq_right (Nat.not_lt.mpr hge), dite_eq_right hv1]
        dsimp only
        have hgt : ¬ (2 * n - 1 - s + (2 * n - 2 - v.1.val) < j) := by dsimp [j]; omega
        have hne : 2 * n - 1 - s + (2 * n - 2 - v.1.val) ≠ j := by dsimp [j]; omega
        rw [ite_eq_right hgt, ite_eq_right hne]
        exact Prod.ext (Fin.ext (by dsimp [j]; omega)) rfl

private lemma foldl_typeBSignedStep_tauWord {n : ℕ} (hn : 0 < n) (k : Fin (2 * n - 1)) :
    (cflTauWord n).foldl (fun acc i ↦ typeBSignedStep (2 * n - 1) i acc) (k, true) =
      if hk : k.val < n then (k, true)
      else (⟨n + (2 * n - 2 - k.val), by have := k.isLt; omega⟩, false) := by
  have htake : (List.finRange (n - 1)).reverse = (List.finRange (n - 1)).reverse.take (n - 1) := by
    rw [List.take_of_length_le (by simp)]
  have h := foldl_typeBSignedStep_tauTake hn (n - 1) le_rfl (k, true)
  rw [← htake] at h
  change (cflTauWord n).foldl (fun acc i ↦ typeBSignedStep (2 * n - 1) i acc) (k, true) = _ at h
  rw [h]
  have heq : 2 * n - 1 - (n - 1) = n := by omega
  simp only [heq, Bool.not_true]

private lemma foldl_typeBSignedStep_sigmaStep (n : ℕ) (hn : 0 < n) (t : ℕ) (ht : t < n - 1)
    (v : Fin (2 * n - 1) × Bool) :
    ((List.finRange (t + 1)).map fun a : Fin (t + 1) ↦
        (⟨t + a.val, by have := a.isLt; omega⟩ : Fin (2 * n - 1))).foldl
        (fun acc i ↦ typeBSignedStep (2 * n - 1) i acc) v =
      if v.1.val < t then v
      else if v.1.val = t then (⟨2 * t + 1, by omega⟩, v.2)
      else if v.1.val ≤ 2 * t + 1 then (⟨v.1.val - 1, by omega⟩, v.2)
      else v := by
  rw [foldl_typeBSignedStep_range_from t (t + 1) (by omega) v]
  by_cases h1 : v.1.val < t
  · rw [ite_eq_left h1, ite_eq_left h1]
  · by_cases h2 : v.1.val = t
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]
      exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
    · by_cases h3 : v.1.val ≤ 2 * t + 1
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left (by omega),
          ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by omega),
          ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

private lemma foldl_typeBSignedStep_sigmaTake {n : ℕ} (hn : 0 < n) (s : ℕ) (hs : 1 ≤ s)
    (hsn : s ≤ n) (k : Fin (2 * n - 1)) :
    (((List.finRange n).reverse.take s).flatMap fun c : Fin n ↦
      (List.finRange (c.val + 1)).map fun a : Fin (c.val + 1) ↦
        (⟨c.val + a.val, by have := c.isLt; have := a.isLt; omega⟩ : Fin (2 * n - 1))).foldl
        (fun acc i ↦ typeBSignedStep (2 * n - 1) i acc)
        ((cflTauWord n).foldl (fun acc i ↦ typeBSignedStep (2 * n - 1) i acc) (k, true)) =
      if hk1 : k.val < n - s then (k, true)
      else if hk2 : k.val < n - 1 then (⟨2 * k.val + 1, by omega⟩, true)
      else if _hk3 : n - s ≤ 2 * n - 2 - k.val then
        (⟨2 * (2 * n - 2 - k.val), by have := k.isLt; omega⟩, false)
      else (⟨(n - s) + (2 * n - 2 - k.val), by have := k.isLt; omega⟩, false) := by
  induction s with
  | zero => omega
  | succ s ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hs) with rfl | hs_pos
    · have htake : (List.finRange n).reverse.take 1 = [⟨n - 1, by omega⟩] := by
        have hlt : 0 < (List.finRange n).reverse.length := by simp; omega
        rw [List.take_one]
        have hhead : (List.finRange n).reverse.head? = some ⟨n - 1, by omega⟩ := by
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlt, List.getElem_reverse]
          simp only [List.length_finRange, List.getElem_finRange]
          exact congrArg some (Fin.ext (by simp))
        rw [hhead]
        rfl
      rw [htake, List.flatMap_singleton, foldl_typeBSignedStep_tauWord hn k]
      have hn' : (2 * n - 1) - (n - 1) = n := by omega
      have hblock :
          ((List.finRange (n - 1 + 1)).map fun a : Fin (n - 1 + 1) ↦
            (⟨n - 1 + a.val, by have := a.isLt; omega⟩ : Fin (2 * n - 1))) =
          ((List.finRange ((2 * n - 1) - (n - 1))).map fun a : Fin ((2 * n - 1) - (n - 1)) ↦
            (⟨n - 1 + a.val, by have := a.isLt; omega⟩ : Fin (2 * n - 1))) := by
        refine List.ext_getElem (by simp; omega) fun t ht₁ ht₂ ↦ ?_
        simp only [List.getElem_map, List.getElem_finRange]
        rfl
      rw [hblock, foldl_typeBSignedStep_tauBlock (n - 1) (by omega)]
      have hk := k.isLt
      by_cases hk1 : k.val < n - 1
      · rw [dite_eq_left (by omega)]
        dsimp only
        rw [ite_eq_left hk1, dite_eq_left (by omega)]
      · by_cases hk2 : k.val = n - 1
        · rw [dite_eq_left (by omega)]
          dsimp only
          rw [ite_eq_right hk1, ite_eq_left hk2, dite_eq_right (by omega),
            dite_eq_right hk1, dite_eq_left (by omega)]
          exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
        · rw [dite_eq_right (by omega)]
          dsimp only
          rw [ite_eq_right (by omega), ite_eq_right (by omega), dite_eq_right (by omega),
            dite_eq_right hk1, dite_eq_right (by omega)]
          exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
    · have hlt : s < (List.finRange n).reverse.length := by simp; omega
      have hget_c : ((List.finRange n).reverse)[s]'hlt = ⟨n - 1 - s, by omega⟩ := by
        rw [List.getElem_reverse]
        simp only [List.length_finRange, List.getElem_finRange]
        exact Fin.ext (by simp)
      have htake : (List.finRange n).reverse.take (s + 1) =
          (List.finRange n).reverse.take s ++ [⟨n - 1 - s, by omega⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt, hget_c]
        rfl
      let t := n - (s + 1)
      rw [htake, List.flatMap_append, List.flatMap_singleton, List.foldl_append,
        ih hs_pos (by omega)]
      have hstep_eq :
          ((List.finRange (n - 1 - s + 1)).map fun a : Fin (n - 1 - s + 1) ↦
            (⟨n - 1 - s + a.val, by have := a.isLt; omega⟩ : Fin (2 * n - 1))) =
          ((List.finRange (t + 1)).map fun a : Fin (t + 1) ↦
            (⟨t + a.val, by have := a.isLt; omega⟩ : Fin (2 * n - 1))) := by
        refine List.ext_getElem (by simp [t]; omega) fun u hu₁ hu₂ ↦ ?_
        simp only [List.getElem_map, List.getElem_finRange]
        exact Fin.ext (by dsimp [t]; omega)
      rw [hstep_eq, foldl_typeBSignedStep_sigmaStep n hn t (by omega)]
      have hk := k.isLt
      by_cases hk1 : k.val < t
      · rw [dite_eq_left (by dsimp [t] at hk1; omega)]
        dsimp only
        rw [ite_eq_left hk1, dite_eq_left (by dsimp [t] at hk1; exact hk1)]
      · by_cases hk2 : k.val = t
        · rw [dite_eq_left (by dsimp [t] at hk2; omega)]
          dsimp only
          rw [ite_eq_right hk1, ite_eq_left hk2, dite_eq_right (by dsimp [t] at hk2; omega),
            dite_eq_left (by dsimp [t] at hk2; omega)]
          exact Prod.ext (Fin.ext (by dsimp [t]; omega)) rfl
        · by_cases hk3 : k.val < n - 1
          · rw [dite_eq_right (by dsimp [t] at *; omega), dite_eq_left hk3]
            dsimp only
            rw [ite_eq_right (by dsimp [t]; omega), ite_eq_right (by dsimp [t]; omega),
              ite_eq_right (by dsimp [t]; omega), dite_eq_right (by dsimp [t] at *; omega),
              dite_eq_left hk3]
          · rw [dite_eq_right (by dsimp [t] at *; omega), dite_eq_right hk3]
            by_cases hd1 : n - s ≤ 2 * n - 2 - k.val
            · rw [dite_eq_left hd1]
              dsimp only
              rw [ite_eq_right (by dsimp [t]; omega), ite_eq_right (by dsimp [t]; omega),
                ite_eq_right (by dsimp [t]; omega), dite_eq_right (by dsimp [t] at *; omega),
                dite_eq_right hk3, dite_eq_left (by dsimp [t] at *; omega)]
            · by_cases hd2 : 2 * n - 2 - k.val = t
              · rw [dite_eq_right hd1]
                dsimp only
                rw [ite_eq_right (by dsimp [t]; omega), ite_eq_right (by dsimp [t]; omega),
                  ite_eq_left (by dsimp [t] at *; omega), dite_eq_right (by dsimp [t] at *; omega),
                  dite_eq_right hk3, dite_eq_left (by dsimp [t] at *; omega)]
                exact Prod.ext (Fin.ext (by dsimp [t] at *; omega)) rfl
              · rw [dite_eq_right hd1]
                dsimp only
                rw [ite_eq_right (by dsimp [t]; omega), ite_eq_right (by dsimp [t]; omega),
                  ite_eq_left (by dsimp [t] at *; omega), dite_eq_right (by dsimp [t] at *; omega),
                  dite_eq_right hk3, dite_eq_right (by dsimp [t] at *; omega)]
                exact Prod.ext (Fin.ext (by dsimp [t]; omega)) rfl

private lemma foldl_typeBSignedStep_cflDemazureWord {n : ℕ} (hn : 0 < n)
    (k : Fin (2 * n - 1)) :
    (cflDemazureWord n).foldl (fun acc i ↦ typeBSignedStep (2 * n - 1) i acc) (k, true) =
      if hk : k.val < n - 1 then (⟨2 * k.val + 1, by omega⟩, true)
      else (⟨2 * (2 * n - 2 - k.val), by have := k.isLt; omega⟩, false) := by
  have htake : (List.finRange n).reverse = (List.finRange n).reverse.take n := by
    rw [List.take_of_length_le (by simp)]
  rw [cflDemazureWord_def, List.foldl_append]
  have h := foldl_typeBSignedStep_sigmaTake hn n hn le_rfl k
  rw [← htake] at h
  change (cflSigmaWord n).foldl _ _ = _ at h
  rw [h]
  simp only [Nat.sub_self, Nat.not_lt_zero, Nat.zero_le, ↓reduceDIte]

private lemma wordProd_inv_cflDemazureWord_weight {n : ℕ} (hn : 0 < n) (k : Fin (2 * n - 1)) :
    ((weylCoxeterSystem (typeBSimplyConnectedRootDatum (2 * n - 1))
        (typeBSimplyConnectedBase (2 * n - 1))).wordProd
        (typeBWord (2 * n - 1) (cflDemazureWord n)))⁻¹ •
      TypeB.weight (2 * n - 1) k.val =
    if k.val < n - 1 then TypeB.weight (2 * n - 1) (2 * k.val + 1)
    else -TypeB.weight (2 * n - 1) (2 * (2 * n - 2 - k.val)) := by
  have h := wordProd_inv_smul_typeBSignedBasis (2 * n - 1) (cflDemazureWord n) (k, true)
  simp only [typeBSignedBasisToWeight, ite_true] at h
  rw [h, foldl_typeBSignedStep_cflDemazureWord hn k]
  by_cases hk : k.val < n - 1
  · simp [hk]
  · simp [hk]

private lemma typeB_weight_m_sub_one_sub_mem_posRootCone (m d : ℕ) (hd : d < m) :
    TypeB.weight m (m - 1 - d) ∈
      posRootCone (typeBSimplyConnectedRootDatum m) (typeBSimplyConnectedBase m) := by
  induction d with
  | zero =>
    have h0 : m - 1 - 0 < m := by omega
    have hr := root_typeBSimpleIndex_eq_weight_sub m ⟨m - 1 - 0, h0⟩
    have hw : TypeB.weight m ((m - 1 - 0) + 1) = 0 := TypeB.weight_eq_zero_of_le (by omega)
    rw [hw, sub_zero] at hr
    rw [← hr]
    exact root_mem_posRootCone_of_mem_posRoots _ _ (support_subset_posRoots _ _ (by
      simp [mem_typeBSimplyConnectedBase_support, typeBSimpleIndex_val]; omega))
  | succ d ih =>
    have ih' := ih (by omega)
    have hj : m - 1 - (d + 1) < m := by omega
    have hr := root_typeBSimpleIndex_eq_weight_sub m ⟨m - 1 - (d + 1), hj⟩
    have hstep : TypeB.weight m (m - 1 - (d + 1)) =
        (typeBSimplyConnectedRootDatum m).root (typeBSimpleIndex m ⟨m - 1 - (d + 1), hj⟩) +
          TypeB.weight m (m - 1 - d) := by
      rw [hr, show (m - 1 - (d + 1)) + 1 = m - 1 - d by omega]
      abel
    rw [hstep]
    refine (posRootCone _ _).add_mem ?_ ih'
    exact root_mem_posRootCone_of_mem_posRoots _ _ (support_subset_posRoots _ _ (by
      simp [mem_typeBSimplyConnectedBase_support, typeBSimpleIndex_val]; omega))

private lemma typeB_weight_mem_posRootCone {m i : ℕ} (hi : i < m) :
    TypeB.weight m i ∈
      posRootCone (typeBSimplyConnectedRootDatum m) (typeBSimplyConnectedBase m) := by
  have h := typeB_weight_m_sub_one_sub_mem_posRootCone m (m - 1 - i) (by omega)
  rwa [show m - 1 - (m - 1 - i) = i by omega] at h

private lemma typeB_weight_sub_add_mem_posRootCone (m x d : ℕ) (hy : x + 1 + d < m) :
    TypeB.weight m x - TypeB.weight m (x + 1 + d) ∈
      posRootCone (typeBSimplyConnectedRootDatum m) (typeBSimplyConnectedBase m) := by
  induction d with
  | zero =>
    have hr := root_typeBSimpleIndex_eq_weight_sub m ⟨x, by omega⟩
    rw [← hr]
    exact root_mem_posRootCone_of_mem_posRoots _ _ (support_subset_posRoots _ _ (by
      simp [mem_typeBSimplyConnectedBase_support, typeBSimpleIndex_val]; omega))
  | succ d ih =>
    have ih' := ih (by omega)
    have hr := root_typeBSimpleIndex_eq_weight_sub m ⟨x + 1 + d, by omega⟩
    have hstep : TypeB.weight m x - TypeB.weight m (x + 1 + (d + 1)) =
        (TypeB.weight m x - TypeB.weight m (x + 1 + d)) +
          (typeBSimplyConnectedRootDatum m).root (typeBSimpleIndex m ⟨x + 1 + d, by omega⟩) := by
      rw [hr, show x + 1 + (d + 1) = (x + 1 + d) + 1 by omega]
      abel
    rw [hstep]
    refine (posRootCone _ _).add_mem ih' ?_
    exact root_mem_posRootCone_of_mem_posRoots _ _ (support_subset_posRoots _ _ (by
      simp [mem_typeBSimplyConnectedBase_support, typeBSimpleIndex_val]; omega))

private lemma typeB_weight_sub_mem_posRootCone {m x y : ℕ} (hxy : x < y) (hy : y < m) :
    TypeB.weight m x - TypeB.weight m y ∈
      posRootCone (typeBSimplyConnectedRootDatum m) (typeBSimplyConnectedBase m) := by
  have h := typeB_weight_sub_add_mem_posRootCone m x (y - x - 1) (by omega)
  rwa [show x + 1 + (y - x - 1) = y by omega] at h

private noncomputable def cflInversionRootVec (n : ℕ) (c : FFLVIdx n) :
    Fin (2 * n - 1) → ℤ :=
  let a := 2 * n - 2 - c.col.val
  let b := 2 * n - 2 - c.row.val
  if a = b then TypeB.weight (2 * n - 1) b
  else TypeB.weight (2 * n - 1) a + TypeB.weight (2 * n - 1) b

private lemma cflInversionRootVec_injective (n : ℕ) :
    Function.Injective (cflInversionRootVec n) := by
  intro c₁ c₂ h
  have hrow₁ := c₁.row_le_col
  have hcol₁ := c₁.col_le
  have hrow₂ := c₂.row_le_col
  have hcol₂ := c₂.col_le
  have hn := c₁.rank_pos
  let a₁ := 2 * n - 2 - c₁.col.val
  let b₁ := 2 * n - 2 - c₁.row.val
  let a₂ := 2 * n - 2 - c₂.col.val
  let b₂ := 2 * n - 2 - c₂.row.val
  have hab₁ : a₁ ≤ b₁ := by omega
  have hab₂ : a₂ ≤ b₂ := by omega
  have ha₁ : a₁ < 2 * n - 1 := by omega
  have hb₁ : b₁ < 2 * n - 1 := by omega
  have ha₂ : a₂ < 2 * n - 1 := by omega
  have hb₂ : b₂ < 2 * n - 1 := by omega
  have hdot : ∀ k : ℕ, cflInversionRootVec n c₁ ⬝ᵥ TypeB.coweight (2 * n - 1) k =
      cflInversionRootVec n c₂ ⬝ᵥ TypeB.coweight (2 * n - 1) k := fun k ↦ by rw [h]
  dsimp only [cflInversionRootVec] at hdot
  by_cases h1 : a₁ = b₁ <;> by_cases h2 : a₂ = b₂
  · have hk := hdot b₁
    change (if a₁ = b₁ then TypeB.weight (2 * n - 1) b₁
        else TypeB.weight (2 * n - 1) a₁ + TypeB.weight (2 * n - 1) b₁) ⬝ᵥ
        TypeB.coweight (2 * n - 1) b₁ =
      (if a₂ = b₂ then TypeB.weight (2 * n - 1) b₂
        else TypeB.weight (2 * n - 1) a₂ + TypeB.weight (2 * n - 1) b₂) ⬝ᵥ
        TypeB.coweight (2 * n - 1) b₁ at hk
    rw [ite_eq_left h1, ite_eq_left h2, TypeB.weight_dotProduct_coweight hb₁,
      TypeB.weight_dotProduct_coweight hb₂, ite_eq_left rfl] at hk
    have hbb : b₁ = b₂ := by split_ifs at hk <;> omega
    exact FFLVIdx.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · have hk1 := hdot a₂
    have hk2 := hdot b₂
    change (if a₁ = b₁ then TypeB.weight (2 * n - 1) b₁
        else TypeB.weight (2 * n - 1) a₁ + TypeB.weight (2 * n - 1) b₁) ⬝ᵥ
        TypeB.coweight (2 * n - 1) a₂ =
      (if a₂ = b₂ then TypeB.weight (2 * n - 1) b₂
        else TypeB.weight (2 * n - 1) a₂ + TypeB.weight (2 * n - 1) b₂) ⬝ᵥ
        TypeB.coweight (2 * n - 1) a₂ at hk1
    change (if a₁ = b₁ then TypeB.weight (2 * n - 1) b₁
        else TypeB.weight (2 * n - 1) a₁ + TypeB.weight (2 * n - 1) b₁) ⬝ᵥ
        TypeB.coweight (2 * n - 1) b₂ =
      (if a₂ = b₂ then TypeB.weight (2 * n - 1) b₂
        else TypeB.weight (2 * n - 1) a₂ + TypeB.weight (2 * n - 1) b₂) ⬝ᵥ
        TypeB.coweight (2 * n - 1) b₂ at hk2
    rw [ite_eq_left h1, ite_eq_right h2, add_dotProduct,
      TypeB.weight_dotProduct_coweight hb₁, TypeB.weight_dotProduct_coweight ha₂,
      TypeB.weight_dotProduct_coweight hb₂, ite_eq_left rfl,
      ite_eq_right (show b₂ ≠ a₂ by omega)] at hk1
    rw [ite_eq_left h1, ite_eq_right h2, add_dotProduct,
      TypeB.weight_dotProduct_coweight hb₁, TypeB.weight_dotProduct_coweight ha₂,
      TypeB.weight_dotProduct_coweight hb₂, ite_eq_left rfl,
      ite_eq_right (show a₂ ≠ b₂ by omega)] at hk2
    exfalso; split_ifs at hk1 hk2 <;> omega
  · have hk1 := hdot a₁
    have hk2 := hdot b₁
    change (if a₁ = b₁ then TypeB.weight (2 * n - 1) b₁
        else TypeB.weight (2 * n - 1) a₁ + TypeB.weight (2 * n - 1) b₁) ⬝ᵥ
        TypeB.coweight (2 * n - 1) a₁ =
      (if a₂ = b₂ then TypeB.weight (2 * n - 1) b₂
        else TypeB.weight (2 * n - 1) a₂ + TypeB.weight (2 * n - 1) b₂) ⬝ᵥ
        TypeB.coweight (2 * n - 1) a₁ at hk1
    change (if a₁ = b₁ then TypeB.weight (2 * n - 1) b₁
        else TypeB.weight (2 * n - 1) a₁ + TypeB.weight (2 * n - 1) b₁) ⬝ᵥ
        TypeB.coweight (2 * n - 1) b₁ =
      (if a₂ = b₂ then TypeB.weight (2 * n - 1) b₂
        else TypeB.weight (2 * n - 1) a₂ + TypeB.weight (2 * n - 1) b₂) ⬝ᵥ
        TypeB.coweight (2 * n - 1) b₁ at hk2
    rw [ite_eq_right h1, ite_eq_left h2, add_dotProduct,
      TypeB.weight_dotProduct_coweight ha₁, TypeB.weight_dotProduct_coweight hb₁,
      TypeB.weight_dotProduct_coweight hb₂, ite_eq_left rfl,
      ite_eq_right (show b₁ ≠ a₁ by omega)] at hk1
    rw [ite_eq_right h1, ite_eq_left h2, add_dotProduct,
      TypeB.weight_dotProduct_coweight ha₁, TypeB.weight_dotProduct_coweight hb₁,
      TypeB.weight_dotProduct_coweight hb₂, ite_eq_left rfl,
      ite_eq_right (show a₁ ≠ b₁ by omega)] at hk2
    exfalso; split_ifs at hk1 hk2 <;> omega
  · have hk1 := hdot a₁
    have hk2 := hdot b₁
    change (if a₁ = b₁ then TypeB.weight (2 * n - 1) b₁
        else TypeB.weight (2 * n - 1) a₁ + TypeB.weight (2 * n - 1) b₁) ⬝ᵥ
        TypeB.coweight (2 * n - 1) a₁ =
      (if a₂ = b₂ then TypeB.weight (2 * n - 1) b₂
        else TypeB.weight (2 * n - 1) a₂ + TypeB.weight (2 * n - 1) b₂) ⬝ᵥ
        TypeB.coweight (2 * n - 1) a₁ at hk1
    change (if a₁ = b₁ then TypeB.weight (2 * n - 1) b₁
        else TypeB.weight (2 * n - 1) a₁ + TypeB.weight (2 * n - 1) b₁) ⬝ᵥ
        TypeB.coweight (2 * n - 1) b₁ =
      (if a₂ = b₂ then TypeB.weight (2 * n - 1) b₂
        else TypeB.weight (2 * n - 1) a₂ + TypeB.weight (2 * n - 1) b₂) ⬝ᵥ
        TypeB.coweight (2 * n - 1) b₁ at hk2
    rw [ite_eq_right h1, ite_eq_right h2, add_dotProduct, add_dotProduct,
      TypeB.weight_dotProduct_coweight ha₁, TypeB.weight_dotProduct_coweight hb₁,
      TypeB.weight_dotProduct_coweight ha₂, TypeB.weight_dotProduct_coweight hb₂,
      ite_eq_left rfl, ite_eq_right (show b₁ ≠ a₁ by omega)] at hk1
    rw [ite_eq_right h1, ite_eq_right h2, add_dotProduct, add_dotProduct,
      TypeB.weight_dotProduct_coweight ha₁, TypeB.weight_dotProduct_coweight hb₁,
      TypeB.weight_dotProduct_coweight ha₂, TypeB.weight_dotProduct_coweight hb₂,
      ite_eq_left rfl, ite_eq_right (show a₁ ≠ b₁ by omega)] at hk2
    have ha_eq : a₁ = a₂ ∧ b₁ = b₂ := by split_ifs at hk1 hk2 <;> omega
    exact FFLVIdx.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private lemma cflInversionRootVec_mem_vectorInversions (n : ℕ) (c : FFLVIdx n) :
    let m := 2 * n - 1
    let P := typeBSimplyConnectedRootDatum m
    let b := typeBSimplyConnectedBase m
    let w := (weylCoxeterSystem P b).wordProd (typeBWord m (cflDemazureWord n))
    cflInversionRootVec n c ∈
      (P.root '' posRoots P b) ∩ {α | w⁻¹ • α ∈ P.root '' negRoots P b} := by
  intro m P b w
  have hn := c.rank_pos
  have hrow := c.row_lt
  have hcol := c.col_le
  have hsum := c.sum_le
  have hle := c.row_le_col
  let a := 2 * n - 2 - c.col.val
  let b' := 2 * n - 2 - c.row.val
  have ha_lt : a < m := by omega
  have hb_lt : b' < m := by omega
  have hmem_range : cflInversionRootVec n c ∈ Set.range P.root := by
    rw [mem_range_root_typeBSimplyConnectedRootDatum_iff]
    by_cases hab : a = b'
    · refine ⟨⟨b', by omega⟩, ⟨b', by omega⟩, (TypeB.isPair_iff _ _).mpr (Or.inl rfl), ?_⟩
      change (if a = b' then TypeB.weight m b' else TypeB.weight m a + TypeB.weight m b') = _
      rw [ite_eq_left hab, TypeB.rootOfPair_self, TypeB.signedWeight_def, TypeB.sgn_def,
        TypeB.axis_def]
      simp [show b' < m by omega]
    · refine ⟨⟨a, by omega⟩, ⟨b', by omega⟩, (TypeB.isPair_iff _ _).mpr (Or.inr (by
        simp [TypeB.axis_def, show a < m by omega, show b' < m by omega]; omega)), ?_⟩
      change (if a = b' then TypeB.weight m b' else TypeB.weight m a + TypeB.weight m b') = _
      rw [ite_eq_right hab, TypeB.rootOfPair_of_ne (Fin.ne_of_val_ne (by dsimp; omega))]
      simp only [TypeB.signedWeight_def, TypeB.sgn_def, TypeB.axis_def,
        show a < m by omega, show b' < m by omega, ite_true, one_smul]
  obtain ⟨i, hi_eq⟩ := hmem_range
  have hi_pos : i ∈ posRoots P b := by
    rw [mem_posRoots_iff_root_mem_posRootCone, hi_eq]
    dsimp only [cflInversionRootVec]
    split_ifs
    · exact typeB_weight_mem_posRootCone hb_lt
    · exact (posRootCone P b).add_mem (typeB_weight_mem_posRootCone ha_lt)
        (typeB_weight_mem_posRootCone hb_lt)
  refine ⟨⟨i, hi_pos, hi_eq⟩, ?_⟩
  let j := P.weylGroupToPerm w⁻¹ i
  have hj_eq : w⁻¹ • cflInversionRootVec n c = P.root j := by
    rw [← hi_eq, P.weylGroup_apply_root]
  have hneg_cone : -(w⁻¹ • cflInversionRootVec n c) ∈ posRootCone P b := by
    have hb_ge : n - 1 ≤ b' := by omega
    have hw_b : w⁻¹ • TypeB.weight m b' = -TypeB.weight m (2 * (2 * n - 2 - b')) := by
      have h := wordProd_inv_cflDemazureWord_weight hn ⟨b', hb_lt⟩
      dsimp only at h
      rw [ite_eq_right (show ¬ b' < n - 1 by omega)] at h
      exact h
    change -(w⁻¹ • (if a = b' then TypeB.weight m b'
      else TypeB.weight m a + TypeB.weight m b')) ∈ posRootCone P b
    by_cases hab : a = b'
    · rw [ite_eq_left hab, hw_b, neg_neg]
      exact typeB_weight_mem_posRootCone (by omega)
    · rw [ite_eq_right hab, smul_add, hw_b]
      by_cases ha_lt' : a < n - 1
      · have hw_a : w⁻¹ • TypeB.weight m a = TypeB.weight m (2 * a + 1) := by
          have h := wordProd_inv_cflDemazureWord_weight hn ⟨a, ha_lt⟩
          dsimp only at h
          rw [ite_eq_left ha_lt'] at h
          exact h
        rw [hw_a, show -(TypeB.weight m (2 * a + 1) + -TypeB.weight m (2 * (2 * n - 2 - b'))) =
          TypeB.weight m (2 * (2 * n - 2 - b')) - TypeB.weight m (2 * a + 1) by abel]
        exact typeB_weight_sub_mem_posRootCone (by omega) (by omega)
      · have hw_a : w⁻¹ • TypeB.weight m a = -TypeB.weight m (2 * (2 * n - 2 - a)) := by
          have h := wordProd_inv_cflDemazureWord_weight hn ⟨a, ha_lt⟩
          dsimp only at h
          rw [ite_eq_right ha_lt'] at h
          exact h
        rw [hw_a, show -(-TypeB.weight m (2 * (2 * n - 2 - a)) +
          -TypeB.weight m (2 * (2 * n - 2 - b'))) =
          TypeB.weight m (2 * (2 * n - 2 - a)) + TypeB.weight m (2 * (2 * n - 2 - b')) by abel]
        exact (posRootCone P b).add_mem
          (typeB_weight_mem_posRootCone (by omega))
          (typeB_weight_mem_posRootCone (by omega))
  refine ⟨j, ?_, hj_eq.symm⟩
  rw [← not_mem_posRoots_iff_mem_negRoots, mem_posRoots_iff_root_mem_posRootCone]
  intro hj_cone
  rw [hj_eq] at hneg_cone
  exact P.ne_zero j (eq_zero_of_add_eq_zero_of_mem_posRootCone P b hj_cone hneg_cone
    (add_neg_cancel _))

/-- The Cleusters--Fourier--Lerner Demazure word `typeBWord (2 * n - 1) (cflDemazureWord n)` is
reduced in type `B_{2n-1}`. -/
theorem isReduced_typeBWord_cflDemazureWord (n : ℕ) :
    (weylCoxeterSystem (typeBSimplyConnectedRootDatum (2 * n - 1))
      (typeBSimplyConnectedBase (2 * n - 1))).IsReduced
        (typeBWord (2 * n - 1) (cflDemazureWord n)) := by
  let m := 2 * n - 1
  let P := typeBSimplyConnectedRootDatum m
  let b := typeBSimplyConnectedBase m
  let cs := weylCoxeterSystem P b
  let l := typeBWord m (cflDemazureWord n)
  have hle : cs.length (cs.wordProd l) ≤ l.length := cs.length_wordProd_le l
  have hge : l.length ≤ cs.length (cs.wordProd l) := by
    rw [length_typeBWord, length_cflDemazureWord, length_weylCoxeterSystem_eq,
      ← ncard_inversions_inv, ncard_inversions_eq_ncard_vector_inversions]
    have hcard : Fintype.card (FFLVIdx n) = n ^ 2 := card_fflvIdx n
    rw [← hcard]
    have hinj : Set.InjOn (cflInversionRootVec n) (Finset.univ : Finset (FFLVIdx n)) :=
      fun x _ y _ h ↦ cflInversionRootVec_injective n h
    have hmap : cflInversionRootVec n '' ((Finset.univ : Finset (FFLVIdx n)) : Set (FFLVIdx n)) ⊆
        (P.root '' posRoots P b) ∩
          {α | (cs.wordProd l)⁻¹ • α ∈ P.root '' negRoots P b} := by
      rintro _ ⟨c, -, rfl⟩
      exact cflInversionRootVec_mem_vectorInversions n c
    have hfin : ((P.root '' posRoots P b) ∩
        {α | (cs.wordProd l)⁻¹ • α ∈ P.root '' negRoots P b}).Finite :=
      ((posRoots_finite P b).image P.root).inter_of_left _
    have hncard := Set.ncard_le_ncard hmap hfin
    rwa [hinj.ncard_image, Set.ncard_coe_finset, Finset.card_univ] at hncard
  exact Nat.le_antisymm hle hge

/-- The Cleusters--Fourier--Lerner Demazure word `typeCWord (2 * n - 1) (cflDemazureWord n)` is
reduced in type `C_{2n-1}`. -/
theorem isReduced_typeCWord_cflDemazureWord (n : ℕ) :
    (weylCoxeterSystem (typeCSimplyConnectedRootDatum (2 * n - 1))
      (typeCSimplyConnectedBase (2 * n - 1))).IsReduced
        (typeCWord (2 * n - 1) (cflDemazureWord n)) :=
  (isReduced_typeCWord_iff_isReduced_typeBWord (2 * n - 1) (cflDemazureWord n)).mpr
    (isReduced_typeBWord_cflDemazureWord n)

/-- Existence of a Bourbaki-indexed tail extending `cflDemazureWord n` to a reduced word for the
longest Weyl element in type `B_{2n-1}`. -/
theorem exists_longest_extension_typeB_cflDemazureWord (n : ℕ) :
    ∃ tail : List (Fin (2 * n - 1)),
      (weylCoxeterSystem (typeBSimplyConnectedRootDatum (2 * n - 1))
        (typeBSimplyConnectedBase (2 * n - 1))).IsReduced
          (typeBWord (2 * n - 1) (cflDemazureWord n ++ tail)) ∧
      (weylCoxeterSystem (typeBSimplyConnectedRootDatum (2 * n - 1))
        (typeBSimplyConnectedBase (2 * n - 1))).wordProd
          (typeBWord (2 * n - 1) (cflDemazureWord n ++ tail)) =
        longestWeyl (typeBSimplyConnectedRootDatum (2 * n - 1))
          (typeBSimplyConnectedBase (2 * n - 1)) := by
  obtain ⟨tailB, hredB, hlongB⟩ := exists_longest_extension_of_isReduced
    (typeBSimplyConnectedRootDatum (2 * n - 1)) (typeBSimplyConnectedBase (2 * n - 1))
    (isReduced_typeBWord_cflDemazureWord n)
  obtain ⟨tail, rfl⟩ := typeBWord_eq_of_support_list (2 * n - 1) tailB
  refine ⟨tail, ?_, ?_⟩ <;> rwa [typeBWord_append]

/-- Existence of a Bourbaki-indexed tail extending `cflDemazureWord n` to a reduced word for the
longest Weyl element in type `C_{2n-1}`. -/
theorem exists_longest_extension_typeC_cflDemazureWord (n : ℕ) :
    ∃ tail : List (Fin (2 * n - 1)),
      (weylCoxeterSystem (typeCSimplyConnectedRootDatum (2 * n - 1))
        (typeCSimplyConnectedBase (2 * n - 1))).IsReduced
          (typeCWord (2 * n - 1) (cflDemazureWord n ++ tail)) ∧
      (weylCoxeterSystem (typeCSimplyConnectedRootDatum (2 * n - 1))
        (typeCSimplyConnectedBase (2 * n - 1))).wordProd
          (typeCWord (2 * n - 1) (cflDemazureWord n ++ tail)) =
        longestWeyl (typeCSimplyConnectedRootDatum (2 * n - 1))
          (typeCSimplyConnectedBase (2 * n - 1)) := by
  obtain ⟨tail, hredB, hlongB⟩ := exists_longest_extension_typeB_cflDemazureWord n
  refine ⟨tail, ?_, ?_⟩
  · rwa [isReduced_typeCWord_iff_isReduced_typeBWord]
  · rwa [wordProd_typeCWord_eq_longestWeyl_iff]

end DemazureWordReduced

end DemazureString
