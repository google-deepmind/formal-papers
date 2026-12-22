module

public import PaperLib.GroupTheory.WreathProduct.SylowSymmetric
public import PaperLib.GroupTheory.SylowIntersection.CycleMarkov
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Wreath Prime-Order Generating Polynomials and Chernoff/Factorial Bounds

This module defines the recursive prime-order generating polynomial
`Polynomial.wreathPrimeOrderPoly p r` for the iterated cyclic wreath product
`iteratedCyclicWreath p r`, proves that its $k$-th coefficient counts prime-order elements moving
$p k$ points, derives the coefficientwise domination for `sylowWreathSubgroup p n`, and
establishes the Chernoff and factorial ratio bounds.

## Main declarations

- `Polynomial.wreathPrimeOrderPoly`,
  `TauCeti.PermutationWreathProduct.coeff_wreathPrimeOrderPoly`,
  `TauCeti.PermutationWreathProduct.natCard_sylowWreath_cycleType_le_coeff_prod`,
  `TauCeti.PermutationWreathProduct.natCard_sylowWreath_cycleType_le_exp_pow`,
  `TauCeti.PermutationWreathProduct.sylowWreath_cycleType_ratio_le`.

## References

* Francesca Lisi, Luca Sabatini, *Sylow subgroups for distinct primes and intersection of
  nilpotent subgroups*, arXiv:2505.21222 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Pointwise Polynomial

namespace Polynomial

/-! ### 1. Exact wreath generating polynomial -/

/-- Exact prime-order generating polynomial $F_{p, r}(X)$ for `iteratedCyclicWreath p r`, defined
recursively by $F_{p, 0} = 1$ and
$F_{p, r + 1} = F_{p, r}^p + (p - 1) p^{p^r - 1} X^{p^r}$. -/
noncomputable def wreathPrimeOrderPoly (p : ℕ) : ℕ → Polynomial ℕ
  | 0 => 1
  | r + 1 =>
    (wreathPrimeOrderPoly p r) ^ p +
      Polynomial.C ((p - 1) * p ^ (p ^ r - 1)) * Polynomial.X ^ (p ^ r)

/-- Definitional unfolding of `Polynomial.wreathPrimeOrderPoly p 0`. -/
@[simp, grind =]
theorem wreathPrimeOrderPoly_zero (p : ℕ) : wreathPrimeOrderPoly p 0 = 1 := rfl

/-- Definitional unfolding of `Polynomial.wreathPrimeOrderPoly p (r + 1)`. -/
@[simp, grind =]
theorem wreathPrimeOrderPoly_succ (p r : ℕ) :
    wreathPrimeOrderPoly p (r + 1) =
      (wreathPrimeOrderPoly p r) ^ p +
        Polynomial.C ((p - 1) * p ^ (p ^ r - 1)) * Polynomial.X ^ (p ^ r) := rfl

/-- `Polynomial.wreathPrimeOrderPoly p r` has constant term `1` for every `p ≥ 1` and `r`. -/
theorem coeff_zero_wreathPrimeOrderPoly (p r : ℕ) [NeZero p] :
    (wreathPrimeOrderPoly p r).coeff 0 = 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [wreathPrimeOrderPoly_succ, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
      ite_eq_right (pow_ne_zero r (NeZero.ne p)).symm, add_zero, Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero, ih, one_pow]

end Polynomial

namespace TauCeti.PermutationWreathProduct

open PaperLib.PermutationWreathProduct
open Polynomial (wreathPrimeOrderPoly wreathPrimeOrderPoly_zero wreathPrimeOrderPoly_succ
  coeff_zero_wreathPrimeOrderPoly)

private lemma card_support_permCongr {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (σ : Equiv.Perm α) :
    (Equiv.permCongr e σ).supportFinset.card = σ.supportFinset.card :=
  Finset.card_bij (fun b _ ↦ e.symm b)
    (fun _ hb ↦ by
      simp only [Equiv.Perm.mem_supportFinset_iff, Equiv.permCongr_apply] at hb ⊢
      exact fun h ↦ hb (by rw [h, Equiv.apply_symm_apply]))
    (fun _ _ _ _ hab ↦ e.symm.injective hab)
    (fun a ha ↦ ⟨e a, by
      simp only [Equiv.Perm.mem_supportFinset_iff, Equiv.permCongr_apply, Equiv.symm_apply_apply]
          at ha ⊢
      exact fun h ↦ ha (e.injective h), Equiv.symm_apply_apply e a⟩)

private lemma card_pi_pow_prime_eq_coeff_prod {p : ℕ} [hp : Fact p.Prime] :
    ∀ (m : ℕ) (D : Fin m → Type) [∀ i, Group (D i)] [∀ i, Finite (D i)]
      (N : Fin m → ℕ) (φ : ∀ i, D i →* Equiv.Perm (Fin (N i))) (F : Fin m → Polynomial ℕ),
      (∀ i j, (F i).coeff j =
        Nat.card {h : D i | h ^ p = 1 ∧ (φ i h).supportFinset.card = p * j}) →
      ∀ k, (∏ i : Fin m, F i).coeff k =
        Nat.card {g : ∀ i : Fin m, D i |
          (∀ i, (g i) ^ p = 1) ∧ ∑ i : Fin m, (φ i (g i)).supportFinset.card = p * k}
  | 0, D, _, _, N, φ, _, _, k => by
    classical
    rw [Finset.univ_eq_empty, Finset.prod_empty, Polynomial.coeff_one]
    split_ifs with hk
    · subst hk; rw [Nat.card_eq_fintype_card]
      exact (Fintype.card_eq_one_iff.mpr ⟨⟨fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩,
        fun _ ↦ Subtype.ext (funext fun i ↦ i.elim0)⟩).symm
    · have hemp : IsEmpty {g : ∀ i : Fin 0, D i |
          (∀ i, (g i) ^ p = 1) ∧ ∑ i ∈ ∅, (φ i (g i)).supportFinset.card = p * k} :=
        ⟨fun g ↦ by
          have h0 : (0 : ℕ) = p * k := by simpa using g.property.2
          exact hk ((mul_eq_zero.mp h0.symm).resolve_left hp.out.ne_zero)⟩
      rw [Nat.card_of_isEmpty]
  | m + 1, D, _, _, N, φ, F, hF, k => by
    classical
    let _ : ∀ i, Fintype (D i) := fun i ↦ Fintype.ofFinite (D i)
    rw [Fin.prod_univ_succ, Polynomial.coeff_mul]
    simp_rw [hF 0, card_pi_pow_prime_eq_coeff_prod m (fun i ↦ D i.succ) (fun i ↦ N i.succ)
      (fun i ↦ φ i.succ) (fun i ↦ F i.succ) (fun i ↦ hF i.succ)]
    let T := {g : ∀ i : Fin (m + 1), D i |
      (∀ i, (g i) ^ p = 1) ∧ ∑ i : Fin (m + 1), (φ i (g i)).supportFinset.card = p * k}
    have hdvd0 : ∀ g : T, p ∣ (φ 0 (g.val 0)).supportFinset.card := fun g ↦ by
      have hpp : (φ 0 (g.val 0)) ^ p = 1 := by rw [← map_pow, g.property.1 0, map_one]
      rw [Equiv.Perm.card_support_of_cycleType_replicate
        (Equiv.Perm.cycleType_of_pow_prime_eq_one hpp)]
      exact dvd_mul_right p _
    let f_map (g : T) : ℕ × ℕ :=
      ((φ 0 (g.val 0)).supportFinset.card / p, k - (φ 0 (g.val 0)).supportFinset.card / p)
    have hf_mem : ∀ g : T, f_map g ∈ Finset.antidiagonal k := fun g ↦
      Finset.mem_antidiagonal.mpr (Nat.add_sub_cancel' <| (Nat.div_le_iff_le_mul_add_pred
        hp.out.pos).mpr <| by
        have hle : (φ 0 (g.val 0)).supportFinset.card ≤ p * k := by
          rw [← g.property.2]; exact Finset.single_le_sum (f :=
              fun i ↦ (φ i (g.val i)).supportFinset.card)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
        omega)
    symm
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (f := f_map) (t := Finset.antidiagonal k)
        (fun g _ ↦ hf_mem g)]
    refine Finset.sum_congr rfl fun xy hxy ↦ ?_
    have hsum : xy.1 + xy.2 = k := Finset.mem_antidiagonal.mp hxy
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Fintype.card_prod, ← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun g ↦
          have h0 : (φ 0 (g.val.val 0)).supportFinset.card = p * xy.1 := by
            have := congrArg Prod.fst (Finset.mem_filter.mp g.property).2
            dsimp only [f_map] at this; rw [← this, Nat.mul_div_cancel' (hdvd0 g.val)]
          ⟨⟨g.val.val 0, g.val.property.1 0, h0⟩, ⟨fun i ↦ g.val.val i.succ, fun i ↦
              g.val.property.1 i.succ, by
            have hs := g.val.property.2; rw [Fin.sum_univ_succ, h0] at hs; nlinarith⟩⟩
        invFun := fun ab ↦
          let g : ∀ i : Fin (m + 1), D i := Fin.cons ab.1.val ab.2.val
          ⟨⟨g, ⟨Fin.cases ab.1.property.1 ab.2.property.1, by
              rw [Fin.sum_univ_succ]; simp only [g, Fin.cons_zero, Fin.cons_succ]
              rw [ab.1.property.2, ab.2.property.2, ← mul_add, hsum]⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext
              (by dsimp only [f_map, g]; rw [Fin.cons_zero, ab.1.property.2,
                Nat.mul_div_cancel_left _ hp.out.pos])
              (by dsimp only [f_map, g]; rw [Fin.cons_zero, ab.1.property.2,
                Nat.mul_div_cancel_left _ hp.out.pos]; omega)⟩⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext (funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i))
        right_inv := fun _ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext (funext fun _ ↦ rfl)) }

private lemma pow_left_eq_list_prod {D Q X : Type*} [Group D] [Group Q] [MulAction Q X]
    (w : PermutationWreathProduct D Q X) :
    ∀ (m : ℕ) (x : X), (w ^ m).left x =
      (List.ofFn fun i : Fin m ↦ w.left ((w.right ^ i.val)⁻¹ • x)).prod
  | 0, _ => by simp
  | m + 1, x => by
    rw [pow_succ', PermutationWreathProduct.mul_left, pow_left_eq_list_prod w m (w.right⁻¹ • x),
      List.ofFn_succ, List.prod_cons]
    congr 1
    · simp
    · congr 1
      refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
      simp only [List.length_ofFn] at hi1; rw [List.getElem_ofFn, List.getElem_ofFn]; dsimp only
      rw [← mul_smul, ← mul_inv_rev, ← pow_succ']; rfl

private lemma card_base_pow_eq_one_of_right_ne_one {D : Type*} [Group D] [Fintype D]
    {p : ℕ} [hp : Fact p.Prime] {c : Multiplicative (ZMod p)} (hc : c ≠ 1) :
    Nat.card {f : ZMod p → D |
      (SemidirectProduct.mk f c : PermutationWreathProduct D (Multiplicative (ZMod p)) (ZMod p)) ^ p
        = 1} = Fintype.card D ^ (p - 1) := by
  classical
  let _ : NeZero p := ⟨hp.out.ne_zero⟩
  have hc0 : c.toAdd ≠ 0 := fun h ↦ hc (Multiplicative.toAdd.injective (by simpa using h))
  have hc_ndvd : ¬ p ∣ c.toAdd.val := Nat.not_dvd_of_pos_of_lt
    (Nat.pos_of_ne_zero fun h ↦ hc0 (by rw [← ZMod.natCast_zmod_val c.toAdd, h, Nat.cast_zero]))
    c.toAdd.val_lt
  let orb : Fin p ≃ ZMod p :=
    Equiv.ofBijective (fun i : Fin p ↦ (c ^ i.val)⁻¹ • (0 : ZMod p)) <|
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij ↦ by
        dsimp only at hij
        have hsmul : ∀ k : ℕ, ((c ^ k)⁻¹ • (0 : ZMod p)) = -((k : ZMod p) * c.toAdd) := fun k ↦ by
          change (c ^ k)⁻¹.toAdd + (0 : ZMod p) = -((k : ZMod p) * c.toAdd)
          simp [toAdd_inv, toAdd_pow, nsmul_eq_mul]
        rw [hsmul, hsmul, neg_inj] at hij
        have hmod : i.val * c.toAdd.val ≡ j.val * c.toAdd.val [MOD p] :=
          (ZMod.natCast_eq_natCast_iff _ _ _).mp
            (by simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using hij)
        have h1 : i.val % p = j.val % p :=
          hmod.cancel_right_of_coprime (hp.out.coprime_iff_not_dvd.mpr hc_ndvd)
        rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at h1
        exact Fin.ext h1, by simp⟩
  have hcp : c ^ p = 1 := Multiplicative.toAdd.injective (by simp [toAdd_pow])
  have hprod_cond : ∀ f : ZMod p → D,
      (SemidirectProduct.mk f c :
          PermutationWreathProduct D (Multiplicative (ZMod p)) (ZMod p)) ^ p = 1 ↔
        (List.ofFn fun i : Fin p ↦ f (orb i)).prod = 1 := fun f ↦ by
    let w : PermutationWreathProduct D (Multiplicative (ZMod p)) (ZMod p) :=
      SemidirectProduct.mk f c
    refine ⟨fun hw ↦ ?_, fun h0 ↦ ?_⟩
    · have h0 := congrArg (fun z : PermutationWreathProduct D (Multiplicative (ZMod p)) (ZMod p) ↦
        z.left (0 : ZMod p)) hw
      simpa [w, pow_left_eq_list_prod, orb] using h0
    · refine SemidirectProduct.ext (funext fun x ↦ ?_) (by
        change SemidirectProduct.rightHom (w ^ p) = 1; rw [map_pow]; exact hcp)
      obtain ⟨j, rfl⟩ := orb.surjective x
      have hshift : (List.ofFn fun i : Fin p ↦ w.left ((w.right ^ i.val)⁻¹ • orb j)) =
          (List.ofFn fun i : Fin p ↦ f (orb i)).drop j.val ++
            (List.ofFn fun i : Fin p ↦ f (orb i)).take j.val := by
        refine List.ext_getElem (by simp [Nat.sub_add_cancel j.isLt.le]) fun k hk1 _ ↦ ?_
        simp only [List.length_ofFn] at hk1
        have hpow_orb : (w.right ^ k)⁻¹ • orb j =
            orb ⟨(j.val + k) % p, Nat.mod_lt _ hp.out.pos⟩ := by
          change (c ^ k)⁻¹ • ((c ^ j.val)⁻¹ • (0 : ZMod p)) =
              (c ^ ((j.val + k) % p))⁻¹ • (0 : ZMod p)
          rw [← mul_smul, ← mul_inv_rev, ← pow_add,
            show c ^ (j.val + k) = c ^ ((j.val + k) % p) by
              conv_lhs => rw [← Nat.div_add_mod (j.val + k) p]
              rw [pow_add, pow_mul, hcp, one_pow, one_mul]]
        rw [List.getElem_ofFn]
        by_cases hkj : k < p - j.val
        · rw [List.getElem_append_left (by simp [hkj]), List.getElem_drop, List.getElem_ofFn]
          simpa [w, Nat.mod_eq_of_lt (show j.val + k < p by omega)] using congrArg f hpow_orb
        · rw [List.getElem_append_right (by simp; omega), List.getElem_take, List.getElem_ofFn]
          have hmod : (j.val + k) % p = j.val + k - p := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          simpa [w, hmod, show k - (p - j.val) = j.val + k - p by omega] using congrArg f hpow_orb
      rw [pow_left_eq_list_prod, hshift, List.prod_append]
      have htd : ((List.ofFn fun i : Fin p ↦ f (orb i)).take j.val).prod *
          ((List.ofFn fun i : Fin p ↦ f (orb i)).drop j.val).prod = 1 := by
        rw [← List.prod_append, List.take_append_drop]; exact h0
      calc _ = ((List.ofFn fun i : Fin p ↦ f (orb i)).take j.val).prod⁻¹ *
          (((List.ofFn fun i : Fin p ↦ f (orb i)).take j.val).prod *
            ((List.ofFn fun i : Fin p ↦ f (orb i)).drop j.val).prod) *
          ((List.ofFn fun i : Fin p ↦ f (orb i)).take j.val).prod := by group
        _ = 1 := by rw [htd]; group
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.one_le
  let lastIdx : Fin p := ⟨p - 1, by omega⟩
  have hbij : Nat.card {f : ZMod p → D | (SemidirectProduct.mk f c :
        PermutationWreathProduct D (Multiplicative (ZMod p)) (ZMod p)) ^ p = 1} =
      Nat.card (Fin (p - 1) → D) :=
    Nat.card_congr
      { toFun := fun f i ↦ f.val (orb ⟨i.val, by omega⟩)
        invFun := fun g ↦
          ⟨fun x ↦ if h : (orb.symm x).val < p - 1 then g ⟨(orb.symm x).val, h⟩
              else (List.ofFn g).prod⁻¹,
            (hprod_cond _).mpr <| by
              have hlist : (List.ofFn fun i : Fin p ↦
                  if h : (orb.symm (orb i)).val < p - 1 then g ⟨(orb.symm (orb i)).val, h⟩
                  else (List.ofFn g).prod⁻¹) = List.ofFn g ++ [(List.ofFn g).prod⁻¹] := by
                refine List.ext_getElem (by simp [hp1]) fun k hk1 _ ↦ ?_
                simp only [List.length_ofFn] at hk1; rw [List.getElem_ofFn, Equiv.symm_apply_apply]
                by_cases hk' : k < p - 1
                · rw [dite_eq_left hk', List.getElem_append_left (by simp [hk']), List.getElem_ofFn]
                · rw [dite_eq_right hk', List.getElem_append_right (by simp; omega)]
                  simp [show k = p - 1 by omega]
              rw [hlist, List.prod_append, List.prod_singleton, mul_inv_cancel]⟩
        left_inv := fun f ↦ Subtype.ext <| funext fun x ↦ by
          dsimp only; have hf := (hprod_cond f.val).mp f.property
          by_cases hx : (orb.symm x).val < p - 1
          · rw [dite_eq_left hx, show (⟨(orb.symm x).val, by omega⟩ : Fin p) = orb.symm x from
              Fin.ext rfl, Equiv.apply_symm_apply]
          · rw [dite_eq_right hx]
            have hxlt : (orb.symm x).val < p := (orb.symm x).isLt
            have hlast : orb.symm x = lastIdx := Fin.ext (show (orb.symm x).val = p - 1 by omega)
            have hsplit : (List.ofFn fun i : Fin p ↦ f.val (orb i)) =
                (List.ofFn fun i : Fin (p - 1) ↦ f.val (orb ⟨i.val, by omega⟩)) ++
                  [f.val (orb lastIdx)] := by
              refine List.ext_getElem (by simp [hp1]) fun k hk1 _ ↦ ?_
              simp only [List.length_ofFn] at hk1; rw [List.getElem_ofFn]
              by_cases hk' : k < p - 1
              · rw [List.getElem_append_left (by simp [hk']), List.getElem_ofFn]
              · rw [List.getElem_append_right (by simp; omega)]
                simp [show k = p - 1 by omega, lastIdx]
            rw [hsplit, List.prod_append, List.prod_singleton,
              show orb lastIdx = x by rw [← hlast, Equiv.apply_symm_apply]] at hf
            exact inv_eq_of_mul_eq_one_right hf
        right_inv := fun _ ↦ funext fun i ↦ by simp [Equiv.symm_apply_apply, i.isLt] }
  rw [hbij, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

private lemma card_wreath_step {D : Type} [Group D] [Fintype D]
    {p m : ℕ} [hp : Fact p.Prime] [NeZero p]
    (φ : D →* Equiv.Perm (Fin m)) (F : Polynomial ℕ)
    (hF : ∀ j, F.coeff j = Nat.card {h : D | h ^ p = 1 ∧ (φ h).supportFinset.card = p * j})
    (hD : Fintype.card D ^ (p - 1) = p ^ (m - 1)) (k : ℕ) :
    (F ^ p + Polynomial.C ((p - 1) * p ^ (m - 1)) * Polynomial.X ^ m).coeff k =
      Nat.card {g : PermutationWreathProduct D (Multiplicative (ZMod p)) (ZMod p) |
        g ^ p = 1 ∧ (imprimitivePermHom φ g).supportFinset.card = p * k} := by
  classical
  let W := PermutationWreathProduct D (Multiplicative (ZMod p)) (ZMod p)
  let _ : Fintype W := Fintype.ofEquiv ((ZMod p → D) × Multiplicative (ZMod p))
    (SemidirectProduct.equivProd : W ≃ _).symm
  rw [Polynomial.coeff_add]
  let S : Set W := {g : W | g ^ p = 1 ∧ (imprimitivePermHom φ g).supportFinset.card = p * k}
  let S₁ : Set W := {g : W | g ^ p = 1 ∧ (imprimitivePermHom φ g).supportFinset.card = p * k ∧
    g.right = 1}
  let S₂ : Set W := {g : W | g ^ p = 1 ∧ (imprimitivePermHom φ g).supportFinset.card = p * k ∧
    g.right ≠ 1}
  have hsplit : Nat.card S = Nat.card S₁ + Nat.card S₂ := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      ← Fintype.card_sum]
    exact Fintype.card_congr
      { toFun := fun g ↦ if h : g.val.right = 1 then Sum.inl ⟨g.val, g.property.1, g.property.2, h⟩
          else Sum.inr ⟨g.val, g.property.1, g.property.2, h⟩
        invFun := fun s ↦ match s with
          | Sum.inl g => ⟨g.val, g.property.1, g.property.2.1⟩ | Sum.inr g => ⟨g.val,
              g.property.1, g.property.2.1⟩
        left_inv := fun g ↦ by
          dsimp only; by_cases h : g.val.right = 1
          · rw [dite_eq_left h]
          · rw [dite_eq_right h]
        right_inv := fun s ↦ by cases s with | inl g => simp [g.property.2.2] | inr g => simp
            [g.property.2.2] }
  rw [hsplit]; congr 1
  · let eZ : Fin p ≃ ZMod p := (ZMod.finEquiv p).toEquiv
    have hFp : (F ^ p).coeff k =
        Nat.card {f : Fin p → D |
          (∀ i, (f i) ^ p = 1) ∧ ∑ i : Fin p, (φ (f i)).supportFinset.card = p * k} := by
      rw [show F ^ p = ∏ _i : Fin p, F by simp]
      exact card_pi_pow_prime_eq_coeff_prod p (fun _ ↦ D) (fun _ ↦ m) (fun _ ↦ φ)
        (fun _ ↦ F) (fun _ ↦ hF) k
    rw [hFp]
    have hsupp_eq : ∀ g : W, g.right = 1 → (imprimitivePermHom φ g).supportFinset.card =
        ∑ i : Fin p, (φ (g.left (eZ i))).supportFinset.card := fun g hg ↦ by
      have hcard : (imprimitivePermHom φ g).supportFinset.card =
          (Finset.univ.sigma fun x : ZMod p ↦ (φ (g.left x)).supportFinset).card :=
        Finset.card_bij (fun q _ ↦ (⟨q.1, q.2⟩ : Σ _ : ZMod p, Fin m))
          (fun q hq ↦ by
            simp only [Equiv.Perm.mem_supportFinset_iff, imprimitivePermHom_apply, hg, one_smul]
                at hq
            exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
              Equiv.Perm.mem_supportFinset_iff.mpr fun h ↦ hq (Prod.ext rfl h)⟩)
          (fun _ _ _ _ hab ↦ Prod.ext (congrArg Sigma.fst hab)
            (by simpa using congrArg Sigma.snd hab))
          (fun ⟨x, l⟩ hxl ↦ ⟨(x, l), by
            simp only [Finset.mem_sigma, Finset.mem_univ, true_and,
                Equiv.Perm.mem_supportFinset_iff] at hxl
            simp [Equiv.Perm.mem_supportFinset_iff, imprimitivePermHom_apply, hg, hxl], rfl⟩)
      rw [hcard, Finset.card_sigma]
      exact (Equiv.sum_comp eZ (fun x : ZMod p ↦ (φ (g.left x)).supportFinset.card)).symm
    have hpow_base : ∀ g : W, g.right = 1 →
        (g ^ p = 1 ↔ ∀ i : Fin p, (g.left (eZ i)) ^ p = 1) := fun g hg ↦ by
      have hpow_n : ∀ r : ℕ, (g ^ r).left = fun x ↦ (g.left x) ^ r := fun r ↦ funext fun x ↦ by
        induction r with
        | zero => simp
        | succ r ihr =>
          rw [pow_succ, pow_succ, PermutationWreathProduct.mul_left, ihr]
          have hrr : (g ^ r).right = 1 := by
            change SemidirectProduct.rightHom (g ^ r) = 1; rw [map_pow]
            change g.right ^ r = 1; rw [hg, one_pow]
          simp [hrr]
      refine ⟨fun hgp i ↦ ?_, fun hall ↦
        SemidirectProduct.ext (funext fun x ↦ by rw [hpow_n p]; simpa using hall (eZ.symm x))
          (by change SemidirectProduct.rightHom (g ^ p) = 1; rw [map_pow]
              change g.right ^ p = 1; rw [hg, one_pow])⟩
      have hx := congrFun (congrArg SemidirectProduct.left hgp) (eZ i)
      simpa [hpow_n p] using hx
    let T := {f : Fin p →
        D | (∀ i, (f i) ^ p = 1) ∧ ∑ i : Fin p, (φ (f i)).supportFinset.card = p * k}
    have eS₁ : S₁ ≃ T :=
      { toFun := fun g ↦ ⟨fun i ↦ g.val.left (eZ i),
          (hpow_base g.val g.property.2.2).mp g.property.1,
          by simpa [hsupp_eq g.val g.property.2.2] using g.property.2.1⟩
        invFun := fun f ↦
          let g : W := SemidirectProduct.mk (fun x ↦ f.val (eZ.symm x)) 1
          ⟨g, (hpow_base g rfl).mpr (fun i ↦ by simpa [g] using f.property.1 i),
            by rw [hsupp_eq g rfl]; simpa [g] using f.property.2, rfl⟩
        left_inv := fun g ↦ Subtype.ext (SemidirectProduct.ext (funext fun x ↦ by
          change g.val.left (eZ (eZ.symm x)) = g.val.left x; simp) g.property.2.2.symm)
        right_inv := fun f ↦ Subtype.ext (funext fun i ↦ by
          change f.val (eZ.symm (eZ i)) = f.val i; simp) }
    exact (Nat.card_congr eS₁).symm
  · rw [Polynomial.coeff_C_mul_X_pow]
    have hsupp_ne : ∀ g : W, g.right ≠ 1 → (imprimitivePermHom φ g).supportFinset.card = p * m :=
      fun g hg ↦ by
        have hsupp : (imprimitivePermHom φ g).supportFinset = Finset.univ := by
          ext ⟨x, l⟩
          simp only [Equiv.Perm.mem_supportFinset_iff, imprimitivePermHom_apply, ne_eq,
              Prod.mk.injEq,
            not_and, Finset.mem_univ, iff_true]
          intro hx
          exact absurd (Multiplicative.toAdd.injective (by
            have h0 : g.right.toAdd + x = x := hx
            simpa using congrArg (· - x) h0)) hg
        rw [hsupp, Finset.card_univ, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    split_ifs with hk
    · subst hk
      let U := (Finset.univ : Finset (Multiplicative (ZMod p))).filter (· ≠ 1)
      have hS₂_card : Nat.card S₂ =
          ∑ c ∈ U, Nat.card {f : ZMod p → D | (SemidirectProduct.mk f c : W) ^ p = 1} := by
        rw [Nat.card_eq_fintype_card]; simp_rw [Nat.card_eq_fintype_card]
        rw [← Finset.sum_coe_sort U
          (fun c ↦ Fintype.card {f : ZMod p → D | (SemidirectProduct.mk f c : W) ^ p = 1}),
          ← Fintype.card_sigma]
        exact Fintype.card_congr
          { toFun := fun g ↦ ⟨⟨g.val.right, by simp [U, g.property.2.2]⟩, ⟨g.val.left, by simpa
              using g.property.1⟩⟩
            invFun := fun s ↦ ⟨SemidirectProduct.mk s.2.val s.1.val, s.2.property,
              hsupp_ne _ (Finset.mem_filter.mp s.1.property).2,
                  (Finset.mem_filter.mp s.1.property).2⟩
            left_inv := fun _ ↦ Subtype.ext (SemidirectProduct.ext rfl rfl)
            right_inv := fun _ ↦ rfl }
      rw [hS₂_card, Finset.sum_congr rfl fun c hc ↦ by
          rw [card_base_pow_eq_one_of_right_ne_one (Finset.mem_filter.mp hc).2, hD],
        Finset.sum_const, smul_eq_mul]
      congr 1
      rw [show U = Finset.univ.erase 1 by ext c; simp [U],
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_congr Multiplicative.toAdd, ZMod.card]
    · have hemp : IsEmpty S₂ := ⟨fun g ↦ hk (Nat.eq_of_mul_eq_mul_left hp.out.pos
        (g.property.2.1.symm.trans (hsupp_ne g.val g.property.2.2)))⟩
      rw [Nat.card_of_isEmpty]

/-- Exact coefficient formula for `wreathPrimeOrderPoly p r`: its `k`-th coefficient counts the
elements `g : iteratedCyclicWreath p r` with `g ^ p = 1` whose image under
`iteratedCyclicWreathToPerm p r` has support of size `p * k`. -/
theorem coeff_wreathPrimeOrderPoly (p : ℕ) [hp : Fact p.Prime] (r k : ℕ) :
    (wreathPrimeOrderPoly p r).coeff k =
      Nat.card {g : iteratedCyclicWreath p r |
        g ^ p = 1 ∧ (iteratedCyclicWreathToPerm p r g).supportFinset.card = p * k} := by
  classical
  let _ : NeZero p := ⟨hp.out.ne_zero⟩
  induction r generalizing k with
  | zero =>
    rw [wreathPrimeOrderPoly_zero, Polynomial.coeff_one]
    split_ifs with hk
    · subst hk; rw [Nat.card_eq_fintype_card]
      let u : iteratedCyclicWreath p 0 := 1
      exact (Fintype.card_eq_one_iff.mpr ⟨⟨u, one_pow p, by
        rw [map_one, Equiv.Perm.supportFinset_one, Finset.card_empty, mul_zero]⟩,
        fun x ↦ Subtype.ext (Subsingleton.elim (α := PUnit.{1}) x.val u)⟩).symm
    · have hemp : IsEmpty {g : iteratedCyclicWreath p 0 |
          g ^ p = 1 ∧ (iteratedCyclicWreathToPerm p 0 g).supportFinset.card = p * k} :=
        ⟨fun g ↦ by
          have h0 := g.property.2
          rw [show g.val = 1 from Subsingleton.elim (α := PUnit.{1}) g.val 1, map_one,
            Equiv.Perm.supportFinset_one, Finset.card_empty] at h0
          exact hk ((mul_eq_zero.mp h0.symm).resolve_left hp.out.ne_zero)⟩
      rw [Nat.card_of_isEmpty]
  | succ r ih =>
    rw [wreathPrimeOrderPoly_succ]
    have hD : Fintype.card (iteratedCyclicWreath p r) ^ (p - 1) = p ^ (p ^ r - 1) := by
      rw [(card_iteratedCyclicWreath p hp.out.two_le r).1, ← pow_mul, mul_comm,
        (card_iteratedCyclicWreath p hp.out.two_le r).2.1]
    rw [card_wreath_step (iteratedCyclicWreathToPerm p r) (wreathPrimeOrderPoly p r) ih hD k]
    refine Nat.card_congr
      { toFun := fun g ↦ ⟨g.val, g.property.1, ?_⟩, invFun := fun g ↦ ⟨g.val, g.property.1, ?_⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    · change (Equiv.permCongr (zmodProdFinPowEquiv p r)
        (imprimitivePermHom (iteratedCyclicWreathToPerm p r) g.val)).supportFinset.card = p * k
      rw [card_support_permCongr]; exact g.property.2
    · have hg := g.property.2
      change (Equiv.permCongr (zmodProdFinPowEquiv p r)
        (imprimitivePermHom (iteratedCyclicWreathToPerm p r) g.val)).supportFinset.card =
            p * k at hg
      rwa [card_support_permCongr] at hg

/-! ### 2. Coefficientwise domination, Chernoff, and factorial bounds -/

private lemma coeff_mul_mono {P₁ P₂ Q₁ Q₂ : Polynomial ℕ}
    (h1 : ∀ k, P₁.coeff k ≤ P₂.coeff k) (h2 : ∀ k, Q₁.coeff k ≤ Q₂.coeff k) (k : ℕ) :
    (P₁ * Q₁).coeff k ≤ (P₂ * Q₂).coeff k := by
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  exact Finset.sum_le_sum fun xy _ ↦ Nat.mul_le_mul (h1 xy.1) (h2 xy.2)

private lemma coeff_pow_mono {P Q : Polynomial ℕ} (h : ∀ k, P.coeff k ≤ Q.coeff k) :
    ∀ (m k : ℕ), (P ^ m).coeff k ≤ (Q ^ m).coeff k
  | 0, _ => by simp
  | m + 1, k => by rw [pow_succ, pow_succ]; exact coeff_mul_mono (coeff_pow_mono h m) h k

private lemma coeff_finset_prod_mono {α : Type*} (s : Finset α) (P Q : α → Polynomial ℕ)
    (h : ∀ i ∈ s, ∀ k, (P i).coeff k ≤ (Q i).coeff k) (k : ℕ) :
    (∏ i ∈ s, P i).coeff k ≤ (∏ i ∈ s, Q i).coeff k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact coeff_mul_mono (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)) k

end TauCeti.PermutationWreathProduct

namespace Polynomial

/-- Auxiliary wreath factor polynomial `1 + (p - 1) * p ^ (p ^ (j - 1) - 1) * X ^ (p ^ (j - 1))`. -/
noncomputable def wreathFactorPoly (p j : ℕ) : Polynomial ℕ :=
  1 + Polynomial.C ((p - 1) * p ^ (p ^ (j - 1) - 1)) * Polynomial.X ^ (p ^ (j - 1))

end Polynomial

namespace TauCeti.PermutationWreathProduct

open PaperLib.PermutationWreathProduct
open Polynomial (wreathPrimeOrderPoly wreathPrimeOrderPoly_zero wreathPrimeOrderPoly_succ
  coeff_zero_wreathPrimeOrderPoly wreathFactorPoly)

private lemma coeff_wreathPrimeOrderPoly_le_prod (p : ℕ) [NeZero p] :
    ∀ (r k : ℕ), (wreathPrimeOrderPoly p r).coeff k ≤
      (∏ j ∈ Finset.Icc 1 r, (wreathFactorPoly p j) ^ (p ^ (r - j))).coeff k
  | 0, _ => by simp
  | r + 1, k => by
    have hstep1 : ∀ m, (wreathPrimeOrderPoly p (r + 1)).coeff m ≤
        ((wreathPrimeOrderPoly p r) ^ p * wreathFactorPoly p (r + 1)).coeff m := fun m ↦ by
      rw [wreathPrimeOrderPoly_succ, wreathFactorPoly, Nat.add_sub_cancel, mul_add, mul_one,
        Polynomial.coeff_add, Polynomial.coeff_add]
      have h1 : ∀ t, (1 : Polynomial ℕ).coeff t ≤ ((wreathPrimeOrderPoly p r) ^ p).coeff t := by
        intro t; rw [Polynomial.coeff_one]; split_ifs with ht
        · subst ht; rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
            ← Polynomial.coeff_zero_eq_eval_zero, coeff_zero_wreathPrimeOrderPoly, one_pow]
        · exact Nat.zero_le _
      exact Nat.add_le_add_left (by simpa using coeff_mul_mono h1 (fun _ ↦ le_refl _) m) _
    refine (hstep1 k).trans ?_
    have hprod_eq : (∏ j ∈ Finset.Icc 1 r, (wreathFactorPoly p j) ^ (p ^ (r - j))) ^ p *
        wreathFactorPoly p (r + 1) =
        ∏ j ∈ Finset.Icc 1 (r + 1), (wreathFactorPoly p j) ^ (p ^ (r + 1 - j)) := by
      rw [← Finset.prod_pow, show Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.prod_insert (by simp), Nat.sub_self, pow_zero, pow_one, mul_comm]
      exact congrArg (wreathFactorPoly p (r + 1) * ·) (Finset.prod_congr rfl fun j hj ↦ by
        rw [← pow_mul, ← pow_succ, show r - j + 1 = r + 1 - j by
          have := (Finset.mem_Icc.mp hj).2; omega])
    rw [← hprod_eq]
    exact coeff_mul_mono (coeff_pow_mono (coeff_wreathPrimeOrderPoly_le_prod p r) p)
      (fun _ ↦ le_refl _) k

private lemma sum_digits_mul_pow_sub_eq_div {p : ℕ} (hp : 2 ≤ p) (n j : ℕ) :
    ∑ r : Fin (Nat.digits p n).length,
      (if j ≤ r.val then (Nat.digits p n)[r.val] * p ^ (r.val - j) else 0) = n / p ^ j := by
  have hlow : ∀ (L : List ℕ), (∀ d ∈ L, d < p) →
      ∀ m, ∑ r : Fin L.length, (if r.val < m then L[r.val] * p ^ r.val else 0) < p ^ m :=
          fun L hL m ↦ by
    induction m generalizing L with
    | zero => simp
    | succ m ihm =>
      cases L with
      | nil => simp [Nat.pow_pos (show 0 < p by omega)]
      | cons a tl =>
        have hstep : ∑ r : Fin (a :: tl).length,
            (if r.val < m + 1 then (a :: tl)[r.val] * p ^ r.val else 0) =
            a + ∑ i : Fin tl.length, (if i.val < m then tl[i.val] * p ^ (i.val + 1) else 0) := by
          change ∑ r : Fin (tl.length + 1),
            (if r.val < m + 1 then (a :: tl)[r.val] * p ^ r.val else 0) = _
          rw [Fin.sum_univ_succ]; simp
        rw [hstep]
        let S := ∑ i : Fin tl.length, (if i.val < m then tl[i.val] * p ^ i.val else 0)
        have htail : ∑ i : Fin tl.length, (if i.val < m then tl[i.val] * p ^ (i.val + 1) else 0) =
            p * S := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
        rw [htail]
        have ha : a < p := hL a List.mem_cons_self
        have hih : S < p ^ m := ihm tl (fun d hd ↦ hL d (List.mem_cons_of_mem a hd))
        calc a + p * S < p + p * S := by omega
          _ = p * (S + 1) := by ring
          _ ≤ p * p ^ m := Nat.mul_le_mul_left p hih
          _ = p ^ (m + 1) := by rw [pow_succ']
  have hsplit : n = p ^ j * (∑ r : Fin (Nat.digits p n).length,
      (if j ≤ r.val then (Nat.digits p n)[r.val] * p ^ (r.val - j) else 0)) +
      ∑ r : Fin (Nat.digits p n).length,
        (if r.val < j then (Nat.digits p n)[r.val] * p ^ r.val else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    conv_lhs => rw [← sum_digits_mul_pow_eq p n]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases h : j ≤ r.val
    · rw [ite_eq_left h, ite_eq_right (Nat.not_lt.mpr h), add_zero,
        ← mul_assoc, mul_comm (p ^ j), mul_assoc, ← pow_add, Nat.add_sub_cancel' h]
    · rw [ite_eq_right h, ite_eq_left (Nat.lt_of_not_ge h), mul_zero, zero_add]
  have hdiv := congrArg (· / p ^ j) hsplit
  rw [Nat.mul_add_div (Nat.pow_pos (by omega)),
    Nat.div_eq_of_lt (hlow _ (fun _ hd ↦ Nat.digits_lt_base hp hd) j), add_zero] at hdiv
  exact hdiv.symm

/-- For `P = sylowWreathSubgroup p n`, the number of elements of cycle type `Multiset.replicate k p`
is bounded by the `k`-th coefficient of
`∏ j ∈ Finset.Icc 1 n, (1 + (p - 1) p^(p^(j-1)-1) X^(p^(j-1))) ^ (n / p ^ j)`. -/
theorem natCard_sylowWreath_cycleType_le_coeff_prod (p n k : ℕ) [hp : Fact p.Prime] :
    Nat.card {σ : sylowWreathSubgroup p n |
        (σ : Equiv.Perm (Fin n)).cycleType = Multiset.replicate k p} ≤
      (∏ j ∈ Finset.Icc 1 n,
        (1 + Polynomial.C ((p - 1) * p ^ (p ^ (j - 1) - 1)) * Polynomial.X ^ (p ^ (j - 1))) ^
          (n / p ^ j)).coeff k := by
  classical
  let _ : NeZero p := ⟨hp.out.ne_zero⟩
  let F_n : Polynomial ℕ := ∏ r : Fin (Nat.digits p n).length,
    (wreathPrimeOrderPoly p r.val) ^ (Nat.digits p n)[r.val]
  have hcard_le_Fn :
      Nat.card {σ : sylowWreathSubgroup p n |
          (σ : Equiv.Perm (Fin n)).cycleType = Multiset.replicate k p} ≤ F_n.coeff k := by
    have hsupp_carrier : ∀ g : SylowWreathCarrier p n,
        (sylowWreathToPerm p n g).supportFinset.card =
        ∑ r : Fin (Nat.digits p n).length, ∑ i : Fin (Nat.digits p n)[r.val],
          (iteratedCyclicWreathToPerm p r.val (g r i)).supportFinset.card := fun g ↦ by
      change (Equiv.permCongr (digitsBlockEquiv p n)
          (sylowWreathSigmaHom p n g)).supportFinset.card = _
      rw [card_support_permCongr]
      have hcard : (sylowWreathSigmaHom p n g).supportFinset.card =
          ((Finset.univ : Finset (Fin (Nat.digits p n).length)).sigma fun r ↦
            (Finset.univ : Finset (Fin (Nat.digits p n)[r.val])).sigma fun i ↦
              (iteratedCyclicWreathToPerm p r.val (g r i)).supportFinset).card :=
        Finset.card_bij (fun x _ ↦ ⟨x.1, ⟨x.2.1, x.2.2⟩⟩)
          (fun x hx ↦ by
            simp only [Equiv.Perm.mem_supportFinset_iff] at hx
            exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
              Equiv.Perm.mem_supportFinset_iff.mpr fun h ↦ hx (Sigma.ext rfl (heq_of_eq
                  (Prod.ext rfl h)))⟩⟩)
          (fun ⟨r₁, i₁, x₁⟩ _ ⟨r₂, i₂, x₂⟩ _ hab ↦ by
            cases congrArg Sigma.fst hab
            cases congrArg Sigma.fst (eq_of_heq (Sigma.mk.inj hab).2)
            cases eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hab).2)).2; rfl)
          (fun ⟨r, ⟨i, x⟩⟩ h ↦ ⟨⟨r, i, x⟩, by
            simp only [Finset.mem_sigma, Finset.mem_univ, true_and,
                Equiv.Perm.mem_supportFinset_iff] at h
            exact Equiv.Perm.mem_supportFinset_iff.mpr fun heq ↦
              h (congrArg Prod.snd (eq_of_heq (Sigma.mk.inj heq).2)), rfl⟩)
      rw [hcard, Finset.card_sigma]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.card_sigma _ _
    have hinj :
        Nat.card {σ : sylowWreathSubgroup p n |
            (σ : Equiv.Perm (Fin n)).cycleType = Multiset.replicate k p} ≤
          Nat.card {g : SylowWreathCarrier p n |
            g ^ p = 1 ∧ (sylowWreathToPerm p n g).supportFinset.card = p * k} := by
      let f : {σ : sylowWreathSubgroup p n |
            (σ : Equiv.Perm (Fin n)).cycleType = Multiset.replicate k p} →
          {g : SylowWreathCarrier p n |
            g ^ p = 1 ∧ (sylowWreathToPerm p n g).supportFinset.card = p * k} := fun σ ↦
        ⟨(sylowWreathMulEquiv p n).symm σ.val,
          sylowWreathToPerm_injective p n (by
            rw [map_pow, map_one, sylowWreathToPerm_sylowWreathMulEquiv_symm]
            exact Equiv.Perm.pow_prime_eq_one_iff.mpr fun c hc ↦
              (Multiset.mem_replicate.mp (σ.property ▸ hc)).2),
          by rw [sylowWreathToPerm_sylowWreathMulEquiv_symm]
             exact Equiv.Perm.card_support_of_cycleType_replicate σ.property⟩
      exact Nat.card_le_card_of_injective f fun _ _ hab ↦
        Subtype.ext ((sylowWreathMulEquiv p n).symm.injective (congrArg Subtype.val hab))
    refine hinj.trans (le_of_eq ?_)
    let ι := Σ r : Fin (Nat.digits p n).length, Fin (Nat.digits p n)[r.val]
    let eι : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    have hFn_eq : F_n = ∏ t : Fin (Fintype.card ι), wreathPrimeOrderPoly p (eι t).1.val := by
      calc F_n = ∏ r : Fin (Nat.digits p n).length,
            ∏ _i : Fin (Nat.digits p n)[r.val], wreathPrimeOrderPoly p r.val :=
          Finset.prod_congr rfl fun _ _ ↦ by simp
        _ = ∏ x : ι, wreathPrimeOrderPoly p x.1.val :=
          (Fintype.prod_sigma (fun x : ι ↦ wreathPrimeOrderPoly p x.1.val)).symm
        _ = ∏ t : Fin (Fintype.card ι), wreathPrimeOrderPoly p (eι t).1.val :=
          (Equiv.prod_comp eι (fun x : ι ↦ wreathPrimeOrderPoly p x.1.val)).symm
    rw [hFn_eq, card_pi_pow_prime_eq_coeff_prod (Fintype.card ι)
      (fun t ↦ iteratedCyclicWreath p (eι t).1.val) (fun t ↦ p ^ (eι t).1.val)
      (fun t ↦ iteratedCyclicWreathToPerm p (eι t).1.val)
      (fun t ↦ wreathPrimeOrderPoly p (eι t).1.val) (fun t ↦ coeff_wreathPrimeOrderPoly p
          (eι t).1.val)]
    let eProd : (∀ t : Fin (Fintype.card ι), iteratedCyclicWreath p (eι t).1.val) ≃
        SylowWreathCarrier p n :=
      (Equiv.piCongrLeft'
        (fun t : Fin (Fintype.card ι) ↦ iteratedCyclicWreath p (eι t).1.val) eι).trans
        { toFun := fun f r i ↦ cast (by rw [Equiv.apply_symm_apply]) (f ⟨r, i⟩)
          invFun := fun f x ↦ cast (by rw [Equiv.apply_symm_apply]) (f x.1 x.2)
          left_inv := fun _ ↦ funext fun _ ↦ cast_cast _ _ _
          right_inv := fun _ ↦ funext fun _ ↦ funext fun _ ↦ cast_cast _ _ _ }
    have hcoord : ∀ (g : ∀ t : Fin (Fintype.card ι), iteratedCyclicWreath p (eι t).1.val) (t),
        eProd g (eι t).1 (eι t).2 = g t := fun g t ↦ by
      refine eq_of_heq ?_
      change HEq (cast _ (g (eι.symm (eι t)))) (g t)
      exact (cast_heq _ _).trans (by rw [Equiv.symm_apply_apply])
    have hpow_eProd : ∀ (g : ∀ t : Fin (Fintype.card ι), iteratedCyclicWreath p (eι t).1.val),
        (eProd g) ^ p = 1 ↔ ∀ t, (g t) ^ p = 1 := fun g ↦
      ⟨fun h t ↦ by
          have h1 : (eProd g (eι t).1 (eι t).2) ^ p = 1 := by
            simpa using congrFun (congrFun h (eι t).1) (eι t).2
          rwa [hcoord g t] at h1,
        fun h ↦ funext fun r ↦ funext fun i ↦ by
          change (eProd g r i) ^ p = 1
          have hgen : ∀ (x : ι), (eProd g x.1 x.2) ^ p = 1 := fun x ↦ by
            obtain ⟨t, rfl⟩ := eι.surjective x
            rw [hcoord g t]; exact h t
          exact hgen ⟨r, i⟩⟩
    have hsupp_eProd : ∀ (g : ∀ t : Fin (Fintype.card ι), iteratedCyclicWreath p (eι t).1.val),
        (sylowWreathToPerm p n (eProd g)).supportFinset.card =
          ∑ t : Fin (Fintype.card ι),
            (iteratedCyclicWreathToPerm p (eι t).1.val (g t)).supportFinset.card := fun g ↦ by
      rw [hsupp_carrier, ← Fintype.sum_sigma (fun x : ι ↦
          (iteratedCyclicWreathToPerm p x.1.val
              (eProd g x.1 x.2)).supportFinset.card), ← Equiv.sum_comp eι]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [hcoord g t]
    exact (Nat.card_congr
      { toFun := fun g ↦ ⟨eProd g.val, (hpow_eProd g.val).mpr g.property.1,
          by rw [hsupp_eProd]; exact g.property.2⟩
        invFun := fun g ↦ ⟨eProd.symm g.val,
          (hpow_eProd (eProd.symm g.val)).mp (by simpa using g.property.1),
          by rw [← hsupp_eProd]; simpa using g.property.2⟩
        left_inv := fun _ ↦ Subtype.ext (Equiv.symm_apply_apply eProd _)
        right_inv := fun _ ↦ Subtype.ext (Equiv.apply_symm_apply eProd _) }).symm
  refine hcard_le_Fn.trans ((coeff_finset_prod_mono Finset.univ _ _ (fun r _ ↦
    coeff_pow_mono (coeff_wreathPrimeOrderPoly_le_prod p r.val) _) k).trans (le_of_eq
    (congrArg (fun P : Polynomial ℕ ↦ P.coeff k) ?_)))
  have hlen_le : ∀ r : Fin (Nat.digits p n).length, r.val ≤ n := fun r ↦ by
    have hn0 : n ≠ 0 := fun h0 ↦ by have := r.isLt; simp [h0] at this
    have hmul : p * p ^ r.val ≤ p * n :=
      calc p * p ^ r.val = p ^ (r.val + 1) := by rw [pow_succ']
        _ ≤ p ^ (Nat.digits p n).length := Nat.pow_le_pow_right hp.out.pos r.isLt
        _ ≤ p * n := Nat.base_pow_length_digits_le p n hp.out.one_lt hn0
    exact (Nat.lt_pow_self hp.out.one_lt).le.trans (Nat.le_of_mul_le_mul_left hmul hp.out.pos)
  have h1 : ∏ r : Fin (Nat.digits p n).length,
      (∏ j ∈ Finset.Icc 1 r.val, (wreathFactorPoly p j) ^ (p ^ (r.val -
          j))) ^ (Nat.digits p n)[r.val] =
      ∏ r : Fin (Nat.digits p n).length, ∏ j ∈ Finset.Icc 1 n,
        (wreathFactorPoly p j) ^ (if j ≤
            r.val then (Nat.digits p n)[r.val] * p ^ (r.val - j) else 0) :=
    Finset.prod_congr rfl fun r _ ↦ by
      rw [← Finset.prod_pow, ← Finset.prod_subset (Finset.Icc_subset_Icc_right (hlen_le r))
        (fun j hj hnot ↦ by
          rw [ite_eq_right (fun hle ↦ hnot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, hle⟩)),
            pow_zero])]
      exact Finset.prod_congr rfl fun j hj ↦ by
        rw [ite_eq_left (Finset.mem_Icc.mp hj).2, ← pow_mul, mul_comm]
  rw [h1, Finset.prod_comm]
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [Finset.prod_pow_eq_pow_sum, sum_digits_mul_pow_sub_eq_div hp.out.two_le n j]; rfl

end TauCeti.PermutationWreathProduct

namespace Polynomial

/-- Evaluation bound: for any `P : Polynomial ℕ` and `t ≥ 0`, `P.coeff k * t ^ k ≤ eval t P`. -/
lemma mul_pow_coeff_le_eval (P : Polynomial ℕ) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    (P.coeff k : ℝ) * t ^ k ≤ (P.map (Nat.castRingHom ℝ)).eval t := by
  let Q : Polynomial ℝ := P.map (Nat.castRingHom ℝ)
  have hle : Q.natDegree < max Q.natDegree k + 1 := by omega
  rw [Polynomial.eval_eq_sum_range' hle]
  simpa [Q, Polynomial.coeff_map] using Finset.single_le_sum
    (f := fun i ↦ Q.coeff i * t ^ i)
    (fun i _ ↦ by rw [show Q.coeff i = (P.coeff i : ℝ) by simp [Q]]; positivity)
    (Finset.mem_range.mpr (by omega))

end Polynomial

namespace TauCeti.PermutationWreathProduct

open PaperLib.PermutationWreathProduct
open Polynomial (wreathFactorPoly mul_pow_coeff_le_eval)

/-- Chernoff bound for `sylowWreathSubgroup p n`: for prime `p`, `1 ≤ k`, and `p * k ≤ n`,
`Nat.card {σ : sylowWreathSubgroup p n | σ.cycleType = Multiset.replicate k p} ≤
  (exp 1 * n / k)^k`. -/
theorem natCard_sylowWreath_cycleType_le_exp_pow {p n k : ℕ} [hp : Fact p.Prime]
    (hk : 1 ≤ k) (hpk : p * k ≤ n) :
    (Nat.card {σ : sylowWreathSubgroup p n |
        (σ : Equiv.Perm (Fin n)).cycleType = Multiset.replicate k p} : ℝ) ≤
      (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (Nat.mul_pos hp.out.pos hk) hpk
  let t : ℝ := (k : ℝ) / (n : ℝ)
  have ht_pos : 0 < t := div_pos hk_pos hn_pos
  have hpt_le : (p : ℝ) * t ≤ 1 := by
    rw [show (p : ℝ) * t = ((p * k : ℕ) : ℝ) / (n : ℝ) by push_cast [t]; ring,
      div_le_one hn_pos]
    exact_mod_cast hpk
  let G : Polynomial ℕ := ∏ j ∈ Finset.Icc 1 n, (wreathFactorPoly p j) ^ (n / p ^ j)
  have hcoeff_le : (Nat.card {σ : sylowWreathSubgroup p n |
      (σ : Equiv.Perm (Fin n)).cycleType = Multiset.replicate k p} : ℝ) ≤ (G.coeff k : ℝ) := by
    exact_mod_cast natCard_sylowWreath_cycleType_le_coeff_prod p n k
  have heval_bound : (G.map (Nat.castRingHom ℝ)).eval t ≤ Real.exp (k : ℝ) := by
    have hmap : (G.map (Nat.castRingHom ℝ)).eval t = ∏ j ∈ Finset.Icc 1 n,
        (1 + ((p - 1 : ℕ) : ℝ) * (p : ℝ) ^ (p ^ (j - 1) - 1) * t ^ (p ^ (j - 1))) ^
          (n / p ^ j) := by
      simp [G, wreathFactorPoly, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_X, Polynomial.map_prod, Polynomial.map_pow,
        Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_one]
    rw [hmap]
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun j _ ↦ by
      calc (1 + ((p - 1 : ℕ) : ℝ) * (p : ℝ) ^ (p ^ (j - 1) - 1) * t ^ (p ^ (j - 1))) ^ (n / p ^ j)
          ≤ (Real.exp (((p - 1 : ℕ) : ℝ) * (p : ℝ) ^ (p ^ (j - 1) - 1) *
              t ^ (p ^ (j - 1)))) ^ (n / p ^ j) := by
            gcongr; linarith [Real.add_one_le_exp
              (((p - 1 : ℕ) : ℝ) * (p : ℝ) ^ (p ^ (j - 1) - 1) * t ^ (p ^ (j - 1)))]
        _ = Real.exp _ := by rw [← Real.exp_natCast_mul])).trans ?_
    rw [← Real.exp_sum, Real.exp_le_exp]
    have hterm_le : ∀ j ∈ Finset.Icc 1 n,
        ((n / p ^ j : ℕ) : ℝ) *
          (((p - 1 : ℕ) : ℝ) * (p : ℝ) ^ (p ^ (j - 1) - 1) * t ^ (p ^ (j - 1))) ≤
          ((p : ℝ) - 1) * (k : ℝ) / (p : ℝ) ^ j := fun j _ ↦ by
      have hdiv_le : ((n / p ^ j : ℕ) : ℝ) ≤ (n : ℝ) / (p : ℝ) ^ j := by
        rw [le_div_iff₀ (pow_pos hp_pos j)]; exact_mod_cast Nat.div_mul_le_self n (p ^ j)
      have hpt_pow : (p : ℝ) ^ (p ^ (j - 1) - 1) * t ^ (p ^ (j - 1)) ≤ t := by
        have hpow1 : 1 ≤ p ^ (j - 1) := Nat.one_le_pow _ _ hp.out.pos
        have ht_split : t ^ (p ^ (j - 1)) = t ^ (p ^ (j - 1) - 1) * t := by
          conv_lhs => rw [← Nat.sub_add_cancel hpow1, pow_succ]
        rw [ht_split, ← mul_assoc, ← mul_pow]
        have hle1 : ((p : ℝ) * t) ^ (p ^ (j - 1) - 1) ≤ 1 := pow_le_one₀ (by positivity) hpt_le
        nlinarith [ht_pos]
      rw [Nat.cast_sub hp.out.one_le, Nat.cast_one]
      have hp_ge1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.one_le
        linarith
      calc ((n / p ^ j : ℕ) : ℝ) * (((p : ℝ) - 1) * (p : ℝ) ^ (p ^ (j - 1) - 1) *
              t ^ (p ^ (j - 1)))
          ≤ ((n : ℝ) / (p : ℝ) ^ j) * (((p : ℝ) - 1) * t) :=
            mul_le_mul hdiv_le (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpt_pow hp_ge1)
              (by positivity) (by positivity)
        _ = ((p : ℝ) - 1) * (k : ℝ) / (p : ℝ) ^ j := by simp only [t]; field_simp
    refine (Finset.sum_le_sum hterm_le).trans ?_
    have hgeom : ∀ m : ℕ, ∑ j ∈ Finset.Icc 1 m, ((p : ℝ) - 1) * (k : ℝ) / (p : ℝ) ^ j =
        (k : ℝ) * (1 - 1 / (p : ℝ) ^ m) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp), ih]
        field_simp [hp_pos.ne']; ring
    rw [hgeom n]
    have : (0 : ℝ) ≤ 1 / (p : ℝ) ^ n := by positivity
    nlinarith
  have hmul := (mul_le_mul_of_nonneg_right hcoeff_le (pow_nonneg ht_pos.le k)).trans
    ((mul_pow_coeff_le_eval G ht_pos.le k).trans heval_bound)
  rw [← le_div_iff₀ (pow_pos ht_pos k)] at hmul
  refine hmul.trans (le_of_eq ?_)
  rw [show Real.exp (k : ℝ) = (Real.exp 1) ^ k by rw [← Real.exp_natCast_mul, mul_one], ← div_pow]
  congr 1; simp only [t]; field_simp

private lemma factorial_mul_div_exp_pow_le_factorial {n m : ℕ} (hm : m ≤ n) :
    ((n - m).factorial : ℝ) * ((n : ℝ) / Real.exp 1) ^ m ≤ (n.factorial : ℝ) := by
  by_cases hm0 : m = 0
  · subst hm0; simp
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hdescR : ((n - m).factorial : ℝ) * (n.descFactorial m : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial hm
  rw [← hdescR]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hmf : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hfac_lb : ((m : ℝ) / Real.exp 1) ^ m ≤ (m.factorial : ℝ) := by
    have h1 : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) :=
      Real.pow_div_factorial_le_exp (m : ℝ) (by positivity) m
    rw [div_le_iff₀ hmf] at h1
    rw [div_pow, ← Real.exp_natCast_mul, mul_one, div_le_iff₀ (Real.exp_pos _)]; linarith
  have hcm : (m.factorial : ℝ) * (n.choose m : ℝ) = (n.descFactorial m : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n m).symm
  have hchoose_lb : ((n : ℝ) / (m : ℝ)) ^ m ≤ (n.choose m : ℝ) := by
    have hprod : ∀ r ≤ m, (n : ℝ) ^ r * (m.descFactorial r : ℝ) ≤
        (m : ℝ) ^ r * (n.descFactorial r : ℝ) := fun r hr ↦ by
      induction r with
      | zero => simp
      | succ r ihr =>
        have hr' : r ≤ m := Nat.le_of_succ_le hr
        rw [pow_succ, pow_succ, Nat.descFactorial_succ, Nat.descFactorial_succ]; push_cast
        have hstep : (n : ℝ) * ((m - r : ℕ) : ℝ) ≤ (m : ℝ) * ((n - r : ℕ) : ℝ) := by
          rw [Nat.cast_sub hr', Nat.cast_sub (hr'.trans hm)]
          have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm
          nlinarith
        calc (n : ℝ) ^ r * (n : ℝ) * (((m - r : ℕ) : ℝ) * (m.descFactorial r : ℝ))
            = ((n : ℝ) ^ r * (m.descFactorial r : ℝ)) * ((n : ℝ) * ((m - r : ℕ) : ℝ)) := by ring
          _ ≤ ((m : ℝ) ^ r * (n.descFactorial r : ℝ)) * ((m : ℝ) * ((n - r : ℕ) : ℝ)) :=
              mul_le_mul (ihr hr') hstep (by positivity) (by positivity)
          _ = _ := by ring
    have hpm := hprod m le_rfl; rw [Nat.descFactorial_self, ← hcm] at hpm
    rw [div_pow, div_le_iff₀ (pow_pos (by exact_mod_cast hm_pos) m)]
    nlinarith
  rw [← hcm, mul_comm (m.factorial : ℝ)]
  calc ((n : ℝ) / Real.exp 1) ^ m
      = ((n : ℝ) / (m : ℝ)) ^ m * ((m : ℝ) / Real.exp 1) ^ m := by
        rw [← mul_pow]; congr 1; field_simp
    _ ≤ (n.choose m : ℝ) * (m.factorial : ℝ) :=
        mul_le_mul hchoose_lb hfac_lb (by positivity) (by positivity)

/-- Combined Chernoff and factorial ratio bound for `sylowWreathSubgroup p n`:
for prime `p`, `1 ≤ k`, and `p * k ≤ n`,
`|P ∩ C_{p, k}|^2 / |C_{p, k}| ≤ (exp (p + 2) * p / (k * n ^ (p - 2))) ^ k`. -/
theorem sylowWreath_cycleType_ratio_le {p n k : ℕ} [hp : Fact p.Prime]
    (hk : 1 ≤ k) (hpk : p * k ≤ n) :
    (Nat.card {σ : sylowWreathSubgroup p n |
        (σ : Equiv.Perm (Fin n)).cycleType = Multiset.replicate k p} : ℝ) ^ 2 /
      (Nat.card {σ : Equiv.Perm (Fin n) | σ.cycleType = Multiset.replicate k p} : ℝ) ≤
      (Real.exp (p + 2 : ℝ) * (p : ℝ) / ((k : ℝ) * (n : ℝ) ^ (p - 2))) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (Nat.mul_pos hp.out.pos hk) hpk
  have hnf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hP := natCard_sylowWreath_cycleType_le_exp_pow (p := p) (n := n) (k := k) hk hpk
  have hCeq : (Nat.card {σ : Equiv.Perm (Fin n) | σ.cycleType = Multiset.replicate k p} : ℝ) *
      ((p : ℝ) ^ k * (k.factorial : ℝ) * ((n - p * k).factorial : ℝ)) = (n.factorial : ℝ) := by
    exact_mod_cast Equiv.Perm.natCard_cycleType_replicate_prime hp.out hpk
  have hCpos : (0 : ℝ) <
      (Nat.card {σ : Equiv.Perm (Fin n) | σ.cycleType = Multiset.replicate k p} : ℝ) := by
    by_contra hle; push Not at hle
    have h0 : (Nat.card {σ : Equiv.Perm (Fin n) | σ.cycleType = Multiset.replicate k p} : ℝ) = 0 :=
      le_antisymm hle (by positivity)
    rw [h0, zero_mul] at hCeq; linarith
  have hCinv : 1 / (Nat.card {σ : Equiv.Perm (Fin n) | σ.cycleType = Multiset.replicate k p} : ℝ) =
      (p : ℝ) ^ k * (k.factorial : ℝ) * (((n - p * k).factorial : ℝ) / (n.factorial : ℝ)) := by
    rw [← mul_div_assoc, one_div, eq_div_iff hnf.ne']
    field_simp [hCpos.ne', hnf.ne']; linarith
  have hfac_ratio : ((n - p * k).factorial : ℝ) / (n.factorial : ℝ) ≤
      (Real.exp 1 / (n : ℝ)) ^ (p * k) := by
    have hlb := factorial_mul_div_exp_pow_le_factorial hpk
    rw [div_le_iff₀ hnf]
    calc ((n - p * k).factorial : ℝ)
        ≤ (n.factorial : ℝ) / ((n : ℝ) / Real.exp 1) ^ (p * k) := by
          rw [le_div_iff₀ (by positivity)]; exact hlb
      _ = (Real.exp 1 / (n : ℝ)) ^ (p * k) * (n.factorial : ℝ) := by
          rw [div_eq_mul_inv, ← inv_pow, inv_div, mul_comm]
  have hkfac : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
  have hinv_le :
      1 / (Nat.card {σ : Equiv.Perm (Fin n) | σ.cycleType = Multiset.replicate k p} : ℝ) ≤
        (p : ℝ) ^ k * (k : ℝ) ^ k * (Real.exp 1 / (n : ℝ)) ^ (p * k) := by
    rw [hCinv]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hkfac (by positivity)) hfac_ratio
      (by positivity) (by positivity)
  rw [div_eq_mul_one_div]
  have hP2 : (Nat.card {σ : sylowWreathSubgroup p n |
      (σ : Equiv.Perm (Fin n)).cycleType = Multiset.replicate k p} : ℝ) ^ 2 ≤
      ((Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hP 2
  refine (mul_le_mul hP2 hinv_le (by positivity) (by positivity)).trans (le_of_eq ?_)
  have hexp_p : Real.exp 1 ^ p = Real.exp (p : ℝ) := by rw [← Real.exp_natCast_mul, mul_one]
  have hexp_add : Real.exp ((p : ℝ) + 2) = Real.exp (p : ℝ) * (Real.exp 1) ^ 2 := by
    rw [Real.exp_add, show Real.exp 2 =
        Real.exp ((2 : ℕ) * (1 : ℝ)) by norm_num, Real.exp_natCast_mul]
  have hp_sub : (n : ℝ) ^ p = (n : ℝ) ^ 2 * (n : ℝ) ^ (p - 2) := by
    rw [← pow_add, Nat.add_sub_of_le hp.out.two_le]
  rw [pow_mul, ← pow_mul, mul_comm k 2, pow_mul, ← mul_pow, ← mul_pow, ← mul_pow]
  congr 1; rw [div_pow, div_pow, hexp_p, hexp_add, hp_sub]; field_simp

end TauCeti.PermutationWreathProduct
