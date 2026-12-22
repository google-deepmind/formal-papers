module

public import PaperLib.Algebra.MonoidAlgebra.PartialAugmentation
public import PaperLib.NumberTheory.TwoPowerCyclotomic.GroupRingUnit
public import Mathlib.GroupTheory.Exponent

import PaperLib.Algebra.MonoidAlgebra.BermanHigman
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Torsion Units in Integral Group Rings

This module develops the classical structure theory of finite-order units and normalized units in
integral group rings `MonoidAlgebra ℤ G` under standard Lean axioms:

1. **Berman–Higman theorem (`thm:tu-berman-higman`)**: for any finite group `G`, any finite-order
   element `u : MonoidAlgebra ℤ G` with `u.coeff 1 ≠ 0` satisfies `u = 1 ∨ u = -1`. Consequently,
   every nontrivial finite-order normalized unit `u : normalizedUnits ℤ G` has vanishing identity
   coefficient and partial augmentation at `1`, and has vanishing coefficient and partial
   augmentation at every central element `z ∈ Subgroup.center G` with `u ≠ single z 1`.
2. **Passman's prime-power modular class-trace congruence (`thm:tu-passman-congruence`)**: for an
   arbitrary (possibly infinite) group `G`, prime `p`, and `k : ℕ`, the conjugacy-class trace,
   partial augmentation, and identity coefficient of `u ^ (p ^ k)` in `MonoidAlgebra ℤ G` are
   congruent modulo `p` to the sum of `u.coeff g` over `g ∈ u.coeff.support` whose `p ^ k`-th
   power lies in the target conjugacy class (respectively equals `1`).
3. **Cohn–Livingstone exponent theorem (`thm:tu-cohn-livingstone`)**: for any finite group `G`,
   every normalized unit `u : normalizedUnits ℤ G` of prime-power order `p ^ k` (`k > 0`) is
   matched by a group element `g : G` of order `p ^ k`; hence `orderOf u ∣ Monoid.exponent G` and
   `u ^ Monoid.exponent G = 1` for every finite-order normalized unit `u`.
4. **Symmetric-group witnesses (`rem:tu-sharpness-witnesses`)**: explicit witnesses in
   `Equiv.Perm (Fin 3)` illustrating nontrivial normalized torsion of order `3` dividing
   `Monoid.exponent (Equiv.Perm (Fin 3)) = 6`, sharpness of the normalization hypothesis at `-1`,
   and sharpness of the centrality hypothesis on non-central conjugacy classes.

## Main declarations

* `MonoidAlgebra.eq_one_or_neg_one_of_coeff_one_ne_zero_of_isOfFinOrder`,
  `MonoidAlgebra.coeff_one_eq_zero_of_mem_normalizedUnits_of_isOfFinOrder`,
  `MonoidAlgebra.partialAugmentation_one_eq_zero_of_mem_normalizedUnits_of_isOfFinOrder`,
  `MonoidAlgebra.coeff_center_eq_zero_of_mem_normalizedUnits_of_isOfFinOrder`,
  `MonoidAlgebra.partialAugmentation_center_eq_zero_of_mem_normalizedUnits_of_isOfFinOrder`.
* `MonoidAlgebra.classTrace_pow_prime_pow_modEq`,
  `MonoidAlgebra.partialAugmentation_pow_prime_pow_modEq`,
  `MonoidAlgebra.coeff_one_pow_prime_pow_modEq`.
* `MonoidAlgebra.exists_orderOf_eq_prime_pow_of_mem_normalizedUnits`,
  `MonoidAlgebra.orderOf_normalizedUnit_dvd_exponent`,
  `MonoidAlgebra.normalizedUnit_pow_exponent_eq_one`,
  `MonoidAlgebra.normalizedUnit_pow_eq_of_modEq_exponent`.
* `MonoidAlgebra.permFinThreeCycleNormalizedUnit`,
  `MonoidAlgebra.exponent_permFinThree`,
  `MonoidAlgebra.orderOf_permFinThreeCycleNormalizedUnit`,
  `MonoidAlgebra.neg_one_units_permFinThree_sharpness`,
  `MonoidAlgebra.partialAugmentation_noncenter_permFinThree_ne_zero`.

## References

* Victor Bovdi, Attila Maroti, *On partial augmentations of elements in integral group rings*,
  arXiv:2108.06977 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace MonoidAlgebra

/-! ### 1. Berman–Higman Theorem on Torsion Units -/

section BermanHigman

/-- **Berman–Higman Identity-Coefficient Theorem**: if `G` is a finite group and
`u : MonoidAlgebra ℤ G` has finite multiplicative order with `u.coeff 1 ≠ 0`, then
`u = 1 ∨ u = -1`. -/
theorem eq_one_or_neg_one_of_coeff_one_ne_zero_of_isOfFinOrder {G : Type*} [Group G] [Finite G]
    {u : MonoidAlgebra ℤ G} (hu : IsOfFinOrder u) (h1 : u.coeff 1 ≠ 0) :
    u = 1 ∨ u = -1 := by
  by_contra hne
  push Not at hne
  let v : (MonoidAlgebra ℤ G)ˣ := hu.unit
  have hv_val : (v : MonoidAlgebra ℤ G) = u := rfl
  obtain ⟨d, hd_pos, hud⟩ := isOfFinOrder_iff_pow_eq_one.mp hu
  have hv_fin : IsOfFinOrder v := isOfFinOrder_iff_pow_eq_one.mpr ⟨d, hd_pos, by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, hv_val, hud, Units.val_one]⟩
  have hv1 : v ≠ 1 := fun h ↦ hne.1 (by rw [← hv_val, h, Units.val_one])
  have hvNeg : v ≠ -1 := fun h ↦ hne.2 (by rw [← hv_val, h, Units.val_neg, Units.val_one])
  exact h1 (hv_val ▸ coeff_one_eq_zero_of_isOfFinOrder_units hv_fin hv1 hvNeg)

/-- **Berman–Higman Theorem for Normalized Units**: for any finite group `G` and nontrivial
finite-order normalized unit `u : normalizedUnits ℤ G` (`u ≠ 1`), the identity coefficient of `u`
vanishes. -/
theorem coeff_one_eq_zero_of_mem_normalizedUnits_of_isOfFinOrder {G : Type*} [Group G] [Finite G]
    {u : normalizedUnits ℤ G} (hu : IsOfFinOrder u) (hne : u ≠ 1) :
    ((u : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G).coeff 1 = 0 := by
  obtain ⟨d, hd_pos, hud⟩ := isOfFinOrder_iff_pow_eq_one.mp hu
  have hu_fin : IsOfFinOrder (u : (MonoidAlgebra ℤ G)ˣ) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨d, hd_pos, by rw [← Subgroup.coe_pow, hud]; rfl⟩
  exact coeff_one_eq_zero_of_isOfFinOrder u.property hu_fin (fun h ↦ hne (Subtype.ext h))

/-- Partial-augmentation form of the Berman–Higman identity-coefficient theorem: for any finite
group `G` and nontrivial finite-order normalized unit `u : normalizedUnits ℤ G`,
`partialAugmentation 1 u = 0`. -/
theorem partialAugmentation_one_eq_zero_of_mem_normalizedUnits_of_isOfFinOrder
    {G : Type*} [Group G] [Finite G] {u : normalizedUnits ℤ G} (hu : IsOfFinOrder u)
    (hne : u ≠ 1) :
    partialAugmentation (1 : G) (((u : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G)) = 0 := by
  rw [partialAugmentation_one]
  exact coeff_one_eq_zero_of_mem_normalizedUnits_of_isOfFinOrder hu hne

private theorem mul_single_comm_of_mem_center {R G : Type*} [CommSemiring R] [Group G]
    (x : MonoidAlgebra R G) {z : G} (hz : z ∈ Subgroup.center G) (r : R) :
    x * single z r = single z r * x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [add_mul, mul_add, ha, hb]
  | single g s =>
    rw [single_mul_single, single_mul_single, (Subgroup.mem_center_iff.mp hz g).symm, mul_comm s r]

private theorem coeff_one_mul_single_inv {R G : Type*} [Semiring R] [Group G]
    (x : MonoidAlgebra R G) (z : G) :
    (x * single z⁻¹ 1).coeff 1 = x.coeff z := by
  classical
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [add_mul, coeff_add, coeff_add, add_apply, add_apply, ha, hb]
  | single g r =>
    rw [single_mul_single, mul_one, coeff_single, coeff_single, Finsupp.single_apply,
      Finsupp.single_apply]
    exact if_congr (eq_comm.trans (mul_inv_eq_one.trans eq_comm)) rfl rfl

private theorem partialAugmentation_eq_coeff_of_mem_center {R G : Type*} [Semiring R] [Group G]
    {z : G} (hz : z ∈ Subgroup.center G) (x : MonoidAlgebra R G) :
    partialAugmentation z x = x.coeff z := by
  classical
  have hconj : ∀ g : G, IsConj z g ↔ z = g := fun g ↦ by
    rw [isConj_iff]
    refine ⟨?_, fun h ↦ ⟨1, by simp [h]⟩⟩
    rintro ⟨c, rfl⟩
    rw [Subgroup.mem_center_iff.mp hz c, mul_inv_cancel_right]
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [partialAugmentation_add, coeff_add, add_apply, ha, hb]
  | single g r =>
    rw [partialAugmentation_single, coeff_single, Finsupp.single_apply]
    exact if_congr (hconj g) rfl rfl

/-- **Berman–Higman Central-Coefficient Theorem**: if `G` is a finite group,
`u : normalizedUnits ℤ G` has finite order, `z ∈ Subgroup.center G`, and `u ≠ single z 1` in
`MonoidAlgebra ℤ G`, then the `z`-coefficient of `u` vanishes. -/
theorem coeff_center_eq_zero_of_mem_normalizedUnits_of_isOfFinOrder
    {G : Type*} [Group G] [Finite G] {u : normalizedUnits ℤ G} (hu : IsOfFinOrder u)
    {z : G} (hz : z ∈ Subgroup.center G)
    (hne : ((u : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) ≠ single z 1) :
    ((u : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G).coeff z = 0 := by
  let uzInv : normalizedUnits ℤ G := ⟨(of ℤ G).toHomUnits z⁻¹, of_mem_normalizedUnits z⁻¹⟩
  have huzInv_val : ((uzInv : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) = single z⁻¹ 1 := by
    change ((of ℤ G).toHomUnits z⁻¹ : MonoidAlgebra ℤ G) = single z⁻¹ 1
    rw [MonoidHom.coe_toHomUnits, of_apply]
  have hzInv : z⁻¹ ∈ Subgroup.center G := inv_mem hz
  have hcomm : Commute u uzInv := by
    rw [commute_iff_eq]
    apply Subtype.ext
    apply Units.ext
    change ((u : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) *
        ((uzInv : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) =
      ((uzInv : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) *
        ((u : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G)
    rw [huzInv_val]
    exact mul_single_comm_of_mem_center _ hzInv 1
  have huzInv_fin : IsOfFinOrder uzInv := by
    obtain ⟨m, hm_pos, hzm⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite z⁻¹)
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm_pos, ?_⟩
    apply Subtype.ext
    apply Units.ext
    change (((of ℤ G).toHomUnits z⁻¹ ^ m : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) = 1
    rw [← map_pow, hzm, map_one, Units.val_one]
  have hv_fin : IsOfFinOrder (u * uzInv) := hcomm.isOfFinOrder_mul hu huzInv_fin
  have hv_ne : u * uzInv ≠ 1 := by
    intro hv1
    apply hne
    have hmul1 : ((u : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) * single z⁻¹ 1 = 1 := by
      have hval := congrArg (fun w : normalizedUnits ℤ G ↦
        ((w : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G)) hv1
      simpa [huzInv_val] using hval
    have hmulz := congrArg (fun x : MonoidAlgebra ℤ G ↦ x * single z 1) hmul1
    simpa [mul_assoc, single_mul_single, ← one_def] using hmulz
  have hc1 := coeff_one_eq_zero_of_mem_normalizedUnits_of_isOfFinOrder hv_fin hv_ne
  change (((u : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) *
    ((uzInv : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G)).coeff 1 = 0 at hc1
  rwa [huzInv_val, coeff_one_mul_single_inv] at hc1

/-- Partial-augmentation form of the Berman–Higman central-coefficient theorem: for any finite
group `G`, finite-order normalized unit `u : normalizedUnits ℤ G`, and `z ∈ Subgroup.center G`
with `u ≠ single z 1`, `partialAugmentation z u = 0`. -/
theorem partialAugmentation_center_eq_zero_of_mem_normalizedUnits_of_isOfFinOrder
    {G : Type*} [Group G] [Finite G] {u : normalizedUnits ℤ G} (hu : IsOfFinOrder u)
    {z : G} (hz : z ∈ Subgroup.center G)
    (hne : ((u : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G) ≠ single z 1) :
    partialAugmentation z (((u : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G)) = 0 := by
  rw [partialAugmentation_eq_coeff_of_mem_center hz]
  exact coeff_center_eq_zero_of_mem_normalizedUnits_of_isOfFinOrder hu hz hne

end BermanHigman

/-! ### 2. Passman's Prime-Power Modular Class-Trace Congruence -/

section PassmanCongruence

private structure CycTuple (n : ℕ) (α : Type*) where
  fn : Fin n → α

private def cycTupleEquiv (n : ℕ) (α : Type*) : CycTuple n α ≃ (Fin n → α) where
  toFun w := w.fn
  invFun f := ⟨f⟩
  left_inv w := by cases w; rfl
  right_inv _ := rfl

private instance instFintypeCycTuple (n : ℕ) (α : Type*) [Fintype α] :
    Fintype (CycTuple n α) :=
  Fintype.ofEquiv (Fin n → α) (cycTupleEquiv n α).symm

private instance instDecidableEqCycTuple (n : ℕ) (α : Type*) [DecidableEq α] :
    DecidableEq (CycTuple n α) :=
  (cycTupleEquiv n α).decidableEq

private instance instMulActionFinCycTuple (m : ℕ) (α : Type*) :
    MulAction (Multiplicative (Fin (m + 1))) (CycTuple (m + 1) α) where
  smul t w := ⟨fun j ↦ w.fn (j + t.toAdd)⟩
  one_smul w := by
    apply (cycTupleEquiv (m + 1) α).injective
    funext j
    change w.fn (j + (1 : Multiplicative (Fin (m + 1))).toAdd) = w.fn j
    rw [toAdd_one, add_zero]
  mul_smul a b w := by
    apply (cycTupleEquiv (m + 1) α).injective
    funext j
    change w.fn (j + (a * b).toAdd) = w.fn (j + a.toAdd + b.toAdd)
    rw [toAdd_mul, add_assoc]

private theorem sum_single_pow_eq_sum_cycTuple {R G : Type*} [CommSemiring R] [Group G]
    (S : Finset G) (c : G → R) (n : ℕ) :
    (∑ g ∈ S, single g (c g)) ^ n =
      ∑ w : CycTuple n S,
        single ((List.ofFn fun j : Fin n ↦ (w.fn j : G)).prod) (∏ j : Fin n, c (w.fn j)) := by
  induction n with
  | zero =>
    rw [pow_zero, ← (cycTupleEquiv 0 S).symm.sum_comp, Fintype.sum_unique]
    simp [one_def, cycTupleEquiv]
  | succ n ih =>
    rw [pow_succ', ih, ← Finset.sum_coe_sort S, Finset.sum_mul]
    simp_rw [Finset.mul_sum, single_mul_single]
    rw [← Fintype.sum_prod_type']
    let e : S × CycTuple n S ≃ CycTuple (n + 1) S :=
      (Equiv.prodCongr (Equiv.refl S) (cycTupleEquiv n S)).trans
        ((Fin.consEquiv fun _ : Fin (n + 1) ↦ S).trans (cycTupleEquiv (n + 1) S).symm)
    refine Fintype.sum_equiv e _ _ fun p ↦ ?_
    rcases p with ⟨g, ⟨w⟩⟩
    have hlist :
        (List.ofFn fun j : Fin (n + 1) ↦ (((e (g, ⟨w⟩)).fn j : S) : G)) =
          (g : G) :: List.ofFn fun j : Fin n ↦ (w j : G) := by
      rw [List.ofFn_succ]
      rfl
    have hprod :
        ∏ j : Fin (n + 1), c ((e (g, ⟨w⟩)).fn j) = c g * ∏ j : Fin n, c (w j) := by
      rw [Fin.prod_univ_succ]
      rfl
    rw [hlist, List.prod_cons, hprod]

private theorem isConj_ofFn_prod_add_one {G : Type*} [Group G] (m : ℕ)
    (f : Fin (m + 1) → G) :
    IsConj ((List.ofFn fun j : Fin (m + 1) ↦ f (j + 1)).prod) ((List.ofFn f).prod) := by
  cases m with
  | zero =>
    have h1 : ∀ j : Fin 1, j + 1 = j := fun j ↦ by ext; omega
    simp_rw [h1]
    exact IsConj.refl _
  | succ d =>
    have hcast : ∀ i : Fin (d + 1), i.castSucc + 1 = i.succ := fun i ↦ by
      rw [Fin.ext_iff, Fin.val_add, Fin.val_castSucc, Fin.val_one, Fin.val_succ,
        Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)]
    have hlast : (Fin.last (d + 1) : Fin (d + 2)) + 1 = 0 := by
      rw [Fin.ext_iff, Fin.val_add, Fin.val_last, Fin.val_one, Nat.mod_self]
      rfl
    have hshift :
        (List.ofFn fun j : Fin (d + 2) ↦ f (j + 1)) =
          (List.ofFn fun i : Fin (d + 1) ↦ f i.succ).concat (f 0) := by
      rw [List.ofFn_succ']
      simp_rw [hcast, hlast]
    let P : G := (List.ofFn fun i : Fin (d + 1) ↦ f i.succ).prod
    have hlhs : (List.ofFn fun j : Fin (d + 2) ↦ f (j + 1)).prod = P * f 0 := by
      rw [hshift, List.concat_eq_append, List.prod_append, List.prod_singleton]
    have hrhs : (List.ofFn f).prod = f 0 * P := by
      rw [List.ofFn_succ, List.prod_cons]
    rw [hlhs, hrhs]
    exact isConj_iff.mpr ⟨f 0, by rw [← mul_assoc, mul_inv_cancel_right]⟩

private theorem isConj_ofFn_prod_nsmul_one {G : Type*} [Group G] (m : ℕ)
    (f : Fin (m + 1) → G) (r : ℕ) :
    IsConj ((List.ofFn fun j : Fin (m + 1) ↦ f (j + r • (1 : Fin (m + 1)))).prod)
      ((List.ofFn f).prod) := by
  induction r generalizing f with
  | zero =>
    simp only [zero_smul, add_zero]
    exact IsConj.refl _
  | succ r ih =>
    have hstep :
        (fun j : Fin (m + 1) ↦ f (j + (r + 1) • (1 : Fin (m + 1)))) =
          fun j : Fin (m + 1) ↦ (fun i ↦ f (i + r • (1 : Fin (m + 1)))) (j + 1) := by
      funext j
      rw [succ_nsmul', ← add_assoc]
    rw [hstep]
    exact (isConj_ofFn_prod_add_one m _).trans (ih f)

private theorem val_nsmul_one_fin (d r : ℕ) :
    (r • (1 : Fin (d + 2))).val = r % (d + 2) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [succ_nsmul, Fin.val_add, ih, Fin.val_one, Nat.mod_add_mod]

private theorem fin_eq_val_nsmul_one (m : ℕ) (a : Fin (m + 1)) :
    a.val • (1 : Fin (m + 1)) = a := by
  cases m with
  | zero => ext; omega
  | succ d =>
    rw [Fin.ext_iff, val_nsmul_one_fin, Nat.mod_eq_of_lt a.isLt]

private theorem cycTuple_term_smul_eq {G : Type*} [Group G] {R : Type*} [CommSemiring R]
    (S : Finset G) (c : G → R) (m : ℕ) (t : Multiplicative (Fin (m + 1)))
    (w : CycTuple (m + 1) S) :
    Finsupp.single (ConjClasses.mk ((List.ofFn fun j ↦ (((t • w).fn j : S) : G)).prod))
        (∏ j : Fin (m + 1), c ((t • w).fn j)) =
      Finsupp.single (ConjClasses.mk ((List.ofFn fun j ↦ (w.fn j : G)).prod))
        (∏ j : Fin (m + 1), c (w.fn j)) := by
  have hconj :
      ConjClasses.mk ((List.ofFn fun j : Fin (m + 1) ↦ (w.fn (j + t.toAdd) : G)).prod) =
        ConjClasses.mk ((List.ofFn fun j : Fin (m + 1) ↦ (w.fn j : G)).prod) := by
    rw [ConjClasses.mk_eq_mk_iff_isConj, ← fin_eq_val_nsmul_one m t.toAdd]
    exact isConj_ofFn_prod_nsmul_one m (fun j ↦ (w.fn j : G)) t.toAdd.val
  have hprod :
      ∏ j : Fin (m + 1), c (w.fn (j + t.toAdd)) = ∏ j : Fin (m + 1), c (w.fn j) :=
    Equiv.prod_comp (Equiv.addRight t.toAdd) fun j ↦ c (w.fn j)
  exact congrArg₂ Finsupp.single hconj hprod

private theorem cycTuple_fixed_const {m : ℕ} {α : Type*} {w : CycTuple (m + 1) α}
    (hw : ∀ t : Multiplicative (Fin (m + 1)), t • w = w) (j : Fin (m + 1)) :
    w.fn j = w.fn 0 := by
  have hj := congrArg (fun u : CycTuple (m + 1) α ↦ u.fn 0) (hw (Multiplicative.ofAdd j))
  change w.fn (0 + (Multiplicative.ofAdd j).toAdd) = w.fn 0 at hj
  rwa [toAdd_ofAdd, zero_add] at hj

private theorem finsupp_finset_sum_apply {ι α M : Type*} [AddCommMonoid M] (s : Finset ι)
    (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, add_apply, ih]

private theorem classTraceLinearMap_zmod_pow_prime_pow {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) (k : ℕ) (S : Finset G) (c : G → ZMod p) :
    classTraceLinearMap (ZMod p) G ((∑ g ∈ S, single g (c g)) ^ (p ^ k)) =
      ∑ g ∈ S, Finsupp.single (ConjClasses.mk (g ^ (p ^ k))) (c g) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero k hp.ne_zero)
  have hm' : m + 1 = p ^ k := hm.symm
  rw [← hm', sum_single_pow_eq_sum_cycTuple, map_sum]
  simp_rw [classTraceLinearMap_single]
  let H := Multiplicative (Fin (m + 1))
  let W := CycTuple (m + 1) S
  let term : W → (ConjClasses G →₀ ZMod p) := fun w ↦
    Finsupp.single (ConjClasses.mk ((List.ofFn fun j ↦ (w.fn j : G)).prod))
      (∏ j : Fin (m + 1), c (w.fn j))
  change ∑ w : W, term w = _
  rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset W))
    (p := fun w : W ↦ ∀ t : H, t • w = w)]
  have hnonfixed :
      ∑ w ∈ Finset.univ.filter (fun w : W ↦ ¬ ∀ t : H, t • w = w), term w = 0 := by
    let NF := Finset.univ.filter (fun w : W ↦ ¬ ∀ t : H, t • w = w)
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := (Quotient.mk (MulAction.orbitRel H W) : W → MulAction.orbitRel.Quotient H W))
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    by_cases hne : (NF.filter fun w ↦ Quotient.mk (MulAction.orbitRel H W) w = q).Nonempty
    · obtain ⟨w₀, hw₀⟩ := hne
      rw [Finset.mem_filter] at hw₀
      rcases hw₀ with ⟨hw₀_nf, rfl⟩
      have hnf₀ : ¬ ∀ t : H, t • w₀ = w₀ := (Finset.mem_filter.mp hw₀_nf).2
      push Not at hnf₀
      obtain ⟨t₀, ht₀⟩ := hnf₀
      let F := NF.filter fun w ↦
        Quotient.mk (MulAction.orbitRel H W) w = Quotient.mk (MulAction.orbitRel H W) w₀
      have hF_eq : F = Finset.univ.filter fun w : W ↦ w ∈ MulAction.orbit H w₀ := by
        ext w
        simp only [F, NF, Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq'',
          MulAction.orbitRel_apply]
        refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
        obtain ⟨t, rfl⟩ := h
        intro hall
        apply ht₀
        have hspec := hall (t * t₀ * t⁻¹)
        have hmul : (t * t₀ * t⁻¹) • (t • w₀) = t • (t₀ • w₀) := by
          rw [mul_smul, mul_smul, inv_smul_smul]
        have hinv := congrArg (fun u : W ↦ t⁻¹ • u) (hmul.symm.trans hspec)
        simpa [inv_smul_smul] using hinv
      have hterm_const : ∀ w ∈ F, term w = term w₀ := by
        intro w hw
        rw [hF_eq, Finset.mem_filter] at hw
        obtain ⟨t, rfl⟩ := hw.2
        exact cycTuple_term_smul_eq S c m t w₀
      rw [Finset.sum_congr rfl hterm_const, Finset.sum_const]
      have hcard_orbit : F.card = Fintype.card (MulAction.orbit H w₀) := by
        rw [hF_eq, ← Fintype.card_subtype]
      have hdvd_H : F.card ∣ Fintype.card H := by
        rw [hcard_orbit, ← MulAction.card_orbit_mul_card_stabilizer_eq_card_group H w₀]
        exact dvd_mul_right _ _
      have hcard_H : Fintype.card H = p ^ k := by
        change Fintype.card (Multiplicative (Fin (m + 1))) = p ^ k
        rw [Fintype.card_multiplicative, Fintype.card_fin, hm']
      have hdvd_pk : F.card ∣ p ^ k := hcard_H ▸ hdvd_H
      have hcard_gt_one : 1 < F.card := by
        refine Finset.one_lt_card.mpr ⟨w₀, ?_, t₀ • w₀, ?_, ht₀.symm⟩
        · rw [hF_eq, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, MulAction.mem_orbit_self w₀⟩
        · rw [hF_eq, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, MulAction.mem_orbit _ _⟩
      obtain ⟨j, -, hj_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd_pk
      have hj_ne : j ≠ 0 := by
        rintro rfl
        rw [pow_zero] at hj_eq
        omega
      have hp_dvd : p ∣ F.card := hj_eq ▸ dvd_pow_self p hj_ne
      have hzmod_zero : (F.card : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff F.card p).mpr hp_dvd
      rw [← Nat.cast_smul_eq_nsmul (ZMod p), hzmod_zero, zero_smul]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
  rw [hnonfixed, add_zero]
  refine Finset.sum_bij (fun (w : W) _ ↦ (w.fn 0 : G)) ?_ ?_ ?_ ?_
  · intro w _
    exact (w.fn 0).property
  · intro w₁ hw₁ w₂ hw₂ h0
    apply (cycTupleEquiv (m + 1) S).injective
    funext j
    change w₁.fn j = w₂.fn j
    rw [cycTuple_fixed_const (Finset.mem_filter.mp hw₁).2 j,
      cycTuple_fixed_const (Finset.mem_filter.mp hw₂).2 j]
    exact Subtype.ext h0
  · intro g hg
    refine ⟨⟨fun _ ↦ ⟨g, hg⟩⟩, ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, fun _ ↦ rfl⟩
  · intro w hw
    have hw_const := cycTuple_fixed_const (Finset.mem_filter.mp hw).2
    let g₀ : G := (w.fn 0 : G)
    let x₀ : ZMod p := c g₀
    have hfn_eq : (fun j : Fin (m + 1) ↦ (w.fn j : G)) = fun _ ↦ g₀ :=
      funext fun j ↦ congrArg Subtype.val (hw_const j)
    have hlist : (List.ofFn fun j : Fin (m + 1) ↦ (w.fn j : G)).prod = g₀ ^ (m + 1) := by
      rw [hfn_eq, List.ofFn_const, List.prod_replicate]
    have hprod : ∏ j : Fin (m + 1), c (w.fn j) = x₀ := by
      have hconst_prod : ∏ j : Fin (m + 1), c (w.fn j) = x₀ ^ (m + 1) := by
        simp_rw [hw_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rfl
      have hx₀ : x₀ ^ (m + 1) = x₀ := by
        rw [hm', ZMod.pow_card_pow]
      exact hconst_prod.trans hx₀
    dsimp only [term]
    rw [hlist, hprod]

/-- **Passman's Prime-Power Modular Class-Trace Congruence**: for any group `G` (not necessarily
finite), prime `p`, `k : ℕ`, `u : MonoidAlgebra ℤ G`, and conjugacy class `C : ConjClasses G`,
`classTraceLinearMap ℤ G (u ^ (p ^ k)) C` is congruent modulo `p` to the sum of `u.coeff g` over
all `g ∈ u.coeff.support` with `ConjClasses.mk (g ^ (p ^ k)) = C`. -/
theorem classTrace_pow_prime_pow_modEq {G : Type*} [Group G] {p : ℕ} (hp : p.Prime) (k : ℕ)
    (u : MonoidAlgebra ℤ G) (C : ConjClasses G)
    [DecidablePred fun g : G ↦ ConjClasses.mk (g ^ (p ^ k)) = C] :
    Int.ModEq p (classTraceLinearMap ℤ G (u ^ (p ^ k)) C)
      (∑ g ∈ u.coeff.support with ConjClasses.mk (g ^ (p ^ k)) = C, u.coeff g) := by
  classical
  let π : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hu_sum : mapRingHom G π u = ∑ g ∈ u.coeff.support, single g (π (u.coeff g)) := by
    ext g
    rw [coeff_mapRingHom]
    have hsum_coeff :
        (∑ h ∈ u.coeff.support, single h (π (u.coeff h))).coeff g =
          ∑ h ∈ u.coeff.support, (single h (π (u.coeff h))).coeff g := by
      change (coeffLinearEquiv (ZMod p)) (∑ h ∈ u.coeff.support, single h (π (u.coeff h))) g = _
      rw [map_sum, finsupp_finset_sum_apply]
      rfl
    rw [hsum_coeff]
    simp_rw [coeff_single, Finsupp.single_apply]
    by_cases hg : g ∈ u.coeff.support
    · simp [hg]
    · simp [hg, Finsupp.notMem_support_iff.mp hg]
  have hmod := congrArg (fun f : ConjClasses G →₀ ZMod p ↦ f C)
    (classTraceLinearMap_zmod_pow_prime_pow hp k u.coeff.support fun g ↦ π (u.coeff g))
  rw [← hu_sum, ← map_pow, classTraceLinearMap_mapRingHom_apply, finsupp_finset_sum_apply] at hmod
  have hrhs :
      ∑ g ∈ u.coeff.support,
          (Finsupp.single (ConjClasses.mk (g ^ (p ^ k))) (π (u.coeff g))) C =
        π (∑ g ∈ u.coeff.support with ConjClasses.mk (g ^ (p ^ k)) = C, u.coeff g) := by
    rw [Finset.sum_filter, map_sum]
    exact Finset.sum_congr rfl fun g _ ↦ by
      rw [Finsupp.single_apply, apply_ite π, map_zero]
      exact if_congr eq_comm rfl rfl
  rw [hrhs] at hmod
  exact (ZMod.intCast_eq_intCast_iff _ _ p).mp hmod

/-- Partial-augmentation form of Passman's prime-power congruence: for any group `G`, prime `p`,
`k : ℕ`, `u : MonoidAlgebra ℤ G`, and `s : G`, `partialAugmentation s (u ^ (p ^ k))` is congruent
modulo `p` to the sum of `u.coeff g` over `g ∈ u.coeff.support` with `IsConj (g ^ (p ^ k)) s`. -/
theorem partialAugmentation_pow_prime_pow_modEq {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    (k : ℕ) (u : MonoidAlgebra ℤ G) (s : G)
    [DecidablePred fun g : G ↦ IsConj (g ^ (p ^ k)) s] :
    Int.ModEq p (partialAugmentation s (u ^ (p ^ k)))
      (∑ g ∈ u.coeff.support with IsConj (g ^ (p ^ k)) s, u.coeff g) := by
  let _ : DecidablePred fun g : G ↦ ConjClasses.mk (g ^ (p ^ k)) = ConjClasses.mk s :=
    Classical.decPred _
  rw [partialAugmentation_def]
  have hmod := classTrace_pow_prime_pow_modEq hp k u (ConjClasses.mk s)
  have hsum :
      (∑ g ∈ u.coeff.support with ConjClasses.mk (g ^ (p ^ k)) = ConjClasses.mk s, u.coeff g) =
        ∑ g ∈ u.coeff.support with IsConj (g ^ (p ^ k)) s, u.coeff g := by
    refine Finset.sum_congr (Finset.filter_congr fun g _ ↦ ?_) fun _ _ ↦ rfl
    exact ConjClasses.mk_eq_mk_iff_isConj
  rwa [hsum] at hmod

/-- Identity-coefficient form of Passman's prime-power congruence: for any group `G`, prime `p`,
`k : ℕ`, and `u : MonoidAlgebra ℤ G`, `(u ^ (p ^ k)).coeff 1` is congruent modulo `p` to the sum
of `u.coeff g` over `g ∈ u.coeff.support` with `g ^ (p ^ k) = 1`. -/
theorem coeff_one_pow_prime_pow_modEq {G : Type*} [Group G] {p : ℕ} (hp : p.Prime) (k : ℕ)
    (u : MonoidAlgebra ℤ G) [DecidablePred fun g : G ↦ g ^ (p ^ k) = 1] :
    Int.ModEq p ((u ^ (p ^ k)).coeff 1)
      (∑ g ∈ u.coeff.support with g ^ (p ^ k) = 1, u.coeff g) := by
  let _ : DecidablePred fun g : G ↦ IsConj (g ^ (p ^ k)) (1 : G) := Classical.decPred _
  rw [← partialAugmentation_one]
  have hmod := partialAugmentation_pow_prime_pow_modEq hp k u (1 : G)
  have hsum :
      (∑ g ∈ u.coeff.support with IsConj (g ^ (p ^ k)) (1 : G), u.coeff g) =
        ∑ g ∈ u.coeff.support with g ^ (p ^ k) = 1, u.coeff g := by
    refine Finset.sum_congr (Finset.filter_congr fun g _ ↦ ?_) fun _ _ ↦ rfl
    exact isConj_one_left
  rwa [hsum] at hmod

end PassmanCongruence

/-! ### 3. Cohn–Livingstone Exponent Theorem -/

section CohnLivingstone

/-- **Cohn–Livingstone Prime-Power Order Theorem**: if `G` is a finite group and
`u : normalizedUnits ℤ G` has multiplicative order `p ^ k` for a prime `p` and `0 < k`, then `G`
contains an element `g : G` of multiplicative order `p ^ k`. -/
theorem exists_orderOf_eq_prime_pow_of_mem_normalizedUnits {G : Type*} [Group G] [Finite G]
    {u : normalizedUnits ℤ G} {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (hord : orderOf u = p ^ k) :
    ∃ g : G, orderOf g = p ^ k := by
  classical
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let u₀ : MonoidAlgebra ℤ G := ((u : (MonoidAlgebra ℤ G)ˣ) : MonoidAlgebra ℤ G)
  have hu_fin : IsOfFinOrder u :=
    orderOf_pos_iff.mp (hord ▸ pow_pos hp.pos (j + 1))
  have hu_pow_eq_one : u₀ ^ (p ^ (j + 1)) = 1 := by
    have hpow : u ^ (p ^ (j + 1)) = 1 := by
      rw [← hord, pow_orderOf_eq_one]
    rw [← Units.val_pow_eq_pow_val, ← Subgroup.coe_pow, hpow]
    rfl
  have hc_succ : (u₀ ^ (p ^ (j + 1))).coeff 1 = 1 := by
    rw [hu_pow_eq_one, one_def, coeff_single, Finsupp.single_eq_same]
  have hmod_succ := coeff_one_pow_prime_pow_modEq hp (j + 1) u₀
  rw [hc_succ] at hmod_succ
  let v : normalizedUnits ℤ G := u ^ (p ^ j)
  have hv_fin : IsOfFinOrder v := hu_fin.pow
  have hv_ne : v ≠ 1 := by
    intro hv1
    have hdvd : orderOf u ∣ p ^ j := orderOf_dvd_of_pow_eq_one hv1
    rw [hord] at hdvd
    have hle := Nat.le_of_dvd (pow_pos hp.pos j) hdvd
    exact (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self j)).not_ge hle
  have hc_prev : (u₀ ^ (p ^ j)).coeff 1 = 0 := by
    simpa [u₀, v] using coeff_one_eq_zero_of_mem_normalizedUnits_of_isOfFinOrder hv_fin hv_ne
  have hmod_prev := coeff_one_pow_prime_pow_modEq hp j u₀
  rw [hc_prev] at hmod_prev
  let A := u₀.coeff.support.filter fun g : G ↦ g ^ (p ^ (j + 1)) = 1
  let B := u₀.coeff.support.filter fun g : G ↦ g ^ (p ^ j) = 1
  have hBA : B ⊆ A := by
    intro g hg
    rw [Finset.mem_filter] at hg ⊢
    refine ⟨hg.1, ?_⟩
    rw [pow_succ, pow_mul, hg.2, one_pow]
  have hsplit : ∑ g ∈ A, u₀.coeff g = ∑ g ∈ B, u₀.coeff g + ∑ g ∈ A \ B, u₀.coeff g := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hBA]
  have hmod_diff : Int.ModEq p 1 (∑ g ∈ A \ B, u₀.coeff g) := by
    have hsub := hmod_succ.sub hmod_prev
    change Int.ModEq p (1 - 0) (∑ g ∈ A, u₀.coeff g - ∑ g ∈ B, u₀.coeff g) at hsub
    simpa [hsplit] using hsub
  have hnonempty : (A \ B).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    rw [hemp, Finset.sum_empty] at hmod_diff
    have hdvd_one : (p : ℤ) ∣ 1 - 0 := (Int.modEq_iff_dvd.mp hmod_diff.symm)
    rw [sub_zero] at hdvd_one
    have hp_dvd_one : p ∣ 1 := Int.ofNat_dvd.mp hdvd_one
    exact hp.ne_one (Nat.dvd_one.mp hp_dvd_one)
  obtain ⟨g, hg⟩ := hnonempty
  rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hg
  have hg_succ : g ^ (p ^ (j + 1)) = 1 := hg.1.2
  have hg_prev : g ^ (p ^ j) ≠ 1 := fun h ↦ hg.2 ⟨hg.1.1, h⟩
  have hdvd_g : orderOf g ∣ p ^ (j + 1) := orderOf_dvd_of_pow_eq_one hg_succ
  obtain ⟨m, hm_le, hm_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd_g
  have hm_eq_succ : m = j + 1 := by
    by_contra hm_ne
    have hm_le_j : m ≤ j := Nat.lt_succ_iff.mp (lt_of_le_of_ne hm_le hm_ne)
    have hdvd_pj : orderOf g ∣ p ^ j := hm_eq ▸ pow_dvd_pow p hm_le_j
    exact hg_prev (orderOf_dvd_iff_pow_eq_one.mp hdvd_pj)
  exact ⟨g, hm_eq.trans (congrArg (p ^ ·) hm_eq_succ)⟩

/-- **Cohn–Livingstone Exponent Theorem**: for any finite group `G`, the multiplicative order of
every finite-order normalized unit `u : normalizedUnits ℤ G` divides `Monoid.exponent G`. -/
theorem orderOf_normalizedUnit_dvd_exponent {G : Type*} [Group G] [Finite G]
    {u : normalizedUnits ℤ G} (hu : IsOfFinOrder u) :
    orderOf u ∣ Monoid.exponent G := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hdvd
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hv : orderOf (u ^ (orderOf u / p ^ k)) = p ^ k :=
      orderOf_pow_orderOf_div (orderOf_pos_iff.mpr hu).ne' hdvd
    obtain ⟨g, hg⟩ := exists_orderOf_eq_prime_pow_of_mem_normalizedUnits hp hk hv
    exact hg ▸ Monoid.order_dvd_exponent g

/-- Every finite-order normalized unit `u : normalizedUnits ℤ G` over a finite group `G` satisfies
`u ^ Monoid.exponent G = 1`. -/
theorem normalizedUnit_pow_exponent_eq_one {G : Type*} [Group G] [Finite G]
    {u : normalizedUnits ℤ G} (hu : IsOfFinOrder u) :
    u ^ Monoid.exponent G = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp (orderOf_normalizedUnit_dvd_exponent hu)

/-- If `a ≡ b [MOD Monoid.exponent G]`, then `u ^ a = u ^ b` for every finite-order normalized
unit `u : normalizedUnits ℤ G` over a finite group `G`. -/
theorem normalizedUnit_pow_eq_of_modEq_exponent {G : Type*} [Group G] [Finite G]
    {u : normalizedUnits ℤ G} (hu : IsOfFinOrder u) {a b : ℕ}
    (hab : a ≡ b [MOD Monoid.exponent G]) :
    u ^ a = u ^ b := by
  have helper : ∀ {x y : ℕ}, x ≤ y → x ≡ y [MOD Monoid.exponent G] → u ^ x = u ^ y := by
    intro x y hxy hmod
    obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hxy).mp hmod
    have hy : y = x + Monoid.exponent G * q := by omega
    rw [hy, pow_add, pow_mul, normalizedUnit_pow_exponent_eq_one hu, one_pow, mul_one]
  rcases le_total a b with hab_le | hba_le
  · exact helper hab_le hab
  · exact (helper hba_le hab.symm).symm

end CohnLivingstone

/-! ### 4. Non-Abelian Symmetric-Group Sharpness Witnesses -/

section Witnesses

/-- The standard 3-cycle `(0 1)(1 2) = (0 1 2)` in `Equiv.Perm (Fin 3)`. -/
def permFinThreeCycle : Equiv.Perm (Fin 3) :=
  Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2

/-- Explicit definition of `MonoidAlgebra.permFinThreeCycle`. -/
theorem permFinThreeCycle_def :
    permFinThreeCycle = Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 := by
  rfl

/-- Concrete nontrivial finite-order normalized unit in `ℤ[Equiv.Perm (Fin 3)]` induced by the
3-cycle `permFinThreeCycle`. -/
noncomputable def permFinThreeCycleNormalizedUnit : normalizedUnits ℤ (Equiv.Perm (Fin 3)) :=
  ⟨(of ℤ (Equiv.Perm (Fin 3))).toHomUnits permFinThreeCycle,
    of_mem_normalizedUnits permFinThreeCycle⟩

/-- Explicit definition of `MonoidAlgebra.permFinThreeCycleNormalizedUnit`. -/
theorem permFinThreeCycleNormalizedUnit_def :
    permFinThreeCycleNormalizedUnit =
      ⟨(of ℤ (Equiv.Perm (Fin 3))).toHomUnits permFinThreeCycle,
        of_mem_normalizedUnits permFinThreeCycle⟩ := by
  rfl

private theorem orderOf_permFinThreeCycle : orderOf permFinThreeCycle = 3 := by
  have hpow3 : permFinThreeCycle ^ 3 = 1 := by decide
  have hne1 : permFinThreeCycle ≠ 1 := by decide
  have hdvd : orderOf permFinThreeCycle ∣ 3 := orderOf_dvd_of_pow_eq_one hpow3
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvd with h1 | h3
  · exact absurd (orderOf_eq_one_iff.mp h1) hne1
  · exact h3

/-- The group exponent of the non-abelian symmetric group `Equiv.Perm (Fin 3)` equals `6`. -/
theorem exponent_permFinThree : Monoid.exponent (Equiv.Perm (Fin 3)) = 6 := by
  apply Nat.dvd_antisymm
  · refine Monoid.exponent_dvd_of_forall_pow_eq_one fun τ ↦ ?_
    revert τ
    decide
  · have h2 : 2 ∣ Monoid.exponent (Equiv.Perm (Fin 3)) := by
      have hord2 : orderOf (Equiv.swap (0 : Fin 3) 1) = 2 := by
        have hsq : Equiv.swap (0 : Fin 3) 1 ^ 2 = 1 := by decide
        have hne : Equiv.swap (0 : Fin 3) 1 ≠ 1 := by decide
        rcases (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hsq) with h1 | h2
        · exact absurd (orderOf_eq_one_iff.mp h1) hne
        · exact h2
      rw [← hord2]
      exact Monoid.order_dvd_exponent (Equiv.swap (0 : Fin 3) 1)
    have h3 : 3 ∣ Monoid.exponent (Equiv.Perm (Fin 3)) := by
      have h3_raw := Monoid.order_dvd_exponent permFinThreeCycle
      rwa [orderOf_permFinThreeCycle] at h3_raw
    exact (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2 h3

/-- Non-vacuity witness on `Equiv.Perm (Fin 3)`: `permFinThreeCycleNormalizedUnit` has finite
multiplicative order `3` dividing `Monoid.exponent (Equiv.Perm (Fin 3)) = 6`, and has vanishing
identity coefficient `0`. -/
theorem orderOf_permFinThreeCycleNormalizedUnit :
    orderOf permFinThreeCycleNormalizedUnit = 3 ∧
      orderOf permFinThreeCycleNormalizedUnit ∣ Monoid.exponent (Equiv.Perm (Fin 3)) ∧
      ((permFinThreeCycleNormalizedUnit : (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))ˣ) :
        MonoidAlgebra ℤ (Equiv.Perm (Fin 3))).coeff 1 = 0 := by
  have hpow3 : permFinThreeCycleNormalizedUnit ^ 3 = 1 := by
    apply Subtype.ext
    apply Units.ext
    change (((of ℤ (Equiv.Perm (Fin 3))).toHomUnits permFinThreeCycle ^ 3 :
      (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))ˣ) : MonoidAlgebra ℤ (Equiv.Perm (Fin 3))) = 1
    rw [← map_pow, (by decide : permFinThreeCycle ^ 3 = 1), map_one, Units.val_one]
  have hc1 : ((permFinThreeCycleNormalizedUnit : (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))ˣ) :
      MonoidAlgebra ℤ (Equiv.Perm (Fin 3))).coeff 1 = 0 := by
    change (of ℤ (Equiv.Perm (Fin 3)) permFinThreeCycle).coeff 1 = 0
    rw [of_apply, coeff_single, Finsupp.single_eq_of_ne (by decide)]
  have hne1 : permFinThreeCycleNormalizedUnit ≠ 1 := by
    intro h1
    have hc := congrArg (fun v : normalizedUnits ℤ (Equiv.Perm (Fin 3)) ↦
      ((v : (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))ˣ) :
        MonoidAlgebra ℤ (Equiv.Perm (Fin 3))).coeff 1) h1
    rw [hc1] at hc
    change (0 : ℤ) = (1 : MonoidAlgebra ℤ (Equiv.Perm (Fin 3))).coeff 1 at hc
    rw [one_def, coeff_single, Finsupp.single_eq_same] at hc
    omega
  have hord : orderOf permFinThreeCycleNormalizedUnit = 3 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp (orderOf_dvd_of_pow_eq_one hpow3) with
      h1 | h3
    · exact absurd (orderOf_eq_one_iff.mp h1) hne1
    · exact h3
  refine ⟨hord, ?_, hc1⟩
  rw [hord, exponent_permFinThree]
  decide

/-- Sharpness of normalization in Berman–Higman: `-1` in `(MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))ˣ`
has finite order `2`, is not normalized, and has nonzero identity coefficient `-1`. -/
theorem neg_one_units_permFinThree_sharpness :
    (-1 : (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))ˣ) ∉
        normalizedUnits ℤ (Equiv.Perm (Fin 3)) ∧
      orderOf (-1 : (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))ˣ) = 2 ∧
      ((-1 : (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))ˣ) :
        MonoidAlgebra ℤ (Equiv.Perm (Fin 3))).coeff 1 = -1 := by
  have hnotMem :
      (-1 : (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))ˣ) ∉
        normalizedUnits ℤ (Equiv.Perm (Fin 3)) :=
    neg_one_notMem_normalizedUnits
  have hc1 :
      ((-1 : (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))ˣ) :
        MonoidAlgebra ℤ (Equiv.Perm (Fin 3))).coeff 1 = -1 := by
    rw [Units.val_neg, Units.val_one, coeff_neg, one_def, coeff_single, _root_.neg_apply,
      Finsupp.single_eq_same]
  have hne1 : (-1 : (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))ˣ) ≠ 1 := by
    intro h
    have hc := congrArg (fun u : (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))ˣ ↦
      (u : MonoidAlgebra ℤ (Equiv.Perm (Fin 3))).coeff 1) h
    rw [hc1, Units.val_one, one_def, coeff_single, Finsupp.single_eq_same] at hc
    omega
  have hsq : (-1 : (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))ˣ) ^ 2 = 1 := by
    ext
    simp
  have hord : orderOf (-1 : (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))ˣ) = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hsq) with h1 | h2
    · exact absurd (orderOf_eq_one_iff.mp h1) hne1
    · exact h2
  exact ⟨hnotMem, hord, hc1⟩

/-- Sharpness of centrality in the Berman–Higman central partial-augmentation theorem: the inverse
3-cycle `permFinThreeCycle⁻¹` is non-central and distinct from `permFinThreeCycleNormalizedUnit`,
yet its partial augmentation equals `1 ≠ 0`. -/
theorem partialAugmentation_noncenter_permFinThree_ne_zero :
    permFinThreeCycle⁻¹ ∉ Subgroup.center (Equiv.Perm (Fin 3)) ∧
      ((permFinThreeCycleNormalizedUnit : (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))ˣ) :
        MonoidAlgebra ℤ (Equiv.Perm (Fin 3))) ≠ single permFinThreeCycle⁻¹ 1 ∧
      partialAugmentation permFinThreeCycle⁻¹
        ((permFinThreeCycleNormalizedUnit : (MonoidAlgebra ℤ (Equiv.Perm (Fin 3)))ˣ) :
          MonoidAlgebra ℤ (Equiv.Perm (Fin 3))) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro hz
    have hcomm := Subgroup.mem_center_iff.mp hz (Equiv.swap (0 : Fin 3) 1)
    revert hcomm
    decide
  · intro heq
    have hc := congrArg (fun x : MonoidAlgebra ℤ (Equiv.Perm (Fin 3)) ↦
      x.coeff permFinThreeCycle) heq
    change (of ℤ (Equiv.Perm (Fin 3)) permFinThreeCycle).coeff permFinThreeCycle =
      (single permFinThreeCycle⁻¹ (1 : ℤ)).coeff permFinThreeCycle at hc
    rw [of_apply, coeff_single, Finsupp.single_eq_same, coeff_single,
      Finsupp.single_eq_of_ne (by decide)] at hc
    omega
  · change partialAugmentation permFinThreeCycle⁻¹
      (of ℤ (Equiv.Perm (Fin 3)) permFinThreeCycle) = 1
    rw [of_apply, partialAugmentation_single]
    have hconj : IsConj permFinThreeCycle⁻¹ permFinThreeCycle :=
      isConj_iff.mpr ⟨Equiv.swap (0 : Fin 3) 2, by decide⟩
    exact ite_eq_left_iff.mpr fun h ↦ (h hconj).elim

end Witnesses

end MonoidAlgebra
