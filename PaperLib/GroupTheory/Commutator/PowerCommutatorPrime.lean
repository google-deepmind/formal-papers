module

public import PaperLib.GroupTheory.Commutator.HallPetrescu
public import PaperLib.GroupTheory.PGroup.AgemoOhm
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.RegularWreathProduct

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases

/-!
# Cyclic Wreath Products of Prime Order and the Hall–Petrescu Class-$p$ Power Formula

This module develops two general ingredients for power-commutator calculations modulo lower central
subgroups of length $p$ (for odd primes $p > 2$):

1. **Prime cyclic regular wreath product $C_p \wr_r C_p$**: for
   `RegularWreathProduct (Multiplicative (ZMod p)) (Multiplicative (ZMod p))` with $p$ prime, we
   prove $\gamma_p(C_p \wr_r C_p) = \bot$ (`0`-indexed `lowerCentralSeries`),
   $\mho_1(\gamma_1(C_p \wr_r C_p)) = \bot$, and exhibit elements $x_0, y_0 \in C_p \wr_r C_p$
   such that $x_0^p = y_0^p = 1$ yet $(x_0 y_0)^p \ne 1$.
2. **`Group.hallPetrescu_pow_prime_of_nilpotencyClass_le`**: evaluating the free-group
   Hall–Petrescu word at exponent $p$ produces a universal integer $N$ with $p \nmid N$ such that
   for every group $H$ satisfying $\gamma_p(H) = \bot$ and $\mho_1(\gamma_1(H)) = \bot$, and every
   pair $x, y \in H$ with $[x, \gamma_j(H)] \le \gamma_{j+2}(H)$ for $1 \le j \le p - 2$,
   $$x^p y^p = (x y)^p \cdot [y, \dots, y, x, y]^N.$$

## Main declarations

* `RegularWreathProduct.zmod_lowerCentralSeries_prime_eq_bot`,
  `RegularWreathProduct.zmod_agemo_lowerCentralSeries_one_eq_bot`,
  `RegularWreathProduct.exists_zmod_pow_ne_one`.
* `Group.hallPetrescu_pow_prime_of_nilpotencyClass_le`.

## References

* Noureddine Snanou, *On p-groups of maximal class*, arXiv:2006.15737 (2020) (source licensed
  under CC BY 4.0).
-/

public section

open Subgroup
open scoped commutatorElement

/-! ### 1. The Regular Wreath Product $C_p \wr_r C_p$ -/

namespace RegularWreathProduct

section ZModPrime

private def toBase (p : ℕ) (v : ZMod p → ZMod p) :
    Multiplicative (ZMod p) → Multiplicative (ZMod p) :=
  fun x ↦ Multiplicative.ofAdd (v x.toAdd)

private lemma toBase_zero (p : ℕ) : toBase p 0 = 1 := rfl

private lemma toBase_add (p : ℕ) (u v : ZMod p → ZMod p) :
    toBase p (u + v) = toBase p u * toBase p v := rfl

private lemma toBase_neg (p : ℕ) (u : ZMod p → ZMod p) :
    toBase p (-u) = (toBase p u)⁻¹ := rfl

private lemma toBase_sub (p : ℕ) (u v : ZMod p → ZMod p) :
    toBase p (u - v) = toBase p u * (toBase p v)⁻¹ := by
  funext x
  simp [toBase, sub_eq_add_neg, ofAdd_add, ofAdd_neg]

private noncomputable def cyclicShiftEnd (p : ℕ) : Module.End (ZMod p) (ZMod p → ZMod p) where
  toFun v i := v (i - 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma cyclicShiftEnd_pow_apply (p : ℕ) :
    ∀ (m : ℕ) (v : ZMod p → ZMod p) (i : ZMod p),
      ((cyclicShiftEnd p) ^ m) v i = v (i - (m : ZMod p))
  | 0, v, i => by simp
  | m + 1, v, i => by
    rw [pow_succ, mul_apply_eq_comp, cyclicShiftEnd_pow_apply]
    change v (i - (m : ZMod p) - 1) = v (i - ((m + 1 : ℕ) : ZMod p))
    rw [Nat.cast_succ, sub_sub]

private lemma toBase_shift_eq_pow (p : ℕ) [NeZero p] (t : Multiplicative (ZMod p))
    (v : ZMod p → ZMod p) :
    (fun x ↦ toBase p v (t⁻¹ * x)) = toBase p (((cyclicShiftEnd p) ^ t.toAdd.val) v) := by
  funext x
  simp only [toBase, cyclicShiftEnd_pow_apply, toAdd_mul, toAdd_inv, ZMod.natCast_zmod_val,
    neg_add_eq_sub]

private lemma one_sub_pow_eq_zero_of_prime {p : ℕ} [Fact p.Prime] :
    (1 - cyclicShiftEnd p) ^ p = 0 := by
  have hp : p.Prime := Fact.out
  let σ := cyclicShiftEnd p
  have hcomm : Commute (-σ) (1 : Module.End (ZMod p) (ZMod p → ZMod p)) :=
    Commute.one_right (-σ)
  rw [sub_eq_add_neg, add_comm 1 (-σ), hcomm.add_pow p]
  have h0 : (-σ) ^ 0 * (1 : Module.End (ZMod p) (ZMod p → ZMod p)) ^ (p - 0) *
      (p.choose 0 : Module.End (ZMod p) (ZMod p → ZMod p)) = 1 := by simp
  have hp_term : (-σ) ^ p * (1 : Module.End (ZMod p) (ZMod p → ZMod p)) ^ (p - p) *
      (p.choose p : Module.End (ZMod p) (ZMod p → ZMod p)) = (-σ) ^ p := by simp
  have hvanish : ∑ k ∈ Finset.range (p - 1),
      ((-σ) ^ (k + 1) * (1 : Module.End (ZMod p) (ZMod p → ZMod p)) ^ (p - (k + 1))) *
        (p.choose (k + 1) : Module.End (ZMod p) (ZMod p → ZMod p)) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_lt : k + 1 < p := by have := Finset.mem_range.mp hk; omega
    obtain ⟨q, hq⟩ := hp.dvd_choose_self (Nat.succ_ne_zero k) hk_lt
    have hcast : (p.choose (k + 1) : Module.End (ZMod p) (ZMod p → ZMod p)) = 0 := by
      ext v i
      simp only [hq, Nat.cast_mul, mul_apply_eq_comp, natCast_apply_eq_smul,
        Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply,
        LinearMap.zero_apply]
    rw [hcast, mul_zero]
  have hp_split_sum : ∀ f : ℕ → Module.End (ZMod p) (ZMod p → ZMod p),
      ∑ m ∈ Finset.range p, f m = f 0 + ∑ k ∈ Finset.range (p - 1), f (k + 1) := by
    intro f
    obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    have hsum := Finset.sum_range_succ' f q
    rw [show q + 1 = p by omega, show q = p - 1 by omega] at hsum
    exact hsum.trans (add_comm _ _)
  have hsplit : ∑ m ∈ Finset.range p.succ,
      ((-σ) ^ m * (1 : Module.End (ZMod p) (ZMod p → ZMod p)) ^ (p - m)) *
        (p.choose m : Module.End (ZMod p) (ZMod p → ZMod p)) =
      1 + (-σ) ^ p := by
    rw [Finset.sum_range_succ, hp_term, hp_split_sum, h0, hvanish, add_zero]
  have hσp : σ ^ p = 1 := by
    ext v i
    rw [one_apply_eq_self, cyclicShiftEnd_pow_apply, ZMod.natCast_self, sub_zero]
  have hneg_pow : ∀ n : ℕ,
      (-σ) ^ n = (if n % 2 = 0 then (1 : Module.End (ZMod p) (ZMod p → ZMod p)) else -1) *
        σ ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, pow_succ]
      split_ifs with h1 h2
      · omega
      · ext v i; simp [mul_apply_eq_comp]
      · ext v i; simp [mul_apply_eq_comp]
      · omega
  have hneg : (-σ) ^ p = -1 := by
    rw [hneg_pow]
    rcases hp.eq_two_or_odd with h2 | hodd
    · have heven : p % 2 = 0 := by omega
      simp only [heven, ↓reduceIte, one_mul, hσp]
      ext v i
      simp only [one_apply_eq_self, LinearMap.neg_apply, Pi.neg_apply]
      have h2z : ((2 : ℕ) : ZMod p) = 0 := by
        calc ((2 : ℕ) : ZMod p) = (p : ZMod p) := congrArg Nat.cast h2.symm
          _ = 0 := ZMod.natCast_self p
      have hv : v i + v i = (2 : ℕ) • v i := (two_nsmul _).symm
      exact eq_neg_of_add_eq_zero_left (by rw [hv, nsmul_eq_mul, h2z, zero_mul])
    · have hodd' : p % 2 ≠ 0 := by omega
      simp only [hodd', ↓reduceIte, hσp, mul_one]
  calc ∑ m ∈ Finset.range (p + 1),
        (-σ) ^ m * (1 : Module.End (ZMod p) (ZMod p → ZMod p)) ^ (p - m) *
          (p.choose m : Module.End (ZMod p) (ZMod p → ZMod p))
      = 1 + (-σ) ^ p := hsplit
    _ = 1 + -1 := by rw [hneg]
    _ = 0 := add_neg_cancel 1

private lemma one_sub_pow_mul_delta_pow (p m k : ℕ) :
    ((1 : Module.End (ZMod p) (ZMod p → ZMod p)) - (cyclicShiftEnd p) ^ m) *
        ((1 - cyclicShiftEnd p) ^ k) =
      ((1 - cyclicShiftEnd p) ^ (k + 1)) * (∑ i ∈ Finset.range m, (cyclicShiftEnd p) ^ i) := by
  let σ : Module.End (ZMod p) (ZMod p → ZMod p) := cyclicShiftEnd p
  let q : Module.End (ZMod p) (ZMod p → ZMod p) := ∑ i ∈ Finset.range m, σ ^ i
  have hdelta : (1 : Module.End (ZMod p) (ZMod p → ZMod p)) - σ ^ m = (1 - σ) * q := by
    dsimp only [q]
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ← ih, pow_succ', sub_mul, one_mul]
      abel
  have hcomm_one_sub : Commute σ ((1 : Module.End (ZMod p) (ZMod p → ZMod p)) - σ) :=
    (Commute.one_right σ).sub_right (Commute.refl σ)
  have hcomm_q : Commute q ((1 - σ) ^ k) :=
    Commute.sum_left (Finset.range m) (fun i ↦ σ ^ i) ((1 - σ) ^ k) fun i _ ↦
      (hcomm_one_sub.pow_left i).pow_right k
  rw [hdelta, mul_assoc, hcomm_q.eq, ← mul_assoc, ← pow_succ']

private def cyclicWreathFilt (p k : ℕ) :
    Subgroup (RegularWreathProduct (Multiplicative (ZMod p)) (Multiplicative (ZMod p))) where
  carrier := { w | w.right = 1 ∧ ∃ u : ZMod p → ZMod p,
    w.left = toBase p (((1 - cyclicShiftEnd p) ^ k) u) }
  one_mem' := ⟨rfl, 0, by simp [toBase_zero]⟩
  mul_mem' := by
    rintro a b ⟨haR, u, haL⟩ ⟨hbR, v, hbL⟩
    refine ⟨by simp [haR, hbR], u + v, ?_⟩
    simp only [RegularWreathProduct.mul_left, haR, inv_one, one_mul, haL, hbL, map_add, toBase_add]
  inv_mem' := by
    rintro a ⟨haR, u, haL⟩
    refine ⟨by simp [haR], -u, ?_⟩
    simp only [RegularWreathProduct.inv_left, haR, one_mul, haL, map_neg, toBase_neg]

private lemma mk_one_mul_inl {p : ℕ}
    (x : RegularWreathProduct (Multiplicative (ZMod p)) (Multiplicative (ZMod p))) :
    x = ⟨x.left, 1⟩ * RegularWreathProduct.inl x.right := by
  refine RegularWreathProduct.ext ?_
    (by simp [RegularWreathProduct.mul_right, RegularWreathProduct.inl])
  funext t
  simp [RegularWreathProduct.mul_left, RegularWreathProduct.inl]

private lemma cyclicWreathFilt_normal (p k : ℕ) [NeZero p] :
    (cyclicWreathFilt p k).Normal := by
  refine ⟨fun a ha g ↦ ?_⟩
  rcases ha with ⟨haR, u, haL⟩
  have hgaL : (g * a * g⁻¹).left = fun x ↦ a.left (g.right⁻¹ * x) := by
    funext x
    simp only [RegularWreathProduct.mul_left, RegularWreathProduct.mul_right,
      RegularWreathProduct.inv_left, haR, mul_one, Pi.mul_apply, Pi.inv_apply,
      mul_inv_cancel_left]
    rw [mul_comm (g.left x), mul_assoc, mul_inv_cancel, mul_one]
  have hgaR : (g * a * g⁻¹).right = 1 := by simp [haR]
  refine ⟨hgaR, ((cyclicShiftEnd p) ^ g.right.toAdd.val) u, ?_⟩
  rw [hgaL, haL, toBase_shift_eq_pow]
  have hcomm : Commute ((1 : Module.End (ZMod p) (ZMod p → ZMod p)) - cyclicShiftEnd p)
      (cyclicShiftEnd p) :=
    (Commute.one_left (cyclicShiftEnd p)).sub_left (Commute.refl (cyclicShiftEnd p))
  have hcomm_pow := (hcomm.pow_left k).pow_right g.right.toAdd.val
  have hcomp := congrArg (fun f : Module.End (ZMod p) (ZMod p → ZMod p) ↦ f u) hcomm_pow.symm
  simpa [mul_apply_eq_comp] using congrArg (toBase p) hcomp

private lemma commutator_base_inl_mem_cyclicWreathFilt (p k : ℕ) [NeZero p]
    (u : ZMod p → ZMod p) (t : Multiplicative (ZMod p)) :
    ⁅(RegularWreathProduct.mk (toBase p (((1 - cyclicShiftEnd p) ^ k) u)) 1 :
        RegularWreathProduct (Multiplicative (ZMod p)) (Multiplicative (ZMod p))),
      (RegularWreathProduct.inl t :
        RegularWreathProduct (Multiplicative (ZMod p)) (Multiplicative (ZMod p)))⁆ ∈
      cyclicWreathFilt p (k + 1) := by
  let v := ((1 - cyclicShiftEnd p) ^ k) u
  have hcommL : ⁅(RegularWreathProduct.mk (toBase p v) 1 :
        RegularWreathProduct (Multiplicative (ZMod p)) (Multiplicative (ZMod p))),
      (RegularWreathProduct.inl t :
        RegularWreathProduct (Multiplicative (ZMod p)) (Multiplicative (ZMod p)))⁆.left =
      toBase p v * (fun x ↦ toBase p v (t⁻¹ * x))⁻¹ := by
    funext x
    simp [commutatorElement_def, RegularWreathProduct.inl]
  have hcommR : ⁅(RegularWreathProduct.mk (toBase p v) 1 :
        RegularWreathProduct (Multiplicative (ZMod p)) (Multiplicative (ZMod p))),
      (RegularWreathProduct.inl t :
        RegularWreathProduct (Multiplicative (ZMod p)) (Multiplicative (ZMod p)))⁆.right = 1 := by
    simp [commutatorElement_def, RegularWreathProduct.inl]
  refine ⟨hcommR, (∑ i ∈ Finset.range t.toAdd.val, (cyclicShiftEnd p) ^ i) u, ?_⟩
  rw [hcommL, toBase_shift_eq_pow, ← toBase_sub]
  congr 1
  have hmul := congrArg (fun f : Module.End (ZMod p) (ZMod p → ZMod p) ↦ f u)
    (one_sub_pow_mul_delta_pow p t.toAdd.val k)
  simpa [v, mul_apply_eq_comp, LinearMap.sub_apply] using hmul

private lemma lowerCentralSeries_le_cyclicWreathFilt {p : ℕ} [Fact p.Prime] :
    ∀ k : ℕ, 1 ≤ k →
      (⊤ : Subgroup (RegularWreathProduct (Multiplicative (ZMod p))
        (Multiplicative (ZMod p)))).lowerCentralSeries k ≤ cyclicWreathFilt p k := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  intro k hk1
  induction k, hk1 using Nat.le_induction with
  | base =>
    let N := cyclicWreathFilt p 1
    let _ : N.Normal := cyclicWreathFilt_normal p 1
    let π := QuotientGroup.mk' N
    have hcomm_base : ∀ f g : Multiplicative (ZMod p) → Multiplicative (ZMod p),
        Commute (π ⟨f, 1⟩) (π ⟨g, 1⟩) := fun f g ↦ by
      rw [Commute, SemiconjBy, ← map_mul, ← map_mul]
      congr 1
      refine RegularWreathProduct.ext ?_ (by simp)
      funext x
      simp [mul_comm]
    have hcomm_top : ∀ s t : Multiplicative (ZMod p),
        Commute (π (RegularWreathProduct.inl s)) (π (RegularWreathProduct.inl t)) := fun s t ↦ by
      rw [Commute, SemiconjBy, ← map_mul, ← map_mul, ← map_mul, ← map_mul, mul_comm s t]
    have hcomm_mixed : ∀ (v : ZMod p → ZMod p) (t : Multiplicative (ZMod p)),
        Commute (π ⟨toBase p v, 1⟩) (π (RegularWreathProduct.inl t)) := fun v t ↦ by
      rw [commute_iff_eq, ← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
      refine (QuotientGroup.eq_one_iff _).mpr ?_
      simpa using commutator_base_inl_mem_cyclicWreathFilt p 0 v t
    have hcomm_all : ∀ x y :
        RegularWreathProduct (Multiplicative (ZMod p)) (Multiplicative (ZMod p)),
        Commute (π x) (π y) := fun x y ↦ by
      have hx : x = ⟨x.left, 1⟩ * RegularWreathProduct.inl x.right := mk_one_mul_inl x
      have hy : y = ⟨y.left, 1⟩ * RegularWreathProduct.inl y.right := mk_one_mul_inl y
      have hx_toBase : x.left = toBase p (fun i ↦ (x.left (Multiplicative.ofAdd i)).toAdd) := rfl
      have hy_toBase : y.left = toBase p (fun i ↦ (y.left (Multiplicative.ofAdd i)).toAdd) := rfl
      rw [hx, hy, map_mul, map_mul]
      refine Commute.mul_left
        (Commute.mul_right (hcomm_base _ _)
          (hx_toBase ▸ hcomm_mixed (fun i ↦ (x.left (Multiplicative.ofAdd i)).toAdd) y.right))
        (Commute.mul_right
          (hy_toBase ▸ (hcomm_mixed (fun i ↦ (y.left (Multiplicative.ofAdd i)).toAdd) x.right).symm)
          (hcomm_top _ _))
    rw [Subgroup.top_lowerCentralSeries_one, _root_.commutator_def, Subgroup.commutator_le]
    intro x _ y _
    refine (QuotientGroup.eq_one_iff (N := N) ⁅x, y⁆).mp ?_
    change π ⁅x, y⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact (hcomm_all x y).eq
  | succ k hk1 ih =>
    rw [Subgroup.lowerCentralSeries_succ]
    refine (Subgroup.commutator_mono ih le_top).trans ?_
    let N := cyclicWreathFilt p (k + 1)
    let _ : N.Normal := cyclicWreathFilt_normal p (k + 1)
    rw [Subgroup.commutator_le]
    rintro a ⟨haR, u, haL⟩ g _
    have ha_mk : a = ⟨a.left, 1⟩ := RegularWreathProduct.ext rfl haR
    have hg_split : g = ⟨g.left, 1⟩ * RegularWreathProduct.inl g.right := mk_one_mul_inl g
    have h1 : ⁅a, (⟨g.left, 1⟩ :
        RegularWreathProduct (Multiplicative (ZMod p)) (Multiplicative (ZMod p)))⁆ = 1 := by
      rw [ha_mk, commutatorElement_eq_one_iff_mul_comm]
      refine RegularWreathProduct.ext ?_ (by simp)
      funext x
      simp [mul_comm]
    have hsplit : ⁅a, g⁆ =
        ⁅a, (⟨g.left, 1⟩ :
          RegularWreathProduct (Multiplicative (ZMod p)) (Multiplicative (ZMod p)))⁆ *
          ((⟨g.left, 1⟩ :
              RegularWreathProduct (Multiplicative (ZMod p)) (Multiplicative (ZMod p))) *
            ⁅a, RegularWreathProduct.inl g.right⁆ *
            (⟨g.left, 1⟩ :
              RegularWreathProduct (Multiplicative (ZMod p)) (Multiplicative (ZMod p)))⁻¹) := by
      conv_lhs => rw [hg_split]
      rw [commutatorElement_mul_right_eq_mul_conj]
      simp only [mul_assoc]
    rw [hsplit, h1, one_mul]
    refine (cyclicWreathFilt_normal p (k + 1)).conj_mem _ ?_ ⟨g.left, 1⟩
    rw [ha_mk, haL]
    exact commutator_base_inl_mem_cyclicWreathFilt p k u g.right

/-- For every prime $p$, the regular wreath product $C_p \wr_r C_p$ satisfies
$\gamma_p(C_p \wr_r C_p) = \bot$ (`0`-indexed `lowerCentralSeries`). -/
theorem zmod_lowerCentralSeries_prime_eq_bot (p : ℕ) [Fact p.Prime] :
    (⊤ : Subgroup (RegularWreathProduct (Multiplicative (ZMod p))
      (Multiplicative (ZMod p)))).lowerCentralSeries p = ⊥ := by
  have hp : p.Prime := Fact.out
  refine le_bot_iff.mp ((lowerCentralSeries_le_cyclicWreathFilt p hp.pos).trans ?_)
  rintro w ⟨hwR, u, hwL⟩
  rw [one_sub_pow_eq_zero_of_prime, LinearMap.zero_apply, toBase_zero] at hwL
  exact Subgroup.mem_bot.mpr (RegularWreathProduct.ext hwL hwR)

/-- For every prime $p$, $\mho_1(\gamma_1(C_p \wr_r C_p)) = \bot$. -/
theorem zmod_agemo_lowerCentralSeries_one_eq_bot (p : ℕ) [Fact p.Prime] :
    ((⊤ : Subgroup (RegularWreathProduct (Multiplicative (ZMod p))
      (Multiplicative (ZMod p)))).lowerCentralSeries 1).agemo p 1 = ⊥ := by
  refine le_bot_iff.mp (Subgroup.agemo_le_iff.mpr fun w hw ↦ ?_)
  have hle1 : (⊤ : Subgroup (RegularWreathProduct (Multiplicative (ZMod p))
      (Multiplicative (ZMod p)))).lowerCentralSeries 1 ≤
      RegularWreathProduct.rightHom.ker := by
    rw [Subgroup.top_lowerCentralSeries_one]
    exact Group.Abelianization.commutator_le_ker RegularWreathProduct.rightHom
  have hwR : w.right = 1 := hle1 hw
  have hw_pow : ∀ k : ℕ, (w ^ k).left = w.left ^ k ∧ (w ^ k).right = 1 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      simp [pow_succ, ih.1, ih.2, hwR]
  rw [Subgroup.mem_bot, pow_one]
  refine RegularWreathProduct.ext ?_ (hw_pow p).2
  rw [(hw_pow p).1, RegularWreathProduct.one_left]
  funext x
  apply Multiplicative.toAdd.injective
  simp [toAdd_pow, nsmul_eq_mul]

/-- Witness elements $x_0, y_0 \in C_p \wr_r C_p$ satisfying $x_0^p = 1$, $y_0^p = 1$, and
$(x_0 y_0)^p \ne 1$. -/
theorem exists_zmod_pow_ne_one (p : ℕ) [Fact p.Prime] :
    ∃ x y : RegularWreathProduct (Multiplicative (ZMod p)) (Multiplicative (ZMod p)),
      x ^ p = 1 ∧ y ^ p = 1 ∧ (x * y) ^ p ≠ 1 ∧
        (∀ (j : ℕ) (z : RegularWreathProduct (Multiplicative (ZMod p)) (Multiplicative (ZMod p))),
          z ∈ (⊤ : Subgroup (RegularWreathProduct (Multiplicative (ZMod p))
            (Multiplicative (ZMod p)))).lowerCentralSeries j → 1 ≤ j →
            ⁅x, z⁆ ∈ (⊤ : Subgroup (RegularWreathProduct (Multiplicative (ZMod p))
              (Multiplicative (ZMod p)))).lowerCentralSeries (j + 2)) := by
  have hp : p.Prime := Fact.out
  let e₀ : ZMod p → ZMod p := fun i ↦ if i = 0 then 1 else 0
  let x : RegularWreathProduct (Multiplicative (ZMod p)) (Multiplicative (ZMod p)) :=
    ⟨toBase p e₀, 1⟩
  let y : RegularWreathProduct (Multiplicative (ZMod p)) (Multiplicative (ZMod p)) :=
    RegularWreathProduct.inl (Multiplicative.ofAdd 1)
  have hx_pow_k : ∀ k : ℕ, (x ^ k).left = (toBase p e₀) ^ k ∧ (x ^ k).right = 1 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, RegularWreathProduct.mul_left, RegularWreathProduct.mul_right, ih.1, ih.2]
      simp [pow_succ, x]
  have hx_pow : x ^ p = 1 := by
    refine RegularWreathProduct.ext ?_ (hx_pow_k p).2
    rw [(hx_pow_k p).1, RegularWreathProduct.one_left]
    funext t
    apply Multiplicative.toAdd.injective
    simp [toAdd_pow, nsmul_eq_mul]
  have hy_pow : y ^ p = 1 := by
    dsimp only [y]
    rw [← map_pow]
    have h : (Multiplicative.ofAdd (1 : ZMod p)) ^ p = 1 := by
      apply Multiplicative.toAdd.injective
      simp [toAdd_pow, nsmul_eq_mul]
    rw [h, map_one]
  have hxy_pow_formula : ∀ k : ℕ,
      ((x * y) ^ k).left = toBase p
        (∑ j ∈ Finset.range k, fun i : ZMod p ↦ e₀ (i - (j : ZMod p))) ∧
      ((x * y) ^ k).right = Multiplicative.ofAdd (k : ZMod p) := by
    intro k
    induction k with
    | zero => simp [toBase_zero]
    | succ k ih =>
      rw [pow_succ, RegularWreathProduct.mul_left, RegularWreathProduct.mul_right, ih.1, ih.2]
      have hxy1 : x * y = ⟨toBase p e₀, Multiplicative.ofAdd 1⟩ := by
        refine RegularWreathProduct.ext ?_ (by simp [x, y, RegularWreathProduct.inl])
        funext t
        simp [x, y, RegularWreathProduct.inl]
      rw [hxy1]
      refine ⟨?_, by rw [← ofAdd_add, Nat.cast_succ]⟩
      funext t
      simp only [Pi.mul_apply, toBase, Finset.sum_range_succ, Finset.sum_apply,
        toAdd_mul, toAdd_inv, toAdd_ofAdd, neg_add_eq_sub, ← ofAdd_add]
  have hxy_ne : (x * y) ^ p ≠ 1 := by
    intro h1
    have hL := congrArg (fun w : RegularWreathProduct (Multiplicative (ZMod p))
        (Multiplicative (ZMod p)) ↦ (w.left (Multiplicative.ofAdd 0)).toAdd) h1
    rw [(hxy_pow_formula p).1, toBase, toAdd_ofAdd, toAdd_ofAdd, RegularWreathProduct.one_left,
      Pi.one_apply, toAdd_one, Finset.sum_apply] at hL
    have hsum : (∑ j ∈ Finset.range p, e₀ (0 - (j : ZMod p))) = 1 := by
      have h0 : Finset.range p = insert 0 ((Finset.range p).erase 0) :=
        (Finset.insert_erase (Finset.mem_range.mpr hp.pos)).symm
      have hrest : ∑ j ∈ (Finset.range p).erase 0, e₀ (0 - (j : ZMod p)) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rcases Finset.mem_erase.mp hj with ⟨hj0, hjr⟩
        have hj_lt := Finset.mem_range.mp hjr
        have hne0 : (j : ZMod p) ≠ 0 := fun h0z ↦ hj0 <| by
          have hdvd := (ZMod.natCast_eq_zero_iff j p).mp h0z
          exact Nat.eq_zero_of_dvd_of_lt hdvd hj_lt
        simp [e₀, hne0]
      rw [h0, Finset.sum_insert (Finset.notMem_erase 0 _), hrest, add_zero]
      simp [e₀]
    rw [hsum] at hL
    exact one_ne_zero hL
  refine ⟨x, y, hx_pow, hy_pow, hxy_ne, fun j z hz hj1 ↦ ?_⟩
  have hle1 : (⊤ : Subgroup (RegularWreathProduct (Multiplicative (ZMod p))
      (Multiplicative (ZMod p)))).lowerCentralSeries j ≤ RegularWreathProduct.rightHom.ker := by
    refine ((⊤ : Subgroup (RegularWreathProduct (Multiplicative (ZMod p))
      (Multiplicative (ZMod p)))).lowerCentralSeries_antitone hj1).trans ?_
    rw [Subgroup.top_lowerCentralSeries_one]
    exact Group.Abelianization.commutator_le_ker RegularWreathProduct.rightHom
  have hzR : z.right = 1 := hle1 hz
  have hx_comm : ⁅x, z⁆ = 1 := by
    rw [commutatorElement_eq_one_iff_mul_comm]
    refine RegularWreathProduct.ext ?_ (by simp [x, hzR])
    funext t
    simp [x, hzR, mul_comm]
  rw [hx_comm]
  exact one_mem _

end ZModPrime

end RegularWreathProduct

namespace Group

/-! ### 2. Hall–Petrescu Class-$p$ Power Formula -/

section HallPetrescuPrime

private lemma iteratedCommutator_replicate_mem {K : Type*} [Group K] (y : K) :
    ∀ (k : ℕ) {z : K} (r : ℕ), z ∈ (⊤ : Subgroup K).lowerCentralSeries r →
      iteratedCommutator (List.replicate k y ++ [z]) ∈
        (⊤ : Subgroup K).lowerCentralSeries (r + k)
  | 0, z, r, hz => by simpa using hz
  | k + 1, z, r, hz => by
    have hne : ∃ u us, List.replicate k y ++ [z] = u :: us :=
      match k with
      | 0 => ⟨z, [], rfl⟩
      | _ + 1 => ⟨y, _, rfl⟩
    obtain ⟨u, us, hu⟩ := hne
    rw [List.replicate_succ, List.cons_append, hu, iteratedCommutator_cons_cons, ← hu,
      ← add_assoc, Subgroup.lowerCentralSeries_succ, Subgroup.commutator_comm]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top y)
      (iteratedCommutator_replicate_mem y k r hz)

private lemma iteratedCommutator_replicate_inv_mem {K : Type*} [Group K] (y : K) :
    ∀ (k : ℕ) {z₁ z₂ : K},
      z₁ ∈ (⊤ : Subgroup K).lowerCentralSeries 1 →
      z₂ ∈ (⊤ : Subgroup K).lowerCentralSeries 1 →
      z₁ * z₂ ∈ (⊤ : Subgroup K).lowerCentralSeries 2 →
      iteratedCommutator (List.replicate k y ++ [z₁]) *
          iteratedCommutator (List.replicate k y ++ [z₂]) ∈
        (⊤ : Subgroup K).lowerCentralSeries (k + 2)
  | 0, z₁, z₂, _, _, h12 => by simpa using h12
  | k + 1, z₁, z₂, hz₁, hz₂, h12 => by
    have hnonnil : ∀ z : K, ∃ u us, List.replicate k y ++ [z] = u :: us := fun z ↦
      match k with
      | 0 => ⟨z, [], rfl⟩
      | _ + 1 => ⟨y, _, rfl⟩
    obtain ⟨u₁, us₁, hu₁⟩ := hnonnil z₁
    obtain ⟨u₂, us₂, hu₂⟩ := hnonnil z₂
    have hcons : ∀ z u us, List.replicate k y ++ [z] = u :: us →
        iteratedCommutator (List.replicate (k + 1) y ++ [z]) =
          ⁅y, iteratedCommutator (List.replicate k y ++ [z])⁆ := fun z u us h ↦ by
      rw [List.replicate_succ, List.cons_append, h, iteratedCommutator_cons_cons]
    rw [hcons z₁ u₁ us₁ hu₁, hcons z₂ u₂ us₂ hu₂]
    let a := iteratedCommutator (List.replicate k y ++ [z₁])
    let b := iteratedCommutator (List.replicate k y ++ [z₂])
    have ha_mem : a ∈ (⊤ : Subgroup K).lowerCentralSeries (k + 1) := by
      simpa [a, Nat.add_comm] using iteratedCommutator_replicate_mem y k 1 hz₁
    have hab : a * b ∈ (⊤ : Subgroup K).lowerCentralSeries (k + 2) :=
      iteratedCommutator_replicate_inv_mem y k hz₁ hz₂ h12
    have hsplit_b : b = a⁻¹ * (a * b) := by group
    have hconj_c : a⁻¹ * ⁅y, a * b⁆ * (a⁻¹)⁻¹ ∈ (⊤ : Subgroup K).lowerCentralSeries (k + 3) := by
      refine ((⊤ : Subgroup K).lowerCentralSeries_normal (k + 3)).conj_mem _ ?_ a⁻¹
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_comm]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top y) hab
    have hcomm_a_inv : ⁅y, a⁆ * ⁅y, a⁻¹⁆ ∈ (⊤ : Subgroup K).lowerCentralSeries (k + 3) := by
      have hid : ⁅y, a⁆ * ⁅y, a⁻¹⁆ = ⁅⁅y, a⁆, a⁻¹⁆ := by
        simp only [commutatorElement_def, mul_assoc, inv_inv]
        group
      rw [hid]
      have hya : ⁅y, a⁆ ∈ (⊤ : Subgroup K).lowerCentralSeries (k + 2) := by
        rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_comm]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top y) ha_mem
      have hcomm_le := Subgroup.commutator_lowerCentralSeries_le (⊤ : Subgroup K) (k + 2) (k + 1)
      have hmem := hcomm_le (Subgroup.commutator_mem_commutator hya (inv_mem ha_mem))
      exact ((⊤ : Subgroup K).lowerCentralSeries_antitone (by omega : k + 3 ≤ k + 2 + (k + 1) + 1))
        hmem
    have hprod_eq : ⁅y, a⁆ * ⁅y, b⁆ =
        (⁅y, a⁆ * ⁅y, a⁻¹⁆) * (a⁻¹ * ⁅y, a * b⁆ * (a⁻¹)⁻¹) := by
      conv_lhs => rw [hsplit_b, commutatorElement_mul_right_eq_mul_conj]
      group
    rw [hprod_eq]
    exact mul_mem hcomm_a_inv hconj_c

private lemma list_fin2_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private lemma getElem_replicate_two_one {k : ℕ} (hk : k < ([1, 1] : List (Fin 2)).length) :
    ([1, 1] : List (Fin 2))[k]'hk = 1 :=
  match k, hk with | 0, _ => rfl | 1, _ => rfl

private lemma list_fin2_classify_count_one :
    ∀ {l : List (Fin 2)}, 2 ≤ l.length → l.count 0 = 1 →
      (∃ n : ℕ, l = List.replicate n 1 ++ [0, 1]) ∨
      (∃ n : ℕ, l = List.replicate n 1 ++ [1, 0]) ∨
      (∃ pref : List (Fin 2), l = pref ++ [1, 1])
  | [], h, _ => by simp at h
  | [_], h, _ => by simp at h
  | [a, b], _, hc => by
    rcases list_fin2_eq_zero_or_one a with rfl | rfl <;>
      rcases list_fin2_eq_zero_or_one b with rfl | rfl
    · have : ([0, 0] : List (Fin 2)).count 0 = 2 := by decide
      omega
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inr (Or.inl ⟨0, rfl⟩)
    · have : ([1, 1] : List (Fin 2)).count 0 = 0 := by decide
      omega
  | a :: b :: c :: xs, _, hc => by
    rcases list_fin2_eq_zero_or_one a with rfl | rfl
    · have h00 : ((0 : Fin 2) == 0) = true := rfl
      have htail : (b :: c :: xs).count 0 = 0 := by
        rw [List.count_cons] at hc
        simp only [h00, ↓reduceIte] at hc
        omega
      have hall1 : ∀ z ∈ b :: c :: xs, z = 1 := fun z hz ↦ by
        have hne0 : z ≠ 0 := fun h0 ↦ by
          have hc_pos : 0 < (b :: c :: xs).count 0 := List.count_pos_iff.mpr (h0 ▸ hz)
          omega
        rcases list_fin2_eq_zero_or_one z with rfl | rfl
        · exact absurd rfl hne0
        · rfl
      refine Or.inr (Or.inr ⟨0 :: List.replicate xs.length 1, ?_⟩)
      have hlen : (0 :: b :: c :: xs).length =
          ((0 :: List.replicate xs.length 1) ++ [1, 1] : List (Fin 2)).length := by
        simp
      refine List.ext_getElem hlen fun i hi1 _ ↦ ?_
      cases i with
      | zero => rfl
      | succ j =>
        have hj_len : j < (b :: c :: xs).length := by
          simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi1
          exact hi1
        have hj_rep : j < (List.replicate xs.length (1 : Fin 2) ++ [1, 1]).length := by
          simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
          simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi1
          exact hi1
        have hj_mem : (b :: c :: xs)[j]'hj_len ∈ b :: c :: xs := List.getElem_mem hj_len
        change (b :: c :: xs)[j]'hj_len =
          (List.replicate xs.length (1 : Fin 2) ++ [1, 1])[j]'hj_rep
        rw [hall1 _ hj_mem]
        by_cases hjx : j < xs.length
        · simp [List.getElem_append_left, hjx]
        · have hj2 : j - xs.length < 2 := by simp at hi1; omega
          rw [List.getElem_append_right (by simpa [List.length_replicate] using
            (show xs.length ≤ j by omega))]
          simp only [List.length_replicate]
          exact (getElem_replicate_two_one _).symm
    · have h10 : ((1 : Fin 2) == 0) = false := rfl
      have hc' : (b :: c :: xs).count 0 = 1 := by
        rw [List.count_cons] at hc
        simpa [h10] using hc
      rcases list_fin2_classify_count_one (l := b :: c :: xs) (by simp) hc' with
          ⟨n, hn⟩ | ⟨n, hn⟩ | ⟨pref, hp⟩
      · exact Or.inl ⟨n + 1, by rw [hn]; simp [List.replicate_succ]⟩
      · exact Or.inr (Or.inl ⟨n + 1, by rw [hn]; simp [List.replicate_succ]⟩)
      · exact Or.inr (Or.inr ⟨1 :: pref, by rw [hp]; simp⟩)

private lemma iteratedCommutator_append_pair_eq_one {K : Type*} [Group K] (x y : K)
    {l : List (Fin 2)} {pref : List (Fin 2)} {a : Fin 2} (hl : l = pref ++ [a, a]) :
    iteratedCommutator (l.map ![x, y]) = 1 := by
  subst hl
  rw [List.map_append]
  induction pref with
  | nil =>
    change iteratedCommutator [![x, y] a, ![x, y] a] = 1
    rw [iteratedCommutator_pair, commutatorElement_self]
  | cons b bs ih =>
    have hne : (bs.map ![x, y] ++ ([a, a] : List (Fin 2)).map ![x, y]) ≠ [] := by simp
    cases h : bs.map ![x, y] ++ ([a, a] : List (Fin 2)).map ![x, y] with
    | nil => exact absurd h hne
    | cons u us =>
      change iteratedCommutator
        (![x, y] b :: (bs.map ![x, y] ++ ([a, a] : List (Fin 2)).map ![x, y])) = 1
      rw [h, iteratedCommutator_cons_cons, ← h, ih, commutatorElement_one_right]

private lemma iteratedCommutator_weight_of_fin2 {p : ℕ} {K : Type*} [Group K]
    (hK_lcs : (⊤ : Subgroup K).lowerCentralSeries p = ⊥) {x y : K}
    (hx_step : ∀ j, 1 ≤ j → j ≤ p - 2 → ∀ z ∈ (⊤ : Subgroup K).lowerCentralSeries j,
      ⁅x, z⁆ ∈ (⊤ : Subgroup K).lowerCentralSeries (j + 2)) :
    ∀ l : List (Fin 2), 2 ≤ l.length →
      iteratedCommutator (l.map ![x, y]) = 1 ∨
        iteratedCommutator (l.map ![x, y]) ∈
          (⊤ : Subgroup K).lowerCentralSeries (min (l.length + l.count 0 - 2) p)
  | [], h => by simp at h
  | [_], h => by simp at h
  | [a, b], _ => by
    rcases list_fin2_eq_zero_or_one a with rfl | rfl <;>
      rcases list_fin2_eq_zero_or_one b with rfl | rfl
    · left
      change iteratedCommutator [x, x] = 1
      rw [iteratedCommutator_pair, commutatorElement_self]
    · right
      have hlen : ([0, 1] : List (Fin 2)).length + ([0, 1] : List (Fin 2)).count 0 - 2 = 1 := rfl
      rw [hlen]
      by_cases hp0 : p = 0
      · subst hp0; simp [lowerCentralSeries_zero]
      · by_cases hp1 : p = 1
        · subst hp1
          simp only [Nat.reduceLeDiff, inf_of_le_right, Subgroup.top_lowerCentralSeries_one,
            List.map_cons, List.map_nil, Matrix.cons_val_zero, Matrix.cons_val_one,
            iteratedCommutator_pair]
          exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
        · rw [min_eq_left (by omega)]
          simp only [List.map_cons, List.map_nil, Matrix.cons_val_zero, Matrix.cons_val_one,
            iteratedCommutator_pair, Subgroup.top_lowerCentralSeries_one]
          exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
    · right
      have hlen : ([1, 0] : List (Fin 2)).length + ([1, 0] : List (Fin 2)).count 0 - 2 = 1 := rfl
      rw [hlen]
      by_cases hp0 : p = 0
      · subst hp0; simp [lowerCentralSeries_zero]
      · by_cases hp1 : p = 1
        · subst hp1
          simp only [Nat.reduceLeDiff, inf_of_le_right, Subgroup.top_lowerCentralSeries_one,
            List.map_cons, List.map_nil, Matrix.cons_val_zero, Matrix.cons_val_one,
            iteratedCommutator_pair]
          exact Subgroup.commutator_mem_commutator (Subgroup.mem_top y) (Subgroup.mem_top x)
        · rw [min_eq_left (by omega)]
          simp only [List.map_cons, List.map_nil, Matrix.cons_val_zero, Matrix.cons_val_one,
            iteratedCommutator_pair, Subgroup.top_lowerCentralSeries_one]
          exact Subgroup.commutator_mem_commutator (Subgroup.mem_top y) (Subgroup.mem_top x)
    · left
      change iteratedCommutator [y, y] = 1
      rw [iteratedCommutator_pair, commutatorElement_self]
  | a :: b :: c :: xs, _ => by
    have htail_len : 2 ≤ (b :: c :: xs).length := by simp
    rcases iteratedCommutator_weight_of_fin2 hK_lcs hx_step (b :: c :: xs) htail_len with
        h1 | hz
    · left
      have hmap : ((a :: b :: c :: xs).map ![x, y]) =
          ![x, y] a :: ![x, y] b :: (c :: xs).map ![x, y] := rfl
      rw [hmap, iteratedCommutator_cons_cons]
      have hmap_tail : (b :: c :: xs).map ![x, y] = ![x, y] b :: (c :: xs).map ![x, y] := rfl
      rw [← hmap_tail, h1, commutatorElement_one_right]
    · by_cases hzero : (b :: c :: xs).count 0 = 0
      · left
        have htail_1 : ∀ u ∈ b :: c :: xs, u = 1 := fun u hu ↦ by
          have hne0 : u ≠ 0 := fun h0 ↦ by
            have := List.count_pos_iff.mpr (h0 ▸ hu); omega
          rcases list_fin2_eq_zero_or_one u with rfl | rfl
          · exact absurd rfl hne0
          · rfl
        have hrep : a :: b :: c :: xs = (a :: List.replicate xs.length 1) ++ [1, 1] := by
          refine List.ext_getElem (by simp) fun i hi1 _ ↦ ?_
          cases i with
          | zero => rfl
          | succ j =>
            have hj_len : j < (b :: c :: xs).length := by
              simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi1
              exact hi1
            have hj_rep : j < (List.replicate xs.length (1 : Fin 2) ++ [1, 1]).length := by
              simp only [List.length_append, List.length_replicate, List.length_cons,
                List.length_nil]
              simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi1
              exact hi1
            have hj_mem : (b :: c :: xs)[j]'hj_len ∈ b :: c :: xs := List.getElem_mem hj_len
            change (b :: c :: xs)[j]'hj_len =
              (List.replicate xs.length (1 : Fin 2) ++ [1, 1])[j]'hj_rep
            rw [htail_1 _ hj_mem]
            by_cases hjx : j < xs.length
            · simp [List.getElem_append_left, hjx]
            · have hj2 : j - xs.length < 2 := by simp at hi1; omega
              rw [List.getElem_append_right (by simpa [List.length_replicate] using
                (show xs.length ≤ j by omega))]
              simp only [List.length_replicate]
              exact (getElem_replicate_two_one _).symm
        exact iteratedCommutator_append_pair_eq_one x y hrep
      · have hcount_pos : 1 ≤ (b :: c :: xs).count 0 := by omega
        let w := (b :: c :: xs).length + (b :: c :: xs).count 0 - 2
        have hw1 : 1 ≤ w := by dsimp only [w]; omega
        have hmap_cons : ((a :: b :: c :: xs).map ![x, y]) =
            ![x, y] a :: ![x, y] b :: (c :: xs).map ![x, y] := rfl
        have hmap_tail : (b :: c :: xs).map ![x, y] = ![x, y] b :: (c :: xs).map ![x, y] := rfl
        by_cases hmp : p ≤ w
        · left
          rw [min_eq_right hmp, hK_lcs, Subgroup.mem_bot] at hz
          rw [hmap_cons, iteratedCommutator_cons_cons, ← hmap_tail, hz, commutatorElement_one_right]
        · have hwp : w < p := by omega
          rw [min_eq_left hwp.le] at hz
          right
          rw [hmap_cons, iteratedCommutator_cons_cons, ← hmap_tail]
          rcases list_fin2_eq_zero_or_one a with rfl | rfl
          · have h00 : ((0 : Fin 2) == 0) = true := rfl
            have hidx : (0 :: b :: c :: xs).length + (0 :: b :: c :: xs).count 0 - 2 = w + 2 := by
              simp only [List.length_cons, List.count_cons, h00, ↓reduceIte, w]
              omega
            rw [hidx, Matrix.cons_val_zero]
            by_cases hwp2 : w ≤ p - 2
            · rw [min_eq_left (by omega)]
              exact hx_step w hw1 hwp2 _ hz
            · have hw_eq : w = p - 1 := by omega
              have hmin : min (w + 2) p = p := by omega
              rw [hw_eq] at hz
              rw [hmin, show p = p - 1 + 1 by omega, Subgroup.lowerCentralSeries_succ,
                Subgroup.commutator_comm]
              exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x) hz
          · have h10 : ((1 : Fin 2) == 0) = false := rfl
            have hidx : (1 :: b :: c :: xs).length + (1 :: b :: c :: xs).count 0 - 2 = w + 1 := by
              simp only [List.length_cons, List.count_cons, h10, Bool.false_eq_true, ↓reduceIte,
                add_zero, w]
              omega
            rw [hidx, Matrix.cons_val_one, Matrix.cons_val_zero, min_eq_left (by omega),
              Subgroup.lowerCentralSeries_succ, Subgroup.commutator_comm]
            exact Subgroup.commutator_mem_commutator (Subgroup.mem_top y) hz

private lemma iteratedCommutator_append_two_eq {K : Type*} [Group K] (a b : K) :
    ∀ as : List K,
      iteratedCommutator (as ++ [a, b]) = iteratedCommutator (as ++ [⁅a, b⁆])
  | [] => by simp
  | c :: cs => by
    have h1 : cs ++ [a, b] ≠ [] := by simp
    have h2 : cs ++ [⁅a, b⁆] ≠ [] := by simp
    cases hc1 : cs ++ [a, b] with
    | nil => exact absurd hc1 h1
    | cons u1 us1 =>
      cases hc2 : cs ++ [⁅a, b⁆] with
      | nil => exact absurd hc2 h2
      | cons u2 us2 =>
        rw [List.cons_append, List.cons_append, hc1, hc2, iteratedCommutator_cons_cons,
          iteratedCommutator_cons_cons, ← hc1, ← hc2, iteratedCommutator_append_two_eq a b cs]

private lemma freeHallPetrescu_eval.{v} {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (c : ℕ → FreeGroup (Fin 2))
    (hc_mem : ∀ k, 2 ≤ k → k ≤ p →
      c k ∈ (Subgroup.closure
        ({FreeGroup.of 0, FreeGroup.of 1} : Set (FreeGroup (Fin 2)))).lowerCentralSeries (k - 1))
    (hhp : (FreeGroup.of (0 : Fin 2)) ^ p * (FreeGroup.of 1) ^ p =
      (FreeGroup.of 0 * FreeGroup.of 1) ^ p *
        ((List.range' 2 (p - 1)).map fun k ↦ c k ^ p.choose k).prod)
    (L : List (List (Fin 2) × Bool)) (hL_len : ∀ e ∈ L, e.1.length = p)
    (hq_cp : QuotientGroup.mk' ((⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries p) (c p) =
      (L.map fun e ↦
        if e.2 then QuotientGroup.mk' ((⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries p)
          (iteratedCommutator (e.1.map ![FreeGroup.of 0, FreeGroup.of 1]))
        else (QuotientGroup.mk' ((⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries p)
          (iteratedCommutator (e.1.map ![FreeGroup.of 0, FreeGroup.of 1])))⁻¹).prod) :
    ∀ {K : Type v} [Group K],
      (⊤ : Subgroup K).lowerCentralSeries p = ⊥ →
      ((⊤ : Subgroup K).lowerCentralSeries 1).agemo p 1 = ⊥ →
      ∀ {x y : K},
        (∀ j, 1 ≤ j → j ≤ p - 2 → ∀ z ∈ (⊤ : Subgroup K).lowerCentralSeries j,
          ⁅x, z⁆ ∈ (⊤ : Subgroup K).lowerCentralSeries (j + 2)) →
        x ^ p * y ^ p = (x * y) ^ p *
          (iteratedCommutator (List.replicate (p - 2) y ++ [x, y])) ^
            ((L.map fun (l, pos) ↦
              if l = List.replicate (p - 2) 1 ++ [0, 1] then if pos then (1 : ℤ) else -1
              else if l = List.replicate (p - 2) 1 ++ [1, 0] then if pos then (-1 : ℤ) else 1
              else (0 : ℤ)).sum) := by
  have hp_prime : p.Prime := Fact.out
  let F := FreeGroup (Fin 2)
  let X : F := FreeGroup.of 0
  let Y : F := FreeGroup.of 1
  let N₀ : Subgroup F := (⊤ : Subgroup F).lowerCentralSeries p
  let q₀ : F →* F ⧸ N₀ := QuotientGroup.mk' N₀
  have hXY_top : Subgroup.closure ({X, Y} : Set F) = ⊤ := by
    refine eq_top_iff.mpr ?_
    rw [← FreeGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Subgroup.subset_closure (by simp [X])
    · exact Subgroup.subset_closure (by simp [Y])
  intro K _ hK_lcs hK_ag x y hx_step
  let ψ : F →* K := FreeGroup.lift ![x, y]
  have hψX : ψ X = x := FreeGroup.lift_apply_of
  have hψY : ψ Y = y := FreeGroup.lift_apply_of
  have hN0_ker : N₀ ≤ ψ.ker := by
    intro w hw
    rw [MonoidHom.mem_ker, ← Subgroup.mem_bot, ← hK_lcs]
    have hm := Subgroup.mem_map_of_mem ψ hw
    rw [Subgroup.map_lowerCentralSeries] at hm
    exact Subgroup.lowerCentralSeries_mono p le_top hm
  let φ : (F ⧸ N₀) →* K := QuotientGroup.lift N₀ ψ hN0_ker
  have hφq : ∀ w : F, φ (q₀ w) = ψ w := fun _ ↦ rfl
  have hmap_pair : ∀ l : List (Fin 2), l.map (ψ ∘ ![X, Y]) = l.map ![x, y] := fun l ↦ by
    rw [List.map_congr_left]
    intro i _
    fin_cases i <;> simp [hψX, hψY]
  have hcp_eval : ψ (c p) =
      (L.map fun e ↦ if e.2 then iteratedCommutator (e.1.map ![x, y])
        else (iteratedCommutator (e.1.map ![x, y]))⁻¹).prod := by
    rw [← hφq (c p), hq_cp, map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun e _ ↦ ?_
    dsimp only [Function.comp_apply]
    cases e.2
    · simp only [Bool.false_eq_true, ↓reduceIte, map_inv]
      rw [hφq, MonoidHom.map_iteratedCommutator, List.map_map, hmap_pair]
    · simp only [↓reduceIte]
      rw [hφq, MonoidHom.map_iteratedCommutator, List.map_map, hmap_pair]
  let uK := iteratedCommutator (List.replicate (p - 2) y ++ [x, y])
  have huK_l1 : iteratedCommutator
      ((List.replicate (p - 2) 1 ++ [0, 1] : List (Fin 2)).map ![x, y]) = uK := by
    simp [uK, List.map_replicate]
  have huK_l2 : iteratedCommutator
      ((List.replicate (p - 2) 1 ++ [1, 0] : List (Fin 2)).map ![x, y]) = uK⁻¹ := by
    have hz1 : ⁅x, y⁆ ∈ (⊤ : Subgroup K).lowerCentralSeries 1 := by
      rw [Subgroup.top_lowerCentralSeries_one]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
    have hz2 : ⁅y, x⁆ ∈ (⊤ : Subgroup K).lowerCentralSeries 1 := by
      rw [Subgroup.top_lowerCentralSeries_one]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top y) (Subgroup.mem_top x)
    have h12 : ⁅x, y⁆ * ⁅y, x⁆ ∈ (⊤ : Subgroup K).lowerCentralSeries 2 := by
      rw [← commutatorElement_inv x y, mul_inv_cancel]
      exact one_mem _
    have hmem := iteratedCommutator_replicate_inv_mem y (p - 2) hz1 hz2 h12
    rw [show p - 2 + 2 = p by omega, hK_lcs, Subgroup.mem_bot] at hmem
    have heq_inv := eq_inv_of_mul_eq_one_right hmem
    have hmap1 : iteratedCommutator (List.replicate (p - 2) y ++ [⁅x, y⁆]) = uK := by
      rw [← iteratedCommutator_append_two_eq x y (List.replicate (p - 2) y)]
    have hmap2 : iteratedCommutator
        ((List.replicate (p - 2) 1 ++ [1, 0] : List (Fin 2)).map ![x, y]) =
        iteratedCommutator (List.replicate (p - 2) y ++ [⁅y, x⁆]) := by
      rw [List.map_append, List.map_replicate]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, List.map_cons, List.map_nil]
      exact iteratedCommutator_append_two_eq y x (List.replicate (p - 2) y)
    rw [hmap2, heq_inv, hmap1]
  have hterm_other : ∀ l : List (Fin 2), l.length = p →
      l ≠ List.replicate (p - 2) 1 ++ [0, 1] →
      l ≠ List.replicate (p - 2) 1 ++ [1, 0] →
      iteratedCommutator (l.map ![x, y]) = 1 := by
    intro l hl hne1 hne2
    by_cases hc0 : l.count 0 = 0
    · have hall1 : ∀ a ∈ l, a = 1 := fun a ha ↦ by
        have hne0 : a ≠ 0 := fun h0 ↦ by have := List.count_pos_iff.mpr (h0 ▸ ha); omega
        rcases list_fin2_eq_zero_or_one a with rfl | rfl
        · exact absurd rfl hne0
        · rfl
      have hl_rep : l = List.replicate (p - 2) 1 ++ [1, 1] := by
        have hlen : l.length = (List.replicate (p - 2) 1 ++ [1, 1] : List (Fin 2)).length := by
          simp [hl]; omega
        refine List.ext_getElem hlen fun i hi1 _ ↦ ?_
        have hi_mem : l[i] ∈ l := List.getElem_mem hi1
        rw [hall1 _ hi_mem]
        by_cases hip : i < p - 2
        · simp [List.getElem_append_left, hip]
        · have hi_ge : i - (p - 2) < 2 := by omega
          rw [List.getElem_append_right (by simpa using (show p - 2 ≤ i by omega))]
          simp only [List.length_replicate]
          exact (getElem_replicate_two_one _).symm
      exact iteratedCommutator_append_pair_eq_one x y (l := l) (pref := List.replicate (p - 2) 1)
        (a := 1) hl_rep
    · by_cases hc1 : l.count 0 = 1
      · rcases list_fin2_classify_count_one (by omega : 2 ≤ l.length) hc1 with
            ⟨n, hn⟩ | ⟨n, hn⟩ | ⟨pref, hp_eq⟩
        · have hn_eq : n = p - 2 := by
            have := congrArg List.length hn; simp only [hl, List.length_append,
              List.length_replicate, List.length_cons, List.length_nil] at this; omega
          exact absurd (hn_eq ▸ hn) hne1
        · have hn_eq : n = p - 2 := by
            have := congrArg List.length hn; simp only [hl, List.length_append,
              List.length_replicate, List.length_cons, List.length_nil] at this; omega
          exact absurd (hn_eq ▸ hn) hne2
        · exact iteratedCommutator_append_pair_eq_one x y hp_eq
      · have hc2 : 2 ≤ l.count 0 := by omega
        rcases iteratedCommutator_weight_of_fin2 hK_lcs hx_step l (by omega) with h1 | hmem
        · exact h1
        · have hmin : min (l.length + l.count 0 - 2) p = p := min_eq_right (by omega)
          rw [hmin, hK_lcs, Subgroup.mem_bot] at hmem
          exact hmem
  let coeff : List (Fin 2) × Bool → ℤ := fun (l, pos) ↦
    if l = List.replicate (p - 2) 1 ++ [0, 1] then if pos then 1 else -1
    else if l = List.replicate (p - 2) 1 ++ [1, 0] then if pos then -1 else 1
    else 0
  have hprod_eq : (L.map fun e ↦ if e.2 then iteratedCommutator (e.1.map ![x, y])
      else (iteratedCommutator (e.1.map ![x, y]))⁻¹).prod = uK ^ (L.map coeff).sum := by
    clear hq_cp hcp_eval
    induction L with
    | nil => simp
    | cons e es ih =>
      have he_len := hL_len e (List.mem_cons_self ..)
      have hes_len : ∀ e' ∈ es, e'.1.length = p := fun e' he' ↦
        hL_len e' (List.mem_cons_of_mem _ he')
      rw [List.map_cons, List.prod_cons, ih hes_len, List.map_cons, List.sum_cons, zpow_add]
      congr 1
      rcases e with ⟨l, pos⟩
      dsimp only
      by_cases hl1 : l = List.replicate (p - 2) 1 ++ [0, 1]
      · rw [hl1, huK_l1]
        cases pos <;> simp [coeff]
      · by_cases hl2 : l = List.replicate (p - 2) 1 ++ [1, 0]
        · have hne12 : (List.replicate (p - 2) (1 : Fin 2) ++ [1, 0]) ≠
              List.replicate (p - 2) 1 ++ [0, 1] := fun h ↦ by
            have := List.append_cancel_left h
            simp at this
          rw [hl2, huK_l2]
          cases pos <;> simp [coeff, hne12]
        · have h1 := hterm_other l he_len hl1 hl2
          cases pos <;> simp [coeff, hl1, hl2, h1]
  have hhp_K := congrArg ψ hhp
  rw [map_mul, map_pow, map_pow, map_mul, map_pow, map_mul, hψX, hψY, map_list_prod,
    List.map_map] at hhp_K
  have hrange : List.range' 2 (p - 1) = List.range' 2 (p - 2) ++ [p] := by
    rw [show p - 1 = (p - 2) + 1 by omega, List.range'_concat]
    congr 2; omega
  have hkill_mid : ((List.range' 2 (p - 2)).map (ψ ∘ fun k ↦ c k ^ p.choose k)).prod = 1 := by
    refine List.prod_eq_one fun g hg ↦ ?_
    rw [List.mem_map] at hg
    obtain ⟨k, hk, rfl⟩ := hg
    obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hk
    have hk2 : 2 ≤ 2 + 1 * i := by omega
    have hkp : 2 + 1 * i < p := by omega
    have hck_1 : c (2 + 1 * i) ∈ (⊤ : Subgroup F).lowerCentralSeries 1 := by
      have hmem := hc_mem (2 + 1 * i) hk2 hkp.le
      rw [hXY_top] at hmem
      exact (⊤ : Subgroup F).lowerCentralSeries_antitone (by omega : 1 ≤ (2 + 1 * i) - 1) hmem
    have hψ_1 : ψ (c (2 + 1 * i)) ∈ (⊤ : Subgroup K).lowerCentralSeries 1 := by
      have hm := Subgroup.mem_map_of_mem ψ hck_1
      rw [Subgroup.map_lowerCentralSeries] at hm
      exact Subgroup.lowerCentralSeries_mono 1 le_top hm
    have hpow_1 : (ψ (c (2 + 1 * i))) ^ p = 1 := by
      have hmem_ag : (ψ (c (2 + 1 * i))) ^ (p ^ 1) ∈
          ((⊤ : Subgroup K).lowerCentralSeries 1).agemo p 1 :=
        Subgroup.pow_mem_agemo hψ_1
      rw [hK_ag, Subgroup.mem_bot, pow_one] at hmem_ag
      exact hmem_ag
    obtain ⟨q, hq⟩ := hp_prime.dvd_choose_self (by omega : 2 + 1 * i ≠ 0) hkp
    dsimp only [Function.comp_apply]
    rw [map_pow, hq, pow_mul, hpow_1, one_pow]
  rw [hrange, List.map_append, List.prod_append, hkill_mid, one_mul, List.map_singleton,
    List.prod_singleton, Function.comp_apply, Nat.choose_self, pow_one, hcp_eval, hprod_eq] at hhp_K
  exact hhp_K

/-- **Free-group Hall–Petrescu class-$p$ power formula**: for any odd prime $p > 2$, there exists a
universal integer $N$ with $p \nmid N$ such that in every group $H$ with $\gamma_p(H) = \bot$ and
$\mho_1(\gamma_1(H)) = \bot$, and for all $x, y \in H$ satisfying
$[x, \gamma_j(H)] \le \gamma_{j+2}(H)$ for $1 \le j \le p - 2$,
$$x^p y^p = (x y)^p \cdot \mathrm{iteratedCommutator}([y, \dots, y, x, y])^N.$$ -/
theorem hallPetrescu_pow_prime_of_nilpotencyClass_le.{u} {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    ∃ N : ℤ, ¬ (p : ℤ) ∣ N ∧
      ∀ {H : Type u} [Group H],
        (⊤ : Subgroup H).lowerCentralSeries p = ⊥ →
        ((⊤ : Subgroup H).lowerCentralSeries 1).agemo p 1 = ⊥ →
        ∀ {x y : H},
          (∀ j, 1 ≤ j → j ≤ p - 2 → ∀ z ∈ (⊤ : Subgroup H).lowerCentralSeries j,
            ⁅x, z⁆ ∈ (⊤ : Subgroup H).lowerCentralSeries (j + 2)) →
          x ^ p * y ^ p = (x * y) ^ p *
            (iteratedCommutator (List.replicate (p - 2) y ++ [x, y])) ^ N := by
  let F := FreeGroup (Fin 2)
  let X : F := FreeGroup.of 0
  let Y : F := FreeGroup.of 1
  obtain ⟨c, hc_mem, hhp⟩ := exists_hallPetrescu X Y p
  have hXY_top : Subgroup.closure ({X, Y} : Set F) = ⊤ := by
    refine eq_top_iff.mpr ?_
    rw [← FreeGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Subgroup.subset_closure (by simp [X])
    · exact Subgroup.subset_closure (by simp [Y])
  have hcp_lcs : c p ∈ (⊤ : Subgroup F).lowerCentralSeries (p - 1) := by
    simpa [hXY_top] using hc_mem p (by omega) le_rfl
  let N₀ : Subgroup F := (⊤ : Subgroup F).lowerCentralSeries p
  let Q := F ⧸ N₀
  let q₀ : F →* Q := QuotientGroup.mk' N₀
  have hq0_surj : Function.Surjective q₀ := QuotientGroup.mk'_surjective N₀
  have hQ_lcs : (⊤ : Subgroup Q).lowerCentralSeries p = ⊥ := by
    rw [← Subgroup.map_top_of_surjective q₀ hq0_surj, ← Subgroup.map_lowerCentralSeries,
      Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  have hQ_cent : (⊤ : Subgroup Q).lowerCentralSeries (p - 1) ≤ Subgroup.center Q := fun z hz ↦
    Subgroup.mem_center_iff.mpr fun w ↦ (commutatorElement_eq_one_iff_mul_comm.mp <| by
      have hmem : ⁅z, w⁆ ∈ (⊤ : Subgroup Q).lowerCentralSeries (p - 1 + 1) := by
        rw [Subgroup.lowerCentralSeries_succ]
        exact Subgroup.commutator_mem_commutator hz (Subgroup.mem_top w)
      rw [show p - 1 + 1 = p by omega, hQ_lcs, Subgroup.mem_bot] at hmem
      exact hmem).symm
  let S : Set Q := { g : Q | ∃ l : List (Fin 2), l.length = p ∧
    g = q₀ (iteratedCommutator (l.map ![X, Y])) }
  let M : Subgroup Q := Subgroup.closure S
  have hM_cent : M ≤ Subgroup.center Q := by
    rw [Subgroup.closure_le]
    rintro _ ⟨l, hl, h⟩
    refine hQ_cent ?_
    subst h
    rw [← Subgroup.map_top_of_surjective q₀ hq0_surj, ← Subgroup.map_lowerCentralSeries]
    exact Subgroup.mem_map_of_mem q₀ <| by
      have hm := iteratedCommutator_mem_lowerCentralSeries (l := l.map ![X, Y])
        (by rw [List.length_map, hl]; omega)
      rw [List.length_map, hl] at hm
      exact hm
  have hM_norm : M.Normal := Subgroup.normal_of_le_center hM_cent
  have hcp_M : q₀ (c p) ∈ M := by
    have hnorm := Subgroup.lowerCentralSeries_eq_normalClosure_iteratedCommutator hXY_top (p - 1)
    rw [hnorm] at hcp_lcs
    have hsub : { g : F | ∃ l : List F, l.length = p - 1 + 1 ∧ (∀ a ∈ l, a ∈ ({X, Y} : Set F)) ∧
        g = iteratedCommutator l } ⊆ M.comap q₀ := by
      rintro _ ⟨l, hl, hlXY, rfl⟩
      have hex : ∀ ls : List F, (∀ a ∈ ls, a ∈ ({X, Y} : Set F)) →
          ∃ ks : List (Fin 2), ls = ks.map ![X, Y] := fun ls ↦ by
        induction ls with
        | nil => exact fun _ ↦ ⟨[], rfl⟩
        | cons a as ihas =>
          intro hmem
          obtain ⟨ks, hks⟩ := ihas fun u hu ↦ hmem u (List.mem_cons_of_mem _ hu)
          rcases hmem a (List.mem_cons_self ..) with rfl | rfl
          · exact ⟨0 :: ks, by simp [hks]⟩
          · exact ⟨1 :: ks, by simp [hks]⟩
      obtain ⟨ks, rfl⟩ := hex l hlXY
      rw [List.length_map] at hl
      exact Subgroup.subset_closure ⟨ks, by omega, rfl⟩
    exact Subgroup.normalClosure_le_normal hsub hcp_lcs
  have hex_list : ∀ g ∈ M, ∃ L : List (List (Fin 2) × Bool),
      (∀ e ∈ L, e.1.length = p) ∧
      g = (L.map fun e ↦ if e.2 then q₀ (iteratedCommutator (e.1.map ![X, Y]))
        else (q₀ (iteratedCommutator (e.1.map ![X, Y])))⁻¹).prod := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem u hu =>
      obtain ⟨l, hl, rfl⟩ := hu
      exact ⟨[(l, true)], fun e he ↦ by rcases List.mem_singleton.mp he with rfl; exact hl,
        by simp⟩
    | one => exact ⟨[], fun _ h ↦ by simp at h, by simp⟩
    | mul a b _ _ iha ihb =>
      obtain ⟨La, hLa, ha⟩ := iha
      obtain ⟨Lb, hLb, hb⟩ := ihb
      refine ⟨La ++ Lb, fun e he ↦ ?_, by rw [List.map_append, List.prod_append, ha, hb]⟩
      rcases List.mem_append.mp he with h | h
      · exact hLa e h
      · exact hLb e h
    | inv a _ iha =>
      obtain ⟨La, hLa, ha⟩ := iha
      refine ⟨(La.map fun e ↦ (e.1, !e.2)).reverse, fun e he ↦ ?_, ?_⟩
      · rw [List.mem_reverse, List.mem_map] at he
        obtain ⟨e', he', rfl⟩ := he
        exact hLa e' he'
      · rw [ha]
        clear ha hLa
        induction La with
        | nil => simp
        | cons e es ih =>
          rw [List.map_cons, List.prod_cons, mul_inv_rev, List.map_cons, List.reverse_cons,
            List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, ← ih]
          cases e.2 <;> simp
  obtain ⟨L, hL_len, hq_cp⟩ := hex_list _ hcp_M
  let N : ℤ := (L.map fun (l, pos) ↦
    if l = List.replicate (p - 2) 1 ++ [0, 1] then if pos then (1 : ℤ) else -1
    else if l = List.replicate (p - 2) 1 ++ [1, 0] then if pos then (-1 : ℤ) else 1
    else (0 : ℤ)).sum
  refine ⟨N, ?_, fun {H} _ hH_lcs hH_ag {x y} hx_step ↦
    freeHallPetrescu_eval.{u} hp c hc_mem hhp L hL_len hq_cp hH_lcs hH_ag hx_step⟩
  intro hdvd
  obtain ⟨q, hq⟩ := hdvd
  let W := RegularWreathProduct (Multiplicative (ZMod p)) (Multiplicative (ZMod p))
  obtain ⟨x₀, y₀, hx₀, hy₀, hxy₀, hx₀_step⟩ := RegularWreathProduct.exists_zmod_pow_ne_one p
  have heval0 := freeHallPetrescu_eval.{0} hp c hc_mem hhp L hL_len hq_cp
    (RegularWreathProduct.zmod_lowerCentralSeries_prime_eq_bot p)
    (RegularWreathProduct.zmod_agemo_lowerCentralSeries_one_eq_bot p)
    (x := x₀) (y := y₀) (fun j hj1 _ z hz ↦ hx₀_step j z hz hj1)
  let u₀ := iteratedCommutator (List.replicate (p - 2) y₀ ++ [x₀, y₀])
  have hu₀_mem : u₀ ∈ (⊤ : Subgroup W).lowerCentralSeries 1 := by
    have hlen : (List.replicate (p - 2) y₀ ++ [x₀, y₀]).length = p := by simp; omega
    have hm :=
      iteratedCommutator_mem_lowerCentralSeries (l := List.replicate (p - 2) y₀ ++ [x₀, y₀])
        (by omega)
    exact ((⊤ : Subgroup W).lowerCentralSeries_antitone (by omega : 1 ≤ p - 1))
      (by simpa [u₀, hlen] using hm)
  have hu₀_pow : u₀ ^ p = 1 := by
    have hmem : u₀ ^ (p ^ 1) ∈ ((⊤ : Subgroup W).lowerCentralSeries 1).agemo p 1 :=
      Subgroup.pow_mem_agemo hu₀_mem
    rw [RegularWreathProduct.zmod_agemo_lowerCentralSeries_one_eq_bot p, Subgroup.mem_bot,
      pow_one] at hmem
    exact hmem
  have hu₀_N : u₀ ^ N = 1 := by
    rw [hq, zpow_mul, zpow_natCast, hu₀_pow, one_zpow]
  change x₀ ^ p * y₀ ^ p = (x₀ * y₀) ^ p * u₀ ^ N at heval0
  rw [hx₀, hy₀, mul_one, hu₀_N, mul_one] at heval0
  exact hxy₀ heval0.symm

end HallPetrescuPrime

end Group

end
