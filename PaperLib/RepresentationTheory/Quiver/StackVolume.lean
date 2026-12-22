module

public import PaperLib.RingTheory.PowerSeries.MvPlethystic
public import Mathlib.Data.Finsupp.Fintype
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RepresentationTheory.Quiver.EulerForm

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.PowerSeries.ProdOneSubXPow

/-!
# Nilpotent Quiver Stack Volumes and Kac Laurent Series

This module defines inverse $q$-Pochhammer products, nilpotent quiver representation and moduli
stack volumes, the Euler-twisted inverse identity, and the nilpotent Kac Laurent series and its
constant term at $q = 0$.

## Main declarations

- `Quiver.invQPochhammer`, `Quiver.vecInvQPochhammer`: inverse $q$-Pochhammer products
  $1 / (q)_m$ and $\prod_{i \in Q_0} 1 / (q)_{d_i}$ in `LaurentSeries ℚ`.
- `Quiver.orderedDimDecomps`, `Quiver.pairEulerSum`, `Quiver.nilpotentRepStackVol`: ordered
  decompositions of a dimension vector into nonzero parts and the nilpotent representation stack
  volume $\mathrm{vol}(\underline{C}_d)$, together with the Euler-twisted inverse identity
  `Quiver.sum_nilpotentRepStackVol_mul_vecInvQPochhammer`.
- `Quiver.partitionShift`, `Quiver.dimPartitions`, `Quiver.nilpotentModuliStackVol`: partition
  shift $o(\underline{\mathbf{d}})$ and nilpotent moduli stack volume
  $\mathrm{vol}(\underline{C}_d^{\mathrm{nil}})$.
- `Quiver.nilpotentKacLaurent`, `Quiver.nilpotentKacZeroVal`: nilpotent Kac Laurent series and
  their constant terms at $q = 0$.

## Source correspondence

- T. Bozec, *Quivers with loops and generalized Kac--Moody algebras*, Selecta Math. **22**
  (2016), no. 4, 1993--2026.
- T. Bozec, O. Schiffmann, and E. Vasserot, *On the number of points of nilpotent quiver
  varieties over finite fields*, Ann. Sci. Éc. Norm. Supér. **53** (2020), no. 6, 1501--1544.
- L. Gösmann and M. Reineke, *Motives of nullcones of quiver representations*, SIGMA **22**
  (2026), 020.

## References

* Lydia Gösmann, *A nilpotent version of the first Kac conjecture*, arXiv:2610.37207 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators

namespace Quiver

open HahnSeries

section QPochhammer

private noncomputable def invQPochhammerPS (m : ℕ) : PowerSeries ℚ :=
  ∏ r ∈ Finset.Icc 1 m, PowerSeries.mk (fun k ↦ if r ∣ k then (1 : ℚ) else 0)

/-- The inverse $q$-Pochhammer product
$\frac{1}{(q)_m} = \prod_{r=1}^m \sum_{k \ge 0} q^{k r}$ in `LaurentSeries ℚ`. -/
noncomputable def invQPochhammer (m : ℕ) : LaurentSeries ℚ :=
  HahnSeries.ofPowerSeries ℤ ℚ
    (∏ r ∈ Finset.Icc 1 m, PowerSeries.mk (fun k ↦ if r ∣ k then (1 : ℚ) else 0))

/-- Defining equation for `Quiver.invQPochhammer`. -/
theorem invQPochhammer_def (m : ℕ) :
    invQPochhammer m = HahnSeries.ofPowerSeries ℤ ℚ
      (∏ r ∈ Finset.Icc 1 m, PowerSeries.mk (fun k ↦ if r ∣ k then (1 : ℚ) else 0)) := rfl

private lemma invQPochhammer_eq_ofPowerSeries (m : ℕ) :
    invQPochhammer m = HahnSeries.ofPowerSeries ℤ ℚ (invQPochhammerPS m) := rfl

/-- The inverse $q$-Pochhammer product at `m = 0` is `1`. -/
@[simp]
theorem invQPochhammer_zero : invQPochhammer 0 = 1 := by
  simp [invQPochhammer_def]

/-- Negative-degree coefficients of `invQPochhammer m` vanish. -/
theorem coeff_invQPochhammer_neg (m : ℕ) {n : ℤ} (hn : n < 0) :
    (invQPochhammer m).coeff n = 0 := by
  rw [invQPochhammer_def, PowerSeries.coeff_coe, ite_eq_left hn]

/-- The constant term of `invQPochhammer m` is `1`. -/
@[simp]
theorem coeff_invQPochhammer_zero (m : ℕ) : (invQPochhammer m).coeff 0 = 1 := by
  rw [invQPochhammer_def, PowerSeries.coeff_coe, ite_eq_right (by omega), Int.natAbs_zero,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_prod]
  exact Finset.prod_eq_one fun r _ ↦ by simp

/-- Recurrence identity `invQPochhammer (m + 1) * (1 - q ^ (m + 1)) = invQPochhammer m`. -/
theorem invQPochhammer_mul_one_sub (m : ℕ) :
    invQPochhammer (m + 1) * (1 - HahnSeries.single ((m : ℤ) + 1) 1) =
      invQPochhammer m := by
  have hsingle : (1 - HahnSeries.single ((m : ℤ) + 1) (1 : ℚ)) =
      HahnSeries.ofPowerSeries ℤ ℚ (1 - PowerSeries.X ^ (m + 1)) := by
    rw [PowerSeries.coe_sub, PowerSeries.coe_one, HahnSeries.ofPowerSeries_X_pow, Nat.cast_succ]
  rw [invQPochhammer_eq_ofPowerSeries, invQPochhammer_eq_ofPowerSeries, hsingle,
    ← PowerSeries.coe_mul]
  congr 1
  have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
  rw [invQPochhammerPS, invQPochhammerPS, hIcc, Finset.prod_insert hnotmem, mul_comm, ← mul_assoc]
  have hfac : PowerSeries.mk (fun k ↦ if m + 1 ∣ k then (1 : ℚ) else 0) =
      PowerSeries.expand (m + 1) (Nat.succ_ne_zero m) (PowerSeries.mk 1) := by
    ext k
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_expand]
    split_ifs <;> simp
  rw [hfac, mul_comm (1 - PowerSeries.X ^ (m + 1)),
    PowerSeries.expand_mk_one_mul_one_sub_X_pow (m + 1) (Nat.succ_ne_zero m), one_mul]

/-- Power form of the recurrence `invQPochhammer (m + 1) * (1 - q ^ (m + 1)) = invQPochhammer m`. -/
theorem invQPochhammer_mul_one_sub_pow (m : ℕ) :
    invQPochhammer (m + 1) * (1 - (HahnSeries.single 1 1) ^ (m + 1)) =
      invQPochhammer m := by
  have hpow : (HahnSeries.single (1 : ℤ) (1 : ℚ)) ^ (m + 1) =
      HahnSeries.single ((m : ℤ) + 1) 1 := by
    rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one, Nat.cast_succ]
  rw [hpow, invQPochhammer_mul_one_sub]

/-- The dimension-vector product of inverse $q$-Pochhammer series
$\frac{1}{(q)_d} = \prod_{i \in Q_0} \mathrm{invQPochhammer}\; (d\; i)$. -/
noncomputable def vecInvQPochhammer {Q : Type*} [Fintype Q] (d : Q → ℕ) : LaurentSeries ℚ :=
  ∏ i : Q, invQPochhammer (d i)

/-- Defining equation for `Quiver.vecInvQPochhammer`. -/
theorem vecInvQPochhammer_def {Q : Type*} [Fintype Q] (d : Q → ℕ) :
    vecInvQPochhammer d = ∏ i : Q, invQPochhammer (d i) := rfl

private lemma vecInvQPochhammer_eq_ofPowerSeries {Q : Type*} [Fintype Q] (d : Q → ℕ) :
    vecInvQPochhammer d = HahnSeries.ofPowerSeries ℤ ℚ (∏ i : Q, invQPochhammerPS (d i)) := by
  classical
  rw [vecInvQPochhammer_def]
  induction (Finset.univ : Finset Q) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, invQPochhammer_eq_ofPowerSeries,
      ← PowerSeries.coe_mul]

/-- The vector inverse $q$-Pochhammer product at `d = 0` is `1`. -/
@[simp]
theorem vecInvQPochhammer_zero {Q : Type*} [Fintype Q] :
    vecInvQPochhammer (0 : Q → ℕ) = 1 := by
  simp [vecInvQPochhammer_def]

/-- Negative-degree coefficients of `vecInvQPochhammer d` vanish. -/
theorem coeff_vecInvQPochhammer_neg {Q : Type*} [Fintype Q] (d : Q → ℕ) {n : ℤ} (hn : n < 0) :
    (vecInvQPochhammer d).coeff n = 0 := by
  rw [vecInvQPochhammer_eq_ofPowerSeries, PowerSeries.coeff_coe, ite_eq_left hn]

/-- The constant term of `vecInvQPochhammer d` is `1`. -/
@[simp]
theorem coeff_vecInvQPochhammer_zero {Q : Type*} [Fintype Q] (d : Q → ℕ) :
    (vecInvQPochhammer d).coeff 0 = 1 := by
  rw [vecInvQPochhammer_eq_ofPowerSeries, PowerSeries.coeff_coe, ite_eq_right (by omega),
    Int.natAbs_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_prod]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  simpa [invQPochhammer_eq_ofPowerSeries, PowerSeries.coeff_coe] using
    coeff_invQPochhammer_zero (d i)

end QPochhammer

section OrderedDecomps

/-- All lists of length at most `n` with entries in `s`. -/
def listsUpToLen {α : Type*} [DecidableEq α] : ℕ → Finset α → Finset (List α)
  | 0, _ => {[]}
  | n + 1, s => insert [] ((s ×ˢ listsUpToLen n s).image fun p ↦ p.1 :: p.2)

/-- Membership criterion for `Quiver.listsUpToLen`. -/
@[simp]
theorem mem_listsUpToLen {α : Type*} [DecidableEq α] (n : ℕ) (s : Finset α) (l : List α) :
    l ∈ listsUpToLen n s ↔ (∀ x ∈ l, x ∈ s) ∧ l.length ≤ n := by
  induction n generalizing l with
  | zero =>
    cases l <;> simp [listsUpToLen]
  | succ n ih =>
    cases l with
    | nil => simp [listsUpToLen]
    | cons a l =>
      simp only [listsUpToLen, Finset.mem_insert, List.cons_ne_nil, false_or,
        Finset.mem_image, Finset.mem_product, Prod.exists, List.cons.injEq,
        List.mem_cons, forall_eq_or_imp, List.length_cons, Nat.add_le_add_iff_right]
      constructor
      · rintro ⟨x, l', ⟨hx, hl'⟩, rfl, rfl⟩
        exact ⟨⟨hx, ((ih l').mp hl').1⟩, ((ih l').mp hl').2⟩
      · rintro ⟨⟨ha, hl⟩, hlen⟩
        exact ⟨a, l, ⟨ha, (ih l).mpr ⟨hl, hlen⟩⟩, rfl, rfl⟩

/-- The finite set of ordered decompositions `ds` of a dimension vector `d : Q → ℕ` into
nonzero dimension vectors `e ≠ 0` with `ds.sum = d`. -/
def orderedDimDecomps (Q : Type*) [Fintype Q] [DecidableEq Q] (d : Q → ℕ) :
    Finset (List (Q → ℕ)) :=
  (listsUpToLen (∑ i : Q, d i)
    ((Fintype.piFinset fun i : Q ↦ Finset.Iic (d i)).filter (· ≠ 0))).filter
    (fun ds ↦ ds.sum = d)

/-- Each summand in a list of dimension vectors is bounded coordinatewise by the list sum. -/
theorem le_sum_of_mem {Q : Type*} (ds : List (Q → ℕ)) {e : Q → ℕ}
    (he : e ∈ ds) (i : Q) : e i ≤ ds.sum i := by
  induction ds with
  | nil => simp at he
  | cons a ds ih =>
    rw [List.mem_cons] at he
    rw [List.sum_cons, Pi.add_apply]
    rcases he with rfl | he
    · exact Nat.le_add_right _ _
    · exact le_trans (ih he) (Nat.le_add_left _ _)

private lemma length_le_sum_sum {Q : Type*} [Fintype Q] (ds : List (Q → ℕ))
    (h0 : ∀ e ∈ ds, e ≠ 0) : ds.length ≤ ∑ i : Q, ds.sum i := by
  induction ds with
  | nil => simp
  | cons a ds ih =>
    rw [List.length_cons, List.sum_cons]
    have ha0 : a ≠ 0 := h0 a (by simp)
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp ha0
    have ha_pos : 1 ≤ ∑ i : Q, a i :=
      le_trans (Nat.pos_of_ne_zero hi₀)
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
    have hds := ih fun e he ↦ h0 e (by simp [he])
    have hsum : (∑ i : Q, (a + ds.sum) i) = (∑ i : Q, a i) + ∑ i : Q, ds.sum i := by
      simp_rw [Pi.add_apply, Finset.sum_add_distrib]
    omega

/-- Membership criterion for `Quiver.orderedDimDecomps`: `ds` is an ordered decomposition of `d`
iff every entry `e ∈ ds` is nonzero and `ds.sum = d`. -/
@[simp]
theorem mem_orderedDimDecomps (Q : Type*) [Fintype Q] [DecidableEq Q]
    (d : Q → ℕ) (ds : List (Q → ℕ)) :
    ds ∈ orderedDimDecomps Q d ↔ (∀ e ∈ ds, e ≠ 0) ∧ ds.sum = d := by
  simp only [orderedDimDecomps, Finset.mem_filter, mem_listsUpToLen,
    Fintype.mem_piFinset, Finset.mem_Iic]
  constructor
  · rintro ⟨⟨hmem, _⟩, hsum⟩
    exact ⟨fun e he ↦ (hmem e he).2, hsum⟩
  · rintro ⟨h0, rfl⟩
    refine ⟨⟨fun e he ↦ ⟨fun i ↦ le_sum_of_mem ds he i, h0 e he⟩, ?_⟩, rfl⟩
    exact length_le_sum_sum ds h0

/-- The unique ordered decomposition of the zero dimension vector is the empty list `[]`. -/
@[simp]
theorem orderedDimDecomps_zero (Q : Type*) [Fintype Q] [DecidableEq Q] :
    orderedDimDecomps Q 0 = {[]} := by
  ext ds
  rw [mem_orderedDimDecomps, Finset.mem_singleton]
  cases ds with
  | nil => simp
  | cons a ds =>
    simp only [List.mem_cons, forall_eq_or_imp, List.sum_cons,
      List.cons_ne_nil, iff_false, not_and]
    rintro ⟨ha0, _⟩ h0
    exact ha0 (add_eq_zero.mp h0).1

end OrderedDecomps

section RepStackVol

/-- Sum of Euler forms $\sum_{k < l} \langle d^*_k, d^*_l \rangle$ over strictly ordered pairs
of indices in `ds`. -/
def pairEulerSum (Q : Type*) [Quiver Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    (ds : List (Q → ℕ)) : ℤ :=
  ∑ k : Fin ds.length, ∑ l : Fin ds.length,
    if k < l then TauCeti.eulerForm Q (Nat.cast ∘ ds[k]) (Nat.cast ∘ ds[l]) else 0

/-- Defining equation for `Quiver.pairEulerSum`. -/
theorem pairEulerSum_def (Q : Type*) [Quiver Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    (ds : List (Q → ℕ)) :
    pairEulerSum Q ds =
      ∑ k : Fin ds.length, ∑ l : Fin ds.length,
        if k < l then TauCeti.eulerForm Q (Nat.cast ∘ ds[k]) (Nat.cast ∘ ds[l]) else 0 := rfl

/-- The volume $\mathrm{vol}(\underline{C}_d)$ of the nilpotent representation stack of dimension
vector `d` in `LaurentSeries ℚ`. -/
noncomputable def nilpotentRepStackVol (Q : Type*) [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] (d : Q → ℕ) : LaurentSeries ℚ :=
  let _ := Classical.decEq Q
  ∑ ds ∈ orderedDimDecomps Q d,
    (-1 : LaurentSeries ℚ) ^ ds.length *
      HahnSeries.single (-pairEulerSum Q ds) 1 *
      (ds.map vecInvQPochhammer).prod

/-- Expansion of `nilpotentRepStackVol Q d` using any `[DecidableEq Q]` instance. -/
theorem nilpotentRepStackVol_eq_sum (Q : Type*) [Quiver Q] [Fintype Q] [DecidableEq Q]
    [∀ a b : Q, Fintype (a ⟶ b)] (d : Q → ℕ) :
    nilpotentRepStackVol Q d =
      ∑ ds ∈ orderedDimDecomps Q d,
        (-1 : LaurentSeries ℚ) ^ ds.length *
          HahnSeries.single (-pairEulerSum Q ds) 1 *
          (ds.map vecInvQPochhammer).prod := by
  rw [nilpotentRepStackVol]
  cases Subsingleton.elim ‹DecidableEq Q› (Classical.decEq Q)
  rfl

/-- At `d = 0`, the nilpotent representation stack volume is `1`. -/
@[simp]
theorem nilpotentRepStackVol_zero (Q : Type*) [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] : nilpotentRepStackVol Q 0 = 1 := by
  classical
  rw [nilpotentRepStackVol_eq_sum, orderedDimDecomps_zero, Finset.sum_singleton]
  simp [pairEulerSum]

private lemma sum_fin_lt_append {Q : Type*} {M : Type*} [AddCommMonoid M]
    (f : (Q → ℕ) → (Q → ℕ) → M) (ds : List (Q → ℕ)) (e : Q → ℕ) :
    (∑ k : Fin (ds ++ [e]).length, ∑ l : Fin (ds ++ [e]).length,
      if k < l then f (ds ++ [e])[k] (ds ++ [e])[l] else 0) =
    (∑ k : Fin ds.length, ∑ l : Fin ds.length,
      if k < l then f ds[k] ds[l] else 0) +
    ∑ k : Fin ds.length, f ds[k] e := by
  have hlen : (ds ++ [e]).length = ds.length + 1 := by simp
  let σ : Fin (ds.length + 1) ≃ Fin (ds ++ [e]).length := finCongr hlen.symm
  rw [← Equiv.sum_comp σ]
  simp_rw [← Equiv.sum_comp σ, Fin.sum_univ_castSucc]
  have hcc : ∀ (k l : Fin ds.length),
      (if σ (Fin.castSucc k) < σ (Fin.castSucc l) then
        f (ds ++ [e])[σ (Fin.castSucc k)] (ds ++ [e])[σ (Fin.castSucc l)] else 0) =
      if k < l then f ds[k] ds[l] else 0 := by
    intro k l
    have hlt : σ (Fin.castSucc k) < σ (Fin.castSucc l) ↔ k < l := Fin.castSucc_lt_castSucc_iff
    have hk : (ds ++ [e])[σ (Fin.castSucc k)] = ds[k] :=
      List.getElem_append_left k.isLt
    have hl : (ds ++ [e])[σ (Fin.castSucc l)] = ds[l] :=
      List.getElem_append_left l.isLt
    simp only [hlt, hk, hl]
  have hcl : ∀ (k : Fin ds.length),
      (if σ (Fin.castSucc k) < σ (Fin.last ds.length) then
        f (ds ++ [e])[σ (Fin.castSucc k)] (ds ++ [e])[σ (Fin.last ds.length)] else 0) =
      f ds[k] e := by
    intro k
    have hlt : σ (Fin.castSucc k) < σ (Fin.last ds.length) :=
      Fin.castSucc_lt_last k
    have hk : (ds ++ [e])[σ (Fin.castSucc k)] = ds[k] :=
      List.getElem_append_left k.isLt
    have hl : (ds ++ [e])[σ (Fin.last ds.length)] = e := by
      simp [σ]
    simp only [hlt, ↓reduceIte, hk, hl]
    rfl
  have hlc : ∀ (l : Fin ds.length),
      (if σ (Fin.last ds.length) < σ (Fin.castSucc l) then
        f (ds ++ [e])[σ (Fin.last ds.length)] (ds ++ [e])[σ (Fin.castSucc l)] else 0) = 0 := by
    intro l
    have hlt : ¬ (σ (Fin.last ds.length) < σ (Fin.castSucc l)) :=
      not_lt_of_ge (Fin.castSucc_lt_last l).le
    simp only [hlt, ↓reduceIte]
  have hll :
      (if σ (Fin.last ds.length) < σ (Fin.last ds.length) then
        f (ds ++ [e])[σ (Fin.last ds.length)] (ds ++ [e])[σ (Fin.last ds.length)] else 0) = 0 := by
    simp only [lt_irrefl, ↓reduceIte]
  simp_rw [hcc, hcl, hlc, hll, add_zero, Finset.sum_const_zero, add_zero,
    Finset.sum_add_distrib]

private lemma sum_cast_comp_eq_cast_sum {Q : Type*} (ds : List (Q → ℕ)) :
    (∑ k : Fin ds.length, (Nat.cast ∘ ds[k] : Q → ℤ)) = Nat.cast ∘ ds.sum := by
  induction ds with
  | nil =>
    ext i
    simp
  | cons a ds ih =>
    let τ : Fin (ds.length + 1) ≃ Fin (a :: ds).length := finCongr (List.length_cons).symm
    rw [← Equiv.sum_comp τ, Fin.sum_univ_succ]
    have hhead : (Nat.cast ∘ (a :: ds)[τ 0] : Q → ℤ) = Nat.cast ∘ a := rfl
    have htail : (∑ x : Fin ds.length, (Nat.cast ∘ (a :: ds)[τ x.succ] : Q → ℤ)) =
        ∑ x : Fin ds.length, (Nat.cast ∘ ds[x] : Q → ℤ) :=
      Finset.sum_congr rfl fun x _ ↦ rfl
    rw [hhead, htail, ih]
    ext i
    simp [List.sum_cons]

private lemma pairEulerSum_append (Q : Type*) [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] (ds : List (Q → ℕ)) (e : Q → ℕ) :
    pairEulerSum Q (ds ++ [e]) =
      pairEulerSum Q ds + TauCeti.eulerForm Q (Nat.cast ∘ ds.sum) (Nat.cast ∘ e) := by
  rw [pairEulerSum, pairEulerSum,
    sum_fin_lt_append (fun x y ↦ TauCeti.eulerForm Q (Nat.cast ∘ x) (Nat.cast ∘ y))]
  congr 1
  have hlin :
      (∑ k : Fin ds.length, TauCeti.eulerForm Q (Nat.cast ∘ ds[k]) (Nat.cast ∘ e)) =
      TauCeti.eulerForm Q (∑ k : Fin ds.length, (Nat.cast ∘ ds[k])) (Nat.cast ∘ e) := by
    simpa using (map_sum ((TauCeti.eulerForm Q).flip (Nat.cast ∘ e))
      (fun k : Fin ds.length ↦ (Nat.cast ∘ ds[k] : Q → ℤ)) Finset.univ).symm
  rw [hlin, sum_cast_comp_eq_cast_sum]

private lemma fun_sub_zero {Q : Type*} (f : Q → ℕ) : f - 0 = f :=
  funext fun i ↦ Nat.sub_zero (f i)

/-- **Euler-twisted inverse identity** for nilpotent representation stack volumes:
$$\sum_{e \le d} \mathrm{vol}(\underline{C}_{d - e}) \, q^{-\langle d - e, e \rangle} \,
\frac{1}{(q)_e} = \delta_{d, 0}.$$ -/
theorem sum_nilpotentRepStackVol_mul_vecInvQPochhammer
    (Q : Type*) [Quiver Q] [Fintype Q] [DecidableEq Q]
    [∀ a b : Q, Fintype (a ⟶ b)] (d : Q → ℕ) :
    ∑ e ∈ Fintype.piFinset (fun i : Q ↦ Finset.Iic (d i)),
      nilpotentRepStackVol Q (d - e) *
        HahnSeries.single (-TauCeti.eulerForm Q (Nat.cast ∘ (d - e)) (Nat.cast ∘ e)) 1 *
        vecInvQPochhammer e =
      if d = 0 then 1 else 0 := by
  set E : Finset (Q → ℕ) := Fintype.piFinset fun i : Q ↦ Finset.Iic (d i)
  have h0E : (0 : Q → ℕ) ∈ E := by
    simp [E]
  rcases eq_or_ne d 0 with rfl | hd
  · rw [ite_eq_left rfl]
    have hE0 : E = {0} := by
      ext e
      simp only [E, Fintype.mem_piFinset, Finset.mem_Iic, Finset.mem_singleton]
      exact ⟨fun h ↦ funext fun i ↦ Nat.le_zero.mp (h i), fun h i ↦ by simp [h]⟩
    rw [hE0, Finset.sum_singleton, fun_sub_zero]
    have hcast0 : (Nat.cast ∘ (0 : Q → ℕ) : Q → ℤ) = 0 := funext fun _ ↦ rfl
    simp [hcast0]
  · rw [ite_eq_right hd, ← Finset.insert_erase h0E, Finset.sum_insert (Finset.notMem_erase _ _)]
    have hzero :
        nilpotentRepStackVol Q (d - 0) *
          HahnSeries.single (-TauCeti.eulerForm Q (Nat.cast ∘ (d - 0)) (Nat.cast ∘ (0 : Q → ℕ))) 1 *
          vecInvQPochhammer (0 : Q → ℕ) = nilpotentRepStackVol Q d := by
      have hcast0 : (Nat.cast ∘ (0 : Q → ℕ) : Q → ℤ) = 0 := funext fun _ ↦ rfl
      rw [fun_sub_zero]
      simp [hcast0]
    rw [hzero]
    have hrest :
        (∑ e ∈ E.erase 0,
          nilpotentRepStackVol Q (d - e) *
            HahnSeries.single (-TauCeti.eulerForm Q (Nat.cast ∘ (d - e)) (Nat.cast ∘ e)) 1 *
            vecInvQPochhammer e) = -nilpotentRepStackVol Q d := by
      simp_rw [nilpotentRepStackVol_eq_sum, Finset.sum_mul]
      rw [← Finset.sum_sigma (E.erase 0) (fun e ↦ orderedDimDecomps Q (d - e))
        (fun p ↦ (-1 : LaurentSeries ℚ) ^ p.2.length *
          HahnSeries.single (-pairEulerSum Q p.2) 1 *
          (p.2.map vecInvQPochhammer).prod *
          HahnSeries.single (-TauCeti.eulerForm Q (Nat.cast ∘ (d - p.1)) (Nat.cast ∘ p.1)) 1 *
          vecInvQPochhammer p.1)]
      have hterm :
          (∑ p ∈ (E.erase 0).sigma (fun e ↦ orderedDimDecomps Q (d - e)),
            (-1 : LaurentSeries ℚ) ^ p.2.length *
              HahnSeries.single (-pairEulerSum Q p.2) 1 *
              (p.2.map vecInvQPochhammer).prod *
              HahnSeries.single (-TauCeti.eulerForm Q (Nat.cast ∘ (d - p.1)) (Nat.cast ∘ p.1)) 1 *
              vecInvQPochhammer p.1) =
          ∑ p ∈ (E.erase 0).sigma (fun e ↦ orderedDimDecomps Q (d - e)),
            -((-1 : LaurentSeries ℚ) ^ (p.2 ++ [p.1]).length *
              HahnSeries.single (-pairEulerSum Q (p.2 ++ [p.1])) 1 *
              ((p.2 ++ [p.1]).map vecInvQPochhammer).prod) := by
        refine Finset.sum_congr rfl ?_
        rintro ⟨e, ds⟩ hp
        rw [Finset.mem_sigma, mem_orderedDimDecomps] at hp
        obtain ⟨_, ⟨_, hsum⟩⟩ := hp
        rw [List.length_append, List.length_singleton, pow_succ, mul_neg_one, neg_mul,
          pairEulerSum_append, hsum, List.map_append, List.map_singleton, List.prod_append,
          List.prod_singleton]
        have hsingle :
            HahnSeries.single (-pairEulerSum Q ds) (1 : ℚ) *
              HahnSeries.single (-TauCeti.eulerForm Q (Nat.cast ∘ (d - e)) (Nat.cast ∘ e)) 1 =
            HahnSeries.single
              (-(pairEulerSum Q ds + TauCeti.eulerForm Q (Nat.cast ∘ (d - e)) (Nat.cast ∘ e)))
              (1 : ℚ) := by
          rw [HahnSeries.single_mul_single, one_mul, neg_add]
        dsimp only
        calc
          (-1 : LaurentSeries ℚ) ^ ds.length * HahnSeries.single (-pairEulerSum Q ds) 1 *
              (ds.map vecInvQPochhammer).prod *
              HahnSeries.single (-TauCeti.eulerForm Q (Nat.cast ∘ (d - e)) (Nat.cast ∘ e)) 1 *
              vecInvQPochhammer e
            = (-1 : LaurentSeries ℚ) ^ ds.length *
                (HahnSeries.single (-pairEulerSum Q ds) 1 *
                  HahnSeries.single (-TauCeti.eulerForm Q (Nat.cast ∘ (d - e)) (Nat.cast ∘ e)) 1) *
                ((ds.map vecInvQPochhammer).prod * vecInvQPochhammer e) := by ring
          _ = -(-((-1 : LaurentSeries ℚ) ^ ds.length *
                HahnSeries.single
                  (-(pairEulerSum Q ds + TauCeti.eulerForm Q (Nat.cast ∘ (d - e)) (Nat.cast ∘ e)))
                  1) *
                ((ds.map vecInvQPochhammer).prod * vecInvQPochhammer e)) := by
              rw [hsingle, neg_mul, neg_neg]
      rw [hterm, Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_nbij' (fun p ↦ p.2 ++ [p.1])
        (fun ds ↦ if h : ds = [] then ⟨0, []⟩ else ⟨ds.getLast h, ds.dropLast⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨e, ds⟩ hp
        rw [Finset.mem_sigma, Finset.mem_erase, Fintype.mem_piFinset, mem_orderedDimDecomps] at hp
        obtain ⟨⟨he0, hed⟩, ⟨hds0, hsum⟩⟩ := hp
        rw [mem_orderedDimDecomps]
        refine ⟨fun x hx ↦ ?_, ?_⟩
        · rw [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hds0 x hx
          · exact he0
        · rw [List.sum_append, List.sum_singleton, hsum]
          ext i
          exact Nat.sub_add_cancel (Finset.mem_Iic.mp (hed i))
      · intro ds hds
        rw [mem_orderedDimDecomps] at hds
        obtain ⟨hds0, hsum⟩ := hds
        have hne : ds ≠ [] := by
          rintro rfl
          exact hd hsum.symm
        rw [dite_eq_right hne, Finset.mem_sigma, Finset.mem_erase, Fintype.mem_piFinset,
          mem_orderedDimDecomps]
        have hdecomp : ds.dropLast ++ [ds.getLast hne] = ds := List.dropLast_append_getLast hne
        have hsum' : ds.dropLast.sum + ds.getLast hne = d := by
          rw [← List.sum_singleton (x := ds.getLast hne), ← List.sum_append, hdecomp, hsum]
        dsimp only
        refine ⟨⟨hds0 _ (List.getLast_mem hne), fun i ↦ Finset.mem_Iic.mpr ?_⟩,
          ⟨fun x hx ↦ hds0 x (List.dropLast_subset ds hx), ?_⟩⟩
        · have hi := congr_fun hsum' i
          rw [Pi.add_apply] at hi
          omega
        · ext i
          have hi := congr_fun hsum' i
          rw [Pi.add_apply] at hi
          rw [Pi.sub_apply]
          omega
      · rintro ⟨e, ds⟩ _
        have hne : ds ++ [e] ≠ [] := List.append_ne_nil_of_right_ne_nil ds (by simp)
        rw [dite_eq_right hne, List.getLast_concat, List.dropLast_concat]
      · intro ds hds
        rw [mem_orderedDimDecomps] at hds
        have hne : ds ≠ [] := by
          rintro rfl
          exact hd hds.2.symm
        rw [dite_eq_right hne]
        exact List.dropLast_append_getLast hne
      · rintro ⟨e, ds⟩ _
        rfl
    rw [hrest, add_neg_cancel]

end RepStackVol

section ModuliAndKac

/-- The partition shift
$o(\underline{\mathbf{d}}) = -\sum_{(i, \mathbf{d}_i)} (i - 1)
\langle \mathbf{d}_i, \mathbf{d}_i \rangle - \sum_{a < b} i_a (\mathbf{d}_a, \mathbf{d}_b)$
associated to a partition `ps : List (ℕ × (Q → ℕ))`. -/
def partitionShift (Q : Type*) [Quiver Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    (ps : List (ℕ × (Q → ℕ))) : ℤ :=
  -(ps.map fun p ↦ ((p.1 : ℤ) - 1) *
      TauCeti.eulerForm Q (Nat.cast ∘ p.2) (Nat.cast ∘ p.2)).sum -
    ∑ a : Fin ps.length, ∑ b : Fin ps.length,
      if a < b then
        (ps[a].1 : ℤ) * TauCeti.titsPolarForm Q (Nat.cast ∘ ps[a].2) (Nat.cast ∘ ps[b].2)
      else 0

/-- Defining equation for `Quiver.partitionShift`. -/
theorem partitionShift_def (Q : Type*) [Quiver Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    (ps : List (ℕ × (Q → ℕ))) :
    partitionShift Q ps =
      -(ps.map fun p ↦ ((p.1 : ℤ) - 1) *
          TauCeti.eulerForm Q (Nat.cast ∘ p.2) (Nat.cast ∘ p.2)).sum -
        ∑ a : Fin ps.length, ∑ b : Fin ps.length,
          if a < b then
            (ps[a].1 : ℤ) * TauCeti.titsPolarForm Q (Nat.cast ∘ ps[a].2) (Nat.cast ∘ ps[b].2)
          else 0 := rfl

/-- The partition shift of the empty partition is `0`. -/
@[simp]
theorem partitionShift_nil (Q : Type*) [Quiver Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] :
    partitionShift Q [] = 0 := by
  simp [partitionShift_def]

/-- The partition shift of the trivial single-part partition `[(1, d)]` is `0`. -/
@[simp]
theorem partitionShift_singleton_one (Q : Type*) [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] (d : Q → ℕ) :
    partitionShift Q [(1, d)] = 0 := by
  simp [partitionShift_def]

/-- The finite set of partitions of a dimension vector `d : Q → ℕ`, represented as lists
`ps : List (ℕ × (Q → ℕ))` with strictly increasing positive indices `0 < p.1`, nonzero parts
`p.2 ≠ 0`, and weighted sum `∑ p ∈ ps, p.1 • p.2 = d`. -/
def dimPartitions (Q : Type*) [Fintype Q] [DecidableEq Q] (d : Q → ℕ) :
    Finset (List (ℕ × (Q → ℕ))) :=
  let N := ∑ i : Q, d i
  let entries := Finset.Icc 1 N ×ˢ
    ((Fintype.piFinset fun i : Q ↦ Finset.Iic (d i)).filter (· ≠ 0))
  (listsUpToLen N entries).filter
    (fun ps ↦ ps.Pairwise (fun p q ↦ p.1 < q.1) ∧ (ps.map fun p ↦ p.1 • p.2).sum = d)

private lemma length_le_weighted_sum {Q : Type*} [Fintype Q] (ps : List (ℕ × (Q → ℕ)))
    (hpos : ∀ p ∈ ps, 0 < p.1 ∧ p.2 ≠ 0) :
    ps.length ≤ ∑ i : Q, (ps.map fun p ↦ p.1 • p.2).sum i := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.length_cons, List.map_cons, List.sum_cons]
    obtain ⟨hp1, hp2⟩ := hpos p (by simp)
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hp2
    have hp_pos : 1 ≤ ∑ i : Q, (p.1 • p.2) i := by
      have hmul : 1 ≤ (p.1 • p.2) i₀ := Nat.mul_pos hp1 (Nat.pos_of_ne_zero hi₀)
      exact le_trans hmul
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
    have hps := ih fun q hq ↦ hpos q (by simp [hq])
    have hsum : (∑ i : Q, (p.1 • p.2 + (ps.map fun q ↦ q.1 • q.2).sum) i) =
        (∑ i : Q, (p.1 • p.2) i) + ∑ i : Q, (ps.map fun q ↦ q.1 • q.2).sum i := by
      simp_rw [Pi.add_apply, Finset.sum_add_distrib]
    omega

/-- Membership criterion for `Quiver.dimPartitions`. -/
@[simp]
theorem mem_dimPartitions (Q : Type*) [Fintype Q] [DecidableEq Q]
    (d : Q → ℕ) (ps : List (ℕ × (Q → ℕ))) :
    ps ∈ dimPartitions Q d ↔
      (∀ p ∈ ps, 0 < p.1 ∧ p.2 ≠ 0) ∧
        ps.Pairwise (fun p q ↦ p.1 < q.1) ∧
        (ps.map fun p ↦ p.1 • p.2).sum = d := by
  simp only [dimPartitions, Finset.mem_filter, mem_listsUpToLen, Finset.mem_product,
    Finset.mem_Icc, Fintype.mem_piFinset, Finset.mem_Iic]
  constructor
  · rintro ⟨⟨hmem, _⟩, hpw, hsum⟩
    exact ⟨fun p hp ↦ ⟨(hmem p hp).1.1, (hmem p hp).2.2⟩, hpw, hsum⟩
  · rintro ⟨hpos, hpw, rfl⟩
    refine ⟨⟨fun p hp ↦ ?_, length_le_weighted_sum ps hpos⟩, hpw, rfl⟩
    obtain ⟨hp1, hp2⟩ := hpos p hp
    have hle : ∀ i : Q, p.1 * p.2 i ≤ (ps.map fun q ↦ q.1 • q.2).sum i := fun i ↦ by
      simpa using le_sum_of_mem (ps.map fun q ↦ q.1 • q.2) (List.mem_map_of_mem hp) i
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hp2
    refine ⟨⟨hp1, le_trans (Nat.le_mul_of_pos_right p.1 (Nat.pos_of_ne_zero hi₀))
      (le_trans (hle i₀) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i₀)))⟩,
      ⟨fun i ↦ le_trans (Nat.le_mul_of_pos_left _ hp1) (hle i), hp2⟩⟩

/-- The unique partition of the zero dimension vector is the empty partition `[]`. -/
@[simp]
theorem dimPartitions_zero (Q : Type*) [Fintype Q] [DecidableEq Q] :
    dimPartitions Q 0 = {[]} := by
  ext ps
  rw [mem_dimPartitions, Finset.mem_singleton]
  cases ps with
  | nil => simp
  | cons p ps =>
    simp only [List.mem_cons, forall_eq_or_imp, List.map_cons, List.sum_cons,
      List.cons_ne_nil, iff_false, not_and]
    rintro ⟨⟨hp1, hp2⟩, _⟩ _ h0
    obtain ⟨h0a, _⟩ := add_eq_zero.mp h0
    apply hp2
    ext i
    have hi := congr_fun h0a i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hi
    exact hi.resolve_left hp1.ne'

/-- The volume $\mathrm{vol}(\underline{C}_d^{\mathrm{nil}})$ of the nilpotent moduli stack
of dimension vector `d` in `LaurentSeries ℚ`. -/
noncomputable def nilpotentModuliStackVol (Q : Type*) [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] (d : Q → ℕ) : LaurentSeries ℚ :=
  let _ := Classical.decEq Q
  ∑ ps ∈ dimPartitions Q d,
    HahnSeries.single (partitionShift Q ps) 1 *
      (ps.map fun p ↦ nilpotentRepStackVol Q p.2).prod

/-- Expansion of `nilpotentModuliStackVol Q d` using any `[DecidableEq Q]` instance. -/
theorem nilpotentModuliStackVol_eq_sum (Q : Type*) [Quiver Q] [Fintype Q] [DecidableEq Q]
    [∀ a b : Q, Fintype (a ⟶ b)] (d : Q → ℕ) :
    nilpotentModuliStackVol Q d =
      ∑ ps ∈ dimPartitions Q d,
        HahnSeries.single (partitionShift Q ps) 1 *
          (ps.map fun p ↦ nilpotentRepStackVol Q p.2).prod := by
  rw [nilpotentModuliStackVol]
  cases Subsingleton.elim ‹DecidableEq Q› (Classical.decEq Q)
  rfl

/-- At `d = 0`, the nilpotent moduli stack volume is `1`. -/
@[simp]
theorem nilpotentModuliStackVol_zero (Q : Type*) [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] : nilpotentModuliStackVol Q 0 = 1 := by
  classical
  rw [nilpotentModuliStackVol_eq_sum, dimPartitions_zero, Finset.sum_singleton]
  simp

/-- The nilpotent Kac Laurent series
$A_d^{\mathrm{nil}}(q) \in \mathbb{Q}\llparenthesis q \rrparenthesis$
defined via the multivariate plethystic logarithm of the nilpotent moduli stack volume
generating series. -/
noncomputable def nilpotentKacLaurent (Q : Type*) [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] (d : Q → ℕ) : LaurentSeries ℚ :=
  let _ := Classical.decEq Q
  (HahnSeries.single 1 1 - 1) *
    (MvPowerSeries.mvPlethysticLogWith LaurentSeries.laurentAdamsOp
      (fun n : Q →₀ ℕ ↦
        if n = 0 then (1 : LaurentSeries ℚ)
        else nilpotentModuliStackVol Q n :
        MvPowerSeries Q (LaurentSeries ℚ))).coeff
      (Finsupp.equivFunOnFinite.symm d)

/-- Defining equation for `Quiver.nilpotentKacLaurent`. -/
theorem nilpotentKacLaurent_def (Q : Type*) [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] (d : Q → ℕ) :
    nilpotentKacLaurent Q d =
      let _ := Classical.decEq Q
      (HahnSeries.single 1 1 - 1) *
        (MvPowerSeries.mvPlethysticLogWith LaurentSeries.laurentAdamsOp
          (fun n : Q →₀ ℕ ↦
            if n = 0 then (1 : LaurentSeries ℚ)
            else nilpotentModuliStackVol Q n :
            MvPowerSeries Q (LaurentSeries ℚ))).coeff
          (Finsupp.equivFunOnFinite.symm d) := rfl

/-- Expansion of `nilpotentKacLaurent Q d` using any `[DecidableEq Q]` instance. -/
theorem nilpotentKacLaurent_eq (Q : Type*) [Quiver Q] [Fintype Q] [DecidableEq Q]
    [∀ a b : Q, Fintype (a ⟶ b)] (d : Q → ℕ) :
    nilpotentKacLaurent Q d =
      (HahnSeries.single 1 1 - 1) *
        (MvPowerSeries.mvPlethysticLogWith LaurentSeries.laurentAdamsOp
          (fun n : Q →₀ ℕ ↦
            if n = 0 then (1 : LaurentSeries ℚ)
            else nilpotentModuliStackVol Q n :
            MvPowerSeries Q (LaurentSeries ℚ))).coeff
          (Finsupp.equivFunOnFinite.symm d) := by
  rw [nilpotentKacLaurent]
  cases Subsingleton.elim ‹DecidableEq Q› (Classical.decEq Q)
  rfl

/-- The constant term $A_d^{\mathrm{nil}}(0) \in \mathbb{Q}$ of the nilpotent Kac Laurent
series at $q = 0$. -/
noncomputable def nilpotentKacZeroVal (Q : Type*) [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] (d : Q → ℕ) : ℚ :=
  (nilpotentKacLaurent Q d).coeff 0

/-- Defining equation for `Quiver.nilpotentKacZeroVal`. -/
theorem nilpotentKacZeroVal_def (Q : Type*) [Quiver Q] [Fintype Q]
    [∀ a b : Q, Fintype (a ⟶ b)] (d : Q → ℕ) :
    nilpotentKacZeroVal Q d = (nilpotentKacLaurent Q d).coeff 0 := rfl

end ModuliAndKac

end Quiver

