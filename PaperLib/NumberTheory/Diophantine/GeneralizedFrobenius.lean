module

public import PaperLib.NumberTheory.Diophantine.FrobeniusThreshold
public import TauCeti.NumberTheory.NumericalSemigroup.Basic
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Sylvester Denumerants, Generating Series, and Generalized Frobenius Numbers

This module develops Sylvester's **denumerant** `Nat.denumerant a n` counting non-negative integer
representations `∑ i, (a i : ℤ) * (x i : ℤ) = n`, its formal power series generating function
`Nat.denumerantSeries R a`, representable and non-representable integer sets, the **generalized
Frobenius number** ($s$-Frobenius number) `Nat.genFrobenius a s`, the Beck–Robins two-variable
formula, and the Beck–Kifer greatest-common-divisor reduction theorem.

## Main declarations

- `Nat.coinRepSet`, `Nat.finite_coinRepSet`, `Nat.denumerant`, `Nat.denumerant_of_neg`,
  `Nat.denumerant_zero`, `Nat.denumerant_comp_equiv`, `Nat.denumerant_sub_le_of_dvd`,
  `Nat.denumerant_cons`, `Nat.denumerantSeries`, `Nat.prod_one_sub_X_pow_mul_denumerantSeries`.
- `Nat.coinRepresentableSet`, `Nat.coinNonrepresentableSet`,
  `Nat.neg_one_mem_coinNonrepresentableSet`,
  `Nat.natCast_mem_coinRepresentableSet_iff_mem_closure`,
  `Nat.mem_coinRepresentableSet_iff_pos_denumerant`, `Nat.finite_coinNonrepresentableSet_iff`.
- `Nat.genFrobenius`, `Nat.nonempty_setOf_denumerant_le`, `Nat.bddAbove_setOf_denumerant_le`,
  `Nat.not_bddAbove_setOf_denumerant_le_singleton_one`,
  `Nat.not_bddAbove_setOf_denumerant_le_two_four`, `Nat.isGreatest_genFrobenius`,
  `Nat.genFrobenius_le_iff`, `Nat.le_genFrobenius_iff`, `Nat.genFrobenius_eq_iff`,
  `Nat.genFrobenius_mono`, `Nat.genFrobenius_comp_equiv`,
  `Nat.isGreatest_coinNonrepresentableSet_genFrobenius_zero`,
  `Nat.genFrobenius_zero_eq_numericalFrobenius`,
  `Nat.genFrobenius_zero_eq_frobeniusConductor_sub_one`.
- `Nat.denumerant_pair_formula`, `Nat.genFrobenius_pair`, `Nat.denumerant_pair_genFrobenius`,
  `Nat.genFrobenius_pair_zero`.
- `Nat.tailGcd`, `Nat.reduceTailGcd`, `Nat.tailGcd_vecThree`, `Nat.reduceTailGcd_vecThree`,
  `Nat.tailGcd_pos`, `Nat.coprime_zero_tailGcd`, `Nat.reduceTailGcd_pos`, `Nat.gcd_reduceTailGcd`,
  `Nat.denumerant_tailGcd_mul_add`, `Nat.genFrobenius_eq_mul_reduceTailGcd`.

## References

* Kittipong Subwattanachai, *Generalized Frobenius Number of Three Variables*, arXiv:2309.09149
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Nat

private lemma isCoprime_intCast {a b : ℕ} (hcop : Nat.Coprime a b) : IsCoprime (a : ℤ) (b : ℤ) :=
  ⟨Nat.gcdA a b, Nat.gcdB a b, by
    have h := Nat.gcd_eq_gcd_ab a b; rw [hcop.gcd_eq_one, Nat.cast_one] at h; linarith⟩

private lemma eq_of_dvd_sub_of_lt {d x y : ℕ} (hx : x < d) (hy : y < d)
    (hdvd : (d : ℤ) ∣ (x : ℤ) - (y : ℤ)) : x = y := by
  obtain ⟨q, hq⟩ := hdvd
  have hxz : (x : ℤ) < d := mod_cast hx
  have hyz : (y : ℤ) < d := mod_cast hy
  have hq0 : q = 0 := by nlinarith [Nat.cast_nonneg (α := ℤ) x, Nat.cast_nonneg (α := ℤ) y]
  exact Nat.cast_inj.mp (by rw [hq0, mul_zero] at hq; omega : (x : ℤ) = (y : ℤ))

/-! ### 1. Coin representation set, Sylvester denumerant, and generating series -/

/-- The set of non-negative integer representations `x : ι → ℕ` with `∑ i, (a i : ℤ) * x i = n`. -/
def coinRepSet {ι : Type*} [Fintype ι] (a : ι → ℕ) (n : ℤ) : Set (ι → ℕ) :=
  {x : ι → ℕ | ∑ i, (a i : ℤ) * (x i : ℤ) = n}

/-- Definitional expansion of `Nat.coinRepSet`. -/
theorem coinRepSet_def {ι : Type*} [Fintype ι] (a : ι → ℕ) (n : ℤ) :
    coinRepSet a n = {x : ι → ℕ | ∑ i, (a i : ℤ) * (x i : ℤ) = n} := rfl

/-- Membership in `Nat.coinRepSet a n` holds iff `∑ i, (a i : ℤ) * (x i : ℤ) = n`. -/
@[simp, grind =]
theorem mem_coinRepSet_iff {ι : Type*} [Fintype ι] {a : ι → ℕ} {n : ℤ} {x : ι → ℕ} :
    x ∈ coinRepSet a n ↔ ∑ i, (a i : ℤ) * (x i : ℤ) = n := Iff.rfl

private lemma coinRepSet_eq_empty_of_neg {ι : Type*} [Fintype ι] (a : ι → ℕ) {n : ℤ}
    (hn : n < 0) : coinRepSet a n = ∅ := by
  ext x; simp only [mem_coinRepSet_iff, Set.mem_empty_iff_false, iff_false]; intro hsum
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
    mul_nonneg (Nat.cast_nonneg (α := ℤ) (a i)) (Nat.cast_nonneg (x i))]

/-- When every generator `a i` is positive, `Nat.coinRepSet a n` is finite for every `n : ℤ`. -/
theorem finite_coinRepSet {ι : Type*} [Fintype ι] {a : ι → ℕ} (ha : ∀ i, 0 < a i) (n : ℤ) :
    (coinRepSet a n).Finite := by
  rcases lt_or_ge n 0 with hn | hn
  · rw [coinRepSet_eq_empty_of_neg a hn]; exact Set.finite_empty
  · refine (Set.Finite.pi fun _ ↦ Set.finite_Iic n.toNat).subset fun x hx i _ ↦ ?_
    rw [mem_coinRepSet_iff] at hx
    have hai : (1 : ℤ) ≤ (a i : ℤ) := mod_cast ha i
    have hle1 : (x i : ℤ) ≤ (a i : ℤ) * (x i : ℤ) := by nlinarith [Nat.cast_nonneg (α := ℤ) (x i)]
    have hle2 : (a i : ℤ) * (x i : ℤ) ≤ ∑ j, (a j : ℤ) * (x j : ℤ) :=
      Finset.single_le_sum (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (Finset.mem_univ i)
    exact Nat.cast_le.mp (by rw [Int.toNat_of_nonneg hn]; exact hle1.trans (hle2.trans hx.le))

/-- **Sylvester's denumerant**: the cardinality `(coinRepSet a n).ncard`. -/
noncomputable def denumerant {ι : Type*} [Fintype ι] (a : ι → ℕ) (n : ℤ) : ℕ :=
  (coinRepSet a n).ncard

/-- Definitional expansion of `Nat.denumerant` via `Set.ncard`. -/
theorem denumerant_def {ι : Type*} [Fintype ι] (a : ι → ℕ) (n : ℤ) :
    denumerant a n = (coinRepSet a n).ncard := rfl

/-- Every negative integer has denumerant `0`. -/
@[simp, grind =]
theorem denumerant_of_neg {ι : Type*} [Fintype ι] (a : ι → ℕ) {n : ℤ} (hn : n < 0) :
    denumerant a n = 0 := by rw [denumerant_def, coinRepSet_eq_empty_of_neg a hn, Set.ncard_empty]

/-- When every generator `a i` is positive, `denumerant a 0 = 1`. -/
@[simp, grind =]
theorem denumerant_zero {ι : Type*} [Fintype ι] {a : ι → ℕ} (ha : ∀ i, 0 < a i) :
    denumerant a 0 = 1 := by
  have hzero : coinRepSet a 0 = {0} := by
    ext x; simp only [mem_coinRepSet_iff, Set.mem_singleton_iff]
    refine ⟨fun hsum ↦ ?_, fun h ↦ by simp [h]⟩
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ mul_nonneg (Nat.cast_nonneg (a i)) (Nat.cast_nonneg (x i)))).mp hsum
    ext i
    have hi : a i * x i = 0 := by exact_mod_cast hall i (Finset.mem_univ i)
    exact (Nat.mul_eq_zero.mp hi).resolve_left (ha i).ne'
  rw [denumerant_def, hzero, Set.ncard_singleton]

/-- Reindexing generators along an equivalence preserves the Sylvester denumerant. -/
theorem denumerant_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι' ≃ ι)
    (a : ι → ℕ) (n : ℤ) : denumerant (a ∘ e) n = denumerant a n := by
  rw [denumerant_def, denumerant_def]
  let E : (ι' → ℕ) ≃ (ι → ℕ) := Equiv.arrowCongr e (Equiv.refl ℕ)
  refine Set.BijOn.ncard_eq ⟨fun x hx ↦ ?_, E.injective.injOn,
    fun y hy ↦ ⟨E.symm y, ?_, E.apply_symm_apply y⟩⟩
  · rw [mem_coinRepSet_iff] at hx ⊢
    exact (e.sum_comp (fun i ↦ (a i : ℤ) * (E x i : ℤ))).symm.trans
      ((Finset.sum_congr rfl fun j _ ↦ by simp [E]).trans hx)
  · rw [mem_coinRepSet_iff] at hy ⊢
    exact (Finset.sum_congr rfl fun j _ ↦ by simp [E]).trans
      ((e.sum_comp (fun i ↦ (a i : ℤ) * (y i : ℤ))).trans hy)

private lemma sum_coin_update {ι : Type*} [Fintype ι] [DecidableEq ι] (a x : ι → ℕ) (r : ι)
    (d : ℕ) : ∑ i, (a i : ℤ) * (Function.update x r (x r + d) i : ℤ) =
      (∑ i, (a i : ℤ) * (x i : ℤ)) + (a r : ℤ) * (d : ℤ) := by
  have hpt : ∀ i : ι, (a i : ℤ) * (Function.update x r (x r + d) i : ℤ) =
      (a i : ℤ) * (x i : ℤ) + if i = r then (a r : ℤ) * (d : ℤ) else 0 := fun i ↦ by
    by_cases hir : i = r
    · subst hir; simp only [Function.update_self, ↓reduceIte, Nat.cast_add]; ring
    · simp [hir]
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq']; simp

/-- **Divisibility shift monotonicity**: if `a r ∣ c` and `0 ≤ j`, then shifting by `j * c`
cannot decrease the denumerant when all generators are positive. -/
theorem denumerant_sub_le_of_dvd {ι : Type*} [Fintype ι] {a : ι → ℕ} (ha : ∀ i, 0 < a i)
    {r : ι} {c : ℕ} (hdvd : a r ∣ c) {j : ℤ} (hj : 0 ≤ j) (n : ℤ) :
    denumerant a (n - j * c) ≤ denumerant a n := by
  classical
  let q : ℕ := c / a r
  let f : (ι → ℕ) → (ι → ℕ) := fun x ↦ Function.update x r (x r + j.toNat * q)
  have hmaps : ∀ x ∈ coinRepSet a (n - j * c), f x ∈ coinRepSet a n := fun x hx ↦ by
    rw [mem_coinRepSet_iff] at hx ⊢; rw [sum_coin_update, hx]
    have hqc : (a r : ℤ) * ((j.toNat * q : ℕ) : ℤ) = j * (c : ℤ) :=
      calc
        (a r : ℤ) * ((j.toNat * q : ℕ) : ℤ) = (j.toNat : ℤ) * ((a r * q : ℕ) : ℤ) := by
          push_cast; ring
        _ = j * (c : ℤ) := by rw [Int.toNat_of_nonneg hj, Nat.mul_div_cancel' hdvd]
    linarith
  have hinj : Set.InjOn f (coinRepSet a (n - j * c)) := fun x _ y _ hxy ↦ by
    ext i; by_cases hir : i = r
    · subst hir; have hr := congrFun hxy i; simp only [f, Function.update_self] at hr; omega
    · simpa [f, hir] using congrFun hxy i
  exact Set.ncard_le_ncard_of_injOn f hmaps hinj (finite_coinRepSet ha n)

/-- **Head-splitting recurrence**: on `Fin (k + 1)`, `denumerant (Fin.cons a₀ a') m` for `m ≥ 0`
decomposes by the first coordinate `j ≤ m.toNat / a₀`. -/
theorem denumerant_cons {k : ℕ} {a₀ : ℕ} {a' : Fin k → ℕ} (ha₀ : 0 < a₀)
    (ha' : ∀ i, 0 < a' i) {m : ℤ} (hm : 0 ≤ m) :
    denumerant (Fin.cons a₀ a') m =
      ∑ j ∈ Finset.Iic (m.toNat / a₀), denumerant a' (m - (j : ℤ) * a₀) := by
  have ha_all : ∀ i : Fin (k + 1), 0 < (Fin.cons a₀ a' : Fin (k + 1) → ℕ) i :=
    fun i ↦ Fin.cases ha₀ ha' i
  have hfin := finite_coinRepSet ha_all m
  have hfin' := fun j : ℕ ↦ finite_coinRepSet ha' (m - (j : ℤ) * a₀)
  let emb (j : ℕ) : (Fin k → ℕ) ↪ (Fin (k + 1) → ℕ) :=
    ⟨@Fin.cons k (fun _ ↦ ℕ) j, fun ⦃y₁ y₂⦄ h ↦ by simpa using congrArg Fin.tail h⟩
  have hemb_zero (j : ℕ) (y : Fin k → ℕ) : emb j y 0 = j := rfl
  have hemb_succ (j : ℕ) (y : Fin k → ℕ) (i : Fin k) : emb j y i.succ = y i := rfl
  let S (j : ℕ) : Finset (Fin (k + 1) → ℕ) := (hfin' j).toFinset.map (emb j)
  have hpart : hfin.toFinset = (Finset.Iic (m.toNat / a₀)).biUnion S := by
    ext x
    simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, Finset.mem_Iic, S, Finset.mem_map]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · rw [mem_coinRepSet_iff, Fin.sum_univ_succ] at hx
      simp only [Fin.cons_zero, Fin.cons_succ] at hx
      have htail0 : (0 : ℤ) ≤ ∑ i : Fin k, (a' i : ℤ) * (x i.succ : ℤ) :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hj_le : x 0 ≤ m.toNat / a₀ := (Nat.le_div_iff_mul_le ha₀).mpr <| Nat.cast_le.mp <| by
        rw [Int.toNat_of_nonneg hm]; push_cast; linarith
      refine ⟨x 0, hj_le, Fin.tail x, ?_, Fin.cons_self_tail x⟩; rw [mem_coinRepSet_iff]
      change ∑ i : Fin k, (a' i : ℤ) * (x i.succ : ℤ) = m - (x 0 : ℤ) * a₀; linarith
    · rintro ⟨j, _, y, hy, rfl⟩; rw [mem_coinRepSet_iff] at hy ⊢; rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hemb_zero, hemb_succ]; linarith
  have hdisj : Set.PairwiseDisjoint (Finset.Iic (m.toNat / a₀) : Set ℕ) S := fun j₁ _ j₂ _ hne ↦
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      simp only [S, Finset.mem_map, Set.Finite.mem_toFinset] at hx₁ hx₂
      obtain ⟨y₁, _, rfl⟩ := hx₁; obtain ⟨y₂, _, hxy⟩ := hx₂
      exact hne (by simpa [hemb_zero] using (congrFun hxy 0).symm)
  rw [denumerant_def, Set.ncard_eq_toFinset_card _ hfin, hpart, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [S, denumerant_def, Set.ncard_eq_toFinset_card _ (hfin' j)]

/-- The formal power series generating function `∑_{n ≥ 0} denumerant a n · X^n` over `R`. -/
noncomputable def denumerantSeries (R : Type*) [Semiring R] {ι : Type*} [Fintype ι]
    (a : ι → ℕ) : PowerSeries R := PowerSeries.mk fun n : ℕ ↦ (denumerant a (n : ℤ) : R)

/-- Definitional expansion of `Nat.denumerantSeries`. -/
theorem denumerantSeries_def (R : Type*) [Semiring R] {ι : Type*} [Fintype ι] (a : ι → ℕ) :
    denumerantSeries R a = PowerSeries.mk fun n : ℕ ↦ (denumerant a (n : ℤ) : R) := rfl

/-- The `n`-th coefficient of `Nat.denumerantSeries R a` is `(denumerant a n : R)`. -/
@[simp, grind =]
theorem coeff_denumerantSeries (R : Type*) [Semiring R] {ι : Type*} [Fintype ι]
    (a : ι → ℕ) (n : ℕ) :
    PowerSeries.coeff n (denumerantSeries R a) = (denumerant a (n : ℤ) : R) :=
  PowerSeries.coeff_mk n _

private lemma coeff_one_sub_X_pow_mul {R : Type*} [CommRing R] (d n : ℕ) (F : PowerSeries R) :
    PowerSeries.coeff n ((1 - (PowerSeries.X : PowerSeries R) ^ d) * F) =
      PowerSeries.coeff n F - if d ≤ n then PowerSeries.coeff (n - d) F else 0 := by
  rw [sub_mul, one_mul, map_sub]; congr 1; rw [PowerSeries.coeff_mul]
  by_cases hd : d ≤ n
  · rw [ite_eq_left hd, Finset.sum_eq_single (d, n - d)]
    · simp
    · intro p hp hne; rw [Finset.mem_antidiagonal] at hp
      have hp1 : p.1 ≠ d := fun heq ↦ hne (Prod.ext heq (by omega))
      simp [hp1]
    · exact fun hnot ↦ absurd (Finset.mem_antidiagonal.mpr (Nat.add_sub_of_le hd)) hnot
  · rw [ite_eq_right hd]; refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    have hp1 : p.1 ≠ d := by omega
    simp [hp1]

private lemma sum_Iic_succ {M : Type*} [AddCommMonoid M] (q : ℕ) (f : ℕ → M) :
    ∑ j ∈ Finset.Iic (q + 1), f j = f 0 + ∑ j ∈ Finset.Iic q, f (j + 1) := by
  let succEmb : ℕ ↪ ℕ := ⟨fun x ↦ x + 1, fun x y h ↦ by dsimp at h; omega⟩
  have hIic : Finset.Iic (q + 1) = insert 0 ((Finset.Iic q).map succEmb) := by
    ext x; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_map, succEmb]
    rcases x with _ | y
    · simp
    · refine ⟨fun _ ↦ Or.inr ⟨y, by omega, rfl⟩, ?_⟩
      rintro (h0 | ⟨z, hz, hzy⟩)
      · omega
      · change z + 1 = y + 1 at hzy; omega
  rw [hIic, Finset.sum_insert (by simp [succEmb]), Finset.sum_map]; rfl

private lemma one_sub_X_pow_mul_denumerantSeries_cons (R : Type*) [CommRing R] {k a₀ : ℕ}
    {a' : Fin k → ℕ} (ha₀ : 0 < a₀) (ha' : ∀ i, 0 < a' i) :
    (1 - (PowerSeries.X : PowerSeries R) ^ a₀) * denumerantSeries R (Fin.cons a₀ a') =
      denumerantSeries R a' := by
  ext n; rw [coeff_one_sub_X_pow_mul, coeff_denumerantSeries, coeff_denumerantSeries]
  by_cases hn : a₀ ≤ n
  · rw [ite_eq_left hn, coeff_denumerantSeries]
    have hcons1 := denumerant_cons ha₀ ha' (m := (n : ℤ)) (Nat.cast_nonneg n)
    have hcons2 := denumerant_cons ha₀ ha' (m := ((n - a₀ : ℕ) : ℤ)) (Nat.cast_nonneg _)
    simp only [Int.toNat_natCast] at hcons1 hcons2
    rw [Nat.div_eq_sub_div ha₀ hn, sum_Iic_succ] at hcons1
    simp only [Nat.cast_zero, zero_mul, sub_zero] at hcons1
    have htail : ∑ j ∈ Finset.Iic ((n - a₀) / a₀),
        denumerant a' ((n : ℤ) - ((j + 1 : ℕ) : ℤ) * a₀) =
          denumerant (Fin.cons a₀ a') ((n - a₀ : ℕ) : ℤ) := by
      rw [hcons2]; refine Finset.sum_congr rfl fun j _ ↦ congrArg (denumerant a') ?_
      rw [Nat.cast_sub hn]; push_cast; ring
    rw [htail] at hcons1; rw [hcons1, Nat.cast_add, add_sub_cancel_right]
  · rw [ite_eq_right hn, sub_zero]
    have hcons := denumerant_cons ha₀ ha' (m := (n : ℤ)) (Nat.cast_nonneg n)
    simp only [Int.toNat_natCast, Nat.div_eq_of_lt (Nat.lt_of_not_ge hn)] at hcons
    have hIic0 : Finset.Iic 0 = ({0} : Finset ℕ) := by ext j; simp
    rw [hcons, hIic0, Finset.sum_singleton]; simp

private lemma prod_one_sub_X_pow_mul_denumerantSeries_fin (R : Type*) [CommRing R] :
    ∀ {k : ℕ} {a : Fin k → ℕ}, (∀ i, 0 < a i) →
      (∏ i, (1 - (PowerSeries.X : PowerSeries R) ^ a i)) * denumerantSeries R a = 1
  | 0, a, ha => by
    rw [Fin.prod_univ_zero, one_mul]; ext n; rw [coeff_denumerantSeries, PowerSeries.coeff_one]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [denumerant_zero ha]
    · rw [ite_eq_right hn]
      have hempty : coinRepSet a (n : ℤ) = ∅ := by ext x; simp; omega
      simp [denumerant_def, hempty]
  | k + 1, a, ha => by
    have hcons : a = Fin.cons (a 0) (Fin.tail a) := (Fin.cons_self_tail a).symm
    rw [hcons, Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
    have ha0 : 0 < a 0 := ha 0
    have hatail : ∀ i : Fin k, 0 < Fin.tail a i := fun i ↦ ha i.succ
    calc
      ((1 - (PowerSeries.X : PowerSeries R) ^ a 0) *
          ∏ i : Fin k, (1 - (PowerSeries.X : PowerSeries R) ^ Fin.tail a i)) *
          denumerantSeries R (Fin.cons (a 0) (Fin.tail a))
        = (∏ i : Fin k, (1 - (PowerSeries.X : PowerSeries R) ^ Fin.tail a i)) *
            ((1 - (PowerSeries.X : PowerSeries R) ^ a 0) *
              denumerantSeries R (Fin.cons (a 0) (Fin.tail a))) := by ring
      _ = (∏ i : Fin k, (1 - (PowerSeries.X : PowerSeries R) ^ Fin.tail a i)) *
            denumerantSeries R (Fin.tail a) := by
          rw [one_sub_X_pow_mul_denumerantSeries_cons R ha0 hatail]
      _ = 1 := prod_one_sub_X_pow_mul_denumerantSeries_fin R hatail

/-- **Euler–Sylvester formal power series identity**: over any commutative ring `R`, when every
generator `a i` is positive, `(∏ i, (1 - X ^ a i)) * denumerantSeries R a = 1` in `R⟦X⟧`. -/
theorem prod_one_sub_X_pow_mul_denumerantSeries (R : Type*) [CommRing R] {ι : Type*} [Fintype ι]
    {a : ι → ℕ} (ha : ∀ i, 0 < a i) :
    (∏ i, (1 - (PowerSeries.X : PowerSeries R) ^ a i)) * denumerantSeries R a = 1 := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hprod := e.prod_comp fun i ↦ 1 - (PowerSeries.X : PowerSeries R) ^ a i
  have hser : denumerantSeries R (a ∘ e) = denumerantSeries R a := by
    ext n; simp [denumerant_comp_equiv e a]
  rw [← hprod, ← hser]; exact prod_one_sub_X_pow_mul_denumerantSeries_fin R (fun j ↦ ha (e j))

/-! ### 2. Representable and non-representable integer sets -/

/-- The set of integers representable as non-negative integer linear combinations of `a : ι → ℕ`. -/
def coinRepresentableSet {ι : Type*} [Fintype ι] (a : ι → ℕ) : Set ℤ :=
  {n : ℤ | ∃ x : ι → ℕ, ∑ i, (a i : ℤ) * (x i : ℤ) = n}

/-- Definitional expansion of `Nat.coinRepresentableSet`. -/
theorem coinRepresentableSet_def {ι : Type*} [Fintype ι] (a : ι → ℕ) :
    coinRepresentableSet a = {n : ℤ | ∃ x : ι → ℕ, ∑ i, (a i : ℤ) * (x i : ℤ) = n} := rfl

/-- Membership in `Nat.coinRepresentableSet a` holds iff `∃ x, ∑ i, (a i : ℤ) * (x i : ℤ) = n`. -/
@[simp, grind =]
theorem mem_coinRepresentableSet_iff {ι : Type*} [Fintype ι] {a : ι → ℕ} {n : ℤ} :
    n ∈ coinRepresentableSet a ↔ ∃ x : ι → ℕ, ∑ i, (a i : ℤ) * (x i : ℤ) = n := Iff.rfl

/-- The set of integers `n ≥ -1` not representable as non-negative combinations of `a : ι → ℕ`. -/
def coinNonrepresentableSet {ι : Type*} [Fintype ι] (a : ι → ℕ) : Set ℤ :=
  {n : ℤ | -1 ≤ n} \ coinRepresentableSet a

/-- Definitional expansion of `Nat.coinNonrepresentableSet`. -/
theorem coinNonrepresentableSet_def {ι : Type*} [Fintype ι] (a : ι → ℕ) :
    coinNonrepresentableSet a = {n : ℤ | -1 ≤ n} \ coinRepresentableSet a := rfl

/-- Membership in `Nat.coinNonrepresentableSet a` holds iff
`-1 ≤ n ∧ n ∉ coinRepresentableSet a`. -/
@[simp, grind =]
theorem mem_coinNonrepresentableSet_iff {ι : Type*} [Fintype ι] {a : ι → ℕ} {n : ℤ} :
    n ∈ coinNonrepresentableSet a ↔ -1 ≤ n ∧ n ∉ coinRepresentableSet a := Iff.rfl

/-- `-1` always belongs to `Nat.coinNonrepresentableSet a`. -/
theorem neg_one_mem_coinNonrepresentableSet {ι : Type*} [Fintype ι] (a : ι → ℕ) :
    (-1 : ℤ) ∈ coinNonrepresentableSet a :=
  mem_coinNonrepresentableSet_iff.mpr ⟨le_rfl, fun ⟨x, hx⟩ ↦
    Set.notMem_empty x (coinRepSet_eq_empty_of_neg a (n := -1) (by omega) ▸ hx)⟩

/-- `(n : ℤ) ∈ coinRepresentableSet a` iff `n ∈ AddSubmonoid.closure (Set.range a)`. -/
theorem natCast_mem_coinRepresentableSet_iff_mem_closure {ι : Type*} [Fintype ι] {a : ι → ℕ}
    {n : ℕ} : (n : ℤ) ∈ coinRepresentableSet a ↔ n ∈ AddSubmonoid.closure (Set.range a) := by
  constructor
  · rintro ⟨x, hx⟩
    have hnat : ∑ i, x i • a i = n := by simp_rw [smul_eq_mul, mul_comm]; exact_mod_cast hx
    rw [← hnat]
    exact sum_mem fun i _ ↦ nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self i)) (x i)
  · intro hn; induction hn using AddSubmonoid.closure_induction with
    | mem m hm => classical obtain ⟨i₀, rfl⟩ := hm; exact ⟨fun i ↦ if i = i₀ then 1 else 0, by simp⟩
    | zero => exact ⟨0, by simp⟩
    | add m₁ m₂ _ _ ih₁ ih₂ =>
      obtain ⟨x₁, hx₁⟩ := ih₁; obtain ⟨x₂, hx₂⟩ := ih₂
      refine ⟨fun i ↦ x₁ i + x₂ i, ?_⟩; push_cast
      rw [Finset.sum_congr rfl fun i _ ↦ mul_add (a i : ℤ) (x₁ i : ℤ) (x₂ i : ℤ),
        Finset.sum_add_distrib, hx₁, hx₂]

/-- When all generators `a i` are positive, `n : ℤ` is representable iff `0 < denumerant a n`. -/
theorem mem_coinRepresentableSet_iff_pos_denumerant {ι : Type*} [Fintype ι] {a : ι → ℕ}
    (ha : ∀ i, 0 < a i) {n : ℤ} : n ∈ coinRepresentableSet a ↔ 0 < denumerant a n := by
  rw [denumerant_def, Set.ncard_pos (finite_coinRepSet ha n)]; rfl

private lemma setGcd_range_eq_univ_gcd {ι : Type*} [Fintype ι] (a : ι → ℕ) :
    Nat.setGcd (Set.range a) = Finset.univ.gcd a :=
  Nat.dvd_antisymm (Finset.dvd_gcd fun i _ ↦ Nat.setGcd_dvd_of_mem (Set.mem_range_self i))
    (Nat.dvd_setGcd_iff.mpr (by rintro _ ⟨i, rfl⟩; exact Finset.gcd_dvd (Finset.mem_univ i)))

/-- `Nat.coinNonrepresentableSet a` is finite if and only if `Finset.univ.gcd a = 1`. -/
theorem finite_coinNonrepresentableSet_iff {ι : Type*} [Fintype ι] (a : ι → ℕ) :
    (coinNonrepresentableSet a).Finite ↔ Finset.univ.gcd a = 1 := by
  let S : AddSubmonoid ℕ := AddSubmonoid.closure (Set.range a)
  have hdecomp : coinNonrepresentableSet a =
      insert (-1 : ℤ) ((Nat.cast : ℕ → ℤ) '' (S : Set ℕ)ᶜ) := by
    ext z
    simp only [mem_coinNonrepresentableSet_iff, Set.mem_insert_iff, Set.mem_image,
      Set.mem_compl_iff, SetLike.mem_coe]
    refine ⟨?_, ?_⟩
    · rintro ⟨hz, hnot⟩; rcases eq_or_lt_of_le hz with rfl | hgt
      · exact Or.inl rfl
      · lift z to ℕ using (by omega : 0 ≤ z)
        exact Or.inr ⟨z,
          fun hmem ↦ hnot (natCast_mem_coinRepresentableSet_iff_mem_closure.mpr hmem), rfl⟩
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact neg_one_mem_coinNonrepresentableSet a
      · exact ⟨by omega, fun hmem ↦ hk (natCast_mem_coinRepresentableSet_iff_mem_closure.mp hmem)⟩
  rw [hdecomp, Set.finite_insert, Set.finite_image_iff Nat.cast_injective.injOn,
    ← S.isNumericalSemigroup_def, AddSubmonoid.isNumericalSemigroup_closure_iff,
    setGcd_range_eq_univ_gcd]

/-! ### 3. Generalized Frobenius number `Nat.genFrobenius` -/

/-- The **generalized Frobenius number** ($s$-Frobenius number)
`sSup {n : ℤ | denumerant a n ≤ s}`. -/
noncomputable def genFrobenius {ι : Type*} [Fintype ι] (a : ι → ℕ) (s : ℕ) : ℤ :=
  sSup {n : ℤ | denumerant a n ≤ s}

/-- Definitional expansion of `Nat.genFrobenius` as an integer supremum. -/
theorem genFrobenius_def {ι : Type*} [Fintype ι] (a : ι → ℕ) (s : ℕ) :
    genFrobenius a s = sSup {n : ℤ | denumerant a n ≤ s} := rfl

/-- The sublevel set `{n : ℤ | denumerant a n ≤ s}` is always nonempty (containing `-1`). -/
theorem nonempty_setOf_denumerant_le {ι : Type*} [Fintype ι] (a : ι → ℕ) (s : ℕ) :
    {n : ℤ | denumerant a n ≤ s}.Nonempty := ⟨-1, by simp⟩

/-- Sharpness of `2 ≤ Fintype.card ι`: `{n : ℤ | denumerant ![1] n ≤ 1}` is not bounded above. -/
theorem not_bddAbove_setOf_denumerant_le_singleton_one :
    ¬ BddAbove {n : ℤ | denumerant ![1] n ≤ 1} := by
  rintro ⟨B, hB⟩
  let m : ℕ := (max B 0).toNat + 1
  have hfin := finite_coinRepSet (a := ![1]) (fun i ↦ by fin_cases i; decide) (m : ℤ)
  have hle : denumerant ![1] (m : ℤ) ≤ 1 := by
    rw [denumerant_def, Set.ncard_le_one_iff hfin]; intro x y hx hy
    rw [mem_coinRepSet_iff, Fin.sum_univ_one] at hx hy; ext i; fin_cases i
    simp only [Matrix.cons_val_zero, Nat.cast_one, one_mul] at hx hy
    exact Nat.cast_inj.mp (hx.trans hy.symm)
  have hmB : (m : ℤ) ≤ B := hB hle; omega

/-- Sharpness of `Finset.univ.gcd a = 1`: `{n : ℤ | denumerant ![2, 4] n ≤ 0}` is not bounded
above. -/
theorem not_bddAbove_setOf_denumerant_le_two_four :
    ¬ BddAbove {n : ℤ | denumerant ![2, 4] n ≤ 0} := by
  rintro ⟨B, hB⟩
  let m : ℤ := 2 * ((max B 0).toNat : ℤ) + 1
  have hempty : coinRepSet ![2, 4] m = ∅ := by
    ext x
    simp only [mem_coinRepSet_iff, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Nat.cast_ofNat, Set.mem_empty_iff_false, iff_false]; omega
  have hmB : m ≤ B := hB (by simp [denumerant_def, hempty]); omega

/-- Reindexing generators along an equivalence preserves `Nat.genFrobenius`. -/
theorem genFrobenius_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι' ≃ ι)
    (a : ι → ℕ) (s : ℕ) : genFrobenius (a ∘ e) s = genFrobenius a s := by
  simp_rw [genFrobenius_def, denumerant_comp_equiv]

section GenFrobeniusAPI

variable {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι)
  {a : ι → ℕ} (ha : ∀ i, 0 < a i) (hgcd : Finset.univ.gcd a = 1)
include hcard ha hgcd

/-- When `2 ≤ Fintype.card ι`, `∀ i, 0 < a i`, and `Finset.univ.gcd a = 1`, the set
`{n : ℤ | denumerant a n ≤ s}` is bounded above for every `s : ℕ`. -/
theorem bddAbove_setOf_denumerant_le (s : ℕ) : BddAbove {n : ℤ | denumerant a n ≤ s} := by
  classical
  have hnt : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i₀, i₁, hne⟩ := exists_pair_ne ι
  let S : Finset ℕ := Finset.univ.image a
  have hSgcd : S.gcd id = 1 := by rw [Finset.gcd_image]; exact hgcd
  let B : ℕ := frobeniusConductor S + s * (a i₀ * a i₁)
  refine ⟨(B : ℤ), fun m hm ↦ ?_⟩
  rw [Set.mem_ofPred_eq] at hm; by_contra hlt; push Not at hlt
  lift m to ℕ using (by omega : 0 ≤ m)
  have hBm : B < m := Nat.cast_lt.mp hlt
  let M₀ : ℕ := m - s * (a i₀ * a i₁)
  have hM₀_mem : M₀ ∈ AddSubmonoid.closure (Set.range a) := by
    have hcoe : (S : Set ℕ) = Set.range a := by simp [S]
    rw [← hcoe]; exact mem_closure_of_ge_frobeniusConductor_of_gcd_eq_one hSgcd (by omega)
  obtain ⟨x₀, hx₀⟩ := natCast_mem_coinRepresentableSet_iff_mem_closure.mpr hM₀_mem
  let f : ℕ → (ι → ℕ) := fun t ↦
    Function.update (Function.update x₀ i₀ (x₀ i₀ + t * a i₁)) i₁ (x₀ i₁ + (s - t) * a i₀)
  have hf_mem : ∀ t < s + 1, f t ∈ coinRepSet a (m : ℤ) := by
    intro t ht; rw [mem_coinRepSet_iff]
    have hx₁ : Function.update x₀ i₀ (x₀ i₀ + t * a i₁) i₁ = x₀ i₁ := by simp [hne.symm]
    have hsum2 := sum_coin_update a (Function.update x₀ i₀ (x₀ i₀ + t * a i₁)) i₁ ((s - t) * a i₀)
    rw [hx₁] at hsum2; rw [hsum2, sum_coin_update, hx₀]
    have hts : t ≤ s := by omega
    have hm_decomp : m = M₀ + s * (a i₀ * a i₁) := by omega
    rw [hm_decomp]; push_cast; rw [Nat.cast_sub hts]; ring
  have hf_inj : ∀ t₁ < s + 1, ∀ t₂ < s + 1, f t₁ = f t₂ → t₁ = t₂ := fun t₁ _ t₂ _ heq ↦ by
    have hi0 := congrFun heq i₀
    simp only [f, Function.update_of_ne hne, Function.update_self] at hi0
    exact Nat.eq_of_mul_eq_mul_right (ha i₁) (Nat.add_left_cancel hi0)
  have hge := Set.le_ncard_of_inj_on_range f hf_mem hf_inj (finite_coinRepSet ha (m : ℤ))
  change s + 1 ≤ denumerant a (m : ℤ) at hge; omega

/-- `Nat.genFrobenius a s` is the greatest element of `{n : ℤ | denumerant a n ≤ s}`. -/
theorem isGreatest_genFrobenius (s : ℕ) :
    IsGreatest {n : ℤ | denumerant a n ≤ s} (genFrobenius a s) :=
  ⟨Int.csSup_mem (nonempty_setOf_denumerant_le a s) (bddAbove_setOf_denumerant_le hcard ha hgcd s),
    fun _ hx ↦ le_csSup (bddAbove_setOf_denumerant_le hcard ha hgcd s) hx⟩

/-- At `n = genFrobenius a s`, the denumerant is at most `s`. -/
theorem denumerant_genFrobenius_le (s : ℕ) : denumerant a (genFrobenius a s) ≤ s :=
  (isGreatest_genFrobenius hcard ha hgcd s).1

/-- Every integer strictly above `genFrobenius a s` has strictly more than `s` representations. -/
theorem lt_denumerant_of_genFrobenius_lt {s : ℕ} {n : ℤ} (hn : genFrobenius a s < n) :
    s < denumerant a n := by
  by_contra hle; push Not at hle
  exact not_le_of_gt hn ((isGreatest_genFrobenius hcard ha hgcd s).2 hle)

/-- Every integer `n` with `denumerant a n ≤ s` satisfies `n ≤ genFrobenius a s`. -/
theorem le_genFrobenius_of_denumerant_le {s : ℕ} {n : ℤ} (hn : denumerant a n ≤ s) :
    n ≤ genFrobenius a s := (isGreatest_genFrobenius hcard ha hgcd s).2 hn

/-- Upper-bound characterization: `genFrobenius a s ≤ N` iff `∀ n > N, s < denumerant a n`. -/
theorem genFrobenius_le_iff {s : ℕ} {N : ℤ} :
    genFrobenius a s ≤ N ↔ ∀ n > N, s < denumerant a n := by
  refine ⟨fun hle n hn ↦ lt_denumerant_of_genFrobenius_lt hcard ha hgcd (hle.trans_lt hn),
    fun hgt ↦ ?_⟩
  by_contra hlt; push Not at hlt
  exact not_lt_of_ge (denumerant_genFrobenius_le hcard ha hgcd s) (hgt _ hlt)

/-- Lower-bound characterization: `N ≤ genFrobenius a s` iff `∃ n ≥ N, denumerant a n ≤ s`. -/
theorem le_genFrobenius_iff {s : ℕ} {N : ℤ} :
    N ≤ genFrobenius a s ↔ ∃ n ≥ N, denumerant a n ≤ s :=
  ⟨fun hle ↦ ⟨genFrobenius a s, hle, denumerant_genFrobenius_le hcard ha hgcd s⟩,
    fun ⟨_, hnN, hns⟩ ↦ hnN.trans (le_genFrobenius_of_denumerant_le hcard ha hgcd hns)⟩

/-- Exact characterization: `genFrobenius a s = N` iff `denumerant a N ≤ s` and
`∀ n > N, s < denumerant a n`. -/
theorem genFrobenius_eq_iff {s : ℕ} {N : ℤ} :
    genFrobenius a s = N ↔ denumerant a N ≤ s ∧ ∀ n > N, s < denumerant a n :=
  ⟨fun h ↦ h ▸ ⟨denumerant_genFrobenius_le hcard ha hgcd s,
      fun _ hn ↦ lt_denumerant_of_genFrobenius_lt hcard ha hgcd hn⟩,
    fun ⟨hle, hgt⟩ ↦ le_antisymm ((genFrobenius_le_iff hcard ha hgcd).mpr hgt)
      (le_genFrobenius_of_denumerant_le hcard ha hgcd hle)⟩

/-- `genFrobenius a s` is always at least `-1`. -/
theorem neg_one_le_genFrobenius (s : ℕ) : -1 ≤ genFrobenius a s :=
  le_genFrobenius_of_denumerant_le hcard ha hgcd (by simp)

/-- `genFrobenius a` is monotone in the multiplicity threshold `s : ℕ`. -/
theorem genFrobenius_mono : Monotone (genFrobenius a) :=
  fun s _ hst ↦ le_genFrobenius_of_denumerant_le hcard ha hgcd
    ((denumerant_genFrobenius_le hcard ha hgcd s).trans hst)

/-- At `s = 0`, `genFrobenius a 0` is the greatest element of `Nat.coinNonrepresentableSet a`. -/
theorem isGreatest_coinNonrepresentableSet_genFrobenius_zero :
    IsGreatest (coinNonrepresentableSet a) (genFrobenius a 0) := by
  refine ⟨⟨neg_one_le_genFrobenius hcard ha hgcd 0, ?_⟩, fun n hn ↦ ?_⟩
  · rw [mem_coinRepresentableSet_iff_pos_denumerant ha]
    have h0 := denumerant_genFrobenius_le hcard ha hgcd 0; omega
  · rw [mem_coinNonrepresentableSet_iff, mem_coinRepresentableSet_iff_pos_denumerant ha] at hn
    exact le_genFrobenius_of_denumerant_le hcard ha hgcd (by omega)

/-- At `s = 0`, `genFrobenius a 0` equals `(frobeniusConductor (Finset.univ.image a) : ℤ) - 1`. -/
theorem genFrobenius_zero_eq_frobeniusConductor_sub_one :
    genFrobenius a 0 = (frobeniusConductor (Finset.univ.image a) : ℤ) - 1 := by
  let S : Finset ℕ := Finset.univ.image a
  have hSgcd : S.gcd id = 1 := by rw [Finset.gcd_image]; exact hgcd
  have hScoe : (S : Set ℕ) = Set.range a := by simp [S]
  rcases Nat.eq_zero_or_pos (frobeniusConductor S) with h0 | hpos
  · change genFrobenius a 0 = (frobeniusConductor S : ℤ) - 1
    rw [h0, Nat.cast_zero, zero_sub, genFrobenius_eq_iff hcard ha hgcd]
    refine ⟨by simp, fun n hn ↦ ?_⟩; lift n to ℕ using (by omega : 0 ≤ n)
    rw [← mem_coinRepresentableSet_iff_pos_denumerant ha,
      natCast_mem_coinRepresentableSet_iff_mem_closure, ← hScoe]
    exact (frobeniusConductor_eq_zero_iff.mp h0) n (hSgcd ▸ one_dvd n)
  · obtain ⟨_, hsub_not⟩ := sub_one_not_mem_closure_of_pos_frobeniusConductor hpos
    let N : ℕ := frobeniusConductor S - 1
    have hcast : (frobeniusConductor S : ℤ) - 1 = (N : ℤ) := by omega
    change genFrobenius a 0 = (frobeniusConductor S : ℤ) - 1
    rw [hcast, genFrobenius_eq_iff hcard ha hgcd]; refine ⟨?_, fun n hn ↦ ?_⟩
    · have hnot_rep : (N : ℤ) ∉ coinRepresentableSet a := by
        rw [natCast_mem_coinRepresentableSet_iff_mem_closure, ← hScoe]; exact hsub_not
      rw [mem_coinRepresentableSet_iff_pos_denumerant ha] at hnot_rep; omega
    · lift n to ℕ using (by omega : 0 ≤ n)
      have hlt : N < n := Nat.cast_lt.mp hn
      rw [← mem_coinRepresentableSet_iff_pos_denumerant ha,
        natCast_mem_coinRepresentableSet_iff_mem_closure, ← hScoe]
      exact mem_closure_of_ge_frobeniusConductor_of_gcd_eq_one hSgcd (by omega)

/-- At `s = 0`, `genFrobenius a 0` agrees with
`(AddSubmonoid.closure (Set.range a)).numericalFrobenius`. -/
theorem genFrobenius_zero_eq_numericalFrobenius :
    genFrobenius a 0 = (AddSubmonoid.closure (Set.range a)).numericalFrobenius := by
  let S : AddSubmonoid ℕ := AddSubmonoid.closure (Set.range a)
  have hnum : S.IsNumericalSemigroup :=
    (AddSubmonoid.isNumericalSemigroup_closure_iff (Set.range a)).mpr
      ((setGcd_range_eq_univ_gcd a).trans hgcd)
  have hcond_eq : frobeniusConductor (Finset.univ.image a) = S.numericalConductor := by
    have hSgcd : (Finset.univ.image a).gcd id = 1 := by rw [Finset.gcd_image]; exact hgcd
    have hScoe : ((Finset.univ.image a : Finset ℕ) : Set ℕ) = Set.range a := by simp
    apply le_antisymm
    · rw [frobeniusConductor_le_iff, hScoe]
      exact fun n hn _ ↦ AddSubmonoid.mem_of_numericalConductor_le hnum hn
    · rw [AddSubmonoid.numericalConductor_le_iff hnum]
      intro n hn; change n ∈ AddSubmonoid.closure (Set.range a); rw [← hScoe]
      exact mem_closure_of_ge_frobeniusConductor_of_gcd_eq_one hSgcd hn
  rw [genFrobenius_zero_eq_frobeniusConductor_sub_one hcard ha hgcd, hcond_eq]
  linarith [AddSubmonoid.numericalFrobenius_add_one S]

end GenFrobeniusAPI

/-! ### 4. Beck–Robins two-variable formula and Sylvester specialization -/

private lemma univ_gcd_pair_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    Finset.univ.gcd ![a, b] = 1 := by
  apply Nat.dvd_one.mp; rw [← hcop.gcd_eq_one]
  exact Nat.dvd_gcd (Finset.gcd_dvd (s := Finset.univ) (f := ![a, b]) (Finset.mem_univ 0))
    (Finset.gcd_dvd (s := Finset.univ) (f := ![a, b]) (Finset.mem_univ 1))

private lemma image_univ_pair (a b : ℕ) : Finset.univ.image ![a, b] = ({a, b} : Finset ℕ) := by
  ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Finset.mem_insert,
    Finset.mem_singleton]; tauto

private lemma denumerant_pair_add_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b)
    {m : ℤ} (hm : -(a : ℤ) - b < m) :
    denumerant ![a, b] (m + (a : ℤ) * b) = denumerant ![a, b] m + 1 := by
  let N : ℤ := m + (a : ℤ) * b
  have ha_pos : ∀ i : Fin 2, 0 < ![a, b] i := fun i ↦ by fin_cases i <;> assumption
  have hfinN := finite_coinRepSet ha_pos N
  let S_lt : Set (Fin 2 → ℕ) := {x ∈ coinRepSet ![a, b] N | x 0 < b}
  let S_ge : Set (Fin 2 → ℕ) := {x ∈ coinRepSet ![a, b] N | b ≤ x 0}
  have hunion : coinRepSet ![a, b] N = S_ge ∪ S_lt := by
    ext x; simp only [S_ge, S_lt, Set.mem_union, Set.mem_sep_iff]
    exact ⟨fun hx ↦ (le_or_gt b (x 0)).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint S_ge S_lt := Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.2
  have hSge_card : S_ge.ncard = denumerant ![a, b] m := by
    rw [denumerant_def]; refine Set.BijOn.ncard_eq (f := fun x ↦ ![x 0 - b, x 1]) ⟨?_, ?_, ?_⟩
    · rintro x ⟨hx, hbx⟩; rw [mem_coinRepSet_iff, Fin.sum_univ_two] at hx ⊢
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hx ⊢
      rw [Nat.cast_sub hbx]; dsimp only [N] at hx; linarith
    · rintro x₁ ⟨_, hbx₁⟩ x₂ ⟨_, hbx₂⟩ heq
      have h0 := congrFun heq 0; have h1 := congrFun heq 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
      ext i; fin_cases i
      · change x₁ 0 = x₂ 0; omega
      · exact h1
    · intro y hy
      refine ⟨![y 0 + b, y 1], ⟨?_, by simp⟩, funext fun i ↦ by fin_cases i <;> simp⟩
      rw [mem_coinRepSet_iff, Fin.sum_univ_two] at hy ⊢
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Nat.cast_add] at hy ⊢; dsimp only [N]; linarith
  have hN_ge : (((a - 1) * (b - 1) : ℕ) : ℤ) ≤ N := by
    have ha1 : 1 ≤ a := ha; have hb1 : 1 ≤ b := hb
    push_cast [ha1, hb1]; dsimp only [N]; linarith
  have hN0 : 0 ≤ N := le_trans (Nat.cast_nonneg _) hN_ge
  have hSlt_nonempty : S_lt.Nonempty := by
    have hcond : frobeniusConductor ({a, b} : Finset ℕ) ≤ N.toNat := by
      rw [frobeniusConductor_pair ha hb hcop]
      exact Nat.cast_le.mp (by rwa [Int.toNat_of_nonneg hN0])
    have hgcd_pair : ({a, b} : Finset ℕ).gcd id = 1 := by
      rw [← image_univ_pair, Finset.gcd_image]; exact univ_gcd_pair_of_coprime hcop
    have hmem_cl : N.toNat ∈ AddSubmonoid.closure (Set.range ![a, b]) := by
      have hcoe : (({a, b} : Finset ℕ) : Set ℕ) = Set.range ![a, b] := by
        rw [← image_univ_pair]; simp
      rw [← hcoe]; exact mem_closure_of_ge_frobeniusConductor_of_gcd_eq_one hgcd_pair hcond
    obtain ⟨z, hz⟩ := natCast_mem_coinRepresentableSet_iff_mem_closure.mpr hmem_cl
    rw [Int.toNat_of_nonneg hN0, Fin.sum_univ_two] at hz
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hz
    refine ⟨![z 0 % b, z 1 + a * (z 0 / b)], ⟨?_, Nat.mod_lt _ hb⟩⟩
    rw [mem_coinRepSet_iff, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.cast_add,
      Nat.cast_mul]
    have hdivmod : ((b * (z 0 / b) + z 0 % b : ℕ) : ℤ) = (z 0 : ℤ) :=
      congrArg Nat.cast (Nat.div_add_mod (z 0) b)
    rw [Nat.cast_add, Nat.cast_mul] at hdivmod; linarith [congrArg ((a : ℤ) * ·) hdivmod]
  have hSlt_sub : ∀ x ∈ S_lt, ∀ y ∈ S_lt, x = y := by
    rintro x ⟨hx, hxb⟩ y ⟨hy, hyb⟩
    rw [mem_coinRepSet_iff, Fin.sum_univ_two] at hx hy
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hx hy
    have hdvd_diff : (b : ℤ) ∣ (x 0 : ℤ) - (y 0 : ℤ) :=
      (isCoprime_intCast hcop.symm).dvd_of_dvd_mul_left ⟨(y 1 : ℤ) - (x 1 : ℤ), by linarith⟩
    have hx0 : x 0 = y 0 := eq_of_dvd_sub_of_lt hxb hyb hdvd_diff
    have hmul1 : (b : ℤ) * (x 1 : ℤ) = (b : ℤ) * (y 1 : ℤ) := by rw [hx0] at hx; linarith
    have hx1 : x 1 = y 1 := Nat.cast_inj.mp (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hb.ne') hmul1)
    ext i; fin_cases i
    · exact hx0
    · exact hx1
  obtain ⟨w, hw⟩ := hSlt_nonempty
  have hSlt_eq : S_lt = {w} :=
    Set.Subset.antisymm (fun x hx ↦ Set.mem_singleton_iff.mpr (hSlt_sub x hx w hw))
      (Set.singleton_subset_iff.mpr hw)
  rw [denumerant_def, hunion, Set.ncard_union_eq hdisj (hfinN.subset (Set.sep_subset _ _))
    (hfinN.subset (Set.sep_subset _ _)), hSge_card, hSlt_eq, Set.ncard_singleton]

private lemma denumerant_pair_add_nat_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) {m : ℤ} (hm : -(a : ℤ) - b < m) :
    ∀ t : ℕ, denumerant ![a, b] (m + (t : ℤ) * ((a : ℤ) * b)) = denumerant ![a, b] m + t
  | 0 => by simp
  | t + 1 => by
    have hrew : m + ((t + 1 : ℕ) : ℤ) * ((a : ℤ) * b) =
        (m + (t : ℤ) * ((a : ℤ) * b)) + (a : ℤ) * b := by push_cast; ring
    have hgt : -(a : ℤ) - b < m + (t : ℤ) * ((a : ℤ) * b) := by
      have hnonneg : (0 : ℤ) ≤ (t : ℤ) * ((a : ℤ) * b) := by positivity
      linarith
    rw [hrew, denumerant_pair_add_mul ha hb hcop hgt,
      denumerant_pair_add_nat_mul ha hb hcop hm t, add_assoc]

section Pair

variable {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b)
include ha hb hcop

/-- **Sylvester's classical Frobenius formula**: `genFrobenius ![a, b] 0 = a * b - a - b`. -/
theorem genFrobenius_pair_zero : genFrobenius ![a, b] 0 = (a : ℤ) * b - a - b := by
  have hcard : 2 ≤ Fintype.card (Fin 2) := by simp
  have ha_pos : ∀ i : Fin 2, 0 < ![a, b] i := fun i ↦ by fin_cases i <;> assumption
  rw [genFrobenius_zero_eq_frobeniusConductor_sub_one hcard ha_pos (univ_gcd_pair_of_coprime hcop),
    image_univ_pair, frobeniusConductor_pair ha hb hcop]
  have ha1 : 1 ≤ a := ha; have hb1 : 1 ≤ b := hb; push_cast [ha1, hb1]; ring

/-- **Beck–Robins denumerant formula at the $s$-Frobenius value**: for positive coprime `a, b`,
`denumerant ![a, b] ((s + 1) * a * b - a - b) = s`. -/
theorem denumerant_pair_formula (s : ℕ) :
    denumerant ![a, b] (((s : ℤ) + 1) * a * b - a - b) = s := by
  induction s with
  | zero =>
    have hcard : 2 ≤ Fintype.card (Fin 2) := by simp
    have ha_pos : ∀ i : Fin 2, 0 < ![a, b] i := fun i ↦ by fin_cases i <;> assumption
    have h0 : (((0 : ℕ) : ℤ) + 1) * a * b - a - b = genFrobenius ![a, b] 0 := by
      rw [genFrobenius_pair_zero ha hb hcop]; ring
    rw [h0]
    exact Nat.le_zero.mp (denumerant_genFrobenius_le hcard ha_pos (univ_gcd_pair_of_coprime hcop) 0)
  | succ s ih =>
    have hstep : (((s + 1 : ℕ) : ℤ) + 1) * a * b - a - b =
        (((s : ℤ) + 1) * a * b - a - b) + (a : ℤ) * b := by push_cast; ring
    have hm_gt : -(a : ℤ) - b < ((s : ℤ) + 1) * a * b - a - b := by
      have haz : (0 : ℤ) < a := mod_cast ha; have hbz : (0 : ℤ) < b := mod_cast hb
      have hpos : (0 : ℤ) < ((s : ℤ) + 1) * (a : ℤ) * (b : ℤ) := by positivity
      linarith
    rw [hstep, denumerant_pair_add_mul ha hb hcop hm_gt, ih]

/-- **Beck–Robins two-variable generalized Frobenius theorem**: for positive coprime natural
numbers `a` and `b`, `genFrobenius ![a, b] s = (s + 1) * a * b - a - b`. -/
theorem genFrobenius_pair (s : ℕ) :
    genFrobenius ![a, b] s = ((s : ℤ) + 1) * a * b - a - b := by
  have hcard : 2 ≤ Fintype.card (Fin 2) := by simp
  have ha_pos : ∀ i : Fin 2, 0 < ![a, b] i := fun i ↦ by fin_cases i <;> assumption
  rw [genFrobenius_eq_iff hcard ha_pos (univ_gcd_pair_of_coprime hcop)]
  refine ⟨(denumerant_pair_formula ha hb hcop s).le, fun n hn ↦ ?_⟩
  let m₀ : ℤ := n - ((s + 1 : ℕ) : ℤ) * ((a : ℤ) * b)
  have hm₀_gt : -(a : ℤ) - b < m₀ := by dsimp only [m₀]; push_cast; linarith
  have hn_eq : n = m₀ + ((s + 1 : ℕ) : ℤ) * ((a : ℤ) * b) := by dsimp only [m₀]; ring
  rw [hn_eq, denumerant_pair_add_nat_mul ha hb hcop hm₀_gt (s + 1)]; omega

/-- For positive coprime `a` and `b`, `denumerant ![a, b] (genFrobenius ![a, b] s) = s`. -/
theorem denumerant_pair_genFrobenius (s : ℕ) :
    denumerant ![a, b] (genFrobenius ![a, b] s) = s := by
  rw [genFrobenius_pair ha hb hcop s, denumerant_pair_formula ha hb hcop s]

end Pair

/-! ### 5. Beck–Kifer gcd-reduction theorem -/

/-- The greatest common divisor of the tail coordinates `{i : Fin k | i.val ≠ 0}` of `a`. -/
def tailGcd {k : ℕ} (a : Fin k → ℕ) : ℕ := (Finset.univ.filter fun i : Fin k ↦ i.val ≠ 0).gcd a

/-- Definitional expansion of `Nat.tailGcd`. -/
theorem tailGcd_def {k : ℕ} (a : Fin k → ℕ) :
    tailGcd a = (Finset.univ.filter fun i : Fin k ↦ i.val ≠ 0).gcd a := rfl

/-- The tuple keeping `a 0` unchanged and dividing every tail entry `a i` (`i ≠ 0`) by
`Nat.tailGcd a`. -/
def reduceTailGcd {k : ℕ} (a : Fin k → ℕ) (i : Fin k) : ℕ :=
  if i.val = 0 then a i else a i / tailGcd a

/-- Definitional expansion of `Nat.reduceTailGcd`. -/
theorem reduceTailGcd_def {k : ℕ} (a : Fin k → ℕ) (i : Fin k) :
    reduceTailGcd a i = if i.val = 0 then a i else a i / tailGcd a := rfl

/-- On a 3-tuple `![a₁, a₂, a₃]`, `Nat.tailGcd` evaluates to `Nat.gcd a₂ a₃`. -/
@[simp, grind =]
theorem tailGcd_vecThree (a₁ a₂ a₃ : ℕ) : tailGcd ![a₁, a₂, a₃] = Nat.gcd a₂ a₃ := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd
      (Finset.gcd_dvd (f := ![a₁, a₂, a₃]) (Finset.mem_filter.mpr ⟨Finset.mem_univ 1, by decide⟩))
      (Finset.gcd_dvd (f := ![a₁, a₂, a₃]) (Finset.mem_filter.mpr ⟨Finset.mem_univ 2, by decide⟩))
  · refine Finset.dvd_gcd fun i hi ↦ ?_
    rw [Finset.mem_filter] at hi; fin_cases i
    · exact absurd rfl hi.2
    · exact Nat.gcd_dvd_left a₂ a₃
    · exact Nat.gcd_dvd_right a₂ a₃

/-- On a 3-tuple `![a₁, a₂, a₃]`, `Nat.reduceTailGcd` evaluates to
`![a₁, a₂ / Nat.gcd a₂ a₃, a₃ / Nat.gcd a₂ a₃]`. -/
@[simp, grind =]
theorem reduceTailGcd_vecThree (a₁ a₂ a₃ : ℕ) :
    reduceTailGcd ![a₁, a₂, a₃] = ![a₁, a₂ / Nat.gcd a₂ a₃, a₃ / Nat.gcd a₂ a₃] := by
  ext i; fin_cases i <;> simp [reduceTailGcd_def, tailGcd_vecThree]

private lemma tailGcd_dvd_of_ne_zero {k : ℕ} (a : Fin k → ℕ) {i : Fin k} (hi : i.val ≠ 0) :
    tailGcd a ∣ a i := Finset.gcd_dvd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

/-- When `2 ≤ k` and every coordinate of `a : Fin k → ℕ` is positive, `0 < tailGcd a`. -/
theorem tailGcd_pos {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ} (ha : ∀ i, 0 < a i) : 0 < tailGcd a :=
  Nat.pos_of_dvd_of_pos (tailGcd_dvd_of_ne_zero a (i := ⟨1, by omega⟩) (by simp))
    (ha ⟨1, by omega⟩)

/-- When `2 ≤ k` and `Finset.univ.gcd a = 1`, `a ⟨0, _⟩` is coprime to `tailGcd a`. -/
theorem coprime_zero_tailGcd {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ}
    (hgcd : Finset.univ.gcd a = 1) : Nat.Coprime (a ⟨0, by omega⟩) (tailGcd a) := by
  rw [Nat.coprime_iff_gcd_eq_one]; apply Nat.dvd_one.mp; rw [← hgcd]
  refine Finset.dvd_gcd fun i _ ↦ ?_
  by_cases hi : i.val = 0
  · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi; rw [hi0]; exact Nat.gcd_dvd_left _ _
  · exact dvd_trans (Nat.gcd_dvd_right _ _) (tailGcd_dvd_of_ne_zero a hi)

/-- Positivity of `a : Fin k → ℕ` is preserved by `Nat.reduceTailGcd`. -/
theorem reduceTailGcd_pos {k : ℕ} {a : Fin k → ℕ} (ha : ∀ i, 0 < a i) :
    ∀ i, 0 < reduceTailGcd a i := fun i ↦ by
  rw [reduceTailGcd_def]; split_ifs with hi
  · exact ha i
  · have hdvd := tailGcd_dvd_of_ne_zero a hi
    exact Nat.div_pos (Nat.le_of_dvd (ha i) hdvd) (Nat.pos_of_dvd_of_pos hdvd (ha i))

/-- Unit global gcd `Finset.univ.gcd a = 1` is preserved by `Nat.reduceTailGcd`. -/
theorem gcd_reduceTailGcd {k : ℕ} {a : Fin k → ℕ} (hgcd : Finset.univ.gcd a = 1) :
    Finset.univ.gcd (reduceTailGcd a) = 1 := by
  apply Nat.dvd_one.mp; rw [← hgcd]; refine Finset.dvd_gcd fun i _ ↦ ?_
  have hdvd_red : Finset.univ.gcd (reduceTailGcd a) ∣ reduceTailGcd a i :=
    Finset.gcd_dvd (Finset.mem_univ i)
  rw [reduceTailGcd_def] at hdvd_red; by_cases hi : i.val = 0
  · simpa [hi] using hdvd_red
  · simp only [hi, ↓reduceIte] at hdvd_red
    rw [← Nat.mul_div_cancel' (tailGcd_dvd_of_ne_zero a hi)]
    exact dvd_mul_of_dvd_right hdvd_red (tailGcd a)

/-- **Beck–Kifer denumerant reduction identity**: for `2 ≤ k`, `Finset.univ.gcd a = 1`, every
`m : ℤ`, and every remainder `r < tailGcd a`,
`denumerant a (tailGcd a * m + a 0 * r) = denumerant (reduceTailGcd a) m`. -/
theorem denumerant_tailGcd_mul_add {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ}
    (hgcd : Finset.univ.gcd a = 1) (m : ℤ) {r : ℕ} (hr : r < tailGcd a) :
    denumerant a ((tailGcd a : ℤ) * m + (a ⟨0, by omega⟩ : ℤ) * r) =
      denumerant (reduceTailGcd a) m := by
  let d : ℕ := tailGcd a
  let i₀ : Fin k := ⟨0, by omega⟩
  have hd_pos : 0 < d := Nat.zero_lt_of_lt hr
  have hcop : Nat.Coprime (a i₀) d := coprime_zero_tailGcd hk hgcd
  let Φ : (Fin k → ℕ) → (Fin k → ℕ) := fun y i ↦ if i.val = 0 then d * y i + r else y i
  have hsum_Φ : ∀ y : Fin k → ℕ, ∑ i : Fin k, (a i : ℤ) * (Φ y i : ℤ) =
      (d : ℤ) * (∑ i : Fin k, (reduceTailGcd a i : ℤ) * (y i : ℤ)) + (a i₀ : ℤ) * (r : ℤ) := by
    intro y
    have hpt : ∀ i : Fin k, (a i : ℤ) * (Φ y i : ℤ) =
        (d : ℤ) * ((reduceTailGcd a i : ℤ) * (y i : ℤ)) +
          if i = i₀ then (a i₀ : ℤ) * (r : ℤ) else 0 := fun i ↦ by
      by_cases hi : i.val = 0
      · have hi0 : i = i₀ := Fin.ext hi
        subst hi0; simp only [Φ, reduceTailGcd_def, i₀, ↓reduceIte]; push_cast; ring
      · have hne : i ≠ i₀ := fun h ↦ hi (by simp [h, i₀])
        have hmul : d * (a i / d) = a i := Nat.mul_div_cancel' (tailGcd_dvd_of_ne_zero a hi)
        simp only [Φ, reduceTailGcd_def, hi, hne, ↓reduceIte, add_zero]
        calc
          (a i : ℤ) * (y i : ℤ) = ((d * (a i / d) : ℕ) : ℤ) * (y i : ℤ) := by rw [hmul]
          _ = (d : ℤ) * (((a i / d : ℕ) : ℤ) * (y i : ℤ)) := by push_cast; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']; simp
  rw [denumerant_def, denumerant_def]; symm
  refine Set.BijOn.ncard_eq (f := Φ) ⟨fun y hy ↦ ?_, fun y₁ _ y₂ _ heq ↦ ?_, fun x hx ↦ ?_⟩
  · rw [mem_coinRepSet_iff] at hy ⊢; rw [hsum_Φ y, hy]
  · ext i; have hi_eq := congrFun heq i; by_cases hi : i.val = 0
    · simp only [Φ, hi, ↓reduceIte] at hi_eq
      exact Nat.eq_of_mul_eq_mul_left hd_pos (Nat.add_right_cancel hi_eq)
    · simpa [Φ, hi] using hi_eq
  · rw [mem_coinRepSet_iff] at hx
    have hsplit := (Finset.add_sum_erase Finset.univ (fun i ↦ (a i : ℤ) * (x i : ℤ))
      (Finset.mem_univ i₀)).symm
    have hdvd_tail : (d : ℤ) ∣ ∑ i ∈ Finset.univ.erase i₀, (a i : ℤ) * (x i : ℤ) :=
      Finset.dvd_sum fun i hi ↦ dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr
        (tailGcd_dvd_of_ne_zero a fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0))) _
    obtain ⟨t, ht⟩ := hdvd_tail
    have hdvd_diff : (d : ℤ) ∣ (x i₀ : ℤ) - (r : ℤ) :=
      (isCoprime_intCast hcop.symm).dvd_of_dvd_mul_left ⟨m - t, by linarith⟩
    have hdivmod_z : (d : ℤ) * (x i₀ / d : ℕ) + (x i₀ % d : ℕ) = (x i₀ : ℤ) := by
      exact_mod_cast Nat.div_add_mod (x i₀) d
    obtain ⟨q, hq⟩ := hdvd_diff
    have hdvd_mod : (d : ℤ) ∣ ((x i₀ % d : ℕ) : ℤ) - (r : ℤ) := ⟨q - (x i₀ / d : ℕ), by linarith⟩
    have hmod_eq : x i₀ % d = r := eq_of_dvd_sub_of_lt (Nat.mod_lt _ hd_pos) hr hdvd_mod
    let y : Fin k → ℕ := fun i ↦ if i.val = 0 then x i / d else x i
    have hΦy : Φ y = x := by
      ext i; by_cases hi : i.val = 0
      · have hi0 : i = i₀ := Fin.ext hi; subst hi0; simp only [Φ, y, i₀, ↓reduceIte]
        change d * (x i₀ / d) + r = x i₀; rw [← hmod_eq, Nat.div_add_mod]
      · simp [Φ, y, hi]
    refine ⟨y, ?_, hΦy⟩; rw [mem_coinRepSet_iff]
    have hx' : (d : ℤ) * (∑ i : Fin k, (reduceTailGcd a i : ℤ) * (y i : ℤ)) +
        (a i₀ : ℤ) * (r : ℤ) = (d : ℤ) * m + (a i₀ : ℤ) * (r : ℤ) := by
      rw [← hsum_Φ y, hΦy]; exact hx
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd_pos.ne') (by linarith)

/-- **Beck–Kifer greatest-common-divisor reduction theorem**: for `2 ≤ k`, positive coordinates
`a : Fin k → ℕ`, and `Finset.univ.gcd a = 1`,
`genFrobenius a s = tailGcd a * genFrobenius (reduceTailGcd a) s + a 0 * (tailGcd a - 1)`. -/
theorem genFrobenius_eq_mul_reduceTailGcd {k : ℕ} (hk : 2 ≤ k) {a : Fin k → ℕ}
    (ha : ∀ i, 0 < a i) (hgcd : Finset.univ.gcd a = 1) (s : ℕ) :
    genFrobenius a s = (tailGcd a : ℤ) * genFrobenius (reduceTailGcd a) s +
      (a ⟨0, by omega⟩ : ℤ) * ((tailGcd a : ℤ) - 1) := by
  have hcard : 2 ≤ Fintype.card (Fin k) := by simpa using hk
  let d : ℕ := tailGcd a; let i₀ : Fin k := ⟨0, by omega⟩
  have hd_pos : 0 < d := tailGcd_pos hk ha
  have ha' := reduceTailGcd_pos ha; have hgcd' := gcd_reduceTailGcd hgcd
  let g' : ℤ := genFrobenius (reduceTailGcd a) s
  rw [genFrobenius_eq_iff hcard ha hgcd]; refine ⟨?_, fun n hn ↦ ?_⟩
  · have hd_sub : ((d : ℤ) - 1) = ((d - 1 : ℕ) : ℤ) := by omega
    rw [hd_sub, denumerant_tailGcd_mul_add hk hgcd g' (Nat.sub_lt hd_pos Nat.zero_lt_one)]
    exact denumerant_genFrobenius_le hcard ha' hgcd' s
  · obtain ⟨u, v, huv⟩ := isCoprime_intCast (coprime_zero_tailGcd hk hgcd)
    have hd_zpos : (0 : ℤ) < (d : ℤ) := mod_cast hd_pos
    let rz : ℤ := (n * u) % (d : ℤ); let r : ℕ := rz.toNat
    have hr_cast : (r : ℤ) = rz := Int.toNat_of_nonneg (Int.emod_nonneg _ hd_zpos.ne')
    have hr_lt : r < d := Nat.cast_lt.mp (hr_cast.trans_lt (Int.emod_lt_of_pos _ hd_zpos))
    let m : ℤ := n * v + (a i₀ : ℤ) * ((n * u) / (d : ℤ))
    have hn_decomp : n = (d : ℤ) * m + (a i₀ : ℤ) * (r : ℤ) := by
      have hdivmod : (d : ℤ) * ((n * u) / (d : ℤ)) + rz = n * u := Int.mul_ediv_add_emod (n * u) d
      have h1 : n * (u * (a i₀ : ℤ) + v * (d : ℤ)) = n * 1 := congrArg (n * ·) huv
      have h2 := congrArg ((a i₀ : ℤ) * ·) hdivmod; dsimp only [m] at h2 ⊢; rw [hr_cast]; linarith
    have hm_gt : g' < m := by
      have hr_le : (r : ℤ) ≤ (d : ℤ) - 1 := by omega
      have ha0_pos : (0 : ℤ) < (a i₀ : ℤ) := mod_cast ha i₀
      have hle := mul_nonpos_of_nonneg_of_nonpos ha0_pos.le (by linarith : (r : ℤ) - (d - 1) ≤ 0)
      nlinarith [show (d : ℤ) * (g' - m) < 0 by linarith]
    rw [hn_decomp, denumerant_tailGcd_mul_add hk hgcd m hr_lt]
    exact lt_denumerant_of_genFrobenius_lt hcard ha' hgcd' hm_gt

end Nat
