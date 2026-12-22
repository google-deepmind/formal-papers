module

public import PaperLib.Combinatorics.Additive.ModularWeights
public import PaperLib.FieldTheory.IndexThreeSubgroup
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Cauchy–Davenport Sumsets and Weighted Zero-Sums over Prime-Power Modular Rings

This module develops prime and prime-power weighted zero-sum theorems for unit-power weight sets
`ZMod.unitPowSet (p ^ r) j` (`j = 1, 2, 3`):

- **Iterated Cauchy–Davenport sumsets in `ZMod p`**:
  three-set (`X + Y + W`) and four-set (`X₁ + X₂ + X₃ + X₄`) cardinality lower bounds and
  full-coverage criteria (`ZMod.three_add_card_ge_of_prime`,
  `ZMod.three_add_eq_univ_of_card_le`, `ZMod.three_add_set_eq_univ_or_ncard_ge`,
  `ZMod.four_add_eq_univ_of_card_le`).
- **Hensel unit-power lifting and generic `m`-unit completion**:
  `ZMod.isUnit_iff_not_dvd_val_of_primePow`, `ZMod.isUnit_iff_val_coprime_of_primePow`,
  `ZMod.le_natCard_isUnit_of_le_countP_not_dvd`,
  `ZMod.le_natCard_isUnit_map_castHom_of_le_countP_not_dvd`,
  `ZMod.exists_pow_eq_primePow_of_prime`, and
  `ZMod.isWeightedZeroSum_unitPowSet_primePow_of_prime_solver`.
- **Prime-power weighted zero-sum theorems**:
  - Griffiths (`j = 1`, odd prime `p`, `≥ 2` unit terms):
    `ZMod.isWeightedZeroSum_unitPowSet_one_of_primePow`,
    `ZMod.isWeightedZeroSum_unitPowSet_one_of_primePow_coprime`.
  - Chintamani–Moriya (`j = 2`, prime `p ≥ 7`, `≥ 3` unit terms):
    `ZMod.isWeightedZeroSum_unitPowSet_two_of_primePow`.
  - Sarkar (`j = 3`, prime `p ≡ 1 [MOD 3]`):
    `ZMod.isWeightedZeroSum_unitPowSet_three_of_primePow_ne_seven_thirteen` (`p ≠ 7, 13`, `≥ 3`
    units via Leep–Shapiro index-`3` sumsets and Hensel lifting),
    `ZMod.isWeightedZeroSum_unitPowSet_three_of_prime` (`r = 1`),
    `ZMod.isWeightedZeroSum_unitPowSet_three_of_primePow` (`p ≥ 13`, `≥ 4` units via 4-fold
    Cauchy–Davenport and Hensel lifting), and
    `ZMod.isWeightedZeroSum_unitPowSet_three_of_primePow_ne_three_seven`.
- **Sharpness & non-vacuity witnesses**:
  sharpness counterexamples at `p = 2, 3, 5, 7, 13` and `9`, together with positive prime-power
  witnesses at `3^2`, `7^2`, `13^2`, and `19`.

## References

* Santanu Mondal, Krishnendu Paul, Shameek Paul, *On a different weighted zero-sum constant*,
  arXiv:2110.02539 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Pointwise

namespace ZMod

/-! ### 1. Iterated Cauchy–Davenport Sumsets in `ZMod p` -/

section CauchyDavenport

private lemma add_univ_right {α : Type*} [AddGroup α] [DecidableEq α] [Fintype α]
    {W : Finset α} (hW : W.Nonempty) : Finset.univ + W = Finset.univ := by
  ext z
  simp only [Finset.mem_univ, iff_true]
  rcases hW with ⟨w, hw⟩
  exact Finset.mem_add.mpr ⟨z - w, Finset.mem_univ _, w, hw, sub_add_cancel z w⟩

/-- **Three-set Cauchy–Davenport theorem**: for a prime `p` and nonempty subsets
`X, Y, W ⊆ ZMod p`, either `(X + Y + W : Set (ZMod p)) = Set.univ` or
`|X| + |Y| + |W| - 2 ≤ |X + Y + W|`. -/
theorem three_add_card_ge_of_prime {p : ℕ} (hp : p.Prime) {X Y W : Finset (ZMod p)}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hW : W.Nonempty) :
    ((X + Y + W : Finset (ZMod p)) : Set (ZMod p)) = Set.univ ∨
      X.card + Y.card + W.card - 2 ≤ (X + Y + W).card := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have h1 := ZMod.cauchy_davenport hp hX hY
  have hXY : (X + Y).Nonempty := hX.add hY
  have h2 := ZMod.cauchy_davenport hp hXY hW
  have hXpos : 1 ≤ X.card := hX.card_pos
  have hYpos : 1 ≤ Y.card := hY.card_pos
  have hWpos : 1 ≤ W.card := hW.card_pos
  rcases le_or_gt p (X.card + Y.card - 1) with hp1 | hp1
  · left
    have hcard : p ≤ (X + Y).card := by simpa [min_eq_left hp1] using h1
    have hle : (X + Y).card ≤ Fintype.card (ZMod p) := Finset.card_le_univ _
    rw [ZMod.card] at hle
    have hXY_univ : X + Y = Finset.univ := Finset.eq_univ_of_card _ (by rw [ZMod.card]; omega)
    rw [Finset.coe_eq_univ, hXY_univ]
    exact add_univ_right hW
  · have hXY_card : X.card + Y.card - 1 ≤ (X + Y).card := by
      simpa [min_eq_right hp1.le] using h1
    rcases le_or_gt p ((X + Y).card + W.card - 1) with hp2 | hp2
    · left
      have hcard : p ≤ (X + Y + W).card := by simpa [min_eq_left hp2] using h2
      have hle : (X + Y + W).card ≤ Fintype.card (ZMod p) := Finset.card_le_univ _
      rw [ZMod.card] at hle
      exact Finset.coe_eq_univ.mpr (Finset.eq_univ_of_card _ (by rw [ZMod.card]; omega))
    · right
      have hXYW_card : (X + Y).card + W.card - 1 ≤ (X + Y + W).card := by
        simpa [min_eq_right hp2.le] using h2
      omega

/-- **Three-set full-coverage criterion**: if `p` is prime and nonempty `X, Y, W : Finset (ZMod p)`
satisfy `p + 2 ≤ X.card + Y.card + W.card`, then `(X + Y + W : Set (ZMod p)) = Set.univ`. -/
theorem three_add_eq_univ_of_card_le {p : ℕ} (hp : p.Prime) {X Y W : Finset (ZMod p)}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hW : W.Nonempty)
    (hcard : p + 2 ≤ X.card + Y.card + W.card) :
    ((X + Y + W : Finset (ZMod p)) : Set (ZMod p)) = Set.univ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rcases three_add_card_ge_of_prime hp hX hY hW with h | h
  · exact h
  · have hle : (X + Y + W).card ≤ Fintype.card (ZMod p) := Finset.card_le_univ _
    rw [ZMod.card] at hle
    exact Finset.coe_eq_univ.mpr (Finset.eq_univ_of_card _ (by rw [ZMod.card]; omega))

/-- **Set-level three-set Cauchy–Davenport theorem**: for a prime `p` and nonempty subsets
`X, Y, W ⊆ ZMod p`, either `X + Y + W = Set.univ` or
`X.ncard + Y.ncard + W.ncard - 2 ≤ (X + Y + W).ncard`. -/
theorem three_add_set_eq_univ_or_ncard_ge {p : ℕ} (hp : p.Prime) {X Y W : Set (ZMod p)}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hW : W.Nonempty) :
    X + Y + W = Set.univ ∨ X.ncard + Y.ncard + W.ncard - 2 ≤ (X + Y + W).ncard := by
  have : NeZero p := ⟨hp.ne_zero⟩
  classical
  let Xf : Finset (ZMod p) := X.toFinset
  let Yf : Finset (ZMod p) := Y.toFinset
  let Wf : Finset (ZMod p) := W.toFinset
  have hXf : Xf.Nonempty := Set.toFinset_nonempty.mpr hX
  have hYf : Yf.Nonempty := Set.toFinset_nonempty.mpr hY
  have hWf : Wf.Nonempty := Set.toFinset_nonempty.mpr hW
  have hsum : ((Xf + Yf + Wf : Finset (ZMod p)) : Set (ZMod p)) = X + Y + W := by
    simp [Xf, Yf, Wf]
  rcases three_add_card_ge_of_prime hp hXf hYf hWf with huniv | hcard
  · left
    rwa [← hsum]
  · right
    rw [← hsum, Set.ncard_coe_finset]
    simpa [Xf, Yf, Wf, Set.ncard_eq_toFinset_card'] using hcard

/-- **Four-set full-coverage criterion**: if `p` is prime and nonempty
`X₁, X₂, X₃, X₄ : Finset (ZMod p)` satisfy `p + 3 ≤ X₁.card + X₂.card + X₃.card + X₄.card`,
then `(X₁ + X₂ + X₃ + X₄ : Set (ZMod p)) = Set.univ`. -/
theorem four_add_eq_univ_of_card_le {p : ℕ} (hp : p.Prime) {X₁ X₂ X₃ X₄ : Finset (ZMod p)}
    (hX₁ : X₁.Nonempty) (hX₂ : X₂.Nonempty) (hX₃ : X₃.Nonempty) (hX₄ : X₄.Nonempty)
    (hcard : p + 3 ≤ X₁.card + X₂.card + X₃.card + X₄.card) :
    ((X₁ + X₂ + X₃ + X₄ : Finset (ZMod p)) : Set (ZMod p)) = Set.univ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hX₁₂₃ : (X₁ + X₂ + X₃).Nonempty := (hX₁.add hX₂).add hX₃
  have h1 := ZMod.cauchy_davenport hp hX₁₂₃ hX₄
  have h4pos : 1 ≤ X₄.card := hX₄.card_pos
  rcases three_add_card_ge_of_prime hp hX₁ hX₂ hX₃ with huniv | h123
  · rw [Finset.coe_eq_univ] at huniv ⊢
    rw [huniv, add_univ_right hX₄]
  · have hmin : p ≤ min p ((X₁ + X₂ + X₃).card + X₄.card - 1) := by
      refine le_min (le_refl p) ?_
      omega
    have hle : (X₁ + X₂ + X₃ + X₄).card ≤ Fintype.card (ZMod p) := Finset.card_le_univ _
    rw [ZMod.card] at hle
    exact Finset.coe_eq_univ.mpr
      (Finset.eq_univ_of_card _ (by rw [ZMod.card]; have := hmin.trans h1; omega))

end CauchyDavenport

/-! ### 2. Hensel Unit-Power Lifting and Generic `m`-Unit Completion -/

section HenselAndCompletion

/-- For a prime `p` and `1 ≤ r`, an element `x : ZMod (p ^ r)` is a unit if and only if
`¬ p ∣ x.val`. -/
theorem isUnit_iff_not_dvd_val_of_primePow {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    (x : ZMod (p ^ r)) : IsUnit x ↔ ¬ p ∣ x.val := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  exact ZMod.isUnit_natCast_iff_not_dvd_pow hp hr

/-- For a prime `p` and `1 ≤ r`, an element `x : ZMod (p ^ r)` is a unit if and only if
`x.val.Coprime p`. -/
theorem isUnit_iff_val_coprime_of_primePow {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    (x : ZMod (p ^ r)) : IsUnit x ↔ x.val.Coprime p := by
  rw [isUnit_iff_not_dvd_val_of_primePow hp hr, Nat.coprime_comm, ← hp.coprime_iff_not_dvd]

/-- If `p` is prime, `1 ≤ r`, and at least `m` entries of `S : List (ZMod (p ^ r))` have canonical
residue not divisible by `p`, then `S` contains at least `m` unit entries. -/
theorem le_natCard_isUnit_of_le_countP_not_dvd {p r m : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    {S : List (ZMod (p ^ r))} (hcnt : m ≤ S.countP (fun x ↦ decide (¬ p ∣ x.val))) :
    m ≤ Nat.card {i : Fin S.length // IsUnit S[i]} := by
  classical
  have h1 : S.countP (fun x ↦ decide (¬ p ∣ x.val)) = S.countP (fun x ↦ decide (IsUnit x)) := by
    congr 1
    ext x
    rw [decide_eq_decide]
    exact (isUnit_iff_not_dvd_val_of_primePow hp hr x).symm
  rw [List.natCard_subtype_eq_countP, ← h1]
  exact hcnt

/-- If `p ∈ n.primeFactors` and at least `m` entries of `S : List (ZMod n)` have canonical residue
not divisible by `p`, then the reduction of `S` modulo `p ^ n.factorization p` has at least `m`
unit entries. -/
theorem le_natCard_isUnit_map_castHom_of_le_countP_not_dvd {n p m : ℕ}
    (hp : p ∈ n.primeFactors) {S : List (ZMod n)}
    (hcnt : m ≤ S.countP (fun x ↦ decide (¬ p ∣ x.val))) :
    m ≤ Nat.card {i : Fin (S.map (castHom (Nat.ordProj_dvd n p)
      (ZMod (p ^ n.factorization p)))).length //
      IsUnit (S.map (castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p))))[i]} := by
  classical
  let φ := castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p))
  rw [List.natCard_subtype_eq_countP, List.countP_map]
  have h1 : S.countP (fun x ↦ decide (¬ p ∣ x.val)) = S.countP ((fun y ↦ decide (IsUnit y)) ∘ φ) :=
    by
    congr 1
    ext x
    simp only [Function.comp_def, decide_eq_decide]
    exact (isUnit_castHom_primePow_iff_not_dvd hp x).symm
  exact h1 ▸ hcnt

private lemma prime_pow_eq_zero_of_le {p m k : ℕ} (hm : m ≤ k) :
    ((p : ZMod (p ^ m)) ^ k) = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  exact pow_dvd_pow p hm

private lemma add_pow_succ_of_sq_eq_zero {R : Type*} [CommRing R] {y δ : R} (hδ : δ ^ 2 = 0) :
    ∀ n : ℕ, (y + δ) ^ (n + 1) = y ^ (n + 1) + ((n + 1 : ℕ) : R) * y ^ n * δ
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, add_pow_succ_of_sq_eq_zero hδ n]
    have hδ2 : δ * δ = 0 := by simpa [sq] using hδ
    calc
      (y ^ (n + 1) + ((n + 1 : ℕ) : R) * y ^ n * δ) * (y + δ)
          = y ^ (n + 2) + ((n + 2 : ℕ) : R) * y ^ (n + 1) * δ +
              ((n + 1 : ℕ) : R) * y ^ n * (δ * δ) := by
            push_cast
            ring
      _ = y ^ (n + 2) + ((n + 2 : ℕ) : R) * y ^ (n + 1) * δ := by
            rw [hδ2, mul_zero, add_zero]

private lemma castHom_primePow_eq_zero_iff {p k : ℕ} (hp : p.Prime) (d : ZMod (p ^ (k + 1))) :
    castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k)) d = 0 ↔
      ∃ c : ZMod (p ^ (k + 1)), d = (p : ZMod (p ^ (k + 1))) ^ k * c := by
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  constructor
  · intro hd
    have hd_nat : ((d.val : ℕ) : ZMod (p ^ k)) = 0 := by
      rwa [← ZMod.cast_natCast (pow_dvd_pow p (Nat.le_succ k)), ← ZMod.castHom_apply,
        ZMod.natCast_zmod_val]
    have hdvd : p ^ k ∣ d.val := (ZMod.natCast_eq_zero_iff d.val (p ^ k)).mp hd_nat
    refine ⟨((d.val / p ^ k : ℕ) : ZMod (p ^ (k + 1))), ?_⟩
    rw [← Nat.cast_pow, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd, ZMod.natCast_zmod_val]
  · rintro ⟨c, rfl⟩
    rw [map_mul, map_pow, map_natCast, prime_pow_eq_zero_of_le (le_refl k), zero_mul]

private lemma castHom_prime_eq_zero_iff {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    (d : ZMod (p ^ m)) :
    castHom (dvd_pow_self p (by omega)) (ZMod p) d = 0 ↔
      ∃ c : ZMod (p ^ m), d = (p : ZMod (p ^ m)) * c := by
  have hdp : p ∣ p ^ m := dvd_pow_self p (by omega)
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  constructor
  · intro hd
    have hd_nat : ((d.val : ℕ) : ZMod p) = 0 := by
      rwa [← ZMod.cast_natCast hdp, ← ZMod.castHom_apply, ZMod.natCast_zmod_val]
    have hdvd : p ∣ d.val := (ZMod.natCast_eq_zero_iff d.val p).mp hd_nat
    refine ⟨((d.val / p : ℕ) : ZMod (p ^ m)), ?_⟩
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd, ZMod.natCast_zmod_val]
  · rintro ⟨c, rfl⟩
    rw [map_mul, ZMod.castHom_apply, ZMod.cast_natCast hdp, ZMod.natCast_self, zero_mul]

private lemma isUnit_of_castHom_prime_isUnit {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    {x : ZMod (p ^ m)} (hx : IsUnit (castHom (dvd_pow_self p (by omega)) (ZMod p) x)) :
    IsUnit x := by
  have hdp : p ∣ p ^ m := dvd_pow_self p (by omega)
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Nontrivial (ZMod p) := nontrivial_iff.mpr hp.ne_one
  rw [isUnit_iff_not_dvd_val_of_primePow hp hm]
  intro hdvd
  have hx0 : castHom hdp (ZMod p) x = 0 := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [ZMod.castHom_apply, ZMod.cast_natCast hdp, ZMod.natCast_eq_zero_iff]
    exact hdvd
  exact absurd hx0 hx.ne_zero

/-- **Hensel unit-power lifting**: if `p` is prime, `1 ≤ j`, `¬ p ∣ j`, and `1 ≤ r`, then any
element `b : ZMod (p ^ r)` whose reduction modulo `p` equals `a₀ ^ j` for a unit `a₀ : (ZMod p)ˣ`
is itself of the form `u ^ j` for some unit `u : (ZMod (p ^ r))ˣ`. -/
theorem exists_pow_eq_primePow_of_prime {p r j : ℕ} (hp : p.Prime) (hj : 1 ≤ j)
    (hpj : ¬ p ∣ j) (hr : 1 ≤ r) {b : ZMod (p ^ r)} {a₀ : (ZMod p)ˣ}
    (hb : castHom (dvd_pow_self p (by omega)) (ZMod p) b = (a₀ : ZMod p) ^ j) :
    ∃ u : (ZMod (p ^ r))ˣ, (u : ZMod (p ^ r)) ^ j = b := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hb0 : castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p) b = (a₀ : ZMod p) ^ (j' + 1) :=
    hb
  clear hj hr hb
  induction k with
  | zero =>
    have : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.ne_zero⟩
    obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective (dvd_pow_self p one_ne_zero : p ∣ p ^ 1) a₀
    refine ⟨u, ?_⟩
    have hdiff :
        castHom (dvd_pow_self p one_ne_zero) (ZMod p)
          ((u : ZMod (p ^ 1)) ^ (j' + 1) - b) = 0 := by
      have hu' :
          castHom (dvd_pow_self p one_ne_zero) (ZMod p) (u : ZMod (p ^ 1)) = a₀ := by
        simpa [ZMod.unitsMap_val] using congrArg Units.val hu
      rw [map_sub, map_pow, hu', hb0, sub_self]
    have hsub : ((u : ZMod (p ^ 1)) ^ (j' + 1) - b).val = 0 := by
      rcases (castHom_prime_eq_zero_iff hp (le_refl 1) _).mp hdiff with ⟨c, hc⟩
      have hc0 : (p : ZMod (p ^ 1)) * c = 0 := by
        have hzero : (p : ZMod (p ^ 1)) = 0 := by
          simpa using prime_pow_eq_zero_of_le (p := p) (m := 1) (k := 1) (le_refl 1)
        rw [hzero, zero_mul]
      rw [hc, hc0, ZMod.val_zero]
    exact sub_eq_zero.mp ((ZMod.val_eq_zero _).mp hsub)
  | succ k ih =>
    have hm1 : p ^ (k + 1) ∣ p ^ (k + 2) := pow_dvd_pow p (Nat.le_succ (k + 1))
    have hm_p : p ∣ p ^ (k + 1) := dvd_pow_self p (Nat.succ_ne_zero k)
    have hm_p2 : p ∣ p ^ (k + 2) := dvd_pow_self p (Nat.succ_ne_zero (k + 1))
    let b' : ZMod (p ^ (k + 1)) := castHom hm1 (ZMod (p ^ (k + 1))) b
    have hb' : castHom hm_p (ZMod p) b' = (a₀ : ZMod p) ^ (j' + 1) := by
      have hcomp := ZMod.castHom_comp hm_p hm1
      have hfn := congrArg (fun f : ZMod (p ^ (k + 2)) →+* ZMod p ↦ f b) hcomp
      exact hfn.trans hb0
    obtain ⟨v, hv⟩ := ih hb'
    have : NeZero (p ^ (k + 2)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    obtain ⟨y, hy⟩ := ZMod.unitsMap_surjective hm1 v
    have hdiff :
        castHom hm1 (ZMod (p ^ (k + 1))) (b - (y : ZMod (p ^ (k + 2))) ^ (j' + 1)) = 0 := by
      have hy' :
          castHom hm1 (ZMod (p ^ (k + 1))) (y : ZMod (p ^ (k + 2))) = (v : ZMod (p ^ (k + 1))) := by
        simpa [ZMod.unitsMap_val] using congrArg Units.val hy
      rw [map_sub, map_pow, hy', hv, sub_self]
    obtain ⟨c, hc⟩ := (castHom_primePow_eq_zero_iff hp _).mp hdiff
    let π := castHom hm_p2 (ZMod p)
    have hy_unit : IsUnit (π (y : ZMod (p ^ (k + 2)))) := Units.isUnit (ZMod.unitsMap hm_p2 y)
    have hj_ne0 : ((j' + 1 : ℕ) : ZMod p) ≠ 0 := by
      rwa [Ne, ZMod.natCast_eq_zero_iff]
    let t₀ : ZMod p :=
      (((j' + 1 : ℕ) : ZMod p) * (π (y : ZMod (p ^ (k + 2)))) ^ j')⁻¹ * π c
    obtain ⟨t, ht⟩ := ZMod.castHom_surjective hm_p2 t₀
    let pk : ZMod (p ^ (k + 2)) := (p : ZMod (p ^ (k + 2))) ^ (k + 1)
    let u_val : ZMod (p ^ (k + 2)) := (y : ZMod (p ^ (k + 2))) + pk * t
    have hpk0 : π pk = 0 := by
      simp only [π, pk, map_pow, map_natCast, ZMod.natCast_self]
      exact zero_pow (Nat.succ_ne_zero k)
    have hu_cast : π u_val = π (y : ZMod (p ^ (k + 2))) := by
      simp only [u_val, map_add, map_mul, hpk0, zero_mul, add_zero]
    have hu_unit : IsUnit u_val :=
      isUnit_of_castHom_prime_isUnit hp (by omega) (hu_cast.symm ▸ hy_unit)
    refine ⟨hu_unit.unit, ?_⟩
    have hδ : (pk * t) ^ 2 = 0 := by
      rw [mul_pow, show pk ^ 2 = (p : ZMod (p ^ (k + 2))) ^ (2 * (k + 1)) by
        dsimp [pk]; rw [← pow_mul, mul_comm 2 (k + 1)]]
      rw [prime_pow_eq_zero_of_le (by omega), zero_mul]
    have hpow := add_pow_succ_of_sq_eq_zero (y := (y : ZMod (p ^ (k + 2)))) hδ j'
    have hker : π (c - ((j' + 1 : ℕ) : ZMod (p ^ (k + 2))) *
        (y : ZMod (p ^ (k + 2))) ^ j' * t) = 0 := by
      simp only [π, map_sub, map_mul, map_pow, map_natCast]
      rw [ht]
      dsimp only [t₀]
      rw [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hj_ne0 (pow_ne_zero _ hy_unit.ne_zero)),
        one_mul, sub_self]
    obtain ⟨q, hq⟩ := (castHom_prime_eq_zero_iff hp (by omega) _).mp hker
    have hpk_diff : pk * c =
        pk * (((j' + 1 : ℕ) : ZMod (p ^ (k + 2))) * (y : ZMod (p ^ (k + 2))) ^ j' * t) := by
      rw [← sub_eq_zero, ← mul_sub, hq]
      have hpq : pk * (p : ZMod (p ^ (k + 2))) = 0 := by
        dsimp only [pk]
        rw [← pow_succ, prime_pow_eq_zero_of_le (le_refl (k + 2))]
      rw [← mul_assoc, hpq, zero_mul]
    calc
      ((hu_unit.unit : ZMod (p ^ (k + 2))) ^ (j' + 1)) = u_val ^ (j' + 1) := rfl
      _ = (y : ZMod (p ^ (k + 2))) ^ (j' + 1) +
            ((j' + 1 : ℕ) : ZMod (p ^ (k + 2))) * (y : ZMod (p ^ (k + 2))) ^ j' * (pk * t) := hpow
      _ = (y : ZMod (p ^ (k + 2))) ^ (j' + 1) +
            pk * (((j' + 1 : ℕ) : ZMod (p ^ (k + 2))) * (y : ZMod (p ^ (k + 2))) ^ j' * t) := by
          ring
      _ = (y : ZMod (p ^ (k + 2))) ^ (j' + 1) + pk * c := by rw [← hpk_diff]
      _ = (y : ZMod (p ^ (k + 2))) ^ (j' + 1) + (b - (y : ZMod (p ^ (k + 2))) ^ (j' + 1)) := by
          rw [← hc]
      _ = b := add_sub_cancel _ _

/-- **Generic `m`-unit list completion**: if a sequence `S` over `ZMod (p ^ r)` (`p` prime, `p ∤ j`,
`1 ≤ j`, `1 ≤ m`) has at least `m` unit entries, and every weighted target equation over `ZMod p`
on `m` units is solvable with `U(p)^j`-weights, then `S` is a `U(p ^ r)^j`-weighted zero-sum
sequence. -/
theorem isWeightedZeroSum_unitPowSet_primePow_of_prime_solver
    {p r j m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (hj : 1 ≤ j) (hpj : ¬ p ∣ j)
    (hsolver : ∀ (y : Fin m → (ZMod p)ˣ) (w : ZMod p),
      ∃ a : Fin m → (ZMod p)ˣ, ∑ i : Fin m, (a i : ZMod p) ^ j * (y i : ZMod p) = w)
    {S : List (ZMod (p ^ r))} (hunits : m ≤ Nat.card {i : Fin S.length // IsUnit S[i]}) :
    S.IsWeightedZeroSum (unitPowSet (p ^ r) j) := by
  classical
  rcases eq_or_ne r 0 with rfl | hr0
  · refine ⟨fun _ ↦ 1, fun _ ↦ one_mem_unitPowSet _ j, ?_⟩
    exact Finset.sum_eq_zero fun i _ ↦ by
      have : NeZero (p ^ 0) := ⟨by simp⟩
      have hlt : S[i].val < 1 := by simpa [pow_zero] using ZMod.val_lt S[i]
      have h0 : S[i] = 0 := (ZMod.val_eq_zero S[i]).mp (by omega)
      rw [h0, smul_zero]
  · have hr : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    have : Fact p.Prime := ⟨hp⟩
    have hm_p : p ∣ p ^ r := dvd_pow_self p hr0
    let π := castHom hm_p (ZMod p)
    let Uidx : Finset (Fin S.length) := Finset.univ.filter fun i ↦ IsUnit S[i]
    have hU_card : m ≤ Uidx.card := by
      have h1 : Uidx.card = Nat.card {i : Fin S.length // IsUnit S[i]} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact h1 ▸ hunits
    obtain ⟨Tidx, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hU_card
    let eT : Fin m ≃ Tidx := (Tidx.equivFinOfCardEq hTcard).symm
    let f : Fin m → Fin S.length := fun t ↦ (eT t).val
    have hf_inj : Function.Injective f := fun t₁ t₂ h ↦ eT.injective (Subtype.ext h)
    have hf_unit : ∀ t : Fin m, IsUnit S[f t] := fun t ↦
      (Finset.mem_filter.mp (hTsub (eT t).property)).2
    let fImg : Finset (Fin S.length) := Finset.univ.image f
    let w₀ : ZMod (p ^ r) := - ∑ k ∈ fImgᶜ, S[k]
    let y : Fin m → (ZMod p)ˣ := fun t ↦ ZMod.unitsMap hm_p (hf_unit t).unit
    obtain ⟨a, ha⟩ := hsolver y (π w₀)
    let last : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
    have hsurj : Function.Surjective (ZMod.unitsMap hm_p) := ZMod.unitsMap_surjective hm_p
    let u_pre : Fin m → (ZMod (p ^ r))ˣ := fun t ↦ (hsurj (a t)).choose
    have hu_pre : ∀ t, ZMod.unitsMap hm_p (u_pre t) = a t := fun t ↦ (hsurj (a t)).choose_spec
    let ul : (ZMod (p ^ r))ˣ := (hf_unit last).unit
    have hul : (ul : ZMod (p ^ r)) = S[f last] := IsUnit.unit_spec _
    let rhs : ZMod (p ^ r) :=
      (w₀ - ∑ t ∈ Finset.univ.erase last, (u_pre t : ZMod (p ^ r)) ^ j * S[f t]) *
        (ul⁻¹ : (ZMod (p ^ r))ˣ)
    have hrhs_cast : π rhs = (a last : ZMod p) ^ j := by
      have hcast_u : ∀ t : Fin m, π (u_pre t : ZMod (p ^ r)) = (a t : ZMod p) := fun t ↦ by
        have h := congrArg Units.val (hu_pre t)
        simpa [π, ZMod.unitsMap_val] using h
      have hcast_y : ∀ t : Fin m, π S[f t] = (y t : ZMod p) := fun t ↦ by
        simp [π, y, ZMod.unitsMap_val, IsUnit.unit_spec]
      have hcast_inv : π (ul⁻¹ : (ZMod (p ^ r))ˣ) = (y last : ZMod p)⁻¹ := by
        have h1 : (y last : ZMod p) * π (ul⁻¹ : (ZMod (p ^ r))ˣ) = 1 := by
          rw [← hcast_y last, ← hul, ← map_mul, Units.mul_inv, map_one]
        exact mul_left_cancel₀ (y last).ne_zero (h1.trans (mul_inv_cancel₀ (y last).ne_zero).symm)
      rw [map_mul, map_sub, map_sum, hcast_inv]
      have hsum_erase :
          (∑ t ∈ Finset.univ.erase last,
              π ((u_pre t : ZMod (p ^ r)) ^ j * S[f t])) =
            ∑ t ∈ Finset.univ.erase last, (a t : ZMod p) ^ j * (y t : ZMod p) := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [map_mul, map_pow, hcast_u, hcast_y]
      rw [hsum_erase]
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun t : Fin m ↦ (a t : ZMod p) ^ j * (y t : ZMod p)) (Finset.mem_univ last)
      have hsub_eq : π w₀ - ∑ t ∈ Finset.univ.erase last, (a t : ZMod p) ^ j * (y t : ZMod p) =
          (a last : ZMod p) ^ j * (y last : ZMod p) := by
        rw [← ha, ← hsplit, add_sub_cancel_right]
      rw [hsub_eq, mul_assoc, mul_inv_cancel₀ (y last).ne_zero, mul_one]
    obtain ⟨u_last, hu_last⟩ := exists_pow_eq_primePow_of_prime hp hj hpj hr hrhs_cast
    let u : Fin m → (ZMod (p ^ r))ˣ := fun t ↦ if t = last then u_last else u_pre t
    have hu_sum : ∑ t : Fin m, (u t : ZMod (p ^ r)) ^ j * S[f t] = w₀ := by
      have hlast_term : (u_last : ZMod (p ^ r)) ^ j * S[f last] =
          w₀ - ∑ t ∈ Finset.univ.erase last, (u_pre t : ZMod (p ^ r)) ^ j * S[f t] := by
        rw [hu_last]
        dsimp only [rhs]
        rw [mul_assoc, ← hul, Units.inv_mul, mul_one]
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun t : Fin m ↦ (u t : ZMod (p ^ r)) ^ j * S[f t]) (Finset.mem_univ last)
      have hlast_u : u last = u_last := by simp [u]
      have herase_u :
          ∑ t ∈ Finset.univ.erase last, (u t : ZMod (p ^ r)) ^ j * S[f t] =
            ∑ t ∈ Finset.univ.erase last, (u_pre t : ZMod (p ^ r)) ^ j * S[f t] := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have hne : t ≠ last := (Finset.mem_erase.mp ht).1
        simp [u, hne]
      rw [← hsplit, hlast_u, herase_u, hlast_term, sub_add_cancel]
    let wt : Fin S.length → ZMod (p ^ r) := fun k ↦
      if hk : ∃ t : Fin m, f t = k then (u hk.choose : ZMod (p ^ r)) ^ j else 1
    refine ⟨wt, fun k ↦ ?_, ?_⟩
    · dsimp only [wt]
      split_ifs
      · exact ⟨_, rfl⟩
      · exact one_mem_unitPowSet _ j
    · simp only [smul_eq_mul]
      rw [← Finset.sum_add_sum_compl fImg]
      have hleft : ∑ k ∈ fImg, wt k * S[k] = w₀ := by
        rw [Finset.sum_image (f := fun k ↦ wt k * S[k]) (fun t₁ _ t₂ _ h ↦ hf_inj h)]
        rw [← hu_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hk : ∃ t', f t' = f t := ⟨t, rfl⟩
        have hch : hk.choose = t := hf_inj hk.choose_spec
        simp [wt, hch]
      have hright : ∑ k ∈ fImgᶜ, wt k * S[k] = -w₀ := by
        have hneg : ∑ k ∈ fImgᶜ, S[k] = -w₀ := by simp [w₀]
        rw [← hneg]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hnot : ¬ ∃ t : Fin m, f t = k := by
          rintro ⟨t, rfl⟩
          exact (Finset.mem_compl.mp hk) (Finset.mem_image_of_mem f (Finset.mem_univ t))
        simp [wt, hnot]
      rw [hleft, hright, add_neg_cancel]

end HenselAndCompletion

/-! ### 3. Prime-Power Weighted Zero-Sum Theorems (`j = 1, 2, 3`) -/

section PrimePowerZeroSums

private lemma griffiths_prime_solver {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (y : Fin 2 → (ZMod p)ˣ) (w : ZMod p) :
    ∃ a : Fin 2 → (ZMod p)ˣ, ∑ i : Fin 2, (a i : ZMod p) ^ 1 * (y i : ZMod p) = w := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases h1 : w - (y 1 : ZMod p) = 0
  · have h2 : w + (y 1 : ZMod p) ≠ 0 := by
      intro h0
      have h2y : (2 : ZMod p) * (y 1 : ZMod p) = 0 := by
        have hs : (w + (y 1 : ZMod p)) - (w - (y 1 : ZMod p)) = 0 := by rw [h0, h1, sub_zero]
        simpa [two_mul] using hs
      rcases mul_eq_zero.mp h2y with h2z | hyz
      · have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2z
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
      · exact (y 1).ne_zero hyz
    let a0 : (ZMod p)ˣ := (Units.mk0 (w + (y 1 : ZMod p)) h2) * (y 0)⁻¹
    refine ⟨![a0, -1], ?_⟩
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, pow_one,
      Units.val_mul, Units.val_neg, Units.val_one, Units.val_inv_eq_inv_val, a0,
      Units.val_mk0]
    rw [mul_assoc, inv_mul_cancel₀ (y 0).ne_zero, mul_one]
    ring
  · let a0 : (ZMod p)ˣ := (Units.mk0 (w - (y 1 : ZMod p)) h1) * (y 0)⁻¹
    refine ⟨![a0, 1], ?_⟩
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, pow_one,
      Units.val_mul, Units.val_one, Units.val_inv_eq_inv_val, a0, Units.val_mk0]
    rw [mul_assoc, inv_mul_cancel₀ (y 0).ne_zero, mul_one]
    ring

/-- **Griffiths' lemma (unit-predicate form)**: for an odd prime `p` and any `r : ℕ`, if a sequence
`S` over `ZMod (p ^ r)` has at least two unit entries, then `S` is a `U(p ^ r)`-weighted zero-sum
sequence. -/
theorem isWeightedZeroSum_unitPowSet_one_of_primePow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (r : ℕ) {S : List (ZMod (p ^ r))} (hunits : 2 ≤ Nat.card {i : Fin S.length // IsUnit S[i]}) :
    S.IsWeightedZeroSum (unitPowSet (p ^ r) 1) :=
  isWeightedZeroSum_unitPowSet_primePow_of_prime_solver hp (by decide) (by decide)
    (Nat.not_dvd_of_pos_of_lt one_pos hp.one_lt) (griffiths_prime_solver hp hp2) hunits

/-- **Griffiths' lemma (coprime-residue form)**: for an odd prime `p` and any `r : ℕ`, if a sequence
`S` over `ZMod (p ^ r)` has at least two terms coprime to `p`, then `S` is a `U(p ^ r)`-weighted
zero-sum sequence. -/
theorem isWeightedZeroSum_unitPowSet_one_of_primePow_coprime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (r : ℕ) {S : List (ZMod (p ^ r))}
    (hunits : 2 ≤ S.countP (fun x ↦ decide (x.val.Coprime p))) :
    S.IsWeightedZeroSum (unitPowSet (p ^ r) 1) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · refine ⟨fun _ ↦ 1, fun _ ↦ one_mem_unitPowSet _ 1, ?_⟩
    exact Finset.sum_eq_zero fun i _ ↦ by
      have : NeZero (p ^ 0) := ⟨by simp⟩
      have hlt : S[i].val < 1 := by simpa [pow_zero] using ZMod.val_lt S[i]
      have h0 : S[i] = 0 := (ZMod.val_eq_zero S[i]).mp (by omega)
      rw [h0, smul_zero]
  · have hr : 1 ≤ r := Nat.pos_of_ne_zero hr0
    apply isWeightedZeroSum_unitPowSet_one_of_primePow hp hp2 r
    classical
    have hcnt : S.countP (fun x ↦ decide (x.val.Coprime p)) =
        S.countP (fun x ↦ decide (IsUnit x)) := by
      congr 1
      ext x
      rw [decide_eq_decide]
      exact (isUnit_iff_val_coprime_of_primePow hp hr x).symm
    rw [List.natCard_subtype_eq_countP, ← hcnt]
    exact hunits

private lemma chintamani_moriya_prime_solver {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (y : Fin 3 → (ZMod p)ˣ) (w : ZMod p) :
    ∃ a : Fin 3 → (ZMod p)ˣ, ∑ i : Fin 3, (a i : ZMod p) ^ 2 * (y i : ZMod p) = w := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  let Q : Finset (ZMod p) := Finset.univ.filter fun c ↦ c ∈ unitPowSet p 2
  have hQcard : Q.card = (p - 1) / 2 := by
    have h1 : Q.card = Nat.card (unitPowSet p 2) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [h1, natCard_unitPowSet_two_of_prime hp hp2]
  let X : Fin 3 → Finset (ZMod p) := fun i ↦ Q.image (· * (y i : ZMod p))
  have hXcard : ∀ i, (X i).card = (p - 1) / 2 := fun i ↦ by
    rw [Finset.card_image_of_injective Q (fun a b h ↦ mul_right_cancel₀ (y i).ne_zero h), hQcard]
  have hXne : ∀ i, (X i).Nonempty := fun i ↦
    ⟨1 * (y i : ZMod p), Finset.mem_image_of_mem _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_mem_unitPowSet p 2⟩)⟩
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have huniv : ((X 0 + X 1 + X 2 : Finset (ZMod p)) : Set (ZMod p)) = Set.univ :=
    three_add_eq_univ_of_card_le hp (hXne 0) (hXne 1) (hXne 2) (by
      rw [hXcard 0, hXcard 1, hXcard 2]; omega)
  have hw : w ∈ X 0 + X 1 + X 2 := Finset.mem_coe.mp (huniv.symm ▸ Set.mem_univ w)
  rcases Finset.mem_add.mp hw with ⟨s12, hs12, s2, hs2, hsum2⟩
  rcases Finset.mem_add.mp hs12 with ⟨s0, hs0, s1, hs1, hsum01⟩
  rcases Finset.mem_image.mp hs0 with ⟨c0, hc0, rfl⟩
  rcases Finset.mem_image.mp hs1 with ⟨c1, hc1, rfl⟩
  rcases Finset.mem_image.mp hs2 with ⟨c2, hc2, rfl⟩
  rcases mem_unitPowSet_iff.mp (Finset.mem_filter.mp hc0).2 with ⟨a0, rfl⟩
  rcases mem_unitPowSet_iff.mp (Finset.mem_filter.mp hc1).2 with ⟨a1, rfl⟩
  rcases mem_unitPowSet_iff.mp (Finset.mem_filter.mp hc2).2 with ⟨a2, rfl⟩
  refine ⟨![a0, a1, a2], ?_⟩
  rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  calc
    (a0 : ZMod p) ^ 2 * (y 0 : ZMod p) + (a1 : ZMod p) ^ 2 * (y 1 : ZMod p) +
        (a2 : ZMod p) ^ 2 * (y 2 : ZMod p)
        = s12 + (a2 : ZMod p) ^ 2 * (y 2 : ZMod p) := by rw [hsum01]
    _ = w := hsum2

/-- **Chintamani–Moriya lemma**: for a prime `p ≥ 7` and any `r : ℕ`, if a sequence `S` over
`ZMod (p ^ r)` has at least three unit entries, then `S` is a `U(p ^ r)^2`-weighted zero-sum
sequence. -/
theorem isWeightedZeroSum_unitPowSet_two_of_primePow {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (r : ℕ) {S : List (ZMod (p ^ r))} (hunits : 3 ≤ Nat.card {i : Fin S.length // IsUnit S[i]}) :
    S.IsWeightedZeroSum (unitPowSet (p ^ r) 2) := by
  have hp2 : ¬ p ∣ 2 := fun h ↦ by
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
    omega
  exact isWeightedZeroSum_unitPowSet_primePow_of_prime_solver hp (by decide) (by decide) hp2
    (chintamani_moriya_prime_solver hp hp7) hunits

private lemma sarkar_prime_solver {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (hp7 : p ≠ 7)
    (hp13 : p ≠ 13) (y : Fin 3 → (ZMod p)ˣ) (w : ZMod p) :
    ∃ a : Fin 3 → (ZMod p)ˣ, ∑ i : Fin 3, (a i : ZMod p) ^ 3 * (y i : ZMod p) = w := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have h19 : 19 ≤ p := by
    have hp2 : p ≠ 2 := by omega
    have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    have := hp.two_le
    omega
  let G : Subgroup (ZMod p)ˣ := (powMonoidHom 3 : (ZMod p)ˣ →* (ZMod p)ˣ).range
  have hidx : G.index = 3 := index_powMonoidHom_three_of_prime hp hp3
  have h4 : Nat.card (ZMod p) ≠ 4 := by rw [Nat.card_zmod]; omega
  have h7 : Nat.card (ZMod p) ≠ 7 := by rw [Nat.card_zmod]; omega
  have h13 : Nat.card (ZMod p) ≠ 13 := by rw [Nat.card_zmod]; omega
  have h16 : Nat.card (ZMod p) ≠ 16 := by rw [Nat.card_zmod]; omega
  have hcard3 : 2 ≤ (unitPowSet p 3).ncard := by
    rw [← Nat.card_coe_set_eq, natCard_unitPowSet_three_of_prime hp hp3]
    omega
  have ha2_ex : ∃ a₂ : (ZMod p)ˣ, (a₂ : ZMod p) ^ 3 * (y 2 : ZMod p) ≠ w := by
    by_contra hall
    push Not at hall
    have hsub : unitPowSet p 3 ⊆ {w * (y 2 : ZMod p)⁻¹} := by
      rintro c ⟨u, rfl⟩
      rw [Set.mem_singleton_iff, ← hall u, mul_assoc, mul_inv_cancel₀ (y 2).ne_zero, mul_one]
    have hle : (unitPowSet p 3).ncard ≤ ({w * (y 2 : ZMod p)⁻¹} : Set (ZMod p)).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_singleton] at hle
    omega
  obtain ⟨a₂, ha₂⟩ := ha2_ex
  let target : ZMod p := w - (a₂ : ZMod p) ^ 3 * (y 2 : ZMod p)
  have ht_ne : target ≠ 0 := sub_ne_zero.mpr ha₂.symm
  let x_val : ZMod p := target * (y 0 : ZMod p)⁻¹
  have hx_ne : x_val ≠ 0 := mul_ne_zero ht_ne (inv_ne_zero (y 0).ne_zero)
  let u : (ZMod p)ˣ := y 1 * (y 0)⁻¹
  have hg_cube : ∀ g ∈ G, ∃ b : (ZMod p)ˣ, (b : ZMod p) ^ 3 = (g : ZMod p) := by
    rintro g ⟨b, rfl⟩
    exact ⟨b, rfl⟩
  suffices hpair : ∃ g₁ ∈ G, ∃ g₂ ∈ G,
      (g₁ : ZMod p) + (u : ZMod p) * (g₂ : ZMod p) = x_val by
    rcases hpair with ⟨g₁, hg₁, g₂, hg₂, heq⟩
    obtain ⟨b₀, hb₀⟩ := hg_cube g₁ hg₁
    obtain ⟨b₁, hb₁⟩ := hg_cube g₂ hg₂
    refine ⟨![b₀, b₁, a₂], ?_⟩
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hmul := congrArg (· * (y 0 : ZMod p)) heq
    have hleft : ((g₁ : ZMod p) + (u : ZMod p) * (g₂ : ZMod p)) * (y 0 : ZMod p) =
        (b₀ : ZMod p) ^ 3 * (y 0 : ZMod p) + (b₁ : ZMod p) ^ 3 * (y 1 : ZMod p) := by
      calc
        ((g₁ : ZMod p) + (u : ZMod p) * (g₂ : ZMod p)) * (y 0 : ZMod p)
            = (g₁ : ZMod p) * (y 0 : ZMod p) +
                (g₂ : ZMod p) * (y 1 : ZMod p) * ((y 0 : ZMod p)⁻¹ * (y 0 : ZMod p)) := by
              simp only [u, Units.val_mul, Units.val_inv_eq_inv_val]
              ring
        _ = (g₁ : ZMod p) * (y 0 : ZMod p) + (g₂ : ZMod p) * (y 1 : ZMod p) := by
              rw [inv_mul_cancel₀ (y 0).ne_zero, mul_one]
        _ = (b₀ : ZMod p) ^ 3 * (y 0 : ZMod p) + (b₁ : ZMod p) ^ 3 * (y 1 : ZMod p) := by
              rw [hb₀, hb₁]
    have hright : x_val * (y 0 : ZMod p) = target := by
      dsimp only [x_val]
      rw [mul_assoc, inv_mul_cancel₀ (y 0).ne_zero, mul_one]
    rw [hleft, hright] at hmul
    rw [hmul]
    exact sub_add_cancel _ _
  by_cases hu : u ∈ G
  · obtain ⟨h₁, hh₁, h₂, hh₂, hsum⟩ :=
      Field.exists_add_eq_of_index_eq_three hidx h4 h7 h13 h16 x_val
    refine ⟨h₁, hh₁, u⁻¹ * h₂, G.mul_mem (G.inv_mem hu) hh₂, ?_⟩
    calc
      (h₁ : ZMod p) + (u : ZMod p) * ((u⁻¹ * h₂ : (ZMod p)ˣ) : ZMod p)
          = (h₁ : ZMod p) + ((u : ZMod p) * (u⁻¹ : (ZMod p)ˣ)) * (h₂ : ZMod p) := by
            rw [Units.val_mul u⁻¹ h₂, ← mul_assoc]
      _ = (h₁ : ZMod p) + (h₂ : ZMod p) := by rw [Units.mul_inv, one_mul]
      _ = x_val := hsum
  · obtain ⟨h₁, hh₁, h₂, hh₂, ha_sum⟩ :=
      Field.exists_add_eq_of_index_eq_three hidx h4 h7 h13 h16 (u : ZMod p)
    have hu_not : ∀ g ∈ G, (g : ZMod p) ≠ (u : ZMod p) := fun g hg heq ↦
      hu (Units.ext heq ▸ hg)
    obtain ⟨g₁, hg₁, g₂, hg₂, hsum⟩ := Field.exists_add_mul_eq_of_index_eq_three hidx h4 h7
      ⟨h₁, hh₁, h₂, hh₂, ha_sum⟩ u.ne_zero hu_not hx_ne
    exact ⟨g₁, hg₁, g₂, hg₂, hsum⟩

/-- **Sarkar's prime-power lemma (`p ≠ 7, 13`, `≥ 3` units)**: if `p` is prime with
`p ≡ 1 [MOD 3]` and `p ≠ 7, 13`, and `S` over `ZMod (p ^ r)` has at least three unit entries, then
`S` is a `U(p ^ r)^3`-weighted zero-sum sequence. -/
theorem isWeightedZeroSum_unitPowSet_three_of_primePow_ne_seven_thirteen {p : ℕ} (hp : p.Prime)
    (hp3 : p % 3 = 1) (hp7 : p ≠ 7) (hp13 : p ≠ 13) (r : ℕ) {S : List (ZMod (p ^ r))}
    (hunits : 3 ≤ Nat.card {i : Fin S.length // IsUnit S[i]}) :
    S.IsWeightedZeroSum (unitPowSet (p ^ r) 3) := by
  have hp_dvd : ¬ p ∣ 3 := fun h ↦ by
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h
    omega
  exact isWeightedZeroSum_unitPowSet_primePow_of_prime_solver hp (by decide) (by decide) hp_dvd
    (sarkar_prime_solver hp hp3 hp7 hp13) hunits

/-- **Sarkar's prime lemma (`p ≡ 1 [MOD 3]`, `p ≠ 7, 13`, `≥ 3` units)**: if `p` is prime with
`p ≡ 1 [MOD 3]` and `p ≠ 7, 13`, and `S` over `ZMod p` has at least three unit entries, then `S`
is a `U(p)^3`-weighted zero-sum sequence. -/
theorem isWeightedZeroSum_unitPowSet_three_of_prime {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1)
    (hp7 : p ≠ 7) (hp13 : p ≠ 13) {S : List (ZMod p)}
    (hunits : 3 ≤ Nat.card {i : Fin S.length // IsUnit S[i]}) :
    S.IsWeightedZeroSum (unitPowSet p 3) := by
  let e : ZMod p ≃+* ZMod (p ^ 1) := ZMod.ringEquivCongr (pow_one p).symm
  have hsub : (e.symm : ZMod (p ^ 1) →+* ZMod p) =
      castHom (dvd_pow_self p one_ne_zero) (ZMod p) := Subsingleton.elim _ _
  have hpow : e.symm '' unitPowSet (p ^ 1) 3 = unitPowSet p 3 := by
    have : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.ne_zero⟩
    change (e.symm : ZMod (p ^ 1) →+* ZMod p) '' unitPowSet (p ^ 1) 3 = unitPowSet p 3
    rw [hsub]
    exact castHom_image_unitPowSet_eq (m := p) (n := p ^ 1) (j := 3) (dvd_pow_self p one_ne_zero)
  have hcnt : Nat.card {i : Fin (S.map e).length // IsUnit (S.map e)[i]} =
      Nat.card {i : Fin S.length // IsUnit S[i]} := by
    refine Nat.card_congr ?_
    refine Equiv.subtypeEquiv (finCongr (List.length_map e)) fun i ↦ ?_
    simp only [Fin.getElem_fin, finCongr_apply, Fin.val_cast, List.getElem_map]
    exact ⟨fun h ↦ by simpa using h.map e.symm.toRingHom, fun h ↦ by simpa using h.map e.toRingHom⟩
  have h1 := isWeightedZeroSum_unitPowSet_three_of_primePow_ne_seven_thirteen hp hp3 hp7 hp13 1
    (hcnt.symm ▸ hunits)
  have h2 := (List.isWeightedZeroSum_map_ringEquiv_iff e.symm).mpr h1
  have hmap : (S.map e).map e.symm = S := by simp [List.map_map, Function.comp_def]
  rw [hmap, hpow] at h2
  exact h2

private lemma sarkar_four_units_prime_solver {p : ℕ} (hp : p.Prime) (hp13 : 13 ≤ p)
    (hp3 : p % 3 = 1) (y : Fin 4 → (ZMod p)ˣ) (w : ZMod p) :
    ∃ a : Fin 4 → (ZMod p)ˣ, ∑ i : Fin 4, (a i : ZMod p) ^ 3 * (y i : ZMod p) = w := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  let C : Finset (ZMod p) := Finset.univ.filter fun c ↦ c ∈ unitPowSet p 3
  have hCcard : C.card = (p - 1) / 3 := by
    have h1 : C.card = Nat.card (unitPowSet p 3) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [h1, natCard_unitPowSet_three_of_prime hp hp3]
  let X : Fin 4 → Finset (ZMod p) := fun i ↦ C.image (· * (y i : ZMod p))
  have hXcard : ∀ i, (X i).card = (p - 1) / 3 := fun i ↦ by
    rw [Finset.card_image_of_injective C (fun a b h ↦ mul_right_cancel₀ (y i).ne_zero h), hCcard]
  have hXne : ∀ i, (X i).Nonempty := fun i ↦
    ⟨1 * (y i : ZMod p), Finset.mem_image_of_mem _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_mem_unitPowSet p 3⟩)⟩
  have huniv : ((X 0 + X 1 + X 2 + X 3 : Finset (ZMod p)) : Set (ZMod p)) = Set.univ :=
    four_add_eq_univ_of_card_le hp (hXne 0) (hXne 1) (hXne 2) (hXne 3) (by
      rw [hXcard 0, hXcard 1, hXcard 2, hXcard 3]; omega)
  have hw : w ∈ X 0 + X 1 + X 2 + X 3 := Finset.mem_coe.mp (huniv.symm ▸ Set.mem_univ w)
  rcases Finset.mem_add.mp hw with ⟨s012, hs012, s3, hs3, hsum3⟩
  rcases Finset.mem_add.mp hs012 with ⟨s01, hs01, s2, hs2, hsum2⟩
  rcases Finset.mem_add.mp hs01 with ⟨s0, hs0, s1, hs1, hsum01⟩
  rcases Finset.mem_image.mp hs0 with ⟨c0, hc0, rfl⟩
  rcases Finset.mem_image.mp hs1 with ⟨c1, hc1, rfl⟩
  rcases Finset.mem_image.mp hs2 with ⟨c2, hc2, rfl⟩
  rcases Finset.mem_image.mp hs3 with ⟨c3, hc3, rfl⟩
  rcases mem_unitPowSet_iff.mp (Finset.mem_filter.mp hc0).2 with ⟨a0, rfl⟩
  rcases mem_unitPowSet_iff.mp (Finset.mem_filter.mp hc1).2 with ⟨a1, rfl⟩
  rcases mem_unitPowSet_iff.mp (Finset.mem_filter.mp hc2).2 with ⟨a2, rfl⟩
  rcases mem_unitPowSet_iff.mp (Finset.mem_filter.mp hc3).2 with ⟨a3, rfl⟩
  refine ⟨![a0, a1, a2, a3], ?_⟩
  rw [Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  calc
    (a0 : ZMod p) ^ 3 * (y 0 : ZMod p) + (a1 : ZMod p) ^ 3 * (y 1 : ZMod p) +
        (a2 : ZMod p) ^ 3 * (y 2 : ZMod p) + (a3 : ZMod p) ^ 3 * (y 3 : ZMod p)
        = s01 + (a2 : ZMod p) ^ 3 * (y 2 : ZMod p) +
            (a3 : ZMod p) ^ 3 * (y 3 : ZMod p) := by rw [hsum01]
    _ = s012 + (a3 : ZMod p) ^ 3 * (y 3 : ZMod p) := by rw [hsum2]
    _ = w := hsum3

/-- **Sarkar's prime-power lemma (`p ≥ 13`, `p ≡ 1 [MOD 3]`, `≥ 4` units)**: if `p` is a prime with
`13 ≤ p` and `p ≡ 1 [MOD 3]`, and `S` over `ZMod (p ^ r)` has at least four unit entries, then `S`
is a `U(p ^ r)^3`-weighted zero-sum sequence. -/
theorem isWeightedZeroSum_unitPowSet_three_of_primePow {p : ℕ} (hp : p.Prime) (hp13 : 13 ≤ p)
    (hp3 : p % 3 = 1) (r : ℕ) {S : List (ZMod (p ^ r))}
    (hunits : 4 ≤ Nat.card {i : Fin S.length // IsUnit S[i]}) :
    S.IsWeightedZeroSum (unitPowSet (p ^ r) 3) := by
  have hp_dvd : ¬ p ∣ 3 := fun h ↦ by
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h
    omega
  exact isWeightedZeroSum_unitPowSet_primePow_of_prime_solver hp (by decide) (by decide) hp_dvd
    (sarkar_four_units_prime_solver hp hp13 hp3) hunits

/-- **Cubic unit-power prime-power lemma (`p ≠ 2, 3, 7`)**: for any odd prime `p` with `p ≠ 3, 7`
and any `r : ℕ`, if `S` over `ZMod (p ^ r)` has at least four unit entries, then `S` is a
`U(p ^ r)^3`-weighted zero-sum sequence. -/
theorem isWeightedZeroSum_unitPowSet_three_of_primePow_ne_three_seven {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hp7 : p ≠ 7) (r : ℕ) {S : List (ZMod (p ^ r))}
    (hunits : 4 ≤ Nat.card {i : Fin S.length // IsUnit S[i]}) :
    S.IsWeightedZeroSum (unitPowSet (p ^ r) 3) := by
  by_cases hmod : p % 3 = 1
  · have hp13 : 13 ≤ p := by
      have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
      have := hp.two_le
      omega
    exact isWeightedZeroSum_unitPowSet_three_of_primePow hp hp13 hmod r hunits
  · rw [unitPowSet_three_eq_one_of_prime_pow hp hmod hp3]
    have hcnt2 : 2 ≤ Nat.card {i : Fin S.length // IsUnit S[i]} := le_trans (by decide) hunits
    exact isWeightedZeroSum_unitPowSet_one_of_primePow hp hp2 r hcnt2

end PrimePowerZeroSums

/-! ### 4. Sharpness & Non-Vacuity Witnesses -/

section Witnesses

/-- Sharpness of `7 ≤ p` in Chintamani–Moriya's lemma: `[1, 1, 1]` over `ZMod 2` and `ZMod 5`, and
`[1, 2, 1]` over `ZMod 3`, fail to be `U(p)^2`-weighted zero-sum. -/
theorem quadratic_unitPowSet_small_prime_sharpness :
    ¬ ([1, 1, 1] : List (ZMod 2)).IsWeightedZeroSum (unitPowSet 2 2) ∧
      ¬ ([1, 2, 1] : List (ZMod 3)).IsWeightedZeroSum (unitPowSet 3 2) ∧
      ¬ ([1, 1, 1] : List (ZMod 5)).IsWeightedZeroSum (unitPowSet 5 2) := by
  have h2_mem : ∀ u : (ZMod 2)ˣ, (u : ZMod 2) ^ 2 = 1 := by decide
  have h3_mem : ∀ u : (ZMod 3)ˣ, (u : ZMod 3) ^ 2 = 1 := by decide
  have h5_mem : ∀ u : (ZMod 5)ˣ, (u : ZMod 5) ^ 2 ∈ ([1, 4] : List (ZMod 5)) := by decide
  have h5_sum : ∀ a ∈ ([1, 4] : List (ZMod 5)), ∀ b ∈ ([1, 4] : List (ZMod 5)),
      ∀ c ∈ ([1, 4] : List (ZMod 5)), a • (1 : ZMod 5) + b • 1 + c • 1 ≠ 0 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [List.isWeightedZeroSum_triple]
    rintro ⟨a, ha, b, hb, c, hc, hsum⟩
    rcases mem_unitPowSet_iff.mp ha with ⟨ua, rfl⟩
    rcases mem_unitPowSet_iff.mp hb with ⟨ub, rfl⟩
    rcases mem_unitPowSet_iff.mp hc with ⟨uc, rfl⟩
    rw [h2_mem ua, h2_mem ub, h2_mem uc] at hsum
    exact absurd hsum (by decide)
  · rw [List.isWeightedZeroSum_triple]
    rintro ⟨a, ha, b, hb, c, hc, hsum⟩
    rcases mem_unitPowSet_iff.mp ha with ⟨ua, rfl⟩
    rcases mem_unitPowSet_iff.mp hb with ⟨ub, rfl⟩
    rcases mem_unitPowSet_iff.mp hc with ⟨uc, rfl⟩
    rw [h3_mem ua, h3_mem ub, h3_mem uc] at hsum
    exact absurd hsum (by decide)
  · rw [List.isWeightedZeroSum_triple]
    rintro ⟨a, ha, b, hb, c, hc, hsum⟩
    rcases mem_unitPowSet_iff.mp ha with ⟨ua, rfl⟩
    rcases mem_unitPowSet_iff.mp hb with ⟨ub, rfl⟩
    rcases mem_unitPowSet_iff.mp hc with ⟨uc, rfl⟩
    exact h5_sum _ (h5_mem ua) _ (h5_mem ub) _ (h5_mem uc) hsum

/-- Sharpness of `p ≠ 7, 13` in Sarkar's three-unit prime lemma: `[1, 1, 1]` fails to be
`U(7)^3`-weighted zero-sum in `ZMod 7` and fails to be `U(13)^3`-weighted zero-sum in `ZMod 13`. -/
theorem cubic_unitPowSet_prime_sharpness :
    ¬ ([1, 1, 1] : List (ZMod 7)).IsWeightedZeroSum (unitPowSet 7 3) ∧
      ¬ ([1, 1, 1] : List (ZMod 13)).IsWeightedZeroSum (unitPowSet 13 3) := by
  have h7_mem : ∀ u : (ZMod 7)ˣ, (u : ZMod 7) ^ 3 ∈ ([1, -1] : List (ZMod 7)) := by decide
  have h7_sum : ∀ a ∈ ([1, -1] : List (ZMod 7)), ∀ b ∈ ([1, -1] : List (ZMod 7)),
      ∀ c ∈ ([1, -1] : List (ZMod 7)), a • (1 : ZMod 7) + b • 1 + c • 1 ≠ 0 := by decide
  have h13_mem : ∀ u : (ZMod 13)ˣ, (u : ZMod 13) ^ 3 ∈ ([1, -1, 5, -5] : List (ZMod 13)) := by
    decide
  have h13_sum : ∀ a ∈ ([1, -1, 5, -5] : List (ZMod 13)),
      ∀ b ∈ ([1, -1, 5, -5] : List (ZMod 13)), ∀ c ∈ ([1, -1, 5, -5] : List (ZMod 13)),
      a • (1 : ZMod 13) + b • 1 + c • 1 ≠ 0 := by decide
  refine ⟨?_, ?_⟩
  · rw [List.isWeightedZeroSum_triple]
    rintro ⟨a, ha, b, hb, c, hc, hsum⟩
    rcases mem_unitPowSet_iff.mp ha with ⟨ua, rfl⟩
    rcases mem_unitPowSet_iff.mp hb with ⟨ub, rfl⟩
    rcases mem_unitPowSet_iff.mp hc with ⟨uc, rfl⟩
    exact h7_sum _ (h7_mem ua) _ (h7_mem ub) _ (h7_mem uc) hsum
  · rw [List.isWeightedZeroSum_triple]
    rintro ⟨a, ha, b, hb, c, hc, hsum⟩
    rcases mem_unitPowSet_iff.mp ha with ⟨ua, rfl⟩
    rcases mem_unitPowSet_iff.mp hb with ⟨ub, rfl⟩
    rcases mem_unitPowSet_iff.mp hc with ⟨uc, rfl⟩
    exact h13_sum _ (h13_mem ua) _ (h13_mem ub) _ (h13_mem uc) hsum

/-- Sharpness of `p ≠ 2, 3, 7` in `isWeightedZeroSum_unitPowSet_three_of_primePow_ne_three_seven`:
`[1, 1, 1, 1, 1]` fails `U(7)^3` over `ZMod 7`, `U(9)^3` over `ZMod 9`, and `U(2 ^ r)^3` over
`ZMod (2 ^ r)` for every `1 ≤ r`. -/
theorem cubic_unitPowSet_four_units_sharpness :
    ¬ ([1, 1, 1, 1, 1] : List (ZMod 7)).IsWeightedZeroSum (unitPowSet 7 3) ∧
      ¬ ([1, 1, 1, 1, 1] : List (ZMod 9)).IsWeightedZeroSum (unitPowSet 9 3) ∧
      ∀ r : ℕ, 1 ≤ r →
        ¬ ([1, 1, 1, 1, 1] : List (ZMod (2 ^ r))).IsWeightedZeroSum (unitPowSet (2 ^ r) 3) := by
  have h7_mem : ∀ u : (ZMod 7)ˣ, (u : ZMod 7) ^ 3 ∈ ([1, -1] : List (ZMod 7)) := by decide
  have h7_sum : ∀ a ∈ ([1, -1] : List (ZMod 7)), ∀ b ∈ ([1, -1] : List (ZMod 7)),
      ∀ c ∈ ([1, -1] : List (ZMod 7)), ∀ d ∈ ([1, -1] : List (ZMod 7)),
      ∀ e ∈ ([1, -1] : List (ZMod 7)), a + b + c + d + e ≠ 0 := by decide
  have h9_mem : ∀ u : (ZMod 9)ˣ, (u : ZMod 9) ^ 3 ∈ ([1, -1] : List (ZMod 9)) := by decide
  have h9_sum : ∀ a ∈ ([1, -1] : List (ZMod 9)), ∀ b ∈ ([1, -1] : List (ZMod 9)),
      ∀ c ∈ ([1, -1] : List (ZMod 9)), ∀ d ∈ ([1, -1] : List (ZMod 9)),
      ∀ e ∈ ([1, -1] : List (ZMod 9)), a + b + c + d + e ≠ 0 := by decide
  have h2_mem : ∀ u : (ZMod 2)ˣ, (u : ZMod 2) ^ 3 = 1 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, ha, hzero⟩
    have hmem : ∀ i : Fin 5, a i ∈ ([1, -1] : List (ZMod 7)) := fun i ↦ by
      rcases mem_unitPowSet_iff.mp (ha i) with ⟨u, hu⟩
      exact hu ▸ h7_mem u
    have hsum : a 0 + a 1 + a 2 + a 3 + a 4 = 0 := by
      simpa [Fin.sum_univ_five, smul_eq_mul, mul_one, add_assoc] using hzero
    exact h7_sum _ (hmem 0) _ (hmem 1) _ (hmem 2) _ (hmem 3) _ (hmem 4) hsum
  · rintro ⟨a, ha, hzero⟩
    have hmem : ∀ i : Fin 5, a i ∈ ([1, -1] : List (ZMod 9)) := fun i ↦ by
      rcases mem_unitPowSet_iff.mp (ha i) with ⟨u, hu⟩
      exact hu ▸ h9_mem u
    have hsum : a 0 + a 1 + a 2 + a 3 + a 4 = 0 := by
      simpa [Fin.sum_univ_five, smul_eq_mul, mul_one, add_assoc] using hzero
    exact h9_sum _ (hmem 0) _ (hmem 1) _ (hmem 2) _ (hmem 3) _ (hmem 4) hsum
  · intro r hr h
    have h2 : ([1, 1, 1, 1, 1] : List (ZMod 2)).IsWeightedZeroSum (unitPowSet 2 3) := by
      have hmap := h.map_ringHom (castHom (dvd_pow_self 2 (by omega)) (ZMod 2))
        (castHom_image_unitPowSet_subset _)
      simpa only [List.map_cons, List.map_nil, map_one] using hmap
    rcases h2 with ⟨a, ha, hzero⟩
    have ha1 : ∀ i : Fin 5, a i = 1 := fun i ↦ by
      rcases mem_unitPowSet_iff.mp (ha i) with ⟨u, hu⟩
      exact hu ▸ h2_mem u
    have hsum : (1 + 1 + 1 + 1 + 1 : ZMod 2) = 0 := by
      simpa [Fin.sum_univ_five, smul_eq_mul, ha1, add_assoc] using hzero
    exact absurd hsum (by decide)

/-- Authentic non-vacuity witnesses for the prime-power weighted zero-sum theorems at nontrivial
prime powers `3 ^ 2`, `7 ^ 2`, `13 ^ 2`, and `19`. -/
theorem primePow_weightedZeroSum_witnesses :
    ([1, 2, 0] : List (ZMod (3 ^ 2))).IsWeightedZeroSum (unitPowSet (3 ^ 2) 1) ∧
      ([1, 2, 3, 7] : List (ZMod (7 ^ 2))).IsWeightedZeroSum (unitPowSet (7 ^ 2) 2) ∧
      ([1, 2, 3, 4] : List (ZMod (13 ^ 2))).IsWeightedZeroSum (unitPowSet (13 ^ 2) 3) ∧
      ([1, 2, 3] : List (ZMod 19)).IsWeightedZeroSum (unitPowSet 19 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact isWeightedZeroSum_unitPowSet_one_of_primePow Nat.prime_three (by decide) 2
      (le_natCard_isUnit_of_le_countP_not_dvd Nat.prime_three (by decide) (by decide))
  · have hp7 : Nat.Prime 7 := by decide
    exact isWeightedZeroSum_unitPowSet_two_of_primePow hp7 (by decide) 2
      (le_natCard_isUnit_of_le_countP_not_dvd hp7 (by decide) (by decide))
  · have hp13 : Nat.Prime 13 := by decide
    exact isWeightedZeroSum_unitPowSet_three_of_primePow hp13 (by decide) (by decide) 2
      (le_natCard_isUnit_of_le_countP_not_dvd hp13 (by decide) (by decide))
  · have hp19 : Nat.Prime 19 := by decide
    have h19 : 3 ≤ Nat.card {i : Fin ([1, 2, 3] : List (ZMod 19)).length //
        IsUnit ([1, 2, 3] : List (ZMod 19))[i]} := by
      have hcnt : 3 ≤ ([1, 2, 3] : List (ZMod (19 ^ 1))).countP (fun x ↦ decide (¬ 19 ∣ x.val)) :=
        by decide
      simpa only [pow_one] using le_natCard_isUnit_of_le_countP_not_dvd hp19 (le_refl 1) hcnt
    exact isWeightedZeroSum_unitPowSet_three_of_prime hp19 (by decide) (by decide) (by decide) h19

end Witnesses

end ZMod
