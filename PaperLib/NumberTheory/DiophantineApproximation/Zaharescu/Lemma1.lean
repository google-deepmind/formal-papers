/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.Zaharescu.Lemma1Aux

/-!
# Zaharescu's Lemma 1

A shifted sieve and the Burgess bound give a small positive representative of the form
`a * c^2` modulo `q`. The argument uses the quadratic Weil bound via `QuadraticWeilHyp`.

See A. Zaharescu, *Small values of $n^2 \alpha \pmod{1}$*, Invent. Math. 121 (1995), Lemma 1.
-/

public section

open scoped BigOperators
open Finset Real

namespace Zaharescu

/-- Shifted count of `x ∈ Icc 1 X` such that `p ∤ (M + x)` for all `p ∈ s`. -/
@[expose] noncomputable def shiftedCoprimeCount (s : Finset ℕ) (M : ℤ) (X : ℕ) : ℕ :=
  ((Finset.Icc (1 : ℕ) X).filter fun x : ℕ => ∀ p ∈ s, ¬ ((p : ℤ) ∣ (M + (x : ℤ)))).card

/-- Bijection between `{x ∈ Icc 1 X | p ∣ (M + x)}` and `Icc 1 Y` for some `Y ≤ X`
satisfying `|Y - X / p| ≤ 1`, preserving divisibility by all primes `q ≠ p` after removing `p`. -/
private lemma shifted_div_block {p : ℕ} (hp : p.Prime) (M : ℤ) (X : ℕ) :
    ∃ (M' : ℤ) (Y : ℕ),
      Y ≤ X ∧ |(Y : ℝ) - (X : ℝ) / (p : ℝ)| ≤ 1 ∧
      ∃ e : ℕ → ℕ,
        (∀ y ∈ Finset.Icc (1 : ℕ) Y,
          e y ∈ (Finset.Icc (1 : ℕ) X).filter (fun x : ℕ => (p : ℤ) ∣ (M + (x : ℤ)))) ∧
        (∀ y1 ∈ Finset.Icc (1 : ℕ) Y, ∀ y2 ∈ Finset.Icc (1 : ℕ) Y, e y1 = e y2 → y1 = y2) ∧
        (∀ x ∈ (Finset.Icc (1 : ℕ) X).filter (fun x : ℕ => (p : ℤ) ∣ (M + (x : ℤ))),
          ∃ y ∈ Finset.Icc (1 : ℕ) Y, e y = x) ∧
        (∀ y ∈ Finset.Icc (1 : ℕ) Y, M + (e y : ℤ) = (p : ℤ) * (M' + (y : ℤ))) := by
  have hp_pos : 0 < p := hp.pos
  have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp_pos
  -- First residue r ∈ {1, ..., p} with p ∣ (M + r)
  let r0 : ℕ := Int.toNat (((-M - 1) % (p : ℤ)) + 1)
  have hmod_nn : 0 ≤ (-M - 1) % (p : ℤ) := Int.emod_nonneg _ (ne_of_gt hpZ)
  have hmod_lt : (-M - 1) % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos _ hpZ
  have hr0_val : (r0 : ℤ) = ((-M - 1) % (p : ℤ)) + 1 := Int.toNat_of_nonneg (by linarith)
  have hr0_pos : 1 ≤ r0 := by omega
  have hr0_le : r0 ≤ p := by omega
  have hp_dvd_Mr0 : (p : ℤ) ∣ (M + (r0 : ℤ)) := by
    have h1 : (M + (r0 : ℤ)) = ((-M - 1) % (p : ℤ)) - (-M - 1) := by linarith
    rw [h1]
    have h2 := Int.emod_add_mul_ediv (-M - 1) (p : ℤ)
    refine ⟨-((-M - 1) / (p : ℤ)), ?_⟩
    linarith
  rcases hp_dvd_Mr0 with ⟨q0, hq0⟩
  let M' : ℤ := q0 - 1
  let Y : ℕ := if X < r0 then 0 else (X - r0) / p + 1
  have hY_le_X : Y ≤ X := by
    dsimp only [Y]
    split_ifs with hlt
    · omega
    · have h1 : (X - r0) / p ≤ X - r0 := Nat.div_le_self _ _
      omega
  have hY_approx : |(Y : ℝ) - (X : ℝ) / (p : ℝ)| ≤ 1 := by
    have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
    dsimp only [Y]
    split_ifs with hlt
    · rw [Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      rw [div_le_one hpR]
      exact_mod_cast (by omega : X ≤ p)
    · push Not at hlt
      have hdiv_le : ((X - r0) / p) * p ≤ X - r0 := Nat.div_mul_le_self _ _
      have hlt_div : X - r0 < ((X - r0) / p + 1) * p := by
        have := Nat.div_add_mod (X - r0) p
        have := Nat.mod_lt (X - r0) hp_pos
        nlinarith
      have hlow : (X : ℝ) - (p : ℝ) ≤ ((((X - r0) / p + 1 : ℕ) : ℝ)) * (p : ℝ) := by
        have : X ≤ ((X - r0) / p + 1) * p + p := by omega
        have h1 : (X : ℝ) ≤ ((((X - r0) / p + 1 : ℕ) : ℝ)) * (p : ℝ) + (p : ℝ) := by
          exact_mod_cast this
        linarith
      have hup : ((((X - r0) / p + 1 : ℕ) : ℝ)) * (p : ℝ) ≤ (X : ℝ) + (p : ℝ) := by
        have hsub : X - r0 ≤ X := Nat.sub_le X r0
        have : ((X - r0) / p + 1) * p ≤ X + p := by nlinarith
        exact_mod_cast this
      rw [abs_le]
      constructor
      · rw [← div_le_iff₀ hpR] at hlow
        have : ((X : ℝ) - (p : ℝ)) / (p : ℝ) = (X : ℝ) / (p : ℝ) - 1 := by field_simp
        linarith
      · rw [← le_div_iff₀ hpR] at hup
        have : ((X : ℝ) + (p : ℝ)) / (p : ℝ) = (X : ℝ) / (p : ℝ) + 1 := by field_simp
        linarith
  let e : ℕ → ℕ := fun y => r0 + p * (y - 1)
  refine ⟨M', Y, hY_le_X, hY_approx, e, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rw [Finset.mem_Icc] at hy
    rw [Finset.mem_filter, Finset.mem_Icc]
    have hX_ge : r0 ≤ X := by
      by_contra hlt
      have hY0 : Y = 0 := by simp [Y, show X < r0 by omega]
      omega
    have hY_eq : Y = (X - r0) / p + 1 := by simp [Y, show ¬ X < r0 by omega]
    refine ⟨⟨by dsimp only [e]; omega, ?_⟩, ?_⟩
    · dsimp only [e]
      have hy1 : y - 1 ≤ (X - r0) / p := by omega
      have hmul : p * (y - 1) ≤ p * ((X - r0) / p) := Nat.mul_le_mul_left p hy1
      have hdiv : p * ((X - r0) / p) ≤ X - r0 := Nat.mul_div_le (X - r0) p
      omega
    · refine ⟨M' + (y : ℤ), ?_⟩
      dsimp only [e, M']
      have hy1 : ((y - 1 : ℕ) : ℤ) = (y : ℤ) - 1 := by omega
      push_cast
      rw [hy1]
      linarith
  · intro y1 hy1 y2 hy2 heq
    rw [Finset.mem_Icc] at hy1 hy2
    dsimp only [e] at heq
    have : p * (y1 - 1) = p * (y2 - 1) := by omega
    have := Nat.eq_of_mul_eq_mul_left hp_pos this
    omega
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_Icc] at hx
    have hdvd_diff : (p : ℤ) ∣ ((x : ℤ) - (r0 : ℤ)) := by
      have h1 : (x : ℤ) - (r0 : ℤ) = (M + (x : ℤ)) - (M + (r0 : ℤ)) := by ring
      rw [h1]
      exact dvd_sub hx.2 ⟨q0, hq0⟩
    rcases hdvd_diff with ⟨t, ht⟩
    have ht_nn : 0 ≤ t := by
      by_contra hneg
      push Not at hneg
      have hle : t ≤ -1 := by omega
      have : (x : ℤ) - (r0 : ℤ) ≤ -(p : ℤ) := by nlinarith
      omega
    let y : ℕ := Int.toNat t + 1
    have hy_eq : (y - 1 : ℕ) = Int.toNat t := by omega
    have hxr0 : r0 ≤ x := by nlinarith
    have hX_ge : r0 ≤ X := by omega
    have hY_eq : Y = (X - r0) / p + 1 := by simp [Y, show ¬ X < r0 by omega]
    have hx_eq : x = r0 + p * Int.toNat t := by
      have : (x : ℤ) = (r0 : ℤ) + (p : ℤ) * (Int.toNat t : ℤ) := by
        rw [Int.toNat_of_nonneg ht_nn]; linarith
      exact_mod_cast this
    refine ⟨y, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, by dsimp only [e]; rw [hy_eq, hx_eq]⟩
    rw [hY_eq]
    have hsub : r0 + (X - r0) = X := Nat.add_sub_of_le hX_ge
    have hxle : x ≤ X := hx.1.2
    have : Int.toNat t ≤ (X - r0) / p :=
      (Nat.le_div_iff_mul_le hp_pos).mpr (by nlinarith)
    omega
  · intro y hy
    rw [Finset.mem_Icc] at hy
    dsimp only [e, M']
    have hy1 : ((y - 1 : ℕ) : ℤ) = (y : ℤ) - 1 := by omega
    push_cast
    rw [hy1]
    linarith

/-- Bound the error in the sieve count on any translated interval. -/
lemma abs_shiftedCoprimeCount_sub_le (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ∀ (M : ℤ) (X : ℕ),
      |(shiftedCoprimeCount s M X : ℝ) - (X : ℝ) * ∏ p ∈ s, (1 - 1 / (p : ℝ))| ≤
        (2 : ℝ) ^ s.card - 1 := by
  induction s using Finset.induction_on with
  | empty =>
    intro M X
    simp [shiftedCoprimeCount, Nat.card_Icc]
  | insert p s hnot ih =>
    intro M X
    have hp : p.Prime := hs p (Finset.mem_insert_self p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    obtain ⟨M', Y, _, hY_approx, e, he_mem, he_inj, he_surj, he_mul⟩ := shifted_div_block hp M X
    have hrec : shiftedCoprimeCount (insert p s) M X + shiftedCoprimeCount s M' Y =
        shiftedCoprimeCount s M X := by
      unfold shiftedCoprimeCount
      let T := (Finset.Icc (1 : ℕ) X).filter fun x : ℕ => ∀ q ∈ s, ¬ ((q : ℤ) ∣ (M + (x : ℤ)))
      let T1 := T.filter fun x : ℕ => ¬ ((p : ℤ) ∣ (M + (x : ℤ)))
      let T2 := T.filter fun x : ℕ => (p : ℤ) ∣ (M + (x : ℤ))
      have hT1 : T1 = (Finset.Icc (1 : ℕ) X).filter fun x : ℕ =>
          ∀ q ∈ insert p s, ¬ ((q : ℤ) ∣ (M + (x : ℤ))) := by
        ext x; simp only [T1, T, Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨⟨hx, hs''⟩, hnp⟩ => ⟨hx, fun q hq => by
            rcases hq with rfl | hq' <;> [exact hnp; exact hs'' q hq']⟩,
          fun ⟨hx, hins⟩ => ⟨⟨hx, fun q hq => hins q (Or.inr hq)⟩, hins p (Or.inl rfl)⟩⟩
      have hpart : T1.card + T2.card = T.card := by
        simpa [T1, T2, add_comm] using Finset.card_filter_add_card_filter_not (s := T)
          (p := fun x => (p : ℤ) ∣ (M + (x : ℤ)))
      have hT2_eq : ((Finset.Icc (1 : ℕ) Y).filter fun y : ℕ =>
          ∀ q ∈ s, ¬ ((q : ℤ) ∣ (M' + (y : ℤ)))).card =
          T2.card := by
        refine Finset.card_bij (fun y _ => e y) ?_ ?_ ?_
        · intro y hy
          rw [Finset.mem_filter] at hy
          have hem := Finset.mem_filter.mp (he_mem y hy.1)
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_filter.mpr ⟨hem.1, fun q hq hqdiv => ?_⟩, hem.2⟩
          rw [he_mul y hy.1] at hqdiv
          have hq_prime : q.Prime := hs' q hq
          have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq_prime
          rcases hqZ.dvd_or_dvd hqdiv with hqp | hqM'
          · have hqpN : q ∣ p := Int.ofNat_dvd.mp hqp
            have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq_prime hp).mp hqpN
            exact hnot (heq ▸ hq)
          · exact hy.2 q hq hqM'
        · intro y1 hy1 y2 hy2 heq
          exact he_inj y1 (Finset.mem_filter.mp hy1).1 y2 (Finset.mem_filter.mp hy2).1 heq
        · intro x hx
          rw [Finset.mem_filter] at hx
          have hxT := Finset.mem_filter.mp hx.1
          obtain ⟨y, hyI, hey⟩ := he_surj x (Finset.mem_filter.mpr ⟨hxT.1, hx.2⟩)
          refine ⟨y, Finset.mem_filter.mpr ⟨hyI, fun q hq hqM' => ?_⟩, hey⟩
          have hqdiv : (q : ℤ) ∣ (M + (x : ℤ)) := by
            rw [← hey, he_mul y hyI]
            exact dvd_mul_of_dvd_right hqM' (p : ℤ)
          exact hxT.2 q hq hqdiv
      rw [← hT1, hT2_eq]
      exact hpart
    have hrecR : (shiftedCoprimeCount (insert p s) M X : ℝ) =
        (shiftedCoprimeCount s M X : ℝ) - (shiftedCoprimeCount s M' Y : ℝ) := by
      have : (shiftedCoprimeCount (insert p s) M X : ℝ) + (shiftedCoprimeCount s M' Y : ℝ) =
          (shiftedCoprimeCount s M X : ℝ) := by exact_mod_cast hrec
      linarith
    let P := ∏ q ∈ s, (1 - 1 / (q : ℝ))
    have hP_nn : 0 ≤ P := Finset.prod_nonneg fun q hq => by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hs' q hq).one_le
      have : (1 : ℝ) / (q : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hq1
      linarith
    have hP_le1 : P ≤ 1 := by
      calc
        P ≤ ∏ _q ∈ s, (1 : ℝ) := prod_le_prod_nonneg s _ _
              (fun q hq => by
                have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hs' q hq).one_le
                have : (1 : ℝ) / (q : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hq1
                linarith)
              (fun q _ => by
                have h0 : (0 : ℝ) ≤ 1 / (q : ℝ) := by positivity
                linarith)
        _ = 1 := by simp
    have hsplit : (shiftedCoprimeCount (insert p s) M X : ℝ) -
        (X : ℝ) * ∏ q ∈ insert p s, (1 - 1 / (q : ℝ)) =
        ((shiftedCoprimeCount s M X : ℝ) - (X : ℝ) * P) -
        ((shiftedCoprimeCount s M' Y : ℝ) - (Y : ℝ) * P) +
        ((X : ℝ) / (p : ℝ) - (Y : ℝ)) * P := by
      rw [hrecR, Finset.prod_insert hnot]
      ring
    rw [hsplit, Finset.card_insert_of_notMem hnot, pow_succ]
    have h1 := ih hs' M X
    have h2 := ih hs' M' Y
    have h3 : |((X : ℝ) / (p : ℝ) - (Y : ℝ)) * P| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hP_nn, abs_sub_comm]
      calc
        |(Y : ℝ) - (X : ℝ) / (p : ℝ)| * P ≤ 1 * 1 := mul_le_mul hY_approx hP_le1 hP_nn zero_le_one
        _ = 1 := one_mul 1
    calc
      |((shiftedCoprimeCount s M X : ℝ) - (X : ℝ) * P) -
          ((shiftedCoprimeCount s M' Y : ℝ) - (Y : ℝ) * P) +
          ((X : ℝ) / (p : ℝ) - (Y : ℝ)) * P|
          ≤ |((shiftedCoprimeCount s M X : ℝ) - (X : ℝ) * P) -
              ((shiftedCoprimeCount s M' Y : ℝ) - (Y : ℝ) * P)| +
            |((X : ℝ) / (p : ℝ) - (Y : ℝ)) * P| := abs_add_le _ _
      _ ≤ |(shiftedCoprimeCount s M X : ℝ) - (X : ℝ) * P| +
          |(shiftedCoprimeCount s M' Y : ℝ) - (Y : ℝ) * P| +
          |((X : ℝ) / (p : ℝ) - (Y : ℝ)) * P| := by
            linarith [abs_sub ((shiftedCoprimeCount s M X : ℝ) - (X : ℝ) * P)
              ((shiftedCoprimeCount s M' Y : ℝ) - (Y : ℝ) * P)]
      _ ≤ ((2 : ℝ) ^ s.card - 1) + ((2 : ℝ) ^ s.card - 1) + 1 := by linarith
      _ = (2 : ℝ) ^ s.card * 2 - 1 := by ring

/-- Sifting by each prime coprime to the modulus costs at most a factor of two. -/
lemma abs_sum_shifted_coprime_le {m : ℕ} (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ Nat.Coprime p m) {B : ℝ} (_hB : 0 ≤ B) :
    ∀ (M : ℤ) (X : ℕ),
      (∀ (M' : ℤ) (Y : ℕ), Y ≤ X → |shiftedCharSum m M' Y| ≤ B) →
      |∑ x ∈ (Finset.Icc (1 : ℕ) X).filter (fun x : ℕ => ∀ p ∈ s, ¬ ((p : ℤ) ∣ (M + (x : ℤ)))),
        (jacobiSym (M + (x : ℤ)) m : ℝ)| ≤ (2 : ℝ) ^ s.card * B := by
  induction s using Finset.induction_on with
  | empty =>
    intro M X hbound
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.filter_true,
      Finset.card_empty, pow_zero, one_mul]
    exact hbound M X le_rfl
  | insert p s hnot ih =>
    intro M X hbound
    have hp : p.Prime := (hs p (Finset.mem_insert_self p s)).1
    have hs' : ∀ q ∈ s, q.Prime ∧ Nat.Coprime q m := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    obtain ⟨M', Y, hY_le_X, _, e, he_mem, he_inj, he_surj, he_mul⟩ := shifted_div_block hp M X
    let T := (Finset.Icc (1 : ℕ) X).filter fun x : ℕ => ∀ q ∈ s, ¬ ((q : ℤ) ∣ (M + (x : ℤ)))
    let T1 := T.filter fun x : ℕ => ¬ ((p : ℤ) ∣ (M + (x : ℤ)))
    let T2 := T.filter fun x : ℕ => (p : ℤ) ∣ (M + (x : ℤ))
    have hT1 : T1 = (Finset.Icc (1 : ℕ) X).filter fun x : ℕ =>
        ∀ q ∈ insert p s, ¬ ((q : ℤ) ∣ (M + (x : ℤ))) := by
      ext x; simp only [T1, T, Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨⟨hx, hs''⟩, hnp⟩ => ⟨hx, fun q hq => by
          rcases hq with rfl | hq' <;> [exact hnp; exact hs'' q hq']⟩,
        fun ⟨hx, hins⟩ => ⟨⟨hx, fun q hq => hins q (Or.inr hq)⟩, hins p (Or.inl rfl)⟩⟩
    have hsum_split : ∑ x ∈ T1, (jacobiSym (M + (x : ℤ)) m : ℝ) =
        (∑ x ∈ T, (jacobiSym (M + (x : ℤ)) m : ℝ)) -
        (∑ x ∈ T2, (jacobiSym (M + (x : ℤ)) m : ℝ)) := by
      have hpart := Finset.sum_filter_add_sum_filter_not T (fun x => (p : ℤ) ∣ (M + (x : ℤ)))
        (fun x => (jacobiSym (M + (x : ℤ)) m : ℝ))
      dsimp only [T1, T2]
      linarith
    have hT2_eq : ∑ x ∈ T2, (jacobiSym (M + (x : ℤ)) m : ℝ) =
        (jacobiSym (p : ℤ) m : ℝ) *
        ∑ y ∈ (Finset.Icc (1 : ℕ) Y).filter (fun y : ℕ => ∀ q ∈ s, ¬ ((q : ℤ) ∣ (M' + (y : ℤ)))),
          (jacobiSym (M' + (y : ℤ)) m : ℝ) := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun y _ => e y) ?_ ?_ ?_ ?_
      · intro y hy
        rw [Finset.mem_filter] at hy
        have hem := Finset.mem_filter.mp (he_mem y hy.1)
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_filter.mpr ⟨hem.1, fun q hq hqdiv => ?_⟩, hem.2⟩
        rw [he_mul y hy.1] at hqdiv
        have hq_prime : q.Prime := (hs' q hq).1
        have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq_prime
        rcases hqZ.dvd_or_dvd hqdiv with hqp | hqM'
        · have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq_prime hp).mp (Int.ofNat_dvd.mp hqp)
          exact hnot (heq ▸ hq)
        · exact hy.2 q hq hqM'
      · intro y1 hy1 y2 hy2 heq
        exact he_inj y1 (Finset.mem_filter.mp hy1).1 y2 (Finset.mem_filter.mp hy2).1 heq
      · intro x hx
        rw [Finset.mem_filter] at hx
        have hxT := Finset.mem_filter.mp hx.1
        obtain ⟨y, hyI, hey⟩ := he_surj x (Finset.mem_filter.mpr ⟨hxT.1, hx.2⟩)
        refine ⟨y, Finset.mem_filter.mpr ⟨hyI, fun q hq hqM' => ?_⟩, hey⟩
        have hqdiv : (q : ℤ) ∣ (M + (x : ℤ)) := by
          rw [← hey, he_mul y hyI]
          exact dvd_mul_of_dvd_right hqM' (p : ℤ)
        exact hxT.2 q hq hqdiv
      · intro y hy
        rw [he_mul y (Finset.mem_filter.mp hy).1, jacobiSym.mul_left]
        push_cast; rfl
    have h1 : |∑ x ∈ T, (jacobiSym (M + (x : ℤ)) m : ℝ)| ≤ (2 : ℝ) ^ s.card * B :=
      ih hs' M X hbound
    have h2 : |∑ x ∈ T2, (jacobiSym (M + (x : ℤ)) m : ℝ)| ≤ (2 : ℝ) ^ s.card * B := by
      rw [hT2_eq, abs_mul]
      have hihY := ih hs' M' Y (fun M'' Z hZY => hbound M'' Z (hZY.trans hY_le_X))
      calc
        |(jacobiSym (p : ℤ) m : ℝ)| * _ ≤ 1 * ((2 : ℝ) ^ s.card * B) :=
          mul_le_mul (abs_jacobiSym_le_one _ _) hihY (abs_nonneg _) zero_le_one
        _ = (2 : ℝ) ^ s.card * B := one_mul _
    rw [← hT1, hsum_split, Finset.card_insert_of_notMem hnot, pow_succ]
    calc
      |(∑ x ∈ T, (jacobiSym (M + (x : ℤ)) m : ℝ)) -
          (∑ x ∈ T2, (jacobiSym (M + (x : ℤ)) m : ℝ))|
          ≤ |∑ x ∈ T, (jacobiSym (M + (x : ℤ)) m : ℝ)| +
            |∑ x ∈ T2, (jacobiSym (M + (x : ℤ)) m : ℝ)| := abs_sub _ _
      _ ≤ (2 : ℝ) ^ s.card * B + (2 : ℝ) ^ s.card * B := add_le_add h1 h2
      _ = (2 : ℝ) ^ s.card * 2 * B := by ring

/-- **Zaharescu's Lemma 1** (conditional on `QuadraticWeilHyp`):
For every `ε > 0`, there is `C > 0` such that for every `q ≥ 1` and `a : ℤ` with `Int.gcd a q = 1`,
there exist `h, c : ℕ` with `1 ≤ h ≤ C * q^(1/4 + ε)` and `a * c^2 ≡ h [ZMOD q]`. -/
theorem zaharescu_lemma1_coprime (hWeil : QuadraticWeilHyp) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (a : ℤ), 1 ≤ q → Int.gcd a q = 1 →
      ∃ (h c : ℕ), 1 ≤ h ∧ (h : ℝ) ≤ C * (q : ℝ) ^ (1 / 4 + ε) ∧
        Nat.Coprime h q ∧ a * (c : ℤ) ^ 2 ≡ (h : ℤ) [ZMOD q] := by
  let δ : ℝ := min ε (1 / 16)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδ_le : δ ≤ ε := min_le_left _ _
  obtain ⟨η, hη, D1, _, hBurg⟩ := burgess_squarefree_any_length hWeil (δ := δ / 2) (by positivity)
  let ε1 : ℝ := min (δ / 4) (η / 8)
  have hε1 : 0 < ε1 := lt_min (by positivity) (by positivity)
  obtain ⟨C8, hC8, hpf8⟩ := primeFactors_pow_le 8 (by norm_num) hε1
  obtain ⟨C2, hC2, hpf2⟩ := primeFactors_pow_le 2 (by norm_num) hε1
  -- Threshold Q0 for large q
  obtain ⟨N1, _, hN1⟩ := eventually_le_rpow (C := 16 * C8) (α := δ / 4) (by positivity)
  obtain ⟨N2, _, hN2⟩ := eventually_le_rpow (C := (D1 : ℝ)) (α := (1 / 4 : ℝ)) (by norm_num)
  obtain ⟨N3, _, hN3⟩ := eventually_le_rpow (C := 8 * C8) (α := η / 8) (by positivity)
  obtain ⟨N4, _, hN4⟩ := eventually_le_rpow (C := 4 * C2 ^ 2) (α := (1 / 4 : ℝ)) (by norm_num)
  obtain ⟨N5, _, hN5⟩ := eventually_le_rpow (C := 16) (α := (1 / 4 : ℝ)) (by norm_num)
  let Q0 : ℕ := max (max (max N1 N2) (max N3 N4)) (max N5 16)
  -- The least positive residue of a suffices when q < Q0.
  let C : ℝ := max (Q0 : ℝ) 16
  refine ⟨C, by positivity, fun q a hq hgcd => ?_⟩
  by_cases hq_small : q < Q0
  · -- Small q < Q0: take c = 1, h = (a mod q) ∈ [1, q]
    have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
    let r : ℕ := Int.toNat (a % (q : ℤ))
    have hr_lt : r < q := by
      have := Int.emod_lt_of_pos a hqZ
      have := Int.emod_nonneg a (ne_of_gt hqZ)
      omega
    let h : ℕ := if r = 0 then q else r
    have hh1 : 1 ≤ h := by dsimp only [h]; split_ifs <;> omega
    have hh_le_q : h ≤ q := by dsimp only [h]; split_ifs <;> omega
    have hh_mod : a * (1 : ℤ) ^ 2 ≡ (h : ℤ) [ZMOD q] := by
      rw [one_pow, mul_one]
      have hmod_r : a ≡ (r : ℤ) [ZMOD q] := by
        have hr_eq : (r : ℤ) = a % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg a (ne_of_gt hqZ))
        rw [hr_eq]
        exact (Int.mod_modEq a (q : ℤ)).symm
      dsimp only [h]
      split_ifs with hr0
      · rw [hr0] at hmod_r
        exact hmod_r.trans (by simp [Int.ModEq])
      · exact hmod_r
    have hcop_hq : Nat.Coprime h q := by
      have ha_mod_h : a ≡ (h : ℤ) [ZMOD q] := by simpa using hh_mod
      have hgcd_eq : Int.gcd (h : ℤ) q = Int.gcd a q := by
        have hdvd : (q : ℤ) ∣ (h : ℤ) - a := Int.modEq_iff_dvd.mp ha_mod_h
        obtain ⟨k, hk⟩ := hdvd
        have h1 : (h : ℤ) = a + (q : ℤ) * k := by linarith
        have hgcd1 : Int.gcd (h : ℤ) q = Int.gcd a q := by
          rw [h1]
          apply Nat.dvd_antisymm
          · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
            have hd1 : ((Int.gcd (a + (q : ℤ) * k) q : ℕ) : ℤ) ∣ a + (q : ℤ) * k :=
              Int.gcd_dvd_left _ _
            have hd2 : ((Int.gcd (a + (q : ℤ) * k) q : ℕ) : ℤ) ∣ (q : ℤ) := Int.gcd_dvd_right _ _
            have hd3 : ((Int.gcd (a + (q : ℤ) * k) q : ℕ) : ℤ) ∣ a := by
              have := dvd_sub hd1 (dvd_mul_of_dvd_left hd2 k)
              simpa using this
            exact Int.natCast_dvd.mp hd3
          · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
            have hd1 : ((Int.gcd a q : ℕ) : ℤ) ∣ a := Int.gcd_dvd_left _ _
            have hd2 : ((Int.gcd a q : ℕ) : ℤ) ∣ (q : ℤ) := Int.gcd_dvd_right _ _
            exact Int.natCast_dvd.mp (dvd_add hd1 (dvd_mul_of_dvd_left hd2 k))
        exact hgcd1
      rw [Nat.Coprime]
      have : Int.gcd (h : ℤ) q = 1 := hgcd_eq.trans hgcd
      simpa [Int.gcd] using this
    refine ⟨h, 1, hh1, ?_, hcop_hq, hh_mod⟩
    have hqR1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hpow1 : (1 : ℝ) ≤ (q : ℝ) ^ (1 / 4 + ε) := Real.one_le_rpow hqR1 (by positivity)
    have hh_le_C : (h : ℝ) ≤ C := by
      have : (h : ℝ) ≤ (Q0 : ℝ) := by exact_mod_cast (by omega : h ≤ Q0)
      exact this.trans (le_max_left _ _)
    calc
      (h : ℝ) ≤ C * 1 := by linarith
      _ ≤ C * (q : ℝ) ^ (1 / 4 + ε) := mul_le_mul_of_nonneg_left hpow1 (by positivity)
  · -- Large q ≥ Q0
    push Not at hq_small
    have hq0 : q ≠ 0 := by omega
    have hqR1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
    let D : ℕ := ∏ p ∈ q.primeFactors.erase 2, p
    have hD_dvd : D ∣ q := by
      calc
        D ∣ ∏ p ∈ q.primeFactors, p :=
          Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset 2 _)
        _ ∣ q := Nat.prod_primeFactors_dvd q
    have hD_pos : 0 < D := Nat.pos_of_dvd_of_pos hD_dvd (by omega)
    have hD_le_q : D ≤ q := Nat.le_of_dvd (by omega) hD_dvd
    have hD_sqf : Squarefree D := by
      have haux : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → Squarefree (∏ p ∈ s, p) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert p s hp ih =>
          intro hs
          rw [Finset.prod_insert hp]
          have hp_prime : p.Prime := hs p (Finset.mem_insert_self p s)
          have hs_prime : ∀ r ∈ s, r.Prime := fun r hr => hs r (Finset.mem_insert_of_mem hr)
          have hcop : Nat.Coprime p (∏ r ∈ s, r) := by
            refine Nat.Coprime.prod_right fun r hr => ?_
            exact (Nat.coprime_primes hp_prime (hs_prime r hr)).mpr (fun heq => hp (heq ▸ hr))
          exact (Nat.squarefree_mul hcop).mpr ⟨hp_prime.squarefree, ih hs_prime⟩
      exact haux _ fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    have hD_odd : Odd D := by
      refine Nat.odd_iff.mpr ?_
      by_contra h2
      have h2_dvd : 2 ∣ D := Nat.dvd_of_mod_eq_zero (by omega)
      have h2_mem : ∃ p ∈ q.primeFactors.erase 2, 2 ∣ p := by
        have haux : ∀ s : Finset ℕ, 2 ∣ ∏ p ∈ s, p → ∃ p ∈ s, 2 ∣ p := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro h1; exact absurd (Nat.dvd_one.mp h1) (by decide)
          | insert p s hp ih =>
            intro h1; rw [Finset.prod_insert hp] at h1
            rcases Nat.prime_two.dvd_mul.mp h1 with h2p | h2s
            · exact ⟨p, Finset.mem_insert_self p s, h2p⟩
            · obtain ⟨r, hr, h2r⟩ := ih h2s
              exact ⟨r, Finset.mem_insert_of_mem hr, h2r⟩
        exact haux _ h2_dvd
      obtain ⟨p, hp, h2p⟩ := h2_mem
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
      have heq : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_prime).mp h2p
      exact (Finset.mem_erase.mp hp).1 heq.symm
    have hD_pf : D.primeFactors = q.primeFactors.erase 2 := by
      ext p
      constructor
      · intro hp
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hp_dvd : p ∣ D := Nat.dvd_of_mem_primeFactors hp
        have hp2 : p ≠ 2 := by
          intro h2; rw [h2] at hp_dvd
          exact (Nat.not_even_iff_odd.mpr hD_odd) (even_iff_two_dvd.mpr hp_dvd)
        exact Finset.mem_erase.mpr
          ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd.trans hD_dvd, hq0⟩⟩
      · intro hp
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
        exact Nat.mem_primeFactors.mpr ⟨hp_prime, Finset.dvd_prod_of_mem _ hp, hD_sqf.ne_zero⟩
    -- Residue r0 = a % 8 ∈ {0, ..., 7}, and M0 ≡ 8⁻¹ * r0 (mod D)
    let r0 : ℕ := Int.toNat (a % 8)
    have hr0_eq : (r0 : ℤ) = a % 8 := Int.toNat_of_nonneg (Int.emod_nonneg a (by norm_num))
    have hr0_lt : r0 < 8 := by
      have := Int.emod_lt_of_pos a (by norm_num : (0 : ℤ) < 8)
      omega
    have hcop8D : Nat.Coprime 8 D := by
      have h2D : Nat.Coprime 2 D := Nat.prime_two.coprime_iff_not_dvd.mpr (by
        intro h2; exact (Nat.not_even_iff_odd.mpr hD_odd) (even_iff_two_dvd.mpr h2))
      simpa [show (8 : ℕ) = 2 ^ 3 by norm_num] using h2D.pow_left 3
    let inv8 : ℤ := Nat.gcdA 8 D
    have hinv8 : 8 * inv8 ≡ 1 [ZMOD D] := by
      have hbez := Nat.gcd_eq_gcd_ab 8 D
      rw [hcop8D.gcd_eq_one] at hbez
      rw [Int.modEq_iff_dvd]
      refine ⟨Nat.gcdB 8 D, ?_⟩
      dsimp only [inv8]
      push_cast at hbez; linarith
    let M0 : ℤ := inv8 * (r0 : ℤ)
    let X : ℕ := Nat.floor ((q : ℝ) ^ (1 / 4 + δ))
    have hX_up : (X : ℝ) ≤ (q : ℝ) ^ (1 / 4 + δ) := Nat.floor_le (by positivity)
    have hX_low : (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 4 + δ) ≤ (X : ℝ) := by
      have hge2 : (2 : ℝ) ≤ (q : ℝ) ^ (1 / 4 + δ) := by
        have h1 : (16 : ℝ) ≤ (q : ℝ) ^ (1 / 4 : ℝ) := hN5 q (by omega)
        have h2 : (q : ℝ) ^ (1 / 4 : ℝ) ≤ (q : ℝ) ^ (1 / 4 + δ) :=
          Real.rpow_le_rpow_of_exponent_le hqR1 (by linarith)
        linarith
      have hlt : (q : ℝ) ^ (1 / 4 + δ) < (X : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith
    have hX1 : 1 ≤ X := by
      have hge2 : (2 : ℝ) ≤ (q : ℝ) ^ (1 / 4 + δ) := by
        have h1 : (16 : ℝ) ≤ (q : ℝ) ^ (1 / 4 : ℝ) := hN5 q (by omega)
        have h2 : (q : ℝ) ^ (1 / 4 : ℝ) ≤ (q : ℝ) ^ (1 / 4 + δ) :=
          Real.rpow_le_rpow_of_exponent_le hqR1 (by linarith)
        linarith
      have : (1 : ℝ) ≤ (X : ℝ) := by linarith
      exact_mod_cast this
    -- Show the sieved character sum over x ∈ S_cop is strictly positive
    let S_cop := (Finset.Icc (1 : ℕ) X).filter fun x : ℕ =>
      ∀ p ∈ D.primeFactors, ¬ ((p : ℤ) ∣ (M0 + (x : ℤ)))
    let b0 : ℤ := 8 * a
    have hmain : (X : ℝ) / (2 * (2 : ℝ) ^ D.primeFactors.card) ≤ (S_cop.card : ℝ) := by
      have herr := abs_shiftedCoprimeCount_sub_le D.primeFactors
        (fun p hp => Nat.prime_of_mem_primeFactors hp) M0 X
      have hlow : (X : ℝ) * ∏ p ∈ D.primeFactors, (1 - 1 / (p : ℝ)) -
          ((2 : ℝ) ^ D.primeFactors.card - 1) ≤ (S_cop.card : ℝ) := by
        have := (abs_le.mp herr).1
        unfold shiftedCoprimeCount at this
        linarith
      have hprod_ge : (1 / (2 : ℝ)) ^ D.primeFactors.card ≤
          ∏ p ∈ D.primeFactors, (1 - 1 / (p : ℝ)) := by
        calc
          (1 / (2 : ℝ)) ^ D.primeFactors.card = ∏ _p ∈ D.primeFactors, (1 / (2 : ℝ)) := by simp
          _ ≤ ∏ p ∈ D.primeFactors, (1 - 1 / (p : ℝ)) := by
              refine prod_le_prod_nonneg _ _ _ (fun _ _ => by norm_num) fun p hp => ?_
              have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
                exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
              have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
              linarith
      have h1 : (X : ℝ) / (2 : ℝ) ^ D.primeFactors.card ≤
          (X : ℝ) * ∏ p ∈ D.primeFactors, (1 - 1 / (p : ℝ)) := by
        rw [div_eq_mul_inv, ← one_div, ← one_div_pow]
        exact mul_le_mul_of_nonneg_left hprod_ge (Nat.cast_nonneg X)
      have h2D : (2 : ℝ) ^ D.primeFactors.card ≤ C2 * (q : ℝ) ^ ε1 := by
        calc
          (2 : ℝ) ^ D.primeFactors.card ≤ C2 * (D : ℝ) ^ ε1 := hpf2 D hD_pos
          _ ≤ C2 * (q : ℝ) ^ ε1 :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg D)
                (by exact_mod_cast hD_le_q) (le_of_lt hε1)) (le_of_lt hC2)
      have h2D_sq : 2 * ((2 : ℝ) ^ D.primeFactors.card) ^ 2 ≤ (X : ℝ) := by
        have hsq : ((2 : ℝ) ^ D.primeFactors.card) ^ 2 ≤ C2 ^ 2 * (q : ℝ) ^ (2 * ε1) := by
          calc
            ((2 : ℝ) ^ D.primeFactors.card) ^ 2 ≤ (C2 * (q : ℝ) ^ ε1) ^ 2 :=
              pow_le_pow_left₀ (by positivity) h2D 2
            _ = C2 ^ 2 * ((q : ℝ) ^ ε1) ^ 2 := mul_pow _ _ _
            _ = C2 ^ 2 * (q : ℝ) ^ (2 * ε1) := by
                rw [← Real.rpow_natCast ((q : ℝ) ^ ε1) 2, ← Real.rpow_mul (le_of_lt hq_pos)]
                congr 2; push_cast; ring
        have hN4' : 4 * C2 ^ 2 ≤ (q : ℝ) ^ (1 / 4 : ℝ) := hN4 q (by omega)
        have hmul : 4 * C2 ^ 2 * (q : ℝ) ^ (2 * ε1) ≤ (q : ℝ) ^ (1 / 4 + δ) := by
          have h1 := mul_le_mul_of_nonneg_right hN4' (Real.rpow_nonneg (le_of_lt hq_pos) (2 * ε1))
          rw [← Real.rpow_add hq_pos] at h1
          have hexp : (1 / 4 : ℝ) + 2 * ε1 ≤ 1 / 4 + δ := by
            have : ε1 ≤ δ / 4 := min_le_left _ _
            linarith
          exact h1.trans (Real.rpow_le_rpow_of_exponent_le hqR1 hexp)
        linarith
      have hdiv_ge : (2 : ℝ) ^ D.primeFactors.card ≤
          (X : ℝ) / (2 * (2 : ℝ) ^ D.primeFactors.card) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hsplit : (X : ℝ) / (2 : ℝ) ^ D.primeFactors.card =
          (X : ℝ) / (2 * (2 : ℝ) ^ D.primeFactors.card) +
          (X : ℝ) / (2 * (2 : ℝ) ^ D.primeFactors.card) := by ring
      linarith
    -- Bound each non-empty subset s ⊆ D.primeFactors
    have h8D : (8 : ℝ) ^ D.primeFactors.card ≤ C8 * (q : ℝ) ^ ε1 := by
      calc
        (8 : ℝ) ^ D.primeFactors.card ≤ C8 * (D : ℝ) ^ ε1 := hpf8 D hD_pos
        _ ≤ C8 * (q : ℝ) ^ ε1 :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg D)
              (by exact_mod_cast hD_le_q) (le_of_lt hε1)) (le_of_lt hC8)
    let B_err : ℝ := (X : ℝ) / (8 * (8 : ℝ) ^ D.primeFactors.card)
    have hB_err_nn : 0 ≤ B_err := by positivity
    have hB_err_ge : (q : ℝ) ^ (1 / 4 + δ / 2) ≤ B_err := by
      dsimp only [B_err]
      rw [le_div_iff₀ (by positivity)]
      have h1 : (q : ℝ) ^ (1 / 4 + δ / 2) * (8 * (8 : ℝ) ^ D.primeFactors.card) ≤
          (q : ℝ) ^ (1 / 4 + δ / 2) * (8 * C8 * (q : ℝ) ^ ε1) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
      have hN1' : 16 * C8 ≤ (q : ℝ) ^ (δ / 4) := hN1 q (by omega)
      have h2 : (q : ℝ) ^ (1 / 4 + δ / 2) * (8 * C8 * (q : ℝ) ^ ε1) ≤
          (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 4 + δ) := by
        have hmul := mul_le_mul_of_nonneg_left hN1'
          (Real.rpow_nonneg (le_of_lt hq_pos) (1 / 4 + δ / 2 + ε1))
        rw [← Real.rpow_add hq_pos] at hmul
        have hexp : 1 / 4 + δ / 2 + ε1 + δ / 4 ≤ 1 / 4 + δ := by
          have : ε1 ≤ δ / 4 := min_le_left _ _
          linarith
        have hpow := hmul.trans (Real.rpow_le_rpow_of_exponent_le hqR1 hexp)
        have hrew : (q : ℝ) ^ (1 / 4 + δ / 2) * (8 * C8 * (q : ℝ) ^ ε1) =
            (1 / 2 : ℝ) * ((q : ℝ) ^ (1 / 4 + δ / 2 + ε1) * (16 * C8)) := by
          have hr : (q : ℝ) ^ (1 / 4 + δ / 2 + ε1) = (q : ℝ) ^ (1 / 4 + δ / 2) * (q : ℝ) ^ ε1 :=
            Real.rpow_add hq_pos (1 / 4 + δ / 2) ε1
          rw [hr]; ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_left hpow (by norm_num)
      linarith
    have hsubset_err : ∀ s ∈ D.primeFactors.powerset.erase ∅,
        |∑ x ∈ S_cop, (jacobiSym (M0 + (x : ℤ)) (∏ p ∈ s, p) : ℝ)| ≤
          (2 : ℝ) ^ D.primeFactors.card * B_err := by
      intro s hs_mem
      have hs_ne : s ≠ ∅ := (Finset.mem_erase.mp hs_mem).1
      have hs_sub : s ⊆ D.primeFactors := Finset.mem_powerset.mp (Finset.mem_erase.mp hs_mem).2
      let m := ∏ p ∈ s, p
      have hm_dvd : m ∣ D := by
        calc
          m ∣ ∏ p ∈ D.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ hs_sub
          _ ∣ D := Nat.prod_primeFactors_dvd D
      have hm_sqf : Squarefree m := hD_sqf.squarefree_of_dvd hm_dvd
      have hm_odd : Odd m := hD_odd.of_dvd_nat hm_dvd
      have hm_gt1 : 1 < m := by
        obtain ⟨p, hp⟩ := Finset.ne_empty_iff_nonempty.mp hs_ne
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (hs_sub hp)
        have hpm : p ∣ m := Finset.dvd_prod_of_mem _ hp
        have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd hD_pos
        have := Nat.le_of_dvd hm_pos hpm
        have := hp_prime.two_le
        omega
      let s_rem := D.primeFactors \ s
      have hs_rem_prop : ∀ p ∈ s_rem, p.Prime ∧ Nat.Coprime p m := fun p hp => by
        have hpD : p ∈ D.primeFactors := (Finset.mem_sdiff.mp hp).1
        have hpns : p ∉ s := (Finset.mem_sdiff.mp hp).2
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hpD
        refine ⟨hp_prime, Nat.Coprime.prod_right fun r hr => ?_⟩
        have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors (hs_sub hr)
        exact (Nat.coprime_primes hp_prime hr_prime).mpr (fun heq => hpns (heq ▸ hr))
      -- Restricting from s_rem to D.primeFactors only drops terms where jacobiSym = 0
      have hsum_eq : ∑ x ∈ S_cop, (jacobiSym (M0 + (x : ℤ)) m : ℝ) =
          ∑ x ∈ (Finset.Icc (1 : ℕ) X).filter
            (fun x : ℕ => ∀ p ∈ s_rem, ¬ ((p : ℤ) ∣ (M0 + (x : ℤ)))),
            (jacobiSym (M0 + (x : ℤ)) m : ℝ) := by
        refine Finset.sum_subset ?_ ?_
        · intro x hx
          rw [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, fun p hp => hx.2 p (Finset.mem_sdiff.mp hp).1⟩
        · intro x hx hnot
          rw [Finset.mem_filter] at hx hnot
          have hex : ∃ p ∈ D.primeFactors, (p : ℤ) ∣ (M0 + (x : ℤ)) := by
            by_contra hall
            push Not at hall
            exact hnot ⟨hx.1, hall⟩
          obtain ⟨p, hpD, hpx⟩ := hex
          have hps : p ∈ s := by
            by_contra hpns
            exact hx.2 p (Finset.mem_sdiff.mpr ⟨hpD, hpns⟩) hpx
          have hpm : p ∣ m := Finset.dvd_prod_of_mem _ hps
          have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hpD
          have hgcd_gt : 1 < Int.gcd (M0 + (x : ℤ)) m := by
            have hp_dvd_gcd : p ∣ Int.gcd (M0 + (x : ℤ)) m :=
              Nat.dvd_gcd (Int.natCast_dvd.mp hpx) hpm
            have hgcd_pos : 0 < Int.gcd (M0 + (x : ℤ)) m := by
              have hm0 : m ≠ 0 := hm_sqf.ne_zero
              exact Nat.pos_of_ne_zero fun h0 => hm0 (Nat.gcd_eq_zero_iff.mp h0).2
            have := Nat.le_of_dvd hgcd_pos hp_dvd_gcd
            have := hp_prime.two_le
            omega
          have hjac0 : jacobiSym (M0 + (x : ℤ)) m = 0 :=
            jacobiSym.eq_zero_iff.mpr ⟨by omega, by omega⟩
          simp [hjac0]
      rw [hsum_eq]
      have hbound_Y : ∀ (M' : ℤ) (Y : ℕ), Y ≤ X → |shiftedCharSum m M' Y| ≤ B_err := by
        intro M' Y hYX
        by_cases hY_small : (Y : ℝ) ≤ B_err
        · unfold shiftedCharSum
          calc
            |∑ x ∈ Finset.Icc 1 Y, (jacobiSym (M' + (x : ℤ)) m : ℝ)|
                ≤ ∑ x ∈ Finset.Icc 1 Y, |(jacobiSym (M' + (x : ℤ)) m : ℝ)| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _x ∈ Finset.Icc 1 Y, (1 : ℝ) :=
                  Finset.sum_le_sum fun _ _ => abs_jacobiSym_le_one _ _
            _ = (Y : ℝ) := by simp [Nat.card_Icc]
            _ ≤ B_err := hY_small
        · by_cases hm_small : (m : ℝ) ≤ B_err
          · exact (abs_shiftedCharSum_le_period hm_sqf hm_odd hm_gt1 M' Y).trans hm_small
          · push Not at hY_small hm_small
            have hm_ge_q14 : (q : ℝ) ^ (1 / 4 : ℝ) ≤ (m : ℝ) := by
              have h1 : (q : ℝ) ^ (1 / 4 : ℝ) ≤ (q : ℝ) ^ (1 / 4 + δ / 2) :=
                Real.rpow_le_rpow_of_exponent_le hqR1 (by linarith)
              exact h1.trans (hB_err_ge.trans (le_of_lt hm_small))
            have hm_ge_D1 : D1 ≤ m := by
              have : (D1 : ℝ) ≤ (m : ℝ) := (hN2 q (by omega)).trans hm_ge_q14
              exact_mod_cast this
            have hm_le_q : (m : ℝ) ≤ (q : ℝ) := by
              exact_mod_cast (hm_dvd.trans hD_dvd |> Nat.le_of_dvd (by omega))
            have hY_ge_m : (m : ℝ) ^ (1 / 4 + δ / 2) ≤ (Y : ℝ) := by
              have h1 : (m : ℝ) ^ (1 / 4 + δ / 2) ≤ (q : ℝ) ^ (1 / 4 + δ / 2) :=
                Real.rpow_le_rpow (Nat.cast_nonneg m) hm_le_q (by positivity)
              exact h1.trans (hB_err_ge.trans (le_of_lt hY_small))
            have hB := hBurg m hm_ge_D1 hm_sqf hm_odd M' Y hY_ge_m
            have hm_neg : (m : ℝ) ^ (-η) ≤ (q : ℝ) ^ (-(η / 4)) := by
              have h1 : (m : ℝ) ^ (-η) ≤ ((q : ℝ) ^ (1 / 4 : ℝ)) ^ (-η) :=
                Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hq_pos _) hm_ge_q14 (by linarith)
              rw [← Real.rpow_mul (le_of_lt hq_pos)] at h1
              convert h1 using 2; ring
            have hq_eta : (q : ℝ) ^ (-(η / 4)) ≤ 1 / (8 * (8 : ℝ) ^ D.primeFactors.card) := by
              rw [le_div_iff₀ (by positivity)]
              have h1 : (q : ℝ) ^ (-(η / 4)) * (8 * (8 : ℝ) ^ D.primeFactors.card) ≤
                  (q : ℝ) ^ (-(η / 4)) * (8 * C8 * (q : ℝ) ^ ε1) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              have hN3' : 8 * C8 ≤ (q : ℝ) ^ (η / 8) := hN3 q (by omega)
              have h2 : (q : ℝ) ^ (-(η / 4)) * (8 * C8 * (q : ℝ) ^ ε1) ≤ 1 := by
                have h3 : (q : ℝ) ^ (-(η / 4)) * (8 * C8 * (q : ℝ) ^ ε1) ≤
                    (q : ℝ) ^ (-(η / 4)) * ((q : ℝ) ^ (η / 8) * (q : ℝ) ^ ε1) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hN3' (by positivity)) (by positivity)
                rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos] at h3
                have hexp : -(η / 4) + (η / 8 + ε1) ≤ 0 := by
                  have : ε1 ≤ η / 8 := min_le_right _ _
                  linarith
                exact h3.trans (Real.rpow_le_one_of_one_le_of_nonpos hqR1 hexp)
              linarith
            have hYXR : (Y : ℝ) ≤ (X : ℝ) := by exact_mod_cast hYX
            calc
              |shiftedCharSum m M' Y| ≤ (Y : ℝ) * (m : ℝ) ^ (-η) := hB
              _ ≤ (X : ℝ) * (q : ℝ) ^ (-(η / 4)) :=
                  mul_le_mul hYXR hm_neg (by positivity) (Nat.cast_nonneg X)
              _ ≤ (X : ℝ) * (1 / (8 * (8 : ℝ) ^ D.primeFactors.card)) :=
                  mul_le_mul_of_nonneg_left hq_eta (Nat.cast_nonneg X)
              _ = B_err := by dsimp only [B_err]; ring
      have hsieve := abs_sum_shifted_coprime_le s_rem hs_rem_prop hB_err_nn M0 X hbound_Y
      have hcard_le : s_rem.card ≤ D.primeFactors.card := Finset.card_le_card Finset.sdiff_subset
      have hpow_le : (2 : ℝ) ^ s_rem.card ≤ (2 : ℝ) ^ D.primeFactors.card :=
        pow_le_pow_right₀ (by norm_num) hcard_le
      exact hsieve.trans (mul_le_mul_of_nonneg_right hpow_le hB_err_nn)
    -- Expand the product ∑_{x ∈ S_cop} ∏_{p ∈ D.primeFactors} (1 + (a*(8x+r0)/p))
    have hprod_pos : 0 < ∑ x ∈ S_cop,
        ∏ p ∈ D.primeFactors, (1 + (jacobiSym (a * (8 * (x : ℤ) + (r0 : ℤ))) p : ℝ)) := by
      have hexpand : ∀ x ∈ S_cop,
          ∏ p ∈ D.primeFactors, (1 + (jacobiSym (a * (8 * (x : ℤ) + (r0 : ℤ))) p : ℝ)) =
          1 + ∑ s ∈ D.primeFactors.powerset.erase ∅,
            (jacobiSym b0 (∏ p ∈ s, p) : ℝ) * (jacobiSym (M0 + (x : ℤ)) (∏ p ∈ s, p) : ℝ) := by
        intro x _
        have hstep1 : ∏ p ∈ D.primeFactors, (1 + (jacobiSym (a * (8 * (x : ℤ) + (r0 : ℤ))) p : ℝ)) =
            ∑ s ∈ D.primeFactors.powerset,
              ∏ p ∈ s, (jacobiSym (a * (8 * (x : ℤ) + (r0 : ℤ))) p : ℝ) := by
          rw [Finset.prod_one_add]
        rw [hstep1]
        have hempty : (∅ : Finset ℕ) ∈ D.primeFactors.powerset := Finset.empty_mem_powerset _
        rw [← Finset.add_sum_erase _ _ hempty]
        simp only [Finset.prod_empty]
        congr 1
        refine Finset.sum_congr rfl fun s hs => ?_
        have hs_sub : s ⊆ D.primeFactors := Finset.mem_powerset.mp (Finset.mem_erase.mp hs).2
        have hprod_jac : ∀ t : Finset ℕ, t ⊆ D.primeFactors →
            ∏ p ∈ t, (jacobiSym (a * (8 * (x : ℤ) + (r0 : ℤ))) p : ℝ) =
            (jacobiSym (a * (8 * (x : ℤ) + (r0 : ℤ))) (∏ p ∈ t, p) : ℝ) := by
          intro t
          induction t using Finset.induction_on with
          | empty => intro _; simp [jacobiSym.one_right]
          | insert p t hp ih =>
            intro ht
            have ht_sub : t ⊆ D.primeFactors := fun q hq => ht (Finset.mem_insert_of_mem hq)
            have : NeZero p :=
              ⟨(Nat.prime_of_mem_primeFactors (ht (Finset.mem_insert_self p t))).ne_zero⟩
            have : NeZero (∏ q ∈ t, q) :=
              ⟨Finset.prod_ne_zero_iff.mpr fun q hq =>
                (Nat.prime_of_mem_primeFactors (ht_sub hq)).ne_zero⟩
            rw [Finset.prod_insert hp, Finset.prod_insert hp, jacobiSym.mul_right]
            push_cast; rw [ih ht_sub]
        rw [hprod_jac s hs_sub]
        have hm_dvd : ∏ p ∈ s, p ∣ D :=
          (Finset.prod_dvd_prod_of_subset _ _ _ hs_sub).trans (Nat.prod_primeFactors_dvd D)
        have hcong : a * (8 * (x : ℤ) + (r0 : ℤ)) ≡
            b0 * (M0 + (x : ℤ)) [ZMOD ((∏ p ∈ s, p : ℕ) : ℤ)] := by
          have h1 : 8 * (M0 + (x : ℤ)) ≡ 8 * (x : ℤ) + (r0 : ℤ) [ZMOD D] := by
            have h2 : 8 * M0 ≡ (r0 : ℤ) [ZMOD D] := by
              have := hinv8.mul_right (r0 : ℤ)
              simpa [M0, mul_assoc] using this
            have h3 := h2.add_right (8 * (x : ℤ))
            simpa [mul_add, add_comm] using h3
          have hm_dvdZ : ((∏ p ∈ s, p : ℕ) : ℤ) ∣ (D : ℤ) := by exact_mod_cast hm_dvd
          have h4 := (h1.symm.mul_left a).of_dvd hm_dvdZ
          simpa [b0, mul_assoc, mul_left_comm] using h4
        rw [jacobiSym.mod_left' hcong, jacobiSym.mul_left]
        push_cast; rfl
      rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          mul_one, Finset.sum_comm]
      have herr_total : |∑ s ∈ D.primeFactors.powerset.erase ∅,
          ∑ x ∈ S_cop, (jacobiSym b0 (∏ p ∈ s, p) : ℝ) *
              (jacobiSym (M0 + (x : ℤ)) (∏ p ∈ s, p) : ℝ)| ≤
          (X : ℝ) / (8 * (2 : ℝ) ^ D.primeFactors.card) := by
        calc
          |∑ s ∈ D.primeFactors.powerset.erase ∅,
              ∑ x ∈ S_cop, (jacobiSym b0 (∏ p ∈ s, p) : ℝ) *
                  (jacobiSym (M0 + (x : ℤ)) (∏ p ∈ s, p) : ℝ)|
              ≤ ∑ s ∈ D.primeFactors.powerset.erase ∅,
                  |∑ x ∈ S_cop, (jacobiSym b0 (∏ p ∈ s, p) : ℝ) *
                      (jacobiSym (M0 + (x : ℤ)) (∏ p ∈ s, p) : ℝ)| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _s ∈ D.primeFactors.powerset.erase ∅, ((2 : ℝ) ^ D.primeFactors.card * B_err) := by
                refine Finset.sum_le_sum fun s hs => ?_
                rw [← Finset.mul_sum, abs_mul]
                calc
                  |(jacobiSym b0 (∏ p ∈ s, p) : ℝ)| *
                    |∑ x ∈ S_cop, (jacobiSym (M0 + (x : ℤ)) (∏ p ∈ s, p) : ℝ)|
                      ≤ 1 * ((2 : ℝ) ^ D.primeFactors.card * B_err) :=
                        mul_le_mul (abs_jacobiSym_le_one _ _) (hsubset_err s hs)
                          (abs_nonneg _) zero_le_one
                  _ = (2 : ℝ) ^ D.primeFactors.card * B_err := one_mul _
          _ = ((D.primeFactors.powerset.erase ∅).card : ℝ) *
              ((2 : ℝ) ^ D.primeFactors.card * B_err) := by
                simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 : ℝ) ^ D.primeFactors.card * ((2 : ℝ) ^ D.primeFactors.card * B_err) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have hcard : (D.primeFactors.powerset.erase ∅).card ≤ 2 ^ D.primeFactors.card :=
                  (Finset.card_le_card (Finset.erase_subset _ _)).trans
                    (by simp [Finset.card_powerset])
                exact_mod_cast hcard
          _ = (X : ℝ) / (8 * (2 : ℝ) ^ D.primeFactors.card) := by
                dsimp only [B_err]
                have h8pow : (8 : ℝ) ^ D.primeFactors.card =
                    (2 : ℝ) ^ D.primeFactors.card
                        * (2 : ℝ) ^ D.primeFactors.card * (2 : ℝ) ^ D.primeFactors.card := by
                  rw [← mul_pow, ← mul_pow]; norm_num
                rw [h8pow]
                have hne : (2 : ℝ) ^ D.primeFactors.card ≠ 0 := by positivity
                field_simp
      have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
      have hlow_err := (abs_le.mp herr_total).1
      have hpos_gap : 0 < (X : ℝ) / (2 * (2 : ℝ) ^ D.primeFactors.card) -
          (X : ℝ) / (8 * (2 : ℝ) ^ D.primeFactors.card) := by
        have : (X : ℝ) / (2 * (2 : ℝ) ^ D.primeFactors.card) -
            (X : ℝ) / (8 * (2 : ℝ) ^ D.primeFactors.card) =
            3 * (X : ℝ) / (8 * (2 : ℝ) ^ D.primeFactors.card) := by ring
        rw [this]; positivity
      linarith
    -- Extract x ∈ S_cop with positive product
    have hex_x : ∃ x ∈ S_cop, 0 < ∏ p ∈ D.primeFactors,
        (1 + (jacobiSym (a * (8 * (x : ℤ) + (r0 : ℤ))) p : ℝ)) := by
      by_contra hall
      push Not at hall
      have hle0 : ∑ x ∈ S_cop, ∏ p ∈ D.primeFactors,
          (1 + (jacobiSym (a * (8 * (x : ℤ) + (r0 : ℤ))) p : ℝ)) ≤ 0 :=
        Finset.sum_nonpos hall
      linarith
    obtain ⟨x, hx_Scop, hx_pos⟩ := hex_x
    have hx_Icc : x ∈ Finset.Icc (1 : ℕ) X := (Finset.mem_filter.mp hx_Scop).1
    have hx_cop : ∀ p ∈ D.primeFactors, ¬ ((p : ℤ) ∣ (M0 + (x : ℤ))) :=
      (Finset.mem_filter.mp hx_Scop).2
    let h : ℕ := 8 * x + r0
    have hh1 : 1 ≤ h := by have := (Finset.mem_Icc.mp hx_Icc).1; dsimp only [h]; omega
    have hh_up : (h : ℝ) ≤ C * (q : ℝ) ^ (1 / 4 + ε) := by
      have hx_le : (x : ℝ) ≤ (q : ℝ) ^ (1 / 4 + δ) :=
        (by exact_mod_cast (Finset.mem_Icc.mp hx_Icc).2 : (x : ℝ) ≤ (X : ℝ)).trans hX_up
      have h1 : (h : ℝ) ≤ 8 * (q : ℝ) ^ (1 / 4 + δ) + 8 := by
        have : (h : ℝ) = 8 * (x : ℝ) + (r0 : ℝ) := by dsimp only [h]; push_cast; rfl
        have hr0R : (r0 : ℝ) ≤ 8 := by exact_mod_cast hr0_lt.le
        linarith
      have hpow_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ (1 / 4 + δ) := Real.one_le_rpow hqR1 (by positivity)
      have hpow_le : (q : ℝ) ^ (1 / 4 + δ) ≤ (q : ℝ) ^ (1 / 4 + ε) :=
        Real.rpow_le_rpow_of_exponent_le hqR1 (by linarith)
      have h16C : (16 : ℝ) ≤ C := le_max_right _ _
      calc
        (h : ℝ) ≤ 16 * (q : ℝ) ^ (1 / 4 + δ) := by linarith
        _ ≤ C * (q : ℝ) ^ (1 / 4 + ε) := mul_le_mul h16C hpow_le (by positivity) (by positivity)
    -- Verify a * h is a square modulo q
    have hsq_mod_q : ∃ c0 : ℤ, c0 ^ 2 ≡ a * (h : ℤ) [ZMOD q] := by
      refine exists_sq_modEq_of_all_primes hq ?_ ?_
      · intro hq_even
        have h2q : 2 ∣ q := even_iff_two_dvd.mp hq_even
        have ha_odd : ¬ (2 : ℤ) ∣ a := by
          intro h2a
          have h2g : 2 ∣ Int.gcd a q := Nat.dvd_gcd (Int.natCast_dvd.mp h2a) h2q
          rw [hgcd] at h2g
          omega
        have ha_mod8 : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by
          have hmod0 : a % 8 ≥ 0 := Int.emod_nonneg a (by norm_num)
          have hmod8 : a % 8 < 8 := Int.emod_lt_of_pos a (by norm_num)
          have hnot2 : a % 2 ≠ 0 := fun h0 => ha_odd (Int.dvd_of_emod_eq_zero h0)
          omega
        have h1 : a * (h : ℤ) ≡ a * (r0 : ℤ) [ZMOD 8] := by
          rw [Int.modEq_iff_dvd]
          refine ⟨-a * (x : ℤ), ?_⟩
          dsimp only [h]; push_cast; ring
        have h2 : a * (r0 : ℤ) ≡ 1 [ZMOD 8] := by
          rw [hr0_eq]
          have hsq : a * (a % 8) ≡ (a % 8) * (a % 8) [ZMOD 8] :=
            (Int.mod_modEq a 8).symm.mul_right (a % 8)
          refine hsq.trans ?_
          rcases ha_mod8 with h1' | h1' | h1' | h1' <;> rw [h1'] <;> decide
        exact h1.trans h2
      · intro p hp hp2
        have hpD : p ∈ D.primeFactors := by rw [hD_pf]; exact Finset.mem_erase.mpr ⟨hp2, hp⟩
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hne_neg1 : jacobiSym (a * (h : ℤ)) p ≠ -1 := by
          intro hneg1
          have hprod0 : ∏ r ∈ D.primeFactors,
              (1 + (jacobiSym (a * (8 * (x : ℤ) + (r0 : ℤ))) r : ℝ)) = 0 := by
            refine Finset.prod_eq_zero hpD ?_
            change 1 + (jacobiSym (a * (h : ℤ)) p : ℝ) = 0
            rw [hneg1]; norm_num
          linarith
        have hne_zero : jacobiSym (a * (h : ℤ)) p ≠ 0 := by
          intro h0
          have hpdvd : (p : ℤ) ∣ (a * (h : ℤ)) := by
            have hgcd_ne1 := (jacobiSym.eq_zero_iff.mp h0).2
            have hp_dvd_gcd : p ∣ Int.gcd (a * (h : ℤ)) p := by
              have hd := Nat.gcd_dvd_right (a * (h : ℤ)).natAbs p
              rcases (Nat.dvd_prime hp_prime).mp hd with h1 | heq
              · exact absurd h1 hgcd_ne1
              · change p ∣ (a * (h : ℤ)).natAbs.gcd p; rw [heq]
            exact Int.natCast_dvd.mpr (hp_dvd_gcd.trans (Nat.gcd_dvd_left _ _))
          have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
          rcases hpZ.dvd_or_dvd hpdvd with hpa | hph
          · have hpg : p ∣ Int.gcd a q :=
            Nat.dvd_gcd (Int.natCast_dvd.mp hpa) (Nat.dvd_of_mem_primeFactors hp)
            rw [hgcd] at hpg
            exact hp_prime.ne_one (Nat.dvd_one.mp hpg)
          · have hcong : (h : ℤ) ≡ 8 * (M0 + (x : ℤ)) [ZMOD p] := by
              have h1 : 8 * (M0 + (x : ℤ)) ≡ 8 * (x : ℤ) + (r0 : ℤ) [ZMOD D] := by
                have h2 := hinv8.mul_right (r0 : ℤ)
                have h3 : 8 * M0 ≡ (r0 : ℤ) [ZMOD D] := by simpa [M0, mul_assoc] using h2
                simpa [mul_add, add_comm] using h3.add_right (8 * (x : ℤ))
              have h4 := h1.symm.of_dvd
                (by exact_mod_cast Nat.dvd_of_mem_primeFactors hpD : (p : ℤ) ∣ (D : ℤ))
              simpa [h] using h4
            have hp8M : (p : ℤ) ∣ 8 * (M0 + (x : ℤ)) :=
              (Int.modEq_zero_iff_dvd.mp (hcong.symm.trans (Int.modEq_zero_iff_dvd.mpr hph)))
            rcases hpZ.dvd_or_dvd hp8M with hp8 | hpM
            · have hp8N : p ∣ 8 := Int.ofNat_dvd.mp hp8
              have hp2' : p ∣ 2 := hp_prime.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from hp8N)
              exact hp2 ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp hp2')
            · exact hx_cop p hpD hpM
        rcases jacobiSym.trichotomy (a * (h : ℤ)) p with h1 | h2 | h3
        · exact absurd h1 hne_zero
        · exact h2
        · exact absurd h3 hne_neg1
    -- Convert c0^2 ≡ a * h [ZMOD q] to a * c^2 ≡ h [ZMOD q] via a⁻¹ mod q
    obtain ⟨c0, hc0⟩ := hsq_mod_q
    have hcop_aq : IsCoprime a (q : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      exact hgcd
    rcases hcop_aq with ⟨ainv, bq, hbez⟩
    have hainv : a * ainv ≡ 1 [ZMOD q] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨bq, by linarith⟩
    let cZ : ℤ := ainv * c0
    let c : ℕ := Int.toNat (cZ % (q : ℤ))
    have hc_mod : (c : ℤ) ≡ cZ [ZMOD q] := by
      have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
      rw [Int.toNat_of_nonneg (Int.emod_nonneg cZ (ne_of_gt hqZ))]
      exact Int.mod_modEq cZ (q : ℤ)
    have hcop_hq : Nat.Coprime h q := by
      rw [Nat.Coprime]
      by_contra hne1
      obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hne1
      have hp_h : p ∣ h := hp_dvd.trans (Nat.gcd_dvd_left h q)
      have hp_q : p ∣ q := hp_dvd.trans (Nat.gcd_dvd_right h q)
      by_cases hp2 : p = 2
      · subst hp2
        have hq_even : Even q := even_iff_two_dvd.mpr hp_q
        have h2a : ¬ (2 : ℤ) ∣ a := by
          intro h2a'
          have h2g : 2 ∣ Int.gcd a q := Nat.dvd_gcd (Int.natCast_dvd.mp h2a') hp_q
          rw [hgcd] at h2g; omega
        have ha_mod8 : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by
          have := Int.emod_nonneg a (by norm_num : (8 : ℤ) ≠ 0)
          have := Int.emod_lt_of_pos a (by norm_num : (0 : ℤ) < 8)
          have hnot2 : a % 2 ≠ 0 := fun h0 => h2a (Int.dvd_of_emod_eq_zero h0)
          omega
        have h2h : (2 : ℤ) ∣ (h : ℤ) := by exact_mod_cast hp_h
        have h2ah : (2 : ℤ) ∣ a * (h : ℤ) := dvd_mul_of_dvd_right h2h a
        have h1 : a * (h : ℤ) ≡ a * (r0 : ℤ) [ZMOD 8] := by
          rw [Int.modEq_iff_dvd]; exact ⟨-a * (x : ℤ), by dsimp only [h]; push_cast; ring⟩
        have h2 : a * (r0 : ℤ) ≡ 1 [ZMOD 8] := by
          rw [hr0_eq]
          refine ((Int.mod_modEq a 8).symm.mul_right (a % 8)).trans ?_
          rcases ha_mod8 with h1' | h1' | h1' | h1' <;> rw [h1'] <;> decide
        have h8 : (8 : ℤ) ∣ a * (h : ℤ) - 1 := Int.modEq_iff_dvd.mp (h1.trans h2).symm
        have h2sub : (2 : ℤ) ∣ a * (h : ℤ) - 1 := dvd_trans (by norm_num) h8
        have := dvd_sub h2ah h2sub
        simp at this
      · have hp_mem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_q, hq0⟩
        have hpD : p ∈ D.primeFactors := by rw [hD_pf]; exact Finset.mem_erase.mpr ⟨hp2, hp_mem⟩
        have hcong : (h : ℤ) ≡ 8 * (M0 + (x : ℤ)) [ZMOD p] := by
          have h1 : 8 * (M0 + (x : ℤ)) ≡ 8 * (x : ℤ) + (r0 : ℤ) [ZMOD D] := by
            have h2 := hinv8.mul_right (r0 : ℤ)
            have h3 : 8 * M0 ≡ (r0 : ℤ) [ZMOD D] := by simpa [M0, mul_assoc] using h2
            simpa [mul_add, add_comm] using h3.add_right (8 * (x : ℤ))
          have h4 := h1.symm.of_dvd
            (by exact_mod_cast Nat.dvd_of_mem_primeFactors hpD : (p : ℤ) ∣ (D : ℤ))
          simpa [h] using h4
        have hp8M : (p : ℤ) ∣ 8 * (M0 + (x : ℤ)) :=
          Int.modEq_zero_iff_dvd.mp
            (hcong.symm.trans (Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast hp_h)))
        have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
        rcases hpZ.dvd_or_dvd hp8M with hp8 | hpM
        · have hp8N : p ∣ 8 := Int.ofNat_dvd.mp hp8
          have hp2' : p ∣ 2 := hp_prime.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from hp8N)
          exact hp2 ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp hp2')
        · exact hx_cop p hpD hpM
    refine ⟨h, c, hh1, hh_up, hcop_hq, ?_⟩
    have hstep1 : a * (c : ℤ) ^ 2 ≡ a * cZ ^ 2 [ZMOD q] := (hc_mod.pow 2).mul_left a
    have hstep2 : a * cZ ^ 2 = (a * ainv) * ainv * c0 ^ 2 := by dsimp only [cZ]; ring
    have hstep3 : (a * ainv) * ainv * c0 ^ 2 ≡ 1 * ainv * (a * (h : ℤ)) [ZMOD q] :=
      ((hainv.mul_right ainv).mul hc0)
    have hstep4 : 1 * ainv * (a * (h : ℤ)) = (a * ainv) * (h : ℤ) := by ring
    have hstep5 : (a * ainv) * (h : ℤ) ≡ 1 * (h : ℤ) [ZMOD q] := hainv.mul_right (h : ℤ)
    rw [one_mul] at hstep5
    exact hstep1.trans (hstep2 ▸ hstep3.trans (hstep4 ▸ hstep5))

/-- Zaharescu's Lemma 1, omitting the additional coprimality conclusion. -/
theorem zaharescu_lemma1 (hWeil : QuadraticWeilHyp) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (a : ℤ), 1 ≤ q → Int.gcd a q = 1 →
      ∃ (h c : ℕ), 1 ≤ h ∧ (h : ℝ) ≤ C * (q : ℝ) ^ (1 / 4 + ε) ∧
        a * (c : ℤ) ^ 2 ≡ (h : ℤ) [ZMOD q] := by
  obtain ⟨C, hC, hmain⟩ := zaharescu_lemma1_coprime hWeil hε
  refine ⟨C, hC, fun q a hq hgcd => ?_⟩
  obtain ⟨h, c, hh1, hh_up, _, hmod⟩ := hmain q a hq hgcd
  exact ⟨h, c, hh1, hh_up, hmod⟩

end Zaharescu

end
