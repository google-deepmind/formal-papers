module

public import PaperLib.Combinatorics.Words.InfiniteWord
public import PaperLib.Computability.AutomaticSequence.Decimation
public import PaperLib.Computability.AutomaticSequence.ThueMorse
public import PaperLib.Computability.AutomaticSequence.UniformMorphism
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Linear Subword Complexity of Automatic Sequences and Rational Power Series

This module establishes the linear upper bound on the subword complexity of `k`-automatic
sequences (Allouche–Shallit, *Automatic Sequences*, Cor. 10.3.2; Müllner–Winterhof 2022, Thm. 7.2)
and characterizes rational formal power series over a finite field via eventual periodicity of
their coefficient sequences, deducing algebraicity and automaticity in both cardinality and
characteristic bases:

1. **Subword complexity under coding and uniform morphisms (`InfiniteWord`)**: proves that
   letter-to-letter coding does not increase one-sided subword complexity
   (`oneSidedComplexity_map_le`), every eventually periodic one-sided word has linearly bounded
   complexity (`oneSidedComplexity_le_of_isEventuallyPeriodicOneSided`), every fixed point of a
   prolongable `k`-uniform morphism (`2 ≤ k`) over a finite alphabet `α` satisfies
   `oneSidedComplexity (φ.fixedPoint x₀) n ≤ (Fintype.card α) ^ 2 * k * n` for `1 ≤ n`
   (`oneSidedComplexity_fixedPoint_le_mul`), and every `k`-automatic sequence (`[NeZero k]`) has
   linearly bounded subword complexity (`oneSidedComplexity_le_mul_of_isAutomatic`), instantiated
   on `TauCeti.thueMorse`.
2. **Rational formal power series over finite fields (`PowerSeries`)**: defines
   `PowerSeries.IsRationalOverPoly f` (`∃ P Q : Polynomial K, Q ≠ 0 ∧ (Q : PowerSeries K) * f =
   (P : PowerSeries K)`), proves that `f.IsRationalOverPoly` implies `IsAlgebraic K[X] f`,
   establishes the equivalence `PowerSeries.isRationalOverPoly_iff_isEventuallyPeriodicOneSided`
   over a finite field `K`, deduces `(Fintype.card K)`-automaticity and `(ringChar K)`-automaticity
   of the coefficient sequence, and verifies rationality of `(1 - X)⁻¹` over `ZMod 2`.

## Main declarations

* `InfiniteWord.oneSidedComplexity_map_le`,
  `InfiniteWord.oneSidedComplexity_le_of_isEventuallyPeriodicOneSided`,
  `InfiniteWord.oneSidedComplexity_fixedPoint_le_mul`,
  `InfiniteWord.oneSidedComplexity_le_mul_of_isAutomatic`,
  `InfiniteWord.exists_linear_complexity_thueMorse`.
* `PowerSeries.IsRationalOverPoly`, `PowerSeries.isRationalOverPoly_def`,
  `PowerSeries.isRationalOverPoly_iff`, `PowerSeries.IsRationalOverPoly.isAlgebraic`,
  `PowerSeries.IsRationalOverPoly.of_isEventuallyPeriodicOneSided`,
  `PowerSeries.IsRationalOverPoly.isEventuallyPeriodicOneSided`,
  `PowerSeries.isRationalOverPoly_iff_isEventuallyPeriodicOneSided`,
  `PowerSeries.IsRationalOverPoly.isAutomatic_card_coeff`,
  `PowerSeries.IsRationalOverPoly.isAutomatic_ringChar_coeff`,
  `PowerSeries.isRationalOverPoly_one_sub_X_inv_zmodTwo`.

## References

* Zhixiong Chen, Arne Winterhof, *On the $N$th $2$-adic complexity of binary sequences
  identified with algebraic $2$-adic integers*, arXiv:2504.09933 (2025) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace InfiniteWord

/-! ### 1. Coding Monotonicity, Eventually Periodic Bounds, and Automatic Complexity -/

section SubwordComplexity

private lemma infSlice_comp {α Δ : Type*} (g : α → Δ) (w : ℕ → α) (i n : ℕ) :
    infSlice (fun j ↦ g (w j)) i n = (infSlice w i n).map g := by
  refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
  simp only [getElem_infSlice, List.getElem_map]

/-- Letter-to-letter coding does not increase one-sided subword complexity over a finite
alphabet. -/
theorem oneSidedComplexity_map_le {α Δ : Type*} [Finite α] (g : α → Δ) (w : ℕ → α) (n : ℕ) :
    oneSidedComplexity (fun j ↦ g (w j)) n ≤ oneSidedComplexity w n := by
  have himg : oneSidedLanguageOfLength (fun j ↦ g (w j)) n =
      List.map g '' oneSidedLanguageOfLength w n := by
    ext u
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨infSlice w i n, ⟨i, rfl⟩, by rw [← infSlice_comp, hi]⟩,
      fun ⟨v, ⟨i, hv⟩, hmap⟩ ↦ ⟨i, by rw [infSlice_comp, hv, hmap]⟩⟩
  rw [oneSidedComplexity_def, oneSidedComplexity_def, himg]
  exact Set.ncard_image_le (oneSidedLanguageOfLength_finite w n)

private lemma infSlice_add_period {α : Type*} {w : ℕ → α} {p N : ℕ}
    (hper : ∀ i ≥ N, w (i + p) = w i) {i : ℕ} (hi : N ≤ i) (q n : ℕ) :
    infSlice w (i + q * p) n = infSlice w i n := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hstep : infSlice w (i + (q + 1) * p) n = infSlice w (i + q * p) n := by
      refine List.ext_getElem (by simp) fun j _ _ ↦ ?_
      simp only [getElem_infSlice]
      have hidx : i + (q + 1) * p + j = (i + q * p + j) + p := by ring
      rw [hidx, hper _ (by omega)]
    exact hstep.trans ih

/-- Every eventually periodic one-sided infinite word has linearly bounded subword complexity. -/
theorem oneSidedComplexity_le_of_isEventuallyPeriodicOneSided {α : Type*} {w : ℕ → α}
    (hw : IsEventuallyPeriodicOneSided w) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → oneSidedComplexity w n ≤ C * n := by
  obtain ⟨p, hp, N, hper⟩ := hw
  refine ⟨N + p, by omega, fun n hn ↦ ?_⟩
  have hsub : oneSidedLanguageOfLength w n ⊆
      Set.range (fun j : Fin (N + p) ↦ infSlice w j n) := by
    rintro _ ⟨i, rfl⟩
    by_cases hi : i < N
    · exact ⟨⟨i, by omega⟩, rfl⟩
    · have hiN : N ≤ i := Nat.not_lt.mp hi
      let r : ℕ := N + (i - N) % p
      have hr : r < N + p := by
        have := Nat.mod_lt (i - N) hp
        omega
      refine ⟨⟨r, hr⟩, ?_⟩
      have hdecomp : i = r + ((i - N) / p) * p := by
        have hdm := Nat.div_add_mod (i - N) p
        have hcomm : p * ((i - N) / p) = ((i - N) / p) * p := Nat.mul_comm _ _
        dsimp only [r]
        omega
      have heq_slice : infSlice w i n = infSlice w r n := by
        conv_lhs => rw [hdecomp]
        exact infSlice_add_period hper (by omega) ((i - N) / p) n
      exact heq_slice.symm
  have hcard : oneSidedComplexity w n ≤ N + p := by
    rw [oneSidedComplexity_def]
    calc
      (oneSidedLanguageOfLength w n).ncard ≤
          (Set.range (fun j : Fin (N + p) ↦ infSlice w j n)).ncard :=
        Set.ncard_le_ncard hsub (Set.finite_range _)
      _ ≤ Fintype.card (Fin (N + p)) := by
        rw [← Set.image_univ]
        exact (Set.ncard_image_le Set.finite_univ).trans_eq (by simp)
      _ = N + p := Fintype.card_fin (N + p)
  exact hcard.trans (Nat.le_mul_of_pos_right (N + p) hn)

private lemma exists_pow_between {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    ∃ m : ℕ, n ≤ k ^ m ∧ k ^ m ≤ k * n := by
  classical
  have hex : ∃ m : ℕ, n ≤ k ^ m :=
    ⟨n, (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hk n)⟩
  let m : ℕ := Nat.find hex
  have hm : n ≤ k ^ m := Nat.find_spec hex
  refine ⟨m, hm, ?_⟩
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · rw [hm0, pow_zero]
    nlinarith
  · have hlt : ¬ n ≤ k ^ (m - 1) := Nat.find_min hex (Nat.sub_lt hmpos zero_lt_one)
    have hm' : k ^ (m - 1) ≤ n := by omega
    have hm_succ : m = (m - 1) + 1 := (Nat.sub_add_cancel hmpos).symm
    rw [hm_succ, pow_succ']
    exact Nat.mul_le_mul_left k hm'

private lemma getElem_wordBlock_pow_append {k : ℕ} [NeZero k] {α : Type*}
    {φ : TauCeti.UniformMorphism k α} {x₀ : α} (hk : 2 ≤ k) (hφ : φ.IsProlongable x₀)
    (m q t : ℕ) (ht : t < 2 * k ^ m) :
    ((φ.pow m).wordBlock (φ.fixedPoint x₀ q) ++
      (φ.pow m).wordBlock (φ.fixedPoint x₀ (q + 1)))[t]'(by simp [two_mul] at ht ⊢; omega) =
      φ.fixedPoint x₀ (k ^ m * q + t) := by
  have hlen : ((φ.pow m).wordBlock (φ.fixedPoint x₀ q)).length = k ^ m :=
    (φ.pow m).length_wordBlock _
  by_cases htk : t < k ^ m
  · have htl : t < ((φ.pow m).wordBlock (φ.fixedPoint x₀ q)).length := hlen.symm ▸ htk
    rw [List.getElem_append_left htl, (φ.pow m).getElem_wordBlock]
    exact (hφ.fixedPoint_pow_mul_add hk m q ⟨t, htk⟩).symm
  · have hge : ((φ.pow m).wordBlock (φ.fixedPoint x₀ q)).length ≤ t := by omega
    have hsub : t - k ^ m < k ^ m := by omega
    rw [List.getElem_append_right hge]
    have hidx : t - ((φ.pow m).wordBlock (φ.fixedPoint x₀ q)).length = t - k ^ m := by omega
    simp only [hidx, (φ.pow m).getElem_wordBlock]
    rw [← hφ.fixedPoint_pow_mul_add hk m (q + 1) ⟨t - k ^ m, hsub⟩]
    have hmul_eq : k ^ m * (q + 1) + (t - k ^ m) = k ^ m * q + t := by
      have : k ^ m * (q + 1) = k ^ m * q + k ^ m := by ring
      omega
    exact congrArg (φ.fixedPoint x₀) hmul_eq

/-- For `2 ≤ k`, the fixed point of a prolongable `k`-uniform morphism over a finite alphabet `α`
satisfies `oneSidedComplexity (φ.fixedPoint x₀) n ≤ (Fintype.card α) ^ 2 * k * n` for `1 ≤ n`. -/
theorem oneSidedComplexity_fixedPoint_le_mul {k : ℕ} [NeZero k] {α : Type*} [Fintype α]
    (hk : 2 ≤ k) {φ : TauCeti.UniformMorphism k α} {x₀ : α} (hφ : φ.IsProlongable x₀)
    {n : ℕ} (hn : 1 ≤ n) :
    oneSidedComplexity (φ.fixedPoint x₀) n ≤ (Fintype.card α) ^ 2 * k * n := by
  obtain ⟨m, hnm, hmk⟩ := exists_pow_between hk hn
  have hkm_pos : 0 < k ^ m := pow_pos (by omega) m
  let w : ℕ → α := φ.fixedPoint x₀
  let extract : (α × α) × Fin (k ^ m) → List α := fun p ↦
    (((φ.pow m).wordBlock p.1.1 ++ (φ.pow m).wordBlock p.1.2).drop p.2.val).take n
  have hsub : oneSidedLanguageOfLength w n ⊆ Set.range extract := by
    rintro _ ⟨i, rfl⟩
    let q : ℕ := i / k ^ m
    let r : Fin (k ^ m) := ⟨i % k ^ m, Nat.mod_lt i hkm_pos⟩
    refine ⟨((w q, w (q + 1)), r), ?_⟩
    have hWlen : ((φ.pow m).wordBlock (w q) ++ (φ.pow m).wordBlock (w (q + 1))).length =
        2 * k ^ m := by
      simp [two_mul]
    have hex_len : (extract ((w q, w (q + 1)), r)).length = n := by
      simp only [extract, List.length_take, List.length_drop, hWlen]
      have hrlt : (r : ℕ) < k ^ m := r.isLt
      omega
    refine List.ext_getElem (by rw [hex_len, length_infSlice]) fun j hj₁ hj₂ ↦ ?_
    have hjn : j < n := by omega
    have hrt : (r : ℕ) + j < 2 * k ^ m := by
      have hrlt : (r : ℕ) < k ^ m := r.isLt
      omega
    simp only [extract, List.getElem_take, List.getElem_drop, getElem_infSlice]
    rw [getElem_wordBlock_pow_append hk hφ m q ((r : ℕ) + j) hrt]
    congr 1
    have hdm : k ^ m * q + (r : ℕ) = i := Nat.div_add_mod i (k ^ m)
    omega
  rw [oneSidedComplexity_def]
  calc
    (oneSidedLanguageOfLength w n).ncard ≤ (Set.range extract).ncard :=
      Set.ncard_le_ncard hsub (Set.finite_range extract)
    _ ≤ Fintype.card ((α × α) × Fin (k ^ m)) := by
      rw [← Set.image_univ]
      exact (Set.ncard_image_le Set.finite_univ).trans_eq (by simp)
    _ = (Fintype.card α) ^ 2 * k ^ m := by
      simp [Fintype.card_prod, Fintype.card_fin, sq]
    _ ≤ (Fintype.card α) ^ 2 * (k * n) :=
      Nat.mul_le_mul_left ((Fintype.card α) ^ 2) hmk
    _ = (Fintype.card α) ^ 2 * k * n := by ring

private lemma isEventuallyPeriodicOneSided_of_isAutomatic_one {Δ : Type*} {a : ℕ → Δ}
    (ha : TauCeti.IsAutomatic 1 a) : IsEventuallyPeriodicOneSided a := by
  obtain ⟨σ, _, M, hM⟩ := TauCeti.isAutomatic_iff.mp ha
  let step0 : σ → σ := fun s ↦ M.step s 0
  have heval : ∀ t : ℕ, a t = M.output (step0^[t] M.start) := by
    intro t
    have hdig : (Nat.digits 1 t).map (Fin.ofNat 1) = List.replicate t (0 : Fin 1) := by
      simp [Nat.digits_one]
    rw [hM t, hdig, TauCeti.DFAO.eval_eq_evalFrom]
    congr 1
    suffices h : ∀ (q : σ) (n : ℕ), M.evalFrom q (List.replicate n (0 : Fin 1)) = step0^[n] q by
      exact h M.start t
    intro q n
    induction n generalizing q with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ, TauCeti.DFAO.evalFrom_cons, ih, Function.iterate_succ_apply]
  have hnotinj : ¬ Function.Injective (fun t : ℕ ↦ step0^[t] M.start) := by
    intro hinj
    have : Finite ℕ := Finite.of_injective _ hinj
    exact not_finite ℕ
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨t₁, t₂, heq, hne⟩ := hnotinj
  obtain ⟨u, v, huv, heq'⟩ : ∃ u v : ℕ, u < v ∧ step0^[u] M.start = step0^[v] M.start := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨t₁, t₂, hlt, heq⟩
    · exact ⟨t₂, t₁, hgt, heq.symm⟩
  refine ⟨v - u, by omega, u, fun i hi ↦ ?_⟩
  rw [heval (i + (v - u)), heval i]
  congr 1
  have hsplit1 : i + (v - u) = (i - u) + v := by omega
  have hsplit2 : i = (i - u) + u := by omega
  rw [hsplit1, Function.iterate_add_apply, ← heq', ← Function.iterate_add_apply, ← hsplit2]

/-- **Linear subword complexity of `k`-automatic sequences**: for every nonzero base `k` and every
`k`-automatic sequence `a : ℕ → Δ`, there exists `C > 0` such that
`oneSidedComplexity a n ≤ C * n` for all `n ≥ 1`. -/
theorem oneSidedComplexity_le_mul_of_isAutomatic {k : ℕ} [NeZero k] {Δ : Type*} {a : ℕ → Δ}
    (ha : TauCeti.IsAutomatic k a) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → oneSidedComplexity a n ≤ C * n := by
  obtain rfl | hk : k = 1 ∨ 2 ≤ k := by
    have := NeZero.ne k
    omega
  · exact oneSidedComplexity_le_of_isEventuallyPeriodicOneSided
      (isEventuallyPeriodicOneSided_of_isAutomatic_one ha)
  · obtain ⟨α, hfin, φ, x₀, τ, hφ, hτ⟩ := ha.exists_uniformMorphism hk
    have hcard : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨x₀⟩
    refine ⟨(Fintype.card α) ^ 2 * k, by positivity, fun n hn ↦ ?_⟩
    have hcongr : a = fun j ↦ τ (φ.fixedPoint x₀ j) := funext hτ
    rw [hcongr]
    exact (oneSidedComplexity_map_le τ (φ.fixedPoint x₀) n).trans
      (oneSidedComplexity_fixedPoint_le_mul hk hφ hn)

/-- The Thue–Morse sequence has linearly bounded subword complexity. -/
theorem exists_linear_complexity_thueMorse :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → oneSidedComplexity TauCeti.thueMorse n ≤ C * n :=
  oneSidedComplexity_le_mul_of_isAutomatic TauCeti.isAutomatic_thueMorse

end SubwordComplexity

end InfiniteWord

/-! ### 2. Rational Formal Power Series over Finite Fields -/

namespace PowerSeries

open Polynomial
open scoped PowerSeries

section Rationality

/-- A formal power series `f : PowerSeries K` is **rational over polynomials** if there exist
polynomials `P Q : Polynomial K` with `Q ≠ 0` such that
`(Q : PowerSeries K) * f = (P : PowerSeries K)`. -/
def IsRationalOverPoly {K : Type*} [CommRing K] (f : PowerSeries K) : Prop :=
  ∃ P Q : Polynomial K, Q ≠ 0 ∧ (Q : PowerSeries K) * f = (P : PowerSeries K)

/-- Definitional unfolding of `PowerSeries.IsRationalOverPoly`. -/
theorem isRationalOverPoly_def {K : Type*} [CommRing K] (f : PowerSeries K) :
    f.IsRationalOverPoly =
      ∃ P Q : Polynomial K, Q ≠ 0 ∧ (Q : PowerSeries K) * f = (P : PowerSeries K) :=
  rfl

/-- Characterization of `PowerSeries.IsRationalOverPoly`. -/
@[simp, grind =]
theorem isRationalOverPoly_iff {K : Type*} [CommRing K] {f : PowerSeries K} :
    f.IsRationalOverPoly ↔
      ∃ P Q : Polynomial K, Q ≠ 0 ∧ (Q : PowerSeries K) * f = (P : PowerSeries K) :=
  Iff.rfl

/-- Every rational formal power series over a commutative ring `K` is algebraic over
`Polynomial K`. -/
theorem IsRationalOverPoly.isAlgebraic {K : Type*} [CommRing K]
    {f : PowerSeries K} (hf : f.IsRationalOverPoly) : IsAlgebraic (Polynomial K) f := by
  obtain ⟨P, Q, hQ, hQP⟩ := hf
  refine ⟨Polynomial.C Q * Polynomial.X - Polynomial.C P, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (fun p : Polynomial (Polynomial K) ↦ p.coeff 1) h0
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
      Polynomial.coeff_C, ite_eq_right one_ne_zero, sub_zero, Polynomial.coeff_zero] at h1
    exact hQ h1
  · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, sub_eq_zero]
    exact hQP

private lemma coeff_finset_sum_poly {K ι : Type*} [Semiring K] (t : Finset ι)
    (g : ι → Polynomial K) (n : ℕ) :
    (∑ i ∈ t, g i).coeff n = ∑ i ∈ t, (g i).coeff n := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha _ => simp [Finset.sum_insert ha]

/-- If the coefficient sequence of `f : PowerSeries K` is eventually periodic, then `f` is rational
over `Polynomial K`. -/
theorem IsRationalOverPoly.of_isEventuallyPeriodicOneSided {K : Type*} [CommRing K] [Nontrivial K]
    {f : PowerSeries K}
    (hper : InfiniteWord.IsEventuallyPeriodicOneSided (fun n ↦ PowerSeries.coeff n f)) :
    f.IsRationalOverPoly := by
  obtain ⟨p, hp, N, hN⟩ := hper
  let Q : Polynomial K := 1 - Polynomial.X ^ p
  have hQ : Q ≠ 0 := by
    intro h0
    have hc0 := congrArg (fun q : Polynomial K ↦ q.coeff 0) h0
    rw [Polynomial.coeff_sub, AddMonoidAlgebra.coeff_one_zero, Polynomial.coeff_X_pow,
      ite_eq_right (by omega), sub_zero, Polynomial.coeff_zero] at hc0
    exact one_ne_zero hc0
  let R : PowerSeries K := (Q : PowerSeries K) * f
  let P : Polynomial K :=
    ∑ i ∈ Finset.range (N + p), Polynomial.monomial i (PowerSeries.coeff i R)
  refine ⟨P, Q, hQ, ?_⟩
  ext n
  rw [Polynomial.coeff_coe]
  dsimp only [P]
  rw [coeff_finset_sum_poly]
  by_cases hlt : n < N + p
  · rw [Finset.sum_eq_single n]
    · simp [R]
    · intro i _ hne
      rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right hne.symm]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr hlt))
  · have hsum0 :
        ∑ x ∈ Finset.range (N + p),
          (Polynomial.monomial x (PowerSeries.coeff x R)).coeff n = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.mem_range] at hx
      rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right (by omega)]
    rw [hsum0]
    have hge : N + p ≤ n := Nat.not_lt.mp hlt
    have hm : N ≤ n - p := by omega
    have hnp : n - p + p = n := Nat.sub_add_cancel (by omega)
    have hQcoe : (Q : PowerSeries K) = 1 - PowerSeries.X ^ p := by
      simp [Q]
    change PowerSeries.coeff n ((Q : PowerSeries K) * f) = 0
    rw [hQcoe, sub_mul, one_mul, map_sub, ← hnp, PowerSeries.coeff_X_pow_mul, sub_eq_zero]
    exact hN (n - p) hm

/-- Over a finite field `K`, every rational formal power series `f : PowerSeries K` has an
eventually periodic coefficient sequence. -/
theorem IsRationalOverPoly.isEventuallyPeriodicOneSided {K : Type*} [Field K] [Finite K]
    {f : PowerSeries K} (hf : f.IsRationalOverPoly) :
    InfiniteWord.IsEventuallyPeriodicOneSided (fun n ↦ PowerSeries.coeff n f) := by
  obtain ⟨P, Q, hQ, hQP⟩ := hf
  let d : ℕ := Q.natDegree
  let t : ℕ := Q.natTrailingDegree
  have htd : t ≤ d := Q.natTrailingDegree_le_natDegree
  have hQt : Q.coeff t ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hQ
  let M : ℕ := max (P.natDegree + 1) (d + 1)
  have hrec : ∀ m ≥ M,
      PowerSeries.coeff m f =
        -(Q.coeff t)⁻¹ *
          ∑ i ∈ Finset.Ioc t d, Q.coeff i * PowerSeries.coeff (m + t - i) f := by
    intro m hm
    have hP0 : (P : PowerSeries K).coeff (m + t) = 0 := by
      rw [Polynomial.coeff_coe]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hmul0 : PowerSeries.coeff (m + t) ((Q : PowerSeries K) * f) = 0 := by
      rw [hQP, hP0]
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hmul0
    have hsum_eq :
        ∑ i ∈ Finset.range (m + t + 1),
            (Q : PowerSeries K).coeff i * PowerSeries.coeff (m + t - i) f =
          ∑ i ∈ Finset.Icc t d, Q.coeff i * PowerSeries.coeff (m + t - i) f := by
      have hsub : Finset.Icc t d ⊆ Finset.range (m + t + 1) := by
        intro i hi
        rw [Finset.mem_Icc] at hi
        rw [Finset.mem_range]
        omega
      have hsummand :
          ∑ i ∈ Finset.Icc t d, Q.coeff i * PowerSeries.coeff (m + t - i) f =
            ∑ i ∈ Finset.Icc t d,
              (Q : PowerSeries K).coeff i * PowerSeries.coeff (m + t - i) f := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Polynomial.coeff_coe]
      rw [hsummand]
      refine (Finset.sum_subset (M := K) hsub fun i _ hnot ↦ ?_).symm
      rw [Finset.mem_Icc] at hnot
      rw [Polynomial.coeff_coe]
      by_cases hit : i < t
      · rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hit, zero_mul]
      · have hid : d < i := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hid, zero_mul]
    have hIcc_split :
        ∑ i ∈ Finset.Icc t d, Q.coeff i * PowerSeries.coeff (m + t - i) f =
          Q.coeff t * PowerSeries.coeff m f +
            ∑ i ∈ Finset.Ioc t d, Q.coeff i * PowerSeries.coeff (m + t - i) f := by
      have hsub_ioc : Finset.Ioc t d ⊆ Finset.Icc t d := Finset.Ioc_subset_Icc_self
      have hdiff : Finset.Icc t d \ Finset.Ioc t d = {t} := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_singleton]
        omega
      rw [← Finset.sum_sdiff hsub_ioc, hdiff, Finset.sum_singleton, Nat.add_sub_cancel, add_comm]
    rw [hsum_eq, hIcc_split] at hmul0
    have h1 : Q.coeff t * PowerSeries.coeff m f =
        -∑ i ∈ Finset.Ioc t d, Q.coeff i * PowerSeries.coeff (m + t - i) f :=
      eq_neg_of_add_eq_zero_left hmul0
    calc
      PowerSeries.coeff m f = (Q.coeff t)⁻¹ * (Q.coeff t * PowerSeries.coeff m f) := by
        rw [inv_mul_cancel_left₀ hQt]
      _ = -(Q.coeff t)⁻¹ *
            ∑ i ∈ Finset.Ioc t d, Q.coeff i * PowerSeries.coeff (m + t - i) f := by
        rw [h1]
        ring
  rcases eq_or_ne t d with htd_eq | htd_ne
  · refine ⟨1, zero_lt_one, M, fun m hm ↦ ?_⟩
    have hIoc : Finset.Ioc t d = ∅ := by
      rw [htd_eq]
      exact Finset.Ioc_self d
    have hm0 : PowerSeries.coeff m f = 0 := by
      rw [hrec m hm, hIoc, Finset.sum_empty, mul_zero]
    have hm1 : PowerSeries.coeff (m + 1) f = 0 := by
      rw [hrec (m + 1) (by omega), hIoc, Finset.sum_empty, mul_zero]
    dsimp only
    rw [hm0, hm1]
  · have hL_pos : 0 < d - t := by omega
    let L : ℕ := d - t
    have hL_def : L = d - t := rfl
    let state : ℕ → (Fin L → K) := fun k j ↦ PowerSeries.coeff (M + k + j.val) f
    let step : (Fin L → K) → (Fin L → K) := fun v j ↦
      if hj : j.val + 1 < L then
        v ⟨j.val + 1, hj⟩
      else
        -(Q.coeff t)⁻¹ *
          ∑ i ∈ Finset.Ioc t d,
            if hi : i ∈ Finset.Ioc t d then
              Q.coeff i * v ⟨L - (i - t), by
                rw [Finset.mem_Ioc] at hi
                omega⟩
            else 0
    have hstep : ∀ k : ℕ, state (k + 1) = step (state k) := by
      intro k
      funext j
      simp only [state, step]
      split_ifs with hj
      · congr 1
        simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      · have hj_eq : j.val = L - 1 := by
          have := j.isLt
          omega
        have hm_ge : M ≤ M + k + L := by omega
        have hidx_eq : M + (k + 1) + j.val = M + k + L := by omega
        rw [hidx_eq, hrec (M + k + L) hm_ge]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_Ioc] at hi
        have hidx_arith : ∀ x : ℕ, x + L + t - i = x + (L - (i - t)) := by
          intro x
          rw [hL_def]
          omega
        exact congrArg (fun n ↦ Q.coeff i * PowerSeries.coeff n f) (hidx_arith (M + k))
    have hnotinj : ¬ Function.Injective state := by
      intro hinj
      have : Finite ℕ := Finite.of_injective _ hinj
      exact not_finite ℕ
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    obtain ⟨a, b, heq, hne⟩ := hnotinj
    obtain ⟨u, v, huv, heq'⟩ : ∃ u v : ℕ, u < v ∧ state u = state v := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨a, b, hlt, heq⟩
      · exact ⟨b, a, hgt, heq.symm⟩
    have hshift : ∀ r : ℕ, state (u + r) = state (v + r) := by
      intro r
      induction r with
      | zero => simpa using heq'
      | succ r ih =>
        rw [← Nat.add_assoc, hstep (u + r), ih, ← hstep (v + r), Nat.add_assoc]
    refine ⟨v - u, by omega, M + u, fun n hn ↦ ?_⟩
    have h0 := congrFun (hshift (n - (M + u))) ⟨0, hL_pos⟩
    simp only [state] at h0
    have h1 : M + (u + (n - (M + u))) + 0 = n := by omega
    have h2 : M + (v + (n - (M + u))) + 0 = n + (v - u) := by omega
    rw [h1, h2] at h0
    exact h0.symm

/-- Over a finite field `K`, a formal power series `f : PowerSeries K` is rational over
`Polynomial K` if and only if its coefficient sequence is eventually periodic. -/
theorem isRationalOverPoly_iff_isEventuallyPeriodicOneSided {K : Type*} [Field K] [Finite K]
    {f : PowerSeries K} :
    f.IsRationalOverPoly ↔
      InfiniteWord.IsEventuallyPeriodicOneSided (fun n ↦ PowerSeries.coeff n f) :=
  ⟨IsRationalOverPoly.isEventuallyPeriodicOneSided,
    IsRationalOverPoly.of_isEventuallyPeriodicOneSided⟩

/-- Over a finite field `K`, the coefficient sequence of any rational formal power series is
`(Fintype.card K)`-automatic. -/
theorem IsRationalOverPoly.isAutomatic_card_coeff {K : Type*} [Field K] [Fintype K]
    {f : PowerSeries K} (hf : f.IsRationalOverPoly) :
    TauCeti.IsAutomatic (Fintype.card K) (fun n ↦ PowerSeries.coeff n f) :=
  PowerSeries.isAlgebraic_iff_isAutomatic_coeff.mp hf.isAlgebraic

/-- Over a finite field `K`, the coefficient sequence of any rational formal power series is
`(ringChar K)`-automatic. -/
theorem IsRationalOverPoly.isAutomatic_ringChar_coeff {K : Type*} [Field K] [Finite K]
    {f : PowerSeries K} (hf : f.IsRationalOverPoly) :
    @TauCeti.IsAutomatic (ringChar K)
      ⟨CharP.char_ne_zero_of_finite K (ringChar K)⟩ _
      (fun n ↦ PowerSeries.coeff n f) := by
  have : NeZero (ringChar K) := ⟨CharP.char_ne_zero_of_finite K (ringChar K)⟩
  obtain ⟨p, hp, N, hN⟩ := hf.isEventuallyPeriodicOneSided
  exact TauCeti.isAutomatic_of_eventually_periodic hp hN

/-- Over `ZMod 2`, the periodic geometric series `∑_{n ≥ 0} X^n = (1 - X)⁻¹` is rational over
`Polynomial (ZMod 2)`. -/
theorem isRationalOverPoly_one_sub_X_inv_zmodTwo :
    (PowerSeries.mk (fun _ : ℕ ↦ (1 : ZMod 2))).IsRationalOverPoly := by
  refine ⟨1, 1 - Polynomial.X, ?_, ?_⟩
  · intro h0
    have hc0 := congrArg (fun q : Polynomial (ZMod 2) ↦ q.coeff 0) h0
    simp at hc0
  · ext n
    rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X, sub_mul, one_mul,
      map_sub, ← pow_one PowerSeries.X, PowerSeries.coeff_X_pow_mul']
    cases n with
    | zero => simp
    | succ n => simp

end Rationality

end PowerSeries
