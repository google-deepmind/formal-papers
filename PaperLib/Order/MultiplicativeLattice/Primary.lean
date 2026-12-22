module

public import PaperLib.Order.MultiplicativeLattice.Basic
public import PaperLib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.IsPrimary

import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Finiteness.Ideal

/-!
# Primary Elements, Anderson `r`-Lattices, and the Ideal Lattice Bridge

This module develops radical calculus, primary and weakly primary spectral elements, Dilworth
principal elements, Anderson `r`-lattices, and the canonical multiplicative-lattice realization of
commutative ideal theory, building on `PaperLib.Order.MultiplicativeLattice.Basic` and
`PaperLib.RingTheory.Ideal.Colon`.

## Main declarations

- `MultiplicativeLattice.sup_pow_add_le`, `MultiplicativeLattice.compact_le_radical_iff`,
  `MultiplicativeLattice.radical_top`, `MultiplicativeLattice.radical_bot`,
  `MultiplicativeLattice.radical_bot_eq_bot_iff_isReduced`, `MultiplicativeLattice.radical_idem`,
  `MultiplicativeLattice.radical_mul`, `MultiplicativeLattice.radical_inf`,
  `MultiplicativeLattice.radical_pow`, `MultiplicativeLattice.radical_mul_radical_le`,
  `MultiplicativeLattice.mul_radical_le_radical_mul`, `MultiplicativeLattice.radical_sup_radical`,
  `MultiplicativeLattice.radical_finset_inf`: compact radical membership and radical calculus.
- `MultiplicativeLattice.IsPrimary`, `MultiplicativeLattice.IsWeaklyPrime`,
  `MultiplicativeLattice.IsWeaklyPrimary`, `MultiplicativeLattice.IsPrime.isPrimary`,
  `MultiplicativeLattice.IsPrime.isWeaklyPrime`, `MultiplicativeLattice.IsPrimary.isWeaklyPrimary`,
  `MultiplicativeLattice.IsWeaklyPrime.isWeaklyPrimary`, `MultiplicativeLattice.isWeaklyPrime_bot`,
  `MultiplicativeLattice.isWeaklyPrimary_bot`, `MultiplicativeLattice.IsPrimary.isPrime_radical`,
  `MultiplicativeLattice.isPrimary_of_isMaximal_radical`, `MultiplicativeLattice.IsPrimary.inf`:
  primary, weakly prime, and weakly primary elements and primary calculus.
- `MultiplicativeLattice.IsMeetPrincipalElem`, `MultiplicativeLattice.IsJoinPrincipalElem`,
  `MultiplicativeLattice.IsPrincipalElem`, `MultiplicativeLattice.IsPrincipalElemGenerated`,
  `MultiplicativeLattice.IsRLattice`, `MultiplicativeLattice.IsPrincipalElem.isCompactElement`,
  `MultiplicativeLattice.isCompactElement_iff_exists_finset_sup_isPrincipalElem`,
  `MultiplicativeLattice.IsRLattice.toIsCompactlyGeneratedMul`: Dilworth principal elements,
  principally generated lattices, Anderson `r`-lattices, and Anderson's compactness theorem.
- `MultiplicativeLattice.instIdealIsIntegral`,
  `MultiplicativeLattice.instIdealIsCompactlyGeneratedMul`,
  `MultiplicativeLattice.residual_ideal_eq`, `MultiplicativeLattice.radical_ideal_eq`,
  `MultiplicativeLattice.isProper_ideal_iff`, `MultiplicativeLattice.isPrime_ideal_iff`,
  `MultiplicativeLattice.isPrimary_ideal_iff`, `MultiplicativeLattice.isReduced_ideal_iff`,
  `MultiplicativeLattice.isPrincipalElem_ideal_span_singleton`,
  `MultiplicativeLattice.instIdealIsPrincipalElemGenerated`,
  `MultiplicativeLattice.instIdealIsRLattice`: canonical instances and bridge for `Ideal R`, plus
  concrete witnesses on `Ideal ℤ` and `Ideal (ZMod 6)`.

## References

* Sachin Sarode, Chetan Patil, Vinayak Joshi, *On $S$-prime and $S$-primary elements in
  multiplicative lattices*, arXiv:2606.11932 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace MultiplicativeLattice

/-! ### Compact Radical Membership and Radical Calculus -/

section CompactRadical

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L] [IsIntegral L]

/-- Pigeonhole power bound for binary joins in an integral multiplicative lattice:
`(a ⊔ b) ^ (m + n) ≤ a ^ m ⊔ b ^ n` for all `m, n : ℕ`. -/
lemma sup_pow_add_le (a b : L) (m n : ℕ) : (a ⊔ b) ^ (m + n) ≤ a ^ m ⊔ b ^ n := by
  induction m generalizing n with
  | zero => simp
  | succ m ihm =>
    induction n with
    | zero => simp
    | succ n ihn =>
      have hexp : m + 1 + (n + 1) = (m + n + 1) + 1 := by omega
      rw [hexp, pow_succ, Quantale.mul_sup_distrib]
      refine sup_le ?_ ?_
      · have h1 : (a ⊔ b) ^ (m + n + 1) ≤ a ^ m ⊔ b ^ (n + 1) := by
          simpa [Nat.add_assoc] using ihm (n + 1)
        calc (a ⊔ b) ^ (m + n + 1) * a
          _ ≤ (a ^ m ⊔ b ^ (n + 1)) * a := mul_le_mul_right' h1 a
          _ = a ^ m * a ⊔ b ^ (n + 1) * a := Quantale.sup_mul_distrib
          _ ≤ a ^ (m + 1) ⊔ b ^ (n + 1) :=
            sup_le_sup (pow_succ a m).symm.le (mul_le_left (b ^ (n + 1)) a)
      · have h2 : (a ⊔ b) ^ (m + n + 1) ≤ a ^ (m + 1) ⊔ b ^ n := by
          have heq : m + n + 1 = m + 1 + n := by omega
          exact heq ▸ ihn
        calc (a ⊔ b) ^ (m + n + 1) * b
          _ ≤ (a ^ (m + 1) ⊔ b ^ n) * b := mul_le_mul_right' h2 b
          _ = a ^ (m + 1) * b ⊔ b ^ n * b := Quantale.sup_mul_distrib
          _ ≤ a ^ (m + 1) ⊔ b ^ (n + 1) :=
            sup_le_sup (mul_le_left (a ^ (m + 1)) b) (pow_succ b n).symm.le

/-- A compact element `c` lies below `radical x` iff `c ^ n ≤ x` for some `n > 0`. -/
theorem compact_le_radical_iff {c x : L} (hc : IsCompactElement c) :
    c ≤ radical x ↔ ∃ n : ℕ, 0 < n ∧ c ^ n ≤ x := by
  let S : Set L := {y : L | IsCompactElement y ∧ ∃ n : ℕ, 0 < n ∧ y ^ n ≤ x}
  have hne : S.Nonempty := ⟨⊥, IsCompactElement.bot, 1, Nat.one_pos, by simp⟩
  have hdir : DirectedOn (· ≤ ·) S := by
    rintro a ⟨ha, m, hm, ham⟩ b ⟨hb, n, hn, hbn⟩
    exact ⟨a ⊔ b, ⟨ha.sup hb, m + n, Nat.add_pos_left hm n,
      (sup_pow_add_le a b m n).trans (sup_le ham hbn)⟩, le_sup_left, le_sup_right⟩
  refine ⟨fun hle ↦ ?_, fun ⟨n, hn, hcn⟩ ↦ by rw [radical_def]; exact le_sSup ⟨hc, n, hn, hcn⟩⟩
  rw [radical_def] at hle
  obtain ⟨y, ⟨_, n, hn, hyn⟩, hcy⟩ :=
    (isCompactElement_iff_le_of_directed_sSup_le c).mp hc S hne hdir hle
  exact ⟨n, hn, (pow_mono hcy n).trans hyn⟩

/-- In a compactly generated integral multiplicative lattice, `radical ⊥ = ⊥ ↔ IsReduced L`. -/
lemma radical_bot_eq_bot_iff_isReduced [IsCompactlyGenerated L] :
    radical (⊥ : L) = ⊥ ↔ IsReduced L := by
  rw [isReduced_iff]
  refine ⟨fun hbot a n hn han ↦ le_bot_iff.mp ?_, fun hred ↦ le_bot_iff.mp ?_⟩
  · rw [← hbot, le_iff_forall_isCompactElement]
    exact fun c hc hca ↦
      (compact_le_radical_iff hc).mpr ⟨n, hn, (pow_mono hca n).trans han.le⟩
  · rw [radical_def]
    exact sSup_le fun _ ⟨_, _, hn, hyn⟩ ↦ (hred hn (le_bot_iff.mp hyn)).le

end CompactRadical

section RadicalTopBot

/-- In a compactly generated lattice with commutative monoid multiplication, `radical ⊤ = ⊤`. -/
@[simp, grind =]
lemma radical_top {L : Type*} [CommMonoid L] [CompleteLattice L] [IsCompactlyGenerated L] :
    radical (⊤ : L) = ⊤ :=
  top_unique (le_radical ⊤)

/-- In a reduced multiplicative lattice, `radical ⊥ = ⊥`. -/
@[simp, grind =]
lemma radical_bot {L : Type*} [CommMonoid L] [CompleteLattice L] [IsReduced L] :
    radical (⊥ : L) = ⊥ := by
  rw [← le_bot_iff, radical_def]
  exact sSup_le fun _ ⟨_, _, hn, hyn⟩ ↦ (IsReduced.eq_bot_of_pow_eq_bot hn (le_bot_iff.mp hyn)).le

end RadicalTopBot

section RadicalCalculus

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L] [IsIntegral L]
  [IsCompactlyGeneratedMul L]

/-- Idempotence of the radical operator: `radical (radical x) = radical x`. -/
@[simp, grind =]
lemma radical_idem (x : L) : radical (radical x) = radical x := by
  calc radical (radical x)
    _ = sInf {p : L | IsPrime p ∧ radical x ≤ p} := radical_eq_sInf_isPrime (radical x)
    _ = sInf {p : L | IsPrime p ∧ x ≤ p} := by
      congr 1; ext p
      exact ⟨fun ⟨hp, hrad⟩ ↦ ⟨hp, (le_radical x).trans hrad⟩,
        fun ⟨hp, hxp⟩ ↦ ⟨hp, radical_le_of_isPrime hp hxp⟩⟩
    _ = radical x := (radical_eq_sInf_isPrime x).symm

/-- Every `radical x` is a radical element. -/
lemma isRadical_radical (x : L) : IsRadical (radical x) := by rw [isRadical_iff, radical_idem]

/-- Radical of a product equals the meet of radicals: `radical (x * y) = radical x ⊓ radical y`. -/
lemma radical_mul (x y : L) : radical (x * y) = radical x ⊓ radical y := by
  refine le_antisymm (le_inf (radical_mono (mul_le_left x y)) (radical_mono (mul_le_right x y))) ?_
  rw [radical_eq_sInf_isPrime (x * y)]
  refine le_sInf fun p ⟨hp, hxyp⟩ ↦ ?_
  rcases (isPrime_iff.mp hp).2 x y hxyp with hxp | hyp
  · exact inf_le_left.trans (radical_le_of_isPrime hp hxp)
  · exact inf_le_right.trans (radical_le_of_isPrime hp hyp)

/-- The radical distributes over binary meets: `radical (x ⊓ y) = radical x ⊓ radical y`. -/
@[simp, grind =]
lemma radical_inf (x y : L) : radical (x ⊓ y) = radical x ⊓ radical y :=
  le_antisymm (le_inf (radical_mono inf_le_left) (radical_mono inf_le_right))
    ((radical_mul x y).symm.le.trans (radical_mono (mul_le_inf x y)))

/-- For every positive exponent `n > 0`, `radical (x ^ n) = radical x`. -/
lemma radical_pow (x : L) {n : ℕ} (hn : 0 < n) : radical (x ^ n) = radical x := by
  induction n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m => rw [pow_succ, radical_mul, ih (Nat.succ_pos m), inf_idem]

/-- Submultiplicativity of radicals: `radical x * radical y ≤ radical (x * y)`. -/
lemma radical_mul_radical_le (x y : L) : radical x * radical y ≤ radical (x * y) := by
  rw [radical_mul]; exact mul_le_inf (radical x) (radical y)

/-- Right radical absorption into a product radical: `x * radical y ≤ radical (x * y)`. -/
lemma mul_radical_le_radical_mul (x y : L) : x * radical y ≤ radical (x * y) :=
  (mul_le_mul_right' (le_radical x) (radical y)).trans (radical_mul_radical_le x y)

/-- Closure invariance of `radical` under binary joins:
`radical (radical x ⊔ radical y) = radical (x ⊔ y)`. -/
@[simp, grind =]
lemma radical_sup_radical (x y : L) : radical (radical x ⊔ radical y) = radical (x ⊔ y) :=
  le_antisymm
    ((radical_mono (sup_le (radical_mono le_sup_left) (radical_mono le_sup_right))).trans_eq
      (radical_idem (x ⊔ y)))
    (radical_mono (sup_le_sup (le_radical x) (le_radical y)))

/-- The radical commutes with `Finset.inf` over any finite index set. -/
lemma radical_finset_inf {ι : Type*} {s : Finset ι} (f : ι → L) :
    radical (s.inf f) = s.inf (fun i ↦ radical (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih => rw [Finset.inf_insert, Finset.inf_insert, radical_inf, ih]

end RadicalCalculus

/-! ### Classical Primary, Weakly Prime, and Weakly Primary Elements -/

section PrimaryDefs

variable {L : Type*} [CommMonoid L] [CompleteLattice L]

/-- An element `q` of a multiplicative lattice is *primary* if `q < ⊤` and whenever `a * b ≤ q`,
either `a ≤ q` or `b ≤ radical q`. -/
def IsPrimary (q : L) : Prop := IsProper q ∧ ∀ a b : L, a * b ≤ q → a ≤ q ∨ b ≤ radical q

@[simp, grind =]
lemma isPrimary_iff {q : L} :
    IsPrimary q ↔ q < ⊤ ∧ ∀ a b : L, a * b ≤ q → a ≤ q ∨ b ≤ radical q := Iff.rfl

lemma isPrimary_def (q : L) :
    IsPrimary q = (IsProper q ∧ ∀ a b : L, a * b ≤ q → a ≤ q ∨ b ≤ radical q) :=
  propext (isPrimary_iff.trans (and_congr_left' isProper_iff.symm))

/-- Symmetric characterization of `MultiplicativeLattice.IsPrimary`. -/
lemma isPrimary_iff_symm {q : L} :
    IsPrimary q ↔ IsProper q ∧ ∀ a b : L, a * b ≤ q → a ≤ radical q ∨ b ≤ q := by
  rw [isPrimary_iff, isProper_iff]
  exact and_congr_right' ⟨fun h a b hab ↦ (h b a (mul_comm b a ▸ hab)).symm,
    fun h a b hab ↦ (h b a (mul_comm b a ▸ hab)).symm⟩

/-- An element `p` is *weakly prime* (Anderson--Smith) if `p < ⊤` and whenever `⊥ ≠ a * b ≤ p`,
either `a ≤ p` or `b ≤ p`. -/
def IsWeaklyPrime (p : L) : Prop := IsProper p ∧ ∀ a b : L, a * b ≠ ⊥ → a * b ≤ p → a ≤ p ∨ b ≤ p

@[simp, grind =]
lemma isWeaklyPrime_iff {p : L} :
    IsWeaklyPrime p ↔ p < ⊤ ∧ ∀ a b : L, a * b ≠ ⊥ → a * b ≤ p → a ≤ p ∨ b ≤ p := Iff.rfl

lemma isWeaklyPrime_def (p : L) :
    IsWeaklyPrime p = (IsProper p ∧ ∀ a b : L, a * b ≠ ⊥ → a * b ≤ p → a ≤ p ∨ b ≤ p) :=
  propext (isWeaklyPrime_iff.trans (and_congr_left' isProper_iff.symm))

/-- An element `q` is *weakly primary* (Atani--Farzalipour) if `q < ⊤` and whenever `⊥ ≠ a * b ≤ q`,
either `a ≤ q` or `b ≤ radical q`. -/
def IsWeaklyPrimary (q : L) : Prop :=
  IsProper q ∧ ∀ a b : L, a * b ≠ ⊥ → a * b ≤ q → a ≤ q ∨ b ≤ radical q

@[simp, grind =]
lemma isWeaklyPrimary_iff {q : L} :
    IsWeaklyPrimary q ↔
      q < ⊤ ∧ ∀ a b : L, a * b ≠ ⊥ → a * b ≤ q → a ≤ q ∨ b ≤ radical q := Iff.rfl

lemma isWeaklyPrimary_def (q : L) :
    IsWeaklyPrimary q =
      (IsProper q ∧ ∀ a b : L, a * b ≠ ⊥ → a * b ≤ q → a ≤ q ∨ b ≤ radical q) :=
  propext (isWeaklyPrimary_iff.trans (and_congr_left' isProper_iff.symm))

/-- Symmetric characterization of `MultiplicativeLattice.IsWeaklyPrimary`. -/
lemma isWeaklyPrimary_iff_symm {q : L} :
    IsWeaklyPrimary q ↔
      IsProper q ∧ ∀ a b : L, a * b ≠ ⊥ → a * b ≤ q → a ≤ radical q ∨ b ≤ q := by
  rw [isWeaklyPrimary_iff, isProper_iff]
  exact and_congr_right'
    ⟨fun h a b hne hab ↦ (h b a (mul_comm b a ▸ hne) (mul_comm b a ▸ hab)).symm,
      fun h a b hne hab ↦ (h b a (mul_comm b a ▸ hne) (mul_comm b a ▸ hab)).symm⟩

/-- Every prime element in a compactly generated lattice is primary. -/
lemma IsPrime.isPrimary [IsCompactlyGenerated L] {p : L} (hp : IsPrime p) : IsPrimary p := by
  rw [isPrime_iff] at hp; rw [isPrimary_iff]
  exact ⟨hp.1, fun a b hab ↦ (hp.2 a b hab).imp id fun hbp ↦ hbp.trans (le_radical p)⟩

/-- Every prime element is weakly prime. -/
lemma IsPrime.isWeaklyPrime {p : L} (hp : IsPrime p) : IsWeaklyPrime p := by
  rw [isPrime_iff] at hp; rw [isWeaklyPrime_iff]
  exact ⟨hp.1, fun a b _ hab ↦ hp.2 a b hab⟩

/-- Every primary element is weakly primary. -/
lemma IsPrimary.isWeaklyPrimary {q : L} (hq : IsPrimary q) : IsWeaklyPrimary q := by
  rw [isPrimary_iff] at hq; rw [isWeaklyPrimary_iff]
  exact ⟨hq.1, fun a b _ hab ↦ hq.2 a b hab⟩

/-- Every weakly prime element in a compactly generated lattice is weakly primary. -/
lemma IsWeaklyPrime.isWeaklyPrimary [IsCompactlyGenerated L] {p : L} (hp : IsWeaklyPrime p) :
    IsWeaklyPrimary p := by
  rw [isWeaklyPrime_iff] at hp; rw [isWeaklyPrimary_iff]
  exact ⟨hp.1, fun a b hne hab ↦ (hp.2 a b hne hab).imp id fun hbp ↦ hbp.trans (le_radical p)⟩

/-- In any nontrivial complete lattice with commutative monoid multiplication, `⊥` is weakly
prime. -/
lemma isWeaklyPrime_bot [Nontrivial L] : IsWeaklyPrime (⊥ : L) := by
  rw [isWeaklyPrime_iff]; exact ⟨bot_lt_top, fun _ _ hne hab ↦ absurd (le_bot_iff.mp hab) hne⟩

/-- In any nontrivial complete lattice with commutative monoid multiplication, `⊥` is weakly
primary. -/
lemma isWeaklyPrimary_bot [Nontrivial L] : IsWeaklyPrimary (⊥ : L) := by
  rw [isWeaklyPrimary_iff]; exact ⟨bot_lt_top, fun _ _ hne hab ↦ absurd (le_bot_iff.mp hab) hne⟩

end PrimaryDefs

section PrimaryCalculus

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L]

/-- If `q` is primary and `b ≰ q`, then `residual q b ≤ radical q`. -/
lemma IsPrimary.residual_le_radical {q b : L} (hq : IsPrimary q) (hb : ¬ b ≤ q) :
    residual q b ≤ radical q :=
  ((isPrimary_iff.mp hq).2 b (residual q b) (mul_residual_le q b)).resolve_left hb

variable [IsIntegral L]

/-- If `q` is primary and `b ≰ radical q`, then `residual q b = q`. -/
lemma IsPrimary.residual_eq_self {q b : L} (hq : IsPrimary q) (hb : ¬ b ≤ radical q) :
    residual q b = q :=
  le_antisymm (((isPrimary_iff.mp hq).2 (residual q b) b (residual_mul_le q b)).resolve_right hb)
    (le_residual_iff.mpr (mul_le_left q b))

variable [IsCompactlyGeneratedMul L]

/-- The radical of any primary element in a compactly generated multiplicative lattice is prime. -/
theorem IsPrimary.isPrime_radical {q : L} (hq : IsPrimary q) : IsPrime (radical q) := by
  have hq' := isPrimary_iff_symm.mp hq
  rw [isProper_iff] at hq'; rw [isPrime_iff]
  refine ⟨lt_top_iff_ne_top.mpr fun htop ↦ ?_, fun x y hxy ↦ or_iff_not_imp_left.mpr fun hx ↦ ?_⟩
  · obtain ⟨n, _, hpow⟩ :=
      (compact_le_radical_iff IsCompactlyGeneratedMul.isCompactElement_top).mp htop.symm.le
    rw [← one_eq_top, one_pow, one_eq_top] at hpow
    exact hq'.1.not_ge hpow
  · rw [le_iff_forall_isCompactElement] at hx ⊢
    push Not at hx
    obtain ⟨c, hc, hcx, hc_not⟩ := hx
    intro d hd hdy
    have hcd : IsCompactElement (c * d) := IsCompactlyGeneratedMul.isCompactElement_mul hc hd
    obtain ⟨n, hn, hcdn⟩ :=
      (compact_le_radical_iff hcd).mp ((mul_le_mul hcx hdy).trans hxy)
    rw [mul_pow] at hcdn
    rcases hq'.2 (c ^ n) (d ^ n) hcdn with hcn | hdn
    · have hc_rad : c ≤ radical q := by
        calc c ≤ radical (c ^ n) := by rw [radical_pow c hn]; exact le_radical c
          _ ≤ radical (radical q) := radical_mono hcn
          _ = radical q := radical_idem q
      exact absurd hc_rad hc_not
    · exact (compact_le_radical_iff hd).mpr ⟨n, hn, hdn⟩

/-- Any element `q` whose radical `radical q` is maximal is primary. -/
theorem isPrimary_of_isMaximal_radical {q : L} (hm : IsMaximal (radical q)) : IsPrimary q := by
  rw [isPrimary_iff]
  refine ⟨lt_top_iff_ne_top.mpr (by rintro rfl; exact (isMaximal_iff.mp hm).1.ne radical_top),
    fun a b hab ↦ or_iff_not_imp_right.mpr fun hb ↦ ?_⟩
  have hsup_rad : radical (b ⊔ q) = ⊤ := top_unique <| by
    calc (⊤ : L) = radical ⊤ := radical_top.symm
      _ = radical (b ⊔ radical q) := by rw [hm.sup_eq_top_of_not_le hb]
      _ ≤ radical (radical b ⊔ radical q) :=
        radical_mono (sup_le_sup_right (le_radical b) (radical q))
      _ = radical (b ⊔ q) := radical_sup_radical b q
  obtain ⟨n, _, hpow⟩ :=
    (compact_le_radical_iff IsCompactlyGeneratedMul.isCompactElement_top).mp
      hsup_rad.symm.le
  rw [← one_eq_top, one_pow, one_eq_top] at hpow
  calc a = a * ⊤ := (mul_top a).symm
    _ = a * (b ⊔ q) := by rw [top_unique hpow]
    _ = a * b ⊔ a * q := Quantale.mul_sup_distrib
    _ ≤ q := sup_le hab (mul_le_right a q)

/-- The binary meet of two primary elements with the same radical is primary. -/
theorem IsPrimary.inf {q₁ q₂ : L} (hq₁ : IsPrimary q₁) (hq₂ : IsPrimary q₂)
    (hrad : radical q₁ = radical q₂) : IsPrimary (q₁ ⊓ q₂) := by
  rw [isPrimary_iff] at hq₁ hq₂ ⊢
  refine ⟨inf_le_left.trans_lt hq₁.1, fun a b hab ↦ or_iff_not_imp_right.mpr fun hb ↦ ?_⟩
  rw [radical_inf, hrad, inf_idem] at hb
  have hb₁ : ¬ b ≤ radical q₁ := by rwa [hrad]
  exact le_inf ((hq₁.2 a b (hab.trans inf_le_left)).resolve_right hb₁)
    ((hq₂.2 a b (hab.trans inf_le_right)).resolve_right hb)

end PrimaryCalculus

/-! ### Principal Elements and Anderson `r`-Lattices -/

section PrincipalDefs

variable {L : Type*} [Semigroup L] [CompleteLattice L]

/-- An element `m` is *meet-principal* (Dilworth) if `a ⊓ (m * b) = m * (residual a m ⊓ b)` for all
`a, b : L`. -/
def IsMeetPrincipalElem (m : L) : Prop := ∀ a b : L, a ⊓ (m * b) = m * (residual a m ⊓ b)

@[simp, grind =]
lemma isMeetPrincipalElem_iff {m : L} :
    IsMeetPrincipalElem m ↔ ∀ a b : L, a ⊓ (m * b) = m * (residual a m ⊓ b) := Iff.rfl

lemma isMeetPrincipalElem_def (m : L) :
    IsMeetPrincipalElem m = (∀ a b : L, a ⊓ (m * b) = m * (residual a m ⊓ b)) :=
  propext isMeetPrincipalElem_iff

/-- An element `m` is *join-principal* (Dilworth) if `a ⊔ residual b m = residual (a * m ⊔ b) m`
for all `a, b : L`. -/
def IsJoinPrincipalElem (m : L) : Prop := ∀ a b : L, a ⊔ residual b m = residual (a * m ⊔ b) m

@[simp, grind =]
lemma isJoinPrincipalElem_iff {m : L} :
    IsJoinPrincipalElem m ↔ ∀ a b : L, a ⊔ residual b m = residual (a * m ⊔ b) m := Iff.rfl

lemma isJoinPrincipalElem_def (m : L) :
    IsJoinPrincipalElem m = (∀ a b : L, a ⊔ residual b m = residual (a * m ⊔ b) m) :=
  propext isJoinPrincipalElem_iff

/-- An element `m` is a *principal element* (Dilworth) if it is meet- and join-principal. -/
def IsPrincipalElem (m : L) : Prop := IsMeetPrincipalElem m ∧ IsJoinPrincipalElem m

@[simp, grind =]
lemma isPrincipalElem_iff {m : L} :
    IsPrincipalElem m ↔ IsMeetPrincipalElem m ∧ IsJoinPrincipalElem m :=
  Iff.rfl

lemma isPrincipalElem_def (m : L) :
    IsPrincipalElem m = (IsMeetPrincipalElem m ∧ IsJoinPrincipalElem m) :=
  propext isPrincipalElem_iff

/-- Weak join-principal specialization at `b = ⊥`: `a ⊔ ann m = residual (a * m) m`. -/
lemma IsJoinPrincipalElem.sup_ann_eq_residual_mul {m : L} (hm : IsJoinPrincipalElem m) (a : L) :
    a ⊔ ann m = residual (a * m) m := by
  simpa [ann_eq_residual] using isJoinPrincipalElem_iff.mp hm a ⊥

end PrincipalDefs

section PrincipalIntegralBasic

/-- Weak meet-principal specialization at `b = ⊤`: `a ⊓ m = m * residual a m`. -/
lemma IsMeetPrincipalElem.inf_eq_mul_residual {L : Type*} [CommMonoid L] [CompleteLattice L]
    [IsIntegral L] {m : L} (hm : IsMeetPrincipalElem m) (a : L) :
    a ⊓ m = m * residual a m := by
  simpa [mul_top, inf_top_eq] using isMeetPrincipalElem_iff.mp hm a ⊤

/-- In any quantale, `⊥` is a principal element. -/
lemma isPrincipalElem_bot {L : Type*} [Semigroup L] [CompleteLattice L] [IsQuantale L] :
    IsPrincipalElem (⊥ : L) := by
  have hres (x : L) : residual x ⊥ = ⊤ :=
    top_unique (le_residual_iff.mpr (by rw [Quantale.mul_bot]; exact bot_le))
  rw [isPrincipalElem_iff, isMeetPrincipalElem_iff, isJoinPrincipalElem_iff]
  exact ⟨fun a b ↦ by simp [Quantale.bot_mul], fun a b ↦ by simp [hres]⟩

end PrincipalIntegralBasic

section PrincipalCommQuantale

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L]

/-- Characterization of `IsMeetPrincipalElem` by `a ⊓ (m * b) ≤ m * (residual a m ⊓ b)`. -/
lemma isMeetPrincipalElem_iff_le {m : L} :
    IsMeetPrincipalElem m ↔ ∀ a b : L, a ⊓ (m * b) ≤ m * (residual a m ⊓ b) :=
  ⟨fun hm a b ↦ (isMeetPrincipalElem_iff.mp hm a b).le,
    fun h ↦ isMeetPrincipalElem_iff.mpr fun a b ↦
      le_antisymm (h a b) (le_inf ((mul_le_mul_left' inf_le_left m).trans (mul_residual_le a m))
        (mul_le_mul_left' inf_le_right m))⟩

/-- Characterization of `IsJoinPrincipalElem` by `residual (a * m ⊔ b) m ≤ a ⊔ residual b m`. -/
lemma isJoinPrincipalElem_iff_le {m : L} :
    IsJoinPrincipalElem m ↔ ∀ a b : L, residual (a * m ⊔ b) m ≤ a ⊔ residual b m :=
  ⟨fun hm a b ↦ (isJoinPrincipalElem_iff.mp hm a b).symm.le,
    fun h ↦ isJoinPrincipalElem_iff.mpr fun a b ↦
      le_antisymm
        (sup_le (le_residual_iff.mpr le_sup_left) (residual_mono_anti le_sup_right le_rfl))
        (h a b)⟩

/-- Meet-principal elements are closed under binary multiplication. -/
lemma IsMeetPrincipalElem.mul {m n : L} (hm : IsMeetPrincipalElem m) (hn : IsMeetPrincipalElem n) :
    IsMeetPrincipalElem (m * n) := by
  rw [isMeetPrincipalElem_iff] at hm hn ⊢
  intro a b
  calc a ⊓ (m * n * b) = a ⊓ (m * (n * b)) := by rw [mul_assoc]
    _ = m * (residual a m ⊓ (n * b)) := hm a (n * b)
    _ = m * (n * (residual (residual a m) n ⊓ b)) := by rw [hn (residual a m) b]
    _ = m * n * (residual a (m * n) ⊓ b) := by rw [← mul_assoc, residual_residual]

/-- Join-principal elements are closed under binary multiplication. -/
lemma IsJoinPrincipalElem.mul {m n : L} (hm : IsJoinPrincipalElem m) (hn : IsJoinPrincipalElem n) :
    IsJoinPrincipalElem (m * n) := by
  rw [isJoinPrincipalElem_iff] at hm hn ⊢
  intro a b
  calc a ⊔ residual b (m * n) = a ⊔ residual (residual b m) n := by rw [residual_residual]
    _ = residual (a * n ⊔ residual b m) n := hn a (residual b m)
    _ = residual (residual (a * n * m ⊔ b) m) n := by rw [hm (a * n) b]
    _ = residual (a * (m * n) ⊔ b) (m * n) := by
      rw [residual_residual, mul_assoc a n m, mul_comm n m]

/-- Principal elements are closed under binary multiplication. -/
lemma IsPrincipalElem.mul {m n : L} (hm : IsPrincipalElem m) (hn : IsPrincipalElem n) :
    IsPrincipalElem (m * n) :=
  ⟨hm.1.mul hn.1, hm.2.mul hn.2⟩

end PrincipalCommQuantale

section PrincipalIntegralQuantale

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L] [IsIntegral L]

/-- Divisibility characterization of order below a meet-principal element:
`a ≤ m ↔ ∃ b : L, a = m * b`. -/
lemma IsMeetPrincipalElem.le_iff_exists_mul {m a : L} (hm : IsMeetPrincipalElem m) :
    a ≤ m ↔ ∃ b : L, a = m * b :=
  ⟨fun ha ↦ ⟨residual a m, by rw [← hm.inf_eq_mul_residual a, inf_eq_left.mpr ha]⟩,
    fun ⟨b, hb⟩ ↦ hb ▸ mul_le_left m b⟩

@[simp, grind =]
lemma residual_top (a : L) : residual a ⊤ = a :=
  le_antisymm (by simpa [mul_top] using residual_mul_le a ⊤)
    (le_residual_iff.mpr (by rw [mul_top]))

@[simp, grind =]
lemma residual_self_eq_top (a : L) : residual a a = ⊤ :=
  top_unique (le_residual_iff.mpr (top_mul a).le)

/-- In an integral multiplicative lattice, `⊤` is a principal element. -/
lemma isPrincipalElem_top : IsPrincipalElem (⊤ : L) := by
  rw [isPrincipalElem_iff, isMeetPrincipalElem_iff, isJoinPrincipalElem_iff]
  exact ⟨fun a b ↦ by simp, fun a b ↦ by simp⟩

/-- Principal elements are closed under natural-number powers. -/
lemma IsPrincipalElem.pow {m : L} (hm : IsPrincipalElem m) : ∀ n : ℕ, IsPrincipalElem (m ^ n)
  | 0 => by rw [pow_zero, one_eq_top]; exact isPrincipalElem_top
  | n + 1 => by rw [pow_succ]; exact (hm.pow n).mul hm

end PrincipalIntegralQuantale

/-! ### Principally Generated Lattices, `r`-Lattices, and Anderson's Theorem -/

/-- A multiplicative lattice `L` is *principally generated* if every element is the supremum of
the principal elements below it. -/
class IsPrincipalElemGenerated (L : Type*) [Semigroup L] [CompleteLattice L] : Prop where
  /-- Every element equals the join of all principal elements below it. -/
  eq_sSup_isPrincipalElem : ∀ x : L, x = sSup {m : L | IsPrincipalElem m ∧ m ≤ x}

lemma isPrincipalElemGenerated_iff (L : Type*) [Semigroup L] [CompleteLattice L] :
    IsPrincipalElemGenerated L ↔ ∀ x : L, x = sSup {m : L | IsPrincipalElem m ∧ m ≤ x} :=
  ⟨fun h ↦ h.eq_sSup_isPrincipalElem, fun h ↦ ⟨h⟩⟩

/-- Equivalent characterization of `MultiplicativeLattice.IsPrincipalElemGenerated` quantifying
only over nonzero (`≠ ⊥`) elements. -/
lemma isPrincipalElemGenerated_iff_ne_bot (L : Type*) [Semigroup L] [CompleteLattice L] :
    IsPrincipalElemGenerated L ↔
      ∀ x : L, x ≠ ⊥ → x = sSup {m : L | IsPrincipalElem m ∧ m ≤ x} := by
  rw [isPrincipalElemGenerated_iff]
  refine ⟨fun h x _ ↦ h x, fun h x ↦ ?_⟩
  rcases eq_or_ne x ⊥ with rfl | hx
  · exact le_antisymm bot_le (sSup_le fun _ hm ↦ hm.2)
  · exact h x hx

/-- An Anderson *`r`-lattice* is a modular, principally generated, compactly generated complete
lattice with commutative monoid multiplication whose top element `⊤` is compact. -/
class IsRLattice (L : Type*) [CommMonoid L] [CompleteLattice L] : Prop
    extends IsModularLattice L, IsPrincipalElemGenerated L, IsCompactlyGenerated L where
  /-- The top element `⊤` is compact. -/
  isCompactElement_top : IsCompactElement (⊤ : L)

lemma isRLattice_iff (L : Type*) [CommMonoid L] [CompleteLattice L] :
    IsRLattice L ↔ IsModularLattice L ∧ IsPrincipalElemGenerated L ∧
      IsCompactlyGenerated L ∧ IsCompactElement (⊤ : L) :=
  ⟨fun h ↦ ⟨h.toIsModularLattice, h.toIsPrincipalElemGenerated, h.toIsCompactlyGenerated,
      h.isCompactElement_top⟩, fun ⟨h1, h2, h3, h4⟩ ↦ @IsRLattice.mk L _ _ h1 h2 h3 h4⟩

section AndersonTheorem

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L] [IsIntegral L]

/-- **Anderson's compactness theorem for principal elements.** In a compactly generated integral
multiplicative lattice with `⊤` compact, every principal element is compact. -/
theorem IsPrincipalElem.isCompactElement [IsCompactlyGenerated L]
    (htop : IsCompactElement (⊤ : L)) {m : L} (hm : IsPrincipalElem m) :
    IsCompactElement m := by
  rw [isCompactElement_iff_le_of_directed_sSup_le]
  intro S hS hdir hle
  let T : Set L := (fun x ↦ residual x m) '' S
  let u : L := sSup T
  have hm_eq : m = u * m := by
    calc m = sSup S ⊓ m := (inf_eq_right.mpr hle).symm
      _ = ⨆ x ∈ S, x ⊓ m := hdir.sSup_inf_eq
      _ = ⨆ x ∈ S, m * residual x m :=
        iSup_congr fun x ↦ iSup_congr fun _ ↦ hm.1.inf_eq_mul_residual x
      _ = ⨆ y ∈ T, m * y := (iSup_image).symm
      _ = m * u := (IsQuantale.mul_sSup_distrib m T).symm
      _ = u * m := mul_comm m u
  have hu_sup : u ⊔ residual ⊥ m = ⊤ := by
    calc u ⊔ residual ⊥ m = residual (u * m ⊔ ⊥) m := isJoinPrincipalElem_iff.mp hm.2 u ⊥
      _ = residual m m := by rw [sup_bot_eq, ← hm_eq]
      _ = ⊤ := residual_self_eq_top m
  obtain ⟨x₀, hx₀⟩ := hS
  have hbot_le_u : residual ⊥ m ≤ u :=
    (residual_mono_anti bot_le le_rfl).trans (le_sSup (Set.mem_image_of_mem _ hx₀))
  have hu_top : u = ⊤ := by rwa [sup_eq_left.mpr hbot_le_u] at hu_sup
  have hT_dir : DirectedOn (· ≤ ·) T := by
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
    obtain ⟨z, hz, hx₁z, hx₂z⟩ := hdir x₁ hx₁ x₂ hx₂
    exact ⟨residual z m, Set.mem_image_of_mem _ hz,
      residual_mono_anti hx₁z le_rfl, residual_mono_anti hx₂z le_rfl⟩
  obtain ⟨_, ⟨x, hxS, rfl⟩, htop_le⟩ :=
    (isCompactElement_iff_le_of_directed_sSup_le (⊤ : L)).mp htop T
      ⟨_, Set.mem_image_of_mem _ hx₀⟩ hT_dir hu_top.symm.le
  exact ⟨x, hxS, (top_mul m).symm.le.trans (le_residual_iff.mp htop_le)⟩

/-- In a principally generated, compactly generated integral multiplicative lattice with `⊤`
compact, an element is compact iff it is the supremum of a finite set of principal elements. -/
theorem isCompactElement_iff_exists_finset_sup_isPrincipalElem
    [IsPrincipalElemGenerated L] [IsCompactlyGenerated L] (htop : IsCompactElement (⊤ : L))
    {a : L} :
    IsCompactElement a ↔
      ∃ t : Finset L, (∀ m ∈ t, IsPrincipalElem m) ∧ t.sup id = a := by
  constructor
  · intro ha
    let S : Set L := {m : L | IsPrincipalElem m ∧ m ≤ a}
    have haS : a = sSup S := IsPrincipalElemGenerated.eq_sSup_isPrincipalElem a
    obtain ⟨t, htS, hat⟩ := (isCompactElement_iff_exists_le_sSup_of_le_sSup a).mp ha S haS.le
    exact ⟨t, fun m hm ↦ (htS hm).1, le_antisymm (Finset.sup_le fun m hm ↦ (htS hm).2) hat⟩
  · rintro ⟨t, ht, rfl⟩
    exact isCompactElement_finsetSup t fun m hm ↦ (ht m hm).isCompactElement htop

/-- **Anderson's theorem for `r`-lattices.** Every integral `r`-lattice is a compactly generated
multiplicative lattice (`IsCompactlyGeneratedMul`). -/
instance (priority := 100) IsRLattice.toIsCompactlyGeneratedMul [IsRLattice L] :
    IsCompactlyGeneratedMul L where
  isCompactElement_top := IsRLattice.isCompactElement_top
  isCompactElement_mul := by
    classical
    intro a b ha hb
    have htop : IsCompactElement (⊤ : L) := IsRLattice.isCompactElement_top
    obtain ⟨ta, hta, rfl⟩ := (isCompactElement_iff_exists_finset_sup_isPrincipalElem htop).mp ha
    obtain ⟨tb, htb, rfl⟩ := (isCompactElement_iff_exists_finset_sup_isPrincipalElem htop).mp hb
    have hmul : (ta.sup id) * (tb.sup id) = (ta ×ˢ tb).sup (fun p ↦ p.1 * p.2) := by
      apply le_antisymm
      · rw [Finset.sup_id_eq_sSup ta, Finset.sup_id_eq_sSup tb, IsQuantale.sSup_mul_distrib]
        refine iSup₂_le fun m hm ↦ ?_
        rw [IsQuantale.mul_sSup_distrib]
        exact iSup₂_le fun n hn ↦
          Finset.le_sup (f := fun p : L × L ↦ p.1 * p.2) (b := (m, n))
            (Finset.mem_product.mpr ⟨hm, hn⟩)
      · refine Finset.sup_le fun p hp ↦ ?_
        rw [Finset.mem_product] at hp
        exact mul_le_mul (Finset.le_sup (f := id) hp.1) (Finset.le_sup (f := id) hp.2)
    rw [hmul]
    refine isCompactElement_finsetSup (ta ×ˢ tb) fun p hp ↦ ?_
    rw [Finset.mem_product] at hp
    exact ((hta p.1 hp.1).mul (htb p.2 hp.2)).isCompactElement htop

end AndersonTheorem

/-! ### Canonical `Ideal R` Instances and Dictionary -/

section IdealSemiring

variable {R : Type*} [CommSemiring R]

/-- Over any commutative semiring `R`, `(1 : Ideal R) = ⊤`. -/
scoped instance instIdealIsIntegral : MultiplicativeLattice.IsIntegral (Ideal R) :=
  ⟨Ideal.one_eq_top⟩

/-- Over any commutative semiring `R`, `Ideal R` satisfies `IsCompactlyGeneratedMul`. -/
scoped instance instIdealIsCompactlyGeneratedMul :
    MultiplicativeLattice.IsCompactlyGeneratedMul (Ideal R) where
  isCompactElement_top := Ideal.isCompactElement_top
  isCompactElement_mul _ _ hI hJ :=
    (Submodule.fg_iff_compact _).mp
      (Ideal.FG.mul ((Submodule.fg_iff_compact _).mpr hI) ((Submodule.fg_iff_compact _).mpr hJ))

/-- On `Ideal R`, `residual I J` coincides with the colon ideal `I.colon (J : Set R)`. -/
@[simp, grind =]
lemma residual_ideal_eq (I J : Ideal R) : residual I J = I.colon (J : Set R) :=
  le_antisymm (Ideal.le_colon_set_iff.mpr (residual_mul_le I J))
    (le_residual_iff.mpr (Ideal.colon_set_mul_le I J))

/-- On `Ideal R`, `radical I` coincides with the ring-theoretic ideal radical `I.radical`. -/
@[simp, grind =]
lemma radical_ideal_eq (I : Ideal R) : radical I = I.radical := by
  apply le_antisymm
  · rw [radical_def]
    exact sSup_le fun _ ⟨_, n, _, hJn⟩ _ hx ↦
      Ideal.mem_radical_iff.mpr ⟨n, hJn (Ideal.pow_mem_pow hx n)⟩
  · intro x hx
    obtain ⟨n, hxn⟩ := Ideal.mem_radical_iff.mp hx
    have hxm : ∃ m : ℕ, 0 < m ∧ x ^ m ∈ I := by
      rcases eq_or_ne n 0 with rfl | hn
      · rw [pow_zero] at hxn
        exact ⟨1, Nat.one_pos, by simpa using I.mul_mem_left x hxn⟩
      · exact ⟨n, Nat.pos_of_ne_zero hn, hxn⟩
    obtain ⟨m, hm, hmem⟩ := hxm
    have hc : IsCompactElement (Ideal.span {x}) :=
      (Submodule.fg_iff_compact _).mp (Submodule.fg_span_singleton x)
    have hpow : (Ideal.span {x}) ^ m ≤ I := by
      rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]; exact hmem
    exact ((compact_le_radical_iff hc).mpr ⟨m, hm, hpow⟩) (Ideal.mem_span_singleton_self x)

/-- An ideal `I : Ideal R` is proper in `Ideal R` iff `I ≠ ⊤`. -/
lemma isProper_ideal_iff {I : Ideal R} : IsProper I ↔ I ≠ ⊤ := by
  rw [isProper_iff, lt_top_iff_ne_top]

/-- An ideal `P : Ideal R` is prime in `Ideal R` as a multiplicative lattice iff `P.IsPrime`. -/
lemma isPrime_ideal_iff {P : Ideal R} : IsPrime P ↔ P.IsPrime := by
  rw [isPrime_iff, lt_top_iff_ne_top, Ideal.isPrime_iff]
  refine and_congr_right' ⟨fun h x y hxy ↦ ?_, fun h I J hIJ ↦ ?_⟩
  · have hle : Ideal.span {x} * Ideal.span {y} ≤ P := by
      rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem]; exact hxy
    simpa [Ideal.span_singleton_le_iff_mem] using h (Ideal.span {x}) (Ideal.span {y}) hle
  · rw [or_iff_not_imp_left]; intro hI
    obtain ⟨x, hxI, hxP⟩ := not_le_iff_exists_mem_notMem.mp hI
    exact fun y hyJ ↦ (h (hIJ (Ideal.mul_mem_mul hxI hyJ))).resolve_left hxP

/-- An ideal `Q : Ideal R` is primary in `Ideal R` as a multiplicative lattice iff `Q.IsPrimary`. -/
lemma isPrimary_ideal_iff {Q : Ideal R} : IsPrimary Q ↔ Q.IsPrimary := by
  rw [isPrimary_iff, lt_top_iff_ne_top, radical_ideal_eq, Ideal.isPrimary_iff]
  refine and_congr_right' ⟨fun h x y hxy ↦ ?_, fun h I J hIJ ↦ ?_⟩
  · have hle : Ideal.span {x} * Ideal.span {y} ≤ Q := by
      rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem]; exact hxy
    simpa [Ideal.span_singleton_le_iff_mem] using h (Ideal.span {x}) (Ideal.span {y}) hle
  · rw [or_iff_not_imp_left]; intro hI
    obtain ⟨x, hxI, hxQ⟩ := not_le_iff_exists_mem_notMem.mp hI
    exact fun y hyJ ↦ (h (hIJ (Ideal.mul_mem_mul hxI hyJ))).resolve_left hxQ

/-- The ideal lattice `Ideal R` is reduced as a multiplicative lattice iff `_root_.IsReduced R`. -/
lemma isReduced_ideal_iff : IsReduced (Ideal R) ↔ _root_.IsReduced R := by
  rw [isReduced_iff, _root_.isReduced_iff]
  refine ⟨fun hL x ⟨n, hxn⟩ ↦ ?_, fun hR I n _ hIn ↦ (Submodule.eq_bot_iff I).mpr fun x hx ↦
    hR x ⟨n, (Submodule.mem_bot R).mp (hIn ▸ Ideal.pow_mem_pow hx n)⟩⟩
  cases n with
  | zero => rw [pow_zero] at hxn; simpa [hxn] using (mul_one x).symm
  | succ m =>
    have hpow : (Ideal.span {x}) ^ (m + 1) = ⊥ := by
      rw [Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot]; exact hxn
    exact Ideal.span_singleton_eq_bot.mp (hL (Nat.succ_pos m) hpow)

end IdealSemiring

section IdealCommRing

variable {R : Type*} [CommRing R]

/-- Every principal ideal `Ideal.span {r}` over a commutative ring `R` is a Dilworth principal
element (`MultiplicativeLattice.IsPrincipalElem`) in `Ideal R`. -/
theorem isPrincipalElem_ideal_span_singleton (r : R) :
    MultiplicativeLattice.IsPrincipalElem (Ideal.span {r}) := by
  refine ⟨isMeetPrincipalElem_iff_le.mpr fun A B x ⟨hxA, hxB⟩ ↦ ?_,
    isJoinPrincipalElem_iff_le.mpr fun A B x hx ↦ ?_⟩
  · obtain ⟨b, hbB, rfl⟩ := Ideal.mem_span_singleton_mul.mp hxB
    have hbA : b ∈ residual A (Ideal.span {r}) := by
      rw [residual_ideal_eq, Ideal.mem_colon_set_iff]; intro y hy
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hy
      exact (show b * (r * c) = c * (r * b) by ring) ▸ A.mul_mem_left c hxA
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self r) ⟨hbA, hbB⟩
  · rw [residual_ideal_eq, Ideal.mem_colon_set_iff] at hx
    have hxr : x * r ∈ Ideal.span {r} * A ⊔ B :=
      mul_comm (Ideal.span {r}) A ▸ hx r (Ideal.mem_span_singleton_self r)
    obtain ⟨u, hu, v, hvB, huv⟩ := Submodule.mem_sup.mp hxr
    obtain ⟨a, haA, rfl⟩ := Ideal.mem_span_singleton_mul.mp hu
    have hw : x - a ∈ residual B (Ideal.span {r}) := by
      rw [residual_ideal_eq, Ideal.mem_colon_set_iff]; intro y hy
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hy
      have hv_eq : x * r - r * a = v := (eq_sub_of_add_eq' huv).symm
      rw [show (x - a) * (r * c) = c * (x * r - r * a) by ring, hv_eq]
      exact B.mul_mem_left c hvB
    exact Submodule.mem_sup.mpr ⟨a, haA, x - a, hw, add_sub_cancel a x⟩

/-- Over any commutative ring `R`, `Ideal R` is principally generated by `Ideal.span {r}`. -/
scoped instance instIdealIsPrincipalElemGenerated :
    MultiplicativeLattice.IsPrincipalElemGenerated (Ideal R) where
  eq_sSup_isPrincipalElem I := le_antisymm (fun r hr ↦ by
    have hle : Ideal.span {r} ≤ sSup {m : Ideal R | IsPrincipalElem m ∧ m ≤ I} :=
      le_sSup ⟨isPrincipalElem_ideal_span_singleton r, (Ideal.span_singleton_le_iff_mem I).mpr hr⟩
    exact hle (Ideal.mem_span_singleton_self r)) (sSup_le fun _ hm ↦ hm.2)

/-- Over any commutative ring `R`, `Ideal R` forms an Anderson `r`-lattice. -/
scoped instance instIdealIsRLattice : MultiplicativeLattice.IsRLattice (Ideal R) where
  isCompactElement_top := Ideal.isCompactElement_top

end IdealCommRing

/-! ### Concrete Ring-Ideal Witnesses Separating Primary Notions -/

section ConcreteWitnesses

/-- In `Ideal ℤ`, the principal ideal `(4)` is primary. -/
theorem isPrimary_span_four_int : IsPrimary (Ideal.span {(4 : ℤ)}) := by
  rw [isPrimary_ideal_iff, Ideal.isPrimary_iff]
  refine ⟨fun htop ↦ ?_, fun {x y} hxy ↦ ?_⟩
  · obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (htop ▸ Submodule.mem_top : (1 : ℤ) ∈ _)
    omega
  · by_cases hy : (2 : ℤ) ∣ y
    · obtain ⟨k, rfl⟩ := hy
      exact Or.inr (Ideal.mem_radical_iff.mpr ⟨2, Ideal.mem_span_singleton.mpr ⟨k ^ 2, by ring⟩⟩)
    · obtain ⟨m, hm⟩ := Ideal.mem_span_singleton.mp hxy
      have hcop0 : IsCoprime (2 : ℤ) y := ⟨-(y / 2), 1, by omega⟩
      have hcop : IsCoprime (4 : ℤ) y := by simpa using hcop0.mul_left hcop0
      exact Or.inl (Ideal.mem_span_singleton.mpr (hcop.dvd_of_dvd_mul_right ⟨m, hm⟩))

/-- In `Ideal ℤ`, `(4)` is primary but not prime (`2 * 2 ∈ (4)` while `2 ∉ (4)`). -/
theorem not_isPrime_span_four_int : ¬ IsPrime (Ideal.span {(4 : ℤ)}) := by
  rw [isPrime_ideal_iff]; intro hp
  have hmem : (2 : ℤ) * 2 ∈ Ideal.span {(4 : ℤ)} := Ideal.mem_span_singleton.mpr ⟨1, by norm_num⟩
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp ((hp.mem_or_mem hmem).elim id id)
  omega

/-- In `Ideal (ZMod 6)`, `(⊥ : Ideal (ZMod 6))` is weakly primary (`isWeaklyPrimary_bot`) yet not
primary (`2 * 3 = 0` while `2 ≠ 0` and `3 ^ n ≠ 0` for all `n : ℕ`). -/
theorem not_isPrimary_bot_zmod_six : ¬ IsPrimary (⊥ : Ideal (ZMod 6)) := by
  rw [isPrimary_ideal_iff, Ideal.isPrimary_iff]; rintro ⟨_, hprim⟩
  have hmul : (2 : ZMod 6) * 3 ∈ (⊥ : Ideal (ZMod 6)) := by rw [Submodule.mem_bot]; decide
  rcases hprim hmul with h2 | h3
  · rw [Submodule.mem_bot] at h2; exact absurd h2 (by decide)
  · obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp h3
    rw [Submodule.mem_bot] at hn
    have hpow : ∀ m : ℕ, (3 : ZMod 6) ^ (m + 1) = 3 := fun m ↦ by
      induction m with | zero => decide | succ m ih => rw [pow_succ, ih]; decide
    cases n with
    | zero => exact absurd hn (by decide)
    | succ k => rw [hpow k] at hn; exact absurd hn (by decide)

end ConcreteWitnesses

end MultiplicativeLattice
