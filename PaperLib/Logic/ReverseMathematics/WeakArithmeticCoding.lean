module

public import PaperLib.Logic.ReverseMathematics.SecondOrderModel

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Internal Arithmetic Coding, Bitmasks, and Finite Pigeonhole in $\mathsf{I}\Sigma^0_0$

This module develops internal arithmetic coding over models $(M, \mathcal{S})$ of
$\mathsf{I}\Sigma^0_0$ and $\mathsf{RCA}_0^*$ in $\mathcal{L}_2^{\mathrm{exp}}$:
- Euclidean division (`ExpArith.divM`, `ExpArith.modM`), Cantor pairing (`ExpArith.mPair`,
  `ExpArith.mUnpair1`, `ExpArith.mUnpair2`, `ExpArith.mPairEqFormula`), binary bit extraction
  (`ExpArith.bitM`, `ExpArith.bitMEqFormula`), base-$2^k$ sequence coding (`ExpArith.seqAt`,
  `ExpArith.seqAtEqFormula`, `ExpArith.exists_seq_code_of_isigma0`), and coded total functions
  (`IsCodedFun`, `ModelsRCA0Star.isCodedFun_of_delta1`);
- bitmask insertion (`ExpArith.bitM_add_exp2`), bitmask cardinality (`ExpArith.cardMask`,
  `ExpArith.cardMaskEqFormula`, `ExpArith.cardMask_zero`, `ExpArith.cardMask_add_exp2`,
  `ExpArith.cardMask_le`), and finite pigeonhole in $\mathsf{I}\Sigma^0_0$
  (`ExpArith.pigeonhole_sigma0_of_isigma0`, `ExpArith.pigeonhole_seqAt_of_isigma0`).

## Main declarations

- `ExpArith.exists_div_mod_of_isigma0`, `ExpArith.divM`, `ExpArith.modM`, `ExpArith.mPair`,
  `ExpArith.mUnpair1`, `ExpArith.mUnpair2`, `ExpArith.mPairEqFormula`, `ExpArith.bitM`,
  `ExpArith.bitMEqFormula`, `ExpArith.seqAt`, `ExpArith.seqAtEqFormula`,
  `ExpArith.exists_seq_code_of_isigma0`, `IsCodedFun`, `ModelsRCA0Star.isCodedFun_of_delta1`:
  internal arithmetic coding over $\mathsf{I}\Sigma^0_0$ and $\mathsf{RCA}_0^*$.
- `ExpArith.bitM_add_exp2`, `ExpArith.cardMask`, `ExpArith.cardMaskEqFormula`,
  `ExpArith.cardMask_zero`, `ExpArith.cardMask_add_exp2`, `ExpArith.cardMask_le`,
  `ExpArith.pigeonhole_sigma0_of_isigma0`, `ExpArith.pigeonhole_seqAt_of_isigma0`:
  bitmask operations, popcount, and finite pigeonhole in $\mathsf{I}\Sigma^0_0$.

## References

* Stephen G. Simpson (2009), Subsystems of Second Order Arithmetic (2nd ed., Cambridge
  University Press), for L2 syntax/semantics, RCA₀, ACA₀, Σ⁰₁-CA / ranges of injections, and
  König's lemma in ACA₀.
* Stephen G. Simpson and Rick L. Smith (1986), Factorization of polynomials and Σ⁰₁ induction,
  Annals of Pure and Applied Logic 31, 289–306, for L2^exp, RCA₀*, and elementary-cut
  nonstandard models.
* Saharon Shelah (1988), Primitive recursive bounds for van der Waerden numbers, Journal of the
  American Mathematical Society 1(3), 683–697, for the single-induction proof of Hales–Jewett
  and finite van der Waerden in IΣ⁰₁.
* Jeffry L. Hirst (1987), Combinatorics in Subsystems of Second Order Arithmetic (PhD thesis,
  Pennsylvania State University), for the equivalence RT¹_{<∞} ↔ BΣ⁰₂ (refined to RCA₀* by Keita
  Yokoyama)
-/

@[expose] public section

section InternalCoding
namespace ExpArith

section ArithOps
variable {M : Type*} [ExpArith M]

/-- Euclidean division holds in every `ExpArith` model of $\mathsf{I}\Sigma^0_0$. -/
theorem exists_div_mod_of_isigma0 {𝒮 : Set (Set M)} (hI0 : ModelsISigma 0 M 𝒮)
    {a b : M} (hb : 0 < b) : ∃ q r : M, a = b * q + r ∧ r < b := by
  let φ : L2Formula 2 0 :=
    L2Formula.bdExLe (.var (Fin.last 1)) (L2Formula.bdExLt (.var (Fin.last 0).castSucc.castSucc)
      (.eq (.var (Fin.last 1).castSucc.castSucc)
        (.add (.mul (.var (Fin.last 0).castSucc.castSucc.castSucc) (.var (Fin.last 2).castSucc))
          (.var (Fin.last 3)))))
  have hφ : φ.IsSigma 0 := L2Formula.IsSigma0.bdExLe _ (.bdExLt _ (.eq _ _))
  let v0 : Fin 1 → M := fun _ ↦ b
  have hev : ∀ x : M, φ.Holds (Fin.snoc v0 x) Fin.elim0 ↔
      ∃ q ≤ x, ∃ r < b, x = b * q + r := fun x ↦ by
    simp only [φ, L2Formula.holds_bdExLe, L2Formula.holds_bdExLt, L2Formula.holds_eq,
      L2Term.eval_var, L2Term.eval_add, L2Term.eval_mul, Fin.snoc_last, Fin.snoc_castSucc, v0]
  have hbase : φ.Holds (Fin.snoc v0 0) Fin.elim0 := (hev 0).mpr ⟨0, le_rfl, 0, hb, by simp⟩
  have hstep : ∀ x : M, φ.Holds (Fin.snoc v0 x) Fin.elim0 →
      φ.Holds (Fin.snoc v0 (x + 1)) Fin.elim0 := fun x hx ↦ by
    obtain ⟨q, hqx, r, hrb, heq⟩ := (hev x).mp hx
    rw [hev]
    rcases lt_or_eq_of_le (add_one_le_iff.mpr hrb) with hr1 | hr1
    · exact ⟨q, le_trans hqx (le_of_lt (lt_add_one x)), r + 1, hr1, by rw [heq, add_assoc]⟩
    · exact ⟨q + 1, add_le_add_left hqx 1, 0, hb,
        by rw [heq, add_assoc, hr1, mul_add, mul_one, add_zero]⟩
  obtain ⟨q, _, r, hrb, heq⟩ :=
    (hev a).mp (hI0 φ hφ v0 Fin.elim0 (fun j ↦ Fin.elim0 j) hbase hstep a)
  exact ⟨q, r, heq, hrb⟩

/-- Uniqueness of Euclidean quotient and remainder in any `ExpArith M`. -/
theorem div_mod_unique {a b q₁ r₁ q₂ r₂ : M}
    (h₁ : a = b * q₁ + r₁) (hr₁ : r₁ < b) (h₂ : a = b * q₂ + r₂) (hr₂ : r₂ < b) :
    q₁ = q₂ ∧ r₁ = r₂ := by
  have hlt : ∀ q r q' r' : M, a = b * q + r → r < b → a = b * q' + r' → q < q' → False := by
    intro q r q' r' hq hr hq' hlt
    have hstrict : b * q + r < b * q' + r' := calc
      b * q + r < b * q + b := add_lt_add_right hr _
      _ = b * (q + 1) := by rw [mul_add, mul_one]
      _ ≤ b * q' := mul_le_mul_of_nonneg_left (add_one_le_iff.mpr hlt) zero_le
      _ ≤ b * q' + r' := le_self_add
    exact ne_of_lt hstrict (hq.symm.trans hq')
  have hq : q₁ = q₂ := by
    rcases lt_trichotomy q₁ q₂ with h | rfl | h
    · exact (hlt q₁ r₁ q₂ r₂ h₁ hr₁ h₂ h).elim
    · rfl
    · exact (hlt q₂ r₂ q₁ r₁ h₂ hr₂ h₁ h).elim
  subst hq; exact ⟨rfl, add_left_cancel' (h₁.symm.trans h₂)⟩

/-- Internal Euclidean quotient $a / b$ in `ExpArith M` ($0$ if no quotient exists). -/
noncomputable def divM (a b : M) : M :=
  by classical exact if h : (∃ q r : M, a = b * q + r ∧ r < b) then Classical.choose h else 0

theorem divM_def (a b : M) :
    divM a b = (by classical exact
      if h : (∃ q r : M, a = b * q + r ∧ r < b) then Classical.choose h else 0) := rfl

/-- Internal Euclidean remainder $a \bmod b$ in `ExpArith M` ($a$ if no quotient exists). -/
noncomputable def modM (a b : M) : M :=
  by classical exact
    if h : (∃ q r : M, a = b * q + r ∧ r < b) then Classical.choose (Classical.choose_spec h) else a

theorem modM_def (a b : M) :
    modM a b = (by classical exact
      if h : (∃ q r : M, a = b * q + r ∧ r < b) then Classical.choose (Classical.choose_spec h)
      else a) := rfl

/-- Characterization of `divM` and `modM` whenever Euclidean division exists. -/
theorem divM_eq_and_modM_eq {a b q r : M} (heq : a = b * q + r) (hr : r < b) :
    divM a b = q ∧ modM a b = r := by
  classical
  have hex : ∃ q' r' : M, a = b * q' + r' ∧ r' < b := ⟨q, r, heq, hr⟩
  have hspec := Classical.choose_spec (Classical.choose_spec hex)
  rw [divM_def, modM_def]; split_ifs
  exact div_mod_unique hspec.1 hspec.2 heq hr

/-- Euclidean identity $b \cdot \mathrm{divM}\,a\,b + \mathrm{modM}\,a\,b = a$. -/
theorem mul_divM_add_modM {𝒮 : Set (Set M)} (hI0 : ModelsISigma 0 M 𝒮) {a b : M} (hb : 0 < b) :
    b * divM a b + modM a b = a := by
  obtain ⟨q, r, heq, hr⟩ := exists_div_mod_of_isigma0 hI0 hb
  obtain ⟨hq, hr'⟩ := divM_eq_and_modM_eq heq hr; rw [hq, hr', ← heq]

/-- Remainder bound $\mathrm{modM}\,a\,b < b$ under $\mathsf{I}\Sigma^0_0$. -/
theorem modM_lt {𝒮 : Set (Set M)} (hI0 : ModelsISigma 0 M 𝒮) {a b : M} (hb : 0 < b) :
    modM a b < b := by
  obtain ⟨q, r, heq, hr⟩ := exists_div_mod_of_isigma0 hI0 hb
  rw [(divM_eq_and_modM_eq heq hr).2]; exact hr

/-- Quotient bound $\mathrm{divM}\,a\,b \le a$ when $b > 0$. -/
theorem divM_le {𝒮 : Set (Set M)} (hI0 : ModelsISigma 0 M 𝒮) {a b : M} (hb : 0 < b) :
    divM a b ≤ a := by
  have hb1 : 1 ≤ b := by simpa using add_one_le_iff.mpr hb
  calc divM a b = 1 * divM a b := (one_mul _).symm
    _ ≤ b * divM a b := mul_le_mul_of_nonneg_right hb1 zero_le
    _ ≤ b * divM a b + modM a b := le_self_add
    _ = a := mul_divM_add_modM hI0 hb

/-- Internal Cantor pairing $\langle x, y \rangle = \lfloor (x + y)(x + y + 1)/2 \rfloor + y$. -/
noncomputable def mPair (x y : M) : M := divM ((x + y) * (x + y + 1)) 2 + y

theorem mPair_def (x y : M) : mPair x y = divM ((x + y) * (x + y + 1)) 2 + y := rfl

/-- Every $n(n + 1)$ is even in any `ExpArith` model of $\mathsf{I}\Sigma^0_0$. -/
theorem exists_two_mul_triangular {𝒮 : Set (Set M)} (hI0 : ModelsISigma 0 M 𝒮) (n : M) :
    ∃ t : M, 2 * t = n * (n + 1) := by
  obtain ⟨q, r, heq, hr⟩ := exists_div_mod_of_isigma0 hI0 (a := n) two_pos
  have h1 : r = 0 ∨ r = 1 := by
    have hle : r ≤ 1 := lt_add_one_iff.mp (by rwa [one_add_one_eq_two])
    rcases eq_or_lt_of_le (zero_le : 0 ≤ r) with h0 | hpos
    · exact Or.inl h0.symm
    · exact Or.inr (le_antisymm hle (by simpa using add_one_le_iff.mpr hpos))
  rcases h1 with rfl | rfl
  · rw [add_zero] at heq; exact ⟨q * (2 * q + 1), by rw [heq]; ring⟩
  · exact ⟨(2 * q + 1) * (q + 1), by rw [heq]; ring⟩

/-- `2 * divM (n * (n + 1)) 2 = n * (n + 1)` under $\mathsf{I}\Sigma^0_0$. -/
theorem two_mul_divM_triangular {𝒮 : Set (Set M)} (hI0 : ModelsISigma 0 M 𝒮) (n : M) :
    2 * divM (n * (n + 1)) 2 = n * (n + 1) := by
  obtain ⟨t, ht⟩ := exists_two_mul_triangular hI0 n
  rw [(divM_eq_and_modM_eq (q := t) (r := 0) (by rw [ht, add_zero]) two_pos).1, ht]

/-- Characterization of `mPair x y = p` via $2 p = (x + y)(x + y + 1) + 2 y$. -/
theorem mPair_eq_iff {𝒮 : Set (Set M)} (hI0 : ModelsISigma 0 M 𝒮) {x y p : M} :
    mPair x y = p ↔ (x + y) * (x + y + 1) + 2 * y = 2 * p := by
  constructor
  · rintro rfl; rw [mPair_def, mul_add 2, two_mul_divM_triangular hI0]
  · intro h; refine mul_left_cancel_of_pos two_pos ?_
    rw [mPair_def, mul_add 2, two_mul_divM_triangular hI0, h]

/-- Internal Cantor pairing is injective under $\mathsf{I}\Sigma^0_0$. -/
theorem mPair_injective {𝒮 : Set (Set M)} (hI0 : ModelsISigma 0 M 𝒮) {x₁ y₁ x₂ y₂ : M}
    (h : mPair x₁ y₁ = mPair x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  have htri : ∀ a b c d : M, a + b < c + d → mPair a b < mPair c d := by
    intro a b c d hlt
    have hle : a + b + 1 ≤ c + d := add_one_le_iff.mpr hlt
    have h2lt : 2 * mPair a b < 2 * mPair c d := by
      rw [mPair_def, mul_add 2, two_mul_divM_triangular hI0,
        mPair_def, mul_add 2, two_mul_divM_triangular hI0]
      set s := a + b
      calc s * (s + 1) + 2 * b
          ≤ s * (s + 1) + 2 * s :=
            add_le_add_right (mul_le_mul_of_nonneg_left le_add_self (le_of_lt two_pos)) _
        _ < s * (s + 1) + (2 * s + 2) := add_lt_add_right (lt_add_of_pos_right _ two_pos) _
        _ = (s + 1) * (s + 1 + 1) := by ring
        _ ≤ (c + d) * (c + d + 1) := mul_le_mul hle (add_le_add_left hle 1) zero_le zero_le
        _ ≤ (c + d) * (c + d + 1) + 2 * d := le_self_add
    by_contra hge
    exact not_lt_of_ge (mul_le_mul_of_nonneg_left (not_lt.mp hge) (le_of_lt two_pos)) h2lt
  have hs : x₁ + y₁ = x₂ + y₂ := by
    rcases lt_trichotomy (x₁ + y₁) (x₂ + y₂) with hlt | heq | hgt
    · exact absurd h (ne_of_lt (htri _ _ _ _ hlt))
    · exact heq
    · exact absurd h.symm (ne_of_lt (htri _ _ _ _ hgt))
  have hy : y₁ = y₂ := by simp only [mPair_def, hs] at h; exact add_left_cancel' h
  subst hy; exact ⟨add_right_cancel' hs, rfl⟩

/-- Every $p \in M$ is an internal Cantor pair `mPair x y` with $x, y \le p$. -/
theorem exists_mPair_eq {𝒮 : Set (Set M)} (hI0 : ModelsISigma 0 M 𝒮) (p : M) :
    ∃ x y : M, x ≤ p ∧ y ≤ p ∧ mPair x y = p := by
  let twoT : ∀ {n}, L2Term n := .add .one .one
  let φ : L2Formula 1 0 :=
    L2Formula.bdExLe (.var (Fin.last 0)) (L2Formula.bdExLe (.var (Fin.last 0).castSucc)
      (.eq (.add (.mul (.add (.var (Fin.last 1).castSucc) (.var (Fin.last 2)))
          (.add (.add (.var (Fin.last 1).castSucc) (.var (Fin.last 2))) .one))
        (.mul twoT (.var (Fin.last 2))))
        (.mul twoT (.var (Fin.last 0).castSucc.castSucc))))
  have hφ : φ.IsSigma 0 := L2Formula.IsSigma0.bdExLe _ (.bdExLe _ (.eq _ _))
  have hev : ∀ z : M, φ.Holds (Fin.snoc Fin.elim0 z) Fin.elim0 ↔
      ∃ x ≤ z, ∃ y ≤ z, (x + y) * (x + y + 1) + 2 * y = 2 * z := fun z ↦ by
    simp only [φ, twoT, L2Formula.holds_bdExLe, L2Formula.holds_eq, L2Term.eval_var,
      L2Term.eval_add, L2Term.eval_mul, L2Term.eval_one, one_add_one_eq_two,
      Fin.snoc_last, Fin.snoc_castSucc]
  have hbase : φ.Holds (Fin.snoc Fin.elim0 (0 : M)) Fin.elim0 :=
    (hev 0).mpr ⟨0, le_rfl, 0, le_rfl, by simp⟩
  have hstep : ∀ z : M, φ.Holds (Fin.snoc Fin.elim0 z) Fin.elim0 →
      φ.Holds (Fin.snoc Fin.elim0 (z + 1)) Fin.elim0 := fun z hz ↦ by
    obtain ⟨x, hxz, y, hyz, heq⟩ := (hev z).mp hz
    rw [hev]
    rcases eq_or_lt_of_le (zero_le : 0 ≤ x) with hx0 | hxpos
    · refine ⟨y + 1, add_le_add_left hyz 1, 0, zero_le, ?_⟩
      rw [← hx0, zero_add] at heq; calc
        (y + 1 + 0) * (y + 1 + 0 + 1) + 2 * 0 = y * (y + 1) + 2 * y + 2 := by ring
        _ = 2 * z + 2 := by rw [heq]
        _ = 2 * (z + 1) := by ring
    · obtain ⟨x', hx'⟩ := exists_add_of_le (show 1 ≤ x by simpa using add_one_le_iff.mpr hxpos)
      refine ⟨x', le_trans (by rw [hx']; exact le_add_self)
          (le_trans hxz (le_of_lt (lt_add_one z))), y + 1, add_le_add_left hyz 1, ?_⟩
      calc (x' + (y + 1)) * (x' + (y + 1) + 1) + 2 * (y + 1)
          = (1 + x' + y) * (1 + x' + y + 1) + 2 * y + 2 := by ring
        _ = (x + y) * (x + y + 1) + 2 * y + 2 := by rw [← hx']
        _ = 2 * z + 2 := by rw [heq]
        _ = 2 * (z + 1) := by ring
  obtain ⟨x, hxp, y, hyp, heq⟩ :=
    (hev p).mp (hI0 φ hφ Fin.elim0 Fin.elim0 (fun j ↦ Fin.elim0 j) hbase hstep p)
  exact ⟨x, y, hxp, hyp, (mPair_eq_iff hI0).mpr heq⟩

/-- First projection of internal Cantor pairing. -/
noncomputable def mUnpair1 (p : M) : M :=
  by classical exact if h : (∃ x y : M, mPair x y = p) then Classical.choose h else 0

theorem mUnpair1_def (p : M) :
    mUnpair1 p = (by classical exact
      if h : (∃ x y : M, mPair x y = p) then Classical.choose h else 0) := rfl

/-- Second projection of internal Cantor pairing. -/
noncomputable def mUnpair2 (p : M) : M :=
  by classical exact
    if h : (∃ x y : M, mPair x y = p) then Classical.choose (Classical.choose_spec h) else 0

theorem mUnpair2_def (p : M) :
    mUnpair2 p = (by classical exact
      if h : (∃ x y : M, mPair x y = p) then Classical.choose (Classical.choose_spec h)
      else 0) := rfl

theorem mUnpair1_mPair {𝒮 : Set (Set M)} (hI0 : ModelsISigma 0 M 𝒮) (x y : M) :
    mUnpair1 (mPair x y) = x := by
  classical
  have hex : ∃ x' y' : M, mPair x' y' = mPair x y := ⟨x, y, rfl⟩
  rw [mUnpair1_def]; split_ifs
  exact (mPair_injective hI0 (Classical.choose_spec (Classical.choose_spec hex))).1

theorem mUnpair2_mPair {𝒮 : Set (Set M)} (hI0 : ModelsISigma 0 M 𝒮) (x y : M) :
    mUnpair2 (mPair x y) = y := by
  classical
  have hex : ∃ x' y' : M, mPair x' y' = mPair x y := ⟨x, y, rfl⟩
  rw [mUnpair2_def]; split_ifs
  exact (mPair_injective hI0 (Classical.choose_spec (Classical.choose_spec hex))).2

theorem mPair_mUnpair {𝒮 : Set (Set M)} (hI0 : ModelsISigma 0 M 𝒮) (p : M) :
    mPair (mUnpair1 p) (mUnpair2 p) = p := by
  obtain ⟨x, y, _, _, rfl⟩ := exists_mPair_eq hI0 p
  rw [mUnpair1_mPair hI0, mUnpair2_mPair hI0]

theorem le_mPair_left {𝒮 : Set (Set M)} (hI0 : ModelsISigma 0 M 𝒮) (x y : M) : x ≤ mPair x y := by
  obtain ⟨x', y', hx', _, hmp⟩ := exists_mPair_eq hI0 (mPair x y)
  obtain ⟨rfl, _⟩ := mPair_injective hI0 hmp; exact hx'

theorem le_mPair_right {𝒮 : Set (Set M)} (hI0 : ModelsISigma 0 M 𝒮) (x y : M) : y ≤ mPair x y := by
  obtain ⟨x', y', _, hy', hmp⟩ := exists_mPair_eq hI0 (mPair x y)
  obtain ⟨_, rfl⟩ := mPair_injective hI0 hmp; exact hy'

/-- Binary bit extraction: the $i$-th binary digit $\lfloor x / 2^i \rfloor \bmod 2$. -/
noncomputable def bitM (x i : M) : M := modM (divM x (exp2 i)) 2

theorem bitM_def (x i : M) : bitM x i = modM (divM x (exp2 i)) 2 := rfl

/-- Every extracted bit is at most $1$ under $\mathsf{I}\Sigma^0_0$. -/
theorem bitM_le_one {𝒮 : Set (Set M)} (hI0 : ModelsISigma 0 M 𝒮) (x i : M) : bitM x i ≤ 1 :=
  lt_add_one_iff.mp (by rw [one_add_one_eq_two]; exact modM_lt hI0 two_pos)

/-- Every extracted bit is $0$ or $1$ under $\mathsf{I}\Sigma^0_0$. -/
theorem bitM_eq_zero_or_one {𝒮 : Set (Set M)} (hI0 : ModelsISigma 0 M 𝒮) (x i : M) :
    bitM x i = 0 ∨ bitM x i = 1 := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ bitM x i) with h0 | hpos
  · exact Or.inl h0.symm
  · exact Or.inr (le_antisymm (bitM_le_one hI0 x i) (by simpa using add_one_le_iff.mpr hpos))

/-- Base-$2^k$ finite sequence entry: $\lfloor \mathrm{code} / 2^{k \cdot i} \rfloor \bmod 2^k$. -/
noncomputable def seqAt (k code i : M) : M := modM (divM code (exp2 (k * i))) (exp2 k)

theorem seqAt_def (k code i : M) : seqAt k code i = modM (divM code (exp2 (k * i))) (exp2 k) := rfl

theorem seqAt_lt {𝒮 : Set (Set M)} (hI0 : ModelsISigma 0 M 𝒮) (k code i : M) :
    seqAt k code i < exp2 k := modM_lt hI0 (exp2_pos k)

theorem seqAt_zero (k i : M) : seqAt k 0 i = 0 := by
  rw [seqAt_def, (divM_eq_and_modM_eq (q := 0) (r := 0) (by simp) (exp2_pos _)).1]
  exact (divM_eq_and_modM_eq (q := 0) (r := 0) (by simp) (exp2_pos _)).2

theorem bitM_eq_seqAt_one (x i : M) : bitM x i = seqAt 1 x i := by
  rw [bitM_def, seqAt_def, one_mul, exp2_one]

theorem bitM_zero (i : M) : bitM 0 i = 0 := by rw [bitM_eq_seqAt_one, seqAt_zero]

/-- Appending an entry $val < 2^k$ at index $n$ to a sequence code $< 2^{k n}$. -/
theorem seqAt_append {𝒮 : Set (Set M)} (hI0 : ModelsISigma 0 M 𝒮) {k n code val : M}
    (hcode : code < exp2 (k * n)) (hval : val < exp2 k) :
    code + exp2 (k * n) * val < exp2 (k * (n + 1)) ∧
    seqAt k (code + exp2 (k * n) * val) n = val ∧
    (∀ i < n, seqAt k (code + exp2 (k * n) * val) i = seqAt k code i) := by
  have hbound : code + exp2 (k * n) * val < exp2 (k * (n + 1)) := by
    calc code + exp2 (k * n) * val
        < exp2 (k * n) + exp2 (k * n) * val := add_lt_add_left hcode _
      _ = exp2 (k * n) * (val + 1) := by ring
      _ ≤ exp2 (k * n) * exp2 k := mul_le_mul_of_nonneg_left (add_one_le_iff.mpr hval) zero_le
      _ = exp2 (k * n + k) := (exp2_add _ _).symm
      _ = exp2 (k * (n + 1)) := by rw [mul_add, mul_one]
  have hnat : seqAt k (code + exp2 (k * n) * val) n = val := by
    rw [seqAt_def, (divM_eq_and_modM_eq (by rw [add_comm]) hcode).1]
    exact (divM_eq_and_modM_eq (q := 0) (r := val) (by simp) hval).2
  have hprev : ∀ i < n, seqAt k (code + exp2 (k * n) * val) i = seqAt k code i := by
    intro i hi
    obtain ⟨d, hd⟩ := exists_add_of_le (add_one_le_iff.mpr hi)
    have hki : k * n = k * i + (k + k * d) := by rw [hd]; ring
    have hdiv_c := mul_divM_add_modM hI0 (a := code) (exp2_pos (k * i))
    have hmod_c := modM_lt hI0 (a := code) (exp2_pos (k * i))
    have hdiv_sum : divM (code + exp2 (k * n) * val) (exp2 (k * i)) =
        divM code (exp2 (k * i)) + exp2 (k + k * d) * val := by
      refine (divM_eq_and_modM_eq (r := modM code (exp2 (k * i))) ?_ hmod_c).1
      rw [mul_add, add_right_comm, hdiv_c, hki, exp2_add, mul_assoc]
    have hdiv_d := mul_divM_add_modM hI0 (a := divM code (exp2 (k * i))) (exp2_pos k)
    have hmod_d := modM_lt hI0 (a := divM code (exp2 (k * i))) (exp2_pos k)
    rw [seqAt_def, seqAt_def, hdiv_sum]
    refine (divM_eq_and_modM_eq
      (q := divM (divM code (exp2 (k * i))) (exp2 k) + exp2 (k * d) * val) ?_ hmod_d).2
    rw [mul_add, add_right_comm, hdiv_d, exp2_add, mul_assoc]
  exact ⟨hbound, hnat, hprev⟩

end ArithOps

@[simp, grind =] theorem divM_nat {a b : ℕ} (hb : 0 < b) : divM a b = a / b :=
  (divM_eq_and_modM_eq (Nat.div_add_mod a b).symm (Nat.mod_lt a hb)).1

@[simp, grind =] theorem modM_nat {a b : ℕ} (hb : 0 < b) : modM a b = a % b :=
  (divM_eq_and_modM_eq (Nat.div_add_mod a b).symm (Nat.mod_lt a hb)).2

/-- $\Sigma^0_0$ formula expressing `mPair tx ty = tp`. -/
def mPairEqFormula {m k : ℕ} (tx ty tp : L2Term m) : L2Formula m k :=
  .eq (.add (.mul (.add tx ty) (.add (.add tx ty) .one)) (.mul (.add .one .one) ty))
    (.mul (.add .one .one) tp)

theorem isSigma0_mPairEqFormula {m k : ℕ} (tx ty tp : L2Term m) :
    (mPairEqFormula (k := k) tx ty tp).IsSigma0 := .eq _ _

theorem holds_mPairEqFormula_iff {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {m k : ℕ} (tx ty tp : L2Term m) (v : Fin m → M)
    (S : Fin k → Set M) :
    (mPairEqFormula tx ty tp).Holds v S ↔ mPair (tx.eval v) (ty.eval v) = tp.eval v := by
  simp only [mPairEqFormula, L2Formula.holds_eq, L2Term.eval_add, L2Term.eval_mul,
    L2Term.eval_one, one_add_one_eq_two, mPair_eq_iff hI0]

/-- $\Sigma^0_0$ graph formula for `seqAt tk tcode ti = tval`. -/
def seqAtEqFormula {m k : ℕ} (tk tcode ti tval : L2Term m) : L2Formula m k :=
  L2Formula.bdExLe tcode
    (L2Formula.bdExLt (.exp2 (.mul tk.lift ti.lift))
      (L2Formula.bdExLe (.var (Fin.last m).castSucc)
        (.and (.lt tval.lift.lift.lift (.exp2 tk.lift.lift.lift))
          (.and
            (.eq tcode.lift.lift.lift
              (.add (.mul (.exp2 (.mul tk.lift.lift.lift ti.lift.lift.lift))
                  (.var (Fin.last m).castSucc.castSucc))
                (.var (Fin.last (m + 1)).castSucc)))
            (.eq (.var (Fin.last m).castSucc.castSucc)
              (.add (.mul (.exp2 tk.lift.lift.lift) (.var (Fin.last (m + 2))))
                tval.lift.lift.lift))))))

theorem isSigma0_seqAtEqFormula {m k : ℕ} (tk tcode ti tval : L2Term m) :
    (seqAtEqFormula (k := k) tk tcode ti tval).IsSigma0 :=
  .bdExLe _ (.bdExLt _ (.bdExLe _ (.and (.lt _ _) (.and (.eq _ _) (.eq _ _)))))

/-- Semantic characterization of `seqAtEqFormula` under $\mathsf{I}\Sigma^0_0$. -/
theorem holds_seqAtEqFormula_iff {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {m k : ℕ} (tk tcode ti tval : L2Term m)
    (v : Fin m → M) (S : Fin k → Set M) :
    (seqAtEqFormula tk tcode ti tval).Holds v S ↔
      seqAt (tk.eval v) (tcode.eval v) (ti.eval v) = tval.eval v := by
  simp only [seqAtEqFormula, L2Formula.holds_bdExLe, L2Formula.holds_bdExLt,
    L2Formula.holds_and, L2Formula.holds_lt, L2Formula.holds_eq,
    L2Term.eval_var, L2Term.eval_exp2, L2Term.eval_mul, L2Term.eval_add,
    L2Term.eval_lift, Fin.snoc_last, Fin.snoc_castSucc]
  set kk := tk.eval v; set cc := tcode.eval v; set ii := ti.eval v; set vv := tval.eval v
  constructor
  · rintro ⟨q, _, r, hr, q', _, hvv, hcc, hq⟩
    rw [seqAt_def, (divM_eq_and_modM_eq hcc hr).1]
    exact (divM_eq_and_modM_eq hq hvv).2
  · intro hseq
    refine ⟨divM cc (exp2 (kk * ii)), divM_le hI0 (exp2_pos _),
      modM cc (exp2 (kk * ii)), modM_lt hI0 (exp2_pos _),
      divM (divM cc (exp2 (kk * ii))) (exp2 kk), divM_le hI0 (exp2_pos _), ?_, ?_, ?_⟩
    · rw [← hseq]; exact seqAt_lt hI0 kk cc ii
    · exact (mul_divM_add_modM hI0 (exp2_pos _)).symm
    · rw [← hseq, seqAt_def]; exact (mul_divM_add_modM hI0 (exp2_pos _)).symm

/-- $\Sigma^0_0$ graph formula for `bitM tx ti = tv`. -/
def bitMEqFormula {m k : ℕ} (tx ti tv : L2Term m) : L2Formula m k :=
  seqAtEqFormula .one tx ti tv

theorem isSigma0_bitMEqFormula {m k : ℕ} (tx ti tv : L2Term m) :
    (bitMEqFormula (k := k) tx ti tv).IsSigma0 :=
  isSigma0_seqAtEqFormula .one tx ti tv

theorem holds_bitMEqFormula_iff {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {m k : ℕ} (tx ti tv : L2Term m) (v : Fin m → M)
    (S : Fin k → Set M) :
    (bitMEqFormula tx ti tv).Holds v S ↔ bitM (tx.eval v) (ti.eval v) = tv.eval v := by
  rw [bitMEqFormula, holds_seqAtEqFormula_iff hI0, L2Term.eval_one, bitM_eq_seqAt_one]

/-- Existence of a base-$2^K$ finite sequence code for any $\Sigma^0_0$-definable relation
totalling a value $< 2^K$ on $[0, n)$ inside any model of $\mathsf{I}\Sigma^0_0$. -/
theorem exists_seq_code_of_isigma0 {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {m k : ℕ}
    (φ : L2Formula (m + 2) k) (hφ : φ.IsSigma0)
    (v : Fin m → M) (S : Fin k → Set M) (hS : ∀ j, S j ∈ 𝒮) (K n : M)
    (hf : ∀ i < n, ∃ val < exp2 K, φ.Holds (Fin.snoc (Fin.snoc v i) val) S) :
    ∃ code < exp2 (K * n), ∀ i < n,
      φ.Holds (Fin.snoc (Fin.snoc v i) (seqAt K code i)) S := by
  let ρ : Fin (m + 2) → Fin (m + 6) :=
    Fin.snoc (Fin.snoc (fun i ↦ i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc)
      (Fin.last (m + 4)).castSucc) (Fin.last (m + 5))
  let ψ : L2Formula (m + 3) k :=
    .imp (.le (.var (Fin.last (m + 2))) (.var (Fin.last (m + 1)).castSucc))
      (L2Formula.bdExLt
        (.exp2 (.mul (.var (Fin.last m).castSucc.castSucc) (.var (Fin.last (m + 2)))))
        (L2Formula.bdAllLt (.var (Fin.last (m + 2)).castSucc)
          (L2Formula.bdExLt (.exp2 (.var (Fin.last m).castSucc.castSucc.castSucc.castSucc))
            (.and (seqAtEqFormula
                (.var (Fin.last m).castSucc.castSucc.castSucc.castSucc.castSucc)
                (.var (Fin.last (m + 3)).castSucc.castSucc)
                (.var (Fin.last (m + 4)).castSucc) (.var (Fin.last (m + 5))))
              (φ.renameVars ρ)))))
  have hψ : ψ.IsSigma 0 :=
    L2Formula.IsSigma0.imp (.le _ _) (.bdExLt _ (.bdAllLt _ (.bdExLt _
      (.and (isSigma0_seqAtEqFormula _ _ _ _) (hφ.renameVars ρ)))))
  let v0 : Fin (m + 2) → M := Fin.snoc (Fin.snoc v K) n
  have hev : ∀ t : M, ψ.Holds (Fin.snoc v0 t) S ↔
      (t ≤ n → ∃ code < exp2 (K * t), ∀ i < t,
        φ.Holds (Fin.snoc (Fin.snoc v i) (seqAt K code i)) S) := by
    intro t
    simp only [ψ, L2Formula.holds_imp, L2Formula.holds_le, L2Formula.holds_bdExLt,
      L2Formula.holds_bdAllLt, L2Formula.holds_and, holds_seqAtEqFormula_iff hI0,
      L2Formula.holds_renameVars, L2Term.eval_var, L2Term.eval_exp2, L2Term.eval_mul, v0,
      Fin.snoc_last, Fin.snoc_castSucc]
    refine imp_congr_right fun _ ↦ exists_congr fun code ↦ and_congr_right fun _ ↦
      forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_
    have hvec : ∀ val : M,
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v K) n) t) code) i) val ∘ ρ) =
          Fin.snoc (Fin.snoc v i) val := fun val ↦ by
      ext j
      cases j using Fin.lastCases with
      | last => simp [ρ]
      | cast j => cases j using Fin.lastCases <;> simp [ρ]
    constructor
    · rintro ⟨val, _, hseq, hhold⟩; rw [hvec val] at hhold; rwa [hseq]
    · intro hhold; refine ⟨seqAt K code i, seqAt_lt hI0 K code i, rfl, ?_⟩
      rwa [hvec (seqAt K code i)]
  have hbase : ψ.Holds (Fin.snoc v0 0) S := (hev 0).mpr fun _ ↦
    ⟨0, by rw [mul_zero, exp2_zero]; exact zero_lt_one, fun i hi ↦ absurd hi (not_lt_of_ge zero_le)⟩
  have hstep : ∀ t : M, ψ.Holds (Fin.snoc v0 t) S → ψ.Holds (Fin.snoc v0 (t + 1)) S := by
    intro t ht; rw [hev]; intro ht1
    have htn : t < n := add_one_le_iff.mp ht1
    obtain ⟨code, hcode, hprev⟩ := (hev t).mp ht (le_of_lt htn)
    obtain ⟨val, hval, hφval⟩ := hf t htn
    obtain ⟨hcode', hnat, hold⟩ := seqAt_append hI0 hcode hval
    refine ⟨code + exp2 (K * t) * val, hcode', fun i hi ↦ ?_⟩
    rcases lt_or_eq_of_le (lt_add_one_iff.mp hi) with hilt | rfl
    · rw [hold i hilt]; exact hprev i hilt
    · rw [hnat]; exact hφval
  exact (hev n).mp (hI0 ψ hψ v0 S hS hbase hstep n) le_rfl

end ExpArith

/-- A total function $f : M \to M$ is coded in $(M, \mathcal{S})$ if its internal Cantor-pair
graph $\{\langle x, f(x) \rangle \mid x \in M\}$ belongs to $\mathcal{S}$. -/
def IsCodedFun (M : Type*) [ExpArith M] (𝒮 : Set (Set M)) (f : M → M) : Prop :=
  {p : M | ∃ x : M, p = ExpArith.mPair x (f x)} ∈ 𝒮

theorem isCodedFun_def (M : Type*) [ExpArith M] (𝒮 : Set (Set M)) (f : M → M) :
    IsCodedFun M 𝒮 f = ({p : M | ∃ x : M, p = ExpArith.mPair x (f x)} ∈ 𝒮) := rfl

@[simp, grind =] theorem isCodedFun_iff {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    {f : M → M} :
    IsCodedFun M 𝒮 f ↔ {p : M | ∃ x : M, p = ExpArith.mPair x (f x)} ∈ 𝒮 := Iff.rfl

private theorem sigma1_and_sigma0 {M : Type*} [ExpArith M] {k : ℕ} (S : Fin k → Set M) :
    ∀ {n : ℕ} {β : L2Formula n k}, L2Formula.IsExClosure (fun {_ _} ψ ↦ ψ.IsSigma0) β →
      ∀ (α : L2Formula n k), α.IsSigma0 →
        ∃ γ : L2Formula n k, γ.IsSigma 1 ∧
          ∀ (w : Fin n → M), γ.Holds w S ↔ α.Holds w S ∧ β.Holds w S
  | _, _, .base hβ0, α, hα => ⟨α.and _, .of_isPi (hα.and hβ0), fun w ↦ by simp⟩
  | _, _, .ex hβ', α, hα => by
    obtain ⟨γ, hγ, hγiff⟩ := sigma1_and_sigma0 S hβ' α.liftVar hα.liftVar
    refine ⟨γ.ex, .ex hγ, fun w ↦ ?_⟩
    simp only [L2Formula.holds_ex, hγiff, L2Formula.holds_liftVar]
    exact ⟨fun ⟨z, ha, hb⟩ ↦ ⟨ha, z, hb⟩, fun ⟨ha, z, hb⟩ ↦ ⟨z, ha, hb⟩⟩

private theorem pi1_imp_sigma0 {M : Type*} [ExpArith M] {k : ℕ} (S : Fin k → Set M) :
    ∀ {n : ℕ} {β : L2Formula n k}, L2Formula.IsAllClosure (fun {_ _} ψ ↦ ψ.IsSigma0) β →
      ∀ (α : L2Formula n k), α.IsSigma0 →
        ∃ γ : L2Formula n k, γ.IsPi 1 ∧
          ∀ (w : Fin n → M), γ.Holds w S ↔ (α.Holds w S → β.Holds w S)
  | _, _, .base hβ0, α, hα => ⟨.imp α _, .of_isSigma (hα.imp hβ0), fun w ↦ by simp⟩
  | _, _, .all hβ', α, hα => by
    obtain ⟨γ, hγ, hγiff⟩ := pi1_imp_sigma0 S hβ' α.liftVar hα.liftVar
    refine ⟨γ.all, .all hγ, fun w ↦ ?_⟩
    simp only [L2Formula.holds_all, hγiff, L2Formula.holds_liftVar]
    exact ⟨fun h ha z ↦ h z ha, fun h z ha ↦ h ha z⟩

/-- Any total function whose graph is $\Delta^0_1$-definable over a model of $\mathsf{RCA}_0^*$
is coded in $\mathcal{S}$. -/
theorem ModelsRCA0Star.isCodedFun_of_delta1 {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hRCA : ModelsRCA0Star M 𝒮) {m k : ℕ} (φ ψ : L2Formula (m + 2) k)
    (hφ : φ.IsSigma 1) (hψ : ψ.IsPi 1)
    (v : Fin m → M) (S : Fin k → Set M) (hS : ∀ j, S j ∈ 𝒮) (f : M → M)
    (hgraph : ∀ x y : M, φ.Holds (Fin.snoc (Fin.snoc v x) y) S ↔ f x = y)
    (hequiv : ∀ x y : M, φ.Holds (Fin.snoc (Fin.snoc v x) y) S ↔
      ψ.Holds (Fin.snoc (Fin.snoc v x) y) S) :
    IsCodedFun M 𝒮 f := by
  let ρ : Fin (m + 2) → Fin (m + 3) :=
    Fin.snoc (Fin.snoc (fun i ↦ i.castSucc.castSucc.castSucc) (Fin.last (m + 1)).castSucc)
      (Fin.last (m + 2))
  let mp : L2Formula (m + 3) k :=
    ExpArith.mPairEqFormula (.var (Fin.last (m + 1)).castSucc) (.var (Fin.last (m + 2)))
      (.var (Fin.last m).castSucc.castSucc)
  obtain ⟨γS, hγS, hγSiff⟩ := sigma1_and_sigma0 S (hφ.renameVars ρ) mp
    (ExpArith.isSigma0_mPairEqFormula _ _ _)
  obtain ⟨γP, hγP, hγPiff⟩ := pi1_imp_sigma0 S (hψ.renameVars ρ) mp
    (ExpArith.isSigma0_mPairEqFormula _ _ _)
  have hvec : ∀ (p x y : M), (Fin.snoc (Fin.snoc (Fin.snoc v p) x) y ∘ ρ) =
      Fin.snoc (Fin.snoc v x) y := fun p x y ↦ by
    ext j
    cases j using Fin.lastCases with
    | last => simp [ρ]
    | cast j => cases j using Fin.lastCases <;> simp [ρ]
  have hS_iff : ∀ p : M, γS.ex.ex.Holds (Fin.snoc v p) S ↔ ∃ x : M, p = ExpArith.mPair x (f x) := by
    intro p
    simp only [L2Formula.holds_ex, hγSiff, mp, ExpArith.holds_mPairEqFormula_iff hRCA.1,
      L2Formula.holds_renameVars, L2Term.eval_var, Fin.snoc_last, Fin.snoc_castSucc]
    constructor
    · rintro ⟨x, y, hmp, hhold⟩
      rw [hvec p x y, hgraph] at hhold; exact ⟨x, by rw [hhold, hmp]⟩
    · rintro ⟨x, rfl⟩; exact ⟨x, f x, rfl, by rw [hvec, hgraph]⟩
  have hP_iff : ∀ p : M, γP.all.all.Holds (Fin.snoc v p) S ↔
      ∃ x : M, p = ExpArith.mPair x (f x) := by
    intro p
    simp only [L2Formula.holds_all, hγPiff, mp, ExpArith.holds_mPairEqFormula_iff hRCA.1,
      L2Formula.holds_renameVars, L2Term.eval_var, Fin.snoc_last, Fin.snoc_castSucc]
    constructor
    · intro hall
      obtain ⟨x, y, _, _, hmp⟩ := ExpArith.exists_mPair_eq hRCA.1 p
      have hhold := hall x y hmp
      rw [hvec p x y, ← hequiv, hgraph] at hhold; exact ⟨x, by rw [hhold, hmp]⟩
    · rintro ⟨x₀, rfl⟩ x y hmp
      obtain ⟨rfl, rfl⟩ := ExpArith.mPair_injective hRCA.1 hmp
      rw [hvec, ← hequiv, hgraph]
  have hmem := hRCA.2 γS.ex.ex γP.all.all hγS.ex.ex hγP.all.all v S hS
    (fun p ↦ (hS_iff p).trans (hP_iff p).symm)
  have hset : {p : M | ∃ x : M, p = ExpArith.mPair x (f x)} =
      {x : M | γS.ex.ex.Holds (Fin.snoc v x) S} := by ext p; exact (hS_iff p).symm
  rwa [isCodedFun_iff, hset]

end InternalCoding

section BitmaskAndPigeonhole
namespace ExpArith

/-- Setting an unset bit $x_0 < a$ in a bitmask $A < 2^a$ yields $A + 2^{x_0} < 2^a$, sets bit
$x_0$ to $1$, and preserves all other bits. -/
theorem bitM_add_exp2 {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {a A x₀ : M}
    (hx₀ : x₀ < a) (hA : A < exp2 a) (hbit : bitM A x₀ = 0) :
    A + exp2 x₀ < exp2 a ∧
    bitM (A + exp2 x₀) x₀ = 1 ∧
    (∀ x : M, x ≠ x₀ → bitM (A + exp2 x₀) x = bitM A x) := by
  set q := divM A (exp2 x₀); set r := modM A (exp2 x₀); set q' := divM q 2
  have hr : r < exp2 x₀ := modM_lt hI0 (exp2_pos x₀)
  have hAr : exp2 x₀ * q + r = A := mul_divM_add_modM hI0 (exp2_pos x₀)
  have hq : 2 * q' = q := by
    have h := mul_divM_add_modM hI0 (a := q) two_pos
    rw [← bitM_def, hbit, add_zero] at h; exact h
  have hA' : exp2 (x₀ + 1) * q' + r = A := by
    rw [exp2_succ_eq_two_mul, mul_comm 2 (exp2 x₀), mul_assoc, hq, hAr]
  have hbound : A + exp2 x₀ < exp2 a := by
    obtain ⟨d, hd⟩ := exists_add_of_le (add_one_le_iff.mpr hx₀)
    have hq'd : q' < exp2 d := by
      by_contra hge
      have hle : exp2 a ≤ A := calc
        exp2 a = exp2 (x₀ + 1) * exp2 d := by rw [hd, exp2_add]
        _ ≤ exp2 (x₀ + 1) * q' := mul_le_mul_of_nonneg_left (not_lt.mp hge) zero_le
        _ ≤ exp2 (x₀ + 1) * q' + r := le_self_add
        _ = A := hA'
      exact not_lt_of_ge hle hA
    calc A + exp2 x₀
        = exp2 (x₀ + 1) * q' + exp2 x₀ + r := by rw [← hA']; ring
      _ < exp2 (x₀ + 1) * q' + exp2 x₀ + exp2 x₀ := add_lt_add_right hr _
      _ = exp2 (x₀ + 1) * (q' + 1) := by rw [add_assoc, ← exp2_succ, mul_add, mul_one]
      _ ≤ exp2 (x₀ + 1) * exp2 d :=
        mul_le_mul_of_nonneg_left (add_one_le_iff.mpr hq'd) zero_le
      _ = exp2 a := by rw [← exp2_add, ← hd]
  have hset : bitM (A + exp2 x₀) x₀ = 1 := by
    have hdiv : divM (A + exp2 x₀) (exp2 x₀) = 2 * q' + 1 :=
      (divM_eq_and_modM_eq (r := r) (by rw [← hAr, ← hq]; ring) hr).1
    rw [bitM_def, hdiv]
    have h12 : (1 : M) < 2 := by rw [← one_add_one_eq_two]; exact lt_add_one 1
    exact (divM_eq_and_modM_eq (q := q') (r := 1) rfl h12).2
  have hother : ∀ x : M, x ≠ x₀ → bitM (A + exp2 x₀) x = bitM A x := by
    intro x hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨d, hd⟩ := exists_add_of_le (add_one_le_iff.mpr hlt)
      have hdivA := mul_divM_add_modM hI0 (a := A) (exp2_pos x)
      have hmodA := modM_lt hI0 (a := A) (exp2_pos x)
      have hexp : exp2 x₀ = exp2 x * (2 * exp2 d) := by
        rw [hd, exp2_add, exp2_succ_eq_two_mul]; ring
      have hdiv_sum : divM (A + exp2 x₀) (exp2 x) = divM A (exp2 x) + 2 * exp2 d := by
        refine (divM_eq_and_modM_eq (r := modM A (exp2 x)) ?_ hmodA).1
        rw [mul_add, add_right_comm, hdivA, hexp]
      have hdiv2 := mul_divM_add_modM hI0 (a := divM A (exp2 x)) two_pos
      have hmod2 := modM_lt hI0 (a := divM A (exp2 x)) two_pos
      rw [bitM_def, bitM_def, hdiv_sum]
      refine (divM_eq_and_modM_eq
        (q := divM (divM A (exp2 x)) 2 + exp2 d) (r := modM (divM A (exp2 x)) 2) ?_ hmod2).2
      rw [mul_add, add_right_comm, hdiv2]
    · obtain ⟨d, hd⟩ := exists_add_of_le (add_one_le_iff.mpr hgt)
      set Q := divM q' (exp2 d); set R := modM q' (exp2 d)
      have hR : R < exp2 d := modM_lt hI0 (exp2_pos d)
      have hq'QR : exp2 d * Q + R = q' := mul_divM_add_modM hI0 (exp2_pos d)
      have hexp : exp2 x = exp2 (x₀ + 1) * exp2 d := by rw [hd, exp2_add]
      have hrem1 : exp2 (x₀ + 1) * R + exp2 x₀ + r < exp2 x := calc
        exp2 (x₀ + 1) * R + exp2 x₀ + r
            < exp2 (x₀ + 1) * R + exp2 x₀ + exp2 x₀ := add_lt_add_right hr _
        _ = exp2 (x₀ + 1) * (R + 1) := by rw [add_assoc, ← exp2_succ, mul_add, mul_one]
        _ ≤ exp2 (x₀ + 1) * exp2 d :=
          mul_le_mul_of_nonneg_left (add_one_le_iff.mpr hR) zero_le
        _ = exp2 x := hexp.symm
      have hrem0 : exp2 (x₀ + 1) * R + r < exp2 x :=
        lt_of_le_of_lt (by rw [add_right_comm]; exact le_self_add) hrem1
      have hdiv0 : divM A (exp2 x) = Q :=
        (divM_eq_and_modM_eq (r := exp2 (x₀ + 1) * R + r) (by rw [hexp, ← hA', ← hq'QR]; ring)
          hrem0).1
      have hdiv1 : divM (A + exp2 x₀) (exp2 x) = Q :=
        (divM_eq_and_modM_eq (r := exp2 (x₀ + 1) * R + exp2 x₀ + r)
          (by rw [hexp, ← hA', ← hq'QR]; ring) hrem1).1
      rw [bitM_def, bitM_def, hdiv0, hdiv1]
  exact ⟨hbound, hset, hother⟩

/-- Sequence-code witness for the partial popcounts of bits $< a$ in a bitmask $A$. -/
def IsCardMaskTrace {M : Type*} [ExpArith M] (a A c : M) : Prop :=
  c < exp2 ((a + 1) * (a + 1)) ∧
  seqAt (a + 1) c 0 = 0 ∧
  ∀ i < a, seqAt (a + 1) c (i + 1) = seqAt (a + 1) c i + bitM A i

theorem isCardMaskTrace_def {M : Type*} [ExpArith M] (a A c : M) :
    IsCardMaskTrace a A c = (c < exp2 ((a + 1) * (a + 1)) ∧ seqAt (a + 1) c 0 = 0 ∧
      ∀ i < a, seqAt (a + 1) c (i + 1) = seqAt (a + 1) c i + bitM A i) := rfl

/-- Bitmask cardinality (number of set bits $< a$ in $A$), defined via popcount sequence codes. -/
noncomputable def cardMask {M : Type*} [ExpArith M] (a A : M) : M :=
  by classical exact
    if h : ∃ c : M, IsCardMaskTrace a A c then seqAt (a + 1) (Classical.choose h) a else 0

theorem cardMask_def {M : Type*} [ExpArith M] (a A : M) :
    cardMask a A = (by classical exact
      if h : ∃ c : M, IsCardMaskTrace a A c then seqAt (a + 1) (Classical.choose h) a else 0) := rfl

/-- Auxiliary $\Sigma^0_0$ formula expressing the step recurrence of a `cardMask` trace. -/
def cardMaskStepFormula {m k : ℕ} (tK tA tc tb : L2Term m) : L2Formula m k :=
  L2Formula.bdAllLt tb
    (L2Formula.bdExLt (.exp2 tK.lift)
      (L2Formula.bdExLe .one
        (.and (seqAtEqFormula tK.lift.lift.lift tc.lift.lift.lift
            (.var (Fin.last m).castSucc.castSucc) (.var (Fin.last (m + 1)).castSucc))
          (.and (bitMEqFormula tA.lift.lift.lift
              (.var (Fin.last m).castSucc.castSucc) (.var (Fin.last (m + 2))))
            (seqAtEqFormula tK.lift.lift.lift tc.lift.lift.lift
              (.add (.var (Fin.last m).castSucc.castSucc) .one)
              (.add (.var (Fin.last (m + 1)).castSucc) (.var (Fin.last (m + 2)))))))))

private theorem isSigma0_cardMaskStepFormula {m k : ℕ} (tK tA tc tb : L2Term m) :
    (cardMaskStepFormula (k := k) tK tA tc tb).IsSigma0 :=
  .bdAllLt _ (.bdExLt _ (.bdExLe _ (.and (isSigma0_seqAtEqFormula _ _ _ _)
    (.and (isSigma0_bitMEqFormula _ _ _) (isSigma0_seqAtEqFormula _ _ _ _)))))

private theorem holds_cardMaskStepFormula_iff {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {m k : ℕ} (tK tA tc tb : L2Term m) (v : Fin m → M)
    (S : Fin k → Set M) :
    (cardMaskStepFormula tK tA tc tb).Holds v S ↔
      ∀ i < tb.eval v,
        seqAt (tK.eval v) (tc.eval v) (i + 1) =
          seqAt (tK.eval v) (tc.eval v) i + bitM (tA.eval v) i := by
  simp only [cardMaskStepFormula, L2Formula.holds_bdAllLt, L2Formula.holds_bdExLt,
    L2Formula.holds_bdExLe, L2Formula.holds_and, holds_seqAtEqFormula_iff hI0,
    holds_bitMEqFormula_iff hI0, L2Term.eval_var, L2Term.eval_exp2, L2Term.eval_add,
    L2Term.eval_one, L2Term.eval_lift, Fin.snoc_last, Fin.snoc_castSucc]
  refine forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨u, _, b, _, hu, hb, hnext⟩; rw [hnext, hu, hb]
  · intro hnext
    exact ⟨seqAt (tK.eval v) (tc.eval v) i, seqAt_lt hI0 _ _ _, bitM (tA.eval v) i,
      bitM_le_one hI0 _ _, rfl, rfl, hnext⟩

private theorem cardMaskTrace_agree {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {a A c₁ c₂ : M}
    (h₁ : IsCardMaskTrace a A c₁) (h₂ : IsCardMaskTrace a A c₂) :
    ∀ t ≤ a, seqAt (a + 1) c₁ t = seqAt (a + 1) c₂ t := by
  let a1 : L2Term 4 := .add (.var (Fin.last 0).castSucc.castSucc.castSucc) .one
  let φ : L2Formula 4 0 :=
    .imp (.le (.var (Fin.last 3)) (.var (Fin.last 0).castSucc.castSucc.castSucc))
      (L2Formula.bdExLt (.exp2 a1)
        (.and (seqAtEqFormula a1.lift (.var (Fin.last 1).castSucc.castSucc.castSucc)
            (.var (Fin.last 3).castSucc) (.var (Fin.last 4)))
          (seqAtEqFormula a1.lift (.var (Fin.last 2).castSucc.castSucc)
            (.var (Fin.last 3).castSucc) (.var (Fin.last 4)))))
  have hφ : φ.IsSigma 0 :=
    L2Formula.IsSigma0.imp (.le _ _) (.bdExLt _
      (.and (isSigma0_seqAtEqFormula _ _ _ _) (isSigma0_seqAtEqFormula _ _ _ _)))
  let v0 : Fin 3 → M := Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) c₁) c₂
  have hev : ∀ t : M, φ.Holds (Fin.snoc v0 t) Fin.elim0 ↔
      (t ≤ a → seqAt (a + 1) c₁ t = seqAt (a + 1) c₂ t) := fun t ↦ by
    simp only [φ, a1, L2Formula.holds_imp, L2Formula.holds_le, L2Formula.holds_bdExLt,
      L2Formula.holds_and, holds_seqAtEqFormula_iff hI0, L2Term.eval_var, L2Term.eval_exp2,
      L2Term.eval_add, L2Term.eval_one, L2Term.eval_lift, v0, Fin.snoc_last, Fin.snoc_castSucc]
    refine imp_congr_right fun _ ↦ ⟨fun ⟨_, _, h1, h2⟩ ↦ h1.trans h2.symm,
      fun h ↦ ⟨seqAt (a + 1) c₁ t, seqAt_lt hI0 _ _ _, rfl, h.symm⟩⟩
  have hbase : φ.Holds (Fin.snoc v0 0) Fin.elim0 := (hev 0).mpr fun _ ↦ by rw [h₁.2.1, h₂.2.1]
  have hstep : ∀ t : M, φ.Holds (Fin.snoc v0 t) Fin.elim0 →
      φ.Holds (Fin.snoc v0 (t + 1)) Fin.elim0 := fun t ht ↦ (hev (t + 1)).mpr fun ht1 ↦ by
    have hta : t < a := add_one_le_iff.mp ht1
    rw [h₁.2.2 t hta, h₂.2.2 t hta, (hev t).mp ht (le_of_lt hta)]
  exact fun t ht ↦ (hev t).mp (hI0 φ hφ v0 Fin.elim0 (fun j ↦ Fin.elim0 j) hbase hstep t) ht

/-- Every `(a, A)` admits a popcount trace code with final value $\le a$ under
$\mathsf{I}\Sigma^0_0$. -/
theorem exists_cardMaskTrace {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) (a A : M) :
    ∃ c : M, IsCardMaskTrace a A c ∧ seqAt (a + 1) c a ≤ a := by
  let a1 : L2Term 3 := .add (.var (Fin.last 0).castSucc.castSucc) .one
  let tK : L2Term 4 := a1.lift
  let φ : L2Formula 3 0 :=
    .imp (.le (.var (Fin.last 2)) (.var (Fin.last 0).castSucc.castSucc))
      (L2Formula.bdExLt (.exp2 (.mul a1 (.add (.var (Fin.last 2)) .one)))
        (.and (seqAtEqFormula tK (.var (Fin.last 3)) .zero .zero)
          (.and (L2Formula.bdExLe (.var (Fin.last 2).castSucc)
              (seqAtEqFormula tK.lift (.var (Fin.last 3).castSucc)
                (.var (Fin.last 2).castSucc.castSucc) (.var (Fin.last 4))))
            (cardMaskStepFormula tK (.var (Fin.last 1).castSucc.castSucc)
              (.var (Fin.last 3)) (.var (Fin.last 2).castSucc)))))
  have hφ : φ.IsSigma 0 :=
    L2Formula.IsSigma0.imp (.le _ _) (.bdExLt _ (.and (isSigma0_seqAtEqFormula _ _ _ _)
      (.and (.bdExLe _ (isSigma0_seqAtEqFormula _ _ _ _))
        (isSigma0_cardMaskStepFormula _ _ _ _))))
  let v0 : Fin 2 → M := Fin.snoc (Fin.snoc Fin.elim0 a) A
  have hev : ∀ t : M, φ.Holds (Fin.snoc v0 t) Fin.elim0 ↔
      (t ≤ a → ∃ c < exp2 ((a + 1) * (t + 1)),
        seqAt (a + 1) c 0 = 0 ∧ seqAt (a + 1) c t ≤ t ∧
        ∀ i < t, seqAt (a + 1) c (i + 1) = seqAt (a + 1) c i + bitM A i) := fun t ↦ by
    simp only [φ, tK, a1, L2Formula.holds_imp, L2Formula.holds_le, L2Formula.holds_bdExLt,
      L2Formula.holds_bdExLe, L2Formula.holds_and, holds_seqAtEqFormula_iff hI0,
      holds_cardMaskStepFormula_iff hI0, L2Term.eval_var, L2Term.eval_exp2, L2Term.eval_mul,
      L2Term.eval_add, L2Term.eval_one, L2Term.eval_zero, L2Term.eval_lift, v0,
      Fin.snoc_last, Fin.snoc_castSucc]
    refine imp_congr_right fun _ ↦ exists_congr fun c ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ and_congr_left fun _ ↦
        ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ hu, fun h ↦ ⟨seqAt (a + 1) c t, h, rfl⟩⟩
  have hbase : φ.Holds (Fin.snoc v0 0) Fin.elim0 := (hev 0).mpr fun _ ↦
    ⟨0, exp2_pos _, seqAt_zero _ _, by rw [seqAt_zero], fun i hi ↦ absurd hi (not_lt_of_ge zero_le)⟩
  have hstep : ∀ t : M, φ.Holds (Fin.snoc v0 t) Fin.elim0 →
      φ.Holds (Fin.snoc v0 (t + 1)) Fin.elim0 := fun t ht ↦ (hev (t + 1)).mpr fun ht1 ↦ by
    have hta : t < a := add_one_le_iff.mp ht1
    obtain ⟨c, hc, h0, hle, hprev⟩ := (hev t).mp ht (le_of_lt hta)
    set val := seqAt (a + 1) c t + bitM A t
    have hval_le : val ≤ t + 1 := add_le_add hle (bitM_le_one hI0 A t)
    have hval_lt : val < exp2 (a + 1) :=
      lt_of_le_of_lt (le_trans hval_le (le_trans ht1 (le_of_lt (lt_add_one a)))) (lt_exp2 (a + 1))
    obtain ⟨hc', hnat, hold⟩ := seqAt_append hI0 hc hval_lt
    refine ⟨c + exp2 ((a + 1) * (t + 1)) * val, hc', ?_, by rw [hnat]; exact hval_le, fun i hi ↦ ?_⟩
    · rw [hold 0 (lt_of_le_of_lt zero_le (lt_add_one t))]; exact h0
    · rcases lt_or_eq_of_le (lt_add_one_iff.mp hi) with hilt | rfl
      · rw [hold (i + 1) (add_lt_add_left hilt 1), hold i (lt_trans hilt (lt_add_one t))]
        exact hprev i hilt
      · rw [hnat, hold i (lt_add_one i)]
  obtain ⟨c, hc, h0, hle, hstep'⟩ :=
    (hev a).mp (hI0 φ hφ v0 Fin.elim0 (fun j ↦ Fin.elim0 j) hbase hstep a) le_rfl
  exact ⟨c, ⟨hc, h0, hstep'⟩, hle⟩

/-- Characterization of `cardMask a A` via any popcount trace code. -/
theorem cardMask_eq_of_trace {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {a A c : M} (hc : IsCardMaskTrace a A c) :
    cardMask a A = seqAt (a + 1) c a := by
  classical
  have hex : ∃ c' : M, IsCardMaskTrace a A c' := ⟨c, hc⟩
  rw [cardMask_def]; split_ifs
  exact cardMaskTrace_agree hI0 (Classical.choose_spec hex) hc a le_rfl

/-- $\Sigma^0_0$ graph formula for `cardMask ta tA = tn`. -/
def cardMaskEqFormula {m k : ℕ} (ta tA tn : L2Term m) : L2Formula m k :=
  let ta1 : L2Term m := .add ta .one
  L2Formula.bdExLt (.exp2 (.mul ta1 ta1))
    (.and (seqAtEqFormula ta1.lift (.var (Fin.last m)) .zero .zero)
      (.and (seqAtEqFormula ta1.lift (.var (Fin.last m)) ta.lift tn.lift)
        (cardMaskStepFormula ta1.lift tA.lift (.var (Fin.last m)) ta.lift)))

theorem isSigma0_cardMaskEqFormula {m k : ℕ} (ta tA tn : L2Term m) :
    (cardMaskEqFormula (k := k) ta tA tn).IsSigma0 :=
  .bdExLt _ (.and (isSigma0_seqAtEqFormula _ _ _ _) (.and (isSigma0_seqAtEqFormula _ _ _ _)
    (isSigma0_cardMaskStepFormula _ _ _ _)))

/-- Semantic characterization of `cardMaskEqFormula` under $\mathsf{I}\Sigma^0_0$. -/
theorem holds_cardMaskEqFormula_iff {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {m k : ℕ} (ta tA tn : L2Term m) (v : Fin m → M)
    (S : Fin k → Set M) :
    (cardMaskEqFormula ta tA tn).Holds v S ↔ cardMask (ta.eval v) (tA.eval v) = tn.eval v := by
  simp only [cardMaskEqFormula, L2Formula.holds_bdExLt, L2Formula.holds_and,
    holds_seqAtEqFormula_iff hI0, holds_cardMaskStepFormula_iff hI0, L2Term.eval_var,
    L2Term.eval_exp2, L2Term.eval_mul, L2Term.eval_add, L2Term.eval_one, L2Term.eval_zero,
    L2Term.eval_lift, Fin.snoc_last]
  set aa := ta.eval v; set AA := tA.eval v; set nn := tn.eval v
  constructor
  · rintro ⟨c, hc, h0, hn, hstep⟩
    rw [cardMask_eq_of_trace hI0 ⟨hc, h0, hstep⟩, hn]
  · intro hcm
    obtain ⟨c, htr, _⟩ := exists_cardMaskTrace hI0 aa AA
    exact ⟨c, htr.1, htr.2.1, by rw [← cardMask_eq_of_trace hI0 htr, hcm], htr.2.2⟩

/-- The empty bitmask $0$ has cardinality $0$. -/
theorem cardMask_zero {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) (a : M) : cardMask a 0 = 0 := by
  have htr : IsCardMaskTrace a 0 0 :=
    ⟨exp2_pos _, seqAt_zero _ _, fun i _ ↦ by rw [seqAt_zero, seqAt_zero, bitM_zero, add_zero]⟩
  rw [cardMask_eq_of_trace hI0 htr, seqAt_zero]

/-- The cardinality of any bitmask on $[0, a)$ is at most $a$. -/
theorem cardMask_le {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) (a A : M) : cardMask a A ≤ a := by
  obtain ⟨c, htr, hle⟩ := exists_cardMaskTrace hI0 a A
  rwa [cardMask_eq_of_trace hI0 htr]

/-- Setting an unset bit $x_0 < a$ in $A < 2^a$ increases `cardMask a` by $1$. -/
theorem cardMask_add_exp2 {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {a A x₀ : M}
    (hx₀ : x₀ < a) (hA : A < exp2 a) (hbit : bitM A x₀ = 0) :
    cardMask a (A + exp2 x₀) = cardMask a A + 1 := by
  obtain ⟨_, hset, hother⟩ := bitM_add_exp2 hI0 hx₀ hA hbit
  obtain ⟨c, hc, _⟩ := exists_cardMaskTrace hI0 a A
  obtain ⟨c', hc', _⟩ := exists_cardMaskTrace hI0 a (A + exp2 x₀)
  let a1 : L2Term 5 := .add (.var (Fin.last 0).castSucc.castSucc.castSucc.castSucc) .one
  let φ : L2Formula 5 0 :=
    .imp (.le (.var (Fin.last 4)) (.var (Fin.last 0).castSucc.castSucc.castSucc.castSucc))
      (L2Formula.bdExLt (.exp2 a1)
        (.and (seqAtEqFormula a1.lift (.var (Fin.last 2).castSucc.castSucc.castSucc)
            (.var (Fin.last 4).castSucc) (.var (Fin.last 5)))
          (.and
            (.imp (.le (.var (Fin.last 4).castSucc)
                (.var (Fin.last 1).castSucc.castSucc.castSucc.castSucc))
              (seqAtEqFormula a1.lift (.var (Fin.last 3).castSucc.castSucc)
                (.var (Fin.last 4).castSucc) (.var (Fin.last 5))))
            (.imp (L2Formula.lt (.var (Fin.last 1).castSucc.castSucc.castSucc.castSucc)
                (.var (Fin.last 4).castSucc))
              (seqAtEqFormula a1.lift (.var (Fin.last 3).castSucc.castSucc)
                (.var (Fin.last 4).castSucc) (.add (.var (Fin.last 5)) .one))))))
  have hφ : φ.IsSigma 0 :=
    L2Formula.IsSigma0.imp (.le _ _) (.bdExLt _ (.and (isSigma0_seqAtEqFormula _ _ _ _)
      (.and (.imp (.le _ _) (isSigma0_seqAtEqFormula _ _ _ _))
        (.imp (.lt _ _) (isSigma0_seqAtEqFormula _ _ _ _)))))
  let v0 : Fin 4 → M := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) x₀) c) c'
  have hev : ∀ t : M, φ.Holds (Fin.snoc v0 t) Fin.elim0 ↔
      (t ≤ a → (t ≤ x₀ → seqAt (a + 1) c' t = seqAt (a + 1) c t) ∧
        (x₀ < t → seqAt (a + 1) c' t = seqAt (a + 1) c t + 1)) := fun t ↦ by
    simp only [φ, a1, L2Formula.holds_imp, L2Formula.holds_le, L2Formula.holds_lt,
      L2Formula.holds_bdExLt, L2Formula.holds_and, holds_seqAtEqFormula_iff hI0, L2Term.eval_var,
      L2Term.eval_exp2, L2Term.eval_add, L2Term.eval_one, L2Term.eval_lift, v0,
      Fin.snoc_last, Fin.snoc_castSucc]
    refine imp_congr_right fun _ ↦
      ⟨fun ⟨u, _, hu, h1, h2⟩ ↦ ⟨fun h ↦ by rw [h1 h, hu], fun h ↦ by rw [h2 h, hu]⟩,
       fun ⟨h1, h2⟩ ↦ ⟨seqAt (a + 1) c t, seqAt_lt hI0 _ _ _, rfl, h1, h2⟩⟩
  have hbase : φ.Holds (Fin.snoc v0 0) Fin.elim0 := (hev 0).mpr fun _ ↦
    ⟨fun _ ↦ by rw [hc.2.1, hc'.2.1], fun h ↦ absurd h (not_lt_of_ge zero_le)⟩
  have hstep : ∀ t : M, φ.Holds (Fin.snoc v0 t) Fin.elim0 →
      φ.Holds (Fin.snoc v0 (t + 1)) Fin.elim0 := fun t ht ↦ (hev (t + 1)).mpr fun ht1 ↦ by
    have hta : t < a := add_one_le_iff.mp ht1
    obtain ⟨hle_ih, hgt_ih⟩ := (hev t).mp ht (le_of_lt hta)
    rw [hc'.2.2 t hta, hc.2.2 t hta]
    constructor
    · intro ht1x
      have htx : t < x₀ := add_one_le_iff.mp ht1x
      rw [hle_ih (le_of_lt htx), hother t (ne_of_lt htx)]
    · intro hxlt
      rcases lt_or_eq_of_le (lt_add_one_iff.mp hxlt) with hlt | rfl
      · rw [hgt_ih hlt, hother t (ne_of_gt hlt)]; ring
      · rw [hle_ih le_rfl, hset, hbit, add_zero]
  rw [cardMask_eq_of_trace hI0 hc', cardMask_eq_of_trace hI0 hc]
  exact ((hev a).mp (hI0 φ hφ v0 Fin.elim0 (fun j ↦ Fin.elim0 j) hbase hstep a) le_rfl).2 hx₀

/-- Finite pigeonhole principle in $\mathsf{I}\Sigma^0_0$: any $\Sigma^0_0$-definable relation
totalling values in $[0, b)$ on $[0, b + 1)$ attains some value at two distinct indices
$i < j < b + 1$. -/
theorem pigeonhole_sigma0_of_isigma0 {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {m k : ℕ}
    (φ : L2Formula (m + 2) k) (hφ : φ.IsSigma0)
    (v : Fin m → M) (S : Fin k → Set M) (hS : ∀ j, S j ∈ 𝒮) (b : M)
    (hf : ∀ i < b + 1, ∃ y < b, φ.Holds (Fin.snoc (Fin.snoc v i) y) S) :
    ∃ i j y : M, i < j ∧ j < b + 1 ∧ y < b ∧
      φ.Holds (Fin.snoc (Fin.snoc v i) y) S ∧ φ.Holds (Fin.snoc (Fin.snoc v j) y) S := by
  by_contra hno
  have hinj : ∀ i < b + 1, ∀ j < b + 1, ∀ y < b,
      φ.Holds (Fin.snoc (Fin.snoc v i) y) S → φ.Holds (Fin.snoc (Fin.snoc v j) y) S → i = j := by
    intro i hi j hj y hy hfi hfj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd ⟨i, j, y, hlt, hj, hy, hfi, hfj⟩ hno
    · rfl
    · exact absurd ⟨j, i, y, hgt, hi, hy, hfj, hfi⟩ hno
  let ρ : Fin (m + 2) → Fin (m + 5) :=
    Fin.snoc (Fin.snoc (fun i ↦ i.castSucc.castSucc.castSucc.castSucc.castSucc)
      (Fin.last (m + 4))) (Fin.last (m + 3)).castSucc
  let ψ : L2Formula (m + 2) k :=
    .imp (.le (.var (Fin.last (m + 1))) (.add (.var (Fin.last m).castSucc) .one))
      (L2Formula.bdExLt (.exp2 (.var (Fin.last m).castSucc))
        (.and (cardMaskEqFormula (.var (Fin.last m).castSucc.castSucc)
            (.var (Fin.last (m + 2))) (.var (Fin.last (m + 1)).castSucc))
          (L2Formula.bdAllLt (.var (Fin.last m).castSucc.castSucc)
            (.imp (bitMEqFormula (.var (Fin.last (m + 2)).castSucc)
                (.var (Fin.last (m + 3))) .one)
              (L2Formula.bdExLt (.var (Fin.last (m + 1)).castSucc.castSucc)
                (φ.renameVars ρ))))))
  have hψ : ψ.IsSigma 0 :=
    L2Formula.IsSigma0.imp (.le _ _) (.bdExLt _ (.and (isSigma0_cardMaskEqFormula _ _ _)
      (.bdAllLt _ (.imp (isSigma0_bitMEqFormula _ _ _) (.bdExLt _ (hφ.renameVars ρ))))))
  let v0 : Fin (m + 1) → M := Fin.snoc v b
  have hev : ∀ t : M, ψ.Holds (Fin.snoc v0 t) S ↔
      (t ≤ b + 1 → ∃ A < exp2 b, cardMask b A = t ∧
        ∀ y < b, bitM A y = 1 → ∃ i < t, φ.Holds (Fin.snoc (Fin.snoc v i) y) S) := fun t ↦ by
    simp only [ψ, L2Formula.holds_imp, L2Formula.holds_le, L2Formula.holds_bdExLt,
      L2Formula.holds_bdAllLt, L2Formula.holds_and, holds_cardMaskEqFormula_iff hI0,
      holds_bitMEqFormula_iff hI0, L2Formula.holds_renameVars, L2Term.eval_var, L2Term.eval_exp2,
      L2Term.eval_add, L2Term.eval_one, v0, Fin.snoc_last, Fin.snoc_castSucc]
    refine imp_congr_right fun _ ↦ exists_congr fun A ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ forall_congr' fun y ↦ imp_congr_right fun _ ↦
        imp_congr_right fun _ ↦ exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
    have hvec : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v b) t) A) y) i ∘ ρ) =
        Fin.snoc (Fin.snoc v i) y := by
      ext j
      cases j using Fin.lastCases with
      | last => simp [ρ]
      | cast j => cases j using Fin.lastCases <;> simp [ρ]
    rw [hvec]
  have hbase : ψ.Holds (Fin.snoc v0 0) S := (hev 0).mpr fun _ ↦
    ⟨0, exp2_pos b, cardMask_zero hI0 b, fun y _ h1 ↦ by
      rw [bitM_zero] at h1; exact absurd h1 zero_ne_one⟩
  have hstep : ∀ t : M, ψ.Holds (Fin.snoc v0 t) S → ψ.Holds (Fin.snoc v0 (t + 1)) S :=
    fun t ht ↦ (hev (t + 1)).mpr fun ht1 ↦ by
      have htb : t < b + 1 := add_one_le_iff.mp ht1
      obtain ⟨A, hA, hcard, hmem⟩ := (hev t).mp ht (le_of_lt htb)
      obtain ⟨y₀, hy₀, hφy₀⟩ := hf t htb
      have hbit0 : bitM A y₀ = 0 := by
        rcases bitM_eq_zero_or_one hI0 A y₀ with h0 | h1
        · exact h0
        · obtain ⟨i, hit, hφi⟩ := hmem y₀ hy₀ h1
          exact absurd (hinj i (lt_trans hit htb) t htb y₀ hy₀ hφi hφy₀) (ne_of_lt hit)
      obtain ⟨hA', _, hother⟩ := bitM_add_exp2 hI0 hy₀ hA hbit0
      refine ⟨A + exp2 y₀, hA', by rw [cardMask_add_exp2 hI0 hy₀ hA hbit0, hcard], fun y hy h1 ↦ ?_⟩
      by_cases hyy₀ : y = y₀
      · subst hyy₀; exact ⟨t, lt_add_one t, hφy₀⟩
      · rw [hother y hyy₀] at h1
        obtain ⟨i, hit, hφi⟩ := hmem y hy h1
        exact ⟨i, lt_trans hit (lt_add_one t), hφi⟩
  obtain ⟨A, _, hcard, _⟩ := (hev (b + 1)).mp (hI0 ψ hψ v0 S hS hbase hstep (b + 1)) le_rfl
  exact not_lt_of_ge (hcard ▸ cardMask_le hI0 b A) (lt_add_one b)

/-- Finite pigeonhole principle for coded sequences in $\mathsf{I}\Sigma^0_0$: if a sequence code
$c$ has `seqAt K c i < b` for all $i < b + 1$, then two distinct indices $i < j < b + 1$ share the
same entry. -/
theorem pigeonhole_seqAt_of_isigma0 {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}
    (hI0 : ModelsISigma 0 M 𝒮) {K c b : M}
    (hb : ∀ i < b + 1, seqAt K c i < b) :
    ∃ i j : M, i < j ∧ j < b + 1 ∧ seqAt K c i = seqAt K c j := by
  let φ : L2Formula 4 0 :=
    seqAtEqFormula (.var (Fin.last 0).castSucc.castSucc.castSucc)
      (.var (Fin.last 1).castSucc.castSucc) (.var (Fin.last 2).castSucc) (.var (Fin.last 3))
  let v : Fin 2 → M := Fin.snoc (Fin.snoc Fin.elim0 K) c
  have hev : ∀ i y : M, φ.Holds (Fin.snoc (Fin.snoc v i) y) Fin.elim0 ↔ seqAt K c i = y :=
    fun i y ↦ by
      simp only [φ, holds_seqAtEqFormula_iff hI0, L2Term.eval_var, v, Fin.snoc_last,
        Fin.snoc_castSucc]
  obtain ⟨i, j, y, hij, hjb, _, hi, hj⟩ :=
    pigeonhole_sigma0_of_isigma0 hI0 φ (isSigma0_seqAtEqFormula _ _ _ _) v Fin.elim0
      (fun j ↦ Fin.elim0 j) b (fun i hi ↦ ⟨seqAt K c i, hb i hi, (hev i _).mpr rfl⟩)
  exact ⟨i, j, hij, hjb, ((hev i y).mp hi).trans ((hev j y).mp hj).symm⟩

end ExpArith
end BitmaskAndPigeonhole
