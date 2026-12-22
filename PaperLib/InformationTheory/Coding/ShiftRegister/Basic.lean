module

public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Tactic.Positivity

/-!
# Feedback with Carry Shift Registers, Rational Complexity, and $2$-Adic Complexity

This module develops dyadic integer evaluation of finite binary words `Fin N → Fin 2`, linear
feedback shift register (LFSR) and feedback with carry shift register (FCSR) recurrences,
$2$-adic rational representations, rational complexity $\Lambda_{\mathcal{S}^N}(N)$, and $2$-adic
complexity $\lambda_{\mathcal{S}^N}(N) = \log_2 \Lambda_{\mathcal{S}^N}(N)$, together with the
Tian--Qi symmetric-residue and trailing-zero bounds and the Goresky--Klapper one-step rational
complexity growth bound.

## Main definitions

* `PaperLib.InformationTheory.prefixSeq`, `PaperLib.InformationTheory.dyadicEval`,
  `PaperLib.InformationTheory.dyadicEvalEquiv`: finite prefixes of infinite binary sequences, dyadic
  evaluation $\sum_{i=0}^{N-1} s_i 2^i$, and the bijection `(Fin N → Fin 2) ≃ Fin (2 ^ N)`.
* `PaperLib.InformationTheory.IsRationalRep`, `PaperLib.InformationTheory.rationalRepCost`,
  `PaperLib.InformationTheory.rationalComplexity`, `PaperLib.InformationTheory.IsMinRationalRep`,
  `PaperLib.InformationTheory.twoAdicComplexity`: rational representations, minimal representations,
  rational complexity $\Lambda$, and $2$-adic complexity $\lambda$.
* `PaperLib.InformationTheory.IsLFSRGenerated`, `PaperLib.InformationTheory.linearComplexity`: LFSR
  recurrences over `Fin 2` and linear complexity $L_{\mathcal{S}^N}(N)$.
* `PaperLib.InformationTheory.IsFCSRGenerated`, `PaperLib.InformationTheory.fcsrConnectionInt`,
  `PaperLib.InformationTheory.fcsrConnectionNum`: FCSR recurrences with integer carry sequences and
  connection parameters.

## Main results

* `PaperLib.InformationTheory.IsFCSRGenerated.isRationalRep`,
  `PaperLib.InformationTheory.exists_isFCSRGenerated_of_isRationalRep`,
  `PaperLib.InformationTheory.exists_isFCSRGenerated_of_isRationalRep_of_le`: two-way correspondence
  between FCSR recurrences and $2$-adic rational representations modulo $2^N$.
* `PaperLib.InformationTheory.rationalComplexity_le_two_pow_sub_one`,
  `PaperLib.InformationTheory.twoAdicComplexity_le_sub_one`,
  `PaperLib.InformationTheory.rationalComplexity_eq_two_pow_of_trailing`,
  `PaperLib.InformationTheory.twoAdicComplexity_eq_natCast_of_trailing`: Tian--Qi symmetric-residue
  upper bound $\Lambda_{\mathcal{S}^N}(N) \le 2^{N-1}$ and trailing-zero evaluation
  $\Lambda_{\mathcal{S}^N}(N) = 2^k$ for $k < N \le 2 k$.
* `PaperLib.InformationTheory.rationalComplexity_snoc_mul_le`,
  `PaperLib.InformationTheory.rationalComplexity_snoc_le`,
  `PaperLib.InformationTheory.rationalComplexity_prefixSeq_le_add_div`: Goresky--Klapper one-step
  growth bound $\Lambda_{\mathcal{S}^N}(N) \le \Lambda_{\mathcal{S}^{N-1}}(N-1) +
  2^{N-1} / \Lambda_{\mathcal{S}^{N-1}}(N-1)$.

## References

* S. W. Golomb, *Shift Register Sequences*, World Scientific, 2014, doi:10.1142/9361.
* A. Klapper and M. Goresky, *Feedback shift registers, 2-adic span, and combiners with memory*,
  J. Cryptology **10** (1997), 111–147, doi:10.1007/s001459900024.
* M. Goresky and A. Klapper, *Algebraic Shift Register Sequences*, Cambridge University Press, 2012,
  doi:10.1017/CBO9780511842672.
* H. Xiong, L. Qu, and C. Li, *A new method to compute the 2-adic complexity of binary sequences*,
  IEEE Trans. Inform. Theory **60** (2014), 2399–2406, doi:10.1109/TIT.2014.2304451.
* Z. Chen, A. Winterhof, *Probabilistic results on the $2$-adic complexity*, arXiv:2501.16785
  (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.InformationTheory

/-! ### Prefix Extraction and Dyadic Integer Evaluation -/

section DyadicEvaluation

/-- Length-`N` prefix `(S 0, …, S (N - 1))` of an infinite binary sequence `S : ℕ → Fin 2`. -/
def prefixSeq (S : ℕ → Fin 2) (N : ℕ) : Fin N → Fin 2 :=
  fun i ↦ S i

/-- Defining equation for `prefixSeq`. -/
theorem prefixSeq_def (S : ℕ → Fin 2) (N : ℕ) : prefixSeq S N = fun i : Fin N ↦ S i := by rfl

@[simp, grind =]
theorem prefixSeq_apply (S : ℕ → Fin 2) (N : ℕ) (i : Fin N) : prefixSeq S N i = S i := by rfl

@[simp]
theorem init_prefixSeq (S : ℕ → Fin 2) (N : ℕ) :
    Fin.init (prefixSeq S (N + 1)) = prefixSeq S N := by
  ext i; simp [Fin.init]

/-- Extending a length-`N` prefix by one bit appends `S N` via `Fin.snoc`. -/
theorem prefixSeq_succ (S : ℕ → Fin 2) (N : ℕ) :
    prefixSeq S (N + 1) = Fin.snoc (prefixSeq S N) (S N) := by
  ext i; refine Fin.lastCases ?_ ?_ i <;> simp

/-- Dyadic integer evaluation $\sum_{i=0}^{N-1} s_i 2^i \in \mathbb{Z}$ of `s : Fin N → Fin 2`. -/
def dyadicEval {N : ℕ} (s : Fin N → Fin 2) : ℤ :=
  ∑ i : Fin N, (s i : ℤ) * 2 ^ (i : ℕ)

/-- Defining equation for `dyadicEval`. -/
theorem dyadicEval_def {N : ℕ} (s : Fin N → Fin 2) :
    dyadicEval s = ∑ i : Fin N, (s i : ℤ) * 2 ^ (i : ℕ) := by rfl

@[simp, grind =]
theorem dyadicEval_zero {N : ℕ} : dyadicEval (0 : Fin N → Fin 2) = 0 := by simp [dyadicEval_def]

@[simp]
theorem dyadicEval_len_zero (s : Fin 0 → Fin 2) : dyadicEval s = 0 := by simp [dyadicEval_def]

@[simp, grind =]
theorem dyadicEval_snoc {N : ℕ} (s : Fin N → Fin 2) (a : Fin 2) :
    dyadicEval (Fin.snoc s a) = dyadicEval s + (a : ℤ) * 2 ^ N := by
  simp [dyadicEval_def, Fin.sum_univ_castSucc]

/-- Dyadic evaluation splits off the final bit `s (Fin.last N)` from `Fin.init s`. -/
theorem dyadicEval_castSucc {N : ℕ} (s : Fin (N + 1) → Fin 2) :
    dyadicEval s = dyadicEval (Fin.init s) + (s (Fin.last N) : ℤ) * 2 ^ N := by
  conv_lhs => rw [← Fin.snoc_init_self s]
  exact dyadicEval_snoc (Fin.init s) (s (Fin.last N))

/-- The length-zero prefix of `S` has dyadic evaluation `0`. -/
theorem dyadicEval_prefixSeq_zero (S : ℕ → Fin 2) : dyadicEval (prefixSeq S 0) = 0 := by
  exact dyadicEval_len_zero (prefixSeq S 0)

/-- One-step recurrence for the dyadic evaluation of `prefixSeq S (N + 1)`. -/
theorem dyadicEval_prefixSeq_succ (S : ℕ → Fin 2) (N : ℕ) :
    dyadicEval (prefixSeq S (N + 1)) = dyadicEval (prefixSeq S N) + (S N : ℤ) * 2 ^ N := by
  rw [prefixSeq_succ, dyadicEval_snoc]

/-- For `M ≤ N`, `dyadicEval (prefixSeq S N)` agrees with `dyadicEval (prefixSeq S M)` modulo
`2 ^ M`. -/
theorem dyadicEval_prefixSeq_modEq {S : ℕ → Fin 2} {M N : ℕ} (hMN : M ≤ N) :
    dyadicEval (prefixSeq S N) ≡ dyadicEval (prefixSeq S M) [ZMOD (2 : ℤ) ^ M] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hMN
  clear hMN
  induction k with
  | zero => simp [Int.ModEq.refl]
  | succ k ih =>
    rw [Nat.add_succ, dyadicEval_prefixSeq_succ]
    refine (Int.modEq_iff_dvd.mpr ?_).trans ih
    simpa using neg_dvd.mpr (dvd_mul_of_dvd_right (pow_dvd_pow 2 (Nat.le_add_right M k)) _)

/-- The dyadic evaluation of every finite binary word is nonnegative. -/
theorem dyadicEval_nonneg {N : ℕ} (s : Fin N → Fin 2) : 0 ≤ dyadicEval s :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- The dyadic evaluation of a binary word of length `N` is strictly less than `2 ^ N`. -/
theorem dyadicEval_lt_two_pow {N : ℕ} (s : Fin N → Fin 2) : dyadicEval s < 2 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [dyadicEval_castSucc]
    have hbit : ((s (Fin.last N) : ℕ) : ℤ) ≤ 1 := by
      exact_mod_cast Nat.lt_succ_iff.mp (s (Fin.last N)).isLt
    have hpow : (0 : ℤ) < 2 ^ N := by positivity
    have hmul : ((s (Fin.last N) : ℕ) : ℤ) * 2 ^ N ≤ 2 ^ N := by nlinarith
    linarith [ih (Fin.init s), pow_succ (2 : ℤ) N]

/-- The all-ones binary word of length `N` evaluates to `2 ^ N - 1`. -/
theorem dyadicEval_all_ones (N : ℕ) :
    dyadicEval (fun _ : Fin N ↦ (1 : Fin 2)) = 2 ^ N - 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [dyadicEval_castSucc]
    change dyadicEval (fun _ : Fin N ↦ (1 : Fin 2)) + ((1 : Fin 2) : ℤ) * 2 ^ N = 2 ^ (N + 1) - 1
    rw [ih]; simp; ring

/-- Dyadic evaluation is injective on binary words of fixed length `N`. -/
theorem dyadicEval_injective (N : ℕ) : Function.Injective (dyadicEval (N := N)) := by
  induction N with
  | zero => intro s₁ s₂ _; exact Subsingleton.elim s₁ s₂
  | succ N ih =>
    intro s₁ s₂ h
    rw [dyadicEval_castSucc s₁, dyadicEval_castSucc s₂] at h
    have h10 := dyadicEval_nonneg (Fin.init s₁)
    have h11 := dyadicEval_lt_two_pow (Fin.init s₁)
    have h20 := dyadicEval_nonneg (Fin.init s₂)
    have h21 := dyadicEval_lt_two_pow (Fin.init s₂)
    have hlast : s₁ (Fin.last N) = s₂ (Fin.last N) := by
      have hb1 := (s₁ (Fin.last N)).isLt
      have hb2 := (s₂ (Fin.last N)).isLt
      ext
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h0 : (s₁ (Fin.last N) : ℕ) = 0 ∧ (s₂ (Fin.last N) : ℕ) = 1 := by omega
        rw [h0.1, h0.2] at h; norm_num at h; linarith
      · have h0 : (s₁ (Fin.last N) : ℕ) = 1 ∧ (s₂ (Fin.last N) : ℕ) = 0 := by omega
        rw [h0.1, h0.2] at h; norm_num at h; linarith
    rw [hlast] at h
    have hinit : Fin.init s₁ = Fin.init s₂ := ih (by linarith)
    rw [← Fin.snoc_init_self s₁, ← Fin.snoc_init_self s₂, hinit, hlast]

/-- Congruence of dyadic evaluations modulo `2 ^ N` implies equality of length-`N` binary words. -/
theorem eq_of_dyadicEval_modEq {N : ℕ} {s₁ s₂ : Fin N → Fin 2}
    (h : dyadicEval s₁ ≡ dyadicEval s₂ [ZMOD (2 : ℤ) ^ N]) : s₁ = s₂ := by
  apply dyadicEval_injective N
  have hm1 := Int.emod_eq_of_lt (dyadicEval_nonneg s₁) (dyadicEval_lt_two_pow s₁)
  have hm2 := Int.emod_eq_of_lt (dyadicEval_nonneg s₂) (dyadicEval_lt_two_pow s₂)
  simpa [Int.ModEq, hm1, hm2] using h

private lemma dyadicEval_digits_aux {N : ℕ} (r : Fin (2 ^ N)) :
    dyadicEval (fun i : Fin N ↦ ⟨(r : ℕ) / 2 ^ (i : ℕ) % 2, Nat.mod_lt _ (by positivity)⟩) =
      ((r : ℕ) : ℤ) := by
  induction N with
  | zero =>
    have hr : (r : ℕ) = 0 := Nat.lt_one_iff.mp r.isLt
    rw [dyadicEval_len_zero, hr]; rfl
  | succ N ih =>
    rw [dyadicEval_castSucc]
    let r₀ : Fin (2 ^ N) := ⟨(r : ℕ) % 2 ^ N, Nat.mod_lt _ (by positivity)⟩
    have hinit :
        Fin.init (fun i : Fin (N + 1) ↦
            (⟨(r : ℕ) / 2 ^ (i : ℕ) % 2, Nat.mod_lt _ (by positivity)⟩ : Fin 2)) =
          fun i : Fin N ↦ ⟨(r₀ : ℕ) / 2 ^ (i : ℕ) % 2, Nat.mod_lt _ (by positivity)⟩ := by
      ext i
      simp only [Fin.init, Fin.val_castSucc, r₀]
      have hdiv := (Nat.mod_add_div (r : ℕ) (2 ^ N)).symm
      have hpow : 2 ^ N = 2 ^ (i : ℕ) * (2 * 2 ^ (N - 1 - (i : ℕ))) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      nth_rw 1 [hdiv]
      rw [hpow, mul_assoc, Nat.add_mul_div_left _ _ (by positivity), mul_assoc,
        Nat.add_mul_mod_self_left]
    have hlast : (r : ℕ) / 2 ^ N % 2 = (r : ℕ) / 2 ^ N :=
      Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by simpa [pow_succ] using r.isLt))
    rw [hinit, ih r₀]
    dsimp only [Fin.val_last]
    rw [hlast]
    have hmod := Nat.mod_add_div (r : ℕ) (2 ^ N)
    zify [r₀] at hmod ⊢
    linarith

/-- Canonical base-$2$ equivalence between binary words `Fin N → Fin 2` and residues
`Fin (2 ^ N)`. -/
def dyadicEvalEquiv (N : ℕ) : (Fin N → Fin 2) ≃ Fin (2 ^ N) where
  toFun s := ⟨(dyadicEval s).toNat, by
    have h0 := dyadicEval_nonneg s
    have h1 := dyadicEval_lt_two_pow s
    zify; omega⟩
  invFun r i := ⟨(r : ℕ) / 2 ^ (i : ℕ) % 2, Nat.mod_lt _ (by positivity)⟩
  left_inv s := by
    apply dyadicEval_injective N
    rw [dyadicEval_digits_aux]
    dsimp only
    have h0 := dyadicEval_nonneg s
    omega
  right_inv r := by
    ext
    dsimp only
    have h := dyadicEval_digits_aux r
    omega

@[simp, grind =]
theorem dyadicEvalEquiv_apply {N : ℕ} (s : Fin N → Fin 2) :
    (dyadicEvalEquiv N s : ℕ) = (dyadicEval s).toNat := by rfl

/-- Casting `dyadicEvalEquiv N s` to `ℤ` recovers `dyadicEval s`. -/
theorem coe_dyadicEvalEquiv_apply {N : ℕ} (s : Fin N → Fin 2) :
    ((dyadicEvalEquiv N s : ℕ) : ℤ) = dyadicEval s := by
  rw [dyadicEvalEquiv_apply, Int.toNat_of_nonneg (dyadicEval_nonneg s)]

@[simp, grind =]
theorem dyadicEvalEquiv_symm_apply {N : ℕ} (r : Fin (2 ^ N)) (i : Fin N) :
    (dyadicEvalEquiv N).symm r i = ⟨(r : ℕ) / 2 ^ (i : ℕ) % 2, Nat.mod_lt _ (by positivity)⟩ := by
  rfl

@[simp, grind =]
theorem dyadicEval_dyadicEvalEquiv_symm {N : ℕ} (r : Fin (2 ^ N)) :
    dyadicEval ((dyadicEvalEquiv N).symm r) = ((r : ℕ) : ℤ) :=
  dyadicEval_digits_aux r

end DyadicEvaluation

/-! ### Rational Representations, Rational Complexity, and $2$-Adic Complexity -/

section RationalComplexity

private lemma isCoprime_two_pow_of_odd {x : ℤ} (hx : Odd x) (n : ℕ) :
    IsCoprime x ((2 : ℤ) ^ n) := by
  rcases hx with ⟨k, rfl⟩
  exact IsCoprime.pow_right ⟨1, -k, by ring⟩

private lemma modEq_of_mul_left_cancel_of_odd {a x y : ℤ} {n : ℕ} (ha : Odd a)
    (h : a * x ≡ a * y [ZMOD (2 : ℤ) ^ n]) : x ≡ y [ZMOD (2 : ℤ) ^ n] := by
  rw [Int.modEq_iff_dvd] at h ⊢
  have hdvd : (2 : ℤ) ^ n ∣ a * (y - x) := by convert h using 1; ring
  exact (isCoprime_two_pow_of_odd ha n).symm.dvd_of_dvd_mul_left hdvd

private lemma odd_ne_zero {x : ℤ} (hx : Odd x) : x ≠ 0 := by rcases hx with ⟨k, hk⟩; omega

private lemma odd_of_dvd_odd {a b : ℤ} (hab : a ∣ b) (hb : Odd b) : Odd a := by
  rcases Int.even_or_odd a with ⟨k, rfl⟩ | ho
  · rcases hab with ⟨c, rfl⟩
    rcases hb with ⟨m, hm⟩
    set kc : ℤ := k * c
    have hkc : 2 * kc = 2 * m + 1 := by dsimp [kc]; linarith
    omega
  · exact ho

private lemma not_odd_and_even {x : ℤ} (ho : Odd x) (he : Even x) : False := by
  rcases ho with ⟨a, rfl⟩; rcases he with ⟨b, hb⟩; omega

private lemma sign_mul_self_eq_abs (x : ℤ) : Int.sign x * x = |x| := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Int.sign_eq_neg_one_of_neg hx, abs_of_neg hx]; ring
  · simp
  · rw [Int.sign_eq_one_of_pos hx, abs_of_pos hx, one_mul]

private lemma natAbs_sign_mul_of_ne_zero {x : ℤ} (hx : x ≠ 0) (y : ℤ) :
    (Int.sign x * y).natAbs = y.natAbs := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [Int.sign_eq_neg_one_of_neg hlt]; simp
  · rw [Int.sign_eq_one_of_pos hgt]; simp

/-- A pair `(q, f) ∈ ℤ × ℤ` is a $2$-adic rational representation of `s : Fin N → Fin 2` if `q > 0`
is odd and $q \cdot \mathrm{dyadicEval}(s) \equiv f \pmod{2^N}$. -/
def IsRationalRep {N : ℕ} (s : Fin N → Fin 2) (q f : ℤ) : Prop :=
  0 < q ∧ Odd q ∧ q * dyadicEval s ≡ f [ZMOD (2 : ℤ) ^ N]

/-- Defining equation for `IsRationalRep`. -/
theorem isRationalRep_def {N : ℕ} (s : Fin N → Fin 2) (q f : ℤ) :
    IsRationalRep s q f = (0 < q ∧ Odd q ∧ q * dyadicEval s ≡ f [ZMOD (2 : ℤ) ^ N]) := by rfl

@[grind =]
theorem isRationalRep_iff {N : ℕ} {s : Fin N → Fin 2} {q f : ℤ} :
    IsRationalRep s q f ↔ 0 < q ∧ Odd q ∧ q * dyadicEval s ≡ f [ZMOD (2 : ℤ) ^ N] := Iff.rfl

/-- Every finite binary word admits the canonical rational representation `(1, dyadicEval s)`. -/
theorem isRationalRep_one_dyadicEval {N : ℕ} (s : Fin N → Fin 2) :
    IsRationalRep s 1 (dyadicEval s) :=
  ⟨by positivity, odd_one, by simp [Int.ModEq.refl]⟩

/-- Any rational representation of `s : Fin (N + 1) → Fin 2` restricts to `Fin.init s`. -/
theorem IsRationalRep.init {N : ℕ} {s : Fin (N + 1) → Fin 2} {q f : ℤ}
    (h : IsRationalRep s q f) : IsRationalRep (Fin.init s) q f := by
  rcases h with ⟨hq, hodd, hmod⟩
  refine ⟨hq, hodd, (Int.modEq_iff_dvd.mpr ?_).trans (hmod.of_dvd (pow_dvd_pow 2 (Nat.le_succ N)))⟩
  rw [dyadicEval_castSucc]
  exact ⟨q * (s (Fin.last N) : ℤ), by ring⟩

/-- Any rational representation of `prefixSeq S N` restricts to `prefixSeq S M` for `M ≤ N`. -/
theorem IsRationalRep.prefixSeq_of_le {S : ℕ → Fin 2} {M N : ℕ} {q f : ℤ} (hMN : M ≤ N)
    (h : IsRationalRep (prefixSeq S N) q f) : IsRationalRep (prefixSeq S M) q f :=
  ⟨h.1, h.2.1,
    ((dyadicEval_prefixSeq_modEq hMN).symm.mul_left q).trans (h.2.2.of_dvd (pow_dvd_pow 2 hMN))⟩

/-- A rational representation `(q, f)` uniquely determines the binary word `s` of length `N`. -/
theorem eq_of_isRationalRep {N : ℕ} {s₁ s₂ : Fin N → Fin 2} {q f : ℤ}
    (h₁ : IsRationalRep s₁ q f) (h₂ : IsRationalRep s₂ q f) : s₁ = s₂ :=
  eq_of_dyadicEval_modEq <| modEq_of_mul_left_cancel_of_odd h₁.2.1 (h₁.2.2.trans h₂.2.2.symm)

/-- Every pair `(q, f)` with `q > 0` odd represents a unique binary word of length `N`. -/
theorem existsUnique_isRationalRep (N : ℕ) {q f : ℤ} (hq : 0 < q) (hodd : Odd q) :
    ∃! s : Fin N → Fin 2, IsRationalRep s q f := by
  rcases isCoprime_two_pow_of_odd hodd N with ⟨u, v, huv⟩
  have hpow : (0 : ℤ) < (2 : ℤ) ^ N := by positivity
  let rem : ℤ := (u * f) % (2 : ℤ) ^ N
  have hrem0 : 0 ≤ rem := Int.emod_nonneg (u * f) hpow.ne'
  have _hrem1 : rem < (2 : ℤ) ^ N := Int.emod_lt_of_pos (u * f) hpow
  let r : Fin (2 ^ N) := ⟨rem.toNat, by zify; omega⟩
  have hs : IsRationalRep ((dyadicEvalEquiv N).symm r) q f := by
    refine ⟨hq, hodd, ?_⟩
    have hr : ((r : ℕ) : ℤ) = rem := by dsimp only [r]; omega
    rw [dyadicEval_dyadicEvalEquiv_symm, hr]
    refine ((Int.mod_modEq (u * f) ((2 : ℤ) ^ N)).mul_left q).trans (Int.modEq_iff_dvd.mpr ?_)
    refine ⟨v * f, ?_⟩
    calc
      f - q * (u * f) = (1 - u * q) * f := by ring
      _ = v * (2 : ℤ) ^ N * f := by rw [← huv]; ring
      _ = (2 : ℤ) ^ N * (v * f) := by ring
  exact ⟨(dyadicEvalEquiv N).symm r, hs, fun s' hs' ↦ eq_of_isRationalRep hs' hs⟩

/-- Cost $\max(|q|, |f|) \in \mathbb{N}$ of an integer pair `(q, f) ∈ ℤ × ℤ`. -/
def rationalRepCost (q f : ℤ) : ℕ :=
  max q.natAbs f.natAbs

/-- Defining equation for `rationalRepCost`. -/
theorem rationalRepCost_def (q f : ℤ) : rationalRepCost q f = max q.natAbs f.natAbs := by rfl

@[simp, grind =]
theorem rationalRepCost_apply (q f : ℤ) : rationalRepCost q f = max q.natAbs f.natAbs := by rfl

/-- Negating `q` leaves `rationalRepCost q f` unchanged. -/
theorem rationalRepCost_neg_left (q f : ℤ) : rationalRepCost (-q) f = rationalRepCost q f := by
  simp [rationalRepCost]

/-- Negating `f` leaves `rationalRepCost q f` unchanged. -/
theorem rationalRepCost_neg_right (q f : ℤ) : rationalRepCost q (-f) = rationalRepCost q f := by
  simp [rationalRepCost]

/-- Replacing `q` by `|q|` leaves `rationalRepCost q f` unchanged. -/
theorem rationalRepCost_abs_left (q f : ℤ) : rationalRepCost |q| f = rationalRepCost q f := by
  simp [rationalRepCost, Int.natAbs_abs]

/-- Casting `rationalRepCost q f` to `ℤ` yields `max |q| |f|`. -/
theorem natCast_rationalRepCost (q f : ℤ) : (rationalRepCost q f : ℤ) = max |q| |f| := by
  simp [rationalRepCost]

/-- For `0 ≤ q`, casting `rationalRepCost q f` to `ℤ` yields `max q |f|`. -/
theorem natCast_rationalRepCost_of_nonneg {q : ℤ} (hq : 0 ≤ q) (f : ℤ) :
    (rationalRepCost q f : ℤ) = max q |f| := by
  rw [natCast_rationalRepCost, abs_of_nonneg hq]

/-- For `0 ≤ q`, casting `rationalRepCost q f` to `ℝ` yields `max (q : ℝ) |(f : ℝ)|`. -/
theorem cast_rationalRepCost_real_of_nonneg {q : ℤ} (hq : 0 ≤ q) (f : ℤ) :
    (rationalRepCost q f : ℝ) = max (q : ℝ) |(f : ℝ)| := by
  simpa using congrArg (Int.cast (R := ℝ)) (natCast_rationalRepCost_of_nonneg hq f)

/-- The $N$th rational complexity $\Lambda_{\mathcal{S}^N}(N)$ of `s : Fin N → Fin 2`, defined as
the minimum of $\max(|f|, q)$ over all rational representations `(q, f)` of `s`. -/
noncomputable def rationalComplexity {N : ℕ} (s : Fin N → Fin 2) : ℕ :=
  sInf {w : ℕ | ∃ q f : ℤ, IsRationalRep s q f ∧ rationalRepCost q f = w}

/-- Defining equation for `rationalComplexity`. -/
theorem rationalComplexity_def {N : ℕ} (s : Fin N → Fin 2) :
    rationalComplexity s =
      sInf {w : ℕ | ∃ q f : ℤ, IsRationalRep s q f ∧ rationalRepCost q f = w} := by rfl

/-- A rational representation `(q, f)` of `s` is minimal if its cost achieves
`rationalComplexity s`. -/
def IsMinRationalRep {N : ℕ} (s : Fin N → Fin 2) (q f : ℤ) : Prop :=
  IsRationalRep s q f ∧ rationalRepCost q f = rationalComplexity s

/-- Defining equation for `IsMinRationalRep`. -/
theorem isMinRationalRep_def {N : ℕ} (s : Fin N → Fin 2) (q f : ℤ) :
    IsMinRationalRep s q f = (IsRationalRep s q f ∧ rationalRepCost q f = rationalComplexity s) :=
  by rfl

@[simp, grind =]
theorem isMinRationalRep_iff {N : ℕ} {s : Fin N → Fin 2} {q f : ℤ} :
    IsMinRationalRep s q f ↔ IsRationalRep s q f ∧ rationalRepCost q f = rationalComplexity s :=
  Iff.rfl

/-- Every finite binary word admits a minimal rational representation. -/
theorem exists_isMinRationalRep {N : ℕ} (s : Fin N → Fin 2) :
    ∃ q f : ℤ, IsMinRationalRep s q f :=
  Nat.sInf_mem (s := {w : ℕ | ∃ q f : ℤ, IsRationalRep s q f ∧ rationalRepCost q f = w})
    ⟨rationalRepCost 1 (dyadicEval s), 1, dyadicEval s, isRationalRep_one_dyadicEval s, rfl⟩

/-- The rational complexity of `s` never exceeds the cost of any rational representation of `s`. -/
theorem rationalComplexity_le_of_isRationalRep {N : ℕ} {s : Fin N → Fin 2} {q f : ℤ}
    (h : IsRationalRep s q f) : rationalComplexity s ≤ rationalRepCost q f :=
  Nat.sInf_le ⟨q, f, h, rfl⟩

/-- The rational complexity of every finite binary word is at least `1`. -/
theorem one_le_rationalComplexity {N : ℕ} (s : Fin N → Fin 2) : 1 ≤ rationalComplexity s := by
  obtain ⟨q, f, hrep, hcost⟩ := exists_isMinRationalRep s
  rw [← hcost, rationalRepCost_apply]
  exact le_trans (Int.natAbs_pos.mpr hrep.1.ne') (le_max_left _ _)

/-- The rational complexity of every finite binary word is strictly positive. -/
theorem rationalComplexity_pos {N : ℕ} (s : Fin N → Fin 2) : 0 < rationalComplexity s :=
  one_le_rationalComplexity s

/-- Every minimal rational representation `(q, f)` of `s` satisfies `Int.gcd q f = 1`. -/
theorem IsMinRationalRep.gcd_eq_one {N : ℕ} {s : Fin N → Fin 2} {q f : ℤ}
    (h : IsMinRationalRep s q f) : Int.gcd q f = 1 := by
  rcases h with ⟨⟨hq_pos, hq_odd, hmod⟩, hcost⟩
  set g : ℕ := Int.gcd q f
  have hg_pos : 0 < g := Int.gcd_pos_of_ne_zero_left f hq_pos.ne'
  rcases Int.gcd_dvd_left q f with ⟨q', hq'⟩
  rcases Int.gcd_dvd_right q f with ⟨f', hf'⟩
  have hg_int_pos : (0 : ℤ) < (g : ℤ) := by exact_mod_cast hg_pos
  have hq'_pos : 0 < q' := by nlinarith
  have hg_odd : Odd (g : ℤ) := odd_of_dvd_odd ⟨q', hq'⟩ hq_odd
  have hq'_odd : Odd q' := odd_of_dvd_odd ⟨(g : ℤ), by rw [hq']; ring⟩ hq_odd
  have hmod_mul : (g : ℤ) * (q' * dyadicEval s) ≡ (g : ℤ) * f' [ZMOD (2 : ℤ) ^ N] := by
    have h1 : (g : ℤ) * (q' * dyadicEval s) = q * dyadicEval s := by rw [hq']; ring
    rwa [h1, ← hf']
  have hle := rationalComplexity_le_of_isRationalRep
    ⟨hq'_pos, hq'_odd, modEq_of_mul_left_cancel_of_odd hg_odd hmod_mul⟩
  have hmul_cost : rationalRepCost q f = g * rationalRepCost q' f' := by
    have hq_abs : q.natAbs = g * q'.natAbs := by
      calc
        q.natAbs = ((g : ℤ) * q').natAbs := congrArg Int.natAbs hq'
        _ = g * q'.natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
    have hf_abs : f.natAbs = g * f'.natAbs := by
      calc
        f.natAbs = ((g : ℤ) * f').natAbs := congrArg Int.natAbs hf'
        _ = g * f'.natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
    rw [rationalRepCost_apply, rationalRepCost_apply, hq_abs, hf_abs, Nat.mul_max_mul_left]
  have hpos_L := rationalComplexity_pos s
  rw [hmul_cost] at hcost
  nlinarith

/-- Every minimal rational representation `(q, f)` of `s` satisfies `IsCoprime q f`. -/
theorem IsMinRationalRep.isCoprime {N : ℕ} {s : Fin N → Fin 2} {q f : ℤ}
    (h : IsMinRationalRep s q f) : IsCoprime q f :=
  Int.isCoprime_iff_gcd_eq_one.mpr h.gcd_eq_one

/-- Dropping the final bit of a finite binary word does not increase rational complexity. -/
theorem rationalComplexity_init_le {N : ℕ} (s : Fin (N + 1) → Fin 2) :
    rationalComplexity (Fin.init s) ≤ rationalComplexity s := by
  obtain ⟨q, f, hrep, hcost⟩ := exists_isMinRationalRep s
  exact hcost ▸ rationalComplexity_le_of_isRationalRep hrep.init

/-- Appending a bit via `Fin.snoc` never decreases rational complexity. -/
theorem rationalComplexity_le_snoc {N : ℕ} (s : Fin N → Fin 2) (a : Fin 2) :
    rationalComplexity s ≤ rationalComplexity (Fin.snoc s a) := by
  simpa using rationalComplexity_init_le (Fin.snoc s a)

/-- Prefix monotonicity of rational complexity along an infinite binary sequence. -/
theorem rationalComplexity_prefixSeq_mono {S : ℕ → Fin 2} {M N : ℕ} (hMN : M ≤ N) :
    rationalComplexity (prefixSeq S M) ≤ rationalComplexity (prefixSeq S N) := by
  obtain ⟨q, f, hrep, hcost⟩ := exists_isMinRationalRep (prefixSeq S N)
  exact hcost ▸ rationalComplexity_le_of_isRationalRep (hrep.prefixSeq_of_le hMN)

/-- The $N$th $2$-adic complexity $\lambda_{\mathcal{S}^N}(N) = \log_2 \Lambda_{\mathcal{S}^N}(N)$
of `s : Fin N → Fin 2`. -/
noncomputable def twoAdicComplexity {N : ℕ} (s : Fin N → Fin 2) : ℝ :=
  Real.logb 2 (rationalComplexity s)

/-- Defining equation for `twoAdicComplexity`. -/
theorem twoAdicComplexity_def {N : ℕ} (s : Fin N → Fin 2) :
    twoAdicComplexity s = Real.logb 2 (rationalComplexity s) := by rfl

@[simp, grind =]
theorem two_rpow_twoAdicComplexity {N : ℕ} (s : Fin N → Fin 2) :
    (2 : ℝ) ^ twoAdicComplexity s = rationalComplexity s :=
  Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr (rationalComplexity_pos s))

/-- The $2$-adic complexity of every finite binary word is nonnegative. -/
theorem twoAdicComplexity_nonneg {N : ℕ} (s : Fin N → Fin 2) : 0 ≤ twoAdicComplexity s :=
  Real.logb_nonneg (by norm_num) (by exact_mod_cast one_le_rationalComplexity s)

/-- For `1 ≤ w`, `twoAdicComplexity s = log₂ w` if and only if `rationalComplexity s = w`. -/
theorem twoAdicComplexity_eq_logb_iff {N : ℕ} {s : Fin N → Fin 2} {w : ℕ} (hw : 1 ≤ w) :
    twoAdicComplexity s = Real.logb 2 w ↔ rationalComplexity s = w := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [twoAdicComplexity_def, h]⟩
  have hpow := congrArg ((2 : ℝ) ^ ·) h
  rw [two_rpow_twoAdicComplexity,
    Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hw)] at hpow
  exact_mod_cast hpow

/-- Dropping the final bit of a finite binary word does not increase $2$-adic complexity. -/
theorem twoAdicComplexity_init_le {N : ℕ} (s : Fin (N + 1) → Fin 2) :
    twoAdicComplexity (Fin.init s) ≤ twoAdicComplexity s :=
  Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr (rationalComplexity_pos (Fin.init s)))
    (by exact_mod_cast rationalComplexity_init_le s)

/-- Prefix monotonicity of $2$-adic complexity along an infinite binary sequence. -/
theorem twoAdicComplexity_prefixSeq_mono {S : ℕ → Fin 2} {M N : ℕ} (hMN : M ≤ N) :
    twoAdicComplexity (prefixSeq S M) ≤ twoAdicComplexity (prefixSeq S N) :=
  Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr (rationalComplexity_pos (prefixSeq S M)))
    (by exact_mod_cast rationalComplexity_prefixSeq_mono hMN)

end RationalComplexity

/-! ### LFSR and FCSR Recurrences and Connection Congruence -/

section ShiftRegisters

/-- A finite binary word `s : Fin N → Fin 2` is generated by a linear feedback shift register
(LFSR) of length `L` with connection taps `a : Fin L → Fin 2` if
$s_{i+L} = \sum_{j=0}^{L-1} a_j s_{i+j}$ in `Fin 2` whenever `i + L < N`. -/
def IsLFSRGenerated {L N : ℕ} (a : Fin L → Fin 2) (s : Fin N → Fin 2) : Prop :=
  ∀ (i : ℕ) (h : i + L < N), s ⟨i + L, h⟩ = ∑ j : Fin L, a j * s ⟨i + (j : ℕ), by omega⟩

/-- Defining equation for `IsLFSRGenerated`. -/
theorem isLFSRGenerated_def {L N : ℕ} (a : Fin L → Fin 2) (s : Fin N → Fin 2) :
    IsLFSRGenerated a s = ∀ (i : ℕ) (h : i + L < N),
      s ⟨i + L, h⟩ = ∑ j : Fin L, a j * s ⟨i + (j : ℕ), by omega⟩ := by rfl

@[grind =]
theorem isLFSRGenerated_iff {L N : ℕ} {a : Fin L → Fin 2} {s : Fin N → Fin 2} :
    IsLFSRGenerated a s ↔ ∀ (i : ℕ) (h : i + L < N),
      s ⟨i + L, h⟩ = ∑ j : Fin L, a j * s ⟨i + (j : ℕ), by omega⟩ := Iff.rfl

/-- Every LFSR of length `L ≥ N` vacuously generates any binary word of length `N`. -/
theorem isLFSRGenerated_of_le {L N : ℕ} (hNL : N ≤ L) (a : Fin L → Fin 2) (s : Fin N → Fin 2) :
    IsLFSRGenerated a s := fun _ h ↦ by omega

/-- Every binary word of length `N` is generated by an LFSR of length `N` with zero taps. -/
theorem exists_isLFSRGenerated_self {N : ℕ} (s : Fin N → Fin 2) :
    ∃ a : Fin N → Fin 2, IsLFSRGenerated a s :=
  ⟨0, isLFSRGenerated_of_le le_rfl 0 s⟩

/-- The $N$th linear complexity $L_{\mathcal{S}^N}(N)$ of `s : Fin N → Fin 2`, defined as the
smallest LFSR length `L` admitting taps generating `s`. -/
noncomputable def linearComplexity {N : ℕ} (s : Fin N → Fin 2) : ℕ :=
  sInf {L : ℕ | ∃ a : Fin L → Fin 2, IsLFSRGenerated a s}

/-- Defining equation for `linearComplexity`. -/
theorem linearComplexity_def {N : ℕ} (s : Fin N → Fin 2) :
    linearComplexity s = sInf {L : ℕ | ∃ a : Fin L → Fin 2, IsLFSRGenerated a s} := by rfl

/-- Every binary word `s` is generated by an LFSR of length `linearComplexity s`. -/
theorem exists_isLFSRGenerated_linearComplexity {N : ℕ} (s : Fin N → Fin 2) :
    ∃ a : Fin (linearComplexity s) → Fin 2, IsLFSRGenerated a s :=
  Nat.sInf_mem (s := {L : ℕ | ∃ a : Fin L → Fin 2, IsLFSRGenerated a s})
    ⟨N, exists_isLFSRGenerated_self s⟩

/-- Any LFSR generating `s` has length at least `linearComplexity s`. -/
theorem linearComplexity_le_of_isLFSRGenerated {L N : ℕ} {a : Fin L → Fin 2} {s : Fin N → Fin 2}
    (h : IsLFSRGenerated a s) : linearComplexity s ≤ L :=
  Nat.sInf_le ⟨a, h⟩

/-- The linear complexity of a length-`N` binary word never exceeds `N`. -/
theorem linearComplexity_le {N : ℕ} (s : Fin N → Fin 2) : linearComplexity s ≤ N :=
  linearComplexity_le_of_isLFSRGenerated (isLFSRGenerated_of_le le_rfl (0 : Fin N → Fin 2) s)

@[simp, grind =]
theorem linearComplexity_zero {N : ℕ} : linearComplexity (0 : Fin N → Fin 2) = 0 :=
  Nat.eq_zero_of_le_zero <|
    linearComplexity_le_of_isLFSRGenerated (a := (0 : Fin 0 → Fin 2)) fun _ _ ↦ by simp

/-- A finite binary word `s : Fin N → Fin 2` is generated by a feedback with carry shift register
(FCSR) of length `L` with connection taps `a : Fin L → Fin 2` and integer carry sequence
`z : ℕ → ℤ` (where `z 0` denotes the initial carry $z_{L-1}$ and `z (i + 1)` denotes $z_{i+L}$) if
$s_{i+L} + 2 z_{i+1} = \sum_{j=0}^{L-1} a_j s_{i+j} + z_i$ in `ℤ` whenever `i + L < N`. -/
def IsFCSRGenerated {L N : ℕ} (a : Fin L → Fin 2) (z : ℕ → ℤ) (s : Fin N → Fin 2) : Prop :=
  ∀ (i : ℕ) (h : i + L < N),
    (s ⟨i + L, h⟩ : ℤ) + 2 * z (i + 1) =
      (∑ j : Fin L, (a j : ℤ) * (s ⟨i + (j : ℕ), by omega⟩ : ℤ)) + z i

/-- Defining equation for `IsFCSRGenerated`. -/
theorem isFCSRGenerated_def {L N : ℕ} (a : Fin L → Fin 2) (z : ℕ → ℤ) (s : Fin N → Fin 2) :
    IsFCSRGenerated a z s = ∀ (i : ℕ) (h : i + L < N),
      (s ⟨i + L, h⟩ : ℤ) + 2 * z (i + 1) =
        (∑ j : Fin L, (a j : ℤ) * (s ⟨i + (j : ℕ), by omega⟩ : ℤ)) + z i := by rfl

@[grind =]
theorem isFCSRGenerated_iff {L N : ℕ} {a : Fin L → Fin 2} {z : ℕ → ℤ} {s : Fin N → Fin 2} :
    IsFCSRGenerated a z s ↔ ∀ (i : ℕ) (h : i + L < N),
      (s ⟨i + L, h⟩ : ℤ) + 2 * z (i + 1) =
        (∑ j : Fin L, (a j : ℤ) * (s ⟨i + (j : ℕ), by omega⟩ : ℤ)) + z i := Iff.rfl

/-- Any FCSR recurrence generating `s : Fin (N + 1) → Fin 2` also generates `Fin.init s`. -/
theorem IsFCSRGenerated.init {L N : ℕ} {a : Fin L → Fin 2} {z : ℕ → ℤ} {s : Fin (N + 1) → Fin 2}
    (h : IsFCSRGenerated a z s) : IsFCSRGenerated a z (Fin.init s) := fun i hi ↦ by
  simpa [Fin.init, Fin.castSucc_mk] using h i (Nat.lt_succ_of_lt hi)

/-- Connection integer $q_0 = \sum_{j=0}^{L-1} a_j 2^{L - j} - 1$ of an FCSR with connection taps
`a : Fin L → Fin 2`. -/
def fcsrConnectionInt {L : ℕ} (a : Fin L → Fin 2) : ℤ :=
  (∑ j : Fin L, (a j : ℤ) * 2 ^ (L - (j : ℕ))) - 1

/-- Defining equation for `fcsrConnectionInt`. -/
theorem fcsrConnectionInt_def {L : ℕ} (a : Fin L → Fin 2) :
    fcsrConnectionInt a = (∑ j : Fin L, (a j : ℤ) * 2 ^ (L - (j : ℕ))) - 1 := by rfl

/-- For every tap vector `a : Fin L → Fin 2`, `fcsrConnectionInt a` is odd. -/
theorem odd_fcsrConnectionInt {L : ℕ} (a : Fin L → Fin 2) : Odd (fcsrConnectionInt a) := by
  have hdvd : (2 : ℤ) ∣ ∑ j : Fin L, (a j : ℤ) * 2 ^ (L - (j : ℕ)) :=
    Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) _
  rcases hdvd with ⟨k, hk⟩
  exact ⟨k - 1, by rw [fcsrConnectionInt_def, hk]; ring⟩

/-- The connection integer `fcsrConnectionInt a` is always nonzero. -/
theorem fcsrConnectionInt_ne_zero {L : ℕ} (a : Fin L → Fin 2) : fcsrConnectionInt a ≠ 0 :=
  odd_ne_zero (odd_fcsrConnectionInt a)

/-- Connection numerator $f_0$ associated to connection taps `a : Fin L → Fin 2`, carry sequence
`z : ℕ → ℤ`, and binary word `s : Fin N → Fin 2`. -/
def fcsrConnectionNum {L N : ℕ} (a : Fin L → Fin 2) (z : ℕ → ℤ) (s : Fin N → Fin 2) : ℤ :=
  (∑ j : Fin L, ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < (j : ℕ)),
      (a j : ℤ) * (s k : ℤ) * 2 ^ ((k : ℕ) + L - (j : ℕ))) -
    (∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ (m : ℕ) < L), (s m : ℤ) * 2 ^ (m : ℕ)) -
    z 0 * 2 ^ L

/-- Defining equation for `fcsrConnectionNum`. -/
theorem fcsrConnectionNum_def {L N : ℕ} (a : Fin L → Fin 2) (z : ℕ → ℤ) (s : Fin N → Fin 2) :
    fcsrConnectionNum a z s =
      (∑ j : Fin L, ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < (j : ℕ)),
          (a j : ℤ) * (s k : ℤ) * 2 ^ ((k : ℕ) + L - (j : ℕ))) -
        (∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ (m : ℕ) < L), (s m : ℤ) * 2 ^ (m : ℕ)) -
        z 0 * 2 ^ L := by rfl

private def fcsrTruncProd {L N : ℕ} (a : Fin L → Fin 2) (s : Fin N → Fin 2) : ℤ :=
  ∑ j : Fin L, ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) + L - (j : ℕ) < N),
    (a j : ℤ) * (s k : ℤ) * 2 ^ ((k : ℕ) + L - (j : ℕ))

private lemma fcsrConnectionInt_mul_dyadicEval_modEq_trunc {L N : ℕ} (a : Fin L → Fin 2)
    (s : Fin N → Fin 2) :
    fcsrConnectionInt a * dyadicEval s ≡
      fcsrTruncProd a s - dyadicEval s [ZMOD (2 : ℤ) ^ N] := by
  have hexpand :
      (∑ j : Fin L, (a j : ℤ) * 2 ^ (L - (j : ℕ))) * dyadicEval s =
        ∑ j : Fin L, ∑ k : Fin N, (a j : ℤ) * (s k : ℤ) * 2 ^ ((k : ℕ) + L - (j : ℕ)) := by
    rw [dyadicEval_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← show (L - (j : ℕ)) + (k : ℕ) = (k : ℕ) + L - (j : ℕ) by omega, pow_add]; ring
  rw [Int.modEq_iff_dvd]
  have hdiff :
      fcsrTruncProd a s - dyadicEval s - fcsrConnectionInt a * dyadicEval s =
        -(∑ j : Fin L, ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ ¬((k : ℕ) + L - (j : ℕ) < N)),
          (a j : ℤ) * (s k : ℤ) * 2 ^ ((k : ℕ) + L - (j : ℕ))) := by
    rw [fcsrConnectionInt_def, sub_mul, one_mul, hexpand, fcsrTruncProd]
    have hsplit :
        ∀ j : Fin L,
          (∑ k : Fin N, (a j : ℤ) * (s k : ℤ) * 2 ^ ((k : ℕ) + L - (j : ℕ))) =
            (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) + L - (j : ℕ) < N),
                (a j : ℤ) * (s k : ℤ) * 2 ^ ((k : ℕ) + L - (j : ℕ))) +
              (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ ¬((k : ℕ) + L - (j : ℕ) < N)),
                (a j : ℤ) * (s k : ℤ) * 2 ^ ((k : ℕ) + L - (j : ℕ))) := fun j ↦
      (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun k : Fin N ↦ (k : ℕ) + L - (j : ℕ) < N) _).symm
    simp only [hsplit, Finset.sum_add_distrib]; ring
  rw [hdiff, dvd_neg]
  refine Finset.dvd_sum fun j _ ↦ Finset.dvd_sum fun k hk ↦ ?_
  have hkN : N ≤ (k : ℕ) + L - (j : ℕ) := by have := (Finset.mem_filter.mp hk).2; omega
  exact dvd_mul_of_dvd_right (pow_dvd_pow 2 hkN) _

private lemma fcsrTruncProd_step {L m : ℕ} (hm : L ≤ m) (a : Fin L → Fin 2)
    (s : Fin (m + 1) → Fin 2) :
    fcsrTruncProd a s - fcsrTruncProd a (Fin.init s) =
      (∑ j : Fin L, (a j : ℤ) * (s ⟨m - L + (j : ℕ), by omega⟩ : ℤ)) * 2 ^ m := by
  rw [fcsrTruncProd, fcsrTruncProd, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Finset.sum_filter, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, Fin.init]
  have hlast : ¬(m + L - (j : ℕ) < m + 1) := by omega
  rw [ite_eq_right_iff.mpr fun h ↦ (hlast h).elim, add_zero, ← Finset.sum_sub_distrib]
  let idx : Fin m := ⟨m - L + (j : ℕ), by omega⟩
  have hterm :
      ∀ k : Fin m,
        (if (k : ℕ) + L - (j : ℕ) < m + 1 then
            (a j : ℤ) * (s (Fin.castSucc k) : ℤ) * 2 ^ ((k : ℕ) + L - (j : ℕ)) else 0) -
          (if (k : ℕ) + L - (j : ℕ) < m then
            (a j : ℤ) * (s (Fin.castSucc k) : ℤ) * 2 ^ ((k : ℕ) + L - (j : ℕ)) else 0) =
          if k = idx then (a j : ℤ) * (s ⟨m - L + (j : ℕ), by omega⟩ : ℤ) * 2 ^ m else 0 := by
    intro k
    by_cases hlt : (k : ℕ) + L - (j : ℕ) < m
    · have hlt1 : (k : ℕ) + L - (j : ℕ) < m + 1 := Nat.lt_succ_of_lt hlt
      have hne : k ≠ idx := fun heq ↦ by
        have hv : (k : ℕ) = m - L + (j : ℕ) := congrArg Fin.val heq
        omega
      simp only [hlt, hlt1, hne, ↓reduceIte, sub_self]
    · by_cases heq : k = idx
      · subst heq
        have hexp : (idx : ℕ) + L - (j : ℕ) = m := by dsimp only [idx]; omega
        have hcast : Fin.castSucc idx = ⟨m - L + (j : ℕ), by omega⟩ := rfl
        rw [hexp, hcast]
        simp
      · have hne_val : (k : ℕ) ≠ m - L + (j : ℕ) := fun hv ↦ heq (Fin.ext hv)
        have hnot1 : ¬((k : ℕ) + L - (j : ℕ) < m + 1) := by omega
        simp only [hlt, hnot1, heq, ↓reduceIte, sub_self]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
  simp

private lemma fcsrConnectionNum_step {L m : ℕ} (hm : L ≤ m) (a : Fin L → Fin 2) (z : ℕ → ℤ)
    (s : Fin (m + 1) → Fin 2) :
    fcsrConnectionNum a z s = fcsrConnectionNum a z (Fin.init s) := by
  simp only [fcsrConnectionNum_def, Finset.sum_filter, Fin.sum_univ_castSucc, Fin.val_castSucc,
    Fin.val_last, Fin.init]
  have h1 : ∀ j : Fin L, ¬(m < (j : ℕ)) := fun j ↦ by omega
  have h2 : ¬(m < L) := by omega
  simp [h1, h2]

private lemma fcsrConnectionNum_prefixSeq_eq_of_le {L M : ℕ} (hLM : L ≤ M)
    (a : Fin L → Fin 2) (z : ℕ → ℤ) (S : ℕ → Fin 2) :
    fcsrConnectionNum a z (prefixSeq S M) = fcsrConnectionNum a z (prefixSeq S L) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hLM
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Nat.add_succ, fcsrConnectionNum_step (Nat.le_add_right L d), init_prefixSeq,
      ih (Nat.le_add_right L d)]

private lemma fcsrTruncProd_sub_dyadicEval_eq_of_ge {L d : ℕ} (a : Fin L → Fin 2) (z : ℕ → ℤ) :
    ∀ (s : Fin (L + d) → Fin 2), IsFCSRGenerated a z s →
      fcsrTruncProd a s - dyadicEval s = fcsrConnectionNum a z s + z d * 2 ^ (L + d) := by
  induction d with
  | zero =>
    intro s _
    simp only [Nat.add_zero, fcsrTruncProd, dyadicEval_def, fcsrConnectionNum_def]
    have hfilt1 : ∀ j : Fin L,
        Finset.univ.filter (fun k : Fin L ↦ (k : ℕ) + L - (j : ℕ) < L) =
          Finset.univ.filter (fun k : Fin L ↦ (k : ℕ) < (j : ℕ)) := fun j ↦ by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hfilt2 : Finset.univ.filter (fun m : Fin L ↦ (m : ℕ) < L) = Finset.univ := by
      ext m; simp
    simp only [hfilt1, hfilt2]; ring
  | succ d ih =>
    intro s hs
    have hinit_eq := ih (Fin.init s) hs.init
    have hstep := fcsrTruncProd_step (Nat.le_add_right L d) a s
    have hnum := fcsrConnectionNum_step (Nat.le_add_right L d) a z s
    have hdyadic : dyadicEval s =
        dyadicEval (Fin.init s) + (s (Fin.last (L + d)) : ℤ) * 2 ^ (L + d) :=
      dyadicEval_castSucc s
    have hrec := hs d (by omega)
    have hlast_eq : s (Fin.last (L + d)) = s ⟨d + L, by omega⟩ :=
      congrArg s (Fin.ext (by simp [Nat.add_comm]))
    have hsum_eq :
        (∑ j : Fin L, (a j : ℤ) * (s ⟨L + d - L + (j : ℕ), by omega⟩ : ℤ)) =
          ∑ j : Fin L, (a j : ℤ) * (s ⟨d + (j : ℕ), by omega⟩ : ℤ) :=
      Finset.sum_congr rfl fun j _ ↦
        congrArg ((a j : ℤ) * ·) (congrArg (fun x : Fin 2 ↦ (x : ℤ))
          (congrArg s (Fin.ext (by dsimp; omega))))
    rw [hsum_eq] at hstep
    rw [hnum, hdyadic, hlast_eq]
    have hrec' :
        (∑ j : Fin L, (a j : ℤ) * (s ⟨d + (j : ℕ), by omega⟩ : ℤ)) -
            (s ⟨d + L, by omega⟩ : ℤ) = 2 * z (d + 1) - z d := by linarith
    have hexp : (2 : ℤ) ^ (L + (d + 1)) = (2 : ℤ) ^ (L + d) * 2 := by
      rw [Nat.add_succ, pow_succ]
    calc
      fcsrTruncProd a s - (dyadicEval (Fin.init s) + (s ⟨d + L, by omega⟩ : ℤ) * 2 ^ (L + d))
        = (fcsrTruncProd a (Fin.init s) - dyadicEval (Fin.init s)) +
            ((fcsrTruncProd a s - fcsrTruncProd a (Fin.init s)) -
              (s ⟨d + L, by omega⟩ : ℤ) * 2 ^ (L + d)) := by ring
      _ = (fcsrConnectionNum a z (Fin.init s) + z d * 2 ^ (L + d)) +
            ((∑ j : Fin L, (a j : ℤ) * (s ⟨d + (j : ℕ), by omega⟩ : ℤ)) -
              (s ⟨d + L, by omega⟩ : ℤ)) * 2 ^ (L + d) := by rw [hinit_eq, hstep]; ring
      _ = fcsrConnectionNum a z (Fin.init s) + z (d + 1) * 2 ^ (L + (d + 1)) := by
          rw [hrec', hexp]; ring

/-- If `s : Fin N → Fin 2` satisfies `IsFCSRGenerated a z s`, then its connection integer and
connection numerator satisfy $q_0 \cdot \mathrm{dyadicEval}(s) \equiv f_0 \pmod{2^N}$. -/
theorem IsFCSRGenerated.connectionInt_mul_dyadicEval_modEq {L N : ℕ} {a : Fin L → Fin 2}
    {z : ℕ → ℤ} {s : Fin N → Fin 2} (h : IsFCSRGenerated a z s) :
    fcsrConnectionInt a * dyadicEval s ≡ fcsrConnectionNum a z s [ZMOD (2 : ℤ) ^ N] := by
  refine (fcsrConnectionInt_mul_dyadicEval_modEq_trunc a s).trans ?_
  by_cases hNL : N ≤ L
  · rw [Int.modEq_iff_dvd]
    have hfilt2 : Finset.univ.filter (fun m : Fin N ↦ (m : ℕ) < L) = Finset.univ := by
      ext m; simp [lt_of_lt_of_le m.isLt hNL]
    rw [fcsrConnectionNum_def, hfilt2, ← dyadicEval_def, fcsrTruncProd]
    have hsplit :
        ∀ j : Fin L,
          (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < (j : ℕ)),
              (a j : ℤ) * (s k : ℤ) * 2 ^ ((k : ℕ) + L - (j : ℕ))) =
            (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) + L - (j : ℕ) < N),
                (a j : ℤ) * (s k : ℤ) * 2 ^ ((k : ℕ) + L - (j : ℕ))) +
              (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦
                  (k : ℕ) < (j : ℕ) ∧ ¬((k : ℕ) + L - (j : ℕ) < N)),
                (a j : ℤ) * (s k : ℤ) * 2 ^ ((k : ℕ) + L - (j : ℕ))) := by
      intro j
      have hsub_eq :
          Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < (j : ℕ) ∧ (k : ℕ) + L - (j : ℕ) < N) =
            Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) + L - (j : ℕ) < N) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have := (Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < (j : ℕ)))
        (fun k : Fin N ↦ (k : ℕ) + L - (j : ℕ) < N)
        (fun k : Fin N ↦ (a j : ℤ) * (s k : ℤ) * 2 ^ ((k : ℕ) + L - (j : ℕ)))).symm
      simpa [Finset.filter_filter, hsub_eq] using this
    have hsub :
        (∑ j : Fin L, ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < (j : ℕ)),
            (a j : ℤ) * (s k : ℤ) * 2 ^ ((k : ℕ) + L - (j : ℕ))) - dyadicEval s - z 0 * 2 ^ L -
          ((∑ j : Fin L, ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) + L - (j : ℕ) < N),
              (a j : ℤ) * (s k : ℤ) * 2 ^ ((k : ℕ) + L - (j : ℕ))) - dyadicEval s) =
          (∑ j : Fin L,
            ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦
                (k : ℕ) < (j : ℕ) ∧ ¬((k : ℕ) + L - (j : ℕ) < N)),
              (a j : ℤ) * (s k : ℤ) * 2 ^ ((k : ℕ) + L - (j : ℕ))) - z 0 * 2 ^ L := by
      simp only [hsplit, Finset.sum_add_distrib]; ring
    rw [hsub]
    refine dvd_sub ?_ (dvd_mul_of_dvd_right (pow_dvd_pow 2 hNL) _)
    refine Finset.dvd_sum fun j _ ↦ Finset.dvd_sum fun k hk ↦ ?_
    have hkN : N ≤ (k : ℕ) + L - (j : ℕ) := by have := (Finset.mem_filter.mp hk).2.2; omega
    exact dvd_mul_of_dvd_right (pow_dvd_pow 2 hkN) _
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge hNL)
    rw [fcsrTruncProd_sub_dyadicEval_eq_of_ge a z s h, Int.modEq_iff_dvd]
    exact ⟨-(z d), by ring⟩

/-- Every FCSR-generated binary word `s` yields the explicit rational representation
`(|q₀|, Int.sign q₀ * f₀)` where `q₀ = fcsrConnectionInt a` and `f₀ = fcsrConnectionNum a z s`. -/
theorem IsFCSRGenerated.isRationalRep {L N : ℕ} {a : Fin L → Fin 2} {z : ℕ → ℤ}
    {s : Fin N → Fin 2} (h : IsFCSRGenerated a z s) :
    IsRationalRep s |fcsrConnectionInt a|
      (Int.sign (fcsrConnectionInt a) * fcsrConnectionNum a z s) := by
  set q₀ := fcsrConnectionInt a
  have hne : q₀ ≠ 0 := fcsrConnectionInt_ne_zero a
  have hodd_abs : Odd |q₀| := by
    rcases le_or_gt 0 q₀ with hge | hlt
    · rw [abs_of_nonneg hge]; exact odd_fcsrConnectionInt a
    · rw [abs_of_neg hlt]; exact (odd_fcsrConnectionInt a).neg
  refine ⟨abs_pos.mpr hne, hodd_abs, ?_⟩
  have hmul := h.connectionInt_mul_dyadicEval_modEq.mul_left (Int.sign q₀)
  rwa [← mul_assoc, sign_mul_self_eq_abs] at hmul

/-- If `s` is generated by an FCSR with connection taps `a`, there exists `f₀ : ℤ` such that
`fcsrConnectionInt a * dyadicEval s ≡ f₀ [ZMOD 2 ^ N]` and
`IsRationalRep s |fcsrConnectionInt a| (Int.sign (fcsrConnectionInt a) * f₀)`. -/
theorem IsFCSRGenerated.exists_modEq_and_isRationalRep {L N : ℕ} {a : Fin L → Fin 2}
    {z : ℕ → ℤ} {s : Fin N → Fin 2} (h : IsFCSRGenerated a z s) :
    ∃ f₀ : ℤ,
      fcsrConnectionInt a * dyadicEval s ≡ f₀ [ZMOD (2 : ℤ) ^ N] ∧
        IsRationalRep s |fcsrConnectionInt a| (Int.sign (fcsrConnectionInt a) * f₀) :=
  ⟨fcsrConnectionNum a z s, h.connectionInt_mul_dyadicEval_modEq, h.isRationalRep⟩

/-- Conversely, every rational representation `(q, f)` of `s : Fin N → Fin 2` with `q ≤ 2 ^ L`
arises from an FCSR recurrence `(a, z)` of length `L` generating `s` whose connection integer has
`|fcsrConnectionInt a| = q` and whose signed connection numerator is congruent to `f` modulo
`2 ^ N`, with exact equality whenever `L ≤ N`. -/
theorem exists_isFCSRGenerated_of_isRationalRep {N L : ℕ} {s : Fin N → Fin 2} {q f : ℤ}
    (hrep : IsRationalRep s q f) (hqL : q ≤ (2 : ℤ) ^ L) :
    ∃ (a : Fin L → Fin 2) (z : ℕ → ℤ),
      IsFCSRGenerated a z s ∧ |fcsrConnectionInt a| = q ∧
        Int.sign (fcsrConnectionInt a) * fcsrConnectionNum a z s ≡ f [ZMOD (2 : ℤ) ^ N] ∧
        (L ≤ N → Int.sign (fcsrConnectionInt a) * fcsrConnectionNum a z s = f) := by
  rcases hrep with ⟨hq_pos, hq_odd, hmod⟩
  by_cases hL0 : L = 0
  · subst hL0
    have hq1 : q = 1 := by simp only [pow_zero] at hqL; omega
    obtain ⟨c, hc⟩ : (2 : ℤ) ^ N ∣ f - dyadicEval s :=
      Int.modEq_iff_dvd.mp (by simpa [hq1] using hmod)
    let z : ℕ → ℤ := fun i ↦
      (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ i ≤ (k : ℕ)),
        (s k : ℤ) * 2 ^ ((k : ℕ) - i)) + (2 : ℤ) ^ (N - i) * c
    have hfcsr : IsFCSRGenerated (0 : Fin 0 → Fin 2) z s := fun i hi ↦ by
      simp only [Nat.add_zero] at hi ⊢
      simp only [Fintype.sum_empty, zero_add, z]
      have hpart := (Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter (fun k : Fin N ↦ i ≤ (k : ℕ)))
        (fun k : Fin N ↦ (k : ℕ) = i)
        (fun k : Fin N ↦ (s k : ℤ) * 2 ^ ((k : ℕ) - i))).symm
      have heq1 :
          Finset.univ.filter (fun k : Fin N ↦ i ≤ (k : ℕ) ∧ (k : ℕ) = i) = {⟨i, hi⟩} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; omega
      have heq2 :
          Finset.univ.filter (fun k : Fin N ↦ i ≤ (k : ℕ) ∧ ¬(k : ℕ) = i) =
            Finset.univ.filter (fun k : Fin N ↦ i + 1 ≤ (k : ℕ)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      simp only [Finset.filter_filter, heq1, heq2, Finset.sum_singleton, Nat.sub_self, pow_zero,
        mul_one] at hpart
      have htail :
          (∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ i + 1 ≤ (k : ℕ)),
              (s k : ℤ) * 2 ^ ((k : ℕ) - i)) =
            2 * ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ i + 1 ≤ (k : ℕ)),
              (s k : ℤ) * 2 ^ ((k : ℕ) - (i + 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 : i + 1 ≤ (k : ℕ) := (Finset.mem_filter.mp hk).2
        rw [show (k : ℕ) - i = ((k : ℕ) - (i + 1)) + 1 by omega, pow_succ]; ring
      have hpow_c : (2 : ℤ) ^ (N - i) * c = 2 * ((2 : ℤ) ^ (N - (i + 1)) * c) := by
        rw [show N - i = (N - (i + 1)) + 1 by omega, pow_succ]; ring
      linarith
    have hconn0 : fcsrConnectionInt (0 : Fin 0 → Fin 2) = -1 := by
      simp [fcsrConnectionInt_def]
    have hz0 : z 0 = f := by
      have hfilt0 : Finset.univ.filter (fun k : Fin N ↦ 0 ≤ (k : ℕ)) = Finset.univ := by
        ext k; simp
      have hsum0 : (∑ k : Fin N, (s k : ℤ) * 2 ^ (k : ℕ)) = dyadicEval s :=
        (dyadicEval_def s).symm
      dsimp only [z]
      simp only [hfilt0, Nat.sub_zero, hsum0]
      linarith
    have hnum0 :
        Int.sign (fcsrConnectionInt (0 : Fin 0 → Fin 2)) *
          fcsrConnectionNum (0 : Fin 0 → Fin 2) z s = f := by
      rw [hconn0, fcsrConnectionNum_def]
      simp [hz0]
    exact ⟨0, z, hfcsr, by rw [hconn0, hq1]; norm_num, by rw [hnum0], fun _ ↦ hnum0⟩
  · have hL_pos : 1 ≤ L := Nat.pos_of_ne_zero hL0
    rcases hq_odd with ⟨u, rfl⟩
    have _hu_nonneg : 0 ≤ u := by omega
    have hu_lt : u + 1 < (2 : ℤ) ^ L := by
      have hpow_even : (2 : ℤ) ^ L = 2 * (2 : ℤ) ^ (L - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hL_pos]
      have hpow_pos : (0 : ℤ) < (2 : ℤ) ^ (L - 1) := by positivity
      omega
    let r : Fin (2 ^ L) := ⟨(u + 1).toNat, by zify; omega⟩
    let b : Fin L → Fin 2 := (dyadicEvalEquiv L).symm r
    let a : Fin L → Fin 2 := fun j ↦ b (Fin.rev j)
    have hconn : fcsrConnectionInt a = 2 * u + 1 := by
      rw [fcsrConnectionInt_def]
      have hbij := Equiv.sum_comp Fin.revPerm (fun k : Fin L ↦ (b k : ℤ) * 2 ^ ((k : ℕ) + 1))
      simp only [Fin.revPerm_apply] at hbij
      have hsum : (∑ j : Fin L, (a j : ℤ) * 2 ^ (L - (j : ℕ))) = 2 * dyadicEval b := by
        calc
          (∑ j : Fin L, (a j : ℤ) * 2 ^ (L - (j : ℕ)))
            = ∑ j : Fin L, (b (Fin.rev j) : ℤ) * 2 ^ ((Fin.rev j : ℕ) + 1) :=
                Finset.sum_congr rfl fun j _ ↦ by congr 2; rw [Fin.val_rev]; omega
          _ = ∑ k : Fin L, (b k : ℤ) * 2 ^ ((k : ℕ) + 1) := hbij
          _ = 2 * dyadicEval b := by
                rw [dyadicEval_def, Finset.mul_sum]
                exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ]; ring
      have hb : dyadicEval b = u + 1 := by
        rw [dyadicEval_dyadicEvalEquiv_symm]; dsimp only [r]; omega
      rw [hsum, hb]; ring
    let sExt : ℕ → Fin 2 := fun k ↦ if hk : k < N then s ⟨k, hk⟩ else 0
    have hs_eq : prefixSeq sExt N = s := by ext k; simp [prefixSeq, sExt, k.isLt]
    let T : ℕ → ℤ := fun m ↦
      fcsrTruncProd a (prefixSeq sExt m) - dyadicEval (prefixSeq sExt m) - f
    have hdvd_T : ∀ m : ℕ, m ≤ N → (2 : ℤ) ^ m ∣ T m := by
      intro m hmN
      have hm1 := fcsrConnectionInt_mul_dyadicEval_modEq_trunc a (prefixSeq sExt m)
      have hm2 : fcsrConnectionInt a * dyadicEval (prefixSeq sExt m) ≡ f [ZMOD (2 : ℤ) ^ m] := by
        refine ((dyadicEval_prefixSeq_modEq hmN).symm.mul_left _).trans ?_
        rw [hconn, hs_eq]
        exact hmod.of_dvd (pow_dvd_pow 2 hmN)
      exact Int.modEq_iff_dvd.mp (hm2.symm.trans hm1)
    let z : ℕ → ℤ := fun i ↦ T (i + L) / (2 : ℤ) ^ (i + L)
    have hfcsr : IsFCSRGenerated a z s := fun i hi ↦ by
      dsimp only [z]
      obtain ⟨c₀, hc₀⟩ := hdvd_T (i + L) (Nat.le_of_lt hi)
      obtain ⟨c₁, hc₁⟩ := hdvd_T (i + L + 1) hi
      have hdiv₀ : T (i + L) / (2 : ℤ) ^ (i + L) = c₀ := by
        rw [hc₀, Int.mul_ediv_cancel_left _ (by positivity)]
      have hdiv₁ : T (i + L + 1) / (2 : ℤ) ^ (i + L + 1) = c₁ := by
        rw [hc₁, Int.mul_ediv_cancel_left _ (by positivity)]
      rw [show i + 1 + L = i + L + 1 by omega, hdiv₀, hdiv₁]
      have hstep := fcsrTruncProd_step (Nat.le_add_left L i) a (prefixSeq sExt (i + L + 1))
      rw [init_prefixSeq] at hstep
      have hsum :
          (∑ j : Fin L, (a j : ℤ) *
              (prefixSeq sExt (i + L + 1) ⟨i + L - L + (j : ℕ), by omega⟩ : ℤ)) =
            ∑ j : Fin L, (a j : ℤ) * (s ⟨i + (j : ℕ), by omega⟩ : ℤ) :=
        Finset.sum_congr rfl fun j _ ↦ by
          have hij : i + L - L + (j : ℕ) = i + (j : ℕ) := by omega
          simp only [prefixSeq_apply, sExt, hij, show i + (j : ℕ) < N by omega, ↓reduceDIte]
      rw [hsum] at hstep
      have hTdiff :
          T (i + L + 1) - T (i + L) =
            ((∑ j : Fin L, (a j : ℤ) * (s ⟨i + (j : ℕ), by omega⟩ : ℤ)) -
              (s ⟨i + L, hi⟩ : ℤ)) * 2 ^ (i + L) := by
        simp only [T, dyadicEval_prefixSeq_succ, sExt, hi, ↓reduceDIte]
        linarith
      rw [hc₁, hc₀, pow_succ] at hTdiff
      have hpow_ne : (2 : ℤ) ^ (i + L) ≠ 0 := by positivity
      have hcancel :
          2 * c₁ - c₀ =
            (∑ j : Fin L, (a j : ℤ) * (s ⟨i + (j : ℕ), by omega⟩ : ℤ)) -
              (s ⟨i + L, hi⟩ : ℤ) :=
        mul_right_cancel₀ hpow_ne (by linarith)
      linarith
    have habs : |fcsrConnectionInt a| = 2 * u + 1 := by
      rw [hconn, abs_of_pos hq_pos]
    have hmod_num :
        Int.sign (fcsrConnectionInt a) * fcsrConnectionNum a z s ≡ f [ZMOD (2 : ℤ) ^ N] := by
      have hrep_a := hfcsr.isRationalRep.2.2
      rw [habs] at hrep_a
      exact hrep_a.symm.trans hmod
    refine ⟨a, z, hfcsr, habs, hmod_num, fun hLN ↦ ?_⟩
    have hsign : Int.sign (fcsrConnectionInt a) = 1 := by
      rw [hconn, Int.sign_eq_one_of_pos hq_pos]
    rw [hsign, one_mul, ← hs_eq, fcsrConnectionNum_prefixSeq_eq_of_le hLN]
    have h0 :
        fcsrTruncProd a (prefixSeq sExt L) - dyadicEval (prefixSeq sExt L) =
          fcsrConnectionNum a z (prefixSeq sExt L) + z 0 * 2 ^ L := by
      simpa using fcsrTruncProd_sub_dyadicEval_eq_of_ge (d := 0) a z (prefixSeq sExt L)
        (fun _ hi ↦ by omega)
    obtain ⟨cL, hcL⟩ := hdvd_T L hLN
    have hz0 : z 0 * (2 : ℤ) ^ L = T L := by
      dsimp only [z]
      rw [Nat.zero_add, hcL, Int.mul_ediv_cancel_left _ (by positivity), mul_comm]
    dsimp only [T] at hz0
    linarith

/-- When `L ≤ N`, every rational representation `(q, f)` of `s : Fin N → Fin 2` with `q ≤ 2 ^ L`
arises with exact connection pair `(q, f)` from an FCSR recurrence of length `L` generating `s`. -/
theorem exists_isFCSRGenerated_of_isRationalRep_of_le {N L : ℕ} {s : Fin N → Fin 2} {q f : ℤ}
    (hrep : IsRationalRep s q f) (hqL : q ≤ (2 : ℤ) ^ L) (hLN : L ≤ N) :
    ∃ (a : Fin L → Fin 2) (z : ℕ → ℤ),
      IsFCSRGenerated a z s ∧ |fcsrConnectionInt a| = q ∧
        Int.sign (fcsrConnectionInt a) * fcsrConnectionNum a z s = f := by
  obtain ⟨a, z, hfcsr, habs, _, heq⟩ := exists_isFCSRGenerated_of_isRationalRep hrep hqL
  exact ⟨a, z, hfcsr, habs, heq hLN⟩

end ShiftRegisters

/-! ### Tian–Qi Bounds and Exact Complexity Evaluations -/

section TianQiBounds

/-- Symmetric-residue upper bound: for `1 ≤ N`, the rational complexity of every binary word
`s : Fin N → Fin 2` is at most `2 ^ (N - 1)`. -/
theorem rationalComplexity_le_two_pow_sub_one {N : ℕ} (hN : 1 ≤ N) (s : Fin N → Fin 2) :
    rationalComplexity s ≤ 2 ^ (N - 1) := by
  have hS0 := dyadicEval_nonneg s
  have hS1 := dyadicEval_lt_two_pow s
  have hpow : (2 : ℤ) ^ N = 2 * (2 : ℤ) ^ (N - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hN]
  have h1 : 1 ≤ 2 ^ (N - 1) := Nat.one_le_two_pow
  by_cases hhalf : dyadicEval s ≤ (2 : ℤ) ^ (N - 1)
  · refine (rationalComplexity_le_of_isRationalRep (isRationalRep_one_dyadicEval s)).trans ?_
    rw [rationalRepCost_apply]
    have h2 : (dyadicEval s).natAbs ≤ 2 ^ (N - 1) := by zify; rw [abs_of_nonneg hS0]; exact hhalf
    simpa [h1] using h2
  · push Not at hhalf
    let f : ℤ := dyadicEval s - (2 : ℤ) ^ N
    have hrep : IsRationalRep s 1 f :=
      ⟨by positivity, odd_one, by rw [one_mul, Int.modEq_iff_dvd]; exact ⟨-1, by simp [f]⟩⟩
    refine (rationalComplexity_le_of_isRationalRep hrep).trans ?_
    rw [rationalRepCost_apply]
    have hf_neg : f < 0 := sub_neg.mpr hS1
    have hf_bound : -f ≤ (2 : ℤ) ^ (N - 1) := by dsimp only [f]; linarith
    have h2 : f.natAbs ≤ 2 ^ (N - 1) := by zify; rw [abs_of_neg hf_neg]; exact hf_bound
    simpa [h1] using h2

/-- Symmetric-residue upper bound for $2$-adic complexity: for `1 ≤ N`, every binary word
`s : Fin N → Fin 2` satisfies `twoAdicComplexity s ≤ N - 1`. -/
theorem twoAdicComplexity_le_sub_one {N : ℕ} (hN : 1 ≤ N) (s : Fin N → Fin 2) :
    twoAdicComplexity s ≤ (N : ℝ) - 1 := by
  rw [twoAdicComplexity_def]
  have hle : (rationalComplexity s : ℝ) ≤ (2 : ℝ) ^ (N - 1) := by
    exact_mod_cast rationalComplexity_le_two_pow_sub_one hN s
  have hlog : Real.logb 2 (rationalComplexity s : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ (N - 1)) :=
    Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr (rationalComplexity_pos s)) hle
  have hrhs : Real.logb 2 ((2 : ℝ) ^ (N - 1)) = (N : ℝ) - 1 := by
    rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num), Nat.cast_sub hN]; simp
  linarith

private lemma exists_odd_mul_of_trailing {N k : ℕ} (hk : k < N) {s : Fin N → Fin 2}
    (hzero : ∀ i : Fin N, (i : ℕ) < k → s i = 0) (hone : s ⟨k, hk⟩ = 1) :
    ∃ m : ℤ, Odd m ∧ dyadicEval s = (2 : ℤ) ^ k * m := by
  rw [dyadicEval_def]
  have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N ↦ (i : ℕ) < k)
    (fun i : Fin N ↦ (s i : ℤ) * 2 ^ (i : ℕ))).symm
  have hsum_lt :
      (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k), (s i : ℤ) * 2 ^ (i : ℕ)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [hzero i (Finset.mem_filter.mp hi).2]; simp
  have hpart2 := (Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun i : Fin N ↦ ¬(i : ℕ) < k)) (fun i : Fin N ↦ (i : ℕ) = k)
    (fun i : Fin N ↦ (s i : ℤ) * 2 ^ (i : ℕ))).symm
  have heq_k :
      Finset.univ.filter (fun i : Fin N ↦ ¬(i : ℕ) < k ∧ (i : ℕ) = k) = {⟨k, hk⟩} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff]; omega
  have hgt_k :
      Finset.univ.filter (fun i : Fin N ↦ ¬(i : ℕ) < k ∧ ¬(i : ℕ) = k) =
        Finset.univ.filter (fun i : Fin N ↦ k + 1 ≤ (i : ℕ)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  simp only [Finset.filter_filter, heq_k, hgt_k, Finset.sum_singleton, hone] at hpart2
  let t : ℤ := ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ k + 1 ≤ (i : ℕ)),
    (s i : ℤ) * 2 ^ ((i : ℕ) - (k + 1))
  have htail :
      (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ k + 1 ≤ (i : ℕ)), (s i : ℤ) * 2 ^ (i : ℕ)) =
        (2 : ℤ) ^ k * (2 * t) := by
    simp only [t, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_ge : k + 1 ≤ (i : ℕ) := (Finset.mem_filter.mp hi).2
    conv_lhs => rw [show (i : ℕ) = k + 1 + ((i : ℕ) - (k + 1)) by omega, pow_add, pow_succ]
    ring
  exact ⟨2 * t + 1, ⟨t, rfl⟩, by rw [hpart, hsum_lt, zero_add, hpart2, htail]; simp; ring⟩

/-- If the first `k` bits of `s : Fin N → Fin 2` (`k < N`) are `0` and `s ⟨k, hk⟩ = 1`, then
`2 ^ k ≤ rationalComplexity s`. -/
theorem two_pow_le_rationalComplexity_of_trailing {N k : ℕ} (hk : k < N) {s : Fin N → Fin 2}
    (hzero : ∀ i : Fin N, (i : ℕ) < k → s i = 0) (hone : s ⟨k, hk⟩ = 1) :
    2 ^ k ≤ rationalComplexity s := by
  obtain ⟨m, hm_odd, hS⟩ := exists_odd_mul_of_trailing hk hzero hone
  obtain ⟨q, f, ⟨_, hq_odd, hmod⟩, hcost⟩ := exists_isMinRationalRep s
  have hmod_k1 : q * dyadicEval s ≡ f [ZMOD (2 : ℤ) ^ (k + 1)] :=
    hmod.of_dvd (pow_dvd_pow 2 hk)
  rw [hS] at hmod_k1
  obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.mp hmod_k1.symm
  have hdvd_f : (2 : ℤ) ^ k ∣ f := by
    refine ⟨q * m - 2 * c, ?_⟩
    calc
      f = q * ((2 : ℤ) ^ k * m) - (2 : ℤ) ^ (k + 1) * c := by linarith
      _ = (2 : ℤ) ^ k * (q * m - 2 * c) := by rw [pow_succ]; ring
  have hf_ne : f ≠ 0 := by
    intro hf0
    rw [hf0, sub_zero, pow_succ] at hc
    have hpow_ne : (2 : ℤ) ^ k ≠ 0 := by positivity
    have heven_qm : Even (q * m) := ⟨c, mul_left_cancel₀ hpow_ne (by linarith)⟩
    exact not_odd_and_even (hq_odd.mul hm_odd) heven_qm
  rcases hdvd_f with ⟨d, hd⟩
  have hd_abs : 1 ≤ d.natAbs := Int.natAbs_pos.mpr fun hd0 ↦ hf_ne (by simp [hd, hd0])
  have hf_abs : 2 ^ k ≤ f.natAbs := by
    rw [hd, Int.natAbs_mul, Int.natAbs_pow]
    simpa using Nat.mul_le_mul_left (2 ^ k) hd_abs
  rw [← hcost, rationalRepCost_apply]
  exact hf_abs.trans (le_max_right _ _)

/-- Exact rational complexity for words with `k` initial zeros: if `k < N`, `N ≤ 2 * k`,
`s i = 0` for `i < k`, and `s ⟨k, hk⟩ = 1`, then `rationalComplexity s = 2 ^ k`. -/
theorem rationalComplexity_eq_two_pow_of_trailing {N k : ℕ} (hk : k < N) (hNk : N ≤ 2 * k)
    {s : Fin N → Fin 2} (hzero : ∀ i : Fin N, (i : ℕ) < k → s i = 0) (hone : s ⟨k, hk⟩ = 1) :
    rationalComplexity s = 2 ^ k := by
  refine le_antisymm ?_ (two_pow_le_rationalComplexity_of_trailing hk hzero hone)
  obtain ⟨m, hm_odd, hS⟩ := exists_odd_mul_of_trailing hk hzero hone
  rcases isCoprime_two_pow_of_odd hm_odd (N - k) with ⟨u, v, huv⟩
  have hpow_pos : (0 : ℤ) < (2 : ℤ) ^ (N - k) := by positivity
  let q : ℤ := u % (2 : ℤ) ^ (N - k)
  have hq0 : 0 ≤ q := Int.emod_nonneg u hpow_pos.ne'
  have hq_lt : q < (2 : ℤ) ^ (N - k) := Int.emod_lt_of_pos u hpow_pos
  have hqm_mod : q * m ≡ 1 [ZMOD (2 : ℤ) ^ (N - k)] :=
    ((Int.mod_modEq u ((2 : ℤ) ^ (N - k))).mul_right m).trans
      (Int.modEq_iff_dvd.mpr ⟨v, by linarith⟩)
  have hq_odd : Odd q := by
    have hmod2 : q * m ≡ 1 [ZMOD 2] := hqm_mod.of_dvd (dvd_pow_self 2 (by omega))
    rcases Int.even_or_odd q with ⟨t, hq_eq⟩ | ho
    · obtain ⟨w, hw⟩ := Int.modEq_iff_dvd.mp hmod2
      set tm : ℤ := t * m
      have htm : 1 - (tm + tm) = 2 * w := by dsimp [tm]; rw [hq_eq, add_mul] at hw; exact hw
      omega
    · exact ho
  have hq_pos : 0 < q := lt_of_le_of_ne hq0 (odd_ne_zero hq_odd).symm
  have hrep : IsRationalRep s q ((2 : ℤ) ^ k) := by
    refine ⟨hq_pos, hq_odd, ?_⟩
    rw [hS, Int.modEq_iff_dvd]
    obtain ⟨w, hw⟩ := Int.modEq_iff_dvd.mp hqm_mod
    have hexp : (2 : ℤ) ^ N = (2 : ℤ) ^ k * (2 : ℤ) ^ (N - k) := by
      rw [← pow_add]; congr 1; omega
    exact ⟨w, by calc
      (2 : ℤ) ^ k - q * ((2 : ℤ) ^ k * m) = (2 : ℤ) ^ k * (1 - q * m) := by ring
      _ = (2 : ℤ) ^ k * ((2 : ℤ) ^ (N - k) * w) := by rw [hw]
      _ = (2 : ℤ) ^ N * w := by rw [hexp]; ring⟩
  refine (rationalComplexity_le_of_isRationalRep hrep).trans ?_
  rw [rationalRepCost_apply]
  have hpow_le : (2 : ℤ) ^ (N - k) ≤ (2 : ℤ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
  have hq_abs : q.natAbs ≤ 2 ^ k := by
    zify; rw [abs_of_nonneg hq0]; exact le_of_lt (lt_of_lt_of_le hq_lt hpow_le)
  have hf_abs : ((2 : ℤ) ^ k).natAbs = 2 ^ k := by simp
  rw [hf_abs]
  exact max_le hq_abs le_rfl

/-- Exact $2$-adic complexity for words with `k` initial zeros: if `k < N`, `N ≤ 2 * k`,
`s i = 0` for `i < k`, and `s ⟨k, hk⟩ = 1`, then `twoAdicComplexity s = k`. -/
theorem twoAdicComplexity_eq_natCast_of_trailing {N k : ℕ} (hk : k < N) (hNk : N ≤ 2 * k)
    {s : Fin N → Fin 2} (hzero : ∀ i : Fin N, (i : ℕ) < k → s i = 0) (hone : s ⟨k, hk⟩ = 1) :
    twoAdicComplexity s = (k : ℝ) := by
  rw [twoAdicComplexity_def, rationalComplexity_eq_two_pow_of_trailing hk hNk hzero hone]
  simp [← Real.rpow_natCast, Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)]

@[simp]
theorem rationalComplexity_len_zero (s : Fin 0 → Fin 2) : rationalComplexity s = 1 :=
  le_antisymm
    (by simpa using rationalComplexity_le_of_isRationalRep (isRationalRep_one_dyadicEval s))
    (one_le_rationalComplexity s)

@[simp]
theorem twoAdicComplexity_len_zero (s : Fin 0 → Fin 2) : twoAdicComplexity s = 0 := by
  simp [twoAdicComplexity_def]

@[simp]
theorem rationalComplexity_zero_seq {N : ℕ} : rationalComplexity (0 : Fin N → Fin 2) = 1 := by
  refine le_antisymm ?_ (one_le_rationalComplexity _)
  simpa using rationalComplexity_le_of_isRationalRep
    (isRationalRep_one_dyadicEval (0 : Fin N → Fin 2))

@[simp]
theorem twoAdicComplexity_zero_seq {N : ℕ} : twoAdicComplexity (0 : Fin N → Fin 2) = 0 := by
  simp [twoAdicComplexity_def]

@[simp]
theorem rationalComplexity_all_ones {N : ℕ} :
    rationalComplexity (fun _ : Fin N ↦ (1 : Fin 2)) = 1 := by
  refine le_antisymm ?_ (one_le_rationalComplexity _)
  have hrep : IsRationalRep (fun _ : Fin N ↦ (1 : Fin 2)) 1 (-1) :=
    ⟨by positivity, odd_one, by
      rw [one_mul, dyadicEval_all_ones, Int.modEq_iff_dvd]
      exact ⟨-1, by ring⟩⟩
  simpa using rationalComplexity_le_of_isRationalRep hrep

@[simp]
theorem twoAdicComplexity_all_ones {N : ℕ} :
    twoAdicComplexity (fun _ : Fin N ↦ (1 : Fin 2)) = 0 := by simp [twoAdicComplexity_def]

@[simp]
theorem rationalComplexity_len_one (s : Fin 1 → Fin 2) : rationalComplexity s = 1 :=
  le_antisymm (rationalComplexity_le_two_pow_sub_one le_rfl s) (one_le_rationalComplexity s)

@[simp]
theorem twoAdicComplexity_len_one (s : Fin 1 → Fin 2) : twoAdicComplexity s = 0 := by
  simp [twoAdicComplexity_def]

end TianQiBounds

/-! ### Goresky–Klapper One-Step Rational Complexity Growth Bound -/

section OneStepGrowth

private lemma exists_abs_add_two_mul_le (A : ℤ) {B : ℤ} (hB : 0 < B) :
    ∃ k : ℤ, |A + 2 * B * k| ≤ B := by
  have h2B : 0 < 2 * B := by omega
  let q : ℤ := (A + B) / (2 * B)
  let r : ℤ := (A + B) % (2 * B)
  have hdiv : 2 * B * q + r = A + B := Int.mul_ediv_add_emod (A + B) (2 * B)
  have h0 : 0 ≤ r := Int.emod_nonneg (A + B) h2B.ne'
  have h1 : r < 2 * B := Int.emod_lt_of_pos (A + B) h2B
  refine ⟨-q, abs_le.mpr ?_⟩
  have heq : A + 2 * B * -q = r - B := by linarith
  rw [heq]; omega

private lemma exists_abs_add_two_mul_le_abs (A : ℤ) {B : ℤ} (hB : B ≠ 0) :
    ∃ k : ℤ, |A + 2 * B * k| ≤ |B| := by
  rcases lt_or_gt_of_ne hB with hneg | hpos
  · obtain ⟨k, hk⟩ := exists_abs_add_two_mul_le A (show 0 < -B by omega)
    exact ⟨-k, by rw [abs_of_neg hneg]; convert hk using 2; ring⟩
  · obtain ⟨k, hk⟩ := exists_abs_add_two_mul_le A hpos
    exact ⟨k, by rwa [abs_of_pos hpos]⟩

private lemma isRationalRep_snoc_bezout {M : ℕ} (hM : 1 ≤ M) {s : Fin M → Fin 2} {a : Fin 2}
    {q f q₀ f₀ m : ℤ} (hq_odd : Odd q) (hbez : q * f₀ - f * q₀ = 1)
    (ht : q * dyadicEval (Fin.snoc s a) - f = (2 : ℤ) ^ M * (2 * m + 1)) (k : ℤ) :
    let q' := (2 : ℤ) ^ M * q₀ + (2 * k + 1) * q
    let f' := (2 : ℤ) ^ M * f₀ + (2 * k + 1) * f
    Odd q' ∧ IsRationalRep (Fin.snoc s a) |q'| (Int.sign q' * f') := by
  intro q' f'
  have hq'_odd : Odd q' := by
    rcases hq_odd with ⟨u, hu⟩
    have hpow_even : (2 : ℤ) ^ M = 2 * (2 : ℤ) ^ (M - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hM]
    exact ⟨(2 : ℤ) ^ (M - 1) * q₀ + k * (2 * u + 1) + u, by simp only [q', hu, hpow_even]; ring⟩
  refine ⟨hq'_odd, ?_⟩
  have hne : q' ≠ 0 := odd_ne_zero hq'_odd
  have hodd_abs : Odd |q'| := by
    rcases le_or_gt 0 q' with hge | hlt
    · rwa [abs_of_nonneg hge]
    · rw [abs_of_neg hlt]; exact hq'_odd.neg
  refine ⟨abs_pos.mpr hne, hodd_abs, ?_⟩
  have hdet : q * f' - f * q' = (2 : ℤ) ^ M := by
    calc
      q * f' - f * q' = (2 : ℤ) ^ M * (q * f₀ - f * q₀) := by simp only [q', f']; ring
      _ = (2 : ℤ) ^ M := by rw [hbez, mul_one]
  have hmul_mod : q * (q' * dyadicEval (Fin.snoc s a)) ≡ q * f' [ZMOD (2 : ℤ) ^ (M + 1)] := by
    rw [Int.modEq_iff_dvd]
    rcases hq'_odd with ⟨w, hw⟩
    refine ⟨-(m * q' + w), ?_⟩
    rw [pow_succ]
    have hS1_eq : q * dyadicEval (Fin.snoc s a) = f + (2 : ℤ) ^ M * (2 * m + 1) := by linarith
    calc
      q * f' - q * (q' * dyadicEval (Fin.snoc s a))
        = q * f' - q' * (q * dyadicEval (Fin.snoc s a)) := by ring
      _ = (q * f' - f * q') - q' * (2 : ℤ) ^ M * (2 * m + 1) := by rw [hS1_eq]; ring
      _ = (2 : ℤ) ^ M - (2 * w + 1) * (2 : ℤ) ^ M * (2 * m + 1) := by rw [hdet, hw]
      _ = (2 : ℤ) ^ M * 2 * -(m * q' + w) := by rw [hw]; ring
  have hsign := (modEq_of_mul_left_cancel_of_odd hq_odd hmul_mod).mul_left (Int.sign q')
  rwa [← mul_assoc, sign_mul_self_eq_abs] at hsign

/-- Multiplicative form of the one-step rational complexity growth bound: for `1 ≤ M`,
`s : Fin M → Fin 2`, and `a : Fin 2`,
`rationalComplexity (Fin.snoc s a) * rationalComplexity s ≤ rationalComplexity s ^ 2 + 2 ^ M`. -/
theorem rationalComplexity_snoc_mul_le {M : ℕ} (hM : 1 ≤ M) (s : Fin M → Fin 2) (a : Fin 2) :
    rationalComplexity (Fin.snoc s a) * rationalComplexity s ≤
      rationalComplexity s ^ 2 + 2 ^ M := by
  obtain ⟨q, f, hmin⟩ := exists_isMinRationalRep s
  have hq_pos : 0 < q := hmin.1.1
  have hq_odd : Odd q := hmin.1.2.1
  have hcost : rationalRepCost q f = rationalComplexity s := hmin.2
  set L : ℕ := rationalComplexity s
  have hdvd_M : (2 : ℤ) ^ M ∣ q * dyadicEval (Fin.snoc s a) - f := by
    obtain ⟨u, hu⟩ := Int.modEq_iff_dvd.mp hmin.1.2.2.symm
    exact ⟨u + q * (a : ℤ), by simp only [dyadicEval_snoc]; linarith⟩
  rcases hdvd_M with ⟨t, ht⟩
  rcases Int.even_or_odd t with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hrep₁ : IsRationalRep (Fin.snoc s a) q f :=
      ⟨hq_pos, hq_odd, Int.modEq_iff_dvd.mpr ⟨-m, by rw [pow_succ]; linarith⟩⟩
    have hle := hcost ▸ rationalComplexity_le_of_isRationalRep hrep₁
    calc
      rationalComplexity (Fin.snoc s a) * L ≤ L * L := Nat.mul_le_mul_right L hle
      _ = L ^ 2 := (sq L).symm
      _ ≤ L ^ 2 + 2 ^ M := Nat.le_add_right _ _
  · rcases hmin.isCoprime with ⟨f₀, b₀, hbez₀⟩
    let q₀ : ℤ := -b₀
    have hbez : q * f₀ - f * q₀ = 1 := by simp only [q₀]; linarith
    let q' : ℤ → ℤ := fun k ↦ (2 : ℤ) ^ M * q₀ + (2 * k + 1) * q
    let f' : ℤ → ℤ := fun k ↦ (2 : ℤ) ^ M * f₀ + (2 * k + 1) * f
    have hbez_rep := isRationalRep_snoc_bezout hM hq_odd hbez ht
    have hL_int : (L : ℤ) = max q |f| := by
      rw [← hcost, natCast_rationalRepCost_of_nonneg hq_pos.le]
    have hpow_pos : (0 : ℤ) < (2 : ℤ) ^ M := by positivity
    have hfinish :
        ∀ k : ℤ, |q' k| * (L : ℤ) ≤ (L : ℤ) ^ 2 + (2 : ℤ) ^ M →
          |f' k| * (L : ℤ) ≤ (L : ℤ) ^ 2 + (2 : ℤ) ^ M →
          rationalComplexity (Fin.snoc s a) * L ≤ L ^ 2 + 2 ^ M := by
      intro k hqk_mul hfk_mul
      obtain ⟨hq'_odd, hrep_k⟩ := hbez_rep k
      have hcost_k :
          (rationalRepCost |q' k| (Int.sign (q' k) * f' k) : ℤ) = max |q' k| |f' k| := by
        rw [rationalRepCost_apply, Int.natAbs_abs,
          natAbs_sign_mul_of_ne_zero (odd_ne_zero hq'_odd)]
        simp
      have hmax_mul :
          (rationalRepCost |q' k| (Int.sign (q' k) * f' k) : ℤ) * (L : ℤ) ≤
            (L : ℤ) ^ 2 + (2 : ℤ) ^ M := by
        rw [hcost_k]
        rcases le_total |q' k| |f' k| with hle | hle
        · rwa [max_eq_right hle]
        · rwa [max_eq_left hle]
      exact (Nat.mul_le_mul_right L (rationalComplexity_le_of_isRationalRep hrep_k)).trans
        (by exact_mod_cast hmax_mul)
    by_cases hfq : |f| ≤ q
    · have hLq : (L : ℤ) = q := by rw [hL_int, max_eq_left hfq]
      obtain ⟨k, hk⟩ := exists_abs_add_two_mul_le ((2 : ℤ) ^ M * q₀ + q) hq_pos
      have hqk : |q' k| ≤ (L : ℤ) := by rw [hLq]; convert hk using 2; simp only [q']; ring
      have hdet : q * f' k = (2 : ℤ) ^ M + f * q' k := by
        calc
          q * f' k = f * q' k + (2 : ℤ) ^ M * (q * f₀ - f * q₀) := by simp only [q', f']; ring
          _ = (2 : ℤ) ^ M + f * q' k := by rw [hbez]; ring
      refine hfinish k (by nlinarith) ?_
      have h1 : |q * f' k| = (L : ℤ) * |f' k| := by rw [abs_mul, abs_of_pos hq_pos, hLq]
      have h2 : |(2 : ℤ) ^ M + f * q' k| ≤ (2 : ℤ) ^ M + |f| * |q' k| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_of_pos hpow_pos, abs_mul]
      have h3 : |f| * |q' k| ≤ (L : ℤ) * (L : ℤ) :=
        mul_le_mul (hfq.trans_eq hLq.symm) hqk (abs_nonneg _) (by positivity)
      rw [hdet] at h1; nlinarith
    · push Not at hfq
      have hLf : (L : ℤ) = |f| := by rw [hL_int, max_eq_right hfq.le]
      have hf_ne : f ≠ 0 := fun hf0 ↦ by rw [hf0, abs_zero] at hfq; linarith
      obtain ⟨k, hk⟩ := exists_abs_add_two_mul_le_abs ((2 : ℤ) ^ M * f₀ + f) hf_ne
      have hfk : |f' k| ≤ (L : ℤ) := by rw [hLf]; convert hk using 2; simp only [f']; ring
      have hdet : f * q' k = q * f' k + -(2 : ℤ) ^ M := by
        calc
          f * q' k = q * f' k - (2 : ℤ) ^ M * (q * f₀ - f * q₀) := by simp only [q', f']; ring
          _ = q * f' k + -(2 : ℤ) ^ M := by rw [hbez]; ring
      refine hfinish k ?_ (by nlinarith)
      have h1 : |f * q' k| = (L : ℤ) * |q' k| := by rw [abs_mul, hLf]
      have h2 : |q * f' k + -(2 : ℤ) ^ M| ≤ q * |f' k| + (2 : ℤ) ^ M := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_pos hq_pos, abs_neg, abs_of_pos hpow_pos]
      have h3 : q * |f' k| ≤ (L : ℤ) * (L : ℤ) :=
        mul_le_mul (hfq.le.trans_eq hLf.symm) hfk (abs_nonneg _) (by positivity)
      rw [hdet] at h1; nlinarith

/-- One-step rational complexity growth bound upon appending a single bit: for `1 ≤ M`,
`s : Fin M → Fin 2`, and `a : Fin 2`,
$\Lambda(\mathrm{snoc}\;s\;a) \le \Lambda(s) + 2^M / \Lambda(s)$. -/
theorem rationalComplexity_snoc_le {M : ℕ} (hM : 1 ≤ M) (s : Fin M → Fin 2) (a : Fin 2) :
    (rationalComplexity (Fin.snoc s a) : ℝ) ≤
      (rationalComplexity s : ℝ) + (2 : ℝ) ^ M / (rationalComplexity s : ℝ) := by
  have hL_pos : (0 : ℝ) < (rationalComplexity s : ℝ) :=
    Nat.cast_pos.mpr (rationalComplexity_pos s)
  have hmul :
      (rationalComplexity (Fin.snoc s a) : ℝ) * (rationalComplexity s : ℝ) ≤
        (rationalComplexity s : ℝ) ^ 2 + (2 : ℝ) ^ M := by
    exact_mod_cast rationalComplexity_snoc_mul_le hM s a
  have hdiv := div_le_div_of_nonneg_right hmul hL_pos.le
  have h1 :
      (rationalComplexity (Fin.snoc s a) : ℝ) * (rationalComplexity s : ℝ) /
          (rationalComplexity s : ℝ) =
        (rationalComplexity (Fin.snoc s a) : ℝ) :=
    mul_div_cancel_right₀ _ hL_pos.ne'
  have h2 :
      ((rationalComplexity s : ℝ) ^ 2 + (2 : ℝ) ^ M) / (rationalComplexity s : ℝ) =
        (rationalComplexity s : ℝ) + (2 : ℝ) ^ M / (rationalComplexity s : ℝ) := by
    rw [add_div, sq, mul_div_cancel_right₀ _ hL_pos.ne']
  linarith

/-- One-step rational complexity growth bound relative to `Fin.init s` for `1 ≤ N`. -/
theorem rationalComplexity_le_init_add_div {N : ℕ} (hN : 1 ≤ N) (s : Fin (N + 1) → Fin 2) :
    (rationalComplexity s : ℝ) ≤
      (rationalComplexity (Fin.init s) : ℝ) +
        (2 : ℝ) ^ N / (rationalComplexity (Fin.init s) : ℝ) := by
  conv_lhs => rw [← Fin.snoc_init_self s]
  exact rationalComplexity_snoc_le hN (Fin.init s) (s (Fin.last N))

/-- One-step rational complexity growth bound along an infinite binary sequence `S : ℕ → Fin 2` for
`2 ≤ N`. -/
theorem rationalComplexity_prefixSeq_le_add_div {S : ℕ → Fin 2} {N : ℕ} (hN : 2 ≤ N) :
    (rationalComplexity (prefixSeq S N) : ℝ) ≤
      (rationalComplexity (prefixSeq S (N - 1)) : ℝ) +
        (2 : ℝ) ^ (N - 1) / (rationalComplexity (prefixSeq S (N - 1)) : ℝ) := by
  obtain ⟨M, rfl⟩ : ∃ M : ℕ, N = M + 1 := ⟨N - 1, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
  simp only [Nat.add_sub_cancel]
  rw [prefixSeq_succ]
  exact rationalComplexity_snoc_le (by omega) (prefixSeq S M) (S M)

end OneStepGrowth

end PaperLib.InformationTheory
