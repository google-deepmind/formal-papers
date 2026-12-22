module

public import PaperLib.InformationTheory.Coding.SupportDesign
public import TauCeti.InformationTheory.Coding.Puncture.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Derivative
import TauCeti.InformationTheory.Coding.MacWilliams.Basic

/-!
# The Assmus–Mattson Theorem for Linear Codes

This module formalizes the $q$-ary Assmus–Mattson theorem for linear codes over finite fields under
standard Lean axioms via punctured primal codes, shortened dual codes, and the MacWilliams identity:

1. **The Assmus–Mattson weight bound and scalar multiplicity**: `Submodule.assmusMattsonBound`,
   monotonicity of $w \mapsto w - \lfloor (w + q - 2) / (q - 1) \rfloor$ for $q \ge 2$,
   `Submodule.isGreatest_assmusMattsonBound`, `Submodule.exists_smul_eq_of_hammingSupport_eq`,
   `Submodule.exists_smul_eq_of_hammingSupport_eq_of_lt_hammingMinDist`, and
   `Submodule.card_mul_card_filter_disjoint_supportBlocks`.
2. **Shortened dual and punctured primal weight constancy**: `Submodule.finrank_shorten_compl_eq`,
   `Submodule.weightDistribution_puncture_compl_eq_zero`, sparse polynomial vanishing under
   $(1 - X)^s$-divisibility in $\mathbb{Q}[X]$, and
   `Submodule.weightDistribution_shorten_and_puncture_compl_eq`.
3. **Dual and primal Assmus–Mattson $t$-designs**: `Submodule.assmus_mattson_of_weight_bound`,
   `Submodule.assmus_mattson_dual_complBlocks`, `Submodule.assmus_mattson_dual` (under $t \le i$),
   `Submodule.assmus_mattson_euclideanDual_of_weight_bound`, and `Submodule.assmus_mattson_primal`.
4. **Binary $[6, 1, 6]_2$ repetition-code witnesses**: primal $6$-design and $3$-design checks at
   weight $6$, and sharpness of $t \le i$ in `Submodule.assmus_mattson_dual` at $t = 3, i = 2$.

## Main declarations

* `Submodule.assmusMattsonBound`, `Submodule.assmusMattsonBound_def`,
  `Submodule.assmusMattsonBound_le_card`, `Submodule.isGreatest_assmusMattsonBound`,
  `Submodule.sub_div_lt_hammingMinDist_of_le_assmusMattsonBound`.
* `Submodule.exists_smul_eq_of_hammingSupport_eq`,
  `Submodule.exists_smul_eq_of_hammingSupport_eq_of_lt_hammingMinDist`,
  `Submodule.card_mul_card_filter_disjoint_supportBlocks`.
* `Submodule.finrank_shorten_compl_eq`, `Submodule.weightDistribution_puncture_compl_eq_zero`,
  `Submodule.weightDistribution_shorten_and_puncture_compl_eq`.
* `Submodule.assmus_mattson_of_weight_bound`, `Submodule.assmus_mattson_dual_complBlocks`,
  `Submodule.assmus_mattson_dual`, `Submodule.assmus_mattson_euclideanDual_of_weight_bound`,
  `Submodule.assmus_mattson_primal`.
* `PaperLib.assmus_mattson_primal_repetition_fin_six_zmod_two`,
  `PaperLib.assmus_mattson_dual_sharpness_fin_six_zmod_two`.

## References

* E. F. Assmus, Jr. and H. F. Mattson, Jr., *New 5-designs*, J. Combin. Theory **6** (1969),
  122–151, doi:10.1016/s0021-9800(69)80115-8.
* A. R. Calderbank, P. Delsarte, and N. J. A. Sloane, *A strengthening of the Assmus–Mattson
  theorem*, IEEE Trans. Inform. Theory **37** (1991), 1261–1268, doi:10.1109/18.133244.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University Press,
  2003, Section 8.4, Theorem 8.4.4, doi:10.1017/cbo9780511807077, ISBN 0-521-78280-5.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland,
  1977, ISBN 0-444-85193-3, Zbl 0369.94008.
* Cunsheng Ding, Zhonghua Sun, Qianqian Yan, *The Support Designs of Several Families of Lifted
  Linear Codes*, arXiv:2407.15104 (2024) (source licensed under CC BY 4.0).
-/

public section

open Finset Function
open scoped BigOperators

/-! ### 1. The Assmus–Mattson weight bound and equal-support scalar multiplicity -/

section BoundAndScalar

private lemma add_one_div_le_div_add_one {m : ℕ} (hm : 0 < m) (a : ℕ) :
    (a + 1) / m ≤ a / m + 1 := by
  suffices (a + 1) / m < a / m + 2 by omega
  rw [Nat.div_lt_iff_lt_mul hm]
  have hdiv := Nat.div_add_mod' a m
  have hmod := Nat.mod_lt a hm
  have hmul : (a / m + 2) * m = a / m * m + m + m := by ring
  omega

private lemma add_sub_two_div_le_and_sub_mono_step {q : ℕ} (hq : 2 ≤ q) :
    ∀ w : ℕ, (w + q - 2) / (q - 1) ≤ w ∧
      w - (w + q - 2) / (q - 1) ≤ (w + 1) - (w + 1 + q - 2) / (q - 1)
  | 0 => ⟨by rw [show 0 + q - 2 = q - 2 by omega, Nat.div_eq_of_lt (by omega)],
      by rw [Nat.zero_sub]; exact Nat.zero_le _⟩
  | w + 1 => by
    obtain ⟨hle, -⟩ := add_sub_two_div_le_and_sub_mono_step hq w
    have hstep₁ := (show w + 1 + q - 2 = (w + q - 2) + 1 by omega) ▸
      add_one_div_le_div_add_one (by omega : 0 < q - 1) (w + q - 2)
    have hstep₂ := (show w + 1 + 1 + q - 2 = (w + 1 + q - 2) + 1 by omega) ▸
      add_one_div_le_div_add_one (by omega : 0 < q - 1) (w + 1 + q - 2)
    omega

private lemma sub_add_sub_two_div_mono {q : ℕ} (hq : 2 ≤ q) :
    Monotone (fun w ↦ w - (w + q - 2) / (q - 1)) :=
  monotone_nat_of_le_succ fun w ↦ (add_sub_two_div_le_and_sub_mono_step hq w).2

private lemma sub_div_lt_iff_mul_lt {q k d : ℕ} (hq : 2 ≤ q) :
    k - (k + q - 2) / (q - 1) < d ↔ (q - 2) * k < (q - 1) * d := by
  let m := (k + q - 2) / (q - 1)
  have hm_le : m ≤ k := (add_sub_two_div_le_and_sub_mono_step hq k).1
  have hm_lower : m * (q - 1) ≤ k + q - 2 := Nat.div_mul_le_self _ _
  have hm_upper : k ≤ m * (q - 1) := by
    have hdiv := Nat.div_add_mod' (k + q - 2) (q - 1)
    have hmod := Nat.mod_lt (k + q - 2) (by omega : 0 < q - 1)
    dsimp only [m] at hdiv ⊢
    omega
  have hm_zero : (0 + q - 2) / (q - 1) = 0 := by
    rw [zero_add]; exact Nat.div_eq_of_lt (by omega)
  have hq1 : (q - 1) * k = (q - 2) * k + k := by
    zify [show 1 ≤ q by omega, show 2 ≤ q by omega]; ring
  constructor
  · intro hlt
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [hm_zero, Nat.zero_sub] at hlt
      simpa using Nat.mul_pos (by omega : 0 < q - 1) hlt
    · have hdm : k + 1 ≤ d + m := by omega
      have hmul : (q - 1) * (k + 1) ≤ (q - 1) * (d + m) := Nat.mul_le_mul_left (q - 1) hdm
      have hmul_rhs : (q - 1) * (d + m) = (q - 1) * d + m * (q - 1) := by ring
      have hmul_lhs : (q - 1) * (k + 1) = (q - 2) * k + k + (q - 1) := by
        rw [mul_add, mul_one, hq1]
      omega
  · intro hmul
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [hm_zero, Nat.zero_sub]
      by_contra hd0
      have hd_eq : d = 0 := by omega
      simp [hd_eq] at hmul
    · have hlt_mul : (q - 1) * k < (q - 1) * (d + m) := by
        have h1 : (q - 1) * k = (q - 2) * k + k := hq1
        have h2 : (q - 1) * (d + m) = (q - 1) * d + m * (q - 1) := by ring
        omega
      have hlt_k : k < d + m := Nat.lt_of_mul_lt_mul_left hlt_mul
      omega

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]

/-- The $q$-ary Assmus–Mattson weight bound $w_0(C)$ of a linear code `C : Submodule F (ι → F)`,
defined as the supremum of weights $w \le \lvert \iota\rvert$ satisfying
$w - \lfloor (w + \lvert F\rvert - 2) / (\lvert F\rvert - 1) \rfloor < d(C)$. -/
noncomputable def Submodule.assmusMattsonBound (C : Submodule F (ι → F)) : ℕ :=
  sSup {w : ℕ | w ≤ Fintype.card ι ∧
    w - (w + Fintype.card F - 2) / (Fintype.card F - 1) < (C : Set (ι → F)).hammingMinDist}

/-- Definitional expansion of `Submodule.assmusMattsonBound`. -/
theorem Submodule.assmusMattsonBound_def (C : Submodule F (ι → F)) :
    C.assmusMattsonBound = sSup {w : ℕ | w ≤ Fintype.card ι ∧
      w - (w + Fintype.card F - 2) / (Fintype.card F - 1) < (C : Set (ι → F)).hammingMinDist} := by
  rfl

/-- `Submodule.assmusMattsonBound` never exceeds the coordinate length `Fintype.card ι`. -/
theorem Submodule.assmusMattsonBound_le_card (C : Submodule F (ι → F)) :
    C.assmusMattsonBound ≤ Fintype.card ι := by
  rw [Submodule.assmusMattsonBound_def]
  exact csSup_le' fun _ hw ↦ hw.1

/-- When `1 ≤ (C : Set (ι → F)).hammingMinDist`, `C.assmusMattsonBound` is the greatest weight
`w ≤ Fintype.card ι` satisfying `w - (w + |F| - 2) / (|F| - 1) < d(C)`. -/
theorem Submodule.isGreatest_assmusMattsonBound (C : Submodule F (ι → F))
    (hd : 1 ≤ (C : Set (ι → F)).hammingMinDist) :
    IsGreatest {w : ℕ | w ≤ Fintype.card ι ∧
      w - (w + Fintype.card F - 2) / (Fintype.card F - 1) <
        (C : Set (ι → F)).hammingMinDist} C.assmusMattsonBound := by
  rw [Submodule.assmusMattsonBound_def]
  set S : Set ℕ := {w : ℕ | w ≤ Fintype.card ι ∧
    w - (w + Fintype.card F - 2) / (Fintype.card F - 1) < (C : Set (ι → F)).hammingMinDist}
  have hbdd : BddAbove S := ⟨Fintype.card ι, fun _ hw ↦ hw.1⟩
  exact ⟨Nat.sSup_mem ⟨0, Nat.zero_le _, by rw [Nat.zero_sub]; omega⟩ hbdd,
    fun _ hw ↦ le_csSup hbdd hw⟩

/-- Monotonicity consequence for `Submodule.assmusMattsonBound`: if
`1 ≤ (C : Set (ι → F)).hammingMinDist`, every weight `i ≤ C.assmusMattsonBound` satisfies
`i - (i + |F| - 2) / (|F| - 1) < d(C)`. -/
theorem Submodule.sub_div_lt_hammingMinDist_of_le_assmusMattsonBound (C : Submodule F (ι → F))
    (hd : 1 ≤ (C : Set (ι → F)).hammingMinDist) {i : ℕ} (hi : i ≤ C.assmusMattsonBound) :
    i - (i + Fintype.card F - 2) / (Fintype.card F - 1) < (C : Set (ι → F)).hammingMinDist :=
  lt_of_le_of_lt (sub_add_sub_two_div_mono Fintype.one_lt_card hi)
    (C.isGreatest_assmusMattsonBound hd).1.2

/-- If `1 ≤ k`, `(q - 2) * k < (q - 1) * d`, and every nonzero codeword of `C` has weight at least
`d`, then any two codewords `c₁, c₂ ∈ C` with equal `Function.hammingSupport` of cardinality `k`
are scalar multiples of one another. -/
theorem Submodule.exists_smul_eq_of_hammingSupport_eq
    (C : Submodule F (ι → F)) {d k : ℕ}
    (hd : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x)
    (hk : 1 ≤ k)
    (hkd : (Fintype.card F - 2) * k < (Fintype.card F - 1) * d)
    {c₁ c₂ : ι → F} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (hsupp : Function.hammingSupport c₁ = Function.hammingSupport c₂)
    (hcard : #(Function.hammingSupport c₁) = k) :
    ∃ a : F, c₁ = a • c₂ := by
  classical
  have hkd' : k - (k + Fintype.card F - 2) / (Fintype.card F - 1) < d :=
    (sub_div_lt_iff_mul_lt Fintype.one_lt_card).mpr hkd
  set S := Function.hammingSupport c₁
  set U : Finset F := Finset.univ.erase 0
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hcardU : #U = Fintype.card F - 1 := by simp [U, Finset.card_erase_of_mem]
  let m := (k + Fintype.card F - 2) / (Fintype.card F - 1)
  have hm_pos : 1 ≤ m := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hmul_lt : #U * (m - 1) < k := by
    rw [hcardU]
    have hdiv := Nat.div_add_mod' (k + Fintype.card F - 2) (Fintype.card F - 1)
    have hmod := Nat.mod_lt (k + Fintype.card F - 2) (by omega : 0 < Fintype.card F - 1)
    have hexp : (Fintype.card F - 1) * (m - 1) + (Fintype.card F - 1) =
        m * (Fintype.card F - 1) := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨m', hm'⟩
      rw [hm', Nat.succ_sub_one, Nat.succ_eq_add_one]; ring
    dsimp only [m] at hexp ⊢
    omega
  let ratio : ι → F := fun j ↦ c₁ j * (c₂ j)⁻¹
  have hmaps : ∀ j ∈ S, ratio j ∈ U := fun j hj ↦
    Finset.mem_erase.mpr ⟨mul_ne_zero (Function.mem_hammingSupport.mp hj)
      (inv_ne_zero (Function.mem_hammingSupport.mp (hsupp ▸ hj))), Finset.mem_univ _⟩
  have hexists_a : ∃ a ∈ U, m ≤ #(S.filter fun j ↦ ratio j = a) := by
    by_contra hall; push Not at hall
    have hle : ∑ a ∈ U, #(S.filter fun j ↦ ratio j = a) ≤ ∑ _a ∈ U, (m - 1) :=
      Finset.sum_le_sum fun a ha ↦ Nat.le_sub_one_of_lt (hall a ha)
    rw [← Finset.card_eq_sum_card_fiberwise hmaps, hcard, Finset.sum_const, smul_eq_mul] at hle
    omega
  obtain ⟨a, -, ha_card⟩ := hexists_a
  refine ⟨a, sub_eq_zero.mp ?_⟩
  by_contra hz_ne
  have hz_supp : Function.hammingSupport (c₁ - a • c₂) ⊆ S \ (S.filter fun j ↦ ratio j = a) := by
    intro j hj
    have hj_ne : (c₁ - a • c₂) j ≠ 0 := Function.mem_hammingSupport.mp hj
    have hjS : j ∈ S := by
      by_contra hjS
      have h₂ : c₂ j = 0 := by simpa using (hsupp ▸ hjS : j ∉ Function.hammingSupport c₂)
      exact hj_ne (by simp [show c₁ j = 0 by simpa [S] using hjS, h₂])
    refine Finset.mem_sdiff.mpr ⟨hjS, fun hflt ↦ hj_ne ?_⟩
    have hj₂ : c₂ j ≠ 0 := Function.mem_hammingSupport.mp (hsupp ▸ hjS)
    have hmul : c₁ j = a * c₂ j := (div_eq_iff hj₂).mp
      (by simpa [ratio, div_eq_mul_inv] using (Finset.mem_filter.mp hflt).2)
    simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hmul]
  have hle₁ := Finset.card_le_card hz_supp
  rw [Function.card_hammingSupport, Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
    hcard] at hle₁
  have hmin := hd (c₁ - a • c₂) (C.sub_mem hc₁ (C.smul_mem a hc₂)) hz_ne
  dsimp only [m] at ha_card
  omega

/-- If `1 ≤ k` and `k - (k + |F| - 2) / (|F| - 1) < d(C)`, then any two codewords `c₁, c₂ ∈ C`
with equal `Function.hammingSupport` of cardinality `k` are scalar multiples of one another. -/
theorem Submodule.exists_smul_eq_of_hammingSupport_eq_of_lt_hammingMinDist
    (C : Submodule F (ι → F)) {k : ℕ} (hk : 1 ≤ k)
    (hkd : k - (k + Fintype.card F - 2) / (Fintype.card F - 1) <
      (C : Set (ι → F)).hammingMinDist)
    {c₁ c₂ : ι → F} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (hsupp : Function.hammingSupport c₁ = Function.hammingSupport c₂)
    (hcard : #(Function.hammingSupport c₁) = k) :
    ∃ a : F, c₁ = a • c₂ :=
  C.exists_smul_eq_of_hammingSupport_eq
    (fun _ hx hx0 ↦ Set.hammingMinDist_le_hammingNorm C.zero_mem hx hx0)
    hk ((sub_div_lt_iff_mul_lt Fintype.one_lt_card).mp hkd) hc₁ hc₂ hsupp hcard

private lemma map_hammingSupport_restrict_compl {α ι : Type*} [Zero α] [Fintype ι] [DecidableEq ι]
    (T : Finset ι) (x : ι → α) :
    (Function.hammingSupport (fun j : ↥(T : Set ι)ᶜ ↦ x j)).map (Function.Embedding.subtype _) =
      Function.hammingSupport x \ T := by
  ext k
  simp only [Finset.mem_map, Function.Embedding.coe_subtype, Subtype.exists,
    Function.mem_hammingSupport, Finset.mem_sdiff, Set.mem_compl_iff, Finset.mem_coe]
  exact ⟨fun ⟨a, ha, hx, hka⟩ ↦ ⟨hka ▸ hx, hka ▸ ha⟩, fun ⟨hx, hk⟩ ↦ ⟨k, hk, hx, rfl⟩⟩

private lemma hammingNorm_restrict_compl {α ι : Type*} [Zero α] [DecidableEq α] [Fintype ι]
    [DecidableEq ι] (T : Finset ι) (x : ι → α) :
    hammingNorm (fun j : ↥(T : Set ι)ᶜ ↦ x j) = #(Function.hammingSupport x \ T) := by
  rw [← Function.card_hammingSupport, ← Finset.card_map (Function.Embedding.subtype _),
    map_hammingSupport_restrict_compl]

/-- For `0 < w` with `(q - 2) * w < (q - 1) * d` and `T : Finset ι`, `(q - 1)` times the number
of blocks in `(C : Set (ι → F)).supportBlocks w` disjoint from `T` equals
`(TauCeti.shorten C (T : Set ι)ᶜ : Set _).weightDistribution w`. -/
theorem Submodule.card_mul_card_filter_disjoint_supportBlocks [DecidableEq ι]
    (C : Submodule F (ι → F)) {d w : ℕ}
    (hd : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x) (hw0 : 0 < w)
    (hbound : (Fintype.card F - 2) * w < (Fintype.card F - 1) * d) (T : Finset ι) :
    (Fintype.card F - 1) * #(((C : Set (ι → F)).supportBlocks w).filter (Disjoint T ·)) =
      (TauCeti.shorten C (T : Set ι)ᶜ : Set (↥(T : Set ι)ᶜ → F)).weightDistribution w := by
  set C_T := TauCeti.shorten C (T : Set ι)ᶜ
  have hz_supp_eq : ∀ (y : ↥(T : Set ι)ᶜ → F) (z : ι → F),
      (∀ k ∉ (T : Set ι)ᶜ, z k = 0) → (∀ j : ↥(T : Set ι)ᶜ, z j = y j) →
      (Function.hammingSupport y).map (Function.Embedding.subtype _) =
        Function.hammingSupport z := by
    intro y z hz_out hzy
    have hdisj : Disjoint (Function.hammingSupport z) T := Finset.disjoint_left.mpr fun k hk hkT ↦
      (Function.mem_hammingSupport.mp hk) (hz_out k (by simpa using hkT))
    rw [← (funext hzy : (fun j : ↥(T : Set ι)ᶜ ↦ z j) = y), map_hammingSupport_restrict_compl,
      Finset.sdiff_eq_self_of_disjoint hdisj]
  have hscalar : ∀ y₁ ∈ C_T, ∀ y₂ ∈ C_T,
      Function.hammingSupport y₁ = Function.hammingSupport y₂ →
        #(Function.hammingSupport y₁) = w → ∃ a : F, y₁ = a • y₂ := by
    intro y₁ hy₁ y₂ hy₂ hsupp hcard
    obtain ⟨z₁, hz₁, hz₁_out, hz₁y⟩ := TauCeti.mem_shorten.mp hy₁
    obtain ⟨z₂, hz₂, hz₂_out, hz₂y⟩ := TauCeti.mem_shorten.mp hy₂
    have hs₁ := hz_supp_eq y₁ z₁ hz₁_out hz₁y
    have hs₂ := hz_supp_eq y₂ z₂ hz₂_out hz₂y
    obtain ⟨a, ha⟩ := C.exists_smul_eq_of_hammingSupport_eq hd hw0 hbound hz₁ hz₂
      (by rw [← hs₁, ← hs₂, hsupp]) (by rw [← hs₁, Finset.card_map, hcard])
    exact ⟨a, funext fun j ↦ by simpa [Pi.smul_apply, hz₁y j, hz₂y j] using congrFun ha j.val⟩
  rw [mul_comm, ← C_T.card_supportBlocks_mul_pred_card_eq_weightDistribution hw0 hscalar]
  congr 1
  refine Finset.card_bij (fun S _ ↦ S.subtype (· ∈ (T : Set ι)ᶜ)) ?_ ?_ ?_
  · intro S hS
    obtain ⟨hS_mem, hTS⟩ := Finset.mem_filter.mp hS
    obtain ⟨hS_card, z, hz, hsupp_z⟩ := Set.mem_supportBlocks.mp hS_mem
    have hsub_Tc : S ⊆ Tᶜ := Finset.subset_compl_iff_disjoint_left.mpr hTS
    have hz_out : ∀ k ∉ (T : Set ι)ᶜ, z k = 0 := fun k hk ↦ by
      by_contra hzk
      exact (Finset.mem_compl.mp (hsub_Tc (hsupp_z ▸ Function.mem_hammingSupport.mpr hzk)))
        (by simpa using hk)
    refine Set.mem_supportBlocks.mpr ⟨?_, fun j ↦ z j,
      TauCeti.mem_shorten.mpr ⟨z, hz, hz_out, fun _ ↦ rfl⟩,
      by ext ⟨k, hk⟩; simp [← hsupp_z]⟩
    rw [Finset.card_subtype, Finset.filter_eq_self.mpr fun x hx ↦ by
      simpa using Finset.mem_compl.mp (hsub_Tc hx), hS_card]
  · intro S₁ hS₁ S₂ hS₂ heq
    have hsub₁ : S₁ ⊆ Tᶜ := Finset.subset_compl_iff_disjoint_left.mpr (Finset.mem_filter.mp hS₁).2
    have hsub₂ : S₂ ⊆ Tᶜ := Finset.subset_compl_iff_disjoint_left.mpr (Finset.mem_filter.mp hS₂).2
    refine Finset.ext fun k ↦ ?_
    by_cases hk : k ∈ (T : Set ι)ᶜ
    · simpa using Finset.ext_iff.mp heq ⟨k, hk⟩
    · have hkT : k ∈ T := by simpa using hk
      simp [show k ∉ S₁ from fun h ↦ (Finset.mem_compl.mp (hsub₁ h)) hkT,
        show k ∉ S₂ from fun h ↦ (Finset.mem_compl.mp (hsub₂ h)) hkT]
  · intro S₀ hS₀
    obtain ⟨hS₀_card, y, hy, rfl⟩ := Set.mem_supportBlocks.mp hS₀
    obtain ⟨z, hz, hz_out, hzy⟩ := TauCeti.mem_shorten.mp hy
    have hs_eq := hz_supp_eq y z hz_out hzy
    have hdisj : Disjoint T (Function.hammingSupport z) := Finset.disjoint_left.mpr fun k hk hkz ↦
      (Function.mem_hammingSupport.mp hkz) (hz_out k (by simpa using hk))
    have hz_card : #(Function.hammingSupport z) = w := by
      rw [← hs_eq, Finset.card_map, hS₀_card]
    refine ⟨Function.hammingSupport z,
      Finset.mem_filter.mpr ⟨Set.mem_supportBlocks.mpr ⟨hz_card, z, hz, rfl⟩, hdisj⟩,
      by ext ⟨k, hk⟩; simp [hzy ⟨k, hk⟩]⟩

end BoundAndScalar

/-! ### 2. Sparse polynomial vanishing and punctured/shortened weight constancy -/

section WeightConstancy

private lemma eq_zero_of_card_support_le_of_one_sub_X_pow_dvd :
    ∀ {s : ℕ} {P : Polynomial ℚ}, #P.support ≤ s →
      (1 - Polynomial.X : Polynomial ℚ) ^ s ∣ P → P = 0
  | 0, P, hsupp, _ => Polynomial.support_eq_empty.mp (Finset.card_eq_zero.mp (by omega))
  | s + 1, P, hsupp, hdvd => by
    by_contra hP
    set m := P.natTrailingDegree
    set g : Polynomial ℚ := P.support.sum fun k ↦ Polynomial.monomial (k - m) (P.coeff k)
    have hg_mul : g * Polynomial.X ^ m = P := by
      rw [Finset.sum_mul]; conv_rhs => rw [P.as_sum_support]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Polynomial.X_pow_eq_monomial, Polynomial.monomial_mul_monomial, mul_one,
        Nat.sub_add_cancel (Polynomial.natTrailingDegree_le_of_ne_zero
          (Polynomial.mem_support_iff.mp hk))]
    have hg_coeff : ∀ j : ℕ, g.coeff j = P.coeff (j + m) := fun j ↦ by
      rw [← hg_mul, Polynomial.coeff_mul_X_pow]
    have hg0 : g.coeff 0 ≠ 0 := by
      rw [hg_coeff 0, zero_add]; exact Polynomial.trailingCoeff_ne_zero.mpr hP
    have hsupp_map : g.support.map ⟨(· + m), add_left_injective m⟩ = P.support := by
      ext k
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Polynomial.mem_support_iff, hg_coeff]
      refine ⟨fun ⟨_, hj, hjm⟩ ↦ hjm ▸ hj, fun hk ↦ ?_⟩
      have hmk := Polynomial.natTrailingDegree_le_of_ne_zero hk
      exact ⟨k - m, by rwa [Nat.sub_add_cancel hmk], Nat.sub_add_cancel hmk⟩
    have hg_card : #g.support ≤ s + 1 := by
      rwa [← Finset.card_map ⟨(· + m), add_left_injective m⟩, hsupp_map]
    have hcop : IsCoprime ((1 - Polynomial.X : Polynomial ℚ) ^ (s + 1)) (Polynomial.X ^ m) :=
      IsCoprime.pow (⟨1, 1, by ring⟩ : IsCoprime (1 - Polynomial.X : Polynomial ℚ) Polynomial.X)
    have hdvd_g : (1 - Polynomial.X : Polynomial ℚ) ^ (s + 1) ∣ g :=
      hcop.dvd_of_dvd_mul_right (hg_mul.symm ▸ hdvd)
    have hdvd_deriv : (1 - Polynomial.X : Polynomial ℚ) ^ s ∣ Polynomial.derivative g := by
      obtain ⟨q, hq⟩ := hdvd_g
      rw [hq, Polynomial.derivative_mul, Polynomial.derivative_pow, Nat.add_sub_cancel]
      refine dvd_add ⟨Polynomial.C ((s + 1 : ℕ) : ℚ) * Polynomial.derivative (1 - Polynomial.X) * q,
        by simp only [Nat.cast_add, Nat.cast_one]; ring⟩
        (dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.le_succ s)) _)
    have hderiv_sub : (Polynomial.derivative g).support.map ⟨(· + 1), add_left_injective 1⟩ ⊆
        g.support.erase 0 := fun k hk ↦ by
      obtain ⟨n, hn, rfl⟩ := Finset.mem_map.mp hk
      exact Finset.mem_erase.mpr ⟨Nat.succ_ne_zero n, Polynomial.of_mem_support_derivative hn⟩
    have hderiv_card : #(Polynomial.derivative g).support ≤ s := by
      have hle := Finset.card_le_card hderiv_sub
      rw [Finset.card_map, Finset.card_erase_of_mem (Polynomial.mem_support_iff.mpr hg0)] at hle
      omega
    have hderiv_zero := eq_zero_of_card_support_le_of_one_sub_X_pow_dvd hderiv_card hdvd_deriv
    have hg_eq_C : g = Polynomial.C (g.coeff 0) := by
      ext (_ | n)
      · simp
      · have hc := congrArg (fun p ↦ p.coeff n) hderiv_zero
        simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hc
        simp [(mul_eq_zero.mp hc).resolve_right (by exact_mod_cast Nat.succ_ne_zero n)]
    obtain ⟨q, hq⟩ := hdvd_g
    have heval := congrArg (Polynomial.eval 1) hq
    rw [hg_eq_C] at heval
    exact hg0 (by simpa using heval)

private lemma card_compl_set_coe {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Finset ι) :
    Fintype.card ↥(T : Set ι)ᶜ = Fintype.card ι - #T := by
  rw [Fintype.card_subtype, ← Finset.card_compl]; congr 1; ext x; simp

private noncomputable def punctureComplLinearEquiv {F ι : Type*} [Field F] [DecidableEq F]
    [Fintype ι] (C : Submodule F (ι → F)) {T : Finset ι}
    (hT : ∀ x ∈ C, x ≠ 0 → #T < hammingNorm x) :
    C ≃ₗ[F] TauCeti.puncture C (T : Set ι)ᶜ := by
  classical
  exact LinearEquiv.ofBijective
    { toFun := fun x : C ↦
        (⟨fun j ↦ x.val j, TauCeti.mem_puncture.mpr ⟨x.val, x.property, fun _ ↦ rfl⟩⟩ :
          TauCeti.puncture C (T : Set ι)ᶜ)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    ⟨fun x₁ x₂ heq ↦ Subtype.ext <| sub_eq_zero.mp <| by
      by_contra hne
      have hsupp : Function.hammingSupport (x₁.val - x₂.val) ⊆ T := fun i hi ↦ by
        by_contra hiT
        have hval := congrFun (congrArg Subtype.val heq) ⟨i, by simpa using hiT⟩
        exact (Function.mem_hammingSupport.mp hi) (sub_eq_zero.mpr hval)
      have hwt : hammingNorm (x₁.val - x₂.val) ≤ #T :=
        Function.card_hammingSupport (x₁.val - x₂.val) ▸ Finset.card_le_card hsupp
      have hmin := hT (x₁.val - x₂.val) (C.sub_mem x₁.property x₂.property) hne
      omega,
    fun ⟨y, hy⟩ ↦ by
      obtain ⟨x, hx, hxy⟩ := TauCeti.mem_puncture.mp hy
      exact ⟨⟨x, hx⟩, Subtype.ext (funext hxy)⟩⟩

/-- Shortening `C` outside `T` reduces `Module.finrank` by `#T` whenever every nonzero dual
codeword has Hamming weight strictly greater than `#T`. -/
theorem Submodule.finrank_shorten_compl_eq {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    (C : Submodule F (ι → F)) (T : Finset ι)
    (hT : ∀ y ∈ Submodule.euclideanDual C, y ≠ 0 → #T < hammingNorm y) :
    Module.finrank F (TauCeti.shorten C (T : Set ι)ᶜ) = Module.finrank F C - #T := by
  classical
  have hshort_bot : TauCeti.shorten (Submodule.euclideanDual C) (T : Set ι) = ⊥ := by
    rw [eq_bot_iff]; intro z hz; obtain ⟨y, hy, hy0, hyz⟩ := TauCeti.mem_shorten.mp hz
    have hsupp : Function.hammingSupport y ⊆ T := fun i hi ↦ by
      by_contra hiT; exact (Function.mem_hammingSupport.mp hi) (hy0 i hiT)
    have hwt : hammingNorm y ≤ #T :=
      Function.card_hammingSupport y ▸ Finset.card_le_card hsupp
    have hy_zero : y = 0 := by by_contra hy_ne; exact absurd (hT y hy hy_ne) (not_lt.mpr hwt)
    ext j; simp [← hyz j, hy_zero]
  have hdual_dim :=
    Submodule.finrank_add_finrank_euclideanDual (TauCeti.puncture C (T : Set ι))
  rw [TauCeti.euclideanDual_puncture, hshort_bot, finrank_bot, add_zero] at hdual_dim
  have hTcard : Fintype.card ↥(T : Set ι) = #T := Fintype.card_coe T
  have hrn := TauCeti.finrank_puncture_add_finrank_shorten_compl C (T : Set ι)
  omega

/-- Puncturing `Submodule.euclideanDual C` outside `T` has zero weight distribution in positive
degrees strictly below `d' - #T` whenever every nonzero dual codeword has weight at least `d'`. -/
theorem Submodule.weightDistribution_puncture_compl_eq_zero {F ι : Type*} [Field F] [Fintype ι]
    [DecidableEq F] [DecidableEq ι] (C : Submodule F (ι → F)) {d' r : ℕ}
    (hd' : ∀ y ∈ Submodule.euclideanDual C, y ≠ 0 → d' ≤ hammingNorm y) (T : Finset ι)
    (hr0 : 0 < r) (hr : r < d' - #T) :
    (TauCeti.puncture (Submodule.euclideanDual C) (T : Set ι)ᶜ :
      Set (↥(T : Set ι)ᶜ → F)).weightDistribution r = 0 := by
  rw [Set.weightDistribution_def, Nat.card_eq_zero]
  refine .inl ⟨fun ⟨y, hy, hwt⟩ ↦ ?_⟩
  obtain ⟨x, hx, hxy⟩ := TauCeti.mem_puncture.mp hy
  have hy_eq : (fun j : ↥(T : Set ι)ᶜ ↦ x j) = y := funext hxy
  have hx_ne : x ≠ 0 := by rintro rfl; have hy0 : y = 0 := hy_eq.symm; subst hy0; simp at hwt; omega
  have hmin := hd' x hx hx_ne
  have hsdiff : #(Function.hammingSupport x \ T) = r := by
    rw [← hammingNorm_restrict_compl, hy_eq, hwt]
  have hsplit := Finset.card_sdiff_add_card_inter (Function.hammingSupport x) T
  have hinter : #(Function.hammingSupport x ∩ T) ≤ #T :=
    Finset.card_le_card Finset.inter_subset_right
  rw [Function.card_hammingSupport] at hsplit
  omega

private lemma weightDistribution_shorten_compl_ne_zero {F ι : Type*} [Field F] [Finite F]
    [DecidableEq F] [Fintype ι] [DecidableEq ι] (C : Submodule F (ι → F)) {T : Finset ι} {w : ℕ}
    (hw : (TauCeti.shorten C (T : Set ι)ᶜ : Set (↥(T : Set ι)ᶜ → F)).weightDistribution w ≠ 0) :
    w ≤ Fintype.card ι - #T ∧ ∃ z ∈ C, hammingNorm z = w := by
  have hcard := card_compl_set_coe T
  have hw_le : w ≤ Fintype.card ι - #T := by
    by_contra hlt; exact hw (Set.weightDistribution_eq_zero_of_card_lt (by omega))
  obtain ⟨y, hy, hwt⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mp hw
  obtain ⟨z, hz, hz_out, hzy⟩ := TauCeti.mem_shorten.mp hy
  refine ⟨hw_le, z, hz, ?_⟩
  have hdisj : Disjoint (Function.hammingSupport z) T := Finset.disjoint_left.mpr fun k hk hkT ↦
    (Function.mem_hammingSupport.mp hk) (hz_out k (by simpa using hkT))
  have hy_eq : (fun j : ↥(T : Set ι)ᶜ ↦ z j) = y := funext hzy
  rw [← Function.card_hammingSupport, ← Finset.sdiff_eq_self_of_disjoint hdisj,
    ← hammingNorm_restrict_compl, hy_eq, hwt]

private lemma aeval_one_X_weightEnumerator {κ α : Type*} [Fintype κ] [Zero α] [DecidableEq α]
    (S : Set (κ → α)) :
    MvPolynomial.aeval ![(1 : Polynomial ℚ), Polynomial.X] S.weightEnumerator =
      S.weightPolynomial.map (Int.castRingHom ℚ) := by
  rw [Set.weightEnumerator_def, Set.weightPolynomial_def, Polynomial.map_sum, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [← Polynomial.C_mul_X_pow_eq_monomial]

/-- **Assmus–Mattson weight-distribution invariance**: if `t < d'`, every nonzero codeword of
`Submodule.euclideanDual C` has weight at least `d'`, and the nonzero weights of `C` not exceeding
`Fintype.card ι - t` lie in `W` with `#W ≤ d' - t`, then for any two `t`-subsets `T₁, T₂`, the
shortened primal codes `C_{ι \ T₁}, C_{ι \ T₂}` and punctured dual codes
`(C⊥)^{ι \ T₁}, (C⊥)^{ι \ T₂}` have identical weight distributions. -/
theorem Submodule.weightDistribution_shorten_and_puncture_compl_eq {F ι : Type*} [Field F]
    [Finite F] [DecidableEq F] [Fintype ι] [DecidableEq ι] (C : Submodule F (ι → F))
    {t d' : ℕ} {W : Finset ℕ}
    (hd' : ∀ y ∈ Submodule.euclideanDual C, y ≠ 0 → d' ≤ hammingNorm y) (ht : t < d')
    (hW_cover : ∀ c ∈ C, c ≠ 0 → hammingNorm c ≤ Fintype.card ι - t → hammingNorm c ∈ W)
    (hW_card : #W ≤ d' - t) {T₁ T₂ : Finset ι} (hT₁ : #T₁ = t) (hT₂ : #T₂ = t) :
    (∀ j : ℕ, (TauCeti.shorten C (T₁ : Set ι)ᶜ : Set (↥(T₁ : Set ι)ᶜ → F)).weightDistribution j =
      (TauCeti.shorten C (T₂ : Set ι)ᶜ : Set (↥(T₂ : Set ι)ᶜ → F)).weightDistribution j) ∧
    (∀ j : ℕ, (TauCeti.puncture (Submodule.euclideanDual C) (T₁ : Set ι)ᶜ :
        Set (↥(T₁ : Set ι)ᶜ → F)).weightDistribution j =
      (TauCeti.puncture (Submodule.euclideanDual C) (T₂ : Set ι)ᶜ :
        Set (↥(T₂ : Set ι)ᶜ → F)).weightDistribution j) := by
  set D := Submodule.euclideanDual C
  set C₁ := TauCeti.puncture D (T₁ : Set ι)ᶜ
  set C₂ := TauCeti.puncture D (T₂ : Set ι)ᶜ
  set D₁ := TauCeti.shorten C (T₁ : Set ι)ᶜ
  set D₂ := TauCeti.shorten C (T₂ : Set ι)ᶜ
  have hdual₁ : Submodule.euclideanDual C₁ = D₁ := by
    dsimp [C₁, D₁, D]; rw [TauCeti.euclideanDual_puncture, Submodule.euclideanDual_euclideanDual]
  have hdual₂ : Submodule.euclideanDual C₂ = D₂ := by
    dsimp [C₂, D₂, D]; rw [TauCeti.euclideanDual_puncture, Submodule.euclideanDual_euclideanDual]
  have hcard_s₁ : Fintype.card ↥(T₁ : Set ι)ᶜ = Fintype.card ι - t := hT₁ ▸ card_compl_set_coe T₁
  have hcard_s₂ : Fintype.card ↥(T₂ : Set ι)ᶜ = Fintype.card ι - t := hT₂ ▸ card_compl_set_coe T₂
  have hcard_C₁ : Nat.card C₁ = Nat.card D := Nat.card_congr
    (punctureComplLinearEquiv D
      (fun y hy hy0 ↦ hT₁ ▸ lt_of_lt_of_le ht (hd' y hy hy0))).symm.toEquiv
  have hcard_C₂ : Nat.card C₂ = Nat.card D := Nat.card_congr
    (punctureComplLinearEquiv D
      (fun y hy hy0 ↦ hT₂ ▸ lt_of_lt_of_le ht (hd' y hy hy0))).symm.toEquiv
  set s₀ := d' - t
  have hC_low : ∀ w < s₀, (C₁ : Set (↥(T₁ : Set ι)ᶜ → F)).weightDistribution w =
      (C₂ : Set (↥(T₂ : Set ι)ᶜ → F)).weightDistribution w := fun w hw ↦ by
    rcases eq_or_ne w 0 with rfl | hw0
    · rw [Set.weightDistribution_zero C₁.zero_mem, Set.weightDistribution_zero C₂.zero_mem]
    · rw [C.weightDistribution_puncture_compl_eq_zero hd' T₁ (by omega) (by simpa [hT₁] using hw),
        C.weightDistribution_puncture_compl_eq_zero hd' T₂ (by omega) (by simpa [hT₂] using hw)]
  set P₁ : Polynomial ℚ := (D₁ : Set (↥(T₁ : Set ι)ᶜ → F)).weightPolynomial.map (Int.castRingHom ℚ)
  set P₂ : Polynomial ℚ := (D₂ : Set (↥(T₂ : Set ι)ᶜ → F)).weightPolynomial.map (Int.castRingHom ℚ)
  have hsupp_sub : (P₁ - P₂).support ⊆ W := fun j hj ↦ by
    have hj_ne : (P₁ - P₂).coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
    simp only [P₁, P₂, Polynomial.coeff_sub, Polynomial.coeff_map, Set.coeff_weightPolynomial,
      map_natCast] at hj_ne
    have hj0 : j ≠ 0 := by
      rintro rfl
      rw [Set.weightDistribution_zero D₁.zero_mem, Set.weightDistribution_zero D₂.zero_mem,
        sub_self] at hj_ne
      exact hj_ne rfl
    have hD_ne : (D₁ : Set (↥(T₁ : Set ι)ᶜ → F)).weightDistribution j ≠ 0 ∨
        (D₂ : Set (↥(T₂ : Set ι)ᶜ → F)).weightDistribution j ≠ 0 := by
      by_contra hboth; push Not at hboth; rw [hboth.1, hboth.2] at hj_ne; exact hj_ne (by simp)
    rcases hD_ne with h1 | h2
    · obtain ⟨hle, z, hz, rfl⟩ := weightDistribution_shorten_compl_ne_zero C h1
      exact hW_cover z hz (hammingNorm_pos_iff.mp (Nat.pos_of_ne_zero hj0)) (hT₁ ▸ hle)
    · obtain ⟨hle, z, hz, rfl⟩ := weightDistribution_shorten_compl_ne_zero C h2
      exact hW_cover z hz (hammingNorm_pos_iff.mp (Nat.pos_of_ne_zero hj0)) (hT₂ ▸ hle)
  have hcard_supp : #(P₁ - P₂).support ≤ s₀ := (Finset.card_le_card hsupp_sub).trans hW_card
  set u : Polynomial ℚ := 1 + (Nat.card F - 1 : Polynomial ℚ) * Polynomial.X
  set v : Polynomial ℚ := 1 - Polynomial.X
  have hvec : (fun i ↦ MvPolynomial.aeval ![(1 : Polynomial ℚ), Polynomial.X]
      (![MvPolynomial.X 0 + (Nat.card F - 1 : MvPolynomial (Fin 2) ℤ) * MvPolynomial.X 1,
        MvPolynomial.X 0 - MvPolynomial.X 1] i)) = ![u, v] := by
    ext i; fin_cases i <;> simp [u, v]
  have hmac₁ : (Nat.card D : Polynomial ℚ) * P₁ =
      MvPolynomial.aeval ![u, v] (C₁ : Set (↥(T₁ : Set ι)ᶜ → F)).weightEnumerator := by
    have h := congrArg (MvPolynomial.aeval ![(1 : Polynomial ℚ), Polynomial.X])
      (Submodule.natCard_mul_weightEnumerator_euclideanDual C₁)
    simpa only [hdual₁, hcard_C₁, map_mul, map_natCast, aeval_one_X_weightEnumerator,
      MvPolynomial.comp_aeval_apply, hvec] using h
  have hmac₂ : (Nat.card D : Polynomial ℚ) * P₂ =
      MvPolynomial.aeval ![u, v] (C₂ : Set (↥(T₂ : Set ι)ᶜ → F)).weightEnumerator := by
    have h := congrArg (MvPolynomial.aeval ![(1 : Polynomial ℚ), Polynomial.X])
      (Submodule.natCard_mul_weightEnumerator_euclideanDual C₂)
    simpa only [hdual₂, hcard_C₂, map_mul, map_natCast, aeval_one_X_weightEnumerator,
      MvPolynomial.comp_aeval_apply, hvec] using h
  have hdiff : (Nat.card D : Polynomial ℚ) * (P₁ - P₂) =
      ∑ w ∈ Finset.range (Fintype.card ι - t + 1),
        (Polynomial.C ((C₁ : Set (↥(T₁ : Set ι)ᶜ → F)).weightDistribution w : ℚ) -
          Polynomial.C ((C₂ : Set (↥(T₂ : Set ι)ᶜ → F)).weightDistribution w : ℚ)) *
          u ^ (Fintype.card ι - t - w) * v ^ w := by
    rw [mul_sub, hmac₁, hmac₂, Set.weightEnumerator_def, Set.weightEnumerator_def, hcard_s₁,
      hcard_s₂, map_sum, map_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring
  have hdvd_scaled : v ^ s₀ ∣ (Nat.card D : Polynomial ℚ) * (P₁ - P₂) := by
    rw [hdiff]
    refine Finset.dvd_sum fun w _ ↦ ?_
    by_cases hw : w < s₀
    · rw [hC_low w hw, sub_self, zero_mul, zero_mul]; exact dvd_zero _
    · exact dvd_mul_of_dvd_right (pow_dvd_pow v (by omega)) _
  have hdvd_diff : (1 - Polynomial.X : Polynomial ℚ) ^ s₀ ∣ (P₁ - P₂) := by
    obtain ⟨Q, hQ⟩ := hdvd_scaled
    have hm_ne : (Nat.card D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hD_cast : (Nat.card D : Polynomial ℚ) = Polynomial.C (Nat.card D : ℚ) := by simp
    rw [hD_cast] at hQ
    refine ⟨Polynomial.C ((Nat.card D : ℚ)⁻¹) * Q, ?_⟩
    calc
      P₁ - P₂ = Polynomial.C ((Nat.card D : ℚ)⁻¹) *
          (Polynomial.C (Nat.card D : ℚ) * (P₁ - P₂)) := by
        rw [← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hm_ne, Polynomial.C_1, one_mul]
      _ = v ^ s₀ * (Polynomial.C ((Nat.card D : ℚ)⁻¹) * Q) := by rw [hQ]; ring
  have hP_eq : P₁ = P₂ :=
    sub_eq_zero.mp (eq_zero_of_card_support_le_of_one_sub_X_pow_dvd hcard_supp hdvd_diff)
  have hD_eq : ∀ j : ℕ, (D₁ : Set (↥(T₁ : Set ι)ᶜ → F)).weightDistribution j =
      (D₂ : Set (↥(T₂ : Set ι)ᶜ → F)).weightDistribution j := fun j ↦ by
    simpa [P₁, P₂, Set.coeff_weightPolynomial] using congrArg (fun p ↦ p.coeff j) hP_eq
  refine ⟨hD_eq, fun j ↦ ?_⟩
  have hcard_D : Nat.card D₁ = Nat.card D₂ := by
    have hprod₁ := Submodule.natCard_mul_natCard_euclideanDual C₁
    have hprod₂ := Submodule.natCard_mul_natCard_euclideanDual C₂
    rw [hdual₁, hcard_C₁, hcard_s₁] at hprod₁
    rw [hdual₂, hcard_C₂, hcard_s₂] at hprod₂
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (hprod₁.trans hprod₂.symm)
  have hWE_D : (D₁ : Set (↥(T₁ : Set ι)ᶜ → F)).weightEnumerator =
      (D₂ : Set (↥(T₂ : Set ι)ᶜ → F)).weightEnumerator := by
    rw [Set.weightEnumerator_def, Set.weightEnumerator_def, hcard_s₁, hcard_s₂]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [hD_eq w]
  have hdual_D₁ : Submodule.euclideanDual D₁ = C₁ :=
    hdual₁ ▸ Submodule.euclideanDual_euclideanDual C₁
  have hdual_D₂ : Submodule.euclideanDual D₂ = C₂ :=
    hdual₂ ▸ Submodule.euclideanDual_euclideanDual C₂
  have hmac_D₁ := Submodule.natCard_mul_weightEnumerator_euclideanDual D₁
  have hmac_D₂ := Submodule.natCard_mul_weightEnumerator_euclideanDual D₂
  rw [hdual_D₁, hcard_D, hWE_D] at hmac_D₁
  rw [hdual_D₂] at hmac_D₂
  have haeval := congrArg (MvPolynomial.aeval ![(1 : Polynomial ℤ), Polynomial.X])
    (hmac_D₁.trans hmac_D₂.symm)
  simp only [map_mul, map_natCast, Set.aeval_weightEnumerator] at haeval
  have hcast_eq :
      ((Nat.card D₂ : ℤ) * ((C₁ : Set (↥(T₁ : Set ι)ᶜ → F)).weightDistribution j : ℤ)) =
        (Nat.card D₂ : ℤ) * ((C₂ : Set (↥(T₂ : Set ι)ᶜ → F)).weightDistribution j : ℤ) := by
    simpa [Polynomial.coeff_natCast_mul, Set.coeff_weightPolynomial] using
      congrArg (fun p : Polynomial ℤ ↦ p.coeff j) haeval
  exact Int.ofNat.inj (mul_left_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne') hcast_eq)

end WeightConstancy

/-! ### 3. Dual and primal Assmus–Mattson $t$-design theorems -/

section MainTheorems

private lemma one_le_hammingMinDist_euclideanDual_of_lt {F ι : Type*} [Field F] [DecidableEq F]
    [Fintype ι] (C : Submodule F (ι → F)) {t : ℕ}
    (ht : 1 ≤ t) (htd : t < (C : Set (ι → F)).hammingMinDist) :
    1 ≤ (Submodule.euclideanDual C : Set (ι → F)).hammingMinDist := by
  classical
  have hcard_ge : 2 ≤ Fintype.card ι := by
    have := Set.hammingMinDist_le_card (C := (C : Set (ι → F))); omega
  have hne_top : C ≠ ⊤ := by
    rintro rfl
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
    let x : ι → F := Pi.single i₀ 1
    have hx_ne : x ≠ 0 := fun h0 ↦ by simpa [x] using congrFun h0 i₀
    have hsub : Function.hammingSupport x ⊆ {i₀} := fun j hj ↦ by
      by_contra hji
      exact (Function.mem_hammingSupport.mp hj)
        (Pi.single_eq_of_ne (Finset.notMem_singleton.mp hji) 1)
    have hx_wt : hammingNorm x ≤ 1 :=
      Function.card_hammingSupport x ▸ (Finset.card_le_card hsub).trans (by simp)
    have hmin := Set.hammingMinDist_le_hammingNorm
      (C := ((⊤ : Submodule F (ι → F)) : Set (ι → F))) trivial trivial hx_ne
    omega
  have hdual_ne_bot : Submodule.euclideanDual C ≠ ⊥ := fun hbot ↦ hne_top <| by
    rw [← Submodule.euclideanDual_euclideanDual C, hbot, Submodule.euclideanDual_bot_eq_top]
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).mp hdual_ne_bot
  exact Set.hammingMinDist_pos_iff.mpr ⟨0, (Submodule.euclideanDual C).zero_mem, y, hy, hy0.symm⟩

private lemma card_filter_complBlocks_mul_eq {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] [DecidableEq ι] (C : Submodule F (ι → F)) {d w : ℕ}
    (hd : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x) (hw_pos : 1 ≤ w)
    (hw_bound : (Fintype.card F - 2) * w < (Fintype.card F - 1) * d) (T : Finset ι) :
    #((((C : Set (ι → F)).supportBlocks w).complBlocks).filter (T ⊆ ·)) * (Fintype.card F - 1) =
      (TauCeti.shorten C (T : Set ι)ᶜ : Set (↥(T : Set ι)ᶜ → F)).weightDistribution w := by
  have hcard : #((((C : Set (ι → F)).supportBlocks w).complBlocks).filter (T ⊆ ·)) =
      #(((C : Set (ι → F)).supportBlocks w).filter (Disjoint T ·)) := by
    refine Finset.card_bij (fun γ _ ↦ γᶜ) ?_ (fun _ _ _ _ h ↦ compl_injective h) ?_
    · intro γ hγ
      obtain ⟨hγc, hTγ⟩ := Finset.mem_filter.mp hγ
      exact Finset.mem_filter.mpr ⟨Finset.mem_complBlocks.mp hγc,
        Finset.disjoint_left.mpr fun x hxT hxc ↦ (Finset.mem_compl.mp hxc) (hTγ hxT)⟩
    · intro S hS
      obtain ⟨hS_mem, hTS⟩ := Finset.mem_filter.mp hS
      exact ⟨Sᶜ, Finset.mem_filter.mpr ⟨Finset.mem_complBlocks.mpr (by simpa using hS_mem),
        fun x hxT ↦ Finset.mem_compl.mpr (Finset.disjoint_left.mp hTS hxT)⟩, compl_compl S⟩
  rw [hcard, mul_comm]
  exact C.card_mul_card_filter_disjoint_supportBlocks hd hw_pos hw_bound T

private lemma weightDistribution_puncture_compl_eq_sum_supportBlocks
    {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
    (C : Submodule F (ι → F)) {d t i : ℕ}
    (hd : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x) (htd : t < d) (hmin : d ≤ i)
    (hi : (Fintype.card F - 2) * i < (Fintype.card F - 1) * d)
    {T : Finset ι} (hT : #T = t) :
    (TauCeti.puncture C (T : Set ι)ᶜ : Set (↥(T : Set ι)ᶜ → F)).weightDistribution (i - t) =
      (∑ j ∈ Finset.Ico (max d (i - t)) i,
        #(((C : Set (ι → F)).supportBlocks j).filter fun S ↦ #(S ∩ T) = j - (i - t)) +
        #(((C : Set (ι → F)).supportBlocks i).filter (T ⊆ ·))) * (Fintype.card F - 1) := by
  set C_T := TauCeti.puncture C (T : Set ι)ᶜ
  have hfin_CT : (C_T : Set (↥(T : Set ι)ᶜ → F)).Finite := Set.toFinite _
  have hfin_C : (C : Set (ι → F)).Finite := Set.toFinite _
  rw [Set.weightDistribution_eq_card_filter hfin_CT]
  set W := hfin_C.toFinset.filter fun x : ι → F ↦ #(Function.hammingSupport x \ T) = i - t
  have hW_card :
      #(hfin_CT.toFinset.filter fun y : ↥(T : Set ι)ᶜ → F ↦ hammingNorm y = i - t) = #W := by
    let e := punctureComplLinearEquiv C (fun x hx hx0 ↦ hT ▸ lt_of_lt_of_le htd (hd x hx hx0))
    refine Finset.card_bij
      (fun y hy ↦ (e.symm ⟨y, hfin_CT.mem_toFinset.mp (Finset.mem_filter.mp hy).1⟩).val) ?_ ?_ ?_
    · intro y hy
      obtain ⟨hy_mem, hy_wt⟩ := Finset.mem_filter.mp hy
      let x := e.symm ⟨y, hfin_CT.mem_toFinset.mp hy_mem⟩
      have hxy : (fun j : ↥(T : Set ι)ᶜ ↦ x.val j) = y :=
        congrArg Subtype.val (e.apply_symm_apply ⟨y, hfin_CT.mem_toFinset.mp hy_mem⟩)
      rw [← hxy, hammingNorm_restrict_compl] at hy_wt
      exact Finset.mem_filter.mpr ⟨hfin_C.mem_toFinset.mpr x.property, hy_wt⟩
    · exact fun _ _ _ _ heq ↦ congrArg Subtype.val (e.symm.injective (Subtype.ext heq))
    · intro x hx
      obtain ⟨hx_mem, hx_sdiff⟩ := Finset.mem_filter.mp hx
      let y := e ⟨x, hfin_C.mem_toFinset.mp hx_mem⟩
      have hy_wt : hammingNorm y.val = i - t := by
        change hammingNorm (fun j : ↥(T : Set ι)ᶜ ↦ x j) = i - t
        rw [hammingNorm_restrict_compl, hx_sdiff]
      exact ⟨y.val, Finset.mem_filter.mpr ⟨hfin_CT.mem_toFinset.mpr y.property, hy_wt⟩,
        congrArg Subtype.val (e.symm_apply_apply ⟨x, hfin_C.mem_toFinset.mp hx_mem⟩)⟩
  rw [hW_card]
  set F_blocks := (Finset.Icc (max d (i - t)) i).biUnion fun j ↦
    ((C : Set (ι → F)).supportBlocks j).filter fun S ↦ #(S ∩ T) = j - (i - t)
  have hmaps : ∀ x ∈ W, Function.hammingSupport x ∈ F_blocks := by
    intro x hx
    obtain ⟨hx_mem, hx_sdiff⟩ := Finset.mem_filter.mp hx
    have hxC : x ∈ C := hfin_C.mem_toFinset.mp hx_mem
    have hx_ne : x ≠ 0 := by rintro rfl; simp at hx_sdiff; omega
    have hdj : d ≤ #(Function.hammingSupport x) := by
      rw [Function.card_hammingSupport]
      exact hd x hxC hx_ne
    have hsplit := Finset.card_sdiff_add_card_inter (Function.hammingSupport x) T
    have hinter_le : #(Function.hammingSupport x ∩ T) ≤ t :=
      hT ▸ Finset.card_le_card Finset.inter_subset_right
    exact Finset.mem_biUnion.mpr ⟨#(Function.hammingSupport x),
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Finset.mem_filter.mpr ⟨Set.mem_supportBlocks.mpr ⟨rfl, x, hxC, rfl⟩, by omega⟩⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfiber : ∀ S ∈ F_blocks,
      #(W.filter fun x ↦ Function.hammingSupport x = S) = Fintype.card F - 1 := by
    intro S hS
    obtain ⟨j, hj_Icc, hSj⟩ := Finset.mem_biUnion.mp hS
    obtain ⟨hS_mem, hS_inter⟩ := Finset.mem_filter.mp hSj
    obtain ⟨hS_card, c₀, hc₀, hsupp₀⟩ := Set.mem_supportBlocks.mp hS_mem
    rw [Finset.mem_Icc] at hj_Icc
    have hj_pos : 1 ≤ j := by omega
    have hj_bound : (Fintype.card F - 2) * j < (Fintype.card F - 1) * d :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ hj_Icc.2) hi
    have hS_sdiff : #(S \ T) = i - t := by
      have := Finset.card_sdiff_add_card_inter S T; omega
    have hc₀_ne : c₀ ≠ 0 := by
      rintro rfl; rw [Function.hammingSupport_zero] at hsupp₀; subst hsupp₀; simp at hS_card; omega
    have hinj : Function.Injective (fun u : Fˣ ↦ (u : F) • c₀) := fun u₁ u₂ hu ↦ by
      obtain ⟨k, hk⟩ := Finset.ne_empty_iff_nonempty.mp
        (Function.hammingSupport_eq_empty_iff.not.mpr hc₀_ne)
      exact Units.ext (mul_right_cancel₀ (Function.mem_hammingSupport.mp hk)
        (by simpa [Pi.smul_apply, smul_eq_mul] using congrFun hu k))
    have hbij : (Finset.univ : Finset Fˣ).image (fun u : Fˣ ↦ (u : F) • c₀) =
        W.filter fun x ↦ Function.hammingSupport x = S := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, W,
        Set.Finite.mem_toFinset]
      refine ⟨fun ⟨u, hux⟩ ↦ ?_, fun ⟨⟨hxC, _⟩, hx_supp⟩ ↦ ?_⟩
      · subst hux
        have hu_supp := (Function.hammingSupport_smul_unit u c₀).trans hsupp₀
        exact ⟨⟨C.smul_mem (u : F) hc₀, by rw [hu_supp, hS_sdiff]⟩, hu_supp⟩
      · obtain ⟨a, rfl⟩ := C.exists_smul_eq_of_hammingSupport_eq
          hd hj_pos hj_bound hxC hc₀ (hx_supp.trans hsupp₀.symm) (hx_supp ▸ hS_card)
        have ha : a ≠ 0 := fun ha0 ↦ by
          rw [ha0, zero_smul, Function.hammingSupport_zero] at hx_supp
          rw [← hx_supp, Finset.card_empty] at hS_card; omega
        exact ⟨Units.mk0 a ha, rfl⟩
    rw [← hbij, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_units]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  congr 1
  have hdisj : ((Finset.Icc (max d (i - t)) i : Set ℕ)).PairwiseDisjoint fun j ↦
      ((C : Set (ι → F)).supportBlocks j).filter fun S ↦ #(S ∩ T) = j - (i - t) :=
    fun j₁ _ j₂ _ hj_ne ↦ Finset.disjoint_left.mpr fun S h₁ h₂ ↦ hj_ne <|
      (Set.card_of_mem_supportBlocks (Finset.mem_filter.mp h₁).1).symm.trans
        (Set.card_of_mem_supportBlocks (Finset.mem_filter.mp h₂).1)
  rw [Finset.card_biUnion hdisj, ← Finset.insert_right_Ico (max_le hmin (Nat.sub_le i t)),
    Finset.sum_insert Finset.right_notMem_Ico, add_comm]
  congr 2; ext S; simp only [Finset.mem_filter]
  refine and_congr_right fun _ ↦ ?_
  rw [show i - (i - t) = t by omega]
  refine ⟨fun hinter ↦ ?_, fun hTS ↦ by rw [Finset.inter_eq_right.mpr hTS, hT]⟩
  exact Finset.eq_of_subset_of_card_le (Finset.inter_subset_right : S ∩ T ⊆ T) (by omega) ▸
    Finset.inter_subset_left

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]

/-- **Assmus–Mattson theorem (primal code, weight-bound form)**: let `C` be a linear code over a
finite field `F` of minimum distance at least `d` and dual minimum distance at least `d'`. Suppose
`t < d'` and every nonzero codeword `c ∈ C` of weight at most `|ι| - t` has weight in `W` with
`#W ≤ d' - t`. Then for every weight `w` of `C` with `t ≤ w ≤ |ι| - t` and
`(|F| - 2) * w < (|F| - 1) * d`, `(C : Set _).supportBlocks w` forms a simple
`t`-(|ι|, w, #(supportBlocks w) * C(w, t) / C(|ι|, t)) design. -/
theorem Submodule.assmus_mattson_of_weight_bound (C : Submodule F (ι → F))
    {t d d' w : ℕ} {W : Finset ℕ}
    (hd : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x)
    (hd' : ∀ y ∈ Submodule.euclideanDual C, y ≠ 0 → d' ≤ hammingNorm y) (ht : t < d')
    (hW_cover : ∀ c ∈ C, c ≠ 0 → hammingNorm c ≤ Fintype.card ι - t → hammingNorm c ∈ W)
    (hW_card : #W ≤ d' - t) (hw_lo : t ≤ w) (hw_hi : w ≤ Fintype.card ι - t)
    (hw_bound : (Fintype.card F - 2) * w < (Fintype.card F - 1) * d)
    (hw_ne : (C : Set (ι → F)).weightDistribution w ≠ 0) :
    ((C : Set (ι → F)).supportBlocks w).IsTDesign t (Fintype.card ι) w
      (#((C : Set (ι → F)).supportBlocks w) * w.choose t / (Fintype.card ι).choose t) := by
  classical
  set B := (C : Set (ι → F)).supportBlocks w
  have hB : B.Nonempty := Set.supportBlocks_nonempty_iff.mpr hw_ne
  have hk : ∀ β ∈ B, #β = w := fun _ hβ ↦ Set.card_of_mem_supportBlocks hβ
  have hw_le_card : w ≤ Fintype.card ι := by
    obtain ⟨β, hβ⟩ := hB; rw [← hk β hβ]; exact β.card_le_univ
  have htv : t ≤ Fintype.card ι := le_trans hw_lo hw_le_card
  have hdes : ∃ l : ℕ, B.IsTDesign t (Fintype.card ι) w l := by
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · refine ⟨_, Finset.isTDesign_of_card_filter_subset_eq rfl hB hw_lo hk fun T₁ T₂ hT₁ hT₂ ↦ ?_⟩
      rw [Finset.card_eq_zero.mp hT₁, Finset.card_eq_zero.mp hT₂]
    · have hw_pos : 1 ≤ w := le_trans ht_pos hw_lo
      obtain ⟨β, hβ⟩ := hB
      have hBc_ne : B.complBlocks.Nonempty :=
        ⟨βᶜ, Finset.mem_complBlocks.mpr (by rwa [compl_compl])⟩
      have hBc_card : ∀ γ ∈ B.complBlocks, #γ = Fintype.card ι - w := fun γ hγ ↦ by
        have hcard := Set.card_of_mem_supportBlocks (Finset.mem_complBlocks.mp hγ)
        have hsum := Finset.card_add_card_compl γ; omega
      have hconst : ∀ T₁ T₂ : Finset ι, #T₁ = t → #T₂ = t →
          #(B.complBlocks.filter (T₁ ⊆ ·)) = #(B.complBlocks.filter (T₂ ⊆ ·)) :=
        fun T₁ T₂ hT₁ hT₂ ↦ by
          have heq₁ := card_filter_complBlocks_mul_eq C hd hw_pos hw_bound T₁
          have heq₂ := card_filter_complBlocks_mul_eq C hd hw_pos hw_bound T₂
          have hwt_eq :=
            (C.weightDistribution_shorten_and_puncture_compl_eq hd' ht hW_cover hW_card hT₁ hT₂).1 w
          exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt Fintype.one_lt_card)
            ((heq₁.trans hwt_eq).trans heq₂.symm)
      have hBc := Finset.isTDesign_of_card_filter_subset_eq
        rfl hBc_ne (by omega : t ≤ Fintype.card ι - w) hBc_card hconst
      have hcomp := hBc.complBlocks htv (by omega)
      rw [Finset.complBlocks_complBlocks, Nat.sub_sub_self hw_le_card] at hcomp
      exact ⟨_, hcomp⟩
  obtain ⟨l, hl⟩ := hdes
  have hmul := hl.card_mul_choose_eq
  have hl_eq : l = #B * w.choose t / (Fintype.card ι).choose t :=
    Nat.eq_div_of_mul_eq_left (Nat.choose_pos htv).ne' hmul.symm
  exact hl_eq ▸ hl

/-- **Assmus–Mattson theorem (dual complement blocks)**: if `1 ≤ t < d(C)` and at most `d(C) - t`
nonzero weights of `euclideanDual C` lie in `1, ..., |ι| - t`, then for every weight `i` with
`d(C⊥) ≤ i ≤ min (|ι| - t) (C⊥.assmusMattsonBound)` and nonzero dual weight count, the complement
family `(((euclideanDual C : Set _).supportBlocks i).complBlocks)` forms a simple
$t$-`(|ι|, |ι| - i, l')` design. -/
theorem Submodule.assmus_mattson_dual_complBlocks (C : Submodule F (ι → F)) {t i : ℕ} (ht : 1 ≤ t)
    (htd : t < (C : Set (ι → F)).hammingMinDist)
    (hs : #((Finset.Icc 1 (Fintype.card ι - t)).filter fun j ↦
      (Submodule.euclideanDual C : Set (ι → F)).weightDistribution j ≠ 0) ≤
        (C : Set (ι → F)).hammingMinDist - t)
    (hmin : (Submodule.euclideanDual C : Set (ι → F)).hammingMinDist ≤ i)
    (hi : i ≤ min (Fintype.card ι - t) (Submodule.euclideanDual C).assmusMattsonBound)
    (hAi : (Submodule.euclideanDual C : Set (ι → F)).weightDistribution i ≠ 0) :
    ∃ l' : ℕ, (((Submodule.euclideanDual C : Set (ι → F)).supportBlocks i).complBlocks).IsTDesign
      t (Fintype.card ι) (Fintype.card ι - i) l' := by
  classical
  set C' := Submodule.euclideanDual C
  set B := (C' : Set (ι → F)).supportBlocks i
  have hd_dual := one_le_hammingMinDist_euclideanDual_of_lt C ht htd
  have hi_pos : 1 ≤ i := le_trans hd_dual hmin
  have hi_sub : i ≤ Fintype.card ι - t := (le_min_iff.mp hi).1
  have hi_bound : (Fintype.card F - 2) * i <
      (Fintype.card F - 1) * (C' : Set (ι → F)).hammingMinDist :=
    (sub_div_lt_iff_mul_lt Fintype.one_lt_card).mp
      (C'.sub_div_lt_hammingMinDist_of_le_assmusMattsonBound hd_dual (le_min_iff.mp hi).2)
  have htv : t ≤ Fintype.card ι :=
    le_of_lt (lt_of_lt_of_le htd (Set.hammingMinDist_le_card (C := (C : Set (ι → F)))))
  obtain ⟨β, hβ⟩ := Set.supportBlocks_nonempty_iff.mpr hAi
  have hBc_ne : B.complBlocks.Nonempty :=
    ⟨βᶜ, Finset.mem_complBlocks.mpr (by rwa [compl_compl])⟩
  have hBc_card : ∀ γ ∈ B.complBlocks, #γ = Fintype.card ι - i := fun γ hγ ↦ by
    have hcard := Set.card_of_mem_supportBlocks (Finset.mem_complBlocks.mp hγ)
    have hsum := Finset.card_add_card_compl γ; omega
  let W := (Finset.Icc 1 (Fintype.card ι - t)).filter fun j ↦
    (C' : Set (ι → F)).weightDistribution j ≠ 0
  have hconst : ∀ T₁ T₂ : Finset ι, #T₁ = t → #T₂ = t →
      #(B.complBlocks.filter (T₁ ⊆ ·)) = #(B.complBlocks.filter (T₂ ⊆ ·)) := fun T₁ T₂ hT₁ hT₂ ↦ by
    have heq₁ := card_filter_complBlocks_mul_eq C'
      (fun _ hx hx0 ↦ Set.hammingMinDist_le_hammingNorm C'.zero_mem hx hx0) hi_pos hi_bound T₁
    have heq₂ := card_filter_complBlocks_mul_eq C'
      (fun _ hx hx0 ↦ Set.hammingMinDist_le_hammingNorm C'.zero_mem hx hx0) hi_pos hi_bound T₂
    have hwt_eq := (C'.weightDistribution_shorten_and_puncture_compl_eq (W := W)
      (fun y hy hy0 ↦ Set.hammingMinDist_le_hammingNorm C.zero_mem
        ((Submodule.euclideanDual_euclideanDual C) ▸ hy) hy0) htd
      (fun c hc hc0 hcle ↦ Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨hammingNorm_pos_iff.mpr hc0, hcle⟩,
        (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mpr ⟨c, hc, rfl⟩⟩)
      hs hT₁ hT₂).1 i
    exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt Fintype.one_lt_card)
      ((heq₁.trans hwt_eq).trans heq₂.symm)
  exact ⟨_, Finset.isTDesign_of_card_filter_subset_eq rfl hBc_ne (by omega) hBc_card hconst⟩

/-- **Assmus–Mattson theorem (dual support blocks)**: adding `t ≤ i` to the hypotheses of
`Submodule.assmus_mattson_dual_complBlocks`, the dual support block family
`((euclideanDual C : Set _).supportBlocks i)` itself forms a simple $t$-`(|ι|, i, l)` design. -/
theorem Submodule.assmus_mattson_dual (C : Submodule F (ι → F)) {t i : ℕ} (ht : 1 ≤ t)
    (htd : t < (C : Set (ι → F)).hammingMinDist)
    (hs : #((Finset.Icc 1 (Fintype.card ι - t)).filter fun j ↦
      (Submodule.euclideanDual C : Set (ι → F)).weightDistribution j ≠ 0) ≤
        (C : Set (ι → F)).hammingMinDist - t)
    (hti : t ≤ i) (hmin : (Submodule.euclideanDual C : Set (ι → F)).hammingMinDist ≤ i)
    (hi : i ≤ min (Fintype.card ι - t) (Submodule.euclideanDual C).assmusMattsonBound)
    (hAi : (Submodule.euclideanDual C : Set (ι → F)).weightDistribution i ≠ 0) :
    ∃ l : ℕ, ((Submodule.euclideanDual C : Set (ι → F)).supportBlocks i).IsTDesign
      t (Fintype.card ι) i l := by
  obtain ⟨l', hl'⟩ := C.assmus_mattson_dual_complBlocks ht htd hs hmin hi hAi
  have htv : t ≤ Fintype.card ι :=
    le_of_lt (lt_of_lt_of_le htd (Set.hammingMinDist_le_card (C := (C : Set (ι → F)))))
  have hi_le : i ≤ Fintype.card ι := le_trans (le_min_iff.mp hi).1 (Nat.sub_le _ _)
  have hcomp := hl'.complBlocks htv (by omega)
  rw [Finset.complBlocks_complBlocks, Nat.sub_sub_self hi_le] at hcomp
  exact ⟨_, hcomp⟩

/-- **Assmus–Mattson theorem (dual code, weight-bound form)**: under the hypotheses of
`Submodule.assmus_mattson_of_weight_bound`, for every weight `w'` of `Submodule.euclideanDual C`
with `t ≤ w'` and `(|F| - 2) * w' < (|F| - 1) * d'`,
`((Submodule.euclideanDual C : Set _).supportBlocks w')` forms a simple
`t`-(|ι|, w', #(supportBlocks w') * C(w', t) / C(|ι|, t)) design. -/
theorem Submodule.assmus_mattson_euclideanDual_of_weight_bound (C : Submodule F (ι → F))
    {t d' w' : ℕ} {W : Finset ℕ}
    (hd' : ∀ y ∈ Submodule.euclideanDual C, y ≠ 0 → d' ≤ hammingNorm y) (ht : t < d')
    (hW_cover : ∀ c ∈ C, c ≠ 0 → hammingNorm c ≤ Fintype.card ι - t → hammingNorm c ∈ W)
    (hW_card : #W ≤ d' - t) (hw_lo : t ≤ w')
    (hw_bound : (Fintype.card F - 2) * w' < (Fintype.card F - 1) * d')
    (hw_ne : (Submodule.euclideanDual C : Set (ι → F)).weightDistribution w' ≠ 0) :
    ((Submodule.euclideanDual C : Set (ι → F)).supportBlocks w').IsTDesign t (Fintype.card ι) w'
      (#((Submodule.euclideanDual C : Set (ι → F)).supportBlocks w') *
        w'.choose t / (Fintype.card ι).choose t) := by
  classical
  set D := Submodule.euclideanDual C
  have hdes : ∃ l : ℕ, ((D : Set (ι → F)).supportBlocks w').IsTDesign t (Fintype.card ι) w' l := by
    have hind : ∀ i : ℕ, t ≤ i → (Fintype.card F - 2) * i < (Fintype.card F - 1) * d' →
        (D : Set (ι → F)).weightDistribution i ≠ 0 →
        ∃ l : ℕ, ((D : Set (ι → F)).supportBlocks i).IsTDesign t (Fintype.card ι) i l := by
      intro i
      induction i using Nat.strong_induction_on with
      | ind i ih =>
        intro hi_lo hi_bound hi_ne
        set B_i := (D : Set (ι → F)).supportBlocks i
        have hne : B_i.Nonempty := Set.supportBlocks_nonempty_iff.mpr hi_ne
        have hk : ∀ β ∈ B_i, #β = i := fun _ hβ ↦ Set.card_of_mem_supportBlocks hβ
        rcases Nat.eq_zero_or_pos t with rfl | ht_pos
        · refine ⟨_, Finset.isTDesign_of_card_filter_subset_eq rfl hne hi_lo hk
            fun T₁ T₂ hT₁ hT₂ ↦ ?_⟩
          rw [Finset.card_eq_zero.mp hT₁, Finset.card_eq_zero.mp hT₂]
        · have hi_pos : 1 ≤ i := le_trans ht_pos hi_lo
          obtain ⟨y₀, hy₀D, hy₀w⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mp hi_ne
          have hmin : d' ≤ i := hy₀w ▸ hd' y₀ hy₀D (hammingNorm_pos_iff.mp (hy₀w ▸ hi_pos))
          have hconst : ∀ T₁ T₂ : Finset ι, #T₁ = t → #T₂ = t →
              #(B_i.filter (T₁ ⊆ ·)) = #(B_i.filter (T₂ ⊆ ·)) := fun T₁ T₂ hT₁ hT₂ ↦ by
            have hwt_eq := (C.weightDistribution_shorten_and_puncture_compl_eq
              hd' ht hW_cover hW_card hT₁ hT₂).2 (i - t)
            rw [weightDistribution_puncture_compl_eq_sum_supportBlocks D hd' ht hmin
                hi_bound hT₁,
              weightDistribution_puncture_compl_eq_sum_supportBlocks D hd' ht hmin
                hi_bound hT₂] at hwt_eq
            have hsum_eq :=
              Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt Fintype.one_lt_card) hwt_eq
            have hlow_eq :
                ∑ j ∈ Finset.Ico (max d' (i - t)) i,
                  #(((D : Set (ι → F)).supportBlocks j).filter fun S ↦
                    #(S ∩ T₁) = j - (i - t)) =
                ∑ j ∈ Finset.Ico (max d' (i - t)) i,
                  #(((D : Set (ι → F)).supportBlocks j).filter fun S ↦
                    #(S ∩ T₂) = j - (i - t)) := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              rw [Finset.mem_Ico] at hj
              by_cases hAj : (D : Set (ι → F)).weightDistribution j = 0
              · have hempty : (D : Set (ι → F)).supportBlocks j = ∅ :=
                  Finset.not_nonempty_iff_eq_empty.mp
                    (mt Set.supportBlocks_nonempty_iff.mp (not_not.mpr hAj))
                simp [hempty]
              · have hj_bound : (Fintype.card F - 2) * j < (Fintype.card F - 1) * d' :=
                  lt_of_le_of_lt (Nat.mul_le_mul_left _ hj.2.le) hi_bound
                obtain ⟨_, hl_j⟩ := ih j hj.2
                  (le_trans (le_of_lt ht) (le_of_max_le_left hj.1)) hj_bound hAj
                exact hl_j.card_filter_card_inter_eq hT₁ hT₂ (j - (i - t))
            exact Nat.add_left_cancel (hlow_eq ▸ hsum_eq)
          exact ⟨_, Finset.isTDesign_of_card_filter_subset_eq rfl hne hi_lo hk hconst⟩
    exact hind w' hw_lo hw_bound hw_ne
  obtain ⟨l, hl⟩ := hdes
  have htv : t ≤ Fintype.card ι := by
    obtain ⟨β, hβ⟩ := Set.supportBlocks_nonempty_iff.mpr hw_ne
    have hcard := Set.card_of_mem_supportBlocks hβ
    exact le_trans hw_lo (hcard ▸ β.card_le_univ)
  have hl_eq : l = #((D : Set (ι → F)).supportBlocks w') * w'.choose t /
      (Fintype.card ι).choose t :=
    Nat.eq_div_of_mul_eq_left (Nat.choose_pos htv).ne' hl.card_mul_choose_eq.symm
  exact hl_eq ▸ hl

/-- **Assmus–Mattson theorem (primal support blocks)**: if `1 ≤ t < d(C)` and at most `d(C) - t`
nonzero weights of `euclideanDual C` lie in `1, ..., |ι| - t`, then for every weight `i` with
`d(C) ≤ i ≤ C.assmusMattsonBound` and nonzero weight count, `((C : Set _).supportBlocks i)` forms
a simple $t$-`(|ι|, i, l)` design. -/
theorem Submodule.assmus_mattson_primal (C : Submodule F (ι → F)) {t i : ℕ} (ht : 1 ≤ t)
    (htd : t < (C : Set (ι → F)).hammingMinDist)
    (hs : #((Finset.Icc 1 (Fintype.card ι - t)).filter fun j ↦
      (Submodule.euclideanDual C : Set (ι → F)).weightDistribution j ≠ 0) ≤
        (C : Set (ι → F)).hammingMinDist - t)
    (hmin : (C : Set (ι → F)).hammingMinDist ≤ i) (hi : i ≤ C.assmusMattsonBound)
    (hAi : (C : Set (ι → F)).weightDistribution i ≠ 0) :
    ∃ l : ℕ, ((C : Set (ι → F)).supportBlocks i).IsTDesign t (Fintype.card ι) i l := by
  have hd_pos : 1 ≤ (C : Set (ι → F)).hammingMinDist := le_trans ht (le_of_lt htd)
  have hi_bound : (Fintype.card F - 2) * i <
      (Fintype.card F - 1) * (C : Set (ι → F)).hammingMinDist :=
    (sub_div_lt_iff_mul_lt Fintype.one_lt_card).mp
      (C.sub_div_lt_hammingMinDist_of_le_assmusMattsonBound hd_pos hi)
  let W := (Finset.Icc 1 (Fintype.card ι - t)).filter fun j ↦
    (Submodule.euclideanDual C : Set (ι → F)).weightDistribution j ≠ 0
  have hdes := Submodule.assmus_mattson_euclideanDual_of_weight_bound (Submodule.euclideanDual C)
    (d' := (C : Set (ι → F)).hammingMinDist) (w' := i) (W := W)
    (fun y hy hy0 ↦ Set.hammingMinDist_le_hammingNorm C.zero_mem
      ((Submodule.euclideanDual_euclideanDual C) ▸ hy) hy0)
    htd
    (fun c hc hc0 hcle ↦ Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hammingNorm_pos_iff.mpr hc0, hcle⟩,
      (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mpr ⟨c, hc, rfl⟩⟩)
    hs (le_trans (le_of_lt htd) hmin) hi_bound
    (by simpa [Submodule.euclideanDual_euclideanDual] using hAi)
  exact ⟨_, by simpa [Submodule.euclideanDual_euclideanDual] using hdes⟩

end MainTheorems

/-! ### 4. Concrete `[6, 1, 6]_2` repetition-code witnesses and dual `t ≤ i` sharpness -/

section ConcreteWitnesses

private abbrev repSix : Submodule (ZMod 2) (Fin 6 → ZMod 2) :=
  Submodule.span (ZMod 2) {(1 : Fin 6 → ZMod 2)}

private lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma mem_repSix_iff {x : Fin 6 → ZMod 2} : x ∈ repSix ↔ x = 0 ∨ x = 1 := by
  rw [Submodule.mem_span_singleton]
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, ?_⟩
  · rcases zmod_two_eq_zero_or_one a with rfl | rfl <;> [exact Or.inl (ha ▸ zero_smul _ _);
      exact Or.inr (ha ▸ one_smul _ _)]
  · rintro (rfl | rfl) <;> [exact ⟨0, zero_smul _ _⟩; exact ⟨1, one_smul _ _⟩]

private lemma hammingMinDist_repSix : (repSix : Set (Fin 6 → ZMod 2)).hammingMinDist = 6 := by
  have h1_mem : (1 : Fin 6 → ZMod 2) ∈ repSix := Submodule.subset_span (Set.mem_singleton _)
  have h1_ne : (1 : Fin 6 → ZMod 2) ≠ 0 := by decide
  have hne_bot : repSix.toAddSubgroup ≠ ⊥ := fun hbot ↦ h1_ne <| by
    have hmem : (1 : Fin 6 → ZMod 2) ∈ repSix.toAddSubgroup := h1_mem; rwa [hbot] at hmem
  apply le_antisymm
  · exact (Set.hammingMinDist_le_hammingNorm repSix.zero_mem h1_mem h1_ne).trans_eq (by decide)
  · rw [show (repSix : Set (Fin 6 → ZMod 2)) = (repSix.toAddSubgroup : Set _) from rfl,
      Set.le_hammingMinDist_iff_hammingNorm hne_bot]
    intro x hx hx0
    rw [(mem_repSix_iff.mp hx).resolve_left hx0]; decide

private lemma mem_euclideanDual_repSix_iff {y : Fin 6 → ZMod 2} :
    y ∈ Submodule.euclideanDual repSix ↔ (hammingNorm y : ZMod 2) = 0 := by
  have hsum : (∑ j : Fin 6, y j) = (hammingNorm y : ZMod 2) := by
    rw [hammingNorm, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases zmod_two_eq_zero_or_one (y j) with hj | hj <;> simp [hj]
  rw [Submodule.mem_euclideanDual_span, Set.forall_mem_singleton, dotProduct]
  simp [one_mul, hsum]

private lemma dual_weight_filter_le_repSix :
    #((Finset.Icc 1 (Fintype.card (Fin 6) - 3)).filter fun j ↦
      (Submodule.euclideanDual repSix : Set (Fin 6 → ZMod 2)).weightDistribution j ≠ 0) ≤
      (repSix : Set (Fin 6 → ZMod 2)).hammingMinDist - 3 := by
  rw [hammingMinDist_repSix, Fintype.card_fin]
  have hsub : ((Finset.Icc 1 3).filter fun j ↦
      (Submodule.euclideanDual repSix : Set (Fin 6 → ZMod 2)).weightDistribution j ≠ 0) ⊆ {2} := by
    intro j hj
    obtain ⟨hj_Icc, hj_ne⟩ := Finset.mem_filter.mp hj
    obtain ⟨y, hy, hwt⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mp hj_ne
    have hdiv : 2 ∣ j :=
      (ZMod.natCast_eq_zero_iff j 2).mp (hwt ▸ mem_euclideanDual_repSix_iff.mp hy)
    rw [Finset.mem_Icc] at hj_Icc; rw [Finset.mem_singleton]; omega
  exact (Finset.card_le_card hsub).trans (by decide)

/-- On the binary $[6, 1, 6]_2$ repetition code `span (ZMod 2) {1}` in `Fin 6 → ZMod 2`, the
Assmus–Mattson dual-weight hypothesis holds at `t = 3`, and the weight-$6$ support block family
forms both a $6$-$(6, 6, 1)$ design and a $3$-$(6, 6, 1)$ design. -/
theorem PaperLib.assmus_mattson_primal_repetition_fin_six_zmod_two :
    #((Finset.Icc 1 (Fintype.card (Fin 6) - 3)).filter fun j ↦
      (Submodule.euclideanDual (Submodule.span (ZMod 2) {(1 : Fin 6 → ZMod 2)}) :
        Set (Fin 6 → ZMod 2)).weightDistribution j ≠ 0) ≤
      ((Submodule.span (ZMod 2) {(1 : Fin 6 → ZMod 2)} :
        Submodule (ZMod 2) (Fin 6 → ZMod 2)) : Set (Fin 6 → ZMod 2)).hammingMinDist - 3 ∧
    (((Submodule.span (ZMod 2) {(1 : Fin 6 → ZMod 2)} :
        Submodule (ZMod 2) (Fin 6 → ZMod 2)) :
      Set (Fin 6 → ZMod 2)).supportBlocks 6).IsTDesign 6 6 6 1 ∧
    (((Submodule.span (ZMod 2) {(1 : Fin 6 → ZMod 2)} :
        Submodule (ZMod 2) (Fin 6 → ZMod 2)) :
      Set (Fin 6 → ZMod 2)).supportBlocks 6).IsTDesign 3 6 6 1 := by
  have hblocks : ((repSix : Set (Fin 6 → ZMod 2)).supportBlocks 6) =
      (Finset.univ : Finset (Fin 6)).powersetCard 6 := by
    apply Finset.Subset.antisymm (Set.supportBlocks_subset_powersetCard _ 6)
    intro S hS
    rcases Finset.eq_univ_of_card S (Finset.mem_powersetCard.mp hS).2 with rfl
    refine Set.mem_supportBlocks.mpr ⟨by simp, 1, Submodule.subset_span (Set.mem_singleton _), ?_⟩
    ext j; simp
  refine ⟨dual_weight_filter_le_repSix, ?_, ?_⟩ <;> rw [hblocks]
  · simpa using Finset.isTDesign_powersetCard_univ (V := Fin 6) (t := 6) (k := 6)
      (by decide) (by decide)
  · simpa using Finset.isTDesign_powersetCard_univ (V := Fin 6) (t := 3) (k := 6)
      (by decide) (by decide)

/-- Sharpness of the hypothesis `t ≤ i` in `Submodule.assmus_mattson_dual`: for the binary
$[6, 1, 6]_2$ repetition code `C = span (ZMod 2) {1}` at `t = 3` and dual weight `i = 2`, all
hypotheses of `Submodule.assmus_mattson_dual_complBlocks` hold and the complemented dual blocks
form a $3$-$(6, 4, 3)$ design, whereas `((euclideanDual C : Set _).supportBlocks 2)` is not a
$3$-design for any index `l`. -/
theorem PaperLib.assmus_mattson_dual_sharpness_fin_six_zmod_two :
    ((((Submodule.euclideanDual (Submodule.span (ZMod 2) {(1 : Fin 6 → ZMod 2)}) :
        Set (Fin 6 → ZMod 2)).supportBlocks 2).complBlocks).IsTDesign 3 6 4 3) ∧
    ¬ ∃ l : ℕ, ((Submodule.euclideanDual (Submodule.span (ZMod 2) {(1 : Fin 6 → ZMod 2)}) :
        Set (Fin 6 → ZMod 2)).supportBlocks 2).IsTDesign 3 6 2 l := by
  have hblocks₂ : ((Submodule.euclideanDual repSix : Set (Fin 6 → ZMod 2)).supportBlocks 2) =
      (Finset.univ : Finset (Fin 6)).powersetCard 2 := by
    apply Finset.Subset.antisymm (Set.supportBlocks_subset_powersetCard _ 2)
    intro S hS
    have hScard : #S = 2 := (Finset.mem_powersetCard.mp hS).2
    let y : Fin 6 → ZMod 2 := fun j ↦ if j ∈ S then 1 else 0
    have hy_supp : Function.hammingSupport y = S := by ext j; simp [y]
    have hy_wt : hammingNorm y = 2 := by rw [← Function.card_hammingSupport, hy_supp, hScard]
    exact Set.mem_supportBlocks.mpr ⟨hScard, y,
      mem_euclideanDual_repSix_iff.mpr (by rw [hy_wt]; decide), hy_supp⟩
  constructor
  · have hcompl₄ : ((Finset.univ : Finset (Fin 6)).powersetCard 2).complBlocks =
        (Finset.univ : Finset (Fin 6)).powersetCard 4 := by
      ext γ
      rw [Finset.mem_complBlocks, Finset.mem_powersetCard, Finset.mem_powersetCard]
      simp only [Finset.subset_univ, true_and]
      have hsum := Finset.card_add_card_compl γ; rw [Fintype.card_fin] at hsum; omega
    rw [hblocks₂, hcompl₄]
    simpa using Finset.isTDesign_powersetCard_univ (V := Fin 6) (t := 3) (k := 4)
      (by decide) (by decide)
  · rintro ⟨l, hl⟩
    obtain ⟨htk, -⟩ := hl.le_of_isTDesign (by decide)
    omega

end ConcreteWitnesses
