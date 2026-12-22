module

public import PaperLib.NumberTheory.Sieve.CoprimeMatching.Basic

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-$n$ Verification and High-Threshold Coprime Partner Bounds

This module proves the small-$n$ and large-$m$ coprime partner count bounds:
* `Nat.le_card_filter_coprimeIntervalLB_of_lt_300`: for $0 \le m < n < 300$, at least $m + 1$
  indices $0 \le i < n$ satisfy `n - m ≤ coprimeIntervalLB n (2 * i + 1)`.
* `Nat.le_card_filter_coprimeIntervalLB_of_large_m`: for $300 \le n$ and $m < n$ with
  $n \le 2m$, at least $m + 1$ indices $0 \le i < n$ satisfy
  `n - m ≤ coprimeIntervalLB n (2 * i + 1)`.

## Main declarations

- `Nat.le_card_filter_coprimeIntervalLB_of_lt_300`
- `Nat.le_card_filter_coprimeIntervalLB_of_large_m`

## References

* Holly Carter, N. Bradley Fox, *Odd Prime Graph Labelings*, arXiv:2208.08488 (2022) (source
  licensed under CC BY 4.0).
-/

public section

namespace Nat

/-! ### Small-$n$ Certified Verification ($n < 300$) -/

private def oddSmallPrimeBlocks : List (List (List ℕ)) :=
  [ [[], [3], [5], [7], [3], [11], [13], [3, 5], [17], [19],
     [3, 7], [23], [5], [3], [29], [31], [3, 11], [5, 7], [37], [3, 13]],
    [[41], [43], [3, 5], [47], [7], [3, 17], [53], [5, 11], [3, 19], [59],
     [61], [3, 7], [5, 13], [67], [3, 23], [71], [73], [3, 5], [7, 11], [79]],
    [[3], [83], [5, 17], [3, 29], [89], [7, 13], [3, 31], [5, 19], [97], [3, 11],
     [101], [103], [3, 5, 7], [107], [109], [3, 37], [113], [5, 23], [3, 13], [7, 17]],
    [[11], [3, 41], [5], [127], [3, 43], [131], [7, 19], [3, 5], [137], [139],
     [3, 47], [11, 13], [5, 29], [3, 7], [149], [151], [3, 17], [5, 31], [157], [3, 53]],
    [[7, 23], [163], [3, 5, 11], [167], [13], [3, 19], [173], [5, 7], [3, 59], [179],
     [181], [3, 61], [5, 37], [11, 17], [3, 7], [191], [193], [3, 5, 13], [197], [199]],
    [[3, 67], [7, 29], [5, 41], [3, 23], [11, 19], [211], [3, 71], [5, 43], [7, 31], [3, 73],
     [13, 17], [223], [3, 5], [227], [229], [3, 7, 11], [233], [5, 47], [3, 79], [239]],
    [[241], [3], [5, 7], [13, 19], [3, 83], [251], [11, 23], [3, 5, 17], [257], [7, 37],
     [3, 29], [263], [5, 53], [3, 89], [269], [271], [3, 7, 13], [5, 11], [277], [3, 31]],
    [[281], [283], [3, 5, 19], [7, 41], [17], [3, 97], [293], [5, 59], [3, 11], [13, 23],
     [7, 43], [3, 101], [5, 61], [307], [3, 103], [311], [313], [3, 5, 7], [317], [11, 29]],
    [[3, 107], [17, 19], [5, 13], [3, 109], [7, 47], [331], [3, 37], [5, 67], [337], [3, 113],
     [11, 31], [7], [3, 5, 23], [347], [349], [3, 13], [353], [5, 71], [3, 7, 17], [359]],
    [[19], [3, 11], [5, 73], [367], [3, 41], [7, 53], [373], [3, 5], [13, 29], [379],
     [3, 127], [383], [5, 7, 11], [3, 43], [389], [17, 23], [3, 131], [5, 79], [397], [3, 7, 19]],
    [[401], [13, 31], [3, 5], [11, 37], [409], [3, 137], [7, 59], [5, 83], [3, 139], [419],
     [421], [3, 47], [5, 17], [7, 61], [3, 11, 13], [431], [433], [3, 5, 29], [19, 23], [439]],
    [[3, 7], [443], [5, 89], [3, 149], [449], [11, 41], [3, 151], [5, 7, 13], [457], [3, 17],
     [461], [463], [3, 5, 31], [467], [7, 67], [3, 157], [11, 43], [5, 19], [3, 53], [479]],
    [[13, 37], [3, 7, 23], [5, 97], [487], [3, 163], [491], [17, 29], [3, 5, 11], [7, 71], [499],
     [3, 167], [503], [5, 101], [3, 13], [509], [7, 73], [3, 19], [5, 103], [11, 47], [3, 173]],
    [[521], [523], [3, 5, 7], [17, 31], [23], [3, 59], [13, 41], [5, 107], [3, 179], [7, 11],
     [541], [3, 181], [5, 109], [547], [3, 61], [19, 29], [7, 79], [3, 5, 37], [557], [13, 43]],
    [[3, 11, 17], [563], [5, 113], [3, 7], [569], [571], [3, 191], [5, 23], [577], [3, 193],
     [7, 83], [11, 53], [3, 5, 13], [587], [19, 31], [3, 197], [593], [5, 7, 17], [3, 199], [599]]
  ]

private def listS (n : ℕ) : List ℕ → ℕ
  | [] => 0
  | [p] => (n + p - 1) / p
  | [p, q] => (n + p - 1) / p + (n + q - 1) / q
  | [p, q, r] => (n + p - 1) / p + (n + q - 1) / q + (n + r - 1) / r
  | ps => (ps.map (fun p ↦ (n + p - 1) / p)).sum

private lemma listS_eq_sum (n : ℕ) (ps : List ℕ) :
    listS n ps = (ps.map (fun p ↦ (n + p - 1) / p)).sum := by
  rcases ps with _ | ⟨p, _ | ⟨q, _ | ⟨r, _ | _⟩⟩⟩ <;> simp [listS, add_assoc]

private lemma listS_mono {n m : ℕ} (hnm : n ≤ m) (ps : List ℕ) : listS n ps ≤ listS m ps := by
  simp only [listS_eq_sum]
  induction ps with
  | nil => simp
  | cons _ _ ih =>
    simpa [List.map_cons, List.sum_cons] using Nat.add_le_add (Nat.div_le_div_right (by omega)) ih

private def checkNoDivBelow (p : ℕ) : ℕ → Bool
  | 0 | 1 => true
  | d + 1 => (decide (p ≤ d + 1) || decide (p % (d + 1) ≠ 0)) && checkNoDivBelow p d

private def isPrimeSmall (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p < 625) && checkNoDivBelow p 24

private def checkSortedStrict : List ℕ → Bool
  | [] | [_] => true
  | a :: b :: rest => decide (a < b) && checkSortedStrict (b :: rest)

private def checkAllPrimeDvd (d : ℕ) : List ℕ → Bool
  | [] => true
  | p :: rest => isPrimeSmall p && decide (d % p = 0) && checkAllPrimeDvd d rest

private def checkPFBlock : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | i, ps :: rest =>
    checkSortedStrict ps && checkAllPrimeDvd (2 * i + 1) ps &&
      decide ((ps.prod ^ 6) % (2 * i + 1) = 0) && decide (listS 299 ps < 256) &&
      checkPFBlock (i + 1) rest

private def checkPFBlocks : ℕ → List (List (List ℕ)) → Bool
  | _, [] => true
  | b, blk :: blks =>
    decide (blk.length = 20) && checkPFBlock (20 * b) blk && checkPFBlocks (b + 1) blks

private lemma oddSmallPrimeBlocks_len : oddSmallPrimeBlocks.length = 15 := by decide

private lemma oddSmallPrimeBlocks_ok : checkPFBlocks 0 oddSmallPrimeBlocks = true := by decide

private def nthDefault {α : Type} (d : α) : ℕ → List α → α
  | _, [] => d | 0, x :: _ => x | k + 1, _ :: xs => nthDefault d k xs

private def pfAt (i : ℕ) : List ℕ :=
  nthDefault [] (i % 20) (nthDefault [] (i / 20) oddSmallPrimeBlocks)

private lemma checkNoDivBelow_sound (p k : ℕ) (h : checkNoDivBelow p k = true) :
    ∀ d, 2 ≤ d → d ≤ k → d < p → ¬ d ∣ p := by
  induction k with
  | zero => intro _ _ hk; omega
  | succ k ih =>
    rcases k with _ | k; · intro _ _ hk; omega
    simp only [checkNoDivBelow, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    intro d hd hdk hdp hdvd; rcases eq_or_lt_of_le hdk with rfl | _
    · rcases h.1 with _ | hne <;> [omega; exact hne (Nat.mod_eq_zero_of_dvd hdvd)]
    · exact ih h.2 d hd (by omega) hdp hdvd

private lemma isPrimeSmall_sound {p : ℕ} (h : isPrimeSmall p = true) : p.Prime := by
  simp only [isPrimeSmall, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [Nat.prime_def_lt]; refine ⟨h.1.1, fun d hd_lt ⟨q, hq⟩ ↦ ?_⟩; by_contra hd1
  have hd2 : 2 ≤ d := by rcases d with _ | _ | _ <;> simp_all
  have hq2 : 2 ≤ q := by rcases q with _ | _ | _ <;> simp_all
  rcases (by by_contra hbig; push Not at hbig; nlinarith : d ≤ 24 ∨ q ≤ 24) with hd24 | hq24
  · exact checkNoDivBelow_sound p 24 h.2 d hd2 hd24 hd_lt ⟨q, hq⟩
  · exact checkNoDivBelow_sound p 24 h.2 q hq2 hq24 (by nlinarith) ⟨d, by linarith⟩

private lemma checkSortedStrict_pairwise {ps : List ℕ} (h : checkSortedStrict ps = true) :
    ps.Pairwise (· < ·) := by
  induction ps with
  | nil => exact .nil
  | cons _ rest ih =>
    rcases rest with _ | ⟨_, _⟩; · exact List.pairwise_singleton _ _
    simp only [checkSortedStrict, Bool.and_eq_true, decide_eq_true_eq] at h
    have hpw := ih h.2
    exact List.pairwise_cons.mpr ⟨fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ h.1)
      fun hx ↦ h.1.trans ((List.pairwise_cons.mp hpw).1 x hx), hpw⟩

private lemma checkAllPrimeDvd_sound {d : ℕ} {ps : List ℕ} (h : checkAllPrimeDvd d ps = true) :
    ∀ p ∈ ps, p.Prime ∧ p ∣ d := by
  induction ps with
  | nil => simp
  | cons _ _ ih =>
    simp only [checkAllPrimeDvd, Bool.and_eq_true, decide_eq_true_eq] at h
    intro q hq; rcases List.mem_cons.mp hq with rfl | hqr
    · exact ⟨isPrimeSmall_sound h.1.1, Nat.dvd_of_mod_eq_zero h.1.2⟩
    · exact ih h.2 q hqr

private lemma checkPFBlock_sound (base : ℕ) (blk : List (List ℕ))
    (h : checkPFBlock base blk = true) :
    ∀ j < blk.length, let ps := nthDefault [] j blk
      ps.Pairwise (· < ·) ∧ (∀ p ∈ ps, p.Prime ∧ p ∣ 2 * (base + j) + 1) ∧
        (2 * (base + j) + 1) ∣ ps.prod ^ 6 ∧ listS 299 ps < 256 := by
  induction blk generalizing base with
  | nil => simp
  | cons _ _ ih =>
    simp only [checkPFBlock, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨hsort, hpdvd⟩, hpow⟩, hlt⟩, hrest⟩; rintro (_ | j) hj
    · exact ⟨checkSortedStrict_pairwise hsort, checkAllPrimeDvd_sound hpdvd,
        Nat.dvd_of_mod_eq_zero hpow, hlt⟩
    · simpa [nthDefault, show base + 1 + j = base + (j + 1) by omega] using
        ih (base + 1) hrest j (Nat.succ_lt_succ_iff.mp hj)

private lemma checkPFBlocks_sound (b : ℕ) (blks : List (List (List ℕ)))
    (h : checkPFBlocks b blks = true) :
    ∀ q < blks.length, (nthDefault [] q blks).length = 20 ∧ ∀ r < 20,
      let ps := nthDefault [] r (nthDefault [] q blks)
      ps.Pairwise (· < ·) ∧ (∀ p ∈ ps, p.Prime ∧ p ∣ 2 * (20 * (b + q) + r) + 1) ∧
        (2 * (20 * (b + q) + r) + 1) ∣ ps.prod ^ 6 ∧ listS 299 ps < 256 := by
  induction blks generalizing b with
  | nil => simp
  | cons blk _ ih =>
    simp only [checkPFBlocks, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hlen, hblk⟩, hblks⟩; rintro (_ | q) hq
    · exact ⟨hlen, fun r hr ↦ by
        simpa [nthDefault] using checkPFBlock_sound (20 * b) blk hblk r (hlen ▸ hr)⟩
    · have hres := ih (b + 1) hblks q (Nat.succ_lt_succ_iff.mp hq)
      exact ⟨hres.1, fun r hr ↦ by
        simpa [nthDefault, show b + 1 + q = b + (q + 1) by omega] using hres.2 r hr⟩

private lemma pfAt_spec {i : ℕ} (hi : i < 300) :
    (pfAt i).Pairwise (· < ·) ∧ (∀ p ∈ pfAt i, p.Prime ∧ p ∣ 2 * i + 1) ∧
      (2 * i + 1) ∣ (pfAt i).prod ^ 6 ∧ listS 299 (pfAt i) < 256 := by
  have hq : i / 20 < oddSmallPrimeBlocks.length := by rw [oddSmallPrimeBlocks_len]; omega
  simpa [pfAt, show 20 * (i / 20) + i % 20 = i by omega] using
    (checkPFBlocks_sound 0 oddSmallPrimeBlocks oddSmallPrimeBlocks_ok (i / 20) hq).2
      (i % 20) (Nat.mod_lt i (by decide))

private lemma primeFactors_eq_pfAt {i : ℕ} (hi : i < 300) :
    (2 * i + 1).primeFactors = (pfAt i).toFinset := by
  rcases pfAt_spec hi with ⟨hpw, hall, hdvd, _⟩
  ext p; rw [Nat.mem_primeFactors, List.mem_toFinset]
  refine ⟨fun ⟨hp, hpd, _⟩ ↦ ?_, fun h ↦ ⟨(hall p h).1, (hall p h).2, by omega⟩⟩
  have hprod : (pfAt i).prod = ∏ x ∈ (pfAt i).toFinset, x := by
    simpa using (List.prod_toFinset (id : ℕ → ℕ) (hpw.imp ne_of_lt)).symm
  rcases (Prime.dvd_finsetProd_iff hp.prime _).mp
    (hp.dvd_of_dvd_pow (hpd.trans (hprod ▸ hdvd))) with ⟨q, hq, hpq⟩
  exact (((Nat.dvd_prime (hall q (List.mem_toFinset.mp hq)).1).mp hpq).resolve_left
    hp.ne_one) ▸ List.mem_toFinset.mp hq

private lemma listS_eq_primeCeilSum (n : ℕ) {i : ℕ} (hi : i < 300) :
    listS n (pfAt i) = primeCeilSum n (2 * i + 1) := by
  rw [listS_eq_sum, primeCeilSum_def, primeFactors_eq_pfAt hi,
    List.sum_toFinset _ ((pfAt_spec hi).1.imp ne_of_lt)]

private def pow2Small : ℕ → ℕ
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 32 | 6 => 64 | 7 => 128 | _ => 256

private lemma pow2Small_eq {d : ℕ} (hd : d ≤ 8) : pow2Small d = 2 ^ d := by
  rcases d with _ | _ | _ | _ | _ | _ | _ | _ | _ | d <;> first | rfl | omega

private inductive HistTree where
  | zero : HistTree | leaf : ℕ → HistTree | node : HistTree → HistTree → HistTree

private def HistTree.incr : ℕ → ℕ → HistTree → HistTree
  | 0, _, .zero => .leaf 1
  | 0, _, .leaf c => .leaf (c + 1)
  | d + 1, idx, .zero =>
    if idx < pow2Small d then .node (HistTree.incr d idx .zero) .zero
    else .node .zero (HistTree.incr d (idx - pow2Small d) .zero)
  | d + 1, idx, .node l r =>
    if idx < pow2Small d then .node (HistTree.incr d idx l) r
    else .node l (HistTree.incr d (idx - pow2Small d) r)
  | _, _, t => t

private def HistTree.merge : HistTree → HistTree → HistTree
  | .zero, t => t | t, .zero => t
  | .leaf a, .leaf b => .leaf (a + b)
  | .node l₁ r₁, .node l₂ r₂ => .node (l₁.merge l₂) (r₁.merge r₂)
  | t, _ => t

private def HistTree.wf : HistTree → ℕ → Prop
  | .zero, _ => True | .leaf _, 0 => True | .node l r, d + 1 => l.wf d ∧ r.wf d | _, _ => False

private def HistTree.count : ℕ → HistTree → ℕ → ℕ
  | _, .zero, _ => 0
  | 0, .leaf c, idx => if idx = 0 then c else 0
  | d + 1, .node l r, idx =>
    if idx < pow2Small d then l.count d idx else r.count d (idx - pow2Small d)
  | _, _, _ => 0

private lemma HistTree.wf_incr {d v : ℕ} {t : HistTree} (ht : t.wf d) :
    (HistTree.incr d v t).wf d := by
  induction d generalizing v t with
  | zero => cases t <;> simp_all [HistTree.incr, HistTree.wf]
  | succ _ ih =>
    cases t <;> simp only [HistTree.wf] at ht <;> simp only [HistTree.incr] <;> split_ifs <;>
      first | exact ⟨ih trivial, trivial⟩ | exact ⟨trivial, ih trivial⟩ |
        exact ⟨ih ht.1, ht.2⟩ | exact ⟨ht.1, ih ht.2⟩

private lemma HistTree.wf_merge {d : ℕ} {t₁ t₂ : HistTree} (h₁ : t₁.wf d) (h₂ : t₂.wf d) :
    (t₁.merge t₂).wf d := by
  induction d generalizing t₁ t₂ with
  | zero => cases t₁ <;> cases t₂ <;> simp_all [HistTree.wf, HistTree.merge]
  | succ _ ih => cases t₁ <;> cases t₂ <;> simp_all [HistTree.wf, HistTree.merge]

private lemma HistTree.count_incr {d v idx : ℕ} {t : HistTree} (ht : t.wf d)
    (hv : v < 2 ^ d) (hd : d ≤ 8) :
    (HistTree.incr d v t).count d idx = t.count d idx + if idx = v then 1 else 0 := by
  induction d generalizing v idx t with
  | zero =>
    have hv0 : v = 0 := by simpa using hv
    subst hv0; cases t <;> simp only [HistTree.wf] at ht <;>
      simp only [HistTree.incr, HistTree.count] <;> split_ifs <;> omega
  | succ d ih =>
    have hpow : pow2Small d = 2 ^ d := pow2Small_eq (by omega)
    have hsub : ¬ idx < pow2Small d → ¬ v < pow2Small d →
        (idx - pow2Small d = v - pow2Small d ↔ idx = v) := fun _ _ ↦ by omega
    rcases t with _ | _ | ⟨l, r⟩ <;> [skip; exact False.elim ht; simp only [HistTree.wf] at ht] <;>
      (by_cases hvh : v < pow2Small d <;> by_cases hih : idx < pow2Small d <;>
        simp only [HistTree.incr, HistTree.count, hvh, hih, ↓reduceIte]) <;>
      try simp [show idx ≠ v by omega]
    · simpa [HistTree.count] using ih (idx := idx) (t := .zero) trivial (hpow ▸ hvh) (by omega)
    · simpa [HistTree.count, hsub hih hvh] using
        ih (v := v - pow2Small d) (idx := idx - pow2Small d) (t := .zero) trivial
          (by rw [hpow] at hvh ⊢; omega) (by omega)
    · exact ih ht.1 (hpow ▸ hvh) (by omega)
    · simpa [hsub hih hvh] using
        ih (v := v - pow2Small d) (idx := idx - pow2Small d) ht.2
          (by rw [hpow] at hvh ⊢; omega) (by omega)

private lemma HistTree.count_merge {d idx : ℕ} {t₁ t₂ : HistTree} (h₁ : t₁.wf d) (h₂ : t₂.wf d) :
    (t₁.merge t₂).count d idx = t₁.count d idx + t₂.count d idx := by
  induction d generalizing idx t₁ t₂ with
  | zero =>
    cases t₁ <;> cases t₂ <;> simp only [HistTree.wf] at h₁ h₂ <;>
      simp only [HistTree.merge, HistTree.count] <;> split_ifs <;> omega
  | succ _ ih =>
    rcases t₁ with _ | _ | ⟨l₁, r₁⟩ <;> rcases t₂ with _ | _ | ⟨l₂, r₂⟩ <;>
      simp_all [HistTree.wf, HistTree.merge, HistTree.count]; split_ifs <;> rfl

private def blockHist (n₀ n₁ base : ℕ) : List (List ℕ) → HistTree → HistTree
  | [], t => t
  | ps :: rest, t =>
    if base < n₀ then blockHist n₀ n₁ (base + 1) rest (HistTree.incr 8 (listS n₁ ps) t) else t

private def blocksHist (n₀ n₁ base : ℕ) : List (List (List ℕ)) → HistTree
  | [] => .zero
  | blk :: blks =>
    if base < n₀ then
      (blockHist n₀ n₁ base blk .zero).merge (blocksHist n₀ n₁ (base + 20) blks)
    else .zero

private lemma blockHist_wf {n₀ n₁ base : ℕ} (blk : List (List ℕ)) {t : HistTree} (ht : t.wf 8) :
    (blockHist n₀ n₁ base blk t).wf 8 := by
  induction blk generalizing base t with
  | nil => exact ht
  | cons _ _ ih => simp only [blockHist]; split_ifs <;> [exact ih (HistTree.wf_incr ht); exact ht]

private lemma blocksHist_wf {n₀ n₁ base : ℕ} (blks : List (List (List ℕ))) :
    (blocksHist n₀ n₁ base blks).wf 8 := by
  induction blks generalizing base with
  | nil => trivial
  | cons blk _ ih =>
    simp only [blocksHist]
    split_ifs <;> [exact HistTree.wf_merge (blockHist_wf blk trivial) ih; trivial]

private lemma blockHist_count {n₀ n₁ base v : ℕ} (hn₁ : n₁ ≤ 299) (blk : List (List ℕ))
    (hblk : ∀ j < blk.length, nthDefault [] j blk = pfAt (base + j) ∧ base + j < 300)
    (t : HistTree) (ht : t.wf 8) :
    (blockHist n₀ n₁ base blk t).count 8 v = t.count 8 v + ((Finset.range blk.length).filter
      (fun j ↦ base + j < n₀ ∧ listS n₁ (pfAt (base + j)) = v)).card := by
  induction blk generalizing base t with
  | nil => simp [blockHist]
  | cons ps rest ih =>
    have h0 := hblk 0 (by simp); simp only [nthDefault, add_zero] at h0
    have hps_lt : listS n₁ ps < 2 ^ 8 := by
      have := listS_mono hn₁ (pfAt base); have := (pfAt_spec h0.2).2.2.2; rw [h0.1]; omega
    have hrest : ∀ j < rest.length, nthDefault [] j rest = pfAt (base + 1 + j) ∧
        base + 1 + j < 300 := fun j hj ↦ by
      simpa [nthDefault, show base + 1 + j = base + (j + 1) by omega] using
        hblk (j + 1) (by simpa using hj)
    simp only [blockHist]; split_ifs with hlt
    · rw [ih hrest _ (HistTree.wf_incr ht), HistTree.count_incr ht hps_lt (le_refl 8)]
      simp only [List.length_cons, Finset.card_filter, Finset.sum_range_succ', add_zero, hlt,
        true_and, ← h0.1, eq_comm (a := listS n₁ ps) (b := v)]
      have hsum : ∑ j ∈ Finset.range rest.length, (if base + 1 + j < n₀ ∧
          listS n₁ (pfAt (base + 1 + j)) = v then 1 else 0) =
          ∑ j ∈ Finset.range rest.length, (if base + (j + 1) < n₀ ∧
          listS n₁ (pfAt (base + (j + 1))) = v then 1 else 0) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [show base + 1 + j = base + (j + 1) by omega]
      rw [hsum]; omega
    · rw [Finset.filter_eq_empty_iff.mpr fun _ _ ↦ by omega]; simp

private lemma blocksHist_count {n₀ n₁ v : ℕ} (hn₀ : n₀ ≤ 300) (hn₁ : n₁ ≤ 299) :
    (blocksHist n₀ n₁ 0 oddSmallPrimeBlocks).count 8 v =
      ((Finset.range n₀).filter (fun i ↦ listS n₁ (pfAt i) = v)).card := by
  have hgen : ∀ b (blks : List (List (List ℕ))),
      (∀ q < blks.length, (nthDefault [] q blks).length = 20 ∧ ∀ r < 20,
        nthDefault [] r (nthDefault [] q blks) = pfAt (20 * (b + q) + r) ∧
          20 * (b + q) + r < 300) →
      (blocksHist n₀ n₁ (20 * b) blks).count 8 v =
        ((Finset.Ico (20 * b) (20 * b + 20 * blks.length)).filter
          (fun i ↦ i < n₀ ∧ listS n₁ (pfAt i) = v)).card := fun b blks hblks ↦ by
    induction blks generalizing b with
    | nil => simp [blocksHist, HistTree.count]
    | cons blk blks ih =>
      have h0 := hblks 0 (by simp); simp only [nthDefault, add_zero] at h0
      have hrest : ∀ q < blks.length, (nthDefault [] q blks).length = 20 ∧ ∀ r < 20,
          nthDefault [] r (nthDefault [] q blks) = pfAt (20 * (b + 1 + q) + r) ∧
            20 * (b + 1 + q) + r < 300 := fun q hq ↦ by
        simpa [nthDefault, show b + 1 + q = b + (q + 1) by omega] using
          hblks (q + 1) (by simpa using hq)
      simp only [blocksHist]; split_ifs with hlt
      · rw [HistTree.count_merge (blockHist_wf blk (t := .zero) trivial) (blocksHist_wf blks),
          blockHist_count hn₁ blk (h0.1 ▸ h0.2) .zero trivial, h0.1]
        have hih := ih (b + 1) hrest
        rw [show 20 * (b + 1) = 20 * b + 20 by ring, show 20 * b + 20 + 20 * blks.length =
          20 * b + 20 * (blks.length + 1) by ring] at hih
        rw [hih]; simp only [HistTree.count, zero_add, Finset.card_filter, List.length_cons]
        have hcon := Finset.sum_Ico_consecutive
          (fun i ↦ if i < n₀ ∧ listS n₁ (pfAt i) = v then 1 else 0)
          (by omega : 20 * b ≤ 20 * b + 20)
          (by omega : 20 * b + 20 ≤ 20 * b + 20 * (blks.length + 1))
        rwa [Finset.sum_Ico_eq_sum_range, show 20 * b + 20 - 20 * b = 20 by omega] at hcon
      · rw [Finset.filter_eq_empty_iff.mpr fun i hi ↦ by simp only [Finset.mem_Ico] at hi; omega]
        simp [HistTree.count]
  have hres := hgen 0 oddSmallPrimeBlocks fun q hq ↦
    ⟨(checkPFBlocks_sound 0 oddSmallPrimeBlocks oddSmallPrimeBlocks_ok q hq).1, fun r hr ↦
      ⟨by simp [pfAt, show (20 * q + r) % 20 = r by omega, show (20 * q + r) / 20 = q by omega],
        by have : q < 15 := oddSmallPrimeBlocks_len ▸ hq; omega⟩⟩
  simp only [mul_zero, zero_add, oddSmallPrimeBlocks_len] at hres
  rw [hres]; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]; omega

private def HistTree.checkPrefix : ℕ → ℕ → ℕ → ℕ → HistTree → ℕ × Bool
  | d, lo, n, acc, .zero =>
    if lo < n then (acc, decide (min n (lo + pow2Small d) ≤ acc)) else (acc, true)
  | 0, lo, n, acc, .leaf c =>
    if lo < n then (acc + c, decide (lo + 1 ≤ acc + c)) else (acc, true)
  | d + 1, lo, n, acc, .node l r =>
    if n ≤ lo then (acc, true)
    else
      let (acc₁, ok₁) := HistTree.checkPrefix d lo n acc l
      if ok₁ then HistTree.checkPrefix d (lo + pow2Small d) n acc₁ r else (acc₁, false)
  | _, _, _, acc, _ => (acc, false)

private lemma HistTree.checkPrefix_sound {d lo n acc : ℕ} {t : HistTree}
    (ht : t.wf d) (hd : d ≤ 8) (hspec : (HistTree.checkPrefix d lo n acc t).2 = true) :
    (HistTree.checkPrefix d lo n acc t).1 =
      acc + ∑ k ∈ Finset.range (min (n - lo) (2 ^ d)), t.count d k ∧
    ∀ m, lo ≤ m → m < min n (lo + 2 ^ d) →
      m + 1 ≤ acc + ∑ k ∈ Finset.range (m - lo + 1), t.count d k := by
  induction d generalizing lo acc t with
  | zero =>
    rcases t with _ | c | _ <;> [skip; skip; exact False.elim ht] <;>
      (simp only [HistTree.checkPrefix] at hspec ⊢; split_ifs at hspec ⊢ with hlo) <;>
      simp only [decide_eq_true_eq] at hspec <;>
      try (rw [show min (n - lo) (2 ^ 0) = 0 by omega]; exact ⟨by simp, fun _ _ _ ↦ by omega⟩)
    · rw [show min (n - lo) (2 ^ 0) = 1 by omega]; exact ⟨by simp [HistTree.count],
        fun _ _ _ ↦ by simp [HistTree.count, pow2Small] at hspec ⊢; omega⟩
    · rw [show min (n - lo) (2 ^ 0) = 1 by omega]; exact ⟨by simp [HistTree.count], fun m _ hm2 ↦ by
        simp only [pow_zero] at hm2; simp [HistTree.count, show m = lo by omega]; omega⟩
  | succ d ih =>
    have hpow : pow2Small d = 2 ^ d := pow2Small_eq (by omega)
    have hpow_succ : pow2Small (d + 1) = 2 ^ (d + 1) := pow2Small_eq hd
    rcases t with _ | _ | ⟨l, r⟩
    · simp only [HistTree.checkPrefix] at hspec ⊢; split_ifs at hspec ⊢ with hlo
      · simp only [decide_eq_true_eq, hpow_succ] at hspec
        exact ⟨by simp [HistTree.count], fun _ _ _ ↦ by simp [HistTree.count]; omega⟩
      · rw [show min (n - lo) (2 ^ (d + 1)) = 0 by omega]; exact ⟨by simp, fun _ _ _ ↦ by omega⟩
    · exact False.elim ht
    · simp only [HistTree.wf] at ht; simp only [HistTree.checkPrefix] at hspec ⊢
      by_cases hlo : n ≤ lo
      · simp only [hlo, ↓reduceIte]; rw [show min (n - lo) (2 ^ (d + 1)) = 0 by omega]
        exact ⟨by simp, fun _ _ _ ↦ by omega⟩
      · simp only [hlo, ↓reduceIte] at hspec ⊢
        have hok1 : (HistTree.checkPrefix d lo n acc l).2 = true := by
          by_contra hf; simp [hf] at hspec
        simp only [hok1, ↓reduceIte] at hspec ⊢
        have ih1 := ih ht.1 (by omega) hok1; have ih2 := ih ht.2 (by omega) hspec
        have hs1 : ∀ M ≤ 2 ^ d, ∑ k ∈ Finset.range M, (HistTree.node l r).count (d + 1) k =
            ∑ k ∈ Finset.range M, l.count d k := fun M hM ↦ Finset.sum_congr rfl fun k hk ↦ by
          simp [HistTree.count, hpow, (Finset.mem_range.mp hk).trans_le hM]
        have hs2 : ∀ M, ∑ k ∈ Finset.range M, (HistTree.node l r).count (d + 1) (2 ^ d + k) =
            ∑ k ∈ Finset.range M, r.count d k := fun M ↦ Finset.sum_congr rfl fun k _ ↦ by
          simp [HistTree.count, hpow]
        have h2pow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
        refine ⟨?_, fun m hm1 hm2 ↦ ?_⟩
        · rw [ih2.1, ih1.1, add_assoc]; congr 1
          by_cases hle : n - lo ≤ 2 ^ d
          · rw [show min (n - lo) (2 ^ d) = n - lo by omega, show min (n - (lo + pow2Small d))
              (2 ^ d) = 0 by rw [hpow]; omega, show min (n - lo) (2 ^ (d + 1)) = n - lo by omega,
              Finset.range_zero, Finset.sum_empty, add_zero, hs1 _ hle]
          · rw [show min (n - lo) (2 ^ d) = 2 ^ d by omega, show min (n - (lo + pow2Small d))
              (2 ^ d) = min (n - lo - 2 ^ d) (2 ^ d) by rw [hpow]; congr 1; omega,
              show min (n - lo) (2 ^ (d + 1)) = 2 ^ d + min (n - lo - 2 ^ d) (2 ^ d) by omega,
              Finset.sum_range_add, hs1 _ (le_refl _), hs2]
        · by_cases hm_left : m < lo + 2 ^ d
          · rw [hs1 _ (by omega)]; exact ih1.2 m hm1 (by omega)
          · have hres := ih2.2 m (by rw [hpow]; omega) (by rw [hpow]; omega)
            rw [ih1.1, show min (n - lo) (2 ^ d) = 2 ^ d by omega] at hres
            rw [show m - lo + 1 = 2 ^ d + (m - (lo + pow2Small d) + 1) by rw [hpow]; omega,
              Finset.sum_range_add, hs1 _ (le_refl _), hs2]; linarith

private def checkBlockTail (n₀ n₁ base : ℕ) : List (List ℕ) → Bool
  | [] => true
  | ps :: rest =>
    (decide (base < n₀ ∨ n₁ ≤ base) || decide (listS n₁ ps ≤ n₀)) &&
      checkBlockTail n₀ n₁ (base + 1) rest

private def checkBlocksTail (n₀ n₁ base : ℕ) : List (List (List ℕ)) → Bool
  | [] => true
  | blk :: blks =>
    (decide (n₁ ≤ base) || checkBlockTail n₀ n₁ base blk) &&
      checkBlocksTail n₀ n₁ (base + 20) blks

private def checkInterval (n₀ n₁ : ℕ) : Bool :=
  (HistTree.checkPrefix 8 0 n₀ 0 (blocksHist n₀ n₁ 0 oddSmallPrimeBlocks)).2 &&
    checkBlocksTail n₀ n₁ 0 oddSmallPrimeBlocks

private def smallIntervals : List (ℕ × ℕ) :=
  [(1, 3), (4, 7), (8, 12), (13, 21), (22, 39), (40, 57),
   (58, 84), (85, 123), (124, 180), (181, 264), (265, 299)]

private lemma checkIntervals_ok :
    smallIntervals.all (fun p ↦ checkInterval p.1 p.2) = true := by decide

private def allPow2 : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, lo, f => f lo
  | d + 1, lo, f => allPow2 d lo f && allPow2 d (lo + pow2Small d) f

private lemma allPow2_sound {d lo : ℕ} {f : ℕ → Bool} (h : allPow2 d lo f = true) (hd : d ≤ 9) :
    ∀ n, lo ≤ n → n < lo + 2 ^ d → f n = true := by
  induction d generalizing lo with
  | zero => intro n _ _; exact (show n = lo by omega) ▸ h
  | succ d ih =>
    simp only [allPow2, Bool.and_eq_true] at h
    have hpow : pow2Small d = 2 ^ d := pow2Small_eq (by omega)
    intro n hlo hhi; by_cases hlt : n < lo + 2 ^ d
    · exact ih h.1 (by omega) n hlo hlt
    · exact ih h.2 (by omega) n (by rw [hpow]; omega) (by rw [hpow]; ring_nf at hhi ⊢; omega)

private lemma smallIntervals_cover_ok :
    allPow2 9 0 (fun n ↦ decide (n = 0 ∨ 300 ≤ n) ||
      smallIntervals.any (fun p ↦ decide (p.1 ≤ n ∧ n ≤ p.2))) = true := by decide

private lemma checkBlockTail_sound (n₀ n₁ base : ℕ) (blk : List (List ℕ))
    (h : checkBlockTail n₀ n₁ base blk = true) : ∀ j < blk.length, n₀ ≤ base + j →
      base + j < n₁ → listS n₁ (nthDefault [] j blk) ≤ n₀ := by
  induction blk generalizing base with
  | nil => simp
  | cons _ _ ih =>
    simp only [checkBlockTail, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rintro (_ | j) hj hge hlt
    · simp only [add_zero] at hge hlt; rcases h.1 with _ | hok <;> [omega; exact hok]
    · exact ih (base + 1) h.2 j (Nat.succ_lt_succ_iff.mp hj) (by omega) (by omega)

private lemma checkBlocksTail_sound (n₀ n₁ b : ℕ) (blks : List (List (List ℕ)))
    (h : checkBlocksTail n₀ n₁ (20 * b) blks = true) :
    ∀ q < blks.length, ∀ r < (nthDefault [] q blks).length, n₀ ≤ 20 * (b + q) + r →
      20 * (b + q) + r < n₁ → listS n₁ (nthDefault [] r (nthDefault [] q blks)) ≤ n₀ := by
  induction blks generalizing b with
  | nil => simp
  | cons blk _ ih =>
    simp only [checkBlocksTail, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rintro (_ | q) hq r hr hge hlt
    · simp only [nthDefault, add_zero] at hr hge hlt ⊢
      exact checkBlockTail_sound n₀ n₁ (20 * b) blk (h.1.resolve_left (by omega)) r hr hge hlt
    · have h2 := h.2; rw [show 20 * b + 20 = 20 * (b + 1) by ring] at h2
      simpa [nthDefault, show b + 1 + q = b + (q + 1) by omega] using ih (b + 1) h2 q
        (Nat.succ_lt_succ_iff.mp hq) r (by simpa [nthDefault] using hr) (by omega) (by omega)

private lemma checkInterval_sound {n₀ n₁ : ℕ} (hn₀ : 1 ≤ n₀) (h01 : n₀ ≤ n₁) (hn₁ : n₁ ≤ 299)
    (hok : checkInterval n₀ n₁ = true) : ∀ n, n₀ ≤ n → n ≤ n₁ → ∀ m < n,
      m + 1 ≤ ((Finset.range n).filter (fun i ↦ listS n (pfAt i) ≤ m)).card := by
  simp only [checkInterval, Bool.and_eq_true] at hok
  have hpref := HistTree.checkPrefix_sound (blocksHist_wf oddSmallPrimeBlocks) (le_refl 8) hok.1
  have hno_lt : n₀ ≤ 300 := by omega
  have hle_n0 : ∀ m < n₀,
      m + 1 ≤ ((Finset.range n₀).filter (fun i ↦ listS n₁ (pfAt i) ≤ m)).card := fun m hm ↦ by
    by_cases hm256 : m < 256
    · have h1 := hpref.2 m (Nat.zero_le m) (by simp only [zero_add]; omega)
      simp only [zero_add, Nat.sub_zero] at h1
      have hsum : ∑ k ∈ Finset.range (m + 1), (blocksHist n₀ n₁ 0 oddSmallPrimeBlocks).count 8 k =
          ((Finset.range n₀).filter (fun i ↦ listS n₁ (pfAt i) < m + 1)).card := by
        simp_rw [blocksHist_count hno_lt hn₁, Finset.card_filter]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp
      rw [hsum] at h1; simpa [Nat.lt_succ_iff] using h1
    · have hall : ∀ i ∈ Finset.range n₀, listS n₁ (pfAt i) ≤ m := fun i hi ↦ by
        have := listS_mono hn₁ (pfAt i)
        have := (pfAt_spec ((Finset.mem_range.mp hi).trans_le hno_lt)).2.2.2; omega
      rw [Finset.filter_true_of_mem hall, Finset.card_range]; omega
  intro n hnn0 hnn1 m hm
  by_cases hmn0 : m < n₀
  · refine (hle_n0 m hmn0).trans (Finset.card_le_card fun i hi ↦ ?_)
    rcases Finset.mem_filter.mp hi with ⟨hi_r, hi_s⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hi_r).trans_le hnn0),
      (listS_mono hnn1 (pfAt i)).trans hi_s⟩
  · have hfull0 : (Finset.range n₀).filter (fun i ↦ listS n₁ (pfAt i) ≤ n₀ - 1) =
        Finset.range n₀ := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by
      have := hle_n0 (n₀ - 1) (by omega); rw [Finset.card_range]; omega)
    have hfull_n : ∀ i ∈ Finset.range n, listS n (pfAt i) ≤ m := fun i hi ↦ by
      have := listS_mono hnn1 (pfAt i); have := Finset.mem_range.mp hi
      by_cases hi0 : i < n₀
      · have := (Finset.mem_filter.mp (hfull0 ▸ Finset.mem_range.mpr hi0)).2; omega
      · have hq : i / 20 < oddSmallPrimeBlocks.length := by rw [oddSmallPrimeBlocks_len]; omega
        have hlen := (checkPFBlocks_sound 0 oddSmallPrimeBlocks oddSmallPrimeBlocks_ok _ hq).1
        have htail : listS n₁ (pfAt i) ≤ n₀ := by
          simpa [pfAt, show 20 * (i / 20) + i % 20 = i by omega] using
            checkBlocksTail_sound n₀ n₁ 0 oddSmallPrimeBlocks hok.2 (i / 20) hq (i % 20)
              ((Nat.mod_lt i (by decide : 0 < 20)).trans_eq hlen.symm) (by omega) (by omega)
        omega
    rw [Finset.filter_true_of_mem hfull_n, Finset.card_range]; omega

/-- Small-$n$ threshold verification: for every $0 \le m < n < 300$, at least $m + 1$ indices
$0 \le i < n$ satisfy `n - m ≤ coprimeIntervalLB n (2 * i + 1)`. -/
theorem le_card_filter_coprimeIntervalLB_of_lt_300 {n m : ℕ} (hn : n < 300) (hm : m < n) :
    m + 1 ≤ ((Finset.range n).filter (fun i ↦ n - m ≤ coprimeIntervalLB n (2 * i + 1))).card := by
  have hn1 : 1 ≤ n := by omega
  have hcov := allPow2_sound smallIntervals_cover_ok (le_refl 9) n (Nat.zero_le n) (by omega)
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hcov
  rcases hcov with _ | ⟨⟨n₀, n₁⟩, hp_mem, hrange⟩
  · omega
  · have hok := (List.all_eq_true.mp checkIntervals_ok) (n₀, n₁) hp_mem
    have hb := decide_eq_true_eq.mp ((List.all_eq_true.mp (by decide : smallIntervals.all
      (fun p ↦ decide (1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 299)) = true)) (n₀, n₁) hp_mem)
    refine (checkInterval_sound hb.1 hb.2.1 hb.2.2 hok n hrange.1 hrange.2 m hm).trans
      (Finset.card_le_card fun i hi ↦ ?_)
    rcases Finset.mem_filter.mp hi with ⟨hi_r, hi_s⟩
    rw [listS_eq_primeCeilSum n ((Finset.mem_range.mp hi_r).trans hn)] at hi_s
    exact Finset.mem_filter.mpr ⟨hi_r, (by rw [coprimeUnionLB_def]; omega :
      n - m ≤ coprimeUnionLB n (2 * i + 1)).trans (coprimeUnionLB_le_coprimeIntervalLB n _)⟩

/-! ### High-Threshold Analytic Sieve Bound ($n \ge 300$, $n \le 2m$) -/

private lemma coprime_prod_of_not_mem {p : ℕ} {S : Finset ℕ} (hp : p.Prime) (hpS : p ∉ S)
    (hS : ∀ q ∈ S, q.Prime) : Nat.Coprime p (∏ q ∈ S, q) := by
  rw [hp.coprime_iff_not_dvd]; intro hdvd
  rcases (Prime.dvd_finsetProd_iff hp.prime _).mp hdvd with ⟨q, hq, hpq⟩
  exact hpS ((((Nat.dvd_prime (hS q hq)).mp hpq).resolve_left hp.ne_one) ▸ hq)

private lemma totient_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).totient = ∏ p ∈ S, (p - 1) := by
  classical
  induction S using Finset.cons_induction with
  | empty => simp
  | cons p s hps ih =>
    have hs : ∀ q ∈ s, q.Prime := fun q hq ↦ hS q (Finset.mem_cons_of_mem hq)
    have hp := hS p (Finset.mem_cons_self p s)
    rw [Finset.prod_cons, Finset.prod_cons, Nat.totient_mul (coprime_prod_of_not_mem hp hps hs),
      Nat.totient_prime hp, ih hs]

private lemma squarefree_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  classical
  induction S using Finset.cons_induction with
  | empty => simp
  | cons p s hps ih =>
    have hs : ∀ q ∈ s, q.Prime := fun q hq ↦ hS q (Finset.mem_cons_of_mem hq)
    have hp := hS p (Finset.mem_cons_self p s)
    rw [Finset.prod_cons]
    exact Nat.squarefree_mul_iff.mpr ⟨coprime_prod_of_not_mem hp hps hs, hp.squarefree, ih hs⟩

private lemma primeFactors_prod_primes {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    (∏ p ∈ T, p).primeFactors = T := by
  ext p; rw [Nat.mem_primeFactors]; refine ⟨fun ⟨hp, hdvd, _⟩ ↦ ?_, fun hpT ↦ ?_⟩
  · rcases (Prime.dvd_finsetProd_iff hp.prime _).mp hdvd with ⟨q, hq, hpq⟩
    exact (((Nat.dvd_prime (hT q hq)).mp hpq).resolve_left hp.ne_one) ▸ hq
  · exact ⟨hT p hpT, Finset.dvd_prod_of_mem id hpT, (Finset.prod_pos fun q hq ↦ (hT q hq).pos).ne'⟩

private lemma odd_mem_primeFactors {e p : ℕ} (he : Odd e) (hp : p ∈ e.primeFactors) :
    p.Prime ∧ Odd p := ⟨Nat.prime_of_mem_primeFactors hp, Nat.odd_iff.mpr (by
  by_contra; have : 2 ∣ e := (by omega : 2 ∣ p).trans (Nat.dvd_of_mem_primeFactors hp)
  have := Nat.odd_iff.mp he; omega)⟩

private lemma prod_sq_le_two_card_add_one_mul_totient_sq (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ Odd p) :
    (∏ p ∈ S, p) ^ 2 ≤ (2 * S.card + 1) * (∏ p ∈ S, p).totient ^ 2 := by
  classical
  induction hc : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · set p := S.max' hne; have hp_mem := S.max'_mem hne; have hp_spec := hS p hp_mem
      set S' := S.erase p; set q := p - 1
      have hS' : ∀ r ∈ S', r.Prime ∧ Odd r := fun r hr ↦ hS r (Finset.mem_of_mem_erase hr)
      have hmem : ∀ r ∈ S', 3 ≤ r ∧ r % 2 = 1 ∧ r < p := fun r hr ↦ by
        have := (hS' r hr).1.two_le; have := Nat.odd_iff.mp (hS' r hr).2
        have := lt_of_le_of_ne (S.le_max' r (Finset.mem_of_mem_erase hr))
          (Finset.ne_of_mem_erase hr); exact ⟨by omega, by omega, by omega⟩
      have hp_odd : p % 2 = 1 := Nat.odd_iff.mp hp_spec.2
      have hcard_lt : S'.card ≤ (p - 3) / 2 := by
        let f : ℕ → ℕ := fun r ↦ (r - 3) / 2
        simpa using Finset.card_le_card_of_injOn f (t := Finset.range ((p - 3) / 2))
          (fun r hr ↦ Finset.mem_range.mpr (by have := hmem r hr; dsimp [f]; omega))
          (fun r₁ h₁ r₂ h₂ heq ↦ by
            have := hmem r₁ h₁; have := hmem r₂ h₂; dsimp [f] at heq; omega)
      have hp3 : 3 ≤ p := by have := hp_spec.1.two_le; omega
      have hprod : ∏ x ∈ S, x = p * ∏ x ∈ S', x := (Finset.mul_prod_erase S id hp_mem).symm
      have htot : (∏ x ∈ S, x).totient = q * (∏ x ∈ S', x).totient := by
        rw [hprod, Nat.totient_mul (coprime_prod_of_not_mem hp_spec.1 (Finset.notMem_erase p S)
          fun x hx ↦ (hS' x hx).1), Nat.totient_prime hp_spec.1]
      have hih := ih S'.card (hc ▸ Finset.card_erase_lt_of_mem hp_mem) S' hS' rfl
      have : 2 * S'.card + 2 ≤ q := by omega
      have : (q + 1) ^ 2 * (2 * S'.card + 1) ≤ (2 * S'.card + 3) * q ^ 2 := by nlinarith
      rw [← hc, htot, hprod, (Finset.card_erase_add_one hp_mem).symm, show p = q + 1 by omega]
      nlinarith

private lemma prod_odd_primes_ge_four_five {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ Odd p) :
    (4 ≤ S.card → 1155 ≤ ∏ p ∈ S, p) ∧
    (5 ≤ S.card → 15015 * 17 ^ (S.card - 5) ≤ ∏ p ∈ S, p) := by
  classical
  let P5 : Finset ℕ := {3, 5, 7, 11, 13}
  let sub := ([3, 5, 7, 11, 13] : List ℕ).filter (fun p ↦ decide (p ∈ S))
  have hnd : sub.Nodup := (by decide : ([3, 5, 7, 11, 13] : List ℕ).Nodup).filter _
  have hsub_eq : sub.toFinset = S ∩ P5 := by ext p; simp [sub, P5]; tauto
  have hcardA : (S ∩ P5).card = sub.length := hsub_eq ▸ List.toFinset_card_of_nodup hnd
  have hprodA : ∏ p ∈ S ∩ P5, p = sub.prod := by
    simpa [hsub_eq] using List.prod_toFinset (id : ℕ → ℕ) hnd
  have hsmall : ∀ q ∈ Finset.range 17, q.Prime → q % 2 = 1 → q ∈ P5 := by decide
  have hB17 : 17 ^ (S \ P5).card ≤ ∏ p ∈ S \ P5, p := by
    rw [← Finset.prod_const]; refine Finset.prod_le_prod fun p hp ↦ ?_
    rcases Finset.mem_sdiff.mp hp with ⟨hpS, hp5⟩; by_contra
    exact hp5 (hsmall p (Finset.mem_range.mpr (by omega))
      (hS p hpS).1 (Nat.odd_iff.mp (hS p hpS).2))
  have hok_all : ([3, 5, 7, 11, 13] : List ℕ).sublists.all (fun l ↦
      decide (1155 ≤ l.prod * 17 ^ (4 - l.length) ∧
        15015 ≤ l.prod * 17 ^ (5 - l.length) ∧ l.length ≤ 5)) = true := by decide
  have hok := decide_eq_true_eq.mp ((List.all_eq_true.mp hok_all) sub
    (List.mem_sublists.mpr List.filter_sublist))
  have hcs := Finset.card_inter_add_card_sdiff S P5
  have hpm : ∏ p ∈ S, p = sub.prod * ∏ p ∈ S \ P5, p := by
    rw [← hprodA]; exact (Finset.prod_inter_mul_prod_sdiff S P5 id).symm
  refine ⟨fun hk4 ↦ hpm ▸ hok.1.trans (Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_right (by decide) (by omega)).trans hB17)), fun hk5 ↦ hpm ▸ ?_⟩
  have h17 := Nat.mul_le_mul_right (17 ^ (S.card - 5)) hok.2.1; rw [mul_assoc, ← pow_add] at h17
  exact h17.trans (Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_right (by decide) (by omega)).trans hB17))

private lemma odd_radical_bounds {n d : ℕ} (hn : 300 ≤ n) (hd1 : 1 < d) (hdn : d < 2 * n)
    (hdodd : Odd d) :
    let k := d.primeFactors.card; let R := ∏ p ∈ d.primeFactors, p
    1 ≤ k ∧ 36 * (2 * k + 1) < n ∧ (2 ^ k - 1) ^ 2 < n ∧
      (n < 578 → k ≤ 3) ∧ (n < 784 → k ≤ 4) ∧ R ^ 2 ≤ (2 * k + 1) * R.totient ^ 2 := by
  let S := d.primeFactors; set k := S.card; set R := ∏ p ∈ S, p
  have hS : ∀ p ∈ S, p.Prime ∧ Odd p := fun _ hp ↦ odd_mem_primeFactors hdodd hp
  have hk1 : 1 ≤ k := Finset.one_le_card.mpr ⟨d.minFac, Nat.mem_primeFactors.mpr
    ⟨Nat.minFac_prime hd1.ne', Nat.minFac_dvd d, by omega⟩⟩
  have hR_le : R < 2 * n :=
    lt_of_le_of_lt (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd d)) hdn
  have hpow4 : ∀ j, 2 * 4 ^ (j + 5) < 15015 * 17 ^ j ∧
      72 * (2 * (j + 5) + 1) < 15015 * 17 ^ j := fun j ↦ by
    induction j with
    | zero => norm_num
    | succ j ih =>
      have := Nat.one_le_pow j 17 (by decide)
      rw [show j + 1 + 5 = (j + 5) + 1 by omega, pow_succ 4, pow_succ 17]; constructor <;> nlinarith
  rcases prod_odd_primes_ge_four_five hS with ⟨hk4_bd, hk5_bd⟩
  change 4 ≤ k → 1155 ≤ R at hk4_bd; change 5 ≤ k → 15015 * 17 ^ (k - 5) ≤ R at hk5_bd
  have h4_and_36 : 4 ^ k < n ∧ 36 * (2 * k + 1) < n := by
    by_cases hk3 : k ≤ 3
    · exact ⟨lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hk3) (by omega), by omega⟩
    · by_cases hk4 : k = 4
      · have := hk4_bd (by omega); refine ⟨?_, ?_⟩ <;> rw [hk4] <;> norm_num <;> omega
      · have := hk5_bd (by omega); have hp := hpow4 (k - 5)
        rw [Nat.sub_add_cancel (by omega)] at hp; omega
  have h2k_lt : (2 ^ k - 1) ^ 2 < n := by
    have := Nat.one_le_pow k 2 (by decide)
    exact (lt_of_lt_of_eq (Nat.pow_lt_pow_left (by omega) (by decide))
      (by rw [← pow_mul, mul_comm, pow_mul]; norm_num : (2 ^ k) ^ 2 = 4 ^ k)).trans h4_and_36.1
  refine ⟨hk1, h4_and_36.2, h2k_lt, fun _ ↦ ?_, fun _ ↦ ?_,
    prod_sq_le_two_card_add_one_mul_totient_sq S hS⟩
  · by_contra; have := hk4_bd (by omega); omega
  · by_contra; have := hk5_bd (by omega)
    have := Nat.one_le_pow (k - 5) 17 (by decide); nlinarith

private lemma bad_index_ratio_lb {n m i : ℕ} (hn : 300 ≤ n) (hm : m < n) (h2m : n ≤ 2 * m)
    (hi : i < n) (hbad : coprimeIntervalLB n (2 * i + 1) < n - m) :
    let R := ∏ p ∈ (2 * i + 1).primeFactors, p
    (3 / 8 : ℝ) * (n : ℝ) / ((n - m : ℕ) : ℝ) < (R : ℝ) / (R.totient : ℝ) - 1 := by
  set t := n - m; have ht1 : 1 ≤ t := Nat.sub_pos_of_lt hm; have h2t : 2 * t ≤ n := by omega
  have hi0 : i ≠ 0 := by rintro rfl; simp [coprimeIntervalLB_one] at hbad; omega
  set d := 2 * i + 1; set k := d.primeFactors.card; set R := ∏ p ∈ d.primeFactors, p
  have hd1 : 1 < d := by omega
  obtain ⟨hk1, h36, h2k_lt, hk578, hk784, hRsq⟩ :
      1 ≤ k ∧ 36 * (2 * k + 1) < n ∧ (2 ^ k - 1) ^ 2 < n ∧
        (n < 578 → k ≤ 3) ∧ (n < 784 → k ≤ 4) ∧ R ^ 2 ≤ (2 * k + 1) * R.totient ^ 2 :=
    odd_radical_bounds hn hd1 (by omega) ⟨i, by omega⟩
  have hR_pos : 0 < R := Finset.prod_pos fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).pos
  have hRt_pos : 0 < R.totient := Nat.totient_pos.mpr hR_pos
  have hmoeb := lt_of_le_of_lt (coprimeMoebiusLB_le_coprimeIntervalLB n d) hbad
  rw [coprimeMoebiusLB_of_ne_one n hd1.ne'] at hmoeb
  change n * R.totient / R - (2 ^ k - 2) < t at hmoeb
  have hnt_lt : n * R.totient < (t + (2 ^ k - 2)) * R := (Nat.lt_mul_div_succ _ hR_pos).trans_le
    ((Nat.mul_le_mul_left R (by omega)).trans_eq (mul_comm R _))
  have h36n : 36 * n * R ^ 2 < (n * R.totient) ^ 2 := by
    have := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right h36 (sq_pos_of_pos hRt_pos))
      (by omega : 0 < n); nlinarith
  have ht25 : 25 * n < t ^ 2 := by
    by_contra hle; push Not at hle; set u := 2 ^ k - 1
    have h1 : (n * R.totient) ^ 2 < (t + u) ^ 2 * R ^ 2 := (Nat.pow_lt_pow_left
      (hnt_lt.trans_le (Nat.mul_le_mul_right R (by omega))) (by decide)).trans_eq (mul_pow _ _ 2)
    have h2 : 5 * (t + u) ^ 2 ≤ 6 * t ^ 2 + 30 * u ^ 2 := by
      exact_mod_cast (by linarith [sq_nonneg ((t : ℤ) - 5 * u)] :
        5 * ((t : ℤ) + u) ^ 2 ≤ 6 * (t : ℤ) ^ 2 + 30 * (u : ℤ) ^ 2)
    nlinarith
  have hmul_R : ∀ c > 0, c * (2 ^ k - 1) < t → c * (n * R.totient) < (c + 1) * (t * R) :=
    fun c hc0 hc ↦ (Nat.mul_lt_mul_of_pos_left hnt_lt hc0).trans_le (by
      have : c * (t + (2 ^ k - 2)) ≤ (c + 1) * t := by
        nlinarith [Nat.mul_le_mul_left c (by omega : 2 ^ k - 2 ≤ 2 ^ k - 1)]
      rw [← mul_assoc]; exact (Nat.mul_le_mul_right R this).trans_eq (mul_assoc _ _ _))
  have hnat_ratio : 3 * (n * R.totient) + 8 * (t * R.totient) < 8 * (t * R) := by
    by_cases h4t : 4 * t ≤ n
    · have := hmul_R 5 (by decide) (lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _)
        (by rw [mul_pow]; exact (Nat.mul_lt_mul_of_pos_left h2k_lt (by decide)).trans ht25))
      have : 4 * (t * R.totient) ≤ n * R.totient := (by nlinarith); omega
    · have h7u : 7 * (2 ^ k - 1) < t := by
        by_cases h578 : n < 578
        · have := (Nat.pow_le_pow_right (by decide) (hk578 h578)).trans (by decide : 2 ^ 3 ≤ 8)
          omega
        · by_cases h784 : n < 784
          · have := (Nat.pow_le_pow_right (by decide) (hk784 h784)).trans (by decide : 2 ^ 4 ≤ 16)
            omega
          · have := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _)
              (by rw [mul_pow]; nlinarith : (28 * (2 ^ k - 1)) ^ 2 < n ^ 2)
            omega
      have := hmul_R 7 (by decide) h7u
      have : 2 * (t * R.totient) ≤ n * R.totient := (by nlinarith); omega
  have hreal : 3 * ((n : ℝ) * R.totient) + 8 * ((t : ℝ) * R.totient) < 8 * ((t : ℝ) * R) := by
    exact_mod_cast hnat_ratio
  have hrt_r : (0 : ℝ) < R.totient := by exact_mod_cast hRt_pos
  have ht_r : (0 : ℝ) < t := by exact_mod_cast ht1
  rw [lt_sub_iff_add_lt, ← sub_pos]; field_simp; linarith

private def oddSqfreeSet (n : ℕ) : Finset ℕ :=
  (Finset.Ioo 1 (2 * n)).filter (fun e ↦ Odd e ∧ Squarefree e)

private lemma div_totient_sub_one_le {n i : ℕ} (hi : i < n) :
    let R := ∏ p ∈ (2 * i + 1).primeFactors, p
    (R : ℝ) / (R.totient : ℝ) - 1 ≤
      ∑ e ∈ oddSqfreeSet n, if e ∣ 2 * i + 1 then (1 : ℝ) / e.totient else 0 := by
  classical
  dsimp only; set S := (2 * i + 1).primeFactors; set R := ∏ p ∈ S, p
  have hS : ∀ p ∈ S, p.Prime := fun _ hp ↦ Nat.prime_of_mem_primeFactors hp
  let P := S.powerset.erase ∅
  have hTp : ∀ T ∈ P, ∀ p ∈ T, p.Prime := fun _ hT p hp ↦
    hS p (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hT) hp)
  have hsub : P.image (fun T ↦ ∏ p ∈ T, p) ⊆
      (oddSqfreeSet n).filter (fun e ↦ e ∣ 2 * i + 1) := fun e he ↦ by
    rcases Finset.mem_image.mp he with ⟨T, hT, rfl⟩; have hT' := hTp T hT
    rcases Finset.ne_empty_iff_nonempty.mp (Finset.mem_erase.mp hT).1 with ⟨p₀, hp₀⟩
    have he1 : 1 < ∏ p ∈ T, p := (hT' p₀ hp₀).one_lt.trans_le
      (Finset.single_le_prod (fun _ h ↦ (hT' _ h).one_lt.le) hp₀)
    have hedvd : ∏ p ∈ T, p ∣ 2 * i + 1 := (Finset.prod_dvd_prod_of_subset _ _ id
      (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hT))).trans (Nat.prod_primeFactors_dvd _)
    have heodd : Odd (∏ p ∈ T, p) := Nat.odd_iff.mpr (by
      by_contra; have := Nat.dvd_trans (by omega : 2 ∣ ∏ p ∈ T, p) hedvd; omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨he1,
      lt_of_le_of_lt (Nat.le_of_dvd (by omega) hedvd) (by omega)⟩,
      heodd, squarefree_prod_primes hT'⟩, hedvd⟩
  calc (R : ℝ) / (R.totient : ℝ) - 1
      = (∏ p ∈ S, (1 + (1 : ℝ) / ((p - 1 : ℕ) : ℝ))) - 1 := by
        rw [totient_prod_primes hS, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
        congr 1; refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hp1 := (hS p hp).one_lt
        have hne : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp1.ne')
        rw [Nat.cast_sub hp1.le, Nat.cast_one]; field_simp; ring
    _ = ∑ T ∈ P, ∏ p ∈ T, (1 : ℝ) / ((p - 1 : ℕ) : ℝ) := by
        rw [Finset.prod_one_add, ← Finset.add_sum_erase S.powerset _
          (Finset.mem_powerset.mpr (Finset.empty_subset _))]; simp [P]
    _ = ∑ e ∈ P.image (fun T ↦ ∏ p ∈ T, p), (1 : ℝ) / e.totient := by
        rw [Finset.sum_image fun T₁ h₁ T₂ h₂ heq ↦ by
          rw [← primeFactors_prod_primes (hTp T₁ h₁), ← primeFactors_prod_primes (hTp T₂ h₂), heq]]
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        rw [totient_prod_primes (hTp T hT), Nat.cast_prod]; simp [one_div, Finset.prod_inv_distrib]
    _ ≤ ∑ e ∈ (oddSqfreeSet n).filter (fun e ↦ e ∣ 2 * i + 1), (1 : ℝ) / e.totient :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = _ := by rw [Finset.sum_filter]

private lemma odd_card_filter_dvd_le (n e : ℕ) (he1 : 1 < e) (hen : e < 2 * n) :
    (((Finset.range n).filter (fun i ↦ e ∣ 2 * i + 1)).card : ℝ) ≤ (n : ℝ) / (e : ℝ) + 1 / 2 := by
  let S := (Finset.range n).filter (fun i ↦ e ∣ 2 * i + 1)
  let g : ℕ → ℕ := fun i ↦ ((2 * i + 1) / e - 1) / 2
  have hodd_q : ∀ i q, 2 * i + 1 = e * q → q % 2 = 1 ∧ (2 * i + 1) / e = q := fun i q hq ↦
    ⟨by by_contra; have : 2 ∣ 2 * i + 1 := hq ▸ dvd_mul_of_dvd_right (by omega) e; omega,
      by rw [hq, Nat.mul_div_cancel_left q (by omega)]⟩
  have hcard_le : S.card ≤ (2 * n - 1 - e) / (2 * e) + 1 := by
    simpa using Finset.card_le_card_of_injOn g (t := Finset.range ((2 * n - 1 - e) / (2 * e) + 1))
      (fun i hi ↦ by
        rcases Finset.mem_filter.mp hi with ⟨hir, q, hq⟩
        have := Finset.mem_range.mp hir; obtain ⟨_, hdiv⟩ := hodd_q i q hq
        have : 2 * g i + 1 = q := by dsimp [g]; rw [hdiv]; omega
        have : g i * (2 * e) + e = 2 * i + 1 := by nlinarith
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le
          ((Nat.le_div_iff_mul_le (by omega : 0 < 2 * e)).mpr (by omega))))
      (fun i₁ hi₁ i₂ hi₂ hgeq ↦ by
        rcases (Finset.mem_filter.mp hi₁).2 with ⟨q₁, hq₁⟩
        rcases (Finset.mem_filter.mp hi₂).2 with ⟨q₂, hq₂⟩
        obtain ⟨_, h1⟩ := hodd_q i₁ q₁ hq₁; obtain ⟨_, h2⟩ := hodd_q i₂ q₂ hq₂
        dsimp [g] at hgeq; rw [h1, h2] at hgeq; rw [show q₁ = q₂ by omega] at hq₁; omega)
  have hmul_r : (S.card : ℝ) * (2 * e) ≤ 2 * n + e := by
    exact_mod_cast (Nat.mul_le_mul_right (2 * e) hcard_le).trans (by
      rw [add_mul, one_mul]
      exact (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _).trans (by omega))
  have he_pos : (0 : ℝ) < e := by exact_mod_cast (by omega : 0 < e)
  rw [← sub_nonneg]; field_simp; linarith

private lemma odd_sqfree_main_bound {n : ℕ} (hn : 300 ≤ n) :
    ∑ e ∈ oddSqfreeSet n, (1 : ℝ) / ((e : ℝ) * (e.totient : ℝ)) < 32 / 100 := by
  let P₀ : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23}
  let P₁ : Finset ℕ := (Finset.Ico 29 (2 * n)).filter Nat.Prime
  let f : ℕ → ℝ := fun p ↦ 1 / ((p : ℝ) * ((p - 1 : ℕ) : ℝ))
  have hdisj : Disjoint P₀ P₁ := Finset.disjoint_left.mpr fun p hp0 hp1 ↦ by
    simp only [P₀, Finset.mem_insert, Finset.mem_singleton] at hp0
    simp only [P₁, Finset.mem_filter, Finset.mem_Ico] at hp1; omega
  have hsmall : ∀ q ∈ Finset.range 29, q.Prime → q % 2 = 1 → q ∈ P₀ := by decide
  have hmap : ∀ e ∈ oddSqfreeSet n, e.primeFactors ∈ (P₀ ∪ P₁).powerset.erase ∅ := fun e he ↦ by
    rcases Finset.mem_filter.mp he with ⟨he_ioo, he_odd, _⟩
    have ⟨he1, hen⟩ := Finset.mem_Ioo.mp he_ioo
    refine Finset.mem_erase.mpr ⟨Finset.Nonempty.ne_empty ⟨e.minFac, Nat.mem_primeFactors.mpr
      ⟨Nat.minFac_prime he1.ne', Nat.minFac_dvd e, by omega⟩⟩,
      Finset.mem_powerset.mpr fun p hp ↦ ?_⟩
    have hpo := odd_mem_primeFactors he_odd hp
    exact if hp29 : 29 ≤ p then Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
        ⟨hp29, (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans_lt hen⟩, hpo.1⟩)
      else Finset.mem_union_left _
        (hsmall p (Finset.mem_range.mpr (by omega)) hpo.1 (Nat.odd_iff.mp hpo.2))
  have hsum_eq : ∑ e ∈ oddSqfreeSet n, (1 : ℝ) / ((e : ℝ) * (e.totient : ℝ)) =
      ∑ S ∈ (oddSqfreeSet n).image Nat.primeFactors, ∏ p ∈ S, f p := by
    rw [Finset.sum_image fun e₁ h₁ e₂ h₂ heq ↦ by
      rw [← Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp h₁).2.2,
        ← Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp h₂).2.2, heq]]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have ht := totient_prod_primes (S := e.primeFactors) fun _ h ↦ Nat.prime_of_mem_primeFactors h
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp he).2.2, ht]
    rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_mul_distrib, one_div, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by simp [f, one_div, mul_comm]
  have hsum_pow : ∑ S ∈ (oddSqfreeSet n).image Nat.primeFactors, ∏ p ∈ S, f p ≤
      (∏ p ∈ P₀, (1 + f p)) * (∏ p ∈ P₁, (1 + f p)) - 1 := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun S ↦ ∏ p ∈ S, f p)
      (fun S hS ↦ by rcases Finset.mem_image.mp hS with ⟨e, he, rfl⟩; exact hmap e he)
      fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by dsimp [f]; positivity
    have h0 := Finset.add_sum_erase (P₀ ∪ P₁).powerset (fun S ↦ ∏ p ∈ S, f p)
      (Finset.mem_powerset.mpr (Finset.empty_subset _))
    rw [Finset.prod_empty] at h0; rw [← Finset.prod_union hdisj, Finset.prod_one_add]; linarith
  have hP0_lt : ∏ p ∈ P₀, (1 + f p) < 129 / 100 := by
    dsimp [P₀, f]; repeat rw [Finset.prod_insert (by decide)]
    rw [Finset.prod_singleton]; norm_num
  have hP1_sum : ∑ p ∈ P₁, f p ≤ 1 / 54 := by
    have h1 : ∑ p ∈ P₁, f p ≤ ∑ j ∈ Finset.Ico 14 n, f (2 * j + 1) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) fun _ _ _ ↦ by
        dsimp [f]; positivity).trans_eq (Finset.sum_image fun _ _ _ _ h ↦ by omega)
      rcases Finset.mem_filter.mp hp with ⟨hp_ico, hp_pr⟩
      have := Finset.mem_Ico.mp hp_ico; have := Nat.odd_iff.mp (hp_pr.odd_of_ne_two (by omega))
      exact Finset.mem_image.mpr ⟨(p - 1) / 2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    let g : ℕ → ℝ := fun j ↦ -(1 / (4 * (j : ℝ) - 2))
    have h2 : ∑ j ∈ Finset.Ico 14 n, f (2 * j + 1) ≤ g n - g 14 := by
      rw [← Finset.sum_Ico_sub g (by omega : 14 ≤ n)]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj_r : (14 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Ico.mp hj).1
      simp only [f, g, Nat.add_sub_cancel]; push_cast; rw [← sub_nonneg]
      have : (0 : ℝ) < 4 * j - 2 := by linarith
      have : (0 : ℝ) < 4 * ((j : ℝ) + 1) - 2 := by linarith
      have : (0 : ℝ) < (2 * (j : ℝ) + 1) * (2 * j) := by positivity
      field_simp; nlinarith
    have : (0 : ℝ) ≤ 1 / (4 * (n : ℝ) - 2) :=
      div_nonneg zero_le_one (by have : (300 : ℝ) ≤ n := (by exact_mod_cast hn); linarith)
    have hg14 : g 14 = -(1 / 54 : ℝ) := by dsimp [g]; norm_num
    rw [hg14] at h2; dsimp [g] at h2; linarith
  have hP1_le : ∏ p ∈ P₁, (1 + f p) ≤ 54 / 53 := by
    have hle1 : ∏ p ∈ P₁, (1 + f p) ≤ Real.exp (∑ p ∈ P₁, f p) := by
      rw [Real.exp_sum]; exact Finset.prod_le_prod₀ (fun _ _ ↦ by dsimp [f]; positivity)
        fun p _ ↦ by rw [add_comm]; exact Real.add_one_le_exp (f p)
    have hexp := Real.add_one_le_exp (-(1 / 54 : ℝ)); rw [Real.exp_neg] at hexp
    exact hle1.trans ((Real.exp_le_exp.mpr hP1_sum).trans
      (by nlinarith [Real.exp_pos (1 / 54), mul_inv_cancel₀ (Real.exp_pos (1 / 54)).ne']))
  linarith [(mul_le_mul_of_nonneg_left hP1_le (Finset.prod_nonneg fun _ _ ↦ by
    dsimp [f]; positivity)).trans_lt (mul_lt_mul_of_pos_right hP0_lt (by norm_num))]

private noncomputable def qroot (x : ℝ) : ℝ := Real.sqrt (Real.sqrt x)

private lemma qroot_nonneg (x : ℝ) : 0 ≤ qroot x := Real.sqrt_nonneg _

private lemma qroot_pos {x : ℝ} (hx : 0 < x) : 0 < qroot x :=
  Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx)

private lemma qroot_pow_four {x : ℝ} (hx : 0 ≤ x) : qroot x ^ 4 = x := by
  have h1 := Real.sq_sqrt (Real.sqrt_nonneg x); have h2 := Real.sq_sqrt hx; dsimp [qroot]; nlinarith

private lemma odd_sqfree_error_bound {n : ℕ} (hn : 300 ≤ n) :
    (1 / 2 : ℝ) * ∑ e ∈ oddSqfreeSet n, (1 : ℝ) / (e.totient : ℝ) < (n : ℝ) / 40 := by
  have hk_sq : ∀ k, 1 ≤ k → (2 * k + 1) ^ 2 ≤ 3 * 3 ^ k := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => norm_num | succ k _ ih => rw [pow_succ 3 k]; nlinarith
  have hterm_le : ∀ e ∈ oddSqfreeSet n,
      (1 : ℝ) / (e.totient : ℝ) ≤ qroot 3 / qroot (e : ℝ) ^ 3 := fun e he ↦ by
    rcases Finset.mem_filter.mp he with ⟨he_ioo, he_odd, he_sq⟩
    have he1 : 1 < e := (Finset.mem_Ioo.mp he_ioo).1
    have hS : ∀ p ∈ e.primeFactors, p.Prime ∧ Odd p := fun _ hp ↦ odd_mem_primeFactors he_odd hp
    have hprod_eq := Nat.prod_primeFactors_of_squarefree he_sq
    have hk1 : 1 ≤ e.primeFactors.card := Finset.one_le_card.mpr
      ⟨e.minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime he1.ne', Nat.minFac_dvd e, by omega⟩⟩
    have h3_le : 3 ^ e.primeFactors.card ≤ e := by
      calc 3 ^ e.primeFactors.card
          = ∏ _ ∈ e.primeFactors, 3 := (Finset.prod_const 3).symm
        _ ≤ ∏ p ∈ e.primeFactors, p := Finset.prod_le_prod fun p hp ↦ by
          have := (hS p hp).1.two_le; have := Nat.odd_iff.mp (hS p hp).2; omega
        _ = e := hprod_eq
    have hRsq := hprod_eq ▸ prod_sq_le_two_card_add_one_mul_totient_sq e.primeFactors hS
    have h2 : (2 * e.primeFactors.card + 1) ^ 2 ≤ 3 * e :=
      (hk_sq _ hk1).trans (Nat.mul_le_mul_left 3 h3_le)
    have h4 : e ^ 3 ≤ 3 * e.totient ^ 4 := Nat.le_of_mul_le_mul_left (by
      have hp1 := (Nat.pow_le_pow_left hRsq 2).trans
        ((mul_pow _ _ 2).le.trans (Nat.mul_le_mul_right _ h2))
      linarith [show e * e ^ 3 = (e ^ 2) ^ 2 by ring,
        show (e.totient ^ 2) ^ 2 = e.totient ^ 4 by ring,
        show 3 * e * (e.totient ^ 2) ^ 2 = e * (3 * e.totient ^ 4) by ring]) (by omega : 0 < e)
    have hle_qr : qroot (e : ℝ) ^ 3 ≤ qroot 3 * e.totient :=
      (pow_le_pow_iff_left₀ (pow_nonneg (qroot_nonneg _) 3)
        (mul_nonneg (qroot_nonneg _) (Nat.cast_nonneg _)) (by decide : 4 ≠ 0)).mp (by
        rw [← pow_mul, mul_comm 3 4, pow_mul, qroot_pow_four (by positivity),
          mul_pow, qroot_pow_four (by norm_num)]
        exact_mod_cast h4)
    rw [div_le_div_iff₀ (by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < e))
      (pow_pos (qroot_pos (by exact_mod_cast (by omega : 0 < e))) 3)]
    linarith
  have hsub : oddSqfreeSet n ⊆ (Finset.Ico 1 n).image (fun j : ℕ ↦ 2 * j + 1) := fun e he ↦ by
    rcases Finset.mem_filter.mp he with ⟨he_ioo, he_odd, _⟩
    have := Finset.mem_Ioo.mp he_ioo; have := Nat.odd_iff.mp he_odd
    exact Finset.mem_image.mpr ⟨(e - 1) / 2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  have hsum1 : ∑ e ∈ oddSqfreeSet n, (1 : ℝ) / e.totient ≤
      qroot 3 * ∑ j ∈ Finset.Ico 1 n, (1 : ℝ) / qroot (2 * j + 1) ^ 3 := by
    refine (Finset.sum_le_sum hterm_le).trans ((Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun _ _ _ ↦ div_nonneg (qroot_nonneg _) (pow_nonneg (qroot_nonneg _) 3)).trans_eq ?_)
    rw [Finset.sum_image (fun _ _ _ _ h ↦ by omega), Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
  have hsum2 : ∑ j ∈ Finset.Ico 1 n, (1 : ℝ) / qroot (2 * j + 1) ^ 3 ≤ 2 * qroot (2 * n) := by
    let g : ℕ → ℝ := fun j ↦ qroot (2 * (j : ℝ) - 1)
    have hdiff : ∀ j ∈ Finset.Ico 1 n, (1 : ℝ) / qroot (2 * j + 1) ^ 3 ≤ 2 * (g (j + 1) - g j) :=
      fun j hj ↦ by
        have : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Ico.mp hj).1
        set u := g j; set v := g (j + 1)
        have hv_eq : qroot (2 * (j : ℝ) + 1) = v := by dsimp [v, g]; congr 1; push_cast; ring
        have hv_pos : 0 < v := hv_eq ▸ qroot_pos (by linarith)
        have hu4 := qroot_pow_four (by linarith : 0 ≤ 2 * (j : ℝ) - 1)
        have hv4 : v ^ 4 = 2 * (j : ℝ) + 1 := hv_eq ▸ qroot_pow_four (by linarith)
        have huv : u ≤ v := by
          dsimp [u, v, g]; exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by push_cast; linarith))
        have huv2 : u ^ 2 ≤ v ^ 2 := by nlinarith [qroot_nonneg (2 * (j : ℝ) - 1)]
        have huv3 : u ^ 3 ≤ v ^ 3 := by nlinarith [qroot_nonneg (2 * (j : ℝ) - 1)]
        have h43 : v ^ 4 - u ^ 4 ≤ 4 * (v - u) * v ^ 3 := by
          have := mul_le_mul_of_nonneg_left huv (sq_nonneg v)
          have := mul_le_mul_of_nonneg_left huv2 hv_pos.le
          have hmul := mul_le_mul_of_nonneg_left (by linarith :
            v ^ 3 + v ^ 2 * u + v * u ^ 2 + u ^ 3 ≤ 4 * v ^ 3) (sub_nonneg.mpr huv)
          linarith [show v ^ 4 - u ^ 4 = (v - u) * (v ^ 3 + v ^ 2 * u + v * u ^ 2 + u ^ 3) by ring]
        rw [hv_eq, div_le_iff₀ (pow_pos hv_pos 3)]; change (1 : ℝ) ≤ 2 * (v - u) * v ^ 3
        change u ^ 4 = 2 * (j : ℝ) - 1 at hu4; linarith
    have htel := (Finset.sum_le_sum hdiff).trans_eq
      (by rw [← Finset.mul_sum, Finset.sum_Ico_sub g (by omega : 1 ≤ n)])
    have hg1 : g 1 = 1 := by dsimp [g, qroot]; norm_num
    have : g n ≤ qroot (2 * n) := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by linarith))
    rw [hg1] at htel; dsimp [g] at htel this; linarith
  have hfin : qroot 3 * qroot (2 * n) < (n : ℝ) / 40 := by
    have hpr : qroot 3 * qroot (2 * n) = qroot (6 * n) := by
      dsimp [qroot]
      rw [← Real.sqrt_mul (Real.sqrt_nonneg 3), ← Real.sqrt_mul (by norm_num)]; ring_nf
    have : (300 : ℝ) ≤ n := (by exact_mod_cast hn); have : (90000 : ℝ) ≤ n ^ 2 := by nlinarith
    have : (27000000 : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
    rw [hpr]; exact (pow_lt_pow_iff_left₀ (qroot_nonneg _) (by positivity)
      (by decide : 4 ≠ 0)).mp (by rw [qroot_pow_four (by positivity)]; nlinarith)
  linarith [mul_le_mul_of_nonneg_left (hsum1.trans
    (mul_le_mul_of_nonneg_left hsum2 (qroot_nonneg _))) (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- High-threshold coprime partner count bound: for every $n \ge 300$ and $m < n$ with
$n \le 2m$, at least $m + 1$ indices $0 \le i < n$ satisfy
`n - m ≤ coprimeIntervalLB n (2 * i + 1)`. -/
theorem le_card_filter_coprimeIntervalLB_of_large_m {n m : ℕ} (hn : 300 ≤ n) (hm : m < n)
    (h2m : n ≤ 2 * m) :
    m + 1 ≤ ((Finset.range n).filter (fun i ↦ n - m ≤ coprimeIntervalLB n (2 * i + 1))).card := by
  by_contra hnot
  set good := (Finset.range n).filter (fun i ↦ n - m ≤ coprimeIntervalLB n (2 * i + 1))
  set bad := (Finset.range n).filter (fun i ↦ coprimeIntervalLB n (2 * i + 1) < n - m)
  change ¬ m + 1 ≤ good.card at hnot; push Not at hnot
  have hpart : good.card + bad.card = n := by
    simpa only [good, bad, not_le, Finset.card_range] using
      Finset.card_filter_add_card_filter_not (s := Finset.range n)
        (fun i ↦ n - m ≤ coprimeIntervalLB n (2 * i + 1))
  let R : ℕ → ℕ := fun i ↦ ∏ p ∈ (2 * i + 1).primeFactors, p
  have ht_pos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - m)
  have hsum_bad : (3 / 8 : ℝ) * n < ∑ i ∈ bad, ((R i : ℝ) / (R i).totient - 1) := by
    have h1 := Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega : 0 < bad.card))
      fun i hi ↦ bad_index_ratio_lb hn hm h2m
        (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) (Finset.mem_filter.mp hi).2
    have hmul := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : n - m ≤ bad.card) :
      ((n - m : ℕ) : ℝ) ≤ bad.card) (by positivity : 0 ≤ (3 / 8 : ℝ) * n / ((n - m : ℕ) : ℝ))
    rw [Finset.sum_const, nsmul_eq_mul] at h1; rw [mul_comm, div_mul_cancel₀ _ ht_pos.ne'] at hmul
    linarith
  have hsum_range_ge : ∑ i ∈ bad, ((R i : ℝ) / (R i).totient - 1) ≤
      ∑ i ∈ Finset.range n, ((R i : ℝ) / (R i).totient - 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ ↦ by
      have htpos : (0 : ℝ) < (R i).totient := Nat.cast_pos.mpr
        (Nat.totient_pos.mpr (Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos))
      rw [sub_nonneg, one_le_div htpos]; exact_mod_cast Nat.totient_le (R i)
  have hsum_expand : ∑ i ∈ Finset.range n, ((R i : ℝ) / (R i).totient - 1) ≤
      (n : ℝ) * ∑ e ∈ oddSqfreeSet n, (1 : ℝ) / ((e : ℝ) * e.totient) +
        (1 / 2 : ℝ) * ∑ e ∈ oddSqfreeSet n, (1 : ℝ) / e.totient := by
    have h1 : ∑ i ∈ Finset.range n, ((R i : ℝ) / (R i).totient - 1) ≤ ∑ e ∈ oddSqfreeSet n,
        (((Finset.range n).filter (fun i ↦ e ∣ 2 * i + 1)).card : ℝ) * (1 / e.totient) := by
      refine (Finset.sum_le_sum fun i hi ↦
        div_totient_sub_one_le (Finset.mem_range.mp hi)).trans_eq ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine h1.trans (Finset.sum_le_sum fun e he ↦ ?_)
    rcases Finset.mem_Ioo.mp (Finset.mem_filter.mp he).1 with ⟨he1, hen⟩
    have hmul := mul_le_mul_of_nonneg_right (odd_card_filter_dvd_le n e he1 hen)
      (by positivity : 0 ≤ (1 : ℝ) / e.totient)
    linarith [show ((n : ℝ) / e + 1 / 2) * (1 / e.totient) =
      (n : ℝ) * ((1 : ℝ) / ((e : ℝ) * e.totient)) + (1 / 2 : ℝ) * ((1 : ℝ) / e.totient) by ring]
  have hmul_main := (mul_lt_mul_of_pos_left (odd_sqfree_main_bound hn)
    (Nat.cast_pos (α := ℝ) |>.mpr (by omega : 0 < n))).trans_eq (mul_comm _ _)
  linarith [odd_sqfree_error_bound hn, (by exact_mod_cast hn : (300 : ℝ) ≤ n)]

end Nat
