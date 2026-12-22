module

public import PaperLib.RepresentationTheory.Symmetric.LittlewoodRichardson
public import PaperLib.RepresentationTheory.Symmetric.TensorStandard
public import TauCeti.RepresentationTheory.Symmetric.Specht.Character

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RepresentationTheory.Symmetric.Specht.HookLength
import TauCeti.RepresentationTheory.Symmetric.Specht.MurnaghanNakayama
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Complete
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.JacobiTrudi

/-!
# Hook Partitions, Murnaghan–Nakayama Hook Characters, and Two-Hook Branching

This module develops the hook-partition predicate, hook-factorial statistic, Murnaghan–Nakayama
hook character evaluations on full cycles, two-hook Littlewood–Richardson multiplicities and
branching identities, and Stanley's hook character generating function:

1. **Hook partitions and hook-factorial statistic**: `Nat.Partition.IsHook`,
   `Nat.Partition.hookPartitions`, `Nat.Partition.adjoinOne`, `Nat.Partition.hookFactorial`, and
   the dimension-factorial identity $\dim_{\mathbb{Q}} S^{(n - k, 1^k)} \cdot (n - k - 1)! \, k! =
   (n - 1)!$.
2. **Murnaghan–Nakayama on $n$-cycles**: $\chi^{(n - k, 1^k)}((n)) = (-1)^k$ for $k < n$, and
   $\chi^\lambda((n)) = 0$ for every non-hook partition $\lambda \vdash n$ ($n \ge 1$).
3. **Two-hook Littlewood–Richardson coefficients and branching**: exact $\{0, 1\}$-formula for
   $c^\nu_{\lambda\mu}$ on hooks, the hook-restricted inverse-dimension sum
   $\sum_\nu c^\nu_{\lambda\mu} / \dim_{\mathbb{Q}} S^\nu = \frac{n + m}{(n + m - 1)!}
   t_{\lambda \circ \mu}$, and the companion signed-hook branching identity into $\beta^+$.
4. **Stanley's hook character generating function**:
   $\sum_{s=0}^m \chi^{(m + 1 - s, 1^s)}(\beta^+) \, x^s = \prod_{q \in \beta} (1 - (-x)^q)$
   over any commutative ring.
5. **Non-vacuity and sharpness witnesses**: concrete verifications in $S_3$ and $S_4$ together with
   the non-hook partition $(2, 2) \vdash 4$.

## Main declarations

* `Nat.Partition.IsHook`, `Nat.Partition.isHook_def`, `Nat.Partition.isHook_iff`,
  `Nat.Partition.isHook_hookPartition`, `Nat.Partition.not_isHook_zero`,
  `Nat.Partition.hookPartition_injective`, `Nat.Partition.instDecidableIsHook`,
  `Nat.Partition.IsHook.rowLen_of_pos_le_one`, `Nat.Partition.isHook_iff_rowLen_one_le_one`,
  `Nat.Partition.hookPartitions`, `Nat.Partition.hookPartitions_def`,
  `Nat.Partition.mem_hookPartitions`, `Nat.Partition.sum_hookPartitions`,
  `Nat.Partition.card_hookPartitions`, `Nat.Partition.adjoinOne`,
  `Nat.Partition.adjoinOne_def`, `Nat.Partition.adjoinOne_parts`.
* `Nat.Partition.hookFactorial`, `Nat.Partition.hookFactorial_def`,
  `Nat.Partition.hookFactorial_pos`,
  `Nat.Partition.finrank_spechtModule_hookPartition_mul_hookFactorial`.
* `Nat.Partition.spechtCharValue_hookPartition_indiscrete`,
  `Nat.Partition.spechtCharValue_indiscrete_eq_zero_of_not_isHook`.
* `Nat.Partition.littlewoodRichardsonCoeff_hookPartition_of_isHook`,
  `Nat.Partition.sum_hookPartitions_littlewoodRichardsonCoeff_div_finrank`,
  `Nat.Partition.sum_hookPartitions_spechtCharValue_mul_littlewoodRichardsonCoeff`.
* `Nat.Partition.sum_hookPartition_spechtCharValue_mul_pow`.
* `Nat.Partition.isHook_hookPartition_three_one`, `Nat.Partition.isHook_hookPartition_four_one`,
  `Nat.Partition.not_isHook_twoTwo`,
  `Nat.Partition.spechtCharValue_hookPartition_three_one_indiscrete`,
  `Nat.Partition.spechtCharValue_hookPartition_four_two_indiscrete`,
  `Nat.Partition.spechtCharValue_twoTwo_indiscrete`,
  `Nat.Partition.littlewoodRichardsonCoeff_hookPartition_two_one_two_zero_four_one`,
  `Nat.Partition.littlewoodRichardsonCoeff_hookPartition_two_one_two_zero_four_zero`,
  `Nat.Partition.sum_hookPartition_spechtCharValue_mul_pow_indiscrete_two`,
  `Nat.Partition.sum_hookPartition_spechtCharValue_mul_pow_indiscrete_three_eval_two`.

## References

* Marcel Novaes, *Semiclassical approach to $S$ matrix energy correlations and time delay in
  chaotic systems*, arXiv:2202.08609 (2022) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory Finset Module YoungDiagram
open PaperLib.Nat.Partition PaperLib.RepresentationTheory.Symmetric
open scoped BigOperators Nat

/-! ### Hook Partition Predicate, Enumeration, and Adjoining a Unit Part -/

namespace Nat.Partition

/-- Predicate asserting that a partition $\lambda \vdash n$ is a hook partition
$(n - k, 1^k)$ for some $k < n$. In particular, no partition of $0$ is a hook. -/
def IsHook {n : ℕ} (lam : n.Partition) : Prop :=
  ∃ k < n, lam = hookPartition n k

/-- Defining characterization of `Nat.Partition.IsHook`. -/
theorem isHook_def {n : ℕ} (lam : n.Partition) :
    lam.IsHook ↔ ∃ k < n, lam = hookPartition n k := Iff.rfl

/-- Simp/grind characterization of `Nat.Partition.IsHook`. -/
@[simp, grind =]
theorem isHook_iff {n : ℕ} (lam : n.Partition) :
    lam.IsHook ↔ ∃ k < n, lam = hookPartition n k := Iff.rfl

/-- Every `hookPartition n k` with $k < n$ is a hook partition. -/
theorem isHook_hookPartition {n k : ℕ} (hk : k < n) : (hookPartition n k).IsHook := ⟨k, hk, rfl⟩

/-- No partition of $0$ is a hook partition. -/
theorem not_isHook_zero (lam : (0 : ℕ).Partition) : ¬ lam.IsHook := by
  rintro ⟨k, hk, -⟩; exact Nat.not_lt_zero k hk

/-- On indices $k < n$, `Nat.Partition.hookPartition n` is injective. -/
theorem hookPartition_injective {n k₁ k₂ : ℕ} (hk₁ : k₁ < n) (hk₂ : k₂ < n)
    (h : hookPartition n k₁ = hookPartition n k₂) : k₁ = k₂ := by
  have hc := congrArg (fun p : n.Partition ↦ (ofPartition p).colLen 0) h
  rw [colLen_zero_ofPartition_hookPartition hk₁, colLen_zero_ofPartition_hookPartition hk₂] at hc
  omega

/-- Decidability of `Nat.Partition.IsHook`. -/
instance instDecidableIsHook {n : ℕ} (lam : n.Partition) : Decidable lam.IsHook :=
  decidable_of_iff (∃ k : Fin n, lam = hookPartition n k)
    ⟨fun ⟨k, hk⟩ ↦ (isHook_iff lam).mpr ⟨k, k.isLt, hk⟩,
     fun h ↦ let ⟨k, hk, h'⟩ := (isHook_iff lam).mp h; ⟨⟨k, hk⟩, h'⟩⟩

/-- Every row $r \ge 1$ of the Young diagram of a hook partition has length at most $1$. -/
theorem IsHook.rowLen_of_pos_le_one {n : ℕ} {lam : n.Partition} (h : lam.IsHook)
    {r : ℕ} (hr : 1 ≤ r) : (ofPartition lam).rowLen r ≤ 1 := by
  obtain ⟨k, hk, rfl⟩ := h
  rw [rowLen_ofPartition_hookPartition_of_pos hk hr]
  split_ifs <;> omega

/-- For $n \ge 1$, a partition $\lambda \vdash n$ is a hook partition if and only if the second
row of its Young diagram has length at most $1$. -/
theorem isHook_iff_rowLen_one_le_one {n : ℕ} (hn : 0 < n) (lam : n.Partition) :
    lam.IsHook ↔ (ofPartition lam).rowLen 1 ≤ 1 := by
  refine ⟨fun h ↦ h.rowLen_of_pos_le_one le_rfl, fun hrow ↦ ?_⟩
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_one.mpr hn
  have hne : lam.parts ≠ 0 := fun h0 ↦ by
    have hs := lam.parts_sum; rw [h0, Multiset.sum_zero] at hs; omega
  have hpos : 0 < lam.parts.card := Multiset.card_pos.mpr hne
  have hle : lam.parts.card ≤ n' + 1 := lam.card_parts_le
  set k := lam.parts.card - 1
  have hk : k < n' + 1 := by omega
  have hcol : (ofPartition lam).colLen 0 = k + 1 := by rw [colLen_zero_ofPartition]; omega
  refine ⟨k, hk, ofPartition_injective (rowLen_injective (funext fun r ↦ ?_))⟩
  have hrest : ∀ r ≥ 1, (ofPartition lam).rowLen r =
      (ofPartition (hookPartition (n' + 1) k)).rowLen r := fun r hr ↦ by
    rw [rowLen_ofPartition_hookPartition_of_pos hk hr]
    split_ifs with hrk
    · have hkmem : (k, 0) ∈ ofPartition lam := mem_iff_lt_colLen.mpr (by omega)
      have hrmem : (r, 0) ∈ ofPartition lam := (ofPartition lam).up_left_mem hrk le_rfl hkmem
      have hlt : 0 < (ofPartition lam).rowLen r := mem_iff_lt_rowLen.mp hrmem
      have hanti : (ofPartition lam).rowLen r ≤ (ofPartition lam).rowLen 1 :=
        (ofPartition lam).rowLen_anti 1 r hr
      omega
    · exact rowLen_eq_zero_iff.mpr (by omega)
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hsum₁ : (ofPartition lam).card =
        ∑ i ∈ Finset.range (n' + 1), (ofPartition lam).rowLen i :=
      card_eq_sum_range_rowLen _ (by omega)
    have hsum₂ : (ofPartition (hookPartition (n' + 1) k)).card =
        ∑ i ∈ Finset.range (n' + 1), (ofPartition (hookPartition (n' + 1) k)).rowLen i :=
      card_eq_sum_range_rowLen _ (by rw [colLen_zero_ofPartition_hookPartition hk]; omega)
    rw [Finset.sum_range_succ', card_ofPartition] at hsum₁ hsum₂
    have htail : ∑ i ∈ Finset.range n', (ofPartition lam).rowLen (i + 1) =
        ∑ i ∈ Finset.range n', (ofPartition (hookPartition (n' + 1) k)).rowLen (i + 1) :=
      Finset.sum_congr rfl fun i _ ↦ hrest (i + 1) (Nat.succ_pos i)
    omega
  · exact hrest r hr

/-- Finite set of all hook partitions of $n$. -/
def hookPartitions (n : ℕ) : Finset n.Partition := Finset.univ.filter IsHook

/-- Defining equation for `Nat.Partition.hookPartitions`. -/
theorem hookPartitions_def (n : ℕ) : hookPartitions n = Finset.univ.filter IsHook := (rfl)

/-- Membership in `Nat.Partition.hookPartitions n` characterizes `Nat.Partition.IsHook`. -/
@[simp]
theorem mem_hookPartitions {n : ℕ} {lam : n.Partition} :
    lam ∈ hookPartitions n ↔ lam.IsHook := by simp [hookPartitions_def]

/-- Summing a function over `Nat.Partition.hookPartitions n` reindexes to `Finset.range n`. -/
theorem sum_hookPartitions {M : Type*} [AddCommMonoid M] (n : ℕ) (f : n.Partition → M) :
    ∑ lam ∈ hookPartitions n, f lam = ∑ k ∈ Finset.range n, f (hookPartition n k) := by
  symm
  refine Finset.sum_bij (fun k _ ↦ hookPartition n k)
    (fun k hk ↦ mem_hookPartitions.mpr (isHook_hookPartition (Finset.mem_range.mp hk)))
    (fun k₁ hk₁ k₂ hk₂ h ↦
      hookPartition_injective (Finset.mem_range.mp hk₁) (Finset.mem_range.mp hk₂) h)
    (fun lam hlam ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨k, hk, rfl⟩ := mem_hookPartitions.mp hlam
  exact ⟨k, Finset.mem_range.mpr hk, rfl⟩

/-- There are exactly $n$ hook partitions of $n$. -/
theorem card_hookPartitions (n : ℕ) : (hookPartitions n).card = n := by
  have h := sum_hookPartitions n (fun _ ↦ (1 : ℕ))
  rw [Finset.sum_const, Finset.sum_const, Finset.card_range, smul_eq_mul, smul_eq_mul,
    mul_one, mul_one] at h
  exact h

/-- Partition $\beta^+ \vdash (m + 1)$ obtained from $\beta \vdash m$ by adjoining a part of size
$1$. -/
def adjoinOne {m : ℕ} (β : m.Partition) : (m + 1).Partition where
  parts := 1 ::ₘ β.parts
  parts_pos {x} hx := by
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact Nat.one_pos
    · exact β.parts_pos hx
  parts_sum := by simp [β.parts_sum, Nat.add_comm]

/-- Defining equation for `Nat.Partition.adjoinOne`. -/
theorem adjoinOne_def {m : ℕ} (β : m.Partition) :
    β.adjoinOne = ⟨1 ::ₘ β.parts, fun {x} hx ↦ by
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · exact Nat.one_pos
      · exact β.parts_pos hx, by simp [β.parts_sum, Nat.add_comm]⟩ := (rfl)

/-- The parts multiset of `β.adjoinOne` is `1 ::ₘ β.parts`. -/
@[simp]
theorem adjoinOne_parts {m : ℕ} (β : m.Partition) : β.adjoinOne.parts = 1 ::ₘ β.parts := (rfl)

/-! ### Hook Factorial Statistic and Specht Dimension Identity -/

/-- Hook factorial statistic $t_\lambda = (n - k - 1)! \, k!$ associated with the hook partition
$\lambda = (n - k, 1^k) \vdash n$. -/
def hookFactorial (n k : ℕ) : ℕ := (n - k - 1)! * k !

/-- Defining equation for `Nat.Partition.hookFactorial`. -/
theorem hookFactorial_def (n k : ℕ) : hookFactorial n k = (n - k - 1)! * k ! := (rfl)

/-- `Nat.Partition.hookFactorial n k` is always strictly positive. -/
theorem hookFactorial_pos (n k : ℕ) : 0 < hookFactorial n k :=
  mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)

/-- For any hook partition $\lambda = (n - k, 1^k)$ with $k < n$, the product of the Specht
module dimension $\dim_{\mathbb{Q}} S^\lambda$ and $t_\lambda = (n - k - 1)! \, k!$ equals
$(n - 1)!$. -/
theorem finrank_spechtModule_hookPartition_mul_hookFactorial {n k : ℕ} (hk : k < n) :
    Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) (hookPartition n k)) *
        hookFactorial n k = (n - 1)! := by
  rw [finrank_spechtModule_hookPartition hk, hookFactorial_def,
    show n - k - 1 = n - 1 - k by omega, mul_comm ((n - 1 - k)!), ← mul_assoc]
  exact Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n - 1)

/-! ### Murnaghan–Nakayama Evaluation of Hook Characters on $n$-Cycles -/

private theorem parts_eq_zero_of_zero (τ : (0 : ℕ).Partition) : τ.parts = 0 :=
  Multiset.eq_zero_of_forall_notMem fun x hx ↦ by
    have hpos := τ.parts_pos hx; have hle := Multiset.le_sum_of_mem hx
    rw [τ.parts_sum] at hle; omega

private theorem ofPartition_partition_zero_eq_bot (τ : (0 : ℕ).Partition) :
    ofPartition τ = ⊥ := by
  ext c; simp only [mem_cells, notMem_bot, iff_false]; intro hc
  have hpos : 0 < (ofPartition τ).card := Finset.card_pos.mpr ⟨c, hc⟩
  rw [card_ofPartition] at hpos; omega

private theorem spechtCharValue_partition_zero (τ ν : (0 : ℕ).Partition) :
    TauCeti.spechtCharValue τ ν = 1 := by
  obtain ⟨π, hπ⟩ := (TauCeti.partitionEquivConjClasses 0 ν).exists_rep
  rw [TauCeti.spechtCharValue_eq_spechtChar τ ν hπ, Subsingleton.elim π 1, TauCeti.spechtChar_one]
  have hmul := TauCeti.finrank_spechtModule_mul_prod_hookLength τ
  have hcells : (ofPartition τ).cells = ∅ := by
    rw [← Finset.card_eq_zero]; change (ofPartition τ).card = 0; rw [card_ofPartition]
  rw [hcells, Finset.prod_empty, mul_one, Nat.factorial_zero] at hmul
  exact_mod_cast hmul

private theorem indiscrete_parts_eq_cons_zero {n : ℕ} (hn : 0 < n) (ν : (0 : ℕ).Partition) :
    (indiscrete n).parts = n ::ₘ ν.parts := by
  rw [indiscrete_parts hn.ne', parts_eq_zero_of_zero ν]; rfl

private theorem isRimHook_ofPartition_hookPartition_bot {n k : ℕ} (hk : k < n) :
    (ofPartition (hookPartition n k)).IsRimHook ⊥ where
  le := bot_le
  ne := fun h ↦ by
    have hc := congrArg YoungDiagram.card h
    have hbot : (⊥ : YoungDiagram).card = 0 := Finset.card_empty
    rw [card_ofPartition, hbot] at hc; omega
  ordConnected := ⟨fun i _ j hj m hm ↦ by
    simp only [Set.mem_ofPred_eq, rowLen_bot] at hj ⊢
    exact lt_of_lt_of_le hj ((ofPartition (hookPartition n k)).rowLen_anti m j hm.2)⟩
  rowLen_succ := fun i _ hi' ↦ by
    simp only [rowLen_bot] at hi' ⊢
    rw [rowLen_ofPartition_hookPartition_of_pos hk (by omega : 1 ≤ i + 1)] at hi' ⊢
    split_ifs at hi' ⊢ <;> omega

private theorem rimHookHeight_ofPartition_hookPartition_bot {n k : ℕ} (hk : k < n) :
    (ofPartition (hookPartition n k)).rimHookHeight ⊥ = k := by
  have hrows : (ofPartition (hookPartition n k)).rimHookRows ⊥ = Finset.Icc 0 k := by
    ext i; rw [mem_rimHookRows, rowLen_bot, Finset.mem_Icc]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [rowLen_ofPartition_hookPartition_zero hk]; omega
    · rw [rowLen_ofPartition_hookPartition_of_pos hk hi]; split_ifs <;> omega
  rw [rimHookHeight_eq_sub hrows, Nat.sub_zero]

/-- **Murnaghan–Nakayama hook character formula on $n$-cycles**: for $k < n$, the character of
the hook Specht module $S^{(n - k, 1^k)}$ evaluated on an $n$-cycle is $(-1)^k$. -/
theorem spechtCharValue_hookPartition_indiscrete {n k : ℕ} (hk : k < n) :
    TauCeti.spechtCharValue (hookPartition n k) (indiscrete n) = (-1 : ℤ) ^ k := by
  classical
  let ν : (0 : ℕ).Partition := indiscrete 0
  rw [TauCeti.spechtCharValue_eq_sum_rimHook (hookPartition n k)
    (indiscrete n) ν (indiscrete_parts_eq_cons_zero (by omega) ν)]
  have hfilt : (Finset.univ.filter fun τ : (0 : ℕ).Partition ↦
      (ofPartition (hookPartition n k)).IsRimHook (ofPartition τ)) = {ν} := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      ofPartition_partition_zero_eq_bot]
    exact ⟨fun _ ↦ Nat.Partition.ext
        ((parts_eq_zero_of_zero τ).trans (parts_eq_zero_of_zero ν).symm),
      fun h ↦ by subst h; exact isRimHook_ofPartition_hookPartition_bot hk⟩
  rw [hfilt, Finset.sum_singleton, ofPartition_partition_zero_eq_bot,
    spechtCharValue_partition_zero, mul_one, rimHookHeight_ofPartition_hookPartition_bot hk]

/-- **Murnaghan–Nakayama vanishing on $n$-cycles for non-hooks**: for $n \ge 1$, if
$\lambda \vdash n$ is not a hook partition, then $\chi^\lambda((n)) = 0$. -/
theorem spechtCharValue_indiscrete_eq_zero_of_not_isHook {n : ℕ} (hn : 0 < n)
    {lam : n.Partition} (h : ¬ lam.IsHook) :
    TauCeti.spechtCharValue lam (indiscrete n) = 0 := by
  classical
  let ν : (0 : ℕ).Partition := indiscrete 0
  rw [TauCeti.spechtCharValue_eq_sum_rimHook lam (indiscrete n) ν
    (indiscrete_parts_eq_cons_zero hn ν)]
  have hnot : ¬ (ofPartition lam).IsRimHook ⊥ := fun hrim ↦
    h ((isHook_iff_rowLen_one_le_one hn lam).mpr (by
      by_cases h1 : 0 < (ofPartition lam).rowLen 1
      · have hanti : (ofPartition lam).rowLen 1 ≤ (ofPartition lam).rowLen 0 :=
          (ofPartition lam).rowLen_anti 0 1 (Nat.zero_le 1)
        have h0 : 0 < (ofPartition lam).rowLen 0 := lt_of_lt_of_le h1 hanti
        have hsucc := hrim.rowLen_succ 0 (by rw [rowLen_bot]; exact h0)
          (by rw [rowLen_bot]; exact h1)
        rw [rowLen_bot] at hsucc
        change (ofPartition lam).rowLen 1 = 1 at hsucc
        omega
      · omega))
  have hfilt : (Finset.univ.filter fun τ : (0 : ℕ).Partition ↦
      (ofPartition lam).IsRimHook (ofPartition τ)) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun τ _ hτ ↦
      hnot (by rwa [ofPartition_partition_zero_eq_bot] at hτ)
  rw [hfilt, Finset.sum_empty]

/-! ### Two-Hook Littlewood–Richardson Coefficients and Branching -/

private theorem sum_Ico_ite_eq_nat (a b c : ℕ) :
    ∑ i ∈ Finset.Ico a b, (if i = c then 1 else 0) = if a ≤ c ∧ c < b then 1 else 0 := by
  by_cases hc : a ≤ c ∧ c < b
  · rw [ite_eq_left hc, Finset.sum_ite_eq' (Finset.Ico a b) c,
      ite_eq_left (Finset.mem_Ico.mpr hc)]
  · rw [ite_eq_right hc]
    exact Finset.sum_eq_zero fun i hi ↦ by rw [Finset.mem_Ico] at hi; exact ite_eq_right (by omega)

private theorem mem_sdiff_ofPartition_hookPartition {n m k r : ℕ}
    (hk : k < n) (hr : r < n + m) (i j : ℕ) :
    (i, j) ∈ (ofPartition (hookPartition (n + m) r)).cells \
        (ofPartition (hookPartition n k)).cells ↔
      (i = 0 ∧ n - k ≤ j ∧ j < n + m - r) ∨ (k + 1 ≤ i ∧ i ≤ r ∧ j = 0) := by
  rw [Finset.mem_sdiff, mem_cells, mem_cells, mem_iff_lt_rowLen, mem_iff_lt_rowLen, not_lt]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [rowLen_ofPartition_hookPartition_zero hk, rowLen_ofPartition_hookPartition_zero hr]; omega
  · rw [rowLen_ofPartition_hookPartition_of_pos hk hi,
      rowLen_ofPartition_hookPartition_of_pos hr hi]; split_ifs <;> omega

private theorem le_bounds_of_hookPartition {n m k r : ℕ} (hk : k < n) (hr : r < n + m)
    (hle : ofPartition (hookPartition n k) ≤ ofPartition (hookPartition (n + m) r)) :
    k ≤ r ∧ r ≤ m + k := by
  have hrow := rowLen_le_of_le hle 0
  rw [rowLen_ofPartition_hookPartition_zero hk, rowLen_ofPartition_hookPartition_zero hr] at hrow
  have hcol := colLen_le_of_le hle 0
  rw [colLen_zero_ofPartition_hookPartition hk, colLen_zero_ofPartition_hookPartition hr] at hcol
  omega

private theorem rowCount_zero_of_lrTableau_hook {n m k l r : ℕ}
    (hk : k < n) (hr : r < n + m)
    (T : TauCeti.LRTableau (ofPartition (hookPartition n k))
      (ofPartition (hookPartition (n + m) r))
      (ofPartition (hookPartition m l))) (c : ℕ) :
    T.val.rowCount 0 c = if c = 0 then (n + m - r) - (n - k) else 0 := by
  rw [T.val.rowCount_def, rowLen_ofPartition_hookPartition_zero hk,
    rowLen_ofPartition_hookPartition_zero hr]
  have hzero : ∀ j ∈ Finset.Ico (n - k) (n + m - r), T.val 0 j = 0 := fun j hj ↦ by
    have hmem : (0, j) ∈ (ofPartition (hookPartition (n + m) r)).cells \
        (ofPartition (hookPartition n k)).cells :=
      (mem_sdiff_ofPartition_hookPartition hk hr 0 j).mpr (Or.inl ⟨rfl, Finset.mem_Ico.mp hj⟩)
    have hle := T.entry_le 0 j; omega
  split_ifs with hc
  · subst hc; rw [Finset.filter_true_of_mem hzero, Nat.card_Ico]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun j hj hEq ↦ hc (hEq.symm.trans (hzero j hj))

private theorem rowCount_pos_of_lrTableau_hook {n m k l r : ℕ}
    (hk : k < n) (hr : r < n + m)
    (T : TauCeti.LRTableau (ofPartition (hookPartition n k))
      (ofPartition (hookPartition (n + m) r))
      (ofPartition (hookPartition m l))) {i : ℕ} (hi : 1 ≤ i) (c : ℕ) :
    T.val.rowCount i c =
      if k + 1 ≤ i ∧ i ≤ r then (if T.val i 0 = c then 1 else 0) else 0 := by
  rw [T.val.rowCount_def, rowLen_ofPartition_hookPartition_of_pos hk hi,
    rowLen_ofPartition_hookPartition_of_pos hr hi]
  by_cases hik : i ≤ k <;> by_cases hir : i ≤ r
  · simp [hik, hir]
  · simp [hik, hir]
  · have h1 : k + 1 ≤ i ∧ i ≤ r := ⟨by omega, hir⟩
    rw [ite_eq_right hik, ite_eq_left hir, ite_eq_left h1, Nat.Ico_zero_eq_range, Finset.range_one]
    by_cases hc : T.val i 0 = c
    · rw [Finset.filter_singleton, ite_eq_left hc, Finset.card_singleton, ite_eq_left hc]
    · rw [Finset.filter_singleton, ite_eq_right hc, Finset.card_empty, ite_eq_right hc]
  · simp [hik, hir]

private theorem col_strict_add_of_lrTableau_hook {n m k l r : ℕ}
    (hk : k < n) (hr : r < n + m)
    (T : TauCeti.LRTableau (ofPartition (hookPartition n k))
      (ofPartition (hookPartition (n + m) r))
      (ofPartition (hookPartition m l)))
    {a b : ℕ} (ha : k + 1 ≤ a) (hab : a ≤ b) (hb : b ≤ r) :
    T.val a 0 + (b - a) ≤ T.val b 0 := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hb0 : (b, 0) ∉ ofPartition (hookPartition n k) := by
      rw [mem_iff_lt_rowLen, rowLen_ofPartition_hookPartition_of_pos hk (by omega)]
      split_ifs <;> omega
    have hb1 : (b + 1, 0) ∈ ofPartition (hookPartition (n + m) r) := by
      rw [mem_iff_lt_rowLen, rowLen_ofPartition_hookPartition_of_pos hr (by omega)]
      split_ifs; omega
    have hlt := T.val.col_strict (Nat.lt_succ_self b) hb0 hb1
    rw [Nat.succ_eq_add_one] at hlt
    rw [show b + 1 - a = (b - a) + 1 by omega]
    omega

private theorem range_eq_of_lrTableau_hook {n m k l r : ℕ}
    (hk : k < n) (hl : l < m) (hr : r < n + m)
    (T : TauCeti.LRTableau (ofPartition (hookPartition n k))
      (ofPartition (hookPartition (n + m) r))
      (ofPartition (hookPartition m l))) :
    r = k + l ∨ r = k + l + 1 := by
  have hbounds := le_bounds_of_hookPartition hk hr T.val.le
  have hsum : ∑ i ∈ Finset.range (r + 1), T.val.rowCount i 0 = m - l := by
    rw [T.val.sum_range_rowCount_eq_content 0
      (by rw [colLen_zero_ofPartition_hookPartition hr]),
      T.property.1, rowLen_ofPartition_hookPartition_zero hl]
  rw [Finset.sum_range_succ', rowCount_zero_of_lrTableau_hook hk hr T 0, ite_eq_left rfl,
    Finset.range_eq_Ico] at hsum
  have hsub : ∑ i ∈ Finset.Ico 0 r, T.val.rowCount (i + 1) 0 ≤ 1 := by
    by_contra! hgt
    have hex : ∃ i ∈ Finset.Ico 0 r, 0 < T.val.rowCount (i + 1) 0 := by
      by_contra! hall
      have h0 : ∑ i ∈ Finset.Ico 0 r, T.val.rowCount (i + 1) 0 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ Nat.eq_zero_of_le_zero (hall i hi)
      omega
    obtain ⟨i₁, hi₁, hpos₁⟩ := hex
    have hi₁' : k + 1 ≤ i₁ + 1 ∧ i₁ + 1 ≤ r ∧ T.val (i₁ + 1) 0 = 0 := by
      rw [rowCount_pos_of_lrTableau_hook hk hr T (Nat.succ_pos i₁) 0] at hpos₁
      split_ifs at hpos₁ with ha hb <;> first | exact ⟨ha.1, ha.2, hb⟩ | omega
    have hrest0 : ∀ i ∈ (Finset.Ico 0 r).erase i₁, T.val.rowCount (i + 1) 0 = 0 := fun i hi ↦ by
      obtain ⟨hne, _⟩ := Finset.mem_erase.mp hi
      rw [rowCount_pos_of_lrTableau_hook hk hr T (Nat.succ_pos i) 0]
      split_ifs with ha hb
      · exfalso; rcases lt_or_gt_of_ne hne with hlt | hlt
        · have := col_strict_add_of_lrTableau_hook hk hr T ha.1 (by omega) hi₁'.2.1; omega
        · have := col_strict_add_of_lrTableau_hook hk hr T hi₁'.1 (by omega) ha.2; omega
      · rfl
      · rfl
    have hsplit := Finset.add_sum_erase (Finset.Ico 0 r) (fun i ↦ T.val.rowCount (i + 1) 0) hi₁
    rw [Finset.sum_eq_zero hrest0, add_zero, rowCount_pos_of_lrTableau_hook hk hr T
      (Nat.succ_pos i₁) 0, ite_eq_left ⟨hi₁'.1, hi₁'.2.1⟩, ite_eq_left hi₁'.2.2] at hsplit
    omega
  omega

private theorem unique_entry_of_lrTableau_hook {n m k l d : ℕ}
    (hk : k < n) (hl : l < m) (hd : d = 0 ∨ d = 1)
    (T : TauCeti.LRTableau (ofPartition (hookPartition n k))
      (ofPartition (hookPartition (n + m) (k + l + d)))
      (ofPartition (hookPartition m l)))
    {i : ℕ} (hi1 : k + 1 ≤ i) (hi2 : i ≤ k + l + d) :
    T.val i 0 = i - (k + d) := by
  have hr : k + l + d < n + m := by omega
  have hup : T.val (k + l + d) 0 ≤ l := by
    have hpos : 0 < T.val.content (T.val (k + l + d) 0) := by
      rw [T.val.content_apply, Finset.card_pos]
      exact ⟨(k + l + d, 0), Finset.mem_filter.mpr
        ⟨(mem_sdiff_ofPartition_hookPartition hk hr (k + l + d) 0).mpr
          (Or.inr ⟨by omega, le_rfl, rfl⟩), rfl⟩⟩
    rw [T.property.1] at hpos
    rcases Nat.eq_zero_or_pos (T.val (k + l + d) 0) with h0 | hc
    · omega
    · rw [rowLen_ofPartition_hookPartition_of_pos hl hc] at hpos
      split_ifs at hpos <;> omega
  have hlow : 1 - d ≤ T.val (k + 1) 0 := by
    rcases hd with rfl | rfl
    · have hsum : ∑ j ∈ Finset.range (k + l + 0 + 1), T.val.rowCount j 0 = m - l := by
        rw [T.val.sum_range_rowCount_eq_content 0
          (by rw [colLen_zero_ofPartition_hookPartition hr]),
          T.property.1, rowLen_ofPartition_hookPartition_zero hl]
      rw [Finset.sum_range_succ', rowCount_zero_of_lrTableau_hook hk hr T 0, ite_eq_left rfl,
        show n + m - (k + l + 0) - (n - k) = m - l by omega] at hsum
      have h0 : T.val.rowCount (k + 1) 0 = 0 :=
        (Finset.sum_eq_zero_iff.mp (Nat.add_right_cancel (hsum.trans (zero_add (m - l)).symm)))
          k (Finset.mem_range.mpr (by omega))
      rw [rowCount_pos_of_lrTableau_hook hk hr T (by omega) 0,
        ite_eq_left ⟨le_rfl, by omega⟩] at h0
      split_ifs at h0; omega
    · omega
  have h1 := col_strict_add_of_lrTableau_hook hk hr T le_rfl hi1 hi2
  have h2 := col_strict_add_of_lrTableau_hook hk hr T hi1 hi2 le_rfl
  omega

private def hookLRSkewTableau (n m k l d : ℕ) (hk : k < n) (hl : l < m) (hd : d = 0 ∨ d = 1) :
    TauCeti.SkewSemistandardYoungTableau
      (ofPartition (hookPartition n k))
      (ofPartition (hookPartition (n + m) (k + l + d))) where
  entry i j :=
    if i = 0 ∧ n - k ≤ j ∧ j < n + m - (k + l + d) then 0
    else if k + 1 ≤ i ∧ i ≤ k + l + d ∧ j = 0 then i - (k + d)
    else 0
  le := by
    have hr : k + l + d < n + m := by omega
    rw [le_iff_forall_rowLen_le]; intro i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [rowLen_ofPartition_hookPartition_zero hk,
        rowLen_ofPartition_hookPartition_zero hr]; omega
    · rw [rowLen_ofPartition_hookPartition_of_pos hk hi,
        rowLen_ofPartition_hookPartition_of_pos hr hi]; split_ifs <;> omega
  row_weak' {i j₁ j₂} hj h₁ h₂ := by
    have hr : k + l + d < n + m := by omega
    rw [mem_iff_lt_rowLen] at h₁ h₂
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [rowLen_ofPartition_hookPartition_zero hk] at h₁
      rw [rowLen_ofPartition_hookPartition_zero hr] at h₂
      simp only [true_and]; split_ifs <;> omega
    · rw [rowLen_ofPartition_hookPartition_of_pos hr hi] at h₂
      split_ifs at h₂ <;> omega
  col_strict' {i₁ i₂ j} hi h₁ h₂ := by
    have hr : k + l + d < n + m := by omega
    rw [mem_iff_lt_rowLen] at h₁ h₂
    rw [rowLen_ofPartition_hookPartition_of_pos hr (by omega)] at h₂
    by_cases hir : i₂ ≤ k + l + d
    · rw [ite_eq_left hir] at h₂
      obtain rfl : j = 0 := by omega
      have hk1 : k + 1 ≤ i₁ := by
        rcases Nat.eq_zero_or_pos i₁ with rfl | hi₁
        · rw [rowLen_ofPartition_hookPartition_zero hk] at h₁; omega
        · rw [rowLen_ofPartition_hookPartition_of_pos hk hi₁] at h₁
          by_cases hik : i₁ ≤ k
          · rw [ite_eq_left hik] at h₁; omega
          · omega
      have hne1 : ¬ (i₁ = 0 ∧ n - k ≤ 0 ∧ 0 < n + m - (k + l + d)) :=
        fun h ↦ False.elim (by omega)
      have hne2 : ¬ (i₂ = 0 ∧ n - k ≤ 0 ∧ 0 < n + m - (k + l + d)) :=
        fun h ↦ False.elim (by omega)
      rw [ite_eq_right hne1, ite_eq_right hne2,
        ite_eq_left ⟨hk1, by omega, rfl⟩, ite_eq_left ⟨by omega, hir, rfl⟩]
      omega
    · rw [ite_eq_right hir] at h₂; omega
  zeros_inner' {i j} hij := by
    rw [mem_iff_lt_rowLen] at hij
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [rowLen_ofPartition_hookPartition_zero hk] at hij; split_ifs <;> omega
    · rw [rowLen_ofPartition_hookPartition_of_pos hk hi] at hij
      split_ifs at hij <;> split_ifs <;> omega
  zeros' {i j} hij := by
    have hr : k + l + d < n + m := by omega
    rw [mem_iff_lt_rowLen] at hij
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [rowLen_ofPartition_hookPartition_zero hr] at hij; split_ifs <;> omega
    · rw [rowLen_ofPartition_hookPartition_of_pos hr hi] at hij
      split_ifs at hij <;> split_ifs <;> omega

private theorem hookLRSkewTableau_apply (n m k l d : ℕ)
    (hk : k < n) (hl : l < m) (hd : d = 0 ∨ d = 1) (i j : ℕ) :
    hookLRSkewTableau n m k l d hk hl hd i j =
      if i = 0 ∧ n - k ≤ j ∧ j < n + m - (k + l + d) then 0
      else if k + 1 ≤ i ∧ i ≤ k + l + d ∧ j = 0 then i - (k + d)
      else 0 := rfl

private theorem rowCount_hookLRSkewTableau (n m k l d : ℕ)
    (hk : k < n) (hl : l < m) (hd : d = 0 ∨ d = 1) (i c : ℕ) :
    (hookLRSkewTableau n m k l d hk hl hd).rowCount i c =
      if i = 0 then (if c = 0 then m - l - d else 0)
      else if k + 1 ≤ i ∧ i ≤ k + l + d then (if i = k + d + c then 1 else 0)
      else 0 := by
  have hr : k + l + d < n + m := by omega
  rw [(hookLRSkewTableau n m k l d hk hl hd).rowCount_def]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [rowLen_ofPartition_hookPartition_zero hk,
      rowLen_ofPartition_hookPartition_zero hr, ite_eq_left rfl]
    have hval : ∀ j ∈ Finset.Ico (n - k) (n + m - (k + l + d)),
        hookLRSkewTableau n m k l d hk hl hd 0 j = 0 := fun j hj ↦ by
      rw [hookLRSkewTableau_apply, ite_eq_left ⟨rfl, Finset.mem_Ico.mp hj⟩]
    split_ifs with hc
    · subst hc; rw [Finset.filter_true_of_mem hval, Nat.card_Ico]; omega
    · exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j hj hEq ↦
        hc (hEq.symm.trans (hval j hj)))
  · rw [ite_eq_right hi.ne',
      rowLen_ofPartition_hookPartition_of_pos hk hi,
      rowLen_ofPartition_hookPartition_of_pos hr hi]
    by_cases hik : i ≤ k <;> by_cases hir : i ≤ k + l + d
    · rw [ite_eq_left hik, ite_eq_left hir, ite_eq_right (by omega), Finset.Ico_self,
        Finset.filter_empty, Finset.card_empty]
    · rw [ite_eq_left hik, ite_eq_right hir, ite_eq_right (by omega),
        Finset.Ico_eq_empty_of_le (by omega), Finset.filter_empty, Finset.card_empty]
    · have h1 : k + 1 ≤ i ∧ i ≤ k + l + d := ⟨by omega, hir⟩
      rw [ite_eq_right hik, ite_eq_left hir, ite_eq_left h1,
        Nat.Ico_zero_eq_range, Finset.range_one]
      have hval : hookLRSkewTableau n m k l d hk hl hd i 0 = i - (k + d) := by
        rw [hookLRSkewTableau_apply, ite_eq_right (fun h ↦ hi.ne' h.1),
          ite_eq_left ⟨h1.1, h1.2, rfl⟩]
      by_cases hc : i = k + d + c
      · rw [Finset.filter_singleton, ite_eq_left (hval.trans (by omega)), Finset.card_singleton,
          ite_eq_left hc]
      · rw [Finset.filter_singleton, ite_eq_right (hval ▸ (by omega)), Finset.card_empty,
          ite_eq_right hc]
    · rw [ite_eq_right hik, ite_eq_right hir, ite_eq_right (by omega), Finset.Ico_self,
        Finset.filter_empty, Finset.card_empty]

private theorem sum_Ico_hookLR_eq (k l d N a b : ℕ) :
    ∑ r' ∈ Finset.Ico 0 N,
      (if r' = 0 then a
       else if k + 1 ≤ r' ∧ r' ≤ k + l + d then (if r' = b then 1 else 0)
       else 0) =
    (if 0 < N then a else 0) +
      ∑ r' ∈ Finset.Ico (k + 1) (min N (k + l + d + 1)), (if r' = b then 1 else 0) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [ite_eq_left hN, Finset.sum_eq_sum_Ico_succ_bot hN, ite_eq_left rfl]
    congr 1
    by_cases hle : k + 1 ≤ min N (k + l + d + 1)
    · have hsub : Finset.Ico (k + 1) (min N (k + l + d + 1)) ⊆ Finset.Ico 1 N :=
        Finset.Ico_subset_Ico (by omega) (min_le_left _ _)
      rw [← Finset.sum_subset hsub fun r' hr' hnot ↦ by
        rw [Finset.mem_Ico] at hr' hnot; rw [ite_eq_right (by omega), ite_eq_right (by omega)]]
      refine Finset.sum_congr rfl fun r' hr' ↦ ?_
      rw [Finset.mem_Ico] at hr'; rw [ite_eq_right (by omega), ite_eq_left ⟨hr'.1, by omega⟩]
    · rw [Finset.Ico_eq_empty_of_le (not_le.mp hle).le, Finset.sum_empty]
      refine Finset.sum_eq_zero fun r' hr' ↦ ?_
      rw [Finset.mem_Ico] at hr'; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem hookLR_lattice_ineq (k l d m c x : ℕ) (hl : l < m) (hd : d = 0 ∨ d = 1) :
    (if 0 < x + 1 then (if c + 1 = 0 then m - l - d else 0) else 0) +
      (if k + 1 ≤ k + d + c + 1 ∧ k + d + c + 1 < min (x + 1) (k + l + d + 1) then 1 else 0) ≤
    (if 0 < x then (if c = 0 then m - l - d else 0) else 0) +
      (if k + 1 ≤ k + d + c ∧ k + d + c < min x (k + l + d + 1) then 1 else 0) := by
  rw [ite_eq_right (Nat.succ_ne_zero c)]
  rcases hd with rfl | rfl <;> rcases Nat.eq_zero_or_pos c with rfl | hc <;>
    by_cases hx : x = 0 <;> simp only [lt_min_iff] <;> split_ifs <;>
    (try simp only [not_and, not_lt] at *) <;> (try exact le_rfl) <;> omega

private def hookLRTableau (n m k l d : ℕ) (hk : k < n) (hl : l < m) (hd : d = 0 ∨ d = 1) :
    TauCeti.LRTableau (ofPartition (hookPartition n k))
      (ofPartition (hookPartition (n + m) (k + l + d)))
      (ofPartition (hookPartition m l)) := by
  have hr : k + l + d < n + m := by omega
  refine ⟨hookLRSkewTableau n m k l d hk hl hd, funext fun c ↦ ?_, ?_⟩
  · rw [← (hookLRSkewTableau n m k l d hk hl hd).sum_range_rowCount_eq_content c
      (by rw [colLen_zero_ofPartition_hookPartition hr]),
      Finset.range_eq_Ico]
    simp_rw [rowCount_hookLRSkewTableau n m k l d hk hl hd]
    rw [sum_Ico_hookLR_eq, ite_eq_left (Nat.succ_pos _),
      min_self (k + l + d + 1), sum_Ico_ite_eq_nat]
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · rw [ite_eq_left rfl, rowLen_ofPartition_hookPartition_zero hl]
      rcases hd with rfl | rfl
      · rw [ite_eq_right (by omega), Nat.sub_zero, add_zero]
      · rw [ite_eq_left ⟨le_rfl, by omega⟩]; omega
    · rw [ite_eq_right hc.ne', zero_add, rowLen_ofPartition_hookPartition_of_pos hl hc]
      rcases hd with rfl | rfl <;> split_ifs <;>
        (try simp only [not_and, not_lt] at *) <;> omega
  · rw [TauCeti.SkewSemistandardYoungTableau.isLatticeWord_readingWord_iff]
    intro c x
    simp_rw [rowCount_hookLRSkewTableau n m k l d hk hl hd, Finset.range_eq_Ico]
    rw [sum_Ico_hookLR_eq, sum_Ico_hookLR_eq, sum_Ico_ite_eq_nat, sum_Ico_ite_eq_nat]
    exact hookLR_lattice_ineq k l d m c x hl hd

private theorem hookPartition_eq_or_succ_iff {N r s : ℕ} (hr : r < N) (hs : s + 1 < N) :
    (hookPartition N r = hookPartition N s ∨ hookPartition N r = hookPartition N (s + 1)) ↔
      (r = s ∨ r = s + 1) :=
  or_congr ⟨hookPartition_injective hr (by omega), fun h ↦ h ▸ rfl⟩
    ⟨hookPartition_injective hr hs, fun h ↦ h ▸ rfl⟩

/-- **Two-hook Littlewood–Richardson rule**: for $k < n$, $l < m$, and any hook partition
$\nu \vdash (n + m)$, the Littlewood–Richardson coefficient
$c^\nu_{(n - k, 1^k), (m - l, 1^l)}$ equals $1$ if $\nu$ is $(n + m - k - l, 1^{k+l})$ or
$(n + m - k - l - 1, 1^{k+l+1})$, and $0$ otherwise. -/
theorem littlewoodRichardsonCoeff_hookPartition_of_isHook {n m k l : ℕ}
    (hk : k < n) (hl : l < m) {nu : (n + m).Partition} (hnu : nu.IsHook) :
    TauCeti.littlewoodRichardsonCoeff (hookPartition n k) (hookPartition m l) nu =
      if nu = hookPartition (n + m) (k + l) ∨ nu = hookPartition (n + m) (k + l + 1)
      then 1 else 0 := by
  classical
  obtain ⟨r, hr, rfl⟩ := hnu
  rw [TauCeti.littlewoodRichardsonCoeff_def,
    ite_congr (propext (hookPartition_eq_or_succ_iff hr (by omega))) (fun _ ↦ rfl) (fun _ ↦ rfl)]
  split_ifs with hcase
  · obtain ⟨d, hd, rfl⟩ : ∃ d : ℕ, (d = 0 ∨ d = 1) ∧ r = k + l + d := by
      rcases hcase with rfl | rfl
      · exact ⟨0, Or.inl rfl, rfl⟩
      · exact ⟨1, Or.inr rfl, rfl⟩
    refine (Nat.card_eq_one_iff_exists).mpr ⟨hookLRTableau n m k l d hk hl hd, fun T ↦
      Subtype.ext (TauCeti.SkewSemistandardYoungTableau.eq_of_rowCount_eq fun i c ↦ ?_)⟩
    change T.val.rowCount i c = (hookLRSkewTableau n m k l d hk hl hd).rowCount i c
    rw [rowCount_hookLRSkewTableau n m k l d hk hl hd i c]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [ite_eq_left rfl, rowCount_zero_of_lrTableau_hook hk hr T c]
      split_ifs <;> first | rfl | omega
    · rw [ite_eq_right hi.ne', rowCount_pos_of_lrTableau_hook hk hr T hi c]
      split_ifs with hir hEq1 hEq2
      · rfl
      · have h := unique_entry_of_lrTableau_hook hk hl hd T hir.1 hir.2; omega
      · have h := unique_entry_of_lrTableau_hook hk hl hd T hir.1 hir.2; omega
      · rfl
      · rfl
  · exact @Nat.card_of_isEmpty _ ⟨fun T ↦ hcase (range_eq_of_lrTableau_hook hk hl hr T)⟩

private theorem hookFactorial_add_succ {N s : ℕ} (hs : s + 1 < N) :
    hookFactorial N s + hookFactorial N (s + 1) = N * hookFactorial (N - 1) s := by
  rw [hookFactorial_def, hookFactorial_def, hookFactorial_def]
  obtain ⟨a, ha⟩ : ∃ a, N - s - 2 = a := ⟨_, rfl⟩
  have h1 : N - s - 1 = a + 1 := by omega
  have h2 : N - (s + 1) - 1 = a := by omega
  have h3 : N - 1 - s - 1 = a := by omega
  have hN : N = (a + 1) + (s + 1) := by omega
  rw [h1, h2, h3, hN, Nat.factorial_succ a, Nat.factorial_succ s]
  ring

/-- **Hook-restricted inverse-dimension sum for two-hook Littlewood–Richardson
coefficients**: for $k < n$ and $l < m$,
$$\sum_{\nu \in (n + m).\mathrm{hookPartitions}} \frac{c^\nu_{\lambda\mu}}{\dim_{\mathbb{Q}} S^\nu}
= \frac{n + m}{(n + m - 1)!} \, t_{\lambda \circ \mu}$$
where $\lambda = (n - k, 1^k)$, $\mu = (m - l, 1^l)$, and
$\lambda \circ \mu = (n + m - 1 - k - l, 1^{k+l})$. -/
theorem sum_hookPartitions_littlewoodRichardsonCoeff_div_finrank {n m k l : ℕ}
    (hk : k < n) (hl : l < m) :
    ∑ nu ∈ hookPartitions (n + m),
        (TauCeti.littlewoodRichardsonCoeff (hookPartition n k) (hookPartition m l) nu : ℚ) /
          (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) nu) : ℚ) =
      ((n + m : ℕ) : ℚ) / (((n + m - 1)! : ℕ) : ℚ) *
        (hookFactorial (n + m - 1) (k + l) : ℚ) := by
  rw [sum_hookPartitions]
  have hkl0 : k + l < n + m := by omega
  have hkl1 : k + l + 1 < n + m := by omega
  have hterm : ∀ r ∈ Finset.range (n + m),
      (TauCeti.littlewoodRichardsonCoeff (hookPartition n k)
        (hookPartition m l) (hookPartition (n + m) r) : ℚ) /
        (Module.finrank ℚ
          (TauCeti.spechtModule (R := ℚ) (hookPartition (n + m) r)) : ℚ) =
      (if r = k + l then
        (1 : ℚ) / (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ)
          (hookPartition (n + m) (k + l))) : ℚ) else 0) +
      (if r = k + l + 1 then
        (1 : ℚ) / (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ)
          (hookPartition (n + m) (k + l + 1))) : ℚ) else 0) := fun r hr ↦ by
    have hr' := Finset.mem_range.mp hr
    rw [littlewoodRichardsonCoeff_hookPartition_of_isHook hk hl (isHook_hookPartition hr'),
      ite_congr (propext (hookPartition_eq_or_succ_iff hr' hkl1)) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    by_cases h0 : r = k + l
    · subst h0; simp
    · by_cases h1 : r = k + l + 1
      · subst h1; simp
      · simp [h0, h1]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
    Finset.sum_ite_eq' (Finset.range (n + m)) (k + l),
    Finset.sum_ite_eq' (Finset.range (n + m)) (k + l + 1),
    ite_eq_left (Finset.mem_range.mpr hkl0), ite_eq_left (Finset.mem_range.mpr hkl1)]
  have hinv : ∀ s (hs : s < n + m),
      (1 : ℚ) / (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ)
        (hookPartition (n + m) s)) : ℚ) =
      (hookFactorial (n + m) s : ℚ) / (((n + m - 1)! : ℕ) : ℚ) := fun s hs ↦ by
    have hdim : (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ)
        (hookPartition (n + m) s)) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (TauCeti.finrank_spechtModule_pos _).ne'
    rw [div_eq_div_iff hdim (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_mul, mul_comm]
    exact_mod_cast (finrank_spechtModule_hookPartition_mul_hookFactorial hs).symm
  have hadd : (hookFactorial (n + m) (k + l) : ℚ) +
      (hookFactorial (n + m) (k + l + 1) : ℚ) =
      ((n + m : ℕ) : ℚ) * (hookFactorial (n + m - 1) (k + l) : ℚ) := by
    exact_mod_cast hookFactorial_add_succ hkl1
  rw [hinv (k + l) hkl0, hinv (k + l + 1) hkl1, ← add_div, hadd]
  ring

private theorem le_ofPartition_hookPartition_iff {m s : ℕ} (hm : 1 ≤ m) (hs : s < m + 1)
    (τ : m.Partition) :
    ofPartition τ ≤ ofPartition (hookPartition (m + 1) s) ↔
      (s < m ∧ τ = hookPartition m s) ∨
      (0 < s ∧ τ = hookPartition m (s - 1)) := by
  constructor
  · intro hle
    have hhook : τ.IsHook := (isHook_iff_rowLen_one_le_one hm τ).mpr <|
      (rowLen_le_of_le hle 1).trans
        (IsHook.rowLen_of_pos_le_one (isHook_hookPartition hs) le_rfl)
    obtain ⟨l, hl, rfl⟩ := hhook
    have h0 := rowLen_le_of_le hle 0
    rw [rowLen_ofPartition_hookPartition_zero hl, rowLen_ofPartition_hookPartition_zero hs] at h0
    have hc := colLen_le_of_le hle 0
    rw [colLen_zero_ofPartition_hookPartition hl, colLen_zero_ofPartition_hookPartition hs] at hc
    rcases (by omega : (s < m ∧ l = s) ∨ (0 < s ∧ l = s - 1)) with ⟨hsm, rfl⟩ | ⟨hs0, rfl⟩
    · exact Or.inl ⟨hsm, rfl⟩
    · exact Or.inr ⟨hs0, rfl⟩
  · have hle_hook : ∀ {s' : ℕ} (hs' : s' < m), m - s' ≤ m + 1 - s → s' ≤ s →
        ofPartition (hookPartition m s') ≤ ofPartition (hookPartition (m + 1) s) :=
      fun hs' h0 hc ↦ by
        rw [le_iff_forall_rowLen_le]; intro i
        rcases Nat.eq_zero_or_pos i with rfl | hi
        · rw [rowLen_ofPartition_hookPartition_zero hs',
            rowLen_ofPartition_hookPartition_zero hs]; exact h0
        · rw [rowLen_ofPartition_hookPartition_of_pos hs' hi,
            rowLen_ofPartition_hookPartition_of_pos hs hi]; split_ifs <;> omega
    rintro (⟨hsm, rfl⟩ | ⟨hs0, rfl⟩)
    · exact hle_hook hsm (by omega) le_rfl
    · exact hle_hook (by omega) (by omega) (Nat.sub_le s 1)

private theorem spechtCharValue_hookPartition_adjoinOne {m s : ℕ} (hm : 1 ≤ m) (hs : s < m + 1)
    (β : m.Partition) :
    TauCeti.spechtCharValue (hookPartition (m + 1) s) β.adjoinOne =
      (if s < m then TauCeti.spechtCharValue (hookPartition m s) β else 0) +
      (if 0 < s then TauCeti.spechtCharValue (hookPartition m (s - 1)) β else 0) := by
  classical
  rw [TauCeti.spechtCharValue_eq_sum_rimHook (hookPartition (m + 1) s)
    β.adjoinOne β (adjoinOne_parts β), Finset.sum_filter]
  have hcard : ∀ τ : m.Partition,
      (ofPartition (hookPartition (m + 1) s)).card = (ofPartition τ).card + 1 :=
    fun τ ↦ by rw [card_ofPartition, card_ofPartition]
  have hterm : ∀ τ : m.Partition,
      (if (ofPartition (hookPartition (m + 1) s)).IsRimHook (ofPartition τ)
       then (-1 : ℤ) ^
         (ofPartition (hookPartition (m + 1) s)).rimHookHeight
           (ofPartition τ) * TauCeti.spechtCharValue τ β
       else 0) =
      (if s < m ∧ τ = hookPartition m s then TauCeti.spechtCharValue τ β else 0) +
      (if 0 < s ∧ τ = hookPartition m (s - 1) then
        TauCeti.spechtCharValue τ β else 0) := fun τ ↦ by
    rw [isRimHook_iff_le_of_card_eq_succ (hcard τ)]
    by_cases hle : ofPartition τ ≤ ofPartition (hookPartition (m + 1) s)
    · rw [ite_eq_left hle, rimHookHeight_eq_zero_of_card_eq_succ (hcard τ) hle, pow_zero, one_mul]
      rcases (le_ofPartition_hookPartition_iff hm hs τ).mp hle with h1 | h2
      · have h2 : ¬ (0 < s ∧ τ = hookPartition m (s - 1)) := by
          rintro ⟨_, hEq⟩
          have := hookPartition_injective h1.1 (by omega : s - 1 < m) (h1.2.symm.trans hEq)
          omega
        rw [ite_eq_left h1, ite_eq_right h2, add_zero]
      · have h1 : ¬ (s < m ∧ τ = hookPartition m s) := by
          rintro ⟨hsm, hEq⟩
          have := hookPartition_injective hsm (by omega : s - 1 < m) (hEq.symm.trans h2.2)
          omega
        rw [ite_eq_right h1, ite_eq_left h2, zero_add]
    · have hnot := mt (le_ofPartition_hookPartition_iff hm hs τ).mpr hle
      rw [ite_eq_right hle, ite_eq_right (fun h ↦ hnot (Or.inl h)),
        ite_eq_right (fun h ↦ hnot (Or.inr h)), add_zero]
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  · by_cases hsm : s < m <;> simp [hsm]
  · by_cases hs0 : 0 < s <;> simp [hs0]

/-- **Companion hook-branching identity**: for $k < n$, $m \ge 1$, $r < n + m$, and any
partition $\beta \vdash m$,
$$\sum_{\rho \in m.\mathrm{hookPartitions}} \chi^\rho(\beta) \, c^\nu_{\lambda\rho}
= \begin{cases}
  \chi^{(m + 1 - (r - k), 1^{r - k})}(\beta^+) & \text{if } k \le r \le m + k, \\
  0 & \text{otherwise,}
\end{cases}$$
where $\lambda = (n - k, 1^k)$ and $\nu = (n + m - r, 1^r)$. -/
theorem sum_hookPartitions_spechtCharValue_mul_littlewoodRichardsonCoeff {n m k r : ℕ}
    (hk : k < n) (hm : 1 ≤ m) (hr : r < n + m) (β : m.Partition) :
    ∑ rho ∈ hookPartitions m,
        TauCeti.spechtCharValue rho β *
          (TauCeti.littlewoodRichardsonCoeff (hookPartition n k) rho
            (hookPartition (n + m) r) : ℤ) =
      if k ≤ r ∧ r ≤ m + k then
        TauCeti.spechtCharValue (hookPartition (m + 1) (r - k)) β.adjoinOne
      else 0 := by
  rw [sum_hookPartitions]
  by_cases hkr : k ≤ r ∧ r ≤ m + k
  · rw [ite_eq_left hkr, spechtCharValue_hookPartition_adjoinOne hm (by omega : r - k < m + 1) β]
    have hterm : ∀ l ∈ Finset.range m,
        TauCeti.spechtCharValue (hookPartition m l) β *
          (TauCeti.littlewoodRichardsonCoeff (hookPartition n k)
            (hookPartition m l) (hookPartition (n + m) r) : ℤ) =
        (if l = r - k then TauCeti.spechtCharValue (hookPartition m l) β else 0) +
        (if 0 < r - k ∧ l = r - k - 1 then
          TauCeti.spechtCharValue (hookPartition m l) β else 0) := fun l hl ↦ by
      have hl' := Finset.mem_range.mp hl
      rw [littlewoodRichardsonCoeff_hookPartition_of_isHook hk hl' (isHook_hookPartition hr),
        ite_congr (propext (hookPartition_eq_or_succ_iff hr (by omega)))
          (fun _ ↦ rfl) (fun _ ↦ rfl)]
      by_cases hcase : r = k + l ∨ r = k + l + 1
      · rw [ite_eq_left hcase, Nat.cast_one, mul_one]
        rcases hcase with rfl | rfl
        · rw [ite_eq_left (by omega), ite_eq_right (by omega), add_zero]
        · rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩, zero_add]
      · rw [ite_eq_right hcase, Nat.cast_zero, mul_zero,
          ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hsub : 0 < r - k → r - k - 1 < m := fun _ ↦ by omega
    by_cases hsm : r - k < m <;> by_cases hs0 : 0 < r - k <;> simp [hsm, hs0, hsub]
  · rw [ite_eq_right hkr]
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hl' := Finset.mem_range.mp hl
    rw [littlewoodRichardsonCoeff_hookPartition_of_isHook hk hl' (isHook_hookPartition hr),
      ite_congr (propext (hookPartition_eq_or_succ_iff hr (by omega))) (fun _ ↦ rfl) (fun _ ↦ rfl),
      ite_eq_right (by omega), Nat.cast_zero, mul_zero]

/-! ### Stanley's Hook Character Generating Function (Stanley 1981) -/

private theorem hsymmInt_isSymmetric {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (m : ℤ) : (TauCeti.hsymmInt σ R m).IsSymmetric := by
  rcases le_or_gt 0 m with hm | hm
  · rw [TauCeti.hsymmInt_of_nonneg hm]; exact MvPolynomial.hsymm_isSymmetric σ R m.toNat
  · rw [TauCeti.hsymmInt_of_neg hm]; exact MvPolynomial.IsSymmetric.zero

private noncomputable def hookGenFunHom (N : ℕ) :
    MvPolynomial.symmetricSubalgebra (Fin N) ℤ →ₐ[ℤ] Polynomial ℤ :=
  (MvPolynomial.aeval fun i : Fin N ↦
    (-1 : Polynomial ℤ) ^ (i : ℕ) * Polynomial.X ^ (i : ℕ) * (1 - Polynomial.X)).comp
    (MvPolynomial.esymmAlgEquiv (Fin N) ℤ (Fintype.card_fin N)).symm.toAlgHom

private noncomputable def esymmSymm (N j : ℕ) : MvPolynomial.symmetricSubalgebra (Fin N) ℤ :=
  ⟨MvPolynomial.esymm (Fin N) ℤ j, MvPolynomial.esymm_isSymmetric (Fin N) ℤ j⟩

private noncomputable def hsymmSymm (N j : ℕ) : MvPolynomial.symmetricSubalgebra (Fin N) ℤ :=
  ⟨MvPolynomial.hsymm (Fin N) ℤ j, MvPolynomial.hsymm_isSymmetric (Fin N) ℤ j⟩

private noncomputable def psumSymm (N j : ℕ) : MvPolynomial.symmetricSubalgebra (Fin N) ℤ :=
  ⟨MvPolynomial.psum (Fin N) ℤ j, MvPolynomial.psum_isSymmetric (Fin N) ℤ j⟩

private noncomputable def hsymmIntSymm (N : ℕ) (j : ℤ) :
    MvPolynomial.symmetricSubalgebra (Fin N) ℤ :=
  ⟨TauCeti.hsymmInt (Fin N) ℤ j, hsymmInt_isSymmetric j⟩

private theorem hookGenFunHom_esymmSymm_zero (N : ℕ) :
    hookGenFunHom N (esymmSymm N 0) = 1 := by
  have h1 : esymmSymm N 0 = 1 := Subtype.ext (MvPolynomial.esymm_zero (Fin N) ℤ)
  rw [h1, map_one]

private theorem hookGenFunHom_esymmSymm_succ {N j : ℕ} (hj : j < N) :
    hookGenFunHom N (esymmSymm N (j + 1)) =
      (-1 : Polynomial ℤ) ^ j * Polynomial.X ^ j * (1 - Polynomial.X) := by
  rw [hookGenFunHom, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
  have hsym : esymmSymm N (j + 1) =
      ⟨MvPolynomial.esymm (Fin N) ℤ ((⟨j, hj⟩ : Fin N).val + 1),
        MvPolynomial.esymm_isSymmetric (Fin N) ℤ _⟩ := rfl
  rw [hsym, MvPolynomial.esymmAlgEquiv_symm_apply, MvPolynomial.aeval_X]

private theorem neg_one_pow_mul_hookGenFunHom_esymmSymm {N j : ℕ} (hj : j ≤ N) :
    (-1 : Polynomial ℤ) ^ j * hookGenFunHom N (esymmSymm N j) =
      if j = 0 then 1 else Polynomial.X ^ j - Polynomial.X ^ (j - 1) := by
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · simp [hookGenFunHom_esymmSymm_zero]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr hjpos
    rw [ite_eq_right (Nat.succ_ne_zero k), hookGenFunHom_esymmSymm_succ (by omega),
      Nat.add_sub_cancel]
    have hpow : (-1 : Polynomial ℤ) ^ (k + 1) * (-1 : Polynomial ℤ) ^ k = -1 := by
      rw [← pow_add, show k + 1 + k = 2 * k + 1 by ring, pow_add, pow_mul, neg_one_sq, one_pow,
        one_mul, pow_one]
    calc (-1 : Polynomial ℤ) ^ (k + 1) *
          ((-1 : Polynomial ℤ) ^ k * Polynomial.X ^ k * (1 - Polynomial.X))
        = ((-1 : Polynomial ℤ) ^ (k + 1) * (-1 : Polynomial ℤ) ^ k) *
            (Polynomial.X ^ k * (1 - Polynomial.X)) := by ring
      _ = -1 * (Polynomial.X ^ k * (1 - Polynomial.X)) := by rw [hpow]
      _ = Polynomial.X ^ (k + 1) - Polynomial.X ^ k := by ring

private theorem hookGenFunHom_psumSymm {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    hookGenFunHom N (psumSymm N k) = 1 - Polynomial.X ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hk1
    have hnew := MvPolynomial.mul_esymm_eq_sum (Fin N) ℤ (m + 1)
    have hsub : ((m + 1 : ℕ) : ℤ) • esymmSymm N (m + 1) = (-1 : ℤ) ^ (m + 2) •
        ∑ a ∈ Finset.antidiagonal (m + 1) with a.1 < m + 1,
          (-1 : ℤ) ^ a.1 • (esymmSymm N a.1 * psumSymm N a.2) :=
      Subtype.ext (by simpa [esymmSymm, psumSymm, zsmul_eq_mul, mul_assoc] using hnew)
    have happ := congrArg (hookGenFunHom N) hsub
    have hbij : ∑ a ∈ Finset.antidiagonal (m + 1) with a.1 < m + 1,
          (-1 : ℤ) ^ a.1 • (esymmSymm N a.1 * psumSymm N a.2) =
        ∑ i ∈ Finset.range (m + 1),
          (-1 : ℤ) ^ i • (esymmSymm N i * psumSymm N (m + 1 - i)) := by
      symm
      refine Finset.sum_bij (fun i _ ↦ (i, m + 1 - i))
        (fun i hi ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_antidiagonal.mpr (Nat.add_sub_cancel' (Finset.mem_range.mp hi).le),
           Finset.mem_range.mp hi⟩)
        (fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).1)
        (fun a ha ↦ ⟨a.1, Finset.mem_range.mpr (Finset.mem_filter.mp ha).2,
          Prod.ext rfl (by have := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp ha).1; omega)⟩)
        (fun _ _ ↦ rfl)
    rw [hbij, Finset.sum_range_succ'] at happ
    simp only [map_add, map_mul, map_pow, map_neg, map_one, map_sum, map_natCast, zsmul_eq_mul,
      Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, ← mul_assoc] at happ
    have h0 : (-1 : Polynomial ℤ) ^ 0 * hookGenFunHom N (esymmSymm N 0) *
        hookGenFunHom N (psumSymm N (m + 1 - 0)) = hookGenFunHom N (psumSymm N (m + 1)) := by
      rw [pow_zero, hookGenFunHom_esymmSymm_zero, one_mul, one_mul, Nat.sub_zero]
    have hrest : ∑ i ∈ Finset.range m,
        (-1 : Polynomial ℤ) ^ (i + 1) * hookGenFunHom N (esymmSymm N (i + 1)) *
          hookGenFunHom N (psumSymm N (m + 1 - (i + 1))) =
        (Polynomial.X ^ m - 1) -
          (m : Polynomial ℤ) * (Polynomial.X ^ (m + 1) - Polynomial.X ^ m) := by
      have hterm : ∀ i ∈ Finset.range m,
          (-1 : Polynomial ℤ) ^ (i + 1) * hookGenFunHom N (esymmSymm N (i + 1)) *
            hookGenFunHom N (psumSymm N (m + 1 - (i + 1))) =
          (Polynomial.X ^ (i + 1) - Polynomial.X ^ i) -
            (Polynomial.X ^ (m + 1) - Polynomial.X ^ m) := fun i hi ↦ by
        rw [Finset.mem_range] at hi
        rw [neg_one_pow_mul_hookGenFunHom_esymmSymm (by omega), ite_eq_right (Nat.succ_ne_zero i),
          Nat.add_sub_cancel, show m + 1 - (i + 1) = m - i by omega,
          ih (m - i) (by omega) (by omega) (by omega)]
        have h1 : (Polynomial.X ^ (i + 1) : Polynomial ℤ) * Polynomial.X ^ (m - i) =
            Polynomial.X ^ (m + 1) := by rw [← pow_add, show i + 1 + (m - i) = m + 1 by omega]
        have h2 : (Polynomial.X ^ i : Polynomial ℤ) * Polynomial.X ^ (m - i) =
            Polynomial.X ^ m := by rw [← pow_add, Nat.add_sub_cancel' hi.le]
        have hcalc : ((Polynomial.X : Polynomial ℤ) ^ (i + 1) - Polynomial.X ^ i) *
              (1 - Polynomial.X ^ (m - i)) =
            Polynomial.X ^ (i + 1) - Polynomial.X ^ i -
              (Polynomial.X ^ (i + 1) * Polynomial.X ^ (m - i) -
                Polynomial.X ^ i * Polynomial.X ^ (m - i)) := by ring
        rw [hcalc, h1, h2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
        Finset.sum_range_sub (fun i ↦ (Polynomial.X ^ i : Polynomial ℤ)) m, pow_zero,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [h0, hrest] at happ
    have hmul := congrArg (fun p : Polynomial ℤ ↦ (-1 : Polynomial ℤ) ^ (m + 2) * p) happ
    have hlhs : (-1 : Polynomial ℤ) ^ (m + 2) *
        (((m + 1 : ℕ) : Polynomial ℤ) * hookGenFunHom N (esymmSymm N (m + 1))) =
        ((m + 1 : ℕ) : Polynomial ℤ) * (Polynomial.X ^ m - Polynomial.X ^ (m + 1)) := by
      rw [mul_left_comm, _root_.pow_succ' (-1 : Polynomial ℤ) (m + 1), mul_assoc,
        neg_one_pow_mul_hookGenFunHom_esymmSymm hkN, ite_eq_right (Nat.succ_ne_zero m),
        Nat.add_sub_cancel]; ring
    have hsq : (-1 : Polynomial ℤ) ^ (m + 2) * (-1 : Polynomial ℤ) ^ (m + 2) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [hlhs, ← mul_assoc, hsq, one_mul] at hmul
    push_cast at hmul
    linear_combination -hmul

private theorem hookGenFunHom_hsymmSymm {N j : ℕ} (hj : j ≤ N) :
    hookGenFunHom N (hsymmSymm N j) = if j = 0 then 1 else 1 - Polynomial.X := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · have h1 : hsymmSymm N 0 = 1 := Subtype.ext (MvPolynomial.hsymm_zero (Fin N) ℤ)
      rw [ite_eq_left rfl, h1, map_one]
    · rw [ite_eq_right hjpos.ne']
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr hjpos
      have hconv := TauCeti.sum_range_hsymm_mul_neg_one_pow_mul_esymm (σ := Fin N) ℤ (k + 1)
      rw [ite_eq_right (Nat.succ_ne_zero k)] at hconv
      have hsub : ∑ r ∈ Finset.range (k + 2),
          hsymmSymm N r * ((-1 : ℤ) ^ (k + 1 - r) • esymmSymm N (k + 1 - r)) = 0 :=
        Subtype.ext (by simpa [hsymmSymm, esymmSymm, zsmul_eq_mul] using hconv)
      have happ := congrArg (hookGenFunHom N) hsub
      rw [Finset.sum_range_succ, Finset.sum_range_succ'] at happ
      simp only [map_add, map_sum, map_mul, map_pow, map_neg, map_one, zsmul_eq_mul, Int.cast_pow,
        Int.cast_neg, Int.cast_one, map_zero] at happ
      have hlast : hookGenFunHom N (hsymmSymm N (k + 1)) *
          ((-1 : Polynomial ℤ) ^ (k + 1 - (k + 1)) *
            hookGenFunHom N (esymmSymm N (k + 1 - (k + 1)))) =
          hookGenFunHom N (hsymmSymm N (k + 1)) := by
        rw [Nat.sub_self, pow_zero, hookGenFunHom_esymmSymm_zero, mul_one, mul_one]
      have hfirst : hookGenFunHom N (hsymmSymm N 0) *
          ((-1 : Polynomial ℤ) ^ (k + 1 - 0) * hookGenFunHom N (esymmSymm N (k + 1 - 0))) =
          -(1 - Polynomial.X) * Polynomial.X ^ k := by
        have h0 : hsymmSymm N 0 = 1 := Subtype.ext (MvPolynomial.hsymm_zero (Fin N) ℤ)
        rw [h0, map_one, one_mul, Nat.sub_zero, neg_one_pow_mul_hookGenFunHom_esymmSymm hj,
          ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel]; ring
      have hmid : ∑ x ∈ Finset.range k,
          hookGenFunHom N (hsymmSymm N (x + 1)) *
            ((-1 : Polynomial ℤ) ^ (k + 1 - (x + 1)) *
              hookGenFunHom N (esymmSymm N (k + 1 - (x + 1)))) =
          -(1 - Polynomial.X) * (1 - Polynomial.X ^ k) := by
        have hterm : ∀ x ∈ Finset.range k,
            hookGenFunHom N (hsymmSymm N (x + 1)) *
              ((-1 : Polynomial ℤ) ^ (k + 1 - (x + 1)) *
                hookGenFunHom N (esymmSymm N (k + 1 - (x + 1)))) =
            -(1 - Polynomial.X) * ((1 - Polynomial.X) * Polynomial.X ^ (k - 1 - x)) := fun x hx ↦ by
          rw [Finset.mem_range] at hx
          rw [ih (x + 1) (by omega) (by omega), ite_eq_right (by omega),
            neg_one_pow_mul_hookGenFunHom_esymmSymm (by omega), ite_eq_right (by omega),
            show k + 1 - (x + 1) - 1 = k - 1 - x by omega,
            show k + 1 - (x + 1) = (k - 1 - x) + 1 by omega, _root_.pow_succ']; ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_range_reflect (fun s ↦ (Polynomial.X ^ s : Polynomial ℤ)) k,
          mul_neg_geom_sum]
      rw [hlast, hfirst, hmid] at happ
      linear_combination happ

private theorem hookGenFunHom_hsymmIntSymm {N : ℕ} {z : ℤ} (hz : z ≤ N) :
    hookGenFunHom N (hsymmIntSymm N z) =
      if z < 0 then 0 else if z = 0 then 1 else 1 - Polynomial.X := by
  rcases lt_trichotomy z 0 with hzneg | rfl | hzpos
  · have h0 : hsymmIntSymm N z = 0 := Subtype.ext (TauCeti.hsymmInt_of_neg hzneg)
    rw [ite_eq_left hzneg, h0, map_zero]
  · have h1 : hsymmIntSymm N 0 = 1 := Subtype.ext (TauCeti.hsymmInt_zero (σ := Fin N) (R := ℤ))
    rw [ite_eq_right (lt_irrefl 0), ite_eq_left rfl, h1, map_one]
  · have hle : 0 ≤ z := hzpos.le
    have hnat : hsymmIntSymm N z = hsymmSymm N z.toNat :=
      Subtype.ext (TauCeti.hsymmInt_of_nonneg hle)
    rw [ite_eq_right (not_lt.mpr hle), ite_eq_right hzpos.ne', hnat,
      hookGenFunHom_hsymmSymm (by omega : z.toNat ≤ N), ite_eq_right (by omega)]

private noncomputable def hookJTEntry (s i j : ℕ) : Polynomial ℤ :=
  if i = 0 then 1 - Polynomial.X
  else if i ≤ s then
    if j + 1 < i then 0 else if j + 1 = i then 1 else 1 - Polynomial.X
  else
    if j < i then 0 else if j = i then 1 else 1 - Polynomial.X

private noncomputable def hookJTMatrix (n s : ℕ) : Matrix (Fin n) (Fin n) (Polynomial ℤ) :=
  Matrix.of fun i j ↦ hookJTEntry s i j

private theorem hookJTEntry_succ_succ (k a b : ℕ) :
    hookJTEntry (k + 1) (a + 1) (b + 1) = hookJTEntry k a b := by
  simp only [hookJTEntry]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [ite_eq_right (by omega), ite_eq_left (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  · rw [ite_eq_right (by omega), ite_eq_right ha.ne']
    by_cases hak : a ≤ k
    · rw [ite_eq_left (by omega), ite_eq_left hak]
      rcases lt_trichotomy (b + 1) a with hlt | heq | hgt
      · rw [ite_eq_left (by omega), ite_eq_left hlt]
      · rw [ite_eq_right (by omega), ite_eq_left (by omega),
          ite_eq_right (by omega), ite_eq_left heq]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_right hak]
      rcases lt_trichotomy b a with hlt | heq | hgt
      · rw [ite_eq_left (by omega), ite_eq_left hlt]
      · rw [ite_eq_right (by omega), ite_eq_left (by omega),
          ite_eq_right (by omega), ite_eq_left heq]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem submatrix_hookJTMatrix_last {n s : ℕ} :
    (hookJTMatrix (n + 1) s).submatrix (Fin.last n).succAbove (Fin.last n).succAbove =
      hookJTMatrix n s := by
  refine Matrix.ext fun a b ↦ ?_
  simp only [Matrix.submatrix_apply, hookJTMatrix, Matrix.of_apply, Fin.succAbove_last,
    Fin.val_castSucc]

private theorem submatrix_hookJTMatrix_succ_succ (k : ℕ) :
    (hookJTMatrix (k + 2) (k + 1)).submatrix Fin.succ Fin.succ =
      hookJTMatrix (k + 1) k := by
  refine Matrix.ext fun a b ↦ ?_
  simp only [Matrix.submatrix_apply, hookJTMatrix, Matrix.of_apply, Fin.val_succ]
  exact hookJTEntry_succ_succ k a b

private theorem submatrix_hookJTMatrix_succAbove_one_succ (k : ℕ) :
    (hookJTMatrix (k + 2) (k + 1)).submatrix (Fin.succ 0).succAbove Fin.succ =
      hookJTMatrix (k + 1) k := by
  refine Matrix.ext fun a b ↦ ?_
  refine Fin.cases ?_ (fun a' ↦ ?_) a
  · have h0 : (Fin.succ (0 : Fin (k + 1))).succAbove 0 = 0 := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (by simp)]; rfl
    simp only [Matrix.submatrix_apply, h0, hookJTMatrix, Matrix.of_apply, Fin.val_zero,
      hookJTEntry, ite_true]
  · have hs : (Fin.succ (0 : Fin (k + 1))).succAbove a'.succ = a'.succ.succ := by
      rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def])]
    simp only [Matrix.submatrix_apply, hs, hookJTMatrix, Matrix.of_apply, Fin.val_succ]
    exact hookJTEntry_succ_succ k (a' + 1) b

private theorem det_hookJTMatrix (n s : ℕ) (hs : s < n) :
    (hookJTMatrix n s).det = (-Polynomial.X) ^ s * (1 - Polynomial.X) := by
  induction n generalizing s with
  | zero => exact absurd hs (Nat.not_lt_zero s)
  | succ n ih =>
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hs) with hsn | rfl
    · rw [Matrix.det_succ_row _ (Fin.last n)]
      have hlast : ∀ j : Fin (n + 1),
          (-1 : Polynomial ℤ) ^ ((Fin.last n : ℕ) + (j : ℕ)) *
            hookJTMatrix (n + 1) s (Fin.last n) j *
            ((hookJTMatrix (n + 1) s).submatrix (Fin.last n).succAbove j.succAbove).det =
          if j = Fin.last n then (-Polynomial.X) ^ s * (1 - Polynomial.X) else 0 := fun j ↦ by
        by_cases hj : j = Fin.last n
        · subst hj
          rw [ite_eq_left rfl, submatrix_hookJTMatrix_last, ih s hsn]
          simp only [hookJTMatrix, Matrix.of_apply, Fin.val_last, hookJTEntry,
            ite_eq_right (by omega : ¬ (n = 0)), ite_eq_right (by omega : ¬ (n ≤ s)),
            ite_eq_right (lt_irrefl n), ite_true]
          have hpow : (-1 : Polynomial ℤ) ^ (n + n) = 1 := by
            rw [← two_mul, pow_mul, neg_one_sq, one_pow]
          rw [hpow, one_mul, one_mul]
        · rw [ite_eq_right hj]
          have hjlt : (j : ℕ) < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt)
            (fun h ↦ hj (Fin.ext h))
          simp only [hookJTMatrix, Matrix.of_apply, Fin.val_last, hookJTEntry,
            ite_eq_right (by omega : ¬ (n = 0)), ite_eq_right (by omega : ¬ (n ≤ s)),
            ite_eq_left hjlt, mul_zero, zero_mul]
      rw [Finset.sum_congr rfl fun j _ ↦ hlast j, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ _)]
    · cases s with
      | zero => rw [Matrix.det_fin_one]; simp [hookJTMatrix, hookJTEntry]
      | succ k =>
        have hdet := Matrix.det_succ_column_zero (hookJTMatrix (k + 2) (k + 1))
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succAbove_zero] at hdet
        have h0 : (-1 : Polynomial ℤ) ^ ((0 : Fin (k + 2)) : ℕ) *
            hookJTMatrix (k + 2) (k + 1) 0 0 *
            ((hookJTMatrix (k + 2) (k + 1)).submatrix Fin.succ Fin.succ).det =
            (1 - Polynomial.X) * ((-Polynomial.X) ^ k * (1 - Polynomial.X)) := by
          rw [submatrix_hookJTMatrix_succ_succ, ih k (Nat.lt_succ_self k)]
          simp only [hookJTMatrix, Matrix.of_apply, Fin.val_zero, pow_zero, one_mul, hookJTEntry,
            ite_true]
        have h1 : (-1 : Polynomial ℤ) ^ ((Fin.succ (0 : Fin (k + 1))) : ℕ) *
            hookJTMatrix (k + 2) (k + 1) (Fin.succ 0) 0 *
            ((hookJTMatrix (k + 2) (k + 1)).submatrix (Fin.succ 0).succAbove Fin.succ).det =
            -((-Polynomial.X) ^ k * (1 - Polynomial.X)) := by
          rw [submatrix_hookJTMatrix_succAbove_one_succ, ih k (Nat.lt_succ_self k)]
          simp only [hookJTMatrix, Matrix.of_apply, Fin.val_succ, Fin.val_zero, hookJTEntry,
            ite_eq_right (by omega : ¬ ((1 : ℕ) = 0)), ite_eq_left (by omega : 1 ≤ k + 1),
            ite_eq_right (by omega : ¬ ((1 : ℕ) < 1)), ite_true]
          ring
        have hrest : ∑ i : Fin k,
            (-1 : Polynomial ℤ) ^ ((i.succ.succ : Fin (k + 2)) : ℕ) *
              hookJTMatrix (k + 2) (k + 1) i.succ.succ 0 *
              ((hookJTMatrix (k + 2) (k + 1)).submatrix i.succ.succ.succAbove Fin.succ).det =
            0 := Finset.sum_eq_zero fun i _ ↦ by
          have hi := i.isLt
          have ha : ¬ ((i.succ.succ : ℕ) = 0) := by simp only [Fin.val_succ]; omega
          have hb : (i.succ.succ : ℕ) ≤ k + 1 := by simp only [Fin.val_succ]; omega
          have hc : ((0 : Fin (k + 2)) : ℕ) + 1 < (i.succ.succ : ℕ) := by
            simp only [Fin.val_zero, Fin.val_succ]; omega
          simp only [hookJTMatrix, Matrix.of_apply, hookJTEntry]
          rw [ite_eq_right ha, ite_eq_left hb, ite_eq_left hc, mul_zero, zero_mul]
        rw [hdet, h0, h1, hrest, add_zero]; ring

private theorem hookGenFunHom_schurPoly_eq_det {m : ℕ} (lam : (m + 1).Partition) :
    hookGenFunHom (2 * m + 2)
        ⟨TauCeti.schurPoly (Fin (2 * m + 2)) ℤ lam, TauCeti.schurPoly_isSymmetric lam⟩ =
      (Matrix.of fun i j : Fin (m + 1) ↦
        if ((ofPartition lam).rowLen i : ℤ) - i + j < 0 then (0 : Polynomial ℤ)
        else if ((ofPartition lam).rowLen i : ℤ) - i + j = 0 then 1
        else 1 - Polynomial.X).det := by
  have hjt := TauCeti.schurPoly_eq_det_hsymmInt (σ := Fin (2 * m + 2)) (R := ℤ)
    lam lam.card_parts_le
  have hsub : (⟨TauCeti.schurPoly (Fin (2 * m + 2)) ℤ lam, TauCeti.schurPoly_isSymmetric lam⟩ :
      MvPolynomial.symmetricSubalgebra (Fin (2 * m + 2)) ℤ) =
      (Matrix.of fun i j : Fin (m + 1) ↦
        hsymmIntSymm (2 * m + 2) (((ofPartition lam).rowLen i : ℤ) - i + j)).det := by
    apply Subtype.ext
    change TauCeti.schurPoly (Fin (2 * m + 2)) ℤ lam =
      (MvPolynomial.symmetricSubalgebra (Fin (2 * m + 2)) ℤ).val
        (Matrix.of fun i j : Fin (m + 1) ↦
          hsymmIntSymm (2 * m + 2) (((ofPartition lam).rowLen i : ℤ) - i + j)).det
    rw [AlgHom.map_det (MvPolynomial.symmetricSubalgebra (Fin (2 * m + 2)) ℤ).val]
    exact hjt
  have happ := congrArg (hookGenFunHom (2 * m + 2)) hsub
  rw [AlgHom.map_det] at happ
  rw [happ]
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  refine hookGenFunHom_hsymmIntSymm ?_
  have hle_card : (ofPartition lam).rowLen i ≤ m + 1 := by
    rw [(ofPartition lam).rowLen_eq_card]
    exact (Finset.card_le_card fun c hc ↦ (mem_row_iff.mp hc).1).trans_eq (card_ofPartition lam)
  have hi := i.isLt; have hj := j.isLt; omega

private theorem hookGenFunHom_schurPoly_hook {m s : ℕ} (hs : s < m + 1) :
    hookGenFunHom (2 * m + 2)
        ⟨TauCeti.schurPoly (Fin (2 * m + 2)) ℤ (hookPartition (m + 1) s),
          TauCeti.schurPoly_isSymmetric _⟩ =
      (-Polynomial.X) ^ s * (1 - Polynomial.X) := by
  rw [hookGenFunHom_schurPoly_eq_det, ← det_hookJTMatrix (m + 1) s hs]
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.of_apply, hookJTMatrix, hookJTEntry]
  rcases Nat.eq_zero_or_pos (i : ℕ) with hi | hi
  · rw [hi, ite_eq_left rfl, rowLen_ofPartition_hookPartition_zero hs]
    have hpos : 0 < ((m + 1 - s : ℕ) : ℤ) - (0 : ℕ) + (j : ℕ) := by omega
    rw [ite_eq_right (not_lt.mpr hpos.le), ite_eq_right hpos.ne']
  · rw [ite_eq_right hi.ne', rowLen_ofPartition_hookPartition_of_pos hs hi]
    split_ifs; all_goals first | rfl | omega

private theorem hookGenFunHom_schurPoly_of_not_isHook {m : ℕ} {lam : (m + 1).Partition}
    (h : ¬ lam.IsHook) :
    hookGenFunHom (2 * m + 2)
        ⟨TauCeti.schurPoly (Fin (2 * m + 2)) ℤ lam, TauCeti.schurPoly_isSymmetric lam⟩ = 0 := by
  rw [hookGenFunHom_schurPoly_eq_det]
  have hrow1 : 2 ≤ (ofPartition lam).rowLen 1 := by
    by_contra! hle1
    exact h ((isHook_iff_rowLen_one_le_one (Nat.succ_pos m) lam).mpr (by omega))
  have hrow0 : 2 ≤ (ofPartition lam).rowLen 0 :=
    hrow1.trans ((ofPartition lam).rowLen_anti 0 1 (Nat.zero_le 1))
  have hm3 : 3 ≤ m := by
    have hdisj : Disjoint ((ofPartition lam).row 0) ((ofPartition lam).row 1) :=
      Finset.disjoint_left.mpr fun c h0 h1 ↦ by
        have := (mem_row_iff.mp h0).2; have := (mem_row_iff.mp h1).2; omega
    have hle := (Finset.card_union_of_disjoint hdisj).symm.trans_le
      (Finset.card_le_card (Finset.union_subset
        (fun c hc ↦ (mem_row_iff.mp hc).1) (fun c hc ↦ (mem_row_iff.mp hc).1)))
    rw [← (ofPartition lam).rowLen_eq_card, ← (ofPartition lam).rowLen_eq_card] at hle
    have hcard : (ofPartition lam).cells.card = m + 1 := card_ofPartition lam
    omega
  refine Matrix.det_zero_of_row_eq (i := (0 : Fin (m + 1))) (j := ⟨1, by omega⟩)
    (by simp [Fin.ext_iff]) (funext fun j ↦ ?_)
  dsimp only [Matrix.of_apply]
  have h0eq : ((0 : Fin (m + 1)) : ℕ) = 0 := Fin.val_zero _
  have h1eq : ((⟨1, by omega⟩ : Fin (m + 1)) : ℕ) = 1 := rfl
  have hp0 : 0 < ((ofPartition lam).rowLen ((0 : Fin (m + 1)) : ℕ) : ℤ) -
      ((0 : Fin (m + 1)) : ℕ) + (j : ℕ) := by rw [h0eq]; omega
  have hp1 : 0 < ((ofPartition lam).rowLen ((⟨1, by omega⟩ : Fin (m + 1)) : ℕ) : ℤ) -
      ((⟨1, by omega⟩ : Fin (m + 1)) : ℕ) + (j : ℕ) := by rw [h1eq]; omega
  rw [ite_eq_right (not_lt.mpr hp0.le), ite_eq_right hp0.ne',
    ite_eq_right (not_lt.mpr hp1.le), ite_eq_right hp1.ne']

/-- **Stanley's hook character generating function**: for every commutative ring $R$,
$m \in \mathbb{N}$, partition $\beta \vdash m$, and element $x \in R$,
$$\sum_{s=0}^m \chi^{(m + 1 - s, 1^s)}(\beta^+) \, x^s
= \prod_{q \in \beta} \bigl(1 - (-x)^q\bigr)$$
where $\beta^+ \vdash (m + 1)$ is obtained from $\beta$ by adjoining a part of size $1$. -/
theorem sum_hookPartition_spechtCharValue_mul_pow {R : Type*} [CommRing R]
    (m : ℕ) (β : m.Partition) (x : R) :
    ∑ s ∈ Finset.range (m + 1),
        (TauCeti.spechtCharValue (hookPartition (m + 1) s) β.adjoinOne : R) *
          x ^ s =
      (β.parts.map fun q ↦ (1 : R) - (-x) ^ q).prod := by
  classical
  have hfrob := TauCeti.psumPart_eq_sum_spechtCharValue_smul_schurPoly
    (σ := Fin (2 * m + 2)) (R := ℤ) β.adjoinOne
  have hsub : (⟨MvPolynomial.psumPart (Fin (2 * m + 2)) ℤ β.adjoinOne,
      TauCeti.psumPart_isSymmetric ℤ β.adjoinOne⟩ :
      MvPolynomial.symmetricSubalgebra (Fin (2 * m + 2)) ℤ) =
      ∑ lam : (m + 1).Partition, TauCeti.spechtCharValue lam β.adjoinOne •
        ⟨TauCeti.schurPoly (Fin (2 * m + 2)) ℤ lam, TauCeti.schurPoly_isSymmetric lam⟩ := by
    apply Subtype.ext
    change MvPolynomial.psumPart (Fin (2 * m + 2)) ℤ β.adjoinOne =
      (MvPolynomial.symmetricSubalgebra (Fin (2 * m + 2)) ℤ).val
        (∑ lam : (m + 1).Partition, TauCeti.spechtCharValue lam β.adjoinOne •
          ⟨TauCeti.schurPoly (Fin (2 * m + 2)) ℤ lam, TauCeti.schurPoly_isSymmetric lam⟩)
    rw [map_sum (MvPolynomial.symmetricSubalgebra (Fin (2 * m + 2)) ℤ).val]
    simpa [map_zsmul] using hfrob
  have happ := congrArg (hookGenFunHom (2 * m + 2)) hsub
  rw [map_sum] at happ
  have hlhs : hookGenFunHom (2 * m + 2)
      ⟨MvPolynomial.psumPart (Fin (2 * m + 2)) ℤ β.adjoinOne,
        TauCeti.psumPart_isSymmetric ℤ β.adjoinOne⟩ =
      (1 - Polynomial.X) *
        (β.parts.map fun q ↦ (1 : Polynomial ℤ) - Polynomial.X ^ q).prod := by
    have hprod_eq : (⟨MvPolynomial.psumPart (Fin (2 * m + 2)) ℤ β.adjoinOne,
        TauCeti.psumPart_isSymmetric ℤ β.adjoinOne⟩ :
        MvPolynomial.symmetricSubalgebra (Fin (2 * m + 2)) ℤ) =
        (β.adjoinOne.parts.map (psumSymm (2 * m + 2))).prod := by
      apply Subtype.ext
      change MvPolynomial.psumPart (Fin (2 * m + 2)) ℤ β.adjoinOne =
        (MvPolynomial.symmetricSubalgebra (Fin (2 * m + 2)) ℤ).val
          (β.adjoinOne.parts.map (psumSymm (2 * m + 2))).prod
      rw [map_multiset_prod (MvPolynomial.symmetricSubalgebra (Fin (2 * m + 2)) ℤ).val,
        Multiset.map_map]
      rfl
    rw [hprod_eq, map_multiset_prod, Multiset.map_map]
    have hmap : β.adjoinOne.parts.map (hookGenFunHom (2 * m + 2) ∘ psumSymm (2 * m + 2)) =
        β.adjoinOne.parts.map fun q ↦ (1 : Polynomial ℤ) - Polynomial.X ^ q := by
      refine Multiset.map_congr rfl fun q hq ↦ ?_
      have hq1 : 1 ≤ q := β.adjoinOne.parts_pos hq
      have hqN : q ≤ 2 * m + 2 := by
        have hle := Multiset.le_sum_of_mem hq; rw [β.adjoinOne.parts_sum] at hle; omega
      exact hookGenFunHom_psumSymm hq1 hqN
    rw [hmap, adjoinOne_parts, Multiset.map_cons, Multiset.prod_cons, pow_one]
  have hrhs : (∑ lam : (m + 1).Partition, hookGenFunHom (2 * m + 2)
      (TauCeti.spechtCharValue lam β.adjoinOne •
        ⟨TauCeti.schurPoly (Fin (2 * m + 2)) ℤ lam, TauCeti.schurPoly_isSymmetric lam⟩)) =
      (1 - Polynomial.X) * ∑ s ∈ Finset.range (m + 1),
        (TauCeti.spechtCharValue (hookPartition (m + 1) s)
          β.adjoinOne : Polynomial ℤ) * (-Polynomial.X) ^ s := by
    have hterm : ∀ lam : (m + 1).Partition,
        hookGenFunHom (2 * m + 2) (TauCeti.spechtCharValue lam β.adjoinOne •
          ⟨TauCeti.schurPoly (Fin (2 * m + 2)) ℤ lam, TauCeti.schurPoly_isSymmetric lam⟩) =
        if lam.IsHook then
          (TauCeti.spechtCharValue lam β.adjoinOne : Polynomial ℤ) *
            (hookGenFunHom (2 * m + 2)
              ⟨TauCeti.schurPoly (Fin (2 * m + 2)) ℤ lam, TauCeti.schurPoly_isSymmetric lam⟩)
        else 0 := fun lam ↦ by
      rw [map_zsmul, zsmul_eq_mul]
      by_cases h : lam.IsHook
      · rw [ite_eq_left h]
      · rw [ite_eq_right h, hookGenFunHom_schurPoly_of_not_isHook h, mul_zero]
    rw [Finset.sum_congr rfl fun lam _ ↦ hterm lam, ← Finset.sum_filter,
      ← hookPartitions_def (m + 1), sum_hookPartitions, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [hookGenFunHom_schurPoly_hook (Finset.mem_range.mp hs)]
    ring
  rw [hlhs, hrhs] at happ
  have h1subX : (1 - Polynomial.X : Polynomial ℤ) ≠ 0 := fun h0 ↦ by
    have hval := congrArg (Polynomial.eval 0) h0; simp at hval
  have hpoly := mul_left_cancel₀ h1subX happ
  have heval := congrArg (Polynomial.eval₂RingHom (Int.castRingHom R) (-x)) hpoly
  simp only [map_sum, map_mul, map_pow, map_neg, map_intCast, map_multiset_prod,
    Multiset.map_map, Function.comp_def, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_sub,
    Polynomial.eval₂_one, Polynomial.eval₂_pow, Polynomial.eval₂_X, neg_neg] at heval
  exact heval.symm

/-! ### Non-Vacuity and Sharpness Witnesses in $S_3$ and $S_4$ -/

/-- Concrete witness in $S_3$: $(2, 1) \vdash 3$ is a hook partition. -/
theorem isHook_hookPartition_three_one : (hookPartition 3 1).IsHook :=
  isHook_hookPartition (by decide)

/-- Concrete witness in $S_4$: $(3, 1) \vdash 4$ is a hook partition. -/
theorem isHook_hookPartition_four_one : (hookPartition 4 1).IsHook :=
  isHook_hookPartition (by decide)

/-- Sharpness witness in $S_4$: the square partition $(2, 2) \vdash 4$ is not a hook partition.
-/
theorem not_isHook_twoTwo : ¬ twoTwo.IsHook := by
  rw [isHook_iff_rowLen_one_le_one (by decide), rowLen_ofPartition_twoTwo_one]; decide

/-- Concrete $S_3$ Murnaghan–Nakayama witness: $\chi^{(2, 1)}((3)) = -1$. -/
theorem spechtCharValue_hookPartition_three_one_indiscrete :
    TauCeti.spechtCharValue (hookPartition 3 1) (indiscrete 3) = -1 := by
  rw [spechtCharValue_hookPartition_indiscrete (by decide)]; norm_num

/-- Concrete $S_4$ Murnaghan–Nakayama witness: $\chi^{(2, 1, 1)}((4)) = 1$. -/
theorem spechtCharValue_hookPartition_four_two_indiscrete :
    TauCeti.spechtCharValue (hookPartition 4 2) (indiscrete 4) = 1 := by
  rw [spechtCharValue_hookPartition_indiscrete (by decide)]; norm_num

/-- Sharpness witness in $S_4$: the non-hook partition $(2, 2) \vdash 4$ has character value $0$
on $4$-cycles. -/
theorem spechtCharValue_twoTwo_indiscrete :
    TauCeti.spechtCharValue twoTwo (indiscrete 4) = 0 :=
  spechtCharValue_indiscrete_eq_zero_of_not_isHook (by decide) not_isHook_twoTwo

/-- Concrete two-hook Littlewood–Richardson witness in $S_4$:
$c^{(3, 1)}_{(1, 1), (2)} = 1$. -/
theorem littlewoodRichardsonCoeff_hookPartition_two_one_two_zero_four_one :
    TauCeti.littlewoodRichardsonCoeff (hookPartition 2 1) (hookPartition 2 0)
      (hookPartition 4 1) = 1 := by
  rw [littlewoodRichardsonCoeff_hookPartition_of_isHook (by decide) (by decide)
    (isHook_hookPartition (by decide))]
  simp

/-- Concrete vanishing two-hook Littlewood–Richardson witness in $S_4$:
$c^{(4)}_{(1, 1), (2)} = 0$. -/
theorem littlewoodRichardsonCoeff_hookPartition_two_one_two_zero_four_zero :
    TauCeti.littlewoodRichardsonCoeff (hookPartition 2 1) (hookPartition 2 0)
      (hookPartition 4 0) = 0 := by
  rw [littlewoodRichardsonCoeff_hookPartition_of_isHook (by decide) (by decide)
    (isHook_hookPartition (by decide)),
    ite_congr (propext (hookPartition_eq_or_succ_iff (by decide) (by decide)))
      (fun _ ↦ rfl) (fun _ ↦ rfl)]
  decide

/-- Concrete $S_3$ witness for Stanley's hook character generating function at $\beta = (2)$:
$\sum_{s=0}^2 \chi^{(3 - s, 1^s)}((2, 1)) \, x^s = 1 - x^2$ over any commutative ring. -/
theorem sum_hookPartition_spechtCharValue_mul_pow_indiscrete_two {R : Type*} [CommRing R]
    (x : R) :
    ∑ s ∈ Finset.range 3,
        (TauCeti.spechtCharValue (hookPartition 3 s) (indiscrete 2).adjoinOne : R) * x ^ s =
      1 - x ^ 2 := by
  rw [sum_hookPartition_spechtCharValue_mul_pow 2 (indiscrete 2) x, indiscrete_parts (by decide)]
  simp

/-- Concrete $S_4$ witness for Stanley's hook character generating function at $\beta = (3)$ and
$x = 2 \in \mathbb{Z}$: $\sum_{s=0}^3 \chi^{(4 - s, 1^s)}((3, 1)) \, 2^s = 9$. -/
theorem sum_hookPartition_spechtCharValue_mul_pow_indiscrete_three_eval_two :
    ∑ s ∈ Finset.range 4,
        (TauCeti.spechtCharValue (hookPartition 4 s) (indiscrete 3).adjoinOne : ℤ) * (2 : ℤ) ^ s =
      9 := by
  have h := sum_hookPartition_spechtCharValue_mul_pow 3 (indiscrete 3) (2 : ℤ)
  rw [indiscrete_parts (by decide)] at h
  norm_num at h; exact h

end Nat.Partition
