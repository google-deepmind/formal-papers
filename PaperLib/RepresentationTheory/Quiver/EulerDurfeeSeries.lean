module

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import PaperLib.RepresentationTheory.Quiver.StackVolume

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Euler--Durfee $q$-Series and Column-Partition Identities

This module develops the pure $q$-series and column-partition combinatorics underlying the
Euler--Durfee identity in `LaurentSeries ℚ` and `PowerSeries (LaurentSeries ℚ)`. Working in the
inverted variable $p = q^{-1}$, it defines the $p$-Pochhammer symbol $(p)_m$, the finite sets
`Quiver.natPartitions` and `Quiver.colPartitions` of integer partitions stratified by largest part
(column sum), the quadratic column exponent `Quiver.colExp`, and the column-stratified volume
sum `Quiver.colVol`. It proves the column-removal recurrence `Quiver.colVol_recurrence` and the
Euler--Durfee identity `Quiver.sum_colVol_eq_pVal_div_pPoch`.

## Main declarations

* `Quiver.pVal`, `Quiver.qVal`, `Quiver.pVal_mul_qVal`, `Quiver.pVal_pow`, `Quiver.qVal_pow`
* `Quiver.pPoch`, `Quiver.pPoch_zero`, `Quiver.pPoch_succ`, `Quiver.pPoch_ne_zero`
* `Quiver.natPartitions`, `Quiver.mem_natPartitions`,
  `Quiver.colPartitions`, `Quiver.mem_colPartitions`
* `Quiver.colExp`, `Quiver.colVol`, `Quiver.colVol_zero_zero`, `Quiver.colVol_pos_zero`,
  `Quiver.colVol_eq_zero_of_lt`, `Quiver.colVol_recurrence`, `Quiver.sum_colVol_eq_pVal_div_pPoch`

## Source correspondence

* T. Bozec, O. Schiffmann, and E. Vasserot, *On the number of points of nilpotent quiver
  varieties over finite fields*, Ann. Sci. Éc. Norm. Supér. **53** (2020), no. 6, 1501--1544.
* L. Gösmann and M. Reineke, *Motives of nullcones of quiver representations*, SIGMA **22**
  (2026), 020.

## References

* Lydia Gösmann, *A nilpotent version of the first Kac conjecture*, arXiv:2610.37207 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace Quiver

open HahnSeries

/-! ### 1. Inverted Variable $p = q^{-1}$ and Finite $p$-Pochhammer Products -/

section PSeriesBasics

private lemma single_zero_eq_one : HahnSeries.single (0 : ℤ) (1 : ℚ) = 1 := by
  ext k
  by_cases hk : k = 0 <;> simp [hk]

/-- The inverted indeterminate $p = q^{-1}$ in `LaurentSeries ℚ`. -/
noncomputable def pVal : LaurentSeries ℚ := HahnSeries.single (-1 : ℤ) (1 : ℚ)

/-- Defining equation for `Quiver.pVal`. -/
theorem pVal_def : pVal = HahnSeries.single (-1 : ℤ) (1 : ℚ) := by rfl

/-- The indeterminate $q$ in `LaurentSeries ℚ`. -/
noncomputable def qVal : LaurentSeries ℚ := HahnSeries.single (1 : ℤ) (1 : ℚ)

/-- Defining equation for `Quiver.qVal`. -/
theorem qVal_def : qVal = HahnSeries.single (1 : ℤ) (1 : ℚ) := by rfl

/-- Product relation $p q = 1$ in `LaurentSeries ℚ`. -/
theorem pVal_mul_qVal : pVal * qVal = 1 := by
  rw [pVal_def, qVal_def, HahnSeries.single_mul_single, neg_add_cancel, mul_one,
    single_zero_eq_one]

/-- Power identity $p^k = q^{-k}$ in `LaurentSeries ℚ`. -/
theorem pVal_pow (k : ℕ) : pVal ^ k = HahnSeries.single (-(k : ℤ)) (1 : ℚ) := by
  rw [pVal_def, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_neg_one]

/-- Power identity $q^k$ in `LaurentSeries ℚ`. -/
theorem qVal_pow (k : ℕ) : qVal ^ k = HahnSeries.single (k : ℤ) (1 : ℚ) := by
  rw [qVal_def, HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]

/-- Finite $p$-Pochhammer symbol $(p)_m = \prod_{r=1}^m (1 - p^r)$ in `LaurentSeries ℚ`. -/
noncomputable def pPoch (m : ℕ) : LaurentSeries ℚ :=
  ∏ r ∈ Finset.range m, (1 - pVal ^ (r + 1))

/-- Defining equation for `Quiver.pPoch`. -/
theorem pPoch_def (m : ℕ) :
    pPoch m = ∏ r ∈ Finset.range m, (1 - pVal ^ (r + 1)) := by rfl

/-- Base value $(p)_0 = 1$. -/
@[simp]
theorem pPoch_zero : pPoch 0 = 1 := by
  simp [pPoch_def]

/-- Successor recurrence $(p)_{m+1} = (p)_m (1 - p^{m+1})$. -/
theorem pPoch_succ (m : ℕ) : pPoch (m + 1) = pPoch m * (1 - pVal ^ (m + 1)) := by
  rw [pPoch_def, Finset.prod_range_succ, ← pPoch_def]

private lemma one_sub_pVal_pow_coeff_zero {k : ℕ} (hk : 1 ≤ k) :
    ((1 - pVal ^ k : LaurentSeries ℚ).coeff 0) = 1 := by
  rw [pVal_pow, HahnSeries.coeff_sub, ← single_zero_eq_one, HahnSeries.coeff_single_same,
    HahnSeries.coeff_single_of_ne (by omega), sub_zero]

private lemma one_sub_pVal_pow_ne_zero {k : ℕ} (hk : 1 ≤ k) : 1 - pVal ^ k ≠ 0 := by
  intro h0
  have := congrArg (fun f : LaurentSeries ℚ ↦ f.coeff 0) h0
  rw [one_sub_pVal_pow_coeff_zero hk, HahnSeries.coeff_zero] at this
  exact one_ne_zero this

/-- Nonvanishing of $(p)_m$ in `LaurentSeries ℚ`. -/
theorem pPoch_ne_zero (m : ℕ) : pPoch m ≠ 0 := by
  rw [pPoch_def, Finset.prod_ne_zero_iff]
  intro r _
  exact one_sub_pVal_pow_ne_zero (by omega)

private lemma qBinom_mul_pPoch (n k : ℕ) (hk : k ≤ n) :
    qBinom pVal n k * (pPoch k * pPoch (n - k)) = pPoch n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep :
        qBinom pVal n (k + 1) * (1 - pVal ^ (k + 1)) =
          qBinom pVal n k * (1 - pVal ^ (n - k)) := by
      have hring := qBinom_mul_pow_sub_one_ring pVal n k
      calc
        qBinom pVal n (k + 1) * (1 - pVal ^ (k + 1))
            = -(qBinom pVal n (k + 1) * (pVal ^ (k + 1) - 1)) := by ring
        _ = -(qBinom pVal n k * (pVal ^ (n - k) - 1)) := by rw [hring]
        _ = qBinom pVal n k * (1 - pVal ^ (n - k)) := by ring
    have hsub : n - k = n - (k + 1) + 1 := by omega
    have h1 :
        qBinom pVal n (k + 1) * (pPoch k * (1 - pVal ^ (k + 1)) * pPoch (n - (k + 1))) =
          (qBinom pVal n (k + 1) * (1 - pVal ^ (k + 1))) *
            (pPoch k * pPoch (n - (k + 1))) := by ring
    have h2 :
        qBinom pVal n k * (1 - pVal ^ (n - k)) * (pPoch k * pPoch (n - (k + 1))) =
          qBinom pVal n k *
            (pPoch k * (pPoch (n - (k + 1)) * (1 - pVal ^ (n - (k + 1) + 1)))) := by
      rw [hsub]; ring
    rw [pPoch_succ k, h1, hstep, h2, ← pPoch_succ (n - (k + 1)), ← hsub]
    exact ih (Nat.le_of_succ_le hk)

private lemma two_mul_choose_two_add (m : ℕ) : 2 * m.choose 2 + m = m ^ 2 := by
  induction m with
  | zero => simp
  | succ k ihk => rw [Nat.choose_succ_succ, Nat.choose_one_right]; linarith

end PSeriesBasics

/-! ### 2. Integer Partitions Stratified by Column Sum -/

section ColumnPartitions

/-- The finite set of integer partitions of `n`, represented as strictly increasing lists
of pairs `(part, multiplicity)` with `0 < part`, `0 < multiplicity`, and
`∑ (a, m) ∈ ls, a * m = n`. -/
def natPartitions (n : ℕ) : Finset (List (ℕ × ℕ)) :=
  let entries := Finset.Icc 1 n ×ˢ Finset.Icc 1 n
  (listsUpToLen n entries).filter
    (fun ls ↦ ls.Pairwise (fun a b ↦ a.1 < b.1) ∧ (ls.map fun a ↦ a.1 * a.2).sum = n)

/-- Defining equation for `Quiver.natPartitions`. -/
theorem natPartitions_def (n : ℕ) :
    natPartitions n =
      let entries := Finset.Icc 1 n ×ˢ Finset.Icc 1 n
      (listsUpToLen n entries).filter
        (fun ls ↦ ls.Pairwise (fun a b ↦ a.1 < b.1) ∧
          (ls.map fun a ↦ a.1 * a.2).sum = n) := by rfl

/-- Membership criterion for `Quiver.natPartitions`. -/
@[simp]
theorem mem_natPartitions (n : ℕ) (ls : List (ℕ × ℕ)) :
    ls ∈ natPartitions n ↔
      (∀ a ∈ ls, 0 < a.1 ∧ 0 < a.2) ∧
        ls.Pairwise (fun a b ↦ a.1 < b.1) ∧
        (ls.map fun a ↦ a.1 * a.2).sum = n := by
  simp only [natPartitions_def, Finset.mem_filter, mem_listsUpToLen, Finset.mem_product,
    Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hmem, _⟩, hpw, hsum⟩
    exact ⟨fun a ha ↦ ⟨(hmem a ha).1.1, (hmem a ha).2.1⟩, hpw, hsum⟩
  · rintro ⟨hpos, hpw, rfl⟩
    refine ⟨⟨fun a ha ↦ ?_, ?_⟩, hpw, rfl⟩
    · obtain ⟨ha1, ha2⟩ := hpos a ha
      have hle : a.1 * a.2 ≤ (ls.map fun b ↦ b.1 * b.2).sum := by
        simpa using List.single_le_sum (fun b _ ↦ Nat.zero_le _) (a.1 * a.2)
          (List.mem_map_of_mem (f := fun b : ℕ × ℕ ↦ b.1 * b.2) ha)
      exact ⟨⟨ha1, le_trans (Nat.le_mul_of_pos_right a.1 ha2) hle⟩,
        ⟨ha2, le_trans (Nat.le_mul_of_pos_left a.2 ha1) hle⟩⟩
    · induction ls with
      | nil => simp
      | cons a ls ih =>
        rw [List.length_cons, List.map_cons, List.sum_cons]
        obtain ⟨ha1, ha2⟩ := hpos a (by simp)
        have h1 : 1 ≤ a.1 * a.2 := Nat.mul_pos ha1 ha2
        have ih' := ih (fun b hb ↦ hpos b (by simp [hb])) (List.Pairwise.of_cons hpw)
        omega

/-- Partitions of `n` whose multiplicities (first column height) sum to `k`. -/
def colPartitions (n k : ℕ) : Finset (List (ℕ × ℕ)) :=
  (natPartitions n).filter (fun ls ↦ (ls.map Prod.snd).sum = k)

/-- Defining equation for `Quiver.colPartitions`. -/
theorem colPartitions_def (n k : ℕ) :
    colPartitions n k =
      (natPartitions n).filter (fun ls ↦ (ls.map Prod.snd).sum = k) := by rfl

/-- Membership criterion for `Quiver.colPartitions`. -/
@[simp]
theorem mem_colPartitions (n k : ℕ) (ls : List (ℕ × ℕ)) :
    ls ∈ colPartitions n k ↔
      (∀ a ∈ ls, 0 < a.1 ∧ 0 < a.2) ∧
        ls.Pairwise (fun a b ↦ a.1 < b.1) ∧
        (ls.map fun a ↦ a.1 * a.2).sum = n ∧
        (ls.map Prod.snd).sum = k := by
  rw [colPartitions_def, Finset.mem_filter, mem_natPartitions, and_assoc, and_assoc]

private lemma colPartitions_zero_zero : colPartitions 0 0 = {[]} := by
  ext ls
  rw [mem_colPartitions, Finset.mem_singleton]
  cases ls with
  | nil => simp
  | cons a ls =>
    simp only [List.mem_cons, forall_eq_or_imp, List.map_cons, List.sum_cons,
      List.cons_ne_nil, iff_false, not_and]
    rintro ⟨⟨ha1, ha2⟩, _⟩ _ hsum _
    have : 0 < a.1 * a.2 := Nat.mul_pos ha1 ha2
    omega

private lemma colPartitions_eq_empty_of_lt {n k : ℕ} (hk : n < k) :
    colPartitions n k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro ls hls
  rw [mem_colPartitions] at hls
  obtain ⟨hpos, _, hsum1, hsum2⟩ := hls
  have hle : ∀ l : List (ℕ × ℕ), (∀ a ∈ l, 0 < a.1 ∧ 0 < a.2) →
      (l.map Prod.snd).sum ≤ (l.map fun a ↦ a.1 * a.2).sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro hl
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
      have ha1 := (hl a (by simp)).1
      have ha_le : a.2 ≤ a.1 * a.2 := Nat.le_mul_of_pos_left a.2 ha1
      exact Nat.add_le_add ha_le (ih fun b hb ↦ hl b (by simp [hb]))
  have := hle ls hpos
  omega

private lemma colPartitions_pos_zero {n : ℕ} (hn : 0 < n) :
    colPartitions n 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro ls hls
  rw [mem_colPartitions] at hls
  obtain ⟨hpos, _, hsum1, hsum2⟩ := hls
  cases ls with
  | nil => simp at hsum1; omega
  | cons a ls =>
    simp only [List.map_cons, List.sum_cons] at hsum2
    have ha2 := (hpos a (by simp)).2
    omega

/-- Quadratic column exponent $\sum a_u m_u^2 + 2 \sum_{u < v} a_u m_u m_v$ associated to a
partition list `ls : List (ℕ × ℕ)`. -/
def colExp (ls : List (ℕ × ℕ)) : ℕ :=
  (ls.map fun a ↦ a.1 * a.2 ^ 2).sum +
    ∑ u : Fin ls.length, ∑ v : Fin ls.length,
      if u < v then 2 * ls[u].1 * ls[u].2 * ls[v].2 else 0

/-- Defining equation for `Quiver.colExp`. -/
theorem colExp_def (ls : List (ℕ × ℕ)) :
    colExp ls =
      (ls.map fun a ↦ a.1 * a.2 ^ 2).sum +
        ∑ u : Fin ls.length, ∑ v : Fin ls.length,
          if u < v then 2 * ls[u].1 * ls[u].2 * ls[v].2 else 0 := by rfl

private lemma colExp_cons (a : ℕ × ℕ) (ls : List (ℕ × ℕ)) :
    colExp (a :: ls) =
      a.1 * a.2 ^ 2 + 2 * a.1 * a.2 * (ls.map Prod.snd).sum + colExp ls := by
  rw [colExp_def, List.map_cons, List.sum_cons, colExp_def]
  let τ : Fin (ls.length + 1) ≃ Fin (a :: ls).length := finCongr (List.length_cons).symm
  rw [← Equiv.sum_comp τ, Fin.sum_univ_succ]
  have h0 :
      (∑ v : Fin (a :: ls).length,
        if τ 0 < v then 2 * (a :: ls)[τ 0].1 * (a :: ls)[τ 0].2 * (a :: ls)[v].2 else 0) =
      2 * a.1 * a.2 * (ls.map Prod.snd).sum := by
    rw [← Equiv.sum_comp τ, Fin.sum_univ_succ, ite_eq_right (lt_irrefl _), zero_add]
    have hmap : ∀ l : List (ℕ × ℕ),
        (∑ j : Fin l.length, l[j].2) = (l.map Prod.snd).sum := fun l ↦ by
      induction l with
      | nil => simp
      | cons b bs ihb =>
        let τl : Fin (bs.length + 1) ≃ Fin (b :: bs).length := finCongr (List.length_cons).symm
        rw [← Equiv.sum_comp τl, Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← ihb]
        rfl
    have hterm : ∀ j : Fin ls.length,
        (if τ 0 < τ j.succ then
          2 * (a :: ls)[τ 0].1 * (a :: ls)[τ 0].2 * (a :: ls)[τ j.succ].2 else 0) =
        2 * a.1 * a.2 * ls[j].2 := fun j ↦ by
      have hlt : τ 0 < τ j.succ := by simp [τ, Fin.lt_def]
      rw [ite_eq_left hlt]
      rfl
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.mul_sum, hmap]
  have htail :
      (∑ u : Fin ls.length, ∑ v : Fin (a :: ls).length,
        if τ u.succ < v then
          2 * (a :: ls)[τ u.succ].1 * (a :: ls)[τ u.succ].2 * (a :: ls)[v].2 else 0) =
      ∑ u : Fin ls.length, ∑ v : Fin ls.length,
        if u < v then 2 * ls[u].1 * ls[u].2 * ls[v].2 else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Equiv.sum_comp τ, Fin.sum_univ_succ,
      ite_eq_right (show ¬ τ u.succ < τ 0 by simp [τ]), zero_add]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hlt : (τ u.succ < τ v.succ) ↔ u < v := by simp [τ]
    simp only [hlt]
    rfl
  rw [h0, htail]; ring

private lemma colExp_map_sub_one (ls : List (ℕ × ℕ)) (h1 : ∀ a ∈ ls, 1 ≤ a.1) :
    colExp ls =
      colExp (ls.map fun a ↦ (a.1 - 1, a.2)) + (ls.map Prod.snd).sum ^ 2 := by
  induction ls with
  | nil => simp [colExp_def]
  | cons a ls ih =>
    rw [List.map_cons, colExp_cons, colExp_cons, List.map_cons, List.sum_cons]
    have ha1 := h1 a (by simp)
    have ih' := ih fun b hb ↦ h1 b (by simp [hb])
    have hmap_snd : ((ls.map fun x ↦ (x.1 - 1, x.2)).map Prod.snd) = ls.map Prod.snd := by
      simp [Function.comp_def]
    rw [hmap_snd, ih']
    have ha_mul : a.1 * a.2 ^ 2 = (a.1 - 1) * a.2 ^ 2 + a.2 ^ 2 := by
      calc
        a.1 * a.2 ^ 2 = ((a.1 - 1) + 1) * a.2 ^ 2 := by rw [Nat.sub_add_cancel ha1]
        _ = (a.1 - 1) * a.2 ^ 2 + a.2 ^ 2 := by ring
    have ha_cross : 2 * a.1 * a.2 * (ls.map Prod.snd).sum =
        2 * (a.1 - 1) * a.2 * (ls.map Prod.snd).sum + 2 * a.2 * (ls.map Prod.snd).sum := by
      calc
        2 * a.1 * a.2 * (ls.map Prod.snd).sum
            = 2 * ((a.1 - 1) + 1) * a.2 * (ls.map Prod.snd).sum := by
              rw [Nat.sub_add_cancel ha1]
        _ = 2 * (a.1 - 1) * a.2 * (ls.map Prod.snd).sum + 2 * a.2 * (ls.map Prod.snd).sum := by
            ring
    rw [ha_mul, ha_cross]; ring

/-- Column-stratified volume contribution $\sum_{\lambda \in \mathrm{colPartitions}(n, k)}
p^{\mathrm{colExp}(\lambda)} / \prod_{(a, m) \in \lambda} (p)_m$. -/
noncomputable def colVol (n k : ℕ) : LaurentSeries ℚ :=
  ∑ ls ∈ colPartitions n k, pVal ^ (colExp ls) / (ls.map fun a ↦ pPoch a.2).prod

/-- Defining equation for `Quiver.colVol`. -/
theorem colVol_def (n k : ℕ) :
    colVol n k =
      ∑ ls ∈ colPartitions n k, pVal ^ (colExp ls) / (ls.map fun a ↦ pPoch a.2).prod := by rfl

/-- Base value `colVol 0 0 = 1`. -/
@[simp]
theorem colVol_zero_zero : colVol 0 0 = 1 := by
  rw [colVol_def, colPartitions_zero_zero, Finset.sum_singleton]
  simp [colExp_def]

/-- Vanishing of `colVol n 0` for positive `n`. -/
theorem colVol_pos_zero {n : ℕ} (hn : 0 < n) : colVol n 0 = 0 := by
  rw [colVol_def, colPartitions_pos_zero hn, Finset.sum_empty]

/-- Vanishing of `colVol n k` when `n < k`. -/
theorem colVol_eq_zero_of_lt {n k : ℕ} (hk : n < k) : colVol n k = 0 := by
  rw [colVol_def, colPartitions_eq_empty_of_lt hk, Finset.sum_empty]

private def toCol (k : ℕ) (p : Σ _ : ℕ, List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  if p.1 = k then p.2.map fun a ↦ (a.1 + 1, a.2)
  else (1, k - p.1) :: p.2.map fun a ↦ (a.1 + 1, a.2)

private def invCol (k : ℕ) (ls : List (ℕ × ℕ)) : Σ _ : ℕ, List (ℕ × ℕ) :=
  match ls with
  | [] => ⟨0, []⟩
  | (a1, a2) :: rest =>
    if a1 = 1 then ⟨k - a2, rest.map fun b ↦ (b.1 - 1, b.2)⟩
    else ⟨k, ls.map fun b ↦ (b.1 - 1, b.2)⟩

private lemma list_map_add_mul_sum (ls : List (ℕ × ℕ)) :
    ((ls.map fun a ↦ (a.1 + 1, a.2)).map fun a ↦ a.1 * a.2).sum =
      (ls.map fun a ↦ a.1 * a.2).sum + (ls.map Prod.snd).sum := by
  induction ls with
  | nil => simp
  | cons b bs ih => simp only [List.map_cons, List.sum_cons] at ih ⊢; rw [ih]; ring

private lemma list_map_sub_mul_sum (ls : List (ℕ × ℕ)) (h1 : ∀ c ∈ ls, 1 ≤ c.1) :
    ((ls.map fun b ↦ (b.1 - 1, b.2)).map fun b ↦ b.1 * b.2).sum + (ls.map Prod.snd).sum =
      (ls.map fun b ↦ b.1 * b.2).sum := by
  induction ls with
  | nil => simp
  | cons c cs ih =>
    have hc1 := h1 c (by simp)
    have ih' := ih fun d hd ↦ h1 d (by simp [hd])
    simp only [List.map_cons, List.sum_cons] at ih' ⊢
    have hc : (c.1 - 1) * c.2 + c.2 = c.1 * c.2 := by
      calc
        (c.1 - 1) * c.2 + c.2 = ((c.1 - 1) + 1) * c.2 := by ring
        _ = c.1 * c.2 := by rw [Nat.sub_add_cancel hc1]
    omega

private lemma colVol_recurrence_mem_toCol {n k : ℕ} (hkn : k ≤ n)
    (p : Σ _ : ℕ, List (ℕ × ℕ))
    (hp : p ∈ (Finset.Iic k).sigma (fun j ↦ colPartitions (n - k) j)) :
    toCol k p ∈ colPartitions n k := by
  rcases p with ⟨j, ls'⟩
  rw [Finset.mem_sigma, Finset.mem_Iic, mem_colPartitions] at hp
  dsimp only at hp
  obtain ⟨hjk, ⟨hpos', hpw', hsum1', hsum2'⟩⟩ := hp
  rw [mem_colPartitions]; dsimp only [toCol]
  split_ifs with hjk_eq
  · subst hjk_eq
    refine ⟨fun a ha ↦ ?_, ?_, ?_, ?_⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact ⟨Nat.succ_pos _, (hpos' b hb).2⟩
    · rw [List.pairwise_map]; exact hpw'.imp fun h ↦ Nat.add_lt_add_right h 1
    · rw [list_map_add_mul_sum, hsum1', hsum2', Nat.sub_add_cancel hkn]
    · simpa [Function.comp_def] using hsum2'
  · refine ⟨fun a ha ↦ ?_, ?_, ?_, ?_⟩
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨Nat.one_pos, Nat.sub_pos_of_lt (lt_of_le_of_ne hjk hjk_eq)⟩
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
        exact ⟨Nat.succ_pos _, (hpos' b hb).2⟩
    · rw [List.pairwise_cons]
      refine ⟨fun a ha ↦ ?_, ?_⟩
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
        have hb1 := (hpos' b hb).1; dsimp only; omega
      · rw [List.pairwise_map]; exact hpw'.imp fun h ↦ Nat.add_lt_add_right h 1
    · rw [List.map_cons, List.sum_cons, list_map_add_mul_sum, hsum1', hsum2']
      dsimp only; omega
    · rw [List.map_cons, List.sum_cons]
      have hmap_snd : ((ls'.map fun a ↦ (a.1 + 1, a.2)).map Prod.snd) = ls'.map Prod.snd := by
        simp [Function.comp_def]
      rw [hmap_snd, hsum2']; dsimp only; omega

private lemma colVol_recurrence_mem_invCol {n k : ℕ} (hk : 1 ≤ k) (ls : List (ℕ × ℕ))
    (hls : ls ∈ colPartitions n k) :
    invCol k ls ∈ (Finset.Iic k).sigma (fun j ↦ colPartitions (n - k) j) := by
  rw [mem_colPartitions] at hls
  obtain ⟨hpos, hpw, hsum1, hsum2⟩ := hls
  cases ls with
  | nil => simp at hsum2; omega
  | cons a rest =>
    rcases a with ⟨a1, a2⟩; dsimp only [invCol]
    have ha_pos := hpos (a1, a2) (by simp)
    have hpw_cons := List.pairwise_cons.mp hpw
    rw [List.map_cons, List.sum_cons] at hsum1 hsum2
    split_ifs with ha1
    · subst ha1
      have ha2_le : a2 ≤ k := by dsimp only at hsum2; omega
      rw [Finset.mem_sigma, Finset.mem_Iic, mem_colPartitions]; dsimp only
      refine ⟨by omega, fun b hb ↦ ?_, ?_, ?_, ?_⟩
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
        have hlt : 1 < c.1 := hpw_cons.1 c hc
        exact ⟨by omega, (hpos c (by simp [hc])).2⟩
      · rw [List.pairwise_map]
        exact hpw_cons.2.imp_of_mem fun {x y} hx hy hxy ↦ by
          have hx1 := hpw_cons.1 x hx; have hy1 := hpw_cons.1 y hy; dsimp only at hxy ⊢; omega
      · have hsub := list_map_sub_mul_sum rest fun c hc ↦ le_of_lt (hpw_cons.1 c hc)
        dsimp only at hsum1 hsum2; omega
      · have hmap_snd :
            ((rest.map fun b ↦ (b.1 - 1, b.2)).map Prod.snd) = rest.map Prod.snd := by
          simp [Function.comp_def]
        rw [hmap_snd]; dsimp only at hsum2; omega
    · have hall2 : ∀ c ∈ ((a1, a2) :: rest), 2 ≤ c.1 := fun c hc ↦ by
        rcases List.mem_cons.mp hc with rfl | hc
        · dsimp only; omega
        · have hlt : a1 < c.1 := hpw_cons.1 c hc; dsimp only at ha_pos; omega
      rw [Finset.mem_sigma, Finset.mem_Iic, mem_colPartitions]; dsimp only
      refine ⟨le_rfl, fun b hb ↦ ?_, ?_, ?_, ?_⟩
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
        have hc2 := hall2 c hc; exact ⟨by omega, (hpos c hc).2⟩
      · rw [List.pairwise_map]
        exact hpw.imp_of_mem fun {x y} hx hy hxy ↦ by
          have hx2 := hall2 x hx; have hy2 := hall2 y hy; dsimp only at hxy ⊢; omega
      · have hsub := list_map_sub_mul_sum ((a1, a2) :: rest) fun c hc ↦
          le_trans (by omega) (hall2 c hc)
        simp only [List.map_cons, List.sum_cons] at hsub ⊢
        dsimp only at hsum1 hsum2 ⊢; omega
      · simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def] at hsum2 ⊢
        exact hsum2

private lemma invCol_toCol {n k : ℕ} (hk : 1 ≤ k) (p : Σ _ : ℕ, List (ℕ × ℕ))
    (hp : p ∈ (Finset.Iic k).sigma (fun j ↦ colPartitions (n - k) j)) :
    invCol k (toCol k p) = p := by
  rcases p with ⟨j, ls'⟩
  rw [Finset.mem_sigma, Finset.mem_Iic, mem_colPartitions] at hp
  obtain ⟨hjk, ⟨hpos', _, _, hsum2'⟩⟩ := hp
  dsimp only [toCol]; split_ifs with hj_eq
  · subst hj_eq
    cases ls' with
    | nil => simp at hsum2'; omega
    | cons b tl =>
      simp only [List.map_cons, invCol]
      have hb1 := (hpos' b (by simp)).1
      rw [ite_eq_right (by omega : b.1 + 1 ≠ 1)]
      ext
      · rfl
      · refine heq_of_eq ?_
        simp only [add_tsub_cancel_right, List.map_map, Function.comp_def, List.map_id']
  · dsimp only [invCol]; rw [ite_eq_left rfl]
    ext
    · exact Nat.sub_sub_self hjk
    · refine heq_of_eq ?_
      simp only [List.map_map, Function.comp_def]
      conv_rhs => rw [← List.map_id ls']
      exact List.map_congr_left fun x _ ↦ Prod.ext (Nat.add_sub_cancel x.1 1) rfl

private lemma toCol_invCol {n k : ℕ} (hk : 1 ≤ k) (ls : List (ℕ × ℕ))
    (hls : ls ∈ colPartitions n k) :
    toCol k (invCol k ls) = ls := by
  rw [mem_colPartitions] at hls; obtain ⟨hpos, hpw, _, hsum2⟩ := hls
  cases ls with
  | nil => simp at hsum2; omega
  | cons a rest =>
    rcases a with ⟨a1, a2⟩
    have ha_pos := hpos (a1, a2) (by simp)
    have hpw_cons := List.pairwise_cons.mp hpw
    simp only [List.map_cons, List.sum_cons] at hsum2
    dsimp only [invCol]; split_ifs with ha1
    · subst ha1; have ha2_le : a2 ≤ k := by omega
      dsimp only [toCol]
      rw [ite_eq_right (by dsimp only at ha_pos; omega : k - a2 ≠ k), Nat.sub_sub_self ha2_le]
      congr 1; simp only [List.map_map, Function.comp_def]
      conv_rhs => rw [← List.map_id rest]
      refine List.map_congr_left fun b hb ↦ Prod.ext ?_ rfl
      have hb1 : 1 < b.1 := hpw_cons.1 b hb; dsimp only [id]; omega
    · dsimp only [toCol]; rw [ite_eq_left rfl]
      simp only [List.map_cons, List.map_map, Function.comp_def, List.cons.injEq, Prod.mk.injEq,
        and_true]
      refine ⟨by dsimp only at ha_pos; omega, ?_⟩
      conv_rhs => rw [← List.map_id rest]
      refine List.map_congr_left fun b hb ↦ Prod.ext ?_ rfl
      have hb1 : a1 < b.1 := hpw_cons.1 b hb; dsimp only [id] at ha_pos ⊢; omega

/-- Column-removal recurrence on `Quiver.colVol`: for $1 \le k \le n$,
$\mathrm{colVol}(n, k) = p^{k^2} \sum_{j=0}^k \mathrm{colVol}(n - k, j) / (p)_{k - j}$. -/
theorem colVol_recurrence {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    colVol n k = pVal ^ (k ^ 2) * ∑ j ∈ Finset.Iic k, colVol (n - k) j / pPoch (k - j) := by
  have hsum_eq :
      ∑ ls ∈ colPartitions n k, pVal ^ (colExp ls) / (ls.map fun a ↦ pPoch a.2).prod =
        ∑ p ∈ (Finset.Iic k).sigma (fun j ↦ colPartitions (n - k) j),
          pVal ^ (colExp (toCol k p)) / ((toCol k p).map fun a ↦ pPoch a.2).prod := by
    symm
    refine Finset.sum_nbij' (toCol k) (invCol k)
      (colVol_recurrence_mem_toCol hkn) (colVol_recurrence_mem_invCol hk)
      (invCol_toCol hk) (toCol_invCol hk) (fun _ _ ↦ rfl)
  rw [colVol_def, hsum_eq, Finset.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Iic] at hj
  rw [colVol_def, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ls' hls' ↦ ?_
  rw [mem_colPartitions] at hls'; obtain ⟨_, _, _, hsum2'⟩ := hls'
  have h1_to : ∀ a ∈ toCol k ⟨j, ls'⟩, 1 ≤ a.1 := fun a ha ↦ by
    dsimp only [toCol] at ha; split_ifs at ha with hj_eq
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha; exact Nat.le_add_left 1 b.1
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact le_rfl
      · obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha; exact Nat.le_add_left 1 b.1
  have hsnd_to : (toCol k ⟨j, ls'⟩ |>.map Prod.snd).sum = k := by
    dsimp only [toCol]; split_ifs with hj_eq
    · subst hj_eq; simpa [Function.comp_def] using hsum2'
    · simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
      rw [hsum2']; omega
  have hexp_to : colExp (toCol k ⟨j, ls'⟩) = colExp ls' + k ^ 2 := by
    rw [colExp_map_sub_one _ h1_to, hsnd_to]; dsimp only [toCol]
    split_ifs with hj_eq
    · have hsub : (ls'.map fun a ↦ (a.1 + 1, a.2)).map (fun a ↦ (a.1 - 1, a.2)) = ls' := by
        simp [Function.comp_def]
      rw [hsub]
    · have hsub :
          ((1, k - j) :: ls'.map fun a ↦ (a.1 + 1, a.2)).map (fun a ↦ (a.1 - 1, a.2)) =
            (0, k - j) :: ls' := by simp [Function.comp_def]
      rw [hsub, colExp_cons]; simp
  have hden_to :
      (toCol k ⟨j, ls'⟩ |>.map fun a ↦ pPoch a.2).prod =
        pPoch (k - j) * (ls'.map fun a ↦ pPoch a.2).prod := by
    dsimp only [toCol]; split_ifs with hj_eq
    · subst hj_eq; simp [Function.comp_def]
    · simp [Function.comp_def]
  rw [hexp_to, hden_to, add_comm (colExp ls') (k ^ 2), pow_add]; ring

end ColumnPartitions

/-! ### 3. Generating Series and the Euler--Durfee Identity -/

section EulerDurfee

private noncomputable def colPS (k : ℕ) : PowerSeries (LaurentSeries ℚ) :=
  PowerSeries.mk fun n ↦ colVol n k

private lemma colPS_zero : colPS 0 = 1 := by
  ext1 n; rw [colPS, PowerSeries.coeff_mk]
  cases n with | zero => simp [colVol_zero_zero] | succ n => simp [colVol_pos_zero (Nat.succ_pos n)]

private lemma colPS_recurrence {k : ℕ} (hk : 1 ≤ k) :
    colPS k =
      ∑ j ∈ Finset.Iic k,
        PowerSeries.C (pVal ^ (k ^ 2) / pPoch (k - j)) * PowerSeries.X ^ k * colPS j := by
  ext1 n; rw [colPS, PowerSeries.coeff_mk, map_sum]
  rcases lt_or_ge n k with hlt | hkn
  · rw [colVol_eq_zero_of_lt hlt, eq_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
      ite_eq_right (not_le_of_gt hlt), mul_zero]
  · rw [colVol_recurrence hk hkn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', ite_eq_left hkn, colPS,
      PowerSeries.coeff_mk]; ring

private noncomputable def qTaylorPoly (m : ℕ) : Polynomial (LaurentSeries ℚ) :=
  ∑ j ∈ Finset.range (m + 1),
    Polynomial.C (qBinom pVal m j * pVal ^ (j ^ 2)) * Polynomial.X ^ j *
      ∏ r ∈ Finset.Icc (j + 1) m, (1 - Polynomial.C (pVal ^ r) * Polynomial.X)

private lemma qTaylorPoly_comp (k : ℕ) :
    (qTaylorPoly k).comp (Polynomial.C pVal * Polynomial.X) =
      ∑ m ∈ Finset.range (k + 1),
        Polynomial.C (qBinom pVal k m * pVal ^ (m ^ 2 + m)) * Polynomial.X ^ m *
          ∏ r ∈ Finset.Icc (m + 2) (k + 1), (1 - Polynomial.C (pVal ^ r) * Polynomial.X) := by
  rw [qTaylorPoly]
  simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
    Polynomial.X_comp, Polynomial.prod_comp, Polynomial.sub_comp, Polynomial.one_comp]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hpow :
      Polynomial.C (qBinom pVal k m * pVal ^ (m ^ 2)) * (Polynomial.C pVal * Polynomial.X) ^ m =
        Polynomial.C (qBinom pVal k m * pVal ^ (m ^ 2 + m)) * Polynomial.X ^ m := by
    rw [mul_pow, ← map_pow, pow_add]; simp only [map_mul]; ring
  have hprod :
      (∏ r ∈ Finset.Icc (m + 1) k,
          (1 - Polynomial.C (pVal ^ r) * (Polynomial.C pVal * Polynomial.X))) =
        ∏ r ∈ Finset.Icc (m + 2) (k + 1), (1 - Polynomial.C (pVal ^ r) * Polynomial.X) := by
    refine Finset.prod_nbij' (· + 1) (· - 1) ?_ ?_ ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
    · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
    · intro r _; omega
    · intro r hr; rw [Finset.mem_Icc] at hr; omega
    · intro r _; rw [← mul_assoc, ← map_mul, ← pow_succ]
  rw [hpow, hprod]

private lemma qTaylorPoly_rec (k : ℕ) :
    qTaylorPoly (k + 1) =
      (1 - Polynomial.C (pVal ^ (k + 1)) * Polynomial.X) * qTaylorPoly k +
        Polynomial.C (pVal ^ (k + 1)) * Polynomial.X *
          (qTaylorPoly k).comp (Polynomial.C pVal * Polynomial.X) := by
  have hsplit :
      qTaylorPoly (k + 1) =
        (∑ j ∈ Finset.range (k + 1),
          Polynomial.C (qBinom pVal (k + 1) j * pVal ^ (j ^ 2)) * Polynomial.X ^ j *
            ((1 - Polynomial.C (pVal ^ (k + 1)) * Polynomial.X) *
              ∏ r ∈ Finset.Icc (j + 1) k, (1 - Polynomial.C (pVal ^ r) * Polynomial.X))) +
          Polynomial.C (pVal ^ ((k + 1) ^ 2)) * Polynomial.X ^ (k + 1) := by
    rw [qTaylorPoly, Finset.sum_range_succ, qBinom_self, one_mul,
      Finset.Icc_eq_empty (by omega : ¬ (k + 1 + 1 ≤ k + 1)), Finset.prod_empty, mul_one]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hIcc : Finset.Icc (j + 1) (k + 1) = insert (k + 1) (Finset.Icc (j + 1) k) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp)]
  have hsub1 :
      (∑ j ∈ Finset.range (k + 1),
        Polynomial.C (qBinom pVal (k + 1) j * pVal ^ (j ^ 2)) * Polynomial.X ^ j *
          ((1 - Polynomial.C (pVal ^ (k + 1)) * Polynomial.X) *
            ∏ r ∈ Finset.Icc (j + 1) k, (1 - Polynomial.C (pVal ^ r) * Polynomial.X))) -
        (1 - Polynomial.C (pVal ^ (k + 1)) * Polynomial.X) * qTaylorPoly k =
      ∑ m ∈ Finset.range k,
        Polynomial.C (qBinom pVal k m * pVal ^ (k - m + (m + 1) ^ 2)) *
          Polynomial.X ^ (m + 1) *
          ∏ r ∈ Finset.Icc (m + 2) (k + 1), (1 - Polynomial.C (pVal ^ r) * Polynomial.X) := by
    rw [qTaylorPoly, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hdiff : ∀ j ∈ Finset.range (k + 1),
        Polynomial.C (qBinom pVal (k + 1) j * pVal ^ (j ^ 2)) * Polynomial.X ^ j *
          ((1 - Polynomial.C (pVal ^ (k + 1)) * Polynomial.X) *
            ∏ r ∈ Finset.Icc (j + 1) k, (1 - Polynomial.C (pVal ^ r) * Polynomial.X)) -
          (1 - Polynomial.C (pVal ^ (k + 1)) * Polynomial.X) *
            (Polynomial.C (qBinom pVal k j * pVal ^ (j ^ 2)) * Polynomial.X ^ j *
              ∏ r ∈ Finset.Icc (j + 1) k, (1 - Polynomial.C (pVal ^ r) * Polynomial.X)) =
        if j = 0 then 0 else
          Polynomial.C (qBinom pVal k (j - 1) * pVal ^ (k - (j - 1) + j ^ 2)) *
            Polynomial.X ^ j *
            ∏ r ∈ Finset.Icc (j + 1) (k + 1), (1 - Polynomial.C (pVal ^ r) * Polynomial.X) := by
      intro j hj; rw [Finset.mem_range] at hj; cases j with
      | zero => simp [qBinom_zero_right]
      | succ m =>
        rw [ite_eq_right (Nat.succ_ne_zero m), Nat.succ_sub_one]
        have hIcc : Finset.Icc (m + 2) (k + 1) = insert (k + 1) (Finset.Icc (m + 2) k) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.prod_insert (by simp)]
        have hsub_qb : qBinom pVal (k + 1) (m + 1) - qBinom pVal k (m + 1) =
            pVal ^ (k - m) * qBinom pVal k m := by rw [qBinom_succ_succ_dual pVal k m]; ring
        calc
          _ = Polynomial.C ((qBinom pVal (k + 1) (m + 1) - qBinom pVal k (m + 1)) *
                pVal ^ ((m + 1) ^ 2)) * Polynomial.X ^ (m + 1) *
              ((1 - Polynomial.C (pVal ^ (k + 1)) * Polynomial.X) *
                ∏ r ∈ Finset.Icc (m + 1 + 1) k, (1 - Polynomial.C (pVal ^ r) * Polynomial.X)) := by
              simp only [map_sub, map_mul]; ring
          _ = _ := by
              rw [hsub_qb, show pVal ^ (k - m) * qBinom pVal k m *
                  pVal ^ ((m + 1) ^ 2) = qBinom pVal k m * pVal ^ (k - m + (m + 1) ^ 2) by
                  rw [pow_add]; ring]
    rw [Finset.sum_congr rfl hdiff, Finset.sum_range_succ']; simp
  have hrhs :
      Polynomial.C (pVal ^ (k + 1)) * Polynomial.X *
          (qTaylorPoly k).comp (Polynomial.C pVal * Polynomial.X) =
        (∑ m ∈ Finset.range k,
          Polynomial.C (qBinom pVal k m * pVal ^ (k - m + (m + 1) ^ 2)) *
            Polynomial.X ^ (m + 1) *
            ∏ r ∈ Finset.Icc (m + 2) (k + 1), (1 - Polynomial.C (pVal ^ r) * Polynomial.X)) +
          Polynomial.C (pVal ^ ((k + 1) ^ 2)) * Polynomial.X ^ (k + 1) := by
    rw [qTaylorPoly_comp, Finset.mul_sum, Finset.sum_range_succ, qBinom_self, one_mul,
      Finset.Icc_eq_empty (by omega : ¬ k + 2 ≤ k + 1), Finset.prod_empty, mul_one]
    congr 1
    · refine Finset.sum_congr rfl fun m hm ↦ ?_; rw [Finset.mem_range] at hm
      have hsq : (m + 1) ^ 2 = m ^ 2 + 2 * m + 1 := by ring
      have hexp : (k + 1) + (m ^ 2 + m) = k - m + (m + 1) ^ 2 := by omega
      have hmulC :
          Polynomial.C (pVal ^ (k + 1)) * Polynomial.X *
              (Polynomial.C (qBinom pVal k m * pVal ^ (m ^ 2 + m)) * Polynomial.X ^ m *
                ∏ r ∈ Finset.Icc (m + 2) (k + 1), (1 - Polynomial.C (pVal ^ r) * Polynomial.X)) =
            Polynomial.C (qBinom pVal k m * (pVal ^ (k + 1) * pVal ^ (m ^ 2 + m))) *
              (Polynomial.X ^ m * Polynomial.X) *
              ∏ r ∈ Finset.Icc (m + 2) (k + 1), (1 - Polynomial.C (pVal ^ r) * Polynomial.X) := by
        simp only [map_mul]; ring
      rw [hmulC, ← pow_add, hexp, ← pow_succ]
    · have hexp : (k + 1) + (k ^ 2 + k) = (k + 1) ^ 2 := by ring
      have hmulC :
          Polynomial.C (pVal ^ (k + 1)) * Polynomial.X *
              (Polynomial.C (pVal ^ (k ^ 2 + k)) * Polynomial.X ^ k) =
            Polynomial.C (pVal ^ (k + 1) * pVal ^ (k ^ 2 + k)) *
              (Polynomial.X ^ k * Polynomial.X) := by simp only [map_mul]; ring
      rw [hmulC, ← pow_add, hexp, ← pow_succ]
  rw [hsplit, hrhs]; linear_combination hsub1

private lemma poly_qTaylor_one (k : ℕ) : qTaylorPoly k = 1 := by
  induction k with
  | zero => simp [qTaylorPoly]
  | succ k ih => rw [qTaylorPoly_rec, ih, Polynomial.one_comp, mul_one, mul_one, sub_add_cancel]

private lemma ps_qTaylor_one (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1),
      PowerSeries.C (qBinom pVal k j * pVal ^ (j ^ 2)) * PowerSeries.X ^ j *
        ∏ r ∈ Finset.Icc (j + 1) k, (1 - PowerSeries.C (pVal ^ r) * PowerSeries.X) :
      PowerSeries (LaurentSeries ℚ)) = 1 := by
  let φ : Polynomial (LaurentSeries ℚ) →+* PowerSeries (LaurentSeries ℚ) :=
    Polynomial.coeToPowerSeries.ringHom
  have hC : ∀ a : LaurentSeries ℚ, φ (Polynomial.C a) = PowerSeries.C a := Polynomial.coe_C
  have hX : φ Polynomial.X = PowerSeries.X := Polynomial.coe_X
  have h := congrArg φ (poly_qTaylor_one k)
  rw [qTaylorPoly, map_one, map_sum] at h
  have hterm : ∀ j ∈ Finset.range (k + 1),
      φ (Polynomial.C (qBinom pVal k j * pVal ^ (j ^ 2)) * Polynomial.X ^ j *
          ∏ r ∈ Finset.Icc (j + 1) k, (1 - Polynomial.C (pVal ^ r) * Polynomial.X)) =
        PowerSeries.C (qBinom pVal k j * pVal ^ (j ^ 2)) * PowerSeries.X ^ j *
          ∏ r ∈ Finset.Icc (j + 1) k, (1 - PowerSeries.C (pVal ^ r) * PowerSeries.X) := by
    intro j _
    rw [map_mul, map_mul, map_pow, map_prod, hC, hX]
    congr 1
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [map_sub, map_one, map_mul, hC, hX]
  rwa [Finset.sum_congr rfl hterm] at h

private noncomputable def hPS : PowerSeries (LaurentSeries ℚ) :=
  PowerSeries.mk fun n ↦ pVal ^ n / pPoch n

private noncomputable def ePS : PowerSeries (LaurentSeries ℚ) :=
  PowerSeries.mk fun m ↦ (-1 : LaurentSeries ℚ) ^ m * pVal ^ ((m + 1).choose 2) / pPoch m

private lemma hPS_func_eq :
    (1 - PowerSeries.C pVal * PowerSeries.X) * hPS = PowerSeries.rescale pVal hPS := by
  ext1 n; rw [PowerSeries.coeff_rescale]
  cases n with
  | zero => simp [hPS]
  | succ m =>
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, hPS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, pPoch_succ m]
    field_simp [pPoch_ne_zero m, one_sub_pVal_pow_ne_zero (show 1 ≤ m + 1 by omega)]; ring

private lemma ePS_func_eq :
    (1 - PowerSeries.C pVal * PowerSeries.X) * PowerSeries.rescale pVal ePS = ePS := by
  ext1 n; cases n with
  | zero =>
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul,
      mul_zero, sub_zero, PowerSeries.coeff_rescale, pow_zero, one_mul]
  | succ m =>
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, ePS,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk, pPoch_succ m]
    have hchoose : (m + 2).choose 2 = (m + 1).choose 2 + (m + 1) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
    have hne1 : pPoch m ≠ 0 := pPoch_ne_zero m
    have hne2 : 1 - pVal ^ (m + 1) ≠ 0 := one_sub_pVal_pow_ne_zero (by omega)
    apply mul_right_cancel₀ (mul_ne_zero hne1 hne2)
    rw [sub_mul, mul_assoc (pVal ^ (m + 1)), div_mul_cancel₀ _ (mul_ne_zero hne1 hne2),
      mul_assoc pVal, mul_assoc (pVal ^ m), ← mul_assoc (_ / pPoch m), div_mul_cancel₀ _ hne1,
      pow_succ (-1 : LaurentSeries ℚ) m, hchoose, pow_add]
    ring

private lemma ePS_mul_hPS : ePS * hPS = 1 := by
  have heigen : PowerSeries.rescale pVal (ePS * hPS) = ePS * hPS := by
    calc
      PowerSeries.rescale pVal (ePS * hPS)
          = PowerSeries.rescale pVal ePS * PowerSeries.rescale pVal hPS := map_mul _ _ _
      _ = PowerSeries.rescale pVal ePS * ((1 - PowerSeries.C pVal * PowerSeries.X) * hPS) := by
          rw [hPS_func_eq]
      _ = ((1 - PowerSeries.C pVal * PowerSeries.X) * PowerSeries.rescale pVal ePS) * hPS := by
          ring
      _ = ePS * hPS := by rw [ePS_func_eq]
  ext1 n; cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, ePS, hPS]
  | succ m =>
    have hmul : (1 - pVal ^ (m + 1)) * (ePS * hPS).coeff (m + 1) = 0 := by
      have : pVal ^ (m + 1) * (ePS * hPS).coeff (m + 1) = (ePS * hPS).coeff (m + 1) := by
        have h1 := congrArg (PowerSeries.coeff (m + 1)) heigen
        rwa [PowerSeries.coeff_rescale] at h1
      linear_combination -this
    have h0 := (mul_eq_zero.mp hmul).resolve_left (one_sub_pVal_pow_ne_zero (by omega))
    simp [h0]

private noncomputable def prodOneSub (k : ℕ) : PowerSeries (LaurentSeries ℚ) :=
  ∏ r ∈ Finset.Icc 1 k, (1 - PowerSeries.C (pVal ^ r) * PowerSeries.X)

private lemma rescale_C_mul_X (a b : LaurentSeries ℚ) :
    PowerSeries.rescale a (PowerSeries.C b * PowerSeries.X) =
      PowerSeries.C (a * b) * PowerSeries.X := by
  ext1 n; rw [PowerSeries.coeff_rescale]
  cases n with | zero => simp | succ m => cases m with | zero => simp [mul_comm] | succ m => simp

private lemma prodOneSub_mul_hPS (k : ℕ) :
    prodOneSub k * hPS = PowerSeries.rescale (pVal ^ k) hPS := by
  induction k with
  | zero => simp [prodOneSub]
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hstep := congrArg (PowerSeries.rescale (pVal ^ k)) hPS_func_eq
    rw [map_mul, map_sub, map_one, rescale_C_mul_X, ← pow_succ] at hstep
    have hcomp :
        PowerSeries.rescale (pVal ^ k) (PowerSeries.rescale pVal hPS) =
          PowerSeries.rescale (pVal ^ (k + 1)) hPS := by
      ext1 n; rw [PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
        ← mul_assoc, ← mul_pow, pow_succ]
    rw [hcomp] at hstep
    rw [prodOneSub, hIcc, Finset.prod_insert (by simp), ← prodOneSub, mul_assoc, ih, hstep]

private noncomputable def invProdOneSub (k : ℕ) : PowerSeries (LaurentSeries ℚ) :=
  hPS * PowerSeries.rescale (pVal ^ k) ePS

private lemma prodOneSub_mul_invProdOneSub (k : ℕ) :
    prodOneSub k * invProdOneSub k = 1 := by
  calc
    prodOneSub k * (hPS * PowerSeries.rescale (pVal ^ k) ePS)
        = (prodOneSub k * hPS) * PowerSeries.rescale (pVal ^ k) ePS := by ring
    _ = PowerSeries.rescale (pVal ^ k) hPS * PowerSeries.rescale (pVal ^ k) ePS := by
        rw [prodOneSub_mul_hPS]
    _ = PowerSeries.rescale (pVal ^ k) (hPS * ePS) := (map_mul _ _ _).symm
    _ = PowerSeries.rescale (pVal ^ k) 1 := by rw [mul_comm, ePS_mul_hPS]
    _ = 1 := map_one _

private noncomputable def tildeF (k : ℕ) : PowerSeries (LaurentSeries ℚ) :=
  PowerSeries.C (pVal ^ (k ^ 2) / pPoch k) * PowerSeries.X ^ k * invProdOneSub k

private lemma tildeF_zero : tildeF 0 = 1 := by
  simp [tildeF, invProdOneSub, mul_comm, ePS_mul_hPS]

private lemma tildeF_mul_prodOneSub (k : ℕ) :
    tildeF k * prodOneSub k = PowerSeries.C (pVal ^ (k ^ 2) / pPoch k) * PowerSeries.X ^ k := by
  rw [tildeF, mul_assoc, mul_comm (invProdOneSub k) (prodOneSub k),
    prodOneSub_mul_invProdOneSub, mul_one]

private lemma tildeF_recurrence {k : ℕ} (_hk : 1 ≤ k) :
    tildeF k =
      ∑ j ∈ Finset.Iic k,
        PowerSeries.C (pVal ^ (k ^ 2) / pPoch (k - j)) * PowerSeries.X ^ k * tildeF j := by
  have hmul :
      tildeF k * prodOneSub k =
        (∑ j ∈ Finset.Iic k,
          PowerSeries.C (pVal ^ (k ^ 2) / pPoch (k - j)) * PowerSeries.X ^ k * tildeF j) *
            prodOneSub k := by
    rw [Finset.sum_mul, tildeF_mul_prodOneSub]
    have hIic : Finset.Iic k = Finset.range (k + 1) := by
      ext j; simp only [Finset.mem_Iic, Finset.mem_range]; omega
    rw [hIic]
    have hterm : ∀ j ∈ Finset.range (k + 1),
        PowerSeries.C (pVal ^ (k ^ 2) / pPoch (k - j)) * PowerSeries.X ^ k * tildeF j *
          prodOneSub k =
        (PowerSeries.C (pVal ^ (k ^ 2) / pPoch k) * PowerSeries.X ^ k) *
          (PowerSeries.C (qBinom pVal k j * pVal ^ (j ^ 2)) * PowerSeries.X ^ j *
            ∏ r ∈ Finset.Icc (j + 1) k, (1 - PowerSeries.C (pVal ^ r) * PowerSeries.X)) := by
      intro j hj; have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hprod_split :
          prodOneSub k =
            prodOneSub j *
              ∏ r ∈ Finset.Icc (j + 1) k, (1 - PowerSeries.C (pVal ^ r) * PowerSeries.X) := by
        rw [prodOneSub, prodOneSub, ← Finset.prod_union (by
          rw [Finset.disjoint_left]; intro r hr1 hr2; rw [Finset.mem_Icc] at hr1 hr2; omega)]
        congr 1; ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hbin : pVal ^ (k ^ 2) / pPoch (k - j) * (pVal ^ (j ^ 2) / pPoch j) =
          (pVal ^ (k ^ 2) / pPoch k) * (qBinom pVal k j * pVal ^ (j ^ 2)) := by
        have hqb := qBinom_mul_pPoch k j hjk
        field_simp [pPoch_ne_zero (k - j), pPoch_ne_zero j, pPoch_ne_zero k]
        rw [← hqb]; ring
      have hmulC :
          PowerSeries.C (pVal ^ (k ^ 2) / pPoch (k - j)) * PowerSeries.X ^ k *
              (PowerSeries.C (pVal ^ (j ^ 2) / pPoch j) * PowerSeries.X ^ j) =
            PowerSeries.C (pVal ^ (k ^ 2) / pPoch (k - j) * (pVal ^ (j ^ 2) / pPoch j)) *
              PowerSeries.X ^ k * PowerSeries.X ^ j := by simp only [map_mul]; ring
      calc
        PowerSeries.C (pVal ^ (k ^ 2) / pPoch (k - j)) * PowerSeries.X ^ k * tildeF j *
            prodOneSub k
            = PowerSeries.C (pVal ^ (k ^ 2) / pPoch (k - j)) * PowerSeries.X ^ k *
                (tildeF j * prodOneSub j) *
                ∏ r ∈ Finset.Icc (j + 1) k, (1 - PowerSeries.C (pVal ^ r) * PowerSeries.X) := by
                rw [hprod_split]; ring
        _ = PowerSeries.C (pVal ^ (k ^ 2) / pPoch (k - j)) * PowerSeries.X ^ k *
              (PowerSeries.C (pVal ^ (j ^ 2) / pPoch j) * PowerSeries.X ^ j) *
              ∏ r ∈ Finset.Icc (j + 1) k, (1 - PowerSeries.C (pVal ^ r) * PowerSeries.X) := by
              rw [tildeF_mul_prodOneSub]
        _ = _ := by rw [hmulC, hbin, map_mul]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ps_qTaylor_one k, mul_one]
  have hprod_ne : prodOneSub k ≠ 0 := by
    intro h0; have hc := congrArg PowerSeries.constantCoeff h0
    have hcc : (prodOneSub k).constantCoeff = 1 := by
      rw [prodOneSub, map_prod]; exact Finset.prod_eq_one fun r _ ↦ by simp
    rw [hcc, map_zero] at hc; exact one_ne_zero hc
  exact mul_right_cancel₀ hprod_ne hmul

private lemma colPS_eq_tildeF (k : ℕ) : colPS k = tildeF k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => rw [colPS_zero, tildeF_zero]
    | succ m =>
      have hk : 1 ≤ m + 1 := Nat.succ_pos m
      have hcol := colPS_recurrence hk; have htil := tildeF_recurrence hk
      have hIic : Finset.Iic (m + 1) = insert (m + 1) (Finset.range (m + 1)) := by
        ext j; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_range]; omega
      rw [hIic, Finset.sum_insert (by simp), Nat.sub_self, pPoch_zero, div_one] at hcol htil
      have hrest :
          ∑ j ∈ Finset.range (m + 1),
            PowerSeries.C (pVal ^ ((m + 1) ^ 2) / pPoch (m + 1 - j)) *
              PowerSeries.X ^ (m + 1) * colPS j =
          ∑ j ∈ Finset.range (m + 1),
            PowerSeries.C (pVal ^ ((m + 1) ^ 2) / pPoch (m + 1 - j)) *
              PowerSeries.X ^ (m + 1) * tildeF j :=
        Finset.sum_congr rfl fun j hj ↦ by rw [ih j (Finset.mem_range.mp hj)]
      have heq1 :
          (1 - PowerSeries.C (pVal ^ ((m + 1) ^ 2)) * PowerSeries.X ^ (m + 1)) * colPS (m + 1) =
            (1 - PowerSeries.C (pVal ^ ((m + 1) ^ 2)) * PowerSeries.X ^ (m + 1)) *
              tildeF (m + 1) := by
        calc
          _ = colPS (m + 1) -
                PowerSeries.C (pVal ^ ((m + 1) ^ 2)) * PowerSeries.X ^ (m + 1) * colPS (m + 1) := by
                ring
          _ = ∑ j ∈ Finset.range (m + 1),
                PowerSeries.C (pVal ^ ((m + 1) ^ 2) / pPoch (m + 1 - j)) *
                  PowerSeries.X ^ (m + 1) * colPS j := by linear_combination hcol
          _ = ∑ j ∈ Finset.range (m + 1),
                PowerSeries.C (pVal ^ ((m + 1) ^ 2) / pPoch (m + 1 - j)) *
                  PowerSeries.X ^ (m + 1) * tildeF j := hrest
          _ = tildeF (m + 1) - PowerSeries.C (pVal ^ ((m + 1) ^ 2)) *
                PowerSeries.X ^ (m + 1) * tildeF (m + 1) := by linear_combination -htil
          _ = _ := by ring
      have hne :
          (1 - PowerSeries.C (pVal ^ ((m + 1) ^ 2)) * PowerSeries.X ^ (m + 1) :
            PowerSeries (LaurentSeries ℚ)) ≠ 0 := by
        intro h0; have hc := congrArg PowerSeries.constantCoeff h0
        simp [map_sub, map_one, map_mul, map_pow, PowerSeries.constantCoeff_X] at hc
      exact mul_left_cancel₀ hne heq1

private lemma sum_ite_range_le {R : Type*} [AddCommMonoid R] (n m : ℕ) (f : ℕ → R) :
    (∑ x ∈ Finset.range (n + 1), if m = x then f x else 0) = if m ≤ n then f m else 0 := by
  rw [Finset.sum_ite_eq]; split_ifs with h1 h2 h2
  · rfl
  · rw [Finset.mem_range] at h1; omega
  · rw [Finset.mem_range] at h1; omega
  · rfl

private lemma poly_finset_sum_coeff {ι : Type*} (t : Finset ι)
    (f : ι → Polynomial (LaurentSeries ℚ)) (k : ℕ) :
    (∑ i ∈ t, f i).coeff k = ∑ i ∈ t, (f i).coeff k := by
  simpa only [Polynomial.lcoeff_apply] using map_sum (Polynomial.lcoeff (LaurentSeries ℚ) k) f t

private lemma cauchy_qBinom_poly (s : ℕ) :
    (∏ r ∈ Finset.range s, (1 - Polynomial.C (pVal ^ r) * Polynomial.X) :
      Polynomial (LaurentSeries ℚ)) =
    ∑ k ∈ Finset.range (s + 1),
      Polynomial.C ((-1 : LaurentSeries ℚ) ^ k * qBinom pVal s k * pVal ^ (k.choose 2)) *
        Polynomial.X ^ k := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.prod_range_succ, ih]
    have hexpand :
        (∑ k ∈ Finset.range (s + 1),
            Polynomial.C ((-1 : LaurentSeries ℚ) ^ k * qBinom pVal s k * pVal ^ (k.choose 2)) *
              Polynomial.X ^ k) * (1 - Polynomial.C (pVal ^ s) * Polynomial.X) =
          (∑ k ∈ Finset.range (s + 1),
            Polynomial.C ((-1 : LaurentSeries ℚ) ^ k * qBinom pVal s k * pVal ^ (k.choose 2)) *
              Polynomial.X ^ k) -
          (∑ k ∈ Finset.range (s + 1),
            Polynomial.C ((-1 : LaurentSeries ℚ) ^ k * qBinom pVal s k *
              pVal ^ (k.choose 2 + s)) * Polynomial.X ^ (k + 1)) := by
      rw [mul_sub, mul_one, Finset.sum_mul]; congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hmulC :
          Polynomial.C ((-1 : LaurentSeries ℚ) ^ k * qBinom pVal s k * pVal ^ (k.choose 2)) *
              Polynomial.X ^ k * (Polynomial.C (pVal ^ s) * Polynomial.X) =
            Polynomial.C ((-1 : LaurentSeries ℚ) ^ k * qBinom pVal s k *
              (pVal ^ (k.choose 2) * pVal ^ s)) * (Polynomial.X ^ k * Polynomial.X) := by
        simp only [map_mul]; ring
      rw [hmulC, ← pow_add, ← pow_succ]
    rw [hexpand]; refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
    simp only [Polynomial.coeff_sub, poly_finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
    cases k with
    | zero => simp [qBinom_zero_right]
    | succ k =>
      have hinj : ∀ x ∈ Finset.range (s + 1),
          (if k + 1 = x + 1 then (-1 : LaurentSeries ℚ) ^ x * qBinom pVal s x *
            pVal ^ (x.choose 2 + s) else 0) =
          (if k = x then (-1 : LaurentSeries ℚ) ^ x * qBinom pVal s x *
            pVal ^ (x.choose 2 + s) else 0) := fun x _ ↦ by simp
      rw [sum_ite_range_le s (k + 1), Finset.sum_congr rfl hinj,
        sum_ite_range_le s k, sum_ite_range_le (s + 1) (k + 1)]
      rcases lt_or_ge s k with hsk | hks
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]
      · rw [ite_eq_left hks, ite_eq_left (Nat.succ_le_succ hks)]
        have hqb := qBinom_succ_succ_dual pVal s k
        have hc2 : (k + 1).choose 2 = k.choose 2 + k := by
          rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
        have h1 : (if k + 1 ≤ s then qBinom pVal s (k + 1) else 0) = qBinom pVal s (k + 1) := by
          split_ifs with hk1
          · rfl
          · exact (qBinom_eq_zero_of_lt pVal (by omega)).symm
        have hp : pVal ^ (s - k) * pVal ^ (k.choose 2 + k) = pVal ^ (k.choose 2 + s) := by
          rw [← pow_add]; congr 1; omega
        calc
          (if k + 1 ≤ s then
              (-1 : LaurentSeries ℚ) ^ (k + 1) * qBinom pVal s (k + 1) *
                pVal ^ (k + 1).choose 2 else 0) -
              (-1 : LaurentSeries ℚ) ^ k * qBinom pVal s k * pVal ^ (k.choose 2 + s)
              = (-1 : LaurentSeries ℚ) ^ (k + 1) *
                  ((if k + 1 ≤ s then qBinom pVal s (k + 1) else 0) * pVal ^ (k + 1).choose 2 +
                    qBinom pVal s k * pVal ^ (k.choose 2 + s)) := by
                  split_ifs <;> (rw [pow_succ]; ring)
          _ = (-1 : LaurentSeries ℚ) ^ (k + 1) *
                ((qBinom pVal s (k + 1) + pVal ^ (s - k) * qBinom pVal s k) *
                  pVal ^ (k + 1).choose 2) := by
                rw [h1, hc2, ← hp]; ring
          _ = (-1 : LaurentSeries ℚ) ^ (k + 1) * qBinom pVal (s + 1) (k + 1) *
                pVal ^ (k + 1).choose 2 := by rw [hqb]; ring

private lemma sum_colVol_inner (s : ℕ) :
    (∑ k ∈ Finset.range (s + 1), (pVal ^ (k * s) / pPoch k) * ePS.coeff (s - k)) =
      if s = 0 then 1 else 0 := by
  have hcoeff : ∀ k ∈ Finset.range (s + 1),
      (pVal ^ (k * s) / pPoch k) * ePS.coeff (s - k) =
        ((-1 : LaurentSeries ℚ) ^ s * pVal ^ ((s + 1).choose 2) / pPoch s) *
          ((-1 : LaurentSeries ℚ) ^ k * qBinom pVal s k * pVal ^ (k.choose 2)) := by
    intro k hk; have hks : k ≤ s := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [ePS, PowerSeries.coeff_mk]
    have hexp : k * s + (s - k + 1).choose 2 = (s + 1).choose 2 + k.choose 2 := by
      have h1 := two_mul_choose_two_add s; have h2 := two_mul_choose_two_add (s - k)
      have h3 := two_mul_choose_two_add k
      have hc1 : (s + 1).choose 2 = s.choose 2 + s := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
      have hc2 : (s - k + 1).choose 2 = (s - k).choose 2 + (s - k) := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
      zify [hks] at *; nlinarith
    have hsign : (-1 : LaurentSeries ℚ) ^ (s - k) =
        (-1 : LaurentSeries ℚ) ^ s * (-1 : LaurentSeries ℚ) ^ k := by
      have h2k : (-1 : LaurentSeries ℚ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
      calc
        (-1 : LaurentSeries ℚ) ^ (s - k)
            = (-1 : LaurentSeries ℚ) ^ (s - k) * (-1 : LaurentSeries ℚ) ^ (2 * k) := by
              rw [h2k, mul_one]
        _ = (-1 : LaurentSeries ℚ) ^ (s - k + (k + k)) := by rw [← pow_add, two_mul]
        _ = (-1 : LaurentSeries ℚ) ^ (s + k) := by rw [show s - k + (k + k) = s + k by omega]
        _ = (-1 : LaurentSeries ℚ) ^ s * (-1 : LaurentSeries ℚ) ^ k := pow_add _ _ _
    have hqb := qBinom_mul_pPoch s k hks
    have hp : pVal ^ (k * s) * pVal ^ ((s - k + 1).choose 2) =
        pVal ^ ((s + 1).choose 2) * pVal ^ (k.choose 2) := by
      rw [← pow_add, hexp, pow_add]
    rw [div_mul_div_comm, div_mul_eq_mul_div,
      div_eq_div_iff (mul_ne_zero (pPoch_ne_zero k) (pPoch_ne_zero (s - k))) (pPoch_ne_zero s),
      ← hqb, hsign]
    linear_combination
      (-1 : LaurentSeries ℚ) ^ s * (-1 : LaurentSeries ℚ) ^ k * qBinom pVal s k *
        (pPoch k * pPoch (s - k)) * hp
  rw [Finset.sum_congr rfl hcoeff, ← Finset.mul_sum]
  have heval := congrArg (Polynomial.evalRingHom (1 : LaurentSeries ℚ)) (cauchy_qBinom_poly s)
  simp only [map_prod, map_sub, map_one, map_mul, map_sum, map_pow,
    Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X, one_pow, mul_one] at heval
  rw [← heval]
  cases s with
  | zero => simp
  | succ m =>
    have h0 : (∏ r ∈ Finset.range (m + 1), (1 - pVal ^ r)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos m)) (by simp)
    rw [h0, mul_zero]; simp

private lemma sum_colVol_reindex (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      (pVal ^ (k ^ 2) / pPoch k) *
        ∑ a ∈ Finset.range (n - k + 1),
          hPS.coeff a * (pVal ^ (k * (n - k - a)) * ePS.coeff (n - k - a))) =
    ∑ a ∈ Finset.range (n + 1),
      hPS.coeff a *
        ∑ k ∈ Finset.range (n - a + 1),
          (pVal ^ (k * (n - a)) / pPoch k) * ePS.coeff (n - a - k) := by
  let g : ℕ → ℕ → ℕ → LaurentSeries ℚ := fun a k s ↦
    hPS.coeff a * ((pVal ^ (k * s) / pPoch k) * ePS.coeff (s - k))
  have hL :
      (∑ k ∈ Finset.range (n + 1),
        (pVal ^ (k ^ 2) / pPoch k) *
          ∑ a ∈ Finset.range (n - k + 1),
            hPS.coeff a * (pVal ^ (k * (n - k - a)) * ePS.coeff (n - k - a))) =
      ∑ p ∈ (Finset.range (n + 1)).sigma (fun k ↦ Finset.range (n - k + 1)),
        g p.2 p.1 (n - p.2) := by
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_; rw [Finset.mem_range] at ha
    have hexp : k ^ 2 + k * (n - k - a) = k * (n - a) := by
      calc
        k ^ 2 + k * (n - k - a) = k * k + k * (n - a - k) := by rw [sq, Nat.sub_right_comm]
        _ = k * (k + (n - a - k)) := by rw [mul_add]
        _ = k * (n - a) := by rw [Nat.add_sub_of_le (by omega)]
    dsimp only [g]; rw [← Nat.sub_right_comm n a k]
    calc
      pVal ^ (k ^ 2) / pPoch k *
          (hPS.coeff a * (pVal ^ (k * (n - a - k)) * ePS.coeff (n - a - k)))
          = hPS.coeff a * ((pVal ^ (k ^ 2) * pVal ^ (k * (n - a - k))) / pPoch k *
              ePS.coeff (n - a - k)) := by ring
      _ = hPS.coeff a * (pVal ^ (k * (n - a)) / pPoch k * ePS.coeff (n - a - k)) := by
          rw [← pow_add, ← Nat.sub_right_comm, hexp]
  have hR :
      (∑ a ∈ Finset.range (n + 1),
        hPS.coeff a *
          ∑ k ∈ Finset.range (n - a + 1),
            (pVal ^ (k * (n - a)) / pPoch k) * ePS.coeff (n - a - k)) =
      ∑ p ∈ (Finset.range (n + 1)).sigma (fun a ↦ Finset.range (n - a + 1)),
        g p.1 p.2 (n - p.1) := by
    rw [Finset.sum_sigma]; exact Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
  rw [hL, hR]
  refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1⟩) (fun q ↦ ⟨q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, a⟩ hp
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp ⊢
    dsimp only at hp ⊢; omega
  · rintro ⟨a, k⟩ hq
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hq ⊢
    dsimp only at hq ⊢; omega
  · rintro ⟨k, a⟩ _; rfl
  · rintro ⟨a, k⟩ _; rfl
  · rintro ⟨k, a⟩ _; rfl

/-- **Euler--Durfee identity**: summing the column-stratified partition weights over
$k \in \{0, \dots, n\}$ yields $\frac{p^n}{(p)_n}$ in `LaurentSeries ℚ`. -/
theorem sum_colVol_eq_pVal_div_pPoch (n : ℕ) :
    ∑ k ∈ Finset.Iic n, colVol n k = pVal ^ n / pPoch n := by
  have hcol : ∀ k ∈ Finset.Iic n,
      colVol n k =
        (pVal ^ (k ^ 2) / pPoch k) *
          ∑ a ∈ Finset.range (n - k + 1),
            hPS.coeff a * (pVal ^ (k * (n - k - a)) * ePS.coeff (n - k - a)) := by
    intro k hk; rw [Finset.mem_Iic] at hk
    have h1 : colVol n k = (colPS k).coeff n := by rw [colPS, PowerSeries.coeff_mk]
    rw [h1, colPS_eq_tildeF k, tildeF, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul', ite_eq_left hk, invProdOneSub, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [PowerSeries.coeff_rescale, ← pow_mul]
  rw [Finset.sum_congr rfl hcol]
  have hIic : Finset.Iic n = Finset.range (n + 1) := by
    ext k; simp only [Finset.mem_Iic, Finset.mem_range]; omega
  rw [hIic, sum_colVol_reindex]
  have hsub : ∀ a ∈ Finset.range (n + 1),
      hPS.coeff a *
          ∑ k ∈ Finset.range (n - a + 1),
            (pVal ^ (k * (n - a)) / pPoch k) * ePS.coeff (n - a - k) =
        if a = n then hPS.coeff n else 0 := fun a ha ↦ by
    rw [Finset.mem_range] at ha; rw [sum_colVol_inner (n - a)]
    split_ifs with hna han <;> [ (subst han; simp); omega; omega; simp ]
  rw [Finset.sum_congr rfl hsub, Finset.sum_ite_eq']
  simp [hPS, PowerSeries.coeff_mk]

end EulerDurfee

end Quiver
