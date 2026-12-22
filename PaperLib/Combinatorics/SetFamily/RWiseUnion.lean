module

public import PaperLib.Combinatorics.SetFamily.CrossUnion
public import PaperLib.Combinatorics.SetFamily.LovaszShadow
public import PaperLib.Combinatorics.SetFamily.Wilson

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shadow Invariance and Frankl's `r`-Wise Union Theorem

This module builds on `PaperLib.Combinatorics.SetFamily.CrossUnion`,
`PaperLib.Combinatorics.SetFamily.LovaszShadow`, and
`PaperLib.Combinatorics.SetFamily.Wilson` to establish:

1. **Shadow invariance of cross-union and bounded-union families**: replacing any coordinate family
   `ℱ i₀` by its `m`-th iterated lower shadow `∂^[m] (ℱ i₀)` preserves both
   `Finset.IsCrossUnion` and `Finset.IsUnionBounded q` (as well as nonemptiness whenever every
   member of `ℱ i₀` has cardinality at least `m`).
2. **Frankl's `r`-Wise Union Theorem (1976, 1987)**: for `1 ≤ k`, `2 ≤ r`, and
   `Fintype.card α ≤ r * k`, every `k`-uniform `r`-wise union family `ℱ : Finset (Finset α)` obeys
   `#ℱ ≤ (Fintype.card α - 1).choose k`, proved uniformly by Katona's circle inequality paired
   with Lovász's iterated shadow theorem.
3. **Exact `r`-wise union equality rigidity**: assuming `1 ≤ Fintype.card α` and excluding only
   the balanced binary case `r = 2 ∧ Fintype.card α = 2 * k`, equality
   `#ℱ = (Fintype.card α - 1).choose k` holds iff `ℱ = avoidStarFamily x₀ k` for some `x₀ : α`,
   via Lovász–Kruskal–Katona rigidity (`k ∤ n`), Wilson–EKR rigidity (`k ∣ n, q ≥ 3`), and a
   complement Johnson-walk argument (`n = 2 * k, r ≥ 3`).
4. **Non-vacuity and sharpness witnesses**: `[Nontrivial]` witnesses demonstrating attainment at
   `r = 3, k = 2, n = 5`, the non-star tie on `Fin 4` at `r = 2, n = 4 = 2 * 2`, and failure of
   the bound when `n = r * k + 1`.

## Main declarations

- `Finset.IsCrossUnion.shadow_at`, `Finset.IsUnionBounded.shadow_at`,
  `Finset.IsCrossUnion.shadow_head`, `Finset.Nonempty.shadow_iterate_of_le`: iterated-shadow
  invariance for cross-union and bounded-union tuples and nonemptiness preservation.
- `Finset.card_le_choose_sub_one_of_isRWiseUnion`: Frankl's `r`-wise union upper bound
  `#ℱ ≤ (Fintype.card α - 1).choose k` (`1 ≤ k`, `2 ≤ r`, `Fintype.card α ≤ r * k`).
- `Finset.card_eq_choose_sub_one_iff_exists_avoidStarFamily`,
  `Finset.exists_avoidStarFamily_of_sized_isRWiseUnion_card_eq`: exact avoiding-star equality
  rigidity for `¬ (r = 2 ∧ Fintype.card α = 2 * k)`.
- `Finset.exists_rWiseUnion_witnesses_fin_five`: `[Nontrivial]` attainment and sharpness
  witnesses.

## References

* Stijn Cambie, Jaehoon Kim, Hong Liu, Tuan Tran, *A proof of Frankl's conjecture on cross-union
  families*, arXiv:2202.10365 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped FinsetFamily Nat

namespace Finset

/-! ### 1. Iterated-shadow invariance for cross-union and bounded-union families -/

section ShadowCrossUnion

private lemma exists_superset_of_mem_shadow_iterate {α : Type*} [DecidableEq α]
    {𝒜 : Finset (Finset α)} {m : ℕ} {B : Finset α} (hB : B ∈ (∂)^[m] 𝒜) :
    ∃ A ∈ 𝒜, B ⊆ A := by
  obtain ⟨A, hA, hBA, _⟩ := mem_shadow_iterate_iff_exists_sdiff.mp hB
  exact ⟨A, hA, hBA⟩

/-- If every member of `𝒜` has cardinality at least `m` and `𝒜` is nonempty, then `(∂)^[m] 𝒜`
is also nonempty. -/
theorem Nonempty.shadow_iterate_of_le {α : Type*} [DecidableEq α] {𝒜 : Finset (Finset α)}
    (hne : 𝒜.Nonempty) {m : ℕ} (hm : ∀ A ∈ 𝒜, m ≤ #A) : ((∂)^[m] 𝒜).Nonempty := by
  obtain ⟨A, hA⟩ := hne
  obtain ⟨B, hBA, hBcard⟩ := exists_subset_card_eq (Nat.sub_le #A m)
  refine ⟨B, mem_shadow_iterate_iff_exists_sdiff.mpr ⟨A, hA, hBA, ?_⟩⟩
  rw [card_sdiff_of_subset hBA, hBcard]
  have hmA := hm A hA
  omega

/-- Replacing coordinate `i₀` in a cross-union tuple `ℱ` by its `m`-th iterated shadow
`∂^[m] (ℱ i₀)` preserves `Finset.IsCrossUnion`. -/
theorem IsCrossUnion.shadow_at {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    {ℱ : ι → Finset (Finset α)} (hcu : IsCrossUnion ℱ) (i₀ : ι) (m : ℕ) :
    IsCrossUnion (Function.update ℱ i₀ ((∂)^[m] (ℱ i₀))) := by
  intro F hF
  have hFi₀ : F i₀ ∈ (∂)^[m] (ℱ i₀) := by simpa using hF i₀
  obtain ⟨A, hA, hFA⟩ := exists_superset_of_mem_shadow_iterate hFi₀
  let G : ι → Finset α := Function.update F i₀ A
  have hG : ∀ i, G i ∈ ℱ i := fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; simp [G, hA]
    · have := hF i
      simpa [G, hi] using this
  obtain ⟨x, hx⟩ := hcu G hG
  refine ⟨x, fun i ↦ ?_⟩
  by_cases hi : i = i₀
  · subst hi
    exact fun hxF ↦ hx i (by simpa [G] using hFA hxF)
  · simpa [G, hi] using hx i

/-- Replacing coordinate `i₀` in a bounded-union tuple `ℱ` by `∂^[m] (ℱ i₀)` preserves
`Finset.IsUnionBounded q`. -/
theorem IsUnionBounded.shadow_at {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    {q : ℕ} {ℱ : ι → Finset (Finset α)} (hub : IsUnionBounded q ℱ) (i₀ : ι) (m : ℕ) :
    IsUnionBounded q (Function.update ℱ i₀ ((∂)^[m] (ℱ i₀))) := by
  intro F hF
  have hFi₀ : F i₀ ∈ (∂)^[m] (ℱ i₀) := by simpa using hF i₀
  obtain ⟨A, hA, hFA⟩ := exists_superset_of_mem_shadow_iterate hFi₀
  let G : ι → Finset α := Function.update F i₀ A
  have hG : ∀ i, G i ∈ ℱ i := fun i ↦ by
    by_cases hi : i = i₀
    · subst hi; simp [G, hA]
    · simpa [G, hi] using hF i
  have hsub : univ.biUnion F ⊆ univ.biUnion G := by
    intro x hx
    obtain ⟨i, _, hxi⟩ := mem_biUnion.mp hx
    refine mem_biUnion.mpr ⟨i, mem_univ i, ?_⟩
    by_cases hi : i = i₀
    · subst hi; simpa [G] using hFA hxi
    · simpa [G, hi] using hxi
  exact (card_le_card hsub).trans (hub G hG)

/-- Head-`0` specialization of `Finset.IsCrossUnion.shadow_at` on `Fin (s + 1)`. -/
theorem IsCrossUnion.shadow_head {α : Type*} [DecidableEq α] {s : ℕ}
    {ℱ : Fin (s + 1) → Finset (Finset α)} (hcu : IsCrossUnion ℱ) (m : ℕ) :
    IsCrossUnion (fun i : Fin (s + 1) ↦ if i = 0 then (∂)^[m] (ℱ 0) else ℱ i) := by
  convert hcu.shadow_at 0 m using 1
  ext i
  by_cases hi : i = 0 <;> simp [hi]

end ShadowCrossUnion

/-! ### 2. Frankl's `r`-wise union theorem and equality rigidity -/

section RWiseUnionTheorem

private lemma choose_pred_div_choose_eq {n m : ℕ} (hn : 1 ≤ n) (hmn : m ≤ n) :
    ((n - 1).choose m : ℝ) / (n.choose m : ℝ) = ((n - m : ℕ) : ℝ) / (n : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hch_pos : (0 : ℝ) < (n.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hmn
  rcases m with _ | m'
  · simp [hnpos.ne']
  · have hm1 : m' + 1 ≤ n := hmn
    have hsucc : (n.choose (m' + 1) : ℝ) * ((m' : ℝ) + 1) =
        (n.choose m' : ℝ) * ((n : ℝ) - m') := by
      have hNat := Nat.choose_succ_right_eq n m'
      have hm_le : m' ≤ n := by omega
      have hcast := congrArg (Nat.cast (R := ℝ)) hNat
      push_cast [hm_le] at hcast
      exact hcast
    have hsucc_pred : ((n - 1).choose (m' + 1) : ℝ) * ((m' : ℝ) + 1) =
        ((n - 1).choose m' : ℝ) * (((n - 1 : ℕ) : ℝ) - m') := by
      have hNat := Nat.choose_succ_right_eq (n - 1) m'
      have hm_le : m' ≤ n - 1 := by omega
      have hcast := congrArg (Nat.cast (R := ℝ)) hNat
      push_cast [hm_le] at hcast
      exact hcast
    have habs : ((m' : ℝ) + 1) * (n.choose (m' + 1) : ℝ) =
        (n : ℝ) * ((n - 1).choose m' : ℝ) := by
      have hNat := Nat.add_one_mul_choose_eq (n - 1) m'
      rw [Nat.sub_add_cancel hn, Nat.mul_comm] at hNat
      have hcast := congrArg (Nat.cast (R := ℝ)) hNat
      push_cast at hcast
      linarith
    have hm_pos : (0 : ℝ) < (m' : ℝ) + 1 := by positivity
    rw [div_eq_div_iff hch_pos.ne' hnpos.ne']
    have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by exact_mod_cast (rfl : n - 1 = n - 1)
    have hnm_cast : ((n - (m' + 1) : ℕ) : ℝ) = (n : ℝ) - (m' : ℝ) - 1 := by
      rw [Nat.cast_sub hm1]; push_cast; ring
    have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn, Nat.cast_one]
    rw [hn1_cast] at hsucc_pred
    rw [hnm_cast]
    apply mul_left_cancel₀ hm_pos.ne'
    calc ((m' : ℝ) + 1) * (((n - 1).choose (m' + 1) : ℝ) * (n : ℝ))
        = (n : ℝ) * (((n - 1).choose (m' + 1) : ℝ) * ((m' : ℝ) + 1)) := by ring
      _ = (n : ℝ) * (((n - 1).choose m' : ℝ) * ((n : ℝ) - 1 - m')) := by rw [hsucc_pred]
      _ = ((n : ℝ) * ((n - 1).choose m' : ℝ)) * ((n : ℝ) - m' - 1) := by ring
      _ = (((m' : ℝ) + 1) * (n.choose (m' + 1) : ℝ)) * ((n : ℝ) - m' - 1) := by rw [habs]
      _ = ((m' : ℝ) + 1) * (((n : ℝ) - m' - 1) * (n.choose (m' + 1) : ℝ)) := by ring

private lemma choose_pred_div_identity {n k ℓ q : ℕ} (hkn : k < n)
    (hℓk : ℓ ≤ k) (hq1 : 1 ≤ q) (hn_eq : (q - 1) * k + ℓ = n) :
    ((n - 1).choose ℓ : ℝ) / (n.choose ℓ : ℝ) +
      ((q - 1 : ℕ) : ℝ) * (((n - 1).choose k : ℝ) / (n.choose k : ℝ)) =
      ((q - 1 : ℕ) : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hℓn : ℓ ≤ n := hℓk.trans hkn.le
  rw [choose_pred_div_choose_eq hn1 hℓn, choose_pred_div_choose_eq hn1 hkn.le]
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  rw [mul_div_assoc', ← add_div, div_eq_iff hnpos.ne']
  have hid : (n - ℓ) + (q - 1) * (n - k) = (q - 1) * n := by
    zify [hℓn, hkn.le, hq1] at hn_eq ⊢
    nlinarith
  exact_mod_cast hid

private lemma sum_update_shadow_katona {α : Type*} [Fintype α] [DecidableEq α] {q k ℓ : ℕ}
    (hℓk : ℓ ≤ k) (hq2 : 2 ≤ q) (hn_eq : (q - 1) * k + ℓ = Fintype.card α)
    {ℱ : Finset (Finset α)} (hsz : (ℱ : Set (Finset α)).Sized k)
    (hru : IsRWiseUnion q ℱ) :
    (#((∂)^[k - ℓ] ℱ) : ℝ) / ((Fintype.card α).choose ℓ : ℝ) +
      ((q - 1 : ℕ) : ℝ) * ((#ℱ : ℝ) / ((Fintype.card α).choose k : ℝ)) ≤
      ((q - 1 : ℕ) : ℝ) := by
  set n := Fintype.card α
  let i₀ : Fin q := ⟨0, by omega⟩
  let kfun : Fin q → ℕ := fun i ↦ if i = i₀ then ℓ else k
  let 𝒢 : Fin q → Finset (Finset α) := Function.update (fun _ : Fin q ↦ ℱ) i₀ ((∂)^[k - ℓ] ℱ)
  have hsum_k : ∑ i : Fin q, kfun i = n := by
    rw [← add_sum_erase univ kfun (mem_univ i₀)]
    have h0 : kfun i₀ = ℓ := by simp [kfun]
    have hrest : ∑ i ∈ univ.erase i₀, kfun i = (q - 1) * k := by
      have hcon : ∀ i ∈ univ.erase i₀, kfun i = k := fun i hi ↦ by
        simp [kfun, ne_of_mem_erase hi]
      rw [sum_congr rfl hcon, sum_const, card_erase_of_mem (mem_univ i₀), card_univ,
        Fintype.card_fin, smul_eq_mul]
    rw [h0, hrest, add_comm]
    exact hn_eq
  have hsz_𝒢 : ∀ i : Fin q, (𝒢 i : Set (Finset α)).Sized (kfun i) := fun i ↦ by
    by_cases hi : i = i₀
    · subst hi
      have hsub : k - (k - ℓ) = ℓ := by omega
      simpa [𝒢, kfun, hsub] using hsz.shadow_iterate (k := k - ℓ)
    · simpa [𝒢, kfun, hi] using hsz
  have hcu_𝒢 : IsCrossUnion 𝒢 := IsCrossUnion.shadow_at hru i₀ (k - ℓ)
  have hkat := sum_card_div_choose_le_of_isCrossUnion hsum_k.ge hsz_𝒢 hcu_𝒢
  have hsum_eq : ∑ i : Fin q, (#(𝒢 i) : ℝ) / (n.choose (kfun i) : ℝ) =
      (#((∂)^[k - ℓ] ℱ) : ℝ) / (n.choose ℓ : ℝ) +
        ((q - 1 : ℕ) : ℝ) * ((#ℱ : ℝ) / (n.choose k : ℝ)) := by
    rw [← add_sum_erase univ (fun i : Fin q ↦ (#(𝒢 i) : ℝ) / (n.choose (kfun i) : ℝ))
      (mem_univ i₀)]
    have h0 : (#(𝒢 i₀) : ℝ) / (n.choose (kfun i₀) : ℝ) =
        (#((∂)^[k - ℓ] ℱ) : ℝ) / (n.choose ℓ : ℝ) := by
      simp [𝒢, kfun]
    have hrest : ∑ i ∈ univ.erase i₀, (#(𝒢 i) : ℝ) / (n.choose (kfun i) : ℝ) =
        ((q - 1 : ℕ) : ℝ) * ((#ℱ : ℝ) / (n.choose k : ℝ)) := by
      have hcon : ∀ i ∈ univ.erase i₀,
          (#(𝒢 i) : ℝ) / (n.choose (kfun i) : ℝ) = (#ℱ : ℝ) / (n.choose k : ℝ) := fun i hi ↦ by
        simp [𝒢, kfun, ne_of_mem_erase hi]
      rw [sum_congr rfl hcon, sum_const, card_erase_of_mem (mem_univ i₀), card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [h0, hrest]
  rw [hsum_eq, Fintype.card_fin] at hkat
  exact hkat

/-- **Frankl's `r`-Wise Union Theorem (Upper Bound)**: for `1 ≤ k`, `2 ≤ r`, and
`Fintype.card α ≤ r * k`, every `k`-uniform `r`-wise union family `ℱ : Finset (Finset α)`
satisfies `#ℱ ≤ (Fintype.card α - 1).choose k`. -/
theorem card_le_choose_sub_one_of_isRWiseUnion {α : Type*} [Fintype α] {r k : ℕ}
    (hk : 1 ≤ k) (hr : 2 ≤ r) (hn : Fintype.card α ≤ r * k) {ℱ : Finset (Finset α)}
    (hsz : (ℱ : Set (Finset α)).Sized k) (hru : IsRWiseUnion r ℱ) :
    #ℱ ≤ (Fintype.card α - 1).choose k := by
  classical
  set n := Fintype.card α
  rcases lt_trichotomy n k with hlt | heq | hgt
  · have hℱ_empty : ℱ = ∅ := eq_empty_iff_forall_notMem.mpr fun A hA ↦ by
      have := (hsz hA).symm.trans_le A.card_le_univ
      omega
    rw [hℱ_empty, card_empty]
    exact Nat.zero_le _
  · have hℱ_empty : ℱ = ∅ := eq_empty_iff_forall_notMem.mpr fun A hA ↦ by
      have hA_univ : A = univ := eq_univ_of_card A ((hsz hA).trans heq.symm)
      obtain ⟨x, hx⟩ := hru (fun _ ↦ A) (fun _ ↦ hA)
      exact hx ⟨0, by omega⟩ (hA_univ ▸ mem_univ x)
    rw [hℱ_empty, card_empty]
    exact Nat.zero_le _
  · let q : ℕ := (n - 1) / k + 1
    let ℓ : ℕ := (n - 1) % k + 1
    have hq2 : 2 ≤ q := by
      have hdiv : 1 ≤ (n - 1) / k := Nat.div_pos (by omega) hk
      omega
    have hℓ1 : 1 ≤ ℓ := by omega
    have hℓk : ℓ ≤ k := by
      have := Nat.mod_lt (n - 1) hk
      omega
    have hn_eq : (q - 1) * k + ℓ = n := by
      have hqsub : q - 1 = (n - 1) / k := Nat.add_sub_cancel _ 1
      have hdiv : (q - 1) * k + (n - 1) % k = n - 1 := by
        rw [hqsub, Nat.mul_comm]
        exact Nat.div_add_mod (n - 1) k
      omega
    have hqr : q ≤ r := by
      by_contra! hgt_qr
      have hle_qr : r ≤ q - 1 := by omega
      have : r * k < n := by
        calc r * k ≤ (q - 1) * k := Nat.mul_le_mul_right k hle_qr
          _ < (q - 1) * k + ℓ := Nat.lt_add_of_pos_right hℓ1
          _ = n := hn_eq
      omega
    have hru_q : IsRWiseUnion q ℱ := hru.mono_left (by omega) hqr
    by_contra! hℱ_gt
    have hℱ_ge : ((n - 1).choose k : ℝ) ≤ (#ℱ : ℝ) := by exact_mod_cast hℱ_gt.le
    rw [← Ring.choose_natCast (n - 1) k] at hℱ_ge
    have hlov := choose_sub_le_card_shadow_iterate (r := k) (k := k - ℓ) (by omega)
      (by exact_mod_cast (by omega : k ≤ n - 1)) hsz hℱ_ge
    rw [show k - (k - ℓ) = ℓ by omega, Ring.choose_natCast] at hlov
    have hkat := sum_update_shadow_katona hℓk hq2 hn_eq hsz hru_q
    have hch_ℓ_pos : (0 : ℝ) < (n.choose ℓ : ℝ) := by
      exact_mod_cast Nat.choose_pos (hℓk.trans hgt.le)
    have hch_k_pos : (0 : ℝ) < (n.choose k : ℝ) := by
      exact_mod_cast Nat.choose_pos hgt.le
    have h1 : ((n - 1).choose ℓ : ℝ) / (n.choose ℓ : ℝ) ≤
        (#((∂)^[k - ℓ] ℱ) : ℝ) / (n.choose ℓ : ℝ) :=
      div_le_div_of_nonneg_right hlov hch_ℓ_pos.le
    have h2 : (((n - 1).choose k : ℝ) / (n.choose k : ℝ)) < (#ℱ : ℝ) / (n.choose k : ℝ) :=
      div_lt_div_of_pos_right (by exact_mod_cast hℱ_gt) hch_k_pos
    have hq1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - 1)
    have h3 : ((q - 1 : ℕ) : ℝ) * (((n - 1).choose k : ℝ) / (n.choose k : ℝ)) <
        ((q - 1 : ℕ) : ℝ) * ((#ℱ : ℝ) / (n.choose k : ℝ)) :=
      mul_lt_mul_of_pos_left h2 hq1_pos
    have hid := choose_pred_div_identity hgt hℓk (by omega : 1 ≤ q) hn_eq
    linarith

private lemma exists_partition_with_two_of_mul {α : Type*} [Fintype α] [DecidableEq α]
    {s k : ℕ} (hs : 2 ≤ s) (hn : Fintype.card α = (s + 1) * k) {A B : Finset α}
    (hAk : #A = k) (hBk : #B = k) (hdisj : Disjoint A B) :
    ∃ P : Fin (s + 1) → Finset α, P 0 = A ∧ P 1 = B ∧ (∀ i, #(P i) = k) ∧
      univ.biUnion P = univ := by
  have hsuff : ∀ (m : ℕ) (S : Finset α), #S = m * k →
      ∃ Q : Fin m → Finset α, (∀ j, #(Q j) = k) ∧ univ.biUnion Q = S := by
    intro m
    induction m with
    | zero =>
      intro S hS
      refine ⟨fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, ?_⟩
      have hS0 : S = ∅ := card_eq_zero.mp (by simpa using hS)
      simp [hS0]
    | succ m ih =>
      intro S hS
      obtain ⟨T, hTS, hTk⟩ := exists_subset_card_eq
        (show k ≤ #S by rw [hS]; exact Nat.le_mul_of_pos_left k (Nat.succ_pos m))
      have hST_card : #(S \ T) = m * k := by
        rw [card_sdiff_of_subset hTS, hS, hTk, Nat.succ_mul, Nat.add_sub_cancel]
      obtain ⟨Q, hQk, hQcov⟩ := ih (S \ T) hST_card
      refine ⟨Fin.cons T Q, fun j ↦ ?_, ?_⟩
      · induction j using Fin.induction with
        | zero => simp [hTk]
        | succ j' => simpa using hQk j'
      · ext x
        simp only [mem_biUnion, mem_univ, true_and]
        constructor
        · rintro ⟨j, hj⟩
          induction j using Fin.induction with
          | zero => exact hTS hj
          | succ j' =>
            have hxST : x ∈ S \ T := hQcov ▸ mem_biUnion.mpr ⟨j', mem_univ j', by simpa using hj⟩
            exact (mem_sdiff.mp hxST).1
        · intro hxS
          by_cases hxT : x ∈ T
          · exact ⟨0, by simpa using hxT⟩
          · have hxST : x ∈ univ.biUnion Q := hQcov ▸ mem_sdiff.mpr ⟨hxS, hxT⟩
            obtain ⟨j', _, hj'⟩ := mem_biUnion.mp hxST
            exact ⟨j'.succ, by simpa using hj'⟩
  have hrest_card : #(univ \ (A ∪ B)) = (s - 1) * k := by
    have hmul_s : (s + 1) * k = (s - 1) * k + 2 * k := by
      have : s + 1 = (s - 1) + 2 := by omega
      rw [this, Nat.add_mul]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, card_union_of_disjoint hdisj,
      hAk, hBk, hn, hmul_s]
    omega
  obtain ⟨Q, hQk, hQcov⟩ := hsuff (s - 1) (univ \ (A ∪ B)) hrest_card
  let P : Fin (s + 1) → Finset α := fun i ↦
    if h0 : i.val = 0 then A
    else if h1 : i.val = 1 then B
    else Q ⟨i.val - 2, by omega⟩
  have h1lt : 1 < s + 1 := by omega
  have h1val : (1 : Fin (s + 1)).val = 1 := Nat.mod_eq_of_lt h1lt
  have hP0 : P 0 = A := by simp [P]
  have hP1 : P 1 = B := by
    have h10 : (1 : Fin (s + 1)).val ≠ 0 := by rw [h1val]; omega
    dsimp only [P]
    split
    · exact (h10 ‹_›).elim
    · rfl
  refine ⟨P, hP0, hP1, fun i ↦ ?_, ?_⟩
  · dsimp only [P]
    split_ifs <;> simp [hAk, hBk, hQk]
  · refine eq_univ_of_forall fun x ↦ mem_biUnion.mpr ?_
    by_cases hxA : x ∈ A
    · exact ⟨0, mem_univ 0, hP0 ▸ hxA⟩
    · by_cases hxB : x ∈ B
      · exact ⟨1, mem_univ 1, hP1 ▸ hxB⟩
      · have hxR : x ∈ univ.biUnion Q := hQcov ▸ mem_sdiff.mpr ⟨mem_univ x, fun h ↦
          (mem_union.mp h).elim hxA hxB⟩
        obtain ⟨j, _, hj⟩ := mem_biUnion.mp hxR
        let i : Fin (s + 1) := ⟨j.val + 2, by omega⟩
        refine ⟨i, mem_univ i, ?_⟩
        have hi0 : i.val ≠ 0 := by simp [i]
        have hP_eq : P i = Q j := by
          dsimp only [P]
          split
          · exact (hi0 ‹_›).elim
          · congr 1
        exact hP_eq ▸ hj

private lemma avoidStarFamily_eq_of_complement_starFamily {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} {ℱ 𝒢 : Finset (Finset α)} (hsub : ℱ ⊆ univ.powersetCard k)
    (h𝒢 : 𝒢 = univ.powersetCard k \ ℱ) {x₀ : α}
    (hstar : 𝒢 = PaperLib.Finset.starFamily x₀ k) :
    ℱ = avoidStarFamily x₀ k := by
  ext A
  rw [mem_avoidStarFamily]
  refine ⟨fun hA ↦ ⟨(mem_powersetCard.mp (hsub hA)).2, fun hx₀ ↦ ?_⟩, fun ⟨hAk, hx₀⟩ ↦ ?_⟩
  · have hA_star : A ∈ 𝒢 :=
      hstar ▸ PaperLib.Finset.mem_starFamily.mpr ⟨(mem_powersetCard.mp (hsub hA)).2, hx₀⟩
    rw [h𝒢, mem_sdiff] at hA_star
    exact hA_star.2 hA
  · by_contra hA
    have hA_pow : A ∈ univ.powersetCard k := mem_powersetCard_univ.mpr hAk
    have hA_diff : A ∈ 𝒢 := h𝒢 ▸ mem_sdiff.mpr ⟨hA_pow, hA⟩
    rw [hstar, PaperLib.Finset.mem_starFamily] at hA_diff
    exact hx₀ hA_diff.2

private lemma avoidStarFamily_of_card_eq_lcm_case {α : Type*} [Fintype α] [DecidableEq α]
    {q k : ℕ} (hk : 1 ≤ k) (hq : 3 ≤ q) (hn : Fintype.card α = q * k)
    {ℱ : Finset (Finset α)} (hsz : (ℱ : Set (Finset α)).Sized k) (hru : IsRWiseUnion q ℱ)
    (hcard : #ℱ = (Fintype.card α - 1).choose k) :
    ∃ x₀ : α, ℱ = avoidStarFamily x₀ k := by
  set n := Fintype.card α
  set s := q - 1
  have hs2 : 2 ≤ s := by omega
  have hnq : n = (s + 1) * k := by rw [hn, show s + 1 = q by omega]
  let 𝒢 : Finset (Finset α) := univ.powersetCard k \ ℱ
  have hℱ_sub : ℱ ⊆ univ.powersetCard k := fun A hA ↦ mem_powersetCard_univ.mpr (hsz hA)
  have h𝒢_sz : (𝒢 : Set (Finset α)).Sized k := fun A hA ↦
    (mem_powersetCard.mp (sdiff_subset hA)).2
  have hkn : k ≤ n := by rw [hn]; exact Nat.le_mul_of_pos_left k (by omega)
  have hn1 : 1 ≤ n := hk.trans hkn
  have hpascal : n.choose k = (n - 1).choose (k - 1) + (n - 1).choose k := by
    have h := Nat.choose_succ_succ (n - 1) (k - 1)
    rwa [Nat.succ_eq_add_one, Nat.succ_eq_add_one, Nat.sub_add_cancel hn1,
      Nat.sub_add_cancel hk] at h
  have h𝒢_card : #𝒢 = (n - 1).choose (k - 1) := by
    rw [card_sdiff_of_subset hℱ_sub, card_powersetCard, card_univ, hcard, hpascal]
    omega
  have heq_sum : ∑ _i : Fin (s + 1), (#ℱ : ℝ) / (n.choose k : ℝ) = (s : ℝ) := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hcard,
      choose_pred_div_choose_eq hn1 hkn]
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    rw [mul_div_assoc', div_eq_iff hnpos.ne']
    have hid : (s + 1) * (n - k) = s * n := by
      zify [hkn] at hnq ⊢
      nlinarith
    exact_mod_cast hid
  have heq_card : ∑ _i : Fin (s + 1), (#ℱ : ℝ) / (n.choose k : ℝ) =
      ((Fintype.card (Fin (s + 1)) - 1 : ℕ) : ℝ) := by
    simpa [Fintype.card_fin] using heq_sum
  have hru_s : IsCrossUnion (fun _ : Fin (s + 1) ↦ ℱ) := by
    have hs1 : s + 1 = q := by omega
    rwa [hs1]
  have h𝒢_int : (𝒢 : Set (Finset α)).Intersecting := by
    intro A hA B hB hdisj
    have hAk : #A = k := h𝒢_sz hA
    have hBk : #B = k := h𝒢_sz hB
    have hAnot : A ∉ ℱ := (mem_sdiff.mp (mem_coe.mp hA)).2
    have hBnot : B ∉ ℱ := (mem_sdiff.mp (mem_coe.mp hB)).2
    obtain ⟨P, hP0, hP1, hPcard, hPcov⟩ := exists_partition_with_two_of_mul hs2 hnq hAk hBk hdisj
    have hcnt : #{i : Fin (s + 1) | P i ∉ ℱ} = 1 :=
      card_partition_filter_notMem_eq_one_of_sum_eq (fun _ ↦ hsz) hru_s heq_card hPcard hPcov
    have h01 : (0 : Fin (s + 1)) ≠ 1 := by
      have h1lt : 1 < s + 1 := by omega
      exact Fin.ne_of_val_ne (by simp [Nat.mod_eq_of_lt h1lt])
    have h2le : 2 ≤ #{i : Fin (s + 1) | P i ∉ ℱ} := by
      have hsub2 : ({0, 1} : Finset (Fin (s + 1))) ⊆ univ.filter fun i ↦ P i ∉ ℱ := by
        intro i hi
        rcases mem_insert.mp hi with rfl | hi1
        · exact mem_filter.mpr ⟨mem_univ 0, hP0.symm ▸ hAnot⟩
        · rw [mem_singleton.mp hi1]
          exact mem_filter.mpr ⟨mem_univ 1, hP1.symm ▸ hBnot⟩
      exact (card_pair h01).symm.trans_le (card_le_card hsub2)
    omega
  have h2k : 2 * k < n := by
    rw [hn]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hk
  obtain ⟨x₀, hx₀⟩ := (card_eq_choose_pred_iff_exists_starFamily hk h2k h𝒢_sz h𝒢_int).mp h𝒢_card
  exact ⟨x₀, avoidStarFamily_eq_of_complement_starFamily hℱ_sub rfl hx₀⟩

private lemma false_of_union_card_le_two_mul_sub_two {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (hk2 : 2 ≤ k) (hn : Fintype.card α = 2 * k) {ℱ : Finset (Finset α)}
    (hsz : (ℱ : Set (Finset α)).Sized k) (hℱ_ne : ℱ.Nonempty)
    (hcompl_iff : ∀ {A : Finset α}, #A = k → (A ∈ ℱ ↔ univ \ A ∉ ℱ))
    (hle2k2 : ∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A ∪ B) ≤ 2 * k - 2) : False := by
  have hstep : ∀ {A B : Finset α}, A ∈ ℱ → #B = k → #(B \ A) = 1 → B ∈ ℱ := by
    intro A B hA hBk hsd
    rw [hcompl_iff hBk]
    intro hBc
    have hAB_sd : #(A \ B) = 1 := by
      have h1 := card_sdiff_add_card_inter A B
      have h2 := card_sdiff_add_card_inter B A
      rw [hsz hA] at h1
      rw [inter_comm] at h1
      rw [hBk, hsd] at h2
      omega
    have hc_inter : #(A ∩ (univ \ B)) = 1 := by
      have heq : A ∩ (univ \ B) = A \ B := by ext x; simp
      rw [heq, hAB_sd]
    have hc_u := card_union_add_card_inter A (univ \ B)
    have hc_Bc : #(univ \ B) = k := by
      rw [card_sdiff_of_subset (subset_univ B), card_univ, hn, hBk]; omega
    have hle := hle2k2 A hA (univ \ B) hBc
    rw [hsz hA, hc_Bc, hc_inter] at hc_u
    omega
  have hwalk : ∀ d : ℕ, ∀ {A B : Finset α}, A ∈ ℱ → #B = k → #(B \ A) = d → B ∈ ℱ := by
    intro d
    induction d with
    | zero =>
      intro A B hA hBk hd
      have hsub : B ⊆ A := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hd)
      have hBA : B = A := eq_of_subset_of_card_le hsub (by rw [hBk, hsz hA])
      exact hBA ▸ hA
    | succ d ih =>
      intro A B hA hBk hd
      rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | _hd_pos
      · exact hstep hA hBk hd
      · obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < #(B \ A))
        have hsd_AB : #(A \ B) = d + 1 := by
          have h1 := card_sdiff_add_card_inter A B
          have h2 := card_sdiff_add_card_inter B A
          rw [hsz hA] at h1
          rw [inter_comm] at h1
          rw [hBk, hd] at h2
          omega
        obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < #(A \ B))
        have hxA : x ∈ A := (mem_sdiff.mp hx).1
        have hxB : x ∉ B := (mem_sdiff.mp hx).2
        have hyB : y ∈ B := (mem_sdiff.mp hy).1
        have hyA : y ∉ A := (mem_sdiff.mp hy).2
        let C : Finset α := insert y (A.erase x)
        have hy_not_er : y ∉ A.erase x := mt mem_of_mem_erase hyA
        have hCk : #C = k := by
          rw [card_insert_of_notMem hy_not_er, card_erase_of_mem hxA, hsz hA]
          omega
        have hCA_sd : #(C \ A) = 1 := by
          have heq : C \ A = {y} := by
            ext w
            simp only [C, mem_sdiff, mem_insert, mem_erase, mem_singleton]
            exact ⟨fun ⟨h, hwA⟩ ↦ h.resolve_right fun ⟨_, hw⟩ ↦ hwA hw,
              fun hwy ↦ ⟨Or.inl hwy, hwy ▸ hyA⟩⟩
          rw [heq, card_singleton]
        have hC_mem : C ∈ ℱ := hstep hA hCk hCA_sd
        have hBC_sd : #(B \ C) = d := by
          have heq : B \ C = (B \ A).erase y := by
            ext w
            simp only [C, mem_sdiff, mem_insert, mem_erase]
            constructor
            · rintro ⟨hwB, hwC⟩
              refine ⟨fun hwy ↦ hwC (Or.inl hwy), hwB, fun hwA ↦ hwC (Or.inr ⟨?_, hwA⟩)⟩
              exact fun hwx ↦ hxB (hwx ▸ hwB)
            · rintro ⟨hwy, hwB, hwA⟩
              exact ⟨hwB, fun h ↦ h.elim hwy fun ⟨_, hwA'⟩ ↦ hwA hwA'⟩
          rw [heq, card_erase_of_mem hy, hd, Nat.add_sub_cancel]
        exact ih hC_mem hBk hBC_sd
  obtain ⟨A, hA⟩ := hℱ_ne
  have hBc_k : #(univ \ A) = k := by
    rw [card_sdiff_of_subset (subset_univ A), card_univ, hn, hsz hA]; omega
  exact ((hcompl_iff (hsz hA)).mp hA) (hwalk #((univ \ A) \ A) hA hBc_k rfl)

private lemma avoidStarFamily_of_card_eq_two_mul {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (hk : 1 ≤ k) (hn : Fintype.card α = 2 * k) {ℱ : Finset (Finset α)}
    (hsz : (ℱ : Set (Finset α)).Sized k) (hru3 : IsRWiseUnion 3 ℱ)
    (hcard : #ℱ = (Fintype.card α - 1).choose k) :
    ∃ x₀ : α, ℱ = avoidStarFamily x₀ k := by
  have hru2 : IsRWiseUnion 2 ℱ := hru3.mono_left (by omega) (by omega)
  by_cases hk1 : k = 1
  · subst hk1
    have hn2 : Fintype.card α = 2 := by simpa using hn
    have hcard1 : #ℱ = 1 := by rw [hcard, hn2]; decide
    obtain ⟨A₀, rfl⟩ := card_eq_one.mp hcard1
    have hA₀1 : #A₀ = 1 := hsz (mem_singleton_self A₀)
    have hc_compl : #(univ \ A₀) = 1 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, hn2, hA₀1]
    obtain ⟨x₀, hx₀⟩ := card_eq_one.mp hc_compl
    have hx₀_not : x₀ ∉ A₀ := by
      have : x₀ ∈ univ \ A₀ := hx₀ ▸ mem_singleton_self x₀
      exact (mem_sdiff.mp this).2
    refine ⟨x₀, (eq_singleton_iff_unique_mem.mpr
      ⟨mem_avoidStarFamily.mpr ⟨hA₀1, hx₀_not⟩, ?_⟩).symm⟩
    intro B hB
    obtain ⟨hB1, hx₀B⟩ := mem_avoidStarFamily.mp hB
    have hBu : B ⊆ univ.erase x₀ := subset_erase.mpr ⟨subset_univ B, hx₀B⟩
    have hAu : A₀ ⊆ univ.erase x₀ := subset_erase.mpr ⟨subset_univ A₀, hx₀_not⟩
    have her1 : #(univ.erase x₀) = 1 := by
      rw [card_erase_of_mem (mem_univ x₀), card_univ, hn2]
    exact (eq_of_subset_of_card_le hBu (by rw [hB1, her1])).trans
      (eq_of_subset_of_card_le hAu (by rw [hA₀1, her1])).symm
  · have hk2 : 2 ≤ k := by omega
    let ℱc : Finset (Finset α) := ℱ.image fun A ↦ univ \ A
    have hdisj : Disjoint ℱ ℱc := by
      rw [disjoint_left]
      intro A hA hAc
      obtain ⟨B, hB, hBeq⟩ := mem_image.mp hAc
      have hcov : ∀ x : α, x ∈ A ∨ x ∈ B := fun x ↦ by
        by_cases hxB : x ∈ B
        · exact Or.inr hxB
        · left; rw [← hBeq]; exact mem_sdiff.mpr ⟨mem_univ x, hxB⟩
      obtain ⟨x, hx⟩ := hru2 (fun i ↦ if i = 0 then A else B)
        (fun i ↦ by fin_cases i <;> assumption)
      rcases hcov x with hxA | hxB
      · exact hx 0 (by simpa using hxA)
      · exact hx 1 (by simpa using hxB)
    have hℱc_card : #ℱc = #ℱ := card_image_of_injOn fun A₁ _ A₂ _ heq ↦ by
      have h1 : univ \ (univ \ A₁) = univ \ (univ \ A₂) := congrArg (univ \ ·) heq
      simpa only [sdiff_sdiff_eq_self (subset_univ _)] using h1
    have hu_sub : ℱ ∪ ℱc ⊆ univ.powersetCard k := by
      intro A hA
      rw [mem_powersetCard_univ]
      rcases mem_union.mp hA with hA | hA
      · exact hsz hA
      · obtain ⟨B, hB, rfl⟩ := mem_image.mp hA
        rw [card_sdiff_of_subset (subset_univ B), card_univ, hn, hsz hB]
        omega
    have h2k_eq : (Fintype.card α).choose k = 2 * (Fintype.card α - 1).choose k := by
      have hp := Nat.choose_succ_succ (2 * k - 1) (k - 1)
      rw [show (2 * k - 1).succ = 2 * k by omega, show (k - 1).succ = k by omega] at hp
      have hsymm : (2 * k - 1).choose (k - 1) = (2 * k - 1).choose k := by
        rw [← Nat.choose_symm (by omega : k ≤ 2 * k - 1)]
        congr 1; omega
      rw [hn, hp, hsymm]
      ring
    have hu_eq : ℱ ∪ ℱc = univ.powersetCard k := by
      refine eq_of_subset_of_card_le hu_sub ?_
      rw [card_union_of_disjoint hdisj, hℱc_card, card_powersetCard, card_univ, hcard, h2k_eq,
        Nat.two_mul]
    have hcompl_iff : ∀ {A : Finset α}, #A = k → (A ∈ ℱ ↔ univ \ A ∉ ℱ) := by
      intro A hAk
      constructor
      · intro hA hc
        exact disjoint_left.mp hdisj hA (mem_image.mpr ⟨univ \ A, hc,
          sdiff_sdiff_eq_self (subset_univ A)⟩)
      · intro hc
        have hAu : A ∈ ℱ ∪ ℱc := hu_eq ▸ mem_powersetCard_univ.mpr hAk
        rcases mem_union.mp hAu with hA | hAc
        · exact hA
        · obtain ⟨B, hB, hBeq⟩ := mem_image.mp hAc
          have hBA : B = univ \ A := by
            rw [← hBeq, sdiff_sdiff_eq_self (subset_univ B)]
          exact (hc (hBA ▸ hB)).elim
    by_contra! hnot_avoid
    have hall_hit : ∀ z : α, ∃ F ∈ ℱ, z ∈ F := fun z ↦ by
      by_contra! hnone
      have hsub_av : ℱ ⊆ avoidStarFamily z k := fun F hF ↦
        mem_avoidStarFamily.mpr ⟨hsz hF, hnone F hF⟩
      exact hnot_avoid z (eq_of_subset_of_card_le hsub_av (by
        rw [card_avoidStarFamily, hcard]))
    by_cases hex2k1 : ∃ A ∈ ℱ, ∃ B ∈ ℱ, #(A ∪ B) = 2 * k - 1
    · obtain ⟨A, hA, B, hB, hunion⟩ := hex2k1
      have hc_sd : #(univ \ (A ∪ B)) = 1 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, hn, hunion]; omega
      obtain ⟨z, hz⟩ := card_eq_one.mp hc_sd
      obtain ⟨C, hC, hzC⟩ := hall_hit z
      have hcov : ∀ x : α, x ∈ A ∨ x ∈ B ∨ x ∈ C := fun x ↦ by
        by_cases hxAB : x ∈ A ∪ B
        · rcases mem_union.mp hxAB with hxA | hxB
          · exact Or.inl hxA
          · exact Or.inr (Or.inl hxB)
        · have hxz : x = z := by
            have : x ∈ univ \ (A ∪ B) := mem_sdiff.mpr ⟨mem_univ x, hxAB⟩
            rw [hz, mem_singleton] at this
            exact this
          exact Or.inr (Or.inr (hxz ▸ hzC))
      let F : Fin 3 → Finset α := ![A, B, C]
      obtain ⟨x, hx⟩ := hru3 F fun i ↦ by fin_cases i <;> assumption
      rcases hcov x with hxA | hxB | hxC
      · exact hx 0 (by simpa [F] using hxA)
      · exact hx 1 (by simpa [F] using hxB)
      · exact hx 2 (by simpa [F] using hxC)
    · push Not at hex2k1
      have hle2k2 : ∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A ∪ B) ≤ 2 * k - 2 := fun A hA B hB ↦ by
        have hlt2k : #(A ∪ B) < 2 * k := by
          by_contra! hge
          have huniv : A ∪ B = univ := eq_univ_of_card (A ∪ B) (by
            have := card_le_univ (A ∪ B); rw [hn]; omega)
          obtain ⟨x, hx⟩ := hru2 (fun i ↦ if i = 0 then A else B)
            (fun i ↦ by fin_cases i <;> assumption)
          rcases mem_union.mp (huniv ▸ mem_univ x) with hxA | hxB
          · exact hx 0 (by simpa using hxA)
          · exact hx 1 (by simpa using hxB)
        have hne := hex2k1 A hA B hB
        omega
      have hpos : 0 < #ℱ := by rw [hcard, hn]; exact Nat.choose_pos (by omega)
      exact false_of_union_card_le_two_mul_sub_two hk2 hn hsz (card_pos.mp hpos) hcompl_iff hle2k2

private lemma avoidStarFamily_of_card_eq_shadow_case {α : Type*} [Fintype α] [DecidableEq α]
    {q k ℓ : ℕ} (hk : 1 ≤ k) (hkn : k < Fintype.card α) (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ < k)
    (hq2 : 2 ≤ q) (hn_eq : (q - 1) * k + ℓ = Fintype.card α)
    {ℱ : Finset (Finset α)} (hsz : (ℱ : Set (Finset α)).Sized k) (hru : IsRWiseUnion q ℱ)
    (hcard : #ℱ = (Fintype.card α - 1).choose k) :
    ∃ x₀ : α, ℱ = avoidStarFamily x₀ k := by
  set n := Fintype.card α
  have hℱ_ge : ((n - 1).choose k : ℝ) ≤ (#ℱ : ℝ) := by exact_mod_cast hcard.ge
  rw [← Ring.choose_natCast (n - 1) k] at hℱ_ge
  have hlov_it := choose_sub_le_card_shadow_iterate (r := k) (k := k - ℓ) (by omega)
    (by exact_mod_cast (by omega : k ≤ n - 1)) hsz hℱ_ge
  rw [show k - (k - ℓ) = ℓ by omega, Ring.choose_natCast] at hlov_it
  have hkat := sum_update_shadow_katona hℓk.le hq2 hn_eq hsz hru
  have hid := choose_pred_div_identity hkn hℓk.le (by omega : 1 ≤ q) hn_eq
  have hch_ℓ_pos : (0 : ℝ) < (n.choose ℓ : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hshad_it_eq : #((∂)^[k - ℓ] ℱ) = (n - 1).choose ℓ := by
    have hle : (#((∂)^[k - ℓ] ℱ) : ℝ) / (n.choose ℓ : ℝ) ≤
        ((n - 1).choose ℓ : ℝ) / (n.choose ℓ : ℝ) := by
      rw [hcard, choose_pred_div_choose_eq (by omega) hkn.le] at hkat
      rw [choose_pred_div_choose_eq (by omega) (by omega : ℓ ≤ n)] at hid
      rw [choose_pred_div_choose_eq (by omega) hkn.le] at hid
      rw [choose_pred_div_choose_eq (by omega) (by omega : ℓ ≤ n)]
      linarith
    have hle' : (#((∂)^[k - ℓ] ℱ) : ℝ) ≤ ((n - 1).choose ℓ : ℝ) :=
      (div_le_div_iff_of_pos_right hch_ℓ_pos).mp hle
    exact le_antisymm (by exact_mod_cast hle') (by exact_mod_cast hlov_it)
  have hk2 : 2 ≤ k := by omega
  have hlov1 := choose_pred_le_card_shadow hk (by exact_mod_cast (by omega : k ≤ n - 1)) hsz hℱ_ge
  rw [Ring.choose_natCast] at hlov1
  have hshad1_eq : #(∂ ℱ) = (n - 1).choose (k - 1) := by
    refine le_antisymm ?_ (by exact_mod_cast hlov1)
    by_contra! hgt
    obtain ⟨x, hx_lo, hx_eq⟩ := Ring.exists_choose_real_eq (by omega : 1 ≤ k - 1)
      (Nat.cast_nonneg #(∂ ℱ))
    have hx_gt : ((n - 1 : ℕ) : ℝ) < x := by
      by_contra! hx_le
      have hmono := (Ring.strictMonoOn_choose_real (by omega : 1 ≤ k - 1)).monotoneOn
      have hch_le : Ring.choose x (k - 1) ≤ Ring.choose ((n - 1 : ℕ) : ℝ) (k - 1) :=
        hmono (Set.mem_Ici.mpr hx_lo)
          (Set.mem_Ici.mpr (by exact_mod_cast (by omega : k - 2 ≤ n - 1))) hx_le
      rw [hx_eq, Ring.choose_natCast] at hch_le
      have hgt' : (((n - 1).choose (k - 1) : ℕ) : ℝ) < (#(∂ ℱ) : ℝ) := by exact_mod_cast hgt
      linarith
    have hx_ge_k1 : ((k - 1 : ℕ) : ℝ) ≤ x :=
      (by exact_mod_cast (by omega : k - 1 ≤ n - 1) :
        ((k - 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ)).trans hx_gt.le
    have hlov_rem := choose_sub_le_card_shadow_iterate (r := k - 1) (k := k - 1 - ℓ)
      (by omega) hx_ge_k1 hsz.shadow hx_eq.le
    have hiter_eq : (∂)^[k - 1 - ℓ] (∂ ℱ) = (∂)^[k - ℓ] ℱ := by
      rw [← Function.iterate_succ_apply shadow (k - 1 - ℓ) ℱ, Nat.succ_eq_add_one,
        show k - 1 - ℓ + 1 = k - ℓ by omega]
    rw [show k - 1 - (k - 1 - ℓ) = ℓ by omega, hiter_eq, hshad_it_eq] at hlov_rem
    have hstrict := Ring.strictMonoOn_choose_real hℓ1
      (Set.mem_Ici.mpr (by exact_mod_cast (by omega : ℓ - 1 ≤ n - 1)))
      (Set.mem_Ici.mpr ((by exact_mod_cast (by omega : ℓ - 1 ≤ n - 1) :
        ((ℓ - 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ)).trans hx_gt.le)) hx_gt
    dsimp only at hstrict
    rw [Ring.choose_natCast] at hstrict
    linarith
  obtain ⟨M, hM_card, hℱ_pow⟩ := exists_eq_powersetCard_of_card_shadow_eq hk
    (by omega : k ≤ n - 1) hsz hcard hshad1_eq
  have hsd_M : #(univ \ M) = 1 := by
    rw [card_sdiff_of_subset (subset_univ M), card_univ, hM_card]
    omega
  obtain ⟨x₀, hx₀⟩ := card_eq_one.mp hsd_M
  have hM_er : M = univ.erase x₀ := by
    ext z
    rw [mem_erase, and_iff_left (mem_univ z)]
    constructor
    · intro hzM hzx₀
      have : z ∈ univ \ M := hx₀ ▸ mem_singleton.mpr hzx₀
      exact (mem_sdiff.mp this).2 hzM
    · intro hzx₀
      by_contra hzM
      have : z ∈ univ \ M := mem_sdiff.mpr ⟨mem_univ z, hzM⟩
      rw [hx₀, mem_singleton] at this
      exact hzx₀ this
  exact ⟨x₀, hℱ_pow.trans (congrArg (fun S : Finset α ↦ S.powersetCard k) hM_er)⟩

/-- **Frankl's `r`-Wise Union Equality Rigidity**: for `1 ≤ k`, `2 ≤ r`,
`1 ≤ Fintype.card α ≤ r * k`, excluding `r = 2 ∧ Fintype.card α = 2 * k`, a `k`-uniform `r`-wise
union family `ℱ : Finset (Finset α)` attains `#ℱ = (Fintype.card α - 1).choose k` if and only if
`ℱ = avoidStarFamily x₀ k` for some `x₀ : α`. -/
theorem card_eq_choose_sub_one_iff_exists_avoidStarFamily {α : Type*} [Fintype α] [DecidableEq α]
    {r k : ℕ} (hk : 1 ≤ k) (hr : 2 ≤ r) (hn_pos : 1 ≤ Fintype.card α)
    (hn : Fintype.card α ≤ r * k) (hne_exc : ¬ (r = 2 ∧ Fintype.card α = 2 * k))
    {ℱ : Finset (Finset α)} (hsz : (ℱ : Set (Finset α)).Sized k) (hru : IsRWiseUnion r ℱ) :
    #ℱ = (Fintype.card α - 1).choose k ↔ ∃ x₀ : α, ℱ = avoidStarFamily x₀ k := by
  refine ⟨fun hcard ↦ ?_, fun ⟨x₀, hEq⟩ ↦ hEq ▸ card_avoidStarFamily x₀ k⟩
  set n := Fintype.card α
  have hneα : Nonempty α := Fintype.card_pos_iff.mp hn_pos
  rcases lt_trichotomy n k with hlt | heq | hgt
  · obtain ⟨x₀⟩ := hneα
    have hℱ0 : ℱ = ∅ := eq_empty_iff_forall_notMem.mpr fun A hA ↦ by
      have := (hsz hA).symm.trans_le A.card_le_univ
      omega
    have hav0 : avoidStarFamily x₀ k = ∅ := eq_empty_iff_forall_notMem.mpr fun A hA ↦ by
      obtain ⟨hAk, hx₀A⟩ := mem_avoidStarFamily.mp hA
      have hsub : A ⊆ univ.erase x₀ := subset_erase.mpr ⟨subset_univ A, hx₀A⟩
      have hle := card_le_card hsub
      rw [card_erase_of_mem (mem_univ x₀), card_univ, hAk] at hle
      omega
    exact ⟨x₀, hℱ0.trans hav0.symm⟩
  · obtain ⟨x₀⟩ := hneα
    have hℱ0 : ℱ = ∅ := eq_empty_iff_forall_notMem.mpr fun A hA ↦ by
      have hAu : A = univ := eq_univ_of_card A ((hsz hA).trans heq.symm)
      obtain ⟨x, hx⟩ := hru (fun _ ↦ A) (fun _ ↦ hA)
      exact hx ⟨0, by omega⟩ (hAu ▸ mem_univ x)
    have hav0 : avoidStarFamily x₀ k = ∅ := eq_empty_iff_forall_notMem.mpr fun A hA ↦ by
      obtain ⟨hAk, hx₀A⟩ := mem_avoidStarFamily.mp hA
      have hsub : A ⊆ univ.erase x₀ := subset_erase.mpr ⟨subset_univ A, hx₀A⟩
      have hle := card_le_card hsub
      rw [card_erase_of_mem (mem_univ x₀), card_univ, hAk] at hle
      omega
    exact ⟨x₀, hℱ0.trans hav0.symm⟩
  · let q : ℕ := (n - 1) / k + 1
    let ℓ : ℕ := (n - 1) % k + 1
    have hq2 : 2 ≤ q := by
      have : 1 ≤ (n - 1) / k := Nat.div_pos (by omega) hk
      omega
    have hℓ1 : 1 ≤ ℓ := by omega
    have hℓk : ℓ ≤ k := by
      have := Nat.mod_lt (n - 1) hk
      omega
    have hn_eq : (q - 1) * k + ℓ = n := by
      have hqsub : q - 1 = (n - 1) / k := Nat.add_sub_cancel _ 1
      have hdiv : (q - 1) * k + (n - 1) % k = n - 1 := by
        rw [hqsub, Nat.mul_comm]
        exact Nat.div_add_mod (n - 1) k
      omega
    have hqr : q ≤ r := by
      by_contra! hgt_qr
      have hle_qr : r ≤ q - 1 := by omega
      have : r * k < n := by
        calc r * k ≤ (q - 1) * k := Nat.mul_le_mul_right k hle_qr
          _ < (q - 1) * k + ℓ := Nat.lt_add_of_pos_right hℓ1
          _ = n := hn_eq
      omega
    have hru_q : IsRWiseUnion q ℱ := hru.mono_left (by omega) hqr
    rcases eq_or_lt_of_le hℓk with hℓ_eq | hℓ_lt
    · have hnqk : n = q * k := by
        rw [← hn_eq, hℓ_eq]
        calc (q - 1) * k + k = (q - 1 + 1) * k := by ring
          _ = q * k := by rw [Nat.sub_add_cancel (by omega)]
      by_cases hq2' : q = 2
      · have hn2k : n = 2 * k := by simpa [hq2'] using hnqk
        have hr3 : 3 ≤ r := by
          by_contra! hr2
          exact hne_exc ⟨by omega, hn2k⟩
        exact avoidStarFamily_of_card_eq_two_mul hk hn2k hsz
          (hru.mono_left (by omega) hr3) hcard
      · exact avoidStarFamily_of_card_eq_lcm_case hk (by omega) hnqk hsz hru_q hcard
    · exact avoidStarFamily_of_card_eq_shadow_case hk hgt hℓ1 hℓ_lt hq2 hn_eq hsz hru_q hcard

/-- Direct extraction of `x₀ : α` with `ℱ = avoidStarFamily x₀ k` at equality in Frankl's
`r`-wise union theorem. -/
theorem exists_avoidStarFamily_of_sized_isRWiseUnion_card_eq {α : Type*} [Fintype α]
    [DecidableEq α] {r k : ℕ} (hk : 1 ≤ k) (hr : 2 ≤ r) (hn_pos : 1 ≤ Fintype.card α)
    (hn : Fintype.card α ≤ r * k) (hne_exc : ¬ (r = 2 ∧ Fintype.card α = 2 * k))
    {ℱ : Finset (Finset α)} (hsz : (ℱ : Set (Finset α)).Sized k) (hru : IsRWiseUnion r ℱ)
    (hcard : #ℱ = (Fintype.card α - 1).choose k) :
    ∃ x₀ : α, ℱ = avoidStarFamily x₀ k :=
  (card_eq_choose_sub_one_iff_exists_avoidStarFamily hk hr hn_pos hn hne_exc hsz hru).mp hcard

end RWiseUnionTheorem

/-! ### 3. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` witnesses for Frankl's `r`-wise union theorem:
1. Attainment on `Fin 5` (`r = 3`, `k = 2`): `avoidStarFamily 0 2` is `3`-wise union of size
   `4.choose 2 = 6` (`= (5 - 1).choose 2`).
2. Exception on `Fin 4` (`r = 2`, `k = 2`, `n = 2 * k = 4`): `starFamily (0 : Fin 4) 2` is `2`-wise
   union of size `3 = (4 - 1).choose 2` yet equals no `avoidStarFamily x₀ 2`.
3. Sharpness of `n ≤ r * k` on `Fin 5` (`r = 2`, `k = 2`, `n = 5 = r * k + 1`):
   `(univ : Finset (Fin 5)).powersetCard 2` is `2`-wise union with cardinality `10 > 6`. -/
theorem exists_rWiseUnion_witnesses_fin_five :
    Nontrivial (Fin 5) ∧
      IsRWiseUnion 3 (avoidStarFamily (0 : Fin 5) 2) ∧
      #(avoidStarFamily (0 : Fin 5) 2) = (Fintype.card (Fin 5) - 1).choose 2 ∧
      IsRWiseUnion 2 (PaperLib.Finset.starFamily (0 : Fin 4) 2) ∧
      #(PaperLib.Finset.starFamily (0 : Fin 4) 2) = (Fintype.card (Fin 4) - 1).choose 2 ∧
      (∀ x₀ : Fin 4, PaperLib.Finset.starFamily (0 : Fin 4) 2 ≠ avoidStarFamily x₀ 2) ∧
      IsRWiseUnion 2 ((univ : Finset (Fin 5)).powersetCard 2) ∧
      (Fintype.card (Fin 5) - 1).choose 2 < #((univ : Finset (Fin 5)).powersetCard 2) := by
  refine ⟨inferInstance, isRWiseUnion_avoidStarFamily (0 : Fin 5) 2 3, by simp, ?_, ?_, ?_, ?_,
    ?_⟩
  · intro F hF
    have h0 : (0 : Fin 4) ∈ F 0 ∩ F 1 := mem_inter.mpr
      ⟨(PaperLib.Finset.mem_starFamily.mp (hF 0)).2,
        (PaperLib.Finset.mem_starFamily.mp (hF 1)).2⟩
    have hsub : F 0 ∪ F 1 ≠ univ := fun heq ↦ by
      have hle : #(F 0 ∪ F 1) ≤ 3 := by
        have h1 := card_union_add_card_inter (F 0) (F 1)
        have hF0 : #(F 0) = 2 := (PaperLib.Finset.mem_starFamily.mp (hF 0)).1
        have hF1 : #(F 1) = 2 := (PaperLib.Finset.mem_starFamily.mp (hF 1)).1
        have hpos : 1 ≤ #(F 0 ∩ F 1) := card_pos.mpr ⟨0, h0⟩
        omega
      rw [heq, card_univ, Fintype.card_fin] at hle
      omega
    obtain ⟨x, hx⟩ : ∃ x : Fin 4, x ∉ F 0 ∪ F 1 := by
      by_contra! hall
      exact hsub (eq_univ_of_forall hall)
    refine ⟨x, fun i ↦ ?_⟩
    fin_cases i
    · exact fun h ↦ hx (mem_union_left _ h)
    · exact fun h ↦ hx (mem_union_right _ h)
  · simp [PaperLib.Finset.card_starFamily]
  · intro x₀ hEq
    fin_cases x₀ <;> revert hEq <;> decide
  · intro F hF
    have hsub : F 0 ∪ F 1 ≠ univ := fun heq ↦ by
      have hle : #(F 0 ∪ F 1) ≤ 4 := by
        have hF0 : #(F 0) = 2 := (mem_powersetCard.mp (hF 0)).2
        have hF1 : #(F 1) = 2 := (mem_powersetCard.mp (hF 1)).2
        exact (card_union_le (F 0) (F 1)).trans (by omega)
      rw [heq, card_univ, Fintype.card_fin] at hle
      omega
    obtain ⟨x, hx⟩ : ∃ x : Fin 5, x ∉ F 0 ∪ F 1 := by
      by_contra! hall
      exact hsub (eq_univ_of_forall hall)
    refine ⟨x, fun i ↦ ?_⟩
    fin_cases i
    · exact fun h ↦ hx (mem_union_left _ h)
    · exact fun h ↦ hx (mem_union_right _ h)
  · simp only [Fintype.card_fin, Nat.add_one_sub_one, card_powersetCard, card_univ]
    decide

end Witnesses

end Finset
