module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-!
# Ruzsa's Multi-Summand Plünnecke–Ruzsa Inequality and Iterated Sumset Bounds

This module proves Ruzsa's multi-summand Plünnecke–Ruzsa inequality (in both signed and unsigned
multiplicative and additive forms) together with iterated sumset and union-sumset corollaries and
sharpness witnesses:

1. **Ruzsa's multi-summand Plünnecke–Ruzsa inequality**: for a nonempty finite subset `X` of a
   commutative group `G` and finite families `Y : Fin k₁ → Finset G`, `Z : Fin k₂ → Finset G` with
   `#(X * Y i) ≤ α i * #X` and `#(X * Z j) ≤ β j * #X` (additively `#(X + Y i) ≤ α i * #X` and
   `#(X + Z j) ≤ β j * #X`), the iterated quotient/difference and product/sumset satisfy
   `#((∏ i, Y i) / (∏ j, Z j)) ≤ (∏ i, α i) * (∏ j, β j) * #X` and
   `#(∏ i, Y i) ≤ (∏ i, α i) * #X`, as well as the ratio-free form
   `#(∏ i, Y i) * #X ^ k ≤ #X * ∏ i, #(X * Y i)`. The proof inflates the summands inside
   `H × ((Σ p, Fin (m p)) → ℤ)` to reduce to the single-summand Plünnecke–Ruzsa inequality with a
   `(k₁ + k₂) ^ (k₁ + k₂)` factor, and eliminates that factor via Cartesian tensor powers in
   `Fin N → G` as `N → ∞`.
2. **Iterated sumset and union-sumset corollaries**: when `A, B ⊆ G` satisfy `A.Nonempty`,
   `#A = #B`, and `#(A + B) ≤ K * #A`, we deduce `#(B + B) ≤ K ^ 2 * #A`,
   `#(A + A) ≤ K ^ 2 * #A`,
   `#(a • B - b • B + c • A - d • A) ≤ max 1 K ^ (2 * (a + b) + c + d) * #A`, the binomial
   expansion `t • (A ∪ B) = (Finset.range (t + 1)).biUnion fun i ↦ i • A + (t - i) • B`, and
   `#(t • (A ∪ B)) ≤ (t + 1) * max 1 K ^ (2 * t) * #A`.
3. **Attainment and sharpness witnesses**: equality is attained on `ℤ` at `X = {0}` with nontrivial
   multi-element summands, while `X = ∅`, `Y 0 = {0}`, `α 0 = 1` certifies that `X.Nonempty` is
   essential.

## Main declarations

* `Finset.pluennecke_ruzsa_prod_div_prod_le`, `Finset.pluennecke_ruzsa_sum_sub_sum_le`: signed
  multi-summand Plünnecke–Ruzsa inequality in commutative and additive commutative groups.
* `Finset.pluennecke_ruzsa_prod_le`, `Finset.pluennecke_ruzsa_sum_le`: Ruzsa's multi-summand
  Plünnecke–Ruzsa inequality.
* `Finset.pluennecke_ruzsa_prod_mul_pow_le`, `Finset.pluennecke_ruzsa_sum_mul_pow_le`,
  `Finset.pluennecke_ruzsa_card_prod_mul_pow_le`, `Finset.pluennecke_ruzsa_card_sum_mul_pow_le`:
  ratio-free forms in `ℝ` and `ℕ`.
* `Finset.card_mul_self_right_le`, `Finset.card_add_self_right_le`,
  `Finset.card_mul_self_left_le`, `Finset.card_add_self_left_le`: self-sumset bounds `#(B + B)`
  and `#(A + A)` from `#A = #B` and `#(A + B) ≤ K * #A`.
* `Finset.card_pow_div_pow_mul_pow_div_pow_le`,
  `Finset.card_nsmul_sub_nsmul_add_nsmul_sub_nsmul_le`: iterated mixed sum-difference bound
  `#(a • B - b • B + c • A - d • A) ≤ max 1 K ^ (2 * (a + b) + c + d) * #A`.
* `Finset.pow_union_eq_biUnion`, `Finset.nsmul_union_eq_biUnion_range`,
  `Finset.card_pow_union_le`, `Finset.card_nsmul_union_le`: union sumset decomposition and upper
  bound `#(t • (A ∪ B)) ≤ (t + 1) * max 1 K ^ (2 * t) * #A`.
* `Finset.pluennecke_ruzsa_sum_eq_singleton_zero_int`,
  `Finset.not_pluennecke_ruzsa_sum_le_empty_int`: attainment witness on `ℤ` (`X = {0}`) and
  sharpness counterexample for `X.Nonempty` (`X = ∅, Y 0 = {0}, α 0 = 1`).

## References

* Jacob Fox, Sammy Luo, Huy Tuan Pham, Yunkun Zhou, *Small subsets with large sumset: Beyond the
  Cauchy--Davenport bound*, arXiv:2210.07196 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise BigOperators

namespace Finset

section Helpers

private lemma product_add_product {α β : Type*} [Add α] [Add β] [DecidableEq α] [DecidableEq β]
    (S₁ S₂ : Finset α) (T₁ T₂ : Finset β) :
    (S₁ ×ˢ T₁) + (S₂ ×ˢ T₂) = (S₁ + S₂) ×ˢ (T₁ + T₂) := by
  ext ⟨a, b⟩
  simp only [mem_add, mem_product, Prod.exists, Prod.mk_add_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨a₁, b₁, ⟨ha₁, hb₁⟩, a₂, b₂, ⟨ha₂, hb₂⟩, rfl, rfl⟩
    exact ⟨⟨a₁, ha₁, a₂, ha₂, rfl⟩, ⟨b₁, hb₁, b₂, hb₂, rfl⟩⟩
  · rintro ⟨⟨a₁, ha₁, a₂, ha₂, rfl⟩, ⟨b₁, hb₁, b₂, hb₂, rfl⟩⟩
    exact ⟨a₁, b₁, ⟨ha₁, hb₁⟩, a₂, b₂, ⟨ha₂, hb₂⟩, rfl, rfl⟩

private lemma product_sub_product {α β : Type*} [Sub α] [Sub β] [DecidableEq α] [DecidableEq β]
    (S₁ S₂ : Finset α) (T₁ T₂ : Finset β) :
    (S₁ ×ˢ T₁) - (S₂ ×ˢ T₂) = (S₁ - S₂) ×ˢ (T₁ - T₂) := by
  ext ⟨a, b⟩
  simp only [mem_sub, mem_product, Prod.exists, Prod.mk_sub_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨a₁, b₁, ⟨ha₁, hb₁⟩, a₂, b₂, ⟨ha₂, hb₂⟩, rfl, rfl⟩
    exact ⟨⟨a₁, ha₁, a₂, ha₂, rfl⟩, ⟨b₁, hb₁, b₂, hb₂, rfl⟩⟩
  · rintro ⟨⟨a₁, ha₁, a₂, ha₂, rfl⟩, ⟨b₁, hb₁, b₂, hb₂, rfl⟩⟩
    exact ⟨a₁, b₁, ⟨ha₁, hb₁⟩, a₂, b₂, ⟨ha₂, hb₂⟩, rfl, rfl⟩

private lemma sum_product_singleton {α β ι : Type*} [AddCommMonoid α] [AddCommMonoid β]
    [DecidableEq α] [DecidableEq β] (s : Finset ι) (S : ι → Finset α) (g : ι → β) :
    (∑ i ∈ s, S i ×ˢ ({g i} : Finset β)) = (∑ i ∈ s, S i) ×ˢ {∑ i ∈ s, g i} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext ⟨a, b⟩
    simp [Prod.ext_iff]
  | insert x s hx ih =>
    rw [sum_insert hx, ih, product_add_product, singleton_add_singleton, sum_insert hx,
      sum_insert hx]

private lemma sum_subset_card_nsmul {α ι : Type*} [AddCommMonoid α] [DecidableEq α]
    (s : Finset ι) (F : ι → Finset α) (B : Finset α) (hF : ∀ i ∈ s, F i ⊆ B) :
    (∑ i ∈ s, F i) ⊆ (#s) • B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [sum_insert hx, card_insert_of_notMem hx, succ_nsmul']
    exact add_subset_add (hF x (mem_insert_self x s))
      (ih fun i hi ↦ hF i (mem_insert_of_mem hi))

private lemma add_biUnion_right {α ι : Type*} [Add α] [DecidableEq α]
    (A : Finset α) (s : Finset ι) (F : ι → Finset α) :
    A + s.biUnion F = s.biUnion fun i ↦ A + F i := by
  ext x
  simp only [mem_add, mem_biUnion]
  constructor
  · rintro ⟨a, ha, b, ⟨i, hi, hb⟩, rfl⟩
    exact ⟨i, hi, a, ha, b, hb, rfl⟩
  · rintro ⟨i, hi, a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, ⟨i, hi, hb⟩, rfl⟩

@[to_additive]
private lemma biUnion_mul_left {α ι : Type*} [Mul α] [DecidableEq α]
    (s : Finset ι) (F : ι → Finset α) (B : Finset α) :
    (s.biUnion F) * B = s.biUnion fun i ↦ F i * B := by
  ext x
  simp only [mem_mul, mem_biUnion]
  constructor
  · rintro ⟨a, ⟨i, hi, ha⟩, b, hb, rfl⟩
    exact ⟨i, hi, a, ha, b, hb, rfl⟩
  · rintro ⟨i, hi, a, ha, b, hb, rfl⟩
    exact ⟨a, ⟨i, hi, ha⟩, b, hb, rfl⟩

private def unitTag {k : ℕ} {m : Fin k → ℕ} (q : Σ p : Fin k, Fin (m p)) :
    (Σ p : Fin k, Fin (m p)) → ℤ :=
  fun q' ↦ if q' = q then 1 else 0

private lemma unitTag_injective {k : ℕ} {m : Fin k → ℕ} :
    Function.Injective (unitTag (k := k) (m := m)) := by
  intro q₁ q₂ h
  have hq := congr_fun h q₁
  simp only [unitTag, ↓reduceIte] at hq
  split_ifs at hq with heq
  · exact heq
  · omega

private def signedFiberTag {k₁ k₂ : ℕ} {m : Fin (k₁ + k₂) → ℕ}
    (c : (∀ i : Fin k₁, Fin (m (Fin.castAdd k₂ i))) ×
      (∀ j : Fin k₂, Fin (m (Fin.natAdd k₁ j)))) :
    (Σ p : Fin (k₁ + k₂), Fin (m p)) → ℤ :=
  (∑ i : Fin k₁, unitTag ⟨Fin.castAdd k₂ i, c.1 i⟩) -
    (∑ j : Fin k₂, unitTag ⟨Fin.natAdd k₁ j, c.2 j⟩)

private lemma signedFiberTag_apply_castAdd {k₁ k₂ : ℕ} {m : Fin (k₁ + k₂) → ℕ}
    (c : (∀ i : Fin k₁, Fin (m (Fin.castAdd k₂ i))) ×
      (∀ j : Fin k₂, Fin (m (Fin.natAdd k₁ j))))
    (i₀ : Fin k₁) (u : Fin (m (Fin.castAdd k₂ i₀))) :
    signedFiberTag c ⟨Fin.castAdd k₂ i₀, u⟩ = if u = c.1 i₀ then 1 else 0 := by
  simp only [signedFiberTag, Pi.sub_apply, Finset.sum_apply, unitTag]
  have h1 : (∑ i : Fin k₁,
      (if (⟨Fin.castAdd k₂ i₀, u⟩ : Σ p, Fin (m p)) = ⟨Fin.castAdd k₂ i, c.1 i⟩ then (1 : ℤ)
        else 0)) = if u = c.1 i₀ then 1 else 0 := by
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro i _ hi
      rw [ite_eq_right_iff]
      intro heq
      have hfst : Fin.castAdd k₂ i₀ = Fin.castAdd k₂ i := congrArg Sigma.fst heq
      exact absurd (Fin.castAdd_injective k₁ k₂ hfst).symm hi
    · intro hi₀
      exact absurd (mem_univ i₀) hi₀
  have h2 : (∑ j : Fin k₂,
      (if (⟨Fin.castAdd k₂ i₀, u⟩ : Σ p, Fin (m p)) = ⟨Fin.natAdd k₁ j, c.2 j⟩ then (1 : ℤ)
        else 0)) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [ite_eq_right_iff]
    intro heq
    have hval : (Fin.castAdd k₂ i₀).val = (Fin.natAdd k₁ j).val :=
      congrArg (fun q : Σ p, Fin (m p) ↦ q.1.val) heq
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
    omega
  rw [h1, h2, sub_zero]

private lemma signedFiberTag_apply_natAdd {k₁ k₂ : ℕ} {m : Fin (k₁ + k₂) → ℕ}
    (c : (∀ i : Fin k₁, Fin (m (Fin.castAdd k₂ i))) ×
      (∀ j : Fin k₂, Fin (m (Fin.natAdd k₁ j))))
    (j₀ : Fin k₂) (v : Fin (m (Fin.natAdd k₁ j₀))) :
    signedFiberTag c ⟨Fin.natAdd k₁ j₀, v⟩ = -(if v = c.2 j₀ then 1 else 0) := by
  simp only [signedFiberTag, Pi.sub_apply, Finset.sum_apply, unitTag]
  have h1 : (∑ i : Fin k₁,
      (if (⟨Fin.natAdd k₁ j₀, v⟩ : Σ p, Fin (m p)) = ⟨Fin.castAdd k₂ i, c.1 i⟩ then (1 : ℤ)
        else 0)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [ite_eq_right_iff]
    intro heq
    have hval : (Fin.natAdd k₁ j₀).val = (Fin.castAdd k₂ i).val :=
      congrArg (fun q : Σ p, Fin (m p) ↦ q.1.val) heq
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
    omega
  have h2 : (∑ j : Fin k₂,
      (if (⟨Fin.natAdd k₁ j₀, v⟩ : Σ p, Fin (m p)) = ⟨Fin.natAdd k₁ j, c.2 j⟩ then (1 : ℤ)
        else 0)) = if v = c.2 j₀ then 1 else 0 := by
    rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj
      rw [ite_eq_right_iff]
      intro heq
      have hfst : Fin.natAdd k₁ j₀ = Fin.natAdd k₁ j := congrArg Sigma.fst heq
      exact absurd (Fin.natAdd_injective k₂ k₁ hfst).symm hj
    · intro hj₀
      exact absurd (mem_univ j₀) hj₀
  rw [h1, h2, zero_sub]

private lemma signedFiberTag_injective {k₁ k₂ : ℕ} {m : Fin (k₁ + k₂) → ℕ} :
    Function.Injective (signedFiberTag (k₁ := k₁) (k₂ := k₂) (m := m)) := by
  intro c c' h
  ext1
  · funext i₀
    have hi := congr_fun h ⟨Fin.castAdd k₂ i₀, c.1 i₀⟩
    rw [signedFiberTag_apply_castAdd, signedFiberTag_apply_castAdd] at hi
    simp only [↓reduceIte] at hi
    split_ifs at hi with heq
    · exact heq
    · omega
  · funext j₀
    have hj := congr_fun h ⟨Fin.natAdd k₁ j₀, c.2 j₀⟩
    rw [signedFiberTag_apply_natAdd, signedFiberTag_apply_natAdd] at hj
    have hj' : (if c.2 j₀ = c.2 j₀ then (1 : ℤ) else 0) =
        if c.2 j₀ = c'.2 j₀ then 1 else 0 := neg_inj.mp hj
    simp only [↓reduceIte] at hj'
    split_ifs at hj' with heq
    · exact heq
    · omega

private lemma inflation_bound_for_pos {H : Type*} [AddCommGroup H] [DecidableEq H]
    {X : Finset H} (hX : X.Nonempty) {k₁ k₂ : ℕ}
    (Y : Fin k₁ → Finset H) (Z : Fin k₂ → Finset H)
    (α : Fin k₁ → ℝ) (β : Fin k₂ → ℝ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hXY : ∀ i, (#(X + Y i) : ℝ) ≤ α i * (#X : ℝ))
    (hXZ : ∀ j, (#(X + Z j) : ℝ) ≤ β j * (#X : ℝ))
    {T : ℝ} (hT : 0 < T) :
    (#((∑ i : Fin k₁, Y i) - (∑ j : Fin k₂, Z j)) : ℝ) ≤
      ((k₁ + k₂ : ℝ) + (∑ p : Fin (k₁ + k₂), Fin.append α β p) / T) ^ (k₁ + k₂) *
        (∏ p : Fin (k₁ + k₂), Fin.append α β p) * (#X : ℝ) := by
  classical
  let W : Fin (k₁ + k₂) → Finset H := Fin.append Y Z
  let γ : Fin (k₁ + k₂) → ℝ := Fin.append α β
  have hγ_pos : ∀ p : Fin (k₁ + k₂), 0 < γ p := by
    intro p
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) p
    · simpa [γ, Fin.append_left] using hα i
    · simpa [γ, Fin.append_right] using hβ j
  have hXW : ∀ p : Fin (k₁ + k₂), (#(X + W p) : ℝ) ≤ γ p * (#X : ℝ) := by
    intro p
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) p
    · simpa [W, γ, Fin.append_left] using hXY i
    · simpa [W, γ, Fin.append_right] using hXZ j
  let m : Fin (k₁ + k₂) → ℕ := fun p ↦ max 1 ⌈T / γ p⌉₊
  let ι := Σ p : Fin (k₁ + k₂), Fin (m p)
  let A_tilde : Finset (H × (ι → ℤ)) := X ×ˢ {0}
  let B_tilde : Finset (H × (ι → ℤ)) :=
    (Finset.univ : Finset ι).biUnion fun q ↦ (W q.1) ×ˢ {unitTag q}
  have hA_ne : A_tilde.Nonempty := hX.product (singleton_nonempty 0)
  have hA_card : #A_tilde = #X := by
    simp [A_tilde]
  have hAB_card : #(A_tilde + B_tilde) = ∑ p : Fin (k₁ + k₂), m p * #(X + W p) := by
    have hpiece : ∀ q : ι, A_tilde + ((W q.1) ×ˢ {unitTag q}) = (X + W q.1) ×ˢ {unitTag q} := by
      intro q
      dsimp only [A_tilde]
      rw [product_add_product, singleton_add_singleton, zero_add]
    rw [add_biUnion_right, card_biUnion]
    · simp_rw [hpiece, card_product, card_singleton, mul_one]
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp
    · intro q₁ _ q₂ _ hne
      dsimp only [Function.onFun]
      rw [hpiece, hpiece, disjoint_left]
      intro z hz₁ hz₂
      rw [mem_product, mem_singleton] at hz₁ hz₂
      exact hne (unitTag_injective (hz₁.2.symm.trans hz₂.2))
  let CIdx := (∀ i : Fin k₁, Fin (m (Fin.castAdd k₂ i))) ×
    (∀ j : Fin k₂, Fin (m (Fin.natAdd k₁ j)))
  let S_diff : Finset H := (∑ i : Fin k₁, Y i) - (∑ j : Fin k₂, Z j)
  let Fiber : CIdx → Finset (H × (ι → ℤ)) := fun c ↦ S_diff ×ˢ {signedFiberTag c}
  have hFiber_sub : (Finset.univ : Finset CIdx).biUnion Fiber ⊆ k₁ • B_tilde - k₂ • B_tilde := by
    intro z hz
    rw [mem_biUnion] at hz
    obtain ⟨c, _, hzF⟩ := hz
    have hpos_sub : (∑ i : Fin k₁, Y i) ×ˢ {∑ i : Fin k₁, unitTag ⟨Fin.castAdd k₂ i, c.1 i⟩} ⊆
        k₁ • B_tilde := by
      rw [← sum_product_singleton]
      simpa using sum_subset_card_nsmul (Finset.univ : Finset (Fin k₁))
        (fun i ↦ (Y i) ×ˢ {unitTag ⟨Fin.castAdd k₂ i, c.1 i⟩}) B_tilde fun i _ ↦ by
          have hmem : (⟨Fin.castAdd k₂ i, c.1 i⟩ : ι) ∈ (Finset.univ : Finset ι) := mem_univ _
          simpa [B_tilde, W, Fin.append_left] using
            subset_biUnion_of_mem (fun q : ι ↦ (W q.1) ×ˢ {unitTag q}) hmem
    have hneg_sub : (∑ j : Fin k₂, Z j) ×ˢ {∑ j : Fin k₂, unitTag ⟨Fin.natAdd k₁ j, c.2 j⟩} ⊆
        k₂ • B_tilde := by
      rw [← sum_product_singleton]
      simpa using sum_subset_card_nsmul (Finset.univ : Finset (Fin k₂))
        (fun j ↦ (Z j) ×ˢ {unitTag ⟨Fin.natAdd k₁ j, c.2 j⟩}) B_tilde fun j _ ↦ by
          have hmem : (⟨Fin.natAdd k₁ j, c.2 j⟩ : ι) ∈ (Finset.univ : Finset ι) := mem_univ _
          simpa [B_tilde, W, Fin.append_right] using
            subset_biUnion_of_mem (fun q : ι ↦ (W q.1) ×ˢ {unitTag q}) hmem
    have hsub := sub_subset_sub hpos_sub hneg_sub
    rw [product_sub_product, singleton_sub_singleton] at hsub
    exact hsub hzF
  have hFiber_card : (∏ p : Fin (k₁ + k₂), m p) * #S_diff ≤ #(k₁ • B_tilde - k₂ • B_tilde) := by
    calc
      (∏ p : Fin (k₁ + k₂), m p) * #S_diff
        = Fintype.card CIdx * #S_diff := by
          rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
          simp only [Fintype.card_fin]
          rw [← Fin.prod_univ_add]
      _ = ∑ c : CIdx, #(Fiber c) := by
          simp [Fiber]
      _ = #((Finset.univ : Finset CIdx).biUnion Fiber) := by
          rw [card_biUnion]
          intro c₁ _ c₂ _ hne
          dsimp only [Function.onFun]
          rw [disjoint_left]
          intro z hz₁ hz₂
          rw [mem_product, mem_singleton] at hz₁ hz₂
          exact hne (signedFiberTag_injective (hz₁.2.symm.trans hz₂.2))
      _ ≤ #(k₁ • B_tilde - k₂ • B_tilde) := card_le_card hFiber_sub
  have hPR_real : (#(k₁ • B_tilde - k₂ • B_tilde) : ℝ) ≤
      ((#(A_tilde + B_tilde) : ℝ) / (#A_tilde : ℝ)) ^ (k₁ + k₂) * (#A_tilde : ℝ) := by
    have hq : ((#(k₁ • B_tilde - k₂ • B_tilde) : ℚ≥0) : ℝ) ≤
        (((#(A_tilde + B_tilde) : ℚ≥0) / (#A_tilde : ℚ≥0)) ^ (k₁ + k₂) *
          (#A_tilde : ℚ≥0) : ℝ) := by
      exact_mod_cast pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hA_ne B_tilde k₁ k₂
    simpa only [NNRat.cast_mul, NNRat.cast_pow, NNRat.cast_div, NNRat.cast_natCast] using hq
  have hX_pos : (0 : ℝ) < (#X : ℝ) := Nat.cast_pos.mpr hX.card_pos
  have hm_ge : ∀ p : Fin (k₁ + k₂), T / γ p ≤ (m p : ℝ) := by
    intro p
    dsimp only [m]
    calc
      T / γ p ≤ (⌈T / γ p⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ ((max 1 ⌈T / γ p⌉₊ : ℕ) : ℝ) := by exact_mod_cast le_max_right 1 ⌈T / γ p⌉₊
  have hm_le : ∀ p : Fin (k₁ + k₂), (m p : ℝ) ≤ T / γ p + 1 := by
    intro p
    have hdiv_pos : 0 < T / γ p := div_pos hT (hγ_pos p)
    have hm_eq : (m p : ℝ) = max (1 : ℝ) (⌈T / γ p⌉₊ : ℝ) := by simp [m]
    rw [hm_eq]
    exact max_le (by linarith) (Nat.ceil_lt_add_one hdiv_pos.le).le
  have hratio_le : (#(A_tilde + B_tilde) : ℝ) / (#A_tilde : ℝ) ≤
      (k₁ + k₂ : ℝ) * T + ∑ p : Fin (k₁ + k₂), γ p := by
    rw [hA_card, hAB_card, div_le_iff₀ hX_pos]
    push_cast
    calc
      ∑ p : Fin (k₁ + k₂), (m p : ℝ) * (#(X + W p) : ℝ)
        ≤ ∑ p : Fin (k₁ + k₂), (m p : ℝ) * (γ p * (#X : ℝ)) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hXW p) (Nat.cast_nonneg _)
      _ = (∑ p : Fin (k₁ + k₂), (m p : ℝ) * γ p) * (#X : ℝ) := by
          simp_rw [← mul_assoc, ← Finset.sum_mul]
      _ ≤ ((k₁ + k₂ : ℝ) * T + ∑ p : Fin (k₁ + k₂), γ p) * (#X : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ hX_pos.le
          calc
            ∑ p : Fin (k₁ + k₂), (m p : ℝ) * γ p
              ≤ ∑ p : Fin (k₁ + k₂), (T / γ p + 1) * γ p := by
                refine Finset.sum_le_sum fun p _ ↦ ?_
                exact mul_le_mul_of_nonneg_right (hm_le p) (hγ_pos p).le
            _ = ∑ p : Fin (k₁ + k₂), (T + γ p) := by
                refine Finset.sum_congr rfl fun p _ ↦ ?_
                have hne : γ p ≠ 0 := (hγ_pos p).ne'
                field_simp
            _ = (k₁ + k₂ : ℝ) * T + ∑ p : Fin (k₁ + k₂), γ p := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin]
                ring
  have hprod_ge : (T ^ (k₁ + k₂)) / (∏ p : Fin (k₁ + k₂), γ p) ≤
      ∏ p : Fin (k₁ + k₂), (m p : ℝ) := by
    calc
      (T ^ (k₁ + k₂)) / (∏ p : Fin (k₁ + k₂), γ p)
        = ∏ p : Fin (k₁ + k₂), (T / γ p) := by
          rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin]
      _ ≤ ∏ p : Fin (k₁ + k₂), (m p : ℝ) := by
          exact Finset.prod_le_prod₀ (fun p _ ↦ (div_pos hT (hγ_pos p)).le) (fun p _ ↦ hm_ge p)
  have hprod_γ_pos : 0 < ∏ p : Fin (k₁ + k₂), γ p :=
    Finset.prod_pos fun p _ ↦ hγ_pos p
  have hT_pow_pos : 0 < T ^ (k₁ + k₂) := pow_pos hT (k₁ + k₂)
  have hmain_T : ((T ^ (k₁ + k₂)) / (∏ p : Fin (k₁ + k₂), γ p)) * (#S_diff : ℝ) ≤
      ((k₁ + k₂ : ℝ) * T + ∑ p : Fin (k₁ + k₂), γ p) ^ (k₁ + k₂) * (#X : ℝ) := by
    calc
      ((T ^ (k₁ + k₂)) / (∏ p : Fin (k₁ + k₂), γ p)) * (#S_diff : ℝ)
        ≤ (∏ p : Fin (k₁ + k₂), (m p : ℝ)) * (#S_diff : ℝ) :=
          mul_le_mul_of_nonneg_right hprod_ge (Nat.cast_nonneg _)
      _ ≤ (#(k₁ • B_tilde - k₂ • B_tilde) : ℝ) := by exact_mod_cast hFiber_card
      _ ≤ ((#(A_tilde + B_tilde) : ℝ) / (#A_tilde : ℝ)) ^ (k₁ + k₂) * (#A_tilde : ℝ) := hPR_real
      _ ≤ ((k₁ + k₂ : ℝ) * T + ∑ p : Fin (k₁ + k₂), γ p) ^ (k₁ + k₂) * (#X : ℝ) := by
          have hpow := pow_le_pow_left₀ (by positivity) hratio_le (k₁ + k₂)
          rw [hA_card] at hpow ⊢
          exact mul_le_mul_of_nonneg_right hpow hX_pos.le
  have hdiv_pos : 0 < (T ^ (k₁ + k₂)) / (∏ p : Fin (k₁ + k₂), γ p) :=
    div_pos hT_pow_pos hprod_γ_pos
  rw [mul_comm _ (#S_diff : ℝ), ← le_div_iff₀ hdiv_pos] at hmain_T
  refine hmain_T.trans_eq ?_
  have hT_ne : T ≠ 0 := hT.ne'
  have hprod_ne : (∏ p : Fin (k₁ + k₂), γ p) ≠ 0 := hprod_γ_pos.ne'
  have hbase : (k₁ + k₂ : ℝ) * T + ∑ p : Fin (k₁ + k₂), γ p =
      T * ((k₁ + k₂ : ℝ) + (∑ p : Fin (k₁ + k₂), γ p) / T) := by
    field_simp
  rw [hbase, mul_pow]
  dsimp only [γ] at hprod_ne ⊢
  field_simp

private lemma weak_signed_pluennecke_ruzsa {H : Type*} [AddCommGroup H] [DecidableEq H]
    {X : Finset H} (hX : X.Nonempty) {k₁ k₂ : ℕ}
    (Y : Fin k₁ → Finset H) (Z : Fin k₂ → Finset H)
    (α : Fin k₁ → ℝ) (β : Fin k₂ → ℝ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ j, 0 < β j)
    (hXY : ∀ i, (#(X + Y i) : ℝ) ≤ α i * (#X : ℝ))
    (hXZ : ∀ j, (#(X + Z j) : ℝ) ≤ β j * (#X : ℝ)) :
    (#((∑ i : Fin k₁, Y i) - (∑ j : Fin k₂, Z j)) : ℝ) ≤
      ((k₁ + k₂ : ℝ) ^ (k₁ + k₂)) * (∏ i : Fin k₁, α i) * (∏ j : Fin k₂, β j) * (#X : ℝ) := by
  let S_γ : ℝ := ∑ p : Fin (k₁ + k₂), Fin.append α β p
  let P_γ : ℝ := ∏ p : Fin (k₁ + k₂), Fin.append α β p
  have hP_eq : P_γ = (∏ i : Fin k₁, α i) * (∏ j : Fin k₂, β j) := by
    simp only [P_γ]
    rw [Fin.prod_univ_add]
    simp [Fin.append_left, Fin.append_right]
  have hseq : ∀ n : ℕ, 1 ≤ n →
      (#((∑ i : Fin k₁, Y i) - (∑ j : Fin k₂, Z j)) : ℝ) ≤
        ((k₁ + k₂ : ℝ) + S_γ / (n : ℝ)) ^ (k₁ + k₂) * P_γ * (#X : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact inflation_bound_for_pos hX Y Z α β hα hβ hXY hXZ hn_pos
  have htend_div : Filter.Tendsto (fun n : ℕ ↦ S_γ / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat S_γ
  have htend : Filter.Tendsto
      (fun n : ℕ ↦ ((k₁ + k₂ : ℝ) + S_γ / (n : ℝ)) ^ (k₁ + k₂) * P_γ * (#X : ℝ))
      Filter.atTop
      (nhds ((((k₁ + k₂ : ℝ) + 0) ^ (k₁ + k₂)) * P_γ * (#X : ℝ))) :=
    (((tendsto_const_nhds.add htend_div).pow (k₁ + k₂)).mul_const P_γ).mul_const (#X : ℝ)
  have hlim := ge_of_tendsto htend ((Filter.eventually_ge_atTop 1).mono hseq)
  simpa [add_zero, hP_eq, mul_assoc] using hlim

private lemma piFinset_const_add {G : Type*} [AddCommGroup G] [DecidableEq G]
    (N : ℕ) (S T : Finset G) :
    (Fintype.piFinset fun _ : Fin N ↦ S) + (Fintype.piFinset fun _ : Fin N ↦ T) =
      Fintype.piFinset fun _ : Fin N ↦ (S + T) := by
  ext f
  constructor
  · intro hf
    obtain ⟨g, hg, h, hh, rfl⟩ := mem_add.mp hf
    rw [Fintype.mem_piFinset] at hg hh ⊢
    intro i
    exact add_mem_add (hg i) (hh i)
  · intro hf
    rw [Fintype.mem_piFinset] at hf
    have hex : ∀ i : Fin N, ∃ s, s ∈ S ∧ ∃ t, t ∈ T ∧ s + t = f i :=
      fun i ↦ by simpa only [mem_add] using hf i
    choose g hg h hh hgh using hex
    exact mem_add.mpr ⟨g, Fintype.mem_piFinset.mpr hg, h, Fintype.mem_piFinset.mpr hh, funext hgh⟩

private lemma piFinset_const_sub {G : Type*} [AddCommGroup G] [DecidableEq G]
    (N : ℕ) (S T : Finset G) :
    (Fintype.piFinset fun _ : Fin N ↦ S) - (Fintype.piFinset fun _ : Fin N ↦ T) =
      Fintype.piFinset fun _ : Fin N ↦ (S - T) := by
  ext f
  constructor
  · intro hf
    obtain ⟨g, hg, h, hh, rfl⟩ := mem_sub.mp hf
    rw [Fintype.mem_piFinset] at hg hh ⊢
    intro i
    exact sub_mem_sub (hg i) (hh i)
  · intro hf
    rw [Fintype.mem_piFinset] at hf
    have hex : ∀ i : Fin N, ∃ s, s ∈ S ∧ ∃ t, t ∈ T ∧ s - t = f i :=
      fun i ↦ by simpa only [mem_sub] using hf i
    choose g hg h hh hgh using hex
    exact mem_sub.mpr ⟨g, Fintype.mem_piFinset.mpr hg, h, Fintype.mem_piFinset.mpr hh, funext hgh⟩

private lemma piFinset_const_sum {G ι : Type*} [AddCommGroup G] [DecidableEq G]
    (N : ℕ) (s : Finset ι) (F : ι → Finset G) :
    (∑ i ∈ s, Fintype.piFinset fun _ : Fin N ↦ F i) =
      Fintype.piFinset fun _ : Fin N ↦ (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext f
    simp [funext_iff]
  | insert x s hx ih =>
    rw [sum_insert hx, ih, piFinset_const_add, sum_insert hx]

private lemma le_of_pow_le_mul_pow {A B C : ℝ} (hB : 0 < B)
    (h : ∀ N : ℕ, 1 ≤ N → A ^ N ≤ C * B ^ N) : A ≤ B := by
  by_contra! hlt
  have hA : 0 < A := hB.trans hlt
  have hratio_lt : B / A < 1 := (div_lt_one hA).mpr hlt
  have hratio_nn : 0 ≤ B / A := div_nonneg hB.le hA.le
  have htend := (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt).const_mul C
  have hbound : ∀ N : ℕ, 1 ≤ N → (1 : ℝ) ≤ C * (B / A) ^ N := by
    intro N hN
    rw [div_pow, ← mul_div_assoc, one_le_div (pow_pos hA N)]
    exact h N hN
  have hle : (1 : ℝ) ≤ C * 0 :=
    ge_of_tendsto htend ((Filter.eventually_ge_atTop 1).mono hbound)
  linarith

private lemma sum_eq_empty_of_mem {G ι : Type*} [AddCommGroup G] [DecidableEq G]
    {s : Finset ι} {F : ι → Finset G} {i₀ : ι} (hi₀ : i₀ ∈ s) (hempty : F i₀ = ∅) :
    ∑ i ∈ s, F i = ∅ := by
  classical
  rw [← Finset.add_sum_erase s F hi₀, hempty, empty_add]

private def toAddFinset {G : Type*} (S : Finset G) : Finset (Additive G) :=
  S.map Additive.ofMul.toEmbedding

private lemma card_toAddFinset {G : Type*} (S : Finset G) :
    #(toAddFinset S) = #S :=
  card_map _

private lemma toAddFinset_mul {G : Type*} [CommGroup G] [DecidableEq G] (S T : Finset G) :
    toAddFinset (S * T) = toAddFinset S + toAddFinset T := by
  ext x
  simp only [toAddFinset, mem_map, Equiv.coe_toEmbedding, mem_mul, mem_add]
  constructor
  · rintro ⟨_, ⟨s, hs, t, ht, rfl⟩, rfl⟩
    exact ⟨Additive.ofMul s, ⟨s, hs, rfl⟩, Additive.ofMul t, ⟨t, ht, rfl⟩, ofMul_mul s t⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨s * t, ⟨s, hs, t, ht, rfl⟩, (ofMul_mul s t).symm⟩

private lemma toAddFinset_div {G : Type*} [CommGroup G] [DecidableEq G] (S T : Finset G) :
    toAddFinset (S / T) = toAddFinset S - toAddFinset T := by
  ext x
  simp only [toAddFinset, mem_map, Equiv.coe_toEmbedding, mem_div, mem_sub]
  constructor
  · rintro ⟨_, ⟨s, hs, t, ht, rfl⟩, rfl⟩
    exact ⟨Additive.ofMul s, ⟨s, hs, rfl⟩, Additive.ofMul t, ⟨t, ht, rfl⟩, ofMul_div s t⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨s / t, ⟨s, hs, t, ht, rfl⟩, (ofMul_div s t).symm⟩

private lemma toAddFinset_prod {G ι : Type*} [CommGroup G] [DecidableEq G]
    (s : Finset ι) (f : ι → Finset G) :
    toAddFinset (∏ i ∈ s, f i) = ∑ i ∈ s, toAddFinset (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext x
    simp [toAddFinset]
  | insert a s ha ih =>
    rw [prod_insert ha, toAddFinset_mul, ih, sum_insert ha]

@[to_additive]
private lemma mul_inv_distrib {G : Type*} [CommGroup G] [DecidableEq G] (S T : Finset G) :
    (S * T)⁻¹ = S⁻¹ * T⁻¹ := by
  ext x
  simp only [mem_inv, mem_mul]
  constructor
  · rintro ⟨_, ⟨s, hs, t, ht, rfl⟩, rfl⟩
    exact ⟨s⁻¹, ⟨s, hs, rfl⟩, t⁻¹, ⟨t, ht, rfl⟩, (mul_inv s t).symm⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨s * t, ⟨s, hs, t, ht, rfl⟩, mul_inv s t⟩

end Helpers

section MultiSummandPlunneckeAdd

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- **Ruzsa's signed multi-summand Plünnecke–Ruzsa inequality** (additive form): if `X` is a
nonempty finite subset of an additive commutative group `G` and `Y : Fin k₁ → Finset G`,
`Z : Fin k₂ → Finset G` satisfy `#(X + Y i) ≤ α i * #X` and `#(X + Z j) ≤ β j * #X`, then
`#((∑ i, Y i) - (∑ j, Z j)) ≤ (∏ i, α i) * (∏ j, β j) * #X`. -/
theorem pluennecke_ruzsa_sum_sub_sum_le {X : Finset G} (hX : X.Nonempty) {k₁ k₂ : ℕ}
    (Y : Fin k₁ → Finset G) (Z : Fin k₂ → Finset G) (α : Fin k₁ → ℝ) (β : Fin k₂ → ℝ)
    (hXY : ∀ i, (#(X + Y i) : ℝ) ≤ α i * (#X : ℝ))
    (hXZ : ∀ j, (#(X + Z j) : ℝ) ≤ β j * (#X : ℝ)) :
    (#((∑ i : Fin k₁, Y i) - (∑ j : Fin k₂, Z j)) : ℝ) ≤
      (∏ i : Fin k₁, α i) * (∏ j : Fin k₂, β j) * (#X : ℝ) := by
  have hX_pos : (0 : ℝ) < (#X : ℝ) := Nat.cast_pos.mpr hX.card_pos
  have hα_nn : ∀ i, 0 ≤ α i := fun i ↦
    nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans (hXY i)) hX_pos
  have hβ_nn : ∀ j, 0 ≤ β j := fun j ↦
    nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans (hXZ j)) hX_pos
  by_cases hk : k₁ = 0 ∧ k₂ = 0
  · obtain ⟨rfl, rfl⟩ := hk
    have hX_ge_one : (1 : ℝ) ≤ (#X : ℝ) := by exact_mod_cast hX.card_pos
    simpa using hX_ge_one
  · by_cases hemptyY : ∃ i, Y i = ∅
    · obtain ⟨i₀, hi₀⟩ := hemptyY
      rw [sum_eq_empty_of_mem (mem_univ i₀) hi₀, empty_sub, card_empty, Nat.cast_zero]
      exact mul_nonneg
        (mul_nonneg (Finset.prod_nonneg fun i _ ↦ hα_nn i)
          (Finset.prod_nonneg fun j _ ↦ hβ_nn j))
        hX_pos.le
    · by_cases hemptyZ : ∃ j, Z j = ∅
      · obtain ⟨j₀, hj₀⟩ := hemptyZ
        rw [sum_eq_empty_of_mem (mem_univ j₀) hj₀, sub_empty, card_empty, Nat.cast_zero]
        exact mul_nonneg
          (mul_nonneg (Finset.prod_nonneg fun i _ ↦ hα_nn i)
            (Finset.prod_nonneg fun j _ ↦ hβ_nn j))
          hX_pos.le
      · push Not at hemptyY hemptyZ
        have hα_pos : ∀ i, 0 < α i := by
          intro i
          have hne : (X + Y i).Nonempty := hX.add (hemptyY i)
          have hpos : (0 : ℝ) < (#(X + Y i) : ℝ) := Nat.cast_pos.mpr hne.card_pos
          exact pos_of_mul_pos_left (hpos.trans_le (hXY i)) hX_pos.le
        have hβ_pos : ∀ j, 0 < β j := by
          intro j
          have hne : (X + Z j).Nonempty := hX.add (hemptyZ j)
          have hpos : (0 : ℝ) < (#(X + Z j) : ℝ) := Nat.cast_pos.mpr hne.card_pos
          exact pos_of_mul_pos_left (hpos.trans_le (hXZ j)) hX_pos.le
        have hB_pos : 0 < (∏ i : Fin k₁, α i) * (∏ j : Fin k₂, β j) * (#X : ℝ) :=
          mul_pos (mul_pos (Finset.prod_pos fun i _ ↦ hα_pos i)
            (Finset.prod_pos fun j _ ↦ hβ_pos j)) hX_pos
        refine le_of_pow_le_mul_pow (C := ((k₁ + k₂ : ℝ) ^ (k₁ + k₂))) hB_pos fun N _ ↦ ?_
        let XN : Finset (Fin N → G) := Fintype.piFinset fun _ : Fin N ↦ X
        let YN : Fin k₁ → Finset (Fin N → G) := fun i ↦ Fintype.piFinset fun _ : Fin N ↦ Y i
        let ZN : Fin k₂ → Finset (Fin N → G) := fun j ↦ Fintype.piFinset fun _ : Fin N ↦ Z j
        obtain ⟨x₀, hx₀⟩ := hX
        have hXN_ne : XN.Nonempty :=
          ⟨fun _ ↦ x₀, Fintype.mem_piFinset.mpr fun _ ↦ hx₀⟩
        have hXN_card : (#XN : ℝ) = (#X : ℝ) ^ N := by
          simp [XN, Fintype.card_piFinset]
        have hXYN : ∀ i, (#(XN + YN i) : ℝ) ≤ (α i) ^ N * (#XN : ℝ) := by
          intro i
          have heq : XN + YN i = Fintype.piFinset fun _ : Fin N ↦ (X + Y i) :=
            piFinset_const_add N X (Y i)
          rw [heq, Fintype.card_piFinset, Finset.prod_const, Finset.card_fin, Nat.cast_pow,
            hXN_card, ← mul_pow]
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hXY i) N
        have hXZN : ∀ j, (#(XN + ZN j) : ℝ) ≤ (β j) ^ N * (#XN : ℝ) := by
          intro j
          have heq : XN + ZN j = Fintype.piFinset fun _ : Fin N ↦ (X + Z j) :=
            piFinset_const_add N X (Z j)
          rw [heq, Fintype.card_piFinset, Finset.prod_const, Finset.card_fin, Nat.cast_pow,
            hXN_card, ← mul_pow]
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hXZ j) N
        have hweak := weak_signed_pluennecke_ruzsa hXN_ne YN ZN
          (fun i ↦ (α i) ^ N) (fun j ↦ (β j) ^ N)
          (fun i ↦ pow_pos (hα_pos i) N) (fun j ↦ pow_pos (hβ_pos j) N) hXYN hXZN
        have hLHS : (#((∑ i : Fin k₁, YN i) - (∑ j : Fin k₂, ZN j)) : ℝ) =
            (#((∑ i : Fin k₁, Y i) - (∑ j : Fin k₂, Z j)) : ℝ) ^ N := by
          have heq : (∑ i : Fin k₁, YN i) - (∑ j : Fin k₂, ZN j) =
              Fintype.piFinset fun _ : Fin N ↦ ((∑ i : Fin k₁, Y i) - (∑ j : Fin k₂, Z j)) := by
            rw [piFinset_const_sum, piFinset_const_sum, piFinset_const_sub]
          rw [heq, Fintype.card_piFinset, Finset.prod_const, Finset.card_fin, Nat.cast_pow]
        rw [hLHS, Finset.prod_pow, Finset.prod_pow, hXN_card] at hweak
        refine hweak.trans_eq ?_
        ring

end MultiSummandPlunneckeAdd

section MultiSummandPlunnecke

variable {G : Type*} [CommGroup G] [DecidableEq G]

/-- **Ruzsa's signed multi-summand Plünnecke–Ruzsa inequality** (multiplicative form): if `X` is a
nonempty finite subset of a commutative group `G` and `Y : Fin k₁ → Finset G`,
`Z : Fin k₂ → Finset G` satisfy `#(X * Y i) ≤ α i * #X` and `#(X * Z j) ≤ β j * #X`, then
`#((∏ i, Y i) / (∏ j, Z j)) ≤ (∏ i, α i) * (∏ j, β j) * #X`. -/
@[to_additive existing]
theorem pluennecke_ruzsa_prod_div_prod_le {X : Finset G} (hX : X.Nonempty) {k₁ k₂ : ℕ}
    (Y : Fin k₁ → Finset G) (Z : Fin k₂ → Finset G) (α : Fin k₁ → ℝ) (β : Fin k₂ → ℝ)
    (hXY : ∀ i, (#(X * Y i) : ℝ) ≤ α i * (#X : ℝ))
    (hXZ : ∀ j, (#(X * Z j) : ℝ) ≤ β j * (#X : ℝ)) :
    (#((∏ i : Fin k₁, Y i) / (∏ j : Fin k₂, Z j)) : ℝ) ≤
      (∏ i : Fin k₁, α i) * (∏ j : Fin k₂, β j) * (#X : ℝ) := by
  have hX' : (toAddFinset X).Nonempty := map_nonempty.mpr hX
  have hXY' : ∀ i, (#(toAddFinset X + toAddFinset (Y i)) : ℝ) ≤ α i * (#(toAddFinset X) : ℝ) := by
    intro i
    rw [← toAddFinset_mul, card_toAddFinset, card_toAddFinset]
    exact hXY i
  have hXZ' : ∀ j, (#(toAddFinset X + toAddFinset (Z j)) : ℝ) ≤ β j * (#(toAddFinset X) : ℝ) := by
    intro j
    rw [← toAddFinset_mul, card_toAddFinset, card_toAddFinset]
    exact hXZ j
  have h := pluennecke_ruzsa_sum_sub_sum_le hX'
    (fun i ↦ toAddFinset (Y i)) (fun j ↦ toAddFinset (Z j)) α β hXY' hXZ'
  rwa [← toAddFinset_prod, ← toAddFinset_prod, ← toAddFinset_div, card_toAddFinset,
    card_toAddFinset] at h

/-- **Ruzsa's multi-summand Plünnecke–Ruzsa inequality** (multiplicative form): if `X` is a
nonempty finite subset of a commutative group `G` and `Y : Fin k → Finset G` satisfies
`#(X * Y i) ≤ α i * #X` for every `i`, then `#(∏ i, Y i) ≤ (∏ i, α i) * #X`. -/
@[to_additive
/-- **Ruzsa's multi-summand Plünnecke–Ruzsa inequality** (additive form): if `X` is a nonempty
finite subset of an additive commutative group `G` and `Y : Fin k → Finset G` satisfies
`#(X + Y i) ≤ α i * #X` for every `i`, then `#(∑ i, Y i) ≤ (∏ i, α i) * #X`. -/]
theorem pluennecke_ruzsa_prod_le {X : Finset G} (hX : X.Nonempty) {k : ℕ}
    (Y : Fin k → Finset G) (α : Fin k → ℝ)
    (hXY : ∀ i, (#(X * Y i) : ℝ) ≤ α i * (#X : ℝ)) :
    (#(∏ i : Fin k, Y i) : ℝ) ≤ (∏ i : Fin k, α i) * (#X : ℝ) := by
  have h := pluennecke_ruzsa_prod_div_prod_le hX Y (Fin.elim0 : Fin 0 → Finset G)
    α (Fin.elim0 : Fin 0 → ℝ) hXY (fun j ↦ j.elim0)
  simpa using h

/-- **Ratio-free multi-summand Plünnecke–Ruzsa inequality** in `ℝ` (multiplicative form): for any
nonempty finite subset `X` of a commutative group `G` and any family `Y : Fin k → Finset G`,
`#(∏ i, Y i) * #X ^ k ≤ #X * ∏ i, #(X * Y i)`. -/
@[to_additive pluennecke_ruzsa_sum_mul_pow_le
/-- **Ratio-free multi-summand Plünnecke–Ruzsa inequality** in `ℝ` (additive form): for any
nonempty finite subset `X` of an additive commutative group `G` and any family
`Y : Fin k → Finset G`, `#(∑ i, Y i) * #X ^ k ≤ #X * ∏ i, #(X + Y i)`. -/]
theorem pluennecke_ruzsa_prod_mul_pow_le {X : Finset G} (hX : X.Nonempty) {k : ℕ}
    (Y : Fin k → Finset G) :
    (#(∏ i : Fin k, Y i) : ℝ) * (#X : ℝ) ^ k ≤ (#X : ℝ) * ∏ i : Fin k, (#(X * Y i) : ℝ) := by
  have hX_pos : (0 : ℝ) < (#X : ℝ) := Nat.cast_pos.mpr hX.card_pos
  have h := pluennecke_ruzsa_prod_le hX Y (fun i ↦ (#(X * Y i) : ℝ) / (#X : ℝ)) fun i ↦ by
    rw [div_mul_cancel₀ _ hX_pos.ne']
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin] at h
  have hpow_pos : (0 : ℝ) < (#X : ℝ) ^ k := pow_pos hX_pos k
  calc
    (#(∏ i : Fin k, Y i) : ℝ) * (#X : ℝ) ^ k
      ≤ ((∏ i : Fin k, (#(X * Y i) : ℝ)) / (#X : ℝ) ^ k * (#X : ℝ)) * (#X : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right h hpow_pos.le
    _ = (#X : ℝ) * ∏ i : Fin k, (#(X * Y i) : ℝ) := by
        have hne : (#X : ℝ) ^ k ≠ 0 := hpow_pos.ne'
        field_simp

/-- **Ratio-free multi-summand Plünnecke–Ruzsa inequality** in `ℕ` (multiplicative form): for any
nonempty finite subset `X` of a commutative group `G` and any family `Y : Fin k → Finset G`,
`#(∏ i, Y i) * #X ^ k ≤ #X * ∏ i, #(X * Y i)`. -/
@[to_additive pluennecke_ruzsa_card_sum_mul_pow_le
/-- **Ratio-free multi-summand Plünnecke–Ruzsa inequality** in `ℕ` (additive form): for any
nonempty finite subset `X` of an additive commutative group `G` and any family
`Y : Fin k → Finset G`, `#(∑ i, Y i) * #X ^ k ≤ #X * ∏ i, #(X + Y i)`. -/]
theorem pluennecke_ruzsa_card_prod_mul_pow_le {X : Finset G} (hX : X.Nonempty) {k : ℕ}
    (Y : Fin k → Finset G) :
    #(∏ i : Fin k, Y i) * #X ^ k ≤ #X * ∏ i : Fin k, #(X * Y i) := by
  have h := pluennecke_ruzsa_prod_mul_pow_le hX Y
  exact_mod_cast h

end MultiSummandPlunnecke

section UnionExpansion

variable {G : Type*} [CommMonoid G] [DecidableEq G]

/-- Binomial-type expansion of an iterated productset of a union in a commutative monoid:
`(A ∪ B) ^ t = (Finset.range (t + 1)).biUnion fun i ↦ A ^ i * B ^ (t - i)`. -/
@[to_additive nsmul_union_eq_biUnion_range
/-- Binomial-type expansion of an iterated sumset of a union in an additive commutative monoid:
`t • (A ∪ B) = (Finset.range (t + 1)).biUnion fun i ↦ i • A + (t - i) • B`. -/]
theorem pow_union_eq_biUnion (A B : Finset G) (t : ℕ) :
    (A ∪ B) ^ t = (Finset.range (t + 1)).biUnion fun i ↦ A ^ i * B ^ (t - i) := by
  induction t with
  | zero =>
    simp
  | succ t ih =>
    rw [pow_succ, ih, mul_union, biUnion_mul_left, biUnion_mul_left]
    ext x
    simp only [mem_union, mem_biUnion, mem_range]
    constructor
    · rintro (⟨i, hi, hxi⟩ | ⟨i, hi, hxi⟩)
      · refine ⟨i + 1, by omega, ?_⟩
        have hsub : t + 1 - (i + 1) = t - i := by omega
        rw [hsub, pow_succ]
        simpa [mul_assoc, mul_left_comm, mul_comm] using hxi
      · refine ⟨i, by omega, ?_⟩
        have hsub : t + 1 - i = t - i + 1 := by omega
        rwa [hsub, pow_succ, ← mul_assoc]
    · rintro ⟨j, hj, hxj⟩
      rcases j with _ | i
      · right
        refine ⟨0, by omega, ?_⟩
        simpa [pow_succ, ← mul_assoc] using hxj
      · left
        refine ⟨i, by omega, ?_⟩
        have hsub : t + 1 - (i + 1) = t - i := by omega
        rw [hsub, pow_succ] at hxj
        simpa [mul_assoc, mul_left_comm, mul_comm] using hxj

end UnionExpansion

section IteratedCorollaries

variable {G : Type*} [CommGroup G] [DecidableEq G]

/-- If `A` is a nonempty finite subset of a commutative group `G` and `#(A * B) ≤ K * #A`, then
`#(B * B) ≤ K ^ 2 * #A`. -/
@[to_additive
/-- If `A` is a nonempty finite subset of an additive commutative group `G` and
`#(A + B) ≤ K * #A`, then `#(B + B) ≤ K ^ 2 * #A`. -/]
theorem card_mul_self_right_le {A B : Finset G} (hA : A.Nonempty) {K : ℝ}
    (hK : (#(A * B) : ℝ) ≤ K * (#A : ℝ)) :
    (#(B * B) : ℝ) ≤ K ^ 2 * (#A : ℝ) := by
  have h := pluennecke_ruzsa_prod_le hA (fun _ : Fin 2 ↦ B) (fun _ : Fin 2 ↦ K) (fun _ ↦ hK)
  simpa [Fin.prod_univ_two, sq] using h

/-- If `A, B ⊆ G` satisfy `A.Nonempty`, `#A = #B`, and `#(A * B) ≤ K * #A`, then
`#(A * A) ≤ K ^ 2 * #A`. -/
@[to_additive
/-- If `A, B ⊆ G` satisfy `A.Nonempty`, `#A = #B`, and `#(A + B) ≤ K * #A`, then
`#(A + A) ≤ K ^ 2 * #A`. -/]
theorem card_mul_self_left_le {A B : Finset G} (hA : A.Nonempty) (hAB : #A = #B)
    {K : ℝ} (hK : (#(A * B) : ℝ) ≤ K * (#A : ℝ)) :
    (#(A * A) : ℝ) ≤ K ^ 2 * (#A : ℝ) := by
  have hB : B.Nonempty := card_pos.mp (hAB ▸ hA.card_pos)
  have hBA : (#(B * A) : ℝ) ≤ K * (#B : ℝ) := by
    rwa [mul_comm B A, ← hAB]
  simpa [hAB] using card_mul_self_right_le hB hBA

/-- If `A, B ⊆ G` satisfy `A.Nonempty`, `#A = #B`, and `#(A * B) ≤ K * #A`, then for all
`a, b, c, d : ℕ`,
`#(B ^ a / B ^ b * A ^ c / A ^ d) ≤ max 1 K ^ (2 * (a + b) + c + d) * #A`. -/
@[to_additive
/-- If `A, B ⊆ G` satisfy `A.Nonempty`, `#A = #B`, and `#(A + B) ≤ K * #A`, then for all
`a, b, c, d : ℕ`,
`#(a • B - b • B + c • A - d • A) ≤ max 1 K ^ (2 * (a + b) + c + d) * #A`. -/]
theorem card_pow_div_pow_mul_pow_div_pow_le {A B : Finset G} (hA : A.Nonempty) (hAB : #A = #B)
    {K : ℝ} (hK : (#(A * B) : ℝ) ≤ K * (#A : ℝ)) (a b c d : ℕ) :
    (#(B ^ a / B ^ b * A ^ c / A ^ d) : ℝ) ≤ max 1 K ^ (2 * (a + b) + c + d) * (#A : ℝ) := by
  have hB : B.Nonempty := card_pos.mp (hAB ▸ hA.card_pos)
  have hA_pos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hK_nn : 0 ≤ K := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hK) hA_pos
  let M : ℝ := max 1 K
  have hKM : K ≤ M := le_max_right 1 K
  have hBB : (#(B * B) : ℝ) ≤ M ^ 2 * (#B : ℝ) := by
    calc
      (#(B * B) : ℝ) ≤ K ^ 2 * (#A : ℝ) := card_mul_self_right_le hA hK
      _ ≤ M ^ 2 * (#A : ℝ) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hK_nn hKM 2) hA_pos.le
      _ = M ^ 2 * (#B : ℝ) := by rw [hAB]
  have hBA : (#(B * A) : ℝ) ≤ M * (#B : ℝ) := by
    calc
      (#(B * A) : ℝ) = (#(A * B) : ℝ) := by rw [mul_comm]
      _ ≤ K * (#A : ℝ) := hK
      _ ≤ M * (#A : ℝ) := mul_le_mul_of_nonneg_right hKM hA_pos.le
      _ = M * (#B : ℝ) := by rw [hAB]
  let Y : Fin (a + c) → Finset G := Fin.append (fun _ : Fin a ↦ B) (fun _ : Fin c ↦ A)
  let Z : Fin (b + d) → Finset G := Fin.append (fun _ : Fin b ↦ B) (fun _ : Fin d ↦ A)
  let α : Fin (a + c) → ℝ := Fin.append (fun _ : Fin a ↦ M ^ 2) (fun _ : Fin c ↦ M)
  let β : Fin (b + d) → ℝ := Fin.append (fun _ : Fin b ↦ M ^ 2) (fun _ : Fin d ↦ M)
  have hBY : ∀ i, (#(B * Y i) : ℝ) ≤ α i * (#B : ℝ) := by
    intro i
    refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) i
    · simpa [Y, α, Fin.append_left] using hBB
    · simpa [Y, α, Fin.append_right] using hBA
  have hBZ : ∀ j, (#(B * Z j) : ℝ) ≤ β j * (#B : ℝ) := by
    intro j
    refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) j
    · simpa [Z, β, Fin.append_left] using hBB
    · simpa [Z, β, Fin.append_right] using hBA
  have hPR := pluennecke_ruzsa_prod_div_prod_le hB Y Z α β hBY hBZ
  have hprodY : (∏ i : Fin (a + c), Y i) = B ^ a * A ^ c := by
    rw [Fin.prod_univ_add]
    simp [Y, Fin.append_left, Fin.append_right]
  have hprodZ : (∏ j : Fin (b + d), Z j) = B ^ b * A ^ d := by
    rw [Fin.prod_univ_add]
    simp [Z, Fin.append_left, Fin.append_right]
  have hset_eq : (B ^ a * A ^ c) / (B ^ b * A ^ d) = B ^ a / B ^ b * A ^ c / A ^ d := by
    simp only [div_eq_mul_inv, mul_inv_distrib]
    ac_rfl
  have hprodα : (∏ i : Fin (a + c), α i) = (M ^ 2) ^ a * M ^ c := by
    rw [Fin.prod_univ_add]
    simp [α, Fin.append_left, Fin.append_right]
  have hprodβ : (∏ j : Fin (b + d), β j) = (M ^ 2) ^ b * M ^ d := by
    rw [Fin.prod_univ_add]
    simp [β, Fin.append_left, Fin.append_right]
  rw [hprodY, hprodZ, hset_eq, hprodα, hprodβ, ← hAB] at hPR
  refine hPR.trans_eq ?_
  simp only [M, ← pow_mul, ← pow_add]
  ring_nf

/-- If `A, B ⊆ G` satisfy `A.Nonempty`, `#A = #B`, and `#(A * B) ≤ K * #A`, then for every
`t : ℕ`, `#((A ∪ B) ^ t) ≤ (t + 1) * max 1 K ^ (2 * t) * #A`. -/
@[to_additive
/-- If `A, B ⊆ G` satisfy `A.Nonempty`, `#A = #B`, and `#(A + B) ≤ K * #A`, then for every
`t : ℕ`, `#(t • (A ∪ B)) ≤ (t + 1) * max 1 K ^ (2 * t) * #A`. -/]
theorem card_pow_union_le {A B : Finset G} (hA : A.Nonempty) (hAB : #A = #B)
    {K : ℝ} (hK : (#(A * B) : ℝ) ≤ K * (#A : ℝ)) (t : ℕ) :
    (#((A ∪ B) ^ t) : ℝ) ≤ ((t : ℝ) + 1) * max 1 K ^ (2 * t) * (#A : ℝ) := by
  rw [pow_union_eq_biUnion]
  calc
    (#((Finset.range (t + 1)).biUnion fun i ↦ A ^ i * B ^ (t - i)) : ℝ)
      ≤ ∑ i ∈ Finset.range (t + 1), (#(A ^ i * B ^ (t - i)) : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ _i ∈ Finset.range (t + 1), (max 1 K ^ (2 * t) * (#A : ℝ)) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hle : i ≤ t := Nat.lt_succ_iff.mp (mem_range.mp hi)
        have hrew : A ^ i * B ^ (t - i) = B ^ (t - i) / B ^ 0 * A ^ i / A ^ 0 := by
          simp [mul_comm]
        rw [hrew]
        refine (card_pow_div_pow_mul_pow_div_pow_le hA hAB hK (t - i) 0 i 0).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        exact pow_le_pow_right₀ (le_max_left 1 K) (by omega)
    _ = ((t : ℝ) + 1) * max 1 K ^ (2 * t) * (#A : ℝ) := by
        rw [Finset.sum_const, Finset.card_range]
        ring

end IteratedCorollaries

section Witnesses

/-- Attainment witness on `ℤ` at `X = {0}`: for `Y 0 = {0, 1}`, `Y 1 = {0, 2}`, and `α = 2`,
`#(X + Y i) = 2 = α i * #X` and `#(Y 0 + Y 1) = #{0, 1, 2, 3} = 4 = (∏ i, α i) * #X`, showing that
Ruzsa's multi-summand Plünnecke–Ruzsa inequality holds with exact equality. -/
theorem pluennecke_ruzsa_sum_eq_singleton_zero_int :
    let X : Finset ℤ := {0}
    let Y : Fin 2 → Finset ℤ := fun i ↦ if i = 0 then {0, 1} else {0, 2}
    let α : Fin 2 → ℝ := fun _ ↦ 2
    X.Nonempty ∧ (∀ i, (#(X + Y i) : ℝ) ≤ α i * (#X : ℝ)) ∧
      #(∑ i : Fin 2, Y i) = 4 ∧
      (#(∑ i : Fin 2, Y i) : ℝ) = (∏ i : Fin 2, α i) * (#X : ℝ) := by
  dsimp only
  have hsum : (∑ i : Fin 2, (if i = 0 then ({0, 1} : Finset ℤ) else {0, 2})) = {0, 1, 2, 3} := by
    rw [Fin.sum_univ_two]
    decide
  refine ⟨singleton_nonempty 0, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · have hc : #({(0 : ℤ)} + ({0, 1} : Finset ℤ)) = 2 := by decide
      simp only [Fin.zero_eta, ↓reduceIte, card_singleton, Nat.cast_one, mul_one]
      exact_mod_cast hc.le
    · have hc : #({(0 : ℤ)} + ({0, 2} : Finset ℤ)) = 2 := by decide
      simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, card_singleton, Nat.cast_one, mul_one]
      exact_mod_cast hc.le
  · rw [hsum]
    decide
  · rw [hsum, Fin.prod_univ_two]
    have hc4 : #({0, 1, 2, 3} : Finset ℤ) = 4 := by decide
    rw [hc4, card_singleton]
    norm_num

/-- Sharpness counterexample on `ℤ` showing that `X.Nonempty` is essential in Ruzsa's
multi-summand Plünnecke–Ruzsa inequality: for `X = ∅`, `Y 0 = {0}`, and `α 0 = 1`, the hypothesis
`#(X + Y i) ≤ α i * #X` holds (`0 ≤ 1 * 0`), whereas `#(∑ i, Y i) = 1 > 0 = (∏ i, α i) * #X`. -/
theorem not_pluennecke_ruzsa_sum_le_empty_int :
    let X : Finset ℤ := ∅
    let Y : Fin 1 → Finset ℤ := fun _ ↦ {0}
    let α : Fin 1 → ℝ := fun _ ↦ 1
    (∀ i, (#(X + Y i) : ℝ) ≤ α i * (#X : ℝ)) ∧
      ¬ ((#(∑ i : Fin 1, Y i) : ℝ) ≤ (∏ i : Fin 1, α i) * (#X : ℝ)) := by
  dsimp only
  refine ⟨fun _ ↦ by simp, ?_⟩
  simp

end Witnesses

end Finset
