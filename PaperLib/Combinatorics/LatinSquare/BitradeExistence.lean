module

public import PaperLib.Combinatorics.LatinSquare.LatinTrade

import PaperLib.Combinatorics.LatinSquare.IdempotentMols
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Existence of Homogeneous Latin Bitrades

Constructive existence classification for `(2, k, m)` homogeneous Latin bitrades inside
`namespace LatinTrade` under standard Lean axioms:

1. **Permutation base-row and doubling (`LatinTrade.existsHomogeneousLatinTrade_two_of_perm`,
   `LatinTrade.existsHomogeneousLatinTrade_two_double`)**: circulant bitrades from a
   fixed-point-free permutation with injective `a l + a (π l)`, and `(2, k, q) → (2, 2k, 2q)`
   doubling.
2. **Classification (`LatinTrade.existsHomogeneousLatinTrade_two_of_le`,
   `LatinTrade.existsHomogeneousLatinTrade_two_two_of_even`)**: existence of `(2, k, m)` bitrades
   for all `3 ≤ k ≤ m` and of `(2, 2, m)` bitrades for all even `m ≥ 2`.
3. **Witnesses (`LatinTrade.existsHomogeneousLatinTrade_two_six_eight`,
   `LatinTrade.existsHomogeneousLatinTrade_two_two_four`,
   `LatinTrade.not_existsHomogeneousLatinTrade_two_two_three`)**: positive witnesses and the odd
   parity obstruction at `(2, 2, 3)`.

## References

* Behrooz Bagheri Gh., Diane Donovan, E. S. Mahmoodian, *On the existence of 3-way k-homogeneous
  Latin trades*, arXiv:1207.1969 (2012) (source licensed under CC BY 3.0).
-/

public section

namespace LatinTrade

/-! ### Permutation base rows and bitrade doubling -/

section BitradeHelpers

private lemma card_filter_prod_fst {α β : Type*} [Fintype α] [Fintype β]
    (P : α → β → Prop) [∀ a, DecidablePred (P a)] :
    (Finset.univ.filter fun p : α × β ↦ P p.1 p.2).card =
      ∑ a : α, (Finset.univ.filter fun b : β ↦ P a b).card := by
  rw [← Finset.card_sigma]
  exact (Finset.card_equiv (Equiv.sigmaEquivProd α β) fun _ ↦ by simp).symm

/-- **Permutation base-row bitrade criterion**: if `a : Fin k → ZMod m` is injective,
`π : Equiv.Perm (Fin k)` has no fixed points, and `l ↦ a l + a (π l)` is injective, then a
`(2, k, m)` homogeneous Latin bitrade exists. -/
theorem existsHomogeneousLatinTrade_two_of_perm {k m : ℕ} [NeZero m]
    {a : Fin k → ZMod m} (ha : Function.Injective a) (π : Equiv.Perm (Fin k))
    (hfix : ∀ l, π l ≠ l) (hsum : Function.Injective fun l ↦ a l + a (π l)) :
    ExistsHomogeneousLatinTrade 2 k m := by
  let col : Fin k → ZMod m := fun l ↦ a l + a (π l)
  let sym : Fin 2 → Fin k → ZMod m := ![a, fun l ↦ a (π l)]
  have hdiff0 : (fun l ↦ sym 0 l - col l) = fun l ↦ -a (π l) := by ext l; simp [sym, col]
  have htrade : IsHomogeneousLatinTrade k (circulantTrade col sym) := by
    refine isHomogeneousLatinTrade_circulantTrade 0 hsum ?_ ha
      (hdiff0 ▸ neg_injective.comp (ha.comp π.injective)) ?_ ?_
    · intro r₁ r₂ hr l; fin_cases r₁ <;> fin_cases r₂
      exacts [(hr rfl).elim, ha.ne (hfix l).symm, ha.ne (hfix l), (hr rfl).elim]
    · intro r; fin_cases r
      · rfl
      · change Set.range (a ∘ π) = Set.range a; exact π.surjective.range_comp a
    · intro r; fin_cases r
      · rfl
      · change Set.range (fun l ↦ sym 1 l - col l) = Set.range (fun l ↦ sym 0 l - col l)
        have hdiff1 : (fun l ↦ sym 1 l - col l) = fun l ↦ -a l := by ext l; simp [sym, col]
        rw [hdiff0, hdiff1]; exact (π.surjective.range_comp (fun x ↦ -a x)).symm
  exact htrade.existsHomogeneousLatinTrade (Fintype.card_fin 2) (ZMod.card m)

/-- **Even-order bitrade doubling**: if a `(2, k, q)` homogeneous Latin bitrade exists, then a
`(2, 2 * k, 2 * q)` homogeneous Latin bitrade exists by placing two shifted copies in a
circulant `2 × 2` block array. -/
theorem existsHomogeneousLatinTrade_two_double {k q : ℕ}
    (h : ExistsHomogeneousLatinTrade 2 k q) :
    ExistsHomogeneousLatinTrade 2 (2 * k) (2 * q) := by
  classical
  obtain ⟨T, hT⟩ := h
  let B : Fin 2 → (Fin 2 × Fin q) → (Fin 2 × Fin q) → Option (Fin 2 × Fin q) :=
    fun r (u, x) (v, y) ↦ (T (r + u + v) x y).map fun s ↦ (u + v, s)
  have hB_some : ∀ r u x v y w s, B r (u, x) (v, y) = some (w, s) ↔
      u + v = w ∧ T (r + u + v) x y = some s := fun r u x v y w s ↦ by
    dsimp only [B]; simp only [Option.map_eq_some_iff, Prod.ext_iff]
    exact ⟨fun ⟨s', hs', hw, hss⟩ ↦ ⟨hw, hss ▸ hs'⟩, fun ⟨hw, hs⟩ ↦ ⟨s, hs, hw, rfl⟩⟩
  have hB : IsHomogeneousLatinTrade (2 * k) B := by
    rw [isHomogeneousLatinTrade_iff_decidableEq, isLatinTrade_iff]
    refine ⟨⟨fun r ↦ ?_, fun r₁ r₂ ⟨u, x⟩ ⟨v, y⟩ ↦ by
        simp only [B, Option.isSome_map]; exact hT.isLatinTrade.isSome_iff _ _ x y,
        fun r₁ r₂ hr ⟨u, x⟩ ⟨v, y⟩ ⟨w, s⟩ h₁ h₂ ↦ ?_,
        fun r₁ r₂ ⟨u, x⟩ ↦ ?_, fun r₁ r₂ ⟨v, y⟩ ↦ ?_⟩,
      by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
         exact Nat.mul_le_mul_left 2 (by simpa using hT.le_card),
      fun r ⟨u, x⟩ ↦ ?_, fun r ⟨v, y⟩ ↦ ?_, fun r ⟨w, s⟩ ↦ ?_⟩
    · refine ⟨fun ⟨u, x⟩ ⟨v₁, y₁⟩ ⟨v₂, y₂⟩ ⟨w, s⟩ h₁ h₂ ↦ ?_,
        fun ⟨v, y⟩ ⟨u₁, x₁⟩ ⟨u₂, x₂⟩ ⟨w, s⟩ h₁ h₂ ↦ ?_⟩
      · obtain ⟨hw₁, hs₁⟩ := (hB_some r u x v₁ y₁ w s).mp h₁
        obtain ⟨hw₂, hs₂⟩ := (hB_some r u x v₂ y₂ w s).mp h₂
        obtain rfl : v₁ = v₂ := add_left_cancel (hw₁.trans hw₂.symm)
        exact Prod.ext rfl ((hT.isLatinTrade.isPartialLatinSquare (r + u + v₁)).1 x y₁ y₂ s hs₁ hs₂)
      · obtain ⟨hw₁, hs₁⟩ := (hB_some r u₁ x₁ v y w s).mp h₁
        obtain ⟨hw₂, hs₂⟩ := (hB_some r u₂ x₂ v y w s).mp h₂
        obtain rfl : u₁ = u₂ := add_right_cancel (hw₁.trans hw₂.symm)
        exact Prod.ext rfl ((hT.isLatinTrade.isPartialLatinSquare (r + u₁ + v)).2 y x₁ x₂ s hs₁ hs₂)
    · obtain ⟨_, hs₁⟩ := (hB_some r₁ u x v y w s).mp h₁
      obtain ⟨_, hs₂⟩ := (hB_some r₂ u x v y w s).mp h₂
      exact hT.isLatinTrade.ne_of_ne
        (fun heq ↦ hr (add_right_cancel (add_right_cancel heq))) hs₁ hs₂
    · ext ⟨w, s⟩; simp only [mem_partialRowSymbols_iff, hB_some]
      have hsym : ∀ r, (∃ p : Fin 2 × Fin q, u + p.1 = w ∧ T (r + u + p.1) x p.2 = some s) ↔
          s ∈ partialRowSymbols (T (r + u + (w - u))) x := fun r ↦
        ⟨fun ⟨⟨_, y⟩, hw, hs⟩ ↦ by
          dsimp only at hw; subst hw; simpa [add_sub_cancel_left] using ⟨y, hs⟩,
          fun ⟨y, hs⟩ ↦ ⟨(w - u, y), add_sub_cancel u w, hs⟩⟩
      rw [hsym r₁, hsym r₂, hT.isLatinTrade.partialRowSymbols_eq]
    · ext ⟨w, s⟩; simp only [mem_partialColSymbols_iff, hB_some]
      have hsym : ∀ r, (∃ p : Fin 2 × Fin q, p.1 + v = w ∧ T (r + p.1 + v) p.2 y = some s) ↔
          s ∈ partialColSymbols (T (r + (w - v) + v)) y := fun r ↦
        ⟨fun ⟨⟨_, x⟩, hw, hs⟩ ↦ by
          dsimp only at hw; subst hw; simpa [add_sub_cancel_right] using ⟨x, hs⟩,
          fun ⟨x, hs⟩ ↦ ⟨(w - v, x), sub_add_cancel w v, hs⟩⟩
      rw [hsym r₁, hsym r₂, hT.isLatinTrade.partialColSymbols_eq]
    · rw [card_filter_prod_fst (fun v y ↦ (B r (u, x) (v, y)).isSome)]
      simp_rw [B, Option.isSome_map, fun v ↦ hT.row_card (r + u + v) x]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    · rw [card_filter_prod_fst (fun u x ↦ (B r (u, x) (v, y)).isSome)]
      simp_rw [B, Option.isSome_map, fun u ↦ hT.col_card (r + u + v) y]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    · have hcard : (Finset.univ.filter fun pq : (Fin 2 × Fin q) × (Fin 2 × Fin q) ↦
          B r pq.1 pq.2 = some (w, s)).card =
          ∑ u : Fin 2, (Finset.univ.filter fun xy : Fin q × Fin q ↦
            T (r + u + (w - u)) xy.1 xy.2 = some s).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun pq _ ↦ ⟨pq.1.1, (pq.1.2, pq.2.2)⟩)
          (fun ⟨⟨u, x⟩, ⟨v, y⟩⟩ hpq ↦ by
            obtain ⟨hw, hs⟩ := (hB_some r u x v y w s).mp (Finset.mem_filter.mp hpq).2
            have hv : w - u = v := by rw [← hw, add_sub_cancel_left]
            simpa only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and,
              hv] using hs)
          (fun ⟨⟨u₁, x₁⟩, ⟨v₁, y₁⟩⟩ hpq₁ ⟨⟨u₂, x₂⟩, ⟨v₂, y₂⟩⟩ hpq₂ h ↦ by
            obtain ⟨hw₁, _⟩ := (hB_some r u₁ x₁ v₁ y₁ w s).mp (Finset.mem_filter.mp hpq₁).2
            obtain ⟨hw₂, _⟩ := (hB_some r u₂ x₂ v₂ y₂ w s).mp (Finset.mem_filter.mp hpq₂).2
            rw [Sigma.ext_iff] at h; obtain ⟨hu, hxy⟩ := h; dsimp only at hu; subst hu
            obtain ⟨hx, hy⟩ := Prod.ext_iff.mp (eq_of_heq hxy)
            exact Prod.ext (Prod.ext rfl hx) (Prod.ext (add_left_cancel (hw₁.trans hw₂.symm)) hy))
          (fun ⟨u, ⟨x, y⟩⟩ huxy ↦ by
            simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at huxy
            exact ⟨((u, x), (w - u, y)), Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (hB_some _ _ _ _ _ _ _).mpr ⟨add_sub_cancel u w, huxy⟩⟩, rfl⟩)
      rw [hcard]; simp_rw [fun u ↦ hT.sym_card (r + u + (w - u)) s]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact hB.existsHomogeneousLatinTrade (Fintype.card_fin 2) (by simp [Fintype.card_prod])

end BitradeHelpers

/-! ### Consecutive-sums sequences for `m ≥ 2k - 1` and odd `m` -/

section ConsecSumsSequences

private lemma zmod_val_cast_eq {m x : ℕ} (hx : x < m) : (x : ZMod m).val = x := by
  have : NeZero m := ⟨by omega⟩; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx]

private lemma zmod_eq_of_lt {m x y : ℕ} (hx : x < m) (hy : y < m)
    (h : (x : ZMod m) = (y : ZMod m)) : x = y := by
  have := congrArg ZMod.val h; rwa [zmod_val_cast_eq hx, zmod_val_cast_eq hy] at this

private lemma existsHomogeneousLatinTrade_two_of_two_mul_sub_one_le {k m : ℕ}
    (hk : 3 ≤ k) (hm : 2 * k - 1 ≤ m) : ExistsHomogeneousLatinTrade 2 k m := by
  have : NeZero k := ⟨by omega⟩; have : NeZero m := ⟨by omega⟩
  have h1_val : (1 : Fin k).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  let f : ℕ → ℕ := fun i ↦ if k % 2 = 0 ∧ i + 1 = k then k else i
  let g : ℕ → ℕ := fun i ↦ if i + 1 = k then (if k % 2 = 0 then k else k - 1)
    else if k % 2 = 0 ∧ i + 2 = k then 2 * k - 2 else 2 * i + 1
  let a : Fin k → ZMod m := fun l ↦ (f l.val : ZMod m)
  have ha : Function.Injective a := fun l₁ l₂ h ↦ by
    have hfe := zmod_eq_of_lt (by dsimp [f]; split_ifs <;> omega)
      (by dsimp [f]; split_ifs <;> omega) h
    dsimp only [f] at hfe; split_ifs at hfe <;> exact Fin.ext (by omega)
  have hnat : ∀ l : Fin k, f l.val + f (l + 1).val = g l.val := fun l ↦ by
    have hnext : (l + 1).val = (l.val + 1) % k := by rw [Fin.val_add, h1_val]
    rw [hnext]
    by_cases hlast : l.val + 1 = k
    · rw [hlast, Nat.mod_self]; dsimp only [f, g]; split_ifs <;> omega
    · rw [Nat.mod_eq_of_lt (by omega)]; dsimp only [f, g]; split_ifs <;> omega
  refine existsHomogeneousLatinTrade_two_of_consecSums hk ha fun l₁ l₂ h ↦ ?_
  have h' : ((f l₁.val + f (l₁ + 1).val : ℕ) : ZMod m) =
      ((f l₂.val + f (l₂ + 1).val : ℕ) : ZMod m) := by simpa [a, Nat.cast_add] using h
  rw [hnat l₁, hnat l₂] at h'
  have hge := zmod_eq_of_lt (by dsimp [g]; split_ifs <;> omega)
    (by dsimp [g]; split_ifs <;> omega) h'
  dsimp only [g] at hge; split_ifs at hge <;> exact Fin.ext (by omega)

private def swappedTailVal (r₀ L gap i : ℕ) : ℕ :=
  if i < L then r₀ + i else r₀ + L + gap + 2 * ((i - L) / 2) + (1 - (i - L) % 2)

private lemma swappedTailVal_lt {r₀ L gap k m i : ℕ} (hi : i < k)
    (h2 : r₀ + gap + k ≤ m) (hpar : (k - L) % 2 = 0) :
    swappedTailVal r₀ L gap i < m := by
  dsimp only [swappedTailVal]; split_ifs <;> omega

private lemma swappedTailVal_inj {r₀ L gap i₁ i₂ : ℕ}
    (h : swappedTailVal r₀ L gap i₁ = swappedTailVal r₀ L gap i₂) : i₁ = i₂ := by
  dsimp only [swappedTailVal] at h; split_ifs at h <;> omega

private def swappedTailSum (r₀ L gap k i : ℕ) : ℕ :=
  if i + 1 < L then 2 * r₀ + 2 * i + 1
  else if i + 1 = L then 2 * r₀ + 2 * L + gap
  else if i + 1 < k then 2 * (r₀ + gap + i) + 1
  else 2 * r₀ + gap + k - 2

private lemma swappedTailVal_sum_eq {r₀ L gap k i : ℕ} (hL2 : 2 ≤ L) (hLk : L + 2 ≤ k)
    (hpar : (k - L) % 2 = 0) (hi : i < k) :
    swappedTailVal r₀ L gap i + swappedTailVal r₀ L gap ((i + 1) % k) =
      swappedTailSum r₀ L gap k i := by
  dsimp only [swappedTailVal, swappedTailSum]
  by_cases h1 : i + 1 < L
  · have hmod : (i + 1) % k = i + 1 := Nat.mod_eq_of_lt (by omega)
    simp only [show i < L by omega, hmod, h1, ↓reduceIte]; omega
  · by_cases h2 : i + 1 = L
    · have hmod : (i + 1) % k = i + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod]; simp only [show i < L by omega, h1, ↓reduceIte]
      rw [h2, Nat.sub_self]; simp only [↓reduceIte]; omega
    · by_cases h3 : i + 1 < k
      · have hmod : (i + 1) % k = i + 1 := Nat.mod_eq_of_lt h3
        simp only [show ¬ i < L by omega, hmod, show ¬ i + 1 < L by omega, h2, h3, ↓reduceIte]
        omega
      · have hik : i = k - 1 := by omega
        have hmod : (i + 1) % k = 0 := by rw [hik, Nat.sub_add_cancel (by omega), Nat.mod_self]
        simp only [show ¬ i < L by omega, hmod, show 0 < L by omega, h1, h2, h3, ↓reduceIte]
        have hlast_par : (k - 1 - L) % 2 = 1 := by omega
        omega

private lemma eq_or_add_eq_of_mod_eq {a b m : ℕ} (ha : a < 2 * m) (hb : b < 2 * m)
    (h : a % m = b % m) : a = b ∨ a + m = b ∨ b + m = a := by
  by_cases ham : a < m <;> by_cases hbm : b < m
  · rw [Nat.mod_eq_of_lt ham, Nat.mod_eq_of_lt hbm] at h; exact Or.inl h
  · rw [Nat.mod_eq_of_lt ham, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
    exact Or.inr (Or.inl (by omega))
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hbm] at h
    exact Or.inr (Or.inr (by omega))
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
    exact Or.inl (by omega)

private lemma existsHomogeneousLatinTrade_two_of_swappedTail {r₀ L gap k t : ℕ}
    (hL2 : 2 ≤ L) (hLk : L + 2 ≤ k) (hpar : (k - L) % 2 = 0) (hm2 : r₀ + gap + k ≤ 2 * t + 1)
    (hinj : ∀ i₁ i₂, i₁ < k → i₂ < k →
      (swappedTailSum r₀ L gap k i₁ = swappedTailSum r₀ L gap k i₂ ∨
       swappedTailSum r₀ L gap k i₁ + (2 * t + 1) = swappedTailSum r₀ L gap k i₂ ∨
       swappedTailSum r₀ L gap k i₂ + (2 * t + 1) = swappedTailSum r₀ L gap k i₁) →
      i₁ = i₂) :
    ExistsHomogeneousLatinTrade 2 k (2 * t + 1) := by
  let m := 2 * t + 1; have hk3 : 3 ≤ k := by omega
  have : NeZero k := ⟨by omega⟩; have : NeZero m := ⟨by omega⟩
  let a : Fin k → ZMod m := fun l ↦ (swappedTailVal r₀ L gap l.val : ZMod m)
  have ha : Function.Injective a := fun l₁ l₂ h ↦ Fin.ext (swappedTailVal_inj (zmod_eq_of_lt
    (swappedTailVal_lt l₁.isLt hm2 hpar) (swappedTailVal_lt l₂.isLt hm2 hpar) h))
  have h1_val : (1 : Fin k).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hs : ∀ l : Fin k, a l + a (l + 1) = ((swappedTailSum r₀ L gap k l.val % m : ℕ) : ZMod m) :=
    fun l ↦ by
      have hnat := swappedTailVal_sum_eq (r₀ := r₀) (L := L) (gap := gap) hL2 hLk hpar l.isLt
      have hnext : (l + 1).val = (l.val + 1) % k := by rw [Fin.val_add, h1_val]
      rw [← hnext] at hnat
      have hcast : a l + a (l + 1) =
          ((swappedTailVal r₀ L gap l.val + swappedTailVal r₀ L gap (l + 1).val : ℕ) : ZMod m) :=
        by dsimp only [a]; push_cast; rfl
      rw [hcast, hnat, ZMod.natCast_mod]
  refine existsHomogeneousLatinTrade_two_of_consecSums hk3 ha fun l₁ l₂ h ↦ ?_
  have h' : a l₁ + a (l₁ + 1) = a l₂ + a (l₂ + 1) := h; rw [hs l₁, hs l₂] at h'
  exact Fin.ext (hinj l₁.val l₂.val l₁.isLt l₂.isLt (eq_or_add_eq_of_mod_eq
    (by dsimp only [swappedTailSum]; split_ifs <;> omega)
    (by dsimp only [swappedTailSum]; split_ifs <;> omega)
    (zmod_eq_of_lt (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h')))

private lemma existsHomogeneousLatinTrade_two_odd_aux {k t : ℕ}
    (ht : 2 ≤ t) (hk_low : t + 2 ≤ k) (hk_high : k ≤ 2 * t)
    (hnot34 : ¬ (t % 2 = 1 ∧ k = 2 * t)) :
    ExistsHomogeneousLatinTrade 2 k (2 * t + 1) := by
  by_cases ht_even : t % 2 = 0 <;> by_cases hk_even : k % 2 = 0
  · exact existsHomogeneousLatinTrade_two_of_swappedTail (r₀ := 1) (L := t) (gap := 0)
      ht (by omega) (by omega) (by omega) fun _ _ _ _ h ↦ by
        dsimp only [swappedTailSum] at h; split_ifs at h <;> omega
  · exact existsHomogeneousLatinTrade_two_of_swappedTail (r₀ := 0) (L := t + 1) (gap := 1)
      (by omega) (by omega) (by omega) (by omega) fun _ _ _ _ h ↦ by
        dsimp only [swappedTailSum] at h; split_ifs at h <;> omega
  · exact existsHomogeneousLatinTrade_two_of_swappedTail (r₀ := 2) (L := t - 1) (gap := 0)
      (by omega) (by omega) (by omega) (by omega) fun _ _ _ _ h ↦ by
        dsimp only [swappedTailSum] at h; split_ifs at h <;> omega
  · exact existsHomogeneousLatinTrade_two_of_swappedTail (r₀ := 0) (L := t) (gap := 1)
      ht (by omega) (by omega) (by omega) fun _ _ _ _ h ↦ by
        dsimp only [swappedTailSum] at h; split_ifs at h <;> omega

end ConsecSumsSequences

/-! ### Self-contained diagonal, MOLS, and sum helpers -/

section BitradeExistence

private lemma existsHomogeneousLatinTrade_two_self {k : ℕ} (hk : 2 ≤ k) :
    ExistsHomogeneousLatinTrade 2 k k := by
  have : NeZero k := ⟨by omega⟩
  let T : Fin 2 → ZMod k → ZMod k → Option (ZMod k) :=
    fun r i j ↦ some ((r.val : ZMod k) + i + j)
  have hT : IsHomogeneousLatinTrade k T := by
    rw [isHomogeneousLatinTrade_iff_decidableEq, isLatinTrade_iff]
    refine ⟨⟨fun r ↦ ⟨fun i _ _ s h₁ h₂ ↦ add_left_cancel
        ((Option.some.inj h₁).trans (Option.some.inj h₂).symm), fun j _ _ s h₁ h₂ ↦
        add_left_cancel (add_right_cancel ((Option.some.inj h₁).trans (Option.some.inj h₂).symm))⟩,
      fun _ _ _ _ ↦ Iff.rfl, fun r₁ r₂ hr i j s h₁ h₂ ↦ ?_,
      fun r₁ r₂ i ↦ ?_, fun r₁ r₂ j ↦ ?_⟩,
      by simp [ZMod.card], fun r i ↦ by simp [T, ZMod.card], fun r j ↦ by simp [T, ZMod.card],
      fun r s ↦ ?_⟩
    · have hval := congrArg ZMod.val
        (add_right_cancel (add_right_cancel ((Option.some.inj h₁).trans (Option.some.inj h₂).symm)))
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hval
      exact hr (Fin.ext hval)
    · ext s; simp only [mem_partialRowSymbols_iff, T]
      exact ⟨fun _ ↦ ⟨s - ((r₂.val : ZMod k) + i), by ring_nf⟩,
        fun _ ↦ ⟨s - ((r₁.val : ZMod k) + i), by ring_nf⟩⟩
    · ext s; simp only [mem_partialColSymbols_iff, T]
      exact ⟨fun _ ↦ ⟨s - ((r₂.val : ZMod k) + j), by ring_nf⟩,
        fun _ ↦ ⟨s - ((r₁.val : ZMod k) + j), by ring_nf⟩⟩
    · have hcard : (Finset.univ : Finset (ZMod k)).card =
          (Finset.univ.filter fun p : ZMod k × ZMod k ↦ T r p.1 p.2 = some s).card :=
        Finset.card_bij (fun i _ ↦ (i, s - ((r.val : ZMod k) + i)))
          (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [T]; ring_nf⟩)
          (fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).1) (fun p hp ↦ ⟨p.1, Finset.mem_univ _,
            Prod.ext rfl (eq_sub_of_add_eq' (Option.some.inj (Finset.mem_filter.mp hp).2)).symm⟩)
      simp [ZMod.card, ← hcard]
  exact hT.existsHomogeneousLatinTrade (Fintype.card_fin 2) (ZMod.card k)

private lemma existsHomogeneousLatinTrade_two_pred_coprime_three {t : ℕ}
    (ht : 2 ≤ t) (hm3 : (2 * t + 1) % 3 ≠ 0) :
    ExistsHomogeneousLatinTrade 2 (2 * t) (2 * t + 1) := by
  let m := 2 * t + 1; let k := 2 * t
  have : NeZero m := ⟨by omega⟩
  let f : Fin k → ZMod m := fun l ↦ ((l.val + 1 : ℕ) : ZMod m)
  have hf_inj : Function.Injective f := fun l₁ l₂ h ↦ by
    have := zmod_eq_of_lt (by omega) (by omega) h; exact Fin.ext (by omega)
  have h2_pos : ∀ l : Fin k, 0 < (2 * (l.val + 1)) % m ∧ (2 * (l.val + 1)) % m < m := fun l ↦
    ⟨by by_cases hlt : 2 * (l.val + 1) < m
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega,
      Nat.mod_lt _ (by omega)⟩
  have ht1_pos : ∀ l : Fin k,
      0 < ((t + 1) * (l.val + 1)) % m ∧ ((t + 1) * (l.val + 1)) % m < m := fun l ↦
    ⟨Nat.pos_of_ne_zero fun h0 ↦ by
        have hmul : (2 * ((t + 1) * (l.val + 1))) % m = (l.val + 1) % m := by
          rw [show 2 * ((t + 1) * (l.val + 1)) = m * (l.val + 1) + (l.val + 1) by ring]; simp
        rw [Nat.mul_mod, h0, mul_zero, Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at hmul
        omega,
      Nat.mod_lt _ (by omega)⟩
  let πFun : Fin k → Fin k := fun l ↦ ⟨(2 * (l.val + 1)) % m - 1, by have := h2_pos l; omega⟩
  let πInv : Fin k → Fin k := fun l ↦
    ⟨((t + 1) * (l.val + 1)) % m - 1, by have := ht1_pos l; omega⟩
  have hf_π : ∀ l, f (πFun l) = 2 * f l := fun l ↦ by
    change (((2 * (l.val + 1)) % m - 1 + 1 : ℕ) : ZMod m) = 2 * ((l.val + 1 : ℕ) : ZMod m)
    rw [Nat.sub_add_cancel (h2_pos l).1, ZMod.natCast_mod]; push_cast; ring
  have hf_inv : ∀ l, f (πInv l) = ((t + 1 : ℕ) : ZMod m) * f l := fun l ↦ by
    change ((((t + 1) * (l.val + 1)) % m - 1 + 1 : ℕ) : ZMod m) =
      ((t + 1 : ℕ) : ZMod m) * ((l.val + 1 : ℕ) : ZMod m)
    rw [Nat.sub_add_cancel (ht1_pos l).1, ZMod.natCast_mod]; push_cast; ring
  have h2t1 : (2 : ZMod m) * ((t + 1 : ℕ) : ZMod m) = 1 := by
    rw [show (2 : ZMod m) * ((t + 1 : ℕ) : ZMod m) = ((m + 1 : ℕ) : ZMod m) by
      dsimp only [m]; push_cast; ring, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  let π : Equiv.Perm (Fin k) :=
    { toFun := πFun, invFun := πInv
      left_inv := fun l ↦ hf_inj (by rw [hf_inv, hf_π, ← mul_assoc, mul_comm _ 2, h2t1, one_mul])
      right_inv := fun l ↦ hf_inj (by rw [hf_π, hf_inv, ← mul_assoc, h2t1, one_mul]) }
  have hfix : ∀ l, π l ≠ l := fun l h ↦ by
    have hfl : (2 : ZMod m) * f l = f l := (hf_π l).symm.trans (congrArg f h)
    have h0 : f l = ((0 : ℕ) : ZMod m) := by simpa [two_mul] using hfl
    exact absurd (zmod_eq_of_lt (by omega) (by omega) h0) (by omega)
  have hunit3 : IsUnit ((3 : ℕ) : ZMod m) :=
    (ZMod.isUnit_iff_coprime 3 m).mpr
      (Nat.prime_three.coprime_iff_not_dvd.mpr fun hdvd ↦ hm3 (Nat.dvd_iff_mod_eq_zero.mp hdvd))
  refine existsHomogeneousLatinTrade_two_of_perm hf_inj π hfix fun l₁ l₂ h ↦ hf_inj ?_
  refine hunit3.mul_right_inj.mp ?_
  have h1 : f l₁ + f (π l₁) = ((3 : ℕ) : ZMod m) * f l₁ := by
    change f l₁ + f (πFun l₁) = _; rw [hf_π]; push_cast; ring
  have h2 : f l₂ + f (π l₂) = ((3 : ℕ) : ZMod m) * f l₂ := by
    change f l₂ + f (πFun l₂) = _; rw [hf_π]; push_cast; ring
  exact h1.symm.trans (h.trans h2)

private lemma existsHomogeneousLatinTrade_two_sum_of_mols {l p : ℕ}
    (hM : LatinSquare.ExistsMols 2 l) (k : Fin l → ℕ)
    (hk : ∀ i, ExistsHomogeneousLatinTrade 2 (k i) p) :
    ExistsHomogeneousLatinTrade 2 (∑ i : Fin l, k i) (l * p) := by
  classical
  rcases eq_or_ne l 0 with rfl | hl0
  · rw [Fin.sum_univ_zero, zero_mul]; exact isHomogeneousLatinTrade_zero 2 0
  · obtain ⟨L, hL⟩ := hM; choose Tblk hTblk using hk
    let T : Fin 2 → (Fin l × Fin p) → (Fin l × Fin p) → Option (Fin l × Fin p) :=
      fun r (u, x) (v, y) ↦ (Tblk (L 1 u v) r x y).map fun s ↦ (L 0 u v, s)
    have horth : (L 0).Orthogonal (L 1) := hL (by decide : (0 : Fin 2) ≠ 1)
    have hT : IsHomogeneousLatinTrade (∑ i : Fin l, k i) T := by
      rw [isHomogeneousLatinTrade_iff_decidableEq, isLatinTrade_iff]
      refine ⟨⟨fun r ↦ ?_, fun r₁ r₂ ⟨u, x⟩ ⟨v, y⟩ ↦ by
          simpa only [T, Option.isSome_map] using
            (hTblk (L 1 u v)).isLatinTrade.isSome_iff r₁ r₂ x y,
          fun r₁ r₂ hr ⟨u, x⟩ ⟨v, y⟩ ⟨a, s⟩ h₁ h₂ ↦ ?_,
          fun r₁ r₂ ⟨u, x⟩ ↦ ?_, fun r₁ r₂ ⟨v, y⟩ ↦ ?_⟩,
        by calc ∑ i : Fin l, k i ≤ ∑ _ : Fin l, p :=
              Finset.sum_le_sum fun i _ ↦ by simpa using (hTblk i).le_card
            _ = Fintype.card (Fin l × Fin p) := by simp [Fintype.card_prod],
        fun r ⟨u, x⟩ ↦ ?_, fun r ⟨v, y⟩ ↦ ?_, fun r ⟨a, s⟩ ↦ ?_⟩
      · refine ⟨fun ⟨u, x⟩ ⟨v₁, y₁⟩ ⟨v₂, y₂⟩ ⟨a, s⟩ h₁ h₂ ↦ ?_,
          fun ⟨v, y⟩ ⟨u₁, x₁⟩ ⟨u₂, x₂⟩ ⟨a, s⟩ h₁ h₂ ↦ ?_⟩
        · obtain ⟨s₁, hs₁, he₁⟩ := Option.map_eq_some_iff.mp h₁
          obtain ⟨s₂, hs₂, he₂⟩ := Option.map_eq_some_iff.mp h₂
          obtain rfl : v₁ = v₂ := (L 0).row_injective u
            ((Prod.ext_iff.mp he₁).1.trans (Prod.ext_iff.mp he₂).1.symm)
          have hs : s₁ = s₂ := (Prod.ext_iff.mp he₁).2.trans (Prod.ext_iff.mp he₂).2.symm
          exact Prod.ext rfl ((hTblk (L 1 u v₁)).isLatinTrade.isPartialLatinSquare r |>.1
            x y₁ y₂ s₁ hs₁ (hs ▸ hs₂))
        · obtain ⟨s₁, hs₁, he₁⟩ := Option.map_eq_some_iff.mp h₁
          obtain ⟨s₂, hs₂, he₂⟩ := Option.map_eq_some_iff.mp h₂
          obtain rfl : u₁ = u₂ := (L 0).col_injective v
            ((Prod.ext_iff.mp he₁).1.trans (Prod.ext_iff.mp he₂).1.symm)
          have hs : s₁ = s₂ := (Prod.ext_iff.mp he₁).2.trans (Prod.ext_iff.mp he₂).2.symm
          exact Prod.ext rfl ((hTblk (L 1 u₁ v)).isLatinTrade.isPartialLatinSquare r |>.2
            y x₁ x₂ s₁ hs₁ (hs ▸ hs₂))
      · obtain ⟨s₁, hs₁, he₁⟩ := Option.map_eq_some_iff.mp h₁
        obtain ⟨s₂, hs₂, he₂⟩ := Option.map_eq_some_iff.mp h₂
        have hs : s₁ = s₂ := (Prod.ext_iff.mp he₁).2.trans (Prod.ext_iff.mp he₂).2.symm
        exact (hTblk (L 1 u v)).isLatinTrade.ne_of_ne hr hs₁ (hs ▸ hs₂)
      · ext ⟨a, s⟩; simp only [mem_partialRowSymbols_iff, T, Option.map_eq_some_iff]
        have hsym : ∀ r, (∃ q : Fin l × Fin p, ∃ s',
            Tblk (L 1 u q.1) r x q.2 = some s' ∧ (L 0 u q.1, s') = (a, s)) ↔
            ∃ v, s ∈ partialRowSymbols (Tblk (L 1 u v) r) x ∧ L 0 u v = a := fun r ↦
          ⟨fun ⟨⟨v, y⟩, _, hs', he⟩ ↦ by
            obtain ⟨ha, rfl⟩ := Prod.ext_iff.mp he; exact ⟨v, ⟨y, hs'⟩, ha⟩,
            fun ⟨v, ⟨y, hy⟩, ha⟩ ↦ ⟨(v, y), s, hy, Prod.ext ha rfl⟩⟩
        rw [hsym r₁, hsym r₂]; simp_rw [(hTblk _).isLatinTrade.partialRowSymbols_eq r₁ r₂ x]
      · ext ⟨a, s⟩; simp only [mem_partialColSymbols_iff, T, Option.map_eq_some_iff]
        have hsym : ∀ r, (∃ q : Fin l × Fin p, ∃ s',
            Tblk (L 1 q.1 v) r q.2 y = some s' ∧ (L 0 q.1 v, s') = (a, s)) ↔
            ∃ u, s ∈ partialColSymbols (Tblk (L 1 u v) r) y ∧ L 0 u v = a := fun r ↦
          ⟨fun ⟨⟨u, x⟩, _, hs', he⟩ ↦ by
            obtain ⟨ha, rfl⟩ := Prod.ext_iff.mp he; exact ⟨u, ⟨x, hs'⟩, ha⟩,
            fun ⟨u, ⟨x, hx⟩, ha⟩ ↦ ⟨(u, x), s, hx, Prod.ext ha rfl⟩⟩
        rw [hsym r₁, hsym r₂]; simp_rw [(hTblk _).isLatinTrade.partialColSymbols_eq r₁ r₂ y]
      · rw [card_filter_prod_fst (fun v y ↦ (T r (u, x) (v, y)).isSome)]
        simp_rw [T, Option.isSome_map, fun v ↦ (hTblk (L 1 u v)).row_card r x]
        exact Fintype.sum_bijective (L 1 u) ((L 1).row_bijective u) _ k (fun _ ↦ rfl)
      · rw [card_filter_prod_fst (fun u x ↦ (T r (u, x) (v, y)).isSome)]
        simp_rw [T, Option.isSome_map, fun u ↦ (hTblk (L 1 u v)).col_card r y]
        exact Fintype.sum_bijective (fun u ↦ L 1 u v) ((L 1).col_bijective v) _ k (fun _ ↦ rfl)
      · let e : Fin l × Fin l ≃ Fin l × Fin l := Equiv.ofBijective _ horth
        have hcard : (Finset.univ.filter fun pq : (Fin l × Fin p) × (Fin l × Fin p) ↦
            T r pq.1 pq.2 = some (a, s)).card =
            ∑ i : Fin l, (Finset.univ.filter fun xy : Fin p × Fin p ↦
              Tblk i r xy.1 xy.2 = some s).card := by
          rw [← Finset.card_sigma]
          refine Finset.card_bij (fun pq _ ↦ ⟨L 1 pq.1.1 pq.2.1, (pq.1.2, pq.2.2)⟩)
            (fun ⟨⟨u, x⟩, ⟨v, y⟩⟩ hpq ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, T, Option.map_eq_some_iff,
                true_and] at hpq
              rcases hpq with ⟨s', hs', he⟩; obtain ⟨_, rfl⟩ := Prod.ext_iff.mp he
              simpa only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] using hs')
            (fun ⟨⟨u₁, x₁⟩, ⟨v₁, y₁⟩⟩ hpq₁ ⟨⟨u₂, x₂⟩, ⟨v₂, y₂⟩⟩ hpq₂ h ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, T, Option.map_eq_some_iff,
                true_and] at hpq₁ hpq₂
              rcases hpq₁ with ⟨_, _, he₁⟩; rcases hpq₂ with ⟨_, _, he₂⟩
              rw [Sigma.ext_iff] at h
              have huv : (u₁, v₁) = (u₂, v₂) := e.injective (Prod.ext
                ((Prod.ext_iff.mp he₁).1.trans (Prod.ext_iff.mp he₂).1.symm) h.1)
              obtain ⟨hx, hy⟩ := Prod.ext_iff.mp (eq_of_heq h.2)
              exact Prod.ext (Prod.ext (Prod.ext_iff.mp huv).1 hx)
                (Prod.ext (Prod.ext_iff.mp huv).2 hy))
            (fun ⟨i, ⟨x, y⟩⟩ hixy ↦ by
              simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hixy
              let uv := e.symm (a, i)
              obtain ⟨h0, h1⟩ := Prod.mk.inj (e.apply_symm_apply (a, i))
              refine ⟨((uv.1, x), (uv.2, y)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · simp only [T, Option.map_eq_some_iff]; exact ⟨s, h1.symm ▸ hixy, Prod.ext h0 rfl⟩
              · exact Sigma.ext h1 (by simp))
        rw [hcard]; simp_rw [fun i ↦ (hTblk i).sym_card r s]
    exact hT.existsHomogeneousLatinTrade (Fintype.card_fin 2) (by simp [Fintype.card_prod])

private lemma consecList {m : ℕ} (xs : List (ZMod m)) (hk : 3 ≤ xs.length) (hm : 0 < m)
    (hinj : Function.Injective (fun l : Fin xs.length ↦ xs[l.val]))
    (hsum : Function.Injective (fun l : Fin xs.length ↦
      xs[l.val] + xs[(l.val + 1) % xs.length]'(Nat.mod_lt _
        (Nat.lt_of_le_of_lt (Nat.zero_le _) l.isLt)))) :
    ExistsHomogeneousLatinTrade 2 xs.length m := by
  have : NeZero xs.length := ⟨by omega⟩; have : NeZero m := ⟨hm.ne'⟩
  have h1_val : (1 : Fin xs.length).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  exact existsHomogeneousLatinTrade_two_of_consecSums hk hinj
    (fun l₁ l₂ heq ↦ hsum (by simpa [Fin.val_add, h1_val] using heq))

private lemma existsHomogeneousLatinTrade_two_even_odd {k q : ℕ}
    (hq : 2 ≤ q) (hk_low : q + 1 ≤ k) (hk_high : k < 2 * q) (hk_odd : k % 2 = 1) :
    ExistsHomogeneousLatinTrade 2 k (2 * q) := by
  let m := 2 * q
  have : NeZero m := ⟨by omega⟩; have : NeZero k := ⟨by omega⟩
  let a : Fin k → ZMod m := fun l ↦ (l.val : ZMod m)
  have ha : Function.Injective a := fun l₁ l₂ h ↦
    Fin.ext (zmod_eq_of_lt (by omega : l₁.val < m) (by omega : l₂.val < m) h)
  let π : Equiv.Perm (Fin k) := Equiv.addRight ⟨q, by omega⟩
  have hfix : ∀ l : Fin k, π l ≠ l := fun l h ↦ by
    have hval : (l.val + q) % k = l.val := by simpa [π, Fin.val_add] using congrArg Fin.val h
    by_cases hsum_lt : l.val + q < k
    · rw [Nat.mod_eq_of_lt hsum_lt] at hval; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
  have hs : ∀ l : Fin k, a l + a (π l) =
      (((if l.val + q < k then 2 * l.val + q else 2 * l.val + q - k) % m : ℕ) : ZMod m) :=
    fun l ↦ by
      have hval : (π l).val = if l.val + q < k then l.val + q else l.val + q - k := by
        change (l + (⟨q, by omega⟩ : Fin k)).val = _; rw [Fin.val_add]; change (l.val + q) % k = _
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt hlt
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      dsimp only [a]; rw [hval, ZMod.natCast_mod]; split_ifs
      · push_cast; ring
      · rw [← Nat.cast_add, show l.val + (l.val + q - k) = 2 * l.val + q - k by omega]
  have hs_inj : ∀ l₁ l₂ : Fin k,
      (if l₁.val + q < k then 2 * l₁.val + q else 2 * l₁.val + q - k) % m =
      (if l₂.val + q < k then 2 * l₂.val + q else 2 * l₂.val + q - k) % m → l₁ = l₂ := by
    intro l₁ l₂ hmod
    have heq := eq_or_add_eq_of_mod_eq (by split_ifs <;> omega) (by split_ifs <;> omega) hmod
    split_ifs at heq <;> rcases heq with h | h | h <;> exact Fin.ext (by omega)
  refine existsHomogeneousLatinTrade_two_of_perm ha π hfix fun l₁ l₂ h ↦ ?_
  have h' : a l₁ + a (π l₁) = a l₂ + a (π l₂) := h; rw [hs l₁, hs l₂] at h'
  exact hs_inj l₁ l₂ (zmod_eq_of_lt (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h')

/-- **Complete existence of homogeneous Latin bitrades**: for all natural numbers `3 ≤ k ≤ m`,
a `(2, k, m)` homogeneous Latin bitrade exists. -/
theorem existsHomogeneousLatinTrade_two_of_le {k m : ℕ} (hk : 3 ≤ k) (hm : k ≤ m) :
    ExistsHomogeneousLatinTrade 2 k m := by
  induction m using Nat.strong_induction_on generalizing k with
  | ind m ih =>
    rcases eq_or_lt_of_le hm with rfl | hkm
    · exact existsHomogeneousLatinTrade_two_self (by omega : 2 ≤ k)
    · by_cases hlarge : 2 * k - 1 ≤ m
      · exact existsHomogeneousLatinTrade_two_of_two_mul_sub_one_le hk hlarge
      · by_cases hm_odd : m % 2 = 1
        · obtain ⟨t, rfl⟩ : ∃ t, m = 2 * t + 1 := ⟨(m - 1) / 2, by omega⟩
          have ht : 2 ≤ t := by omega
          by_cases hspec : t % 2 = 1 ∧ k = 2 * t
          · rcases hspec with ⟨ht_odd, rfl⟩
            by_cases hm3 : (2 * t + 1) % 3 = 0
            · let p := (2 * t + 1) / 3
              have hp3 : 3 * p = 2 * t + 1 := by omega
              have hsum_eq : ∑ i : Fin 3, (![p, p, p - 1] : Fin 3 → ℕ) i = 2 * t := by
                rw [Fin.sum_univ_three]; dsimp; omega
              rw [← hp3]; conv_lhs => rw [← hsum_eq]
              refine existsHomogeneousLatinTrade_two_sum_of_mols
                (LatinSquare.existsMols_two_of_not_two_mod_four (by decide : 3 % 4 ≠ 2))
                ![p, p, p - 1] fun i ↦ ?_
              fin_cases i <;> dsimp
              · exact ih p (by omega) (by omega) (le_refl p)
              · exact ih p (by omega) (by omega) (le_refl p)
              · exact ih p (by omega) (by omega) (by omega)
            · exact existsHomogeneousLatinTrade_two_pred_coprime_three ht hm3
          · exact existsHomogeneousLatinTrade_two_odd_aux ht (by omega) (by omega) hspec
        · obtain ⟨q, rfl⟩ : ∃ q, m = 2 * q := ⟨m / 2, by omega⟩
          have hq : 2 ≤ q := by omega
          by_cases hk_odd : k % 2 = 1
          · exact existsHomogeneousLatinTrade_two_even_odd hq (by omega) (by omega) hk_odd
          · by_cases hq_le6 : q ≤ 6
            · rcases (show q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 by omega) with rfl | rfl | rfl | rfl
              · obtain rfl : k = 4 := by omega
                exact consecList [0, 1, 2, 4] (by decide) (by decide) (by decide) (by decide)
              · obtain rfl : k = 6 := by omega
                exact consecList [0, 1, 2, 3, 4, 6]
                  (by decide) (by decide) (by decide) (by decide)
              · rcases (show k = 6 ∨ k = 8 by omega) with rfl | rfl
                · exact consecList [0, 1, 2, 3, 4, 6]
                    (by decide) (by decide) (by decide) (by decide)
                · exact consecList [0, 1, 2, 3, 5, 4, 8, 6]
                    (by decide) (by decide) (by decide) (by decide)
              · rcases (show k = 8 ∨ k = 10 by omega) with rfl | rfl
                · exact consecList [0, 1, 2, 3, 4, 5, 6, 8]
                    (by decide) (by decide) (by decide) (by decide)
                · exact consecList [0, 1, 2, 3, 4, 6, 5, 7, 11, 9]
                    (by decide) (by decide) (by decide) (by decide)
            · obtain ⟨k₁, rfl⟩ : ∃ k₁, k = 2 * k₁ := ⟨k / 2, by omega⟩
              exact existsHomogeneousLatinTrade_two_double (ih q (by omega) (by omega) (by omega))

/-- **Even `(2, 2, m)` Latin bitrades**: for every even natural number `m ≥ 2`, a `(2, 2, m)`
homogeneous Latin bitrade exists via the block-diagonal `2`-intercalate partition on
`Fin (m / 2) × ZMod 2`. -/
theorem existsHomogeneousLatinTrade_two_two_of_even {m : ℕ} (hm : Even m) (hm2 : 2 ≤ m) :
    ExistsHomogeneousLatinTrade 2 2 m := by
  classical
  obtain ⟨q, hq⟩ := hm; have hm_eq : q * 2 = m := by omega
  have hcard2 : (Finset.univ : Finset (ZMod 2)).card = 2 := by decide
  let T : ZMod 2 → (Fin q × ZMod 2) → (Fin q × ZMod 2) → Option (Fin q × ZMod 2) :=
    fun r (a₁, i₁) (a₂, i₂) ↦ if a₁ = a₂ then some (a₁, r + i₁ + i₂) else none
  have hT : IsHomogeneousLatinTrade 2 T := by
    rw [isHomogeneousLatinTrade_iff_decidableEq, isLatinTrade_iff]
    refine ⟨⟨fun r ↦ ?_, fun _ _ ⟨a₁, i₁⟩ ⟨a₂, i₂⟩ ↦ by simp only [T]; split_ifs <;> rfl,
        fun r₁ r₂ hr ⟨a₁, i₁⟩ ⟨a₂, i₂⟩ ⟨c, s⟩ h₁ h₂ ↦ ?_,
        fun r₁ r₂ ⟨a, i⟩ ↦ ?_, fun r₁ r₂ ⟨b, j⟩ ↦ ?_⟩,
      by simp [Fintype.card_prod, ZMod.card]; omega,
      fun r ⟨a, i⟩ ↦ ?_, fun r ⟨b, j⟩ ↦ ?_, fun r ⟨c, s⟩ ↦ ?_⟩
    · refine ⟨fun ⟨a, i⟩ ⟨b₁, j₁⟩ ⟨b₂, j₂⟩ ⟨c, s⟩ h₁ h₂ ↦ ?_,
        fun ⟨b, j⟩ ⟨a₁, i₁⟩ ⟨a₂, i₂⟩ ⟨c, s⟩ h₁ h₂ ↦ ?_⟩ <;>
        simp only [T] at h₁ h₂ <;> split_ifs at h₁ h₂ with hb₁ hb₂
      · exact Prod.ext (hb₁.symm.trans hb₂) (add_left_cancel ((Prod.ext_iff.mp
          (Option.some.inj h₁)).2.trans (Prod.ext_iff.mp (Option.some.inj h₂)).2.symm))
      · exact Prod.ext (hb₁.trans hb₂.symm) (add_left_cancel (add_right_cancel
          ((Prod.ext_iff.mp (Option.some.inj h₁)).2.trans
            (Prod.ext_iff.mp (Option.some.inj h₂)).2.symm)))
    · simp only [T] at h₁ h₂; split_ifs at h₁ h₂
      exact hr (add_right_cancel (add_right_cancel ((Prod.ext_iff.mp
        (Option.some.inj h₁)).2.trans (Prod.ext_iff.mp (Option.some.inj h₂)).2.symm)))
    · ext ⟨c, s⟩; simp only [mem_partialRowSymbols_iff, T]
      have hsym : ∀ r, (∃ p : Fin q × ZMod 2, (if a = p.1 then some (a, r + i + p.2) else none) =
          some (c, s)) ↔ a = c := fun r ↦
        ⟨fun ⟨⟨_, _⟩, hj⟩ ↦ by split_ifs at hj; exact (Prod.ext_iff.mp (Option.some.inj hj)).1,
         fun heq ↦ heq ▸ ⟨(a, s - (r + i)), by simp [add_sub_cancel]⟩⟩
      rw [hsym r₁, hsym r₂]
    · ext ⟨c, s⟩; simp only [mem_partialColSymbols_iff, T]
      have hsym : ∀ r, (∃ p : Fin q × ZMod 2, (if p.1 = b then some (p.1, r + p.2 + j) else none) =
          some (c, s)) ↔ b = c := fun r ↦
        ⟨fun ⟨⟨_, _⟩, hi⟩ ↦ by
           split_ifs at hi with hab; exact hab ▸ (Prod.ext_iff.mp (Option.some.inj hi)).1,
         fun heq ↦ heq ▸ ⟨(b, s - r - j), by simp [Prod.ext_iff]; ring⟩⟩
      rw [hsym r₁, hsym r₂]
    · refine Eq.trans (Finset.card_bij (fun (j : ZMod 2) _ ↦ (a, j))
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [T]⟩)
        (fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).2) (fun ⟨b, j⟩ hb ↦ by
          rcases eq_or_ne a b with rfl | hab; exacts [⟨j, Finset.mem_univ _, rfl⟩,
            by simp [T, hab] at hb])).symm hcard2
    · refine Eq.trans (Finset.card_bij (fun (i : ZMod 2) _ ↦ (b, i))
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [T]⟩)
        (fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).2) (fun ⟨a, i⟩ ha ↦ by
          rcases eq_or_ne a b with rfl | hab; exacts [⟨i, Finset.mem_univ _, rfl⟩,
            by simp [T, hab] at ha])).symm hcard2
    · refine Eq.trans (Finset.card_bij (fun (i : ZMod 2) _ ↦ ((c, i), (c, s - r - i)))
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [T]⟩)
        (fun _ _ _ _ h ↦ (Prod.ext_iff.mp (Prod.ext_iff.mp h).1).2)
        (fun ⟨⟨a, i⟩, ⟨b, j⟩⟩ hp ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, T, true_and] at hp
          split_ifs at hp with hab; subst hab
          obtain ⟨hc, hs⟩ := Prod.mk.inj (Option.some.inj hp); cases hc
          exact ⟨i, Finset.mem_univ _, Prod.ext rfl (Prod.ext rfl (by rw [← hs]; ring))⟩)).symm
        hcard2
  exact hT.existsHomogeneousLatinTrade (ZMod.card 2) (by simp [Fintype.card_prod, ZMod.card, hm_eq])

end BitradeExistence

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma trade_fin3_swap {α β : Type*} [Fintype α]
    {f₀ f₁ : α → Option β} (hcard : (Finset.univ.filter fun x ↦ (f₀ x).isSome).card = 2)
    (hsome : ∀ x, (f₀ x).isSome ↔ (f₁ x).isSome)
    (hne : ∀ x y, f₀ x = some y → f₁ x ≠ some y)
    (hset : {y | ∃ x, f₀ x = some y} = {y | ∃ x, f₁ x = some y})
    {x₁ x₂ : α} {y₁ y₂ : β} (hx : x₁ ≠ x₂) (h₁ : f₀ x₁ = some y₁) (h₂ : f₀ x₂ = some y₂) :
    f₁ x₁ = some y₂ := by
  classical
  have hflt : (Finset.univ.filter fun x ↦ (f₀ x).isSome) = {x₁, x₂} :=
    (Finset.eq_of_subset_of_card_le (fun x hx_mem ↦ by
        rcases Finset.mem_insert.mp hx_mem with rfl | hx'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Option.isSome_iff_exists.mpr ⟨y₁, h₁⟩⟩
        · rw [Finset.mem_singleton.mp hx']
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Option.isSome_iff_exists.mpr ⟨y₂, h₂⟩⟩)
      (by rw [hcard, Finset.card_pair hx])).symm
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp
    ((hsome x₁).mp (Option.isSome_iff_exists.mpr ⟨y₁, h₁⟩))
  obtain ⟨x', hx'⟩ : z ∈ {y | ∃ x, f₀ x = some y} := hset ▸ ⟨x₁, hz⟩
  have hx'_mem : x' ∈ ({x₁, x₂} : Finset α) :=
    hflt ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Option.isSome_iff_exists.mpr ⟨z, hx'⟩⟩
  rcases Finset.mem_insert.mp hx'_mem with hx'1 | hx''
  · rw [hx'1] at hx'
    exact False.elim (hne x₁ y₁ h₁ (Option.some.inj (hx'.symm.trans h₁) ▸ hz))
  · rw [Finset.mem_singleton.mp hx''] at hx'; exact (Option.some.inj (hx'.symm.trans h₂)) ▸ hz

/-- Positive witness for nontrivial `(2, 6, 8)` bitrade via
`existsHomogeneousLatinTrade_two_of_le`. -/
theorem existsHomogeneousLatinTrade_two_six_eight : ExistsHomogeneousLatinTrade 2 6 8 :=
  existsHomogeneousLatinTrade_two_of_le (by decide) (by decide)

/-- Positive witness for `(2, 2, 4)` bitrade via `existsHomogeneousLatinTrade_two_two_of_even`. -/
theorem existsHomogeneousLatinTrade_two_two_four : ExistsHomogeneousLatinTrade 2 2 4 :=
  existsHomogeneousLatinTrade_two_two_of_even ⟨2, rfl⟩ (by decide)

/-- Sharpness witness for parity in `existsHomogeneousLatinTrade_two_two_of_even`:
`¬ ExistsHomogeneousLatinTrade 2 2 3`. -/
theorem not_existsHomogeneousLatinTrade_two_two_three : ¬ ExistsHomogeneousLatinTrade 2 2 3 := by
  rintro ⟨T, hT⟩
  obtain ⟨j₁, hj₁, j₂, hj₂, hj12⟩ := Finset.one_lt_card.mp (by rw [hT.row_card 0 0]; decide :
    1 < (Finset.univ.filter fun j : Fin 3 ↦ (T 0 0 j).isSome).card)
  obtain ⟨s₁, hs₁⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hj₁).2
  obtain ⟨s₂, hs₂⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hj₂).2
  have hs12 : s₁ ≠ s₂ := fun heq ↦
    hj12 ((hT.isLatinTrade.isPartialLatinSquare 0).1 0 j₁ j₂ s₁ hs₁ (heq ▸ hs₂))
  have hne01 : ∀ i j s, T 0 i j = some s → T 1 i j ≠ some s := fun _ _ _ hs ↦
    hT.isLatinTrade.ne_of_ne (by decide : (0 : Fin 2) ≠ 1) hs
  have h10j1 : T 1 0 j₁ = some s₂ := trade_fin3_swap (hT.row_card 0 0)
    (hT.isLatinTrade.isSome_iff 0 1 0) (hne01 0) (hT.isLatinTrade.partialRowSymbols_eq 0 1 0)
    hj12 hs₁ hs₂
  have h10j2 : T 1 0 j₂ = some s₁ := trade_fin3_swap (hT.row_card 0 0)
    (hT.isLatinTrade.isSome_iff 0 1 0) (hne01 0) (hT.isLatinTrade.partialRowSymbols_eq 0 1 0)
    hj12.symm hs₂ hs₁
  obtain ⟨i₂, hi₂⟩ : s₂ ∈ partialColSymbols (T 0) j₁ := by
    rw [hT.isLatinTrade.partialColSymbols_eq 0 1 j₁]; exact ⟨0, h10j1⟩
  have hi2_ne0 : i₂ ≠ 0 := fun h ↦ hs12 (Option.some.inj (hs₁.symm.trans (h ▸ hi₂)))
  obtain ⟨i₁, hi₁⟩ : s₁ ∈ partialColSymbols (T 0) j₂ := by
    rw [hT.isLatinTrade.partialColSymbols_eq 0 1 j₂]; exact ⟨0, h10j2⟩
  have hi1_ne0 : i₁ ≠ 0 := fun h ↦ hs12 (Option.some.inj ((h ▸ hi₁).symm.trans hs₂))
  have h1i1j2 : T 1 i₁ j₂ = some s₂ := trade_fin3_swap (hT.col_card 0 j₂)
    (fun i ↦ hT.isLatinTrade.isSome_iff 0 1 i j₂) (fun i ↦ hne01 i j₂)
    (hT.isLatinTrade.partialColSymbols_eq 0 1 j₂) hi1_ne0 hi₁ hs₂
  obtain ⟨j₃, hj₃⟩ : s₂ ∈ partialRowSymbols (T 0) i₁ := by
    rw [hT.isLatinTrade.partialRowSymbols_eq 0 1 i₁]; exact ⟨j₂, h1i1j2⟩
  by_cases hi12 : i₁ = i₂
  · subst hi12
    obtain ⟨i₃, hi3⟩ : ∃ i₃ : Fin 3, i₃ ≠ 0 ∧ i₃ ≠ i₁ := by
      fin_cases i₁; exacts [(hi1_ne0 rfl).elim, ⟨2, by decide⟩, ⟨1, by decide⟩]
    have hnot : ∀ j s₀ si, T 0 0 j = some s₀ → T 0 i₁ j = some si → ¬ (T 0 i₃ j).isSome :=
      fun j s₀ si h0 hi hi3j ↦ by
        have hsub : ({0, i₁, i₃} : Finset (Fin 3)) ⊆
            Finset.univ.filter fun i : Fin 3 ↦ (T 0 i j).isSome := fun i hi_mem ↦ by
          rcases Finset.mem_insert.mp hi_mem with rfl | hi'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Option.isSome_iff_exists.mpr ⟨s₀, h0⟩⟩
          · rcases Finset.mem_insert.mp hi' with rfl | hi''
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Option.isSome_iff_exists.mpr ⟨si, hi⟩⟩
            · rw [Finset.mem_singleton.mp hi'']
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi3j⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [hi1_ne0.symm, hi3.1.symm]),
          Finset.card_pair hi3.2.symm, hT.col_card 0 j] at hle; omega
    have hsub : (Finset.univ.filter fun j : Fin 3 ↦ (T 0 i₃ j).isSome) ⊆
        Finset.univ \ {j₁, j₂} := fun j hj ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ by
      rcases Finset.mem_insert.mp h with hj_eq | h'
      · rw [hj_eq] at hj; exact hnot j₁ s₁ s₂ hs₁ hi₂ (Finset.mem_filter.mp hj).2
      · rw [Finset.mem_singleton.mp h'] at hj
        exact hnot j₂ s₂ s₁ hs₂ hi₁ (Finset.mem_filter.mp hj).2⟩
    have hle := Finset.card_le_card hsub
    rw [hT.row_card 0 i₃, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_pair hj12] at hle; omega
  · have hsub : ({(0, j₂), (i₂, j₁), (i₁, j₃)} : Finset (Fin 3 × Fin 3)) ⊆
        Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ T 0 p.1 p.2 = some s₂ := fun p hp ↦ by
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₂⟩
      · rcases Finset.mem_insert.mp hp' with rfl | hp''
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₂⟩
        · rw [Finset.mem_singleton.mp hp'']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₃⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hi2_ne0.symm, hi1_ne0.symm]),
      Finset.card_pair (fun h ↦ hi12 (Prod.ext_iff.mp h).1.symm), hT.sym_card 0 s₂] at hle
    omega

end Witnesses

end LatinTrade

end
