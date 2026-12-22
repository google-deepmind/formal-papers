module

public import PaperLib.Combinatorics.Additive.Barrycade.Basic

/-!
# Balanced Barrycades, Well-Dispersed Corrals, and Nakamigawa's Conjecture

Balanced (well-dispersed) barrycades and cyclic corrals, where the `n - 1` proper partial sums
of each barrycade row fall uniquely into the `n - 1` sections `{j * h + 1, ..., (j + 1) * h}` and
the `n` cyclic partial sums of each corral row fall uniquely into the `n` consecutive blocks of
size `h` in `ZMod (barrycadeWidth n)`. Includes the strict-monotonicity characterization of
balanced permutations, shift and reindexing invariance, small balanced witnesses, Nakamigawa's
conjecture, and nonexistence of a balanced breakfree corral of height `3`.

## Main declarations

- `PaperLib.Combinatorics.barrycadeSection`, `PaperLib.Combinatorics.barrycadeSection_disjoint`:
  sections `Set.Icc (j * h + 1) ((j + 1) * h)` partitioning `{1, ..., (n - 1) * h}`.
- `PaperLib.Combinatorics.IsBalancedPerm`, `PaperLib.Combinatorics.isBalancedPerm_iff_forall_mem`,
  `PaperLib.Combinatorics.IsBalancedBarrycade`,
  `PaperLib.Combinatorics.HasBalancedBreakfreeBarrycade`,
  `PaperLib.Combinatorics.BalancedBarrycadeConjecture`: balanced barrycades, strict-monotonicity
  characterization, and the balanced barrycade conjecture.
- `PaperLib.Combinatorics.barrycadeWidth_two_mul_sub_one`, `PaperLib.Combinatorics.corralBlock`,
  `PaperLib.Combinatorics.IsWellDispersedCorralAt`, `PaperLib.Combinatorics.IsBalancedCorral`,
  `PaperLib.Combinatorics.HasBalancedBreakfreeCorral`,
  `PaperLib.Combinatorics.NakamigawaCorralConjecture`,
  `PaperLib.Combinatorics.corralConjecture_two_mul_sub_one_of_nakamigawa`: well-dispersed cyclic
  blocks, balanced corrals, zero-offset reduction, and Nakamigawa's conjecture.
- `PaperLib.Combinatorics.hasBalancedBreakfreeBarrycade_two`,
  `PaperLib.Combinatorics.hasBalancedBreakfreeBarrycade_three`,
  `PaperLib.Combinatorics.hasBalancedBreakfreeCorral_one`,
  `PaperLib.Combinatorics.hasBalancedBreakfreeCorral_two`,
  `PaperLib.Combinatorics.hasBreakfreeCorral_three_five`,
  `PaperLib.Combinatorics.not_hasBalancedBreakfreeCorral_three`: small balanced witnesses,
  height-`3` unbalanced breakfree corral, and height-`3` balanced corral impossibility.

## References

* Jakub Binięda, Michał Dębski, Grzegorz Gutowski, Mateusz Milewski, *How to Construct High
  Barrycades*, arXiv:2609.24373 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Combinatorics

/-! ### 1. Balanced Barrycades -/

section BalancedBarrycade

/-- The `j`-th section `Set.Icc (j * h + 1) ((j + 1) * h)` of width `h` in `{1, 2, ...}`. -/
@[expose]
def barrycadeSection (h j : ℕ) : Set ℕ :=
  Set.Icc (j * h + 1) ((j + 1) * h)

lemma barrycadeSection_def (h j : ℕ) :
    barrycadeSection h j = Set.Icc (j * h + 1) ((j + 1) * h) := rfl

@[simp, grind =]
lemma mem_barrycadeSection_iff {h j x : ℕ} :
    x ∈ barrycadeSection h j ↔ j * h + 1 ≤ x ∧ x ≤ (j + 1) * h :=
  Set.mem_Icc

/-- Distinct sections of positive width `h` are disjoint. -/
theorem barrycadeSection_disjoint {h j₁ j₂ : ℕ} (hh : 0 < h) (hne : j₁ ≠ j₂) :
    Disjoint (barrycadeSection h j₁) (barrycadeSection h j₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  simp only [mem_barrycadeSection_iff] at hx₁ hx₂
  have h1_ge : j₁ ≤ (x - 1) / h := (Nat.le_div_iff_mul_le hh).mpr (by omega)
  have h1_lt : (x - 1) / h < j₁ + 1 := (Nat.div_lt_iff_lt_mul hh).mpr (by omega)
  have h2_ge : j₂ ≤ (x - 1) / h := (Nat.le_div_iff_mul_le hh).mpr (by omega)
  have h2_lt : (x - 1) / h < j₂ + 1 := (Nat.div_lt_iff_lt_mul hh).mpr (by omega)
  omega

/-- A permutation `ρ` of `{1, ..., n}` is `h`-balanced if each section `barrycadeSection h j`
(`0 ≤ j < n - 1`) contains a unique proper partial sum of `ρ`. -/
@[expose]
def IsBalancedPerm (h : ℕ) {n : ℕ} (ρ : Equiv.Perm (Fin n)) : Prop :=
  ∀ j : Fin (n - 1),
    ∃! k : Fin (n - 1), TauCeti.prefixSum (k.val + 1) (fun t ↦ (ρ t).val +
        1) ∈ barrycadeSection h j.val

lemma isBalancedPerm_def (h : ℕ) {n : ℕ} (ρ : Equiv.Perm (Fin n)) :
    IsBalancedPerm h ρ =
      (∀ j : Fin (n - 1),
        ∃! k : Fin (n - 1),
          TauCeti.prefixSum (k.val + 1) (fun t ↦ (ρ t).val + 1) ∈ barrycadeSection h j.val) := rfl

lemma isBalancedPerm_iff {h n : ℕ} {ρ : Equiv.Perm (Fin n)} :
    IsBalancedPerm h ρ ↔
      ∀ j : Fin (n - 1),
        ∃! k : Fin (n - 1),
          TauCeti.prefixSum (k.val + 1) (fun t ↦ (ρ t).val + 1) ∈ barrycadeSection h j.val :=
  Iff.rfl

private lemma strictMono_fin_eq_id {m : ℕ} {f : Fin m → Fin m} (hf : StrictMono f) (i : Fin m) :
    f i = i := by
  have hge : ∀ k : ℕ, (hk : k < m) → k ≤ (f ⟨k, hk⟩).val := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hlt : f ⟨k, by omega⟩ < f ⟨k + 1, hk⟩ := hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      have hih := ih (by omega)
      omega
  have hle : ∀ d k : ℕ, (hk : k < m) → m - 1 - k = d → (f ⟨k, hk⟩).val ≤ k := by
    intro d
    induction d with
    | zero =>
      intro k hk hd
      have hlt := (f ⟨k, hk⟩).isLt
      omega
    | succ d ih =>
      intro k hk hd
      have hlt : f ⟨k, hk⟩ < f ⟨k + 1, by omega⟩ := hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      have hih := ih (k + 1) (by omega) (by omega)
      omega
  exact Fin.ext (le_antisymm (hle (m - 1 - i.val) i.val i.isLt rfl) (hge i.val i.isLt))

/-- For `1 ≤ h`, a permutation `ρ` is `h`-balanced if and only if its `(j + 1)`-st proper
partial sum belongs to `barrycadeSection h j` for every `j : Fin (n - 1)`. -/
theorem isBalancedPerm_iff_forall_mem {h n : ℕ} (hh : 1 ≤ h) {ρ : Equiv.Perm (Fin n)} :
    IsBalancedPerm h ρ ↔
      ∀ j : Fin (n - 1),
        TauCeti.prefixSum (j.val + 1) (fun t ↦ (ρ t).val + 1) ∈ barrycadeSection h j.val := by
  let S : Fin (n - 1) → ℕ := fun k ↦ TauCeti.prefixSum (k.val + 1) (fun t ↦ (ρ t).val + 1)
  have hS : StrictMono S := by
    intro k₁ k₂ hlt
    have h := barrycadePartialSum_strictMono (fun _ : Fin 1 ↦ ρ) 0 hlt
    simpa only [S, barrycadePartialSum_def] using h
  constructor
  · intro hbal
    choose ϕ hϕ using fun j : Fin (n - 1) ↦ (hbal j).exists
    have hϕ_mono : StrictMono ϕ := by
      intro j₁ j₂ hlt
      have hx₁ := (mem_barrycadeSection_iff).mp (hϕ j₁)
      have hx₂ := (mem_barrycadeSection_iff).mp (hϕ j₂)
      have hmul : (j₁.val + 1) * h ≤ j₂.val * h := Nat.mul_le_mul_right h hlt
      exact hS.lt_iff_lt.mp (by dsimp only [S]; omega)
    intro j
    have hid : ϕ j = j := strictMono_fin_eq_id hϕ_mono j
    simpa only [hid] using hϕ j
  · intro hmem j
    refine ⟨j, hmem j, fun k hk ↦ ?_⟩
    by_contra hne
    have hdisj := barrycadeSection_disjoint (by omega : 0 < h) (Fin.val_ne_of_ne hne)
    exact Set.disjoint_left.mp hdisj (hmem k) hk

/-- A barrycade `ρ` of height `h` and order `n` is balanced when every row is `h`-balanced. -/
@[expose]
def IsBalancedBarrycade {h n : ℕ} (ρ : Fin h → Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin h, IsBalancedPerm h (ρ i)

lemma isBalancedBarrycade_def {h n : ℕ} (ρ : Fin h → Equiv.Perm (Fin n)) :
    IsBalancedBarrycade ρ = (∀ i : Fin h, IsBalancedPerm h (ρ i)) := rfl

lemma isBalancedBarrycade_iff {h n : ℕ} {ρ : Fin h → Equiv.Perm (Fin n)} :
    IsBalancedBarrycade ρ ↔ ∀ i : Fin h, IsBalancedPerm h (ρ i) :=
  Iff.rfl

/-- For `1 ≤ h`, a barrycade `ρ` is balanced if and only if `barrycadePartialSum ρ i j` lies in
`barrycadeSection h j.1` for every row `i` and proper prefix `j`. -/
theorem isBalancedBarrycade_iff_forall_mem {h n : ℕ} (hh : 1 ≤ h)
    {ρ : Fin h → Equiv.Perm (Fin n)} :
    IsBalancedBarrycade ρ ↔
      ∀ (i : Fin h) (j : Fin (n - 1)), barrycadePartialSum ρ i j ∈ barrycadeSection h j.val := by
  simp only [isBalancedBarrycade_iff, isBalancedPerm_iff_forall_mem hh, barrycadePartialSum_def]

/-- Reindexing rows of a balanced barrycade along an equivalence preserves balancedness. -/
theorem IsBalancedBarrycade.reindex {h h' n : ℕ} {ρ : Fin h → Equiv.Perm (Fin n)}
    (hρ : IsBalancedBarrycade ρ) (e : Fin h' ≃ Fin h) :
    IsBalancedBarrycade (ρ ∘ e) := by
  have hh : h' = h := by simpa using Fintype.card_congr e
  subst hh
  intro i
  exact hρ (e i)

/-- Existence of a balanced breakfree barrycade of height `h` and order `n`. -/
@[expose]
def HasBalancedBreakfreeBarrycade (h n : ℕ) : Prop :=
  ∃ ρ : Fin h → Equiv.Perm (Fin n), IsBreakfreeBarrycade ρ ∧ IsBalancedBarrycade ρ

lemma hasBalancedBreakfreeBarrycade_def (h n : ℕ) :
    HasBalancedBreakfreeBarrycade h n =
      ∃ ρ : Fin h → Equiv.Perm (Fin n), IsBreakfreeBarrycade ρ ∧ IsBalancedBarrycade ρ := rfl

lemma hasBalancedBreakfreeBarrycade_iff (h n : ℕ) :
    HasBalancedBreakfreeBarrycade h n ↔
      ∃ ρ : Fin h → Equiv.Perm (Fin n), IsBreakfreeBarrycade ρ ∧ IsBalancedBarrycade ρ :=
  Iff.rfl

/-- Any balanced breakfree barrycade yields a breakfree barrycade of the same parameters. -/
theorem HasBalancedBreakfreeBarrycade.hasBreakfreeBarrycade {h n : ℕ}
    (hH : HasBalancedBreakfreeBarrycade h n) : HasBreakfreeBarrycade h n :=
  let ⟨ρ, hbf, _⟩ := hH
  ⟨ρ, hbf⟩

/-- **Balanced Barrycade Conjecture**: for all `h ≥ 2`, there exists a balanced breakfree
barrycade of height `h` and optimal order `2 * h - 2`. -/
@[expose]
def BalancedBarrycadeConjecture : Prop :=
  ∀ h : ℕ, 2 ≤ h → HasBalancedBreakfreeBarrycade h (2 * h - 2)

lemma balancedBarrycadeConjecture_def :
    BalancedBarrycadeConjecture =
      ∀ h : ℕ, 2 ≤ h → HasBalancedBreakfreeBarrycade h (2 * h - 2) := rfl

lemma balancedBarrycadeConjecture_iff :
    BalancedBarrycadeConjecture ↔
      ∀ h : ℕ, 2 ≤ h → HasBalancedBreakfreeBarrycade h (2 * h - 2) :=
  Iff.rfl

end BalancedBarrycade

/-! ### 2. Balanced Corrals and Nakamigawa's Conjecture -/

section BalancedCorral

/-- For `1 ≤ h`, the triangular width of the optimal order `2 * h - 1` satisfies
`barrycadeWidth (2 * h - 1) = h * (2 * h - 1)`. -/
theorem barrycadeWidth_two_mul_sub_one {h : ℕ} (hh : 1 ≤ h) :
    barrycadeWidth (2 * h - 1) = h * (2 * h - 1) := by
  have hw := two_mul_barrycadeWidth (2 * h - 1)
  have hadd : 2 * h - 1 + 1 = 2 * h := by omega
  rw [hadd] at hw
  have hmul : 2 * barrycadeWidth (2 * h - 1) = 2 * (h * (2 * h - 1)) := by
    calc 2 * barrycadeWidth (2 * h - 1) = (2 * h - 1) * (2 * h) := hw
      _ = 2 * (h * (2 * h - 1)) := by ring
  omega

/-- The `k`-th cyclic block of size `h` anchored at `c` in `ZMod (barrycadeWidth n)`. -/
@[expose]
def corralBlock (h n : ℕ) (c : ZMod (barrycadeWidth n)) (k : Fin n) :
    Set (ZMod (barrycadeWidth n)) :=
  {x | (x - c).val / h = k.val}

lemma corralBlock_def (h n : ℕ) (c : ZMod (barrycadeWidth n)) (k : Fin n) :
    corralBlock h n c k = {x | (x - c).val / h = k.val} := rfl

@[simp, grind =]
lemma mem_corralBlock_iff {h n : ℕ} {c x : ZMod (barrycadeWidth n)} {k : Fin n} :
    x ∈ corralBlock h n c k ↔ (x - c).val / h = k.val :=
  Iff.rfl

/-- Translating both the element and anchor by a constant preserves corral block membership. -/
lemma mem_corralBlock_add_const {h n : ℕ} {c d x : ZMod (barrycadeWidth n)} {k : Fin n} :
    x + d ∈ corralBlock h n (c + d) k ↔ x ∈ corralBlock h n c k := by
  simp only [mem_corralBlock_iff, add_sub_add_right_eq_sub]

/-- A corral `(ρ, τ)` is well-dispersed at anchor `c` when every row visits each cyclic block
`corralBlock h n c k` uniquely. -/
@[expose]
def IsWellDispersedCorralAt {h n : ℕ} (c : ZMod (barrycadeWidth n))
    (ρ : Fin h → Equiv.Perm (Fin n)) (τ : Fin h → ℤ) : Prop :=
  ∀ i : Fin h, ∀ k : Fin n, ∃! j : Fin n, corralPartialSum ρ τ i j ∈ corralBlock h n c k

lemma isWellDispersedCorralAt_def {h n : ℕ} (c : ZMod (barrycadeWidth n))
    (ρ : Fin h → Equiv.Perm (Fin n)) (τ : Fin h → ℤ) :
    IsWellDispersedCorralAt c ρ τ =
      (∀ i : Fin h, ∀ k : Fin n, ∃! j : Fin n, corralPartialSum ρ τ i j ∈ corralBlock h n c k) :=
  rfl

lemma isWellDispersedCorralAt_iff {h n : ℕ} {c : ZMod (barrycadeWidth n)}
    {ρ : Fin h → Equiv.Perm (Fin n)} {τ : Fin h → ℤ} :
    IsWellDispersedCorralAt c ρ τ ↔
      ∀ i : Fin h, ∀ k : Fin n, ∃! j : Fin n, corralPartialSum ρ τ i j ∈ corralBlock h n c k :=
  Iff.rfl

/-- Translating all corral shifts by `d` translates the well-dispersed anchor by
`(d : ZMod (barrycadeWidth n))`. -/
theorem IsWellDispersedCorralAt.add_const {h n : ℕ} {c : ZMod (barrycadeWidth n)}
    {ρ : Fin h → Equiv.Perm (Fin n)} {τ : Fin h → ℤ}
    (hc : IsWellDispersedCorralAt c ρ τ) (d : ℤ) :
    IsWellDispersedCorralAt (c + (d : ZMod (barrycadeWidth n))) ρ (fun i ↦ τ i + d) := by
  intro i k
  simpa only [corralPartialSum_add_const, mem_corralBlock_add_const] using hc i k

private lemma corralPartialSum_comp {h h' n : ℕ} (ρ : Fin h → Equiv.Perm (Fin n))
    (τ : Fin h → ℤ) (e : Fin h' → Fin h) (i : Fin h') (j : Fin n) :
    corralPartialSum (ρ ∘ e) (τ ∘ e) i j = corralPartialSum ρ τ (e i) j := by
  simp only [corralPartialSum_def, Function.comp_apply]

/-- A corral `(ρ, τ)` is balanced (well-dispersed) if there exists an anchor `c` at which it is
well-dispersed. -/
@[expose]
def IsBalancedCorral {h n : ℕ} (ρ : Fin h → Equiv.Perm (Fin n)) (τ : Fin h → ℤ) : Prop :=
  ∃ c : ZMod (barrycadeWidth n), IsWellDispersedCorralAt c ρ τ

lemma isBalancedCorral_def {h n : ℕ} (ρ : Fin h → Equiv.Perm (Fin n)) (τ : Fin h → ℤ) :
    IsBalancedCorral ρ τ =
      ∃ c : ZMod (barrycadeWidth n), IsWellDispersedCorralAt c ρ τ := rfl

lemma isBalancedCorral_iff {h n : ℕ} {ρ : Fin h → Equiv.Perm (Fin n)} {τ : Fin h → ℤ} :
    IsBalancedCorral ρ τ ↔ ∃ c : ZMod (barrycadeWidth n), IsWellDispersedCorralAt c ρ τ :=
  Iff.rfl

/-- Translating all shifts of a balanced corral by a constant preserves balancedness. -/
theorem IsBalancedCorral.add_const {h n : ℕ} {ρ : Fin h → Equiv.Perm (Fin n)} {τ : Fin h → ℤ}
    (hρ : IsBalancedCorral ρ τ) (d : ℤ) :
    IsBalancedCorral ρ (fun i ↦ τ i + d) :=
  let ⟨c, hc⟩ := hρ
  ⟨c + (d : ZMod (barrycadeWidth n)), hc.add_const d⟩

/-- Reindexing rows of a balanced corral along an equivalence preserves balancedness. -/
theorem IsBalancedCorral.reindex {h h' n : ℕ} {ρ : Fin h → Equiv.Perm (Fin n)} {τ : Fin h → ℤ}
    (hρ : IsBalancedCorral ρ τ) (e : Fin h' ≃ Fin h) :
    IsBalancedCorral (ρ ∘ e) (τ ∘ e) := by
  have hh : h' = h := by simpa using Fintype.card_congr e
  subst hh
  rcases hρ with ⟨c, hc⟩
  exact ⟨c, fun i k ↦ by simpa only [corralPartialSum_comp] using hc (e i) k⟩

/-- Existence of a balanced breakfree corral of height `h` and optimal order `2 * h - 1`. -/
@[expose]
def HasBalancedBreakfreeCorral (h : ℕ) : Prop :=
  ∃ (ρ : Fin h → Equiv.Perm (Fin (2 * h - 1))) (τ : Fin h → ℤ),
    IsBreakfreeCorral ρ τ ∧ IsBalancedCorral ρ τ

lemma hasBalancedBreakfreeCorral_def (h : ℕ) :
    HasBalancedBreakfreeCorral h =
      ∃ (ρ : Fin h → Equiv.Perm (Fin (2 * h - 1))) (τ : Fin h → ℤ),
        IsBreakfreeCorral ρ τ ∧ IsBalancedCorral ρ τ := rfl

lemma hasBalancedBreakfreeCorral_iff (h : ℕ) :
    HasBalancedBreakfreeCorral h ↔
      ∃ (ρ : Fin h → Equiv.Perm (Fin (2 * h - 1))) (τ : Fin h → ℤ),
        IsBreakfreeCorral ρ τ ∧ IsBalancedCorral ρ τ :=
  Iff.rfl

/-- A balanced breakfree corral exists at height `h` if and only if one exists anchored at `0`. -/
theorem hasBalancedBreakfreeCorral_iff_zero_offset (h : ℕ) :
    HasBalancedBreakfreeCorral h ↔
      ∃ (ρ : Fin h → Equiv.Perm (Fin (2 * h - 1))) (τ : Fin h → ℤ),
        IsBreakfreeCorral ρ τ ∧ IsWellDispersedCorralAt 0 ρ τ := by
  constructor
  · rintro ⟨ρ, τ, hbf, c, hc⟩
    rcases Nat.eq_zero_or_pos h with rfl | hh
    · exact ⟨ρ, τ, hbf, fun i ↦ Fin.elim0 i⟩
    · have : NeZero (2 * h - 1) := ⟨by omega⟩
      let d : ℤ := ((-c).val : ℤ)
      have hcast : c + (d : ZMod (barrycadeWidth (2 * h - 1))) = 0 := by
        dsimp only [d]
        rw [Int.cast_natCast, ZMod.natCast_zmod_val, add_neg_cancel]
      refine ⟨ρ, fun i ↦ τ i + d, hbf.add_const d, ?_⟩
      simpa only [hcast] using hc.add_const d
  · rintro ⟨ρ, τ, hbf, h0⟩
    exact ⟨ρ, τ, hbf, 0, h0⟩

/-- Any balanced breakfree corral of height `h` yields a breakfree corral of height `h` and
order `2 * h - 1`. -/
theorem HasBalancedBreakfreeCorral.hasBreakfreeCorral {h : ℕ}
    (hH : HasBalancedBreakfreeCorral h) : HasBreakfreeCorral h (2 * h - 1) :=
  let ⟨ρ, τ, hbf, _⟩ := hH
  ⟨ρ, τ, hbf⟩

/-- **Nakamigawa's Well-Dispersed Partition Conjecture**: for every positive integer `h ≠ 3`,
there exists a balanced breakfree corral of height `h` and optimal order `2 * h - 1`. -/
@[expose]
def NakamigawaCorralConjecture : Prop :=
  ∀ h : ℕ, 1 ≤ h → h ≠ 3 → HasBalancedBreakfreeCorral h

lemma nakamigawaCorralConjecture_def :
    NakamigawaCorralConjecture =
      ∀ h : ℕ, 1 ≤ h → h ≠ 3 → HasBalancedBreakfreeCorral h := rfl

lemma nakamigawaCorralConjecture_iff :
    NakamigawaCorralConjecture ↔
      ∀ h : ℕ, 1 ≤ h → h ≠ 3 → HasBalancedBreakfreeCorral h :=
  Iff.rfl

end BalancedCorral

/-! ### 3. Small Witnesses and Height-3 Corral Impossibility -/

section SmallWitnesses

private def mkPerm {n : ℕ} (f g : Fin n → Fin n)
    (hfg : ∀ x, g (f x) = x) (hgf : ∀ x, f (g x) = x) : Equiv.Perm (Fin n) :=
  ⟨f, g, hfg, hgf⟩

private lemma prefixSum_one {n : ℕ} (hn : 0 < n) (f : Fin n → ℕ) :
    TauCeti.prefixSum 1 f = f ⟨0, hn⟩ := by
  rw [TauCeti.prefixSum_succ hn, TauCeti.prefixSum_zero, zero_add]

private lemma prefixSum_two {n : ℕ} (hn : 1 < n) (f : Fin n → ℕ) :
    TauCeti.prefixSum 2 f = f ⟨0, by omega⟩ + f ⟨1, hn⟩ := by
  rw [TauCeti.prefixSum_succ hn, prefixSum_one (by omega)]

private lemma prefixSum_three {n : ℕ} (hn : 2 < n) (f : Fin n → ℕ) :
    TauCeti.prefixSum 3 f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, hn⟩ := by
  rw [TauCeti.prefixSum_succ hn, prefixSum_two (by omega)]

private lemma prefixSum_four {n : ℕ} (hn : 3 < n) (f : Fin n → ℕ) :
    TauCeti.prefixSum 4 f =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, hn⟩ := by
  rw [TauCeti.prefixSum_succ hn, prefixSum_three (by omega)]

private lemma prefixSum_five {n : ℕ} (hn : 4 < n) (f : Fin n → ℕ) :
    TauCeti.prefixSum 5 f =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ + f ⟨4, hn⟩ := by
  rw [TauCeti.prefixSum_succ hn, prefixSum_four (by omega)]

/-- Optimal balanced breakfree barrycade witness at `h = 2`, `n = 2`. -/
theorem hasBalancedBreakfreeBarrycade_two : HasBalancedBreakfreeBarrycade 2 2 := by
  let ρ : Fin 2 → Equiv.Perm (Fin 2) := fun i ↦ if i.val = 0 then Equiv.refl _ else Equiv.swap 0 1
  refine ⟨ρ, ?_, ?_⟩
  · intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂
    · rfl
    · dsimp only at heq
      rw [barrycadePartialSum_def, barrycadePartialSum_def, prefixSum_one (by omega),
        prefixSum_one (by omega)] at heq
      simp only [ρ] at heq
      exact absurd heq (by decide)
    · dsimp only at heq
      rw [barrycadePartialSum_def, barrycadePartialSum_def, prefixSum_one (by omega),
        prefixSum_one (by omega)] at heq
      simp only [ρ] at heq
      exact absurd heq (by decide)
    · rfl
  · rw [isBalancedBarrycade_iff_forall_mem (by omega)]
    intro i j
    fin_cases i <;> fin_cases j <;>
      · rw [barrycadePartialSum_def, prefixSum_one (by omega)]
        simp [ρ]

/-- Optimal balanced breakfree barrycade witness at `h = 3`, `n = 4`: rows `(1, 4, 2, 3)`,
`(2, 4, 3, 1)`, and `(3, 1, 4, 2)`. -/
theorem hasBalancedBreakfreeBarrycade_three : HasBalancedBreakfreeBarrycade 3 4 := by
  let p0 : Equiv.Perm (Fin 4) :=
    mkPerm (fun x ↦ match x.val with | 0 => 0 | 1 => 3 | 2 => 1 | _ => 2)
      (fun x ↦ match x.val with | 0 => 0 | 1 => 2 | 2 => 3 | _ => 1)
      (by intro x; fin_cases x <;> rfl) (by intro x; fin_cases x <;> rfl)
  let p1 : Equiv.Perm (Fin 4) :=
    mkPerm (fun x ↦ match x.val with | 0 => 1 | 1 => 3 | 2 => 2 | _ => 0)
      (fun x ↦ match x.val with | 0 => 3 | 1 => 0 | 2 => 2 | _ => 1)
      (by intro x; fin_cases x <;> rfl) (by intro x; fin_cases x <;> rfl)
  let p2 : Equiv.Perm (Fin 4) :=
    mkPerm (fun x ↦ match x.val with | 0 => 2 | 1 => 0 | 2 => 3 | _ => 1)
      (fun x ↦ match x.val with | 0 => 1 | 1 => 3 | 2 => 0 | _ => 2)
      (by intro x; fin_cases x <;> rfl) (by intro x; fin_cases x <;> rfl)
  let ρ : Fin 3 → Equiv.Perm (Fin 4) := fun i ↦ match i.val with | 0 => p0 | 1 => p1 | _ => p2
  let valTab : Fin 3 × Fin 3 → Fin 9 := fun p ↦
    match p.1.val, p.2.val with
    | 0, 0 => 0 | 0, 1 => 4 | 0, 2 => 6
    | 1, 0 => 1 | 1, 1 => 5 | 1, 2 => 8
    | 2, 0 => 2 | 2, 1 => 3 | _, _ => 7
  let invTab : Fin 9 → Fin 3 × Fin 3 := fun z ↦
    match z.val with
    | 0 => (0, 0) | 1 => (1, 0) | 2 => (2, 0)
    | 3 => (2, 1) | 4 => (0, 1) | 5 => (1, 1)
    | 6 => (0, 2) | 7 => (2, 2) | _ => (1, 2)
  have hval : ∀ i : Fin 3, ∀ j : Fin 3,
      barrycadePartialSum ρ i j = (valTab (i, j)).val + 1 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
      | (rw [barrycadePartialSum_def, prefixSum_one (by omega)]; rfl)
      | (rw [barrycadePartialSum_def, prefixSum_two (by omega)]; rfl)
      | (rw [barrycadePartialSum_def, prefixSum_three (by omega)]; rfl)
  have hinv : Function.LeftInverse invTab valTab := by
    intro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨ρ, ?_, ?_⟩
  · intro p₁ p₂ heq
    have hv : (valTab p₁).val + 1 = (valTab p₂).val + 1 := by
      simpa only [hval] using heq
    exact hinv.injective (Fin.ext (by omega))
  · rw [isBalancedBarrycade_iff_forall_mem (by omega)]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hval, valTab, mem_barrycadeSection_iff]

/-- Optimal balanced breakfree corral witness at `h = 1`, `n = 1`. -/
theorem hasBalancedBreakfreeCorral_one : HasBalancedBreakfreeCorral 1 := by
  refine ⟨fun _ ↦ Equiv.refl _, fun _ ↦ 0, ?_, 0, ?_⟩
  · intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ _
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · intro i k
    refine ⟨0, ?_, fun j _ ↦ Fin.ext (by omega)⟩
    simp only [mem_corralBlock_iff, sub_zero]
    have hv0 : (corralPartialSum (fun _ : Fin 1 ↦ Equiv.refl (Fin 1)) (fun _ ↦ 0) i 0).val = 0 := by
      have hlt : (corralPartialSum (fun _ : Fin 1 ↦ Equiv.refl (Fin 1)) (fun _ ↦ 0) i 0).val < 1 :=
        ZMod.val_lt _
      omega
    have hk0 : k.val = 0 := by omega
    rw [hv0, hk0, Nat.zero_div]

private lemma hasBalancedBreakfreeCorral_two_aux :
    ∃ (ρ : Fin 2 → Equiv.Perm (Fin 3)) (τ : Fin 2 → ℤ),
      IsBreakfreeCorral ρ τ ∧ IsWellDispersedCorralAt 0 ρ τ := by
  let ρ : Fin 2 → Equiv.Perm (Fin 3) := fun i ↦ if i.val = 0 then finRotate 3 else Equiv.swap 0 1
  let τ : Fin 2 → ℤ := fun i ↦ if i.val = 0 then 0 else 1
  let valTab : Fin 2 × Fin 3 → ZMod (barrycadeWidth 3) := fun p ↦
    match p.1.val, p.2.val with
    | 0, 0 => 2
    | 0, 1 => 5
    | 0, 2 => 0
    | 1, 0 => 3
    | 1, 1 => 4
    | _, _ => 1
  let invTab : ZMod (barrycadeWidth 3) → Fin 2 × Fin 3 := fun z ↦
    match z.val with
    | 0 => (0, 2)
    | 1 => (1, 2)
    | 2 => (0, 0)
    | 3 => (1, 0)
    | 4 => (1, 1)
    | _ => (0, 1)
  have htab : ∀ i : Fin 2, ∀ j : Fin 3, corralPartialSum ρ τ i j = valTab (i, j) := by
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp only [corralPartialSum_def, ρ, τ, valTab]
    · rw [prefixSum_one (by omega)]; decide
    · rw [prefixSum_two (by omega)]; decide
    · rw [prefixSum_three (by omega)]; decide
    · rw [prefixSum_one (by omega)]; decide
    · rw [prefixSum_two (by omega)]; decide
    · rw [prefixSum_three (by omega)]; decide
  have hinv : Function.LeftInverse invTab valTab := by
    intro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> decide
  refine ⟨ρ, τ, ?_, ?_⟩
  · intro p₁ p₂ heq
    dsimp only at heq
    rw [htab p₁.1 p₁.2, htab p₂.1 p₂.2] at heq
    exact hinv.injective heq
  · intro i k
    have hmem : ∀ i' : Fin 2, ∀ j' k' : Fin 3,
        corralPartialSum ρ τ i' j' ∈ corralBlock 2 3 0 k' ↔ (valTab (i', j')).val / 2 = k'.val := by
      intro i' j' k'
      simp only [mem_corralBlock_iff, sub_zero, htab]
    fin_cases i <;> fin_cases k
    · refine ⟨2, (hmem 0 2 0).mpr (by decide), fun j hj ↦ ?_⟩
      dsimp only at hj; rw [hmem] at hj; fin_cases j <;> first | rfl | exact absurd hj (by decide)
    · refine ⟨0, (hmem 0 0 1).mpr (by decide), fun j hj ↦ ?_⟩
      dsimp only at hj; rw [hmem] at hj; fin_cases j <;> first | rfl | exact absurd hj (by decide)
    · refine ⟨1, (hmem 0 1 2).mpr (by decide), fun j hj ↦ ?_⟩
      dsimp only at hj; rw [hmem] at hj; fin_cases j <;> first | rfl | exact absurd hj (by decide)
    · refine ⟨2, (hmem 1 2 0).mpr (by decide), fun j hj ↦ ?_⟩
      dsimp only at hj; rw [hmem] at hj; fin_cases j <;> first | rfl | exact absurd hj (by decide)
    · refine ⟨0, (hmem 1 0 1).mpr (by decide), fun j hj ↦ ?_⟩
      dsimp only at hj; rw [hmem] at hj; fin_cases j <;> first | rfl | exact absurd hj (by decide)
    · refine ⟨1, (hmem 1 1 2).mpr (by decide), fun j hj ↦ ?_⟩
      dsimp only at hj; rw [hmem] at hj; fin_cases j <;> first | rfl | exact absurd hj (by decide)

/-- Optimal balanced breakfree corral witness at `h = 2`, `n = 3`: rows `(2, 3, 1)` with shift `0`
and `(2, 1, 3)` with shift `1`. -/
theorem hasBalancedBreakfreeCorral_two : HasBalancedBreakfreeCorral 2 :=
  let ⟨ρ, τ, hbf, h0⟩ := hasBalancedBreakfreeCorral_two_aux
  ⟨ρ, τ, hbf, 0, h0⟩

/-- Unbalanced breakfree corral witness at `h = 3`, `n = 5`: rows `(3, 1, 2, 5, 4)`,
`(4, 3, 1, 5, 2)`, and `(5, 3, 2, 1, 4)` with shifts `(0, 1, 2)`. -/
theorem hasBreakfreeCorral_three_five : HasBreakfreeCorral 3 5 := by
  let f0 : Fin 5 → Fin 5 := fun x ↦ match x.val with | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 4 | _ => 3
  let g0 : Fin 5 → Fin 5 := fun x ↦ match x.val with | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 4 | _ => 3
  let f1 : Fin 5 → Fin 5 := fun x ↦ match x.val with | 0 => 3 | 1 => 2 | 2 => 0 | 3 => 4 | _ => 1
  let g1 : Fin 5 → Fin 5 := fun x ↦ match x.val with | 0 => 2 | 1 => 4 | 2 => 1 | 3 => 0 | _ => 3
  let f2 : Fin 5 → Fin 5 := fun x ↦ match x.val with | 0 => 4 | 1 => 2 | 2 => 1 | 3 => 0 | _ => 3
  let g2 : Fin 5 → Fin 5 := fun x ↦ match x.val with | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 4 | _ => 0
  let p0 : Equiv.Perm (Fin 5) :=
    mkPerm f0 g0 (by intro x; fin_cases x <;> rfl) (by intro x; fin_cases x <;> rfl)
  let p1 : Equiv.Perm (Fin 5) :=
    mkPerm f1 g1 (by intro x; fin_cases x <;> rfl) (by intro x; fin_cases x <;> rfl)
  let p2 : Equiv.Perm (Fin 5) :=
    mkPerm f2 g2 (by intro x; fin_cases x <;> rfl) (by intro x; fin_cases x <;> rfl)
  let ρ : Fin 3 → Equiv.Perm (Fin 5) := fun i ↦ match i.val with | 0 => p0 | 1 => p1 | _ => p2
  let τ : Fin 3 → ℤ := fun i ↦ (i.val : ℤ)
  let valTab : Fin 3 × Fin 5 → ZMod (barrycadeWidth 5) := fun p ↦
    match p.1.val, p.2.val with
    | 0, 0 => 3 | 0, 1 => 4 | 0, 2 => 6 | 0, 3 => 11 | 0, 4 => 0
    | 1, 0 => 5 | 1, 1 => 8 | 1, 2 => 9 | 1, 3 => 14 | 1, 4 => 1
    | 2, 0 => 7 | 2, 1 => 10 | 2, 2 => 12 | 2, 3 => 13 | _, _ => 2
  let invTab : ZMod (barrycadeWidth 5) → Fin 3 × Fin 5 := fun z ↦
    match z.val with
    | 0 => (0, 4) | 1 => (1, 4) | 2 => (2, 4) | 3 => (0, 0) | 4 => (0, 1)
    | 5 => (1, 0) | 6 => (0, 2) | 7 => (2, 0) | 8 => (1, 1) | 9 => (1, 2)
    | 10 => (2, 1) | 11 => (0, 3) | 12 => (2, 2) | 13 => (2, 3) | _ => (1, 3)
  have htab : ∀ i : Fin 3, ∀ j : Fin 5, corralPartialSum ρ τ i j = valTab (i, j) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      dsimp only [corralPartialSum_def, ρ, τ, p0, p1, p2, mkPerm, valTab] <;>
      first
      | (rw [prefixSum_one (by omega)]; decide)
      | (rw [prefixSum_two (by omega)]; decide)
      | (rw [prefixSum_three (by omega)]; decide)
      | (rw [prefixSum_four (by omega)]; decide)
      | (rw [prefixSum_five (by omega)]; decide)
  have hinv : Function.LeftInverse invTab valTab := by
    intro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> decide
  refine ⟨ρ, τ, ?_⟩
  intro p₁ p₂ heq
  dsimp only at heq
  rw [htab p₁.1 p₁.2, htab p₂.1 p₂.2] at heq
  exact hinv.injective heq

/-- Nakamigawa's conjecture implies the optimal-order case `n = 2 * h - 1` of `CorralConjecture`
for all `h ≥ 1`. -/
theorem corralConjecture_two_mul_sub_one_of_nakamigawa (hNak : NakamigawaCorralConjecture)
    {h : ℕ} (hh : 1 ≤ h) : HasBreakfreeCorral h (2 * h - 1) := by
  by_cases hh3 : h = 3
  · subst hh3
    exact hasBreakfreeCorral_three_five
  · exact (hNak h hh hh3).hasBreakfreeCorral

private lemma zmod_bw5_val_add (a : ZMod (barrycadeWidth 5)) {m : ℕ} (hm : m < 15) :
    (a + (m : ZMod (barrycadeWidth 5))).val = (a.val + m) % 15 := by
  rw [ZMod.val_add, ZMod.val_natCast]
  have hlt : m < barrycadeWidth 5 := hm
  change (a.val + m % barrycadeWidth 5) % barrycadeWidth 5 = (a.val + m) % 15
  rw [Nat.mod_eq_of_lt hlt]
  rfl

private lemma zmod_bw5_val_lt (a : ZMod (barrycadeWidth 5)) : a.val < 15 :=
  ZMod.val_lt a

private lemma block_advance_bound {w a b : ℕ} (ha : a < 15) (hw1 : 1 ≤ w) (hw5 : w ≤ 5)
    (hb : b = (a + w) % 15) (hne : b / 3 ≠ a / 3) :
    1 ≤ (b / 3 + 5 - a / 3) % 5 ∧ (b / 3 + 5 - a / 3) % 5 ≤ (if w ≤ 3 then 1 else 2) := by
  split_ifs <;> omega

private lemma sum_fin_five (f : Fin 5 → ℕ) :
    ∑ k : Fin 5, f k = f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + (f 2 + (f 3 + f 4))) = f 0 + f 1 + f 2 + f 3 + f 4
  omega

private lemma sum_fin_three (f : Fin 3 → ℕ) :
    ∑ k : Fin 3, f k = f 0 + f 1 + f 2 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + (f 1 + f 2) = f 0 + f 1 + f 2
  omega

private lemma fin5_sub_cast_zmod5 (p q : Fin 5) :
    ((p - q).val : ZMod 5) = (p.val : ZMod 5) - (q.val : ZMod 5) := by
  fin_cases p <;> fin_cases q <;> decide

private def validSeq5 (a b c d e : Fin 3) : Bool :=
  let d0 := b.val + 2 - a.val
  let d1 := c.val + 2 - b.val
  let d2 := d.val + 2 - c.val
  let d3 := e.val + 2 - d.val
  let d4 := a.val + 2 - e.val
  d0 != d1 && d0 != d2 && d0 != d3 && d0 != d4 &&
    d1 != d2 && d1 != d3 && d1 != d4 &&
      d2 != d3 && d2 != d4 && d3 != d4

private def otherFin3 (v : Fin 3) (b : Bool) : Fin 3 :=
  if v.val = 0 then (if b then 2 else 1)
  else if v.val = 1 then (if b then 2 else 0)
  else (if b then 1 else 0)

private lemma eq_otherFin3_pair {v u w : Fin 3} (huv : u ≠ v) (hwv : w ≠ v) (huw : u ≠ w) :
    ∃ b : Bool, u = otherFin3 v b ∧ w = otherFin3 v (!b) := by
  fin_cases v <;> fin_cases u <;> fin_cases w <;> simp_all [otherFin3]

private lemma validSeq5_zero_two_all :
    ∀ u v w : Fin 3,
      validSeq5 0 2 u v w = true →
        ((if u = 1 then 1 else 0) + (if v = 1 then 1 else 0) + (if w = 1 then 1 else 0) ≤ 2) ∧
        ((if u = 1 then 1 else 0) + (if v = 1 then 1 else 0) + (if w = 1 then 1 else 0) = 2 →
          (u = 0 ∧ v = 1 ∧ w = 1) ∨ (u = 1 ∧ v = 1 ∧ w = 2)) := by
  decide

private lemma no_complement_validSeq5_all :
    ∀ pat b0 b1 b2 b3 b4 : Bool,
      let u := if pat then (0 : Fin 3) else 1
      let w := if pat then (1 : Fin 3) else 2
      ¬ (validSeq5 (otherFin3 0 b0) (otherFin3 2 b1) (otherFin3 u b2)
          (otherFin3 1 b3) (otherFin3 w b4) = true ∧
        validSeq5 (otherFin3 0 (!b0)) (otherFin3 2 (!b1)) (otherFin3 u (!b2))
          (otherFin3 1 (!b3)) (otherFin3 w (!b4)) = true) := by
  decide

private lemma validSeq5_of_inj {y : Fin 5 → Fin 3}
    (hy : Function.Injective (fun k : Fin 5 ↦ (y (k + 1)).val + 2 - (y k).val)) (a : Fin 5) :
    validSeq5 (y a) (y (a + 1)) (y (a + 2)) (y (a + 3)) (y (a + 4)) = true := by
  let d : Fin 5 → ℕ := fun k ↦ (y (k + 1)).val + 2 - (y k).val
  have hne : ∀ i j : Fin 5, i ≠ j → d (a + i) ≠ d (a + j) := fun i j hij heq ↦
    hij (add_left_cancel (hy heq))
  have h0 : (y (a + 1)).val + 2 - (y a).val = d (a + 0) := by simp [d]
  have h1 : (y (a + 2)).val + 2 - (y (a + 1)).val = d (a + 1) := by
    simp only [d, show a + 1 + 1 = a + 2 from by rw [add_assoc]; rfl]
  have h2 : (y (a + 3)).val + 2 - (y (a + 2)).val = d (a + 2) := by
    simp only [d, show a + 2 + 1 = a + 3 from by rw [add_assoc]; rfl]
  have h3 : (y (a + 4)).val + 2 - (y (a + 3)).val = d (a + 3) := by
    simp only [d, show a + 3 + 1 = a + 4 from by rw [add_assoc]; rfl]
  have h4 : (y a).val + 2 - (y (a + 4)).val = d (a + 4) := by
    simp only [d, show a + 4 + 1 = a from by
      calc a + 4 + 1 = a + (4 + 1 : Fin 5) := add_assoc a 4 1
        _ = a + 0 := by rw [show (4 + 1 : Fin 5) = 0 from rfl]
        _ = a := add_zero a]
  simp only [validSeq5, Bool.and_eq_true, bne_iff_ne]
  rw [h0, h1, h2, h3, h4]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hne 0 1 (by decide), hne 0 2 (by decide)⟩, hne 0 3 (by decide)⟩,
    hne 0 4 (by decide)⟩, hne 1 2 (by decide)⟩, hne 1 3 (by decide)⟩, hne 1 4 (by decide)⟩,
    hne 2 3 (by decide)⟩, hne 2 4 (by decide)⟩, hne 3 4 (by decide)⟩

private lemma corral_five_step_eq (ρ : Fin 3 → Equiv.Perm (Fin 5)) (τ : Fin 3 → ℤ)
    (i : Fin 3) (j : Fin 5) :
    corralPartialSum ρ τ i (j + 1) =
      corralPartialSum ρ τ i j + (((ρ i (j + 1)).val + 1 : ℕ) : ZMod (barrycadeWidth 5)) := by
  by_cases hj : j.val + 1 < 5
  · have hj1 : j + 1 = ⟨j.val + 1, hj⟩ := Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt hj])
    simp only [corralPartialSum_def, hj1, TauCeti.prefixSum_succ hj]
    push_cast
    ring
  · have hj4 : j = Fin.last 4 := Fin.ext (by change j.val = 4; omega)
    subst hj4
    have h0eq : Fin.last 4 + (1 : Fin 5) = 0 := by decide
    rw [h0eq, corralPartialSum_last, corralPartialSum_def]
    simp only [Fin.val_zero, zero_add, TauCeti.prefixSum_succ (show 0 < 5 by omega),
      TauCeti.prefixSum_zero]
    push_cast
    ring

private lemma corral_five_blk_bijective {ρ : Fin 3 → Equiv.Perm (Fin 5)} {τ : Fin 3 → ℤ}
    (h0 : IsWellDispersedCorralAt 0 ρ τ) (i : Fin 3) :
    Function.Bijective (fun j : Fin 5 ↦
      (⟨(corralPartialSum ρ τ i j).val / 3,
        by have hlt := zmod_bw5_val_lt (corralPartialSum ρ τ i j); omega⟩ : Fin 5)) := by
  let blk : Fin 5 → Fin 5 := fun j ↦
    ⟨(corralPartialSum ρ τ i j).val / 3,
      by have hlt := zmod_bw5_val_lt (corralPartialSum ρ τ i j); omega⟩
  have hmem : ∀ j k, blk j = k ↔ corralPartialSum ρ τ i j ∈ corralBlock 3 5 0 k := by
    intro j k
    simp only [blk, mem_corralBlock_iff, sub_zero, Fin.ext_iff]
  refine ⟨fun j₁ j₂ heq ↦ ?_, fun k ↦ ?_⟩
  · have h1 : corralPartialSum ρ τ i j₁ ∈ corralBlock 3 5 0 (blk j₁) := (hmem j₁ _).mp rfl
    have h2 : corralPartialSum ρ τ i j₂ ∈ corralBlock 3 5 0 (blk j₁) := (hmem j₂ _).mp heq.symm
    exact (h0 i (blk j₁)).unique h1 h2
  · obtain ⟨j, hj, _⟩ := h0 i k
    exact ⟨j, (hmem j k).mpr hj⟩

private lemma corral_five_blk_succ {ρ : Fin 3 → Equiv.Perm (Fin 5)} {τ : Fin 3 → ℤ}
    (h0 : IsWellDispersedCorralAt 0 ρ τ) (i : Fin 3) :
    let blk : Fin 5 → Fin 5 := fun j ↦
      ⟨(corralPartialSum ρ τ i j).val / 3,
        by have hlt := zmod_bw5_val_lt (corralPartialSum ρ τ i j); omega⟩
    ∀ j : Fin 5, blk (j + 1) = blk j + 1 := by
  intro blk j
  let adv : Fin 5 → ℕ := fun t ↦ (blk (t + 1) - blk t).val
  have hbij := corral_five_blk_bijective h0 i
  have hadv_bound : ∀ t : Fin 5,
      1 ≤ adv t ∧ adv t ≤ (if (ρ i (t + 1)).val + 1 ≤ 3 then 1 else 2) := by
    intro t
    have hval_eq : (corralPartialSum ρ τ i (t + 1)).val =
        ((corralPartialSum ρ τ i t).val + ((ρ i (t + 1)).val + 1)) % 15 := by
      rw [corral_five_step_eq ρ τ i t, zmod_bw5_val_add _ (by omega)]
    have hne : (corralPartialSum ρ τ i (t + 1)).val / 3 ≠
        (corralPartialSum ρ τ i t).val / 3 := by
      intro hdiv
      have ht := hbij.1 (Fin.ext hdiv)
      have hv := congrArg Fin.val ht
      simp [Fin.val_add] at hv
      omega
    have hlt1 : (corralPartialSum ρ τ i t).val / 3 < 5 := by
      have := zmod_bw5_val_lt (corralPartialSum ρ τ i t); omega
    have hadv_eq : adv t =
        ((corralPartialSum ρ τ i (t + 1)).val / 3 + 5 -
          (corralPartialSum ρ τ i t).val / 3) % 5 := by
      dsimp only [adv, blk]
      rw [Fin.val_sub]
      dsimp only
      congr 1
      omega
    rw [hadv_eq]
    exact block_advance_bound (zmod_bw5_val_lt _) (by omega) (by omega) hval_eq hne
  have hsum_le : ∑ t : Fin 5, adv t ≤ 7 := by
    have h1 : ∑ t : Fin 5, adv t ≤ ∑ t : Fin 5, (if (ρ i (t + 1)).val + 1 ≤ 3 then 1 else 2) :=
      Finset.sum_le_sum fun t _ ↦ (hadv_bound t).2
    let e : Fin 5 ≃ Fin 5 := (Equiv.addRight (1 : Fin 5)).trans (ρ i)
    have h2 : ∑ t : Fin 5, (if (ρ i (t + 1)).val + 1 ≤ 3 then 1 else 2) =
        ∑ u : Fin 5, (if u.val + 1 ≤ 3 then 1 else 2) :=
      Equiv.sum_comp e (fun u : Fin 5 ↦ if u.val + 1 ≤ 3 then 1 else 2)
    have h3 : (∑ u : Fin 5, (if u.val + 1 ≤ 3 then 1 else 2)) = 7 := by decide
    omega
  have hsum_mod : (∑ t : Fin 5, adv t) % 5 = 0 := by
    have hcast : ((∑ t : Fin 5, adv t : ℕ) : ZMod 5) = 0 := by
      rw [Nat.cast_sum]
      calc ∑ t : Fin 5, ((adv t : ℕ) : ZMod 5)
          = ∑ t : Fin 5, (((blk (t + 1)).val : ZMod 5) - ((blk t).val : ZMod 5)) := by
            refine Finset.sum_congr rfl fun t _ ↦ fin5_sub_cast_zmod5 _ _
        _ = ∑ t : Fin 5, ((blk (t + 1)).val : ZMod 5) - ∑ t : Fin 5, ((blk t).val : ZMod 5) :=
            Finset.sum_sub_distrib _ _
        _ = 0 := by
            have hrot := Equiv.sum_comp (Equiv.addRight (1 : Fin 5))
              (fun t ↦ ((blk t).val : ZMod 5))
            change (∑ t : Fin 5, ((blk (t + 1)).val : ZMod 5)) = _ at hrot
            rw [hrot, sub_self]
    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ 5).mp hcast)
  have hsum_ge : 5 ≤ ∑ t : Fin 5, adv t := by
    calc 5 = ∑ _ : Fin 5, 1 := by decide
      _ ≤ ∑ t : Fin 5, adv t := Finset.sum_le_sum fun t _ ↦ (hadv_bound t).1
  have hadv_one : adv j = 1 := by
    have hle1 : adv j ≤ 1 := by
      by_contra hgt
      have hsplit := Finset.add_sum_erase Finset.univ adv (Finset.mem_univ j)
      have hrest : 4 ≤ ∑ k ∈ Finset.univ.erase j, adv k := by
        calc 4 = ∑ _ ∈ Finset.univ.erase j, 1 := by simp
          _ ≤ ∑ k ∈ Finset.univ.erase j, adv k :=
              Finset.sum_le_sum fun k _ ↦ (hadv_bound k).1
      omega
    have hge1 := (hadv_bound j).1
    omega
  exact (eq_add_of_sub_eq (Fin.ext hadv_one)).trans (add_comm _ _)

private lemma corral_five_x_pattern {x : Fin 5 → Fin 3}
    (hval : Function.Injective (fun k : Fin 5 ↦ (x (k + 1)).val + 2 - (x k).val)) :
    ∃ a : Fin 5, x a = 0 ∧ x (a + 1) = 2 ∧
      (∑ k : Fin 5, if x k = 1 then 1 else 0) ≤ 2 ∧
      ((∑ k : Fin 5, if x k = 1 then 1 else 0) = 2 →
        (x (a + 2) = 0 ∧ x (a + 3) = 1 ∧ x (a + 4) = 1) ∨
        (x (a + 2) = 1 ∧ x (a + 3) = 1 ∧ x (a + 4) = 2)) := by
  let g : Fin 5 → Fin 5 := fun k ↦
    ⟨(x (k + 1)).val + 2 - (x k).val, by have := (x (k + 1)).isLt; have := (x k).isLt; omega⟩
  have hg_inj : Function.Injective g := fun _ _ h ↦ hval (congrArg Fin.val h)
  obtain ⟨a, ha⟩ := Finite.surjective_of_injective hg_inj 4
  have ha_val : (x (a + 1)).val + 2 - (x a).val = 4 := congrArg Fin.val ha
  have ha0 : x a = 0 := Fin.ext (by have := (x a).isLt; have := (x (a + 1)).isLt; omega)
  have ha2 : x (a + 1) = 2 := Fin.ext (by have := (x a).isLt; have := (x (a + 1)).isLt; omega)
  have hv5 : validSeq5 (x a) (x (a + 1)) (x (a + 2)) (x (a + 3)) (x (a + 4)) = true :=
    validSeq5_of_inj hval a
  rw [ha0, ha2] at hv5
  have hspec := validSeq5_zero_two_all (x (a + 2)) (x (a + 3)) (x (a + 4)) hv5
  have hsum : (∑ k : Fin 5, if x k = 1 then 1 else 0) =
      (if x (a + 2) = 1 then 1 else 0) + (if x (a + 3) = 1 then 1 else 0) +
        (if x (a + 4) = 1 then 1 else 0) := by
    have hrot : ∀ k : Fin 5, (Equiv.addLeft a) k = a + k := fun _ ↦ rfl
    rw [← Equiv.sum_comp (Equiv.addLeft a) (fun k : Fin 5 ↦ if x k = 1 then 1 else 0),
      sum_fin_five]
    simp only [hrot, add_zero, ha0, ha2]
    have hz0 : (if (0 : Fin 3) = 1 then 1 else 0) = 0 := rfl
    have hz2 : (if (2 : Fin 3) = 1 then 1 else 0) = 0 := rfl
    rw [hz0, hz2]
    omega
  exact ⟨a, ha0, ha2, hsum ▸ hspec.1, fun hs ↦ hspec.2 (hsum ▸ hs)⟩

private lemma corral_five_total_ones {x : Fin 3 → Fin 5 → Fin 3}
    (hx_inj : ∀ k : Fin 5, Function.Injective (fun i : Fin 3 ↦ x i k)) :
    (∑ i : Fin 3, ∑ k : Fin 5, if x i k = 1 then 1 else 0) = 5 := by
  rw [Finset.sum_comm]
  have hrow : ∀ k : Fin 5, (∑ i : Fin 3, if x i k = 1 then 1 else 0) = 1 := by
    intro k
    have hbij : Function.Bijective (fun i : Fin 3 ↦ x i k) :=
      Finite.injective_iff_bijective.mp (hx_inj k)
    have hcomp := Equiv.sum_comp (Equiv.ofBijective (fun i : Fin 3 ↦ x i k) hbij)
      (fun z : Fin 3 ↦ if z = 1 then 1 else 0)
    simp only [Equiv.ofBijective_apply] at hcomp
    rw [hcomp]
    decide
  simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

/-- There exists no balanced breakfree corral of height `3` and optimal order `5`. -/
theorem not_hasBalancedBreakfreeCorral_three : ¬ HasBalancedBreakfreeCorral 3 := by
  intro hH
  obtain ⟨ρ, τ, hbf, h0⟩ := (hasBalancedBreakfreeCorral_iff_zero_offset 3).mp hH
  let s : Fin 3 → Fin 5 → ZMod (barrycadeWidth 5) := fun i j ↦ corralPartialSum ρ τ i j
  let blk : Fin 3 → Fin 5 → Fin 5 := fun i j ↦
    ⟨(s i j).val / 3, by have hlt := zmod_bw5_val_lt (s i j); omega⟩
  have hblk_bij : ∀ i : Fin 3, Function.Bijective (blk i) := corral_five_blk_bijective h0
  have hblk_succ : ∀ i j, blk i (j + 1) = blk i j + 1 := corral_five_blk_succ h0
  choose j₀ hj₀ using fun i : Fin 3 ↦ (hblk_bij i).2 0
  have hblk_shift : ∀ i : Fin 3, ∀ k : Fin 5, blk i (j₀ i + k) = k := by
    intro i ⟨k, hk⟩
    induction k with
    | zero => simpa using hj₀ i
    | succ k ih =>
      have hk1 : (⟨k + 1, hk⟩ : Fin 5) = ⟨k, by omega⟩ + 1 :=
        Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt hk])
      rw [hk1, ← add_assoc, hblk_succ, ih (by omega)]
  let x : Fin 3 → Fin 5 → Fin 3 := fun i k ↦
    ⟨(s i (j₀ i + k)).val % 3, Nat.mod_lt _ (by omega)⟩
  have hx_val : ∀ i k, (s i (j₀ i + k)).val = 3 * k.val + (x i k).val := by
    intro i k
    have hdiv : (s i (j₀ i + k)).val / 3 = k.val := congrArg Fin.val (hblk_shift i k)
    have hm := Nat.div_add_mod (s i (j₀ i + k)).val 3
    rw [hdiv] at hm
    exact hm.symm
  have hx_inj : ∀ k : Fin 5, Function.Injective (fun i : Fin 3 ↦ x i k) := by
    intro k i₁ i₂ heq
    dsimp only at heq
    have hv : (s i₁ (j₀ i₁ + k)).val = (s i₂ (j₀ i₂ + k)).val := by rw [hx_val, hx_val, heq]
    exact (hbf (a₁ := (i₁, j₀ i₁ + k)) (a₂ := (i₂, j₀ i₂ + k)) (ZMod.val_injective _ hv) |>
      congrArg Prod.fst)
  have hx_valid : ∀ i : Fin 3,
      Function.Injective (fun k : Fin 5 ↦ (x i (k + 1)).val + 2 - (x i k).val) := by
    intro i k₁ k₂ heq
    dsimp only at heq
    have hdiff : ∀ k : Fin 5, (x i (k + 1)).val + 2 - (x i k).val = (ρ i (j₀ i + (k + 1))).val := by
      intro k
      have hs := congrArg ZMod.val (corral_five_step_eq ρ τ i (j₀ i + k))
      rw [add_assoc, zmod_bw5_val_add _ (by omega), hx_val, hx_val] at hs
      have hk_val : (k + 1 : Fin 5).val = (k.val + 1) % 5 := by simp [Fin.val_add]
      omega
    rw [hdiff k₁, hdiff k₂] at heq
    exact add_right_cancel (add_left_cancel ((ρ i).injective (Fin.ext heq)))
  have hx_pattern : ∀ i : Fin 3,
      ∃ a : Fin 5, x i a = 0 ∧ x i (a + 1) = 2 ∧
        (∑ k : Fin 5, if x i k = 1 then 1 else 0) ≤ 2 ∧
        ((∑ k : Fin 5, if x i k = 1 then 1 else 0) = 2 →
          (x i (a + 2) = 0 ∧ x i (a + 3) = 1 ∧ x i (a + 4) = 1) ∨
          (x i (a + 2) = 1 ∧ x i (a + 3) = 1 ∧ x i (a + 4) = 2)) :=
    fun i ↦ corral_five_x_pattern (hx_valid i)
  have htotal : (∑ i : Fin 3, ∑ k : Fin 5, if x i k = 1 then 1 else 0) = 5 :=
    corral_five_total_ones hx_inj
  have hex_two : ∃ i₀ : Fin 3, (∑ k : Fin 5, if x i₀ k = 1 then 1 else 0) = 2 := by
    by_contra hnone
    push Not at hnone
    have hle1 : ∀ i : Fin 3, (∑ k : Fin 5, if x i k = 1 then 1 else 0) ≤ 1 := fun i ↦ by
      have hle2 := (hx_pattern i).choose_spec.2.2.1
      have hne2 := hnone i
      omega
    have h0' := hle1 0
    have h1' := hle1 1
    have h2' := hle1 2
    rw [sum_fin_three] at htotal
    omega
  obtain ⟨i₀, hi₀⟩ := hex_two
  obtain ⟨a, ha0, ha2, _, hpat⟩ := hx_pattern i₀
  let i₁ : Fin 3 := i₀ + 1
  let i₂ : Fin 3 := i₀ + 2
  have hi01 : i₁ ≠ i₀ := by fin_cases i₀ <;> decide
  have hi02 : i₂ ≠ i₀ := by fin_cases i₀ <;> decide
  have hi12 : i₁ ≠ i₂ := by fin_cases i₀ <;> decide
  let y₁ : Fin 5 → Fin 3 := fun k ↦ x i₁ (a + k)
  let y₂ : Fin 5 → Fin 3 := fun k ↦ x i₂ (a + k)
  have hy_inj : ∀ i : Fin 3,
      Function.Injective (fun k : Fin 5 ↦
        ((fun t ↦ x i (a + t)) (k + 1)).val + 2 - ((fun t ↦ x i (a + t)) k).val) := by
    intro i k₁ k₂ heq
    dsimp only at heq
    simp only [← add_assoc] at heq
    exact add_left_cancel (hx_valid i heq)
  have hy1_valid : validSeq5 (y₁ 0) (y₁ 1) (y₁ 2) (y₁ 3) (y₁ 4) = true := by
    simpa only [y₁, add_zero, zero_add] using
      validSeq5_of_inj (y := fun t ↦ x i₁ (a + t)) (hy_inj i₁) 0
  have hy2_valid : validSeq5 (y₂ 0) (y₂ 1) (y₂ 2) (y₂ 3) (y₂ 4) = true := by
    simpa only [y₂, add_zero, zero_add] using
      validSeq5_of_inj (y := fun t ↦ x i₂ (a + t)) (hy_inj i₂) 0
  have hother : ∀ k : Fin 5, ∃ b : Bool,
      y₁ k = otherFin3 (x i₀ (a + k)) b ∧ y₂ k = otherFin3 (x i₀ (a + k)) (!b) := fun k ↦
    eq_otherFin3_pair
      (fun h ↦ hi01 (hx_inj (a + k) h))
      (fun h ↦ hi02 (hx_inj (a + k) h))
      (fun h ↦ hi12 (hx_inj (a + k) h))
  obtain ⟨b0, hb10, hb20⟩ := hother 0
  obtain ⟨b1, hb11, hb21⟩ := hother 1
  obtain ⟨b2, hb12, hb22⟩ := hother 2
  obtain ⟨b3, hb13, hb23⟩ := hother 3
  obtain ⟨b4, hb14, hb24⟩ := hother 4
  rw [add_zero, ha0] at hb10 hb20
  rw [ha2] at hb11 hb21
  rcases hpat hi₀ with ⟨ha2', ha3', ha4'⟩ | ⟨ha2', ha3', ha4'⟩
  · rw [ha2'] at hb12 hb22; rw [ha3'] at hb13 hb23; rw [ha4'] at hb14 hb24
    rw [hb10, hb11, hb12, hb13, hb14] at hy1_valid
    rw [hb20, hb21, hb22, hb23, hb24] at hy2_valid
    exact no_complement_validSeq5_all true b0 b1 b2 b3 b4 ⟨hy1_valid, hy2_valid⟩
  · rw [ha2'] at hb12 hb22; rw [ha3'] at hb13 hb23; rw [ha4'] at hb14 hb24
    rw [hb10, hb11, hb12, hb13, hb14] at hy1_valid
    rw [hb20, hb21, hb22, hb23, hb24] at hy2_valid
    exact no_complement_validSeq5_all false b0 b1 b2 b3 b4 ⟨hy1_valid, hy2_valid⟩

end SmallWitnesses

end PaperLib.Combinatorics
