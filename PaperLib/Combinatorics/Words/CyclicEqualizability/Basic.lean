module

public import PaperLib.Combinatorics.Words.Christoffel
public import Mathlib.Data.List.Rotate

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Cyclic Equalizability Foundations and Insertion Invariance

This module develops cyclic equality of families of finite words, cyclic-orbit cardinality bounds,
simultaneous `Δ`-insertions, and insertion invariance of `Δ`-cyclic equalizability.

## Main declarations

- `List.isRotated_iff_exists_int_getElem`, `List.IsRotated.flatMap`:
  integer-shift indexing characterization of `List.IsRotated` and preservation under `List.flatMap`.
- `List.IsCyclicallyEqual`, `List.isCyclicallyEqual_def`, `List.isCyclicallyEqual_iff`,
  `List.IsCyclicallyEqual.refl`, `List.IsCyclicallyEqual.rotate_const`,
  `List.IsCyclicallyEqual.flatMap`, `List.IsCyclicallyEqual.insertConst`,
  `List.instDecidableIsCyclicallyEqual`:
  pairwise cyclic equality for finite-word families, closure under constant rotations and symbol
  expansions, and decidability over finite index types.
- `List.card_le_length_of_injective_isRotated`,
  `List.card_le_length_of_injective_isRotated_of_two_le`:
  upper bounds on the cardinality of an injective family of cyclically equal words.
- `List.insertAtGaps`, `List.insertAtGaps_def`, `List.insertAtGaps_zero`,
  `List.insertAtGaps_nil`, `List.length_insertAtGaps`, `List.count_insertAtGaps`,
  `List.countTrue_insertAtGaps`:
  gap-wise simultaneous insertion into a fixed-length word and its length and letter counts.
- `List.IsSimInsert`, `List.SingleColInsert`, `List.isSimInsert_iff_reflTransGen_singleColInsert`,
  `List.IsSimInsert.trans`, `List.IsSimInsert.append`:
  simultaneous `Δ`-insertions, decomposition into single-column insertions, transitivity, and
  concatenation closure.
- `List.IsCyclicallyEqualizable`, `List.isCyclicallyEqualizable_rotate_iff`,
  `List.isCyclicallyEqualizable_iff_head_nil`, `List.isCyclicallyEqualizable_iff_of_isSimInsert`:
  `Δ`-cyclic equalizability, rotation invariance, initial-gap normalization, and full invariance
  under simultaneous `Δ`-insertions.

## References

* Kazumasa Shinagawa, Koji Nuida, *Cyclic Equalizability of Words and Its Application to
  Card-Based Cryptography*, arXiv:2507.04916 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace List

/-! ### Cyclic equality, flatMap stability, and cyclic-orbit bounds -/

section CyclicEquality

/-- Two finite words with positive length are cyclically equal iff they have equal length and
differ by an integer modular index shift. -/
theorem isRotated_iff_exists_int_getElem {α : Type*} {w₁ w₂ : List α} (hw₁ : 0 < w₁.length) :
    w₁ ~r w₂ ↔
      w₁.length = w₂.length ∧
        ∃ δ : ℤ, ∀ (j : ℕ) (hj : j < w₂.length),
          w₂[j] = w₁[(((j : ℤ) + δ).emod (w₁.length : ℤ)).toNat]'(by
            have h0 : (0 : ℤ) < w₁.length := Int.natCast_pos.mpr hw₁
            have hlt : ((((j : ℤ) + δ).emod (w₁.length : ℤ)).toNat : ℤ) < w₁.length := by
              change (((((j : ℤ) + δ) % (w₁.length : ℤ)).toNat : ℤ)) < w₁.length
              rw [Int.toNat_of_nonneg (Int.emod_nonneg _ h0.ne')]
              exact Int.emod_lt_of_pos _ h0
            omega) := by
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨(length_rotate w₁ n).symm, (n : ℤ), fun j hj ↦ ?_⟩
    rw [getElem_rotate]
    have h0 : (0 : ℤ) < w₁.length := Int.natCast_pos.mpr hw₁
    have hmod : (j + n) % w₁.length = (((j : ℤ) + (n : ℤ)).emod (w₁.length : ℤ)).toNat := by
      have hcast : ((j : ℤ) + (n : ℤ)).emod (w₁.length : ℤ) = (((j + n) % w₁.length : ℕ) : ℤ) := by
        change ((j : ℤ) + (n : ℤ)) % (w₁.length : ℤ) = (((j + n) % w₁.length : ℕ) : ℤ)
        rw [← Nat.cast_add, ← Int.natCast_emod]
      rw [hcast, Int.toNat_natCast]
    simp_rw [hmod]
  · rintro ⟨hlen, δ, hget⟩
    have h0 : (0 : ℤ) < w₁.length := Int.natCast_pos.mpr hw₁
    set n : ℕ := (δ.emod (w₁.length : ℤ)).toNat
    refine ⟨n, ext_getElem (by rw [length_rotate, hlen]) fun j hj₁ hj₂ ↦ ?_⟩
    rw [getElem_rotate, hget j hj₂]
    have hnn : 0 ≤ δ.emod (w₁.length : ℤ) := Int.emod_nonneg δ h0.ne'
    have hnn2 : 0 ≤ ((j : ℤ) + δ).emod (w₁.length : ℤ) := Int.emod_nonneg _ h0.ne'
    have hmod : (((j + n) % w₁.length : ℕ) : ℤ) = ((j : ℤ) + δ).emod (w₁.length : ℤ) := by
      have hn : (n : ℤ) = δ % (w₁.length : ℤ) := Int.toNat_of_nonneg hnn
      change (((j + n) % w₁.length : ℕ) : ℤ) = ((j : ℤ) + δ) % (w₁.length : ℤ)
      rw [Int.natCast_emod, Nat.cast_add, hn, Int.add_emod_emod]
    have hnat : (j + n) % w₁.length = (((j : ℤ) + δ).emod (w₁.length : ℤ)).toNat := by
      have h1 : (((j + n) % w₁.length : ℕ) : ℤ) =
          ((((j : ℤ) + δ).emod (w₁.length : ℤ)).toNat : ℤ) := by
        rw [hmod, Int.toNat_of_nonneg hnn2]
      exact Int.natCast_inj.mp h1
    simp_rw [hnat]

/-- Cyclic equality is preserved by `List.flatMap`. -/
theorem IsRotated.flatMap {α β : Type*} {w₁ w₂ : List α} (h : w₁ ~r w₂) (f : α → List β) :
    w₁.flatMap f ~r w₂.flatMap f := by
  obtain ⟨n, rfl⟩ := h
  rw [rotate_eq_drop_append_take_mod, flatMap_append]
  conv_lhs => rw [← take_append_drop (n % w₁.length) w₁, flatMap_append]
  exact isRotated_append

/-- A family of words `w : ι → List α` is cyclically equal if every pair `w i` and `w j` are
cyclic rotations of each other. -/
def IsCyclicallyEqual {ι α : Type*} (w : ι → List α) : Prop :=
  ∀ i j : ι, w i ~r w j

/-- Defining equation for `IsCyclicallyEqual`. -/
lemma isCyclicallyEqual_def {ι α : Type*} (w : ι → List α) :
    IsCyclicallyEqual w = (∀ i j : ι, w i ~r w j) := rfl

/-- Characterization of `IsCyclicallyEqual`. -/
@[simp, grind =]
lemma isCyclicallyEqual_iff {ι α : Type*} {w : ι → List α} :
    IsCyclicallyEqual w ↔ ∀ i j : ι, w i ~r w j := Iff.rfl

/-- Any constant word family is cyclically equal. -/
lemma IsCyclicallyEqual.refl {ι α : Type*} (u : List α) :
    IsCyclicallyEqual (fun _ : ι ↦ u) :=
  fun _ _ ↦ IsRotated.refl u

/-- Rotating every word in a cyclically equal family by the same shift preserves cyclic
equality. -/
lemma IsCyclicallyEqual.rotate_const {ι α : Type*} {w : ι → List α} (h : IsCyclicallyEqual w)
    (k : ℕ) : IsCyclicallyEqual (fun i ↦ (w i).rotate k) :=
  fun i j ↦ (IsRotated.forall (w i) k).trans ((h i j).trans ⟨k, rfl⟩)

/-- Applying `List.flatMap f` entrywise preserves cyclic equality. -/
theorem IsCyclicallyEqual.flatMap {ι α β : Type*} {w : ι → List α} (h : IsCyclicallyEqual w)
    (f : α → List β) : IsCyclicallyEqual (fun i ↦ (w i).flatMap f) :=
  fun i j ↦ (h i j).flatMap f

/-- Inserting the same number `μ` of copies of `c` after every letter of every word in a
cyclically equal family preserves cyclic equality. -/
theorem IsCyclicallyEqual.insertConst {ι α : Type*} {w : ι → List α} (h : IsCyclicallyEqual w)
    (μ : ℕ) (c : α) : IsCyclicallyEqual (fun i ↦ (w i).flatMap fun a ↦ a :: replicate μ c) :=
  h.flatMap _

/-- Decidability of pairwise cyclic equality for finite families of words over an alphabet with
decidable equality. -/
instance instDecidableIsCyclicallyEqual {ι α : Type*} [Fintype ι] [DecidableEq α]
    (w : ι → List α) : Decidable (IsCyclicallyEqual w) :=
  Fintype.decidableForallFintype

/-- An injective family of nonempty cyclically equal words indexed by a finite type `ι` has word
length at least `Fintype.card ι`. -/
theorem card_le_length_of_injective_isRotated {ι α : Type*} [Fintype ι] {f : ι → List α}
    (hinj : Function.Injective f) (hne : ∀ i, f i ≠ []) (hrot : ∀ i j, f i ~r f j) (i₀ : ι) :
    Fintype.card ι ≤ (f i₀).length := by
  classical
  calc Fintype.card ι = (Finset.univ : Finset ι).card := rfl
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective Finset.univ hinj).symm
    _ ≤ (f i₀).cyclicPermutations.toFinset.card := Finset.card_le_card fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        exact mem_toFinset.mpr (mem_cyclicPermutations_iff.mpr (hrot i i₀))
    _ ≤ (f i₀).cyclicPermutations.length := toFinset_card_le _
    _ = (f i₀).length := length_cyclicPermutations_of_ne_nil (f i₀) (hne i₀)

/-- An injective family of cyclically equal words indexed by a finite type `ι` with
`2 ≤ Fintype.card ι` automatically consists of nonempty words and has length at least
`Fintype.card ι`. -/
theorem card_le_length_of_injective_isRotated_of_two_le {ι α : Type*} [Fintype ι]
    {f : ι → List α} (hcard : 2 ≤ Fintype.card ι) (hinj : Function.Injective f)
    (hrot : ∀ i j, f i ~r f j) (i₀ : ι) :
    Fintype.card ι ≤ (f i₀).length := by
  have hne : ∀ i, f i ≠ [] := by
    intro i hi
    have hnt : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨j, k, hjk⟩ := exists_pair_ne ι
    have hj : f j = [] := isRotated_nil_iff.mp (hi ▸ hrot j i)
    have hk : f k = [] := isRotated_nil_iff.mp (hi ▸ hrot k i)
    exact hjk (hinj (hj.trans hk.symm))
  exact card_le_length_of_injective_isRotated hinj hne hrot i₀

end CyclicEquality

/-! ### Simultaneous letter insertions and cyclic equalizability -/

section SimInsert

/-- Insert gap words `u 0, u 1, ..., u n` before, between, and after the letters of `w : Fin n → α`,
forming `u 0 ++ w 0 :: u 1 ++ ... ++ w (n - 1) :: u n`. -/
def insertAtGaps {α : Type*} {n : ℕ} (u : Fin (n + 1) → List α) (w : Fin n → α) : List α :=
  u 0 ++ (ofFn fun i : Fin n ↦ w i :: u i.succ).flatten

/-- Defining equation for `insertAtGaps`. -/
lemma insertAtGaps_def {α : Type*} {n : ℕ} (u : Fin (n + 1) → List α) (w : Fin n → α) :
    insertAtGaps u w = u 0 ++ (ofFn fun i : Fin n ↦ w i :: u i.succ).flatten := rfl

/-- At length `0`, `insertAtGaps u w` reduces to the single gap word `u 0`. -/
@[simp, grind =]
lemma insertAtGaps_zero {α : Type*} (u : Fin 1 → List α) (w : Fin 0 → α) :
    insertAtGaps u w = u 0 := by
  simp [insertAtGaps]

/-- Gap-wise insertion over `Fin.cons a w` unfolds to the initial gap, `a`, and the tail. -/
lemma insertAtGaps_cons {α : Type*} {n : ℕ} (u : Fin (n + 2) → List α) (a : α)
    (w : Fin n → α) :
    insertAtGaps u (Fin.cons a w) = u 0 ++ a :: insertAtGaps (u ∘ Fin.succ) w := by
  rw [insertAtGaps, ofFn_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, flatten_cons, cons_append]
  rfl

private lemma insertAtGaps_snoc {α : Type*} {n : ℕ} (u : Fin (n + 2) → List α) (w : Fin n → α)
    (a : α) :
    insertAtGaps u (Fin.snoc w a) =
      insertAtGaps (u ∘ Fin.castSucc) w ++ a :: u (Fin.last (n + 1)) := by
  rw [insertAtGaps, ofFn_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last, concat_eq_append, flatten_append, flatten_singleton]
  rw [← append_assoc]
  rfl

/-- Inserting empty words at every gap recovers `List.ofFn w`. -/
@[simp, grind =]
lemma insertAtGaps_nil {α : Type*} {n : ℕ} (w : Fin n → α) :
    insertAtGaps (fun _ : Fin (n + 1) ↦ []) w = ofFn w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Fin.cons_self_tail w, insertAtGaps_cons, nil_append, ofFn_cons]
    congr 1
    simpa [Function.comp_def, Fin.tail] using ih (Fin.tail w)

/-- Length of `insertAtGaps u w`: original length `n` plus the sum of all gap lengths. -/
@[simp, grind =]
lemma length_insertAtGaps {α : Type*} {n : ℕ} (u : Fin (n + 1) → List α) (w : Fin n → α) :
    (insertAtGaps u w).length = n + ∑ j : Fin (n + 1), (u j).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Fin.cons_self_tail w, insertAtGaps_cons, length_append, length_cons, ih,
      Fin.sum_univ_succ (f := fun j : Fin (n + 2) ↦ (u j).length)]
    simp only [Function.comp_apply]
    omega

/-- Multiplicity of `a` in `insertAtGaps u w`. -/
@[simp, grind =]
lemma count_insertAtGaps {α : Type*} [DecidableEq α] (a : α) {n : ℕ}
    (u : Fin (n + 1) → List α) (w : Fin n → α) :
    (insertAtGaps u w).count a = (ofFn w).count a + ∑ j : Fin (n + 1), (u j).count a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Fin.cons_self_tail w, insertAtGaps_cons, count_append, count_cons, ih,
      ofFn_succ, count_cons, Fin.sum_univ_succ (f := fun j : Fin (n + 2) ↦ (u j).count a)]
    simp only [Function.comp_apply, Fin.cons_self_tail]
    have htail : (ofFn fun i : Fin n ↦ w i.succ) = ofFn (Fin.tail w) := rfl
    rw [htail]
    omega

/-- Number of `true` symbols in `insertAtGaps u w`. -/
@[simp, grind =]
lemma countTrue_insertAtGaps {n : ℕ} (u : Fin (n + 1) → List Bool) (w : Fin n → Bool) :
    countTrue (insertAtGaps u w) = countTrue (ofFn w) + ∑ j : Fin (n + 1), countTrue (u j) :=
  count_insertAtGaps true u w

/-- A word family `w'` is obtained from `w` by a simultaneous `Δ`-insertion if there is a common
length `n`, representations `w i = ofFn (v i)`, and common gap words `u j` over `Δ` such that
`w' i = insertAtGaps u (v i)` for all `i`. -/
def IsSimInsert {ι α : Type*} (Δ : Set α) (w w' : ι → List α) : Prop :=
  ∃ (n : ℕ) (v : ι → Fin n → α) (u : Fin (n + 1) → List α),
    (∀ j, ∀ c ∈ u j, c ∈ Δ) ∧ (∀ i, w i = ofFn (v i)) ∧ (∀ i, w' i = insertAtGaps u (v i))

/-- Defining equation for `IsSimInsert`. -/
lemma isSimInsert_def {ι α : Type*} (Δ : Set α) (w w' : ι → List α) :
    IsSimInsert Δ w w' =
      ∃ (n : ℕ) (v : ι → Fin n → α) (u : Fin (n + 1) → List α),
        (∀ j, ∀ c ∈ u j, c ∈ Δ) ∧ (∀ i, w i = ofFn (v i)) ∧ (∀ i, w' i = insertAtGaps u (v i)) :=
  rfl

/-- Characterization of `IsSimInsert`. -/
@[simp, grind =]
lemma isSimInsert_iff {ι α : Type*} {Δ : Set α} {w w' : ι → List α} :
    IsSimInsert Δ w w' ↔
      ∃ (n : ℕ) (v : ι → Fin n → α) (u : Fin (n + 1) → List α),
        (∀ j, ∀ c ∈ u j, c ∈ Δ) ∧ (∀ i, w i = ofFn (v i)) ∧ (∀ i, w' i = insertAtGaps u (v i)) :=
  Iff.rfl

/-- Simultaneous `Δ`-insertion requires all input words to have the same length. -/
lemma IsSimInsert.length_eq_left {ι α : Type*} {Δ : Set α} {w w' : ι → List α}
    (h : IsSimInsert Δ w w') (i j : ι) : (w i).length = (w j).length := by
  rcases h with ⟨n, v, _, _, hw, _⟩
  rw [hw i, hw j, length_ofFn, length_ofFn]

/-- Simultaneous `Δ`-insertion produces output words of equal length. -/
lemma IsSimInsert.length_eq_right {ι α : Type*} {Δ : Set α} {w w' : ι → List α}
    (h : IsSimInsert Δ w w') (i j : ι) : (w' i).length = (w' j).length := by
  rcases h with ⟨n, v, u, _, _, hw'⟩
  rw [hw' i, hw' j, length_insertAtGaps, length_insertAtGaps]

/-- Every word family of common length `n` admits a trivial `Δ`-insertion to itself. -/
lemma IsSimInsert.refl {ι α : Type*} (Δ : Set α) {w : ι → List α} {n : ℕ}
    (hlen : ∀ i, (w i).length = n) : IsSimInsert Δ w w := by
  refine ⟨n, fun i k ↦ (w i)[k.val]'(by rw [hlen i]; exact k.isLt), fun _ ↦ [],
    fun _ _ h ↦ by simp at h, fun i ↦ ?_, fun i ↦ ?_⟩
  · exact ext_getElem (by rw [hlen i, length_ofFn]) fun k hk _ ↦ by simp
  · rw [insertAtGaps_nil]
    exact ext_getElem (by rw [hlen i, length_ofFn]) fun k hk _ ↦ by simp

/-- Every word family with pairwise equal lengths admits a trivial `Δ`-insertion to itself. -/
lemma IsSimInsert.refl_of_length_eq {ι α : Type*} (Δ : Set α) {w : ι → List α}
    (hlen : ∀ i j, (w i).length = (w j).length) : IsSimInsert Δ w w := by
  by_cases hι : Nonempty ι
  · rcases hι with ⟨i₀⟩
    exact IsSimInsert.refl Δ fun i ↦ hlen i i₀
  · exact ⟨0, fun i ↦ absurd ⟨i⟩ hι, fun _ ↦ [], fun _ _ h ↦ by simp at h,
      fun i ↦ absurd ⟨i⟩ hι, fun i ↦ absurd ⟨i⟩ hι⟩

/-- Monotonicity of `IsSimInsert` in the insertion alphabet `Δ`. -/
lemma IsSimInsert.mono {ι α : Type*} {Δ₁ Δ₂ : Set α} (hΔ : Δ₁ ⊆ Δ₂) {w w' : ι → List α}
    (h : IsSimInsert Δ₁ w w') : IsSimInsert Δ₂ w w' := by
  rcases h with ⟨n, v, u, hu, hw, hw'⟩
  exact ⟨n, v, u, fun j c hc ↦ hΔ (hu j c hc), hw, hw'⟩

/-- Precomposition along an index map preserves `IsSimInsert`. -/
lemma IsSimInsert.comp {ι ι' α : Type*} {Δ : Set α} {w w' : ι → List α}
    (h : IsSimInsert Δ w w') (σ : ι' → ι) : IsSimInsert Δ (w ∘ σ) (w' ∘ σ) := by
  rcases h with ⟨n, v, u, hu, hw, hw'⟩
  exact ⟨n, fun i ↦ v (σ i), u, hu, fun i ↦ hw (σ i), fun i ↦ hw' (σ i)⟩

private lemma ofFn_congr_cast {α : Type*} {a b : ℕ} (h : a = b) (f : Fin a → α) (g : Fin b → α)
    (hfg : ∀ i : Fin a, f i = g (i.cast h)) : ofFn f = ofFn g := by
  subst h
  exact congrArg ofFn (funext hfg)

/-- Reindexing `insertAtGaps` along a length equality `a = b`. -/
lemma insertAtGaps_cast_left {α : Type*} {a b : ℕ} (h : a = b)
    (u : Fin (a + 1) → List α) (v : Fin a → α) :
    insertAtGaps u v =
      insertAtGaps (u ∘ Fin.cast (congrArg (· + 1) h.symm)) (v ∘ Fin.cast h.symm) := by
  subst h
  rfl

/-- Concatenation of two gap-word families, merging the boundary gap words at `n₁`. -/
def gapAppend {α : Type*} {n₁ n₂ : ℕ}
    (u₁ : Fin (n₁ + 1) → List α) (u₂ : Fin (n₂ + 1) → List α) :
    Fin (n₁ + n₂ + 1) → List α :=
  fun j ↦
    if h1 : j.val < n₁ then u₁ ⟨j.val, by omega⟩
    else if h2 : j.val = n₁ then u₁ ⟨n₁, by omega⟩ ++ u₂ 0
    else u₂ ⟨j.val - n₁, by omega⟩

/-- Defining equation for `gapAppend`. -/
lemma gapAppend_def {α : Type*} {n₁ n₂ : ℕ}
    (u₁ : Fin (n₁ + 1) → List α) (u₂ : Fin (n₂ + 1) → List α) :
    gapAppend u₁ u₂ = fun j ↦
      if h1 : j.val < n₁ then u₁ ⟨j.val, by omega⟩
      else if j.val = n₁ then u₁ ⟨n₁, by omega⟩ ++ u₂ 0
      else u₂ ⟨j.val - n₁, by omega⟩ := rfl

private lemma mem_gapAppend {α : Type*} {n₁ n₂ : ℕ}
    (u₁ : Fin (n₁ + 1) → List α) (u₂ : Fin (n₂ + 1) → List α)
    {j : Fin (n₁ + n₂ + 1)} {c : α} (hc : c ∈ gapAppend u₁ u₂ j) :
    (∃ k, c ∈ u₁ k) ∨ (∃ k, c ∈ u₂ k) := by
  unfold gapAppend at hc
  split_ifs at hc with h1 h2
  · exact Or.inl ⟨⟨j.val, by omega⟩, hc⟩
  · rcases mem_append.mp hc with hL | hR
    · exact Or.inl ⟨⟨n₁, by omega⟩, hL⟩
    · exact Or.inr ⟨0, hR⟩
  · exact Or.inr ⟨⟨j.val - n₁, by omega⟩, hc⟩

private lemma gapAppend_zero {α : Type*} {m n₂ : ℕ}
    (u₁ : Fin ((m + 1) + 1) → List α) (u₂ : Fin (n₂ + 1) → List α) :
    gapAppend u₁ u₂ 0 = u₁ 0 := by
  simp [gapAppend]

private lemma gapAppend_succ {α : Type*} {m n₂ : ℕ}
    (u₁ : Fin ((m + 1) + 1) → List α) (u₂ : Fin (n₂ + 1) → List α)
    (j : Fin (m + n₂ + 1)) :
    gapAppend u₁ u₂ ((Fin.cast (Nat.succ_add m n₂).symm j).succ) =
      gapAppend (u₁ ∘ Fin.succ) u₂ j := by
  unfold gapAppend
  simp only [Fin.val_cast, Fin.val_succ, Function.comp_apply]
  split_ifs with h1 h2 h3 <;> try omega
  · rfl
  · congr 1
  · congr 1; ext; dsimp; omega

/-- Gap-wise insertion over `gapAppend` and `Fin.append` splits as concatenation. -/
lemma insertAtGaps_gapAppend {α : Type*} :
    ∀ {n₁ n₂ : ℕ} (u₁ : Fin (n₁ + 1) → List α) (v₁ : Fin n₁ → α)
      (u₂ : Fin (n₂ + 1) → List α) (v₂ : Fin n₂ → α),
      insertAtGaps (gapAppend u₁ u₂) (Fin.append v₁ v₂) =
        insertAtGaps u₁ v₁ ++ insertAtGaps u₂ v₂
  | 0, n₂, u₁, v₁, u₂, v₂ => by
    simp only [insertAtGaps, gapAppend, Fin.val_zero, Nat.not_lt_zero, ↓reduceDIte]
    have hof : (ofFn fun i : Fin (0 + n₂) ↦
        Fin.append v₁ v₂ i ::
          (if h2 : i.succ.val = 0 then u₁ ⟨0, by omega⟩ ++ u₂ 0
           else u₂ ⟨i.succ.val - 0, by omega⟩)) =
        ofFn fun i : Fin n₂ ↦ v₂ i :: u₂ i.succ := by
      refine ofFn_congr_cast (Nat.zero_add n₂) _ _ fun i ↦ ?_
      have hsucc : i.succ.val ≠ 0 := Nat.succ_ne_zero i.val
      split_ifs with h2
      · exact absurd h2 hsucc
      · have hcast : Fin.append v₁ v₂ i = v₂ (i.cast (Nat.zero_add n₂)) := by
          have hi : i = Fin.natAdd 0 (i.cast (Nat.zero_add n₂)) := by ext; simp
          conv_lhs => rw [hi, Fin.append_right]
        rw [hcast]
        congr 1
    rw [hof]
    simp [append_assoc]
  | m + 1, n₂, u₁, v₁, u₂, v₂ => by
    have hcast_v : Fin.append v₁ v₂ =
        Fin.cons (v₁ 0) (Fin.append (Fin.tail v₁) v₂) ∘ Fin.cast (Nat.succ_add m n₂) := by
      ext i
      rw [Function.comp_apply]
      cases i using Fin.addCases with
      | left l =>
        cases l using Fin.cases with
        | zero =>
          have hz : Fin.cast (Nat.succ_add m n₂) (Fin.castAdd n₂ 0) = 0 := by ext; simp
          rw [Fin.append_left, hz, Fin.cons_zero]
        | succ l' =>
          have hs : Fin.cast (Nat.succ_add m n₂) (Fin.castAdd n₂ l'.succ) =
              (Fin.castAdd n₂ l').succ := by ext; simp
          rw [Fin.append_left, hs, Fin.cons_succ, Fin.append_left]
          rfl
      | right r =>
        have hr : Fin.cast (Nat.succ_add m n₂) (Fin.natAdd (m + 1) r) =
            (Fin.natAdd m r).succ := by ext; simp; omega
        rw [Fin.append_right, hr, Fin.cons_succ, Fin.append_right]
    let u' : Fin ((m + n₂ + 1) + 1) → List α :=
      gapAppend u₁ u₂ ∘ Fin.cast (congrArg (· + 1) (Nat.succ_add m n₂).symm)
    have hLHS : insertAtGaps (gapAppend u₁ u₂) (Fin.append v₁ v₂) =
        insertAtGaps u' (Fin.cons (v₁ 0) (Fin.append (Fin.tail v₁) v₂)) := by
      have hv : Fin.append v₁ v₂ ∘ Fin.cast (Nat.succ_add m n₂).symm =
          Fin.cons (v₁ 0) (Fin.append (Fin.tail v₁) v₂) := by
        rw [hcast_v]
        ext i; simp [Function.comp_apply]
      rw [insertAtGaps_cast_left (Nat.succ_add m n₂) (gapAppend u₁ u₂) (Fin.append v₁ v₂), hv]
    have hu'0 : u' 0 = u₁ 0 := by
      change gapAppend u₁ u₂ 0 = u₁ 0
      exact gapAppend_zero u₁ u₂
    have hu'succ : u' ∘ Fin.succ = gapAppend (u₁ ∘ Fin.succ) u₂ := by
      refine funext fun j ↦ ?_
      change (gapAppend u₁ u₂ ((Fin.cast (Nat.succ_add m n₂).symm j).succ) : List α) =
        gapAppend (u₁ ∘ Fin.succ) u₂ j
      exact gapAppend_succ u₁ u₂ j
    rw [hLHS, insertAtGaps_cons, hu'0, hu'succ, insertAtGaps_gapAppend,
      ← Fin.cons_self_tail v₁, insertAtGaps_cons, Fin.cons_self_tail, append_assoc, cons_append]

private lemma ofFn_fin_append_eq {α : Type*} {n₁ n₂ : ℕ} (v₁ : Fin n₁ → α) (v₂ : Fin n₂ → α) :
    ofFn (Fin.append v₁ v₂) = ofFn v₁ ++ ofFn v₂ := by
  have h := insertAtGaps_gapAppend (fun _ : Fin (n₁ + 1) ↦ ([] : List α)) v₁
    (fun _ : Fin (n₂ + 1) ↦ ([] : List α)) v₂
  have hgap : gapAppend (fun _ : Fin (n₁ + 1) ↦ ([] : List α))
      (fun _ : Fin (n₂ + 1) ↦ ([] : List α)) = fun _ ↦ [] := by
    ext j
    unfold gapAppend
    split_ifs <;> simp
  rw [hgap, insertAtGaps_nil, insertAtGaps_nil, insertAtGaps_nil] at h
  exact h

/-- Simultaneous `Δ`-insertion is closed under entrywise word concatenation. -/
theorem IsSimInsert.append {ι α : Type*} {Δ : Set α} {w₁ w'₁ w₂ w'₂ : ι → List α}
    (h₁ : IsSimInsert Δ w₁ w'₁) (h₂ : IsSimInsert Δ w₂ w'₂) :
    IsSimInsert Δ (fun i ↦ w₁ i ++ w₂ i) (fun i ↦ w'₁ i ++ w'₂ i) := by
  rcases h₁ with ⟨n₁, v₁, u₁, hu₁, hw₁, hw'₁⟩
  rcases h₂ with ⟨n₂, v₂, u₂, hu₂, hw₂, hw'₂⟩
  refine ⟨n₁ + n₂, fun i ↦ Fin.append (v₁ i) (v₂ i), gapAppend u₁ u₂, ?_, ?_, ?_⟩
  · intro j c hc
    rcases mem_gapAppend u₁ u₂ hc with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact hu₁ k c hk
    · exact hu₂ k c hk
  · intro i
    change w₁ i ++ w₂ i = ofFn (Fin.append (v₁ i) (v₂ i))
    rw [hw₁ i, hw₂ i, ofFn_fin_append_eq]
  · intro i
    change w'₁ i ++ w'₂ i = insertAtGaps (gapAppend u₁ u₂) (Fin.append (v₁ i) (v₂ i))
    rw [hw'₁ i, hw'₂ i, insertAtGaps_gapAppend]

private def gapSplitLeft {α : Type*} (n₁ : ℕ) {n₂ : ℕ} (u : Fin (n₁ + n₂ + 1) → List α) :
    Fin (n₁ + 1) → List α :=
  fun j ↦ if h : j.val < n₁ then u ⟨j.val, by omega⟩ else []

private def gapSplitRight {α : Type*} (n₁ : ℕ) {n₂ : ℕ} (u : Fin (n₁ + n₂ + 1) → List α) :
    Fin (n₂ + 1) → List α :=
  fun j ↦ u ⟨n₁ + j.val, by omega⟩

private lemma gapAppend_gapSplit {α : Type*} {n₁ n₂ : ℕ} (u : Fin (n₁ + n₂ + 1) → List α) :
    gapAppend (gapSplitLeft n₁ u) (gapSplitRight n₁ u) = u := by
  refine funext fun j ↦ ?_
  unfold gapAppend gapSplitLeft gapSplitRight
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd h3 (by simp)
  · simp only [nil_append]
    congr 1; ext; simp [h2]
  · congr 1; ext; dsimp; omega

private lemma insertAtGaps_split {α : Type*} {n₁ n₂ : ℕ} (u : Fin (n₁ + n₂ + 1) → List α)
    (v₁ : Fin n₁ → α) (v₂ : Fin n₂ → α) :
    insertAtGaps u (Fin.append v₁ v₂) =
      insertAtGaps (gapSplitLeft n₁ u) v₁ ++ insertAtGaps (gapSplitRight n₁ u) v₂ := by
  conv_lhs => rw [← gapAppend_gapSplit u]
  exact insertAtGaps_gapAppend (gapSplitLeft n₁ u) v₁ (gapSplitRight n₁ u) v₂

/-- Single-column `Δ`-insertion: inserting a single letter `c ∈ Δ` at gap index `r : Fin (n + 1)`
across every word in `w`. -/
def SingleColInsert {ι α : Type*} (Δ : Set α) (w w' : ι → List α) : Prop :=
  ∃ (n : ℕ) (v : ι → Fin n → α) (r : Fin (n + 1)) (c : α),
    c ∈ Δ ∧ (∀ i, w i = ofFn (v i)) ∧
      (∀ i, w' i = insertAtGaps (fun j ↦ if j = r then [c] else []) (v i))

/-- Defining equation for `SingleColInsert`. -/
lemma singleColInsert_def {ι α : Type*} (Δ : Set α) (w w' : ι → List α) :
    SingleColInsert Δ w w' =
      ∃ (n : ℕ) (v : ι → Fin n → α) (r : Fin (n + 1)) (c : α),
        c ∈ Δ ∧ (∀ i, w i = ofFn (v i)) ∧
          (∀ i, w' i = insertAtGaps (fun j ↦ if j = r then [c] else []) (v i)) := rfl

/-- Characterization of `SingleColInsert`. -/
@[simp, grind =]
lemma singleColInsert_iff {ι α : Type*} {Δ : Set α} {w w' : ι → List α} :
    SingleColInsert Δ w w' ↔
      ∃ (n : ℕ) (v : ι → Fin n → α) (r : Fin (n + 1)) (c : α),
        c ∈ Δ ∧ (∀ i, w i = ofFn (v i)) ∧
          (∀ i, w' i = insertAtGaps (fun j ↦ if j = r then [c] else []) (v i)) := Iff.rfl

/-- Every single-column `Δ`-insertion is a simultaneous `Δ`-insertion. -/
lemma SingleColInsert.isSimInsert {ι α : Type*} {Δ : Set α} {w w' : ι → List α}
    (h : SingleColInsert Δ w w') : IsSimInsert Δ w w' := by
  rcases h with ⟨n, v, r, c, hc, hw, hw'⟩
  refine ⟨n, v, fun j ↦ if j = r then [c] else [], fun j x hx ↦ ?_, hw, hw'⟩
  dsimp only at hx
  split_ifs at hx with hj
  · simp only [mem_singleton] at hx; rwa [hx]
  · simp at hx

private lemma insertAtGaps_cons_gap {α : Type*} :
    ∀ {n : ℕ} (u : Fin (n + 1) → List α) (w : Fin n → α) (r : Fin (n + 1))
      (c : α) (rest : List α), u r = c :: rest →
      insertAtGaps (Fin.insertNth (α := fun _ ↦ List α) r.succ rest (Function.update u r []))
          (Fin.insertNth r c w) =
        insertAtGaps u w
  | n, u, w, r, c, rest, hur => by
    cases r using Fin.cases with
    | zero =>
      let f : Fin (n + 1) → List α := Function.update u 0 []
      have hu0 : Fin.insertNth (α := fun _ ↦ List α) (0 : Fin (n + 1)).succ rest f 0 = [] := by
        rw [Fin.insertNth_apply_below (Fin.succ_pos 0)]
        simp [f]
      have husucc :
          Fin.insertNth (α := fun _ ↦ List α) (0 : Fin (n + 1)).succ rest f ∘ Fin.succ =
            Fin.cons rest (u ∘ Fin.succ) := by
        refine funext fun j ↦ ?_
        cases j using Fin.cases with
        | zero => simp [Fin.insertNth_apply_same]
        | succ k =>
          change Fin.insertNth (α := fun _ ↦ List α) (0 : Fin (n + 1)).succ rest f
            ((0 : Fin (n + 1)).succ.succAbove k.succ) = u k.succ
          rw [Fin.insertNth_apply_succAbove]
          simp [f]
      rw [Fin.insertNth_zero', insertAtGaps_cons, hu0, nil_append, husucc]
      cases n with
      | zero =>
        simp only [insertAtGaps_zero, Fin.cons_zero]
        exact hur.symm
      | succ m =>
        rw [← Fin.cons_self_tail w, insertAtGaps_cons, insertAtGaps_cons, Fin.cons_zero,
          Fin.cons_comp_succ, hur, cons_append]
    | succ k =>
      cases n with
      | zero => exact k.elim0
      | succ m =>
        let w' := Fin.tail w
        have hw : w = Fin.cons (w 0) w' := (Fin.cons_self_tail w).symm
        have hu_upd : Function.update u k.succ [] =
            Fin.cons (u 0) (Function.update (u ∘ Fin.succ) k []) := by
          ext j
          cases j using Fin.cases with
          | zero => simp [(Fin.succ_ne_zero k).symm]
          | succ t => simp [Function.update_apply]
        have hu0 :
            Fin.insertNth (α := fun _ ↦ List α) k.succ.succ rest
              (Function.update u k.succ []) 0 = u 0 := by
          rw [hu_upd, Fin.insertNth_succ_cons, Fin.cons_zero]
        have husucc :
            Fin.insertNth (α := fun _ ↦ List α) k.succ.succ rest
                (Function.update u k.succ []) ∘ Fin.succ =
              Fin.insertNth (α := fun _ ↦ List α) k.succ rest
                (Function.update (u ∘ Fin.succ) k []) := by
          rw [hu_upd, Fin.insertNth_succ_cons, Fin.cons_comp_succ]
        rw [hw, Fin.insertNth_succ_cons, insertAtGaps_cons, hu0, husucc]
        have ih := insertAtGaps_cons_gap (u ∘ Fin.succ) w' k c rest hur
        rw [ih, insertAtGaps_cons]

private lemma insertAtGaps_single {α : Type*} {n : ℕ} (r : Fin (n + 1)) (c : α) (w : Fin n → α) :
    insertAtGaps (fun j ↦ if j = r then [c] else []) w = ofFn (Fin.insertNth r c w) := by
  let u : Fin (n + 1) → List α := fun j ↦ if j = r then [c] else []
  have hur : u r = c :: [] := by simp [u]
  have h := insertAtGaps_cons_gap u w r c [] hur
  have hnil : Fin.insertNth (α := fun _ ↦ List α) r.succ ([] : List α)
      (Function.update u r []) = fun _ ↦ [] := by
    ext j
    cases j using Fin.succAboveCases r.succ with
    | x => simp
    | p i =>
      rw [Fin.insertNth_apply_succAbove]
      by_cases hi : i = r
      · subst hi; simp
      · simp [u, hi]
  rw [hnil, insertAtGaps_nil] at h
  exact h.symm

private lemma ofFn_snoc {α : Type*} {n : ℕ} (v : Fin n → α) (a : α) :
    ofFn (Fin.snoc v a) = ofFn v ++ [a] := by
  rw [ofFn_succ']
  simp

private lemma isSimInsert_trans_aux {ι α : Type*} {Δ : Set α} [Nonempty ι] :
    ∀ {n₁ : ℕ} {w₁ w₂ w₃ : ι → List α} {v₁ : ι → Fin n₁ → α} {u₁ : Fin (n₁ + 1) → List α},
      (∀ j, ∀ c ∈ u₁ j, c ∈ Δ) → (∀ i, w₁ i = ofFn (v₁ i)) →
      (∀ i, w₂ i = insertAtGaps u₁ (v₁ i)) → IsSimInsert Δ w₂ w₃ → IsSimInsert Δ w₁ w₃
  | 0, w₁, w₂, w₃, v₁, u₁, hu₁, hw₁, hw₂, h₂₃ => by
    rcases h₂₃ with ⟨n₂, v₂, u₂, hu₂, hw₂', hw₃⟩
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hn₂ : n₂ = (u₁ 0).length := by
      have hlen := congrArg length ((hw₂' i₀).symm.trans (hw₂ i₀))
      simpa using hlen
    let v₀ : Fin n₂ → α := fun k ↦ (u₁ 0)[k.val]'(by rw [← hn₂]; exact k.isLt)
    have hv₂ : ∀ i, v₂ i = v₀ := fun i ↦ by
      have hof : ofFn (v₂ i) = ofFn v₀ := by
        rw [← hw₂' i, hw₂ i, insertAtGaps_zero]
        exact ext_getElem (by simp [hn₂]) fun k hk _ ↦ by simp [v₀]
      exact ofFn_injective hof
    let W : List α := insertAtGaps u₂ v₀
    have hWΔ : ∀ c ∈ W, c ∈ Δ := by
      intro c hc
      have hmem : c ∈ ofFn v₀ ∨ ∃ j, c ∈ u₂ j := by
        dsimp [W] at hc
        rw [insertAtGaps_def] at hc
        rcases mem_append.mp hc with h0 | hf
        · exact Or.inr ⟨0, h0⟩
        · rcases mem_flatten.mp hf with ⟨l, hl, hcl⟩
          rcases mem_ofFn.mp hl with ⟨j, rfl⟩
          rcases mem_cons.mp hcl with rfl | hcj
          · exact Or.inl (mem_ofFn.mpr ⟨j, rfl⟩)
          · exact Or.inr ⟨j.succ, hcj⟩
      rcases hmem with hv0 | ⟨j, hj⟩
      · rcases mem_ofFn.mp hv0 with ⟨k, rfl⟩
        exact hu₁ 0 _ (getElem_mem _)
      · exact hu₂ j c hj
    refine ⟨0, v₁, fun _ ↦ W, fun _ c hc ↦ hWΔ c hc, hw₁, fun i ↦ ?_⟩
    rw [hw₃ i, hv₂ i, insertAtGaps_zero]
  | m + 1, w₁, w₂, w₃, v₁, u₁, hu₁, hw₁, hw₂, h₂₃ => by
    rcases h₂₃ with ⟨n₂, v₂, u₂, hu₂, hw₂', hw₃⟩
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    let l : ℕ := (u₁ 0).length + 1
    let r : ℕ := m + ∑ j : Fin (m + 1), (u₁ j.succ).length
    have hn₂ : l + r = n₂ := by
      have hlen := congrArg length ((hw₂ i₀).symm.trans (hw₂' i₀))
      rw [length_insertAtGaps, Fin.sum_univ_succ, length_ofFn] at hlen
      dsimp [l, r]
      omega
    let v₂' : ι → Fin (l + r) → α := fun i ↦ v₂ i ∘ Fin.cast hn₂
    let u₂' : Fin (l + r + 1) → List α := u₂ ∘ Fin.cast (by omega)
    have hsplit_v : ∀ i, ∃ (a : Fin l → α) (b : Fin r → α),
        v₂' i = Fin.append a b ∧
          ofFn a = u₁ 0 ++ [v₁ i 0] ∧
          ofFn b = insertAtGaps (u₁ ∘ Fin.succ) (Fin.tail (v₁ i)) := fun i ↦ by
      let a : Fin l → α := fun k ↦ v₂' i (Fin.castAdd r k)
      let b : Fin r → α := fun k ↦ v₂' i (Fin.natAdd l k)
      refine ⟨a, b, ?_, ?_⟩
      · ext k
        cases k using Fin.addCases with
        | left x => simp [a]
        | right y => simp [b]
      · have hcat : ofFn a ++ ofFn b = (u₁ 0 ++ [v₁ i 0]) ++
            insertAtGaps (u₁ ∘ Fin.succ) (Fin.tail (v₁ i)) := by
          have hv2eq : ofFn a ++ ofFn b = w₂ i := by
            rw [← ofFn_fin_append_eq]
            have hfun : Fin.append a b = v₂' i := by
              ext k
              cases k using Fin.addCases with
              | left x => simp [a]
              | right y => simp [b]
            rw [hfun]
            have hof : ofFn (v₂' i) = ofFn (v₂ i) := ofFn_congr_cast hn₂ _ _ fun _ ↦ rfl
            rw [hof, ← hw₂' i]
          rw [hv2eq, hw₂ i, ← Fin.cons_self_tail (v₁ i), insertAtGaps_cons, append_assoc]
          rfl
        exact append_inj hcat (by simp [l])
    choose v₂L v₂R hv₂_app hv₂L hv₂R using hsplit_v
    let u₂L := gapSplitLeft l u₂'
    let u₂R := gapSplitRight l u₂'
    have hu₂LΔ : ∀ j, ∀ c ∈ u₂L j, c ∈ Δ := by
      intro j c hc
      dsimp [u₂L, gapSplitLeft] at hc
      split_ifs at hc with hj
      · exact hu₂ _ c hc
      · simp at hc
    have hu₂RΔ : ∀ j, ∀ c ∈ u₂R j, c ∈ Δ := by
      intro j c hc
      exact hu₂ _ c hc
    have htail_sim : IsSimInsert Δ (fun i ↦ ofFn (Fin.tail (v₁ i)))
        (fun i ↦ insertAtGaps u₂R (v₂R i)) :=
      isSimInsert_trans_aux (fun j c hc ↦ hu₁ j.succ c hc) (fun _ ↦ rfl) hv₂R
        ⟨r, v₂R, u₂R, hu₂RΔ, fun _ ↦ rfl, fun _ ↦ rfl⟩
    let k₀ : ℕ := (u₁ 0).length
    have hl_eq : l = k₀ + 1 := rfl
    let u_init : Fin (k₀ + 1) → List α :=
      fun j ↦ (u₂L ∘ Fin.castSucc) (j.cast hl_eq.symm)
    let v_init : Fin k₀ → α := fun t ↦ (u₁ 0)[t.val]'(t.isLt)
    let W₀ : List α := insertAtGaps u_init v_init
    have hW₀Δ : ∀ c ∈ W₀, c ∈ Δ := by
      intro c hc
      have hmem : c ∈ ofFn v_init ∨ ∃ j, c ∈ u_init j := by
        dsimp [W₀] at hc
        rw [insertAtGaps_def] at hc
        rcases mem_append.mp hc with h0 | hf
        · exact Or.inr ⟨0, h0⟩
        · rcases mem_flatten.mp hf with ⟨lst, hlst, hcl⟩
          rcases mem_ofFn.mp hlst with ⟨j, rfl⟩
          rcases mem_cons.mp hcl with rfl | hcj
          · exact Or.inl (mem_ofFn.mpr ⟨j, rfl⟩)
          · exact Or.inr ⟨j.succ, hcj⟩
      rcases hmem with hv0 | ⟨j, hj⟩
      · rcases mem_ofFn.mp hv0 with ⟨t, rfl⟩
        exact hu₁ 0 _ (getElem_mem _)
      · exact hu₂LΔ _ c hj
    have hhead_eq : ∀ i, insertAtGaps u₂L (v₂L i) = W₀ ++ [v₁ i 0] := fun i ↦ by
      have hvL_snoc : v₂L i = Fin.snoc v_init (v₁ i 0) ∘ Fin.cast hl_eq := by
        have hof1 : ofFn (Fin.snoc v_init (v₁ i 0) ∘ Fin.cast hl_eq) =
            ofFn (Fin.snoc v_init (v₁ i 0)) :=
          ofFn_congr_cast hl_eq.symm _ _ fun t ↦ by simp
        have hof : ofFn (v₂L i) = ofFn (Fin.snoc v_init (v₁ i 0) ∘ Fin.cast hl_eq) := by
          rw [hof1, hv₂L i, ofFn_snoc]
          exact congrArg (· ++ [v₁ i 0])
            (ext_getElem (by simp [k₀]) fun t ht _ ↦ by simp [v_init])
        exact ofFn_injective hof
      have hL_cast : insertAtGaps u₂L (v₂L i) =
          insertAtGaps (u₂L ∘ Fin.cast (congrArg (· + 1) hl_eq.symm))
            (Fin.snoc v_init (v₁ i 0)) := by
        have hv : v₂L i ∘ Fin.cast hl_eq.symm = Fin.snoc v_init (v₁ i 0) := by
          rw [hvL_snoc]
          ext t; simp [Function.comp_apply]
        rw [insertAtGaps_cast_left hl_eq u₂L (v₂L i), hv]
      have hlast : (u₂L ∘ Fin.cast (congrArg (· + 1) hl_eq.symm)) (Fin.last (k₀ + 1)) = [] := by
        change u₂L ⟨k₀ + 1, by omega⟩ = []
        dsimp [u₂L, gapSplitLeft, l]
        split_ifs with h
        · exact absurd h (Nat.not_lt_of_ge (Nat.le_refl _))
        · rfl
      rw [hL_cast, insertAtGaps_snoc, hlast]
      rfl
    have hhead_sim : IsSimInsert Δ (fun i ↦ [v₁ i 0]) (fun i ↦ insertAtGaps u₂L (v₂L i)) := by
      refine ⟨1, fun i _ ↦ v₁ i 0, ![W₀, []], fun j c hc ↦ ?_, fun i ↦ by simp, fun i ↦ ?_⟩
      · fin_cases j
        · exact hW₀Δ c hc
        · simp at hc
      · change insertAtGaps u₂L (v₂L i) = insertAtGaps ![W₀, []] (fun _ ↦ v₁ i 0)
        rw [hhead_eq i, insertAtGaps_def]
        simp
    have hw₃_split : ∀ i, w₃ i = insertAtGaps u₂L (v₂L i) ++ insertAtGaps u₂R (v₂R i) := by
      intro i
      rw [hw₃ i, insertAtGaps_cast_left hn₂.symm u₂ (v₂ i)]
      have h1 : u₂ ∘ Fin.cast (congrArg (· + 1) hn₂) = u₂' := rfl
      have h2 : v₂ i ∘ Fin.cast hn₂ = Fin.append (v₂L i) (v₂R i) := hv₂_app i
      rw [h1, h2, insertAtGaps_split]
    have hw₁_split : ∀ i, w₁ i = [v₁ i 0] ++ ofFn (Fin.tail (v₁ i)) := fun i ↦ by
      rw [hw₁ i, ← Fin.cons_self_tail (v₁ i), ofFn_cons]
      rfl
    have hcomb := hhead_sim.append htail_sim
    convert hcomb using 1
    · funext i; exact hw₁_split i
    · funext i; exact hw₃_split i

/-- Simultaneous `Δ`-insertion is transitive. -/
theorem IsSimInsert.trans {ι α : Type*} {Δ : Set α} {w₁ w₂ w₃ : ι → List α}
    (h₁₂ : IsSimInsert Δ w₁ w₂) (h₂₃ : IsSimInsert Δ w₂ w₃) : IsSimInsert Δ w₁ w₃ := by
  by_cases hι : Nonempty ι
  · rcases h₁₂ with ⟨n₁, v₁, u₁, hu₁, hw₁, hw₂⟩
    exact isSimInsert_trans_aux hu₁ hw₁ hw₂ h₂₃
  · exact ⟨0, fun i ↦ absurd ⟨i⟩ hι, fun _ ↦ [], fun _ _ h ↦ by simp at h,
      fun i ↦ absurd ⟨i⟩ hι, fun i ↦ absurd ⟨i⟩ hι⟩

/-- Simultaneous `Δ`-insertion from a fixed-length family `w` is equivalent to the reflexive
transitive closure of single-column `Δ`-insertions. -/
theorem isSimInsert_iff_reflTransGen_singleColInsert {ι α : Type*} {Δ : Set α}
    {w w' : ι → List α} (hlen : ∃ n, ∀ i, (w i).length = n) :
    IsSimInsert Δ w w' ↔ Relation.ReflTransGen (SingleColInsert Δ) w w' := by
  constructor
  · rintro ⟨n, v, u, hu, hw, hw'⟩
    have haux : ∀ (M : ℕ) (n : ℕ) (w : ι → List α) (v : ι → Fin n → α)
        (u : Fin (n + 1) → List α),
        ∑ j : Fin (n + 1), (u j).length = M →
        (∀ j, ∀ c ∈ u j, c ∈ Δ) → (∀ i, w i = ofFn (v i)) →
        (∀ i, w' i = insertAtGaps u (v i)) →
        Relation.ReflTransGen (SingleColInsert Δ) w w' := by
      intro M
      induction M with
      | zero =>
        intro n w v u hsum _ hw hw'
        have hu0 : ∀ j, u j = [] := fun j ↦ by
          have hle : (u j).length ≤ ∑ k : Fin (n + 1), (u k).length :=
            Finset.single_le_sum (f := fun k : Fin (n + 1) ↦ (u k).length)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          exact length_eq_zero_iff.mp (by omega)
        have heq : w = w' := funext fun i ↦ by
          rw [hw i, hw' i, show u = fun _ ↦ [] from funext hu0, insertAtGaps_nil]
        subst heq
        exact Relation.ReflTransGen.refl
      | succ M ih =>
        intro n w v u hsum hu hw hw'
        have hex : ∃ r : Fin (n + 1), u r ≠ [] := by
          by_contra hall
          push Not at hall
          have h0 : ∑ j : Fin (n + 1), (u j).length = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by simp [hall j]
          omega
        rcases hex with ⟨r, hr⟩
        rcases exists_cons_of_ne_nil hr with ⟨c, rest, hur⟩
        have hc : c ∈ Δ := hu r c (by rw [hur]; exact mem_cons_self)
        let v₁ : ι → Fin (n + 1) → α := fun i ↦ Fin.insertNth r c (v i)
        let w₁ : ι → List α := fun i ↦ ofFn (v₁ i)
        have hstep : SingleColInsert Δ w w₁ :=
          ⟨n, v, r, c, hc, hw, fun i ↦ by rw [insertAtGaps_single]⟩
        let u₁ : Fin (n + 2) → List α :=
          Fin.insertNth (α := fun _ ↦ List α) r.succ rest (Function.update u r [])
        have hsum1 : ∑ j : Fin (n + 2), (u₁ j).length = M := by
          have h1 : ∑ j : Fin (n + 2), (u₁ j).length =
              rest.length + ∑ j : Fin (n + 1), (Function.update u r [] j).length := by
            dsimp [u₁]
            rw [Fin.sum_univ_succAbove _ r.succ]
            simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
          have h2 : ∑ j : Fin (n + 1), (Function.update u r [] j).length + (u r).length =
              ∑ j : Fin (n + 1), (u j).length := by
            rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (u j).length) (Finset.mem_univ r),
              ← Finset.add_sum_erase Finset.univ (fun j ↦ (Function.update u r [] j).length)
                (Finset.mem_univ r)]
            simp only [Function.update_self, length_nil, Nat.zero_add]
            have hcongr : ∑ j ∈ Finset.univ.erase r, (Function.update u r [] j).length =
                ∑ j ∈ Finset.univ.erase r, (u j).length :=
              Finset.sum_congr rfl fun j hj ↦ by
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
            rw [hcongr, Nat.add_comm]
          have hlen_ur : (u r).length = rest.length + 1 := by rw [hur, length_cons]
          omega
        have hu1Δ : ∀ j, ∀ x ∈ u₁ j, x ∈ Δ := by
          intro j x hx
          dsimp [u₁] at hx
          cases j using Fin.succAboveCases r.succ with
          | x =>
            rw [Fin.insertNth_apply_same] at hx
            exact hu r x (by rw [hur]; exact mem_cons_of_mem c hx)
          | p j' =>
            rw [Fin.insertNth_apply_succAbove] at hx
            by_cases hj' : j' = r
            · subst hj'; simp at hx
            · rw [Function.update_of_ne hj'] at hx
              exact hu j' x hx
        have hw'1 : ∀ i, w' i = insertAtGaps u₁ (v₁ i) := fun i ↦ by
          rw [hw' i]
          exact (insertAtGaps_cons_gap u (v i) r c rest hur).symm
        exact Relation.ReflTransGen.head hstep (ih (n + 1) w₁ v₁ u₁ hsum1 hu1Δ (fun _ ↦ rfl) hw'1)
    exact haux _ n w v u rfl hu hw hw'
  · intro hrt
    rcases hlen with ⟨n, hn⟩
    induction hrt with
    | refl => exact IsSimInsert.refl Δ hn
    | tail _ hbc ih => exact ih.trans hbc.isSimInsert

/-- A word family `w : ι → List α` is `Δ`-cyclically equalizable if there exists a simultaneous
`Δ`-insertion `w'` that is cyclically equal. -/
def IsCyclicallyEqualizable {ι α : Type*} (Δ : Set α) (w : ι → List α) : Prop :=
  ∃ w', IsSimInsert Δ w w' ∧ IsCyclicallyEqual w'

/-- Defining equation for `IsCyclicallyEqualizable`. -/
lemma isCyclicallyEqualizable_def {ι α : Type*} (Δ : Set α) (w : ι → List α) :
    IsCyclicallyEqualizable Δ w = ∃ w', IsSimInsert Δ w w' ∧ IsCyclicallyEqual w' := rfl

/-- Characterization of `IsCyclicallyEqualizable`. -/
@[simp, grind =]
lemma isCyclicallyEqualizable_iff {ι α : Type*} {Δ : Set α} {w : ι → List α} :
    IsCyclicallyEqualizable Δ w ↔ ∃ w', IsSimInsert Δ w w' ∧ IsCyclicallyEqual w' := Iff.rfl

/-- Monotonicity of `IsCyclicallyEqualizable` in the insertion alphabet `Δ`. -/
lemma IsCyclicallyEqualizable.mono {ι α : Type*} {Δ₁ Δ₂ : Set α} (hΔ : Δ₁ ⊆ Δ₂)
    {w : ι → List α} (h : IsCyclicallyEqualizable Δ₁ w) : IsCyclicallyEqualizable Δ₂ w := by
  rcases h with ⟨w', hw', hcyc⟩
  exact ⟨w', hw'.mono hΔ, hcyc⟩

/-- Every cyclically equal word family is `Δ`-cyclically equalizable for any `Δ`. -/
lemma IsCyclicallyEqualizable.of_isCyclicallyEqual {ι α : Type*} (Δ : Set α) {w : ι → List α}
    (h : IsCyclicallyEqual w) : IsCyclicallyEqualizable Δ w :=
  ⟨w, IsSimInsert.refl_of_length_eq Δ fun i j ↦ (h i j).perm.length_eq, h⟩

private lemma isCyclicallyEqualizable_rotate_one {ι α : Type*} {Δ : Set α} {w : ι → List α}
    (h : IsCyclicallyEqualizable Δ w) :
    IsCyclicallyEqualizable Δ (fun i ↦ (w i).rotate 1) := by
  rcases h with ⟨w', ⟨n, v, u, hu, hw, hw'⟩, hcyc⟩
  cases n with
  | zero =>
    have hw_nil : ∀ i, w i = [] := fun i ↦ by
      rw [hw i]
      rfl
    have hrot_nil : (fun i ↦ (w i).rotate 1) = fun _ ↦ [] := funext fun i ↦ by
      rw [hw_nil i]
      simp
    rw [hrot_nil]
    exact ⟨fun _ ↦ [], IsSimInsert.refl Δ (n := 0) (fun _ ↦ rfl), IsCyclicallyEqual.refl []⟩
  | succ m =>
    let u' : Fin (m + 1) → List α := gapAppend (u ∘ Fin.succ) (fun _ : Fin 1 ↦ u 0)
    let u'' : Fin (m + 1 + 1) → List α := Fin.snoc u' []
    refine ⟨fun i ↦ (w' i).rotate ((u 0).length + 1),
      ⟨m + 1, fun i ↦ Fin.snoc (Fin.tail (v i)) (v i 0), u'', ?_, ?_, ?_⟩,
      hcyc.rotate_const _⟩
    · intro j c hc
      dsimp [u''] at hc
      cases j using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last] at hc
        simp at hc
      | cast t =>
        rw [Fin.snoc_castSucc] at hc
        rcases mem_gapAppend (u ∘ Fin.succ) (fun _ : Fin 1 ↦ u 0) hc with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact hu k.succ c hk
        · exact hu 0 c hk
    · intro i
      change (w i).rotate 1 = ofFn (Fin.snoc (Fin.tail (v i)) (v i 0))
      rw [hw i, ← Fin.cons_self_tail (v i), ofFn_cons, rotate_cons_succ, rotate_zero, ofFn_snoc,
        Fin.cons_self_tail]
    · intro i
      change (w' i).rotate ((u 0).length + 1) = insertAtGaps u'' (Fin.snoc (Fin.tail (v i)) (v i 0))
      have hlen : (u 0 ++ [v i 0]).length = (u 0).length + 1 := by simp
      have hw'eq : w' i = (u 0 ++ [v i 0]) ++ insertAtGaps (u ∘ Fin.succ) (Fin.tail (v i)) := by
        rw [hw' i, ← Fin.cons_self_tail (v i), insertAtGaps_cons, append_assoc]
        rfl
      rw [hw'eq, ← hlen, rotate_append_length_eq]
      have hgap : insertAtGaps u'' (Fin.snoc (Fin.tail (v i)) (v i 0)) =
          insertAtGaps u' (Fin.tail (v i)) ++ [v i 0] := by
        dsimp [u'']
        rw [insertAtGaps_snoc, Fin.snoc_last]
        congr 1
        ext j; simp
      rw [hgap]
      have hu' : insertAtGaps u' (Fin.tail (v i)) =
          insertAtGaps (u ∘ Fin.succ) (Fin.tail (v i)) ++ u 0 := by
        dsimp [u']
        have := insertAtGaps_gapAppend (u ∘ Fin.succ) (Fin.tail (v i))
          (fun _ : Fin 1 ↦ u 0) Fin.elim0
        simpa using this
      rw [hu', append_assoc]

private lemma isCyclicallyEqualizable_rotate {ι α : Type*} {Δ : Set α} {w : ι → List α}
    (h : IsCyclicallyEqualizable Δ w) (r : ℕ) :
    IsCyclicallyEqualizable Δ (fun i ↦ (w i).rotate r) := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    have h1 := isCyclicallyEqualizable_rotate_one ih
    simpa [rotate_rotate] using h1

/-- Simultaneous rotation of every word in a uniform-length family preserves `Δ`-cyclic
equalizability. -/
theorem isCyclicallyEqualizable_rotate_iff {ι α : Type*} {Δ : Set α} {w : ι → List α}
    (hlen : ∀ i j, (w i).length = (w j).length) (r : ℕ) :
    IsCyclicallyEqualizable Δ (fun i ↦ (w i).rotate r) ↔ IsCyclicallyEqualizable Δ w := by
  constructor
  · intro hrot
    by_cases hι : Nonempty ι
    · rcases hι with ⟨i₀⟩
      set n := (w i₀).length
      rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
      · have hnil : ∀ i, w i = [] := fun i ↦ length_eq_zero_iff.mp (by rw [hlen i i₀]; exact hn0)
        simpa [hnil] using hrot
      · have hback := isCyclicallyEqualizable_rotate hrot (n - r % n)
        have hfix : (fun i ↦ ((w i).rotate r).rotate (n - r % n)) = w := funext fun i ↦ by
          have hli : (w i).length = n := hlen i i₀
          rw [← rotate_mod (w i) r, rotate_rotate, hli,
            Nat.add_sub_cancel' (Nat.mod_lt r hn_pos).le, ← hli, rotate_length]
        rwa [hfix] at hback
    · exact ⟨w, IsSimInsert.refl_of_length_eq Δ hlen, fun i ↦ absurd ⟨i⟩ hι⟩
  · intro hw
    exact isCyclicallyEqualizable_rotate hw r

/-- For a nonempty uniform-length word family (`n ≥ 1`), `Δ`-cyclic equalizability can always be
witnessed with an empty initial gap `u 0 = []`. -/
theorem isCyclicallyEqualizable_iff_head_nil {ι α : Type*} {Δ : Set α} {w : ι → List α}
    (hlen : ∃ n ≥ 1, ∀ i, (w i).length = n) :
    IsCyclicallyEqualizable Δ w ↔
      ∃ (n : ℕ) (v : ι → Fin n → α) (u : Fin (n + 1) → List α),
        1 ≤ n ∧ u 0 = [] ∧ (∀ j, ∀ c ∈ u j, c ∈ Δ) ∧ (∀ i, w i = ofFn (v i)) ∧
          IsCyclicallyEqual (fun i ↦ insertAtGaps u (v i)) := by
  constructor
  · rintro ⟨w', ⟨n, v, u, hu, hw, hw'⟩, hcyc⟩
    by_cases hι : Nonempty ι
    · rcases hι with ⟨i₀⟩
      rcases hlen with ⟨n₀, hn₀, hlen₀⟩
      have hnn : n = n₀ := by rw [← hlen₀ i₀, hw i₀, length_ofFn]
      have hn : 1 ≤ n := hnn ▸ hn₀
      cases n with
      | zero => omega
      | succ m =>
        let u' : Fin (m + 1 + 1) → List α :=
          fun j ↦
            if h0 : j.val = 0 then []
            else if hlast : j = Fin.last (m + 1) then u (Fin.last (m + 1)) ++ u 0
            else u j
        refine ⟨m + 1, v, u', hn, by simp [u'], ?_, hw, ?_⟩
        · intro j c hc
          dsimp [u'] at hc
          split_ifs at hc with h0 hlast
          · simp at hc
          · rcases mem_append.mp hc with hL | hR
            · exact hu _ c hL
            · exact hu 0 c hR
          · exact hu j c hc
        · have hrot_eq : ∀ i, insertAtGaps u' (v i) = (w' i).rotate (u 0).length := fun i ↦ by
            have hv : v i = Fin.snoc (Fin.init (v i)) (v i (Fin.last m)) :=
              (Fin.snoc_init_self (v i)).symm
            have h1 : (w' i).rotate (u 0).length =
                (ofFn fun j : Fin (m + 1) ↦ v i j :: u j.succ).flatten ++ u 0 := by
              rw [hw' i, insertAtGaps_def, rotate_append_length_eq]
            have h2 : insertAtGaps u' (v i) =
                (ofFn fun j : Fin (m + 1) ↦ v i j :: u' j.succ).flatten := by
              rw [insertAtGaps_def]
              have hu'0 : u' 0 = [] := by simp [u']
              rw [hu'0, nil_append]
            rw [h1, h2]
            conv_lhs => rw [hv]
            conv_rhs => rw [hv]
            rw [ofFn_succ', ofFn_succ']
            simp only [concat_eq_append, flatten_append, flatten_singleton, append_assoc]
            congr 1
            · congr 1
              refine ofFn_congr_cast rfl _ _ fun j ↦ ?_
              have hjlast : j.castSucc.succ ≠ Fin.last (m + 1) := by
                intro heq
                have := congrArg Fin.val heq
                simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last] at this
                omega
              simp [u', hjlast]
            · have hlast_eq : u' (Fin.last m).succ = u (Fin.last m).succ ++ u 0 := by
                have hlast : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
                simp [u', hlast]
              rw [hlast_eq, Fin.snoc_last, cons_append]
          simpa [hrot_eq] using hcyc.rotate_const (u 0).length
    · refine ⟨1, fun i ↦ absurd ⟨i⟩ hι, fun _ ↦ [], le_rfl, rfl,
        fun _ _ h ↦ by simp at h, fun i ↦ absurd ⟨i⟩ hι, fun i ↦ absurd ⟨i⟩ hι⟩
  · rintro ⟨n, v, u, _, _, hu, hw, hcyc⟩
    exact ⟨fun i ↦ insertAtGaps u (v i), ⟨n, v, u, hu, hw, fun _ ↦ rfl⟩, hcyc⟩

end SimInsert

/-! ### Invariance under simultaneous `Δ`-insertion -/

section InsertionInvariance

private lemma ofFn_insertNth {α : Type*} :
    ∀ {n : ℕ} (r : Fin (n + 1)) (c : α) (v : Fin n → α),
      ofFn (Fin.insertNth r c v) = (ofFn v).take r.val ++ c :: (ofFn v).drop r.val
  | n, r, c, v => by
    cases r using Fin.cases with
    | zero => simp
    | succ k =>
      cases n with
      | zero => exact k.elim0
      | succ m =>
        rw [← Fin.cons_self_tail v, Fin.insertNth_succ_cons, ofFn_cons, ofFn_cons,
          Fin.val_succ, take_succ_cons, drop_succ_cons, cons_append,
          ofFn_insertNth k c (Fin.tail v)]

private lemma insertAtGaps_flatMap_pair {α : Type*} :
    ∀ {k : ℕ} (u : Fin (k + 1) → List α), u 0 = [] → ∀ (v : Fin k → α) (c : α),
      (insertAtGaps u v).flatMap (fun b ↦ [b, c]) =
        insertAtGaps (Fin.cons [] fun j : Fin k ↦ c :: (u j.succ).flatMap (fun b ↦ [b, c])) v
  | 0, u, hu0, v, c => by simp [hu0]
  | k + 1, u, hu0, v, c => by
    rw [← Fin.cons_self_tail v, insertAtGaps_cons, hu0, nil_append, flatMap_cons]
    have hsplit : insertAtGaps (u ∘ Fin.succ) (Fin.tail v) =
        u 1 ++ (ofFn fun i : Fin k ↦ Fin.tail v i :: (u ∘ Fin.succ) i.succ).flatten := rfl
    have hflat_tail : (insertAtGaps (u ∘ Fin.succ) (Fin.tail v)).flatMap (fun b ↦ [b, c]) =
        (u 1).flatMap (fun b ↦ [b, c]) ++
          (insertAtGaps (Fin.cons [] (u ∘ Fin.succ ∘ Fin.succ)) (Fin.tail v)).flatMap
            (fun b ↦ [b, c]) := by
      rw [hsplit, flatMap_append]
      congr 2
    rw [hflat_tail, insertAtGaps_flatMap_pair _ rfl (Fin.tail v) c]
    rw [insertAtGaps_cons, Fin.cons_zero, nil_append]
    rfl

private lemma isCyclicallyEqualizable_singleColInsert {ι α : Type*} {Δ : Set α}
    {w w' : ι → List α} (hs : SingleColInsert Δ w w') (h : IsCyclicallyEqualizable Δ w) :
    IsCyclicallyEqualizable Δ w' := by
  by_cases hι : Nonempty ι
  · rcases hs with ⟨n, v, r, c, hc, hw, hw'⟩
    cases n with
    | zero =>
      have hw'_const : ∀ i, w' i = [c] := fun i ↦ by
        rw [hw' i, insertAtGaps_zero]
        have hr0 : r = ⟨0, by omega⟩ := by ext; omega
        simp [hr0]
      exact IsCyclicallyEqualizable.of_isCyclicallyEqual Δ (by simp [hw'_const])
    | succ m =>
      let w_rot : ι → List α := fun i ↦ (w i).rotate r.val
      let w'_rot : ι → List α := fun i ↦ (w' i).rotate (r.val + 1)
      have hw'_rot : ∀ i, w'_rot i = w_rot i ++ [c] := fun i ↦ by
        have hw'i : w' i = ((w i).take r.val ++ [c]) ++ (w i).drop r.val := by
          rw [hw' i, insertAtGaps_single, ofFn_insertNth, hw i, append_assoc]
          rfl
        have hlen_take : ((w i).take r.val ++ [c]).length = r.val + 1 := by
          have hr_le : r.val ≤ (w i).length := by
            rw [hw i, length_ofFn]
            exact Fin.is_le r
          simp [length_take, Nat.min_eq_left hr_le]
        dsimp [w'_rot, w_rot]
        rw [hw'i, ← hlen_take, rotate_append_length_eq, ← append_assoc]
        congr 1
        rw [rotate_eq_drop_append_take (by rw [hw i, length_ofFn]; exact Fin.is_le r)]
      have hlen_w : ∀ i j, (w i).length = (w j).length := fun i j ↦ by
        rw [hw i, hw j, length_ofFn, length_ofFn]
      have hlen_w' : ∀ i j, (w' i).length = (w' j).length := fun i j ↦ by
        rw [hw' i, hw' j, length_insertAtGaps, length_insertAtGaps]
      have hrot_eq : IsCyclicallyEqualizable Δ w_rot :=
        (isCyclicallyEqualizable_rotate_iff hlen_w r.val).mpr h
      have hlen_rot : ∃ n' ≥ 1, ∀ i, (w_rot i).length = n' :=
        ⟨m + 1, by omega, fun i ↦ by simp [w_rot, hw i]⟩
      obtain ⟨n', v₀, u₀, hn', hu0, hu₀Δ, hw_rot, hcyc₀⟩ :=
        (isCyclicallyEqualizable_iff_head_nil hlen_rot).mp hrot_eq
      cases n' with
      | zero => omega
      | succ k =>
        let f : α → List α := fun b ↦ [b, c]
        let u' : Fin (k + 2 + 1) → List α :=
          Fin.snoc
            (Fin.snoc
              (Fin.cons (α := fun _ ↦ List α) [] fun j : Fin k ↦
                c :: (u₀ j.castSucc.succ).flatMap f)
              [])
            ((u₀ (Fin.last (k + 1))).flatMap f)
        have hu'Δ : ∀ j, ∀ x ∈ u' j, x ∈ Δ := by
          intro j x hx
          dsimp [u'] at hx
          cases j using Fin.lastCases with
          | last =>
            rw [Fin.snoc_last] at hx
            rcases mem_flatMap.mp hx with ⟨b, hb, hxb⟩
            rcases mem_cons.mp hxb with rfl | hxb'
            · exact hu₀Δ _ x hb
            · simp only [mem_singleton] at hxb'; rwa [hxb']
          | cast t =>
            rw [Fin.snoc_castSucc] at hx
            cases t using Fin.lastCases with
            | last => simp at hx
            | cast s =>
              rw [Fin.snoc_castSucc] at hx
              cases s using Fin.cases with
              | zero => simp at hx
              | succ q =>
                rw [Fin.cons_succ] at hx
                rcases mem_cons.mp hx with rfl | hxq
                · exact hc
                · rcases mem_flatMap.mp hxq with ⟨b, hb, hxb⟩
                  rcases mem_cons.mp hxb with rfl | hxb'
                  · exact hu₀Δ _ x hb
                  · simp only [mem_singleton] at hxb'; rwa [hxb']
        have hgap_z : ∀ i,
            (insertAtGaps u₀ (v₀ i)).flatMap f = insertAtGaps u' (Fin.snoc (v₀ i) c) := by
          intro i
          rw [insertAtGaps_flatMap_pair u₀ hu0 (v₀ i) c]
          let mid : Fin (k + 2) → List α := Fin.snoc
            (Fin.cons (α := fun _ ↦ List α) [] fun j : Fin k ↦
              c :: (u₀ j.castSucc.succ).flatMap f) []
          have hu'_cast : u' ∘ Fin.castSucc = mid := by
            ext j; simp [u', mid]
          have hmid_cast : mid ∘ Fin.castSucc =
              Fin.cons [] fun j : Fin k ↦ c :: (u₀ j.castSucc.succ).flatMap f := by
            ext j; simp [mid]
          have hu'_last : u' (Fin.last (k + 2)) = (u₀ (Fin.last (k + 1))).flatMap f := by
            simp [u']
          have hmid_last : mid (Fin.last (k + 1)) = [] := by simp [mid]
          rw [show insertAtGaps u' (Fin.snoc (v₀ i) c) =
              insertAtGaps (u' ∘ Fin.castSucc) (v₀ i) ++ c :: u' (Fin.last (k + 2)) from
            insertAtGaps_snoc u' (v₀ i) c]
          rw [hu'_cast, hu'_last]
          have hv₀ : v₀ i = Fin.snoc (Fin.init (v₀ i)) (v₀ i (Fin.last k)) :=
            (Fin.snoc_init_self (v₀ i)).symm
          conv_rhs => rw [hv₀, insertAtGaps_snoc, hmid_cast, hmid_last]
          conv_lhs => rw [hv₀, insertAtGaps_snoc]
          have hinit_u :
              (Fin.cons (α := fun _ ↦ List α) []
                  (fun j : Fin (k + 1) ↦ c :: (u₀ j.succ).flatMap f) ∘
                Fin.castSucc) =
              (Fin.cons (α := fun _ ↦ List α) []
                fun j : Fin k ↦ c :: (u₀ j.castSucc.succ).flatMap f) := by
            ext j
            cases j using Fin.cases with
            | zero => simp
            | succ q => rfl
          have hlast_u :
              (Fin.cons (α := fun _ ↦ List α) []
                  fun j : Fin (k + 1) ↦ c :: (u₀ j.succ).flatMap f)
                (Fin.last (k + 1)) =
              c :: (u₀ (Fin.last (k + 1))).flatMap f := by
            have hlast : (Fin.last (k + 1) : Fin (k + 2)) = (Fin.last k).succ := by ext; simp
            rw [hlast, Fin.cons_succ]
          rw [hinit_u, hlast_u, append_assoc]
          rfl
        have hrot'_eq : IsCyclicallyEqualizable Δ w'_rot := by
          refine ⟨fun i ↦ (insertAtGaps u₀ (v₀ i)).flatMap f,
            ⟨k + 2, fun i ↦ Fin.snoc (v₀ i) c, u', hu'Δ, fun i ↦ ?_, fun i ↦ hgap_z i⟩,
            hcyc₀.flatMap f⟩
          rw [hw'_rot i, hw_rot i, ofFn_snoc]
        exact (isCyclicallyEqualizable_rotate_iff hlen_w' (r.val + 1)).mp hrot'_eq
  · exact ⟨w', IsSimInsert.refl_of_length_eq Δ fun i ↦ absurd ⟨i⟩ hι, fun i ↦ absurd ⟨i⟩ hι⟩

/-- Simultaneous `Δ`-insertion preserves `Δ`-cyclic equalizability. -/
theorem isCyclicallyEqualizable_iff_of_isSimInsert {ι α : Type*} {Δ : Set α}
    {w w' : ι → List α} (h : IsSimInsert Δ w w') :
    IsCyclicallyEqualizable Δ w ↔ IsCyclicallyEqualizable Δ w' := by
  constructor
  · intro hw
    have hrt : Relation.ReflTransGen (SingleColInsert Δ) w w' :=
      (isSimInsert_iff_reflTransGen_singleColInsert
        (by rcases h with ⟨n, v, _, _, hwv, _⟩; exact ⟨n, fun i ↦ by rw [hwv i, length_ofFn]⟩)).mp h
    clear h
    induction hrt with
    | refl => exact hw
    | tail _ hstep ih => exact isCyclicallyEqualizable_singleColInsert hstep ih
  · rintro ⟨w'', hw'', hcyc⟩
    exact ⟨w'', h.trans hw'', hcyc⟩

end InsertionInvariance

end List

