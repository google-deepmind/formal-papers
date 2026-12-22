module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Tactic.Positivity

/-!
# Alphabet Propagation Rules, Nonlinear Distance Reduction, and Elementary Codes

This module develops domain-agnostic combinatorial coding infrastructure for propagating code
parameters across alphabets, reducing minimum distance on finite-coordinate codes, and evaluating
elementary repetition and full-space codes:

1. **Alphabet extension**: postcomposing every codeword with a symbol injection preserves code
   cardinality (`Finset.card_image_comp_of_injective`) and minimum Hamming distance
   (`Set.hammingMinDist_image_comp_of_injective`), yielding `Coding.exists_code_alphabetExtension`
   and `Coding.exists_code_alphabetExtension_fin`.
2. **Alphabet restriction**: given an embedding `f : α ↪ ZMod s`, the shift fibers
   `Coding.alphabetRestrictFiber f C v` satisfy the averaging identity
   `Coding.sum_card_alphabetRestrictFiber`, producing a restricted code over `α` of size at least
   `|C| * (|α| / s) ^ |ι|` without decreasing pairwise separation
   (`Coding.exists_code_alphabetRestriction`,
    `Coding.exists_code_alphabetRestriction_of_nontrivial`).
3. **Alphabet multiplication**: combining codewords over `ZMod r` and `ZMod s` coordinatewise into
   `ZMod (r * s)` via `Coding.alphabetMulLiftLeft`, `Coding.alphabetMulLiftRight`,
   `Coding.alphabetMulWord`, and `Coding.alphabetMulCode` multiplies code cardinalities
   (`Coding.card_alphabetMulCode`) and achieves minimum distance
   `min d(C₁) d(C₂)` (`Coding.hammingMinDist_alphabetMulCode`).
4. **Nonlinear distance reduction**: any code `C : Finset (ι → α)` of cardinality at least `2` and
   minimum distance at least `d ≥ 1` can be modified one coordinate at a time to obtain a code of
   the same cardinality and exact minimum distance `d`
   (`Coding.exists_code_card_eq_hammingMinDist_eq_of_le`).
5. **Elementary repetition and full-space codes**: `Coding.repetitionFinset` has cardinality
   `|α|` (when `ι` is nonempty) and minimum distance `|ι|` (when `α` is nontrivial), while the
   full ambient code `(Finset.univ : Finset (ι → α))` has minimum distance `1`
   (`Coding.hammingMinDist_finsetUniv`).

## Main declarations

* `Set.hammingMinDist_image_comp_of_injective`, `Finset.card_image_comp_of_injective`,
  `Coding.exists_code_alphabetExtension`, `Coding.exists_code_alphabetExtension_fin`.
* `Coding.alphabetRestrictFiber`, `Coding.alphabetRestrictFiber_def`,
  `Coding.mem_alphabetRestrictFiber_iff`, `Coding.exists_mem_alphabetRestrictFiber_iff`,
  `Coding.sum_card_alphabetRestrictFiber`, `Coding.exists_code_alphabetRestriction`,
  `Coding.exists_code_alphabetRestriction_of_nontrivial`.
* `Coding.alphabetMulLiftLeft`, `Coding.alphabetMulLiftLeft_def`,
  `Coding.alphabetMulLiftLeft_zero`, `Coding.alphabetMulLiftRight`,
  `Coding.alphabetMulLiftRight_def`, `Coding.alphabetMulLiftRight_zero`,
  `Coding.alphabetMulWord`, `Coding.alphabetMulWord_def`, `Coding.alphabetMulWord_apply`,
  `Coding.alphabetMulWord_zero`, `Coding.alphabetMulCode`, `Coding.alphabetMulCode_def`,
  `Coding.mem_alphabetMulCode_iff`,
  `Coding.alphabetMulWord_eq_iff`, `Coding.alphabetMulWord_injective`,
  `Coding.card_alphabetMulCode`, `Coding.hammingDist_alphabetMulWord_left_le`,
  `Coding.hammingDist_alphabetMulWord_right_le`, `Coding.hammingDist_alphabetMulWord_eq_left`,
  `Coding.hammingDist_alphabetMulWord_eq_right`, `Coding.le_hammingDist_alphabetMulWord_of_ne`,
  `Coding.hammingMinDist_alphabetMulCode`.
* `Coding.exists_code_card_eq_hammingMinDist_eq_of_le`.
* `Coding.repetitionFinset`, `Coding.repetitionFinset_def`, `Coding.mem_repetitionFinset_iff`,
  `Coding.card_repetitionFinset`, `Coding.hammingMinDist_repetitionFinset`,
  `Coding.hammingMinDist_finsetUniv`.

## References

* Shu Liu, Liming Ma, Ting-Yi Wu, Chaoping Xing, *A new construction of nonlinear codes via
  algebraic function fields*, arXiv:2208.14569 (2022) (source licensed under CC BY 4.0).
-/

public section

/-! ### Alphabet extension -/

namespace Set

/-- Postcomposing every codeword in `C` with an injective symbol map `f : α → β` preserves the
minimum Hamming distance of `C`. -/
theorem hammingMinDist_image_comp_of_injective
    {ι α β : Type*} [Fintype ι] [DecidableEq α] [DecidableEq β]
    (C : Set (ι → α)) {f : α → β} (hf : Function.Injective f) :
    ((fun c : ι → α ↦ f ∘ c) '' C).hammingMinDist = C.hammingMinDist := by
  refine Set.hammingMinDist_image (fun c : ι → α ↦ f ∘ c) fun x _ y _ _ ↦ ?_
  exact hammingDist_comp (fun _ ↦ f) (fun _ ↦ hf)

end Set

namespace Finset

/-- Postcomposing a finite code `C : Finset (ι → α)` coordinatewise with an injective map
`f : α → β` preserves code cardinality. -/
theorem card_image_comp_of_injective
    {ι α β : Type*} [Fintype ι] [DecidableEq β]
    (C : Finset (ι → α)) {f : α → β} (hf : Function.Injective f) :
    (C.image fun x i ↦ f (x i)).card = C.card := by
  refine Finset.card_image_of_injective C fun x y hxy ↦ ?_
  exact funext fun i ↦ hf (congrFun hxy i)

end Finset

namespace Coding

section AlphabetExtension

/-- **Alphabet extension**: if `Fintype.card α ≤ Fintype.card β`, every code `C : Finset (ι → α)`
embeds into `ι → β` with the same cardinality and the same minimum Hamming distance. -/
theorem exists_code_alphabetExtension
    {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (hcard : Fintype.card α ≤ Fintype.card β) (C : Finset (ι → α)) :
    ∃ C' : Finset (ι → β),
      C'.card = C.card ∧
        (C' : Set (ι → β)).hammingMinDist = (C : Set (ι → α)).hammingMinDist := by
  let f : α → β := (Fintype.equivFin β).symm ∘ Fin.castLE hcard ∘ Fintype.equivFin α
  have hf : Function.Injective f :=
    (Fintype.equivFin β).symm.injective.comp
      ((Fin.castLE_injective hcard).comp (Fintype.equivFin α).injective)
  refine ⟨C.image fun x i ↦ f (x i), Finset.card_image_comp_of_injective C hf, ?_⟩
  rw [Finset.coe_image]
  exact Set.hammingMinDist_image_comp_of_injective (C : Set (ι → α)) hf

/-- Alphabet extension specialized to canonical finite types `Fin n → Fin r` and `Fin n → Fin s`
with `r ≤ s`. -/
theorem exists_code_alphabetExtension_fin
    (n : ℕ) {r s : ℕ} (hrs : r ≤ s) (C : Finset (Fin n → Fin r)) :
    ∃ C' : Finset (Fin n → Fin s),
      C'.card = C.card ∧
        (C' : Set (Fin n → Fin s)).hammingMinDist =
          (C : Set (Fin n → Fin r)).hammingMinDist := by
  refine ⟨C.image fun x i ↦ Fin.castLE hrs (x i),
    Finset.card_image_comp_of_injective C (Fin.castLE_injective hrs), ?_⟩
  rw [Finset.coe_image]
  exact Set.hammingMinDist_image_comp_of_injective (C : Set (Fin n → Fin r))
    (Fin.castLE_injective hrs)

end AlphabetExtension

/-! ### Alphabet restriction -/

section AlphabetRestriction

/-- The alphabet restriction fiber of `C : Finset (ι → ZMod s)` at shift `v : ι → ZMod s` along
an embedding `f : α ↪ ZMod s`, consisting of all `y : ι → α` such that `(fun i ↦ f (y i) + v i)`
belongs to `C` (equivalently, all `x ∈ C` with `∀ i, x i - v i ∈ Set.range f`, pulled back along
`f`). -/
def alphabetRestrictFiber {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] {s : ℕ}
    (f : α ↪ ZMod s) (C : Finset (ι → ZMod s)) (v : ι → ZMod s) : Finset (ι → α) :=
  Finset.univ.filter fun y : ι → α ↦ (fun i ↦ f (y i) + v i) ∈ C

/-- Definitional expansion of `Coding.alphabetRestrictFiber`. -/
theorem alphabetRestrictFiber_def {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] {s : ℕ}
    (f : α ↪ ZMod s) (C : Finset (ι → ZMod s)) (v : ι → ZMod s) :
    alphabetRestrictFiber f C v =
      Finset.univ.filter fun y : ι → α ↦ (fun i ↦ f (y i) + v i) ∈ C := by
  rfl

/-- Membership characterization for `Coding.alphabetRestrictFiber`. -/
@[simp, grind =]
theorem mem_alphabetRestrictFiber_iff
    {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] {s : ℕ}
    (f : α ↪ ZMod s) (C : Finset (ι → ZMod s)) (v : ι → ZMod s) (y : ι → α) :
    y ∈ alphabetRestrictFiber f C v ↔ (fun i ↦ f (y i) + v i) ∈ C := by
  simp [alphabetRestrictFiber_def]

/-- Characterization of the image of `alphabetRestrictFiber f C v` in `C`: a word `x : ι → ZMod s`
lifts to `alphabetRestrictFiber f C v` if and only if `x ∈ C` and `x i - v i ∈ Set.range f` at
every coordinate `i`. -/
theorem exists_mem_alphabetRestrictFiber_iff
    {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] {s : ℕ}
    (f : α ↪ ZMod s) (C : Finset (ι → ZMod s)) (v : ι → ZMod s) (x : ι → ZMod s) :
    (∃ y ∈ alphabetRestrictFiber f C v, (fun i ↦ f (y i) + v i) = x) ↔
      x ∈ C ∧ ∀ i, x i - v i ∈ Set.range f := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(mem_alphabetRestrictFiber_iff f C v y).mp hy, fun i ↦ ?_⟩
    exact ⟨y i, by simp⟩
  · rintro ⟨hxC, hrange⟩
    choose y hy using hrange
    refine ⟨y, (mem_alphabetRestrictFiber_iff f C v y).mpr ?_, ?_⟩
    · have hxy : (fun i ↦ f (y i) + v i) = x := funext fun i ↦ by rw [hy i, sub_add_cancel]
      rwa [hxy]
    · exact funext fun i ↦ by rw [hy i, sub_add_cancel]

/-- **Averaging identity for alphabet restriction**: summing `(alphabetRestrictFiber f C v).card`
over all shifts `v : ι → ZMod s` yields `C.card * Fintype.card α ^ Fintype.card ι`. -/
theorem sum_card_alphabetRestrictFiber
    {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] {s : ℕ} [NeZero s]
    (f : α ↪ ZMod s) (C : Finset (ι → ZMod s)) :
    ∑ v : ι → ZMod s, (alphabetRestrictFiber f C v).card =
      C.card * Fintype.card α ^ Fintype.card ι := by
  simp_rw [alphabetRestrictFiber_def, Finset.card_filter]
  rw [Finset.sum_comm]
  have hfiber : ∀ y : ι → α,
      (∑ v : ι → ZMod s, if (fun i ↦ f (y i) + v i) ∈ C then 1 else 0) = C.card := by
    intro y
    let e : (ι → ZMod s) ≃ (ι → ZMod s) := Equiv.addLeft fun i ↦ f (y i)
    have hsum :
        (∑ v : ι → ZMod s, if e v ∈ C then 1 else 0) =
          ∑ x : ι → ZMod s, if x ∈ C then 1 else 0 :=
      Fintype.sum_equiv e _ _ fun _ ↦ rfl
    have hcard : (∑ x : ι → ZMod s, if x ∈ C then 1 else 0) = C.card := by
      rw [← Finset.card_filter]
      congr 1
      ext x
      simp
    exact hsum.trans hcard
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, Fintype.card_fun, smul_eq_mul, mul_comm]

/-- **Alphabet restriction**: given `1 < Fintype.card α ≤ s`, an embedding
`f : α ↪ ZMod s`, and a code `C : Finset (ι → ZMod s)` with pairwise distinct distances at least
`d`, there exists a shift fiber `C' : Finset (ι → α)` and `d' ≥ d` satisfying both the
integer and real averaging bounds, pairwise distance lower bound `d'`, and exact minimum distance
`d'` whenever `C'` is nontrivial. -/
theorem exists_code_alphabetRestriction
    {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α] {s : ℕ}
    (hα : 1 < Fintype.card α) (hs : Fintype.card α ≤ s)
    (f : α ↪ ZMod s) (C : Finset (ι → ZMod s)) (d : ℕ)
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) :
    ∃ C' : Finset (ι → α), ∃ d' : ℕ,
      d ≤ d' ∧
      C.card * Fintype.card α ^ Fintype.card ι ≤ C'.card * s ^ Fintype.card ι ∧
      (C.card : ℝ) * ((Fintype.card α : ℝ) / s) ^ Fintype.card ι ≤ (C'.card : ℝ) ∧
      (∀ x ∈ C', ∀ y ∈ C', x ≠ y → d' ≤ hammingDist x y) ∧
      ((C' : Set (ι → α)).Nontrivial → d' = (C' : Set (ι → α)).hammingMinDist) := by
  classical
  have hs_pos : 0 < s := lt_of_lt_of_le (Nat.zero_lt_one.trans hα) hs
  have hne_s : NeZero s := ⟨Nat.ne_of_gt hs_pos⟩
  obtain ⟨v₀, -, hv₀⟩ := Finset.exists_max_image (Finset.univ : Finset (ι → ZMod s))
    (fun v ↦ (alphabetRestrictFiber f C v).card) Finset.univ_nonempty
  let C' : Finset (ι → α) := alphabetRestrictFiber f C v₀
  have hmul : C.card * Fintype.card α ^ Fintype.card ι ≤ C'.card * s ^ Fintype.card ι := by
    calc C.card * Fintype.card α ^ Fintype.card ι
        = ∑ v : ι → ZMod s, (alphabetRestrictFiber f C v).card :=
          (sum_card_alphabetRestrictFiber f C).symm
      _ ≤ ∑ _v : ι → ZMod s, C'.card := Finset.sum_le_sum fun v _ ↦ hv₀ v (Finset.mem_univ v)
      _ = C'.card * s ^ Fintype.card ι := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card s, smul_eq_mul,
            mul_comm]
  have hreal : (C.card : ℝ) * ((Fintype.card α : ℝ) / s) ^ Fintype.card ι ≤ (C'.card : ℝ) := by
    have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr hs_pos
    have hpow : (0 : ℝ) < (s : ℝ) ^ Fintype.card ι := pow_pos hsR _
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ hpow]
    exact_mod_cast hmul
  have hd_C' : ∀ x ∈ C', ∀ y ∈ C', x ≠ y → d ≤ hammingDist x y := by
    intro x hx y hy hxy
    have hx' : (fun i ↦ f (x i) + v₀ i) ∈ C := (mem_alphabetRestrictFiber_iff f C v₀ x).mp hx
    have hy' : (fun i ↦ f (y i) + v₀ i) ∈ C := (mem_alphabetRestrictFiber_iff f C v₀ y).mp hy
    have hinj : ∀ i, Function.Injective (fun a : α ↦ f a + v₀ i) := fun i a b hab ↦
      f.injective (add_right_cancel hab)
    have hne : (fun i ↦ f (x i) + v₀ i) ≠ fun i ↦ f (y i) + v₀ i := fun h ↦
      hxy (funext fun i ↦ hinj i (congrFun h i))
    have hdist : hammingDist (fun i ↦ f (x i) + v₀ i) (fun i ↦ f (y i) + v₀ i) =
        hammingDist x y :=
      hammingDist_comp (fun i a ↦ f a + v₀ i) hinj
    exact hdist ▸ hd _ hx' _ hy' hne
  let d' : ℕ := if (C' : Set (ι → α)).Nontrivial then (C' : Set (ι → α)).hammingMinDist else d
  refine ⟨C', d', ?_, hmul, hreal, ?_, ?_⟩
  · by_cases hnt : (C' : Set (ι → α)).Nontrivial
    · simp only [d', hnt, ↓reduceIte]
      exact (Set.le_hammingMinDist_iff hnt).mpr hd_C'
    · simp [d', hnt]
  · intro x hx y hy hxy
    have hnt : (C' : Set (ι → α)).Nontrivial := ⟨x, hx, y, hy, hxy⟩
    simp only [d', hnt, ↓reduceIte]
    exact Set.hammingMinDist_le hx hy hxy
  · intro hnt
    simp [d', hnt]

/-- Alphabet restriction starting directly from a nontrivial code `C : Finset (ι → ZMod s)` and
its minimum Hamming distance `(C : Set (ι → ZMod s)).hammingMinDist`. -/
theorem exists_code_alphabetRestriction_of_nontrivial
    {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α] {s : ℕ}
    (hα : 1 < Fintype.card α) (hs : Fintype.card α ≤ s)
    (f : α ↪ ZMod s) (C : Finset (ι → ZMod s))
    (hC : (C : Set (ι → ZMod s)).Nontrivial) :
    ∃ C' : Finset (ι → α), ∃ d' : ℕ,
      1 ≤ d' ∧
      (C : Set (ι → ZMod s)).hammingMinDist ≤ d' ∧
      C.card * Fintype.card α ^ Fintype.card ι ≤ C'.card * s ^ Fintype.card ι ∧
      (C.card : ℝ) * ((Fintype.card α : ℝ) / s) ^ Fintype.card ι ≤ (C'.card : ℝ) ∧
      (∀ x ∈ C', ∀ y ∈ C', x ≠ y → d' ≤ hammingDist x y) ∧
      ((C' : Set (ι → α)).Nontrivial → d' = (C' : Set (ι → α)).hammingMinDist) := by
  have hd_pos : 1 ≤ (C : Set (ι → ZMod s)).hammingMinDist := Set.hammingMinDist_pos_iff.mpr hC
  obtain ⟨C', d', hd_le, hmul, hreal, hdist, hnt⟩ :=
    exists_code_alphabetRestriction hα hs f C (C : Set (ι → ZMod s)).hammingMinDist
      fun _ hx _ hy hne ↦ Set.hammingMinDist_le hx hy hne
  exact ⟨C', d', hd_pos.trans hd_le, hd_le, hmul, hreal, hdist, hnt⟩

end AlphabetRestriction

/-! ### Alphabet multiplication -/

section AlphabetMultiplication

/-- Left symbol lift `ZMod r → ZMod (r * s)` sending `a` to `(a.val : ZMod (r * s))`. -/
def alphabetMulLiftLeft (r s : ℕ) (a : ZMod r) : ZMod (r * s) :=
  (a.val : ZMod (r * s))

/-- Definitional expansion of `Coding.alphabetMulLiftLeft`. -/
theorem alphabetMulLiftLeft_def (r s : ℕ) (a : ZMod r) :
    alphabetMulLiftLeft r s a = (a.val : ZMod (r * s)) := by
  rfl

/-- `alphabetMulLiftLeft r s` maps `0` to `0`. -/
@[simp]
theorem alphabetMulLiftLeft_zero (r s : ℕ) : alphabetMulLiftLeft r s 0 = 0 := by
  simp [alphabetMulLiftLeft_def]

/-- Right symbol lift `ZMod s → ZMod (r * s)` sending `b` to `(b.val : ZMod (r * s))`. -/
def alphabetMulLiftRight (r s : ℕ) (b : ZMod s) : ZMod (r * s) :=
  (b.val : ZMod (r * s))

/-- Definitional expansion of `Coding.alphabetMulLiftRight`. -/
theorem alphabetMulLiftRight_def (r s : ℕ) (b : ZMod s) :
    alphabetMulLiftRight r s b = (b.val : ZMod (r * s)) := by
  rfl

/-- `alphabetMulLiftRight r s` maps `0` to `0`. -/
@[simp]
theorem alphabetMulLiftRight_zero (r s : ℕ) : alphabetMulLiftRight r s 0 = 0 := by
  simp [alphabetMulLiftRight_def]

/-- Coordinatewise mixed-radix combination of `u : ι → ZMod r` and `v : ι → ZMod s` into
`ι → ZMod (r * s)`. -/
def alphabetMulWord {ι : Type*} (r s : ℕ) (u : ι → ZMod r) (v : ι → ZMod s) :
    ι → ZMod (r * s) :=
  fun i ↦ alphabetMulLiftLeft r s (u i) + (r : ZMod (r * s)) * alphabetMulLiftRight r s (v i)

/-- Definitional expansion of `Coding.alphabetMulWord`. -/
theorem alphabetMulWord_def {ι : Type*} (r s : ℕ) (u : ι → ZMod r) (v : ι → ZMod s) :
    alphabetMulWord r s u v =
      fun i ↦
        alphabetMulLiftLeft r s (u i) + (r : ZMod (r * s)) * alphabetMulLiftRight r s (v i) := by
  rfl

/-- Coordinate evaluation of `Coding.alphabetMulWord`. -/
@[simp, grind =]
theorem alphabetMulWord_apply {ι : Type*} (r s : ℕ) (u : ι → ZMod r) (v : ι → ZMod s) (i : ι) :
    alphabetMulWord r s u v i =
      alphabetMulLiftLeft r s (u i) + (r : ZMod (r * s)) * alphabetMulLiftRight r s (v i) := by
  rfl

/-- Combining two zero words yields the zero word. -/
theorem alphabetMulWord_zero {ι : Type*} (r s : ℕ) :
    alphabetMulWord r s (0 : ι → ZMod r) (0 : ι → ZMod s) = 0 := by
  ext i
  simp

/-- Product code `alphabetMulCode r s C₁ C₂ : Finset (ι → ZMod (r * s))` formed from all pairs
`(u, v) ∈ C₁ ×ˢ C₂` via `alphabetMulWord`. -/
def alphabetMulCode {ι : Type*} [Fintype ι] (r s : ℕ)
    (C₁ : Finset (ι → ZMod r)) (C₂ : Finset (ι → ZMod s)) : Finset (ι → ZMod (r * s)) :=
  (C₁ ×ˢ C₂).image fun uv ↦ alphabetMulWord r s uv.1 uv.2

/-- Definitional expansion of `Coding.alphabetMulCode`. -/
theorem alphabetMulCode_def {ι : Type*} [Fintype ι] (r s : ℕ)
    (C₁ : Finset (ι → ZMod r)) (C₂ : Finset (ι → ZMod s)) :
    alphabetMulCode r s C₁ C₂ = (C₁ ×ˢ C₂).image fun uv ↦ alphabetMulWord r s uv.1 uv.2 := by
  rfl

/-- Membership characterization for `Coding.alphabetMulCode`. -/
theorem mem_alphabetMulCode_iff {ι : Type*} [Fintype ι] (r s : ℕ)
    (C₁ : Finset (ι → ZMod r)) (C₂ : Finset (ι → ZMod s)) (w : ι → ZMod (r * s)) :
    w ∈ alphabetMulCode r s C₁ C₂ ↔
      ∃ u ∈ C₁, ∃ v ∈ C₂, alphabetMulWord r s u v = w := by
  simp [alphabetMulCode_def, and_assoc]

private lemma mul_add_val_lt {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (a : ZMod r) (b : ZMod s) :
    a.val + r * b.val < r * s := by
  have hne_r : NeZero r := ⟨Nat.ne_of_gt hr⟩
  have hne_s : NeZero s := ⟨Nat.ne_of_gt hs⟩
  calc a.val + r * b.val
      < r + r * b.val := Nat.add_lt_add_right (ZMod.val_lt a) _
    _ = r * (b.val + 1) := by ring
    _ ≤ r * s := Nat.mul_le_mul_left r (ZMod.val_lt b)

private lemma eq_of_alphabetMul_coord_eq {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    {a₁ a₂ : ZMod r} {b₁ b₂ : ZMod s}
    (h : alphabetMulLiftLeft r s a₁ + (r : ZMod (r * s)) * alphabetMulLiftRight r s b₁ =
      alphabetMulLiftLeft r s a₂ + (r : ZMod (r * s)) * alphabetMulLiftRight r s b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hne_r : NeZero r := ⟨Nat.ne_of_gt hr⟩
  have hne_s : NeZero s := ⟨Nat.ne_of_gt hs⟩
  have hcast : ∀ (a : ZMod r) (b : ZMod s),
      (alphabetMulLiftLeft r s a + (r : ZMod (r * s)) * alphabetMulLiftRight r s b).val =
        a.val + r * b.val := by
    intro a b
    rw [alphabetMulLiftLeft_def, alphabetMulLiftRight_def]
    have hnat : (a.val : ZMod (r * s)) + (r : ZMod (r * s)) * (b.val : ZMod (r * s)) =
        ((a.val + r * b.val : ℕ) : ZMod (r * s)) := by push_cast; rfl
    rw [hnat, ZMod.val_natCast_of_lt (mul_add_val_lt hr hs a b)]
  have hval : a₁.val + r * b₁.val = a₂.val + r * b₂.val := by
    simpa only [hcast] using congrArg ZMod.val h
  have ha_val : a₁.val = a₂.val := by
    have hmod := congrArg (· % r) hval
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt a₁),
      Nat.mod_eq_of_lt (ZMod.val_lt a₂)] using hmod
  have hb_val : b₁.val = b₂.val := by
    have hmul : r * b₁.val = r * b₂.val := by omega
    exact Nat.eq_of_mul_eq_mul_left hr hmul
  exact ⟨ZMod.val_injective r ha_val, ZMod.val_injective s hb_val⟩

/-- Two combined words `alphabetMulWord r s u₁ v₁` and `alphabetMulWord r s u₂ v₂` (with
`0 < r` and `0 < s`) are equal if and only if both components coincide. -/
theorem alphabetMulWord_eq_iff {ι : Type*} {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (u₁ u₂ : ι → ZMod r) (v₁ v₂ : ι → ZMod s) :
    alphabetMulWord r s u₁ v₁ = alphabetMulWord r s u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ := by
  constructor
  · intro h
    have hcoord : ∀ i, u₁ i = u₂ i ∧ v₁ i = v₂ i := fun i ↦
      eq_of_alphabetMul_coord_eq hr hs (congrFun h i)
    exact ⟨funext fun i ↦ (hcoord i).1, funext fun i ↦ (hcoord i).2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Injectivity of `uv ↦ alphabetMulWord r s uv.1 uv.2` when `0 < r` and `0 < s`. -/
theorem alphabetMulWord_injective {ι : Type*} {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    Function.Injective fun uv : (ι → ZMod r) × (ι → ZMod s) ↦
      alphabetMulWord r s uv.1 uv.2 := by
  intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
  obtain ⟨hu, hv⟩ := (alphabetMulWord_eq_iff hr hs u₁ u₂ v₁ v₂).mp h
  exact Prod.ext hu hv

/-- Cardinality of `alphabetMulCode r s C₁ C₂` equals `C₁.card * C₂.card` when `0 < r` and
`0 < s`. -/
theorem card_alphabetMulCode {ι : Type*} [Fintype ι] {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (C₁ : Finset (ι → ZMod r)) (C₂ : Finset (ι → ZMod s)) :
    (alphabetMulCode r s C₁ C₂).card = C₁.card * C₂.card := by
  rw [alphabetMulCode_def, Finset.card_image_of_injective _ (alphabetMulWord_injective hr hs),
    Finset.card_product]

/-- Left distance monotonicity for `alphabetMulWord` when `0 < r` and `0 < s`. -/
theorem hammingDist_alphabetMulWord_left_le {ι : Type*} [Fintype ι] {r s : ℕ}
    (hr : 0 < r) (hs : 0 < s)
    (u₁ u₂ : ι → ZMod r) (v₁ v₂ : ι → ZMod s) :
    hammingDist u₁ u₂ ≤ hammingDist (alphabetMulWord r s u₁ v₁) (alphabetMulWord r s u₂ v₂) := by
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  intro heq
  exact hi (eq_of_alphabetMul_coord_eq hr hs heq).1

/-- Right distance monotonicity for `alphabetMulWord` when `0 < r` and `0 < s`. -/
theorem hammingDist_alphabetMulWord_right_le {ι : Type*} [Fintype ι] {r s : ℕ}
    (hr : 0 < r) (hs : 0 < s)
    (u₁ u₂ : ι → ZMod r) (v₁ v₂ : ι → ZMod s) :
    hammingDist v₁ v₂ ≤ hammingDist (alphabetMulWord r s u₁ v₁) (alphabetMulWord r s u₂ v₂) := by
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  intro heq
  exact hi (eq_of_alphabetMul_coord_eq hr hs heq).2

/-- Fixing the right word makes `alphabetMulWord r s · v` an isometry for Hamming distance. -/
theorem hammingDist_alphabetMulWord_eq_left {ι : Type*} [Fintype ι] {r s : ℕ}
    (hr : 0 < r) (hs : 0 < s)
    (u₁ u₂ : ι → ZMod r) (v : ι → ZMod s) :
    hammingDist (alphabetMulWord r s u₁ v) (alphabetMulWord r s u₂ v) = hammingDist u₁ u₂ := by
  refine le_antisymm ?_ (hammingDist_alphabetMulWord_left_le hr hs u₁ u₂ v v)
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  intro hu
  apply hi
  simp [hu]

/-- Fixing the left word makes `alphabetMulWord r s u ·` an isometry for Hamming distance. -/
theorem hammingDist_alphabetMulWord_eq_right {ι : Type*} [Fintype ι] {r s : ℕ}
    (hr : 0 < r) (hs : 0 < s)
    (u : ι → ZMod r) (v₁ v₂ : ι → ZMod s) :
    hammingDist (alphabetMulWord r s u v₁) (alphabetMulWord r s u v₂) = hammingDist v₁ v₂ := by
  refine le_antisymm ?_ (hammingDist_alphabetMulWord_right_le hr hs u u v₁ v₂)
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  intro hv
  apply hi
  simp [hv]

/-- Pairwise Hamming distance lower bound for distinct `alphabetMulWord`s: if distinct `u₁, u₂`
have distance at least `d₁` and distinct `v₁, v₂` have distance at least `d₂`, then distinct
combined words have distance at least `min d₁ d₂`. -/
theorem le_hammingDist_alphabetMulWord_of_ne {ι : Type*} [Fintype ι] {r s : ℕ}
    (hr : 0 < r) (hs : 0 < s) {d₁ d₂ : ℕ}
    {u₁ u₂ : ι → ZMod r} {v₁ v₂ : ι → ZMod s}
    (h₁ : u₁ ≠ u₂ → d₁ ≤ hammingDist u₁ u₂)
    (h₂ : v₁ ≠ v₂ → d₂ ≤ hammingDist v₁ v₂)
    (hne : alphabetMulWord r s u₁ v₁ ≠ alphabetMulWord r s u₂ v₂) :
    min d₁ d₂ ≤ hammingDist (alphabetMulWord r s u₁ v₁) (alphabetMulWord r s u₂ v₂) := by
  have huv : u₁ ≠ u₂ ∨ v₁ ≠ v₂ := by
    by_contra hcon
    push Not at hcon
    exact hne ((alphabetMulWord_eq_iff hr hs u₁ u₂ v₁ v₂).mpr hcon)
  rcases huv with hu | hv
  · exact (min_le_left d₁ d₂).trans
      ((h₁ hu).trans (hammingDist_alphabetMulWord_left_le hr hs u₁ u₂ v₁ v₂))
  · exact (min_le_right d₁ d₂).trans
      ((h₂ hv).trans (hammingDist_alphabetMulWord_right_le hr hs u₁ u₂ v₁ v₂))

/-- **Alphabet multiplication minimum distance**: when `0 < r`, `0 < s`, and both `C₁` and `C₂`
are nontrivial, `alphabetMulCode r s C₁ C₂` has minimum Hamming distance
`min (C₁ : Set (ι → ZMod r)).hammingMinDist (C₂ : Set (ι → ZMod s)).hammingMinDist`. -/
theorem hammingMinDist_alphabetMulCode {ι : Type*} [Fintype ι] {r s : ℕ}
    (hr : 0 < r) (hs : 0 < s)
    {C₁ : Finset (ι → ZMod r)} {C₂ : Finset (ι → ZMod s)}
    (hC₁ : (C₁ : Set (ι → ZMod r)).Nontrivial)
    (hC₂ : (C₂ : Set (ι → ZMod s)).Nontrivial) :
    (alphabetMulCode r s C₁ C₂ : Set (ι → ZMod (r * s))).hammingMinDist =
      min (C₁ : Set (ι → ZMod r)).hammingMinDist
        (C₂ : Set (ι → ZMod s)).hammingMinDist := by
  obtain ⟨u₁, hu₁, u₂, hu₂, hu_ne, hu_dist⟩ := Set.exists_hammingDist_eq_hammingMinDist hC₁
  obtain ⟨v₁, hv₁, v₂, hv₂, hv_ne, hv_dist⟩ := Set.exists_hammingDist_eq_hammingMinDist hC₂
  have hmem_u₁v₁ :
      alphabetMulWord r s u₁ v₁ ∈ (alphabetMulCode r s C₁ C₂ : Set (ι → ZMod (r * s))) :=
    (mem_alphabetMulCode_iff r s C₁ C₂ _).mpr ⟨u₁, hu₁, v₁, hv₁, rfl⟩
  have hmem_u₂v₁ :
      alphabetMulWord r s u₂ v₁ ∈ (alphabetMulCode r s C₁ C₂ : Set (ι → ZMod (r * s))) :=
    (mem_alphabetMulCode_iff r s C₁ C₂ _).mpr ⟨u₂, hu₂, v₁, hv₁, rfl⟩
  have hmem_u₁v₂ :
      alphabetMulWord r s u₁ v₂ ∈ (alphabetMulCode r s C₁ C₂ : Set (ι → ZMod (r * s))) :=
    (mem_alphabetMulCode_iff r s C₁ C₂ _).mpr ⟨u₁, hu₁, v₂, hv₂, rfl⟩
  have hne_left : alphabetMulWord r s u₁ v₁ ≠ alphabetMulWord r s u₂ v₁ := fun h ↦
    hu_ne ((alphabetMulWord_eq_iff hr hs u₁ u₂ v₁ v₁).mp h).1
  have hne_right : alphabetMulWord r s u₁ v₁ ≠ alphabetMulWord r s u₁ v₂ := fun h ↦
    hv_ne ((alphabetMulWord_eq_iff hr hs u₁ u₁ v₁ v₂).mp h).2
  have hnt : (alphabetMulCode r s C₁ C₂ : Set (ι → ZMod (r * s))).Nontrivial :=
    ⟨_, hmem_u₁v₁, _, hmem_u₂v₁, hne_left⟩
  apply le_antisymm
  · refine le_min ?_ ?_
    · rw [← hu_dist, ← hammingDist_alphabetMulWord_eq_left hr hs u₁ u₂ v₁]
      exact Set.hammingMinDist_le hmem_u₁v₁ hmem_u₂v₁ hne_left
    · rw [← hv_dist, ← hammingDist_alphabetMulWord_eq_right hr hs u₁ v₁ v₂]
      exact Set.hammingMinDist_le hmem_u₁v₁ hmem_u₁v₂ hne_right
  · refine (Set.le_hammingMinDist_iff hnt).mpr ?_
    rintro w₁ hw₁ w₂ hw₂ hwne
    obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := (mem_alphabetMulCode_iff r s C₁ C₂ _).mp hw₁
    obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := (mem_alphabetMulCode_iff r s C₁ C₂ _).mp hw₂
    exact le_hammingDist_alphabetMulWord_of_ne hr hs
      (fun h ↦ Set.hammingMinDist_le ha₁ ha₂ h)
      (fun h ↦ Set.hammingMinDist_le hb₁ hb₂ h) hwne

end AlphabetMultiplication

/-! ### Nonlinear distance reduction -/

section DistanceReduction

private lemma hammingDist_self_update {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (x : ι → α) {i₀ : ι} {b : α} (hb : x i₀ ≠ b) :
    hammingDist x (Function.update x i₀ b) = 1 := by
  have hfilter : (Finset.univ.filter fun j : ι ↦ x j ≠ Function.update x i₀ b j) = {i₀} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hj : j = i₀
    · subst hj
      simp [hb]
    · simp [hj]
  rw [hammingDist, hfilter, Finset.card_singleton]

private lemma hammingDist_update_eq_sub_one
    {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    {x y : ι → α} {i₀ : ι} (hxy : x i₀ ≠ y i₀) :
    hammingDist (Function.update x i₀ (y i₀)) y = hammingDist x y - 1 := by
  let S : Finset ι := Finset.univ.filter fun j ↦ x j ≠ y j
  have hi₀ : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hxy⟩
  have hfilter : (Finset.univ.filter fun j : ι ↦ Function.update x i₀ (y i₀) j ≠ y j) =
      S.erase i₀ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, S]
    by_cases hj : j = i₀
    · subst hj
      simp
    · simp [hj]
  rw [hammingDist, hfilter, Finset.card_erase_of_mem hi₀]
  rfl

private lemma exists_code_card_eq_hammingMinDist_eq_of_sub_eq
    {ι α : Type*} [Fintype ι] [DecidableEq α] :
    ∀ k : ℕ, ∀ C : Finset (ι → α), 2 ≤ C.card → ∀ {d : ℕ}, 1 ≤ d →
      d ≤ (C : Set (ι → α)).hammingMinDist →
      (C : Set (ι → α)).hammingMinDist - d = k →
      ∃ C' : Finset (ι → α), C'.card = C.card ∧ (C' : Set (ι → α)).hammingMinDist = d
  | 0, C, _hC, d, _hd1, hd, hk => ⟨C, rfl, by omega⟩
  | k + 1, C, hC, d, hd1, hd, hk => by
    classical
    have hnt : (C : Set (ι → α)).Nontrivial :=
      Finset.one_lt_card_iff_nontrivial.mp (lt_of_lt_of_le (by omega) hC)
    obtain ⟨x, hx, y, hy, hxy, hdist⟩ := Set.exists_hammingDist_eq_hammingMinDist hnt
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hxy
    let x' : ι → α := Function.update x i₀ (y i₀)
    have hx'_one : hammingDist x x' = 1 := hammingDist_self_update x hi₀
    have hx'y : hammingDist x' y = (C : Set (ι → α)).hammingMinDist - 1 := by
      rw [← hdist]
      exact hammingDist_update_eq_sub_one hi₀
    have hsep : ∀ z ∈ C.erase x, (C : Set (ι → α)).hammingMinDist - 1 ≤ hammingDist x' z := by
      intro z hz
      have hzC : z ∈ C := Finset.mem_of_mem_erase hz
      have hzx : x ≠ z := (Finset.mem_erase.mp hz).1.symm
      have hmin : (C : Set (ι → α)).hammingMinDist ≤ hammingDist x z :=
        Set.hammingMinDist_le hx hzC hzx
      have htri : hammingDist x z ≤ hammingDist x x' + hammingDist x' z :=
        hammingDist_triangle x x' z
      omega
    have hx'_notMem : x' ∉ C.erase x := by
      intro hx'mem
      have hle := hsep x' hx'mem
      rw [hammingDist_self] at hle
      omega
    let C₁ : Finset (ι → α) := insert x' (C.erase x)
    have hC₁_card : C₁.card = C.card := by
      rw [Finset.card_insert_of_notMem hx'_notMem, Finset.card_erase_add_one hx]
    have hy_erase : y ∈ C.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
    have hyC₁ : y ∈ C₁ := Finset.mem_insert_of_mem hy_erase
    have hx'C₁ : x' ∈ C₁ := Finset.mem_insert_self x' (C.erase x)
    have hx'y_ne : x' ≠ y := by
      intro heq
      rw [heq, hammingDist_self] at hx'y
      omega
    have hnt₁ : (C₁ : Set (ι → α)).Nontrivial := ⟨x', hx'C₁, y, hyC₁, hx'y_ne⟩
    have hmin₁ : (C₁ : Set (ι → α)).hammingMinDist = (C : Set (ι → α)).hammingMinDist - 1 := by
      apply le_antisymm
      · rw [← hx'y]
        exact Set.hammingMinDist_le hx'C₁ hyC₁ hx'y_ne
      · refine (Set.le_hammingMinDist_iff hnt₁).mpr ?_
        intro u hu v hv huv
        rcases Finset.mem_insert.mp hu with rfl | hu_er
        · rcases Finset.mem_insert.mp hv with rfl | hv_er
          · exact absurd rfl huv
          · exact hsep v hv_er
        · rcases Finset.mem_insert.mp hv with rfl | hv_er
          · rw [hammingDist_comm]
            exact hsep u hu_er
          · exact Nat.sub_le_of_le_add
              ((Set.hammingMinDist_le (Finset.mem_of_mem_erase hu_er)
                (Finset.mem_of_mem_erase hv_er) huv).trans (Nat.le_add_right _ _))
    have hd_le₁ : d ≤ (C₁ : Set (ι → α)).hammingMinDist := by omega
    have hk₁ : (C₁ : Set (ι → α)).hammingMinDist - d = k := by omega
    obtain ⟨C', hcard', hd'⟩ :=
      exists_code_card_eq_hammingMinDist_eq_of_sub_eq k C₁ (by omega) hd1 hd_le₁ hk₁
    exact ⟨C', hcard'.trans hC₁_card, hd'⟩

/-- **Nonlinear distance reduction**: every finite code `C : Finset (ι → α)` with `2 ≤ C.card`
and `1 ≤ d ≤ (C : Set (ι → α)).hammingMinDist` yields a code `C'` of the exact same cardinality
`C'.card = C.card` and exact minimum Hamming distance `d`. (Note that `2 ≤ C.card` already
forces `α` to be nontrivial, so no separate `[Fintype α]` or `2 ≤ Fintype.card α` hypothesis is
required.) -/
theorem exists_code_card_eq_hammingMinDist_eq_of_le
    {ι α : Type*} [Fintype ι] [DecidableEq α]
    {C : Finset (ι → α)} (hC : 2 ≤ C.card) {d : ℕ} (hd1 : 1 ≤ d)
    (hd : d ≤ (C : Set (ι → α)).hammingMinDist) :
    ∃ C' : Finset (ι → α), C'.card = C.card ∧ (C' : Set (ι → α)).hammingMinDist = d :=
  exists_code_card_eq_hammingMinDist_eq_of_sub_eq
    ((C : Set (ι → α)).hammingMinDist - d) C hC hd1 hd rfl

end DistanceReduction

/-! ### Elementary repetition and full-space codes -/

section ElementaryCodes

/-- The repetition code as a `Finset (ι → α)` over an arbitrary finite alphabet `α`, consisting of
all constant functions `Function.const ι a` for `a : α`. -/
def repetitionFinset (ι α : Type*) [Fintype ι] [Fintype α] [DecidableEq α] : Finset (ι → α) :=
  Finset.univ.image (Function.const ι)

/-- Definitional expansion of `Coding.repetitionFinset`. -/
theorem repetitionFinset_def (ι α : Type*) [Fintype ι] [Fintype α] [DecidableEq α] :
    repetitionFinset ι α = Finset.univ.image (Function.const ι) := by
  rfl

/-- Membership characterization for `Coding.repetitionFinset`. -/
theorem mem_repetitionFinset_iff {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {x : ι → α} :
    x ∈ repetitionFinset ι α ↔ ∃ a : α, Function.const ι a = x := by
  simp [repetitionFinset_def]

/-- Over a nonempty coordinate type `ι`, `repetitionFinset ι α` has cardinality `Fintype.card α`. -/
@[simp]
theorem card_repetitionFinset {ι α : Type*} [Fintype ι] [Nonempty ι] [Fintype α] [DecidableEq α] :
    (repetitionFinset ι α).card = Fintype.card α := by
  rw [repetitionFinset_def, Finset.card_image_of_injective _ (Function.const_injective (α := ι)),
    Finset.card_univ]

/-- Over a nontrivial finite alphabet `α`, `repetitionFinset ι α` has minimum Hamming distance
`Fintype.card ι` (including `0` when `ι` is empty). -/
@[simp]
theorem hammingMinDist_repetitionFinset {ι α : Type*}
    [Fintype ι] [Fintype α] [DecidableEq α] [Nontrivial α] :
    Set.hammingMinDist (repetitionFinset ι α : Set (ι → α)) = Fintype.card ι := by
  refine le_antisymm Set.hammingMinDist_le_card ?_
  cases isEmpty_or_nonempty ι with
  | inl hι => simp [Fintype.card_eq_zero]
  | inr hι =>
    obtain ⟨a, b, hab⟩ := exists_pair_ne α
    have hC : (repetitionFinset ι α : Set (ι → α)).Nontrivial :=
      ⟨Function.const ι a, mem_repetitionFinset_iff.mpr ⟨a, rfl⟩,
        Function.const ι b, mem_repetitionFinset_iff.mpr ⟨b, rfl⟩,
        (Function.const_injective (α := ι)).ne hab⟩
    refine (Set.le_hammingMinDist_iff hC).mpr ?_
    intro x hx y hy hxy
    obtain ⟨c, rfl⟩ := mem_repetitionFinset_iff.mp hx
    obtain ⟨d, rfl⟩ := mem_repetitionFinset_iff.mp hy
    have hcd : c ≠ d := fun h ↦ hxy (h ▸ rfl)
    simp [hammingDist, hcd]

/-- Over a nonempty finite coordinate type `ι` and nontrivial finite alphabet `α`, the full-space
code `(Finset.univ : Finset (ι → α))` has minimum Hamming distance `1`. -/
theorem hammingMinDist_finsetUniv {ι α : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Nonempty ι] [Nontrivial α] :
    Set.hammingMinDist ((Finset.univ : Finset (ι → α)) : Set (ι → α)) = 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let x : ι → α := Function.const ι a
  let y : ι → α := Function.update x i₀ b
  have hxy : x ≠ y := fun h ↦ hab (by simpa [x, y] using congrFun h i₀)
  have hx_mem : x ∈ ((Finset.univ : Finset (ι → α)) : Set (ι → α)) := by simp
  have hy_mem : y ∈ ((Finset.univ : Finset (ι → α)) : Set (ι → α)) := by simp
  have hpos : 0 < Set.hammingMinDist ((Finset.univ : Finset (ι → α)) : Set (ι → α)) :=
    Set.hammingMinDist_pos_iff.mpr ⟨x, hx_mem, y, hy_mem, hxy⟩
  have hdist : hammingDist x y = 1 := hammingDist_self_update x (by simpa [x] using hab)
  have hle : Set.hammingMinDist ((Finset.univ : Finset (ι → α)) : Set (ι → α)) ≤ 1 :=
    hdist ▸ Set.hammingMinDist_le hx_mem hy_mem hxy
  omega

end ElementaryCodes

end Coding
