module

public import PaperLib.Combinatorics.Words.Antipower.Basic
public import PaperLib.Combinatorics.Words.OverlapFree
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.BigOperators.Group.List.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Additive Powers, Additive Squares, and the Brown–Freedman Conjecture

This module develops additive powers and additive squares in finite words `List M` and
right-infinite words `ℕ → M` over an additive commutative monoid `M`, double arithmetic
progressions in strictly increasing sequences of positive integers, the ternary abelian-square
length bound, and the two equivalent forms of the Brown–Freedman conjecture, which is false
(see item 4).

1. **Additive powers and additive squares on finite words (`List`)**:
   `List.IsAdditivePower`, `List.IsAdditiveSquare`, `List.IsAdditiveCube`,
   `List.HasAdditivePowerFactor`, `List.HasAdditiveSquareFactor`, `List.AdditivePowerFree`,
   and `List.AdditiveSquareFree`, together with block-sum characterizations, `AddMonoidHom`
   pushforwards, ordinary-power implications, and factor closure.
2. **Ternary length-`8` abelian/additive-square theorem**:
   every `8`-letter word over a `3`-letter alphabet contains an abelian-square factor
   (`List.exists_perm_factor_of_length_eight_fin3`) and hence an additive-square factor over any
   `3`-element subset of any additive commutative monoid (`List.hasAdditiveSquareFactor_of_three`),
   together with a sharp length-`7` witness `[1, 2, 1, 3, 1, 2, 1]` over `{1, 2, 3}`.
3. **Additive powers on infinite words (`InfiniteWord`)**:
   `InfiniteWord.HasAdditivePower`, `InfiniteWord.HasAdditiveSquare`,
   `InfiniteWord.HasAdditiveCube`, and `InfiniteWord.AdditiveSquareFree`, characterized via
   contiguous slices, `Finset.range` sums, and finite prefixes `List.infPrefix`.
4. **Double arithmetic progressions and the Brown–Freedman conjecture (`Nat`)**:
   `Nat.HasDoubleArithProg`, `Nat.HasDoubleThreeAP`, exact difference/prefix-sum correspondence
   between additive `m`-powers in consecutive differences and double `(m + 1)`-term arithmetic
   progressions (`Nat.hasAdditivePower_diff_iff_hasDoubleArithProg`), the conjecture predicates
   `Nat.AdditiveSquareConjecture` and `Nat.BrownFreedmanConjecture` (Brown–Freedman 1987),
   their equivalence `Nat.additiveSquareConjecture_iff_brownFreedmanConjecture`, the unconditional
   `K = 1` base case, and non-bounded-gap sharpness witness `n ↦ 2 ^ (n + 1)`.
   Daniel Gabrić and Jeffrey Shallit constructed an infinite additive-square-free word on
   five integers ([arXiv:2611.24441v2](https://arxiv.org/abs/2611.24441v2)), disproving both
   equivalent conjectures. Chunqing Liu and Chuyu Liu give a construction on four positive
   integers and prove that three do not suffice.
   External Lean 4 verification:
   Four-integer construction and minimum alphabet size:
   <https://github.com/smilexiaoyu/four-integers-additive-square-free/tree/144d71e>.
   Full commit SHA: `144d71ea821b871700de7f1a595cbfeec4bdabb6`.

## Main declarations

- `List.IsAdditivePower`, `List.IsAdditiveSquare`, `List.IsAdditiveCube`,
  `List.HasAdditivePowerFactor`, `List.HasAdditiveSquareFactor`, `List.AdditivePowerFree`,
  `List.AdditiveSquareFree`.
- `List.exists_perm_factor_of_length_eight_fin3`, `List.hasAdditiveSquareFactor_of_three`,
  `List.additiveSquareFree_seven_witness`.
- `InfiniteWord.HasAdditivePower`, `InfiniteWord.HasAdditiveSquare`,
  `InfiniteWord.HasAdditiveCube`, `InfiniteWord.AdditiveSquareFree`,
  `InfiniteWord.hasAdditiveSquare_iff_exists_sum`,
  `InfiniteWord.hasAdditiveSquare_iff_exists_prefix`.
- `Nat.HasDoubleArithProg`, `Nat.HasDoubleThreeAP`, `Nat.hasDoubleThreeAP_iff_of_strictMono`,
  `Nat.hasAdditivePower_diff_iff_hasDoubleArithProg`,
  `Nat.hasAdditiveSquare_diff_iff_hasDoubleThreeAP`,
  `Nat.AdditiveSquareConjecture`, `Nat.BrownFreedmanConjecture`,
  `Nat.additiveSquareConjecture_iff_brownFreedmanConjecture`,
  `Nat.not_hasDoubleThreeAP_pow_two`.

## References

* Tom Brown, Veselin Jungić, Andrew Poelstra, *On Double 3-Term Arithmetic Progressions*,
  arXiv:1304.1829 (2013) (source licensed under CC-PDDC).
-/

public section

/-! ### 1. Additive Powers and Additive Squares on Finite Words -/

namespace List

section AdditivePower

variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]

/-- A finite word `w : List M` is an **additive `m`-power** if `1 ≤ m` and `w` decomposes into
`m` contiguous nonempty blocks of equal length `L ≥ 1` whose sums in `M` are all equal. -/
def IsAdditivePower (m : ℕ) (w : List M) : Prop :=
  1 ≤ m ∧ ∃ (L : ℕ) (s : M), 1 ≤ L ∧ w.length = m * L ∧
    ∀ i : Fin m, (PaperLib.List.wordBlock w L i).sum = s

/-- Definitional equality for `List.IsAdditivePower`. -/
theorem isAdditivePower_def (m : ℕ) (w : List M) :
    IsAdditivePower m w =
      (1 ≤ m ∧ ∃ (L : ℕ) (s : M), 1 ≤ L ∧ w.length = m * L ∧
        ∀ i : Fin m, (PaperLib.List.wordBlock w L i).sum = s) := by rfl

/-- Unfolding characterization of `List.IsAdditivePower`. -/
@[grind =] theorem isAdditivePower_iff {m : ℕ} {w : List M} :
    IsAdditivePower m w ↔
      1 ≤ m ∧ ∃ (L : ℕ) (s : M), 1 ≤ L ∧ w.length = m * L ∧
        ∀ i : Fin m, (PaperLib.List.wordBlock w L i).sum = s := by rfl

/-- An additive `m`-power satisfies `1 ≤ m`. -/
theorem IsAdditivePower.one_le {m : ℕ} {w : List M} (h : IsAdditivePower m w) : 1 ≤ m := h.1

/-- Every additive `m`-power has positive length. -/
theorem IsAdditivePower.length_pos {m : ℕ} {w : List M} (h : IsAdditivePower m w) :
    0 < w.length := by
  rcases h with ⟨hm, L, _, hL, hlen, _⟩
  rw [hlen]
  exact Nat.mul_pos hm hL

/-- Every additive `m`-power is nonempty. -/
theorem IsAdditivePower.ne_nil {m : ℕ} {w : List M} (h : IsAdditivePower m w) : w ≠ [] :=
  ne_nil_of_length_pos h.length_pos

/-- No word is an additive `0`-power. -/
@[simp] theorem isAdditivePower_zero_iff (w : List M) : ¬ IsAdditivePower 0 w := by
  intro h
  have := h.one_le
  omega

/-- The empty word is not an additive `m`-power for any `m`. -/
@[simp] theorem isAdditivePower_nil_iff (m : ℕ) : ¬ IsAdditivePower m ([] : List M) := by
  intro h
  exact h.ne_nil rfl

/-- Every nonempty word is trivially an additive `1`-power. -/
@[simp] theorem isAdditivePower_one_iff {w : List M} : IsAdditivePower 1 w ↔ w ≠ [] := by
  refine ⟨IsAdditivePower.ne_nil, fun hw ↦ ?_⟩
  refine ⟨le_rfl, w.length, w.sum, length_pos_of_ne_nil hw, (Nat.one_mul _).symm, fun i ↦ ?_⟩
  obtain rfl : i = 0 := Fin.ext (by omega)
  simp only [Fin.val_zero, PaperLib.List.wordBlock_zero_right, take_length]

/-- An additive `m`-power is equivalently the flattening of `m` nonempty equal-length blocks with
a common sum. -/
theorem isAdditivePower_iff_exists_ofFn {m : ℕ} {w : List M} :
    IsAdditivePower m w ↔
      1 ≤ m ∧ ∃ (L : ℕ) (s : M) (f : Fin m → List M),
        1 ≤ L ∧ (∀ i, (f i).length = L) ∧ (∀ i, (f i).sum = s) ∧ w = (ofFn f).flatten := by
  constructor
  · rintro ⟨hm, L, s, hL, hlen, hsum⟩
    refine ⟨hm, L, s, fun i ↦ PaperLib.List.wordBlock w L i, hL, fun i ↦ ?_, hsum,
      PaperLib.List.eq_flatten_ofFn_wordBlock hlen⟩
    refine PaperLib.List.length_wordBlock ?_
    rw [hlen]
    exact Nat.mul_le_mul_right L i.isLt
  · rintro ⟨hm, L, s, f, hL, hlen, hsum, rfl⟩
    refine ⟨hm, L, s, hL, PaperLib.List.length_flatten_ofFn_of_length_eq hlen, fun i ↦ ?_⟩
    rw [PaperLib.List.wordBlock_flatten_ofFn hlen i, hsum i]

/-- Additive monoid homomorphisms preserve additive `m`-powers. -/
theorem IsAdditivePower.map (φ : M →+ N) {m : ℕ} {w : List M} (h : IsAdditivePower m w) :
    IsAdditivePower m (w.map φ) := by
  rcases h with ⟨hm, L, s, hL, hlen, hsum⟩
  refine ⟨hm, L, φ s, hL, by simp [hlen], fun i ↦ ?_⟩
  rw [PaperLib.List.wordBlock_map, ← φ.map_list_sum, hsum i]

/-- Every nonempty `m`-power `u^m` (`1 ≤ m`) is an additive `m`-power. -/
theorem IsWordPower.isAdditivePower {m : ℕ} (hm : 1 ≤ m) {w : List M}
    (h : PaperLib.List.IsWordPower m w) (hw : w ≠ []) : IsAdditivePower m w := by
  obtain ⟨u, rfl⟩ := PaperLib.List.isWordPower_iff.mp h
  have hu : u ≠ [] := by
    rintro rfl
    exact hw (by simp)
  rw [isAdditivePower_iff_exists_ofFn]
  refine ⟨hm, u.length, u.sum, fun _ ↦ u, length_pos_of_ne_nil hu, fun _ ↦ rfl,
    fun _ ↦ rfl, ?_⟩
  have hrep : (ofFn fun _ : Fin m ↦ u) = replicate m u :=
    ext_getElem (by simp) fun _ _ _ ↦ by simp
  rw [hrep]

/-- A finite word `w : List M` is an **additive square** if it is an additive `2`-power. -/
def IsAdditiveSquare (w : List M) : Prop := IsAdditivePower 2 w

/-- Definitional equality for `List.IsAdditiveSquare`. -/
theorem isAdditiveSquare_def (w : List M) : IsAdditiveSquare w = IsAdditivePower 2 w := by rfl

/-- Unfolding characterization of `List.IsAdditiveSquare`. -/
@[simp, grind =] theorem isAdditiveSquare_iff {w : List M} :
    IsAdditiveSquare w ↔ IsAdditivePower 2 w := by rfl

/-- Append characterization of `List.IsAdditiveSquare`: `w = u ++ v` with `u ≠ []`,
`u.length = v.length`, and `u.sum = v.sum`. -/
theorem isAdditiveSquare_iff_exists_append {w : List M} :
    IsAdditiveSquare w ↔
      ∃ u v : List M, u ≠ [] ∧ u.length = v.length ∧ w = u ++ v ∧ u.sum = v.sum := by
  rw [isAdditiveSquare_iff, isAdditivePower_iff_exists_ofFn]
  constructor
  · rintro ⟨_, L, s, f, hL, hlen, hsum, rfl⟩
    refine ⟨f 0, f 1, ne_nil_of_length_pos (by rw [hlen 0]; omega), ?_, ?_, ?_⟩
    · rw [hlen 0, hlen 1]
    · simp only [ofFn_succ, ofFn_zero, flatten_cons, flatten_nil, append_nil]
      rfl
    · rw [hsum 0, hsum 1]
  · rintro ⟨u, v, hu, hlen, rfl, hsum⟩
    refine ⟨by omega, u.length, u.sum, Fin.cases u (fun _ ↦ v),
      length_pos_of_ne_nil hu, ?_, ?_, ?_⟩
    · refine Fin.cases rfl (fun i ↦ ?_)
      obtain rfl : i = 0 := Fin.ext (by omega)
      exact hlen.symm
    · refine Fin.cases rfl (fun i ↦ ?_)
      obtain rfl : i = 0 := Fin.ext (by omega)
      exact hsum.symm
    · simp only [ofFn_succ, ofFn_zero, flatten_cons, flatten_nil, append_nil]
      rfl

/-- Every ordinary square `u ++ u` (`u ≠ []`) is an additive square. -/
theorem IsWordSquare.isAdditiveSquare {w : List M} (h : IsWordSquare w) : IsAdditiveSquare w := by
  rcases h with ⟨u, hu, rfl⟩
  exact isAdditiveSquare_iff_exists_append.mpr ⟨u, u, hu, rfl, rfl, rfl⟩

/-- Every abelian square (`u.Perm v`, `u ≠ []`) is an additive square. -/
theorem isAdditiveSquare_of_perm {u v : List M} (hu : u ≠ []) (hperm : u.Perm v) :
    IsAdditiveSquare (u ++ v) :=
  isAdditiveSquare_iff_exists_append.mpr ⟨u, v, hu, hperm.length_eq, rfl, hperm.sum_eq⟩

/-- Additive monoid homomorphisms preserve additive squares. -/
theorem IsAdditiveSquare.map (φ : M →+ N) {w : List M} (h : IsAdditiveSquare w) :
    IsAdditiveSquare (w.map φ) :=
  IsAdditivePower.map φ h

/-- A finite word `w : List M` is an **additive cube** if it is an additive `3`-power. -/
def IsAdditiveCube (w : List M) : Prop := IsAdditivePower 3 w

/-- Definitional equality for `List.IsAdditiveCube`. -/
theorem isAdditiveCube_def (w : List M) : IsAdditiveCube w = IsAdditivePower 3 w := by rfl

/-- Unfolding characterization of `List.IsAdditiveCube`. -/
@[simp, grind =] theorem isAdditiveCube_iff {w : List M} :
    IsAdditiveCube w ↔ IsAdditivePower 3 w := by rfl

/-- Append characterization of `List.IsAdditiveCube`. -/
theorem isAdditiveCube_iff_exists_append {w : List M} :
    IsAdditiveCube w ↔
      ∃ u v z : List M,
        u ≠ [] ∧ u.length = v.length ∧ v.length = z.length ∧
          w = u ++ v ++ z ∧ u.sum = v.sum ∧ v.sum = z.sum := by
  rw [isAdditiveCube_iff, isAdditivePower_iff_exists_ofFn]
  constructor
  · rintro ⟨_, L, s, f, hL, hlen, hsum, rfl⟩
    refine ⟨f 0, f 1, f 2, ne_nil_of_length_pos (by rw [hlen 0]; omega), ?_, ?_, ?_, ?_, ?_⟩
    · rw [hlen 0, hlen 1]
    · rw [hlen 1, hlen 2]
    · simp only [ofFn_succ, ofFn_zero, flatten_cons, flatten_nil, append_nil, append_assoc]
      rfl
    · rw [hsum 0, hsum 1]
    · rw [hsum 1, hsum 2]
  · rintro ⟨u, v, z, hu, huv, hvz, rfl, hsuv, hsvz⟩
    let f : Fin 3 → List M := fun i ↦ match i with | 0 => u | 1 => v | 2 => z
    refine ⟨by omega, u.length, u.sum, f, length_pos_of_ne_nil hu, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [f, huv, hvz]
    · intro i
      fin_cases i <;> simp [f, hsuv, hsvz]
    · simp only [ofFn_succ, ofFn_zero, flatten_cons, flatten_nil, append_nil, append_assoc, f]
      rfl

/-- A finite word `w : List M` contains an additive `m`-power factor if some contiguous infix of
`w` is an additive `m`-power. -/
def HasAdditivePowerFactor (m : ℕ) (w : List M) : Prop :=
  ∃ u : List M, u <:+: w ∧ IsAdditivePower m u

/-- Definitional equality for `List.HasAdditivePowerFactor`. -/
theorem hasAdditivePowerFactor_def (m : ℕ) (w : List M) :
    HasAdditivePowerFactor m w = (∃ u : List M, u <:+: w ∧ IsAdditivePower m u) := by rfl

/-- Unfolding characterization of `List.HasAdditivePowerFactor`. -/
@[simp, grind =] theorem hasAdditivePowerFactor_iff {m : ℕ} {w : List M} :
    HasAdditivePowerFactor m w ↔ ∃ u : List M, u <:+: w ∧ IsAdditivePower m u := by rfl

/-- A finite word `w : List M` contains an additive square factor if some infix of `w` is an
additive square. -/
def HasAdditiveSquareFactor (w : List M) : Prop := HasAdditivePowerFactor 2 w

/-- Definitional equality for `List.HasAdditiveSquareFactor`. -/
theorem hasAdditiveSquareFactor_def (w : List M) :
    HasAdditiveSquareFactor w = HasAdditivePowerFactor 2 w := by rfl

/-- Unfolding characterization of `List.HasAdditiveSquareFactor`. -/
@[simp, grind =] theorem hasAdditiveSquareFactor_iff {w : List M} :
    HasAdditiveSquareFactor w ↔ HasAdditivePowerFactor 2 w := by rfl

/-- A finite word `w : List M` is **additive `m`-power-free** if none of its contiguous factors is
an additive `m`-power. -/
def AdditivePowerFree (m : ℕ) (w : List M) : Prop := ¬ HasAdditivePowerFactor m w

/-- Definitional equality for `List.AdditivePowerFree`. -/
theorem additivePowerFree_def (m : ℕ) (w : List M) :
    AdditivePowerFree m w = ¬ HasAdditivePowerFactor m w := by rfl

/-- Unfolding characterization of `List.AdditivePowerFree`. -/
@[simp, grind =] theorem additivePowerFree_iff {m : ℕ} {w : List M} :
    AdditivePowerFree m w ↔ ¬ HasAdditivePowerFactor m w := by rfl

/-- A finite word `w : List M` is **additive-square-free** if none of its contiguous factors is
an additive square. -/
def AdditiveSquareFree (w : List M) : Prop := ¬ HasAdditiveSquareFactor w

/-- Definitional equality for `List.AdditiveSquareFree`. -/
theorem additiveSquareFree_def (w : List M) :
    AdditiveSquareFree w = ¬ HasAdditiveSquareFactor w := by rfl

/-- Unfolding characterization of `List.AdditiveSquareFree`. -/
@[simp, grind =] theorem additiveSquareFree_iff {w : List M} :
    AdditiveSquareFree w ↔ ¬ HasAdditiveSquareFactor w := by rfl

/-- Factor closure of `List.AdditivePowerFree`. -/
theorem AdditivePowerFree.of_infix {m : ℕ} {u w : List M} (hw : AdditivePowerFree m w)
    (h : u <:+: w) : AdditivePowerFree m u :=
  fun ⟨v, hvu, hv⟩ ↦ hw ⟨v, hvu.trans h, hv⟩

/-- Factor closure of `List.AdditiveSquareFree`. -/
theorem AdditiveSquareFree.of_infix {u w : List M} (hw : AdditiveSquareFree w) (h : u <:+: w) :
    AdditiveSquareFree u :=
  AdditivePowerFree.of_infix hw h

/-- Prefix closure of `List.AdditiveSquareFree`. -/
theorem AdditiveSquareFree.of_prefix {u w : List M} (hw : AdditiveSquareFree w) (h : u <+: w) :
    AdditiveSquareFree u :=
  hw.of_infix h.isInfix

/-- Suffix closure of `List.AdditiveSquareFree`. -/
theorem AdditiveSquareFree.of_suffix {u w : List M} (hw : AdditiveSquareFree w) (h : u <:+ w) :
    AdditiveSquareFree u :=
  hw.of_infix h.isInfix

/-- Index-based characterization of `List.HasAdditivePowerFactor`. -/
theorem hasAdditivePowerFactor_iff_exists_slice {m : ℕ} {w : List M} :
    HasAdditivePowerFactor m w ↔
      1 ≤ m ∧ ∃ (i L : ℕ) (s : M), 1 ≤ L ∧ i + m * L ≤ w.length ∧
        ∀ r : Fin m, ((w.drop (i + r.val * L)).take L).sum = s := by
  constructor
  · rintro ⟨u, ⟨l, r, hlr⟩, hm, L, s, hL, hu_len, hsum⟩
    refine ⟨hm, l.length, L, s, hL, ?_, fun k ↦ ?_⟩
    · have htot := congrArg List.length hlr
      simp only [length_append, hu_len] at htot
      omega
    · have hdrop : w.drop (l.length + k.val * L) = u.drop (k.val * L) ++ r := by
        rw [← hlr, ← drop_drop, append_assoc, drop_left, drop_append]
        have hk : k.val * L ≤ u.length := by
          rw [hu_len]
          exact Nat.mul_le_mul_right L k.isLt.le
        rw [Nat.sub_eq_zero_of_le hk, drop_zero]
      have htake_u : (u.drop (k.val * L)).length ≥ L := by
        rw [length_drop, hu_len]
        have hk : (k.val + 1) * L ≤ m * L := Nat.mul_le_mul_right L k.isLt
        rw [Nat.add_mul, Nat.one_mul] at hk
        omega
      rw [hdrop, take_append_of_le_length htake_u]
      exact hsum k
  · rintro ⟨hm, i, L, s, hL, hle, hsum⟩
    refine ⟨(w.drop i).take (m * L), ⟨w.take i, w.drop (i + m * L), ?_⟩, hm, L, s, hL, ?_, ?_⟩
    · have hsplit := take_append_drop i w
      conv_rhs => rw [← hsplit]
      rw [append_assoc]
      congr 1
      have hlen_take : ((w.drop i).take (m * L)).length = m * L := by
        rw [length_take, length_drop]
        omega
      rw [← take_append_drop (m * L) (w.drop i), drop_drop, Nat.add_comm]
      rw [take_left' (by rw [hlen_take])]
    · rw [length_take, length_drop]
      omega
    · intro k
      have hk_len : k.val * L + L ≤ m * L := by
        have hk1 : k.val + 1 ≤ m := k.isLt
        calc
          k.val * L + L = (k.val + 1) * L := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ m * L := Nat.mul_le_mul_right L hk1
      have hwb : PaperLib.List.wordBlock ((w.drop i).take (m * L)) L k =
          (w.drop (i + k.val * L)).take L := by
        rw [PaperLib.List.wordBlock_def, drop_take, take_take, min_eq_left (by omega),
          drop_drop, Nat.add_comm]
      rw [hwb, hsum k]

/-- Index-based characterization of `List.HasAdditiveSquareFactor`. -/
theorem hasAdditiveSquareFactor_iff_exists_slice {w : List M} :
    HasAdditiveSquareFactor w ↔
      ∃ i L : ℕ, 1 ≤ L ∧ i + 2 * L ≤ w.length ∧
        ((w.drop i).take L).sum = ((w.drop (i + L)).take L).sum := by
  rw [hasAdditiveSquareFactor_iff, hasAdditivePowerFactor_iff_exists_slice]
  constructor
  · rintro ⟨_, i, L, s, hL, hle, hsum⟩
    refine ⟨i, L, hL, hle, ?_⟩
    have h0 := hsum 0
    have h1 := hsum 1
    simp only [Fin.val_zero, Fin.val_one, Nat.zero_mul, Nat.add_zero, Nat.one_mul] at h0 h1
    exact h0.trans h1.symm
  · rintro ⟨i, L, hL, hle, heq⟩
    refine ⟨by omega, i, L, ((w.drop i).take L).sum, hL, hle, fun r ↦ ?_⟩
    fin_cases r
    · simp
    · simpa [Nat.one_mul] using heq.symm

end AdditivePower

/-! ### 2. Ternary Abelian-Square and Additive-Square Length Bound -/

section TernaryBound

private def sameCountsFin3 (u v : List (Fin 3)) : Bool :=
  u.count 0 == v.count 0 && u.count 1 == v.count 1 && u.count 2 == v.count 2

private lemma perm_of_sameCountsFin3 {u v : List (Fin 3)}
    (h : sameCountsFin3 u v = true) : u.Perm v := by
  rw [List.perm_iff_count]
  simp only [sameCountsFin3, Bool.and_eq_true, beq_iff_eq] at h
  intro a
  fin_cases a
  · exact h.1.1
  · exact h.1.2
  · exact h.2

private def findAbelianSqSlice (w : List (Fin 3)) : Bool :=
  (List.range 8).any fun i ↦
    (List.range 4).any fun k ↦
      let L := k + 1
      i + 2 * L ≤ w.length &&
        sameCountsFin3 ((w.drop i).take L) ((w.drop (i + L)).take L)

private lemma exists_perm_of_findAbelianSqSlice {w : List (Fin 3)}
    (hw : findAbelianSqSlice w = true) :
    ∃ u v : List (Fin 3), u ≠ [] ∧ u.Perm v ∧ u ++ v <:+: w := by
  simp only [findAbelianSqSlice, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq] at hw
  rcases hw with ⟨i, _, k, _, hle, hcnt⟩
  set L := k + 1
  set u := (w.drop i).take L
  set v := (w.drop (i + L)).take L
  refine ⟨u, v, List.ne_nil_of_length_pos (by simp [u, L]; omega), perm_of_sameCountsFin3 hcnt,
    ⟨w.take i, w.drop (i + 2 * L), ?_⟩⟩
  have hsplit := List.take_append_drop i w
  conv_rhs => rw [← hsplit]
  rw [List.append_assoc]
  congr 1
  have hdropL : w.drop (i + L) = (w.drop i).drop L := by rw [List.drop_drop, Nat.add_comm]
  have hdrop2L : w.drop (i + 2 * L) = (w.drop (i + L)).drop L := by
    rw [List.drop_drop, show i + L + L = i + 2 * L by omega]
  rw [hdrop2L]
  have h1 := List.take_append_drop L (w.drop i)
  have h2 := List.take_append_drop L (w.drop (i + L))
  rw [← hdropL, ← h2] at h1
  simpa only [u, v, List.append_assoc] using h1

private lemma findAbelianSqSlice_010 :
    ∀ a3 a4 a5 a6 a7 : Fin 3,
      findAbelianSqSlice [0, 1, 0, a3, a4, a5, a6, a7] = true := by decide

private lemma findAbelianSqSlice_011 :
    ∀ a3 a4 a5 a6 a7 : Fin 3,
      findAbelianSqSlice [0, 1, 1, a3, a4, a5, a6, a7] = true := by decide

private lemma findAbelianSqSlice_012 :
    ∀ a3 a4 a5 a6 a7 : Fin 3,
      findAbelianSqSlice [0, 1, 2, a3, a4, a5, a6, a7] = true := by decide

private lemma findAbelianSqSlice_01 (a2 a3 a4 a5 a6 a7 : Fin 3) :
    findAbelianSqSlice [0, 1, a2, a3, a4, a5, a6, a7] = true := by
  fin_cases a2
  · exact findAbelianSqSlice_010 a3 a4 a5 a6 a7
  · exact findAbelianSqSlice_011 a3 a4 a5 a6 a7
  · exact findAbelianSqSlice_012 a3 a4 a5 a6 a7

private lemma exists_perm_fin3_map_01 :
    ∀ x0 x1 : Fin 3, x0 ≠ x1 → ∃ σ : Equiv.Perm (Fin 3), σ x0 = 0 ∧ σ x1 = 1 := by
  intro x0 x1 hne
  fin_cases x0 <;> fin_cases x1
  · exact absurd rfl hne
  · exact ⟨Equiv.refl _, by decide, by decide⟩
  · exact ⟨Equiv.swap 1 2, by decide, by decide⟩
  · exact ⟨Equiv.swap 0 1, by decide, by decide⟩
  · exact absurd rfl hne
  · exact ⟨Equiv.swap 1 2 * Equiv.swap 0 1, by decide, by decide⟩
  · exact ⟨Equiv.swap 1 2 * Equiv.swap 0 2, by decide, by decide⟩
  · exact ⟨Equiv.swap 0 2, by decide, by decide⟩
  · exact absurd rfl hne

private lemma fin3_perm_factor_of_w0_0_w1_1 (w : Fin 8 → Fin 3) (h0 : w 0 = 0) (h1 : w 1 = 1) :
    ∃ u v : List (Fin 3), u ≠ [] ∧ u.Perm v ∧ u ++ v <:+: List.ofFn w := by
  have hlist : List.ofFn w = [0, 1, w 2, w 3, w 4, w 5, w 6, w 7] :=
    List.ext_getElem (by simp) fun i hi _ ↦ by
      simp only [List.length_ofFn] at hi
      interval_cases i <;> simp [h0, h1]
  have hfind : findAbelianSqSlice (List.ofFn w) = true := by
    rw [hlist]
    exact findAbelianSqSlice_01 (w 2) (w 3) (w 4) (w 5) (w 6) (w 7)
  exact exists_perm_of_findAbelianSqSlice hfind

/-- Every word of length `8` over `Fin 3` contains a nonempty abelian square factor `u ++ v`
with `u.Perm v`. -/
theorem exists_perm_factor_of_length_eight_fin3 {w : List (Fin 3)} (hlen : w.length = 8) :
    ∃ u v : List (Fin 3), u ≠ [] ∧ u.Perm v ∧ u ++ v <:+: w := by
  let f : Fin 8 → Fin 3 := fun i ↦ w[i.val]'(by omega)
  have hw : w = List.ofFn f := List.ext_getElem (by simp [hlen]) fun i hi _ ↦ by
    simp only [List.getElem_ofFn, f]
  rw [hw]
  by_cases h01 : f 0 = f 1
  · refine ⟨[f 0], [f 1], List.cons_ne_nil _ _, ?_, ?_⟩
    · rw [h01]
    · refine ⟨[], List.ofFn fun t : Fin 6 ↦ f ⟨t.val + 2, by omega⟩, ?_⟩
      refine List.ext_getElem (by simp) fun idx h1 h2 ↦ ?_
      rcases idx with _ | _ | idx
      · simp
      · simp
      · simp only [List.nil_append, List.cons_append, List.getElem_cons_succ, List.getElem_ofFn]
  · have hperm_lift : ∀ σ : Equiv.Perm (Fin 3),
        (∃ u v : List (Fin 3), u ≠ [] ∧ u.Perm v ∧ u ++ v <:+: List.ofFn (σ ∘ f)) →
        ∃ u v : List (Fin 3), u ≠ [] ∧ u.Perm v ∧ u ++ v <:+: List.ofFn f := by
      rintro σ ⟨u, v, hu, hp, l, r, hlr⟩
      refine ⟨u.map σ.symm, v.map σ.symm, by simpa using hu, hp.map σ.symm,
        l.map σ.symm, r.map σ.symm, ?_⟩
      have hcomp : (List.ofFn (σ ∘ f)).map σ.symm = List.ofFn f := by
        rw [List.map_ofFn]
        congr 1
        ext i
        simp
      have hmap := congrArg (List.map σ.symm) hlr
      simpa [List.map_append, hcomp] using hmap
    obtain ⟨σ, hσ⟩ := exists_perm_fin3_map_01 (f 0) (f 1) h01
    exact hperm_lift σ (fin3_perm_factor_of_w0_0_w1_1 (σ ∘ f) hσ.1 hσ.2)

/-- Every word `w : List M` of length at least `8` whose letters take values among three elements
`a, b, c : M` contains an additive square factor. -/
theorem hasAdditiveSquareFactor_of_three {M : Type*} [AddCommMonoid M] (a b c : M)
    {w : List M} (hlen : 8 ≤ w.length) (hw : ∀ x ∈ w, x = a ∨ x = b ∨ x = c) :
    HasAdditiveSquareFactor w := by
  have hmem8 : ∀ x ∈ w.take 8, x = a ∨ x = b ∨ x = c := fun x hx ↦
    hw x (List.mem_of_mem_take hx)
  classical
  let pick : M → Fin 3 := fun x ↦ if x = a then 0 else if x = b then 1 else 2
  let eval : Fin 3 → M := fun i ↦ if i.val = 0 then a else if i.val = 1 then b else c
  have heval_pick : ∀ x ∈ w.take 8, eval (pick x) = x := by
    intro x hx
    by_cases hxa : x = a
    · have hp : pick x = 0 := by simp [pick, hxa]
      rw [hp]; simpa [eval] using hxa.symm
    · by_cases hxb : x = b
      · have hba : b ≠ a := hxb ▸ hxa
        have hp : pick x = 1 := by simp [pick, hxb, hba]
        rw [hp]; simpa [eval] using hxb.symm
      · have hp : pick x = 2 := by simp [pick, hxa, hxb]
        rw [hp]
        rcases hmem8 x hx with h1 | h2 | h3
        · exact absurd h1 hxa
        · exact absurd h2 hxb
        · simpa [eval] using h3.symm
  let w3 : List (Fin 3) := (w.take 8).map pick
  have hw3_len : w3.length = 8 := by simp [w3, hlen]
  obtain ⟨u, v, hu, hperm, hinf⟩ := exists_perm_factor_of_length_eight_fin3 hw3_len
  have hmap_eval : w3.map eval = w.take 8 := by
    dsimp [w3]
    rw [List.map_map]
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    simp only [List.getElem_map, Function.comp_apply]
    exact heval_pick _ (List.getElem_mem _)
  have hsq : IsAdditiveSquare (u.map eval ++ v.map eval) :=
    isAdditiveSquare_of_perm (by simpa using hu) (hperm.map eval)
  have hinf_eval : u.map eval ++ v.map eval <:+: w := by
    rw [← List.map_append]
    have h1 : (u ++ v).map eval <:+: w3.map eval := hinf.map eval
    rw [hmap_eval] at h1
    exact h1.trans (List.take_prefix 8 w).isInfix
  exact ⟨u.map eval ++ v.map eval, hinf_eval, hsq⟩

/-- Sharpness witness: `[1, 2, 1, 3, 1, 2, 1] : List ℕ` has length `7` over `{1, 2, 3}` and is
additive-square-free. -/
theorem additiveSquareFree_seven_witness :
    AdditiveSquareFree ([1, 2, 1, 3, 1, 2, 1] : List ℕ) := by
  rw [additiveSquareFree_iff, hasAdditiveSquareFactor_iff_exists_slice]
  rintro ⟨i, L, hL, hle, heq⟩
  simp only [List.length_cons, List.length_nil] at hle
  have hi : i ≤ 5 := by omega
  have hL3 : L ≤ 3 := by omega
  interval_cases i <;> interval_cases L <;> norm_num at heq

end TernaryBound

/-! ### 3. Additive Powers and Additive Squares on Infinite Words -/

end List

namespace InfiniteWord

section InfAdditivePower

variable {M : Type*} [AddCommMonoid M]

/-- A right-infinite word `w : ℕ → M` contains an **additive `m`-power** if some finite factor
`List.IsFactorOfInf u w` is an additive `m`-power. -/
def HasAdditivePower (m : ℕ) (w : ℕ → M) : Prop :=
  ∃ u : List M, List.IsFactorOfInf u w ∧ List.IsAdditivePower m u

/-- Definitional equality for `InfiniteWord.HasAdditivePower`. -/
theorem hasAdditivePower_def (m : ℕ) (w : ℕ → M) :
    HasAdditivePower m w =
      (∃ u : List M, List.IsFactorOfInf u w ∧ List.IsAdditivePower m u) := by rfl

/-- Unfolding characterization of `InfiniteWord.HasAdditivePower`. -/
@[simp, grind =] theorem hasAdditivePower_iff {m : ℕ} {w : ℕ → M} :
    HasAdditivePower m w ↔
      ∃ u : List M, List.IsFactorOfInf u w ∧ List.IsAdditivePower m u := by rfl

/-- Slice-sum characterization of `InfiniteWord.HasAdditivePower`. -/
theorem hasAdditivePower_iff_exists_slice {m : ℕ} {w : ℕ → M} :
    HasAdditivePower m w ↔
      1 ≤ m ∧ ∃ (i L : ℕ) (s : M), 1 ≤ L ∧
        ∀ r : Fin m, (List.infSlice w (i + r.val * L) L).sum = s := by
  constructor
  · rintro ⟨u, ⟨i, hi⟩, hpow⟩
    rw [List.isAdditivePower_iff_exists_ofFn] at hpow
    rcases hpow with ⟨hm, L, s, f, hL, hlen, hsum, hu⟩
    refine ⟨hm, i, L, s, hL, fun r ↦ ?_⟩
    have hwb : PaperLib.List.wordBlock u L r = List.infSlice w (i + r.val * L) L := by
      have hu_len : u.length = m * L :=
        hu ▸ PaperLib.List.length_flatten_ofFn_of_length_eq hlen
      have hr_le : (r.val + 1) * L ≤ u.length := by
        rw [hu_len]
        exact Nat.mul_le_mul_right L r.isLt
      have hle_rem : L ≤ u.length - r.val * L := by
        rw [Nat.add_mul, Nat.one_mul] at hr_le
        omega
      conv_lhs => rw [← hi]
      rw [PaperLib.List.wordBlock_def, List.infSlice_drop, List.infSlice_take,
        Nat.min_eq_left hle_rem]
    rw [← hwb, hu, PaperLib.List.wordBlock_flatten_ofFn hlen r, hsum r]
  · rintro ⟨hm, i, L, s, hL, hsum⟩
    refine ⟨List.infSlice w i (m * L), List.isFactorOfInf_infSlice w i (m * L), ?_⟩
    refine ⟨hm, L, s, hL, List.length_infSlice w i (m * L), fun r ↦ ?_⟩
    have hr_le : (r.val + 1) * L ≤ m * L := Nat.mul_le_mul_right L r.isLt
    have hle_rem : L ≤ m * L - r.val * L := by
      rw [Nat.add_mul, Nat.one_mul] at hr_le
      omega
    have hwb : PaperLib.List.wordBlock (List.infSlice w i (m * L)) L r =
        List.infSlice w (i + r.val * L) L := by
      rw [PaperLib.List.wordBlock_def, List.infSlice_drop, List.infSlice_take,
        Nat.min_eq_left hle_rem]
    rw [hwb, hsum r]

private lemma sum_infSlice_eq_sum_range (w : ℕ → M) (k L : ℕ) :
    (List.infSlice w k L).sum = ∑ t ∈ Finset.range L, w (k + t) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [List.infSlice_succ, List.sum_append, List.sum_singleton, ih, Finset.sum_range_succ]

/-- `Finset.range` sum characterization of `InfiniteWord.HasAdditivePower`. -/
theorem hasAdditivePower_iff_exists_finset_sum {m : ℕ} {w : ℕ → M} :
    HasAdditivePower m w ↔
      1 ≤ m ∧ ∃ (i L : ℕ) (s : M), 1 ≤ L ∧
        ∀ r : Fin m, ∑ t ∈ Finset.range L, w (i + r.val * L + t) = s := by
  rw [hasAdditivePower_iff_exists_slice]
  refine and_congr_right fun _ ↦ exists_congr fun i ↦ exists_congr fun L ↦ exists_congr fun s ↦
    and_congr_right fun _ ↦ forall_congr' fun r ↦ ?_
  rw [sum_infSlice_eq_sum_range]

/-- A right-infinite word `w : ℕ → M` contains an **additive square** if it contains an additive
`2`-power. -/
def HasAdditiveSquare (w : ℕ → M) : Prop := HasAdditivePower 2 w

/-- Definitional equality for `InfiniteWord.HasAdditiveSquare`. -/
theorem hasAdditiveSquare_def (w : ℕ → M) : HasAdditiveSquare w = HasAdditivePower 2 w := by rfl

/-- Unfolding characterization of `InfiniteWord.HasAdditiveSquare`. -/
@[simp, grind =] theorem hasAdditiveSquare_iff {w : ℕ → M} :
    HasAdditiveSquare w ↔ HasAdditivePower 2 w := by rfl

/-- A right-infinite word `w : ℕ → M` contains an **additive cube** if it contains an additive
`3`-power. -/
def HasAdditiveCube (w : ℕ → M) : Prop := HasAdditivePower 3 w

/-- Definitional equality for `InfiniteWord.HasAdditiveCube`. -/
theorem hasAdditiveCube_def (w : ℕ → M) : HasAdditiveCube w = HasAdditivePower 3 w := by rfl

/-- Unfolding characterization of `InfiniteWord.HasAdditiveCube`. -/
@[simp, grind =] theorem hasAdditiveCube_iff {w : ℕ → M} :
    HasAdditiveCube w ↔ HasAdditivePower 3 w := by rfl

/-- A right-infinite word `w : ℕ → M` is **additive-square-free** if it contains no additive
square. -/
def AdditiveSquareFree (w : ℕ → M) : Prop := ¬ HasAdditiveSquare w

/-- Definitional equality for `InfiniteWord.AdditiveSquareFree`. -/
theorem additiveSquareFree_def (w : ℕ → M) :
    AdditiveSquareFree w = ¬ HasAdditiveSquare w := by rfl

/-- Unfolding characterization of `InfiniteWord.AdditiveSquareFree`. -/
@[simp, grind =] theorem additiveSquareFree_iff {w : ℕ → M} :
    AdditiveSquareFree w ↔ ¬ HasAdditiveSquare w := by rfl

/-- `Finset.range` sum characterization of `InfiniteWord.HasAdditiveSquare`: two adjacent blocks
of length `L ≥ 1` have equal sum. -/
theorem hasAdditiveSquare_iff_exists_sum {w : ℕ → M} :
    HasAdditiveSquare w ↔
      ∃ i L : ℕ, 1 ≤ L ∧
        ∑ r ∈ Finset.range L, w (i + r) = ∑ r ∈ Finset.range L, w (i + L + r) := by
  rw [hasAdditiveSquare_iff, hasAdditivePower_iff_exists_finset_sum]
  constructor
  · rintro ⟨_, i, L, s, hL, hsum⟩
    refine ⟨i, L, hL, ?_⟩
    have h0 := hsum 0
    have h1 := hsum 1
    simp only [Fin.val_zero, Fin.val_one, Nat.zero_mul, Nat.add_zero, Nat.one_mul] at h0 h1
    exact h0.trans h1.symm
  · rintro ⟨i, L, hL, heq⟩
    refine ⟨by omega, i, L, ∑ r ∈ Finset.range L, w (i + r), hL, fun r ↦ ?_⟩
    fin_cases r
    · simp
    · simpa [Nat.one_mul] using heq.symm

/-- An infinite word contains an additive `m`-power if and only if some finite prefix contains an
additive `m`-power factor. -/
theorem hasAdditivePower_iff_exists_prefix {m : ℕ} {w : ℕ → M} :
    HasAdditivePower m w ↔ ∃ n : ℕ, List.HasAdditivePowerFactor m (List.infPrefix w n) := by
  constructor
  · rintro ⟨u, hu, hpow⟩
    rw [List.isFactorOfInf_iff_exists_infix_infPrefix] at hu
    rcases hu with ⟨n, hinf⟩
    exact ⟨n, u, hinf, hpow⟩
  · rintro ⟨n, u, hinf, hpow⟩
    exact ⟨u, (List.isFactorOfInf_infPrefix w n).of_infix hinf, hpow⟩

/-- An infinite word contains an additive square if and only if some finite prefix contains an
additive square factor. -/
theorem hasAdditiveSquare_iff_exists_prefix {w : ℕ → M} :
    HasAdditiveSquare w ↔ ∃ n : ℕ, List.HasAdditiveSquareFactor (List.infPrefix w n) :=
  hasAdditivePower_iff_exists_prefix

end InfAdditivePower

end InfiniteWord

/-! ### 4. Double Arithmetic Progressions and the Brown–Freedman Conjecture -/

namespace Nat

section DoubleAP

/-- An infinite sequence `a : ℕ → ℕ` contains a **double `k`-term arithmetic progression** if
there exist index parameters `p₀, d` (`0 < d`) and value parameters `a₀, Δ` (`0 < Δ`) such that
`a (p₀ + u * d) = a₀ + u * Δ` for all `u < k`. -/
def HasDoubleArithProg (k : ℕ) (a : ℕ → ℕ) : Prop :=
  ∃ (p₀ d a₀ Δ : ℕ), 0 < d ∧ 0 < Δ ∧ ∀ u : ℕ, u < k → a (p₀ + u * d) = a₀ + u * Δ

/-- Definitional equality for `Nat.HasDoubleArithProg`. -/
theorem hasDoubleArithProg_def (k : ℕ) (a : ℕ → ℕ) :
    HasDoubleArithProg k a =
      (∃ (p₀ d a₀ Δ : ℕ), 0 < d ∧ 0 < Δ ∧ ∀ u : ℕ, u < k → a (p₀ + u * d) = a₀ + u * Δ) := by
  rfl

/-- Unfolding characterization of `Nat.HasDoubleArithProg`. -/
@[simp, grind =] theorem hasDoubleArithProg_iff {k : ℕ} {a : ℕ → ℕ} :
    HasDoubleArithProg k a ↔
      ∃ (p₀ d a₀ Δ : ℕ), 0 < d ∧ 0 < Δ ∧ ∀ u : ℕ, u < k → a (p₀ + u * d) = a₀ + u * Δ := by
  rfl

/-- An infinite sequence `a : ℕ → ℕ` contains a **double `3`-term arithmetic progression** if
`Nat.HasDoubleArithProg 3 a`. -/
def HasDoubleThreeAP (a : ℕ → ℕ) : Prop := HasDoubleArithProg 3 a

/-- Definitional equality for `Nat.HasDoubleThreeAP`. -/
theorem hasDoubleThreeAP_def (a : ℕ → ℕ) :
    HasDoubleThreeAP a = HasDoubleArithProg 3 a := by rfl

/-- Unfolding characterization of `Nat.HasDoubleThreeAP`. -/
@[simp, grind =] theorem hasDoubleThreeAP_iff {a : ℕ → ℕ} :
    HasDoubleThreeAP a ↔ HasDoubleArithProg 3 a := by rfl

/-- For a strictly increasing sequence `a : ℕ → ℕ`, containing a double `3`-AP is equivalent to
the midpoint equations `i + r = 2 * j` and `a i + a r = 2 * a j` for some `i < j < r`. -/
theorem hasDoubleThreeAP_iff_of_strictMono {a : ℕ → ℕ} (ha : StrictMono a) :
    HasDoubleThreeAP a ↔
      ∃ i j r : ℕ, i < j ∧ j < r ∧ i + r = 2 * j ∧ a i + a r = 2 * a j := by
  constructor
  · rintro ⟨p₀, d, a₀, Δ, hd, _, hap⟩
    refine ⟨p₀, p₀ + d, p₀ + 2 * d, by omega, by omega, by omega, ?_⟩
    have h0 := hap 0 (by omega)
    have h1 := hap 1 (by omega)
    have h2 := hap 2 (by omega)
    simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at h0 h1 h2
    omega
  · rintro ⟨i, j, r, hij, hjr, hid, had⟩
    have hlt : a i < a j := ha hij
    refine ⟨i, j - i, a i, a j - a i, by omega, by omega, fun u hu ↦ ?_⟩
    rcases u with _ | _ | _ | u
    · simp
    · have hj_eq : i + 1 * (j - i) = j := by omega
      rw [hj_eq]; omega
    · have hr_eq : i + 2 * (j - i) = r := by omega
      rw [hr_eq]; omega
    · omega

private lemma sum_range_diff_eq {a : ℕ → ℕ} (hmono : Monotone a) (p q : ℕ) (hpq : p ≤ q) :
    ∑ t ∈ Finset.range (q - p), (a (p + t + 1) - a (p + t)) = a q - a p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hpq
  rw [Nat.add_sub_cancel_left]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih (Nat.le_add_right p k)]
    have h1 : a p ≤ a (p + k) := hmono (Nat.le_add_right p k)
    have h2 : a (p + k) ≤ a (p + k + 1) := hmono (by omega)
    rw [← Nat.add_assoc]
    omega

/-- **Additive power vs. double AP correspondence**: for a strictly increasing sequence
`a : ℕ → ℕ` with consecutive differences `d n = a (n + 1) - a n`, `d` contains an additive
`m`-power (`1 ≤ m`) if and only if `a` contains a double `(m + 1)`-term arithmetic progression. -/
theorem hasAdditivePower_diff_iff_hasDoubleArithProg {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℕ}
    (ha : StrictMono a) :
    InfiniteWord.HasAdditivePower m (fun n ↦ a (n + 1) - a n) ↔
      HasDoubleArithProg (m + 1) a := by
  rw [InfiniteWord.hasAdditivePower_iff_exists_finset_sum]
  constructor
  · rintro ⟨_, i, L, s, hL, hsum⟩
    have hs_pos : 0 < s := by
      have h0 := hsum ⟨0, hm⟩
      simp only [Nat.zero_mul, Nat.add_zero] at h0
      have h1 : a i < a (i + L) := ha (by omega)
      have hdiff := sum_range_diff_eq ha.monotone i (i + L) (by omega)
      simp only [Nat.add_sub_cancel_left] at hdiff
      omega
    refine ⟨i, L, a i, s, hL, hs_pos, fun u hu ↦ ?_⟩
    induction u with
    | zero => simp
    | succ u ih =>
      have hu' : u < m := by omega
      have ih' := ih (by omega)
      have hr := hsum ⟨u, hu'⟩
      have hdiff := sum_range_diff_eq ha.monotone (i + u * L) (i + u * L + L) (by omega)
      simp only [Nat.add_sub_cancel_left] at hdiff
      have hle_inc : a (i + u * L) ≤ a (i + u * L + L) := ha.monotone (by omega)
      have hstep : a (i + u * L + L) = a (i + u * L) + s := by
        have hr' : ∑ t ∈ Finset.range L, (a (i + u * L + t + 1) - a (i + u * L + t)) = s := by
          simpa [Nat.add_assoc] using hr
        omega
      have heq_idx : i + (u + 1) * L = i + u * L + L := by ring
      have heq_val : a i + (u + 1) * s = a i + u * s + s := by ring
      rw [heq_idx, heq_val, hstep, ih']
  · rintro ⟨p₀, L, a₀, Δ, hL, hΔ, hap⟩
    refine ⟨hm, p₀, L, Δ, hL, fun r ↦ ?_⟩
    have hdiff := sum_range_diff_eq ha.monotone (p₀ + r.val * L) (p₀ + r.val * L + L) (by omega)
    simp only [Nat.add_sub_cancel_left] at hdiff
    have h1 := hap r.val (by omega)
    have h2 : a (p₀ + r.val * L + L) = a₀ + (r.val + 1) * Δ := by
      have hr1 : p₀ + r.val * L + L = p₀ + (r.val + 1) * L := by ring
      rw [hr1]
      exact hap (r.val + 1) (by omega)
    have hsum_val :
        ∑ t ∈ Finset.range L, (a (p₀ + r.val * L + t + 1) - a (p₀ + r.val * L + t)) = Δ := by
      rw [hdiff, h1, h2]
      have hmul : (r.val + 1) * Δ = r.val * Δ + Δ := by ring
      omega
    simpa [Nat.add_assoc] using hsum_val

/-- Consecutive differences of a strictly increasing sequence contain an additive square if and
only if the sequence contains a double `3`-term arithmetic progression. -/
theorem hasAdditiveSquare_diff_iff_hasDoubleThreeAP {a : ℕ → ℕ} (ha : StrictMono a) :
    InfiniteWord.HasAdditiveSquare (fun n ↦ a (n + 1) - a n) ↔ HasDoubleThreeAP a :=
  hasAdditivePower_diff_iff_hasDoubleArithProg (m := 2) (by omega) ha

/-- Prefix-sum reconstruction: given an infinite word `w : ℕ → ℕ` of positive integers and base
value `a₀ ≥ 1`, the prefix sums `n ↦ a₀ + ∑ i ∈ Finset.range n, w i` form a strictly
increasing sequence of positive integers whose consecutive differences recover `w`. -/
theorem prefixSum_strictMono {w : ℕ → ℕ} (hw : ∀ n, 1 ≤ w n) (a₀ : ℕ) :
    StrictMono (fun n ↦ a₀ + ∑ i ∈ Finset.range n, w i) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [Finset.sum_range_succ]
  have hwn := hw n
  omega

/-- The consecutive difference of the prefix-sum sequence recovers the underlying word `w`. -/
theorem prefixSum_diff {w : ℕ → ℕ} (a₀ n : ℕ) :
    (a₀ + ∑ i ∈ Finset.range (n + 1), w i) - (a₀ + ∑ i ∈ Finset.range n, w i) = w n := by
  rw [Finset.sum_range_succ]
  omega

/-- **The Brown–Freedman Conjecture (additive-square form, 1987)**: for every `K ≥ 1`, every
infinite word `w : ℕ → ℕ` taking values in `{1, ..., K}` contains an additive square.

Reference: T. C. Brown and A. R. Freedman, *Arithmetic progressions in lacunary sets*,
Rocky Mountain J. Math. **17** (1987), no. 3, 587–596.

External Lean 4 verification:
Four-integer counterexample by Chunqing Liu and Chuyu Liu:
<https://github.com/smilexiaoyu/four-integers-additive-square-free/tree/144d71e>.
See `verification/lean/R29/lean/src/FourPositive.lean`, lines 134–138,
at commit `144d71ea821b871700de7f1a595cbfeec4bdabb6`. -/
def AdditiveSquareConjecture : Prop :=
  ∀ K : ℕ, 1 ≤ K → ∀ w : ℕ → ℕ, (∀ n : ℕ, 1 ≤ w n ∧ w n ≤ K) →
    InfiniteWord.HasAdditiveSquare w

/-- Definitional equality for `Nat.AdditiveSquareConjecture`. -/
theorem additiveSquareConjecture_def :
    AdditiveSquareConjecture =
      (∀ K : ℕ, 1 ≤ K → ∀ w : ℕ → ℕ, (∀ n : ℕ, 1 ≤ w n ∧ w n ≤ K) →
        InfiniteWord.HasAdditiveSquare w) := by rfl

/-- Unfolding characterization of `Nat.AdditiveSquareConjecture`. -/
@[simp, grind =] theorem additiveSquareConjecture_iff :
    AdditiveSquareConjecture ↔
      ∀ K : ℕ, 1 ≤ K → ∀ w : ℕ → ℕ, (∀ n : ℕ, 1 ≤ w n ∧ w n ≤ K) →
        InfiniteWord.HasAdditiveSquare w := by rfl

/-- **The Brown–Freedman Conjecture (double 3-AP form, 1987)**: for every `K ≥ 1`, every strictly
increasing sequence of positive integers `a : ℕ → ℕ` with gaps bounded by `K` contains a double
`3`-term arithmetic progression.

Reference: T. C. Brown and A. R. Freedman, *Arithmetic progressions in lacunary sets*,
Rocky Mountain J. Math. **17** (1987), no. 3, 587–596.

External Lean 4 verification:
Four-integer counterexample by Chunqing Liu and Chuyu Liu:
<https://github.com/smilexiaoyu/four-integers-additive-square-free/tree/144d71e>.
See `verification/lean/R29/lean/src/FourPositive.lean`, lines 134–138,
at commit `144d71ea821b871700de7f1a595cbfeec4bdabb6`. -/
def BrownFreedmanConjecture : Prop :=
  ∀ K : ℕ, 1 ≤ K → ∀ a : ℕ → ℕ, StrictMono a → (∀ n : ℕ, 1 ≤ a n) →
    (∀ n : ℕ, a (n + 1) - a n ≤ K) → HasDoubleThreeAP a

/-- Definitional equality for `Nat.BrownFreedmanConjecture`. -/
theorem brownFreedmanConjecture_def :
    BrownFreedmanConjecture =
      (∀ K : ℕ, 1 ≤ K → ∀ a : ℕ → ℕ, StrictMono a → (∀ n : ℕ, 1 ≤ a n) →
        (∀ n : ℕ, a (n + 1) - a n ≤ K) → HasDoubleThreeAP a) := by rfl

/-- Unfolding characterization of `Nat.BrownFreedmanConjecture`. -/
@[simp, grind =] theorem brownFreedmanConjecture_iff :
    BrownFreedmanConjecture ↔
      ∀ K : ℕ, 1 ≤ K → ∀ a : ℕ → ℕ, StrictMono a → (∀ n : ℕ, 1 ≤ a n) →
        (∀ n : ℕ, a (n + 1) - a n ≤ K) → HasDoubleThreeAP a := by rfl

/-- Equivalence between the additive-square and bounded-gap double `3`-AP forms of the
Brown–Freedman conjecture. -/
theorem additiveSquareConjecture_iff_brownFreedmanConjecture :
    AdditiveSquareConjecture ↔ BrownFreedmanConjecture := by
  constructor
  · intro hAS K hK a ha_strict _ ha_gap
    refine (hasAdditiveSquare_diff_iff_hasDoubleThreeAP ha_strict).mp ?_
    refine hAS K hK (fun n ↦ a (n + 1) - a n) fun n ↦ ⟨?_, ha_gap n⟩
    have hlt := ha_strict (Nat.lt_add_one n)
    omega
  · intro hBF K hK w hw
    let a : ℕ → ℕ := fun n ↦ 1 + ∑ i ∈ Finset.range n, w i
    have ha_strict : StrictMono a := prefixSum_strictMono (fun n ↦ (hw n).1) 1
    have hdiff : (fun n ↦ a (n + 1) - a n) = w := funext fun n ↦ prefixSum_diff 1 n
    rw [← hdiff, hasAdditiveSquare_diff_iff_hasDoubleThreeAP ha_strict]
    refine hBF K hK a ha_strict (fun n ↦ by dsimp [a]; omega) fun n ↦ ?_
    rw [prefixSum_diff 1 n]
    exact (hw n).2

/-- Unconditional `K = 1` base case of `Nat.AdditiveSquareConjecture`: every infinite word over
`{1}` has an additive square of block length `1`. -/
theorem hasAdditiveSquare_of_le_one {w : ℕ → ℕ} (hw : ∀ n : ℕ, 1 ≤ w n ∧ w n ≤ 1) :
    InfiniteWord.HasAdditiveSquare w := by
  rw [InfiniteWord.hasAdditiveSquare_iff_exists_sum]
  refine ⟨0, 1, le_rfl, ?_⟩
  have h0 : w 0 = 1 := by have := hw 0; omega
  have h1 : w 1 = 1 := by have := hw 1; omega
  simp [h0, h1]

/-- Unconditional `K = 1` base case of `Nat.BrownFreedmanConjecture`: every strictly increasing
sequence with gaps `≤ 1` has a double `3`-AP. -/
theorem hasDoubleThreeAP_of_gap_le_one {a : ℕ → ℕ} (ha : StrictMono a)
    (hgap : ∀ n : ℕ, a (n + 1) - a n ≤ 1) : HasDoubleThreeAP a := by
  rw [← hasAdditiveSquare_diff_iff_hasDoubleThreeAP ha]
  exact hasAdditiveSquare_of_le_one fun n ↦ ⟨by have := ha (Nat.lt_add_one n); omega, hgap n⟩

/-- Sharpness witness for the bounded-gap hypothesis in `Nat.BrownFreedmanConjecture`: the
exponential sequence `n ↦ 2 ^ (n + 1)` is strictly increasing with positive terms and avoids all
double `3`-term arithmetic progressions. -/
theorem not_hasDoubleThreeAP_pow_two : ¬ HasDoubleThreeAP (fun n ↦ 2 ^ (n + 1)) := by
  have hmono : StrictMono (fun n : ℕ ↦ 2 ^ (n + 1)) := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    rw [pow_succ]
    have hpos : 0 < 2 ^ (n + 1) := pow_pos (by omega) _
    omega
  rw [hasDoubleThreeAP_iff_of_strictMono hmono]
  rintro ⟨i, j, r, _, hjr, _, had⟩
  have hle : 2 * 2 ^ (j + 1) ≤ 2 ^ (r + 1) := by
    have hmul : 2 * 2 ^ (j + 1) = 2 ^ (j + 2) := by ring
    rw [hmul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hpos : 0 < 2 ^ (i + 1) := pow_pos (by omega) _
  omega

end DoubleAP

end Nat
