module

public import PaperLib.NumberTheory.MultipleZeta.FiniteMultipleZeta
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Hoffman's Noncommutative Algebra, Shuffle, and Harmonic Stuffle Products

This module formalizes Hoffman's noncommutative polynomial algebra
$\mathfrak{H} = \mathbb{Q}\langle x, y \rangle$ together with its subalgebras
$\mathfrak{H}^1 = \mathbb{Q} + y\mathfrak{H}$ and $\mathfrak{H}^0 = \mathbb{Q} + y\mathfrak{H}x$,
the canonical index bijection between positive integer tuples and words in $\mathfrak{H}^1$,
evaluation lifts and the signed index-reversal involution $\rho$, and the commutative associative
shuffle ($\mathrm{sh}$) and harmonic stuffle ($*$) products together with their closure on
$\mathfrak{H}^1$ and $\mathfrak{H}^0$.

Finite multiple zeta stuffle and modulo-$p$ shuffle relations are formalized in
`PaperLib.NumberTheory.MultipleZeta.FiniteDoubleShuffle`, and formal power-series extensions to
$\mathfrak{H}[[t]]$ together with the Ihara--Kaneko--Zagier (IKZ) automorphisms are formalized in
`PaperLib.NumberTheory.MultipleZeta.HoffmanSeries`.

## Main declarations

- `MultipleZeta.HoffmanLetter`, `MultipleZeta.HoffmanWord`, `MultipleZeta.HoffmanAlgebra`:
  the two-letter alphabet $\{x, y\}$, free monoid of words, and noncommutative algebra
  $\mathfrak{H} = \mathbb{Q}\langle x, y \rangle$.
- `MultipleZeta.hoffmanX`, `MultipleZeta.hoffmanY`, `MultipleZeta.hoffmanZ`:
  the generators $x, y$ and $z_k = y x^{k-1}$ in $\mathfrak{H}$.
- `MultipleZeta.IsHoffmanOneWord`, `MultipleZeta.IsHoffmanZeroWord`,
  `MultipleZeta.HoffmanOne`, `MultipleZeta.HoffmanZero`:
  word predicates and submodules $\mathfrak{H}^1$ and $\mathfrak{H}^0$.
- `MultipleZeta.hoffmanPosIndexEquiv`, `MultipleZeta.hoffmanWordOfIndex`,
  `MultipleZeta.hoffmanEval`, `MultipleZeta.hoffmanSignedRev`:
  bijection with positive indices, canonical linear evaluation lift, and signed reversal $\rho$.
- `MultipleZeta.wordShuffle`, `MultipleZeta.hoffmanShuffle`, `MultipleZeta.hoffmanShuffle_comm`,
  `MultipleZeta.hoffmanShuffle_assoc`, `MultipleZeta.hoffmanShuffle_mem_hoffmanOne`,
  `MultipleZeta.hoffmanShuffle_mem_hoffmanZero`:
  word-level shuffle and $\mathbb{Q}$-bilinear commutative associative shuffle product.
- `MultipleZeta.indexStuffle`, `MultipleZeta.wordStuffle`, `MultipleZeta.hoffmanStuffle`,
  `MultipleZeta.hoffmanStuffle_comm`, `MultipleZeta.hoffmanStuffle_assoc`,
  `MultipleZeta.hoffmanStuffle_mem_hoffmanOne`, `MultipleZeta.hoffmanStuffle_mem_hoffmanZero`:
  index/word-level stuffle and $\mathbb{Q}$-bilinear commutative associative harmonic stuffle
  product.

## References

* Pierre J. Clavier, Dorian Perrot, *Generalisations of multiple zeta values to rooted forests*,
  arXiv:2202.00611 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MultipleZeta

/-! ### Section 1: Hoffman Words, Submodules, Index Bijection, Evaluation, and Signed Reversal -/

section HoffmanWords

/-- The two-letter alphabet $\{x, y\}$ generating Hoffman's algebra $\mathfrak{H}$. -/
inductive HoffmanLetter : Type
  /-- The generator $x$. -/
  | x
  /-- The generator $y$. -/
  | y
  deriving DecidableEq, Repr

/-- `Fintype` instance on `HoffmanLetter` with elements $\{x, y\}$. -/
instance instFintypeHoffmanLetter : Fintype HoffmanLetter where
  elems := {.x, .y}
  complete a := by cases a <;> simp

/-- `HoffmanLetter` is nontrivial since $x \ne y$. -/
instance instNontrivialHoffmanLetter : Nontrivial HoffmanLetter :=
  ⟨⟨.x, .y, nofun⟩⟩

/-- Words in the two-letter alphabet $\{x, y\}$, represented as `FreeMonoid HoffmanLetter`. -/
abbrev HoffmanWord : Type := FreeMonoid HoffmanLetter

/-- Decidable equality on `HoffmanWord` inherited from `List HoffmanLetter`. -/
instance instDecidableEqHoffmanWord : DecidableEq HoffmanWord := fun u v ↦
  decidable_of_iff (u.toList = v.toList) FreeMonoid.toListEquiv.injective.eq_iff

/-- Hoffman's noncommutative polynomial algebra $\mathfrak{H} = \mathbb{Q}\langle x, y \rangle$. -/
abbrev HoffmanAlgebra : Type := MonoidAlgebra ℚ HoffmanWord

/-- The generator $x \in \mathfrak{H}$. -/
noncomputable def hoffmanX : HoffmanAlgebra := MonoidAlgebra.single (FreeMonoid.of .x) 1

/-- The generator $y \in \mathfrak{H}$. -/
noncomputable def hoffmanY : HoffmanAlgebra := MonoidAlgebra.single (FreeMonoid.of .y) 1

/-- The word $z_k = y x^{k-1} \in \mathfrak{H}$ (representing a positive index entry $k \ge 1$). -/
noncomputable def hoffmanZ (k : ℕ) : HoffmanAlgebra := hoffmanY * hoffmanX ^ (k - 1)

lemma hoffmanX_def : hoffmanX = MonoidAlgebra.single (FreeMonoid.of .x) 1 := rfl

lemma hoffmanY_def : hoffmanY = MonoidAlgebra.single (FreeMonoid.of .y) 1 := rfl

lemma hoffmanZ_def (k : ℕ) : hoffmanZ k = hoffmanY * hoffmanX ^ (k - 1) := rfl

/-- A word $w \in \{x, y\}^*$ lies in $\mathfrak{H}^1$ iff $w = 1$ or $w$ starts with $y$. -/
def IsHoffmanOneWord (w : HoffmanWord) : Prop := w = 1 ∨ w.toList.head? = some .y

/-- A word $w \in \{x, y\}^*$ lies in $\mathfrak{H}^0$ iff $w = 1$ or $w$ starts with $y$ and
ends with $x$. -/
def IsHoffmanZeroWord (w : HoffmanWord) : Prop :=
  w = 1 ∨ (w.toList.head? = some .y ∧ w.toList.getLast? = some .x)

@[simp, grind =]
lemma isHoffmanOneWord_iff (w : HoffmanWord) :
    IsHoffmanOneWord w ↔ w = 1 ∨ w.toList.head? = some .y := Iff.rfl

@[simp, grind =]
lemma isHoffmanZeroWord_iff (w : HoffmanWord) :
    IsHoffmanZeroWord w ↔ w = 1 ∨ (w.toList.head? = some .y ∧ w.toList.getLast? = some .x) :=
  Iff.rfl

/-- Decidability of `IsHoffmanOneWord`. -/
instance instDecidablePredIsHoffmanOneWord : DecidablePred IsHoffmanOneWord := fun w ↦ by
  rw [isHoffmanOneWord_iff]; infer_instance

/-- Decidability of `IsHoffmanZeroWord`. -/
instance instDecidablePredIsHoffmanZeroWord : DecidablePred IsHoffmanZeroWord := fun w ↦ by
  rw [isHoffmanZeroWord_iff]; infer_instance

lemma isHoffmanZeroWord_imp_one {w : HoffmanWord} (hw : IsHoffmanZeroWord w) :
    IsHoffmanOneWord w := hw.elim Or.inl (fun h ↦ Or.inr h.1)

lemma isHoffmanOneWord_one : IsHoffmanOneWord 1 := Or.inl rfl

lemma isHoffmanZeroWord_one : IsHoffmanZeroWord 1 := Or.inl rfl

lemma isHoffmanOneWord_y_mul (u : HoffmanWord) :
    IsHoffmanOneWord (FreeMonoid.of .y * u) := Or.inr rfl

lemma not_isHoffmanOneWord_x_mul (u : HoffmanWord) : ¬ IsHoffmanOneWord (FreeMonoid.of .x * u) := by
  rw [isHoffmanOneWord_iff]
  rintro (h | h)
  · have := congr_arg FreeMonoid.toList h; simp at this
  · simp at h

lemma isHoffmanZeroWord_y_mul_x (u : HoffmanWord) :
    IsHoffmanZeroWord (FreeMonoid.of .y * u * FreeMonoid.of .x) := by
  refine Or.inr ⟨by simp [FreeMonoid.toList_mul], ?_⟩
  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of]
  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl

lemma not_isHoffmanZeroWord_y : ¬ IsHoffmanZeroWord (FreeMonoid.of .y) := by
  rw [isHoffmanZeroWord_iff]
  rintro (h | ⟨_, hx⟩)
  · exact FreeMonoid.of_ne_one HoffmanLetter.y h
  · simp at hx

/-- Positive witness for `IsHoffmanOneWord`: the word $y$. -/
theorem exists_isHoffmanOneWord : ∃ w : HoffmanWord, w ≠ 1 ∧ IsHoffmanOneWord w :=
  ⟨FreeMonoid.of .y, FreeMonoid.of_ne_one HoffmanLetter.y, by simp⟩

/-- Negative witness for `IsHoffmanOneWord`: the word $x$. -/
theorem exists_not_isHoffmanOneWord : ∃ w : HoffmanWord, ¬ IsHoffmanOneWord w :=
  ⟨FreeMonoid.of .x, by simp [isHoffmanOneWord_iff, FreeMonoid.of_ne_one]⟩

/-- Positive witness for `IsHoffmanZeroWord`: the word $yx$. -/
theorem exists_isHoffmanZeroWord : ∃ w : HoffmanWord, w ≠ 1 ∧ IsHoffmanZeroWord w :=
  ⟨FreeMonoid.of .y * FreeMonoid.of .x, fun h ↦ by
    have := congr_arg FreeMonoid.toList h; simp at this,
    by simp [isHoffmanZeroWord_iff, FreeMonoid.toList_mul]⟩

/-- Negative witness for `IsHoffmanZeroWord`: the word $y$. -/
theorem exists_not_isHoffmanZeroWord : ∃ w : HoffmanWord, ¬ IsHoffmanZeroWord w :=
  ⟨FreeMonoid.of .y, not_isHoffmanZeroWord_y⟩

lemma isHoffmanOneWord_mul {u v : HoffmanWord} (hu : IsHoffmanOneWord u)
    (hv : IsHoffmanOneWord v) : IsHoffmanOneWord (u * v) := by
  rcases hu with rfl | hu
  · simpa using hv
  · cases h : u.toList with
    | nil => simp [h] at hu
    | cons a l =>
      simp only [h, List.head?_cons, Option.some.injEq] at hu; subst hu
      exact Or.inr (by simp [FreeMonoid.toList_mul, h])

lemma isHoffmanZeroWord_mul {u v : HoffmanWord} (hu : IsHoffmanZeroWord u)
    (hv : IsHoffmanZeroWord v) : IsHoffmanZeroWord (u * v) := by
  rcases hu with rfl | ⟨hu_h, hu_l⟩
  · simpa using hv
  · rcases hv with rfl | ⟨_, hv_l⟩
    · simpa using Or.inr ⟨hu_h, hu_l⟩
    · refine Or.inr ⟨?_, ?_⟩
      · cases h : u.toList with
        | nil => simp [h] at hu_h
        | cons a l =>
          simp only [h, List.head?_cons, Option.some.injEq] at hu_h; subst hu_h
          simp [FreeMonoid.toList_mul, h]
      · have hv_ne : v.toList ≠ [] := fun h0 ↦ by simp [h0] at hv_l
        simp [FreeMonoid.toList_mul, List.getLast?_append_of_ne_nil _ hv_ne, hv_l]

/-- The submodule $\mathfrak{H}^1 = \mathbb{Q} + y\mathfrak{H} \subseteq \mathfrak{H}$. -/
noncomputable def HoffmanOne : Submodule ℚ HoffmanAlgebra :=
  MonoidAlgebra.supported ℚ ℚ {w : HoffmanWord | IsHoffmanOneWord w}

/-- The submodule $\mathfrak{H}^0 = \mathbb{Q} + y\mathfrak{H}x \subseteq \mathfrak{H}$. -/
noncomputable def HoffmanZero : Submodule ℚ HoffmanAlgebra :=
  MonoidAlgebra.supported ℚ ℚ {w : HoffmanWord | IsHoffmanZeroWord w}

lemma hoffmanOne_def :
    HoffmanOne = MonoidAlgebra.supported ℚ ℚ {w : HoffmanWord | IsHoffmanOneWord w} := rfl

lemma hoffmanZero_def :
    HoffmanZero = MonoidAlgebra.supported ℚ ℚ {w : HoffmanWord | IsHoffmanZeroWord w} := rfl

@[simp, grind =]
lemma mem_hoffmanOne_iff {f : HoffmanAlgebra} :
    f ∈ HoffmanOne ↔ ∀ w : HoffmanWord, f.coeff w ≠ 0 → IsHoffmanOneWord w := by
  rw [hoffmanOne_def, MonoidAlgebra.mem_supported']
  exact ⟨fun h w hw ↦ Classical.byContradiction fun hn ↦ hw (h w hn),
    fun h w hn ↦ Classical.byContradiction fun hw ↦ hn (h w hw)⟩

@[simp, grind =]
lemma mem_hoffmanZero_iff {f : HoffmanAlgebra} :
    f ∈ HoffmanZero ↔ ∀ w : HoffmanWord, f.coeff w ≠ 0 → IsHoffmanZeroWord w := by
  rw [hoffmanZero_def, MonoidAlgebra.mem_supported']
  exact ⟨fun h w hw ↦ Classical.byContradiction fun hn ↦ hw (h w hn),
    fun h w hn ↦ Classical.byContradiction fun hw ↦ hn (h w hw)⟩

lemma hoffmanZero_le_hoffmanOne : HoffmanZero ≤ HoffmanOne :=
  fun _ hf ↦ mem_hoffmanOne_iff.mpr fun w hw ↦
    isHoffmanZeroWord_imp_one (mem_hoffmanZero_iff.mp hf w hw)

lemma single_mem_hoffmanOne {w : HoffmanWord} (hw : IsHoffmanOneWord w) (c : ℚ) :
    MonoidAlgebra.single w c ∈ HoffmanOne := by
  rw [mem_hoffmanOne_iff]; intro w' hw'
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply] at hw'
  split_ifs at hw' with h
  · exact h ▸ hw
  · exact absurd rfl hw'

lemma single_mem_hoffmanZero {w : HoffmanWord} (hw : IsHoffmanZeroWord w) (c : ℚ) :
    MonoidAlgebra.single w c ∈ HoffmanZero := by
  rw [mem_hoffmanZero_iff]; intro w' hw'
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply] at hw'
  split_ifs at hw' with h
  · exact h ▸ hw
  · exact absurd rfl hw'

lemma one_mem_hoffmanOne : (1 : HoffmanAlgebra) ∈ HoffmanOne :=
  single_mem_hoffmanOne isHoffmanOneWord_one 1

lemma one_mem_hoffmanZero : (1 : HoffmanAlgebra) ∈ HoffmanZero :=
  single_mem_hoffmanZero isHoffmanZeroWord_one 1

lemma mul_mem_hoffmanOne {f g : HoffmanAlgebra} (hf : f ∈ HoffmanOne) (hg : g ∈ HoffmanOne) :
    f * g ∈ HoffmanOne := by
  rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g, Finsupp.sum_mul]
  refine Submodule.sum_mem _ fun u hu ↦ ?_
  dsimp only; rw [Finsupp.mul_sum]
  refine Submodule.sum_mem _ fun v hv ↦ ?_
  dsimp only; rw [MonoidAlgebra.single_mul_single]
  exact single_mem_hoffmanOne
    (isHoffmanOneWord_mul (mem_hoffmanOne_iff.mp hf u (Finsupp.mem_support_iff.mp hu))
      (mem_hoffmanOne_iff.mp hg v (Finsupp.mem_support_iff.mp hv))) _

lemma mul_mem_hoffmanZero {f g : HoffmanAlgebra} (hf : f ∈ HoffmanZero) (hg : g ∈ HoffmanZero) :
    f * g ∈ HoffmanZero := by
  rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g, Finsupp.sum_mul]
  refine Submodule.sum_mem _ fun u hu ↦ ?_
  dsimp only; rw [Finsupp.mul_sum]
  refine Submodule.sum_mem _ fun v hv ↦ ?_
  dsimp only; rw [MonoidAlgebra.single_mul_single]
  exact single_mem_hoffmanZero
    (isHoffmanZeroWord_mul (mem_hoffmanZero_iff.mp hf u (Finsupp.mem_support_iff.mp hu))
      (mem_hoffmanZero_iff.mp hg v (Finsupp.mem_support_iff.mp hv))) _

lemma hoffmanY_mem_hoffmanOne : hoffmanY ∈ HoffmanOne := single_mem_hoffmanOne (by simp) 1

lemma hoffmanX_notMem_hoffmanOne : hoffmanX ∉ HoffmanOne := fun h ↦
  not_isHoffmanOneWord_x_mul 1
    (by simpa only [mul_one] using
      mem_hoffmanOne_iff.mp h (FreeMonoid.of .x) (by simp [hoffmanX_def]))

lemma hoffmanZ_mem_hoffmanOne (k : ℕ) : hoffmanZ k ∈ HoffmanOne := by
  have hxpow : hoffmanX ^ (k - 1) = MonoidAlgebra.single (FreeMonoid.of .x ^ (k - 1)) 1 := by
    rw [hoffmanX_def, MonoidAlgebra.single_pow, one_pow]
  rw [hoffmanZ_def, hoffmanY_def, hxpow, MonoidAlgebra.single_mul_single, one_mul]
  exact single_mem_hoffmanOne (isHoffmanOneWord_y_mul _) 1

/-- Convert a list of natural numbers $k = [k_1, \dots, k_r]$ into the Hoffman word
$y x^{k_1 - 1} \cdots y x^{k_r - 1}$. -/
def hoffmanWordOfIndex : List ℕ → HoffmanWord
  | [] => 1
  | k :: ks => FreeMonoid.of .y * FreeMonoid.of .x ^ (k - 1) * hoffmanWordOfIndex ks

@[simp] lemma hoffmanWordOfIndex_nil : hoffmanWordOfIndex [] = 1 := rfl

@[simp] lemma hoffmanWordOfIndex_cons (k : ℕ) (ks : List ℕ) :
    hoffmanWordOfIndex (k :: ks) =
      FreeMonoid.of .y * FreeMonoid.of .x ^ (k - 1) * hoffmanWordOfIndex ks := rfl

lemma hoffmanWordOfIndex_append (k l : List ℕ) :
    hoffmanWordOfIndex (k ++ l) = hoffmanWordOfIndex k * hoffmanWordOfIndex l := by
  induction k with
  | nil => simp
  | cons a ks ih => simp [ih, mul_assoc]

lemma isHoffmanOneWord_wordOfIndex (k : List ℕ) : IsHoffmanOneWord (hoffmanWordOfIndex k) := by
  cases k with
  | nil => exact isHoffmanOneWord_one
  | cons a ks => rw [hoffmanWordOfIndex_cons, mul_assoc]; exact isHoffmanOneWord_y_mul _

/-- Auxiliary decoder: converts a letter list $u$ after an initial $y$ (with `acc` preceding $x$'s)
into the corresponding list of positive integers. -/
def hoffmanPosIndexAfterY : ℕ → List HoffmanLetter → List ℕ+
  | acc, [] => [⟨acc + 1, Nat.succ_pos acc⟩]
  | acc, .x :: rest => hoffmanPosIndexAfterY (acc + 1) rest
  | acc, .y :: rest => ⟨acc + 1, Nat.succ_pos acc⟩ :: hoffmanPosIndexAfterY 0 rest

/-- Decode a list of letters into a positive integer index (returning `[]` on empty words or words
starting with $x$). -/
def hoffmanListToPosIndex : List HoffmanLetter → List ℕ+
  | [] => []
  | .x :: _ => []
  | .y :: rest => hoffmanPosIndexAfterY 0 rest

private lemma toList_of_x_pow (n : ℕ) :
    (FreeMonoid.of HoffmanLetter.x ^ n).toList = List.replicate n .x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', FreeMonoid.toList_mul, FreeMonoid.toList_of, ih, List.replicate_succ]; rfl

private lemma hoffmanPosIndexAfterY_replicate_x (acc n : ℕ) (rest : List HoffmanLetter) :
    hoffmanPosIndexAfterY acc (List.replicate n .x ++ rest) =
      hoffmanPosIndexAfterY (acc + n) rest := by
  induction n generalizing acc with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, hoffmanPosIndexAfterY]
    rw [ih (acc + 1), Nat.add_right_comm, Nat.add_assoc]

private lemma hoffmanPosIndexAfterY_wordOfPosIndex (acc n : ℕ) (ks : List ℕ+) :
    hoffmanPosIndexAfterY acc
        (List.replicate n .x ++ (hoffmanWordOfIndex (ks.map PNat.val)).toList) =
      ⟨acc + n + 1, Nat.succ_pos _⟩ :: ks := by
  rw [hoffmanPosIndexAfterY_replicate_x]
  induction ks generalizing acc n with
  | nil => simp [hoffmanPosIndexAfterY]
  | cons b bs ih =>
    rw [List.map_cons, hoffmanWordOfIndex_cons, FreeMonoid.toList_mul, FreeMonoid.toList_mul,
      FreeMonoid.toList_of, toList_of_x_pow, List.append_assoc, List.singleton_append,
      hoffmanPosIndexAfterY]
    congr 1
    have h := ih 0 b.natPred
    rw [← hoffmanPosIndexAfterY_replicate_x] at h
    have hb : (⟨0 + b.natPred + 1, Nat.succ_pos _⟩ : ℕ+) = b := by
      rw [zero_add]; exact b.succPNat_natPred
    exact h.trans (congrArg (· :: bs) hb)

private lemma wordOfIndex_hoffmanPosIndexAfterY (acc : ℕ) (l : List HoffmanLetter) :
    (hoffmanWordOfIndex ((hoffmanPosIndexAfterY acc l).map PNat.val)).toList =
      .y :: (List.replicate acc .x ++ l) := by
  induction l generalizing acc with
  | nil =>
    change (hoffmanWordOfIndex [acc + 1]).toList = .y :: (List.replicate acc .x ++ [])
    simp [hoffmanWordOfIndex_cons, FreeMonoid.toList_mul, toList_of_x_pow]
  | cons a rest ih =>
    cases a with
    | x =>
      simp only [hoffmanPosIndexAfterY]
      rw [ih (acc + 1), List.replicate_succ', List.append_assoc, List.singleton_append]
    | y =>
      change (hoffmanWordOfIndex
        ((acc + 1) :: (hoffmanPosIndexAfterY 0 rest).map PNat.val)).toList =
        .y :: (List.replicate acc .x ++ .y :: rest)
      rw [hoffmanWordOfIndex_cons, FreeMonoid.toList_mul, FreeMonoid.toList_mul,
        FreeMonoid.toList_of, toList_of_x_pow, Nat.add_sub_cancel, ih 0]; simp

/-- Exact bijection between lists of positive integers and words in $\mathfrak{H}^1$, sending
$[k_1, \dots, k_r] \mapsto y x^{k_1 - 1} \cdots y x^{k_r - 1}$. -/
def hoffmanPosIndexEquiv : List ℕ+ ≃ {w : HoffmanWord // IsHoffmanOneWord w} where
  toFun ks := ⟨hoffmanWordOfIndex (ks.map PNat.val), isHoffmanOneWord_wordOfIndex _⟩
  invFun w := hoffmanListToPosIndex w.val.toList
  left_inv ks := by
    cases ks with
    | nil => rfl
    | cons a as =>
      change hoffmanListToPosIndex (hoffmanWordOfIndex (a.val :: as.map PNat.val)).toList = a :: as
      rw [hoffmanWordOfIndex_cons, FreeMonoid.toList_mul, FreeMonoid.toList_mul,
        FreeMonoid.toList_of, toList_of_x_pow]
      change hoffmanPosIndexAfterY 0
        (List.replicate a.natPred .x ++ (hoffmanWordOfIndex (as.map PNat.val)).toList) = a :: as
      have h := hoffmanPosIndexAfterY_wordOfPosIndex 0 a.natPred as
      have ha : (⟨0 + a.natPred + 1, Nat.succ_pos _⟩ : ℕ+) = a := by
        rw [zero_add]; exact a.succPNat_natPred
      exact h.trans (congrArg (· :: as) ha)
  right_inv w := by
    ext1; rcases w with ⟨w, hw⟩
    apply FreeMonoid.toListEquiv.injective
    change (hoffmanWordOfIndex ((hoffmanListToPosIndex w.toList).map PNat.val)).toList = w.toList
    cases h : w.toList with
    | nil => simp [hoffmanListToPosIndex]
    | cons a rest =>
      rcases hw with rfl | hy
      · simp at h
      · simp only [h, List.head?_cons, Option.some.injEq] at hy; subst hy
        simpa [hoffmanListToPosIndex] using wordOfIndex_hoffmanPosIndexAfterY 0 rest

@[simp, grind =]
lemma hoffmanPosIndexEquiv_apply (ks : List ℕ+) :
    (hoffmanPosIndexEquiv ks).val = hoffmanWordOfIndex (ks.map PNat.val) := rfl

@[simp, grind =]
lemma hoffmanPosIndexEquiv_symm_apply (w : {w : HoffmanWord // IsHoffmanOneWord w}) :
    hoffmanPosIndexEquiv.symm w = hoffmanListToPosIndex w.val.toList := rfl

private lemma map_val_pmap_pnat {k : List ℕ} (hk : ∀ c ∈ k, 1 ≤ c) :
    (k.pmap (fun c hc ↦ (⟨c, hc⟩ : ℕ+)) hk).map PNat.val = k := by
  induction k with
  | nil => rfl
  | cons a as ih =>
    change a :: (as.pmap (fun c hc ↦ (⟨c, hc⟩ : ℕ+))
      (fun c hc ↦ hk c (List.mem_cons_of_mem a hc))).map PNat.val = a :: as
    rw [ih]

lemma hoffmanWordOfIndex_injective_of_pos {k l : List ℕ} (hk : ∀ c ∈ k, 1 ≤ c)
    (hl : ∀ c ∈ l, 1 ≤ c) (heq : hoffmanWordOfIndex k = hoffmanWordOfIndex l) : k = l := by
  let pk : List ℕ+ := k.pmap (fun c hc ↦ ⟨c, hc⟩) hk
  let pl : List ℕ+ := l.pmap (fun c hc ↦ ⟨c, hc⟩) hl
  have hpk : pk.map PNat.val = k := map_val_pmap_pnat hk
  have hpl : pl.map PNat.val = l := map_val_pmap_pnat hl
  have hsub : hoffmanPosIndexEquiv pk = hoffmanPosIndexEquiv pl :=
    Subtype.ext (by simpa [hoffmanPosIndexEquiv_apply, hpk, hpl] using heq)
  rw [← hpk, ← hpl, hoffmanPosIndexEquiv.injective hsub]

/-- Helper lifting a map on Hoffman words to a $\mathbb{Q}$-linear map on `HoffmanAlgebra`. -/
noncomputable def hoffmanLinearLift {V : Type*} [AddCommGroup V] [Module ℚ V]
    (f : HoffmanWord → V) : HoffmanAlgebra →ₗ[ℚ] V :=
  (Finsupp.linearCombination ℚ f).comp (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

@[simp]
lemma hoffmanLinearLift_single {V : Type*} [AddCommGroup V] [Module ℚ V]
    (f : HoffmanWord → V) (w : HoffmanWord) (c : ℚ) :
    hoffmanLinearLift f (MonoidAlgebra.single w c) = c • f w := by
  change Finsupp.linearCombination ℚ f (MonoidAlgebra.single w c).coeff = c • f w
  rw [MonoidAlgebra.coeff_single, Finsupp.linearCombination_single]

/-- Canonical $\mathbb{Q}$-linear evaluation lift `hoffmanEval F : HoffmanAlgebra →ₗ[ℚ] V` sending
$1 \mapsto F([])$, $y x^{k_1-1} \cdots y x^{k_r-1} \mapsto F([k_1, \dots, k_r])$, and words starting
with $x$ to $0$. -/
noncomputable def hoffmanEval {V : Type*} [AddCommGroup V] [Module ℚ V] (F : List ℕ → V) :
    HoffmanAlgebra →ₗ[ℚ] V :=
  hoffmanLinearLift fun w : HoffmanWord ↦
    if hw : IsHoffmanOneWord w then F ((hoffmanPosIndexEquiv.symm ⟨w, hw⟩).map PNat.val) else 0

@[simp, grind =]
lemma hoffmanEval_single {V : Type*} [AddCommGroup V] [Module ℚ V] (F : List ℕ → V)
    (w : HoffmanWord) (c : ℚ) :
    hoffmanEval F (MonoidAlgebra.single w c) =
      c • if hw : IsHoffmanOneWord w then
            F ((hoffmanPosIndexEquiv.symm ⟨w, hw⟩).map PNat.val) else 0 :=
  hoffmanLinearLift_single _ w c

@[simp, grind =]
lemma hoffmanEval_one {V : Type*} [AddCommGroup V] [Module ℚ V] (F : List ℕ → V) :
    hoffmanEval F 1 = F [] := by
  change hoffmanEval F (MonoidAlgebra.single 1 1) = F []
  rw [hoffmanEval_single, one_smul, dite_eq_left isHoffmanOneWord_one]; rfl

@[grind =]
lemma hoffmanEval_wordOfIndex {V : Type*} [AddCommGroup V] [Module ℚ V] (F : List ℕ → V)
    {k : List ℕ} (hk : ∀ c ∈ k, 1 ≤ c) :
    hoffmanEval F (MonoidAlgebra.single (hoffmanWordOfIndex k) 1) = F k := by
  rw [hoffmanEval_single, one_smul, dite_eq_left (isHoffmanOneWord_wordOfIndex k)]
  let pk : List ℕ+ := k.pmap (fun c hc ↦ ⟨c, hc⟩) hk
  have hpk : pk.map PNat.val = k := map_val_pmap_pnat hk
  have hsub : (⟨hoffmanWordOfIndex k, isHoffmanOneWord_wordOfIndex k⟩ :
      {w : HoffmanWord // IsHoffmanOneWord w}) = hoffmanPosIndexEquiv pk :=
    Subtype.ext (by simp [hoffmanPosIndexEquiv_apply, hpk])
  rw [hsub, Equiv.symm_apply_apply, hpk]

@[simp, grind =]
lemma hoffmanEval_hoffmanZ {V : Type*} [AddCommGroup V] [Module ℚ V] (F : List ℕ → V)
    {k : ℕ} (hk : 1 ≤ k) :
    hoffmanEval F (hoffmanZ k) = F [k] := by
  have hxpow : hoffmanX ^ (k - 1) = MonoidAlgebra.single (FreeMonoid.of .x ^ (k - 1)) 1 := by
    rw [hoffmanX_def, MonoidAlgebra.single_pow, one_pow]
  have hsingle : hoffmanZ k = MonoidAlgebra.single (hoffmanWordOfIndex [k]) 1 := by
    rw [hoffmanZ_def, hoffmanY_def, hxpow, MonoidAlgebra.single_mul_single, one_mul,
      hoffmanWordOfIndex_cons, hoffmanWordOfIndex_nil, mul_one]
  rw [hsingle]; exact hoffmanEval_wordOfIndex F (by simpa using hk)

/-- Uniqueness of `hoffmanEval F` on $\mathfrak{H}^1$: any $\mathbb{Q}$-linear map
$g : \mathfrak{H}^1 \to V$ agreeing with $F$ on all positive index words coincides with the
restriction of `hoffmanEval F` to $\mathfrak{H}^1$. -/
theorem hoffmanEval_unique_on_hoffmanOne {V : Type*} [AddCommGroup V] [Module ℚ V]
    (F : List ℕ → V) (g : HoffmanOne →ₗ[ℚ] V)
    (hg : ∀ ks : List ℕ+,
      g ⟨MonoidAlgebra.single (hoffmanWordOfIndex (ks.map PNat.val)) 1,
          single_mem_hoffmanOne (isHoffmanOneWord_wordOfIndex _) 1⟩ = F (ks.map PNat.val)) :
    g = (hoffmanEval F).comp HoffmanOne.subtype := by
  ext ⟨f, hf⟩
  have hdecomp : (⟨f, hf⟩ : HoffmanOne) =
      ∑ w ∈ f.coeff.support.attach, f.coeff w.val •
        (⟨MonoidAlgebra.single w.val 1, single_mem_hoffmanOne
            (mem_hoffmanOne_iff.mp hf w.val
                (Finsupp.mem_support_iff.mp w.property)) 1⟩ : HoffmanOne) := by
    apply Subtype.ext; rw [Submodule.coe_sum]; change f = _
    conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f, Finsupp.sum, ← Finset.sum_attach]
    exact Finset.sum_congr rfl fun w _ ↦ by simp [MonoidAlgebra.smul_single]
  rw [hdecomp, map_sum, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [map_smul, map_smul]; congr 1
  have hw : IsHoffmanOneWord w.val :=
      mem_hoffmanOne_iff.mp hf w.val (Finsupp.mem_support_iff.mp w.property)
  let ks := hoffmanPosIndexEquiv.symm ⟨w.val, hw⟩
  have hks : hoffmanWordOfIndex (ks.map PNat.val) = w.val :=
    congr_arg Subtype.val (hoffmanPosIndexEquiv.apply_symm_apply ⟨w.val, hw⟩)
  have hsub : (⟨MonoidAlgebra.single w.val 1, single_mem_hoffmanOne hw 1⟩ : HoffmanOne) =
      ⟨MonoidAlgebra.single (hoffmanWordOfIndex (ks.map PNat.val)) 1,
        single_mem_hoffmanOne (isHoffmanOneWord_wordOfIndex _) 1⟩ := Subtype.ext (by simp [hks])
  rw [hsub, hg ks]; simp only [LinearMap.comp_apply, Submodule.coe_subtype]
  exact (hoffmanEval_wordOfIndex F fun c hc ↦ by
    rcases List.mem_map.mp hc with ⟨p, _, rfl⟩; exact p.pos).symm

/-- Word-level reversal on $\mathfrak{H}^1$ words: $1 \mapsto 1$, $y \cdot u \mapsto y \cdot
u^{\mathrm{rev}}$ (sending $y x^{k_1-1} \cdots y x^{k_r-1}$ to $y x^{k_r-1} \cdots y x^{k_1-1}$),
and $x \cdot u \mapsto 1$ (unused outside $\mathfrak{H}^1$). -/
def hoffmanOneWordRev (w : HoffmanWord) : HoffmanWord :=
  match w.toList with
  | [] => 1
  | .x :: _ => 1
  | .y :: rest => FreeMonoid.of .y * FreeMonoid.ofList rest.reverse

@[simp] lemma hoffmanOneWordRev_one : hoffmanOneWordRev 1 = 1 := rfl

@[simp] lemma hoffmanOneWordRev_y_mul (u : HoffmanWord) :
    hoffmanOneWordRev (FreeMonoid.of .y * u) =
      FreeMonoid.of .y * FreeMonoid.ofList u.toList.reverse := rfl

lemma isHoffmanOneWord_rev {w : HoffmanWord} (hw : IsHoffmanOneWord w) :
    IsHoffmanOneWord (hoffmanOneWordRev w) := by
  rcases hw with rfl | hy
  · exact isHoffmanOneWord_one
  · cases h : w.toList with
    | nil => simp [h] at hy
    | cons a rest =>
      simp only [h, List.head?_cons, Option.some.injEq] at hy; subst hy
      simp [hoffmanOneWordRev, h]

lemma hoffmanOneWordRev_length {w : HoffmanWord} (hw : IsHoffmanOneWord w) :
    (hoffmanOneWordRev w).toList.length = w.toList.length := by
  rcases hw with rfl | hy
  · rfl
  · cases h : w.toList with
    | nil => simp [h] at hy
    | cons a rest =>
      simp only [h, List.head?_cons, Option.some.injEq] at hy; subst hy
      simp [hoffmanOneWordRev, h, FreeMonoid.toList_mul]

lemma hoffmanOneWordRev_involutive {w : HoffmanWord} (hw : IsHoffmanOneWord w) :
    hoffmanOneWordRev (hoffmanOneWordRev w) = w := by
  rcases hw with rfl | hy
  · rfl
  · cases h : w.toList with
    | nil => simp [h] at hy
    | cons a rest =>
      simp only [h, List.head?_cons, Option.some.injEq] at hy; subst hy
      apply FreeMonoid.toListEquiv.injective
      change (hoffmanOneWordRev (hoffmanOneWordRev w)).toList = w.toList
      simp [hoffmanOneWordRev, h, FreeMonoid.toList_mul]

lemma hoffmanOneWordRev_mul {u v : HoffmanWord} (hu : IsHoffmanOneWord u)
    (hv : IsHoffmanOneWord v) :
    hoffmanOneWordRev (u * v) = hoffmanOneWordRev v * hoffmanOneWordRev u := by
  rcases hu with rfl | huy
  · simp
  · rcases hv with rfl | hvy
    · simp
    · cases hu' : u.toList with
      | nil => simp [hu'] at huy
      | cons a us =>
        simp only [hu', List.head?_cons, Option.some.injEq] at huy; subst huy
        cases hv' : v.toList with
        | nil => simp [hv'] at hvy
        | cons b vs =>
          simp only [hv', List.head?_cons, Option.some.injEq] at hvy; subst hvy
          apply FreeMonoid.toListEquiv.injective
          change (hoffmanOneWordRev (u * v)).toList =
            (hoffmanOneWordRev v * hoffmanOneWordRev u).toList
          simp [hoffmanOneWordRev, FreeMonoid.toList_mul, hu', hv']

lemma hoffmanOneWordRev_wordOfIndex (k : List ℕ) :
    hoffmanOneWordRev (hoffmanWordOfIndex k) = hoffmanWordOfIndex k.reverse := by
  induction k with
  | nil => rfl
  | cons a ks ih =>
    rw [List.reverse_cons, hoffmanWordOfIndex_append, ← ih]
    have h1 : hoffmanWordOfIndex (a :: ks) = hoffmanWordOfIndex [a] * hoffmanWordOfIndex ks := by
      simp [hoffmanWordOfIndex_cons]
    rw [h1, hoffmanOneWordRev_mul (isHoffmanOneWord_wordOfIndex [a])
      (isHoffmanOneWord_wordOfIndex ks)]
    congr 1; apply FreeMonoid.toListEquiv.injective
    change (hoffmanOneWordRev (hoffmanWordOfIndex [a])).toList = (hoffmanWordOfIndex [a]).toList
    simp [hoffmanWordOfIndex_cons, hoffmanOneWordRev, FreeMonoid.toList_mul, toList_of_x_pow]

/-- Signed index-reversal $\rho : \mathfrak{H} \to \mathfrak{H}$, sending $1 \mapsto 1$,
$y u \mapsto (-1)^{1 + |u|} y u^{\mathrm{rev}}$, and $x u \mapsto 0$. -/
noncomputable def hoffmanSignedRev : HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra :=
  hoffmanLinearLift fun w : HoffmanWord ↦
    if IsHoffmanOneWord w then
      ((-1 : ℚ) ^ w.toList.length) • MonoidAlgebra.single (hoffmanOneWordRev w) 1
    else 0

@[simp, grind =]
lemma hoffmanSignedRev_single (w : HoffmanWord) (c : ℚ) :
    hoffmanSignedRev (MonoidAlgebra.single w c) =
      if IsHoffmanOneWord w then
        MonoidAlgebra.single (hoffmanOneWordRev w) (c * (-1 : ℚ) ^ w.toList.length)
      else 0 := by
  rw [hoffmanSignedRev, hoffmanLinearLift_single]
  split_ifs with h
  · simp [MonoidAlgebra.smul_single]
  · simp

@[simp]
lemma hoffmanSignedRev_one : hoffmanSignedRev 1 = 1 := by
  change hoffmanSignedRev (MonoidAlgebra.single 1 1) = MonoidAlgebra.single 1 1; simp

lemma hoffmanSignedRev_mem_hoffmanOne (f : HoffmanAlgebra) :
    hoffmanSignedRev f ∈ HoffmanOne := by
  rw [← MonoidAlgebra.sum_coeff_single f, map_finsuppSum]
  refine Submodule.sum_mem _ fun w _ ↦ ?_
  dsimp only; rw [hoffmanSignedRev_single]
  split_ifs with hw
  · exact single_mem_hoffmanOne (isHoffmanOneWord_rev hw) _
  · exact Submodule.zero_mem _

/-- $\rho$ is an involution on $\mathfrak{H}^1$: $\rho(\rho(f)) = f$ for all
$f \in \mathfrak{H}^1$. -/
theorem hoffmanSignedRev_involutive {f : HoffmanAlgebra} (hf : f ∈ HoffmanOne) :
    hoffmanSignedRev (hoffmanSignedRev f) = f := by
  rw [← MonoidAlgebra.sum_coeff_single f, map_finsuppSum, map_finsuppSum]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  dsimp only
  have h1 : IsHoffmanOneWord w := mem_hoffmanOne_iff.mp hf w (Finsupp.mem_support_iff.mp hw)
  rw [hoffmanSignedRev_single, ite_eq_left h1, hoffmanSignedRev_single,
    ite_eq_left (isHoffmanOneWord_rev h1), hoffmanOneWordRev_involutive h1,
    hoffmanOneWordRev_length h1, mul_assoc, ← mul_pow]; simp

/-- $\rho$ is an anti-homomorphism for concatenation on $\mathfrak{H}^1$:
$\rho(u v) = \rho(v) \rho(u)$ for all $u, v \in \mathfrak{H}^1$. -/
theorem hoffmanSignedRev_mul {u v : HoffmanAlgebra} (hu : u ∈ HoffmanOne)
    (hv : v ∈ HoffmanOne) :
    hoffmanSignedRev (u * v) = hoffmanSignedRev v * hoffmanSignedRev u := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single u, ← MonoidAlgebra.sum_coeff_single v]
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single u, ← MonoidAlgebra.sum_coeff_single v]
  simp only [Finsupp.sum, Finset.sum_mul, Finset.mul_sum, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
  have ha1 : IsHoffmanOneWord a := mem_hoffmanOne_iff.mp hu a (Finsupp.mem_support_iff.mp ha)
  have hb1 : IsHoffmanOneWord b := mem_hoffmanOne_iff.mp hv b (Finsupp.mem_support_iff.mp hb)
  rw [MonoidAlgebra.single_mul_single, hoffmanSignedRev_single,
    ite_eq_left (isHoffmanOneWord_mul ha1 hb1), hoffmanSignedRev_single, ite_eq_left hb1,
    hoffmanSignedRev_single, ite_eq_left ha1, MonoidAlgebra.single_mul_single,
    hoffmanOneWordRev_mul ha1 hb1, FreeMonoid.toList_mul, List.length_append, pow_add]
  congr 1; ring

end HoffmanWords

/-! ### Section 2: Shuffle Product and Harmonic Stuffle Product -/

section ShuffleAndStuffle

/-- Helper lifting a binary map on Hoffman words to a $\mathbb{Q}$-bilinear map on
`HoffmanAlgebra`. -/
noncomputable def hoffmanBilinearLift {V : Type*} [AddCommGroup V] [Module ℚ V]
    (B : HoffmanWord → HoffmanWord → V) :
    HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra →ₗ[ℚ] V :=
  hoffmanLinearLift fun u ↦ hoffmanLinearLift fun v ↦ B u v

@[simp]
lemma hoffmanBilinearLift_single {V : Type*} [AddCommGroup V] [Module ℚ V]
    (B : HoffmanWord → HoffmanWord → V) (u v : HoffmanWord) (c d : ℚ) :
    hoffmanBilinearLift B (MonoidAlgebra.single u c) (MonoidAlgebra.single v d) =
      (c * d) • B u v := by
  rw [hoffmanBilinearLift, hoffmanLinearLift_single, LinearMap.smul_apply,
    hoffmanLinearLift_single, smul_smul]

private lemma hoffmanLinear_eq_of_single {V : Type*} [AddCommGroup V] [Module ℚ V]
    {L₁ L₂ : HoffmanAlgebra →ₗ[ℚ] V}
    (h : ∀ u, L₁ (MonoidAlgebra.single u 1) = L₂ (MonoidAlgebra.single u 1)) : L₁ = L₂ := by
  ext u; exact h u

private lemma hoffmanBilinear_eq_of_single {V : Type*} [AddCommGroup V] [Module ℚ V]
    {B₁ B₂ : HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra →ₗ[ℚ] V}
    (h : ∀ u v, B₁ (MonoidAlgebra.single u 1) (MonoidAlgebra.single v 1) =
      B₂ (MonoidAlgebra.single u 1) (MonoidAlgebra.single v 1)) : B₁ = B₂ :=
  hoffmanLinear_eq_of_single fun u ↦ hoffmanLinear_eq_of_single fun v ↦ h u v

private lemma submodule_list_sum_mem {M : Type*} [AddCommGroup M] [Module ℚ M]
    (S : Submodule ℚ M) {l : List M} (hl : ∀ z ∈ l, z ∈ S) : l.sum ∈ S := by
  induction l with
  | nil => exact S.zero_mem
  | cons z zs ih =>
    exact S.add_mem (hl z List.mem_cons_self) (ih fun w hw ↦ hl w (List.mem_cons_of_mem z hw))

private lemma list_mul_sum {R : Type*} [Semiring R] (r : R) (L : List R) :
    r * L.sum = (L.map (r * ·)).sum := by
  induction L with
  | nil => simp
  | cons a as ih => simp [mul_add, ih]

/-- List-level shuffle of two letter lists, returning the list of all shuffled words with
multiplicities. -/
def listShuffle : List HoffmanLetter → List HoffmanLetter → List (List HoffmanLetter)
  | [], v => [v]
  | a :: u, [] => [a :: u]
  | a :: u, b :: v =>
      (listShuffle u (b :: v)).map (a :: ·) ++ (listShuffle (a :: u) v).map (b :: ·)

@[simp]
lemma listShuffle_nil_left (v : List HoffmanLetter) : listShuffle [] v = [v] := by
  unfold listShuffle; rfl

@[simp]
lemma listShuffle_nil_right (u : List HoffmanLetter) : listShuffle u [] = [u] := by
  cases u <;> (unfold listShuffle; rfl)

@[simp]
lemma listShuffle_cons_cons (a b : HoffmanLetter) (u v : List HoffmanLetter) :
    listShuffle (a :: u) (b :: v) =
      (listShuffle u (b :: v)).map (a :: ·) ++ (listShuffle (a :: u) v).map (b :: ·) := by
  conv_lhs => unfold listShuffle

/-- Word-level shuffle of two Hoffman words as a list of Hoffman words with multiplicities. -/
def wordShuffle (u v : HoffmanWord) : List HoffmanWord :=
  (listShuffle u.toList v.toList).map FreeMonoid.ofList

lemma wordShuffle_def (u v : HoffmanWord) :
    wordShuffle u v = (listShuffle u.toList v.toList).map FreeMonoid.ofList := rfl

@[simp] lemma wordShuffle_one_left (v : HoffmanWord) : wordShuffle 1 v = [v] := by
  simp [wordShuffle]

@[simp] lemma wordShuffle_one_right (u : HoffmanWord) : wordShuffle u 1 = [u] := by
  simp [wordShuffle]

lemma wordShuffle_of_mul (a b : HoffmanLetter) (u v : HoffmanWord) :
    wordShuffle (FreeMonoid.of a * u) (FreeMonoid.of b * v) =
      (wordShuffle u (FreeMonoid.of b * v)).map (FreeMonoid.of a * ·) ++
        (wordShuffle (FreeMonoid.of a * u) v).map (FreeMonoid.of b * ·) := by
  simp [wordShuffle, List.map_map, Function.comp_def, FreeMonoid.ofList_cons]

private lemma listShuffle_perm (u v : List HoffmanLetter) :
    List.Perm (listShuffle u v) (listShuffle v u) := by
  induction u generalizing v with
  | nil => simp
  | cons a u ihu =>
    induction v with
    | nil => simp
    | cons b v ihv =>
      rw [listShuffle_cons_cons, listShuffle_cons_cons]
      exact (List.perm_append_comm).trans ((ihv.map (b :: ·)).append ((ihu (b :: v)).map (a :: ·)))

private lemma mem_listShuffle_head {u v w : List HoffmanLetter} (hw : w ∈ listShuffle u v)
    {a : HoffmanLetter} (ha : w.head? = some a) :
    u.head? = some a ∨ v.head? = some a := by
  cases u with
  | nil => simp only [listShuffle_nil_left, List.mem_singleton] at hw; exact Or.inr (hw ▸ ha)
  | cons c us =>
    cases v with
    | nil => simp only [listShuffle_nil_right, List.mem_singleton] at hw; exact Or.inl (hw ▸ ha)
    | cons d vs =>
      simp only [listShuffle_cons_cons, List.mem_append, List.mem_map] at hw
      rcases hw with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · simp only [List.head?_cons, Option.some.injEq] at ha; exact Or.inl (ha ▸ rfl)
      · simp only [List.head?_cons, Option.some.injEq] at ha; exact Or.inr (ha ▸ rfl)

private lemma listShuffle_ne_nil_of_cons_left (c : HoffmanLetter) (us vs : List HoffmanLetter)
    {z : List HoffmanLetter} (hz : z ∈ listShuffle (c :: us) vs) : z ≠ [] := by
  cases vs with
  | nil => rw [listShuffle_nil_right, List.mem_singleton] at hz; exact hz ▸ List.cons_ne_nil _ _
  | cons d vs' =>
    simp only [listShuffle_cons_cons, List.mem_append, List.mem_map] at hz
    rcases hz with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact List.cons_ne_nil _ _

private lemma mem_listShuffle_getLast {u v w : List HoffmanLetter} (hw : w ∈ listShuffle u v)
    {a : HoffmanLetter} (ha : w.getLast? = some a) :
    u.getLast? = some a ∨ v.getLast? = some a := by
  induction u generalizing v w with
  | nil => simp only [listShuffle_nil_left, List.mem_singleton] at hw; exact Or.inr (hw ▸ ha)
  | cons c us ihu =>
    induction v generalizing w with
    | nil => simp only [listShuffle_nil_right, List.mem_singleton] at hw; exact Or.inl (hw ▸ ha)
    | cons d vs ihv =>
      simp only [listShuffle_cons_cons, List.mem_append, List.mem_map] at hw
      rcases hw with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
      · have hzne : z ≠ [] := listShuffle_ne_nil_of_cons_left d vs us
          ((listShuffle_perm us (d :: vs)).subset hz)
        cases hz_eq : z with
        | nil => exact absurd hz_eq hzne
        | cons _ _ =>
          rcases ihu hz (by rw [hz_eq] at ha ⊢; simpa using ha) with hu_l | hv_l
          · refine Or.inl ?_; cases us with | nil => simp at hu_l | cons _ _ => simpa using hu_l
          · exact Or.inr hv_l
      · have hzne : z ≠ [] := listShuffle_ne_nil_of_cons_left c us vs hz
        cases hz_eq : z with
        | nil => exact absurd hz_eq hzne
        | cons _ _ =>
          rcases ihv hz (by rw [hz_eq] at ha ⊢; simpa using ha) with hu_l | hv_l
          · exact Or.inl hu_l
          · refine Or.inr ?_; cases vs with | nil => simp at hv_l | cons _ _ => simpa using hv_l

lemma isHoffmanOneWord_of_mem_wordShuffle {u v w : HoffmanWord}
    (hu : IsHoffmanOneWord u) (hv : IsHoffmanOneWord v) (hw : w ∈ wordShuffle u v) :
    IsHoffmanOneWord w := by
  rcases List.mem_map.mp hw with ⟨l, hl, rfl⟩
  cases h : l with
  | nil => exact isHoffmanOneWord_one
  | cons a rest =>
    rw [h] at hl
    rcases mem_listShuffle_head hl (a := a) rfl with hu_h | hv_h
    · rcases hu with rfl | huy
      · simp at hu_h
      · rw [hu_h] at huy; injection huy with ha; exact ha ▸ Or.inr rfl
    · rcases hv with rfl | hvy
      · simp at hv_h
      · rw [hv_h] at hvy; injection hvy with ha; exact ha ▸ Or.inr rfl

lemma isHoffmanZeroWord_of_mem_wordShuffle {u v w : HoffmanWord}
    (hu : IsHoffmanZeroWord u) (hv : IsHoffmanZeroWord v) (hw : w ∈ wordShuffle u v) :
    IsHoffmanZeroWord w := by
  have hw1 := isHoffmanOneWord_of_mem_wordShuffle (isHoffmanZeroWord_imp_one hu)
    (isHoffmanZeroWord_imp_one hv) hw
  rcases List.mem_map.mp hw with ⟨l, hl, rfl⟩
  cases h : l with
  | nil => exact isHoffmanZeroWord_one
  | cons a rest =>
    subst h
    refine hw1.elim Or.inl fun hy ↦ Or.inr ⟨hy, ?_⟩
    have hb : (a :: rest).getLast? = some ((a :: rest).getLast (List.cons_ne_nil a rest)) :=
      List.getLast?_eq_some_getLast _
    rcases mem_listShuffle_getLast hl hb with hu_l | hv_l
    · rcases hu with rfl | ⟨_, hux⟩
      · simp at hu_l
      · rw [hu_l] at hux; injection hux with hbx; exact hbx ▸ hb
    · rcases hv with rfl | ⟨_, hvx⟩
      · simp at hv_l
      · rw [hv_l] at hvx; injection hvx with hbx; exact hbx ▸ hb

/-- The $\mathbb{Q}$-bilinear shuffle product $\mathrm{sh} : \mathfrak{H} \to \mathfrak{H} \to
\mathfrak{H}$ defined recursively on words by $1 \mathbin{\mathrm{sh}} v = v$,
$u \mathbin{\mathrm{sh}} 1 = u$, and $(a u) \mathbin{\mathrm{sh}} (b v) =
a(u \mathbin{\mathrm{sh}} b v) + b(a u \mathbin{\mathrm{sh}} v)$. -/
noncomputable def hoffmanShuffle : HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra :=
  hoffmanBilinearLift fun u v ↦
    ((wordShuffle u v).map fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum

@[simp, grind =]
lemma hoffmanShuffle_single (u v : HoffmanWord) (c d : ℚ) :
    hoffmanShuffle (MonoidAlgebra.single u c) (MonoidAlgebra.single v d) =
      (c * d) • ((wordShuffle u v).map fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum :=
  hoffmanBilinearLift_single _ u v c d

@[simp]
lemma hoffmanShuffle_one_left (f : HoffmanAlgebra) : hoffmanShuffle 1 f = f :=
  LinearMap.congr_fun (hoffmanLinear_eq_of_single (L₁ := hoffmanShuffle 1) (L₂ := LinearMap.id)
    fun v ↦ by change hoffmanShuffle (MonoidAlgebra.single 1 1) _ = _; simp) f

@[simp]
lemma hoffmanShuffle_one_right (f : HoffmanAlgebra) : hoffmanShuffle f 1 = f :=
  LinearMap.congr_fun (hoffmanLinear_eq_of_single (L₁ := hoffmanShuffle.flip 1) (L₂ := LinearMap.id)
    fun u ↦ by change hoffmanShuffle _ (MonoidAlgebra.single 1 1) = _; simp) f

lemma hoffmanShuffle_of_mul_single (a b : HoffmanLetter) (u v : HoffmanWord) :
    hoffmanShuffle (MonoidAlgebra.single (FreeMonoid.of a * u) 1)
        (MonoidAlgebra.single (FreeMonoid.of b * v) 1) =
      MonoidAlgebra.single (FreeMonoid.of a) 1 *
          hoffmanShuffle (MonoidAlgebra.single u 1)
            (MonoidAlgebra.single (FreeMonoid.of b * v) 1) +
        MonoidAlgebra.single (FreeMonoid.of b) 1 *
          hoffmanShuffle (MonoidAlgebra.single (FreeMonoid.of a * u) 1)
            (MonoidAlgebra.single v 1) := by
  simp only [hoffmanShuffle_single, mul_one, one_smul, wordShuffle_of_mul, List.map_append,
    List.sum_append]
  congr 1 <;>
    (rw [list_mul_sum, List.map_map, List.map_map]; congr 1
     exact List.map_congr_left fun w _ ↦ by simp [MonoidAlgebra.single_mul_single])

lemma hoffmanShuffle_of_mul_left (a b : HoffmanLetter) (u : HoffmanWord) (g : HoffmanAlgebra) :
    hoffmanShuffle (MonoidAlgebra.single (FreeMonoid.of a * u) 1)
        (MonoidAlgebra.single (FreeMonoid.of b) 1 * g) =
      MonoidAlgebra.single (FreeMonoid.of a) 1 *
          hoffmanShuffle (MonoidAlgebra.single u 1)
            (MonoidAlgebra.single (FreeMonoid.of b) 1 * g) +
        MonoidAlgebra.single (FreeMonoid.of b) 1 *
          hoffmanShuffle (MonoidAlgebra.single (FreeMonoid.of a * u) 1) g := by
  refine LinearMap.congr_fun (hoffmanLinear_eq_of_single
    (L₁ := (hoffmanShuffle (MonoidAlgebra.single (FreeMonoid.of a * u) 1)).comp
      (LinearMap.mulLeft ℚ (MonoidAlgebra.single (FreeMonoid.of b) 1)))
    (L₂ := (LinearMap.mulLeft ℚ (MonoidAlgebra.single (FreeMonoid.of a) 1)).comp
        ((hoffmanShuffle (MonoidAlgebra.single u 1)).comp
          (LinearMap.mulLeft ℚ (MonoidAlgebra.single (FreeMonoid.of b) 1))) +
      (LinearMap.mulLeft ℚ (MonoidAlgebra.single (FreeMonoid.of b) 1)).comp
        (hoffmanShuffle (MonoidAlgebra.single (FreeMonoid.of a * u) 1))) fun v ↦ ?_) g
  dsimp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.mulLeft_apply]
  rw [MonoidAlgebra.single_mul_single, one_mul, hoffmanShuffle_of_mul_single]

lemma hoffmanShuffle_of_mul_right (a b : HoffmanLetter) (f : HoffmanAlgebra) (v : HoffmanWord) :
    hoffmanShuffle (MonoidAlgebra.single (FreeMonoid.of a) 1 * f)
        (MonoidAlgebra.single (FreeMonoid.of b * v) 1) =
      MonoidAlgebra.single (FreeMonoid.of a) 1 *
          hoffmanShuffle f (MonoidAlgebra.single (FreeMonoid.of b * v) 1) +
        MonoidAlgebra.single (FreeMonoid.of b) 1 *
          hoffmanShuffle (MonoidAlgebra.single (FreeMonoid.of a) 1 * f)
            (MonoidAlgebra.single v 1) := by
  refine LinearMap.congr_fun (hoffmanLinear_eq_of_single
    (L₁ := (hoffmanShuffle.flip (MonoidAlgebra.single (FreeMonoid.of b * v) 1)).comp
      (LinearMap.mulLeft ℚ (MonoidAlgebra.single (FreeMonoid.of a) 1)))
    (L₂ := (LinearMap.mulLeft ℚ (MonoidAlgebra.single (FreeMonoid.of a) 1)).comp
        (hoffmanShuffle.flip (MonoidAlgebra.single (FreeMonoid.of b * v) 1)) +
      (LinearMap.mulLeft ℚ (MonoidAlgebra.single (FreeMonoid.of b) 1)).comp
        ((hoffmanShuffle.flip (MonoidAlgebra.single v 1)).comp
          (LinearMap.mulLeft ℚ (MonoidAlgebra.single (FreeMonoid.of a) 1))))
    fun u ↦ ?_) f
  dsimp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.flip_apply,
    LinearMap.mulLeft_apply]
  rw [MonoidAlgebra.single_mul_single, one_mul, hoffmanShuffle_of_mul_single]

/-- Commutativity of the shuffle product on $\mathfrak{H}$. -/
theorem hoffmanShuffle_comm (f g : HoffmanAlgebra) :
    hoffmanShuffle f g = hoffmanShuffle g f :=
  LinearMap.congr_fun (LinearMap.congr_fun (hoffmanBilinear_eq_of_single (B₂ := hoffmanShuffle.flip)
    fun u v ↦ by
      simp only [LinearMap.flip_apply, hoffmanShuffle_single, mul_one, one_smul]
      exact (((listShuffle_perm u.toList v.toList).map FreeMonoid.ofList).map
        fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum_eq) f) g

private lemma hoffmanShuffle_assoc_single (u v w : HoffmanWord) :
    hoffmanShuffle (hoffmanShuffle (MonoidAlgebra.single u 1) (MonoidAlgebra.single v 1))
        (MonoidAlgebra.single w 1) =
      hoffmanShuffle (MonoidAlgebra.single u 1)
        (hoffmanShuffle (MonoidAlgebra.single v 1) (MonoidAlgebra.single w 1)) := by
  induction u using FreeMonoid.inductionOn' generalizing v w with
  | one => change hoffmanShuffle (hoffmanShuffle 1 _) _ = hoffmanShuffle 1 _; simp
  | of_mul a u ihu =>
    induction v using FreeMonoid.inductionOn' generalizing w with
    | one =>
      change hoffmanShuffle (hoffmanShuffle _ 1) _ = hoffmanShuffle _ (hoffmanShuffle 1 _); simp
    | of_mul b v ihv =>
      induction w using FreeMonoid.inductionOn' with
      | one =>
        change hoffmanShuffle _ 1 = hoffmanShuffle _ (hoffmanShuffle _ 1); simp
      | of_mul c w ihw =>
        have hau := congrArg (MonoidAlgebra.single (FreeMonoid.of a) 1 * ·)
          (ihu (FreeMonoid.of b * v) (FreeMonoid.of c * w))
        conv_rhs at hau => rw [hoffmanShuffle_of_mul_single b c v w, map_add, mul_add]
        have hcw := congrArg (MonoidAlgebra.single (FreeMonoid.of c) 1 * ·) ihw
        conv_lhs at hcw => rw [hoffmanShuffle_of_mul_single a b u v, LinearMap.map_add₂, mul_add]
        conv_lhs =>
          rw [hoffmanShuffle_of_mul_single a b u v, LinearMap.map_add₂,
            hoffmanShuffle_of_mul_right a c _ w, hoffmanShuffle_of_mul_right b c _ w, hau, ihv]
        conv_rhs =>
          rw [hoffmanShuffle_of_mul_single b c v w, map_add,
            hoffmanShuffle_of_mul_left a b u _, hoffmanShuffle_of_mul_left a c u _, ← hcw]
        abel

/-- Associativity of the shuffle product on $\mathfrak{H}$. -/
theorem hoffmanShuffle_assoc (f g h : HoffmanAlgebra) :
    hoffmanShuffle (hoffmanShuffle f g) h = hoffmanShuffle f (hoffmanShuffle g h) := by
  refine LinearMap.congr_fun (hoffmanLinear_eq_of_single
    (L₁ := (hoffmanShuffle.flip h).comp (hoffmanShuffle f))
    (L₂ := (hoffmanShuffle f).comp (hoffmanShuffle.flip h)) fun v ↦ ?_) g
  refine LinearMap.congr_fun (hoffmanLinear_eq_of_single
    (L₁ := (hoffmanShuffle.flip h).comp (hoffmanShuffle.flip (MonoidAlgebra.single v 1)))
    (L₂ := hoffmanShuffle.flip (hoffmanShuffle (MonoidAlgebra.single v 1) h)) fun u ↦ ?_) f
  refine LinearMap.congr_fun (hoffmanLinear_eq_of_single
    (L₁ := hoffmanShuffle (hoffmanShuffle (MonoidAlgebra.single u 1) (MonoidAlgebra.single v 1)))
    (L₂ := (hoffmanShuffle (MonoidAlgebra.single u 1)).comp
      (hoffmanShuffle (MonoidAlgebra.single v 1))) fun w ↦ ?_) h
  exact hoffmanShuffle_assoc_single u v w

/-- Closure of $\mathfrak{H}^1$ under the shuffle product. -/
theorem hoffmanShuffle_mem_hoffmanOne {f g : HoffmanAlgebra} (hf : f ∈ HoffmanOne)
    (hg : g ∈ HoffmanOne) : hoffmanShuffle f g ∈ HoffmanOne := by
  rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun v hv ↦ Submodule.sum_mem _ fun u hu ↦ ?_
  rw [hoffmanShuffle_single]
  refine Submodule.smul_mem _ _ (submodule_list_sum_mem _ fun z hz ↦ ?_)
  rcases List.mem_map.mp hz with ⟨w, hw, rfl⟩
  exact single_mem_hoffmanOne
    (isHoffmanOneWord_of_mem_wordShuffle
      (mem_hoffmanOne_iff.mp hf u (Finsupp.mem_support_iff.mp hu))
      (mem_hoffmanOne_iff.mp hg v (Finsupp.mem_support_iff.mp hv)) hw) 1

/-- Closure of $\mathfrak{H}^0$ under the shuffle product. -/
theorem hoffmanShuffle_mem_hoffmanZero {f g : HoffmanAlgebra} (hf : f ∈ HoffmanZero)
    (hg : g ∈ HoffmanZero) : hoffmanShuffle f g ∈ HoffmanZero := by
  rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun v hv ↦ Submodule.sum_mem _ fun u hu ↦ ?_
  rw [hoffmanShuffle_single]
  refine Submodule.smul_mem _ _ (submodule_list_sum_mem _ fun z hz ↦ ?_)
  rcases List.mem_map.mp hz with ⟨w, hw, rfl⟩
  exact single_mem_hoffmanZero
    (isHoffmanZeroWord_of_mem_wordShuffle
      (mem_hoffmanZero_iff.mp hf u (Finsupp.mem_support_iff.mp hu))
      (mem_hoffmanZero_iff.mp hg v (Finsupp.mem_support_iff.mp hv)) hw) 1

/-- Index-level harmonic stuffle product on positive integer tuples, returning the list of all
stuffled positive integer tuples with multiplicities. -/
def indexStuffle : List ℕ+ → List ℕ+ → List (List ℕ+)
  | [], v => [v]
  | a :: u, [] => [a :: u]
  | a :: u, b :: v =>
      (indexStuffle u (b :: v)).map (a :: ·) ++
        (indexStuffle (a :: u) v).map (b :: ·) ++
        (indexStuffle u v).map ((a + b) :: ·)

@[simp]
lemma indexStuffle_nil_left (v : List ℕ+) : indexStuffle [] v = [v] := by
  unfold indexStuffle; rfl

@[simp]
lemma indexStuffle_nil_right (u : List ℕ+) : indexStuffle u [] = [u] := by
  cases u <;> (unfold indexStuffle; rfl)

@[simp]
lemma indexStuffle_cons_cons (a b : ℕ+) (u v : List ℕ+) :
    indexStuffle (a :: u) (b :: v) =
      (indexStuffle u (b :: v)).map (a :: ·) ++
        (indexStuffle (a :: u) v).map (b :: ·) ++
        (indexStuffle u v).map ((a + b) :: ·) := by
  conv_lhs => unfold indexStuffle

private lemma indexStuffle_perm (u v : List ℕ+) :
    List.Perm (indexStuffle u v) (indexStuffle v u) := by
  induction u generalizing v with
  | nil => simp
  | cons a u ihu =>
    induction v with
    | nil => simp
    | cons b v ihv =>
      rw [indexStuffle_cons_cons, indexStuffle_cons_cons, add_comm a b]
      exact ((List.perm_append_comm).trans
        ((ihv.map (b :: ·)).append ((ihu (b :: v)).map (a :: ·)))).append
        ((ihu v).map ((b + a) :: ·))

private lemma isHoffmanZeroWord_wordOfPosIndex_iff (ks : List ℕ+) :
    IsHoffmanZeroWord (hoffmanWordOfIndex (ks.map PNat.val)) ↔
      ks = [] ∨ ∃ b : ℕ+, ks.getLast? = some b ∧ 2 ≤ b.val := by
  induction ks with
  | nil => simp
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [List.map_cons, List.map_nil, hoffmanWordOfIndex_cons, hoffmanWordOfIndex_nil,
        mul_one, isHoffmanZeroWord_iff, List.cons_ne_self, List.getLast?_singleton,
        Option.some.injEq, exists_eq_left', false_or]
      have hne : FreeMonoid.of HoffmanLetter.y * FreeMonoid.of HoffmanLetter.x ^ (a.val - 1) ≠ 1 :=
        fun h1 ↦ by have := congr_arg FreeMonoid.toList h1; simp [FreeMonoid.toList_mul] at this
      simp only [hne, false_or, FreeMonoid.toList_mul, FreeMonoid.toList_of, toList_of_x_pow,
        List.singleton_append, List.head?_cons, true_and]
      cases h : a.val - 1 with
      | zero => have ha1 : a.val = 1 := by have := a.pos; omega
                simp [ha1]
      | succ m =>
        rw [List.replicate_succ', ← List.cons_append,
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        simp [show 2 ≤ a.val by omega]
    | cons b bs =>
      have hne_w : hoffmanWordOfIndex ((a :: b :: bs).map PNat.val) ≠ 1 := fun h1 ↦ by
        have := congr_arg FreeMonoid.toList h1; simp [FreeMonoid.toList_mul] at this
      have hne_b : hoffmanWordOfIndex ((b :: bs).map PNat.val) ≠ 1 := fun h1 ↦ by
        have := congr_arg FreeMonoid.toList h1; simp [FreeMonoid.toList_mul] at this
      have hlast_ne : (hoffmanWordOfIndex ((b :: bs).map PNat.val)).toList ≠ [] :=
        fun h0 ↦ hne_b (FreeMonoid.toListEquiv.injective h0)
      rw [isHoffmanZeroWord_iff]; simp only [hne_w, false_or]
      rw [isHoffmanZeroWord_iff] at ih; simp only [hne_b, false_or, List.cons_ne_nil] at ih
      have hlast_eq :
          (hoffmanWordOfIndex ((a :: b :: bs).map PNat.val)).toList.getLast? =
            (hoffmanWordOfIndex ((b :: bs).map PNat.val)).toList.getLast? := by
        have hdecomp : (hoffmanWordOfIndex ((a :: b :: bs).map PNat.val)).toList =
            (FreeMonoid.of HoffmanLetter.y * FreeMonoid.of HoffmanLetter.x ^ (a.val - 1)).toList ++
              (hoffmanWordOfIndex ((b :: bs).map PNat.val)).toList := by
          simp [FreeMonoid.toList_mul]
        rw [hdecomp, List.getLast?_append_of_ne_nil _ hlast_ne]
      simp only [show (hoffmanWordOfIndex ((a :: b :: bs).map PNat.val)).toList.head? = some .y by
        simp [FreeMonoid.toList_mul], true_and, hlast_eq, List.cons_ne_nil, false_or]
      simp only [show (hoffmanWordOfIndex ((b :: bs).map PNat.val)).toList.head? = some .y by
        simp [FreeMonoid.toList_mul], true_and] at ih
      rwa [List.getLast?_cons_cons]

private lemma indexStuffle_ne_nil_of_cons_left (a : ℕ+) (u v : List ℕ+)
    {z : List ℕ+} (hz : z ∈ indexStuffle (a :: u) v) : z ≠ [] := by
  cases v with
  | nil => rw [indexStuffle_nil_right, List.mem_singleton] at hz; exact hz ▸ List.cons_ne_nil _ _
  | cons b vs =>
    simp only [indexStuffle_cons_cons, List.mem_append, List.mem_map] at hz
    rcases hz with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> exact List.cons_ne_nil _ _

private lemma mem_indexStuffle_last {u v w : List ℕ+} (hw : w ∈ indexStuffle u v)
    (hu : u = [] ∨ ∃ b : ℕ+, u.getLast? = some b ∧ 2 ≤ b.val)
    (hv : v = [] ∨ ∃ b : ℕ+, v.getLast? = some b ∧ 2 ≤ b.val) :
    w = [] ∨ ∃ b : ℕ+, w.getLast? = some b ∧ 2 ≤ b.val := by
  induction u generalizing v w with
  | nil => simp only [indexStuffle_nil_left, List.mem_singleton] at hw; exact hw ▸ hv
  | cons a u ihu =>
    induction v generalizing w with
    | nil => simp only [indexStuffle_nil_right, List.mem_singleton] at hw; exact hw ▸ hu
    | cons b v ihv =>
      simp only [indexStuffle_cons_cons, List.mem_append, List.mem_map] at hw
      have hu_t : u = [] ∨ ∃ c : ℕ+, u.getLast? = some c ∧ 2 ≤ c.val := by
        cases u with
        | nil => exact Or.inl rfl
        | cons _ _ => rcases hu with h | ⟨c, hc, h2⟩; · simp at h
                      · exact Or.inr ⟨c, by simpa using hc, h2⟩
      have hv_t : v = [] ∨ ∃ c : ℕ+, v.getLast? = some c ∧ 2 ≤ c.val := by
        cases v with
        | nil => exact Or.inl rfl
        | cons _ _ => rcases hv with h | ⟨c, hc, h2⟩; · simp at h
                      · exact Or.inr ⟨c, by simpa using hc, h2⟩
      rcases hw with (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
      · have hzne : z ≠ [] := indexStuffle_ne_nil_of_cons_left b v u
          ((indexStuffle_perm u (b :: v)).subset hz)
        rcases ihu hz hu_t hv with rfl | ⟨c, hc, h2⟩
        · exact absurd rfl hzne
        · cases z with
          | nil => exact absurd rfl hzne
          | cons _ _ => exact Or.inr ⟨c, by simpa using hc, h2⟩
      · have hzne : z ≠ [] := indexStuffle_ne_nil_of_cons_left a u v hz
        rcases ihv hz hv_t with rfl | ⟨c, hc, h2⟩
        · exact absurd rfl hzne
        · cases z with
          | nil => exact absurd rfl hzne
          | cons _ _ => exact Or.inr ⟨c, by simpa using hc, h2⟩
      · refine Or.inr ?_
        rcases ihu hz hu_t hv_t with rfl | ⟨c, hc, h2⟩
        · exact ⟨a + b, rfl, by have := a.pos; have := b.pos; change 2 ≤ a.val + b.val; omega⟩
        · cases z with | nil => simp at hc | cons _ _ => exact ⟨c, by simpa using hc, h2⟩

/-- Word-level harmonic stuffle list (empty if either word is outside $\mathfrak{H}^1$). -/
def wordStuffle (u v : HoffmanWord) : List HoffmanWord :=
  if hu : IsHoffmanOneWord u then
    if hv : IsHoffmanOneWord v then
      (indexStuffle (hoffmanPosIndexEquiv.symm ⟨u, hu⟩)
        (hoffmanPosIndexEquiv.symm ⟨v, hv⟩)).map fun ks ↦ (hoffmanPosIndexEquiv ks).val
    else []
  else []

lemma wordStuffle_of_isHoffmanOneWord {u v : HoffmanWord}
    (hu : IsHoffmanOneWord u) (hv : IsHoffmanOneWord v) :
    wordStuffle u v =
      (indexStuffle (hoffmanPosIndexEquiv.symm ⟨u, hu⟩)
        (hoffmanPosIndexEquiv.symm ⟨v, hv⟩)).map fun ks ↦ (hoffmanPosIndexEquiv ks).val := by
  simp [wordStuffle, dite_eq_left hu, dite_eq_left hv]

/-- The $\mathbb{Q}$-bilinear harmonic stuffle product $* : \mathfrak{H} \to \mathfrak{H} \to
\mathfrak{H}$, vanishing outside $\mathfrak{H}^1$ and acting on positive index words via
`indexStuffle`. -/
noncomputable def hoffmanStuffle : HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra :=
  hoffmanBilinearLift fun u v ↦
    ((wordStuffle u v).map fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum

@[simp, grind =]
lemma hoffmanStuffle_single (u v : HoffmanWord) (c d : ℚ) :
    hoffmanStuffle (MonoidAlgebra.single u c) (MonoidAlgebra.single v d) =
      (c * d) • ((wordStuffle u v).map fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum :=
  hoffmanBilinearLift_single _ u v c d

lemma hoffmanStuffle_posIndex_single (ks ls : List ℕ+) :
    hoffmanStuffle (MonoidAlgebra.single (hoffmanPosIndexEquiv ks).val 1)
        (MonoidAlgebra.single (hoffmanPosIndexEquiv ls).val 1) =
      ((indexStuffle ks ls).map fun ms ↦
        MonoidAlgebra.single (hoffmanPosIndexEquiv ms).val (1 : ℚ)).sum := by
  rw [hoffmanStuffle_single, mul_one, one_smul, wordStuffle,
    dite_eq_left (hoffmanPosIndexEquiv ks).property, dite_eq_left
        (hoffmanPosIndexEquiv ls).property,
    List.map_map]
  simp only [Subtype.coe_eta, Equiv.symm_apply_apply, Function.comp_def]

@[simp]
lemma hoffmanStuffle_one_left {f : HoffmanAlgebra} (hf : f ∈ HoffmanOne) :
    hoffmanStuffle 1 f = f := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f]
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single f]
  change hoffmanStuffle (MonoidAlgebra.single 1 1) (f.coeff.sum MonoidAlgebra.single) = _
  simp only [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hv1 := mem_hoffmanOne_iff.mp hf v (Finsupp.mem_support_iff.mp hv)
  rw [hoffmanStuffle_single, one_mul, wordStuffle,
    dite_eq_left isHoffmanOneWord_one, dite_eq_left hv1]
  have h1 : hoffmanPosIndexEquiv.symm ⟨1, isHoffmanOneWord_one⟩ = [] := rfl
  rw [h1, indexStuffle_nil_left, List.map_singleton, List.map_singleton, List.sum_singleton,
    Equiv.apply_symm_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

@[simp]
lemma hoffmanStuffle_one_right {f : HoffmanAlgebra} (hf : f ∈ HoffmanOne) :
    hoffmanStuffle f 1 = f := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f]
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single f]
  change hoffmanStuffle (f.coeff.sum MonoidAlgebra.single) (MonoidAlgebra.single 1 1) = _
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu1 := mem_hoffmanOne_iff.mp hf u (Finsupp.mem_support_iff.mp hu)
  rw [hoffmanStuffle_single, mul_one, wordStuffle,
    dite_eq_left hu1, dite_eq_left isHoffmanOneWord_one]
  have h1 : hoffmanPosIndexEquiv.symm ⟨1, isHoffmanOneWord_one⟩ = [] := rfl
  rw [h1, indexStuffle_nil_right, List.map_singleton, List.map_singleton, List.sum_singleton,
    Equiv.apply_symm_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- Commutativity of the harmonic stuffle product on $\mathfrak{H}$. -/
theorem hoffmanStuffle_comm (f g : HoffmanAlgebra) :
    hoffmanStuffle f g = hoffmanStuffle g f :=
  LinearMap.congr_fun (LinearMap.congr_fun (hoffmanBilinear_eq_of_single (B₂ := hoffmanStuffle.flip)
    fun u v ↦ by
      simp only [LinearMap.flip_apply, hoffmanStuffle_single, mul_one, one_smul]
      by_cases hu : IsHoffmanOneWord u
      · by_cases hv : IsHoffmanOneWord v
        · simp only [wordStuffle, dite_eq_left hu, dite_eq_left hv]
          exact (((indexStuffle_perm _ _).map fun ks ↦ (hoffmanPosIndexEquiv ks).val).map
            fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum_eq
        · simp [wordStuffle, dite_eq_left hu, dite_eq_right hv]
      · by_cases hv : IsHoffmanOneWord v
        · simp [wordStuffle, dite_eq_right hu, dite_eq_left hv]
        · simp [wordStuffle, dite_eq_right hu, dite_eq_right hv]) f) g

/-- Closure of $\mathfrak{H}^1$ under `hoffmanStuffle`. -/
theorem hoffmanStuffle_mem_hoffmanOne (f g : HoffmanAlgebra) :
    hoffmanStuffle f g ∈ HoffmanOne := by
  rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun v _ ↦ Submodule.sum_mem _ fun u _ ↦ ?_
  rw [hoffmanStuffle_single]
  refine Submodule.smul_mem _ _ (submodule_list_sum_mem _ fun z hz ↦ ?_)
  rcases List.mem_map.mp hz with ⟨w, hw, rfl⟩
  simp only [wordStuffle] at hw
  split_ifs at hw with hu hv
  · rcases List.mem_map.mp hw with ⟨ks, _, rfl⟩
    exact single_mem_hoffmanOne (hoffmanPosIndexEquiv ks).property 1
  · simp at hw
  · simp at hw

private lemma hoffmanStuffle_of_not_one_left {u : HoffmanWord} (hu : ¬ IsHoffmanOneWord u)
    (g : HoffmanAlgebra) : hoffmanStuffle (MonoidAlgebra.single u 1) g = 0 :=
  LinearMap.congr_fun (hoffmanLinear_eq_of_single (L₂ := 0) fun v ↦ by
    simp [hoffmanStuffle_single, wordStuffle, dite_eq_right hu]) g

private lemma hoffmanStuffle_of_not_one_right (f : HoffmanAlgebra) {v : HoffmanWord}
    (hv : ¬ IsHoffmanOneWord v) : hoffmanStuffle f (MonoidAlgebra.single v 1) = 0 := by
  rw [hoffmanStuffle_comm, hoffmanStuffle_of_not_one_left hv]

private lemma single_posIndex_cons (a : ℕ+) (ks : List ℕ+) :
    MonoidAlgebra.single (hoffmanPosIndexEquiv (a :: ks)).val (1 : ℚ) =
      hoffmanZ a.val * MonoidAlgebra.single (hoffmanPosIndexEquiv ks).val 1 := by
  have hxpow : hoffmanX ^ (a.val - 1) = MonoidAlgebra.single (FreeMonoid.of .x ^ (a.val - 1)) 1 :=
    by rw [hoffmanX_def, MonoidAlgebra.single_pow, one_pow]
  rw [hoffmanPosIndexEquiv_apply, List.map_cons, hoffmanWordOfIndex_cons, hoffmanZ_def,
    hoffmanY_def, hxpow, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
    one_mul, one_mul, hoffmanPosIndexEquiv_apply]

private lemma hoffmanStuffle_cons_cons_single (a b : ℕ+) (u v : List ℕ+) :
    hoffmanStuffle (MonoidAlgebra.single (hoffmanPosIndexEquiv (a :: u)).val 1)
        (MonoidAlgebra.single (hoffmanPosIndexEquiv (b :: v)).val 1) =
      hoffmanZ a.val * hoffmanStuffle (MonoidAlgebra.single (hoffmanPosIndexEquiv u).val 1)
          (MonoidAlgebra.single (hoffmanPosIndexEquiv (b :: v)).val 1) +
        hoffmanZ b.val * hoffmanStuffle (MonoidAlgebra.single (hoffmanPosIndexEquiv (a :: u)).val 1)
          (MonoidAlgebra.single (hoffmanPosIndexEquiv v).val 1) +
        hoffmanZ (a + b).val * hoffmanStuffle (MonoidAlgebra.single (hoffmanPosIndexEquiv u).val 1)
          (MonoidAlgebra.single (hoffmanPosIndexEquiv v).val 1) := by
  simp only [hoffmanStuffle_posIndex_single, indexStuffle_cons_cons, List.map_append,
    List.sum_append]
  congr 1; · congr 1 <;>
    (rw [list_mul_sum, List.map_map, List.map_map]; congr 1
     exact List.map_congr_left fun ms _ ↦ single_posIndex_cons _ ms)
  · rw [list_mul_sum, List.map_map, List.map_map]; congr 1
    exact List.map_congr_left fun ms _ ↦ single_posIndex_cons _ ms

private lemma hoffmanStuffle_cons_left (a b : ℕ+) (u : List ℕ+) {g : HoffmanAlgebra}
    (hg : g ∈ HoffmanOne) :
    hoffmanStuffle (MonoidAlgebra.single (hoffmanPosIndexEquiv (a :: u)).val 1)
        (hoffmanZ b.val * g) =
      hoffmanZ a.val * hoffmanStuffle (MonoidAlgebra.single (hoffmanPosIndexEquiv u).val 1)
          (hoffmanZ b.val * g) +
        hoffmanZ b.val * hoffmanStuffle (MonoidAlgebra.single (hoffmanPosIndexEquiv (a :: u)).val 1)
          g +
        hoffmanZ (a + b).val * hoffmanStuffle (MonoidAlgebra.single (hoffmanPosIndexEquiv u).val 1)
          g := by
  rw [← MonoidAlgebra.sum_coeff_single g, Finsupp.sum]
  simp only [Finset.mul_sum, map_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hw1 := mem_hoffmanOne_iff.mp hg w (Finsupp.mem_support_iff.mp hw)
  let v := hoffmanPosIndexEquiv.symm ⟨w, hw1⟩
  have hvw : (hoffmanPosIndexEquiv v).val = w :=
    congr_arg Subtype.val (hoffmanPosIndexEquiv.apply_symm_apply ⟨w, hw1⟩)
  have hc : MonoidAlgebra.single w (g.coeff w) =
      g.coeff w • MonoidAlgebra.single (hoffmanPosIndexEquiv v).val 1 := by
    rw [hvw, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [hc, mul_smul_comm, ← single_posIndex_cons b v, map_smul, map_smul, map_smul, map_smul,
    mul_smul_comm, mul_smul_comm, mul_smul_comm, ← smul_add, ← smul_add,
    hoffmanStuffle_cons_cons_single]

private lemma hoffmanStuffle_cons_right (a b : ℕ+) {f : HoffmanAlgebra} (hf : f ∈ HoffmanOne)
    (v : List ℕ+) :
    hoffmanStuffle (hoffmanZ a.val * f)
        (MonoidAlgebra.single (hoffmanPosIndexEquiv (b :: v)).val 1) =
      hoffmanZ a.val * hoffmanStuffle f
          (MonoidAlgebra.single (hoffmanPosIndexEquiv (b :: v)).val 1) +
        hoffmanZ b.val * hoffmanStuffle (hoffmanZ a.val * f)
          (MonoidAlgebra.single (hoffmanPosIndexEquiv v).val 1) +
        hoffmanZ (a + b).val * hoffmanStuffle f
          (MonoidAlgebra.single (hoffmanPosIndexEquiv v).val 1) := by
  rw [hoffmanStuffle_comm, hoffmanStuffle_cons_left b a v hf,
    hoffmanStuffle_comm (MonoidAlgebra.single (hoffmanPosIndexEquiv v).val 1),
    hoffmanStuffle_comm (MonoidAlgebra.single (hoffmanPosIndexEquiv (b :: v)).val 1),
    hoffmanStuffle_comm (MonoidAlgebra.single (hoffmanPosIndexEquiv v).val 1), add_comm b a]
  abel

private lemma hoffmanStuffle_assoc_posIndex (u v w : List ℕ+) :
    hoffmanStuffle
        (hoffmanStuffle (MonoidAlgebra.single (hoffmanPosIndexEquiv u).val 1)
          (MonoidAlgebra.single (hoffmanPosIndexEquiv v).val 1))
        (MonoidAlgebra.single (hoffmanPosIndexEquiv w).val 1) =
      hoffmanStuffle (MonoidAlgebra.single (hoffmanPosIndexEquiv u).val 1)
        (hoffmanStuffle (MonoidAlgebra.single (hoffmanPosIndexEquiv v).val 1)
          (MonoidAlgebra.single (hoffmanPosIndexEquiv w).val 1)) := by
  induction u generalizing v w with
  | nil =>
    change hoffmanStuffle (hoffmanStuffle 1 _) _ = hoffmanStuffle 1 _
    rw [hoffmanStuffle_one_left (single_mem_hoffmanOne (hoffmanPosIndexEquiv v).property 1),
      hoffmanStuffle_one_left (hoffmanStuffle_mem_hoffmanOne _ _)]
  | cons a u ihu =>
    induction v generalizing w with
    | nil =>
      change hoffmanStuffle (hoffmanStuffle _ 1) _ = hoffmanStuffle _ (hoffmanStuffle 1 _)
      rw [hoffmanStuffle_one_right (single_mem_hoffmanOne (hoffmanPosIndexEquiv
          (a :: u)).property 1),
        hoffmanStuffle_one_left (single_mem_hoffmanOne (hoffmanPosIndexEquiv w).property 1)]
    | cons b v ihv =>
      induction w with
      | nil =>
        change hoffmanStuffle _ 1 = hoffmanStuffle _ (hoffmanStuffle _ 1)
        rw [hoffmanStuffle_one_right (hoffmanStuffle_mem_hoffmanOne _ _),
          hoffmanStuffle_one_right (single_mem_hoffmanOne (hoffmanPosIndexEquiv
              (b :: v)).property 1)]
      | cons c w ihw =>
        have hmem := hoffmanStuffle_mem_hoffmanOne
        have hau := congrArg (hoffmanZ a.val * ·) (ihu (b :: v) (c :: w))
        conv_rhs at hau =>
          rw [hoffmanStuffle_cons_cons_single b c v w, map_add, map_add, mul_add, mul_add]
        have hcw := congrArg (hoffmanZ c.val * ·) ihw
        conv_lhs at hcw =>
          rw [hoffmanStuffle_cons_cons_single a b u v, LinearMap.map_add₂, LinearMap.map_add₂,
            mul_add, mul_add]
        conv_lhs =>
          rw [hoffmanStuffle_cons_cons_single a b u v, LinearMap.map_add₂, LinearMap.map_add₂,
            hoffmanStuffle_cons_right a c (hmem _ _) w,
            hoffmanStuffle_cons_right b c (hmem _ _) w,
            hoffmanStuffle_cons_right (a + b) c (hmem _ _) w,
            hau, ihu, ihu, ihu, ihv, ihv, add_assoc a b c]
        conv_rhs =>
          rw [hoffmanStuffle_cons_cons_single b c v w, map_add, map_add,
            hoffmanStuffle_cons_left a b u (hmem _ _),
            hoffmanStuffle_cons_left a c u (hmem _ _),
            hoffmanStuffle_cons_left a (b + c) u (hmem _ _), ← hcw]
        abel

/-- Associativity of the harmonic stuffle product on $\mathfrak{H}$. -/
theorem hoffmanStuffle_assoc (f g h : HoffmanAlgebra) :
    hoffmanStuffle (hoffmanStuffle f g) h = hoffmanStuffle f (hoffmanStuffle g h) := by
  refine LinearMap.congr_fun (hoffmanLinear_eq_of_single
    (L₁ := (hoffmanStuffle.flip h).comp (hoffmanStuffle f))
    (L₂ := (hoffmanStuffle f).comp (hoffmanStuffle.flip h)) fun v ↦ ?_) g
  refine LinearMap.congr_fun (hoffmanLinear_eq_of_single
    (L₁ := (hoffmanStuffle.flip h).comp (hoffmanStuffle.flip (MonoidAlgebra.single v 1)))
    (L₂ := hoffmanStuffle.flip (hoffmanStuffle (MonoidAlgebra.single v 1) h)) fun u ↦ ?_) f
  refine LinearMap.congr_fun (hoffmanLinear_eq_of_single
    (L₁ := hoffmanStuffle (hoffmanStuffle (MonoidAlgebra.single u 1) (MonoidAlgebra.single v 1)))
    (L₂ := (hoffmanStuffle (MonoidAlgebra.single u 1)).comp
      (hoffmanStuffle (MonoidAlgebra.single v 1))) fun w ↦ ?_) h
  dsimp only [LinearMap.comp_apply]
  by_cases hu : IsHoffmanOneWord u
  · by_cases hv : IsHoffmanOneWord v
    · by_cases hw : IsHoffmanOneWord w
      · let ku := hoffmanPosIndexEquiv.symm ⟨u, hu⟩
        let kv := hoffmanPosIndexEquiv.symm ⟨v, hv⟩
        let kw := hoffmanPosIndexEquiv.symm ⟨w, hw⟩
        have hku : (hoffmanPosIndexEquiv ku).val = u :=
          congr_arg Subtype.val (hoffmanPosIndexEquiv.apply_symm_apply ⟨u, hu⟩)
        have hkv : (hoffmanPosIndexEquiv kv).val = v :=
          congr_arg Subtype.val (hoffmanPosIndexEquiv.apply_symm_apply ⟨v, hv⟩)
        have hkw : (hoffmanPosIndexEquiv kw).val = w :=
          congr_arg Subtype.val (hoffmanPosIndexEquiv.apply_symm_apply ⟨w, hw⟩)
        rw [← hku, ← hkv, ← hkw]
        exact hoffmanStuffle_assoc_posIndex ku kv kw
      · rw [hoffmanStuffle_of_not_one_right _ hw, hoffmanStuffle_of_not_one_right _ hw, map_zero]
    · rw [hoffmanStuffle_of_not_one_right _ hv, hoffmanStuffle_of_not_one_left hv,
        map_zero, LinearMap.zero_apply, map_zero]
  · rw [hoffmanStuffle_of_not_one_left hu, hoffmanStuffle_of_not_one_left hu,
      map_zero, LinearMap.zero_apply]

/-- Closure of $\mathfrak{H}^0$ under the harmonic stuffle product. -/
theorem hoffmanStuffle_mem_hoffmanZero {f g : HoffmanAlgebra} (hf : f ∈ HoffmanZero)
    (hg : g ∈ HoffmanZero) : hoffmanStuffle f g ∈ HoffmanZero := by
  rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun v hv ↦ Submodule.sum_mem _ fun u hu ↦ ?_
  have hu0 := mem_hoffmanZero_iff.mp hf u (Finsupp.mem_support_iff.mp hu)
  have hv0 := mem_hoffmanZero_iff.mp hg v (Finsupp.mem_support_iff.mp hv)
  have hu1 := isHoffmanZeroWord_imp_one hu0
  have hv1 := isHoffmanZeroWord_imp_one hv0
  rw [hoffmanStuffle_single]
  refine Submodule.smul_mem _ _ (submodule_list_sum_mem _ fun z hz ↦ ?_)
  rcases List.mem_map.mp hz with ⟨w, hw, rfl⟩
  simp only [wordStuffle, dite_eq_left hu1, dite_eq_left hv1, List.mem_map] at hw
  rcases hw with ⟨ks, hks, rfl⟩
  let ku := hoffmanPosIndexEquiv.symm ⟨u, hu1⟩
  let kv := hoffmanPosIndexEquiv.symm ⟨v, hv1⟩
  have hku : ku = [] ∨ ∃ b : ℕ+, ku.getLast? = some b ∧ 2 ≤ b.val := by
    rw [← isHoffmanZeroWord_wordOfPosIndex_iff]
    rwa [show hoffmanWordOfIndex (ku.map PNat.val) = u from
      congr_arg Subtype.val (hoffmanPosIndexEquiv.apply_symm_apply ⟨u, hu1⟩)]
  have hkv : kv = [] ∨ ∃ b : ℕ+, kv.getLast? = some b ∧ 2 ≤ b.val := by
    rw [← isHoffmanZeroWord_wordOfPosIndex_iff]
    rwa [show hoffmanWordOfIndex (kv.map PNat.val) = v from
      congr_arg Subtype.val (hoffmanPosIndexEquiv.apply_symm_apply ⟨v, hv1⟩)]
  refine single_mem_hoffmanZero ?_ 1
  rw [hoffmanPosIndexEquiv_apply, isHoffmanZeroWord_wordOfPosIndex_iff]
  exact mem_indexStuffle_last hks hku hkv

end ShuffleAndStuffle

end MultipleZeta
