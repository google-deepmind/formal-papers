module

public import PaperLib.NumberTheory.MultipleZeta.HarmonicRegularization
import PaperLib.NumberTheory.MultipleZeta.ShuffleRegularization

/-!
# Descending Hoffman Algebra, Reversal Isomorphism, and Depth-One Shuffle Formula

This module develops the descending-index convention of Hoffman's algebra $\mathfrak{H} =
\mathbb{Q}\langle x, y \rangle$ used for multiple Eisenstein series and descending multiple zeta
values $\zeta(k_1, \dots, k_r) = \sum_{m_1 > \dots > m_r > 0} m_1^{-k_1} \cdots m_r^{-k_r}$,
connecting directly to `MultipleZeta.HoffmanAlgebra` via word reversal:

- `PaperLib.MultipleEisenstein.hoffmanDescZ`: the descending generators $z_k = x^{k-1} y \in
  \mathfrak{H}$.
- `PaperLib.MultipleEisenstein.IsHoffmanDescOneWord`,
  `PaperLib.MultipleEisenstein.IsHoffmanDescZeroWord`,
  `PaperLib.MultipleEisenstein.IsHoffmanDescGeTwoWord`, and submodules `HoffmanDescOne`,
  `HoffmanDescZero`, `HoffmanDescGeTwo`: descending analogues
  $\mathfrak{H}^1_{\mathrm{desc}} = \mathbb{Q} + \mathfrak{H} y$,
  $\mathfrak{H}^0_{\mathrm{desc}} = \mathbb{Q} + x \mathfrak{H} y$, and
  $\mathfrak{H}^{\ge 2} = \mathbb{Q}\langle z_2, z_3, \dots \rangle \subseteq
  \mathfrak{H}^0_{\mathrm{desc}}$.
- `PaperLib.MultipleEisenstein.hoffmanWordRev` and `PaperLib.MultipleEisenstein.hoffmanRev`: the
  involutive letter-reversal map sending $x^{k_1-1} y \cdots x^{k_r-1} y \mapsto
  y x^{k_r-1} \cdots y x^{k_1-1}$, an algebra anti-isomorphism for concatenation and an algebra
  isomorphism for both `hoffmanShuffle` and the harmonic stuffle product.
- `PaperLib.MultipleEisenstein.hoffmanDescStuffle`, `PaperLib.MultipleEisenstein.hoffmanDescDs`,
  `PaperLib.MultipleEisenstein.hoffmanDescEval`: descending stuffle product, double-shuffle
  difference $\mathrm{ds}(u, v) = u * v - u \mathbin{\mathrm{sh}} v$, and linear evaluation lift.
- `PaperLib.MultipleEisenstein.hoffmanShuffle_hoffmanDescZ_pair`: the closed depth-one shuffle
  formula
  $$z_a \mathbin{\mathrm{sh}} z_b = \sum_{j=0}^{a-1} \binom{b-1+j}{j} z_{b+j} z_{a-j}
    + \sum_{j=0}^{b-1} \binom{a-1+j}{j} z_{a+j} z_{b-j}.$$
- `PaperLib.MultipleEisenstein.hoffmanDescEval_multipleZeta_ds`: vanishing of
  $\zeta(\mathrm{ds}(u, v)) = 0$ for all $u, v \in \mathfrak{H}^0_{\mathrm{desc}}$ (in particular
  for $u, v \in \mathfrak{H}^{\ge 2}$).

## Main declarations

- `PaperLib.MultipleEisenstein.hoffmanDescZ`,
  `PaperLib.MultipleEisenstein.hoffmanDescWordOfIndex`
- `PaperLib.MultipleEisenstein.HoffmanDescOne`, `PaperLib.MultipleEisenstein.HoffmanDescZero`,
  `PaperLib.MultipleEisenstein.HoffmanDescGeTwo`
- `PaperLib.MultipleEisenstein.hoffmanWordRev`, `PaperLib.MultipleEisenstein.hoffmanRev`
- `PaperLib.MultipleEisenstein.hoffmanDescStuffle`, `PaperLib.MultipleEisenstein.hoffmanDescDs`,
  `PaperLib.MultipleEisenstein.hoffmanDescEval`
- `PaperLib.MultipleEisenstein.hoffmanShuffle_hoffmanDescZ_pair`,
  `PaperLib.MultipleEisenstein.hoffmanDescEval_multipleZeta_ds`

## References

* H. Gangl, M. Kaneko, and D. Zagier, *Double Zeta Values and Modular Forms*, in *Automorphic
  Forms and Zeta Functions*, World Scientific, 2006, `doi:10.1142/9789812774415_0004`.
* K. Ihara, M. Kaneko, and D. Zagier, *Derivation and double shuffle relations for multiple zeta
  values*, Compos. Math. 142 (2006), no. 2, 307–338, `doi:10.1112/s0010437x0500182x`.
* H. Bachmann and K. Tasaka, *The Double Shuffle Relations for Multiple Eisenstein Series*,
  Nagoya Math. J. 230 (2017), 180–212, `doi:10.1017/nmj.2017.9`.
* J. Zhao, *Multiple Zeta Functions, Multiple Polylogarithms and Their Special Values*, Series on
  Number Theory and Its Applications, World Scientific, 2015, `doi:10.1142/9634`.
* M. Lothaire, *Algebraic Combinatorics on Words*, Cambridge University Press, 2002,
  `doi:10.1017/cbo9781107326019`.
* Henrik Bachmann, *A Weighted Sum Formula for Double Eisenstein Series*, arXiv:2607.21358
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.MultipleEisenstein

open MultipleZeta

/-! ### Section 1: Descending Hoffman Words, Submodules, and Index Bijection -/

section DescendingWords

/-- The descending Hoffman generator $z_k = x^{k-1} y \in \mathfrak{H}$ ($k \ge 1$). -/
noncomputable def hoffmanDescZ (k : ℕ) : HoffmanAlgebra :=
  hoffmanX ^ (k - 1) * hoffmanY

/-- Explicit definition of `PaperLib.MultipleEisenstein.hoffmanDescZ`. -/
theorem hoffmanDescZ_def (k : ℕ) :
    hoffmanDescZ k = hoffmanX ^ (k - 1) * hoffmanY := by rfl

/-- Convert a list $k = [k_1, \dots, k_r]$ into the descending Hoffman word
$x^{k_1 - 1} y \cdots x^{k_r - 1} y$. -/
def hoffmanDescWordOfIndex : List ℕ → HoffmanWord
  | [] => 1
  | k :: ks => FreeMonoid.of .x ^ (k - 1) * FreeMonoid.of .y * hoffmanDescWordOfIndex ks

@[simp]
theorem hoffmanDescWordOfIndex_nil : hoffmanDescWordOfIndex [] = 1 := by rfl

@[simp]
theorem hoffmanDescWordOfIndex_cons (k : ℕ) (ks : List ℕ) :
    hoffmanDescWordOfIndex (k :: ks) =
      FreeMonoid.of .x ^ (k - 1) * FreeMonoid.of .y * hoffmanDescWordOfIndex ks := by rfl

/-- Concatenation law for `PaperLib.MultipleEisenstein.hoffmanDescWordOfIndex`. -/
theorem hoffmanDescWordOfIndex_append (k l : List ℕ) :
    hoffmanDescWordOfIndex (k ++ l) =
      hoffmanDescWordOfIndex k * hoffmanDescWordOfIndex l := by
  induction k with
  | nil => simp
  | cons a ks ih => simp [ih, mul_assoc]

/-- Word-level letter reversal $w \mapsto w^{\mathrm{rev}}$ on `HoffmanWord`. -/
def hoffmanWordRev (w : HoffmanWord) : HoffmanWord :=
  FreeMonoid.ofList w.toList.reverse

/-- Explicit formula for `PaperLib.MultipleEisenstein.hoffmanWordRev`. -/
theorem hoffmanWordRev_def (w : HoffmanWord) :
    hoffmanWordRev w = FreeMonoid.ofList w.toList.reverse := by rfl

@[simp, grind =]
theorem hoffmanWordRev_one : hoffmanWordRev 1 = 1 := by rfl

@[simp, grind =]
theorem hoffmanWordRev_of (a : HoffmanLetter) :
    hoffmanWordRev (FreeMonoid.of a) = FreeMonoid.of a := by rfl

@[simp, grind =]
theorem hoffmanWordRev_involutive (w : HoffmanWord) :
    hoffmanWordRev (hoffmanWordRev w) = w := by
  apply FreeMonoid.ext
  simp [hoffmanWordRev_def]

/-- `hoffmanWordRev` reverses multiplication on `HoffmanWord`. -/
@[simp, grind =]
theorem hoffmanWordRev_mul (u v : HoffmanWord) :
    hoffmanWordRev (u * v) = hoffmanWordRev v * hoffmanWordRev u := by
  apply FreeMonoid.ext
  simp [hoffmanWordRev_def, FreeMonoid.toList_mul]

/-- `hoffmanWordRev` reverses powers on `HoffmanWord`. -/
@[simp]
theorem hoffmanWordRev_pow (u : HoffmanWord) (n : ℕ) :
    hoffmanWordRev (u ^ n) = hoffmanWordRev u ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, hoffmanWordRev_mul, ih, ← pow_succ']

/-- `hoffmanWordRev` sends descending index words to ascending index words on the reversed list. -/
@[simp, grind =]
theorem hoffmanWordRev_descWordOfIndex (k : List ℕ) :
    hoffmanWordRev (hoffmanDescWordOfIndex k) = hoffmanWordOfIndex k.reverse := by
  induction k with
  | nil => rfl
  | cons a ks ih =>
    rw [hoffmanDescWordOfIndex_cons, hoffmanWordRev_mul, hoffmanWordRev_mul, hoffmanWordRev_pow,
      hoffmanWordRev_of, hoffmanWordRev_of, ih, List.reverse_cons, hoffmanWordOfIndex_append,
      hoffmanWordOfIndex_cons, hoffmanWordOfIndex_nil, mul_one]

/-- `hoffmanWordRev` of an ascending index word is the descending index word on the reversed
list. -/
@[simp]
theorem hoffmanWordRev_wordOfIndex (k : List ℕ) :
    hoffmanWordRev (hoffmanWordOfIndex k) = hoffmanDescWordOfIndex k.reverse := by
  have h := hoffmanWordRev_descWordOfIndex k.reverse
  rw [List.reverse_reverse] at h
  exact (congrArg hoffmanWordRev h).symm.trans (hoffmanWordRev_involutive _)

/-- A word lies in $\mathfrak{H}^1_{\mathrm{desc}} = \mathbb{Q} + \mathfrak{H} y$ iff
$w = 1$ or $w$ ends with $y$. -/
def IsHoffmanDescOneWord (w : HoffmanWord) : Prop :=
  w = 1 ∨ w.toList.getLast? = some .y

/-- A word lies in $\mathfrak{H}^0_{\mathrm{desc}} = \mathbb{Q} + x \mathfrak{H} y$ iff
$w = 1$ or $w$ starts with $x$ and ends with $y$. -/
def IsHoffmanDescZeroWord (w : HoffmanWord) : Prop :=
  w = 1 ∨ (w.toList.head? = some .x ∧ w.toList.getLast? = some .y)

/-- A word lies in $\mathfrak{H}^{\ge 2} = \mathbb{Q}\langle z_2, z_3, \dots \rangle$ iff it is
$z_{k_1} \cdots z_{k_r}$ for some list with all $k_i \ge 2$ (including empty word $1$). -/
def IsHoffmanDescGeTwoWord (w : HoffmanWord) : Prop :=
  ∃ ks : List ℕ+, (∀ a ∈ ks, 2 ≤ a.val) ∧ hoffmanDescWordOfIndex (ks.map PNat.val) = w

@[grind =]
theorem isHoffmanDescOneWord_iff (w : HoffmanWord) :
    IsHoffmanDescOneWord w ↔ w = 1 ∨ w.toList.getLast? = some .y := Iff.rfl

@[grind =]
theorem isHoffmanDescZeroWord_iff (w : HoffmanWord) :
    IsHoffmanDescZeroWord w ↔ w = 1 ∨ (w.toList.head? = some .x ∧ w.toList.getLast? = some .y) :=
  Iff.rfl

/-- Decidability of `IsHoffmanDescOneWord`. -/
instance instDecidablePredIsHoffmanDescOneWord : DecidablePred IsHoffmanDescOneWord := fun w ↦ by
  rw [isHoffmanDescOneWord_iff]; infer_instance

/-- Decidability of `IsHoffmanDescZeroWord`. -/
instance instDecidablePredIsHoffmanDescZeroWord : DecidablePred IsHoffmanDescZeroWord := fun w ↦ by
  rw [isHoffmanDescZeroWord_iff]; infer_instance

/-- Compatibility of `IsHoffmanDescOneWord` with `IsHoffmanOneWord` under `hoffmanWordRev`. -/
@[grind =]
theorem isHoffmanOneWord_hoffmanWordRev_iff (w : HoffmanWord) :
    IsHoffmanOneWord (hoffmanWordRev w) ↔ IsHoffmanDescOneWord w := by
  rw [isHoffmanOneWord_iff, isHoffmanDescOneWord_iff, hoffmanWordRev_def]
  constructor
  · rintro (h | h)
    · left
      have hl : w.toList.reverse = [] := by simpa using congrArg FreeMonoid.toList h
      exact FreeMonoid.ext (by simpa using hl)
    · right
      rwa [FreeMonoid.toList_ofList, List.head?_reverse] at h
  · rintro (rfl | h)
    · left; rfl
    · right; rwa [FreeMonoid.toList_ofList, List.head?_reverse]

/-- Compatibility of `IsHoffmanDescZeroWord` with `IsHoffmanZeroWord` under `hoffmanWordRev`. -/
@[grind =]
theorem isHoffmanZeroWord_hoffmanWordRev_iff (w : HoffmanWord) :
    IsHoffmanZeroWord (hoffmanWordRev w) ↔ IsHoffmanDescZeroWord w := by
  rw [isHoffmanZeroWord_iff, isHoffmanDescZeroWord_iff, hoffmanWordRev_def]
  constructor
  · rintro (h | ⟨hh, hl⟩)
    · left
      have hnil : w.toList.reverse = [] := by simpa using congrArg FreeMonoid.toList h
      exact FreeMonoid.ext (by simpa using hnil)
    · right
      rw [FreeMonoid.toList_ofList, List.head?_reverse] at hh
      rw [FreeMonoid.toList_ofList, List.getLast?_reverse] at hl
      exact ⟨hl, hh⟩
  · rintro (rfl | ⟨hh, hl⟩)
    · left; rfl
    · right
      rw [FreeMonoid.toList_ofList, List.head?_reverse, List.getLast?_reverse]
      exact ⟨hl, hh⟩

/-- Every $\mathfrak{H}^0_{\mathrm{desc}}$ word lies in $\mathfrak{H}^1_{\mathrm{desc}}$. -/
theorem isHoffmanDescZeroWord_imp_one {w : HoffmanWord} (hw : IsHoffmanDescZeroWord w) :
    IsHoffmanDescOneWord w :=
  (isHoffmanOneWord_hoffmanWordRev_iff w).mp
    (isHoffmanZeroWord_imp_one ((isHoffmanZeroWord_hoffmanWordRev_iff w).mpr hw))

/-- Every $\mathfrak{H}^{\ge 2}$ word lies in $\mathfrak{H}^0_{\mathrm{desc}}$. -/
theorem isHoffmanDescGeTwoWord_imp_zero {w : HoffmanWord} (hw : IsHoffmanDescGeTwoWord w) :
    IsHoffmanDescZeroWord w := by
  rcases hw with ⟨ks, hks, rfl⟩
  rw [← isHoffmanZeroWord_hoffmanWordRev_iff, hoffmanWordRev_descWordOfIndex]
  cases ks with
  | nil => simp
  | cons a as =>
    have ha : 2 ≤ a.val := hks a List.mem_cons_self
    rw [List.map_cons, List.reverse_cons, hoffmanWordOfIndex_append, hoffmanWordOfIndex_cons,
      hoffmanWordOfIndex_nil, mul_one]
    have hx : FreeMonoid.of HoffmanLetter.x ^ (a.val - 1) =
        FreeMonoid.of .x ^ (a.val - 2) * FreeMonoid.of .x := by
      rw [← pow_succ, show a.val - 2 + 1 = a.val - 1 by omega]
    have hrev : IsHoffmanOneWord (hoffmanWordOfIndex (as.map PNat.val).reverse) :=
      isHoffmanOneWord_wordOfIndex _
    cases hrev with
    | inl h1 =>
      rw [h1, one_mul, hx, ← mul_assoc]
      refine Or.inr ⟨by simp [FreeMonoid.toList_mul], ?_⟩
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of]
      rw [List.getLast?_append_of_ne_nil _ (by simp)]
      simp
    | inr hy =>
      cases hl : (hoffmanWordOfIndex (as.map PNat.val).reverse).toList with
      | nil => simp [hl] at hy
      | cons b rest =>
        simp only [hl, List.head?_cons, Option.some.injEq] at hy; subst hy
        rw [hx]
        refine Or.inr ⟨?_, ?_⟩
        · simp [FreeMonoid.toList_mul, hl]
        · rw [FreeMonoid.toList_mul, FreeMonoid.toList_mul, FreeMonoid.toList_of,
            List.getLast?_append_of_ne_nil _ (by simp),
            List.getLast?_append_of_ne_nil _ (by simp)]
          simp

/-- Every descending index word lies in $\mathfrak{H}^1_{\mathrm{desc}}$. -/
theorem isHoffmanDescOneWord_descWordOfIndex (k : List ℕ) :
    IsHoffmanDescOneWord (hoffmanDescWordOfIndex k) :=
  (isHoffmanOneWord_hoffmanWordRev_iff _).mp (by
    rw [hoffmanWordRev_descWordOfIndex]
    exact isHoffmanOneWord_wordOfIndex _)

/-- Descending positive-index bijection matching `HoffmanDescOne` words. -/
noncomputable def hoffmanDescPosIndexEquiv :
    List ℕ+ ≃ {w : HoffmanWord // IsHoffmanDescOneWord w} where
  toFun ks := ⟨hoffmanDescWordOfIndex (ks.map PNat.val), isHoffmanDescOneWord_descWordOfIndex _⟩
  invFun w := (hoffmanPosIndexEquiv.symm
    ⟨hoffmanWordRev w.val, (isHoffmanOneWord_hoffmanWordRev_iff w.val).mpr w.property⟩).reverse
  left_inv ks := by
    dsimp only
    have h1 : (⟨hoffmanWordRev (hoffmanDescWordOfIndex (ks.map PNat.val)),
        (isHoffmanOneWord_hoffmanWordRev_iff _).mpr
          (isHoffmanDescOneWord_descWordOfIndex _)⟩ :
        {w : HoffmanWord // IsHoffmanOneWord w}) = hoffmanPosIndexEquiv ks.reverse := by
      apply Subtype.ext
      simp [hoffmanPosIndexEquiv_apply, List.map_reverse]
    rw [h1, Equiv.symm_apply_apply, List.reverse_reverse]
  right_inv w := by
    apply Subtype.ext
    dsimp only
    have hrev := congrArg Subtype.val (hoffmanPosIndexEquiv.apply_symm_apply
      ⟨hoffmanWordRev w.val, (isHoffmanOneWord_hoffmanWordRev_iff w.val).mpr w.property⟩)
    simp only [hoffmanPosIndexEquiv_apply] at hrev
    have hw : hoffmanWordOfIndex
        ((hoffmanPosIndexEquiv.symm ⟨hoffmanWordRev w.val,
          (isHoffmanOneWord_hoffmanWordRev_iff w.val).mpr w.property⟩).map PNat.val) =
        hoffmanWordRev w.val := hrev
    rw [List.map_reverse, ← hoffmanWordRev_wordOfIndex, hw, hoffmanWordRev_involutive]

@[simp, grind =]
theorem hoffmanDescPosIndexEquiv_apply (ks : List ℕ+) :
    (hoffmanDescPosIndexEquiv ks).val = hoffmanDescWordOfIndex (ks.map PNat.val) := by rfl

theorem hoffmanDescPosIndexEquiv_nil : (hoffmanDescPosIndexEquiv []).val = 1 := by rfl

/-- The descending submodule $\mathfrak{H}^1_{\mathrm{desc}} = \mathbb{Q} + \mathfrak{H} y$. -/
noncomputable def HoffmanDescOne : Submodule ℚ HoffmanAlgebra :=
  MonoidAlgebra.supported ℚ ℚ {w : HoffmanWord | IsHoffmanDescOneWord w}

/-- The descending submodule $\mathfrak{H}^0_{\mathrm{desc}} = \mathbb{Q} + x \mathfrak{H} y$. -/
noncomputable def HoffmanDescZero : Submodule ℚ HoffmanAlgebra :=
  MonoidAlgebra.supported ℚ ℚ {w : HoffmanWord | IsHoffmanDescZeroWord w}

/-- The subalgebra $\mathfrak{H}^{\ge 2} = \mathbb{Q}\langle z_2, z_3, \dots \rangle$. -/
noncomputable def HoffmanDescGeTwo : Submodule ℚ HoffmanAlgebra :=
  MonoidAlgebra.supported ℚ ℚ {w : HoffmanWord | IsHoffmanDescGeTwoWord w}

theorem hoffmanDescOne_def :
    HoffmanDescOne = MonoidAlgebra.supported ℚ ℚ {w : HoffmanWord | IsHoffmanDescOneWord w} := by
  rfl

theorem hoffmanDescZero_def :
    HoffmanDescZero = MonoidAlgebra.supported ℚ ℚ {w : HoffmanWord | IsHoffmanDescZeroWord w} := by
  rfl

theorem hoffmanDescGeTwo_def :
    HoffmanDescGeTwo =
      MonoidAlgebra.supported ℚ ℚ {w : HoffmanWord | IsHoffmanDescGeTwoWord w} := by
  rfl

@[grind =]
theorem mem_hoffmanDescOne_iff {f : HoffmanAlgebra} :
    f ∈ HoffmanDescOne ↔ ∀ w : HoffmanWord, f.coeff w ≠ 0 → IsHoffmanDescOneWord w := by
  rw [hoffmanDescOne_def, MonoidAlgebra.mem_supported']
  exact ⟨fun h w hw ↦ Classical.byContradiction fun hn ↦ hw (h w hn),
    fun h w hn ↦ Classical.byContradiction fun hw ↦ hn (h w hw)⟩

@[grind =]
theorem mem_hoffmanDescZero_iff {f : HoffmanAlgebra} :
    f ∈ HoffmanDescZero ↔ ∀ w : HoffmanWord, f.coeff w ≠ 0 → IsHoffmanDescZeroWord w := by
  rw [hoffmanDescZero_def, MonoidAlgebra.mem_supported']
  exact ⟨fun h w hw ↦ Classical.byContradiction fun hn ↦ hw (h w hn),
    fun h w hn ↦ Classical.byContradiction fun hw ↦ hn (h w hw)⟩

@[grind =]
theorem mem_hoffmanDescGeTwo_iff {f : HoffmanAlgebra} :
    f ∈ HoffmanDescGeTwo ↔ ∀ w : HoffmanWord, f.coeff w ≠ 0 → IsHoffmanDescGeTwoWord w := by
  rw [hoffmanDescGeTwo_def, MonoidAlgebra.mem_supported']
  exact ⟨fun h w hw ↦ Classical.byContradiction fun hn ↦ hw (h w hn),
    fun h w hn ↦ Classical.byContradiction fun hw ↦ hn (h w hw)⟩

theorem hoffmanDescZero_le_hoffmanDescOne : HoffmanDescZero ≤ HoffmanDescOne :=
  fun _ hf ↦ mem_hoffmanDescOne_iff.mpr fun w hw ↦
    isHoffmanDescZeroWord_imp_one (mem_hoffmanDescZero_iff.mp hf w hw)

theorem hoffmanDescGeTwo_le_hoffmanDescZero : HoffmanDescGeTwo ≤ HoffmanDescZero :=
  fun _ hf ↦ mem_hoffmanDescZero_iff.mpr fun w hw ↦
    isHoffmanDescGeTwoWord_imp_zero (mem_hoffmanDescGeTwo_iff.mp hf w hw)

theorem hoffmanDescZ_eq_single {k : ℕ} :
    hoffmanDescZ k = MonoidAlgebra.single (hoffmanDescWordOfIndex [k]) 1 := by
  rw [hoffmanDescZ_def, hoffmanX_def, hoffmanY_def, MonoidAlgebra.single_pow, one_pow,
    MonoidAlgebra.single_mul_single, one_mul, hoffmanDescWordOfIndex_cons,
    hoffmanDescWordOfIndex_nil, mul_one]

theorem hoffmanDescZ_mem_hoffmanDescGeTwo {k : ℕ} (hk : 2 ≤ k) :
    hoffmanDescZ k ∈ HoffmanDescGeTwo := by
  rw [hoffmanDescZ_eq_single, mem_hoffmanDescGeTwo_iff]
  intro w hw
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply] at hw
  split_ifs at hw with h
  · subst h
    refine ⟨[⟨k, by omega⟩], fun a ha ↦ ?_, rfl⟩
    rcases List.mem_singleton.mp ha with rfl
    exact hk
  · exact absurd rfl hw

theorem hoffmanDescZ_mem_hoffmanDescZero {k : ℕ} (hk : 2 ≤ k) :
    hoffmanDescZ k ∈ HoffmanDescZero :=
  hoffmanDescGeTwo_le_hoffmanDescZero (hoffmanDescZ_mem_hoffmanDescGeTwo hk)

theorem hoffmanDescZ_mem_hoffmanDescOne (k : ℕ) :
    hoffmanDescZ k ∈ HoffmanDescOne := by
  rw [hoffmanDescZ_eq_single, mem_hoffmanDescOne_iff]
  intro w hw
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply] at hw
  split_ifs at hw with h
  · subst h
    exact isHoffmanDescOneWord_descWordOfIndex [k]
  · exact absurd rfl hw

end DescendingWords

/-! ### Section 2: Reversal Isomorphism, Descending Stuffle, and Depth-One Shuffle -/

section ReversalAndDoubleShuffle

/-- Involutive $\mathbb{Q}$-linear letter-reversal map $\mathfrak{H} \to \mathfrak{H}$. -/
noncomputable def hoffmanRev : HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra :=
  hoffmanLinearLift fun w ↦ MonoidAlgebra.single (hoffmanWordRev w) 1

@[simp, grind =]
theorem hoffmanRev_single (w : HoffmanWord) (c : ℚ) :
    hoffmanRev (MonoidAlgebra.single w c) = MonoidAlgebra.single (hoffmanWordRev w) c := by
  rw [hoffmanRev, hoffmanLinearLift_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

@[simp]
theorem hoffmanRev_one : hoffmanRev 1 = 1 := by
  change hoffmanRev (MonoidAlgebra.single 1 1) = MonoidAlgebra.single 1 1
  simp

@[simp]
theorem hoffmanRev_involutive (f : HoffmanAlgebra) : hoffmanRev (hoffmanRev f) = f := by
  have hlin : hoffmanRev.comp hoffmanRev = LinearMap.id := by
    ext w
    simp [hoffmanRev_single]
  exact LinearMap.congr_fun hlin f

@[simp]
theorem hoffmanRev_descZ (k : ℕ) : hoffmanRev (hoffmanDescZ k) = hoffmanZ k := by
  rw [hoffmanDescZ_eq_single, hoffmanRev_single, hoffmanWordRev_descWordOfIndex,
    List.reverse_singleton, hoffmanZ_def, hoffmanY_def, hoffmanX_def, MonoidAlgebra.single_pow,
    one_pow, MonoidAlgebra.single_mul_single, one_mul, hoffmanWordOfIndex_cons,
    hoffmanWordOfIndex_nil, mul_one]

theorem hoffmanRev_mul (f g : HoffmanAlgebra) :
    hoffmanRev (f * g) = hoffmanRev g * hoffmanRev f := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
  simp only [Finsupp.sum, map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  rw [MonoidAlgebra.single_mul_single, hoffmanRev_single, hoffmanRev_single, hoffmanRev_single,
    MonoidAlgebra.single_mul_single, hoffmanWordRev_mul, mul_comm (f.coeff v) (g.coeff u)]

@[simp]
theorem hoffmanRev_coeff (f : HoffmanAlgebra) (u : HoffmanWord) :
    (hoffmanRev f).coeff (hoffmanWordRev u) = f.coeff u := by
  have hsum_apply : ∀ (s : Finset HoffmanWord) (g : HoffmanWord → HoffmanAlgebra)
      (x : HoffmanWord), (∑ i ∈ s, (g i).coeff) x = ∑ i ∈ s, (g i).coeff x := by
    intro s g x
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha _ => simp [Finset.sum_insert ha]
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f, Finsupp.sum, map_sum]
  rw [MonoidAlgebra.coeff_sum, hsum_apply, Finset.sum_eq_single u]
  · simp [hoffmanRev_single, MonoidAlgebra.coeff_single]
  · intro w _ hwu
    have hneq : hoffmanWordRev w ≠ hoffmanWordRev u := by
      intro heq
      exact hwu (hoffmanWordRev_involutive w ▸ hoffmanWordRev_involutive u ▸
        congrArg hoffmanWordRev heq)
    rw [hoffmanRev_single, MonoidAlgebra.coeff_single]
    exact Finsupp.single_eq_of_ne hneq.symm
  · intro hu
    have hf0 : f.coeff u = 0 := Finsupp.notMem_support_iff.mp hu
    simp [hf0]

theorem hoffmanRev_mem_hoffmanOne_iff {f : HoffmanAlgebra} :
    hoffmanRev f ∈ HoffmanOne ↔ f ∈ HoffmanDescOne := by
  rw [mem_hoffmanOne_iff, mem_hoffmanDescOne_iff]
  constructor
  · intro h w hw
    rw [← isHoffmanOneWord_hoffmanWordRev_iff]
    exact h (hoffmanWordRev w) (by rwa [hoffmanRev_coeff])
  · intro h w hw
    have hrew : (hoffmanRev f).coeff w = f.coeff (hoffmanWordRev w) := by
      simpa [hoffmanWordRev_involutive] using hoffmanRev_coeff f (hoffmanWordRev w)
    rw [hrew] at hw
    have hw' := h (hoffmanWordRev w) hw
    rwa [← isHoffmanOneWord_hoffmanWordRev_iff, hoffmanWordRev_involutive] at hw'

theorem hoffmanRev_mem_hoffmanZero_iff {f : HoffmanAlgebra} :
    hoffmanRev f ∈ HoffmanZero ↔ f ∈ HoffmanDescZero := by
  rw [mem_hoffmanZero_iff, mem_hoffmanDescZero_iff]
  constructor
  · intro h w hw
    rw [← isHoffmanZeroWord_hoffmanWordRev_iff]
    exact h (hoffmanWordRev w) (by rwa [hoffmanRev_coeff])
  · intro h w hw
    have hrew : (hoffmanRev f).coeff w = f.coeff (hoffmanWordRev w) := by
      simpa [hoffmanWordRev_involutive] using hoffmanRev_coeff f (hoffmanWordRev w)
    rw [hrew] at hw
    have hw' := h (hoffmanWordRev w) hw
    rwa [← isHoffmanZeroWord_hoffmanWordRev_iff, hoffmanWordRev_involutive] at hw'

private lemma listShuffle_concat (x y : List HoffmanLetter) (c d : HoffmanLetter) :
    List.Perm (listShuffle (x ++ [c]) (y ++ [d]))
      ((listShuffle x (y ++ [d])).map (· ++ [c]) ++
        (listShuffle (x ++ [c]) y).map (· ++ [d])) := by
  induction x generalizing y with
  | nil =>
    induction y with
    | nil =>
      simp only [List.nil_append, listShuffle_cons_cons, listShuffle_nil_left,
        listShuffle_nil_right, List.map_singleton, List.cons_append]
      exact List.Perm.swap [d, c] [c, d] []
    | cons e y ihy =>
      have h1 := (List.Perm.refl [c :: e :: (y ++ [d])]).append (ihy.map (e :: ·))
      rw [← Multiset.coe_eq_coe] at h1 ⊢
      simp only [List.nil_append, List.cons_append, listShuffle_cons_cons,
        listShuffle_nil_left, List.map_singleton] at h1 ⊢
      rw [h1]
      simp only [List.map_cons, List.map_map, Function.comp_def, List.cons_append,
        ← Multiset.cons_coe, ← Multiset.singleton_add]
      abel
  | cons e x ihx =>
    induction y with
    | nil =>
      have h1 := ((ihx []).map (e :: ·)).append (List.Perm.refl [d :: e :: (x ++ [c])])
      rw [← Multiset.coe_eq_coe] at h1 ⊢
      simp only [List.nil_append, List.cons_append, listShuffle_cons_cons,
        listShuffle_nil_right, List.map_singleton, List.map_append, List.map_map,
        Function.comp_def] at h1 ⊢
      rw [h1]
      simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
      abel
    | cons f y ihy =>
      have h1 := ((ihx (f :: y)).map (e :: ·)).append (ihy.map (f :: ·))
      rw [← Multiset.coe_eq_coe] at h1 ⊢
      simp only [List.cons_append, listShuffle_cons_cons, List.map_append, List.map_map,
        Function.comp_def] at h1 ⊢
      rw [h1]
      simp only [← Multiset.coe_add]
      abel

private lemma listShuffle_reverse_perm (u v : List HoffmanLetter) :
    List.Perm ((listShuffle u v).map List.reverse) (listShuffle u.reverse v.reverse) := by
  induction u using List.reverseRecOn generalizing v with
  | nil => simp
  | append_singleton u a ihu =>
    induction v using List.reverseRecOn with
    | nil => simp
    | append_singleton v b ihv =>
      have h1 := (listShuffle_concat u v a b).map List.reverse
      simp only [List.map_append, List.map_map, Function.comp_def, List.reverse_append,
        List.reverse_singleton, List.singleton_append] at h1 ⊢
      rw [listShuffle_cons_cons]
      have hA : List.Perm ((listShuffle u (v ++ [b])).map fun x ↦ a :: x.reverse)
          ((listShuffle u.reverse (b :: v.reverse)).map (a :: ·)) := by
        simpa only [List.map_map, Function.comp_def, List.reverse_append,
          List.reverse_singleton, List.singleton_append] using (ihu (v ++ [b])).map (a :: ·)
      have hB : List.Perm ((listShuffle (u ++ [a]) v).map fun x ↦ b :: x.reverse)
          ((listShuffle (a :: u.reverse) v.reverse).map (b :: ·)) := by
        simpa only [List.map_map, Function.comp_def, List.reverse_append,
          List.reverse_singleton, List.singleton_append] using ihv.map (b :: ·)
      exact h1.trans (hA.append hB)

/-- `hoffmanRev` is an algebra automorphism for `hoffmanShuffle`. -/
theorem hoffmanRev_hoffmanShuffle (f g : HoffmanAlgebra) :
    hoffmanRev (hoffmanShuffle f g) = hoffmanShuffle (hoffmanRev f) (hoffmanRev g) := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  rw [hoffmanShuffle_single, hoffmanRev_single, hoffmanRev_single, hoffmanShuffle_single, map_smul]
  congr 1
  have hperm :
      List.Perm ((wordShuffle u v).map hoffmanWordRev)
        (wordShuffle (hoffmanWordRev u) (hoffmanWordRev v)) := by
    rw [wordShuffle_def, wordShuffle_def]
    simpa only [hoffmanWordRev_def, FreeMonoid.toList_ofList, List.map_map,
      Function.comp_def] using (listShuffle_reverse_perm u.toList v.toList).map FreeMonoid.ofList
  have hmap_rev (L : List HoffmanWord) :
      hoffmanRev ((L.map fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum) =
        ((L.map hoffmanWordRev).map fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum := by
    induction L with
    | nil => simp
    | cons w ws ih => simp [List.map_cons, List.sum_cons, map_add, hoffmanRev_single, ih]
  rw [hmap_rev]
  exact (hperm.map fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum_eq

private lemma indexStuffle_concat (u v : List ℕ+) (a b : ℕ+) :
    List.Perm (indexStuffle (u ++ [a]) (v ++ [b]))
      ((indexStuffle u (v ++ [b])).map (· ++ [a]) ++
        (indexStuffle (u ++ [a]) v).map (· ++ [b]) ++
        (indexStuffle u v).map (· ++ [a + b])) := by
  induction u generalizing v with
  | nil =>
    induction v with
    | nil =>
      simp only [List.nil_append, indexStuffle_cons_cons, indexStuffle_nil_left,
        indexStuffle_nil_right, List.map_singleton, List.cons_append]
      exact List.Perm.swap [b, a] [a, b] [[a + b]]
    | cons d v ihv =>
      have h1 := ((List.Perm.refl [a :: d :: (v ++ [b])]).append (ihv.map (d :: ·))).append
        (List.Perm.refl [(a + d) :: (v ++ [b])])
      rw [← Multiset.coe_eq_coe] at h1 ⊢
      simp only [List.nil_append, List.cons_append, indexStuffle_cons_cons,
        indexStuffle_nil_left, List.map_nil, List.map_cons, List.map_append, List.map_map,
        Function.comp_def] at h1 ⊢
      rw [h1]
      simp only [← Multiset.cons_coe, ← Multiset.singleton_add, ← Multiset.coe_add]
      abel_nf
  | cons c u ihu =>
    induction v with
    | nil =>
      have h1 := ((ihu []).map (c :: ·)).append (List.Perm.refl [b :: c :: (u ++ [a])]) |>.append
        (List.Perm.refl [(c + b) :: (u ++ [a])])
      rw [← Multiset.coe_eq_coe] at h1 ⊢
      simp only [List.nil_append, List.cons_append, indexStuffle_cons_cons,
        indexStuffle_nil_right, List.map_nil, List.map_cons, List.map_append, List.map_map,
        Function.comp_def] at h1 ⊢
      rw [h1]
      simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
      abel_nf
    | cons d v ihv =>
      have h1 := ((ihu (d :: v)).map (c :: ·)).append (ihv.map (d :: ·)) |>.append
        ((ihu v).map ((c + d) :: ·))
      rw [← Multiset.coe_eq_coe] at h1 ⊢
      simp only [List.cons_append, indexStuffle_cons_cons, List.map_append, List.map_map,
        Function.comp_def] at h1 ⊢
      rw [h1]
      simp only [← Multiset.coe_add]
      abel_nf

/-- `indexStuffle` commutes with list reversal up to list permutation. -/
theorem indexStuffle_perm_reverse (u v : List ℕ+) :
    List.Perm ((indexStuffle u v).map List.reverse) (indexStuffle u.reverse v.reverse) := by
  induction u using List.reverseRecOn generalizing v with
  | nil => simp
  | append_singleton u a ihu =>
    induction v using List.reverseRecOn with
    | nil => simp
    | append_singleton v b ihv =>
      have h1 := (indexStuffle_concat u v a b).map List.reverse
      simp only [List.map_append, List.map_map, Function.comp_def, List.reverse_append,
        List.reverse_singleton, List.singleton_append] at h1 ⊢
      rw [indexStuffle_cons_cons]
      have hA : List.Perm ((indexStuffle u (v ++ [b])).map fun x ↦ a :: x.reverse)
          ((indexStuffle u.reverse (b :: v.reverse)).map (a :: ·)) := by
        simpa only [List.map_map, Function.comp_def, List.reverse_append,
          List.reverse_singleton, List.singleton_append] using (ihu (v ++ [b])).map (a :: ·)
      have hB : List.Perm ((indexStuffle (u ++ [a]) v).map fun x ↦ b :: x.reverse)
          ((indexStuffle (a :: u.reverse) v.reverse).map (b :: ·)) := by
        simpa only [List.map_map, Function.comp_def, List.reverse_append,
          List.reverse_singleton, List.singleton_append] using ihv.map (b :: ·)
      have hC : List.Perm ((indexStuffle u v).map fun x ↦ (a + b) :: x.reverse)
          ((indexStuffle u.reverse v.reverse).map ((a + b) :: ·)) := by
        simpa only [List.map_map, Function.comp_def] using (ihu v).map ((a + b) :: ·)
      exact h1.trans ((hA.append hB).append hC)

/-- Word-level descending harmonic stuffle list. -/
noncomputable def wordDescStuffle (u v : HoffmanWord) : List HoffmanWord :=
  if hu : IsHoffmanDescOneWord u then
    if hv : IsHoffmanDescOneWord v then
      (indexStuffle (hoffmanDescPosIndexEquiv.symm ⟨u, hu⟩)
        (hoffmanDescPosIndexEquiv.symm ⟨v, hv⟩)).map fun ks ↦ (hoffmanDescPosIndexEquiv ks).val
    else []
  else []

/-- The $\mathbb{Q}$-bilinear descending harmonic stuffle product $* : \mathfrak{H} \to
\mathfrak{H} \to \mathfrak{H}$ defined via `indexStuffle` on $\mathfrak{H}^1_{\mathrm{desc}}$. -/
noncomputable def hoffmanDescStuffle : HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra :=
  hoffmanBilinearLift fun u v ↦
    ((wordDescStuffle u v).map fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum

@[simp, grind =]
theorem hoffmanDescStuffle_single (u v : HoffmanWord) (c d : ℚ) :
    hoffmanDescStuffle (MonoidAlgebra.single u c) (MonoidAlgebra.single v d) =
      (c * d) • ((wordDescStuffle u v).map fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum :=
  hoffmanBilinearLift_single _ u v c d

@[simp]
theorem hoffmanRev_ascZ (k : ℕ) : hoffmanRev (hoffmanZ k) = hoffmanDescZ k := by
  rw [← hoffmanRev_descZ k, hoffmanRev_involutive]

/-- `hoffmanRev` intertwines `hoffmanDescStuffle` with `hoffmanStuffle`. -/
theorem hoffmanRev_hoffmanDescStuffle (f g : HoffmanAlgebra) :
    hoffmanRev (hoffmanDescStuffle f g) = hoffmanStuffle (hoffmanRev f) (hoffmanRev g) := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  rw [hoffmanDescStuffle_single, hoffmanRev_single, hoffmanRev_single, hoffmanStuffle_single,
    map_smul]
  congr 1
  by_cases hu : IsHoffmanDescOneWord u
  · by_cases hv : IsHoffmanDescOneWord v
    · have hu' : IsHoffmanOneWord (hoffmanWordRev u) :=
        (isHoffmanOneWord_hoffmanWordRev_iff u).mpr hu
      have hv' : IsHoffmanOneWord (hoffmanWordRev v) :=
        (isHoffmanOneWord_hoffmanWordRev_iff v).mpr hv
      have hperm_idx :
          List.Perm ((indexStuffle (hoffmanDescPosIndexEquiv.symm ⟨u, hu⟩)
              (hoffmanDescPosIndexEquiv.symm ⟨v, hv⟩)).map List.reverse)
            (indexStuffle (hoffmanPosIndexEquiv.symm ⟨hoffmanWordRev u, hu'⟩)
              (hoffmanPosIndexEquiv.symm ⟨hoffmanWordRev v, hv'⟩)) := by
        simpa [hoffmanDescPosIndexEquiv] using
          indexStuffle_perm_reverse (hoffmanDescPosIndexEquiv.symm ⟨u, hu⟩)
            (hoffmanDescPosIndexEquiv.symm ⟨v, hv⟩)
      have hmap_word : ∀ L : List (List ℕ+),
          hoffmanRev (((L.map fun ks ↦ (hoffmanDescPosIndexEquiv ks).val).map
              fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum) =
            (((L.map List.reverse).map fun ks ↦ (hoffmanPosIndexEquiv ks).val).map
              fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum := by
        intro L
        induction L with
        | nil => simp
        | cons ks rest ih =>
          simp only [List.map_cons, List.sum_cons, map_add]
          rw [ih, hoffmanRev_single, hoffmanDescPosIndexEquiv_apply,
            hoffmanWordRev_descWordOfIndex, hoffmanPosIndexEquiv_apply, List.map_reverse]
      have hL := hmap_word (indexStuffle (hoffmanDescPosIndexEquiv.symm ⟨u, hu⟩)
        (hoffmanDescPosIndexEquiv.symm ⟨v, hv⟩))
      have hwd : wordDescStuffle u v = (indexStuffle (hoffmanDescPosIndexEquiv.symm ⟨u, hu⟩)
          (hoffmanDescPosIndexEquiv.symm ⟨v, hv⟩)).map
          fun ks ↦ (hoffmanDescPosIndexEquiv ks).val := by
        rw [wordDescStuffle]
        simp only [hu, hv, ↓reduceDIte]
      rw [hwd, hL, wordStuffle_of_isHoffmanOneWord hu' hv']
      exact ((hperm_idx.map fun ks ↦ (hoffmanPosIndexEquiv ks).val).map
        fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum_eq
    · have hv' : ¬ IsHoffmanOneWord (hoffmanWordRev v) :=
        (isHoffmanOneWord_hoffmanWordRev_iff v).not.mpr hv
      have h1 : wordDescStuffle u v = [] := by
        rw [wordDescStuffle]
        simp only [hu, hv, ↓reduceDIte]
      have h2 : wordStuffle (hoffmanWordRev u) (hoffmanWordRev v) = [] := by
        change (if _ : IsHoffmanOneWord (hoffmanWordRev u) then
          if _ : IsHoffmanOneWord (hoffmanWordRev v) then _ else [] else []) = []
        simp only [dite_eq_right hv']
        split_ifs <;> rfl
      rw [h1, h2]
      simp
  · have hu' : ¬ IsHoffmanOneWord (hoffmanWordRev u) :=
      (isHoffmanOneWord_hoffmanWordRev_iff u).not.mpr hu
    have h1 : wordDescStuffle u v = [] := by
      rw [wordDescStuffle]
      simp only [hu, ↓reduceDIte]
    have h2 : wordStuffle (hoffmanWordRev u) (hoffmanWordRev v) = [] := by
      change (if _ : IsHoffmanOneWord (hoffmanWordRev u) then _ else []) = []
      exact dite_eq_right hu'
    rw [h1, h2]
    simp

/-- Commutativity of `hoffmanDescStuffle`. -/
theorem hoffmanDescStuffle_comm (f g : HoffmanAlgebra) :
    hoffmanDescStuffle f g = hoffmanDescStuffle g f := by
  apply Function.Injective.eq_iff (f := hoffmanRev) (fun _ _ h ↦ by
    simpa using congrArg hoffmanRev h) |>.mp
  rw [hoffmanRev_hoffmanDescStuffle, hoffmanRev_hoffmanDescStuffle, hoffmanStuffle_comm]

/-- Depth-one stuffle identity for descending words:
$z_a * z_b = z_a z_b + z_b z_a + z_{a+b}$ for $a, b \ge 1$. -/
theorem hoffmanDescStuffle_hoffmanDescZ_pair {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    hoffmanDescStuffle (hoffmanDescZ a) (hoffmanDescZ b) =
      hoffmanDescZ a * hoffmanDescZ b + hoffmanDescZ b * hoffmanDescZ a + hoffmanDescZ (a + b) := by
  have ha_rev : hoffmanRev (hoffmanDescZ a) = hoffmanZ a := hoffmanRev_descZ a
  have hb_rev : hoffmanRev (hoffmanDescZ b) = hoffmanZ b := hoffmanRev_descZ b
  let pa : ℕ+ := ⟨a, ha⟩
  let pb : ℕ+ := ⟨b, hb⟩
  have hza : hoffmanZ a = MonoidAlgebra.single (hoffmanPosIndexEquiv [pa]).val 1 := by
    rw [hoffmanPosIndexEquiv_apply, List.map_singleton, hoffmanWordOfIndex_cons,
      hoffmanWordOfIndex_nil, mul_one, hoffmanZ_def, hoffmanY_def, hoffmanX_def,
      MonoidAlgebra.single_pow, one_pow, MonoidAlgebra.single_mul_single, one_mul]
    rfl
  have hzb : hoffmanZ b = MonoidAlgebra.single (hoffmanPosIndexEquiv [pb]).val 1 := by
    rw [hoffmanPosIndexEquiv_apply, List.map_singleton, hoffmanWordOfIndex_cons,
      hoffmanWordOfIndex_nil, mul_one, hoffmanZ_def, hoffmanY_def, hoffmanX_def,
      MonoidAlgebra.single_pow, one_pow, MonoidAlgebra.single_mul_single, one_mul]
    rfl
  have hba : MonoidAlgebra.single (hoffmanPosIndexEquiv [pa, pb]).val (1 : ℚ) =
      hoffmanZ a * hoffmanZ b := by
    rw [hoffmanPosIndexEquiv_apply, List.map_cons, List.map_singleton, hoffmanWordOfIndex_cons,
      hoffmanWordOfIndex_cons, hoffmanWordOfIndex_nil, mul_one, ← one_mul (1 : ℚ),
      ← MonoidAlgebra.single_mul_single, hza, hzb]
    simp [hoffmanPosIndexEquiv_apply]
  have hab : MonoidAlgebra.single (hoffmanPosIndexEquiv [pb, pa]).val (1 : ℚ) =
      hoffmanZ b * hoffmanZ a := by
    rw [hoffmanPosIndexEquiv_apply, List.map_cons, List.map_singleton, hoffmanWordOfIndex_cons,
      hoffmanWordOfIndex_cons, hoffmanWordOfIndex_nil, mul_one, ← one_mul (1 : ℚ),
      ← MonoidAlgebra.single_mul_single, hza, hzb]
    simp [hoffmanPosIndexEquiv_apply]
  have hadd : MonoidAlgebra.single (hoffmanPosIndexEquiv [pa + pb]).val (1 : ℚ) =
      hoffmanZ (a + b) := by
    rw [hoffmanPosIndexEquiv_apply, List.map_singleton, hoffmanWordOfIndex_cons,
      hoffmanWordOfIndex_nil, mul_one, hoffmanZ_def, hoffmanY_def, hoffmanX_def,
      MonoidAlgebra.single_pow, one_pow, MonoidAlgebra.single_mul_single, one_mul]
    rfl
  have hst : hoffmanStuffle (hoffmanZ a) (hoffmanZ b) =
      hoffmanZ b * hoffmanZ a + hoffmanZ a * hoffmanZ b + hoffmanZ (a + b) := by
    conv_lhs => rw [hza, hzb, hoffmanStuffle_posIndex_single]
    simp only [indexStuffle_cons_cons, indexStuffle_nil_left, indexStuffle_nil_right,
      List.nil_append, List.cons_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, hba, hab, hadd]
    abel_nf
  have heq : hoffmanRev (hoffmanDescStuffle (hoffmanDescZ a) (hoffmanDescZ b)) =
      hoffmanRev (hoffmanDescZ a * hoffmanDescZ b + hoffmanDescZ b * hoffmanDescZ a +
        hoffmanDescZ (a + b)) := by
    rw [hoffmanRev_hoffmanDescStuffle, ha_rev, hb_rev, hst, map_add, map_add,
      hoffmanRev_mul, hoffmanRev_mul, ha_rev, hb_rev, hoffmanRev_descZ]
  simpa using congrArg hoffmanRev heq

/-- Double-shuffle defect $\mathrm{ds}(u, v) = u * v - u \mathbin{\mathrm{sh}} v$ in the descending
Hoffman algebra. -/
noncomputable def hoffmanDescDs (u v : HoffmanAlgebra) : HoffmanAlgebra :=
  hoffmanDescStuffle u v - hoffmanShuffle u v

theorem hoffmanDescDs_def (u v : HoffmanAlgebra) :
    hoffmanDescDs u v = hoffmanDescStuffle u v - hoffmanShuffle u v := by rfl

/-- Canonical descending evaluation lift $\mathfrak{H} \to V$, sending $1 \mapsto F([])$ and
$x^{k_1-1} y \cdots x^{k_r-1} y \mapsto F([k_1, \dots, k_r])$. -/
noncomputable def hoffmanDescEval {V : Type*} [AddCommGroup V] [Module ℚ V]
    (F : List ℕ → V) : HoffmanAlgebra →ₗ[ℚ] V :=
  hoffmanLinearLift fun w : HoffmanWord ↦
    if hw : IsHoffmanDescOneWord w then
      F ((hoffmanDescPosIndexEquiv.symm ⟨w, hw⟩).map PNat.val)
    else 0

@[simp, grind =]
theorem hoffmanDescEval_single {V : Type*} [AddCommGroup V] [Module ℚ V] (F : List ℕ → V)
    (w : HoffmanWord) (c : ℚ) :
    hoffmanDescEval F (MonoidAlgebra.single w c) =
      c • if hw : IsHoffmanDescOneWord w then
            F ((hoffmanDescPosIndexEquiv.symm ⟨w, hw⟩).map PNat.val) else 0 :=
  hoffmanLinearLift_single _ w c

@[simp, grind =]
theorem hoffmanDescEval_one {V : Type*} [AddCommGroup V] [Module ℚ V] (F : List ℕ → V) :
    hoffmanDescEval F 1 = F [] := by
  change hoffmanDescEval F (MonoidAlgebra.single 1 1) = F []
  have h1 : IsHoffmanDescOneWord 1 := Or.inl rfl
  rw [hoffmanDescEval_single, one_smul]
  simp only [h1, ↓reduceDIte]
  have hsymm : hoffmanDescPosIndexEquiv.symm ⟨1, h1⟩ = [] :=
    hoffmanDescPosIndexEquiv.symm_apply_eq.mpr rfl
  rw [hsymm, List.map_nil]

theorem hoffmanDescEval_wordOfIndex {V : Type*} [AddCommGroup V] [Module ℚ V] (F : List ℕ → V)
    {k : List ℕ} (hk : ∀ c ∈ k, 1 ≤ c) :
    hoffmanDescEval F (MonoidAlgebra.single (hoffmanDescWordOfIndex k) 1) = F k := by
  let pk : List ℕ+ := k.pmap (fun c (hc : 1 ≤ c) ↦ (⟨c, hc⟩ : ℕ+)) hk
  have hpk : pk.map PNat.val = k := by
    dsimp only [pk]
    induction k with
    | nil => rfl
    | cons a as ih => exact congrArg (a :: ·) (ih fun c hc ↦ hk c (List.mem_cons_of_mem a hc))
  have hw : IsHoffmanDescOneWord (hoffmanDescWordOfIndex k) := by
    rw [← hpk]; exact (hoffmanDescPosIndexEquiv pk).property
  rw [hoffmanDescEval_single, one_smul]
  simp only [hw, ↓reduceDIte]
  have hsub : (⟨hoffmanDescWordOfIndex k, hw⟩ : {w : HoffmanWord // IsHoffmanDescOneWord w}) =
      hoffmanDescPosIndexEquiv pk := by
    apply Subtype.ext
    rw [hoffmanDescPosIndexEquiv_apply, hpk]
  rw [hsub, Equiv.symm_apply_apply, hpk]

@[simp, grind =]
theorem hoffmanDescEval_hoffmanDescZ {V : Type*} [AddCommGroup V] [Module ℚ V] (F : List ℕ → V)
    {k : ℕ} (hk : 1 ≤ k) :
    hoffmanDescEval F (hoffmanDescZ k) = F [k] := by
  rw [hoffmanDescZ_eq_single]
  exact hoffmanDescEval_wordOfIndex F (by simpa using hk)

@[simp]
theorem hoffmanDescEval_hoffmanDescZ_mul {V : Type*} [AddCommGroup V] [Module ℚ V]
    (F : List ℕ → V) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    hoffmanDescEval F (hoffmanDescZ a * hoffmanDescZ b) = F [a, b] := by
  rw [hoffmanDescZ_eq_single, hoffmanDescZ_eq_single, MonoidAlgebra.single_mul_single, one_mul,
    ← hoffmanDescWordOfIndex_append]
  change hoffmanDescEval F (MonoidAlgebra.single (hoffmanDescWordOfIndex [a, b]) 1) = F [a, b]
  exact hoffmanDescEval_wordOfIndex F (by simp [ha, hb])

/-- `hoffmanDescEval F f` coincides with ascending `hoffmanEval (F ∘ List.reverse) (hoffmanRev f)`.
-/
theorem hoffmanDescEval_eq_hoffmanEval_rev {V : Type*} [AddCommGroup V] [Module ℚ V]
    (F : List ℕ → V) (f : HoffmanAlgebra) :
    hoffmanDescEval F f = hoffmanEval (fun k ↦ F k.reverse) (hoffmanRev f) := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f, Finsupp.sum, map_sum]
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single f, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [hoffmanDescEval_single, hoffmanRev_single, hoffmanEval_single]
  congr 1
  by_cases hw : IsHoffmanDescOneWord w
  · have hw' : IsHoffmanOneWord (hoffmanWordRev w) :=
      (isHoffmanOneWord_hoffmanWordRev_iff w).mpr hw
    simp only [hw, hw', ↓reduceDIte]
    congr 1
    have hrev : hoffmanPosIndexEquiv.symm ⟨hoffmanWordRev w, hw'⟩ =
        (hoffmanDescPosIndexEquiv.symm ⟨w, hw⟩).reverse := by
      simp [hoffmanDescPosIndexEquiv]
    rw [hrev, List.map_reverse, List.reverse_reverse]
  · have hw' : ¬ IsHoffmanOneWord (hoffmanWordRev w) :=
      (isHoffmanOneWord_hoffmanWordRev_iff w).not.mpr hw
    simp only [hw, hw', ↓reduceDIte]

/-- On descending MZVs (`MultipleZeta.multipleZeta`), `hoffmanDescEval multipleZeta f` equals
`hoffmanEval mzv (hoffmanRev f)`. -/
theorem hoffmanDescEval_multipleZeta_eq_mzv_rev (f : HoffmanAlgebra) :
    hoffmanDescEval multipleZeta f = hoffmanEval mzv (hoffmanRev f) := by
  rw [hoffmanDescEval_eq_hoffmanEval_rev]
  exact congrArg (hoffmanEval · (hoffmanRev f)) (funext fun k ↦ (mzv_def k).symm)

/-- **Double-shuffle relation for descending MZVs**: for all $u, v \in
\mathfrak{H}^0_{\mathrm{desc}}$ (and in particular for $u, v \in \mathfrak{H}^{\ge 2}$),
$\zeta(\mathrm{ds}(u, v)) = 0$. -/
theorem hoffmanDescEval_multipleZeta_ds {u v : HoffmanAlgebra}
    (hu : u ∈ HoffmanDescZero) (hv : v ∈ HoffmanDescZero) :
    hoffmanDescEval multipleZeta (hoffmanDescDs u v) = 0 := by
  rw [hoffmanDescEval_multipleZeta_eq_mzv_rev, hoffmanDescDs_def, map_sub,
    hoffmanRev_hoffmanDescStuffle, hoffmanRev_hoffmanShuffle, map_sub]
  have hu' : hoffmanRev u ∈ HoffmanZero := hoffmanRev_mem_hoffmanZero_iff.mpr hu
  have hv' : hoffmanRev v ∈ HoffmanZero := hoffmanRev_mem_hoffmanZero_iff.mpr hv
  rw [hoffmanEval_mzv_stuffle hu' hv', hoffmanEval_mzv_shuffle hu' hv', sub_self]

private lemma hoffmanX_mul_descZ_eq (k : ℕ) (hk : 1 ≤ k) :
    hoffmanX * hoffmanDescZ k = hoffmanDescZ (k + 1) := by
  rw [hoffmanDescZ_def, hoffmanDescZ_def, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hk,
    Nat.add_sub_cancel]

private lemma hoffmanShuffle_single_x_pow_mul_y (m : ℕ) :
    hoffmanX ^ m * hoffmanY =
      MonoidAlgebra.single (FreeMonoid.of .x ^ m * FreeMonoid.of .y) 1 := by
  rw [hoffmanX_def, hoffmanY_def, MonoidAlgebra.single_pow, one_pow,
    MonoidAlgebra.single_mul_single, one_mul]

private lemma hoffmanShuffle_descZ_zero_left (n : ℕ) :
    hoffmanShuffle (hoffmanDescZ 1) (hoffmanDescZ (n + 1)) =
      hoffmanDescZ (n + 1) * hoffmanDescZ 1 +
        ∑ j ∈ Finset.range (n + 1), hoffmanDescZ (1 + j) * hoffmanDescZ (n + 1 - j) := by
  induction n with
  | zero =>
    have hsh : hoffmanShuffle hoffmanY hoffmanY = (2 : ℚ) • (hoffmanY * hoffmanY) := by
      rw [hoffmanY_def, ← mul_one (FreeMonoid.of HoffmanLetter.y), hoffmanShuffle_of_mul_single]
      simp [MonoidAlgebra.single_mul_single, two_smul]
    have hz1 : hoffmanDescZ 1 = hoffmanY := by
      rw [hoffmanDescZ_def, Nat.sub_self, pow_zero, one_mul]
    rw [zero_add, Finset.range_one, Finset.sum_singleton, Nat.add_zero, Nat.sub_zero, hz1, hsh,
      two_smul]
  | succ n ih =>
    have hl : hoffmanDescZ 1 = MonoidAlgebra.single (FreeMonoid.of .y * 1) 1 := by
      rw [hoffmanDescZ_def, Nat.sub_self, pow_zero, one_mul, hoffmanY_def, mul_one]
    have hr : hoffmanDescZ (n + 2) =
        MonoidAlgebra.single (FreeMonoid.of .x * (FreeMonoid.of .x ^ n * FreeMonoid.of .y)) 1 := by
      rw [hoffmanDescZ_def, show n + 2 - 1 = n + 1 by omega,
        hoffmanShuffle_single_x_pow_mul_y, pow_succ', mul_assoc]
    have hr' : MonoidAlgebra.single (FreeMonoid.of .x ^ n * FreeMonoid.of .y) (1 : ℚ) =
        hoffmanDescZ (n + 1) := by
      rw [hoffmanDescZ_def, Nat.add_sub_cancel, hoffmanShuffle_single_x_pow_mul_y]
    rw [hl, hr, hoffmanShuffle_of_mul_single]
    have h1 : MonoidAlgebra.single (FreeMonoid.of HoffmanLetter.y) (1 : ℚ) = hoffmanDescZ 1 := by
      rw [hoffmanDescZ_def, Nat.sub_self, pow_zero, one_mul, hoffmanY_def]
    have h2 : MonoidAlgebra.single (FreeMonoid.of HoffmanLetter.x) (1 : ℚ) = hoffmanX :=
      hoffmanX_def.symm
    have h3 : MonoidAlgebra.single (1 : HoffmanWord) (1 : ℚ) = 1 := rfl
    have h4 : MonoidAlgebra.single
        (FreeMonoid.of HoffmanLetter.x * (FreeMonoid.of .x ^ n * FreeMonoid.of .y)) (1 : ℚ) =
        hoffmanDescZ (n + 2) := hr.symm
    have h5 : MonoidAlgebra.single (FreeMonoid.of HoffmanLetter.y * 1) (1 : ℚ) =
        hoffmanDescZ 1 := by
      rw [mul_one, h1]
    rw [h1, h2, h3, h4, h5, hoffmanShuffle_one_left, hr', ih, mul_add, ← mul_assoc,
      hoffmanX_mul_descZ_eq (n + 1) (by omega), Finset.mul_sum]
    have heq : ∑ k ∈ Finset.range (n + 1),
        hoffmanX * (hoffmanDescZ (1 + k) * hoffmanDescZ (n + 1 - k)) =
        ∑ k ∈ Finset.range (n + 1),
          hoffmanDescZ (1 + (k + 1)) * hoffmanDescZ (n + 2 - (k + 1)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← mul_assoc, hoffmanX_mul_descZ_eq (1 + k) (by omega),
        show 1 + (k + 1) = 1 + k + 1 by omega, show n + 2 - (k + 1) = n + 1 - k by omega]
    rw [heq, Finset.sum_range_succ' (fun j ↦ hoffmanDescZ (1 + j) * hoffmanDescZ (n + 2 - j))
      (n + 1), Nat.add_zero, Nat.sub_zero]
    abel

private lemma hoffmanShuffle_descZ_step (m n : ℕ) :
    hoffmanShuffle (hoffmanDescZ (m + 1)) (hoffmanDescZ (n + 1)) =
      (∑ j ∈ Finset.range (m + 1),
          (Nat.choose (n + j) j : ℚ) •
            (hoffmanDescZ (n + 1 + j) * hoffmanDescZ (m + 1 - j))) +
        (∑ j ∈ Finset.range (n + 1),
          (Nat.choose (m + j) j : ℚ) •
            (hoffmanDescZ (m + 1 + j) * hoffmanDescZ (n + 1 - j))) := by
  induction k_sum : m + n using Nat.strong_induction_on generalizing m n with
  | ind s ih =>
    cases m with
    | zero =>
      simpa using hoffmanShuffle_descZ_zero_left n
    | succ m =>
      cases n with
      | zero =>
        rw [hoffmanShuffle_comm, hoffmanShuffle_descZ_zero_left (m + 1), add_comm]
        simp
      | succ n =>
        have hl : hoffmanDescZ (m + 2) =
            MonoidAlgebra.single (FreeMonoid.of .x * (FreeMonoid.of .x ^ m * FreeMonoid.of .y))
              1 := by
          rw [hoffmanDescZ_def, show m + 2 - 1 = m + 1 by omega,
            hoffmanShuffle_single_x_pow_mul_y, pow_succ', mul_assoc]
        have hr : hoffmanDescZ (n + 2) =
            MonoidAlgebra.single (FreeMonoid.of .x * (FreeMonoid.of .x ^ n * FreeMonoid.of .y))
              1 := by
          rw [hoffmanDescZ_def, show n + 2 - 1 = n + 1 by omega,
            hoffmanShuffle_single_x_pow_mul_y, pow_succ', mul_assoc]
        have hl' : MonoidAlgebra.single (FreeMonoid.of .x ^ m * FreeMonoid.of .y) (1 : ℚ) =
            hoffmanDescZ (m + 1) := by
          rw [hoffmanDescZ_def, Nat.add_sub_cancel, hoffmanShuffle_single_x_pow_mul_y]
        have hr' : MonoidAlgebra.single (FreeMonoid.of .x ^ n * FreeMonoid.of .y) (1 : ℚ) =
            hoffmanDescZ (n + 1) := by
          rw [hoffmanDescZ_def, Nat.add_sub_cancel, hoffmanShuffle_single_x_pow_mul_y]
        have hx : MonoidAlgebra.single (FreeMonoid.of HoffmanLetter.x) (1 : ℚ) = hoffmanX :=
          hoffmanX_def.symm
        rw [show m + 1 + 1 = m + 2 by rfl, show n + 1 + 1 = n + 2 by rfl, hl, hr,
          hoffmanShuffle_of_mul_single, ← hl, ← hr, hl', hr', hx]
        rw [ih (m + (n + 1)) (by omega) m (n + 1) rfl,
          ih ((m + 1) + n) (by omega) (m + 1) n rfl]
        rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        have hstep (k_lim A B : ℕ) :
            (∑ j ∈ Finset.range (k_lim + 1),
                hoffmanX * ((Nat.choose (A + j) j : ℚ) •
                  (hoffmanDescZ (A + 1 + j) * hoffmanDescZ (B + 1 - j)))) =
              ∑ j ∈ Finset.range (k_lim + 1),
                (Nat.choose (A + j) j : ℚ) •
                  (hoffmanDescZ (A + 2 + j) * hoffmanDescZ (B + 1 - j)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_smul_comm, ← mul_assoc, hoffmanX_mul_descZ_eq (A + 1 + j) (by omega),
            show A + 1 + j + 1 = A + 2 + j by omega]
        have hA2' : (∑ j ∈ Finset.range (n + 1 + 1),
            hoffmanX * ((Nat.choose (m + j) j : ℚ) •
              (hoffmanDescZ (m + 1 + j) * hoffmanDescZ (n + 1 + 1 - j)))) =
            ∑ j ∈ Finset.range (n + 2), (Nat.choose (m + j) j : ℚ) •
              (hoffmanDescZ (m + 2 + j) * hoffmanDescZ (n + 2 - j)) := by
          simpa only [show n + 1 + 1 = n + 2 by omega] using hstep (n + 1) m (n + 1)
        have hB1' : (∑ j ∈ Finset.range (m + 1 + 1),
            hoffmanX * ((Nat.choose (n + j) j : ℚ) •
              (hoffmanDescZ (n + 1 + j) * hoffmanDescZ (m + 1 + 1 - j)))) =
            ∑ j ∈ Finset.range (m + 2), (Nat.choose (n + j) j : ℚ) •
              (hoffmanDescZ (n + 2 + j) * hoffmanDescZ (m + 2 - j)) := by
          simpa only [show m + 1 + 1 = m + 2 by omega] using hstep (m + 1) n (m + 1)
        have hA1' : (∑ j ∈ Finset.range (m + 1),
            hoffmanX * ((Nat.choose (n + 1 + j) j : ℚ) •
              (hoffmanDescZ (n + 1 + 1 + j) * hoffmanDescZ (m + 1 - j)))) =
            ∑ j ∈ Finset.range (m + 1), (Nat.choose (n + 1 + j) j : ℚ) •
              (hoffmanDescZ (n + 2 + (j + 1)) * hoffmanDescZ (m + 2 - (j + 1))) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_smul_comm, ← mul_assoc, hoffmanX_mul_descZ_eq (n + 1 + 1 + j) (by omega),
            show n + 1 + 1 + j + 1 = n + 2 + (j + 1) by omega,
            show m + 1 - j = m + 2 - (j + 1) by omega]
        have hB2' : (∑ j ∈ Finset.range (n + 1),
            hoffmanX * ((Nat.choose (m + 1 + j) j : ℚ) •
              (hoffmanDescZ (m + 1 + 1 + j) * hoffmanDescZ (n + 1 - j)))) =
            ∑ j ∈ Finset.range (n + 1), (Nat.choose (m + 1 + j) j : ℚ) •
              (hoffmanDescZ (m + 2 + (j + 1)) * hoffmanDescZ (n + 2 - (j + 1))) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_smul_comm, ← mul_assoc, hoffmanX_mul_descZ_eq (m + 1 + 1 + j) (by omega),
            show m + 1 + 1 + j + 1 = m + 2 + (j + 1) by omega,
            show n + 1 - j = n + 2 - (j + 1) by omega]
        rw [hA1', hA2', hB1', hB2']
        have hcomb (K L : ℕ) :
            (∑ j ∈ Finset.range (K + 1), (Nat.choose (L + 1 + j) j : ℚ) •
                (hoffmanDescZ (L + 2 + (j + 1)) * hoffmanDescZ (K + 2 - (j + 1)))) +
              (∑ j ∈ Finset.range (K + 2), (Nat.choose (L + j) j : ℚ) •
                (hoffmanDescZ (L + 2 + j) * hoffmanDescZ (K + 2 - j))) =
              ∑ j ∈ Finset.range (K + 2), (Nat.choose (L + 1 + j) j : ℚ) •
                (hoffmanDescZ (L + 2 + j) * hoffmanDescZ (K + 2 - j)) := by
          rw [Finset.sum_range_succ' (fun j ↦ (Nat.choose (L + j) j : ℚ) •
              (hoffmanDescZ (L + 2 + j) * hoffmanDescZ (K + 2 - j))) (K + 1),
            Finset.sum_range_succ' (fun j ↦ (Nat.choose (L + 1 + j) j : ℚ) •
              (hoffmanDescZ (L + 2 + j) * hoffmanDescZ (K + 2 - j))) (K + 1)]
          simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, one_smul]
          have hsum :
              (∑ j ∈ Finset.range (K + 1), (Nat.choose (L + 1 + j) j : ℚ) •
                  (hoffmanDescZ (L + 2 + (j + 1)) * hoffmanDescZ (K + 2 - (j + 1)))) +
                (∑ j ∈ Finset.range (K + 1), (Nat.choose (L + (j + 1)) (j + 1) : ℚ) •
                  (hoffmanDescZ (L + 2 + (j + 1)) * hoffmanDescZ (K + 2 - (j + 1)))) =
                ∑ j ∈ Finset.range (K + 1), (Nat.choose (L + 1 + (j + 1)) (j + 1) : ℚ) •
                  (hoffmanDescZ (L + 2 + (j + 1)) * hoffmanDescZ (K + 2 - (j + 1))) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← add_smul]
            congr 1
            norm_cast
            rw [show L + 1 + (j + 1) = L + (j + 1) + 1 by omega, Nat.choose_succ_succ',
              show L + (j + 1) = L + 1 + j by omega, add_comm]
          rw [← add_assoc, add_comm (∑ j ∈ Finset.range (K + 1), _),
            add_comm _ (hoffmanDescZ _ * _)]
          rw [add_comm (∑ k ∈ Finset.range (K + 1),
              (Nat.choose (L + (k + 1)) (k + 1) : ℚ) •
                (hoffmanDescZ (L + 2 + (k + 1)) * hoffmanDescZ (K + 2 - (k + 1)))),
            hsum, add_comm]
        calc
          _ = ((∑ j ∈ Finset.range (m + 1), (Nat.choose (n + 1 + j) j : ℚ) •
                (hoffmanDescZ (n + 2 + (j + 1)) * hoffmanDescZ (m + 2 - (j + 1)))) +
              (∑ j ∈ Finset.range (m + 2), (Nat.choose (n + j) j : ℚ) •
                (hoffmanDescZ (n + 2 + j) * hoffmanDescZ (m + 2 - j)))) +
              ((∑ j ∈ Finset.range (n + 1), (Nat.choose (m + 1 + j) j : ℚ) •
                (hoffmanDescZ (m + 2 + (j + 1)) * hoffmanDescZ (n + 2 - (j + 1)))) +
              (∑ j ∈ Finset.range (n + 2), (Nat.choose (m + j) j : ℚ) •
                (hoffmanDescZ (m + 2 + j) * hoffmanDescZ (n + 2 - j)))) := by abel
          _ = _ := by rw [hcomb m n, hcomb n m]

/-- **Depth-one shuffle formula** for descending Hoffman words ($a, b \ge 1$):
$$z_a \mathbin{\mathrm{sh}} z_b = \sum_{j=0}^{a-1} \binom{b-1+j}{j} z_{b+j} z_{a-j}
  + \sum_{j=0}^{b-1} \binom{a-1+j}{j} z_{a+j} z_{b-j}.$$ -/
theorem hoffmanShuffle_hoffmanDescZ_pair {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    hoffmanShuffle (hoffmanDescZ a) (hoffmanDescZ b) =
      (∑ j ∈ Finset.range a,
          (Nat.choose (b - 1 + j) j : ℚ) • (hoffmanDescZ (b + j) * hoffmanDescZ (a - j))) +
        (∑ j ∈ Finset.range b,
          (Nat.choose (a - 1 + j) j : ℚ) • (hoffmanDescZ (a + j) * hoffmanDescZ (b - j))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ha
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hb
  simpa only [Nat.add_sub_cancel] using hoffmanShuffle_descZ_step m n

end ReversalAndDoubleShuffle

end PaperLib.MultipleEisenstein
