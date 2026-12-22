module

public import PaperLib.Combinatorics.Additive.SidonSequence

/-!
# Greedy Sidon Sequences, Override Extensions, Mian–Chowla, and Zhang Sequences

This module formalizes one-step Sidon admissibility `Nat.IsSidonExt` in $\mathbb{N}$, the greedy
extension operator `Nat.greedySidonNext`, the general override-aware greedy Sidon sequence
`Nat.greedySidonSeq`, a finite-prefix certification bridge `Nat.greedySidonSeq_eq_of_prefix_cert`,
and the canonical Mian–Chowla sequence `Nat.mianChowlaSeq` and Zhang sequence `Nat.zhangSeq`
together with their certified initial terms and separation at index $14$.

## Main declarations

* `Nat.IsSidonExt`, `Nat.isSidonExt_def`, `Nat.isSidonExt_iff`,
  `Nat.IsSidonExt.instDecidable`, `Nat.IsSidonExt.lt`, `Nat.IsSidonExt.pos`,
  `Nat.IsSidonExt.add_ne`, `Nat.IsSidonExt.mono`, `Nat.isSidonExt_zero_iff`,
  `Nat.isSidonExt_congr`: one-step Sidon admissibility predicate and structural API.
* `Nat.exists_isSidonExt`, `Nat.not_isSidonExt_zero`, `Nat.exists_not_isSidonExt`,
  `Nat.isPosSidonSeq_iff_forall_isSidonExt`: non-vacuity and non-tautology witnesses and the
  stepwise characterization of positive Sidon sequences.
* `Nat.greedySidonNext`, `Nat.greedySidonNext_def`, `Nat.greedySidonNext_spec`,
  `Nat.greedySidonNext_pos`, `Nat.lt_greedySidonNext`, `Nat.greedySidonNext_le`,
  `Nat.lt_greedySidonNext_imp_not_isSidonExt`, `Nat.greedySidonNext_eq_of_isSidonExt_of_min`,
  `Nat.greedySidonNext_zero`, `Nat.greedySidonNext_congr`: greedy minimal admissible extension.
* `Nat.greedySidonSeq`, `Nat.greedySidonSeq_def`, `Nat.greedySidonSeq_spec`,
  `Nat.greedySidonSeq_pos`, `Nat.strictMono_greedySidonSeq`,
  `Nat.isPosSidonSeq_greedySidonSeq`: total override-aware greedy Sidon sequence and its
  unconditional `Nat.IsPosSidonSeq` property for every `override : ℕ → Option ℕ`.
* `Nat.greedySidonSeq_eq_greedySidonNext_of_none`, `Nat.greedySidonSeq_eq_of_some`,
  `Nat.greedySidonSeq_eq_greedySidonNext_of_some_not`, `Nat.greedySidonSeq_zero_of_none`,
  `Nat.greedySidonSeq_eq_of_override_eq`, `Nat.isSidonExt_of_strictMono_of_isAddSidon`,
  `Nat.greedySidonSeq_eq_of_prefix_cert`: step equations, prefix agreement under matching
  overrides, and finite-prefix certification bridge.
* `Nat.mianChowlaSeq`, `Nat.mianChowlaSeq_def`, `Nat.isPosSidonSeq_mianChowlaSeq`,
  `Nat.mianChowlaSeq_zero`, `Nat.mianChowlaSeq_eq_greedySidonNext`: the Mian–Chowla greedy Sidon
  sequence.
* `Nat.zhangOverride`, `Nat.zhangOverride_def`, `Nat.zhangOverride_fourteen`,
  `Nat.zhangOverride_of_ne`, `Nat.zhangSeq`, `Nat.zhangSeq_def`, `Nat.isPosSidonSeq_zhangSeq`,
  `Nat.zhangSeq_eq_mianChowlaSeq_of_lt`, `Nat.zhangSeq_eq_greedySidonNext_of_ne`,
  `Nat.zhangSeq_zero`: Zhang's override at index $14$ ($z_{14} = 229$) and Zhang sequence.
* `Nat.mianChowlaSeq_prefix_eq`, `Nat.mianChowlaSeq_eq_getD`, `Nat.mianChowlaSeq_one`, ...,
  `Nat.mianChowlaSeq_fourteen`, `Nat.isSidonExt_mianChowlaSeq_fourteen_229`,
  `Nat.isSidonExt_zhangSeq_fourteen_229`, `Nat.zhangSeq_fourteen`,
  `Nat.mianChowlaSeq_ne_zhangSeq`: certified initial values $[1, 2, 4, 8, 13, 21, 31, 45, 66, 81,
  97, 123, 148, 182, 204]$ of `Nat.mianChowlaSeq`, active override certification `zhangSeq 14 =
  229`, and sequence separation `Nat.mianChowlaSeq ≠ Nat.zhangSeq`.

## References

* Raffaele Salvia, *A New Lower Bound for the Distinct Distance Constant*, arXiv:1412.7157
  (2014) (source licensed under CC BY 3.0).
-/

@[expose] public section

namespace Nat

/-! ### Sidon Admissibility and the Greedy Step Operator -/

/-- One-step Sidon admissibility: `x : ℕ` validly extends the prefix `a 0, ..., a (n - 1)` if
every earlier term is strictly less than `x`, `0 < x`, and no sum `a i + a j` (`i, j < n`) equals
`a k + x` (`k < n`). -/
def IsSidonExt (a : ℕ → ℕ) (n x : ℕ) : Prop :=
  (∀ i < n, a i < x) ∧ (0 < x) ∧ ∀ i < n, ∀ j < n, ∀ k < n, a i + a j ≠ a k + x

/-- Definitional equality unfolding `Nat.IsSidonExt`. -/
theorem isSidonExt_def (a : ℕ → ℕ) (n x : ℕ) :
    IsSidonExt a n x =
      ((∀ i < n, a i < x) ∧ (0 < x) ∧ ∀ i < n, ∀ j < n, ∀ k < n, a i + a j ≠ a k + x) :=
  rfl

/-- Logical characterization unfolding `Nat.IsSidonExt`. -/
@[simp, grind =]
theorem isSidonExt_iff {a : ℕ → ℕ} {n x : ℕ} :
    IsSidonExt a n x ↔
      (∀ i < n, a i < x) ∧ (0 < x) ∧ ∀ i < n, ∀ j < n, ∀ k < n, a i + a j ≠ a k + x :=
  Iff.rfl

/-- Decidability of one-step Sidon admissibility `Nat.IsSidonExt a n x` via bounded quantifier
decision over `i, j, k < n`. -/
instance IsSidonExt.instDecidable (a : ℕ → ℕ) (n x : ℕ) : Decidable (IsSidonExt a n x) :=
  decidable_of_iff
    ((∀ i < n, a i < x) ∧ (0 < x) ∧ ∀ i < n, ∀ j < n, ∀ k < n, a i + a j ≠ a k + x)
    isSidonExt_iff.symm

section IsSidonExtAPI

variable {a b : ℕ → ℕ} {m n x : ℕ}

/-- Every prefix element `a i` (`i < n`) is strictly smaller than an admissible extension `x`. -/
theorem IsSidonExt.lt (hx : IsSidonExt a n x) {i : ℕ} (hi : i < n) : a i < x :=
  hx.1 i hi

/-- Every admissible extension is strictly positive. -/
theorem IsSidonExt.pos (hx : IsSidonExt a n x) : 0 < x :=
  hx.2.1

/-- An admissible extension `x` avoids all three-term collisions `a i + a j = a k + x`. -/
theorem IsSidonExt.add_ne (hx : IsSidonExt a n x) {i j k : ℕ}
    (hi : i < n) (hj : j < n) (hk : k < n) : a i + a j ≠ a k + x :=
  hx.2.2 i hi j hj k hk

/-- Admissibility is downward monotone in the prefix length. -/
theorem IsSidonExt.mono (hx : IsSidonExt a n x) (hmn : m ≤ n) : IsSidonExt a m x :=
  ⟨fun _ hi ↦ hx.lt (hi.trans_le hmn), hx.pos, fun _ hi _ hj _ hk ↦
    hx.add_ne (hi.trans_le hmn) (hj.trans_le hmn) (hk.trans_le hmn)⟩

/-- At prefix length `0`, admissibility reduces to positivity `0 < x`. -/
theorem isSidonExt_zero_iff : IsSidonExt a 0 x ↔ 0 < x := by
  simp

/-- One-step Sidon admissibility depends only on `a` on `{i | i < n}`. -/
theorem isSidonExt_congr (hab : ∀ i < n, a i = b i) : IsSidonExt a n x ↔ IsSidonExt b n x := by
  simp only [isSidonExt_iff]
  refine and_congr (forall₂_congr fun i hi ↦ by rw [hab i hi])
    (and_congr Iff.rfl (forall₂_congr fun i hi ↦ forall₂_congr fun j hj ↦
      forall₂_congr fun k hk ↦ by rw [hab i hi, hab j hj, hab k hk]))

end IsSidonExtAPI

/-- For every prefix `(a, n)`, there exists an admissible extension `x : ℕ`. -/
theorem exists_isSidonExt (a : ℕ → ℕ) (n : ℕ) : ∃ x, IsSidonExt a n x := by
  let M : ℕ := (Finset.range n).sup a
  refine ⟨1 + 2 * M, fun i hi ↦ ?_, by omega, fun i hi j hj k hk _ ↦ ?_⟩
  · have hle : a i ≤ M := Finset.le_sup (f := a) (Finset.mem_range.mpr hi)
    omega
  · have hi' : a i ≤ M := Finset.le_sup (f := a) (Finset.mem_range.mpr hi)
    have hj' : a j ≤ M := Finset.le_sup (f := a) (Finset.mem_range.mpr hj)
    omega

/-- Non-tautology witness: `0` is never Sidon-admissible. -/
theorem not_isSidonExt_zero (a : ℕ → ℕ) (n : ℕ) : ¬ IsSidonExt a n 0 :=
  fun h ↦ Nat.lt_irrefl 0 h.pos

/-- Non-tautology witness: for every prefix `(a, n)`, some natural number fails `IsSidonExt`. -/
theorem exists_not_isSidonExt (a : ℕ → ℕ) (n : ℕ) : ∃ x, ¬ IsSidonExt a n x :=
  ⟨0, not_isSidonExt_zero a n⟩

/-- Stepwise characterization of positive Sidon sequences: `a` is a positive Sidon sequence if and
only if every term `a n` is Sidon-admissible relative to the preceding prefix
`a 0, ..., a (n - 1)`. -/
theorem isPosSidonSeq_iff_forall_isSidonExt {a : ℕ → ℕ} :
    IsPosSidonSeq a ↔ ∀ n, IsSidonExt a n (a n) := by
  refine ⟨fun ha n ↦ ⟨fun _ hi ↦ ha.strictMono hi, ha.pos n, fun i hi j hj k hk h ↦ ?_⟩,
    fun h ↦ ?_⟩
  · rcases ha.isAddSidon_range ⟨i, rfl⟩ ⟨j, rfl⟩ ⟨k, rfl⟩ ⟨n, rfl⟩ h with
      ⟨_, hjn⟩ | ⟨hin, _⟩
    · exact (ha.strictMono hj).ne hjn
    · exact (ha.strictMono hi).ne hin
  · have hmono : StrictMono a :=
      strictMono_nat_of_lt_succ fun n ↦ (h (n + 1)).lt (Nat.lt_succ_self n)
    refine isPosSidonSeq_iff_ordered_add_eq.mpr ⟨fun n ↦ (h n).pos, hmono, ?_⟩
    intro i j k l hij hkl heq
    rcases lt_trichotomy j l with hjl | rfl | hlj
    · rcases eq_or_lt_of_le hkl with rfl | hkl'
      · have hil : a i < a k := hmono (hij.trans_lt hjl)
        have hjl' : a j < a k := hmono hjl
        omega
      · exact ((h l).add_ne (hij.trans_lt hjl) hjl hkl' heq).elim
    · exact ⟨hmono.injective (Nat.add_right_cancel heq), rfl⟩
    · rcases eq_or_lt_of_le hij with rfl | hij'
      · have hkj : a k < a i := hmono (hkl.trans_lt hlj)
        have hlj' : a l < a i := hmono hlj
        omega
      · exact ((h j).add_ne (hkl.trans_lt hlj) hlj hij' heq.symm).elim

/-- The least natural number extending `a 0, ..., a (n - 1)` in a Sidon-admissible way. -/
def greedySidonNext (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.find (exists_isSidonExt a n)

/-- Definitional equality unfolding `Nat.greedySidonNext`. -/
theorem greedySidonNext_def (a : ℕ → ℕ) (n : ℕ) :
    greedySidonNext a n = Nat.find (exists_isSidonExt a n) :=
  rfl

/-- `Nat.greedySidonNext a n` satisfies `Nat.IsSidonExt a n`. -/
theorem greedySidonNext_spec (a : ℕ → ℕ) (n : ℕ) : IsSidonExt a n (greedySidonNext a n) :=
  Nat.find_spec (exists_isSidonExt a n)

/-- `Nat.greedySidonNext a n` is strictly positive. -/
theorem greedySidonNext_pos (a : ℕ → ℕ) (n : ℕ) : 0 < greedySidonNext a n :=
  (greedySidonNext_spec a n).pos

/-- Every earlier term `a i` (`i < n`) is strictly less than `Nat.greedySidonNext a n`. -/
theorem lt_greedySidonNext (a : ℕ → ℕ) {n i : ℕ} (hi : i < n) : a i < greedySidonNext a n :=
  (greedySidonNext_spec a n).lt hi

/-- Minimality upper bound: any Sidon-admissible `x` satisfies `Nat.greedySidonNext a n ≤ x`. -/
theorem greedySidonNext_le {a : ℕ → ℕ} {n x : ℕ} (hx : IsSidonExt a n x) :
    greedySidonNext a n ≤ x :=
  Nat.find_min' (exists_isSidonExt a n) hx

/-- Every number strictly smaller than `Nat.greedySidonNext a n` fails `Nat.IsSidonExt a n`. -/
theorem lt_greedySidonNext_imp_not_isSidonExt {a : ℕ → ℕ} {n x : ℕ}
    (hx : x < greedySidonNext a n) : ¬ IsSidonExt a n x :=
  Nat.find_min (exists_isSidonExt a n) hx

/-- Uniqueness characterization of `Nat.greedySidonNext`: if `x` is admissible and every `y < x`
fails admissibility, then `Nat.greedySidonNext a n = x`. -/
theorem greedySidonNext_eq_of_isSidonExt_of_min {a : ℕ → ℕ} {n x : ℕ}
    (hx : IsSidonExt a n x) (hmin : ∀ y < x, ¬ IsSidonExt a n y) :
    greedySidonNext a n = x :=
  (Nat.find_eq_iff (exists_isSidonExt a n)).mpr ⟨hx, hmin⟩

/-- At index `0`, the greedy Sidon step always returns `1`. -/
@[simp, grind =]
theorem greedySidonNext_zero (a : ℕ → ℕ) : greedySidonNext a 0 = 1 :=
  greedySidonNext_eq_of_isSidonExt_of_min (isSidonExt_zero_iff.mpr Nat.one_pos)
    fun y hy ↦ by rw [show y = 0 by omega]; exact not_isSidonExt_zero a 0

/-- `Nat.greedySidonNext a n` depends only on `a` on `{i | i < n}`. -/
theorem greedySidonNext_congr {a b : ℕ → ℕ} {n : ℕ} (hab : ∀ i < n, a i = b i) :
    greedySidonNext a n = greedySidonNext b n :=
  le_antisymm
    (greedySidonNext_le ((isSidonExt_congr hab).mpr (greedySidonNext_spec b n)))
    (greedySidonNext_le ((isSidonExt_congr hab).mp (greedySidonNext_spec a n)))

/-! ### General Override Greedy Sidon Sequences -/

/-- General override-aware greedy Sidon sequence: at index `n`, if `override n = some v` and `v`
is Sidon-admissible relative to the prefix `< n`, choose `v`; otherwise choose the greedy minimal
Sidon-admissible value `Nat.greedySidonNext`. This construction is total and unconditionally
produces a positive Sidon sequence for every `override : ℕ → Option ℕ`. -/
def greedySidonSeq (override : ℕ → Option ℕ) (n : ℕ) : ℕ :=
  let prev : ℕ → ℕ := fun i ↦ if _ : i < n then greedySidonSeq override i else 0
  match override n with
  | some v => if IsSidonExt prev n v then v else greedySidonNext prev n
  | none => greedySidonNext prev n

/-- Recursive characterization of `Nat.greedySidonSeq` free of prefix truncation. -/
theorem greedySidonSeq_def (override : ℕ → Option ℕ) (n : ℕ) :
    greedySidonSeq override n =
      match override n with
      | some v =>
          if IsSidonExt (greedySidonSeq override) n v then v
          else greedySidonNext (greedySidonSeq override) n
      | none => greedySidonNext (greedySidonSeq override) n := by
  rw [greedySidonSeq]
  have hprev : ∀ i < n, (if _ : i < n then greedySidonSeq override i else 0) =
      greedySidonSeq override i := fun i hi ↦ dite_eq_left_iff.mpr fun hnot ↦ (hnot hi).elim
  cases override n with
  | none => exact greedySidonNext_congr hprev
  | some v => simp only [isSidonExt_congr hprev, greedySidonNext_congr hprev]

/-- Every term of `Nat.greedySidonSeq override` satisfies one-step Sidon admissibility relative to
all earlier terms, unconditionally for any `override : ℕ → Option ℕ`. -/
theorem greedySidonSeq_spec (override : ℕ → Option ℕ) (n : ℕ) :
    IsSidonExt (greedySidonSeq override) n (greedySidonSeq override n) := by
  conv_rhs => rw [greedySidonSeq_def]
  cases override n with
  | none => exact greedySidonNext_spec _ _
  | some v =>
    dsimp only
    split_ifs with hv
    · exact hv
    · exact greedySidonNext_spec _ _

/-- Every term of `Nat.greedySidonSeq override` is strictly positive. -/
theorem greedySidonSeq_pos (override : ℕ → Option ℕ) (n : ℕ) : 0 < greedySidonSeq override n :=
  (greedySidonSeq_spec override n).pos

/-- Every `Nat.greedySidonSeq override` is strictly increasing. -/
theorem strictMono_greedySidonSeq (override : ℕ → Option ℕ) :
    StrictMono (greedySidonSeq override) :=
  strictMono_nat_of_lt_succ fun n ↦ (greedySidonSeq_spec override (n + 1)).lt (Nat.lt_succ_self n)

/-- Unconditional theorem: for every `override : ℕ → Option ℕ`, `Nat.greedySidonSeq override` is a
positive Sidon sequence. -/
theorem isPosSidonSeq_greedySidonSeq (override : ℕ → Option ℕ) :
    IsPosSidonSeq (greedySidonSeq override) :=
  isPosSidonSeq_iff_forall_isSidonExt.mpr (greedySidonSeq_spec override)

/-- At an index with `override n = none`, `Nat.greedySidonSeq override` takes the greedy next
term. -/
theorem greedySidonSeq_eq_greedySidonNext_of_none {override : ℕ → Option ℕ} {n : ℕ}
    (h : override n = none) :
    greedySidonSeq override n = greedySidonNext (greedySidonSeq override) n := by
  rw [greedySidonSeq_def, h]

/-- At an index with `override n = some v` where `v` is Sidon-admissible, `Nat.greedySidonSeq
override n` equals `v`. -/
theorem greedySidonSeq_eq_of_some {override : ℕ → Option ℕ} {n v : ℕ}
    (h : override n = some v) (hv : IsSidonExt (greedySidonSeq override) n v) :
    greedySidonSeq override n = v := by
  rw [greedySidonSeq_def, h]
  exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hv).elim

/-- At an index with `override n = some v` where `v` fails Sidon admissibility,
`Nat.greedySidonSeq override n` falls back to `Nat.greedySidonNext`. -/
theorem greedySidonSeq_eq_greedySidonNext_of_some_not {override : ℕ → Option ℕ} {n v : ℕ}
    (h : override n = some v) (hv : ¬ IsSidonExt (greedySidonSeq override) n v) :
    greedySidonSeq override n = greedySidonNext (greedySidonSeq override) n := by
  rw [greedySidonSeq_def, h]
  exact ite_eq_right_iff.mpr fun hyes ↦ (hv hyes).elim

/-- If `override 0 = none`, then `Nat.greedySidonSeq override 0 = 1`. -/
theorem greedySidonSeq_zero_of_none {override : ℕ → Option ℕ} (h : override 0 = none) :
    greedySidonSeq override 0 = 1 := by
  rw [greedySidonSeq_eq_greedySidonNext_of_none h, greedySidonNext_zero]

/-- Prefix agreement: if two override functions agree on all indices `< N`, then their greedy
Sidon sequences agree on all indices `< N`. -/
theorem greedySidonSeq_eq_of_override_eq {override₁ override₂ : ℕ → Option ℕ} {N : ℕ}
    (h : ∀ i < N, override₁ i = override₂ i) :
    ∀ i < N, greedySidonSeq override₁ i = greedySidonSeq override₂ i := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hprev : ∀ j < i, greedySidonSeq override₁ j = greedySidonSeq override₂ j :=
      fun j hj ↦ ih j hj (hj.trans hi)
    rw [greedySidonSeq_def, greedySidonSeq_def, h i hi]
    cases override₂ i with
    | none => exact greedySidonNext_congr hprev
    | some v => simp only [isSidonExt_congr hprev, greedySidonNext_congr hprev]

/-- If `f` is positive and strictly increasing on `[0, K)` and its image on `Fin K` is an
additive Sidon set, then `f n` is Sidon-admissible relative to `f 0, ..., f (n - 1)` for every
`n < K`. -/
theorem isSidonExt_of_strictMono_of_isAddSidon {K : ℕ} {f : ℕ → ℕ}
    (hpos : ∀ i < K, 0 < f i) (hmono : ∀ i j, i < j → j < K → f i < f j)
    (hsid : Set.IsAddSidon (Set.range fun i : Fin K ↦ f i)) {n : ℕ} (hn : n < K) :
    IsSidonExt f n (f n) := by
  refine ⟨fun i hi ↦ hmono i n hi hn, hpos n hn, fun i hi j hj k hk heq ↦ ?_⟩
  rcases hsid ⟨⟨i, hi.trans hn⟩, rfl⟩ ⟨⟨j, hj.trans hn⟩, rfl⟩
      ⟨⟨k, hk.trans hn⟩, rfl⟩ ⟨⟨n, hn⟩, rfl⟩ heq with ⟨_, hjn⟩ | ⟨hin, _⟩
  · exact (hmono j n hj hn).ne hjn
  · exact (hmono i n hi hn).ne hin

/-- Finite-prefix certification bridge: if `f : ℕ → ℕ` is positive, strictly increasing, and
Sidon on `[0, K)`, matches every `some v` override on `[0, K)`, starts at `1` when
`override 0 = none`, and every gap candidate `x ∈ (f (n - 1), f n)` at non-overridden positive
indices `n < K` collides with an earlier triple `f i + f j = f k + x`, then
`Nat.greedySidonSeq override n = f n` for all `n < K`. -/
theorem greedySidonSeq_eq_of_prefix_cert {override : ℕ → Option ℕ} {K : ℕ} {f : ℕ → ℕ}
    (hpos : ∀ i < K, 0 < f i) (hmono : ∀ i j, i < j → j < K → f i < f j)
    (hsid : Set.IsAddSidon (Set.range fun i : Fin K ↦ f i))
    (hsome : ∀ n < K, ∀ v, override n = some v → f n = v)
    (hzero : 0 < K → override 0 = none → f 0 = 1)
    (hmin : ∀ n < K, 0 < n → override n = none →
      ∀ x, f (n - 1) < x → x < f n → ∃ i < n, ∃ j < n, ∃ k < n, f i + f j = f k + x) :
    ∀ n < K, greedySidonSeq override n = f n := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hprev : ∀ i < n, greedySidonSeq override i = f i := fun i hi ↦ ih i hi (hi.trans hn)
    have hf_ext : IsSidonExt f n (f n) :=
      isSidonExt_of_strictMono_of_isAddSidon hpos hmono hsid hn
    have ha_ext : IsSidonExt (greedySidonSeq override) n (f n) :=
      (isSidonExt_congr hprev).mpr hf_ext
    cases hov : override n with
    | some v =>
      obtain rfl : f n = v := hsome n hn v hov
      exact greedySidonSeq_eq_of_some hov ha_ext
    | none =>
      rw [greedySidonSeq_eq_greedySidonNext_of_none hov, greedySidonNext_congr hprev]
      refine greedySidonNext_eq_of_isSidonExt_of_min hf_ext fun x hx hx_ext ↦ ?_
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · have hf0 : f 0 = 1 := hzero hn hov
        have hx0 : 0 < x := hx_ext.pos
        omega
      · have hgt : f (n - 1) < x := hx_ext.lt (Nat.sub_lt hn_pos Nat.one_pos)
        obtain ⟨i, hi, j, hj, k, hk, hcol⟩ := hmin n hn hn_pos hov x hgt hx
        exact hx_ext.add_ne hi hj hk hcol

/-! ### Canonical Greedy Sidon Sequences: Mian–Chowla and Zhang -/

/-- The Mian–Chowla greedy Sidon sequence (`1, 2, 4, 8, 13, 21, ...`). -/
def mianChowlaSeq : ℕ → ℕ :=
  greedySidonSeq (fun _ ↦ none)

/-- Definitional equality unfolding `Nat.mianChowlaSeq`. -/
theorem mianChowlaSeq_def : mianChowlaSeq = greedySidonSeq (fun _ ↦ none) :=
  rfl

/-- The Mian–Chowla sequence is a positive Sidon sequence. -/
theorem isPosSidonSeq_mianChowlaSeq : IsPosSidonSeq mianChowlaSeq :=
  isPosSidonSeq_greedySidonSeq _

/-- The initial term `Nat.mianChowlaSeq 0` equals `1`. -/
@[simp, grind =]
theorem mianChowlaSeq_zero : mianChowlaSeq 0 = 1 :=
  greedySidonSeq_zero_of_none rfl

/-- Every term of the Mian–Chowla sequence equals `Nat.greedySidonNext` applied to itself. -/
theorem mianChowlaSeq_eq_greedySidonNext (n : ℕ) :
    mianChowlaSeq n = greedySidonNext mianChowlaSeq n :=
  greedySidonSeq_eq_greedySidonNext_of_none rfl

/-- Override profile for Zhang's sequence: sets index `14` (the $15$th term) to `229` and leaves
all other indices to the greedy algorithm. -/
def zhangOverride (n : ℕ) : Option ℕ :=
  if n = 14 then some 229 else none

/-- Definitional equality unfolding `Nat.zhangOverride`. -/
theorem zhangOverride_def (n : ℕ) :
    zhangOverride n = if n = 14 then some 229 else none :=
  rfl

/-- At index `14`, `Nat.zhangOverride 14 = some 229`. -/
@[simp, grind =]
theorem zhangOverride_fourteen : zhangOverride 14 = some 229 :=
  rfl

/-- At every index `n ≠ 14`, `Nat.zhangOverride n = none`. -/
@[simp]
theorem zhangOverride_of_ne {n : ℕ} (hn : n ≠ 14) : zhangOverride n = none :=
  ite_eq_right_iff.mpr fun heq ↦ (hn heq).elim

/-- Zhang's Sidon sequence (`1, 2, ..., 182, 229, 257, ...`), differing from `Nat.mianChowlaSeq` by
forcing `229` at index `14` ($1$-based position $15$) and continuing greedily thereafter. -/
def zhangSeq : ℕ → ℕ :=
  greedySidonSeq zhangOverride

/-- Definitional equality unfolding `Nat.zhangSeq`. -/
theorem zhangSeq_def : zhangSeq = greedySidonSeq zhangOverride :=
  rfl

/-- Zhang's sequence is a positive Sidon sequence. -/
theorem isPosSidonSeq_zhangSeq : IsPosSidonSeq zhangSeq :=
  isPosSidonSeq_greedySidonSeq _

/-- On the first $14$ terms (`n < 14`), Zhang's sequence agrees with the Mian–Chowla sequence. -/
theorem zhangSeq_eq_mianChowlaSeq_of_lt {n : ℕ} (hn : n < 14) : zhangSeq n = mianChowlaSeq n :=
  greedySidonSeq_eq_of_override_eq (fun _ hi ↦ zhangOverride_of_ne (by omega)) n hn

/-- At every index `n ≠ 14`, Zhang's sequence uses the greedy next-term step. -/
theorem zhangSeq_eq_greedySidonNext_of_ne {n : ℕ} (hn : n ≠ 14) :
    zhangSeq n = greedySidonNext zhangSeq n :=
  greedySidonSeq_eq_greedySidonNext_of_none (zhangOverride_of_ne hn)

/-- The initial term `Nat.zhangSeq 0` equals `1`. -/
@[simp, grind =]
theorem zhangSeq_zero : zhangSeq 0 = 1 := by
  rw [zhangSeq_eq_mianChowlaSeq_of_lt (by decide), mianChowlaSeq_zero]

/-! ### Certified Initial Terms and Separation Witness -/

private def mcPrefix : List ℕ :=
  [1, 2, 4, 8, 13, 21, 31, 45, 66, 81, 97, 123, 148, 182, 204]

private def mcFun (n : ℕ) : ℕ :=
  mcPrefix.getD n 0

private def isPrefixSidonBool (f : ℕ → ℕ) (n : ℕ) : Bool :=
  (List.range n).all fun k ↦
    let fk := f k
    (List.range (k + 1)).all fun i ↦
      let fi := f i
      (List.range (i + 1)).all fun j ↦
        let fij := fi + f j
        (List.range (k + 1)).all fun l ↦
          if fij == f l + fk then (i == l && j == k) || (i == k && j == l)
          else true

private lemma isAddSidon_of_isPrefixSidonBool {f : ℕ → ℕ} {n : ℕ}
    (hc : isPrefixSidonBool f n = true) :
    Set.IsAddSidon (Set.range fun i : Fin n ↦ f i) := by
  simp only [isPrefixSidonBool, List.all_eq_true, List.mem_range] at hc
  have hbound : ∀ k < n, ∀ i ≤ k, ∀ j ≤ i, ∀ l ≤ k,
      f i + f j = f l + f k → (i = l ∧ j = k) ∨ (i = k ∧ j = l) := by
    intro k hk i hi j hj l hl heq
    have h1 := hc k hk i (Nat.lt_succ_of_le hi) j (Nat.lt_succ_of_le hj) l (Nat.lt_succ_of_le hl)
    rw [beq_iff_eq.mpr heq] at h1
    simpa [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] using h1
  have hord : ∀ i < n, ∀ j ≤ i, ∀ k < n, ∀ l ≤ k,
      f i + f j = f k + f l → i = k ∧ j = l := by
    intro i hi j hj k hk l hl heq
    rcases le_total i k with hik | hki
    · rcases hbound k hk i hik j hj l hl (heq.trans (add_comm _ _)) with
        ⟨hil, hjk⟩ | ⟨hik', hjl⟩
      · omega
      · exact ⟨hik', hjl⟩
    · rcases hbound i hi k hki l hl j hj (heq.symm.trans (add_comm _ _)) with
        ⟨hkj, hli⟩ | ⟨hki', hlj⟩
      · omega
      · exact ⟨hki'.symm, hlj.symm⟩
  rintro _ ⟨⟨a, ha⟩, rfl⟩ _ ⟨⟨b, hb⟩, rfl⟩ _ ⟨⟨c, hc'⟩, rfl⟩ _ ⟨⟨d, hd⟩, rfl⟩ heq
  rcases le_total b a with hba | hab <;> rcases le_total d c with hdc | hcd
  · obtain ⟨rfl, rfl⟩ := hord a ha b hba c hc' d hdc heq
    exact Or.inl ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := hord a ha b hba d hd c hcd (heq.trans (add_comm _ _))
    exact Or.inr ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := hord b hb a hab c hc' d hdc ((add_comm _ _).trans heq)
    exact Or.inr ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ :=
      hord b hb a hab d hd c hcd ((add_comm _ _).trans (heq.trans (add_comm _ _)))
    exact Or.inl ⟨rfl, rfl⟩

private def hasTripleCollision (f : ℕ → ℕ) (n x : ℕ) : Bool :=
  (List.range n).any fun k ↦
    let target := f k + x
    (List.range n).any fun i ↦
      let fi := f i
      if target < fi then false
      else (List.range (i + 1)).any fun j ↦ fi + f j == target

private lemma exists_triple_of_hasTripleCollision {f : ℕ → ℕ} {n x : ℕ}
    (hc : hasTripleCollision f n x = true) :
    ∃ i < n, ∃ j < n, ∃ k < n, f i + f j = f k + x := by
  simp only [hasTripleCollision, List.any_eq_true, List.mem_range] at hc
  rcases hc with ⟨k, hk, i, hi, hrest⟩
  by_cases hlt : f k + x < f i
  · simp [hlt] at hrest
  · simp only [hlt, ↓reduceIte, List.any_eq_true, List.mem_range, beq_iff_eq] at hrest
    rcases hrest with ⟨j, hj, heq⟩
    exact ⟨i, hi, j, by omega, k, hk, heq⟩

private def checkPrefixGaps (f : ℕ → ℕ) (K : ℕ) : Bool :=
  (List.range K).all fun n ↦
    if n == 0 then true
    else ((List.range (f n)).filter (f (n - 1) < ·)).all (hasTripleCollision f n)

private lemma gaps_of_checkPrefixGaps {f : ℕ → ℕ} {K : ℕ} (hc : checkPrefixGaps f K = true) :
    ∀ n < K, 0 < n → ∀ x, f (n - 1) < x → x < f n →
      ∃ i < n, ∃ j < n, ∃ k < n, f i + f j = f k + x := by
  intro n hn hn_pos x hgt hlt
  simp only [checkPrefixGaps, List.all_eq_true, List.mem_range] at hc
  have h1 := hc n hn
  have hne : (n == 0) = false := beq_false_of_ne hn_pos.ne'
  simp only [hne, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_filter,
    List.mem_range, decide_eq_true_eq] at h1
  exact exists_triple_of_hasTripleCollision (h1 x ⟨hlt, hgt⟩)

private lemma mcFun_pos : ∀ i < 15, 0 < mcFun i := by
  intro i hi
  have hall : mcPrefix.all (0 < ·) = true := by decide
  have hlen : mcPrefix.length = 15 := rfl
  have hmem : mcFun i ∈ mcPrefix := by
    simp [mcFun, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : i < mcPrefix.length)]
  exact of_decide_eq_true ((List.all_eq_true.mp hall) _ hmem)

private lemma mcFun_strictMono : ∀ i j, i < j → j < 15 → mcFun i < mcFun j := by
  intro i j hij hj
  have hchain : mcPrefix.IsChain (· < ·) := by decide
  have hlen : mcPrefix.length = 15 := rfl
  have hpair : mcPrefix.Pairwise (· < ·) := hchain.pairwise
  have hij' := List.pairwise_iff_getElem.mp hpair i j (by omega) (by omega) hij
  have hi : mcPrefix[i]'(by omega) = mcFun i := by
    simp [mcFun, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : i < mcPrefix.length)]
  have hj' : mcPrefix[j]'(by omega) = mcFun j := by
    simp [mcFun, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : j < mcPrefix.length)]
  rwa [hi, hj'] at hij'

private lemma mianChowlaSeq_lt_fifteen {n : ℕ} (hn : n < 15) :
    mianChowlaSeq n = mcFun n := by
  refine greedySidonSeq_eq_of_prefix_cert (override := fun _ ↦ none) (K := 15) (f := mcFun)
    mcFun_pos mcFun_strictMono ?_ (fun _ _ _ h ↦ by cases h) (fun _ _ ↦ rfl)
    (fun n hn hn_pos _ x hgt hlt ↦ ?_) n hn
  · exact isAddSidon_of_isPrefixSidonBool (by decide)
  · exact gaps_of_checkPrefixGaps (by decide) n hn hn_pos x hgt hlt

/-- The first $15$ terms of the Mian–Chowla sequence `Nat.mianChowlaSeq`. -/
theorem mianChowlaSeq_prefix_eq :
    List.ofFn (fun i : Fin 15 ↦ mianChowlaSeq i) =
      [1, 2, 4, 8, 13, 21, 31, 45, 66, 81, 97, 123, 148, 182, 204] := by
  have h : (List.ofFn fun i : Fin 15 ↦ mianChowlaSeq i) = List.ofFn fun i : Fin 15 ↦ mcFun i :=
    List.ofFn_inj.mpr (funext fun i ↦ mianChowlaSeq_lt_fifteen i.isLt)
  rw [h]
  decide

/-- Indexing formula for `Nat.mianChowlaSeq` on `n < 15`. -/
theorem mianChowlaSeq_eq_getD {n : ℕ} (hn : n < 15) :
    mianChowlaSeq n =
      ([1, 2, 4, 8, 13, 21, 31, 45, 66, 81, 97, 123, 148, 182, 204] : List ℕ).getD n 0 :=
  mianChowlaSeq_lt_fifteen hn

/-- `Nat.mianChowlaSeq 1 = 2`. -/
theorem mianChowlaSeq_one : mianChowlaSeq 1 = 2 := mianChowlaSeq_lt_fifteen (by decide)

/-- `Nat.mianChowlaSeq 2 = 4`. -/
theorem mianChowlaSeq_two : mianChowlaSeq 2 = 4 := mianChowlaSeq_lt_fifteen (by decide)

/-- `Nat.mianChowlaSeq 3 = 8`. -/
theorem mianChowlaSeq_three : mianChowlaSeq 3 = 8 := mianChowlaSeq_lt_fifteen (by decide)

/-- `Nat.mianChowlaSeq 4 = 13`. -/
theorem mianChowlaSeq_four : mianChowlaSeq 4 = 13 := mianChowlaSeq_lt_fifteen (by decide)

/-- `Nat.mianChowlaSeq 5 = 21`. -/
theorem mianChowlaSeq_five : mianChowlaSeq 5 = 21 := mianChowlaSeq_lt_fifteen (by decide)

/-- `Nat.mianChowlaSeq 6 = 31`. -/
theorem mianChowlaSeq_six : mianChowlaSeq 6 = 31 := mianChowlaSeq_lt_fifteen (by decide)

/-- `Nat.mianChowlaSeq 7 = 45`. -/
theorem mianChowlaSeq_seven : mianChowlaSeq 7 = 45 := mianChowlaSeq_lt_fifteen (by decide)

/-- `Nat.mianChowlaSeq 8 = 66`. -/
theorem mianChowlaSeq_eight : mianChowlaSeq 8 = 66 := mianChowlaSeq_lt_fifteen (by decide)

/-- `Nat.mianChowlaSeq 9 = 81`. -/
theorem mianChowlaSeq_nine : mianChowlaSeq 9 = 81 := mianChowlaSeq_lt_fifteen (by decide)

/-- `Nat.mianChowlaSeq 10 = 97`. -/
theorem mianChowlaSeq_ten : mianChowlaSeq 10 = 97 := mianChowlaSeq_lt_fifteen (by decide)

/-- `Nat.mianChowlaSeq 11 = 123`. -/
theorem mianChowlaSeq_eleven : mianChowlaSeq 11 = 123 := mianChowlaSeq_lt_fifteen (by decide)

/-- `Nat.mianChowlaSeq 12 = 148`. -/
theorem mianChowlaSeq_twelve : mianChowlaSeq 12 = 148 := mianChowlaSeq_lt_fifteen (by decide)

/-- `Nat.mianChowlaSeq 13 = 182`. -/
theorem mianChowlaSeq_thirteen : mianChowlaSeq 13 = 182 := mianChowlaSeq_lt_fifteen (by decide)

/-- `Nat.mianChowlaSeq 14 = 204`. -/
theorem mianChowlaSeq_fourteen : mianChowlaSeq 14 = 204 := mianChowlaSeq_lt_fifteen (by decide)

/-- `229` is Sidon-admissible after the first $14$ terms of `Nat.mianChowlaSeq`. -/
theorem isSidonExt_mianChowlaSeq_fourteen_229 : IsSidonExt mianChowlaSeq 14 229 := by
  refine (isSidonExt_congr fun i hi ↦ mianChowlaSeq_lt_fifteen (by omega)).mpr ?_
  decide

/-- `229` is Sidon-admissible after the first $14$ terms of `Nat.zhangSeq`, showing that Zhang's
override at index `14` is active. -/
theorem isSidonExt_zhangSeq_fourteen_229 : IsSidonExt zhangSeq 14 229 :=
  (isSidonExt_congr fun _ hi ↦ zhangSeq_eq_mianChowlaSeq_of_lt hi).mpr
    isSidonExt_mianChowlaSeq_fourteen_229

/-- At index `14`, Zhang's sequence equals `229`. -/
theorem zhangSeq_fourteen : zhangSeq 14 = 229 :=
  greedySidonSeq_eq_of_some zhangOverride_fourteen isSidonExt_zhangSeq_fourteen_229

/-- Non-vacuity witness: the Mian–Chowla sequence and Zhang's sequence are distinct (since
`204 ≠ 229` at index `14`). -/
theorem mianChowlaSeq_ne_zhangSeq : mianChowlaSeq ≠ zhangSeq := by
  intro h
  have h14 := congrFun h 14
  rw [mianChowlaSeq_fourteen, zhangSeq_fourteen] at h14
  omega

end Nat
