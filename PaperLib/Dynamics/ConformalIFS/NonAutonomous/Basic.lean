module

public import PaperLib.Dynamics.ConformalIFS.Basic
public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Analysis.Normed.Module.CoveringNumber
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Non-Autonomous Conformal Iterated Function Systems

Foundational theory of non-autonomous conformal iterated function systems (NCIFSs) on
finite-dimensional real inner product spaces, following Rempe-Gillen and Urbański (2016) under
standard Lean axioms: time-indexed segment words `SegWord`, word maps `segWordMap`, supremum
derivative norms `ncifsDerivSupNorm`, the `IsNonAutonomousCIFS` axioms and convex-seed cone
constructor, regularity and bounded distortion properties, uniform bi-Lipschitz distortion bounds
on compact subsets of `V`, the symbolic coding map and limit set, seed cylinder diameter bounds,
bounded overlap of pairwise prefix-incomparable cutsets, and Cantor / identity non-vacuity
witnesses.

## Main declarations

- `Dynamics.SegWord`, `SegWord.nil`, `SegWord.init`, `SegWord.snoc`, `SegWord.tail`,
  `SegWord.cons`, `segWordAppend`, `segWordSplit`, `segWordAddEquiv`, `segWordSuccEquiv`,
  `segWordZeroEquiv`, `segWordOneEquiv`, `segRestrict`, `segWordMap`, `SegWord.IsPrefix`,
  `SegWord.NotPrefixComparable`.
- `Dynamics.ncifsDerivSupNorm`, `Dynamics.IsNonAutonomousCIFS`, `isNonAutonomousCIFS_iff`,
  `IsNonAutonomousCIFS.cone_pos_of_convex`, `IsNonAutonomousCIFS.of_convex`.
- `IsNonAutonomousCIFS.segWordMap_injOn_V`, `segWordMap_contDiffOn_V`, `segWordMap_conformalAt_V`,
  `segWordMap_isOpen_image_of_subset_V`, `segWordMap_osc_pairwise`,
  `ncifsDerivSupNorm_V_le_mul_X`, `ncifsDerivSupNorm_V_le_pow`, `ncifsDerivSupNorm_bdp_lower`,
  `ncifsDerivSupNorm_append_le`, `le_ncifsDerivSupNorm_append`.
- `IsNonAutonomousCIFS.exists_dist_bounds_on_compact`, `IsNonAutonomousCIFS.exists_dist_bounds`.
- `IsNonAutonomousCIFS.exists_diam_wordMap_le_pow`, `codingMap`, `continuous_codingMap`,
  `limitSet`, `limitSet_eq_iUnion_iInter`.
- `IsNonAutonomousCIFS.exists_diam_image_X_bounds`, `exists_bounded_overlap`.
- `Dynamics.isNonAutonomousCIFS_cantor`, `Dynamics.not_isNonAutonomousCIFS_id`.

## References

* Yuto Nakajima, Hiroki Takahasi, *Hausdorff dimension of sets with restricted, slowly growing
  partial quotients in semi-regular continued fractions*, arXiv:2209.08318 (2022) (source
  licensed under CC0 1.0).
-/

public section

open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

namespace Dynamics

universe u

private lemma cast_congrArg_inj {I : ℕ → Type u} {n₁ n₂ : ℕ} (h : n₁ = n₂)
    {a b : I n₁} (hab : cast (congrArg I h) a = cast (congrArg I h) b) : a = b := by
  subst h; exact hab

private lemma heq_apply_eq {α : Sort*} {β : α → Sort*} {γ : Sort*}
    (g : ∀ a, β a → γ) {a₁ a₂ : α} (ha : a₁ = a₂) {b₁ : β a₁} {b₂ : β a₂}
    (hb : b₁ ≍ b₂) : g a₁ b₁ = g a₂ b₂ := by subst ha; cases hb; rfl

/-! ### Section 1: Segment Words, Concatenation, Restriction, and Word Maps -/

section SegWords

variable {I : ℕ → Type u}

/-- Finite segment word over a time-indexed family of alphabets `I : ℕ → Type u`, starting at
level `m` with length `len`. -/
structure SegWord (I : ℕ → Type u) (m len : ℕ) : Type u where
  /-- Symbol at position `k : Fin len`, lying in alphabet `I (m + k)`. -/
  toFun : (k : Fin len) → I (m + k.val)

namespace SegWord

/-- Dependent function coercion for `SegWord I m len` (inducing `w k`). -/
instance instDFunLike {m len : ℕ} :
    DFunLike (SegWord I m len) (Fin len) (fun k ↦ I (m + k.val)) where
  coe := toFun
  coe_injective | ⟨_⟩, ⟨_⟩, rfl => rfl

@[ext] lemma ext {m len : ℕ} {u v : SegWord I m len} (h : ∀ k : Fin len, u k = v k) : u = v :=
  DFunLike.ext u v h
@[simp, grind =] lemma coe_mk {m len : ℕ} (f : (k : Fin len) → I (m + k.val)) :
    (⇑(mk f) : (k : Fin len) → I (m + k.val)) = f := by rfl
@[simp, grind =] lemma mk_apply {m len : ℕ} (f : (k : Fin len) → I (m + k.val)) (k : Fin len) :
    (mk f) k = f k := by rfl
@[simp, grind =] lemma toFun_eq_coe {m len : ℕ} (w : SegWord I m len) : w.toFun = ⇑w := by rfl

/-- Equivalence between `SegWord I m len` and `(k : Fin len) → I (m + k.1)`. -/
def equivFun (I : ℕ → Type u) (m len : ℕ) :
    SegWord I m len ≃ ((k : Fin len) → I (m + k.val)) where
  toFun w := ⇑w; invFun f := ⟨f⟩; left_inv _ := rfl; right_inv _ := rfl
@[simp, grind =] lemma equivFun_apply (m len : ℕ) (w : SegWord I m len) (k : Fin len) :
    equivFun I m len w k = w k := by rfl
@[simp, grind =] lemma equivFun_symm_apply (m len : ℕ) (f : (k : Fin len) → I (m + k.val)) :
    (equivFun I m len).symm f = ⟨f⟩ := by rfl

/-- Finiteness of `SegWord I m len` when each alphabet `I n` is finite. -/
instance instFinite [∀ n, Finite (I n)] (m len : ℕ) : Finite (SegWord I m len) :=
  Finite.of_equiv _ (equivFun I m len).symm
/-- `Fintype` instance on `SegWord I m len` when each alphabet `I n` is a `Fintype`. -/
instance instFintype [∀ n, Fintype (I n)] (m len : ℕ) : Fintype (SegWord I m len) :=
  Fintype.ofEquiv _ (equivFun I m len).symm
/-- Nonemptiness of `SegWord I m len` when each alphabet `I n` is nonempty. -/
instance instNonempty [∀ n, Nonempty (I n)] (m len : ℕ) : Nonempty (SegWord I m len) :=
  Nonempty.map (equivFun I m len).symm inferInstance
/-- Decidable equality on `SegWord I m len` from levelwise decidable equality. -/
instance instDecidableEq [∀ n, DecidableEq (I n)] (m len : ℕ) :
    DecidableEq (SegWord I m len) := (equivFun I m len).decidableEq

/-- Empty segment word of length `0` starting at level `m`. -/
def nil (m : ℕ) : SegWord I m 0 := ⟨fun k ↦ Fin.elim0 k⟩
lemma nil_def (m : ℕ) : (nil m : SegWord I m 0) = ⟨fun k ↦ Fin.elim0 k⟩ := by rfl
/-- Unique inhabitant instance for length-`0` segment words `SegWord I m 0`. -/
instance instUniqueZero (m : ℕ) : Unique (SegWord I m 0) where
  default := nil m; uniq _ := ext fun k ↦ Fin.elim0 k
lemma eq_nil {m : ℕ} (w : SegWord I m 0) : w = nil m := Subsingleton.elim w (nil m)

/-- Dropping the last letter of a length-`len + 1` segment word at level `m`. -/
def init {m len : ℕ} (w : SegWord I m (len + 1)) : SegWord I m len :=
  ⟨fun k ↦ w (Fin.castSucc k)⟩
lemma init_def {m len : ℕ} (w : SegWord I m (len + 1)) :
    w.init = ⟨fun k ↦ w (Fin.castSucc k)⟩ := by rfl
@[simp, grind =] lemma init_apply {m len : ℕ} (w : SegWord I m (len + 1)) (k : Fin len) :
    w.init k = w (Fin.castSucc k) := by rfl

/-- Appending a single letter `a : I (m + len)` at the right end of `w : SegWord I m len`. -/
def snoc {m len : ℕ} (w : SegWord I m len) (a : I (m + len)) : SegWord I m (len + 1) :=
  ⟨Fin.lastCases (motive := fun k : Fin (len + 1) ↦ I (m + k.val)) a w⟩
lemma snoc_def {m len : ℕ} (w : SegWord I m len) (a : I (m + len)) :
    w.snoc a = ⟨Fin.lastCases (motive := fun k : Fin (len + 1) ↦ I (m + k.val)) a w⟩ := by rfl
@[simp, grind =] lemma snoc_last {m len : ℕ} (w : SegWord I m len) (a : I (m + len)) :
    (w.snoc a) (Fin.last len) = a := by rw [snoc_def, mk_apply, Fin.lastCases_last]
@[simp, grind =] lemma snoc_castSucc {m len : ℕ} (w : SegWord I m len) (a : I (m + len))
    (k : Fin len) : (w.snoc a) (Fin.castSucc k) = w k := by
  rw [snoc_def, mk_apply, Fin.lastCases_castSucc]
@[simp, grind =] lemma init_snoc {m len : ℕ} (w : SegWord I m len) (a : I (m + len)) :
    (w.snoc a).init = w := ext fun k ↦ by simp
@[simp, grind =] lemma snoc_init_last {m len : ℕ} (w : SegWord I m (len + 1)) :
    w.init.snoc (w (Fin.last len)) = w := ext fun k ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) k

/-- Dropping the first letter of `w : SegWord I m (len + 1)`, yielding a word at `m + 1`. -/
def tail {m len : ℕ} (w : SegWord I m (len + 1)) : SegWord I (m + 1) len :=
  ⟨fun k ↦ cast (congrArg I (Nat.add_right_comm m k.val 1)) (w k.succ)⟩
lemma tail_def {m len : ℕ} (w : SegWord I m (len + 1)) :
    w.tail = ⟨fun k ↦ cast (congrArg I (Nat.add_right_comm m k.val 1)) (w k.succ)⟩ := by rfl
@[simp, grind =] lemma tail_apply {m len : ℕ} (w : SegWord I m (len + 1)) (k : Fin len) :
    w.tail k = cast (congrArg I (Nat.add_right_comm m k.val 1)) (w k.succ) := by rfl

/-- Prepending a letter `a : I m` to `w : SegWord I (m + 1) len`. -/
def cons {m len : ℕ} (a : I m) (w : SegWord I (m + 1) len) : SegWord I m (len + 1) :=
  ⟨Fin.cases (motive := fun k : Fin (len + 1) ↦ I (m + k.val))
    (cast (congrArg I (by simp : m = m + (0 : Fin (len + 1)).val)) a)
    (fun k ↦ cast (congrArg I (Nat.add_right_comm m 1 k.val)) (w k))⟩
lemma cons_def {m len : ℕ} (a : I m) (w : SegWord I (m + 1) len) :
    cons a w = ⟨Fin.cases (motive := fun k : Fin (len + 1) ↦ I (m + k.val))
      (cast (congrArg I (by simp : m = m + (0 : Fin (len + 1)).val)) a)
      (fun k ↦ cast (congrArg I (Nat.add_right_comm m 1 k.val)) (w k))⟩ := by rfl
@[simp, grind =] lemma cons_zero {m len : ℕ} (a : I m) (w : SegWord I (m + 1) len) :
    (cons a w) 0 = a := by rw [cons_def, mk_apply, Fin.cases_zero]; rfl
@[simp, grind =] lemma cons_succ {m len : ℕ} (a : I m) (w : SegWord I (m + 1) len)
    (k : Fin len) :
    (cons a w) k.succ = cast (congrArg I (Nat.add_right_comm m 1 k.val)) (w k) := by
  rw [cons_def, mk_apply, Fin.cases_succ]
@[simp, grind =] lemma tail_cons {m len : ℕ} (a : I m) (w : SegWord I (m + 1) len) :
    (cons a w).tail = w := by ext k; simp only [tail_apply, cons_succ]; rw [cast_cast]; rfl
lemma cons_zero_tail {m len : ℕ} (w : SegWord I m (len + 1)) :
    cons (m := m) (w 0) w.tail = w := by
  ext k; refine Fin.cases (cons_zero _ _) (fun j ↦ ?_) k
  exact (cons_succ _ _ j).trans (by rw [tail_apply, cast_cast]; rfl)

/-- Reindexing a `SegWord` along a length equality `len₁ = len₂`. -/
def castLen {m len₁ len₂ : ℕ} (h : len₁ = len₂) (w : SegWord I m len₁) : SegWord I m len₂ :=
  h ▸ w
@[simp] lemma castLen_rfl {m len : ℕ} (w : SegWord I m len) : w.castLen rfl = w := by rfl
@[simp] lemma castLen_apply {m len₁ len₂ : ℕ} (h : len₁ = len₂) (w : SegWord I m len₁)
    (k : Fin len₂) : w.castLen h k = cast (by subst h; rfl) (w (Fin.cast h.symm k)) := by
  subst h; rfl

/-- Reindexing a `SegWord` along a starting-level equality `m₁ = m₂`. -/
def castStart {m₁ m₂ len : ℕ} (hm : m₁ = m₂) (w : SegWord I m₁ len) : SegWord I m₂ len :=
  hm ▸ w
@[simp] lemma castStart_rfl {m len : ℕ} (w : SegWord I m len) : w.castStart rfl = w := by rfl
@[simp] lemma castStart_apply {m₁ m₂ len : ℕ} (hm : m₁ = m₂) (w : SegWord I m₁ len)
    (k : Fin len) : w.castStart hm k = cast (congrArg (fun m ↦ I (m + k.val)) hm) (w k) := by
  subst hm; rfl

end SegWord

private lemma segWord_heq_idx {m len : ℕ} (w : SegWord I m len) {k₁ k₂ : Fin len}
    (hk : k₁.val = k₂.val) : w k₁ ≍ w k₂ := congr_arg_heq w (Fin.ext hk)

/-- Concatenation of contiguous segment words `u : SegWord I m len₁` and
`v : SegWord I (m + len₁) len₂` into `SegWord I m (len₁ + len₂)`. -/
def segWordAppend {m len₁ len₂ : ℕ} (u : SegWord I m len₁)
    (v : SegWord I (m + len₁) len₂) : SegWord I m (len₁ + len₂) :=
  ⟨Fin.addCases (motive := fun k : Fin (len₁ + len₂) ↦ I (m + k.val)) u
    (fun j ↦ cast (congrArg I (Nat.add_assoc m len₁ j.val)) (v j))⟩
lemma segWordAppend_def {m len₁ len₂ : ℕ} (u : SegWord I m len₁)
    (v : SegWord I (m + len₁) len₂) :
    segWordAppend u v =
      ⟨Fin.addCases (motive := fun k : Fin (len₁ + len₂) ↦ I (m + k.val)) u
        (fun j ↦ cast (congrArg I (Nat.add_assoc m len₁ j.val)) (v j))⟩ := by rfl
@[simp, grind =] lemma segWordAppend_castAdd {m len₁ len₂ : ℕ} (u : SegWord I m len₁)
    (v : SegWord I (m + len₁) len₂) (i : Fin len₁) :
    segWordAppend u v (Fin.castAdd len₂ i) = u i := by
  rw [segWordAppend_def, SegWord.mk_apply, Fin.addCases_left]
@[simp, grind =] lemma segWordAppend_natAdd {m len₁ len₂ : ℕ} (u : SegWord I m len₁)
    (v : SegWord I (m + len₁) len₂) (j : Fin len₂) :
    segWordAppend u v (Fin.natAdd len₁ j) =
      cast (congrArg I (Nat.add_assoc m len₁ j.val)) (v j) := by
  rw [segWordAppend_def, SegWord.mk_apply, Fin.addCases_right]
@[simp, grind =] lemma segWordAppend_zero_right {m len₁ : ℕ} (u : SegWord I m len₁)
    (v : SegWord I (m + len₁) 0) : segWordAppend u v = u := by
  ext k; refine Fin.addCases (motive := fun j : Fin (len₁ + 0) ↦ segWordAppend u v j = u j)
    (fun i ↦ segWordAppend_castAdd u v i) (fun j ↦ Fin.elim0 j) k
private lemma segWordAppend_heq_left {m len₁ len₂ : ℕ} (u : SegWord I m len₁)
    (v : SegWord I (m + len₁) len₂) {k : Fin (len₁ + len₂)} (hk : k.val < len₁) :
    segWordAppend u v k ≍ u ⟨k.val, hk⟩ :=
  (segWord_heq_idx _ rfl).trans (heq_of_eq (segWordAppend_castAdd u v ⟨k.val, hk⟩))

private lemma segWordAppend_heq_right {m len₁ len₂ : ℕ} (u : SegWord I m len₁)
    (v : SegWord I (m + len₁) len₂) {k : Fin (len₁ + len₂)} (hk : len₁ ≤ k.val) :
    segWordAppend u v k ≍ v ⟨k.val - len₁, Nat.sub_lt_left_of_lt_add hk k.isLt⟩ :=
  (segWord_heq_idx _ (by simp [Nat.add_sub_cancel' hk])).trans
    ((heq_of_eq (segWordAppend_natAdd u v ⟨k.val - len₁, _⟩)).trans (cast_heq _ _))

@[simp, grind =] lemma init_segWordAppend_succ {m len₁ len₂ : ℕ} (u : SegWord I m len₁)
    (v : SegWord I (m + len₁) (len₂ + 1)) :
    (segWordAppend u v).init = segWordAppend u v.init := by
  ext k; apply eq_of_heq; rw [SegWord.init_apply]
  rcases lt_or_ge k.val len₁ with hk | hk
  · exact (segWordAppend_heq_left u v hk).trans (segWordAppend_heq_left u v.init hk).symm
  · exact (segWordAppend_heq_right u v hk).trans
      ((segWord_heq_idx v rfl).trans (segWordAppend_heq_right u v.init hk).symm)

lemma segWordAppend_assoc {m len₁ len₂ len₃ : ℕ} (u : SegWord I m len₁)
    (v : SegWord I (m + len₁) len₂) (w : SegWord I (m + len₁ + len₂) len₃) :
    (segWordAppend (segWordAppend u v)
        (w.castStart (Nat.add_assoc m len₁ len₂))).castLen (Nat.add_assoc len₁ len₂ len₃) =
      segWordAppend u (segWordAppend v w) := by
  ext k; refine eq_of_heq ((heq_of_eq (SegWord.castLen_apply _ _ k)).trans
    ((cast_heq _ _).trans ?_))
  let k' : Fin (len₁ + len₂ + len₃) := Fin.cast (Nat.add_assoc len₁ len₂ len₃).symm k
  change segWordAppend (segWordAppend u v) (w.castStart _) k' ≍
    segWordAppend u (segWordAppend v w) k
  rcases lt_or_ge k.val len₁ with h1 | h1
  · exact ((segWordAppend_heq_left (segWordAppend u v) _ (Nat.lt_add_right len₂ h1)).trans
      (segWordAppend_heq_left u v h1)).trans (segWordAppend_heq_left u _ h1).symm
  · rcases lt_or_ge k.val (len₁ + len₂) with h2 | h2
    · exact ((segWordAppend_heq_left (segWordAppend u v) _ h2).trans
        (segWordAppend_heq_right u v h1)).trans ((segWordAppend_heq_right u _ h1).trans
          (segWordAppend_heq_left v w (by omega : k.val - len₁ < len₂))).symm
    · refine (segWordAppend_heq_right _ _ h2).trans ((heq_of_eq
        (SegWord.castStart_apply _ _ _)).trans ((cast_heq _ _).trans
        ((segWord_heq_idx w (by simp [k']; omega)).trans ((segWordAppend_heq_right u _ h1).trans
          (segWordAppend_heq_right v w (by omega : len₂ ≤ k.val - len₁))).symm)))

/-- Splitting `w : SegWord I m (len₁ + len₂)` into prefix and suffix segment words. -/
def segWordSplit {m len₁ len₂ : ℕ} (w : SegWord I m (len₁ + len₂)) :
    SegWord I m len₁ × SegWord I (m + len₁) len₂ :=
  (⟨fun i ↦ w (Fin.castAdd len₂ i)⟩,
    ⟨fun j ↦ cast (congrArg I (Nat.add_assoc m len₁ j.val).symm) (w (Fin.natAdd len₁ j))⟩)
lemma segWordSplit_def {m len₁ len₂ : ℕ} (w : SegWord I m (len₁ + len₂)) :
    segWordSplit w = (⟨fun i ↦ w (Fin.castAdd len₂ i)⟩,
      ⟨fun j ↦ cast (congrArg I (Nat.add_assoc m len₁ j.val).symm)
        (w (Fin.natAdd len₁ j))⟩) := by rfl
@[simp, grind =] lemma segWordSplit_fst_apply {m len₁ len₂ : ℕ}
    (w : SegWord I m (len₁ + len₂)) (i : Fin len₁) :
    (segWordSplit w).1 i = w (Fin.castAdd len₂ i) := by rfl
@[simp, grind =] lemma segWordSplit_snd_apply {m len₁ len₂ : ℕ}
    (w : SegWord I m (len₁ + len₂)) (j : Fin len₂) : (segWordSplit w).2 j =
      cast (congrArg I (Nat.add_assoc m len₁ j.val).symm) (w (Fin.natAdd len₁ j)) := by rfl

/-- Canonical equivalence `SegWord I m (len₁ + len₂) ≃ SegWord I m len₁ × SegWord I (m + len₁)
len₂`. -/
def segWordAddEquiv (I : ℕ → Type u) (m len₁ len₂ : ℕ) :
    SegWord I m (len₁ + len₂) ≃ SegWord I m len₁ × SegWord I (m + len₁) len₂ where
  toFun := segWordSplit; invFun p := segWordAppend p.1 p.2
  left_inv w := by
    ext k; apply eq_of_heq; rcases lt_or_ge k.val len₁ with hk | hk
    · exact (segWordAppend_heq_left _ _ hk).trans (segWord_heq_idx w rfl)
    · exact (segWordAppend_heq_right _ _ hk).trans ((heq_of_eq (segWordSplit_snd_apply w _)).trans
        ((cast_heq _ _).trans (segWord_heq_idx w (by simp [Nat.add_sub_cancel' hk]))))
  right_inv p := Prod.ext (SegWord.ext fun i ↦ by simp) (SegWord.ext fun j ↦ eq_of_heq
    ((heq_of_eq (segWordSplit_snd_apply _ j)).trans ((cast_heq _ _).trans
      ((heq_of_eq (segWordAppend_natAdd p.1 p.2 j)).trans (cast_heq _ _)))))
@[simp] lemma segWordAddEquiv_apply (m len₁ len₂ : ℕ) (w : SegWord I m (len₁ + len₂)) :
    segWordAddEquiv I m len₁ len₂ w = segWordSplit w := by rfl
@[simp] lemma segWordAddEquiv_symm_apply (m len₁ len₂ : ℕ)
    (p : SegWord I m len₁ × SegWord I (m + len₁) len₂) :
    (segWordAddEquiv I m len₁ len₂).symm p = segWordAppend p.1 p.2 := by rfl

/-- Canonical equivalence `SegWord I m (len + 1) ≃ SegWord I m len × I (m + len)`. -/
def segWordSuccEquiv (I : ℕ → Type u) (m len : ℕ) :
    SegWord I m (len + 1) ≃ SegWord I m len × I (m + len) where
  toFun w := (w.init, w (Fin.last len)); invFun p := p.1.snoc p.2
  left_inv w := SegWord.snoc_init_last w; right_inv p := by ext <;> simp
@[simp] lemma segWordSuccEquiv_apply (m len : ℕ) (w : SegWord I m (len + 1)) :
    segWordSuccEquiv I m len w = (w.init, w (Fin.last len)) := by rfl
@[simp] lemma segWordSuccEquiv_symm_apply (m len : ℕ) (p : SegWord I m len × I (m + len)) :
    (segWordSuccEquiv I m len).symm p = p.1.snoc p.2 := by rfl

/-- Canonical equivalence `SegWord I m 0 ≃ Unit`. -/
def segWordZeroEquiv (I : ℕ → Type u) (m : ℕ) : SegWord I m 0 ≃ Unit where
  toFun _ := (); invFun _ := SegWord.nil m
  left_inv _ := Subsingleton.elim _ _; right_inv _ := rfl
@[simp] lemma segWordZeroEquiv_apply (m : ℕ) (w : SegWord I m 0) :
    segWordZeroEquiv I m w = () := by rfl
@[simp] lemma segWordZeroEquiv_symm_apply (m : ℕ) (u : Unit) :
    (segWordZeroEquiv I m).symm u = SegWord.nil m := by rfl

/-- Canonical equivalence `SegWord I m 1 ≃ I m`. -/
def segWordOneEquiv (I : ℕ → Type u) (m : ℕ) : SegWord I m 1 ≃ I m where
  toFun w := w 0; invFun a := (SegWord.nil m).snoc a
  left_inv w := SegWord.ext fun k ↦ by rw [Fin.eq_zero k]; exact SegWord.snoc_last _ _
  right_inv a := SegWord.snoc_last (SegWord.nil m) a
@[simp] lemma segWordOneEquiv_apply (m : ℕ) (w : SegWord I m 1) :
    segWordOneEquiv I m w = w 0 := by rfl
@[simp] lemma segWordOneEquiv_symm_apply (m : ℕ) (a : I m) :
    (segWordOneEquiv I m).symm a = (SegWord.nil m).snoc a := by rfl

/-- Finite segment restriction of `ω : ∀ n, I n` from level `m` of length `len`. -/
def segRestrict (ω : ∀ n, I n) (m len : ℕ) : SegWord I m len := ⟨fun k ↦ ω (m + k.val)⟩
lemma segRestrict_def (ω : ∀ n, I n) (m len : ℕ) :
    segRestrict ω m len = ⟨fun k ↦ ω (m + k.val)⟩ := by rfl
@[simp, grind =] lemma segRestrict_apply (ω : ∀ n, I n) (m len : ℕ) (k : Fin len) :
    segRestrict ω m len k = ω (m + k.val) := by rfl
@[simp, grind =] lemma segRestrict_zero (ω : ∀ n, I n) (m : ℕ) :
    segRestrict ω m 0 = SegWord.nil m := SegWord.eq_nil _
@[simp, grind =] lemma init_segRestrict (ω : ∀ n, I n) (m len : ℕ) :
    (segRestrict ω m (len + 1)).init = segRestrict ω m len := by ext k; simp
@[simp, grind =] lemma snoc_segRestrict (ω : ∀ n, I n) (m len : ℕ) :
    (segRestrict ω m len).snoc (ω (m + len)) = segRestrict ω m (len + 1) := by
  ext k; refine Fin.lastCases (by simp) (fun _ ↦ by simp) k
@[simp, grind =] lemma tail_segRestrict (ω : ∀ n, I n) (m len : ℕ) :
    (segRestrict ω m (len + 1)).tail = segRestrict ω (m + 1) len := by
  ext k; rw [SegWord.tail_apply, segRestrict_apply, segRestrict_apply]
  exact eq_of_heq ((cast_heq _ _).trans (congr_arg_heq ω (by simp only [Fin.val_succ]; omega)))
@[simp, grind =] lemma segWordAppend_segRestrict (ω : ∀ n, I n) (m len₁ len₂ : ℕ) :
    segWordAppend (segRestrict ω m len₁) (segRestrict ω (m + len₁) len₂) =
      segRestrict ω m (len₁ + len₂) := by
  ext k; apply eq_of_heq; rcases lt_or_ge k.val len₁ with hk | hk
  · exact (segWordAppend_heq_left _ _ hk).trans (by simp [segRestrict_apply])
  · exact (segWordAppend_heq_right _ _ hk).trans (congr_arg_heq ω (by simp; omega))

/-- Prefix relation between segment words starting at the same level `m`. -/
def SegWord.IsPrefix {m len₁ len₂ : ℕ} (u : SegWord I m len₁) (v : SegWord I m len₂) : Prop :=
  ∃ h : len₁ ≤ len₂, ∀ k : Fin len₁, u k = v (Fin.castLE h k)
lemma SegWord.isPrefix_def {m len₁ len₂ : ℕ} (u : SegWord I m len₁) (v : SegWord I m len₂) :
    u.IsPrefix v = (∃ h : len₁ ≤ len₂, ∀ k : Fin len₁, u k = v (Fin.castLE h k)) := by rfl
@[simp, grind =] lemma SegWord.isPrefix_iff {m len₁ len₂ : ℕ} {u : SegWord I m len₁}
    {v : SegWord I m len₂} :
    u.IsPrefix v ↔ ∃ h : len₁ ≤ len₂, ∀ k : Fin len₁, u k = v (Fin.castLE h k) := by rfl

/-- Prefix-incomparability of two segment words starting at level `m`. -/
def SegWord.NotPrefixComparable {m len₁ len₂ : ℕ} (u : SegWord I m len₁)
    (v : SegWord I m len₂) : Prop := ¬ u.IsPrefix v ∧ ¬ v.IsPrefix u
lemma SegWord.notPrefixComparable_def {m len₁ len₂ : ℕ} (u : SegWord I m len₁)
    (v : SegWord I m len₂) : u.NotPrefixComparable v = (¬ u.IsPrefix v ∧ ¬ v.IsPrefix u) := by rfl
@[simp, grind =] lemma SegWord.notPrefixComparable_iff {m len₁ len₂ : ℕ}
    {u : SegWord I m len₁} {v : SegWord I m len₂} :
    u.NotPrefixComparable v ↔
      (¬ ∃ h : len₁ ≤ len₂, ∀ k : Fin len₁, u k = v (Fin.castLE h k)) ∧
      (¬ ∃ h : len₂ ≤ len₁, ∀ k : Fin len₂, v k = u (Fin.castLE h k)) := by rfl
lemma SegWord.notPrefixComparable_symm {m len₁ len₂ : ℕ} {u : SegWord I m len₁}
    {v : SegWord I m len₂} (h : u.NotPrefixComparable v) : v.NotPrefixComparable u := ⟨h.2, h.1⟩
lemma SegWord.notPrefixComparable_of_ne {m len : ℕ} {u v : SegWord I m len} (huv : u ≠ v) :
    u.NotPrefixComparable v :=
  ⟨fun ⟨_, h⟩ ↦ huv (ext h), fun ⟨_, h⟩ ↦ huv (ext fun k ↦ (h k).symm)⟩
lemma SegWord.notPrefixComparable_tail {m len₁ len₂ : ℕ} {u : SegWord I m (len₁ + 1)}
    {v : SegWord I m (len₂ + 1)} (h0 : u 0 = v 0) (huv : u.NotPrefixComparable v) :
    u.tail.NotPrefixComparable v.tail := by
  have step : ∀ {l₁ l₂ : ℕ} {a : SegWord I m (l₁ + 1)} {b : SegWord I m (l₂ + 1)},
      a 0 = b 0 → ¬ a.IsPrefix b → ¬ a.tail.IsPrefix b.tail := fun ha0 hna ⟨hle, h⟩ ↦ hna
    ⟨Nat.succ_le_succ hle, fun k ↦ Fin.cases ha0 (fun j ↦ by
      have hj := h j; simp only [SegWord.tail_apply] at hj
      exact cast_congrArg_inj (Nat.add_right_comm m j.val 1) hj) k⟩
  exact ⟨step h0 huv.1, step h0.symm huv.2⟩

end SegWords

section SegWordMaps

variable {E : Type*} {I : ℕ → Type u}

/-- Non-autonomous composition map `φ_w = φ m (w 0) ∘ ... ∘ φ (m + len - 1) (w (len - 1))`. -/
def segWordMap (φ : ∀ n, I n → E → E) {m : ℕ} : ∀ {len : ℕ}, SegWord I m len → E → E
  | 0, _ => id
  | len + 1, w => segWordMap φ w.init ∘ φ (m + len) (w (Fin.last len))

@[simp, grind =] lemma segWordMap_zero (φ : ∀ n, I n → E → E) {m : ℕ}
    (w : SegWord I m 0) (x : E) : segWordMap φ w x = x := by
  (conv_lhs => unfold segWordMap); rfl
lemma segWordMap_zero' (φ : ∀ n, I n → E → E) {m : ℕ} (w : SegWord I m 0) :
    segWordMap φ w = id := by conv_lhs => unfold segWordMap
lemma segWordMap_succ (φ : ∀ n, I n → E → E) {m len : ℕ} (w : SegWord I m (len + 1)) (x : E) :
    segWordMap φ w x = segWordMap φ w.init (φ (m + len) (w (Fin.last len)) x) := by
  (conv_lhs => unfold segWordMap); rfl
@[simp, grind =] lemma segWordMap_snoc (φ : ∀ n, I n → E → E) {m len : ℕ}
    (w : SegWord I m len) (a : I (m + len)) (x : E) :
    segWordMap φ (w.snoc a) x = segWordMap φ w (φ (m + len) a x) := by
  rw [segWordMap_succ, SegWord.init_snoc, SegWord.snoc_last]
@[simp, grind =] lemma segWordMap_cons (φ : ∀ n, I n → E → E) {m len : ℕ} (a : I m)
    (w : SegWord I (m + 1) len) (x : E) :
    segWordMap φ (SegWord.cons a w) x = φ m a (segWordMap φ w x) := by
  induction len generalizing x with
  | zero => simp [segWordMap_succ]
  | succ len ih =>
    rw [segWordMap_succ]
    have hinit : (SegWord.cons a w).init = SegWord.cons a w.init := by
      ext k; refine Fin.cases (by simp) (fun _ ↦ by simp) k
    have hlast : (SegWord.cons a w) (Fin.last (len + 1)) =
        cast (congrArg I (Nat.add_right_comm m 1 len)) (w (Fin.last len)) := by
      simpa using SegWord.cons_succ a w (Fin.last len)
    have hval : φ (m + (len + 1)) ((SegWord.cons a w) (Fin.last (len + 1))) x =
        φ (m + 1 + len) (w (Fin.last len)) x :=
      heq_apply_eq (fun n c ↦ φ n c x) (Nat.add_right_comm m 1 len).symm
        ((heq_of_eq hlast).trans (cast_heq _ _))
    rw [hinit, hval, ih, ← segWordMap_succ]
@[simp, grind =] lemma segWordMap_append (φ : ∀ n, I n → E → E) {m len₁ len₂ : ℕ}
    (u : SegWord I m len₁) (v : SegWord I (m + len₁) len₂) (x : E) :
    segWordMap φ (segWordAppend u v) x = segWordMap φ u (segWordMap φ v x) := by
  induction len₂ generalizing x with
  | zero => simp
  | succ len₂ ih =>
    have hval : φ (m + Nat.add len₁ len₂)
        ((segWordAppend u v) (Fin.last (Nat.add len₁ len₂))) x =
        φ (m + len₁ + len₂) (v (Fin.last len₂)) x :=
      heq_apply_eq (fun n c ↦ φ n c x) (Nat.add_assoc m len₁ len₂).symm
        ((segWord_heq_idx _ rfl).trans
          ((heq_of_eq (segWordAppend_natAdd u v (Fin.last len₂))).trans (cast_heq _ _)))
    rw [segWordMap_succ, init_segWordAppend_succ, hval, ih, ← segWordMap_succ]
lemma segWordMap_succ_left (φ : ∀ n, I n → E → E) {m len : ℕ} (w : SegWord I m (len + 1))
    (x : E) : segWordMap φ w x = φ m (w 0) (segWordMap φ w.tail x) := by
  let a : I m := w 0
  exact (congrArg (fun u ↦ segWordMap φ u x) (SegWord.cons_zero_tail w).symm).trans
    (segWordMap_cons φ a w.tail x)
lemma segWordMap_one (φ : ∀ n, I n → E → E) {m : ℕ} (w : SegWord I m 1) (x : E) :
    segWordMap φ w x = φ m (w 0) x := by rw [segWordMap_succ_left, segWordMap_zero]
@[simp, grind =] lemma segWordMap_castLen (φ : ∀ n, I n → E → E) {m len₁ len₂ : ℕ}
    (h : len₁ = len₂) (w : SegWord I m len₁) (x : E) :
    segWordMap φ (w.castLen h) x = segWordMap φ w x := by subst h; rfl
@[simp, grind =] lemma segWordMap_castStart (φ : ∀ n, I n → E → E) {m₁ m₂ len : ℕ}
    (hm : m₁ = m₂) (w : SegWord I m₁ len) (x : E) :
    segWordMap φ (w.castStart hm) x = segWordMap φ w x := by subst hm; rfl

private lemma segWordMap_mapsTo {φ : ∀ n, I n → E → E} {S : Set E}
    (hS : ∀ n (i : I n), MapsTo (φ n i) S S) {m len : ℕ} (w : SegWord I m len) :
    MapsTo (segWordMap φ w) S S := by
  induction len generalizing m with
  | zero => simp [segWordMap_zero', mapsTo_id]
  | succ _ ih => intro x hx; rw [segWordMap_succ_left]; exact hS m (w 0) (ih w.tail hx)

private lemma segWordMap_eq_comp {φ : ∀ n, I n → E → E} {m len : ℕ} (w : SegWord I m (len + 1)) :
    segWordMap φ w = φ m (w 0) ∘ segWordMap φ w.tail := funext fun x ↦ segWordMap_succ_left φ w x

end SegWordMaps

/-! ### Section 2: Derivative Supremum Norm and Non-Autonomous CIFS Definition -/

section NCIFSDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : ℕ → Type u}

/-- The supremum derivative norm `‖Φ_w'‖_S = ⨆ x : S, ‖fderiv ℝ (segWordMap φ w) x‖` over `S`. -/
noncomputable def ncifsDerivSupNorm (φ : ∀ n, I n → E → E) (S : Set E) {m len : ℕ}
    (w : SegWord I m len) : ℝ := ⨆ x : S, ‖fderiv ℝ (segWordMap φ w) x‖
lemma ncifsDerivSupNorm_def (φ : ∀ n, I n → E → E) (S : Set E) {m len : ℕ}
    (w : SegWord I m len) :
    ncifsDerivSupNorm φ S w = ⨆ x : S, ‖fderiv ℝ (segWordMap φ w) x‖ := by rfl
lemma ncifsDerivSupNorm_nonneg (φ : ∀ n, I n → E → E) (S : Set E) {m len : ℕ}
    (w : SegWord I m len) : 0 ≤ ncifsDerivSupNorm φ S w := Real.iSup_nonneg fun _ ↦ norm_nonneg _
@[simp] lemma ncifsDerivSupNorm_zero [Nontrivial E] (φ : ∀ n, I n → E → E) {S : Set E}
    (hS : S.Nonempty) {m : ℕ} (w : SegWord I m 0) : ncifsDerivSupNorm φ S w = 1 := by
  have _ : Nonempty S := hS.to_subtype; simp [ncifsDerivSupNorm, segWordMap_zero']
@[simp] lemma ncifsDerivSupNorm_castLen (φ : ∀ n, I n → E → E) (S : Set E) {m len₁ len₂ : ℕ}
    (h : len₁ = len₂) (w : SegWord I m len₁) :
    ncifsDerivSupNorm φ S (w.castLen h) = ncifsDerivSupNorm φ S w := by subst h; rfl
@[simp] lemma ncifsDerivSupNorm_castStart (φ : ∀ n, I n → E → E) (S : Set E) {m₁ m₂ len : ℕ}
    (hm : m₁ = m₂) (w : SegWord I m₁ len) :
    ncifsDerivSupNorm φ S (w.castStart hm) = ncifsDerivSupNorm φ S w := by subst hm; rfl

end NCIFSDef

section NCIFSClass

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {I : ℕ → Type u}

/-- A non-autonomous conformal iterated function system (NCIFS) `φ : ∀ n, I n → E → E` on a
compact connected seed set `X ⊆ E` with open bounded connected neighborhood `V ⊇ X`, following
Rempe-Gillen and Urbański (2016). -/
class IsNonAutonomousCIFS (φ : ∀ n, I n → E → E) (X V : Set E) : Prop where
  /-- Each level alphabet `I n` is finite. -/
  finite_index : ∀ n : ℕ, Finite (I n)
  /-- Each level alphabet `I n` is nonempty. -/
  nonempty_index : ∀ n : ℕ, Nonempty (I n)
  /-- The seed set `X` is compact. -/
  isCompact_X : IsCompact X
  /-- The seed set `X` is connected. -/
  isConnected_X : IsConnected X
  /-- The interior of `X` is nonempty. -/
  nonempty_interior_X : (interior X).Nonempty
  /-- Every level-`n` map sends `X` into `X`. -/
  mapsTo_X : ∀ n (i : I n), MapsTo (φ n i) X X
  /-- Level-wise Open Set Condition disjointness on `interior X`. -/
  osc_pairwise : ∀ n : ℕ, Pairwise fun i j : I n ↦
    Disjoint (φ n i '' interior X) (φ n j '' interior X)
  /-- Cone condition: uniform positive lower density of `interior X` at points of `X`. -/
  cone_pos : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x ∈ X, ∀ r ∈ Ioo (0 : ℝ) 1,
    c₀ * r ^ (Module.finrank ℝ E) ≤ (volume (ball x r ∩ interior X)).toReal
  /-- The ambient neighborhood `V` is open. -/
  isOpen_V : IsOpen V
  /-- The ambient neighborhood `V` is bounded. -/
  isBounded_V : Bornology.IsBounded V
  /-- The ambient neighborhood `V` is connected. -/
  isConnected_V : IsConnected V
  /-- The seed set `X` is contained in `V`. -/
  X_subset_V : X ⊆ V
  /-- Every level-`n` map sends `V` into `V`. -/
  mapsTo_V : ∀ n (i : I n), MapsTo (φ n i) V V
  /-- Every level-`n` map is injective on `V`. -/
  injOn_V : ∀ n (i : I n), InjOn (φ n i) V
  /-- Every level-`n` map is `C¹` on `V`. -/
  contDiffOn_V : ∀ n (i : I n), ContDiffOn ℝ 1 (φ n i) V
  /-- Every level-`n` map is conformal at every point of `V`. -/
  conformalAt_V : ∀ n (i : I n), ∀ x ∈ V, ConformalAt (φ n i) x
  /-- Bounded Distortion Property (BDP) across all segment words and points `x, y ∈ V`. -/
  bdp : ∃ C : ℝ, 1 ≤ C ∧ ∀ (m len : ℕ) (w : SegWord I m len), ∀ x ∈ V, ∀ y ∈ V,
    ‖fderiv ℝ (segWordMap φ w) y‖ ≤ C * ‖fderiv ℝ (segWordMap φ w) x‖
  /-- Eventual uniform exponential contraction on `X`. -/
  uniform_contraction : ∃ γ ∈ Ioo (0 : ℝ) 1, ∃ L : ℕ, ∀ (m len : ℕ), L ≤ len →
    ∀ (w : SegWord I m len), ncifsDerivSupNorm φ X w ≤ γ ^ len

/-- Logical characterization of `Dynamics.IsNonAutonomousCIFS`. -/
@[grind =] lemma isNonAutonomousCIFS_iff {φ : ∀ n, I n → E → E} {X V : Set E} :
    IsNonAutonomousCIFS φ X V ↔
      (∀ n, Finite (I n)) ∧ (∀ n, Nonempty (I n)) ∧ IsCompact X ∧ IsConnected X ∧
      (interior X).Nonempty ∧ (∀ n (i : I n), MapsTo (φ n i) X X) ∧
      (∀ n : ℕ, Pairwise fun i j : I n ↦ Disjoint (φ n i '' interior X) (φ n j '' interior X)) ∧
      (∃ c₀ > 0, ∀ x ∈ X, ∀ r ∈ Ioo (0 : ℝ) 1,
        c₀ * r ^ (Module.finrank ℝ E) ≤ (volume (ball x r ∩ interior X)).toReal) ∧
      IsOpen V ∧ Bornology.IsBounded V ∧ IsConnected V ∧ X ⊆ V ∧
      (∀ n (i : I n), MapsTo (φ n i) V V) ∧ (∀ n (i : I n), InjOn (φ n i) V) ∧
      (∀ n (i : I n), ContDiffOn ℝ 1 (φ n i) V) ∧
      (∀ n (i : I n), ∀ x ∈ V, ConformalAt (φ n i) x) ∧
      (∃ C : ℝ, 1 ≤ C ∧ ∀ (m len : ℕ) (w : SegWord I m len), ∀ x ∈ V, ∀ y ∈ V,
        ‖fderiv ℝ (segWordMap φ w) y‖ ≤ C * ‖fderiv ℝ (segWordMap φ w) x‖) ∧
      (∃ γ ∈ Ioo (0 : ℝ) 1, ∃ L : ℕ, ∀ (m len : ℕ), L ≤ len →
        ∀ (w : SegWord I m len), ncifsDerivSupNorm φ X w ≤ γ ^ len) := by
  constructor <;>
    rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ <;>
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩

/-- Any compact convex set `X` with nonempty interior satisfies the uniform cone condition. -/
theorem IsNonAutonomousCIFS.cone_pos_of_convex {X : Set E} (hX_comp : IsCompact X)
    (hX_conv : Convex ℝ X) (hX_int : (interior X).Nonempty) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x ∈ X, ∀ r ∈ Ioo (0 : ℝ) 1,
      c₀ * r ^ (Module.finrank ℝ E) ≤ (volume (ball x r ∩ interior X)).toReal := by
  obtain ⟨x₀, hx₀⟩ := hX_int
  obtain ⟨R, hR, hR_ball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  let M : ℝ := max 1 (diam X + R)
  have hM_ge1 : 1 ≤ M := le_max_left _ _; have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge1
  let d : ℕ := Module.finrank ℝ E
  have hvol_pos : 0 < (volume (ball x₀ R)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume x₀ hR).ne' measure_ball_lt_top.ne
  refine ⟨(volume (ball x₀ R)).toReal / M ^ d, div_pos hvol_pos (pow_pos hM_pos d),
    fun x hx r hr ↦ ?_⟩
  let t : ℝ := r / M; have ht_pos : 0 < t := div_pos hr.1 hM_pos
  have ht_lt1 : t < 1 := (div_lt_one hM_pos).mpr (hr.2.trans_le hM_ge1)
  have himg_sub : AffineMap.homothety x t '' ball x₀ R ⊆ ball x r ∩ interior X := by
    rintro _ ⟨y, hy, rfl⟩
    rw [show AffineMap.homothety x t y = x + t • (y - x) by
      rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_comm]]
    refine ⟨?_, hX_conv.add_smul_sub_mem_interior hx (hR_ball hy) ⟨ht_pos, ht_lt1.le⟩⟩
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht_pos, ← dist_eq_norm]
    have hdist_yx : dist y x < M := ((dist_triangle y x₀ x).trans_lt (add_lt_add_of_lt_of_le
      (mem_ball.mp hy) (dist_le_diam_of_mem hX_comp.isBounded (interior_subset hx₀) hx))).trans_le
      (by rw [add_comm]; exact le_max_right _ _)
    calc t * dist y x < t * M := mul_lt_mul_of_pos_left hdist_yx ht_pos
      _ = r := div_mul_cancel₀ r hM_pos.ne'
  have hmeas := measure_mono (μ := volume) himg_sub
  rw [Measure.addHaar_image_homothety (μ := volume) x t (ball x₀ R),
    abs_of_nonneg (pow_nonneg ht_pos.le d)] at hmeas
  have htr := (ENNReal.toReal_le_toReal
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)
    (ne_top_of_le_ne_top measure_ball_lt_top.ne
      (measure_mono (μ := volume) inter_subset_left))).mpr hmeas
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ht_pos.le d)] at htr
  calc ((volume (ball x₀ R)).toReal / M ^ d) * r ^ d
      = t ^ d * (volume (ball x₀ R)).toReal := by dsimp [t]; rw [div_pow]; ring
    _ ≤ (volume (ball x r ∩ interior X)).toReal := htr

/-- Construct an `IsNonAutonomousCIFS` from a compact convex seed set `X` with nonempty interior,
automatically deriving connectedness of `X` and the cone condition. -/
theorem IsNonAutonomousCIFS.of_convex {φ : ∀ n, I n → E → E} {X V : Set E}
    (h_fin : ∀ n : ℕ, Finite (I n)) (h_ne : ∀ n : ℕ, Nonempty (I n))
    (hX_comp : IsCompact X) (hX_conv : Convex ℝ X) (hX_int : (interior X).Nonempty)
    (h_mapsX : ∀ n (i : I n), MapsTo (φ n i) X X)
    (h_osc : ∀ n : ℕ, Pairwise fun i j : I n ↦
      Disjoint (φ n i '' interior X) (φ n j '' interior X))
    (hV_open : IsOpen V) (hV_bdd : Bornology.IsBounded V) (hV_conn : IsConnected V)
    (hXV : X ⊆ V) (h_mapsV : ∀ n (i : I n), MapsTo (φ n i) V V)
    (h_injV : ∀ n (i : I n), InjOn (φ n i) V) (h_cdV : ∀ n (i : I n), ContDiffOn ℝ 1 (φ n i) V)
    (h_confV : ∀ n (i : I n), ∀ x ∈ V, ConformalAt (φ n i) x)
    (h_bdp : ∃ C : ℝ, 1 ≤ C ∧ ∀ (m len : ℕ) (w : SegWord I m len), ∀ x ∈ V, ∀ y ∈ V,
      ‖fderiv ℝ (segWordMap φ w) y‖ ≤ C * ‖fderiv ℝ (segWordMap φ w) x‖)
    (h_contr : ∃ γ ∈ Ioo (0 : ℝ) 1, ∃ L : ℕ, ∀ (m len : ℕ), L ≤ len →
      ∀ (w : SegWord I m len), ncifsDerivSupNorm φ X w ≤ γ ^ len) :
    IsNonAutonomousCIFS φ X V :=
  ⟨h_fin, h_ne, hX_comp, ⟨hX_int.mono interior_subset, hX_conv.isPreconnected⟩, hX_int,
    h_mapsX, h_osc, cone_pos_of_convex hX_comp hX_conv hX_int, hV_open, hV_bdd, hV_conn, hXV,
    h_mapsV, h_injV, h_cdV, h_confV, h_bdp, h_contr⟩

/-! ### Section 3: Word Map Regularity, Chain Rule, and Derivative Norm Bounds -/

variable {φ : ∀ n, I n → E → E} {X V : Set E}

lemma IsNonAutonomousCIFS.nonempty_X (h : IsNonAutonomousCIFS φ X V) : X.Nonempty :=
  h.nonempty_interior_X.mono interior_subset

lemma IsNonAutonomousCIFS.nonempty_V (h : IsNonAutonomousCIFS φ X V) : V.Nonempty :=
  h.nonempty_X.mono h.X_subset_V

/-- Under `[Nontrivial E]`, `0 < Metric.diam X` since `interior X` is nonempty. -/
theorem IsNonAutonomousCIFS.diam_X_pos [Nontrivial E] (h : IsNonAutonomousCIFS φ X V) :
    0 < diam X := by
  obtain ⟨x, hx⟩ := h.nonempty_interior_X
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  obtain ⟨v, hv⟩ := exists_ne (0 : E); have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let y := x + (r / (2 * ‖v‖)) • v
  have hdist : dist y x = r / 2 := by
    rw [dist_eq_norm, show y - x = (r / (2 * ‖v‖)) • v by simp [y], norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)]; field_simp
  exact (half_pos hr).trans_le (hdist ▸ dist_le_diam_of_mem h.isCompact_X.isBounded
    (interior_subset (hball (mem_ball.mpr (hdist ▸ half_lt_self hr)))) (interior_subset hx))

private lemma isOpen_image_of_subset_V_single (h : IsNonAutonomousCIFS φ X V) (n : ℕ) (i : I n)
    {U : Set E} (hU : IsOpen U) (hUV : U ⊆ V) : IsOpen (φ n i '' U) := by
  rw [isOpen_iff_mem_nhds]; rintro _ ⟨z, hz, rfl⟩
  have hzV : z ∈ V := hUV hz
  have hstrict := ((h.contDiffOn_V n i).contDiffAt
    (h.isOpen_V.mem_nhds hzV)).hasStrictFDerivAt_fderiv one_ne_zero
  have hsurj : LinearMap.range (fderiv ℝ (φ n i) z : E →ₗ[ℝ] E) = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp
      (conformalAt_iff_isConformalMap_fderiv.mp (h.conformalAt_V n i z hzV)).injective)
  rw [← hstrict.map_nhds_eq_of_surj hsurj]; exact Filter.image_mem_map (hU.mem_nhds hz)

lemma IsNonAutonomousCIFS.osc_mapsTo (h : IsNonAutonomousCIFS φ X V) (n : ℕ) (i : I n) :
    MapsTo (φ n i) (interior X) (interior X) :=
  mapsTo_iff_image_subset.mpr (interior_maximal
    ((image_mono interior_subset).trans (h.mapsTo_X n i).image_subset)
    (isOpen_image_of_subset_V_single h n i isOpen_interior (interior_subset.trans h.X_subset_V)))

lemma IsNonAutonomousCIFS.segWordMap_mapsTo_X (h : IsNonAutonomousCIFS φ X V) {m len : ℕ}
    (w : SegWord I m len) : MapsTo (segWordMap φ w) X X := segWordMap_mapsTo h.mapsTo_X w

lemma IsNonAutonomousCIFS.segWordMap_osc_mapsTo (h : IsNonAutonomousCIFS φ X V) {m len : ℕ}
    (w : SegWord I m len) : MapsTo (segWordMap φ w) (interior X) (interior X) :=
  segWordMap_mapsTo h.osc_mapsTo w

lemma IsNonAutonomousCIFS.segWordMap_mapsTo_V (h : IsNonAutonomousCIFS φ X V) {m len : ℕ}
    (w : SegWord I m len) : MapsTo (segWordMap φ w) V V := segWordMap_mapsTo h.mapsTo_V w

/-- Every segment word map is injective on `V`. -/
theorem IsNonAutonomousCIFS.segWordMap_injOn_V (h : IsNonAutonomousCIFS φ X V) {m len : ℕ}
    (w : SegWord I m len) : InjOn (segWordMap φ w) V := by
  induction len generalizing m with
  | zero => simp [segWordMap_zero']
  | succ _ ih =>
    rw [segWordMap_eq_comp]; exact (h.injOn_V m (w 0)).comp (ih w.tail) (h.segWordMap_mapsTo_V _)

/-- Every segment word map is `C¹` on `V`. -/
theorem IsNonAutonomousCIFS.segWordMap_contDiffOn_V (h : IsNonAutonomousCIFS φ X V) {m len : ℕ}
    (w : SegWord I m len) : ContDiffOn ℝ 1 (segWordMap φ w) V := by
  induction len generalizing m with
  | zero => simp [segWordMap_zero', contDiffOn_id]
  | succ _ ih =>
    rw [segWordMap_eq_comp]
    exact (h.contDiffOn_V m (w 0)).comp (ih w.tail) (h.segWordMap_mapsTo_V _)

lemma IsNonAutonomousCIFS.segWordMap_continuousOn_X (h : IsNonAutonomousCIFS φ X V) {m len : ℕ}
    (w : SegWord I m len) : ContinuousOn (segWordMap φ w) X :=
  (h.segWordMap_contDiffOn_V w).continuousOn.mono h.X_subset_V

/-- Every segment word map is conformal at every point of `V`. -/
theorem IsNonAutonomousCIFS.segWordMap_conformalAt_V (h : IsNonAutonomousCIFS φ X V) {m len : ℕ}
    (w : SegWord I m len) {x : E} (hx : x ∈ V) : ConformalAt (segWordMap φ w) x := by
  induction len generalizing m with
  | zero => simp [segWordMap_zero', conformalAt_id]
  | succ _ ih =>
    rw [segWordMap_eq_comp]
    exact (h.conformalAt_V m (w 0) _ (h.segWordMap_mapsTo_V w.tail hx)).comp x (ih w.tail)

/-- Every segment word map sends any open subset `U ⊆ V` to an open set. -/
theorem IsNonAutonomousCIFS.segWordMap_isOpen_image_of_subset_V (h : IsNonAutonomousCIFS φ X V)
    {m len : ℕ} (w : SegWord I m len) {U : Set E} (hU : IsOpen U) (hUV : U ⊆ V) :
    IsOpen (segWordMap φ w '' U) := by
  induction len generalizing m with
  | zero => simpa [segWordMap_zero'] using hU
  | succ _ ih =>
    rw [segWordMap_eq_comp, image_comp]
    exact isOpen_image_of_subset_V_single h m (w 0) (ih w.tail)
      ((image_mono hUV).trans (h.segWordMap_mapsTo_V w.tail).image_subset)

theorem IsNonAutonomousCIFS.segWordMap_isOpen_image_V (h : IsNonAutonomousCIFS φ X V) {m len : ℕ}
    (w : SegWord I m len) : IsOpen (segWordMap φ w '' V) :=
  h.segWordMap_isOpen_image_of_subset_V w h.isOpen_V Subset.rfl

/-- Open Set Condition for prefix-incomparable segment words: `segWordMap φ u '' interior X` and
`segWordMap φ v '' interior X` are disjoint. -/
theorem IsNonAutonomousCIFS.segWordMap_osc_pairwise (h : IsNonAutonomousCIFS φ X V)
    {m len₁ len₂ : ℕ} {u : SegWord I m len₁} {v : SegWord I m len₂}
    (huv : u.NotPrefixComparable v) :
    Disjoint (segWordMap φ u '' interior X) (segWordMap φ v '' interior X) := by
  induction len₁ generalizing m len₂ with
  | zero => exact (huv.1 ⟨Nat.zero_le _, fun k ↦ k.elim0⟩).elim
  | succ len₁ ih =>
    cases len₂ with
    | zero => exact (huv.2 ⟨Nat.zero_le _, fun k ↦ k.elim0⟩).elim
    | succ len₂ =>
      rw [segWordMap_eq_comp u, segWordMap_eq_comp v, image_comp, image_comp]
      by_cases h0 : u 0 = v 0
      · have hdisj := ih (SegWord.notPrefixComparable_tail h0 huv)
        have hV : ∀ {l : ℕ} (w : SegWord I (m + 1) l), segWordMap φ w '' interior X ⊆ V :=
          fun w ↦ (image_mono (interior_subset.trans h.X_subset_V)).trans
            (h.segWordMap_mapsTo_V w).image_subset
        rw [← h0]; exact disjoint_left.mpr fun _ ⟨a, ha, ha_eq⟩ ⟨b, hb, hb_eq⟩ ↦
          disjoint_left.mp hdisj ha
            (h.injOn_V m (u 0) (hV v.tail hb) (hV u.tail ha) (hb_eq.trans ha_eq.symm) ▸ hb)
      · exact (h.osc_pairwise m h0).mono
          (image_mono (h.segWordMap_osc_mapsTo u.tail).image_subset)
          (image_mono (h.segWordMap_osc_mapsTo v.tail).image_subset)

lemma IsNonAutonomousCIFS.fderiv_segWordMap_append (h : IsNonAutonomousCIFS φ X V)
    {m len₁ len₂ : ℕ} (u : SegWord I m len₁) (v : SegWord I (m + len₁) len₂) {x : E}
    (hx : x ∈ V) : fderiv ℝ (segWordMap φ (segWordAppend u v)) x =
      (fderiv ℝ (segWordMap φ u) (segWordMap φ v x)).comp (fderiv ℝ (segWordMap φ v) x) := by
  rw [show segWordMap φ (segWordAppend u v) = segWordMap φ u ∘ segWordMap φ v from
    funext fun z ↦ segWordMap_append φ u v z]
  exact fderiv_comp x (h.segWordMap_conformalAt_V u (h.segWordMap_mapsTo_V v hx)).differentiableAt
    (h.segWordMap_conformalAt_V v hx).differentiableAt

lemma IsNonAutonomousCIFS.norm_fderiv_segWordMap_append (h : IsNonAutonomousCIFS φ X V)
    {m len₁ len₂ : ℕ} (u : SegWord I m len₁) (v : SegWord I (m + len₁) len₂) {x : E}
    (hx : x ∈ V) : ‖fderiv ℝ (segWordMap φ (segWordAppend u v)) x‖ =
      ‖fderiv ℝ (segWordMap φ u) (segWordMap φ v x)‖ * ‖fderiv ℝ (segWordMap φ v) x‖ := by
  rw [h.fderiv_segWordMap_append u v hx]
  exact (conformalAt_iff_isConformalMap_fderiv.mp
    (h.segWordMap_conformalAt_V u (h.segWordMap_mapsTo_V v hx))).norm_comp_eq

private lemma bddAbove_norm_fderiv_segWordMap_sub (h : IsNonAutonomousCIFS φ X V) {S : Set E}
    (hSV : S ⊆ V) {m len : ℕ} (w : SegWord I m len) :
    BddAbove (range fun x : S ↦ ‖fderiv ℝ (segWordMap φ w) x‖) := by
  obtain ⟨C, _, hbdp⟩ := h.bdp; obtain ⟨x₀, hx₀⟩ := h.nonempty_V
  refine ⟨C * ‖fderiv ℝ (segWordMap φ w) x₀‖, ?_⟩
  rintro _ ⟨x, rfl⟩; exact hbdp m len w x₀ hx₀ x.val (hSV x.property)

lemma IsNonAutonomousCIFS.bddAbove_norm_fderiv_segWordMap_V (h : IsNonAutonomousCIFS φ X V)
    {m len : ℕ} (w : SegWord I m len) :
    BddAbove (range fun x : V ↦ ‖fderiv ℝ (segWordMap φ w) x‖) :=
  bddAbove_norm_fderiv_segWordMap_sub h Subset.rfl w

lemma IsNonAutonomousCIFS.bddAbove_norm_fderiv_segWordMap_X (h : IsNonAutonomousCIFS φ X V)
    {m len : ℕ} (w : SegWord I m len) :
    BddAbove (range fun x : X ↦ ‖fderiv ℝ (segWordMap φ w) x‖) :=
  bddAbove_norm_fderiv_segWordMap_sub h h.X_subset_V w

theorem IsNonAutonomousCIFS.le_ncifsDerivSupNorm (h : IsNonAutonomousCIFS φ X V) {m len : ℕ}
    (w : SegWord I m len) {x : E} (hx : x ∈ V) :
    ‖fderiv ℝ (segWordMap φ w) x‖ ≤ ncifsDerivSupNorm φ V w :=
  le_ciSup (h.bddAbove_norm_fderiv_segWordMap_V w) ⟨x, hx⟩

lemma IsNonAutonomousCIFS.le_ncifsDerivSupNorm_X (h : IsNonAutonomousCIFS φ X V) {m len : ℕ}
    (w : SegWord I m len) {x : E} (hx : x ∈ X) :
    ‖fderiv ℝ (segWordMap φ w) x‖ ≤ ncifsDerivSupNorm φ X w :=
  le_ciSup (h.bddAbove_norm_fderiv_segWordMap_X w) ⟨x, hx⟩

theorem IsNonAutonomousCIFS.ncifsDerivSupNorm_pos [Nontrivial E] (h : IsNonAutonomousCIFS φ X V)
    {m len : ℕ} (w : SegWord I m len) : 0 < ncifsDerivSupNorm φ V w :=
  let ⟨_, hx⟩ := h.nonempty_V
  (norm_pos_iff.mpr (conformalAt_iff_isConformalMap_fderiv.mp
    (h.segWordMap_conformalAt_V w hx)).ne_zero).trans_le (h.le_ncifsDerivSupNorm w hx)

theorem IsNonAutonomousCIFS.ncifsDerivSupNorm_X_le_V (h : IsNonAutonomousCIFS φ X V) {m len : ℕ}
    (w : SegWord I m len) : ncifsDerivSupNorm φ X w ≤ ncifsDerivSupNorm φ V w :=
  have _ : Nonempty X := h.nonempty_X.to_subtype
  ciSup_le fun x ↦ h.le_ncifsDerivSupNorm w (h.X_subset_V x.property)

theorem IsNonAutonomousCIFS.ncifsDerivSupNorm_V_le_mul_X (h : IsNonAutonomousCIFS φ X V) {C : ℝ}
    (hC : 0 ≤ C) (hbdp : ∀ (m len : ℕ) (w : SegWord I m len), ∀ x ∈ V, ∀ y ∈ V,
      ‖fderiv ℝ (segWordMap φ w) y‖ ≤ C * ‖fderiv ℝ (segWordMap φ w) x‖)
    {m len : ℕ} (w : SegWord I m len) :
    ncifsDerivSupNorm φ V w ≤ C * ncifsDerivSupNorm φ X w := by
  have _ : Nonempty V := h.nonempty_V.to_subtype; obtain ⟨x₀, hx₀⟩ := h.nonempty_X
  exact ciSup_le fun y ↦ (hbdp m len w x₀ (h.X_subset_V hx₀) y.val y.property).trans
    (mul_le_mul_of_nonneg_left (h.le_ncifsDerivSupNorm_X w hx₀) hC)

theorem IsNonAutonomousCIFS.ncifsDerivSupNorm_V_le_pow (h : IsNonAutonomousCIFS φ X V) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ γ ∈ Ioo (0 : ℝ) 1, ∃ L : ℕ, ∀ (m len : ℕ), L ≤ len →
      ∀ (w : SegWord I m len), ncifsDerivSupNorm φ V w ≤ C * γ ^ len := by
  obtain ⟨C, hC, hbdp⟩ := h.bdp; obtain ⟨γ, hγ, L, hcontr⟩ := h.uniform_contraction
  exact ⟨C, hC, γ, hγ, L, fun m len hlen w ↦
    (h.ncifsDerivSupNorm_V_le_mul_X (zero_le_one.trans hC) hbdp w).trans
      (mul_le_mul_of_nonneg_left (hcontr m len hlen w) (zero_le_one.trans hC))⟩

theorem IsNonAutonomousCIFS.ncifsDerivSupNorm_bdp_lower (h : IsNonAutonomousCIFS φ X V) {C : ℝ}
    (hC : 0 < C) (hbdp : ∀ (m len : ℕ) (w : SegWord I m len), ∀ x ∈ V, ∀ y ∈ V,
      ‖fderiv ℝ (segWordMap φ w) y‖ ≤ C * ‖fderiv ℝ (segWordMap φ w) x‖)
    {m len : ℕ} (w : SegWord I m len) {x : E} (hx : x ∈ V) :
    C⁻¹ * ncifsDerivSupNorm φ V w ≤ ‖fderiv ℝ (segWordMap φ w) x‖ := by
  have _ : Nonempty V := h.nonempty_V.to_subtype
  rw [inv_mul_le_iff₀ hC, ncifsDerivSupNorm_def]; exact ciSup_le fun y ↦ hbdp m len w x hx y.val
      y.property

theorem IsNonAutonomousCIFS.ncifsDerivSupNorm_append_le (h : IsNonAutonomousCIFS φ X V)
    {m len₁ len₂ : ℕ} (u : SegWord I m len₁) (v : SegWord I (m + len₁) len₂) :
    ncifsDerivSupNorm φ V (segWordAppend u v) ≤
      ncifsDerivSupNorm φ V u * ncifsDerivSupNorm φ V v := by
  have _ : Nonempty V := h.nonempty_V.to_subtype
  refine ciSup_le fun x ↦ ?_; rw [h.norm_fderiv_segWordMap_append u v x.property]
  exact mul_le_mul (h.le_ncifsDerivSupNorm u (h.segWordMap_mapsTo_V v x.property))
    (h.le_ncifsDerivSupNorm v x.property) (norm_nonneg _) (ncifsDerivSupNorm_nonneg φ V u)

theorem IsNonAutonomousCIFS.le_ncifsDerivSupNorm_append (h : IsNonAutonomousCIFS φ X V) {C : ℝ}
    (hC : 0 < C) (hbdp : ∀ (m len : ℕ) (w : SegWord I m len), ∀ x ∈ V, ∀ y ∈ V,
      ‖fderiv ℝ (segWordMap φ w) y‖ ≤ C * ‖fderiv ℝ (segWordMap φ w) x‖)
    {m len₁ len₂ : ℕ} (u : SegWord I m len₁) (v : SegWord I (m + len₁) len₂) :
    C⁻¹ * ncifsDerivSupNorm φ V u * ncifsDerivSupNorm φ V v ≤
      ncifsDerivSupNorm φ V (segWordAppend u v) := by
  have _ : Nonempty V := h.nonempty_V.to_subtype
  rcases eq_or_lt_of_le (ncifsDerivSupNorm_nonneg φ V u) with hu0 | hu_pos
  · simpa [← hu0] using ncifsDerivSupNorm_nonneg φ V (segWordAppend u v)
  · have hCu : 0 < C⁻¹ * ncifsDerivSupNorm φ V u := mul_pos (inv_pos.mpr hC) hu_pos
    rw [← le_inv_mul_iff₀ hCu, ncifsDerivSupNorm_def]
    refine ciSup_le fun x ↦ (le_inv_mul_iff₀ hCu).mpr ((mul_le_mul_of_nonneg_right
      (h.ncifsDerivSupNorm_bdp_lower hC hbdp u (h.segWordMap_mapsTo_V v x.property))
      (norm_nonneg _)).trans
      ((h.norm_fderiv_segWordMap_append u v x.property).symm ▸
        h.le_ncifsDerivSupNorm (segWordAppend u v) x.property))

/-! ### Section 4: Compact Distortion Bounds -/

private lemma dist_segWordMap_le_on_ball (h : IsNonAutonomousCIFS φ X V) {z : E} {r : ℝ}
    (hball : ball z r ⊆ V) {m len : ℕ} (w : SegWord I m len) {x y : E} (hx : x ∈ ball z r)
    (hy : y ∈ ball z r) :
    dist (segWordMap φ w x) (segWordMap φ w y) ≤ ncifsDerivSupNorm φ V w * dist x y := by
  simpa [dist_eq_norm] using (convex_ball z r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun p hp ↦
      (h.segWordMap_conformalAt_V w (hball hp)).differentiableAt.hasFDerivAt.hasFDerivWithinAt)
    (fun p hp ↦ h.le_ncifsDerivSupNorm w (hball hp)) hy hx

private lemma exists_dist_segWordMap_le_on_V (h : IsNonAutonomousCIFS φ X V) {a b : E}
    (ha : a ∈ V) (hb : b ∈ V) :
    ∃ C_p : ℝ, 0 ≤ C_p ∧ ∀ (m len : ℕ) (w : SegWord I m len),
      dist (segWordMap φ w a) (segWordMap φ w b) ≤ C_p * ncifsDerivSupNorm φ V w := by
  let W : Set E := {y ∈ V | ∃ C_p : ℝ, 0 ≤ C_p ∧ ∀ (m len : ℕ) (w : SegWord I m len),
    dist (segWordMap φ w a) (segWordMap φ w y) ≤ C_p * ncifsDerivSupNorm φ V w}
  have hstep : ∀ {y z : E} {r : ℝ}, 0 < r → ball y r ⊆ V → z ∈ ball y r →
      ∀ (m len : ℕ) (w : SegWord I m len),
        dist (segWordMap φ w y) (segWordMap φ w z) ≤ ncifsDerivSupNorm φ V w * r :=
    fun hr hb_sub hz m len w ↦
      (dist_segWordMap_le_on_ball h hb_sub w (mem_ball_self hr) hz).trans
        (mul_le_mul_of_nonneg_left (by rw [dist_comm]; exact (mem_ball.mp hz).le)
          (ncifsDerivSupNorm_nonneg φ V w))
  have hW_open : IsOpen W := Metric.isOpen_iff.mpr fun y ⟨hyV, Cy, hCy, hbd⟩ ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp h.isOpen_V y hyV
    exact ⟨r, hr, fun z hz ↦ ⟨hball hz, Cy + r, by linarith, fun m len w ↦ by
      linarith [dist_triangle (segWordMap φ w a) (segWordMap φ w y) (segWordMap φ w z),
        hbd m len w, hstep hr hball hz m len w]⟩⟩
  have hWc_open : IsOpen (V \ W) := Metric.isOpen_iff.mpr fun y ⟨hyV, hynot⟩ ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp h.isOpen_V y hyV
    exact ⟨r, hr, fun z hz ↦ ⟨hball hz, fun ⟨_, Cz, hCz, hbd⟩ ↦ hynot ⟨hyV, Cz + r, by linarith,
      fun m len w ↦ by
        have hzy := hstep hr hball hz m len w; rw [dist_comm] at hzy
        linarith [dist_triangle (segWordMap φ w a) (segWordMap φ w z) (segWordMap φ w y),
          hbd m len w]⟩⟩⟩
  by_contra hnot
  obtain ⟨_, -, hpW, hpdiff⟩ := h.isConnected_V.isPreconnected W (V \ W) hW_open hWc_open
    (fun x hx ↦ by by_cases hxW : x ∈ W <;> [exact Or.inl hxW; exact Or.inr ⟨hx, hxW⟩])
    ⟨a, ha, ha, 0, le_rfl, fun _ _ _ ↦ by simp⟩ ⟨b, hb, hb, fun ⟨_, hC⟩ ↦ hnot hC⟩
  exact hpdiff.2 hpW

private lemma exists_upper_dist_bound_on_compact (h : IsNonAutonomousCIFS φ X V) {K₀ : Set E}
    (hK₀_comp : IsCompact K₀) (hK₀_sub : K₀ ⊆ V) :
    ∃ D₁ : ℝ, 1 ≤ D₁ ∧ ∀ (m len : ℕ) (w : SegWord I m len), ∀ x ∈ K₀, ∀ y ∈ K₀,
      dist (segWordMap φ w x) (segWordMap φ w y) ≤ D₁ * ncifsDerivSupNorm φ V w * dist x y := by
  classical
  rcases K₀.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨1, le_rfl, fun _ _ _ _ hx ↦ hx.elim⟩
  obtain ⟨δ_K, hδ_pos, hδ_sub⟩ := hK₀_comp.exists_cthickening_subset_open h.isOpen_V hK₀_sub
  let r₁ : ℝ := δ_K / 2; have hr₁ : 0 < r₁ := half_pos hδ_pos
  have hr₁_ball : ∀ z ∈ K₀, ball z r₁ ⊆ V := fun z hz y hy ↦ hδ_sub (mem_cthickening_of_dist_le
    y z δ_K K₀ hz ((mem_ball.mp hy).le.trans (by dsimp [r₁]; linarith)))
  obtain ⟨cs, hcs_sub, hcs_fin, hcs_cov⟩ :=
    exists_finite_isCover_of_isCompact (ne_of_gt (Real.toNNReal_pos.mpr (half_pos hr₁))) hK₀_comp
  let Cfin : Finset E := hcs_fin.toFinset
  have hCf_sub : (Cfin : Set E) ⊆ K₀ := fun c hc ↦ hcs_sub (hcs_fin.mem_toFinset.mp hc)
  have hCf_cov : ∀ x ∈ K₀, ∃ c ∈ Cfin, dist x c < r₁ := fun x hx ↦ by
    obtain ⟨c, hc, hd⟩ := hcs_cov hx; refine ⟨c, hcs_fin.mem_toFinset.mpr hc, ?_⟩
    have htr := (ENNReal.toReal_le_toReal (edist_ne_top x c) ENNReal.coe_ne_top).mpr hd
    simp only [edist_dist, ENNReal.toReal_ofReal dist_nonneg, ENNReal.coe_toReal,
      Real.coe_toNNReal _ (half_pos hr₁).le] at htr; linarith
  choose C_p _ hC_le using fun p : Cfin × Cfin ↦ exists_dist_segWordMap_le_on_V h
    (hK₀_sub (hCf_sub p.1.property)) (hK₀_sub (hCf_sub p.2.property))
  obtain ⟨c₀, hc₀, _⟩ := hCf_cov x₀ hx₀
  let C_max : ℝ := Finset.univ.sup' ⟨(⟨c₀, hc₀⟩, ⟨c₀, hc₀⟩), Finset.mem_univ _⟩ C_p
  let D₁ : ℝ := max 1 ((2 * r₁ + C_max) / r₁)
  refine ⟨D₁, le_max_left _ _, fun m len w x hx y hy ↦ ?_⟩
  by_cases hxy : dist x y < r₁
  · exact (dist_segWordMap_le_on_ball h (hr₁_ball x hx) w (mem_ball_self hr₁)
      (by rwa [mem_ball, dist_comm])).trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (ncifsDerivSupNorm_nonneg φ V w) (le_max_left _ _)) dist_nonneg)
  · push Not at hxy
    obtain ⟨c₁, hc₁, hxc₁⟩ := hCf_cov x hx; obtain ⟨c₂, hc₂, hyc₂⟩ := hCf_cov y hy
    have hb : ∀ z ∈ K₀, ∀ c ∈ Cfin, dist z c < r₁ →
        dist (segWordMap φ w z) (segWordMap φ w c) ≤ ncifsDerivSupNorm φ V w * r₁ :=
      fun z hz c hc hzc ↦ (dist_segWordMap_le_on_ball h (hr₁_ball c (hCf_sub hc)) w
        (mem_ball.mpr hzc) (mem_ball_self hr₁)).trans
        (mul_le_mul_of_nonneg_left hzc.le (ncifsDerivSupNorm_nonneg φ V w))
    have h1 := hb x hx c₁ hc₁ hxc₁
    have h2 := (hC_le (⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩) m len w).trans (mul_le_mul_of_nonneg_right
      (Finset.le_sup' C_p (Finset.mem_univ _)) (ncifsDerivSupNorm_nonneg φ V w))
    have h3 : dist (segWordMap φ w c₂) (segWordMap φ w y) ≤ ncifsDerivSupNorm φ V w * r₁ := by
      rw [dist_comm]; exact hb y hy c₂ hc₂ hyc₂
    calc dist (segWordMap φ w x) (segWordMap φ w y)
        ≤ ((2 * r₁ + C_max) / r₁) * ncifsDerivSupNorm φ V w * r₁ := by
          have := (dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add h1 h2) h3)
          convert this using 1; field_simp [hr₁.ne']; ring
      _ ≤ D₁ * ncifsDerivSupNorm φ V w * dist x y := mul_le_mul
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (ncifsDerivSupNorm_nonneg φ V w)) hxy
          hr₁.le (mul_nonneg (zero_le_one.trans (le_max_left _ _))
            (ncifsDerivSupNorm_nonneg φ V w))

private lemma hasFDerivAt_invFunOn_segWordMap [Nontrivial E] (h : IsNonAutonomousCIFS φ X V)
    {m len : ℕ} (w : SegWord I m len) {z : E} (hz : z ∈ V) :
    ∃ L : E →L[ℝ] E,
      HasFDerivAt (Function.invFunOn (segWordMap φ w) V) L (segWordMap φ w z) ∧
      ‖L‖ ≤ ‖fderiv ℝ (segWordMap φ w) z‖⁻¹ := by
  have hstrict := ((h.segWordMap_contDiffOn_V w).contDiffAt
    (h.isOpen_V.mem_nhds hz)).hasStrictFDerivAt_fderiv one_ne_zero
  rcases conformalAt_iff_isConformalMap_fderiv.mp (h.segWordMap_conformalAt_V w hz) with
    ⟨c, hc, li, hli_eq⟩
  let lie := LinearIsometryEquiv.ofSurjective li
    (LinearMap.injective_iff_surjective.mp li.injective)
  let e : E ≃L[ℝ] E := ContinuousLinearEquiv.ofContinuousLinearMap (c • lie.toContinuousLinearMap)
    (c⁻¹ • lie.symm.toContinuousLinearMap)
    (by ext v; simp [smul_smul, inv_mul_cancel₀ hc])
    (by ext v; simp [smul_smul, mul_inv_cancel₀ hc])
  refine ⟨(e.symm : E →L[ℝ] E),
    (((show (e : E →L[ℝ] E) = fderiv ℝ (segWordMap φ w) z by
      ext v; simp [hli_eq, e, lie]).symm ▸ hstrict).to_local_left_inverse
      (eventually_of_mem (h.isOpen_V.mem_nhds hz) fun z' hz' ↦
        (h.segWordMap_injOn_V w).leftInvOn_invFunOn hz')).hasFDerivAt, ?_⟩
  rw [show ‖fderiv ℝ (segWordMap φ w) z‖ = |c| by
    rw [hli_eq, norm_smul, li.norm_toContinuousLinearMap, mul_one, Real.norm_eq_abs]]
  exact (e.symm : E →L[ℝ] E).opNorm_le_bound (inv_nonneg.mpr (abs_nonneg c)) fun v ↦ by
    change ‖c⁻¹ • lie.symm v‖ ≤ |c|⁻¹ * ‖v‖
    rw [norm_smul, lie.symm.norm_map, Real.norm_eq_abs, abs_inv]

private lemma ball_subset_image_segWordMap_ball (h : IsNonAutonomousCIFS φ X V) {K_bdp : ℝ}
    (hK_pos : 0 < K_bdp)
    (hbdp : ∀ (m len : ℕ) (w : SegWord I m len), ∀ x ∈ V, ∀ y ∈ V,
      ‖fderiv ℝ (segWordMap φ w) y‖ ≤ K_bdp * ‖fderiv ℝ (segWordMap φ w) x‖)
    {x : E} {r : ℝ} (hr : 0 < r) (hcball : closedBall x r ⊆ V) {m len : ℕ}
    (w : SegWord I m len) :
    ball (segWordMap φ w x) (K_bdp⁻¹ * ncifsDerivSupNorm φ V w * r) ⊆
      segWordMap φ w '' ball x r := by
  rcases subsingleton_or_nontrivial E with _ | _
  · exact fun _ _ ↦ ⟨x, mem_ball_self hr, Subsingleton.elim _ _⟩
  let CB := closedBall x r; let U := segWordMap φ w '' ball x r
  have hU_open : IsOpen U := h.segWordMap_isOpen_image_of_subset_V w isOpen_ball
    (ball_subset_closedBall.trans hcball)
  have hcl_sub : closure U ⊆ segWordMap φ w '' CB :=
    IsClosed.closure_subset_iff ((isCompact_closedBall x r).image_of_continuousOn
      ((h.segWordMap_contDiffOn_V w).continuousOn.mono hcball)).isClosed |>.mpr
      (image_mono ball_subset_closedBall)
  by_contra hnot; obtain ⟨z, hz_ball, hz_not⟩ := not_subset.mp hnot
  let Bz := ball (segWordMap φ w x) (K_bdp⁻¹ * ncifsDerivSupNorm φ V w * r)
  have hpos_c : 0 < K_bdp⁻¹ * ncifsDerivSupNorm φ V w :=
    mul_pos (inv_pos.mpr hK_pos) (h.ncifsDerivSupNorm_pos w)
  have hwx_U : segWordMap φ w x ∈ U := ⟨x, mem_ball_self hr, rfl⟩
  have hfr_ne : (Bz ∩ (closure U \ U)).Nonempty := by
    by_contra hfr_emp
    obtain ⟨_, _, hpU, hpnot⟩ := (convex_ball (segWordMap φ w x) _).isPreconnected U (closure U)ᶜ
      hU_open isClosed_closure.isOpen_compl
      (fun p hp ↦ (em (p ∈ U)).imp_right fun hpU hc ↦ hfr_emp ⟨p, hp, hc, hpU⟩)
      ⟨segWordMap φ w x, mem_ball_self (mul_pos hpos_c hr), hwx_U⟩
      ⟨z, hz_ball, fun hzcl ↦ hfr_emp ⟨z, hz_ball, hzcl, hz_not⟩⟩
    exact hpnot (subset_closure hpU)
  obtain ⟨_, hq_Bz, hq_cl, hq_notU⟩ := hfr_ne; obtain ⟨y, _, rfl⟩ := hcl_sub hq_cl
  let seg : ℝ → E := AffineMap.lineMap (segWordMap φ w x) (segWordMap φ w y)
  obtain ⟨t₁, ⟨ht₁_Icc, hseg_t₁_notU⟩, ht₁_min⟩ :=
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).inter_right
      (hU_open.isClosed_compl.preimage AffineMap.lineMap_continuous)).exists_isLeast
      ⟨1, right_mem_Icc.mpr zero_le_one, by simpa [seg] using hq_notU⟩
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_Icc.1 fun h0 ↦
    hseg_t₁_notU (by rw [← h0]; simpa [seg] using hwx_U)
  have hseg_U : ∀ s ∈ Ico (0 : ℝ) t₁, seg s ∈ U := fun s hs ↦ by
    by_contra hsnot; exact hs.2.not_ge (ht₁_min ⟨⟨hs.1, hs.2.le.trans ht₁_Icc.2⟩, hsnot⟩)
  obtain ⟨y₁, hy₁_CB, hy₁_eq⟩ := hcl_sub (closure_mono (s := seg '' Ico 0 t₁)
    (fun _ ⟨s, hs, hs_eq⟩ ↦ hs_eq ▸ hseg_U s hs)
    (image_closure_subset_closure_image (f := seg) AffineMap.lineMap_continuous
      (mem_image_of_mem seg
        (by rw [closure_Ico ht₁_pos.ne]; exact right_mem_Icc.mpr ht₁_pos.le))))
  have hy₁_sphere : dist y₁ x = r := le_antisymm (mem_closedBall.mp hy₁_CB)
    (not_lt.mp (mem_ball.not.mp fun hy₁B ↦
      hseg_t₁_notU (show seg t₁ ∈ U by rw [← hy₁_eq]; exact ⟨y₁, hy₁B, rfl⟩)))
  have hseg_CB : ∀ s ∈ Icc (0 : ℝ) t₁, seg s ∈ segWordMap φ w '' CB := fun s hs ↦
    (eq_or_lt_of_le hs.2).elim (fun h_eq ↦ h_eq ▸ ⟨y₁, hy₁_CB, hy₁_eq⟩)
      fun hlt ↦ image_mono ball_subset_closedBall (hseg_U s ⟨hs.1, hlt⟩)
  let g : E → E := Function.invFunOn (segWordMap φ w) V
  let M_lip : ℝ :=
    (K_bdp⁻¹ * ncifsDerivSupNorm φ V w)⁻¹ * dist (segWordMap φ w y) (segWordMap φ w x)
  choose d hd hd_norm using fun s : Icc (0 : ℝ) t₁ ↦ show ∃ d : E,
      HasDerivAt (g ∘ seg) d s.val ∧ ‖d‖ ≤ M_lip from by
    obtain ⟨z', hz'_CB, hz'_eq⟩ := hseg_CB s.val s.property
    obtain ⟨L, hL, hL_norm⟩ := hasFDerivAt_invFunOn_segWordMap h w (hcball hz'_CB)
    refine ⟨L (segWordMap φ w y - segWordMap φ w x), ?_, (L.le_opNorm _).trans (by
      rw [← dist_eq_norm]; exact mul_le_mul_of_nonneg_right (hL_norm.trans
        (inv_anti₀ hpos_c (h.ncifsDerivSupNorm_bdp_lower hK_pos hbdp w (hcball hz'_CB))))
        dist_nonneg)⟩
    convert ((hz'_eq ▸ hL).comp s.val AffineMap.hasDerivAt_lineMap.hasFDerivAt).hasDerivAt using 1
    simp
  have hsub_le := norm_image_sub_le_of_norm_deriv_le_segment' (f := g ∘ seg)
    (f' := fun s ↦ if hs : s ∈ Icc (0 : ℝ) t₁ then d ⟨s, hs⟩ else 0)
    (fun s hs ↦ by rw [dite_eq_left hs]; exact (hd ⟨s, hs⟩).hasDerivWithinAt)
    (fun s hs ↦ by rw [dite_eq_left ⟨hs.1, hs.2.le⟩]; exact hd_norm ⟨s, ⟨hs.1, hs.2.le⟩⟩)
    t₁ (right_mem_Icc.mpr ht₁_pos.le)
  rw [(show (g ∘ seg) 0 = x by
        simpa [seg, g] using
          (h.segWordMap_injOn_V w).leftInvOn_invFunOn (hcball (mem_closedBall_self hr.le))),
      (show (g ∘ seg) t₁ = y₁ by
        simp only [Function.comp_apply, g]
        rw [← hy₁_eq, (h.segWordMap_injOn_V w).leftInvOn_invFunOn (hcball hy₁_CB)]),
      ← dist_eq_norm, hy₁_sphere, sub_zero] at hsub_le
  linarith [(inv_mul_lt_iff₀ hpos_c).mpr (mem_ball.mp hq_Bz),
    mul_le_mul_of_nonneg_left ht₁_Icc.2 (show 0 ≤ M_lip by positivity)]

private lemma exists_lower_dist_bound_on_compact (h : IsNonAutonomousCIFS φ X V) {K₀ : Set E}
    (hK₀_comp : IsCompact K₀) (hK₀_sub : K₀ ⊆ V) :
    ∃ D₂ : ℝ, 1 ≤ D₂ ∧ ∀ (m len : ℕ) (w : SegWord I m len), ∀ x ∈ K₀, ∀ y ∈ K₀,
      D₂⁻¹ * ncifsDerivSupNorm φ V w * dist x y ≤ dist (segWordMap φ w x) (segWordMap φ w y) := by
  rcases K₀.eq_empty_or_nonempty with rfl | _; · exact ⟨1, le_rfl, fun _ _ _ _ hx ↦ hx.elim⟩
  obtain ⟨K_bdp, hK_ge1, hbdp⟩ := h.bdp; have hK_pos : 0 < K_bdp := zero_lt_one.trans_le hK_ge1
  obtain ⟨δ_K, hδ_pos, hδ_sub⟩ := hK₀_comp.exists_cthickening_subset_open h.isOpen_V hK₀_sub
  let r₀ : ℝ := δ_K / 2; have hr₀ : 0 < r₀ := half_pos hδ_pos
  have hr₀_cball : ∀ x ∈ K₀, closedBall x r₀ ⊆ V := fun x hx y hy ↦ hδ_sub
    (mem_cthickening_of_dist_le y x δ_K K₀ hx
      ((mem_closedBall.mp hy).trans (by dsimp [r₀]; linarith)))
  let M_K : ℝ := max r₀ (diam K₀); have hM_pos : 0 < M_K := hr₀.trans_le (le_max_left _ _)
  let D₂ : ℝ := max 1 (K_bdp * (M_K / r₀))
  refine ⟨D₂, le_max_left _ _, fun m len w x hx y hy ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hne; · simp
  let r : ℝ := min r₀ (dist x y); have hr : 0 < r := lt_min hr₀ (dist_pos.mpr hne)
  have hcball : closedBall x r ⊆ V :=
    (closedBall_subset_closedBall (min_le_left _ _)).trans (hr₀_cball x hx)
  have hlow_r :
      K_bdp⁻¹ * ncifsDerivSupNorm φ V w * r ≤ dist (segWordMap φ w x) (segWordMap φ w y) := by
    rw [dist_comm]; refine not_lt.mp (mem_ball.not.mp fun hmem ↦ ?_)
    obtain ⟨z, hz, hzy⟩ := ball_subset_image_segWordMap_ball h hK_pos hbdp hr hcball w hmem
    exact (by rw [mem_ball, dist_comm]; exact not_lt.mpr (min_le_right _ _) : y ∉ ball x r)
      (h.segWordMap_injOn_V w (ball_subset_closedBall.trans hcball hz) (hK₀_sub hy) hzy ▸ hz)
  have hr_ge : (M_K / r₀)⁻¹ * dist x y ≤ r := by
    dsimp [r]; rw [inv_div]; rcases le_total (dist x y) r₀ with hle | hge
    · rw [min_eq_right hle]
      exact mul_le_of_le_one_left dist_nonneg (div_le_one_of_le₀ (le_max_left _ _) hM_pos.le)
    · rw [min_eq_left hge, div_mul_eq_mul_div, div_le_iff₀ hM_pos]
      exact mul_le_mul_of_nonneg_left
        ((dist_le_diam_of_mem hK₀_comp.isBounded hx hy).trans (le_max_right r₀ _)) hr₀.le
  have hD₂_inv : D₂⁻¹ * dist x y ≤ K_bdp⁻¹ * r := (mul_le_mul_of_nonneg_right
    (inv_anti₀ (mul_pos hK_pos (div_pos hM_pos hr₀)) (le_max_right _ _)) dist_nonneg).trans
    (by rw [mul_inv, mul_assoc]; exact mul_le_mul_of_nonneg_left hr_ge (inv_nonneg.mpr hK_pos.le))
  linarith [mul_le_mul_of_nonneg_left hD₂_inv (ncifsDerivSupNorm_nonneg φ V w)]

/-- **Uniform Compact Distortion Bounds**: for any compact `K₀ ⊆ V`, there exists `D ≥ 1` such
that every `segWordMap φ w` is bi-Lipschitz on `K₀` with factors `D⁻¹ * ncifsDerivSupNorm φ V w`
and `D * ncifsDerivSupNorm φ V w`. -/
theorem IsNonAutonomousCIFS.exists_dist_bounds_on_compact (h : IsNonAutonomousCIFS φ X V)
    {K₀ : Set E} (hK₀_comp : IsCompact K₀) (hK₀_sub : K₀ ⊆ V) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (m len : ℕ) (w : SegWord I m len), ∀ x ∈ K₀, ∀ y ∈ K₀,
      D⁻¹ * ncifsDerivSupNorm φ V w * dist x y ≤ dist (segWordMap φ w x) (segWordMap φ w y) ∧
        dist (segWordMap φ w x) (segWordMap φ w y) ≤ D * ncifsDerivSupNorm φ V w * dist x y := by
  obtain ⟨D₁, hD₁, hup⟩ := exists_upper_dist_bound_on_compact h hK₀_comp hK₀_sub
  obtain ⟨D₂, hD₂, hlow⟩ := exists_lower_dist_bound_on_compact h hK₀_comp hK₀_sub
  exact ⟨max D₁ D₂, hD₁.trans (le_max_left _ _), fun m len w x hx y hy ↦
    ⟨(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (inv_anti₀ (zero_lt_one.trans_le hD₂) (le_max_right _ _))
      (ncifsDerivSupNorm_nonneg φ V w)) dist_nonneg).trans (hlow m len w x hx y hy),
    (hup m len w x hx y hy).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (ncifsDerivSupNorm_nonneg φ V w)) dist_nonneg)⟩⟩

/-- **Uniform Seed Distortion Bounds**: uniform bi-Lipschitz bounds on `X`. -/
theorem IsNonAutonomousCIFS.exists_dist_bounds (h : IsNonAutonomousCIFS φ X V) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (m len : ℕ) (w : SegWord I m len), ∀ x ∈ X, ∀ y ∈ X,
      D⁻¹ * ncifsDerivSupNorm φ V w * dist x y ≤ dist (segWordMap φ w x) (segWordMap φ w y) ∧
        dist (segWordMap φ w x) (segWordMap φ w y) ≤ D * ncifsDerivSupNorm φ V w * dist x y :=
  h.exists_dist_bounds_on_compact h.isCompact_X h.X_subset_V

/-! ### Section 5: Symbolic Coding Map and Limit Set -/

lemma IsNonAutonomousCIFS.isCompact_segWordMap_image_X (h : IsNonAutonomousCIFS φ X V)
    {m len : ℕ} (w : SegWord I m len) : IsCompact (segWordMap φ w '' X) :=
  h.isCompact_X.image_of_continuousOn (h.segWordMap_continuousOn_X w)

/-- Eventual exponential diameter contraction of segment-word seed cylinders. -/
theorem IsNonAutonomousCIFS.exists_diam_wordMap_le_pow (h : IsNonAutonomousCIFS φ X V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ γ ∈ Ioo (0 : ℝ) 1, ∃ L : ℕ, ∀ (m len : ℕ), L ≤ len →
      ∀ (w : SegWord I m len), diam (segWordMap φ w '' X) ≤ C * γ ^ len := by
  obtain ⟨D, hD, hdist⟩ := h.exists_dist_bounds
  obtain ⟨K, hK, γ, hγ, L, hpow⟩ := h.ncifsDerivSupNorm_V_le_pow
  refine ⟨D * K * diam X, by positivity, γ, hγ, L, fun m len hlen w ↦
    diam_le_of_forall_dist_le (mul_nonneg (by positivity) (pow_nonneg hγ.1.le _))
      fun _ ⟨x, hx, hx'⟩ _ ⟨y, hy, hy'⟩ ↦ hx' ▸ hy' ▸ (hdist m len w x hx y hy).2.trans (by
        calc D * ncifsDerivSupNorm φ V w * dist x y
            ≤ D * (K * γ ^ len) * diam X := mul_le_mul
              (mul_le_mul_of_nonneg_left (hpow m len hlen w) (zero_le_one.trans hD))
              (dist_le_diam_of_mem h.isCompact_X.isBounded hx hy) dist_nonneg
              (mul_nonneg (zero_le_one.trans hD)
                (mul_nonneg (zero_le_one.trans hK) (pow_nonneg hγ.1.le _)))
          _ = D * K * diam X * γ ^ len := by ring)⟩

/-- For every coding sequence `ω : ∀ n, I n`,
`⋂ n, segWordMap φ (segRestrict ω 0 n) '' X` is a singleton. -/
theorem IsNonAutonomousCIFS.existsUnique_mem_iInter_segWordMap_segRestrict
    (h : IsNonAutonomousCIFS φ X V) (ω : ∀ n, I n) :
    ∃! x : E, x ∈ ⋂ n : ℕ, segWordMap φ (segRestrict ω 0 n) '' X := by
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n ↦ segWordMap φ (segRestrict ω 0 n) '' X)
    (fun n ↦ by
      rw [← snoc_segRestrict ω 0 n]; rintro y ⟨z, hz, rfl⟩
      exact ⟨φ (0 + n) (ω (0 + n)) z, h.mapsTo_X (0 + n) (ω (0 + n)) hz,
        (segWordMap_snoc φ (segRestrict ω 0 n) (ω (0 + n)) z).symm⟩)
    (fun _ ↦ h.nonempty_X.image _) (h.isCompact_segWordMap_image_X (segRestrict ω 0 0))
    fun _ ↦ (h.isCompact_segWordMap_image_X _).isClosed
  refine ⟨x, hx, fun y hy ↦ ?_⟩
  obtain ⟨C, _, γ, hγ, L, hdiam⟩ := h.exists_diam_wordMap_le_pow
  have htend : Tendsto (fun n : ℕ ↦ (C * γ ^ L) * γ ^ n) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_const_nhds (x := C * γ ^ L)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hγ.1.le hγ.2)
  refine dist_le_zero.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun n ↦ ?_)
  calc dist y x ≤ diam (segWordMap φ (segRestrict ω 0 (n + L)) '' X) :=
        dist_le_diam_of_mem (h.isCompact_segWordMap_image_X _).isBounded
          (mem_iInter.mp hy (n + L)) (mem_iInter.mp hx (n + L))
    _ ≤ C * γ ^ (n + L) := hdiam 0 (n + L) (Nat.le_add_left L n) (segRestrict ω 0 (n + L))
    _ = C * γ ^ L * γ ^ n := by rw [pow_add]; ring

/-- The symbolic coding map `π : (∀ n, I n) → E` sending `ω` to the unique point in
`⋂ n : ℕ, segWordMap φ (segRestrict ω 0 n) '' X`. -/
noncomputable def IsNonAutonomousCIFS.codingMap (h : IsNonAutonomousCIFS φ X V)
    (ω : ∀ n, I n) : E := (h.existsUnique_mem_iInter_segWordMap_segRestrict ω).choose
lemma IsNonAutonomousCIFS.codingMap_def (h : IsNonAutonomousCIFS φ X V) (ω : ∀ n, I n) :
    h.codingMap ω = (h.existsUnique_mem_iInter_segWordMap_segRestrict ω).choose := by rfl
lemma IsNonAutonomousCIFS.codingMap_mem_segWordMap_image (h : IsNonAutonomousCIFS φ X V)
    (ω : ∀ n, I n) (n : ℕ) : h.codingMap ω ∈ segWordMap φ (segRestrict ω 0 n) '' X :=
  mem_iInter.mp (h.existsUnique_mem_iInter_segWordMap_segRestrict ω).choose_spec.1 n
lemma IsNonAutonomousCIFS.codingMap_mem_X (h : IsNonAutonomousCIFS φ X V) (ω : ∀ n, I n) :
    h.codingMap ω ∈ X := by simpa using h.codingMap_mem_segWordMap_image ω 0
theorem IsNonAutonomousCIFS.iInter_segWordMap_segRestrict_eq_singleton
    (h : IsNonAutonomousCIFS φ X V) (ω : ∀ n, I n) :
    (⋂ n : ℕ, segWordMap φ (segRestrict ω 0 n) '' X) = {h.codingMap ω} := by
  ext y; exact ⟨(h.existsUnique_mem_iInter_segWordMap_segRestrict ω).choose_spec.2 y,
    fun hy ↦ hy.symm ▸ (h.existsUnique_mem_iInter_segWordMap_segRestrict ω).choose_spec.1⟩

/-- Continuity of `IsNonAutonomousCIFS.codingMap` for the product topology over discrete `I n`. -/
theorem IsNonAutonomousCIFS.continuous_codingMap (h : IsNonAutonomousCIFS φ X V)
    [∀ n, TopologicalSpace (I n)] [∀ n, DiscreteTopology (I n)] : Continuous h.codingMap :=
  continuous_iff_continuousAt.mpr fun ω ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ by
    obtain ⟨C, _, γ, hγ, L, hdiam⟩ := h.exists_diam_wordMap_le_pow
    obtain ⟨N, hNL, hN⟩ := ((eventually_ge_atTop L).and (((tendsto_const_nhds (x := C)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hγ.1.le hγ.2)).eventually (gt_mem_nhds
        (by simpa [mul_zero] using hε)))).exists
    have hopen : IsOpen {ω' : ∀ n, I n | ∀ k < N, ω' k = ω k} :=
      (show {ω' : ∀ n, I n | ∀ k < N, ω' k = ω k} =
          ⋂ k ∈ Finset.range N, (fun f : ∀ n, I n ↦ f k) ⁻¹' {ω k} by ext; simp) ▸
        isOpen_biInter_finset fun k _ ↦ (isOpen_discrete _).preimage (continuous_apply k)
    refine mem_of_superset (hopen.mem_nhds fun _ _ ↦ rfl) fun ω' hω' ↦ ?_
    have hres : segRestrict ω' 0 N = segRestrict ω 0 N := by
      ext k; rw [segRestrict_apply, segRestrict_apply, Nat.zero_add]; exact hω' k.val k.isLt
    exact (dist_le_diam_of_mem (h.isCompact_segWordMap_image_X _).isBounded
      (hres ▸ h.codingMap_mem_segWordMap_image ω' N)
      (h.codingMap_mem_segWordMap_image ω N)).trans_lt
      ((hdiam 0 N hNL (segRestrict ω 0 N)).trans_lt hN)

/-- The non-autonomous limit set `J = range h.codingMap`. -/
noncomputable def IsNonAutonomousCIFS.limitSet (h : IsNonAutonomousCIFS φ X V) : Set E :=
  range h.codingMap
lemma IsNonAutonomousCIFS.limitSet_def (h : IsNonAutonomousCIFS φ X V) :
    h.limitSet = range h.codingMap := by rfl
theorem IsNonAutonomousCIFS.limitSet_eq_iUnion_iInter (h : IsNonAutonomousCIFS φ X V) :
    h.limitSet = ⋃ ω : ∀ n, I n, ⋂ n : ℕ, segWordMap φ (segRestrict ω 0 n) '' X := by
  ext x; simp [limitSet_def, h.iInter_segWordMap_segRestrict_eq_singleton, eq_comm]
theorem IsNonAutonomousCIFS.limitSet_subset_X (h : IsNonAutonomousCIFS φ X V) :
    h.limitSet ⊆ X := fun _ ⟨ω, hω⟩ ↦ hω ▸ h.codingMap_mem_X ω
theorem IsNonAutonomousCIFS.limitSet_nonempty (h : IsNonAutonomousCIFS φ X V) :
    h.limitSet.Nonempty :=
  have _ : ∀ n, Nonempty (I n) := h.nonempty_index
  ⟨h.codingMap fun n ↦ Classical.arbitrary (I n), mem_range_self _⟩
theorem IsNonAutonomousCIFS.isBounded_limitSet (h : IsNonAutonomousCIFS φ X V) :
    Bornology.IsBounded h.limitSet := h.isCompact_X.isBounded.subset h.limitSet_subset_X

/-! ### Section 6: Cylinder Diameters and Bounded Overlap -/

/-- **Seed Cylinder Diameter Bounds**: under `[Nontrivial E]`, there exists `D ≥ 1` such that
`D⁻¹ * ncifsDerivSupNorm φ V w ≤ diam (segWordMap φ w '' X) ≤ D * ncifsDerivSupNorm φ V w`. -/
theorem IsNonAutonomousCIFS.exists_diam_image_X_bounds [Nontrivial E]
    (h : IsNonAutonomousCIFS φ X V) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (m len : ℕ) (w : SegWord I m len),
      D⁻¹ * ncifsDerivSupNorm φ V w ≤ diam (segWordMap φ w '' X) ∧
        diam (segWordMap φ w '' X) ≤ D * ncifsDerivSupNorm φ V w := by
  obtain ⟨D₀, hD₀, hdist⟩ := h.exists_dist_bounds
  have hD₀p : 0 < D₀ := zero_lt_one.trans_le hD₀; have hdiamX : 0 < diam X := h.diam_X_pos
  obtain ⟨x₁, hx₁, x₂, hx₂, hdx⟩ : ∃ x₁ ∈ X, ∃ x₂ ∈ X, diam X / 2 ≤ dist x₁ x₂ := by
    by_contra hnot; push Not at hnot
    linarith [diam_le_of_forall_dist_le (half_pos hdiamX).le fun x hx y hy ↦ (hnot x hx y hy).le]
  let D : ℝ := max 1 (max (D₀ * diam X) (2 * D₀ / diam X))
  refine ⟨D, le_max_left _ _, fun m len w ↦ ⟨?_, diam_le_of_forall_dist_le
    (mul_nonneg (zero_le_one.trans (le_max_left _ _)) (ncifsDerivSupNorm_nonneg φ V w))
    fun _ ⟨x, hx, hx'⟩ _ ⟨y, hy, hy'⟩ ↦ hx' ▸ hy' ▸ (hdist m len w x hx y hy).2.trans (by
      rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
        (dist_le_diam_of_mem h.isCompact_X.isBounded hx hy) hD₀p.le).trans
        ((le_max_left _ _).trans (le_max_right _ _))) (ncifsDerivSupNorm_nonneg φ V w))⟩⟩
  have hinv : D⁻¹ ≤ diam X / (2 * D₀) := by
    simpa [inv_div] using inv_anti₀ (div_pos (by positivity) hdiamX)
      ((le_max_right _ _).trans (le_max_right _ _))
  calc D⁻¹ * ncifsDerivSupNorm φ V w ≤ D₀⁻¹ * ncifsDerivSupNorm φ V w * (diam X / 2) := by
        have := mul_le_mul_of_nonneg_right hinv (ncifsDerivSupNorm_nonneg φ V w)
        convert this using 1; field_simp [hD₀p.ne']
    _ ≤ dist (segWordMap φ w x₁) (segWordMap φ w x₂) := (mul_le_mul_of_nonneg_left hdx
        (mul_nonneg (inv_nonneg.mpr hD₀p.le) (ncifsDerivSupNorm_nonneg φ V w))).trans
        (hdist m len w x₁ hx₁ x₂ hx₂).1
    _ ≤ diam (segWordMap φ w '' X) := dist_le_diam_of_mem
        (h.isCompact_segWordMap_image_X w).isBounded (mem_image_of_mem _ hx₁)
        (mem_image_of_mem _ hx₂)

private lemma volume_image_le_of_lipschitzOnWith {g : E → E} {K : ℝ≥0} {s : Set E}
    (hg : LipschitzOnWith K g s) :
    volume (g '' s) ≤ (K : ℝ≥0∞) ^ (Module.finrank ℝ E : ℝ) * volume s := by
  let d : ℕ := Module.finrank ℝ E
  let α_H : ℝ≥0 := Measure.addHaarScalarFactor (μH[d] : Measure E) (volume : Measure E)
  let α_inv : ℝ≥0 := Measure.addHaarScalarFactor (volume : Measure E) (μH[d] : Measure E)
  have hμH : ∀ A, μH[d] A = (α_H : ℝ≥0∞) * volume A := fun A ↦ by
    rw [Measure.isAddLeftInvariant_eq_smul (μH[d] : Measure E) volume, smul_apply,
      ENNReal.smul_def, smul_eq_mul]
  have hvol : ∀ A, volume A = (α_inv : ℝ≥0∞) * μH[d] A := fun A ↦ by
    rw [Measure.isAddLeftInvariant_eq_smul (volume : Measure E) (μH[d] : Measure E),
      smul_apply, ENNReal.smul_def, smul_eq_mul]
  have hα : (α_inv : ℝ≥0∞) * (α_H : ℝ≥0∞) = 1 := by
    have hV₁ : 0 < (volume (ball (0 : E) 1)).toReal :=
      ENNReal.toReal_pos (measure_ball_pos volume (0 : E) zero_lt_one).ne' measure_ball_lt_top.ne
    have htr := congr_arg ENNReal.toReal ((hvol (ball (0 : E) 1)).trans (congr_arg _ (hμH _)))
    simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, ← mul_assoc] at htr
    rw [← ENNReal.coe_mul, show α_inv * α_H = 1 by ext; push_cast; nlinarith, ENNReal.coe_one]
  calc volume (g '' s) = (α_inv : ℝ≥0∞) * μH[d] (g '' s) := hvol _
    _ ≤ (α_inv : ℝ≥0∞) * ((K : ℝ≥0∞) ^ (d : ℝ) * μH[d] s) :=
        mul_le_mul_of_nonneg_left (hg.hausdorffMeasure_image_le (Nat.cast_nonneg d)) zero_le
    _ = (K : ℝ≥0∞) ^ (d : ℝ) * volume s := by
        rw [hμH, ← mul_assoc, mul_left_comm, mul_assoc, ← mul_assoc, mul_comm (α_H : ℝ≥0∞), hα,
          one_mul]

private lemma toReal_volume_le_of_invFunOn_lipschitz (h : IsNonAutonomousCIFS φ X V) {m len : ℕ}
    {w : SegWord I m len} {A : Set E} (hAV : A ⊆ V) {C : ℝ} (hC : 0 ≤ C) (hA_fin : volume A ≠ ⊤)
    (hU_fin : volume (segWordMap φ w '' A) ≠ ⊤) (hg : LipschitzOnWith (Real.toNNReal C)
      (Function.invFunOn (segWordMap φ w) V) (segWordMap φ w '' A)) :
    (volume A).toReal ≤ C ^ Module.finrank ℝ E * (volume (segWordMap φ w '' A)).toReal := by
  have h1 := (ENNReal.toReal_le_toReal hA_fin
    (ENNReal.mul_ne_top (ENNReal.rpow_natCast _ _ ▸ ENNReal.pow_ne_top ENNReal.coe_ne_top)
      hU_fin)).mpr (((h.segWordMap_injOn_V w).invFunOn_image hAV) ▸
        volume_image_le_of_lipschitzOnWith hg)
  rwa [ENNReal.toReal_mul, ENNReal.rpow_natCast, ENNReal.toReal_pow, ENNReal.coe_toReal,
    Real.coe_toNNReal _ hC] at h1

/-- **Bounded Overlap of Incomparable Cylinders**: under `[Nontrivial E]`, there exists `M ≥ 1`
such that for any `z : E`, `r > 0`, and any finite pairwise prefix-incomparable family
`s : Finset (Σ n : ℕ, SegWord I 0 n)` whose seed cylinders meet `ball z r` and have diameter
`≥ r / 2`, we have `s.card ≤ M`. -/
theorem IsNonAutonomousCIFS.exists_bounded_overlap [Nontrivial E]
    (h : IsNonAutonomousCIFS φ X V) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ (z : E) {r : ℝ}, 0 < r →
      ∀ s : Finset (Σ n : ℕ, SegWord I 0 n),
        ((s : Set (Σ n : ℕ, SegWord I 0 n)).Pairwise fun u v ↦ u.2.NotPrefixComparable v.2) →
        (∀ w ∈ s, (ball z r ∩ (segWordMap φ w.2 '' X)).Nonempty ∧
          r / 2 ≤ diam (segWordMap φ w.2 '' X)) → s.card ≤ M := by
  classical
  let d : ℕ := Module.finrank ℝ E; obtain ⟨c₀, hc₀_pos, hcone⟩ := h.cone_pos
  obtain ⟨D₀, hD₀_ge1, hdist⟩ := h.exists_dist_bounds
  obtain ⟨D₁, hD₁_ge1, hdiamX⟩ := h.exists_diam_image_X_bounds
  have hD₀_pos : 0 < D₀ := zero_lt_one.trans_le hD₀_ge1
  have hD₁_pos : 0 < D₁ := zero_lt_one.trans_le hD₁_ge1
  let V₁ : ℝ := (volume (ball (0 : E) 1)).toReal
  let c_scale : ℝ := min (1 / (2 * D₀)) (1 / (4 * D₁))
  let c_vol : ℝ := c₀ * (c_scale / D₀) ^ d; have hc_vol : 0 < c_vol := by positivity
  obtain ⟨M, hM_gt⟩ := exists_nat_gt ((2 : ℝ) ^ d * V₁ / c_vol)
  refine ⟨max 1 M, le_max_left _ _, fun z {r} hr s hpair hs ↦ ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | _; · simp
  choose U hU_open hU_int hU_ball hU_vol using fun w : s ↦ show ∃ U_w : Set E,
      IsOpen U_w ∧ U_w ⊆ segWordMap φ w.val.2 '' interior X ∧ U_w ⊆ ball z (2 * r) ∧
        c_vol * r ^ d ≤ (volume U_w).toReal from by
    obtain ⟨⟨_, hp_ball, x_w, hx_w, rfl⟩, hdiam_ge⟩ := hs w.val w.property
    have hsn : 0 < ncifsDerivSupNorm φ V w.val.2 := h.ncifsDerivSupNorm_pos w.val.2
    let ρ_w : ℝ := min (1 / 2) (r / (2 * D₀ * ncifsDerivSupNorm φ V w.val.2))
    let A_w : Set E := ball x_w ρ_w ∩ interior X
    have hAw_X : A_w ⊆ X := inter_subset_right.trans interior_subset
    let U_w : Set E := segWordMap φ w.val.2 '' A_w
    have hUw_ball : U_w ⊆ ball z (2 * r) := fun _ ⟨y, ⟨hy_b, hy_i⟩, hy_e⟩ ↦ hy_e ▸ mem_ball.mpr
      (by linarith [dist_triangle (segWordMap φ w.val.2 y) (segWordMap φ w.val.2 x_w) z,
        mem_ball.mp hp_ball, (((hdist 0 w.val.1 w.val.2 y (interior_subset hy_i) x_w hx_w).2).trans
          (mul_le_mul_of_nonneg_left ((mem_ball.mp hy_b).le.trans (min_le_right _ _))
            (by positivity))).trans_eq (by field_simp [hD₀_pos.ne', hsn.ne'] :
          D₀ * ncifsDerivSupNorm φ V w.val.2 * (r / (2 * D₀ * ncifsDerivSupNorm φ V w.val.2)) =
            r / 2)])
    have hprod_ge : c_scale * r ≤ ncifsDerivSupNorm φ V w.val.2 * ρ_w := by
      rcases le_total (r / (2 * D₀ * ncifsDerivSupNorm φ V w.val.2)) (1 / 2) with hle | hge
      · exact (show ncifsDerivSupNorm φ V w.val.2 * ρ_w = (1 / (2 * D₀)) * r by
          dsimp [ρ_w]; rw [min_eq_right hle]; field_simp [hD₀_pos.ne', hsn.ne']) ▸
          mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le
      · have hsn_ge : r / (2 * D₁) ≤ ncifsDerivSupNorm φ V w.val.2 := by
          rw [div_le_iff₀ (by positivity)]; linarith [(hdiamX 0 w.val.1 w.val.2).2]
        have hcs : c_scale * r ≤ (r / (2 * D₁)) / 2 :=
          (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le).trans_eq (by ring)
        have : ncifsDerivSupNorm φ V w.val.2 * ρ_w = ncifsDerivSupNorm φ V w.val.2 / 2 := by
          dsimp [ρ_w]; rw [min_eq_left hge]; ring
        linarith [div_le_div_of_nonneg_right hsn_ge zero_le_two]
    have hgw_lip : LipschitzOnWith (Real.toNNReal (D₀ / ncifsDerivSupNorm φ V w.val.2))
        (Function.invFunOn (segWordMap φ w.val.2) V) U_w :=
      LipschitzOnWith.of_dist_le_mul fun _ ⟨y₁, hy₁, hu_eq⟩ _ ⟨y₂, hy₂, hv_eq⟩ ↦ by
        subst hu_eq hv_eq
        rw [(h.segWordMap_injOn_V w.val.2).leftInvOn_invFunOn (h.X_subset_V (hAw_X hy₁)),
          (h.segWordMap_injOn_V w.val.2).leftInvOn_invFunOn (h.X_subset_V (hAw_X hy₂)),
          Real.coe_toNNReal _ (by positivity), div_mul_eq_mul_div, le_div_iff₀ hsn,
          show dist y₁ y₂ * ncifsDerivSupNorm φ V w.val.2 =
            D₀ * (D₀⁻¹ * ncifsDerivSupNorm φ V w.val.2 * dist y₁ y₂) by field_simp [hD₀_pos.ne']]
        exact mul_le_mul_of_nonneg_left
          (hdist 0 w.val.1 w.val.2 y₁ (hAw_X hy₁) y₂ (hAw_X hy₂)).1 hD₀_pos.le
    have htr_rel := toReal_volume_le_of_invFunOn_lipschitz h (hAw_X.trans h.X_subset_V)
      (by positivity) (ne_top_of_le_ne_top measure_ball_lt_top.ne
        (measure_mono inter_subset_left))
      (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hUw_ball)) hgw_lip
    refine ⟨U_w, h.segWordMap_isOpen_image_of_subset_V w.val.2 (isOpen_ball.inter isOpen_interior)
      (hAw_X.trans h.X_subset_V), image_mono inter_subset_right, hUw_ball, ?_⟩
    calc c_vol * r ^ d = c₀ * ((c_scale * r) / D₀) ^ d := by dsimp [c_vol]; ring
      _ ≤ (c₀ * ρ_w ^ d) / (D₀ / ncifsDerivSupNorm φ V w.val.2) ^ d := by
          have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
            (div_le_div_of_nonneg_right hprod_ge hD₀_pos.le) d) hc₀_pos.le
          convert this using 1; rw [div_pow, div_pow, mul_pow]; field_simp [hD₀_pos.ne', hsn.ne']
      _ ≤ (volume A_w).toReal / (D₀ / ncifsDerivSupNorm φ V w.val.2) ^ d :=
          div_le_div_of_nonneg_right (hcone x_w hx_w ρ_w ⟨lt_min (by norm_num) (by positivity),
            (min_le_left _ _).trans_lt (by norm_num)⟩) (by positivity)
      _ ≤ (volume U_w).toReal := (div_le_iff₀' (by positivity)).mpr htr_rel
  let U_ext : (Σ n : ℕ, SegWord I 0 n) → Set E := fun w ↦ if hw : w ∈ s then U ⟨w, hw⟩ else ∅
  have hiUnion_sub : (⋃ w ∈ s, U_ext w) ⊆ ball z (2 * r) :=
    iUnion₂_subset fun w hw ↦ by simpa [U_ext, hw] using hU_ball ⟨w, hw⟩
  have hsum_le : (s.card : ℝ) * (c_vol * r ^ d) ≤ (2 * r) ^ d * V₁ :=
    calc (s.card : ℝ) * (c_vol * r ^ d) = ∑ _w ∈ s, (c_vol * r ^ d) := by simp
      _ ≤ ∑ w ∈ s, (volume (U_ext w)).toReal :=
          Finset.sum_le_sum fun w hw ↦ by simpa [U_ext, hw] using hU_vol ⟨w, hw⟩
      _ = (volume (⋃ w ∈ s, U_ext w)).toReal := by
          rw [← ENNReal.toReal_sum fun w hw ↦ ne_top_of_le_ne_top measure_ball_lt_top.ne
            (measure_mono (by simpa [U_ext, hw] using hU_ball ⟨w, hw⟩)),
            measure_biUnion_finset (fun u hu v hv huv ↦ by
              dsimp only [Function.onFun, U_ext]
              rw [dite_eq_left (Finset.mem_coe.mp hu), dite_eq_left (Finset.mem_coe.mp hv)]
              exact (h.segWordMap_osc_pairwise (hpair hu hv huv)).mono
                (hU_int ⟨u, hu⟩) (hU_int ⟨v, hv⟩))
            (fun w hw ↦ by dsimp only [U_ext]; rw [dite_eq_left hw]
                           exact (hU_open ⟨w, hw⟩).measurableSet)]
      _ ≤ (volume (ball z (2 * r))).toReal := (ENNReal.toReal_le_toReal
          (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hiUnion_sub))
          measure_ball_lt_top.ne).mpr (measure_mono hiUnion_sub)
      _ = (2 * r) ^ d * V₁ := by
          rw [Measure.addHaar_ball volume z (by positivity : 0 ≤ 2 * r), ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (by positivity)]
  have hcard_real : (s.card : ℝ) ≤ (2 : ℝ) ^ d * V₁ / c_vol := (le_div_iff₀ hc_vol).mpr
    (le_of_mul_le_mul_right (by convert hsum_le using 1 <;> [ring; (rw [mul_pow]; ring)])
      (by positivity : 0 < r ^ d))
  exact (Nat.cast_lt.mp (hcard_real.trans_lt hM_gt)).le.trans (le_max_right _ _)

end NCIFSClass

/-! ### Section 7: Non-Vacuity Witnesses -/

section NonVacuity

/-- Positive non-vacuity witness: the autonomous middle-thirds Cantor system viewed as a
non-autonomous system on `[0, 1]` with `V = (-1/2, 3/2)` satisfies `IsNonAutonomousCIFS`. -/
theorem isNonAutonomousCIFS_cantor :
    IsNonAutonomousCIFS
      (fun (_ : ℕ) (b : Bool) (x : ℝ) ↦ if b then x / 3 + 2 / 3 else x / 3)
      (Icc (0 : ℝ) 1) (Ioo (-1 / 2 : ℝ) (3 / 2)) := by
  let φ : ℕ → Bool → ℝ → ℝ := fun _ b x ↦ if b then x / 3 + 2 / 3 else x / 3
  let c : Bool → ℝ := fun b ↦ if b then 2 / 3 else 0
  have hφc : ∀ n b x, φ n b x = x / 3 + c b := fun _ b x ↦ by cases b <;> simp [φ, c]
  let L : ℝ →L[ℝ] ℝ := (3⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hφf : ∀ n b x, HasFDerivAt (φ n b) L x := fun n b x ↦
    (((hasFDerivAt_id x).const_smul (3⁻¹ : ℝ)).add_const (c b)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by rw [hφc n b y]; simp [div_eq_inv_mul])
  have hWf : ∀ (m len : ℕ) (w : SegWord (fun _ ↦ Bool) m len) (x : ℝ),
      HasFDerivAt (segWordMap φ w) (((3⁻¹ : ℝ) ^ len) • ContinuousLinearMap.id ℝ ℝ) x := by
    intro m len; induction len generalizing m with
    | zero => intro w x; simpa [segWordMap_zero'] using hasFDerivAt_id x
    | succ len ih =>
      intro w x; rw [segWordMap_eq_comp]
      exact (show L.comp (((3⁻¹ : ℝ) ^ len) • ContinuousLinearMap.id ℝ ℝ) =
        ((3⁻¹ : ℝ) ^ (len + 1)) • ContinuousLinearMap.id ℝ ℝ by
          ext; simp [L, pow_succ']; ring) ▸
        (hφf m (w 0) (segWordMap φ w.tail x)).comp x (ih _ w.tail x)
  refine IsNonAutonomousCIFS.of_convex (fun _ ↦ inferInstance) (fun _ ↦ ⟨false⟩) isCompact_Icc
    (convex_Icc _ _) ⟨1 / 2, by rw [interior_Icc]; norm_num⟩
    (fun _ b _ hx ↦ by cases b <;> simp <;> constructor <;> linarith [hx.1, hx.2])
    (fun _ i j hij ↦ by
      dsimp only; rw [interior_Icc, disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
      cases i <;> cases j
      all_goals simp only [Bool.false_eq_true, ↓reduceIte, mem_Ioo] at hx hy hxy hij
      all_goals first | exact (hij rfl).elim | linarith)
    isOpen_Ioo (isBounded_Ioo _ _) (isConnected_Ioo (by norm_num))
    (fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (fun _ b _ hx ↦ by cases b <;> simp <;> constructor <;> linarith [hx.1, hx.2])
    (fun n b x _ y _ hxy ↦ by
      change φ n b x = φ n b y at hxy; rw [hφc n b x, hφc n b y] at hxy; linarith)
    (fun n b ↦ (contDiff_one_iff_fderiv.mpr ⟨fun x ↦ (hφf n b x).differentiableAt, by
      change Continuous (fun x ↦ fderiv ℝ (φ n b) x)
      simpa [fun x ↦ (hφf n b x).fderiv] using continuous_const⟩).contDiffOn)
    (fun n b x _ ↦ ⟨L, hφf n b x, 3⁻¹, by norm_num, LinearIsometry.id, rfl⟩)
    ⟨1, le_rfl, fun m len w x _ y _ ↦ by
      rw [(hWf m len w y).fderiv, (hWf m len w x).fderiv, one_mul]⟩
    ⟨1 / 2, by norm_num, 0, fun m len _ w ↦ ciSup_le fun x ↦ by
      rw [(hWf m len w x.val).fderiv, norm_smul, ContinuousLinearMap.norm_id, mul_one,
        Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) len⟩

/-- Negative non-vacuity witness: the constant identity system on `[0, 1]` fails
`IsNonAutonomousCIFS` because word derivatives equal `1`, violating `uniform_contraction`. -/
theorem not_isNonAutonomousCIFS_id :
    ¬ IsNonAutonomousCIFS (fun (_ : ℕ) (_ : Bool) ↦ (id : ℝ → ℝ))
      (Icc (0 : ℝ) 1) (Ioo (-1 / 2 : ℝ) (3 / 2)) := by
  intro h; obtain ⟨γ, hγ, L, hcontr⟩ := h.uniform_contraction
  let len : ℕ := L + 1; let w : SegWord (fun _ ↦ Bool) 0 len := ⟨fun _ ↦ false⟩
  have hid : ∀ (m l : ℕ) (u : SegWord (fun _ ↦ Bool) m l),
      segWordMap (fun (_ : ℕ) (_ : Bool) ↦ (id : ℝ → ℝ)) u = id := by
    intro m l; induction l with
    | zero => exact segWordMap_zero' _
    | succ l ih => intro u; ext z; simp [segWordMap_succ, ih]
  have hsup :
      ncifsDerivSupNorm (fun (_ : ℕ) (_ : Bool) ↦ (id : ℝ → ℝ)) (Icc (0 : ℝ) 1) w = 1 := by
    rw [ncifsDerivSupNorm_def, hid 0 len w]; simp [fderiv_id, ContinuousLinearMap.norm_id]
  exact (pow_lt_one₀ hγ.1.le hγ.2 (Nat.succ_ne_zero L)).not_ge
    (hsup ▸ hcontr 0 len (Nat.le_succ L) w)

end NonVacuity

end Dynamics
