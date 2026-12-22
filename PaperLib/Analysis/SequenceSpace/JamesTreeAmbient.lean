module

public import PaperLib.Analysis.SequenceSpace.JamesTree.Basic
public import Mathlib.Analysis.Normed.Module.Dual

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Ambient James Tree Space and Branch Functionals over an Arbitrary Alphabet

This module constructs the ambient James tree Banach space `PaperLib.SequenceSpace.TreeAmbient α`,
James's tree space `PaperLib.SequenceSpace.TreeSpace α` over `ℝ` for an arbitrary alphabet
`α : Type*`, its normalized node basis vectors `PaperLib.SequenceSpace.treeBasisVec`, its
continuous branch functionals `PaperLib.SequenceSpace.treeBranchFunctional`, and the canonical
linear isometric equivalence `PaperLib.SequenceSpace.treeSpaceBoolEquivJamesTree` identifying the
dyadic specialization `TreeSpace Bool` with `PaperLib.JamesTree` under standard Lean axioms.

## Main definitions

- `PaperLib.SequenceSpace.IsTreeSegment`, `PaperLib.SequenceSpace.treeSegmentSqSum`,
  `PaperLib.SequenceSpace.MemTreeAmbient`, `PaperLib.SequenceSpace.treeAmbientNorm`: tree segments,
  segment `ℓ₂` weights, and ambient norm on `List α → ℝ`.
- `PaperLib.SequenceSpace.TreeAmbient`, `PaperLib.SequenceSpace.treeSingle`,
  `PaperLib.SequenceSpace.TreeSpace`, `PaperLib.SequenceSpace.treeBasisVec`: ambient Banach space,
  node point masses, James's tree Banach space over `α`, and normalized node basis vectors.
- `PaperLib.SequenceSpace.treeBranchNode`, `PaperLib.SequenceSpace.treeBranchFunctional`: infinite
  tree branches and continuous branch functionals.
- `PaperLib.SequenceSpace.treeSpaceBoolEquivJamesTree`: canonical linear isometric equivalence
  `TreeSpace Bool ≃ₗᵢ[ℝ] PaperLib.JamesTree`.

## Main results

- `PaperLib.SequenceSpace.abs_apply_le_norm_treeAmbient`,
  `PaperLib.SequenceSpace.norm_treeSingle`, `PaperLib.SequenceSpace.norm_treeBasisVec`: coordinate
  and unit-norm bounds for `TreeAmbient` and `TreeSpace`.
- `PaperLib.SequenceSpace.tendsto_treeBranchFunctional`,
  `PaperLib.SequenceSpace.treeBranchFunctional_treeBasisVec`,
  `PaperLib.SequenceSpace.norm_treeBranchFunctional`,
  `PaperLib.SequenceSpace.one_le_norm_sub_treeBranchFunctional`: convergence, action on basis
  vectors, unit norm, and `1`-separation of distinct branch functionals.
- `PaperLib.SequenceSpace.treeSpaceBoolEquivJamesTree_apply`,
  `PaperLib.SequenceSpace.treeSpaceBoolEquivJamesTree_symm_apply`,
  `PaperLib.SequenceSpace.treeSpaceBoolEquivJamesTree_treeBasisVec`,
  `PaperLib.SequenceSpace.treeSpaceBoolEquivJamesTree_symm_basisVec`: coordinate and basis
  compatibility for `treeSpaceBoolEquivJamesTree`.

## References

* R. C. James, *A separable somewhat reflexive Banach space with nonseparable dual*,
  Bull. Amer. Math. Soc. 80 (1974), 738–743.
* J. Lindenstrauss and C. Stegall, *Examples of separable spaces which do not contain `ℓ₁` and
  whose duals are non-separable*, Studia Math. 54 (1975), 81–105.
-/

public section

noncomputable section

open Filter Metric Set TopologicalSpace Topology
open scoped ENNReal NNReal

namespace PaperLib.SequenceSpace

variable {α : Type*}

/-! ### Section 1: Tree Segments and the Ambient Banach Space -/

/-- A finite subset `S` of `List α` is a **tree segment** if it is nonempty and equals
`{u | s <+: u ∧ u <+: t}` for some nodes `s <+: t`. -/
def IsTreeSegment (S : Finset (List α)) : Prop :=
  S.Nonempty ∧ ∃ s t : List α, s <+: t ∧ ∀ u : List α, u ∈ S ↔ s <+: u ∧ u <+: t

/-- Unapplied definitional characterization of `PaperLib.SequenceSpace.IsTreeSegment`. -/
theorem isTreeSegment_def : (IsTreeSegment : Finset (List α) → Prop) = fun S ↦
    S.Nonempty ∧ ∃ s t : List α, s <+: t ∧ ∀ u : List α, u ∈ S ↔ s <+: u ∧ u <+: t := by rfl

/-- Definitional characterization of `PaperLib.SequenceSpace.IsTreeSegment`. -/
theorem isTreeSegment_iff {S : Finset (List α)} : IsTreeSegment S ↔
    S.Nonempty ∧ ∃ s t : List α, s <+: t ∧ ∀ u : List α, u ∈ S ↔ s <+: u ∧ u <+: t := by rfl

/-- Prefix antisymmetry on `List α`. -/
theorem list_prefix_antisymm {s u : List α} (h1 : s <+: u) (h2 : u <+: s) : u = s := by
  obtain ⟨r1, hr1⟩ := h1; obtain ⟨r2, hr2⟩ := h2
  have hl1 := congrArg List.length hr1; have hl2 := congrArg List.length hr2
  simp only [List.length_append] at hl1 hl2
  simpa [List.eq_nil_of_length_eq_zero (by omega : r1.length = 0)] using hr1.symm

/-- Prefix characterization via `List.take`. -/
theorem prefix_iff_take_eq {u t : List α} :
    u <+: t ↔ u.length ≤ t.length ∧ t.take u.length = u := by
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨hlen, htake⟩ ↦ ?_⟩
  · subst hr
    refine ⟨by simp, ?_⟩
    simp
  · refine ⟨t.drop u.length, ?_⟩
    nth_rw 1 [← htake]
    exact List.take_append_drop u.length t

/-- Two prefixes of a common list are comparable by prefix according to their lengths. -/
theorem prefix_of_prefix_of_length_le {u v t : List α} (hu : u <+: t) (hv : v <+: t)
    (hle : u.length ≤ v.length) : u <+: v := by
  rw [prefix_iff_take_eq] at hu hv ⊢
  refine ⟨hle, ?_⟩
  rw [← hv.2, List.take_take, Nat.min_eq_left hle, hu.2]

/-- Two prefixes of a common list are comparable by prefix. -/
theorem prefix_total_of_prefix_same {u v t : List α} (hu : u <+: t) (hv : v <+: t) :
    u <+: v ∨ v <+: u := by
  rcases le_total u.length v.length with h | h
  · exact Or.inl (prefix_of_prefix_of_length_le hu hv h)
  · exact Or.inr (prefix_of_prefix_of_length_le hv hu h)

/-- Every singleton `{s}` in `List α` is a dyadic segment. -/
theorem isTreeSegment_singleton (s : List α) : IsTreeSegment {s} := by
  refine ⟨Finset.singleton_nonempty s, s, s, List.prefix_refl s, fun u ↦ ?_⟩
  rw [Finset.mem_singleton]
  exact ⟨by rintro rfl; exact ⟨List.prefix_refl u, List.prefix_refl u⟩,
    fun ⟨h1, h2⟩ ↦ list_prefix_antisymm h1 h2⟩

/-- The `ℓ₂` segment-sum functional `(∑ S ∈ F, (∑ u ∈ S, x u) ^ 2) ^ (1 / 2)`. -/
def treeSegmentSqSum (F : Finset (Finset (List α))) (x : List α → ℝ) : ℝ :=
  Real.sqrt (∑ S ∈ F, (∑ u ∈ S, x u) ^ 2)

/-- Unapplied definitional formula for `SequenceSpace.treeSegmentSqSum`. -/
theorem treeSegmentSqSum_def :
    (treeSegmentSqSum : Finset (Finset (List α)) → (List α → ℝ) →
      ℝ) = fun F x ↦ Real.sqrt (∑ S ∈ F, (∑ u ∈ S, x u) ^ 2) := by rfl

/-- Evaluation formula for `SequenceSpace.treeSegmentSqSum`. -/
@[simp] theorem treeSegmentSqSum_apply (F : Finset (Finset (List α))) (x : List α → ℝ) :
    treeSegmentSqSum F x = Real.sqrt (∑ S ∈ F, (∑ u ∈ S, x u) ^ 2) := by rfl

private lemma treeSegmentSqSum_nonneg (F : Finset (Finset (List α))) (x : List α → ℝ) :
    0 ≤ treeSegmentSqSum F x := Real.sqrt_nonneg _

private lemma treeSegmentSqSum_smul (F : Finset (Finset (List α))) (c : ℝ) (x : List α → ℝ) :
    treeSegmentSqSum F (c • x) = |c| * treeSegmentSqSum F x := by
  simp only [treeSegmentSqSum, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  have hsq : ∑ S ∈ F, (c * ∑ u ∈ S, x u) ^ 2 = c ^ 2 * ∑ S ∈ F, (∑ u ∈ S, x u) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma treeSegmentSqSum_add_le (F : Finset (Finset (List α))) (x y : List α → ℝ) :
    treeSegmentSqSum F (x + y) ≤ treeSegmentSqSum F x + treeSegmentSqSum F y := by
  let a : Finset (List α) → ℝ := fun S ↦ ∑ u ∈ S, x u
  let b : Finset (List α) → ℝ := fun S ↦ ∑ u ∈ S, y u
  have hab_le : ∑ S ∈ F, a S * b S ≤ treeSegmentSqSum F x * treeSegmentSqSum F y := by
    have h1 : |∑ S ∈ F, a S * b S| ≤ Real.sqrt ((∑ S ∈ F, a S ^ 2) * ∑ S ∈ F, b S ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq F a b)
    rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1
    exact (le_abs_self _).trans h1
  have hexpand : ∑ S ∈ F, (∑ u ∈ S, (x + y) u) ^ 2 =
      (∑ S ∈ F, a S ^ 2) + 2 * (∑ S ∈ F, a S * b S) + ∑ S ∈ F, b S ^ 2 := by
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    have hring : ∑ S ∈ F, (a S + b S) ^ 2 = ∑ S ∈ F, (a S ^ 2 + 2 * (a S * b S) + b S ^ 2) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hring, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsq_A : treeSegmentSqSum F x ^ 2 = ∑ S ∈ F, a S ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsq_B : treeSegmentSqSum F y ^ 2 = ∑ S ∈ F, b S ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact (Real.sqrt_le_sqrt (by nlinarith : ∑ S ∈ F, (∑ u ∈ S, (x + y) u) ^ 2 ≤
    (treeSegmentSqSum F x + treeSegmentSqSum F y) ^ 2)).trans_eq
      (Real.sqrt_sq (add_nonneg (treeSegmentSqSum_nonneg F x) (treeSegmentSqSum_nonneg F y)))

/-- Membership predicate for the ambient James tree space. -/
def MemTreeAmbient (x : List α → ℝ) : Prop :=
  BddAbove (Set.range fun F : {F : Finset (Finset (List α)) //
    (∀ S ∈ F, IsTreeSegment S) ∧ (F : Set (Finset (List α))).PairwiseDisjoint id} ↦
    treeSegmentSqSum F.val x)

/-- Unapplied definitional characterization of `SequenceSpace.MemTreeAmbient`. -/
theorem memTreeAmbient_def : (MemTreeAmbient : (List α → ℝ) → Prop) = fun x ↦
    BddAbove (Set.range fun F : {F : Finset (Finset (List α)) //
      (∀ S ∈ F, IsTreeSegment S) ∧ (F : Set (Finset (List α))).PairwiseDisjoint id} ↦
      treeSegmentSqSum F.val x) := by rfl

/-- Definitional characterization of `PaperLib.SequenceSpace.MemTreeAmbient`. -/
theorem memTreeAmbient_iff {x : List α → ℝ} : MemTreeAmbient x ↔
    BddAbove (Set.range fun F : {F : Finset (Finset (List α)) //
      (∀ S ∈ F, IsTreeSegment S) ∧ (F : Set (Finset (List α))).PairwiseDisjoint id} ↦
      treeSegmentSqSum F.val x) := by rfl

/-- Ambient James tree supremum norm over finite pairwise-disjoint families of dyadic segments. -/
def treeAmbientNorm (x : List α → ℝ) : ℝ :=
  ⨆ F : {F : Finset (Finset (List α)) //
    (∀ S ∈ F, IsTreeSegment S) ∧ (F : Set (Finset (List α))).PairwiseDisjoint id},
    treeSegmentSqSum F.val x

/-- Unapplied definitional formula for `SequenceSpace.treeAmbientNorm`. -/
theorem treeAmbientNorm_def : (treeAmbientNorm : (List α → ℝ) → ℝ) = fun x ↦
    ⨆ F : {F : Finset (Finset (List α)) //
      (∀ S ∈ F, IsTreeSegment S) ∧ (F : Set (Finset (List α))).PairwiseDisjoint id},
      treeSegmentSqSum F.val x := by rfl

/-- Evaluation formula for `SequenceSpace.treeAmbientNorm`. -/
theorem treeAmbientNorm_apply (x : List α → ℝ) : treeAmbientNorm x =
    ⨆ F : {F : Finset (Finset (List α)) //
      (∀ S ∈ F, IsTreeSegment S) ∧ (F : Set (Finset (List α))).PairwiseDisjoint id},
      treeSegmentSqSum F.val x := by rfl

private abbrev TreeAdmissible (α : Type*) :=
  {F : Finset (Finset (List α)) //
    (∀ S ∈ F, IsTreeSegment S) ∧ (F : Set (Finset (List α))).PairwiseDisjoint id}

private instance instNonemptyTreeAdmissible α : Nonempty (TreeAdmissible α) :=
    ⟨⟨∅, ⟨by simp, by simp⟩⟩⟩

private def singletonSegmentAdmissible (S : Finset (List α)) (hS : IsTreeSegment S) :
    TreeAdmissible α :=
  ⟨{S}, ⟨fun _ hT ↦ (Finset.mem_singleton.mp hT) ▸ hS, by simp [Set.pairwiseDisjoint_singleton]⟩⟩

/-- Uniform upper bound on all admissible segment families implies `MemTreeAmbient`. -/
theorem memTreeAmbient_of_bound {x : List α → ℝ} {C : ℝ}
    (hC : ∀ F : Finset (Finset (List α)),
      (∀ S ∈ F, IsTreeSegment S) → (F : Set (Finset (List α))).PairwiseDisjoint id →
      treeSegmentSqSum F x ≤ C) : MemTreeAmbient x :=
  ⟨C, by rintro _ ⟨F, rfl⟩; exact hC F.val F.property.1 F.property.2⟩

/-- Any admissible family of dyadic segments bounds `treeSegmentSqSum` by `treeAmbientNorm`. -/
theorem treeSegmentSqSum_le_treeAmbientNorm {x : List α → ℝ} (hx : MemTreeAmbient x)
    (F : Finset (Finset (List α))) (hseg : ∀ S ∈ F, IsTreeSegment S)
    (hdisj : (F : Set (Finset (List α))).PairwiseDisjoint id) :
    treeSegmentSqSum F x ≤ treeAmbientNorm x :=
  le_ciSup hx ⟨F, hseg, hdisj⟩

private lemma memTreeAmbient_zero : MemTreeAmbient (0 : List α → ℝ) :=
  memTreeAmbient_of_bound (C := 0) fun _ _ _ ↦ by simp

private lemma treeAmbientNorm_zero : treeAmbientNorm (0 : List α → ℝ) = 0 :=
  le_antisymm (ciSup_le fun _ ↦ by simp) (Real.iSup_nonneg fun F ↦ treeSegmentSqSum_nonneg F.val 0)

private lemma memTreeAmbient_add {x y : List α → ℝ} (hx : MemTreeAmbient x)
    (hy : MemTreeAmbient y) : MemTreeAmbient (x + y) :=
  memTreeAmbient_of_bound (C := treeAmbientNorm x + treeAmbientNorm y) fun F hseg hdisj ↦
    (treeSegmentSqSum_add_le F x y).trans
      (add_le_add (treeSegmentSqSum_le_treeAmbientNorm hx F hseg hdisj)
        (treeSegmentSqSum_le_treeAmbientNorm hy F hseg hdisj))

private lemma treeAmbientNorm_add_le {x y : List α → ℝ} (hx : MemTreeAmbient x)
    (hy : MemTreeAmbient y) : treeAmbientNorm (x + y) ≤ treeAmbientNorm x + treeAmbientNorm y :=
  ciSup_le fun F ↦ (treeSegmentSqSum_add_le F.val x y).trans
    (add_le_add (treeSegmentSqSum_le_treeAmbientNorm hx F.val F.property.1 F.property.2)
      (treeSegmentSqSum_le_treeAmbientNorm hy F.val F.property.1 F.property.2))

private lemma memTreeAmbient_smul (c : ℝ) {x : List α → ℝ} (hx : MemTreeAmbient x) :
    MemTreeAmbient (c • x) :=
  memTreeAmbient_of_bound (C := |c| * treeAmbientNorm x) fun F hseg hdisj ↦
    (treeSegmentSqSum_smul F c x).le.trans
      (mul_le_mul_of_nonneg_left (treeSegmentSqSum_le_treeAmbientNorm hx F hseg hdisj)
        (abs_nonneg c))

private lemma treeAmbientNorm_smul_le (c : ℝ) {x : List α → ℝ} (hx : MemTreeAmbient x) :
    treeAmbientNorm (c • x) ≤ |c| * treeAmbientNorm x :=
  ciSup_le fun F ↦ (treeSegmentSqSum_smul F.val c x).le.trans
    (mul_le_mul_of_nonneg_left
        (treeSegmentSqSum_le_treeAmbientNorm hx F.val F.property.1 F.property.2)
      (abs_nonneg c))

private lemma memTreeAmbient_neg {x : List α →
    ℝ} (hx : MemTreeAmbient x) : MemTreeAmbient (-x) := by
  simpa using memTreeAmbient_smul (-1 : ℝ) hx

private lemma treeAmbientNorm_neg {x : List α → ℝ} (hx : MemTreeAmbient x) :
    treeAmbientNorm (-x) = treeAmbientNorm x := by
  have h1 := treeAmbientNorm_smul_le (-1 : ℝ) hx
  have h2 := treeAmbientNorm_smul_le (-1 : ℝ) (memTreeAmbient_neg hx)
  simp only [neg_one_smul, abs_neg, abs_one, one_mul, neg_neg] at h1 h2; exact le_antisymm h1 h2

private lemma abs_apply_le_treeAmbientNorm {x : List α → ℝ} (hx : MemTreeAmbient x)
    (s : List α) : |x s| ≤ treeAmbientNorm x := by
  have h := treeSegmentSqSum_le_treeAmbientNorm hx {({s} : Finset (List α))}
    (fun _ hT ↦ (Finset.mem_singleton.mp hT) ▸ isTreeSegment_singleton s)
    (by simp [Set.pairwiseDisjoint_singleton])
  simpa [treeSegmentSqSum, Real.sqrt_sq_eq_abs] using h

/-- Ambient Banach space of functions on `List α` with finite James tree supremum norm. -/
@[expose] def TreeAmbient (α : Type*) : Type _ := {x : List α → ℝ // MemTreeAmbient x}

/-- Function coercion viewing `x : TreeAmbient α` as a function `List α → ℝ`. -/
instance instFunLikeTreeAmbient : FunLike (TreeAmbient α) (List α) ℝ where
  coe x := x.val
  coe_injective _ _ h := Subtype.ext h

instance instZeroTreeAmbient : Zero (TreeAmbient α) := ⟨⟨0, by exact memTreeAmbient_zero⟩⟩

instance instAddTreeAmbient : Add (TreeAmbient α) :=
  ⟨fun x y ↦ ⟨x.val + y.val, by exact memTreeAmbient_add x.property y.property⟩⟩

instance instNegTreeAmbient : Neg (TreeAmbient α) :=
  ⟨fun x ↦ ⟨-x.val, by exact memTreeAmbient_neg x.property⟩⟩

instance instSubTreeAmbient : Sub (TreeAmbient α) :=
  ⟨fun x y ↦ ⟨x.val - y.val, by
    simpa [sub_eq_add_neg] using memTreeAmbient_add x.property (memTreeAmbient_neg y.property)⟩⟩

instance instSMulTreeAmbient : SMul ℝ (TreeAmbient α) :=
  ⟨fun c x ↦ ⟨c • x.val, by exact memTreeAmbient_smul c x.property⟩⟩

instance instAddCommGroupTreeAmbient : AddCommGroup (TreeAmbient α) where
  add_assoc x y z := Subtype.ext (funext fun s ↦ add_assoc (x.val s) (y.val s) (z.val s))
  zero_add x := Subtype.ext (funext fun s ↦ zero_add (x.val s))
  add_zero x := Subtype.ext (funext fun s ↦ add_zero (x.val s))
  add_comm x y := Subtype.ext (funext fun s ↦ add_comm (x.val s) (y.val s))
  neg_add_cancel x := Subtype.ext (funext fun s ↦ neg_add_cancel (x.val s))
  sub_eq_add_neg x y := Subtype.ext (funext fun s ↦ sub_eq_add_neg (x.val s) (y.val s))
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instModuleTreeAmbient : Module ℝ (TreeAmbient α) where
  one_smul x := Subtype.ext (funext fun s ↦ one_mul (x.val s))
  mul_smul a b x := Subtype.ext (funext fun s ↦ mul_assoc a b (x.val s))
  smul_zero a := Subtype.ext (funext fun _ ↦ mul_zero a)
  smul_add a x y := Subtype.ext (funext fun s ↦ mul_add a (x.val s) (y.val s))
  add_smul a b x := Subtype.ext (funext fun s ↦ add_mul a b (x.val s))
  zero_smul x := Subtype.ext (funext fun s ↦ zero_mul (x.val s))

/-- Coordinate evaluation of `0 : TreeAmbient α`. -/
@[simp] theorem treeAmbient_zero_apply (s : List α) : (0 : TreeAmbient α) s = 0 := rfl

/-- Coordinate evaluation of addition in `TreeAmbient`. -/
@[simp] theorem treeAmbient_add_apply (x y : TreeAmbient α) (s : List α) :
    (x + y) s = x s + y s := rfl

/-- Coordinate evaluation of subtraction in `TreeAmbient`. -/
@[simp] theorem treeAmbient_sub_apply (x y : TreeAmbient α) (s : List α) :
    (x - y) s = x s - y s := rfl

/-- Coordinate evaluation of scalar multiplication in `TreeAmbient`. -/
@[simp] theorem treeAmbient_smul_apply (c : ℝ) (x : TreeAmbient α) (s : List α) :
    (c • x) s = c * x s := rfl

instance instNormTreeAmbient : Norm (TreeAmbient α) := ⟨fun x ↦ treeAmbientNorm x.val⟩

/-- Norm formula for `TreeAmbient`. -/
theorem norm_treeAmbient_eq (x : TreeAmbient α) : ‖x‖ = treeAmbientNorm x.val := rfl

/-- Normed additive commutative group structure on `TreeAmbient`. -/
instance instNormedAddCommGroupTreeAmbient : NormedAddCommGroup (TreeAmbient α) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := norm
      map_zero' := by exact treeAmbientNorm_zero
      add_le' := fun x y ↦ by exact treeAmbientNorm_add_le x.property y.property
      neg' := fun x ↦ by exact treeAmbientNorm_neg x.property
      eq_zero_of_map_eq_zero' := fun x hx ↦ by
        exact Subtype.ext (funext fun s ↦
          abs_nonpos_iff.mp ((abs_apply_le_treeAmbientNorm x.property s).trans_eq hx)) }

/-- Normed real vector space structure on `TreeAmbient`. -/
instance instNormedSpaceTreeAmbient : NormedSpace ℝ (TreeAmbient α) where
  norm_smul_le c x := by
    rw [norm_treeAmbient_eq, norm_treeAmbient_eq, Real.norm_eq_abs]
    exact treeAmbientNorm_smul_le c x.property

/-- Pointwise evaluation on `TreeAmbient` is bounded in modulus by the ambient norm. -/
theorem abs_apply_le_norm_treeAmbient (x : TreeAmbient α) (s : List α) :
    |x s| ≤ ‖x‖ := by rw [norm_treeAmbient_eq]; exact abs_apply_le_treeAmbientNorm x.property s

/-- Completeness of `TreeAmbient` via pointwise Cauchy limits. -/
instance instCompleteSpaceTreeAmbient : CompleteSpace (TreeAmbient α) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcoord (s : List α) : ∃ l : ℝ, Tendsto (fun a ↦ u a s) atTop (𝓝 l) :=
    cauchySeq_tendsto_of_complete <|
      (show LipschitzWith 1 (fun z : TreeAmbient α ↦ z s) from fun x y ↦ by
        simp only [ENNReal.coe_one, one_mul, edist_dist, dist_eq_norm, Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal
          (treeAmbient_sub_apply x y s ▸ abs_apply_le_norm_treeAmbient (x - y) s))
      |>.uniformContinuous.comp_cauchySeq hu
  choose x hx using hcoord
  have htail (ε : ℝ) (hε : 0 < ε) :
      ∃ A : ℕ, ∀ a ≥ A, ∀ F : TreeAdmissible α, treeSegmentSqSum F.val (x - (u a).val) ≤ ε := by
    obtain ⟨A, hA⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨A, fun a ha F ↦ ?_⟩
    have htend : Tendsto (fun b ↦ treeSegmentSqSum F.val ((u b - u a).val)) atTop
        (𝓝 (treeSegmentSqSum F.val (x - (u a).val))) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp <| tendsto_finsetSum F.val fun S _ ↦
        ((continuous_pow 2).continuousAt.tendsto).comp
          (tendsto_finsetSum S fun s _ ↦ (hx s).sub tendsto_const_nhds)
    refine le_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop A] with b hb
    have hnorm : treeAmbientNorm (u b - u a).val ≤ ε := by
      rw [← norm_treeAmbient_eq, ← dist_eq_norm]; exact (hA b hb a ha).le
    exact (treeSegmentSqSum_le_treeAmbientNorm (u b -
        u a).property F.val F.property.1 F.property.2).trans hnorm
  obtain ⟨A₀, hA₀⟩ := htail 1 zero_lt_one
  have hx_mem : MemTreeAmbient x := by
    simpa [sub_add_cancel] using memTreeAmbient_add
      (memTreeAmbient_of_bound fun F hseg hdisj ↦ hA₀ A₀ le_rfl ⟨F, hseg, hdisj⟩) (u A₀).property
  let xAmb : TreeAmbient α := ⟨x, hx_mem⟩
  refine ⟨xAmb, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨A, hA⟩ := htail (ε / 2) (half_pos hε)
  refine ⟨A, fun a ha ↦ ?_⟩
  rw [dist_comm, dist_eq_norm, norm_treeAmbient_eq]
  have hle : treeAmbientNorm (xAmb - u a).val ≤ ε / 2 := ciSup_le (hA a ha)
  linarith

section Decidable

variable [DecidableEq α]

private lemma single_sqSum_le (s : List α) (c : ℝ) (F : Finset (Finset (List α)))
    (_ : ∀ S ∈ F, IsTreeSegment S) (hdisj : (F : Set (Finset (List α))).PairwiseDisjoint id) :
    treeSegmentSqSum F (fun u ↦ if u = s then c else 0) ≤ |c| := by
  classical
  by_cases hex : ∃ S ∈ F, s ∈ S
  · obtain ⟨S₀, hS₀_mem, hs_mem⟩ := hex
    have hsum_eq : ∑ S ∈ F, (∑ u ∈ S, if u = s then c else 0) ^ 2 = c ^ 2 := by
      rw [Finset.sum_eq_single S₀]
      · simp [hs_mem]
      · intro S hS hne
        have hs_not : s ∉ S := Finset.disjoint_right.mp (hdisj hS hS₀_mem hne) hs_mem
        simp [hs_not]
      · exact fun h ↦ absurd hS₀_mem h
    rw [treeSegmentSqSum_apply, hsum_eq, Real.sqrt_sq_eq_abs]
  · push Not at hex
    rw [treeSegmentSqSum_apply, Finset.sum_eq_zero fun S hS ↦ by simp [hex S hS], Real.sqrt_zero]
    exact abs_nonneg c

/-- Point mass `u ↦ if u = s then c else 0` at node `s : List α` in `TreeAmbient`. -/
@[expose] def treeSingle (s : List α) (c : ℝ) : TreeAmbient α :=
  ⟨fun u ↦ if u = s then c else 0, by exact memTreeAmbient_of_bound (single_sqSum_le s c)⟩

/-- Coordinate evaluation of `SequenceSpace.treeSingle`. -/
@[simp] theorem treeSingle_apply (s u : List α) (c : ℝ) :
    treeSingle s c u = if u = s then c else 0 := rfl

/-- Norm of a point mass `treeSingle s c` in `TreeAmbient`. -/
@[simp] theorem norm_treeSingle (s : List α) (c : ℝ) : ‖treeSingle s c‖ = |c| :=
  le_antisymm
    (norm_treeAmbient_eq _ ▸ ciSup_le fun F ↦ single_sqSum_le s c F.val F.property.1 F.property.2)
    (by simpa using abs_apply_le_norm_treeAmbient (treeSingle s c) s)

end Decidable

/-- **General `α`-ary James tree space** `TreeSpace α`, the norm closure of the real span of
`treeSingle s 1`. -/
@[expose] def TreeSpace (α : Type*) [DecidableEq α] : Type _ :=
  (Submodule.span ℝ (Set.range fun s : List α ↦ treeSingle s 1)).topologicalClosure

section TreeSpaceAPI

variable [DecidableEq α]

/-- Normed additive commutative group structure on `TreeSpace`. -/
instance instNormedAddCommGroupTreeSpace : NormedAddCommGroup (TreeSpace α) :=
  Submodule.normedAddCommGroup _

/-- Normed real vector space structure on `TreeSpace`. -/
instance instNormedSpaceTreeSpace : NormedSpace ℝ (TreeSpace α) := Submodule.normedSpace _

/-- Completeness of `TreeSpace` as a closed linear subspace of `TreeAmbient`. -/
instance instCompleteSpaceTreeSpace : CompleteSpace (TreeSpace α) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- Function coercion viewing `x : TreeSpace α` as a function `List α → ℝ`. -/
instance instFunLikeTreeSpace : FunLike (TreeSpace α) (List α) ℝ where
  coe x := x.val.val
  coe_injective _ _ h := Subtype.ext (Subtype.ext h)

/-- Coordinate evaluation of `0 : TreeSpace α`. -/
@[simp] theorem treeSpace_zero_apply (s : List α) : (0 : TreeSpace α) s = 0 := rfl

/-- Coordinate evaluation of addition in `TreeSpace`. -/
@[simp] theorem treeSpace_add_apply (x y : TreeSpace α) (s : List α) :
    (x + y) s = x s + y s := rfl

/-- Coordinate evaluation of subtraction in `TreeSpace`. -/
@[simp] theorem treeSpace_sub_apply (x y : TreeSpace α) (s : List α) :
    (x - y) s = x s - y s := rfl

/-- Coordinate evaluation of negation in `TreeSpace`. -/
@[simp] theorem treeSpace_neg_apply (x : TreeSpace α) (s : List α) :
    (-x) s = -(x s) := rfl

/-- Coordinate evaluation of scalar multiplication in `TreeSpace`. -/
@[simp] theorem treeSpace_smul_apply (c : ℝ) (x : TreeSpace α) (s : List α) :
    (c • x) s = c * x s := rfl

/-- Coordinate evaluation of a finite sum in `TreeSpace`. -/
theorem treeSpace_sum_apply {ι : Type*} (s : Finset ι) (f : ι → TreeSpace α)
    (u : List α) : (∑ i ∈ s, f i) u = ∑ i ∈ s, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, treeSpace_add_apply, ih]

/-- Extensionality for `TreeSpace` via node coordinates. -/
theorem treeSpace_ext {x y : TreeSpace α} (h : ∀ s : List α, x s = y s) : x = y :=
  DFunLike.ext x y h

/-- Norm formula for `TreeSpace` via `treeAmbientNorm`. -/
theorem norm_treeSpace_eq (x : TreeSpace α) : ‖x‖ = treeAmbientNorm x := rfl

/-- Any admissible family of dyadic segments bounds `treeSegmentSqSum F x` by `‖x‖`. -/
theorem treeSegmentSqSum_le_norm (x : TreeSpace α) (F : Finset (Finset (List α)))
    (hseg : ∀ S ∈ F, IsTreeSegment S)
    (hdisj : (F : Set (Finset (List α))).PairwiseDisjoint id) :
    treeSegmentSqSum F x ≤ ‖x‖ :=
  treeSegmentSqSum_le_treeAmbientNorm x.val.property F hseg hdisj

/-- Upper bound criterion for the norm on `TreeSpace`. -/
theorem norm_treeSpace_le_iff {x : TreeSpace α} {C : ℝ} :
    ‖x‖ ≤ C ↔ ∀ F : Finset (Finset (List α)),
      (∀ S ∈ F, IsTreeSegment S) → (F : Set (Finset (List α))).PairwiseDisjoint id →
      treeSegmentSqSum F x ≤ C := by
  refine ⟨fun h F hseg hdisj ↦ (treeSegmentSqSum_le_norm x F hseg hdisj).trans h, fun h ↦ ?_⟩
  rw [norm_treeSpace_eq, treeAmbientNorm_apply]
  exact ciSup_le fun F ↦ h F.val F.property.1 F.property.2

/-- Pointwise coordinate bound on `TreeSpace`. -/
theorem abs_apply_le_norm_treeSpace (x : TreeSpace α) (s : List α) : |x s| ≤ ‖x‖ :=
  abs_apply_le_norm_treeAmbient x.val s

/-- Every dyadic segment sum is bounded in modulus by the norm on `TreeSpace`. -/
theorem abs_segmentSum_le_norm_treeSpace (x : TreeSpace α) {S : Finset (List α)}
    (hS : IsTreeSegment S) : |∑ u ∈ S, x u| ≤ ‖x‖ := by
  have h := treeSegmentSqSum_le_norm x {S}
    (fun _ hT ↦ (Finset.mem_singleton.mp hT) ▸ hS)
    (by simp [Set.pairwiseDisjoint_singleton])
  simpa [treeSegmentSqSum, Real.sqrt_sq_eq_abs] using h

/-- Canonical unit node basis vector in `TreeSpace` at node `s : List α`. -/
@[expose] def treeBasisVec (s : List α) : TreeSpace α :=
  ⟨treeSingle s 1, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨s, rfl⟩)⟩

/-- Coordinate evaluation of `SequenceSpace.treeBasisVec`. -/
@[simp] theorem treeBasisVec_apply (s u : List α) :
    treeBasisVec s u = if u = s then 1 else 0 := rfl

/-- Every node vector `treeBasisVec s` has unit norm in `TreeSpace`. -/
@[simp] theorem norm_treeBasisVec (s : List α) : ‖treeBasisVec s‖ = 1 := by
  have h : ‖treeBasisVec s‖ = ‖treeSingle s 1‖ := rfl
  rw [h, norm_treeSingle, abs_one]

end TreeSpaceAPI

/-! ### Section 2: Infinite Tree Branches and Branch Functionals -/

/-- Prefix of length `n` along an infinite branch `γ : ℕ → α`. -/
def treeBranchNode (γ : ℕ → α) (n : ℕ) : List α := List.ofFn fun i : Fin n ↦ γ i

/-- Unapplied definitional formula for `SequenceSpace.treeBranchNode`. -/
theorem treeBranchNode_def : (treeBranchNode : (ℕ → α) → ℕ → List α) = fun γ n ↦
    List.ofFn fun i : Fin n ↦ γ i := by rfl

/-- Length of `treeBranchNode γ n`. -/
@[simp] theorem length_treeBranchNode (γ : ℕ → α) (n : ℕ) : (treeBranchNode γ n).length = n :=
  List.length_ofFn

/-- Injectivity of `treeBranchNode γ`. -/
theorem treeBranchNode_injective (γ : ℕ → α) : Function.Injective (treeBranchNode γ) :=
  fun _ _ h ↦ by simpa [length_treeBranchNode] using congrArg List.length h

/-- Prefix order along a branch matches the natural order on lengths. -/
theorem treeBranchNode_prefix_iff (γ : ℕ → α) {m n : ℕ} :
    treeBranchNode γ m <+: treeBranchNode γ n ↔ m ≤ n := by
  refine ⟨fun h ↦ by simpa using h.length_le, fun hmn ↦ ?_⟩
  refine ⟨List.ofFn (fun j : Fin (n - m) ↦ γ (m + j.val)),
    List.ext_getElem (by simp [treeBranchNode, hmn]) fun k _ _ ↦ ?_⟩
  by_cases hkm : k < m
  · rw [List.getElem_append_left (by simpa [treeBranchNode] using hkm)]; simp [treeBranchNode]
  · rw [List.getElem_append_right (by simpa [treeBranchNode] using Nat.le_of_not_lt hkm)]
    simp only [treeBranchNode, List.length_ofFn, List.getElem_ofFn]; congr 1; omega

/-- Every prefix of `treeBranchNode γ b` is `treeBranchNode γ u.length` with `u.length ≤ b`. -/
theorem eq_treeBranchNode_of_prefix (γ : ℕ → α) {b : ℕ} {u : List α}
    (hu : u <+: treeBranchNode γ b) : u = treeBranchNode γ u.length ∧ u.length ≤ b := by
  obtain ⟨r, hr⟩ := hu
  have hlen : u.length ≤ b := by
    have hl := congrArg List.length hr; simp only [List.length_append, length_treeBranchNode] at hl
    omega
  refine ⟨List.ext_getElem (length_treeBranchNode γ u.length).symm fun k hk1 _ ↦ ?_, hlen⟩
  have hget := congrArg (fun l : List α ↦ l[k]?) hr
  rw [List.getElem?_append_left hk1, List.getElem?_eq_getElem hk1,
    List.getElem?_eq_getElem
      (by rw [length_treeBranchNode]; omega : k < (treeBranchNode γ b).length)]
    at hget
  simpa [treeBranchNode] using Option.some.inj hget

section Decidable

variable [DecidableEq α]

/-- The nodes `{treeBranchNode γ k | a ≤ k ≤ b}` form a tree segment when `a ≤ b`. -/
theorem isTreeSegment_branchIcc (γ : ℕ → α) {a b : ℕ} (hab : a ≤ b) :
    IsTreeSegment ((Finset.Icc a b).image (treeBranchNode γ)) := by
  refine ⟨Finset.Nonempty.image (Finset.nonempty_Icc.mpr hab) _,
    treeBranchNode γ a, treeBranchNode γ b, (treeBranchNode_prefix_iff γ).mpr hab, fun u ↦ ?_⟩
  rw [Finset.mem_image]
  refine ⟨fun ⟨k, hk, hku⟩ ↦ ?_, fun ⟨hu1, hu2⟩ ↦ ?_⟩
  · subst hku; rw [Finset.mem_Icc] at hk
    exact ⟨(treeBranchNode_prefix_iff γ).mpr hk.1, (treeBranchNode_prefix_iff γ).mpr hk.2⟩
  · obtain ⟨hueq, hulen⟩ := eq_treeBranchNode_of_prefix γ hu2
    have ha_le : a ≤ u.length := by simpa [length_treeBranchNode] using hu1.length_le
    exact ⟨u.length, Finset.mem_Icc.mpr ⟨ha_le, hulen⟩, hueq.symm⟩

private lemma isTreeSegment_branchRange (γ : ℕ → α) (m : ℕ) :
    IsTreeSegment ((Finset.range (m + 1)).image (treeBranchNode γ)) := by
  have heq : Finset.range (m + 1) = Finset.Icc 0 m := by ext k; simp
  rw [heq]; exact isTreeSegment_branchIcc γ (Nat.zero_le m)

private lemma abs_branchPartialSum_le_norm (γ : ℕ → α) (N : ℕ) (x : TreeSpace α) :
    |∑ n ∈ Finset.range N, x (treeBranchNode γ n)| ≤ ‖x‖ := by
  rcases N with _ | m
  · simp
  · let S : Finset (List α) := (Finset.range (m + 1)).image (treeBranchNode γ)
    have hsum : ∑ u ∈ S, x u = ∑ n ∈ Finset.range (m + 1), x (treeBranchNode γ n) :=
      Finset.sum_image fun _ _ _ _ h ↦ treeBranchNode_injective γ h
    rw [← hsum]
    exact abs_segmentSum_le_norm_treeSpace x (isTreeSegment_branchRange γ m)

private lemma cauchySeq_branchPartialSum (γ : ℕ → α) (x : TreeSpace α) :
    CauchySeq (fun N : ℕ ↦ ∑ n ∈ Finset.range N, x (treeBranchNode γ n)) := by
  rw [Metric.cauchySeq_iff]; intro ε hε
  have hspan_const : ∀ y ∈ Submodule.span ℝ (Set.range fun s : List α ↦ treeSingle s 1),
      ∃ N₀ : ℕ, ∀ N ≥ N₀, (∑ n ∈ Finset.range N, y (treeBranchNode γ n)) =
        ∑ n ∈ Finset.range N₀, y (treeBranchNode γ n) := fun y hy ↦ by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨s, rfl⟩
      refine ⟨s.length + 1, fun N hN ↦
        (Finset.sum_subset (Finset.range_mono hN) fun n _ hn_not ↦ ?_).symm⟩
      rw [Finset.mem_range] at hn_not
      have hne : treeBranchNode γ n ≠ s := fun h ↦ by
        have := congrArg List.length h; rw [length_treeBranchNode] at this; omega
      simp [hne]
    · exact ⟨0, fun _ _ ↦ by simp⟩
    · rintro u v _ _ ⟨Nu, hNu⟩ ⟨Nv, hNv⟩
      refine ⟨max Nu Nv, fun N hN ↦ ?_⟩
      simp only [treeAmbient_add_apply, Finset.sum_add_distrib]
      rw [hNu N ((le_max_left _ _).trans hN), hNu (max Nu Nv) (le_max_left _ _),
        hNv N ((le_max_right _ _).trans hN), hNv (max Nu Nv) (le_max_right _ _)]
    · rintro c u _ ⟨Nu, hNu⟩
      refine ⟨Nu, fun N hN ↦ ?_⟩
      simp only [treeAmbient_smul_apply, ← Finset.mul_sum, hNu N hN]
  obtain ⟨y, hy_span, hy_dist⟩ := Metric.mem_closure_iff.mp x.property (ε / 3) (by positivity)
  obtain ⟨N₀, hN₀⟩ := hspan_const y hy_span
  let yJT : TreeSpace α := ⟨y, Submodule.le_topologicalClosure _ hy_span⟩
  have hxy : ‖x - yJT‖ < ε / 3 := by change ‖x.val - y‖ < ε / 3; simpa [dist_eq_norm] using hy_dist
  refine ⟨N₀, fun a ha b hb ↦ ?_⟩; rw [Real.dist_eq]
  have hdiff_a := abs_branchPartialSum_le_norm γ a (x - yJT)
  have hdiff_b := abs_branchPartialSum_le_norm γ b (x - yJT)
  have hy_ab : (∑ n ∈ Finset.range a, yJT (treeBranchNode γ n)) =
      ∑ n ∈ Finset.range b, yJT (treeBranchNode γ n) := (hN₀ a ha).trans (hN₀ b hb).symm
  simp only [treeSpace_sub_apply, Finset.sum_sub_distrib] at hdiff_a hdiff_b
  have htri : |(∑ n ∈ Finset.range a, x (treeBranchNode γ n)) -
      ∑ n ∈ Finset.range b, x (treeBranchNode γ n)| ≤
      |(∑ n ∈ Finset.range a, x (treeBranchNode γ n)) -
        ∑ n ∈ Finset.range a, yJT (treeBranchNode γ n)| +
      |(∑ n ∈ Finset.range b, x (treeBranchNode γ n)) -
        ∑ n ∈ Finset.range b, yJT (treeBranchNode γ n)| := by
    rw [hy_ab]
    exact (abs_sub_le _ _ _).trans_eq (by rw [abs_sub_comm (∑ n ∈ Finset.range b, yJT _)])
  linarith

private lemma tendsto_limUnder_branchPartialSum (γ : ℕ → α) (x : TreeSpace α) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, x (List.ofFn fun i : Fin n ↦ γ i)) atTop
      (𝓝 (limUnder atTop fun N : ℕ ↦ ∑ n ∈ Finset.range N, x (List.ofFn fun i : Fin n ↦ γ i))) := by
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_branchPartialSum γ x)
  change Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, x (treeBranchNode γ n)) atTop
    (𝓝 (limUnder atTop fun N : ℕ ↦ ∑ n ∈ Finset.range N, x (treeBranchNode γ n)))
  rwa [hL.limUnder_eq]

/-- Continuous linear **branch functional** on `TreeSpace` along `γ : ℕ → α`. -/
def treeBranchFunctional (γ : ℕ → α) : StrongDual ℝ (TreeSpace α) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        limUnder atTop fun N : ℕ ↦ ∑ n ∈ Finset.range N, x (List.ofFn fun i : Fin n ↦ γ i)
      map_add' := fun x y ↦ by
        have hxy : Tendsto (fun N : ℕ ↦
            ∑ n ∈ Finset.range N, (x + y) (List.ofFn fun i : Fin n ↦ γ i)) atTop
            (𝓝 ((limUnder atTop fun N : ℕ ↦
                ∑ n ∈ Finset.range N, x (List.ofFn fun i : Fin n ↦ γ i)) +
              limUnder atTop fun N : ℕ ↦
                ∑ n ∈ Finset.range N, y (List.ofFn fun i : Fin n ↦ γ i))) := by
          simpa [Finset.sum_add_distrib] using
            (tendsto_limUnder_branchPartialSum γ x).add (tendsto_limUnder_branchPartialSum γ y)
        exact hxy.limUnder_eq
      map_smul' := fun c x ↦ by
        have hcx : Tendsto (fun N : ℕ ↦
            ∑ n ∈ Finset.range N, (c • x) (List.ofFn fun i : Fin n ↦ γ i)) atTop
            (𝓝 (c * limUnder atTop fun N : ℕ ↦
              ∑ n ∈ Finset.range N, x (List.ofFn fun i : Fin n ↦ γ i))) := by
          simpa [← Finset.mul_sum] using (tendsto_limUnder_branchPartialSum γ x).const_mul c
        simpa [smul_eq_mul] using hcx.limUnder_eq }
    1 (fun x ↦ by
      rw [one_mul, Real.norm_eq_abs]
      exact le_of_tendsto (tendsto_limUnder_branchPartialSum γ x).abs
        (Filter.Eventually.of_forall fun N ↦ abs_branchPartialSum_le_norm γ N x))

/-- Evaluation formula for `PaperLib.SequenceSpace.treeBranchFunctional`. -/
theorem treeBranchFunctional_apply (γ : ℕ → α) (x : TreeSpace α) :
    treeBranchFunctional γ x =
      limUnder atTop fun N : ℕ ↦ ∑ n ∈ Finset.range N, x (List.ofFn fun i : Fin n ↦ γ i) :=
  (tendsto_limUnder_branchPartialSum γ x).limUnder_eq.symm

/-- Partial sums along the branch `γ` converge to `treeBranchFunctional γ x`. -/
theorem tendsto_treeBranchFunctional (γ : ℕ → α) (x : TreeSpace α) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, x (List.ofFn fun i : Fin n ↦ γ i))
      atTop (𝓝 (treeBranchFunctional γ x)) := tendsto_limUnder_branchPartialSum γ x

/-- Action of `treeBranchFunctional γ` on a node basis vector `treeBasisVec s`. -/
@[simp] theorem treeBranchFunctional_treeBasisVec (γ : ℕ → α) (s : List α) :
    treeBranchFunctional γ (treeBasisVec s) =
      if s = List.ofFn (fun i : Fin s.length ↦ γ i) then 1 else 0 := by
  refine tendsto_nhds_unique (tendsto_treeBranchFunctional γ (treeBasisVec s))
    (tendsto_atTop_of_eventually_const (i₀ := s.length + 1) fun N hN ↦ ?_)
  rw [Finset.sum_eq_single s.length]
  · simp [eq_comm]
  · intro n _ hne
    have hne_list : (List.ofFn fun i : Fin n ↦ γ i) ≠ s := fun h ↦
      hne (by simpa using congrArg List.length h)
    simp [hne_list]
  · exact fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot

/-- Every branch functional `treeBranchFunctional γ` has operator norm `1`. -/
@[simp] theorem norm_treeBranchFunctional (γ : ℕ → α) : ‖treeBranchFunctional γ‖ = 1 :=
  le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul, Real.norm_eq_abs]
      exact le_of_tendsto (tendsto_treeBranchFunctional γ x).abs
        (Filter.Eventually.of_forall fun N ↦ abs_branchPartialSum_le_norm γ N x))
    (by simpa using ContinuousLinearMap.le_opNorm (treeBranchFunctional γ) (treeBasisVec []))

/-- Distinct infinite branches induce branch functionals at norm distance at least `1`. -/
theorem one_le_norm_sub_treeBranchFunctional {γ₁ γ₂ : ℕ → α} (h : γ₁ ≠ γ₂) :
    1 ≤ ‖treeBranchFunctional γ₁ - treeBranchFunctional γ₂‖ := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp h
  let s : List α := List.ofFn fun i : Fin (k + 1) ↦ γ₁ i
  have hs1 : s = List.ofFn (fun i : Fin s.length ↦ γ₁ i) :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp [s]
  have hs2 : s ≠ List.ofFn (fun i : Fin s.length ↦ γ₂ i) := fun heq ↦ by
    have hget := congrArg (fun l : List α ↦ l[k]?) heq
    rw [List.getElem?_eq_getElem (by simp [s] : k < s.length),
      List.getElem?_eq_getElem (by simp [s] : k < (List.ofFn _).length)] at hget
    have hval := Option.some.inj hget
    simp only [s, List.getElem_ofFn] at hval; exact hk hval
  have hle := ContinuousLinearMap.le_opNorm
    (treeBranchFunctional γ₁ - treeBranchFunctional γ₂) (treeBasisVec s)
  rwa [sub_apply, treeBranchFunctional_treeBasisVec, treeBranchFunctional_treeBasisVec,
    ite_eq_left_iff.mpr (fun hnot ↦ absurd hs1 hnot),
    ite_eq_right_iff.mpr (fun hyes ↦ absurd hyes hs2),
    sub_zero, norm_one, norm_treeBasisVec, mul_one] at hle

end Decidable

/-! ### Section 3: Canonical Identification with `PaperLib.JamesTree` -/

private def finsuppToTreeSpace (f : PaperLib.DyadicTree →₀ ℝ) : TreeSpace Bool :=
  ∑ u ∈ f.support, f u • treeBasisVec u.toList

private lemma finsuppToTreeSpace_apply (f : PaperLib.DyadicTree →₀ ℝ) (s : List Bool) :
    finsuppToTreeSpace f s = f ⟨s⟩ := by
  rw [finsuppToTreeSpace, treeSpace_sum_apply]
  simp only [treeSpace_smul_apply, treeBasisVec_apply]
  by_cases hs : (⟨s⟩ : PaperLib.DyadicTree) ∈ f.support
  · rw [Finset.sum_eq_single ⟨s⟩]
    · simp
    · intro u _ hus
      have hne : s ≠ u.toList := fun h ↦ hus (PaperLib.DyadicTree.ext h.symm)
      simp [hne]
    · exact fun h ↦ absurd hs h
  · have hf0 : f ⟨s⟩ = 0 := Finsupp.notMem_support_iff.mp hs
    rw [hf0, Finset.sum_eq_zero]
    intro u _
    have hne : s ≠ u.toList := fun h ↦ hs (PaperLib.DyadicTree.ext h ▸ ‹_›)
    simp [hne]

private lemma finsuppToTreeSpace_add (f g : PaperLib.DyadicTree →₀ ℝ) :
    finsuppToTreeSpace (f + g) = finsuppToTreeSpace f + finsuppToTreeSpace g :=
  treeSpace_ext fun s ↦ by simp [finsuppToTreeSpace_apply]

private lemma finsuppToTreeSpace_smul (c : ℝ) (f : PaperLib.DyadicTree →₀ ℝ) :
    finsuppToTreeSpace (c • f) = c • finsuppToTreeSpace f :=
  treeSpace_ext fun s ↦ by simp [finsuppToTreeSpace_apply]

private lemma finsuppSegmentSum_toDyadicSet (f : PaperLib.DyadicTree →₀ ℝ)
    (S : Finset (List Bool)) :
    PaperLib.finsuppSegmentSum f {u : PaperLib.DyadicTree | u.toList ∈ S} = ∑ s ∈ S, f ⟨s⟩ := by
  classical
  rw [PaperLib.finsuppSegmentSum_def]
  change ∑ u ∈ f.support with u.toList ∈ S, f u = ∑ s ∈ S, f ⟨s⟩
  have h1 : ∑ u ∈ f.support with u.toList ∈ S, f u =
      ∑ u ∈ f.support, if u.toList ∈ S then f u else 0 := by
    rw [Finset.sum_filter]
  rw [h1]
  have h2 : ∑ s ∈ S, f ⟨s⟩ =
      ∑ s ∈ S, if (⟨s⟩ : PaperLib.DyadicTree) ∈ f.support then f ⟨s⟩ else 0 := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs with h
    · rfl
    · exact Finsupp.notMem_support_iff.mp h
  rw [h2]
  let A := f.support.filter (fun u : PaperLib.DyadicTree ↦ u.toList ∈ S)
  let B := S.filter (fun s : List Bool ↦ (⟨s⟩ : PaperLib.DyadicTree) ∈ f.support)
  calc ∑ u ∈ f.support, (if u.toList ∈ S then f u else 0)
      = ∑ u ∈ A, f u := (Finset.sum_filter _ _).symm
    _ = ∑ s ∈ B, f ⟨s⟩ := by
        refine Finset.sum_bij (fun u _ ↦ u.toList) ?_ ?_ ?_ ?_
        · intro u hu
          rcases Finset.mem_filter.mp hu with ⟨hu1, hu2⟩
          exact Finset.mem_filter.mpr ⟨hu2, by simpa using hu1⟩
        · intro u₁ _ u₂ _ h
          exact PaperLib.DyadicTree.ext h
        · intro s hs
          rcases Finset.mem_filter.mp hs with ⟨hs1, hs2⟩
          exact ⟨⟨s⟩, Finset.mem_filter.mpr ⟨hs2, hs1⟩, rfl⟩
        · intro u _; rfl
    _ = ∑ s ∈ S, if (⟨s⟩ : PaperLib.DyadicTree) ∈ f.support then f ⟨s⟩ else 0 :=
        Finset.sum_filter _ _

private lemma treeSegmentSqSum_le_finsuppNormSq (f : PaperLib.DyadicTree →₀ ℝ)
    (F : Finset (Finset (List Bool))) (hseg : ∀ S ∈ F, IsTreeSegment S)
    (hdisj : (F : Set (Finset (List Bool))).PairwiseDisjoint id) :
    treeSegmentSqSum F (fun s ↦ f ⟨s⟩) ≤ Real.sqrt (PaperLib.finsuppNormSq f) := by
  classical
  let toSeg : Finset (List Bool) → Set PaperLib.DyadicTree :=
    fun S ↦ {u : PaperLib.DyadicTree | u.toList ∈ S}
  have htoSeg_inj : Set.InjOn toSeg (F : Set (Finset (List Bool))) := by
    intro S₁ hS₁ S₂ hS₂ heq
    by_contra hne
    have hd : Disjoint S₁ S₂ := hdisj hS₁ hS₂ hne
    obtain ⟨s₀, hs₀⟩ := (hseg S₁ hS₁).1
    have hmem2 : (⟨s₀⟩ : PaperLib.DyadicTree) ∈ toSeg S₂ := heq ▸ hs₀
    exact (Finset.disjoint_left.mp hd) hs₀ hmem2
  let P : PaperLib.TreePartition :=
    { segments := (F.image toSeg : Set (Set PaperLib.DyadicTree))
      isSegment_mem := by
        intro T hT
        rw [Finset.mem_coe, Finset.mem_image] at hT
        rcases hT with ⟨S, hS, rfl⟩
        obtain ⟨_, a, b, _, hmem⟩ := hseg S hS
        refine ⟨fun u hu v hv ↦ ?_, fun u hu v hv w huw hwv ↦ ?_⟩
        · have hub : u.toList <+: b := (hmem u.toList).mp hu |>.2
          have hvb : v.toList <+: b := (hmem v.toList).mp hv |>.2
          exact prefix_total_of_prefix_same hub hvb
        · have hau : a <+: u.toList := (hmem u.toList).mp hu |>.1
          have hvb : v.toList <+: b := (hmem v.toList).mp hv |>.2
          exact (hmem w.toList).mpr ⟨hau.trans huw, hwv.trans hvb⟩
      nonempty_mem := by
        intro T hT
        rw [Finset.mem_coe, Finset.mem_image] at hT
        rcases hT with ⟨S, hS, rfl⟩
        obtain ⟨s₀, hs₀⟩ := (hseg S hS).1
        exact ⟨⟨s₀⟩, hs₀⟩
      pairwiseDisjoint := by
        intro T₁ hT₁ T₂ hT₂ hne
        rw [Finset.mem_coe, Finset.mem_image] at hT₁ hT₂
        rcases hT₁ with ⟨S₁, hS₁, rfl⟩
        rcases hT₂ with ⟨S₂, hS₂, rfl⟩
        have hneS : S₁ ≠ S₂ := fun h ↦ hne (congrArg toSeg h)
        have hd := hdisj hS₁ hS₂ hneS
        rw [Set.disjoint_left]
        intro u hu₁ hu₂
        exact (Finset.disjoint_left.mp hd) hu₁ hu₂ }
  have hsum : ∑ S ∈ F, (∑ s ∈ S, f ⟨s⟩) ^ 2 = PaperLib.finsuppPartitionNormSq f P := by
    rw [PaperLib.finsuppPartitionNormSq_def]
    have hts : (∑' T : P.segments, (PaperLib.finsuppSegmentSum f T.val) ^ 2) =
        ∑ T ∈ F.image toSeg, (PaperLib.finsuppSegmentSum f T) ^ 2 := by
      have h1 : (∑' T : P.segments, (PaperLib.finsuppSegmentSum f T.val) ^ 2) =
          ∑ T ∈ (F.image toSeg).attach, (PaperLib.finsuppSegmentSum f T.val) ^ 2 := by
        simp [P]
      exact h1.trans (Finset.sum_attach (F.image toSeg) fun T ↦
        (PaperLib.finsuppSegmentSum f T) ^ 2)
    rw [hts, Finset.sum_image (fun S₁ h₁ S₂ h₂ h ↦ htoSeg_inj h₁ h₂ h)]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [finsuppSegmentSum_toDyadicSet]
  rw [treeSegmentSqSum_apply, hsum]
  exact Real.sqrt_le_sqrt (PaperLib.finsuppPartitionNormSq_le_finsuppNormSq f P)

private lemma finsuppPartitionNormSq_le_norm_sq (f : PaperLib.DyadicTree →₀ ℝ)
    (P : PaperLib.TreePartition) :
    PaperLib.finsuppPartitionNormSq f P ≤ ‖finsuppToTreeSpace f‖ ^ 2 := by
  classical
  let A := PaperLib.activeSegFinset P f.support
  have hseg_exists : ∀ S ∈ A, ∃ a b : PaperLib.DyadicTree, a ∈ S.val ∧ b ∈ S.val ∧ a ≤ b ∧
      ∀ u, u ∈ f.support → u ∈ S.val → a ≤ u ∧ u ≤ b := by
    intro S hS
    have hne : (f.support.filter (· ∈ S.val)).Nonempty := by
      obtain ⟨u, huS, huf⟩ := (PaperLib.mem_activeSegFinset.mp hS)
      exact ⟨u, Finset.mem_filter.mpr ⟨huf, huS⟩⟩
    obtain ⟨a, haF, ha_min⟩ :=
      Finset.exists_min_image (f.support.filter (· ∈ S.val)) PaperLib.DyadicTree.depth hne
    obtain ⟨b, hbF, hb_max⟩ :=
      Finset.exists_max_image (f.support.filter (· ∈ S.val)) PaperLib.DyadicTree.depth hne
    have haS : a ∈ S.val := (Finset.mem_filter.mp haF).2
    have hbS : b ∈ S.val := (Finset.mem_filter.mp hbF).2
    have hsegS := P.isSegment_mem S.val S.property
    have hle : ∀ u v : PaperLib.DyadicTree, u ∈ S.val → v ∈ S.val →
        u.depth ≤ v.depth → u ≤ v := fun u v hu hv hdep ↦ by
      rw [PaperLib.DyadicTree.depth_def, PaperLib.DyadicTree.depth_def] at hdep
      rcases hsegS.le_or_le hu hv with huv | hvu
      · exact huv
      · have hlen : v.toList.length ≤ u.toList.length := List.IsPrefix.length_le hvu
        have heq : v.toList.length = u.toList.length := Nat.le_antisymm hlen hdep
        have hveq : v = u :=
          PaperLib.DyadicTree.ext (List.IsPrefix.eq_of_length hvu heq)
        exact hveq ▸ le_rfl
    refine ⟨a, b, haS, hbS, hle a b haS hbS (ha_min b hbF), fun u huf huS ↦ ?_⟩
    have huF : u ∈ f.support.filter (· ∈ S.val) := Finset.mem_filter.mpr ⟨huf, huS⟩
    exact ⟨hle a u haS huS (ha_min u huF), hle u b huS hbS (hb_max u huF)⟩
  let seg (S : P.segments) : Finset (List Bool) :=
    if hS : S ∈ A then
      let a := (hseg_exists S hS).choose
      let b := (hseg_exists S hS).choose_spec.choose
      ((Finset.range (b.toList.length + 1)).image fun k ↦ b.toList.take k).filter
        (fun u ↦ a.toList <+: u)
    else ∅
  have hseg_mem_iff : ∀ S (hS : S ∈ A) (u : List Bool),
      u ∈ seg S ↔
        (hseg_exists S hS).choose.toList <+: u ∧
        u <+: (hseg_exists S hS).choose_spec.choose.toList := by
    intro S hS u
    simp only [seg, hS, ↓reduceDIte, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨k, _, rfl⟩, hau⟩
      exact ⟨hau, List.take_prefix k _⟩
    · rintro ⟨hau, hub⟩
      refine ⟨⟨u.length, Nat.lt_succ_of_le (List.IsPrefix.length_le hub), ?_⟩, hau⟩
      exact (prefix_iff_take_eq.mp hub).2
  have hseg_isTree : ∀ S ∈ A, IsTreeSegment (seg S) := fun S hS ↦ by
    have hspec := (hseg_exists S hS).choose_spec.choose_spec
    let a := (hseg_exists S hS).choose
    let b := (hseg_exists S hS).choose_spec.choose
    refine ⟨⟨a.toList, (hseg_mem_iff S hS a.toList).mpr ⟨List.prefix_refl _, hspec.2.2.1⟩⟩,
      a.toList, b.toList, hspec.2.2.1, fun u ↦ hseg_mem_iff S hS u⟩
  have hseg_sub : ∀ S (hS : S ∈ A) (s : List Bool), s ∈ seg S →
      (⟨s⟩ : PaperLib.DyadicTree) ∈ S.val := fun S hS s hs ↦ by
    have hspec := (hseg_exists S hS).choose_spec.choose_spec
    obtain ⟨hau, hub⟩ := (hseg_mem_iff S hS s).mp hs
    exact (P.isSegment_mem S.val S.property).mem_of_le hspec.1 hspec.2.1 hau hub
  have hseg_inj : Set.InjOn seg (A : Set P.segments) := fun S₁ h₁ S₂ h₂ heq ↦ by
    by_contra hne
    obtain ⟨s₀, hs₀⟩ := (hseg_isTree S₁ h₁).1
    have hs1 : (⟨s₀⟩ : PaperLib.DyadicTree) ∈ S₁.val := hseg_sub S₁ h₁ s₀ hs₀
    have hs2 : (⟨s₀⟩ : PaperLib.DyadicTree) ∈ S₂.val := hseg_sub S₂ h₂ s₀ (heq ▸ hs₀)
    have hd := P.pairwiseDisjoint S₁.property S₂.property (fun h ↦ hne (Subtype.ext h))
    exact Set.disjoint_left.mp hd hs1 hs2
  have hseg_sum : ∀ S (hS : S ∈ A),
      PaperLib.finsuppSegmentSum f S.val = ∑ s ∈ seg S, finsuppToTreeSpace f s := by
    intro S hS
    simp only [finsuppToTreeSpace_apply]
    have hspec := (hseg_exists S hS).choose_spec.choose_spec
    rw [PaperLib.finsuppSegmentSum_def]
    let F2 := (seg S).filter (fun s : List Bool ↦ (⟨s⟩ : PaperLib.DyadicTree) ∈ f.support)
    have hF2_eq : ∑ s ∈ seg S, f ⟨s⟩ = ∑ s ∈ F2, f ⟨s⟩ := by
      have : ∑ s ∈ seg S, f ⟨s⟩ =
          ∑ s ∈ seg S, if (⟨s⟩ : PaperLib.DyadicTree) ∈ f.support then f ⟨s⟩ else 0 := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        split_ifs with hs
        · rfl
        · exact Finsupp.notMem_support_iff.mp hs
      rw [this, ← Finset.sum_filter]
    rw [hF2_eq]
    refine Finset.sum_bij (fun u _ ↦ u.toList) ?_ ?_ ?_ ?_
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huf, huS⟩
      obtain ⟨hau, hub⟩ := hspec.2.2.2 u huf huS
      exact Finset.mem_filter.mpr
        ⟨(hseg_mem_iff S hS u.toList).mpr ⟨hau, hub⟩, by simpa using huf⟩
    · intro u₁ _ u₂ _ h; exact PaperLib.DyadicTree.ext h
    · intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hs_seg, hs_supp⟩
      exact ⟨⟨s⟩, Finset.mem_filter.mpr ⟨hs_supp, hseg_sub S hS s hs_seg⟩, rfl⟩
    · intro u _; rfl
  have hbound : treeSegmentSqSum (A.image seg) (finsuppToTreeSpace f) ≤ ‖finsuppToTreeSpace f‖ := by
    refine treeSegmentSqSum_le_norm (finsuppToTreeSpace f) (A.image seg) ?_ ?_
    · intro T hT
      rw [Finset.mem_image] at hT
      rcases hT with ⟨S, hS, rfl⟩
      exact hseg_isTree S hS
    · intro T₁ hT₁ T₂ hT₂ hne
      rw [Finset.mem_coe, Finset.mem_image] at hT₁ hT₂
      rcases hT₁ with ⟨S₁, h₁, rfl⟩
      rcases hT₂ with ⟨S₂, h₂, rfl⟩
      have hneS : S₁ ≠ S₂ := fun h ↦ hne (congrArg seg h)
      rw [Function.onFun, Function.id_def, Finset.disjoint_left]
      intro s hs₁ hs₂
      exact Set.disjoint_left.mp (P.pairwiseDisjoint S₁.property S₂.property (fun h ↦ hneS
          (Subtype.ext h)))
        (hseg_sub S₁ h₁ s hs₁) (hseg_sub S₂ h₂ s hs₂)
  have hpart : PaperLib.finsuppPartitionNormSq f P =
      ∑ T ∈ A.image seg, (∑ s ∈ T, finsuppToTreeSpace f s) ^ 2 := by
    rw [PaperLib.finsuppPartitionNormSq_eq_sum,
      Finset.sum_image (fun S₁ h₁ S₂ h₂ h ↦ hseg_inj h₁ h₂ h)]
    exact Finset.sum_congr rfl fun S hS ↦ by rw [hseg_sum S hS]
  have hsqrt : Real.sqrt (PaperLib.finsuppPartitionNormSq f P) ≤ ‖finsuppToTreeSpace f‖ := by
    rw [hpart, ← treeSegmentSqSum_apply]; exact hbound
  calc PaperLib.finsuppPartitionNormSq f P
      = (Real.sqrt (PaperLib.finsuppPartitionNormSq f P)) ^ 2 :=
        (Real.sq_sqrt (PaperLib.finsuppPartitionNormSq_nonneg f P)).symm
    _ ≤ ‖finsuppToTreeSpace f‖ ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2

private lemma norm_finsuppToTreeSpace (f : PaperLib.DyadicTree →₀ ℝ) :
    ‖finsuppToTreeSpace f‖ = Real.sqrt (PaperLib.finsuppNormSq f) := by
  refine le_antisymm ?_ ?_
  · rw [norm_treeSpace_le_iff]
    intro F hseg hdisj
    have hfun : (finsuppToTreeSpace f : List Bool → ℝ) = fun s ↦ f ⟨s⟩ :=
      funext (finsuppToTreeSpace_apply f)
    rw [hfun]
    exact treeSegmentSqSum_le_finsuppNormSq f F hseg hdisj
  · refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
    rw [PaperLib.finsuppNormSq_def]
    exact ciSup_le fun P ↦ finsuppPartitionNormSq_le_norm_sq f P

private def preToTreeSpace : PaperLib.PreJamesTree →ₗᵢ[ℝ] TreeSpace Bool where
  toFun x := finsuppToTreeSpace x.toFinsupp
  map_add' x y := finsuppToTreeSpace_add x.toFinsupp y.toFinsupp
  map_smul' c x := finsuppToTreeSpace_smul c x.toFinsupp
  norm_map' x := by
    rw [PaperLib.PreJamesTree.norm_def]
    exact norm_finsuppToTreeSpace x.toFinsupp

private def jamesTreeToTreeSpace : PaperLib.JamesTree →ₗᵢ[ℝ] TreeSpace Bool :=
  preToTreeSpace.fromCompletion.comp PaperLib.JamesTree.toComplEquiv.toLinearIsometry

private lemma jamesTreeToTreeSpace_ofFinsupp (f : PaperLib.DyadicTree →₀ ℝ) :
    jamesTreeToTreeSpace (PaperLib.JamesTree.ofFinsupp f) = finsuppToTreeSpace f := by
  dsimp [jamesTreeToTreeSpace]
  rw [PaperLib.JamesTree.ofFinsupp_def]
  exact LinearIsometry.fromCompletion_apply_coe preToTreeSpace ⟨f⟩

private lemma jamesTreeToTreeSpace_surjective :
    Function.Surjective jamesTreeToTreeSpace := by
  have hclosed : IsClosed (Set.range jamesTreeToTreeSpace) :=
    jamesTreeToTreeSpace.isometry.antilipschitzWith.isClosed_range
      jamesTreeToTreeSpace.isometry.uniformContinuous
  let R : Submodule ℝ (TreeSpace Bool) := LinearMap.range jamesTreeToTreeSpace.toLinearMap
  have hR_closed : IsClosed (R : Set (TreeSpace Bool)) := hclosed
  have hbasis_mem : ∀ s : List Bool, treeBasisVec s ∈ R := fun s ↦ by
    refine ⟨PaperLib.JamesTree.basisVec ⟨s⟩, ?_⟩
    change jamesTreeToTreeSpace (PaperLib.JamesTree.basisVec ⟨s⟩) = treeBasisVec s
    rw [PaperLib.JamesTree.basisVec_def, jamesTreeToTreeSpace_ofFinsupp]
    exact treeSpace_ext fun u ↦ by
      rw [finsuppToTreeSpace_apply, treeBasisVec_apply, Finsupp.single_apply]
      by_cases hus : u = s
      · subst hus; simp
      · simp [hus, PaperLib.DyadicTree.ext_iff]
  have hspan_le : Submodule.span ℝ (Set.range (treeBasisVec : List Bool → TreeSpace Bool)) ≤ R :=
    Submodule.span_le.mpr (by rintro _ ⟨s, rfl⟩; exact hbasis_mem s)
  have hdense : Dense (Submodule.span ℝ
      (Set.range (treeBasisVec : List Bool → TreeSpace Bool)) : Set (TreeSpace Bool)) := by
    intro x
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hx : x.val ∈ ((Submodule.span ℝ
        (Set.range fun s : List Bool ↦ treeSingle s 1)).topologicalClosure :
          Set (TreeAmbient Bool)) := x.property
    rw [Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hx
    obtain ⟨y, hy_span, hy_dist⟩ := hx ε hε
    let incl : TreeSpace Bool →ₗ[ℝ] TreeAmbient Bool := Submodule.subtype _
    have hincl_span : y ∈ Submodule.map incl
        (Submodule.span ℝ (Set.range (treeBasisVec : List Bool → TreeSpace Bool))) := by
      rw [Submodule.map_span]
      have himg : incl '' Set.range (treeBasisVec : List Bool → TreeSpace Bool) =
          Set.range (fun s : List Bool ↦ treeSingle s 1) := by
        ext z
        simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
        constructor <;> rintro ⟨s, rfl⟩ <;> exact ⟨s, rfl⟩
      rwa [himg]
    rcases hincl_span with ⟨y0, hy0_span, rfl⟩
    exact ⟨y0, hy0_span, hy_dist⟩
  have hR_top : R = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact hR_closed.closure_subset (closure_mono (show (Submodule.span ℝ
      (Set.range (treeBasisVec : List Bool → TreeSpace Bool)) : Set (TreeSpace Bool)) ⊆ R from
        hspan_le) (hdense x))
  intro y
  have hy : y ∈ R := hR_top.symm ▸ Submodule.mem_top
  exact LinearMap.mem_range.mp hy

/-- Canonical linear isometric equivalence identifying `TreeSpace Bool` with
`PaperLib.JamesTree`. -/
def treeSpaceBoolEquivJamesTree : TreeSpace Bool ≃ₗᵢ[ℝ] PaperLib.JamesTree :=
  (LinearIsometryEquiv.ofSurjective jamesTreeToTreeSpace jamesTreeToTreeSpace_surjective).symm

/-- Coordinate compatibility of `treeSpaceBoolEquivJamesTree` on `PaperLib.DyadicTree`. -/
@[simp] theorem treeSpaceBoolEquivJamesTree_apply (x : TreeSpace Bool) (u : PaperLib.DyadicTree) :
    treeSpaceBoolEquivJamesTree x u = x u.toList := by
  obtain ⟨y, rfl⟩ := jamesTreeToTreeSpace_surjective x
  have hleft : treeSpaceBoolEquivJamesTree (jamesTreeToTreeSpace y) = y :=
    (LinearIsometryEquiv.ofSurjective jamesTreeToTreeSpace
      jamesTreeToTreeSpace_surjective).symm_apply_apply y
  rw [hleft]
  refine PaperLib.JamesTree.induction_on y
    (p := fun z ↦ z u = (jamesTreeToTreeSpace z) u.toList) ?_ fun f ↦ ?_
  · have hc1 : Continuous (fun z : PaperLib.JamesTree ↦ z u) :=
      (PaperLib.JamesTree.coordCLM u).continuous
    have hc2 : Continuous (fun z : PaperLib.JamesTree ↦ (jamesTreeToTreeSpace z) u.toList) := by
      have hlip : LipschitzWith 1 (fun z : TreeSpace Bool ↦ z u.toList) := fun a b ↦ by
        simp only [ENNReal.coe_one, one_mul, edist_dist, dist_eq_norm, Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal
          (treeSpace_sub_apply a b u.toList ▸ abs_apply_le_norm_treeSpace (a - b) u.toList)
      exact hlip.continuous.comp jamesTreeToTreeSpace.continuous
    exact isClosed_eq hc1 hc2
  · rw [jamesTreeToTreeSpace_ofFinsupp, finsuppToTreeSpace_apply,
      PaperLib.JamesTree.ofFinsupp_apply]

/-- Inverse coordinate compatibility of `treeSpaceBoolEquivJamesTree` on `List Bool`. -/
@[simp] theorem treeSpaceBoolEquivJamesTree_symm_apply (x : PaperLib.JamesTree) (s : List Bool) :
    treeSpaceBoolEquivJamesTree.symm x s = x ⟨s⟩ := by
  have h := treeSpaceBoolEquivJamesTree_apply (treeSpaceBoolEquivJamesTree.symm x) ⟨s⟩
  simpa using h.symm

/-- Basis vector compatibility of `treeSpaceBoolEquivJamesTree`. -/
@[simp] theorem treeSpaceBoolEquivJamesTree_treeBasisVec (s : List Bool) :
    treeSpaceBoolEquivJamesTree (treeBasisVec s) = PaperLib.JamesTree.basisVec ⟨s⟩ := by
  ext u
  rw [treeSpaceBoolEquivJamesTree_apply, treeBasisVec_apply, PaperLib.JamesTree.basisVec_apply]
  by_cases h : u.toList = s
  · simp [h, PaperLib.DyadicTree.ext_iff]
  · simp [h, PaperLib.DyadicTree.ext_iff]

/-- Inverse basis vector compatibility of `treeSpaceBoolEquivJamesTree`. -/
@[simp] theorem treeSpaceBoolEquivJamesTree_symm_basisVec (u : PaperLib.DyadicTree) :
    treeSpaceBoolEquivJamesTree.symm (PaperLib.JamesTree.basisVec u) = treeBasisVec u.toList := by
  rw [← treeSpaceBoolEquivJamesTree_treeBasisVec u.toList,
    treeSpaceBoolEquivJamesTree.symm_apply_apply]

end PaperLib.SequenceSpace

end
