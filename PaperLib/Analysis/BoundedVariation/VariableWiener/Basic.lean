module

public import PaperLib.Analysis.BoundedVariation.PVariation.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Variable-Exponent Wiener Bounded Variation (`WBV_{p(·)}`)

Variable-exponent Wiener bounded variation on compact intervals `[a, b]`: finite strictly
increasing partitions, harmonic-mean subinterval exponents
$$p(c, d) = \left( \frac{1}{d - c} \int_c^d \frac{\mathrm{d}x}{p(x)} \right)^{-1},$$
and the modular variable-exponent Wiener variation `eVarWBV` in `ℝ≥0∞`.

## Main declarations

- `VariableWiener.Partition`: finite strictly increasing partitions of `[a, b]` (`single`, `append`,
  `ofFinset`, `refine`, `sum_append`, `sum_abs_le_refine`).
- `VariableWiener.harmonicMeanExp`: harmonic-mean exponent on `[c, d]`, integrability of `p⁻¹`
  (`intervalIntegrable_inv_of_ae_one_le`), bounds (`one_le_harmonicMeanExp`,
  `harmonicMeanExp_const`, `harmonicMeanExp_le_of_ae_le`, `le_harmonicMeanExp_of_ae_le`,
  `harmonicMeanExp_le_of_ae_le_const`), and bracketing (`exists_le_average_le`,
  `exists_le_harmonicMeanExp_le`).
- `VariableWiener.eVarWBV`, `VariableWiener.varWBV`, `VariableWiener.HasFiniteVarWBV`: modular
  variable-exponent Wiener variation, real variation, finiteness predicate, invariance, convexity
  (`eVarWBV_convex_le`), scalar contraction (`eVarWBV_smul_le`), superadditivity (`eVarWBV_add_le`),
  monotonicity (`eVarWBV_mono_left`, `eVarWBV_mono_right`, `eVarWBV_mono`), lower semicontinuity
  (`eVarWBV_le_of_tendsto`), and bridges to constant-exponent Wiener $p$-variation
  (`eVarWBV_const_eq_ePVariationOn`, `ePVariationOn_le_eVarWBV_of_ae_le`,
  `ePVariationOn_le_eVarWBV_of_dist_le_one`).

## References

* Ani Ozbetelashvili, Shalva Zviadadze, *On the generalized Wiener bounded variation spaces with
  p-variable*, arXiv:2201.11537 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace VariableWiener

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Partitions of `[a, b]` -/

/-- A finite strictly increasing partition of `[a, b]` into `n ≥ 1` subintervals. -/
structure Partition (a b : ℝ) where
  /-- Number of subintervals in the partition (at least `1`). -/
  n : ℕ
  /-- Positivity of the number of subintervals. -/
  hn : 0 < n
  /-- Strictly increasing sequence of `n + 1` partition points from `a` to `b`. -/
  pts : Fin (n + 1) → ℝ
  /-- Strict monotonicity of the partition points. -/
  strictMono : StrictMono pts
  /-- The initial point equals `a`. -/
  left_eq : pts 0 = a
  /-- The terminal point equals `b`. -/
  right_eq : pts ⟨n, Nat.lt_succ_self n⟩ = b

namespace Partition

/-- Extensionality for `Partition a b`: equal counts and equal points imply equality. -/
@[ext (iff := false)]
theorem ext {a b : ℝ} {P₁ P₂ : Partition a b} (hn : P₁.n = P₂.n)
    (hpts : ∀ i : Fin (P₁.n + 1), P₁.pts i = P₂.pts ⟨i.val, hn ▸ i.isLt⟩) : P₁ = P₂ := by
  rcases P₁ with ⟨n₁, hn₁, pts₁, sm₁, l₁, r₁⟩; rcases P₂ with ⟨n₂, hn₂, pts₂, sm₂, l₂, r₂⟩
  dsimp only at hn hpts; subst hn
  have h : pts₁ = pts₂ := funext hpts
  subst h; rfl

/-- Extensionality equivalence for `Partition a b`. -/
theorem ext_iff {a b : ℝ} {P₁ P₂ : Partition a b} :
    P₁ = P₂ ↔ ∃ hn : P₁.n = P₂.n,
      ∀ i : Fin (P₁.n + 1), P₁.pts i = P₂.pts ⟨i.val, hn ▸ i.isLt⟩ :=
  ⟨fun h ↦ h ▸ ⟨rfl, fun _ ↦ rfl⟩, fun ⟨hn, hpts⟩ ↦ ext hn hpts⟩

/-- Left endpoint of the `k`-th subinterval of `P`. -/
def left {a b : ℝ} (P : Partition a b) (k : Fin P.n) : ℝ := P.pts k.castSucc

/-- Unfolding of `Partition.left`. -/
theorem left_def {a b : ℝ} (P : Partition a b) (k : Fin P.n) :
    P.left k = P.pts k.castSucc := rfl

/-- Right endpoint of the `k`-th subinterval of `P`. -/
def right {a b : ℝ} (P : Partition a b) (k : Fin P.n) : ℝ := P.pts k.succ

/-- Unfolding of `Partition.right`. -/
theorem right_def {a b : ℝ} (P : Partition a b) (k : Fin P.n) :
    P.right k = P.pts k.succ := rfl

/-- Every subinterval of `P` has strictly ordered endpoints `P.left k < P.right k`. -/
theorem left_lt_right {a b : ℝ} (P : Partition a b) (k : Fin P.n) : P.left k < P.right k :=
  P.strictMono (Fin.castSucc_lt_succ (i := k))

/-- Every subinterval of `P` has ordered endpoints `P.left k ≤ P.right k`. -/
theorem left_le_right {a b : ℝ} (P : Partition a b) (k : Fin P.n) : P.left k ≤ P.right k :=
  (P.left_lt_right k).le

/-- Every partition point lies in `[a, b]`. -/
theorem mem_Icc_pts {a b : ℝ} (P : Partition a b) (i : Fin (P.n + 1)) : P.pts i ∈ Icc a b :=
  ⟨P.left_eq.symm.trans_le (P.strictMono.monotone (Fin.zero_le i)),
   (P.strictMono.monotone (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp i.isLt))).trans_eq P.right_eq⟩

/-- The left endpoint of every subinterval lies in `[a, b]`. -/
theorem mem_Icc_left {a b : ℝ} (P : Partition a b) (k : Fin P.n) : P.left k ∈ Icc a b :=
  P.mem_Icc_pts k.castSucc

/-- The right endpoint of every subinterval lies in `[a, b]`. -/
theorem mem_Icc_right {a b : ℝ} (P : Partition a b) (k : Fin P.n) : P.right k ∈ Icc a b :=
  P.mem_Icc_pts k.succ

/-- Existence of a partition of `[a, b]` implies `a < b`. -/
theorem lt_of_partition {a b : ℝ} (P : Partition a b) : a < b :=
  P.left_eq.symm.trans_lt ((P.strictMono (Fin.mk_lt_mk.mpr P.hn)).trans_eq P.right_eq)

/-- There are no partitions of `[a, b]` when `b ≤ a`. -/
theorem isEmpty_of_le {a b : ℝ} (hab : b ≤ a) : IsEmpty (Partition a b) :=
  ⟨fun P ↦ hab.not_gt P.lt_of_partition⟩

/-- The trivial one-interval partition of `[a, b]` for `a < b`. -/
def single {a b : ℝ} (hab : a < b) : Partition a b where
  n := 1
  hn := Nat.one_pos
  pts := fun i ↦ if i.val = 0 then a else b
  strictMono := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; simpa using hab
  left_eq := rfl
  right_eq := rfl

/-- The one-interval partition `single hab` has `1` subinterval. -/
@[simp]
theorem single_n {a b : ℝ} (hab : a < b) : (single hab).n = 1 := rfl

/-- The left endpoint of the unique subinterval of `single hab` is `a`. -/
@[simp]
theorem single_left {a b : ℝ} (hab : a < b) (k : Fin (single hab).n) :
    (single hab).left k = a := (Fin.ext (Nat.lt_one_iff.mp k.isLt) : k = ⟨0, Nat.one_pos⟩) ▸ rfl

/-- The right endpoint of the unique subinterval of `single hab` is `b`. -/
@[simp]
theorem single_right {a b : ℝ} (hab : a < b) (k : Fin (single hab).n) :
    (single hab).right k = b := (Fin.ext (Nat.lt_one_iff.mp k.isLt) : k = ⟨0, Nat.one_pos⟩) ▸ rfl

/-- Concatenation of a partition of `[a, c]` and `[c, b]` into a partition of `[a, b]`. -/
def append {a c b : ℝ} (P₁ : Partition a c) (P₂ : Partition c b) : Partition a b where
  n := P₁.n + P₂.n
  hn := Nat.add_pos_left P₁.hn P₂.n
  pts := fun i ↦ if h : i.val ≤ P₁.n then P₁.pts ⟨i.val, Nat.lt_succ_of_le h⟩
    else P₂.pts ⟨i.val - P₁.n, by omega⟩
  strictMono := by
    intro i j hij; have hij' : i.val < j.val := hij
    by_cases hj : j.val ≤ P₁.n
    · have hi : i.val ≤ P₁.n := hij'.le.trans hj
      simp only [dite_eq_left hi, dite_eq_left hj]; exact P₁.strictMono (Fin.mk_lt_mk.mpr hij')
    · by_cases hi : i.val ≤ P₁.n
      · simp only [dite_eq_left hi, dite_eq_right hj]
        exact ((P₁.strictMono.monotone (Fin.mk_le_mk.mpr hi)).trans_eq P₁.right_eq).trans_lt
          (P₂.left_eq.symm.trans_lt (P₂.strictMono (Fin.mk_lt_mk.mpr
            (Nat.sub_pos_of_lt (Nat.not_le.mp hj)))))
      · simp only [dite_eq_right hi, dite_eq_right hj]
        exact P₂.strictMono (Fin.mk_lt_mk.mpr (by omega))
  left_eq := by simp only [Fin.val_zero]; exact P₁.left_eq
  right_eq := by
    have hnot : ¬ (P₁.n + P₂.n ≤ P₁.n) := Nat.not_le.mpr (Nat.lt_add_of_pos_right P₂.hn)
    simp only [dite_eq_right hnot, show (⟨(P₁.n + P₂.n) - P₁.n, by omega⟩ : Fin (P₂.n + 1)) =
      ⟨P₂.n, Nat.lt_succ_self P₂.n⟩ from Fin.ext (Nat.add_sub_cancel_left P₁.n P₂.n), P₂.right_eq]

/-- The concatenated partition `P₁.append P₂` has `P₁.n + P₂.n` subintervals. -/
@[simp]
theorem append_n {a c b : ℝ} (P₁ : Partition a c) (P₂ : Partition c b) :
    (P₁.append P₂).n = P₁.n + P₂.n := rfl

/-- Splitting a sum over `P₁.append P₂` into sums over `P₁` and `P₂`. -/
theorem sum_append {M : Type*} [AddCommMonoid M] (g : ℝ → ℝ → M)
    {a c b : ℝ} (P₁ : Partition a c) (P₂ : Partition c b) :
    (∑ k : Fin (P₁.append P₂).n, g ((P₁.append P₂).left k) ((P₁.append P₂).right k)) =
      (∑ k : Fin P₁.n, g (P₁.left k) (P₁.right k)) +
        ∑ k : Fin P₂.n, g (P₂.left k) (P₂.right k) := by
  change (∑ k : Fin (P₁.n + P₂.n), g ((P₁.append P₂).left k) ((P₁.append P₂).right k)) = _
  rw [Fin.sum_univ_add]; congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ congrArg₂ g ?_ ?_
    · simp only [left, append, Fin.val_castSucc, Fin.val_castAdd, dite_eq_left k.isLt.le]; rfl
    · simp only [right, append, Fin.val_succ, Fin.val_castAdd,
        dite_eq_left (Nat.succ_le_of_lt k.isLt)]; rfl
  · refine Finset.sum_congr rfl fun k _ ↦ congrArg₂ g ?_ ?_
    · simp only [left, append, Fin.val_castSucc, Fin.val_natAdd]
      split_ifs with h
      · have hk0 : k.val = 0 := Nat.eq_zero_of_le_zero (Nat.add_le_add_iff_left.mp h)
        have heq : (⟨P₁.n + k.val, Nat.lt_succ_of_le h⟩ : Fin (P₁.n + 1)) =
            ⟨P₁.n, Nat.lt_succ_self P₁.n⟩ := Fin.ext (by simp [hk0])
        have hk' : k = ⟨0, P₂.hn⟩ := Fin.ext hk0
        rw [heq, P₁.right_eq, hk']; exact P₂.left_eq.symm
      · exact congrArg P₂.pts (Fin.ext (by simp))
    · simp only [right, append, Fin.val_succ, Fin.val_natAdd,
        dite_eq_right (by omega : ¬ (P₁.n + k.val + 1 ≤ P₁.n))]
      exact congrArg P₂.pts (Fin.ext (by simp; omega))

/-- Construct a partition of `[a, b]` (`a < b`) from any finite `S ⊆ [a, b]` containing `a, b`. -/
noncomputable def ofFinset {a b : ℝ} (hab : a < b) (S : Finset ℝ) (ha : a ∈ S) (hb : b ∈ S)
    (hS : ∀ x ∈ S, x ∈ Icc a b) : Partition a b :=
  have h1 : 1 < S.card := Finset.one_lt_card.mpr ⟨a, ha, b, hb, hab.ne⟩
  have hcard : S.card = (S.card - 1) + 1 := (Nat.sub_add_cancel h1.le).symm
  { n := S.card - 1, hn := Nat.sub_pos_of_lt h1
    pts := S.orderEmbOfFin hcard, strictMono := (S.orderEmbOfFin hcard).strictMono
    left_eq := by
      change S.orderEmbOfFin hcard ⟨0, Nat.succ_pos _⟩ = a
      rw [Finset.orderEmbOfFin_zero hcard (Nat.succ_pos _)]
      exact le_antisymm (S.min'_le a ha) (Finset.le_min' S ⟨a, ha⟩ a fun x hx ↦ (hS x hx).1)
    right_eq := by
      rw [show (⟨S.card - 1, Nat.lt_succ_self (S.card - 1)⟩ : Fin ((S.card - 1) + 1)) =
        ⟨((S.card - 1) + 1) - 1, Nat.sub_lt (Nat.succ_pos _) (Nat.succ_pos _)⟩ from
          Fin.ext (Nat.add_sub_cancel (S.card - 1) 1).symm,
        Finset.orderEmbOfFin_last hcard (Nat.succ_pos _)]
      exact le_antisymm (Finset.max'_le S ⟨b, hb⟩ b fun x hx ↦ (hS x hx).2) (S.le_max' b hb) }

/-- Characterization of the point range of `Partition.ofFinset`. -/
theorem mem_range_ofFinset {a b : ℝ} (hab : a < b) (S : Finset ℝ) (ha : a ∈ S) (hb : b ∈ S)
    (hS : ∀ x ∈ S, x ∈ Icc a b) {x : ℝ} :
    x ∈ Set.range (ofFinset hab S ha hb hS).pts ↔ x ∈ S :=
  by rw [ofFinset, Finset.range_orderEmbOfFin, Finset.mem_coe]

/-- Common refinement of two partitions of `[a, b]`. -/
noncomputable def refine {a b : ℝ} (P₁ P₂ : Partition a b) : Partition a b :=
  ofFinset P₁.lt_of_partition
    (Finset.image P₁.pts Finset.univ ∪ Finset.image P₂.pts Finset.univ)
    (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, P₁.left_eq⟩))
    (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨⟨P₁.n, Nat.lt_succ_self P₁.n⟩, Finset.mem_univ _, P₁.right_eq⟩))
    (fun _ hx ↦ by
      rcases Finset.mem_union.mp hx with hx₁ | hx₂
      · rcases Finset.mem_image.mp hx₁ with ⟨i, _, rfl⟩; exact P₁.mem_Icc_pts i
      · rcases Finset.mem_image.mp hx₂ with ⟨j, _, rfl⟩; exact P₂.mem_Icc_pts j)

/-- Every point of `P₁` appears as a point of `P₁.refine P₂`. -/
theorem mem_range_left {a b : ℝ} (P₁ P₂ : Partition a b) (i : Fin (P₁.n + 1)) :
    P₁.pts i ∈ Set.range (P₁.refine P₂).pts := by
  rw [refine, mem_range_ofFinset]
  exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

/-- Every point of `P₂` appears as a point of `P₁.refine P₂`. -/
theorem mem_range_right {a b : ℝ} (P₁ P₂ : Partition a b) (j : Fin (P₂.n + 1)) :
    P₂.pts j ∈ Set.range (P₁.refine P₂).pts := by
  rw [refine, mem_range_ofFinset]
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))

/-- Refinement monotonicity for total variation sums whenever `Set.range P.pts ⊆ range Q.pts`. -/
theorem sum_abs_le_of_range_subset {a b : ℝ} (f : ℝ → ℝ) {P Q : Partition a b}
    (hPQ : Set.range P.pts ⊆ Set.range Q.pts) :
    (∑ k : Fin P.n, |f (P.right k) - f (P.left k)|) ≤
      ∑ k : Fin Q.n, |f (Q.right k) - f (Q.left k)| := by
  classical
  choose φ hφ using fun i : Fin (P.n + 1) ↦ hPQ ⟨i, rfl⟩
  have hφ_mono : StrictMono φ := fun i₁ i₂ hi ↦
    Q.strictMono.lt_iff_lt.mp (by rw [hφ i₁, hφ i₂]; exact P.strictMono hi)
  let g : ℕ → ℝ := fun i ↦ if hi : i < Q.n + 1 then f (Q.pts ⟨i, hi⟩) else 0
  have hg_val : ∀ j : Fin (Q.n + 1), g j.val = f (Q.pts j) := fun j ↦ dite_eq_left j.isLt
  let I : Fin P.n → Finset ℕ := fun k ↦ Finset.Ico (φ k.castSucc).val (φ k.succ).val
  have hterm : ∀ k : Fin P.n, |f (P.right k) - f (P.left k)| ≤ ∑ i ∈ I k, |g (i + 1) - g i| :=
    fun k ↦ by
      have htel : ∑ i ∈ I k, (g (i + 1) - g i) = f (P.right k) - f (P.left k) := by
        rw [Finset.sum_Ico_eq_sub _ (hφ_mono (Fin.castSucc_lt_succ (i := k))).le,
          Finset.sum_range_sub, Finset.sum_range_sub, sub_sub_sub_cancel_right,
          hg_val, hg_val, hφ, hφ]; rfl
      exact htel ▸ Finset.abs_sum_le_sum_abs _ _
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin P.n)) I := fun k₁ _ k₂ _ hk ↦ by
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro i hi₁ hi₂
    rw [Finset.mem_Ico] at hi₁ hi₂
    rcases lt_or_gt_of_ne hk with hlt | hlt
    · have := hφ_mono.monotone (Fin.succ_le_castSucc_iff.mpr hlt); omega
    · have := hφ_mono.monotone (Fin.succ_le_castSucc_iff.mpr hlt); omega
  have hsub : Finset.univ.biUnion I ⊆ Finset.range Q.n := fun i hi ↦ by
    rcases Finset.mem_biUnion.mp hi with ⟨k, _, hik⟩
    have hqn : (φ k.succ).val ≤ Q.n := Nat.lt_succ_iff.mp (φ k.succ).isLt
    rw [Finset.mem_Ico] at hik; rw [Finset.mem_range]; omega
  calc (∑ k : Fin P.n, |f (P.right k) - f (P.left k)|)
      ≤ ∑ k : Fin P.n, ∑ i ∈ I k, |g (i + 1) - g i| := Finset.sum_le_sum fun k _ ↦ hterm k
    _ = ∑ i ∈ Finset.univ.biUnion I, |g (i + 1) - g i| := (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ i ∈ Finset.range Q.n, |g (i + 1) - g i| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _
    _ = ∑ k : Fin Q.n, |f (Q.right k) - f (Q.left k)| := by
        rw [Finset.sum_fin_eq_sum_range]; refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_lt : i < Q.n := Finset.mem_range.mp hi
        simp only [dite_eq_left hi_lt, g, dite_eq_left (Nat.lt_succ_of_lt hi_lt),
          dite_eq_left (Nat.succ_lt_succ hi_lt)]; rfl

/-- Refinement monotonicity for total variation sums on the left factor `P₁ ≤ P₁.refine P₂`. -/
theorem sum_abs_le_refine {a b : ℝ} (f : ℝ → ℝ) (P₁ P₂ : Partition a b) :
    (∑ k : Fin P₁.n, |f (P₁.right k) - f (P₁.left k)|) ≤
      ∑ k : Fin (P₁.refine P₂).n, |f ((P₁.refine P₂).right k) - f ((P₁.refine P₂).left k)| :=
  sum_abs_le_of_range_subset f (Set.range_subset_iff.mpr (mem_range_left P₁ P₂))

/-- Refinement monotonicity for total variation sums on the right factor `P₂ ≤ P₁.refine P₂`. -/
theorem sum_abs_le_refine_right {a b : ℝ} (f : ℝ → ℝ) (P₁ P₂ : Partition a b) :
    (∑ k : Fin P₂.n, |f (P₂.right k) - f (P₂.left k)|) ≤
      ∑ k : Fin (P₁.refine P₂).n, |f ((P₁.refine P₂).right k) - f ((P₁.refine P₂).left k)| :=
  sum_abs_le_of_range_subset f (Set.range_subset_iff.mpr (mem_range_right P₁ P₂))

end Partition

/-! ### Harmonic-mean subinterval exponents -/

/-- Harmonic-mean exponent `((d - c)⁻¹ * ∫ x in c..d, (p x)⁻¹)⁻¹` of `p` on `[c, d]`. -/
noncomputable def harmonicMeanExp (p : ℝ → ℝ) (c d : ℝ) : ℝ :=
  ((d - c)⁻¹ * ∫ x in c..d, (p x)⁻¹)⁻¹

/-- Explicit unfolding of `harmonicMeanExp`. -/
@[simp, grind =]
theorem harmonicMeanExp_def (p : ℝ → ℝ) (c d : ℝ) :
    harmonicMeanExp p c d = ((d - c)⁻¹ * ∫ x in c..d, (p x)⁻¹)⁻¹ := rfl

private lemma ae_one_le_Ioc {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b)
    {p : ℝ → ℝ} (hp1 : ∀ᵐ x ∂(volume.restrict (Icc a b)), 1 ≤ p x) :
    ∀ᵐ x ∂(volume.restrict (Ioc c d)), 1 ≤ p x :=
  ae_mono (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc hac hdb)) le_rfl) hp1

/-- If `p` is measurable and `1 ≤ p x` a.e. on `[a, b]`, then `(p ·)⁻¹` is interval integrable on
every `[c, d] ⊆ [a, b]`. -/
theorem intervalIntegrable_inv_of_ae_one_le {a b c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    {p : ℝ → ℝ} (hp : Measurable p) (hp1 : ∀ᵐ x ∂(volume.restrict (Icc a b)), 1 ≤ p x) :
    IntervalIntegrable (fun x ↦ (p x)⁻¹) volume c d := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcd]
  have hae : ∀ᵐ x ∂(volume.restrict (Ioc c d)), ‖(p x)⁻¹‖ ≤ ‖(1 : ℝ)‖ :=
    (ae_one_le_Ioc hac hdb hp1).mono fun x hx ↦ by
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (zero_lt_one.trans_le hx).le), norm_one]
      exact inv_le_one_of_one_le₀ hx
  exact Integrable.mono (intervalIntegrable_const (μ := volume) (a := c) (b := d) (c := (1 : ℝ))).1
    hp.inv.aestronglyMeasurable.restrict hae

private lemma intervalIntegral_inv_pos_of_ae_one_le {a b c d : ℝ}
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    {p : ℝ → ℝ} (hp : Measurable p) (hp1 : ∀ᵐ x ∂(volume.restrict (Icc a b)), 1 ≤ p x) :
    0 < ∫ x in c..d, (p x)⁻¹ := by
  rw [intervalIntegral.integral_of_le hcd.le]
  have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd.le).mp
    (intervalIntegrable_inv_of_ae_one_le hac hcd.le hdb hp hp1)
  have hioc := ae_one_le_Ioc hac hdb hp1
  rw [integral_pos_iff_support_of_nonneg_ae
    (hioc.mono fun x hx ↦ inv_nonneg.mpr (zero_lt_one.trans_le hx).le) hint]
  by_contra hnot
  have haez : ∀ᵐ x ∂(volume.restrict (Ioc c d)), (p x)⁻¹ = 0 := by
    rw [ae_iff]; simpa [Function.support] using le_antisymm (not_lt.mp hnot) zero_le
  have hfalse : ∀ᵐ x ∂(volume.restrict (Ioc c d)), False :=
    (hioc.and haez).mono fun x ⟨h1, h0⟩ ↦ (inv_pos.mpr (zero_lt_one.trans_le h1)).ne' h0
  have hvol : volume (Ioc c d) = 0 := by
    simpa [Measure.restrict_apply' measurableSet_Ioc] using ae_iff.mp hfalse
  rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero, sub_nonpos] at hvol; exact hcd.not_ge hvol

/-- If `p` is measurable and `1 ≤ p` a.e. on `[a, b]`, then `1 ≤ harmonicMeanExp p c d`. -/
theorem one_le_harmonicMeanExp {a b c d : ℝ} (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    {p : ℝ → ℝ} (hp : Measurable p) (hp1 : ∀ᵐ x ∂(volume.restrict (Icc a b)), 1 ≤ p x) :
    1 ≤ harmonicMeanExp p c d := by
  rw [harmonicMeanExp_def]
  have hpos_avg := mul_pos (inv_pos.mpr (sub_pos.mpr hcd))
    (intervalIntegral_inv_pos_of_ae_one_le hac hcd hdb hp hp1)
  have hle_ae : (fun x ↦ (p x)⁻¹) ≤ᵐ[volume.restrict (Icc c d)] fun _ ↦ (1 : ℝ) :=
    ae_mono (Measure.restrict_mono (Icc_subset_Icc hac hdb) le_rfl)
      (hp1.mono fun x hx ↦ inv_le_one_of_one_le₀ hx)
  have hint_le : (∫ x in c..d, (p x)⁻¹) ≤ d - c := by
    simpa [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_ae_restrict hcd.le
        (intervalIntegrable_inv_of_ae_one_le hac hcd.le hdb hp hp1) intervalIntegrable_const hle_ae
  exact (one_le_inv₀ hpos_avg).mpr <|
    (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (sub_pos.mpr hcd).le)).trans_eq
      (inv_mul_cancel₀ (sub_pos.mpr hcd).ne')

/-- The harmonic-mean exponent of a positive constant `q > 0` on `[c, d]` (`c < d`) equals `q`. -/
theorem harmonicMeanExp_const {q : ℝ} (hq : 0 < q) {c d : ℝ} (hcd : c < d) :
    harmonicMeanExp (fun _ ↦ q) c d = q := by
  rw [harmonicMeanExp_def, intervalIntegral.integral_const, smul_eq_mul,
    inv_mul_cancel_left₀ (sub_pos.mpr hcd).ne']
  calc (q⁻¹)⁻¹ = (q⁻¹)⁻¹ * (q⁻¹ * q) := by rw [inv_mul_cancel₀ hq.ne', mul_one]
    _ = q := by rw [← mul_assoc, inv_mul_cancel₀ (inv_pos.mpr hq).ne', one_mul]

/-- Pointwise a.e. monotonicity of `harmonicMeanExp` for measurable `1 ≤ p₁ ≤ p₂` a.e. -/
theorem harmonicMeanExp_le_of_ae_le {a b c d : ℝ} (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    {p₁ p₂ : ℝ → ℝ} (hp₁ : Measurable p₁) (hp₂ : Measurable p₂)
    (hp₁1 : ∀ᵐ x ∂(volume.restrict (Icc a b)), 1 ≤ p₁ x)
    (hp₁₂ : ∀ᵐ x ∂(volume.restrict (Icc a b)), p₁ x ≤ p₂ x) :
    harmonicMeanExp p₁ c d ≤ harmonicMeanExp p₂ c d := by
  have hp₂1 := (hp₁1.and hp₁₂).mono fun x ⟨h1, h12⟩ ↦ h1.trans h12
  have hle_ae : (fun x ↦ (p₂ x)⁻¹) ≤ᵐ[volume.restrict (Icc c d)] fun x ↦ (p₁ x)⁻¹ :=
    ae_mono (Measure.restrict_mono (Icc_subset_Icc hac hdb) le_rfl)
      ((hp₁1.and hp₁₂).mono fun x ⟨h1, h12⟩ ↦ inv_anti₀ (zero_lt_one.trans_le h1) h12)
  have hint_le := intervalIntegral.integral_mono_ae_restrict hcd.le
    (intervalIntegrable_inv_of_ae_one_le hac hcd.le hdb hp₂ hp₂1)
    (intervalIntegrable_inv_of_ae_one_le hac hcd.le hdb hp₁ hp₁1) hle_ae
  have hpos₂ := mul_pos (inv_pos.mpr (sub_pos.mpr hcd))
    (intervalIntegral_inv_pos_of_ae_one_le hac hcd hdb hp₂ hp₂1)
  rw [harmonicMeanExp_def, harmonicMeanExp_def]
  exact inv_anti₀ hpos₂ (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (sub_pos.mpr hcd).le))

/-- Constant lower bound: if `1 ≤ p` and `m ≤ p` a.e. on `[a, b]`, then
`m ≤ harmonicMeanExp p c d`. -/
theorem le_harmonicMeanExp_of_ae_le {a b c d m : ℝ} (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    {p : ℝ → ℝ} (hp : Measurable p) (hp1 : ∀ᵐ x ∂(volume.restrict (Icc a b)), 1 ≤ p x)
    (hmp : ∀ᵐ x ∂(volume.restrict (Icc a b)), m ≤ p x) :
    m ≤ harmonicMeanExp p c d := by
  rcases le_or_gt m 1 with hm1 | hm1
  · exact hm1.trans (one_le_harmonicMeanExp hac hcd hdb hp hp1)
  · have hle := harmonicMeanExp_le_of_ae_le hac hcd hdb measurable_const hp
      (ae_of_all _ fun _ ↦ hm1.le) hmp
    rwa [harmonicMeanExp_const (zero_lt_one.trans hm1) hcd] at hle

/-- Constant upper bound: if `1 ≤ p` and `p ≤ M` a.e. on `[a, b]`, then
`harmonicMeanExp p c d ≤ M`. -/
theorem harmonicMeanExp_le_of_ae_le_const {a b c d M : ℝ}
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    {p : ℝ → ℝ} (hp : Measurable p) (hp1 : ∀ᵐ x ∂(volume.restrict (Icc a b)), 1 ≤ p x)
    (hpM : ∀ᵐ x ∂(volume.restrict (Icc a b)), p x ≤ M) :
    harmonicMeanExp p c d ≤ M := by
  have hM1 : 1 ≤ M := by
    by_contra hnot
    have hfalse : ∀ᵐ x ∂(volume.restrict (Icc a b)), False :=
      (hp1.and hpM).mono fun x ⟨h1, hM⟩ ↦ hnot (h1.trans hM)
    have hvol : volume (Icc a b) = 0 := by
      simpa [Measure.restrict_apply' measurableSet_Icc] using ae_iff.mp hfalse
    rw [Real.volume_Icc, ENNReal.ofReal_eq_zero, sub_nonpos] at hvol
    exact (hac.trans_lt (hcd.trans_le hdb)).not_ge hvol
  have hle := harmonicMeanExp_le_of_ae_le hac hcd hdb hp measurable_const hp1 hpM
  rwa [harmonicMeanExp_const (zero_lt_one.trans_le hM1) hcd] at hle

private lemma exists_le_average {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) :
    ∃ x ∈ Icc a b, f x ≤ (b - a)⁻¹ * ∫ t in a..b, f t := by
  by_contra hnot; push Not at hnot; let μ : ℝ := (b - a)⁻¹ * ∫ t in a..b, f t
  have hioc : ∀ x ∈ Ioc a b, 0 < f x - μ := fun x hx ↦ sub_pos.mpr (hnot x (Ioc_subset_Icc_self hx))
  have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp
    (hf.sub (intervalIntegrable_const (c := μ)))
  have hpos : 0 < ∫ x in Ioc a b, (f x - μ) := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ (hioc x hx).le) hint,
      Measure.restrict_apply' measurableSet_Ioc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab) |>.trans_eq Real.volume_Ioc.symm).trans_le
      (measure_mono (Set.subset_inter (fun x hx ↦ (hioc x hx).ne') Subset.rfl))
  exact hpos.ne' (by
    rw [← intervalIntegral.integral_of_le hab.le,
      intervalIntegral.integral_sub hf intervalIntegrable_const, intervalIntegral.integral_const,
      smul_eq_mul, mul_inv_cancel_left₀ (sub_pos.mpr hab).ne', sub_self])

/-- Integral mean-value bounds: for `a < b` and `IntervalIntegrable f volume a b`, the integral
average `(b - a)⁻¹ * ∫ t in a..b, f t` is bracketed by values of `f` on `[a, b]`. -/
theorem exists_le_average_le {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) :
    ∃ x ∈ Icc a b, ∃ y ∈ Icc a b,
      f x ≤ (b - a)⁻¹ * ∫ t in a..b, f t ∧ (b - a)⁻¹ * ∫ t in a..b, f t ≤ f y := by
  obtain ⟨x, hx, hfx⟩ := exists_le_average hab hf
  obtain ⟨y, hy, hfy⟩ := exists_le_average hab hf.neg
  exact ⟨x, hx, y, hy, hfx, by
    simp only [Pi.neg_apply, intervalIntegral.integral_neg, mul_neg] at hfy; linarith⟩

/-- Harmonic-mean bracketing: for `a < b`, measurable `p`, and `1 ≤ p` on `[a, b]`,
`harmonicMeanExp p a b` lies between two pointwise values of `p` on `[a, b]`. -/
theorem exists_le_harmonicMeanExp_le {a b : ℝ} (hab : a < b) {p : ℝ → ℝ}
    (hp : Measurable p) (hp1 : ∀ x ∈ Icc a b, 1 ≤ p x) :
    ∃ x ∈ Icc a b, ∃ y ∈ Icc a b,
      p x ≤ harmonicMeanExp p a b ∧ harmonicMeanExp p a b ≤ p y := by
  have hp1_ae : ∀ᵐ x ∂(volume.restrict (Icc a b)), 1 ≤ p x :=
    ae_restrict_of_forall_mem measurableSet_Icc hp1
  obtain ⟨x₀, hx₀, y₀, hy₀, hx₀_le, hy₀_le⟩ := exists_le_average_le hab
    (intervalIntegrable_inv_of_ae_one_le le_rfl hab.le le_rfl hp hp1_ae)
  have hpos_avg := mul_pos (inv_pos.mpr (sub_pos.mpr hab))
    (intervalIntegral_inv_pos_of_ae_one_le le_rfl hab le_rfl hp hp1_ae)
  refine ⟨y₀, hy₀, x₀, hx₀,
    by rw [harmonicMeanExp_def]; exact (inv_inv (p y₀)).symm.trans_le (inv_anti₀ hpos_avg hy₀_le),
    by rw [harmonicMeanExp_def]; exact (inv_anti₀ (inv_pos.mpr (zero_lt_one.trans_le
      (hp1 x₀ hx₀))) hx₀_le).trans_eq (inv_inv (p x₀))⟩

/-! ### Variable-exponent Wiener bounded variation `eVarWBV` -/

/-- Extended variable-exponent Wiener bounded variation of `f` with exponent `p` on `[a, b]`. -/
noncomputable def eVarWBV (p f : ℝ → ℝ) (a b : ℝ) : ℝ≥0∞ :=
  ⨆ P : Partition a b, ∑ k : Fin P.n,
    ENNReal.ofReal (|f (P.right k) - f (P.left k)| ^ harmonicMeanExp p (P.left k) (P.right k))

/-- Real-valued variable-exponent Wiener bounded variation of `f` on `[a, b]`. -/
noncomputable def varWBV (p f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (eVarWBV p f a b).toReal

/-- Predicate stating that `f` has finite variable-exponent Wiener variation on `[a, b]`. -/
def HasFiniteVarWBV (p f : ℝ → ℝ) (a b : ℝ) : Prop :=
  eVarWBV p f a b ≠ ⊤

/-- Explicit unfolding of `eVarWBV`. -/
@[grind =]
theorem eVarWBV_def (p f : ℝ → ℝ) (a b : ℝ) :
    eVarWBV p f a b = ⨆ P : Partition a b, ∑ k : Fin P.n,
      ENNReal.ofReal (|f (P.right k) - f (P.left k)| ^
        harmonicMeanExp p (P.left k) (P.right k)) := rfl

/-- Explicit unfolding of `varWBV`. -/
@[simp, grind =]
theorem varWBV_def (p f : ℝ → ℝ) (a b : ℝ) :
    varWBV p f a b = (eVarWBV p f a b).toReal := rfl

/-- Characterization of `HasFiniteVarWBV` as `eVarWBV p f a b ≠ ⊤`. -/
@[simp, grind =]
theorem hasFiniteVarWBV_iff {p f : ℝ → ℝ} {a b : ℝ} :
    HasFiniteVarWBV p f a b ↔ eVarWBV p f a b ≠ ⊤ := Iff.rfl

/-- Characterization of `HasFiniteVarWBV` as `eVarWBV p f a b < ⊤`. -/
theorem hasFiniteVarWBV_iff_lt_top {p f : ℝ → ℝ} {a b : ℝ} :
    HasFiniteVarWBV p f a b ↔ eVarWBV p f a b < ⊤ := lt_top_iff_ne_top.symm

/-- If `HasFiniteVarWBV p f a b`, then `eVarWBV p f a b < ⊤`. -/
theorem HasFiniteVarWBV.lt_top {p f : ℝ → ℝ} {a b : ℝ} (hf : HasFiniteVarWBV p f a b) :
    eVarWBV p f a b < ⊤ := lt_top_iff_ne_top.mpr hf

/-- Variable-exponent Wiener variation vanishes whenever `b ≤ a`. -/
@[simp, grind =]
theorem eVarWBV_of_le {p f : ℝ → ℝ} {a b : ℝ} (hab : b ≤ a) : eVarWBV p f a b = 0 :=
  have : IsEmpty (Partition a b) := Partition.isEmpty_of_le hab
  iSup_of_empty _

/-- Variable-exponent Wiener variation of a constant vanishes when `1 ≤ p` a.e. on `[a, b]`. -/
theorem eVarWBV_const {p : ℝ → ℝ} {a b : ℝ} (hp : Measurable p)
    (hp1 : ∀ᵐ x ∂(volume.restrict (Icc a b)), 1 ≤ p x) (c : ℝ) :
    eVarWBV p (fun _ ↦ c) a b = 0 := by
  rw [eVarWBV_def, ENNReal.iSup_eq_zero]; intro P; refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hq := one_le_harmonicMeanExp (P.mem_Icc_left k).1 (P.left_lt_right k)
    (P.mem_Icc_right k).2 hp hp1
  rw [sub_self, abs_zero, Real.zero_rpow (zero_lt_one.trans_le hq).ne', ENNReal.ofReal_zero]

/-- Pointwise negation leaves `eVarWBV` invariant. -/
@[simp, grind =]
theorem eVarWBV_neg (p f : ℝ → ℝ) (a b : ℝ) : eVarWBV p (-f) a b = eVarWBV p f a b :=
  iSup_congr fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, abs_sub_comm]

/-- Adding a constant leaves `eVarWBV` invariant. -/
@[simp]
theorem eVarWBV_add_const (p f : ℝ → ℝ) (c a b : ℝ) :
    eVarWBV p (fun x ↦ f x + c) a b = eVarWBV p f a b :=
  iSup_congr fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [add_sub_add_right_eq_sub]

/-- Subtracting a constant leaves `eVarWBV` invariant. -/
@[simp]
theorem eVarWBV_sub_const (p f : ℝ → ℝ) (c a b : ℝ) :
    eVarWBV p (fun x ↦ f x - c) a b = eVarWBV p f a b := by
  simpa only [sub_eq_add_neg] using eVarWBV_add_const p f (-c) a b

/-- Every partition sum bounds `eVarWBV p f a b` from below. -/
theorem sum_le_eVarWBV (p f : ℝ → ℝ) {a b : ℝ} (P : Partition a b) :
    (∑ k : Fin P.n, ENNReal.ofReal (|f (P.right k) - f (P.left k)| ^
      harmonicMeanExp p (P.left k) (P.right k))) ≤ eVarWBV p f a b :=
  le_iSup (fun Q : Partition a b ↦ ∑ k : Fin Q.n, ENNReal.ofReal
    (|f (Q.right k) - f (Q.left k)| ^ harmonicMeanExp p (Q.left k) (Q.right k))) P

/-- Upper-bound characterization of `eVarWBV p f a b ≤ B` via partitions of `[a, b]`. -/
theorem eVarWBV_le_iff {p f : ℝ → ℝ} {a b : ℝ} {B : ℝ≥0∞} :
    eVarWBV p f a b ≤ B ↔
      ∀ P : Partition a b, (∑ k : Fin P.n, ENNReal.ofReal
        (|f (P.right k) - f (P.left k)| ^ harmonicMeanExp p (P.left k) (P.right k))) ≤ B :=
  ⟨fun h P ↦ (sum_le_eVarWBV p f P).trans h, fun h ↦ iSup_le h⟩

private lemma exists_partition_of_monotoneOn {a b : ℝ} (hab : a < b) {m : ℕ} {u : ℕ → ℝ}
    (hu : MonotoneOn u (Iic m)) (hus : ∀ i ≤ m, u i ∈ Icc a b) :
    ∃ P : Partition a b, ∀ i ∈ Finset.range m, u i < u (i + 1) →
      ∃ k : Fin P.n, P.left k = u i ∧ P.right k = u (i + 1) := by
  let S : Finset ℝ := insert a (insert b ((Finset.range (m + 1)).image u))
  have ha : a ∈ S := Finset.mem_insert_self a _
  have hb : b ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self b _)
  have hS : ∀ x ∈ S, x ∈ Icc a b := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨le_rfl, hab.le⟩
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨hab.le, le_rfl⟩
      · rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        exact hus i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  let P : Partition a b := Partition.ofFinset hab S ha hb hS
  refine ⟨P, fun i him hui ↦ ?_⟩
  have hi_m : i ≤ m := (Finset.mem_range.mp him).le
  have hi1_m : i + 1 ≤ m := Finset.mem_range.mp him
  have hmem : ∀ r ≤ m, u r ∈ Set.range P.pts := fun r hr ↦
    (Partition.mem_range_ofFinset hab S ha hb hS).mpr <| Finset.mem_insert_of_mem <|
      Finset.mem_insert_of_mem <|
        Finset.mem_image_of_mem u (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
  rcases hmem i hi_m with ⟨j₁, hj₁⟩; rcases hmem (i + 1) hi1_m with ⟨j₂, hj₂⟩
  have hj12 : j₁ < j₂ := P.strictMono.lt_iff_lt.mp (by rw [hj₁, hj₂]; exact hui)
  have hj_eq : j₂.val = j₁.val + 1 := by
    by_contra hne; let j₀ : Fin (P.n + 1) := ⟨j₁.val + 1, by omega⟩
    have hbtwn : u i < P.pts j₀ ∧ P.pts j₀ < u (i + 1) := by
      rw [← hj₁, ← hj₂]; exact ⟨P.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j₁.val)),
        P.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_of_le_of_ne hj12 (Ne.symm hne)))⟩
    rcases Finset.mem_insert.mp ((Partition.mem_range_ofFinset hab S ha hb hS).mp ⟨j₀, rfl⟩) with
      hpa | hj₀S
    · exact (hus i hi_m).1.not_gt (hpa ▸ hbtwn.1)
    · rcases Finset.mem_insert.mp hj₀S with hpb | hj₀S
      · exact (hus (i + 1) hi1_m).2.not_gt (hpb ▸ hbtwn.2)
      · rcases Finset.mem_image.mp hj₀S with ⟨r, hr, hpr⟩
        rcases le_or_gt r i with hri | hir
        · exact hbtwn.1.not_ge (hpr ▸ hu (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hi_m hri)
        · exact hbtwn.2.not_ge (hpr ▸ hu hi1_m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hir)
  refine ⟨⟨j₁.val, by omega⟩, hj₁, ?_⟩
  change P.pts ⟨j₁.val + 1, _⟩ = u (i + 1); convert hj₂ using 2; exact Fin.ext hj_eq.symm

/-- Two-point lower bound: for `a ≤ x < y ≤ b`, the single-interval contribution
`ENNReal.ofReal (|f y - f x| ^ harmonicMeanExp p x y)` is bounded by `eVarWBV p f a b`. -/
theorem rpow_dist_le_eVarWBV (p f : ℝ → ℝ) {a b x y : ℝ}
    (hax : a ≤ x) (hxy : x < y) (hyb : y ≤ b) :
    ENNReal.ofReal (|f y - f x| ^ harmonicMeanExp p x y) ≤ eVarWBV p f a b := by
  let u : ℕ → ℝ := fun i ↦ if i = 0 then x else y
  have hu : MonotoneOn u (Iic 1) := fun i hi j hj _ ↦ by
    obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.mp hi <;>
      obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.mp hj <;> simp_all [u, hxy.le]
  have hus : ∀ i ≤ 1, u i ∈ Icc a b := fun i hi ↦ by
    obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.mp hi
    · exact ⟨hax, hxy.le.trans hyb⟩
    · exact ⟨hax.trans hxy.le, hyb⟩
  obtain ⟨P, hP⟩ := exists_partition_of_monotoneOn (hax.trans_lt (hxy.trans_le hyb)) hu hus
  obtain ⟨k, hleft, hright⟩ := hP 0 (Finset.mem_range.mpr Nat.one_pos) hxy
  have hleft' : P.left k = x := hleft
  have hright' : P.right k = y := hright
  refine le_trans ?_ (sum_le_eVarWBV p f P); rw [← hleft', ← hright']
  exact Finset.single_le_sum (f := fun j : Fin P.n ↦ ENNReal.ofReal
    (|f (P.right j) - f (P.left j)| ^ harmonicMeanExp p (P.left j) (P.right j)))
    (fun _ _ ↦ zero_le) (Finset.mem_univ k)

/-- Modular convexity of `eVarWBV` for `0 ≤ t ≤ 1` when `p` is measurable and `1 ≤ p` a.e. -/
theorem eVarWBV_convex_le {p f g : ℝ → ℝ} {a b t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hp : Measurable p) (hp1 : ∀ᵐ x ∂(volume.restrict (Icc a b)), 1 ≤ p x) :
    eVarWBV p (fun x ↦ t * f x + (1 - t) * g x) a b ≤
      ENNReal.ofReal t * eVarWBV p f a b + ENNReal.ofReal (1 - t) * eVarWBV p g a b := by
  rw [eVarWBV_le_iff]; intro P; have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hterm : ∀ k : Fin P.n, ENNReal.ofReal (|(t * f (P.right k) + (1 - t) * g (P.right k)) -
      (t * f (P.left k) + (1 - t) * g (P.left k))| ^ harmonicMeanExp p (P.left k) (P.right k)) ≤
      ENNReal.ofReal t * ENNReal.ofReal (|f (P.right k) - f (P.left k)| ^
        harmonicMeanExp p (P.left k) (P.right k)) +
      ENNReal.ofReal (1 - t) * ENNReal.ofReal (|g (P.right k) - g (P.left k)| ^
        harmonicMeanExp p (P.left k) (P.right k)) := fun k ↦ by
    set q := harmonicMeanExp p (P.left k) (P.right k)
    have hq := one_le_harmonicMeanExp (P.mem_Icc_left k).1 (P.left_lt_right k)
      (P.mem_Icc_right k).2 hp hp1
    have hlin : (t * f (P.right k) + (1 - t) * g (P.right k)) -
        (t * f (P.left k) + (1 - t) * g (P.left k)) =
        t * (f (P.right k) - f (P.left k)) + (1 - t) * (g (P.right k) - g (P.left k)) := by ring
    have habs : |t * (f (P.right k) - f (P.left k)) + (1 - t) * (g (P.right k) - g (P.left k))| ≤
        t * |f (P.right k) - f (P.left k)| + (1 - t) * |g (P.right k) - g (P.left k)| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg ht0, abs_mul, abs_of_nonneg h1t])
    have hpow : |t * (f (P.right k) - f (P.left k)) +
        (1 - t) * (g (P.right k) - g (P.left k))| ^ q ≤
        t * |f (P.right k) - f (P.left k)| ^ q + (1 - t) * |g (P.right k) - g (P.left k)| ^ q := by
      refine (Real.rpow_le_rpow (abs_nonneg _) habs (zero_le_one.trans hq)).trans ?_
      simpa only [smul_eq_mul] using (convexOn_rpow hq).2
        (show |f (P.right k) - f (P.left k)| ∈ Ici (0 : ℝ) from abs_nonneg _)
        (show |g (P.right k) - g (P.left k)| ∈ Ici (0 : ℝ) from abs_nonneg _)
        ht0 h1t (add_sub_cancel t 1)
    rw [hlin]; refine (ENNReal.ofReal_le_ofReal hpow).trans_eq ?_
    rw [ENNReal.ofReal_add (mul_nonneg ht0 (Real.rpow_nonneg (abs_nonneg _) _))
        (mul_nonneg h1t (Real.rpow_nonneg (abs_nonneg _) _)),
      ENNReal.ofReal_mul ht0, ENNReal.ofReal_mul h1t]
  refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  gcongr <;> exact sum_le_eVarWBV p _ P

/-- Scalar contraction for `0 ≤ c ≤ 1` when `p` is measurable and `1 ≤ p` a.e. on `[a, b]`. -/
theorem eVarWBV_smul_le {p f : ℝ → ℝ} {a b c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hp : Measurable p) (hp1 : ∀ᵐ x ∂(volume.restrict (Icc a b)), 1 ≤ p x) :
    eVarWBV p (fun x ↦ c * f x) a b ≤ ENNReal.ofReal c * eVarWBV p f a b := by
  have hconv := eVarWBV_convex_le (f := f) (g := fun _ ↦ 0) hc0 hc1 hp hp1
  simpa [eVarWBV_const hp hp1 0] using hconv

/-- Superadditivity of `eVarWBV` across adjacent intervals `[a, c]` and `[c, b]` for `a < c < b`. -/
theorem eVarWBV_add_le (p f : ℝ → ℝ) {a c b : ℝ} (hac : a < c) (hcb : c < b) :
    eVarWBV p f a c + eVarWBV p f c b ≤ eVarWBV p f a b := by
  have hne₁ : Nonempty (Partition a c) := ⟨Partition.single hac⟩
  have hne₂ : Nonempty (Partition c b) := ⟨Partition.single hcb⟩
  rw [eVarWBV_def, eVarWBV_def]; refine ENNReal.iSup_add_iSup_le fun P₁ P₂ ↦ ?_
  let term : ℝ → ℝ → ℝ≥0∞ := fun x y ↦ ENNReal.ofReal (|f y - f x| ^ harmonicMeanExp p x y)
  change (∑ k : Fin P₁.n, term (P₁.left k) (P₁.right k)) +
      (∑ k : Fin P₂.n, term (P₂.left k) (P₂.right k)) ≤ eVarWBV p f a b
  rw [← Partition.sum_append term P₁ P₂]; exact sum_le_eVarWBV p f (P₁.append P₂)

/-- Right-endpoint monotonicity: for `a ≤ x ≤ y`, `eVarWBV p f a x ≤ eVarWBV p f a y`. -/
theorem eVarWBV_mono_left (p f : ℝ → ℝ) {a x y : ℝ} (hax : a ≤ x) (hxy : x ≤ y) :
    eVarWBV p f a x ≤ eVarWBV p f a y := by
  rcases hax.eq_or_lt with rfl | hax'
  · simp
  · rcases hxy.eq_or_lt with rfl | hxy'
    · exact le_rfl
    · exact le_self_add.trans (eVarWBV_add_le p f hax' hxy')

/-- Left-endpoint antimonotonicity: for `x ≤ y ≤ b`, `eVarWBV p f y b ≤ eVarWBV p f x b`. -/
theorem eVarWBV_mono_right (p f : ℝ → ℝ) {x y b : ℝ} (hxy : x ≤ y) (hyb : y ≤ b) :
    eVarWBV p f y b ≤ eVarWBV p f x b := by
  rcases hyb.eq_or_lt with rfl | hyb'
  · simp
  · rcases hxy.eq_or_lt with rfl | hxy'
    · exact le_rfl
    · exact le_add_self.trans (eVarWBV_add_le p f hxy' hyb')

/-- Subinterval monotonicity: for `a ≤ c` and `d ≤ b`, `eVarWBV p f c d ≤ eVarWBV p f a b`. -/
theorem eVarWBV_mono (p f : ℝ → ℝ) {a c d b : ℝ} (hac : a ≤ c) (hdb : d ≤ b) :
    eVarWBV p f c d ≤ eVarWBV p f a b := by
  rcases le_or_gt d c with hdc | hcd
  · rw [eVarWBV_of_le hdc]; exact zero_le
  · exact (eVarWBV_mono_right p f hac hcd.le).trans (eVarWBV_mono_left p f (hac.trans hcd.le) hdb)

/-- Lower semicontinuity of `eVarWBV` in `liminf` form under pointwise convergence on `[a, b]`. -/
theorem eVarWBV_le_liminf_of_tendsto {ι : Type*} {l : Filter ι} {p : ℝ → ℝ} {a b : ℝ}
    (hp : Measurable p) (hp1 : ∀ᵐ x ∂(volume.restrict (Icc a b)), 1 ≤ p x)
    {F : ι → ℝ → ℝ} {f : ℝ → ℝ}
    (hF : ∀ x ∈ Icc a b, Tendsto (fun j ↦ F j x) l (𝓝 (f x))) :
    eVarWBV p f a b ≤ liminf (fun j ↦ eVarWBV p (F j) a b) l := by
  rw [le_liminf_iff]; intro v hv
  rw [eVarWBV_def, lt_iSup_iff] at hv; obtain ⟨P, hlt⟩ := hv
  have htend : Tendsto (fun j ↦ ∑ k : Fin P.n, ENNReal.ofReal (|F j (P.right k) - F j (P.left k)| ^
      harmonicMeanExp p (P.left k) (P.right k))) l
      (𝓝 (∑ k : Fin P.n, ENNReal.ofReal (|f (P.right k) - f (P.left k)| ^
        harmonicMeanExp p (P.left k) (P.right k)))) := by
    refine tendsto_finsetSum _ fun k _ ↦ ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have hsub := (hF (P.right k) (P.mem_Icc_right k)).sub (hF (P.left k) (P.mem_Icc_left k))
    have hq : 0 ≤ harmonicMeanExp p (P.left k) (P.right k) := zero_le_one.trans
      (one_le_harmonicMeanExp (P.mem_Icc_left k).1 (P.left_lt_right k)
        (P.mem_Icc_right k).2 hp hp1)
    exact hsub.abs.rpow_const (Or.inr hq)
  exact (htend.eventually_const_lt hlt).mono fun _ hj ↦ hj.trans_le (sum_le_eVarWBV p _ P)

/-- Pointwise lower semicontinuity of `eVarWBV` on `[a, b]` when `1 ≤ p` a.e. on `[a, b]`. -/
theorem eVarWBV_le_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {p : ℝ → ℝ} {a b : ℝ}
    (hp : Measurable p) (hp1 : ∀ᵐ x ∂(volume.restrict (Icc a b)), 1 ≤ p x)
    {F : ι → ℝ → ℝ} {f : ℝ → ℝ} {B : ℝ≥0∞}
    (hF : ∀ x ∈ Icc a b, Tendsto (fun j ↦ F j x) l (𝓝 (f x)))
    (hB : ∀ᶠ j in l, eVarWBV p (F j) a b ≤ B) :
    eVarWBV p f a b ≤ B :=
  (eVarWBV_le_liminf_of_tendsto hp hp1 hF).trans (liminf_le_of_frequently_le' hB.frequently)

/-! ### Bridges to constant-exponent Wiener $p$-variation -/

private lemma sum_monotoneOn_le_partition_sum {a b : ℝ} (hab : a < b) {m : ℕ} {u : ℕ → ℝ}
    (hu : MonotoneOn u (Iic m)) (hus : ∀ i ≤ m, u i ∈ Icc a b)
    (Ψ Φ : ℝ → ℝ → ℝ≥0∞) (hdiag : ∀ x, Ψ x x = 0)
    (hstep : ∀ i ∈ Finset.range m, u i < u (i + 1) → Ψ (u i) (u (i + 1)) ≤ Φ (u i) (u (i + 1))) :
    ∃ P : Partition a b,
      (∑ i ∈ Finset.range m, Ψ (u i) (u (i + 1))) ≤ ∑ k : Fin P.n, Φ (P.left k) (P.right k) := by
  obtain ⟨P, hP⟩ := exists_partition_of_monotoneOn hab hu hus
  let S_lt := (Finset.range m).filter fun i ↦ u i < u (i + 1)
  classical
  choose κ hκ_left hκ_right using
    fun i (hi : i ∈ S_lt) ↦ hP i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
  have hinj : ∀ i₁ (hi₁ : i₁ ∈ S_lt) i₂ (hi₂ : i₂ ∈ S_lt), κ i₁ hi₁ = κ i₂ hi₂ → i₁ = i₂ := by
    intro i₁ hi₁ i₂ hi₂ heq; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ((Finset.mem_filter.mp hi₁).2.trans_le (hu (Finset.mem_range.mp
        (Finset.mem_filter.mp hi₁).1) (Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1).le
        hlt)).ne (by rw [← hκ_left i₁ hi₁, ← hκ_left i₂ hi₂, heq])
    · exact ((Finset.mem_filter.mp hi₂).2.trans_le (hu (Finset.mem_range.mp
        (Finset.mem_filter.mp hi₂).1) (Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1).le
        hlt)).ne (by rw [← hκ_left i₂ hi₂, ← hκ_left i₁ hi₁, heq])
  have hzero :
      (∑ i ∈ (Finset.range m).filter (fun i ↦ ¬ u i < u (i + 1)), Ψ (u i) (u (i + 1))) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [Finset.mem_filter, Finset.mem_range] at hi
      rw [le_antisymm (hu (Nat.le_of_lt hi.1) hi.1 (Nat.le_succ i)) (not_lt.mp hi.2), hdiag]
  refine ⟨P, ?_⟩
  calc (∑ i ∈ Finset.range m, Ψ (u i) (u (i + 1)))
      = (∑ i ∈ S_lt, Ψ (u i) (u (i + 1))) +
          ∑ i ∈ (Finset.range m).filter (fun i ↦ ¬ u i < u (i + 1)), Ψ (u i) (u (i + 1)) :=
        (Finset.sum_filter_add_sum_filter_not (Finset.range m)
          (fun i ↦ u i < u (i + 1)) (fun i ↦ Ψ (u i) (u (i + 1)))).symm
    _ = ∑ i ∈ S_lt, Ψ (u i) (u (i + 1)) := by rw [hzero, add_zero]
    _ ≤ ∑ i ∈ S_lt, Φ (u i) (u (i + 1)) := Finset.sum_le_sum fun i hi ↦
        hstep i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
    _ = ∑ k ∈ Finset.univ.image (fun i : S_lt ↦ κ i.val i.property), Φ (P.left k) (P.right k) := by
        rw [Finset.sum_image fun i₁ _ i₂ _ heq ↦ Subtype.ext
            (hinj i₁.val i₁.property i₂.val i₂.property heq),
          ← Finset.sum_coe_sort S_lt]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hκ_left i.val i.property, hκ_right i.val
            i.property]
    _ ≤ ∑ k : Fin P.n, Φ (P.left k) (P.right k) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ zero_le

private lemma ePVariationOn_Icc_le_of_step {q : ℝ} (hq : 0 < q) (f : ℝ → ℝ) (a b : ℝ)
    (Φ : ℝ → ℝ → ℝ≥0∞) (B : ℝ≥0∞)
    (hstep : ∀ x y, a ≤ x → x < y → y ≤ b → ENNReal.ofReal (|f y - f x| ^ q) ≤ Φ x y)
    (hB : ∀ P : Partition a b, (∑ k : Fin P.n, Φ (P.left k) (P.right k)) ≤ B) :
    ePVariationOn q f (Icc a b) ≤ B := by
  rcases lt_trichotomy a b with hab | rfl | hab
  · rw [ePVariationOn_le_iff]; intro m u hu hus
    obtain ⟨P, hP⟩ := sum_monotoneOn_le_partition_sum hab hu hus
      (fun x y ↦ edist (f y) (f x) ^ q) Φ (fun x ↦ by simp [ENNReal.zero_rpow_of_pos hq])
      (fun i him hui ↦ by
        rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le]
        exact hstep (u i) (u (i + 1)) (hus i (Finset.mem_range.mp him).le).1 hui
          (hus (i + 1) (Finset.mem_range.mp him)).2)
    exact hP.trans (hB P)
  · simp [ePVariationOn_subsingleton hq f subsingleton_singleton]
  · simp [Icc_eq_empty_of_lt hab, ePVariationOn_empty]

/-- Agreement between constant-exponent `eVarWBV (fun _ ↦ q) f a b` and `ePVariationOn`
on `[a, b]` for all `1 ≤ q`. -/
theorem eVarWBV_const_eq_ePVariationOn {q : ℝ} (hq : 1 ≤ q) (f : ℝ → ℝ) (a b : ℝ) :
    eVarWBV (fun _ ↦ q) f a b = ePVariationOn q f (Icc a b) := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  apply le_antisymm
  · rw [eVarWBV_le_iff]; intro P; have hab : a < b := P.lt_of_partition
    let u : ℕ → ℝ := fun i ↦ if hi : i < P.n + 1 then P.pts ⟨i, hi⟩ else b
    have hu : MonotoneOn u (Iic P.n) := fun i hi j hj hij ↦ by
      simp only [u, dite_eq_left (Nat.lt_succ_of_le hi), dite_eq_left (Nat.lt_succ_of_le hj)]
      exact P.strictMono.monotone (Fin.mk_le_mk.mpr hij)
    have hus : ∀ i ≤ P.n, u i ∈ Icc a b := fun i hi ↦ by
      simp only [u, dite_eq_left (Nat.lt_succ_of_le hi)]
      exact P.mem_Icc_pts ⟨i, Nat.lt_succ_of_le hi⟩
    have hsum : (∑ k : Fin P.n, ENNReal.ofReal (|f (P.right k) - f (P.left k)| ^
        harmonicMeanExp (fun _ ↦ q) (P.left k) (P.right k))) =
        ∑ i ∈ Finset.range P.n, edist (f (u (i + 1))) (f (u i)) ^ q := by
      rw [Finset.sum_fin_eq_sum_range]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt : i < P.n := Finset.mem_range.mp hi
      have hL : P.left ⟨i, hi_lt⟩ = u i := by
        simp only [Partition.left, u, dite_eq_left (Nat.lt_succ_of_lt hi_lt)]; rfl
      have hR : P.right ⟨i, hi_lt⟩ = u (i + 1) := by
        simp only [Partition.right, u, dite_eq_left (Nat.succ_lt_succ hi_lt)]; rfl
      rw [dite_eq_left hi_lt,
        harmonicMeanExp_const hq_pos (P.left_lt_right ⟨i, hi_lt⟩), hL, hR,
        edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le]
    exact hsum ▸ ePVariationOn.sum_le_of_monotoneOn_Iic hu hus
  · exact ePVariationOn_Icc_le_of_step hq_pos f a b
      (fun x y ↦ ENNReal.ofReal (|f y - f x| ^ harmonicMeanExp (fun _ ↦ q) x y)) _
      (fun x y _ hxy _ ↦ by rw [harmonicMeanExp_const hq_pos hxy]) (sum_le_eVarWBV (fun _ ↦ q) f)

private lemma rpow_le_rpow_add_rpow {d q M : ℝ} (hd : 0 ≤ d) (hq : 1 ≤ q) (hqM : q ≤ M) :
    d ^ M ≤ d ^ q + (d ^ q) ^ M := by
  have hq_nonneg : 0 ≤ q := zero_le_one.trans hq; have hM_nonneg : 0 ≤ M := hq_nonneg.trans hqM
  rcases le_or_gt d 1 with hd1 | hd1
  · exact (Real.rpow_le_rpow_of_exponent_ge' hd hd1 hq_nonneg hqM).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg (Real.rpow_nonneg hd q) M))
  · exact (Real.rpow_le_rpow hd (by simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hd1.le hq) hM_nonneg).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg hd q))

private lemma sum_rpow_le_rpow_sum_ennreal {ι : Type*} (s : Finset ι) (g : ι → ℝ≥0∞) {r : ℝ}
    (hr : 1 ≤ r) : (∑ i ∈ s, g i ^ r) ≤ (∑ i ∈ s, g i) ^ r := by
  induction s using Finset.cons_induction with
  | empty => simp [ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le hr)]
  | cons _ _ _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (add_le_add le_rfl ih).trans (ENNReal.add_rpow_le_rpow_add _ _ hr)

/-- Comparison bridge from constant-exponent Wiener $M$-variation to variable-exponent Wiener
variation when `1 ≤ p ≤ M` a.e. on `[a, b]`. -/
theorem ePVariationOn_le_eVarWBV_of_ae_le {p : ℝ → ℝ} {M : ℝ} (hM : 1 ≤ M) {a b : ℝ}
    (hp : Measurable p) (hp1 : ∀ᵐ x ∂(volume.restrict (Icc a b)), 1 ≤ p x)
    (hpM : ∀ᵐ x ∂(volume.restrict (Icc a b)), p x ≤ M) (f : ℝ → ℝ) :
    ePVariationOn M f (Icc a b) ≤ eVarWBV p f a b + eVarWBV p f a b ^ M := by
  have hM_pos : 0 < M := zero_lt_one.trans_le hM
  let term : ℝ → ℝ → ℝ≥0∞ := fun x y ↦ ENNReal.ofReal (|f y - f x| ^ harmonicMeanExp p x y)
  refine ePVariationOn_Icc_le_of_step hM_pos f a b (fun x y ↦ term x y + term x y ^ M) _ ?_ ?_
  · intro x y hax hxy hyb
    have hnn : 0 ≤ |f y - f x| ^ harmonicMeanExp p x y := Real.rpow_nonneg (abs_nonneg _) _
    refine (ENNReal.ofReal_le_ofReal (rpow_le_rpow_add_rpow (abs_nonneg _)
      (one_le_harmonicMeanExp hax hxy hyb hp hp1)
      (harmonicMeanExp_le_of_ae_le_const hax hxy hyb hp hp1 hpM))).trans_eq ?_
    rw [ENNReal.ofReal_add hnn (Real.rpow_nonneg hnn M),
      ENNReal.ofReal_rpow_of_nonneg hnn hM_pos.le]
  · intro P
    have hP_le : (∑ k : Fin P.n, term (P.left k) (P.right k)) ≤ eVarWBV p f a b :=
      sum_le_eVarWBV p f P
    rw [Finset.sum_add_distrib]
    exact add_le_add hP_le ((sum_rpow_le_rpow_sum_ennreal Finset.univ _ hM).trans
      (ENNReal.rpow_le_rpow hP_le hM_pos.le))

/-- Sharp unit-increment comparison bridge: if `1 ≤ p ≤ M` a.e. on `[a, b]` and increments of `f`
on `[a, b]` satisfy `|f y - f x| ≤ 1`, then `ePVariationOn M f (Icc a b) ≤ eVarWBV p f a b`. -/
theorem ePVariationOn_le_eVarWBV_of_dist_le_one {p : ℝ → ℝ} {M : ℝ} (hM : 1 ≤ M) {a b : ℝ}
    (hp : Measurable p) (hp1 : ∀ᵐ x ∂(volume.restrict (Icc a b)), 1 ≤ p x)
    (hpM : ∀ᵐ x ∂(volume.restrict (Icc a b)), p x ≤ M) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |f y - f x| ≤ 1) :
    ePVariationOn M f (Icc a b) ≤ eVarWBV p f a b := by
  refine ePVariationOn_Icc_le_of_step (zero_lt_one.trans_le hM) f a b
    (fun x y ↦ ENNReal.ofReal (|f y - f x| ^ harmonicMeanExp p x y)) _ ?_ (sum_le_eVarWBV p f)
  intro x y hax hxy hyb
  exact ENNReal.ofReal_le_ofReal <| Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _)
    (hf x ⟨hax, hxy.le.trans hyb⟩ y ⟨hax.trans hxy.le, hyb⟩)
    (zero_le_one.trans (one_le_harmonicMeanExp hax hxy hyb hp hp1))
    (harmonicMeanExp_le_of_ae_le_const hax hxy hyb hp hp1 hpM)

/-- Finiteness of variable-exponent Wiener variation with `1 ≤ p ≤ M` a.e. on `[a, b]` implies
finite constant-exponent Wiener $M$-variation on `[a, b]`. -/
theorem HasFiniteVarWBV.hasFinitePVariationOn {p : ℝ → ℝ} {M : ℝ} (hM : 1 ≤ M) {a b : ℝ}
    (hp : Measurable p) (hp1 : ∀ᵐ x ∂(volume.restrict (Icc a b)), 1 ≤ p x)
    (hpM : ∀ᵐ x ∂(volume.restrict (Icc a b)), p x ≤ M)
    {f : ℝ → ℝ} (hf : HasFiniteVarWBV p f a b) :
    HasFinitePVariationOn M f (Icc a b) := by
  rw [hasFinitePVariationOn_iff]
  exact ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨hf, ENNReal.rpow_ne_top_of_nonneg (zero_le_one.trans hM) hf⟩)
    (ePVariationOn_le_eVarWBV_of_ae_le hM hp hp1 hpM f)

end VariableWiener

end
