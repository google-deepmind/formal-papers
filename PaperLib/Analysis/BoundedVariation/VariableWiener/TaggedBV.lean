module

public import PaperLib.Analysis.BoundedVariation.VariableWiener.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Herda Two-Variable Modular and Castillo–Merentes–Rafeiro Tagged Bounded Variation

Formalizes Herda's two-variable variation modular and the Castillo–Merentes–Rafeiro tagged
variable-exponent Wiener bounded variation space on compact real intervals `[a, b]`.

## Main declarations

- `VariableWiener.eHerdaVar`, `VariableWiener.HasFiniteHerdaVar`,
  `VariableWiener.eHerdaVar_harmonicMeanExp`, `VariableWiener.eHerdaVar_harmonicMeanExp_eq_div`:
  Herda's two-variable modular over `VariableWiener.Partition`.
- `VariableWiener.TaggedPartition`, `VariableWiener.TaggedPartition.single`,
  `VariableWiener.TaggedPartition.toPartition`, `VariableWiener.TaggedPartition.sum_sub_eq`:
  Castillo–Merentes–Rafeiro tagged partitions and telescoping increments.
- `VariableWiener.eTaggedVar`, `VariableWiener.taggedVar`, `VariableWiener.HasFiniteTaggedVar`,
  `VariableWiener.eTaggedVar_convex_le`, `VariableWiener.eTaggedVar_smul_le_of_le_one`,
  `VariableWiener.rpow_dist_le_eTaggedVar`,
  `VariableWiener.eHerdaVar_harmonicMeanExp_le_eTaggedVar`,
  `VariableWiener.eVarWBV_le_eTaggedVar`: tagged variable-exponent variation and modular
  comparison with `eVarWBV`.
- `VariableWiener.taggedLuxemburg`, `VariableWiener.dist_le_taggedLuxemburg`,
  `VariableWiener.taggedLuxemburg_add_le`, `VariableWiener.taggedLuxemburg_smul`,
  `VariableWiener.taggedLuxemburg_eq_zero_iff`: Luxemburg gauge and norm axioms.
- `VariableWiener.extendZero`, `VariableWiener.TaggedBVSpace`,
  `VariableWiener.TaggedBVSpace.instNormedAddCommGroupTaggedBVSpace`,
  `VariableWiener.TaggedBVSpace.instNormedSpaceTaggedBVSpace`,
  `VariableWiener.TaggedBVSpace.abs_apply_le_norm`, `VariableWiener.TaggedBVSpace.ramp`,
  `VariableWiener.TaggedBVSpace.norm_ramp`,
  `VariableWiener.TaggedBVSpace.instNontrivialTaggedBVSpace`: bundled normed space `TaggedBVSpace`.

## References

* Ani Ozbetelashvili, Shalva Zviadadze, *On the generalized Wiener bounded variation spaces with
  p-variable*, arXiv:2201.11537 (2022) (source licensed under CC0 1.0).
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace VariableWiener

/-! ### Herda's Two-Variable Modular -/


/-- Herda's two-variable modular of `f : ℝ → ℝ` with exponent `p : ℝ → ℝ → ℝ` on
`[a, b]`. -/
@[expose] noncomputable def eHerdaVar (p : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    ℝ≥0∞ :=
  ⨆ P : Partition a b,
    ∑ k : Fin P.n, ENNReal.ofReal (|f (P.right k) - f (P.left k)| ^ p (P.right k) (P.left k))

/-- Unfolding of `eHerdaVar`. -/
theorem eHerdaVar_def (p : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (a b : ℝ) : eHerdaVar p f a b =
    ⨆ P : Partition a b, ∑ k : Fin P.n,
      ENNReal.ofReal (|f (P.right k) - f (P.left k)| ^ p (P.right k) (P.left k)) := rfl

/-- Predicate stating that `f` has finite Herda two-variable variation on `[a, b]`. -/
@[expose] def HasFiniteHerdaVar (p : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  eHerdaVar p f a b ≠ ⊤

@[simp, grind =] theorem hasFiniteHerdaVar_iff (p : ℝ → ℝ → ℝ) (f : ℝ → ℝ)
    (a b : ℝ) :
    HasFiniteHerdaVar p f a b ↔ eHerdaVar p f a b ≠ ⊤ := Iff.rfl

/-- Harmonic-mean exponent identity for Herda's two-variable modular. -/
theorem eHerdaVar_harmonicMeanExp (q f : ℝ → ℝ) (a b : ℝ) :
    eHerdaVar (fun y x ↦ ((x - y)⁻¹ * ∫ t in y..x, (q t)⁻¹)⁻¹) f a b =
      ⨆ P : Partition a b, ∑ k : Fin P.n, ENNReal.ofReal (|f (P.right k) - f (P.left k)| ^
        ((P.right k - P.left k)⁻¹ * ∫ t in P.left k..P.right k, (q t)⁻¹)⁻¹) := by
  rw [eHerdaVar_def]; refine iSup_congr fun P ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  conv_lhs => rw [intervalIntegral.integral_symm,
    show P.left k - P.right k = -(P.right k - P.left k) from by ring, inv_neg, neg_mul_neg]

/-- Quotient form of `eHerdaVar_harmonicMeanExp` with exponent
`(tₖ₊₁ - tₖ) / ∫ t in tₖ..tₖ₊₁, (q t)⁻¹`. -/
theorem eHerdaVar_harmonicMeanExp_eq_div (q f : ℝ → ℝ) (a b : ℝ) :
    eHerdaVar (fun y x ↦ ((x - y)⁻¹ * ∫ t in y..x, (q t)⁻¹)⁻¹) f a b =
      ⨆ P : Partition a b, ∑ k : Fin P.n, ENNReal.ofReal (|f (P.right k) - f (P.left k)| ^
        ((P.right k - P.left k) / ∫ t in P.left k..P.right k, (q t)⁻¹)) := by
  rw [eHerdaVar_harmonicMeanExp]; refine iSup_congr fun P ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_inv, inv_inv, div_eq_mul_inv, mul_comm]

/-! ### Castillo–Merentes–Rafeiro Tagged Partitions -/

/-- A tagged partition of `[a, b]`, consisting of `n ≥ 1` strictly increasing nodes
`a = t₀ < t₁ < ⋯ < tₙ = b` together with tags `tag k ∈ [tₖ, tₖ₊₁]`. -/
@[ext]
structure TaggedPartition (a b : ℝ) where
  /-- Number of subintervals in the tagged partition. -/
  n : ℕ
  /-- Every tagged partition has at least one subinterval (`0 < n`). -/
  hn : 0 < n
  /-- Strictly increasing partition nodes `t₀ < t₁ < ⋯ < tₙ`. -/
  pts : Fin (n + 1) → ℝ
  /-- Strict monotonicity of the partition nodes. -/
  strictMono : StrictMono pts
  /-- Left endpoint condition `pts 0 = a`. -/
  left_eq : pts 0 = a
  /-- Right endpoint condition `pts ⟨n, Nat.lt_succ_self n⟩ = b`. -/
  right_eq : pts ⟨n, Nat.lt_succ_self n⟩ = b
  /-- Tag point selected in each subinterval `[tₖ, tₖ₊₁]`. -/
  tag : Fin n → ℝ
  /-- Membership condition `tₖ ≤ tag k ≤ tₖ₊₁` for each cell. -/
  tag_mem : ∀ k : Fin n, pts k.castSucc ≤ tag k ∧ tag k ≤ pts k.succ

namespace TaggedPartition

variable {a b : ℝ}

/-- Left endpoint `tₖ` of the `k`-th cell of `P`. -/
@[expose] def left (P : TaggedPartition a b) (k : Fin P.n) : ℝ := P.pts k.castSucc

/-- Right endpoint `tₖ₊₁` of the `k`-th cell of `P`. -/
@[expose] def right (P : TaggedPartition a b) (k : Fin P.n) : ℝ := P.pts k.succ

/-- Forgetful projection from `TaggedPartition a b` to `Partition a b`. -/
@[expose] def toPartition (P : TaggedPartition a b) : Partition a b :=
  ⟨P.n, P.hn, P.pts, P.strictMono, P.left_eq, P.right_eq⟩

@[simp, grind =] theorem toPartition_n (P : TaggedPartition a b) : P.toPartition.n = P.n := rfl

@[simp, grind =] theorem toPartition_left (P : TaggedPartition a b) (k : Fin P.n) :
    P.toPartition.left k = P.left k := rfl

@[simp, grind =] theorem toPartition_right (P : TaggedPartition a b) (k : Fin P.n) :
    P.toPartition.right k = P.right k := rfl

/-- Strict order `P.left k < P.right k` on each cell of `P`. -/
theorem left_lt_right (P : TaggedPartition a b) (k : Fin P.n) : P.left k < P.right k :=
  P.strictMono k.castSucc_lt_succ

/-- Existence of a tagged partition of `[a, b]` implies `a < b`. -/
theorem hab (P : TaggedPartition a b) : a < b := P.toPartition.lt_of_partition

/-- Every node `P.pts i` belongs to `Set.Icc a b`. -/
theorem pts_mem_Icc (P : TaggedPartition a b) (i : Fin (P.n + 1)) : P.pts i ∈ Set.Icc a b :=
  P.toPartition.mem_Icc_pts i

/-- Left cell endpoints `P.left k` belong to `Set.Icc a b`. -/
theorem left_mem_Icc (P : TaggedPartition a b) (k : Fin P.n) : P.left k ∈ Set.Icc a b :=
  P.pts_mem_Icc k.castSucc

/-- Right cell endpoints `P.right k` belong to `Set.Icc a b`. -/
theorem right_mem_Icc (P : TaggedPartition a b) (k : Fin P.n) : P.right k ∈ Set.Icc a b :=
  P.pts_mem_Icc k.succ

/-- Every tag `P.tag k` belongs to `Set.Icc a b`. -/
theorem tag_mem_Icc (P : TaggedPartition a b) (k : Fin P.n) : P.tag k ∈ Set.Icc a b :=
  ⟨(P.left_mem_Icc k).1.trans (P.tag_mem k).1, (P.tag_mem k).2.trans (P.right_mem_Icc k).2⟩

/-- Telescoping sum of increments `g (P.right k) - g (P.left k)` across `P`. -/
theorem sum_sub_eq (P : TaggedPartition a b) (g : ℝ → ℝ) :
    ∑ k : Fin P.n, (g (P.right k) - g (P.left k)) = g b - g a := by
  have htel : ∀ (m : ℕ) (u : Fin (m + 1) → ℝ),
      ∑ k : Fin m, (u k.succ - u k.castSucc) = u (Fin.last m) - u 0 := by
    intro m u; induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      have hsub := ih (fun i : Fin (m + 1) ↦ u i.castSucc)
      simp_rw [← Fin.succ_castSucc, Fin.castSucc_zero] at hsub; rw [hsub, Fin.succ_last]; abel
  have h := htel P.n (fun i ↦ g (P.pts i))
  exact h.trans (by rw [P.left_eq, show P.pts (Fin.last P.n) = b from P.right_eq])

/-- Single-cell tagged partition of `[a, b]` with tag `x ∈ Set.Icc a b` when `a < b`. -/
@[expose] def single {a b : ℝ} (hab : a < b) (x : ℝ) (hx : x ∈ Set.Icc a b) :
    TaggedPartition a b :=
  ⟨1, Nat.one_pos, fun i : Fin 2 ↦ if i.val = 0 then a else b,
    Fin.strictMono_iff_lt_succ.mpr fun k ↦ by fin_cases k; simpa using hab,
    rfl, rfl, fun _ ↦ x, fun k ↦ by fin_cases k; simpa using hx⟩

@[simp, grind =] theorem single_n {a b : ℝ} (hab : a < b) (x : ℝ) (hx : x ∈ Set.Icc a b) :
    (single hab x hx).n = 1 := rfl

@[simp, grind =] theorem single_left {a b : ℝ} (hab : a < b) (x : ℝ) (hx : x ∈ Set.Icc a b)
    (k : Fin (single hab x hx).n) : (single hab x hx).left k = a := by fin_cases k; rfl

@[simp, grind =] theorem single_right {a b : ℝ} (hab : a < b) (x : ℝ) (hx : x ∈ Set.Icc a b)
    (k : Fin (single hab x hx).n) : (single hab x hx).right k = b := by fin_cases k; rfl

@[simp, grind =] theorem single_tag {a b : ℝ} (hab : a < b) (x : ℝ) (hx : x ∈ Set.Icc a b)
    (k : Fin (single hab x hx).n) : (single hab x hx).tag k = x := by fin_cases k; rfl

end TaggedPartition

private def twoCell {a m b : ℝ} (ham : a < m) (hmb : m < b) (t₀ t₁ : ℝ)
    (ht₀ : t₀ ∈ Set.Icc a m) (ht₁ : t₁ ∈ Set.Icc m b) : TaggedPartition a b :=
  ⟨2, Nat.two_pos, fun i : Fin 3 ↦ if i.val = 0 then a else if i.val = 1 then m else b,
    Fin.strictMono_iff_lt_succ.mpr fun k ↦ by fin_cases k <;> simp [ham, hmb], rfl, rfl,
    fun k : Fin 2 ↦ if k.val = 0 then t₀ else t₁,
    fun k ↦ by fin_cases k <;> simpa using ‹_›⟩

private def threeCellMid {a x y b : ℝ} (hax : a < x) (hxy : x < y) (hyb : y < b) (z : ℝ)
    (hz : z ∈ Set.Icc x y) : TaggedPartition a b :=
  ⟨3, Nat.zero_lt_succ 2,
    fun i : Fin 4 ↦ if i.val = 0 then a else if i.val = 1 then x else if i.val = 2 then y else b,
    Fin.strictMono_iff_lt_succ.mpr fun k ↦ by fin_cases k <;> simp [hax, hxy, hyb], rfl, rfl,
    fun k : Fin 3 ↦ if k.val = 0 then a else if k.val = 1 then z else y, fun k ↦ by
      fin_cases k
      · exact ⟨le_rfl, hax.le⟩
      · exact hz
      · exact ⟨le_rfl, hyb.le⟩⟩

private lemma exists_taggedPartition_cell {a b x y z : ℝ} (hx : x ∈ Set.Icc a b)
    (hy : y ∈ Set.Icc a b) (hxy : x < y) (hz : z ∈ Set.Icc x y) :
    ∃ (P : TaggedPartition a b) (k : Fin P.n),
      P.left k = x ∧ P.right k = y ∧ P.tag k = z := by
  rcases eq_or_lt_of_le hx.1 with rfl | hax <;> rcases eq_or_lt_of_le hy.2 with rfl | hyb
  · exact ⟨TaggedPartition.single hxy z hz, ⟨0, Nat.one_pos⟩, rfl, rfl, rfl⟩
  · exact ⟨twoCell hxy hyb z y hz ⟨le_rfl, hyb.le⟩, ⟨0, Nat.two_pos⟩, rfl, rfl, rfl⟩
  · exact ⟨twoCell hax hxy a z ⟨le_rfl, hax.le⟩ hz, ⟨1, Nat.one_lt_two⟩, rfl, rfl, rfl⟩
  · exact ⟨threeCellMid hax hxy hyb z hz, ⟨1, Nat.one_lt_succ_succ 1⟩, rfl, rfl, rfl⟩

/-! ### Tagged Variable-Exponent Variation and Modular Calculus -/

/-- Castillo–Merentes–Rafeiro's extended tagged variable-exponent variation of `f` on
`[a, b]`. -/
@[expose] noncomputable def eTaggedVar (p f : ℝ → ℝ) (a b : ℝ) : ℝ≥0∞ :=
  ⨆ P : TaggedPartition a b,
    ∑ k : Fin P.n, ENNReal.ofReal (|f (P.right k) - f (P.left k)| ^ p (P.tag k))

/-- Unfolding of `eTaggedVar`. -/
theorem eTaggedVar_def (p f : ℝ → ℝ) (a b : ℝ) : eTaggedVar p f a b =
    ⨆ P : TaggedPartition a b, ∑ k : Fin P.n,
      ENNReal.ofReal (|f (P.right k) - f (P.left k)| ^ p (P.tag k)) := rfl

/-- Real-valued Castillo–Merentes–Rafeiro tagged variable-exponent variation on `[a, b]`. -/
@[expose] noncomputable def taggedVar (p f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (eTaggedVar p f a b).toReal

/-- Unfolding of `taggedVar`. -/
theorem taggedVar_def (p f : ℝ → ℝ) (a b : ℝ) :
    taggedVar p f a b = (eTaggedVar p f a b).toReal := rfl

/-- Nonnegativity of `taggedVar`. -/
theorem taggedVar_nonneg (p f : ℝ → ℝ) (a b : ℝ) : 0 ≤ taggedVar p f a b :=
  ENNReal.toReal_nonneg

/-- Predicate stating that `f` has finite tagged `p(·)`-variation on `[a, b]`. -/
@[expose] def HasFiniteTaggedVar (p f : ℝ → ℝ) (a b : ℝ) : Prop :=
  eTaggedVar p f a b ≠ ⊤

@[simp, grind =] theorem hasFiniteTaggedVar_iff (p f : ℝ → ℝ) (a b : ℝ) :
    HasFiniteTaggedVar p f a b ↔ eTaggedVar p f a b ≠ ⊤ := Iff.rfl

/-- Every tagged partition sum is bounded above by `eTaggedVar p f a b`. -/
theorem sum_le_eTaggedVar (p f : ℝ → ℝ) {a b : ℝ} (P : TaggedPartition a b) :
    ∑ k : Fin P.n, ENNReal.ofReal (|f (P.right k) - f (P.left k)| ^ p (P.tag k)) ≤
      eTaggedVar p f a b :=
  le_iSup (fun Q : TaggedPartition a b ↦
    ∑ k : Fin Q.n, ENNReal.ofReal (|f (Q.right k) - f (Q.left k)| ^ p (Q.tag k))) P

/-- Universal upper-bound characterization of `eTaggedVar p f a b ≤ C`. -/
theorem eTaggedVar_le_iff (p f : ℝ → ℝ) (a b : ℝ) (C : ℝ≥0∞) :
    eTaggedVar p f a b ≤ C ↔
    ∀ P : TaggedPartition a b,
      ∑ k : Fin P.n, ENNReal.ofReal (|f (P.right k) - f (P.left k)| ^ p (P.tag k)) ≤ C :=
  iSup_le_iff

@[simp, grind =] theorem eTaggedVar_of_le (p f : ℝ → ℝ) {a b : ℝ} (hab : b ≤ a) :
    eTaggedVar p f a b = 0 :=
  nonpos_iff_eq_zero.mp ((eTaggedVar_le_iff p f a b 0).mpr fun P ↦ False.elim
      (not_lt_of_ge hab P.hab))

@[simp, grind =] theorem taggedVar_of_le (p f : ℝ → ℝ) {a b : ℝ} (hab : b ≤ a) :
    taggedVar p f a b = 0 := by simp [taggedVar_def, hab]

@[simp] theorem eTaggedVar_neg (p f : ℝ → ℝ) (a b : ℝ) :
    eTaggedVar p (fun x ↦ -f x) a b = eTaggedVar p f a b := by
  refine iSup_congr fun P ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show -f (P.right k) - -f (P.left k) = -(f (P.right k) - f (P.left k)) from by ring, abs_neg]

@[simp] theorem taggedVar_neg (p f : ℝ → ℝ) (a b : ℝ) :
    taggedVar p (fun x ↦ -f x) a b = taggedVar p f a b := by simp [taggedVar_def]

/-- Congruence of `eTaggedVar` for functions agreeing on `Set.Icc a b`. -/
theorem eTaggedVar_congr_Icc {p f g : ℝ → ℝ} {a b : ℝ}
    (hfg : ∀ x ∈ Set.Icc a b, f x = g x) :
    eTaggedVar p f a b = eTaggedVar p g a b := by
  refine iSup_congr fun P ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hfg (P.right k) (P.right_mem_Icc k), hfg (P.left k) (P.left_mem_Icc k)]

@[simp] theorem eTaggedVar_zero {p : ℝ → ℝ} {a b : ℝ}
    (hp : ∀ x ∈ Set.Icc a b, p x ≠ 0) :
    eTaggedVar p 0 a b = 0 :=
  nonpos_iff_eq_zero.mp ((eTaggedVar_le_iff p 0 a b 0).mpr fun P ↦ by
    simp [Real.zero_rpow (hp _ (P.tag_mem_Icc _))])

@[simp] theorem taggedVar_zero {p : ℝ → ℝ} {a b : ℝ}
    (hp : ∀ x ∈ Set.Icc a b, p x ≠ 0) :
    taggedVar p 0 a b = 0 := by rw [taggedVar_def, eTaggedVar_zero hp, ENNReal.toReal_zero]

private lemma eTaggedVar_smul_div_eq (p f : ℝ → ℝ) (a b : ℝ) {c r : ℝ} (hc : c ≠ 0) :
    eTaggedVar p (fun x ↦ (c * f x) / r) a b = eTaggedVar p (fun x ↦ f x / (r / |c|)) a b := by
  have hcpos : 0 < |c| := abs_pos.mpr hc
  refine iSup_congr fun P ↦ Finset.sum_congr rfl fun k _ ↦ ?_; congr 2
  have hdiv : (c * f (P.right k)) / r - (c * f (P.left k)) / r =
      (c / |c|) * (f (P.right k) / (r / |c|) - f (P.left k) / (r / |c|)) := by field_simp
  rw [hdiv, abs_mul, abs_div, abs_abs, div_self hcpos.ne', one_mul]

/-- Convexity of `eTaggedVar` when `1 ≤ p x` on `[a, b]`. -/
theorem eTaggedVar_convex_le {p : ℝ → ℝ} {a b : ℝ} (hp : ∀ x ∈ Set.Icc a b, 1 ≤ p x)
    (f g : ℝ → ℝ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
    eTaggedVar p (fun x ↦ u * f x + v * g x) a b ≤
      ENNReal.ofReal u * eTaggedVar p f a b + ENNReal.ofReal v * eTaggedVar p g a b := by
  rw [eTaggedVar_le_iff]; intro P
  have hsum : ∀ k : Fin P.n, ENNReal.ofReal (|(u * f (P.right k) + v * g (P.right k)) -
      (u * f (P.left k) + v * g (P.left k))| ^ p (P.tag k)) ≤
      ENNReal.ofReal u * ENNReal.ofReal (|f (P.right k) - f (P.left k)| ^ p (P.tag k)) +
        ENNReal.ofReal v * ENNReal.ofReal (|g (P.right k) - g (P.left k)| ^ p (P.tag k)) := by
    intro k; have hpk : 1 ≤ p (P.tag k) := hp (P.tag k) (P.tag_mem_Icc k)
    have htri : |(u * f (P.right k) + v * g (P.right k)) -
        (u * f (P.left k) + v * g (P.left k))| ≤
        u * |f (P.right k) - f (P.left k)| + v * |g (P.right k) - g (P.left k)| := by
      rw [show (u * f (P.right k) + v * g (P.right k)) - (u * f (P.left k) + v * g (P.left k)) =
          u * (f (P.right k) - f (P.left k)) + v * (g (P.right k) - g (P.left k)) by ring]
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv])
    have hconv := (convexOn_rpow hpk).2 (mem_Ici.mpr (abs_nonneg (f (P.right k) - f (P.left k))))
      (mem_Ici.mpr (abs_nonneg (g (P.right k) - g (P.left k)))) hu hv huv
    simp only [smul_eq_mul] at hconv
    refine (ENNReal.ofReal_le_ofReal
      ((Real.rpow_le_rpow (abs_nonneg _) htri (zero_le_one.trans hpk)).trans hconv)).trans_eq ?_
    rw [ENNReal.ofReal_add (mul_nonneg hu (Real.rpow_nonneg (abs_nonneg _) _))
        (mul_nonneg hv (Real.rpow_nonneg (abs_nonneg _) _)),
      ENNReal.ofReal_mul hu, ENNReal.ofReal_mul hv]
  refine (Finset.sum_le_sum fun k _ ↦ hsum k).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  exact add_le_add (mul_le_mul_right (sum_le_eTaggedVar p f P) _)
    (mul_le_mul_right (sum_le_eTaggedVar p g P) _)

/-- Unit-ball modular contraction
`eTaggedVar p (c • f) a b ≤ ENNReal.ofReal |c| * eTaggedVar p f a b` for `|c| ≤ 1`. -/
theorem eTaggedVar_smul_le_of_le_one {p : ℝ → ℝ} {a b : ℝ}
    (hp : ∀ x ∈ Set.Icc a b, 1 ≤ p x) (f : ℝ → ℝ) {c : ℝ} (hc : |c| ≤ 1) :
    eTaggedVar p (fun x ↦ c * f x) a b ≤ ENNReal.ofReal |c| * eTaggedVar p f a b := by
  rw [eTaggedVar_le_iff]; intro P
  have hterm : ∀ k : Fin P.n, ENNReal.ofReal (|c * f (P.right k) - c * f (P.left k)| ^
      p (P.tag k)) ≤ ENNReal.ofReal |c| *
      ENNReal.ofReal (|f (P.right k) - f (P.left k)| ^ p (P.tag k)) := by
    intro k; have hpk : 1 ≤ p (P.tag k) := hp (P.tag k) (P.tag_mem_Icc k)
    have hcpow : |c| ^ p (P.tag k) ≤ |c| := by
      rcases eq_or_lt_of_le (abs_nonneg c) with hc0 | hcpos
      · rw [← hc0, Real.zero_rpow (zero_lt_one.trans_le hpk).ne']
      · simpa using Real.rpow_le_rpow_of_exponent_ge hcpos hc hpk
    refine (ENNReal.ofReal_le_ofReal ?_).trans_eq (ENNReal.ofReal_mul (abs_nonneg c))
    rw [← mul_sub, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg _)]
    exact mul_le_mul_of_nonneg_right hcpow (Real.rpow_nonneg (abs_nonneg _) _)
  refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans ?_
  rw [← Finset.mul_sum]; exact mul_le_mul_right (sum_le_eTaggedVar p f P) _

/-- Pointwise increment `rpow` lower bound for `eTaggedVar` when `x < y` in `[a, b]`. -/
theorem rpow_dist_le_eTaggedVar_of_lt {p f : ℝ → ℝ} {a b x y z : ℝ}
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hxy : x < y) (hz : z ∈ Set.Icc x y) :
    ENNReal.ofReal (|f y - f x| ^ p z) ≤ eTaggedVar p f a b := by
  obtain ⟨P, k, hleft, hright, htag⟩ := exists_taggedPartition_cell hx hy hxy hz
  rw [← hleft, ← hright, ← htag]
  exact (Finset.single_le_sum (f := fun j : Fin P.n ↦
    ENNReal.ofReal (|f (P.right j) - f (P.left j)| ^ p (P.tag j)))
    (fun _ _ ↦ bot_le) (Finset.mem_univ k)).trans (sum_le_eTaggedVar p f P)

/-- Pointwise increment `rpow` lower bound for `eTaggedVar` when `x ≤ y` in `[a, b]`
and `0 < p z`. -/
theorem rpow_dist_le_eTaggedVar {p f : ℝ → ℝ} {a b x y z : ℝ}
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hxy : x ≤ y) (hz : z ∈ Set.Icc x y)
    (hpz : 0 < p z) : ENNReal.ofReal (|f y - f x| ^ p z) ≤ eTaggedVar p f a b := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp [Real.zero_rpow hpz.ne']
  · exact rpow_dist_le_eTaggedVar_of_lt hx hy hlt hz

private lemma exists_harmonicMean_tag {q : ℝ → ℝ} {a b u v : ℝ}
    (hq_cont : ContinuousOn q (Set.Icc a b)) (hq_pos : ∀ x ∈ Set.Icc a b, 0 < q x)
    (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b) (huv : u < v) :
    ∃ ξ ∈ Set.Icc u v, q ξ = ((v - u)⁻¹ * ∫ t in u..v, (q t)⁻¹)⁻¹ := by
  have hsub : Set.Icc u v ⊆ Set.Icc a b := Set.Icc_subset_Icc hu.1 hv.2
  let g : ℝ → ℝ := fun t ↦ (q t)⁻¹
  have hg_cont : ContinuousOn g (Set.Icc u v) :=
    (hq_cont.mono hsub).inv₀ fun t ht ↦ (hq_pos t (hsub ht)).ne'
  obtain ⟨xmin, hxmin_m, hxmin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨u, left_mem_Icc.mpr huv.le⟩ hg_cont
  obtain ⟨xmax, hxmax_m, hxmax⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨u, left_mem_Icc.mpr huv.le⟩ hg_cont
  have hg_int : IntervalIntegrable g MeasureTheory.volume u v :=
    hg_cont.intervalIntegrable_of_Icc huv.le
  have hvu : 0 < v - u := sub_pos.mpr huv
  have havg : (v - u)⁻¹ * ∫ t in u..v, g t ∈ Set.Icc (g xmin) (g xmax) := by
    refine ⟨(le_inv_mul_iff₀ hvu).mpr ?_, (inv_mul_le_iff₀ hvu).mpr ?_⟩
    · simpa [intervalIntegral.integral_const, smul_eq_mul] using
        intervalIntegral.integral_mono_on huv.le intervalIntegrable_const hg_int
          fun _ ht ↦ hxmin ht
    · simpa [intervalIntegral.integral_const, smul_eq_mul] using
        intervalIntegral.integral_mono_on huv.le hg_int intervalIntegrable_const
          fun _ ht ↦ hxmax ht
  rcases le_total xmin xmax with hle | hle
  · obtain ⟨ξ, hξm, hξ⟩ := intermediate_value_Icc hle
      (hg_cont.mono (Set.Icc_subset_Icc hxmin_m.1 hxmax_m.2)) havg
    exact ⟨ξ, Set.Icc_subset_Icc hxmin_m.1 hxmax_m.2 hξm,
      by rw [← show (q ξ)⁻¹ = _ from hξ, inv_inv]⟩
  · obtain ⟨ξ, hξm, hξ⟩ := intermediate_value_Icc' hle
      (hg_cont.mono (Set.Icc_subset_Icc hxmax_m.1 hxmin_m.2)) havg
    exact ⟨ξ, Set.Icc_subset_Icc hxmax_m.1 hxmin_m.2 hξm,
      by rw [← show (q ξ)⁻¹ = _ from hξ, inv_inv]⟩

/-- Comparison between Herda's harmonic-mean modular and Castillo–Merentes–Rafeiro's tagged
variation for positive continuous exponent functions `q` on `[a, b]`. -/
theorem eHerdaVar_harmonicMeanExp_le_eTaggedVar {q : ℝ → ℝ} {a b : ℝ}
    (hq_cont : ContinuousOn q (Set.Icc a b)) (hq_pos : ∀ x ∈ Set.Icc a b, 0 < q x)
    (f : ℝ → ℝ) :
    eHerdaVar (fun y x ↦ ((x - y)⁻¹ * ∫ t in y..x, (q t)⁻¹)⁻¹) f a b ≤
      eTaggedVar q f a b := by
  rw [eHerdaVar_harmonicMeanExp]; refine iSup_le fun P ↦ ?_
  choose tag htag_mem htag_eq using fun k : Fin P.n ↦ exists_harmonicMean_tag hq_cont hq_pos
    (P.mem_Icc_left k) (P.mem_Icc_right k) (P.left_lt_right k)
  let P' : TaggedPartition a b := ⟨P.n, P.hn, P.pts, P.strictMono, P.left_eq, P.right_eq,
    tag, htag_mem⟩
  refine (Finset.sum_le_sum fun k _ ↦ ?_).trans (sum_le_eTaggedVar q f P')
  rw [htag_eq k]; rfl

private lemma exists_tag_rpow_le {p : ℝ → ℝ} {a b c d : ℝ} (hac : a ≤ c) (hcd : c < d)
    (hdb : d ≤ b) (hp : Measurable p) (hp1 : ∀ x ∈ Set.Icc a b, 1 ≤ p x) (r : ℝ) :
    ∃ z ∈ Set.Icc c d, |r| ^ harmonicMeanExp p c d ≤ |r| ^ p z := by
  obtain ⟨x, hx, y, hy, hpx, hpy⟩ := exists_le_harmonicMeanExp_le hcd hp
    (fun z hz ↦ hp1 z ⟨hac.trans hz.1, hz.2.trans hdb⟩)
  rcases lt_or_ge |r| 1 with hr | hr
  · exact ⟨x, hx, Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg r) hr.le
      (zero_le_one.trans (hp1 x ⟨hac.trans hx.1, hx.2.trans hdb⟩)) hpx⟩
  · exact ⟨y, hy, Real.rpow_le_rpow_of_exponent_le hr hpy⟩

/-- Modular comparison `eVarWBV p f a b ≤ eTaggedVar p f a b` for measurable exponents `p ≥ 1`
on `[a, b]` (`a < b` and bounded-above range are retained to match the standard bounded-exponent
statement). -/
theorem eVarWBV_le_eTaggedVar {p : ℝ → ℝ} {a b : ℝ} :
    (hab : a < b) → (hp : Measurable p) → (hp1 : ∀ x ∈ Set.Icc a b, 1 ≤ p x) →
    (hp_bdd : BddAbove (Set.range fun x : Set.Icc a b ↦ p x.val)) → (f : ℝ → ℝ) →
    eVarWBV p f a b ≤ eTaggedVar p f a b := by
  intro hab hp hp1 hp_bdd f
  classical
  obtain ⟨M, hM⟩ := hp_bdd
  have hM1 : 1 ≤ M :=
    (hp1 a (left_mem_Icc.mpr hab.le)).trans (hM ⟨⟨a, left_mem_Icc.mpr hab.le⟩, rfl⟩)
  rcases lt_or_ge M 1 with hlt | _
  · exact absurd hlt hM1.not_gt
  · rw [eVarWBV_le_iff]; intro P
    choose tag htag_mem htag_pow using fun k : Fin P.n ↦
      exists_tag_rpow_le (P.mem_Icc_left k).1 (P.left_lt_right k) (P.mem_Icc_right k).2
        hp hp1 (f (P.right k) - f (P.left k))
    let P' : TaggedPartition a b := ⟨P.n, P.hn, P.pts, P.strictMono, P.left_eq, P.right_eq,
      tag, htag_mem⟩
    exact (Finset.sum_le_sum fun k _ ↦ ENNReal.ofReal_le_ofReal (htag_pow k)).trans
      (sum_le_eTaggedVar p f P')

/-! ### Luxemburg Norm on Tagged Variable-Exponent BV Functions -/

/-- The Luxemburg gauge `inf {r > 0 | eTaggedVar p (f / r) a b ≤ 1}` of `f` on `[a, b]`. -/
@[expose] noncomputable def taggedLuxemburg (p f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ eTaggedVar p (fun x ↦ f x / r) a b ≤ 1}

/-- Unfolding of `taggedLuxemburg`. -/
theorem taggedLuxemburg_def (p f : ℝ → ℝ) (a b : ℝ) : taggedLuxemburg p f a b =
    sInf {r : ℝ | 0 < r ∧ eTaggedVar p (fun x ↦ f x / r) a b ≤ 1} := rfl

/-- Nonnegativity of `taggedLuxemburg`. -/
theorem taggedLuxemburg_nonneg (p f : ℝ → ℝ) (a b : ℝ) : 0 ≤ taggedLuxemburg p f a b :=
  Real.sInf_nonneg fun _ hr ↦ hr.1.le

/-- Upper bound on `taggedLuxemburg` from any admissible `r > 0`. -/
theorem taggedLuxemburg_le {p f : ℝ → ℝ} {a b r : ℝ} (hr : 0 < r)
    (hmod : eTaggedVar p (fun x ↦ f x / r) a b ≤ 1) : taggedLuxemburg p f a b ≤ r :=
  csInf_le ⟨0, fun _ hs ↦ hs.1.le⟩ ⟨hr, hmod⟩

@[simp, grind =] theorem taggedLuxemburg_of_le (p f : ℝ → ℝ) {a b : ℝ} (hab : b ≤ a) :
    taggedLuxemburg p f a b = 0 := by
  rw [taggedLuxemburg_def, show {r : ℝ | 0 < r ∧ eTaggedVar p (fun x ↦ f x / r) a b ≤ 1} =
    Set.Ioi 0 from by ext r; simp [hab], csInf_Ioi]

@[simp] theorem taggedLuxemburg_neg (p f : ℝ → ℝ) (a b : ℝ) :
    taggedLuxemburg p (fun x ↦ -f x) a b = taggedLuxemburg p f a b := by
  rw [taggedLuxemburg_def, taggedLuxemburg_def]; congr 1; ext r
  exact and_congr_right fun _ ↦ by
    rw [show (fun x ↦ (-f x) / r) = fun x ↦ -(f x / r) from by ext x; ring, eTaggedVar_neg]

/-- Congruence of `taggedLuxemburg` for functions agreeing on `Set.Icc a b`. -/
theorem taggedLuxemburg_congr_Icc {p f g : ℝ → ℝ} {a b : ℝ}
    (hfg : ∀ x ∈ Set.Icc a b, f x = g x) :
    taggedLuxemburg p f a b = taggedLuxemburg p g a b := by
  rw [taggedLuxemburg_def, taggedLuxemburg_def]; congr 1; ext r
  exact and_congr_right fun _ ↦ by rw [eTaggedVar_congr_Icc fun x hx ↦ by rw [hfg x hx]]

@[simp] theorem taggedLuxemburg_zero {p : ℝ → ℝ} {a b : ℝ}
    (hp : ∀ x ∈ Set.Icc a b, p x ≠ 0) :
    taggedLuxemburg p 0 a b = 0 := by
  have hset : {r : ℝ | 0 < r ∧ eTaggedVar p (fun x ↦ (0 : ℝ → ℝ) x / r) a b ≤ 1} =
      Set.Ioi 0 := by
    ext r; simp only [Set.mem_ofPred_eq, Pi.zero_apply, zero_div, Set.mem_Ioi,
      and_iff_left_iff_imp]
    intro _
    rw [show (fun _ : ℝ ↦ (0 : ℝ)) = 0 from rfl, eTaggedVar_zero hp]
    exact zero_le_one
  rw [taggedLuxemburg_def, hset, csInf_Ioi]

private lemma dist_le_taggedLuxemburg_of_lt {p : ℝ → ℝ} {a b : ℝ}
    (hp : ∀ u ∈ Set.Icc a b, 1 ≤ p u) {f : ℝ → ℝ}
    (hf : ∃ r : ℝ, 0 < r ∧ eTaggedVar p (fun u ↦ f u / r) a b ≤ 1)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hxy : x < y) :
    |f y - f x| ≤ taggedLuxemburg p f a b := by
  refine le_csInf hf ?_; rintro r ⟨hr, hmod⟩
  have hcell := rpow_dist_le_eTaggedVar_of_lt (p := p) (f := fun u ↦ f u / r) hx hy hxy
    (left_mem_Icc.mpr hxy.le)
  have hrpow1 : (|f y - f x| / r) ^ p x ≤ 1 := by
    have hreal : |f y / r - f x / r| ^ p x ≤ 1 := ENNReal.ofReal_le_one.mp (hcell.trans hmod)
    rwa [← sub_div, abs_div, abs_of_pos hr] at hreal
  refine (div_le_one hr).mp ?_
  by_contra hgt; push Not at hgt
  exact not_lt_of_ge hrpow1 (Real.one_lt_rpow hgt (zero_lt_one.trans_le (hp x hx)))

/-- Pointwise oscillation bound `|f y - f x| ≤ taggedLuxemburg p f a b` for `x, y ∈ Set.Icc a b`
when `1 ≤ p` on `[a, b]` and `f` lies in the modular space. -/
theorem dist_le_taggedLuxemburg {p : ℝ → ℝ} {a b : ℝ}
    (hp : ∀ u ∈ Set.Icc a b, 1 ≤ p u)
    {f : ℝ → ℝ} (hf : ∃ r : ℝ, 0 < r ∧ eTaggedVar p (fun u ↦ f u / r) a b ≤ 1)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    |f y - f x| ≤ taggedLuxemburg p f a b := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact dist_le_taggedLuxemburg_of_lt hp hf hx hy hlt
  · simp [taggedLuxemburg_nonneg]
  · rw [abs_sub_comm]; exact dist_le_taggedLuxemburg_of_lt hp hf hy hx hgt

private lemma eTaggedVar_convex_comb_div_le_one {p : ℝ → ℝ} {a b : ℝ}
    (hp : ∀ x ∈ Set.Icc a b, 1 ≤ p x) {f g : ℝ → ℝ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hf₁ : eTaggedVar p (fun x ↦ f x / r₁) a b ≤ 1) (hr₂ : 0 < r₂)
    (hg₂ : eTaggedVar p (fun x ↦ g x / r₂) a b ≤ 1) :
    eTaggedVar p (fun x ↦ (f x + g x) / (r₁ + r₂)) a b ≤ 1 := by
  have hr12 : 0 < r₁ + r₂ := add_pos hr₁ hr₂
  rw [show (fun x ↦ (f x + g x) / (r₁ + r₂)) =
      fun x ↦ (r₁ / (r₁ + r₂)) * (f x / r₁) + (r₂ / (r₁ + r₂)) * (g x / r₂) by
        ext x; field_simp]
  refine (eTaggedVar_convex_le hp _ _ (div_nonneg hr₁.le hr12.le) (div_nonneg hr₂.le hr12.le)
    (by field_simp)).trans ?_
  refine (add_le_add (mul_le_mul_right hf₁ _) (mul_le_mul_right hg₂ _)).trans_eq ?_
  rw [mul_one, mul_one, ← ENNReal.ofReal_add (div_nonneg hr₁.le hr12.le)
    (div_nonneg hr₂.le hr12.le),
    show r₁ / (r₁ + r₂) + r₂ / (r₁ + r₂) = 1 by field_simp, ENNReal.ofReal_one]

/-- Subadditivity (triangle inequality) of `taggedLuxemburg` when `1 ≤ p` on `[a, b]`. -/
theorem taggedLuxemburg_add_le {p : ℝ → ℝ} {a b : ℝ} (hp : ∀ x ∈ Set.Icc a b, 1 ≤ p x)
    {f g : ℝ → ℝ} (hf : ∃ r : ℝ, 0 < r ∧ eTaggedVar p (fun x ↦ f x / r) a b ≤ 1)
    (hg : ∃ r : ℝ, 0 < r ∧ eTaggedVar p (fun x ↦ g x / r) a b ≤ 1) :
    taggedLuxemburg p (fun x ↦ f x + g x) a b ≤
      taggedLuxemburg p f a b + taggedLuxemburg p g a b := by
  suffices h : taggedLuxemburg p (fun x ↦ f x + g x) a b - taggedLuxemburg p g a b ≤
      taggedLuxemburg p f a b by linarith
  refine le_csInf hf ?_; rintro r₁ ⟨hr₁, hf₁⟩; rw [sub_le_comm]
  refine le_csInf hg ?_; rintro r₂ ⟨hr₂, hg₂⟩
  linarith [taggedLuxemburg_le (add_pos hr₁ hr₂)
    (eTaggedVar_convex_comb_div_le_one hp hr₁ hf₁ hr₂ hg₂)]

/-- Absolute homogeneity `taggedLuxemburg p (c • f) a b = |c| * taggedLuxemburg p f a b`. -/
theorem taggedLuxemburg_smul {p : ℝ → ℝ} {a b : ℝ} (hp : ∀ x ∈ Set.Icc a b, p x ≠ 0)
    (c : ℝ) (f : ℝ → ℝ) :
    taggedLuxemburg p (fun x ↦ c * f x) a b = |c| * taggedLuxemburg p f a b := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_mul, abs_zero]; exact taggedLuxemburg_zero hp
  · have hcpos : 0 < |c| := abs_pos.mpr hc
    let S : Set ℝ := {r : ℝ | 0 < r ∧ eTaggedVar p (fun x ↦ f x / r) a b ≤ 1}
    have hSc_eq : {r : ℝ | 0 < r ∧ eTaggedVar p (fun x ↦ (c * f x) / r) a b ≤ 1} =
        (fun s ↦ |c| * s) '' S := by
      ext r; simp only [S, Set.mem_ofPred_eq, Set.mem_image]
      refine ⟨fun ⟨hr, hmod⟩ ↦ ⟨r / |c|, ⟨div_pos hr hcpos, ?_⟩,
          mul_div_cancel₀ r hcpos.ne'⟩,
        fun ⟨s, ⟨hs, hmod⟩, hs_eq⟩ ↦ ?_⟩
      · rwa [← eTaggedVar_smul_div_eq p f a b hc]
      · subst hs_eq; refine ⟨mul_pos hcpos hs, ?_⟩
        rw [eTaggedVar_smul_div_eq p f a b hc, mul_div_cancel_left₀ s hcpos.ne']; exact hmod
    change sInf _ = |c| * sInf S; rw [hSc_eq]
    rcases S.eq_empty_or_nonempty with hS | hS
    · simp [hS]
    · have hS_bdd : BddBelow S := ⟨0, fun _ hx ↦ hx.1.le⟩
      refine le_antisymm ?_ ?_
      · rw [← div_le_iff₀' hcpos]; refine le_csInf hS fun s hs ↦ ?_
        rw [div_le_iff₀' hcpos]
        exact csInf_le ⟨0, by rintro _ ⟨y, hy, rfl⟩; exact mul_nonneg hcpos.le hy.1.le⟩
          ⟨s, hs, rfl⟩
      · refine le_csInf (hS.image _) ?_; rintro _ ⟨s, hs, rfl⟩
        exact mul_le_mul_of_nonneg_left (csInf_le hS_bdd hs) hcpos.le

/-- Definiteness of `taggedLuxemburg`: if `f a = 0` and `taggedLuxemburg p f a b = 0`, then `f`
vanishes identically on `Set.Icc a b`. -/
theorem eq_zero_on_Icc_of_taggedLuxemburg_eq_zero {p : ℝ → ℝ} {a b : ℝ}
    (hp : ∀ x ∈ Set.Icc a b, 1 ≤ p x) {f : ℝ → ℝ}
    (hf : ∃ r : ℝ, 0 < r ∧ eTaggedVar p (fun x ↦ f x / r) a b ≤ 1)
    (ha : f a = 0) (h0 : taggedLuxemburg p f a b = 0) : ∀ x ∈ Set.Icc a b, f x = 0 := by
  intro x hx
  have hdist := dist_le_taggedLuxemburg hp hf (left_mem_Icc.mpr (hx.1.trans hx.2)) hx
  rw [ha, sub_zero, h0] at hdist; exact abs_nonpos_iff.mp hdist

/-- Equivalence characterization of `taggedLuxemburg p f a b = 0` for functions vanishing at `a`. -/
theorem taggedLuxemburg_eq_zero_iff {p : ℝ → ℝ} {a b : ℝ}
    (hp : ∀ x ∈ Set.Icc a b, 1 ≤ p x)
    {f : ℝ → ℝ} (hf : ∃ r : ℝ, 0 < r ∧ eTaggedVar p (fun x ↦ f x / r) a b ≤ 1)
    (ha : a ≤ b → f a = 0) :
    taggedLuxemburg p f a b = 0 ↔ ∀ x ∈ Set.Icc a b, f x = 0 := by
  refine ⟨fun h0 x hx ↦ eq_zero_on_Icc_of_taggedLuxemburg_eq_zero hp hf
    (ha (hx.1.trans hx.2)) h0 x hx, fun hzero ↦ ?_⟩
  rw [taggedLuxemburg_congr_Icc (g := 0) hzero]
  exact taggedLuxemburg_zero fun x hx ↦ (zero_lt_one.trans_le (hp x hx)).ne'

/-! ### Bundled Normed Space `TaggedBVSpace` -/

/-- Extend a function `g : Set.Icc a b → ℝ` by `0` outside `Set.Icc a b`. -/
@[expose] noncomputable def extendZero (a b : ℝ) (g : Set.Icc a b → ℝ) (x : ℝ) : ℝ :=
  if hx : x ∈ Set.Icc a b then g ⟨x, hx⟩ else 0

@[simp, grind =] theorem extendZero_of_mem {a b : ℝ} (g : Set.Icc a b → ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc a b) : extendZero a b g x = g ⟨x, hx⟩ := by simp [extendZero, hx]

@[simp, grind =] theorem extendZero_of_notMem {a b : ℝ} (g : Set.Icc a b → ℝ) {x : ℝ}
    (hx : x ∉ Set.Icc a b) : extendZero a b g x = 0 := by simp [extendZero, hx]

@[simp] theorem extendZero_zero (a b : ℝ) :
    extendZero a b 0 = 0 := by ext x; by_cases hx : x ∈ Set.Icc a b <;> simp [hx]

@[simp] theorem extendZero_add (a b : ℝ) (g₁ g₂ : Set.Icc a b → ℝ) :
    extendZero a b (g₁ + g₂) = extendZero a b g₁ + extendZero a b g₂ := by
  ext x; by_cases hx : x ∈ Set.Icc a b <;> simp [hx]

@[simp] theorem extendZero_neg (a b : ℝ) (g : Set.Icc a b → ℝ) :
    extendZero a b (-g) = -extendZero a b g := by
  ext x; by_cases hx : x ∈ Set.Icc a b <;> simp [hx]

@[simp] theorem extendZero_smul (a b : ℝ) (c : ℝ) (g : Set.Icc a b → ℝ) :
    extendZero a b (c • g) = fun x ↦ c * extendZero a b g x := by
  ext x; by_cases hx : x ∈ Set.Icc a b <;> simp [hx]

/-- Castillo–Merentes–Rafeiro variable-exponent tagged bounded variation space on `[a, b]`,
consisting of functions `toFun : Set.Icc a b → ℝ` normalized by `toFun a = 0` with finite
Luxemburg gauge. -/
@[ext]
structure TaggedBVSpace (a b : ℝ) (p : ℝ → ℝ) where
  /-- Underlying function on `Set.Icc a b`. -/
  toFun : Set.Icc a b → ℝ
  /-- Left-endpoint normalization `toFun a = 0` whenever `a ≤ b`. -/
  map_left' : ∀ h : a ≤ b, toFun ⟨a, left_mem_Icc.mpr h⟩ = 0
  /-- Existence of an admissible positive scaling parameter in the unit modular ball. -/
  mem' : ∃ r : ℝ, 0 < r ∧ eTaggedVar p (fun x ↦ extendZero a b toFun x / r) a b ≤ 1

namespace TaggedBVSpace

section Instances

variable {a b : ℝ} {p : ℝ → ℝ}

instance : CoeFun (TaggedBVSpace a b p) (fun _ ↦ Set.Icc a b → ℝ) where
  coe := TaggedBVSpace.toFun

@[ext] theorem ext_apply {f g : TaggedBVSpace a b p} (h : ∀ x : Set.Icc a b, f x = g x) :
    f = g := TaggedBVSpace.ext (funext h)

@[simp] theorem map_left (f : TaggedBVSpace a b p) (h : a ≤ b) :
    f ⟨a, left_mem_Icc.mpr h⟩ = 0 := f.map_left' h

noncomputable instance instNormTaggedBVSpace :
    Norm (TaggedBVSpace a b p) := ⟨fun f ↦ taggedLuxemburg p (extendZero a b f.toFun) a b⟩

/-- Unfolding of the Luxemburg norm on `TaggedBVSpace a b p`. -/
theorem norm_def (f : TaggedBVSpace a b p) :
    ‖f‖ = taggedLuxemburg p (extendZero a b f.toFun) a b := rfl

noncomputable instance instZeroTaggedBVSpace
    [hp_fact : Fact (∀ x ∈ Set.Icc a b, 1 ≤ p x)] :
    Zero (TaggedBVSpace a b p) :=
  ⟨⟨0, fun _ ↦ rfl, ⟨1, zero_lt_one, by
    rw [show (fun x ↦ extendZero a b 0 x / 1) = 0 by ext x; simp,
      eTaggedVar_zero fun x hx ↦ (zero_lt_one.trans_le (hp_fact.out x hx)).ne']
    exact zero_le_one⟩⟩⟩

noncomputable instance instAddTaggedBVSpace
    [hp_fact : Fact (∀ x ∈ Set.Icc a b, 1 ≤ p x)] :
    Add (TaggedBVSpace a b p) :=
  ⟨fun f g ↦ ⟨f.toFun + g.toFun, fun h ↦ by simp [f.map_left' h, g.map_left' h], by
    rcases f.mem' with ⟨r₁, hr₁, hf₁⟩; rcases g.mem' with ⟨r₂, hr₂, hg₂⟩
    refine ⟨r₁ + r₂, add_pos hr₁ hr₂, ?_⟩
    simpa [extendZero_add] using
      eTaggedVar_convex_comb_div_le_one hp_fact.out hr₁ hf₁ hr₂ hg₂⟩⟩

noncomputable instance instNegTaggedBVSpace : Neg (TaggedBVSpace a b p) :=
  ⟨fun f ↦ ⟨-f.toFun, fun h ↦ by simp [f.map_left' h], by
    rcases f.mem' with ⟨r, hr, hf⟩; refine ⟨r, hr, ?_⟩
    rw [show (fun x ↦ extendZero a b (-f.toFun) x / r) =
      fun x ↦ -(extendZero a b f.toFun x / r) from by ext x; simp [neg_div], eTaggedVar_neg]
    exact hf⟩⟩

noncomputable instance instSubTaggedBVSpace [Fact (∀ x ∈ Set.Icc a b, 1 ≤ p x)] :
    Sub (TaggedBVSpace a b p) := ⟨fun f g ↦ f + -g⟩

noncomputable instance instSMulTaggedBVSpace
    [hp_fact : Fact (∀ x ∈ Set.Icc a b, 1 ≤ p x)] :
    SMul ℝ (TaggedBVSpace a b p) :=
  ⟨fun c f ↦ ⟨c • f.toFun, fun h ↦ by simp [f.map_left' h], by
    rcases eq_or_ne c 0 with rfl | hc
    · rw [zero_smul]; exact (0 : TaggedBVSpace a b p).mem'
    · rcases f.mem' with ⟨r, hr, hf⟩; refine ⟨|c| * r, mul_pos (abs_pos.mpr hc) hr, ?_⟩
      rw [show (fun x ↦ extendZero a b (c • f.toFun) x / (|c| * r)) =
          fun x ↦ (c * extendZero a b f.toFun x) / (|c| * r) by ext x; simp,
        eTaggedVar_smul_div_eq p (extendZero a b f.toFun) a b hc,
        mul_div_cancel_left₀ r (abs_pos.mpr hc).ne']
      exact hf⟩⟩

noncomputable instance instAddCommGroupTaggedBVSpace
    [Fact (∀ x ∈ Set.Icc a b, 1 ≤ p x)] :
    AddCommGroup (TaggedBVSpace a b p) where
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc f g h := by ext x; exact add_assoc _ _ _
  zero_add f := by ext x; exact zero_add _
  add_zero f := by ext x; exact add_zero _
  neg_add_cancel f := by ext x; exact neg_add_cancel _
  add_comm f g := by ext x; exact add_comm _ _
  sub_eq_add_neg _ _ := rfl

noncomputable instance instModuleTaggedBVSpace
    [Fact (∀ x ∈ Set.Icc a b, 1 ≤ p x)] :
    Module ℝ (TaggedBVSpace a b p) where
  one_smul f := by ext x; exact one_mul _
  mul_smul c₁ c₂ f := by ext x; exact mul_assoc _ _ _
  smul_zero c := by ext x; exact mul_zero _
  smul_add c f g := by ext x; exact mul_add _ _ _
  add_smul c₁ c₂ f := by ext x; exact add_mul _ _ _
  zero_smul f := by ext x; exact zero_mul _

/-- `NormedSpace.Core` witness for `TaggedBVSpace a b p` over `ℝ`. -/
theorem normedSpaceCore [hp_fact : Fact (∀ x ∈ Set.Icc a b, 1 ≤ p x)] :
    NormedSpace.Core ℝ (TaggedBVSpace a b p) where
  norm_nonneg f := taggedLuxemburg_nonneg p (extendZero a b f.toFun) a b
  norm_eq_zero_iff f := by
    have hp := hp_fact.out; rw [norm_def]
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · ext x; have hz := eq_zero_on_Icc_of_taggedLuxemburg_eq_zero hp f.mem'
        (by rw [extendZero_of_mem _ (left_mem_Icc.mpr (x.property.1.trans x.property.2)),
          f.map_left' (x.property.1.trans x.property.2)]) h0 x.val x.property
      rwa [extendZero_of_mem _ x.property] at hz
    · rw [h0]; change taggedLuxemburg p (extendZero a b 0) a b = 0; rw [extendZero_zero]
      exact taggedLuxemburg_zero fun x hx ↦ (zero_lt_one.trans_le (hp x hx)).ne'
  norm_smul c f := by
    rw [norm_def, norm_def, show (c • f).toFun = c • f.toFun from rfl,
      extendZero_smul, Real.norm_eq_abs]
    exact taggedLuxemburg_smul (fun x hx ↦ (zero_lt_one.trans_le (hp_fact.out x hx)).ne') c _
  norm_triangle f g := by
    rw [norm_def, norm_def, norm_def, show (f + g).toFun = f.toFun + g.toFun from rfl,
      extendZero_add]
    exact taggedLuxemburg_add_le hp_fact.out f.mem' g.mem'

/-- `NormedAddCommGroup` instance on `TaggedBVSpace a b p` when `1 ≤ p` on `[a, b]`. -/
noncomputable instance instNormedAddCommGroupTaggedBVSpace
    [Fact (∀ x ∈ Set.Icc a b, 1 ≤ p x)] :
    NormedAddCommGroup (TaggedBVSpace a b p) := NormedAddCommGroup.ofCore normedSpaceCore

/-- `NormedSpace ℝ` instance on `TaggedBVSpace a b p` when `1 ≤ p` on `[a, b]`. -/
noncomputable instance instNormedSpaceTaggedBVSpace
    [Fact (∀ x ∈ Set.Icc a b, 1 ≤ p x)] :
    NormedSpace ℝ (TaggedBVSpace a b p) := NormedSpace.ofCore normedSpaceCore

end Instances

section API

variable {a b : ℝ} {p : ℝ → ℝ}

@[simp, grind =] theorem zero_toFun [Fact (∀ x ∈ Set.Icc a b, 1 ≤ p x)] :
    (0 : TaggedBVSpace a b p).toFun = 0 := rfl

@[simp, grind =] theorem add_toFun [Fact (∀ x ∈ Set.Icc a b, 1 ≤ p x)]
    (f g : TaggedBVSpace a b p) : (f + g).toFun = f.toFun + g.toFun := rfl

@[simp, grind =] theorem neg_toFun
    (f : TaggedBVSpace a b p) : (-f).toFun = -f.toFun := rfl

@[simp, grind =] theorem sub_toFun [Fact (∀ x ∈ Set.Icc a b, 1 ≤ p x)]
    (f g : TaggedBVSpace a b p) : (f - g).toFun = f.toFun - g.toFun := sub_eq_add_neg _ _

@[simp, grind =] theorem smul_toFun [Fact (∀ x ∈ Set.Icc a b, 1 ≤ p x)]
    (c : ℝ) (f : TaggedBVSpace a b p) : (c • f).toFun = c • f.toFun := rfl

/-- Pointwise oscillation bound `|f x - f y| ≤ ‖f‖` for `f : TaggedBVSpace a b p`. -/
theorem abs_apply_sub_le_norm [hp_fact : Fact (∀ z ∈ Set.Icc a b, 1 ≤ p z)]
    (f : TaggedBVSpace a b p) (x y : Set.Icc a b) : |f x - f y| ≤ ‖f‖ := by
  simpa [norm_def, extendZero_of_mem] using dist_le_taggedLuxemburg hp_fact.out f.mem' y.property
      x.property

/-- Pointwise uniform bound `|f x| ≤ ‖f‖` for `f : TaggedBVSpace a b p`. -/
theorem abs_apply_le_norm [Fact (∀ z ∈ Set.Icc a b, 1 ≤ p z)]
    (f : TaggedBVSpace a b p) (x : Set.Icc a b) : |f x| ≤ ‖f‖ := by
  simpa [map_left f (x.property.1.trans x.property.2)] using
    abs_apply_sub_le_norm f x ⟨a, left_mem_Icc.mpr (x.property.1.trans x.property.2)⟩

/-- Pointwise Lipschitz bound `|f x - g x| ≤ dist f g` on `TaggedBVSpace a b p`. -/
theorem abs_sub_apply_le_dist [Fact (∀ z ∈ Set.Icc a b, 1 ≤ p z)]
    (f g : TaggedBVSpace a b p) (x : Set.Icc a b) : |f x - g x| ≤ dist f g := by
  rw [dist_eq_norm]; simpa using abs_apply_le_norm (f - g) x

/-- Modular unit-ball bound for the affine ramp `x ↦ x - a` scaled by `b - a`. -/
theorem eTaggedVar_ramp_div_le_one (a b : ℝ) (p : ℝ → ℝ) (hab : a < b)
    (hp : ∀ x ∈ Set.Icc a b, 1 ≤ p x) :
    eTaggedVar p (fun x ↦ extendZero a b (fun y ↦ y.val - a) x / (b - a)) a b ≤ 1 := by
  have hba : 0 < b - a := sub_pos.mpr hab; rw [eTaggedVar_le_iff]; intro P
  have hterm : ∀ k : Fin P.n, ENNReal.ofReal (|extendZero a b (fun x ↦ x.val - a) (P.right k) /
      (b - a) - extendZero a b (fun x ↦ x.val - a) (P.left k) / (b - a)| ^ p (P.tag k)) ≤
      ENNReal.ofReal ((P.right k - P.left k) / (b - a)) := by
    intro k; rw [extendZero_of_mem _ (P.right_mem_Icc k), extendZero_of_mem _ (P.left_mem_Icc k)]
    have hpos : 0 < (P.right k - P.left k) / (b - a) :=
      div_pos (sub_pos.mpr (P.left_lt_right k)) hba
    have hle1 : (P.right k - P.left k) / (b - a) ≤ 1 :=
      (div_le_one hba).mpr (by linarith [(P.left_mem_Icc k).1, (P.right_mem_Icc k).2])
    rw [show (P.right k - a) / (b - a) - (P.left k - a) / (b - a) =
      (P.right k - P.left k) / (b - a) by ring, abs_of_pos hpos]
    exact ENNReal.ofReal_le_ofReal
      (by simpa using Real.rpow_le_rpow_of_exponent_ge hpos hle1 (hp _ (P.tag_mem_Icc k)))
  refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans ?_
  have htel := P.sum_sub_eq id; simp only [id_eq] at htel
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦
    div_nonneg (sub_nonneg.mpr (P.left_lt_right k).le) hba.le, ← Finset.sum_div,
    htel, div_self hba.ne', ENNReal.ofReal_one]

/-- Canonical affine ramp `x ↦ x - a` in `TaggedBVSpace a b p` when `a < b` and `1 ≤ p`. -/
@[expose] noncomputable def ramp (a b : ℝ) (p : ℝ → ℝ) (hab : a < b)
    (hp : ∀ x ∈ Set.Icc a b, 1 ≤ p x) : TaggedBVSpace a b p :=
  ⟨fun x ↦ x.val - a, fun _ ↦ sub_self a,
    ⟨b - a, sub_pos.mpr hab, eTaggedVar_ramp_div_le_one a b p hab hp⟩⟩

@[simp, grind =] theorem ramp_apply (a b : ℝ) (p : ℝ → ℝ) (hab : a < b)
    (hp : ∀ x ∈ Set.Icc a b, 1 ≤ p x) (x : Set.Icc a b) : ramp a b p hab hp x = x.val - a := rfl

/-- Exact norm evaluation `‖ramp a b p hab hp‖ = b - a`. -/
theorem norm_ramp (a b : ℝ) (p : ℝ → ℝ) (hab : a < b)
    [hp : Fact (∀ x ∈ Set.Icc a b, 1 ≤ p x)] :
    ‖ramp a b p hab hp.out‖ = b - a :=
  le_antisymm (taggedLuxemburg_le (sub_pos.mpr hab) (eTaggedVar_ramp_div_le_one a b p hab hp.out))
    (by simpa [abs_of_pos (sub_pos.mpr hab)] using
      abs_apply_le_norm (ramp a b p hab hp.out) ⟨b, right_mem_Icc.mpr hab.le⟩)

/-- Non-triviality of `TaggedBVSpace a b p` whenever `a < b` and `1 ≤ p` on `[a, b]`. -/
instance instNontrivialTaggedBVSpace [hab : Fact (a < b)]
    [hp : Fact (∀ x ∈ Set.Icc a b, 1 ≤ p x)] : Nontrivial (TaggedBVSpace a b p) :=
  ⟨⟨ramp a b p hab.out hp.out, 0, fun h ↦ by
    have hn : ‖ramp a b p hab.out hp.out‖ = 0 := by rw [h, norm_zero]
    rw [norm_ramp] at hn; linarith [hab.out]⟩⟩

end API

end TaggedBVSpace

end VariableWiener
