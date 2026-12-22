module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.CompleteCodomain
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Topology.MetricSpace.Isometry

import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# Ultrametric Banach Spaces and Basic 1D Disk Tate Algebra over `ℂ_[p]`

Foundation for `p`-adic functional analysis and Dwork cohomology over `ℂ_[p]`:

- Positive real weights/radii `Dwork.PosReal`.
- Ultrametric Neumann series `Dwork.neumann_isUnit` and `Dwork.neumann_isUnit_ultra`.
- Weighted `c₀` Banach spaces `Dwork.WeightedC0` over `ℂ_[p]` with unconditional Schauder basis
  `single`, operator construction `mkCLM`, and diagonal operators `diagCLM`.
- 1D disk Tate algebra `Dwork.TateDisk` with multiplicative Gauss norm (`norm_mul_eq`),
  Weierstrass degree (`weierstrassDeg`, `weierstrassDeg_mul`), coordinate `T`, evaluation
  (`eval`, `evalZero`), restriction (`restrict`), Euler derivation (`D`), Frobenius (`frob`),
  and the Dwork operator (`U`, `U_frob_mul`, `D_U`).
-/

@[expose] public section

noncomputable section

namespace Dwork

open Filter Topology
open scoped BigOperators NNReal

/-! ### Positive Real Radii -/

/-- Positive real numbers, used as weights and Tate disk radii. -/
abbrev PosReal := { r : ℝ // 0 < r }

namespace PosReal

/-- Multiplicative identity `1 : PosReal`. -/
def one : PosReal := ⟨1, one_pos⟩

/-- Product of two positive reals. -/
def mul (r s : PosReal) : PosReal := ⟨r.val * s.val, mul_pos r.property s.property⟩

/-- Reciprocal of a positive real. -/
def inv (r : PosReal) : PosReal := ⟨r.val⁻¹, inv_pos.mpr r.property⟩

/-- Natural-number power of a positive real. -/
def pow (r : PosReal) (k : ℕ) : PosReal := ⟨r.val ^ k, pow_pos r.property k⟩

/-- Integer power of a positive real. -/
def zpow (r : PosReal) (k : ℤ) : PosReal := ⟨r.val ^ k, zpow_pos r.property k⟩

@[simp] lemma one_val : (one : PosReal).val = 1 := rfl

@[simp] lemma mul_val (r s : PosReal) : (mul r s).val = r.val * s.val := rfl

@[simp] lemma inv_val (r : PosReal) : (inv r).val = r.val⁻¹ := rfl

@[simp] lemma pow_val (r : PosReal) (k : ℕ) : (pow r k).val = r.val ^ k := rfl

@[simp] lemma zpow_val (r : PosReal) (k : ℤ) : (zpow r k).val = r.val ^ k := rfl

end PosReal

/-! ### Ultrametric Neumann Series -/

section NeumannSeries

variable {p : ℕ} [Fact p.Prime]

/-- Neumann series invertibility: if `‖T‖ < 1` on a complete `ℂ_[p]`-Banach space `E`,
then `id + T` is a continuous linear automorphism with inverse `x ↦ ∑' k, ((-T) ^ k) x`. -/
theorem neumann_isUnit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ_[p] E]
    [CompleteSpace E] (T : E →L[ℂ_[p]] E) (hT : ‖T‖ < 1) :
    ∃ S : E ≃L[ℂ_[p]] E,
      S.toContinuousLinearMap = ContinuousLinearMap.id ℂ_[p] E + T ∧
      ∀ x, S.symm x = ∑' k : ℕ, ((-T) ^ k) x := by
  have hneg : ‖-T‖ < 1 := by simpa only [norm_neg] using hT
  let u : (E →L[ℂ_[p]] E)ˣ := Units.oneSub (-T) hneg
  refine ⟨ContinuousLinearEquiv.ofUnit u, ?_, fun x => ?_⟩
  · ext x; change (u : E →L[ℂ_[p]] E) x = (ContinuousLinearMap.id ℂ_[p] E + T) x
    simp [u, sub_neg_eq_add, ContinuousLinearMap.one_def]
  · have heval := ContinuousLinearMap.map_tsum (ContinuousLinearMap.apply ℂ_[p] E x)
      (summable_geometric_of_norm_lt_one hneg)
    change u.inv x = ∑' k : ℕ, ((-T) ^ k) x
    simpa [u, Units.oneSub, ContinuousLinearMap.apply_apply] using heval

/-- Ultrametric pointwise norm bound for the inverse of `id + T` when `‖T‖ < 1`. -/
theorem neumann_symm_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ_[p] E]
    (T : E →L[ℂ_[p]] E) (hT : ‖T‖ < 1) (hultra : ∀ x y : E, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (S : E ≃L[ℂ_[p]] E) (hS : S.toContinuousLinearMap = ContinuousLinearMap.id ℂ_[p] E + T)
    (x : E) : ‖S.symm x‖ ≤ ‖x‖ := by
  set y := S.symm x
  have hxy : y + T y = x := by simpa [y] using (congr_arg (fun f => f y) hS).symm
  have hle : ‖y‖ ≤ max ‖x‖ ‖T y‖ := by
    calc ‖y‖ = ‖x + (-T y)‖ := by rw [← hxy]; congr 1; abel
      _ ≤ max ‖x‖ ‖-T y‖ := hultra x (-T y)
      _ = max ‖x‖ ‖T y‖ := by rw [norm_neg]
  by_contra hlt; push Not at hlt
  have hTy : ‖T y‖ < ‖y‖ := (T.le_opNorm y).trans_lt
    (by simpa [one_mul] using mul_lt_mul_of_pos_right hT ((norm_nonneg x).trans_lt hlt))
  exact not_lt_of_ge hle (max_lt hlt hTy)

/-- Ultrametric operator norm bound `‖S.symm‖ ≤ 1` for `S = id + T` with `‖T‖ < 1`. -/
theorem neumann_symm_opNorm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ_[p] E]
    (T : E →L[ℂ_[p]] E) (hT : ‖T‖ < 1) (hultra : ∀ x y : E, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (S : E ≃L[ℂ_[p]] E) (hS : S.toContinuousLinearMap = ContinuousLinearMap.id ℂ_[p] E + T) :
    ‖S.symm.toContinuousLinearMap‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    simpa only [one_mul, ContinuousLinearEquiv.coe_coe] using
      neumann_symm_norm_le T hT hultra S hS x

/-- Combined ultrametric Neumann series theorem giving `S = id + T` and `‖S.symm‖ ≤ 1`. -/
theorem neumann_isUnit_ultra {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ_[p] E]
    [CompleteSpace E] (T : E →L[ℂ_[p]] E) (hT : ‖T‖ < 1)
    (hultra : ∀ x y : E, ‖x + y‖ ≤ max ‖x‖ ‖y‖) :
    ∃ S : E ≃L[ℂ_[p]] E,
      S.toContinuousLinearMap = ContinuousLinearMap.id ℂ_[p] E + T ∧
      (∀ x, S.symm x = ∑' k : ℕ, ((-T) ^ k) x) ∧
      (∀ x, ‖S.symm x‖ ≤ ‖x‖) ∧ ‖S.symm.toContinuousLinearMap‖ ≤ 1 := by
  obtain ⟨S, hS, hsymm⟩ := neumann_isUnit T hT
  exact ⟨S, hS, hsymm, neumann_symm_norm_le T hT hultra S hS,
    neumann_symm_opNorm_le T hT hultra S hS⟩

end NeumannSeries

/-! ### Shared Ultrametric Weighted Sum Helpers -/

lemma norm_sum_mul_le {p : ℕ} [Fact p.Prime] {α : Type*} {s : Finset α} {a : α → ℂ_[p]}
    {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) (h : ∀ x ∈ s, ‖a x‖ * c ≤ B) :
    ‖∑ x ∈ s, a x‖ * c ≤ B :=
  (le_div_iff₀ hc).mp <| IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (div_nonneg hB hc.le) fun x hx => (le_div_iff₀ hc).mpr (h x hx)

lemma norm_tsum_mul_le {p : ℕ} [Fact p.Prime] {α : Type*} {a : α → ℂ_[p]}
    {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) (h : ∀ x, ‖a x‖ * c ≤ B) :
    ‖∑' x, a x‖ * c ≤ B :=
  (le_div_iff₀ hc).mp <| IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
    (div_nonneg hB hc.le) fun x => (le_div_iff₀ hc).mpr (h x)

lemma summable_prod_mul {p : ℕ} [Fact p.Prime] {α β : Type*} {a : α → ℂ_[p]} {b : β → ℂ_[p]}
    (ha : Summable a) (hb : Summable b) {M : ℝ} (hM : 0 ≤ M)
    (haM : ∀ x, ‖a x‖ ≤ M) (hbM : ∀ y, ‖b y‖ ≤ M) :
    Summable (fun xy : α × β => a xy.1 * b xy.2) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
    tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  set M' := M + 1; have hM' : 0 < M' := by linarith
  have ha0 := tendsto_zero_iff_norm_tendsto_zero.mp ha.tendsto_cofinite_zero
  have hb0 := tendsto_zero_iff_norm_tendsto_zero.mp hb.tendsto_cofinite_zero
  have hfinA : { x : α | ε / M' ≤ ‖a x‖ }.Finite := by
    have hcomp : { x : α | ε / M' ≤ ‖a x‖ } = { x : α | ‖a x‖ < ε / M' }ᶜ := by
      ext x; simp [not_lt]
    rw [hcomp]; exact ha0 (Iio_mem_nhds (div_pos hε hM'))
  have hfinB : { y : β | ε / M' ≤ ‖b y‖ }.Finite := by
    have hcomp : { y : β | ε / M' ≤ ‖b y‖ } = { y : β | ‖b y‖ < ε / M' }ᶜ := by
      ext y; simp [not_lt]
    rw [hcomp]; exact hb0 (Iio_mem_nhds (div_pos hε hM'))
  filter_upwards [(hfinA.prod hfinB).compl_mem_cofinite] with xy hxy
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul]
  have hnot : ¬ (ε / M' ≤ ‖a xy.1‖) ∨ ¬ (ε / M' ≤ ‖b xy.2‖) := by
    by_contra hboth; push Not at hboth; exact hxy hboth
  have hle : ‖a xy.1‖ * ‖b xy.2‖ ≤ (ε / M') * M := by
    rcases hnot with h1 | h2
    · exact mul_le_mul (lt_of_not_ge h1).le (hbM xy.2) (norm_nonneg _) (div_pos hε hM').le
    · rw [mul_comm]
      exact mul_le_mul (lt_of_not_ge h2).le (haM xy.1) (norm_nonneg _) (div_pos hε hM').le
  exact hle.trans_lt (by rw [div_mul_eq_mul_div, div_lt_iff₀ hM']; nlinarith)

/-! ### Weighted `c₀` Banach Space -/

/-- Weighted `c₀` space over `ℂ_[p]`: functions `f : I → ℂ_[p]` with `‖f i‖ * (w i).1 → 0`
along the cofinite filter on `I`. -/
structure WeightedC0 (p : ℕ) [Fact p.Prime] (I : Type*) (w : I → PosReal) where
  /-- Underlying function `I → ℂ_[p]`. -/
  toFun : I → ℂ_[p]
  tendsto_zero : Filter.Tendsto (fun i => ‖toFun i‖ * (w i).val) Filter.cofinite (nhds 0)

namespace WeightedC0

variable {p : ℕ} [Fact p.Prime] {I J : Type*} {w : I → PosReal} {w' : J → PosReal}

instance : FunLike (WeightedC0 p I w) I ℂ_[p] where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp] lemma toFun_eq_coe (f : WeightedC0 p I w) : f.toFun = f := rfl

@[simp] lemma coe_mk (f : I → ℂ_[p])
    (hf : Tendsto (fun i => ‖f i‖ * (w i).val) cofinite (nhds 0)) (i : I) :
    (⟨f, hf⟩ : WeightedC0 p I w) i = f i := rfl

@[ext] lemma ext {f g : WeightedC0 p I w} (h : ∀ i, f i = g i) : f = g := DFunLike.ext f g h

instance : Zero (WeightedC0 p I w) :=
  ⟨⟨0, by simpa using tendsto_const_nhds (x := (0 : ℝ)) (f := cofinite)⟩⟩

instance : Add (WeightedC0 p I w) :=
  ⟨fun f g => ⟨fun i => f i + g i,
    squeeze_zero (f := fun i => ‖f i + g i‖ * (w i).val)
      (g := fun i => ‖f i‖ * (w i).val + ‖g i‖ * (w i).val)
      (fun i => mul_nonneg (norm_nonneg _) (w i).property.le)
      (fun i => (mul_le_mul_of_nonneg_right (norm_add_le _ _)
        (w i).property.le).trans_eq (add_mul _ _ _))
      (by simpa only [add_zero, toFun_eq_coe] using f.tendsto_zero.add g.tendsto_zero)⟩⟩

instance : Neg (WeightedC0 p I w) :=
  ⟨fun f => ⟨fun i => -f i, by simpa only [norm_neg, toFun_eq_coe] using f.tendsto_zero⟩⟩

instance : Sub (WeightedC0 p I w) :=
  ⟨fun f g => ⟨fun i => f i - g i,
    squeeze_zero (f := fun i => ‖f i - g i‖ * (w i).val)
      (g := fun i => ‖f i‖ * (w i).val + ‖g i‖ * (w i).val)
      (fun i => mul_nonneg (norm_nonneg _) (w i).property.le)
      (fun i => (mul_le_mul_of_nonneg_right (norm_sub_le _ _)
        (w i).property.le).trans_eq (add_mul _ _ _))
      (by simpa only [add_zero, toFun_eq_coe] using f.tendsto_zero.add g.tendsto_zero)⟩⟩

@[simp] lemma zero_apply (i : I) : (0 : WeightedC0 p I w) i = 0 := rfl

@[simp] lemma add_apply (f g : WeightedC0 p I w) (i : I) : (f + g) i = f i + g i := rfl

@[simp] lemma neg_apply (f : WeightedC0 p I w) (i : I) : (-f) i = -f i := rfl

@[simp] lemma sub_apply (f g : WeightedC0 p I w) (i : I) : (f - g) i = f i - g i := rfl

instance : AddCommGroup (WeightedC0 p I w) where
  add_assoc _ _ _ := ext fun _ => add_assoc _ _ _
  zero_add _ := ext fun _ => zero_add _
  add_zero _ := ext fun _ => add_zero _
  add_comm _ _ := ext fun _ => add_comm _ _
  sub_eq_add_neg _ _ := ext fun _ => sub_eq_add_neg _ _
  neg_add_cancel _ := ext fun _ => neg_add_cancel _
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] lemma sum_apply {α : Type*} (s : Finset α) (f : α → WeightedC0 p I w) (i : I) :
    (∑ a ∈ s, f a) i = ∑ a ∈ s, f a i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

instance : SMul ℂ_[p] (WeightedC0 p I w) :=
  ⟨fun c f => ⟨fun i => c * f i, by
    have h : (fun i => ‖c * f i‖ * (w i).val) = fun i => ‖c‖ * (‖f i‖ * (w i).val) := by
      ext i; rw [norm_mul, mul_assoc]
    rw [h]; simpa only [mul_zero, toFun_eq_coe] using f.tendsto_zero.const_mul ‖c‖⟩⟩

@[simp] lemma smul_apply (c : ℂ_[p]) (f : WeightedC0 p I w) (i : I) : (c • f) i = c * f i := rfl

instance : Module ℂ_[p] (WeightedC0 p I w) where
  one_smul _ := ext fun _ => one_mul _
  mul_smul _ _ _ := ext fun _ => mul_assoc _ _ _
  smul_zero _ := ext fun _ => mul_zero _
  smul_add _ _ _ := ext fun _ => mul_add _ _ _
  add_smul _ _ _ := ext fun _ => add_mul _ _ _
  zero_smul _ := ext fun _ => zero_mul _

lemma finite_ge_of_tendsto_zero (f : WeightedC0 p I w) {ε : ℝ} (hε : 0 < ε) :
    { i : I | ε ≤ ‖f i‖ * (w i).val }.Finite := by
  have hcompl : { i : I | ε ≤ ‖f i‖ * (w i).val } = { i : I | ‖f i‖ * (w i).val < ε }ᶜ := by
    ext i; simp [not_lt]
  rw [hcompl]; exact f.tendsto_zero (Iio_mem_nhds hε)

lemma exists_max_weighted (f : WeightedC0 p I w) (hf : f ≠ 0) :
    ∃ i₀ : I, (∀ i : I, ‖f i‖ * (w i).val ≤ ‖f i₀‖ * (w i₀).val) ∧ 0 < ‖f i₀‖ * (w i₀).val := by
  have hex : ∃ i₁ : I, f i₁ ≠ 0 := by by_contra h; push Not at h; exact hf (ext h)
  obtain ⟨i₁, hi₁⟩ := hex
  set ε := ‖f i₁‖ * (w i₁).val
  have hε : 0 < ε := mul_pos (norm_pos_iff.mpr hi₁) (w i₁).property
  have hfin := finite_ge_of_tendsto_zero f hε
  obtain ⟨i₀, hi₀F, hmax⟩ := Finset.exists_max_image hfin.toFinset (fun i => ‖f i‖ * (w i).val)
    ⟨i₁, hfin.mem_toFinset.mpr (show ε ≤ ‖f i₁‖ * (w i₁).val from le_rfl)⟩
  have hi₀_ge : ε ≤ ‖f i₀‖ * (w i₀).val := hfin.mem_toFinset.mp hi₀F
  refine ⟨i₀, fun i => ?_, hε.trans_le hi₀_ge⟩
  by_cases hi : i ∈ hfin.toFinset
  · exact hmax i hi
  · exact (lt_of_not_ge fun hge => hi (hfin.mem_toFinset.mpr hge)).le.trans hi₀_ge

lemma bddAbove_weighted (f : WeightedC0 p I w) :
    BddAbove (insert 0 (Set.range fun i => ‖f i‖ * (w i).val)) := by
  by_cases hf : f = 0
  · exact ⟨0, by rintro x (rfl | ⟨i, rfl⟩) <;> simp [hf]⟩
  · obtain ⟨i₀, hmax, hpos⟩ := exists_max_weighted f hf
    exact ⟨‖f i₀‖ * (w i₀).val, by rintro x (rfl | ⟨i, rfl⟩); exacts [hpos.le, hmax i]⟩

/-- Weighted supremum norm on `WeightedC0 p I w`. -/
def addGroupNorm : AddGroupNorm (WeightedC0 p I w) where
  toFun f := sSup (insert 0 (Set.range fun i => ‖f i‖ * (w i).val))
  map_zero' := le_antisymm
    (csSup_le (Set.insert_nonempty 0 _) (by rintro x (rfl | ⟨i, rfl⟩) <;> simp))
    (le_csSup (bddAbove_weighted 0) (Set.mem_insert 0 _))
  add_le' f g := csSup_le (Set.insert_nonempty 0 _) <| by
    have hnf : 0 ≤ sSup (insert 0 (Set.range fun i => ‖f i‖ * (w i).val)) :=
      le_csSup (bddAbove_weighted f) (Set.mem_insert 0 _)
    have hng : 0 ≤ sSup (insert 0 (Set.range fun i => ‖g i‖ * (w i).val)) :=
      le_csSup (bddAbove_weighted g) (Set.mem_insert 0 _)
    rintro x (rfl | ⟨i, rfl⟩)
    · exact add_nonneg hnf hng
    · calc ‖f i + g i‖ * (w i).val ≤ (‖f i‖ + ‖g i‖) * (w i).val :=
            mul_le_mul_of_nonneg_right (norm_add_le _ _) (w i).property.le
        _ = ‖f i‖ * (w i).val + ‖g i‖ * (w i).val := add_mul _ _ _
        _ ≤ _ := add_le_add (le_csSup (bddAbove_weighted f) (Set.mem_insert_of_mem 0 ⟨i, rfl⟩))
            (le_csSup (bddAbove_weighted g) (Set.mem_insert_of_mem 0 ⟨i, rfl⟩))
  neg' f := by simp only [neg_apply, norm_neg]
  eq_zero_of_map_eq_zero' f hf := ext fun i => norm_eq_zero.mp <| le_antisymm
    (nonpos_of_mul_nonpos_left
      (by simpa [hf] using le_csSup (bddAbove_weighted f) (Set.mem_insert_of_mem 0 ⟨i, rfl⟩))
      (w i).property) (norm_nonneg _)

instance : NormedAddCommGroup (WeightedC0 p I w) := addGroupNorm.toNormedAddCommGroup

lemma norm_eq_sSup (f : WeightedC0 p I w) :
    ‖f‖ = sSup (insert 0 (Set.range fun i => ‖f i‖ * (w i).val)) := rfl

lemma term_le_norm (f : WeightedC0 p I w) (i : I) : ‖f i‖ * (w i).val ≤ ‖f‖ :=
  le_csSup (bddAbove_weighted f) (Set.mem_insert_of_mem 0 ⟨i, rfl⟩)

lemma norm_le_iff {f : WeightedC0 p I w} {C : ℝ} (hC : 0 ≤ C) :
    ‖f‖ ≤ C ↔ ∀ i, ‖f i‖ * (w i).val ≤ C :=
  ⟨fun h i => (term_le_norm f i).trans h, fun h =>
    csSup_le (Set.insert_nonempty 0 _) (by rintro x (rfl | ⟨i, rfl⟩); exacts [hC, h i])⟩

lemma norm_add_le_max (f g : WeightedC0 p I w) : ‖f + g‖ ≤ max ‖f‖ ‖g‖ :=
  (norm_le_iff (le_max_of_le_left (norm_nonneg f))).mpr fun i =>
    ((mul_le_mul_of_nonneg_right (PadicComplex.isNonarchimedean p (f i) (g i))
      (w i).property.le).trans_eq
      (max_mul_of_nonneg _ _ (w i).property.le)).trans (max_le_max (term_le_norm f i)
        (term_le_norm g i))

instance : IsUltrametricDist (WeightedC0 p I w) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm norm_add_le_max

/-- If `f ≠ 0` in `WeightedC0 p I w`, its weighted supremum norm is attained at some index `i`. -/
theorem exists_eq_norm {f : WeightedC0 p I w} (hf : f ≠ 0) : ∃ i : I, ‖f i‖ * (w i).val = ‖f‖ := by
  obtain ⟨i₀, hmax, hpos⟩ := exists_max_weighted f hf
  exact ⟨i₀, le_antisymm (term_le_norm f i₀) ((norm_le_iff hpos.le).mpr hmax)⟩

instance : NormedSpace ℂ_[p] (WeightedC0 p I w) where
  norm_smul_le c f := (norm_le_iff (mul_nonneg (norm_nonneg c) (norm_nonneg f))).mpr fun i => by
    rw [smul_apply, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (term_le_norm f i) (norm_nonneg c)

instance : CompleteSpace (WeightedC0 p I w) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hcoord : ∀ i : I, CauchySeq (fun n => u n i) := fun i =>
    Metric.cauchySeq_iff.mpr fun ε hε => by
      obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hu) (ε * (w i).val) (mul_pos hε (w i).property)
      exact ⟨N, fun m hm n hn => by
        rw [dist_eq_norm]
        exact lt_of_mul_lt_mul_right ((term_le_norm (u m - u n) i).trans_lt
          (by simpa only [dist_eq_norm] using hN m hm n hn)) (w i).property.le⟩
  choose g hg using fun i => cauchySeq_tendsto_of_complete (hcoord i)
  have hunif : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ i : I, ‖u n i - g i‖ * (w i).val ≤ ε := fun ε hε => by
    obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hu) ε hε
    refine ⟨N, fun n hn i => le_of_tendsto (((tendsto_const_nhds.sub (hg i)).norm).mul_const _) ?_⟩
    filter_upwards [eventually_ge_atTop N] with m hm
    exact (term_le_norm (u n - u m) i).trans (by simpa [dist_eq_norm] using (hN n hn m hm).le)
  have hg_zero : Tendsto (fun i => ‖g i‖ * (w i).val) cofinite (nhds 0) :=
    Metric.tendsto_nhds.mpr fun ε hε => by
      obtain ⟨N, hN⟩ := hunif (ε / 2) (half_pos hε)
      filter_upwards [(u N).tendsto_zero (Iio_mem_nhds (half_pos hε))] with i hi
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) (w i).property.le)]
      have hdiff : ‖g i - u N i‖ * (w i).val ≤ ε / 2 := by
        simpa only [norm_sub_rev] using hN N le_rfl i
      calc ‖g i‖ * (w i).val = ‖(g i - u N i) + u N i‖ * (w i).val := by rw [sub_add_cancel]
        _ ≤ max (‖g i - u N i‖ * (w i).val) (‖u N i‖ * (w i).val) :=
            (mul_le_mul_of_nonneg_right (PadicComplex.isNonarchimedean p _ _)
              (w i).property.le).trans_eq
              (max_mul_of_nonneg _ _ (w i).property.le)
        _ ≤ ε / 2 := max_le hdiff hi.le
        _ < ε := half_lt_self hε
  refine ⟨⟨g, hg_zero⟩, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hunif (ε / 2) (half_pos hε)
  exact ⟨N, fun n hn => by
    rw [dist_eq_norm]
    exact ((norm_le_iff (half_pos hε).le).mpr fun i => hN n hn i).trans_lt (half_lt_self hε)⟩

/-- Continuous coordinate evaluation `f ↦ f i` on `WeightedC0 p I w`. -/
def coordCLM (i : I) : WeightedC0 p I w →L[ℂ_[p]] ℂ_[p] :=
  LinearMap.mkContinuous ⟨⟨fun f => f i, fun _ _ => rfl⟩, fun _ _ => rfl⟩ (w i).val⁻¹ fun f => by
    change ‖f i‖ ≤ (w i).val⁻¹ * ‖f‖
    exact (mul_le_mul_of_nonneg_left (term_le_norm f i)
      (inv_nonneg.mpr (w i).property.le)).trans_eq' <| by
      rw [← mul_assoc, mul_comm (w i).val⁻¹, mul_assoc, inv_mul_cancel₀ (w i).property.ne', mul_one]

@[simp] lemma coordCLM_apply (i : I) (f : WeightedC0 p I w) : coordCLM i f = f i := rfl

/-- Single-coordinate basis element supported at `i : I` with value `c : ℂ_[p]`. -/
def single (i : I) (c : ℂ_[p]) : WeightedC0 p I w where
  toFun j := @ite _ (j = i) (Classical.propDecidable _) c 0
  tendsto_zero := tendsto_const_nhds.congr' <| by
    filter_upwards [(Set.finite_singleton i).compl_mem_cofinite] with j hj
    have hne : j ≠ i := hj; simp [hne]

@[simp] lemma single_apply_same (i : I) (c : ℂ_[p]) : (single (w := w) i c) i = c := by
  simp [single]

@[simp] lemma single_apply_ne {i j : I} (h : j ≠ i) (c : ℂ_[p]) :
    (single (w := w) i c) j = 0 := by simp [single, h]

lemma single_apply [DecidableEq I] (i j : I) (c : ℂ_[p]) :
    (single (w := w) i c) j = if j = i then c else 0 := by
  by_cases h : j = i
  · subst h; simp
  · simp [h]

@[simp] lemma single_zero (i : I) : single (p := p) (w := w) i 0 = 0 :=
  ext fun j => by by_cases h : j = i <;> simp [h]

@[simp] lemma single_smul (i : I) (a b : ℂ_[p]) :
    single (p := p) (w := w) i (a * b) = a • single (w := w) i b :=
  ext fun j => by by_cases h : j = i <;> simp [h]

theorem norm_single (i : I) (c : ℂ_[p]) : ‖single (p := p) (w := w) i c‖ = ‖c‖ * (w i).val :=
  le_antisymm ((norm_le_iff (mul_nonneg (norm_nonneg c) (w i).property.le)).mpr fun j => by
    by_cases h : j = i
    · subst h; simp
    · simp [h, mul_nonneg (norm_nonneg c) (w i).property.le])
    (by simpa using term_le_norm (single (p := p) (w := w) i c) i)

/-- Every element of `WeightedC0 p I w` is the unconditional sum of its coordinate terms. -/
theorem hasSum_single (f : WeightedC0 p I w) : HasSum (fun i => single (w := w) i (f i)) f := by
  classical
  change Tendsto (fun s : Finset I => ∑ i ∈ s, single (w := w) i (f i)) atTop (nhds f)
  rw [Metric.tendsto_atTop]; intro ε hε
  have hfin := finite_ge_of_tendsto_zero f (half_pos hε)
  refine ⟨hfin.toFinset, fun s hs => ?_⟩
  rw [dist_eq_norm]
  refine ((norm_le_iff (half_pos hε).le).mpr fun j => ?_).trans_lt (half_lt_self hε)
  by_cases hj : j ∈ s
  · have hval : (∑ i ∈ s, single (w := w) i (f i)) j = f j := by
      rw [sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; exact single_apply_ne hij.symm _
      · exact fun hns => absurd hj hns
    simp [hval, (half_pos hε).le]
  · have hval : (∑ i ∈ s, single (w := w) i (f i)) j = 0 := by
      rw [sum_apply, Finset.sum_eq_zero]
      exact fun i hi => single_apply_ne (fun hji => hj (by subst hji; exact hi)) _
    have hlt : ‖f j‖ * (w j).val < ε / 2 :=
      lt_of_not_ge fun hge => hj (hs (hfin.mem_toFinset.mpr hge))
    simpa [hval, norm_neg] using hlt.le

lemma summable_smul_of_bound (T : I → WeightedC0 p J w') {C : ℝ}
    (hT : ∀ i, ‖T i‖ ≤ C * (w i).val) (f : WeightedC0 p I w) : Summable (fun i => f i • T i) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (f := fun i => ‖f i • T i‖) (g := fun i => C * (‖f i‖ * (w i).val))
    (fun _ => norm_nonneg _) (fun i => ?_)
    (by simpa only [mul_zero, toFun_eq_coe] using f.tendsto_zero.const_mul C)
  rw [norm_smul]; exact (mul_le_mul_of_nonneg_left (hT i) (norm_nonneg _)).trans_eq (by ring)

/-- Construct a continuous linear map from basis images `T i` with `‖T i‖ ≤ C * (w i).1`. -/
def mkCLM (T : I → WeightedC0 p J w') (C : ℝ) (hC : 0 ≤ C)
    (hT : ∀ i, ‖T i‖ ≤ C * (w i).val) : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p J w' :=
  LinearMap.mkContinuous
    { toFun := fun f => ∑' i, f i • T i
      map_add' := fun f g => by
        simp only [add_apply, add_smul]
        exact (summable_smul_of_bound T hT f).tsum_add (summable_smul_of_bound T hT g)
      map_smul' := fun c f => by
        simp only [smul_apply, mul_smul, RingHom.id_apply]
        exact (summable_smul_of_bound T hT f).tsum_const_smul c }
    C fun f => IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
      (mul_nonneg hC (norm_nonneg f)) fun i => by
        rw [norm_smul]
        exact ((mul_le_mul_of_nonneg_left (hT i) (norm_nonneg _)).trans_eq (by ring)).trans
          (mul_le_mul_of_nonneg_left (term_le_norm f i) hC)

@[simp] lemma mkCLM_single (T : I → WeightedC0 p J w') (C : ℝ) (hC : 0 ≤ C)
    (hT : ∀ i, ‖T i‖ ≤ C * (w i).val) (i : I) (c : ℂ_[p]) :
    mkCLM T C hC hT (single (w := w) i c) = c • T i := by
  change ∑' k, (single (w := w) i c) k • T k = c • T i
  rw [tsum_eq_single i]; · simp
  · intro k hk; simp [single_apply_ne hk]

lemma norm_mkCLM_le (T : I → WeightedC0 p J w') (C : ℝ) (hC : 0 ≤ C)
    (hT : ∀ i, ‖T i‖ ≤ C * (w i).val) : ‖mkCLM T C hC hT‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

/-- Continuous diagonal operator `f ↦ (i ↦ d i * f i)` for bounded multipliers `‖d i‖ ≤ C`. -/
def diagCLM (d : I → ℂ_[p]) (C : ℝ) (hC : 0 ≤ C) (hd : ∀ i, ‖d i‖ ≤ C) :
    WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun i => d i * f i,
        squeeze_zero (f := fun i => ‖d i * f i‖ * (w i).val)
          (g := fun i => C * (‖f i‖ * (w i).val))
          (fun i => mul_nonneg (norm_nonneg _) (w i).property.le)
          (fun i => by
            rw [norm_mul, mul_assoc]
            exact mul_le_mul_of_nonneg_right (hd i) (mul_nonneg (norm_nonneg _) (w i).property.le))
          (by simpa only [mul_zero, toFun_eq_coe] using f.tendsto_zero.const_mul C)⟩
      map_add' := fun f g => ext fun i => mul_add (d i) (f i) (g i)
      map_smul' := fun c f => ext fun i => by
        simp only [smul_apply, coe_mk, RingHom.id_apply]; ring }
    C fun f => (norm_le_iff (mul_nonneg hC (norm_nonneg f))).mpr fun i => by
      change ‖d i * f i‖ * (w i).val ≤ C * ‖f‖; rw [norm_mul, mul_assoc]
      exact mul_le_mul (hd i) (term_le_norm f i) (mul_nonneg (norm_nonneg _) (w i).property.le) hC

@[simp] lemma diagCLM_apply (d : I → ℂ_[p]) (C : ℝ) (hC : 0 ≤ C)
    (hd : ∀ i, ‖d i‖ ≤ C) (f : WeightedC0 p I w) (i : I) :
    (diagCLM (w := w) d C hC hd f) i = d i * f i := rfl

lemma norm_diagCLM_le (d : I → ℂ_[p]) (C : ℝ) (hC : 0 ≤ C) (hd : ∀ i, ‖d i‖ ≤ C) :
    ‖diagCLM (p := p) (w := w) d C hC hd‖ ≤ C := LinearMap.mkContinuous_norm_le _ hC _

end WeightedC0

/-! ### 1D Disk Tate Algebra -/

/-- 1D disk Tate algebra `A_r^+` over `ℂ_[p]` of power series `∑_{k ≥ 0} a_k T^k`
converging on the closed disk `|T| ≤ r` (`‖a_k‖ * r^k → 0`). -/
structure TateDisk (p : ℕ) [Fact p.Prime] (r : PosReal) where
  /-- Underlying weighted `c₀` sequence of Taylor coefficients. -/
  toWeighted : WeightedC0 p ℕ (fun k => PosReal.pow r k)

namespace TateDisk

variable {p : ℕ} [Fact p.Prime] {r : PosReal}

/-- The `k`-th Taylor coefficient of `f : TateDisk p r`. -/
def coeff (f : TateDisk p r) (k : ℕ) : ℂ_[p] := f.toWeighted k

/-- Construct an element of `TateDisk p r` from coefficients with `‖a k‖ * r^k → 0`. -/
def ofFun (a : ℕ → ℂ_[p]) (ha : Tendsto (fun k => ‖a k‖ * r.val ^ k) atTop (nhds 0)) :
    TateDisk p r :=
  ⟨⟨a, by simpa only [Nat.cofinite_eq_atTop, PosReal.pow_val] using ha⟩⟩

@[simp] lemma coeff_mk (w : WeightedC0 p ℕ (fun k => PosReal.pow r k)) (k : ℕ) :
    (⟨w⟩ : TateDisk p r).coeff k = w k := rfl

@[simp] lemma toWeighted_mk (w : WeightedC0 p ℕ (fun k => PosReal.pow r k)) :
    (⟨w⟩ : TateDisk p r).toWeighted = w := rfl

@[simp] lemma coeff_ofFun (a : ℕ → ℂ_[p])
    (ha : Tendsto (fun k => ‖a k‖ * r.val ^ k) atTop (nhds 0)) (k : ℕ) :
    (ofFun a ha).coeff k = a k := rfl

@[ext] lemma ext {f g : TateDisk p r} (h : ∀ k, f.coeff k = g.coeff k) : f = g := by
  cases f; cases g; congr; exact WeightedC0.ext h

lemma tendsto_coeff_zero (f : TateDisk p r) :
    Tendsto (fun k : ℕ => ‖f.coeff k‖ * r.val ^ k) atTop (nhds 0) := by
  simpa only [Nat.cofinite_eq_atTop, PosReal.pow_val, WeightedC0.toFun_eq_coe, coeff] using
    f.toWeighted.tendsto_zero

lemma mul_coeff_bound (f g : TateDisk p r) (n : ℕ) :
    ‖∑ kl ∈ Finset.antidiagonal n, f.coeff kl.1 * g.coeff kl.2‖ * r.val ^ n ≤
      ‖f.toWeighted‖ * ‖g.toWeighted‖ :=
  norm_sum_mul_le (pow_pos r.property n)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun kl hkl => by
    rw [norm_mul, ← Finset.mem_antidiagonal.mp hkl, pow_add]
    calc ‖f.coeff kl.1‖ * ‖g.coeff kl.2‖ * (r.val ^ kl.1 * r.val ^ kl.2)
        = (‖f.coeff kl.1‖ * r.val ^ kl.1) * (‖g.coeff kl.2‖ * r.val ^ kl.2) := by ring
      _ ≤ ‖f.toWeighted‖ * ‖g.toWeighted‖ :=
        mul_le_mul (WeightedC0.term_le_norm f.toWeighted kl.1)
          (WeightedC0.term_le_norm g.toWeighted kl.2)
          (mul_nonneg (norm_nonneg _) (pow_nonneg r.property.le _)) (norm_nonneg _)

lemma mul_tendsto_zero (f g : TateDisk p r) :
    Tendsto (fun n : ℕ => ‖∑ kl ∈ Finset.antidiagonal n, f.coeff kl.1 * g.coeff kl.2‖ * r.val ^ n)
      atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  set M := max ‖f.toWeighted‖ ‖g.toWeighted‖ + 1
  have hM : 0 < M := by positivity
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (tendsto_coeff_zero f)) (ε / M) (div_pos hε hM)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (tendsto_coeff_zero g)) (ε / M) (div_pos hε hM)
  refine ⟨2 * max N₁ N₂, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg r.property.le _))]
  have hle : ‖∑ kl ∈ Finset.antidiagonal n, f.coeff kl.1 * g.coeff kl.2‖ * r.val ^ n ≤
      (ε / M) * max ‖f.toWeighted‖ ‖g.toWeighted‖ :=
    norm_sum_mul_le (pow_pos r.property n) (by positivity) fun kl hkl => by
      have hsum := Finset.mem_antidiagonal.mp hkl; rw [norm_mul, ← hsum, pow_add]
      have hcases : max N₁ N₂ ≤ kl.1 ∨ max N₁ N₂ ≤ kl.2 := by omega
      rcases hcases with h1 | h2
      · have hf1 := hN₁ kl.1 (le_trans (le_max_left _ _) h1)
        rw [Real.dist_eq, sub_zero,
          abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg r.property.le _))] at hf1
        calc ‖f.coeff kl.1‖ * ‖g.coeff kl.2‖ * (r.val ^ kl.1 * r.val ^ kl.2)
            = (‖f.coeff kl.1‖ * r.val ^ kl.1) * (‖g.coeff kl.2‖ * r.val ^ kl.2) := by ring
          _ ≤ (ε / M) * max ‖f.toWeighted‖ ‖g.toWeighted‖ :=
              mul_le_mul hf1.le
                ((WeightedC0.term_le_norm g.toWeighted kl.2).trans (le_max_right _ _))
                (mul_nonneg (norm_nonneg _) (pow_nonneg r.property.le _)) (div_pos hε hM).le
      · have hg2 := hN₂ kl.2 (le_trans (le_max_right _ _) h2)
        rw [Real.dist_eq, sub_zero,
          abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg r.property.le _))] at hg2
        calc ‖f.coeff kl.1‖ * ‖g.coeff kl.2‖ * (r.val ^ kl.1 * r.val ^ kl.2)
            = (‖g.coeff kl.2‖ * r.val ^ kl.2) * (‖f.coeff kl.1‖ * r.val ^ kl.1) := by ring
          _ ≤ (ε / M) * max ‖f.toWeighted‖ ‖g.toWeighted‖ :=
              mul_le_mul hg2.le
                ((WeightedC0.term_le_norm f.toWeighted kl.1).trans (le_max_left _ _))
                (mul_nonneg (norm_nonneg _) (pow_nonneg r.property.le _)) (div_pos hε hM).le
  exact hle.trans_lt (by rw [div_mul_eq_mul_div, div_lt_iff₀ hM]
                         nlinarith [le_max_left ‖f.toWeighted‖ ‖g.toWeighted‖,
                           norm_nonneg f.toWeighted])

instance : Zero (TateDisk p r) := ⟨⟨0⟩⟩

instance : One (TateDisk p r) := ⟨⟨WeightedC0.single 0 1⟩⟩

instance : Add (TateDisk p r) := ⟨fun f g => ⟨f.toWeighted + g.toWeighted⟩⟩

instance : Neg (TateDisk p r) := ⟨fun f => ⟨-f.toWeighted⟩⟩

instance : Sub (TateDisk p r) := ⟨fun f g => ⟨f.toWeighted - g.toWeighted⟩⟩

instance : Mul (TateDisk p r) :=
  ⟨fun f g => ofFun (fun n => ∑ kl ∈ Finset.antidiagonal n, f.coeff kl.1 * g.coeff kl.2)
    (mul_tendsto_zero f g)⟩

@[simp] lemma coeff_zero (k : ℕ) : (0 : TateDisk p r).coeff k = 0 := rfl

@[simp] lemma coeff_one (k : ℕ) : (1 : TateDisk p r).coeff k = if k = 0 then 1 else 0 :=
  WeightedC0.single_apply 0 k 1

@[simp] lemma coeff_add (f g : TateDisk p r) (k : ℕ) :
    (f + g).coeff k = f.coeff k + g.coeff k := rfl

@[simp] lemma coeff_neg (f : TateDisk p r) (k : ℕ) : (-f).coeff k = -f.coeff k := rfl

@[simp] lemma coeff_sub (f g : TateDisk p r) (k : ℕ) :
    (f - g).coeff k = f.coeff k - g.coeff k := rfl

@[simp] lemma coeff_mul (f g : TateDisk p r) (n : ℕ) :
    (f * g).coeff n = ∑ kl ∈ Finset.antidiagonal n, f.coeff kl.1 * g.coeff kl.2 := rfl

/-- Underlying power series map of `TateDisk p r`. -/
def psFun (f : TateDisk p r) : PowerSeries ℂ_[p] := PowerSeries.mk f.coeff

lemma psFun_inj : Function.Injective (psFun (p := p) (r := r)) :=
  fun _ _ h => ext fun k => by simpa [psFun] using congr_arg (PowerSeries.coeff k) h

lemma psFun_add (f g : TateDisk p r) : psFun (f + g) = psFun f + psFun g := by
  ext k; simp [psFun]

lemma psFun_mul (f g : TateDisk p r) : psFun (f * g) = psFun f * psFun g := by
  ext k; simp [psFun, PowerSeries.coeff_mul]

lemma psFun_one : psFun (1 : TateDisk p r) = 1 := by
  ext k; simp [psFun, PowerSeries.coeff_one]

instance : CommRing (TateDisk p r) where
  add_assoc _ _ _ := ext fun _ => add_assoc _ _ _
  zero_add _ := ext fun _ => zero_add _
  add_zero _ := ext fun _ => add_zero _
  add_comm _ _ := ext fun _ => add_comm _ _
  sub_eq_add_neg _ _ := ext fun _ => sub_eq_add_neg _ _
  neg_add_cancel _ := ext fun _ => neg_add_cancel _
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc _ _ _ := psFun_inj (by simp [psFun_mul, mul_assoc])
  one_mul _ := psFun_inj (by simp [psFun_mul, psFun_one])
  mul_one _ := psFun_inj (by simp [psFun_mul, psFun_one])
  left_distrib _ _ _ := psFun_inj (by simp [psFun_mul, psFun_add, left_distrib])
  right_distrib _ _ _ := psFun_inj (by simp [psFun_mul, psFun_add, right_distrib])
  zero_mul _ := ext fun _ => by simp
  mul_zero _ := ext fun _ => by simp
  mul_comm _ _ := psFun_inj (by simp [psFun_mul, mul_comm])

instance : NormedCommRing (TateDisk p r) where
  norm f := ‖f.toWeighted‖
  dist f g := dist f.toWeighted g.toWeighted
  dist_self f := dist_self f.toWeighted
  dist_comm f g := dist_comm f.toWeighted g.toWeighted
  dist_triangle f g h := dist_triangle f.toWeighted g.toWeighted h.toWeighted
  eq_of_dist_eq_zero h := ext fun k => congr_arg (fun w => w k) (eq_of_dist_eq_zero h)
  dist_eq f g := dist_eq_norm_neg_add f.toWeighted g.toWeighted
  norm_mul_le f g := (WeightedC0.norm_le_iff (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    fun n => mul_coeff_bound f g n

@[simp] lemma norm_toWeighted (f : TateDisk p r) : ‖f.toWeighted‖ = ‖f‖ := rfl

lemma norm_le_iff {f : TateDisk p r} {C : ℝ} (hC : 0 ≤ C) :
    ‖f‖ ≤ C ↔ ∀ k : ℕ, ‖f.coeff k‖ * r.val ^ k ≤ C := WeightedC0.norm_le_iff hC

lemma term_le_norm (f : TateDisk p r) (k : ℕ) : ‖f.coeff k‖ * r.val ^ k ≤ ‖f‖ :=
  WeightedC0.term_le_norm f.toWeighted k

lemma norm_add_le_max (f g : TateDisk p r) : ‖f + g‖ ≤ max ‖f‖ ‖g‖ :=
  WeightedC0.norm_add_le_max f.toWeighted g.toWeighted

lemma exists_eq_norm {f : TateDisk p r} (hf : f ≠ 0) :
    ∃ k : ℕ, ‖f.coeff k‖ * r.val ^ k = ‖f‖ :=
  WeightedC0.exists_eq_norm (f := f.toWeighted) fun h =>
    hf (ext fun k => by change f.toWeighted k = (0 : WeightedC0 _ _ _) k; rw [h])

instance : IsUltrametricDist (TateDisk p r) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm norm_add_le_max

instance : NormOneClass (TateDisk p r) where
  norm_one := by
    change ‖WeightedC0.single (p := p) (w := fun k => PosReal.pow r k) 0 1‖ = 1
    simp [WeightedC0.norm_single]

instance : SMul ℂ_[p] (TateDisk p r) := ⟨fun c f => ⟨c • f.toWeighted⟩⟩

@[simp] lemma coeff_smul (c : ℂ_[p]) (f : TateDisk p r) (k : ℕ) :
    (c • f).coeff k = c * f.coeff k := rfl

@[simp] lemma coeff_sum {α : Type*} (s : Finset α) (f : α → TateDisk p r) (k : ℕ) :
    (∑ a ∈ s, f a).coeff k = ∑ a ∈ s, (f a).coeff k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

instance : Module ℂ_[p] (TateDisk p r) where
  one_smul _ := ext fun _ => one_mul _
  mul_smul _ _ _ := ext fun _ => mul_assoc _ _ _
  smul_zero _ := ext fun _ => mul_zero _
  smul_add _ _ _ := ext fun _ => mul_add _ _ _
  add_smul _ _ _ := ext fun _ => add_mul _ _ _
  zero_smul _ := ext fun _ => zero_mul _

instance : Algebra ℂ_[p] (TateDisk p r) where
  algebraMap :=
    { toFun := fun c => ⟨WeightedC0.single 0 c⟩
      map_one' := rfl
      map_mul' := fun a b => ext fun k => by
        cases k with
        | zero => simp [coeff_mul]
        | succ k =>
          simp only [coeff_mul, coeff_mk, WeightedC0.single_apply_ne (Nat.succ_ne_zero k)]
          refine (Finset.sum_eq_zero fun kl hkl => ?_).symm
          have hsum := Finset.mem_antidiagonal.mp hkl
          by_cases h1 : kl.1 = 0
          · simp [show kl.2 ≠ 0 by omega]
          · simp [h1]
      map_zero' := ext fun _ => by
        simp only [coeff_mk, coeff_zero, WeightedC0.single_zero, WeightedC0.zero_apply]
      map_add' := fun a b => ext fun k => by
        cases k <;> simp only [coeff_add, coeff_mk, WeightedC0.single_apply_same,
          WeightedC0.single_apply_ne (Nat.succ_ne_zero _), add_zero] }
  commutes' _ _ := mul_comm _ _
  smul_def' c f := ext fun n => by
    simp only [coeff_smul, coeff_mul, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [Finset.sum_eq_single (0, n)]
    · simp
    · intro kl hkl hne; have := Finset.mem_antidiagonal.mp hkl
      simp [show kl.1 ≠ 0 from fun h0 => hne (Prod.ext h0 (by omega))]
    · exact fun hnot => absurd (Finset.mem_antidiagonal.mpr (zero_add n)) hnot

@[simp] lemma coeff_algebraMap (c : ℂ_[p]) (k : ℕ) :
    (algebraMap ℂ_[p] (TateDisk p r) c).coeff k = if k = 0 then c else 0 :=
  WeightedC0.single_apply 0 k c

instance : NormedAlgebra ℂ_[p] (TateDisk p r) where
  norm_smul_le c f := norm_smul_le c f.toWeighted

/-- Isometric equivalence `TateDisk p r ≃ᵢ WeightedC0 p ℕ (fun k => PosReal.pow r k)`. -/
def toWeightedIsometry : TateDisk p r ≃ᵢ WeightedC0 p ℕ (fun k => PosReal.pow r k) where
  toFun f := f.toWeighted
  invFun w := ⟨w⟩
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun _ _ => rfl

instance : CompleteSpace (TateDisk p r) := toWeightedIsometry.completeSpace_iff.mpr inferInstance

/-- The algebra embedding `TateDisk p r →ₐ[ℂ_[p]] PowerSeries ℂ_[p]`. -/
def toPowerSeries : TateDisk p r →ₐ[ℂ_[p]] PowerSeries ℂ_[p] where
  toFun := psFun
  map_one' := psFun_one
  map_mul' := psFun_mul
  map_zero' := by ext k; simp [psFun]
  map_add' := psFun_add
  commutes' c := by ext k; simp [psFun, PowerSeries.coeff_C, coeff_algebraMap]

@[simp] lemma coeff_toPowerSeries (f : TateDisk p r) (k : ℕ) :
    PowerSeries.coeff k (toPowerSeries f) = f.coeff k := by simp [toPowerSeries, psFun]

lemma toPowerSeries_injective : Function.Injective (toPowerSeries (p := p) (r := r)) := psFun_inj

/-! #### Weierstrass Degree and Gauss Norm Multiplicativity -/

/-- The Weierstrass degree of `g : TateDisk p r`: largest `k` attaining `‖g‖`, or `0` if `g = 0`. -/
def weierstrassDeg (g : TateDisk p r) : ℕ := by
  classical
  exact if hg : g = 0 then 0 else
    let hfin := WeightedC0.finite_ge_of_tendsto_zero g.toWeighted (norm_pos_iff.mpr hg)
    have hne : hfin.toFinset.Nonempty := by
      obtain ⟨k, hk⟩ := exists_eq_norm hg; exact ⟨k, hfin.mem_toFinset.mpr hk.ge⟩
    hfin.toFinset.max' hne

@[simp] lemma weierstrassDeg_zero :
    weierstrassDeg (0 : TateDisk p r) = 0 := by simp [weierstrassDeg]

lemma norm_coeff_weierstrassDeg {g : TateDisk p r} (hg : g ≠ 0) :
    ‖g.coeff (weierstrassDeg g)‖ * r.val ^ (weierstrassDeg g) = ‖g‖ := by
  classical
  unfold weierstrassDeg; split_ifs with h
  · exact absurd h hg
  · set hfin := WeightedC0.finite_ge_of_tendsto_zero g.toWeighted (norm_pos_iff.mpr hg)
    exact le_antisymm (term_le_norm g _) (hfin.mem_toFinset.mp (Finset.max'_mem hfin.toFinset _))

lemma norm_coeff_lt_of_gt_weierstrassDeg {g : TateDisk p r} (hg : g ≠ 0) {k : ℕ}
    (hk : weierstrassDeg g < k) : ‖g.coeff k‖ * r.val ^ k < ‖g‖ := by
  classical
  refine lt_of_not_ge fun hge => not_le.mpr hk ?_
  unfold weierstrassDeg; split_ifs with h
  · exact absurd h hg
  · set hfin := WeightedC0.finite_ge_of_tendsto_zero g.toWeighted (norm_pos_iff.mpr hg)
    exact Finset.le_max' hfin.toFinset k (hfin.mem_toFinset.mpr hge)

lemma coeff_weierstrassDeg_ne_zero {g : TateDisk p r} (hg : g ≠ 0) :
    g.coeff (weierstrassDeg g) ≠ 0 := fun h0 => by
  have h := norm_coeff_weierstrassDeg hg
  rw [h0, norm_zero, zero_mul] at h; exact (norm_pos_iff.mpr hg).ne' h.symm

lemma weierstrassDeg_eq_of {g : TateDisk p r} (hg : g ≠ 0) {d : ℕ}
    (h1 : ‖g.coeff d‖ * r.val ^ d = ‖g‖) (h2 : ∀ k > d, ‖g.coeff k‖ * r.val ^ k < ‖g‖) :
    weierstrassDeg g = d :=
  le_antisymm (le_of_not_gt fun hgt => (h2 _ hgt).ne (norm_coeff_weierstrassDeg hg))
    (le_of_not_gt fun hlt => (norm_coeff_lt_of_gt_weierstrassDeg hg hlt).ne h1)

private lemma mul_term_lt_of_gt {f g : TateDisk p r} (hf : f ≠ 0) (hg : g ≠ 0)
    {k l : ℕ} (hgt : weierstrassDeg f < k ∨ weierstrassDeg g < l) :
    ‖f.coeff k * g.coeff l‖ * r.val ^ (k + l) < ‖f‖ * ‖g‖ := by
  rw [norm_mul, pow_add]
  have heq : ‖f.coeff k‖ * ‖g.coeff l‖ * (r.val ^ k * r.val ^ l) =
      (‖f.coeff k‖ * r.val ^ k) * (‖g.coeff l‖ * r.val ^ l) := by ring
  rw [heq]
  rcases hgt with h1 | h2
  · exact (mul_le_mul_of_nonneg_left (term_le_norm g l)
      (mul_nonneg (norm_nonneg _) (pow_nonneg r.property.le _))).trans_lt
      (mul_lt_mul_of_pos_right (norm_coeff_lt_of_gt_weierstrassDeg hf h1) (norm_pos_iff.mpr hg))
  · exact (mul_le_mul_of_nonneg_right (term_le_norm f k)
      (mul_nonneg (norm_nonneg _) (pow_nonneg r.property.le _))).trans_lt
      (mul_lt_mul_of_pos_left (norm_coeff_lt_of_gt_weierstrassDeg hg h2) (norm_pos_iff.mpr hf))

private lemma norm_coeff_mul_weierstrassDeg {f g : TateDisk p r} (hf : f ≠ 0) (hg : g ≠ 0) :
    ‖(f * g).coeff (weierstrassDeg f + weierstrassDeg g)‖ *
      r.val ^ (weierstrassDeg f + weierstrassDeg g) = ‖f‖ * ‖g‖ := by
  set d₁ := weierstrassDeg f; set d₂ := weierstrassDeg g
  have hlead : ‖f.coeff d₁ * g.coeff d₂‖ * r.val ^ (d₁ + d₂) = ‖f‖ * ‖g‖ := by
    rw [norm_mul, pow_add]
    calc ‖f.coeff d₁‖ * ‖g.coeff d₂‖ * (r.val ^ d₁ * r.val ^ d₂)
        = (‖f.coeff d₁‖ * r.val ^ d₁) * (‖g.coeff d₂‖ * r.val ^ d₂) := by ring
      _ = ‖f‖ * ‖g‖ := by rw [norm_coeff_weierstrassDeg hf, norm_coeff_weierstrassDeg hg]
  set S := (Finset.antidiagonal (d₁ + d₂)).erase (d₁, d₂)
  have hrest_lt : ‖∑ kl ∈ S, f.coeff kl.1 * g.coeff kl.2‖ * r.val ^ (d₁ + d₂) < ‖f‖ * ‖g‖ := by
    by_cases hS : S.Nonempty
    · obtain ⟨kl₀, hkl₀, hmax⟩ := Finset.exists_max_image S
        (fun kl => ‖f.coeff kl.1 * g.coeff kl.2‖ * r.val ^ (d₁ + d₂)) hS
      refine (norm_sum_mul_le (pow_pos r.property _)
        (mul_nonneg (norm_nonneg _) (pow_nonneg r.property.le _))
        hmax).trans_lt ?_
      have hmem := Finset.mem_erase.mp hkl₀
      have hsum : kl₀.1 + kl₀.2 = d₁ + d₂ := Finset.mem_antidiagonal.mp hmem.2
      have hgt : d₁ < kl₀.1 ∨ d₂ < kl₀.2 := by
        by_contra hnot; push Not at hnot; apply hmem.1; ext <;> dsimp <;> omega
      rw [← hsum]; exact mul_term_lt_of_gt hf hg hgt
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      simpa using mul_pos (norm_pos_iff.mpr hf) (norm_pos_iff.mpr hg)
  have hsplit : (f * g).coeff (d₁ + d₂) =
      f.coeff d₁ * g.coeff d₂ + ∑ kl ∈ S, f.coeff kl.1 * g.coeff kl.2 :=
    (Finset.add_sum_erase (Finset.antidiagonal (d₁ + d₂))
      (fun kl => f.coeff kl.1 * g.coeff kl.2)
      (a := (d₁, d₂)) (Finset.mem_antidiagonal.mpr rfl)).symm
  have hne : ‖f.coeff d₁ * g.coeff d₂‖ ≠ ‖∑ kl ∈ S, f.coeff kl.1 * g.coeff kl.2‖ := fun heq => by
    have hmul := congr_arg (· * r.val ^ (d₁ + d₂)) heq; linarith
  rw [hsplit, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne,
    max_mul_of_nonneg _ _ (pow_nonneg r.property.le _), hlead, max_eq_left hrest_lt.le]

/-- Gauss norm multiplicativity on `TateDisk p r`: `‖f * g‖ = ‖f‖ * ‖g‖`. -/
theorem norm_mul_eq (f g : TateDisk p r) : ‖f * g‖ = ‖f‖ * ‖g‖ := by
  by_cases hf : f = 0; · simp [hf]
  by_cases hg : g = 0; · simp [hg]
  exact le_antisymm (norm_mul_le f g)
    ((norm_coeff_mul_weierstrassDeg hf hg).symm.le.trans (term_le_norm (f * g) _))

theorem weierstrassDeg_mul {f g : TateDisk p r} (hf : f ≠ 0) (hg : g ≠ 0) :
    weierstrassDeg (f * g) = weierstrassDeg f + weierstrassDeg g := by
  have hfg : f * g ≠ 0 := fun h0 => by
    have h := norm_mul_eq f g; rw [h0, norm_zero] at h
    exact (mul_pos (norm_pos_iff.mpr hf) (norm_pos_iff.mpr hg)).ne' h.symm
  refine weierstrassDeg_eq_of hfg (by rw [norm_mul_eq]; exact norm_coeff_mul_weierstrassDeg hf hg)
    fun n hn => ?_
  rw [norm_mul_eq, coeff_mul]
  obtain ⟨kl₀, hkl₀, hmax⟩ := Finset.exists_max_image (Finset.antidiagonal n)
    (fun kl => ‖f.coeff kl.1 * g.coeff kl.2‖ * r.val ^ n)
    ⟨(0, n), Finset.mem_antidiagonal.mpr (zero_add n)⟩
  have hsum : kl₀.1 + kl₀.2 = n := Finset.mem_antidiagonal.mp hkl₀
  have hgt : weierstrassDeg f < kl₀.1 ∨ weierstrassDeg g < kl₀.2 := by omega
  refine (norm_sum_mul_le (pow_pos r.property n)
    (mul_nonneg (norm_nonneg _) (pow_nonneg r.property.le _))
    hmax).trans_lt ?_
  rw [← hsum]; exact mul_term_lt_of_gt hf hg hgt

instance : NoZeroDivisors (TateDisk p r) := ⟨fun {f g} hfg => by
  have h : ‖f‖ * ‖g‖ = 0 := by rw [← norm_mul_eq, hfg, norm_zero]
  exact (mul_eq_zero.mp h).imp norm_eq_zero.mp norm_eq_zero.mp⟩

instance : Nontrivial (TateDisk p r) := ⟨⟨0, 1, fun h => by
  have h0 := congr_arg (fun f : TateDisk p r => f.coeff 0) h; simp at h0⟩⟩

instance : IsDomain (TateDisk p r) := NoZeroDivisors.to_isDomain _

/-! #### Coordinate `T`, Evaluation, Restriction, Derivation `D`, Frobenius, and `U` -/

/-- The coordinate indeterminate `T` in `TateDisk p r`. -/
def T : TateDisk p r := ⟨WeightedC0.single 1 1⟩

@[simp] lemma coeff_T (k : ℕ) : (T : TateDisk p r).coeff k = if k = 1 then 1 else 0 :=
  WeightedC0.single_apply 1 k 1

@[simp] lemma coeff_T_pow (n k : ℕ) :
    ((T : TateDisk p r) ^ n).coeff k = if k = n then 1 else 0 := by
  have hT : toPowerSeries (T : TateDisk p r) = PowerSeries.X := by ext m; simp [PowerSeries.coeff_X]
  rw [← coeff_toPowerSeries, map_pow, hT, PowerSeries.coeff_X_pow]

@[simp] lemma norm_T : ‖(T : TateDisk p r)‖ = r.val := by
  change ‖WeightedC0.single (p := p) (w := fun k => PosReal.pow r k) 1 1‖ = r.val
  simp [WeightedC0.norm_single]

@[simp] lemma norm_T_pow (n : ℕ) : ‖(T : TateDisk p r) ^ n‖ = r.val ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, norm_mul_eq, ih, norm_T, pow_succ]

lemma summable_eval (z : ℂ_[p]) (hz : ‖z‖ ≤ r.val) (f : TateDisk p r) :
    Summable (fun k : ℕ => f.coeff k * z ^ k) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, tendsto_zero_iff_norm_tendsto_zero,
    Nat.cofinite_eq_atTop]
  exact squeeze_zero (f := fun k => ‖f.coeff k * z ^ k‖) (g := fun k => ‖f.coeff k‖ * r.val ^ k)
    (fun _ => norm_nonneg _)
    (fun k => by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz k) (norm_nonneg _))
    (tendsto_coeff_zero f)

/-- Evaluation `f ↦ f(z)` on `‖z‖ ≤ r` as a `ℂ_[p]`-algebra homomorphism. -/
def eval (z : ℂ_[p]) (hz : ‖z‖ ≤ r.val) : TateDisk p r →ₐ[ℂ_[p]] ℂ_[p] where
  toFun f := ∑' k : ℕ, f.coeff k * z ^ k
  map_one' := by simp only [coeff_one, ite_mul, one_mul, zero_mul, tsum_ite_eq, pow_zero]
  map_mul' f g := by
    have hf := summable_eval z hz f; have hg := summable_eval z hz g
    have hprod := summable_prod_mul hf hg (M := max ‖f‖ ‖g‖) (le_max_of_le_left (norm_nonneg f))
      (fun k => by
        rw [norm_mul, norm_pow]
        exact ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz k)
          (norm_nonneg _)).trans (term_le_norm f k)).trans (le_max_left _ _))
      (fun k => by
        rw [norm_mul, norm_pow]
        exact ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz k)
          (norm_nonneg _)).trans (term_le_norm g k)).trans (le_max_right _ _))
    rw [hf.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg hprod]
    congr 1; ext n; rw [coeff_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun kl hkl => by rw [← Finset.mem_antidiagonal.mp hkl, pow_add]; ring
  map_zero' := by simp
  map_add' f g := by
    simp only [coeff_add, add_mul]
    exact (summable_eval z hz f).tsum_add (summable_eval z hz g)
  commutes' c := by
    simp only [coeff_algebraMap, ite_mul, zero_mul, tsum_ite_eq, pow_zero, mul_one,
      Algebra.algebraMap_self, RingHom.id_apply]

lemma norm_eval_le (z : ℂ_[p]) (hz : ‖z‖ ≤ r.val) (f : TateDisk p r) : ‖eval z hz f‖ ≤ ‖f‖ :=
  IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg f) fun k => by
    rw [norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz k) (norm_nonneg _)).trans
      (term_le_norm f k)

@[simp] lemma eval_T (z : ℂ_[p]) (hz : ‖z‖ ≤ r.val) : eval z hz (T : TateDisk p r) = z := by
  change ∑' k : ℕ, (T : TateDisk p r).coeff k * z ^ k = z
  simp only [coeff_T, ite_mul, one_mul, zero_mul, tsum_ite_eq, pow_one]

/-- Evaluation at `0 : ℂ_[p]`, extracting the constant coefficient `f.coeff 0`. -/
def evalZero : TateDisk p r →ₐ[ℂ_[p]] ℂ_[p] := eval 0 (by simp [r.property.le])

@[simp] lemma evalZero_apply (f : TateDisk p r) : evalZero f = f.coeff 0 := by
  change ∑' k : ℕ, f.coeff k * (0 : ℂ_[p]) ^ k = f.coeff 0
  rw [tsum_eq_single 0]; · simp
  · intro k hk; simp [zero_pow hk]

/-- Restriction homomorphism `TateDisk p r₂ →ₐ[ℂ_[p]] TateDisk p r₁` for `r₁ ≤ r₂`. -/
def restrict {r₁ r₂ : PosReal} (h : r₁.val ≤ r₂.val) : TateDisk p r₂ →ₐ[ℂ_[p]] TateDisk p r₁ where
  toFun f := ofFun f.coeff <|
    squeeze_zero (f := fun k => ‖f.coeff k‖ * r₁.val ^ k) (g := fun k => ‖f.coeff k‖ * r₂.val ^ k)
      (fun k => mul_nonneg (norm_nonneg _) (pow_nonneg r₁.property.le k))
      (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r₁.property.le h k) (norm_nonneg _))
      (tendsto_coeff_zero f)
  map_one' := ext fun k => by simp [coeff_one]
  map_mul' _ _ := ext fun _ => rfl
  map_zero' := ext fun _ => rfl
  map_add' _ _ := ext fun _ => rfl
  commutes' c := ext fun k => by simp [coeff_algebraMap]

@[simp] lemma coeff_restrict {r₁ r₂ : PosReal} (h : r₁.val ≤ r₂.val) (f : TateDisk p r₂) (k : ℕ) :
    (restrict h f).coeff k = f.coeff k := rfl

lemma restrict_injective {r₁ r₂ : PosReal} (h : r₁.val ≤ r₂.val) :
    Function.Injective (restrict (p := p) h) :=
  fun _ _ heq => ext fun k => congr_arg (fun g => g.coeff k) heq

lemma norm_restrict_le {r₁ r₂ : PosReal} (h : r₁.val ≤ r₂.val) (f : TateDisk p r₂) :
    ‖restrict h f‖ ≤ ‖f‖ :=
  (norm_le_iff (norm_nonneg f)).mpr fun k =>
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r₁.property.le h k) (norm_nonneg _)).trans
      (term_le_norm f k)

/-- The Euler derivation `D = T d/dT` on `TateDisk p r`, `(D f).coeff k = k * f.coeff k`. -/
def D : TateDisk p r →L[ℂ_[p]] TateDisk p r :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        ⟨WeightedC0.diagCLM (fun k : ℕ => (k : ℂ_[p])) 1 zero_le_one
          (IsUltrametricDist.norm_natCast_le_one ℂ_[p]) f.toWeighted⟩
      map_add' := fun f g => ext fun k => by
        change (k : ℂ_[p]) * (f.coeff k + g.coeff k) =
          (k : ℂ_[p]) * f.coeff k + (k : ℂ_[p]) * g.coeff k
        exact mul_add _ _ _
      map_smul' := fun c f => ext fun k => by
        change (k : ℂ_[p]) * (c * f.coeff k) = c * ((k : ℂ_[p]) * f.coeff k)
        ring }
    1 fun f => by
      rw [one_mul]; refine (norm_le_iff (norm_nonneg f)).mpr fun k => ?_
      change ‖(k : ℂ_[p]) * f.coeff k‖ * r.val ^ k ≤ ‖f‖; rw [norm_mul, mul_assoc]
      exact (mul_le_mul (IsUltrametricDist.norm_natCast_le_one ℂ_[p] k) (term_le_norm f k)
        (mul_nonneg (norm_nonneg _) (pow_nonneg r.property.le k)) zero_le_one).trans_eq (one_mul _)

@[simp] lemma coeff_D (f : TateDisk p r) (k : ℕ) : (D f).coeff k = (k : ℂ_[p]) * f.coeff k := rfl

lemma norm_D_le (f : TateDisk p r) : ‖D f‖ ≤ ‖f‖ := (norm_le_iff (norm_nonneg f)).mpr fun k => by
  rw [coeff_D, norm_mul, mul_assoc]
  exact (mul_le_mul (IsUltrametricDist.norm_natCast_le_one ℂ_[p] k) (term_le_norm f k)
    (mul_nonneg (norm_nonneg _) (pow_nonneg r.property.le k)) zero_le_one).trans_eq (one_mul _)

@[simp] lemma D_T : D (T : TateDisk p r) = T := ext fun k => by by_cases h : k = 1 <;> simp [h]

@[simp] lemma D_one : D (1 : TateDisk p r) = 0 := ext fun k => by cases k <;> simp

@[simp] lemma D_algebraMap (c : ℂ_[p]) : D (algebraMap ℂ_[p] (TateDisk p r) c) = 0 :=
  ext fun k => by cases k <;> simp

lemma D_mul (f g : TateDisk p r) : D (f * g) = D f * g + f * D g := by
  ext n; simp only [coeff_D, coeff_add, coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  have hsum : (n : ℂ_[p]) = (kl.1 : ℂ_[p]) + (kl.2 : ℂ_[p]) := by
    exact_mod_cast (Finset.mem_antidiagonal.mp hkl).symm
  rw [hsum]; ring

lemma D_pow (f : TateDisk p r) : ∀ n : ℕ, D (f ^ (n + 1)) = ((n + 1 : ℕ) : ℂ_[p]) • (f ^ n * D f)
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, D_mul, D_pow f n, smul_mul_assoc, mul_right_comm, ← pow_succ]
    nth_rw 2 [← one_smul ℂ_[p] (f ^ (n + 1) * D f)]
    rw [← add_smul]; congr 1

/-- Frobenius algebra endomorphism `f(T) ↦ f(T^m)` from `TateDisk p (r^m)` to `TateDisk p r`. -/
def frob (m : ℕ) (hm : 0 < m) : TateDisk p (PosReal.pow r m) →ₐ[ℂ_[p]] TateDisk p r where
  toFun f := ofFun (fun k => if m ∣ k then f.coeff (k / m) else 0) <| by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (tendsto_coeff_zero f)) ε hε
    refine ⟨m * N, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg r.property.le _))]
    split_ifs with hdiv
    · obtain ⟨q, rfl⟩ := hdiv; have hq := hN q (Nat.le_of_mul_le_mul_left hk hm)
      rw [Nat.mul_div_cancel_left q hm, pow_mul]
      rw [Real.dist_eq, sub_zero, PosReal.pow_val,
        abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg
          (pow_nonneg r.property.le m) q))] at hq
      exact hq
    · simpa using hε
  map_one' := ext fun k => by
    cases k with
    | zero => simp
    | succ k =>
      simp only [coeff_ofFun, coeff_one, Nat.succ_ne_zero, ite_false]
      split_ifs with hd h0
      · exact absurd h0 (Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos k) hd) hm).ne'
      · rfl
      · rfl
  map_mul' f g := ext fun k => by
    simp only [coeff_ofFun, coeff_mul]
    split_ifs with hd
    · obtain ⟨n, rfl⟩ := hd; rw [Nat.mul_div_cancel_left n hm]; symm
      rw [← Finset.sum_filter_of_ne (p := fun ij => m ∣ ij.1 ∧ m ∣ ij.2)]
      · refine Finset.sum_nbij' (fun ij => (ij.1 / m, ij.2 / m))
          (fun ab => (m * ab.1, m * ab.2)) ?_ ?_ ?_ ?_ ?_
        · intro ij hij; simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hij ⊢
          obtain ⟨a, ha⟩ := hij.2.1; obtain ⟨b, hb⟩ := hij.2.2
          rw [ha, hb, Nat.mul_div_cancel_left _ hm, Nat.mul_div_cancel_left _ hm]
          exact Nat.eq_of_mul_eq_mul_left hm (by linarith)
        · intro ab hab; simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hab ⊢
          exact ⟨by rw [← mul_add, hab], dvd_mul_right m _, dvd_mul_right m _⟩
        · intro ij hij; simp only [Finset.mem_filter] at hij
          ext <;> dsimp <;> exact Nat.mul_div_cancel' (by first | exact hij.2.1 | exact hij.2.2)
        · intro ab _; ext <;> dsimp <;> exact Nat.mul_div_cancel_left _ hm
        · intro ij hij; simp only [Finset.mem_filter] at hij; simp [hij.2.1, hij.2.2]
      · intro ij _ hne; by_contra hnot; apply hne
        by_cases h1 : m ∣ ij.1
        · simp [h1, show ¬ m ∣ ij.2 from fun h2 => hnot ⟨h1, h2⟩]
        · simp [h1]
    · exact (Finset.sum_eq_zero fun ij hij => by
        by_cases h1 : m ∣ ij.1
        · have h2 : ¬ m ∣ ij.2 := fun h2 => hd (Finset.mem_antidiagonal.mp hij ▸ dvd_add h1 h2)
          simp [h1, h2]
        · simp [h1]).symm
  map_zero' := ext fun _ => by simp
  map_add' _ _ := ext fun _ => by simp only [coeff_ofFun, coeff_add]; split_ifs <;> simp
  commutes' c := ext fun k => by
    cases k with
    | zero => simp
    | succ k =>
      simp only [coeff_ofFun, coeff_algebraMap, Nat.succ_ne_zero, ite_false]
      split_ifs with hd h0
      · exact absurd h0 (Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos k) hd) hm).ne'
      · rfl
      · rfl

@[simp] lemma coeff_frob (m : ℕ) (hm : 0 < m) (f : TateDisk p (PosReal.pow r m)) (k : ℕ) :
    (frob m hm f).coeff k = if m ∣ k then f.coeff (k / m) else 0 := rfl

lemma norm_frob (m : ℕ) (hm : 0 < m) (f : TateDisk p (PosReal.pow r m)) : ‖frob m hm f‖ = ‖f‖ :=
  le_antisymm ((norm_le_iff (norm_nonneg f)).mpr fun k => by
    simp only [coeff_frob]; split_ifs with hd
    · obtain ⟨q, rfl⟩ := hd; rw [Nat.mul_div_cancel_left q hm, pow_mul]; exact term_le_norm f q
    · simp [norm_nonneg f])
    ((norm_le_iff (norm_nonneg _)).mpr fun q => by
      simpa [coeff_frob, Nat.mul_div_cancel_left q hm, pow_mul] using
        term_le_norm (frob m hm f) (m * q))

@[simp] lemma frob_T (m : ℕ) (hm : 0 < m) :
    frob m hm (T : TateDisk p (PosReal.pow r m)) = (T : TateDisk p r) ^ m := by
  ext k; simp only [coeff_frob, coeff_T, coeff_T_pow]
  by_cases hkm : k = m
  · subst hkm; simp [Nat.div_self hm]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hkm)]
    split_ifs with hdiv h1
    · obtain ⟨q, rfl⟩ := hdiv; rw [Nat.mul_div_cancel_left q hm] at h1
      exact absurd (by simp [h1]) hkm
    · rfl
    · rfl

/-- Dwork operator `U_m : TateDisk p r →L[ℂ_[p]] TateDisk p (r^m)`,
with `(U m hm f).coeff k = f.coeff (m * k)`. -/
def U (m : ℕ) (hm : 0 < m) : TateDisk p r →L[ℂ_[p]] TateDisk p (PosReal.pow r m) :=
  LinearMap.mkContinuous
    { toFun := fun f => ofFun (fun k => f.coeff (m * k)) <| by
        have hmul : Tendsto (fun k : ℕ => m * k) atTop atTop :=
          tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => hk.trans (Nat.le_mul_of_pos_left k hm)⟩
        simpa only [PosReal.pow_val, ← pow_mul, Function.comp_def] using
          (tendsto_coeff_zero f).comp hmul
      map_add' := fun _ _ => ext fun _ => rfl
      map_smul' := fun _ _ => ext fun _ => rfl }
    1 fun f => by
      rw [one_mul]; refine (norm_le_iff (norm_nonneg f)).mpr fun k => ?_
      change ‖f.coeff (m * k)‖ * (r.val ^ m) ^ k ≤ ‖f‖
      rw [← pow_mul]; exact term_le_norm f (m * k)

@[simp] lemma coeff_U (m : ℕ) (hm : 0 < m) (f : TateDisk p r) (k : ℕ) :
    (U m hm f).coeff k = f.coeff (m * k) := rfl

lemma norm_U_le (m : ℕ) (hm : 0 < m) (f : TateDisk p r) : ‖U m hm f‖ ≤ ‖f‖ :=
  (norm_le_iff (norm_nonneg f)).mpr fun k => by
    simpa only [coeff_U, PosReal.pow_val, ← pow_mul] using term_le_norm f (m * k)

lemma U_frob_mul (m : ℕ) (hm : 0 < m) (g : TateDisk p (PosReal.pow r m)) (f : TateDisk p r) :
    U m hm (frob m hm g * f) = g * U m hm f := by
  ext k; simp only [coeff_U, coeff_mul, coeff_frob]
  rw [← Finset.sum_filter_of_ne (p := fun ij => m ∣ ij.1)]
  · refine Finset.sum_nbij' (fun ij => (ij.1 / m, ij.2 / m))
      (fun ab => (m * ab.1, m * ab.2)) ?_ ?_ ?_ ?_ ?_
    · intro ij hij; simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hij ⊢
      obtain ⟨a, ha⟩ := hij.2; have hb : ij.2 = m * (k - a) := by rw [Nat.mul_sub]; omega
      rw [ha, hb, Nat.mul_div_cancel_left _ hm, Nat.mul_div_cancel_left _ hm]
      have ha_le : a ≤ k := Nat.le_of_mul_le_mul_left (by omega : m * a ≤ m * k) hm; omega
    · intro ab hab; simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hab ⊢
      exact ⟨by rw [← mul_add, hab], dvd_mul_right m _⟩
    · intro ij hij; simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hij
      obtain ⟨a, ha⟩ := hij.2; have hb : m ∣ ij.2 := ⟨k - a, by rw [Nat.mul_sub]; omega⟩
      ext <;> dsimp
      · exact Nat.mul_div_cancel' (ha ▸ dvd_mul_right m a)
      · exact Nat.mul_div_cancel' hb
    · intro ab _; ext <;> dsimp <;> exact Nat.mul_div_cancel_left _ hm
    · intro ij hij; simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hij
      obtain ⟨a, ha⟩ := hij.2; have hb : m ∣ ij.2 := ⟨k - a, by rw [Nat.mul_sub]; omega⟩
      simp [ha, Nat.mul_div_cancel' hb]
  · intro _ _ hne; by_contra hnd; exact hne (by simp [hnd])

lemma D_U (m : ℕ) (hm : 0 < m) (f : TateDisk p r) :
    (m : ℂ_[p]) • D (U m hm f) = U m hm (D f) := ext fun _ => by simp [Nat.cast_mul, mul_assoc]

end TateDisk

end Dwork
