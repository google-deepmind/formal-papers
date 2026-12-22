module

public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.DworkSplitting
public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.WeightedBanach

import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# Multivariate Overconvergent Dwork Banach Algebra over `ℂ_[p]`

Provides the `n`-variable overconvergent Dwork Banach algebra `Dwork.DworkSpace p n ρ`
of power series `∑_{v : Fin n → ℕ} a_v x^v` with `‖a_v‖ * p^{ρ ∑_j v_j} → 0`:

- Positive weights `dworkWeight p n ρ v` and disk radius `dworkRadius p n ρ = p^{n ρ}`.
- Complete ultrametric `ℂ_[p]`-Banach algebra structure on `DworkSpace p n ρ`, monomial
  basis `monomial`, coordinates `var j`, diagonal monomial `tElem = ∏ j, var j`,
  disk embedding `ofTateDisk`, restriction `restrict`, evaluation `eval`, and `mkCLM`.
- Euler derivations `eulerOp j`, Dwork differential series `etaElem hρ j = ∑_m η_m x_j^{p^m}`
  with uniform leading/tail bounds on the window `[dworkB p, p * dworkC p]`, and the
  commuting twisted differential operators `twistedOp hρ s j = eulerOp j + s • etaElem hρ j`.
-/

@[expose] public section

noncomputable section

namespace Dwork

open Filter Topology
open scoped BigOperators NNReal

/-! ### Weights, Radii, and Multi-Index Order Intervals -/

/-- Radius `p^{n ρ}` of the 1D `TateDisk` embedded via `t = ∏ j, x_j` into `DworkSpace p n ρ`. -/
def dworkRadius (p : ℕ) [Fact p.Prime] (n : ℕ) (ρ : ℝ) : PosReal :=
  ⟨(p : ℝ) ^ ((n : ℝ) * ρ), Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _⟩

/-- Exponential weight `p^{ρ ∑_j v_j}` on multi-indices `v : Fin n → ℕ`. -/
def dworkWeight (p : ℕ) [Fact p.Prime] (n : ℕ) (ρ : ℝ) (v : Fin n → ℕ) : PosReal :=
  ⟨(p : ℝ) ^ (ρ * ∑ j : Fin n, (v j : ℝ)),
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _⟩

@[simp] lemma dworkRadius_val {p : ℕ} [Fact p.Prime] (n : ℕ) (ρ : ℝ) :
    (dworkRadius p n ρ).val = (p : ℝ) ^ ((n : ℝ) * ρ) := rfl

@[simp] lemma dworkWeight_val {p : ℕ} [Fact p.Prime] (n : ℕ) (ρ : ℝ) (v : Fin n → ℕ) :
    (dworkWeight p n ρ v).val = (p : ℝ) ^ (ρ * ∑ j : Fin n, (v j : ℝ)) := rfl

lemma dworkWeight_zero {p : ℕ} [Fact p.Prime] (n : ℕ) (ρ : ℝ) :
    (dworkWeight p n ρ 0).val = 1 := by
  simp [dworkWeight]

lemma dworkWeight_add {p : ℕ} [Fact p.Prime] (n : ℕ) (ρ : ℝ) (v w : Fin n → ℕ) :
    (dworkWeight p n ρ (v + w)).val = (dworkWeight p n ρ v).val * (dworkWeight p n ρ w).val := by
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  simp only [dworkWeight_val, Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib, mul_add]
  exact Real.rpow_add hp _ _

lemma dworkWeight_single {p : ℕ} [Fact p.Prime] {n : ℕ} (ρ : ℝ) (j : Fin n) (k : ℕ) :
    (dworkWeight p n ρ (Pi.single j k)).val = (p : ℝ) ^ (ρ * (k : ℝ)) := by
  simp only [dworkWeight_val]
  congr 2
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [Pi.single_eq_of_ne hij]
  · exact fun hnot => absurd (Finset.mem_univ j) hnot

lemma dworkWeight_const {p : ℕ} [Fact p.Prime] (n : ℕ) (ρ : ℝ) (k : ℕ) :
    dworkWeight p n ρ (fun _ => k) = PosReal.pow (dworkRadius p n ρ) k := by
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  apply Subtype.ext
  simp only [dworkWeight_val, PosReal.pow_val, dworkRadius_val, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Real.rpow_natCast, ← Real.rpow_mul hp.le]
  congr 1; ring

lemma dworkWeight_mono {p : ℕ} [Fact p.Prime] {n : ℕ} {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) (v : Fin n → ℕ) :
    (dworkWeight p n ρ₁ v).val ≤ (dworkWeight p n ρ₂ v).val := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  refine Real.rpow_le_rpow_of_exponent_le hp1 ?_
  exact mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun j _ => Nat.cast_nonneg (v j))

lemma dworkRadius_mono {p : ℕ} [Fact p.Prime] {n : ℕ} {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) :
    (dworkRadius p n ρ₁).val ≤ (dworkRadius p n ρ₂).val := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  exact Real.rpow_le_rpow_of_exponent_le hp1 (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n))

/-- Finite lower interval `{ u : Fin n → ℕ | u ≤ v }` for Cauchy product indexing. -/
def multiIic {n : ℕ} (v : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun j => Finset.range (v j + 1)

@[simp] lemma mem_multiIic {n : ℕ} {u v : Fin n → ℕ} : u ∈ multiIic v ↔ u ≤ v := by
  simp [multiIic, Pi.le_def]

private lemma pi_add_tsub {n : ℕ} {u v : Fin n → ℕ} (h : u ≤ v) : u + (v - u) = v :=
  funext fun j => Nat.add_sub_of_le (h j)

private lemma pi_tsub_tsub {n : ℕ} {u v : Fin n → ℕ} (h : u ≤ v) : v - (v - u) = u :=
  funext fun j => Nat.sub_sub_self (h j)

private lemma pi_add_tsub_left {n : ℕ} (u v : Fin n → ℕ) : u + v - u = v :=
  funext fun j => Nat.add_sub_cancel_left (u j) (v j)

private lemma pi_sub_zero {n : ℕ} (v : Fin n → ℕ) : v - 0 = v :=
  funext fun j => Nat.sub_zero (v j)

private lemma pi_sub_self {n : ℕ} (v : Fin n → ℕ) : v - v = 0 :=
  funext fun j => Nat.sub_self (v j)

private lemma pi_zero_le {n : ℕ} (v : Fin n → ℕ) : (0 : Fin n → ℕ) ≤ v :=
  fun j => Nat.zero_le (v j)

/-! ### Multivariate Overconvergent Dwork Banach Algebra -/

/-- Multivariate overconvergent Banach algebra `DworkSpace p n ρ` over `ℂ_[p]` consisting of
formal power series `∑_{v : Fin n → ℕ} a_v x^v` with `‖a_v‖ * p^{ρ ∑_j v_j} → 0`. -/
structure DworkSpace (p : ℕ) [Fact p.Prime] (n : ℕ) (ρ : ℝ) where
  /-- Underlying weighted `c₀` sequence of Taylor coefficients. -/
  toWeighted : WeightedC0 p (Fin n → ℕ) (dworkWeight p n ρ)

namespace DworkSpace

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ρ : ℝ}

/-- The `v`-th power-series coefficient of `f : DworkSpace p n ρ`. -/
def coeff (f : DworkSpace p n ρ) (v : Fin n → ℕ) : ℂ_[p] := f.toWeighted v

/-- Construct an element of `DworkSpace p n ρ` from coefficients tending to `0` with weight. -/
def ofFun (a : (Fin n → ℕ) → ℂ_[p])
    (ha : Tendsto (fun v => ‖a v‖ * (dworkWeight p n ρ v).val) cofinite (nhds 0)) :
    DworkSpace p n ρ := ⟨⟨a, ha⟩⟩

@[simp] lemma coeff_mk (w : WeightedC0 p (Fin n → ℕ) (dworkWeight p n ρ)) (v : Fin n → ℕ) :
    (⟨w⟩ : DworkSpace p n ρ).coeff v = w v := rfl

@[simp] lemma toWeighted_mk (w : WeightedC0 p (Fin n → ℕ) (dworkWeight p n ρ)) :
    (⟨w⟩ : DworkSpace p n ρ).toWeighted = w := rfl

@[simp] lemma coeff_ofFun (a : (Fin n → ℕ) → ℂ_[p])
    (ha : Tendsto (fun v => ‖a v‖ * (dworkWeight p n ρ v).val) cofinite (nhds 0)) (v : Fin n → ℕ) :
    (ofFun a ha).coeff v = a v := rfl

@[ext] lemma ext {f g : DworkSpace p n ρ} (h : ∀ v, f.coeff v = g.coeff v) : f = g := by
  cases f; cases g; congr; exact WeightedC0.ext h

lemma tendsto_coeff_zero (f : DworkSpace p n ρ) :
    Tendsto (fun v => ‖f.coeff v‖ * (dworkWeight p n ρ v).val) cofinite (nhds 0) :=
  f.toWeighted.tendsto_zero

lemma mul_coeff_bound (f g : DworkSpace p n ρ) (v : Fin n → ℕ) :
    ‖∑ u ∈ multiIic v, f.coeff u * g.coeff (v - u)‖ * (dworkWeight p n ρ v).val ≤
      ‖f.toWeighted‖ * ‖g.toWeighted‖ :=
  norm_sum_mul_le (dworkWeight p n ρ v).property (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    fun u hu => by
    have huv : u + (v - u) = v := pi_add_tsub (mem_multiIic.mp hu)
    have hw : (dworkWeight p n ρ v).val =
        (dworkWeight p n ρ u).val * (dworkWeight p n ρ (v - u)).val := by
      simpa only [huv] using dworkWeight_add n ρ u (v - u)
    rw [norm_mul, hw]
    calc ‖f.coeff u‖ * ‖g.coeff (v - u)‖ *
            ((dworkWeight p n ρ u).val * (dworkWeight p n ρ (v - u)).val)
        = (‖f.coeff u‖ * (dworkWeight p n ρ u).val) *
            (‖g.coeff (v - u)‖ * (dworkWeight p n ρ (v - u)).val) := by ring
      _ ≤ ‖f.toWeighted‖ * ‖g.toWeighted‖ :=
        mul_le_mul (WeightedC0.term_le_norm f.toWeighted u)
          (WeightedC0.term_le_norm g.toWeighted (v - u))
          (mul_nonneg (norm_nonneg _) (dworkWeight p n ρ _).property.le) (norm_nonneg _)

lemma mul_tendsto_zero (f g : DworkSpace p n ρ) :
    Tendsto (fun v => ‖∑ u ∈ multiIic v, f.coeff u * g.coeff (v - u)‖ * (dworkWeight p n ρ v).val)
      cofinite (nhds 0) := by
  classical
  rw [Metric.tendsto_nhds]; intro ε hε
  set M := max ‖f.toWeighted‖ ‖g.toWeighted‖ + 1
  have hM : 0 < M := by positivity
  have hfin1 := WeightedC0.finite_ge_of_tendsto_zero f.toWeighted (div_pos hε hM)
  have hfin2 := WeightedC0.finite_ge_of_tendsto_zero g.toWeighted (div_pos hε hM)
  set S : Finset (Fin n → ℕ) := (hfin1.toFinset ×ˢ hfin2.toFinset).image fun uv => uv.1 + uv.2
  filter_upwards [S.finite_toSet.compl_mem_cofinite] with v hv
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _)
      (dworkWeight p n ρ v).property.le)]
  have hle : ‖∑ u ∈ multiIic v, f.coeff u * g.coeff (v - u)‖ * (dworkWeight p n ρ v).val ≤
      (ε / M) * max ‖f.toWeighted‖ ‖g.toWeighted‖ :=
    norm_sum_mul_le (dworkWeight p n ρ v).property (by positivity) fun u hu => by
      have huv : u + (v - u) = v := pi_add_tsub (mem_multiIic.mp hu)
      have hw : (dworkWeight p n ρ v).val =
          (dworkWeight p n ρ u).val * (dworkWeight p n ρ (v - u)).val := by
        simpa only [huv] using dworkWeight_add n ρ u (v - u)
      have hnot : u ∉ hfin1.toFinset ∨ v - u ∉ hfin2.toFinset := by
        by_contra hboth; push Not at hboth
        exact hv (Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨(u, v - u), Finset.mem_product.mpr hboth, huv⟩))
      rw [norm_mul, hw]
      rcases hnot with h1 | h2
      · have hf1 : ‖f.coeff u‖ * (dworkWeight p n ρ u).val < ε / M :=
          lt_of_not_ge fun hge => h1 (hfin1.mem_toFinset.mpr hge)
        calc ‖f.coeff u‖ * ‖g.coeff (v - u)‖ *
                ((dworkWeight p n ρ u).val * (dworkWeight p n ρ (v - u)).val)
            = (‖f.coeff u‖ * (dworkWeight p n ρ u).val) *
                (‖g.coeff (v - u)‖ * (dworkWeight p n ρ (v - u)).val) := by ring
          _ ≤ (ε / M) * max ‖f.toWeighted‖ ‖g.toWeighted‖ :=
              mul_le_mul hf1.le
                ((WeightedC0.term_le_norm g.toWeighted (v - u)).trans (le_max_right _ _))
                (mul_nonneg (norm_nonneg _) (dworkWeight p n ρ _).property.le) (div_pos hε hM).le
      · have hg2 : ‖g.coeff (v - u)‖ * (dworkWeight p n ρ (v - u)).val < ε / M :=
          lt_of_not_ge fun hge => h2 (hfin2.mem_toFinset.mpr hge)
        calc ‖f.coeff u‖ * ‖g.coeff (v - u)‖ *
                ((dworkWeight p n ρ u).val * (dworkWeight p n ρ (v - u)).val)
            = (‖g.coeff (v - u)‖ * (dworkWeight p n ρ (v - u)).val) *
                (‖f.coeff u‖ * (dworkWeight p n ρ u).val) := by ring
          _ ≤ (ε / M) * max ‖f.toWeighted‖ ‖g.toWeighted‖ :=
              mul_le_mul hg2.le
                ((WeightedC0.term_le_norm f.toWeighted u).trans (le_max_left _ _))
                (mul_nonneg (norm_nonneg _) (dworkWeight p n ρ _).property.le) (div_pos hε hM).le
  exact hle.trans_lt (by rw [div_mul_eq_mul_div, div_lt_iff₀ hM]
                         nlinarith [le_max_left ‖f.toWeighted‖ ‖g.toWeighted‖,
                           norm_nonneg f.toWeighted])

instance : Zero (DworkSpace p n ρ) := ⟨⟨0⟩⟩

instance : One (DworkSpace p n ρ) := ⟨⟨WeightedC0.single 0 1⟩⟩

instance : Add (DworkSpace p n ρ) := ⟨fun f g => ⟨f.toWeighted + g.toWeighted⟩⟩

instance : Neg (DworkSpace p n ρ) := ⟨fun f => ⟨-f.toWeighted⟩⟩

instance : Sub (DworkSpace p n ρ) := ⟨fun f g => ⟨f.toWeighted - g.toWeighted⟩⟩

instance : Mul (DworkSpace p n ρ) :=
  ⟨fun f g => ofFun (fun v => ∑ u ∈ multiIic v, f.coeff u * g.coeff (v - u))
    (mul_tendsto_zero f g)⟩

@[simp] lemma coeff_zero (v : Fin n → ℕ) : (0 : DworkSpace p n ρ).coeff v = 0 := rfl

@[simp] lemma coeff_one (v : Fin n → ℕ) :
    (1 : DworkSpace p n ρ).coeff v = if v = 0 then 1 else 0 := WeightedC0.single_apply 0 v 1

@[simp] lemma coeff_add (f g : DworkSpace p n ρ) (v : Fin n → ℕ) :
    (f + g).coeff v = f.coeff v + g.coeff v := rfl

@[simp] lemma coeff_neg (f : DworkSpace p n ρ) (v : Fin n → ℕ) :
    (-f).coeff v = -f.coeff v := rfl

@[simp] lemma coeff_sub (f g : DworkSpace p n ρ) (v : Fin n → ℕ) :
    (f - g).coeff v = f.coeff v - g.coeff v := rfl

@[simp] lemma coeff_mul (f g : DworkSpace p n ρ) (v : Fin n → ℕ) :
    (f * g).coeff v = ∑ u ∈ multiIic v, f.coeff u * g.coeff (v - u) := rfl

instance : CommRing (DworkSpace p n ρ) where
  add_assoc _ _ _ := ext fun _ => add_assoc _ _ _
  zero_add _ := ext fun _ => zero_add _
  add_zero _ := ext fun _ => add_zero _
  add_comm _ _ := ext fun _ => add_comm _ _
  sub_eq_add_neg _ _ := ext fun _ => sub_eq_add_neg _ _
  neg_add_cancel _ := ext fun _ => neg_add_cancel _
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc f g h := ext fun v => by
    simp only [coeff_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij' (fun p => ⟨p.2, p.1 - p.2⟩) (fun q => ⟨q.1 + q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, mem_multiIic] at hp ⊢
      exact ⟨hp.2.trans hp.1, fun j => Nat.sub_le_sub_right (hp.1 j) (p.2 j)⟩
    · intro q hq
      simp only [Finset.mem_sigma, mem_multiIic] at hq ⊢
      refine ⟨fun j => ?_, fun j => Nat.le_add_right _ _⟩
      have h1 : q.1 j ≤ v j := hq.1 j
      have h2 : q.2 j ≤ (v - q.1) j := hq.2 j
      simp only [Pi.sub_apply] at h2
      change q.1 j + q.2 j ≤ v j
      omega
    · intro p hp
      simp only [Finset.mem_sigma, mem_multiIic] at hp
      exact Sigma.ext (pi_add_tsub hp.2) (heq_of_eq rfl)
    · intro q _
      exact Sigma.ext rfl (heq_of_eq (pi_add_tsub_left q.1 q.2))
    · intro p hp
      simp only [Finset.mem_sigma, mem_multiIic] at hp
      have hsub : v - p.2 - (p.1 - p.2) = v - p.1 := by
        ext j; have h1 : p.1 j ≤ v j := hp.1 j; have h2 : p.2 j ≤ p.1 j := hp.2 j
        simp only [Pi.sub_apply]; omega
      rw [hsub, mul_assoc]
  one_mul f := ext fun v => by
    rw [coeff_mul, Finset.sum_eq_single 0]
    · simp [pi_sub_zero]
    · intro u _ hu; simp [hu]
    · exact fun hnot => absurd (mem_multiIic.mpr (pi_zero_le v)) hnot
  mul_one f := ext fun v => by
    rw [coeff_mul, Finset.sum_eq_single v]
    · simp [pi_sub_self]
    · intro u hu hne
      have hne0 : v - u ≠ 0 := fun h0 => hne <| funext fun j => by
        have h1 : u j ≤ v j := mem_multiIic.mp hu j
        have h2 : v j - u j = 0 := congr_fun h0 j
        omega
      simp [hne0]
    · exact fun hnot => absurd (mem_multiIic.mpr le_rfl) hnot
  left_distrib f g h := ext fun v => by
    simp only [coeff_mul, coeff_add, mul_add, Finset.sum_add_distrib]
  right_distrib f g h := ext fun v => by
    simp only [coeff_mul, coeff_add, add_mul, Finset.sum_add_distrib]
  zero_mul _ := ext fun _ => by simp
  mul_zero _ := ext fun _ => by simp
  mul_comm f g := ext fun v => by
    simp only [coeff_mul]
    refine Finset.sum_nbij' (fun u => v - u) (fun u => v - u) ?_ ?_ ?_ ?_ ?_
    · intro u _; exact mem_multiIic.mpr fun j => Nat.sub_le (v j) (u j)
    · intro u _; exact mem_multiIic.mpr fun j => Nat.sub_le (v j) (u j)
    · intro u hu; exact pi_tsub_tsub (mem_multiIic.mp hu)
    · intro u hu; exact pi_tsub_tsub (mem_multiIic.mp hu)
    · intro u hu; rw [pi_tsub_tsub (mem_multiIic.mp hu), mul_comm]

instance : NormedCommRing (DworkSpace p n ρ) where
  norm f := ‖f.toWeighted‖
  dist f g := dist f.toWeighted g.toWeighted
  dist_self f := dist_self f.toWeighted
  dist_comm f g := dist_comm f.toWeighted g.toWeighted
  dist_triangle f g h := dist_triangle f.toWeighted g.toWeighted h.toWeighted
  eq_of_dist_eq_zero h := ext fun v => congr_arg (fun w => w v) (eq_of_dist_eq_zero h)
  dist_eq f g := dist_eq_norm_neg_add f.toWeighted g.toWeighted
  norm_mul_le f g := (WeightedC0.norm_le_iff (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    fun v => mul_coeff_bound f g v

@[simp] lemma norm_toWeighted (f : DworkSpace p n ρ) : ‖f.toWeighted‖ = ‖f‖ := rfl

lemma norm_le_iff {f : DworkSpace p n ρ} {C : ℝ} (hC : 0 ≤ C) :
    ‖f‖ ≤ C ↔ ∀ v : Fin n → ℕ, ‖f.coeff v‖ * (dworkWeight p n ρ v).val ≤ C :=
  WeightedC0.norm_le_iff hC

lemma term_le_norm (f : DworkSpace p n ρ) (v : Fin n → ℕ) :
    ‖f.coeff v‖ * (dworkWeight p n ρ v).val ≤ ‖f‖ :=
  WeightedC0.term_le_norm f.toWeighted v

lemma norm_add_le_max (f g : DworkSpace p n ρ) : ‖f + g‖ ≤ max ‖f‖ ‖g‖ :=
  WeightedC0.norm_add_le_max f.toWeighted g.toWeighted

lemma exists_eq_norm {f : DworkSpace p n ρ} (hf : f ≠ 0) :
    ∃ v : Fin n → ℕ, ‖f.coeff v‖ * (dworkWeight p n ρ v).val = ‖f‖ :=
  WeightedC0.exists_eq_norm (f := f.toWeighted) fun h =>
    hf (ext fun v => by change f.toWeighted v = (0 : WeightedC0 _ _ _) v; rw [h])

instance : IsUltrametricDist (DworkSpace p n ρ) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm norm_add_le_max

instance : NormOneClass (DworkSpace p n ρ) where
  norm_one := by
    change ‖WeightedC0.single (p := p) (w := dworkWeight p n ρ) (0 : Fin n → ℕ) 1‖ = 1
    simp [WeightedC0.norm_single]

instance : SMul ℂ_[p] (DworkSpace p n ρ) := ⟨fun c f => ⟨c • f.toWeighted⟩⟩

@[simp] lemma coeff_smul (c : ℂ_[p]) (f : DworkSpace p n ρ) (v : Fin n → ℕ) :
    (c • f).coeff v = c * f.coeff v := rfl

@[simp] lemma coeff_sum {α : Type*} (s : Finset α) (f : α → DworkSpace p n ρ) (v : Fin n → ℕ) :
    (∑ a ∈ s, f a).coeff v = ∑ a ∈ s, (f a).coeff v := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

instance : Module ℂ_[p] (DworkSpace p n ρ) where
  one_smul _ := ext fun _ => one_mul _
  mul_smul _ _ _ := ext fun _ => mul_assoc _ _ _
  smul_zero _ := ext fun _ => mul_zero _
  smul_add _ _ _ := ext fun _ => mul_add _ _ _
  add_smul _ _ _ := ext fun _ => add_mul _ _ _
  zero_smul _ := ext fun _ => zero_mul _

instance : Algebra ℂ_[p] (DworkSpace p n ρ) where
  algebraMap :=
    { toFun := fun c => ⟨WeightedC0.single 0 c⟩
      map_one' := rfl
      map_mul' := fun a b => ext fun v => by
        rw [coeff_mul, Finset.sum_eq_single 0]
        · by_cases hv : v = 0
          · subst hv; simp [pi_sub_zero]
          · simp [pi_sub_zero, hv]
        · intro u _ hu; simp [hu]
        · exact fun hnot => absurd (mem_multiIic.mpr (pi_zero_le v)) hnot
      map_zero' := ext fun _ => by
        simp only [coeff_mk, coeff_zero, WeightedC0.single_zero, WeightedC0.zero_apply]
      map_add' := fun a b => ext fun v => by
        by_cases hv : v = 0
        · subst hv; simp
        · simp [hv] }
  commutes' _ _ := mul_comm _ _
  smul_def' c f := ext fun v => by
    simp only [coeff_smul, coeff_mul, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [Finset.sum_eq_single 0]
    · simp [pi_sub_zero]
    · intro u _ hu; simp [hu]
    · exact fun hnot => absurd (mem_multiIic.mpr (pi_zero_le v)) hnot

@[simp] lemma coeff_algebraMap (c : ℂ_[p]) (v : Fin n → ℕ) :
    (algebraMap ℂ_[p] (DworkSpace p n ρ) c).coeff v = if v = 0 then c else 0 :=
  WeightedC0.single_apply 0 v c

instance : NormedAlgebra ℂ_[p] (DworkSpace p n ρ) where
  norm_smul_le c f := norm_smul_le c f.toWeighted

/-- Isometric equivalence `DworkSpace p n ρ ≃ᵢ WeightedC0 p (Fin n → ℕ) (dworkWeight p n ρ)`. -/
def toWeightedIsometry :
    DworkSpace p n ρ ≃ᵢ WeightedC0 p (Fin n → ℕ) (dworkWeight p n ρ) where
  toFun f := f.toWeighted
  invFun w := ⟨w⟩
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun _ _ => rfl

/-- Continuous linear isometric equivalence to `WeightedC0 p (Fin n → ℕ) (dworkWeight p n ρ)`. -/
def toWeightedCLM :
    DworkSpace p n ρ ≃L[ℂ_[p]] WeightedC0 p (Fin n → ℕ) (dworkWeight p n ρ) where
  toFun f := f.toWeighted
  invFun w := ⟨w⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := toWeightedIsometry.continuous
  continuous_invFun := toWeightedIsometry.symm.continuous

instance : CompleteSpace (DworkSpace p n ρ) :=
  toWeightedIsometry.completeSpace_iff.mpr inferInstance

/-- Continuous coordinate evaluation `f ↦ f.coeff v`. -/
def coordCLM (v : Fin n → ℕ) : DworkSpace p n ρ →L[ℂ_[p]] ℂ_[p] :=
  (WeightedC0.coordCLM v).comp toWeightedCLM.toContinuousLinearMap

@[simp] lemma coordCLM_apply (v : Fin n → ℕ) (f : DworkSpace p n ρ) :
    coordCLM v f = f.coeff v := rfl

/-- Construct a continuous linear operator on `DworkSpace p n ρ` from monomial images
satisfying `‖T v‖ ≤ C * (dworkWeight p n ρ v).1`. -/
def mkCLM {ρ' : ℝ} (T : (Fin n → ℕ) → DworkSpace p n ρ') (C : ℝ) (hC : 0 ≤ C)
    (hT : ∀ v, ‖T v‖ ≤ C * (dworkWeight p n ρ v).val) :
    DworkSpace p n ρ →L[ℂ_[p]] DworkSpace p n ρ' :=
  (toWeightedCLM.symm.toContinuousLinearMap.comp
    (WeightedC0.mkCLM (fun v => (T v).toWeighted) C hC hT)).comp
    toWeightedCLM.toContinuousLinearMap

/-! ### Monomials, Coordinates `var`, Diagonal Element `tElem`, and `ofTateDisk` -/

/-- Monomial `c * x^v` in `DworkSpace p n ρ`. -/
def monomial (v : Fin n → ℕ) (c : ℂ_[p]) : DworkSpace p n ρ := ⟨WeightedC0.single v c⟩

lemma coeff_monomial (v w : Fin n → ℕ) (c : ℂ_[p]) :
    (monomial v c : DworkSpace p n ρ).coeff w = if w = v then c else 0 :=
  WeightedC0.single_apply v w c

@[simp] lemma coeff_monomial_same (v : Fin n → ℕ) (c : ℂ_[p]) :
    (monomial v c : DworkSpace p n ρ).coeff v = c := WeightedC0.single_apply_same v c

@[simp] lemma coeff_monomial_ne {v w : Fin n → ℕ} (h : w ≠ v) (c : ℂ_[p]) :
    (monomial v c : DworkSpace p n ρ).coeff w = 0 := WeightedC0.single_apply_ne h c

@[simp] lemma monomial_zero (v : Fin n → ℕ) : (monomial v 0 : DworkSpace p n ρ) = 0 :=
  ext fun w => by simp [coeff_monomial]

@[simp] lemma monomial_smul (v : Fin n → ℕ) (a b : ℂ_[p]) :
    (monomial v (a * b) : DworkSpace p n ρ) = a • monomial v b :=
  ext fun w => by by_cases h : w = v <;> simp [h]

lemma norm_monomial (v : Fin n → ℕ) (c : ℂ_[p]) :
    ‖(monomial v c : DworkSpace p n ρ)‖ = ‖c‖ * (dworkWeight p n ρ v).val :=
  WeightedC0.norm_single v c

lemma monomial_mul_monomial (u v : Fin n → ℕ) (a b : ℂ_[p]) :
    (monomial u a : DworkSpace p n ρ) * monomial v b = monomial (u + v) (a * b) := ext fun w => by
  rw [coeff_mul, coeff_monomial]
  by_cases hle : u ≤ w
  · rw [Finset.sum_eq_single u]
    · simp only [coeff_monomial_same, coeff_monomial]
      by_cases hw : w = u + v
      · subst hw; simp [pi_add_tsub_left]
      · have hne : w - u ≠ v := fun heq => hw (by rw [← heq, pi_add_tsub hle])
        simp [hw, hne]
    · intro x _ hx; simp [coeff_monomial_ne hx]
    · exact fun hnot => absurd (mem_multiIic.mpr hle) hnot
  · have hne : w ≠ u + v := fun heq => hle (heq ▸ le_self_add)
    rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
    exact Finset.sum_eq_zero fun x hx => by
      have hxu : x ≠ u := fun h => hle (h ▸ mem_multiIic.mp hx)
      simp [coeff_monomial_ne hxu]

lemma hasSum_monomial (f : DworkSpace p n ρ) :
    HasSum (fun v => monomial v (f.coeff v)) f :=
  (WeightedC0.hasSum_single f.toWeighted).map toWeightedCLM.symm.toLinearMap.toAddMonoidHom
    toWeightedCLM.symm.continuous

@[simp] lemma mkCLM_monomial {ρ' : ℝ} (T : (Fin n → ℕ) → DworkSpace p n ρ') (C : ℝ) (hC : 0 ≤ C)
    (hT : ∀ v, ‖T v‖ ≤ C * (dworkWeight p n ρ v).val) (v : Fin n → ℕ) (c : ℂ_[p]) :
    mkCLM T C hC hT (monomial v c) = c • T v := by
  change toWeightedCLM.symm (WeightedC0.mkCLM (fun u => (T u).toWeighted) C hC hT
    (WeightedC0.single v c)) = c • T v
  rw [WeightedC0.mkCLM_single]; rfl

lemma norm_mkCLM_le {ρ' : ℝ} (T : (Fin n → ℕ) → DworkSpace p n ρ') (C : ℝ) (hC : 0 ≤ C)
    (hT : ∀ v, ‖T v‖ ≤ C * (dworkWeight p n ρ v).val) :
    ‖mkCLM T C hC hT‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC fun f => by
    change ‖WeightedC0.mkCLM (fun u => (T u).toWeighted) C hC hT f.toWeighted‖ ≤ C * ‖f.toWeighted‖
    exact ((WeightedC0.mkCLM _ C hC hT).le_opNorm f.toWeighted).trans
      (mul_le_mul_of_nonneg_right (WeightedC0.norm_mkCLM_le _ C hC hT) (norm_nonneg _))

lemma clm_eq_of_monomial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ_[p] E]
    {L₁ L₂ : DworkSpace p n ρ →L[ℂ_[p]] E}
    (h : ∀ v : Fin n → ℕ, L₁ (monomial v 1) = L₂ (monomial v 1)) : L₁ = L₂ := by
  ext f
  have h1 : HasSum (fun v => L₁ (monomial v (f.coeff v))) (L₁ f) :=
    (hasSum_monomial f).map L₁.toLinearMap.toAddMonoidHom L₁.continuous
  have h2 : HasSum (fun v => L₂ (monomial v (f.coeff v))) (L₂ f) :=
    (hasSum_monomial f).map L₂.toLinearMap.toAddMonoidHom L₂.continuous
  have heq : (fun v => L₁ (monomial v (f.coeff v))) = fun v => L₂ (monomial v (f.coeff v)) := by
    ext v
    rw [show monomial v (f.coeff v) = f.coeff v • monomial v 1 by
      rw [← monomial_smul, mul_one], map_smul, map_smul, h v]
  rw [heq] at h1
  exact h1.unique h2

/-- Coordinate variable `x_j` in `DworkSpace p n ρ`. -/
def var (j : Fin n) : DworkSpace p n ρ := monomial (Pi.single j 1) 1

lemma norm_var (j : Fin n) : ‖(var j : DworkSpace p n ρ)‖ = (p : ℝ) ^ ρ := by
  rw [var, norm_monomial, norm_one, one_mul, dworkWeight_single, Nat.cast_one, mul_one]

lemma var_pow (j : Fin n) (k : ℕ) :
    (var j : DworkSpace p n ρ) ^ k = monomial (Pi.single j k) 1 := by
  induction k with
  | zero =>
    rw [pow_zero]; ext v
    simp only [coeff_one, coeff_monomial, Pi.single_zero]
  | succ k ih =>
    rw [pow_succ, ih, var, monomial_mul_monomial, mul_one, ← Pi.single_add]

lemma norm_var_pow (j : Fin n) (k : ℕ) :
    ‖(var j : DworkSpace p n ρ) ^ k‖ = (p : ℝ) ^ (ρ * (k : ℝ)) := by
  rw [var_pow, norm_monomial, norm_one, one_mul, dworkWeight_single]

/-- Diagonal monomial `t = ∏ j, x_j` in `DworkSpace p n ρ`. -/
def tElem : DworkSpace p n ρ := monomial (fun _ => 1) 1

lemma tElem_eq_prod_var : (tElem : DworkSpace p n ρ) = ∏ j : Fin n, var j := by
  have hsub : ∀ s : Finset (Fin n),
      ∏ j ∈ s, (var j : DworkSpace p n ρ) = monomial (fun j => if j ∈ s then 1 else 0) 1 := by
    classical
    intro s; induction s using Finset.induction with
    | empty =>
      simp only [Finset.prod_empty, Finset.notMem_empty, ite_false]
      ext v; simp [coeff_one, coeff_monomial]; rfl
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, var, monomial_mul_monomial, mul_one]
      congr 1; ext j
      simp only [Pi.add_apply, Finset.mem_insert]
      by_cases hja : j = a
      · subst hja; simp [ha]
      · simp [hja]
  simpa [tElem] using (hsub Finset.univ).symm

lemma tElem_pow (k : ℕ) : (tElem : DworkSpace p n ρ) ^ k = monomial (fun _ => k) 1 := by
  induction k with
  | zero =>
    rw [pow_zero]; ext v; simp [coeff_one, coeff_monomial]; rfl
  | succ k ih =>
    rw [pow_succ, ih, tElem, monomial_mul_monomial, mul_one]; congr 1

lemma norm_tElem : ‖(tElem : DworkSpace p n ρ)‖ = (dworkRadius p n ρ).val := by
  rw [tElem, norm_monomial, norm_one, one_mul, dworkWeight_const]; simp

/-- Isometric `ℂ_[p]`-algebra embedding `TateDisk p (dworkRadius p n ρ) →ₐ[ℂ_[p]] DworkSpace p n ρ`
sending `T ↦ tElem = ∏ j, x_j` (for `n ≥ 1`). -/
def ofTateDisk [NeZero n] : TateDisk p (dworkRadius p n ρ) →ₐ[ℂ_[p]] DworkSpace p n ρ where
  toFun a := ofFun (fun v => if ∀ j, v j = v 0 then a.coeff (v 0) else 0) <| by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (TateDisk.tendsto_coeff_zero a)) ε hε
    set S : Finset (Fin n → ℕ) := (Finset.range N).image fun k _ => k
    filter_upwards [S.finite_toSet.compl_mem_cofinite] with v hv
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (dworkWeight p n ρ v).property.le)]
    split_ifs with hconst
    · have hv_eq : v = fun _ => v 0 := funext hconst
      have hge : N ≤ v 0 := by
        by_contra hlt
        exact hv (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨v 0, Finset.mem_range.mpr (by omega),
          hv_eq.symm⟩))
      have hval := hN (v 0) hge
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _)
        (pow_nonneg (dworkRadius p n ρ).property.le _))] at hval
      rwa [hv_eq, dworkWeight_const, PosReal.pow_val]
    · simpa using hε
  map_one' := ext fun v => by
    simp only [coeff_ofFun, coeff_one, TateDisk.coeff_one]
    by_cases hv : v = 0
    · subst hv; simp
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hv)]
      split_ifs with hc h0
      · exact absurd (funext fun j => by rw [hc j, h0]; rfl) hv
      · rfl
      · rfl
  map_mul' a b := ext fun v => by
    simp only [coeff_ofFun, coeff_mul, TateDisk.coeff_mul]
    split_ifs with hc
    · have hv_eq : v = fun _ => v 0 := funext hc
      symm
      rw [← Finset.sum_filter_of_ne (p := fun u : Fin n → ℕ => ∀ j, u j = u 0)]
      · refine Finset.sum_nbij' (fun u => (u 0, v 0 - u 0)) (fun kl => fun _ => kl.1) ?_ ?_ ?_ ?_ ?_
        · intro u hu
          simp only [Finset.mem_filter, mem_multiIic] at hu
          exact Finset.mem_antidiagonal.mpr (Nat.add_sub_of_le (hu.1 0))
        · intro kl hkl
          have hsum := Finset.mem_antidiagonal.mp hkl
          simp only [Finset.mem_filter, mem_multiIic]
          exact ⟨fun j => by rw [hv_eq]; change kl.1 ≤ v 0; omega, fun _ => trivial⟩
        · intro u hu
          simp only [Finset.mem_filter] at hu
          exact funext fun j => (hu.2 j).symm
        · intro kl hkl
          have hsum := Finset.mem_antidiagonal.mp hkl
          exact Prod.ext rfl (by dsimp only; omega)
        · intro u hu
          simp only [Finset.mem_filter, mem_multiIic] at hu
          have h1 : ∀ j, u j = u 0 := hu.2
          have h2 : ∀ j, (v - u) j = (v - u) 0 := fun j => by
            simp only [Pi.sub_apply, hc j, h1 j]
          simp [h1, h2]
      · intro u _ hne; by_contra hnc; exact hne (by simp [hnc])
    · symm; refine Finset.sum_eq_zero fun u hu => ?_
      split_ifs with h1 h2
      · exfalso; apply hc; intro j
        have hle := mem_multiIic.mp hu
        have h1j := h1 j; have h2j := h2 j
        have hvj : v j = u j + (v - u) j := (Nat.add_sub_of_le (hle j)).symm
        have hv0 : v 0 = u 0 + (v - u) 0 := (Nat.add_sub_of_le (hle 0)).symm
        omega
      · simp
      · simp
      · simp
  map_zero' := ext fun _ => by simp
  map_add' _ _ := ext fun _ => by
    simp only [coeff_ofFun, coeff_add, TateDisk.coeff_add]; split_ifs <;> simp
  commutes' c := ext fun v => by
    simp only [coeff_ofFun, coeff_algebraMap, TateDisk.coeff_algebraMap]
    by_cases hv : v = 0
    · subst hv; simp
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hv)]
      split_ifs with hc h0
      · exact absurd (funext fun j => by rw [hc j, h0]; rfl) hv
      · rfl
      · rfl

@[simp] lemma coeff_ofTateDisk [NeZero n] (a : TateDisk p (dworkRadius p n ρ)) (v : Fin n → ℕ) :
    (ofTateDisk a : DworkSpace p n ρ).coeff v = if ∀ j, v j = v 0 then a.coeff (v 0) else 0 := rfl

lemma coeff_ofTateDisk_const [NeZero n] (a : TateDisk p (dworkRadius p n ρ)) (k : ℕ) :
    (ofTateDisk a : DworkSpace p n ρ).coeff (fun _ => k) = a.coeff k := by simp

lemma norm_ofTateDisk [NeZero n] (a : TateDisk p (dworkRadius p n ρ)) :
    ‖(ofTateDisk a : DworkSpace p n ρ)‖ = ‖a‖ :=
  le_antisymm ((norm_le_iff (norm_nonneg a)).mpr fun v => by
    simp only [coeff_ofTateDisk]; split_ifs with hc
    · have hv : v = fun _ => v 0 := funext hc
      rw [hv, dworkWeight_const, PosReal.pow_val]; exact TateDisk.term_le_norm a (v 0)
    · simp [norm_nonneg a])
    ((TateDisk.norm_le_iff (norm_nonneg _)).mpr fun k => by
      simpa [dworkWeight_const] using term_le_norm (ofTateDisk a : DworkSpace p n ρ) (fun _ => k))

lemma ofTateDisk_injective [NeZero n] :
    Function.Injective (ofTateDisk (p := p) (n := n) (ρ := ρ)) := fun _ _ h =>
  TateDisk.ext fun k => by
    have := congr_arg (fun f : DworkSpace p n ρ => f.coeff (fun _ => k)) h
    simpa using this

@[simp] lemma ofTateDisk_T [NeZero n] :
    (ofTateDisk (TateDisk.T : TateDisk p (dworkRadius p n ρ)) : DworkSpace p n ρ) = tElem := by
  ext v; simp only [coeff_ofTateDisk, TateDisk.coeff_T, tElem, coeff_monomial]
  by_cases hv : v = fun _ => 1
  · subst hv; simp
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hv)]
    split_ifs with hc h1
    · exact absurd (funext fun j => by rw [hc j, h1]) hv
    · rfl
    · rfl

/-! ### Restriction, Evaluation, and Left Multiplication -/

/-- Restriction homomorphism `DworkSpace p n ρ₂ →ₐ[ℂ_[p]] DworkSpace p n ρ₁` for `ρ₁ ≤ ρ₂`. -/
def restrict {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) : DworkSpace p n ρ₂ →ₐ[ℂ_[p]] DworkSpace p n ρ₁ where
  toFun f := ofFun f.coeff <|
    squeeze_zero (f := fun v => ‖f.coeff v‖ * (dworkWeight p n ρ₁ v).val)
      (g := fun v => ‖f.coeff v‖ * (dworkWeight p n ρ₂ v).val)
      (fun v => mul_nonneg (norm_nonneg _) (dworkWeight p n ρ₁ v).property.le)
      (fun v => mul_le_mul_of_nonneg_left (dworkWeight_mono h v) (norm_nonneg _))
      (tendsto_coeff_zero f)
  map_one' := ext fun v => by simp [coeff_one]
  map_mul' _ _ := ext fun _ => rfl
  map_zero' := ext fun _ => rfl
  map_add' _ _ := ext fun _ => rfl
  commutes' _ := ext fun v => by simp [coeff_algebraMap]

@[simp] lemma coeff_restrict {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) (f : DworkSpace p n ρ₂) (v : Fin n → ℕ) :
    (restrict h f).coeff v = f.coeff v := rfl

lemma restrict_injective {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) :
    Function.Injective (restrict (p := p) (n := n) h) :=
  fun _ _ heq => ext fun v => congr_arg (fun g => g.coeff v) heq

lemma norm_restrict_le {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) (f : DworkSpace p n ρ₂) :
    ‖restrict h f‖ ≤ ‖f‖ :=
  (norm_le_iff (norm_nonneg f)).mpr fun v =>
    (mul_le_mul_of_nonneg_left (dworkWeight_mono h v) (norm_nonneg _)).trans (term_le_norm f v)

/-- Restriction as a continuous `ℂ_[p]`-linear map of norm `≤ 1`. -/
def restrictCLM {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) : DworkSpace p n ρ₂ →L[ℂ_[p]] DworkSpace p n ρ₁ :=
  LinearMap.mkContinuous (restrict h).toLinearMap 1 fun f => by
    rw [one_mul]; exact norm_restrict_le h f

@[simp] lemma restrictCLM_apply {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) (f : DworkSpace p n ρ₂) :
    restrictCLM h f = restrict h f := rfl

@[simp] lemma restrict_monomial {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) (v : Fin n → ℕ) (c : ℂ_[p]) :
    restrict h (monomial v c : DworkSpace p n ρ₂) = monomial v c :=
  ext fun w => by simp [coeff_monomial]

@[simp] lemma restrict_var {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) (j : Fin n) :
    restrict h (var j : DworkSpace p n ρ₂) = var j := restrict_monomial h _ 1

@[simp] lemma restrict_tElem {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) :
    restrict h (tElem : DworkSpace p n ρ₂) = tElem := restrict_monomial h _ 1

lemma restrict_ofTateDisk [NeZero n] {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂)
    (a : TateDisk p (dworkRadius p n ρ₂)) :
    restrict h (ofTateDisk a : DworkSpace p n ρ₂) =
      ofTateDisk (TateDisk.restrict (dworkRadius_mono h) a) :=
  ext fun v => by simp [coeff_ofTateDisk]

private lemma norm_prod_pow_le (x : Fin n → ℂ_[p]) (hx : ∀ j, ‖x j‖ ≤ (p : ℝ) ^ ρ)
    (v : Fin n → ℕ) : ‖∏ j : Fin n, x j ^ v j‖ ≤ (dworkWeight p n ρ v).val := by
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  rw [norm_prod, dworkWeight_val, Finset.mul_sum, Real.rpow_sum_of_pos hp]
  refine Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => ?_
  rw [norm_pow, Real.rpow_mul hp.le, Real.rpow_natCast]
  exact pow_le_pow_left₀ (norm_nonneg _) (hx j) (v j)

lemma summable_eval (x : Fin n → ℂ_[p]) (hx : ∀ j, ‖x j‖ ≤ (p : ℝ) ^ ρ) (f : DworkSpace p n ρ) :
    Summable (fun v : Fin n → ℕ => f.coeff v * ∏ j : Fin n, x j ^ v j) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (f := fun v => ‖f.coeff v * ∏ j : Fin n, x j ^ v j‖)
    (g := fun v => ‖f.coeff v‖ * (dworkWeight p n ρ v).val)
    (fun _ => norm_nonneg _)
    (fun v => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_prod_pow_le x hx v) (norm_nonneg _))
    (tendsto_coeff_zero f)

/-- Evaluation `f ↦ f(x)` on the polydisk `∀ j, ‖x j‖ ≤ p ^ ρ`. -/
def eval (x : Fin n → ℂ_[p]) (hx : ∀ j, ‖x j‖ ≤ (p : ℝ) ^ ρ) :
    DworkSpace p n ρ →ₐ[ℂ_[p]] ℂ_[p] where
  toFun f := ∑' v : Fin n → ℕ, f.coeff v * ∏ j : Fin n, x j ^ v j
  map_one' := by
    rw [tsum_eq_single (0 : Fin n → ℕ)]
    · simp
    · intro v hv; simp [hv]
  map_mul' f g := by
    have hf := summable_eval x hx f; have hg := summable_eval x hx g
    have hprod := summable_prod_mul hf hg (M := max ‖f‖ ‖g‖) (le_max_of_le_left (norm_nonneg f))
      (fun v => by
        rw [norm_mul]
        exact ((mul_le_mul_of_nonneg_left (norm_prod_pow_le x hx v) (norm_nonneg _)).trans
          (term_le_norm f v)).trans (le_max_left _ _))
      (fun v => by
        rw [norm_mul]
        exact ((mul_le_mul_of_nonneg_left (norm_prod_pow_le x hx v) (norm_nonneg _)).trans
          (term_le_norm g v)).trans (le_max_right _ _))
    let e : (Σ v : Fin n → ℕ, { u // u ∈ multiIic v }) ≃ (Fin n → ℕ) × (Fin n → ℕ) :=
      ⟨fun p => (p.2.val, p.1 - p.2.val),
       fun uv => ⟨uv.1 + uv.2, ⟨uv.1, mem_multiIic.mpr le_self_add⟩⟩,
       fun ⟨v, ⟨u, hu⟩⟩ => by
         have hv : u + (v - u) = v := pi_add_tsub (mem_multiIic.mp hu)
         exact Sigma.ext hv ((Subtype.heq_iff_coe_eq (fun _ => by dsimp only; rw [hv])).mpr rfl),
       fun ⟨u, w⟩ => Prod.ext rfl (pi_add_tsub_left u w)⟩
    have hpe := (e.summable_iff).mpr hprod
    calc ∑' v : Fin n → ℕ, (∑ u ∈ multiIic v, f.coeff u * g.coeff (v - u)) *
            ∏ j : Fin n, x j ^ v j
        = ∑' v : Fin n → ℕ, ∑' u : { u // u ∈ multiIic v },
            (f.coeff u.val * ∏ j, x j ^ u.val j) *
            (g.coeff (v - u.val) * ∏ j, x j ^ (v - u.val) j) := by
            congr 1; ext v
            rw [tsum_fintype, Finset.sum_mul, ← Finset.sum_coe_sort (multiIic v)]
            refine Finset.sum_congr rfl fun u _ => ?_
            have huv : u.val + (v - u.val) = v := pi_add_tsub (mem_multiIic.mp u.property)
            have hpow : (∏ j : Fin n, x j ^ v j) =
                (∏ j : Fin n, x j ^ u.val j) * (∏ j : Fin n, x j ^ (v - u.val) j) := by
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun j _ => ?_
              rw [← pow_add, ← Pi.add_apply, huv]
            rw [hpow]; ring
      _ = ∑' q : Σ v : Fin n → ℕ, { u // u ∈ multiIic v },
            (fun uv : (Fin n → ℕ) × (Fin n → ℕ) =>
              (f.coeff uv.1 * ∏ j, x j ^ uv.1 j) * (g.coeff uv.2 * ∏ j, x j ^ uv.2 j)) (e q) :=
            (hpe.tsum_sigma' (fun _ => Summable.of_finite)).symm
      _ = ∑' uv : (Fin n → ℕ) × (Fin n → ℕ),
            (f.coeff uv.1 * ∏ j, x j ^ uv.1 j) * (g.coeff uv.2 * ∏ j, x j ^ uv.2 j) :=
            e.tsum_eq (fun uv : (Fin n → ℕ) × (Fin n → ℕ) =>
              (f.coeff uv.1 * ∏ j, x j ^ uv.1 j) * (g.coeff uv.2 * ∏ j, x j ^ uv.2 j))
      _ = (∑' u, f.coeff u * ∏ j, x j ^ u j) * (∑' w, g.coeff w * ∏ j, x j ^ w j) :=
            (hf.hasSum.mul hg.hasSum hprod).tsum_eq
  map_zero' := by simp
  map_add' f g := by
    simp only [coeff_add, add_mul]
    exact (summable_eval x hx f).tsum_add (summable_eval x hx g)
  commutes' c := by
    rw [tsum_eq_single (0 : Fin n → ℕ)]
    · simp
    · intro v hv; simp [hv]

lemma norm_eval_le (x : Fin n → ℂ_[p]) (hx : ∀ j, ‖x j‖ ≤ (p : ℝ) ^ ρ) (f : DworkSpace p n ρ) :
    ‖eval x hx f‖ ≤ ‖f‖ :=
  IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg f) fun v => by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (norm_prod_pow_le x hx v) (norm_nonneg _)).trans
      (term_le_norm f v)

/-- Evaluation at `x` as a continuous `ℂ_[p]`-linear map of norm `≤ 1`. -/
def evalCLM (x : Fin n → ℂ_[p]) (hx : ∀ j, ‖x j‖ ≤ (p : ℝ) ^ ρ) :
    DworkSpace p n ρ →L[ℂ_[p]] ℂ_[p] :=
  LinearMap.mkContinuous (eval x hx).toLinearMap 1 fun f => by
    rw [one_mul]; exact norm_eval_le x hx f

@[simp] lemma evalCLM_apply (x : Fin n → ℂ_[p]) (hx : ∀ j, ‖x j‖ ≤ (p : ℝ) ^ ρ)
    (f : DworkSpace p n ρ) : evalCLM x hx f = eval x hx f := rfl

@[simp] lemma eval_monomial (x : Fin n → ℂ_[p]) (hx : ∀ j, ‖x j‖ ≤ (p : ℝ) ^ ρ)
    (v : Fin n → ℕ) (c : ℂ_[p]) :
    eval x hx (monomial v c) = c * ∏ j : Fin n, x j ^ v j := by
  change ∑' w : Fin n → ℕ, (monomial v c).coeff w * ∏ j, x j ^ w j = _
  rw [tsum_eq_single v]
  · simp
  · intro w hw; simp [coeff_monomial_ne hw]

@[simp] lemma eval_var (x : Fin n → ℂ_[p]) (hx : ∀ j, ‖x j‖ ≤ (p : ℝ) ^ ρ) (j : Fin n) :
    eval x hx (var j : DworkSpace p n ρ) = x j := by
  rw [var, eval_monomial, one_mul, Finset.prod_eq_single j]
  · simp
  · intro i _ hij; simp [Pi.single_eq_of_ne hij]
  · exact fun hnot => absurd (Finset.mem_univ j) hnot

lemma eval_ofTateDisk [NeZero n] (x : Fin n → ℂ_[p]) (hx : ∀ j, ‖x j‖ ≤ (p : ℝ) ^ ρ)
    (a : TateDisk p (dworkRadius p n ρ)) :
    eval x hx (ofTateDisk a) =
      TateDisk.eval (∏ j : Fin n, x j) (by
        have h := norm_prod_pow_le x hx (fun _ => 1)
        simpa [dworkWeight_const] using h) a := by
  change ∑' v : Fin n → ℕ, (ofTateDisk a).coeff v * ∏ j, x j ^ v j =
    ∑' k : ℕ, a.coeff k * (∏ j, x j) ^ k
  have hinj : Function.Injective (fun k : ℕ => (fun _ : Fin n => k)) := fun k₁ k₂ h =>
    congr_fun h 0
  rw [← hinj.tsum_eq (f := fun v : Fin n → ℕ => (ofTateDisk a).coeff v * ∏ j, x j ^ v j)]
  · congr 1; ext k; simp [Finset.prod_pow]
  · intro v hv
    by_cases hc : ∀ j, v j = v 0
    · exact ⟨v 0, funext fun j => (hc j).symm⟩
    · simp [coeff_ofTateDisk, hc] at hv

/-- Left multiplication by `g` as a continuous `ℂ_[p]`-linear operator on `DworkSpace p n ρ`. -/
def mulLeftCLM (g : DworkSpace p n ρ) : DworkSpace p n ρ →L[ℂ_[p]] DworkSpace p n ρ :=
  LinearMap.mkContinuous
    { toFun := fun f => g * f
      map_add' := fun _ _ => mul_add g _ _
      map_smul' := fun c f => by simp }
    ‖g‖ fun f => norm_mul_le g f

@[simp] lemma mulLeftCLM_apply (g f : DworkSpace p n ρ) : mulLeftCLM g f = g * f := rfl

lemma norm_mulLeftCLM_le (g : DworkSpace p n ρ) : ‖mulLeftCLM g‖ ≤ ‖g‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg g) _

lemma mulLeftCLM_comp (g₁ g₂ : DworkSpace p n ρ) :
    (mulLeftCLM g₁).comp (mulLeftCLM g₂) = mulLeftCLM (g₁ * g₂) := by
  ext f; simp [mul_assoc]

/-! ### Euler Derivations, Dwork Series `η(x_j)`, and Twisted Operators -/

/-- Euler derivation `x_j ∂/∂x_j` on `DworkSpace p n ρ`, multiplying coefficient `v` by `v j`. -/
def eulerOp (j : Fin n) : DworkSpace p n ρ →L[ℂ_[p]] DworkSpace p n ρ :=
  (toWeightedCLM.symm.toContinuousLinearMap.comp
    (WeightedC0.diagCLM (fun v : Fin n → ℕ => (v j : ℂ_[p])) 1 zero_le_one
      (fun v => IsUltrametricDist.norm_natCast_le_one ℂ_[p] (v j)))).comp
    toWeightedCLM.toContinuousLinearMap

@[simp] lemma coeff_eulerOp (j : Fin n) (f : DworkSpace p n ρ) (v : Fin n → ℕ) :
    (eulerOp j f).coeff v = (v j : ℂ_[p]) * f.coeff v := rfl

lemma norm_eulerOp_le (j : Fin n) : ‖(eulerOp j : DworkSpace p n ρ →L[ℂ_[p]] _)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    rw [one_mul]; refine (norm_le_iff (norm_nonneg f)).mpr fun v => ?_
    rw [coeff_eulerOp, norm_mul, mul_assoc]
    exact (mul_le_mul (IsUltrametricDist.norm_natCast_le_one ℂ_[p] (v j)) (term_le_norm f v)
      (mul_nonneg (norm_nonneg _) (dworkWeight p n ρ v).property.le) zero_le_one).trans_eq
          (one_mul _)

@[simp] lemma eulerOp_monomial (j : Fin n) (v : Fin n → ℕ) (c : ℂ_[p]) :
    eulerOp j (monomial v c : DworkSpace p n ρ) = (v j : ℂ_[p]) • monomial v c := by
  ext w; simp only [coeff_eulerOp, coeff_smul, coeff_monomial]
  split_ifs with h
  · subst h; rfl
  · simp

lemma eulerOp_mul (j : Fin n) (f g : DworkSpace p n ρ) :
    eulerOp j (f * g) = eulerOp j f * g + f * eulerOp j g := by
  ext v
  simp only [coeff_eulerOp, coeff_add, coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have huv : (v j : ℂ_[p]) = (u j : ℂ_[p]) + ((v - u) j : ℂ_[p]) := by
    exact_mod_cast (Nat.add_sub_of_le (mem_multiIic.mp hu j)).symm
  rw [huv]; ring

lemma eulerOp_comm (i j : Fin n) :
    (eulerOp i : DworkSpace p n ρ →L[ℂ_[p]] _).comp (eulerOp j) = (eulerOp j).comp (eulerOp i) := by
  ext f v; simp [mul_left_comm]

lemma eulerOp_ofTateDisk [NeZero n] (j : Fin n) (a : TateDisk p (dworkRadius p n ρ)) :
    eulerOp j (ofTateDisk a : DworkSpace p n ρ) = ofTateDisk (TateDisk.D a) := by
  ext v; simp only [coeff_eulerOp, coeff_ofTateDisk, TateDisk.coeff_D]
  split_ifs with hc
  · rw [hc j]
  · simp

lemma eulerOp_restrict {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) (j : Fin n) (f : DworkSpace p n ρ₂) :
    restrict h (eulerOp j f) = eulerOp j (restrict h f) := ext fun _ => rfl

omit [Fact p.Prime] in
private lemma dworkB_eq : dworkB p = 1 / ((p : ℝ) - 1) + 1 / 4 := rfl

omit [Fact p.Prime] in
private lemma dworkC_eq : dworkC p = 3 / (4 * ((p : ℝ) - 1)) := rfl

/-- General weighted norm bound for `dworkEtaCoeff p m` at any radius exponent `ρ : ℝ`. -/
theorem norm_dworkEtaCoeff_rpow_le (ρ : ℝ) (m : ℕ) :
    ‖dworkEtaCoeff p m‖ * (p : ℝ) ^ (ρ * (p ^ m : ℝ)) ≤
      (p : ℝ) ^ (1 - ((p : ℝ) / ((p : ℝ) - 1) - ρ) * (p ^ m : ℝ)) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hsub_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    linarith
  have hsplit : (p : ℝ) ^ (ρ * (p ^ m : ℝ)) =
      (p : ℝ) ^ (dworkB p * (p ^ m : ℝ)) * (p : ℝ) ^ ((ρ - dworkB p) * (p ^ m : ℝ)) := by
    rw [← Real.rpow_add hp_pos]; congr 1; ring
  rw [hsplit, ← mul_assoc]
  calc (‖dworkEtaCoeff p m‖ * (p : ℝ) ^ (dworkB p * (p ^ m : ℝ))) *
          (p : ℝ) ^ ((ρ - dworkB p) * (p ^ m : ℝ))
      ≤ (p : ℝ) ^ (1 - (3 : ℝ) / 4 * (p ^ m : ℝ)) *
          (p : ℝ) ^ ((ρ - dworkB p) * (p ^ m : ℝ)) :=
        mul_le_mul_of_nonneg_right (norm_dworkEtaCoeff_mul_rpow_le m) (by positivity)
    _ = (p : ℝ) ^ (1 - ((p : ℝ) / ((p : ℝ) - 1) - ρ) * (p ^ m : ℝ)) := by
        rw [← Real.rpow_add hp_pos]; congr 1; rw [dworkB_eq]; field_simp [hsub_pos.ne']; ring

lemma p_mul_dworkC_lt : (p : ℝ) * dworkC p < (p : ℝ) / ((p : ℝ) - 1) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hsub : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    linarith
  rw [dworkC_eq]
  have hdiff : (p : ℝ) / ((p : ℝ) - 1) - (p : ℝ) * (3 / (4 * ((p : ℝ) - 1))) =
      (p : ℝ) / (4 * ((p : ℝ) - 1)) := by field_simp [hsub.ne']; ring
  linarith [div_pos hp_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hsub)]

lemma summable_etaTerm (hρ : ρ < (p : ℝ) / ((p : ℝ) - 1)) (j : Fin n) :
    Summable (fun m : ℕ =>
      (monomial (Pi.single j (p ^ m)) (dworkEtaCoeff p m) : DworkSpace p n ρ)) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  set δ : ℝ := (p : ℝ) / ((p : ℝ) - 1) - ρ
  have hδ : 0 < δ := sub_pos.mpr hρ
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, tendsto_zero_iff_norm_tendsto_zero,
    Nat.cofinite_eq_atTop]
  refine squeeze_zero (g := fun m : ℕ => (p : ℝ) * ((p : ℝ) ^ (-δ)) ^ m)
    (fun _ => norm_nonneg _) (fun m => ?_) ?_
  · rw [norm_monomial, dworkWeight_single, Nat.cast_pow]
    refine (norm_dworkEtaCoeff_rpow_le ρ m).trans ?_
    have hpm : (m : ℝ) ≤ (p : ℝ) ^ m := by
      exact_mod_cast (Nat.lt_pow_self hp.one_lt).le
    calc (p : ℝ) ^ (1 - δ * (p : ℝ) ^ m)
        ≤ (p : ℝ) ^ (1 - δ * (m : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hp1.le (by nlinarith)
      _ = (p : ℝ) * ((p : ℝ) ^ (-δ)) ^ m := by
          rw [sub_eq_add_neg, Real.rpow_add hp_pos, Real.rpow_one, ← neg_mul,
            Real.rpow_mul hp_pos.le, Real.rpow_natCast]
  · have hlt : (p : ℝ) ^ (-δ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr hδ)
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg hp_pos.le _) hlt).const_mul (p : ℝ)

/-- Dwork differential series `η(x_j) = ∑_{m ≥ 0} η_m x_j^{p^m}` in `DworkSpace p n ρ`. -/
def etaElem (_hρ : ρ < (p : ℝ) / ((p : ℝ) - 1)) (j : Fin n) : DworkSpace p n ρ :=
  ∑' m : ℕ, monomial (Pi.single j (p ^ m)) (dworkEtaCoeff p m)

/-- Higher-order tail `∑_{m ≥ 1} η_m x_j^{p^m}` of `etaElem hρ j`. -/
def etaTail (_hρ : ρ < (p : ℝ) / ((p : ℝ) - 1)) (j : Fin n) : DworkSpace p n ρ :=
  ∑' m : ℕ, monomial (Pi.single j (p ^ (m + 1))) (dworkEtaCoeff p (m + 1))

lemma etaElem_eq_add_tail (hρ : ρ < (p : ℝ) / ((p : ℝ) - 1)) (j : Fin n) :
    etaElem hρ j = dworkGamma p • var j + etaTail hρ j := by
  rw [etaElem, (summable_etaTerm hρ j).tsum_eq_zero_add]
  simp [dworkEtaCoeff_zero, var, ← monomial_smul, etaTail]

lemma norm_gamma_smul_var (j : Fin n) :
    ‖dworkGamma p • (var j : DworkSpace p n ρ)‖ = (p : ℝ) ^ (ρ - 1 / ((p : ℝ) - 1)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  rw [norm_smul, norm_dworkGamma, norm_var, ← Real.rpow_add hp_pos]
  congr 1; ring

lemma rpow_quarter_le_norm_gamma_smul_var (hρ_lo : dworkB p ≤ ρ) (j : Fin n) :
    (p : ℝ) ^ ((1 : ℝ) / 4) ≤ ‖dworkGamma p • (var j : DworkSpace p n ρ)‖ := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  rw [norm_gamma_smul_var]
  exact Real.rpow_le_rpow_of_exponent_le hp1 (by rw [dworkB_eq] at hρ_lo; linarith)

lemma norm_etaTail_le (hρ_hi : ρ ≤ (p : ℝ) * dworkC p) (j : Fin n) :
    ‖etaTail (hρ_hi.trans_lt p_mul_dworkC_lt) j‖ ≤
      ‖dworkGamma p • (var j : DworkSpace p n ρ)‖ * (p : ℝ) ^ (-(1 : ℝ) / 2) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hsub : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun m => ?_
  rw [norm_monomial, dworkWeight_single, Nat.cast_pow, norm_gamma_smul_var,
    ← Real.rpow_add hp_pos]
  refine (norm_dworkEtaCoeff_rpow_le ρ (m + 1)).trans (Real.rpow_le_rpow_of_exponent_le hp1.le ?_)
  have hδ : (p : ℝ) / (4 * ((p : ℝ) - 1)) ≤ (p : ℝ) / ((p : ℝ) - 1) - ρ := by
    rw [dworkC_eq] at hρ_hi
    have heq : (p : ℝ) / ((p : ℝ) - 1) - (p : ℝ) * (3 / (4 * ((p : ℝ) - 1))) =
        (p : ℝ) / (4 * ((p : ℝ) - 1)) := by field_simp [hsub.ne']; ring
    linarith
  have hpm : (p : ℝ) ≤ (p : ℝ) ^ (m + 1) := by
    calc (p : ℝ) = (p : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℝ) ^ (m + 1) := pow_le_pow_right₀ hp1.le (Nat.succ_pos m)
  have hδ_pos : 0 ≤ (p : ℝ) / ((p : ℝ) - 1) - ρ :=
    le_trans (div_nonneg hp_pos.le (mul_nonneg (by norm_num) hsub.le)) hδ
  have hmul : (p : ℝ) / 4 ≤ ((p : ℝ) / ((p : ℝ) - 1) - ρ) * ((p : ℝ) ^ (m + 1) - 1) := by
    calc (p : ℝ) / 4 = ((p : ℝ) / (4 * ((p : ℝ) - 1))) * ((p : ℝ) - 1) := by
            field_simp [hsub.ne']
      _ ≤ ((p : ℝ) / ((p : ℝ) - 1) - ρ) * ((p : ℝ) ^ (m + 1) - 1) :=
            mul_le_mul hδ (by linarith) hsub.le hδ_pos
  have hid : 1 - ((p : ℝ) / ((p : ℝ) - 1) - ρ) * (p : ℝ) ^ (m + 1) =
      (ρ - 1 / ((p : ℝ) - 1)) - ((p : ℝ) / ((p : ℝ) - 1) - ρ) * ((p : ℝ) ^ (m + 1) - 1) := by
    field_simp [hsub.ne']; ring
  rw [hid]; linarith

lemma norm_etaElem_eq (hρ_hi : ρ ≤ (p : ℝ) * dworkC p) (j : Fin n) :
    ‖etaElem (hρ_hi.trans_lt p_mul_dworkC_lt) j‖ = ‖dworkGamma p • (var j : DworkSpace p n ρ)‖ := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpos : 0 < ‖dworkGamma p • (var j : DworkSpace p n ρ)‖ := by
    rw [norm_gamma_smul_var]; exact Real.rpow_pos_of_pos (zero_lt_one.trans hp1) _
  have hlt_one : (p : ℝ) ^ (-(1 : ℝ) / 2) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hp1 (by norm_num)
  have htail_lt : ‖etaTail (hρ_hi.trans_lt p_mul_dworkC_lt) j‖ <
      ‖dworkGamma p • (var j : DworkSpace p n ρ)‖ :=
    (norm_etaTail_le hρ_hi j).trans_lt (by simpa using mul_lt_mul_of_pos_left hlt_one hpos)
  rw [etaElem_eq_add_tail, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm htail_lt.ne',
    max_eq_left htail_lt.le]

lemma coeff_etaElem_eq_zero_of_zero (hρ : ρ < (p : ℝ) / ((p : ℝ) - 1)) {j : Fin n}
    {v : Fin n → ℕ} (hv : v j = 0) : (etaElem hρ j).coeff v = 0 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  rw [etaElem, ← coordCLM_apply v,
    ContinuousLinearMap.map_tsum (coordCLM v) (summable_etaTerm hρ j)]
  have h0 : (fun m : ℕ => coordCLM v
      (monomial (Pi.single j (p ^ m)) (dworkEtaCoeff p m) : DworkSpace p n ρ)) = fun _ => 0 := by
    ext m
    have hne : v ≠ Pi.single j (p ^ m) := fun heq => by
      have := congr_fun heq j; simp [hv] at this; exact (pow_pos hp_pos m).ne' this.symm
    simp [coeff_monomial_ne hne]
  rw [h0, tsum_zero]

lemma eulerOp_etaElem_ne (hρ : ρ < (p : ℝ) / ((p : ℝ) - 1)) {i j : Fin n} (hij : i ≠ j) :
    eulerOp i (etaElem hρ j) = 0 := by
  rw [etaElem, ContinuousLinearMap.map_tsum (eulerOp i) (summable_etaTerm hρ j)]
  have h0 : (fun m : ℕ => eulerOp i
      (monomial (Pi.single j (p ^ m)) (dworkEtaCoeff p m) : DworkSpace p n ρ)) = fun _ => 0 := by
    ext m; rw [eulerOp_monomial, Pi.single_eq_of_ne hij, Nat.cast_zero, zero_smul]
  rw [h0, tsum_zero]

lemma restrict_etaElem {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) (hρ₂ : ρ₂ < (p : ℝ) / ((p : ℝ) - 1)) (j : Fin n) :
    restrict h (etaElem hρ₂ j) = etaElem (h.trans_lt hρ₂) j := by
  rw [etaElem, etaElem, ← restrictCLM_apply h,
    ContinuousLinearMap.map_tsum (restrictCLM h) (summable_etaTerm hρ₂ j)]
  congr 1

lemma eval_etaElem (hρ : ρ < (p : ℝ) / ((p : ℝ) - 1)) (x : Fin n → ℂ_[p])
    (hx : ∀ k, ‖x k‖ ≤ (p : ℝ) ^ ρ) (j : Fin n) :
    eval x hx (etaElem hρ j) = ∑' m : ℕ, dworkEtaCoeff p m * x j ^ (p ^ m) := by
  rw [etaElem, ← evalCLM_apply x hx,
    ContinuousLinearMap.map_tsum (evalCLM x hx) (summable_etaTerm hρ j)]
  congr 1; ext m
  rw [evalCLM_apply, eval_monomial, Finset.prod_eq_single j]
  · simp
  · intro i _ hij; simp [Pi.single_eq_of_ne hij]
  · exact fun hnot => absurd (Finset.mem_univ j) hnot

lemma norm_units_intCast (s : ℤˣ) : ‖((s : ℤ) : ℂ_[p])‖ = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp

/-- Twisted Dwork differential operator `D_{j, s} = x_j ∂/∂x_j + s · η(x_j)` on
`DworkSpace p n ρ`. -/
def twistedOp (hρ : ρ < (p : ℝ) / ((p : ℝ) - 1)) (s : ℤˣ) (j : Fin n) :
    DworkSpace p n ρ →L[ℂ_[p]] DworkSpace p n ρ :=
  eulerOp j + mulLeftCLM (((s : ℤ) : ℂ_[p]) • etaElem hρ j)

@[simp] lemma twistedOp_apply (hρ : ρ < (p : ℝ) / ((p : ℝ) - 1)) (s : ℤˣ) (j : Fin n)
    (f : DworkSpace p n ρ) :
    twistedOp hρ s j f = eulerOp j f + (((s : ℤ) : ℂ_[p]) • etaElem hρ j) * f := rfl

lemma twistedOp_comm (hρ : ρ < (p : ℝ) / ((p : ℝ) - 1)) (s : ℤˣ) (i j : Fin n) :
    (twistedOp hρ s i).comp (twistedOp hρ s j) = (twistedOp hρ s j).comp (twistedOp hρ s i) := by
  by_cases hij : i = j
  · subst hij; rfl
  · ext f
    have he : eulerOp i (eulerOp j f) = eulerOp j (eulerOp i f) :=
      congr_arg (fun L => L f) (eulerOp_comm i j)
    have hi : eulerOp i (((s : ℤ) : ℂ_[p]) • etaElem hρ j) = 0 := by
      rw [map_smul, eulerOp_etaElem_ne hρ hij, smul_zero]
    have hj : eulerOp j (((s : ℤ) : ℂ_[p]) • etaElem hρ i) = 0 := by
      rw [map_smul, eulerOp_etaElem_ne hρ (Ne.symm hij), smul_zero]
    simp only [ContinuousLinearMap.comp_apply, twistedOp_apply, map_add, eulerOp_mul, hi, hj,
      zero_mul, zero_add, he]
    ring

lemma twistedOp_mul_ofTateDisk [NeZero n] (hρ : ρ < (p : ℝ) / ((p : ℝ) - 1)) (s : ℤˣ) (j : Fin n)
    (a : TateDisk p (dworkRadius p n ρ)) (f : DworkSpace p n ρ) :
    twistedOp hρ s j (ofTateDisk a * f) =
      ofTateDisk (TateDisk.D a) * f + ofTateDisk a * twistedOp hρ s j f := by
  simp only [twistedOp_apply, eulerOp_mul, eulerOp_ofTateDisk]
  ring

lemma twistedOp_restrict {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) (hρ₂ : ρ₂ < (p : ℝ) / ((p : ℝ) - 1))
    (s : ℤˣ) (j : Fin n) (f : DworkSpace p n ρ₂) :
    restrict h (twistedOp hρ₂ s j f) = twistedOp (h.trans_lt hρ₂) s j (restrict h f) := by
  simp only [twistedOp_apply, map_add, map_mul, map_smul, eulerOp_restrict, restrict_etaElem]

end DworkSpace

end Dwork
