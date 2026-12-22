module

public import PaperLib.GroupTheory.Thompson.ArityPrefixSubst
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.UnitInterval

/-!
# $n$-Adic Cantor Coding and Subdivisions of $[0, 1]$ and $S^1$

This module constructs the canonical $n$-adic Cantor quotient maps onto `unitInterval` ($[0, 1]$)
and `UnitAddCircle` ($S^1 = \mathbb{R} / \mathbb{Z}$) for every integer branching arity $n \ge 2$,
establishes continuity, surjectivity, quotient-map properties, and lexicographic monotonicity, and
identifies $n$-ary trees `ArityTree (Fin n)` with finite $n$-adic subdivisions
`ThompsonGroupVn.IsNAdicSubdiv` of $[0, 1]$.

## References

* Xiaobing Sheng, *Quasi-isometric embeddings from the generalised Thompson's group $T_n$ to
  $T$*, arXiv:1803.00866 (2018) (source licensed under CC BY 4.0).
-/

public section

open Set Function Topology
open PaperLib (ArityTree)
open PaperLib.ArityTree
open scoped Finset

namespace ThompsonGroupVn

/-! ### 1. $n$-adic Cantor coding onto $[0, 1]$ and $S^1 = \mathbb{R} / \mathbb{Z}$ -/

section CantorCoding

private lemma n_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : (0 : ℝ) < n := by positivity

private lemma inv_n_lt_one {n : ℕ} (hn : 2 ≤ n) : (n : ℝ)⁻¹ < 1 := by
  have h1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  exact inv_lt_one_of_one_lt₀ h1

private lemma summable_inv_pow {n : ℕ} (hn : 2 ≤ n) :
    Summable fun j : ℕ ↦ ((n : ℝ)⁻¹) ^ j :=
  summable_geometric_of_lt_one (by positivity) (inv_n_lt_one hn)

private lemma tsum_inv_pow {n : ℕ} (hn : 2 ≤ n) :
    ∑' j : ℕ, ((n : ℝ)⁻¹) ^ j = ((1 : ℝ) - (n : ℝ)⁻¹)⁻¹ :=
  tsum_geometric_of_lt_one (by positivity) (inv_n_lt_one hn)

private lemma summable_cantorToUnitReal_aux {n : ℕ} (hn : 2 ≤ n) (x : ℕ → Fin n) :
    Summable fun j : ℕ ↦ (x j : ℝ) / (n : ℝ) ^ (j + 1) := by
  refine .of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ ?_)
    ((summable_inv_pow hn).mul_left ((n : ℝ)⁻¹ * (n : ℝ)))
  have hxn : ((x j : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (x j).isLt.le
  rw [div_eq_mul_inv, pow_succ', mul_inv, mul_comm ((n : ℝ)⁻¹)]
  calc ((x j : ℕ) : ℝ) * (((n : ℝ) ^ j)⁻¹ * (n : ℝ)⁻¹)
      = ((n : ℝ)⁻¹ * ((x j : ℕ) : ℝ)) * ((n : ℝ)⁻¹) ^ j := by rw [inv_pow]; ring
    _ ≤ ((n : ℝ)⁻¹ * (n : ℝ)) * ((n : ℝ)⁻¹) ^ j := by gcongr

private lemma mul_inv_one_sub_inv {n : ℕ} (hn : 2 ≤ n) :
    (((n : ℝ) - 1) / (n : ℝ)) * ((1 : ℝ) - (n : ℝ)⁻¹)⁻¹ = 1 := by
  have hn0 : (0 : ℝ) < n := n_pos_of_two_le hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsub : (1 : ℝ) - (n : ℝ)⁻¹ = ((n : ℝ) - 1) / n := by field_simp [hn0.ne']
  rw [hsub, inv_div]
  field_simp [hn0.ne', hn1]

/-- Base-$n$ value in $\mathbb{R}$ of an infinite $n$-ary Cantor sequence `x : ℕ → Fin n`. -/
noncomputable def cantorToUnitReal (n : ℕ) (x : ℕ → Fin n) : ℝ :=
  ∑' j : ℕ, (x j : ℝ) / (n : ℝ) ^ (j + 1)

/-- Definitional expansion of `ThompsonGroupVn.cantorToUnitReal`. -/
theorem cantorToUnitReal_def (n : ℕ) (x : ℕ → Fin n) :
    cantorToUnitReal n x = ∑' j : ℕ, (x j : ℝ) / (n : ℝ) ^ (j + 1) := by rfl

/-- Summability of the defining series of `ThompsonGroupVn.cantorToUnitReal`. -/
theorem summable_cantorToUnitReal {n : ℕ} (hn : 2 ≤ n) (x : ℕ → Fin n) :
    Summable fun j : ℕ ↦ (x j : ℝ) / (n : ℝ) ^ (j + 1) :=
  summable_cantorToUnitReal_aux hn x

/-- Every $n$-ary sequence has nonnegative real expansion `cantorToUnitReal n x ≥ 0`. -/
theorem cantorToUnitReal_nonneg (n : ℕ) (x : ℕ → Fin n) :
    0 ≤ cantorToUnitReal n x :=
  tsum_nonneg fun _ ↦ by positivity

/-- Every $n$-ary sequence satisfies `cantorToUnitReal n x ≤ 1` when `2 ≤ n`. -/
theorem cantorToUnitReal_le_one {n : ℕ} (hn : 2 ≤ n) (x : ℕ → Fin n) :
    cantorToUnitReal n x ≤ 1 := by
  have hn0 : (0 : ℝ) < n := n_pos_of_two_le hn
  have hterm : ∀ j : ℕ, (x j : ℝ) / (n : ℝ) ^ (j + 1) ≤
      (((n : ℝ) - 1) / (n : ℝ)) * ((n : ℝ)⁻¹) ^ j := fun j ↦ by
    have hxle : (x j : ℝ) ≤ (n : ℝ) - 1 := by
      have h1 : (x j : ℕ) + 1 ≤ n := (x j).isLt
      have h2 : ((x j : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
      linarith
    rw [div_eq_mul_inv, pow_succ', mul_inv]
    have hpow : ((n : ℝ) ^ j)⁻¹ = ((n : ℝ)⁻¹) ^ j := (inv_pow (n : ℝ) j).symm
    calc ((x j : ℕ) : ℝ) * ((n : ℝ)⁻¹ * ((n : ℝ) ^ j)⁻¹)
        = (((x j : ℕ) : ℝ) / (n : ℝ)) * ((n : ℝ)⁻¹) ^ j := by
          rw [hpow, div_eq_mul_inv]; ring
      _ ≤ (((n : ℝ) - 1) / (n : ℝ)) * ((n : ℝ)⁻¹) ^ j := by gcongr
  have hs : Summable fun j : ℕ ↦ (((n : ℝ) - 1) / (n : ℝ)) * ((n : ℝ)⁻¹) ^ j :=
    (summable_inv_pow hn).mul_left _
  calc cantorToUnitReal n x
      ≤ ∑' j : ℕ, (((n : ℝ) - 1) / (n : ℝ)) * ((n : ℝ)⁻¹) ^ j :=
        (summable_cantorToUnitReal_aux hn x).tsum_le_tsum hterm hs
    _ = (((n : ℝ) - 1) / (n : ℝ)) * ∑' j : ℕ, ((n : ℝ)⁻¹) ^ j := tsum_mul_left
    _ = (((n : ℝ) - 1) / (n : ℝ)) * ((1 : ℝ) - (n : ℝ)⁻¹)⁻¹ := by rw [tsum_inv_pow hn]
    _ = 1 := mul_inv_one_sub_inv hn

/-- Canonical quotient map from $n$-ary Cantor space `ℕ → Fin n` onto `unitInterval` ($[0, 1]$). -/
noncomputable def cantorToUnit (n : ℕ) (hn : 2 ≤ n) (x : ℕ → Fin n) : unitInterval :=
  ⟨cantorToUnitReal n x, cantorToUnitReal_nonneg n x, cantorToUnitReal_le_one hn x⟩

@[simp, grind =] theorem coe_cantorToUnit {n : ℕ} (hn : 2 ≤ n) (x : ℕ → Fin n) :
    ((cantorToUnit n hn x : unitInterval) : ℝ) = cantorToUnitReal n x := by rfl

/-- Canonical quotient map from $n$-ary Cantor space `ℕ → Fin n` onto `UnitAddCircle`
($\mathbb{R} / \mathbb{Z}$). -/
noncomputable def cantorToCircle (n : ℕ) (_hn : 2 ≤ n) (x : ℕ → Fin n) : UnitAddCircle :=
  (cantorToUnitReal n x : UnitAddCircle)

@[simp, grind =] theorem cantorToCircle_apply {n : ℕ} (hn : 2 ≤ n) (x : ℕ → Fin n) :
    cantorToCircle n hn x = (cantorToUnitReal n x : UnitAddCircle) := by rfl

/-- Lower endpoint of the $n$-adic subinterval indexed by a finite prefix `w : List (Fin n)`. -/
noncomputable def adicLower (n : ℕ) (w : List (Fin n)) : ℝ :=
  ∑ j : Fin w.length, (w[j] : ℝ) / (n : ℝ) ^ (j.val + 1)

/-- Definitional expansion of `ThompsonGroupVn.adicLower`. -/
theorem adicLower_def (n : ℕ) (w : List (Fin n)) :
    adicLower n w = ∑ j : Fin w.length, (w[j] : ℝ) / (n : ℝ) ^ (j.val + 1) := by rfl

/-- Upper endpoint of the $n$-adic subinterval indexed by a finite prefix `w : List (Fin n)`. -/
noncomputable def adicUpper (n : ℕ) (w : List (Fin n)) : ℝ :=
  adicLower n w + ((n : ℝ) ^ w.length)⁻¹

/-- Definitional expansion of `ThompsonGroupVn.adicUpper`. -/
theorem adicUpper_def (n : ℕ) (w : List (Fin n)) :
    adicUpper n w = adicLower n w + ((n : ℝ) ^ w.length)⁻¹ := by rfl

@[simp] theorem adicLower_nil (n : ℕ) : adicLower n [] = 0 := by simp [adicLower]

@[simp] theorem adicUpper_nil (n : ℕ) : adicUpper n [] = 1 := by simp [adicUpper]

theorem adicLower_nonneg (n : ℕ) (w : List (Fin n)) : 0 ≤ adicLower n w :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

theorem adicLower_cons (n : ℕ) (a : Fin n) (w : List (Fin n)) :
    adicLower n (a :: w) = (a : ℝ) / (n : ℝ) + (n : ℝ)⁻¹ * adicLower n w := by
  simp only [adicLower_def, List.length_cons, Fin.sum_univ_succ, Fin.val_zero, zero_add, pow_one,
    Fin.val_succ, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ, div_eq_mul_inv, pow_succ',
    mul_inv]
  ring

theorem adicUpper_cons {n : ℕ} (hn : 2 ≤ n) (a : Fin n) (w : List (Fin n)) :
    adicUpper n (a :: w) = (a : ℝ) / (n : ℝ) + (n : ℝ)⁻¹ * adicUpper n w := by
  have hn0 : (n : ℝ) ≠ 0 := (n_pos_of_two_le hn).ne'
  simp only [adicUpper_def, adicLower_cons, List.length_cons, pow_succ', mul_inv]
  ring

theorem adicLower_append {n : ℕ} (hn : 2 ≤ n) (u v : List (Fin n)) :
    adicLower n (u ++ v) = adicLower n u + ((n : ℝ) ^ u.length)⁻¹ * adicLower n v := by
  have hn0 : (n : ℝ) ≠ 0 := (n_pos_of_two_le hn).ne'
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [List.cons_append, adicLower_cons, ih, adicLower_cons, List.length_cons, pow_succ', mul_inv]
    ring

theorem adicUpper_append {n : ℕ} (hn : 2 ≤ n) (u v : List (Fin n)) :
    adicUpper n (u ++ v) = adicLower n u + ((n : ℝ) ^ u.length)⁻¹ * adicUpper n v := by
  simp only [adicUpper_def, adicLower_append hn, List.length_append, pow_add, mul_inv]
  ring

theorem adicLower_lt_adicUpper {n : ℕ} (hn : 2 ≤ n) (w : List (Fin n)) :
    adicLower n w < adicUpper n w := by
  have hn0 : (0 : ℝ) < n := n_pos_of_two_le hn
  rw [adicUpper_def, lt_add_iff_pos_right]
  positivity

theorem adicUpper_le_one {n : ℕ} (hn : 2 ≤ n) (w : List (Fin n)) :
    adicUpper n w ≤ 1 := by
  have hn0 : (0 : ℝ) < n := n_pos_of_two_le hn
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [adicUpper_cons hn]
    have ha : (a : ℝ) ≤ (n : ℝ) - 1 := by
      have h1 : (a : ℕ) + 1 ≤ n := a.isLt
      have h2 : ((a : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
      linarith
    calc (a : ℝ) / (n : ℝ) + (n : ℝ)⁻¹ * adicUpper n w
        ≤ ((n : ℝ) - 1) / (n : ℝ) + (n : ℝ)⁻¹ * 1 := by gcongr
      _ = 1 := by field_simp [hn0.ne']; ring

theorem adicLower_lt_one {n : ℕ} (hn : 2 ≤ n) (w : List (Fin n)) :
    adicLower n w < 1 :=
  (adicLower_lt_adicUpper hn w).trans_le (adicUpper_le_one hn w)

/-- Prepending a finite prefix `w` scales `cantorToUnitReal` affinely onto
`[adicLower n w, adicUpper n w]`. -/
theorem cantorToUnitReal_prependWord {n : ℕ} (hn : 2 ≤ n) (w : List (Fin n))
    (y : ℕ → Fin n) :
    cantorToUnitReal n (PiNat.prependWord w y) =
      adicLower n w + ((n : ℝ) ^ w.length)⁻¹ * cantorToUnitReal n y := by
  have hn0 : (0 : ℝ) < n := n_pos_of_two_le hn
  rw [cantorToUnitReal_def,
    ← (summable_cantorToUnitReal hn (PiNat.prependWord w y)).sum_add_tsum_nat_add w.length]
  congr 1
  · rw [adicLower_def, Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PiNat.prependWord_apply_of_lt j.isLt]; rfl
  · rw [cantorToUnitReal_def, ← tsum_mul_left]
    refine congrArg tsum (funext fun j ↦ ?_)
    have hj : w.length ≤ j + w.length := Nat.le_add_left _ _
    rw [PiNat.prependWord_apply_of_le hj, Nat.add_sub_cancel]
    have hexp : j + w.length + 1 = w.length + (j + 1) := by omega
    rw [hexp, pow_add, div_eq_mul_inv, mul_inv]
    ring

theorem cantorToUnitReal_mem_Icc_of_mem_wordCylinder {n : ℕ} (hn : 2 ≤ n)
    {w : List (Fin n)} {x : ℕ → Fin n} (hx : x ∈ PiNat.wordCylinder w) :
    cantorToUnitReal n x ∈ Set.Icc (adicLower n w) (adicUpper n w) := by
  rw [← PiNat.range_prependWord] at hx
  obtain ⟨y, rfl⟩ := hx
  rw [cantorToUnitReal_prependWord hn, adicUpper_def]
  have hy0 : 0 ≤ cantorToUnitReal n y := cantorToUnitReal_nonneg n y
  have hy1 : cantorToUnitReal n y ≤ 1 := cantorToUnitReal_le_one hn y
  have hn0 : (0 : ℝ) < n := n_pos_of_two_le hn
  refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
  gcongr
  simpa using mul_le_of_le_one_right (by positivity) hy1

/-- Continuity of `ThompsonGroupVn.cantorToUnitReal`. -/
@[continuity, fun_prop] theorem continuous_cantorToUnitReal {n : ℕ} (hn : 2 ≤ n) :
    Continuous (cantorToUnitReal n) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (inv_n_lt_one hn)
  let w : List (Fin n) := List.ofFn fun i : Fin k ↦ x i
  have hxw : x ∈ PiNat.wordCylinder w :=
    PiNat.mem_wordCylinder_iff.mpr fun j hj ↦ by simp [w]
  filter_upwards [(PiNat.isOpen_wordCylinder w).mem_nhds hxw] with y hyw
  have hxm := cantorToUnitReal_mem_Icc_of_mem_wordCylinder hn hxw
  have hym := cantorToUnitReal_mem_Icc_of_mem_wordCylinder hn hyw
  have hlen : w.length = k := by simp [w]
  have hup : adicUpper n w = adicLower n w + ((n : ℝ) ^ k)⁻¹ := by
    rw [adicUpper_def, hlen]
  have hdiff : |cantorToUnitReal n y - cantorToUnitReal n x| ≤ ((n : ℝ) ^ k)⁻¹ := by
    rw [abs_sub_le_iff]
    constructor <;> linarith [hxm.1, hxm.2, hym.1, hym.2, hup]
  exact lt_of_le_of_lt hdiff (by simpa [inv_pow] using hk)

/-- Continuity of `ThompsonGroupVn.cantorToUnit n hn`. -/
@[continuity, fun_prop] theorem continuous_cantorToUnit {n : ℕ} (hn : 2 ≤ n) :
    Continuous (cantorToUnit n hn) :=
  Continuous.subtype_mk (continuous_cantorToUnitReal hn) _

/-- Continuity of `ThompsonGroupVn.cantorToCircle n hn`. -/
@[continuity, fun_prop] theorem continuous_cantorToCircle {n : ℕ} (hn : 2 ≤ n) :
    Continuous (cantorToCircle n hn) :=
  (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_cantorToUnitReal hn)

/-- Monotonicity of `ThompsonGroupVn.cantorToUnitReal` with respect to the lexicographic order on
`ℕ → Fin n`. -/
theorem monotone_cantorToUnitReal_toLex {n : ℕ} (hn : 2 ≤ n) :
    Monotone fun x : Lex (ℕ → Fin n) ↦ cantorToUnitReal n (ofLex x) := by
  intro x y hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  obtain ⟨k, h_eq, h_lt⟩ := hlt
  let w : List (Fin n) := List.ofFn fun i : Fin k ↦ ofLex x i
  have hxw : ofLex x ∈ PiNat.wordCylinder (w ++ [ofLex x k]) := by
    refine PiNat.mem_wordCylinder_iff.mpr fun j hj ↦ ?_
    rw [List.length_append, List.length_singleton, List.length_ofFn] at hj
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj' | rfl
    · rw [List.getElem_append_left (by simp [w, hj'])]; simp [w]
    · rw [List.getElem_append_right (by simp [w])]; simp [w]
  have hyw : ofLex y ∈ PiNat.wordCylinder (w ++ [ofLex y k]) := by
    refine PiNat.mem_wordCylinder_iff.mpr fun j hj ↦ ?_
    rw [List.length_append, List.length_singleton, List.length_ofFn] at hj
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj' | rfl
    · rw [List.getElem_append_left (by simp [w, hj'])]; simp [w, h_eq j hj']
    · rw [List.getElem_append_right (by simp [w])]; simp [w]
  have hxm := (cantorToUnitReal_mem_Icc_of_mem_wordCylinder hn hxw).2
  have hym := (cantorToUnitReal_mem_Icc_of_mem_wordCylinder hn hyw).1
  have hn0 : (0 : ℝ) < n := n_pos_of_two_le hn
  have hxy_k : ((ofLex x k : ℕ) : ℝ) + 1 ≤ ((ofLex y k : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (show (ofLex x k : ℕ) < (ofLex y k : ℕ) from h_lt)
  have hbound : adicUpper n (w ++ [ofLex x k]) ≤ adicLower n (w ++ [ofLex y k]) := by
    rw [adicUpper_append hn, adicLower_append hn, adicUpper_def, adicLower_cons, adicLower_cons,
      adicLower_nil, List.length_singleton, pow_one, mul_zero, add_zero, add_zero]
    have hn_inv : ((n : ℝ) ^ w.length)⁻¹ ≥ 0 := by positivity
    have hstep : (ofLex x k : ℝ) / (n : ℝ) + (n : ℝ)⁻¹ ≤ (ofLex y k : ℝ) / (n : ℝ) := by
      rw [inv_eq_one_div, ← add_div, div_le_div_iff_of_pos_right hn0]
      exact hxy_k
    linarith [mul_le_mul_of_nonneg_left hstep hn_inv]
  exact hxm.trans (hbound.trans hym)

private def natDigits (n : ℕ) (hn : 2 ≤ n) : ℕ → ℕ → List (Fin n)
  | 0, _ => []
  | k + 1, m => natDigits n hn k (m / n) ++ [⟨m % n, Nat.mod_lt _ (by omega)⟩]

private lemma length_natDigits {n : ℕ} (hn : 2 ≤ n) (k m : ℕ) :
    (natDigits n hn k m).length = k := by
  induction k generalizing m with
  | zero => simp [natDigits]
  | succ k ih => simp [natDigits, ih]

private lemma adicLower_natDigits {n : ℕ} (hn : 2 ≤ n) (k m : ℕ) (hm : m < n ^ k) :
    adicLower n (natDigits n hn k m) = (m : ℝ) / (n : ℝ) ^ k := by
  have hn0 : (0 : ℝ) < n := n_pos_of_two_le hn
  induction k generalizing m with
  | zero =>
    have hm0 : m = 0 := Nat.lt_one_iff.mp (by simpa using hm)
    simp [natDigits, hm0]
  | succ k ih =>
    have hdiv : m / n < n ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; simpa [pow_succ] using hm
    rw [natDigits, adicLower_append hn, ih (m / n) hdiv, length_natDigits,
      adicLower_cons, adicLower_nil, mul_zero, add_zero]
    have hmod : (m : ℝ) = ((m / n : ℕ) : ℝ) * (n : ℝ) + ((m % n : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod' m n).symm
    rw [hmod, pow_succ]
    field_simp [hn0.ne']

private lemma adicUpper_natDigits {n : ℕ} (hn : 2 ≤ n) (k m : ℕ) (hm : m < n ^ k) :
    adicUpper n (natDigits n hn k m) = ((m + 1 : ℕ) : ℝ) / (n : ℝ) ^ k := by
  have hn0 : (0 : ℝ) < n := n_pos_of_two_le hn
  rw [adicUpper_def, adicLower_natDigits hn k m hm, length_natDigits]
  push_cast
  field_simp [hn0.ne']

/-- Value of `cantorToUnitReal` on the constant `0` sequence is `0`. -/
@[simp] theorem cantorToUnitReal_zero (n : ℕ) [NeZero n] :
    cantorToUnitReal n (fun _ ↦ 0) = 0 := by
  simp [cantorToUnitReal_def]

/-- Value of `cantorToUnitReal` on the constant `n - 1` sequence is `1` when `2 ≤ n`. -/
@[simp] theorem cantorToUnitReal_const_max {n : ℕ} (hn : 2 ≤ n) :
    cantorToUnitReal n (fun _ ↦ ⟨n - 1, by omega⟩) = 1 := by
  rw [cantorToUnitReal_def]
  have hcast : (((n - 1 : ℕ) : ℝ)) = (n : ℝ) - 1 := by
    have h1 : 1 ≤ n := by omega
    rw [Nat.cast_sub h1]; simp
  simp only [hcast]
  have heq : (fun j : ℕ ↦ ((n : ℝ) - 1) / (n : ℝ) ^ (j + 1)) =
      fun j : ℕ ↦ (((n : ℝ) - 1) / (n : ℝ)) * ((n : ℝ)⁻¹) ^ j := by
    ext j; rw [pow_succ', div_eq_mul_inv, mul_inv, inv_pow]; ring
  rw [heq, tsum_mul_left, tsum_inv_pow hn]
  exact mul_inv_one_sub_inv hn

/-- Surjectivity of `ThompsonGroupVn.cantorToUnit n hn`. -/
theorem surjective_cantorToUnit {n : ℕ} (hn : 2 ≤ n) :
    Function.Surjective (cantorToUnit n hn) := by
  have : NeZero n := ⟨by omega⟩
  let _ : CompactSpace (ℕ → Fin n) := Pi.compactSpace
  have hclosed : IsClosed (Set.range (cantorToUnit n hn)) := by
    rw [← Set.image_univ]
    exact (isCompact_univ.image (continuous_cantorToUnit hn)).isClosed
  rw [← Set.range_eq_univ]
  refine hclosed.closure_eq ▸ ?_
  rw [Set.eq_univ_iff_forall]
  intro t
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (inv_n_lt_one hn)
  have hnk : (0 : ℝ) < (n : ℝ) ^ k := pow_pos (n_pos_of_two_le hn) k
  rcases eq_or_lt_of_le t.property.2 with ht1 | ht1
  · refine ⟨1, ⟨fun _ ↦ ⟨n - 1, by omega⟩, Subtype.ext (cantorToUnitReal_const_max hn)⟩, ?_⟩
    have ht1' : t = 1 := Subtype.ext ht1
    simpa [ht1'] using hε
  · let m : ℕ := Nat.floor ((t : ℝ) * (n : ℝ) ^ k)
    have ht0 : 0 ≤ (t : ℝ) * (n : ℝ) ^ k := mul_nonneg t.property.1 hnk.le
    have hmn : m < n ^ k := by
      have hm_le : (m : ℝ) ≤ (t : ℝ) * (n : ℝ) ^ k := Nat.floor_le ht0
      have hlt : (t : ℝ) * (n : ℝ) ^ k < (n : ℝ) ^ k := by
        simpa using mul_lt_mul_of_pos_right ht1 hnk
      exact_mod_cast (show (m : ℝ) < ((n ^ k : ℕ) : ℝ) by simpa using hm_le.trans_lt hlt)
    let x := PiNat.prependWord (natDigits n hn k m) (fun _ ↦ 0)
    refine ⟨cantorToUnit n hn x, ⟨x, rfl⟩, ?_⟩
    have hx_val : ((cantorToUnit n hn x : unitInterval) : ℝ) = (m : ℝ) / (n : ℝ) ^ k := by
      rw [coe_cantorToUnit, cantorToUnitReal_prependWord hn, cantorToUnitReal_zero, mul_zero,
        add_zero, adicLower_natDigits hn k m hmn]
    have hlow : (m : ℝ) / (n : ℝ) ^ k ≤ (t : ℝ) := by
      rw [div_le_iff₀ hnk]; exact Nat.floor_le ht0
    have hhi : (t : ℝ) < ((m : ℝ) + 1) / (n : ℝ) ^ k := by
      rw [lt_div_iff₀ hnk]; exact Nat.lt_floor_add_one _
    have hinv_sum : ((m : ℝ) + 1) / (n : ℝ) ^ k = (m : ℝ) / (n : ℝ) ^ k + ((n : ℝ) ^ k)⁻¹ := by
      rw [add_div, one_div]
    have hdist : dist t (cantorToUnit n hn x) < ((n : ℝ) ^ k)⁻¹ := by
      change |(t : ℝ) - ((cantorToUnit n hn x : unitInterval) : ℝ)| < ((n : ℝ) ^ k)⁻¹
      rw [hx_val, abs_of_nonneg (sub_nonneg.mpr hlow)]
      linarith [hhi, hinv_sum]
    exact hdist.trans (by simpa [inv_pow] using hk)

/-- Surjectivity of `ThompsonGroupVn.cantorToCircle n hn`. -/
theorem surjective_cantorToCircle {n : ℕ} (hn : 2 ≤ n) :
    Function.Surjective (cantorToCircle n hn) := by
  intro z
  let t := AddCircle.equivIco (1 : ℝ) 0 z
  have ht_mem : (t : ℝ) ∈ unitInterval :=
    ⟨t.property.1, (t.property.2.trans_eq (by ring)).le⟩
  obtain ⟨x, hx⟩ := surjective_cantorToUnit hn ⟨t, ht_mem⟩
  refine ⟨x, ?_⟩
  rw [cantorToCircle_apply, ← coe_cantorToUnit hn x, hx]
  exact AddCircle.coe_equivIco (y := z)

/-- `ThompsonGroupVn.cantorToUnit n hn` is a topological quotient map. -/
theorem isQuotientMap_cantorToUnit {n : ℕ} (hn : 2 ≤ n) :
    Topology.IsQuotientMap (cantorToUnit n hn) := by
  let _ : CompactSpace (ℕ → Fin n) := Pi.compactSpace
  exact (continuous_cantorToUnit hn).isClosedMap.isQuotientMap
    (continuous_cantorToUnit hn) (surjective_cantorToUnit hn)

/-- `ThompsonGroupVn.cantorToCircle n hn` is a topological quotient map. -/
theorem isQuotientMap_cantorToCircle {n : ℕ} (hn : 2 ≤ n) :
    Topology.IsQuotientMap (cantorToCircle n hn) := by
  let _ : CompactSpace (ℕ → Fin n) := Pi.compactSpace
  exact (continuous_cantorToCircle hn).isClosedMap.isQuotientMap
    (continuous_cantorToCircle hn) (surjective_cantorToCircle hn)

theorem cantorToUnitReal_eq_zero_iff {n : ℕ} (hn : 2 ≤ n) [NeZero n] {x : ℕ → Fin n} :
    cantorToUnitReal n x = 0 ↔ x = fun _ ↦ 0 := by
  refine ⟨fun h0 ↦ funext fun j ↦ ?_, fun hx ↦ by rw [hx]; exact cantorToUnitReal_zero n⟩
  have hterm : (x j : ℝ) / (n : ℝ) ^ (j + 1) = 0 := by
    have hs := summable_cantorToUnitReal hn x
    have hle : (x j : ℝ) / (n : ℝ) ^ (j + 1) ≤ cantorToUnitReal n x :=
      hs.le_tsum j fun k _ ↦ by positivity
    linarith [show (0 : ℝ) ≤ (x j : ℝ) / (n : ℝ) ^ (j + 1) by positivity]
  have hn0 : (0 : ℝ) < (n : ℝ) ^ (j + 1) := pow_pos (n_pos_of_two_le hn) (j + 1)
  rw [div_eq_zero_iff] at hterm
  rcases hterm with hxj | hpow
  · exact Fin.ext (by simpa using Nat.cast_eq_zero.mp hxj)
  · exact False.elim (hn0.ne' hpow)

theorem cantorToUnitReal_eq_one_iff {n : ℕ} (hn : 2 ≤ n) {x : ℕ → Fin n} :
    cantorToUnitReal n x = 1 ↔ x = fun _ ↦ ⟨n - 1, by omega⟩ := by
  refine ⟨fun h1 ↦ funext fun j ↦ ?_, fun hx ↦ by rw [hx]; exact cantorToUnitReal_const_max hn⟩
  by_contra hne
  have hlt : (x j : ℕ) < n - 1 := Nat.lt_of_le_of_ne (Nat.le_pred_of_lt (x j).isLt)
    fun h ↦ hne (Fin.ext h)
  let y : ℕ → Fin n := fun k ↦ if k = j then ⟨n - 1, by omega⟩ else x k
  have hy_val : cantorToUnitReal n y - cantorToUnitReal n x =
      (((n - 1 : ℕ) : ℝ) - (x j : ℝ)) / (n : ℝ) ^ (j + 1) := by
    have hsx := summable_cantorToUnitReal hn x
    have hsy := summable_cantorToUnitReal hn y
    rw [cantorToUnitReal_def, cantorToUnitReal_def, ← hsy.tsum_sub hsx]
    have hsingle : ∀ k : ℕ, (y k : ℝ) / (n : ℝ) ^ (k + 1) - (x k : ℝ) / (n : ℝ) ^ (k + 1) =
        if k = j then (((n - 1 : ℕ) : ℝ) - (x j : ℝ)) / (n : ℝ) ^ (j + 1) else 0 := fun k ↦ by
      split_ifs with hk
      · subst hk; simp [y, sub_div]
      · simp [y, hk]
    simp_rw [hsingle, tsum_ite_eq]
  have hpos : 0 < cantorToUnitReal n y - cantorToUnitReal n x := by
    rw [hy_val]
    have hn0 : (0 : ℝ) < (n : ℝ) ^ (j + 1) := pow_pos (n_pos_of_two_le hn) (j + 1)
    have hnum : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) - (x j : ℝ) := by
      have : ((x j : ℕ) : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_lt.mpr hlt
      linarith
    exact div_pos hnum hn0
  linarith [cantorToUnitReal_le_one hn y]

private lemma false_of_cantorToUnitReal_eq_of_lt_at {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    {x y : ℕ → Fin n} (hxy : cantorToUnitReal n x = cantorToUnitReal n y) (k : ℕ)
    (hk_lt : ∀ j < k, x j = y j) (hlt : x k < y k) (hy : ∀ N : ℕ, ∃ j ≥ N, y j ≠ 0) : False := by
  let w : List (Fin n) := List.ofFn fun j : Fin k ↦ x j
  have hlen1 : (w ++ [x k]).length = k + 1 := by simp [w]
  have hlen2 : (w ++ [y k]).length = k + 1 := by simp [w]
  have hxw : x = PiNat.prependWord (w ++ [x k]) (fun j ↦ x (k + 1 + j)) := by
    have h1 := PiNat.prependWord_eq_self (w := w ++ [x k]) (y := x) fun m hm ↦ by
      rw [hlen1] at hm
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hm' | rfl
      · rw [List.getElem_append_left (by simp [w, hm'])]; simp [w]
      · rw [List.getElem_append_right (by simp [w])]; simp [w]
    simpa [hlen1] using h1.symm
  have hyw : y = PiNat.prependWord (w ++ [y k]) (fun j ↦ y (k + 1 + j)) := by
    have h1 := PiNat.prependWord_eq_self (w := w ++ [y k]) (y := y) fun m hm ↦ by
      rw [hlen2] at hm
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hm' | rfl
      · rw [List.getElem_append_left (by simp [w, hm'])]; simp [w, hk_lt m hm']
      · rw [List.getElem_append_right (by simp [w])]; simp [w]
    simpa [hlen2] using h1.symm
  rw [hxw, cantorToUnitReal_prependWord hn] at hxy
  rw [hyw, cantorToUnitReal_prependWord hn] at hxy
  simp only [adicLower_append hn, adicLower_cons, adicLower_nil, mul_zero, add_zero] at hxy
  have hn0 : (0 : ℝ) < n := n_pos_of_two_le hn
  have hwlen : w.length = k := by simp [w]
  rw [hwlen, hlen1, hlen2] at hxy
  have hxy_k : ((x k : ℕ) : ℝ) + 1 ≤ ((y k : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hlt
  have hx_le : cantorToUnitReal n (fun j ↦ x (k + 1 + j)) ≤ 1 := cantorToUnitReal_le_one hn _
  have hy_ge : 0 ≤ cantorToUnitReal n (fun j ↦ y (k + 1 + j)) := cantorToUnitReal_nonneg n _
  have htail_y : cantorToUnitReal n (fun j ↦ y (k + 1 + j)) = 0 := by
    have hpow : ((n : ℝ) ^ (k + 1))⁻¹ = ((n : ℝ) ^ k)⁻¹ * (n : ℝ)⁻¹ := by
      rw [pow_succ, mul_inv]
    have hdiff_pow : ((n : ℝ) ^ k)⁻¹ * ((y k : ℝ) / n) - ((n : ℝ) ^ k)⁻¹ * ((x k : ℝ) / n) =
        ((n : ℝ) ^ (k + 1))⁻¹ * ((y k : ℝ) - (x k : ℝ)) := by
      rw [hpow]; ring
    have hmul : ((n : ℝ) ^ (k + 1))⁻¹ *
          (cantorToUnitReal n (fun j ↦ y (k + 1 + j)) + (y k : ℝ) - (x k : ℝ) -
            cantorToUnitReal n (fun j ↦ x (k + 1 + j))) = 0 := by linarith
    have hpos_pow : ((n : ℝ) ^ (k + 1))⁻¹ ≠ 0 := by positivity
    have hzero : cantorToUnitReal n (fun j ↦ y (k + 1 + j)) + (y k : ℝ) - (x k : ℝ) -
        cantorToUnitReal n (fun j ↦ x (k + 1 + j)) = 0 :=
      (mul_eq_zero.mp hmul).resolve_left hpos_pow
    linarith
  have hy_zero := (cantorToUnitReal_eq_zero_iff hn).mp htail_y
  obtain ⟨j, hjge, hjne⟩ := hy (k + 1)
  have hyj := congrFun hy_zero (j - (k + 1))
  rw [show k + 1 + (j - (k + 1)) = j by omega] at hyj
  exact hjne hyj

/-- On sequences containing infinitely many nonzero digits, `cantorToUnitReal n` is injective. -/
theorem eq_of_cantorToUnitReal_eq_of_frequently_ne_zero {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    {x y : ℕ → Fin n} (hxy : cantorToUnitReal n x = cantorToUnitReal n y)
    (hx : ∀ N : ℕ, ∃ j ≥ N, x j ≠ 0) (hy : ∀ N : ℕ, ∃ j ≥ N, y j ≠ 0) : x = y := by
  by_contra hne
  have hdiff : ∃ k : ℕ, x k ≠ y k := by
    by_contra h; exact hne (funext fun k ↦ by by_contra hk; exact h ⟨k, hk⟩)
  classical
  let k := Nat.find hdiff
  have hk_ne : x k ≠ y k := Nat.find_spec hdiff
  have hk_lt : ∀ j < k, x j = y j := fun j hj ↦ by
    by_contra h; exact Nat.find_min hdiff hj h
  rcases lt_or_gt_of_ne hk_ne with hlt | hgt
  · exact false_of_cantorToUnitReal_eq_of_lt_at hn hxy k hk_lt hlt hy
  · exact false_of_cantorToUnitReal_eq_of_lt_at hn hxy.symm k
      (fun j hj ↦ (hk_lt j hj).symm) hgt hx

theorem adicLower_eq_iff_of_length_eq {n : ℕ} (hn : 2 ≤ n) {u v : List (Fin n)}
    (hlen : u.length = v.length) (heq : adicLower n u = adicLower n v) : u = v := by
  induction u generalizing v with
  | nil => cases v with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a u ih => cases v with
    | nil => simp at hlen
    | cons b v =>
      rw [adicLower_cons, adicLower_cons] at heq
      have hn0 : (0 : ℝ) < n := n_pos_of_two_le hn
      have hua : 0 ≤ adicLower n u := adicLower_nonneg n u
      have hva : 0 ≤ adicLower n v := adicLower_nonneg n v
      have hu1 : adicLower n u < 1 := adicLower_lt_one hn u
      have hv1 : adicLower n v < 1 := adicLower_lt_one hn v
      have hmul : (a : ℝ) + adicLower n u = (b : ℝ) + adicLower n v := by
        have h1 : (n : ℝ) * ((a : ℝ) / n + (n : ℝ)⁻¹ * adicLower n u) =
            (n : ℝ) * ((b : ℝ) / n + (n : ℝ)⁻¹ * adicLower n v) := congrArg ((n : ℝ) * ·) heq
        field_simp [hn0.ne'] at h1
        exact h1
      have hab_nat : a = b := by
        rcases lt_trichotomy a.val b.val with hlt | heq' | hgt
        · have h1 : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          linarith
        · exact Fin.ext heq'
        · have h1 : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          linarith
      subst hab_nat
      congr 1
      apply ih (by simpa using hlen)
      have : (n : ℝ)⁻¹ * adicLower n u = (n : ℝ)⁻¹ * adicLower n v := by linarith
      exact mul_left_cancel₀ (inv_ne_zero hn0.ne') this

end CantorCoding

/-! ### 2. $n$-adic subdivisions and correspondence with `ArityTree (Fin n)` -/

section Subdivisions

/-- An $n$-adic subdivision of `[0, 1]` into `M ≥ 1` subintervals `[a_i, a_{i+1}]` of the form
`[ℓ / n^k, (ℓ + 1) / n^k]`. -/
def IsNAdicSubdiv (n M : ℕ) (a : Fin (M + 1) → ℝ) : Prop :=
  0 < M ∧ a 0 = 0 ∧ a ⟨M, Nat.lt_succ_self M⟩ = 1 ∧ StrictMono a ∧
    ∀ i : Fin M, ∃ k ℓ : ℕ, a i.castSucc = (ℓ : ℝ) / (n : ℝ) ^ k ∧
      a i.succ = ((ℓ + 1 : ℕ) : ℝ) / (n : ℝ) ^ k

theorem isNAdicSubdiv_def (n M : ℕ) (a : Fin (M + 1) → ℝ) :
    IsNAdicSubdiv n M a = (0 < M ∧ a 0 = 0 ∧ a ⟨M, Nat.lt_succ_self M⟩ = 1 ∧ StrictMono a ∧
      ∀ i : Fin M, ∃ k ℓ : ℕ, a i.castSucc = (ℓ : ℝ) / (n : ℝ) ^ k ∧
        a i.succ = ((ℓ + 1 : ℕ) : ℝ) / (n : ℝ) ^ k) := by rfl

/-- Ordered boundary points `0 = a_0 < a_1 < ... < a_M = 1` determined by an $n$-ary tree
`t : ArityTree (Fin n)`. -/
noncomputable def treeEndpoints {n : ℕ} (t : ArityTree (Fin n)) :
    Fin (t.numLeaves + 1) → ℝ :=
  fun i ↦ if h : i.val < t.numLeaves then adicLower n (t.leafAddr ⟨i.val, h⟩) else 1

theorem treeEndpoints_castSucc {n : ℕ} (t : ArityTree (Fin n)) (i : Fin t.numLeaves) :
    treeEndpoints t i.castSucc = adicLower n (t.leafAddr i) := by
  simp [treeEndpoints, i.isLt]

@[simp] theorem treeEndpoints_last {n : ℕ} (t : ArityTree (Fin n)) :
    treeEndpoints t ⟨t.numLeaves, Nat.lt_succ_self t.numLeaves⟩ = 1 := by
  simp [treeEndpoints]

private lemma minBranch_fin {n : ℕ} [NeZero n] : minBranch (Fin n) = 0 := by
  apply le_antisymm (minBranch_le 0) (Fin.zero_le _)

private lemma maxBranch_fin {n : ℕ} (hn : 2 ≤ n) [NeZero n] :
    maxBranch (Fin n) = ⟨n - 1, by omega⟩ := by
  apply le_antisymm
  · exact Fin.mk_le_mk.mpr (Nat.le_pred_of_lt (maxBranch (Fin n)).isLt)
  · exact le_maxBranch (⟨n - 1, by omega⟩ : Fin n)

private lemma adicLower_replicate_zero (n k : ℕ) [NeZero n] :
    adicLower n (List.replicate k (0 : Fin n)) = 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, adicLower_cons, ih]; simp

private lemma adicUpper_replicate_max {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    adicUpper n (List.replicate k (⟨n - 1, by omega⟩ : Fin n)) = 1 := by
  have hn0 : (0 : ℝ) < n := n_pos_of_two_le hn
  have hcast : (((n - 1 : ℕ) : ℝ)) = (n : ℝ) - 1 := by
    have h1 : 1 ≤ n := by omega
    rw [Nat.cast_sub h1]; simp
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, adicUpper_cons hn, ih, Fin.val_mk, hcast]
    field_simp [hn0.ne']; ring

theorem adicLower_leafAddr_zero {n : ℕ} [NeZero n] (t : ArityTree (Fin n)) :
    adicLower n (t.leafAddr ⟨0, t.numLeaves_pos⟩) = 0 := by
  have hall : ∀ a ∈ t.leafAddr ⟨0, t.numLeaves_pos⟩, a = (0 : Fin n) := fun a ha ↦
    (t.eq_minBranch_of_mem_leafAddr_zero ha).trans minBranch_fin
  rw [List.eq_replicate_iff.mpr ⟨rfl, hall⟩, adicLower_replicate_zero]

theorem adicUpper_leafAddr_last {n : ℕ} (hn : 2 ≤ n) (t : ArityTree (Fin n)) :
    adicUpper n (t.leafAddr ⟨t.numLeaves - 1,
      Nat.sub_lt (by have : NeZero n := ⟨by omega⟩; exact t.numLeaves_pos) Nat.one_pos⟩) =
      1 := by
  have : NeZero n := ⟨by omega⟩
  have hall : ∀ a ∈ t.leafAddr ⟨t.numLeaves - 1, Nat.sub_lt t.numLeaves_pos Nat.one_pos⟩,
      a = ⟨n - 1, by omega⟩ := fun a ha ↦
    (t.eq_maxBranch_of_mem_leafAddr_last ha).trans (maxBranch_fin hn)
  rw [List.eq_replicate_iff.mpr ⟨rfl, hall⟩, adicUpper_replicate_max hn]

theorem adicUpper_leafAddr_eq_adicLower_succ {n : ℕ} (hn : 2 ≤ n)
    (t : ArityTree (Fin n)) (i : ℕ) (hi : i + 1 < t.numLeaves) :
    adicUpper n (t.leafAddr ⟨i, by omega⟩) = adicLower n (t.leafAddr ⟨i + 1, hi⟩) := by
  have : NeZero n := ⟨by omega⟩
  induction t generalizing i with
  | leaf =>
    exfalso; simp only [numLeaves_leaf] at hi; omega
  | node c ih =>
    let idx := nodeLeafEquiv c ⟨i, by omega⟩
    let a : Fin n := idx.1
    let j : Fin (c a).numLeaves := idx.2
    have hidx : ((nodeLeafEquiv c).symm ⟨a, j⟩ : ℕ) = i := by
      have h1 : (⟨a, j⟩ : Σ x : Fin n, Fin (c x).numLeaves) = nodeLeafEquiv c ⟨i, by omega⟩ := rfl
      rw [h1, Equiv.symm_apply_apply]
    have hi_eq : i = (∑ b ∈ Finset.univ.filter (· < a), (c b).numLeaves) + j.val := by
      rw [← coe_nodeLeafEquiv_symm c a j, hidx]
    have haddr1 : (node c).leafAddr ⟨i, by omega⟩ = a :: (c a).leafAddr j := by
      have hfin : (⟨i, by omega⟩ : Fin (node c).numLeaves) = (nodeLeafEquiv c).symm ⟨a, j⟩ :=
        Fin.ext hidx.symm
      rw [hfin, leafAddr_node_symm]
    by_cases hj : j.val + 1 < (c a).numLeaves
    · have hnext_idx : ((nodeLeafEquiv c).symm ⟨a, ⟨j.val + 1, hj⟩⟩ : ℕ) = i + 1 := by
        rw [coe_nodeLeafEquiv_symm]; dsimp only; omega
      have haddr2 : (node c).leafAddr ⟨i + 1, hi⟩ = a :: (c a).leafAddr ⟨j.val + 1, hj⟩ := by
        have hfin : (⟨i + 1, hi⟩ : Fin (node c).numLeaves) =
            (nodeLeafEquiv c).symm ⟨a, ⟨j.val + 1, hj⟩⟩ := Fin.ext hnext_idx.symm
        rw [hfin, leafAddr_node_symm]
      rw [haddr1, haddr2, adicUpper_cons hn, adicLower_cons, ih a j.val hj]
    · have hj_last : j.val = (c a).numLeaves - 1 := by have := j.isLt; omega
      have ha_lt : a.val + 1 < n := by
        by_contra hge
        have ha_last : a.val = n - 1 := by have := a.isLt; omega
        have hfilt : Finset.univ.filter (· < a) = Finset.univ.erase a := by
          ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
            Fin.lt_def, ne_eq, Fin.ext_iff]
          exact ⟨fun h ↦ ⟨Nat.ne_of_lt h, trivial⟩, fun ⟨hne, _⟩ ↦
            lt_of_le_of_ne ((Nat.le_pred_of_lt b.isLt).trans_eq ha_last.symm) hne⟩
        have hsum_erase := Finset.add_sum_erase (Finset.univ : Finset (Fin n))
          (fun b ↦ (c b).numLeaves) (Finset.mem_univ a)
        have hsum_eq : (∑ b : Fin n, (c b).numLeaves) =
            (∑ b ∈ Finset.univ.filter (· < a), (c b).numLeaves) + (c a).numLeaves := by
          rw [← hsum_erase, ← hfilt, add_comm]
        have htot : (node c).numLeaves =
            (∑ b ∈ Finset.univ.filter (· < a), (c b).numLeaves) + (c a).numLeaves := by
          rw [numLeaves_node, hsum_eq]
        omega
      let a' : Fin n := ⟨a.val + 1, ha_lt⟩
      have hfilt_eq : Finset.univ.filter (· < a') =
          insert a (Finset.univ.filter (· < a)) := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.lt_def, Fin.ext_iff, a']
        omega
      have hnotmem : a ∉ Finset.univ.filter (· < a) := by simp
      have hsum_a' : (∑ b ∈ Finset.univ.filter (· < a'), (c b).numLeaves) =
          (∑ b ∈ Finset.univ.filter (· < a), (c b).numLeaves) + (c a).numLeaves := by
        rw [hfilt_eq, Finset.sum_insert hnotmem, add_comm]
      have hnext_idx :
          ((nodeLeafEquiv c).symm ⟨a', ⟨0, (c a').numLeaves_pos⟩⟩ : ℕ) = i + 1 := by
        rw [coe_nodeLeafEquiv_symm, hsum_a']; dsimp only; omega
      have haddr2 : (node c).leafAddr ⟨i + 1, hi⟩ =
          a' :: (c a').leafAddr ⟨0, (c a').numLeaves_pos⟩ := by
        have hfin : (⟨i + 1, hi⟩ : Fin (node c).numLeaves) =
            (nodeLeafEquiv c).symm ⟨a', ⟨0, (c a').numLeaves_pos⟩⟩ := Fin.ext hnext_idx.symm
        rw [hfin, leafAddr_node_symm]
      have hj_fin : j = ⟨(c a).numLeaves - 1, Nat.sub_lt (c a).numLeaves_pos Nat.one_pos⟩ :=
        Fin.ext hj_last
      rw [haddr1, haddr2, adicUpper_cons hn, adicLower_cons, hj_fin,
        adicUpper_leafAddr_last hn (c a), adicLower_leafAddr_zero (c a')]
      have hn0 : (0 : ℝ) < n := n_pos_of_two_le hn
      have ha'_cast : (a' : ℝ) = (a : ℝ) + 1 := by simp [a']
      rw [ha'_cast]
      field_simp [hn0.ne']; ring

theorem treeEndpoints_succ {n : ℕ} (hn : 2 ≤ n) (t : ArityTree (Fin n))
    (i : Fin t.numLeaves) :
    treeEndpoints t i.succ = adicUpper n (t.leafAddr i) := by
  have : NeZero n := ⟨by omega⟩
  by_cases hi : i.val + 1 < t.numLeaves
  · simp only [treeEndpoints, Fin.val_succ, hi, dite_true]
    exact (adicUpper_leafAddr_eq_adicLower_succ hn t i.val hi).symm
  · have hilast : i.val = t.numLeaves - 1 := by have := i.isLt; omega
    have hfin : i = ⟨t.numLeaves - 1, Nat.sub_lt t.numLeaves_pos Nat.one_pos⟩ := Fin.ext hilast
    have hval : (i.succ : ℕ) = t.numLeaves := by simp [hilast]; omega
    simp only [treeEndpoints, hval, lt_self_iff_false, dite_false]
    rw [hfin, adicUpper_leafAddr_last hn t]

theorem strictMono_treeEndpoints {n : ℕ} (hn : 2 ≤ n) (t : ArityTree (Fin n)) :
    StrictMono (treeEndpoints t) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
  rw [treeEndpoints_castSucc, treeEndpoints_succ hn]
  exact adicLower_lt_adicUpper hn (t.leafAddr i)

private def digitsToNat (n : ℕ) : List (Fin n) → ℕ
  | [] => 0
  | a :: w => a.val * n ^ w.length + digitsToNat n w

private lemma adicLower_eq_digitsToNat {n : ℕ} (hn : 2 ≤ n) (w : List (Fin n)) :
    adicLower n w = (digitsToNat n w : ℝ) / (n : ℝ) ^ w.length := by
  have hn0 : (0 : ℝ) < n := n_pos_of_two_le hn
  induction w with
  | nil => simp [digitsToNat]
  | cons a w ih =>
    rw [adicLower_cons, ih, digitsToNat, List.length_cons, pow_succ']
    push_cast
    field_simp [hn0.ne']

private lemma adicUpper_eq_digitsToNat {n : ℕ} (hn : 2 ≤ n) (w : List (Fin n)) :
    adicUpper n w = ((digitsToNat n w + 1 : ℕ) : ℝ) / (n : ℝ) ^ w.length := by
  have hn0 : (0 : ℝ) < n := n_pos_of_two_le hn
  rw [adicUpper_def, adicLower_eq_digitsToNat hn]
  push_cast
  field_simp [hn0.ne']

/-- Every `t : ArityTree (Fin n)` induces a valid $n$-adic subdivision `treeEndpoints t`. -/
theorem isNAdicSubdiv_treeEndpoints {n : ℕ} (hn : 2 ≤ n) (t : ArityTree (Fin n)) :
    IsNAdicSubdiv n t.numLeaves (treeEndpoints t) := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨t.numLeaves_pos, ?_, treeEndpoints_last t, strictMono_treeEndpoints hn t, fun i ↦ ?_⟩
  · change treeEndpoints t (⟨0, t.numLeaves_pos⟩ : Fin t.numLeaves).castSucc = 0
    rw [treeEndpoints_castSucc, adicLower_leafAddr_zero]
  · refine ⟨(t.leafAddr i).length, digitsToNat n (t.leafAddr i), ?_, ?_⟩
    · rw [treeEndpoints_castSucc, adicLower_eq_digitsToNat hn]
    · rw [treeEndpoints_succ hn, adicUpper_eq_digitsToNat hn]

private lemma adicUpper_append_le {n : ℕ} (hn : 2 ≤ n) (u s : List (Fin n)) :
    adicUpper n (u ++ s) ≤ adicUpper n u := by
  rw [adicUpper_append hn]
  conv_rhs => rw [adicUpper_def]
  have h1s := adicUpper_le_one hn s
  have hinv : ((n : ℝ) ^ u.length)⁻¹ ≥ 0 := by positivity
  linarith [mul_le_of_le_one_right hinv h1s]

private lemma adicLower_le_append {n : ℕ} (hn : 2 ≤ n) (u s : List (Fin n)) :
    adicLower n u ≤ adicLower n (u ++ s) := by
  rw [adicLower_append hn]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (adicLower_nonneg n s))

/-- **Subdivision reconstruction**: every $n$-adic subdivision `a` of `[0, 1]` comes from a
tree `t : ArityTree (Fin n)` with `t.numLeaves = M` and `treeEndpoints t = a`. -/
theorem exists_tree_of_isNAdicSubdiv {n : ℕ} (hn : 2 ≤ n) {M : ℕ}
    {a : Fin (M + 1) → ℝ} (ha : IsNAdicSubdiv n M a) :
    ∃ (t : ArityTree (Fin n)) (hM : t.numLeaves = M),
      ∀ i : Fin (t.numLeaves + 1), treeEndpoints t i = a ⟨i.val, by omega⟩ := by
  classical
  have : NeZero n := ⟨by omega⟩
  rcases ha with ⟨hMpos, ha0, haM, hastrict, hadic⟩
  choose k_of l_of hl_eq using hadic
  have hn0 : (0 : ℝ) < n := n_pos_of_two_le hn
  have hln : ∀ i : Fin M, l_of i < n ^ k_of i := fun i ↦ by
    have hle1 : a i.succ ≤ 1 := by
      simpa [haM] using
        hastrict.monotone (show i.succ ≤ ⟨M, Nat.lt_succ_self M⟩ from i.succ.is_le)
    rw [(hl_eq i).2, div_le_one (pow_pos hn0 _)] at hle1
    have hnat : l_of i + 1 ≤ n ^ k_of i := by exact_mod_cast hle1
    omega
  let w : Fin M → List (Fin n) := fun i ↦ natDigits n hn (k_of i) (l_of i)
  have hw_lo : ∀ i : Fin M, adicLower n (w i) = a i.castSucc := fun i ↦
    (adicLower_natDigits hn (k_of i) (l_of i) (hln i)).trans (hl_eq i).1.symm
  have hw_hi : ∀ i : Fin M, adicUpper n (w i) = a i.succ := fun i ↦
    (adicUpper_natDigits hn (k_of i) (l_of i) (hln i)).trans (hl_eq i).2.symm
  have hw_inc : ∀ i j : Fin M, i ≠ j → AddrIncomparable (w i) (w j) := by
    intro i j hij
    have hlt_lt : ∀ {p q : Fin M}, p < q → ¬ w p <+: w q ∧ ¬ w q <+: w p := by
      intro p q hpq
      have hgap : adicUpper n (w p) ≤ adicLower n (w q) := by
        rw [hw_hi p, hw_lo q]
        exact hastrict.monotone (show p.succ ≤ q.castSucc from Nat.succ_le_of_lt hpq)
      constructor
      · rintro ⟨s, hs⟩
        have h1 : adicUpper n (w q) ≤ adicUpper n (w p) := hs ▸ adicUpper_append_le hn (w p) s
        linarith [adicLower_lt_adicUpper hn (w q)]
      · rintro ⟨s, hs⟩
        have h1 : adicUpper n (w p) ≤ adicUpper n (w q) := hs ▸ adicUpper_append_le hn (w q) s
        have h2 : adicLower n (w q) ≤ adicLower n (w p) := hs ▸ adicLower_le_append hn (w q) s
        linarith [adicLower_lt_adicUpper hn (w p)]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact addrIncomparable_iff.mpr (hlt_lt hlt)
    · exact (addrIncomparable_iff.mpr (hlt_lt hgt)).symm
  let S : Finset (List (Fin n)) := Finset.univ.image w
  have hS_inc : (S : Set (List (Fin n))).Pairwise AddrIncomparable := by
    intro u hu v hv huv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    exact hw_inc i j fun hij ↦ huv (congrArg w hij)
  have hw_cov : (⋃ u ∈ S, PiNat.wordCylinder u) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro x
    let t := cantorToUnitReal n x
    have ht0 : 0 ≤ t := cantorToUnitReal_nonneg n x
    have ht1 : t ≤ 1 := cantorToUnitReal_le_one hn x
    have hc_cases : x = (fun _ ↦ 0) ∨ x = (fun _ ↦ ⟨n - 1, by omega⟩) ∨
        (0 < t ∧ t < 1) := by
      rcases eq_or_lt_of_le ht0 with h0 | h0pos
      · exact Or.inl ((cantorToUnitReal_eq_zero_iff hn).mp h0.symm)
      · rcases eq_or_lt_of_le ht1 with h1 | h1lt
        · exact Or.inr (Or.inl ((cantorToUnitReal_eq_one_iff hn).mp h1))
        · exact Or.inr (Or.inr ⟨h0pos, h1lt⟩)
    rcases hc_cases with rfl | rfl | ⟨ht_pos, ht_lt1⟩
    · refine Set.mem_iUnion₂.mpr ⟨w ⟨0, hMpos⟩, Finset.mem_image_of_mem w (Finset.mem_univ _), ?_⟩
      have hlo0 : adicLower n (w ⟨0, hMpos⟩) = 0 := by rw [hw_lo]; exact ha0
      have hw0 : w ⟨0, hMpos⟩ = List.replicate (k_of ⟨0, hMpos⟩) 0 :=
        adicLower_eq_iff_of_length_eq hn
          (by rw [length_natDigits, List.length_replicate])
          (by rw [hlo0, adicLower_replicate_zero])
      rw [hw0]
      exact PiNat.mem_wordCylinder_iff.mpr fun j hj ↦ by simp
    · let ilast : Fin M := ⟨M - 1, Nat.sub_lt hMpos Nat.one_pos⟩
      refine Set.mem_iUnion₂.mpr ⟨w ilast, Finset.mem_image_of_mem w (Finset.mem_univ _), ?_⟩
      have hhi1 : adicUpper n (w ilast) = 1 := by
        rw [hw_hi]
        have : ilast.succ = ⟨M, Nat.lt_succ_self M⟩ := Fin.ext (by simp [ilast]; omega)
        rw [this, haM]
      have hw1 : w ilast = List.replicate (k_of ilast) ⟨n - 1, by omega⟩ := by
        refine adicLower_eq_iff_of_length_eq hn
          (by rw [length_natDigits, List.length_replicate]) ?_
        have h1 : adicUpper n (w ilast) =
            adicUpper n (List.replicate (k_of ilast) ⟨n - 1, by omega⟩) := by
          rw [hhi1, adicUpper_replicate_max hn]
        dsimp only [w] at h1 ⊢
        simp only [adicUpper_def, length_natDigits, List.length_replicate] at h1
        linarith
      rw [hw1]
      exact PiNat.mem_wordCylinder_iff.mpr fun j hj ↦ by simp
    · let P : ℕ → Prop := fun r ↦ ∃ hr : r ≤ M, t ≤ a ⟨r, by omega⟩
      have hPM : ∃ r, P r := ⟨M, le_rfl, ht_lt1.le.trans_eq haM.symm⟩
      let r := Nat.find hPM
      have hr_spec : P r := Nat.find_spec hPM
      have hr_le : r ≤ M := hr_spec.1
      have hr_pos : 0 < r := by
        by_contra h0
        have hr0 : r = 0 := Nat.eq_zero_of_not_pos h0
        have hle0 : t ≤ a 0 := by simpa [hr0] using hr_spec.2
        linarith [ha0]
      let i : Fin M := ⟨r - 1, by omega⟩
      have hi_lo : a i.castSucc < t := by
        by_contra hle
        have hle' : t ≤ a i.castSucc := not_lt.mp hle
        exact Nat.find_min hPM (Nat.sub_lt hr_pos Nat.one_pos) ⟨by omega, hle'⟩
      have hi_hi : t ≤ a i.succ := by
        have : i.succ = ⟨r, by omega⟩ := Fin.ext (by simp [i]; omega)
        simpa [this] using hr_spec.2
      rcases lt_or_eq_of_le hi_hi with ht_lt | ht_eq
      · let u : List (Fin n) := List.ofFn fun j : Fin (k_of i) ↦ x j
        have hxu : x ∈ PiNat.wordCylinder u :=
          PiNat.mem_wordCylinder_iff.mpr fun j hj ↦ by simp [u]
        have hmem := cantorToUnitReal_mem_Icc_of_mem_wordCylinder hn hxu
        have hu_lo : adicLower n u = (digitsToNat n u : ℝ) / (n : ℝ) ^ k_of i := by
          rw [adicLower_eq_digitsToNat hn]; simp [u]
        have hu_hi : adicUpper n u = ((digitsToNat n u + 1 : ℕ) : ℝ) / (n : ℝ) ^ k_of i := by
          rw [adicUpper_eq_digitsToNat hn]; simp [u]
        have hnk : (0 : ℝ) < (n : ℝ) ^ k_of i := pow_pos hn0 _
        have hd_lt : digitsToNat n u < l_of i + 1 := by
          have h1 : (digitsToNat n u : ℝ) / (n : ℝ) ^ k_of i <
              ((l_of i + 1 : ℕ) : ℝ) / (n : ℝ) ^ k_of i := by
            rw [← hu_lo, ← (hl_eq i).2]; exact hmem.1.trans_lt ht_lt
          rw [div_lt_div_iff_of_pos_right hnk] at h1
          exact_mod_cast h1
        have hl_lt : l_of i < digitsToNat n u + 1 := by
          have h1 : (l_of i : ℝ) / (n : ℝ) ^ k_of i <
              ((digitsToNat n u + 1 : ℕ) : ℝ) / (n : ℝ) ^ k_of i := by
            rw [← (hl_eq i).1, ← hu_hi]; exact hi_lo.trans_le hmem.2
          rw [div_lt_div_iff_of_pos_right hnk] at h1
          exact_mod_cast h1
        have hdeq : digitsToNat n u = l_of i := by omega
        have hu_eq : u = w i := adicLower_eq_iff_of_length_eq hn
          (by simp [u, w, length_natDigits])
          (by rw [hu_lo, hw_lo, (hl_eq i).1, hdeq])
        exact Set.mem_iUnion₂.mpr ⟨w i, Finset.mem_image_of_mem w (Finset.mem_univ _), hu_eq ▸ hxu⟩
      · have hi1 : i.val + 1 < M := by
          by_contra hge
          have hlast : i.succ = ⟨M, Nat.lt_succ_self M⟩ :=
            Fin.ext (by simp only [Fin.val_succ]; have := i.isLt; omega)
          linarith [ht_eq, hlast ▸ haM]
        let i' : Fin M := ⟨i.val + 1, hi1⟩
        have hti' : t = a i'.castSucc := by
          have : i'.castSucc = i.succ := Fin.ext rfl
          rw [this]; exact ht_eq
        let u : List (Fin n) := List.ofFn fun j : Fin (k_of i') ↦ x j
        have hxu : x ∈ PiNat.wordCylinder u :=
          PiNat.mem_wordCylinder_iff.mpr fun j hj ↦ by simp [u]
        have hmem := cantorToUnitReal_mem_Icc_of_mem_wordCylinder hn hxu
        have hu_lo : adicLower n u = (digitsToNat n u : ℝ) / (n : ℝ) ^ k_of i' := by
          rw [adicLower_eq_digitsToNat hn]; simp [u]
        have hu_hi : adicUpper n u = ((digitsToNat n u + 1 : ℕ) : ℝ) / (n : ℝ) ^ k_of i' := by
          rw [adicUpper_eq_digitsToNat hn]; simp [u]
        have hnk : (0 : ℝ) < (n : ℝ) ^ k_of i' := pow_pos hn0 _
        have hd_le : digitsToNat n u ≤ l_of i' := by
          have h1 : (digitsToNat n u : ℝ) / (n : ℝ) ^ k_of i' ≤
              (l_of i' : ℝ) / (n : ℝ) ^ k_of i' := by
            rw [← hu_lo, ← (hl_eq i').1, ← hti']; exact hmem.1
          rw [div_le_div_iff_of_pos_right hnk] at h1
          exact_mod_cast h1
        have hl_le : l_of i' ≤ digitsToNat n u + 1 := by
          have h1 : (l_of i' : ℝ) / (n : ℝ) ^ k_of i' ≤
              ((digitsToNat n u + 1 : ℕ) : ℝ) / (n : ℝ) ^ k_of i' := by
            rw [← (hl_eq i').1, ← hti', ← hu_hi]; exact hmem.2
          rw [div_le_div_iff_of_pos_right hnk] at h1
          exact_mod_cast h1
        rcases eq_or_lt_of_le hd_le with hdeq | hdlt
        · have hu_eq : u = w i' := adicLower_eq_iff_of_length_eq hn
            (by simp [u, w, length_natDigits])
            (by rw [hu_lo, hw_lo, (hl_eq i').1, hdeq])
          exact Set.mem_iUnion₂.mpr
            ⟨w i', Finset.mem_image_of_mem w (Finset.mem_univ _), hu_eq ▸ hxu⟩
        · have hsucc_eq : digitsToNat n u + 1 = l_of i' := by omega
          have ht_up : t = adicUpper n u := by rw [hti', (hl_eq i').1, hu_hi, ← hsucc_eq]
          have hxp : x = PiNat.prependWord u (fun j ↦ x (u.length + j)) := by
            ext m
            rcases lt_or_ge m u.length with hm | hm
            · rw [PiNat.prependWord_apply_of_lt hm]
              simp only [u, List.length_ofFn] at hm
              simp [u]
            · rw [PiNat.prependWord_apply_of_le hm, Nat.add_sub_cancel' hm]
          have htail1 : cantorToUnitReal n (fun j ↦ x (u.length + j)) = 1 := by
            have h1 : cantorToUnitReal n (PiNat.prependWord u (fun j ↦ x (u.length + j))) =
                adicUpper n u := hxp ▸ ht_up
            rw [cantorToUnitReal_prependWord hn, adicUpper_def] at h1
            have hpos_pow : ((n : ℝ) ^ u.length)⁻¹ ≠ 0 := by positivity
            exact mul_left_cancel₀ hpos_pow (by linarith)
          have htail_max := (cantorToUnitReal_eq_one_iff hn).mp htail1
          have hx_freq : ∀ N : ℕ, ∃ j ≥ N, x j ≠ 0 := fun N ↦ by
            refine ⟨max N u.length, le_max_left _ _, ?_⟩
            have hj_eq : u.length + (max N u.length - u.length) = max N u.length := by omega
            have hxj : x (max N u.length) = ⟨n - 1, by omega⟩ := by
              have := congrFun htail_max (max N u.length - u.length)
              simpa [hj_eq] using this
            rw [hxj, ne_eq, Fin.ext_iff]; simp; omega
          let y : ℕ → Fin n := PiNat.prependWord (w i) (fun _ ↦ ⟨n - 1, by omega⟩)
          have hy_freq : ∀ N : ℕ, ∃ j ≥ N, y j ≠ 0 := fun N ↦ by
            refine ⟨max N (w i).length, le_max_left _ _, ?_⟩
            simp only [y, PiNat.prependWord_apply_of_le (le_max_right _ _), ne_eq, Fin.ext_iff]
            simp; omega
          have hy_val : cantorToUnitReal n y = t := by
            simp only [y, cantorToUnitReal_prependWord hn, cantorToUnitReal_const_max hn, mul_one,
              ← adicUpper_def, hw_hi, ht_eq]
          have hxy := eq_of_cantorToUnitReal_eq_of_frequently_ne_zero hn hy_val.symm hx_freq hy_freq
          exact Set.mem_iUnion₂.mpr ⟨w i, Finset.mem_image_of_mem w (Finset.mem_univ _),
            hxy ▸ PiNat.prependWord_mem_wordCylinder (w i) _⟩
  obtain ⟨t, ht_leaves, _⟩ := exists_unique_tree_of_cone_partition hS_inc hw_cov
  have hM : t.numLeaves = M := by
    have hinj : Function.Injective w := fun i j hij ↦ by
      by_contra hne; exact (hw_inc i j hne).ne hij
    have hc : S.card = M := by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    rw [← t.card_leaves_toFinset, ht_leaves, hc]
  have hmem_t : ∀ p : Fin t.numLeaves, ∃ i : Fin M, w i = t.leafAddr p := fun p ↦ by
    obtain ⟨i, _, hi⟩ :=
      Finset.mem_image.mp (ht_leaves ▸ List.mem_toFinset.mpr (t.leafAddr_mem_leaves p))
    exact ⟨i, hi⟩
  have hmem_w : ∀ i : Fin M, ∃ p : Fin t.numLeaves, t.leafAddr p = w i := fun i ↦
    mem_leaves_iff_exists_leafAddr.mp
      (List.mem_toFinset.mp (ht_leaves.symm ▸ Finset.mem_image_of_mem w (Finset.mem_univ i)))
  let e : Fin t.numLeaves ≃ Fin M :=
    { toFun := fun p ↦ (hmem_t p).choose
      invFun := fun i ↦ (hmem_w i).choose
      left_inv := fun p ↦
        t.leafAddr_injective ((hmem_w _).choose_spec.trans (hmem_t p).choose_spec)
      right_inv := fun i ↦ by
        by_contra hne
        have : w ((hmem_t (hmem_w i).choose).choose) = w i :=
          (hmem_t _).choose_spec.trans (hmem_w i).choose_spec
        exact (hw_inc _ i hne).ne this }
  have he_mono : StrictMono e := fun p₁ p₂ hp ↦ by
    have hlt_lo : adicLower n (t.leafAddr p₁) < adicLower n (t.leafAddr p₂) := by
      have h1 := strictMono_treeEndpoints hn t (Fin.castSucc_lt_castSucc_iff.mpr hp)
      simpa [treeEndpoints_castSucc] using h1
    rw [← (hmem_t p₁).choose_spec, ← (hmem_t p₂).choose_spec, hw_lo, hw_lo] at hlt_lo
    change a (e p₁).castSucc < a (e p₂).castSucc at hlt_lo
    by_contra hge
    rcases le_or_gt (e p₂) (e p₁) with hle | hlt
    · have hle' : a (e p₂).castSucc ≤ a (e p₁).castSucc :=
        hastrict.monotone (Fin.castSucc_le_castSucc_iff.mpr hle)
      linarith
    · exact absurd hlt (not_lt.mpr (not_lt.mp hge))
  let f : Fin M ≃o Fin M :=
    { toEquiv := (finCongr hM).symm.trans e
      map_rel_iff' := by
        intro x y
        simp only [Equiv.trans_apply, finCongr_symm_apply]
        exact ⟨fun h ↦ Fin.le_def.mp (he_mono.le_iff_le.mp h),
          fun h ↦ he_mono.monotone (Fin.le_def.mpr h)⟩ }
  have hmono_le : ∀ (g : Fin M ≃o Fin M) (k : ℕ) (hk : k < M), k ≤ (g ⟨k, hk⟩).val := fun g k ↦ by
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hlt : g ⟨k, by omega⟩ < g ⟨k + 1, hk⟩ :=
        g.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt hlt)
  have he_eq : ∀ p : Fin t.numLeaves, (e p).val = p.val := fun p ↦ by
    have hpM : p.val < M := by omega
    have h1 : p.val ≤ (f ⟨p.val, hpM⟩).val := hmono_le f p.val hpM
    have h2 : (f ⟨p.val, hpM⟩).val ≤ (f.symm (f ⟨p.val, hpM⟩)).val :=
      hmono_le f.symm (f ⟨p.val, hpM⟩).val (f ⟨p.val, hpM⟩).isLt
    have h3 : f.symm (f ⟨p.val, hpM⟩) = ⟨p.val, hpM⟩ := f.symm_apply_apply _
    have h4 : (f.symm (f ⟨p.val, hpM⟩)).val = p.val := congrArg Fin.val h3
    have hfx : (f ⟨p.val, hpM⟩).val = (e p).val := rfl
    omega
  refine ⟨t, hM, fun i ↦ ?_⟩
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp i.isLt) with hi | hi
  · let p : Fin t.numLeaves := ⟨i.val, hi⟩
    have hp : i = p.castSucc := rfl
    rw [hp, treeEndpoints_castSucc, ← (hmem_t p).choose_spec, hw_lo]
    congr 1; exact Fin.ext (he_eq p)
  · have hil : i = ⟨t.numLeaves, Nat.lt_succ_self t.numLeaves⟩ := Fin.ext hi
    rw [hil, treeEndpoints_last]
    have hcast : (⟨t.numLeaves, by omega⟩ : Fin (M + 1)) = ⟨M, Nat.lt_succ_self M⟩ := Fin.ext hM
    rw [hcast, haM]

end Subdivisions

end ThompsonGroupVn
