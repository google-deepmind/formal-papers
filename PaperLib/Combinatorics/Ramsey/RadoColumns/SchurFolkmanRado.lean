module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.PNat.Defs
public import Mathlib.LinearAlgebra.Span.Defs

import PaperLib.Combinatorics.Ramsey.VanDerWaerden
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Int.Cast.Field
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.PadicValNat
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Prime.Int
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Schur's Theorem, Folkman-Sanders Finite Sums, Deuber Sets, and Rado's Columns Condition

This module develops four central pillars of arithmetic Ramsey theory over `ℕ+`, proved completely
under standard Lean axioms without auxiliary axioms or `sorry`:

1. **Schur's theorem with the explicit Ramsey bound `S(k) ≤ ⌊k! e⌋`**:
   `schurRamseyBound`, its sum formula `∑ j ≤ k, k! / j!` and floor identity `⌊k! · e⌋₊` (`1 ≤ k`),
   the multicolor Ramsey triangle theorem `exists_mono_triangle_of_card_gt_schurRamseyBound`,
   `IsSchurRamsey`, `schurNumber`, `schur_theorem_explicit_bound`, and `S(1) = 2`, `S(2) = 5`.
2. **Folkman-Sanders finite-sums theorem with quantitative bounds**:
   `HasMonoFiniteSumsWithin`, parametric step bound `folkmanStepBound` and
   `folkman_quantitative_of_vdw_bound`, Van der Waerden instantiation `folkmanQuantitativeBound`,
   `folkman_finiteSums_quantitative`, `folkman_finiteSums_arbitraryFiniteSize`, and
   `folkman_finiteSums_finite`.
3. **Deuber's `(m, p, c)`-sets and partition regularity**:
   `mpcSet`, `IsMPCSet`, full API, and Deuber's partition regularity theorem `exists_mono_mpcSet`
   (plus positivity strengthening `exists_mono_mpcSet_pos`).
4. **Rado's columns condition, matrix necessity, and single-equation characterization**:
   `IsPartitionRegularMatrix`, `IsPartitionRegularEquation`, `SatisfiesColumnsCondition`,
   `SatisfiesColumnsConditionInt`, `pAdicLeadingDigitColoring`, full matrix necessity
   `satisfiesColumnsCondition_of_isPartitionRegularMatrix`, Rado's single-equation theorem
   `rado_singleEquation_iff_nonemptyZeroSubset` and
   `rado_singleEquation_iff_satisfiesColumnsCondition`, plus positive and negative witnesses.
-/

public section

namespace Combinatorics.HindmanRado

/-! ### Section 1: Schur's Theorem and the Explicit Ramsey Bound `⌊k! e⌋` -/

/-- Recursive multicolor Ramsey triangle bound minus one: `a 0 = 1`,
`a (k + 1) = (k + 1) * a k + 1`. -/
def schurRamseyBound : ℕ → ℕ
  | 0 => 1
  | k + 1 => (k + 1) * schurRamseyBound k + 1

/-- Base value of `schurRamseyBound`. -/
@[simp, grind =]
theorem schurRamseyBound_zero : schurRamseyBound 0 = 1 := by unfold schurRamseyBound; rfl

/-- Recursive step of `schurRamseyBound`. -/
@[simp, grind =]
theorem schurRamseyBound_succ (k : ℕ) :
    schurRamseyBound (k + 1) = (k + 1) * schurRamseyBound k + 1 := by
  conv_lhs => unfold schurRamseyBound

/-- `schurRamseyBound k` is always strictly positive. -/
theorem schurRamseyBound_pos (k : ℕ) : 0 < schurRamseyBound k := by cases k <;> simp

/-- Exact factorial-quotient sum formula for `schurRamseyBound k`. -/
theorem schurRamseyBound_eq_sum (k : ℕ) :
    schurRamseyBound k = ∑ j ∈ Finset.range (k + 1), k.factorial / j.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [schurRamseyBound_succ, ih, Finset.mul_sum,
      Finset.sum_range_succ (fun j => (k + 1).factorial / j.factorial) (k + 1),
      Nat.div_self (Nat.factorial_pos (k + 1))]
    refine congrArg (· + 1) (Finset.sum_congr rfl fun j hj => ?_)
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Nat.factorial_succ, Nat.mul_div_assoc _ (Nat.factorial_dvd_factorial hjk)]

private theorem schurRamseyBound_cast_real (k : ℕ) :
    (schurRamseyBound k : ℝ) =
      ∑ j ∈ Finset.range (k + 1), (k.factorial : ℝ) / (j.factorial : ℝ) := by
  rw [schurRamseyBound_eq_sum, Nat.cast_sum]
  exact Finset.sum_congr rfl fun j hj =>
    Nat.cast_div (Nat.factorial_dvd_factorial (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      (by positivity)

/-- For every `1 ≤ k`, `schurRamseyBound k` equals `⌊k! · e⌋₊`. -/
theorem schurRamseyBound_eq_floor_factorial_exp {k : ℕ} (hk : 1 ≤ k) :
    schurRamseyBound k = ⌊(k.factorial : ℝ) * Real.exp 1⌋₊ := by
  symm; rw [Nat.floor_eq_iff (by positivity)]
  have hsum_eq : (schurRamseyBound k : ℝ) =
      (k.factorial : ℝ) * ∑ j ∈ Finset.range (k + 1), (1 : ℝ) ^ j / (j.factorial : ℝ) := by
    rw [schurRamseyBound_cast_real, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  refine ⟨hsum_eq ▸ mul_le_mul_of_nonneg_left
    (Real.sum_le_exp_of_nonneg (by norm_num) (k + 1)) (by positivity), ?_⟩
  have hbd := Real.exp_bound' (x := (1 : ℝ)) (by norm_num) (by norm_num) (Nat.succ_pos k)
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hbd hfac_pos.le
  rw [mul_add, ← hsum_eq] at hmul
  have herr : (k.factorial : ℝ) *
      ((1 : ℝ) ^ (k + 1) * ((k + 1 : ℕ) + 1) / (((k + 1).factorial : ℝ) * (k + 1 : ℕ))) < 1 := by
    have hfac_succ : (((k + 1).factorial : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hfac_succ, one_pow, one_mul, mul_div_assoc', div_lt_one (by positivity)]
    have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    push_cast; have hsq : (k : ℝ) + 2 < ((k : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith
  linarith

/-- Explicit multicolor Ramsey triangle theorem: every symmetric `k`-edge-coloring of a complete
graph on at least `schurRamseyBound k + 1` vertices contains a monochromatic triangle. -/
theorem exists_mono_triangle_of_card_gt_schurRamseyBound
    {V : Type*} [Fintype V] {k : ℕ}
    (hV : schurRamseyBound k + 1 ≤ Fintype.card V)
    (e : V → V → Fin k) (hsym : ∀ u v, e u v = e v u) :
    ∃ (col : Fin k) (u v w : V),
      u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ e u v = col ∧ e v w = col ∧ e u w = col := by
  classical
  induction k generalizing V with
  | zero =>
    have hpos : 0 < Fintype.card V := by have := schurRamseyBound_pos 0; omega
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hpos; exact Fin.elim0 (e v₀ v₀)
  | succ k ih =>
    have hV_pos : 0 < Fintype.card V := by have := schurRamseyBound_pos (k + 1); omega
    obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hV_pos
    let S : Finset V := Finset.univ.erase v₀
    have hS_card : (k + 1) * schurRamseyBound k < S.card := by
      have h1 : S.card + 1 = Fintype.card V := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ]; omega
      rw [schurRamseyBound_succ] at hV; omega
    obtain ⟨c₀, -, hT_card⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (f := fun x => e v₀ x) (t := (Finset.univ : Finset (Fin (k + 1))))
      (fun _ _ => Finset.mem_univ _) (by simpa using hS_card)
    let T : Finset V := S.filter (fun x => e v₀ x = c₀)
    change schurRamseyBound k < T.card at hT_card
    by_cases hmono : ∃ u ∈ T, ∃ w ∈ T, u ≠ w ∧ e u w = c₀
    · obtain ⟨u, hu, w, hw, huw, heuw⟩ := hmono
      have hu' := Finset.mem_filter.mp hu; have hw' := Finset.mem_filter.mp hw
      exact ⟨c₀, v₀, u, w, (Finset.mem_erase.mp hu'.1).1.symm, huw,
        (Finset.mem_erase.mp hw'.1).1.symm, hu'.2, heuw, hw'.2⟩
    · push Not at hmono
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · obtain ⟨u, hu, w, hw, huw⟩ :=
          Finset.one_lt_card.mp (by rw [schurRamseyBound_zero] at hT_card; omega)
        exact (hmono u hu w hw huw (Fin.ext (by omega))).elim
      · let σ : Equiv.Perm (Fin (k + 1)) := Equiv.swap c₀ (Fin.last k)
        let e' : T → T → Fin k := fun x y =>
          if hxy : x = y then ⟨0, hk_pos⟩
          else ⟨(σ (e x.val y.val)).val, by
            have hne_c0 := hmono x.val x.property y.val y.property (fun h => hxy (Subtype.ext h))
            have hne_last : σ (e x.val y.val) ≠ Fin.last k := fun hEq =>
              hne_c0 (by simpa [σ] using congrArg σ.symm hEq)
            have hlt := (σ (e x.val y.val)).isLt
            have hne_val : (σ (e x.val y.val)).val ≠ k := fun h => hne_last (Fin.ext h)
            omega⟩
        have he'_sym : ∀ x y : T, e' x y = e' y x := fun x y => by
          by_cases hxy : x = y
          · subst hxy; rfl
          · have hyx : y ≠ x := Ne.symm hxy; dsimp [e']; split_ifs
            exact Fin.ext (congrArg (fun c => (σ c).val) (hsym x.val y.val))
        obtain ⟨col', u, v, w, huv, hvw, huw, heuv, hevw, heuw⟩ :=
          ih (by rw [Fintype.card_coe]; omega) e' he'_sym
        let col : Fin (k + 1) := σ.symm col'.castSucc
        have hrec : ∀ x y : T, x ≠ y → e' x y = col' → e x.val y.val = col := fun x y hxy hval => by
          have hσ_eq : σ (e x.val y.val) = col'.castSucc := by
            apply Fin.ext; have h1 := congrArg Fin.val hval
            dsimp [e'] at h1; split_ifs at h1 with h
            · exact (hxy h).elim
            · exact h1
          simpa [col] using congrArg σ.symm hσ_eq
        exact ⟨col, u.val, v.val, w.val, fun h => huv (Subtype.ext h), fun h => hvw (Subtype.ext h),
          fun h => huw (Subtype.ext h), hrec u v huv heuv, hrec v w hvw hevw, hrec u w huw heuw⟩

/-- `IsSchurRamsey N k` asserts that every `k`-coloring of `ℕ+` admits a monochromatic Schur
triple `x + y = z` with `x + y ≤ N`. -/
def IsSchurRamsey (N k : ℕ) : Prop :=
  ∀ c : ℕ+ → Fin k, ∃ x y : ℕ+, (x : ℕ) + (y : ℕ) ≤ N ∧ c x = c y ∧ c y = c (x + y)

/-- Unfolding equality for `IsSchurRamsey`. -/
theorem isSchurRamsey_def (N k : ℕ) :
    IsSchurRamsey N k =
      ∀ c : ℕ+ → Fin k, ∃ x y : ℕ+, (x : ℕ) + (y : ℕ) ≤ N ∧ c x = c y ∧ c y = c (x + y) := by
  unfold IsSchurRamsey; rfl

/-- Characterization of `IsSchurRamsey`. -/
theorem isSchurRamsey_iff {N k : ℕ} :
    IsSchurRamsey N k ↔
      ∀ c : ℕ+ → Fin k, ∃ x y : ℕ+, (x : ℕ) + (y : ℕ) ≤ N ∧ c x = c y ∧ c y = c (x + y) :=
  (isSchurRamsey_def N k).to_iff

/-- Monotonicity of `IsSchurRamsey` in the upper bound `N`. -/
theorem IsSchurRamsey.mono {M N k : ℕ} (hMN : M ≤ N) (hM : IsSchurRamsey M k) :
    IsSchurRamsey N k := fun c =>
  let ⟨x, y, hxy, h1, h2⟩ := hM c; ⟨x, y, le_trans hxy hMN, h1, h2⟩

/-- The `k`-th Schur number `S(k)`: the least `N` with `IsSchurRamsey N k`. -/
noncomputable def schurNumber (k : ℕ) : ℕ := sInf {N : ℕ | IsSchurRamsey N k}

/-- Unfolding equality for `schurNumber`. -/
theorem schurNumber_def (k : ℕ) : schurNumber k = sInf {N : ℕ | IsSchurRamsey N k} := by
  unfold schurNumber; rfl

private theorem exists_sorted_triple {α : Type*} [LinearOrder α] {u v w : α}
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    ∃ a b d : α, a < b ∧ b < d ∧ ({a, b, d} : Set α) = {u, v, w} := by
  rcases lt_or_gt_of_ne huv with huv' | hvu'
  · rcases lt_or_gt_of_ne hvw with hvw' | hwv'
    · exact ⟨u, v, w, huv', hvw', rfl⟩
    · rcases lt_or_gt_of_ne huw with huw' | hwu'
      · exact ⟨u, w, v, huw', hwv', by ext x; simp [or_comm]⟩
      · exact ⟨w, u, v, hwu', huv', by ext x; simp [or_comm, or_left_comm]⟩
  · rcases lt_or_gt_of_ne huw with huw' | hwu'
    · exact ⟨v, u, w, hvu', huw', by ext x; simp [or_left_comm]⟩
    · rcases lt_or_gt_of_ne hvw with hvw' | hwv'
      · exact ⟨v, w, u, hvw', hwu', by ext x; simp [or_comm, or_left_comm]⟩
      · exact ⟨w, v, u, hwv', hvu', by ext x; simp [or_comm, or_left_comm]⟩

/-- `schurRamseyBound k` satisfies the Schur Ramsey property for `k` colors. -/
theorem isSchurRamsey_schurRamseyBound (k : ℕ) : IsSchurRamsey (schurRamseyBound k) k := by
  classical
  intro c
  let V := Fin (schurRamseyBound k + 1)
  let e : V → V → Fin k := fun u v =>
    if h : u = v then c 1
    else c ⟨max u.val v.val - min u.val v.val, by
      have : u.val ≠ v.val := fun heq => h (Fin.ext heq); omega⟩
  have hsym : ∀ u v : V, e u v = e v u := fun u v => by
    by_cases huv : u = v
    · subst huv; rfl
    · have hvu : v ≠ u := Ne.symm huv; dsimp [e]; split_ifs
      congr 1; exact Subtype.ext (by simp [max_comm, min_comm])
  obtain ⟨col, u, v, w, huv, hvw, huw, heuv, hevw, heuw⟩ :=
    exists_mono_triangle_of_card_gt_schurRamseyBound (by simp [V]) e hsym
  obtain ⟨a, b, d, hab, hbd, hset⟩ := exists_sorted_triple huv hvw huw
  have hdiff_col : ∀ (p q : V) (hpq : p < q),
      p ∈ ({u, v, w} : Set V) → q ∈ ({u, v, w} : Set V) →
      c ⟨q.val - p.val, Nat.sub_pos_of_lt hpq⟩ = col := fun p q hpq hp hq => by
    have h1 : e p q = col := by
      have hpq' : p ≠ q := ne_of_lt hpq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
        first | exact (hpq' rfl).elim | exact heuv | exact hevw | exact heuw | rwa [hsym]
    have h2 : e p q = c ⟨q.val - p.val, Nat.sub_pos_of_lt hpq⟩ := by
      dsimp [e]; split_ifs with h
      · exact (ne_of_lt hpq h).elim
      · congr 1; apply Subtype.ext; have hle : p.val ≤ q.val := Nat.le_of_lt hpq
        change max p.val q.val - min p.val q.val =
          q.val - p.val; rw [max_eq_right hle, min_eq_left hle]
    exact h2.symm.trans h1
  have ha_mem : a ∈ ({u, v, w} : Set V) := by rw [← hset]; simp
  have hb_mem : b ∈ ({u, v, w} : Set V) := by rw [← hset]; simp
  have hd_mem : d ∈ ({u, v, w} : Set V) := by rw [← hset]; simp
  let x : ℕ+ := ⟨b.val - a.val, Nat.sub_pos_of_lt hab⟩; let y : ℕ+ :=
    ⟨d.val - b.val, Nat.sub_pos_of_lt hbd⟩
  have hab' : a.val < b.val := hab; have hbd' : b.val < d.val := hbd
  have hxy_val : (x + y : ℕ+) = ⟨d.val - a.val, Nat.sub_pos_of_lt (lt_trans hab hbd)⟩ :=
    Subtype.ext (by change (b.val - a.val) + (d.val - b.val) = d.val - a.val; omega)
  have hcx := hdiff_col a b hab ha_mem hb_mem
  have hcy := hdiff_col b d hbd hb_mem hd_mem
  have hcxy : c (x + y) = col := hxy_val ▸ hdiff_col a d (lt_trans hab hbd) ha_mem hd_mem
  have hd_le : d.val ≤ schurRamseyBound k := Nat.lt_succ_iff.mp d.isLt
  exact ⟨x, y, by change (b.val - a.val) + (d.val - b.val) ≤ schurRamseyBound k; omega,
    hcx.trans hcy.symm, hcy.trans hcxy.symm⟩

/-- `schurNumber k` itself satisfies the Schur Ramsey property. -/
theorem isSchurRamsey_schurNumber (k : ℕ) : IsSchurRamsey (schurNumber k) k := by
  rw [schurNumber_def]
  exact Nat.sInf_mem (s := {N | IsSchurRamsey N k})
    ⟨schurRamseyBound k, isSchurRamsey_schurRamseyBound k⟩

/-- Equivalence characterizing upper bounds on `schurNumber k`. -/
theorem schurNumber_le_iff {k N : ℕ} : schurNumber k ≤ N ↔ IsSchurRamsey N k :=
  ⟨fun hle => (isSchurRamsey_schurNumber k).mono hle,
    fun hN => by rw [schurNumber_def]; exact Nat.sInf_le hN⟩

/-- Upper bound `S(k) ≤ schurRamseyBound k`. -/
theorem schurNumber_le_schurRamseyBound (k : ℕ) : schurNumber k ≤ schurRamseyBound k :=
  schurNumber_le_iff.mpr (isSchurRamsey_schurRamseyBound k)

/-- Explicit Ramsey upper bound `S(k) ≤ ⌊k! · e⌋₊` for every `1 ≤ k`. -/
theorem schurNumber_le_floor_factorial_exp {k : ℕ} (hk : 1 ≤ k) :
    schurNumber k ≤ ⌊(k.factorial : ℝ) * Real.exp 1⌋₊ :=
  schurRamseyBound_eq_floor_factorial_exp hk ▸ schurNumber_le_schurRamseyBound k

/-- Schur's theorem with the explicit bound `⌊k! · e⌋₊`. -/
theorem schur_theorem_explicit_bound {k : ℕ} (hk : 1 ≤ k) (c : ℕ+ → Fin k) :
    ∃ x y : ℕ+, (x : ℕ) + (y : ℕ) ≤ ⌊(k.factorial : ℝ) * Real.exp 1⌋₊ ∧
      c x = c y ∧ c y = c (x + y) :=
  schurRamseyBound_eq_floor_factorial_exp hk ▸ isSchurRamsey_schurRamseyBound k c

/-- Exact value `S(1) = 2`. -/
theorem schurNumber_one : schurNumber 1 = 2 := by
  apply le_antisymm
  · rw [schurNumber_le_iff]; exact fun _ => ⟨1, 1, by simp, rfl, Subsingleton.elim _ _⟩
  · by_contra hlt
    obtain ⟨x, y, hxy, -, -⟩ := (schurNumber_le_iff.mp (by omega : schurNumber 1 ≤ 1)) (fun _ => 0)
    have := x.pos; have := y.pos; omega

/-- Explicit 2-coloring of `ℕ+` witnessing `¬ IsSchurRamsey 4 2`: `{1, 4} ↦ 0`, `{2, 3} ↦ 1`. -/
theorem not_isSchurRamsey_four_two : ¬ IsSchurRamsey 4 2 := fun h => by
  let c : ℕ+ → Fin 2 := fun n => if (n : ℕ) = 2 ∨ (n : ℕ) = 3 then 1 else 0
  obtain ⟨x, y, hxy, h1, h2⟩ := h c
  have hx := x.pos; have hy := y.pos
  have hxc : (x : ℕ) = 1 ∨ (x : ℕ) = 2 ∨ (x : ℕ) = 3 := by omega
  have hyc : (y : ℕ) = 1 ∨ (y : ℕ) = 2 ∨ (y : ℕ) = 3 := by omega
  rcases hxc with hx' | hx' | hx' <;> rcases hyc with hy' | hy' | hy' <;>
    first | omega | (simp [c, hx', hy'] at h1 h2)

/-- Exact value `S(2) = 5`. -/
theorem schurNumber_two : schurNumber 2 = 5 :=
  le_antisymm ((by simp : schurRamseyBound 2 = 5) ▸ schurNumber_le_schurRamseyBound 2)
    (by by_contra hlt; exact not_isSchurRamsey_four_two (schurNumber_le_iff.mp (by omega)))

/-! ### Section 2: Folkman-Sanders Finite-Sums Theorem with Quantitative Bounds -/

/-- `HasMonoFiniteSumsWithin N c col m` holds if there exists a strictly increasing `m`-tuple
`x : Fin m → ℕ+` whose nonempty subset sums all lie in `{1, ..., N}` and receive color `col`. -/
def HasMonoFiniteSumsWithin {κ : Type*} (N : ℕ) (c : ℕ+ → κ) (col : κ) (m : ℕ) : Prop :=
  ∃ x : Fin m → ℕ+, StrictMono x ∧
    ∀ (s : Finset (Fin m)) (hs : s.Nonempty), (∑ i ∈ s, (x i : ℕ)) ≤ N ∧
      c ⟨∑ i ∈ s, (x i : ℕ), Finset.sum_pos (fun i _ => (x i).pos) hs⟩ = col

/-- Unfolding equality for `HasMonoFiniteSumsWithin`. -/
theorem hasMonoFiniteSumsWithin_def {κ : Type*} (N : ℕ) (c : ℕ+ → κ) (col : κ) (m : ℕ) :
    HasMonoFiniteSumsWithin N c col m = (∃ x : Fin m → ℕ+, StrictMono x ∧
      ∀ (s : Finset (Fin m)) (hs : s.Nonempty), (∑ i ∈ s, (x i : ℕ)) ≤ N ∧
        c ⟨∑ i ∈ s, (x i : ℕ), Finset.sum_pos (fun i _ => (x i).pos) hs⟩ = col) := by
  unfold HasMonoFiniteSumsWithin; rfl

/-- Characterization of `HasMonoFiniteSumsWithin`. -/
theorem hasMonoFiniteSumsWithin_iff {κ : Type*} {N : ℕ} {c : ℕ+ → κ} {col : κ} {m : ℕ} :
    HasMonoFiniteSumsWithin N c col m ↔ ∃ x : Fin m → ℕ+, StrictMono x ∧
      ∀ (s : Finset (Fin m)) (hs : s.Nonempty), (∑ i ∈ s, (x i : ℕ)) ≤ N ∧
        c ⟨∑ i ∈ s, (x i : ℕ), Finset.sum_pos (fun i _ => (x i).pos) hs⟩ = col := by
  rw [hasMonoFiniteSumsWithin_def]

/-- Monotonicity of `HasMonoFiniteSumsWithin` in the upper bound `N`. -/
theorem HasMonoFiniteSumsWithin.mono_bound {κ : Type*} {M N : ℕ} {c : ℕ+ → κ} {col : κ} {m : ℕ}
    (hMN : M ≤ N) (h : HasMonoFiniteSumsWithin M c col m) : HasMonoFiniteSumsWithin N c col m := by
  obtain ⟨x, hsm, hx⟩ := h; exact ⟨x, hsm, fun s hs => ⟨le_trans (hx s hs).1 hMN, (hx s hs).2⟩⟩

/-- Monotonicity of `HasMonoFiniteSumsWithin` in the tuple size `m`. -/
theorem HasMonoFiniteSumsWithin.mono_size {κ : Type*} {N m₁ m₂ : ℕ} {c : ℕ+ → κ} {col : κ}
    (hm : m₁ ≤ m₂) (h : HasMonoFiniteSumsWithin N c col m₂)
      : HasMonoFiniteSumsWithin N c col m₁ := by
  obtain ⟨x, hsm, hx⟩ := h
  refine ⟨fun i => x (Fin.castLE hm i), hsm.comp (fun _ _ h => h), fun s hs => ?_⟩
  let s' : Finset (Fin m₂) := s.map (Fin.castLEEmb hm)
  have hs' : s'.Nonempty := hs.map
  have hsum : ∑ i ∈ s', (x i : ℕ) = ∑ i ∈ s, (x (Fin.castLE hm i) : ℕ) := by simp [s']
  obtain ⟨hbd, hcol⟩ := hx s' hs'
  have hsub : (⟨∑ i ∈ s, (x (Fin.castLE hm i) : ℕ),
    Finset.sum_pos (fun i _ => (x _).pos) hs⟩ : ℕ+) =
      ⟨∑ i ∈ s', (x i : ℕ), Finset.sum_pos (fun i _ => (x i).pos) hs'⟩ := Subtype.ext hsum.symm
  exact ⟨by rwa [← hsum], hsub ▸ hcol⟩

/-- Functoriality of `HasMonoFiniteSumsWithin` under post-composition with a color map. -/
theorem HasMonoFiniteSumsWithin.map_color {κ κ' : Type*} {N : ℕ} {c : ℕ+ → κ} {col : κ} {m : ℕ}
    (f : κ → κ') (h : HasMonoFiniteSumsWithin N c col m) :
    HasMonoFiniteSumsWithin N (f ∘ c) (f col) m := by
  obtain ⟨x, hsm, hx⟩ := h; exact ⟨x, hsm, fun s hs => ⟨(hx s hs).1, congrArg f (hx s hs).2⟩⟩

/-- Iterated step bound for the Folkman-Sanders induction from a Van der Waerden bound `W`. -/
def folkmanStepBound (W : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | S + 1 => W (2 * max 1 (folkmanStepBound W S) + 1)

/-- Base value of `folkmanStepBound`. -/
@[simp, grind =]
theorem folkmanStepBound_zero (W : ℕ → ℕ) : folkmanStepBound W 0 = 0 := by
  unfold folkmanStepBound; rfl

/-- Recursive step of `folkmanStepBound`. -/
@[simp, grind =]
theorem folkmanStepBound_succ (W : ℕ → ℕ) (S : ℕ) :
    folkmanStepBound W (S + 1) = W (2 * max 1 (folkmanStepBound W S) + 1) := by
  conv_lhs => unfold folkmanStepBound

private def IsSuperincreasing {m : ℕ} (x : Fin m → ℕ+) : Prop :=
  ∀ i : Fin m, ∑ j ∈ Finset.univ.filter (· < i), (x j : ℕ) < (x i : ℕ)

private theorem IsSuperincreasing.strictMono {m : ℕ} {x : Fin m → ℕ+}
    (hx : IsSuperincreasing x) : StrictMono x := fun a b hab => by
  have hle : (x a : ℕ) ≤ ∑ j ∈ Finset.univ.filter (· < b), (x j : ℕ) :=
    Finset.single_le_sum (f := fun j => (x j : ℕ)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩)
  change (x a : ℕ) < (x b : ℕ); exact lt_of_le_of_lt hle (hx b)

private theorem sum_update_sub_one {r S : ℕ} {m : Fin r → ℕ}
    (hm : ∑ i : Fin r, m i = S + 1) {j : Fin r} (hj : m j ≠ 0) :
    ∑ i : Fin r, Function.update m j (m j - 1) i = S := by
  have h1 := Finset.sum_update_of_mem (Finset.mem_univ j) m (m j - 1)
  have h2 := Finset.add_sum_erase Finset.univ m (Finset.mem_univ j)
  rw [Finset.sdiff_singleton_eq_erase] at h1; rw [h1]; omega

private theorem folkman_cast_goal {m₁ m₂ N r : ℕ} {c : ℕ+ → Fin r} {col : Fin r}
    (h : m₁ = m₂) {x : Fin m₁ → ℕ+} (hsup : IsSuperincreasing x)
    (hfs : ∀ (s : Finset (Fin m₁)) (hs : s.Nonempty), (∑ i ∈ s, (x i : ℕ)) ≤ N ∧
      c ⟨∑ i ∈ s, (x i : ℕ), Finset.sum_pos (fun i _ => (x i).pos) hs⟩ = col) :
    ∃ y : Fin m₂ → ℕ+, IsSuperincreasing y ∧
      ∀ (s : Finset (Fin m₂)) (hs : s.Nonempty), (∑ i ∈ s, (y i : ℕ)) ≤ N ∧
        c ⟨∑ i ∈ s, (y i : ℕ), Finset.sum_pos (fun i _ => (y i).pos) hs⟩ = col := by
  subst h; exact ⟨x, hsup, hfs⟩

private theorem folkman_multicolor_step {r : ℕ} {W : ℕ → ℕ}
    (hW : ∀ (k : ℕ) (c : ℕ+ → Fin r), 1 ≤ k →
      ∃ (col : Fin r) (a d : ℕ+), (a : ℕ) + (k - 1) * (d : ℕ) ≤ W k ∧
        ∀ u < k, c ⟨(a : ℕ) + u * (d : ℕ), Nat.add_pos_left a.pos _⟩ = col) :
    ∀ (S : ℕ) (m : Fin r → ℕ), (∑ i : Fin r, m i) = S → ∀ c : ℕ+ → Fin r,
      ∃ (col : Fin r) (x : Fin (m col) → ℕ+), IsSuperincreasing x ∧
        ∀ (s : Finset (Fin (m col))) (hs : s.Nonempty),
          (∑ i ∈ s, (x i : ℕ)) ≤ folkmanStepBound W S ∧
          c ⟨∑ i ∈ s, (x i : ℕ), Finset.sum_pos (fun i _ => (x i).pos) hs⟩ = col := by
  classical
  intro S
  induction S with
  | zero =>
    intro m hm c
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · exact Fin.elim0 (c 1)
    · let col : Fin r := ⟨0, hr⟩
      have hm0 : m col = 0 := by
        have := Finset.single_le_sum (f :=
          m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ col); omega
      exact ⟨col, fun i => (hm0 ▸ i).elim0, fun i => (hm0 ▸ i).elim0,
        fun _ ⟨i, _⟩ => (hm0 ▸ i).elim0⟩
  | succ S ih =>
    intro m hm c
    by_cases hzero : ∃ col : Fin r, m col = 0
    · obtain ⟨col, hm0⟩ := hzero
      exact ⟨col, fun i => (hm0 ▸ i).elim0, fun i => (hm0 ▸ i).elim0,
        fun _ ⟨i, _⟩ => (hm0 ▸ i).elim0⟩
    · push Not at hzero
      let M := folkmanStepBound W S; let M₁ := max 1 M; let K := 2 * M₁ + 1
      obtain ⟨col₀, a, d, hap_bd, hap_col⟩ := hW K c (by omega)
      have hM_le : M ≤ M₁ := le_max_right 1 M
      have hap_bd' : (a : ℕ) + 2 * M₁ * (d : ℕ) ≤ folkmanStepBound W (S + 1) := by
        simpa [folkmanStepBound_succ, M, M₁, K] using hap_bd
      let m' : Fin r → ℕ := Function.update m col₀ (m col₀ - 1)
      obtain ⟨col₁, y, hy_sup, hy_fs⟩ :=
        ih m' (sum_update_sub_one hm (hzero col₀)) (fun t => c (d * t))
      have hscale_bd : ∀ {u : ℕ}, u ≤ M → (d : ℕ) * u ≤ folkmanStepBound W (S + 1) :=
        fun {u} hu => by
          have h1 : (d : ℕ) * u ≤ M₁ * (d : ℕ) := by
            rw [mul_comm]; exact Nat.mul_le_mul_right _ (le_trans hu hM_le)
          have h2 : M₁ * (d : ℕ) ≤ 2 * M₁ * (d : ℕ) := Nat.mul_le_mul_right _ (by omega)
          omega
      by_cases hcol : col₁ = col₀
      · subst hcol
        have hmk : m' col₁ + 1 = m col₁ := by
          have := hzero col₁; dsimp [m']; rw [Function.update_self]; omega
        generalize hk_eq : m' col₁ = k at hmk y hy_sup hy_fs
        let w : ℕ+ := ⟨(a : ℕ) + M₁ * (d : ℕ), Nat.add_pos_left a.pos _⟩
        let x₀ : Fin (k + 1) → ℕ+ := Fin.snoc (fun j : Fin k => d * y j) w
        have hsum_y_le : ∑ j : Fin k, (y j : ℕ) ≤ M₁ := by
          by_cases hk0 : k = 0
          · simp [Finset.sum_eq_zero (fun j _ => ((hk0 ▸ j).elim0 : (y j : ℕ) = 0))]
          · exact le_trans (hy_fs Finset.univ
              (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hk0⟩⟩)).1 hM_le
        refine ⟨col₁, folkman_cast_goal hmk (x := x₀) ?_ ?_⟩
        · intro i; refine Fin.lastCases ?_ ?_ i
          · have hfilt : Finset.univ.filter (· < Fin.last k) = Finset.univ.map Fin.castSuccEmb := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                Fin.castSuccEmb_apply]
              exact ⟨fun hj => ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨j', hj'⟩ => hj' ▸ j'.isLt⟩
            rw [hfilt, Finset.sum_map,
              show (x₀ (Fin.last k) : ℕ) =
                (a : ℕ) + M₁ * (d : ℕ) by dsimp [x₀]; rw [Fin.snoc_last]; rfl]
            simp only [Fin.castSuccEmb_apply, x₀, Fin.snoc_castSucc, PNat.mul_coe, ← Finset.mul_sum]
            have ha_pos := a.pos
            have hmul_le : (d : ℕ) * ∑ j : Fin k, (y j : ℕ) ≤ M₁ * (d : ℕ) := by
              rw [mul_comm]; exact Nat.mul_le_mul_right _ hsum_y_le
            omega
          · intro j
            have hfilt : Finset.univ.filter (· < j.castSucc) =
                (Finset.univ.filter (· < j)).map Fin.castSuccEmb := by
              ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                Fin.castSuccEmb_apply]
              exact ⟨fun hl => ⟨⟨l.val, lt_trans hl j.isLt⟩, hl, rfl⟩, fun ⟨l', hl',
                heq⟩ => heq ▸ hl'⟩
            rw [hfilt, Finset.sum_map]
            simp only [Fin.castSuccEmb_apply, x₀, Fin.snoc_castSucc, PNat.mul_coe, ← Finset.mul_sum]
            exact Nat.mul_lt_mul_of_pos_left (hy_sup j) d.pos
        · intro s₀ hs₀
          let t : Finset (Fin k) :=
            s₀.preimage Fin.castSucc (fun _ _ _ _ h => Fin.castSucc_inj.mp h)
          have hmem_t : ∀ j : Fin k, j.castSucc ∈ s₀ ↔ ∃ a ∈ t, a.castSucc = j.castSucc := fun j =>
            ⟨fun h => ⟨j, Finset.mem_preimage.mpr h, rfl⟩,
              fun ⟨a, ha, heq⟩ => Fin.castSucc_inj.mp heq ▸ Finset.mem_preimage.mp ha⟩
          by_cases hlast : Fin.last k ∈ s₀
          · have hs₀_eq : s₀ = insert (Fin.last k) (t.map Fin.castSuccEmb) := by
              ext l; refine Fin.lastCases (by simp [hlast]) (fun j => by
                simp only [Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply,
                  Fin.castSucc_ne_last, false_or]; exact hmem_t j) l
            have hsum_decomp :
                ∑ l ∈ s₀, (x₀ l : ℕ) = (a : ℕ) + (M₁ + ∑ j ∈ t, (y j : ℕ)) * (d : ℕ) := by
              rw [hs₀_eq, Finset.sum_insert (by simp [Fin.castSucc_ne_last]), Finset.sum_map,
                show (x₀ (Fin.last k) : ℕ) = (a : ℕ) + M₁ * (d : ℕ) by
                  dsimp [x₀]; rw [Fin.snoc_last]; rfl,
                show ∑ j ∈ t, (x₀ (Fin.castSuccEmb j) : ℕ) = (d : ℕ) * ∑ j ∈ t, (y j : ℕ) by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by simp [x₀]]
              ring
            have ht_le : ∑ j ∈ t, (y j : ℕ) ≤ M₁ := by
              by_cases ht_ne : t.Nonempty
              · exact le_trans (hy_fs t ht_ne).1 hM_le
              · rw [Finset.not_nonempty_iff_eq_empty.mp ht_ne]; simp
            have hsub : (⟨∑ l ∈ s₀, (x₀ l : ℕ), Finset.sum_pos (fun l _ => (x₀ l).pos) hs₀⟩ : ℕ+) =
                ⟨(a : ℕ) + (M₁ + ∑ j ∈ t, (y j : ℕ)) * (d : ℕ), Nat.add_pos_left a.pos _⟩ :=
              Subtype.ext hsum_decomp
            exact ⟨hsum_decomp ▸ le_trans
                (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) hap_bd',
              hsub ▸ hap_col _ (by omega)⟩
          · have hs₀_eq : s₀ = t.map Fin.castSuccEmb := by
              ext l; refine Fin.lastCases (by simp [hlast, Fin.castSucc_ne_last]) (fun j => by
                simp only [Finset.mem_map, Fin.castSuccEmb_apply]; exact hmem_t j) l
            have ht_ne : t.Nonempty := by
              obtain ⟨l, hl⟩ := hs₀; rw [hs₀_eq] at hl
              obtain ⟨j, hj, -⟩ := Finset.mem_map.mp hl; exact ⟨j, hj⟩
            have hsum_decomp : ∑ l ∈ s₀, (x₀ l : ℕ) = (d : ℕ) * ∑ j ∈ t, (y j : ℕ) := by
              rw [hs₀_eq, Finset.sum_map, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by simp [x₀]
            obtain ⟨ht_bd, ht_col⟩ := hy_fs t ht_ne
            let q : ℕ+ := ⟨∑ j ∈ t, (y j : ℕ), Finset.sum_pos (fun j _ => (y j).pos) ht_ne⟩
            have hsub : (⟨∑ l ∈ s₀, (x₀ l : ℕ), Finset.sum_pos (fun l _ => (x₀ l).pos) hs₀⟩ : ℕ+) =
                d * q := Subtype.ext hsum_decomp
            exact ⟨hsum_decomp ▸ hscale_bd ht_bd, hsub ▸ ht_col⟩
      · have hmeq : m' col₁ = m col₁ := Function.update_of_ne hcol _ _
        refine ⟨col₁, folkman_cast_goal hmeq (x := fun j => d * y j) ?_ ?_⟩
        · intro i
          have h1 : ∑ j ∈ Finset.univ.filter (· < i), ((d * y j : ℕ+) : ℕ) =
              (d : ℕ) * ∑ j ∈ Finset.univ.filter (· < i), (y j : ℕ) := by rw [Finset.mul_sum]; rfl
          exact h1 ▸ Nat.mul_lt_mul_of_pos_left (hy_sup i) d.pos
        · intro s hs
          have hsum : ∑ j ∈ s, ((d * y j : ℕ+) : ℕ) = (d : ℕ) * ∑ j ∈ s, (y j : ℕ) := by
            rw [Finset.mul_sum]; rfl
          obtain ⟨hbd, hcol'⟩ := hy_fs s hs
          let q : ℕ+ := ⟨∑ j ∈ s, (y j : ℕ), Finset.sum_pos (fun j _ => (y j).pos) hs⟩
          have hsub : (⟨∑ j ∈ s, ((d * y j : ℕ+) : ℕ),
              Finset.sum_pos (fun j _ => (d * y j).pos) hs⟩ : ℕ+) = d * q := Subtype.ext hsum
          exact ⟨hsum ▸ hscale_bd hbd, hsub ▸ hcol'⟩

/-- Parametric quantitative Folkman-Sanders theorem: for any Van der Waerden bound function `W`
for `r`-colorings, every `r`-coloring of `ℕ+` contains a monochromatic superincreasing `m`-tuple
whose nonempty subset sums are all bounded by `folkmanStepBound W (r * m)`. -/
theorem folkman_quantitative_of_vdw_bound {r m : ℕ} {W : ℕ → ℕ}
    (hW : ∀ (k : ℕ) (c : ℕ+ → Fin r), 1 ≤ k →
      ∃ (col : Fin r) (a d : ℕ+), (a : ℕ) + (k - 1) * (d : ℕ) ≤ W k ∧
        ∀ u < k, c ⟨(a : ℕ) + u * (d : ℕ), Nat.add_pos_left a.pos _⟩ = col)
    (c : ℕ+ → Fin r) :
    ∃ (col : Fin r) (x : Fin m → ℕ+),
      (∀ i : Fin m, ∑ j ∈ Finset.univ.filter (· < i), (x j : ℕ) < (x i : ℕ)) ∧ StrictMono x ∧
      ∀ (s : Finset (Fin m)) (hs : s.Nonempty), (∑ i ∈ s, (x i : ℕ)) ≤ folkmanStepBound W (r * m) ∧
        c ⟨∑ i ∈ s, (x i : ℕ), Finset.sum_pos (fun i _ => (x i).pos) hs⟩ = col := by
  obtain ⟨col, x, hx_sup, hx_fs⟩ := folkman_multicolor_step hW (r * m) (fun _ => m) (by simp) c
  exact ⟨col, x, hx_sup, hx_sup.strictMono, hx_fs⟩

/-- Quantitative Folkman-Sanders bound instantiated with `Nat.vanDerWaerden`. -/
noncomputable def folkmanQuantitativeBound (r m : ℕ) : ℕ :=
  folkmanStepBound (Nat.vanDerWaerden r) (r * m)

/-- Base value of `folkmanQuantitativeBound` at `m = 0`. -/
@[simp, grind =]
theorem folkmanQuantitativeBound_zero_right (r : ℕ) : folkmanQuantitativeBound r 0 = 0 := by
  simp [folkmanQuantitativeBound]

private theorem vdw_pnat_bound (r k : ℕ) (hk : 1 ≤ k) (c : ℕ+ → Fin r) :
    ∃ (col : Fin r) (a d : ℕ+), (a : ℕ) + (k - 1) * (d : ℕ) ≤ Nat.vanDerWaerden r k ∧
      ∀ u < k, c ⟨(a : ℕ) + u * (d : ℕ), Nat.add_pos_left a.pos _⟩ = col := by
  have hram := (Nat.isArithProgRamsey_iff_iccOne).mp (Nat.isArithProgRamsey_vanDerWaerden r k)
  obtain ⟨col, a, d, ha, hd, hap⟩ := hram (fun x => c ⟨x.val, x.property.1⟩)
  exact ⟨col, ⟨a, ha⟩, ⟨d, hd⟩, (hap (k - 1) (by omega)).1.2, fun u hu => (hap u hu).2⟩

/-- Quantitative Folkman-Sanders finite-sums theorem with the explicit Van der Waerden bound
`folkmanQuantitativeBound r m`. -/
theorem folkman_finiteSums_quantitative (r m : ℕ) (c : ℕ+ → Fin r) :
    ∃ (col : Fin r) (x : Fin m → ℕ+),
      (∀ i : Fin m, ∑ j ∈ Finset.univ.filter (· < i), (x j : ℕ) < (x i : ℕ)) ∧ StrictMono x ∧
      ∀ (s : Finset (Fin m)) (hs : s.Nonempty),
        (∑ i ∈ s, (x i : ℕ)) ≤ folkmanQuantitativeBound r m ∧
        c ⟨∑ i ∈ s, (x i : ℕ), Finset.sum_pos (fun i _ => (x i).pos) hs⟩ = col :=
  folkman_quantitative_of_vdw_bound (fun k c' hk => vdw_pnat_bound r k hk c') c

/-- Quantitative `HasMonoFiniteSumsWithin` formulation of the Folkman-Sanders theorem. -/
theorem exists_hasMonoFiniteSumsWithin_folkman (r m : ℕ) (c : ℕ+ → Fin r) :
    ∃ col : Fin r, HasMonoFiniteSumsWithin (folkmanQuantitativeBound r m) c col m := by
  obtain ⟨col, x, -, hsm, hfs⟩ := folkman_finiteSums_quantitative r m c; exact ⟨col, x, hsm, hfs⟩

/-- Folkman-Sanders finite-sums theorem for arbitrary finite target size `m` and `r` colors. -/
theorem folkman_finiteSums_arbitraryFiniteSize (r m : ℕ) (c : ℕ+ → Fin r) :
    ∃ (col : Fin r) (x : Fin m → ℕ+), StrictMono x ∧
      ∀ (s : Finset (Fin m)) (hs : s.Nonempty),
        c ⟨∑ i ∈ s, (x i : ℕ), Finset.sum_pos (fun i _ => (x i).pos) hs⟩ = col := by
  obtain ⟨col, x, -, hsm, hfs⟩ := folkman_finiteSums_quantitative r m c
  exact ⟨col, x, hsm, fun s hs => (hfs s hs).2⟩

/-- Folkman-Sanders finite-sums theorem for any finite color type `κ`. -/
theorem folkman_finiteSums_finite {κ : Type*} [Finite κ] (m : ℕ) (c : ℕ+ → κ) :
    ∃ (col : κ) (x : Fin m → ℕ+), StrictMono x ∧
      ∀ (s : Finset (Fin m)) (hs : s.Nonempty),
        c ⟨∑ i ∈ s, (x i : ℕ), Finset.sum_pos (fun i _ => (x i).pos) hs⟩ = col := by
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  obtain ⟨col, x, hsm, hfs⟩ := folkman_finiteSums_arbitraryFiniteSize r m (e ∘ c)
  exact ⟨e.symm col, x, hsm, fun s hs => e.injective (by simpa [Function.comp] using hfs s hs)⟩

/-- Non-vacuity separation witness for `HasMonoFiniteSumsWithin`: with `m = 2`, bound `N = 3`
admits a monochromatic finite-sums configuration while `N = 2` does not. -/
theorem exists_hasMonoFiniteSumsWithin_separation :
    ∃ (c : ℕ+ → Fin 2) (col : Fin 2),
      HasMonoFiniteSumsWithin 3 c col 2 ∧ ¬ HasMonoFiniteSumsWithin 2 c col 2 := by
  refine ⟨fun _ => 0, 0, ⟨![1, 2], fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all,
    fun s _ => ⟨by
      have hsub : ∑ i ∈ s, ((![(1 : ℕ+), 2] i : ℕ+) : ℕ) ≤
          ∑ i : Fin 2, ((![(1 : ℕ+), 2] i : ℕ+) : ℕ) :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      simpa using hsub, rfl⟩⟩, ?_⟩
  rintro ⟨x, hsm, hx⟩
  have h01 : (x 0 : ℕ) < (x 1 : ℕ) := hsm (by decide : (0 : Fin 2) < 1)
  have hbd := (hx Finset.univ Finset.univ_nonempty).1
  simp only [Fin.sum_univ_two] at hbd; have := (x 0).pos; omega

/-! ### Section 3: Deuber `(m, p, c)`-Sets and Partition Regularity -/

/-- The Deuber `(m, p, c)`-set generated by `y : Fin m → ℕ+`: all positive integers of the form
`c · y i + ∑_{j > i} λ j · y j` with `|λ j| ≤ p`. -/
def mpcSet (m p : ℕ) (c : ℕ+) (y : Fin m → ℕ+) : Set ℕ+ :=
  {z : ℕ+ | ∃ (i : Fin m) (lam : Fin m → ℤ), (∀ j, i < j → |lam j| ≤ p) ∧
    (z : ℤ) = (c : ℤ) * (y i : ℤ) + ∑ j ∈ Finset.Ioi i, lam j * (y j : ℤ)}

/-- Unfolding equality for `mpcSet`. -/
theorem mpcSet_def (m p : ℕ) (c : ℕ+) (y : Fin m → ℕ+) :
    mpcSet m p c y = {z : ℕ+ | ∃ (i : Fin m) (lam : Fin m → ℤ), (∀ j, i < j → |lam j| ≤ p) ∧
      (z : ℤ) = (c : ℤ) * (y i : ℤ) + ∑ j ∈ Finset.Ioi i, lam j * (y j : ℤ)} := by
  unfold mpcSet; rfl

/-- Membership characterization for `mpcSet`. -/
theorem mem_mpcSet_iff {m p : ℕ} {c : ℕ+} {y : Fin m → ℕ+} {z : ℕ+} :
    z ∈ mpcSet m p c y ↔ ∃ (i : Fin m) (lam : Fin m → ℤ), (∀ j, i < j → |lam j| ≤ p) ∧
      (z : ℤ) = (c : ℤ) * (y i : ℤ) + ∑ j ∈ Finset.Ioi i, lam j * (y j : ℤ) := by
  rw [mpcSet_def]; rfl

/-- `IsMPCSet m p c S` asserts that `S` contains a Deuber `(m, p, c)`-set. -/
def IsMPCSet (m p : ℕ) (c : ℕ+) (S : Set ℕ+) : Prop := ∃ y : Fin m → ℕ+, mpcSet m p c y ⊆ S

/-- Unfolding equality for `IsMPCSet`. -/
theorem isMPCSet_def (m p : ℕ) (c : ℕ+) (S : Set ℕ+) :
    IsMPCSet m p c S = ∃ y : Fin m → ℕ+, mpcSet m p c y ⊆ S := by unfold IsMPCSet; rfl

/-- Characterization of `IsMPCSet`. -/
theorem isMPCSet_iff {m p : ℕ} {c : ℕ+} {S : Set ℕ+} :
    IsMPCSet m p c S ↔ ∃ y : Fin m → ℕ+, mpcSet m p c y ⊆ S := by rw [isMPCSet_def]

/-- Monotonicity of `IsMPCSet` under set inclusion. -/
theorem IsMPCSet.mono {m p : ℕ} {c : ℕ+} {S T : Set ℕ+} (hST : S ⊆ T) (hS : IsMPCSet m p c S) :
    IsMPCSet m p c T := by obtain ⟨y, hy⟩ := hS; exact ⟨y, hy.trans hST⟩

/-- Every `(m, p, c)`-set with `1 ≤ m` is nonempty. -/
theorem mpcSet_nonempty {m p : ℕ} (hm : 1 ≤ m) (c : ℕ+) (y : Fin m → ℕ+) :
    (mpcSet m p c y).Nonempty := ⟨c * y ⟨0, hm⟩, ⟨0, hm⟩, fun _ => 0, fun _ _ => by simp, by simp⟩

/-- The whole set `Set.univ` contains an `(m, p, c)`-set for all `m, p, c`. -/
theorem isMPCSet_univ (m p : ℕ) (c : ℕ+) : IsMPCSet m p c Set.univ :=
    ⟨fun _ => 1, Set.subset_univ _⟩

/-- The empty set contains no `(m, p, c)`-set when `1 ≤ m`. -/
theorem not_isMPCSet_empty {m p : ℕ} (hm : 1 ≤ m) (c : ℕ+) : ¬ IsMPCSet m p c ∅ := by
  rintro ⟨y, hy⟩; obtain ⟨z, hz⟩ := mpcSet_nonempty hm c y; exact hy hz

/-- Non-vacuity separation witness for `IsMPCSet`: the even positive integers contain a
`(2, 1, 1)`-set whereas the odd positive integers do not. -/
theorem exists_nontrivial_isMPCSet_separation :
    IsMPCSet 2 1 1 {n : ℕ+ | Even (n : ℕ)} ∧ ¬ IsMPCSet 2 1 1 {n : ℕ+ | Odd (n : ℕ)} := by
  have hIoi : Finset.Ioi (0 : Fin 2) = {1} := by ext j; fin_cases j <;> simp
  refine ⟨⟨fun _ => 2, ?_⟩, ?_⟩
  · rintro z ⟨i, lam, -, hzeq⟩
    have h2 : (2 : ℤ) ∣ (z : ℤ) := by
      rw [hzeq]; exact dvd_add (by simp)
        (Finset.dvd_sum fun _ _ => dvd_mul_of_dvd_right (by simp) _)
    rcases h2 with ⟨k, hk⟩; exact ⟨k.toNat, by omega⟩
  · rintro ⟨y, hy⟩
    have h0 : Odd (y 0 : ℕ) := hy ⟨0, fun _ => 0, fun _ _ => by simp, by simp⟩
    have h1 : Odd (y 1 : ℕ) := hy ⟨1, fun _ => 0, fun _ _ => by simp, by simp⟩
    have h01 : Odd ((y 0 + y 1 : ℕ+) : ℕ) := hy ⟨0, fun _ => 1, fun _ _ => by simp, by simp [hIoi]⟩
    exact (Nat.not_odd_iff_even.mpr (h0.add_odd h1)) (by simpa using h01)

private def IsPositiveMPCGen (m p : ℕ) (c : ℕ+) (y : Fin m → ℕ+) : Prop :=
  ∀ (i : Fin m) (lam : Fin m → ℤ), (∀ j, i < j → |lam j| ≤ p) →
    0 < (c : ℤ) * (y i : ℤ) + ∑ j ∈ Finset.Ioi i, lam j * (y j : ℤ)

private theorem mpc_cast_goal {m₁ m₂ p N k : ℕ} {c : ℕ+} {χ : ℕ+ → Fin k} {col : Fin k}
    (h : m₁ = m₂) {y : Fin m₁ → ℕ+} (hbd : ∀ i, (y i : ℕ) ≤ N)
    (hpos : IsPositiveMPCGen m₁ p c y) (hmono : mpcSet m₁ p c y ⊆ χ ⁻¹' {col}) :
    ∃ y' : Fin m₂ → ℕ+, (∀ i, (y' i : ℕ) ≤ N) ∧ IsPositiveMPCGen m₂ p c y' ∧
      mpcSet m₂ p c y' ⊆ χ ⁻¹' {col} := by subst h; exact ⟨y, hbd, hpos, hmono⟩

private theorem mpc_scale_pos_mono {m p k : ℕ} {c s : ℕ+} {y : Fin m → ℕ+}
    {χ : ℕ+ → Fin k} {col : Fin k} (hpos : IsPositiveMPCGen m p c y)
    (hmono : mpcSet m p c y ⊆ (fun t => χ (s * t)) ⁻¹' {col}) :
    IsPositiveMPCGen m p c (fun j => s * y j) ∧
      mpcSet m p c (fun j => s * y j) ⊆ χ ⁻¹' {col} := by
  have hs_pos : (0 : ℤ) < (s : ℤ) := by exact_mod_cast s.pos
  have hfac : ∀ (i : Fin m) (lam : Fin m → ℤ),
      (c : ℤ) * ((s * y i : ℕ+) : ℤ) + ∑ j ∈ Finset.Ioi i, lam j * ((s * y j : ℕ+) : ℤ) =
        (s : ℤ) * ((c : ℤ) * (y i : ℤ) + ∑ j ∈ Finset.Ioi i, lam j * (y j : ℤ)) := fun i lam => by
    rw [mul_add, Finset.mul_sum]; congr 1
    · push_cast; ring
    · exact Finset.sum_congr rfl fun j _ => by push_cast; ring
  refine ⟨fun i lam hlam => hfac i lam ▸ mul_pos hs_pos (hpos i lam hlam), ?_⟩
  rintro w ⟨i, lam, hlam, hw⟩; rw [hfac] at hw
  set inner : ℤ := (c : ℤ) * (y i : ℤ) + ∑ j ∈ Finset.Ioi i, lam j * (y j : ℤ)
  have hinner_pos : 0 < inner := hpos i lam hlam
  let q : ℕ+ := ⟨inner.toNat, by omega⟩
  have hq_cast : (q : ℤ) = inner := Int.toNat_of_nonneg hinner_pos.le
  have hcoe : ((w : ℕ) : ℤ) = (((s * q : ℕ+) : ℕ) : ℤ) := by rw [hw, ← hq_cast]; push_cast; ring
  rw [Subtype.ext (by exact_mod_cast hcoe : (w : ℕ) = ((s * q : ℕ+) : ℕ))]
  exact hmono ⟨i, lam, hlam, hq_cast⟩

private theorem exists_bounded_mono_mpcSet {k : ℕ} (p : ℕ) (c : ℕ+) :
    ∀ (S : ℕ) (m : Fin k → ℕ), (∑ r : Fin k, m r) = S →
      ∃ N : ℕ, 1 ≤ N ∧ ∀ χ : ℕ+ → Fin k,
        ∃ (col : Fin k) (y : Fin (m col) → ℕ+), (∀ i, (y i : ℕ) ≤ N) ∧
          IsPositiveMPCGen (m col) p c y ∧ mpcSet (m col) p c y ⊆ χ ⁻¹' {col} := by
  classical
  intro S
  induction S with
  | zero =>
    intro m hm
    refine ⟨1, le_rfl, fun χ => ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact Fin.elim0 (χ 1)
    · let col : Fin k := ⟨0, hk⟩
      have hm0 : m col = 0 := by
        have := Finset.single_le_sum (f :=
          m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ col); omega
      exact ⟨col, fun i => (hm0 ▸ i).elim0, fun i => (hm0 ▸ i).elim0,
        fun i => (hm0 ▸ i).elim0, fun _ ⟨i, _⟩ => (hm0 ▸ i).elim0⟩
  | succ S ih =>
    intro m hm
    by_cases hzero : ∃ col : Fin k, m col = 0
    · obtain ⟨col, hm0⟩ := hzero
      exact ⟨1, le_rfl, fun _ => ⟨col, fun i => (hm0 ▸ i).elim0, fun i => (hm0 ▸ i).elim0,
        fun i => (hm0 ▸ i).elim0, fun _ ⟨i, _⟩ => (hm0 ▸ i).elim0⟩⟩
    · push Not at hzero
      choose N_r _ hN_r using fun r : Fin k =>
        ih (Function.update m r (m r - 1)) (sum_update_sub_one hm (hzero r))
      let M : ℕ := max 1 (Finset.univ.sup N_r); let m_max : ℕ := Finset.univ.sup m
      let B : ℕ := p * m_max * M; let K : ℕ := max 2 (2 * B + 1); let W : ℕ := Nat.vanDerWaerden k K
      refine ⟨max W ((c : ℕ) * W * M + 1), by omega, fun χ => ?_⟩
      obtain ⟨col₀, a, d, hap_bd, hap_col⟩ := vdw_pnat_bound k K (by omega) (fun t => χ (c * t))
      have hd_le_W : (d : ℕ) ≤ W := by
        have := Nat.le_mul_of_pos_left (d : ℕ) (by omega : 0 < K - 1); omega
      obtain ⟨col₁, z, hz_bd, hz_pos, hz_mono⟩ := hN_r col₀ (fun t => χ (c * d * t))
      have hz_le_M : ∀ i, (z i : ℕ) ≤ M := fun i =>
        le_trans (hz_bd i) (le_trans (Finset.le_sup (f := N_r) (Finset.mem_univ col₀))
          (le_max_right 1 _))
      have hscaled := mpc_scale_pos_mono (s := c * d) hz_pos (by simpa [mul_assoc] using hz_mono)
      by_cases hcol : col₁ = col₀
      · subst hcol
        have hk'_eq : Function.update m col₁ (m col₁ - 1) col₁ + 1 = m col₁ := by
          have := hzero col₁; rw [Function.update_self]; omega
        generalize hk'_def : Function.update m col₁ (m col₁ - 1) col₁ = k' at *
        let y₀_head : ℕ+ := ⟨(a : ℕ) + B * (d : ℕ), Nat.add_pos_left a.pos _⟩
        let y₀ : Fin (k' + 1) → ℕ+ := Fin.cons y₀_head (fun j : Fin k' => c * d * z j)
        have hbound_sum : ∀ (lam : Fin k' → ℤ), (∀ j, |lam j| ≤ p) →
            |∑ j : Fin k', lam j * (z j : ℤ)| ≤ (B : ℤ) := fun lam hlam =>
          calc |∑ j : Fin k', lam j * (z j : ℤ)|
              ≤ ∑ j : Fin k', |lam j * (z j : ℤ)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j : Fin k', (p : ℤ) * (M : ℤ) := Finset.sum_le_sum fun j _ => by
                rw [abs_mul, abs_of_nonneg (a := ((z j : ℕ) : ℤ)) (Nat.cast_nonneg _)]
                exact mul_le_mul (hlam j) (by exact_mod_cast hz_le_M j)
                  (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            _ = (k' : ℤ) * ((p : ℤ) * (M : ℤ)) := by simp
            _ ≤ (m_max : ℤ) * ((p : ℤ) * (M : ℤ)) := by
                have h1 : m col₁ ≤ m_max := Finset.le_sup (f := m) (Finset.mem_univ col₁)
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k' ≤ m_max))
                  (by positivity)
            _ = (B : ℤ) := by push_cast [B]; ring
        have hhead_step : ∀ (lam : Fin (k' + 1) → ℤ),
            (∀ j, (0 : Fin (k' + 1)) < j → |lam j| ≤ p) →
            (0 < (c : ℤ) * (y₀ 0 : ℤ) + ∑ j ∈ Finset.Ioi (0 : Fin (k' + 1)), lam j * (y₀ j : ℤ)) ∧
            ∀ (w : ℕ+), (w : ℤ) = (c : ℤ) * (y₀ 0 : ℤ) +
              ∑ j ∈ Finset.Ioi (0 : Fin (k' + 1)), lam j * (y₀ j : ℤ) → χ w = col₁ := by
          intro lam hlam
          have hIoi : Finset.Ioi (0 : Fin (k' + 1)) = Finset.univ.map (Fin.succEmb k') := by
            ext j; refine Fin.cases (by simp [Fin.succEmb]) (fun _ => by simp [Fin.succEmb]) j
          rw [hIoi, Finset.sum_map]
          set S_lam : ℤ := ∑ j : Fin k', lam j.succ * (z j : ℤ)
          have hS_abs := hbound_sum (fun j => lam j.succ) (fun j => hlam j.succ (Fin.succ_pos j))
          have hS_ge : -(B : ℤ) ≤ S_lam := (abs_le.mp hS_abs).1
          have hS_le : S_lam ≤ (B : ℤ) := (abs_le.mp hS_abs).2
          have hfac : (c : ℤ) * (y₀ 0 : ℤ) +
              ∑ j : Fin k', lam ((Fin.succEmb k') j) * (y₀ ((Fin.succEmb k') j) : ℤ) =
              (c : ℤ) * ((a : ℤ) + ((B : ℤ) + S_lam) * (d : ℤ)) := by
            have hpull : ∑ j : Fin k', lam ((Fin.succEmb k') j) * (y₀ ((Fin.succEmb k') j) : ℤ) =
                (c : ℤ) * (d : ℤ) * S_lam := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by
                simp only [Fin.succEmb, Function.Embedding.coeFn_mk, y₀, Fin.cons_succ,
                  PNat.mul_coe,
                  Nat.cast_mul]; ring
            have hhead_val : ((y₀ 0 : ℕ+) : ℤ) = (a : ℤ) + (B : ℤ) * (d : ℤ) := by
              change (((a : ℕ) + B * (d : ℕ) : ℕ) : ℤ) = _; push_cast; ring
            rw [hpull, hhead_val]; ring
          rw [hfac]
          have ha_pos : (0 : ℤ) < (a : ℤ) := by exact_mod_cast a.pos
          have hc_pos : (0 : ℤ) < (c : ℤ) := by exact_mod_cast c.pos
          have hd_pos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast d.pos
          have hBS_nonneg : 0 ≤ (B : ℤ) + S_lam := by linarith
          refine ⟨mul_pos hc_pos (by nlinarith), fun w hw => ?_⟩
          let u : ℕ := ((B : ℤ) + S_lam).toNat
          have hu_cast : (u : ℤ) = (B : ℤ) + S_lam := Int.toNat_of_nonneg hBS_nonneg
          have hu_lt : u < K := by
            have : u ≤ 2 * B := by exact_mod_cast (by linarith : (u : ℤ) ≤ 2 * (B : ℤ))
            omega
          have hcoe : ((w : ℕ) : ℤ) = (((c : ℕ) * ((a : ℕ) + u * (d : ℕ)) : ℕ) : ℤ) := by
            rw [hw, ← hu_cast]; push_cast; ring
          have hw_eq : w = c * ⟨(a : ℕ) + u * (d : ℕ), Nat.add_pos_left a.pos _⟩ :=
            Subtype.ext (by exact_mod_cast hcoe)
          rw [hw_eq]; exact hap_col u hu_lt
        have htail_Ioi : ∀ i' : Fin k',
            Finset.Ioi i'.succ = (Finset.Ioi i').map (Fin.succEmb k') := fun i' => by
          ext j; refine Fin.cases (by simp [Fin.succEmb])
            (fun j' => by simp [Fin.succEmb, Fin.succ_lt_succ_iff]) j
        refine ⟨col₁, mpc_cast_goal hk'_eq (y := y₀) ?_ ?_ ?_⟩
        · intro i; refine Fin.cases ?_ (fun j => by
            simp only [y₀, Fin.cons_succ, PNat.mul_coe]
            exact le_trans (Nat.le_succ_of_le (Nat.mul_le_mul
              (Nat.mul_le_mul_left (c : ℕ) hd_le_W) (hz_le_M j))) (le_max_right _ _)) i
          change (a : ℕ) + B * (d : ℕ) ≤ max W ((c : ℕ) * W * M + 1)
          exact le_trans (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
            hap_bd) (le_max_left _ _)
        · intro i; refine Fin.cases (fun lam hlam => (hhead_step lam hlam).1) (fun i' lam hlam => by
            rw [htail_Ioi, Finset.sum_map]
            simpa [y₀, Fin.succEmb] using hscaled.1 i' (fun j => lam j.succ)
              (fun j hj => hlam j.succ (Fin.succ_lt_succ_iff.mpr hj))) i
        · rintro w ⟨i, lam, hlam, hw⟩
          refine Fin.cases (motive := fun i => (∀ j, i < j → |lam j| ≤ p) →
            (w : ℤ) = (c : ℤ) * (y₀ i : ℤ) + ∑ j ∈ Finset.Ioi i, lam j * (y₀ j : ℤ) →
            χ w = col₁) (fun hlam' hw' => (hhead_step lam hlam').2 w hw') (fun i' hlam' hw' => by
              rw [htail_Ioi, Finset.sum_map] at hw'
              exact hscaled.2 ⟨i', fun j => lam j.succ,
                fun j hj => hlam' j.succ (Fin.succ_lt_succ_iff.mpr hj),
                by simpa [y₀, Fin.succEmb] using hw'⟩) i hlam hw
      · refine ⟨col₁, mpc_cast_goal (Function.update_of_ne hcol _ _)
          (y := fun j => c * d * z j) (fun i => by
            simpa [PNat.mul_coe] using le_trans (Nat.le_succ_of_le (Nat.mul_le_mul
              (Nat.mul_le_mul_left (c : ℕ) hd_le_W) (hz_le_M i))) (le_max_right _ _))
          hscaled.1 hscaled.2⟩

/-- Deuber's `(m, p, c)`-set partition regularity theorem with positivity guarantee. -/
theorem exists_mono_mpcSet_pos {κ : Type*} [Finite κ]
    (m p : ℕ) (c : ℕ+) (χ : ℕ+ → κ) :
    ∃ (col : κ) (y : Fin m → ℕ+),
      (∀ (i : Fin m) (lam : Fin m → ℤ), (∀ j, i < j → |lam j| ≤ p) →
        0 < (c : ℤ) * (y i : ℤ) + ∑ j ∈ Finset.Ioi i, lam j * (y j : ℤ)) ∧
      mpcSet m p c y ⊆ χ ⁻¹' {col} := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  obtain ⟨N, -, hN⟩ := exists_bounded_mono_mpcSet (k := k) p c (k * m) (fun _ => m) (by simp)
  obtain ⟨col, y, -, hy_pos, hy_mono⟩ := hN (e ∘ χ)
  exact ⟨e.symm col, y, hy_pos, fun z hz => e.injective (by simpa using (hy_mono hz : e (χ z) =
    col))⟩

/-- Deuber's `(m, p, c)`-set partition regularity theorem: every finite coloring of `ℕ+` contains
a monochromatic `(m, p, c)`-set. -/
theorem exists_mono_mpcSet {κ : Type*} [Finite κ]
    (m p : ℕ) (c : ℕ+) (χ : ℕ+ → κ) :
    ∃ (col : κ) (y : Fin m → ℕ+), mpcSet m p c y ⊆ χ ⁻¹' {col} := by
  obtain ⟨col, y, -, hy_mono⟩ := exists_mono_mpcSet_pos m p c χ; exact ⟨col, y, hy_mono⟩

/-! ### Section 4: Rado's Columns Condition, Matrix Necessity, and Single-Equation Theorem -/

/-- A matrix `A : Matrix m n R` is partition regular over `ℕ+` if every finite coloring of `ℕ+`
admits a monochromatic positive integer vector `x : n → ℕ+` with `A *ᵥ x = 0`. -/
def IsPartitionRegularMatrix {m n R : Type*} [Semiring R] [Fintype n] (A : Matrix m n R) : Prop :=
  ∀ (κ : Type) [Finite κ] [Nonempty κ] (χ : ℕ+ → κ),
    ∃ (col : κ) (x : n → ℕ+), (∀ j, χ (x j) = col) ∧ A.mulVec (fun j => (x j : R)) = 0

/-- Unfolding equality for `IsPartitionRegularMatrix`. -/
theorem isPartitionRegularMatrix_def {m n R : Type*} [Semiring R] [Fintype n]
    (A : Matrix m n R) :
    IsPartitionRegularMatrix A = ∀ (κ : Type) [Finite κ] [Nonempty κ] (χ : ℕ+ → κ),
      ∃ (col : κ) (x : n → ℕ+), (∀ j, χ (x j) = col) ∧ A.mulVec (fun j => (x j : R)) = 0 := by
  unfold IsPartitionRegularMatrix; rfl

/-- Characterization of `IsPartitionRegularMatrix`. -/
theorem isPartitionRegularMatrix_iff {m n R : Type*} [Semiring R] [Fintype n]
    {A : Matrix m n R} :
    IsPartitionRegularMatrix A ↔ ∀ (κ : Type) [Finite κ] [Nonempty κ] (χ : ℕ+ → κ),
      ∃ (col : κ) (x : n → ℕ+), (∀ j, χ (x j) = col) ∧ A.mulVec (fun j => (x j : R)) = 0 := by
  rw [isPartitionRegularMatrix_def]

/-- A single homogeneous linear equation `∑ j, c j · x j = 0` is partition regular over `ℕ+` if
every finite coloring of `ℕ+` admits a monochromatic positive solution. -/
def IsPartitionRegularEquation {n : Type*} [Fintype n] (c : n → ℤ) : Prop :=
  ∀ (κ : Type) [Finite κ] [Nonempty κ] (χ : ℕ+ → κ),
    ∃ (col : κ) (x : n → ℕ+), (∀ j, χ (x j) = col) ∧ ∑ j, c j * (x j : ℤ) = 0

/-- Unfolding equality for `IsPartitionRegularEquation`. -/
theorem isPartitionRegularEquation_def {n : Type*} [Fintype n] (c : n → ℤ) :
    IsPartitionRegularEquation c = ∀ (κ : Type) [Finite κ] [Nonempty κ] (χ : ℕ+ → κ),
      ∃ (col : κ) (x : n → ℕ+), (∀ j, χ (x j) = col) ∧ ∑ j, c j * (x j : ℤ) = 0 := by
  unfold IsPartitionRegularEquation; rfl

/-- Characterization of `IsPartitionRegularEquation`. -/
theorem isPartitionRegularEquation_iff {n : Type*} [Fintype n] {c : n → ℤ} :
    IsPartitionRegularEquation c ↔ ∀ (κ : Type) [Finite κ] [Nonempty κ] (χ : ℕ+ → κ),
      ∃ (col : κ) (x : n → ℕ+), (∀ j, χ (x j) = col) ∧ ∑ j, c j * (x j : ℤ) = 0 := by
  rw [isPartitionRegularEquation_def]

/-- Rado's columns condition over a semiring `K`: an ordered partition `B : Fin t → Finset n`
into nonempty pairwise disjoint blocks covering `n` whose block column sums lie in the `K`-span
of columns from strictly earlier blocks. -/
def SatisfiesColumnsCondition {m n K : Type*} [Semiring K] (A : Matrix m n K) : Prop :=
  ∃ (t : ℕ) (B : Fin t → Finset n), (∀ s, (B s).Nonempty) ∧
    (∀ s₁ s₂, s₁ ≠ s₂ → Disjoint (B s₁) (B s₂)) ∧ (∀ j : n, ∃ s, j ∈ B s) ∧
    ∀ s : Fin t, (∑ j ∈ B s, A.col j) ∈
      Submodule.span K {v : m → K | ∃ u < s, ∃ j ∈ B u, A.col j = v}

/-- Unfolding equality for `SatisfiesColumnsCondition`. -/
theorem satisfiesColumnsCondition_def {m n K : Type*} [Semiring K] (A : Matrix m n K) :
    SatisfiesColumnsCondition A = (∃ (t : ℕ) (B : Fin t → Finset n), (∀ s, (B s).Nonempty) ∧
      (∀ s₁ s₂, s₁ ≠ s₂ → Disjoint (B s₁) (B s₂)) ∧ (∀ j : n, ∃ s, j ∈ B s) ∧
      ∀ s : Fin t, (∑ j ∈ B s, A.col j) ∈
        Submodule.span K {v : m → K | ∃ u < s, ∃ j ∈ B u, A.col j = v}) := by
  unfold SatisfiesColumnsCondition; rfl

/-- Characterization of `SatisfiesColumnsCondition`. -/
theorem satisfiesColumnsCondition_iff {m n K : Type*} [Semiring K] {A : Matrix m n K} :
    SatisfiesColumnsCondition A ↔ ∃ (t : ℕ) (B : Fin t → Finset n), (∀ s, (B s).Nonempty) ∧
      (∀ s₁ s₂, s₁ ≠ s₂ → Disjoint (B s₁) (B s₂)) ∧ (∀ j : n, ∃ s, j ∈ B s) ∧
      ∀ s : Fin t, (∑ j ∈ B s, A.col j) ∈
        Submodule.span K {v : m → K | ∃ u < s, ∃ j ∈ B u, A.col j = v} := by
  rw [satisfiesColumnsCondition_def]

/-- Rado's columns condition for an integer matrix, evaluated over `ℚ`. -/
def SatisfiesColumnsConditionInt {m n : Type*} (A : Matrix m n ℤ) : Prop :=
  SatisfiesColumnsCondition (A.map (Int.cast : ℤ → ℚ))

/-- Unfolding equality for `SatisfiesColumnsConditionInt`. -/
theorem satisfiesColumnsConditionInt_def {m n : Type*} (A : Matrix m n ℤ) :
    SatisfiesColumnsConditionInt A = SatisfiesColumnsCondition (A.map (Int.cast : ℤ → ℚ)) := by
  unfold SatisfiesColumnsConditionInt; rfl

/-- Characterization of `SatisfiesColumnsConditionInt`. -/
@[simp, grind =]
theorem satisfiesColumnsConditionInt_iff {m n : Type*} {A : Matrix m n ℤ} :
    SatisfiesColumnsConditionInt A ↔ SatisfiesColumnsCondition (A.map (Int.cast : ℤ → ℚ)) := by
  rw [satisfiesColumnsConditionInt_def]

/-- Equivalent formulation separating the zero-sum head block `B 0` from the span condition on
subsequent blocks `B s` (`0 < s`). -/
theorem satisfiesColumnsCondition_iff_head_zero_and_tail_span
    {m n K : Type*} [Semiring K] (A : Matrix m n K) :
    SatisfiesColumnsCondition A ↔ ∃ (t : ℕ) (B : Fin t → Finset n), (∀ s, (B s).Nonempty) ∧
      (∀ s₁ s₂, s₁ ≠ s₂ → Disjoint (B s₁) (B s₂)) ∧ (∀ j : n, ∃ s, j ∈ B s) ∧
      (∀ ht : 0 < t, ∑ j ∈ B ⟨0, ht⟩, A.col j = 0) ∧
      (∀ s : Fin t, 0 < s.val → (∑ j ∈ B s, A.col j) ∈
        Submodule.span K {v : m → K | ∃ u < s, ∃ j ∈ B u, A.col j = v}) := by
  constructor
  · rintro ⟨t, B, hne, hdisj, hcov, hspan⟩
    refine ⟨t, B, hne, hdisj, hcov, fun ht => ?_, fun s _ => hspan s⟩
    have h0 := hspan ⟨0, ht⟩
    have hempty : {v : m → K | ∃ u < (⟨0, ht⟩ : Fin t), ∃ j ∈ B u, A.col j = v} = ∅ := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      rintro u ⟨hu, -⟩; exact Nat.not_lt_zero u.val hu
    rw [hempty, Submodule.span_empty, Submodule.mem_bot] at h0; exact h0
  · rintro ⟨t, B, hne, hdisj, hcov, hhead, htail⟩
    refine ⟨t, B, hne, hdisj, hcov, fun s => ?_⟩
    rcases Nat.eq_zero_or_pos s.val with hs0 | hs_pos
    · have ht : 0 < t := Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt
      rw [show s = ⟨0, ht⟩ from Fin.ext hs0, hhead ht]; exact Submodule.zero_mem _
    · exact htail s hs_pos

private theorem satisfiesColumnsCondition_of_submatrix_equiv {m n n' K : Type*} [Semiring K]
    (A : Matrix m n K) (e : n' ≃ n) (h : SatisfiesColumnsCondition (A.submatrix id e)) :
    SatisfiesColumnsCondition A := by
  obtain ⟨t, B, hne, hdisj, hcov, hspan⟩ := h
  let B' : Fin t → Finset n := fun s => (B s).map e.toEmbedding
  have hcol_eq : ∀ j' : n', (A.submatrix id e).col j' = A.col (e j') := fun _ => rfl
  refine ⟨t, B', fun s => (hne s).map, fun s₁ s₂ hne' => Finset.disjoint_left.mpr fun j h1 h2 => ?_,
    fun j => by obtain ⟨s, hs⟩ := hcov (e.symm j)
                exact ⟨s, Finset.mem_map.mpr ⟨e.symm j, hs, e.apply_symm_apply j⟩⟩, fun s => ?_⟩
  · obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_map.mp h1; obtain ⟨j₂, hj₂, heq⟩ := Finset.mem_map.mp h2
    have hjj : j₁ = j₂ := e.injective heq.symm
    subst hjj; exact Finset.disjoint_left.mp (hdisj s₁ s₂ hne') hj₁ hj₂
  · have hsum : ∑ j ∈ B' s, A.col j = ∑ j' ∈ B s, (A.submatrix id e).col j' := by
      simp only [B', Finset.sum_map, Equiv.coe_toEmbedding]; rfl
    have hset : {v : m → K | ∃ u < s, ∃ j ∈ B' u, A.col j = v} =
        {v : m → K | ∃ u < s, ∃ j' ∈ B u, (A.submatrix id e).col j' = v} := by
      ext v; simp only [Set.mem_ofPred_eq, B', Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨u, hu, _, ⟨j', hj', rfl⟩, hv⟩ => ⟨u, hu, j', hj', (hcol_eq j').trans hv⟩,
        fun ⟨u, hu, j', hj', hv⟩ => ⟨u, hu, e j', ⟨j', hj', rfl⟩, (hcol_eq j').symm.trans hv⟩⟩
    rw [hsum, hset]; exact hspan s

/-- Column-permutation invariance of `SatisfiesColumnsCondition`. -/
theorem satisfiesColumnsCondition_submatrix_equiv {m n n' K : Type*} [Semiring K]
    (A : Matrix m n K) (e : n' ≃ n) :
    SatisfiesColumnsCondition (A.submatrix id e) ↔ SatisfiesColumnsCondition A :=
  ⟨satisfiesColumnsCondition_of_submatrix_equiv A e, fun h =>
    satisfiesColumnsCondition_of_submatrix_equiv (A.submatrix id e) e.symm
      (by rwa [show (A.submatrix id e).submatrix id e.symm =
        A by ext i j; simp [Matrix.submatrix]])⟩

/-- Nonzero scalar invariance of `SatisfiesColumnsCondition` over a field. -/
theorem satisfiesColumnsCondition_smul {m n K : Type*} [Field K]
    (A : Matrix m n K) {c : K} (hc : c ≠ 0) :
    SatisfiesColumnsCondition (c • A) ↔ SatisfiesColumnsCondition A := by
  have himp : ∀ (M : Matrix m n K) (α : K),
      SatisfiesColumnsCondition M → SatisfiesColumnsCondition (α • M) := by
    intro M α ⟨t, B, hne, hdisj, hcov, hspan⟩
    refine ⟨t, B, hne, hdisj, hcov, fun s => ?_⟩
    have hsum : ∑ j ∈ B s, (α • M).col j = α • ∑ j ∈ B s, M.col j := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ => by ext i; simp [Matrix.col]
    rw [hsum]
    refine Submodule.span_induction (p := fun w _ =>
      α • w ∈ Submodule.span K {v : m → K | ∃ u < s, ∃ j ∈ B u, (α • M).col j = v})
      ?_ (by simp) (fun _ _ _ _ hx hy => by rw [smul_add]; exact Submodule.add_mem _ hx hy)
      (fun r _ _ hx => by rw [smul_comm]; exact Submodule.smul_mem _ r hx) (hspan s)
    rintro v ⟨u, hu, j, hj, rfl⟩
    exact Submodule.subset_span ⟨u, hu, j, hj, by ext i; simp [Matrix.col]⟩
  exact ⟨fun h => by simpa [inv_smul_smul₀ hc] using himp (c • A) c⁻¹ h, himp A c⟩

private theorem pAdic_decomp_aux (p : ℕ) (hp : 2 ≤ p) (x : ℕ+) :
    let v := padicValNat p (x : ℕ); let q := (x : ℕ) / p ^ v
    (x : ℕ) = q * p ^ v ∧ ¬ p ∣ q ∧ 0 < q % p ∧ q % p < p := by
  intro v q
  have hmul : (x : ℕ).divMaxPow p * p ^ v = (x : ℕ) :=
    Nat.divMaxPow_mul_pow_padicValNat p (x : ℕ)
  have hq_eq : q = (x : ℕ).divMaxPow p := by
    dsimp [q]; conv_lhs => rw [← hmul]
    exact Nat.mul_div_cancel _ (Nat.pow_pos (by omega))
  have hnotdvd : ¬ p ∣ q := fun ⟨r, hr⟩ => by
    have hdvd_pow : p ^ (v + 1) ∣ (x : ℕ) := ⟨r, by rw [← hmul, ← hq_eq, hr, pow_succ]; ring⟩
    have hle := (Nat.pow_dvd_iff_le_multiplicity (by omega : p ≠ 1) x.ne_zero).mp hdvd_pow
    rw [← Nat.padicValNat_def] at hle; omega
  exact ⟨by rw [hq_eq, hmul], hnotdvd,
    Nat.pos_of_ne_zero (fun h0 => hnotdvd (Nat.dvd_of_mod_eq_zero h0)), Nat.mod_lt q (by omega)⟩

/-- The base-`p` leading-digit `(p - 1)`-coloring of `ℕ+`, sending `x` to the last nonzero base-`p`
digit `(x / p^(v_p(x))) % p - 1`. -/
def pAdicLeadingDigitColoring (p : ℕ) (hp : 2 ≤ p) (x : ℕ+) : Fin (p - 1) :=
  ⟨(((x : ℕ) / p ^ padicValNat p (x : ℕ)) % p) - 1, by
    obtain ⟨-, -, hpos, hlt⟩ := pAdic_decomp_aux p hp x; omega⟩

/-- Decomposition characterization of `pAdicLeadingDigitColoring`: every `x : ℕ+` decomposes as
`q · p^v` with `p ∤ q` and `q % p = col + 1`. -/
theorem exists_pow_mul_eq_of_pAdicLeadingDigitColoring (p : ℕ) (hp : 2 ≤ p) (x : ℕ+) :
    ∃ (v q : ℕ), (x : ℕ) = q * p ^ v ∧ ¬ p ∣ q ∧
      q % p = (pAdicLeadingDigitColoring p hp x).val + 1 := by
  obtain ⟨hmul, hndvd, hpos, -⟩ := pAdic_decomp_aux p hp x
  exact ⟨padicValNat p (x : ℕ), (x : ℕ) / p ^ padicValNat p (x : ℕ), hmul, hndvd,
    by change _ % p = (_ % p - 1) + 1; omega⟩

private theorem exists_int_separating_functional {m n : Type*} [Fintype m]
    (A : Matrix m n ℤ) (S T : Finset n)
    (hnotmem : (∑ j ∈ S, (A.map (Int.cast : ℤ → ℚ)).col j) ∉
      Submodule.span ℚ {v : m → ℚ | ∃ j ∈ T, (A.map (Int.cast : ℤ → ℚ)).col j = v}) :
    ∃ w : m → ℤ, (∀ j ∈ T, ∑ i : m, w i * A i j = 0) ∧ ∑ i : m, w i * (∑ j ∈ S, A i j) ≠ 0 := by
  classical
  obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_le_ker_of_notMem hnotmem
  let wQ : m → ℚ := fun i => φ (Pi.single i 1)
  have hφ_eq : ∀ u : m → ℚ, φ u = ∑ i : m, wQ i * u i := fun u => by
    conv_lhs => rw [show u = ∑ i : m, u i • Pi.single i (1 : ℚ) by
      ext k; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  let D : ℕ := ∏ i : m, (wQ i).den
  have hD_ne : (D : ℚ) ≠ 0 := by exact_mod_cast (Finset.prod_pos (fun i _ => (wQ i).pos)).ne'
  let w : m → ℤ := fun i => (wQ i).num * (D / (wQ i).den : ℕ)
  have hw_cast : ∀ i : m, (w i : ℚ) = (D : ℚ) * wQ i := fun i => by
    have hdvd : (wQ i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    apply mul_right_cancel₀ (by exact_mod_cast (wQ i).pos.ne' : ((wQ i).den : ℚ) ≠ 0)
    have hdivQ : ((D / (wQ i).den : ℕ) : ℚ) * ((wQ i).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    calc (w i : ℚ) * ((wQ i).den : ℚ)
        = ((wQ i).num : ℚ) * (((D / (wQ i).den : ℕ) : ℚ) * ((wQ i).den : ℚ)) := by
          simp only [w, Int.cast_mul, Int.cast_natCast]; ring
      _ = ((wQ i).num : ℚ) * (D : ℚ) := by rw [hdivQ]
      _ = (D : ℚ) * (wQ i * ((wQ i).den : ℚ)) := by rw [Rat.mul_den_eq_num]; ring
      _ = (D : ℚ) * wQ i * ((wQ i).den : ℚ) := by ring
  refine ⟨w, fun j hj => ?_, fun hzero => hφ_ne ?_⟩
  · have hzero : φ ((A.map (Int.cast : ℤ → ℚ)).col j) = 0 :=
      hφ_ker (Submodule.subset_span ⟨j, hj, rfl⟩)
    rw [hφ_eq] at hzero
    have hcast : ((∑ i : m, w i * A i j : ℤ) : ℚ) = 0 := by
      push_cast
      calc ∑ i : m, (w i : ℚ) * (A i j : ℚ) = (D : ℚ) * ∑ i : m, wQ i * (A i j : ℚ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hw_cast i]; ring
        _ = 0 := by simpa [Matrix.col] using congrArg ((D : ℚ) * ·) hzero
    exact_mod_cast hcast
  · rw [hφ_eq]
    have hcast : ((∑ i : m, w i * ∑ j ∈ S, A i j : ℤ) : ℚ) = 0 := by exact_mod_cast hzero
    have hmul_eq : (D : ℚ) * ∑ i : m, wQ i * (∑ j ∈ S, (A.map (Int.cast : ℤ → ℚ)).col j) i = 0 := by
      rw [← hcast, Finset.mul_sum]; push_cast
      exact Finset.sum_congr rfl fun i _ => by
        rw [hw_cast i, Finset.sum_apply]; simp only [Matrix.col_apply, Matrix.map_apply]; ring
    exact (mul_eq_zero.mp hmul_eq).resolve_left hD_ne

/-- Full matrix necessity of Rado's columns condition: every partition regular finite integer
matrix satisfies Rado's columns condition over `ℚ`. -/
theorem satisfiesColumnsCondition_of_isPartitionRegularMatrix
    {m n : Type*} [Finite m] [Fintype n] (A : Matrix m n ℤ) (hPR : IsPartitionRegularMatrix A) :
    SatisfiesColumnsCondition (A.map (Int.cast : ℤ → ℚ)) := by
  classical
  have : Fintype m := Fintype.ofFinite m
  let AQ : Matrix m n ℚ := A.map (Int.cast : ℤ → ℚ)
  let bad (pair : Finset n × Finset n) : Prop :=
    (∑ j ∈ pair.1, AQ.col j) ∉ Submodule.span ℚ {v : m → ℚ | ∃ j ∈ pair.2, AQ.col j = v}
  let witness_val : Finset n × Finset n → ℕ := fun pair =>
    if h : bad pair then
      let w := (exists_int_separating_functional A pair.1 pair.2 h).choose
      (∑ i : m, w i * ∑ j ∈ pair.1, A i j).natAbs
    else 0
  let P_bound : ℕ := 2 + ∑ pair : Finset n × Finset n, witness_val pair
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (P_bound + 1)
  have hp_two : 2 ≤ p := by omega
  have : Nonempty (Fin (p - 1)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨col, x, hx_col, hx_zero⟩ := hPR (Fin (p - 1)) (pAdicLeadingDigitColoring p hp_two)
  have hdecomp : ∀ j : n, ∃ (v q : ℕ),
      (x j : ℕ) = q * p ^ v ∧ ¬ p ∣ q ∧ q % p = col.val + 1 := fun j => by
    obtain ⟨v, q, hxq, hndvd, hmod⟩ := exists_pow_mul_eq_of_pAdicLeadingDigitColoring p hp_two (x j)
    rw [hx_col j] at hmod; exact ⟨v, q, hxq, hndvd, hmod⟩
  choose v q hxq _ hq_mod using hdecomp
  let V : Finset ℕ := Finset.univ.image v; let t : ℕ := V.card
  let emb : Fin t ↪o ℕ := V.orderEmbOfFin rfl
  let B : Fin t → Finset n := fun s => Finset.univ.filter (fun j => v j = emb s)
  have hv_range : ∀ j : n, ∃ s : Fin t, emb s = v j := fun j => by
    have hmem : v j ∈ (V : Set ℕ) := Finset.mem_image_of_mem v (Finset.mem_univ j)
    rw [← Finset.range_orderEmbOfFin V rfl] at hmem; exact hmem
  refine ⟨t, B, fun s => by
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem V rfl s)
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩,
    fun s₁ s₂ hne => Finset.disjoint_left.mpr fun j h1 h2 =>
      hne (emb.injective ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)),
    fun j => by
      obtain ⟨s, hs⟩ := hv_range j
      exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hs.symm⟩⟩,
    fun s => ?_⟩
  let S : Finset n := B s; let T : Finset n := Finset.univ.filter (fun j => v j < emb s)
  have hset_eq : {u : m → ℚ | ∃ r < s, ∃ j ∈ B r, AQ.col j = u} =
      {u : m → ℚ | ∃ j ∈ T, AQ.col j = u} := by
    ext u; simp only [Set.mem_ofPred_eq, B, T, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨r, hrs, j, hj, hcol⟩ => ⟨j, hj.symm ▸ emb.strictMono hrs, hcol⟩,
      fun ⟨j, hj, hcol⟩ => by obtain ⟨r, hr⟩ := hv_range j
                              exact ⟨r, emb.strictMono.lt_iff_lt.mp (hr.symm ▸ hj), j, hr.symm,
                                hcol⟩⟩
  rw [hset_eq]; by_contra hbad
  have hbad' : bad (S, T) := hbad
  set w := (exists_int_separating_functional A S T hbad').choose
  have hw_spec := (exists_int_separating_functional A S T hbad').choose_spec
  have hw_natAbs_le : (∑ i : m, w i * ∑ j ∈ S, A i j).natAbs ≤ P_bound := by
    have h1 : witness_val (S, T) = (∑ i : m, w i * ∑ j ∈ S, A i j).natAbs := by
      dsimp [witness_val]; split_ifs; rfl
    have := Finset.single_le_sum (f := witness_val) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ (S, T)); omega
  have hp_ndvd_sum : ¬ ((p : ℤ) ∣ ∑ i : m, w i * ∑ j ∈ S, A i j) := fun hdvd => by
    have hw_ne : ∑ i : m, w i * ∑ j ∈ S, A i j ≠ 0 := hw_spec.2
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hw_ne) (Int.natCast_dvd.mp hdvd); omega
  let coeff : n → ℤ := fun j => ∑ i : m, w i * A i j
  have htot_zero : ∑ j : n, coeff j * (x j : ℤ) = 0 := by
    have h1 : ∑ i : m, w i * (∑ j : n, A i j * (x j : ℤ)) = 0 := Finset.sum_eq_zero fun i _ => by
      have hrow : ∑ j : n, A i j * (x j : ℤ) = 0 := by
        simpa [Matrix.mulVec, dotProduct] using congrFun hx_zero i
      rw [hrow, mul_zero]
    rw [← h1]; trans ∑ i : m, ∑ j : n, (w i * A i j) * (x j : ℤ)
    · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => Finset.sum_mul ..
    · exact Finset.sum_congr rfl fun i _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  let e := emb s; let R_hi : Finset n := Finset.univ.filter (fun j => e < v j)
  have hsplit : ∑ j : n, coeff j * (x j : ℤ) = (∑ j ∈ S, coeff j * (q j : ℤ) +
      ∑ j ∈ R_hi, coeff j * ((q j : ℤ) * (p : ℤ) ^ (v j - e))) * (p : ℤ) ^ e := by
    rw [add_mul, Finset.sum_mul, Finset.sum_mul]
    have hpart : (Finset.univ : Finset n) = T ∪ (S ∪ R_hi) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_union, T, S, B, R_hi, Finset.mem_filter,
        true_and, true_iff, e]; omega
    have hdisj1 : Disjoint T (S ∪ R_hi) := Finset.disjoint_left.mpr fun j hjT hjSR => by
      have : v j < e := (Finset.mem_filter.mp hjT).2
      rcases Finset.mem_union.mp hjSR with h | h <;> (have := (Finset.mem_filter.mp h).2; omega)
    have hdisj2 : Disjoint S R_hi := Finset.disjoint_left.mpr fun j hjS hjR => by
      have := (Finset.mem_filter.mp hjS).2; have := (Finset.mem_filter.mp hjR).2; omega
    rw [hpart, Finset.sum_union hdisj1, Finset.sum_union hdisj2,
      Finset.sum_eq_zero (fun j hj => by dsimp [coeff]; rw [hw_spec.1 j hj, zero_mul]), zero_add]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hxj : (x j : ℤ) = (q j : ℤ) * (p : ℤ) ^ e := by
        have := hxq j; rw [(Finset.mem_filter.mp hj).2] at this; exact_mod_cast this
      rw [hxj]; ring
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hvj : e < v j := (Finset.mem_filter.mp hj).2
      have hxj : (x j : ℤ) = (q j : ℤ) * (p : ℤ) ^ (v j - e) * (p : ℤ) ^ e := by
        have h1 : (x j : ℤ) = (q j : ℤ) * (p : ℤ) ^ (v j) := by exact_mod_cast hxq j
        rw [h1, mul_assoc, ← pow_add, Nat.sub_add_cancel hvj.le]
      rw [hxj]; ring
  have hred : ∑ j ∈ S, coeff j * (q j : ℤ) +
      ∑ j ∈ R_hi, coeff j * ((q j : ℤ) * (p : ℤ) ^ (v j - e)) = 0 :=
    (mul_eq_zero.mp (hsplit.symm.trans htot_zero)).resolve_right (by positivity)
  have hp_dvd_Sq : (p : ℤ) ∣ ∑ j ∈ S, coeff j * (q j : ℤ) := by
    rw [show ∑ j ∈ S, coeff j * (q j : ℤ) =
      -(∑ j ∈ R_hi, coeff j * ((q j : ℤ) * (p : ℤ) ^ (v j - e))) by linarith]
    exact dvd_neg.mpr (Finset.dvd_sum fun j hj => dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (dvd_pow_self _ (by have := (Finset.mem_filter.mp hj).2; omega)) _) _)
  let d₀ : ℤ := (col.val + 1 : ℕ)
  have hp_dvd_diff : (p : ℤ) ∣ ∑ j ∈ S, coeff j * ((q j : ℤ) - d₀) :=
    Finset.dvd_sum fun j _ => by
      have hdiv := Nat.div_add_mod (q j) p; rw [hq_mod j] at hdiv
      have hdvd_nat : p ∣ q j - (col.val + 1) := ⟨q j / p, by omega⟩
      have hcast : ((q j - (col.val + 1) : ℕ) : ℤ) = (q j : ℤ) - d₀ := by
        dsimp [d₀]; exact_mod_cast Nat.cast_sub (R := ℤ) (by omega : col.val + 1 ≤ q j)
      exact dvd_mul_of_dvd_right (hcast ▸ (by exact_mod_cast hdvd_nat)) _
  have hp_dvd_Sd0 : (p : ℤ) ∣ (∑ j ∈ S, coeff j) * d₀ := by
    rw [show (∑ j ∈ S, coeff j) * d₀ = (∑ j ∈ S, coeff j * (q j : ℤ)) -
      ∑ j ∈ S, coeff j * ((q j : ℤ) - d₀) by
        rw [Finset.sum_mul,
          ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring]
    exact dvd_sub hp_dvd_Sq hp_dvd_diff
  have hp_ndvd_d0 : ¬ ((p : ℤ) ∣ d₀) := fun hdvd => by
    dsimp [d₀] at hdvd
    have hle := Nat.le_of_dvd (Nat.succ_pos _) (by exact_mod_cast hdvd : p ∣ col.val + 1); omega
  have hp_dvd_S := ((Nat.prime_iff_prime_int.mp hp_prime).dvd_or_dvd hp_dvd_Sd0).resolve_right
    hp_ndvd_d0
  have hswap : ∑ j ∈ S, coeff j = ∑ i : m, w i * ∑ j ∈ S, A i j := by
    dsimp [coeff]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm
  exact hp_ndvd_sum (hswap ▸ hp_dvd_S)

/-- A `1 × n` integer row matrix is partition regular iff its corresponding single equation is. -/
theorem isPartitionRegularMatrix_row_iff {n : Type*} [Fintype n] (c : n → ℤ) :
    IsPartitionRegularMatrix (Matrix.of fun (_ : Fin 1) j => c j) ↔
      IsPartitionRegularEquation c := by
  constructor
  · intro hM κ _ _ χ
    obtain ⟨col, x, hx_col, hx_mv⟩ := hM κ χ
    exact ⟨col, x, hx_col, by simpa [Matrix.mulVec, dotProduct] using congrFun hx_mv 0⟩
  · intro hE κ _ _ χ
    obtain ⟨col, x, hx_col, hx_sum⟩ := hE κ χ
    exact ⟨col, x, hx_col, by ext i; fin_cases i; simpa [Matrix.mulVec, dotProduct] using hx_sum⟩

private theorem exists_nonempty_zero_subset_of_row_columnsCondition {n : Type*} [Nonempty n]
    (c : n → ℤ) (hCC : SatisfiesColumnsConditionInt (Matrix.of fun (_ : Fin 1) j => c j)) :
    ∃ J : Finset n, J.Nonempty ∧ ∑ i ∈ J, c i = 0 := by
  obtain ⟨t, B, hne, -, hcov, hhead, -⟩ :=
    (satisfiesColumnsCondition_iff_head_zero_and_tail_span _).mp hCC
  obtain ⟨i₀⟩ := ‹Nonempty n›; obtain ⟨s₀, -⟩ := hcov i₀
  have ht : 0 < t := Nat.lt_of_le_of_lt (Nat.zero_le _) s₀.isLt
  refine ⟨B ⟨0, ht⟩, hne ⟨0, ht⟩, ?_⟩
  have hzeroQ := congrFun (hhead ht) 0
  simp only [Finset.sum_apply, Matrix.col_apply, Matrix.map_apply, Matrix.of_apply,
    Pi.zero_apply] at hzeroQ
  exact_mod_cast (by simpa using hzeroQ : ((∑ i ∈ B ⟨0, ht⟩, c i : ℤ) : ℚ) = 0)

/-- Rado's single-equation theorem: a homogeneous linear equation `∑ i, c i · x i = 0` with all
nonzero integer coefficients is partition regular over `ℕ+` if and only if some nonempty subset
of coefficients sums to zero. -/
theorem rado_singleEquation_iff_nonemptyZeroSubset {n : Type*} [Fintype n] [Nonempty n]
    (c : n → ℤ) (hc : ∀ i, c i ≠ 0) :
    IsPartitionRegularEquation c ↔ ∃ J : Finset n, J.Nonempty ∧ ∑ i ∈ J, c i = 0 := by
  classical
  constructor
  · intro hPR
    exact exists_nonempty_zero_subset_of_row_columnsCondition c
      (satisfiesColumnsCondition_of_isPartitionRegularMatrix _
        ((isPartitionRegularMatrix_row_iff c).mpr hPR))
  · rintro ⟨J, ⟨i₀, hi₀⟩, hJ_sum⟩ κ _ _ χ
    by_cases hJ_univ : J = Finset.univ
    · exact ⟨χ 1, fun _ => 1, fun _ => rfl, by simpa [hJ_univ] using hJ_sum⟩
    · let a : ℕ+ := ⟨(c i₀).natAbs, Int.natAbs_pos.mpr (hc i₀)⟩
      let S : ℤ := ∑ i ∈ Jᶜ, c i; let p : ℕ := S.natAbs
      obtain ⟨col, y, hy_pos, hy_mono⟩ := exists_mono_mpcSet_pos 2 p a χ
      let lam₀ : ℤ := if 0 < c i₀ then -S else S
      have hlam₀_abs : |lam₀| ≤ p := by
        dsimp [lam₀, p]; split_ifs
        · rw [abs_neg, Int.abs_eq_natAbs]
        · rw [Int.abs_eq_natAbs]
      have hci0_lam : c i₀ * lam₀ + S * (a : ℤ) = 0 := by
        have habs : |c i₀| = (a : ℤ) := Int.abs_eq_natAbs (c i₀)
        dsimp [lam₀]; split_ifs with hpos
        · rw [show c i₀ = (a : ℤ) by rw [← habs, abs_of_pos hpos]]; ring
        · have hneg : c i₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hc i₀)
          rw [show c i₀ = -(a : ℤ) by linarith [abs_of_neg hneg]]; ring
      let z_spec_val : ℤ := (a : ℤ) * (y 0 : ℤ) + lam₀ * (y 1 : ℤ)
      have hIoi0 : Finset.Ioi (0 : Fin 2) = {1} := by ext j; fin_cases j <;> simp
      have hz_spec_pos : 0 < z_spec_val := by
        simpa [hIoi0, z_spec_val] using hy_pos 0 (fun _ => lam₀) (fun _ _ => hlam₀_abs)
      let z_spec : ℕ+ := ⟨z_spec_val.toNat, by omega⟩
      have hz_spec_cast : (z_spec : ℤ) = z_spec_val := Int.toNat_of_nonneg hz_spec_pos.le
      have hz_spec_mem : z_spec ∈ mpcSet 2 p a y :=
        ⟨0, fun _ => lam₀, fun _ _ => hlam₀_abs, by simpa [hIoi0] using hz_spec_cast⟩
      have hz0_mem : a * y 0 ∈ mpcSet 2 p a y := ⟨0, fun _ => 0, fun _ _ => by simp, by simp⟩
      have hz1_mem : a * y 1 ∈ mpcSet 2 p a y := ⟨1, fun _ => 0, fun _ _ => by simp, by simp⟩
      let x : n → ℕ+ := fun i => if i = i₀ then z_spec else if i ∈ J then a * y 0 else a * y 1
      refine ⟨col, x, fun i => by dsimp [x]; split_ifs <;> exact hy_mono ‹_›, ?_⟩
      rw [← Finset.sum_subset (Finset.subset_univ (J ∪ Jᶜ)) (fun _ _ h => (h (by simp)).elim),
        Finset.sum_union disjoint_compl_right]
      have hsum_J : ∑ i ∈ J, c i * (x i : ℤ) =
          (∑ i ∈ J, c i) * ((a : ℤ) * (y 0 : ℤ)) + c i₀ * lam₀ * (y 1 : ℤ) := by
        rw [← Finset.add_sum_erase J (fun i => c i * (x i : ℤ)) hi₀, ← Finset.add_sum_erase J c hi₀]
        have herase : ∑ i ∈ J.erase i₀, c i * (x i : ℤ) =
            (∑ i ∈ J.erase i₀, c i) * ((a : ℤ) * (y 0 : ℤ)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi => ?_
          have hne := (Finset.mem_erase.mp hi).1; have hmem := (Finset.mem_erase.mp hi).2
          have hxi : x i = a * y 0 := by dsimp [x]; split_ifs <;> first | contradiction | rfl
          rw [hxi]; push_cast; ring
        have hxi0 : (x i₀ : ℤ) = z_spec_val := by
          have : x i₀ = z_spec := by dsimp [x]; split_ifs <;> first | contradiction | rfl
          rw [this, hz_spec_cast]
        rw [herase, hxi0]; dsimp [z_spec_val]; ring
      have hsum_Jc : ∑ i ∈ Jᶜ, c i * (x i : ℤ) = S * ((a : ℤ) * (y 1 : ℤ)) := by
        dsimp [S]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi => ?_
        have hnotJ := Finset.mem_compl.mp hi; have hne : i ≠ i₀ := fun heq => hnotJ (heq ▸ hi₀)
        have hxi : x i = a * y 1 := by dsimp [x]; split_ifs <;> first | contradiction | rfl
        rw [hxi]; push_cast; ring
      rw [hsum_J, hsum_Jc, hJ_sum, zero_mul, zero_add]
      calc c i₀ * lam₀ * (y 1 : ℤ) + S * ((a : ℤ) * (y 1 : ℤ))
          = (c i₀ * lam₀ + S * (a : ℤ)) * (y 1 : ℤ) := by ring
        _ = 0 := by rw [hci0_lam, zero_mul]

/-- Equivalence of Rado's single-equation partition regularity with Rado's columns condition on the
corresponding `1 × n` coefficient matrix. -/
theorem rado_singleEquation_iff_satisfiesColumnsCondition {n : Type*} [Fintype n] [Nonempty n]
    (c : n → ℤ) (hc : ∀ i, c i ≠ 0) :
    IsPartitionRegularEquation c ↔
      SatisfiesColumnsConditionInt (Matrix.of fun (_ : Fin 1) j => c j) :=
  ⟨fun hPR => satisfiesColumnsCondition_of_isPartitionRegularMatrix _
      ((isPartitionRegularMatrix_row_iff c).mpr hPR),
    fun hCC => (rado_singleEquation_iff_nonemptyZeroSubset c hc).mpr
      (exists_nonempty_zero_subset_of_row_columnsCondition c hCC)⟩

/-- Concrete positive witness: Schur's equation `x + y - z = 0` is partition regular. -/
theorem isPartitionRegularEquation_schur : IsPartitionRegularEquation ![(1 : ℤ), 1, -1] := by
  rw [rado_singleEquation_iff_nonemptyZeroSubset _ (fun i => by fin_cases i <;> decide)]
  exact ⟨{0, 2}, by simp, by decide⟩

/-- Concrete positive witness: the 3-AP equation `x - 2y + z = 0` is partition regular. -/
theorem isPartitionRegularEquation_threeAP : IsPartitionRegularEquation ![(1 : ℤ), -2, 1] := by
  rw [rado_singleEquation_iff_nonemptyZeroSubset _ (fun i => by fin_cases i <;> decide)]
  exact ⟨Finset.univ, Finset.univ_nonempty, by decide⟩

/-- Concrete negative witness: the doubling equation `2x - y = 0` is not partition regular. -/
theorem not_isPartitionRegularEquation_doubling : ¬ IsPartitionRegularEquation ![(2 : ℤ), -1] := by
  rw [rado_singleEquation_iff_nonemptyZeroSubset _ (fun i => by fin_cases i <;> decide)]
  exact by decide

/-- Concrete positive witness for `IsPartitionRegularMatrix`: the `1 × 3` Schur matrix. -/
theorem isPartitionRegularMatrix_schur :
    IsPartitionRegularMatrix (Matrix.of fun (_ : Fin 1) => ![(1 : ℤ), 1, -1]) :=
  (isPartitionRegularMatrix_row_iff _).mpr isPartitionRegularEquation_schur

/-- Concrete negative witness for `IsPartitionRegularMatrix`: the `1 × 2` doubling matrix. -/
theorem not_isPartitionRegularMatrix_doubling :
    ¬ IsPartitionRegularMatrix (Matrix.of fun (_ : Fin 1) => ![(2 : ℤ), -1]) :=
  fun h => not_isPartitionRegularEquation_doubling ((isPartitionRegularMatrix_row_iff _).mp h)

/-- Non-vacuity separation witness for `IsPartitionRegularMatrix` on all-nonzero `1 × 3` integer
matrices. -/
theorem exists_nontrivial_isPartitionRegularMatrix_separation :
    ∃ (A B : Matrix (Fin 1) (Fin 3) ℤ), (∀ j, A 0 j ≠ 0) ∧ (∀ j, B 0 j ≠ 0) ∧
      IsPartitionRegularMatrix A ∧ ¬ IsPartitionRegularMatrix B := by
  refine ⟨Matrix.of fun _ => ![(1 : ℤ), 1, -1], Matrix.of fun _ => ![(1 : ℤ), 1, 1],
    fun j => by fin_cases j <;> decide, fun j => by fin_cases j <;> decide,
    isPartitionRegularMatrix_schur, fun hB => ?_⟩
  obtain ⟨J, hJ_ne, hJ_sum⟩ := (rado_singleEquation_iff_nonemptyZeroSubset _
    (fun i => by fin_cases i <;> decide)).mp ((isPartitionRegularMatrix_row_iff _).mp hB)
  have hpos : (0 : ℤ) < ∑ i ∈ J, ![(1 : ℤ), 1, 1] i :=
    Finset.sum_pos (fun i _ => by fin_cases i <;> decide) hJ_ne
  omega

/-- Non-vacuity separation witness for `SatisfiesColumnsConditionInt`: there exist all-nonzero
`1 × 3` integer matrices `A` and `B` such that `A` satisfies Rado's columns condition over `ℚ`
while `B` does not. -/
theorem exists_nontrivial_satisfiesColumnsCondition_separation :
    ∃ (A B : Matrix (Fin 1) (Fin 3) ℤ), (∀ j, A 0 j ≠ 0) ∧ (∀ j, B 0 j ≠ 0) ∧
      SatisfiesColumnsConditionInt A ∧ ¬ SatisfiesColumnsConditionInt B := by
  obtain ⟨A, B, hA, hB, hPRA, hnotPRB⟩ := exists_nontrivial_isPartitionRegularMatrix_separation
  have hBeq : (Matrix.of fun (_ : Fin 1) j => B 0 j) = B := by ext i j; fin_cases i; rfl
  exact ⟨A, B, hA, hB, satisfiesColumnsCondition_of_isPartitionRegularMatrix A hPRA, fun hCC =>
    hnotPRB (hBeq ▸ (isPartitionRegularMatrix_row_iff (fun j => B 0 j)).mpr
      ((rado_singleEquation_iff_satisfiesColumnsCondition (fun j => B 0 j) hB).mpr
        (hBeq.symm ▸ hCC)))⟩

end Combinatorics.HindmanRado
