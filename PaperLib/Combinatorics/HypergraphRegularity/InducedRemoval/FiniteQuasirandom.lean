module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Log
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Stage-Wise Quasirandom Symmetric Colorings on Finite Product Spaces

This module proves an elementary finite-space weighted Hoeffding inequality and uses it (for arity
`j ≥ 2`, plus cyclic bucket splitting for `j = 1`) to construct symmetric finite colorings
`c_n : (Fin j → Fin (N n)) → Fin (2 ^ n)` simultaneously quasirandom with respect to all
`(j - 1)`-face cylinder intersections and `Nat.log 2 (n + 1)` arbitrary internal events whenever
`∀ n, 8 ^ n ≤ N n`.

## Main Results

* `atomFinset`, `faceInterFinset`: finite-stage Boolean atoms and `(j - 1)`-face cylinder
  intersections.
* `eventually_stage_quasirandom`: existence of symmetric colorings achieving discrepancy
  `1 / (n + 1) ^ 2 + j ^ 2 / N n` for all sufficiently large `n`.
-/

open Filter Finset

namespace TauCeti.UniformHypergraph.InducedRemoval

open TauCeti.UniformHypergraph

public section FiniteQuasirandom

/-! ### Elementary exponential & growth inequalities -/

private lemma exp_le_one_add_add_sq {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have hb := Real.exp_bound hx (n := 2) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 2, x ^ m / (m.factorial : ℝ) = 1 + x := by
    simp [Finset.sum_range_succ]
  rw [hsum] at hb
  have hle := (abs_le.mp hb).2
  have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
  have hfac : ((Nat.succ 2 : ℕ) : ℝ) /
      (((Nat.factorial 2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) = 3 / 4 := by
    norm_num [Nat.factorial]
  rw [hsq, hfac] at hle
  nlinarith [sq_nonneg x]

private lemma two_pow_le_exp (k : ℕ) : ((2 : ℝ) ^ k) ≤ Real.exp (k : ℝ) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc (2 : ℝ) ^ k ≤ (Real.exp 1) ^ k := pow_le_pow_left₀ (by norm_num) h2 k
    _ = Real.exp (k : ℝ) := by rw [← Real.exp_natCast_mul, mul_one]

private lemma poly5_le_pow4 (n : ℕ) : (n + 1) ^ 5 ≤ 32 * 4 ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rcases k with _ | _ | _ | k
    · norm_num
    · norm_num
    · norm_num
    · have hlin : 4 * (k + 3 + 2) ≤ 5 * (k + 3 + 1) := by omega
      have hpow : (4 * (k + 3 + 2)) ^ 5 ≤ (5 * (k + 3 + 1)) ^ 5 :=
        Nat.pow_le_pow_left hlin 5
      have hstep : (k + 3 + 2) ^ 5 ≤ 4 * (k + 3 + 1) ^ 5 := by
        have h1 : 1024 * (k + 3 + 2) ^ 5 ≤ 3125 * (k + 3 + 1) ^ 5 := by
          simpa [mul_pow] using hpow
        omega
      calc (k + 3 + 1 + 1) ^ 5 = (k + 3 + 2) ^ 5 := rfl
        _ ≤ 4 * (k + 3 + 1) ^ 5 := hstep
        _ ≤ 4 * (32 * 4 ^ (k + 3)) := Nat.mul_le_mul_left 4 ih
        _ = 32 * 4 ^ (k + 3 + 1) := by ring

private lemma eventually_mul_poly5_lt_eight_pow (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * (n + 1) ^ 5 < 8 ^ n := by
  refine Filter.eventually_atTop.mpr ⟨32 * C + 1, fun n hn ↦ ?_⟩
  have h1 : 32 * C < 2 ^ n := lt_of_lt_of_le (by omega) Nat.lt_two_pow_self.le
  have h4pos : 0 < 4 ^ n := by positivity
  calc C * (n + 1) ^ 5 ≤ C * (32 * 4 ^ n) := Nat.mul_le_mul_left C (poly5_le_pow4 n)
    _ = (32 * C) * 4 ^ n := by ring
    _ < 2 ^ n * 4 ^ n := Nat.mul_lt_mul_of_pos_right h1 h4pos
    _ = (2 * 4) ^ n := (mul_pow 2 4 n).symm
    _ = 8 ^ n := rfl

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a t)
    have hfga := hfg a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfgt : ∀ i ∈ t, f i ≤ g i := fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hfga (ih hft hfgt) (Finset.prod_nonneg hft) (hfa.trans hfga)

/-! ### Finite-space weighted Hoeffding inequality -/

private lemma card_fin_lt (q b : ℕ) (hb : b ≤ q) :
    #(Finset.univ.filter fun c : Fin q ↦ (c : ℕ) < b) = b := by
  have hbij : #(Finset.univ.filter fun c : Fin q ↦ (c : ℕ) < b) =
      #(Finset.univ : Finset (Fin b)) := by
    refine Finset.card_bij (fun c hc ↦ ⟨c.val, (Finset.mem_filter.mp hc).2⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro c₁ _ c₂ _ h; exact Fin.ext (congrArg (Fin.val (n := b)) h)
    · intro d _
      exact ⟨⟨d.val, lt_of_lt_of_le d.isLt hb⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.isLt⟩, rfl⟩
  rw [hbij, Finset.card_univ, Fintype.card_fin]

private lemma hoeffding_weighted_one_sided {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q b : ℕ} (hq : 0 < q) (hb : b ≤ q)
    (w : ι → ℝ) {W V t s : ℝ}
    (hw0 : ∀ e, 0 ≤ w e) (hwW : ∀ e, w e ≤ W)
    (hV : 0 < V) (hsumV : ∑ e : ι, w e ^ 2 ≤ V)
    (ht : 0 < t) (htW : t * W ≤ 2 * V) (hs : |s| ≤ 1) :
    (#(Finset.univ.filter fun col : ι → Fin q ↦
      t ≤ s * ∑ e : ι, w e *
        ((if (col e : ℕ) < b then (1 : ℝ) else 0) - (b : ℝ) / (q : ℝ))) : ℝ) ≤
      (q : ℝ) ^ Fintype.card ι * Real.exp (-t ^ 2 / (4 * V)) := by
  let a : Fin q → ℝ := fun c ↦
    (if (c : ℕ) < b then (1 : ℝ) else 0) - (b : ℝ) / (q : ℝ)
  let S : (ι → Fin q) → ℝ := fun col ↦ ∑ e : ι, w e * a (col e)
  let lam : ℝ := t / (2 * V)
  have hlam0 : 0 < lam := div_pos ht (by positivity)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have ha_abs : ∀ c : Fin q, |a c| ≤ 1 := by
    intro c
    have hbq0 : (0 : ℝ) ≤ (b : ℝ) / (q : ℝ) := by positivity
    have hbq1 : (b : ℝ) / (q : ℝ) ≤ 1 := (div_le_one hqpos).mpr (by exact_mod_cast hb)
    dsimp only [a]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have ha_sum : ∑ c : Fin q, a c = 0 := by
    dsimp only [a]
    rw [Finset.sum_sub_distrib, Finset.sum_boole, card_fin_lt q b hb, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hqpos.ne', sub_self]
  have hmarkov : (#(Finset.univ.filter fun col : ι → Fin q ↦ t ≤ s * S col) : ℝ) *
      Real.exp (lam * t) ≤ ∑ col : ι → Fin q, Real.exp (lam * (s * S col)) := by
    calc (#(Finset.univ.filter fun col : ι → Fin q ↦ t ≤ s * S col) : ℝ) *
          Real.exp (lam * t)
        = ∑ _col ∈ Finset.univ.filter (fun col : ι → Fin q ↦ t ≤ s * S col),
            Real.exp (lam * t) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ col ∈ Finset.univ.filter (fun col : ι → Fin q ↦ t ≤ s * S col),
            Real.exp (lam * (s * S col)) := by
          refine Finset.sum_le_sum fun col hcol ↦ Real.exp_le_exp.mpr ?_
          exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hcol).2 hlam0.le
      _ ≤ ∑ col : ι → Fin q, Real.exp (lam * (s * S col)) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ (Real.exp_pos _).le
  have hprod : ∑ col : ι → Fin q, Real.exp (lam * (s * S col)) =
      ∏ e : ι, ∑ c : Fin q, Real.exp (lam * s * w e * a c) := by
    have hrew : ∀ col : ι → Fin q,
        Real.exp (lam * (s * S col)) = ∏ e : ι, Real.exp (lam * s * w e * a (col e)) := by
      intro col
      rw [← Real.exp_sum]
      congr 1
      dsimp only [S]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ by ring
    simp_rw [hrew]
    exact (Fintype.prod_sum (fun e c ↦ Real.exp (lam * s * w e * a c))).symm
  have hfac : ∀ e : ι, ∑ c : Fin q, Real.exp (lam * s * w e * a c) ≤
      (q : ℝ) * Real.exp ((lam * w e) ^ 2) := by
    intro e
    have h1 : ∑ c : Fin q, Real.exp (lam * s * w e * a c) ≤
        ∑ c : Fin q, (1 + lam * s * w e * a c + (lam * w e) ^ 2) := by
      refine Finset.sum_le_sum fun c _ ↦ ?_
      have harg : |lam * s * w e * a c| ≤ 1 := by
        have hlamW : lam * W ≤ 1 := by
          dsimp only [lam]
          rw [div_mul_eq_mul_div, div_le_one (by positivity)]
          exact htW
        have hW0 : 0 ≤ W := (hw0 e).trans (hwW e)
        calc |lam * s * w e * a c|
            = lam * |s| * w e * |a c| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos hlam0, abs_of_nonneg (hw0 e)]
          _ ≤ lam * 1 * W * 1 := by
              have hsw : lam * |s| * w e ≤ lam * 1 * W := by
                have h1 : lam * |s| ≤ lam * 1 := mul_le_mul_of_nonneg_left hs hlam0.le
                exact mul_le_mul h1 (hwW e) (hw0 e) (by positivity)
              exact mul_le_mul hsw (ha_abs c) (abs_nonneg _)
                (mul_nonneg (by positivity) hW0)
          _ = lam * W := by ring
          _ ≤ 1 := hlamW
      have hexp := exp_le_one_add_add_sq harg
      have hsq_le : (lam * s * w e * a c) ^ 2 ≤ (lam * w e) ^ 2 := by
        have hsa : |s * a c| ≤ 1 := by
          rw [abs_mul]
          calc |s| * |a c| ≤ 1 * 1 := mul_le_mul hs (ha_abs c) (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        have hsa2 : (s * a c) ^ 2 ≤ 1 := by
          rw [← sq_abs]
          nlinarith [abs_nonneg (s * a c)]
        calc (lam * s * w e * a c) ^ 2 = (lam * w e) ^ 2 * (s * a c) ^ 2 := by ring
          _ ≤ (lam * w e) ^ 2 * 1 := mul_le_mul_of_nonneg_left hsa2 (sq_nonneg _)
          _ = (lam * w e) ^ 2 := mul_one _
      linarith
    have h2 : ∑ c : Fin q, (1 + lam * s * w e * a c + (lam * w e) ^ 2) =
        (q : ℝ) * (1 + (lam * w e) ^ 2) := by
      have hsum_zero : ∑ c : Fin q, lam * s * w e * a c = 0 := by
        rw [← Finset.mul_sum, ha_sum, mul_zero]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_zero, add_zero,
        Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, nsmul_eq_mul]
      ring
    calc ∑ c : Fin q, Real.exp (lam * s * w e * a c)
        ≤ (q : ℝ) * (1 + (lam * w e) ^ 2) := h1.trans_eq h2
      _ ≤ (q : ℝ) * Real.exp ((lam * w e) ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ((lam * w e) ^ 2)])
            hqpos.le
  have hmgf : ∑ col : ι → Fin q, Real.exp (lam * (s * S col)) ≤
      (q : ℝ) ^ Fintype.card ι * Real.exp (lam ^ 2 * V) := by
    rw [hprod]
    calc ∏ e : ι, ∑ c : Fin q, Real.exp (lam * s * w e * a c)
        ≤ ∏ e : ι, ((q : ℝ) * Real.exp ((lam * w e) ^ 2)) :=
          prod_le_prod_nonneg Finset.univ _ _
            (fun e _ ↦ Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
            (fun e _ ↦ hfac e)
      _ = (q : ℝ) ^ Fintype.card ι * Real.exp (∑ e : ι, (lam * w e) ^ 2) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Real.exp_sum]
      _ ≤ (q : ℝ) ^ Fintype.card ι * Real.exp (lam ^ 2 * V) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          have hrew : ∑ e : ι, (lam * w e) ^ 2 = lam ^ 2 * ∑ e : ι, w e ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ ↦ by ring
          rw [hrew]
          exact mul_le_mul_of_nonneg_left hsumV (sq_nonneg lam)
  have hcomb : (#(Finset.univ.filter fun col : ι → Fin q ↦ t ≤ s * S col) : ℝ) ≤
      (q : ℝ) ^ Fintype.card ι * Real.exp (lam ^ 2 * V - lam * t) := by
    have hle := hmarkov.trans hmgf
    have hexp_pos : 0 < Real.exp (lam * t) := Real.exp_pos _
    have hdiv := (le_div_iff₀ hexp_pos).mpr hle
    refine hdiv.trans_eq ?_
    rw [mul_div_assoc, ← Real.exp_sub]
  have hexp_eq : lam ^ 2 * V - lam * t = -t ^ 2 / (4 * V) := by
    dsimp only [lam]
    field_simp [hV.ne']
    ring
  rwa [hexp_eq] at hcomb

private lemma hoeffding_weighted {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q b : ℕ} (hq : 0 < q) (hb : b ≤ q)
    (w : ι → ℝ) {W V t : ℝ}
    (hw0 : ∀ e, 0 ≤ w e) (hwW : ∀ e, w e ≤ W)
    (hV : 0 < V) (hsumV : ∑ e : ι, w e ^ 2 ≤ V)
    (ht : 0 < t) (htW : t * W ≤ 2 * V) :
    (#(Finset.univ.filter fun col : ι → Fin q ↦
      t ≤ |∑ e : ι, w e *
        ((if (col e : ℕ) < b then (1 : ℝ) else 0) - (b : ℝ) / (q : ℝ))|) : ℝ) ≤
      2 * ((q : ℝ) ^ Fintype.card ι * Real.exp (-t ^ 2 / (4 * V))) := by
  let S : (ι → Fin q) → ℝ := fun col ↦
    ∑ e : ι, w e * ((if (col e : ℕ) < b then (1 : ℝ) else 0) - (b : ℝ) / (q : ℝ))
  have hsub : Finset.univ.filter (fun col : ι → Fin q ↦ t ≤ |S col|) ⊆
      Finset.univ.filter (fun col : ι → Fin q ↦ t ≤ (1 : ℝ) * S col) ∪
      Finset.univ.filter (fun col : ι → Fin q ↦ t ≤ (-1 : ℝ) * S col) := by
    intro col hcol
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at hcol ⊢
    rcases le_abs.mp hcol with h | h
    · left; linarith
    · right; linarith
  have hcard : (#(Finset.univ.filter fun col : ι → Fin q ↦ t ≤ |S col|) : ℝ) ≤
      (#(Finset.univ.filter fun col : ι → Fin q ↦ t ≤ (1 : ℝ) * S col) : ℝ) +
      (#(Finset.univ.filter fun col : ι → Fin q ↦ t ≤ (-1 : ℝ) * S col) : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hpos := hoeffding_weighted_one_sided hq hb w hw0 hwW hV hsumV ht htW
    (s := 1) (by norm_num)
  have hneg := hoeffding_weighted_one_sided hq hb w hw0 hwW hV hsumV ht htW
    (s := -1) (by norm_num)
  linarith

/-! ### Combinatorial bounds on finite tuples -/

private lemma card_not_injective_le (j M : ℕ) :
    #(Finset.univ.filter fun t : Fin j → Fin M ↦ ¬ Function.Injective t) ≤
      j * j * M ^ (j - 1) := by
  by_cases hj : j = 0
  · subst hj
    have hempty : Finset.univ.filter
        (fun t : Fin 0 → Fin M ↦ ¬ Function.Injective t) = ∅ := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_not]
      intro i; exact Fin.elim0 i
    rw [hempty]; simp
  have hsub : Finset.univ.filter (fun t : Fin j → Fin M ↦ ¬ Function.Injective t) ⊆
      (Finset.univ.filter fun p : Fin j × Fin j ↦ p.1 ≠ p.2).biUnion
        (fun p ↦ Finset.univ.filter fun t : Fin j → Fin M ↦ t p.1 = t p.2) := by
    intro t ht
    rw [Finset.mem_filter] at ht
    simp only [Function.Injective, not_forall] at ht
    obtain ⟨i, l, hil, hne⟩ := ht.2
    exact Finset.mem_biUnion.mpr
      ⟨(i, l), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hil⟩⟩
  have hdiag : ∀ p : Fin j × Fin j, p.1 ≠ p.2 →
      #(Finset.univ.filter fun t : Fin j → Fin M ↦ t p.1 = t p.2) = M ^ (j - 1) := by
    intro ⟨i, l⟩ hil
    have hbij : #(Finset.univ.filter fun t : Fin j → Fin M ↦ t i = t l) =
        #(Finset.univ : Finset ({a : Fin j // a ≠ l} → Fin M)) := by
      refine Finset.card_bij (fun t _ a ↦ t a.val) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro t₁ ht₁ t₂ ht₂ h
        rw [Finset.mem_filter] at ht₁ ht₂
        funext a
        by_cases hal : a = l
        · rw [hal, ← ht₁.2, ← ht₂.2]; exact congrFun h ⟨i, hil⟩
        · exact congrFun h ⟨a, hal⟩
      · intro g _
        refine ⟨fun a ↦ if hal : a = l then g ⟨i, hil⟩ else g ⟨a, hal⟩, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hil]⟩
        · funext ⟨a, hal⟩; simp [hal]
    rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    congr 1
    have := Fintype.card_subtype_compl (fun a : Fin j ↦ a = l)
    simp only [Fintype.card_unique, Fintype.card_fin] at this
    exact this
  calc #(Finset.univ.filter fun t : Fin j → Fin M ↦ ¬ Function.Injective t)
      ≤ #((Finset.univ.filter fun p : Fin j × Fin j ↦ p.1 ≠ p.2).biUnion
          (fun p ↦ Finset.univ.filter fun t : Fin j → Fin M ↦ t p.1 = t p.2)) :=
        Finset.card_le_card hsub
    _ ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin j × Fin j ↦ p.1 ≠ p.2),
          #(Finset.univ.filter fun t : Fin j → Fin M ↦ t p.1 = t p.2) :=
        Finset.card_biUnion_le
    _ = ∑ _p ∈ Finset.univ.filter (fun p : Fin j × Fin j ↦ p.1 ≠ p.2), M ^ (j - 1) := by
        refine Finset.sum_congr rfl fun p hp ↦ hdiag p (Finset.mem_filter.mp hp).2
    _ ≤ ∑ _p : Fin j × Fin j, M ^ (j - 1) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ = j * j * M ^ (j - 1) := by simp [Fintype.card_prod]

private lemma card_injective_image_eq_le (j M : ℕ) (e : Finset (Fin M)) (he : #e = j) :
    #(Finset.univ.filter fun t : Fin j → Fin M ↦
      Function.Injective t ∧ Finset.univ.image t = e) ≤ j.factorial := by
  let φ : e ≃ Fin j := e.equivFinOfCardEq he
  have hbij : #(Finset.univ.filter fun t : Fin j → Fin M ↦
      Function.Injective t ∧ Finset.univ.image t = e) ≤
      #(Finset.univ : Finset (Equiv.Perm (Fin j))) := by
    refine Finset.card_le_card_of_injOn
      (fun t ↦ if h : Function.Injective t ∧ Finset.univ.image t = e then
        Equiv.ofBijective
          (fun i : Fin j ↦ φ ⟨t i, h.2 ▸ Finset.mem_image_of_mem t (Finset.mem_univ i)⟩)
          ((Finite.injective_iff_bijective).mp fun i₁ i₂ hEq ↦ by
            have h1 := φ.injective hEq
            exact h.1 (congrArg Subtype.val h1))
      else Equiv.refl (Fin j))
      (fun _ _ ↦ Finset.mem_univ _) ?_
    intro t₁ ht₁ t₂ ht₂ hEq
    have h₁ := (Finset.mem_filter.mp ht₁).2
    have h₂ := (Finset.mem_filter.mp ht₂).2
    simp only [h₁, h₂, and_self, ↓reduceDIte] at hEq
    funext i
    have hi := congrArg (fun π : Equiv.Perm (Fin j) ↦ π i) hEq
    exact congrArg Subtype.val (φ.injective hi)
  simpa [Fintype.card_perm] using hbij

/-! ### Atoms and face cylinder intersections -/

/-- The Boolean atom of `k` finite sets `E : Fin k → Finset (Fin j → Fin M)` indexed by
`τ : Fin k → Bool`. -/
def atomFinset {j M k : ℕ} (E : Fin k → Finset (Fin j → Fin M))
    (τ : Fin k → Bool) : Finset (Fin j → Fin M) :=
  Finset.univ.filter fun t ↦ ∀ m : Fin k, decide (t ∈ E m) = τ m

/-- The cylinder intersection of `(j' + 1)` codimension-1 face subsets
`A : Fin (j' + 1) → Finset (Fin j' → Fin M)`. -/
def faceInterFinset {j' M : ℕ}
    (A : Fin (j' + 1) → Finset (Fin j' → Fin M)) : Finset (Fin (j' + 1) → Fin M) :=
  Finset.univ.filter fun t ↦ ∀ i : Fin (j' + 1), (fun a ↦ t (i.succAbove a)) ∈ A i

@[simp] lemma mem_atomFinset {j M k : ℕ} {E : Fin k → Finset (Fin j → Fin M)}
    {τ : Fin k → Bool} {t : Fin j → Fin M} :
    t ∈ atomFinset E τ ↔ ∀ m : Fin k, decide (t ∈ E m) = τ m := by
  simp [atomFinset]

@[simp] lemma mem_faceInterFinset {j' M : ℕ}
    {A : Fin (j' + 1) → Finset (Fin j' → Fin M)} {t : Fin (j' + 1) → Fin M} :
    t ∈ faceInterFinset A ↔ ∀ i : Fin (j' + 1), (fun a ↦ t (i.succAbove a)) ∈ A i := by
  simp [faceInterFinset]

/-! ### Stage-wise quasirandom symmetric colorings -/

private lemma card_range_mod_lt_mul (m q b : ℕ) (hb : b ≤ q) :
    #((Finset.range (m * q)).filter fun r ↦ r % q < b) = m * b := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hmul : (k + 1) * q = k * q + q := by ring
    have hsplit : Finset.range ((k + 1) * q) =
        Finset.range (k * q) ∪ Finset.Ico (k * q) (k * q + q) := by
      ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (k * q)) (Finset.Ico (k * q) (k * q + q)) :=
      Finset.disjoint_left.mpr fun r h1 h2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _)), ih]
    have hblk : #((Finset.Ico (k * q) (k * q + q)).filter fun r ↦ r % q < b) = b := by
      have hbij : #((Finset.Ico (k * q) (k * q + q)).filter fun r ↦ r % q < b) =
          #(Finset.range b) := by
        refine Finset.card_bij (fun r _ ↦ r - k * q) ?_ ?_ ?_
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hr ⊢
          have hmod : r % q = r - k * q := by
            have h1 : r = k * q + (r - k * q) := by omega
            have hlt : r - k * q < q := by omega
            conv_lhs => rw [h1]
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]
          omega
        · intro r₁ hr₁ r₂ hr₂ h
          simp only [Finset.mem_filter, Finset.mem_Ico] at hr₁ hr₂
          omega
        · intro d hd
          rw [Finset.mem_range] at hd
          refine ⟨k * q + d, ?_, by omega⟩
          simp only [Finset.mem_filter, Finset.mem_Ico]
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (lt_of_lt_of_le hd hb)]
          exact hd
      simpa using hbij
    rw [hblk]; ring

private lemma cyclic_mod_discrepancy (a q b : ℕ) (hq : 0 < q) (hb : b ≤ q) :
    |(#((Finset.range a).filter fun r ↦ r % q < b) : ℝ) - (b : ℝ) / (q : ℝ) * (a : ℝ)| ≤
      (q : ℝ) := by
  let m := a / q
  have h1 : m * q ≤ a := Nat.div_mul_le_self a q
  have h2 : a ≤ (m + 1) * q := by
    have hlt : a < m * q + q := Nat.lt_div_mul_add (a := a) hq
    have heq : (m + 1) * q = m * q + q := by ring
    omega
  have hlo : m * b ≤ #((Finset.range a).filter fun r ↦ r % q < b) := by
    rw [← card_range_mod_lt_mul m q b hb]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h1))
  have hhi : #((Finset.range a).filter fun r ↦ r % q < b) ≤ (m + 1) * b := by
    rw [← card_range_mod_lt_mul (m + 1) q b hb]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h2))
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hloR : (m : ℝ) * (b : ℝ) ≤ (#((Finset.range a).filter fun r ↦ r % q < b) : ℝ) := by
    exact_mod_cast hlo
  have hhiR : (#((Finset.range a).filter fun r ↦ r % q < b) : ℝ) ≤
      ((m : ℝ) + 1) * (b : ℝ) := by
    exact_mod_cast hhi
  have hexp_lo : (m : ℝ) * (b : ℝ) ≤ (b : ℝ) / (q : ℝ) * (a : ℝ) := by
    have hm : (m : ℝ) * (q : ℝ) ≤ (a : ℝ) := by exact_mod_cast h1
    have hmul : (b : ℝ) / (q : ℝ) * ((m : ℝ) * (q : ℝ)) ≤
        (b : ℝ) / (q : ℝ) * (a : ℝ) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    calc (m : ℝ) * (b : ℝ) = (b : ℝ) / (q : ℝ) * ((m : ℝ) * (q : ℝ)) := by
          field_simp [hqpos.ne']
      _ ≤ (b : ℝ) / (q : ℝ) * (a : ℝ) := hmul
  have hexp_hi : (b : ℝ) / (q : ℝ) * (a : ℝ) ≤ ((m : ℝ) + 1) * (b : ℝ) := by
    have hm : (a : ℝ) ≤ ((m : ℝ) + 1) * (q : ℝ) := by exact_mod_cast h2
    have hmul : (b : ℝ) / (q : ℝ) * (a : ℝ) ≤
        (b : ℝ) / (q : ℝ) * (((m : ℝ) + 1) * (q : ℝ)) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    calc (b : ℝ) / (q : ℝ) * (a : ℝ)
        ≤ (b : ℝ) / (q : ℝ) * (((m : ℝ) + 1) * (q : ℝ)) := hmul
      _ = ((m : ℝ) + 1) * (b : ℝ) := by field_simp [hqpos.ne']
  have hbq : (b : ℝ) ≤ (q : ℝ) := by exact_mod_cast hb
  rw [abs_le]
  constructor <;> nlinarith

private lemma exists_quasirandom_coloring_one {M k q : ℕ} (hM : 0 < M) (hq : 0 < q)
    (E : Fin k → Finset (Fin 1 → Fin M)) :
    ∃ c : (Fin 1 → Fin M) → Fin q,
      (∀ (π : Equiv.Perm (Fin 1)) (t : Fin 1 → Fin M), c (t ∘ π) = c t) ∧
      ∀ (b : ℕ), b ≤ q → ∀ (τ : Fin k → Bool)
        (A : Fin 1 → Finset (Fin 0 → Fin M)),
        |(#((atomFinset E τ ∩ faceInterFinset A).filter fun t ↦ (c t : ℕ) < b) : ℝ) /
            (M : ℝ) -
          ((b : ℝ) / (q : ℝ)) *
            (#(atomFinset E τ ∩ faceInterFinset A) : ℝ) / (M : ℝ)| ≤
          (q : ℝ) / (M : ℝ) := by
  classical
  let τOf : (Fin 1 → Fin M) → (Fin k → Bool) := fun t m ↦ decide (t ∈ E m)
  let eAtom : ∀ τ : Fin k → Bool, atomFinset E τ ≃ Fin #(atomFinset E τ) :=
    fun τ ↦ (atomFinset E τ).equivFin
  let c : (Fin 1 → Fin M) → Fin q := fun t ↦
    ⟨((eAtom (τOf t) ⟨t, mem_atomFinset.mpr fun _ ↦ rfl⟩).val) % q, Nat.mod_lt _ hq⟩
  have hc_atom : ∀ (τ : Fin k → Bool) (t : Fin 1 → Fin M) (ht : t ∈ atomFinset E τ),
      (c t : ℕ) = (eAtom τ ⟨t, ht⟩).val % q := by
    intro τ t ht
    have hτ : τOf t = τ := funext fun m ↦ mem_atomFinset.mp ht m
    change (eAtom (τOf t) ⟨t, mem_atomFinset.mpr fun _ ↦ rfl⟩).val % q =
      (eAtom τ ⟨t, ht⟩).val % q
    cases hτ
    rfl
  refine ⟨c, ?_, ?_⟩
  · intro π t
    have hπ : π = Equiv.refl (Fin 1) := Subsingleton.elim _ _
    subst hπ; rfl
  · intro b hb τ A
    have hface : faceInterFinset A = ∅ ∨ faceInterFinset A = Finset.univ := by
      by_cases h0 : (fun _ : Fin 0 ↦ (⟨0, hM⟩ : Fin M)) ∈ A 0
      · right
        ext t
        simp only [mem_faceInterFinset, Finset.mem_univ, iff_true]
        intro i
        have hi : i = 0 := Fin.eq_zero i
        subst hi
        have heq : (fun a : Fin 0 ↦ t ((0 : Fin 1).succAbove a)) =
            fun _ : Fin 0 ↦ (⟨0, hM⟩ : Fin M) := funext fun a ↦ Fin.elim0 a
        rwa [heq]
      · left
        ext t
        simp only [mem_faceInterFinset, Finset.notMem_empty, iff_false, not_forall]
        refine ⟨0, fun ht ↦ h0 ?_⟩
        have heq : (fun a : Fin 0 ↦ t ((0 : Fin 1).succAbove a)) =
            fun _ : Fin 0 ↦ (⟨0, hM⟩ : Fin M) := funext fun a ↦ Fin.elim0 a
        rwa [← heq]
    rcases hface with hEmpty | hUniv
    · rw [hEmpty, Finset.inter_empty, Finset.filter_empty, Finset.card_empty, Nat.cast_zero,
        zero_div, mul_zero, zero_div, sub_zero, abs_zero]
      positivity
    · rw [hUniv, Finset.inter_univ]
      have hcard_eq : #((atomFinset E τ).filter fun t ↦ (c t : ℕ) < b) =
          #((Finset.range #(atomFinset E τ)).filter fun r ↦ r % q < b) := by
        refine Finset.card_bij
          (fun t ht ↦ (eAtom τ ⟨t, (Finset.mem_filter.mp ht).1⟩).val) ?_ ?_ ?_
        · intro t ht
          have hmem := (Finset.mem_filter.mp ht).1
          have hlt := (Finset.mem_filter.mp ht).2
          simp only [Finset.mem_filter, Finset.mem_range]
          refine ⟨(eAtom τ ⟨t, hmem⟩).isLt, ?_⟩
          rwa [← hc_atom τ t hmem]
        · intro t₁ ht₁ t₂ ht₂ h
          have h1 := (Finset.mem_filter.mp ht₁).1
          have h2 := (Finset.mem_filter.mp ht₂).1
          have hfin : eAtom τ ⟨t₁, h1⟩ = eAtom τ ⟨t₂, h2⟩ := Fin.ext h
          exact congrArg Subtype.val ((eAtom τ).injective hfin)
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_range] at hr
          let x := (eAtom τ).symm ⟨r, hr.1⟩
          refine ⟨x.val, Finset.mem_filter.mpr ⟨x.property, ?_⟩, ?_⟩
          · rw [hc_atom τ x.val x.property]
            have hx : eAtom τ ⟨x.val, x.property⟩ = ⟨r, hr.1⟩ := by simp [x]
            rw [hx]
            exact hr.2
          · simp [x]
      rw [hcard_eq]
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      have hdisc := cyclic_mod_discrepancy #(atomFinset E τ) q b hq hb
      have hrew : (#((Finset.range #(atomFinset E τ)).filter fun r ↦ r % q < b) : ℝ) /
            (M : ℝ) -
          ((b : ℝ) / (q : ℝ)) * (#(atomFinset E τ) : ℝ) / (M : ℝ) =
          ((#((Finset.range #(atomFinset E τ)).filter fun r ↦ r % q < b) : ℝ) -
            (b : ℝ) / (q : ℝ) * (#(atomFinset E τ) : ℝ)) / (M : ℝ) := by ring
      rw [hrew, abs_div, abs_of_pos hMpos]
      exact div_le_div_of_nonneg_right hdisc hMpos.le

private lemma exists_quasirandom_coloring_succ {j' M k q : ℕ}
    (hM : 0 < M) (hq : 0 < q) (E : Fin k → Finset (Fin (j' + 1) → Fin M))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hunion : 2 * (((q + 1) * 2 ^ k * 2 ^ ((j' + 1) * M ^ j') : ℕ) : ℝ) *
      Real.exp (-δ ^ 2 * (M : ℝ) ^ (j' + 1) / (4 * ((j' + 1).factorial : ℝ))) < 1) :
    ∃ c : (Fin (j' + 1) → Fin M) → Fin q,
      (∀ (π : Equiv.Perm (Fin (j' + 1))) (t : Fin (j' + 1) → Fin M), c (t ∘ π) = c t) ∧
      ∀ (b : ℕ), b ≤ q → ∀ (τ : Fin k → Bool)
        (A : Fin (j' + 1) → Finset (Fin j' → Fin M)),
        |(#((atomFinset E τ ∩ faceInterFinset A).filter fun t ↦ (c t : ℕ) < b) : ℝ) /
            (M : ℝ) ^ (j' + 1) -
          ((b : ℝ) / (q : ℝ)) *
            (#(atomFinset E τ ∩ faceInterFinset A) : ℝ) / (M : ℝ) ^ (j' + 1)| ≤
          δ + ((j' + 1 : ℝ) ^ 2) / (M : ℝ) := by
  classical
  let Eset : Finset (Finset (Fin M)) := (Finset.univ : Finset (Fin M)).powersetCard (j' + 1)
  let cOf : (Eset → Fin q) → (Fin (j' + 1) → Fin M) → Fin q := fun col t ↦
    if h : Finset.univ.image t ∈ Eset then col ⟨Finset.univ.image t, h⟩ else ⟨0, hq⟩
  let badFor : Fin (q + 1) × (Fin k → Bool) × (Fin (j' + 1) → Finset (Fin j' → Fin M)) →
      Finset (Eset → Fin q) := fun p ↦
    let b := p.1.val
    let B := (atomFinset E p.2.1 ∩ faceInterFinset p.2.2).filter Function.Injective
    Finset.univ.filter fun col : Eset → Fin q ↦
      δ * (M : ℝ) ^ (j' + 1) ≤
        |(#(B.filter fun t ↦ (cOf col t : ℕ) < b) : ℝ) -
          ((b : ℝ) / (q : ℝ)) * (#B : ℝ)|
  have hbad_card : ∀ p, (#(badFor p) : ℝ) ≤
      2 * ((q : ℝ) ^ Fintype.card Eset *
        Real.exp (-δ ^ 2 * (M : ℝ) ^ (j' + 1) / (4 * ((j' + 1).factorial : ℝ)))) := by
    intro ⟨⟨b, hb_lt⟩, τ, A⟩
    have hb : b ≤ q := Nat.lt_succ_iff.mp hb_lt
    let B := (atomFinset E τ ∩ faceInterFinset A).filter Function.Injective
    let w : Eset → ℝ := fun e ↦
      (#(B.filter fun t ↦ Finset.univ.image t = e.val) : ℝ)
    have hB_maps : ∀ t ∈ B, Finset.univ.image t ∈ Eset := by
      intro t ht
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp ht).2]
      simp
    have hrew : ∀ col : Eset → Fin q,
        (#(B.filter fun t ↦ (cOf col t : ℕ) < b) : ℝ) - ((b : ℝ) / (q : ℝ)) * (#B : ℝ) =
        ∑ e : Eset, w e *
          ((if (col e : ℕ) < b then (1 : ℝ) else 0) - (b : ℝ) / (q : ℝ)) := by
      intro col
      have hfibB : (#B : ℝ) = ∑ e : Eset, w e := by
        have hnat : #B = ∑ e ∈ Eset, #(B.filter fun t ↦ Finset.univ.image t = e) :=
          Finset.card_eq_sum_card_fiberwise (f := fun t ↦ Finset.univ.image t) hB_maps
        rw [hnat, Nat.cast_sum, ← Finset.sum_attach Eset]
        rfl
      have hfibHit : (#(B.filter fun t ↦ (cOf col t : ℕ) < b) : ℝ) =
          ∑ e : Eset, w e * (if (col e : ℕ) < b then (1 : ℝ) else 0) := by
        have hnat : #(B.filter fun t ↦ (cOf col t : ℕ) < b) =
            ∑ e ∈ Eset, #((B.filter fun t ↦ (cOf col t : ℕ) < b).filter
              fun t ↦ Finset.univ.image t = e) :=
          Finset.card_eq_sum_card_fiberwise (f := fun t ↦ Finset.univ.image t)
            fun t ht ↦ hB_maps t (Finset.mem_filter.mp ht).1
        rw [hnat, Nat.cast_sum, ← Finset.sum_attach Eset]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        by_cases hlt : (col e : ℕ) < b
        · simp only [hlt, ↓reduceIte, mul_one]
          dsimp only [w]
          congr 2
          ext t
          simp only [Finset.mem_filter]
          constructor
          · intro h; exact ⟨h.1.1, h.2⟩
          · intro ⟨htB, himg⟩
            refine ⟨⟨htB, ?_⟩, himg⟩
            have hmem : Finset.univ.image t ∈ Eset := hB_maps t htB
            have heq : (⟨Finset.univ.image t, hmem⟩ : Eset) = e := Subtype.ext himg
            simpa [cOf, hmem, heq] using hlt
        · simp only [hlt, ↓reduceIte, mul_zero]
          have hempty : ((B.filter fun t ↦ (cOf col t : ℕ) < b).filter
              fun t ↦ Finset.univ.image t = e.val) = ∅ := by
            ext t
            simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro ⟨htB, hct⟩ himg
            have hmem : Finset.univ.image t ∈ Eset := hB_maps t htB
            have heq : (⟨Finset.univ.image t, hmem⟩ : Eset) = e := Subtype.ext himg
            simp only [cOf, hmem, ↓reduceDIte, heq] at hct
            exact hlt hct
          simp [hempty]
      rw [hfibHit, hfibB, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ by ring
    have hw0 : ∀ e : Eset, 0 ≤ w e := fun _ ↦ Nat.cast_nonneg _
    have hwW : ∀ e : Eset, w e ≤ ((j' + 1).factorial : ℝ) := by
      intro e
      have he : #e.val = j' + 1 := (Finset.mem_powersetCard.mp e.property).2
      have hsub : B.filter (fun t ↦ Finset.univ.image t = e.val) ⊆
          Finset.univ.filter (fun t ↦ Function.Injective t ∧ Finset.univ.image t = e.val) := by
        intro t ht
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        exact ⟨ht.1.2, ht.2⟩
      dsimp only [w]
      exact_mod_cast (Finset.card_le_card hsub).trans
        (card_injective_image_eq_le (j' + 1) M e.val he)
    have hVpos : (0 : ℝ) < ((j' + 1).factorial : ℝ) * (M : ℝ) ^ (j' + 1) := by
      have : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      have : (0 : ℝ) < ((j' + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (j' + 1)
      positivity
    have hsumV : ∑ e : Eset, w e ^ 2 ≤ ((j' + 1).factorial : ℝ) * (M : ℝ) ^ (j' + 1) := by
      have hB_le : (#B : ℝ) ≤ (M : ℝ) ^ (j' + 1) := by
        have hnat : #B ≤ Fintype.card (Fin (j' + 1) → Fin M) := Finset.card_le_univ B
        simpa [Fintype.card_fun, Fintype.card_fin] using (Nat.cast_le (α := ℝ)).mpr hnat
      have hfibB : ∑ e : Eset, w e = (#B : ℝ) := by
        have hnat : #B = ∑ e ∈ Eset, #(B.filter fun t ↦ Finset.univ.image t = e) :=
          Finset.card_eq_sum_card_fiberwise (f := fun t ↦ Finset.univ.image t) hB_maps
        rw [hnat, Nat.cast_sum, ← Finset.sum_attach Eset]
        rfl
      calc ∑ e : Eset, w e ^ 2
          ≤ ∑ e : Eset, ((j' + 1).factorial : ℝ) * w e := by
            refine Finset.sum_le_sum fun e _ ↦ ?_
            nlinarith [hw0 e, hwW e]
        _ = ((j' + 1).factorial : ℝ) * ∑ e : Eset, w e := (Finset.mul_sum _ _ _).symm
        _ = ((j' + 1).factorial : ℝ) * (#B : ℝ) := by rw [hfibB]
        _ ≤ ((j' + 1).factorial : ℝ) * (M : ℝ) ^ (j' + 1) :=
            mul_le_mul_of_nonneg_left hB_le (Nat.cast_nonneg _)
    have htpos : 0 < δ * (M : ℝ) ^ (j' + 1) := by
      have : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      positivity
    have htW : δ * (M : ℝ) ^ (j' + 1) * ((j' + 1).factorial : ℝ) ≤
        2 * (((j' + 1).factorial : ℝ) * (M : ℝ) ^ (j' + 1)) := by
      nlinarith [hVpos]
    have hhoef := hoeffding_weighted hq hb w hw0 hwW hVpos hsumV htpos htW
    have hexp_eq : -(δ * (M : ℝ) ^ (j' + 1)) ^ 2 /
        (4 * (((j' + 1).factorial : ℝ) * (M : ℝ) ^ (j' + 1))) =
        -δ ^ 2 * (M : ℝ) ^ (j' + 1) / (4 * ((j' + 1).factorial : ℝ)) := by
      have hMpow : (M : ℝ) ^ (j' + 1) ≠ 0 := by
        have : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
        positivity
      have hfac_ne : ((j' + 1).factorial : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.factorial_pos (j' + 1)).ne'
      field_simp [hMpow, hfac_ne]
    rw [hexp_eq] at hhoef
    have hfilt_eq : badFor (⟨b, hb_lt⟩, τ, A) =
        Finset.univ.filter fun col : Eset → Fin q ↦
          δ * (M : ℝ) ^ (j' + 1) ≤
            |∑ e : Eset, w e *
              ((if (col e : ℕ) < b then (1 : ℝ) else 0) - (b : ℝ) / (q : ℝ))| := by
      ext col
      simp only [badFor, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hrew col]
    rw [hfilt_eq]
    exact hhoef
  have hcard_idx : Fintype.card (Fin (q + 1) × (Fin k → Bool) ×
      (Fin (j' + 1) → Finset (Fin j' → Fin M))) =
      (q + 1) * 2 ^ k * 2 ^ ((j' + 1) * M ^ j') := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_finset, mul_assoc]
    rw [← pow_mul, mul_comm (M ^ j')]
  have hbad_lt : (#(Finset.univ.biUnion badFor) : ℝ) < (q : ℝ) ^ Fintype.card Eset := by
    have hqpow : (0 : ℝ) < (q : ℝ) ^ Fintype.card Eset := by
      have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      positivity
    calc (#(Finset.univ.biUnion badFor) : ℝ)
        ≤ ∑ p, (#(badFor p) : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _p : Fin (q + 1) × (Fin k → Bool) ×
            (Fin (j' + 1) → Finset (Fin j' → Fin M)),
            2 * ((q : ℝ) ^ Fintype.card Eset *
              Real.exp (-δ ^ 2 * (M : ℝ) ^ (j' + 1) / (4 * ((j' + 1).factorial : ℝ)))) :=
          Finset.sum_le_sum fun p _ ↦ hbad_card p
      _ = (q : ℝ) ^ Fintype.card Eset *
            (2 * (((q + 1) * 2 ^ k * 2 ^ ((j' + 1) * M ^ j') : ℕ) : ℝ) *
              Real.exp (-δ ^ 2 * (M : ℝ) ^ (j' + 1) / (4 * ((j' + 1).factorial : ℝ)))) := by
          rw [Finset.sum_const, Finset.card_univ, hcard_idx, nsmul_eq_mul]; ring
      _ < (q : ℝ) ^ Fintype.card Eset * 1 := mul_lt_mul_of_pos_left hunion hqpow
      _ = (q : ℝ) ^ Fintype.card Eset := mul_one _
  have hex_good : ∃ col : Eset → Fin q, col ∉ Finset.univ.biUnion badFor := by
    by_contra hall
    push Not at hall
    have huniv : Finset.univ.biUnion badFor = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr hall
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hbad_lt
    push_cast at hbad_lt
    exact lt_irrefl _ hbad_lt
  obtain ⟨col, hcol⟩ := hex_good
  refine ⟨cOf col, ?_, ?_⟩
  · intro π t
    have himg : Finset.univ.image (t ∘ π) = Finset.univ.image t := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨π i, hi⟩,
        fun ⟨i, hi⟩ ↦ ⟨π.symm i, by simpa using hi⟩⟩
    simp only [cOf, himg]
  · intro b hb τ A
    have hnot : col ∉ badFor (⟨b, Nat.lt_succ_of_le hb⟩, τ, A) :=
      fun h ↦ hcol (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, h⟩)
    simp only [badFor, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
    let B := atomFinset E τ ∩ faceInterFinset A
    let Binj := B.filter Function.Injective
    let Bbad := B.filter (fun t ↦ ¬ Function.Injective t)
    have hdisj : Disjoint Binj Bbad :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hunionB : B = Binj ∪ Bbad := by
      ext t; simp only [Binj, Bbad, Finset.mem_union, Finset.mem_filter]; tauto
    have hcardB : (#B : ℝ) = (#Binj : ℝ) + (#Bbad : ℝ) := by
      conv_lhs => rw [hunionB]
      exact_mod_cast Finset.card_union_of_disjoint hdisj
    have hcardBhit : (#(B.filter fun t ↦ (cOf col t : ℕ) < b) : ℝ) =
        (#(Binj.filter fun t ↦ (cOf col t : ℕ) < b) : ℝ) +
        (#(Bbad.filter fun t ↦ (cOf col t : ℕ) < b) : ℝ) := by
      conv_lhs => rw [hunionB, Finset.filter_union]
      exact_mod_cast Finset.card_union_of_disjoint
        (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have hBbad_le : (#Bbad : ℝ) ≤ ((j' + 1 : ℝ) ^ 2) * (M : ℝ) ^ j' := by
      have hsub : Bbad ⊆
          Finset.univ.filter (fun t : Fin (j' + 1) → Fin M ↦ ¬ Function.Injective t) :=
        fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩
      have hnat := (Finset.card_le_card hsub).trans (card_not_injective_le (j' + 1) M)
      have hcast : (#Bbad : ℝ) ≤ (((j' + 1) * (j' + 1) * M ^ j' : ℕ) : ℝ) := by
        simpa using (Nat.cast_le (α := ℝ)).mpr hnat
      push_cast at hcast
      linarith
    have hbad_diff : |(#(Bbad.filter fun t ↦ (cOf col t : ℕ) < b) : ℝ) -
        ((b : ℝ) / (q : ℝ)) * (#Bbad : ℝ)| ≤ (#Bbad : ℝ) := by
      have hle1 : (#(Bbad.filter fun t ↦ (cOf col t : ℕ) < b) : ℝ) ≤ (#Bbad : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      have hbq1 : (b : ℝ) / (q : ℝ) ≤ 1 := by
        have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
        exact (div_le_one this).mpr (by exact_mod_cast hb)
      have hbq0 : (0 : ℝ) ≤ (b : ℝ) / (q : ℝ) := by positivity
      rw [abs_le]
      constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) #Bbad,
        Nat.cast_nonneg (α := ℝ) #(Bbad.filter fun t ↦ (cOf col t : ℕ) < b)]
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hMpow_pos : (0 : ℝ) < (M : ℝ) ^ (j' + 1) := pow_pos hMpos _
    have hnum : |(#(B.filter fun t ↦ (cOf col t : ℕ) < b) : ℝ) -
        ((b : ℝ) / (q : ℝ)) * (#B : ℝ)| ≤
        δ * (M : ℝ) ^ (j' + 1) + ((j' + 1 : ℝ) ^ 2) * (M : ℝ) ^ j' := by
      have hsplit : (#(B.filter fun t ↦ (cOf col t : ℕ) < b) : ℝ) -
            ((b : ℝ) / (q : ℝ)) * (#B : ℝ) =
          ((#(Binj.filter fun t ↦ (cOf col t : ℕ) < b) : ℝ) -
            ((b : ℝ) / (q : ℝ)) * (#Binj : ℝ)) +
          ((#(Bbad.filter fun t ↦ (cOf col t : ℕ) < b) : ℝ) -
            ((b : ℝ) / (q : ℝ)) * (#Bbad : ℝ)) := by
        rw [hcardB, hcardBhit]; ring
      rw [hsplit]
      exact (abs_add_le _ _).trans (add_le_add hnot.le (hbad_diff.trans hBbad_le))
    have hrew : (#(B.filter fun t ↦ (cOf col t : ℕ) < b) : ℝ) / (M : ℝ) ^ (j' + 1) -
        ((b : ℝ) / (q : ℝ)) * (#B : ℝ) / (M : ℝ) ^ (j' + 1) =
        ((#(B.filter fun t ↦ (cOf col t : ℕ) < b) : ℝ) -
          ((b : ℝ) / (q : ℝ)) * (#B : ℝ)) / (M : ℝ) ^ (j' + 1) := by ring
    rw [hrew, abs_div, abs_of_pos hMpow_pos]
    calc |(#(B.filter fun t ↦ (cOf col t : ℕ) < b) : ℝ) -
          ((b : ℝ) / (q : ℝ)) * (#B : ℝ)| / (M : ℝ) ^ (j' + 1)
        ≤ (δ * (M : ℝ) ^ (j' + 1) + ((j' + 1 : ℝ) ^ 2) * (M : ℝ) ^ j') /
            (M : ℝ) ^ (j' + 1) :=
          div_le_div_of_nonneg_right hnum hMpow_pos.le
      _ = δ + ((j' + 1 : ℝ) ^ 2) / (M : ℝ) := by
          have hpow : (M : ℝ) ^ (j' + 1) = (M : ℝ) ^ j' * (M : ℝ) := pow_succ _ _
          have hMjne : (M : ℝ) ^ j' ≠ 0 := (pow_pos hMpos j').ne'
          rw [hpow]
          field_simp [hMpos.ne', hMjne]

/-- For any arity `j' + 1`, fast-growing sizes `∀ n, 8 ^ n ≤ N n`, and any countable sequence of
stage-wise events `E`, there exist symmetric colorings
`c n : (Fin (j' + 1) → Fin (N n)) → Fin (2 ^ n)` achieving stage-`n` discrepancy at most
`1 / (n + 1) ^ 2 + (j' + 1) ^ 2 / N n` for all sufficiently large `n`. -/
theorem eventually_stage_quasirandom {N : ℕ → ℕ} {j' : ℕ} (hN_fast : ∀ n, 8 ^ n ≤ N n)
    (E : ℕ → ∀ n : ℕ, Finset (Fin (j' + 1) → Fin (N n))) :
    ∃ c : ∀ n : ℕ, (Fin (j' + 1) → Fin (N n)) → Fin (2 ^ n),
      (∀ n (π : Equiv.Perm (Fin (j' + 1))) (t : Fin (j' + 1) → Fin (N n)),
        c n (t ∘ π) = c n t) ∧
      ∀ᶠ n : ℕ in atTop,
        ∀ (b : ℕ), b ≤ 2 ^ n → ∀ (τ : Fin (Nat.log 2 (n + 1)) → Bool)
          (A : Fin (j' + 1) → Finset (Fin j' → Fin (N n))),
          |(#((atomFinset (fun m : Fin (Nat.log 2 (n + 1)) ↦ E m.val n) τ ∩
                faceInterFinset A).filter fun t ↦ (c n t : ℕ) < b) : ℝ) /
              (N n : ℝ) ^ (j' + 1) -
            ((b : ℝ) / ((2 : ℝ) ^ n)) *
              (#(atomFinset (fun m : Fin (Nat.log 2 (n + 1)) ↦ E m.val n) τ ∩
                faceInterFinset A) : ℝ) / (N n : ℝ) ^ (j' + 1)| ≤
            1 / ((n : ℝ) + 1) ^ 2 + ((j' + 1 : ℝ) ^ 2) / (N n : ℝ) := by
  classical
  have hN : ∀ n, 0 < N n := fun n ↦ lt_of_lt_of_le (by positivity) (hN_fast n)
  have hsq_le_pow4 : ∀ n : ℕ, (n + 1) ^ 2 ≤ 4 ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
      rcases k with _ | k
      · norm_num
      · have hstep : (k + 1 + 2) ^ 2 ≤ 4 * (k + 1 + 1) ^ 2 := by
          calc (k + 1 + 2) ^ 2 = k * k + 6 * k + 9 := by ring
            _ ≤ 4 * (k * k) + 16 * k + 16 := by omega
            _ = 4 * (k + 1 + 1) ^ 2 := by ring
        calc (k + 1 + 1 + 1) ^ 2 = (k + 1 + 2) ^ 2 := rfl
          _ ≤ 4 * (k + 1 + 1) ^ 2 := hstep
          _ ≤ 4 * 4 ^ (k + 1) := Nat.mul_le_mul_left 4 ih
          _ = 4 ^ (k + 1 + 1) := by ring
  have hsucc_le_pow2 : ∀ n : ℕ, n + 1 ≤ 2 ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ k ih =>
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ]; omega
  rcases Nat.eq_zero_or_pos j' with rfl | _hj'
  · have hstep : ∀ n, ∃ c : (Fin 1 → Fin (N n)) → Fin (2 ^ n),
        (∀ (π : Equiv.Perm (Fin 1)) (t : Fin 1 → Fin (N n)), c (t ∘ π) = c t) ∧
        ∀ (b : ℕ), b ≤ 2 ^ n → ∀ (τ : Fin (Nat.log 2 (n + 1)) → Bool)
          (A : Fin 1 → Finset (Fin 0 → Fin (N n))),
          |(#((atomFinset (fun m : Fin (Nat.log 2 (n + 1)) ↦ E m.val n) τ ∩
                faceInterFinset A).filter fun t ↦ (c t : ℕ) < b) : ℝ) / (N n : ℝ) -
            ((b : ℝ) / ((2 : ℝ) ^ n)) *
              (#(atomFinset (fun m : Fin (Nat.log 2 (n + 1)) ↦ E m.val n) τ ∩
                faceInterFinset A) : ℝ) / (N n : ℝ)| ≤
            ((2 : ℝ) ^ n) / (N n : ℝ) := fun n ↦ by
      simpa using exists_quasirandom_coloring_one (hN n) (by positivity : 0 < 2 ^ n)
        (fun m : Fin (Nat.log 2 (n + 1)) ↦ E m.val n)
    choose c hc_sym hc_disc using hstep
    refine ⟨c, hc_sym, Eventually.of_forall fun n b hb τ A ↦ ?_⟩
    have h1 := hc_disc n b hb τ A
    have h28 : ((2 : ℝ) ^ n) / (N n : ℝ) ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
      have hNn : (8 : ℝ) ^ n ≤ (N n : ℝ) := by exact_mod_cast hN_fast n
      have h4R : ((n : ℝ) + 1) ^ 2 ≤ (4 : ℝ) ^ n := by exact_mod_cast hsq_le_pow4 n
      have hNpos : (0 : ℝ) < (N n : ℝ) := by exact_mod_cast hN n
      rw [div_le_div_iff₀ hNpos (by positivity), one_mul]
      calc (2 : ℝ) ^ n * ((n : ℝ) + 1) ^ 2 ≤ (2 : ℝ) ^ n * (4 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_left h4R (by positivity)
        _ = (8 : ℝ) ^ n := by rw [← mul_pow]; norm_num
        _ ≤ (N n : ℝ) := hNn
    have hnn : (0 : ℝ) ≤ ((0 + 1 : ℝ) ^ 2) / (N n : ℝ) := by positivity
    simp only [Nat.zero_add, pow_one, Nat.cast_zero]
    linarith
  · let C : ℕ := 4 * (j' + 1).factorial * (j' + 5)
    have hev : ∀ᶠ n : ℕ in atTop, C * (n + 1) ^ 5 < 8 ^ n :=
      eventually_mul_poly5_lt_eight_pow C
    have hgood : ∀ n, C * (n + 1) ^ 5 < 8 ^ n →
        2 * (((2 ^ n + 1) * 2 ^ (Nat.log 2 (n + 1)) * 2 ^ ((j' + 1) * (N n) ^ j') : ℕ) : ℝ) *
          Real.exp (-(1 / ((n : ℝ) + 1) ^ 2) ^ 2 * (N n : ℝ) ^ (j' + 1) /
            (4 * ((j' + 1).factorial : ℝ))) < 1 := by
      intro n hn
      have hlog : 2 ^ Nat.log 2 (n + 1) ≤ n + 1 :=
        Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
      have hq1 : 2 ^ n + 1 ≤ 2 ^ (n + 1) := by
        have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        rw [pow_succ]; omega
      have hcnt_nat : 2 * ((2 ^ n + 1) * 2 ^ Nat.log 2 (n + 1) * 2 ^ ((j' + 1) * (N n) ^ j')) ≤
          2 ^ (2 * n + 2 + (j' + 1) * (N n) ^ j') := by
        have h1 : (2 ^ n + 1) * 2 ^ Nat.log 2 (n + 1) ≤ 2 ^ (n + 1) * 2 ^ n :=
          Nat.mul_le_mul hq1 (hlog.trans (hsucc_le_pow2 n))
        calc 2 * ((2 ^ n + 1) * 2 ^ Nat.log 2 (n + 1) * 2 ^ ((j' + 1) * (N n) ^ j'))
            ≤ 2 * (2 ^ (n + 1) * 2 ^ n * 2 ^ ((j' + 1) * (N n) ^ j')) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ h1)
          _ = 2 ^ (2 * n + 2 + (j' + 1) * (N n) ^ j') := by
              rw [← pow_add, ← pow_add, ← pow_succ']
              congr 1; omega
      have hcnt_exp : 2 * (((2 ^ n + 1) * 2 ^ Nat.log 2 (n + 1) *
          2 ^ ((j' + 1) * (N n) ^ j') : ℕ) : ℝ) ≤
          Real.exp ((2 * n + 2 + (j' + 1) * (N n) ^ j' : ℕ) : ℝ) := by
        calc 2 * (((2 ^ n + 1) * 2 ^ Nat.log 2 (n + 1) *
              2 ^ ((j' + 1) * (N n) ^ j') : ℕ) : ℝ)
            = (((2 * ((2 ^ n + 1) * 2 ^ Nat.log 2 (n + 1) *
                2 ^ ((j' + 1) * (N n) ^ j')) : ℕ)) : ℝ) := by push_cast; ring
          _ ≤ ((2 ^ (2 * n + 2 + (j' + 1) * (N n) ^ j') : ℕ) : ℝ) := by
              exact_mod_cast hcnt_nat
          _ = (2 : ℝ) ^ (2 * n + 2 + (j' + 1) * (N n) ^ j') := by push_cast; rfl
          _ ≤ Real.exp ((2 * n + 2 + (j' + 1) * (N n) ^ j' : ℕ) : ℝ) := two_pow_le_exp _
      have hexp_lt : ((2 * n + 2 + (j' + 1) * (N n) ^ j' : ℕ) : ℝ) <
          (1 / ((n : ℝ) + 1) ^ 2) ^ 2 * (N n : ℝ) ^ (j' + 1) /
            (4 * ((j' + 1).factorial : ℝ)) := by
        have hMj_ge1 : 1 ≤ (N n) ^ j' := Nat.one_le_pow _ _ (hN n)
        have hlin : 2 * n + 2 + (j' + 1) * (N n) ^ j' ≤ (j' + 5) * (n + 1) * (N n) ^ j' := by
          have h1 : 2 * n + 2 ≤ 2 * (n + 1) * (N n) ^ j' := by
            calc 2 * n + 2 = 2 * (n + 1) * 1 := by ring
              _ ≤ 2 * (n + 1) * (N n) ^ j' := Nat.mul_le_mul_left _ hMj_ge1
          have h2 : (j' + 1) * (N n) ^ j' ≤ (j' + 3) * (n + 1) * (N n) ^ j' := by
            refine Nat.mul_le_mul_right _ ?_
            nlinarith
          nlinarith
        have hC_lt : 4 * (j' + 1).factorial * (n + 1) ^ 4 *
            (2 * n + 2 + (j' + 1) * (N n) ^ j') < (N n) ^ (j' + 1) := by
          calc 4 * (j' + 1).factorial * (n + 1) ^ 4 * (2 * n + 2 + (j' + 1) * (N n) ^ j')
              ≤ 4 * (j' + 1).factorial * (n + 1) ^ 4 * ((j' + 5) * (n + 1) * (N n) ^ j') :=
                Nat.mul_le_mul_left _ hlin
            _ = C * (n + 1) ^ 5 * (N n) ^ j' := by dsimp only [C]; ring
            _ < 8 ^ n * (N n) ^ j' := Nat.mul_lt_mul_of_pos_right hn (by positivity)
            _ ≤ (N n) * (N n) ^ j' := Nat.mul_le_mul_right _ (hN_fast n)
            _ = (N n) ^ (j' + 1) := by rw [pow_succ']
        have hC_ltR : (4 * ((j' + 1).factorial : ℝ)) * ((n : ℝ) + 1) ^ 4 *
            ((2 * n + 2 + (j' + 1) * (N n) ^ j' : ℕ) : ℝ) < (N n : ℝ) ^ (j' + 1) := by
          exact_mod_cast hC_lt
        have hden : (0 : ℝ) < 4 * ((j' + 1).factorial : ℝ) := by
          have : (0 : ℝ) < ((j' + 1).factorial : ℝ) := by
            exact_mod_cast Nat.factorial_pos (j' + 1)
          positivity
        rw [lt_div_iff₀ hden]
        have hpow4 : (1 / ((n : ℝ) + 1) ^ 2) ^ 2 = 1 / ((n : ℝ) + 1) ^ 4 := by
          field_simp
        rw [hpow4, one_div_mul_eq_div,
          lt_div_iff₀ (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ 4)]
        linarith
      calc 2 * (((2 ^ n + 1) * 2 ^ Nat.log 2 (n + 1) * 2 ^ ((j' + 1) * (N n) ^ j') : ℕ) : ℝ) *
            Real.exp (-(1 / ((n : ℝ) + 1) ^ 2) ^ 2 * (N n : ℝ) ^ (j' + 1) /
              (4 * ((j' + 1).factorial : ℝ)))
          ≤ Real.exp ((2 * n + 2 + (j' + 1) * (N n) ^ j' : ℕ) : ℝ) *
              Real.exp (-(1 / ((n : ℝ) + 1) ^ 2) ^ 2 * (N n : ℝ) ^ (j' + 1) /
                (4 * ((j' + 1).factorial : ℝ))) :=
            mul_le_mul_of_nonneg_right hcnt_exp (Real.exp_pos _).le
        _ = Real.exp (((2 * n + 2 + (j' + 1) * (N n) ^ j' : ℕ) : ℝ) -
              (1 / ((n : ℝ) + 1) ^ 2) ^ 2 * (N n : ℝ) ^ (j' + 1) /
                (4 * ((j' + 1).factorial : ℝ))) := by
            rw [← Real.exp_add]; congr 1; ring
        _ < Real.exp 0 := Real.exp_lt_exp.mpr (sub_neg.mpr hexp_lt)
        _ = 1 := Real.exp_zero
    have hstep : ∀ n, ∃ c : (Fin (j' + 1) → Fin (N n)) → Fin (2 ^ n),
        (∀ (π : Equiv.Perm (Fin (j' + 1))) (t : Fin (j' + 1) → Fin (N n)),
          c (t ∘ π) = c t) ∧
        (C * (n + 1) ^ 5 < 8 ^ n →
          ∀ (b : ℕ), b ≤ 2 ^ n → ∀ (τ : Fin (Nat.log 2 (n + 1)) → Bool)
            (A : Fin (j' + 1) → Finset (Fin j' → Fin (N n))),
            |(#((atomFinset (fun m : Fin (Nat.log 2 (n + 1)) ↦ E m.val n) τ ∩
                  faceInterFinset A).filter fun t ↦ (c t : ℕ) < b) : ℝ) /
                (N n : ℝ) ^ (j' + 1) -
              ((b : ℝ) / ((2 : ℝ) ^ n)) *
                (#(atomFinset (fun m : Fin (Nat.log 2 (n + 1)) ↦ E m.val n) τ ∩
                  faceInterFinset A) : ℝ) / (N n : ℝ) ^ (j' + 1)| ≤
              1 / ((n : ℝ) + 1) ^ 2 + ((j' + 1 : ℝ) ^ 2) / (N n : ℝ)) := by
      intro n
      by_cases hn : C * (n + 1) ^ 5 < 8 ^ n
      · have hδ0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) ^ 2 := by positivity
        have hδ1 : 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 := by
          rw [div_le_one (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
        obtain ⟨c, hsym, hdisc⟩ := exists_quasirandom_coloring_succ (hN n)
          (by positivity : 0 < 2 ^ n) (fun m : Fin (Nat.log 2 (n + 1)) ↦ E m.val n)
          hδ0 hδ1 (hgood n hn)
        exact ⟨c, hsym, fun _ ↦ by simpa using hdisc⟩
      · exact ⟨fun _ ↦ ⟨0, by positivity⟩, fun _ _ ↦ rfl, fun h ↦ absurd h hn⟩
    choose c hc_sym hc_disc using hstep
    exact ⟨c, hc_sym, hev.mono fun n hn ↦ hc_disc n hn⟩

end FiniteQuasirandom

end TauCeti.UniformHypergraph.InducedRemoval
