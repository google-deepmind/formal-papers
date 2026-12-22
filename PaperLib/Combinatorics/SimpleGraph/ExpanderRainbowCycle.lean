module

public import PaperLib.Combinatorics.EdgeColoring.RainbowCycle
public import PaperLib.Combinatorics.SimpleGraph.SublinearExpander

import PaperLib.Combinatorics.SimpleGraph.RainbowReachability
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Rainbow Cycles in Properly Edge-Colored Robust Sublinear Expanders

This module proves Proposition 5.1 of Alon–Bucić–Sauermann–Zakharov–Zamir (*Proc. London Math.
Soc.* (3) 130 (2025), e70010): every properly edge-colored robust sublinear expander `G` of order
`n = Fintype.card V` satisfying `10 ≤ log (log n)` and
`10 ^ 7 * log n * log (log n) ≤ G.avgDegree` contains a rainbow cycle
(`SimpleGraph.IsRobustSublinearExpander.hasRainbowCycle_of_avgDegree_ge`), together with a concrete
`K_2` vs `K_3` witness (`SimpleGraph.exists_nontrivial_expander_rainbowCycle_witness`).

Iterating the step-by-2 truncated expectation recurrence
(`SimpleGraph.IsRobustSublinearExpander.le_rainbowReachable_step_by_two`) across `M = L / 4` odd
offsets yields the step-by-`L` probability decay `≤ (1 / 4) ^ k` (ABSZZ Lemma 5.3). Telescoping over
`k = 1,..., K = ⌈log (log n)⌉₊` shows that a uniform random color subset `A₀` reaches at least
`n / √e` vertices with probability at least `2 / 3`; by uniform complement symmetry between `A₀`
and `A₀ᶜ`, some palette `A` satisfies `#U(A) + #U(Aᶜ) > n + 1`, producing a non-base vertex in
`U(A) ∩ U(Aᶜ)` and hence a rainbow cycle.

## Main declarations

* `SimpleGraph.IsRobustSublinearExpander.hasRainbowCycle_of_avgDegree_ge`
* `SimpleGraph.exists_nontrivial_expander_rainbowCycle_witness`

## Source correspondence

*
  `SimpleGraph.IsRobustSublinearExpander.hasRainbowCycle_of_avgDegree_ge` and
  `SimpleGraph.exists_nontrivial_expander_rainbowCycle_witness`
  (Alon–Bucić–Sauermann–Zakharov–Zamir, *Proc. London Math. Soc.* (3) 130 (2025), e70010,
  Proposition 5.1 and Lemma 5.3).
-/

@[expose] public section

open scoped Finset
open ProbabilityTheory PaperLib.ProbabilityTheory

namespace SimpleGraph

section Helpers

private lemma distExpect_le_of_pointwise {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}
    (hp : IsProbDist p) {X Y : Ω → ℝ} (h : ∀ ω, X ω ≤ Y ω) :
    distExpect p X ≤ distExpect p Y := by
  rw [distExpect_def, distExpect_def]
  exact Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (h ω) (hp.nonneg ω)

private lemma distExpect_const_val {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : IsProbDist p)
    (c : ℝ) : distExpect p (fun _ ↦ c) = c := by
  rw [distExpect_def, ← Finset.sum_mul, hp.sum_eq_one, one_mul]

private lemma distProb_exists_mem_le_sum {Ω α : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : IsProbDist p)
    (S : Finset α) (E : α → Ω → Prop) :
    distProb p (fun ω ↦ ∃ a ∈ S, E a ω) ≤ ∑ a ∈ S, distProb p (E a) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, distProb_def]
    simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have h1 : distProb p (fun ω ↦ ∃ x ∈ insert a t, E x ω) ≤
        distProb p (fun ω ↦ E a ω ∨ ∃ x ∈ t, E x ω) :=
      IsProbDist.distProb_mono hp fun ω ⟨x, hx, hEx⟩ ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hxt
        · exact Or.inl hEx
        · exact Or.inr ⟨x, hxt, hEx⟩
    exact h1.trans ((IsProbDist.distProb_or_le hp _ _).trans (add_le_add_right ih _))

private lemma exists_step_transition {P : ℕ → Prop} :
    ∀ K : ℕ, P 0 → ¬ P K → ∃ k ∈ Finset.Icc 1 K, P (k - 1) ∧ ¬ P k
  | 0, h0, hn0 => (hn0 h0).elim
  | K + 1, h0, hnK1 => by
    by_cases hPK : P K
    · exact ⟨K + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hPK, hnK1⟩
    · obtain ⟨k, hk, hstep⟩ := exists_step_transition K h0 hPK
      have hk' := Finset.mem_Icc.mp hk
      exact ⟨k, Finset.mem_Icc.mpr ⟨hk'.1, by omega⟩, hstep⟩

private lemma sum_quarter_pow_le_third (K : ℕ) :
    (∑ k ∈ Finset.Icc 1 K, (1 / 4 : ℝ) ^ k) ≤ 1 / 3 := by
  suffices h : (∑ k ∈ Finset.Icc 1 K, (1 / 4 : ℝ) ^ k) = (1 / 3) * (1 - (1 / 4 : ℝ) ^ K) by
    rw [h]
    have : 0 ≤ (1 / 4 : ℝ) ^ K := by positivity
    linarith
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ K + 1), ih, pow_succ]
    ring

private lemma exp_half_le_one_add {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (t / 2) ≤ 1 + t := by
  have h1 := Real.add_one_le_exp (-(t / 2))
  have h2 : (1 - t / 2) * Real.exp (t / 2) ≤ 1 := by
    calc (1 - t / 2) * Real.exp (t / 2)
        = (-(t / 2) + 1) * Real.exp (t / 2) := by ring
      _ ≤ Real.exp (-(t / 2)) * Real.exp (t / 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; norm_num
  have h3 : 1 ≤ (1 - t / 2) * (1 + t) := by nlinarith
  have hpos : 0 < 1 - t / 2 := by linarith
  nlinarith

private lemma two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by
  linarith [Real.exp_one_gt_d9]

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  linarith [Real.exp_one_lt_d9]

private lemma sixty_mul_four_pow_le_exp :
    ∀ k : ℕ, 1 ≤ k → (60 : ℝ) * (4 : ℝ) ^ k ≤ Real.exp ((5 / 2 : ℝ) * (10 : ℝ) ^ k)
  | 0, hk => by omega
  | 1, _ => by
    have h2 : (2 : ℝ) ^ 25 ≤ (Real.exp 1) ^ 25 :=
      pow_le_pow_left₀ zero_le_two two_lt_exp_one.le 25
    rw [← Real.exp_natCast_mul] at h2
    norm_num at h2 ⊢
    linarith
  | k + 2, _ => by
    have ih := sixty_mul_four_pow_le_exp (k + 1) (by omega)
    have hdiff : (5 / 2 : ℝ) * (10 : ℝ) ^ (k + 1) + 4 ≤ (5 / 2 : ℝ) * (10 : ℝ) ^ (k + 2) := by
      have hk1 : (1 : ℝ) ≤ (10 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
      rw [pow_succ (10 : ℝ) (k + 1)]
      linarith
    have hexp4 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp 4]
    calc (60 : ℝ) * (4 : ℝ) ^ (k + 2)
        = ((60 : ℝ) * (4 : ℝ) ^ (k + 1)) * 4 := by rw [pow_succ]; ring
      _ ≤ Real.exp ((5 / 2 : ℝ) * (10 : ℝ) ^ (k + 1)) * Real.exp 4 :=
        mul_le_mul ih hexp4 (by norm_num) (Real.exp_pos _).le
      _ = Real.exp ((5 / 2 : ℝ) * (10 : ℝ) ^ (k + 1) + 4) := (Real.exp_add _ _).symm
      _ ≤ Real.exp ((5 / 2 : ℝ) * (10 : ℝ) ^ (k + 2)) := Real.exp_le_exp.mpr hdiff

private lemma two_mul_four_pow_le_exp :
    ∀ k : ℕ, 1 ≤ k → (2 : ℝ) * (4 : ℝ) ^ k ≤ Real.exp ((13 / 24 : ℝ) * (10 : ℝ) ^ k)
  | 0, hk => by omega
  | 1, _ => by
    have h2 : (2 : ℝ) ^ 5 ≤ (Real.exp 1) ^ 5 :=
      pow_le_pow_left₀ zero_le_two two_lt_exp_one.le 5
    rw [← Real.exp_natCast_mul] at h2
    have hle : Real.exp 5 ≤ Real.exp ((13 / 24 : ℝ) * (10 : ℝ) ^ 1) :=
      Real.exp_le_exp.mpr (by norm_num)
    norm_num at h2 ⊢
    linarith
  | k + 2, _ => by
    have ih := two_mul_four_pow_le_exp (k + 1) (by omega)
    have hdiff :
        (13 / 24 : ℝ) * (10 : ℝ) ^ (k + 1) + 4 ≤ (13 / 24 : ℝ) * (10 : ℝ) ^ (k + 2) := by
      have hk1 : (1 : ℝ) ≤ (10 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
      rw [pow_succ (10 : ℝ) (k + 1)]
      linarith
    have hexp4 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp 4]
    calc (2 : ℝ) * (4 : ℝ) ^ (k + 2)
        = ((2 : ℝ) * (4 : ℝ) ^ (k + 1)) * 4 := by rw [pow_succ]; ring
      _ ≤ Real.exp ((13 / 24 : ℝ) * (10 : ℝ) ^ (k + 1)) * Real.exp 4 :=
        mul_le_mul ih hexp4 (by norm_num) (Real.exp_pos _).le
      _ = Real.exp ((13 / 24 : ℝ) * (10 : ℝ) ^ (k + 1) + 4) := (Real.exp_add _ _).symm
      _ ≤ Real.exp ((13 / 24 : ℝ) * (10 : ℝ) ^ (k + 2)) := Real.exp_le_exp.mpr hdiff

private lemma stepRetention_bounds {T : ℕ} (hT : 2 ≤ T) :
    (0 : ℝ) < (T : ℝ) ∧ 0 < 1 - 1 / (T : ℝ) ∧ 1 - 1 / (T : ℝ) < 1 := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have h1 : 0 < 1 / (T : ℝ) := by positivity
  have h2 : 1 / (T : ℝ) < 1 := (div_lt_one hT_pos).mpr (by exact_mod_cast (by omega : 1 < T))
  exact ⟨hT_pos, by linarith, by linarith⟩

/-- Uniform marginal symmetry at level `0` of `nestedChainWeight`: `{a | 0 < (ω a).1}` and its
complement `{a | 0 < (ω a).1}ᶜ` have identical distributions. -/
private lemma distProb_compl_zero_nestedChainWeight {α : Type*} [Fintype α] [DecidableEq α]
    {T : ℕ} (hT2 : 2 ≤ T) (Q : Set α → Prop) :
    let p := 1 - 1 / (T : ℝ)
    let w0 : α → Fin (T + 2) → ℝ := fun _ ↦ nestedChainWeight T (1 / 2) p
    distProb (piWeight w0) (fun ω ↦ Q {a : α | 0 < (ω a).val}ᶜ) =
      distProb (piWeight w0) (fun ω ↦ Q {a : α | 0 < (ω a).val}) := by
  intro p w0
  have ⟨hT_pos, hp_pos, hp_lt⟩ : (0 : ℝ) < (T : ℝ) ∧ 0 < p ∧ p < 1 := stepRetention_bounds hT2
  have hw0 : ∀ a, IsProbDist (w0 a) :=
    fun _ ↦ isProbDist_nestedChainWeight (by norm_num) (by norm_num) hp_pos.le hp_lt.le
  have hcoord_half : ∀ b : Bool,
      distProb (nestedChainWeight T (1 / 2) p) (fun r ↦ decide (0 < r.val) = b) = 1 / 2 := by
    intro b
    rw [distProb_nestedChainWeight_decide T (1 / 2) p (Nat.zero_le T) b]
    cases b <;> simp; norm_num
  have hfiber_half : ∀ B : α → Bool,
      distProb (piWeight w0) (fun ω ↦ ∀ a, decide (0 < (ω a).val) = B a) =
        (1 / 2 : ℝ) ^ Fintype.card α := by
    intro B
    let ind : α → Fin (T + 2) → ℝ :=
      fun a r ↦ @ite ℝ (decide (0 < r.val) = B a) (Classical.propDecidable _) 1 0
    have hprod := distExpect_prod_piWeight hw0 Finset.univ ind
    have hlhs : distExpect (piWeight w0) (fun ω ↦ ∏ a ∈ Finset.univ, ind a (ω a)) =
        distProb (piWeight w0) (fun ω ↦ ∀ a, decide (0 < (ω a).val) = B a) := by
      rw [distExpect_def, distProb_def]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases hall : ∀ a, decide (0 < (ω a).val) = B a
      · rw [ite_eq_left hall]
        have hp1 : (∏ a ∈ Finset.univ, ind a (ω a)) = 1 :=
          Finset.prod_eq_one fun a _ ↦ ite_eq_left (hall a)
        rw [hp1, mul_one]
      · rw [ite_eq_right hall]
        push Not at hall
        obtain ⟨a₀', ha₀'⟩ := hall
        have hp0 : (∏ a ∈ Finset.univ, ind a (ω a)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ a₀') (ite_eq_right ha₀')
        rw [hp0, mul_zero]
    rw [← hlhs, hprod]
    have hrhs : (∏ a ∈ (Finset.univ : Finset α), ∑ s : Fin (T + 2), w0 a s * ind a s) =
        ∏ _ ∈ (Finset.univ : Finset α), (1 / 2 : ℝ) := by
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      rw [← hcoord_half (B a), distProb_def]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp [w0, ind]
      by_cases hr : decide (0 < r.val) = B a
      · rw [ite_eq_left hr, ite_eq_left hr, mul_one]
      · rw [ite_eq_right hr, ite_eq_right hr, mul_zero]
    rw [hrhs, Finset.prod_const, Finset.card_univ]
  let setB : (α → Bool) → Set α := fun B ↦ {a | B a = true}
  have hexpand : ∀ R : Set α → Prop,
      distProb (piWeight w0) (fun ω ↦ R {a : α | 0 < (ω a).val}) =
        ∑ B : α → Bool,
          @ite ℝ (R (setB B)) (Classical.propDecidable _)
            ((1 / 2 : ℝ) ^ Fintype.card α) 0 := by
    intro R
    have h1 : (∑ B : α → Bool,
          @ite ℝ (R (setB B)) (Classical.propDecidable _)
            (distProb (piWeight w0) (fun ω ↦ ∀ a, decide (0 < (ω a).val) = B a)) 0) =
        distProb (piWeight w0) (fun ω ↦ R {a : α | 0 < (ω a).val}) := by
      simp only [distProb_def]
      have hsum_in : ∀ B : α → Bool,
          (@ite ℝ (R (setB B)) (Classical.propDecidable _)
            (∑ ω : α → Fin (T + 2),
              @ite ℝ (∀ a, decide (0 < (ω a).val) = B a) (Classical.propDecidable _)
                (piWeight w0 ω) 0) 0) =
            ∑ ω : α → Fin (T + 2),
              if B = (fun a ↦ decide (0 < (ω a).val)) then
                @ite ℝ (R (setB B)) (Classical.propDecidable _) (piWeight w0 ω) 0
              else 0 := by
        intro B
        by_cases hRB : R (setB B)
        · rw [ite_eq_left hRB]
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          by_cases hB : B = fun a ↦ decide (0 < (ω a).val)
          · have hall : ∀ a, decide (0 < (ω a).val) = B a := fun a ↦ (congrFun hB a).symm
            rw [ite_eq_left hall, ite_eq_left hB, ite_eq_left hRB]
          · have hnall : ¬ ∀ a, decide (0 < (ω a).val) = B a :=
              fun h ↦ hB (funext fun a ↦ (h a).symm)
            rw [ite_eq_right hnall, ite_eq_right hB]
        · rw [ite_eq_right hRB]
          symm
          refine Finset.sum_eq_zero fun ω _ ↦ ?_
          by_cases hB : B = fun a ↦ decide (0 < (ω a).val)
          · rw [ite_eq_left hB, ite_eq_right hRB]
          · rw [ite_eq_right hB]
      simp_rw [hsum_in]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [Finset.sum_ite_eq' Finset.univ (fun a ↦ decide (0 < (ω a).val))]
      simp only [Finset.mem_univ, ↓reduceIte]
      have hset_eq : setB (fun a ↦ decide (0 < (ω a).val)) = {a : α | 0 < (ω a).val} := by
        ext a
        simp [setB]
      rw [hset_eq]
    simp_rw [hfiber_half] at h1
    exact h1.symm
  rw [hexpand (fun A ↦ Q Aᶜ), hexpand Q]
  let negEqv : (α → Bool) ≃ (α → Bool) :=
    { toFun := fun B a ↦ !(B a)
      invFun := fun B a ↦ !(B a)
      left_inv := fun B ↦ funext fun a ↦ Bool.not_not (B a)
      right_inv := fun B ↦ funext fun a ↦ Bool.not_not (B a) }
  rw [← Equiv.sum_comp negEqv]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  have hcompl_eq : (setB (negEqv B))ᶜ = setB B := by
    ext a
    simp [setB, negEqv]
  rw [hcompl_eq]

/-- **ABSZZ Lemma 5.3**: for each `1 ≤ k ≤ K`, the probability that `#U(A_{(k-1)L}) < s(k - 1)` and
`s(k) ≤ #U(A_{kL})` is at most `(1 / 4) ^ k`. -/
private lemma step_by_L_rainbowReachable {V α : Type*} [Fintype V] [DecidableEq V]
    [Fintype α] [DecidableEq α] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsRobustSublinearExpander) {c : G.EdgeLabeling α} (hc : G.IsProperEdgeColoring c)
    (x : V) (hlogn_pos : 0 < Real.log (Fintype.card V : ℝ)) (hd_pos : 0 < G.avgDegree)
    {K M k : ℕ} (hK2 : 2 ≤ K) (hM1 : 1 ≤ M)
    (hM_lb : 25000 * Real.log (Fintype.card V : ℝ) ≤ (M : ℝ))
    (h12T : 12 * ((K * (4 * M) : ℕ) : ℝ) ≤ (⌈G.avgDegree⌉₊ : ℝ))
    (hD_ub : (⌈G.avgDegree⌉₊ : ℝ) ≤ (15 / 14 : ℝ) * G.avgDegree)
    (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    let L := 4 * M
    let T := K * L
    let s : ℕ → ℝ := fun r ↦ (Fintype.card V : ℝ) * Real.exp (-(1 / 2 : ℝ) * (10 : ℝ) ^ r)
    distProb (piWeight fun _ : α ↦ nestedChainWeight T (1 / 2) (1 - 1 / (T : ℝ))) (fun ω ↦
      (#(G.rainbowReachable c x {a | (k - 1) * L < (ω a).val}) : ℝ) < s (k - 1) ∧
        s k ≤ (#(G.rainbowReachable c x {a | k * L < (ω a).val}) : ℝ)) ≤
      (1 / 4 : ℝ) ^ k := by
  intro L T s
  let n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hG.1
  have hL1 : 1 ≤ L := by dsimp [L]; omega
  have hT2 : 2 ≤ T := by
    have : 2 * 4 ≤ K * L := Nat.mul_le_mul hK2 (by dsimp [L]; omega)
    dsimp [T]
    omega
  have hL_lb : 100000 * Real.log (n : ℝ) ≤ (L : ℝ) := by
    have : (L : ℝ) = 4 * (M : ℝ) := by dsimp [L]; push_cast; ring
    dsimp [n]
    linarith
  have hLD : L ≤ ⌈G.avgDegree⌉₊ := by
    have hLT : L ≤ 12 * T := by
      have : 1 * L ≤ K * L := Nat.mul_le_mul_right L (by omega)
      dsimp [T]
      omega
    have hreal : (L : ℝ) ≤ (⌈G.avgDegree⌉₊ : ℝ) :=
      le_trans (by exact_mod_cast hLT : (L : ℝ) ≤ (12 * T : ℕ)) (by push_cast; exact h12T)
    exact_mod_cast hreal
  let p : ℝ := 1 - 1 / (T : ℝ)
  have ⟨hT_pos, hp_pos, hp_lt⟩ : (0 : ℝ) < (T : ℝ) ∧ 0 < p ∧ p < 1 := stepRetention_bounds hT2
  let w0 : α → Fin (T + 2) → ℝ := fun _ ↦ nestedChainWeight T (1 / 2) p
  have hw0 : ∀ a, IsProbDist (w0 a) :=
    fun _ ↦ isProbDist_nestedChainWeight (by norm_num) (by norm_num) hp_pos.le hp_lt.le
  have hW : IsProbDist (piWeight w0) := isProbDist_piWeight hw0
  let i₀ : ℕ := (k - 1) * L
  let Ev : (α → Fin (T + 2)) → Prop := fun ω ↦
    (#(G.rainbowReachable c x {a | i₀ < (ω a).val}) : ℝ) < s (k - 1)
  let Z : ℕ → ℝ := fun m ↦
    distExpect (piWeight w0) (fun ω ↦
      @ite ℝ (Ev ω) (Classical.propDecidable _)
        (#(G.rainbowReachable c x {a | m < (ω a).val}) : ℝ) 0)
  have hsk_pos : 0 < s k := by dsimp [s]; positivity
  by_cases hZ_small : Z (k * L) ≤ s k * (1 / 4 : ℝ) ^ k
  · have hmono : distProb (piWeight w0) (fun ω ↦
        Ev ω ∧ s k ≤ (#(G.rainbowReachable c x {a | k * L < (ω a).val}) : ℝ)) ≤
        distProb (piWeight w0) (fun ω ↦ s k ≤
          @ite ℝ (Ev ω) (Classical.propDecidable _)
            (#(G.rainbowReachable c x {a | k * L < (ω a).val}) : ℝ) 0) := by
      refine IsProbDist.distProb_mono hW fun ω ⟨hEv, hge⟩ ↦ ?_
      rw [ite_eq_left hEv]
      exact hge
    have hmark := IsProbDist.distProb_ge_le_div hW
      (X := fun ω ↦ @ite ℝ (Ev ω) (Classical.propDecidable _)
        (#(G.rainbowReachable c x {a | k * L < (ω a).val}) : ℝ) 0)
      (fun ω ↦ by by_cases h : Ev ω <;> simp [h]) hsk_pos
    calc distProb (piWeight w0) (fun ω ↦
          Ev ω ∧ s k ≤ (#(G.rainbowReachable c x {a | k * L < (ω a).val}) : ℝ))
        ≤ Z (k * L) / s k := hmono.trans hmark
      _ ≤ (s k * (1 / 4 : ℝ) ^ k) / s k :=
          div_le_div_of_nonneg_right hZ_small hsk_pos.le
      _ = (1 / 4 : ℝ) ^ k := mul_div_cancel_left₀ _ hsk_pos.ne'
  · exfalso
    push Not at hZ_small
    have hex_Ev : ∃ ω, Ev ω := by
      by_contra hno
      push Not at hno
      have hzero : Z (k * L) = 0 := by
        dsimp [Z]
        rw [distExpect_def]
        exact Finset.sum_eq_zero fun ω _ ↦ by rw [ite_eq_right (hno ω), mul_zero]
      have : 0 < s k * (1 / 4 : ℝ) ^ k := by positivity
      linarith
    obtain ⟨ω₀, hEv₀⟩ := hex_Ev
    have h1_lt_skm1 : 1 < s (k - 1) := by
      have hc_pos : (1 : ℝ) ≤ (#(G.rainbowReachable c x {a | i₀ < (ω₀ a).val}) : ℝ) := by
        exact_mod_cast G.card_rainbowReachable_pos c x _
      exact lt_of_le_of_lt hc_pos hEv₀
    let ε : ℝ := (10 : ℝ) ^ (k - 1) / (2 * Real.log (n : ℝ))
    have hε_pos : 0 < ε := by dsimp [ε, n]; positivity
    have hε_lt1 : ε < 1 := by
      have hsk_eq : s (k - 1) =
          Real.exp (Real.log (n : ℝ) + (-(1 / 2 : ℝ) * (10 : ℝ) ^ (k - 1))) := by
        rw [Real.exp_add, Real.exp_log hn_pos]
      rw [hsk_eq] at h1_lt_skm1
      have hpos_arg : 0 < Real.log (n : ℝ) + (-(1 / 2 : ℝ) * (10 : ℝ) ^ (k - 1)) := by
        by_contra hle
        push Not at hle
        have := Real.exp_le_one_iff.mpr hle
        linarith
      dsimp [ε]
      rw [div_lt_one (by dsimp [n]; linarith)]
      linarith
    have hskm1_rpow : s (k - 1) = (n : ℝ) ^ (1 - ε) := by
      rw [Real.rpow_def_of_pos hn_pos]
      dsimp [s, ε, n]
      have harg : Real.log (Fintype.card V : ℝ) *
            (1 - (10 : ℝ) ^ (k - 1) / (2 * Real.log (Fintype.card V : ℝ))) =
          Real.log (Fintype.card V : ℝ) + (-(1 / 2 : ℝ) * (10 : ℝ) ^ (k - 1)) := by
        field_simp [hlogn_pos.ne']
        ring
      rw [harg, Real.exp_add, Real.exp_log hn_pos]
    have hZ_anti : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → Z m₂ ≤ Z m₁ := by
      intro m₁ m₂ hm
      dsimp [Z]
      refine distExpect_le_of_pointwise hW fun ω ↦ ?_
      by_cases hE : Ev ω
      · rw [ite_eq_left hE, ite_eq_left hE]
        have hsub : {a : α | m₂ < (ω a).val} ⊆ {a : α | m₁ < (ω a).val} :=
          fun _ ha ↦ lt_of_le_of_lt hm ha
        exact_mod_cast Finset.card_le_card (rainbowReachable_mono (G := G) (c := c) (x := x) hsub)
      · rw [ite_eq_right hE, ite_eq_right hE]
    have hstep_2 : ∀ r : ℕ, r < M →
        (1 + ε / 600) * Z (k * L - 2 * r) ≤ Z (k * L - 2 * (r + 1)) := by
      intro r hrM
      let j : ℕ := 2 * r + 1
      let m : ℕ := k * L - j
      have hkl_split : k * L = (k - 1) * L + L := by
        rcases k with _ | k'
        · omega
        · simp [Nat.succ_mul]
      have hi₀_lt_m : i₀ < m := by dsimp [i₀, m, j, L] at *; omega
      have hm_lt_T : m < T := by
        have : k * L ≤ K * L := Nat.mul_le_mul_right L hkK
        dsimp [m, T, j]
        omega
      have hgap_lb : L ≤ 2 * (m - i₀) := by dsimp [i₀, m, j, L] at *; omega
      have hgap_ub : m - i₀ ≤ L := by dsimp [i₀, m, j] at *; omega
      have hspan : 2 * (m - i₀ + 1) ≤ T := by
        have h2L_le_T : 2 * L ≤ K * L := Nat.mul_le_mul_right L (by omega)
        dsimp [i₀, m, j, T] at *
        omega
      have hm_sub1 : m - 1 = k * L - 2 * (r + 1) := by dsimp [m, j, L] at *; omega
      have hm_add1 : m + 1 = k * L - 2 * r := by dsimp [m, j, L] at *; omega
      have hrec_raw := hG.le_rainbowReachable_step_by_two hc x hε_pos.le hε_lt1.le hT2 hL1 hLD
        hi₀_lt_m hm_lt_T hgap_lb hgap_ub hspan h12T hD_ub hd_pos
      have hite_eq : ∀ q : ℕ, (fun ω : α → Fin (T + 2) ↦
          @ite ℝ ((#(G.rainbowReachable c x {a | i₀ < (ω a).val}) : ℝ) <
            (Fintype.card V : ℝ) ^ (1 - ε)) (Classical.propDecidable _)
            (#(G.rainbowReachable c x {a | q < (ω a).val}) : ℝ) 0) =
          (fun ω ↦ @ite ℝ (Ev ω) (Classical.propDecidable _)
            (#(G.rainbowReachable c x {a | q < (ω a).val}) : ℝ) 0) := by
        intro q
        funext ω
        by_cases hE : Ev ω
        · have hE' : (#(G.rainbowReachable c x {a | i₀ < (ω a).val}) : ℝ) <
              (Fintype.card V : ℝ) ^ (1 - ε) := by
            dsimp [Ev, n] at hskm1_rpow hE
            rwa [← hskm1_rpow]
          rw [ite_eq_left hE', ite_eq_left hE]
        · have hE' : ¬ (#(G.rainbowReachable c x {a | i₀ < (ω a).val}) : ℝ) <
              (Fintype.card V : ℝ) ^ (1 - ε) := by
            dsimp [Ev, n] at hskm1_rpow hE
            rwa [← hskm1_rpow]
          rw [ite_eq_right hE', ite_eq_right hE]
      have hrec_Z : -(15 * (ε / 400) * (n : ℝ) * Real.exp (-ε * (L : ℝ) / 128)) ≤
          Z (m - 1) - (1 + ε / 400) * Z (m + 1) := by
        dsimp [Z, w0, p, n]
        rw [← hite_eq (m - 1), ← hite_eq (m + 1)]
        exact hrec_raw
      have herr_le : 15 * (ε / 400) * (n : ℝ) * Real.exp (-ε * (L : ℝ) / 128) ≤
          (ε / 1600) * Z (m + 1) := by
        have hexp_arg : -ε * (L : ℝ) / 128 ≤ -(3 : ℝ) * (10 : ℝ) ^ k := by
          have hprod : (50000 : ℝ) * (10 : ℝ) ^ (k - 1) ≤ ε * (L : ℝ) := by
            calc (50000 : ℝ) * (10 : ℝ) ^ (k - 1)
                = ((10 : ℝ) ^ (k - 1) / (2 * Real.log (n : ℝ))) *
                    (100000 * Real.log (n : ℝ)) := by
                  dsimp [n]
                  field_simp [hlogn_pos.ne']
                  ring
              _ ≤ ε * (L : ℝ) := mul_le_mul_of_nonneg_left hL_lb hε_pos.le
          have hk_pow : (10 : ℝ) ^ k = 10 * (10 : ℝ) ^ (k - 1) := by
            rcases k with _ | k'
            · omega
            · simp only [Nat.add_sub_cancel]; rw [pow_succ]; ring
          have h30 : (3 : ℝ) * (10 * (10 : ℝ) ^ (k - 1)) = 30 * (10 : ℝ) ^ (k - 1) := by ring
          have hdiv : (3 : ℝ) * (10 : ℝ) ^ k ≤ ε * (L : ℝ) / 128 := by
            rw [hk_pow, h30, le_div_iff₀ (by norm_num)]
            have h3840 : 30 * (10 : ℝ) ^ (k - 1) * 128 = 3840 * (10 : ℝ) ^ (k - 1) := by ring
            have hpow_nn : 0 ≤ (10 : ℝ) ^ (k - 1) := by positivity
            linarith
          linarith
        have h60 := sixty_mul_four_pow_le_exp k hk1
        have hexp_ub : (n : ℝ) * Real.exp (-ε * (L : ℝ) / 128) ≤
            s k * (1 / 4 : ℝ) ^ k / 60 := by
          have hle_3 : Real.exp (-ε * (L : ℝ) / 128) ≤
              Real.exp (-(1 / 2 : ℝ) * (10 : ℝ) ^ k) *
                Real.exp (-(5 / 2 : ℝ) * (10 : ℝ) ^ k) := by
            rw [← Real.exp_add]
            exact Real.exp_le_exp.mpr (by linarith)
          have hrec : Real.exp (-(5 / 2 : ℝ) * (10 : ℝ) ^ k) ≤
              (1 / 4 : ℝ) ^ k / 60 := by
            have hpos_r : 0 < (60 : ℝ) * (4 : ℝ) ^ k := by positivity
            have hmul1 : Real.exp (-(5 / 2 : ℝ) * (10 : ℝ) ^ k) *
                Real.exp ((5 / 2 : ℝ) * (10 : ℝ) ^ k) = 1 := by
              rw [← Real.exp_add]; norm_num
            have hmul2 : ((1 / 4 : ℝ) ^ k / 60) * ((60 : ℝ) * (4 : ℝ) ^ k) = 1 := by
              have h4 : (1 / 4 : ℝ) ^ k * (4 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
              calc ((1 / 4 : ℝ) ^ k / 60) * ((60 : ℝ) * (4 : ℝ) ^ k)
                  = (1 / 4 : ℝ) ^ k * (4 : ℝ) ^ k := by ring
                _ = 1 := h4
            have hle_prod : Real.exp (-(5 / 2 : ℝ) * (10 : ℝ) ^ k) * ((60 : ℝ) * (4 : ℝ) ^ k) ≤
                ((1 / 4 : ℝ) ^ k / 60) * ((60 : ℝ) * (4 : ℝ) ^ k) := by
              rw [hmul2, ← hmul1]
              exact mul_le_mul_of_nonneg_left h60 (Real.exp_pos _).le
            exact le_of_mul_le_mul_right hle_prod hpos_r
          calc (n : ℝ) * Real.exp (-ε * (L : ℝ) / 128)
              ≤ (n : ℝ) * (Real.exp (-(1 / 2 : ℝ) * (10 : ℝ) ^ k) *
                  Real.exp (-(5 / 2 : ℝ) * (10 : ℝ) ^ k)) :=
                mul_le_mul_of_nonneg_left hle_3 hn_pos.le
            _ = s k * Real.exp (-(5 / 2 : ℝ) * (10 : ℝ) ^ k) := by dsimp [s, n]; ring
            _ ≤ s k * ((1 / 4 : ℝ) ^ k / 60) :=
                mul_le_mul_of_nonneg_left hrec hsk_pos.le
            _ = s k * (1 / 4 : ℝ) ^ k / 60 := by ring
        have hZ_mp1_ge : s k * (1 / 4 : ℝ) ^ k ≤ Z (m + 1) :=
          hZ_small.le.trans (hZ_anti (by dsimp [m, j]; omega))
        calc 15 * (ε / 400) * (n : ℝ) * Real.exp (-ε * (L : ℝ) / 128)
            = (15 * (ε / 400)) * ((n : ℝ) * Real.exp (-ε * (L : ℝ) / 128)) := by ring
          _ ≤ (15 * (ε / 400)) * (s k * (1 / 4 : ℝ) ^ k / 60) :=
            mul_le_mul_of_nonneg_left hexp_ub (by positivity)
          _ = (ε / 1600) * (s k * (1 / 4 : ℝ) ^ k) := by ring
          _ ≤ (ε / 1600) * Z (m + 1) :=
            mul_le_mul_of_nonneg_left hZ_mp1_ge (by positivity)
      have hZ_nn : 0 ≤ Z (m + 1) := by
        dsimp [Z]
        rw [distExpect_def]
        refine Finset.sum_nonneg fun ω _ ↦ mul_nonneg (hW.nonneg ω) ?_
        by_cases h : Ev ω <;> simp [h]
      rw [← hm_sub1, ← hm_add1]
      nlinarith
    have hiter : ∀ r : ℕ, r ≤ M →
        (1 + ε / 600) ^ r * Z (k * L) ≤ Z (k * L - 2 * r) := by
      intro r hr
      induction r with
      | zero => simp
      | succ r ih =>
        calc (1 + ε / 600) ^ (r + 1) * Z (k * L)
            = (1 + ε / 600) * ((1 + ε / 600) ^ r * Z (k * L)) := by rw [pow_succ]; ring
          _ ≤ (1 + ε / 600) * Z (k * L - 2 * r) :=
              mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)
          _ ≤ Z (k * L - 2 * (r + 1)) := hstep_2 r (by omega)
    have hZ_top := hiter M le_rfl
    have hpow_ge : 2 * Real.exp ((1 / 2 : ℝ) * (10 : ℝ) ^ k) * (4 : ℝ) ^ k ≤
        (1 + ε / 600) ^ M := by
      have hexp_1 := exp_half_le_one_add (t := ε / 600) (by positivity) (by linarith)
      have hpow_exp : Real.exp ((M : ℝ) * (ε / 1200)) ≤ (1 + ε / 600) ^ M := by
        have h1 : (Real.exp ((ε / 600) / 2)) ^ M ≤ (1 + ε / 600) ^ M :=
          pow_le_pow_left₀ (Real.exp_pos _).le hexp_1 M
        rw [← Real.exp_natCast_mul] at h1
        have heq : (M : ℝ) * ((ε / 600) / 2) = (M : ℝ) * (ε / 1200) := by ring
        rwa [heq] at h1
      have harg_lb : (1 / 2 : ℝ) * (10 : ℝ) ^ k + (13 / 24 : ℝ) * (10 : ℝ) ^ k ≤
          (M : ℝ) * (ε / 1200) := by
        have hprod : (12500 : ℝ) * (10 : ℝ) ^ (k - 1) ≤ (M : ℝ) * ε := by
          calc (12500 : ℝ) * (10 : ℝ) ^ (k - 1)
              = (25000 * Real.log (n : ℝ)) *
                  ((10 : ℝ) ^ (k - 1) / (2 * Real.log (n : ℝ))) := by
                dsimp [n]
                field_simp [hlogn_pos.ne']
                ring
            _ ≤ (M : ℝ) * ε := mul_le_mul_of_nonneg_right hM_lb hε_pos.le
        have hk_pow : (10 : ℝ) ^ k = 10 * (10 : ℝ) ^ (k - 1) := by
          rcases k with _ | k'
          · omega
          · simp only [Nat.add_sub_cancel]; rw [pow_succ]; ring
        rw [hk_pow]
        linarith
      have h24 := two_mul_four_pow_le_exp k hk1
      calc 2 * Real.exp ((1 / 2 : ℝ) * (10 : ℝ) ^ k) * (4 : ℝ) ^ k
          = Real.exp ((1 / 2 : ℝ) * (10 : ℝ) ^ k) * ((2 : ℝ) * (4 : ℝ) ^ k) := by ring
        _ ≤ Real.exp ((1 / 2 : ℝ) * (10 : ℝ) ^ k) *
            Real.exp ((13 / 24 : ℝ) * (10 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left h24 (Real.exp_pos _).le
        _ = Real.exp ((1 / 2 : ℝ) * (10 : ℝ) ^ k + (13 / 24 : ℝ) * (10 : ℝ) ^ k) :=
            (Real.exp_add _ _).symm
        _ ≤ Real.exp ((M : ℝ) * (ε / 1200)) := Real.exp_le_exp.mpr harg_lb
        _ ≤ (1 + ε / 600) ^ M := hpow_exp
    have hZ_ge_2n : 2 * (n : ℝ) < Z (k * L - 2 * M) := by
      have h2n_eq : (2 * Real.exp ((1 / 2 : ℝ) * (10 : ℝ) ^ k) * (4 : ℝ) ^ k) *
          (s k * (1 / 4 : ℝ) ^ k) = 2 * (n : ℝ) := by
        dsimp [s, n]
        have h4 : (4 : ℝ) ^ k * (1 / 4 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
        have hexp_c : Real.exp ((1 / 2 : ℝ) * (10 : ℝ) ^ k) *
            Real.exp (-(1 / 2 : ℝ) * (10 : ℝ) ^ k) = 1 := by
          rw [← Real.exp_add]; norm_num
        calc (2 * Real.exp ((1 / 2 : ℝ) * (10 : ℝ) ^ k) * (4 : ℝ) ^ k) *
              ((Fintype.card V : ℝ) * Real.exp (-(1 / 2 : ℝ) * (10 : ℝ) ^ k) * (1 / 4 : ℝ) ^ k)
            = 2 * (Fintype.card V : ℝ) * (Real.exp ((1 / 2 : ℝ) * (10 : ℝ) ^ k) *
                Real.exp (-(1 / 2 : ℝ) * (10 : ℝ) ^ k)) *
                ((4 : ℝ) ^ k * (1 / 4 : ℝ) ^ k) := by ring
          _ = 2 * (Fintype.card V : ℝ) := by rw [hexp_c, h4]; ring
      have hlt_prod : (2 * Real.exp ((1 / 2 : ℝ) * (10 : ℝ) ^ k) * (4 : ℝ) ^ k) *
          (s k * (1 / 4 : ℝ) ^ k) < (1 + ε / 600) ^ M * Z (k * L) :=
        mul_lt_mul' hpow_ge hZ_small (by positivity) (by positivity)
      linarith
    have hZ_le_n : Z (k * L - 2 * M) ≤ (n : ℝ) := by
      rw [← distExpect_const_val hW (n : ℝ)]
      refine distExpect_le_of_pointwise hW fun ω ↦ ?_
      split_ifs
      · exact_mod_cast Finset.card_le_univ _
      · exact hn_pos.le
    linarith

end Helpers

section MainTheorem

/-- **Rainbow cycles in properly edge-colored robust sublinear expanders**
(Alon–Bucić–Sauermann–Zakharov–Zamir, *Proc. London Math. Soc.* (3) 130 (2025), e70010,
Proposition 5.1): every finite robust sublinear expander `G` of order `n = Fintype.card V` with
`10 ≤ log (log n)` and `10 ^ 7 * log n * log (log n) ≤ G.avgDegree` contains a rainbow cycle under
every proper edge coloring `c : G.EdgeLabeling α`. -/
theorem IsRobustSublinearExpander.hasRainbowCycle_of_avgDegree_ge
    {V α : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsRobustSublinearExpander)
    (hn : 10 ≤ Real.log (Real.log (Fintype.card V : ℝ)))
    (hd : (10 ^ 7 : ℝ) * Real.log (Fintype.card V : ℝ) *
      Real.log (Real.log (Fintype.card V : ℝ)) ≤ G.avgDegree)
    {c : G.EdgeLabeling α} (hc : G.IsProperEdgeColoring c) :
    PaperLib.SimpleGraph.HasRainbowCycle G c := by
  classical
  let palette : Finset α := (Finset.univ : Finset G.edgeSet).image c
  let c' : G.EdgeLabeling palette :=
    fun e ↦ ⟨c e, Finset.mem_image_of_mem c (Finset.mem_univ e)⟩
  have hc_eq : c = c'.compRight Subtype.val := rfl
  have hc' : G.IsProperEdgeColoring c' := by
    rw [isProperEdgeColoring_iff] at hc ⊢
    intro e₁ e₂ hadj heq
    exact hc hadj (congrArg Subtype.val heq)
  rw [hc_eq, PaperLib.SimpleGraph.hasRainbowCycle_compRight_iff_of_injective Subtype.val_injective]
  let n : ℕ := Fintype.card V
  have hn1 : 1 ≤ n := hG.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hlogn_gt1 : 1 < Real.log (n : ℝ) := by
    by_contra hle
    push Not at hle
    have hnn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have := Real.log_nonpos hnn hle
    dsimp [n] at this
    linarith
  have hlogn_gt1024 : (1024 : ℝ) < Real.log (n : ℝ) := by
    have hexp_le := Real.exp_le_exp.mpr hn
    rw [Real.exp_log (by dsimp [n] at hlogn_gt1; linarith)] at hexp_le
    have h2_10 : (2 : ℝ) ^ 10 < (Real.exp 1) ^ 10 :=
      pow_lt_pow_left₀ two_lt_exp_one zero_le_two (by decide)
    rw [← Real.exp_natCast_mul] at h2_10
    norm_num at h2_10
    dsimp [n]
    linarith
  have hn_gt1024 : (1024 : ℝ) < (n : ℝ) := by
    have h1 := Real.add_one_le_exp (Real.log (n : ℝ))
    rw [Real.exp_log hn_pos] at h1
    linarith
  have hd_gt : (10 ^ 8 : ℝ) ≤ G.avgDegree := by dsimp [n] at hlogn_gt1024; nlinarith
  have hd_pos : 0 < G.avgDegree := by linarith
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp hn1
  let K : ℕ := ⌈Real.log (Real.log (n : ℝ))⌉₊
  let M : ℕ := 25000 * ⌈Real.log (n : ℝ)⌉₊
  let L : ℕ := 4 * M
  let T : ℕ := K * L
  let D : ℕ := ⌈G.avgDegree⌉₊
  let p : ℝ := 1 - 1 / (T : ℝ)
  have hK_ge10 : 10 ≤ K := by
    have : (10 : ℝ) ≤ (K : ℝ) := hn.trans (Nat.le_ceil _)
    exact_mod_cast this
  have hK_ub : (K : ℝ) ≤ 2 * Real.log (Real.log (n : ℝ)) := by
    have hlt := Nat.ceil_lt_add_one (by dsimp [n]; linarith : 0 ≤ Real.log (Real.log (n : ℝ)))
    dsimp [n] at hlt ⊢
    linarith
  have hM1 : 1 ≤ M := by
    have hcpos : 1 ≤ ⌈Real.log (n : ℝ)⌉₊ := Nat.ceil_pos.mpr (by linarith)
    dsimp [M]
    omega
  have hT2 : 2 ≤ T := by
    have : 10 * 4 ≤ K * L := Nat.mul_le_mul hK_ge10 (by dsimp [L]; omega)
    dsimp [T]
    omega
  have hM_lb : 25000 * Real.log (n : ℝ) ≤ (M : ℝ) := by
    dsimp [M]
    push_cast
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num)
  have hL_ub : (L : ℝ) ≤ 200000 * Real.log (n : ℝ) := by
    have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ Real.log (n : ℝ))
    have hLeq : (L : ℝ) = 100000 * (⌈Real.log (n : ℝ)⌉₊ : ℝ) := by dsimp [L, M]; push_cast; ring
    rw [hLeq]
    nlinarith
  have h12T_le_D : 12 * (T : ℝ) ≤ (D : ℝ) := by
    have hTeq : (T : ℝ) = (K : ℝ) * (L : ℝ) := by dsimp [T]; push_cast; rfl
    have hTub : (T : ℝ) ≤ 400000 * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) := by
      rw [hTeq]
      have : (K : ℝ) * (L : ℝ) ≤
          (2 * Real.log (Real.log (n : ℝ))) * (200000 * Real.log (n : ℝ)) :=
        mul_le_mul hK_ub hL_ub (Nat.cast_nonneg _) (by positivity)
      linarith
    have h12d : 12 * (T : ℝ) ≤ G.avgDegree := by dsimp [n] at hTub; linarith
    exact h12d.trans (Nat.le_ceil _)
  have hD_ub : (D : ℝ) ≤ (15 / 14 : ℝ) * G.avgDegree := by
    have hlt := Nat.ceil_lt_add_one hd_pos.le
    dsimp [D]
    linarith
  have ⟨hT_pos, hp_pos, hp_lt⟩ : (0 : ℝ) < (T : ℝ) ∧ 0 < p ∧ p < 1 := stepRetention_bounds hT2
  let w0 : palette → Fin (T + 2) → ℝ := fun _ ↦ nestedChainWeight T (1 / 2) p
  have hw0 : ∀ a, IsProbDist (w0 a) :=
    fun _ ↦ isProbDist_nestedChainWeight (by norm_num) (by norm_num) hp_pos.le hp_lt.le
  have hW : IsProbDist (piWeight w0) := isProbDist_piWeight hw0
  let s : ℕ → ℝ := fun k ↦ (n : ℝ) * Real.exp (-(1 / 2 : ℝ) * (10 : ℝ) ^ k)
  have hsK_le1 : s K ≤ 1 := by
    have hexp2_lt10 : Real.exp 2 < 10 := by
      have h1 := exp_one_lt_three
      have hsq : Real.exp 1 * Real.exp 1 < 9 := by nlinarith [Real.exp_pos 1]
      rw [← Real.exp_add, (by norm_num : (1 : ℝ) + 1 = 2)] at hsq
      linarith
    have h10K : (Real.log (n : ℝ)) ^ 2 ≤ (10 : ℝ) ^ K := by
      have h1 : (Real.exp 2) ^ K ≤ (10 : ℝ) ^ K :=
        pow_le_pow_left₀ (Real.exp_pos 2).le hexp2_lt10.le K
      rw [← Real.exp_natCast_mul] at h1
      have h2 : Real.exp (2 * Real.log (Real.log (n : ℝ))) ≤ Real.exp ((K : ℝ) * 2) :=
        Real.exp_le_exp.mpr (by linarith [Nat.le_ceil (Real.log (Real.log (n : ℝ)))])
      have h3 : Real.exp (2 * Real.log (Real.log (n : ℝ))) = (Real.log (n : ℝ)) ^ 2 := by
        rw [two_mul, Real.exp_add, Real.exp_log (by linarith : 0 < Real.log (n : ℝ)), sq]
      linarith
    have h4 : Real.log (n : ℝ) + (-(1 / 2 : ℝ) * (10 : ℝ) ^ K) ≤ 0 := by nlinarith
    calc s K
        = Real.exp (Real.log (n : ℝ) + (-(1 / 2 : ℝ) * (10 : ℝ) ^ K)) := by
          rw [Real.exp_add, Real.exp_log hn_pos]
      _ ≤ 1 := Real.exp_le_one_iff.mpr h4
  have hprob_A0_lt : distProb (piWeight w0)
      (fun ω ↦ (#(G.rainbowReachable c' x {a | 0 < (ω a).val}) : ℝ) < s 0) ≤ 1 / 3 := by
    have himp : distProb (piWeight w0)
        (fun ω ↦ (#(G.rainbowReachable c' x {a | 0 < (ω a).val}) : ℝ) < s 0) ≤
        distProb (piWeight w0) (fun ω ↦ ∃ k ∈ Finset.Icc 1 K,
          (#(G.rainbowReachable c' x {a | (k - 1) * L < (ω a).val}) : ℝ) < s (k - 1) ∧
            s k ≤ (#(G.rainbowReachable c' x {a | k * L < (ω a).val}) : ℝ)) := by
      refine IsProbDist.distProb_mono hW fun ω h0 ↦ ?_
      have hnK : ¬ (#(G.rainbowReachable c' x {a | K * L < (ω a).val}) : ℝ) < s K := by
        push Not
        have hc1 : (1 : ℝ) ≤ (#(G.rainbowReachable c' x {a | K * L < (ω a).val}) : ℝ) := by
          exact_mod_cast G.card_rainbowReachable_pos c' x _
        exact hsK_le1.trans hc1
      obtain ⟨k, hk, h1, h2⟩ := exists_step_transition
        (P := fun k ↦ (#(G.rainbowReachable c' x {a | k * L < (ω a).val}) : ℝ) < s k) K
        (by simpa using h0) hnK
      exact ⟨k, hk, h1, not_lt.mp h2⟩
    have hunion := distProb_exists_mem_le_sum hW (Finset.Icc 1 K) (fun k ω ↦
      (#(G.rainbowReachable c' x {a | (k - 1) * L < (ω a).val}) : ℝ) < s (k - 1) ∧
        s k ≤ (#(G.rainbowReachable c' x {a | k * L < (ω a).val}) : ℝ))
    have hsum_le : (∑ k ∈ Finset.Icc 1 K, distProb (piWeight w0) (fun ω ↦
        (#(G.rainbowReachable c' x {a | (k - 1) * L < (ω a).val}) : ℝ) < s (k - 1) ∧
          s k ≤ (#(G.rainbowReachable c' x {a | k * L < (ω a).val}) : ℝ))) ≤
        ∑ k ∈ Finset.Icc 1 K, (1 / 4 : ℝ) ^ k :=
      Finset.sum_le_sum fun k hk ↦
        step_by_L_rainbowReachable hG hc' x (by dsimp [n] at hlogn_gt1; linarith) hd_pos
          (by omega) hM1 hM_lb h12T_le_D hD_ub
          (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
    exact himp.trans (hunion.trans (hsum_le.trans (sum_quarter_pow_le_third K)))
  have hprob_A0_ge : (2 / 3 : ℝ) ≤ distProb (piWeight w0)
      (fun ω ↦ s 0 ≤ (#(G.rainbowReachable c' x {a | 0 < (ω a).val}) : ℝ)) := by
    have hnot := IsProbDist.distProb_not hW
      (fun ω ↦ (#(G.rainbowReachable c' x {a | 0 < (ω a).val}) : ℝ) < s 0)
    have heq : distProb (piWeight w0)
        (fun ω ↦ ¬ (#(G.rainbowReachable c' x {a | 0 < (ω a).val}) : ℝ) < s 0) =
        distProb (piWeight w0)
          (fun ω ↦ s 0 ≤ (#(G.rainbowReachable c' x {a | 0 < (ω a).val}) : ℝ)) := by
      simp only [distProb_def, not_lt]
    linarith
  have hprob_compl_ge : (2 / 3 : ℝ) ≤ distProb (piWeight w0)
      (fun ω ↦ s 0 ≤ (#(G.rainbowReachable c' x {a : palette | 0 < (ω a).val}ᶜ) : ℝ)) := by
    rwa [distProb_compl_zero_nestedChainWeight hT2
      (fun A ↦ s 0 ≤ (#(G.rainbowReachable c' x A) : ℝ))]
  have hboth := IsProbDist.distProb_and_ge hW
    (fun ω ↦ s 0 ≤ (#(G.rainbowReachable c' x {a | 0 < (ω a).val}) : ℝ))
    (fun ω ↦ s 0 ≤ (#(G.rainbowReachable c' x {a : palette | 0 < (ω a).val}ᶜ) : ℝ))
  have hboth_pos : 0 < distProb (piWeight w0) (fun ω ↦
      s 0 ≤ (#(G.rainbowReachable c' x {a | 0 < (ω a).val}) : ℝ) ∧
        s 0 ≤ (#(G.rainbowReachable c' x {a : palette | 0 < (ω a).val}ᶜ) : ℝ)) := by
    have hsum43 : (4 / 3 : ℝ) ≤
        distProb (piWeight w0) (fun ω ↦ s 0 ≤
            (#(G.rainbowReachable c' x {a | 0 < (ω a).val}) : ℝ)) +
        distProb (piWeight w0)
          (fun ω ↦ s 0 ≤ (#(G.rainbowReachable c' x {a : palette | 0 < (ω a).val}ᶜ) : ℝ)) :=
      add_le_add hprob_A0_ge hprob_compl_ge |> fun h ↦ by norm_num at h; exact h
    linarith [hboth, hsum43]
  have hex_good : ∃ ω : palette → Fin (T + 2),
      s 0 ≤ (#(G.rainbowReachable c' x {a | 0 < (ω a).val}) : ℝ) ∧
        s 0 ≤ (#(G.rainbowReachable c' x {a : palette | 0 < (ω a).val}ᶜ) : ℝ) := by
    by_contra hno
    have hzero : distProb (piWeight w0) (fun ω ↦
        s 0 ≤ (#(G.rainbowReachable c' x {a | 0 < (ω a).val}) : ℝ) ∧
          s 0 ≤ (#(G.rainbowReachable c' x {a : palette | 0 < (ω a).val}ᶜ) : ℝ)) = 0 := by
      rw [distProb_def]
      exact Finset.sum_eq_zero fun ω _ ↦ ite_eq_right fun h ↦ hno ⟨ω, h⟩
    linarith [hboth_pos, hzero]
  obtain ⟨ω, hU₁, hU₂⟩ := hex_good
  let U₁ := G.rainbowReachable c' x {a | 0 < (ω a).val}
  let U₂ := G.rainbowReachable c' x {a : palette | 0 < (ω a).val}ᶜ
  have hexp_mhalf_lb : (5 / 9 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
    have hexp_half_ub : Real.exp (1 / 2 : ℝ) < 9 / 5 := by
      by_contra hge
      push Not at hge
      have hsq : (81 / 25 : ℝ) ≤ Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      rw [← Real.exp_add, (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)] at hsq
      linarith [Real.exp_one_lt_d9]
    have hprod : Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) = 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (-(1 / 2 : ℝ)), hexp_half_ub, hprod]
  have hs0_lb : (5 / 9 : ℝ) * (n : ℝ) < s 0 := by
    have heq_s0 : s 0 = (n : ℝ) * Real.exp (-(1 / 2 : ℝ)) := by dsimp [s]; ring_nf
    rw [heq_s0, mul_comm (5 / 9 : ℝ)]
    exact mul_lt_mul_of_pos_left hexp_mhalf_lb hn_pos
  have hsum_gt : (n : ℝ) + 1 < (#U₁ : ℝ) + (#U₂ : ℝ) := by
    linarith [hn_gt1024, hs0_lb, hU₁, hU₂]
  have hsum_nat : n + 2 ≤ #U₁ + #U₂ := by
    have hlt_nat : n + 1 < #U₁ + #U₂ := by exact_mod_cast hsum_gt
    omega
  have hunion_inter := Finset.card_union_add_card_inter U₁ U₂
  have hunion_le : #(U₁ ∪ U₂) ≤ n := Finset.card_le_univ _
  have hsub_ins : U₁ ∩ U₂ ⊆ insert x ((U₁ ∩ U₂).erase x) := fun v hv ↦ by
    by_cases hvx : v = x
    · subst hvx
      exact Finset.mem_insert_self v _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvx, hv⟩)
  have hle_ins := (Finset.card_le_card hsub_ins).trans (Finset.card_insert_le _ _)
  obtain ⟨v, hv_er⟩ := Finset.card_pos.mp (by omega : 0 < #((U₁ ∩ U₂).erase x))
  obtain ⟨hv_ne, hv_mem⟩ := Finset.mem_erase.mp hv_er
  obtain ⟨hv₁, hv₂⟩ := Finset.mem_inter.mp hv_mem
  exact hasRainbowCycle_of_mem_rainbowReachable_inter hv_ne hv₁ hv₂

/-- Sharpness witness for the order/degree hypotheses on robust sublinear expanders: `K_2` is a
robust sublinear expander under a proper edge coloring with no rainbow cycle (`n = 2`), whereas
`K_3` under `topFinThreeEdgeColoring` contains a rainbow cycle. -/
theorem exists_nontrivial_expander_rainbowCycle_witness :
    (⊤ : SimpleGraph (Fin 2)).IsRobustSublinearExpander ∧
      (∀ c : (⊤ : SimpleGraph (Fin 2)).EdgeLabeling (Fin 1),
        ¬ PaperLib.SimpleGraph.HasRainbowCycle (⊤ : SimpleGraph (Fin 2)) c) ∧
      PaperLib.SimpleGraph.HasRainbowCycle (⊤ : SimpleGraph (Fin 3)) topFinThreeEdgeColoring :=
  ⟨isRobustSublinearExpander_top_fin_two,
    fun c ↦ PaperLib.SimpleGraph.not_hasRainbowCycle_of_card_le_two (by decide) _ c,
    PaperLib.SimpleGraph.hasRainbowCycle_topFinThree⟩

end MainTheorem

end SimpleGraph
