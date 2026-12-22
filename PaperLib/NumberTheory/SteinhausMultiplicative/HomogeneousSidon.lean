module

public import PaperLib.NumberTheory.SteinhausMultiplicative.Basic

import PaperLib.Analysis.CompactAbelianProjection.PolytorusSidon
import PaperLib.NumberTheory.SteinhausMultiplicative.HomogeneousSidonLower
import PaperLib.NumberTheory.SteinhausMultiplicative.HomogeneousSidonSlice
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log

/-!
# Balasubramanian–Calado–Queffélec Homogeneous Dirichlet Sidon Bounds

This module establishes the unconditional two-sided asymptotic order of the finite Dirichlet
Sidon constant `SteinhausMultiplicative.dirichletSidonConstant` on the $m$-homogeneous
prime-factor shells $N_\Omega(m, x) = \{1 \le n \le \lfloor x \rfloor : \Omega(n) = m\}$
(`SteinhausMultiplicative.omegaShell m x`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

$$\mathrm{Sid}_{\mathrm{Dir}}\bigl(N_\Omega(m, x)\bigr) \asymp_m
  \frac{x^{\frac{m - 1}{2 m}}}{(\log x)^{\frac{m - 1}{2}}}
  \qquad (m \ge 1,\; x \ge x_0(m)).$$

Combining the polynomial lower bound from
`SteinhausMultiplicative.HomogeneousSidonLower`, the block-Fourier slice estimate from
`SteinhausMultiplicative.HomogeneousSidonSlice`, and a dyadic prime-shell decomposition grouped by
nondecreasing $(m-1)$-tuples of prime dyadic levels, this module proves the full two-sided bound.

## Main declarations

- `SteinhausMultiplicative.homogeneous_sidon_bounds`

## References

* Andreas Defant, Daniel Galicer, Martín Mansilla, Mieczysław Mastyło, Santiago Muro,
  *Projection constants for spaces of Dirichlet polynomials*, arXiv:2302.00231 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Circle Filter MeasureTheory Set Topology
open scoped Real

namespace SteinhausMultiplicative

private lemma dyadic_shell_card_le {C_P : ℝ}
    (hCP : ∀ u : ℕ, 1 ≤ u → (Nat.primeCounting (2 ^ (u + 1)) : ℝ) ≤ C_P * ((2 : ℝ) ^ u / (u : ℝ)))
    {R u : ℕ} (hu : 1 ≤ u) :
    ((Finset.univ.filter (fun j : Fin R ↦ Nat.log 2 (nthPrime j.val) = u)).card : ℝ) ≤
      C_P * ((2 : ℝ) ^ u / (u : ℝ)) := by
  set F := Finset.univ.filter (fun j : Fin R ↦ Nat.log 2 (nthPrime j.val) = u)
  have hmaps : Set.MapsTo Fin.val (F : Set (Fin R))
      (Finset.range (Nat.primeCounting (2 ^ (u + 1))) : Set ℕ) := by
    intro j hj
    simp only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hlt_pow : nthPrime j.val < 2 ^ (u + 1) := by
      rw [← hj]
      exact Nat.lt_pow_succ_log_self one_lt_two _
    have hlt_pc : j.val < Nat.primeCounting (2 ^ (u + 1)) :=
      nthPrime_le_iff_lt_primeCounting.mp hlt_pow.le
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr hlt_pc)
  have hcard : F.card ≤ Nat.primeCounting (2 ^ (u + 1)) := by
    simpa [Finset.card_range] using Finset.card_le_card_of_injOn Fin.val hmaps
      (fun _ _ _ _ h ↦ Fin.ext h)
  exact (by exact_mod_cast hcard : (F.card : ℝ) ≤ Nat.primeCounting (2 ^ (u + 1))).trans
    (hCP u hu)

private lemma geom_sum_le_mul_pow {r : ℝ} (hr : 1 < r) (N : ℕ) :
    ∑ a ∈ Finset.Icc 0 N, r ^ a ≤ (r / (r - 1)) * r ^ N := by
  have heq : Finset.Icc 0 N = Finset.range (N + 1) := by
    ext a; simp only [Finset.mem_Icc, Finset.mem_range]; omega
  rw [heq, geom_sum_eq hr.ne' (N + 1)]
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hnum : r ^ (N + 1) - 1 ≤ r * r ^ N := by rw [pow_succ']; linarith
  calc (r ^ (N + 1) - 1) / (r - 1)
      ≤ (r * r ^ N) / (r - 1) := div_le_div_of_nonneg_right hnum hr1.le
    _ = (r / (r - 1)) * r ^ N := by ring

private lemma geom_sum_inv_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ k ∈ Finset.Icc 0 N, q ^ k ≤ 1 / (1 - q) := by
  have heq : Finset.Icc 0 N = Finset.range (N + 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_range]; omega
  rw [heq, geom_sum_eq hq1.ne (N + 1)]
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hrew : (q ^ (N + 1) - 1) / (q - 1) = (1 - q ^ (N + 1)) / (1 - q) := by
    rw [← neg_div_neg_eq]; congr 1 <;> ring
  rw [hrew]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 (N + 1)]) h1q.le

private lemma list_ofFn_count_eq_card_filter {d : ℕ} (f : Fin d → ℕ) (u : ℕ) :
    (List.ofFn f).count u = (Finset.univ.filter fun i : Fin d ↦ f i = u).card := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.count_cons, ih (fun i : Fin k ↦ f i.succ)]
    have hcard : (Finset.univ.filter fun i : Fin (k + 1) ↦ f i = u).card =
        (Finset.univ.filter fun i : Fin k ↦ f i.succ = u).card +
          if f 0 = u then 1 else 0 := by
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ, add_comm]
    rw [hcard]
    simp only [beq_iff_eq]

private lemma list_ofFn_concat_eq_of_length {d : ℕ} (l : List ℕ) (hl : l.length = d + 1) :
    List.ofFn (fun i : Fin d ↦ l[i.val]'(by omega)) ++ [l[d]'(by omega)] = l := by
  refine List.ext_getElem (by simp [hl]) fun k hk1 hk2 ↦ ?_
  by_cases hkd : k < d
  · rw [List.getElem_append_left (by simp [hkd]), List.getElem_ofFn]
  · have hkeq : k = d := by simp only [List.length_append, List.length_ofFn,
      List.length_singleton] at hk1; omega
    subst hkeq
    rw [List.getElem_append_right (by simp)]
    simp

private lemma dyadic_shell_prod_le {R d a : ℕ} {C_P : ℝ}
    (dyadicLevel : Fin R → ℕ)
    (hF_card : ∀ u : ℕ, 1 ≤ u →
      ((Finset.univ.filter (fun j : Fin R ↦ dyadicLevel j = u)).card : ℝ) ≤
        C_P * ((2 : ℝ) ^ u / (u : ℝ)))
    (s : Fin d → ℕ) (hs1 : ∀ i, 1 ≤ s i) (hs_le : ∀ i, s i ≤ a) :
    let g : ℕ → ℝ := fun u ↦ √(C_P * ((2 : ℝ) ^ u / (u : ℝ)))
    let F := fun b : Fin a ↦ Finset.univ.filter (fun j : Fin R ↦ dyadicLevel j = b.val + 1)
    let E := fun b : Fin a ↦ (Finset.univ.filter fun i : Fin d ↦ s i = b.val + 1).card
    ∏ b : Fin a, √((F b).card : ℝ) ^ E b ≤ ∏ i : Fin d, g (s i) := by
  intro g F E
  have hstep1 : ∏ b : Fin a, √((F b).card : ℝ) ^ E b ≤ ∏ b : Fin a, g (b.val + 1) ^ E b := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (Real.sqrt_nonneg _) _) fun b _ ↦ ?_
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (Real.sqrt_le_sqrt (hF_card (b.val + 1) (by omega))) _
  let map_i (i : Fin d) : Fin a := ⟨s i - 1, by have := hs1 i; have := hs_le i; omega⟩
  have hstep2 : ∏ b : Fin a, g (b.val + 1) ^ E b = ∏ i : Fin d, g (s i) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := map_i) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    have hfilt : Finset.univ.filter (fun i : Fin d ↦ map_i i = b) =
        Finset.univ.filter (fun i : Fin d ↦ s i = b.val + 1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_i, Fin.ext_iff]
      have := hs1 i; omega
    have hcongr : ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ map_i i = b), g (s i) =
        ∏ _i ∈ Finset.univ.filter (fun i : Fin d ↦ map_i i = b), g (b.val + 1) :=
      Finset.prod_congr rfl fun i hi ↦ by
        rw [hfilt] at hi
        rw [(Finset.mem_filter.mp hi).2]
    rw [hcongr, Finset.prod_const, hfilt]
  exact hstep1.trans_eq hstep2

private lemma tuple_slice_gt_le {R m d : ℕ} (hdm : d + 1 = m) {K : ℕ} {C_P : ℝ}
    {S : Finset (Fin R → ℤ)} (hS_nn : ∀ α ∈ S, ∀ j : Fin R, 0 ≤ α j)
    (c : (Fin R → ℤ) → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (htorus : ∀ z : Fin R → Circle, ‖∑ α ∈ S, c α * ∏ j : Fin R, (z j : ℂ) ^ (α j)‖ ≤ M)
    (dyadicLevel : Fin R → ℕ) (hdl_bounds : ∀ j : Fin R, 1 ≤ dyadicLevel j ∧ dyadicLevel j ≤ K)
    (hF_card : ∀ u : ℕ, 1 ≤ u →
      ((Finset.univ.filter (fun j : Fin R ↦ dyadicLevel j = u)).card : ℝ) ≤
        C_P * ((2 : ℝ) ^ u / (u : ℝ)))
    (hlm_count : ∀ (α : Fin R → ℤ) (u : ℕ),
      (∑ j : Fin R, Multiset.replicate (α j).natAbs (dyadicLevel j)).count u =
        ∑ j ∈ Finset.univ.filter (fun j : Fin R ↦ dyadicLevel j = u), (α j).natAbs)
    (tupleOf : (Fin R → ℤ) → Fin d → ℕ) (topOf : (Fin R → ℤ) → ℕ)
    (hα_props : ∀ α ∈ S,
      (∑ j : Fin R, (α j).natAbs = m) ∧
      (∀ u : ℕ, (∑ j : Fin R, Multiset.replicate (α j).natAbs (dyadicLevel j)).count u =
        (Finset.univ.filter fun i : Fin d ↦ tupleOf α i = u).card +
          if topOf α = u then 1 else 0))
    {s : Fin d → ℕ} (hs_mem : ∀ i : Fin d, 1 ≤ s i ∧ s i ≤ K)
    {a : ℕ} (hs_le_a : ∀ i : Fin d, s i ≤ a) :
    let g : ℕ → ℝ := fun u ↦ √(C_P * ((2 : ℝ) ^ u / (u : ℝ)))
    ∑ α ∈ (S.filter (fun α ↦ tupleOf α = s)).filter (fun α ↦ a < topOf α), ‖c α‖ ≤
      (64 * Real.exp 1) ^ m * (∏ i : Fin d, g (s i)) * M := by
  intro g
  set S_gt := (S.filter (fun α ↦ tupleOf α = s)).filter (fun α ↦ a < topOf α)
  let ℓA : Fin R → Fin (a + 1) := fun j ↦
    if h : dyadicLevel j ≤ a then
      Fin.castSucc ⟨dyadicLevel j - 1, by have := (hdl_bounds j).1; omega⟩
    else Fin.last a
  let eA : Fin (a + 1) → ℕ :=
    Fin.lastCases 1 fun b : Fin a ↦ (Finset.univ.filter fun i : Fin d ↦ s i = b.val + 1).card
  let map_i_A (i : Fin d) : Fin a :=
    ⟨s i - 1, by have := (hs_mem i).1; have := hs_le_a i; omega⟩
  have hF_A_eq : ∀ b : Fin a, Finset.univ.filter (fun j : Fin R ↦ ℓA j = Fin.castSucc b) =
      Finset.univ.filter (fun j : Fin R ↦ dyadicLevel j = b.val + 1) := fun b ↦ by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ℓA]
    split_ifs with hle
    · simp only [Fin.ext_iff, Fin.val_castSucc]; have := (hdl_bounds j).1; omega
    · have hb_lt : b.val < a := b.isLt
      exact iff_of_false (Fin.castSucc_ne_last b).symm (by omega)
  have hcard_sum_A : ∑ b : Fin a, eA (Fin.castSucc b) = d := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := map_i_A) (s := Finset.univ)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at hfib
    conv_rhs => rw [hfib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [eA, Fin.lastCases_castSucc]; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_i_A, Fin.ext_iff]
    have := (hs_mem i).1; omega
  have hsubA : S_gt ⊆ S.filter (fun α ↦ blockDeg ℓA α = eA) := by
    intro α hα
    obtain ⟨⟨hαS, htu⟩, htop_gt⟩ := (Finset.mem_filter.mp hα).imp_left Finset.mem_filter.mp
    obtain ⟨hsum_abs, hcnt⟩ := hα_props α hαS
    have hcast_deg : ∀ b : Fin a, blockDeg ℓA α (Fin.castSucc b) = eA (Fin.castSucc b) :=
      fun b ↦ by
        rw [blockDeg_def, hF_A_eq b, ← hlm_count, hcnt (b.val + 1), htu]
        simp only [eA, Fin.lastCases_castSucc]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), add_zero]
    rw [Finset.mem_filter]
    refine ⟨hαS, funext fun x ↦ Fin.lastCases ?_ hcast_deg x⟩
    have htot_deg : (∑ b : Fin a, blockDeg ℓA α (Fin.castSucc b)) +
        blockDeg ℓA α (Fin.last a) = m := by
      rw [← Fin.sum_univ_castSucc (f := blockDeg ℓA α), sum_blockDeg, hsum_abs]
    have hlow_deg : ∑ b : Fin a, blockDeg ℓA α (Fin.castSucc b) = d := by
      rw [Finset.sum_congr rfl fun b _ ↦ hcast_deg b, hcard_sum_A]
    simp only [eA, Fin.lastCases_last]; omega
  have hbdA := sum_norm_blockFilter_le ℓA eA (by simp [eA]) S hS_nn c hM htorus
  dsimp only at hbdA
  have hm_eq_A : (∑ b : Fin a, eA (Fin.castSucc b)) + eA (Fin.last a) = m := by
    rw [hcard_sum_A]; simp [eA, hdm]
  have hr1_A : eA (Fin.last a) - 1 = 0 := by simp [eA]
  have hprod_F_A : ∏ b : Fin a,
      √((Finset.univ.filter (fun j : Fin R ↦ ℓA j = Fin.castSucc b)).card : ℝ) ^
        eA (Fin.castSucc b) ≤ ∏ i : Fin d, g (s i) := by
    have heq : (∏ b : Fin a, √((Finset.univ.filter
        (fun j : Fin R ↦ ℓA j = Fin.castSucc b)).card : ℝ) ^ eA (Fin.castSucc b)) =
        ∏ b : Fin a, √((Finset.univ.filter
          (fun j : Fin R ↦ dyadicLevel j = b.val + 1)).card : ℝ) ^
          (Finset.univ.filter fun i : Fin d ↦ s i = b.val + 1).card := by
      refine Finset.prod_congr rfl fun b _ ↦ ?_
      rw [hF_A_eq b]; simp only [eA, Fin.lastCases_castSucc]
    rw [heq]
    exact dyadic_shell_prod_le dyadicLevel hF_card s (fun i ↦ (hs_mem i).1) hs_le_a
  have hcoeff_bd : ∑ α ∈ S.filter (fun α ↦ blockDeg ℓA α = eA), ‖c α‖ ≤
      (64 * Real.exp 1) ^ m * (∏ b : Fin a,
        √((Finset.univ.filter (fun j : Fin R ↦ ℓA j = Fin.castSucc b)).card : ℝ) ^
          eA (Fin.castSucc b)) * M := by
    rw [hm_eq_A, hr1_A, pow_zero, mul_one] at hbdA; exact hbdA
  calc ∑ α ∈ S_gt, ‖c α‖
      ≤ ∑ α ∈ S.filter (fun α ↦ blockDeg ℓA α = eA), ‖c α‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsubA fun _ _ _ ↦ norm_nonneg _
    _ ≤ (64 * Real.exp 1) ^ m * (∏ b : Fin a,
          √((Finset.univ.filter (fun j : Fin R ↦ ℓA j = Fin.castSucc b)).card : ℝ) ^
            eA (Fin.castSucc b)) * M := hcoeff_bd
    _ ≤ (64 * Real.exp 1) ^ m * (∏ i : Fin d, g (s i)) * M :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hprod_F_A (pow_nonneg (by positivity) m)) hM

private lemma tuple_slice_eq_le {R m d : ℕ} (hdm : d + 1 = m) {K : ℕ} {C_P : ℝ}
    {S : Finset (Fin R → ℤ)} (hS_nn : ∀ α ∈ S, ∀ j : Fin R, 0 ≤ α j)
    (c : (Fin R → ℤ) → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (htorus : ∀ z : Fin R → Circle, ‖∑ α ∈ S, c α * ∏ j : Fin R, (z j : ℂ) ^ (α j)‖ ≤ M)
    (dyadicLevel : Fin R → ℕ) (hdl_bounds : ∀ j : Fin R, 1 ≤ dyadicLevel j ∧ dyadicLevel j ≤ K)
    (hF_card : ∀ u : ℕ, 1 ≤ u →
      ((Finset.univ.filter (fun j : Fin R ↦ dyadicLevel j = u)).card : ℝ) ≤
        C_P * ((2 : ℝ) ^ u / (u : ℝ)))
    (hlm_count : ∀ (α : Fin R → ℤ) (u : ℕ),
      (∑ j : Fin R, Multiset.replicate (α j).natAbs (dyadicLevel j)).count u =
        ∑ j ∈ Finset.univ.filter (fun j : Fin R ↦ dyadicLevel j = u), (α j).natAbs)
    (tupleOf : (Fin R → ℤ) → Fin d → ℕ) (topOf : (Fin R → ℤ) → ℕ)
    (hα_props : ∀ α ∈ S,
      (∑ j : Fin R, (α j).natAbs = m) ∧
      (∀ u : ℕ, (∑ j : Fin R, Multiset.replicate (α j).natAbs (dyadicLevel j)).count u =
        (Finset.univ.filter fun i : Fin d ↦ tupleOf α i = u).card +
          if topOf α = u then 1 else 0))
    {s : Fin d → ℕ} (hs_mem : ∀ i : Fin d, 1 ≤ s i ∧ s i ≤ K)
    {a : ℕ} (ha1 : 1 ≤ a) (hs_le_a : ∀ i : Fin d, s i ≤ a) :
    let g : ℕ → ℝ := fun u ↦ √(C_P * ((2 : ℝ) ^ u / (u : ℝ)))
    ∑ α ∈ (S.filter (fun α ↦ tupleOf α = s)).filter (fun α ↦ topOf α = a), ‖c α‖ ≤
      (64 * Real.exp 1) ^ m * (∏ i : Fin d, g (s i)) * M := by
  intro g
  set S_eq := (S.filter (fun α ↦ tupleOf α = s)).filter (fun α ↦ topOf α = a)
  set B_eq : ℕ := a - 1
  let c_top : ℕ := (Finset.univ.filter fun i : Fin d ↦ s i = a).card
  let map_i_B (i : Fin d) : Fin (B_eq + 1) :=
    ⟨s i - 1, by have := (hs_mem i).1; have := hs_le_a i; omega⟩
  have hcard_sum_B :
      (∑ b : Fin B_eq, (Finset.univ.filter fun i : Fin d ↦ s i = b.val + 1).card) + c_top = d := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := map_i_B) (s := Finset.univ)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at hfib
    conv_rhs => rw [hfib]
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_i_B,
        Fin.ext_iff, Fin.val_castSucc]; have := (hs_mem i).1; omega
    · simp only [c_top]; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_i_B,
        Fin.ext_iff, Fin.val_last]; have := (hs_mem i).1; omega
  have hHB_eq : ∀ α ∈ S_eq, ∀ j : Fin R, a < dyadicLevel j → (α j).natAbs = 0 := by
    intro α hα j hj_gt
    obtain ⟨⟨hαS, htu⟩, htop_eq⟩ := (Finset.mem_filter.mp hα).imp_left Finset.mem_filter.mp
    have hcnt_u := (hα_props α hαS).2 (dyadicLevel j)
    rw [htu, htop_eq] at hcnt_u
    have hfilt0 : (Finset.univ.filter fun i : Fin d ↦ s i = dyadicLevel j).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _; have := hs_le_a i; omega
    have hite0 : (if a = dyadicLevel j then 1 else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    rw [hfilt0, hite0, add_zero, hlm_count] at hcnt_u
    exact Finset.sum_eq_zero_iff.mp hcnt_u j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩)
  let ℓC : Fin R → Fin ((B_eq + 1) + 1) := fun j ↦
    if h : dyadicLevel j ≤ B_eq then
      Fin.castSucc (Fin.castSucc ⟨dyadicLevel j - 1, by have := (hdl_bounds j).1; omega⟩)
    else if dyadicLevel j = a then Fin.last (B_eq + 1)
    else Fin.castSucc (Fin.last B_eq)
  let eC : Fin ((B_eq + 1) + 1) → ℕ :=
    Fin.lastCases (c_top + 1)
      (Fin.lastCases 0 fun b : Fin B_eq ↦
        (Finset.univ.filter fun i : Fin d ↦ s i = b.val + 1).card)
  have hH_C_eq : Finset.univ.filter (fun j : Fin R ↦ ℓC j = Fin.last (B_eq + 1)) =
      Finset.univ.filter (fun j : Fin R ↦ dyadicLevel j = a) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ℓC]
    split_ifs with h1 h2
    · exact iff_of_false (Fin.castSucc_ne_last _) (by omega)
    · exact iff_of_true rfl h2
    · exact iff_of_false (Fin.castSucc_ne_last _) h2
  have hF_C_eq : ∀ b : Fin B_eq, Finset.univ.filter
      (fun j : Fin R ↦ ℓC j = Fin.castSucc (Fin.castSucc b)) =
      Finset.univ.filter (fun j : Fin R ↦ dyadicLevel j = b.val + 1) := fun b ↦ by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ℓC]
    split_ifs with h1 h2
    · simp only [Fin.ext_iff, Fin.val_castSucc]
      have := (hdl_bounds j).1; have hb_lt : b.val < B_eq := b.isLt; omega
    · exact iff_of_false (Fin.castSucc_ne_last _).symm (by have := b.isLt; omega)
    · exact iff_of_false (fun h ↦ Fin.castSucc_ne_last b (Fin.castSucc_inj.mp h).symm)
        (by have := b.isLt; omega)
  have hsubC : S_eq ⊆ S.filter (fun α ↦ blockDeg ℓC α = eC) := by
    intro α hα
    obtain ⟨⟨hαS, htu⟩, htop_eq⟩ := (Finset.mem_filter.mp hα).imp_left Finset.mem_filter.mp
    have hcnt := (hα_props α hαS).2
    rw [Finset.mem_filter]
    refine ⟨hαS, funext fun x ↦ Fin.lastCases ?_ (Fin.lastCases ?_ ?_) x⟩
    · rw [blockDeg_def, hH_C_eq, ← hlm_count, hcnt a, htu, htop_eq]
      simp only [eC, Fin.lastCases_last, c_top, ↓reduceIte]
    · rw [blockDeg_def]
      simp only [eC, Fin.lastCases_castSucc, Fin.lastCases_last]
      refine Finset.sum_eq_zero fun j hj ↦ hHB_eq α hα j ?_
      have hj' := (Finset.mem_filter.mp hj).2; simp only [ℓC] at hj'
      split_ifs at hj' with h1 h2
      · exact absurd (Fin.castSucc_inj.mp hj') (Fin.castSucc_ne_last _)
      · exact absurd hj'.symm (Fin.castSucc_ne_last _)
      · omega
    · intro b
      rw [blockDeg_def, hF_C_eq b, ← hlm_count, hcnt (b.val + 1), htu, htop_eq]
      simp only [eC, Fin.lastCases_castSucc]
      have hb_lt : b.val < B_eq := b.isLt
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), add_zero]
  have hbdC := sum_norm_blockFilter_le ℓC eC (by simp [eC]) S hS_nn c hM htorus
  dsimp only at hbdC
  have hm_eq_C : (∑ x : Fin (B_eq + 1), eC (Fin.castSucc x)) + eC (Fin.last (B_eq + 1)) = m := by
    rw [Fin.sum_univ_castSucc]; simp only [eC, Fin.lastCases_castSucc, Fin.lastCases_last]
    omega
  have hr1_C : eC (Fin.last (B_eq + 1)) - 1 = c_top := by simp [eC]
  have hHC_le : √((Finset.univ.filter
      (fun j : Fin R ↦ ℓC j = Fin.last (B_eq + 1))).card : ℝ) ^ c_top ≤ g a ^ c_top := by
    rw [hH_C_eq]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (hF_card a ha1)) _
  have hFC_le : ∏ x : Fin (B_eq + 1),
      √((Finset.univ.filter (fun j : Fin R ↦ ℓC j = Fin.castSucc x)).card : ℝ) ^
        eC (Fin.castSucc x) ≤
      ∏ b : Fin B_eq, g (b.val + 1) ^ (Finset.univ.filter fun i : Fin d ↦ s i =
          b.val + 1).card := by
    rw [Fin.prod_univ_castSucc]
    have hlast0 : eC (Fin.castSucc (Fin.last B_eq)) = 0 := by simp [eC]
    rw [hlast0, pow_zero, mul_one]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (Real.sqrt_nonneg _) _) fun b _ ↦ ?_
    simp only [eC, Fin.lastCases_castSucc, hF_C_eq b]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (Real.sqrt_le_sqrt (hF_card (b.val + 1) (by omega))) _
  have hprod_all_C : (∏ b : Fin B_eq, g (b.val + 1) ^
        (Finset.univ.filter fun i : Fin d ↦ s i = b.val + 1).card) * g a ^ c_top =
      ∏ i : Fin d, g (s i) := by
    have heq2 : (∏ b : Fin (B_eq + 1), g (b.val + 1) ^
          (Finset.univ.filter fun i : Fin d ↦ s i = b.val + 1).card) =
        ∏ i : Fin d, g (s i) := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := map_i_B) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun b _ ↦ ?_
      have hfilt : Finset.univ.filter (fun i : Fin d ↦ map_i_B i = b) =
          Finset.univ.filter (fun i : Fin d ↦ s i = b.val + 1) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_i_B, Fin.ext_iff]
        have := (hs_mem i).1; omega
      have hcongr : ∏ i ∈ Finset.univ.filter (fun i : Fin d ↦ map_i_B i = b), g (s i) =
          ∏ _i ∈ Finset.univ.filter (fun i : Fin d ↦ map_i_B i = b), g (b.val + 1) :=
        Finset.prod_congr rfl fun i hi ↦ by
          rw [hfilt] at hi
          rw [(Finset.mem_filter.mp hi).2]
      rw [hcongr, Finset.prod_const, hfilt]
    calc (∏ b : Fin B_eq, g (b.val + 1) ^
          (Finset.univ.filter fun i : Fin d ↦ s i = b.val + 1).card) * g a ^ c_top
        = ∏ b : Fin (B_eq + 1), g (b.val + 1) ^
            (Finset.univ.filter fun i : Fin d ↦ s i = b.val + 1).card := by
            rw [Fin.prod_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last]
            have ha_eq : B_eq + 1 = a := Nat.sub_add_cancel ha1
            rw [ha_eq]
      _ = ∏ i : Fin d, g (s i) := heq2
  have hcoeff_bd : ∑ α ∈ S.filter (fun α ↦ blockDeg ℓC α = eC), ‖c α‖ ≤
      (64 * Real.exp 1) ^ m *
        √((Finset.univ.filter (fun j : Fin R ↦ ℓC j = Fin.last (B_eq + 1))).card : ℝ) ^ c_top *
        (∏ x : Fin (B_eq + 1),
          √((Finset.univ.filter (fun j : Fin R ↦ ℓC j = Fin.castSucc x)).card : ℝ) ^
            eC (Fin.castSucc x)) * M := by
    rw [hm_eq_C, hr1_C] at hbdC; exact hbdC
  calc ∑ α ∈ S_eq, ‖c α‖
      ≤ ∑ α ∈ S.filter (fun α ↦ blockDeg ℓC α = eC), ‖c α‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsubC fun _ _ _ ↦ norm_nonneg _
    _ ≤ (64 * Real.exp 1) ^ m *
          √((Finset.univ.filter (fun j : Fin R ↦ ℓC j = Fin.last (B_eq + 1))).card : ℝ) ^
            c_top *
          (∏ x : Fin (B_eq + 1),
            √((Finset.univ.filter (fun j : Fin R ↦ ℓC j = Fin.castSucc x)).card : ℝ) ^
              eC (Fin.castSucc x)) * M := hcoeff_bd
    _ ≤ (64 * Real.exp 1) ^ m *
          ((∏ b : Fin B_eq, g (b.val + 1) ^
            (Finset.univ.filter fun i : Fin d ↦ s i = b.val + 1).card) * g a ^ c_top) * M := by
        rw [mul_comm (∏ b : Fin B_eq, _), mul_assoc ((64 * Real.exp 1) ^ m)]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul hHC_le hFC_le
            (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (Real.sqrt_nonneg _) _)
            (pow_nonneg (Real.sqrt_nonneg _) _)) (pow_nonneg (by positivity) m)) hM
    _ = (64 * Real.exp 1) ^ m * (∏ i : Fin d, g (s i)) * M := by rw [hprod_all_C]

private lemma tuple_slice_bound {R m d : ℕ} (hd1 : 1 ≤ d) (hdm : d + 1 = m) {K : ℕ} {C_P : ℝ}
    {S : Finset (Fin R → ℤ)} (hS_nn : ∀ α ∈ S, ∀ j : Fin R, 0 ≤ α j)
    (c : (Fin R → ℤ) → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (htorus : ∀ z : Fin R → Circle, ‖∑ α ∈ S, c α * ∏ j : Fin R, (z j : ℂ) ^ (α j)‖ ≤ M)
    (dyadicLevel : Fin R → ℕ) (hdl_bounds : ∀ j : Fin R, 1 ≤ dyadicLevel j ∧ dyadicLevel j ≤ K)
    (hF_card : ∀ u : ℕ, 1 ≤ u →
      ((Finset.univ.filter (fun j : Fin R ↦ dyadicLevel j = u)).card : ℝ) ≤
        C_P * ((2 : ℝ) ^ u / (u : ℝ)))
    (hlm_count : ∀ (α : Fin R → ℤ) (u : ℕ),
      (∑ j : Fin R, Multiset.replicate (α j).natAbs (dyadicLevel j)).count u =
        ∑ j ∈ Finset.univ.filter (fun j : Fin R ↦ dyadicLevel j = u), (α j).natAbs)
    (tupleOf : (Fin R → ℤ) → Fin d → ℕ) (topOf : (Fin R → ℤ) → ℕ)
    (hα_props : ∀ α ∈ S,
      (∑ j : Fin R, (α j).natAbs = m) ∧ (tupleOf α ⟨d - 1, by omega⟩ ≤ topOf α) ∧
      (∀ u : ℕ, (∑ j : Fin R, Multiset.replicate (α j).natAbs (dyadicLevel j)).count u =
        (Finset.univ.filter fun i : Fin d ↦ tupleOf α i = u).card +
          if topOf α = u then 1 else 0))
    {s : Fin d → ℕ} (hs_mem : ∀ i : Fin d, 1 ≤ s i ∧ s i ≤ K) (hs_mono : Monotone s) :
    let g : ℕ → ℝ := fun u ↦ √(C_P * ((2 : ℝ) ^ u / (u : ℝ)))
    ∑ α ∈ S.filter (fun α ↦ tupleOf α = s), ‖c α‖ ≤
      2 * (64 * Real.exp 1) ^ m * (∏ i : Fin d, g (s i)) * M := by
  intro g
  set a : ℕ := s ⟨d - 1, by omega⟩
  have ha1 : 1 ≤ a := (hs_mem ⟨d - 1, by omega⟩).1
  have hs_le_a : ∀ i : Fin d, s i ≤ a :=
      fun i ↦ hs_mono (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt))
  set S_s := S.filter (fun α ↦ tupleOf α = s)
  have hsplit_s : ∑ α ∈ S_s, ‖c α‖ =
      ∑ α ∈ S_s.filter (fun α ↦ a < topOf α), ‖c α‖ +
        ∑ α ∈ S_s.filter (fun α ↦ topOf α = a), ‖c α‖ := by
    rw [← Finset.sum_filter_add_sum_filter_not S_s (fun α ↦ a < topOf α)]
    congr 1
    refine Finset.sum_congr (Finset.ext fun α ↦ ?_) fun _ _ ↦ rfl
    simp only [Finset.mem_filter]
    refine ⟨fun ⟨hα, hnot⟩ ↦ ?_, fun ⟨hα, heq⟩ ↦ ⟨hα, by omega⟩⟩
    have hlast := (hα_props α (Finset.mem_filter.mp hα).1).2.1
    have hge : a ≤ topOf α := by simpa [a, (Finset.mem_filter.mp hα).2] using hlast
    exact ⟨hα, by omega⟩
  have hgt_bd := tuple_slice_gt_le hdm hS_nn c hM htorus dyadicLevel hdl_bounds hF_card
    hlm_count tupleOf topOf (fun α hα ↦ ⟨(hα_props α hα).1, (hα_props α hα).2.2⟩)
    hs_mem hs_le_a
  have heq_bd := tuple_slice_eq_le hdm hS_nn c hM htorus dyadicLevel hdl_bounds hF_card
    hlm_count tupleOf topOf (fun α hα ↦ ⟨(hα_props α hα).1, (hα_props α hα).2.2⟩)
    hs_mem ha1 hs_le_a
  calc ∑ α ∈ S_s, ‖c α‖
      = ∑ α ∈ S_s.filter (fun α ↦ a < topOf α), ‖c α‖ +
          ∑ α ∈ S_s.filter (fun α ↦ topOf α = a), ‖c α‖ := hsplit_s
    _ ≤ (64 * Real.exp 1) ^ m * (∏ i : Fin d, g (s i)) * M +
          (64 * Real.exp 1) ^ m * (∏ i : Fin d, g (s i)) * M := add_le_add hgt_bd heq_bd
    _ = 2 * (64 * Real.exp 1) ^ m * (∏ i : Fin d, g (s i)) * M := by ring

private lemma sum_tuple_main_le {m d K : ℕ} (hd1 : 1 ≤ d) (hdm : d + 1 = m) {C_P L x : ℝ}
    (hCP : 0 ≤ C_P) (hx_pos : 0 < x) (hlogx_pos : 0 < Real.log x)
    (hK_le_L : (K : ℝ) ≤ L) (hL_def : L = Real.log x / Real.log 2)
    (T : Finset (Fin d → ℕ))
    (hT_spec : ∀ s ∈ T, (∀ i, 1 ≤ s i ∧ s i ≤ K) ∧ Monotone s ∧
      (∑ i : Fin d, s i) + s ⟨d - 1, by omega⟩ ≤ K) :
    let r_geom : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2)
    let q_geom : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / (2 * (m : ℝ)))
    let C_geom : ℝ := (r_geom / (r_geom - 1)) * (1 / (1 - q_geom)) ^ d
    let g : ℕ → ℝ := fun u ↦ √(C_P * ((2 : ℝ) ^ u / (u : ℝ)))
    let T_main := T.filter fun s ↦ L / (4 * (m : ℝ)) ≤ (s ⟨0, by omega⟩ : ℝ)
    ∑ s ∈ T_main, ∏ i : Fin d, g (s i) ≤
      √C_P ^ d * (4 * (m : ℝ) * Real.log 2) ^ ((d : ℝ) / 2) * C_geom *
        (x ^ (((m : ℝ) - 1) / (2 * (m : ℝ))) / (Real.log x) ^ (((m : ℝ) - 1) / 2)) := by
  intro r_geom q_geom C_geom g T_main
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have L_pos : 0 < L := by rw [hL_def]; exact div_pos hlogx_pos hlog2_pos
  have hd_real : (d : ℝ) = (m : ℝ) - 1 := by rw [← hdm]; push_cast; ring
  have hr_gt1 : 1 < r_geom := Real.one_lt_rpow one_lt_two (by positivity)
  have hq_pos : 0 < q_geom := Real.rpow_pos_of_pos two_pos _
  have hq_lt1 : q_geom < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
    (div_neg_of_neg_of_pos (by norm_num) (mul_pos zero_lt_two hm_pos))
  set i_last : Fin d := ⟨d - 1, by omega⟩
  set sc : ℝ := x ^ (((m : ℝ) - 1) / (2 * (m : ℝ))) / (Real.log x) ^ (((m : ℝ) - 1) / 2)
  have hpow2_L : (2 : ℝ) ^ (((d : ℝ) / (2 * (m : ℝ))) * L) =
      x ^ (((m : ℝ) - 1) / (2 * (m : ℝ))) := by
    rw [hd_real, Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos hx_pos]
    congr 1; rw [hL_def]; field_simp [hlog2_pos.ne']
  have hL_rpow : (4 * (m : ℝ) / L) ^ ((d : ℝ) / 2) =
      (4 * (m : ℝ) * Real.log 2) ^ ((d : ℝ) / 2) / (Real.log x) ^ (((m : ℝ) - 1) / 2) := by
    have hrew : 4 * (m : ℝ) / L = (4 * (m : ℝ) * Real.log 2) / Real.log x := by
      rw [hL_def]; field_simp [hlog2_pos.ne', hlogx_pos.ne']
    rw [hrew, Real.div_rpow (by positivity) hlogx_pos.le, ← hd_real]
  have hterm_main : ∀ s ∈ T_main, ∏ i : Fin d, g (s i) ≤
      √C_P ^ d * (4 * (m : ℝ) / L) ^ ((d : ℝ) / 2) *
        (2 : ℝ) ^ (((∑ i : Fin d, (s i : ℝ))) / 2) := fun s hs ↦ by
    obtain ⟨hsT, hs0_ge⟩ := Finset.mem_filter.mp hs
    obtain ⟨hs1_mem, hs_mono, _⟩ := hT_spec s hsT
    have hterm : ∀ i : Fin d, g (s i) =
        √C_P * (2 : ℝ) ^ ((s i : ℝ) / 2) * (s i : ℝ) ^ (-(1 / 2 : ℝ)) := fun i ↦ by
      have hsi_pos : (0 : ℝ) < s i := by exact_mod_cast (hs1_mem i).1
      dsimp only [g]
      rw [Real.sqrt_mul hCP, Real.sqrt_div (by positivity),
        Real.sqrt_eq_rpow ((2 : ℝ) ^ s i), ← Real.rpow_natCast (2 : ℝ) (s i),
        ← Real.rpow_mul two_pos.le, Real.sqrt_eq_rpow (s i : ℝ), Real.rpow_neg hsi_pos.le]
      ring_nf
    have hprod_g : ∏ i : Fin d, g (s i) =
        √C_P ^ d * (2 : ℝ) ^ (((∑ i : Fin d, (s i : ℝ))) / 2) *
          ∏ i : Fin d, ((s i : ℝ) ^ (-(1 / 2 : ℝ))) := by
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      congr 2; rw [← Real.rpow_sum_of_pos two_pos, Finset.sum_div]
    rw [hprod_g]
    have hprod_inv : ∏ i : Fin d, ((s i : ℝ) ^ (-(1 / 2 : ℝ))) ≤
        (4 * (m : ℝ) / L) ^ ((d : ℝ) / 2) := by
      have hfac : ∀ i : Fin d, (s i : ℝ) ^ (-(1 / 2 : ℝ)) ≤
          (4 * (m : ℝ) / L) ^ (1 / 2 : ℝ) := fun i ↦ by
        have hsi_ge : L / (4 * (m : ℝ)) ≤ (s i : ℝ) :=
          hs0_ge.trans (by exact_mod_cast hs_mono (Fin.le_def.mpr (Nat.zero_le _)))
        have hinv_le : (s i : ℝ)⁻¹ ≤ 4 * (m : ℝ) / L := by
          rw [← inv_div L (4 * (m : ℝ))]; exact inv_anti₀ (by positivity) hsi_ge
        rw [Real.rpow_neg (Nat.cast_nonneg _), ← Real.inv_rpow (Nat.cast_nonneg _)]
        exact Real.rpow_le_rpow (by positivity) hinv_le (by positivity)
      calc ∏ i : Fin d, ((s i : ℝ) ^ (-(1 / 2 : ℝ)))
          ≤ ∏ _i : Fin d, (4 * (m : ℝ) / L) ^ (1 / 2 : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ hfac i
        _ = ((4 * (m : ℝ) / L) ^ (1 / 2 : ℝ)) ^ d := by simp
        _ = (4 * (m : ℝ) / L) ^ ((d : ℝ) / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf
    calc √C_P ^ d * (2 : ℝ) ^ (((∑ i : Fin d, (s i : ℝ))) / 2) *
          ∏ i : Fin d, ((s i : ℝ) ^ (-(1 / 2 : ℝ)))
        ≤ √C_P ^ d * (2 : ℝ) ^ (((∑ i : Fin d, (s i : ℝ))) / 2) *
            (4 * (m : ℝ) / L) ^ ((d : ℝ) / 2) := mul_le_mul_of_nonneg_left hprod_inv (by positivity)
      _ = √C_P ^ d * (4 * (m : ℝ) / L) ^ ((d : ℝ) / 2) *
            (2 : ℝ) ^ (((∑ i : Fin d, (s i : ℝ))) / 2) := by ring
  set U_box := Fintype.piFinset fun _ : Fin d ↦ Finset.Icc 0 K
  let uOf (s : Fin d → ℕ) (i : Fin d) : ℕ := s i_last - s i
  have hT_main_props : ∀ s ∈ T_main, uOf s ∈ U_box ∧
      s i_last ∈ Finset.Icc 0 ((K + ∑ i : Fin d, uOf s i) / m) ∧
      (∑ i : Fin d, (s i : ℝ)) = (d : ℝ) * (s i_last : ℝ) - ∑ i : Fin d, (uOf s i : ℝ) :=
    fun s hs ↦ by
      obtain ⟨hs_mem, hs_mono, hs_sumK⟩ := hT_spec s (Finset.mem_filter.mp hs).1
      have hs_le : ∀ i : Fin d, s i ≤ s i_last := fun i ↦
        hs_mono (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt))
      have hu_mem : uOf s ∈ U_box := Fintype.mem_piFinset.mpr fun i ↦
        Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Nat.sub_le _ _).trans (hs_mem i_last).2⟩
      have hsum_add : (∑ i : Fin d, s i) + ∑ i : Fin d, uOf s i = d * s i_last := by
        rw [← Finset.sum_add_distrib]
        calc ∑ i : Fin d, (s i + (s i_last - s i))
            = ∑ _i : Fin d, s i_last := Finset.sum_congr rfl fun i _ ↦ Nat.add_sub_of_le (hs_le i)
          _ = d * s i_last := by simp
      have hma : m * s i_last ≤ K + ∑ i : Fin d, uOf s i := by
        have : d * s i_last + s i_last = m * s i_last := by rw [← hdm, add_one_mul]
        linarith
      have ha_mem : s i_last ∈ Finset.Icc 0 ((K + ∑ i : Fin d, uOf s i) / m) :=
        Finset.mem_Icc.mpr ⟨Nat.zero_le _,
          (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hma)⟩
      have hreal_sum : (∑ i : Fin d, (s i : ℝ)) =
          (d : ℝ) * (s i_last : ℝ) - ∑ i : Fin d, (uOf s i : ℝ) := by
        have hcast : ((∑ i : Fin d, s i : ℕ) : ℝ) + ((∑ i : Fin d, uOf s i : ℕ) : ℝ) =
            ((d * s i_last : ℕ) : ℝ) := by exact_mod_cast hsum_add
        push_cast at hcast; linarith
      exact ⟨hu_mem, ha_mem, hreal_sum⟩
  have hexp_sum_le : ∑ s ∈ T_main, (2 : ℝ) ^ (((∑ i : Fin d, (s i : ℝ))) / 2) ≤
      C_geom * (2 : ℝ) ^ (((d : ℝ) / (2 * (m : ℝ))) * L) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := uOf) (t := U_box)
      (fun s hs ↦ (hT_main_props s hs).1)]
    have hfib_u : ∀ u ∈ U_box,
        ∑ s ∈ T_main.filter (fun s ↦ uOf s = u), (2 : ℝ) ^ (((∑ i : Fin d, (s i : ℝ))) / 2) ≤
        (r_geom / (r_geom - 1)) * (2 : ℝ) ^ (((d : ℝ) / (2 * (m : ℝ))) * L) *
          ∏ i : Fin d, q_geom ^ (u i) := fun u _ ↦ by
      set N_u : ℕ := (K + ∑ i : Fin d, u i) / m
      have hinj_a : Set.InjOn (fun s : Fin d → ℕ ↦ s i_last)
          (T_main.filter (fun s ↦ uOf s = u)) := by
        intro s₁ hs₁ s₂ hs₂ ha_eq
        have hs₁T := (Finset.mem_filter.mp (Finset.mem_filter.mp hs₁).1).1
        have hs₂T := (Finset.mem_filter.mp (Finset.mem_filter.mp hs₂).1).1
        have hs₁_mono := (hT_spec s₁ hs₁T).2.1
        have hs₂_mono := (hT_spec s₂ hs₂T).2.1
        have hu₁ := (Finset.mem_filter.mp hs₁).2
        have hu₂ := (Finset.mem_filter.mp hs₂).2
        ext i
        have hle₁ : s₁ i ≤ s₁ i_last := hs₁_mono (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt))
        have hle₂ : s₂ i ≤ s₂ i_last := hs₂_mono (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt))
        have hui₁ : s₁ i_last - s₁ i = u i := congrFun hu₁ i
        have hui₂ : s₂ i_last - s₂ i = u i := congrFun hu₂ i
        dsimp only at ha_eq; omega
      have hmaps_a : Set.MapsTo (fun s : Fin d → ℕ ↦ s i_last)
          (T_main.filter (fun s ↦ uOf s = u)) (Finset.Icc 0 N_u) := fun s hs ↦ by
        obtain ⟨hsM, rfl⟩ := Finset.mem_filter.mp hs; exact (hT_main_props s hsM).2.1
      have hrew_term : ∀ s ∈ T_main.filter (fun s ↦ uOf s = u),
          (2 : ℝ) ^ (((∑ i : Fin d, (s i : ℝ))) / 2) =
            (2 : ℝ) ^ (-(∑ i : Fin d, (u i : ℝ)) / 2) * r_geom ^ (s i_last) := fun s hs ↦ by
        obtain ⟨hsM, rfl⟩ := Finset.mem_filter.mp hs
        rw [(hT_main_props s hsM).2.2,
          show ((d : ℝ) * (s i_last : ℝ) - ∑ i : Fin d, (uOf s i : ℝ)) / 2 =
            -(∑ i : Fin d, (uOf s i : ℝ)) / 2 + ((d : ℝ) / 2) * (s i_last : ℝ) by ring,
          Real.rpow_add two_pos]
        congr 1; dsimp [r_geom]; rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
      rw [Finset.sum_congr rfl hrew_term, ← Finset.mul_sum]
      have hsum_a_le : ∑ s ∈ T_main.filter (fun s ↦ uOf s = u), r_geom ^ (s i_last) ≤
          ∑ a ∈ Finset.Icc 0 N_u, r_geom ^ a := by
        rw [← Finset.sum_image (f := fun g ↦ r_geom ^ g) hinj_a]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps_a)
          fun _ _ _ ↦ by positivity
      have hNu_real : (N_u : ℝ) ≤ ((K : ℝ) + ∑ i : Fin d, (u i : ℝ)) / (m : ℝ) := by
        have hcast : (N_u : ℝ) * (m : ℝ) ≤ (K : ℝ) + ∑ i : Fin d, (u i : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self (K + ∑ i : Fin d, u i) m
        exact (le_div_iff₀ hm_pos).mpr hcast
      have hr_Nu : r_geom ^ N_u ≤
          (2 : ℝ) ^ (((d : ℝ) / (2 * (m : ℝ))) * L +
            ((d : ℝ) / (2 * (m : ℝ))) * ∑ i : Fin d, (u i : ℝ)) := by
        dsimp [r_geom]; rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
        refine Real.rpow_le_rpow_of_exponent_le one_lt_two.le ?_
        have h1 : ((d : ℝ) / 2) * (N_u : ℝ) ≤
            ((d : ℝ) / 2) * (((K : ℝ) + ∑ i : Fin d, (u i : ℝ)) / (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hNu_real (by positivity)
        have h2 : ((d : ℝ) / 2) * (((K : ℝ) + ∑ i : Fin d, (u i : ℝ)) / (m : ℝ)) ≤
            ((d : ℝ) / 2) * ((L + ∑ i : Fin d, (u i : ℝ)) / (m : ℝ)) := by gcongr
        exact h1.trans (h2.trans_eq (by ring))
      have hexp_cancel : (2 : ℝ) ^ (-(∑ i : Fin d, (u i : ℝ)) / 2) *
          (2 : ℝ) ^ (((d : ℝ) / (2 * (m : ℝ))) * L +
            ((d : ℝ) / (2 * (m : ℝ))) * ∑ i : Fin d, (u i : ℝ)) =
          (2 : ℝ) ^ (((d : ℝ) / (2 * (m : ℝ))) * L) * ∏ i : Fin d, q_geom ^ (u i) := by
        rw [← Real.rpow_add two_pos]
        have hexp_id : -(∑ i : Fin d, (u i : ℝ)) / 2 +
            (((d : ℝ) / (2 * (m : ℝ))) * L +
              ((d : ℝ) / (2 * (m : ℝ))) * ∑ i : Fin d, (u i : ℝ)) =
            ((d : ℝ) / (2 * (m : ℝ))) * L +
              (-(1 : ℝ) / (2 * (m : ℝ))) * ∑ i : Fin d, (u i : ℝ) := by
          rw [hd_real]; field_simp [hm_pos.ne']; ring
        rw [hexp_id, Real.rpow_add two_pos]; congr 1
        have hqi : ∀ i : Fin d, q_geom ^ (u i) =
            (2 : ℝ) ^ ((-(1 : ℝ) / (2 * (m : ℝ))) * (u i : ℝ)) := fun i ↦ by
          dsimp [q_geom]; rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
        simp_rw [hqi, ← Real.rpow_sum_of_pos two_pos, ← Finset.mul_sum]
      calc (2 : ℝ) ^ (-(∑ i : Fin d, (u i : ℝ)) / 2) *
            ∑ s ∈ T_main.filter (fun s ↦ uOf s = u), r_geom ^ (s i_last)
          ≤ (2 : ℝ) ^ (-(∑ i : Fin d, (u i : ℝ)) / 2) * ((r_geom / (r_geom - 1)) * r_geom ^ N_u) :=
            mul_le_mul_of_nonneg_left (hsum_a_le.trans (geom_sum_le_mul_pow hr_gt1 N_u))
              (by positivity)
        _ ≤ (2 : ℝ) ^ (-(∑ i : Fin d, (u i : ℝ)) / 2) *
              ((r_geom / (r_geom - 1)) *
                (2 : ℝ) ^ (((d : ℝ) / (2 * (m : ℝ))) * L +
                  ((d : ℝ) / (2 * (m : ℝ))) * ∑ i : Fin d, (u i : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr_Nu
              (div_nonneg (by positivity) (sub_pos.mpr hr_gt1).le)) (by positivity)
        _ = (r_geom / (r_geom - 1)) * (2 : ℝ) ^ (((d : ℝ) / (2 * (m : ℝ))) * L) *
              ∏ i : Fin d, q_geom ^ (u i) := by
            rw [← mul_assoc, mul_comm ((2 : ℝ) ^ _), mul_assoc (r_geom / (r_geom - 1)), hexp_cancel]
            ring
    have hprod_U : ∑ u ∈ U_box, ∏ i : Fin d, q_geom ^ (u i) ≤ (1 / (1 - q_geom)) ^ d := by
      dsimp [U_box]; rw [← Finset.prod_univ_sum]
      calc ∏ _i : Fin d, ∑ k ∈ Finset.Icc 0 K, q_geom ^ k
          ≤ ∏ _i : Fin d, (1 / (1 - q_geom)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
              fun _ _ ↦ geom_sum_inv_le hq_pos.le hq_lt1 K
        _ = (1 / (1 - q_geom)) ^ d := by simp
    calc ∑ u ∈ U_box, ∑ s ∈ T_main.filter (fun s ↦ uOf s = u),
            (2 : ℝ) ^ (((∑ i : Fin d, (s i : ℝ))) / 2)
        ≤ ∑ u ∈ U_box, ((r_geom / (r_geom - 1)) *
            (2 : ℝ) ^ (((d : ℝ) / (2 * (m : ℝ))) * L) * ∏ i : Fin d, q_geom ^ (u i)) :=
          Finset.sum_le_sum hfib_u
      _ = (r_geom / (r_geom - 1)) * (2 : ℝ) ^ (((d : ℝ) / (2 * (m : ℝ))) * L) *
            ∑ u ∈ U_box, ∏ i : Fin d, q_geom ^ (u i) := by rw [← Finset.mul_sum]
      _ ≤ (r_geom / (r_geom - 1)) * (2 : ℝ) ^ (((d : ℝ) / (2 * (m : ℝ))) * L) *
            (1 / (1 - q_geom)) ^ d :=
          mul_le_mul_of_nonneg_left hprod_U
            (mul_nonneg (div_nonneg (by positivity) (sub_pos.mpr hr_gt1).le) (by positivity))
      _ = C_geom * (2 : ℝ) ^ (((d : ℝ) / (2 * (m : ℝ))) * L) := by dsimp [C_geom]; ring
  calc ∑ s ∈ T_main, ∏ i : Fin d, g (s i)
      ≤ ∑ s ∈ T_main, (√C_P ^ d * (4 * (m : ℝ) / L) ^ ((d : ℝ) / 2) *
          (2 : ℝ) ^ (((∑ i : Fin d, (s i : ℝ))) / 2)) := Finset.sum_le_sum hterm_main
    _ = √C_P ^ d * (4 * (m : ℝ) / L) ^ ((d : ℝ) / 2) *
          ∑ s ∈ T_main, (2 : ℝ) ^ (((∑ i : Fin d, (s i : ℝ))) / 2) := by rw [← Finset.mul_sum]
    _ ≤ √C_P ^ d * (4 * (m : ℝ) / L) ^ ((d : ℝ) / 2) *
          (C_geom * (2 : ℝ) ^ (((d : ℝ) / (2 * (m : ℝ))) * L)) :=
        mul_le_mul_of_nonneg_left hexp_sum_le (by positivity)
    _ = √C_P ^ d * (4 * (m : ℝ) * Real.log 2) ^ ((d : ℝ) / 2) * C_geom * sc := by
        rw [hpow2_L, hL_rpow]; dsimp [sc]; ring

private lemma sum_tuple_tail_le {m d K : ℕ} (hd1 : 1 ≤ d) (hdm : d + 1 = m) {C_P L x : ℝ}
    (hCP : 0 ≤ C_P) (hx_pos : 0 < x) (hlogx_ge1 : 1 ≤ Real.log x)
    (hK_le_L : (K : ℝ) ≤ L) (hL_def : L = Real.log x / Real.log 2)
    (hL_ge : ((2 * d + 2).factorial : ℝ) /
      (3 * Real.log 2 / (8 * (m : ℝ) * (d : ℝ))) ^ (2 * d + 2) ≤ L)
    (T : Finset (Fin d → ℕ))
    (hT_box : T ⊆ Fintype.piFinset fun _ : Fin d ↦ Finset.Icc 1 K)
    (hT_spec : ∀ s ∈ T, (∀ i, 1 ≤ s i ∧ s i ≤ K) ∧ Monotone s ∧
      (∑ i : Fin d, s i) + s ⟨d - 1, by omega⟩ ≤ K) :
    let g : ℕ → ℝ := fun u ↦ √(C_P * ((2 : ℝ) ^ u / (u : ℝ)))
    let T_tail := T.filter fun s ↦ (s ⟨0, by omega⟩ : ℝ) < L / (4 * (m : ℝ))
    ∑ s ∈ T_tail, ∏ i : Fin d, g (s i) ≤
      (2 * √C_P) ^ d *
        (x ^ (((m : ℝ) - 1) / (2 * (m : ℝ))) / (Real.log x) ^ (((m : ℝ) - 1) / 2)) := by
  intro g T_tail
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_real : (d : ℝ) = (m : ℝ) - 1 := by rw [← hdm]; push_cast; ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlogx_pos : 0 < Real.log x := by linarith
  have hL_pos : 0 < L := by rw [hL_def]; positivity
  set c_decay : ℝ := 3 * Real.log 2 / (8 * (m : ℝ) * (d : ℝ))
  have hc_decay_pos : 0 < c_decay := by positivity
  set i0 : Fin d := ⟨0, by omega⟩
  set i_last : Fin d := ⟨d - 1, by omega⟩
  set sc : ℝ := x ^ (((m : ℝ) - 1) / (2 * (m : ℝ))) / (Real.log x) ^ (((m : ℝ) - 1) / 2)
  have hpow2_L : (2 : ℝ) ^ (((d : ℝ) / (2 * (m : ℝ))) * L) =
      x ^ (((m : ℝ) - 1) / (2 * (m : ℝ))) := by
    rw [hd_real, Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos hx_pos]
    congr 1; rw [hL_def]; field_simp [hlog2_pos.ne']
  have hterm_tail : ∀ s ∈ T_tail, ∏ i : Fin d, g (s i) ≤
      √C_P ^ d * (2 : ℝ) ^ (((d : ℝ) / (2 * (m : ℝ))) * L -
        3 * L / (8 * (m : ℝ) * (d : ℝ))) := fun s hs ↦ by
    obtain ⟨hsT, hs0_lt⟩ := Finset.mem_filter.mp hs
    obtain ⟨hs1_mem, hs_mono, hs_sumK⟩ := hT_spec s hsT
    have hterm : ∀ i : Fin d, g (s i) =
        √C_P * (2 : ℝ) ^ ((s i : ℝ) / 2) * (s i : ℝ) ^ (-(1 / 2 : ℝ)) := fun i ↦ by
      have hsi_pos : (0 : ℝ) < s i := by exact_mod_cast (hs1_mem i).1
      dsimp only [g]
      rw [Real.sqrt_mul hCP, Real.sqrt_div (by positivity),
        Real.sqrt_eq_rpow ((2 : ℝ) ^ s i), ← Real.rpow_natCast (2 : ℝ) (s i),
        ← Real.rpow_mul two_pos.le, Real.sqrt_eq_rpow (s i : ℝ), Real.rpow_neg hsi_pos.le]
      ring_nf
    have hprod_g : ∏ i : Fin d, g (s i) =
        √C_P ^ d * (2 : ℝ) ^ (((∑ i : Fin d, (s i : ℝ))) / 2) *
          ∏ i : Fin d, ((s i : ℝ) ^ (-(1 / 2 : ℝ))) := by
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      congr 2; rw [← Real.rpow_sum_of_pos two_pos, Finset.sum_div]
    rw [hprod_g]
    have hprod_inv1 : ∏ i : Fin d, ((s i : ℝ) ^ (-(1 / 2 : ℝ))) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ by positivity) fun i _ ↦
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (hs1_mem i).1) (by norm_num)
    have hsum_s_le : ((∑ i : Fin d, (s i : ℝ))) / 2 ≤
        ((d : ℝ) / (2 * (m : ℝ))) * L - 3 * L / (8 * (m : ℝ) * (d : ℝ)) := by
      have hsum_real : (∑ i : Fin d, (s i : ℝ)) + (s i_last : ℝ) ≤ L :=
        (by exact_mod_cast hs_sumK :
          (∑ i : Fin d, (s i : ℝ)) + (s i_last : ℝ) ≤ (K : ℝ)).trans hK_le_L
      have hpoint : ∀ i : Fin d,
          (s i : ℝ) + (∑ j : Fin d, (s j : ℝ)) ≤
            if i = i0 then (s i0 : ℝ) + ∑ j : Fin d, (s j : ℝ) else L := fun i ↦ by
        split_ifs with hi
        · subst hi; exact le_rfl
        · have hle_last : (s i : ℝ) ≤ (s i_last : ℝ) := by
            exact_mod_cast hs_mono (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt))
          linarith
      have hsum_point := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hpoint i
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hsum_point
      have hrhs_eq : (∑ i : Fin d, if i = i0 then (s i0 : ℝ) + ∑ j : Fin d, (s j : ℝ) else L) =
          ((s i0 : ℝ) + ∑ j : Fin d, (s j : ℝ)) + ((d : ℝ) - 1) * L := by
        rw [← Finset.add_sum_erase Finset.univ
          (fun i : Fin d ↦ if i = i0 then (s i0 : ℝ) + ∑ j : Fin d, (s j : ℝ) else L)
          (Finset.mem_univ i0)]
        simp only [↓reduceIte]
        congr 1
        have hcongr : ∑ x ∈ Finset.univ.erase i0,
            (if x = i0 then (s i0 : ℝ) + ∑ j : Fin d, (s j : ℝ) else L) =
            ∑ _x ∈ Finset.univ.erase i0, L :=
          Finset.sum_congr rfl fun x hx ↦
            ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hx).1
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hd1, Nat.cast_one]
      rw [hrhs_eq] at hsum_point
      have hd_mul : (d : ℝ) * ∑ j : Fin d, (s j : ℝ) ≤ (s i0 : ℝ) + ((d : ℝ) - 1) * L := by
        linarith
      have hrhs_strict : (s i0 : ℝ) + ((d : ℝ) - 1) * L ≤
          ((d : ℝ) ^ 2 / (m : ℝ)) * L - 3 * L / (4 * (m : ℝ)) := by
        have hid : 1 / (4 * (m : ℝ)) + ((d : ℝ) - 1) =
            (d : ℝ) ^ 2 / (m : ℝ) - 3 / (4 * (m : ℝ)) := by
          rw [hd_real]; field_simp [hm_pos.ne']; ring
        have hmul : L / (4 * (m : ℝ)) = (1 / (4 * (m : ℝ))) * L := by ring
        have h1 : (s i0 : ℝ) + ((d : ℝ) - 1) * L ≤ (1 / (4 * (m : ℝ)) + ((d : ℝ) - 1)) * L := by
          linarith [hs0_lt, hmul]
        exact h1.trans_eq (by rw [hid]; ring)
      have hdiv_d : ∑ j : Fin d, (s j : ℝ) ≤
          ((d : ℝ) / (m : ℝ)) * L - 3 * L / (4 * (m : ℝ) * (d : ℝ)) := by
        have h1 : (d : ℝ) * ∑ j : Fin d, (s j : ℝ) ≤
            (d : ℝ) * (((d : ℝ) / (m : ℝ)) * L - 3 * L / (4 * (m : ℝ) * (d : ℝ))) := by
          have halg : (d : ℝ) * (((d : ℝ) / (m : ℝ)) * L - 3 * L / (4 * (m : ℝ) * (d : ℝ))) =
              ((d : ℝ) ^ 2 / (m : ℝ)) * L - 3 * L / (4 * (m : ℝ)) := by
            field_simp [hd_pos.ne', hm_pos.ne']
          exact hd_mul.trans (hrhs_strict.trans_eq halg.symm)
        exact (mul_le_mul_iff_right₀ hd_pos).mp h1
      exact (div_le_div_of_nonneg_right hdiv_d zero_le_two).trans_eq (by ring)
    calc √C_P ^ d * (2 : ℝ) ^ (((∑ i : Fin d, (s i : ℝ))) / 2) *
          ∏ i : Fin d, ((s i : ℝ) ^ (-(1 / 2 : ℝ)))
        ≤ √C_P ^ d * (2 : ℝ) ^ (((∑ i : Fin d, (s i : ℝ))) / 2) * 1 :=
          mul_le_mul_of_nonneg_left hprod_inv1 (by positivity)
      _ = √C_P ^ d * (2 : ℝ) ^ (((∑ i : Fin d, (s i : ℝ))) / 2) := mul_one _
      _ ≤ √C_P ^ d * (2 : ℝ) ^ (((d : ℝ) / (2 * (m : ℝ))) * L -
            3 * L / (8 * (m : ℝ) * (d : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le one_lt_two.le hsum_s_le) (by positivity)
  have hcard_tail : (T_tail.card : ℝ) ≤ (2 * L) ^ d := by
    have hnat_card : T_tail.card ≤ K ^ d := by
      simpa [Fintype.card_piFinset, Nat.card_Icc, Nat.add_sub_cancel] using
        Finset.card_le_card ((Finset.filter_subset _ _).trans hT_box)
    calc (T_tail.card : ℝ)
        ≤ (K : ℝ) ^ d := by exact_mod_cast hnat_card
      _ ≤ (2 * L) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) d
  have hexp_decay : L ^ d * (Real.log x) ^ (((m : ℝ) - 1) / 2) *
      (2 : ℝ) ^ (-(3 * L / (8 * (m : ℝ) * (d : ℝ)))) ≤ 1 := by
    have hlogx_le_L : (Real.log x) ^ (((m : ℝ) - 1) / 2) ≤ L ^ (d + 1) := by
      have hlog_le_L : Real.log x ≤ L := by
        have : Real.log x = L * Real.log 2 := by rw [hL_def]; field_simp [hlog2_pos.ne']
        nlinarith [hlog2_le1]
      have hexp_le : ((m : ℝ) - 1) / 2 ≤ ((d + 1 : ℕ) : ℝ) := by
        rw [← hd_real]; push_cast; linarith
      calc (Real.log x) ^ (((m : ℝ) - 1) / 2)
          ≤ (Real.log x) ^ (((d + 1 : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le hlogx_ge1 hexp_le
        _ = (Real.log x) ^ (d + 1) := Real.rpow_natCast _ _
        _ ≤ L ^ (d + 1) := pow_le_pow_left₀ hlogx_pos.le hlog_le_L _
    have hpow2_eq : (2 : ℝ) ^ (-(3 * L / (8 * (m : ℝ) * (d : ℝ)))) =
        Real.exp (-(c_decay * L)) := by
      rw [Real.rpow_def_of_pos two_pos]; congr 1; dsimp [c_decay]; ring
    have hL_pow_le_exp : L ^ (2 * d + 1) ≤ Real.exp (c_decay * L) := by
      have hc_pow : 0 < c_decay ^ (2 * d + 2) := by positivity
      have hfac_pos : (0 : ℝ) < (2 * d + 2).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hmul_L : ((2 * d + 2).factorial : ℝ) ≤ c_decay ^ (2 * d + 2) * L :=
        ((div_le_iff₀ hc_pow).mp hL_ge).trans_eq (mul_comm _ _)
      have h2 : L ^ (2 * d + 1) ≤ (c_decay * L) ^ (2 * d + 2) / ((2 * d + 2).factorial : ℝ) := by
        rw [le_div_iff₀ hfac_pos, mul_pow]
        calc L ^ (2 * d + 1) * ((2 * d + 2).factorial : ℝ)
            ≤ L ^ (2 * d + 1) * (c_decay ^ (2 * d + 2) * L) :=
              mul_le_mul_of_nonneg_left hmul_L (by positivity)
          _ = c_decay ^ (2 * d + 2) * L ^ (2 * d + 2) := by rw [pow_succ]; ring
      exact h2.trans (Real.pow_div_factorial_le_exp (c_decay * L) (by positivity) (2 * d + 2))
    rw [hpow2_eq]
    calc L ^ d * (Real.log x) ^ (((m : ℝ) - 1) / 2) * Real.exp (-(c_decay * L))
        ≤ L ^ d * L ^ (d + 1) * Real.exp (-(c_decay * L)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlogx_le_L (by positivity)) (Real.exp_pos _).le
      _ = L ^ (2 * d + 1) * Real.exp (-(c_decay * L)) := by
          rw [← pow_add, show d + (d + 1) = 2 * d + 1 by omega]
      _ ≤ Real.exp (c_decay * L) * Real.exp (-(c_decay * L)) :=
          mul_le_mul_of_nonneg_right hL_pow_le_exp (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hexp_split : (2 : ℝ) ^ (((d : ℝ) / (2 * (m : ℝ))) * L -
        3 * L / (8 * (m : ℝ) * (d : ℝ))) =
      x ^ (((m : ℝ) - 1) / (2 * (m : ℝ))) * (2 : ℝ) ^ (-(3 * L / (8 * (m : ℝ) * (d : ℝ)))) := by
    rw [sub_eq_add_neg, Real.rpow_add two_pos, hpow2_L]
  have hlogpow_pos : 0 < (Real.log x) ^ (((m : ℝ) - 1) / 2) := by positivity
  calc ∑ s ∈ T_tail, ∏ i : Fin d, g (s i)
      ≤ ∑ _s ∈ T_tail, (√C_P ^ d * (2 : ℝ) ^ (((d : ℝ) / (2 * (m : ℝ))) * L -
          3 * L / (8 * (m : ℝ) * (d : ℝ)))) := Finset.sum_le_sum hterm_tail
    _ = (T_tail.card : ℝ) * (√C_P ^ d * (2 : ℝ) ^ (((d : ℝ) / (2 * (m : ℝ))) * L -
          3 * L / (8 * (m : ℝ) * (d : ℝ)))) := by simp
    _ ≤ (2 * L) ^ d * (√C_P ^ d * (x ^ (((m : ℝ) - 1) / (2 * (m : ℝ))) *
          (2 : ℝ) ^ (-(3 * L / (8 * (m : ℝ) * (d : ℝ)))))) := by
        rw [← hexp_split]; exact mul_le_mul_of_nonneg_right hcard_tail (by positivity)
    _ = (2 * √C_P) ^ d * sc *
          (L ^ d * (Real.log x) ^ (((m : ℝ) - 1) / 2) *
            (2 : ℝ) ^ (-(3 * L / (8 * (m : ℝ) * (d : ℝ))))) := by
        dsimp [sc]; rw [mul_pow, mul_pow]; field_simp [hlogpow_pos.ne']
    _ ≤ (2 * √C_P) ^ d * sc * 1 := mul_le_mul_of_nonneg_left hexp_decay (by positivity)
    _ = (2 * √C_P) ^ d * sc := mul_one _

private lemma homogeneous_sidon_upper_ge_two {m : ℕ} (hm : 2 ≤ m) :
    ∃ x₀ c₂ : ℝ, 3 ≤ x₀ ∧ 0 < c₂ ∧
      ∀ x : ℝ, x₀ ≤ x →
        dirichletSidonConstant (omegaShell m x) ≤
          c₂ * (x ^ (((m : ℝ) - 1) / (2 * (m : ℝ))) /
            (Real.log x) ^ (((m : ℝ) - 1) / 2)) := by
  classical
  obtain ⟨C_P, hCP1, hCP⟩ := exists_dyadic_primeCounting_upper
  have hCP_nn : 0 ≤ C_P := by linarith
  set d : ℕ := m - 1
  have hd1 : 1 ≤ d := by omega
  have hdm : d + 1 = m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  set r_geom : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2)
  have hr_gt1 : 1 < r_geom := Real.one_lt_rpow one_lt_two (by positivity)
  set q_geom : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / (2 * (m : ℝ)))
  have hq_lt1 : q_geom < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
    (div_neg_of_neg_of_pos (by norm_num) (mul_pos zero_lt_two hm_pos))
  set C_geom : ℝ := (r_geom / (r_geom - 1)) * (1 / (1 - q_geom)) ^ d
  have hC_geom_pos : 0 < C_geom :=
    mul_pos (div_pos (by positivity) (sub_pos.mpr hr_gt1))
      (pow_pos (div_pos one_pos (sub_pos.mpr hq_lt1)) d)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C_main : ℝ := 2 * (64 * Real.exp 1) ^ m * √C_P ^ d *
    (4 * (m : ℝ) * Real.log 2) ^ ((d : ℝ) / 2) * C_geom
  set c_decay : ℝ := 3 * Real.log 2 / (8 * (m : ℝ) * (d : ℝ))
  have hc_decay_pos : 0 < c_decay := by positivity
  set L₀ : ℝ := max 2 (((2 * d + 2).factorial : ℝ) / c_decay ^ (2 * d + 2))
  set x₀ : ℝ := max 4 (Real.exp (L₀ * Real.log 2))
  have hx₀_ge4 : 4 ≤ x₀ := le_max_left _ _
  set C_tail : ℝ := 2 * (64 * Real.exp 1) ^ m * (2 * √C_P) ^ d
  have hC_main_pos : 0 < C_main := by positivity
  have hC_tail_pos : 0 < C_tail := by positivity
  refine ⟨x₀, C_main + C_tail, by linarith, by positivity, fun x hx ↦ ?_⟩
  have hx4 : 4 ≤ x := hx₀_ge4.trans hx
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  set L : ℝ := Real.log x / Real.log 2
  have hL_ge : L₀ ≤ L := by
    rw [le_div_iff₀ hlog2_pos]
    have h1 := Real.log_le_log (Real.exp_pos _) ((le_max_right 4 _).trans hx)
    rwa [Real.log_exp] at h1
  have hL_ge2 : 2 ≤ L := (le_max_left 2 _).trans hL_ge
  have hlogx_ge1 : 1 ≤ Real.log x := by
    have : Real.log x = L * Real.log 2 := by dsimp [L]; field_simp [hlog2_pos.ne']
    nlinarith [Real.log_two_gt_d9, hL_ge2]
  have hfl_ge4 : 4 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx4)
  set R : ℕ := Nat.primeCounting ⌊x⌋₊
  set K : ℕ := Nat.log 2 ⌊x⌋₊
  have hK_le_L : (K : ℝ) ≤ L := by
    rw [le_div_iff₀ hlog2_pos, ← Real.log_pow]
    exact Real.log_le_log (by positivity)
      ((by exact_mod_cast Nat.pow_log_le_self 2 (by omega : ⌊x⌋₊ ≠ 0) :
        ((2 : ℝ) ^ K) ≤ ⌊x⌋₊).trans (Nat.floor_le hx_pos.le))
  set S : Finset (Fin R → ℤ) := (omegaShell m x).image (truncExpVec R)
  have hS_supp : ∀ n ∈ omegaShell m x, ∀ k ≥ R, primeExpFinsupp n k = 0 := fun _ hn _ hk ↦
    primeExpFinsupp_eq_zero_of_le (Nat.le_floor (mem_omegaShell.mp hn).2.1) hk
  rw [dirichletSidonConstant_eq_torus_sidonConstant hS_supp]
  have hscale_pos : 0 < x ^ (((m : ℝ) - 1) / (2 * (m : ℝ))) /
      (Real.log x) ^ (((m : ℝ) - 1) / 2) := by positivity
  rw [PontryaginDual.sidonConstant_le_iff (by positivity)]
  intro p
  set q : C(Fin R → Circle, ℂ) := p.val
  set M : ℝ := ‖p‖
  have hM : 0 ≤ M := norm_nonneg p
  let χOf : (Fin R → ℤ) → PontryaginDual (Fin R → Circle) :=
    fun α ↦ PaperLib.PontryaginDual.piChar fun j ↦ PontryaginDual.zpowHom (α j)
  let c : (Fin R → ℤ) → ℂ := fun α ↦ PontryaginDual.fourierCoeff q (χOf α)
  have hq_eq : q = ∑ γ ∈ PontryaginDual.torusSpectrum S,
      PontryaginDual.fourierCoeff q γ • PontryaginDual.toContinuousMap γ :=
    PaperLib.PontryaginDual.eq_sum_fourierCoeff_of_mem_trigPolySubmodule p.property
  have hq_sum : q = ∑ α ∈ S, c α • PontryaginDual.toContinuousMap (χOf α) := by
    rw [hq_eq, PontryaginDual.torusSpectrum_def, Finset.sum_map]; rfl
  have hcoeff_lhs : ∑ γ ∈ PontryaginDual.torusSpectrum S,
      ‖PontryaginDual.fourierCoeff (p : C(Fin R → Circle, ℂ)) γ‖ = ∑ α ∈ S, ‖c α‖ := by
    change ∑ γ ∈ PontryaginDual.torusSpectrum S, ‖PontryaginDual.fourierCoeff q γ‖ = _
    rw [PontryaginDual.torusSpectrum_def, Finset.sum_map]; rfl
  have hS_nn : ∀ α ∈ S, ∀ j : Fin R, 0 ≤ α j := fun α hα j ↦ by
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hα
    rw [truncExpVec_apply]; exact primeExpFinsupp_nonneg n j.val
  have htorus : ∀ z : Fin R → Circle,
      ‖∑ α ∈ S, c α * ∏ j : Fin R, (z j : ℂ) ^ (α j)‖ ≤ M := fun z ↦ by
    have hqz : q z = ∑ α ∈ S, c α * ∏ j : Fin R, (z j : ℂ) ^ (α j) := by
      conv_lhs => rw [hq_sum]
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
        PontryaginDual.toContinuousMap_apply, smul_eq_mul, χOf,
        PaperLib.PontryaginDual.piChar_apply, PontryaginDual.zpowHom_apply]
      refine Finset.sum_congr rfl fun α _ ↦ congrArg (c α * ·) ?_
      change Circle.coeHom (∏ j : Fin R, z j ^ α j) = _
      rw [map_prod]; exact Finset.prod_congr rfl fun j _ ↦ Circle.coe_zpow (z j) (α j)
    rw [← hqz]; exact q.norm_coe_le_norm z
  rw [hcoeff_lhs]
  let dyadicLevel (j : Fin R) : ℕ := Nat.log 2 (nthPrime j.val)
  have hdl_bounds : ∀ j : Fin R, 1 ≤ dyadicLevel j ∧ dyadicLevel j ≤ K := fun j ↦
    ⟨(by decide : 1 = Nat.log 2 2).symm ▸ Nat.log_mono_right (two_le_nthPrime j.val),
      Nat.log_mono_right
        (nthPrime_le_iff_lt_primeCounting.mpr (show j.val < Nat.primeCounting ⌊x⌋₊ from j.isLt))⟩
  let levelMultiset (α : Fin R → ℤ) : Multiset ℕ :=
    ∑ j : Fin R, Multiset.replicate (α j).natAbs (dyadicLevel j)
  have hlm_count : ∀ (α : Fin R → ℤ) (u : ℕ),
      (levelMultiset α).count u =
        ∑ j ∈ Finset.univ.filter (fun j : Fin R ↦ dyadicLevel j = u), (α j).natAbs :=
    fun α u ↦ by
      simp only [levelMultiset, Multiset.count_sum', Multiset.count_replicate, Finset.sum_filter]
  let sortedLevels (α : Fin R → ℤ) : List ℕ := (levelMultiset α).sort (· ≤ ·)
  let tupleOf (α : Fin R → ℤ) (i : Fin d) : ℕ :=
    if h : i.val < (sortedLevels α).length then (sortedLevels α)[i.val] else 0
  let topOf (α : Fin R → ℤ) : ℕ :=
    if h : d < (sortedLevels α).length then (sortedLevels α)[d] else 0
  have hα_props : ∀ α ∈ S,
      (∑ j : Fin R, (α j).natAbs = m) ∧
      Monotone (tupleOf α) ∧
      (∀ i : Fin d, 1 ≤ tupleOf α i ∧ tupleOf α i ≤ K) ∧
      (tupleOf α ⟨d - 1, by omega⟩ ≤ topOf α) ∧
      ((∑ i : Fin d, tupleOf α i) + topOf α ≤ K) ∧
      (∀ u : ℕ, (levelMultiset α).count u =
        (Finset.univ.filter fun i : Fin d ↦ tupleOf α i = u).card +
          if topOf α = u then 1 else 0) := by
    intro α hα
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hα
    obtain ⟨hn1, hnx, hΩ⟩ := mem_omegaShell.mp hn
    have hn_eq : prodNthPrimePow (truncExpVec R n) = n :=
      prodNthPrimePow_truncExpVec hn1 (hS_supp n hn)
    have hsum_abs : ∑ j : Fin R, (truncExpVec R n j).natAbs = m := by
      rw [← cardFactors_prodNthPrimePow, hn_eq, hΩ]
    have hsum_wt : ∑ j : Fin R, dyadicLevel j * (truncExpVec R n j).natAbs ≤ K := by
      have hpow_le : 2 ^ (∑ j : Fin R, dyadicLevel j * (truncExpVec R n j).natAbs) ≤ ⌊x⌋₊ := by
        calc 2 ^ (∑ j : Fin R, dyadicLevel j * (truncExpVec R n j).natAbs)
            = ∏ j : Fin R, 2 ^ (dyadicLevel j * (truncExpVec R n j).natAbs) := by
              rw [← Finset.prod_pow_eq_pow_sum]
          _ = ∏ j : Fin R, (2 ^ dyadicLevel j) ^ (truncExpVec R n j).natAbs :=
              Finset.prod_congr rfl fun j _ ↦ pow_mul 2 _ _
          _ ≤ ∏ j : Fin R, nthPrime j.val ^ (truncExpVec R n j).natAbs :=
              Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun j _ ↦
                Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (prime_nthPrime j.val).ne_zero) _
          _ = n := by rw [← prodNthPrimePow_def, hn_eq]
          _ ≤ ⌊x⌋₊ := Nat.le_floor hnx
      have hlt := (Nat.pow_lt_pow_iff_right one_lt_two).mp
        (hpow_le.trans_lt (Nat.lt_pow_succ_log_self one_lt_two ⌊x⌋₊))
      omega
    have hlen : (sortedLevels (truncExpVec R n)).length = m := by
      rw [Multiset.length_sort]; simp only [levelMultiset, Multiset.card_sum,
        Multiset.card_replicate, hsum_abs]
    have hcat : List.ofFn (tupleOf (truncExpVec R n)) ++ [topOf (truncExpVec R n)] =
        sortedLevels (truncExpVec R n) := by
      have h1 := list_ofFn_concat_eq_of_length (sortedLevels (truncExpVec R n))
        (hlen.trans hdm.symm)
      have hfn : List.ofFn (tupleOf (truncExpVec R n)) =
          List.ofFn (fun i : Fin d ↦ (sortedLevels (truncExpVec R n))[i.val]'(by omega)) :=
        List.ext_getElem (by simp) fun k hk1 _ ↦ by
          simp only [List.length_ofFn] at hk1
          simp only [List.getElem_ofFn, tupleOf]
          split_ifs with hlt
          · rfl
          · exact absurd (hk1.trans_le (by omega)) hlt
      have htop : topOf (truncExpVec R n) = (sortedLevels (truncExpVec R n))[d]'(by omega) := by
        dsimp only [topOf]
        split_ifs with hlt
        · rfl
        · exact absurd (by omega) hlt
      rwa [hfn, htop]
    have hpw : (sortedLevels (truncExpVec R n)).Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
    have hmono : Monotone (tupleOf (truncExpVec R n)) := fun i₁ i₂ hi ↦ by
      rcases eq_or_lt_of_le hi with rfl | hlt
      · exact le_rfl
      · have hi₁ : i₁.val < (sortedLevels (truncExpVec R n)).length := by omega
        have hi₂ : i₂.val < (sortedLevels (truncExpVec R n)).length := by omega
        change (if h : i₁.val < (sortedLevels _).length then _ else 0) ≤
          if h : i₂.val < (sortedLevels _).length then _ else 0
        split_ifs
        exact List.pairwise_iff_getElem.mp hpw i₁.val i₂.val hi₁ hi₂ hlt
    have hmem : ∀ i : Fin d, 1 ≤ tupleOf (truncExpVec R n) i ∧ tupleOf (truncExpVec R n) i ≤ K :=
      fun i ↦ by
        have hi : i.val < (sortedLevels (truncExpVec R n)).length := by omega
        have hteq : tupleOf (truncExpVec R n) i = (sortedLevels (truncExpVec R n))[i.val]'hi := by
          dsimp only [tupleOf]; split_ifs; rfl
        rw [hteq]
        have hmem_m : (sortedLevels (truncExpVec R n))[i.val]'hi ∈
            levelMultiset (truncExpVec R n) :=
          (Multiset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem hi)
        change _ ∈ ∑ j ∈ Finset.univ, Multiset.replicate _ (dyadicLevel j) at hmem_m
        have hgen : ∀ (s : Finset (Fin R)) (v : ℕ),
            v ∈ ∑ j ∈ s, Multiset.replicate ((truncExpVec R n j).natAbs) (dyadicLevel j) →
              1 ≤ v ∧ v ≤ K := by
          intro s v hv; induction s using Finset.cons_induction with
          | empty => simp at hv
          | cons j t _ ih =>
            rw [Finset.sum_cons, Multiset.mem_add] at hv
            rcases hv with hm | hm
            · rw [Multiset.eq_of_mem_replicate hm]; exact hdl_bounds j
            · exact ih hm
        exact hgen Finset.univ _ hmem_m
    have hlast_le : tupleOf (truncExpVec R n) ⟨d - 1, by omega⟩ ≤ topOf (truncExpVec R n) := by
      have hi1 : d - 1 < (sortedLevels (truncExpVec R n)).length := by omega
      have hi2 : d < (sortedLevels (truncExpVec R n)).length := by omega
      have h1 : tupleOf (truncExpVec R n) ⟨d - 1, by omega⟩ =
          (sortedLevels (truncExpVec R n))[d - 1]'hi1 := by
        dsimp only [tupleOf]; split_ifs; rfl
      have h2 : topOf (truncExpVec R n) = (sortedLevels (truncExpVec R n))[d]'hi2 := by
        dsimp only [topOf]; split_ifs; rfl
      rw [h1, h2]
      exact List.pairwise_iff_getElem.mp hpw (d - 1) d hi1 hi2 (by omega)
    have hsum_tu : (∑ i : Fin d, tupleOf (truncExpVec R n) i) + topOf (truncExpVec R n) ≤ K := by
      have htot : (∑ i : Fin d, tupleOf (truncExpVec R n) i) + topOf (truncExpVec R n) =
          (sortedLevels (truncExpVec R n)).sum := by
        rw [← hcat, List.sum_append, List.sum_singleton, List.sum_ofFn]
      have hmsum : ((sortedLevels (truncExpVec R n) : Multiset ℕ).sum) =
          (levelMultiset (truncExpVec R n)).sum :=
        congrArg Multiset.sum (Multiset.sort_eq (levelMultiset (truncExpVec R n)) (· ≤ ·))
      have hml_sum : (levelMultiset (truncExpVec R n)).sum =
          ∑ j : Fin R, dyadicLevel j * (truncExpVec R n j).natAbs := by
        dsimp only [levelMultiset]
        have hgen : ∀ s : Finset (Fin R),
            (∑ j ∈ s, Multiset.replicate ((truncExpVec R n j).natAbs) (dyadicLevel j)).sum =
              ∑ j ∈ s, dyadicLevel j * (truncExpVec R n j).natAbs := by
          intro s; induction s using Finset.cons_induction with
          | empty => simp
          | cons j t hj ih =>
            rw [Finset.sum_cons, Multiset.sum_add, ih, Finset.sum_cons, Multiset.sum_replicate,
              smul_eq_mul, mul_comm]
        exact hgen Finset.univ
      rw [htot, ← Multiset.sum_coe, hmsum, hml_sum]
      exact hsum_wt
    have hcnt : ∀ u : ℕ, (levelMultiset (truncExpVec R n)).count u =
        (Finset.univ.filter fun i : Fin d ↦ tupleOf (truncExpVec R n) i = u).card +
          if topOf (truncExpVec R n) = u then 1 else 0 := fun u ↦ by
      have h1 : (levelMultiset (truncExpVec R n)).count u =
          (sortedLevels (truncExpVec R n)).count u := by
        rw [← Multiset.coe_count]
        exact congrArg (Multiset.count u)
          (Multiset.sort_eq (levelMultiset (truncExpVec R n)) (· ≤ ·)).symm
      rw [h1, ← hcat, List.count_append, list_ofFn_count_eq_card_filter, List.count_singleton]
      simp only [beq_iff_eq]
    exact ⟨hsum_abs, hmono, hmem, hlast_le, hsum_tu, hcnt⟩
  set U_box := Fintype.piFinset fun _ : Fin d ↦ Finset.Icc 1 K
  set T : Finset (Fin d → ℕ) :=
    U_box.filter fun s ↦ Monotone s ∧ (∑ i : Fin d, s i) + s ⟨d - 1, by omega⟩ ≤ K
  have hmaps_T : ∀ α ∈ S, tupleOf α ∈ T := fun α hα ↦ by
    obtain ⟨_, hmono, hmem, hlast, hsum, _⟩ := hα_props α hα
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    exact ⟨fun i ↦ Finset.mem_Icc.mpr (hmem i), hmono, (Nat.add_le_add_left hlast _).trans hsum⟩
  have hT_spec : ∀ s ∈ T, (∀ i, 1 ≤ s i ∧ s i ≤ K) ∧ Monotone s ∧
      (∑ i : Fin d, s i) + s ⟨d - 1, by omega⟩ ≤ K := fun s hs ↦ by
    obtain ⟨hpi, hm_s, hsum_s⟩ := Finset.mem_filter.mp hs
    exact ⟨fun i ↦ Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hpi i), hm_s, hsum_s⟩
  let g : ℕ → ℝ := fun u ↦ √(C_P * ((2 : ℝ) ^ u / (u : ℝ)))
  have htuple_bd : ∀ s ∈ T, ∑ α ∈ S.filter (fun α ↦ tupleOf α = s), ‖c α‖ ≤
      2 * (64 * Real.exp 1) ^ m * (∏ i : Fin d, g (s i)) * M := fun s hs ↦
    tuple_slice_bound hd1 hdm hS_nn c hM htorus dyadicLevel hdl_bounds
      (fun _ hu ↦ dyadic_shell_card_le hCP hu) hlm_count
      tupleOf topOf (fun α hα ↦ ⟨(hα_props α hα).1, (hα_props α hα).2.2.2.1,
        (hα_props α hα).2.2.2.2.2⟩) (hT_spec s hs).1 (hT_spec s hs).2.1
  set T_main := T.filter fun s ↦ L / (4 * (m : ℝ)) ≤ (s ⟨0, by omega⟩ : ℝ)
  set T_tail := T.filter fun s ↦ (s ⟨0, by omega⟩ : ℝ) < L / (4 * (m : ℝ))
  have hT_split : ∑ s ∈ T, ∏ i : Fin d, g (s i) =
      ∑ s ∈ T_main, ∏ i : Fin d, g (s i) + ∑ s ∈ T_tail, ∏ i : Fin d, g (s i) := by
    rw [← Finset.sum_filter_add_sum_filter_not T
      (fun s ↦ L / (4 * (m : ℝ)) ≤ (s ⟨0, by omega⟩ : ℝ))]
    congr 1
    refine Finset.sum_congr (Finset.ext fun s ↦ ?_) fun _ _ ↦ rfl
    simp only [T_tail, Finset.mem_filter, not_le]
  have hmain_sum := sum_tuple_main_le hd1 hdm hCP_nn hx_pos hlogx_pos hK_le_L rfl T hT_spec
  have htail_sum := sum_tuple_tail_le hd1 hdm hCP_nn hx_pos hlogx_ge1 hK_le_L rfl
    ((le_max_right 2 _).trans hL_ge) T (Finset.filter_subset _ _) hT_spec
  set sc : ℝ := x ^ (((m : ℝ) - 1) / (2 * (m : ℝ))) / (Real.log x) ^ (((m : ℝ) - 1) / 2)
  calc ∑ α ∈ S, ‖c α‖
      = ∑ s ∈ T, ∑ α ∈ S.filter (fun α ↦ tupleOf α = s), ‖c α‖ :=
        (Finset.sum_fiberwise_of_maps_to hmaps_T _).symm
    _ ≤ ∑ s ∈ T, (2 * (64 * Real.exp 1) ^ m * (∏ i : Fin d, g (s i)) * M) :=
        Finset.sum_le_sum htuple_bd
    _ = 2 * (64 * Real.exp 1) ^ m * M * ∑ s ∈ T, ∏ i : Fin d, g (s i) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ by ring
    _ = 2 * (64 * Real.exp 1) ^ m * M *
          (∑ s ∈ T_main, ∏ i : Fin d, g (s i) + ∑ s ∈ T_tail, ∏ i : Fin d, g (s i)) := by
        rw [hT_split]
    _ ≤ 2 * (64 * Real.exp 1) ^ m * M *
          (√C_P ^ d * (4 * (m : ℝ) * Real.log 2) ^ ((d : ℝ) / 2) * C_geom * sc +
            (2 * √C_P) ^ d * sc) :=
        mul_le_mul_of_nonneg_left (add_le_add hmain_sum htail_sum) (by positivity)
    _ = (C_main + C_tail) * sc * M := by dsimp [C_main, C_tail]; ring

/-- **Balasubramanian–Calado–Queffélec $m$-homogeneous Dirichlet Sidon bounds**
(Balasubramanian–Calado–Queffélec 2006, Theorem 1.3; refined by
Defant–Frerick–Ortega-Cerdà–Ounaïes–Seip, *Ann. of Math.* (2) **174** (2011), 485–497):
for every integer $m \ge 1$, the finite Dirichlet Sidon constant of the $m$-homogeneous
$\Omega$-shell `omegaShell m x` satisfies
$$\mathrm{Sid}_{\mathrm{Dir}}\bigl(N_\Omega(m, x)\bigr) \asymp_m
  \frac{x^{\frac{m - 1}{2 m}}}{(\log x)^{\frac{m - 1}{2}}}$$
for all sufficiently large $x \ge x_0(m)$. -/
theorem homogeneous_sidon_bounds (m : ℕ) (hm : 1 ≤ m) :
    ∃ x₀ c₁ c₂ : ℝ, 3 ≤ x₀ ∧ 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ x : ℝ, x₀ ≤ x →
        c₁ * (x ^ (((m : ℝ) - 1) / (2 * (m : ℝ))) /
            (Real.log x) ^ (((m : ℝ) - 1) / 2)) ≤
          dirichletSidonConstant (omegaShell m x) ∧
        dirichletSidonConstant (omegaShell m x) ≤
          c₂ * (x ^ (((m : ℝ) - 1) / (2 * (m : ℝ))) /
            (Real.log x) ^ (((m : ℝ) - 1) / 2)) := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · refine ⟨3, 1, 1, le_rfl, one_pos, le_rfl, fun x hx ↦ ?_⟩
    have h1 : dirichletSidonConstant (omegaShell 1 x) = 1 :=
      dirichletSidonConstant_omegaShell_one (by linarith)
    simp [h1]
  · obtain ⟨x₁, c₁, hx₁, hc₁, hlo⟩ := homogeneous_sidon_lower_ge_two hm2
    obtain ⟨x₂, c₂, hx₂, hc₂, hhi⟩ := homogeneous_sidon_upper_ge_two hm2
    refine ⟨max x₁ x₂, min c₁ c₂, max c₁ c₂, le_trans hx₁ (le_max_left _ _),
      lt_min hc₁ hc₂, (min_le_left _ _).trans (le_max_left _ _), fun x hx ↦ ?_⟩
    have hx_lo : x₁ ≤ x := (le_max_left _ _).trans hx
    have hx_hi : x₂ ≤ x := (le_max_right _ _).trans hx
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hx_pos : 0 < x := by linarith
    have hsc : 0 ≤ x ^ (((m : ℝ) - 1) / (2 * (m : ℝ))) /
        (Real.log x) ^ (((m : ℝ) - 1) / 2) :=
      div_nonneg (Real.rpow_nonneg hx_pos.le _) (Real.rpow_nonneg hlogx_pos.le _)
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hsc).trans (hlo x hx_lo),
      (hhi x hx_hi).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hsc)⟩

end SteinhausMultiplicative

end

end
