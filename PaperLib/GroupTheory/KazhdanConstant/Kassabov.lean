module

public import PaperLib.GroupTheory.KazhdanConstant.CayleyGap

import PaperLib.GroupTheory.KazhdanConstant.CubeTupleMixing
import PaperLib.GroupTheory.KazhdanConstant.RimHookRatio
import PaperLib.GroupTheory.KazhdanConstant.SingerTorusContraction
import PaperLib.GroupTheory.KazhdanConstant.SpechtCubeEmbedding
import PaperLib.GroupTheory.KazhdanConstant.SymmetricBoundedCover
import PaperLib.GroupTheory.KazhdanConstant.SymmetricLargeDepth
import PaperLib.GroupTheory.KazhdanConstant.UnboundedRankLinear
import PaperLib.GroupTheory.PropertyTau.Basic
import Mathlib.GroupTheory.Perm.Fin
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.RepresentationTheory.Continuous.Invariants
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes

/-!
# Kassabov's Theorem for Symmetric Groups and Bounded-Degree Cayley Expanders

This module proves Kassabov's theorem on uniform bounded-size expanding generating sets of finite
symmetric groups (`Invent. Math.` 170 (2007), 327–354, Theorem 2), together with its consequences
for bounded-degree Cayley Serre multigraph expanders and arbitrary finite types, and base-case and
sharpness witnesses:

1. **Main theorem (`Equiv.Perm.kassabov_exists_expanding_generators`)**: there exist universal
   constants `L : ℕ` and `ε > 0` such that every symmetric group `Equiv.Perm (Fin n)` (`2 ≤ n`)
   admits a generating set `T` with `T.card ≤ L` and
   `ε ≤ Group.kazhdanConstant (Equiv.Perm (Fin n)) T`.
2. **Expander and finite-set transfer corollaries**:
   - `Equiv.Perm.exists_expanding_cayleyMultigraph`: uniform bounded-degree Cayley Serre multigraph
     expanders on `Equiv.Perm (Fin n)` for all `2 ≤ n`.
   - `Equiv.Perm.exists_expanding_generators_of_finite`: uniform bounded-size Kazhdan-expanding
     generating sets on `Equiv.Perm α` for every finite type `α` with `2 ≤ Nat.card α`.
   - `Equiv.Perm.exists_expanding_cayleyMultigraph_of_finite`: uniform bounded-degree Cayley Serre
     multigraph expanders on `Equiv.Perm α` for every finite type `α` with `2 ≤ Nat.card α`.
3. **Base-case and hypothesis-sharpness witnesses**:
   - `Equiv.Perm.isExpander_cayleyMultigraph_fin_two`: `n = 2` witness achieving generation and
     `2`-expansion on `{Equiv.swap 0 1}`.
   - `Equiv.Perm.not_exists_pos_kazhdanConstant_of_lt_two`: sharpness of `2 ≤ n`.
   - `Equiv.Perm.not_exists_pos_isExpander_swap_finRotate`: generating-set sharpness showing that
     `{Equiv.swap 0 1, finRotate n}` fails to form a uniform expander family across `2 ≤ n`.

## Main declarations

* `Equiv.Perm.kassabov_exists_expanding_generators`
* `Equiv.Perm.exists_expanding_cayleyMultigraph`
* `Equiv.Perm.exists_expanding_generators_of_finite`
* `Equiv.Perm.exists_expanding_cayleyMultigraph_of_finite`
* `Equiv.Perm.isExpander_cayleyMultigraph_fin_two`
* `Equiv.Perm.not_exists_pos_kazhdanConstant_of_lt_two`
* `Equiv.Perm.not_exists_pos_isExpander_swap_finRotate`

## References

* Sean Eberhard, Luca Sabatini, *Expanding groups with large diameter*, arXiv:2602.13582 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators InnerProductSpace

namespace Equiv.Perm

open PaperLib.Equiv.Perm (cubeCoordSubgroup cubeTenStepInjProb embeddingPermHom
  norm_le_mul_of_cubeCoordSubgroup_almostInvariant tvDist_cubeTenStepInjProb_le)

/-! ### 1. Base-case and sharpness witnesses -/

section StandardAxioms

/-- Base case `n = 2`: `{Equiv.swap 0 1}` generates `Equiv.Perm (Fin 2)` and makes
`Group.cayleyMultigraph (Equiv.Perm (Fin 2)) {Equiv.swap 0 1}` a `2`-expander. -/
theorem isExpander_cayleyMultigraph_fin_two :
    Subgroup.closure ({Equiv.swap (0 : Fin 2) 1} : Set (Equiv.Perm (Fin 2))) = ⊤ ∧
      (Group.cayleyMultigraph (Equiv.Perm (Fin 2)) {Equiv.swap (0 : Fin 2) 1}).IsExpander 2 := by
  refine ⟨Group.kazhdanConstant_perm_fin_two.2, ?_⟩
  rw [TauCeti.SerreGraph.isExpander_iff, ← Group.cayleySpectralGap_def,
    Group.cayleySpectralGap_perm_fin_two]

/-- Hypothesis-sharpness witness: when `n < 2`, `Equiv.Perm (Fin n)` admits no subset with positive
Kazhdan constant, showing that `2 ≤ n` is indispensable in
`Equiv.Perm.kassabov_exists_expanding_generators`. -/
theorem not_exists_pos_kazhdanConstant_of_lt_two {n : ℕ} (hn : n < 2) :
    ¬ ∃ (ε : ℝ) (T : Finset (Equiv.Perm (Fin n))),
      0 < ε ∧ ε ≤ Group.kazhdanConstant (Equiv.Perm (Fin n)) (T : Set (Equiv.Perm (Fin n))) := by
  rintro ⟨ε, T, hε, hle⟩
  rw [Group.kazhdanConstant_perm_eq_zero_of_lt_two hn] at hle
  linarith

/-- Generating-set sharpness witness: there is no uniform constant `ε > 0` for which the standard
`2`-generator Cayley multigraphs of `Equiv.Perm (Fin n)` on `{Equiv.swap 0 1, finRotate n}` are
`ε`-expanders across all `2 ≤ n`. -/
theorem not_exists_pos_isExpander_swap_finRotate :
    ¬ ∃ ε : ℝ, 0 < ε ∧
      ∀ (n : ℕ) (hn : 2 ≤ n),
        (Group.cayleyMultigraph (Equiv.Perm (Fin n))
          {Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩, finRotate n}).IsExpander ε := by
  rintro ⟨ε, hε, hexp⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (Real.sqrt (2 * Real.pi ^ 2 / ε))
  let n : ℕ := max 2 k
  have hn2 : 2 ≤ n := le_max_left 2 k
  have hnk : k ≤ n := le_max_right 2 k
  have hgt_sqrt : Real.sqrt (2 * Real.pi ^ 2 / ε) < (n : ℝ) :=
    hk.trans_le (by exact_mod_cast hnk)
  have hsq_gt : 2 * Real.pi ^ 2 / ε < (n : ℝ) ^ 2 := by
    calc
      2 * Real.pi ^ 2 / ε = (Real.sqrt (2 * Real.pi ^ 2 / ε)) ^ 2 :=
        (Real.sq_sqrt (by positivity)).symm
      _ < (n : ℝ) ^ 2 := pow_lt_pow_left₀ hgt_sqrt (Real.sqrt_nonneg _) two_ne_zero
  have hn_sq_pos : 0 < (n : ℝ) ^ 2 := by positivity
  have hgap_lt : 2 * Real.pi ^ 2 / (n : ℝ) ^ 2 < ε := by
    rw [div_lt_iff₀ hn_sq_pos]
    have h1 := (div_lt_iff₀ hε).mp hsq_gt
    linarith
  have hgap_ge :
      ε ≤ Group.cayleySpectralGap (Equiv.Perm (Fin n))
        {Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩, finRotate n} := by
    rw [Group.cayleySpectralGap_def, ← TauCeti.SerreGraph.isExpander_iff]
    exact hexp n hn2
  exact (hgap_ge.trans (Group.cayleySpectralGap_perm_swap_finRotate_le hn2)).not_gt hgap_lt

end StandardAxioms

/-! ### 2. Private three-regime cube-power Kazhdan assembly -/

section PrivateThreeRegimes

private theorem apply_mul_apply {G U : Type*} [Group G] [NormedAddCommGroup U]
    [NormedSpace ℂ U] (π : ContRepresentation ℂ G U) (a b : G) (u : U) :
    π (a * b) u = π a (π b u) := by
  rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]

private theorem norm_intCast_complex (z : ℤ) : ‖(z : ℂ)‖ = (z.natAbs : ℝ) := by
  rcases z.natAbs_eq with h | h
  · rw [h, Int.cast_natCast, Complex.norm_natCast, Int.natAbs_natCast]
  · rw [h, Int.cast_neg, Int.cast_natCast, norm_neg, Complex.norm_natCast, Int.natAbs_neg,
      Int.natAbs_natCast]

private theorem nat_le_two_pow (m : ℕ) : m ≤ 2 ^ m := m.lt_two_pow_self.le

private theorem choose_le_pow (n m : ℕ) : n.choose m ≤ n ^ m :=
  (Nat.le_mul_of_pos_left _ (Nat.factorial_pos m)).trans
    (Nat.descFactorial_eq_factorial_mul_choose n m ▸ Nat.descFactorial_le_pow n m)

private theorem add_choose_le_pow_three {x k : ℕ} (hx : x ≤ 3) :
    (x + k).choose k ≤ (k + 3) ^ 3 := by
  rw [← Nat.choose_symm_add]
  exact (choose_le_pow (x + k) x).trans
    ((Nat.pow_le_pow_left (by omega) x).trans (Nat.pow_le_pow_right (by omega) hx))

private theorem choose_sub_one_le_pow_six {k h : ℕ} (hk : 1 ≤ k)
    (hh : h ≤ 6 ∨ k - 1 - h ≤ 5) : (k - 1).choose h ≤ k ^ 6 := by
  by_cases hgt : k - 1 < h
  · simp [Nat.choose_eq_zero_of_lt hgt]
  · have hhelper : ∀ m ≤ 6, (k - 1).choose m ≤ k ^ 6 := fun m hm ↦
      (choose_le_pow (k - 1) m).trans
        ((Nat.pow_le_pow_left (by omega) m).trans (Nat.pow_le_pow_right hk hm))
    rcases hh with h6 | _
    · exact hhelper h h6
    · rw [← Nat.choose_symm (Nat.not_lt.mp hgt)]
      exact hhelper (k - 1 - h) (by omega)

private theorem two_pow_mul_choose_le_choose_of_gap {N k M q u : ℕ}
    (hk : 1 ≤ k) (hM : 1 ≤ M) (hu : k ≤ u) (huM : u + M ≤ N)
    (hq : 2 * q * N ≤ k * M) : 2 ^ q * u.choose k ≤ N.choose k := by
  have hchoose_pow : u.choose k * N ^ k ≤ u ^ k * N.choose k := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos k)
    have h1 : k.factorial * (u.choose k * N ^ k) = u.descFactorial k * N ^ k := by
      rw [← mul_assoc, ← Nat.descFactorial_eq_factorial_mul_choose]
    have h2 : k.factorial * (u ^ k * N.choose k) = u ^ k * N.descFactorial k := by
      calc
        k.factorial * (u ^ k * N.choose k) = u ^ k * (k.factorial * N.choose k) := by ring
        _ = u ^ k * N.descFactorial k := by rw [Nat.descFactorial_eq_factorial_mul_choose]
    rw [h1, h2, Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range,
      show N ^ k = ∏ _j ∈ Finset.range k, N by rw [Finset.prod_const, Finset.card_range],
      show u ^ k = ∏ _j ∈ Finset.range k, u by rw [Finset.prod_const, Finset.card_range],
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod fun j hj ↦ by
      have hj_lt := Finset.mem_range.mp hj
      have hj_u : j ≤ u := by omega
      have hu_N : u ≤ N := by omega
      zify [hj_u, (hj_u.trans hu_N)]
      nlinarith
  let s : ℕ := u / M + 1
  have hs_pos : 1 ≤ s := Nat.le_add_left 1 _
  have hsM : u ≤ s * M := mul_comm M s ▸ (Nat.lt_mul_div_succ u hM).le
  have hqs_le : q * s ≤ k := by
    have h1 : s ≤ N / M + 1 := Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1
    refine Nat.le_of_mul_le_mul_right ?_ hM
    calc
      (q * s) * M ≤ (q * (N / M + 1)) * M := Nat.mul_le_mul_right M (Nat.mul_le_mul_left q h1)
      _ = q * ((N / M) * M) + q * M := by ring
      _ ≤ q * N + q * N := Nat.add_le_add
        (Nat.mul_le_mul_left q (Nat.div_mul_le_self N M)) (Nat.mul_le_mul_left q (by omega))
      _ = 2 * q * N := by ring
      _ ≤ k * M := hq
  have hstep_two : 2 * u ^ s ≤ N ^ s := by
    have hbinom : u ^ s + s * u ^ (s - 1) * M ≤ (u + M) ^ s := by
      rw [add_pow]
      have hsub : ({s - 1, s} : Finset ℕ) ⊆ Finset.range (s + 1) := fun idx hidx ↦ by
        rcases Finset.mem_insert.mp hidx with rfl | hidx'
        · exact Finset.mem_range.mpr (by omega)
        · rw [Finset.mem_singleton.mp hidx']
          exact Finset.mem_range.mpr (by omega)
      have hpair := Finset.sum_le_sum_of_subset (f := fun m ↦ u ^ m * M ^ (s - m) * s.choose m) hsub
      rw [Finset.sum_pair (by omega : s - 1 ≠ s)] at hpair
      have hsub_ss : s - (s - 1) = 1 := by omega
      have hch1 : s.choose (s - 1) = s := by
        rw [← Nat.choose_symm (by omega : s - 1 ≤ s), hsub_ss, Nat.choose_one_right]
      rw [hsub_ss, pow_one, hch1, Nat.sub_self, pow_zero, mul_one,
        Nat.choose_self, mul_one] at hpair
      linarith [hpair]
    have hpow_split : u ^ (s - 1) * u = u ^ s := by
      conv_rhs => rw [← Nat.sub_add_cancel hs_pos, pow_succ]
    have h2u : 2 * u ^ s ≤ u ^ s + s * u ^ (s - 1) * M := by
      calc
        2 * u ^ s = u ^ s + u ^ (s - 1) * u := by
          rw [hpow_split]
          ring
        _ ≤ u ^ s + u ^ (s - 1) * (s * M) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hsM) _
        _ = u ^ s + s * u ^ (s - 1) * M := by ring
    exact h2u.trans (hbinom.trans (Nat.pow_le_pow_left huM s))
  have hpow_q : 2 ^ q * u ^ k ≤ N ^ k := by
    have hk_split : k = s * q + (k - s * q) := mul_comm q s ▸ (Nat.add_sub_of_le hqs_le).symm
    rw [hk_split, pow_add u, pow_add N, pow_mul u s q, pow_mul N s q, ← mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hstep_two q)
      (Nat.pow_le_pow_left (by omega) (k - s * q))
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (by omega : 0 < N) : 0 < N ^ k)
  calc
    2 ^ q * u.choose k * N ^ k = 2 ^ q * (u.choose k * N ^ k) := by ring
    _ ≤ 2 ^ q * (u ^ k * N.choose k) := Nat.mul_le_mul_left _ hchoose_pow
    _ = (2 ^ q * u ^ k) * N.choose k := by ring
    _ ≤ N ^ k * N.choose k := Nat.mul_le_mul_right _ hpow_q
    _ = N.choose k * N ^ k := by ring

private theorem four_pow_mul_choose_le_choose {N k u : ℕ} (hu : k ≤ u) (h4u : 4 * u ≤ N) :
    4 ^ k * u.choose k ≤ N.choose k := by
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos k)
  have hlhs : k.factorial * (4 ^ k * u.choose k) = 4 ^ k * u.descFactorial k := by
    calc
      k.factorial * (4 ^ k * u.choose k) = 4 ^ k * (k.factorial * u.choose k) := by ring
      _ = 4 ^ k * u.descFactorial k := by rw [Nat.descFactorial_eq_factorial_mul_choose]
  rw [hlhs, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_eq_prod_range,
    show (4 : ℕ) ^ k = ∏ _j ∈ Finset.range k, 4 by rw [Finset.prod_const, Finset.card_range],
    ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod fun j hj ↦ by
    have hj_lt := Finset.mem_range.mp hj
    omega

private theorem factorial_eq_prod_range_add_one (n : ℕ) :
    n.factorial = ∏ idx ∈ Finset.range n, (idx + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.factorial_succ, Finset.prod_range_succ, ← ih, mul_comm]

private theorem four_mul_rimHook_binom_le_choose {N k D q a b τ_b w : ℕ}
    (hk : 240 ≤ k) (hkN : 128 * k ≤ N) (hD_ge : 2 * k ≤ D) (hDN : D ≤ N)
    (hq_pow : 4 * N * (k + 3) ^ 3 * k ^ 6 ≤ 2 ^ q)
    (hq_prod : 2 * q * N ≤ k * (D - k))
    (h2k_pow : 4 * N * (k + 3) ^ 3 ≤ 2 ^ (k - 235))
    (hab_le : a ≤ b) (hw_pos : 1 ≤ w) (hhw : (b - a) + w = k)
    (ha_le : a ≤ N - D) (hτb_le : τ_b ≤ N - D)
    (hrect_a : (a + 1) * (τ_b + w) ≤ N) (hrect_b : (b + 1) * (τ_b + 1) ≤ N) :
    4 * N * (k - 1).choose (b - a) * (τ_b + k).choose k * (a + k).choose k ≤ N.choose k := by
  have h2k_choose : (k - 1).choose (b - a) ≤ 2 ^ k :=
    (Nat.choose_le_two_pow (k - 1) (b - a)).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hsmall_pow : 4 * N * (k + 3) ^ 3 ≤ 2 ^ k :=
    h2k_pow.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h22 : (2 : ℕ) ^ k * 2 ^ k = 4 ^ k := (mul_pow 2 2 k).symm
  by_cases ha3 : a ≤ 3
  · have ha_ch : (a + k).choose k ≤ (k + 3) ^ 3 := add_choose_le_pow_three ha3
    by_cases h6 : b - a ≤ 6
    · have hm_ch : (k - 1).choose (b - a) ≤ k ^ 6 :=
        choose_sub_one_le_pow_six (by omega) (Or.inl h6)
      have hgap := two_pow_mul_choose_le_choose_of_gap (u := τ_b + k) (M := D - k)
        (by omega) (by omega) (by omega) (by omega) hq_prod
      calc
        4 * N * (k - 1).choose (b - a) * (τ_b + k).choose k * (a + k).choose k ≤
            4 * N * k ^ 6 * (τ_b + k).choose k * (k + 3) ^ 3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm_ch)) ha_ch
        _ = (4 * N * (k + 3) ^ 3 * k ^ 6) * (τ_b + k).choose k := by ring
        _ ≤ 2 ^ q * (τ_b + k).choose k := Nat.mul_le_mul_right _ hq_pow
        _ ≤ N.choose k := hgap
    · have h8 : 8 * (τ_b + 1) ≤ N :=
        (Nat.mul_le_mul_right (τ_b + 1) (by omega : 8 ≤ b + 1)).trans hrect_b
      have h4ch := four_pow_mul_choose_le_choose (N := N) (k := k) (u := τ_b + k)
        (by omega) (by omega)
      calc
        4 * N * (k - 1).choose (b - a) * (τ_b + k).choose k * (a + k).choose k ≤
            4 * N * 2 ^ k * (τ_b + k).choose k * (k + 3) ^ 3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2k_choose)) ha_ch
        _ = (4 * N * (k + 3) ^ 3) * 2 ^ k * (τ_b + k).choose k := by ring
        _ ≤ 2 ^ k * 2 ^ k * (τ_b + k).choose k :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsmall_pow)
        _ = 4 ^ k * (τ_b + k).choose k := by rw [h22]
        _ ≤ N.choose k := h4ch
  · by_cases hτ3 : τ_b ≤ 3
    · have hτ_ch : (τ_b + k).choose k ≤ (k + 3) ^ 3 := add_choose_le_pow_three hτ3
      by_cases hw6 : w ≤ 6
      · have hm_ch : (k - 1).choose (b - a) ≤ k ^ 6 :=
          choose_sub_one_le_pow_six (by omega) (Or.inr (by omega))
        have hgap := two_pow_mul_choose_le_choose_of_gap (u := a + k) (M := D - k)
          (by omega) (by omega) (by omega) (by omega) hq_prod
        calc
          4 * N * (k - 1).choose (b - a) * (τ_b + k).choose k * (a + k).choose k ≤
               4 * N * k ^ 6 * (k + 3) ^ 3 * (a + k).choose k :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hm_ch) hτ_ch)
          _ = (4 * N * (k + 3) ^ 3 * k ^ 6) * (a + k).choose k := by ring
          _ ≤ 2 ^ q * (a + k).choose k := Nat.mul_le_mul_right _ hq_pow
          _ ≤ N.choose k := hgap
      · have h7 : 7 * (a + 1) ≤ N :=
          (by ring : 7 * (a + 1) = (a + 1) * 7).trans_le
            ((Nat.mul_le_mul_left _ (by omega : 7 ≤ τ_b + w)).trans hrect_a)
        have h4ch := four_pow_mul_choose_le_choose (N := N) (k := k) (u := a + k)
          (by omega) (by omega)
        calc
          4 * N * (k - 1).choose (b - a) * (τ_b + k).choose k * (a + k).choose k ≤
              4 * N * 2 ^ k * (k + 3) ^ 3 * (a + k).choose k :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ h2k_choose) hτ_ch)
          _ = (4 * N * (k + 3) ^ 3) * 2 ^ k * (a + k).choose k := by ring
          _ ≤ 2 ^ k * 2 ^ k * (a + k).choose k :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsmall_pow)
          _ = 4 ^ k * (a + k).choose k := by rw [h22]
          _ ≤ N.choose k := h4ch
    · have ha4 : 4 ≤ a := by omega
      have hτ4 : 4 ≤ τ_b := by omega
      have hrect_ab : (a + 1) * (τ_b + 1) ≤ N :=
        (Nat.mul_le_mul_right (τ_b + 1) (Nat.add_le_add_right hab_le 1)).trans hrect_b
      have hprod_le : a * τ_b ≤ N := by nlinarith
      have hsum_le : 5 * (a + τ_b) ≤ N + 15 := by
        have hnn : 0 ≤ (a - 4) * (τ_b - 4) := Nat.zero_le _
        zify [ha4, hτ4] at hnn hrect_ab ⊢
        nlinarith
      set C16 : ℕ := 16 ^ 39
      have hC16_def : C16 = (2 ^ 4) ^ 39 := rfl
      have hpair_prod :
          4 ^ (k - 39) * ((τ_b + k).choose k * (a + k).choose k) ≤ C16 * N.choose k := by
        have hchoose_asc : ∀ x : ℕ, k ≤ x →
            k.factorial * x.choose k = ∏ j ∈ Finset.range k, (x - k + (j + 1)) := fun x _ ↦ by
          rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range,
            ← Finset.prod_range_reflect (fun j ↦ x - j) k]
          exact Finset.prod_congr rfl fun j hj ↦ by
            have hlt := Finset.mem_range.mp hj
            omega
        refine Nat.le_of_mul_le_mul_left ?_
          (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos k))
        have hlhs : (k.factorial * k.factorial) *
            (4 ^ (k - 39) * ((τ_b + k).choose k * (a + k).choose k)) =
            4 ^ (k - 39) *
              ((k.factorial * (τ_b + k).choose k) * (k.factorial * (a + k).choose k)) := by
          generalize (4 : ℕ) ^ (k - 39) = p4
          ring
        have hrhs : (k.factorial * k.factorial) * (C16 * N.choose k) =
            C16 * ((∏ j ∈ Finset.range k, (j + 1)) * (k.factorial * N.choose k)) := by
          have hr1 : (k.factorial * k.factorial) * (C16 * N.choose k) =
              C16 * (k.factorial * (k.factorial * N.choose k)) := by
            generalize C16 = c
            ring
          rw [hr1, ← factorial_eq_prod_range_add_one k]
        rw [hlhs, hrhs, hchoose_asc (τ_b + k) (by omega), hchoose_asc (a + k) (by omega),
          hchoose_asc N (by omega), Nat.add_sub_cancel, Nat.add_sub_cancel,
          ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        have hpart : Finset.range k = Finset.range 39 ∪ Finset.Ico 39 k := by
          ext _
          simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
          omega
        have hdisj := (Finset.disjoint_left (s := Finset.range 39) (t := Finset.Ico 39 k)).mpr
          fun _ hj₁ hj₂ ↦ by
            rw [Finset.mem_range] at hj₁
            rw [Finset.mem_Ico] at hj₂
            omega
        rw [hpart, Finset.prod_union hdisj, Finset.prod_union hdisj,
          show (4 : ℕ) ^ (k - 39) = ∏ _j ∈ Finset.Ico 39 k, 4 by
            rw [Finset.prod_const, Nat.card_Ico],
          show C16 = ∏ _j ∈ Finset.range 39, 16 by
            rw [Finset.prod_const, Finset.card_range]]
        have hhead : (∏ j ∈ Finset.range 39, ((τ_b + (j + 1)) * (a + (j + 1)))) ≤
            (∏ _j ∈ Finset.range 39, 16) *
              (∏ j ∈ Finset.range 39, ((j + 1) * (N - k + (j + 1)))) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_le_prod fun j hj ↦ ?_
          have hj_lt := Finset.mem_range.mp hj
          set m := j + 1
          have hm1 : 1 ≤ m := by omega
          have hm39 : m ≤ 39 := by omega
          have hexp_lhs : (τ_b + m) * (a + m) = a * τ_b + m * (a + τ_b) + m * m := by ring
          have hm_sum : m * (a + τ_b) ≤ 8 * N + 120 := by
            have h40 : m * (a + τ_b) ≤ 40 * (a + τ_b) := Nat.mul_le_mul_right _ (by omega)
            omega
          have hm_sq : m * m ≤ 1521 := Nat.mul_le_mul hm39 hm39
          have hrhs_ge : N - k + m ≤ m * (N - k + m) := Nat.le_mul_of_pos_left _ hm1
          have hsub_add : (N - k) + k = N := Nat.sub_add_cancel (by omega)
          linarith
        have htail : (∏ _j ∈ Finset.Ico 39 k, 4) *
            (∏ j ∈ Finset.Ico 39 k, ((τ_b + (j + 1)) * (a + (j + 1)))) ≤
            ∏ j ∈ Finset.Ico 39 k, ((j + 1) * (N - k + (j + 1))) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_le_prod fun j hj ↦ ?_
          obtain ⟨hj_ge, hj_lt⟩ := Finset.mem_Ico.mp hj
          set m := j + 1
          have hm40 : 40 ≤ m := by omega
          have hmk : m ≤ k := by omega
          refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < 5)
          have hlhs5 : 5 * (4 * ((τ_b + m) * (a + m))) =
              20 * (a * τ_b) + 4 * (m * (5 * (a + τ_b))) + 20 * (m * m) := by ring
          have hb_prod : 20 * (a * τ_b) ≤ 20 * N := Nat.mul_le_mul_left 20 hprod_le
          have hb_sum : 4 * (m * (5 * (a + τ_b))) ≤ 4 * (m * N) + 60 * m := by
            have h1 := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left m hsum_le)
            linarith [show 4 * (m * (N + 15)) = 4 * (m * N) + 60 * m by ring]
          have hb_sq : 15 * (m * m) ≤ 15 * (m * k) :=
            Nat.mul_le_mul_left 15 (Nat.mul_le_mul_left m hmk)
          have hb_40N : 40 * N ≤ m * N := Nat.mul_le_mul_right N hm40
          have hb_kN : 128 * (m * k) ≤ m * N := by
            simpa [mul_comm, mul_left_comm, mul_assoc] using Nat.mul_le_mul_left m hkN
          have hb_m240 : 240 * m ≤ m * k := by
            simpa [mul_comm] using Nat.mul_le_mul_left m hk
          have hrhs5 : 5 * (m * (N - k + m)) + 5 * (m * k) = 5 * (m * N) + 5 * (m * m) := by
            have hsub_add : (N - k) + k = N := Nat.sub_add_cancel (by omega)
            calc
              5 * (m * (N - k + m)) + 5 * (m * k) = 5 * (m * ((N - k + k) + m)) := by ring
              _ = 5 * (m * N) + 5 * (m * m) := by
                rw [hsub_add]
                ring
          linarith
        have hmul_ht := Nat.mul_le_mul hhead htail
        generalize (∏ _j ∈ Finset.Ico 39 k, 4) = P4 at hmul_ht ⊢
        generalize (∏ _j ∈ Finset.range 39, 16) = P16 at hmul_ht ⊢
        calc
          P4 * ((∏ j ∈ Finset.range 39, ((τ_b + (j + 1)) * (a + (j + 1)))) *
                (∏ j ∈ Finset.Ico 39 k, ((τ_b + (j + 1)) * (a + (j + 1))))) =
            (∏ j ∈ Finset.range 39, ((τ_b + (j + 1)) * (a + (j + 1)))) *
              (P4 * (∏ j ∈ Finset.Ico 39 k, ((τ_b + (j + 1)) * (a + (j + 1))))) := by ring
          _ ≤ (P16 * (∏ j ∈ Finset.range 39, ((j + 1) * (N - k + (j + 1))))) *
              (∏ j ∈ Finset.Ico 39 k, ((j + 1) * (N - k + (j + 1)))) := hmul_ht
          _ = _ := by ring
      refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < 4 ^ (k - 39))
      have hfactor_4N : 4 * N * 2 ^ k * C16 ≤ 4 ^ (k - 39) := by
        have h4N_le : 4 * N ≤ 4 * N * (k + 3) ^ 3 := Nat.le_mul_of_pos_right _ (by positivity)
        have hpow_196 : 4 * N * 2 ^ 39 * C16 ≤ 2 ^ (k - 39) := by
          rw [hC16_def]
          have hexp : 2 ^ (k - 235) * (2 ^ 39 * (2 ^ 4) ^ 39) ≤ 2 ^ (k - 39) := by
            rw [← pow_mul 2 4 39, ← pow_add 2 39 (4 * 39), ← pow_add 2 (k - 235)]
            exact Nat.pow_le_pow_right (by omega) (by omega)
          calc
            4 * N * 2 ^ 39 * (2 ^ 4) ^ 39 ≤ 2 ^ (k - 235) * (2 ^ 39 * (2 ^ 4) ^ 39) := by
              rw [mul_assoc (4 * N)]
              exact Nat.mul_le_mul_right _ (h4N_le.trans h2k_pow)
            _ ≤ 2 ^ (k - 39) := hexp
        have hk_eq : k = 39 + (k - 39) := by omega
        have hsplit_2k : 4 * N * 2 ^ k * C16 = (4 * N * 2 ^ 39 * C16) * 2 ^ (k - 39) := by
          conv_lhs => rw [hk_eq, pow_add]
          generalize (2 : ℕ) ^ 39 = p39
          generalize (2 : ℕ) ^ (k - 39) = pk
          generalize C16 = c
          ring
        calc
          4 * N * 2 ^ k * C16 = (4 * N * 2 ^ 39 * C16) * 2 ^ (k - 39) := hsplit_2k
          _ ≤ 2 ^ (k - 39) * 2 ^ (k - 39) := Nat.mul_le_mul_right _ hpow_196
          _ = 4 ^ (k - 39) := (mul_pow 2 2 (k - 39)).symm
      have hmul_main := Nat.mul_le_mul (Nat.mul_le_mul_left (4 * N) h2k_choose) hpair_prod
      have hmul_end := Nat.mul_le_mul_right (N.choose k) hfactor_4N
      generalize (4 : ℕ) ^ (k - 39) = Q4 at hmul_main hmul_end ⊢
      generalize (2 : ℕ) ^ k = Q2 at hmul_main hmul_end ⊢
      generalize C16 = c at hmul_main hmul_end ⊢
      calc
        Q4 * (4 * N * (k - 1).choose (b - a) * (τ_b + k).choose k * (a + k).choose k) =
          (4 * N * (k - 1).choose (b - a)) *
            (Q4 * ((τ_b + k).choose k * (a + k).choose k)) := by ring
        _ ≤ (4 * N * Q2) * (c * N.choose k) := hmul_main
        _ = (4 * N * Q2 * c) * N.choose k := by ring
        _ ≤ Q4 * N.choose k := hmul_end

private theorem four_mul_natAbs_spechtChar_le_of_isCycle {N k D q : ℕ}
    (hk : 240 ≤ k) (hkN : 128 * k ≤ N) (hD_ge : 2 * k ≤ D) (hDN : D ≤ N)
    (hq_pow : 4 * N * (k + 3) ^ 3 * k ^ 6 ≤ 2 ^ q)
    (hq_prod : 2 * q * N ≤ k * (D - k))
    (h2k_pow : 4 * N * (k + 3) ^ 3 ≤ 2 ^ (k - 235))
    {μ : N.Partition}
    (hrow : (YoungDiagram.ofPartition μ).rowLen 0 ≤ N - D)
    (hcol : (YoungDiagram.ofPartition μ).colLen 0 ≤ N - D)
    {g : Equiv.Perm (Fin N)} (hg_cyc : g.IsCycle) (hg_supp : g.supportFinset.card = k) :
    4 * (TauCeti.spechtChar μ g).natAbs ≤ TauCeti.standardCount (YoungDiagram.ofPartition μ) :=
  PaperLib.Equiv.Perm.natAbs_spechtChar_mul_le_of_isCycle hrow hcol hg_cyc hg_supp
    (fun _ _ _ _ hab hw hkw ha hτb hra hrb ↦
      four_mul_rimHook_binom_le_choose hk hkN hD_ge hDN hq_pow hq_prod h2k_pow
        hab hw hkw ha hτb hra hrb)

private theorem exists_expanding_generators_cube_power {r' : ℕ} (hr' : 100 ≤ r') :
    ∃ T : Finset (Equiv.Perm (Fin (2 ^ (72 * r')))),
      T.card ≤ 634 ∧
      ((√2 / 48) * Group.elementaryThreeKazhdanBound 3 33 / 120) / Real.sqrt 634 ≤
        Group.kazhdanConstant (Equiv.Perm (Fin (2 ^ (72 * r'))))
          (T : Set (Equiv.Perm (Fin (2 ^ (72 * r'))))) := by
  classical
  let r : ℕ := 4 * r'
  set N : ℕ := 2 ^ (72 * r') with hN_def
  have hN_ge8 : 8 ≤ N :=
    calc (8 : ℕ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (72 * r') := Nat.pow_le_pow_right (by omega) (by omega)
  let Ω₀ := Fin 3 × Fin r → ZMod 2
  let Ω := Fin 6 → Ω₀
  have hcard_Ω₀ : Fintype.card Ω₀ = 2 ^ (12 * r') := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    refine congrArg (2 ^ ·) ?_
    dsimp only [r]
    omega
  have hcard_Ω : Fintype.card Ω = N := by
    rw [Fintype.card_fun, hcard_Ω₀, Fintype.card_fin, ← pow_mul, hN_def]
    exact congrArg (2 ^ ·) (by omega)
  let e_Ω : Ω ≃ Fin N := Fintype.equivOfCardEq (by rw [hcard_Ω, Fintype.card_fin])
  let φ_Ω : Equiv.Perm Ω ≃* Equiv.Perm (Fin N) :=
    { e_Ω.permCongr with
      map_mul' σ τ := by
        ext x
        simp [Equiv.Perm.mul_def] }
  obtain ⟨hcube_even, hcube_gen⟩ := exists_cube_asl_generators (r := r) (by omega)
  choose S_cube hScube_card hScube_kaz using hcube_gen
  let T_cube_Ω : Finset (Equiv.Perm Ω) :=
    Finset.univ.biUnion fun c : Fin 6 ↦ (S_cube c).image Subtype.val
  let T_cube : Finset (Equiv.Perm (Fin N)) := T_cube_Ω.map φ_Ω.toEquiv.toEmbedding
  have hTcube_card : T_cube.card ≤ 474 := by
    rw [Finset.card_map]
    refine Finset.card_biUnion_le.trans ?_
    calc
      (∑ c : Fin 6, ((S_cube c).image Subtype.val).card) ≤ ∑ _c : Fin 6, 79 :=
        Finset.sum_le_sum fun c _ ↦ Finset.card_image_le.trans (hScube_card c)
      _ = 474 := by norm_num
  let g_swap : Equiv.Perm (Fin N) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  let k : ℕ := 2 ^ (24 * r' - 3) + 1
  have hk_ge240 : 240 ≤ k := by
    have h256 : 256 ≤ 2 ^ (24 * r' - 3) :=
      calc (256 : ℕ) = 2 ^ 8 := by norm_num
        _ ≤ 2 ^ (24 * r' - 3) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hk_le_pow : k ≤ 2 ^ (24 * r' - 2) := by
    dsimp only [k]
    have h1 : 1 ≤ 2 ^ (24 * r' - 3) := Nat.one_le_two_pow
    rw [show 24 * r' - 2 = (24 * r' - 3) + 1 by omega, pow_succ, mul_two]
    omega
  have h128k_N : 128 * k ≤ N := by
    calc
      128 * k ≤ 2 ^ 7 * 2 ^ (24 * r' - 2) := Nat.mul_le_mul_left 128 hk_le_pow
      _ = 2 ^ (24 * r' + 5) := (pow_add 2 7 (24 * r' - 2)).symm.trans (congrArg (2 ^ ·) (by omega))
      _ ≤ 2 ^ (72 * r') := Nat.pow_le_pow_right (by omega) (by omega)
  let x₀ : Fin k ↪ Ω := (Fin.castLEEmb (by omega : k ≤ N)).trans e_Ω.symm.toEmbedding
  let cycOfEmb (y : Fin k ↪ Ω) : Equiv.Perm Ω := (finRotate k).viaFintypeEmbedding y
  let g_cyc : Equiv.Perm (Fin N) := φ_Ω (cycOfEmb x₀)
  obtain ⟨T_mid, hTmid_card, hTmid_disp⟩ := exists_intermediate_regime_generators hr'
  let T : Finset (Equiv.Perm (Fin N)) := T_cube ∪ ({g_swap, g_cyc} ∪ T_mid)
  have hT_card : T.card ≤ 634 := by
    have hpair : ({g_swap, g_cyc} : Finset (Equiv.Perm (Fin N))).card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by simp)
    exact (Finset.card_union_le _ _).trans ((Nat.add_le_add hTcube_card
      ((Finset.card_union_le _ _).trans (Nat.add_le_add hpair hTmid_card))).trans (by norm_num))
  have hT_ne : T.Nonempty := ⟨g_swap, Finset.mem_union_right _
    (Finset.mem_union_left _ (Finset.mem_insert_self _ _))⟩
  let ε_ASL : ℝ := (√2 / 48) * Group.elementaryThreeKazhdanBound 3 33
  let ε_pt : ℝ := ε_ASL / 120
  have hε_ASL_pos : 0 < ε_ASL :=
    mul_pos (by positivity) (Group.elementaryThreeKazhdanBound_pos 3 33)
  have hε_pt_pos : 0 < ε_pt := div_pos hε_ASL_pos (by norm_num)
  refine ⟨T, hT_card, ?_⟩
  have hkaz_step := kazhdanConstant_ge_of_irreducible_specht (by omega : 2 ≤ N) hT_ne hε_pt_pos
    fun U _ _ _ _ π hπ hirr μ hμ_ne hchar hdim u hu1 ↦ by
      let D : ℕ := N - max ((YoungDiagram.ofPartition μ).rowLen 0)
        ((YoungDiagram.ofPartition μ).colLen 0)
      have hrow_N : (YoungDiagram.ofPartition μ).rowLen 0 ≤ N := by
        simpa [YoungDiagram.card_ofPartition μ] using
          PaperLib.YoungDiagram.mul_rowLen_le_card (YoungDiagram.ofPartition μ) 0
      have hcol_N : (YoungDiagram.ofPartition μ).colLen 0 ≤ N := by
        have h := PaperLib.YoungDiagram.mul_rowLen_le_card (YoungDiagram.ofPartition μ.conjugate) 0
        simpa [YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose,
          YoungDiagram.card_ofPartition μ.conjugate] using h
      have hrow_pos : 1 ≤ (YoungDiagram.ofPartition μ).rowLen 0 := by
        by_contra h0
        have hlen0 : (YoungDiagram.ofPartition μ).rowLen 0 = 0 := by omega
        have hemp : (YoungDiagram.ofPartition μ).cells = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun ⟨i, l⟩ hm ↦ by
            have hlt := (YoungDiagram.ofPartition μ).mem_iff_lt_rowLen.mp
              (((YoungDiagram.ofPartition μ).mem_cells _).mp hm)
            have hle := (YoungDiagram.ofPartition μ).rowLen_anti 0 i (Nat.zero_le i)
            omega
        have hc := YoungDiagram.card_ofPartition μ
        change (YoungDiagram.ofPartition μ).cells.card = N at hc
        rw [hemp, Finset.card_empty] at hc
        omega
      have hD_lt_N : D < N := by
        dsimp only [D]
        omega
      by_cases hD0 : D = 0
      · have hmax_N : max ((YoungDiagram.ofPartition μ).rowLen 0)
            ((YoungDiagram.ofPartition μ).colLen 0) = N := by
          dsimp only [D] at hD0
          omega
        rcases max_choice ((YoungDiagram.ofPartition μ).rowLen 0)
            ((YoungDiagram.ofPartition μ).colLen 0) with hm | hm
        · exfalso
          rw [hm] at hmax_N
          have hcells_eq : (YoungDiagram.ofPartition μ).cells =
              (Finset.range N).image (fun l ↦ (0, l)) := by
            refine (Finset.eq_of_subset_of_card_le (fun l hl ↦ ?_) ?_).symm
            · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hl
              rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, hmax_N]
              exact Finset.mem_range.mp hc
            · change (YoungDiagram.ofPartition μ).card ≤ _
              rw [YoungDiagram.card_ofPartition μ,
                Finset.card_image_of_injective _ (fun a b h ↦ by injection h), Finset.card_range]
          have hind_cells : (YoungDiagram.ofPartition (Nat.Partition.indiscrete N)).cells =
              (Finset.range N).image (fun l ↦ (0, l)) := by
            refine (Finset.eq_of_subset_of_card_le (fun l hl ↦ ?_) ?_).symm
            · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hl
              rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
                YoungDiagram.rowLen_ofPartition, Nat.Partition.indiscrete_parts (by omega)]
              simpa using Finset.mem_range.mp hc
            · change (YoungDiagram.ofPartition (Nat.Partition.indiscrete N)).card ≤ _
              rw [YoungDiagram.card_ofPartition,
                Finset.card_image_of_injective _ (fun a b h ↦ by injection h), Finset.card_range]
          exact hμ_ne (YoungDiagram.ofPartition_injective
            (YoungDiagram.ext_iff.mpr (hcells_eq.trans hind_cells.symm)))
        · rw [hm] at hmax_N
          have hswap_neg : Equiv.Perm.sign g_swap = -1 :=
            Equiv.Perm.sign_swap (fun h ↦ Nat.zero_ne_one (congrArg Fin.val h))
          have hnorm2 := norm_sub_eq_two_of_colLen_eq_of_sign_neg (by omega) π hchar hdim
            hmax_N hswap_neg u
          rw [hu1, mul_one] at hnorm2
          have hε_le2 : ε_pt ≤ 2 := by
            dsimp only [ε_pt, ε_ASL]
            rw [Group.elementaryThreeKazhdanBound_def]
            have hsqrt : √2 ≤ 2 := by
              rw [Real.sqrt_le_iff]
              norm_num
            have h1 : (√2 / 48) * (√2 / (2 * (max 33 1 : ℕ) * (8 * (3 : ℝ) ^ 2 + 2 * 3 + 2))) /
                120 ≤ (2 / 48) * (2 / 1) / 120 := by
              refine div_le_div_of_nonneg_right ?_ (by norm_num)
              refine mul_le_mul (by linarith) ?_ (by positivity) (by norm_num)
              exact div_le_div₀ (by norm_num) hsqrt (by norm_num) (by norm_num)
            linarith
          exact ⟨g_swap, Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_insert_self _ _)), hε_le2.trans_eq hnorm2.symm⟩
      · have hD1 : 1 ≤ D := Nat.pos_of_ne_zero hD0
        by_cases hD_reg0 : D ≤ 2 ^ (24 * r' - 3)
        · have hex_emb_Fin : ∃ Φ : U →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin D ↪ Fin N),
              (∀ g : Equiv.Perm (Fin N), Equiv.Perm.sign g = 1 → ∀ x : U,
                Φ (π g x) = ContRepresentation.ofPerm (embeddingPermHom (Fin D) (Fin N)) g (Φ x)) ∧
              (∀ x : U, Φ x ∈
                (ContRepresentation.ofPerm (embeddingPermHom (Fin D) (Fin N))).invariantsᗮ) := by
            rcases le_total ((YoungDiagram.ofPartition μ).rowLen 0)
                ((YoungDiagram.ofPartition μ).colLen 0) with hle | hle
            · have hcol_eq : (YoungDiagram.ofPartition μ).colLen 0 = N - D := by
                have hm := max_eq_right hle
                dsimp only [D]
                omega
              exact exists_specht_alternating_isometry_embeddingPerm hD1 hD_lt_N π hπ hirr
                hchar hcol_eq
            · have hrow_eq : (YoungDiagram.ofPartition μ).rowLen 0 = N - D := by
                have hm := max_eq_left hle
                dsimp only [D]
                omega
              obtain ⟨Φ, hΦ_eqv, hΦ_orth⟩ :=
                exists_specht_isometry_embeddingPerm hD_lt_N π hπ hirr hμ_ne hchar hrow_eq
              exact ⟨Φ, fun g _ x ↦ hΦ_eqv g x, hΦ_orth⟩
          obtain ⟨Φ, hΦ_eqv, hΦ_orth⟩ := hex_emb_Fin
          let e_emb : (Fin D ↪ Ω) ≃ (Fin D ↪ Fin N) := Equiv.embeddingCongr (Equiv.refl _) e_Ω
          let Iso_E : EuclideanSpace ℂ (Fin D ↪ Fin N) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin D ↪ Ω) :=
            { toLinearMap :=
                { toFun w := WithLp.toLp 2 fun x ↦ w (e_emb x)
                  map_add' w₁ w₂ := by
                    ext x
                    rfl
                  map_smul' c w := by
                    ext x
                    rfl }
              norm_map' w := by
                rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
                exact congrArg Real.sqrt (Equiv.sum_comp e_emb fun y ↦ ‖w y‖ ^ 2) }
          let Ψ : U →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin D ↪ Ω) := Iso_E.comp Φ
          have hIso_eqv (g : Equiv.Perm Ω) (w : EuclideanSpace ℂ (Fin D ↪ Fin N)) :
              Iso_E (ContRepresentation.ofPerm (embeddingPermHom (Fin D) (Fin N)) (φ_Ω g) w) =
                ContRepresentation.ofPerm (embeddingPermHom (Fin D) Ω) g (Iso_E w) := by
            ext x
            have hl : (Iso_E (ContRepresentation.ofPerm (embeddingPermHom (Fin D) (Fin N))
                (φ_Ω g) w)) x =
                (ContRepresentation.ofPerm (embeddingPermHom (Fin D) (Fin N)) (φ_Ω g) w)
                  (e_emb x) := rfl
            rw [hl, ContRepresentation.ofPerm_apply_apply, ContRepresentation.ofPerm_apply_apply,
              ← map_inv, ← map_inv, ← map_inv]
            refine congrArg (fun y ↦ w y) (Function.Embedding.ext fun i ↦ ?_)
            change e_Ω.permCongr g⁻¹ (e_Ω (x i)) = e_Ω (g⁻¹ (x i))
            rw [Equiv.permCongr_apply, e_Ω.symm_apply_apply]
          have hΨ_orth : Ψ u ∈
              (ContRepresentation.ofPerm (embeddingPermHom (Fin D) Ω)).invariantsᗮ := by
            rw [Submodule.mem_orthogonal]
            intro z hz
            let z' : EuclideanSpace ℂ (Fin D ↪ Fin N) :=
              WithLp.toLp 2 fun y ↦ z (e_emb.symm y)
            have hIso_z' : Iso_E z' = z := by
              ext x
              change z (e_emb.symm (e_emb x)) = z x
              rw [e_emb.symm_apply_apply]
            have hz'_inv : z' ∈
                (ContRepresentation.ofPerm (embeddingPermHom (Fin D) (Fin N))).invariants :=
              fun σ ↦ Iso_E.injective (by
                have hg : φ_Ω (φ_Ω.symm σ) = σ := φ_Ω.apply_symm_apply σ
                rw [← hg, hIso_eqv (φ_Ω.symm σ) z', hIso_z', hz (φ_Ω.symm σ)])
            have h0 := (Submodule.mem_orthogonal _ _).mp (hΦ_orth u) z' hz'_inv
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h0 ⊢
            rw [← Equiv.sum_comp e_emb] at h0
            convert h0 using 2 with x
            change (Ψ u).ofLp x * star (z.ofLp x) =
              (Φ u).ofLp (e_emb x) * star (z.ofLp (e_emb.symm (e_emb x)))
            rw [e_emb.symm_apply_apply]
            rfl
          have h20D2 : 20 * D ^ 2 ≤ Fintype.card Ω₀ ^ 4 := by
            rw [hcard_Ω₀]
            calc
              20 * D ^ 2 ≤ 32 * (2 ^ (24 * r' - 3)) ^ 2 :=
                Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left hD_reg0 2)
              _ = 2 ^ 5 * 2 ^ ((24 * r' - 3) * 2) := by
                rw [← pow_mul]
                norm_num
              _ = 2 ^ (48 * r' - 1) :=
                (pow_add 2 5 ((24 * r' - 3) * 2)).symm.trans (congrArg (2 ^ ·) (by omega))
              _ ≤ (2 ^ (12 * r')) ^ 4 := by
                rw [← pow_mul]
                exact Nat.pow_le_pow_right (by omega) (by omega)
          have hex_sub : ∃ (c : Fin 6) (g : Equiv.Perm Ω),
              g ∈ cubeCoordSubgroup (aslSubgroup r) c ∧
              (1 / 26 : ℝ) ≤ ‖π (φ_Ω g) u - u‖ := by
            by_contra! hall
            have hcontr := norm_le_mul_of_cubeCoordSubgroup_almostInvariant
              (aslSubgroup_trans r) h20D2 hΨ_orth (δ := 1 / 26) fun g hg ↦ by
                obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hg
                have hg_even : Equiv.Perm.sign (φ_Ω g) = 1 := by
                  change Equiv.Perm.sign (e_Ω.permCongr g) = 1
                  rw [Equiv.Perm.sign_permCongr]
                  exact hcube_even c g hc
                have heq_d : ‖ContRepresentation.ofPerm (embeddingPermHom (Fin D) Ω) g (Ψ u) -
                    Ψ u‖ = ‖π (φ_Ω g) u - u‖ := by
                  change ‖ContRepresentation.ofPerm (embeddingPermHom (Fin D) Ω) g (Iso_E (Φ u)) -
                    Iso_E (Φ u)‖ = _
                  rw [← hIso_eqv g (Φ u), ← hΦ_eqv (φ_Ω g) hg_even u, ← map_sub, Iso_E.norm_map,
                    ← map_sub, Φ.norm_map]
                rw [heq_d, Ψ.norm_map, hu1, mul_one]
                linarith [hall c g hc]
            rw [Ψ.norm_map, hu1] at hcontr
            norm_num at hcontr
          obtain ⟨c, g, hg_mem, hg_disp⟩ := hex_sub
          let π_Ω : ContRepresentation ℂ (Equiv.Perm Ω) U := π.restrict φ_Ω.toMonoidHom
          have hπ_Ω_unit : π_Ω.IsUnitary :=
            (ContRepresentation.isUnitary_iff_norm_map _).mpr fun σ x ↦ hπ.norm_map (φ_Ω σ) x
          obtain ⟨s, hs_mem, hs_disp⟩ := exists_mem_finset_disp_of_subgroup_disp hε_ASL_pos
            (hScube_kaz c) π_Ω hπ_Ω_unit hg_mem hg_disp
          have hs_T : φ_Ω s.val ∈ T := Finset.mem_union_left _
            (Finset.mem_map.mpr ⟨s.val, Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c,
              Finset.mem_image_of_mem Subtype.val hs_mem⟩, rfl⟩)
          refine ⟨φ_Ω s.val, hs_T, ?_⟩
          have hle_pt : ε_pt ≤ ε_ASL * ((1 / 26 : ℝ) / 2) := by
            dsimp only [ε_pt]
            linarith
          exact hle_pt.trans hs_disp
        · by_cases hD_reg1 : D ≤ 2 ^ (60 * r')
          · obtain ⟨g, hg_mem, hg_disp⟩ := hTmid_disp U π hπ hirr μ hchar hdim
              (Nat.lt_of_not_ge hD_reg0) hD_reg1 u hu1
            refine ⟨g, Finset.mem_union_right _ (Finset.mem_union_right _ hg_mem), ?_⟩
            have hle_mid : ε_pt ≤ Group.elementaryThreeKazhdanBound 3 33 / 480 := by
              dsimp only [ε_pt, ε_ASL]
              have hsqrt : √2 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
              have hb_pos := (Group.elementaryThreeKazhdanBound_pos 3 33).le
              have hm : (√2 / 48) * Group.elementaryThreeKazhdanBound 3 33 ≤
                  (2 / 48) * Group.elementaryThreeKazhdanBound 3 33 :=
                mul_le_mul_of_nonneg_right (by linarith) hb_pos
              linarith
            exact hle_mid.trans hg_disp
          · have hD_gt60 : 2 ^ (60 * r') < D := Nat.lt_of_not_ge hD_reg1
            have hrow_D : (YoungDiagram.ofPartition μ).rowLen 0 ≤ N - D := by
              have hle := le_max_left ((YoungDiagram.ofPartition μ).rowLen 0)
                ((YoungDiagram.ofPartition μ).colLen 0)
              dsimp only [D]
              omega
            have hcol_D : (YoungDiagram.ofPartition μ).colLen 0 ≤ N - D := by
              have hle := le_max_right ((YoungDiagram.ofPartition μ).rowLen 0)
                ((YoungDiagram.ofPartition μ).colLen 0)
              dsimp only [D]
              omega
            have hg_cyc_type : g_cyc.IsCycle ∧ g_cyc.supportFinset.card = k := by
              refine Equiv.Perm.cycleType_eq_singleton_iff.mp ?_
              change (e_Ω.permCongr ((finRotate k).viaFintypeEmbedding x₀)).cycleType = {k}
              rw [Equiv.Perm.cycleType_permCongr, Equiv.Perm.viaFintypeEmbedding,
                Equiv.Perm.cycleType_extendDomain, cycleType_finRotate_of_le (by omega)]
            have hk3_pow : k + 3 ≤ 2 ^ (24 * r') := by
              dsimp only [k]
              have h4 : 4 ≤ 2 ^ (24 * r' - 3) :=
                calc (4 : ℕ) = 2 ^ 2 := by norm_num
                  _ ≤ 2 ^ (24 * r' - 3) := Nat.pow_le_pow_right (by omega) (by omega)
              have hsp : 2 ^ (24 * r') = 2 ^ (24 * r' - 3) * 8 := by
                conv_lhs => rw [show 24 * r' = (24 * r' - 3) + 3 by omega, pow_add]
                norm_num
              omega
            have hq_pow : 4 * N * (k + 3) ^ 3 * k ^ 6 ≤ 2 ^ (400 * r') := by
              have hk_le3 : k ≤ 2 ^ (24 * r') := (Nat.le_add_right k 3).trans hk3_pow
              have h4N : 4 * N = 2 ^ 2 * 2 ^ (72 * r') := hN_def ▸ rfl
              calc
                4 * N * (k + 3) ^ 3 * k ^ 6 ≤
                    2 ^ 2 * 2 ^ (72 * r') * (2 ^ (24 * r')) ^ 3 * (2 ^ (24 * r')) ^ 6 :=
                  Nat.mul_le_mul (Nat.mul_le_mul h4N.le
                    (Nat.pow_le_pow_left hk3_pow 3)) (Nat.pow_le_pow_left hk_le3 6)
                _ = 2 ^ (288 * r' + 2) := by
                  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
                  exact congrArg (2 ^ ·) (by omega)
                _ ≤ 2 ^ (400 * r') := Nat.pow_le_pow_right (by omega) (by omega)
            have hq_prod : 2 * (400 * r') * N ≤ k * (D - k) := by
              have hDk : 2 ^ (60 * r' - 1) ≤ D - k := by
                have hk_half : k ≤ 2 ^ (60 * r' - 1) :=
                  hk_le_pow.trans (Nat.pow_le_pow_right (by omega) (by omega))
                have hsplit60 : 2 ^ (60 * r') = 2 ^ (60 * r' - 1) + 2 ^ (60 * r' - 1) := by
                  conv_lhs => rw [show 60 * r' = (60 * r' - 1) + 1 by omega, pow_succ, mul_two]
                omega
              calc
                2 * (400 * r') * N ≤ (2 ^ 10 * 2 ^ r') * 2 ^ (72 * r') := by
                  rw [← hN_def]
                  exact Nat.mul_le_mul_right N ((by omega : 2 * (400 * r') ≤ 1024 * r').trans
                    (Nat.mul_le_mul_left 1024 (nat_le_two_pow r')))
                _ = 2 ^ (73 * r' + 10) := by
                  rw [← pow_add, ← pow_add]
                  exact congrArg (2 ^ ·) (by omega)
                _ ≤ 2 ^ (84 * r' - 4) := Nat.pow_le_pow_right (by omega) (by omega)
                _ = 2 ^ (24 * r' - 3) * 2 ^ (60 * r' - 1) := by
                  rw [← pow_add]
                  exact congrArg (2 ^ ·) (by omega)
                _ ≤ k * (D - k) := Nat.mul_le_mul (by
                    dsimp only [k]
                    omega) hDk
            have h2k_pow : 4 * N * (k + 3) ^ 3 ≤ 2 ^ (k - 235) := by
              have h144 : 144 * r' + 236 ≤ 2 ^ (24 * r' - 3) := by
                calc
                  144 * r' + 236 ≤ 512 * r' := by omega
                  _ ≤ 2 ^ 9 * 2 ^ r' := Nat.mul_le_mul_left 512 (nat_le_two_pow r')
                  _ = 2 ^ (r' + 9) := (pow_add 2 9 r').symm.trans (congrArg (2 ^ ·) (by omega))
                  _ ≤ 2 ^ (24 * r' - 3) := Nat.pow_le_pow_right (by omega) (by omega)
              have h4N : 4 * N = 2 ^ 2 * 2 ^ (72 * r') := hN_def ▸ rfl
              calc
                4 * N * (k + 3) ^ 3 ≤ 2 ^ 2 * 2 ^ (72 * r') * (2 ^ (24 * r')) ^ 3 :=
                  Nat.mul_le_mul h4N.le (Nat.pow_le_pow_left hk3_pow 3)
                _ = 2 ^ (144 * r' + 2) := by
                  rw [← pow_mul, ← pow_add, ← pow_add]
                  exact congrArg (2 ^ ·) (by omega)
                _ ≤ 2 ^ (k - 235) := Nat.pow_le_pow_right (by omega) (by
                    dsimp only [k]
                    omega)
            have h2k_D : 2 * k ≤ D := by
              calc
                2 * k ≤ 2 * 2 ^ (24 * r' - 2) := Nat.mul_le_mul_left 2 hk_le_pow
                _ = 2 ^ (24 * r' - 1) := by
                  rw [show 24 * r' - 1 = (24 * r' - 2) + 1 by omega, pow_succ, mul_comm]
                _ ≤ 2 ^ (60 * r') := Nat.pow_le_pow_right (by omega) (by omega)
                _ ≤ D := hD_gt60.le
            have hchar_cyc := four_mul_natAbs_spechtChar_le_of_isCycle hk_ge240 h128k_N
              h2k_D hD_lt_N.le hq_pow hq_prod h2k_pow hrow_D hcol_D hg_cyc_type.1 hg_cyc_type.2
            let π_Ω : ContRepresentation ℂ (Equiv.Perm Ω) U := π.restrict φ_Ω.toMonoidHom
            have hπ_Ω_unit : π_Ω.IsUnitary :=
              (ContRepresentation.isUnitary_iff_norm_map _).mpr fun σ x ↦ hπ.norm_map (φ_Ω σ) x
            have hirr_Ω : ∀ W : Submodule ℂ U, (∀ g, ∀ w ∈ W, π_Ω g w ∈ W) → W = ⊥ ∨ W = ⊤ :=
              fun W hW ↦ hirr W fun g w hw ↦ by
                simpa [π_Ω] using hW (φ_Ω.symm g) w hw
            have hschur := ContRepresentation.schur_conj_sum_eq_trace_smul π_Ω hirr_Ω (cycOfEmb x₀)
            let avg_unif : U := ((Fintype.card (Fin k ↪ Ω) : ℂ)⁻¹) •
              ∑ y : Fin k ↪ Ω, π_Ω (cycOfEmb y) u
            have havg_unif_eq : avg_unif =
                ((Fintype.card (Equiv.Perm Ω) : ℂ)⁻¹) •
                  ∑ w : Equiv.Perm Ω, π_Ω (w * cycOfEmb x₀ * w⁻¹) u := by
              have hconj_w (w : Equiv.Perm Ω) :
                  π_Ω (w * cycOfEmb x₀ * w⁻¹) u =
                    π_Ω (cycOfEmb (embeddingPermHom (Fin k) Ω w x₀)) u := by
                rw [conj_viaFintypeEmbedding]
              simp_rw [hconj_w]
              let Stab := {h : Equiv.Perm Ω //
                h ∈ Finset.univ.filter fun w : Equiv.Perm Ω ↦ embeddingPermHom (Fin k) Ω w x₀ = x₀}
              have hfib_card (y : Fin k ↪ Ω) :
                  (Finset.univ.filter fun w : Equiv.Perm Ω ↦
                    embeddingPermHom (Fin k) Ω w x₀ = y).card = Fintype.card Stab := by
                obtain ⟨w_y, hw_y⟩ := exists_perm_embedding_eq x₀ y
                let eqv_coset : Stab ≃
                    {w : Equiv.Perm Ω // w ∈ Finset.univ.filter fun w ↦
                      embeddingPermHom (Fin k) Ω w x₀ = y} :=
                  { toFun := fun ⟨h, hh⟩ ↦ ⟨w_y * h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                      rw [map_mul, Equiv.Perm.mul_apply, (Finset.mem_filter.mp hh).2, hw_y]⟩⟩
                    invFun := fun ⟨w, hw⟩ ↦ ⟨w_y⁻¹ * w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                      rw [map_mul, Equiv.Perm.mul_apply, (Finset.mem_filter.mp hw).2, ← hw_y,
                        ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one,
                        Equiv.Perm.one_apply]⟩⟩
                    left_inv := fun ⟨h, _⟩ ↦ Subtype.ext (inv_mul_cancel_left w_y h)
                    right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (mul_inv_cancel_left w_y w) }
                rw [← Fintype.card_coe]
                exact (Fintype.card_congr eqv_coset).symm
              have htot_card : Fintype.card (Equiv.Perm Ω) =
                  Fintype.card (Fin k ↪ Ω) * Fintype.card Stab := by
                have hpart := Finset.card_eq_sum_card_fiberwise
                  (f := fun w : Equiv.Perm Ω ↦ embeddingPermHom (Fin k) Ω w x₀)
                  (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
                simp_rw [Finset.card_univ, hfib_card] at hpart
                rw [hpart, Finset.sum_const, Finset.card_univ, smul_eq_mul]
              have hsum_fib := (Finset.sum_fiberwise_of_maps_to
                (g := fun w : Equiv.Perm Ω ↦ embeddingPermHom (Fin k) Ω w x₀)
                (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
                (fun w ↦ π_Ω (cycOfEmb (embeddingPermHom (Fin k) Ω w x₀)) u)).symm
              have hper_y (y : Fin k ↪ Ω) :
                  (∑ w ∈ Finset.univ.filter
                    (fun w : Equiv.Perm Ω ↦ embeddingPermHom (Fin k) Ω w x₀ = y),
                    π_Ω (cycOfEmb (embeddingPermHom (Fin k) Ω w x₀)) u) =
                  (Fintype.card Stab : ℂ) • π_Ω (cycOfEmb y) u := by
                have hc : ∀ w ∈ Finset.univ.filter
                    (fun w : Equiv.Perm Ω ↦ embeddingPermHom (Fin k) Ω w x₀ = y),
                    π_Ω (cycOfEmb (embeddingPermHom (Fin k) Ω w x₀)) u = π_Ω (cycOfEmb y) u :=
                  fun w hw ↦ by rw [(Finset.mem_filter.mp hw).2]
                rw [Finset.sum_congr rfl hc, Finset.sum_const, hfib_card y,
                  ← Nat.cast_smul_eq_nsmul ℂ]
              rw [hsum_fib, Finset.sum_congr rfl fun y _ ↦ hper_y y, ← Finset.smul_sum,
                smul_smul, htot_card, Nat.cast_mul]
              have hStab_ne : (Fintype.card Stab : ℂ) ≠ 0 := by
                have hpos : 0 < Fintype.card Stab :=
                  Fintype.card_pos_iff.mpr ⟨⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
                exact Nat.cast_ne_zero.mpr hpos.ne'
              dsimp only [avg_unif]
              congr 1
              field_simp [hStab_ne]
            have hnorm_unif : ‖avg_unif‖ ≤ 1 / 4 := by
              have hlin := LinearMap.congr_fun hschur u
              simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.id_apply] at hlin
              change (∑ w : Equiv.Perm Ω, π_Ω (w * cycOfEmb x₀ * w⁻¹) u) = _ at hlin
              rw [havg_unif_eq, hlin, smul_smul]
              have hcard_ne : (Fintype.card (Equiv.Perm Ω) : ℂ) ≠ 0 :=
                Nat.cast_ne_zero.mpr Fintype.card_ne_zero
              have hcanc : (Fintype.card (Equiv.Perm Ω) : ℂ)⁻¹ *
                  (((Fintype.card (Equiv.Perm Ω) : ℂ) *
                    LinearMap.trace ℂ U (π_Ω (cycOfEmb x₀)).toLinearMap) /
                    (Module.finrank ℂ U : ℂ)) =
                  LinearMap.trace ℂ U (π_Ω (cycOfEmb x₀)).toLinearMap /
                    (Module.finrank ℂ U : ℂ) := by
                field_simp [hcard_ne]
              rw [hcanc, norm_smul, hu1, mul_one, norm_div]
              have htr : LinearMap.trace ℂ U (π_Ω (cycOfEmb x₀)).toLinearMap =
                  (TauCeti.spechtChar μ g_cyc : ℂ) := hchar g_cyc
              rw [htr, hdim, norm_intCast_complex, Complex.norm_natCast]
              have hpos_d : (0 : ℝ) < (TauCeti.standardCount (YoungDiagram.ofPartition μ) : ℝ) := by
                rw [← hdim]
                exact Nat.cast_pos.mpr Module.finrank_pos
              rw [div_le_iff₀ hpos_d]
              have hcast : 4 * ((TauCeti.spechtChar μ g_cyc).natAbs : ℝ) ≤
                  (TauCeti.standardCount (YoungDiagram.ofPartition μ) : ℝ) := by
                exact_mod_cast hchar_cyc
              linarith
            let L10 : List (Fin 6) := [0, 1, 2, 3, 4, 5, 0, 1, 2, 3]
            let SubWalk := ∀ s : Fin L10.length, cubeCoordSubgroup (aslSubgroup r) (L10.get s)
            let γOf (w : SubWalk) : Equiv.Perm Ω := (List.ofFn fun s ↦ (w s).val).reverse.prod
            let avg_walk : U := ((Fintype.card SubWalk : ℂ)⁻¹) •
              ∑ w : SubWalk, π_Ω (γOf w * cycOfEmb x₀ * (γOf w)⁻¹) u
            have havg_walk_eq : avg_walk =
                ∑ y : Fin k ↪ Ω,
                  (cubeTenStepInjProb (aslSubgroup r) x₀ y : ℂ) • π_Ω (cycOfEmb y) u := by
              have hconj_w (w : SubWalk) : π_Ω (γOf w * cycOfEmb x₀ * (γOf w)⁻¹) u =
                  π_Ω (cycOfEmb (embeddingPermHom (Fin k) Ω (γOf w) x₀)) u := by
                rw [conj_viaFintypeEmbedding]
              dsimp only [avg_walk]
              simp_rw [hconj_w]
              rw [← Finset.sum_fiberwise_of_maps_to
                (g := fun w : SubWalk ↦ embeddingPermHom (Fin k) Ω (γOf w) x₀)
                (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _),
                Finset.smul_sum]
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              have hc : ∀ w ∈ Finset.univ.filter
                  (fun w : SubWalk ↦ embeddingPermHom (Fin k) Ω (γOf w) x₀ = y),
                  π_Ω (cycOfEmb (embeddingPermHom (Fin k) Ω (γOf w) x₀)) u = π_Ω (cycOfEmb y) u :=
                fun w hw ↦ by rw [(Finset.mem_filter.mp hw).2]
              rw [Finset.sum_congr rfl hc, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
              congr 1
              have hncard : (Finset.univ.filter
                  (fun w : SubWalk ↦ embeddingPermHom (Fin k) Ω (γOf w) x₀ = y)).card =
                  {w : SubWalk | embeddingPermHom (Fin k) Ω (γOf w) x₀ = y}.ncard := by
                rw [← Set.ncard_coe_finset]
                congr 1
                ext w
                simp
              have hprob_eq : cubeTenStepInjProb (aslSubgroup r) x₀ y =
                  ({w : SubWalk | embeddingPermHom (Fin k) Ω (γOf w) x₀ = y}.ncard : ℝ) /
                    (Nat.card SubWalk : ℝ) := rfl
              rw [hprob_eq, hncard, Nat.card_eq_fintype_card]
              push_cast
              ring
            have htv := tvDist_cubeTenStepInjProb_le (aslSubgroup_trans r) x₀
            have h16k2 : 16 * (k : ℝ) ^ 2 ≤ (Fintype.card Ω₀ : ℝ) ^ 4 := by
              have hnat : 16 * k ^ 2 ≤ Fintype.card Ω₀ ^ 4 := by
                rw [hcard_Ω₀]
                calc
                  16 * k ^ 2 ≤ 2 ^ 4 * (2 ^ (24 * r' - 2)) ^ 2 :=
                    Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hk_le_pow 2)
                  _ = 2 ^ (48 * r') := by
                    rw [← pow_mul, ← pow_add]
                    exact congrArg (2 ^ ·) (by omega)
                  _ = (2 ^ (12 * r')) ^ 4 := by
                    rw [← pow_mul]
                    exact congrArg (2 ^ ·) (by omega)
              exact_mod_cast hnat
            have hdiff_walk_unif : ‖avg_walk - avg_unif‖ ≤ 1 / 4 := by
              have hunif_sum : avg_unif = ∑ y : Fin k ↪ Ω,
                  ((1 / (Fintype.card (Fin k ↪ Ω) : ℝ) : ℝ) : ℂ) • π_Ω (cycOfEmb y) u := by
                dsimp only [avg_unif]
                rw [Finset.smul_sum]
                refine Finset.sum_congr rfl fun y _ ↦ ?_
                push_cast
                rw [one_div]
              rw [havg_walk_eq, hunif_sum, ← Finset.sum_sub_distrib]
              have htri : ‖∑ y : Fin k ↪ Ω,
                  ((cubeTenStepInjProb (aslSubgroup r) x₀ y : ℂ) • π_Ω (cycOfEmb y) u -
                    ((1 / (Fintype.card (Fin k ↪ Ω) : ℝ) : ℝ) : ℂ) • π_Ω (cycOfEmb y) u)‖ ≤
                  ∑ y : Fin k ↪ Ω, |cubeTenStepInjProb (aslSubgroup r) x₀ y -
                    1 / (Fintype.card (Fin k ↪ Ω) : ℝ)| := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
                rw [← sub_smul, norm_smul, hπ_Ω_unit.norm_map, hu1, mul_one, ← Complex.ofReal_sub,
                  Complex.norm_real, Real.norm_eq_abs]
              have htv4 : (∑ y : Fin k ↪ Ω, |cubeTenStepInjProb (aslSubgroup r) x₀ y -
                  1 / (Fintype.card (Fin k ↪ Ω) : ℝ)|) ≤ 1 / 4 := by
                have hpos_K4 : (0 : ℝ) < (Fintype.card Ω₀ : ℝ) ^ 4 := by positivity
                have hdiv_le : 2 * (k : ℝ) ^ 2 / (Fintype.card Ω₀ : ℝ) ^ 4 ≤ 1 / 8 := by
                  rw [div_le_div_iff₀ hpos_K4 (by norm_num)]
                  linarith
                linarith
              exact htri.trans htv4
            have hnorm_walk : ‖avg_walk‖ ≤ 1 / 2 := by
              have h1 := norm_add_le (avg_walk - avg_unif) avg_unif
              rw [sub_add_cancel] at h1
              linarith
            have hex_w : ∃ w : SubWalk,
                (1 / 2 : ℝ) ≤ ‖π_Ω (γOf w * cycOfEmb x₀ * (γOf w)⁻¹) u - u‖ := by
              by_contra! hall
              have hSW_ne : (Finset.univ : Finset SubWalk).Nonempty :=
                ⟨fun _ ↦ 1, Finset.mem_univ _⟩
              have hSW_pos : (0 : ℝ) < (Fintype.card SubWalk : ℝ) :=
                Nat.cast_pos.mpr Fintype.card_pos
              have hu_id : avg_walk - u = ((Fintype.card SubWalk : ℂ)⁻¹) •
                  ∑ w : SubWalk, (π_Ω (γOf w * cycOfEmb x₀ * (γOf w)⁻¹) u - u) := by
                dsimp only [avg_walk]
                rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, smul_sub,
                  ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
                  inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]
              have hlt_half : ‖avg_walk - u‖ < 1 / 2 := by
                rw [hu_id, norm_smul, norm_inv, Complex.norm_natCast]
                have hsum_lt : ‖∑ w : SubWalk,
                    (π_Ω (γOf w * cycOfEmb x₀ * (γOf w)⁻¹) u - u)‖ <
                    (Fintype.card SubWalk : ℝ) * (1 / 2) := by
                  refine (norm_sum_le _ _).trans_lt ?_
                  calc
                    (∑ w : SubWalk, ‖π_Ω (γOf w * cycOfEmb x₀ * (γOf w)⁻¹) u - u‖) <
                        ∑ _w : SubWalk, (1 / 2 : ℝ) :=
                      Finset.sum_lt_sum_of_nonempty hSW_ne fun w _ ↦ hall w
                    _ = (Fintype.card SubWalk : ℝ) * (1 / 2) := by
                      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                calc
                  (Fintype.card SubWalk : ℝ)⁻¹ *
                      ‖∑ w : SubWalk, (π_Ω (γOf w * cycOfEmb x₀ * (γOf w)⁻¹) u - u)‖ <
                      (Fintype.card SubWalk : ℝ)⁻¹ * ((Fintype.card SubWalk : ℝ) * (1 / 2)) :=
                    mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hSW_pos)
                  _ = 1 / 2 := inv_mul_cancel_left₀ hSW_pos.ne' _
              have hrev := norm_sub_le avg_walk u
              have hge : 1 ≤ ‖avg_walk‖ + ‖avg_walk - u‖ := by
                have h2 := norm_add_le avg_walk (u - avg_walk)
                rw [add_sub_cancel, hu1, norm_sub_rev] at h2
                exact h2
              linarith
            obtain ⟨w, hw_disp⟩ := hex_w
            have hconj_tri : ‖π_Ω (γOf w * cycOfEmb x₀ * (γOf w)⁻¹) u - u‖ ≤
                2 * ‖π_Ω (γOf w) u - u‖ + ‖π_Ω (cycOfEmb x₀) u - u‖ := by
              have h1 : ‖π_Ω (γOf w * cycOfEmb x₀ * (γOf w)⁻¹) u - u‖ =
                  ‖π_Ω (cycOfEmb x₀) (π_Ω (γOf w)⁻¹ u) - π_Ω (γOf w)⁻¹ u‖ := by
                have heq : π_Ω (γOf w)⁻¹ (π_Ω (γOf w * cycOfEmb x₀ * (γOf w)⁻¹) u - u) =
                    π_Ω (cycOfEmb x₀) (π_Ω (γOf w)⁻¹ u) - π_Ω (γOf w)⁻¹ u := by
                  rw [map_sub, ← apply_mul_apply, ← mul_assoc, ← mul_assoc, inv_mul_cancel,
                    one_mul, apply_mul_apply]
                rw [← hπ_Ω_unit.norm_map (γOf w)⁻¹, heq]
              have hinv_norm : ‖π_Ω (γOf w)⁻¹ u - u‖ = ‖π_Ω (γOf w) u - u‖ := by
                have heq : π_Ω (γOf w) (π_Ω (γOf w)⁻¹ u - u) = u - π_Ω (γOf w) u := by
                  rw [map_sub, ← apply_mul_apply, mul_inv_cancel, map_one,
                    one_apply_eq_self]
                rw [← hπ_Ω_unit.norm_map (γOf w), heq, norm_sub_rev]
              rw [h1]
              have hsplit : π_Ω (cycOfEmb x₀) (π_Ω (γOf w)⁻¹ u) - π_Ω (γOf w)⁻¹ u =
                  π_Ω (cycOfEmb x₀) (π_Ω (γOf w)⁻¹ u - u) +
                    ((π_Ω (cycOfEmb x₀) u - u) + (u - π_Ω (γOf w)⁻¹ u)) := by
                rw [map_sub]
                abel
              rw [hsplit]
              have ha := norm_add_le (π_Ω (cycOfEmb x₀) (π_Ω (γOf w)⁻¹ u - u))
                ((π_Ω (cycOfEmb x₀) u - u) + (u - π_Ω (γOf w)⁻¹ u))
              have hb := norm_add_le (π_Ω (cycOfEmb x₀) u - u) (u - π_Ω (γOf w)⁻¹ u)
              rw [hπ_Ω_unit.norm_map (cycOfEmb x₀), hinv_norm] at ha
              rw [norm_sub_rev u, hinv_norm] at hb
              linarith
            by_cases hcyc_big : (1 / 6 : ℝ) ≤ ‖π_Ω (cycOfEmb x₀) u - u‖
            · refine ⟨g_cyc, Finset.mem_union_right _ (Finset.mem_union_left _
                (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))), ?_⟩
              have hle_cyc : ε_pt ≤ 1 / 6 := by
                dsimp only [ε_pt, ε_ASL]
                rw [Group.elementaryThreeKazhdanBound_def]
                have hsqrt : √2 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
                have h1 : (√2 / 48) * (√2 / (2 * (max 33 1 : ℕ) * (8 * (3 : ℝ) ^ 2 + 2 * 3 + 2))) /
                    120 ≤ (2 / 48) * (2 / 1) / 120 := by
                  refine div_le_div_of_nonneg_right ?_ (by norm_num)
                  refine mul_le_mul (by linarith) ?_ (by positivity) (by norm_num)
                  exact div_le_div₀ (by norm_num) hsqrt (by norm_num) (by norm_num)
                linarith
              exact hle_cyc.trans hcyc_big
            · have hγ_big : (1 / 6 : ℝ) ≤ ‖π_Ω (γOf w) u - u‖ := by linarith
              have hlist_tri : ∀ l : List (Equiv.Perm Ω),
                  ‖π_Ω l.prod u - u‖ ≤ (l.map fun g ↦ ‖π_Ω g u - u‖).sum := fun l ↦ by
                induction l with
                | nil => simp
                | cons a t ih =>
                  rw [List.prod_cons, List.map_cons, List.sum_cons]
                  have hsp : π_Ω (a * t.prod) u - u = π_Ω a (π_Ω t.prod u - u) + (π_Ω a u - u) := by
                    rw [apply_mul_apply, map_sub]
                    abel
                  rw [hsp, add_comm]
                  refine (norm_add_le _ _).trans ?_
                  rw [hπ_Ω_unit.norm_map]
                  linarith
              have hsum10 : (1 / 6 : ℝ) ≤ ∑ s : Fin L10.length, ‖π_Ω (w s).val u - u‖ := by
                have ht := hγ_big.trans (hlist_tri (List.ofFn fun s ↦ (w s).val).reverse)
                rwa [List.map_reverse, List.sum_reverse, List.map_ofFn, List.sum_ofFn] at ht
              have hex_s : ∃ s : Fin L10.length, (1 / 60 : ℝ) ≤ ‖π_Ω (w s).val u - u‖ := by
                by_contra! hall_s
                have hlen10 : L10.length = 10 := rfl
                have hs_ne : (Finset.univ : Finset (Fin L10.length)).Nonempty :=
                  ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
                have hlt := Finset.sum_lt_sum_of_nonempty hs_ne fun s _ ↦ hall_s s
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
                have hc10 : (L10.length : ℝ) = 10 := rfl
                rw [hc10] at hlt
                linarith
              obtain ⟨s₀, hs₀_disp⟩ := hex_s
              obtain ⟨gen_s, hgen_mem, hgen_disp⟩ := exists_mem_finset_disp_of_subgroup_disp
                hε_ASL_pos (hScube_kaz (L10.get s₀)) π_Ω hπ_Ω_unit (w s₀).property hs₀_disp
              have hs_T : φ_Ω gen_s.val ∈ T := Finset.mem_union_left _
                (Finset.mem_map.mpr ⟨gen_s.val, Finset.mem_biUnion.mpr ⟨L10.get s₀,
                  Finset.mem_univ _, Finset.mem_image_of_mem Subtype.val hgen_mem⟩, rfl⟩)
              refine ⟨φ_Ω gen_s.val, hs_T, ?_⟩
              have heq_pt : ε_pt = ε_ASL * ((1 / 60 : ℝ) / 2) := by
                dsimp only [ε_pt]
                ring
              exact heq_pt.trans_le hgen_disp
  have hsqrt_le : Real.sqrt (T.card : ℝ) ≤ Real.sqrt 634 :=
    Real.sqrt_le_sqrt (by exact_mod_cast hT_card)
  have hsqrt_pos : 0 < Real.sqrt (T.card : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT_ne.card_pos)
  exact (div_le_div_of_nonneg_left hε_pt_pos.le hsqrt_pos hsqrt_le).trans hkaz_step

end PrivateThreeRegimes

/-! ### 3. Kassabov's uniform Kazhdan bound for symmetric groups -/

section MainTheorem

private theorem eight_le_two_pow_of_three_le {m : ℕ} (hm : 3 ≤ m) : 8 ≤ 2 ^ m :=
  (by norm_num : 8 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by norm_num : 0 < 2) hm)

/-- **Kassabov's Theorem on Expanding Generating Sets of Symmetric Groups**
(M. Kassabov, *Symmetric groups and expander graphs*, Inventiones Mathematicae 170 (2007), no. 2,
327–354, Theorem 2): there exist universal constants `L : ℕ` and `ε > 0` such that for every
`n ≥ 2`, `Equiv.Perm (Fin n)` admits a generating set `T` of cardinality at most `L` with
`ε ≤ Group.kazhdanConstant (Equiv.Perm (Fin n)) T`. -/
theorem kassabov_exists_expanding_generators :
    ∃ (L : ℕ) (ε : ℝ), 0 < ε ∧
      ∀ n : ℕ, 2 ≤ n →
        ∃ T : Finset (Equiv.Perm (Fin n)),
          T.card ≤ L ∧
          Subgroup.closure (T : Set (Equiv.Perm (Fin n))) = ⊤ ∧
          ε ≤ Group.kazhdanConstant (Equiv.Perm (Fin n)) (T : Set (Equiv.Perm (Fin n))) := by
  let N_seq (j : ℕ) : ℕ := 2 ^ (72 * (j + 100))
  have hN0 : 8 ≤ N_seq 0 := eight_le_two_pow_of_three_le (m := 72 * (0 + 100)) (by norm_num)
  have hmono : StrictMono N_seq := fun a b hab ↦
    Nat.pow_lt_pow_right (by omega) (by omega)
  have hratio : ∀ j : ℕ, N_seq (j + 1) ≤ 2 ^ 72 * N_seq j := fun j ↦ by
    dsimp only [N_seq]
    rw [← pow_add]
    exact le_of_eq (congrArg (2 ^ ·) (by omega))
  let ε₀ : ℝ := ((√2 / 48) * Group.elementaryThreeKazhdanBound 3 33 / 120) / Real.sqrt 634
  have hε₀ : 0 < ε₀ :=
    div_pos (div_pos (mul_pos (by positivity) (Group.elementaryThreeKazhdanBound_pos 3 33))
      (by norm_num)) (by positivity)
  exact exists_expanding_generators_of_bounded_ratio_perm hε₀ hN0 hmono hratio
    fun j ↦ exists_expanding_generators_cube_power (Nat.le_add_left 100 j)

end MainTheorem

/-! ### 4. Bounded-degree Cayley expander and arbitrary finite-type corollaries -/

section Corollaries

/-- **Bounded-degree expanding Cayley multigraphs for `Equiv.Perm (Fin n)`.** There exist universal
constants `L : ℕ` and `ε > 0` such that for every `n ≥ 2`, `Equiv.Perm (Fin n)` admits a generating
set `T` of size at most `L` whose Cayley Serre multigraph is an `ε`-expander. -/
theorem exists_expanding_cayleyMultigraph :
    ∃ (L : ℕ) (ε : ℝ), 0 < ε ∧
      ∀ n : ℕ, 2 ≤ n →
        ∃ T : Finset (Equiv.Perm (Fin n)),
          T.card ≤ L ∧
          Subgroup.closure (T : Set (Equiv.Perm (Fin n))) = ⊤ ∧
          (Group.cayleyMultigraph (Equiv.Perm (Fin n))
            (T : Set (Equiv.Perm (Fin n)))).IsExpander ε := by
  obtain ⟨L, ε₀, hε₀, hkass⟩ := kassabov_exists_expanding_generators
  obtain ⟨T₂, hT₂_card, _, hT₂_kaz⟩ := hkass 2 le_rfl
  have hT₂_ne : T₂.Nonempty := Finset.ne_empty_iff_nonempty.mp fun hemp ↦ by
    subst hemp
    simp only [Finset.coe_empty, Group.kazhdanConstant_empty] at hT₂_kaz
    linarith
  have hL_pos : 0 < L := (Finset.card_pos.mpr hT₂_ne).trans_le hT₂_card
  let ε : ℝ := ε₀ ^ 2 / (2 * (L : ℝ))
  have hε_pos : 0 < ε := by positivity
  refine ⟨L, ε, hε_pos, fun n hn ↦ ?_⟩
  obtain ⟨T, hT_card, hT_gen, hT_kaz⟩ := hkass n hn
  have hT_ne : (T : Set (Equiv.Perm (Fin n))).Nonempty :=
    Set.ne_empty_iff_nonempty.mp fun hemp ↦ by
      rw [hemp, Group.kazhdanConstant_empty] at hT_kaz
      linarith
  have hT_pos : 0 < (T.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.coe_nonempty.mp hT_ne))
  have : Nontrivial (Equiv.Perm (Fin n)) :=
    ⟨⟨Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩, 1, fun h ↦ by
      have h0 := congrArg (fun σ : Equiv.Perm (Fin n) ↦ (σ ⟨0, by omega⟩ : ℕ)) h
      simp at h0⟩⟩
  refine ⟨T, hT_card, hT_gen, ?_⟩
  rw [TauCeti.SerreGraph.isExpander_iff, ← Group.cayleySpectralGap_def]
  have hdhrv := Group.kazhdanConstant_sq_div_le_cayleySpectralGap hT_ne
  rw [Set.ncard_coe_finset] at hdhrv
  have hcard_le : (T.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast hT_card
  have hsq_le : ε₀ ^ 2 ≤
      Group.kazhdanConstant (Equiv.Perm (Fin n)) (T : Set (Equiv.Perm (Fin n))) ^ 2 :=
    pow_le_pow_left₀ hε₀.le hT_kaz 2
  calc
    ε = ε₀ ^ 2 / (2 * (L : ℝ)) := rfl
    _ ≤ ε₀ ^ 2 / (2 * (T.card : ℝ)) :=
      div_le_div_of_nonneg_left (sq_nonneg ε₀) (by positivity) (by linarith)
    _ ≤ Group.kazhdanConstant (Equiv.Perm (Fin n)) (T : Set (Equiv.Perm (Fin n))) ^ 2 /
          (2 * (T.card : ℝ)) :=
      div_le_div_of_nonneg_right hsq_le (by positivity)
    _ ≤ Group.cayleySpectralGap (Equiv.Perm (Fin n)) (T : Set (Equiv.Perm (Fin n))) := hdhrv

/-- **Uniform Kazhdan-expanding generators on arbitrary finite types.** There exist universal
constants `L : ℕ` and `ε > 0` such that for every finite type `α` with `2 ≤ Nat.card α`,
`Equiv.Perm α` admits a generating set `T` of size at most `L` with
`ε ≤ Group.kazhdanConstant (Equiv.Perm α) T`. -/
theorem exists_expanding_generators_of_finite :
    ∃ (L : ℕ) (ε : ℝ), 0 < ε ∧
      ∀ (α : Type*) [Finite α], 2 ≤ Nat.card α →
        ∃ T : Finset (Equiv.Perm α),
          T.card ≤ L ∧
          Subgroup.closure (T : Set (Equiv.Perm α)) = ⊤ ∧
          ε ≤ Group.kazhdanConstant (Equiv.Perm α) (T : Set (Equiv.Perm α)) := by
  obtain ⟨L, ε, hε, hkass⟩ := kassabov_exists_expanding_generators
  refine ⟨L, ε, hε, fun α _ hcard ↦ ?_⟩
  classical
  let _ := Fintype.ofFinite α
  let n : ℕ := Fintype.card α
  have hn : 2 ≤ n := by
    dsimp only [n]
    rwa [← Nat.card_eq_fintype_card]
  obtain ⟨T₀, hT₀_card, hT₀_gen, hT₀_kaz⟩ := hkass n hn
  let e : Fin n ≃ α := (Fintype.equivFin α).symm
  let φ : Equiv.Perm (Fin n) ≃* Equiv.Perm α :=
    { e.permCongr with
      map_mul' σ τ := by
        ext x
        simp [Equiv.Perm.mul_def] }
  let T : Finset (Equiv.Perm α) := T₀.map φ.toEquiv.toEmbedding
  have hT_coe : (T : Set (Equiv.Perm α)) = φ '' (T₀ : Set (Equiv.Perm (Fin n))) := by
    simp [T]
  refine ⟨T, (Finset.card_map _).trans_le hT₀_card, ?_, ?_⟩
  · rw [hT_coe]
    change Subgroup.closure (φ.toMonoidHom '' (T₀ : Set (Equiv.Perm (Fin n)))) = ⊤
    rw [← MonoidHom.map_closure φ.toMonoidHom, hT₀_gen]
    exact eq_top_iff.mpr fun π _ ↦ ⟨φ.symm π, Subgroup.mem_top _, φ.apply_symm_apply π⟩
  · rw [hT_coe, MulEquiv.kazhdanConstant_image_of_finite φ]
    exact hT₀_kaz

/-- **Bounded-degree expanding Cayley multigraphs on arbitrary finite types.** There exist
universal constants `L : ℕ` and `ε > 0` such that for every finite type `α` with `2 ≤ Nat.card α`,
`Equiv.Perm α` admits a generating set `T` of size at most `L` whose Cayley Serre multigraph is an
`ε`-expander. -/
theorem exists_expanding_cayleyMultigraph_of_finite :
    ∃ (L : ℕ) (ε : ℝ), 0 < ε ∧
      ∀ (α : Type*) [Finite α], 2 ≤ Nat.card α →
        ∃ T : Finset (Equiv.Perm α),
          T.card ≤ L ∧
          Subgroup.closure (T : Set (Equiv.Perm α)) = ⊤ ∧
          (Group.cayleyMultigraph (Equiv.Perm α) (T : Set (Equiv.Perm α))).IsExpander ε := by
  obtain ⟨L, ε₀, hε₀, hgen_fin⟩ := exists_expanding_generators_of_finite
  obtain ⟨T₂, hT₂_card, _, hT₂_kaz⟩ := hgen_fin (ULift (Fin 2)) (by simp)
  have hT₂_ne : T₂.Nonempty := Finset.ne_empty_iff_nonempty.mp fun hemp ↦ by
    subst hemp
    simp only [Finset.coe_empty, Group.kazhdanConstant_empty] at hT₂_kaz
    linarith
  have hL_pos : 0 < L := (Finset.card_pos.mpr hT₂_ne).trans_le hT₂_card
  let ε : ℝ := ε₀ ^ 2 / (2 * (L : ℝ))
  refine ⟨L, ε, by positivity, fun α _ hcard ↦ ?_⟩
  obtain ⟨T, hT_card, hT_gen, hT_kaz⟩ := hgen_fin α hcard
  have hT_ne : (T : Set (Equiv.Perm α)).Nonempty :=
    Set.ne_empty_iff_nonempty.mp fun hemp ↦ by
      rw [hemp, Group.kazhdanConstant_empty] at hT_kaz
      linarith
  have hT_pos : 0 < (T.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.coe_nonempty.mp hT_ne))
  have hα_nt : Nontrivial α := by
    let _ := Fintype.ofFinite α
    refine Fintype.one_lt_card_iff_nontrivial.mp ?_
    rw [← Nat.card_eq_fintype_card]
    omega
  obtain ⟨a₁, a₂, hne⟩ := exists_pair_ne α
  have : Nontrivial (Equiv.Perm α) := by
    classical
    exact ⟨⟨Equiv.swap a₁ a₂, 1, fun h ↦ hne.symm (by simpa using congrArg (fun σ ↦ σ a₁) h)⟩⟩
  refine ⟨T, hT_card, hT_gen, ?_⟩
  rw [TauCeti.SerreGraph.isExpander_iff, ← Group.cayleySpectralGap_def]
  have hdhrv := Group.kazhdanConstant_sq_div_le_cayleySpectralGap hT_ne
  rw [Set.ncard_coe_finset] at hdhrv
  have hcard_le : (T.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast hT_card
  have hsq_le : ε₀ ^ 2 ≤ Group.kazhdanConstant (Equiv.Perm α) (T : Set (Equiv.Perm α)) ^ 2 :=
    pow_le_pow_left₀ hε₀.le hT_kaz 2
  calc
    ε = ε₀ ^ 2 / (2 * (L : ℝ)) := rfl
    _ ≤ ε₀ ^ 2 / (2 * (T.card : ℝ)) :=
      div_le_div_of_nonneg_left (sq_nonneg ε₀) (by positivity) (by linarith)
    _ ≤ Group.kazhdanConstant (Equiv.Perm α) (T : Set (Equiv.Perm α)) ^ 2 /
          (2 * (T.card : ℝ)) :=
      div_le_div_of_nonneg_right hsq_le (by positivity)
    _ ≤ Group.cayleySpectralGap (Equiv.Perm α) (T : Set (Equiv.Perm α)) := hdhrv

end Corollaries

end Equiv.Perm

end
