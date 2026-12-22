module

public import PaperLib.Probability.ArakInequality.Progressions

import PaperLib.Probability.ArakInequality.JohnContainment
import PaperLib.Probability.ArakInequality.SymmGAPQuotient
import Mathlib.Algebra.Group.Torsion

/-!
# Proper Rank Reduction for Symmetric Generalized Arithmetic Progressions

Proves Tao--Vu's proper rank-reduction theorem for symmetric generalized arithmetic progressions
(GAPs) in torsion-free additive commutative groups
(`ProbabilityTheory.exists_proper_symmGAP_of_torsionFree`) with explicit constant $c_2 = 4$,
strictly under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.exists_proper_symmGAP_of_torsionFree`: every symmetric GAP $P$ of rank $r$
  in a torsion-free additive commutative group $E$ and dilation factor $s \ge 1$ is contained in
  a symmetric GAP $Q$ of rank $l \le r$ whose $s$-dilate $Q^s$ is proper and whose size
  satisfies $|Q| \le \bigl(s (4 r)^{6 r}\bigr)^r |P|$.

## References

* Friedrich Götze, Andrei Yu. Zaitsev, *Improved applications of Arak's inequalities to the
  Littlewood--Offord problem*, arXiv:2304.02268 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Real Set
open scoped BigOperators Pointwise RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Algebraic Growth Constants and Combinatorial Bounds -/

section AlgebraicBounds

private def T_r (r : ℕ) : ℝ := (2 * (r : ℝ)) ^ ((3 * (r : ℝ)) / 2)

private def U_step (r s : ℕ) : ℝ := 6 * (r : ℝ) ^ 2 * T_r r * (s : ℝ)

private def M_seq (r s d : ℕ) : ℝ := (r : ℝ) ^ d * U_step r s

private lemma T_r_pos {r : ℕ} (hr : 1 ≤ r) : 0 < T_r r := by
  unfold T_r
  have hrR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  exact Real.rpow_pos_of_pos (by linarith) _

private lemma one_le_T_r {r : ℕ} (hr : 1 ≤ r) : 1 ≤ T_r r := by
  unfold T_r
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  exact Real.one_le_rpow (by linarith) (by linarith)

private lemma T_r_mono {r' r : ℕ} (hr' : 1 ≤ r') (hrr : r' ≤ r) : T_r r' ≤ T_r r := by
  unfold T_r
  have hr'1 : (1 : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hr'
  have hrrR : (r' : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrr
  exact (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)).trans
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))

private lemma U_step_nonneg (r s : ℕ) : 0 ≤ U_step r s := by
  unfold U_step T_r
  positivity

private lemma one_le_U_step {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) : 1 ≤ U_step r s := by
  unfold U_step
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have h1 : 1 ≤ (r : ℝ) ^ 2 * T_r r := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hrR)
    (one_le_T_r hr)
  have h2 : 1 ≤ (r : ℝ) ^ 2 * T_r r * (s : ℝ) := one_le_mul_of_one_le_of_one_le h1 hsR
  linarith

private lemma M_seq_nonneg (r s d : ℕ) : 0 ≤ M_seq r s d :=
  mul_nonneg (pow_nonneg (Nat.cast_nonneg r) d) (U_step_nonneg r s)

private lemma M_seq_mono {r s d₁ d₂ : ℕ} (hr : 1 ≤ r) (hd : d₁ ≤ d₂) :
    M_seq r s d₁ ≤ M_seq r s d₂ :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast hr) hd) (U_step_nonneg r s)

private lemma U_step_add_le_M_seq_succ {r s d : ℕ} (hr : 2 ≤ r) (hd : d ≤ r) :
    U_step r s + (d : ℝ) / 2 * M_seq r s d ≤ M_seq r s (d + 1) := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hdR : (d : ℝ) ≤ (r : ℝ) := by exact_mod_cast hd
  have hr1 : (1 : ℝ) ≤ (r : ℝ) ^ d := one_le_pow₀ (by linarith)
  have hcoeff : 1 + (d : ℝ) / 2 * (r : ℝ) ^ d ≤ (r : ℝ) ^ (d + 1) := by
    have h1 : 1 + (d : ℝ) / 2 * (r : ℝ) ^ d ≤ (1 + (r : ℝ) / 2) * (r : ℝ) ^ d := by
      calc 1 + (d : ℝ) / 2 * (r : ℝ) ^ d
          ≤ (r : ℝ) ^ d + (r : ℝ) / 2 * (r : ℝ) ^ d := by gcongr
        _ = (1 + (r : ℝ) / 2) * (r : ℝ) ^ d := by ring
    have h2 : (1 + (r : ℝ) / 2) * (r : ℝ) ^ d ≤ (r : ℝ) * (r : ℝ) ^ d := by gcongr; linarith
    rw [pow_succ']
    linarith
  calc U_step r s + (d : ℝ) / 2 * M_seq r s d
      = (1 + (d : ℝ) / 2 * (r : ℝ) ^ d) * U_step r s := by unfold M_seq; ring
    _ ≤ (r : ℝ) ^ (d + 1) * U_step r s := mul_le_mul_of_nonneg_right hcoeff (U_step_nonneg r s)
    _ = M_seq r s (d + 1) := rfl

private lemma four_mul_add_two_mul_le_U_step {r s d : ℕ} (hr : 2 ≤ r) (hd : d < r) :
    4 * (s : ℝ) * T_r (r - d) + 2 * (s : ℝ) * (r : ℝ) ^ 2 ≤ U_step r s := by
  have hr1 : 1 ≤ r := by omega
  have hT_le : T_r (r - d) ≤ T_r r := T_r_mono (by omega) (Nat.sub_le r d)
  have hT_ge1 : 1 ≤ T_r r := one_le_T_r hr1
  have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hr1)
  have h1 : 4 * (s : ℝ) * T_r (r - d) ≤ 4 * (s : ℝ) * (r : ℝ) ^ 2 * T_r r := by
    calc 4 * (s : ℝ) * T_r (r - d)
        ≤ 4 * (s : ℝ) * T_r r := by gcongr
      _ = (4 * (s : ℝ) * T_r r) * 1 := by ring
      _ ≤ (4 * (s : ℝ) * T_r r) * (r : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hr2 (mul_nonneg (by positivity) (T_r_pos hr1).le)
      _ = 4 * (s : ℝ) * (r : ℝ) ^ 2 * T_r r := by ring
  have h2 : 2 * (s : ℝ) * (r : ℝ) ^ 2 ≤ 2 * (s : ℝ) * (r : ℝ) ^ 2 * T_r r := by
    calc 2 * (s : ℝ) * (r : ℝ) ^ 2 = (2 * (s : ℝ) * (r : ℝ) ^ 2) * 1 := by ring
      _ ≤ (2 * (s : ℝ) * (r : ℝ) ^ 2) * T_r r := mul_le_mul_of_nonneg_left hT_ge1 (by positivity)
  calc 4 * (s : ℝ) * T_r (r - d) + 2 * (s : ℝ) * (r : ℝ) ^ 2
      ≤ 4 * (s : ℝ) * (r : ℝ) ^ 2 * T_r r + 2 * (s : ℝ) * (r : ℝ) ^ 2 * T_r r :=
        add_le_add h1 h2
    _ = U_step r s := by unfold U_step; ring

private lemma ceil_bound_rank_reduction {r s d l : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ s) (hd : d < r)
    (hl : l ≤ r) :
    (Nat.ceil (2 * T_r (r - d)) : ℝ) ^ l *
        (Nat.ceil (2 * (1 + (d : ℝ) / 2 * M_seq r s d)) : ℝ) ^ r ≤
      ((s : ℝ) * (4 * (r : ℝ)) ^ (6 * r)) ^ r := by
  have hr1 : 1 ≤ r := by omega
  let t_d : ℝ := T_r (r - d)
  let C_d : ℝ := 1 + (d : ℝ) / 2 * M_seq r s d
  have ht_ge1 : 1 ≤ t_d := one_le_T_r (by omega)
  have ht_le : t_d ≤ T_r r := T_r_mono (by omega) (Nat.sub_le r d)
  have hT_ge1 : 1 ≤ T_r r := one_le_T_r hr1
  have hceil_t : (Nat.ceil (2 * t_d) : ℝ) ≤ 4 * T_r r := by
    have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ 2 * t_d)
    linarith
  have hpow_t : (Nat.ceil (2 * t_d) : ℝ) ^ l ≤ (4 * T_r r) ^ r :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hceil_t l).trans
      (pow_le_pow_right₀ (by linarith) hl)
  have hC_ge1 : 1 ≤ C_d := by
    have h0 : 0 ≤ (d : ℝ) / 2 * M_seq r s d := mul_nonneg (by positivity) (M_seq_nonneg r s d)
    dsimp only [C_d]; linarith
  have hC_le_r : C_d ≤ M_seq r s r := by
    have hU : 1 ≤ U_step r s := one_le_U_step hr1 hs
    have hstep := U_step_add_le_M_seq_succ (s := s) hr (le_of_lt hd)
    have h1 : C_d ≤ M_seq r s (d + 1) := by dsimp only [C_d]; linarith
    exact h1.trans (M_seq_mono hr1 hd)
  have hceil_C : (Nat.ceil (2 * C_d) : ℝ) ≤ 3 * M_seq r s r := by
    have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ 2 * C_d)
    linarith
  have hpow_C : (Nat.ceil (2 * C_d) : ℝ) ^ r ≤ (3 * M_seq r s r) ^ r :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hceil_C r
  have hT_sq : (T_r r) ^ 2 = 2 ^ (3 * r) * (r : ℝ) ^ (3 * r) := by
    unfold T_r
    calc ((2 * (r : ℝ)) ^ ((3 * (r : ℝ)) / 2)) ^ 2
        = ((2 * (r : ℝ)) ^ ((3 * (r : ℝ)) / 2)) ^ ((2 : ℕ) : ℝ) := (Real.rpow_natCast _ 2).symm
      _ = (2 * (r : ℝ)) ^ (((3 * (r : ℝ)) / 2) * 2) := by
          rw [← Real.rpow_mul (by positivity)]; norm_num
      _ = (2 * (r : ℝ)) ^ ((3 * r : ℕ) : ℝ) := by congr 1; push_cast; ring
      _ = (2 * (r : ℝ)) ^ (3 * r) := Real.rpow_natCast _ (3 * r)
      _ = 2 ^ (3 * r) * (r : ℝ) ^ (3 * r) := mul_pow _ _ _
  have hprod_eq : (4 * T_r r) * (3 * M_seq r s r) =
      (s : ℝ) * ((72 * 2 ^ (3 * r)) * (r : ℝ) ^ (4 * r + 2)) := by
    unfold M_seq U_step
    calc (4 * T_r r) * (3 * ((r : ℝ) ^ r * (6 * (r : ℝ) ^ 2 * T_r r * (s : ℝ))))
        = 72 * (s : ℝ) * ((r : ℝ) ^ r * (r : ℝ) ^ 2) * (T_r r) ^ 2 := by ring
      _ = (s : ℝ) * ((72 * 2 ^ (3 * r)) * ((r : ℝ) ^ (r + 2) * (r : ℝ) ^ (3 * r))) := by
          rw [← pow_add, hT_sq]; ring
      _ = (s : ℝ) * ((72 * 2 ^ (3 * r)) * (r : ℝ) ^ (4 * r + 2)) := by
          rw [← pow_add, show r + 2 + 3 * r = 4 * r + 2 by ring]
  have hr_pow : (r : ℝ) ^ (4 * r + 2) ≤ (r : ℝ) ^ (6 * r) :=
    pow_le_pow_right₀ (by exact_mod_cast hr1) (by omega)
  have h72 : (72 : ℝ) * 2 ^ (3 * r) ≤ 4 ^ (6 * r) := by
    have h2_le : (72 : ℝ) ≤ 2 ^ (9 * r) :=
      (by norm_num : (72 : ℝ) ≤ 2 ^ 9).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    calc (72 : ℝ) * 2 ^ (3 * r) ≤ 2 ^ (9 * r) * 2 ^ (3 * r) :=
          mul_le_mul_of_nonneg_right h2_le (by positivity)
      _ = ((2 : ℝ) ^ 2) ^ (6 * r) := by
          rw [← pow_add, show 9 * r + 3 * r = 2 * (6 * r) by ring, pow_mul]
      _ = 4 ^ (6 * r) := by norm_num
  have hbase_le : (4 * T_r r) * (3 * M_seq r s r) ≤ (s : ℝ) * (4 * (r : ℝ)) ^ (6 * r) := by
    rw [hprod_eq, mul_pow]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul h72 hr_pow (by positivity) (by positivity)) (Nat.cast_nonneg s)
  have hprod_nonneg : 0 ≤ (4 * T_r r) * (3 * M_seq r s r) :=
    mul_nonneg (mul_nonneg (by positivity) (T_r_pos hr1).le)
      (mul_nonneg (by positivity) (M_seq_nonneg r s r))
  calc (Nat.ceil (2 * t_d) : ℝ) ^ l * (Nat.ceil (2 * C_d) : ℝ) ^ r
      ≤ (4 * T_r r) ^ r * (3 * M_seq r s r) ^ r :=
        mul_le_mul hpow_t hpow_C (by positivity) (by positivity)
    _ = ((4 * T_r r) * (3 * M_seq r s r)) ^ r := (mul_pow _ _ _).symm
    _ ≤ ((s : ℝ) * (4 * (r : ℝ)) ^ (6 * r)) ^ r := pow_le_pow_left₀ hprod_nonneg hbase_le r

private lemma int_eq_sum_bounded {N B : ℕ} (hN : 0 < N) {z : ℤ}
    (hz : |z| ≤ ((N * B : ℕ) : ℤ)) :
    ∃ w : Fin N → ℤ, z = ∑ j : Fin N, w j ∧ ∀ j, |w j| ≤ (B : ℤ) := by
  have hnat : z.natAbs ≤ N * B :=
    Int.ofNat_le.mp (by simpa [Int.natCast_natAbs] using hz)
  set n : ℕ := z.natAbs
  set q : ℕ := n / N
  set rem : ℕ := n % N
  have hrem_lt : rem < N := Nat.mod_lt n hN
  let f : Fin N → ℕ := fun j ↦ q + if (j : ℕ) < rem then 1 else 0
  have hf_sum : ∑ j : Fin N, f j = n := by
    have hcard : (Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < rem).card = rem := by
      have himg : Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < rem) =
          (Finset.range rem).attach.map
            ⟨fun k ↦ ⟨k.val, (Finset.mem_range.mp k.property).trans hrem_lt⟩,
              fun a b h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun hj ↦ ⟨j.val, hj, rfl⟩, fun ⟨k, hk, hkj⟩ ↦ hkj ▸ hk⟩
      rw [himg, Finset.card_map, Finset.card_attach, Finset.card_range]
    have h1 : ∑ j : Fin N, (if (j : ℕ) < rem then 1 else 0) = rem := by
      simp [Finset.sum_boole, hcard]
    calc ∑ j : Fin N, f j
        = ∑ _j : Fin N, q + ∑ j : Fin N, (if (j : ℕ) < rem then 1 else 0) :=
          Finset.sum_add_distrib
      _ = N * q + rem := by simp [h1]
      _ = n := Nat.div_add_mod n N
  have hf_le : ∀ j : Fin N, f j ≤ B := fun j ↦ by
    dsimp only [f]
    split_ifs with hj
    · have hlt : N * q < N * B := calc
        N * q < N * q + rem := Nat.lt_add_of_pos_right (lt_of_le_of_lt (Nat.zero_le _) hj)
        _ = n := Nat.div_add_mod n N
        _ ≤ N * B := hnat
      have hq_lt : q < B := (Nat.mul_lt_mul_left hN).mp hlt
      omega
    · have hq_le : q ≤ B := by
        rw [show B = (N * B) / N from (Nat.mul_div_right B hN).symm]
        exact Nat.div_le_div_right hnat
      omega
  refine ⟨fun j ↦ z.sign * (f j : ℤ), ?_, fun j ↦ ?_⟩
  · rw [← Finset.mul_sum, show ∑ j : Fin N, (f j : ℤ) = (n : ℤ) from by exact_mod_cast hf_sum]
    exact (Int.sign_mul_natAbs z).symm
  · rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg (f j))]
    have hsign_le : |z.sign| ≤ 1 := by
      rcases lt_trichotomy z 0 with hz0 | rfl | hz0
      · rw [Int.sign_eq_neg_one_of_neg hz0]; norm_num
      · simp
      · rw [Int.sign_eq_one_of_pos hz0]; norm_num
    calc |z.sign| * (f j : ℤ) ≤ 1 * (B : ℤ) :=
          mul_le_mul hsign_le (Int.ofNat_le.mpr (hf_le j)) (Int.natCast_nonneg _) zero_le_one
      _ = (B : ℤ) := one_mul _

end AlgebraicBounds

/-! ### 2. Convex Body, Orthogonal Lifting, and Linear Independence Helpers -/

section GeometricHelpers

private lemma sum_smul_mem_smul_of_convex_symm {F : Type*} [AddCommGroup F] [Module ℝ F]
    {K : Set F} (hK_conv : Convex ℝ K) (h0K : (0 : F) ∈ K) (hK_symm : ∀ x ∈ K, -x ∈ K)
    {ι : Type*} [Fintype ι] (c : ι → ℝ) (x : ι → F) (hx : ∀ i, x i ∈ K)
    {C : ℝ} (hC_pos : 0 < C) (hsum : ∑ i, |c i| ≤ C) :
    (∑ i, c i • x i) ∈ C • K := by
  let w : Option ι → ℝ := fun j ↦ match j with
    | none => 1 - (∑ i : ι, |c i|) / C
    | some i => |c i| / C
  let y : Option ι → F := fun j ↦ match j with
    | none => 0
    | some i => if 0 ≤ c i then x i else -x i
  have hw_nonneg : ∀ j ∈ (Finset.univ : Finset (Option ι)), 0 ≤ w j := by
    rintro (_ | i) _
    · change 0 ≤ 1 - (∑ i : ι, |c i|) / C
      have hdiv : (∑ i : ι, |c i|) / C ≤ 1 := (div_le_one hC_pos).mpr hsum
      linarith
    · exact div_nonneg (abs_nonneg (c i)) hC_pos.le
  have hw_sum : ∑ j ∈ (Finset.univ : Finset (Option ι)), w j = 1 := by
    rw [Fintype.sum_option]
    change (1 - (∑ i : ι, |c i|) / C) + ∑ i : ι, |c i| / C = 1
    rw [← Finset.sum_div]; ring
  have hy_mem : ∀ j ∈ (Finset.univ : Finset (Option ι)), y j ∈ K := by
    rintro (_ | i) _
    · exact h0K
    · change (if 0 ≤ c i then x i else -x i) ∈ K
      split_ifs; exacts [hx i, hK_symm (x i) (hx i)]
  refine ⟨∑ j : Option ι, w j • y j, hK_conv.sum_mem hw_nonneg hw_sum hy_mem, ?_⟩
  rw [Fintype.sum_option]
  change C • ((1 - (∑ i : ι, |c i|) / C) • (0 : F) +
    ∑ i : ι, (|c i| / C) • (if 0 ≤ c i then x i else -x i)) = ∑ i : ι, c i • x i
  rw [smul_zero, zero_add, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, mul_div_cancel₀ _ hC_pos.ne']
  split_ifs with hci
  · rw [abs_of_nonneg hci]
  · rw [abs_of_neg (lt_of_not_ge hci), neg_smul, smul_neg, neg_neg]

private def boxBody {r : ℕ} (dims : Fin r → ℝ) : Set (EuclideanSpace ℝ (Fin r)) :=
  {x | ∀ i, |x i| ≤ dims i}

private lemma isCompact_boxBody {r : ℕ} (dims : Fin r → ℝ) : IsCompact (boxBody dims) := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  refine ⟨?_, ?_⟩
  · have heq : boxBody dims = ⋂ i : Fin r, {x : EuclideanSpace ℝ (Fin r) | |x i| ≤ dims i} := by
      ext x; simp [boxBody]
    rw [heq]
    exact isClosed_iInter fun i ↦
      isClosed_Iic.preimage (continuous_abs.comp (EuclideanSpace.proj i).continuous)
  · rw [Metric.isBounded_iff]
    refine ⟨2 * Real.sqrt (∑ i : Fin r, (dims i) ^ 2), fun x hx y hy ↦ ?_⟩
    have hnorm : ∀ z ∈ boxBody dims, ‖z‖ ≤ Real.sqrt (∑ i : Fin r, (dims i) ^ 2) := fun z hz ↦ by
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [Real.norm_eq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (z i), hz i]) (hz i)
    calc dist x y ≤ ‖x‖ + ‖y‖ := dist_le_norm_add_norm x y
      _ ≤ 2 * Real.sqrt (∑ i : Fin r, (dims i) ^ 2) := by
          linarith [hnorm x hx, hnorm y hy]

private lemma convex_boxBody {r : ℕ} (dims : Fin r → ℝ) : Convex ℝ (boxBody dims) := by
  intro x hx y hy a b ha hb hab i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
    _ = a * |x i| + b * |y i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * dims i + b * dims i :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb)
    _ = dims i := by rw [← add_mul, hab, one_mul]

private lemma neg_mem_boxBody {r : ℕ} {dims : Fin r → ℝ} {x : EuclideanSpace ℝ (Fin r)}
    (hx : x ∈ boxBody dims) : -x ∈ boxBody dims := fun i ↦ by
  simpa [boxBody] using hx i

private lemma zero_mem_interior_boxBody {r : ℕ} (hr : 0 < r) {dims : Fin r → ℝ}
    (hdims : ∀ i, 0 < dims i) :
    (0 : EuclideanSpace ℝ (Fin r)) ∈ interior (boxBody dims) := by
  have _ : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  set ε : ℝ := Finset.univ.inf' Finset.univ_nonempty dims
  have hε_pos : 0 < ε := by
    dsimp only [ε]; rw [Finset.lt_inf'_iff]; exact fun i _ ↦ hdims i
  refine mem_interior.mpr ⟨Metric.ball 0 ε, fun y hy i ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self hε_pos⟩
  rw [Metric.mem_ball, dist_zero_right] at hy
  have hcoord : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
  exact (hcoord.trans hy.le).trans (Finset.inf'_le dims (Finset.mem_univ i))

private lemma linearIndependent_snoc_toEuc {r d : ℕ} {v : Fin d → (Fin r → ℤ)}
    (hli : LinearIndependent ℝ (fun j ↦ SymmGAP.toEuc r (v j)))
    {v_new : Fin r → ℤ} (hu : SymmGAP.orthoProj hli (SymmGAP.toEuc r v_new) ≠ 0) :
    LinearIndependent ℝ
      (fun j : Fin (d + 1) ↦ SymmGAP.toEuc r (Fin.snoc (α := fun _ ↦ (Fin r → ℤ)) v v_new j)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_castSucc] at hc
  have hsnoc : ∀ j : Fin d,
      Fin.snoc (α := fun _ ↦ (Fin r → ℤ)) v v_new j.castSucc = v j := fun j ↦ by simp
  have hlast : Fin.snoc (α := fun _ ↦ (Fin r → ℤ)) v v_new (Fin.last d) = v_new := by simp
  simp only [hsnoc, hlast] at hc
  have hproj := congrArg (SymmGAP.orthoProj hli) hc
  have hv_ker : ∀ j : Fin d, SymmGAP.orthoProj hli (SymmGAP.toEuc r (v j)) = 0 := fun j ↦ by
    rw [← ContinuousLinearMap.coe_coe, ← LinearMap.mem_ker, SymmGAP.ker_orthoProj hli,
      SymmGAP.orthoSubspace_def]
    exact Submodule.subset_span ⟨j, rfl⟩
  simp only [map_add, map_sum, map_smul, hv_ker, smul_zero, Finset.sum_const_zero, zero_add,
    map_zero] at hproj
  have hc_last : c (Fin.last d) = 0 := (smul_eq_zero.mp hproj).resolve_right hu
  have hc_init : ∀ j : Fin d, c j.castSucc = 0 :=
    (Fintype.linearIndependent_iff.mp hli) (fun j ↦ c j.castSucc) (by simpa [hc_last] using hc)
  intro i
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · exact hc_init j
  · exact hc_last

private lemma eval_eq_of_orthoProj_eq_sum {E : Type*} [AddCommGroup E] [IsAddTorsionFree E]
    {r d l : ℕ} (P : SymmGAP E r) {v : Fin d → (Fin r → ℤ)}
    (hv : ∀ j, P.eval (v j) = 0)
    (hli : LinearIndependent ℝ (fun j ↦ SymmGAP.toEuc r (v j)))
    {g : Fin l → (Fin r → ℤ)} {gen : Fin l → EuclideanSpace ℝ (Fin (r - d))}
    (hg : ∀ a, SymmGAP.orthoProj hli (SymmGAP.toEuc r (g a)) = gen a)
    {z : Fin r → ℤ} {n : Fin l → ℤ}
    (hz : SymmGAP.orthoProj hli (SymmGAP.toEuc r z) = ∑ a : Fin l, n a • gen a) :
    P.eval z = ∑ a : Fin l, n a • P.eval (g a) := by
  have hsum_proj : SymmGAP.orthoProj hli (SymmGAP.toEuc r (∑ a : Fin l, n a • g a)) =
      ∑ a : Fin l, n a • gen a := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_zsmul, map_zsmul, hg a]
  have hker : SymmGAP.toEuc r (z - ∑ a : Fin l, n a • g a) ∈
      Submodule.span ℝ (Set.range (fun j ↦ SymmGAP.toEuc r (v j))) := by
    rw [← SymmGAP.orthoSubspace_def, ← SymmGAP.ker_orthoProj hli, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, map_sub, map_sub, hz, hsum_proj, sub_self]
  have heval : P.eval (z - ∑ a : Fin l, n a • g a) = 0 :=
    SymmGAP.mem_ker_of_toEuc_mem_span_real P.eval hv hker
  have h1 : P.eval z = P.eval (∑ a : Fin l, n a • g a) :=
    sub_eq_zero.mp ((map_sub P.eval z (∑ a : Fin l, n a • g a)).symm.trans heval)
  rw [h1, map_sum]
  exact Finset.sum_congr rfl fun a _ ↦ map_zsmul P.eval (n a) (g a)

end GeometricHelpers

/-! ### 3. Low-Rank Base Cases and Inductive Rank-Reduction Proof -/

section RankReduction

private lemma exists_proper_symmGAP_rank_zero {E : Type*} [AddCommGroup E]
    {s : ℕ} (hs : 0 < s) (P : SymmGAP E 0) :
    ∃ (l : ℕ) (Q : SymmGAP E l),
      l ≤ 0 ∧ P.image ⊆ Q.image ∧ (Q.dilate (Nat.cast_pos.mpr hs)).IsProper ∧
        (Q.size : ℝ) ≤ ((s : ℝ) * (4 * ((0 : ℕ) : ℝ)) ^ (6 * 0)) ^ 0 * (P.size : ℝ) := by
  refine ⟨0, SymmGAP.zero E, le_rfl, ?_, ?_, ?_⟩
  · rintro x ⟨m, _, rfl⟩
    rw [SymmGAP.image_zero, Set.mem_singleton_iff, SymmGAP.eval_apply]; simp
  · intro m₁ _ m₂ _ _; ext j; exact j.elim0
  · rw [SymmGAP.size_zero]
    simp only [Nat.cast_one, Nat.cast_zero, mul_zero, pow_zero, one_mul]
    exact_mod_cast P.size_pos

private lemma exists_proper_symmGAP_rank_one {E : Type*} [AddCommGroup E] [IsAddTorsionFree E]
    {s : ℕ} (hs : 0 < s) (P : SymmGAP E 1) :
    ∃ (l : ℕ) (Q : SymmGAP E l),
      l ≤ 1 ∧ P.image ⊆ Q.image ∧ (Q.dilate (Nat.cast_pos.mpr hs)).IsProper ∧
        (Q.size : ℝ) ≤ ((s : ℝ) * (4 * ((1 : ℕ) : ℝ)) ^ (6 * 1)) ^ 1 * (P.size : ℝ) := by
  have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hrhs_ge1 : (1 : ℝ) ≤ ((s : ℝ) * (4 * ((1 : ℕ) : ℝ)) ^ (6 * 1)) ^ 1 := by
    simp only [Nat.cast_one, mul_one, pow_one]; nlinarith
  by_cases hgen : P.gen 0 = 0
  · refine ⟨0, SymmGAP.zero E, Nat.zero_le 1, ?_, ?_, ?_⟩
    · rintro x ⟨m, _, rfl⟩
      rw [SymmGAP.image_zero, Set.mem_singleton_iff, SymmGAP.eval_apply]; simp [hgen]
    · intro m₁ _ m₂ _ _; ext j; exact j.elim0
    · rw [SymmGAP.size_zero]
      simpa only [Nat.cast_one] using
        one_le_mul_of_one_le_of_one_le hrhs_ge1 (by exact_mod_cast P.size_pos)
  · refine ⟨1, P, le_rfl, Subset.rfl, ?_, le_mul_of_one_le_left (Nat.cast_nonneg _) hrhs_ge1⟩
    intro m₁ _ m₂ _ heq
    simp only [SymmGAP.eval_apply, Fin.sum_univ_one, SymmGAP.gen_dilate] at heq
    have h0 : m₁ 0 = m₂ 0 := by
      by_contra hne
      have hsub : (m₁ 0 - m₂ 0) • P.gen 0 = 0 := by rw [sub_zsmul, heq, add_neg_cancel]
      have h1 : ((m₁ 0 - m₂ 0).natAbs : ℤ) • P.gen 0 = 0 := by
        rcases Int.natAbs_eq (m₁ 0 - m₂ 0) with hpos | hneg
        · rw [← hpos]; exact hsub
        · exact neg_eq_zero.mp (by rw [← neg_zsmul, ← hneg]; exact hsub)
      have hnat : (m₁ 0 - m₂ 0).natAbs • P.gen 0 = (m₁ 0 - m₂ 0).natAbs • (0 : E) := by
        simpa [natCast_zsmul] using h1
      exact hgen (IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute
        (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hne)) (AddCommute.all _ _) hnat)
    ext j; rw [Fin.eq_zero j]; exact h0

private lemma rank_reduction_base_d_eq_r {E : Type*} [AddCommGroup E] [IsAddTorsionFree E]
    {r s : ℕ} (hs : 0 < s) (P : SymmGAP E r) {v : Fin r → (Fin r → ℤ)}
    (hv : ∀ j, P.eval (v j) = 0)
    (hli : LinearIndependent ℝ (fun j ↦ SymmGAP.toEuc r (v j))) :
    ∃ (l : ℕ) (Q : SymmGAP E l),
      l ≤ r ∧ P.image ⊆ Q.image ∧ (Q.dilate (Nat.cast_pos.mpr hs)).IsProper ∧
        (Q.size : ℝ) ≤ ((s : ℝ) * (4 * (r : ℝ)) ^ (6 * r)) ^ r * (P.size : ℝ) := by
  have hspan_top : Submodule.span ℝ (Set.range (fun j ↦ SymmGAP.toEuc r (v j))) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_euclideanSpace_fin]
  refine ⟨0, SymmGAP.zero E, Nat.zero_le r, ?_, ?_, ?_⟩
  · rintro x ⟨m, _, rfl⟩
    rw [SymmGAP.image_zero, Set.mem_singleton_iff]
    exact SymmGAP.mem_ker_of_toEuc_mem_span_real P.eval hv (hspan_top ▸ trivial)
  · intro m₁ _ m₂ _ _; ext j; exact j.elim0
  · rw [SymmGAP.size_zero, Nat.cast_one]
    have hP1 : (1 : ℝ) ≤ (P.size : ℝ) := by exact_mod_cast P.size_pos
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simpa using hP1
    · have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hpow1 : (1 : ℝ) ≤ ((s : ℝ) * (4 * (r : ℝ)) ^ (6 * r)) ^ r :=
        one_le_pow₀ (one_le_mul_of_one_le_of_one_le hs1 (one_le_pow₀ (by linarith)))
      exact one_le_mul_of_one_le_of_one_le hpow1 hP1

private lemma rank_reduction_case_proper {E : Type*} [AddCommGroup E] [IsAddTorsionFree E]
    {r s d l : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ s) (hd : d < r) (hlr' : l ≤ r - d)
    (P : SymmGAP E r) {v : Fin d → (Fin r → ℤ)}
    (hv : ∀ j, P.eval (v j) = 0)
    (hli : LinearIndependent ℝ (fun j ↦ SymmGAP.toEuc r (v j)))
    (hv_bound : ∀ j i, |(v j i : ℝ)| ≤ M_seq r s d * P.dims i)
    {P_K : SymmGAP (EuclideanSpace ℝ (Fin (r - d))) l}
    (hP_K_sub : P_K.image ⊆ SymmGAP.orthoProj hli '' boxBody P.dims)
    {g : Fin l → (Fin r → ℤ)}
    (hg : ∀ a, SymmGAP.orthoProj hli (SymmGAP.toEuc r (g a)) = P_K.gen a)
    (P_base : SymmGAP E l) (hP_base_dims : P_base.dims = P_K.dims)
    (hP_base_gen : P_base.gen = fun a ↦ P.eval (g a))
    {t_d : ℝ} (ht_d : t_d = T_r (r - d)) (ht_d_pos : 0 < t_d) :
    ((P_base.dilate ht_d_pos).size : ℝ) ≤
      ((s : ℝ) * (4 * (r : ℝ)) ^ (6 * r)) ^ r * (P.size : ℝ) := by
  let C_d : ℝ := 1 + (d : ℝ) / 2 * M_seq r s d
  have hC_d_pos : 0 < C_d := by
    have h0 : 0 ≤ (d : ℝ) / 2 * M_seq r s d := mul_nonneg (by positivity) (M_seq_nonneg r s d)
    dsimp only [C_d]; linarith
  have hsub : P_base.image ⊆ (P.dilate hC_d_pos).image := by
    rintro y ⟨n, hn, rfl⟩
    have hn_K : n ∈ P_K.box := fun a ↦ by simpa [hP_base_dims] using hn a
    let u : EuclideanSpace ℝ (Fin (r - d)) := P_K.eval n
    have hu_V : u ∈ (1 : ℝ) • (SymmGAP.orthoProj hli '' {x : EuclideanSpace ℝ (Fin r) |
        ∀ i, |x i| ≤ P.dims i}) := by
      simpa [u, one_smul, boxBody] using hP_K_sub ⟨n, hn_K, rfl⟩
    have hu_sum : SymmGAP.orthoProj hli (SymmGAP.toEuc r (∑ a : Fin l, n a • g a)) = u := by
      rw [map_sum, map_sum]
      simp only [u, SymmGAP.eval_apply]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [map_zsmul, map_zsmul, hg a]
    have hu_lat : u ∈ SymmGAP.orthoProjLattice hli :=
      (SymmGAP.mem_orthoProjLattice_iff hli u).mpr ⟨∑ a : Fin l, n a • g a, hu_sum⟩
    obtain ⟨x, hx_proj, hx_bound⟩ := SymmGAP.exists_lift_orthoProj_le hli zero_le_one
      (M_seq_nonneg r s d) hv_bound hu_V hu_lat
    have hx_box : x ∈ (P.dilate hC_d_pos).box := fun i ↦ by
      rw [SymmGAP.dims_dilate]; exact abs_le.mp (hx_bound i)
    have hPx : P.eval x = ∑ a : Fin l, n a • P_base.gen a := by
      simpa [hP_base_gen] using eval_eq_of_orthoProj_eq_sum P hv hli hg
        (by simpa [u, SymmGAP.eval_apply] using hx_proj)
    exact ⟨x, hx_box, by simpa [SymmGAP.eval_apply, SymmGAP.gen_dilate] using hPx⟩
  have hbase_le : P_base.size ≤ (P.dilate hC_d_pos).size := by
    rw [SymmGAP.size_def, SymmGAP.size_def]
    exact Set.ncard_le_ncard hsub (P.dilate hC_d_pos).finite_image
  have hnat : (P_base.dilate ht_d_pos).size ≤
      ((Nat.ceil (2 * t_d)) ^ l * (Nat.ceil (2 * C_d)) ^ r) * P.size := by
    calc (P_base.dilate ht_d_pos).size
        ≤ (Nat.ceil (2 * t_d)) ^ l * P_base.size := P_base.size_dilate_le_ceil_pow_mul ht_d_pos
      _ ≤ (Nat.ceil (2 * t_d)) ^ l * (P.dilate hC_d_pos).size := Nat.mul_le_mul_left _ hbase_le
      _ ≤ (Nat.ceil (2 * t_d)) ^ l * ((Nat.ceil (2 * C_d)) ^ r * P.size) :=
          Nat.mul_le_mul_left _ (P.size_dilate_le_ceil_pow_mul hC_d_pos)
      _ = ((Nat.ceil (2 * t_d)) ^ l * (Nat.ceil (2 * C_d)) ^ r) * P.size := by ring
  have halg : (Nat.ceil (2 * t_d) : ℝ) ^ l * (Nat.ceil (2 * C_d) : ℝ) ^ r ≤
      ((s : ℝ) * (4 * (r : ℝ)) ^ (6 * r)) ^ r := by
    rw [ht_d]; exact ceil_bound_rank_reduction hr hs hd (hlr'.trans (Nat.sub_le r d))
  exact (by exact_mod_cast hnat : ((P_base.dilate ht_d_pos).size : ℝ) ≤
      ((Nat.ceil (2 * t_d) : ℝ) ^ l * (Nat.ceil (2 * C_d) : ℝ) ^ r) * (P.size : ℝ)).trans
    (mul_le_mul_of_nonneg_right halg (Nat.cast_nonneg _))

private lemma eval_mem_U_step_smul {r s d l : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ s) (hd : d < r)
    (hlr' : l ≤ r - d)
    {P_K : SymmGAP (EuclideanSpace ℝ (Fin (r - d))) l}
    {K : Set (EuclideanSpace ℝ (Fin (r - d)))}
    (hK_conv : Convex ℝ K) (h0K : 0 ∈ K) (hK_symm : ∀ x ∈ K, -x ∈ K)
    (hP_K_gen : ∀ a : Fin l, P_K.gen a ∈ ((r - d : ℕ) : ℝ) • K)
    {t_d : ℝ} (ht_d : t_d = T_r (r - d)) (ht_d_pos : 0 < t_d)
    (hP_K_dil_sub : (P_K.dilate ht_d_pos).image ⊆ t_d • K)
    {m : Fin l → ℤ} (hm_bound : ∀ a, |(m a : ℝ)| ≤ 2 * (s : ℝ) * t_d * P_K.dims a) :
    P_K.eval m ∈ U_step r s • K := by
  let m₁ : Fin l → ℤ := fun a ↦ if 1 ≤ t_d * P_K.dims a then m a else 0
  let m₂ : Fin l → ℤ := fun a ↦ if 1 ≤ t_d * P_K.dims a then 0 else m a
  have hm_split : m = m₁ + m₂ := by ext a; dsimp only [m₁, m₂, Pi.add_apply]; split_ifs <;> ring
  have hm₁_int_bound : ∀ a : Fin l,
      |m₁ a| ≤ ((4 * s * ⌊t_d * P_K.dims a⌋₊ : ℕ) : ℤ) := fun a ↦ by
    dsimp only [m₁]
    split_ifs with h1
    · let y : ℝ := t_d * P_K.dims a
      have hy_lt : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
      have hy_fl : (1 : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast (Nat.le_floor (by exact_mod_cast h1))
      have hm_real : |(m a : ℝ)| ≤ 4 * (s : ℝ) * (⌊y⌋₊ : ℝ) := by
        calc |(m a : ℝ)| ≤ 2 * (s : ℝ) * y := by dsimp only [y]; simpa [mul_assoc] using hm_bound a
          _ ≤ 2 * (s : ℝ) * (2 * (⌊y⌋₊ : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = 4 * (s : ℝ) * (⌊y⌋₊ : ℝ) := by ring
      exact Int.cast_le.mp (show ((|m a| : ℤ) : ℝ) ≤ (((4 * s * ⌊y⌋₊ : ℕ) : ℤ) : ℝ) by
        push_cast; exact hm_real)
    · simp only [abs_zero]; positivity
  choose w_coord hw_sum hw_bound using fun a : Fin l ↦
    int_eq_sum_bounded (by omega : 0 < 4 * s) (hm₁_int_bound a)
  let w : Fin (4 * s) → (Fin l → ℤ) := fun j a ↦ w_coord a j
  have hm₁_sum : m₁ = ∑ j : Fin (4 * s), w j := by ext a; rw [Finset.sum_apply]; exact hw_sum a
  have hw_box : ∀ j : Fin (4 * s), w j ∈ (P_K.dilate ht_d_pos).box := fun j a ↦ by
    rw [SymmGAP.dims_dilate]; apply abs_le.mp
    exact (by exact_mod_cast hw_bound a j : |(w j a : ℝ)| ≤ (⌊t_d * P_K.dims a⌋₊ : ℝ)).trans
      (Nat.floor_le (mul_pos ht_d_pos (P_K.dims_pos a)).le)
  choose k₁ hk₁_mem hk₁_eq using fun j : Fin (4 * s) ↦ hP_K_dil_sub ⟨w j, hw_box j, rfl⟩
  have hm₁_eval : P_K.eval m₁ ∈ (4 * (s : ℝ) * t_d) • K := by
    rw [show P_K.eval m₁ = ∑ j : Fin (4 * s), t_d • k₁ j from by
      rw [hm₁_sum, map_sum]; exact Finset.sum_congr rfl fun j _ ↦ (hk₁_eq j).symm]
    refine sum_smul_mem_smul_of_convex_symm hK_conv h0K hK_symm (fun _ ↦ t_d) k₁ hk₁_mem
      (by positivity) ?_
    simp only [abs_of_pos ht_d_pos, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_mul,
      Nat.cast_ofNat]
    linarith
  have hm₂_bound : ∀ a : Fin l, |(m₂ a : ℝ)| ≤ 2 * (s : ℝ) := fun a ↦ by
    dsimp only [m₂]
    split_ifs with h1
    · simp
    · calc |(m a : ℝ)| ≤ 2 * (s : ℝ) * (t_d * P_K.dims a) := by
            simpa [mul_assoc] using hm_bound a
        _ ≤ 2 * (s : ℝ) * 1 := mul_le_mul_of_nonneg_left (lt_of_not_ge h1).le (by positivity)
        _ = 2 * (s : ℝ) := mul_one _
  choose k₂ hk₂_mem hk₂_eq using fun a : Fin l ↦ hP_K_gen a
  have hm₂_eval : P_K.eval m₂ ∈ (2 * (s : ℝ) * (r : ℝ) ^ 2) • K := by
    rw [show P_K.eval m₂ = ∑ a : Fin l, ((m₂ a : ℝ) * ((r - d : ℕ) : ℝ)) • k₂ a from by
      rw [SymmGAP.eval_apply]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [← hk₂_eq a, ← Int.cast_smul_eq_zsmul ℝ, smul_smul]]
    have hsum_abs :
        ∑ a : Fin l, |(m₂ a : ℝ) * ((r - d : ℕ) : ℝ)| ≤ 2 * (s : ℝ) * (r : ℝ) ^ 2 := by
      have hrd_le : ((r - d : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r d
      have hl_le : (l : ℝ) ≤ (r : ℝ) := by exact_mod_cast hlr'.trans (Nat.sub_le r d)
      calc ∑ a : Fin l, |(m₂ a : ℝ) * ((r - d : ℕ) : ℝ)|
          = ∑ a : Fin l, |(m₂ a : ℝ)| * ((r - d : ℕ) : ℝ) := Finset.sum_congr rfl fun a _ ↦ by
              rw [abs_mul, abs_of_nonneg (a := ((r - d : ℕ) : ℝ)) (Nat.cast_nonneg _)]
        _ ≤ ∑ _a : Fin l, (2 * (s : ℝ)) * (r : ℝ) := Finset.sum_le_sum fun a _ ↦
              mul_le_mul (hm₂_bound a) hrd_le (Nat.cast_nonneg _) (by positivity)
        _ = (l : ℝ) * (2 * (s : ℝ) * (r : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        _ ≤ (r : ℝ) * (2 * (s : ℝ) * (r : ℝ)) := mul_le_mul_of_nonneg_right hl_le (by positivity)
        _ = 2 * (s : ℝ) * (r : ℝ) ^ 2 := by ring
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
    exact sum_smul_mem_smul_of_convex_symm hK_conv h0K hK_symm _ k₂ hk₂_mem (by positivity)
      hsum_abs
  rcases hm₁_eval with ⟨y₁, hy₁, hy₁_eq⟩
  rcases hm₂_eval with ⟨y₂, hy₂, hy₂_eq⟩
  rw [show P_K.eval m = (4 * (s : ℝ) * t_d) • y₁ + (2 * (s : ℝ) * (r : ℝ) ^ 2) • y₂ by
    rw [hm_split, map_add, ← hy₁_eq, ← hy₂_eq]]
  let c : Fin 2 → ℝ := ![4 * (s : ℝ) * t_d, 2 * (s : ℝ) * (r : ℝ) ^ 2]
  let y : Fin 2 → EuclideanSpace ℝ (Fin (r - d)) := ![y₁, y₂]
  have hy_mem : ∀ i : Fin 2, y i ∈ K := fun i ↦ by fin_cases i; exacts [hy₁, hy₂]
  have hsum_c : ∑ i : Fin 2, |c i| ≤ U_step r s := by
    rw [Fin.sum_univ_two]
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), ht_d]
    exact four_mul_add_two_mul_le_U_step hr hd
  have hU_pos : 0 < U_step r s := lt_of_lt_of_le zero_lt_one (one_le_U_step (by omega) hs)
  simpa [c, y, Fin.sum_univ_two] using
    sum_smul_mem_smul_of_convex_symm hK_conv h0K hK_symm c y hy_mem hU_pos hsum_c

private lemma rank_reduction_ind {E : Type*} [AddCommGroup E] [IsAddTorsionFree E]
    {r s : ℕ} (hr : 2 ≤ r) (hs : 0 < s) (P : SymmGAP E r) :
    ∀ (k d : ℕ), d + k = r →
      ∀ (v : Fin d → (Fin r → ℤ)),
        (∀ j, P.eval (v j) = 0) →
        LinearIndependent ℝ (fun j ↦ SymmGAP.toEuc r (v j)) →
        (∀ j i, |(v j i : ℝ)| ≤ M_seq r s d * P.dims i) →
        ∃ (l : ℕ) (Q : SymmGAP E l),
          l ≤ r ∧ P.image ⊆ Q.image ∧ (Q.dilate (Nat.cast_pos.mpr hs)).IsProper ∧
            (Q.size : ℝ) ≤ ((s : ℝ) * (4 * (r : ℝ)) ^ (6 * r)) ^ r * (P.size : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro d hd v hv hli _
    have hdr : d = r := by omega
    subst hdr
    exact rank_reduction_base_d_eq_r hs P hv hli
  | succ k' ih =>
    intro d hd v hv hli hv_bound
    have hd_lt : d < r := by omega
    set V_box : Set (EuclideanSpace ℝ (Fin r)) := boxBody P.dims
    set K : Set (EuclideanSpace ℝ (Fin (r - d))) := SymmGAP.orthoProj hli '' V_box
    have h0_V : (0 : EuclideanSpace ℝ (Fin r)) ∈ interior V_box :=
      zero_mem_interior_boxBody (by omega) P.dims_pos
    have hK_conv : Convex ℝ K := SymmGAP.convex_image_orthoProj hli (convex_boxBody P.dims)
    have hK_symm : ∀ y ∈ K, -y ∈ K :=
      SymmGAP.neg_mem_image_orthoProj hli fun _ hx ↦ neg_mem_boxBody hx
    have h0K : (0 : EuclideanSpace ℝ (Fin (r - d))) ∈ K := ⟨0, interior_subset h0_V, map_zero _⟩
    set t_d : ℝ := T_r (r - d)
    have ht_d_eq : t_d = (2 * ((r - d : ℕ) : ℝ)) ^ ((3 * ((r - d : ℕ) : ℝ)) / 2) := rfl
    have ht_d_pos : 0 < t_d := T_r_pos (by omega)
    obtain ⟨l, P_K, hlr', hP_K_li, hP_K_gen, hP_K_sub, hP_K_cover, hP_K_dil_sub⟩ :=
      exists_john_symmGAP_lattice_containment (r - d)
        (SymmGAP.isCompact_image_orthoProj hli (isCompact_boxBody P.dims))
        hK_conv hK_symm (SymmGAP.interior_image_orthoProj_nonempty hli ⟨0, h0_V⟩)
        (SymmGAP.orthoProjLattice hli) ht_d_eq ht_d_pos
    choose g hg using fun a : Fin l ↦ (SymmGAP.mem_orthoProjLattice_iff hli _).mp (hP_K_gen a).1
    let P_base : SymmGAP E l :=
      { dims := P_K.dims, dims_pos := P_K.dims_pos, gen := fun a ↦ P.eval (g a) }
    let P_bar : SymmGAP E l := P_base.dilate ht_d_pos
    have hP_sub : P.image ⊆ P_bar.image := by
      rintro x ⟨m, hm, rfl⟩
      have hm_V : SymmGAP.toEuc r m ∈ V_box := fun i ↦ by
        simpa [SymmGAP.toEuc_apply] using abs_le.mpr (hm i)
      let u : EuclideanSpace ℝ (Fin (r - d)) := SymmGAP.orthoProj hli (SymmGAP.toEuc r m)
      obtain ⟨n, hn, hn_eq⟩ := hP_K_cover u ⟨SymmGAP.toEuc r m, hm_V, rfl⟩
        ((SymmGAP.mem_orthoProjLattice_iff hli u).mpr ⟨m, rfl⟩)
      have hn_bar : n ∈ P_bar.box := fun a ↦ by
        simpa [P_bar, P_base] using hn a
      have hPm : P.eval m = P_bar.eval n := by
        simpa [P_bar, P_base, SymmGAP.eval_apply, SymmGAP.gen_dilate] using
          eval_eq_of_orthoProj_eq_sum P hv hli hg
            (by simpa [u, SymmGAP.eval_apply, SymmGAP.gen_dilate] using hn_eq.symm)
      exact ⟨n, hn_bar, hPm.symm⟩
    by_cases hprop : (P_bar.dilate (Nat.cast_pos.mpr hs)).IsProper
    · exact ⟨l, P_bar, hlr'.trans (Nat.sub_le r d), hP_sub, hprop,
        rank_reduction_case_proper hr hs hd_lt hlr' P hv hli hv_bound hP_K_sub hg
          P_base rfl rfl rfl ht_d_pos⟩
    · rw [SymmGAP.isProper_def, Set.InjOn] at hprop
      push Not at hprop
      obtain ⟨m₁, hm₁, m₂, hm₂, heq_eval, hne⟩ := hprop
      set m : Fin l → ℤ := m₁ - m₂
      have hm_ne : m ≠ 0 := sub_ne_zero.mpr hne
      have hm_eval : P_bar.eval m = 0 := by
        have h1 : P_bar.eval m₁ = P_bar.eval m₂ := by
          simpa [SymmGAP.eval_apply, SymmGAP.gen_dilate] using heq_eval
        simpa [m, map_sub] using sub_eq_zero.mpr h1
      have hm_Pg : P.eval (∑ a : Fin l, m a • g a) = 0 := by
        rw [map_sum]
        calc ∑ a : Fin l, P.eval (m a • g a)
            = ∑ a : Fin l, m a • P.eval (g a) :=
              Finset.sum_congr rfl fun a _ ↦ map_zsmul P.eval (m a) (g a)
          _ = P_bar.eval m := by simp [P_bar, P_base, SymmGAP.eval_apply, SymmGAP.gen_dilate]
          _ = 0 := hm_eval
      have hm_bound : ∀ a : Fin l, |(m a : ℝ)| ≤ 2 * (s : ℝ) * t_d * P_K.dims a := fun a ↦ by
        have h1 : |(m₁ a : ℝ)| ≤ (s : ℝ) * (t_d * P_K.dims a) := by
          simpa [P_bar, P_base, SymmGAP.dims_dilate] using abs_le.mpr (hm₁ a)
        have h2 : |(m₂ a : ℝ)| ≤ (s : ℝ) * (t_d * P_K.dims a) := by
          simpa [P_bar, P_base, SymmGAP.dims_dilate] using abs_le.mpr (hm₂ a)
        calc |(m a : ℝ)| = |(m₁ a : ℝ) - (m₂ a : ℝ)| := by simp [m]
          _ ≤ |(m₁ a : ℝ)| + |(m₂ a : ℝ)| := abs_sub _ _
          _ ≤ 2 * (s : ℝ) * t_d * P_K.dims a := by linarith
      let u : EuclideanSpace ℝ (Fin (r - d)) := P_K.eval m
      have hu_ne : u ≠ 0 := fun hu0 ↦ hm_ne (by
        have hcoeff := (Fintype.linearIndependent_iff.mp hP_K_li) (fun a ↦ (m a : ℝ))
          (by simpa [u, SymmGAP.eval_apply, Int.cast_smul_eq_zsmul] using hu0)
        ext a; exact Int.cast_eq_zero.mp (hcoeff a))
      have hu_lat : u ∈ SymmGAP.orthoProjLattice hli := by
        refine (SymmGAP.mem_orthoProjLattice_iff hli u).mpr ⟨∑ a : Fin l, m a • g a, ?_⟩
        rw [map_sum, map_sum]; simp only [u, SymmGAP.eval_apply]
        exact Finset.sum_congr rfl fun a _ ↦ by rw [map_zsmul, map_zsmul, hg a]
      have hu_U : u ∈ U_step r s • (SymmGAP.orthoProj hli ''
          {x : EuclideanSpace ℝ (Fin r) | ∀ i, |x i| ≤ P.dims i}) :=
        eval_mem_U_step_smul hr hs hd_lt hlr' hK_conv h0K hK_symm (fun a ↦ (hP_K_gen a).2)
          rfl ht_d_pos hP_K_dil_sub hm_bound
      obtain ⟨v_new, hv_new_proj, hv_new_bound⟩ := SymmGAP.exists_lift_orthoProj_le hli
        (U_step_nonneg r s) (M_seq_nonneg r s d) hv_bound hu_U hu_lat
      have hv_new_eval : P.eval v_new = 0 := by
        have heq := eval_eq_of_orthoProj_eq_sum P hv hli hg
          (by simpa [u, SymmGAP.eval_apply] using hv_new_proj)
        rw [heq]
        calc ∑ a : Fin l, m a • P.eval (g a)
            = P.eval (∑ a : Fin l, m a • g a) := by
                rw [map_sum]
                exact Finset.sum_congr rfl fun a _ ↦ (map_zsmul P.eval (m a) (g a)).symm
          _ = 0 := hm_Pg
      have hv_new_M : ∀ i : Fin r, |(v_new i : ℝ)| ≤ M_seq r s (d + 1) * P.dims i := fun i ↦
        (hv_new_bound i).trans (mul_le_mul_of_nonneg_right
          (U_step_add_le_M_seq_succ hr hd_lt.le) (P.dims_pos i).le)
      let v_next : Fin (d + 1) → (Fin r → ℤ) := Fin.snoc (α := fun _ ↦ (Fin r → ℤ)) v v_new
      have hv_snoc_eval : ∀ j : Fin (d + 1), P.eval (v_next j) = 0 := fun j ↦ by
        rcases Fin.eq_castSucc_or_eq_last j with ⟨j₀, rfl⟩ | rfl
        · dsimp only [v_next]; rw [Fin.snoc_castSucc]; exact hv j₀
        · dsimp only [v_next]; rw [Fin.snoc_last]; exact hv_new_eval
      have hv_snoc_bound : ∀ (j : Fin (d + 1)) (i : Fin r),
          |(v_next j i : ℝ)| ≤ M_seq r s (d + 1) * P.dims i := fun j i ↦ by
        rcases Fin.eq_castSucc_or_eq_last j with ⟨j₀, rfl⟩ | rfl
        · dsimp only [v_next]; rw [Fin.snoc_castSucc]
          exact (hv_bound j₀ i).trans (mul_le_mul_of_nonneg_right
            (M_seq_mono (by omega) (Nat.le_succ d)) (P.dims_pos i).le)
        · dsimp only [v_next]; rw [Fin.snoc_last]; exact hv_new_M i
      exact ih (d + 1) (by omega) v_next hv_snoc_eval
        (linearIndependent_snoc_toEuc hli (hv_new_proj.symm ▸ hu_ne)) hv_snoc_bound

end RankReduction

/-- **Tao--Vu proper rank-reduction theorem** with explicit constant $c_2 = 4$ (T. Tao and V. H.
Vu, *John-type theorems for generalized arithmetic progressions and iterated sumsets*, Adv. Math.
219(2) (2008), 428--449, Theorem 1.8): in any torsion-free additive commutative group $E$, every
symmetric GAP $P$ of rank $r$ and any dilation parameter $s \ge 1$ is contained in a symmetric GAP
$Q$ of rank $l \le r$ whose $s$-dilate $Q^s$ is proper and whose size satisfies
$\mathrm{size}(Q) \le \bigl(s (4 r)^{6 r}\bigr)^r \, \mathrm{size}(P)$. -/
theorem exists_proper_symmGAP_of_torsionFree :
    ∃ c₂ : ℝ, 1 ≤ c₂ ∧
      ∀ {E : Type*} [AddCommGroup E] [IsAddTorsionFree E]
        (r : ℕ) {s : ℕ} (hs : 0 < s) (P : SymmGAP E r),
        ∃ (l : ℕ) (Q : SymmGAP E l),
          l ≤ r ∧
          P.image ⊆ Q.image ∧
          (Q.dilate (Nat.cast_pos.mpr hs)).IsProper ∧
          (Q.size : ℝ) ≤ ((s : ℝ) * (c₂ * (r : ℝ)) ^ (6 * r)) ^ r * (P.size : ℝ) := by
  refine ⟨4, by norm_num, ?_⟩
  intro E _ _ r s hs P
  rcases r with _ | _ | r'
  · exact exists_proper_symmGAP_rank_zero hs P
  · exact exists_proper_symmGAP_rank_one hs P
  · exact rank_reduction_ind (by omega) hs P (r' + 2) 0 (Nat.zero_add _) Fin.elim0
      (fun j ↦ j.elim0) linearIndependent_empty_type (fun j _ ↦ j.elim0)

end ProbabilityTheory

end
