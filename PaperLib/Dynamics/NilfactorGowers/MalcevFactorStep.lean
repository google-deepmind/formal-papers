module

public import PaperLib.Dynamics.NilfactorGowers.MalcevVinogradov

/-!
# Quantitative Coordinate Dichotomy: Abelian Base Case and Reduction 3 (Case B2 Factorization)

This module defines the uniform coordinate equidistribution dichotomy predicate
`QuotientGroup.CoordDichotomyForDeg` for a fixed Malcev degree profile `deg : Fin d → ℕ`, proves
the Abelian base case (`d = 1` or `∀ r, deg r = 1`), proves a natural-number arithmetic-progression
pigeonhole lemma, and carries out the Reduction 3 (Case B2) Green-Tao factorization step that
drops the degree profile from `deg` to `basisDeg deg r_star` and pulls the resulting horizontal
character back to `[1, N]`.

## Main Results

* `QuotientGroup.CoordDichotomyForDeg`: quantitative coordinate nilmanifold equidistribution
  dichotomy for a fixed degree profile `deg : Fin d → ℕ`.
* `QuotientGroup.le_pow_nat_ceil_max`: universal constant-to-power absorption bound
  `K ≤ R ^ ⌈max K 1⌉₊` for `2 ≤ R`.
* `QuotientGroup.exists_coordDichotomy_abelian`: Abelian base case (`d = 1 ∨ ∀ r, deg r = 1`) via
  `torus_coord_dichotomy`.
* `QuotientGroup.avg_progression_pigeonhole_nat`: pigeonhole extracting a nonnegative shift
  `n₀ : ℕ` (`n₀ ≤ N`) with large progression average along `m ↦ n₀ + m * P`.
* `QuotientGroup.exists_case_B2_factor_step`: Case B2 factorization reduction pulling back the
  inductive hypothesis on `basisDeg deg r_star` to a horizontal character obstruction on `[1, N]`.
-/

open scoped BigOperators
open MeasureTheory AddCircle

@[expose] public section

namespace QuotientGroup

/-! ### Section 1: Dichotomy Predicate and Constant-to-Power Helper -/

/-- Quantitative coordinate nilmanifold equidistribution dichotomy for a fixed degree profile
`deg : Fin d → ℕ` and exponent `C : ℕ`. -/
def CoordDichotomyForDeg (s d : ℕ) (deg : Fin d → ℕ) (C : ℕ) : Prop :=
  1 ≤ C ∧
  ∀ (Q δ B L : ℝ) (N : ℕ) (c : Fin d → Fin d → Fin d → ℝ)
    (g : ℤ → Fin d → ℝ) (F : (Fin d → ℝ) → ℂ),
    IsCoordMalcev s d Q deg c →
    IsCoordLattice c →
    IsCoordPolySeq deg c g →
    0 < δ → δ ≤ 1 →
    1 ≤ N →
    0 ≤ B → 0 ≤ L →
    Continuous F →
    IsRightIntPeriodic c F →
    (∀ x, ‖F x‖ ≤ B) →
    IsLeftMalcevLip c L F →
    δ * (B + L) <
      ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (g (n : ℤ)) -
        ∫ u, F u ∂unitCubeMeasure d‖ →
    ∃ k : Fin d → ℤ, k ≠ 0 ∧ IsCoordHorizChar c k ∧
      (∀ r : Fin d, |(k r : ℝ)| ≤ (Q / δ) ^ C) ∧
      smoothnessNorm s N
        (fun n ↦ ((∑ r : Fin d, (k r : ℝ) * g n r : ℝ) : AddCircle (1 : ℝ))) ≤ (Q / δ) ^ C

theorem CoordDichotomyForDeg.one_le {s d C : ℕ} {deg : Fin d → ℕ}
    (h : CoordDichotomyForDeg s d deg C) : 1 ≤ C := h.1

theorem CoordDichotomyForDeg.apply {s d C : ℕ} {deg : Fin d → ℕ}
    (h : CoordDichotomyForDeg s d deg C) {Q δ B L : ℝ} {N : ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} {g : ℤ → Fin d → ℝ} {F : (Fin d → ℝ) → ℂ}
    (hc : IsCoordMalcev s d Q deg c) (hlat : IsCoordLattice c) (hg : IsCoordPolySeq deg c g)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hN : 1 ≤ N) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hF_cont : Continuous F) (hF_per : IsRightIntPeriodic c F) (hF_bd : ∀ x, ‖F x‖ ≤ B)
    (hF_lip : IsLeftMalcevLip c L F)
    (hfail : δ * (B + L) <
      ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (g (n : ℤ)) -
        ∫ u, F u ∂unitCubeMeasure d‖) :
    ∃ k : Fin d → ℤ, k ≠ 0 ∧ IsCoordHorizChar c k ∧
      (∀ r : Fin d, |(k r : ℝ)| ≤ (Q / δ) ^ C) ∧
      smoothnessNorm s N
        (fun n ↦ ((∑ r : Fin d, (k r : ℝ) * g n r : ℝ) : AddCircle (1 : ℝ))) ≤ (Q / δ) ^ C :=
  h.2 Q δ B L N c g F hc hlat hg hδ0 hδ1 hN hB hL hF_cont hF_per hF_bd hF_lip hfail

/-- Universal constant-to-power absorption: every constant `K : ℝ` is bounded by `R ^ ⌈max K 1⌉₊`
whenever `2 ≤ R`. -/
theorem le_pow_nat_ceil_max {K R : ℝ} (hR : 2 ≤ R) :
    K ≤ R ^ Nat.ceil (max K 1) := by
  let n : ℕ := Nat.ceil (max K 1)
  have h1 : K ≤ (n : ℝ) := (le_max_left K 1).trans (Nat.le_ceil _)
  have h2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
  exact h1.trans (h2.trans (pow_le_pow_left₀ (by norm_num) hR n))

theorem smoothnessNorm_sum_le {ι : Type*} (s N : ℕ) (t : Finset ι)
    (f : ι → ℤ → AddCircle (1 : ℝ)) :
    smoothnessNorm s N (fun n ↦ ∑ i ∈ t, f i n) ≤ ∑ i ∈ t, smoothnessNorm s N (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [smoothnessNorm_le_iff le_rfl]
    intro j hj
    have h0 : iterFwdDiff j (fun _ : ℤ ↦ (0 : AddCircle (1 : ℝ))) 0 = 0 :=
      iterFwdDiff_const j (Finset.mem_Icc.mp hj).1 0 0
    rw [h0, norm_zero, mul_zero]
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (smoothnessNorm_add_le s N (f a) (fun n ↦ ∑ i ∈ t, f i n)).trans
      (add_le_add le_rfl ih)

/-! ### Section 2: Abelian Base Case (`d = 1` or `∀ r, deg r = 1`) -/

/-- Abelian base case: when `d = 1` or every coordinate has degree `1`, the Lie bracket vanishes
identically, `malcevMul c` is coordinatewise addition, and `torus_coord_dichotomy` yields
`CoordDichotomyForDeg s d deg C`. -/
theorem exists_coordDichotomy_abelian {s d : ℕ} (hs : 1 ≤ s) (hd : 1 ≤ d)
    (deg : Fin d → ℕ) (hab : d = 1 ∨ ∀ r : Fin d, deg r = 1) :
    ∃ C : ℕ, CoordDichotomyForDeg s d deg C := by
  obtain ⟨C, hC1, htor⟩ := torus_coord_dichotomy hs hd
  refine ⟨C, hC1, fun Q δ B L N c g F hc _hlat hg hδ0 hδ1 hN hB hL hF_cont hF_per hF_bd
      hF_lip hfail ↦ ?_⟩
  have hc0 : ∀ i j r : Fin d, c i j r = 0 := by
    intro i j r
    rcases hab with rfl | hdeg1
    · exact hc.strict i j r (by omega)
    · by_contra hne
      have hgr := hc.graded i j r hne
      rw [hdeg1 i, hdeg1 j, hdeg1 r] at hgr
      omega
  have hmul_add (x y : Fin d → ℝ) : malcevMul c x y = fun r ↦ x r + y r := by
    funext r
    have hchar : IsCoordHorizChar c (Pi.single r (1 : ℤ)) := fun i j ↦ by
      simp [hc0]
    have h := sum_mul_malcevMul_of_isCoordHorizChar (A := ℝ) hc.strict hchar x y
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
    have hsum (v : Fin d → ℝ) : ∑ a : Fin d, ((Pi.single r (1 : ℤ) : Fin d → ℤ) a : ℝ) * v a =
        v r := by
      rw [Finset.sum_eq_single r]
      · simp
      · intro a _ ha; simp [Pi.single_eq_of_ne ha]
      · intro hr; exact absurd (Finset.mem_univ _) hr
    rw [hsum, hsum, hsum] at h
    exact h
  have hF_per_add : ∀ x (k : Fin d → ℤ), F (fun r ↦ x r + (k r : ℝ)) = F x := by
    intro x k
    have := hF_per x k
    rwa [hmul_add] at this
  have hF_lip_tor : ∀ x y : Fin d → ℝ,
      ‖F x - F y‖ ≤ L * ∑ r : Fin d, ‖((x r - y r : ℝ) : AddCircle (1 : ℝ))‖ := by
    intro x y
    let m : Fin d → ℤ := fun r ↦ round (x r - y r)
    let ε : Fin d → ℝ := fun r ↦ (x r - y r) - (m r : ℝ)
    have hx_eq : x = fun r ↦ (malcevMul c ε y) r + (m r : ℝ) := by
      funext r
      rw [hmul_add]
      dsimp only [ε, m]
      ring
    have hFx : F x = F (malcevMul c ε y) := by
      conv_lhs => rw [hx_eq]
      exact hF_per_add (malcevMul c ε y) m
    rw [hFx]
    refine (hF_lip ε y).trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) hL)
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [AddCircle.norm_eq]
    simp only [inv_one, one_mul, mul_one, ε, m]
  obtain ⟨Pg, hPg_deg, hPg_ev⟩ := hg
  have hcoeff_ex (r : Fin d) :
      ∃ a : ℕ → ℝ, ∀ n : ℤ,
        (Pg r).eval (n : ℝ) = ∑ j ∈ Finset.range (s + 1), ((Ring.choose n j : ℤ) : ℝ) * a j :=
    exists_binom_coeffs_of_natDegree_le ((hPg_deg r).2.trans (hc.2.2.2.2.1 r).2)
  choose a ha using hcoeff_ex
  have hg_eq (n : ℤ) : g n = fun r ↦
      ∑ j ∈ Finset.range (s + 1), ((Ring.choose n j : ℤ) : ℝ) * a r j := by
    funext r
    rw [congrFun (hPg_ev n) r, ha r n]
  have hfail_tor : δ * (B + L) <
      ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
          F (fun r ↦ ∑ j ∈ Finset.range (s + 1),
            ((Ring.choose (n : ℤ) j : ℤ) : ℝ) * a r j) -
        ∫ u, F u ∂unitCubeMeasure d‖ := by
    simpa only [← hg_eq] using hfail
  obtain ⟨k, hk_ne, hk_bd, hk_sm⟩ :=
    htor δ hδ0 hδ1 N hN a F B L hB hL hF_cont hF_per_add hF_bd hF_lip_tor hfail_tor
  have hdiv_le : 2 / δ ≤ Q / δ := div_le_div_of_nonneg_right hc.2.2.1 hδ0.le
  have hpow_le : (2 / δ) ^ C ≤ (Q / δ) ^ C :=
    pow_le_pow_left₀ (by positivity) hdiv_le C
  refine ⟨k, hk_ne, fun i j ↦ by simp [hc0], fun r ↦ ?_, ?_⟩
  · have habs : |(k r : ℝ)| = ((k r).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs]
    exact (hk_bd r).trans hpow_le
  · have hfun : (fun n : ℤ ↦ ((∑ r : Fin d, (k r : ℝ) * g n r : ℝ) : AddCircle (1 : ℝ))) =
        fun n : ℤ ↦ ((∑ r : Fin d, (k r : ℝ) *
          ∑ j ∈ Finset.range (s + 1), ((Ring.choose n j : ℤ) : ℝ) * a r j : ℝ) :
            AddCircle (1 : ℝ)) := by
      funext n; simp_rw [hg_eq n]
    rw [hfun]
    exact hk_sm.trans hpow_le

/-! ### Section 3: Nonnegative Arithmetic-Progression Pigeonhole -/

/-- Natural-number arithmetic-progression pigeonhole: if a 1-bounded sequence `f : ℤ → ℂ` has
average `> δ` on `[1, N]` and `P * N' ≤ δ * N / 16`, then there exists a nonnegative starting
point `n₀ : ℕ` with `n₀ ≤ N` such that the average of `f (n₀ + m * P)` over `m ∈ [1, N']` has
norm at least `(3 / 4) * δ`. -/
theorem avg_progression_pigeonhole_nat {N P N' : ℕ} {δ : ℝ} (hP1 : 1 ≤ P) (hN'1 : 1 ≤ N')
    (hδ0 : 0 < δ) (hPN' : ((P * N' : ℕ) : ℝ) ≤ δ * (N : ℝ) / 16)
    (f : ℤ → ℂ) (hf_bd : ∀ n : ℤ, ‖f n‖ ≤ 1)
    (havg : δ < ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f (n : ℤ)‖) :
    ∃ n₀ : ℕ, n₀ ≤ N ∧
      (3 / 4) * δ ≤ ‖(N' : ℂ)⁻¹ * ∑ m ∈ Finset.Icc 1 N', f ((n₀ : ℤ) + (m : ℤ) * (P : ℤ))‖ := by
  set L : ℕ := P * N'
  have hL1 : 1 ≤ L := Nat.mul_pos hP1 hN'1
  have hN_pos_nat : 1 ≤ N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    rw [hN0, Nat.cast_zero, mul_zero, zero_div] at hPN'
    have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN'_pos : (0 : ℝ) < (N' : ℝ) := by positivity
  have havg_sum : δ * (N : ℝ) < ‖∑ n ∈ Finset.Icc 1 N, f (n : ℤ)‖ := by
    rw [norm_mul, norm_inv, Complex.norm_natCast] at havg
    have := (lt_inv_mul_iff₀ hN_pos).mp havg
    linarith
  have hsum_le_N : ‖∑ n ∈ Finset.Icc 1 N, f (n : ℤ)‖ ≤ (N : ℝ) := by
    calc ‖∑ n ∈ Finset.Icc 1 N, f (n : ℤ)‖
      _ ≤ ∑ n ∈ Finset.Icc 1 N, ‖f (n : ℤ)‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ hf_bd _
      _ = (N : ℝ) := by rw [Finset.sum_const, Nat.card_Icc]; simp
  have hδ_lt_one : δ < 1 := by nlinarith
  have h16L_le_N : 16 * L ≤ N := by
    have hR : ((16 * L : ℕ) : ℝ) ≤ (N : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      nlinarith
    exact_mod_cast hR
  set T : ℕ := N / L
  have hT_ge16 : 16 ≤ T := (Nat.le_div_iff_mul_le hL1).mpr (by omega)
  have hTL_le : T * L ≤ N := Nat.div_mul_le_self N L
  have hrem_lt : N - T * L < L := by
    have hmod := Nat.mod_lt N hL1
    have hdm : T * L + N % L = N := by
      have h1 := Nat.div_add_mod N L
      have h2 : L * (N / L) = T * L := Nat.mul_comm L (N / L)
      linarith
    omega
  have hL_lt_TL : L < T * L := by nlinarith
  let I₁ : Finset ℕ := Finset.Icc 1 L
  let I₂ : Finset ℕ := Finset.Icc (L + 1) (T * L)
  let I₃ : Finset ℕ := Finset.Icc (T * L + 1) N
  have hdisj12 : Disjoint I₁ I₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (Finset.mem_Icc.mp hx1).2
    have h2 := (Finset.mem_Icc.mp hx2).1
    omega
  have hu12 : I₁ ∪ I₂ = Finset.Icc 1 (T * L) := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc, I₁, I₂]; omega
  have hdisj123 : Disjoint (I₁ ∪ I₂) I₃ := by
    rw [hu12, Finset.disjoint_left]
    intro x hx1 hx3
    have h1 := (Finset.mem_Icc.mp hx1).2
    have h3 := (Finset.mem_Icc.mp hx3).1
    omega
  have hu123 : (I₁ ∪ I₂) ∪ I₃ = Finset.Icc 1 N := by
    rw [hu12]; ext x; simp only [Finset.mem_union, Finset.mem_Icc, I₃]; omega
  have hsum_split : ∑ n ∈ Finset.Icc 1 N, f (n : ℤ) =
      (∑ n ∈ I₁, f (n : ℤ)) + (∑ n ∈ I₂, f (n : ℤ)) + (∑ n ∈ I₃, f (n : ℤ)) := by
    rw [← hu123, Finset.sum_union hdisj123, Finset.sum_union hdisj12]
  have hI₁_bd : ‖∑ n ∈ I₁, f (n : ℤ)‖ ≤ δ * (N : ℝ) / 16 := by
    calc ‖∑ n ∈ I₁, f (n : ℤ)‖
      _ ≤ ∑ n ∈ I₁, ‖f (n : ℤ)‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ I₁, (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ hf_bd _
      _ = (L : ℝ) := by rw [Finset.sum_const, Nat.card_Icc]; simp
      _ ≤ δ * (N : ℝ) / 16 := hPN'
  have hI₃_bd : ‖∑ n ∈ I₃, f (n : ℤ)‖ ≤ δ * (N : ℝ) / 16 := by
    calc ‖∑ n ∈ I₃, f (n : ℤ)‖
      _ ≤ ∑ n ∈ I₃, ‖f (n : ℤ)‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ I₃, (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ hf_bd _
      _ = (I₃.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (L : ℝ) := by
          have hcard : I₃.card ≤ L := by
            dsimp only [I₃]; rw [Nat.card_Icc]; omega
          exact_mod_cast hcard
      _ ≤ δ * (N : ℝ) / 16 := hPN'
  have hI₂_lb : (7 / 8) * δ * (N : ℝ) < ‖∑ n ∈ I₂, f (n : ℤ)‖ := by
    have htri : ‖∑ n ∈ Finset.Icc 1 N, f (n : ℤ)‖ ≤
        ‖∑ n ∈ I₁, f (n : ℤ)‖ + ‖∑ n ∈ I₂, f (n : ℤ)‖ + ‖∑ n ∈ I₃, f (n : ℤ)‖ := by
      rw [hsum_split]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith
  let n₀Of : ℕ × ℕ → ℕ := fun p ↦ p.1 * L + p.2 + 1 - P
  have hI₂_eq : ∑ n ∈ I₂, f (n : ℤ) =
      ∑ p ∈ Finset.Ico 1 T ×ˢ Finset.range P,
        ∑ m ∈ Finset.Icc 1 N', f ((n₀Of p : ℤ) + (m : ℤ) * (P : ℤ)) := by
    rw [Finset.sum_sigma']
    symm
    refine Finset.sum_bij (fun x _ ↦ n₀Of x.1 + x.2 * P) ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hp, hm⟩
      rcases Finset.mem_product.mp hp with ⟨hb, hr⟩
      have hbb := Finset.mem_Ico.mp hb
      have hrb := Finset.mem_range.mp hr
      have hmb := Finset.mem_Icc.mp hm
      have hP_le : P ≤ x.1.1 * L := by
        have h1 : 1 * P ≤ x.1.1 * (P * N') :=
          Nat.mul_le_mul hbb.1 (Nat.le_mul_of_pos_right P hN'1)
        simpa [L] using h1
      have hval : n₀Of x.1 + x.2 * P = x.1.1 * L + (x.2 - 1) * P + x.1.2 + 1 := by
        dsimp only [n₀Of]
        have hmP : x.2 * P = P + (x.2 - 1) * P := by
          rcases Nat.exists_eq_add_of_le' hmb.1 with ⟨k, hk⟩
          rw [hk, Nat.add_sub_cancel]; ring
        omega
      rw [hval]
      refine Finset.mem_Icc.mpr ⟨by nlinarith, ?_⟩
      have hq_lt : (x.2 - 1) * P + x.1.2 < L := by
        have h1 : (x.2 - 1) * P + x.1.2 < (x.2 - 1) * P + P := by omega
        have h2 : (x.2 - 1) * P + P = x.2 * P := by
          rcases Nat.exists_eq_add_of_le' hmb.1 with ⟨k, hk⟩
          rw [hk, Nat.add_sub_cancel]; ring
        have h3 : x.2 * P ≤ N' * P := Nat.mul_le_mul_right P hmb.2
        have h4 : N' * P = L := Nat.mul_comm N' P
        omega
      have hb_le : x.1.1 + 1 ≤ T := hbb.2
      have hmul_le : (x.1.1 + 1) * L ≤ T * L := Nat.mul_le_mul_right L hb_le
      nlinarith
    · intro x₁ hx₁ x₂ hx₂ heq
      rcases Finset.mem_sigma.mp hx₁ with ⟨hp₁, hm₁⟩
      rcases Finset.mem_product.mp hp₁ with ⟨hb₁, hr₁⟩
      rcases Finset.mem_sigma.mp hx₂ with ⟨hp₂, hm₂⟩
      rcases Finset.mem_product.mp hp₂ with ⟨hb₂, hr₂⟩
      have hbb₁ := Finset.mem_Ico.mp hb₁; have hrb₁ := Finset.mem_range.mp hr₁
      have hmb₁ := Finset.mem_Icc.mp hm₁
      have hbb₂ := Finset.mem_Ico.mp hb₂; have hrb₂ := Finset.mem_range.mp hr₂
      have hmb₂ := Finset.mem_Icc.mp hm₂
      have hnorm (b r m : ℕ) (hb : 1 ≤ b) (hm : 1 ≤ m) :
          (b * L + r + 1 - P) + m * P = b * L + ((m - 1) * P + r) + 1 := by
        have hP_le : P ≤ b * L := by
          have h1 : 1 * P ≤ b * (P * N') := Nat.mul_le_mul hb (Nat.le_mul_of_pos_right P hN'1)
          simpa [L] using h1
        have hmP : m * P = P + (m - 1) * P := by
          rcases Nat.exists_eq_add_of_le' hm with ⟨k, hk⟩
          rw [hk, Nat.add_sub_cancel]; ring
        omega
      dsimp only [n₀Of] at heq
      rw [hnorm x₁.1.1 x₁.1.2 x₁.2 hbb₁.1 hmb₁.1,
        hnorm x₂.1.1 x₂.1.2 x₂.2 hbb₂.1 hmb₂.1] at heq
      have heq' : x₁.1.1 * L + ((x₁.2 - 1) * P + x₁.1.2) =
          x₂.1.1 * L + ((x₂.2 - 1) * P + x₂.1.2) := by omega
      have hq₁ : (x₁.2 - 1) * P + x₁.1.2 < L := by
        have h1 : (x₁.2 - 1) * P + P = x₁.2 * P := by
          rcases Nat.exists_eq_add_of_le' hmb₁.1 with ⟨k, hk⟩
          rw [hk, Nat.add_sub_cancel]; ring
        have h2 : x₁.2 * P ≤ N' * P := Nat.mul_le_mul_right P hmb₁.2
        have h3 : N' * P = L := Nat.mul_comm N' P
        omega
      have hq₂ : (x₂.2 - 1) * P + x₂.1.2 < L := by
        have h1 : (x₂.2 - 1) * P + P = x₂.2 * P := by
          rcases Nat.exists_eq_add_of_le' hmb₂.1 with ⟨k, hk⟩
          rw [hk, Nat.add_sub_cancel]; ring
        have h2 : x₂.2 * P ≤ N' * P := Nat.mul_le_mul_right P hmb₂.2
        have h3 : N' * P = L := Nat.mul_comm N' P
        omega
      have hb_eq : x₁.1.1 = x₂.1.1 := by
        have h1 := congrArg (· / L) heq'
        rw [Nat.mul_comm x₁.1.1 L, Nat.mul_comm x₂.1.1 L, Nat.mul_add_div hL1,
          Nat.mul_add_div hL1, Nat.div_eq_of_lt hq₁, Nat.div_eq_of_lt hq₂,
          add_zero, add_zero] at h1
        exact h1
      have hq_eq : (x₁.2 - 1) * P + x₁.1.2 = (x₂.2 - 1) * P + x₂.1.2 := by
        rw [hb_eq] at heq'; omega
      have hm_sub_eq : x₁.2 - 1 = x₂.2 - 1 := by
        have h1 := congrArg (· / P) hq_eq
        rw [Nat.mul_comm (x₁.2 - 1) P, Nat.mul_comm (x₂.2 - 1) P, Nat.mul_add_div hP1,
          Nat.mul_add_div hP1, Nat.div_eq_of_lt hrb₁, Nat.div_eq_of_lt hrb₂,
          add_zero, add_zero] at h1
        exact h1
      have hr_eq : x₁.1.2 = x₂.1.2 := by rw [hm_sub_eq] at hq_eq; omega
      have hm_eq : x₁.2 = x₂.2 := by omega
      cases x₁ with | mk p₁ m₁ =>
      cases x₂ with | mk p₂ m₂ =>
      cases p₁ with | mk b₁ r₁ =>
      cases p₂ with | mk b₂ r₂ =>
      simp only at hb_eq hr_eq hm_eq
      subst hb_eq; subst hr_eq; subst hm_eq; rfl
    · intro n hn
      have hnb := Finset.mem_Icc.mp hn
      let b : ℕ := (n - 1) / L
      let q : ℕ := (n - 1) % L
      let m : ℕ := q / P + 1
      let r : ℕ := q % P
      have hb_ge1 : 1 ≤ b := (Nat.le_div_iff_mul_le hL1).mpr (by omega)
      have hb_ltT : b < T := (Nat.div_lt_iff_lt_mul hL1).mpr (by omega)
      have hq_ltL : q < L := Nat.mod_lt (n - 1) hL1
      have hr_ltP : r < P := Nat.mod_lt q hP1
      have hm_ge1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
      have hm_leN' : m ≤ N' := by
        have hdiv : q / P < N' := (Nat.div_lt_iff_lt_mul hP1).mpr (by
          have : N' * P = L := Nat.mul_comm N' P; omega)
        dsimp only [m]; omega
      refine ⟨⟨(b, r), m⟩, Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Ico.mpr ⟨hb_ge1, hb_ltT⟩, Finset.mem_range.mpr hr_ltP⟩,
        Finset.mem_Icc.mpr ⟨hm_ge1, hm_leN'⟩⟩, ?_⟩
      have hP_le : P ≤ b * L := by
        have h1 : 1 * P ≤ b * (P * N') := Nat.mul_le_mul hb_ge1 (Nat.le_mul_of_pos_right P hN'1)
        simpa [L] using h1
      have hdm1 : L * b + q = n - 1 := Nat.div_add_mod (n - 1) L
      have hdm2 : P * (q / P) + r = q := Nat.div_add_mod q P
      dsimp only [n₀Of, m]
      have h1 : L * b = b * L := Nat.mul_comm L b
      have h2 : (q / P + 1) * P = P * (q / P) + P := by ring
      omega
    · intro x _
      congr 1
  by_contra hno
  push Not at hno
  have hbound : ‖∑ n ∈ I₂, f (n : ℤ)‖ ≤ (3 / 4) * δ * (N : ℝ) := by
    rw [hI₂_eq]
    calc ‖∑ p ∈ Finset.Ico 1 T ×ˢ Finset.range P,
            ∑ m ∈ Finset.Icc 1 N', f ((n₀Of p : ℤ) + (m : ℤ) * (P : ℤ))‖
      _ ≤ ∑ p ∈ Finset.Ico 1 T ×ˢ Finset.range P,
            ‖∑ m ∈ Finset.Icc 1 N', f ((n₀Of p : ℤ) + (m : ℤ) * (P : ℤ))‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ Finset.Ico 1 T ×ˢ Finset.range P, ((3 / 4) * δ * (N' : ℝ)) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          rcases Finset.mem_product.mp hp with ⟨hb, hr⟩
          have hbb := Finset.mem_Ico.mp hb
          have hrb := Finset.mem_range.mp hr
          have hn₀_le : n₀Of p ≤ N := by
            dsimp only [n₀Of]
            have h1 : p.1 * L ≤ T * L := Nat.mul_le_mul_right L hbb.2.le
            omega
          have hlt := hno (n₀Of p) hn₀_le
          rw [norm_mul, norm_inv, Complex.norm_natCast] at hlt
          have hlt' := (inv_mul_lt_iff₀ hN'_pos).mp hlt
          linarith
      _ = (((Finset.Ico 1 T ×ˢ Finset.range P).card : ℕ) : ℝ) * ((3 / 4) * δ * (N' : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (3 / 4) * δ * (N : ℝ) := by
          have hcard : (Finset.Ico 1 T ×ˢ Finset.range P).card * N' ≤ N := by
            rw [Finset.card_product, Nat.card_Ico, Finset.card_range]
            have h1 : (T - 1) * P * N' = (T - 1) * L := by dsimp only [L]; ring
            have h2 : (T - 1) * L ≤ T * L := Nat.mul_le_mul_right L (Nat.sub_le T 1)
            omega
          have hcardR :
              (((Finset.Ico 1 T ×ˢ Finset.range P).card : ℕ) : ℝ) * (N' : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast hcard
          nlinarith
  linarith

/-! ### Section 4: Reduction 3 (Case B2 Green-Tao Factorization Step) -/

/-- **Reduction 3 (Case B2 Factorization Step)**: given a nonzero coordinate horizontal character
`m` with maximal support index `r_star` (`2 ≤ deg r_star`), simultaneous rational approximations
to the binomial coefficients `β 2, ..., β (deg r_star)` of `∑ i, m i * g n i`, and the inductive
hypothesis `CoordDichotomyForDeg s d (basisDeg deg r_star) C_ih`, extracts a nonzero coordinate
horizontal character `k` for `c` with polynomial bounds in the master complexity parameter `R`. -/
theorem exists_case_B2_factor_step {s d C_ih : ℕ} (hs : 1 ≤ s)
    {deg : Fin d → ℕ} (r_star : Fin d)
    (hih : CoordDichotomyForDeg s d (basisDeg deg r_star) C_ih) :
    ∃ C_out : ℕ, 1 ≤ C_out ∧
      ∀ {Q δ_F L M_m M_ap R : ℝ} {N q_tot : ℕ}
        {c : Fin d → Fin d → Fin d → ℝ} {g : ℤ → Fin d → ℝ} {F : (Fin d → ℝ) → ℂ}
        {m : Fin d → ℤ} {β : ℕ → ℝ} {a : ℕ → ℤ},
        IsCoordMalcev s d Q deg c →
        IsCoordLattice c →
        IsCoordPolySeq deg c g →
        Continuous F →
        IsRightIntPeriodic c F →
        (∀ x, ‖F x‖ ≤ 1) →
        ∫ u, F u ∂unitCubeMeasure d = 0 →
        IsLeftMalcevLip c L F →
        IsCoordHorizChar c m →
        m r_star ≠ 0 →
        (∀ i : Fin d, r_star < i → m i = 0) →
        2 ≤ deg r_star →
        (∀ n : ℤ, ∑ i : Fin d, (m i : ℝ) * g n i =
          ∑ j ∈ Finset.range (deg r_star + 1), ((Ring.choose n j : ℤ) : ℝ) * β j) →
        0 < δ_F → δ_F ≤ 1 →
        1 ≤ N →
        1 ≤ L →
        1 ≤ M_m → (∀ i : Fin d, |(m i : ℝ)| ≤ M_m) →
        1 ≤ q_tot → 1 ≤ M_ap →
        2 ≤ R → Q ≤ R → 1 / δ_F ≤ R → L ≤ R → M_m ≤ R → (q_tot : ℝ) ≤ R → M_ap ≤ R →
        (∀ j ∈ Finset.Icc 2 (deg r_star),
          |β j - (a j : ℝ) / (q_tot : ℝ)| ≤ M_ap / (N : ℝ) ^ j) →
        δ_F < ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (g (n : ℤ))‖ →
        ∃ k : Fin d → ℤ, k ≠ 0 ∧ IsCoordHorizChar c k ∧
          (∀ r : Fin d, |(k r : ℝ)| ≤ R ^ C_out) ∧
          smoothnessNorm s N
            (fun n ↦ ((∑ r : Fin d, (k r : ℝ) * g n r : ℝ) : AddCircle (1 : ℝ))) ≤
              R ^ C_out := by
  obtain ⟨C_bp, hC_bp1, E_bp, hbp_lip⟩ := exists_basisPhiInv_leftMalcevLip d
  let E_fac : ℕ := Nat.ceil (max (s.factorial : ℝ) 1)
  let E_P : ℕ := E_fac + 2
  let E_16s2 : ℕ := Nat.ceil (max (16 * (s : ℝ) ^ 2) 1)
  let E_eta : ℕ := E_16s2 + 3
  let E_3bch : ℕ := Nat.ceil (max (3 * (bchIntScale d : ℝ)) 1)
  let E_Q' : ℕ := E_3bch + d ^ 3 + 3
  let E_Lconst : ℕ := Nat.ceil (max (3 + C_bp) 1)
  let E_L' : ℕ := E_Lconst + 1 + E_bp * (d ^ 3 + 2)
  let E_ratio : ℕ := E_Q' + 2 + E_L'
  let E_ih : ℕ := E_ratio * C_ih
  let E_bch : ℕ := Nat.ceil (max (bchIntScale d : ℝ) 1)
  let E_term1 : ℕ := E_bch + d ^ 3 + 2 + E_ih
  let E_sconst : ℕ := Nat.ceil (max ((s : ℝ) * (2 : ℝ) ^ s * ((s + 1 : ℝ) ^ (s + 1))) 1)
  let E_term2 : ℕ := E_sconst + E_ih + 1
  let E_prog : ℕ := 1 + max E_term1 E_term2
  let E_pb1 : ℕ := Nat.ceil (max ((s + 1 : ℝ) * ((s + 2 : ℝ) ^ s)) 1)
  let E_pb2 : ℕ := Nat.ceil (max (4 * ((s : ℝ) + 1)) 1)
  let E_pb : ℕ := E_pb1 + s * (1 + E_P + E_eta) + s * (2 * s + 1) * (E_pb2 + E_P) + E_prog
  let E_smallN : ℕ := s * (E_P + E_eta)
  let E_k : ℕ := s * s * E_P + 2 + E_ih
  let C_out : ℕ := max 1 (max E_smallN (max E_k E_pb))
  refine ⟨C_out, le_max_left _ _, fun {Q δ_F L M_m M_ap R N q_tot c g F m β a} hc hlat hg
      hF_cont hF_per hF_bd hF_int hF_lip hm hm_r hmax_r hdeg_r2 hGm hδF0 hδF1 hN1 hL1 hMm1
      hm_bd hq1 hMap1 hR2 hQR hδR hLR hMmR hqR hMapR happrox havg ↦ ?_⟩
  have hR1 : 1 ≤ R := by linarith
  have hR_pos : 0 < R := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hQ1 : 1 ≤ Q := by linarith [hc.2.2.1]
  have hmr_abs : ((m r_star).natAbs : ℝ) = |(m r_star : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hmr_pos_nat : 1 ≤ (m r_star).natAbs := Int.natAbs_pos.mpr hm_r
  have hmr_ge1 : (1 : ℝ) ≤ |(m r_star : ℝ)| := by
    rw [← hmr_abs]; exact_mod_cast hmr_pos_nat
  have hmr_ne : (m r_star : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm_r
  have hmr_le_R : ((m r_star).natAbs : ℝ) ≤ R := by
    rw [hmr_abs]; exact (hm_bd r_star).trans hMmR
  obtain ⟨D_c, hDc1, hDc_le_Q, hDc_int⟩ := exists_common_den_c hc
  have hDc_le_R : (D_c : ℝ) ≤ R ^ (d ^ 3) :=
    hDc_le_Q.trans (pow_le_pow_left₀ (by positivity) hQR _)
  let d_star : ℕ := deg r_star
  have hd_star_le_s : d_star ≤ s := (hc.2.2.2.2.1 r_star).2
  let D_div : ℕ := q_tot * (m r_star).natAbs
  have hD_div1 : 1 ≤ D_div := Nat.mul_pos hq1 hmr_pos_nat
  let P : ℕ := d_star.factorial * D_div
  have hP1 : 1 ≤ P := Nat.mul_pos (Nat.factorial_pos d_star) hD_div1
  have hP_pos : (0 : ℝ) < (P : ℝ) := by positivity
  have hP_le_R : (P : ℝ) ≤ R ^ E_P := by
    have hfac_le : (d_star.factorial : ℝ) ≤ R ^ E_fac := by
      have h1 : (d_star.factorial : ℝ) ≤ (s.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le hd_star_le_s
      exact h1.trans (le_pow_nat_ceil_max hR2)
    have hD_le : (D_div : ℝ) ≤ R ^ 2 := by
      dsimp only [D_div]; rw [Nat.cast_mul, sq]
      exact mul_le_mul hqR hmr_le_R (Nat.cast_nonneg _) hR_pos.le
    dsimp only [P, E_P]; rw [Nat.cast_mul, pow_add]
    exact mul_le_mul hfac_le hD_le (Nat.cast_nonneg _) (by positivity)
  let η : ℝ := δ_F / (16 * L * (s : ℝ) ^ 2 * M_ap)
  have hsR1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hs2_ge1 : (1 : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith
  have hden_pos : 0 < 16 * L * (s : ℝ) ^ 2 * M_ap := by positivity
  have hη_pos : 0 < η := div_pos hδF0 hden_pos
  have hη_le_δ16 : η ≤ δ_F / 16 := by
    dsimp only [η]
    refine div_le_div_of_nonneg_left hδF0.le (by norm_num) ?_
    have h1 : (1 : ℝ) ≤ L * (s : ℝ) ^ 2 * M_ap :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hL1 hs2_ge1) hMap1
    linarith
  have hη_le1 : η ≤ 1 := hη_le_δ16.trans (by linarith)
  have hη_inv_le : 1 / η ≤ R ^ E_eta := by
    have heq : 1 / η = (16 * (s : ℝ) ^ 2) * (L * M_ap * (1 / δ_F)) := by
      dsimp only [η]; field_simp [hδF0.ne', hden_pos.ne']
    rw [heq]
    have h1 : 16 * (s : ℝ) ^ 2 ≤ R ^ E_16s2 := le_pow_nat_ceil_max hR2
    have h2 : L * M_ap * (1 / δ_F) ≤ R ^ 3 := by
      calc L * M_ap * (1 / δ_F) ≤ R * R * R :=
            mul_le_mul (mul_le_mul hLR hMapR (by positivity) hR_pos.le) hδR
              (by positivity) (by positivity)
        _ = R ^ 3 := by ring
    dsimp only [E_eta]; rw [pow_add]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  let N' : ℕ := Nat.floor (η * (N : ℝ) / (P : ℝ))
  by_cases hN'0 : N' = 0
  · have hN_lt : (N : ℝ) < R ^ (E_P + E_eta) := by
      have hfl : η * (N : ℝ) / (P : ℝ) < 1 :=
        (Nat.floor_eq_zero).mp hN'0
      have hlt1 : η * (N : ℝ) < (P : ℝ) := (div_lt_one hP_pos).mp hfl
      have hlt2 : (N : ℝ) < (P : ℝ) * (1 / η) := by
        have := (lt_div_iff₀' hη_pos).mpr hlt1
        simpa [div_eq_mul_inv] using this
      have hle3 : (P : ℝ) * (1 / η) ≤ R ^ (E_P + E_eta) := by
        rw [pow_add]
        exact mul_le_mul hP_le_R hη_inv_le (by positivity) (by positivity)
      linarith
    obtain ⟨k, hk_ne, hk_char, hk_bd, hk_sm⟩ := small_N_coord_obstruction hc hN1 g
    have hE_le : E_smallN ≤ C_out :=
      (le_max_left E_smallN _).trans (le_max_right 1 _)
    refine ⟨k, hk_ne, hk_char, fun r ↦ (hk_bd r).trans (one_le_pow₀ hR1), ?_⟩
    calc smoothnessNorm s N _ ≤ (N : ℝ) ^ s := hk_sm
      _ ≤ (R ^ (E_P + E_eta)) ^ s := pow_le_pow_left₀ (Nat.cast_nonneg N) hN_lt.le s
      _ = R ^ E_smallN := by dsimp only [E_smallN]; rw [← pow_mul, mul_comm]
      _ ≤ R ^ C_out := pow_le_pow_right₀ hR1 hE_le
  · have hN'1 : 1 ≤ N' := Nat.pos_of_ne_zero hN'0
    have hN'_pos : (0 : ℝ) < (N' : ℝ) := by positivity
    have hPN'_le_ηN : ((P * N' : ℕ) : ℝ) ≤ η * (N : ℝ) := by
      rw [Nat.cast_mul]
      have hfl : (N' : ℝ) ≤ η * (N : ℝ) / (P : ℝ) := Nat.floor_le (by positivity)
      have := (le_div_iff₀' hP_pos).mp hfl
      linarith
    have hPN'_le_δN : ((P * N' : ℕ) : ℝ) ≤ δ_F * (N : ℝ) / 16 :=
      hPN'_le_ηN.trans (by
        have := mul_le_mul_of_nonneg_right hη_le_δ16 hN_pos.le
        linarith)
    have hPN'_nat : P * N' ≤ N := by
      have hR_le : ((P * N' : ℕ) : ℝ) ≤ (N : ℝ) :=
        hPN'_le_ηN.trans (mul_le_of_le_one_left hN_pos.le hη_le1)
      exact_mod_cast hR_le
    have hN'_le_N : N' ≤ N := (Nat.le_mul_of_pos_left N' hP1).trans hPN'_nat
    have hratio_N : (N : ℝ) / (N' : ℝ) ≤ R ^ (1 + E_P + E_eta) := by
      have hlt : η * (N : ℝ) / (P : ℝ) < (N' : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2N' : (N' : ℝ) + 1 ≤ 2 * (N' : ℝ) := by
        have h1 : (1 : ℝ) ≤ (N' : ℝ) := by exact_mod_cast hN'1
        linarith
      have hlt2 : η * (N : ℝ) / (P : ℝ) ≤ 2 * (N' : ℝ) := hlt.le.trans h2N'
      have h1 : (N : ℝ) / (N' : ℝ) ≤ 2 * (P : ℝ) * (1 / η) := by
        rw [div_le_iff₀ hN'_pos]
        have h2 := (div_le_iff₀ hP_pos).mp hlt2
        have h3 := (le_div_iff₀' hη_pos).mpr h2
        calc (N : ℝ) ≤ 2 * (N' : ℝ) * (P : ℝ) / η := h3
          _ = 2 * (P : ℝ) * (1 / η) * (N' : ℝ) := by ring
      calc (N : ℝ) / (N' : ℝ) ≤ 2 * (P : ℝ) * (1 / η) := h1
        _ ≤ R ^ 1 * R ^ E_P * R ^ E_eta := by
            rw [pow_one]
            exact mul_le_mul (mul_le_mul hR2 hP_le_R (by positivity) hR_pos.le) hη_inv_le
              (by positivity) (by positivity)
        _ = R ^ (1 + E_P + E_eta) := by rw [← pow_add, ← pow_add]
    obtain ⟨n₀, hn₀, hprog_avg⟩ := avg_progression_pigeonhole_nat hP1 hN'1 hδF0 hPN'_le_δN
      (fun n ↦ F (g n)) (fun _ ↦ hF_bd _) havg
    let δ_j : ℕ → ℝ := fun j ↦ β j - (a j : ℝ) / (q_tot : ℝ)
    let linP : Polynomial ℝ := Polynomial.C (n₀ : ℝ) + Polynomial.C (P : ℝ) * Polynomial.X
    have hlinP_deg : linP.natDegree ≤ 1 := by
      dsimp only [linP]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have hlinP_ev (n' : ℤ) : linP.eval (n' : ℝ) = (((n₀ : ℤ) + (P : ℤ) * n' : ℤ) : ℝ) := by
      simp only [linP, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    let Pe : Polynomial ℝ :=
      ∑ j ∈ Finset.Icc 2 d_star,
        Polynomial.C (δ_j j / (m r_star : ℝ)) *
          ((choosePoly j).comp linP - Polynomial.C ((choosePoly j).eval (n₀ : ℝ)))
    let Pz : Polynomial ℝ :=
      ∑ j ∈ Finset.Icc 2 d_star,
        Polynomial.C ((a j : ℝ) / ((q_tot : ℝ) * (m r_star : ℝ))) *
          ((choosePoly j).comp linP - Polynomial.C ((choosePoly j).eval (n₀ : ℝ)))
    have hterm_deg (c₀ : ℝ) {j : ℕ} (hj : j ≤ d_star) :
        (Polynomial.C c₀ *
          ((choosePoly j).comp linP - Polynomial.C ((choosePoly j).eval (n₀ : ℝ)))).natDegree ≤
          d_star := by
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
      exact Polynomial.natDegree_comp_le.trans
        ((Nat.mul_le_mul (natDegree_choosePoly_le j) hlinP_deg).trans (by omega))
    have hPe_deg : Pe.natDegree ≤ d_star :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦
        hterm_deg _ (Finset.mem_Icc.mp hj).2
    have hPz_deg : Pz.natDegree ≤ d_star :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦
        hterm_deg _ (Finset.mem_Icc.mp hj).2
    have hPe_ev (n' : ℤ) : Pe.eval (n' : ℝ) =
        ∑ j ∈ Finset.Icc 2 d_star, (δ_j j / (m r_star : ℝ)) *
          ((choosePoly j).eval (((n₀ : ℤ) + (P : ℤ) * n' : ℤ) : ℝ) -
            (choosePoly j).eval (n₀ : ℝ)) := by
      dsimp only [Pe]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_comp, Polynomial.eval_C, hlinP_ev]
    have hPz_ev (n' : ℤ) : Pz.eval (n' : ℝ) =
        ∑ j ∈ Finset.Icc 2 d_star, ((a j : ℝ) / ((q_tot : ℝ) * (m r_star : ℝ))) *
          ((choosePoly j).eval (((n₀ : ℤ) + (P : ℤ) * n' : ℤ) : ℝ) -
            (choosePoly j).eval (n₀ : ℝ)) := by
      dsimp only [Pz]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_comp, Polynomial.eval_C, hlinP_ev]
    let c₀ : ℝ := β 0 + (n₀ : ℝ) * β 1 +
      ∑ j ∈ Finset.Icc 2 d_star, β j * (choosePoly j).eval (n₀ : ℝ)
    let c₁ : ℝ := (P : ℝ) * β 1
    have hlin (n' : ℤ) :
        ∑ i : Fin d, (m i : ℝ) * g ((n₀ : ℤ) + (P : ℤ) * n') i -
          (m r_star : ℝ) * Pe.eval (n' : ℝ) - (m r_star : ℝ) * Pz.eval (n' : ℝ) =
          c₀ + c₁ * (n' : ℝ) := by
      rw [hGm ((n₀ : ℤ) + (P : ℤ) * n'), hPe_ev n', hPz_ev n']
      have hsplit : ∑ j ∈ Finset.range (d_star + 1),
            ((Ring.choose ((n₀ : ℤ) + (P : ℤ) * n') j : ℤ) : ℝ) * β j =
          β 0 + ((n₀ : ℝ) + (P : ℝ) * (n' : ℝ)) * β 1 +
          ∑ j ∈ Finset.Icc 2 d_star,
            (choosePoly j).eval (((n₀ : ℤ) + (P : ℤ) * n' : ℤ) : ℝ) * β j := by
        have hpart : Finset.range (d_star + 1) = insert 0 (insert 1 (Finset.Icc 2 d_star)) := by
          ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
          dsimp only [d_star]; omega
        rw [hpart, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        simp only [Ring.choose_zero_right, Int.cast_one, one_mul, Ring.choose_one_right]
        rw [add_assoc]
        have h1 : (((n₀ : ℤ) + (P : ℤ) * n' : ℤ) : ℝ) * β 1 =
            ((n₀ : ℝ) + (P : ℝ) * (n' : ℝ)) * β 1 := by push_cast; ring
        have h2 : ∑ j ∈ Finset.Icc 2 d_star,
              ((Ring.choose ((n₀ : ℤ) + (P : ℤ) * n') j : ℤ) : ℝ) * β j =
            ∑ j ∈ Finset.Icc 2 d_star,
              (choosePoly j).eval (((n₀ : ℤ) + (P : ℤ) * n' : ℤ) : ℝ) * β j :=
          Finset.sum_congr rfl fun j _ ↦ by rw [choosePoly_eval_int]
        rw [h1, h2]
      have hcomb : (m r_star : ℝ) *
            (∑ j ∈ Finset.Icc 2 d_star, (δ_j j / (m r_star : ℝ)) *
              ((choosePoly j).eval (((n₀ : ℤ) + (P : ℤ) * n' : ℤ) : ℝ) -
                (choosePoly j).eval (n₀ : ℝ))) +
          (m r_star : ℝ) *
            (∑ j ∈ Finset.Icc 2 d_star, ((a j : ℝ) / ((q_tot : ℝ) * (m r_star : ℝ))) *
              ((choosePoly j).eval (((n₀ : ℤ) + (P : ℤ) * n' : ℤ) : ℝ) -
                (choosePoly j).eval (n₀ : ℝ))) =
          ∑ j ∈ Finset.Icc 2 d_star, β j *
            ((choosePoly j).eval (((n₀ : ℤ) + (P : ℤ) * n' : ℤ) : ℝ) -
              (choosePoly j).eval (n₀ : ℝ)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hq_ne : (q_tot : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        dsimp only [δ_j]
        field_simp [hmr_ne, hq_ne]
        ring
      have hcancel : (∑ j ∈ Finset.Icc 2 d_star,
            (choosePoly j).eval (((n₀ : ℤ) + (P : ℤ) * n' : ℤ) : ℝ) * β j) -
          (∑ j ∈ Finset.Icc 2 d_star, β j *
            ((choosePoly j).eval (((n₀ : ℤ) + (P : ℤ) * n' : ℤ) : ℝ) -
              (choosePoly j).eval (n₀ : ℝ))) =
          ∑ j ∈ Finset.Icc 2 d_star, β j * (choosePoly j).eval (n₀ : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsplit]
      dsimp only [c₀, c₁]
      linarith [hcomb, hcancel]
    have hPz_int (n' : ℤ) : ∃ z : ℤ, Pz.eval (n' : ℝ) = (z : ℝ) := by
      let sgn : ℤ := if 0 ≤ m r_star then 1 else -1
      have hsgn_eq : (m r_star : ℝ) = (sgn : ℝ) * ((m r_star).natAbs : ℝ) := by
        dsimp only [sgn]
        split_ifs with h0
        · rw [Int.cast_one, one_mul, hmr_abs, abs_of_nonneg (by exact_mod_cast h0)]
        · push Not at h0
          rw [Int.cast_neg, Int.cast_one, neg_one_mul, hmr_abs,
            abs_of_neg (by exact_mod_cast h0), neg_neg]
      have hsgn_inv : (sgn : ℝ) * (sgn : ℝ) = 1 := by
        dsimp only [sgn]; split_ifs <;> norm_num
      have hterm_int (j : ℕ) (hj : j ∈ Finset.Icc 2 d_star) :
          ∃ z : ℤ, ((a j : ℝ) / ((q_tot : ℝ) * (m r_star : ℝ))) *
            ((choosePoly j).eval (((n₀ : ℤ) + (P : ℤ) * n' : ℤ) : ℝ) -
              (choosePoly j).eval (n₀ : ℝ)) = (z : ℝ) := by
        obtain ⟨z_j, hz_j⟩ :=
          exists_int_choosePoly_diff_div (Finset.mem_Icc.mp hj).2 hD_div1 (dvd_refl P) (n₀ : ℤ) n'
        refine ⟨sgn * a j * z_j, ?_⟩
        have hD_eq : (D_div : ℝ) = (q_tot : ℝ) * ((m r_star).natAbs : ℝ) := by
          dsimp only [D_div]; rw [Nat.cast_mul]
        have hq_ne : (q_tot : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hmabs_ne : ((m r_star).natAbs : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [Int.cast_mul, Int.cast_mul, ← hz_j, hD_eq, hsgn_eq]
        have h1 : (a j : ℝ) / ((q_tot : ℝ) * ((sgn : ℝ) * ((m r_star).natAbs : ℝ))) =
            (sgn : ℝ) * (a j : ℝ) / ((q_tot : ℝ) * ((m r_star).natAbs : ℝ)) := by
          have hsgn_ne : (sgn : ℝ) ≠ 0 := by
            intro h0; rw [h0, zero_mul] at hsgn_inv; norm_num at hsgn_inv
          field_simp [hsgn_ne, hq_ne, hmabs_ne]
          rw [sq, hsgn_inv, mul_one]
        rw [h1, Int.cast_natCast]; ring
      choose zf hzf using hterm_int
      refine ⟨∑ j ∈ (Finset.Icc 2 d_star).attach, zf j.val j.property, ?_⟩
      rw [hPz_ev n', ← Finset.sum_attach (Finset.Icc 2 d_star), Int.cast_sum]
      exact Finset.sum_congr rfl fun j _ ↦ hzf j.val j.property
    have hPe_small (n' : ℕ) (hn' : n' ∈ Finset.Icc 1 N') :
        |Pe.eval (n' : ℝ)| ≤ δ_F / (16 * L) := by
      have hn'b := Finset.mem_Icc.mp hn'
      have ht_le : ((P * n' : ℕ) : ℝ) ≤ η * (N : ℝ) := by
        have h1 : P * n' ≤ P * N' := Nat.mul_le_mul_left P hn'b.2
        exact (Nat.cast_le.mpr h1).trans hPN'_le_ηN
      rw [show (n' : ℝ) = ((n' : ℤ) : ℝ) from rfl, hPe_ev (n' : ℤ)]
      calc |∑ j ∈ Finset.Icc 2 d_star, (δ_j j / (m r_star : ℝ)) *
              ((choosePoly j).eval (((n₀ : ℤ) + (P : ℤ) * (n' : ℤ) : ℤ) : ℝ) -
                (choosePoly j).eval (n₀ : ℝ))|
        _ ≤ ∑ j ∈ Finset.Icc 2 d_star, |(δ_j j / (m r_star : ℝ)) *
              ((choosePoly j).eval (((n₀ : ℤ) + (P : ℤ) * (n' : ℤ) : ℤ) : ℝ) -
                (choosePoly j).eval (n₀ : ℝ))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.Icc 2 d_star, ((s : ℝ) * η * M_ap) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjb := Finset.mem_Icc.mp hj
            rw [abs_mul, abs_div]
            have hδj_le : |δ_j j| / |(m r_star : ℝ)| ≤ M_ap / (N : ℝ) ^ j :=
              (div_le_self (abs_nonneg _) hmr_ge1).trans (happrox j hj)
            have hcast : (((n₀ : ℤ) + (P : ℤ) * (n' : ℤ) : ℤ) : ℝ) = (((n₀ + P * n' : ℕ) : ℝ)) := by
              push_cast; ring
            rw [hcast]
            have hcp := abs_choosePoly_shift_sub_le (j := j) hn₀ hη_pos.le hη_le1 ht_le
            have hj_le_s : (j : ℝ) ≤ (s : ℝ) := by exact_mod_cast (hjb.2.trans hd_star_le_s)
            calc |δ_j j| / |(m r_star : ℝ)| *
                    |(choosePoly j).eval (((n₀ + P * n' : ℕ) : ℝ)) - (choosePoly j).eval (n₀ : ℝ)|
              _ ≤ (M_ap / (N : ℝ) ^ j) * ((j : ℝ) * η * (N : ℝ) ^ j) :=
                  mul_le_mul hδj_le hcp (abs_nonneg _) (by positivity)
              _ = (j : ℝ) * η * M_ap := by field_simp [pow_ne_zero j hN_pos.ne']
              _ ≤ (s : ℝ) * η * M_ap :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj_le_s hη_pos.le)
                    (by positivity)
        _ = (((Finset.Icc 2 d_star).card : ℕ) : ℝ) * ((s : ℝ) * η * M_ap) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (s : ℝ) * ((s : ℝ) * η * M_ap) := by
            have hcard : (Finset.Icc 2 d_star).card ≤ s := by
              rw [Nat.card_Icc]; omega
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
        _ = δ_F / (16 * L) := by
            dsimp only [η]; field_simp [hden_pos.ne']
    let g_tilde : ℤ → Fin d → ℝ := fun n' ↦
      malcevMul c (malcevInv c (Pi.single r_star (Pe.eval (n' : ℝ))))
        (malcevMul c (g ((n₀ : ℤ) + (P : ℤ) * n'))
          (malcevInv c (Pi.single r_star (Pz.eval (n' : ℝ)))))
    have hF_close (n' : ℕ) (hn' : n' ∈ Finset.Icc 1 N') :
        ‖F (g_tilde (n' : ℤ)) - F (g ((n₀ : ℤ) + (P : ℤ) * (n' : ℤ)))‖ ≤ δ_F / 16 := by
      obtain ⟨z, hz⟩ := hPz_int (n' : ℤ)
      let u := malcevMul c (g ((n₀ : ℤ) + (P : ℤ) * (n' : ℤ)))
        (malcevInv c (Pi.single r_star (Pz.eval ((n' : ℤ) : ℝ))))
      have hFu : F u = F (g ((n₀ : ℤ) + (P : ℤ) * (n' : ℤ))) := by
        dsimp only [u]
        rw [hz, malcevInv_single_last hc.strict hc.skew r_star (z : ℝ)]
        have hsing : (Pi.single r_star (-(z : ℝ)) : Fin d → ℝ) =
            fun i ↦ ((Pi.single r_star (-z) : Fin d → ℤ) i : ℝ) := by
          funext i
          by_cases hi : i = r_star
          · subst hi; simp
          · simp [Pi.single_eq_of_ne hi]
        rw [hsing]
        exact hF_per _ (Pi.single r_star (-z))
      rw [← hFu]
      dsimp only [g_tilde]
      rw [malcevInv_single_last hc.strict hc.skew r_star (Pe.eval ((n' : ℤ) : ℝ))]
      calc ‖F (malcevMul c (Pi.single r_star (-Pe.eval ((n' : ℤ) : ℝ))) u) - F u‖
        _ ≤ L * ∑ i : Fin d, |(Pi.single r_star (-Pe.eval ((n' : ℤ) : ℝ)) : Fin d → ℝ) i| :=
            hF_lip _ u
        _ = L * |Pe.eval (n' : ℝ)| := by
            rw [Finset.sum_eq_single r_star]
            · simp
            · intro i _ hi; simp [Pi.single_eq_of_ne hi]
            · intro h; exact absurd (Finset.mem_univ _) h
        _ ≤ L * (δ_F / (16 * L)) := mul_le_mul_of_nonneg_left (hPe_small n' hn') (by positivity)
        _ = δ_F / 16 := by field_simp [(by linarith : L ≠ 0)]
    have havg_tilde : δ_F / 2 < ‖(N' : ℂ)⁻¹ * ∑ n' ∈ Finset.Icc 1 N', F (g_tilde (n' : ℤ))‖ := by
      have hdiff_bd :
          ‖(N' : ℂ)⁻¹ * ∑ n' ∈ Finset.Icc 1 N', F (g_tilde (n' : ℤ)) -
            (N' : ℂ)⁻¹ * ∑ n' ∈ Finset.Icc 1 N', F (g ((n₀ : ℤ) + (P : ℤ) * (n' : ℤ)))‖ ≤
            δ_F / 16 := by
        rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
        calc (N' : ℝ)⁻¹ * ‖∑ n' ∈ Finset.Icc 1 N',
                (F (g_tilde (n' : ℤ)) - F (g ((n₀ : ℤ) + (P : ℤ) * (n' : ℤ))))‖
          _ ≤ (N' : ℝ)⁻¹ * ∑ n' ∈ Finset.Icc 1 N',
                ‖F (g_tilde (n' : ℤ)) - F (g ((n₀ : ℤ) + (P : ℤ) * (n' : ℤ)))‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
          _ ≤ (N' : ℝ)⁻¹ * ∑ _n' ∈ Finset.Icc 1 N', (δ_F / 16) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hF_close) (by positivity)
          _ = δ_F / 16 := by
              rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
                ← mul_assoc, inv_mul_cancel₀ hN'_pos.ne', one_mul]
      have hcomm : (N' : ℂ)⁻¹ * ∑ n' ∈ Finset.Icc 1 N', F (g ((n₀ : ℤ) + (P : ℤ) * (n' : ℤ))) =
          (N' : ℂ)⁻¹ * ∑ n' ∈ Finset.Icc 1 N', F (g ((n₀ : ℤ) + (n' : ℤ) * (P : ℤ))) := by
        congr 1; refine Finset.sum_congr rfl fun n' _ ↦ by rw [mul_comm (P : ℤ)]
      rw [hcomm] at hdiff_bd
      have htri := norm_sub_norm_le
        ((N' : ℂ)⁻¹ * ∑ n' ∈ Finset.Icc 1 N', F (g ((n₀ : ℤ) + (n' : ℤ) * (P : ℤ))))
        ((N' : ℂ)⁻¹ * ∑ n' ∈ Finset.Icc 1 N', F (g_tilde (n' : ℤ)))
      rw [norm_sub_rev] at htri
      linarith
    let c' := cBasis D_c m r_star c
    let Q' : ℝ := 3 * (bchIntScale d : ℝ) * (D_c : ℝ) * Q * M_m ^ 2
    have hc' : IsCoordMalcev s d Q' (basisDeg deg r_star) c' :=
      hc.basis hDc1 hDc_int hm hm_r hmax_r hMm1 hm_bd
    have hlat' : IsCoordLattice c' := isCoordLattice_cBasis hDc_int hm_r
    let g' : ℤ → Fin d → ℝ := fun n' ↦ basisPhi D_c m r_star c (g_tilde n')
    have hg' : IsCoordPolySeq (basisDeg deg r_star) c' g' :=
      isCoordPolySeq_basisFactor hc hm hmax_r hg (n₀ : ℤ) (P : ℤ) hPe_deg hPz_deg hlin
    let F' : (Fin d → ℝ) → ℂ := fun u ↦ F (basisPhiInv D_c m r_star c u)
    have hF'_cont : Continuous F' := hF_cont.comp (continuous_basisPhiInv D_c m r_star c)
    have hF'_per : IsRightIntPeriodic c' F' :=
      basisPhiInv_rightIntPeriodic hc hDc_int hm hm_r hmax_r hF_per
    have hF'_bd : ∀ u, ‖F' u‖ ≤ 1 := fun u ↦ hF_bd _
    have hF'_int : ∫ u, F' u ∂unitCubeMeasure d = 0 :=
      (integral_basisPhiInv hc hDc1 hDc_int hm hm_r hmax_r hF_cont hF_bd hF_per).trans hF_int
    let L' : ℝ := 2 * 1 + L * C_bp * (Q * (D_c : ℝ) * M_m) ^ E_bp
    have hF'_lip : IsLeftMalcevLip c' L' F' :=
      hbp_lip hc hDc1 hDc_int hm hm_r hmax_r hMm1 hm_bd zero_le_one hF_bd (by linarith) hF_lip
    have hL'0 : 0 ≤ L' := by dsimp only [L']; positivity
    have h1L'_ge3 : 3 ≤ 1 + L' := by
      have : 0 ≤ L * C_bp * (Q * (D_c : ℝ) * M_m) ^ E_bp := by positivity
      dsimp only [L']; linarith
    let δ' : ℝ := δ_F / (2 * (1 + L'))
    have hδ'0 : 0 < δ' := by dsimp only [δ']; positivity
    have hδ'1 : δ' ≤ 1 := by
      dsimp only [δ']; rw [div_le_one (by linarith)]; linarith
    have hF'_comp (n' : ℤ) : F' (g' n') = F (g_tilde n') := by
      dsimp only [F', g']
      rw [basisPhiInv_basisPhi hc hDc1 hm_r hmax_r (g_tilde n')]
    have hfail' : δ' * (1 + L') <
        ‖(N' : ℂ)⁻¹ * ∑ n' ∈ Finset.Icc 1 N', F' (g' (n' : ℤ)) -
          ∫ u, F' u ∂unitCubeMeasure d‖ := by
      rw [hF'_int, sub_zero]
      simp_rw [hF'_comp]
      have hprod : δ' * (1 + L') = δ_F / 2 := by
        dsimp only [δ']; field_simp [(by linarith : 1 + L' ≠ 0)]
      rw [hprod]; exact havg_tilde
    obtain ⟨k', hk'_ne, hk'_char, hk'_bd, hk'_sm⟩ :=
      hih.apply hc' hlat' hg' hδ'0 hδ'1 hN'1 zero_le_one hL'0 hF'_cont hF'_per hF'_bd hF'_lip
        hfail'
    have hQ'_le : Q' ≤ R ^ E_Q' := by
      have h1 : 3 * (bchIntScale d : ℝ) ≤ R ^ E_3bch := le_pow_nat_ceil_max hR2
      have h2 : (D_c : ℝ) * Q * M_m ^ 2 ≤ R ^ (d ^ 3 + 3) := by
        calc (D_c : ℝ) * Q * M_m ^ 2
          _ ≤ R ^ (d ^ 3) * R * R ^ 2 :=
              mul_le_mul (mul_le_mul hDc_le_R hQR (by positivity) (by positivity))
                (pow_le_pow_left₀ (by positivity) hMmR 2) (by positivity) (by positivity)
          _ = R ^ (d ^ 3 + 3) := by rw [pow_add]; ring
      dsimp only [Q', E_Q']
      calc 3 * (bchIntScale d : ℝ) * (D_c : ℝ) * Q * M_m ^ 2
        _ = (3 * (bchIntScale d : ℝ)) * ((D_c : ℝ) * Q * M_m ^ 2) := by ring
        _ ≤ R ^ E_3bch * R ^ (d ^ 3 + 3) := mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = R ^ (E_3bch + d ^ 3 + 3) := by rw [← pow_add, add_assoc]
    have h1L'_le : 1 + L' ≤ R ^ E_L' := by
      have hQDM : (Q * (D_c : ℝ) * M_m) ^ E_bp ≤ R ^ (E_bp * (d ^ 3 + 2)) := by
        have h1 : Q * (D_c : ℝ) * M_m ≤ R ^ (d ^ 3 + 2) := by
          calc Q * (D_c : ℝ) * M_m ≤ R * R ^ (d ^ 3) * R :=
                mul_le_mul (mul_le_mul hQR hDc_le_R (by positivity) hR_pos.le) hMmR
                  (by positivity) (by positivity)
            _ = R ^ (d ^ 3 + 2) := by rw [pow_add]; ring
        calc (Q * (D_c : ℝ) * M_m) ^ E_bp ≤ (R ^ (d ^ 3 + 2)) ^ E_bp :=
              pow_le_pow_left₀ (by positivity) h1 E_bp
          _ = R ^ (E_bp * (d ^ 3 + 2)) := by rw [← pow_mul, mul_comm]
      have hQDM1 : (1 : ℝ) ≤ (Q * (D_c : ℝ) * M_m) ^ E_bp :=
        one_le_pow₀ (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le hQ1 (by exact_mod_cast hDc1)) hMm1)
      have h3_le : (3 : ℝ) ≤ 3 * L * (Q * (D_c : ℝ) * M_m) ^ E_bp := by
        have := one_le_mul_of_one_le_of_one_le hL1 hQDM1
        linarith
      have hc_le : 3 + C_bp ≤ R ^ E_Lconst := le_pow_nat_ceil_max hR2
      calc 1 + L' = 3 + L * C_bp * (Q * (D_c : ℝ) * M_m) ^ E_bp := by dsimp only [L']; ring
        _ ≤ (3 + C_bp) * L * (Q * (D_c : ℝ) * M_m) ^ E_bp := by linarith
        _ ≤ R ^ E_Lconst * R ^ 1 * R ^ (E_bp * (d ^ 3 + 2)) := by
            rw [pow_one]
            exact mul_le_mul (mul_le_mul hc_le hLR (by positivity) (by positivity)) hQDM
              (by positivity) (by positivity)
        _ = R ^ E_L' := by rw [← pow_add, ← pow_add]
    have hratio_le : Q' / δ' ≤ R ^ E_ratio := by
      have hinvδ' : 1 / δ' ≤ R ^ (2 + E_L') := by
        have heq : 1 / δ' = 2 * (1 + L') * (1 / δ_F) := by
          dsimp only [δ']; field_simp [hδF0.ne', (by linarith : 1 + L' ≠ 0)]
        rw [heq]
        calc 2 * (1 + L') * (1 / δ_F) ≤ R * R ^ E_L' * R :=
              mul_le_mul (mul_le_mul hR2 h1L'_le (by positivity) hR_pos.le) hδR
                (by positivity) (by positivity)
          _ = R ^ (2 + E_L') := by rw [pow_add]; ring
      calc Q' / δ' = Q' * (1 / δ') := by ring
        _ ≤ R ^ E_Q' * R ^ (2 + E_L') := mul_le_mul hQ'_le hinvδ' (by positivity) (by positivity)
        _ = R ^ E_ratio := by rw [← pow_add]; congr 1; dsimp only [E_ratio]; omega
    have hQ'δ'_pow : (Q' / δ') ^ C_ih ≤ R ^ E_ih := by
      calc (Q' / δ') ^ C_ih ≤ (R ^ E_ratio) ^ C_ih :=
            pow_le_pow_left₀ (by positivity) hratio_le C_ih
        _ = R ^ E_ih := by dsimp only [E_ih]; rw [← pow_mul]
    have hk'_bd_R (r : Fin d) : |(k' r : ℝ)| ≤ R ^ E_ih := (hk'_bd r).trans hQ'δ'_pow
    have hk'_sm_R : smoothnessNorm s N'
        (fun n' ↦ ((∑ j : Fin d, (k' j : ℝ) * g' n' j : ℝ) : AddCircle (1 : ℝ))) ≤ R ^ E_ih :=
      hk'_sm.trans hQ'δ'_pow
    let k₀ : Fin d → ℤ := basisPullbackChar m r_star k'
    have hk₀_ne : k₀ ≠ 0 := basisPullbackChar_ne_zero hm_r hk'_ne
    have hk₀_char : IsCoordHorizChar c k₀ :=
      isCoordHorizChar_basisPullbackChar hc hDc1 hm hm_r hk'_char
    have hk₀_bd (i : Fin d) : |(k₀ i : ℝ)| ≤ R ^ (2 + E_ih) := by
      calc |(k₀ i : ℝ)| ≤ 2 * M_m * R ^ E_ih :=
            abs_basisPullbackChar_le (by positivity) (by positivity) hm_bd hk'_bd_R i
        _ ≤ R * R * R ^ E_ih :=
            mul_le_mul_of_nonneg_right (mul_le_mul hR2 hMmR (by positivity) hR_pos.le)
              (by positivity)
        _ = R ^ (2 + E_ih) := by rw [pow_add]; ring
    let zScale : ℤ := (basisScale d D_c (m := m) r_star : ℤ) * m r_star
    let k'0 : ℤ := k' ⟨0, Nat.zero_lt_of_lt r_star.isLt⟩
    let c_const : AddCircle (1 : ℝ) :=
      ((-(∑ j ∈ Finset.Icc 2 d_star,
          ((k'0 : ℝ) * δ_j j) * (choosePoly j).eval (n₀ : ℝ)) : ℝ) : AddCircle (1 : ℝ))
    have hprog_fun :
        (fun n' : ℤ ↦ ((∑ i : Fin d, (k₀ i : ℝ) * g ((n₀ : ℤ) + (P : ℤ) * n') i : ℝ) :
          AddCircle (1 : ℝ))) =
        fun n' : ℤ ↦
          (zScale • ((∑ j : Fin d, (k' j : ℝ) * g' n' j : ℝ) : AddCircle (1 : ℝ)) +
            ∑ j ∈ Finset.Icc 2 d_star,
              ((((k'0 : ℝ) * δ_j j) *
                (choosePoly j).eval (((n₀ : ℤ) + (P : ℤ) * n' : ℤ) : ℝ) : ℝ) :
                  AddCircle (1 : ℝ))) + c_const := by
      funext n'
      obtain ⟨z, hz⟩ := hPz_int n'
      have hfac := sum_mul_basisFactor_eq hc hDc1 hm hm_r hmax_r hk'_char
        (g ((n₀ : ℤ) + (P : ℤ) * n')) (Pe.eval (n' : ℝ)) (Pz.eval (n' : ℝ))
      have hPe_mul : (m r_star : ℝ) * Pe.eval (n' : ℝ) =
          ∑ j ∈ Finset.Icc 2 d_star, δ_j j *
            ((choosePoly j).eval (((n₀ : ℤ) + (P : ℤ) * n' : ℤ) : ℝ) -
              (choosePoly j).eval (n₀ : ℝ)) := by
        rw [hPe_ev n', Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        field_simp [hmr_ne]
      have hterm2_eq : (k'0 : ℝ) * ((m r_star : ℝ) * Pe.eval (n' : ℝ)) =
          (∑ j ∈ Finset.Icc 2 d_star,
            ((k'0 : ℝ) * δ_j j) * (choosePoly j).eval (((n₀ : ℤ) + (P : ℤ) * n' : ℤ) : ℝ)) +
          (-(∑ j ∈ Finset.Icc 2 d_star, ((k'0 : ℝ) * δ_j j) * (choosePoly j).eval (n₀ : ℝ))) := by
        rw [hPe_mul, Finset.mul_sum, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hterm3 : (k₀ r_star : ℝ) * Pz.eval (n' : ℝ) = ((k₀ r_star * z : ℤ) : ℝ) := by
        rw [hz, Int.cast_mul]
      have hreal_eq : ∑ i : Fin d, (k₀ i : ℝ) * g ((n₀ : ℤ) + (P : ℤ) * n') i =
          (zScale : ℝ) * (∑ j : Fin d, (k' j : ℝ) * g' n' j) +
          (k'0 : ℝ) * ((m r_star : ℝ) * Pe.eval (n' : ℝ)) +
          (k₀ r_star : ℝ) * Pz.eval (n' : ℝ) := by
        dsimp only [k₀, zScale, k'0, g', g_tilde]
        rw [hfac, Int.cast_mul]
      have hcoe_int (x : ℝ) (w : ℤ) :
          ((x + (w : ℝ) : ℝ) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) := by
        rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
        exact ⟨w, by simp⟩
      rw [hreal_eq, hterm3, hcoe_int, hterm2_eq, ← add_assoc]
      have hmk_sum : ∀ (S : Finset ℕ) (φ : ℕ → ℝ),
          ((∑ j ∈ S, φ j : ℝ) : AddCircle (1 : ℝ)) = ∑ j ∈ S, ((φ j : ℝ) : AddCircle (1 : ℝ)) :=
        fun S φ ↦ map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) φ S
      have hmk_z : (((zScale : ℝ) * (∑ j : Fin d, (k' j : ℝ) * g' n' j) : ℝ) : AddCircle (1 : ℝ)) =
          zScale • ((∑ j : Fin d, (k' j : ℝ) * g' n' j : ℝ) : AddCircle (1 : ℝ)) := by
        rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
      rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, hmk_z, hmk_sum]
    have hsm_term1 : smoothnessNorm s N'
        (fun n' ↦ zScale • ((∑ j : Fin d, (k' j : ℝ) * g' n' j : ℝ) : AddCircle (1 : ℝ))) ≤
        R ^ E_term1 := by
      have hz_abs : (zScale.natAbs : ℝ) ≤ R ^ (E_bch + d ^ 3 + 2) := by
        have h1 : (zScale.natAbs : ℝ) =
            (bchIntScale d : ℝ) * (D_c : ℝ) * ((m r_star).natAbs : ℝ) ^ 2 := by
          dsimp only [zScale]
          rw [Int.natAbs_mul, Int.natAbs_natCast, basisScale_def]
          push_cast; ring
        rw [h1]
        have hbch_le : (bchIntScale d : ℝ) ≤ R ^ E_bch := le_pow_nat_ceil_max hR2
        calc (bchIntScale d : ℝ) * (D_c : ℝ) * ((m r_star).natAbs : ℝ) ^ 2
          _ ≤ R ^ E_bch * R ^ (d ^ 3) * R ^ 2 :=
              mul_le_mul (mul_le_mul hbch_le hDc_le_R (Nat.cast_nonneg _) (by positivity))
                (pow_le_pow_left₀ (Nat.cast_nonneg _) hmr_le_R 2) (by positivity) (by positivity)
          _ = R ^ (E_bch + d ^ 3 + 2) := by rw [pow_add, pow_add]
      calc smoothnessNorm s N' _
        _ ≤ (zScale.natAbs : ℝ) * smoothnessNorm s N'
              (fun n' ↦ ((∑ j : Fin d, (k' j : ℝ) * g' n' j : ℝ) : AddCircle (1 : ℝ))) :=
            smoothnessNorm_zsmul_le s N' zScale _
        _ ≤ R ^ (E_bch + d ^ 3 + 2) * R ^ E_ih :=
            mul_le_mul hz_abs hk'_sm_R (smoothnessNorm_nonneg _ _ _) (by positivity)
        _ = R ^ E_term1 := by dsimp only [E_term1]; rw [← pow_add]
    have hsm_term2 : smoothnessNorm s N'
        (fun n' ↦ ∑ j ∈ Finset.Icc 2 d_star,
          ((((k'0 : ℝ) * δ_j j) *
            (choosePoly j).eval (((n₀ : ℤ) + (P : ℤ) * n' : ℤ) : ℝ) : ℝ) :
              AddCircle (1 : ℝ))) ≤ R ^ E_term2 := by
      calc smoothnessNorm s N' _
        _ ≤ ∑ j ∈ Finset.Icc 2 d_star, smoothnessNorm s N'
              (fun n' ↦ ((((k'0 : ℝ) * δ_j j) *
                (choosePoly j).eval (((n₀ : ℤ) + (P : ℤ) * n' : ℤ) : ℝ) : ℝ) :
                  AddCircle (1 : ℝ))) := smoothnessNorm_sum_le s N' _ _
        _ ≤ ∑ _j ∈ Finset.Icc 2 d_star,
              ((2 : ℝ) ^ s * ((s + 1 : ℝ) ^ (s + 1)) * (R ^ E_ih * R)) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjs : j ≤ s := (Finset.mem_Icc.mp hj).2.trans hd_star_le_s
            have hcp := smoothnessNorm_choosePoly_prog_le (δ := (k'0 : ℝ) * δ_j j) hjs hN'1 hn₀
              hPN'_nat
            have hcoef : |(k'0 : ℝ) * δ_j j| * (N : ℝ) ^ j ≤ R ^ E_ih * R := by
              rw [abs_mul, mul_assoc]
              have hδN : |δ_j j| * (N : ℝ) ^ j ≤ R := by
                have h1 := happrox j hj
                have h2 : |δ_j j| * (N : ℝ) ^ j ≤ M_ap := (le_div_iff₀ (by positivity)).mp h1
                exact h2.trans hMapR
              exact mul_le_mul (hk'_bd_R _) hδN (by positivity) (by positivity)
            exact hcp.trans (mul_le_mul_of_nonneg_left hcoef (by positivity))
        _ = (((Finset.Icc 2 d_star).card : ℕ) : ℝ) *
              ((2 : ℝ) ^ s * ((s + 1 : ℝ) ^ (s + 1)) * (R ^ E_ih * R)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((s : ℝ) * (2 : ℝ) ^ s * ((s + 1 : ℝ) ^ (s + 1))) * (R ^ E_ih * R) := by
            have hcard : (((Finset.Icc 2 d_star).card : ℕ) : ℝ) ≤ (s : ℝ) := by
              have : (Finset.Icc 2 d_star).card ≤ s := by rw [Nat.card_Icc]; omega
              exact_mod_cast this
            have := mul_le_mul_of_nonneg_right hcard
              (by positivity : 0 ≤ (2 : ℝ) ^ s * ((s + 1 : ℝ) ^ (s + 1)) * (R ^ E_ih * R))
            linarith
        _ ≤ R ^ E_sconst * R ^ (E_ih + 1) := by
            rw [pow_succ]
            exact mul_le_mul (le_pow_nat_ceil_max hR2) le_rfl (by positivity) (by positivity)
        _ = R ^ E_term2 := by dsimp only [E_term2]; rw [← pow_add, add_assoc]
    have hsm_prog : smoothnessNorm s N'
        (fun n' ↦ ((∑ i : Fin d, (k₀ i : ℝ) * g ((n₀ : ℤ) + (P : ℤ) * n') i : ℝ) :
          AddCircle (1 : ℝ))) ≤ R ^ E_prog := by
      rw [hprog_fun, smoothnessNorm_add_const]
      calc smoothnessNorm s N' _
        _ ≤ smoothnessNorm s N' _ + smoothnessNorm s N' _ := smoothnessNorm_add_le s N' _ _
        _ ≤ R ^ E_term1 + R ^ E_term2 := add_le_add hsm_term1 hsm_term2
        _ ≤ R ^ (max E_term1 E_term2) + R ^ (max E_term1 E_term2) :=
            add_le_add (pow_le_pow_right₀ hR1 (le_max_left _ _))
              (pow_le_pow_right₀ hR1 (le_max_right _ _))
        _ = 2 * R ^ (max E_term1 E_term2) := by ring
        _ ≤ R ^ 1 * R ^ (max E_term1 E_term2) := by
            rw [pow_one]; exact mul_le_mul_of_nonneg_right hR2 (by positivity)
        _ = R ^ E_prog := by dsimp only [E_prog]; rw [← pow_add]
    have ⟨Pg, hPg_deg, hPg_ev⟩ := hg
    have hPk₀_deg : (∑ i : Fin d, Polynomial.C (k₀ i : ℝ) * Pg i).natDegree ≤ s :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
        (Polynomial.natDegree_C_mul_le _ _).trans ((hPg_deg i).2.trans (hc.2.2.2.2.1 i).2)
    obtain ⟨γ, hγ⟩ := exists_binom_coeffs_of_natDegree_le hPk₀_deg
    let α : ℕ → AddCircle (1 : ℝ) := fun j ↦ (γ j : AddCircle (1 : ℝ))
    have hbinom_eq (n : ℤ) :
        ((∑ i : Fin d, (k₀ i : ℝ) * g n i : ℝ) : AddCircle (1 : ℝ)) = binomPoly s α n := by
      have hreal : ∑ i : Fin d, (k₀ i : ℝ) * g n i =
          ∑ j ∈ Finset.range (s + 1), ((Ring.choose n j : ℤ) : ℝ) * γ j := by
        rw [← hγ n, ← Polynomial.coe_evalRingHom, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          congrFun (hPg_ev n) i]
      rw [hreal, binomPoly_def]
      have hmk_sum : ∀ (S : Finset ℕ) (φ : ℕ → ℝ),
          ((∑ j ∈ S, φ j : ℝ) : AddCircle (1 : ℝ)) = ∑ j ∈ S, ((φ j : ℝ) : AddCircle (1 : ℝ)) :=
        fun S φ ↦ map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) φ S
      rw [hmk_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ((_ : ℝ) : AddCircle (1 : ℝ)) = Ring.choose n j • ((γ j : ℝ) : AddCircle (1 : ℝ))
      rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
    have hQ_pb : smoothnessNorm s N' (fun n' ↦ binomPoly s α ((n₀ : ℤ) + n' * (P : ℤ)) + 0) ≤
        R ^ E_prog := by
      simpa only [add_zero, mul_comm _ (P : ℤ), ← hbinom_eq] using hsm_prog
    have hpb := smoothnessNorm_progression_pullback hs hP1 hN'1 hN'_le_N
      (by simpa using hn₀) α 0 (by positivity) hQ_pb
    let k : Fin d → ℤ := fun i ↦ ((P ^ (s * s) : ℕ) : ℤ) * k₀ i
    have hk_ne : k ≠ 0 := by
      intro h0
      apply hk₀_ne
      funext i
      have hi := congrFun h0 i
      dsimp only [k] at hi
      have hPss_ne : ((P ^ (s * s) : ℕ) : ℤ) ≠ 0 :=
        Int.natCast_ne_zero.mpr (pow_ne_zero _ (by omega))
      exact (mul_eq_zero.mp hi).resolve_left hPss_ne
    have hk_char : IsCoordHorizChar c k := by
      intro i j
      have h1 := hk₀_char i j
      dsimp only [k]
      simp_rw [Int.cast_mul, mul_assoc]
      rw [← Finset.mul_sum, h1, mul_zero]
    have hk_bd (i : Fin d) : |(k i : ℝ)| ≤ R ^ C_out := by
      have hle : E_k ≤ C_out :=
        ((le_max_left E_k E_pb).trans (le_max_right E_smallN _)).trans (le_max_right 1 _)
      calc |(k i : ℝ)| = (P : ℝ) ^ (s * s) * |(k₀ i : ℝ)| := by
            dsimp only [k]; rw [Int.cast_mul, Int.cast_natCast, Nat.cast_pow, abs_mul,
              abs_of_nonneg (by positivity)]
        _ ≤ (R ^ E_P) ^ (s * s) * R ^ (2 + E_ih) :=
            mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg P) hP_le_R _) (hk₀_bd i)
              (abs_nonneg _) (by positivity)
        _ = R ^ E_k := by
            dsimp only [E_k]; rw [← pow_mul, mul_comm E_P (s * s), ← pow_add, add_assoc]
        _ ≤ R ^ C_out := pow_le_pow_right₀ hR1 hle
    have hk_sm : smoothnessNorm s N
        (fun n ↦ ((∑ i : Fin d, (k i : ℝ) * g n i : ℝ) : AddCircle (1 : ℝ))) ≤ R ^ C_out := by
      have hfun : (fun n : ℤ ↦ ((∑ i : Fin d, (k i : ℝ) * g n i : ℝ) : AddCircle (1 : ℝ))) =
          fun n : ℤ ↦ (P ^ (s * s)) • binomPoly s α n := by
        funext n
        rw [← hbinom_eq n, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [k]; push_cast; ring
      rw [hfun]
      have h1 : (s + 1 : ℝ) * ((s + 2 : ℝ) ^ s) ≤ R ^ E_pb1 := le_pow_nat_ceil_max hR2
      have h2 : ((N : ℝ) / (N' : ℝ)) ^ s ≤ R ^ (s * (1 + E_P + E_eta)) := by
        calc ((N : ℝ) / (N' : ℝ)) ^ s ≤ (R ^ (1 + E_P + E_eta)) ^ s :=
              pow_le_pow_left₀ (by positivity) hratio_N s
          _ = R ^ (s * (1 + E_P + E_eta)) := by rw [← pow_mul, mul_comm]
      have h3 : (((4 * (s + 1) * P : ℕ) : ℝ) ^ (2 * s + 1)) ^ s ≤
          R ^ (s * (2 * s + 1) * (E_pb2 + E_P)) := by
        have h4sP : ((4 * (s + 1) * P : ℕ) : ℝ) ≤ R ^ (E_pb2 + E_P) := by
          have hcast : ((4 * (s + 1) * P : ℕ) : ℝ) = (4 * ((s : ℝ) + 1)) * (P : ℝ) := by
            push_cast; ring
          rw [hcast, pow_add]
          exact mul_le_mul (le_pow_nat_ceil_max hR2) hP_le_R (Nat.cast_nonneg P) (by positivity)
        calc (((4 * (s + 1) * P : ℕ) : ℝ) ^ (2 * s + 1)) ^ s
          _ ≤ ((R ^ (E_pb2 + E_P)) ^ (2 * s + 1)) ^ s :=
              pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) h4sP _) s
          _ = R ^ (s * (2 * s + 1) * (E_pb2 + E_P)) := by
              rw [← pow_mul, ← pow_mul]; congr 1; ring
      have hle : E_pb ≤ C_out :=
        ((le_max_right E_k E_pb).trans (le_max_right E_smallN _)).trans (le_max_right 1 _)
      calc smoothnessNorm s N (fun n ↦ (P ^ (s * s)) • binomPoly s α n)
        _ ≤ ((s + 1 : ℝ) * ((s + 2 : ℝ) ^ s)) * ((N : ℝ) / (N' : ℝ)) ^ s *
              (((4 * (s + 1) * P : ℕ) : ℝ) ^ (2 * s + 1)) ^ s * R ^ E_prog := hpb
        _ ≤ R ^ E_pb1 * R ^ (s * (1 + E_P + E_eta)) *
              R ^ (s * (2 * s + 1) * (E_pb2 + E_P)) * R ^ E_prog :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
                (by positivity) (by positivity)) (by positivity)
        _ = R ^ E_pb := by rw [← pow_add, ← pow_add, ← pow_add]
        _ ≤ R ^ C_out := pow_le_pow_right₀ hR1 hle
    exact ⟨k, hk_ne, hk_char, hk_bd, hk_sm⟩

end QuotientGroup
