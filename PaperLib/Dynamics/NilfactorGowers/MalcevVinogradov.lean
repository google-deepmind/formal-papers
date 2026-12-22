module

public import PaperLib.Dynamics.NilfactorGowers.MalcevFactor
public import PaperLib.Dynamics.NilfactorGowers.BracketEquidistribution

/-!
# Orbit Normalization, Downward Vinogradov Induction, and Cases B1 / A

Coordinate-level preparation for the Green–Tao nilmanifold equidistribution induction:

* Section 1 (`exists_coordPolySeq_deg1_normalized`, `smoothnessNorm_sum_mul_rightInt`,
  `exists_leftShift_leftMalcevLip`, `small_N_coord_obstruction`): degree-1 linear normalization,
  left-shift Lipschitz bound, and the trivial small-$N$ horizontal character obstruction.
* Section 2 (`realFwdDiff_choosePoly`, `downward_vinogradov_approx`): iterated forward-difference
  identities for binomial polynomials and downward Vinogradov induction from degree $d^*$ down
  to degree $2$.
* Section 3 (`case_B1_obstruction`, `case_A_bracket_obstruction`, `case_B2_vinogradov_coeffs`):
  extraction of horizontal-character obstructions in Case B1 ($m = 0$) and Case A ($B_m \ne 0$,
  via `bracket_poly_dichotomy`), plus Case B2 ($m \ne 0, B_m = 0$) Vinogradov coefficient
  approximation for Reduction 3.
-/

@[expose] public section

open AddCircle Filter MeasureTheory Metric Set Topology
open scoped Real ENNReal Topology

namespace QuotientGroup

/-! ### Private Helpers for `AddCircle 1` and `realFwdDiff` -/

private lemma addCircle_coe_add_int (x : ℝ) (z : ℤ) :
    ((x + (z : ℝ) : ℝ) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) := by
  change (QuotientAddGroup.mk (x + (z : ℝ)) : AddCircle (1 : ℝ)) = QuotientAddGroup.mk x
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
  exact ⟨z, by simp⟩

private lemma addCircle_coe_int_eq_zero (z : ℤ) :
    ((z : ℝ) : AddCircle (1 : ℝ)) = 0 := by
  rw [← zero_add (z : ℝ), addCircle_coe_add_int]
  rfl

private lemma addCircle_norm_le_abs (x : ℝ) :
    ‖(x : AddCircle (1 : ℝ))‖ ≤ |x| := by
  rw [AddCircle.norm_eq]
  simp only [inv_one, one_mul, mul_one]
  simpa using round_le x 0

private lemma addCircle_norm_le_one (x : AddCircle (1 : ℝ)) : ‖x‖ ≤ 1 := by
  refine QuotientAddGroup.induction_on x fun a ↦ ?_
  change ‖(a : AddCircle (1 : ℝ))‖ ≤ 1
  rw [AddCircle.norm_eq]
  simp only [inv_one, one_mul, mul_one]
  linarith [abs_sub_round a]

private lemma addCircle_nsmul_coe (k : ℕ) (x : ℝ) :
    k • (x : AddCircle (1 : ℝ)) = (((k : ℝ) * x : ℝ) : AddCircle (1 : ℝ)) := by
  change k • (QuotientAddGroup.mk x : AddCircle (1 : ℝ)) = QuotientAddGroup.mk ((k : ℝ) * x)
  rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]

private lemma addCircle_coe_add (x y : ℝ) :
    ((x + y : ℝ) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) + (y : AddCircle (1 : ℝ)) :=
  QuotientAddGroup.mk_add _ _ _

private lemma addCircle_coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : AddCircle (1 : ℝ)) = ∑ i ∈ s, ((f i : ℝ) : AddCircle (1 : ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, addCircle_coe_add, ih]

private lemma iterFwdDiff_coe_real_eq (r : ℕ) (f : ℤ → ℝ) (n : ℤ) :
    iterFwdDiff r (fun m ↦ (f m : AddCircle (1 : ℝ))) n =
      ((realFwdDiff r f n : ℝ) : AddCircle (1 : ℝ)) := by
  induction r generalizing n with
  | zero => simp [iterFwdDiff_zero, realFwdDiff_zero]
  | succ r ih =>
    rw [iterFwdDiff_succ, realFwdDiff_succ, ih (n + 1), ih n]
    exact (QuotientAddGroup.mk_sub _ _ _).symm

private lemma realFwdDiff_add_fun (f g : ℤ → ℝ) (r : ℕ) (n : ℤ) :
    realFwdDiff r (fun m ↦ f m + g m) n = realFwdDiff r f n + realFwdDiff r g n := by
  induction r generalizing n with
  | zero => simp [realFwdDiff_zero]
  | succ r ih => rw [realFwdDiff_succ, realFwdDiff_succ, realFwdDiff_succ, ih (n + 1), ih n]; ring

private lemma realFwdDiff_sub_fun (f g : ℤ → ℝ) (r : ℕ) (n : ℤ) :
    realFwdDiff r (fun m ↦ f m - g m) n = realFwdDiff r f n - realFwdDiff r g n := by
  induction r generalizing n with
  | zero => simp [realFwdDiff_zero]
  | succ r ih => rw [realFwdDiff_succ, realFwdDiff_succ, realFwdDiff_succ, ih (n + 1), ih n]; ring

private lemma realFwdDiff_const_fun {r : ℕ} (hr : 1 ≤ r) (c : ℝ) (n : ℤ) :
    realFwdDiff r (fun _ ↦ c) n = 0 := by
  cases r with
  | zero => omega
  | succ r =>
    clear hr
    induction r generalizing n with
    | zero => simp [realFwdDiff_succ, realFwdDiff_zero]
    | succ r ih => rw [realFwdDiff_succ, ih (n + 1), ih n, sub_self]

private lemma realFwdDiff_sum_fun {ι : Type*} (s : Finset ι) (f : ι → ℤ → ℝ) (r : ℕ) (n : ℤ) :
    realFwdDiff r (fun m ↦ ∑ i ∈ s, f i m) n = ∑ i ∈ s, realFwdDiff r (f i) n := by
  induction r generalizing n with
  | zero => simp [realFwdDiff_zero]
  | succ r ih =>
    rw [realFwdDiff_succ, ih (n + 1), ih n, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (realFwdDiff_succ r (f i) n).symm

private lemma realFwdDiff_mul_const (f : ℤ → ℝ) (a : ℝ) (r : ℕ) (n : ℤ) :
    realFwdDiff r (fun m ↦ f m * a) n = realFwdDiff r f n * a := by
  induction r generalizing n with
  | zero => simp [realFwdDiff_zero]
  | succ r ih => rw [realFwdDiff_succ, ih (n + 1), ih n, ← sub_mul, ← realFwdDiff_succ]

private lemma smoothnessNorm_linear_eq {s N : ℕ} (hs : 1 ≤ s) (θ : ℝ) :
    smoothnessNorm s N (fun n ↦ (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ))) =
      (N : ℝ) * ‖(θ : AddCircle (1 : ℝ))‖ := by
  have h1 : realFwdDiff 1 (fun n : ℤ ↦ (n : ℝ) * θ) 0 = θ := by
    simp [realFwdDiff_succ, realFwdDiff_zero]
  have hge2 (j : ℕ) (hj : 2 ≤ j) : realFwdDiff j (fun n : ℤ ↦ (n : ℝ) * θ) 0 = 0 := by
    cases j with
    | zero => omega
    | succ k =>
      rw [realFwdDiff_succ_eq_shift]
      have hfun : (fun m : ℤ ↦ ((m + 1 : ℤ) : ℝ) * θ - (m : ℝ) * θ) = fun _ ↦ θ := by
        funext m; push_cast; ring
      rw [hfun]
      exact realFwdDiff_const_fun (by omega) θ 0
  refine le_antisymm ?_ ?_
  · rw [smoothnessNorm_le_iff (by positivity)]
    intro j hj
    have hjb := Finset.mem_Icc.mp hj
    rw [iterFwdDiff_coe_real_eq]
    by_cases hj1 : j = 1
    · subst hj1; rw [pow_one, h1]
    · rw [hge2 j (by omega)]
      change (N : ℝ) ^ j * ‖(0 : AddCircle (1 : ℝ))‖ ≤ _
      rw [norm_zero, mul_zero]; positivity
  · let P : ℤ → AddCircle (1 : ℝ) := fun n ↦ (((n : ℝ) * θ : ℝ) : AddCircle (1 : ℝ))
    have hmem : 1 ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr ⟨le_rfl, hs⟩
    have hle := (smoothnessNorm_le_iff (smoothnessNorm_nonneg s N P)).mp le_rfl 1 hmem
    simpa only [P, pow_one, iterFwdDiff_coe_real_eq, h1] using hle

/-! ### Section 1: Orbit Normalization, Left-Shift Lipschitz, and Small-$N$ Obstruction -/

/-- Degree-1 linear normalization: right-multiplying a polynomial sequence with `g 0 = 0` by an
integer polynomial sequence supported on degree-1 coordinates achieves `|g' 1 r| ≤ 1 / 2` for all
degree-1 coordinates while preserving `g' 0 = 0` and `IsCoordPolySeq deg c`. -/
theorem exists_coordPolySeq_deg1_normalized {s d : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    {g : ℤ → Fin d → ℝ} (hg : IsCoordPolySeq deg c g) (hg0 : g 0 = 0) :
    ∃ (g' : ℤ → Fin d → ℝ) (γ : ℤ → Fin d → ℤ),
      IsCoordPolySeq deg c g' ∧
      g' 0 = 0 ∧
      (∀ r : Fin d, deg r = 1 → |g' 1 r| ≤ 1 / 2) ∧
      (∀ n : ℤ, g' n = malcevMul c (g n) (fun r ↦ (γ n r : ℝ))) := by
  let γ : ℤ → Fin d → ℤ := fun n r ↦ if deg r = 1 then -n * round (g 1 r) else 0
  have hγ_poly : IsCoordPolySeq deg c (fun n r ↦ (γ n r : ℝ)) := by
    refine ⟨fun r ↦ if deg r = 1 then Polynomial.C (-(round (g 1 r) : ℝ)) * Polynomial.X else 0,
      fun r ↦ ?_, fun n ↦ funext fun r ↦ ?_⟩
    · by_cases hr : deg r = 1
      · simp only [hr, ↓reduceIte]
        exact ⟨fun h ↦ by omega, (Polynomial.natDegree_C_mul_le _ _).trans (by simp)⟩
      · simp [hr]
    · by_cases hr : deg r = 1
      · simp only [γ, hr, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          Int.cast_mul, Int.cast_neg]
        ring
      · simp only [γ, hr, ↓reduceIte, Int.cast_zero, Polynomial.eval_zero]
  let g' : ℤ → Fin d → ℝ := fun n ↦ malcevMul c (g n) (fun r ↦ (γ n r : ℝ))
  refine ⟨g', γ, hg.malcevMul hc.strict hc.graded hγ_poly, ?_, ?_, fun _ ↦ rfl⟩
  · have hγ0 : (fun r : Fin d ↦ (γ 0 r : ℝ)) = 0 := by
      funext r; dsimp only [γ]; split_ifs <;> simp
    dsimp only [g']
    rw [hg0, hγ0, malcevMul_zero_left hc.strict hc.skew]
  · intro r hr
    dsimp only [g']
    rw [malcevMul_eq_add_of_deg_eq_one hc _ _ hr]
    have hγ1 : (γ 1 r : ℝ) = -(round (g 1 r) : ℝ) := by
      simp only [γ, hr, ↓reduceIte, neg_mul, one_mul, Int.cast_neg]
    rw [hγ1, ← sub_eq_add_neg]
    exact abs_sub_round (g 1 r)

/-- Right-multiplication by any integer sequence preserves the `AddCircle 1` smoothness norm along
every coordinate horizontal character `k`. -/
theorem smoothnessNorm_sum_mul_rightInt {s d N : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    {k : Fin d → ℤ} (hk : IsCoordHorizChar c k) {g g' : ℤ → Fin d → ℝ} {γ : ℤ → Fin d → ℤ}
    (hrel : ∀ n : ℤ, g' n = malcevMul c (g n) (fun r ↦ (γ n r : ℝ))) :
    smoothnessNorm s N (fun n ↦ ((∑ r : Fin d, (k r : ℝ) * g' n r : ℝ) : AddCircle (1 : ℝ))) =
      smoothnessNorm s N (fun n ↦ ((∑ r : Fin d, (k r : ℝ) * g n r : ℝ) : AddCircle (1 : ℝ))) := by
  congr 1
  funext n
  rw [hrel n]
  have hmul : ∑ r : Fin d, (k r : ℝ) * malcevMul c (g n) (fun i ↦ (γ n i : ℝ)) r =
      ∑ r : Fin d, (k r : ℝ) * g n r + ∑ r : Fin d, (k r : ℝ) * (γ n r : ℝ) := by
    simpa only [Algebra.algebraMap_self, RingHom.id_apply] using
      sum_mul_malcevMul_of_isCoordHorizChar (A := ℝ) hc.strict hk (g n) (fun i ↦ (γ n i : ℝ))
  rw [hmul]
  have hint : ∑ r : Fin d, (k r : ℝ) * (γ n r : ℝ) = ((∑ r : Fin d, k r * γ n r : ℤ) : ℝ) := by
    push_cast; rfl
  rw [hint]
  exact addCircle_coe_add_int _ _

/-- Left-translation of an observable `F` by `g₀ ∈ [-1, 1]^d` preserves global left-Lipschitzness
with polynomial distortion in `Q`. -/
theorem exists_leftShift_leftMalcevLip (d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ E : ℕ,
      ∀ {s : ℕ} {Q B L : ℝ} {deg : Fin d → ℕ} {c : Fin d → Fin d → Fin d → ℝ}
        {g₀ : Fin d → ℝ} {F : (Fin d → ℝ) → ℂ},
        IsCoordMalcev s d Q deg c →
        (∀ r : Fin d, |g₀ r| ≤ 1) →
        0 ≤ B → (∀ x, ‖F x‖ ≤ B) →
        0 ≤ L → IsLeftMalcevLip c L F →
        IsLeftMalcevLip c (2 * B + L * C * Q ^ E) (fun x ↦ F (malcevMul c g₀ x)) := by
  obtain ⟨Ci, hCi, Ei, hBi⟩ := exists_malcevInv_bound d
  obtain ⟨Cm, hCm, Em, hBm⟩ := exists_malcevMul_bound d
  obtain ⟨Cl, hCl, El, hLl⟩ := exists_malcevMul_lip d
  let C_big : ℝ := Cm * Ci
  have hC_big : 1 ≤ C_big := one_le_mul_of_one_le_of_one_le hCm hCi
  let E_big : ℕ := Em + Ei
  let C_tot : ℝ := ((d : ℝ) + 1) * Cl * C_big ^ El * Cl
  have hC_tot : 1 ≤ C_tot := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd1 hCl)
        (one_le_pow₀ hC_big)) hCl
  let E_tot : ℕ := El * (E_big + 1) + El
  refine ⟨C_tot, hC_tot, E_tot, fun {s Q B L deg c g₀ F} hc hg₀ hB hF_bd hL hF_lip ε u ↦ ?_⟩
  set δ : ℝ := ∑ r : Fin d, |ε r|
  have hδ0 : 0 ≤ δ := Finset.sum_nonneg fun r _ ↦ abs_nonneg _
  have hQ1 : 1 ≤ Q := by linarith [hc.2.2.1]
  by_cases hδ1 : 1 ≤ δ
  · have htri : ‖F (malcevMul c g₀ (malcevMul c ε u)) - F (malcevMul c g₀ u)‖ ≤ 2 * B := by
      calc _ ≤ ‖F (malcevMul c g₀ (malcevMul c ε u))‖ + ‖F (malcevMul c g₀ u)‖ := norm_sub_le _ _
        _ ≤ B + B := add_le_add (hF_bd _) (hF_bd _)
        _ = 2 * B := by ring
    have hnonneg : 0 ≤ L * C_tot * Q ^ E_tot := by positivity
    calc _ ≤ 2 * B := htri
      _ ≤ 2 * B * δ := le_mul_of_one_le_right (by linarith) hδ1
      _ ≤ (2 * B + L * C_tot * Q ^ E_tot) * δ :=
          mul_le_mul_of_nonneg_right (by linarith) hδ0
  · push Not at hδ1
    have hε_le_δ (i : Fin d) : |ε i| ≤ δ :=
      Finset.single_le_sum (f := fun r : Fin d ↦ |ε r|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    have hε_le_one (i : Fin d) : |ε i| ≤ 1 := (hε_le_δ i).trans hδ1.le
    let ε' : Fin d → ℝ := malcevMul c (malcevMul c g₀ ε) (malcevInv c g₀)
    have hassoc := hc.2.2.2.2.2.2.2.2.2.2
    have hconj : malcevMul c g₀ (malcevMul c ε u) = malcevMul c ε' (malcevMul c g₀ u) := by
      dsimp only [ε']
      rw [malcevMul_assoc hc.strict hassoc, ← malcevMul_assoc hc.strict hassoc (malcevInv c g₀),
        malcevMul_inv_left hc.strict hc.skew, malcevMul_zero_left hc.strict hc.skew,
        malcevMul_assoc hc.strict hassoc]
    have hzero : malcevMul c (malcevMul c g₀ 0) (malcevInv c g₀) = 0 := by
      rw [malcevMul_zero_right hc.strict, malcevMul_inv_right hc.strict hc.skew]
    set M_big : ℝ := C_big * Q ^ E_big
    have hM_big1 : 1 ≤ M_big := one_le_mul_of_one_le_of_one_le hC_big (one_le_pow₀ hQ1)
    have hinv_bd (i : Fin d) : |malcevInv c g₀ i| ≤ M_big := by
      have h1 := hBi c Q 1 g₀ hQ1 le_rfl hc.abs_c_le hg₀ i
      rw [mul_one] at h1
      have hQpow : Q ^ Ei ≤ Q ^ E_big := pow_le_pow_right₀ hQ1 (Nat.le_add_left Ei Em)
      calc |malcevInv c g₀ i| ≤ Ci * Q ^ Ei := h1
        _ ≤ C_big * Q ^ E_big := mul_le_mul (le_mul_of_one_le_left (by positivity) hCm)
            hQpow (by positivity) (by positivity)
    have hmul_bd (v : Fin d → ℝ) (hv : ∀ i, |v i| ≤ 1) (i : Fin d) :
        |malcevMul c g₀ v i| ≤ M_big := by
      have h1 := hBm c Q 1 g₀ v hQ1 le_rfl hc.abs_c_le hg₀ hv i
      rw [mul_one] at h1
      have hQpow : Q ^ Em ≤ Q ^ E_big := pow_le_pow_right₀ hQ1 (Nat.le_add_right Em Ei)
      calc |malcevMul c g₀ v i| ≤ Cm * Q ^ Em := h1
        _ ≤ C_big * Q ^ E_big := mul_le_mul (le_mul_of_one_le_right (by positivity) hCi)
            hQpow (by positivity) (by positivity)
    have hdiff1 (i : Fin d) : |malcevMul c g₀ ε i - malcevMul c g₀ 0 i| ≤ Cl * Q ^ El * δ := by
      have h1 := hLl c Q 1 δ g₀ ε g₀ 0 hQ1 le_rfl hδ0 hc.abs_c_le hg₀ hε_le_one hg₀
        (fun j ↦ by simp) (fun j ↦ by simp [hδ0]) (fun j ↦ by simpa using hε_le_δ j) i
      simpa only [mul_one] using h1
    set δ₁ : ℝ := Cl * Q ^ El * δ
    have hδ₁ : 0 ≤ δ₁ := by positivity
    have hε'_bd (r : Fin d) : |ε' r| ≤ Cl * C_big ^ El * Cl * Q ^ E_tot * δ := by
      have h1 := hLl c Q M_big δ₁ (malcevMul c g₀ ε) (malcevInv c g₀)
        (malcevMul c g₀ 0) (malcevInv c g₀) hQ1 hM_big1 hδ₁ hc.abs_c_le
        (hmul_bd ε hε_le_one) hinv_bd (hmul_bd 0 (fun j ↦ by simp)) hinv_bd
        hdiff1 (fun j ↦ by simp [hδ₁]) r
      rw [hzero, Pi.zero_apply, sub_zero] at h1
      have hpow : (Q * M_big) ^ El = C_big ^ El * Q ^ (El * (E_big + 1)) := by
        dsimp only [M_big]
        rw [show Q * (C_big * Q ^ E_big) = C_big * Q ^ (E_big + 1) by rw [pow_succ]; ring,
          mul_pow, ← pow_mul, mul_comm (E_big + 1) El]
      calc |ε' r| ≤ Cl * (Q * M_big) ^ El * δ₁ := h1
        _ = Cl * C_big ^ El * Cl * Q ^ E_tot * δ := by
            rw [hpow]; dsimp only [δ₁, E_tot]; rw [pow_add]; ring
    have hsum_ε' : ∑ r : Fin d, |ε' r| ≤ C_tot * Q ^ E_tot * δ := by
      calc ∑ r : Fin d, |ε' r|
        _ ≤ ∑ _r : Fin d, (Cl * C_big ^ El * Cl * Q ^ E_tot * δ) :=
            Finset.sum_le_sum fun r _ ↦ hε'_bd r
        _ = (d : ℝ) * (Cl * C_big ^ El * Cl * Q ^ E_tot * δ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ((d : ℝ) + 1) * (Cl * C_big ^ El * Cl * Q ^ E_tot * δ) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = C_tot * Q ^ E_tot * δ := by dsimp only [C_tot]; ring
    dsimp only
    rw [hconj]
    calc ‖F (malcevMul c ε' (malcevMul c g₀ u)) - F (malcevMul c g₀ u)‖
      _ ≤ L * ∑ r : Fin d, |ε' r| := hF_lip ε' (malcevMul c g₀ u)
      _ ≤ L * (C_tot * Q ^ E_tot * δ) := mul_le_mul_of_nonneg_left hsum_ε' hL
      _ ≤ (2 * B + L * C_tot * Q ^ E_tot) * δ := by
          have : 0 ≤ 2 * B * δ := by positivity
          linarith

/-- Trivial horizontal character obstruction for small `N`: the first basis coordinate `e₀` is
always a nonzero horizontal character with coefficient bound `1` and smoothness norm `≤ N^s`. -/
theorem small_N_coord_obstruction {s d N : ℕ} {Q : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c) (hN : 1 ≤ N)
    (g : ℤ → Fin d → ℝ) :
    ∃ k : Fin d → ℤ, k ≠ 0 ∧ IsCoordHorizChar c k ∧
      (∀ r : Fin d, |(k r : ℝ)| ≤ 1) ∧
      smoothnessNorm s N
        (fun n ↦ ((∑ r : Fin d, (k r : ℝ) * g n r : ℝ) : AddCircle (1 : ℝ))) ≤ (N : ℝ) ^ s := by
  let i0 : Fin d := ⟨0, hc.2.1⟩
  let k : Fin d → ℤ := Pi.single i0 1
  refine ⟨k, ?_, ?_, ?_, ?_⟩
  · intro h0
    have := congrFun h0 i0
    simp [k] at this
  · intro i j
    rw [Finset.sum_eq_single i0]
    · have hle : i0 ≤ max i j := Nat.zero_le _
      rw [hc.strict i j i0 hle, mul_zero]
    · intro r _ hr; simp [k, Pi.single_eq_of_ne hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro r
    by_cases hr : r = i0
    · subst hr; simp [k]
    · simp [k, Pi.single_eq_of_ne hr]
  · rw [smoothnessNorm_le_iff (by positivity)]
    intro j hj
    have hjb := Finset.mem_Icc.mp hj
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    calc (N : ℝ) ^ j * ‖iterFwdDiff j _ 0‖
      _ ≤ (N : ℝ) ^ j * 1 := mul_le_mul_of_nonneg_left (addCircle_norm_le_one _) (by positivity)
      _ = (N : ℝ) ^ j := mul_one _
      _ ≤ (N : ℝ) ^ s := pow_le_pow_right₀ hN1 hjb.2

/-! ### Section 2: Binomial Forward Differences and Downward Vinogradov Induction -/

theorem realFwdDiff_choosePoly : ∀ (r j : ℕ) (n : ℤ),
    realFwdDiff r (fun m : ℤ ↦ ((Ring.choose m j : ℤ) : ℝ)) n =
      if r ≤ j then ((Ring.choose n (j - r) : ℤ) : ℝ) else 0
  | 0, j, n => by simp [realFwdDiff_zero]
  | r + 1, j, n => by
    rw [realFwdDiff_succ, realFwdDiff_choosePoly r j (n + 1), realFwdDiff_choosePoly r j n]
    by_cases hrj : r + 1 ≤ j
    · have hr : r ≤ j := by omega
      simp only [hrj, hr, ↓reduceIte]
      have hsub : j - r = (j - (r + 1)) + 1 := by omega
      rw [hsub, Ring.choose_succ_succ, Int.cast_add, add_sub_cancel_right]
    · by_cases hr : r ≤ j
      · have heq : j - r = 0 := by omega
        simp only [hrj, hr, heq, ↓reduceIte, Ring.choose_zero_right, Int.cast_one, sub_self]
      · simp only [hrj, hr, ↓reduceIte, sub_self]

theorem realFwdDiff_choosePoly_zero (r j : ℕ) :
    realFwdDiff r (fun m : ℤ ↦ ((Ring.choose m j : ℤ) : ℝ)) 0 = if j = r then 1 else 0 := by
  rw [realFwdDiff_choosePoly]
  by_cases h : j = r
  · subst h; simp
  · by_cases hrj : r ≤ j
    · have hne : j - r ≠ 0 := by omega
      cases hm : j - r with
      | zero => omega
      | succ m => simp [hrj, h, Ring.choose_zero_succ]
    · simp [hrj, h]

theorem realFwdDiff_choosePoly_shift_sub (r j : ℕ) (h : ℤ) :
    realFwdDiff r (fun m : ℤ ↦ ((Ring.choose (m + h) j : ℤ) : ℝ) - ((Ring.choose m j : ℤ) : ℝ)) 0 =
      if r < j then ((Ring.choose h (j - r) : ℤ) : ℝ) else 0 := by
  rw [realFwdDiff_sub_fun, realFwdDiff_choosePoly_zero]
  have hshift : (fun m : ℤ ↦ ((Ring.choose (m + h) j : ℤ) : ℝ)) =
      fun m : ℤ ↦ ∑ k ∈ Finset.range (j + 1),
        ((Ring.choose m k : ℤ) : ℝ) * ((Ring.choose h (j - k) : ℤ) : ℝ) := by
    funext m
    rw [← choosePoly_eval_int, add_comm m h, choosePoly_eval_add_int]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [choosePoly_eval_int, choosePoly_eval_int]; ring
  rw [hshift, realFwdDiff_sum_fun]
  have hsum : ∑ k ∈ Finset.range (j + 1),
      realFwdDiff r (fun m : ℤ ↦ ((Ring.choose m k : ℤ) : ℝ) *
        ((Ring.choose h (j - k) : ℤ) : ℝ)) 0 =
      if r ≤ j then ((Ring.choose h (j - r) : ℤ) : ℝ) else 0 := by
    by_cases hrj : r ≤ j
    · simp only [hrj, ↓reduceIte]
      rw [Finset.sum_eq_single r]
      · rw [realFwdDiff_mul_const, realFwdDiff_choosePoly_zero]
        simp
      · intro k _ hk
        rw [realFwdDiff_mul_const, realFwdDiff_choosePoly_zero]
        simp [hk]
      · intro hr; exact absurd (Finset.mem_range.mpr (by omega)) hr
    · simp only [hrj, ↓reduceIte]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hlt := Finset.mem_range.mp hk
      have hne : k ≠ r := by omega
      rw [realFwdDiff_mul_const, realFwdDiff_choosePoly_zero]
      simp [hne]
  rw [hsum]
  by_cases hlt : r < j
  · have hle : r ≤ j := hlt.le
    have hne : j ≠ r := by omega
    simp [hlt, hle, hne]
  · by_cases heq : j = r
    · subst heq; simp
    · have hnotle : ¬ r ≤ j := by omega
      simp [hlt, heq, hnotle]

/-- Downward Vinogradov induction: given a dense set `S ⊆ [1, H]` on which the shifted binomial
polynomials `c_ξ r + ∑_{l = r + 1}^{d*} C(h, l - r) β_l` are `≤ M_sm / N^r` mod 1 for every
`1 ≤ r ≤ d* - 1`, all coefficients `β_j` (`2 ≤ j ≤ d*`) are simultaneously rationally approximated
with a common denominator `q ≤ (4 / ρ)^s`. -/
theorem downward_vinogradov_approx {s d_star H N : ℕ} {ρ M_sm : ℝ}
    {β c_ξ : ℕ → ℝ} {S : Finset ℕ}
    (hs : 1 ≤ s) (hd2 : 2 ≤ d_star) (hds : d_star ≤ s)
    (hH1 : 1 ≤ H) (hHN : H ≤ N) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hM1 : 1 ≤ M_sm)
    (hS_sub : S ⊆ Finset.Icc 1 H) (hS_card : ρ * (H : ℝ) ≤ (S.card : ℝ))
    (hH_lb : 32 ≤ ρ * (H : ℝ))
    (hN_lb : 64 * ((s + 1 : ℝ) * (M_sm *
      ((32 * ((s : ℝ) + 2) / ρ) * ((N : ℝ) / (H : ℝ))) ^ s)) ≤ ρ * (N : ℝ))
    (hclose : ∀ h ∈ S, ∀ r ∈ Finset.Icc 1 (d_star - 1),
      ‖((c_ξ r + ∑ l ∈ Finset.Icc (r + 1) d_star,
        ((Ring.choose (h : ℤ) (l - r) : ℤ) : ℝ) * β l : ℝ) : AddCircle (1 : ℝ))‖ ≤
        M_sm / (N : ℝ) ^ r) :
    ∃ (q_tot : ℕ) (a : ℕ → ℤ),
      1 ≤ q_tot ∧ (q_tot : ℝ) ≤ (4 / ρ) ^ s ∧
      ∀ j ∈ Finset.Icc 2 d_star,
        |β j - (a j : ℝ) / (q_tot : ℝ)| ≤
          M_sm * ((32 * ((s : ℝ) + 2) / ρ) * ((N : ℝ) / (H : ℝ))) ^ s / (N : ℝ) ^ j := by
  have hN1 : 1 ≤ N := hH1.trans hHN
  have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNH1 : (1 : ℝ) ≤ (N : ℝ) / (H : ℝ) := (one_le_div hH_pos).mpr (by exact_mod_cast hHN)
  set K_v : ℝ := (32 * ((s : ℝ) + 2) / ρ) * ((N : ℝ) / (H : ℝ))
  have h4ρ_le_Kv : 4 / ρ ≤ K_v := by
    have h1 : (4 : ℝ) ≤ 32 * ((s : ℝ) + 2) := by linarith [Nat.cast_nonneg (α := ℝ) s]
    have h2 : 4 / ρ ≤ 32 * ((s : ℝ) + 2) / ρ := div_le_div_of_nonneg_right h1 hρ0.le
    exact h2.trans (le_mul_of_one_le_right (by positivity) hNH1)
  have h4ρ1 : 1 ≤ 4 / ρ := by
    rw [le_div_iff₀ hρ0]; linarith
  have hKv1 : 1 ≤ K_v := h4ρ1.trans h4ρ_le_Kv
  have hstep : ∀ k : ℕ, k ≤ d_star - 1 →
      ∃ (q : ℕ) (a : ℕ → ℤ),
        1 ≤ q ∧ (q : ℝ) ≤ (4 / ρ) ^ k ∧
        ∀ j ∈ Finset.Icc (d_star + 1 - k) d_star,
          |(q : ℝ) * β j - (a j : ℝ)| ≤ M_sm * K_v ^ k / (N : ℝ) ^ j := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨1, fun _ ↦ 0, le_rfl, by simp, fun j hj ↦ ?_⟩
      have hjb := Finset.mem_Icc.mp hj
      omega
    | succ k ih =>
      intro hk_le
      obtain ⟨q_k, a_k, hqk1, hqk_le, hqk_approx⟩ := ih (by omega)
      set j₀ : ℕ := d_star - k
      set r : ℕ := j₀ - 1
      have hj₀_ge2 : 2 ≤ j₀ := by omega
      have hr_mem : r ∈ Finset.Icc 1 (d_star - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hr_pos : 1 ≤ r := by omega
      set E_k : ℝ := M_sm * K_v ^ k
      have hEk1 : 1 ≤ E_k := one_le_mul_of_one_le_of_one_le hM1 (one_le_pow₀ hKv1)
      have hqk_M_le : (q_k : ℝ) * M_sm ≤ E_k := by
        calc (q_k : ℝ) * M_sm ≤ (4 / ρ) ^ k * M_sm :=
              mul_le_mul_of_nonneg_right hqk_le (by positivity)
          _ ≤ K_v ^ k * M_sm :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (by positivity) h4ρ_le_Kv k) (by positivity)
          _ = E_k := mul_comm _ _
      set ε_k : ℝ := ((q_k : ℝ) * M_sm + (s : ℝ) * E_k) / (N : ℝ) ^ r
      have hε_pos : 0 < ε_k := by
        have hnum : (0 : ℝ) < (q_k : ℝ) * M_sm + (s : ℝ) * E_k := by positivity
        exact div_pos hnum (by positivity)
      have hε_le : ε_k ≤ ρ / 64 := by
        have hEk_le_Es : E_k ≤ M_sm * K_v ^ s :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hKv1 (by omega)) (by positivity)
        have hNr_ge : (N : ℝ) ≤ (N : ℝ) ^ r := by
          have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
          simpa only [pow_one] using pow_le_pow_right₀ hN1R hr_pos
        have hnum_le : (q_k : ℝ) * M_sm + (s : ℝ) * E_k ≤ ((s + 1 : ℝ) * (M_sm * K_v ^ s)) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) s]
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 64)]
        calc ((q_k : ℝ) * M_sm + (s : ℝ) * E_k) * 64
          _ ≤ 64 * ((s + 1 : ℝ) * (M_sm * K_v ^ s)) := by linarith
          _ ≤ ρ * (N : ℝ) := hN_lb
          _ ≤ ρ * (N : ℝ) ^ r := mul_le_mul_of_nonneg_left hNr_ge hρ0.le
      have hS_close (h : ℕ) (hh : h ∈ S) :
          ‖(((h : ℝ) * ((q_k : ℝ) * β j₀) + (q_k : ℝ) * c_ξ r : ℝ) : AddCircle (1 : ℝ))‖ ≤
            ε_k := by
        have hh_icc := Finset.mem_Icc.mp (hS_sub hh)
        have hhN : h ≤ N := hh_icc.2.trans hHN
        have h1 := hclose h hh r hr_mem
        have hmul_qk : ‖(((q_k : ℝ) * (c_ξ r + ∑ l ∈ Finset.Icc (r + 1) d_star,
            ((Ring.choose (h : ℤ) (l - r) : ℤ) : ℝ) * β l) : ℝ) : AddCircle (1 : ℝ))‖ ≤
            (q_k : ℝ) * (M_sm / (N : ℝ) ^ r) := by
          rw [← addCircle_nsmul_coe q_k]
          exact (norm_nsmul_le (n := q_k)).trans
            (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg q_k))
        have hsplit : (q_k : ℝ) * (c_ξ r + ∑ l ∈ Finset.Icc (r + 1) d_star,
              ((Ring.choose (h : ℤ) (l - r) : ℤ) : ℝ) * β l) =
            ((h : ℝ) * ((q_k : ℝ) * β j₀) + (q_k : ℝ) * c_ξ r) +
              ∑ l ∈ Finset.Icc (j₀ + 1) d_star,
                ((Ring.choose (h : ℤ) (l - r) : ℤ) : ℝ) * ((q_k : ℝ) * β l) := by
          have hr1 : r + 1 = j₀ := Nat.sub_add_cancel (by omega)
          rw [hr1, ← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)]
          have hdiff : (Finset.Icc j₀ d_star).erase j₀ = Finset.Icc (j₀ + 1) d_star := by
            ext l; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
          have hj0_ch : ((Ring.choose (h : ℤ) (j₀ - r) : ℤ) : ℝ) = (h : ℝ) := by
            have : j₀ - r = 1 := by omega
            rw [this, Ring.choose_one_right, Int.cast_natCast]
          rw [hdiff, hj0_ch, mul_add, mul_add, Finset.mul_sum]
          have hsum_eq : ∑ l ∈ Finset.Icc (j₀ + 1) d_star,
              (q_k : ℝ) * (((Ring.choose (h : ℤ) (l - r) : ℤ) : ℝ) * β l) =
              ∑ l ∈ Finset.Icc (j₀ + 1) d_star,
                ((Ring.choose (h : ℤ) (l - r) : ℤ) : ℝ) * ((q_k : ℝ) * β l) :=
            Finset.sum_congr rfl fun l _ ↦ by ring
          rw [hsum_eq]; ring
        have htail : ‖((∑ l ∈ Finset.Icc (j₀ + 1) d_star,
            ((Ring.choose (h : ℤ) (l - r) : ℤ) : ℝ) * ((q_k : ℝ) * β l) : ℝ) :
              AddCircle (1 : ℝ))‖ ≤ (s : ℝ) * E_k / (N : ℝ) ^ r := by
          rw [addCircle_coe_sum]
          refine (norm_sum_le _ _).trans ?_
          have hterm (l : ℕ) (hl : l ∈ Finset.Icc (j₀ + 1) d_star) :
              ‖((((Ring.choose (h : ℤ) (l - r) : ℤ) : ℝ) * ((q_k : ℝ) * β l) : ℝ) :
                AddCircle (1 : ℝ))‖ ≤ E_k / (N : ℝ) ^ r := by
            have hlb := Finset.mem_Icc.mp hl
            have hl_mem : l ∈ Finset.Icc (d_star + 1 - k) d_star :=
              Finset.mem_Icc.mpr ⟨by omega, hlb.2⟩
            have happrox := hqk_approx l hl_mem
            have hsub_int : (((Ring.choose (h : ℤ) (l - r) : ℤ) : ℝ) * ((q_k : ℝ) * β l) : ℝ) =
                ((Ring.choose (h : ℤ) (l - r) : ℤ) : ℝ) * ((q_k : ℝ) * β l - (a_k l : ℝ)) +
                  ((Ring.choose (h : ℤ) (l - r) * a_k l : ℤ) : ℝ) := by
              push_cast; ring
            rw [hsub_int, addCircle_coe_add_int]
            refine (addCircle_norm_le_abs _).trans ?_
            rw [abs_mul]
            have hch_le : |((Ring.choose (h : ℤ) (l - r) : ℤ) : ℝ)| ≤ (N : ℝ) ^ (l - r) := by
              rw [← choosePoly_eval_int, Int.cast_natCast]
              exact (abs_choosePoly_eval_nat_le (l - r) h).trans
                (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hhN) _)
            calc |((Ring.choose (h : ℤ) (l - r) : ℤ) : ℝ)| * |(q_k : ℝ) * β l - (a_k l : ℝ)|
              _ ≤ (N : ℝ) ^ (l - r) * (E_k / (N : ℝ) ^ l) :=
                  mul_le_mul hch_le happrox (abs_nonneg _) (by positivity)
              _ = E_k / (N : ℝ) ^ r := by
                  have hNl : (N : ℝ) ^ l = (N : ℝ) ^ (l - r) * (N : ℝ) ^ r := by
                    rw [← pow_add, Nat.sub_add_cancel (by omega)]
                  rw [hNl]
                  have hNr_ne : (N : ℝ) ^ r ≠ 0 := by positivity
                  have hNlr_ne : (N : ℝ) ^ (l - r) ≠ 0 := by positivity
                  field_simp [hNr_ne, hNlr_ne]
          calc ∑ l ∈ Finset.Icc (j₀ + 1) d_star,
                ‖((((Ring.choose (h : ℤ) (l - r) : ℤ) : ℝ) * ((q_k : ℝ) * β l) : ℝ) :
                  AddCircle (1 : ℝ))‖
            _ ≤ ∑ _l ∈ Finset.Icc (j₀ + 1) d_star, (E_k / (N : ℝ) ^ r) :=
                Finset.sum_le_sum hterm
            _ = ((Finset.Icc (j₀ + 1) d_star).card : ℝ) * (E_k / (N : ℝ) ^ r) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (s : ℝ) * (E_k / (N : ℝ) ^ r) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have hcard : (Finset.Icc (j₀ + 1) d_star).card ≤ s := by
                  rw [Nat.card_Icc]; omega
                exact_mod_cast hcard
            _ = (s : ℝ) * E_k / (N : ℝ) ^ r := by ring
        rw [hsplit, addCircle_coe_add] at hmul_qk
        have htri := norm_sub_le
          ((((h : ℝ) * ((q_k : ℝ) * β j₀) + (q_k : ℝ) * c_ξ r : ℝ) : AddCircle (1 : ℝ)) +
            ((∑ l ∈ Finset.Icc (j₀ + 1) d_star,
              ((Ring.choose (h : ℤ) (l - r) : ℤ) : ℝ) * ((q_k : ℝ) * β l) : ℝ) :
                AddCircle (1 : ℝ)))
          ((∑ l ∈ Finset.Icc (j₀ + 1) d_star,
            ((Ring.choose (h : ℤ) (l - r) : ℤ) : ℝ) * ((q_k : ℝ) * β l) : ℝ) :
              AddCircle (1 : ℝ))
        rw [add_sub_cancel_right] at htri
        calc _ ≤ (q_k : ℝ) * (M_sm / (N : ℝ) ^ r) + (s : ℝ) * E_k / (N : ℝ) ^ r :=
              htri.trans (add_le_add hmul_qk htail)
          _ = ε_k := by dsimp only [ε_k]; ring
      obtain ⟨q_step, hqstep1, hqstep_le, hqstep_norm⟩ :=
        vinogradov_linear_recurrence hH1 hρ0 hε_pos hH_lb hε_le hS_sub hS_card hS_close
      let q_next : ℕ := q_step * q_k
      let a_next : ℕ → ℤ := fun j ↦
        if j = j₀ then round ((q_next : ℝ) * β j₀) else (q_step : ℤ) * a_k j
      refine ⟨q_next, a_next, Nat.mul_pos hqstep1 hqk1, ?_, fun j hj ↦ ?_⟩
      · rw [Nat.cast_mul, pow_succ']
        exact mul_le_mul hqstep_le hqk_le (Nat.cast_nonneg _) (by positivity)
      · have hjb := Finset.mem_Icc.mp hj
        by_cases hjeq : j = j₀
        · subst hjeq
          simp only [a_next, ↓reduceIte]
          have hnorm_eq : ‖(((q_next : ℝ) * β j₀ : ℝ) : AddCircle (1 : ℝ))‖ =
              |(q_next : ℝ) * β j₀ - (round ((q_next : ℝ) * β j₀) : ℝ)| := by
            rw [AddCircle.norm_eq]; simp
          rw [← hnorm_eq]
          have hmul_eq : (q_next : ℝ) * β j₀ = (q_step : ℝ) * ((q_k : ℝ) * β j₀) := by
            dsimp only [q_next]; rw [Nat.cast_mul, mul_assoc]
          rw [hmul_eq]
          calc ‖(((q_step : ℝ) * ((q_k : ℝ) * β j₀) : ℝ) : AddCircle (1 : ℝ))‖
            _ ≤ 32 * ε_k / (ρ * (H : ℝ)) := hqstep_norm
            _ = (32 / ρ) * ((N : ℝ) / (H : ℝ)) * ((q_k : ℝ) * M_sm + (s : ℝ) * E_k) /
                  (N : ℝ) ^ j₀ := by
                have hNj0 : (N : ℝ) ^ j₀ = (N : ℝ) ^ r * (N : ℝ) := by
                  have hreq : j₀ = r + 1 := (Nat.sub_add_cancel (by omega)).symm
                  rw [hreq, pow_succ]
                dsimp only [ε_k]
                rw [hNj0]
                have hNr_ne : (N : ℝ) ^ r ≠ 0 := by positivity
                field_simp [hρ0.ne', hH_pos.ne', hN_pos.ne', hNr_ne]
            _ ≤ (32 / ρ) * ((N : ℝ) / (H : ℝ)) * (((s : ℝ) + 2) * E_k) / (N : ℝ) ^ j₀ := by
                refine div_le_div_of_nonneg_right ?_ (by positivity)
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                linarith
            _ = M_sm * K_v ^ (k + 1) / (N : ℝ) ^ j₀ := by
                dsimp only [E_k, K_v]; rw [pow_succ]; ring
        · have hj_mem : j ∈ Finset.Icc (d_star + 1 - k) d_star := by
            have hjb1 : d_star - k ≤ j := by
              have h1 := hjb.1
              rwa [Nat.add_sub_add_right] at h1
            have hgt : d_star - k < j := lt_of_le_of_ne hjb1 (Ne.symm hjeq)
            have hle' : d_star + 1 - k ≤ j := by
              rw [Nat.sub_add_comm (by omega : k ≤ d_star)]
              exact hgt
            exact Finset.mem_Icc.mpr ⟨hle', hjb.2⟩
          simp only [a_next, hjeq, ↓reduceIte]
          have hfac : (q_next : ℝ) * β j - (((q_step : ℤ) * a_k j : ℤ) : ℝ) =
              (q_step : ℝ) * ((q_k : ℝ) * β j - (a_k j : ℝ)) := by
            dsimp only [q_next]; push_cast; ring
          rw [hfac, abs_mul, abs_of_nonneg (Nat.cast_nonneg q_step)]
          calc (q_step : ℝ) * |(q_k : ℝ) * β j - (a_k j : ℝ)|
            _ ≤ (4 / ρ) * (E_k / (N : ℝ) ^ j) :=
                mul_le_mul hqstep_le (hqk_approx j hj_mem) (abs_nonneg _) (by positivity)
            _ ≤ K_v * (E_k / (N : ℝ) ^ j) :=
                mul_le_mul_of_nonneg_right h4ρ_le_Kv (by positivity)
            _ = M_sm * K_v ^ (k + 1) / (N : ℝ) ^ j := by
                dsimp only [E_k]; rw [pow_succ]; ring
  obtain ⟨q_tot, a, hq1, hq_le, hq_approx⟩ := hstep (d_star - 1) le_rfl
  refine ⟨q_tot, a, hq1, hq_le.trans (pow_le_pow_right₀ h4ρ1 (by omega)), fun j hj ↦ ?_⟩
  have hj_mem : j ∈ Finset.Icc (d_star + 1 - (d_star - 1)) d_star := by
    have hjb := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, hjb.2⟩
  have h1 := hq_approx j hj_mem
  have hqR1 : (1 : ℝ) ≤ (q_tot : ℝ) := by exact_mod_cast hq1
  have hq_pos : (0 : ℝ) < (q_tot : ℝ) := by linarith
  have hdiv : |β j - (a j : ℝ) / (q_tot : ℝ)| = |(q_tot : ℝ) * β j - (a j : ℝ)| / (q_tot : ℝ) := by
    symm
    calc |(q_tot : ℝ) * β j - (a j : ℝ)| / (q_tot : ℝ)
      _ = |(q_tot : ℝ) * β j - (a j : ℝ)| / |(q_tot : ℝ)| := by rw [abs_of_pos hq_pos]
      _ = |((q_tot : ℝ) * β j - (a j : ℝ)) / (q_tot : ℝ)| := (abs_div _ _).symm
      _ = |β j - (a j : ℝ) / (q_tot : ℝ)| := by rw [sub_div, mul_div_cancel_left₀ _ hq_pos.ne']
  rw [hdiv]
  calc |(q_tot : ℝ) * β j - (a j : ℝ)| / (q_tot : ℝ)
    _ ≤ |(q_tot : ℝ) * β j - (a j : ℝ)| / 1 :=
        div_le_div₀ (abs_nonneg _) le_rfl zero_lt_one hqR1
    _ = |(q_tot : ℝ) * β j - (a j : ℝ)| := div_one _
    _ ≤ M_sm * K_v ^ (d_star - 1) / (N : ℝ) ^ j := h1
    _ ≤ M_sm * K_v ^ s / (N : ℝ) ^ j := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hKv1 (by omega)) (by positivity)

/-! ### Section 3: Cases B1, A, and B2 Extraction from Van der Corput -/

/-- Case B1 (`joinCharM deg h2 k_sq = 0`): `ξ = joinCharXi deg h2 k_sq` is directly a nonzero
horizontal character on `G` obeying the same smoothness bound `M_sm`. -/
theorem case_B1_obstruction {s d N : ℕ} {Q M_k M_sm : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (h2 : ∃ r : Fin d, 2 ≤ deg r) {g : ℤ → Fin d → ℝ} (hg : IsCoordPolySeq deg c g)
    (hg0 : g 0 = 0) {k_sq : Fin (joinQuotDim deg + 1) → ℤ}
    (hk_ne : k_sq ≠ 0) (hk_char : IsCoordHorizChar (cJoin deg h2 c) k_sq)
    (hk_bd : ∀ a, |(k_sq a : ℝ)| ≤ M_k)
    (hm0 : joinCharM deg h2 k_sq = 0)
    (h : ℤ)
    (hsm : smoothnessNorm s N
      (fun n ↦ ((∑ a : Fin (joinQuotDim deg + 1),
        (k_sq a : ℝ) * gJoinSeq deg h2 c g h n a : ℝ) : AddCircle (1 : ℝ))) ≤ M_sm) :
    ∃ k : Fin d → ℤ, k ≠ 0 ∧ IsCoordHorizChar c k ∧
      (∀ r : Fin d, |(k r : ℝ)| ≤ M_k) ∧
      smoothnessNorm s N
        (fun n ↦ ((∑ r : Fin d, (k r : ℝ) * g n r : ℝ) : AddCircle (1 : ℝ))) ≤ M_sm := by
  let ξ := joinCharXi deg h2 k_sq
  have hξ_ne : ξ ≠ 0 := (joinCharXi_or_joinCharM_ne_zero h2 hk_ne).resolve_right (not_not.mpr hm0)
  have hξ_char : IsCoordHorizChar c ξ := isCoordHorizChar_joinCharXi h2 hk_char
  have hξ_bd (r : Fin d) : |(ξ r : ℝ)| ≤ M_k := hk_bd _
  obtain ⟨c0, hc0⟩ := exists_const_sum_kJoin_gJoinSeq hc h2 hg hg0 hk_char h
  have hB0 (i j : Fin d) : joinBilinearB c 0 i j = 0 := by
    rw [joinBilinearB_def]; simp
  have hfun : (fun n : ℤ ↦ ((∑ a : Fin (joinQuotDim deg + 1),
      (k_sq a : ℝ) * gJoinSeq deg h2 c g h n a : ℝ) : AddCircle (1 : ℝ))) =
      fun n : ℤ ↦ ((∑ r : Fin d, (ξ r : ℝ) * g n r : ℝ) : AddCircle (1 : ℝ)) +
        (c0 : AddCircle (1 : ℝ)) := by
    funext n
    rw [hc0 n]
    have hsimp : ∑ r : Fin d, (joinCharXi deg h2 k_sq r : ℝ) * g n r +
        ∑ r : Fin d, (joinCharM deg h2 k_sq r : ℝ) * (g (n + h) r - g n r) +
        (n : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
          joinBilinearB c (joinCharM deg h2 k_sq) i j * g 1 i *
            Int.fract ((h : ℝ) * g 1 j)) +
        (n : ℝ) * (h : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
          if i < j then joinBilinearB c (joinCharM deg h2 k_sq) i j * g 1 i * g 1 j else 0) +
        c0 = ∑ r : Fin d, (ξ r : ℝ) * g n r + c0 := by
      simp only [ξ, hm0, hB0, Pi.zero_apply, Int.cast_zero, zero_mul, ite_self,
        Finset.sum_const_zero, mul_zero, add_zero]
    rw [hsimp, addCircle_coe_add]
  rw [hfun, smoothnessNorm_add_const] at hsm
  exact ⟨ξ, hξ_ne, hξ_char, hξ_bd, hsm⟩

/-- Case A (`∃ i₀ j₀, joinBilinearB c m i₀ j₀ ≠ 0`): applies `bracket_poly_dichotomy` to the
first forward difference `r = 1` of the Van der Corput character sum, producing a nonzero degree-1
horizontal character `k` on `G` with polynomial norm and smoothness bounds. -/
theorem exists_case_A_bracket_obstruction (s d : ℕ) (hs : 1 ≤ s) (hd : 1 ≤ d) :
    ∃ C_br : ℕ, 1 ≤ C_br ∧
      ∀ {H N : ℕ} {Q ρ M_k M_sm : ℝ} {deg : Fin d → ℕ} {c : Fin d → Fin d → Fin d → ℝ}
        {g : ℤ → Fin d → ℝ} {k_sq : Fin (joinQuotDim deg + 1) → ℤ} {S : Finset ℕ},
        IsCoordMalcev s d Q deg c →
        (h2 : ∃ r : Fin d, 2 ≤ deg r) →
        IsCoordPolySeq deg c g → g 0 = 0 →
        (∀ r : Fin d, deg r = 1 → |g 1 r| ≤ 1 / 2) →
        IsCoordHorizChar (cJoin deg h2 c) k_sq →
        1 ≤ M_k → (∀ a, |(k_sq a : ℝ)| ≤ M_k) →
        (∃ i₀ j₀ : Fin d, joinBilinearB c (joinCharM deg h2 k_sq) i₀ j₀ ≠ 0) →
        1 ≤ H → 1 ≤ N → 0 < ρ → ρ ≤ 1 → 1 ≤ M_sm →
        S ⊆ Finset.Icc 1 H → ρ * (H : ℝ) ≤ (S.card : ℝ) →
        (∀ h ∈ S, smoothnessNorm s N
          (fun n ↦ ((∑ a : Fin (joinQuotDim deg + 1),
            (k_sq a : ℝ) * gJoinSeq deg h2 c g (h : ℤ) n a : ℝ) : AddCircle (1 : ℝ))) ≤ M_sm) →
        ∃ k : Fin d → ℤ, k ≠ 0 ∧ IsCoordHorizChar c k ∧
          (∀ r : Fin d, |(k r : ℝ)| ≤
            Q ^ (d ^ 3) * ((d : ℝ) * M_k * Q) *
              (2 * ((d : ℝ) ^ 2 * M_k * Q) / ρ) ^ C_br) ∧
          smoothnessNorm s N
            (fun n ↦ ((∑ r : Fin d, (k r : ℝ) * g n r : ℝ) : AddCircle (1 : ℝ))) ≤
            Q ^ (d ^ 3) * (((N : ℝ) / (H : ℝ)) + 1) *
              (2 * ((d : ℝ) ^ 2 * M_k * Q) / ρ) ^ C_br * M_sm := by
  have hbr_ex (m : ℕ) (hm : m ∈ Finset.Icc 1 d) :
      ∃ C : ℕ, 1 ≤ C ∧
        ∀ (H : ℕ), 1 ≤ H → ∀ (ρ ε W : ℝ), 0 < ρ → ρ ≤ 1 → 0 < ε → 1 ≤ W →
        ∀ (α w : Fin m → ℝ) (γ : ℕ → ℝ), (∀ r, |w r| ≤ W) →
        ∀ (S : Finset ℕ), S ⊆ Finset.Icc 1 H → ρ * (H : ℝ) ≤ (S.card : ℝ) →
        (∀ h ∈ S, ‖((∑ j ∈ Finset.range (s + 1), ((Ring.choose (h : ℤ) j : ℤ) : ℝ) * γ j +
            ∑ r : Fin m, w r * Int.fract ((h : ℝ) * α r) : ℝ) : AddCircle (1 : ℝ))‖ ≤ ε) →
        (∃ k : Fin m → ℤ, k ≠ 0 ∧
          (∀ r : Fin m, ((k r).natAbs : ℝ) ≤ (2 * W / ρ) ^ C) ∧
          (H : ℝ) * ‖((∑ r : Fin m, (k r : ℝ) * α r : ℝ) : AddCircle (1 : ℝ))‖ ≤
            (2 * W / ρ) ^ C) ∨
        (∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (2 * W / ρ) ^ C ∧
          ∀ r : Fin m, ‖(((q : ℝ) * w r : ℝ) : AddCircle (1 : ℝ))‖ ≤ (2 * W / ρ) ^ C * ε) :=
    bracket_poly_dichotomy hs (Finset.mem_Icc.mp hm).1
  choose C_fn hC_ge1 hC_spec using hbr_ex
  have hne_Icc : (Finset.Icc 1 d).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hd⟩⟩
  let C_br : ℕ := (Finset.Icc 1 d).attach.sup' (Finset.Nonempty.attach hne_Icc)
    (fun m ↦ C_fn m.val m.property)
  have hC_br1 : 1 ≤ C_br :=
    (hC_ge1 1 (Finset.mem_Icc.mpr ⟨le_rfl, hd⟩)).trans
      (Finset.le_sup' (f := fun m : {x // x ∈ Finset.Icc 1 d} ↦ C_fn m.val m.property)
        (Finset.mem_attach _ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hd⟩⟩))
  refine ⟨C_br, hC_br1, fun {H N Q ρ M_k M_sm deg c g k_sq S} hc h2 hg hg0 hg1_bd hk_char hMk1
      hk_bd hB_ne hH1 hN1 hρ0 hρ1 hMsm1 hS_sub hS_card hS_sm ↦ ?_⟩
  let ξ := joinCharXi deg h2 k_sq
  let m := joinCharM deg h2 k_sq
  let B := joinBilinearB c m
  have hQ1 : 1 ≤ Q := by linarith [hc.2.2.1]
  have hdR1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hm_bd (r : Fin d) : |(m r : ℝ)| ≤ M_k := by
    dsimp only [m]; rw [joinCharM_apply]
    split_ifs with hr
    · exact hk_bd _
    · simp; linarith
  have hB_bd (i j : Fin d) : |B i j| ≤ (d : ℝ) * M_k * Q := by
    dsimp only [B]; rw [joinBilinearB_def]
    calc |∑ r : Fin d, (m r : ℝ) * c i j r|
      _ ≤ ∑ r : Fin d, |(m r : ℝ) * c i j r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r : Fin d, (M_k * Q) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul (hm_bd r) (hc.abs_c_le i j r) (abs_nonneg _) (by positivity)
      _ = (d : ℝ) * M_k * Q := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hB_zero_ge2 {i j : Fin d} (hij : 2 ≤ deg i ∨ 2 ≤ deg j) : B i j = 0 :=
    joinBilinearB_eq_zero_of_ge_two hc h2 hk_char hij
  have hB_deg1 {i j : Fin d} (hne : B i j ≠ 0) : deg i = 1 ∧ deg j = 1 := by
    have hi := (hc.2.2.2.2.1 i).1
    have hj := (hc.2.2.2.2.1 j).1
    constructor <;> by_contra hne1
    · exact hne (hB_zero_ge2 (Or.inl (by omega)))
    · exact hne (hB_zero_ge2 (Or.inr (by omega)))
  obtain ⟨i₀, j₀, hB_i₀j₀⟩ := hB_ne
  obtain ⟨hi₀_deg1, hj₀_deg1⟩ := hB_deg1 hB_i₀j₀
  let I₁ := {j : Fin d // deg j = 1}
  let m₁ : ℕ := Fintype.card I₁
  have hm₁_pos : 1 ≤ m₁ := Fintype.card_pos_iff.mpr ⟨⟨j₀, hj₀_deg1⟩⟩
  have hm₁_le : m₁ ≤ d := (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin d)
  have hm₁_mem : m₁ ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨hm₁_pos, hm₁_le⟩
  let e : Fin m₁ ≃ I₁ := (Fintype.equivFin I₁).symm
  let W : ℝ := (d : ℝ) ^ 2 * M_k * Q
  have hW1 : 1 ≤ W := by
    have h1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 hMk1) hQ1
  have h2Wρ1 : 1 ≤ 2 * W / ρ := by
    rw [le_div_iff₀ hρ0]; linarith
  have hC_le : C_fn m₁ hm₁_mem ≤ C_br :=
    Finset.le_sup' (f := fun x : {x // x ∈ Finset.Icc 1 d} ↦ C_fn x.val x.property)
      (Finset.mem_attach _ ⟨m₁, hm₁_mem⟩)
  have hpow_le : (2 * W / ρ) ^ C_fn m₁ hm₁_mem ≤ (2 * W / ρ) ^ C_br :=
    pow_le_pow_right₀ h2Wρ1 hC_le
  let w : Fin m₁ → ℝ := fun t ↦ ∑ i : Fin d, B i (e t).val * g 1 i
  have hw_bd (t : Fin m₁) : |w t| ≤ W := by
    dsimp only [w]
    calc |∑ i : Fin d, B i (e t).val * g 1 i|
      _ ≤ ∑ i : Fin d, |B i (e t).val * g 1 i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, ((d : ℝ) * M_k * Q) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          by_cases hi : deg i = 1
          · rw [abs_mul]
            have hgi : |g 1 i| ≤ 1 := (hg1_bd i hi).trans (by norm_num)
            calc |B i (e t).val| * |g 1 i| ≤ ((d : ℝ) * M_k * Q) * 1 :=
                  mul_le_mul (hB_bd i (e t).val) hgi (abs_nonneg _) (by positivity)
              _ = (d : ℝ) * M_k * Q := mul_one _
          · have h2i : 2 ≤ deg i := by have := (hc.2.2.2.2.1 i).1; omega
            rw [hB_zero_ge2 (Or.inl h2i), zero_mul, abs_zero]; positivity
      _ = W := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp only [W]; ring
  have ⟨Pg, hPg_deg, hPg_ev⟩ := hg
  have hPm_deg : (∑ r : Fin d, Polynomial.C (m r : ℝ) * Pg r).natDegree ≤ s :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun r _ ↦
      (Polynomial.natDegree_C_mul_le _ _).trans ((hPg_deg r).2.trans (hc.2.2.2.2.1 r).2)
  obtain ⟨β, hβ⟩ := exists_binom_coeffs_of_natDegree_le hPm_deg
  have hGm_ev (n : ℤ) : ∑ r : Fin d, (m r : ℝ) * g n r =
      ∑ j ∈ Finset.range (s + 1), ((Ring.choose n j : ℤ) : ℝ) * β j := by
    rw [← hβ n, ← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, congrFun (hPg_ev n) r]
  let C_bilin : ℝ := ∑ i : Fin d, ∑ j : Fin d, if i < j then B i j * g 1 i * g 1 j else 0
  let γ : ℕ → ℝ := fun j ↦
    (if j < s then β (j + 1) else 0) +
    (if j = 0 then ∑ r : Fin d, (ξ r : ℝ) * g 1 r - ∑ r : Fin d, (m r : ℝ) * g 1 r else 0) +
    (if j = 1 then C_bilin else 0)
  have hbr_close (h : ℕ) (hh : h ∈ S) :
      ‖((∑ j ∈ Finset.range (s + 1), ((Ring.choose (h : ℤ) j : ℤ) : ℝ) * γ j +
        ∑ t : Fin m₁, w t * Int.fract ((h : ℝ) * g 1 (e t).val) : ℝ) : AddCircle (1 : ℝ))‖ ≤
        M_sm / (N : ℝ) := by
    have hsm1 := (smoothnessNorm_le_iff (by positivity)).mp (hS_sm h hh) 1
      (Finset.mem_Icc.mpr ⟨le_rfl, hs⟩)
    rw [pow_one, iterFwdDiff_coe_real_eq] at hsm1
    obtain ⟨c0, hc0⟩ := exists_const_sum_kJoin_gJoinSeq hc h2 hg hg0 hk_char (h : ℤ)
    have hdiff1 : realFwdDiff 1 (fun n : ℤ ↦ ∑ a : Fin (joinQuotDim deg + 1),
        (k_sq a : ℝ) * gJoinSeq deg h2 c g (h : ℤ) n a) 0 =
        ∑ j ∈ Finset.range (s + 1), ((Ring.choose (h : ℤ) j : ℤ) : ℝ) * γ j +
          ∑ t : Fin m₁, w t * Int.fract ((h : ℝ) * g 1 (e t).val) := by
      rw [realFwdDiff_succ, realFwdDiff_zero, realFwdDiff_zero, zero_add, hc0 1, hc0 0]
      simp only [hg0, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, sub_zero,
        Int.cast_zero, Int.cast_one, one_mul, zero_mul]
      have hgm_diff : ∑ r : Fin d, (m r : ℝ) * (g (1 + (h : ℤ)) r - g 1 r) -
          ∑ r : Fin d, (m r : ℝ) * g (h : ℤ) r =
          (∑ j ∈ Finset.range s, ((Ring.choose (h : ℤ) j : ℤ) : ℝ) * β (j + 1)) -
            ∑ r : Fin d, (m r : ℝ) * g 1 r := by
        have h1 : ∑ r : Fin d, (m r : ℝ) * (g (1 + (h : ℤ)) r - g 1 r) -
            ∑ r : Fin d, (m r : ℝ) * g (h : ℤ) r =
            (∑ r : Fin d, (m r : ℝ) * g ((h : ℤ) + 1) r - ∑ r : Fin d, (m r : ℝ) * g (h : ℤ) r) -
              ∑ r : Fin d, (m r : ℝ) * g 1 r := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, add_comm (1 : ℤ) (h : ℤ)]; ring
        rw [h1, hGm_ev ((h : ℤ) + 1), hGm_ev (h : ℤ), ← Finset.sum_sub_distrib,
          Finset.sum_range_succ']
        simp only [Ring.choose_zero_right, Int.cast_one, one_mul, sub_self, add_zero]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Ring.choose_succ_succ, Int.cast_add]; ring
      have hsum_γ : ∑ j ∈ Finset.range (s + 1), ((Ring.choose (h : ℤ) j : ℤ) : ℝ) * γ j =
          (∑ j ∈ Finset.range s, ((Ring.choose (h : ℤ) j : ℤ) : ℝ) * β (j + 1)) +
          (∑ r : Fin d, (ξ r : ℝ) * g 1 r - ∑ r : Fin d, (m r : ℝ) * g 1 r) +
          (h : ℝ) * C_bilin := by
        dsimp only [γ]
        simp_rw [mul_add, Finset.sum_add_distrib]
        have hA : ∑ j ∈ Finset.range (s + 1),
            ((Ring.choose (h : ℤ) j : ℤ) : ℝ) * (if j < s then β (j + 1) else 0) =
            ∑ j ∈ Finset.range s, ((Ring.choose (h : ℤ) j : ℤ) : ℝ) * β (j + 1) := by
          rw [Finset.sum_range_succ]
          simp only [mul_ite, mul_zero, lt_self_iff_false, ↓reduceIte, add_zero]
          exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.mem_range.mp hj]
        have hB_t : ∑ j ∈ Finset.range (s + 1),
            ((Ring.choose (h : ℤ) j : ℤ) : ℝ) *
              (if j = 0 then ∑ r : Fin d, (ξ r : ℝ) * g 1 r - ∑ r : Fin d, (m r : ℝ) * g 1 r
                else 0) =
            ∑ r : Fin d, (ξ r : ℝ) * g 1 r - ∑ r : Fin d, (m r : ℝ) * g 1 r := by
          rw [Finset.sum_eq_single 0]
          · simp
          · intro j _ hj; simp [hj]
          · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ s)) h0
        have hC_t : ∑ j ∈ Finset.range (s + 1),
            ((Ring.choose (h : ℤ) j : ℤ) : ℝ) * (if j = 1 then C_bilin else 0) =
            (h : ℝ) * C_bilin := by
          rw [Finset.sum_eq_single 1]
          · simp
          · intro j _ hj; simp [hj]
          · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1
        rw [hA, hB_t, hC_t]
      have hbr_sum : ∑ i : Fin d, ∑ j : Fin d, B i j * g 1 i * Int.fract ((h : ℝ) * g 1 j) =
          ∑ t : Fin m₁, w t * Int.fract ((h : ℝ) * g 1 (e t).val) := by
        rw [Finset.sum_comm]
        have hfac : ∑ j : Fin d, ∑ i : Fin d, B i j * g 1 i * Int.fract ((h : ℝ) * g 1 j) =
            ∑ j : Fin d, (∑ i : Fin d, B i j * g 1 i) * Int.fract ((h : ℝ) * g 1 j) :=
          Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
        have hsub : ∑ j : Fin d, (∑ i : Fin d, B i j * g 1 i) * Int.fract ((h : ℝ) * g 1 j) =
            ∑ j : I₁, (∑ i : Fin d, B i j.val * g 1 i) * Int.fract ((h : ℝ) * g 1 j.val) := by
          symm
          calc ∑ j : I₁, (∑ i : Fin d, B i j.val * g 1 i) * Int.fract ((h : ℝ) * g 1 j.val)
            _ = ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ deg j = 1),
                  (∑ i : Fin d, B i j * g 1 i) * Int.fract ((h : ℝ) * g 1 j) :=
                (Finset.sum_subtype (Finset.univ.filter fun j : Fin d ↦ deg j = 1)
                  (by intro j; simp)
                  (fun j ↦ (∑ i : Fin d, B i j * g 1 i) * Int.fract ((h : ℝ) * g 1 j))).symm
            _ = ∑ j : Fin d, (∑ i : Fin d, B i j * g 1 i) * Int.fract ((h : ℝ) * g 1 j) := by
                refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
                have hjne : deg j ≠ 1 := by simpa using hj
                have h2j : 2 ≤ deg j := by have := (hc.2.2.2.2.1 j).1; omega
                have h0 : ∑ i : Fin d, B i j * g 1 i = 0 :=
                  Finset.sum_eq_zero fun i _ ↦ by rw [hB_zero_ge2 (Or.inr h2j), zero_mul]
                rw [h0, zero_mul]
        rw [hfac, hsub, ← e.sum_comp]
      dsimp only [ξ, m, B, C_bilin] at hgm_diff hsum_γ hbr_sum ⊢
      simp only [Int.cast_natCast]
      linarith
    rw [hdiff1] at hsm1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    rw [le_div_iff₀ hN_pos, mul_comm]
    exact hsm1
  have hε_pos : (0 : ℝ) < M_sm / (N : ℝ) := by positivity
  have hdich := hC_spec m₁ hm₁_mem H hH1 ρ (M_sm / (N : ℝ)) W hρ0 hρ1 hε_pos hW1
    (fun t ↦ g 1 (e t).val) w γ hw_bd S hS_sub hS_card hbr_close
  rcases hdich with ⟨k₁, hk₁_ne, hk₁_bd, hk₁_norm⟩ | ⟨q, hq1, hq_le, hq_norm⟩
  · let k : Fin d → ℤ := fun r ↦ if hr : deg r = 1 then k₁ (e.symm ⟨r, hr⟩) else 0
    have hk_ne : k ≠ 0 := by
      intro h0
      apply hk₁_ne
      funext t
      have := congrFun h0 (e t).val
      simp only [k, (e t).property, ↓reduceDIte, Pi.zero_apply] at this
      simpa using this
    have hk_char : IsCoordHorizChar c k :=
      isCoordHorizChar_of_deg_eq_one hc fun r hr ↦ by
        by_contra hne1
        exact hr (by simp [k, hne1])
    have hk_bd' (r : Fin d) : |(k r : ℝ)| ≤
        Q ^ (d ^ 3) * ((d : ℝ) * M_k * Q) * (2 * W / ρ) ^ C_br := by
      have h1 : |(k r : ℝ)| ≤ (2 * W / ρ) ^ C_br := by
        dsimp only [k]
        split_ifs with hr
        · have habs : |(k₁ (e.symm ⟨r, hr⟩) : ℝ)| = ((k₁ (e.symm ⟨r, hr⟩)).natAbs : ℝ) := by
            rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          rw [habs]
          exact (hk₁_bd _).trans hpow_le
        · simp only [Int.cast_zero, abs_zero]; positivity
      have hfac1 : (1 : ℝ) ≤ Q ^ (d ^ 3) * ((d : ℝ) * M_k * Q) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hQ1)
          (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hdR1 hMk1) hQ1)
      exact h1.trans (le_mul_of_one_le_left (by positivity) hfac1)
    have hsum_lin (n : ℤ) : ∑ r : Fin d, (k r : ℝ) * g n r =
        (n : ℝ) * ∑ t : Fin m₁, (k₁ t : ℝ) * g 1 (e t).val := by
      have hsub : ∑ r : Fin d, (k r : ℝ) * g n r =
          ∑ r : I₁, (k₁ (e.symm r) : ℝ) * g n r.val := by
        symm
        calc ∑ r : I₁, (k₁ (e.symm r) : ℝ) * g n r.val
          _ = ∑ r : I₁, (k r.val : ℝ) * g n r.val := by
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              simp [k, r.property]
          _ = ∑ r ∈ Finset.univ.filter (fun r : Fin d ↦ deg r = 1), (k r : ℝ) * g n r :=
              (Finset.sum_subtype (Finset.univ.filter fun r : Fin d ↦ deg r = 1)
                (by intro r; simp) (fun r ↦ (k r : ℝ) * g n r)).symm
          _ = ∑ r : Fin d, (k r : ℝ) * g n r := by
              refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr ↦ ?_
              have hrne : deg r ≠ 1 := by simpa using hr
              simp [k, hrne]
      rw [hsub, ← e.sum_comp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Equiv.symm_apply_apply, coordPolySeq_deg_one_eq_mul hc hg hg0 (e t).property n]; ring
    have hsm_le : smoothnessNorm s N
        (fun n ↦ ((∑ r : Fin d, (k r : ℝ) * g n r : ℝ) : AddCircle (1 : ℝ))) ≤
        Q ^ (d ^ 3) * (((N : ℝ) / (H : ℝ)) + 1) * (2 * W / ρ) ^ C_br * M_sm := by
      simp_rw [hsum_lin]
      rw [smoothnessNorm_linear_eq hs]
      have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
      have h1 : (N : ℝ) * ‖((∑ t : Fin m₁, (k₁ t : ℝ) * g 1 (e t).val : ℝ) : AddCircle (1 : ℝ))‖ ≤
          ((N : ℝ) / (H : ℝ)) * (2 * W / ρ) ^ C_br := by
        calc _ = ((N : ℝ) / (H : ℝ)) *
              ((H : ℝ) * ‖((∑ t : Fin m₁, (k₁ t : ℝ) * g 1 (e t).val : ℝ) : AddCircle
                  (1 : ℝ))‖) := by
                field_simp [hH_pos.ne']
          _ ≤ ((N : ℝ) / (H : ℝ)) * (2 * W / ρ) ^ C_fn m₁ hm₁_mem :=
              mul_le_mul_of_nonneg_left hk₁_norm (by positivity)
          _ ≤ ((N : ℝ) / (H : ℝ)) * (2 * W / ρ) ^ C_br :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
      have hfac1 : ((N : ℝ) / (H : ℝ)) * (2 * W / ρ) ^ C_br ≤
          (((N : ℝ) / (H : ℝ)) + 1) * (2 * W / ρ) ^ C_br :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hfac2 : (((N : ℝ) / (H : ℝ)) + 1) * (2 * W / ρ) ^ C_br ≤
          Q ^ (d ^ 3) * (((N : ℝ) / (H : ℝ)) + 1) * (2 * W / ρ) ^ C_br * M_sm := by
        have hqM : 1 ≤ Q ^ (d ^ 3) * M_sm :=
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ hQ1) hMsm1
        have := le_mul_of_one_le_left (by positivity :
          0 ≤ (((N : ℝ) / (H : ℝ)) + 1) * (2 * W / ρ) ^ C_br) hqM
        linarith
      exact h1.trans (hfac1.trans hfac2)
    exact ⟨k, hk_ne, hk_char, hk_bd', hsm_le⟩
  · obtain ⟨D_c, hDc1, hDc_le, hDc_int⟩ := exists_common_den_c hc
    have hB_int (i : Fin d) : ∃ z : ℤ, (D_c : ℝ) * B i j₀ = (z : ℝ) := by
      choose zc hzc using fun r : Fin d ↦ hDc_int i j₀ r
      refine ⟨∑ r : Fin d, m r * zc r, ?_⟩
      dsimp only [B]; rw [joinBilinearB_def, Finset.mul_sum]
      push_cast
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← hzc r]; ring
    choose b_int hb_int using hB_int
    let k : Fin d → ℤ := fun i ↦ (q : ℤ) * b_int i
    have hk_cast (i : Fin d) : (k i : ℝ) = (q : ℝ) * (D_c : ℝ) * B i j₀ := by
      dsimp only [k]; rw [Int.cast_mul, Int.cast_natCast, ← hb_int i]; ring
    have hk_ne : k ≠ 0 := by
      intro h0
      have hi0 := congrArg (Int.cast (R := ℝ)) (congrFun h0 i₀)
      rw [hk_cast i₀, Pi.zero_apply, Int.cast_zero] at hi0
      have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hDc_ne : (D_c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact hB_i₀j₀ ((mul_eq_zero.mp hi0).resolve_left (mul_ne_zero hq_ne hDc_ne))
    have hk_char : IsCoordHorizChar c k :=
      isCoordHorizChar_of_deg_eq_one hc fun i hi ↦ by
        have hBi_ne : B i j₀ ≠ 0 := by
          intro hB0
          apply hi
          have : (k i : ℝ) = 0 := by rw [hk_cast i, hB0, mul_zero]
          exact_mod_cast this
        exact (hB_deg1 hBi_ne).1
    have hk_bd' (i : Fin d) : |(k i : ℝ)| ≤
        Q ^ (d ^ 3) * ((d : ℝ) * M_k * Q) * (2 * W / ρ) ^ C_br := by
      rw [hk_cast i, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg q),
        abs_of_nonneg (Nat.cast_nonneg D_c)]
      have hq_le' : (q : ℝ) ≤ (2 * W / ρ) ^ C_br := hq_le.trans hpow_le
      calc (q : ℝ) * (D_c : ℝ) * |B i j₀|
        _ ≤ (2 * W / ρ) ^ C_br * Q ^ (d ^ 3) * ((d : ℝ) * M_k * Q) :=
            mul_le_mul (mul_le_mul hq_le' hDc_le (Nat.cast_nonneg D_c) (by positivity))
              (hB_bd i j₀) (abs_nonneg _) (by positivity)
        _ = Q ^ (d ^ 3) * ((d : ℝ) * M_k * Q) * (2 * W / ρ) ^ C_br := by ring
    let t₀ : Fin m₁ := e.symm ⟨j₀, hj₀_deg1⟩
    have ht₀_eq : (e t₀).val = j₀ := by simp [t₀]
    have hsum_lin (n : ℤ) : ∑ i : Fin d, (k i : ℝ) * g n i =
        (n : ℝ) * ((D_c : ℝ) * ((q : ℝ) * w t₀)) := by
      have hw_t₀ : w t₀ = ∑ i : Fin d, B i j₀ * g 1 i := by
        dsimp only [w]; rw [ht₀_eq]
      rw [hw_t₀, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : deg i = 1
      · rw [hk_cast i, coordPolySeq_deg_one_eq_mul hc hg hg0 hi n]; ring
      · have h2i : 2 ≤ deg i := by have := (hc.2.2.2.2.1 i).1; omega
        rw [hk_cast i, hB_zero_ge2 (Or.inl h2i)]; ring
    have hsm_le : smoothnessNorm s N
        (fun n ↦ ((∑ i : Fin d, (k i : ℝ) * g n i : ℝ) : AddCircle (1 : ℝ))) ≤
        Q ^ (d ^ 3) * (((N : ℝ) / (H : ℝ)) + 1) * (2 * W / ρ) ^ C_br * M_sm := by
      simp_rw [hsum_lin]
      rw [smoothnessNorm_linear_eq hs]
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      have hnorm_Dc : ‖(((D_c : ℝ) * ((q : ℝ) * w t₀) : ℝ) : AddCircle (1 : ℝ))‖ ≤
          (D_c : ℝ) * ‖(((q : ℝ) * w t₀ : ℝ) : AddCircle (1 : ℝ))‖ := by
        rw [← addCircle_nsmul_coe D_c]
        exact norm_nsmul_le (n := D_c)
      have h1 : (N : ℝ) * ‖(((D_c : ℝ) * ((q : ℝ) * w t₀) : ℝ) : AddCircle (1 : ℝ))‖ ≤
          Q ^ (d ^ 3) * (2 * W / ρ) ^ C_br * M_sm := by
        calc _ ≤ (N : ℝ) * ((D_c : ℝ) * ‖(((q : ℝ) * w t₀ : ℝ) : AddCircle (1 : ℝ))‖) :=
              mul_le_mul_of_nonneg_left hnorm_Dc (Nat.cast_nonneg N)
          _ ≤ (N : ℝ) * ((D_c : ℝ) * ((2 * W / ρ) ^ C_fn m₁ hm₁_mem * (M_sm / (N : ℝ)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hq_norm t₀)
                (Nat.cast_nonneg D_c)) (Nat.cast_nonneg N)
          _ = (D_c : ℝ) * (2 * W / ρ) ^ C_fn m₁ hm₁_mem * M_sm := by
              field_simp [hN_pos.ne']
          _ ≤ Q ^ (d ^ 3) * (2 * W / ρ) ^ C_br * M_sm :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hDc_le hpow_le (by positivity) (by positivity)) (by positivity)
      have hfac : 1 ≤ ((N : ℝ) / (H : ℝ)) + 1 := by
        linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) N) (Nat.cast_nonneg (α := ℝ) H)]
      calc _ ≤ Q ^ (d ^ 3) * (2 * W / ρ) ^ C_br * M_sm := h1
        _ ≤ Q ^ (d ^ 3) * (((N : ℝ) / (H : ℝ)) + 1) * (2 * W / ρ) ^ C_br * M_sm := by
            have := le_mul_of_one_le_left
              (by positivity : 0 ≤ Q ^ (d ^ 3) * (2 * W / ρ) ^ C_br * M_sm) hfac
            linarith
    exact ⟨k, hk_ne, hk_char, hk_bd', hsm_le⟩

/-- Case B2 (`m ≠ 0` and `∀ i j, joinBilinearB c m i j = 0`): identifies the maximal coordinate
`r_star` in the support of `m` (with `2 ≤ deg r_star ≤ s`), proves `IsCoordHorizChar c m`, expands
`∑ a, m a * g n a` in binomial coefficients `β`, and runs `downward_vinogradov_approx` to obtain
simultaneous rational approximations to `β 2, ..., β (deg r_star)`. -/
theorem case_B2_vinogradov_coeffs {s d H N : ℕ} {Q ρ M_sm : ℝ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ} (hc : IsCoordMalcev s d Q deg c)
    (h2 : ∃ r : Fin d, 2 ≤ deg r) {g : ℤ → Fin d → ℝ}
    (hg : IsCoordPolySeq deg c g) (hg0 : g 0 = 0)
    {k_sq : Fin (joinQuotDim deg + 1) → ℤ} (hk_char : IsCoordHorizChar (cJoin deg h2 c) k_sq)
    (hm_ne : joinCharM deg h2 k_sq ≠ 0)
    (hB0 : ∀ i j : Fin d, joinBilinearB c (joinCharM deg h2 k_sq) i j = 0)
    (hH1 : 1 ≤ H) (hHN : H ≤ N) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hM1 : 1 ≤ M_sm)
    {S : Finset ℕ} (hS_sub : S ⊆ Finset.Icc 1 H) (hS_card : ρ * (H : ℝ) ≤ (S.card : ℝ))
    (hH_lb : 32 ≤ ρ * (H : ℝ))
    (hN_lb : 64 * ((s + 1 : ℝ) * (M_sm *
      ((32 * ((s : ℝ) + 2) / ρ) * ((N : ℝ) / (H : ℝ))) ^ s)) ≤ ρ * (N : ℝ))
    (hS_sm : ∀ h ∈ S, smoothnessNorm s N
      (fun n ↦ ((∑ a : Fin (joinQuotDim deg + 1),
        (k_sq a : ℝ) * gJoinSeq deg h2 c g (h : ℤ) n a : ℝ) : AddCircle (1 : ℝ))) ≤ M_sm) :
    let m := joinCharM deg h2 k_sq
    IsCoordHorizChar c m ∧
    ∃ (r_star : Fin d) (β : ℕ → ℝ) (q_tot : ℕ) (a : ℕ → ℤ),
      m r_star ≠ 0 ∧ (∀ i : Fin d, r_star < i → m i = 0) ∧
      2 ≤ deg r_star ∧ deg r_star ≤ s ∧
      (∀ n : ℤ, ∑ i : Fin d, (m i : ℝ) * g n i =
        ∑ j ∈ Finset.range (deg r_star + 1), ((Ring.choose n j : ℤ) : ℝ) * β j) ∧
      1 ≤ q_tot ∧ (q_tot : ℝ) ≤ (4 / ρ) ^ s ∧
      ∀ j ∈ Finset.Icc 2 (deg r_star),
        |β j - (a j : ℝ) / (q_tot : ℝ)| ≤
          M_sm * ((32 * ((s : ℝ) + 2) / ρ) * ((N : ℝ) / (H : ℝ))) ^ s / (N : ℝ) ^ j := by
  dsimp only
  let m := joinCharM deg h2 k_sq
  have hm_char : IsCoordHorizChar c m := fun i j ↦ hB0 i j
  refine ⟨hm_char, ?_⟩
  let supp : Finset (Fin d) := Finset.univ.filter fun i ↦ m i ≠ 0
  have hsupp_ne : supp.Nonempty := by
    by_contra hemp
    apply hm_ne
    funext i
    by_contra hne
    exact hemp ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩⟩
  let r_star : Fin d := supp.max' hsupp_ne
  have hr_mem : r_star ∈ supp := Finset.max'_mem supp hsupp_ne
  have hm_r : m r_star ≠ 0 := (Finset.mem_filter.mp hr_mem).2
  have hmax_r (i : Fin d) (hi : r_star < i) : m i = 0 := by
    by_contra hne
    have hle := Finset.le_max' supp i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    exact not_lt_of_ge hle hi
  have hr_deg2 : 2 ≤ deg r_star := by
    have h1 := (hc.2.2.2.2.1 r_star).1
    by_contra hlt
    have hdeg1 : deg r_star = 1 := by omega
    exact hm_r (joinCharM_eq_zero_of_deg_eq_one deg h2 k_sq hdeg1)
  have hr_degs : deg r_star ≤ s := (hc.2.2.2.2.1 r_star).2
  have ⟨Pg, hPg_deg, hPg_ev⟩ := hg
  have hPm_deg : (∑ i : Fin d, Polynomial.C (m i : ℝ) * Pg i).natDegree ≤ deg r_star := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
    by_cases hmi : m i = 0
    · simp [hmi]
    · have hle : i ≤ r_star :=
        Finset.le_max' supp i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmi⟩)
      exact (Polynomial.natDegree_C_mul_le _ _).trans
        ((hPg_deg i).2.trans (hc.2.2.2.2.2.1 hle))
  obtain ⟨β, hβ⟩ := exists_binom_coeffs_of_natDegree_le hPm_deg
  have hGm_ev (n : ℤ) : ∑ i : Fin d, (m i : ℝ) * g n i =
      ∑ j ∈ Finset.range (deg r_star + 1), ((Ring.choose n j : ℤ) : ℝ) * β j := by
    rw [← hβ n, ← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, congrFun (hPg_ev n) i]
  let ξ := joinCharXi deg h2 k_sq
  let c_ξ : ℕ → ℝ := fun r ↦ realFwdDiff r (fun n ↦ ∑ i : Fin d, (ξ i : ℝ) * g n i) 0
  have hclose (h : ℕ) (hh : h ∈ S) (r : ℕ) (hr : r ∈ Finset.Icc 1 (deg r_star - 1)) :
      ‖((c_ξ r + ∑ l ∈ Finset.Icc (r + 1) (deg r_star),
        ((Ring.choose (h : ℤ) (l - r) : ℤ) : ℝ) * β l : ℝ) : AddCircle (1 : ℝ))‖ ≤
        M_sm / (N : ℝ) ^ r := by
    have hrb := Finset.mem_Icc.mp hr
    have hr_s : r ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr ⟨hrb.1, by omega⟩
    have hsm_r := (smoothnessNorm_le_iff (by positivity)).mp (hS_sm h hh) r hr_s
    rw [iterFwdDiff_coe_real_eq] at hsm_r
    obtain ⟨c0, hc0⟩ := exists_const_sum_kJoin_gJoinSeq hc h2 hg hg0 hk_char (h : ℤ)
    have hfun : (fun n : ℤ ↦ ∑ a : Fin (joinQuotDim deg + 1),
        (k_sq a : ℝ) * gJoinSeq deg h2 c g (h : ℤ) n a) =
        fun n : ℤ ↦ (∑ i : Fin d, (ξ i : ℝ) * g n i) +
          (∑ i : Fin d, (m i : ℝ) * g (n + (h : ℤ)) i - ∑ i : Fin d, (m i : ℝ) * g n i) + c0 := by
      funext n
      rw [hc0 n]
      have hB_sum1 : ∑ i : Fin d, ∑ j : Fin d,
          joinBilinearB c m i j * g 1 i * Int.fract (((h : ℤ) : ℝ) * g 1 j) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
          dsimp only [m]; rw [hB0 i j]; ring
      have hB_sum2 : ∑ i : Fin d, ∑ j : Fin d,
          (if i < j then joinBilinearB c m i j * g 1 i * g 1 j else 0) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
          dsimp only [m]; split_ifs <;> simp [hB0 i j]
      dsimp only [ξ, m] at hB_sum1 hB_sum2 ⊢
      rw [hB_sum1, hB_sum2, mul_zero, add_zero, mul_zero, add_zero]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hdiff_eq : realFwdDiff r (fun n : ℤ ↦ ∑ a : Fin (joinQuotDim deg + 1),
        (k_sq a : ℝ) * gJoinSeq deg h2 c g (h : ℤ) n a) 0 =
        c_ξ r + ∑ l ∈ Finset.Icc (r + 1) (deg r_star),
          ((Ring.choose (h : ℤ) (l - r) : ℤ) : ℝ) * β l := by
      rw [hfun, realFwdDiff_add_fun, realFwdDiff_add_fun, realFwdDiff_const_fun hrb.1, add_zero]
      congr 1
      have hsub_ev : (fun n : ℤ ↦
          ∑ i : Fin d, (m i : ℝ) * g (n + (h : ℤ)) i - ∑ i : Fin d, (m i : ℝ) * g n i) =
          fun n : ℤ ↦ ∑ l ∈ Finset.range (deg r_star + 1),
            (((Ring.choose (n + (h : ℤ)) l : ℤ) : ℝ) - ((Ring.choose n l : ℤ) : ℝ)) * β l := by
        funext n
        rw [hGm_ev (n + (h : ℤ)), hGm_ev n, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hsub_ev, realFwdDiff_sum_fun]
      have hterm_eq (l : ℕ) : realFwdDiff r (fun n : ℤ ↦
          (((Ring.choose (n + (h : ℤ)) l : ℤ) : ℝ) - ((Ring.choose n l : ℤ) : ℝ)) * β l) 0 =
          if r < l then ((Ring.choose (h : ℤ) (l - r) : ℤ) : ℝ) * β l else 0 := by
        rw [realFwdDiff_mul_const, realFwdDiff_choosePoly_shift_sub]
        split_ifs <;> simp
      simp_rw [hterm_eq]
      rw [← Finset.sum_filter]
      have hfilt : (Finset.range (deg r_star + 1)).filter (fun l ↦ r < l) =
          Finset.Icc (r + 1) (deg r_star) := by
        ext l; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
      rw [hfilt]
    rw [hdiff_eq] at hsm_r
    have hNr_pos : (0 : ℝ) < (N : ℝ) ^ r := by
      have hN1 : 1 ≤ N := hH1.trans hHN
      positivity
    rw [le_div_iff₀ hNr_pos, mul_comm]
    exact hsm_r
  obtain ⟨q_tot, a, hq1, hq_le, hq_approx⟩ :=
    downward_vinogradov_approx hc.1 hr_deg2 hr_degs hH1 hHN hρ0 hρ1 hM1 hS_sub hS_card hH_lb
      hN_lb hclose
  exact ⟨r_star, β, q_tot, a, hm_r, hmax_r, hr_deg2, hr_degs, hGm_ev, hq1, hq_le, hq_approx⟩

end QuotientGroup
