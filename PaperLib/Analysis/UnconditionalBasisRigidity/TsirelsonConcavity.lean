module

public import PaperLib.Analysis.UnconditionalBasisRigidity.TsirelsonConvexity
import Mathlib.Analysis.MeanInequalities

/-!
# `2`-Concavity of `T`, Rademacher Moments, and Square-Function Equivalence in `T^{(2)}`

Deduces the `2`-concavity of `tNorm` (`tNorm_two_concave_pos`, `tNorm_two_concave`) from the
`2`-convexity of `tDualNorm F` without Hahn–Banach, then establishes elementary Rademacher `2`nd
and `4`th moment bounds over `A → Bool`, square-function equivalence (`tNorm_sqFunc_le`,
`norm_sq_le_tNorm_sqFunc`), and the column-sum bound (`sum_norm_sq_coord_le`) for every normalized
unconditional Schauder basis of `TsirelsonConvexified 𝕜 2`.
-/

@[expose] public section

open Filter Function Set
open scoped BigOperators ENNReal NNReal

namespace Tsirelson

/-! ### Part 4: `2`-Concavity of `T` (constants `1080` on `[1, ∞)` and `1081` on `ℕ`) -/

private lemma sqrt_sum_sq_add_le {m : ℕ} {a b : Fin m → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    Real.sqrt (∑ i : Fin m, (a i + b i) ^ 2) ≤
      Real.sqrt (∑ i : Fin m, (a i) ^ 2) + Real.sqrt (∑ i : Fin m, (b i) ^ 2) := by
  have h1 := Real.Lp_add_le (s := (Finset.univ : Finset (Fin m))) (f := a) (g := b) (p := 2)
    (by norm_num)
  have hrw (f : Fin m → ℝ) (hf : ∀ i, 0 ≤ f i) :
      (∑ i : Fin m, |f i| ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) = Real.sqrt (∑ i : Fin m, (f i) ^ 2) := by
    rw [Real.sqrt_eq_rpow]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [abs_of_nonneg (hf i), Real.rpow_two]
  rw [hrw (fun i ↦ a i + b i) (fun i ↦ add_nonneg (ha i) (hb i)), hrw a ha, hrw b hb] at h1
  exact h1

/-- **`2`-Concavity of `T` on `[1, ∞)`**: for nonnegative sequences `x : Fin m → ℕ → ℝ` with
`x i 0 = 0` and finite `tENorm`,
`√(∑ i, (tNorm (x i))^2) ≤ 1080 * tNorm (fun n ↦ √(∑ i, (x i n)^2))`. -/
theorem tNorm_two_concave_pos {m : ℕ} {x : Fin m → ℕ → ℝ}
    (hx_nn : ∀ i n, 0 ≤ x i n) (hx0 : ∀ i, x i 0 = 0) (hx_fin : ∀ i, tENorm (x i) < ⊤) :
    Real.sqrt (∑ i : Fin m, (tNorm (x i)) ^ 2) ≤
      1080 * tNorm (fun n ↦ Real.sqrt (∑ i : Fin m, (x i n) ^ 2)) := by
  classical
  let z (n : ℕ) : ℝ := Real.sqrt (∑ i : Fin m, (x i n) ^ 2)
  have hz_nn (n : ℕ) : 0 ≤ z n := Real.sqrt_nonneg _
  have hz_le_sum (n : ℕ) : z n ≤ ∑ i : Fin m, x i n := by
    rw [← Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ hx_nn i n)]
    refine Real.sqrt_le_sqrt ?_
    have : ∀ (s : Finset (Fin m)), ∑ i ∈ s, (x i n) ^ 2 ≤ (∑ i ∈ s, x i n) ^ 2 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have h1 : 0 ≤ x a n := hx_nn a n
        have h2 : 0 ≤ ∑ i ∈ s, x i n := Finset.sum_nonneg fun i _ ↦ hx_nn i n
        nlinarith
    exact this Finset.univ
  have hz_fin : tENorm z < ⊤ := by
    refine lt_of_le_of_lt (tENorm_mono fun n ↦ ?_)
      (lt_of_le_of_lt (tENorm_finset_sum_le Finset.univ x)
        (ENNReal.sum_lt_top.2 fun i _ ↦ hx_fin i))
    rw [abs_of_nonneg (hz_nn n), abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ hx_nn i n)]
    exact hz_le_sum n
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ : ℝ := ε / (Real.sqrt (m : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  have hex (i : Fin m) : ∃ (f : ℕ → ℝ) (S : Finset ℕ), KPlus f S ∧
      tNorm (x i) ≤ (∑ n ∈ S, f n * x i n) + δ := by
    by_cases hti : tNorm (x i) ≤ δ
    · refine ⟨fun n ↦ if n = 1 then 1 else 0, {1}, KPlus.single 1 le_rfl, ?_⟩
      have hnn : 0 ≤ ∑ n ∈ ({1} : Finset ℕ), (if n = 1 then (1 : ℝ) else 0) * x i n := by
        simp [hx_nn i 1]
      linarith
    · push Not at hti
      have hlt : ENNReal.ofReal (tNorm (x i) - δ) < tENorm (x i) := by
        rw [← ENNReal.ofReal_toReal (hx_fin i).ne]
        exact (ENNReal.ofReal_lt_ofReal_iff (by change 0 < tNorm (x i); linarith)).2
          (by change tNorm (x i) - δ < tNorm (x i); linarith)
      rw [tENorm_eq_iSup_kPlus (hx0 i) (hx_nn i)] at hlt
      obtain ⟨f, hf1⟩ := lt_iSup_iff.1 hlt
      obtain ⟨S, hf2⟩ := lt_iSup_iff.1 hf1
      obtain ⟨hfK, hval⟩ := lt_iSup_iff.1 hf2
      have hsum_nn : 0 ≤ ∑ n ∈ S, f n * x i n :=
        Finset.sum_nonneg fun n _ ↦ mul_nonneg (hfK.nonneg n) (hx_nn i n)
      have hreal : tNorm (x i) - δ < ∑ n ∈ S, f n * x i n := by
        have := (ENNReal.ofReal_lt_ofReal_iff (by
          by_contra hle; push Not at hle
          have h0 : ∑ n ∈ S, f n * x i n = 0 := le_antisymm hle hsum_nn
          rw [h0, ENNReal.ofReal_zero] at hval; exact not_lt_bot hval)).1 hval
        exact this
      exact ⟨f, S, hfK, by linarith⟩
  choose f S hfK happrox using hex
  let F : Finset ℕ := Finset.univ.biUnion S
  have hF : ∀ n ∈ F, 1 ≤ n := fun n hn ↦ by
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.1 hn
    exact (hfK i).one_le_of_mem hi
  let a (i : Fin m) : ℝ := ∑ n ∈ S i, f i n * x i n
  have ha_nn (i : Fin m) : 0 ≤ a i :=
    Finset.sum_nonneg fun n _ ↦ mul_nonneg ((hfK i).nonneg n) (hx_nn i n)
  have ha_eq (i : Fin m) : a i = ∑ n ∈ F, f i n * x i n := by
    refine Finset.sum_subset (Finset.subset_biUnion_of_mem S (Finset.mem_univ i)) fun n _ hnS ↦ ?_
    rw [(hfK i).eq_zero_of_not_mem hnS, zero_mul]
  let y (i : Fin m) : ℕ → ℝ := a i • f i
  have hy_dual (i : Fin m) : tDualNorm F (y i) ≤ a i := by
    rw [tDualNorm_smul, abs_of_nonneg (ha_nn i)]
    exact (mul_le_mul_of_nonneg_left (tDualNorm_kPlus_le_one F (hfK i)) (ha_nn i)).trans_eq
      (mul_one _)
  have ha_sq_bound : Real.sqrt (∑ i : Fin m, (a i) ^ 2) ≤ 1080 * tNorm z := by
    set R : ℝ := Real.sqrt (∑ i : Fin m, (a i) ^ 2)
    by_cases hA0 : R = 0
    · rw [hA0]; exact mul_nonneg (by norm_num) (tNorm_nonneg z)
    have hA_pos : 0 < R := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hA0)
    let zF : ℕ → ℝ := Tsirelson.restrict F z
    have hzF_nn (n : ℕ) : 0 ≤ zF n := by
      simp only [zF, restrict_apply]; split_ifs <;> [exact hz_nn n; exact le_rfl]
    have hzF_supp (n : ℕ) (hn : n ∉ F) : zF n = 0 := by simp [zF, restrict_apply, hn]
    have hzF_norm : tNorm zF ≤ tNorm z :=
      tNorm_mono hz_fin fun n ↦ by
        simp only [zF, restrict_apply]; split_ifs <;> simp
    have hconj2 : Real.HolderConjugate (2 : ℝ) (2 : ℝ) :=
      Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
    have hsq_le : ∑ i : Fin m, (a i) ^ 2 ≤ 1080 * R * tNorm z := by
      calc ∑ i : Fin m, (a i) ^ 2
          = ∑ i : Fin m, a i * ∑ n ∈ F, f i n * x i n :=
            Finset.sum_congr rfl fun i _ ↦ by rw [sq, ← ha_eq i]
        _ = ∑ n ∈ F, ∑ i : Fin m, (y i n) * x i n := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun i _ ↦ by
              simp only [y, Pi.smul_apply, smul_eq_mul, mul_assoc]
        _ ≤ ∑ n ∈ F, Real.sqrt (∑ i : Fin m, (y i n) ^ 2) * z n := by
            refine Finset.sum_le_sum fun n _ ↦ ?_
            have hcs := Real.inner_le_Lp_mul_Lq_of_nonneg (s := (Finset.univ : Finset (Fin m)))
              (f := fun i ↦ y i n) (g := fun i ↦ x i n) hconj2
              (fun i _ ↦ mul_nonneg (ha_nn i) ((hfK i).nonneg n)) (fun i _ ↦ hx_nn i n)
            simpa only [Real.sqrt_eq_rpow, Real.rpow_two, z] using hcs
        _ = ∑ n ∈ F, |Real.sqrt (∑ i : Fin m, (y i n) ^ 2)| * zF n :=
            Finset.sum_congr rfl fun n hn ↦ by
              rw [abs_of_nonneg (Real.sqrt_nonneg _)]; simp [zF, restrict_apply, hn]
        _ ≤ tDualNorm F (fun n ↦ Real.sqrt (∑ i : Fin m, (y i n) ^ 2)) * tNorm zF :=
            sum_abs_mul_le_tDualNorm_mul_tNorm F _ hzF_nn hzF_supp
        _ ≤ (1080 * Real.sqrt (∑ i : Fin m, (tDualNorm F (y i)) ^ 2)) * tNorm z :=
            mul_le_mul (tDualNorm_two_convex hF y) hzF_norm (tNorm_nonneg _)
              (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        _ ≤ (1080 * R) * tNorm z :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦
                pow_le_pow_left₀ (tDualNorm_nonneg F _) (hy_dual i) 2)) (by norm_num))
              (tNorm_nonneg z)
    have hsq_eq : ∑ i : Fin m, (a i) ^ 2 = R * R :=
      (Real.mul_self_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)).symm
    have hmul : R * R ≤ R * (1080 * tNorm z) := by rw [← hsq_eq]; linarith
    exact le_of_mul_le_mul_left hmul hA_pos
  have htri : Real.sqrt (∑ i : Fin m, (tNorm (x i)) ^ 2) ≤
      Real.sqrt (∑ i : Fin m, (a i) ^ 2) + Real.sqrt (∑ _ : Fin m, δ ^ 2) := by
    calc Real.sqrt (∑ i : Fin m, (tNorm (x i)) ^ 2)
        ≤ Real.sqrt (∑ i : Fin m, (a i + δ) ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ (tNorm_nonneg _) (happrox i) 2)
      _ ≤ Real.sqrt (∑ i : Fin m, (a i) ^ 2) + Real.sqrt (∑ _ : Fin m, δ ^ 2) :=
          sqrt_sum_sq_add_le ha_nn (fun _ ↦ hδ.le)
  have hδm : Real.sqrt (∑ _ : Fin m, δ ^ 2) ≤ ε := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq hδ.le]
    dsimp only [δ]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg (m : ℝ)]
  linarith

/-- **`2`-Concavity of `T` on all of `ℕ`**: for nonnegative sequences `x : Fin m → ℕ → ℝ` with
finite `tENorm`, `√(∑ i, (tNorm (x i))^2) ≤ 1081 * tNorm (fun n ↦ √(∑ i, (x i n)^2))`. -/
theorem tNorm_two_concave {m : ℕ} {x : Fin m → ℕ → ℝ}
    (hx_nn : ∀ i n, 0 ≤ x i n) (hx_fin : ∀ i, tENorm (x i) < ⊤) :
    Real.sqrt (∑ i : Fin m, (tNorm (x i)) ^ 2) ≤
      1081 * tNorm (fun n ↦ Real.sqrt (∑ i : Fin m, (x i n) ^ 2)) := by
  let z (n : ℕ) : ℝ := Real.sqrt (∑ i : Fin m, (x i n) ^ 2)
  have hz_nn (n : ℕ) : 0 ≤ z n := Real.sqrt_nonneg _
  have hz_le_sum (n : ℕ) : z n ≤ ∑ i : Fin m, x i n := by
    rw [← Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ hx_nn i n)]
    refine Real.sqrt_le_sqrt ?_
    have : ∀ (s : Finset (Fin m)), ∑ i ∈ s, (x i n) ^ 2 ≤ (∑ i ∈ s, x i n) ^ 2 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have h1 : 0 ≤ x a n := hx_nn a n
        have h2 : 0 ≤ ∑ i ∈ s, x i n := Finset.sum_nonneg fun i _ ↦ hx_nn i n
        nlinarith
    exact this Finset.univ
  have hz_fin : tENorm z < ⊤ := by
    refine lt_of_le_of_lt (tENorm_mono fun n ↦ ?_)
      (lt_of_le_of_lt (tENorm_finset_sum_le Finset.univ x)
        (ENNReal.sum_lt_top.2 fun i _ ↦ hx_fin i))
    rw [abs_of_nonneg (hz_nn n), abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ hx_nn i n)]
    exact hz_le_sum n
  let x0 (i : Fin m) : ℕ → ℝ := Pi.single 0 (x i 0)
  let xPos (i : Fin m) (n : ℕ) : ℝ := if n = 0 then 0 else x i n
  have hx0_fin (i : Fin m) : tENorm (x0 i) < ⊤ := by
    rw [tENorm_single]; exact ENNReal.ofReal_lt_top
  have hxPos_nn (i : Fin m) (n : ℕ) : 0 ≤ xPos i n := by
    simp only [xPos]; split_ifs <;> [exact le_rfl; exact hx_nn i n]
  have hxPos_0 (i : Fin m) : xPos i 0 = 0 := by simp [xPos]
  have hxPos_fin (i : Fin m) : tENorm (xPos i) < ⊤ := by
    refine lt_of_le_of_lt (tENorm_mono fun n ↦ ?_) (hx_fin i)
    simp only [xPos]; split_ifs <;> simp
  have hsplit (i : Fin m) : tNorm (x i) ≤ x i 0 + tNorm (xPos i) := by
    have heq : x i = x0 i + xPos i := by
      ext n; by_cases hn : n = 0 <;> simp [x0, xPos, hn]
    calc tNorm (x i) = tNorm (x0 i + xPos i) := by rw [heq]
      _ ≤ tNorm (x0 i) + tNorm (xPos i) := tNorm_add_le (hx0_fin i) (hxPos_fin i)
      _ = x i 0 + tNorm (xPos i) := by rw [tNorm_single, abs_of_nonneg (hx_nn i 0)]
  have hpart0 : Real.sqrt (∑ i : Fin m, (x i 0) ^ 2) ≤ tNorm z := by
    have := abs_coord_le_tNorm hz_fin 0
    rwa [abs_of_nonneg (hz_nn 0)] at this
  have hpartPos : Real.sqrt (∑ i : Fin m, (tNorm (xPos i)) ^ 2) ≤ 1080 * tNorm z := by
    refine (tNorm_two_concave_pos hxPos_nn hxPos_0 hxPos_fin).trans ?_
    refine mul_le_mul_of_nonneg_left (tNorm_mono hz_fin fun n ↦ ?_) (by norm_num)
    rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (hz_nn n)]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    simp only [xPos]; split_ifs
    · rw [zero_pow (by norm_num)]; exact sq_nonneg _
    · exact le_rfl
  calc Real.sqrt (∑ i : Fin m, (tNorm (x i)) ^ 2)
      ≤ Real.sqrt (∑ i : Fin m, (x i 0 + tNorm (xPos i)) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (tNorm_nonneg _) (hsplit i) 2)
    _ ≤ Real.sqrt (∑ i : Fin m, (x i 0) ^ 2) +
          Real.sqrt (∑ i : Fin m, (tNorm (xPos i)) ^ 2) :=
        sqrt_sum_sq_add_le (fun i ↦ hx_nn i 0) (fun i ↦ tNorm_nonneg _)
    _ ≤ tNorm z + 1080 * tNorm z := add_le_add hpart0 hpartPos
    _ = 1081 * tNorm z := by ring

/-! ### Part 5: Rademacher moments, Square-Function Equivalence, and Column-Sum Bound -/

/-- Real sign `±1` associated to a boolean. -/
def boolSgn (b : Bool) : ℝ := if b then 1 else -1

@[simp]
theorem boolSgn_sq (b : Bool) : boolSgn b * boolSgn b = 1 := by
  cases b <;> simp [boolSgn]

@[simp]
theorem abs_boolSgn (b : Bool) : |boolSgn b| = 1 := by
  cases b <;> simp [boolSgn]

@[simp]
theorem boolSgn_not (b : Bool) : boolSgn (!b) = -boolSgn b := by
  cases b <;> simp [boolSgn]

/-- Uniform average over Rademacher sign assignments `A → Bool`. -/
noncomputable def radAvg {ι : Type*} [DecidableEq ι] (A : Finset ι) (f : (A → Bool) → ℝ) : ℝ :=
  (∑ ε : A → Bool, f ε) / (Fintype.card (A → Bool) : ℝ)

/-- Definitional equation for `radAvg`. -/
theorem radAvg_def {ι : Type*} [DecidableEq ι] (A : Finset ι) (f : (A → Bool) → ℝ) :
    radAvg A f = (∑ ε : A → Bool, f ε) / (Fintype.card (A → Bool) : ℝ) := rfl

private lemma sum_boolSgn_pair_eq_zero {ι : Type*} [DecidableEq ι] (A : Finset ι)
    {i k : A} (hik : i ≠ k) :
    ∑ ε : A → Bool, boolSgn (ε i) * boolSgn (ε k) = 0 := by
  let flip : (A → Bool) ≃ (A → Bool) :=
    { toFun := fun ε ↦ Function.update ε i (!ε i)
      invFun := fun ε ↦ Function.update ε i (!ε i)
      left_inv := fun ε ↦ by ext j; by_cases hj : j = i <;> simp [hj]
      right_inv := fun ε ↦ by ext j; by_cases hj : j = i <;> simp [hj] }
  have hneg : ∑ ε : A → Bool, boolSgn (ε i) * boolSgn (ε k) =
      -(∑ ε : A → Bool, boolSgn (ε i) * boolSgn (ε k)) := by
    calc ∑ ε : A → Bool, boolSgn (ε i) * boolSgn (ε k)
        = ∑ ε : A → Bool, boolSgn ((flip ε) i) * boolSgn ((flip ε) k) :=
          (Equiv.sum_comp flip _).symm
      _ = ∑ ε : A → Bool, -(boolSgn (ε i) * boolSgn (ε k)) :=
          Finset.sum_congr rfl fun ε _ ↦ by
            simp [flip, Function.update_of_ne hik.symm]
      _ = -(∑ ε : A → Bool, boolSgn (ε i) * boolSgn (ε k)) := by rw [Finset.sum_neg_distrib]
  linarith

private lemma sum_boolSgn_quad_eq_zero {ι : Type*} [DecidableEq ι] (A : Finset ι)
    {i k p q : A} (h1 : ¬ (i = k ∧ p = q)) (h2 : ¬ (i = p ∧ k = q)) (h3 : ¬ (i = q ∧ k = p)) :
    ∑ ε : A → Bool, boolSgn (ε i) * boolSgn (ε k) * boolSgn (ε p) * boolSgn (ε q) = 0 := by
  have hodd : ∃ r : A,
      (if r = i then 1 else 0) + (if r = k then 1 else 0) +
        (if r = p then 1 else 0) + (if r = q then 1 else 0) = 1 ∨
      (if r = i then 1 else 0) + (if r = k then 1 else 0) +
        (if r = p then 1 else 0) + (if r = q then 1 else 0) = 3 := by
    by_cases hik : i = k
    · subst hik
      have hpq : p ≠ q := fun h ↦ h1 ⟨rfl, h⟩
      by_cases hip : i = p
      · subst hip; exact ⟨q, Or.inl (by simp [Ne.symm hpq])⟩
      · exact ⟨p, Or.inl (by simp [Ne.symm hip, hpq])⟩
    · by_cases hip : i = p
      · subst hip
        have hkq : k ≠ q := fun h ↦ h2 ⟨rfl, h⟩
        by_cases hiq : i = q
        · subst hiq; exact ⟨k, Or.inl (by simp [Ne.symm hik])⟩
        · exact ⟨q, Or.inl (by simp [Ne.symm hiq, Ne.symm hkq])⟩
      · by_cases hiq : i = q
        · subst hiq
          have hkp : k ≠ p := fun h ↦ h3 ⟨rfl, h⟩
          exact ⟨p, Or.inl (by simp [Ne.symm hip, Ne.symm hkp])⟩
        · exact ⟨i, Or.inl (by simp [hik, hip, hiq])⟩
  obtain ⟨r, hr⟩ := hodd
  let flip : (A → Bool) ≃ (A → Bool) :=
    { toFun := fun ε ↦ Function.update ε r (!ε r)
      invFun := fun ε ↦ Function.update ε r (!ε r)
      left_inv := fun ε ↦ by ext j; by_cases hj : j = r <;> simp [hj]
      right_inv := fun ε ↦ by ext j; by_cases hj : j = r <;> simp [hj] }
  have hterm (ε : A → Bool) :
      boolSgn ((flip ε) i) * boolSgn ((flip ε) k) *
        boolSgn ((flip ε) p) * boolSgn ((flip ε) q) =
      -(boolSgn (ε i) * boolSgn (ε k) * boolSgn (ε p) * boolSgn (ε q)) := by
    have hf (j : A) : boolSgn ((flip ε) j) = (if r = j then -1 else 1) * boolSgn (ε j) := by
      by_cases h : r = j
      · subst h; simp [flip]
      · simp [flip, Function.update_of_ne (Ne.symm h), h]
    rw [hf i, hf k, hf p, hf q]
    have hprod : (if r = i then (-1 : ℝ) else 1) * (if r = k then -1 else 1) *
        (if r = p then -1 else 1) * (if r = q then -1 else 1) = -1 := by
      split_ifs at hr ⊢ <;> first | omega | exact hr.elim False.elim False.elim | norm_num
    calc ((if r = i then -1 else 1) * boolSgn (ε i)) *
            ((if r = k then -1 else 1) * boolSgn (ε k)) *
            ((if r = p then -1 else 1) * boolSgn (ε p)) *
            ((if r = q then -1 else 1) * boolSgn (ε q))
        = ((if r = i then -1 else 1) * (if r = k then -1 else 1) *
            (if r = p then -1 else 1) * (if r = q then -1 else 1)) *
          (boolSgn (ε i) * boolSgn (ε k) * boolSgn (ε p) * boolSgn (ε q)) := by ring
      _ = -(boolSgn (ε i) * boolSgn (ε k) * boolSgn (ε p) * boolSgn (ε q)) := by
          rw [hprod, neg_one_mul]
  have hneg : ∑ ε : A → Bool, boolSgn (ε i) * boolSgn (ε k) * boolSgn (ε p) * boolSgn (ε q) =
      -(∑ ε : A → Bool, boolSgn (ε i) * boolSgn (ε k) * boolSgn (ε p) * boolSgn (ε q)) := by
    calc _ = ∑ ε : A → Bool, boolSgn ((flip ε) i) * boolSgn ((flip ε) k) *
              boolSgn ((flip ε) p) * boolSgn ((flip ε) q) := (Equiv.sum_comp flip _).symm
      _ = ∑ ε : A → Bool, -(boolSgn (ε i) * boolSgn (ε k) * boolSgn (ε p) * boolSgn (ε q)) :=
            Finset.sum_congr rfl fun ε _ ↦ hterm ε
      _ = _ := by rw [Finset.sum_neg_distrib]
  linarith

private lemma norm_sq_rad_sum {ι 𝕜 : Type*} [RCLike 𝕜] (A : Finset ι) (v : A → 𝕜) (ε : A → Bool) :
    ‖∑ i : A, (boolSgn (ε i) : 𝕜) * v i‖ ^ 2 =
      ∑ i : A, ∑ k : A, boolSgn (ε i) * boolSgn (ε k) *
        RCLike.re (starRingEnd 𝕜 (v i) * v k) := by
  let S : 𝕜 := ∑ i : A, (boolSgn (ε i) : 𝕜) * v i
  have h1 : ‖S‖ ^ 2 = RCLike.re (starRingEnd 𝕜 S * S) := by
    rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  rw [h1]
  have h2 : starRingEnd 𝕜 S * S =
      ∑ i : A, ∑ k : A, ((boolSgn (ε i) * boolSgn (ε k) : ℝ) : 𝕜) *
        (starRingEnd 𝕜 (v i) * v k) := by
    dsimp only [S]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [map_mul, RCLike.conj_ofReal]
    ring
  rw [h2, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ RCLike.re_ofReal_mul _ _

/-- **Rademacher 2nd moment**: `E_ε [‖∑ i : A, ε_i v_i‖ ^ 2] = ∑ i : A, ‖v_i‖ ^ 2`. -/
theorem radAvg_norm_sq_eq {ι 𝕜 : Type*} [DecidableEq ι] [RCLike 𝕜]
    (A : Finset ι) (v : A → 𝕜) :
    radAvg A (fun ε ↦ ‖∑ i : A, (boolSgn (ε i) : 𝕜) * v i‖ ^ 2) = ∑ i : A, ‖v i‖ ^ 2 := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (A → Bool) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := A → Bool)
  unfold radAvg
  simp_rw [norm_sq_rad_sum]
  rw [Finset.sum_comm]
  have hinner (i : A) :
      ∑ ε : A → Bool, ∑ k : A, boolSgn (ε i) * boolSgn (ε k) *
        RCLike.re (starRingEnd 𝕜 (v i) * v k) =
      (Fintype.card (A → Bool) : ℝ) * ‖v i‖ ^ 2 := by
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single i]
    · simp only [boolSgn_sq, one_mul, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    · intro k _ hki
      rw [← Finset.sum_mul, sum_boolSgn_pair_eq_zero A hki.symm, zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h
  simp_rw [hinner, ← Finset.mul_sum]
  exact mul_div_cancel_left₀ _ hcard_pos.ne'

/-- **Rademacher 4th moment**: `E_ε [‖∑ i : A, ε_i v_i‖ ^ 4] ≤ 3 * (∑ i : A, ‖v_i‖ ^ 2) ^ 2`. -/
theorem radAvg_norm_four_le {ι 𝕜 : Type*} [DecidableEq ι] [RCLike 𝕜]
    (A : Finset ι) (v : A → 𝕜) :
    radAvg A (fun ε ↦ ‖∑ i : A, (boolSgn (ε i) : 𝕜) * v i‖ ^ 4) ≤
      3 * (∑ i : A, ‖v i‖ ^ 2) ^ 2 := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (A → Bool) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := A → Bool)
  let c (i k : A) : ℝ := RCLike.re (starRingEnd 𝕜 (v i) * v k)
  have hc_abs (i k : A) : |c i k| ≤ ‖v i‖ * ‖v k‖ := by
    calc |c i k| ≤ ‖starRingEnd 𝕜 (v i) * v k‖ := RCLike.abs_re_le_norm _
      _ = ‖v i‖ * ‖v k‖ := by rw [norm_mul, RCLike.norm_conj]
  have hpow4 (ε : A → Bool) :
      ‖∑ i : A, (boolSgn (ε i) : 𝕜) * v i‖ ^ 4 =
        ∑ i : A, ∑ k : A, ∑ p : A, ∑ q : A,
          (boolSgn (ε i) * boolSgn (ε k) * boolSgn (ε p) * boolSgn (ε q)) *
            (c i k * c p q) := by
    have h2 := norm_sq_rad_sum A v ε
    calc ‖∑ i : A, (boolSgn (ε i) : 𝕜) * v i‖ ^ 4
        = (‖∑ i : A, (boolSgn (ε i) : 𝕜) * v i‖ ^ 2) *
            (‖∑ i : A, (boolSgn (ε i) : 𝕜) * v i‖ ^ 2) := by ring
      _ = (∑ i : A, ∑ k : A, boolSgn (ε i) * boolSgn (ε k) * c i k) *
            (∑ p : A, ∑ q : A, boolSgn (ε p) * boolSgn (ε q) * c p q) := by rw [h2]
      _ = ∑ i : A, ∑ k : A, ∑ p : A, ∑ q : A,
            (boolSgn (ε i) * boolSgn (ε k) * boolSgn (ε p) * boolSgn (ε q)) *
              (c i k * c p q) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
            Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  let W (i k p q : A) : ℝ :=
    (∑ ε : A → Bool, boolSgn (ε i) * boolSgn (ε k) * boolSgn (ε p) * boolSgn (ε q)) /
      (Fintype.card (A → Bool) : ℝ)
  have hW_le (i k p q : A) : |W i k p q| ≤ 1 := by
    rw [abs_div, abs_of_pos hcard_pos, div_le_one hcard_pos]
    calc |∑ ε : A → Bool, boolSgn (ε i) * boolSgn (ε k) * boolSgn (ε p) * boolSgn (ε q)|
        ≤ ∑ ε : A → Bool, |boolSgn (ε i) * boolSgn (ε k) * boolSgn (ε p) * boolSgn (ε q)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = (Fintype.card (A → Bool) : ℝ) := by
          simp [abs_mul]
  have havg_eq : radAvg A (fun ε ↦ ‖∑ i : A, (boolSgn (ε i) : 𝕜) * v i‖ ^ 4) =
      ∑ i : A, ∑ k : A, ∑ p : A, ∑ q : A, W i k p q * (c i k * c p q) := by
    unfold radAvg
    simp_rw [hpow4]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.sum_mul, mul_div_right_comm]
  have hterm_le (i k p q : A) :
      W i k p q * (c i k * c p q) ≤
        ((if i = k ∧ p = q then (1 : ℝ) else 0) +
          (if i = p ∧ k = q then 1 else 0) +
          (if i = q ∧ k = p then 1 else 0)) * (‖v i‖ * ‖v k‖ * ‖v p‖ * ‖v q‖) := by
    by_cases hvalid : (i = k ∧ p = q) ∨ (i = p ∧ k = q) ∨ (i = q ∧ k = p)
    · have h1 : (1 : ℝ) ≤ (if i = k ∧ p = q then (1 : ℝ) else 0) +
          (if i = p ∧ k = q then 1 else 0) + (if i = q ∧ k = p then 1 else 0) := by
        split_ifs <;> (try tauto) <;> norm_num
      have hbound : W i k p q * (c i k * c p q) ≤ ‖v i‖ * ‖v k‖ * ‖v p‖ * ‖v q‖ := by
        calc W i k p q * (c i k * c p q)
            ≤ |W i k p q * (c i k * c p q)| := le_abs_self _
          _ = |W i k p q| * (|c i k| * |c p q|) := by rw [abs_mul, abs_mul]
          _ ≤ 1 * ((‖v i‖ * ‖v k‖) * (‖v p‖ * ‖v q‖)) :=
              mul_le_mul (hW_le i k p q)
                (mul_le_mul (hc_abs i k) (hc_abs p q) (abs_nonneg _) (by positivity))
                (by positivity) zero_le_one
          _ = ‖v i‖ * ‖v k‖ * ‖v p‖ * ‖v q‖ := by ring
      calc W i k p q * (c i k * c p q)
          ≤ 1 * (‖v i‖ * ‖v k‖ * ‖v p‖ * ‖v q‖) := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)
    · have h1 : ¬ (i = k ∧ p = q) := fun h ↦ hvalid (Or.inl h)
      have h2 : ¬ (i = p ∧ k = q) := fun h ↦ hvalid (Or.inr (Or.inl h))
      have h3 : ¬ (i = q ∧ k = p) := fun h ↦ hvalid (Or.inr (Or.inr h))
      have hW0 : W i k p q = 0 := by
        dsimp only [W]; rw [sum_boolSgn_quad_eq_zero A h1 h2 h3, zero_div]
      rw [hW0, zero_mul]
      refine mul_nonneg (by simp only [h1, h2, h3, ↓reduceIte]; norm_num) (by positivity)
  rw [havg_eq]
  have hsum1 : ∑ i : A, ∑ k : A, ∑ p : A, ∑ q : A,
      (if i = k ∧ p = q then (1 : ℝ) else 0) * (‖v i‖ * ‖v k‖ * ‖v p‖ * ‖v q‖) =
      (∑ i : A, ‖v i‖ ^ 2) ^ 2 := by
    have hinner (i k p : A) : ∑ q : A, (if i = k ∧ p = q then (1 : ℝ) else 0) *
        (‖v i‖ * ‖v k‖ * ‖v p‖ * ‖v q‖) =
        if i = k then ‖v i‖ * ‖v k‖ * ‖v p‖ ^ 2 else 0 := by
      by_cases hik : i = k
      · simp only [hik, ↓reduceIte]; rw [Finset.sum_eq_single p]
        · simp; ring
        · intro q _ hqp; simp [hqp.symm]
        · intro h; exact absurd (Finset.mem_univ p) h
      · simp only [hik, ↓reduceIte]; exact Finset.sum_eq_zero fun q _ ↦ by simp
    simp_rw [hinner]
    have hinner2 (i k : A) : ∑ p : A, (if i = k then ‖v i‖ * ‖v k‖ * ‖v p‖ ^ 2 else 0) =
        if i = k then ‖v i‖ ^ 2 * ∑ p : A, ‖v p‖ ^ 2 else 0 := by
      by_cases hik : i = k
      · simp only [hik, ↓reduceIte, ← Finset.mul_sum]; ring
      · simp [hik]
    simp_rw [hinner2]
    have hinner3 (i : A) : ∑ k : A, (if i = k then ‖v i‖ ^ 2 * ∑ p : A, ‖v p‖ ^ 2 else 0) =
        ‖v i‖ ^ 2 * ∑ p : A, ‖v p‖ ^ 2 := by
      rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki.symm])
        (fun h ↦ absurd (Finset.mem_univ i) h)]
      simp
    simp_rw [hinner3, ← Finset.sum_mul, sq]
  have hsum2 : ∑ i : A, ∑ k : A, ∑ p : A, ∑ q : A,
      (if i = p ∧ k = q then (1 : ℝ) else 0) * (‖v i‖ * ‖v k‖ * ‖v p‖ * ‖v q‖) =
      (∑ i : A, ‖v i‖ ^ 2) ^ 2 := by
    have hinner (i k p : A) : ∑ q : A, (if i = p ∧ k = q then (1 : ℝ) else 0) *
        (‖v i‖ * ‖v k‖ * ‖v p‖ * ‖v q‖) =
        if i = p then ‖v i‖ ^ 2 * ‖v k‖ ^ 2 else 0 := by
      by_cases hip : i = p
      · simp only [hip, ↓reduceIte]; rw [Finset.sum_eq_single k]
        · simp; ring
        · intro q _ hqk; simp [hqk.symm]
        · intro h; exact absurd (Finset.mem_univ k) h
      · simp only [hip, ↓reduceIte]; exact Finset.sum_eq_zero fun q _ ↦ by simp
    simp_rw [hinner]
    have hinner2 (i k : A) : ∑ p : A, (if i = p then ‖v i‖ ^ 2 * ‖v k‖ ^ 2 else 0) =
        ‖v i‖ ^ 2 * ‖v k‖ ^ 2 := by
      rw [Finset.sum_eq_single i (fun p _ hpi ↦ by simp [hpi.symm])
        (fun h ↦ absurd (Finset.mem_univ i) h)]
      simp
    simp_rw [hinner2, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  have hsum3 : ∑ i : A, ∑ k : A, ∑ p : A, ∑ q : A,
      (if i = q ∧ k = p then (1 : ℝ) else 0) * (‖v i‖ * ‖v k‖ * ‖v p‖ * ‖v q‖) =
      (∑ i : A, ‖v i‖ ^ 2) ^ 2 := by
    have hinner (i k p : A) : ∑ q : A, (if i = q ∧ k = p then (1 : ℝ) else 0) *
        (‖v i‖ * ‖v k‖ * ‖v p‖ * ‖v q‖) =
        if k = p then ‖v i‖ ^ 2 * ‖v k‖ ^ 2 else 0 := by
      by_cases hkp : k = p
      · simp only [hkp, ↓reduceIte]; rw [Finset.sum_eq_single i]
        · simp; ring
        · intro q _ hqi; simp [hqi.symm]
        · intro h; exact absurd (Finset.mem_univ i) h
      · simp only [hkp, ↓reduceIte]; exact Finset.sum_eq_zero fun q _ ↦ by simp
    simp_rw [hinner]
    have hinner2 (i k : A) : ∑ p : A, (if k = p then ‖v i‖ ^ 2 * ‖v k‖ ^ 2 else 0) =
        ‖v i‖ ^ 2 * ‖v k‖ ^ 2 := by
      rw [Finset.sum_eq_single k (fun p _ hpk ↦ by simp [hpk.symm])
        (fun h ↦ absurd (Finset.mem_univ k) h)]
      simp
    simp_rw [hinner2, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  calc ∑ i : A, ∑ k : A, ∑ p : A, ∑ q : A, W i k p q * (c i k * c p q)
      ≤ ∑ i : A, ∑ k : A, ∑ p : A, ∑ q : A,
          ((if i = k ∧ p = q then (1 : ℝ) else 0) +
            (if i = p ∧ k = q then 1 else 0) +
            (if i = q ∧ k = p then 1 else 0)) * (‖v i‖ * ‖v k‖ * ‖v p‖ * ‖v q‖) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦
          Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ hterm_le i k p q
    _ = (∑ i : A, ∑ k : A, ∑ p : A, ∑ q : A,
          (if i = k ∧ p = q then (1 : ℝ) else 0) * (‖v i‖ * ‖v k‖ * ‖v p‖ * ‖v q‖)) +
        (∑ i : A, ∑ k : A, ∑ p : A, ∑ q : A,
          (if i = p ∧ k = q then (1 : ℝ) else 0) * (‖v i‖ * ‖v k‖ * ‖v p‖ * ‖v q‖)) +
        (∑ i : A, ∑ k : A, ∑ p : A, ∑ q : A,
          (if i = q ∧ k = p then (1 : ℝ) else 0) * (‖v i‖ * ‖v k‖ * ‖v p‖ * ‖v q‖)) := by
        simp_rw [add_mul, Finset.sum_add_distrib]
    _ = 3 * (∑ i : A, ‖v i‖ ^ 2) ^ 2 := by rw [hsum1, hsum2, hsum3]; ring

section SquareFunction

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Every unconditional basis of `TsirelsonConvexified 𝕜 2` has `1 ≤ u.nnnormProjBound`. -/
theorem one_le_nnnormProjBound
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 2)) :
    (1 : ℝ) ≤ u.nnNormProjBound := by
  have hu0_ne : u 0 ≠ 0 := by
    intro h0
    have h1 := u.ortho 0 0
    rw [h0, map_zero] at h1
    simp at h1
  have hu0_pos : 0 < ‖u 0‖ := norm_pos_iff.2 hu0_ne
  have hproj : u.proj {0} (u 0) = u 0 := by
    simp [u.ortho]
  have hle : ‖u 0‖ ≤ (u.nnNormProjBound : ℝ) * ‖u 0‖ := by
    calc ‖u 0‖ = ‖u.proj {0} (u 0)‖ := by rw [hproj]
      _ ≤ ‖u.proj {0}‖ * ‖u 0‖ := (u.proj {0}).le_opNorm (u 0)
      _ ≤ (u.nnNormProjBound : ℝ) * ‖u 0‖ :=
          mul_le_mul_of_nonneg_right (u.norm_proj_le_nnNormProjBound {0}) hu0_pos.le
  exact (le_mul_iff_one_le_left hu0_pos).1 hle

private lemma coord_finset_sum_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (u : UnconditionalSchauderBasis ℕ 𝕜 X) (A : Finset ℕ) (a : ℕ → 𝕜) {i : ℕ} (hi : i ∈ A) :
    u.coord i (∑ n ∈ A, a n • u n) = a i := by
  rw [map_sum, Finset.sum_eq_single i]
  · simp [u.ortho]
  · intro n _ hni; simp [u.ortho, hni]
  · intro h; exact absurd hi h

private lemma norm_signed_sum_le
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 2))
    (A : Finset ℕ) (a : ℕ → 𝕜) (ε : A → Bool) :
    ‖∑ i : A, (boolSgn (ε i) : 𝕜) • (a i.val • u i.val)‖ ≤
      (2 * (u.nnNormProjBound : ℝ)) * ‖∑ n ∈ A, a n • u n‖ := by
  classical
  let s (n : ℕ) : ℝ := if h : n ∈ A then boolSgn (ε ⟨n, h⟩) else 1
  have hs (n : ℕ) (hn : n ∈ A) : |s n| ≤ 1 := by simp [s, hn]
  have heq : ∑ i : A, (boolSgn (ε i) : 𝕜) • (a i.val • u i.val) =
      ∑ n ∈ A, (s n : 𝕜) • u.coord n (∑ k ∈ A, a k • u k) • u n := by
    rw [← Finset.sum_coe_sort A]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coord_finset_sum_smul u A a i.property]
    simp [s, i.property]
  rw [heq]
  have h := u.norm_sum_ofReal_smul_coord_smul_le u.norm_proj_le_nnNormProjBound A
    zero_le_one hs (∑ n ∈ A, a n • u n)
  simpa only [mul_one] using h

private lemma norm_le_signed_sum
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 2))
    (A : Finset ℕ) (a : ℕ → 𝕜) (ε : A → Bool) :
    ‖∑ n ∈ A, a n • u n‖ ≤
      (2 * (u.nnNormProjBound : ℝ)) * ‖∑ i : A, (boolSgn (ε i) : 𝕜) • (a i.val • u i.val)‖ := by
  classical
  let s (n : ℕ) : ℝ := if h : n ∈ A then boolSgn (ε ⟨n, h⟩) else 1
  have hs (n : ℕ) (hn : n ∈ A) : |s n| ≤ 1 := by simp [s, hn]
  let b (n : ℕ) : 𝕜 := (s n : 𝕜) * a n
  have hsigned : ∑ i : A, (boolSgn (ε i) : 𝕜) • (a i.val • u i.val) = ∑ n ∈ A, b n • u n := by
    rw [← Finset.sum_coe_sort A]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [b, s, i.property, smul_smul]
  have hrecover : ∑ n ∈ A, a n • u n =
      ∑ n ∈ A, (s n : 𝕜) • u.coord n (∑ k ∈ A, b k • u k) • u n := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [coord_finset_sum_smul u A b hn, smul_smul]
    have hss : (s n : 𝕜) * b n = a n := by
      simp only [b, s, hn, ↓reduceDIte, ← mul_assoc, ← RCLike.ofReal_mul, boolSgn_sq,
        RCLike.ofReal_one, one_mul]
    rw [hss]
  rw [hsigned, hrecover]
  have h := u.norm_sum_ofReal_smul_coord_smul_le u.norm_proj_le_nnNormProjBound A
    zero_le_one hs (∑ k ∈ A, b k • u k)
  simpa only [mul_one] using h

/-- The squared square-function of a finite linear combination in `TsirelsonConvexified 𝕜 2`
has finite `tENorm`. -/
theorem tENorm_sqFunc_lt_top
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 2))
    (A : Finset ℕ) (a : ℕ → 𝕜) :
    tENorm (fun j ↦ ∑ i ∈ A, ‖a i‖ ^ 2 * ‖u i j‖ ^ 2) < ⊤ := by
  refine lt_of_le_of_lt (tENorm_finset_sum_le A (fun i j ↦ ‖a i‖ ^ 2 * ‖u i j‖ ^ 2))
    (ENNReal.sum_lt_top.2 fun i _ ↦ ?_)
  have hsmul : (fun j ↦ ‖a i‖ ^ 2 * ‖u i j‖ ^ 2) = (‖a i‖ ^ 2) • (fun j ↦ ‖u i j‖ ^ 2) := rfl
  rw [hsmul, show tENorm ((‖a i‖ ^ 2) • fun j ↦ ‖u i j‖ ^ 2) =
    ‖‖a i‖ ^ 2‖ₑ * tENorm (fun j ↦ ‖u i j‖ ^ 2) from convexENorm_smul (p := 1) _ _]
  exact ENNReal.mul_lt_top eNorm_lt_top (tENorm_sq_lt_top (u i))

/-- **Square-Function Equivalence (Direction 1)**:
`tNorm (fun j ↦ ∑ i ∈ A, ‖a i‖ ^ 2 * ‖u i j‖ ^ 2) ≤ (2 * K)^2 * ‖∑ i ∈ A, a i • u i‖ ^ 2`. -/
theorem tNorm_sqFunc_le
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 2))
    (A : Finset ℕ) (a : ℕ → 𝕜) :
    tNorm (fun j ↦ ∑ i ∈ A, ‖a i‖ ^ 2 * ‖u i j‖ ^ 2) ≤
      (2 * (u.nnNormProjBound : ℝ)) ^ 2 * ‖∑ i ∈ A, a i • u i‖ ^ 2 := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (A → Bool) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := A → Bool)
  let xε (ε : A → Bool) : TsirelsonConvexified 𝕜 2 :=
    ∑ i : A, (boolSgn (ε i) : 𝕜) • (a i.val • u i.val)
  have hcoord (j : ℕ) :
      ∑ i ∈ A, ‖a i‖ ^ 2 * ‖u i j‖ ^ 2 =
        (Fintype.card (A → Bool) : ℝ)⁻¹ * ∑ ε : A → Bool, ‖xε ε j‖ ^ 2 := by
    have hrad := radAvg_norm_sq_eq A (fun i : A ↦ a i.val * u i.val j)
    unfold radAvg at hrad
    rw [← div_eq_inv_mul]
    calc ∑ i ∈ A, ‖a i‖ ^ 2 * ‖u i j‖ ^ 2
        = ∑ i : A, ‖a i.val * u i.val j‖ ^ 2 := by
          rw [← Finset.sum_coe_sort A]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [norm_mul, mul_pow]
      _ = (∑ ε : A → Bool, ‖∑ i : A, (boolSgn (ε i) : 𝕜) * (a i.val * u i.val j)‖ ^ 2) /
            (Fintype.card (A → Bool) : ℝ) := hrad.symm
      _ = (∑ ε : A → Bool, ‖xε ε j‖ ^ 2) / (Fintype.card (A → Bool) : ℝ) := by
          congr 1; refine Finset.sum_congr rfl fun ε _ ↦ ?_
          congr 2; simp only [xε, TsirelsonConvexified.finset_sum_apply,
            TsirelsonConvexified.smul_apply]
  have hfun : (fun j ↦ ∑ i ∈ A, ‖a i‖ ^ 2 * ‖u i j‖ ^ 2) =
      (Fintype.card (A → Bool) : ℝ)⁻¹ • fun j ↦ ∑ ε : A → Bool, ‖xε ε j‖ ^ 2 := funext hcoord
  rw [hfun, tNorm_smul, abs_of_pos (inv_pos.2 hcard_pos)]
  calc (Fintype.card (A → Bool) : ℝ)⁻¹ * tNorm (fun j ↦ ∑ ε : A → Bool, ‖xε ε j‖ ^ 2)
      ≤ (Fintype.card (A → Bool) : ℝ)⁻¹ * ∑ ε : A → Bool, tNorm (fun j ↦ ‖xε ε j‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (tNorm_finset_sum_le Finset.univ fun ε _ ↦ tENorm_sq_lt_top (xε ε))
          (inv_nonneg.2 hcard_pos.le)
    _ = (Fintype.card (A → Bool) : ℝ)⁻¹ * ∑ ε : A → Bool, ‖xε ε‖ ^ 2 := by
        congr 1; exact Finset.sum_congr rfl fun ε _ ↦ (norm_sq_eq_tNorm (xε ε)).symm
    _ ≤ (Fintype.card (A → Bool) : ℝ)⁻¹ *
          ∑ _ : A → Bool, ((2 * (u.nnNormProjBound : ℝ)) * ‖∑ i ∈ A, a i • u i‖) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ ↦ ?_)
          (inv_nonneg.2 hcard_pos.le)
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_signed_sum_le u A a ε) 2
    _ = (2 * (u.nnNormProjBound : ℝ)) ^ 2 * ‖∑ i ∈ A, a i • u i‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hcard_pos.ne', one_mul, mul_pow]

/-- **Square-Function Equivalence (Direction 2)**:
`‖∑ i ∈ A, a i • u i‖ ^ 2 ≤ 2162 * (2 * K)^2 * tNorm (fun j ↦ ∑ i ∈ A, ‖a i‖ ^ 2 * ‖u i j‖ ^ 2)`. -/
theorem norm_sq_le_tNorm_sqFunc
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 2))
    (A : Finset ℕ) (a : ℕ → 𝕜) :
    ‖∑ i ∈ A, a i • u i‖ ^ 2 ≤
      2162 * (2 * (u.nnNormProjBound : ℝ)) ^ 2 *
        tNorm (fun j ↦ ∑ i ∈ A, ‖a i‖ ^ 2 * ‖u i j‖ ^ 2) := by
  let N : ℕ := Fintype.card (A → Bool)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Fintype.card_pos (α := A → Bool)
  let e : Fin N ≃ (A → Bool) := (Fintype.equivFin (A → Bool)).symm
  let x : TsirelsonConvexified 𝕜 2 := ∑ i ∈ A, a i • u i
  let xε (ε : A → Bool) : TsirelsonConvexified 𝕜 2 :=
    ∑ i : A, (boolSgn (ε i) : 𝕜) • (a i.val • u i.val)
  let K : ℝ := 2 * (u.nnNormProjBound : ℝ)
  have hK_nn : 0 ≤ K := by positivity
  let f (k : Fin N) (j : ℕ) : ℝ := ‖xε (e k) j‖ ^ 2
  have h4 : ‖x‖ ^ 4 ≤ K ^ 4 * ((∑ k : Fin N, (tNorm (f k)) ^ 2) / (N : ℝ)) := by
    have hε (k : Fin N) : ‖x‖ ^ 4 ≤ K ^ 4 * (tNorm (f k)) ^ 2 := by
      have h1 : ‖x‖ ≤ K * ‖xε (e k)‖ := norm_le_signed_sum u A a (e k)
      have h2 := pow_le_pow_left₀ (norm_nonneg x) h1 4
      rw [mul_pow, show ‖xε (e k)‖ ^ 4 = (‖xε (e k)‖ ^ 2) ^ 2 by ring,
        norm_sq_eq_tNorm (xε (e k))] at h2
      exact h2
    calc ‖x‖ ^ 4 = (∑ _ : Fin N, ‖x‖ ^ 4) / (N : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_div_cancel_left₀ _ hN_pos.ne']
      _ ≤ (∑ k : Fin N, K ^ 4 * (tNorm (f k)) ^ 2) / (N : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ ↦ hε k) hN_pos.le
      _ = K ^ 4 * ((∑ k : Fin N, (tNorm (f k)) ^ 2) / (N : ℝ)) := by
          rw [← Finset.mul_sum, mul_div_assoc]
  have h2 : ‖x‖ ^ 2 ≤ K ^ 2 * ((Real.sqrt (N : ℝ))⁻¹ *
      Real.sqrt (∑ k : Fin N, (tNorm (f k)) ^ 2)) := by
    have hsq := Real.sqrt_le_sqrt h4
    rw [show ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _),
      Real.sqrt_mul (by positivity), show K ^ 4 = (K ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg K), Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      div_eq_inv_mul] at hsq
    exact hsq
  have hconc := tNorm_two_concave (x := f) (fun k j ↦ sq_nonneg _)
    (fun k ↦ tENorm_sq_lt_top (xε (e k)))
  have hrad4 (j : ℕ) :
      (Real.sqrt (N : ℝ))⁻¹ * Real.sqrt (∑ k : Fin N, (f k j) ^ 2) ≤
        2 * (∑ i ∈ A, ‖a i‖ ^ 2 * ‖u i j‖ ^ 2) := by
    have hsum_eq : ∑ k : Fin N, (f k j) ^ 2 =
        ∑ ε : A → Bool, ‖∑ i : A, (boolSgn (ε i) : 𝕜) * (a i.val * u i.val j)‖ ^ 4 := by
      have h1 : ∑ k : Fin N, (f k j) ^ 2 = ∑ ε : A → Bool, (‖xε ε j‖ ^ 2) ^ 2 :=
        Equiv.sum_comp e fun ε ↦ (‖xε ε j‖ ^ 2) ^ 2
      rw [h1]
      refine Finset.sum_congr rfl fun ε _ ↦ ?_
      rw [show (‖xε ε j‖ ^ 2) ^ 2 = ‖xε ε j‖ ^ 4 by ring]
      congr 2; simp only [xε, TsirelsonConvexified.finset_sum_apply,
        TsirelsonConvexified.smul_apply]
    have h4m := radAvg_norm_four_le A (fun i : A ↦ a i.val * u i.val j)
    unfold radAvg at h4m
    have hsq_eq : ∑ i : A, ‖a i.val * u i.val j‖ ^ 2 = ∑ i ∈ A, ‖a i‖ ^ 2 * ‖u i j‖ ^ 2 := by
      rw [← Finset.sum_coe_sort A]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [norm_mul, mul_pow]
    rw [hsq_eq] at h4m
    have hdiv_le : (∑ k : Fin N, (f k j) ^ 2) / (N : ℝ) ≤
        4 * (∑ i ∈ A, ‖a i‖ ^ 2 * ‖u i j‖ ^ 2) ^ 2 := by
      rw [hsum_eq]
      exact h4m.trans (by nlinarith [sq_nonneg (∑ i ∈ A, ‖a i‖ ^ 2 * ‖u i j‖ ^ 2)])
    have hsqrt := Real.sqrt_le_sqrt hdiv_le
    rw [Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), div_eq_inv_mul,
      Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))] at hsqrt
    exact hsqrt
  have hnorm_rad4 : (Real.sqrt (N : ℝ))⁻¹ *
      tNorm (fun j ↦ Real.sqrt (∑ k : Fin N, (f k j) ^ 2)) ≤
      2 * tNorm (fun j ↦ ∑ i ∈ A, ‖a i‖ ^ 2 * ‖u i j‖ ^ 2) := by
    have hsmul : (Real.sqrt (N : ℝ))⁻¹ *
        tNorm (fun j ↦ Real.sqrt (∑ k : Fin N, (f k j) ^ 2)) =
        tNorm ((Real.sqrt (N : ℝ))⁻¹ • fun j ↦ Real.sqrt (∑ k : Fin N, (f k j) ^ 2)) := by
      rw [tNorm_smul, abs_of_pos (inv_pos.2 (Real.sqrt_pos.2 hN_pos))]
    have h2smul : 2 * tNorm (fun j ↦ ∑ i ∈ A, ‖a i‖ ^ 2 * ‖u i j‖ ^ 2) =
        tNorm ((2 : ℝ) • fun j ↦ ∑ i ∈ A, ‖a i‖ ^ 2 * ‖u i j‖ ^ 2) := by
      rw [tNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [hsmul, h2smul]
    have h2fin : tENorm ((2 : ℝ) • fun j ↦ ∑ i ∈ A, ‖a i‖ ^ 2 * ‖u i j‖ ^ 2) < ⊤ := by
      rw [show tENorm ((2 : ℝ) • fun j ↦ ∑ i ∈ A, ‖a i‖ ^ 2 * ‖u i j‖ ^ 2) =
        ‖(2 : ℝ)‖ₑ * tENorm (fun j ↦ ∑ i ∈ A, ‖a i‖ ^ 2 * ‖u i j‖ ^ 2) from
        convexENorm_smul (p := 1) _ _]
      exact ENNReal.mul_lt_top eNorm_lt_top (tENorm_sqFunc_lt_top u A a)
    refine tNorm_mono h2fin fun j ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)),
      abs_of_nonneg (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)))]
    exact hrad4 j
  calc ‖x‖ ^ 2
      ≤ K ^ 2 * ((Real.sqrt (N : ℝ))⁻¹ * Real.sqrt (∑ k : Fin N, (tNorm (f k)) ^ 2)) := h2
    _ ≤ K ^ 2 * ((Real.sqrt (N : ℝ))⁻¹ *
          (1081 * tNorm (fun j ↦ Real.sqrt (∑ k : Fin N, (f k j) ^ 2)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hconc (inv_nonneg.2 (Real.sqrt_nonneg _))) (sq_nonneg K)
    _ = 1081 * K ^ 2 *
          ((Real.sqrt (N : ℝ))⁻¹ * tNorm (fun j ↦ Real.sqrt (∑ k : Fin N, (f k j) ^ 2))) := by
        ring
    _ ≤ 1081 * K ^ 2 * (2 * tNorm (fun j ↦ ∑ i ∈ A, ‖a i‖ ^ 2 * ‖u i j‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hnorm_rad4 (by positivity)
    _ = 2162 * K ^ 2 * tNorm (fun j ↦ ∑ i ∈ A, ‖a i‖ ^ 2 * ‖u i j‖ ^ 2) := by ring

/-- **Column-Sum Bound**: for any normalized unconditional basis `u` of `TsirelsonConvexified 𝕜 2`,
every column sum of squared coordinates is uniformly bounded by `2162 * (2 * K_u)^2`. -/
theorem sum_norm_sq_coord_le
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonConvexified 𝕜 2))
    (hu : u.IsNormalized) (s : Finset ℕ) (j : ℕ) :
    ∑ n ∈ s, ‖u n j‖ ^ 2 ≤ 2162 * (2 * (u.nnNormProjBound : ℝ)) ^ 2 := by
  set S : ℝ := ∑ n ∈ s, ‖u n j‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun n _ ↦ sq_nonneg _
  by_cases hS0 : S = 0
  · rw [hS0]; positivity
  have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
  let a (n : ℕ) : 𝕜 := starRingEnd 𝕜 (u n j)
  let x : TsirelsonConvexified 𝕜 2 := ∑ n ∈ s, a n • u n
  have hx_j : x j = (S : 𝕜) := by
    simp only [x, a, TsirelsonConvexified.finset_sum_apply, TsirelsonConvexified.smul_apply,
      RCLike.conj_mul, S]
    push_cast; rfl
  have hS_le_norm : S ≤ ‖x‖ := by
    have h1 := TsirelsonConvexified.coord_norm_le_norm x j
    rw [hx_j, RCLike.norm_ofReal, abs_of_nonneg hS_nn] at h1
    exact h1
  have hsqFunc_le : tNorm (fun k ↦ ∑ n ∈ s, ‖a n‖ ^ 2 * ‖u n k‖ ^ 2) ≤ S := by
    have hfin (n : ℕ) (_ : n ∈ s) : tENorm (fun k ↦ ‖a n‖ ^ 2 * ‖u n k‖ ^ 2) < ⊤ := by
      have hsmul : (fun k ↦ ‖a n‖ ^ 2 * ‖u n k‖ ^ 2) =
          (‖a n‖ ^ 2) • fun k ↦ ‖u n k‖ ^ 2 := rfl
      rw [hsmul, show tENorm ((‖a n‖ ^ 2) • fun k ↦ ‖u n k‖ ^ 2) =
        ‖‖a n‖ ^ 2‖ₑ * tENorm (fun k ↦ ‖u n k‖ ^ 2) from convexENorm_smul (p := 1) _ _]
      exact ENNReal.mul_lt_top eNorm_lt_top (tENorm_sq_lt_top (u n))
    calc tNorm (fun k ↦ ∑ n ∈ s, ‖a n‖ ^ 2 * ‖u n k‖ ^ 2)
        ≤ ∑ n ∈ s, tNorm (fun k ↦ ‖a n‖ ^ 2 * ‖u n k‖ ^ 2) :=
          tNorm_finset_sum_le s hfin
      _ = ∑ n ∈ s, ‖u n j‖ ^ 2 * ‖u n‖ ^ 2 := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          change tNorm ((‖a n‖ ^ 2) • fun k ↦ ‖u n k‖ ^ 2) = _
          rw [tNorm_smul, abs_of_nonneg (sq_nonneg _), ← norm_sq_eq_tNorm (u n)]
          simp [a]
      _ = S := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [GeneralSchauderBasis.isNormalized_iff.1 hu n, one_pow, mul_one]
  have hS2 : S ^ 2 ≤ 2162 * (2 * (u.nnNormProjBound : ℝ)) ^ 2 * S := by
    calc S ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ hS_nn hS_le_norm 2
      _ ≤ 2162 * (2 * (u.nnNormProjBound : ℝ)) ^ 2 *
            tNorm (fun k ↦ ∑ n ∈ s, ‖a n‖ ^ 2 * ‖u n k‖ ^ 2) :=
          norm_sq_le_tNorm_sqFunc u s a
      _ ≤ 2162 * (2 * (u.nnNormProjBound : ℝ)) ^ 2 * S :=
          mul_le_mul_of_nonneg_left hsqFunc_le (by positivity)
  have hS2' : S * S ≤ (2162 * (2 * (u.nnNormProjBound : ℝ)) ^ 2) * S := by linarith
  exact le_of_mul_le_mul_right hS2' hS_pos

end SquareFunction

end Tsirelson
