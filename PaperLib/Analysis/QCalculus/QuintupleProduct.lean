module

public import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Analysis.Normed.Field.Instances
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Watson's Quintuple Product Identity

Layer 3 development of the analytic quintuple product $\mathcal{Q}(x; q)$ over normed fields, its
functional equations and single-base $q$-Pochhammer quotient factorization, and Watson's quintuple
product identity via the Carlitz--Subbarao Cauchy product of two Jacobi triple products combined
with Euler's pentagonal number theorem.

## Main declarations

* Definition & functional equations: `QCalculus.quintupleProduct`, `QCalculus.quintupleProduct_def`,
  `QCalculus.quintupleProduct_zero_right`, `QCalculus.quintupleProduct_neg_one_left`,
  `QCalculus.quintupleProduct_inv`, `QCalculus.quintupleProduct_mul_left`,
  `QCalculus.qPochhammerInf_sq_mul_eq_quintupleProduct_mul`,
  `QCalculus.quintupleProduct_eq_div_qPochhammerInf`.
* Watson's quintuple product identity & Jacobi trisection:
  `QCalculus.summable_norm_quintuple_product_left`,
  `QCalculus.summable_norm_quintuple_product_right`,
  `QCalculus.summable_norm_quintuple_product_inv_branch`,
  `QCalculus.summable_norm_quintuple_product`, `QCalculus.hasSum_quintuple_product`,
  `QCalculus.tsum_quintuple_product`, `QCalculus.tsum_quintuple_product_add`,
  `QCalculus.quintupleProduct_eq_jacobi_trisection`.
* Non-vacuity & vanishing witnesses: `QCalculus.tsum_quintuple_product_witness`,
  `QCalculus.quintupleProduct_neg_one_one_half`.
-/

@[expose] public section

namespace QCalculus

/-! ### Definition and elementary evaluations -/

section NormedField

variable {𝕜 : Type*} [NormedField 𝕜]

/-- The analytic quintuple product
$\mathcal{Q}(x; q) = (-q / x; q)_\infty (-x; q)_\infty (q; q)_\infty
(q / x^2; q^2)_\infty (q x^2; q^2)_\infty$ over a normed field `𝕜`. -/
noncomputable def quintupleProduct (x q : 𝕜) : 𝕜 :=
  TauCeti.qPochhammerInf (-q / x) q * TauCeti.qPochhammerInf (-x) q *
    TauCeti.qPochhammerInf q q *
    TauCeti.qPochhammerInf (q / x ^ 2) (q ^ 2) *
    TauCeti.qPochhammerInf (q * x ^ 2) (q ^ 2)

/-- Explicit five-factor $q$-Pochhammer expansion of `quintupleProduct x q`. -/
theorem quintupleProduct_def (x q : 𝕜) :
    quintupleProduct x q =
      TauCeti.qPochhammerInf (-q / x) q * TauCeti.qPochhammerInf (-x) q *
        TauCeti.qPochhammerInf q q *
        TauCeti.qPochhammerInf (q / x ^ 2) (q ^ 2) *
        TauCeti.qPochhammerInf (q * x ^ 2) (q ^ 2) :=
  rfl

/-- Degenerate base evaluation $\mathcal{Q}(x; 0) = 1 + x$ over any normed field `𝕜`. -/
@[simp, grind =]
theorem quintupleProduct_zero_right (x : 𝕜) : quintupleProduct x 0 = 1 + x := by
  simp [quintupleProduct_def]

/-- Root evaluation $\mathcal{Q}(-1; q) = 0$ at $x = -1$ over any normed field `𝕜` (valid in
particular whenever $\lVert q \rVert < 1$). -/
@[simp, grind =]
theorem quintupleProduct_neg_one_left (q : 𝕜) : quintupleProduct (-1 : 𝕜) q = 0 := by
  simp [quintupleProduct_def]

end NormedField

/-! ### Functional equations and single-base $q$-Pochhammer factorization -/

section FunctionalEquations

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

omit [CompleteSpace 𝕜] in
private lemma norm_pow_lt_one_of_norm_lt_one {q : 𝕜} (hq : ‖q‖ < 1) {n : ℕ} (hn : n ≠ 0) :
    ‖q ^ n‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hn

/-- Inversion symmetry $\mathcal{Q}(x^{-1}; q) = x^{-1} \mathcal{Q}(x; q)$ for $\lVert q \rVert < 1$
and $x \ne 0$ over any complete normed field `𝕜`. -/
theorem quintupleProduct_inv {x q : 𝕜} (hq : ‖q‖ < 1) (hx : x ≠ 0) :
    quintupleProduct x⁻¹ q = x⁻¹ * quintupleProduct x q := by
  rw [quintupleProduct_def, quintupleProduct_def, div_inv_eq_mul, inv_pow, div_inv_eq_mul,
    ← div_eq_mul_inv]
  have h1 := TauCeti.qPochhammerInf_eq_mul_shift hq (-x⁻¹)
  have h2 := TauCeti.qPochhammerInf_eq_mul_shift hq (-x)
  rw [show -x⁻¹ * q = -q / x by field_simp [hx]] at h1
  rw [show -x * q = -q * x by ring] at h2
  have hfac : 1 - (-x⁻¹) = x⁻¹ * (1 - (-x)) := by field_simp [hx]; ring
  rw [h1, h2, hfac]; ring

/-- Quasi-periodicity $\mathcal{Q}(q x; q) = -(q x^3)^{-1} \mathcal{Q}(x; q)$ for
$\lVert q \rVert < 1$, $q \ne 0$, and $x \ne 0$ over any complete normed field `𝕜`. -/
theorem quintupleProduct_mul_left {x q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hx : x ≠ 0) :
    quintupleProduct (q * x) q = -(q * x ^ 3)⁻¹ * quintupleProduct x q := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_of_norm_lt_one hq two_ne_zero
  rw [quintupleProduct_def, quintupleProduct_def,
    show -q / (q * x) = -x⁻¹ by field_simp [hq0, hx],
    show q / (q * x) ^ 2 = (q * x ^ 2)⁻¹ by field_simp [hq0, hx]]
  have hs1 := TauCeti.qPochhammerInf_eq_mul_shift hq (-x⁻¹)
  have hs2 := TauCeti.qPochhammerInf_eq_mul_shift hq (-x)
  have hs3 := TauCeti.qPochhammerInf_eq_mul_shift hq2 (q * x ^ 2)⁻¹
  have hs4 := TauCeti.qPochhammerInf_eq_mul_shift hq2 (q * x ^ 2)
  rw [show -x⁻¹ * q = -q / x by field_simp [hx]] at hs1
  rw [show -x * q = -(q * x) by ring] at hs2
  rw [show (q * x ^ 2)⁻¹ * q ^ 2 = q / x ^ 2 by field_simp [hq0, hx]] at hs3
  rw [show q * x ^ 2 * q ^ 2 = q * (q * x) ^ 2 by ring] at hs4
  have hf1 : 1 - (-x⁻¹) = x⁻¹ * (1 - (-x)) := by field_simp [hx]; ring
  have hf2 : 1 - (q * x ^ 2)⁻¹ = -(q * x ^ 2)⁻¹ * (1 - q * x ^ 2) := by
    field_simp [hq0, hx]; ring
  have hinv : x⁻¹ * -(q * x ^ 2)⁻¹ = -(q * x ^ 3)⁻¹ := by field_simp [hq0, hx]
  rw [hs1, hs2, hs3, hs4, hf1, hf2]
  linear_combination (norm := ring)
    hinv * (1 - (-x)) * (1 - q * x ^ 2) *
      TauCeti.qPochhammerInf (-q / x) q * TauCeti.qPochhammerInf (-(q * x)) q *
      TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (q / x ^ 2) (q ^ 2) *
      TauCeti.qPochhammerInf (q * (q * x) ^ 2) (q ^ 2)

/-- Division-free single-base $q$-Pochhammer factorization
$(q; q)_\infty (x^2; q)_\infty (q / x^2; q)_\infty =
\mathcal{Q}(x; q) (x; q)_\infty (q / x; q)_\infty$
for $\lVert q \rVert < 1$ and $x \ne 0$ over any complete normed field `𝕜`. -/
theorem qPochhammerInf_sq_mul_eq_quintupleProduct_mul {x q : 𝕜} (hq : ‖q‖ < 1) (hx : x ≠ 0) :
    TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (x ^ 2) q *
        TauCeti.qPochhammerInf (q / x ^ 2) q =
      quintupleProduct x q *
        (TauCeti.qPochhammerInf x q * TauCeti.qPochhammerInf (q / x) q) := by
  have h1 : TauCeti.qPochhammerInf (x ^ 2) q =
      TauCeti.qPochhammerInf x q * TauCeti.qPochhammerInf (-x) q *
        TauCeti.qPochhammerInf (q * x ^ 2) (q ^ 2) := by
    rw [qPochhammerInf_eq_mul_even_odd (x ^ 2) hq, qPochhammerInf_sq_eq_mul_neg x hq,
      mul_comm (x ^ 2) q]
  have h2 : TauCeti.qPochhammerInf (q / x ^ 2) q =
      TauCeti.qPochhammerInf (q / x ^ 2) (q ^ 2) *
        (TauCeti.qPochhammerInf (q / x) q * TauCeti.qPochhammerInf (-q / x) q) := by
    rw [qPochhammerInf_eq_mul_even_odd (q / x ^ 2) hq,
      show q / x ^ 2 * q = (q / x) ^ 2 by field_simp [hx],
      qPochhammerInf_sq_eq_mul_neg (q / x) hq, neg_div]
  rw [h1, h2, quintupleProduct_def]; ring

/-- Single-base $q$-Pochhammer quotient representation
$\mathcal{Q}(x; q) =
\frac{(q; q)_\infty (x^2; q)_\infty (q / x^2; q)_\infty}{(x; q)_\infty (q / x; q)_\infty}$
for $\lVert q \rVert < 1$, $x \ne 0$, $(x; q)_\infty \ne 0$, and $(q / x; q)_\infty \ne 0$ over any
complete normed field `𝕜`. -/
theorem quintupleProduct_eq_div_qPochhammerInf {x q : 𝕜} (hq : ‖q‖ < 1) (hx : x ≠ 0)
    (hx1 : TauCeti.qPochhammerInf x q ≠ 0) (hx2 : TauCeti.qPochhammerInf (q / x) q ≠ 0) :
    quintupleProduct x q =
      TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (x ^ 2) q *
        TauCeti.qPochhammerInf (q / x ^ 2) q /
        (TauCeti.qPochhammerInf x q * TauCeti.qPochhammerInf (q / x) q) :=
  eq_div_of_mul_eq (mul_ne_zero hx1 hx2)
    (qPochhammerInf_sq_mul_eq_quintupleProduct_mul hq hx).symm

end FunctionalEquations

/-! ### Absolute summability and Watson's quintuple product identity -/

section QuintupleProductIdentity

private lemma two_dvd_pentagonal_num (k : ℤ) : 2 ∣ k * (3 * k - 1) := by
  rw [show k * (3 * k - 1) = k * (k - 1) + 2 * k ^ 2 by ring]
  exact dvd_add (Int.even_mul_pred_self k).two_dvd (dvd_mul_right 2 _)

private lemma two_dvd_pentagonal_num_pos (k : ℤ) : 2 ∣ k * (3 * k + 1) := by
  have h := two_dvd_pentagonal_num (-k)
  rwa [show (-k) * (3 * (-k) - 1) = k * (3 * k + 1) by ring] at h

private lemma pentagonal_pos_of_ne_zero {k : ℤ} (hk : k ≠ 0) : 0 < k * (3 * k - 1) / 2 := by
  have hle : 2 ≤ k * (3 * k - 1) := by rcases lt_or_gt_of_ne hk with h | h <;> nlinarith
  omega

private lemma two_mul_pred_div_two_add (m : ℤ) : 2 * (m * (m - 1) / 2) + m = m ^ 2 := by
  obtain ⟨c, hc⟩ := (Int.even_mul_pred_self m).two_dvd
  rw [show m * (m - 1) / 2 = c by omega]; linear_combination -hc

private lemma three_mul_pred_div_two_add (k : ℤ) :
    3 * (k * (k - 1) / 2) + k = k * (3 * k - 1) / 2 := by
  obtain ⟨m, hm⟩ := (Int.even_mul_pred_self k).two_dvd
  rw [show k * (k - 1) / 2 = m by omega,
    show k * (3 * k - 1) = 2 * (3 * m + k) by linear_combination 3 * hm,
    Int.mul_ediv_cancel_left _ (by norm_num)]

private lemma three_mul_pred_div_two_add_two_mul (k : ℤ) :
    3 * (k * (k - 1) / 2) + 2 * k = k * (3 * k + 1) / 2 := by
  obtain ⟨m, hm⟩ := (Int.even_mul_pred_self k).two_dvd
  rw [show k * (k - 1) / 2 = m by omega,
    show k * (3 * k + 1) = 2 * (3 * m + 2 * k) by linear_combination 3 * hm,
    Int.mul_ediv_cancel_left _ (by norm_num)]

private lemma pentagonal_neg (k : ℤ) : (-k) * (3 * (-k) - 1) / 2 = k * (3 * k + 1) / 2 :=
  congrArg (· / 2) (by ring)

private lemma pentagonal_pos_neg (k : ℤ) : (-k) * (3 * (-k) + 1) / 2 = k * (3 * k - 1) / 2 :=
  congrArg (· / 2) (by ring)

private lemma quintuple_exp_mod_three_zero (k j : ℤ) :
    (k + 2 * j) * (k + 2 * j - 1) / 2 + (k - j) ^ 2 =
      k * (3 * k - 1) / 2 + 2 * (j * (3 * j - 1) / 2) := by
  obtain ⟨a, ha⟩ := (Int.even_mul_pred_self (k + 2 * j)).two_dvd
  obtain ⟨b, hb⟩ := two_dvd_pentagonal_num k
  obtain ⟨c, hc⟩ := two_dvd_pentagonal_num j
  rw [show (k + 2 * j) * (k + 2 * j - 1) / 2 = a by omega,
    show k * (3 * k - 1) / 2 = b by omega, show j * (3 * j - 1) / 2 = c by omega]
  have : 2 * (a + (k - j) ^ 2) = 2 * (b + 2 * c) := by linear_combination -ha + hb + 2 * hc
  omega

private lemma quintuple_exp_mod_three_one (k j : ℤ) :
    (k + 1 - 2 * j) * (k - 2 * j) / 2 + (k + j) ^ 2 =
      k * (3 * k + 1) / 2 + 2 * (j * (3 * j - 1) / 2) := by
  obtain ⟨a, ha⟩ := (show 2 ∣ (k + 1 - 2 * j) * (k - 2 * j) by
    simpa [show k + 1 - 2 * j - 1 = k - 2 * j by omega] using
      (Int.even_mul_pred_self (k + 1 - 2 * j)).two_dvd)
  obtain ⟨b, hb⟩ := two_dvd_pentagonal_num_pos k
  obtain ⟨c, hc⟩ := two_dvd_pentagonal_num j
  rw [show (k + 1 - 2 * j) * (k - 2 * j) / 2 = a by omega,
    show k * (3 * k + 1) / 2 = b by omega, show j * (3 * j - 1) / 2 = c by omega]
  have : 2 * (a + (k + j) ^ 2) = 2 * (b + 2 * c) := by linear_combination -ha + hb + 2 * hc
  omega

private lemma quintuple_exp_mod_three_two_pair (k : ℤ) (r : ℕ) :
    (3 * k + 2 - 2 * (k - (r : ℤ))) * (3 * k + 2 - 2 * (k - (r : ℤ)) - 1) / 2 + (k - (r : ℤ)) ^ 2 =
      (3 * k + 2 - 2 * (k + 1 + (r : ℤ))) * (3 * k + 2 - 2 * (k + 1 + (r : ℤ)) - 1) / 2 +
        (k + 1 + (r : ℤ)) ^ 2 := by
  obtain ⟨a, ha⟩ := (Int.even_mul_pred_self (3 * k + 2 - 2 * (k - (r : ℤ)))).two_dvd
  obtain ⟨b, hb⟩ := (Int.even_mul_pred_self (3 * k + 2 - 2 * (k + 1 + (r : ℤ)))).two_dvd
  rw [show (3 * k + 2 - 2 * (k - (r : ℤ))) * (3 * k + 2 - 2 * (k - (r : ℤ)) - 1) / 2 = a by omega,
    show (3 * k + 2 - 2 * (k + 1 + (r : ℤ))) *
      (3 * k + 2 - 2 * (k + 1 + (r : ℤ)) - 1) / 2 = b by omega]
  have : 2 * (a + (k - (r : ℤ)) ^ 2) = 2 * (b + (k + 1 + (r : ℤ)) ^ 2) := by
    linear_combination -ha + hb
  omega

private def natSumEquivInt (k : ℤ) : ℕ ⊕ ℕ ≃ ℤ where
  toFun | Sum.inl r => k - r | Sum.inr r => k + 1 + r
  invFun m := if m ≤ k then Sum.inl (k - m).toNat else Sum.inr (m - (k + 1)).toNat
  left_inv := by
    rintro (r | r) <;> dsimp only
    · simp [show k - (r : ℤ) ≤ k by omega]
    · simp [show ¬ (k + 1 + (r : ℤ) ≤ k) by omega,
        show k + 1 + (r : ℤ) - (k + 1) = (r : ℤ) by omega]
  right_inv m := by dsimp only; split_ifs with h <;> dsimp only <;> omega

private def cauchyShiftEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.1 - 2 * p.2, p.2)
  invFun p := (p.1 + 2 * p.2, p.2)
  left_inv := fun ⟨_, _⟩ ↦ Prod.ext (sub_add_cancel _ _) rfl
  right_inv := fun ⟨_, _⟩ ↦ Prod.ext (add_sub_cancel_right _ _) rfl

section Summability

variable {𝕜 : Type*} [NormedField 𝕜]

private lemma neg_one_zpow_neg (n : ℤ) : (-1 : 𝕜) ^ (-n) = (-1 : 𝕜) ^ n := by
  rw [zpow_neg]
  exact inv_eq_of_mul_eq_one_right <| by
    rw [← zpow_add₀ (by norm_num : (-1 : 𝕜) ≠ 0), ← two_mul, zpow_mul, zpow_two, neg_mul_neg,
      one_mul, one_zpow]

private lemma neg_one_zpow_sub (a b : ℤ) : (-1 : 𝕜) ^ (a - b) = (-1 : 𝕜) ^ a * (-1 : 𝕜) ^ b := by
  rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (-1 : 𝕜) ≠ 0), neg_one_zpow_neg]

private lemma neg_one_zpow_add (a b : ℤ) : (-1 : 𝕜) ^ (a + b) = (-1 : 𝕜) ^ a * (-1 : 𝕜) ^ b :=
  zpow_add₀ (by norm_num : (-1 : 𝕜) ≠ 0) a b

private lemma neg_one_zpow_pair_add_eq_zero (k : ℤ) (r : ℕ) :
    (-1 : 𝕜) ^ (k - (r : ℤ)) + (-1 : 𝕜) ^ (k + 1 + (r : ℤ)) = 0 := by
  rw [neg_one_zpow_sub, neg_one_zpow_add, neg_one_zpow_add, zpow_one]; ring

/-- Absolute summability of the first bilateral quintuple-product branch
$\sum_{k \in \mathbb{Z}} (-1)^k q^{k(3k - 1)/2} x^{3k}$ for $\lVert q \rVert < 1$ and $x \ne 0$
over any normed field `𝕜`. -/
theorem summable_norm_quintuple_product_left {x q : 𝕜} (hq : ‖q‖ < 1) (hx : x ≠ 0) :
    Summable fun k : ℤ ↦ ‖(-1 : 𝕜) ^ k * q ^ (k * (3 * k - 1) / 2) * x ^ (3 * k)‖ := by
  by_cases hq0 : q = 0
  · subst hq0
    refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    rw [Finset.mem_singleton] at hk
    rw [zero_zpow _ (pentagonal_pos_of_ne_zero hk).ne', mul_zero, zero_mul, norm_zero]
  · let ι : 𝕜 →+* UniformSpace.Completion 𝕜 := UniformSpace.Completion.coeRingHom
    have hnorm : ∀ y : 𝕜, ‖ι y‖ = ‖y‖ := UniformSpace.Completion.norm_coe
    have hq3 : ‖(ι q) ^ 3‖ < 1 := by
      rw [← map_pow, hnorm]; exact norm_pow_lt_one_of_norm_lt_one hq (by norm_num)
    have hzx : ι q * (ι x) ^ 3 ≠ 0 :=
      mul_ne_zero ((map_ne_zero ι).mpr hq0) (pow_ne_zero 3 ((map_ne_zero ι).mpr hx))
    refine (summable_norm_jacobi_triple_product hq3 hzx).congr fun k ↦ ?_
    have hmap : (-1 : UniformSpace.Completion 𝕜) ^ k *
          (ι q ^ 3) ^ (k * (k - 1) / 2) * (ι q * ι x ^ 3) ^ k =
        ι ((-1 : 𝕜) ^ k * q ^ (k * (3 * k - 1) / 2) * x ^ (3 * k)) := by
      rw [map_mul, map_mul, map_zpow₀, map_neg, map_one, map_zpow₀, map_zpow₀, mul_zpow,
        ← zpow_natCast (ι x) 3, ← zpow_mul, Nat.cast_ofNat, ← zpow_natCast (ι q) 3, ← zpow_mul,
        Nat.cast_ofNat, ← three_mul_pred_div_two_add k, zpow_add₀ ((map_ne_zero ι).mpr hq0)]
      ring
    rw [hmap, hnorm]

/-- Absolute summability of the reflected bilateral quintuple-product branch
$\sum_{k \in \mathbb{Z}} (-1)^k q^{k(3k - 1)/2} x^{1 - 3k}$ for $\lVert q \rVert < 1$ and $x \ne 0$
over any normed field `𝕜`. -/
theorem summable_norm_quintuple_product_inv_branch {x q : 𝕜} (hq : ‖q‖ < 1) (hx : x ≠ 0) :
    Summable fun k : ℤ ↦ ‖(-1 : 𝕜) ^ k * q ^ (k * (3 * k - 1) / 2) * x ^ (1 - 3 * k)‖ := by
  refine ((summable_norm_quintuple_product_left hq (inv_ne_zero hx)).mul_left ‖x‖).congr fun k ↦ ?_
  rw [← norm_mul]; congr 1
  rw [inv_zpow, zpow_sub₀ hx, zpow_one, div_eq_mul_inv]; ring

/-- Absolute summability of the second trisected bilateral quintuple-product branch
$\sum_{k \in \mathbb{Z}} (-1)^k q^{k(3k + 1)/2} x^{3k + 1}$ for $\lVert q \rVert < 1$ and $x \ne 0$
over any normed field `𝕜`. -/
theorem summable_norm_quintuple_product_right {x q : 𝕜} (hq : ‖q‖ < 1) (hx : x ≠ 0) :
    Summable fun k : ℤ ↦ ‖(-1 : 𝕜) ^ k * q ^ (k * (3 * k + 1) / 2) * x ^ (3 * k + 1)‖ := by
  refine ((summable_norm_quintuple_product_inv_branch hq hx).comp_injective neg_injective).congr
    fun k ↦ ?_
  dsimp only [Function.comp_apply]
  rw [neg_one_zpow_neg, pentagonal_neg, show 1 - 3 * (-k) = 3 * k + 1 by omega]

/-- Absolute summability of the bilateral quintuple product series
$\sum_{k \in \mathbb{Z}} (-1)^k q^{k(3k - 1)/2} (x^{3k} + x^{1 - 3k})$ for $\lVert q \rVert < 1$ and
$x \ne 0$ over any normed field `𝕜`. -/
theorem summable_norm_quintuple_product {x q : 𝕜} (hq : ‖q‖ < 1) (hx : x ≠ 0) :
    Summable fun k : ℤ ↦
      ‖(-1 : 𝕜) ^ k * q ^ (k * (3 * k - 1) / 2) * (x ^ (3 * k) + x ^ (1 - 3 * k))‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_norm_quintuple_product_left hq hx).add
      (summable_norm_quintuple_product_inv_branch hq hx))
  rw [mul_add]; exact norm_add_le _ _

private lemma tsum_quintuple_right_eq_inv_branch (x q : 𝕜) :
    (∑' k : ℤ, (-1 : 𝕜) ^ k * q ^ (k * (3 * k + 1) / 2) * x ^ (3 * k + 1)) =
      ∑' k : ℤ, (-1 : 𝕜) ^ k * q ^ (k * (3 * k - 1) / 2) * x ^ (1 - 3 * k) := by
  rw [← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  rw [Equiv.neg_apply, neg_one_zpow_neg, pentagonal_pos_neg, show 3 * (-k) + 1 = 1 - 3 * k by omega]

end Summability

section Evaluation

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

private lemma tsum_cauchy_coeff_mod_three_zero {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (k : ℤ) :
    (∑' m : ℤ, (-1 : 𝕜) ^ m * q ^ ((3 * k - 2 * m) * (3 * k - 2 * m - 1) / 2 + m ^ 2)) =
      (-1 : 𝕜) ^ k * q ^ (k * (3 * k - 1) / 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_of_norm_lt_one hq two_ne_zero
  rw [← (Equiv.subLeft k).tsum_eq]
  have hterm : ∀ j : ℤ,
      (-1 : 𝕜) ^ (Equiv.subLeft k j) *
          q ^ ((3 * k - 2 * Equiv.subLeft k j) * (3 * k - 2 * Equiv.subLeft k j - 1) / 2 +
            (Equiv.subLeft k j) ^ 2) =
        ((-1 : 𝕜) ^ k * q ^ (k * (3 * k - 1) / 2)) *
          ((-1 : 𝕜) ^ j * (q ^ 2) ^ (j * (3 * j - 1) / 2)) := fun j ↦ by
    rw [Equiv.subLeft_apply, show 3 * k - 2 * (k - j) = k + 2 * j by omega,
      quintuple_exp_mod_three_zero, neg_one_zpow_sub, zpow_add₀ hq0,
      ← zpow_natCast q 2, ← zpow_mul, Nat.cast_ofNat]; ring
  simp_rw [hterm]; rw [tsum_mul_left, tsum_pentagonal_eq_qPochhammerInf hq2]

private lemma tsum_cauchy_coeff_mod_three_one {q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (k : ℤ) :
    (∑' m : ℤ, (-1 : 𝕜) ^ m *
        q ^ ((3 * k + 1 - 2 * m) * (3 * k + 1 - 2 * m - 1) / 2 + m ^ 2)) =
      (-1 : 𝕜) ^ k * q ^ (k * (3 * k + 1) / 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_of_norm_lt_one hq two_ne_zero
  rw [← (Equiv.addLeft k).tsum_eq]
  have hterm : ∀ j : ℤ,
      (-1 : 𝕜) ^ (Equiv.addLeft k j) *
          q ^ ((3 * k + 1 - 2 * Equiv.addLeft k j) *
            (3 * k + 1 - 2 * Equiv.addLeft k j - 1) / 2 + (Equiv.addLeft k j) ^ 2) =
        ((-1 : 𝕜) ^ k * q ^ (k * (3 * k + 1) / 2)) *
          ((-1 : 𝕜) ^ j * (q ^ 2) ^ (j * (3 * j - 1) / 2)) := fun j ↦ by
    change (-1 : 𝕜) ^ (k + j) *
        q ^ ((3 * k + 1 - 2 * (k + j)) * (3 * k + 1 - 2 * (k + j) - 1) / 2 + (k + j) ^ 2) = _
    rw [show 3 * k + 1 - 2 * (k + j) = k + 1 - 2 * j by omega,
      show k + 1 - 2 * j - 1 = k - 2 * j by omega, quintuple_exp_mod_three_one,
      neg_one_zpow_add, zpow_add₀ hq0, ← zpow_natCast q 2, ← zpow_mul, Nat.cast_ofNat]; ring
  simp_rw [hterm]; rw [tsum_mul_left, tsum_pentagonal_eq_qPochhammerInf hq2]

private lemma tsum_cauchy_coeff_mod_three_two {q : 𝕜} (k : ℤ)
    {f : ℤ → 𝕜} (hs : Summable f)
    (hf : ∀ m : ℤ, f m =
      (-1 : 𝕜) ^ m * q ^ ((3 * k + 2 - 2 * m) * (3 * k + 2 - 2 * m - 1) / 2 + m ^ 2)) :
    (∑' m : ℤ, f m) = 0 := by
  have hs' : Summable (f ∘ natSumEquivInt k) := (natSumEquivInt k).summable_iff.mpr hs
  have hsl : Summable fun r : ℕ ↦ f (natSumEquivInt k (Sum.inl r)) :=
    hs'.comp_injective Sum.inl_injective
  have hsr : Summable fun r : ℕ ↦ f (natSumEquivInt k (Sum.inr r)) :=
    hs'.comp_injective Sum.inr_injective
  rw [← (natSumEquivInt k).tsum_eq f, hsl.tsum_sum hsr, ← hsl.tsum_add hsr]
  refine (tsum_congr fun r ↦ ?_).trans tsum_zero
  dsimp only [natSumEquivInt, Equiv.coe_fn_mk]
  rw [hf (k - r), hf (k + 1 + r), quintuple_exp_mod_three_two_pair k r, ← add_mul,
    neg_one_zpow_pair_add_eq_zero k r, zero_mul]

/-- **Watson's quintuple product identity** (`tsum` form) over any complete normed field `𝕜`: for
$\lVert q \rVert < 1$ and $x \ne 0$,
$\sum_{k \in \mathbb{Z}} (-1)^k q^{k(3k - 1)/2} (x^{3k} + x^{1 - 3k}) = \mathcal{Q}(x; q)$. -/
theorem tsum_quintuple_product {x q : 𝕜} (hq : ‖q‖ < 1) (hx : x ≠ 0) :
    (∑' k : ℤ, (-1 : 𝕜) ^ k * q ^ (k * (3 * k - 1) / 2) *
        (x ^ (3 * k) + x ^ (1 - 3 * k))) =
      quintupleProduct x q := by
  by_cases hq0 : q = 0
  · subst hq0; rw [quintupleProduct_zero_right, tsum_eq_single (0 : ℤ)]
    · simp
    · intro k hk; rw [zero_zpow _ (pentagonal_pos_of_ne_zero hk).ne', mul_zero, zero_mul]
  · have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_of_norm_lt_one hq two_ne_zero
    have hqp2_ne : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
    let A : ℤ → 𝕜 := fun n ↦ q ^ (n * (n - 1) / 2) * x ^ n
    let B : ℤ → 𝕜 := fun m ↦ (-1 : 𝕜) ^ m * q ^ (m ^ 2) * x ^ (2 * m)
    have hB_term : ∀ m : ℤ,
        (-1 : 𝕜) ^ m * (q ^ 2) ^ (m * (m - 1) / 2) * (q * x ^ 2) ^ m = B m := fun m ↦ by
      dsimp only [B]
      rw [mul_zpow, ← zpow_natCast x 2, ← zpow_mul, Nat.cast_ofNat, ← zpow_natCast q 2, ← zpow_mul,
        Nat.cast_ofNat, ← two_mul_pred_div_two_add m, zpow_add₀ hq0]; ring
    have hA_norm : Summable fun n : ℤ ↦ ‖A n‖ := by
      refine (summable_norm_jacobi_triple_product hq (neg_ne_zero.mpr hx)).congr fun n ↦ ?_
      dsimp only [A]; rw [neg_eq_neg_one_mul x, mul_zpow]
      simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
    have hB_norm : Summable fun m : ℤ ↦ ‖B m‖ :=
      (summable_norm_jacobi_triple_product hq2 (mul_ne_zero hq0 (pow_ne_zero 2 hx))).congr
        fun m ↦ congrArg norm (hB_term m)
    have hB_sum : (∑' m : ℤ, B m) =
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (q * x ^ 2) (q ^ 2) *
          TauCeti.qPochhammerInf (q / x ^ 2) (q ^ 2) := by
      have hj := tsum_jacobi_triple_product hq2 (mul_ne_zero hq0 (pow_ne_zero 2 hx))
      rw [show q ^ 2 / (q * x ^ 2) = q / x ^ 2 by field_simp [hq0, hx]] at hj
      exact (tsum_congr fun m ↦ (hB_term m).symm).trans hj
    let P : ℤ × ℤ → 𝕜 := fun p ↦ A p.1 * B p.2
    have hPs_sum : Summable (P ∘ cauchyShiftEquiv) :=
      cauchyShiftEquiv.summable_iff.mpr (summable_mul_of_summable_norm hA_norm hB_norm)
    let F : ℤ → 𝕜 := fun N ↦ ∑' m : ℤ, P (cauchyShiftEquiv (N, m))
    have hF_sum : Summable F := hPs_sum.prod
    have hprod_eq : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * quintupleProduct x q = ∑' N : ℤ, F N :=
      calc TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * quintupleProduct x q
          = (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-x) q *
              TauCeti.qPochhammerInf (-q / x) q) *
            (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) * TauCeti.qPochhammerInf (q * x ^ 2) (q ^ 2) *
              TauCeti.qPochhammerInf (q / x ^ 2) (q ^ 2)) := by rw [quintupleProduct_def]; ring
        _ = (∑' n : ℤ, A n) * (∑' m : ℤ, B m) := by
            rw [tsum_jacobi_triple_product_pos hq hx, hB_sum]
        _ = ∑' p : ℤ × ℤ, P p := tsum_mul_tsum_of_summable_norm hA_norm hB_norm
        _ = ∑' p : ℤ × ℤ, P (cauchyShiftEquiv p) := (cauchyShiftEquiv.tsum_eq P).symm
        _ = ∑' N : ℤ, F N := hPs_sum.tsum_prod
    have hF_term : ∀ (N m : ℤ),
        P (cauchyShiftEquiv (N, m)) =
          x ^ N * ((-1 : 𝕜) ^ m * q ^ ((N - 2 * m) * (N - 2 * m - 1) / 2 + m ^ 2)) := fun N m ↦ by
      dsimp only [P, A, B, cauchyShiftEquiv, Equiv.coe_fn_mk]
      have hxN : x ^ (N - 2 * m) * x ^ (2 * m) = x ^ N := by rw [← zpow_add₀ hx, sub_add_cancel]
      have hqm : q ^ ((N - 2 * m) * (N - 2 * m - 1) / 2) * q ^ (m ^ 2) =
          q ^ ((N - 2 * m) * (N - 2 * m - 1) / 2 + m ^ 2) := (zpow_add₀ hq0 _ _).symm
      calc q ^ ((N - 2 * m) * (N - 2 * m - 1) / 2) * x ^ (N - 2 * m) *
            ((-1 : 𝕜) ^ m * q ^ (m ^ 2) * x ^ (2 * m))
          = (x ^ (N - 2 * m) * x ^ (2 * m)) *
              ((-1 : 𝕜) ^ m * (q ^ ((N - 2 * m) * (N - 2 * m - 1) / 2) * q ^ (m ^ 2))) := by ring
        _ = x ^ N * ((-1 : 𝕜) ^ m * q ^ ((N - 2 * m) * (N - 2 * m - 1) / 2 + m ^ 2)) := by
              rw [hxN, hqm]
    have hF0 : ∀ k : ℤ, F (k * 3) =
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
          ((-1 : 𝕜) ^ k * q ^ (k * (3 * k - 1) / 2) * x ^ (3 * k)) := fun k ↦ by
      dsimp only [F]; simp_rw [show k * 3 = 3 * k by omega, hF_term (3 * k)]
      rw [tsum_mul_left, tsum_cauchy_coeff_mod_three_zero hq hq0 k]; ring
    have hF1 : ∀ k : ℤ, F (k * 3 + 1) =
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
          ((-1 : 𝕜) ^ k * q ^ (k * (3 * k + 1) / 2) * x ^ (3 * k + 1)) := fun k ↦ by
      dsimp only [F]; simp_rw [show k * 3 + 1 = 3 * k + 1 by omega, hF_term (3 * k + 1)]
      rw [tsum_mul_left, tsum_cauchy_coeff_mod_three_one hq hq0 k]; ring
    have hF2 : ∀ k : ℤ, F (k * 3 + 2) = 0 := fun k ↦ by
      have hc_sum : Summable fun m : ℤ ↦
          (-1 : 𝕜) ^ m * q ^ ((3 * k + 2 - 2 * m) * (3 * k + 2 - 2 * m - 1) / 2 + m ^ 2) :=
        ((hPs_sum.prod_factor (3 * k + 2)).mul_left (x ^ (3 * k + 2))⁻¹).congr fun m ↦ by
          dsimp only [Function.comp_apply]
          rw [hF_term, inv_mul_cancel_left₀ (zpow_ne_zero _ hx)]
      dsimp only [F]; simp_rw [show k * 3 + 2 = 3 * k + 2 by omega, hF_term (3 * k + 2)]
      rw [tsum_mul_left, tsum_cauchy_coeff_mod_three_two k hc_sum (fun _ ↦ rfl), mul_zero]
    rw [hF_sum.tsum_int_eq_sum_fin_tsum 3, Fin.sum_univ_three] at hprod_eq
    simp only [Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_one, Nat.cast_one, Fin.val_two,
      Nat.cast_ofNat] at hprod_eq
    rw [tsum_congr hF0, tsum_congr hF1, tsum_congr hF2, tsum_zero, add_zero, tsum_mul_left,
      tsum_mul_left, tsum_quintuple_right_eq_inv_branch, ← mul_add,
      ← (summable_norm_quintuple_product_left hq hx).of_norm.tsum_add
        (summable_norm_quintuple_product_inv_branch hq hx).of_norm,
      tsum_congr fun k ↦ (mul_add _ _ _).symm] at hprod_eq
    exact mul_left_cancel₀ hqp2_ne hprod_eq.symm

/-- **Watson's quintuple product identity** (`HasSum` form) over any complete normed field `𝕜`: for
$\lVert q \rVert < 1$ and $x \ne 0$,
$\sum_{k \in \mathbb{Z}} (-1)^k q^{k(3k - 1)/2} (x^{3k} + x^{1 - 3k}) = \mathcal{Q}(x; q)$. -/
theorem hasSum_quintuple_product {x q : 𝕜} (hq : ‖q‖ < 1) (hx : x ≠ 0) :
    HasSum (fun k : ℤ ↦ (-1 : 𝕜) ^ k * q ^ (k * (3 * k - 1) / 2) *
        (x ^ (3 * k) + x ^ (1 - 3 * k)))
      (quintupleProduct x q) :=
  tsum_quintuple_product hq hx ▸ (summable_norm_quintuple_product hq hx).of_norm.hasSum

/-- Split bilateral `tsum` form of Watson's quintuple product identity over any complete normed
field `𝕜`: for $\lVert q \rVert < 1$ and $x \ne 0$,
$\sum_{k \in \mathbb{Z}} (-1)^k q^{k(3k - 1)/2} x^{3k} +
\sum_{k \in \mathbb{Z}} (-1)^k q^{k(3k + 1)/2} x^{3k + 1} = \mathcal{Q}(x; q)$. -/
theorem tsum_quintuple_product_add {x q : 𝕜} (hq : ‖q‖ < 1) (hx : x ≠ 0) :
    (∑' k : ℤ, (-1 : 𝕜) ^ k * q ^ (k * (3 * k - 1) / 2) * x ^ (3 * k)) +
        (∑' k : ℤ, (-1 : 𝕜) ^ k * q ^ (k * (3 * k + 1) / 2) * x ^ (3 * k + 1)) =
      quintupleProduct x q := by
  rw [tsum_quintuple_right_eq_inv_branch,
    ← (summable_norm_quintuple_product_left hq hx).of_norm.tsum_add
      (summable_norm_quintuple_product_inv_branch hq hx).of_norm,
    ← tsum_quintuple_product hq hx]
  exact tsum_congr fun k ↦ (mul_add _ _ _).symm

/-- Jacobi trisection of the quintuple product over any complete normed field `𝕜`: for
$\lVert q \rVert < 1$, $q \ne 0$, and $x \ne 0$,
$\mathcal{Q}(x; q) = (q^3; q^3)_\infty (q x^3; q^3)_\infty (q^2 / x^3; q^3)_\infty +
x (q^3; q^3)_\infty (q^2 x^3; q^3)_\infty (q / x^3; q^3)_\infty$. -/
theorem quintupleProduct_eq_jacobi_trisection {x q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hx : x ≠ 0) :
    quintupleProduct x q =
      TauCeti.qPochhammerInf (q ^ 3) (q ^ 3) * TauCeti.qPochhammerInf (q * x ^ 3) (q ^ 3) *
          TauCeti.qPochhammerInf (q ^ 2 / x ^ 3) (q ^ 3) +
        x * (TauCeti.qPochhammerInf (q ^ 3) (q ^ 3) *
          TauCeti.qPochhammerInf (q ^ 2 * x ^ 3) (q ^ 3) *
          TauCeti.qPochhammerInf (q / x ^ 3) (q ^ 3)) := by
  have hq3 : ‖q ^ 3‖ < 1 := norm_pow_lt_one_of_norm_lt_one hq (by norm_num)
  have hj1 := tsum_jacobi_triple_product hq3 (mul_ne_zero hq0 (pow_ne_zero 3 hx))
  have hj2 := tsum_jacobi_triple_product hq3 (mul_ne_zero (pow_ne_zero 2 hq0) (pow_ne_zero 3 hx))
  rw [show q ^ 3 / (q * x ^ 3) = q ^ 2 / x ^ 3 by field_simp [hq0, hx]] at hj1
  rw [show q ^ 3 / (q ^ 2 * x ^ 3) = q / x ^ 3 by field_simp [hq0, hx]] at hj2
  rw [← tsum_quintuple_product_add hq hx, ← hj1, ← hj2, ← tsum_mul_left]
  congr 1
  · refine tsum_congr fun k ↦ ?_
    rw [mul_zpow, ← zpow_natCast x 3, ← zpow_mul, Nat.cast_ofNat, ← zpow_natCast q 3, ← zpow_mul,
      Nat.cast_ofNat, ← three_mul_pred_div_two_add k, zpow_add₀ hq0]; ring
  · refine tsum_congr fun k ↦ ?_
    rw [mul_zpow, ← zpow_natCast x 3, ← zpow_mul, Nat.cast_ofNat, ← zpow_natCast q 3, ← zpow_mul,
      Nat.cast_ofNat, ← zpow_natCast q 2, ← zpow_mul, Nat.cast_ofNat,
      zpow_add₀ hx, zpow_one, ← three_mul_pred_div_two_add_two_mul k, zpow_add₀ hq0]; ring

end Evaluation

end QuintupleProductIdentity

/-! ### Concrete non-vacuity and vanishing witnesses -/

section Witnesses

/-- Concrete non-vacuity witness on $\mathbb{R}$ at $q = 1 / 2$ and $x = 1 / 4$, establishing both
the bilateral series evaluation to $\mathcal{Q}(1 / 4; 1 / 2)$ and nonvanishing
$\mathcal{Q}(1 / 4; 1 / 2) \ne 0$. -/
theorem tsum_quintuple_product_witness :
    (∑' k : ℤ, (-1 : ℝ) ^ k * (1 / 2 : ℝ) ^ (k * (3 * k - 1) / 2) *
        ((1 / 4 : ℝ) ^ (3 * k) + (1 / 4 : ℝ) ^ (1 - 3 * k))) =
      quintupleProduct (1 / 4 : ℝ) (1 / 2) ∧
      quintupleProduct (1 / 4 : ℝ) (1 / 2) ≠ 0 := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hq2 : ‖(1 / 2 : ℝ) ^ 2‖ < 1 := by norm_num
  refine ⟨tsum_quintuple_product hq (by norm_num), ?_⟩
  rw [quintupleProduct_def]
  have hf1 : TauCeti.qPochhammerInf (-(1 / 2 : ℝ) / (1 / 4)) (1 / 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero hq fun k hk ↦ by
      linarith [mul_nonpos_of_nonpos_of_nonneg (by norm_num : -(1 / 2 : ℝ) / (1 / 4) ≤ 0)
        (by positivity : 0 ≤ (1 / 2 : ℝ) ^ k)]
  have hf4 : TauCeti.qPochhammerInf ((1 / 2 : ℝ) / (1 / 4) ^ 2) ((1 / 2) ^ 2) ≠ 0 := by
    rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 ((1 / 2 : ℝ) / (1 / 4) ^ 2) 2]
    refine mul_ne_zero ?_ (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by norm_num))
    rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_one]; norm_num
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hf1
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)))
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)) hf4)
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by norm_num))

/-- Concrete vanishing witness $\mathcal{Q}(-1; 1 / 2) = 0$ on $\mathbb{R}$. -/
theorem quintupleProduct_neg_one_one_half : quintupleProduct (-1 : ℝ) (1 / 2) = 0 :=
  quintupleProduct_neg_one_left (1 / 2 : ℝ)

end Witnesses

end QCalculus
