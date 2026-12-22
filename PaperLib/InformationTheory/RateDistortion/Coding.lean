module

public import PaperLib.InformationTheory.RateDistortion.SideInfoConverse
public import PaperLib.InformationTheory.ChannelCapacity.CodingTheorem

import PaperLib.InformationTheory.RateDistortion.ChannelSimplex
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Multi-Distortion Side-Information Rate-Distortion Direct Coding Theorem

Information-density and distortion-typical random coding for lossy source coding with side
information unknown to both the encoder and the decoder, proving the direct coding theorem
matching `PaperLib.InformationTheory.RateDistortion.SideInfoConverse`.

## Main declarations

- `InformationTheory.sideInfoDistVariance`, `InformationTheory.sideInfoDistVariance_nonneg`,
  `InformationTheory.sideInfo_chebyshev_distortion_bound`.
- `InformationTheory.rdThresholdSet`, `InformationTheory.rdThresholdSet_compl_prob_le_chebyshev`.
- `InformationTheory.sideInfoRD_direct`, `InformationTheory.sideInfoRD_operational_iff`.

## References

* Jiakun Liu, H. Vincent Poor, Iickho Song, Wenyi Zhang, *A Rate-Distortion Analysis for
  Composite Sources Under Subsource-Dependent Fidelity Criteria*, arXiv:2405.11818 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Set

namespace InformationTheory

section TypicalityAndRandomCoding

variable {S X Xhat Λ : Type*}

/-- Single-letter variance of `d(S, X, \hat{X})` under `sideInfoJointPMF pSX W`. -/
def sideInfoDistVariance [Fintype S] [Fintype X] [Fintype Xhat]
    (pSX : PMF (S × X)) (W : DiscreteChannel X Xhat) (d : S → X → Xhat → ℝ) : ℝ :=
  ∑ z : S × X × Xhat, (sideInfoJointPMF pSX W z).toReal *
    (d z.1 z.2.1 z.2.2 - sideInfoDistortion pSX W d) ^ 2

/-- Definitional unfolding of `sideInfoDistVariance`. -/
lemma sideInfoDistVariance_def [Fintype S] [Fintype X] [Fintype Xhat]
    (pSX : PMF (S × X)) (W : DiscreteChannel X Xhat) (d : S → X → Xhat → ℝ) :
    sideInfoDistVariance pSX W d =
      ∑ z : S × X × Xhat, (sideInfoJointPMF pSX W z).toReal *
        (d z.1 z.2.1 z.2.2 - sideInfoDistortion pSX W d) ^ 2 := by rfl

/-- Nonnegativity of `sideInfoDistVariance`. -/
theorem sideInfoDistVariance_nonneg [Fintype S] [Fintype X] [Fintype Xhat]
    (pSX : PMF (S × X)) (W : DiscreteChannel X Xhat) (d : S → X → Xhat → ℝ) :
    0 ≤ sideInfoDistVariance pSX W d :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- Upper-tail likelihood-ratio typical set
`{(x, \hat{x}) | W^n(\hat{x} | x) ≤ 2^τ (p W)^⊗n(\hat{x})}`. -/
def rdThresholdSet (n : ℕ) (p : PMF X) (W : DiscreteChannel X Xhat) (τ : ℝ) :
    Set ((Fin n → X) × (Fin n → Xhat)) :=
  {z | (dmcExtend n W z.1 z.2).toReal ≤
    (2 : ℝ) ^ τ * (PMF.pi (fun _ : Fin n ↦ channelOutputPMF p W) z.2).toReal}

/-- Definitional unfolding of `rdThresholdSet`. -/
lemma rdThresholdSet_def (n : ℕ) (p : PMF X) (W : DiscreteChannel X Xhat) (τ : ℝ) :
    rdThresholdSet n p W τ =
      {z | (dmcExtend n W z.1 z.2).toReal ≤
        (2 : ℝ) ^ τ * (PMF.pi (fun _ : Fin n ↦ channelOutputPMF p W) z.2).toReal} := by rfl

/-- Membership characterization for `rdThresholdSet`. -/
@[simp, grind =]
theorem mem_rdThresholdSet_iff {n : ℕ} {p : PMF X} {W : DiscreteChannel X Xhat}
    {τ : ℝ} {z : (Fin n → X) × (Fin n → Xhat)} :
    z ∈ rdThresholdSet n p W τ ↔
      (dmcExtend n W z.1 z.2).toReal ≤
        (2 : ℝ) ^ τ * (PMF.pi (fun _ : Fin n ↦ channelOutputPMF p W) z.2).toReal := by rfl

private lemma piSplit_toReal {ι α : Type*} [Fintype ι] [DecidableEq ι] (μ : PMF α) (i : ι)
    (a : α) (rest : {k // k ≠ i} → α) :
    (PMF.pi (fun _ : ι ↦ μ) ((Equiv.piSplitAt i (fun _ ↦ α)).symm (a, rest))).toReal =
      (μ a).toReal * (PMF.pi (fun _ : {k // k ≠ i} ↦ μ) rest).toReal := by
  let eqv := (Equiv.piSplitAt i (fun _ ↦ α)).symm
  rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi : eqv (a, rest) i = a := by simp [eqv]
  rw [hi]
  congr 1
  rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
  let esub : ↥(Finset.univ.erase i) ≃ {k : ι // k ≠ i} :=
    { toFun := fun k ↦ ⟨k.val, (Finset.mem_erase.mp k.property).1⟩
      invFun := fun k ↦ ⟨k.val, Finset.mem_erase.mpr ⟨k.property, Finset.mem_univ _⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← esub.symm.prod_comp]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hk : eqv (a, rest) k.val = rest k := by simp [eqv, k.property]
  change (μ (eqv (a, rest) k.val)).toReal = (μ (rest k)).toReal
  rw [hk]

private lemma sum_pi_eval_mul {α : Type*} [Fintype α] (n : ℕ) (μ : PMF α) (g : α → ℝ)
    (i : Fin n) :
    (∑ w : Fin n → α, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * g (w i)) =
      ∑ a : α, (μ a).toReal * g a := by
  let eqv := (Equiv.piSplitAt i (fun _ : Fin n ↦ α)).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (a : α) (rest : {k : Fin n // k ≠ i} → α),
      (PMF.pi (fun _ : Fin n ↦ μ) (eqv (a, rest))).toReal * g (eqv (a, rest) i) =
        ((μ a).toReal * g a) * (PMF.pi (fun _ : {k // k ≠ i} ↦ μ) rest).toReal := fun a rest ↦ by
    have hi : eqv (a, rest) i = a := by simp [eqv]
    rw [hi, piSplit_toReal μ i a rest]
    ring
  simp_rw [hterm, ← Finset.mul_sum, (PMF.pi (fun _ : {k : Fin n // k ≠ i} ↦ μ)).sum_toReal_eq_one,
    mul_one]

private lemma sum_pi_pair_mul {α : Type*} [Fintype α] {M : ℕ} (μ : PMF α) {m m' : Fin M}
    (hne : m' ≠ m) (G : α → α → ℝ) :
    (∑ c : Fin M → α, (PMF.pi (fun _ : Fin M ↦ μ) c).toReal * G (c m) (c m')) =
      ∑ a : α, ∑ b : α, (μ a).toReal * (μ b).toReal * G a b := by
  let eqv1 := (Equiv.piSplitAt m (fun _ : Fin M ↦ α)).symm
  let j₀ : {j : Fin M // j ≠ m} := ⟨m', hne⟩
  rw [← eqv1.sum_comp, Fintype.sum_prod_type]
  have hs1 : ∀ (a : α) (rest : {j : Fin M // j ≠ m} → α),
      (PMF.pi (fun _ : Fin M ↦ μ) (eqv1 (a, rest))).toReal * G (eqv1 (a, rest) m)
          (eqv1 (a, rest) m') =
        (μ a).toReal * ((PMF.pi (fun _ : {j // j ≠ m} ↦ μ) rest).toReal * G a (rest j₀)) :=
    fun a rest ↦ by
      have h1 : eqv1 (a, rest) m = a := by simp [eqv1]
      have h2 : eqv1 (a, rest) m' = rest j₀ := by simp [eqv1, j₀, hne]
      rw [h1, h2, piSplit_toReal μ m a rest]
      ring
  simp_rw [hs1, ← Finset.mul_sum]
  let eqv2 := (Equiv.piSplitAt j₀ (fun _ : {j : Fin M // j ≠ m} ↦ α)).symm
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h2 : (∑ rest : {j : Fin M // j ≠ m} → α,
      (PMF.pi (fun _ : {j // j ≠ m} ↦ μ) rest).toReal * G a (rest j₀)) =
      ∑ b : α, (μ b).toReal * G a b := by
    rw [← eqv2.sum_comp, Fintype.sum_prod_type]
    have hs2 : ∀ (b : α) (rest2 : {k // k ≠ j₀} → α),
        (PMF.pi (fun _ : {j // j ≠ m} ↦ μ) (eqv2 (b, rest2))).toReal * G a (eqv2 (b, rest2) j₀) =
          ((μ b).toReal * G a b) * (PMF.pi (fun _ : {k // k ≠ j₀} ↦ μ) rest2).toReal :=
      fun b rest2 ↦ by
        have hj0 : eqv2 (b, rest2) j₀ = b := by simp [eqv2]
        rw [hj0, piSplit_toReal μ j₀ b rest2]
        ring
    simp_rw [hs2, ← Finset.mul_sum, (PMF.pi (fun _ : {k // k ≠ j₀} ↦ μ)).sum_toReal_eq_one,
      mul_one]
  rw [h2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

private lemma sum_pi_centered_sq {α : Type*} [Fintype α] (n : ℕ) (μ : PMF α) {g : α → ℝ}
    (hmean : ∑ a : α, (μ a).toReal * g a = 0) :
    (∑ w : Fin n → α, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (∑ i : Fin n, g (w i)) ^ 2) =
      (n : ℝ) * ∑ a : α, (μ a).toReal * (g a) ^ 2 := by
  have hexp : ∀ w : Fin n → α, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (∑ i : Fin n, g (w i)) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (g (w i) * g (w j)) :=
    fun w ↦ by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have houter : ∀ i : Fin n,
      (∑ w : Fin n → α, ∑ j : Fin n,
        (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (g (w i) * g (w j))) =
        ∑ a : α, (μ a).toReal * (g a) ^ 2 := fun i ↦ by
    rw [Finset.sum_comm]
    have hpair : ∀ j : Fin n,
        (∑ w : Fin n → α, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (g (w i) * g (w j))) =
          if j = i then ∑ a : α, (μ a).toReal * (g a) ^ 2 else 0 := fun j ↦ by
      by_cases hji : j = i
      · subst hji
        simp only [↓reduceIte, ← sq]
        exact sum_pi_eval_mul n μ (fun a ↦ (g a) ^ 2) j
      · simp only [hji, ↓reduceIte]
        rw [sum_pi_pair_mul μ hji (fun a b ↦ g a * g b)]
        have hfac : ∀ a : α, (∑ b : α, (μ a).toReal * (μ b).toReal * (g a * g b)) =
            ((μ a).toReal * g a) * ∑ b : α, (μ b).toReal * g b := fun a ↦ by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ ↦ by ring
        simp_rw [hfac, ← Finset.sum_mul, hmean, zero_mul]
    simp_rw [hpair]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [houter]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Chebyshev tail bound on empirical side-information distortion**: for `1 ≤ n`, `0 < ε`,
and `sideInfoDistortion pSX W d ≤ D_val`, the probability under `(sideInfoJointPMF pSX W)^⊗n`
that the empirical distortion exceeds `D_val + ε` is at most
`sideInfoDistVariance pSX W d / (n * ε^2)`. -/
theorem sideInfo_chebyshev_distortion_bound [Fintype S] [Fintype X] [Fintype Xhat]
    {n : ℕ} (hn : 1 ≤ n) (pSX : PMF (S × X)) (W : DiscreteChannel X Xhat)
    (d : S → X → Xhat → ℝ) {D_val ε : ℝ} (hD : sideInfoDistortion pSX W d ≤ D_val)
    (hε : 0 < ε) :
    (∑ w : Fin n → S × X × Xhat,
      if ¬ ((1 / (n : ℝ)) * ∑ i : Fin n, d (w i).1 (w i).2.1 (w i).2.2 ≤ D_val + ε)
      then (PMF.pi (fun _ : Fin n ↦ sideInfoJointPMF pSX W) w).toReal else 0) ≤
      sideInfoDistVariance pSX W d / ((n : ℝ) * ε ^ 2) := by
  let J₁ := sideInfoJointPMF pSX W
  let Jₙ := PMF.pi (fun _ : Fin n ↦ J₁)
  let μ := sideInfoDistortion pSX W d
  let g : S × X × Xhat → ℝ := fun z ↦ d z.1 z.2.1 z.2.2 - μ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hμ_eq : ∑ z : S × X × Xhat, (J₁ z).toReal * d z.1 z.2.1 z.2.2 = μ := by
    dsimp only [J₁, μ]
    rw [sideInfoDistortion_def, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun xhat _ ↦ ?_
    rw [sideInfoJointPMF_apply, ENNReal.toReal_mul]
  have hg_mean : ∑ z : S × X × Xhat, (J₁ z).toReal * g z = 0 := by
    dsimp only [g]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ_eq, J₁.sum_toReal_eq_one,
      one_mul, sub_self]
  have hvar : (∑ w : Fin n → S × X × Xhat,
      (Jₙ w).toReal * (∑ i : Fin n, g (w i)) ^ 2) =
      (n : ℝ) * sideInfoDistVariance pSX W d := by
    simpa [Jₙ, sideInfoDistVariance_def, J₁, g, μ] using sum_pi_centered_sq n J₁ hg_mean
  have hpt : ∀ w : Fin n → S × X × Xhat,
      (if ¬ ((1 / (n : ℝ)) * ∑ i : Fin n, d (w i).1 (w i).2.1 (w i).2.2 ≤ D_val + ε)
        then (Jₙ w).toReal else 0) * ((n : ℝ) * ε) ^ 2 ≤
        (Jₙ w).toReal * (∑ i : Fin n, g (w i)) ^ 2 := fun w ↦ by
    by_cases hfail : ¬ ((1 / (n : ℝ)) * ∑ i : Fin n, d (w i).1 (w i).2.1 (w i).2.2 ≤ D_val + ε)
    · simp only [hfail, not_false_eq_true, ↓reduceIte]
      have hfail' : D_val + ε < (1 / (n : ℝ)) * ∑ i : Fin n, d (w i).1 (w i).2.1 (w i).2.2 :=
        not_le.mp hfail
      have hsum_gt : (n : ℝ) * (D_val + ε) < ∑ i : Fin n, d (w i).1 (w i).2.1 (w i).2.2 := by
        rwa [one_div, inv_mul_eq_div, lt_div_iff₀ hn_pos, mul_comm] at hfail'
      have hdiff : (n : ℝ) * ε ≤ ∑ i : Fin n, g (w i) := by
        dsimp only [g]
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        nlinarith
      have hsq : ((n : ℝ) * ε) ^ 2 ≤ (∑ i : Fin n, g (w i)) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_pos (mul_pos hn_pos hε),
          abs_of_pos (lt_of_lt_of_le (mul_pos hn_pos hε) hdiff)]; exact hdiff)
      exact mul_le_mul_of_nonneg_left hsq ENNReal.toReal_nonneg
    · simp only [hfail, ↓reduceIte, zero_mul]
      exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hsum := (Finset.sum_le_sum fun w _ ↦ hpt w).trans_eq hvar
  rw [← Finset.sum_mul] at hsum
  rw [le_div_iff₀ (mul_pos hn_pos (sq_pos_of_pos hε))]
  nlinarith

private lemma pos_of_prod_pos_fin {n : ℕ} {u : Fin n → ℝ} (hu : ∀ j, 0 ≤ u j)
    (hprod : 0 < ∏ j : Fin n, u j) (i : Fin n) : 0 < u i :=
  lt_of_le_of_ne (hu i) (Ne.symm fun h0 ↦ hprod.ne' (Finset.prod_eq_zero (Finset.mem_univ i) h0))

/-- **Chebyshev upper-tail bound on `rdThresholdSet`**: for `1 ≤ n` and `0 < δ`, the probability
under `channelJointPMF (p^⊗n) (dmcExtend n W)` that `W^n(\hat{x} | x) > 2^{n(I(p, W) + δ)}
(p W)^⊗n(\hat{x})` is at most `channelInfoVariance p W / (n * δ^2)`. -/
theorem rdThresholdSet_compl_prob_le_chebyshev [Fintype X] [Fintype Xhat] {n : ℕ} (hn : 1 ≤ n)
    (p : PMF X) (W : DiscreteChannel X Xhat) {δ : ℝ} (hδ : 0 < δ) :
    (∑ z : (Fin n → X) × (Fin n → Xhat),
      (rdThresholdSet n p W ((n : ℝ) * (channelMutualInfo p W + δ)))ᶜ.indicator
        (fun z ↦ (channelJointPMF (PMF.pi fun _ : Fin n ↦ p) (dmcExtend n W) z).toReal) z) ≤
      channelInfoVariance p W / ((n : ℝ) * δ ^ 2) := by
  set τ : ℝ := (n : ℝ) * (channelMutualInfo p W + δ)
  set J : PMF ((Fin n → X) × (Fin n → Xhat)) :=
    channelJointPMF (PMF.pi fun _ : Fin n ↦ p) (dmcExtend n W)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnδ_pos : 0 < (n : ℝ) * δ := mul_pos hn_pos hδ
  have hpoint : ∀ z : (Fin n → X) × (Fin n → Xhat),
      (rdThresholdSet n p W τ)ᶜ.indicator (fun z ↦ (J z).toReal) z * ((n : ℝ) * δ) ^ 2 ≤
        (J z).toReal * (blockInfoDensity n p W z.1 z.2 - (n : ℝ) * channelMutualInfo p W) ^ 2 :=
    fun ⟨x, y⟩ ↦ by
      by_cases hmem : (x, y) ∈ (rdThresholdSet n p W τ)ᶜ
      · rw [Set.indicator_of_mem hmem]
        rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := J (x, y))) with hJ0 | hJ_pos
        · simp [← hJ0]
        · have hprod : 0 < (∏ j : Fin n, (p (x j)).toReal) *
              (∏ j : Fin n, (W (x j) (y j)).toReal) := by
            simpa [J, channelJointPMF_apply, PMF.pi_apply, dmcExtend_apply,
              ENNReal.toReal_mul, ENNReal.toReal_prod] using hJ_pos
          have hp_pos := pos_of_prod_pos_fin (fun _ ↦ ENNReal.toReal_nonneg)
            (pos_of_mul_pos_left hprod (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg))
          have hw_pos := pos_of_prod_pos_fin (fun _ ↦ ENNReal.toReal_nonneg)
            (pos_of_mul_pos_right hprod (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg))
          have hq_pos : ∀ i : Fin n, 0 < (channelOutputPMF p W (y i)).toReal := fun i ↦ by
            rw [toReal_channelOutputPMF_apply]
            exact lt_of_lt_of_le (mul_pos (hp_pos i) (hw_pos i))
              (Finset.single_le_sum (f := fun x' : X ↦ (p x').toReal * (W x' (y i)).toReal)
                (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
                (Finset.mem_univ (x i)))
          have hqn_pos : 0 < (PMF.pi (fun _ : Fin n ↦ channelOutputPMF p W) y).toReal := by
            rw [PMF.pi_apply, ENNReal.toReal_prod]
            exact Finset.prod_pos fun i _ ↦ hq_pos i
          have hwn_pos : 0 < (dmcExtend n W x y).toReal := by
            rw [dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod]
            exact Finset.prod_pos fun i _ ↦ hw_pos i
          have hratio_gt : (2 : ℝ) ^ τ <
              (dmcExtend n W x y).toReal /
                (PMF.pi (fun _ : Fin n ↦ channelOutputPMF p W) y).toReal :=
            (lt_div_iff₀ hqn_pos).mpr (by simpa [mem_rdThresholdSet_iff] using hmem)
          have hbid_eq : blockInfoDensity n p W x y =
              Real.logb 2 ((dmcExtend n W x y).toReal /
                (PMF.pi (fun _ : Fin n ↦ channelOutputPMF p W) y).toReal) := by
            rw [dmcExtend_apply, PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod,
              ENNReal.toReal_prod, ← Finset.prod_div_distrib, Real.logb,
              Real.log_prod fun i _ ↦ (div_pos (hw_pos i) (hq_pos i)).ne', Finset.sum_div,
              blockInfoDensity_def]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [channelInfoDensity_def, Real.logb]
          have hbid_gt : τ < blockInfoDensity n p W x y := by
            rw [hbid_eq, Real.logb]
            have hlog := Real.log_lt_log (Real.rpow_pos_of_pos (by norm_num) τ) hratio_gt
            rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
            exact (lt_div_iff₀ hlog2).mpr (by linarith)
          have hdiff : (n : ℝ) * δ ≤
              blockInfoDensity n p W x y - (n : ℝ) * channelMutualInfo p W := by
            dsimp [τ] at hbid_gt
            linarith
          exact mul_le_mul_of_nonneg_left (by nlinarith [mul_self_le_mul_self hnδ_pos.le hdiff])
            hJ_pos.le
      · rw [Set.indicator_of_notMem hmem, zero_mul]
        exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hsum := (Finset.sum_le_sum fun z _ ↦ hpoint z).trans_eq
    (sum_channelJointPMF_pi_mul_blockInfoDensity_sub_sq n p W)
  rw [← Finset.sum_mul] at hsum
  rw [le_div_iff₀ (mul_pos hn_pos (sq_pos_of_pos hδ))]
  nlinarith

private lemma one_sub_mul_pow_le {α y : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (M : ℕ) :
    (1 - α * y) ^ M ≤ (1 - y) + (1 - α) ^ M := by
  have hstrong : ∀ k : ℕ, (1 - α * y) ^ k ≤ 1 - y + y * (1 - α) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : 0 ≤ 1 - α * y := by nlinarith
      have h2 : (1 - α) ^ k ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hα1) (sub_le_self 1 hα0)
      have hdiff : 0 ≤ α * y * (1 - y) * (1 - (1 - α) ^ k) :=
        mul_nonneg (mul_nonneg (mul_nonneg hα0 hy0) (sub_nonneg.mpr hy1)) (sub_nonneg.mpr h2)
      calc (1 - α * y) ^ (k + 1)
          = (1 - α * y) ^ k * (1 - α * y) := pow_succ _ k
        _ ≤ (1 - y + y * (1 - α) ^ k) * (1 - α * y) := mul_le_mul_of_nonneg_right ih h1
        _ ≤ 1 - y + y * (1 - α) ^ (k + 1) := by
          have hid : (1 - y + y * (1 - α) ^ (k + 1)) -
              (1 - y + y * (1 - α) ^ k) * (1 - α * y) =
              α * y * (1 - y) * (1 - (1 - α) ^ k) := by
            rw [pow_succ]
            ring
          linarith
  have hpow_nn : 0 ≤ (1 - α) ^ M := pow_nonneg (sub_nonneg.mpr hα1) M
  calc (1 - α * y) ^ M
      ≤ 1 - y + y * (1 - α) ^ M := hstrong M
    _ ≤ 1 - y + 1 * (1 - α) ^ M := add_le_add_right (mul_le_mul_of_nonneg_right hy1 hpow_nn) (1 - y)
    _ = (1 - y) + (1 - α) ^ M := by ring

private lemma exists_le_of_pmf_expectation_le {α : Type*} [Fintype α] (μ : PMF α) {f : α → ℝ}
    {B : ℝ} (hle : ∑ a : α, (μ a).toReal * f a ≤ B) : ∃ a : α, f a ≤ B := by
  by_contra hall
  push Not at hall
  obtain ⟨a₀, ha₀⟩ := μ.support_nonempty
  have ha₀_pos : 0 < (μ a₀).toReal :=
    ENNReal.toReal_pos ((μ.mem_support_iff a₀).mp ha₀) (μ.apply_ne_top a₀)
  have hstrict : ∑ a : α, (μ a).toReal * B < ∑ a : α, (μ a).toReal * f a :=
    Finset.sum_lt_sum (fun a _ ↦ mul_le_mul_of_nonneg_left (hall a).le ENNReal.toReal_nonneg)
      ⟨a₀, Finset.mem_univ a₀, mul_lt_mul_of_pos_left (hall a₀) ha₀_pos⟩
  rw [← Finset.sum_mul, μ.sum_toReal_eq_one, one_mul] at hstrict
  linarith

private def sxEquiv (n : ℕ) (S X : Type*) : (Fin n → S) × (Fin n → X) ≃ (Fin n → S × X) where
  toFun := fun p i ↦ (p.1 i, p.2 i)
  invFun := fun z ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2)
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun _ ↦ rfl

private def bundleEquiv (n : ℕ) (S X Xhat : Type*) :
    (Fin n → S) × (Fin n → X) × (Fin n → Xhat) ≃ (Fin n → S × X × Xhat) where
  toFun := fun p i ↦ (p.1 i, p.2.1 i, p.2.2 i)
  invFun := fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2.1, fun i ↦ (w i).2.2)
  left_inv := fun ⟨_, _, _⟩ ↦ rfl
  right_inv := fun _ ↦ rfl

private lemma sideInfoJointPMF_pi_apply (n : ℕ) (pSX : PMF (S × X))
    (W : DiscreteChannel X Xhat) (s : Fin n → S) (x : Fin n → X) (xhat : Fin n → Xhat) :
    (PMF.pi (fun _ : Fin n ↦ sideInfoJointPMF pSX W)
      (bundleEquiv n S X Xhat (s, x, xhat))).toReal =
      (PMF.pi (fun _ : Fin n ↦ pSX) (fun i ↦ (s i, x i))).toReal *
        (dmcExtend n W x xhat).toReal := by
  rw [PMF.pi_apply, PMF.pi_apply, dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod,
    ENNReal.toReal_prod, ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change (sideInfoJointPMF pSX W (s i, x i, xhat i)).toReal = _
  rw [sideInfoJointPMF_apply, ENNReal.toReal_mul]

private lemma sum_pi_pSX_eq_pi_snd [Fintype S] [Finite X] (n : ℕ) (pSX : PMF (S × X))
    (x : Fin n → X) :
    (∑ s : Fin n → S, (PMF.pi (fun _ : Fin n ↦ pSX) (fun i ↦ (s i, x i))).toReal) =
      (PMF.pi (fun _ : Fin n ↦ pSX.map Prod.snd) x).toReal := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  have hprod : ∀ s : Fin n → S,
      (PMF.pi (fun _ : Fin n ↦ pSX) (fun i ↦ (s i, x i))).toReal =
        ∏ i : Fin n, (pSX (s i, x i)).toReal := fun s ↦ by
    rw [PMF.pi_apply, ENNReal.toReal_prod]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (f := fun (i : Fin n) (s_i : S) ↦ (pSX (s_i, x i)).toReal),
    PMF.pi_apply, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [PMF.map_apply, tsum_fintype]
  have hsum :
      (∑ a : S × X, if x i = a.2 then pSX a else (0 : ℝ≥0∞)) = ∑ s_i : S, pSX (s_i, x i) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s_i _ ↦ ?_
    rw [Finset.sum_eq_single (x i)]
    · exact ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)
    · intro x' _ hx'
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (hx'.symm h)
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  rw [hsum, ENNReal.toReal_sum (fun _ _ ↦ pSX.apply_ne_top _)]

private lemma one_step_random_coding [Fintype S] [Fintype X] [Fintype Xhat] [Fintype Λ]
    [DecidableEq Xhat]
    {n : ℕ} (hn : 1 ≤ n) (pSX : PMF (S × X)) (W : DiscreteChannel X Xhat)
    (d : Λ → S → X → Xhat → ℝ) (D : Λ → ℝ) (hWd : ∀ l : Λ, sideInfoDistortion pSX W (d l) ≤ D l)
    {R₀ R' : ℝ} (hR₀_lt : channelMutualInfo (pSX.map Prod.snd) W < R₀) (hR₀_pos : 0 < R₀)
    (hR'_pos : 0 < R') :
    let M : ℕ := Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R'))
    let εₙ : ℝ := 1 / Real.sqrt (Real.sqrt (n : ℝ))
    let ηₙ : ℝ := channelInfoVariance (pSX.map Prod.snd) W /
        ((n : ℝ) * (R₀ - channelMutualInfo (pSX.map Prod.snd) W) ^ 2) +
      (∑ l : Λ, sideInfoDistVariance pSX W (d l)) / Real.sqrt (n : ℝ)
    let θₙ : ℝ := max (1 / ((n : ℝ) + 2)) (min (1 / 2) (Real.sqrt ηₙ))
    let α : ℝ := (2 : ℝ) ^ (-(n : ℝ) * R₀)
    ∃ (f : (Fin n → X) → Fin M) (φ : Fin M → (Fin n → Xhat)),
      (∑ w : Fin n → S × X × Xhat,
        if ¬ ((dmcExtend n W (w · |>.2.1) (w · |>.2.2)).toReal ≤
              (2 : ℝ) ^ ((n : ℝ) * R₀) *
                (PMF.pi (fun _ : Fin n ↦ channelOutputPMF (pSX.map Prod.snd) W)
                  (w · |>.2.2)).toReal ∧
            ∀ l : Λ, (1 / (n : ℝ)) * ∑ i : Fin n, d l (w i).1 (w i).2.1 (w i).2.2 ≤ D l + εₙ)
        then (PMF.pi (fun _ : Fin n ↦ pSX) (fun i ↦ ((w i).1, (w i).2.1))).toReal *
          (if φ (f (fun i ↦ (w i).2.1)) = (fun i ↦ (w i).2.2) then (1 : ℝ) else 0)
        else 0) ≤ θₙ + ηₙ / θₙ + Real.exp (-(M : ℝ) * α) := by
  intro M εₙ ηₙ θₙ α
  let pX : PMF X := pSX.map Prod.snd
  let q : PMF Xhat := channelOutputPMF pX W
  let qₙ : PMF (Fin n → Xhat) := PMF.pi (fun _ : Fin n ↦ q)
  let pXₙ : PMF (Fin n → X) := PMF.pi (fun _ : Fin n ↦ pX)
  let pSXₙ : PMF (Fin n → S × X) := PMF.pi (fun _ : Fin n ↦ pSX)
  let Wₙ : DiscreteChannel (Fin n → X) (Fin n → Xhat) := dmcExtend n W
  let J₁ : PMF (S × X × Xhat) := sideInfoJointPMF pSX W
  let Jₙ : PMF (Fin n → S × X × Xhat) := PMF.pi (fun _ : Fin n ↦ J₁)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hM_ge1 : 1 ≤ M := by
    dsimp [M]
    rw [Nat.le_floor_iff (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _), Nat.cast_one]
    exact Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (mul_nonneg hn_pos.le hR'_pos.le)
  have hM_pos : 0 < M := hM_ge1
  let Typ : Set (Fin n → S × X × Xhat) :=
    {w | (Wₙ (fun i ↦ (w i).2.1) (fun i ↦ (w i).2.2)).toReal ≤
          (2 : ℝ) ^ ((n : ℝ) * R₀) * (qₙ (fun i ↦ (w i).2.2)).toReal ∧
        ∀ l : Λ, (1 / (n : ℝ)) * ∑ i : Fin n, d l (w i).1 (w i).2.1 (w i).2.2 ≤ D l + εₙ}
  have hεₙ_pos : 0 < εₙ := by
    dsimp [εₙ]
    exact one_div_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn_pos))
  have hεₙ_sq : (n : ℝ) * εₙ ^ 2 = Real.sqrt (n : ℝ) := by
    dsimp [εₙ]
    rw [one_div, inv_pow, Real.sq_sqrt (Real.sqrt_nonneg _), ← div_eq_mul_inv]
    exact (div_eq_iff (Real.sqrt_pos.mpr hn_pos).ne').mpr (Real.mul_self_sqrt hn_pos.le).symm
  have hηₙ_nn : 0 ≤ ηₙ := by
    dsimp [ηₙ]
    refine add_nonneg (div_nonneg (channelInfoVariance_nonneg pX W)
      (mul_nonneg hn_pos.le (sq_nonneg _))) ?_
    exact div_nonneg (Finset.sum_nonneg fun l _ ↦ sideInfoDistVariance_nonneg pSX W (d l))
      (Real.sqrt_nonneg _)
  have hTyp_compl : (∑ w : Fin n → S × X × Xhat,
      if w ∉ Typ then (Jₙ w).toReal else 0) ≤ ηₙ := by
    let δ₀ : ℝ := R₀ - channelMutualInfo pX W
    have hδ₀_pos : 0 < δ₀ := sub_pos.mpr hR₀_lt
    have hR₀_eq : (n : ℝ) * R₀ = (n : ℝ) * (channelMutualInfo pX W + δ₀) := by
      dsimp [δ₀]; ring
    have hpt : ∀ w : Fin n → S × X × Xhat,
        (if w ∉ Typ then (Jₙ w).toReal else 0) ≤
          (if ¬ ((Wₙ (fun i ↦ (w i).2.1) (fun i ↦ (w i).2.2)).toReal ≤
              (2 : ℝ) ^ ((n : ℝ) * R₀) * (qₙ (fun i ↦ (w i).2.2)).toReal)
            then (Jₙ w).toReal else 0) +
          ∑ l : Λ, if ¬ ((1 / (n : ℝ)) * ∑ i : Fin n, d l (w i).1 (w i).2.1 (w i).2.2 ≤
              D l + εₙ)
            then (Jₙ w).toReal else 0 := fun w ↦ by
      by_cases hw : w ∈ Typ
      · simp only [hw, not_true_eq_false, ↓reduceIte]
        exact add_nonneg (by split_ifs <;> positivity)
          (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
      · simp only [hw, not_false_eq_true, ↓reduceIte]
        have hor : ¬ ((Wₙ (fun i ↦ (w i).2.1) (fun i ↦ (w i).2.2)).toReal ≤
              (2 : ℝ) ^ ((n : ℝ) * R₀) * (qₙ (fun i ↦ (w i).2.2)).toReal) ∨
            ∃ l : Λ, ¬ ((1 / (n : ℝ)) * ∑ i : Fin n, d l (w i).1 (w i).2.1 (w i).2.2 ≤
              D l + εₙ) := by
          dsimp [Typ] at hw
          by_contra hnot
          push Not at hnot
          exact hw hnot
        rcases hor with hrate | ⟨l₀, hdist⟩
        · simp only [hrate, not_false_eq_true, ↓reduceIte]
          exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
        · refine le_add_of_nonneg_of_le (by
            split_ifs
            · exact le_rfl
            · exact ENNReal.toReal_nonneg) ?_
          refine (Finset.single_le_sum (f := fun l : Λ ↦
              if ¬ ((1 / (n : ℝ)) * ∑ i : Fin n, d l (w i).1 (w i).2.1 (w i).2.2 ≤ D l + εₙ)
              then (Jₙ w).toReal else 0)
            (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ l₀)).trans' ?_
          by_cases hdist' :
              (1 / (n : ℝ)) * ∑ i : Fin n, d l₀ (w i).1 (w i).2.1 (w i).2.2 ≤ D l₀ + εₙ
          · exact False.elim (hdist hdist')
          · simp only [hdist', not_false_eq_true, ↓reduceIte, le_rfl]
    have hrate_sum : (∑ w : Fin n → S × X × Xhat,
        if ¬ ((Wₙ (fun i ↦ (w i).2.1) (fun i ↦ (w i).2.2)).toReal ≤
            (2 : ℝ) ^ ((n : ℝ) * R₀) * (qₙ (fun i ↦ (w i).2.2)).toReal)
          then (Jₙ w).toReal else 0) ≤ channelInfoVariance pX W / ((n : ℝ) * δ₀ ^ 2) := by
      rw [← (bundleEquiv n S X Xhat).sum_comp]
      simp_rw [Fintype.sum_prod_type]
      change (∑ s : Fin n → S, ∑ x : Fin n → X, ∑ xhat : Fin n → Xhat,
          if ¬ ((Wₙ x xhat).toReal ≤ (2 : ℝ) ^ ((n : ℝ) * R₀) * (qₙ xhat).toReal)
          then (Jₙ (bundleEquiv n S X Xhat (s, x, xhat))).toReal else 0) ≤ _
      have hinner : ∀ (s : Fin n → S) (x : Fin n → X) (xhat : Fin n → Xhat),
          (if ¬ ((Wₙ x xhat).toReal ≤ (2 : ℝ) ^ ((n : ℝ) * R₀) * (qₙ xhat).toReal)
            then (Jₙ (bundleEquiv n S X Xhat (s, x, xhat))).toReal else 0) =
            (pSXₙ (fun i ↦ (s i, x i))).toReal *
              (rdThresholdSet n pX W ((n : ℝ) * R₀))ᶜ.indicator
                (fun z ↦ (Wₙ z.1 z.2).toReal) (x, xhat) := fun s x xhat ↦ by
        rw [sideInfoJointPMF_pi_apply]
        by_cases hmem : (x, xhat) ∈ rdThresholdSet n pX W ((n : ℝ) * R₀)
        · have hcond : (Wₙ x xhat).toReal ≤ (2 : ℝ) ^ ((n : ℝ) * R₀) * (qₙ xhat).toReal := hmem
          rw [Set.indicator_of_notMem (not_not.mpr hmem), mul_zero]
          exact ite_eq_right_iff.mpr fun h ↦ False.elim (h hcond)
        · have hcond : ¬ ((Wₙ x xhat).toReal ≤ (2 : ℝ) ^ ((n : ℝ) * R₀) * (qₙ xhat).toReal) :=
            hmem
          rw [Set.indicator_of_mem hmem]
          exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hcond)
      simp_rw [hinner]
      rw [Finset.sum_comm]
      have hswap : (∑ x : Fin n → X, ∑ s : Fin n → S, ∑ xhat : Fin n → Xhat,
          (pSXₙ (fun i ↦ (s i, x i))).toReal *
            (rdThresholdSet n pX W ((n : ℝ) * R₀))ᶜ.indicator
              (fun z ↦ (Wₙ z.1 z.2).toReal) (x, xhat)) =
          ∑ x : Fin n → X, ∑ xhat : Fin n → Xhat, ∑ s : Fin n → S,
            (pSXₙ (fun i ↦ (s i, x i))).toReal *
              (rdThresholdSet n pX W ((n : ℝ) * R₀))ᶜ.indicator
                (fun z ↦ (Wₙ z.1 z.2).toReal) (x, xhat) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [hswap]
      have hsum_s : (∑ x : Fin n → X, ∑ xhat : Fin n → Xhat, ∑ s : Fin n → S,
          (pSXₙ (fun i ↦ (s i, x i))).toReal *
            (rdThresholdSet n pX W ((n : ℝ) * R₀))ᶜ.indicator
              (fun z ↦ (Wₙ z.1 z.2).toReal) (x, xhat)) =
          ∑ z : (Fin n → X) × (Fin n → Xhat),
            (rdThresholdSet n pX W ((n : ℝ) * R₀))ᶜ.indicator
              (fun z ↦ (channelJointPMF pXₙ Wₙ z).toReal) z := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun xhat _ ↦ ?_
        rw [← Finset.sum_mul, sum_pi_pSX_eq_pi_snd n pSX x]
        by_cases hmem : (x, xhat) ∈ rdThresholdSet n pX W ((n : ℝ) * R₀)
        · rw [Set.indicator_of_notMem (not_not.mpr hmem),
            Set.indicator_of_notMem (not_not.mpr hmem), mul_zero]
        · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, channelJointPMF_apply,
            ENNReal.toReal_mul]
      rw [hsum_s, hR₀_eq]
      exact rdThresholdSet_compl_prob_le_chebyshev hn pX W hδ₀_pos
    have hdist_sum : (∑ l : Λ, ∑ w : Fin n → S × X × Xhat,
        if ¬ ((1 / (n : ℝ)) * ∑ i : Fin n, d l (w i).1 (w i).2.1 (w i).2.2 ≤ D l + εₙ)
          then (Jₙ w).toReal else 0) ≤
        (∑ l : Λ, sideInfoDistVariance pSX W (d l)) / Real.sqrt (n : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      have hcheb := sideInfo_chebyshev_distortion_bound hn pSX W (d l) (hWd l) hεₙ_pos
      rwa [hεₙ_sq] at hcheb
    calc (∑ w : Fin n → S × X × Xhat, if w ∉ Typ then (Jₙ w).toReal else 0)
        ≤ ∑ w : Fin n → S × X × Xhat,
            ((if ¬ ((Wₙ (fun i ↦ (w i).2.1) (fun i ↦ (w i).2.2)).toReal ≤
                (2 : ℝ) ^ ((n : ℝ) * R₀) * (qₙ (fun i ↦ (w i).2.2)).toReal)
              then (Jₙ w).toReal else 0) +
            ∑ l : Λ, if ¬ ((1 / (n : ℝ)) * ∑ i : Fin n, d l (w i).1 (w i).2.1 (w i).2.2 ≤
                D l + εₙ)
              then (Jₙ w).toReal else 0) := Finset.sum_le_sum fun w _ ↦ hpt w
      _ = (∑ w : Fin n → S × X × Xhat,
            if ¬ ((Wₙ (fun i ↦ (w i).2.1) (fun i ↦ (w i).2.2)).toReal ≤
                (2 : ℝ) ^ ((n : ℝ) * R₀) * (qₙ (fun i ↦ (w i).2.2)).toReal)
              then (Jₙ w).toReal else 0) +
          ∑ l : Λ, ∑ w : Fin n → S × X × Xhat,
            if ¬ ((1 / (n : ℝ)) * ∑ i : Fin n, d l (w i).1 (w i).2.1 (w i).2.2 ≤ D l + εₙ)
              then (Jₙ w).toReal else 0 := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
      _ ≤ ηₙ := add_le_add hrate_sum hdist_sum
  have hθₙ_pos : 0 < θₙ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hθₙ_le_half : θₙ ≤ 1 / 2 := max_le (by
    have : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith
    exact one_div_le_one_div_of_le (by norm_num) this) (min_le_left _ _)
  have hθₙ_lt1 : θₙ < 1 := lt_of_le_of_lt hθₙ_le_half (by norm_num)
  let goodWeight : (Fin n → X) → (Fin n → Xhat) → ℝ := fun x xhat ↦
    ∑ s : Fin n → S, if bundleEquiv n S X Xhat (s, x, xhat) ∈ Typ
      then (pSXₙ (fun i ↦ (s i, x i))).toReal else 0
  have hgw_nn : ∀ x xhat, 0 ≤ goodWeight x xhat := fun x xhat ↦
    Finset.sum_nonneg fun s _ ↦ by split_ifs <;> positivity
  have hgw_le : ∀ x xhat, goodWeight x xhat ≤ (pXₙ x).toReal := fun x xhat ↦ by
    rw [← sum_pi_pSX_eq_pi_snd n pSX x]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    split_ifs
    · exact le_rfl
    · exact ENNReal.toReal_nonneg
  have hgw_diff : ∀ x xhat, (pXₙ x).toReal - goodWeight x xhat =
      ∑ s : Fin n → S, if bundleEquiv n S X Xhat (s, x, xhat) ∉ Typ
        then (pSXₙ (fun i ↦ (s i, x i))).toReal else 0 := fun x xhat ↦ by
    rw [← sum_pi_pSX_eq_pi_snd n pSX x]
    dsimp [goodWeight]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hmem : bundleEquiv n S X Xhat (s, x, xhat) ∈ Typ
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hmem),
        ite_eq_right_iff.mpr fun h ↦ False.elim (h hmem), sub_eq_zero]
      rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hmem h),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hmem), sub_zero]
      rfl
  let B : (Fin n → X) → Set (Fin n → Xhat) := fun x ↦
    {xhat | 0 < goodWeight x xhat ∧ (1 - θₙ) * (pXₙ x).toReal ≤ goodWeight x xhat}
  have hB_q : ∀ x : Fin n → X,
      α * (∑ xhat : Fin n → Xhat, if xhat ∈ B x then (Wₙ x xhat).toReal else 0) ≤
        ∑ xhat : Fin n → Xhat, if xhat ∈ B x then (qₙ xhat).toReal else 0 := fun x ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun xhat _ ↦ ?_
    by_cases hxhat : xhat ∈ B x
    · simp only [hxhat, ↓reduceIte]
      have hpos : 0 < goodWeight x xhat := hxhat.1
      have hex : ∃ s : Fin n → S, bundleEquiv n S X Xhat (s, x, xhat) ∈ Typ := by
        by_contra hnot
        push Not at hnot
        have hzero : goodWeight x xhat = 0 :=
          Finset.sum_eq_zero fun s _ ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hnot s h)
        linarith
      obtain ⟨s, hs⟩ := hex
      have hrate : (Wₙ x xhat).toReal ≤ (2 : ℝ) ^ ((n : ℝ) * R₀) * (qₙ xhat).toReal := hs.1
      have hmul := mul_le_mul_of_nonneg_left hrate
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(n : ℝ) * R₀))
      dsimp [α]
      rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show -(n : ℝ) * R₀ + (n : ℝ) * R₀ = 0 by ring, Real.rpow_zero, one_mul] at hmul
      exact hmul
    · simp [hxhat]
  have hB_miss : (∑ x : Fin n → X, (pXₙ x).toReal *
      (1 - ∑ xhat : Fin n → Xhat, if xhat ∈ B x then (Wₙ x xhat).toReal else 0)) ≤ ηₙ / θₙ := by
    rw [le_div_iff₀ hθₙ_pos, Finset.sum_mul]
    have hpt : ∀ x : Fin n → X,
        (pXₙ x).toReal *
            (1 - ∑ xhat : Fin n → Xhat, if xhat ∈ B x then (Wₙ x xhat).toReal else 0) * θₙ ≤
          ∑ xhat : Fin n → Xhat, (Wₙ x xhat).toReal * ((pXₙ x).toReal - goodWeight x xhat) :=
      fun x ↦ by
        have h1_sub : 1 - (∑ xhat : Fin n → Xhat, if xhat ∈ B x then (Wₙ x xhat).toReal else 0) =
            ∑ xhat : Fin n → Xhat, if xhat ∉ B x then (Wₙ x xhat).toReal else 0 := by
          rw [show (1 : ℝ) - (∑ xhat : Fin n → Xhat, if xhat ∈ B x then (Wₙ x xhat).toReal else 0) =
              (∑ xhat : Fin n → Xhat, (Wₙ x xhat).toReal) -
                (∑ xhat : Fin n → Xhat, if xhat ∈ B x then (Wₙ x xhat).toReal else 0) by
              rw [(Wₙ x).sum_toReal_eq_one]]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun xhat _ ↦ ?_
          by_cases hxhat : xhat ∈ B x <;> simp [hxhat]
        rw [h1_sub]
        rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := pXₙ x)) with hp0 | hp_pos
        · simp only [← hp0, zero_mul]
          exact Finset.sum_nonneg fun xhat _ ↦
            mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (by rw [hp0]; exact hgw_le x xhat))
        · rw [mul_comm _ θₙ, ← mul_assoc, Finset.mul_sum]
          refine Finset.sum_le_sum fun xhat _ ↦ ?_
          by_cases hxhat : xhat ∈ B x
          · simp only [hxhat, not_true_eq_false, ↓reduceIte, mul_zero]
            exact mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (hgw_le x xhat))
          · simp only [hxhat, not_false_eq_true, ↓reduceIte]
            have hlt : goodWeight x xhat < (1 - θₙ) * (pXₙ x).toReal := by
              by_contra hge
              push Not at hge
              exact hxhat ⟨lt_of_lt_of_le (mul_pos (sub_pos.mpr hθₙ_lt1) hp_pos) hge, hge⟩
            have hbound : θₙ * (pXₙ x).toReal ≤ (pXₙ x).toReal - goodWeight x xhat := by linarith
            rw [mul_comm ((Wₙ x xhat).toReal)]
            exact mul_le_mul_of_nonneg_right hbound ENNReal.toReal_nonneg
    refine (Finset.sum_le_sum fun x _ ↦ hpt x).trans ?_
    have hsum_eq : (∑ x : Fin n → X, ∑ xhat : Fin n → Xhat,
        (Wₙ x xhat).toReal * ((pXₙ x).toReal - goodWeight x xhat)) =
        ∑ w : Fin n → S × X × Xhat, if w ∉ Typ then (Jₙ w).toReal else 0 := by
      rw [← (bundleEquiv n S X Xhat).sum_comp]
      simp_rw [Fintype.sum_prod_type]
      simp_rw [hgw_diff, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun xhat _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      rw [sideInfoJointPMF_pi_apply]
      by_cases hmem : bundleEquiv n S X Xhat (s, x, xhat) ∈ Typ
      · simp [hmem]
      · simp only [hmem, not_false_eq_true, ↓reduceIte]
        ring
    rw [hsum_eq]
    exact hTyp_compl
  let codePMF : PMF (Fin M → (Fin n → Xhat)) := PMF.pi (fun _ : Fin M ↦ qₙ)
  let f_c : (Fin M → (Fin n → Xhat)) → (Fin n → X) → Fin M := fun C x ↦
    if h : ∃ m : Fin M, C m ∈ B x then h.choose else ⟨0, hM_pos⟩
  let err : (Fin M → (Fin n → Xhat)) → ℝ := fun C ↦
    ∑ w : Fin n → S × X × Xhat,
      if w ∉ Typ
      then (pSXₙ (fun i ↦ ((w i).1, (w i).2.1))).toReal *
        (if C (f_c C (fun i ↦ (w i).2.1)) = (fun i ↦ (w i).2.2) then (1 : ℝ) else 0)
      else 0
  have herr_le : ∀ C : Fin M → (Fin n → Xhat),
      err C ≤ θₙ + ∑ x : Fin n → X, (pXₙ x).toReal *
        (if ∀ m : Fin M, C m ∉ B x then (1 : ℝ) else 0) := fun C ↦ by
    dsimp [err]
    rw [← (bundleEquiv n S X Xhat).sum_comp]
    simp_rw [Fintype.sum_prod_type]
    change (∑ s : Fin n → S, ∑ x : Fin n → X, ∑ xhat : Fin n → Xhat,
        if bundleEquiv n S X Xhat (s, x, xhat) ∉ Typ
        then (pSXₙ (fun i ↦ (s i, x i))).toReal * (if C (f_c C x) = xhat then (1 : ℝ) else 0)
        else 0) ≤ _
    have hreord : (∑ s : Fin n → S, ∑ x : Fin n → X, ∑ xhat : Fin n → Xhat,
        if bundleEquiv n S X Xhat (s, x, xhat) ∉ Typ
        then (pSXₙ (fun i ↦ (s i, x i))).toReal * (if C (f_c C x) = xhat then (1 : ℝ) else 0)
        else 0) =
        ∑ x : Fin n → X, ∑ s : Fin n → S,
          if bundleEquiv n S X Xhat (s, x, C (f_c C x)) ∉ Typ
          then (pSXₙ (fun i ↦ (s i, x i))).toReal else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_eq_single (C (f_c C x))]
      · simp
      · intro xhat _ hxhat
        have hne : C (f_c C x) ≠ xhat := hxhat.symm
        simp only [hne, ↓reduceIte, mul_zero, ite_self]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    rw [hreord]
    have hpt : ∀ x : Fin n → X,
        (∑ s : Fin n → S, if bundleEquiv n S X Xhat (s, x, C (f_c C x)) ∉ Typ
          then (pSXₙ (fun i ↦ (s i, x i))).toReal else 0) ≤
          θₙ * (pXₙ x).toReal +
            (pXₙ x).toReal * (if ∀ m : Fin M, C m ∉ B x then (1 : ℝ) else 0) := fun x ↦ by
      rw [← hgw_diff x (C (f_c C x))]
      by_cases hex : ∃ m : Fin M, C m ∈ B x
      · have hmemB : C (f_c C x) ∈ B x := by
          dsimp [f_c]
          rw [dite_eq_left hex]
          exact hex.choose_spec
        have hnotall : ¬ (∀ m : Fin M, C m ∉ B x) := by
          push Not
          exact hex
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnotall h), mul_zero, add_zero]
        linarith [hmemB.2]
      · have hall : ∀ m : Fin M, C m ∉ B x := by
          push Not at hex
          exact hex
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hall), mul_one]
        linarith [hgw_nn x (C (f_c C x)),
          mul_nonneg hθₙ_pos.le (ENNReal.toReal_nonneg (a := pXₙ x))]
    calc (∑ x : Fin n → X, ∑ s : Fin n → S,
            if bundleEquiv n S X Xhat (s, x, C (f_c C x)) ∉ Typ
            then (pSXₙ (fun i ↦ (s i, x i))).toReal else 0)
        ≤ ∑ x : Fin n → X, (θₙ * (pXₙ x).toReal +
            (pXₙ x).toReal * (if ∀ m : Fin M, C m ∉ B x then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum fun x _ ↦ hpt x
      _ = θₙ * (∑ x : Fin n → X, (pXₙ x).toReal) +
            ∑ x : Fin n → X, (pXₙ x).toReal *
              (if ∀ m : Fin M, C m ∉ B x then (1 : ℝ) else 0) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = θₙ + ∑ x : Fin n → X, (pXₙ x).toReal *
            (if ∀ m : Fin M, C m ∉ B x then (1 : ℝ) else 0) := by
          rw [pXₙ.sum_toReal_eq_one, mul_one]
  have hcode_fail : ∀ x : Fin n → X,
      (∑ C : Fin M → (Fin n → Xhat), (codePMF C).toReal *
        (if ∀ m : Fin M, C m ∉ B x then (1 : ℝ) else 0)) ≤
        (1 - ∑ xhat : Fin n → Xhat, if xhat ∈ B x then (Wₙ x xhat).toReal else 0) +
          Real.exp (-(M : ℝ) * α) := fun x ↦ by
    have hprod : ∀ C : Fin M → (Fin n → Xhat),
        (codePMF C).toReal * (if ∀ m : Fin M, C m ∉ B x then (1 : ℝ) else 0) =
          ∏ m : Fin M, (qₙ (C m)).toReal * (if C m ∉ B x then (1 : ℝ) else 0) := fun C ↦ by
      rw [show codePMF C = PMF.pi (fun _ : Fin M ↦ qₙ) C from rfl,
        PMF.pi_apply, ENNReal.toReal_prod]
      by_cases hall : ∀ m : Fin M, C m ∉ B x
      · have h1 : (if ∀ m : Fin M, C m ∉ B x then (1 : ℝ) else 0) = 1 :=
          ite_eq_left_iff.mpr fun h ↦ False.elim (h hall)
        rw [h1, mul_one]
        refine Finset.prod_congr rfl fun m _ ↦ ?_
        have hm : (if C m ∉ B x then (1 : ℝ) else 0) = 1 :=
          ite_eq_left_iff.mpr fun h ↦ False.elim (h (hall m))
        rw [hm, mul_one]
      · have h0 : (if ∀ m : Fin M, C m ∉ B x then (1 : ℝ) else 0) = 0 :=
          ite_eq_right_iff.mpr fun h ↦ False.elim (hall h)
        rw [h0, mul_zero]
        push Not at hall
        obtain ⟨m₀, hm₀⟩ := hall
        exact (Finset.prod_eq_zero (Finset.mem_univ m₀) (by simp [hm₀])).symm
    simp_rw [hprod]
    rw [← Fintype.prod_sum
      (f := fun (_ : Fin M) (y : Fin n → Xhat) ↦ (qₙ y).toReal * if y ∉ B x then (1 : ℝ) else 0)]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h1_sub_q : (∑ y : Fin n → Xhat, (qₙ y).toReal * (if y ∉ B x then (1 : ℝ) else 0)) =
        1 - ∑ y : Fin n → Xhat, if y ∈ B x then (qₙ y).toReal else 0 := by
      rw [show (1 : ℝ) - (∑ y : Fin n → Xhat, if y ∈ B x then (qₙ y).toReal else 0) =
          (∑ y : Fin n → Xhat, (qₙ y).toReal) -
            (∑ y : Fin n → Xhat, if y ∈ B x then (qₙ y).toReal else 0) by
          rw [qₙ.sum_toReal_eq_one]]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : y ∈ B x
      · simp only [hy, not_true_eq_false, ↓reduceIte, mul_zero, sub_self]
      · simp only [hy, not_false_eq_true, ↓reduceIte, mul_one, sub_zero]
    rw [h1_sub_q]
    set qB := ∑ y : Fin n → Xhat, if y ∈ B x then (qₙ y).toReal else 0
    set yW := ∑ y : Fin n → Xhat, if y ∈ B x then (Wₙ x y).toReal else 0
    have hα_nn : 0 ≤ α := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
    have hα_le1 : α ≤ 1 := by
      dsimp [α]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by nlinarith)
    have hyW_nn : 0 ≤ yW := Finset.sum_nonneg fun y _ ↦ by split_ifs <;> positivity
    have hyW_le1 : yW ≤ 1 := by
      rw [← (Wₙ x).sum_toReal_eq_one]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      split_ifs
      · exact le_rfl
      · exact ENNReal.toReal_nonneg
    have hqB_le1 : qB ≤ 1 := by
      rw [← qₙ.sum_toReal_eq_one]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      split_ifs
      · exact le_rfl
      · exact ENNReal.toReal_nonneg
    have hqB_ge : α * yW ≤ qB := hB_q x
    have hpow1 : (1 - qB) ^ M ≤ (1 - α * yW) ^ M :=
      pow_le_pow_left₀ (sub_nonneg.mpr hqB_le1) (by linarith) M
    have hpow2 : (1 - α * yW) ^ M ≤ (1 - yW) + (1 - α) ^ M :=
      one_sub_mul_pow_le hα_nn hα_le1 hyW_nn hyW_le1 M
    have hpow3 : (1 - α) ^ M ≤ Real.exp (-(M : ℝ) * α) := by
      have hexp1 : 1 - α ≤ Real.exp (-α) := by linarith [Real.add_one_le_exp (-α)]
      calc (1 - α) ^ M
          ≤ (Real.exp (-α)) ^ M := pow_le_pow_left₀ (sub_nonneg.mpr hα_le1) hexp1 M
        _ = Real.exp ((M : ℝ) * (-α)) := (Real.exp_natCast_mul M (-α)).symm
        _ = Real.exp (-(M : ℝ) * α) := by ring_nf
    linarith
  have hexp_err : ∑ C : Fin M → (Fin n → Xhat), (codePMF C).toReal * err C ≤
      θₙ + ηₙ / θₙ + Real.exp (-(M : ℝ) * α) := by
    calc (∑ C : Fin M → (Fin n → Xhat), (codePMF C).toReal * err C)
        ≤ ∑ C : Fin M → (Fin n → Xhat), (codePMF C).toReal *
            (θₙ + ∑ x : Fin n → X, (pXₙ x).toReal *
              (if ∀ m : Fin M, C m ∉ B x then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum fun C _ ↦ mul_le_mul_of_nonneg_left (herr_le C) ENNReal.toReal_nonneg
      _ = θₙ * (∑ C : Fin M → (Fin n → Xhat), (codePMF C).toReal) +
            ∑ x : Fin n → X, (pXₙ x).toReal *
              (∑ C : Fin M → (Fin n → Xhat), (codePMF C).toReal *
                (if ∀ m : Fin M, C m ∉ B x then (1 : ℝ) else 0)) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun C _ ↦ mul_comm _ _
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun C _ ↦ by ring
      _ ≤ θₙ * 1 + ∑ x : Fin n → X, (pXₙ x).toReal *
            ((1 - ∑ xhat : Fin n → Xhat, if xhat ∈ B x then (Wₙ x xhat).toReal else 0) +
              Real.exp (-(M : ℝ) * α)) := by
          rw [codePMF.sum_toReal_eq_one]
          refine add_le_add_right (Finset.sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_left (hcode_fail x) ENNReal.toReal_nonneg) _
      _ = θₙ + (∑ x : Fin n → X, (pXₙ x).toReal *
            (1 - ∑ xhat : Fin n → Xhat, if xhat ∈ B x then (Wₙ x xhat).toReal else 0)) +
            Real.exp (-(M : ℝ) * α) * (∑ x : Fin n → X, (pXₙ x).toReal) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          rw [mul_one, ← add_assoc]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
      _ ≤ θₙ + ηₙ / θₙ + Real.exp (-(M : ℝ) * α) := by
          rw [pXₙ.sum_toReal_eq_one, mul_one]
          linarith [hB_miss]
  obtain ⟨C₀, hC₀⟩ := exists_le_of_pmf_expectation_le codePMF hexp_err
  exact ⟨f_c C₀, C₀, hC₀⟩

/-- **Multi-distortion side-information rate-distortion direct coding theorem**: for every real
rate `R > sideInfoRD pSX d D`, there exist `R' < R` and block codes `(M_n, f_n, \varphi_n)` with
`1 ≤ M_n ≤ 2^(n * R')` for `n ≥ 1` whose empirical distortion probabilities under `pSX^⊗n`
converge to `1` for every `l : Λ` and `ε > 0`. -/
theorem sideInfoRD_direct [Fintype S] [Fintype X] [Fintype Xhat] [Finite Λ]
    (pSX : PMF (S × X)) (d : Λ → S → X → Xhat → ℝ) (D : Λ → ℝ) (R : ℝ)
    (hR : sideInfoRD pSX d D < ENNReal.ofReal R) :
    ∃ (R' : ℝ) (M : ℕ → ℕ) (f : ∀ n : ℕ, (Fin n → X) → Fin (M n))
      (φ : ∀ n : ℕ, Fin (M n) → (Fin n → Xhat)),
      R' < R ∧
      (∀ n : ℕ, 1 ≤ n → 1 ≤ M n ∧ (M n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R')) ∧
      (∀ (l : Λ) (ε : ℝ), 0 < ε →
        Filter.Tendsto (fun n : ℕ ↦
          ∑ z : Fin n → S × X,
            if (1 / (n : ℝ)) *
                (∑ i : Fin n, d l (z i).1 (z i).2 (φ n (f n (fun j ↦ (z j).2)) i)) ≤ D l + ε
            then (PMF.pi (fun _ : Fin n ↦ pSX) z).toReal else 0)
          Filter.atTop (nhds 1)) := by
  classical
  let _ : Fintype Λ := Fintype.ofFinite Λ
  let pX : PMF X := pSX.map Prod.snd
  have hfeas : ∃ W : DiscreteChannel X Xhat, ∀ l : Λ, sideInfoDistortion pSX W (d l) ≤ D l := by
    by_contra hemp
    push Not at hemp
    have hset : {r : ℝ≥0∞ | ∃ (W : DiscreteChannel X Xhat),
        (∀ l : Λ, sideInfoDistortion pSX W (d l) ≤ D l) ∧
        r = ENNReal.ofReal (channelMutualInfo (pSX.map Prod.snd) W)} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro W hW _
      obtain ⟨l, hl⟩ := hemp W
      exact not_lt_of_ge (hW l) hl
    rw [sideInfoRD_def, hset, sInf_empty] at hR
    exact not_lt_of_ge le_top hR
  obtain ⟨W, hWd, hRD_eq⟩ := exists_channel_sideInfoRD_eq pSX d D hfeas
  let I₀ : ℝ := channelMutualInfo pX W
  have hI₀_nn : 0 ≤ I₀ := channelMutualInfo_nonneg pX W
  have hI₀_lt_R : I₀ < R := by
    by_contra hle
    push Not at hle
    have h1 : ENNReal.ofReal R ≤ ENNReal.ofReal I₀ := ENNReal.ofReal_le_ofReal hle
    rw [← hRD_eq] at h1
    exact not_lt_of_ge h1 hR
  let δ : ℝ := (R - I₀) / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let R₀ : ℝ := I₀ + δ
  let R' : ℝ := I₀ + 2 * δ
  have hR₀_lt : I₀ < R₀ := by dsimp [R₀]; linarith
  have hR₀_pos : 0 < R₀ := by dsimp [R₀]; linarith
  have hR'_pos : 0 < R' := by dsimp [R']; linarith
  have hR'_lt_R : R' < R := by dsimp [R', δ]; linarith
  let sx₀ : S × X := pSX.support_nonempty.choose
  let xhat₀ : Xhat := (W sx₀.2).support_nonempty.choose
  let M : ℕ → ℕ := fun n ↦ Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R'))
  have hM_ge1 : ∀ n : ℕ, 1 ≤ M n := fun n ↦ by
    dsimp [M]
    rw [Nat.le_floor_iff (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _), Nat.cast_one]
    exact Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (mul_nonneg (Nat.cast_nonneg n) hR'_pos.le)
  have hM_le : ∀ n : ℕ, (M n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R') := fun n ↦
    Nat.floor_le (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
  let εₙ : ℕ → ℝ := fun n ↦ 1 / Real.sqrt (Real.sqrt (n : ℝ))
  let ηₙ : ℕ → ℝ := fun n ↦
    channelInfoVariance pX W / ((n : ℝ) * (R₀ - I₀) ^ 2) +
      (∑ l : Λ, sideInfoDistVariance pSX W (d l)) / Real.sqrt (n : ℝ)
  let θₙ : ℕ → ℝ := fun n ↦ max (1 / ((n : ℝ) + 2)) (min (1 / 2) (Real.sqrt (ηₙ n)))
  let α : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (-(n : ℝ) * R₀)
  have hstep : ∀ n : ℕ, ∃ (f_n : (Fin n → X) → Fin (M n)) (φ_n : Fin (M n) → (Fin n → Xhat)),
      1 ≤ n →
        (∑ w : Fin n → S × X × Xhat,
          if ¬ ((dmcExtend n W (w · |>.2.1) (w · |>.2.2)).toReal ≤
                (2 : ℝ) ^ ((n : ℝ) * R₀) *
                  (PMF.pi (fun _ : Fin n ↦ channelOutputPMF pX W) (w · |>.2.2)).toReal ∧
              ∀ l : Λ, (1 / (n : ℝ)) * ∑ i : Fin n, d l (w i).1 (w i).2.1 (w i).2.2 ≤
                D l + εₙ n)
          then (PMF.pi (fun _ : Fin n ↦ pSX) (fun i ↦ ((w i).1, (w i).2.1))).toReal *
            (if φ_n (f_n (fun i ↦ (w i).2.1)) = (fun i ↦ (w i).2.2) then (1 : ℝ) else 0)
          else 0) ≤ θₙ n + ηₙ n / θₙ n + Real.exp (-(M n : ℝ) * α n) := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨fun _ ↦ ⟨0, hM_ge1 0⟩, fun _ _ ↦ xhat₀, fun h ↦ by omega⟩
    · obtain ⟨f_n, φ_n, hbound⟩ :=
        one_step_random_coding hn pSX W d D hWd hR₀_lt hR₀_pos hR'_pos
      exact ⟨f_n, φ_n, fun _ ↦ hbound⟩
  choose f φ hcode using hstep
  refine ⟨R', M, f, φ, hR'_lt_R, fun n _ ↦ ⟨hM_ge1 n, hM_le n⟩, fun l ε hε ↦ ?_⟩
  have hεₙ_tendsto : Filter.Tendsto εₙ Filter.atTop (nhds 0) := by
    have h1 :
        Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (Real.sqrt (n : ℝ))) Filter.atTop Filter.atTop :=
      Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    exact (tendsto_inv_atTop_zero.comp h1).congr fun n ↦ (one_div _).symm
  have hηₙ_tendsto : Filter.Tendsto ηₙ Filter.atTop (nhds 0) := by
    have ht1 : Filter.Tendsto (fun n : ℕ ↦
        channelInfoVariance pX W / ((n : ℝ) * (R₀ - I₀) ^ 2)) Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun n : ℕ ↦
          (channelInfoVariance pX W / (R₀ - I₀) ^ 2) * (1 / (n : ℝ))) Filter.atTop (nhds 0) := by
        simpa [one_div] using (tendsto_const_nhds (x :=
          channelInfoVariance pX W / (R₀ - I₀) ^ 2)).mul tendsto_one_div_atTop_nhds_zero_nat
      exact h0.congr fun n ↦ by rw [div_mul_div_comm, mul_one, mul_comm ((R₀ - I₀) ^ 2)]
    have ht2 : Filter.Tendsto (fun n : ℕ ↦
        (∑ l : Λ, sideInfoDistVariance pSX W (d l)) / Real.sqrt (n : ℝ)) Filter.atTop (nhds 0) := by
      have hsqrt : Filter.Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := ∑ l : Λ, sideInfoDistVariance pSX W (d l))).mul hsqrt
    simpa [ηₙ] using ht1.add ht2
  have hηₙ_nn : ∀ n : ℕ, 0 ≤ ηₙ n := fun n ↦ by
    dsimp [ηₙ]
    exact add_nonneg (div_nonneg (channelInfoVariance_nonneg pX W)
      (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)))
      (div_nonneg (Finset.sum_nonneg fun l _ ↦ sideInfoDistVariance_nonneg pSX W (d l))
        (Real.sqrt_nonneg _))
  have hsqrtη_tendsto : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (ηₙ n)) Filter.atTop (nhds 0) := by
    rw [← Real.sqrt_zero]
    exact (Real.continuous_sqrt.tendsto 0).comp hηₙ_tendsto
  have hθ_upper : ∀ n : ℕ, θₙ n ≤ 1 / ((n : ℝ) + 2) + Real.sqrt (ηₙ n) := fun n ↦ by
    dsimp [θₙ]
    exact max_le (le_add_of_nonneg_right (Real.sqrt_nonneg _))
      (le_add_of_nonneg_left (by positivity) |>.trans' (min_le_right _ _))
  have hdiv_upper : ∀ n : ℕ, ηₙ n / θₙ n ≤ Real.sqrt (ηₙ n) + 2 * ηₙ n := fun n ↦ by
    rcases le_or_gt (Real.sqrt (ηₙ n)) (1 / 2) with hle | hgt
    · have hmin : min (1 / 2) (Real.sqrt (ηₙ n)) = Real.sqrt (ηₙ n) := min_eq_right hle
      have hθ_ge : Real.sqrt (ηₙ n) ≤ θₙ n := by
        dsimp [θₙ]; rw [hmin]; exact le_max_right _ _
      rcases eq_or_lt_of_le (hηₙ_nn n) with h0 | hpos
      · simp only [← h0, zero_div, Real.sqrt_zero, mul_zero, add_zero, le_rfl]
      · have hsq_pos : 0 < Real.sqrt (ηₙ n) := Real.sqrt_pos.mpr hpos
        have h1 : ηₙ n / θₙ n ≤ ηₙ n / Real.sqrt (ηₙ n) :=
          div_le_div_of_nonneg_left hpos.le hsq_pos hθ_ge
        have h2 : ηₙ n / Real.sqrt (ηₙ n) = Real.sqrt (ηₙ n) := by
          rw [div_eq_iff hsq_pos.ne', Real.mul_self_sqrt hpos.le]
        linarith [hηₙ_nn n]
    · have hmin : min (1 / 2) (Real.sqrt (ηₙ n)) = 1 / 2 := min_eq_left hgt.le
      have hθ_ge : 1 / 2 ≤ θₙ n := by
        dsimp [θₙ]; rw [hmin]; exact le_max_right _ _
      have h1 : ηₙ n / θₙ n ≤ ηₙ n / (1 / 2) :=
        div_le_div_of_nonneg_left (hηₙ_nn n) (by norm_num) hθ_ge
      have h2 : ηₙ n / (1 / 2) = 2 * ηₙ n := by ring
      linarith [Real.sqrt_nonneg (ηₙ n)]
  let b : ℝ := (2 : ℝ) ^ δ
  have hb_gt1 : 1 < b := Real.one_lt_rpow (by norm_num) hδ
  have hb_sub_pos : 0 < b - 1 := sub_pos.mpr hb_gt1
  have hexp_upper : ∀ n : ℕ, 1 ≤ n →
      Real.exp (-(M n : ℝ) * α n) ≤ (Real.exp (-((b - 1) / 2))) ^ n := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R') :=
      Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (mul_nonneg hn_pos.le hR'_pos.le)
    have hlt_floor : (2 : ℝ) ^ ((n : ℝ) * R') < (M n : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1_le_M : (1 : ℝ) ≤ (M n : ℝ) := by exact_mod_cast hM_ge1 n
    have hM_half : (2 : ℝ) ^ ((n : ℝ) * R') / 2 ≤ (M n : ℝ) := by linarith
    have hα_nn : 0 ≤ α n := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
    have hprod_ge : ((2 : ℝ) ^ ((n : ℝ) * R') / 2) * α n ≤ (M n : ℝ) * α n :=
      mul_le_mul_of_nonneg_right hM_half hα_nn
    have hpow_eq : ((2 : ℝ) ^ ((n : ℝ) * R') / 2) * α n = ((2 : ℝ) ^ ((n : ℝ) * δ)) / 2 := by
      dsimp [α]
      rw [div_mul_eq_mul_div, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 2
      dsimp [R', R₀]
      ring
    have hbern : (n : ℝ) * (b - 1) ≤ (2 : ℝ) ^ ((n : ℝ) * δ) := by
      have h1 : (2 : ℝ) ^ ((n : ℝ) * δ) = b ^ n := by
        dsimp [b]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
      rw [h1]
      have h2 := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ b - 1) n
      have h3 : 1 + (b - 1) = b := by ring
      rw [h3] at h2
      linarith
    have harg : -(M n : ℝ) * α n ≤ (n : ℝ) * (-((b - 1) / 2)) := by
      have : (n : ℝ) * ((b - 1) / 2) ≤ (M n : ℝ) * α n := by linarith
      linarith
    calc Real.exp (-(M n : ℝ) * α n)
        ≤ Real.exp ((n : ℝ) * (-((b - 1) / 2))) := Real.exp_le_exp.mpr harg
      _ = (Real.exp (-((b - 1) / 2))) ^ n := Real.exp_natCast_mul n (-((b - 1) / 2))
  let U : ℕ → ℝ := fun n ↦
    (1 / ((n : ℝ) + 2) + Real.sqrt (ηₙ n)) + (Real.sqrt (ηₙ n) + 2 * ηₙ n) +
      (Real.exp (-((b - 1) / 2))) ^ n
  have hU_tendsto : Filter.Tendsto U Filter.atTop (nhds 0) := by
    have ht_inv : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
      have hadd : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop
      exact (tendsto_inv_atTop_zero.comp hadd).congr fun n ↦ (one_div _).symm
    have ht_exp : Filter.Tendsto (fun n : ℕ ↦ (Real.exp (-((b - 1) / 2))) ^ n)
        Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_nonneg _)
        (Real.exp_lt_one_iff.mpr (by linarith))
    rw [show (nhds (0 : ℝ)) = nhds ((0 + 0) + (0 + 2 * 0) + 0) by norm_num]
    exact ((ht_inv.add hsqrtη_tendsto).add
      (hsqrtη_tendsto.add ((tendsto_const_nhds (x := (2 : ℝ))).mul hηₙ_tendsto))).add ht_exp
  have hev_dist : ∀ᶠ n : ℕ in Filter.atTop,
      1 - U n ≤ ∑ z : Fin n → S × X,
        if (1 / (n : ℝ)) *
            (∑ i : Fin n, d l (z i).1 (z i).2 (φ n (f n (fun j ↦ (z j).2)) i)) ≤ D l + ε
        then (PMF.pi (fun _ : Fin n ↦ pSX) z).toReal else 0 := by
    filter_upwards [eventually_ge_atTop 1, hεₙ_tendsto.eventually (Iic_mem_nhds hε)] with n hn hε_le
    let pSXₙ := PMF.pi (fun _ : Fin n ↦ pSX)
    have hsum1 : (∑ z : Fin n → S × X, (pSXₙ z).toReal) = 1 := pSXₙ.sum_toReal_eq_one
    have h1_sub : 1 - (∑ z : Fin n → S × X,
          if (1 / (n : ℝ)) *
              (∑ i : Fin n, d l (z i).1 (z i).2 (φ n (f n (fun j ↦ (z j).2)) i)) ≤ D l + ε
          then (pSXₙ z).toReal else 0) =
        ∑ z : Fin n → S × X,
          if ¬ ((1 / (n : ℝ)) *
              (∑ i : Fin n, d l (z i).1 (z i).2 (φ n (f n (fun j ↦ (z j).2)) i)) ≤ D l + ε)
          then (pSXₙ z).toReal else 0 := by
      rw [show (1 : ℝ) - (∑ z : Fin n → S × X,
            if (1 / (n : ℝ)) *
                (∑ i : Fin n, d l (z i).1 (z i).2 (φ n (f n (fun j ↦ (z j).2)) i)) ≤ D l + ε
            then (pSXₙ z).toReal else 0) =
          (∑ z : Fin n → S × X, (pSXₙ z).toReal) - (∑ z : Fin n → S × X,
            if (1 / (n : ℝ)) *
                (∑ i : Fin n, d l (z i).1 (z i).2 (φ n (f n (fun j ↦ (z j).2)) i)) ≤ D l + ε
            then (pSXₙ z).toReal else 0) by rw [hsum1]]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases hc : (1 / (n : ℝ)) *
          (∑ i : Fin n, d l (z i).1 (z i).2 (φ n (f n (fun j ↦ (z j).2)) i)) ≤ D l + ε
      · have h1 : (if (1 / (n : ℝ)) *
              (∑ i : Fin n, d l (z i).1 (z i).2 (φ n (f n (fun j ↦ (z j).2)) i)) ≤ D l + ε
            then (pSXₙ z).toReal else 0) = (pSXₙ z).toReal :=
          ite_eq_left_iff.mpr fun h ↦ False.elim (h hc)
        have h2 : (if ¬ ((1 / (n : ℝ)) *
              (∑ i : Fin n, d l (z i).1 (z i).2 (φ n (f n (fun j ↦ (z j).2)) i)) ≤ D l + ε)
            then (pSXₙ z).toReal else 0) = 0 :=
          ite_eq_right_iff.mpr fun h ↦ False.elim (h hc)
        rw [h1, h2, sub_self]
      · have h1 : (if (1 / (n : ℝ)) *
              (∑ i : Fin n, d l (z i).1 (z i).2 (φ n (f n (fun j ↦ (z j).2)) i)) ≤ D l + ε
            then (pSXₙ z).toReal else 0) = 0 :=
          ite_eq_right_iff.mpr fun h ↦ False.elim (hc h)
        have h2 : (if ¬ ((1 / (n : ℝ)) *
              (∑ i : Fin n, d l (z i).1 (z i).2 (φ n (f n (fun j ↦ (z j).2)) i)) ≤ D l + ε)
            then (pSXₙ z).toReal else 0) = (pSXₙ z).toReal :=
          ite_eq_left_iff.mpr fun h ↦ False.elim (h hc)
        rw [h1, h2, sub_zero]
    have hfail_le : (∑ z : Fin n → S × X,
          if ¬ ((1 / (n : ℝ)) *
              (∑ i : Fin n, d l (z i).1 (z i).2 (φ n (f n (fun j ↦ (z j).2)) i)) ≤ D l + ε)
          then (pSXₙ z).toReal else 0) ≤
        θₙ n + ηₙ n / θₙ n + Real.exp (-(M n : ℝ) * α n) := by
      refine (le_trans ?_ (hcode n hn))
      rw [← (sxEquiv n S X).sum_comp, ← (bundleEquiv n S X Xhat).sum_comp]
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun x _ ↦ ?_
      change (if ¬ ((1 / (n : ℝ)) * ∑ i : Fin n, d l (s i) (x i) (φ n (f n x) i) ≤ D l + ε)
          then (pSXₙ (fun i ↦ (s i, x i))).toReal else 0) ≤
        ∑ xhat : Fin n → Xhat,
          if ¬ ((dmcExtend n W x xhat).toReal ≤
                (2 : ℝ) ^ ((n : ℝ) * R₀) *
                  (PMF.pi (fun _ : Fin n ↦ channelOutputPMF pX W) xhat).toReal ∧
              ∀ l' : Λ, (1 / (n : ℝ)) * ∑ i : Fin n, d l' (s i) (x i) (xhat i) ≤
                D l' + εₙ n)
          then (pSXₙ (fun i ↦ (s i, x i))).toReal *
            (if φ n (f n x) = xhat then (1 : ℝ) else 0)
          else 0
      have hrhs_eq : (∑ xhat : Fin n → Xhat,
          if ¬ ((dmcExtend n W x xhat).toReal ≤
                (2 : ℝ) ^ ((n : ℝ) * R₀) *
                  (PMF.pi (fun _ : Fin n ↦ channelOutputPMF pX W) xhat).toReal ∧
              ∀ l' : Λ, (1 / (n : ℝ)) * ∑ i : Fin n, d l' (s i) (x i) (xhat i) ≤
                D l' + εₙ n)
          then (pSXₙ (fun i ↦ (s i, x i))).toReal *
            (if φ n (f n x) = xhat then (1 : ℝ) else 0)
          else 0) =
          if ¬ ((dmcExtend n W x (φ n (f n x))).toReal ≤
                (2 : ℝ) ^ ((n : ℝ) * R₀) *
                  (PMF.pi (fun _ : Fin n ↦ channelOutputPMF pX W) (φ n (f n x))).toReal ∧
              ∀ l' : Λ, (1 / (n : ℝ)) * ∑ i : Fin n, d l' (s i) (x i) (φ n (f n x) i) ≤
                D l' + εₙ n)
          then (pSXₙ (fun i ↦ (s i, x i))).toReal else 0 := by
        rw [Finset.sum_eq_single (φ n (f n x))]
        · simp
        · intro xhat _ hxhat
          have hne : φ n (f n x) ≠ xhat := hxhat.symm
          simp only [hne, ↓reduceIte, mul_zero, ite_self]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ _))
      rw [hrhs_eq]
      change (if ¬ ((1 / (n : ℝ)) * ∑ i : Fin n, d l (s i) (x i) (φ n (f n x) i) ≤ D l + ε)
          then (pSXₙ (fun i ↦ (s i, x i))).toReal else 0) ≤ _
      by_cases hfail : ¬ ((1 / (n : ℝ)) * ∑ i : Fin n, d l (s i) (x i) (φ n (f n x) i) ≤ D l + ε)
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hfail)]
        have hnotTyp : ¬ ((dmcExtend n W x (φ n (f n x))).toReal ≤
              (2 : ℝ) ^ ((n : ℝ) * R₀) *
                (PMF.pi (fun _ : Fin n ↦ channelOutputPMF pX W) (φ n (f n x))).toReal ∧
            ∀ l' : Λ, (1 / (n : ℝ)) * ∑ i : Fin n, d l' (s i) (x i) (φ n (f n x) i) ≤
              D l' + εₙ n) := by
          intro hgood
          apply hfail
          have h1 := hgood.2 l
          have h2 : εₙ n ≤ ε := hε_le
          linarith
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hnotTyp)]
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hfail h)]
        split_ifs
        · exact le_rfl
        · exact ENNReal.toReal_nonneg
    have hθ_sum : θₙ n + ηₙ n / θₙ n + Real.exp (-(M n : ℝ) * α n) ≤ U n := by
      dsimp [U]
      linarith [hθ_upper n, hdiv_upper n, hexp_upper n hn]
    linarith
  have h1_sub_U : Filter.Tendsto (fun n : ℕ ↦ 1 - U n) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hU_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1_sub_U tendsto_const_nhds hev_dist ?_
  refine Filter.Eventually.of_forall fun n ↦ ?_
  rw [← (PMF.pi (fun _ : Fin n ↦ pSX)).sum_toReal_eq_one]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact ENNReal.toReal_nonneg

/-- **Operational coding theorem for `sideInfoRD`**: a real rate `R ≥ 0` is achievable with
vanishing distortion exceedance probabilities under `pSX^⊗n` for all `l : Λ` and `ε > 0`
(for `R` in the interior, i.e., `sideInfoRD pSX d D < ENNReal.ofReal R` implies achievability,
and achievability at rate `R` implies `sideInfoRD pSX d D ≤ ENNReal.ofReal R`). -/
theorem sideInfoRD_operational_iff [Fintype S] [Fintype X] [Fintype Xhat] [Finite Λ]
    (pSX : PMF (S × X)) (d : Λ → S → X → Xhat → ℝ) (D : Λ → ℝ) :
    (∀ R : ℝ, sideInfoRD pSX d D < ENNReal.ofReal R →
      ∃ (M : ℕ → ℕ) (f : ∀ n : ℕ, (Fin n → X) → Fin (M n))
        (φ : ∀ n : ℕ, Fin (M n) → (Fin n → Xhat)),
        (∀ n : ℕ, 1 ≤ n → 1 ≤ M n) ∧
        (∀ᶠ n : ℕ in Filter.atTop, Real.logb 2 (M n : ℝ) / (n : ℝ) ≤ R) ∧
        (∀ (l : Λ) (ε : ℝ), 0 < ε →
          Filter.Tendsto (fun n : ℕ ↦
            ∑ z : Fin n → S × X,
              if (1 / (n : ℝ)) *
                  (∑ i : Fin n, d l (z i).1 (z i).2 (φ n (f n (fun j ↦ (z j).2)) i)) ≤ D l + ε
              then (PMF.pi (fun _ : Fin n ↦ pSX) z).toReal else 0)
            Filter.atTop (nhds 1))) ∧
    (∀ (R : ℝ) (M : ℕ → ℕ) (f : ∀ n : ℕ, (Fin n → X) → Fin (M n))
        (φ : ∀ n : ℕ, Fin (M n) → (Fin n → Xhat)),
      (∀ n : ℕ, 1 ≤ n → 1 ≤ M n) →
      (∀ᶠ n : ℕ in Filter.atTop, Real.logb 2 (M n : ℝ) / (n : ℝ) ≤ R) →
      (∀ (l : Λ) (ε : ℝ), 0 < ε →
        Filter.Tendsto (fun n : ℕ ↦
          ∑ z : Fin n → S × X,
            if (1 / (n : ℝ)) *
                (∑ i : Fin n, d l (z i).1 (z i).2 (φ n (f n (fun j ↦ (z j).2)) i)) ≤ D l + ε
            then (PMF.pi (fun _ : Fin n ↦ pSX) z).toReal else 0)
          Filter.atTop (nhds 1)) →
      sideInfoRD pSX d D ≤ ENNReal.ofReal R) := by
  refine ⟨fun R hR ↦ ?_, fun R M f φ hM hrate hdist ↦
    sideInfoRD_le_of_eventually_rate_le pSX d D R M hM f φ hrate hdist⟩
  obtain ⟨R', M, f, φ, hR'_lt, hM_bounds, hdist⟩ := sideInfoRD_direct pSX d D R hR
  refine ⟨M, f, φ, fun n hn ↦ (hM_bounds n hn).1, ?_, hdist⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM_ge1 : (1 : ℝ) ≤ (M n : ℝ) := by exact_mod_cast (hM_bounds n hn).1
  have hM_pos : (0 : ℝ) < (M n : ℝ) := by linarith
  have hlog_le : Real.log (M n : ℝ) ≤ ((n : ℝ) * R') * Real.log 2 := by
    have h1 := Real.log_le_log hM_pos (hM_bounds n hn).2
    rwa [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h1
  have hlogb_le : Real.logb 2 (M n : ℝ) ≤ (n : ℝ) * R' := by
    rw [Real.logb]
    exact (div_le_iff₀ hlog2).mpr hlog_le
  have hdiv : Real.logb 2 (M n : ℝ) / (n : ℝ) ≤ R' :=
    (div_le_iff₀ hn_pos).mpr (by linarith)
  exact hdiv.trans hR'_lt.le

end TypicalityAndRandomCoding

end InformationTheory

end
