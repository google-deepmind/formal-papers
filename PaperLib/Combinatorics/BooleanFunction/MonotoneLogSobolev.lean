module

public import PaperLib.Combinatorics.BooleanFunction.ProductMeasure

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Monotone $p$-Biased Log-Sobolev Inequality

Two-point strict entropy concavity and the Bollobás–Leader monotone $p$-biased logarithmic Sobolev
inequality on finite Boolean hypercubes $\mathcal{P}(X)$:

1. **Two-point strict concavity inequality**: for $p \in (0, 1)$ and $0 \le a \le b$,
   $-((1 - p)a + pb)\log((1 - p)a + pb) \le (1 - p)(-a\log a) + p(-b\log b) - p\log p\,(b - a)$,
   with equality if and only if $a = 0$ or $a = b$ (`BooleanFunction.two_point_neg_mul_log_le`,
   `BooleanFunction.two_point_neg_mul_log_eq_iff`).
2. **Monotone $p$-biased log-Sobolev inequality and rigidity**: for an upper set
   $\mathcal{F} \subseteq \mathcal{P}(X)$ and $p \in (0, 1)$,
   $-\mu_p(\mathcal{F})\log \mu_p(\mathcal{F}) \le (-\log p)\,p\,I_p(\mathcal{F})$, with equality
   if and only if $\mathcal{F} = \emptyset$ or $\mathcal{F} = \mathcal{U}_S$ is a principal filter
   (`BooleanFunction.neg_mul_log_le_neg_log_mul_pBiasedTotalInf`,
   `BooleanFunction.neg_mul_log_eq_neg_log_mul_pBiasedTotalInf_iff`), together with the
   non-monotone sharpness witness `BooleanFunction.exists_not_neg_mul_log_le_fin_two`.

## Main declarations

- `BooleanFunction.two_point_neg_mul_log_le`,
  `BooleanFunction.two_point_neg_mul_log_eq_iff`
- `BooleanFunction.neg_mul_log_le_neg_log_mul_pBiasedTotalInf`,
  `BooleanFunction.neg_mul_log_eq_neg_log_mul_pBiasedTotalInf_iff`
- `BooleanFunction.exists_not_neg_mul_log_le_fin_two`

## References

* Yongjiang Wu, Lihua Feng, *Random partition for Tokushige's $r$-wise intersecting conjecture*,
  arXiv:2606.31075 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace BooleanFunction

/-! ### Two-Point Entropy Concavity -/

section TwoPointEntropy

private lemma two_point_neg_mul_log_eq_of_zero {p b : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    -((1 - p) * 0 + p * b) * Real.log ((1 - p) * 0 + p * b) =
      (1 - p) * (-0 * Real.log 0) + p * (-b * Real.log b) - p * Real.log p * (b - 0) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · simp only [mul_zero, zero_add, neg_zero, sub_zero]
    rw [Real.log_mul hp.1.ne' hb]
    ring

private lemma two_point_neg_mul_log_eq_of_eq (p b : ℝ) :
    -((1 - p) * b + p * b) * Real.log ((1 - p) * b + p * b) =
      (1 - p) * (-b * Real.log b) + p * (-b * Real.log b) - p * Real.log p * (b - b) := by
  have hComb : (1 - p) * b + p * b = b := by ring
  rw [hComb]
  ring

private lemma two_point_neg_mul_log_lt {p a b : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (ha0 : 0 < a) (hab : a < b) :
    -((1 - p) * a + p * b) * Real.log ((1 - p) * a + p * b) <
      (1 - p) * (-a * Real.log a) + p * (-b * Real.log b) - p * Real.log p * (b - a) := by
  have hb0 : 0 < b := ha0.trans hab
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  let F : ℝ → ℝ := fun x ↦
    (1 - p) * (-x * Real.log x) + p * (-b * Real.log b) - p * Real.log p * (b - x) +
      ((1 - p) * x + p * b) * Real.log ((1 - p) * x + p * b)
  let F' : ℝ → ℝ := fun x ↦
    (1 - p) * (Real.log ((1 - p) * x + p * b) - Real.log x) + p * Real.log p
  have hF0 : F 0 = 0 := by
    dsimp only [F]
    have hEq := two_point_neg_mul_log_eq_of_zero hp (b := b)
    linarith
  have hFb : F b = 0 := by
    dsimp only [F]
    have hEq := two_point_neg_mul_log_eq_of_eq p b
    linarith
  have hCont : Continuous F := by
    have h1 : Continuous (fun x : ℝ ↦ (1 - p) * (-x * Real.log x)) := by
      rw [show (fun x : ℝ ↦ (1 - p) * (-x * Real.log x)) =
          fun x : ℝ ↦ (1 - p) * -(x * Real.log x) from funext fun _ ↦ by ring]
      exact continuous_const.mul Real.continuous_mul_log.fun_neg
    have h2 : Continuous (fun x : ℝ ↦ p * (-b * Real.log b)) := continuous_const
    have h3 : Continuous (fun x : ℝ ↦ p * Real.log p * (b - x)) :=
      continuous_const.mul (continuous_const.sub continuous_id)
    have h4 : Continuous (fun x : ℝ ↦ ((1 - p) * x + p * b) * Real.log ((1 - p) * x + p * b)) :=
      Real.continuous_mul_log.comp ((continuous_const.mul continuous_id).add continuous_const)
    exact ((h1.add h2).sub h3).add h4
  have hDeriv : ∀ x : ℝ, 0 < x → HasDerivAt F (F' x) x := fun x hx ↦ by
    have hMixPos : 0 < (1 - p) * x + p * b :=
      add_pos (mul_pos h1p hx) (mul_pos hp.1 hb0)
    have hd1 : HasDerivAt (fun t : ℝ ↦ (1 - p) * (-t * Real.log t))
        ((1 - p) * -(Real.log x + 1)) x := by
      rw [show (fun t : ℝ ↦ (1 - p) * (-t * Real.log t)) =
          fun t : ℝ ↦ (1 - p) * -(t * Real.log t) from funext fun _ ↦ by ring]
      exact (Real.hasDerivAt_mul_log hx.ne').neg.const_mul (1 - p)
    have hd2 : HasDerivAt (fun t : ℝ ↦ p * (-b * Real.log b)) 0 x :=
      hasDerivAt_const x _
    have hd3 : HasDerivAt (fun t : ℝ ↦ p * Real.log p * (b - t))
        (p * Real.log p * (-1)) x :=
      ((hasDerivAt_id x).const_sub b).const_mul (p * Real.log p)
    have hd4 : HasDerivAt (fun t : ℝ ↦ ((1 - p) * t + p * b) * Real.log ((1 - p) * t + p * b))
        ((Real.log ((1 - p) * x + p * b) + 1) * (1 - p)) x := by
      have hInner : HasDerivAt (fun t : ℝ ↦ (1 - p) * t + p * b) (1 - p) x := by
        simpa using ((hasDerivAt_id x).const_mul (1 - p)).add_const (p * b)
      exact (Real.hasDerivAt_mul_log hMixPos.ne').comp x hInner
    exact (((hd1.add hd2).sub hd3).add hd4).congr_deriv (by dsimp only [F']; ring)
  obtain ⟨c₁, hc₁, hSlope₁⟩ := exists_hasDerivAt_eq_slope F F' ha0 hCont.continuousOn
    (fun x hx ↦ hDeriv x hx.1)
  obtain ⟨c₂, hc₂, hSlope₂⟩ := exists_hasDerivAt_eq_slope F F' hab hCont.continuousOn
    (fun x hx ↦ hDeriv x (ha0.trans hx.1))
  have hc₁₂ : c₁ < c₂ := hc₁.2.trans hc₂.1
  have hLogRatio : ∀ x : ℝ, 0 < x →
      Real.log ((1 - p) * x + p * b) - Real.log x = Real.log ((1 - p) + p * b / x) := fun x hx ↦ by
    have hPos : 0 < (1 - p) * x + p * b := add_pos (mul_pos h1p hx) (mul_pos hp.1 hb0)
    rw [← Real.log_div hPos.ne' hx.ne', add_div, mul_div_cancel_right₀ _ hx.ne']
  have hDec : F' c₂ < F' c₁ := by
    dsimp only [F']
    rw [hLogRatio c₂ (ha0.trans hc₂.1), hLogRatio c₁ hc₁.1]
    have hDivLt : p * b / c₂ < p * b / c₁ :=
      div_lt_div_of_pos_left (mul_pos hp.1 hb0) hc₁.1 hc₁₂
    have hPos₂ : 0 < (1 - p) + p * b / c₂ :=
      add_pos h1p (div_pos (mul_pos hp.1 hb0) (ha0.trans hc₂.1))
    have hLogLt : Real.log ((1 - p) + p * b / c₂) < Real.log ((1 - p) + p * b / c₁) :=
      Real.log_lt_log hPos₂ (by linarith)
    linarith [mul_lt_mul_of_pos_left hLogLt h1p]
  rw [hSlope₁, hSlope₂, hF0, hFb, sub_zero, sub_zero, zero_sub] at hDec
  have hFaPos : 0 < F a := by
    by_contra! hFaLe
    have hL : F a / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg hFaLe ha0.le
    have hR : 0 ≤ -F a / (b - a) := div_nonneg (neg_nonneg.mpr hFaLe) (sub_pos.mpr hab).le
    linarith
  dsimp only [F] at hFaPos
  linarith

/-- **Two-point strict concavity inequality**: for $p \in (0, 1)$ and $0 \le a \le b$,
$-((1 - p)a + pb)\log((1 - p)a + pb) \le (1 - p)(-a\log a) + p(-b\log b) - p\log p\,(b - a)$. -/
theorem two_point_neg_mul_log_le {p a b : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (ha0 : 0 ≤ a) (hab : a ≤ b) :
    -((1 - p) * a + p * b) * Real.log ((1 - p) * a + p * b) ≤
      (1 - p) * (-a * Real.log a) + p * (-b * Real.log b) - p * Real.log p * (b - a) := by
  rcases ha0.eq_or_lt with rfl | haPos
  · exact (two_point_neg_mul_log_eq_of_zero hp).le
  · rcases hab.eq_or_lt with rfl | habLt
    · exact (two_point_neg_mul_log_eq_of_eq p a).le
    · exact (two_point_neg_mul_log_lt hp haPos habLt).le

/-- **Equality characterization for two-point entropy concavity**: for $p \in (0, 1)$ and
$0 \le a \le b$, equality holds in `BooleanFunction.two_point_neg_mul_log_le` if and only if
$a = 0$ or $a = b$. -/
theorem two_point_neg_mul_log_eq_iff {p a b : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (ha0 : 0 ≤ a) (hab : a ≤ b) :
    -((1 - p) * a + p * b) * Real.log ((1 - p) * a + p * b) =
      (1 - p) * (-a * Real.log a) + p * (-b * Real.log b) - p * Real.log p * (b - a) ↔
      a = 0 ∨ a = b := by
  refine ⟨fun hEq ↦ ?_, ?_⟩
  · rcases ha0.eq_or_lt with rfl | haPos
    · exact Or.inl rfl
    · rcases hab.eq_or_lt with rfl | habLt
      · exact Or.inr rfl
      · exact absurd hEq (two_point_neg_mul_log_lt hp haPos habLt).ne
  · rintro (rfl | rfl)
    · exact two_point_neg_mul_log_eq_of_zero hp
    · exact two_point_neg_mul_log_eq_of_eq p a

end TwoPointEntropy

/-! ### Coordinate Slicing and Monotone Log-Sobolev Inequality -/

section CoordinateSlicing

universe u

private def slice0 {X : Type*} (x₀ : X) (ℱ : Set (Finset X)) : Set (Finset {x : X // x ≠ x₀}) :=
  {B | B.map (Function.Embedding.subtype _) ∈ ℱ}

private def slice1 {X : Type*} [DecidableEq X] (x₀ : X) (ℱ : Set (Finset X)) :
    Set (Finset {x : X // x ≠ x₀}) :=
  {B | insert x₀ (B.map (Function.Embedding.subtype _)) ∈ ℱ}

private lemma notMem_map_subtype_ne {X : Type*} (x₀ : X) (B : Finset {x : X // x ≠ x₀}) :
    x₀ ∉ B.map (Function.Embedding.subtype _) := by
  intro hMem
  rcases Finset.mem_map.mp hMem with ⟨⟨x, hx⟩, _, hEq⟩
  exact hx hEq

private lemma map_subtype_subtype_ne {X : Type*} [DecidableEq X] (x₀ : X) (A : Finset X) :
    (A.subtype (· ≠ x₀)).map (Function.Embedding.subtype _) = A.erase x₀ := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_map.mp hx with ⟨⟨y, hy⟩, hyA, rfl⟩
    exact Finset.mem_erase.mpr ⟨hy, Finset.mem_subtype.mp hyA⟩
  · intro hx
    rcases Finset.mem_erase.mp hx with ⟨hx0, hxA⟩
    exact Finset.mem_map.mpr ⟨⟨x, hx0⟩, Finset.mem_subtype.mpr hxA, rfl⟩

private lemma subtype_map_subtype_ne {X : Type*} [DecidableEq X] (x₀ : X)
    (B : Finset {x : X // x ≠ x₀}) :
    (B.map (Function.Embedding.subtype _)).subtype (· ≠ x₀) = B := by
  ext ⟨x, hx⟩
  rw [Finset.mem_subtype]
  refine ⟨fun h ↦ ?_, fun h ↦ Finset.mem_map_of_mem _ h⟩
  rcases Finset.mem_map.mp h with ⟨⟨y, hy⟩, hyB, rfl⟩
  exact hyB

private lemma subtype_insert_map_subtype_ne {X : Type*} [DecidableEq X] (x₀ : X)
    (B : Finset {x : X // x ≠ x₀}) :
    (insert x₀ (B.map (Function.Embedding.subtype _))).subtype (· ≠ x₀) = B := by
  ext ⟨x, hx⟩
  rw [Finset.mem_subtype, Finset.mem_insert]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr (Finset.mem_map_of_mem _ h)⟩
  rcases h with hEq | hMap
  · exact absurd hEq hx
  · rcases Finset.mem_map.mp hMap with ⟨⟨y, hy⟩, hyB, rfl⟩
    exact hyB

private def sliceEquiv {X : Type*} [DecidableEq X] (x₀ : X) :
    Bool × Finset {x : X // x ≠ x₀} ≃ Finset X where
  toFun q := if q.1 then insert x₀ (q.2.map (Function.Embedding.subtype _))
    else q.2.map (Function.Embedding.subtype _)
  invFun A := (decide (x₀ ∈ A), A.subtype (· ≠ x₀))
  left_inv := fun ⟨b, B⟩ ↦ by
    cases b
    · refine Prod.ext ?_ (subtype_map_subtype_ne x₀ B)
      dsimp only
      exact decide_eq_false (notMem_map_subtype_ne x₀ B)
    · refine Prod.ext ?_ (subtype_insert_map_subtype_ne x₀ B)
      dsimp only
      exact decide_eq_true (Finset.mem_insert_self x₀ _)
  right_inv A := by
    dsimp only
    by_cases hx : x₀ ∈ A
    · rw [decide_eq_true hx]
      simp only [↓reduceIte, map_subtype_subtype_ne, Finset.insert_erase hx]
    · rw [decide_eq_false hx]
      simp only [Bool.false_eq_true, ↓reduceIte, map_subtype_subtype_ne,
        Finset.erase_eq_of_notMem hx]

private lemma isUpperSet_slice0 {X : Type*} (x₀ : X) {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ) :
    IsUpperSet (slice0 x₀ ℱ) :=
  fun _ _ hSub hMem ↦ hℱ (Finset.map_subset_map.mpr hSub) hMem

private lemma isUpperSet_slice1 {X : Type*} [DecidableEq X] (x₀ : X) {ℱ : Set (Finset X)}
    (hℱ : IsUpperSet ℱ) : IsUpperSet (slice1 x₀ ℱ) :=
  fun _ _ hSub hMem ↦ hℱ (Finset.insert_subset_insert x₀ (Finset.map_subset_map.mpr hSub)) hMem

private lemma slice0_subset_slice1 {X : Type*} [DecidableEq X] (x₀ : X) {ℱ : Set (Finset X)}
    (hℱ : IsUpperSet ℱ) : slice0 x₀ ℱ ⊆ slice1 x₀ ℱ :=
  fun _ hB ↦ hℱ (Finset.subset_insert x₀ _) hB

private lemma card_subtype_ne_add_one {X : Type*} [Fintype X] [DecidableEq X] (x₀ : X) :
    Fintype.card {x : X // x ≠ x₀} + 1 = Fintype.card X := by
  rw [Fintype.card_subtype, show Finset.univ.filter (· ≠ x₀) = Finset.univ.erase x₀ by
    ext x; simp [and_comm], Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ]
  have hPos : 1 ≤ Fintype.card X := Fintype.card_pos_iff.mpr ⟨x₀⟩
  omega

private lemma pBiasedWeight_map_subtype {X : Type*} [Fintype X] [DecidableEq X] (p : ℝ) (x₀ : X)
    (B : Finset {x : X // x ≠ x₀}) :
    pBiasedWeight p (B.map (Function.Embedding.subtype _)) = (1 - p) * pBiasedWeight p B := by
  have hCard := card_subtype_ne_add_one x₀
  have hLe : B.card ≤ Fintype.card {x : X // x ≠ x₀} := Finset.card_le_univ B
  rw [pBiasedWeight_def, pBiasedWeight_def, Finset.card_map,
    show Fintype.card X - B.card = Fintype.card {x : X // x ≠ x₀} - B.card + 1 by omega, pow_succ]
  ring

private lemma pBiasedWeight_insert_map_subtype {X : Type*} [Fintype X] [DecidableEq X] (p : ℝ)
    (x₀ : X) (B : Finset {x : X // x ≠ x₀}) :
    pBiasedWeight p (insert x₀ (B.map (Function.Embedding.subtype _))) =
      p * pBiasedWeight p B := by
  have hCard := card_subtype_ne_add_one x₀
  rw [pBiasedWeight_def, pBiasedWeight_def,
    Finset.card_insert_of_notMem (notMem_map_subtype_ne x₀ B), Finset.card_map,
    show Fintype.card X - (B.card + 1) = Fintype.card {x : X // x ≠ x₀} - B.card by omega,
    pow_succ]
  ring

private lemma pBiasedMeasure_eq_slice {X : Type*} [Fintype X] [DecidableEq X] (p : ℝ) (x₀ : X)
    (ℱ : Set (Finset X)) :
    pBiasedMeasure p ℱ =
      (1 - p) * pBiasedMeasure p (slice0 x₀ ℱ) + p * pBiasedMeasure p (slice1 x₀ ℱ) := by
  classical
  rw [pBiasedMeasure_def, pBiasedMeasure_def, pBiasedMeasure_def,
    ← Fintype.sum_equiv (sliceEquiv x₀) _ (fun A ↦ if A ∈ ℱ then pBiasedWeight p A else 0)
      (fun _ ↦ rfl),
    Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  simp only [sliceEquiv, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte,
    pBiasedWeight_map_subtype, pBiasedWeight_insert_map_subtype, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun B _ ↦ ?_
    by_cases hB : B ∈ slice0 x₀ ℱ
    · simp [hB, show B.map (Function.Embedding.subtype _) ∈ ℱ from hB]
    · simp [hB, show B.map (Function.Embedding.subtype _) ∉ ℱ from hB]
  · refine Finset.sum_congr rfl fun B _ ↦ ?_
    by_cases hB : B ∈ slice1 x₀ ℱ
    · simp [hB, show insert x₀ (B.map (Function.Embedding.subtype _)) ∈ ℱ from hB]
    · simp [hB, show insert x₀ (B.map (Function.Embedding.subtype _)) ∉ ℱ from hB]

private lemma pBiasedMeasure_sdiff_of_subset {Z : Type*} [Fintype Z] (p : ℝ)
    {𝒢₁ 𝒢₂ : Set (Finset Z)} (hSub : 𝒢₁ ⊆ 𝒢₂) :
    pBiasedMeasure p (𝒢₂ \ 𝒢₁) = pBiasedMeasure p 𝒢₂ - pBiasedMeasure p 𝒢₁ := by
  have hU : (𝒢₂ \ 𝒢₁) ∪ 𝒢₁ = 𝒢₂ := Set.sdiff_union_of_subset hSub
  have hI : (𝒢₂ \ 𝒢₁) ∩ 𝒢₁ = ∅ := Set.sdiff_inter_self
  have hAdd := pBiasedMeasure_union_add_inter p (𝒢₂ \ 𝒢₁) 𝒢₁
  rw [hU, hI, pBiasedMeasure_empty, add_zero] at hAdd
  linarith

private lemma pBiasedCoordInf_self_eq_slice {X : Type*} [Fintype X] [DecidableEq X] (p : ℝ)
    (x₀ : X) {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ) :
    pBiasedCoordInf p x₀ ℱ = pBiasedMeasure p (slice1 x₀ ℱ) - pBiasedMeasure p (slice0 x₀ ℱ) := by
  rw [pBiasedCoordInf_upperSet_eq hℱ, pBiasedMeasure_eq_slice p x₀]
  have h0 : slice0 x₀ {A : Finset X | insert x₀ A ∈ ℱ ∧ A.erase x₀ ∉ ℱ} =
      slice1 x₀ ℱ \ slice0 x₀ ℱ := by
    ext B
    simp only [slice0, slice1, Set.mem_ofPred_eq, Set.mem_sdiff,
      Finset.erase_eq_of_notMem (notMem_map_subtype_ne x₀ B)]
  have h1 : slice1 x₀ {A : Finset X | insert x₀ A ∈ ℱ ∧ A.erase x₀ ∉ ℱ} =
      slice1 x₀ ℱ \ slice0 x₀ ℱ := by
    ext B
    simp only [slice0, slice1, Set.mem_ofPred_eq, Set.mem_sdiff, Finset.insert_idem,
      Finset.erase_insert (notMem_map_subtype_ne x₀ B)]
  rw [h0, h1, pBiasedMeasure_sdiff_of_subset p (slice0_subset_slice1 x₀ hℱ)]
  ring

private lemma map_subtype_insert {X : Type*} [DecidableEq X] (x₀ : X)
    (y : {x : X // x ≠ x₀}) (B : Finset {x : X // x ≠ x₀}) :
    (insert y B).map (Function.Embedding.subtype _) =
      insert y.val (B.map (Function.Embedding.subtype _)) := by
  classical
  ext x
  simp only [Finset.mem_map, Finset.mem_insert, Function.Embedding.coe_subtype, Subtype.exists]
  constructor
  · rintro ⟨z, hz, hzx | hzB, rfl⟩
    · exact Or.inl (congrArg Subtype.val hzx)
    · exact Or.inr ⟨z, hz, hzB, rfl⟩
  · rintro (rfl | ⟨z, hz, hzB, rfl⟩)
    · exact ⟨y.val, y.property, Or.inl rfl, rfl⟩
    · exact ⟨z, hz, Or.inr hzB, rfl⟩

private lemma map_subtype_erase {X : Type*} [DecidableEq X] (x₀ : X)
    (y : {x : X // x ≠ x₀}) (B : Finset {x : X // x ≠ x₀}) :
    (B.erase y).map (Function.Embedding.subtype _) =
      (B.map (Function.Embedding.subtype _)).erase y.val := by
  classical
  ext x
  simp only [Finset.mem_map, Finset.mem_erase, Function.Embedding.coe_subtype, Subtype.exists]
  constructor
  · rintro ⟨z, hz, ⟨hzy, hzB⟩, rfl⟩
    exact ⟨fun hEq ↦ hzy (Subtype.ext hEq), z, hz, hzB, rfl⟩
  · rintro ⟨hxy, z, hz, hzB, rfl⟩
    exact ⟨z, hz, ⟨fun hEq ↦ hxy (congrArg Subtype.val hEq), hzB⟩, rfl⟩

private lemma erase_insert_ne {X : Type*} [DecidableEq X] {x₀ y : X} (hy : y ≠ x₀)
    (s : Finset X) : (insert x₀ s).erase y = insert x₀ (s.erase y) := by
  ext z
  by_cases hzy : z = y <;> by_cases hzx : z = x₀ <;> simp_all

private lemma pBiasedCoordInf_ne_eq_slice {X : Type*} [Fintype X] [DecidableEq X] (p : ℝ)
    (x₀ : X) (y : {x : X // x ≠ x₀}) (ℱ : Set (Finset X)) :
    pBiasedCoordInf p y.val ℱ =
      (1 - p) * pBiasedCoordInf p y (slice0 x₀ ℱ) +
        p * pBiasedCoordInf p y (slice1 x₀ ℱ) := by
  classical
  rw [pBiasedCoordInf_def, pBiasedCoordInf_def, pBiasedCoordInf_def, pBiasedMeasure_eq_slice p x₀]
  congr 2
  · congr 1
    ext B
    simp only [slice0, Set.mem_ofPred_eq, map_subtype_insert, map_subtype_erase]
  · congr 1
    ext B
    simp only [slice1, Set.mem_ofPred_eq, map_subtype_insert, map_subtype_erase,
      Finset.insert_comm y.val x₀, erase_insert_ne y.property]

private lemma pBiasedTotalInf_eq_slice {X : Type*} [Fintype X] [DecidableEq X] (p : ℝ) (x₀ : X)
    {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ) :
    pBiasedTotalInf p ℱ =
      (1 - p) * pBiasedTotalInf p (slice0 x₀ ℱ) + p * pBiasedTotalInf p (slice1 x₀ ℱ) +
        (pBiasedMeasure p (slice1 x₀ ℱ) - pBiasedMeasure p (slice0 x₀ ℱ)) := by
  rw [pBiasedTotalInf_def, pBiasedTotalInf_def, pBiasedTotalInf_def,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀),
    pBiasedCoordInf_self_eq_slice p x₀ hℱ]
  have hRest : ∑ x ∈ Finset.univ.erase x₀, pBiasedCoordInf p x ℱ =
      ∑ y : {x : X // x ≠ x₀}, pBiasedCoordInf p y.val ℱ :=
    Finset.sum_subtype (Finset.univ.erase x₀) (p := (· ≠ x₀))
      (fun x ↦ by simp) (fun x ↦ pBiasedCoordInf p x ℱ)
  rw [hRest, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp_rw [pBiasedCoordInf_ne_eq_slice p x₀ _ ℱ]
  ring

private lemma pBiasedMeasure_eq_zero_iff {Z : Type*} [Fintype Z] {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (𝒢 : Set (Finset Z)) :
    pBiasedMeasure p 𝒢 = 0 ↔ 𝒢 = ∅ := by
  refine ⟨fun hZero ↦ Set.eq_empty_iff_forall_notMem.mpr fun A hA ↦ ?_, fun hE ↦ by simp [hE]⟩
  have hPos : 0 < pBiasedWeight p A := pBiasedWeight_pos hp A
  have hLe : pBiasedWeight p A ≤ pBiasedMeasure p 𝒢 := by
    rw [← pBiasedMeasure_singleton p A]
    exact pBiasedMeasure_mono ⟨hp.1.le, hp.2.le⟩ (Set.singleton_subset_iff.mpr hA)
  linarith

private lemma eq_of_subset_of_pBiasedMeasure_eq {Z : Type*} [Fintype Z] {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) {𝒢₁ 𝒢₂ : Set (Finset Z)} (hSub : 𝒢₁ ⊆ 𝒢₂)
    (hEq : pBiasedMeasure p 𝒢₁ = pBiasedMeasure p 𝒢₂) : 𝒢₁ = 𝒢₂ := by
  have hDiff : pBiasedMeasure p (𝒢₂ \ 𝒢₁) = 0 := by
    rw [pBiasedMeasure_sdiff_of_subset p hSub, hEq, sub_self]
  have hEmpty : 𝒢₂ \ 𝒢₁ = ∅ := (pBiasedMeasure_eq_zero_iff hp _).mp hDiff
  exact hSub.antisymm fun A hA₂ ↦ by_contra fun hA₁ ↦ hEmpty.subset ⟨hA₂, hA₁⟩

private lemma mem_iff_slice {X : Type*} [DecidableEq X] (x₀ : X) (ℱ : Set (Finset X))
    (A : Finset X) :
    A ∈ ℱ ↔ (if x₀ ∈ A then A.subtype (· ≠ x₀) ∈ slice1 x₀ ℱ
      else A.subtype (· ≠ x₀) ∈ slice0 x₀ ℱ) := by
  by_cases hx : x₀ ∈ A
  · simp only [hx, ↓reduceIte, slice1, Set.mem_ofPred_eq, map_subtype_subtype_ne,
      Finset.insert_erase hx]
  · simp only [hx, ↓reduceIte, slice0, Set.mem_ofPred_eq, map_subtype_subtype_ne,
      Finset.erase_eq_of_notMem hx]

private lemma subset_subtype_iff_map_subset {X : Type*} [DecidableEq X] (x₀ : X)
    (T : Finset {x : X // x ≠ x₀}) (A : Finset X) :
    T ⊆ A.subtype (· ≠ x₀) ↔ T.map (Function.Embedding.subtype _) ⊆ A := by
  rw [Finset.subset_iff, Finset.subset_iff]
  constructor
  · intro h x hx
    rcases Finset.mem_map.mp hx with ⟨y, hyT, rfl⟩
    exact Finset.mem_subtype.mp (h hyT)
  · intro h y hyT
    exact Finset.mem_subtype.mpr (h (Finset.mem_map_of_mem _ hyT))

/-- **Monotone $p$-biased log-Sobolev (Bollobás–Leader) inequality**: for every finite ground type
$X$, upward-closed set family $\mathcal{F} \subseteq \mathcal{P}(X)$, and $p \in (0, 1)$,
$-\mu_p(\mathcal{F}) \log \mu_p(\mathcal{F}) \le (-\log p)\,p\,I_p(\mathcal{F})$. -/
theorem neg_mul_log_le_neg_log_mul_pBiasedTotalInf {X : Type u} [Fintype X]
    {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    -pBiasedMeasure p ℱ * Real.log (pBiasedMeasure p ℱ) ≤
      (-Real.log p) * p * pBiasedTotalInf p ℱ := by
  suffices hCard : ∀ (n : ℕ) {Z : Type u} [Fintype Z], Fintype.card Z = n →
      ∀ {𝒢 : Set (Finset Z)}, IsUpperSet 𝒢 →
        -pBiasedMeasure p 𝒢 * Real.log (pBiasedMeasure p 𝒢) ≤
          (-Real.log p) * p * pBiasedTotalInf p 𝒢 from
    hCard (Fintype.card X) rfl hℱ
  intro n
  induction n with
  | zero =>
    intro Z _ hZ 𝒢 _
    have hEmptyZ : IsEmpty Z := Fintype.card_eq_zero_iff.mp hZ
    have hInf : pBiasedTotalInf p 𝒢 = 0 := by
      rw [pBiasedTotalInf_def]
      exact Finset.sum_eq_zero fun z _ ↦ isEmptyElim z
    by_cases hMem : (∅ : Finset Z) ∈ 𝒢
    · have hUniv : 𝒢 = Set.univ :=
        Set.eq_univ_of_forall fun A ↦ Finset.eq_empty_of_isEmpty A ▸ hMem
      rw [hInf, hUniv, pBiasedMeasure_univ]
      simp
    · have hEmp : 𝒢 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun A ↦
        Finset.eq_empty_of_isEmpty A ▸ hMem
      rw [hInf, hEmp, pBiasedMeasure_empty]
      simp
  | succ n ih =>
    intro Z _ hZ 𝒢 h𝒢
    classical
    obtain ⟨x₀⟩ : Nonempty Z := Fintype.card_pos_iff.mp (by omega)
    have hCardY : Fintype.card {x : Z // x ≠ x₀} = n := by
      have := card_subtype_ne_add_one x₀; omega
    have h0 := isUpperSet_slice0 x₀ h𝒢
    have h1 := isUpperSet_slice1 x₀ h𝒢
    have hSub := slice0_subset_slice1 x₀ h𝒢
    have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2.le⟩
    have ha0 : 0 ≤ pBiasedMeasure p (slice0 x₀ 𝒢) := pBiasedMeasure_nonneg hpIcc _
    have hab : pBiasedMeasure p (slice0 x₀ 𝒢) ≤ pBiasedMeasure p (slice1 x₀ 𝒢) :=
      pBiasedMeasure_mono hpIcc hSub
    have ih0 := ih hCardY h0
    have ih1 := ih hCardY h1
    have h2pt := two_point_neg_mul_log_le hp ha0 hab
    rw [pBiasedMeasure_eq_slice p x₀ 𝒢, pBiasedTotalInf_eq_slice p x₀ h𝒢]
    have h1p : 0 < 1 - p := sub_pos.mpr hp.2
    linarith [mul_le_mul_of_nonneg_left ih0 h1p.le, mul_le_mul_of_nonneg_left ih1 hp.1.le]

private lemma neg_mul_log_eq_neg_log_mul_pBiasedTotalInf_principalUpper {X : Type*} [Fintype X]
    (p : ℝ) (S : Finset X) :
    -pBiasedMeasure p (principalUpper S) * Real.log (pBiasedMeasure p (principalUpper S)) =
      (-Real.log p) * p * pBiasedTotalInf p (principalUpper S) := by
  rw [pBiasedMeasure_principalUpper, pBiasedTotalInf_principalUpper, Real.log_pow]
  cases S.card with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ']
    ring

/-- **Equality rigidity for the monotone $p$-biased log-Sobolev inequality**: for an upward-closed
family $\mathcal{F} \subseteq \mathcal{P}(X)$ and $p \in (0, 1)$, equality holds in
`BooleanFunction.neg_mul_log_le_neg_log_mul_pBiasedTotalInf` if and only if
$\mathcal{F} = \emptyset$ or $\mathcal{F} = \mathcal{U}_S$ for some $S \subseteq X$. -/
theorem neg_mul_log_eq_neg_log_mul_pBiasedTotalInf_iff {X : Type u} [Fintype X]
    {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    -pBiasedMeasure p ℱ * Real.log (pBiasedMeasure p ℱ) =
      (-Real.log p) * p * pBiasedTotalInf p ℱ ↔
      ℱ = ∅ ∨ ∃ S : Finset X, ℱ = principalUpper S := by
  refine ⟨?_, ?_⟩
  · suffices hCard : ∀ (n : ℕ) {Z : Type u} [Fintype Z], Fintype.card Z = n →
        ∀ {𝒢 : Set (Finset Z)}, IsUpperSet 𝒢 →
          -pBiasedMeasure p 𝒢 * Real.log (pBiasedMeasure p 𝒢) =
            (-Real.log p) * p * pBiasedTotalInf p 𝒢 →
          𝒢 = ∅ ∨ ∃ S : Finset Z, 𝒢 = principalUpper S from
      hCard (Fintype.card X) rfl hℱ
    intro n
    induction n with
    | zero =>
      intro Z _ hZ 𝒢 _ _
      have hEmptyZ : IsEmpty Z := Fintype.card_eq_zero_iff.mp hZ
      by_cases hMem : (∅ : Finset Z) ∈ 𝒢
      · refine Or.inr ⟨∅, ?_⟩
        ext A
        simpa using Finset.eq_empty_of_isEmpty A ▸ hMem
      · exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun A ↦
          Finset.eq_empty_of_isEmpty A ▸ hMem)
    | succ n ih =>
      intro Z _ hZ 𝒢 h𝒢 hEq
      classical
      obtain ⟨x₀⟩ : Nonempty Z := Fintype.card_pos_iff.mp (by omega)
      have hCardY : Fintype.card {x : Z // x ≠ x₀} = n := by
        have := card_subtype_ne_add_one x₀; omega
      have h0 := isUpperSet_slice0 x₀ h𝒢
      have h1 := isUpperSet_slice1 x₀ h𝒢
      have hSub := slice0_subset_slice1 x₀ h𝒢
      have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2.le⟩
      have ha0 : 0 ≤ pBiasedMeasure p (slice0 x₀ 𝒢) := pBiasedMeasure_nonneg hpIcc _
      have hab : pBiasedMeasure p (slice0 x₀ 𝒢) ≤ pBiasedMeasure p (slice1 x₀ 𝒢) :=
        pBiasedMeasure_mono hpIcc hSub
      have ih0Le := neg_mul_log_le_neg_log_mul_pBiasedTotalInf h0 hp
      have ih1Le := neg_mul_log_le_neg_log_mul_pBiasedTotalInf h1 hp
      have h2ptLe := two_point_neg_mul_log_le hp ha0 hab
      rw [pBiasedMeasure_eq_slice p x₀ 𝒢, pBiasedTotalInf_eq_slice p x₀ h𝒢] at hEq
      have h1p : 0 < 1 - p := sub_pos.mpr hp.2
      have hMul0 := mul_le_mul_of_nonneg_left ih0Le h1p.le
      have hMul1 := mul_le_mul_of_nonneg_left ih1Le hp.1.le
      have h2ptEq :
          -((1 - p) * pBiasedMeasure p (slice0 x₀ 𝒢) + p * pBiasedMeasure p (slice1 x₀ 𝒢)) *
            Real.log ((1 - p) * pBiasedMeasure p (slice0 x₀ 𝒢) +
              p * pBiasedMeasure p (slice1 x₀ 𝒢)) =
            (1 - p) * (-pBiasedMeasure p (slice0 x₀ 𝒢) *
              Real.log (pBiasedMeasure p (slice0 x₀ 𝒢))) +
              p * (-pBiasedMeasure p (slice1 x₀ 𝒢) *
                Real.log (pBiasedMeasure p (slice1 x₀ 𝒢))) -
              p * Real.log p *
                (pBiasedMeasure p (slice1 x₀ 𝒢) - pBiasedMeasure p (slice0 x₀ 𝒢)) :=
        by linarith
      have hEq0 : -pBiasedMeasure p (slice0 x₀ 𝒢) * Real.log (pBiasedMeasure p (slice0 x₀ 𝒢)) =
          (-Real.log p) * p * pBiasedTotalInf p (slice0 x₀ 𝒢) := by
        have hM : (1 - p) * (-pBiasedMeasure p (slice0 x₀ 𝒢) *
            Real.log (pBiasedMeasure p (slice0 x₀ 𝒢))) =
            (1 - p) * ((-Real.log p) * p * pBiasedTotalInf p (slice0 x₀ 𝒢)) := by linarith
        exact mul_left_cancel₀ h1p.ne' hM
      have hEq1 : -pBiasedMeasure p (slice1 x₀ 𝒢) * Real.log (pBiasedMeasure p (slice1 x₀ 𝒢)) =
          (-Real.log p) * p * pBiasedTotalInf p (slice1 x₀ 𝒢) := by
        have hM : p * (-pBiasedMeasure p (slice1 x₀ 𝒢) *
            Real.log (pBiasedMeasure p (slice1 x₀ 𝒢))) =
            p * ((-Real.log p) * p * pBiasedTotalInf p (slice1 x₀ 𝒢)) := by linarith
        exact mul_left_cancel₀ hp.1.ne' hM
      rcases (two_point_neg_mul_log_eq_iff hp ha0 hab).mp h2ptEq with hZero0 | hEq01
      · have hEmp0 : slice0 x₀ 𝒢 = ∅ := (pBiasedMeasure_eq_zero_iff hp _).mp hZero0
        rcases ih hCardY h1 hEq1 with hEmp1 | ⟨T, hT⟩
        · refine Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun A hA ↦ ?_)
          rw [mem_iff_slice x₀ 𝒢 A, hEmp0, hEmp1] at hA
          split_ifs at hA <;> exact hA
        · refine Or.inr ⟨insert x₀ (T.map (Function.Embedding.subtype _)), ?_⟩
          ext A
          rw [mem_iff_slice x₀ 𝒢 A, hEmp0, hT, mem_principalUpper_iff]
          by_cases hx : x₀ ∈ A
          · simp [hx, mem_principalUpper_iff, subset_subtype_iff_map_subset,
              Finset.insert_subset_iff]
          · simp [hx, Finset.insert_subset_iff]
      · have hSame : slice0 x₀ 𝒢 = slice1 x₀ 𝒢 :=
          eq_of_subset_of_pBiasedMeasure_eq hp hSub hEq01
        rcases ih hCardY h0 hEq0 with hEmp0 | ⟨T, hT⟩
        · refine Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun A hA ↦ ?_)
          rw [mem_iff_slice x₀ 𝒢 A, ← hSame, hEmp0] at hA
          split_ifs at hA <;> exact hA
        · refine Or.inr ⟨T.map (Function.Embedding.subtype _), ?_⟩
          ext A
          rw [mem_iff_slice x₀ 𝒢 A, ← hSame, hT, ite_self, mem_principalUpper_iff,
            mem_principalUpper_iff, subset_subtype_iff_map_subset]
  · rintro (rfl | ⟨S, rfl⟩)
    · classical
      have hInf : pBiasedTotalInf p (∅ : Set (Finset X)) = 0 := by
        rw [pBiasedTotalInf_def]
        exact Finset.sum_eq_zero fun x _ ↦ by simp [pBiasedCoordInf_def]
      simp [hInf]
    · exact neg_mul_log_eq_neg_log_mul_pBiasedTotalInf_principalUpper p S

/-- **Monotonicity sharpness for the $p$-biased log-Sobolev inequality on `Fin 2`**: the
non-monotone singleton family $\{\emptyset\}$ on `Fin 2` strictly violates
`BooleanFunction.neg_mul_log_le_neg_log_mul_pBiasedTotalInf` at $p = 3/4 \in (0, 1)$. -/
theorem exists_not_neg_mul_log_le_fin_two :
    ∃ (ℱ : Set (Finset (Fin 2))) (p : ℝ),
      p ∈ Set.Ioo (0 : ℝ) 1 ∧
        (-Real.log p) * p * pBiasedTotalInf p ℱ <
          -pBiasedMeasure p ℱ * Real.log (pBiasedMeasure p ℱ) := by
  refine ⟨{∅}, 3 / 4, by constructor <;> norm_num, ?_⟩
  have hMeas : pBiasedMeasure (3 / 4) ({∅} : Set (Finset (Fin 2))) = 1 / 16 := by
    rw [pBiasedMeasure_singleton, pBiasedWeight_def, Finset.card_empty, Fintype.card_fin]
    norm_num
  have hCompl : ({∅} : Set (Finset (Fin 2)))ᶜ = hittingFamily (Finset.univ : Finset (Fin 2)) := by
    ext A
    simp [Finset.ne_empty_iff_nonempty, Finset.Nonempty]
  have hInf : pBiasedTotalInf (3 / 4) ({∅} : Set (Finset (Fin 2))) = 1 / 2 := by
    rw [← pBiasedTotalInf_compl, hCompl, pBiasedTotalInf_hittingFamily, Finset.card_univ,
      Fintype.card_fin]
    norm_num
  rw [hMeas, hInf]
  have hLog16 : Real.log (1 / 16 : ℝ) = -2 * Real.log 4 := by
    rw [show (1 / 16 : ℝ) = (4 : ℝ)⁻¹ ^ 2 by norm_num, Real.log_pow, Real.log_inv]
    ring
  have hLog34 : -Real.log (3 / 4 : ℝ) = Real.log (4 / 3 : ℝ) := by
    rw [← Real.log_inv, show (3 / 4 : ℝ)⁻¹ = 4 / 3 by norm_num]
  have h3Log : 3 * Real.log (4 / 3 : ℝ) < Real.log 4 := by
    rw [show (3 : ℝ) * Real.log (4 / 3 : ℝ) = Real.log ((4 / 3 : ℝ) ^ 3) by
      rw [Real.log_pow]; norm_num]
    exact Real.log_lt_log (by positivity) (by norm_num)
  rw [hLog16, hLog34]
  linarith

end CoordinateSlicing

end BooleanFunction
