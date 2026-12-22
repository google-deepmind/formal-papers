module

public import PaperLib.Analysis.BooleanFunction.SpectralCalculus

import PaperLib.Analysis.BooleanFunction.Hypercontractivity

/-!
# Degree-One Stability and Junta Approximation on the Boolean Hypercube

Uniform disagreement distance, Boolean sign rounding, spectral projection onto $J$-juntas, the
Friedgut–Kalai–Naor (FKN) degree-one stability theorem, and Friedgut's junta approximation theorem
on $(\iota \to \mathrm{Bool}) \to \mathbb{R}$.

## Main declarations

- `BooleanFunction.boolRound`, `BooleanFunction.isBoolValued_boolRound`,
  `BooleanFunction.DependsOnlyOn.boolRound`,
  `BooleanFunction.IsBoolValued.one_le_sub_sq_of_ne_boolRound`: pointwise $\pm 1$ sign rounding,
  preservation of $J$-junta structure, and pointwise rounding margin bound.
- `BooleanFunction.cubeDisagreeProb`, `BooleanFunction.cubeDisagreeProb_eq_card_filter_div`,
  `BooleanFunction.IsBoolValued.cubeExpect_sub_sq_eq_four_mul_cubeDisagreeProb`,
  `BooleanFunction.IsBoolValued.cubeExpect_sub_sq_eq_two_sub_two_mul_cubeInner`,
  `BooleanFunction.IsBoolValued.cubeDisagreeProb_boolRound_le`,
  `BooleanFunction.IsBoolValued.cubeExpect_sub_boolRound_sq_le`: uniform disagreement probability,
  exact Boolean $L^2$-to-disagreement and correlation identities, and Markov rounding bounds.
- `BooleanFunction.juntaProj`, `BooleanFunction.fourierCoeff_juntaProj`,
  `BooleanFunction.dependsOnlyOn_juntaProj`, `BooleanFunction.cubeExpect_sub_juntaProj_sq`:
  spectral $J$-junta projection $F(x) = \sum_{S \subseteq J} \widehat{f}(S)\,\chi_S(x)$ and its
  exact $L^2$ tail error $\sum_{S \not\subseteq J} \widehat{f}(S)^2$.
- `BooleanFunction.IsBoolValued.cubeLpNorm_two_fourierTruncProj_one_sq_sub_one_le`,
  `BooleanFunction.IsBoolValued.degree_one_defect_le_mul_tail`,
  `BooleanFunction.friedgut_kalai_naor`,
  `BooleanFunction.IsBoolValued.exists_isSignedDictatorOrConst_approx`: Friedgut–Kalai–Naor
  degree-one stability theorem.
- `BooleanFunction.influentialCoords`, `BooleanFunction.card_influentialCoords_le`,
  `BooleanFunction.friedgutJuntaCoords`, `BooleanFunction.friedgutJunta`,
  `BooleanFunction.IsBoolValued.friedgutJunta_spec`, `BooleanFunction.friedgut_junta`:
  influence-threshold coordinate sets and Friedgut's junta approximation theorem
.
- `BooleanFunction.majThree`, `BooleanFunction.isBoolValued_majThree`,
  `BooleanFunction.sum_high_degree_fourierCoeff_sq_majThree`,
  `BooleanFunction.totalInf_majThree`: three-variable majority function and active non-vacuity
  witnesses for FKN stability and Friedgut junta approximation.
-/

@[expose] public section
noncomputable section

namespace BooleanFunction

open scoped BigOperators BooleanFunction
open CommunicationComplexity (boolSign_eq_one_or_neg_one)
local notation "σ" => CommunicationComplexity.boolSign
local notation "Ω[" ι "]" => (ι → Bool)

/-! ### Pointwise Sign Rounding and Signed Dictator / Constant Bridges -/

section PointwiseRounding
variable {ι : Type*}

/-- Every signed constant or signed dictator takes values in $\{1, -1\}$. -/
theorem IsSignedDictatorOrConst.isBoolValued {f : Ω[ι] → ℝ}
    (hf : IsSignedDictatorOrConst f) : IsBoolValued f := by
  rw [isSignedDictatorOrConst_iff] at hf
  rcases hf with rfl | rfl | ⟨i, rfl | rfl⟩
  · exact fun _ ↦ Or.inl rfl
  · exact fun _ ↦ Or.inr rfl
  · exact fun x ↦ boolSign_eq_one_or_neg_one (x i)
  · intro x
    rcases boolSign_eq_one_or_neg_one (x i) with h1 | hm1 <;>
      [exact Or.inr (by simp [h1]); exact Or.inl (by simp [hm1])]

/-- Pointwise Boolean sign rounding $\mathrm{round}(F)(x) := +1$ if $F(x) \ge 0$ and $-1$ if
$F(x) < 0$. -/
def boolRound (F : Ω[ι] → ℝ) (x : Ω[ι]) : ℝ := if 0 ≤ F x then 1 else -1

lemma boolRound_def (F : Ω[ι] → ℝ) (x : Ω[ι]) :
    boolRound F x = if 0 ≤ F x then 1 else -1 := rfl

@[simp, grind =] lemma boolRound_of_nonneg {F : Ω[ι] → ℝ} {x : Ω[ι]} (h : 0 ≤ F x) :
    boolRound F x = 1 := by simp [boolRound_def, h]

@[simp, grind =] lemma boolRound_of_neg {F : Ω[ι] → ℝ} {x : Ω[ι]} (h : F x < 0) :
    boolRound F x = -1 := by simp [boolRound_def, not_le.mpr h]

/-- Pointwise sign rounding always produces a Boolean-valued ($\pm 1$) function. -/
theorem isBoolValued_boolRound (F : Ω[ι] → ℝ) : IsBoolValued (boolRound F) := fun x ↦ by
  rw [boolRound_def]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]

@[simp, grind =] lemma boolRound_sq (F : Ω[ι] → ℝ) (x : Ω[ι]) : boolRound F x ^ 2 = 1 :=
  (isBoolValued_boolRound F).sq_eq_one x

/-- Sign rounding fixes every Boolean-valued function pointwise. -/
theorem IsBoolValued.boolRound_eq {f : Ω[ι] → ℝ} (hf : IsBoolValued f) : boolRound f = f :=
  funext fun x ↦ by
    rcases isBoolValued_iff.mp hf x with h1 | hm1 <;>
      [rw [boolRound_def, h1]; rw [boolRound_def, hm1]] <;> norm_num

/-- Sign rounding preserves $J$-junta structure: if $F$ depends only on $J$, then `boolRound F`
depends only on $J$. -/
theorem DependsOnlyOn.boolRound {J : Finset ι} {F : Ω[ι] → ℝ} (hF : DependsOnlyOn J F) :
    DependsOnlyOn J (BooleanFunction.boolRound F) :=
  fun _ _ hxy ↦ by rw [boolRound_def, boolRound_def, hF hxy]

/-- Pointwise rounding margin bound: whenever a Boolean-valued $f$ disagrees with `boolRound F`
at $x$, $|f(x) - F(x)| \ge 1$, so $1 \le (f(x) - F(x))^2$. -/
theorem IsBoolValued.one_le_sub_sq_of_ne_boolRound {f F : Ω[ι] → ℝ} (hf : IsBoolValued f)
    {x : Ω[ι]} (hne : f x ≠ boolRound F x) : 1 ≤ (f x - F x) ^ 2 := by
  rw [boolRound_def] at hne
  rcases isBoolValued_iff.mp hf x with hx | hx
  · have hlt : F x < 0 := lt_of_not_ge fun hge ↦ hne (by simp [hx, hge])
    nlinarith [hx]
  · have hge : 0 ≤ F x := le_of_not_gt fun hlt ↦ hne (by simp [hx, not_le.mpr hlt])
    nlinarith [hx]

lemma IsBoolValued.ite_ne_boolRound_le_sub_sq {f F : Ω[ι] → ℝ} (hf : IsBoolValued f) (x : Ω[ι]) :
    (if f x ≠ boolRound F x then (1 : ℝ) else 0) ≤ (f x - F x) ^ 2 := by
  split_ifs with hne
  · exact hf.one_le_sub_sq_of_ne_boolRound hne
  · exact sq_nonneg (f x - F x)

end PointwiseRounding

/-! ### Uniform Disagreement Probability and Spectral $J$-Junta Projection -/

section DisagreementAndJuntaProj
variable {ι : Type*} [Fintype ι]

/-- Every signed constant or signed dictator has Walsh–Fourier degree at most $1$. -/
theorem IsSignedDictatorOrConst.hasFourierDegreeLE_one {f : Ω[ι] → ℝ}
    (hf : IsSignedDictatorOrConst f) : HasFourierDegreeLE 1 f :=
  (isBoolValued_and_hasFourierDegreeLE_one_iff.mpr hf).2

/-- Uniform disagreement probability $\Pr_{x \in \Omega_\iota}[f(x) \ne g(x)] :=
\mathbb{E}_x[\mathbf{1}_{f(x) \ne g(x)}]$. -/
def cubeDisagreeProb (f g : Ω[ι] → ℝ) : ℝ := cubeExpect (fun x ↦ if f x ≠ g x then 1 else 0)

lemma cubeDisagreeProb_def (f g : Ω[ι] → ℝ) :
    cubeDisagreeProb f g = cubeExpect (fun x ↦ if f x ≠ g x then 1 else 0) := rfl

/-- Normalized counting representation
$\Pr_{x \in \Omega_\iota}[f(x) \ne g(x)] =
|\{x \in \Omega_\iota : f(x) \ne g(x)\}| / 2^{|\iota|}$. -/
theorem cubeDisagreeProb_eq_card_filter_div (f g : Ω[ι] → ℝ) :
    cubeDisagreeProb f g =
      ((Finset.univ.filter (fun x : Ω[ι] ↦ f x ≠ g x)).card : ℝ) / (2 : ℝ) ^ Fintype.card ι := by
  rw [cubeDisagreeProb_def, cubeExpect_def, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Normalized counting representation of `BooleanFunction.cubeDisagreeProb` over `Pi.instFintype`
when `[DecidableEq ι]` is available. -/
theorem cubeDisagreeProb_eq_card_filter_div_of_decidableEq [DecidableEq ι] (f g : Ω[ι] → ℝ) :
    cubeDisagreeProb f g =
      ((Finset.univ.filter (fun x : Ω[ι] ↦ f x ≠ g x)).card : ℝ) / (2 : ℝ) ^ Fintype.card ι := by
  rw [cubeDisagreeProb_eq_card_filter_div]
  congr 3; ext x; simp [@Finset.mem_univ _ Pi.instFintype]

@[simp, grind =] lemma cubeDisagreeProb_self (f : Ω[ι] → ℝ) : cubeDisagreeProb f f = 0 := by
  simp [cubeDisagreeProb_def]

lemma cubeDisagreeProb_comm (f g : Ω[ι] → ℝ) : cubeDisagreeProb f g = cubeDisagreeProb g f := by
  simp_rw [cubeDisagreeProb_def, ne_comm]

lemma cubeDisagreeProb_nonneg (f g : Ω[ι] → ℝ) : 0 ≤ cubeDisagreeProb f g :=
  cubeExpect_nonneg fun _ ↦ by split_ifs <;> norm_num

lemma cubeDisagreeProb_le_one (f g : Ω[ι] → ℝ) : cubeDisagreeProb f g ≤ 1 :=
  (cubeExpect_mono fun _ ↦ by split_ifs <;> norm_num).trans_eq (cubeExpect_const 1)

@[simp, grind =] lemma cubeDisagreeProb_eq_zero_iff {f g : Ω[ι] → ℝ} :
    cubeDisagreeProb f g = 0 ↔ f = g := by
  rw [cubeDisagreeProb_def,
    cubeExpect_eq_zero_iff_of_nonneg (fun _ ↦ by split_ifs <;> norm_num), funext_iff]
  exact forall_congr' fun x ↦ by by_cases h : f x = g x <;> simp [h]

/-- Triangle inequality for uniform disagreement probability on the Boolean hypercube. -/
theorem cubeDisagreeProb_triangle (f g h : Ω[ι] → ℝ) :
    cubeDisagreeProb f h ≤ cubeDisagreeProb f g + cubeDisagreeProb g h := by
  rw [cubeDisagreeProb_def, cubeDisagreeProb_def, cubeDisagreeProb_def, ← cubeExpect_add]
  refine cubeExpect_mono fun x ↦ ?_
  by_cases hfg : f x = g x <;> by_cases hgh : g x = h x <;>
    by_cases hfh : f x = h x <;> simp_all

/-- Exact identity $\mathbb{E}[(f - g)^2] = 4\,\Pr[f(x) \ne g(x)]$ for Boolean-valued $f, g$. -/
theorem IsBoolValued.cubeExpect_sub_sq_eq_four_mul_cubeDisagreeProb {f g : Ω[ι] → ℝ}
    (hf : IsBoolValued f) (hg : IsBoolValued g) :
    cubeExpect (fun x ↦ (f x - g x) ^ 2) = 4 * cubeDisagreeProb f g := by
  rw [cubeDisagreeProb_def, ← cubeExpect_smul]
  refine congr_arg cubeExpect (funext fun x ↦ ?_)
  rcases isBoolValued_iff.mp hf x with hfx | hfx <;>
    rcases isBoolValued_iff.mp hg x with hgx | hgx <;> simp [hfx, hgx] <;> norm_num

/-- Quarter-$L^2$ representation $\Pr[f(x) \ne g(x)] = \frac{1}{4}\mathbb{E}[(f - g)^2]$ for
Boolean-valued $f, g$. -/
theorem IsBoolValued.cubeDisagreeProb_eq_quarter_cubeExpect_sub_sq {f g : Ω[ι] → ℝ}
    (hf : IsBoolValued f) (hg : IsBoolValued g) :
    cubeDisagreeProb f g = (1 / 4 : ℝ) * cubeExpect (fun x ↦ (f x - g x) ^ 2) := by
  rw [hf.cubeExpect_sub_sq_eq_four_mul_cubeDisagreeProb hg]; ring

/-- Inner-product distance identity $\mathbb{E}[(f - g)^2] = 2 - 2\,\langle f, g \rangle$ for
Boolean-valued $f, g$. -/
theorem IsBoolValued.cubeExpect_sub_sq_eq_two_sub_two_mul_cubeInner {f g : Ω[ι] → ℝ}
    (hf : IsBoolValued f) (hg : IsBoolValued g) :
    cubeExpect (fun x ↦ (f x - g x) ^ 2) = 2 - 2 * cubeInner f g := by
  have hpt : (fun x : Ω[ι] ↦ (f x - g x) ^ 2) = fun x ↦ 2 - 2 * (f x * g x) :=
    funext fun x ↦ by linear_combination hf.sq_eq_one x + hg.sq_eq_one x
  rw [hpt, cubeExpect_sub, cubeExpect_const, cubeExpect_smul, ← cubeInner_def]

/-- Inner-product disagreement identity $\Pr[f(x) \ne g(x)] = (1 - \langle f, g \rangle) / 2$ for
Boolean-valued $f, g$. -/
theorem IsBoolValued.cubeDisagreeProb_eq_half_sub_half_mul_cubeInner {f g : Ω[ι] → ℝ}
    (hf : IsBoolValued f) (hg : IsBoolValued g) :
    cubeDisagreeProb f g = (1 - cubeInner f g) / 2 := by
  rw [hf.cubeDisagreeProb_eq_quarter_cubeExpect_sub_sq hg,
    hf.cubeExpect_sub_sq_eq_two_sub_two_mul_cubeInner hg]; ring

/-- For Boolean-valued $f$, coordinate influence equals disagreement probability across a coordinate
flip: $\mathrm{Inf}_i[f] = \Pr_x[f(x) \ne f(x^{\oplus i})]$. -/
theorem IsBoolValued.coordInf_eq_cubeDisagreeProb_flipCoord [DecidableEq ι] {f : Ω[ι] → ℝ}
    (hf : IsBoolValued f) (i : ι) :
    coordInf i f = cubeDisagreeProb f (fun x ↦ f (flipCoord i x)) := by
  rw [hf.coordInf_eq_prob_ne_flipCoord i, cubeDisagreeProb_eq_card_filter_div_of_decidableEq]

/-- Markov rounding bound on disagreement probability: for Boolean-valued $f$ and any real-valued
$F$, $\Pr_x[f(x) \ne \mathrm{round}(F)(x)] \le \mathbb{E}[(f - F)^2]$. -/
theorem IsBoolValued.cubeDisagreeProb_boolRound_le {f F : Ω[ι] → ℝ} (hf : IsBoolValued f) :
    cubeDisagreeProb f (boolRound F) ≤ cubeExpect (fun x ↦ (f x - F x) ^ 2) :=
  cubeExpect_mono hf.ite_ne_boolRound_le_sub_sq

/-- Squared-$L^2$ rounding bound: for Boolean-valued $f$ and any real-valued $F$,
$\mathbb{E}[(f - \mathrm{round}(F))^2] \le 4\,\mathbb{E}[(f - F)^2]$. -/
theorem IsBoolValued.cubeExpect_sub_boolRound_sq_le {f F : Ω[ι] → ℝ} (hf : IsBoolValued f) :
    cubeExpect (fun x ↦ (f x - boolRound F x) ^ 2) ≤ 4 * cubeExpect (fun x ↦ (f x - F x) ^ 2) := by
  rw [hf.cubeExpect_sub_sq_eq_four_mul_cubeDisagreeProb (isBoolValued_boolRound F)]
  exact mul_le_mul_of_nonneg_left hf.cubeDisagreeProb_boolRound_le (by norm_num)

/-- Spectral $J$-junta projection $P_J f(x) := \sum_{S \subseteq J} \widehat{f}(S)\,\chi_S(x)$. -/
def juntaProj (J : Finset ι) (f : Ω[ι] → ℝ) (x : Ω[ι]) : ℝ :=
  ∑ S ∈ J.powerset, fourierCoeff f S * walshChar S x

lemma juntaProj_def (J : Finset ι) (f : Ω[ι] → ℝ) (x : Ω[ι]) :
    juntaProj J f x = ∑ S ∈ J.powerset, fourierCoeff f S * walshChar S x := rfl

@[simp, grind =] lemma juntaProj_empty (f : Ω[ι] → ℝ) (x : Ω[ι]) :
    juntaProj ∅ f x = cubeExpect f := by simp [juntaProj_def]

@[simp, grind =] lemma juntaProj_univ (f : Ω[ι] → ℝ) (x : Ω[ι]) :
    juntaProj Finset.univ f x = f x := by
  rw [juntaProj_def, Finset.powerset_univ, ← fourier_inversion f x]

/-- Spectral multiplier formula for `BooleanFunction.juntaProj`:
$\widehat{P_J f}(S) = \mathbf{1}_{S \subseteq J}\,\widehat{f}(S)$. -/
@[simp, grind =] theorem fourierCoeff_juntaProj [DecidableEq ι] (J : Finset ι) (f : Ω[ι] → ℝ)
    (S : Finset ι) :
    fourierCoeff (juntaProj J f) S = if S ⊆ J then fourierCoeff f S else 0 := by
  change fourierCoeff (fun x ↦ ∑ T ∈ J.powerset, fourierCoeff f T * walshChar T x) S = _
  rw [fourierCoeff_sum]; simp_rw [fourierCoeff_smul, fourierCoeff_walshChar]
  split_ifs with hSJ
  · rw [Finset.sum_eq_single S (fun T _ hTS ↦ by simp [hTS])
      (fun hm ↦ absurd (Finset.mem_powerset.mpr hSJ) hm)]; simp
  · exact Finset.sum_eq_zero fun T hT ↦ by
      simp [show T ≠ S from fun h ↦ hSJ (h ▸ Finset.mem_powerset.mp hT)]

lemma fourierCoeff_juntaProj_of_subset {J S : Finset ι} (hSJ : S ⊆ J) (f : Ω[ι] → ℝ) :
    fourierCoeff (juntaProj J f) S = fourierCoeff f S := by
  classical simp [fourierCoeff_juntaProj, hSJ]

lemma fourierCoeff_juntaProj_of_not_subset {J S : Finset ι} (hSJ : ¬ S ⊆ J) (f : Ω[ι] → ℝ) :
    fourierCoeff (juntaProj J f) S = 0 := by
  classical simp [fourierCoeff_juntaProj, hSJ]

/-- The spectral $J$-junta projection `juntaProj J f` depends only on coordinates in $J$. -/
theorem dependsOnlyOn_juntaProj (J : Finset ι) (f : Ω[ι] → ℝ) : DependsOnlyOn J (juntaProj J f) :=
  dependsOnlyOn_iff_fourierCoeff_eq_zero.mpr fun _ hnot ↦
    fourierCoeff_juntaProj_of_not_subset hnot f

/-- Every $J$-junta coincides pointwise with its spectral $J$-junta projection. -/
theorem DependsOnlyOn.eq_juntaProj {J : Finset ι} {f : Ω[ι] → ℝ} (hf : DependsOnlyOn J f)
    (x : Ω[ι]) : f x = juntaProj J f x := by
  rw [fourier_inversion f x, juntaProj_def]; symm
  refine Finset.sum_subset (Finset.subset_univ J.powerset) fun S _ hnot ↦ ?_
  rw [dependsOnlyOn_iff_fourierCoeff_eq_zero.mp hf S (mt Finset.mem_powerset.mpr hnot), zero_mul]

/-- Parseval identity for `BooleanFunction.juntaProj`:
$\mathbb{E}[(P_J f)^2] = \sum_{S \subseteq J} \widehat{f}(S)^2$. -/
theorem cubeExpect_juntaProj_sq (J : Finset ι) (f : Ω[ι] → ℝ) :
    cubeExpect (fun x ↦ juntaProj J f x ^ 2) = ∑ S ∈ J.powerset, fourierCoeff f S ^ 2 := by
  classical
  rw [parseval]
  refine (Finset.sum_subset (Finset.subset_univ J.powerset) fun S _ hnot ↦ ?_).symm.trans
    (Finset.sum_congr rfl fun S hS ↦ ?_)
  · simp [fourierCoeff_juntaProj, mt Finset.mem_powerset.mpr hnot]
  · simp [fourierCoeff_juntaProj, Finset.mem_powerset.mp hS]

/-- Exact $L^2$ tail error for `BooleanFunction.juntaProj`:
$\mathbb{E}[(f - P_J f)^2] = \sum_{S \not\subseteq J} \widehat{f}(S)^2$. -/
theorem cubeExpect_sub_juntaProj_sq [DecidableEq ι] (J : Finset ι) (f : Ω[ι] → ℝ) :
    cubeExpect (fun x ↦ (f x - juntaProj J f x) ^ 2) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ ¬ S ⊆ J), fourierCoeff f S ^ 2 := by
  rw [parseval]
  simp_rw [show ∀ S : Finset ι, fourierCoeff (fun x ↦ f x - juntaProj J f x) S ^ 2 =
    if ¬ S ⊆ J then fourierCoeff f S ^ 2 else 0 from fun S ↦ by
    rw [fourierCoeff_sub, fourierCoeff_juntaProj]; by_cases hSJ : S ⊆ J <;> simp [hSJ]]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]

end DisagreementAndJuntaProj

/-! ### Friedgut–Kalai–Naor Degree-One Stability Theorem -/

section FriedgutKalaiNaor
variable {ι : Type*} [Fintype ι]

private lemma fourierWeight_one_eq_sum_singleton (f : Ω[ι] → ℝ) :
    fourierWeight 1 f = ∑ i : ι, fourierCoeff f {i} ^ 2 := by
  rw [fourierWeight_def, Finset.powersetCard_one, Finset.sum_map]; rfl

private lemma cubeExpect_fourierTruncProj_one_sq_add_tail (f : Ω[ι] → ℝ) :
    cubeExpect (fun x ↦ fourierTruncProj 1 f x ^ 2) +
      (∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ 1 < S.card), fourierCoeff f S ^ 2) =
      cubeExpect (fun x ↦ f x ^ 2) := by
  have hlow : cubeExpect (fun x ↦ fourierTruncProj 1 f x ^ 2) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ 1), fourierCoeff f S ^ 2 := by
    rw [parseval]
    simp_rw [fourierCoeff_fourierTruncProj,
      show ∀ S : Finset ι, (if S.card ≤ 1 then fourierCoeff f S else 0) ^ 2 =
        if S.card ≤ 1 then fourierCoeff f S ^ 2 else 0 from fun S ↦ by split_ifs <;> simp]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hflt : Finset.univ.filter (fun S : Finset ι ↦ 1 < S.card) =
      Finset.univ.filter (fun S : Finset ι ↦ ¬ S.card ≤ 1) := by ext S; simp [not_le]
  rw [hlow, hflt, Finset.sum_filter_add_sum_filter_not, ← parseval]

private lemma IsBoolValued.cubeExpect_fourierTruncProj_one_sq_sub_one_sq {f : Ω[ι] → ℝ}
    (hf : IsBoolValued f) :
    cubeExpect (fun x ↦ (fourierTruncProj 1 f x ^ 2 - 1) ^ 2) =
      (∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ 1 < S.card), fourierCoeff f S ^ 2) ^ 2 +
        4 * fourierCoeff f ∅ ^ 2 * fourierWeight 1 f +
        2 * (fourierWeight 1 f ^ 2 - ∑ i : ι, fourierCoeff f {i} ^ 4) := by
  let g := fourierTruncProj 1 f
  let ε := ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ 1 < S.card), fourierCoeff f S ^ 2
  have hg2_tail : cubeExpect (fun x ↦ g x ^ 2) = 1 - ε := by
    have hsum := cubeExpect_fourierTruncProj_one_sq_add_tail f
    rw [hf.cubeExpect_sq] at hsum; dsimp [g, ε]; linarith
  have ha0_S2 : fourierCoeff f ∅ ^ 2 + fourierWeight 1 f = 1 - ε :=
    (cubeExpect_fourierTruncProj_one_sq f).symm.trans hg2_tail
  have hexp : cubeExpect (fun x ↦ (g x ^ 2 - 1) ^ 2) =
      cubeExpect (fun x ↦ g x ^ 4) - 2 * cubeExpect (fun x ↦ g x ^ 2) + 1 := by
    rw [show (fun x : Ω[ι] ↦ (g x ^ 2 - 1) ^ 2) = fun x ↦ (g x ^ 4 - 2 * g x ^ 2) + 1 from
      funext fun _ ↦ by ring, cubeExpect_add, cubeExpect_sub, cubeExpect_smul, cubeExpect_const]
  rw [hexp, cubeExpect_fourierTruncProj_one_pow_four, ha0_S2, hg2_tail]; ring

/-- **Hypercontractive Quadratic Defect Bound for $f^{\le 1}$**: for any Boolean-valued
$f : (\iota \to \mathrm{Bool}) \to \{\pm 1\}$ with high-degree Fourier weight
$\varepsilon = \sum_{|S| > 1} \widehat{f}(S)^2$,
$\|(f^{\le 1})^2 - 1\|_2 \le (1 + 3\sqrt{3})\,\sqrt{\varepsilon}$. -/
theorem IsBoolValued.cubeLpNorm_two_fourierTruncProj_one_sq_sub_one_le {f : Ω[ι] → ℝ}
    (hf : IsBoolValued f) :
    cubeLpNorm 2 (fun x ↦ fourierTruncProj 1 f x ^ 2 - 1) ≤
      (1 + 3 * √3) *
        √(∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ 1 < S.card), fourierCoeff f S ^ 2) := by
  let g : Ω[ι] → ℝ := fourierTruncProj 1 f
  let r : Ω[ι] → ℝ := fun x ↦ f x - g x
  let q : Ω[ι] → ℝ := fun x ↦ g x ^ 2 - 1
  let ε : ℝ := ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ 1 < S.card), fourierCoeff f S ^ 2
  let Eq2 : ℝ := cubeExpect (fun x ↦ q x ^ 2)
  have hr_sq : cubeExpect (fun x ↦ r x ^ 2) = ε := cubeExpect_sub_fourierTruncProj_sq 1 f
  have hε_nn : 0 ≤ ε := hr_sq ▸ cubeExpect_nonneg fun x ↦ sq_nonneg (r x)
  have hEq2_nn : 0 ≤ Eq2 := cubeExpect_nonneg fun x ↦ sq_nonneg (q x)
  have hg2_le1 : cubeExpect (fun x ↦ g x ^ 2) ≤ 1 := by
    have hsum := cubeExpect_fourierTruncProj_one_sq_add_tail f
    rw [hf.cubeExpect_sq] at hsum; linarith
  have hg_deg : HasFourierDegreeLE 1 g := hasFourierDegreeLE_fourierTruncProj 1 f
  have hq_deg : HasFourierDegreeLE 2 q :=
    (show HasFourierDegreeLE 2 (fun x ↦ g x ^ 2) by
      simpa only [show (1 : ℕ) + 1 = 2 from rfl, sq] using hg_deg.mul hg_deg).sub
      (hasFourierDegreeLE_const 2 1)
  have hg4 : cubeExpect (fun x ↦ g x ^ 4) ≤ 9 := by
    nlinarith [hg_deg.cubeExpect_pow_four_le, cubeExpect_nonneg fun x ↦ sq_nonneg (g x),
      pow_one (9 : ℝ)]
  have hq4 : cubeExpect (fun x ↦ q x ^ 4) ≤ 81 * Eq2 ^ 2 := by
    simpa only [show (9 : ℝ) ^ 2 = 81 by norm_num] using hq_deg.cubeExpect_pow_four_le
  have hgq2 : cubeExpect (fun x ↦ (g x * q x) ^ 2) ≤ 27 * Eq2 := by
    have hcs := (le_abs_self _).trans (abs_cubeInner_le (fun x ↦ g x ^ 2) (fun x ↦ q x ^ 2))
    simp only [cubeInner_def, show ∀ a : ℝ, a ^ 2 * a ^ 2 = a ^ 4 from fun _ ↦ by ring] at hcs
    have h1 : √(cubeExpect (fun x ↦ g x ^ 4)) ≤ 3 :=
      (Real.sqrt_le_sqrt hg4).trans_eq (by rw [show (9 : ℝ) = 3 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)])
    have h2 : √(cubeExpect (fun x ↦ q x ^ 4)) ≤ 9 * Eq2 :=
      (Real.sqrt_le_sqrt hq4).trans_eq (by rw [show 81 * Eq2 ^ 2 = (9 * Eq2) ^ 2 by ring,
        Real.sqrt_sq (by positivity)])
    rw [show (fun x : Ω[ι] ↦ (g x * q x) ^ 2) = fun x ↦ g x ^ 2 * q x ^ 2 from
      funext fun _ ↦ by ring]
    exact (hcs.trans (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by norm_num))).trans_eq (by ring)
  have hdecomp : Eq2 =
      cubeInner (fun x ↦ -r x * f x) q + cubeInner (fun x ↦ -r x) (fun x ↦ g x * q x) := by
    rw [cubeInner_def, cubeInner_def, ← cubeExpect_add]
    exact congr_arg cubeExpect (funext fun x ↦ by
      dsimp [r, q]; linear_combination (g x ^ 2 - 1) * hf.sq_eq_one x)
  have hcs1 : cubeInner (fun x ↦ -r x * f x) q ≤ √ε * √Eq2 := by
    refine ((le_abs_self _).trans (abs_cubeInner_le _ _)).trans_eq ?_
    have hrf : cubeInner (fun x ↦ -r x * f x) (fun x ↦ -r x * f x) = ε := by
      rw [cubeInner_def, ← hr_sq]
      exact congr_arg cubeExpect (funext fun x ↦ by linear_combination r x ^ 2 * hf.sq_eq_one x)
    rw [hrf, show cubeInner q q = Eq2 from congr_arg cubeExpect (funext fun _ ↦ (sq _).symm)]
  have hcs2 : cubeInner (fun x ↦ -r x) (fun x ↦ g x * q x) ≤ √ε * (3 * √3 * √Eq2) := by
    have hraw := (le_abs_self _).trans (abs_cubeInner_le (fun x ↦ -r x) (fun x ↦ g x * q x))
    have hnr : cubeInner (fun x ↦ -r x) (fun x ↦ -r x) = ε := by
      rw [cubeInner_def, ← hr_sq]; exact congr_arg cubeExpect (funext fun _ ↦ by ring)
    have hsq_gq : √(cubeInner (fun x ↦ g x * q x) (fun x ↦ g x * q x)) ≤ 3 * √3 * √Eq2 := by
      rw [show cubeInner (fun x ↦ g x * q x) (fun x ↦ g x * q x) =
        cubeExpect (fun x ↦ (g x * q x) ^ 2) from
        congr_arg cubeExpect (funext fun _ ↦ (sq _).symm)]
      exact (Real.sqrt_le_sqrt hgq2).trans_eq (by
        rw [Real.sqrt_mul (by norm_num) Eq2, show (27 : ℝ) = 3 ^ 2 * 3 by norm_num,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)])
    rw [hnr] at hraw
    exact hraw.trans (mul_le_mul_of_nonneg_left hsq_gq (Real.sqrt_nonneg ε))
  have hprod : Eq2 ≤ (1 + 3 * √3) * √ε * √Eq2 := by linarith
  have hsqrt_le : √Eq2 ≤ (1 + 3 * √3) * √ε := by
    rcases eq_or_lt_of_le (Real.sqrt_nonneg Eq2) with h0 | hpos
    · rw [← h0]; positivity
    · exact le_of_mul_le_mul_right ((Real.mul_self_sqrt hEq2_nn).trans_le hprod) hpos
  exact ((Real.sqrt_sq (cubeLpNorm_nonneg 2 q)).symm.trans
    (congr_arg Real.sqrt (cubeLpNorm_two_sq q))).trans_le hsqrt_le

/-- **Fourth-Moment Degree-One Defect Bound**: for any Boolean-valued
$f : (\iota \to \mathrm{Bool}) \to \{\pm 1\}$ with $a_0 = \widehat{f}(\emptyset)$,
$S_2 = W^1[f]$, and $S_4 = \sum_{i \in \iota} \widehat{f}(\{i\})^4$,
$4 a_0^2 S_2 + 2(S_2^2 - S_4) \le 39 \sum_{|S| > 1} \widehat{f}(S)^2$. -/
theorem IsBoolValued.degree_one_defect_le_mul_tail {f : Ω[ι] → ℝ} (hf : IsBoolValued f) :
    4 * fourierCoeff f ∅ ^ 2 * fourierWeight 1 f +
        2 * (fourierWeight 1 f ^ 2 - ∑ i : ι, fourierCoeff f {i} ^ 4) ≤
      39 * ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ 1 < S.card), fourierCoeff f S ^ 2 := by
  let q : Ω[ι] → ℝ := fun x ↦ fourierTruncProj 1 f x ^ 2 - 1
  let ε : ℝ := ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ 1 < S.card), fourierCoeff f S ^ 2
  have hε_nn : 0 ≤ ε := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq := pow_le_pow_left₀ (cubeLpNorm_nonneg 2 q)
    hf.cubeLpNorm_two_fourierTruncProj_one_sq_sub_one_le 2
  rw [cubeLpNorm_two_sq, mul_pow, Real.sq_sqrt hε_nn] at hsq
  have hconst : (1 + 3 * √3) ^ 2 ≤ 39 := by
    have hsq6 : (6 * √3) ^ 2 ≤ 11 ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have h6_11 : 6 * √3 ≤ 11 := by nlinarith [Real.sqrt_nonneg 3]
    have hexp : (1 + 3 * √3) ^ 2 = 28 + 6 * √3 := by
      calc (1 + 3 * √3) ^ 2 = 1 + 6 * √3 + 9 * (√3) ^ 2 := by ring
        _ = 28 + 6 * √3 := by rw [Real.sq_sqrt (by norm_num)]; ring
    linarith
  have hEq2_le := hsq.trans (mul_le_mul_of_nonneg_right hconst hε_nn)
  rw [hf.cubeExpect_fourierTruncProj_one_sq_sub_one_sq] at hEq2_le
  linarith [sq_nonneg ε]

/-- **Friedgut–Kalai–Naor (FKN) Degree-One Stability Theorem**: for any finite index type $\iota$
and any Boolean-valued $f : (\iota \to \mathrm{Bool}) \to \{\pm 1\}$ with high-degree Fourier
weight $\varepsilon = \sum_{|S| > 1} \widehat{f}(S)^2$, there exists a signed constant or signed
dictator $h : (\iota \to \mathrm{Bool}) \to \{\pm 1\}$ such that
$\mathbb{E}[(f - h)^2] \le 600\,\varepsilon$ and $\Pr_x[f(x) \ne h(x)] \le 150\,\varepsilon$. -/
theorem friedgut_kalai_naor {f : Ω[ι] → ℝ} (hf : IsBoolValued f) :
    ∃ h : Ω[ι] → ℝ,
      IsSignedDictatorOrConst h ∧
      cubeExpect (fun x ↦ (f x - h x) ^ 2) ≤
        600 * (∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ 1 < S.card), fourierCoeff f S ^ 2) ∧
      cubeDisagreeProb f h ≤
        150 * (∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ 1 < S.card), fourierCoeff f S ^ 2) := by
  let ε : ℝ := ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ 1 < S.card), fourierCoeff f S ^ 2
  suffices ∃ h : Ω[ι] → ℝ, IsSignedDictatorOrConst h ∧
      cubeExpect (fun x ↦ (f x - h x) ^ 2) ≤ 600 * ε by
    obtain ⟨h, hh, hl2⟩ := this; refine ⟨h, hh, hl2, ?_⟩
    rw [hf.cubeExpect_sub_sq_eq_four_mul_cubeDisagreeProb hh.isBoolValued] at hl2; linarith
  have hε_nn : 0 ≤ ε := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hlarge : (1 : ℝ) / 150 ≤ ε
  · refine ⟨fun _ ↦ 1, isSignedDictatorOrConst_iff.mpr (Or.inl rfl), ?_⟩
    have hle4 : cubeExpect (fun x ↦ (f x - 1) ^ 2) ≤ 4 :=
      (cubeExpect_mono fun x ↦ by
        rcases isBoolValued_iff.mp hf x with hx | hx <;> rw [hx] <;> norm_num).trans_eq
        (cubeExpect_const 4)
    linarith
  · push Not at hlarge
    let a₀ : ℝ := fourierCoeff f ∅
    let a : ι → ℝ := fun i ↦ fourierCoeff f {i}
    let S₂ : ℝ := fourierWeight 1 f
    let S₄ : ℝ := ∑ i : ι, a i ^ 4
    have hS₂_eq : S₂ = ∑ i : ι, a i ^ 2 := fourierWeight_one_eq_sum_singleton f
    have hS₂_nn : 0 ≤ S₂ := fourierWeight_nonneg 1 f
    have ha0_S2 : a₀ ^ 2 + S₂ = 1 - ε := by
      have hsum := cubeExpect_fourierTruncProj_one_sq_add_tail f
      rw [hf.cubeExpect_sq, cubeExpect_fourierTruncProj_one_sq] at hsum
      dsimp [a₀, S₂, ε] at hsum ⊢; linarith
    have hdef : 4 * a₀ ^ 2 * S₂ + 2 * (S₂ ^ 2 - S₄) ≤ 39 * ε := hf.degree_one_defect_le_mul_tail
    have hS4_le_sq : S₄ ≤ S₂ ^ 2 := by
      rw [hS₂_eq, sq, Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
      simpa only [show a i ^ 4 = a i ^ 2 * a i ^ 2 by ring] using mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)) (sq_nonneg (a i))
    rcases le_or_gt S₂ (a₀ ^ 2) with hcase1 | hcase2
    · have hS2_bound : S₂ ≤ 20 * ε := by nlinarith
      let h : Ω[ι] → ℝ := if 0 ≤ a₀ then (fun _ ↦ 1) else (fun _ ↦ -1)
      have hh : IsSignedDictatorOrConst h := by
        by_cases ha0 : 0 ≤ a₀ <;>
          [rw [show h = fun _ ↦ 1 by simp [h, ha0]]; rw [show h = fun _ ↦ -1 by simp [h, ha0]]]
        · exact isSignedDictatorOrConst_iff.mpr (Or.inl rfl)
        · exact isSignedDictatorOrConst_iff.mpr (Or.inr (Or.inl rfl))
      have hinner : cubeInner f h = |a₀| := by
        by_cases ha0 : 0 ≤ a₀
        · rw [show h = fun _ ↦ 1 by simp [h, ha0], cubeInner_def]
          simp only [mul_one, ← fourierCoeff_empty, abs_of_nonneg ha0]; rfl
        · rw [show h = fun _ ↦ -1 by simp [h, ha0], cubeInner_def]
          simp only [mul_neg, mul_one, ← fourierCoeff_empty, fourierCoeff_neg,
            abs_of_neg (lt_of_not_ge ha0)]; rfl
      have habs_le1 : |a₀| ≤ 1 := by
        have hsq1 : |a₀| ^ 2 ≤ 1 := by rw [sq_abs]; linarith
        nlinarith [abs_nonneg a₀]
      have hone_sub : 1 - |a₀| ≤ ε + S₂ := by
        have hsq_le : a₀ ^ 2 ≤ |a₀| := by rw [← sq_abs]; nlinarith [abs_nonneg a₀]
        linarith
      refine ⟨h, hh, ?_⟩
      rw [hf.cubeExpect_sub_sq_eq_two_sub_two_mul_cubeInner hh.isBoolValued, hinner]; linarith
    · have hS2_pos : 0 < S₂ := by linarith
      have huniv : (Finset.univ : Finset ι).Nonempty := Finset.nonempty_of_ne_empty fun he ↦ by
        rw [hS₂_eq, he, Finset.sum_empty] at hS2_pos; exact lt_irrefl 0 hS2_pos
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : ι ↦ a i ^ 2) huniv
      let M : ℝ := a i₀ ^ 2
      have hM_le_S2 : M ≤ S₂ := by
        rw [hS₂_eq]; exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
      have hS4_le_M : S₄ ≤ M * S₂ := by
        rw [hS₂_eq, Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
        simpa only [show a i ^ 4 = a i ^ 2 * a i ^ 2 by ring] using
          mul_le_mul_of_nonneg_right (hi₀ i hi) (sq_nonneg (a i))
      have hcomb_pos : 0 ≤ 2 * a₀ ^ 2 + S₂ - M := by linarith [sq_nonneg a₀]
      have hmul_def : (2 * S₂) * (2 * a₀ ^ 2 + S₂ - M) ≤ 39 * ε := by nlinarith
      have hgap40 : 2 * a₀ ^ 2 + S₂ - M ≤ 40 * ε := by
        have h1 : (1 - ε) * (2 * a₀ ^ 2 + S₂ - M) ≤ 39 * ε :=
          (mul_le_mul_of_nonneg_right (by linarith : 1 - ε ≤ 2 * S₂) hcomb_pos).trans hmul_def
        nlinarith
      have hone_sub_M : 1 - M ≤ 41 * ε := by linarith [sq_nonneg a₀]
      let h : Ω[ι] → ℝ := if 0 ≤ a i₀ then (fun x ↦ σ (x i₀)) else (fun x ↦ -σ (x i₀))
      have hh : IsSignedDictatorOrConst h := by
        by_cases hai : 0 ≤ a i₀ <;> [rw [show h = fun x ↦ σ (x i₀) by simp [h, hai]];
          rw [show h = fun x ↦ -σ (x i₀) by simp [h, hai]]]
        · exact isSignedDictatorOrConst_iff.mpr (Or.inr (Or.inr ⟨i₀, Or.inl rfl⟩))
        · exact isSignedDictatorOrConst_iff.mpr (Or.inr (Or.inr ⟨i₀, Or.inr rfl⟩))
      have hinner : cubeInner f h = |a i₀| := by
        by_cases hai : 0 ≤ a i₀
        · rw [show h = fun x ↦ σ (x i₀) by simp [h, hai],
            show (fun x : Ω[ι] ↦ σ (x i₀)) = walshChar {i₀} from
              funext fun x ↦ (walshChar_singleton i₀ x).symm,
            ← fourierCoeff_def, abs_of_nonneg hai]
        · rw [show h = fun x ↦ -σ (x i₀) by simp [h, hai], cubeInner_def,
            show (fun x : Ω[ι] ↦ f x * -σ (x i₀)) = fun x ↦ -(f x * walshChar {i₀} x) from
              funext fun x ↦ by rw [walshChar_singleton]; ring,
            cubeExpect_neg, ← cubeInner_def, ← fourierCoeff_def, abs_of_neg (lt_of_not_ge hai)]
      have habs_le1 : |a i₀| ≤ 1 := by
        have hsq1 : |a i₀| ^ 2 ≤ 1 := by rw [sq_abs]; linarith [sq_nonneg a₀]
        nlinarith [abs_nonneg (a i₀)]
      have hone_sub_abs : 1 - |a i₀| ≤ 1 - M := by
        have hsq_le : M ≤ |a i₀| := by dsimp [M]; rw [← sq_abs]; nlinarith [abs_nonneg (a i₀)]
        linarith
      refine ⟨h, hh, ?_⟩
      rw [hf.cubeExpect_sub_sq_eq_two_sub_two_mul_cubeInner hh.isBoolValued, hinner]; linarith

/-- **$L^2$-Projection Form of the FKN Theorem**: for any Boolean-valued
$f : (\iota \to \mathrm{Bool}) \to \{\pm 1\}$, there exists a signed constant or signed dictator
$h$ within squared-$L^2$ distance $600\,\mathbb{E}[(f - f^{\le 1})^2]$ and disagreement
probability $150\,\mathbb{E}[(f - f^{\le 1})^2]$ of $f$. -/
theorem IsBoolValued.exists_isSignedDictatorOrConst_approx {f : Ω[ι] → ℝ} (hf : IsBoolValued f) :
    ∃ h : Ω[ι] → ℝ,
      IsSignedDictatorOrConst h ∧
      cubeExpect (fun x ↦ (f x - h x) ^ 2) ≤
        600 * cubeExpect (fun x ↦ (f x - fourierTruncProj 1 f x) ^ 2) ∧
      cubeDisagreeProb f h ≤
        150 * cubeExpect (fun x ↦ (f x - fourierTruncProj 1 f x) ^ 2) := by
  rw [cubeExpect_sub_fourierTruncProj_sq 1 f]; exact friedgut_kalai_naor hf

end FriedgutKalaiNaor

/-! ### Influential Coordinate Sets and Friedgut's Junta Approximation Theorem -/

section FriedgutJunta
variable {ι : Type*} [Fintype ι]

/-- Set of coordinates whose influence on $f$ strictly exceeds $\tau$:
$\{i \in \iota : \mathrm{Inf}_i[f] > \tau\}$. -/
def influentialCoords (τ : ℝ) (f : Ω[ι] → ℝ) : Finset ι :=
  Finset.univ.filter (fun i : ι ↦ τ < coordInf i f)

lemma influentialCoords_def (τ : ℝ) (f : Ω[ι] → ℝ) :
    influentialCoords τ f = Finset.univ.filter (fun i : ι ↦ τ < coordInf i f) := rfl

@[simp, grind =] lemma mem_influentialCoords_iff {τ : ℝ} {f : Ω[ι] → ℝ} {i : ι} :
    i ∈ influentialCoords τ f ↔ τ < coordInf i f := by simp [influentialCoords_def]

lemma coordInf_le_of_notMem_influentialCoords {τ : ℝ} {f : Ω[ι] → ℝ} {i : ι}
    (hi : i ∉ influentialCoords τ f) : coordInf i f ≤ τ :=
  le_of_not_gt (mt mem_influentialCoords_iff.mpr hi)

/-- Multiplicative Markov bound $\tau\,|\{i : \mathrm{Inf}_i[f] > \tau\}| \le \mathbf{I}[f]$ for
every $\tau \in \mathbb{R}$. -/
theorem mul_card_influentialCoords_le (τ : ℝ) (f : Ω[ι] → ℝ) :
    τ * ((influentialCoords τ f).card : ℝ) ≤ totalInf f := by
  calc τ * ((influentialCoords τ f).card : ℝ)
      = ∑ _ ∈ influentialCoords τ f, τ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ influentialCoords τ f, coordInf i f :=
        Finset.sum_le_sum fun i hi ↦ (mem_influentialCoords_iff.mp hi).le
    _ ≤ ∑ i : ι, coordInf i f := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun i _ _ ↦ coordInf_nonneg i f
    _ = totalInf f := (totalInf_def f).symm

/-- Markov cardinality bound $|\{i : \mathrm{Inf}_i[f] > \tau\}| \le \mathbf{I}[f] / \tau$ for
$\tau > 0$. -/
theorem card_influentialCoords_le {τ : ℝ} (hτ : 0 < τ) (f : Ω[ι] → ℝ) :
    ((influentialCoords τ f).card : ℝ) ≤ totalInf f / τ :=
  (le_div_iff₀ hτ).mpr (by rw [mul_comm]; exact mul_card_influentialCoords_le τ f)

private lemma rpow_three_halves_le_mul_of_le_sq {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s)
    (hxs : x ≤ s ^ 2) : x ^ ((3 : ℝ) / 2) ≤ s * x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [Real.zero_rpow (by norm_num : (3 : ℝ) / 2 ≠ 0)]
  · have hsq : √x ≤ s := (Real.sqrt_le_sqrt hxs).trans_eq (Real.sqrt_sq hs)
    rw [show x ^ ((3 : ℝ) / 2) = √x * x by
      rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 / 2 + 1 by ring, Real.rpow_add hx_pos,
        Real.rpow_one]]
    exact mul_le_mul_of_nonneg_right hsq hx

/-- Explicit coordinate subset $J_{\varepsilon}(f) := \{i \in \iota : \mathrm{Inf}_i[f] > \tau\}$
at threshold
$\tau = \varepsilon^2 / (4(\mathbf{I}[f] + 1)^2\,9^{\lfloor 2\mathbf{I}[f] / \varepsilon \rfloor})$
constructed in Friedgut's junta approximation theorem. -/
def friedgutJuntaCoords (ε : ℝ) (f : Ω[ι] → ℝ) : Finset ι :=
  influentialCoords
    (ε ^ 2 / (4 * (totalInf f + 1) ^ 2 * (9 : ℝ) ^ ⌊2 * totalInf f / ε⌋₊)) f

lemma friedgutJuntaCoords_def (ε : ℝ) (f : Ω[ι] → ℝ) :
    friedgutJuntaCoords ε f =
      influentialCoords
        (ε ^ 2 / (4 * (totalInf f + 1) ^ 2 * (9 : ℝ) ^ ⌊2 * totalInf f / ε⌋₊)) f := rfl

/-- Explicit Boolean-valued junta approximant
$g_{\varepsilon}(f) := \mathrm{round}(P_{J_{\varepsilon}(f)} f)$ in Friedgut's
junta approximation theorem. -/
def friedgutJunta (ε : ℝ) (f : Ω[ι] → ℝ) : Ω[ι] → ℝ :=
  boolRound (juntaProj (friedgutJuntaCoords ε f) f)

lemma friedgutJunta_def (ε : ℝ) (f : Ω[ι] → ℝ) :
    friedgutJunta ε f = boolRound (juntaProj (friedgutJuntaCoords ε f) f) := rfl

/-- The explicit Friedgut approximant `friedgutJunta ε f` takes values in $\{1, -1\}$. -/
theorem isBoolValued_friedgutJunta (ε : ℝ) (f : Ω[ι] → ℝ) : IsBoolValued (friedgutJunta ε f) :=
  isBoolValued_boolRound _

/-- The explicit Friedgut approximant `friedgutJunta ε f` depends only on
`friedgutJuntaCoords ε f`. -/
theorem dependsOnlyOn_friedgutJunta (ε : ℝ) (f : Ω[ι] → ℝ) :
    DependsOnlyOn (friedgutJuntaCoords ε f) (friedgutJunta ε f) :=
  (dependsOnlyOn_juntaProj _ f).boolRound

/-- Explicit specification of `BooleanFunction.friedgutJuntaCoords` and
`BooleanFunction.friedgutJunta` for any Boolean-valued $f$ and $\varepsilon > 0$. -/
theorem IsBoolValued.friedgutJunta_spec {f : Ω[ι] → ℝ} (hf : IsBoolValued f) {ε : ℝ}
    (hε : 0 < ε) :
    IsBoolValued (friedgutJunta ε f) ∧
      DependsOnlyOn (friedgutJuntaCoords ε f) (friedgutJunta ε f) ∧
      cubeDisagreeProb f (friedgutJunta ε f) ≤ ε ∧
      cubeExpect (fun x ↦ (f x - friedgutJunta ε f x) ^ 2) ≤ 4 * ε ∧
      ((friedgutJuntaCoords ε f).card : ℝ) ≤
        (4 * totalInf f * (totalInf f + 1) ^ 2 / ε ^ 2) *
          (9 : ℝ) ^ (2 * totalInf f / ε) := by
  let I : ℝ := totalInf f
  have hI_nn : 0 ≤ I := totalInf_nonneg f
  have hI1_pos : 0 < I + 1 := by linarith
  let d : ℕ := ⌊2 * I / ε⌋₊
  have hd_le : (d : ℝ) ≤ 2 * I / ε := Nat.floor_le (by positivity)
  have hd_lt : 2 * I / ε < (d : ℝ) + 1 := Nat.lt_floor_add_one (2 * I / ε)
  let s : ℝ := ε / (2 * (I + 1) * (3 : ℝ) ^ d)
  have hs_pos : 0 < s := by positivity
  let τ : ℝ := ε ^ 2 / (4 * (I + 1) ^ 2 * (9 : ℝ) ^ d)
  have hτ_pos : 0 < τ := by positivity
  have hτ_eq_sq : τ = s ^ 2 := by
    dsimp [τ, s]
    have h39 : ((3 : ℝ) ^ d) ^ 2 = (9 : ℝ) ^ d := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [div_pow, mul_pow, mul_pow, h39]; ring
  let J : Finset ι := friedgutJuntaCoords ε f
  have hcard : (J.card : ℝ) ≤ (4 * I * (I + 1) ^ 2 / ε ^ 2) * (9 : ℝ) ^ (2 * I / ε) := by
    have hc1 : (J.card : ℝ) ≤ I / τ := card_influentialCoords_le hτ_pos f
    have hc2 : I / τ = (4 * I * (I + 1) ^ 2 / ε ^ 2) * (9 : ℝ) ^ d := by
      dsimp [τ]; field_simp [hε.ne', hI1_pos.ne']
    have hc3 : ((9 : ℝ) ^ d : ℝ) ≤ (9 : ℝ) ^ (2 * I / ε) := by
      rw [← Real.rpow_natCast 9 d]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hd_le
    exact (hc1.trans_eq hc2).trans (mul_le_mul_of_nonneg_left hc3 (by positivity))
  have htail : cubeExpect (fun x ↦ (f x - juntaProj J f x) ^ 2) ≤ ε := by
    classical
    rw [cubeExpect_sub_juntaProj_sq J f]
    refine (hf.sum_not_subset_fourierCoeff_sq_le J d).trans ?_
    have hhigh : I / ((d : ℝ) + 1) ≤ ε / 2 := by
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) + 1) zero_lt_two]
      linarith [(div_lt_iff₀ hε).mp hd_lt]
    have hlow : (3 : ℝ) ^ d * ∑ i ∈ Finset.univ \ J, (coordInf i f) ^ ((3 : ℝ) / 2) ≤ ε / 2 := by
      have hsum_le : ∑ i ∈ Finset.univ \ J, (coordInf i f) ^ ((3 : ℝ) / 2) ≤ s * I := by
        calc ∑ i ∈ Finset.univ \ J, (coordInf i f) ^ ((3 : ℝ) / 2)
            ≤ ∑ i ∈ Finset.univ \ J, s * coordInf i f := Finset.sum_le_sum fun i hi ↦
              rpow_three_halves_le_mul_of_le_sq (coordInf_nonneg i f) hs_pos.le
                ((coordInf_le_of_notMem_influentialCoords (Finset.mem_sdiff.mp hi).2).trans_eq
                  hτ_eq_sq)
          _ = s * ∑ i ∈ Finset.univ \ J, coordInf i f := (Finset.mul_sum _ _ _).symm
          _ ≤ s * ∑ i : ι, coordInf i f := mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun j _ _ ↦ coordInf_nonneg j f) hs_pos.le
          _ = s * I := by rw [← totalInf_def]
      have h3s : (3 : ℝ) ^ d * (s * I) = (ε / 2) * (I / (I + 1)) := by
        dsimp [s]; field_simp [hI1_pos.ne']
      calc (3 : ℝ) ^ d * ∑ i ∈ Finset.univ \ J, (coordInf i f) ^ ((3 : ℝ) / 2)
          ≤ (3 : ℝ) ^ d * (s * I) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (ε / 2) * (I / (I + 1)) := h3s
        _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left ((div_le_one hI1_pos).mpr (by linarith))
            (by positivity)
        _ = ε / 2 := mul_one _
    linarith
  have hdis : cubeDisagreeProb f (friedgutJunta ε f) ≤ ε :=
    hf.cubeDisagreeProb_boolRound_le.trans htail
  have hl2 : cubeExpect (fun x ↦ (f x - friedgutJunta ε f x) ^ 2) ≤ 4 * ε := by
    rw [hf.cubeExpect_sub_sq_eq_four_mul_cubeDisagreeProb (isBoolValued_friedgutJunta ε f)]
    exact mul_le_mul_of_nonneg_left hdis (by norm_num)
  exact ⟨isBoolValued_friedgutJunta ε f, dependsOnlyOn_friedgutJunta ε f, hdis, hl2, hcard⟩

/-- **Friedgut's Junta Approximation Theorem**: for any finite index type $\iota$, any
Boolean-valued $f : (\iota \to \mathrm{Bool}) \to \{\pm 1\}$ with total influence
$\mathcal{I} = \mathbf{I}[f]$, and any $\varepsilon > 0$, there exist $J \subseteq \iota$ and a
Boolean-valued $J$-junta $g : (\iota \to \mathrm{Bool}) \to \{\pm 1\}$ such that
$\Pr_x[f(x) \ne g(x)] \le \varepsilon$, $\mathbb{E}[(f - g)^2] \le 4\,\varepsilon$, and
$|J| \le (4\mathcal{I}(\mathcal{I} + 1)^2 / \varepsilon^2)\,9^{2\mathcal{I} / \varepsilon}$. -/
theorem friedgut_junta {f : Ω[ι] → ℝ} (hf : IsBoolValued f) {ε : ℝ} (hε : 0 < ε) :
    ∃ (J : Finset ι) (g : Ω[ι] → ℝ),
      IsBoolValued g ∧ DependsOnlyOn J g ∧ cubeDisagreeProb f g ≤ ε ∧
      cubeExpect (fun x ↦ (f x - g x) ^ 2) ≤ 4 * ε ∧
      (J.card : ℝ) ≤
        (4 * totalInf f * (totalInf f + 1) ^ 2 / ε ^ 2) * (9 : ℝ) ^ (2 * totalInf f / ε) :=
  ⟨friedgutJuntaCoords ε f, friedgutJunta ε f, hf.friedgutJunta_spec hε⟩

end FriedgutJunta

/-! ### Three-Bit Majority and Non-Vacuity / Separation Witnesses -/

section Witnesses

/-- Three-variable Boolean majority function
$\mathrm{Maj}_3(x) = \frac{1}{2}(\chi_{\{0\}}(x) + \chi_{\{1\}}(x) + \chi_{\{2\}}(x) -
\chi_{\{0, 1, 2\}}(x))$ on $\mathrm{Fin}\,3 \to \mathrm{Bool}$. -/
def majThree (x : Ω[Fin 3]) : ℝ :=
  (1 / 2 : ℝ) * (walshChar {0} x + walshChar {1} x + walshChar {2} x - walshChar Finset.univ x)

lemma majThree_def (x : Ω[Fin 3]) : majThree x =
    (1 / 2 : ℝ) *
      (walshChar {0} x + walshChar {1} x + walshChar {2} x - walshChar Finset.univ x) := rfl

/-- Three-variable majority `majThree` is Boolean-valued ($\pm 1$). -/
theorem isBoolValued_majThree : IsBoolValued majThree := fun x ↦ by
  rw [majThree_def, walshChar_singleton, walshChar_singleton, walshChar_singleton, walshChar_def,
    Fin.prod_univ_three]
  rcases boolSign_eq_one_or_neg_one (x 0) with h0 | h0 <;>
    rcases boolSign_eq_one_or_neg_one (x 1) with h1 | h1 <;>
    rcases boolSign_eq_one_or_neg_one (x 2) with h2 | h2 <;> rw [h0, h1, h2] <;> norm_num

/-- Three-variable majority equals the sign rounding of the three-coordinate vote sum
$\sigma(x_0) + \sigma(x_1) + \sigma(x_2)$. -/
theorem majThree_eq_boolRound_sum (x : Ω[Fin 3]) :
    majThree x = boolRound (fun y ↦ σ (y 0) + σ (y 1) + σ (y 2)) x := by
  rw [majThree_def, boolRound_def, walshChar_singleton, walshChar_singleton, walshChar_singleton,
    walshChar_def, Fin.prod_univ_three]
  rcases boolSign_eq_one_or_neg_one (x 0) with h0 | h0 <;>
    rcases boolSign_eq_one_or_neg_one (x 1) with h1 | h1 <;>
    rcases boolSign_eq_one_or_neg_one (x 2) with h2 | h2 <;> simp [h0, h1, h2] <;> norm_num

private lemma fourierCoeff_majThree (S : Finset (Fin 3)) :
    fourierCoeff majThree S =
      (1 / 2 : ℝ) *
        ((if ({0} : Finset (Fin 3)) = S then 1 else 0) +
          (if ({1} : Finset (Fin 3)) = S then 1 else 0) +
          (if ({2} : Finset (Fin 3)) = S then 1 else 0) -
          (if (Finset.univ : Finset (Fin 3)) = S then 1 else 0)) := by
  change fourierCoeff (fun x ↦ (1 / 2 : ℝ) *
    (((walshChar {0} x + walshChar {1} x) + walshChar {2} x) - walshChar Finset.univ x)) S = _
  rw [fourierCoeff_smul, fourierCoeff_sub, fourierCoeff_add, fourierCoeff_add,
    fourierCoeff_walshChar, fourierCoeff_walshChar, fourierCoeff_walshChar, fourierCoeff_walshChar]

private lemma fourierCoeff_majThree_univ : fourierCoeff majThree Finset.univ = -1 / 2 := by
  have hne : ∀ i : Fin 3, ({i} : Finset (Fin 3)) ≠ Finset.univ := fun i h ↦ by
    simpa using congr_arg Finset.card h
  rw [fourierCoeff_majThree]; simp only [hne 0, hne 1, hne 2, ↓reduceIte]; norm_num

/-- Exact high-degree Walsh–Fourier energy of three-variable majority:
$\sum_{|S| > 1} \widehat{\mathrm{Maj}_3}(S)^2 = 1 / 4$. -/
theorem sum_high_degree_fourierCoeff_sq_majThree :
    (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 3) ↦ 1 < S.card),
      fourierCoeff majThree S ^ 2) = 1 / 4 := by
  rw [Finset.sum_eq_single (Finset.univ : Finset (Fin 3))]
  · rw [fourierCoeff_majThree_univ]; norm_num
  · intro S hS hSu
    have hne1 : ∀ i : Fin 3, ({i} : Finset (Fin 3)) ≠ S := fun i hEq ↦ by
      have hc := congr_arg Finset.card hEq; simp only [Finset.card_singleton] at hc
      exact absurd (hc ▸ (Finset.mem_filter.mp hS).2) (Nat.lt_irrefl 1)
    rw [fourierCoeff_majThree]; simp [hne1 0, hne1 1, hne1 2, Ne.symm hSu]
  · exact fun hm ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩) hm

/-- Three-variable majority is neither a signed constant nor a signed dictator. -/
theorem not_isSignedDictatorOrConst_majThree : ¬ IsSignedDictatorOrConst majThree := fun h ↦ by
  have hdeg := h.hasFourierDegreeLE_one (Finset.univ : Finset (Fin 3)) (by simp)
  rw [fourierCoeff_majThree_univ] at hdeg; norm_num at hdeg

/-- Exact total influence $\mathbf{I}[\mathrm{Maj}_3] = 3 / 2$. -/
theorem totalInf_majThree : totalInf majThree = 3 / 2 := by
  have hw1 : fourierWeight 1 majThree = 3 / 4 := by
    have hsum := cubeExpect_fourierTruncProj_one_sq_add_tail majThree
    have he0 : fourierCoeff majThree ∅ = 0 := by
      have hne : ∀ i : Fin 3, ({i} : Finset (Fin 3)) ≠ ∅ :=
        fun i ↦ (Finset.singleton_nonempty i).ne_empty
      rw [fourierCoeff_majThree]; simp [hne 0, hne 1, hne 2, Finset.univ_nonempty.ne_empty]
    rw [isBoolValued_majThree.cubeExpect_sq, cubeExpect_fourierTruncProj_one_sq,
      sum_high_degree_fourierCoeff_sq_majThree, he0] at hsum; linarith
  have hw2 : fourierWeight 2 majThree = 0 := by
    rw [fourierWeight_def]; refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hcard : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
    have hne1 : ∀ i : Fin 3, ({i} : Finset (Fin 3)) ≠ S := fun i hEq ↦ by
      have hc := congr_arg Finset.card hEq; simp [hcard] at hc
    have hne_u : (Finset.univ : Finset (Fin 3)) ≠ S := fun hEq ↦ by
      have hc := congr_arg Finset.card hEq; simp [hcard] at hc
    rw [fourierCoeff_majThree]; simp [hne1 0, hne1 1, hne1 2, hne_u]
  have hw3 : fourierWeight 3 majThree = 1 / 4 := by
    rw [fourierWeight_def, show (Finset.univ : Finset (Fin 3)).powersetCard 3 = {Finset.univ} by
      ext S; simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ Finset.eq_univ_of_card S (by simpa using h), fun h ↦ by simp [h]⟩,
      Finset.sum_singleton, fourierCoeff_majThree_univ]; norm_num
  rw [totalInf_eq_sum_fourierWeight, Fintype.card_fin,
    show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton,
    Nat.cast_one, Nat.cast_ofNat, hw1, hw2, hw3]; norm_num

/-- Active non-vacuity witness for FKN degree-one stability on `Fin 3 → Bool`: `majThree` is
Boolean-valued, is not a signed constant or signed dictator, has positive high-degree Fourier
weight $1 / 4$, has exact disagreement $1 / 4$ with the dictator $\chi_{\{0\}}$, and satisfies
the FKN stability bound. -/
theorem exists_fkn_majority_witness_fin_three :
    ∃ f : Ω[Fin 3] → ℝ, IsBoolValued f ∧ ¬ IsSignedDictatorOrConst f ∧
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 3) ↦ 1 < S.card), fourierCoeff f S ^ 2) =
        1 / 4 ∧
      cubeDisagreeProb f (walshChar {0}) = 1 / 4 ∧
      ∃ h : Ω[Fin 3] → ℝ, IsSignedDictatorOrConst h ∧
        cubeExpect (fun x ↦ (f x - h x) ^ 2) ≤ 150 ∧ cubeDisagreeProb f h ≤ 75 / 2 := by
  refine ⟨majThree, isBoolValued_majThree, not_isSignedDictatorOrConst_majThree,
    sum_high_degree_fourierCoeff_sq_majThree, ?_, ?_⟩
  · rw [isBoolValued_majThree.cubeDisagreeProb_eq_half_sub_half_mul_cubeInner
      (walshChar_eq_one_or_neg_one {0}), ← fourierCoeff_def, fourierCoeff_majThree]
    have h01 : ({1} : Finset (Fin 3)) ≠ {0} := by decide
    have h02 : ({2} : Finset (Fin 3)) ≠ {0} := by decide
    have hu0 : (Finset.univ : Finset (Fin 3)) ≠ {0} := by decide
    simp only [↓reduceIte, h01, h02, hu0]; norm_num
  · obtain ⟨h, hh, hl2, hdis⟩ := friedgut_kalai_naor isBoolValued_majThree
    rw [sum_high_degree_fourierCoeff_sq_majThree] at hl2 hdis
    exact ⟨h, hh, by linarith, by linarith⟩

/-- Active non-vacuity witness for Friedgut's junta approximation theorem on `Fin 3 → Bool` with
positive total influence $3 / 2$ and error parameter $\varepsilon = 1 / 2 \in (0, 1)$. -/
theorem exists_friedgut_junta_witness_fin_three :
    ∃ (f : Ω[Fin 3] → ℝ) (ε : ℝ), IsBoolValued f ∧ 0 < totalInf f ∧ 0 < ε ∧ ε < 1 ∧
      ∃ (J : Finset (Fin 3)) (g : Ω[Fin 3] → ℝ), IsBoolValued g ∧ DependsOnlyOn J g ∧
        cubeDisagreeProb f g ≤ ε ∧ cubeExpect (fun x ↦ (f x - g x) ^ 2) ≤ 4 * ε ∧
        (J.card : ℝ) ≤
          (4 * totalInf f * (totalInf f + 1) ^ 2 / ε ^ 2) * (9 : ℝ) ^ (2 * totalInf f / ε) := by
  refine ⟨majThree, 1 / 2, isBoolValued_majThree, ?_, by norm_num, by norm_num,
    friedgut_junta isBoolValued_majThree (by norm_num)⟩
  rw [totalInf_majThree]; norm_num

/-- Coordinate-separation witness for `BooleanFunction.influentialCoords` on `Fin 2 → Bool`: for
the first-coordinate dictator $\chi_{\{0\}}$, coordinate $0$ belongs to `influentialCoords (1 / 2)`
while coordinate $1$ does not. -/
lemma exists_influentialCoords_separation_fin_two :
    ∃ f : Ω[Fin 2] → ℝ, IsBoolValued f ∧
      (0 : Fin 2) ∈ influentialCoords (1 / 2) f ∧ (1 : Fin 2) ∉ influentialCoords (1 / 2) f := by
  let f : Ω[Fin 2] → ℝ := walshChar {0}
  have hc0 : coordInf (0 : Fin 2) f = 1 := by
    rw [coordInf_eq_sum_fourierCoeff_sq, Finset.sum_eq_single ({0} : Finset (Fin 2))
      (fun S _ hS ↦ by simp [f, fourierCoeff_walshChar, Ne.symm hS])
      (fun hm ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩) hm)]
    simp [f, fourierCoeff_walshChar]
  have hc1 : coordInf (1 : Fin 2) f = 0 := by
    rw [coordInf_eq_sum_fourierCoeff_sq]; refine Finset.sum_eq_zero fun S hS ↦ ?_
    have h0S : ({0} : Finset (Fin 2)) ≠ S := fun hEq ↦ by
      have hmem : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) := hEq ▸ (Finset.mem_filter.mp hS).2
      simp at hmem
    simp [f, fourierCoeff_walshChar, h0S]
  exact ⟨f, walshChar_eq_one_or_neg_one {0}, mem_influentialCoords_iff.mpr (by linarith),
    fun hm ↦ by linarith [mem_influentialCoords_iff.mp hm]⟩

end Witnesses

end BooleanFunction
