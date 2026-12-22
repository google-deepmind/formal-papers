module

public import PaperLib.Analysis.BooleanFunction.BohnenblustHille
public import PaperLib.Analysis.BooleanFunction.BohnenblustHilleInterpolation

import PaperLib.Analysis.BooleanFunction.DirectedIsoperimetry
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities

/-!
# Unconditional Subexponential Discrete Bohnenblust–Hille and Level-$\ell$ $\ell_1$ Growth

This module derives the dimension-unrestricted discrete Bohnenblust–Hille inequality on the Boolean
hypercube, gives a complete unconditional proof of the Defant–Mastyło–Pérez subexponential bound
for the optimal discrete Bohnenblust–Hille constants under standard Lean axioms, and derives
level-$\ell$ $\ell_1$-Fourier growth consequences:

1. **Dimension-unrestricted Bohnenblust–Hille inequality and level-$\ell$ $\ell_1$-Fourier growth**:
   lifting bounded-degree polynomials across disjoint-sum hypercubes $\Omega_{\iota \oplus
   \mathrm{Fin}\,d}$ removes the dimension constraint $d \le |\iota|$ from
   `BooleanFunction.HasFourierDegreeLE.sum_rpow_fourierCoeff_le_sharp_of_le_card`, and combining
   Hölder's inequality over $\binom{n}{\ell}$ level-$\ell$ subsets with Figiel's Rademacher
   projection inequality yields the level-$\ell$ $\ell_1$-Fourier growth bounds in terms of
   `BooleanFunction.discreteBohnenblustHilleConst`.
2. **Defant–Mastyło–Pérez subexponential Bohnenblust–Hille theorem**
   (`BooleanFunction.defant_mastylo_perez_bohnenblustHille`; Defant, Mastyło, and Pérez,
   *Math. Ann.* 374 (2019), 653–680, Theorem 1; *J. Funct. Anal.* 275 (2018), 3115–3147,
   Theorem 4.2): existence of a universal constant $\kappa > 0$ such that
   $B_d^{\{\pm 1\}} \le \exp(\kappa\sqrt{d\log d})$ for all $d \ge 1$, proved by partitioning into
   small degrees $d < 1296$ (via `bhPolyConst`) and large degrees $d \ge 1296$ with level cutoff
   $k = \lfloor \sqrt{d / \log d} \rfloor$ and ray-shift parameter $r = k / d$ combining
   `sum_powersetCard_rpow_fourierCoeff_le_hypercontractive` with levelwise homogeneous bounds,
   together with subexponential consequences for global $\ell_{2d / (d + 1)}$ and level-$\ell$
   $\ell_1$ Walsh–Fourier norms.
3. **Degree-one base case and positivity sharpness**: exact validity at $d = 1$ for all
   $\kappa \in \mathbb{R}$, and refutation of any nonpositive constant $\kappa \le 0$ at $d = 2$ via
   $\sqrt{2} \le B_2^{\{\pm 1\}}$.

## Main declarations

- `BooleanFunction.HasFourierDegreeLE.sum_rpow_fourierCoeff_le_discreteBohnenblustHilleConst`,
  `BooleanFunction.HasFourierDegreeLE.sum_rpow_fourierCoeff_le_discreteBohnenblustHilleConst_fin`:
  dimension-unrestricted sharp discrete Bohnenblust–Hille inequality for all $d \ge 1$ and finite
  index types $\iota$.
- `BooleanFunction.sum_powersetCard_rpow_fourierCoeff_le_discreteBohnenblustHilleConst`,
  `BooleanFunction.sum_powersetCard_abs_fourierCoeff_le_norm_fourierLevelProj`,
  `BooleanFunction.HasFourierDegreeLE.sum_powersetCard_abs_fourierCoeff_le_chebyshevTildeCoeff`,
  `BooleanFunction.HasFourierDegreeLE.sum_powersetCard_abs_fourierCoeff_le_factorial`:
  level-$\ell$ $\ell_1$-Fourier growth bounds via Hölder's inequality and Figiel's projection bound.
- `BooleanFunction.defant_mastylo_perez_bohnenblustHille`: unconditional proof of the
  Defant–Mastyło–Pérez subexponential bound $B_d^{\{\pm 1\}} \le \exp(\kappa\sqrt{d\log d})$.
- `BooleanFunction.exists_subexponential_bohnenblustHille_bound`,
  `BooleanFunction.exists_subexponential_level_l1_fourierCoeff_bound`: unconditional subexponential
  $\ell_{2d / (d + 1)}$ and level-$\ell$ $\ell_1$ Walsh–Fourier bounds.
- `BooleanFunction.discreteBohnenblustHilleConst_one_eq_exp_sqrt_log`,
  `BooleanFunction.not_forall_discreteBohnenblustHilleConst_le_exp_of_nonpos`: degree-one base
  case and $\kappa > 0$ sharpness counterexample.

## References

* Alexandros Eskenazis, Paata Ivanisvili, *Learning low-degree functions from a logarithmic
  number of random queries*, arXiv:2109.10162 (2021) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

namespace BooleanFunction

open scoped BigOperators BooleanFunction

local notation "Ω[" ι "]" => (ι → Bool)

private lemma norm_eq_of_fintype {ι : Type*} (inst₁ inst₂ : Fintype Ω[ι]) (f : Ω[ι] → ℝ) :
    @norm (Ω[ι] → ℝ)
        (@NormedRing.toNorm _ (@Pi.normedRing _ (fun _ ↦ ℝ) inst₁ _)) f =
      @norm (Ω[ι] → ℝ)
        (@NormedRing.toNorm _ (@Pi.normedRing _ (fun _ ↦ ℝ) inst₂ _)) f := by
  obtain rfl := Subsingleton.elim inst₁ inst₂; rfl

/-! ### Section 1: Dimension-Unrestricted Bohnenblust–Hille and Level-$\ell$ $\ell_1$ Growth -/

section DimensionUnrestrictedAndLevelL1

private lemma walshChar_sum_elim {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] (T : Finset (ι₁ ⊕ ι₂)) (x : Ω[ι₁]) (y : Ω[ι₂]) :
    walshChar T (Sum.elim x y) =
      walshChar (Finset.univ.filter (fun i : ι₁ ↦ Sum.inl i ∈ T)) x *
        walshChar (Finset.univ.filter (fun j : ι₂ ↦ Sum.inr j ∈ T)) y := by
  let TL : Finset ι₁ := Finset.univ.filter (fun i : ι₁ ↦ Sum.inl i ∈ T)
  let TR : Finset ι₂ := Finset.univ.filter (fun j : ι₂ ↦ Sum.inr j ∈ T)
  have hT : T = TL.map Function.Embedding.inl ∪ TR.map Function.Embedding.inr := by
    ext (i | j) <;> simp [TL, TR]
  have hdisj : Disjoint (TL.map Function.Embedding.inl) (TR.map Function.Embedding.inr) := by
    rw [Finset.disjoint_left]
    intro z hzL hzR
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hzL
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hzR
    exact Sum.inl_ne_inr hj.symm
  conv_lhs => rw [hT]
  rw [walshChar_def, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map,
    walshChar_def, walshChar_def]
  rfl

private def liftInl (ι₂ : Type*) {ι₁ : Type*} (f : Ω[ι₁] → ℝ) (z : Ω[ι₁ ⊕ ι₂]) : ℝ :=
  f (z ∘ Sum.inl)

private lemma fourierCoeff_liftInl {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] (f : Ω[ι₁] → ℝ) (T : Finset (ι₁ ⊕ ι₂)) :
    fourierCoeff (liftInl ι₂ f) T =
      if (Finset.univ.filter (fun j : ι₂ ↦ Sum.inr j ∈ T)).Nonempty then 0
      else fourierCoeff f (Finset.univ.filter (fun i : ι₁ ↦ Sum.inl i ∈ T)) := by
  rw [fourierCoeff_def, cubeInner_def, cubeExpect_sum_elim]
  have hinner :
      (fun x : Ω[ι₁] ↦
        cubeExpect (fun y : Ω[ι₂] ↦ liftInl ι₂ f (Sum.elim x y) * walshChar T (Sum.elim x y))) =
      fun x : Ω[ι₁] ↦
        cubeExpect (walshChar (Finset.univ.filter (fun j : ι₂ ↦ Sum.inr j ∈ T))) *
          (f x * walshChar (Finset.univ.filter (fun i : ι₁ ↦ Sum.inl i ∈ T)) x) := by
    ext x
    have hcomp (y : Ω[ι₂]) : liftInl ι₂ f (Sum.elim x y) = f x := rfl
    simp_rw [hcomp, walshChar_sum_elim T x, ← mul_assoc, cubeExpect_smul]
    ring
  rw [hinner, cubeExpect_smul, ← cubeInner_def, ← fourierCoeff_def, cubeExpect_walshChar]
  split_ifs <;> ring

private lemma norm_liftInl {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (f : Ω[ι₁] → ℝ) :
    ‖liftInl ι₂ f‖ = ‖f‖ := by
  refine le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr fun z ↦ by
      simpa only [Real.norm_eq_abs, liftInl] using norm_le_pi_norm f (z ∘ Sum.inl))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg (liftInl ι₂ f))).mpr fun x ↦ ?_)
  have hx : f x = liftInl ι₂ f (Sum.elim x (fun _ ↦ false)) := rfl
  rw [hx]
  simpa only [Real.norm_eq_abs] using
    norm_le_pi_norm (liftInl ι₂ f) (Sum.elim x (fun _ ↦ false))

/-- **Dimension-unrestricted sharp discrete Bohnenblust–Hille inequality**: for every finite index
type $\iota$ (without assuming $d \le |\iota|$), every degree $d \ge 1$, and every
$f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ of Walsh–Fourier degree at most $d$,
$\bigl(\sum_{S \subseteq \iota} |\widehat{f}(S)|^{2d/(d+1)}\bigr)^{(d+1)/(2d)} \le
B_d^{\{\pm 1\}}\,\|f\|_\infty$. -/
theorem HasFourierDegreeLE.sum_rpow_fourierCoeff_le_discreteBohnenblustHilleConst
    {ι : Type*} [Fintype ι] {d : ℕ} (hd : 1 ≤ d) {f : Ω[ι] → ℝ} (hf : HasFourierDegreeLE d f) :
    (∑ S : Finset ι, |fourierCoeff f S| ^ TauCeti.bhExponent d) ^
        (1 / TauCeti.bhExponent d) ≤
      discreteBohnenblustHilleConst d * ‖f‖ := by
  classical
  let inlEmb : ι ↪ ι ⊕ Fin d := Function.Embedding.inl
  have hf'_deg : HasFourierDegreeLE d (liftInl (Fin d) f) := fun T hT ↦ by
    rw [fourierCoeff_liftInl]
    split_ifs with hTR
    · rfl
    · refine hf _ (hT.trans_le ?_)
      have hsub : T ⊆ (Finset.univ.filter (fun i : ι ↦ Sum.inl i ∈ T)).map inlEmb := by
        intro z hz
        rcases z with i | j
        · exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hz⟩, rfl⟩
        · exact False.elim (hTR ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hz⟩⟩)
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_map])
  have hcard : d ≤ Fintype.card (ι ⊕ Fin d) := by
    rw [Fintype.card_sum, Fintype.card_fin]; omega
  have hbh := hf'_deg.sum_rpow_fourierCoeff_le_sharp_of_le_card hd hcard
  have hp0 : 0 < TauCeti.bhExponent d := TauCeti.bhExponent_pos hd
  have hsum_map :
      (∑ S : Finset ι,
          |fourierCoeff (liftInl (Fin d) f) (S.map inlEmb)| ^ TauCeti.bhExponent d) =
        ∑ S : Finset ι, |fourierCoeff f S| ^ TauCeti.bhExponent d := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [fourierCoeff_liftInl]
    have hTR : ¬ (Finset.univ.filter (fun j : Fin d ↦ Sum.inr j ∈ S.map inlEmb)).Nonempty := by
      simp [inlEmb]
    have hTL : Finset.univ.filter (fun i : ι ↦ Sum.inl i ∈ S.map inlEmb) = S := by
      ext i; simp [inlEmb]
    simp only [hTR, ↓reduceIte, hTL]
  have hsum_sub :
      (∑ S : Finset ι,
          |fourierCoeff (liftInl (Fin d) f) (S.map inlEmb)| ^ TauCeti.bhExponent d) =
        ∑ T : Finset (ι ⊕ Fin d),
          |fourierCoeff (liftInl (Fin d) f) T| ^ TauCeti.bhExponent d := by
    rw [← Finset.sum_image
      (f := fun T ↦ |fourierCoeff (liftInl (Fin d) f) T| ^ TauCeti.bhExponent d)
      (g := fun S : Finset ι ↦ S.map inlEmb)
      (fun _ _ _ _ h ↦ Finset.map_injective inlEmb h)]
    refine Finset.sum_subset (Finset.subset_univ _) fun T _ hnot ↦ ?_
    have hTR : (Finset.univ.filter (fun j : Fin d ↦ Sum.inr j ∈ T)).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      refine hnot (Finset.mem_image.mpr ⟨Finset.univ.filter (fun i : ι ↦ Sum.inl i ∈ T),
        Finset.mem_univ _, ?_⟩)
      ext (i | j)
      · simp [inlEmb]
      · simp only [inlEmb, Finset.mem_map, Function.Embedding.inl_apply,
          reduceCtorEq, and_false, exists_false, false_iff]
        intro hj
        have hmem : j ∈ (∅ : Finset (Fin d)) :=
          h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
        exact Finset.notMem_empty j hmem
    rw [fourierCoeff_liftInl]
    simp only [hTR, ↓reduceIte, abs_zero, Real.zero_rpow hp0.ne']
  rwa [norm_liftInl f, ← hsum_sub, hsum_map] at hbh

/-- Dimension-unrestricted sharp discrete Bohnenblust–Hille inequality on `Fin n → Bool` for all
$d \ge 1$ and $n \in \mathbb{N}$. -/
theorem HasFourierDegreeLE.sum_rpow_fourierCoeff_le_discreteBohnenblustHilleConst_fin
    {d n : ℕ} (hd : 1 ≤ d) {f : Ω[Fin n] → ℝ} (hf : HasFourierDegreeLE d f) :
    (∑ S : Finset (Fin n), |fourierCoeff f S| ^ TauCeti.bhExponent d) ^
        (1 / TauCeti.bhExponent d) ≤
      discreteBohnenblustHilleConst d * ‖f‖ := by
  simpa only [norm_eq_of_fintype instFintypeBoolCube Pi.instFintype f] using
    hf.sum_rpow_fourierCoeff_le_discreteBohnenblustHilleConst hd

private lemma fourierCoeff_fourierLevelProj {ι : Type*} [Fintype ι] (k : ℕ) (f : Ω[ι] → ℝ)
    (S : Finset ι) :
    fourierCoeff (fourierLevelProj k f) S = if S.card = k then fourierCoeff f S else 0 := by
  classical
  change fourierCoeff (fun x ↦ ∑ T ∈ (Finset.univ : Finset ι).powersetCard k,
    fourierCoeff f T * walshChar T x) S = _
  rw [fourierCoeff_sum]
  simp_rw [fourierCoeff_smul, fourierCoeff_walshChar]
  split_ifs with hS
  · rw [Finset.sum_eq_single S (fun T _ hTS ↦ by simp [hTS])
      (fun hm ↦ absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩) hm)]
    simp
  · exact Finset.sum_eq_zero fun T hT ↦ by
      simp [show T ≠ S from fun h ↦ hS (h ▸ (Finset.mem_powersetCard.mp hT).2)]

private lemma hasFourierDegreeLE_fourierLevelProj {ι : Type*} [Fintype ι] (k : ℕ)
    (f : Ω[ι] → ℝ) : HasFourierDegreeLE k (fourierLevelProj k f) := fun S hS ↦ by
  simp [fourierCoeff_fourierLevelProj, hS.ne']

/-- **Homogeneous level-$\ell$ Bohnenblust–Hille bound with optimal constant
`discreteBohnenblustHilleConst ℓ`**: for every finite index type $\iota$, $\ell \ge 1$, and
$f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$,
$\bigl(\sum_{|S| = \ell} |\widehat{f}(S)|^{2\ell / (\ell + 1)}\bigr)^{(\ell + 1) / (2\ell)} \le
B_\ell^{\{\pm 1\}}\,\|f^{=\ell}\|_\infty$. -/
theorem sum_powersetCard_rpow_fourierCoeff_le_discreteBohnenblustHilleConst
    {ι : Type*} [Fintype ι] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (f : Ω[ι] → ℝ) :
    (∑ S ∈ (Finset.univ : Finset ι).powersetCard ℓ,
        |fourierCoeff f S| ^ TauCeti.bhExponent ℓ) ^ (1 / TauCeti.bhExponent ℓ) ≤
      discreteBohnenblustHilleConst ℓ * ‖fourierLevelProj ℓ f‖ := by
  have hbh :=
    (hasFourierDegreeLE_fourierLevelProj ℓ
      f).sum_rpow_fourierCoeff_le_discreteBohnenblustHilleConst hℓ
  have hp0 : 0 < TauCeti.bhExponent ℓ := TauCeti.bhExponent_pos hℓ
  refine (le_of_eq ?_).trans hbh
  congr 1
  have hite (S : Finset ι) :
      |fourierCoeff (fourierLevelProj ℓ f) S| ^ TauCeti.bhExponent ℓ =
        if S.card = ℓ then |fourierCoeff f S| ^ TauCeti.bhExponent ℓ else 0 := by
    rw [fourierCoeff_fourierLevelProj]
    split_ifs <;> simp [Real.zero_rpow hp0.ne']
  simp_rw [hite, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext S; simp [Finset.mem_powersetCard]

/-- **Level-$\ell$ $\ell_1$-Fourier growth bound in terms of $\|f^{=\ell}\|_\infty$**: for every
$\ell \ge 1$, $n \in \mathbb{N}$, and $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$,
$\sum_{|S| = \ell} |\widehat{f}(S)| \le \binom{n}{\ell}^{(\ell - 1) / (2\ell)} B_\ell^{\{\pm 1\}}
\|f^{=\ell}\|_\infty$. -/
theorem sum_powersetCard_abs_fourierCoeff_le_norm_fourierLevelProj
    {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (f : Ω[Fin n] → ℝ) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ, |fourierCoeff f S| ≤
      (n.choose ℓ : ℝ) ^ (((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ))) *
        discreteBohnenblustHilleConst ℓ * ‖fourierLevelProj ℓ f‖ := by
  let P : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard ℓ
  have hP_card : (P.card : ℝ) = (n.choose ℓ : ℝ) := by
    dsimp [P]; rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hholder :
      ∑ S ∈ P, |fourierCoeff f S| ≤
        (n.choose ℓ : ℝ) ^ (((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ))) *
          (∑ S ∈ P, |fourierCoeff f S| ^ TauCeti.bhExponent ℓ) ^
            (1 / TauCeti.bhExponent ℓ) := by
    rcases eq_or_lt_of_le hℓ with rfl | hℓ2
    · simp [TauCeti.bhExponent_one]
    · set p : ℝ := TauCeti.bhExponent ℓ
      set q : ℝ := 2 * (ℓ : ℝ) / ((ℓ : ℝ) - 1)
      have hℓ_gt1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ2
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := zero_lt_one.trans hℓ_gt1
      have hpq : p.HolderConjugate q := by
        rw [Real.holderConjugate_iff]
        dsimp [p, q]
        rw [TauCeti.bhExponent_def]
        refine ⟨?_, ?_⟩
        · rw [one_lt_div (by linarith)]; linarith
        · have hne1 : 2 * (ℓ : ℝ) ≠ 0 := by positivity
          have hne2 : (ℓ : ℝ) + 1 ≠ 0 := by positivity
          have hne3 : (ℓ : ℝ) - 1 ≠ 0 := by linarith
          field_simp; ring
      have hinner := Real.inner_le_Lp_mul_Lq P (fun _ ↦ (1 : ℝ))
        (fun S ↦ |fourierCoeff f S|) hpq.symm
      simpa [hP_card, q, abs_of_nonneg (abs_nonneg _)] using hinner
  have hbh :
      (∑ S ∈ P, |fourierCoeff f S| ^ TauCeti.bhExponent ℓ) ^ (1 / TauCeti.bhExponent ℓ) ≤
        discreteBohnenblustHilleConst ℓ * ‖fourierLevelProj ℓ f‖ := by
    simpa only [P,
      norm_eq_of_fintype instFintypeBoolCube Pi.instFintype (fourierLevelProj ℓ f)]
      using sum_powersetCard_rpow_fourierCoeff_le_discreteBohnenblustHilleConst hℓ f
  calc ∑ S ∈ P, |fourierCoeff f S|
      ≤ (n.choose ℓ : ℝ) ^ (((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ))) *
          (∑ S ∈ P, |fourierCoeff f S| ^ TauCeti.bhExponent ℓ) ^
            (1 / TauCeti.bhExponent ℓ) := hholder
    _ ≤ (n.choose ℓ : ℝ) ^ (((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ))) *
          (discreteBohnenblustHilleConst ℓ * ‖fourierLevelProj ℓ f‖) :=
        mul_le_mul_of_nonneg_left hbh (by positivity)
    _ = (n.choose ℓ : ℝ) ^ (((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ))) *
          discreteBohnenblustHilleConst ℓ * ‖fourierLevelProj ℓ f‖ := by ring

/-- **Level-$\ell$ $\ell_1$-Fourier growth bound with Chebyshev coefficient
$|\tilde{c}(d, \ell)|$**:
for every $d, n \in \mathbb{N}$, $\ell \ge 1$, and $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to
\mathbb{R}$ of Walsh–Fourier degree at most $d$,
$\sum_{|S| = \ell} |\widehat{f}(S)| \le \binom{n}{\ell}^{(\ell - 1) / (2\ell)} B_\ell^{\{\pm 1\}}
|\tilde{c}(d, \ell)|\,\|f\|_\infty$. -/
theorem HasFourierDegreeLE.sum_powersetCard_abs_fourierCoeff_le_chebyshevTildeCoeff
    {d ℓ n : ℕ} (hℓ : 1 ≤ ℓ) {f : Ω[Fin n] → ℝ} (hf : HasFourierDegreeLE d f) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ, |fourierCoeff f S| ≤
      (n.choose ℓ : ℝ) ^ (((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ))) *
        discreteBohnenblustHilleConst ℓ *
        |Polynomial.Chebyshev.chebyshevTildeCoeff d ℓ| * ‖f‖ := by
  have h1 := sum_powersetCard_abs_fourierCoeff_le_norm_fourierLevelProj hℓ f
  have h2 : ‖fourierLevelProj ℓ f‖ ≤ |Polynomial.Chebyshev.chebyshevTildeCoeff d ℓ| * ‖f‖ := by
    simpa only [norm_eq_of_fintype instFintypeBoolCube Pi.instFintype] using
      hf.norm_fourierLevelProj_le ℓ
  have hB : 0 ≤ (n.choose ℓ : ℝ) ^ (((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ))) *
      discreteBohnenblustHilleConst ℓ :=
    mul_nonneg (by positivity) (discreteBohnenblustHilleConst_pos hℓ).le
  calc ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ, |fourierCoeff f S|
      ≤ (n.choose ℓ : ℝ) ^ (((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ))) *
          discreteBohnenblustHilleConst ℓ * ‖fourierLevelProj ℓ f‖ := h1
    _ ≤ (n.choose ℓ : ℝ) ^ (((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ))) *
          discreteBohnenblustHilleConst ℓ *
          (|Polynomial.Chebyshev.chebyshevTildeCoeff d ℓ| * ‖f‖) :=
        mul_le_mul_of_nonneg_left h2 hB
    _ = (n.choose ℓ : ℝ) ^ (((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ))) *
          discreteBohnenblustHilleConst ℓ *
          |Polynomial.Chebyshev.chebyshevTildeCoeff d ℓ| * ‖f‖ := by ring

/-- **Level-$\ell$ $\ell_1$-Fourier growth bound with factorial factor $d^\ell / \ell!$**:
for every $d, n \in \mathbb{N}$, $\ell \ge 1$, and $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to
\mathbb{R}$ of Walsh–Fourier degree at most $d$,
$\sum_{|S| = \ell} |\widehat{f}(S)| \le \binom{n}{\ell}^{(\ell - 1) / (2\ell)} B_\ell^{\{\pm 1\}}
\frac{d^\ell}{\ell!}\,\|f\|_\infty$. -/
theorem HasFourierDegreeLE.sum_powersetCard_abs_fourierCoeff_le_factorial
    {d ℓ n : ℕ} (hℓ : 1 ≤ ℓ) {f : Ω[Fin n] → ℝ} (hf : HasFourierDegreeLE d f) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ, |fourierCoeff f S| ≤
      (n.choose ℓ : ℝ) ^ (((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ))) *
        discreteBohnenblustHilleConst ℓ *
        ((d : ℝ) ^ ℓ / (ℓ.factorial : ℝ)) * ‖f‖ := by
  have h1 := sum_powersetCard_abs_fourierCoeff_le_norm_fourierLevelProj hℓ f
  have h2 : ‖fourierLevelProj ℓ f‖ ≤ ((d : ℝ) ^ ℓ / (ℓ.factorial : ℝ)) * ‖f‖ := by
    simpa only [norm_eq_of_fintype instFintypeBoolCube Pi.instFintype] using
      hf.norm_fourierLevelProj_le_factorial ℓ
  have hB : 0 ≤ (n.choose ℓ : ℝ) ^ (((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ))) *
      discreteBohnenblustHilleConst ℓ :=
    mul_nonneg (by positivity) (discreteBohnenblustHilleConst_pos hℓ).le
  calc ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ, |fourierCoeff f S|
      ≤ (n.choose ℓ : ℝ) ^ (((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ))) *
          discreteBohnenblustHilleConst ℓ * ‖fourierLevelProj ℓ f‖ := h1
    _ ≤ (n.choose ℓ : ℝ) ^ (((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ))) *
          discreteBohnenblustHilleConst ℓ *
          (((d : ℝ) ^ ℓ / (ℓ.factorial : ℝ)) * ‖f‖) :=
        mul_le_mul_of_nonneg_left h2 hB
    _ = (n.choose ℓ : ℝ) ^ (((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ))) *
          discreteBohnenblustHilleConst ℓ *
          ((d : ℝ) ^ ℓ / (ℓ.factorial : ℝ)) * ‖f‖ := by ring

end DimensionUnrestrictedAndLevelL1

/-! ### Section 2: Defant–Mastyło–Pérez Subexponential Bohnenblust–Hille Theorem -/

section DefantMastyloPerezTheorem

private def dmpSmallRatio (d : ℕ) : ℝ :=
  Real.log (bhPolyConst d) / Real.sqrt ((d : ℝ) * Real.log (d : ℝ))

private def dmpConst : ℝ :=
  max ((Finset.Ico 2 1296).sup' ⟨2, by simp⟩ dmpSmallRatio) 9

private lemma nine_le_dmpConst : (9 : ℝ) ≤ dmpConst := le_max_right _ _

private lemma dmpConst_pos : 0 < dmpConst := by linarith [nine_le_dmpConst]

private lemma discreteBohnenblustHilleConst_le_exp_of_lt {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d < 1296) :
    discreteBohnenblustHilleConst d ≤
      Real.exp (dmpConst * Real.sqrt ((d : ℝ) * Real.log (d : ℝ))) := by
  rcases eq_or_lt_of_le hd1 with rfl | hd_gt1
  · simp [discreteBohnenblustHilleConst_one]
  · have hd_mem : d ∈ Finset.Ico 2 1296 := Finset.mem_Ico.mpr ⟨by omega, hd2⟩
    have hsup : dmpSmallRatio d ≤ dmpConst :=
      (Finset.le_sup' dmpSmallRatio hd_mem).trans (le_max_left _ _)
    have hdR_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hd_gt1
    have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos hdR_gt1
    have hsqrt_pos : 0 < Real.sqrt ((d : ℝ) * Real.log (d : ℝ)) :=
      Real.sqrt_pos.mpr (mul_pos (by positivity) hlog_pos)
    have hlog_le : Real.log (bhPolyConst d) ≤ dmpConst * Real.sqrt ((d : ℝ) * Real.log (d : ℝ)) :=
      by simpa only [dmpSmallRatio] using (div_le_iff₀ hsqrt_pos).mp hsup
    calc discreteBohnenblustHilleConst d
        ≤ bhPolyConst d := discreteBohnenblustHilleConst_le_bhPolyConst hd1
      _ = Real.exp (Real.log (bhPolyConst d)) := (Real.exp_log (bhPolyConst_pos d)).symm
      _ ≤ Real.exp (dmpConst * Real.sqrt ((d : ℝ) * Real.log (d : ℝ))) :=
          Real.exp_le_exp.mpr hlog_le

private lemma six_le_log_of_le {d : ℕ} (hd : 1296 ≤ d) : (6 : ℝ) ≤ Real.log (d : ℝ) := by
  have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hexp6 : Real.exp 6 < (1296 : ℝ) := by
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
    calc (Real.exp 1) ^ 6
        < (3 : ℝ) ^ 6 := pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)
      _ < (1296 : ℝ) := by norm_num
  have hlt : Real.exp 6 < (d : ℝ) := hexp6.trans_le (by exact_mod_cast hd)
  exact ((Real.lt_log_iff_exp_lt (by exact_mod_cast (by omega : 0 < d))).mpr hlt).le

private lemma div_log_ge_fiftyFour_of_le {d : ℕ} (hd : 1296 ≤ d) :
    (54 : ℝ) ≤ (d : ℝ) / Real.log (d : ℝ) := by
  let y : ℝ := Real.sqrt (Real.sqrt (d : ℝ))
  have hdR : (1296 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsqrt_ge : (36 : ℝ) ≤ Real.sqrt (d : ℝ) := by
    rw [show (36 : ℝ) = Real.sqrt (36 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have hy6 : (6 : ℝ) ≤ y := by
    dsimp [y]
    rw [show (6 : ℝ) = Real.sqrt (6 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have hy_pos : 0 < y := by linarith
  have hy4 : y ^ 4 = (d : ℝ) := by
    dsimp [y]
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]
  have hlog_eq : Real.log (d : ℝ) = 4 * Real.log y := by
    rw [← hy4, Real.log_pow]; norm_num
  have hlog_le : Real.log (d : ℝ) ≤ 4 * y := by
    rw [hlog_eq]
    linarith [Real.log_le_sub_one_of_pos hy_pos]
  have hlog_pos : 0 < Real.log (d : ℝ) := by linarith [six_le_log_of_le hd]
  calc (54 : ℝ) = (6 : ℝ) ^ 3 / 4 := by norm_num
    _ ≤ y ^ 3 / 4 := by gcongr
    _ = y ^ 4 / (4 * y) := by field_simp [hy_pos.ne']
    _ = (d : ℝ) / (4 * y) := by rw [hy4]
    _ ≤ (d : ℝ) / Real.log (d : ℝ) := div_le_div_of_nonneg_left (by positivity) hlog_pos hlog_le

private lemma abs_fourierCoeff_empty_le_norm {n : ℕ} (f : Ω[Fin n] → ℝ) :
    |fourierCoeff f ∅| ≤ ‖f‖ := by
  have hfm : fullMultilinearEval f (fun _ ↦ (0 : ℝ)) = fourierCoeff f ∅ := by
    rw [fullMultilinearEval_def, Finset.sum_eq_single (∅ : Finset (Fin n))]
    · simp
    · intro S _ hSne
      obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp hSne
      rw [Finset.prod_eq_zero hi (by simp), mul_zero]
    · simp
  rw [← hfm, norm_eq_of_fintype Pi.instFintype instFintypeBoolCube f]
  exact abs_fullMultilinearEval_le_norm f (fun _ ↦ by norm_num)

private lemma discreteBohnenblustHilleConst_le_exp_nine_of_ge {d : ℕ} (hd : 1296 ≤ d) :
    discreteBohnenblustHilleConst d ≤
      Real.exp (9 * Real.sqrt ((d : ℝ) * Real.log (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd1296 : (1296 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlog6 : (6 : ℝ) ≤ Real.log (d : ℝ) := six_le_log_of_le hd
  have hlog_pos : 0 < Real.log (d : ℝ) := by linarith
  have h54 : (54 : ℝ) ≤ (d : ℝ) / Real.log (d : ℝ) := div_log_ge_fiftyFour_of_le hd
  let w : ℝ := Real.sqrt ((d : ℝ) / Real.log (d : ℝ))
  have hw7 : (7 : ℝ) ≤ w := by
    dsimp [w]
    rw [show (7 : ℝ) = Real.sqrt (7 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have hw_pos : 0 < w := by linarith
  let k : ℕ := Nat.floor w
  have hk7 : 7 ≤ k := Nat.le_floor hw7
  have hk2 : 2 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_le_w : (k : ℝ) ≤ w := Nat.floor_le hw_pos.le
  have hw_lt_k1 : w < (k : ℝ) + 1 := Nat.lt_floor_add_one w
  have hkd4 : 4 * (k : ℝ) ≤ (d : ℝ) := by
    have hw_sq : w ^ 2 = (d : ℝ) / Real.log (d : ℝ) := Real.sq_sqrt (by positivity)
    have hw_le_d4 : w ≤ (d : ℝ) / 4 := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [hw_sq, div_pow]
      calc (d : ℝ) / Real.log (d : ℝ)
          ≤ (d : ℝ) / 1 := div_le_div_of_nonneg_left hd_pos.le zero_lt_one (by linarith)
        _ = (d : ℝ) := div_one _
        _ ≤ (d : ℝ) ^ 2 / 16 := by nlinarith
        _ = (d : ℝ) ^ 2 / 4 ^ 2 := by norm_num
    linarith
  have hkd_nat : k ≤ d := by
    have : (k : ℝ) ≤ (d : ℝ) := by linarith
    exact_mod_cast this
  let u : ℝ := Real.sqrt ((d : ℝ) * Real.log (d : ℝ))
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (mul_pos hd_pos hlog_pos)
  have hk_log_le : (k : ℝ) * Real.log (d : ℝ) ≤ u := by
    have hmul : w * Real.log (d : ℝ) = u := by
      rw [← Real.sqrt_sq (mul_nonneg hw_pos.le hlog_pos.le)]
      dsimp [w, u]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      congr 1
      field_simp [hlog_pos.ne']
    calc (k : ℝ) * Real.log (d : ℝ)
        ≤ w * Real.log (d : ℝ) := mul_le_mul_of_nonneg_right hk_le_w hlog_pos.le
      _ = u := hmul
  have hk_le_u : (k : ℝ) ≤ u := by
    calc (k : ℝ) ≤ (k : ℝ) * Real.log (d : ℝ) :=
          le_mul_of_one_le_right hk_pos.le (by linarith)
      _ ≤ u := hk_log_le
  have hlog_le_u : Real.log (d : ℝ) ≤ u := by
    calc Real.log (d : ℝ) = 1 * Real.log (d : ℝ) := (one_mul _).symm
      _ ≤ (k : ℝ) * Real.log (d : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 1 ≤ k)) hlog_pos.le
      _ ≤ u := hk_log_le
  have hd_div_km1 : (d : ℝ) / ((k : ℝ) - 1) ≤ 2 * u := by
    have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
      have : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk7
      linarith
    have hhalf_w : w / 2 ≤ (k : ℝ) - 1 := by linarith
    have hwu : (d : ℝ) / w = u := by
      have hmul : u * w = (d : ℝ) := by
        dsimp [w, u]
        rw [← Real.sqrt_mul (by positivity)]
        have heq : (d : ℝ) * Real.log (d : ℝ) * ((d : ℝ) / Real.log (d : ℝ)) = (d : ℝ) ^ 2 := by
          field_simp [hlog_pos.ne']
        rw [heq, Real.sqrt_sq hd_pos.le]
      exact (div_eq_iff hw_pos.ne').mpr hmul.symm
    calc (d : ℝ) / ((k : ℝ) - 1)
        ≤ (d : ℝ) / (w / 2) := div_le_div_of_nonneg_left hd_pos.le (by positivity) hhalf_w
      _ = 2 * ((d : ℝ) / w) := by ring
      _ = 2 * u := by rw [hwu]
  let r : ℝ := (k : ℝ) / (d : ℝ)
  have hr0 : 0 < r := div_pos hk_pos hd_pos
  have hr14 : r ≤ 1 / 4 := by
    dsimp [r]; rw [div_le_iff₀ hd_pos]; linarith
  have hr1 : r < 1 := by linarith
  have hpow2_le_d : (2 : ℝ) ^ k ≤ (d : ℝ) ^ k :=
    pow_le_pow_left₀ (by norm_num) (by linarith) k
  have hsqrt3_le_2 : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hd_three_k : (d : ℝ) ^ (3 * k) ≤ Real.exp (3 * u) := by
    calc (d : ℝ) ^ (3 * k)
        = (Real.exp (Real.log (d : ℝ))) ^ (3 * k) := by rw [Real.exp_log hd_pos]
      _ = Real.exp (((3 * k : ℕ) : ℝ) * Real.log (d : ℝ)) := by rw [Real.exp_natCast_mul]
      _ = Real.exp (3 * ((k : ℝ) * Real.log (d : ℝ))) := by push_cast; ring_nf
      _ ≤ Real.exp (3 * u) := Real.exp_le_exp.mpr (by linarith)
  refine discreteBohnenblustHilleConst_le_of_forall (by positivity) fun {n} _ f hf ↦ ?_
  have hp_pos : 0 < TauCeti.bhExponent d := TauCeti.bhExponent_pos (by omega)
  have hp_one : 1 ≤ TauCeti.bhExponent d := TauCeti.one_le_bhExponent (by omega)
  have hlevel (m : ℕ) (hm : m ∈ Finset.range (d + 1)) :
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
          |fourierCoeff f S| ^ TauCeti.bhExponent d) ^ (1 / TauCeti.bhExponent d) ≤
        Real.exp (7 * u) * ‖f‖ := by
    have hmd : m ≤ d := Finset.mem_range_succ_iff.mp hm
    by_cases hm0 : m = 0
    · subst hm0
      rw [Finset.powersetCard_zero, Finset.sum_singleton, ← Real.rpow_mul (abs_nonneg _),
        mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      have h1e : (1 : ℝ) ≤ Real.exp (7 * u) := Real.one_le_exp (by positivity)
      calc |fourierCoeff f ∅|
          ≤ ‖f‖ := abs_fourierCoeff_empty_le_norm f
        _ ≤ Real.exp (7 * u) * ‖f‖ := le_mul_of_one_le_left (norm_nonneg f) h1e
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hbm : TauCeti.bhExponent m ≤ TauCeti.bhExponent d := TauCeti.bhExponent_mono hmd
      have hmono := sum_abs_rpow_le_of_le
        ((Finset.univ : Finset (Fin n)).powersetCard m) (fourierCoeff f)
        (TauCeti.bhExponent_pos hm1) hbm
      by_cases hmk : m ≤ k
      · have hhom :
            (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
                |fourierCoeff f S| ^ TauCeti.bhExponent m) ^ (1 / TauCeti.bhExponent m) ≤
              (Real.sqrt 3) ^ (m - 1) * (m : ℝ) ^ m * ‖fourierLevelProj m f‖ := by
          simpa only [norm_eq_of_fintype instFintypeBoolCube Pi.instFintype] using
            sum_powersetCard_rpow_fourierCoeff_le hm1 f
        have hproj : ‖fourierLevelProj m f‖ ≤ ((d : ℝ) ^ m / (m.factorial : ℝ)) * ‖f‖ := by
          simpa only [norm_eq_of_fintype instFintypeBoolCube Pi.instFintype] using
            hf.norm_fourierLevelProj_le_factorial m
        have hcoeff_bnd :
            (Real.sqrt 3) ^ (m - 1) * (m : ℝ) ^ m * ((d : ℝ) ^ m / (m.factorial : ℝ)) ≤
              Real.exp (7 * u) := by
          have hm_fac : (1 : ℝ) ≤ (m.factorial : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos m)
          have hdiv : (d : ℝ) ^ m / (m.factorial : ℝ) ≤ (d : ℝ) ^ k :=
            (div_le_self (by positivity) hm_fac).trans
              (pow_le_pow_right₀ (by linarith) hmk)
          have hmm : (m : ℝ) ^ m ≤ (d : ℝ) ^ k :=
            (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hmd) m).trans
              (pow_le_pow_right₀ (by linarith) hmk)
          have h3m : (Real.sqrt 3) ^ (m - 1) ≤ (d : ℝ) ^ k :=
            ((pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt3_le_2 _).trans
              (pow_le_pow_right₀ (by norm_num) (by omega))).trans hpow2_le_d
          have hexp37 : Real.exp (3 * u) ≤ Real.exp (7 * u) :=
            Real.exp_le_exp.mpr (by linarith)
          calc (Real.sqrt 3) ^ (m - 1) * (m : ℝ) ^ m * ((d : ℝ) ^ m / (m.factorial : ℝ))
              ≤ (d : ℝ) ^ k * (d : ℝ) ^ k * (d : ℝ) ^ k :=
                mul_le_mul (mul_le_mul h3m hmm (by positivity) (by positivity))
                  hdiv (by positivity) (by positivity)
            _ = (d : ℝ) ^ (3 * k) := by ring
            _ ≤ Real.exp (3 * u) := hd_three_k
            _ ≤ Real.exp (7 * u) := hexp37
        calc (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
                |fourierCoeff f S| ^ TauCeti.bhExponent d) ^ (1 / TauCeti.bhExponent d)
            ≤ (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
                  |fourierCoeff f S| ^ TauCeti.bhExponent m) ^ (1 / TauCeti.bhExponent m) := hmono
          _ ≤ (Real.sqrt 3) ^ (m - 1) * (m : ℝ) ^ m * ‖fourierLevelProj m f‖ := hhom
          _ ≤ (Real.sqrt 3) ^ (m - 1) * (m : ℝ) ^ m *
                (((d : ℝ) ^ m / (m.factorial : ℝ)) * ‖f‖) :=
              mul_le_mul_of_nonneg_left hproj (by positivity)
          _ = ((Real.sqrt 3) ^ (m - 1) * (m : ℝ) ^ m *
                ((d : ℝ) ^ m / (m.factorial : ℝ))) * ‖f‖ := by ring
          _ ≤ Real.exp (7 * u) * ‖f‖ :=
              mul_le_mul_of_nonneg_right hcoeff_bnd (norm_nonneg f)
      · have hkm : k ≤ m := by omega
        have hhyp := sum_powersetCard_rpow_fourierCoeff_le_hypercontractive hk2 hkm hmd hr0 hr1 hf
        have hfac1 : ((1 - r)⁻¹) ^ (d - k) ≤ Real.exp (2 * u) := by
          have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr1
          have hinv : (1 - r)⁻¹ ≤ 1 + 2 * r :=
            (inv_le_iff_one_le_mul₀' h1mr_pos).mpr (by nlinarith)
          have h1e : (1 - r)⁻¹ ≤ Real.exp (2 * r) :=
            hinv.trans (by linarith [Real.add_one_le_exp (2 * r)])
          have he2 : ((d - k : ℕ) : ℝ) * (2 * r) ≤ 2 * u := by
            have hdk_le : ((d - k : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d k
            calc ((d - k : ℕ) : ℝ) * (2 * r)
                ≤ (d : ℝ) * (2 * r) := mul_le_mul_of_nonneg_right hdk_le (by positivity)
              _ = 2 * (k : ℝ) := by dsimp [r]; field_simp [hd_pos.ne']
              _ ≤ 2 * u := by linarith
          calc ((1 - r)⁻¹) ^ (d - k)
              ≤ (Real.exp (2 * r)) ^ (d - k) := pow_le_pow_left₀ (by positivity) h1e _
            _ = Real.exp (((d - k : ℕ) : ℝ) * (2 * r)) :=
                (Real.exp_natCast_mul (d - k) (2 * r)).symm
            _ ≤ Real.exp (2 * u) := Real.exp_le_exp.mpr he2
        have hfac2 :
            (TauCeti.bhExponent k - 1) ^ (-(((d - k : ℕ) : ℝ) / 2)) ≤ Real.exp (2 * u) := by
          have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
            have : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk7
            linarith
          have hbh_sub : TauCeti.bhExponent k - 1 = ((k : ℝ) - 1) / ((k : ℝ) + 1) := by
            rw [TauCeti.bhExponent_def]; field_simp; ring
          have hratio_eq :
              (((k : ℝ) - 1) / ((k : ℝ) + 1)) ^ (-(((d - k : ℕ) : ℝ) / 2)) =
                (((k : ℝ) + 1) / ((k : ℝ) - 1)) ^ (((d - k : ℕ) : ℝ) / 2) := by
            rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
          have hratio_le : ((k : ℝ) + 1) / ((k : ℝ) - 1) ≤ Real.exp (2 / ((k : ℝ) - 1)) := by
            have hsplit : ((k : ℝ) + 1) / ((k : ℝ) - 1) = 1 + 2 / ((k : ℝ) - 1) := by
              field_simp [hkm1_pos.ne']; ring
            rw [hsplit]
            linarith [Real.add_one_le_exp (2 / ((k : ℝ) - 1))]
          have hexp_le : (((d - k : ℕ) : ℝ) / 2) * (2 / ((k : ℝ) - 1)) ≤ 2 * u := by
            have hdk_le : ((d - k : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d k
            calc (((d - k : ℕ) : ℝ) / 2) * (2 / ((k : ℝ) - 1))
                = ((d - k : ℕ) : ℝ) / ((k : ℝ) - 1) := by ring
              _ ≤ (d : ℝ) / ((k : ℝ) - 1) := div_le_div_of_nonneg_right hdk_le hkm1_pos.le
              _ ≤ 2 * u := hd_div_km1
          rw [hbh_sub, hratio_eq]
          calc (((k : ℝ) + 1) / ((k : ℝ) - 1)) ^ (((d - k : ℕ) : ℝ) / 2)
              ≤ (Real.exp (2 / ((k : ℝ) - 1))) ^ (((d - k : ℕ) : ℝ) / 2) :=
                Real.rpow_le_rpow (by positivity) hratio_le (by positivity)
            _ = Real.exp ((2 / ((k : ℝ) - 1)) * (((d - k : ℕ) : ℝ) / 2)) :=
                (Real.exp_mul (2 / ((k : ℝ) - 1)) _).symm
            _ ≤ Real.exp (2 * u) := Real.exp_le_exp.mpr (by linarith)
        have hfac3 :
            (Real.sqrt 3) ^ (k - 1) * (k : ℝ) ^ k *
                ((r⁻¹) ^ k * ((d : ℝ) ^ k / (k.factorial : ℝ))) ≤
              Real.exp (3 * u) := by
          have hk_fac : (1 : ℝ) ≤ (k.factorial : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos k)
          have hkr : (k : ℝ) ^ k * (r⁻¹) ^ k = (d : ℝ) ^ k := by
            rw [← mul_pow]
            congr 1
            dsimp [r]
            field_simp [hk_pos.ne', hd_pos.ne']
          have h3k : (Real.sqrt 3) ^ (k - 1) ≤ (d : ℝ) ^ k :=
            ((pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt3_le_2 _).trans
              (pow_le_pow_right₀ (by norm_num) (by omega))).trans hpow2_le_d
          have hdivk : (d : ℝ) ^ k / (k.factorial : ℝ) ≤ (d : ℝ) ^ k :=
            div_le_self (by positivity) hk_fac
          calc (Real.sqrt 3) ^ (k - 1) * (k : ℝ) ^ k *
                  ((r⁻¹) ^ k * ((d : ℝ) ^ k / (k.factorial : ℝ)))
              = (Real.sqrt 3) ^ (k - 1) * ((k : ℝ) ^ k * (r⁻¹) ^ k) *
                  ((d : ℝ) ^ k / (k.factorial : ℝ)) := by ring
            _ ≤ (d : ℝ) ^ k * (d : ℝ) ^ k * (d : ℝ) ^ k := by
                rw [hkr]
                exact mul_le_mul (mul_le_mul_of_nonneg_right h3k (by positivity))
                  hdivk (by positivity) (by positivity)
            _ = (d : ℝ) ^ (3 * k) := by ring
            _ ≤ Real.exp (3 * u) := hd_three_k
        have hprod :
            ((1 - r)⁻¹) ^ (d - k) * (TauCeti.bhExponent k - 1) ^ (-(((d - k : ℕ) : ℝ) / 2)) *
                ((Real.sqrt 3) ^ (k - 1) * (k : ℝ) ^ k *
                  ((r⁻¹) ^ k * ((d : ℝ) ^ k / (k.factorial : ℝ)))) ≤
              Real.exp (7 * u) := by
          have hbh_sub_nn : 0 ≤ TauCeti.bhExponent k - 1 := by
            have := TauCeti.one_le_bhExponent (by omega : 1 ≤ k)
            linarith
          calc ((1 - r)⁻¹) ^ (d - k) * (TauCeti.bhExponent k - 1) ^ (-(((d - k : ℕ) : ℝ) / 2)) *
                  ((Real.sqrt 3) ^ (k - 1) * (k : ℝ) ^ k *
                    ((r⁻¹) ^ k * ((d : ℝ) ^ k / (k.factorial : ℝ))))
              ≤ Real.exp (2 * u) * Real.exp (2 * u) * Real.exp (3 * u) :=
                mul_le_mul
                  (mul_le_mul hfac1 hfac2 (Real.rpow_nonneg hbh_sub_nn _) (by positivity))
                  hfac3 (by positivity) (by positivity)
            _ = Real.exp (7 * u) := by
                rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
                |fourierCoeff f S| ^ TauCeti.bhExponent d) ^ (1 / TauCeti.bhExponent d)
            ≤ (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
                  |fourierCoeff f S| ^ TauCeti.bhExponent m) ^ (1 / TauCeti.bhExponent m) := hmono
          _ ≤ ((1 - r)⁻¹) ^ (d - k) * (TauCeti.bhExponent k - 1) ^ (-(((d - k : ℕ) : ℝ) / 2)) *
                ((Real.sqrt 3) ^ (k - 1) * (k : ℝ) ^ k *
                  ((r⁻¹) ^ k * ((d : ℝ) ^ k / (k.factorial : ℝ)))) * ‖f‖ := hhyp
          _ ≤ Real.exp (7 * u) * ‖f‖ := mul_le_mul_of_nonneg_right hprod (norm_nonneg f)
  have hlevel_pow (m : ℕ) (hm : m ∈ Finset.range (d + 1)) :
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
          |fourierCoeff f S| ^ TauCeti.bhExponent d ≤
        (Real.exp (7 * u) * ‖f‖) ^ TauCeti.bhExponent d := by
    have hSn :
        0 ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
          |fourierCoeff f S| ^ TauCeti.bhExponent d :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hle := Real.rpow_le_rpow (by positivity) (hlevel m hm) hp_pos.le
    rwa [← Real.rpow_mul hSn, one_div_mul_cancel hp_pos.ne', Real.rpow_one] at hle
  have hsum_split :
      (∑ S : Finset (Fin n), |fourierCoeff f S| ^ TauCeti.bhExponent d) =
        ∑ m ∈ Finset.range (d + 1),
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
            |fourierCoeff f S| ^ TauCeti.bhExponent d := by
    rw [← Finset.sum_biUnion]
    · refine (Finset.sum_subset (Finset.subset_univ _) fun S _ hS ↦ ?_).symm
      have hgt : d < S.card := by
        by_contra hle
        exact hS (Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_range.mpr (by omega),
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩⟩)
      rw [hf S hgt, abs_zero, Real.zero_rpow hp_pos.ne']
    · intro m₁ _ m₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro S hS₁ hS₂
      exact hne ((Finset.mem_powersetCard.mp hS₁).2.symm.trans (Finset.mem_powersetCard.mp hS₂).2)
  have hsum_le :
      (∑ S : Finset (Fin n), |fourierCoeff f S| ^ TauCeti.bhExponent d) ≤
        ((d : ℝ) + 1) * (Real.exp (7 * u) * ‖f‖) ^ TauCeti.bhExponent d := by
    rw [hsum_split]
    calc ∑ m ∈ Finset.range (d + 1),
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
            |fourierCoeff f S| ^ TauCeti.bhExponent d
        ≤ ∑ _m ∈ Finset.range (d + 1), (Real.exp (7 * u) * ‖f‖) ^ TauCeti.bhExponent d :=
          Finset.sum_le_sum hlevel_pow
      _ = ((d : ℝ) + 1) * (Real.exp (7 * u) * ‖f‖) ^ TauCeti.bhExponent d := by
          simp [Finset.card_range, nsmul_eq_mul]
  have hd1_le_exp : ((d : ℝ) + 1) ^ (1 / TauCeti.bhExponent d) ≤ Real.exp (2 * u) := by
    have hd1_rpow : ((d : ℝ) + 1) ^ (1 / TauCeti.bhExponent d) ≤ (d : ℝ) + 1 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ (d : ℝ) + 1)
          (div_le_one_of_le₀ hp_one hp_pos.le)
    have hd1_sq : (d : ℝ) + 1 ≤ (d : ℝ) ^ 2 := by nlinarith
    have hdsq_exp : (d : ℝ) ^ 2 = Real.exp (2 * Real.log (d : ℝ)) := by
      rw [show (2 : ℝ) * Real.log (d : ℝ) = ((2 : ℕ) : ℝ) * Real.log (d : ℝ) by norm_num,
        Real.exp_natCast_mul, Real.exp_log hd_pos]
    exact hd1_rpow.trans (hd1_sq.trans (hdsq_exp ▸ Real.exp_le_exp.mpr (by linarith)))
  calc (∑ S : Finset (Fin n), |fourierCoeff f S| ^ TauCeti.bhExponent d) ^
          (1 / TauCeti.bhExponent d)
      ≤ (((d : ℝ) + 1) * (Real.exp (7 * u) * ‖f‖) ^ TauCeti.bhExponent d) ^
          (1 / TauCeti.bhExponent d) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          hsum_le (by positivity)
    _ = ((d : ℝ) + 1) ^ (1 / TauCeti.bhExponent d) * (Real.exp (7 * u) * ‖f‖) := by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (by positivity) _),
          ← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    _ ≤ Real.exp (2 * u) * (Real.exp (7 * u) * ‖f‖) :=
        mul_le_mul_of_nonneg_right hd1_le_exp (by positivity)
    _ = Real.exp (9 * u) * ‖f‖ := by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

/-- **Defant–Mastyło–Pérez Subexponential Discrete Bohnenblust–Hille Theorem**
(Defant, Mastyło, and Pérez, *Math. Ann.* 374 (2019), 653–680, Theorem 1; *J. Funct. Anal.* 275
(2018), 3115–3147, Theorem 4.2): there exists a universal constant $\kappa > 0$ such that for
every degree $d \ge 1$, the optimal dimension-free discrete Bohnenblust–Hille constant satisfies
$B_d^{\{\pm 1\}} \le \exp\bigl(\kappa\sqrt{d\log d}\bigr)$. -/
theorem defant_mastylo_perez_bohnenblustHille :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ d : ℕ, 1 ≤ d →
        discreteBohnenblustHilleConst d ≤
          Real.exp (κ * Real.sqrt ((d : ℝ) * Real.log (d : ℝ))) := by
  refine ⟨dmpConst, dmpConst_pos, fun d hd ↦ ?_⟩
  by_cases hd_lt : d < 1296
  · exact discreteBohnenblustHilleConst_le_exp_of_lt hd hd_lt
  · have hd_ge : 1296 ≤ d := by omega
    refine (discreteBohnenblustHilleConst_le_exp_nine_of_ge hd_ge).trans (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonneg_right nine_le_dmpConst (Real.sqrt_nonneg _)

/-- **Subexponential Discrete Bohnenblust–Hille Inequality (`Fintype` Form)**: there exists a
universal constant $\kappa > 0$ such that for every finite index type $\iota$, every degree
$d \ge 1$, and every $f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ of Walsh–Fourier degree at
most $d$,
$\bigl(\sum_{S \subseteq \iota} |\widehat{f}(S)|^{2d / (d + 1)}\bigr)^{(d + 1) / (2d)} \le
\exp\bigl(\kappa\sqrt{d\log d}\bigr)\,\|f\|_\infty$. -/
theorem exists_subexponential_bohnenblustHille_bound :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ {ι : Type*} [Fintype ι] {d : ℕ}, 1 ≤ d →
        ∀ {f : (ι → Bool) → ℝ}, HasFourierDegreeLE d f →
          (∑ S : Finset ι, |fourierCoeff f S| ^ TauCeti.bhExponent d) ^
              (1 / TauCeti.bhExponent d) ≤
            Real.exp (κ * Real.sqrt ((d : ℝ) * Real.log (d : ℝ))) * ‖f‖ := by
  obtain ⟨κ, hκ_pos, hκ⟩ := defant_mastylo_perez_bohnenblustHille
  refine ⟨κ, hκ_pos, ?_⟩
  intro ι _ d hd f hf
  exact (hf.sum_rpow_fourierCoeff_le_discreteBohnenblustHilleConst hd).trans
    (mul_le_mul_of_nonneg_right (hκ d hd) (norm_nonneg f))

/-- **Subexponential Level-$\ell$ $\ell_1$-Fourier Growth Bound** (Defant–Mastyło–Pérez + Figiel):
there exists a universal constant $\kappa > 0$ such that for every $d, n \in \mathbb{N}$, every
$\ell \ge 1$, and every $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$ of
Walsh–Fourier degree at most $d$,
$\sum_{|S| = \ell} |\widehat{f}(S)| \le \binom{n}{\ell}^{(\ell - 1) / (2\ell)}
\exp\bigl(\kappa\sqrt{\ell\log\ell}\bigr)\,\frac{d^\ell}{\ell!}\,\|f\|_\infty$. -/
theorem exists_subexponential_level_l1_fourierCoeff_bound :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ {d ℓ n : ℕ}, 1 ≤ ℓ →
        ∀ {f : (Fin n → Bool) → ℝ}, HasFourierDegreeLE d f →
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard ℓ, |fourierCoeff f S| ≤
            (n.choose ℓ : ℝ) ^ (((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ))) *
              Real.exp (κ * Real.sqrt ((ℓ : ℝ) * Real.log (ℓ : ℝ))) *
              ((d : ℝ) ^ ℓ / (ℓ.factorial : ℝ)) * ‖f‖ := by
  obtain ⟨κ, hκ_pos, hκ⟩ := defant_mastylo_perez_bohnenblustHille
  refine ⟨κ, hκ_pos, ?_⟩
  intro d ℓ n hℓ f hf
  refine (hf.sum_powersetCard_abs_fourierCoeff_le_factorial hℓ).trans ?_
  have h1 : (n.choose ℓ : ℝ) ^ (((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ))) *
      discreteBohnenblustHilleConst ℓ ≤
      (n.choose ℓ : ℝ) ^ (((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ))) *
        Real.exp (κ * Real.sqrt ((ℓ : ℝ) * Real.log (ℓ : ℝ))) :=
    mul_le_mul_of_nonneg_left (hκ ℓ hℓ) (by positivity)
  have h2 := mul_le_mul_of_nonneg_right h1
    (div_nonneg (pow_nonneg (Nat.cast_nonneg d) ℓ) (Nat.cast_nonneg ℓ.factorial))
  exact mul_le_mul_of_nonneg_right h2 (norm_nonneg f)

end DefantMastyloPerezTheorem

/-! ### Section 3: Degree-One Base Case and Positivity Sharpness -/

section BaseCaseAndSharpness

/-- **Degree-one base case** for subexponential Bohnenblust–Hille bounds: at $d = 1$, $\log 1 = 0$
and $B_1^{\{\pm 1\}} = 1 = \exp\bigl(\kappa\sqrt{1\cdot\log 1}\bigr)$ holds with exact equality for
every $\kappa \in \mathbb{R}$. -/
theorem discreteBohnenblustHilleConst_one_eq_exp_sqrt_log (κ : ℝ) :
    discreteBohnenblustHilleConst 1 =
      Real.exp (κ * Real.sqrt ((1 : ℝ) * Real.log (1 : ℝ))) := by
  rw [discreteBohnenblustHilleConst_one, Real.log_one, mul_zero, Real.sqrt_zero, mul_zero,
    Real.exp_zero]

/-- **Sharpness of $\kappa > 0$** for subexponential Bohnenblust–Hille bounds: no nonpositive
constant $\kappa \le 0$ can satisfy $B_d^{\{\pm 1\}} \le \exp\bigl(\kappa\sqrt{d\log d}\bigr)$ for
all $d \ge 1$, since at $d = 2$ one has $\exp\bigl(\kappa\sqrt{2\log 2}\bigr) \le 1 < \sqrt{2} \le
B_2^{\{\pm 1\}}$. -/
theorem not_forall_discreteBohnenblustHilleConst_le_exp_of_nonpos {κ : ℝ} (hκ : κ ≤ 0) :
    ¬ ∀ d : ℕ, 1 ≤ d →
      discreteBohnenblustHilleConst d ≤
        Real.exp (κ * Real.sqrt ((d : ℝ) * Real.log (d : ℝ))) := by
  intro hall
  have h2 := hall 2 (by decide)
  have hexp_le :
      Real.exp (κ * Real.sqrt (((2 : ℕ) : ℝ) * Real.log ((2 : ℕ) : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hκ (Real.sqrt_nonneg _))
  have hgt : 1 < discreteBohnenblustHilleConst 2 := sqrt_two_le_discreteBohnenblustHilleConst_two.2
  linarith

end BaseCaseAndSharpness

end BooleanFunction

end
