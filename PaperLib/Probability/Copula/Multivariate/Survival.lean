module

public import PaperLib.Probability.Copula.Multivariate.Calculus

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Multivariate Marginals, Survival Duality, and Multivariate FGM Copulas

This module develops subset marginal slices `marginalSlice`, bundled lower-dimensional `m`-copula
marginals `marginal` along coordinate embeddings `Fin m ↪ Fin d`, the multivariate survival
`d`-copula `survival` with its hyperrectangle volume duality and involution equivalence, and the
multivariate Farlie–Gumbel–Morgenstern (FGM) parametric `d`-copula family `fgm` (`d ≥ 2`).

## Main declarations

* `ProbabilityTheory.MultivariateCopula.marginalSlice`,
  `ProbabilityTheory.MultivariateCopula.marginalSlice_univ`,
  `ProbabilityTheory.MultivariateCopula.marginalSlice_empty`,
  `ProbabilityTheory.MultivariateCopula.marginalSlice_singleton`,
  `ProbabilityTheory.MultivariateCopula.marginalSlice_indep`,
  `ProbabilityTheory.MultivariateCopula.marginalSlice_frechetUpper`: subset marginal slices of
  `d`-copulas and canonical evaluations.
* `ProbabilityTheory.MultivariateCopula.marginal`,
  `ProbabilityTheory.MultivariateCopula.marginal_apply_comp`,
  `ProbabilityTheory.MultivariateCopula.marginal_indep`,
  `ProbabilityTheory.MultivariateCopula.marginal_frechetUpper`: bundled lower-dimensional
  `m`-copula marginals along `e : Fin m ↪ Fin d`.
* `ProbabilityTheory.MultivariateCopula.survival`,
  `ProbabilityTheory.MultivariateCopula.hyperrectVol_survival`,
  `ProbabilityTheory.MultivariateCopula.survival_survival`,
  `ProbabilityTheory.MultivariateCopula.survivalEquiv`,
  `ProbabilityTheory.MultivariateCopula.survival_indep`,
  `ProbabilityTheory.MultivariateCopula.survival_frechetUpper`,
  `ProbabilityTheory.MultivariateCopula.survival_mix`,
  `ProbabilityTheory.MultivariateCopula.equivBivariate_survival`,
  `ProbabilityTheory.MultivariateCopula.survival_three_apply`: multivariate survival `d`-copula,
  volume duality, involution equivalence, canonical evaluations, and 3D formula.
* `ProbabilityTheory.MultivariateCopula.fgm`,
  `ProbabilityTheory.MultivariateCopula.hyperrectVol_fgm`,
  `ProbabilityTheory.MultivariateCopula.fgm_zero`,
  `ProbabilityTheory.MultivariateCopula.marginalSlice_fgm_of_ssubset`,
  `ProbabilityTheory.MultivariateCopula.marginal_fgm_of_lt`,
  `ProbabilityTheory.MultivariateCopula.survival_fgm`,
  `ProbabilityTheory.MultivariateCopula.equivBivariate_fgm`,
  `ProbabilityTheory.MultivariateCopula.not_isMultivariateCopula_fgm_one`: multivariate FGM
  `d`-copula (`d ≥ 2`), volume factorization, proper-marginal independence collapse, survival
  sign-flip formula, bivariate identification, and `d = 1` sharpness counterexample.

## References

* Enrique de Amo, David García-Fernández, José Juan Quesada-Molina, Manuel Úbeda-Flores,
  *Modeling directional monotonicity with copulas*, arXiv:2501.03350 (2025) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Set

namespace ProbabilityTheory

namespace MultivariateCopula

/-! ### 1. Subset Marginal Slices -/

/-- The **`K`-marginal slice** of a `d`-copula `C`, obtained by keeping coordinates in `K` at `u i`
and setting all complementary coordinates `i ∉ K` to `1`. -/
def marginalSlice {d : ℕ} (C : MultivariateCopula d) (K : Finset (Fin d))
    (u : Fin d → unitInterval) : ℝ :=
  C (fun i ↦ if i ∈ K then u i else 1)

/-- Definitional unfolding of `MultivariateCopula.marginalSlice`. -/
theorem marginalSlice_def {d : ℕ} (C : MultivariateCopula d) (K : Finset (Fin d))
    (u : Fin d → unitInterval) :
    C.marginalSlice K u = C (fun i ↦ if i ∈ K then u i else 1) := (rfl)

/-- Pointwise evaluation of `MultivariateCopula.marginalSlice`. -/
@[simp, grind =]
theorem marginalSlice_apply {d : ℕ} (C : MultivariateCopula d) (K : Finset (Fin d))
    (u : Fin d → unitInterval) :
    C.marginalSlice K u = C (fun i ↦ if i ∈ K then u i else 1) := (rfl)

/-- Keeping all coordinates (`K = Finset.univ`) in `marginalSlice` recovers `C u`. -/
theorem marginalSlice_univ {d : ℕ} (C : MultivariateCopula d) (u : Fin d → unitInterval) :
    C.marginalSlice Finset.univ u = C u := by
  rw [marginalSlice_def]
  simp

/-- Setting all coordinates to `1` (`K = ∅`) in `marginalSlice` yields `1` (`d ≥ 1`). -/
theorem marginalSlice_empty {d : ℕ} [NeZero d] (C : MultivariateCopula d)
    (u : Fin d → unitInterval) : C.marginalSlice ∅ u = 1 := by
  have h1 : (fun i : Fin d ↦ if i ∈ (∅ : Finset (Fin d)) then u i else 1) = 1 := by ext; simp
  rw [marginalSlice_def, h1, C.map_one]

/-- Singleton marginal slice `C.marginalSlice {i} u = u i`. -/
theorem marginalSlice_singleton {d : ℕ} (C : MultivariateCopula d) (i : Fin d)
    (u : Fin d → unitInterval) : C.marginalSlice {i} u = (u i : ℝ) := by
  have heq : (fun j : Fin d ↦ if j ∈ ({i} : Finset (Fin d)) then u j else 1) =
      Function.update (1 : Fin d → unitInterval) i (u i) := by
    ext j; rcases eq_or_ne j i with rfl | hji <;> simp [*]
  rw [marginalSlice_def, heq, C.uniform_margin]

/-- A subset marginal slice vanishes whenever a coordinate `i ∈ K` vanishes. -/
theorem marginalSlice_eq_zero_of_mem {d : ℕ} (C : MultivariateCopula d) {K : Finset (Fin d)}
    {u : Fin d → unitInterval} {i : Fin d} (hiK : i ∈ K) (hui : u i = 0) :
    C.marginalSlice K u = 0 :=
  C.map_eq_zero_of_apply_eq_zero (i := i) (by simp [hiK, hui])

/-- Subset marginal slice of the independence copula `indep d`. -/
theorem marginalSlice_indep {d : ℕ} (K : Finset (Fin d)) (u : Fin d → unitInterval) :
    (indep d).marginalSlice K u = ∏ i ∈ K, (u i : ℝ) := by
  rw [marginalSlice_def, indep_apply]
  have hprod : (∏ i : Fin d, ((if i ∈ K then u i else 1 : unitInterval) : ℝ)) =
      ∏ i : Fin d, if i ∈ K then (u i : ℝ) else 1 :=
    Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> simp
  rw [hprod, Finset.prod_ite_mem, Finset.univ_inter]

/-- Subset marginal slice of the comonotonicity copula `frechetUpper d` for nonempty `K`. -/
theorem marginalSlice_frechetUpper {d : ℕ} [NeZero d] {K : Finset (Fin d)} (hK : K.Nonempty)
    (u : Fin d → unitInterval) :
    (frechetUpper d).marginalSlice K u = K.inf' hK fun i ↦ (u i : ℝ) := by
  rw [marginalSlice_def, frechetUpper_apply]
  refine le_antisymm
    ((Finset.le_inf'_iff hK _).mpr fun i hi ↦ ?_)
    ((Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun j _ ↦ ?_)
  · have hi_eq : ((if i ∈ K then u i else 1 : unitInterval) : ℝ) = u i := by simp [hi]
    rw [← hi_eq]
    exact Finset.inf'_le (fun k : Fin d ↦ ((if k ∈ K then u k else 1 : unitInterval) : ℝ))
      (Finset.mem_univ i)
  · by_cases hj : j ∈ K
    · simp only [hj, ↓reduceIte]
      exact Finset.inf'_le (fun k ↦ (u k : ℝ)) hj
    · simp only [hj, ↓reduceIte, Set.Icc.coe_one]
      obtain ⟨i₀, hi₀⟩ := hK
      exact (Finset.inf'_le (fun k ↦ (u k : ℝ)) hi₀).trans (unitInterval.le_one (u i₀))

/-! ### 2. Bundled Lower-Dimensional `m`-Copula Marginals -/

/-- The bundled **`e`-marginal `m`-copula** `C.marginal e : MultivariateCopula m` along an
injective coordinate embedding `e : Fin m ↪ Fin d`. -/
def marginal {m d : ℕ} (e : Fin m ↪ Fin d) (C : MultivariateCopula d) :
    MultivariateCopula m where
  toFun u := C (fun i ↦ if h : ∃ k, e k = i then u h.choose else 1)
  grounded' := by
    rintro u ⟨k, hk⟩
    refine C.map_eq_zero_of_apply_eq_zero (i := e k) ?_
    have hex : ∃ j, e j = e k := ⟨k, rfl⟩
    have hc : hex.choose = k := e.injective hex.choose_spec
    rw [dite_eq_left hex, hc, hk]
  uniform_margin' k t := by
    have hupd : (fun i : Fin d ↦
        if h : ∃ j, e j = i then Function.update (1 : Fin m → unitInterval) k t h.choose else 1) =
        Function.update (1 : Fin d → unitInterval) (e k) t := by
      ext i
      rcases eq_or_ne i (e k) with rfl | hik
      · have hex : ∃ j, e j = e k := ⟨k, rfl⟩
        have hc : hex.choose = k := e.injective hex.choose_spec
        rw [dite_eq_left hex, hc, Function.update_self, Function.update_self]
      · split_ifs with h
        · have hne : h.choose ≠ k := fun hc ↦ hik (by rw [← hc, h.choose_spec])
          simp [Function.update_of_ne hik, Function.update_of_ne hne]
        · simp [Function.update_of_ne hik]
    rw [hupd, C.uniform_margin]
  hyperrectVol_nonneg' a b hab := by
    let a' : Fin d → unitInterval := fun i ↦ if h : ∃ k, e k = i then a h.choose else 0
    let b' : Fin d → unitInterval := fun i ↦ if h : ∃ k, e k = i then b h.choose else 1
    have hab' : a' ≤ b' := fun i ↦ by
      dsimp only [a', b']
      split_ifs
      · exact hab _
      · exact unitInterval.nonneg' (t := 1)
    have hvol :
        hyperrectVol (fun u ↦ C (fun i ↦ if h : ∃ k, e k = i then u h.choose else 1)) a b =
          hyperrectVol C a' b' := by
      rw [hyperrectVol_def, hyperrectVol_def]
      let img : Finset (Fin d) := Finset.univ.map e
      have hsub : ∑ S : Finset (Fin d), (-1 : ℝ) ^ S.card * C (boxVertex a' b' S) =
          ∑ S ∈ img.powerset, (-1 : ℝ) ^ S.card * C (boxVertex a' b' S) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS ↦ ?_
        rw [Finset.mem_powerset, Finset.not_subset] at hS
        obtain ⟨i, hiS, hi_img⟩ := hS
        have hnex : ¬ ∃ k, e k = i := fun ⟨k, hk⟩ ↦
          hi_img (Finset.mem_map.mpr ⟨k, Finset.mem_univ k, hk⟩)
        have hzero : boxVertex a' b' S i = 0 := by simp [boxVertex_apply, hiS, a', hnex]
        rw [C.map_eq_zero_of_apply_eq_zero hzero, mul_zero]
      rw [hsub]
      refine Finset.sum_nbij (fun T : Finset (Fin m) ↦ T.map e)
        (fun T _ ↦ Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.subset_univ T)))
        (fun _ _ _ _ hEq ↦ Finset.map_injective e hEq) ?_ ?_
      · intro S hS
        have hS' := Finset.mem_powerset.mp (Finset.mem_coe.mp hS)
        refine ⟨S.preimage e e.injective.injOn, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
        ext i
        simp only [Finset.mem_map, Finset.mem_preimage]
        refine ⟨fun ⟨k, hk, hki⟩ ↦ hki ▸ hk, fun hiS ↦ ?_⟩
        obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp (hS' hiS)
        exact ⟨k, hiS, rfl⟩
      · intro T _
        have hvert : (fun i : Fin d ↦
            if h : ∃ k, e k = i then boxVertex a b T h.choose else 1) =
            boxVertex a' b' (T.map e) := by
          ext i
          by_cases h : ∃ k, e k = i
          · have heq : e h.choose = i := h.choose_spec
            have hmem : i ∈ T.map e ↔ h.choose ∈ T := by
              simp only [Finset.mem_map]
              exact ⟨fun ⟨k, hk, hki⟩ ↦ by
                  rwa [show h.choose = k from e.injective (heq.trans hki.symm)],
                fun hk ↦ ⟨h.choose, hk, heq⟩⟩
            simp only [h, ↓reduceDIte, boxVertex_apply, a', b', hmem]
          · have hnmem : i ∉ T.map e := fun hm ↦ by
              obtain ⟨k, _, hk⟩ := Finset.mem_map.mp hm
              exact h ⟨k, hk⟩
            simp [h, hnmem, b']
        rw [Finset.card_map, hvert]
    rw [hvol]
    exact C.hyperrectVol_nonneg hab'

/-- Definitional unfolding of `MultivariateCopula.marginal`. -/
theorem marginal_def {m d : ℕ} (e : Fin m ↪ Fin d) (C : MultivariateCopula d)
    (u : Fin m → unitInterval) :
    C.marginal e u = C (fun i ↦ if h : ∃ k, e k = i then u h.choose else 1) := by
  rw [← toFun_eq_coe]; rfl

/-- Pointwise evaluation of `MultivariateCopula.marginal`. -/
@[simp, grind =]
theorem marginal_apply {m d : ℕ} (e : Fin m ↪ Fin d) (C : MultivariateCopula d)
    (u : Fin m → unitInterval) :
    C.marginal e u = C (fun i ↦ if h : ∃ k, e k = i then u h.choose else 1) := by
  rw [← toFun_eq_coe]; rfl

/-- Evaluating `C.marginal e` at `u ∘ e` agrees with the subset marginal slice
`C.marginalSlice (Finset.univ.map e) u`. -/
theorem marginal_apply_comp {m d : ℕ} (e : Fin m ↪ Fin d) (C : MultivariateCopula d)
    (u : Fin d → unitInterval) :
    C.marginal e (u ∘ e) = C.marginalSlice (Finset.univ.map e) u := by
  rw [marginal_apply, marginalSlice_apply]
  congr 1
  ext i
  by_cases h : ∃ k, e k = i
  · obtain ⟨k, hk⟩ := h
    have hi : i ∈ Finset.univ.map e := Finset.mem_map.mpr ⟨k, Finset.mem_univ k, hk⟩
    rw [dite_eq_left ⟨k, hk⟩, ite_eq_left hi, Function.comp_apply,
      Exists.choose_spec (p := fun k ↦ e k = i)]
  · have hi : i ∉ Finset.univ.map e := fun hm ↦ by
      obtain ⟨k, _, hk⟩ := Finset.mem_map.mp hm
      exact h ⟨k, hk⟩
    rw [dite_eq_right h, ite_eq_right hi]

/-- Every `e`-marginal of the independence copula `indep d` is `indep m`. -/
@[simp]
theorem marginal_indep {m d : ℕ} (e : Fin m ↪ Fin d) : (indep d).marginal e = indep m := by
  ext u
  rw [marginal_apply, indep_apply, indep_apply]
  have hsub :
      ∏ i : Fin d, ((if h : ∃ k, e k = i then u h.choose else 1 : unitInterval) : ℝ) =
        ∏ i ∈ Finset.univ.map e,
          ((if h : ∃ k, e k = i then u h.choose else 1 : unitInterval) : ℝ) := by
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    have hnex : ¬ ∃ k, e k = i := fun ⟨k, hk⟩ ↦
      hi (Finset.mem_map.mpr ⟨k, Finset.mem_univ k, hk⟩)
    simp [hnex]
  rw [hsub, Finset.prod_map]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hex : ∃ j, e j = e k := ⟨k, rfl⟩
  have hc : hex.choose = k := e.injective hex.choose_spec
  rw [dite_eq_left hex, hc]

/-- Every `e`-marginal of the comonotonicity copula `frechetUpper d` is `frechetUpper m`
(`m, d ≥ 1`). -/
@[simp]
theorem marginal_frechetUpper {m d : ℕ} [NeZero m] [NeZero d] (e : Fin m ↪ Fin d) :
    (frechetUpper d).marginal e = frechetUpper m := by
  ext u
  rw [marginal_apply, frechetUpper_apply, frechetUpper_apply]
  refine le_antisymm
    ((Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun k _ ↦ ?_)
    ((Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦ ?_)
  · have hex : ∃ j, e j = e k := ⟨k, rfl⟩
    have hc : hex.choose = k := e.injective hex.choose_spec
    have heq :
        ((if h : ∃ j, e j = e k then u h.choose else 1 : unitInterval) : ℝ) = u k := by
      rw [dite_eq_left hex, hc]
    rw [← heq]
    exact Finset.inf'_le
      (fun i : Fin d ↦ ((if h : ∃ j, e j = i then u h.choose else 1 : unitInterval) : ℝ))
      (Finset.mem_univ (e k))
  · by_cases h : ∃ k, e k = i
    · simp only [h, ↓reduceDIte]
      exact Finset.inf'_le (fun k ↦ (u k : ℝ)) (Finset.mem_univ h.choose)
    · simp only [h, ↓reduceDIte, Set.Icc.coe_one]
      exact (Finset.inf'_le (fun k ↦ (u k : ℝ))
        (Finset.mem_univ ⟨0, NeZero.pos m⟩)).trans (unitInterval.le_one _)

/-- The marginal along `Fin.castSuccEmb : Fin m ↪ Fin (m + 1)` coincides with
`MultivariateCopula.marginalLast`. -/
theorem marginal_castSuccEmb {m : ℕ} (C : MultivariateCopula (m + 1)) :
    C.marginal Fin.castSuccEmb = C.marginalLast := by
  ext u
  rw [marginal_apply, marginalLast_apply]
  congr 1
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp
  · have hex : ∃ k : Fin m, Fin.castSuccEmb k = j.castSucc := ⟨j, rfl⟩
    have hc : hex.choose = j := Fin.castSuccEmb.injective hex.choose_spec
    rw [dite_eq_left hex, hc, Fin.snoc_castSucc]

/-! ### 3. Multivariate Survival Copulas and Volume Duality -/

private lemma sum_finset_split {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid G]
    (k : ι) (f : Finset ι → G) :
    ∑ S : Finset ι, f S = ∑ T ∈ (Finset.univ.erase k).powerset, (f T + f (insert k T)) := by
  conv_lhs =>
    rw [← Finset.powerset_univ, ← Finset.insert_erase (Finset.mem_univ k),
      Finset.sum_powerset_insert (Finset.notMem_erase k _), ← Finset.sum_add_distrib]

private lemma hyperrectVol_survivalFun {d : ℕ} (C : (Fin d → unitInterval) → ℝ)
    (a b : Fin d → unitInterval) :
    hyperrectVol (fun u ↦ hyperrectVol C (fun i ↦ unitInterval.symm (u i)) 1) a b =
      hyperrectVol C (fun i ↦ unitInterval.symm (b i)) (fun i ↦ unitInterval.symm (a i)) := by
  simp only [hyperrectVol_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcomm :
      (∑ S : Finset (Fin d), ∑ T : Finset (Fin d),
          (-1 : ℝ) ^ T.card * ((-1 : ℝ) ^ S.card *
            C (boxVertex (fun i ↦ unitInterval.symm (boxVertex a b T i)) 1 S))) =
        ∑ S : Finset (Fin d), (-1 : ℝ) ^ S.card *
          ∑ T : Finset (Fin d),
            (-1 : ℝ) ^ T.card *
              C (boxVertex (fun i ↦ unitInterval.symm (boxVertex a b T i)) 1 S) := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun T _ ↦ by ring
  rw [hcomm]
  rw [Finset.sum_eq_single Finset.univ]
  · have hc_univ : (Finset.univ : Finset (Fin d)).card = d := Fintype.card_fin d
    rw [hc_univ]
    let e : Finset (Fin d) ≃ Finset (Fin d) :=
      { toFun := compl
        invFun := compl
        left_inv := compl_compl
        right_inv := compl_compl }
    rw [← Equiv.sum_comp e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have hvert1 :
        boxVertex (fun i ↦ unitInterval.symm (boxVertex a b (e T) i)) 1 Finset.univ =
          boxVertex (fun i ↦ unitInterval.symm (b i)) (fun i ↦ unitInterval.symm (a i)) T := by
      ext i
      simp only [e, Equiv.coe_fn_mk, boxVertex_apply, Finset.mem_univ, ↓reduceIte,
        Finset.mem_compl]
      split_ifs <;> rfl
    have hcard : T.card + (e T).card = d := by
      simp [e]
    have hpow : (-1 : ℝ) ^ d * (-1 : ℝ) ^ (e T).card = (-1 : ℝ) ^ T.card := by
      have hd_pow : (-1 : ℝ) ^ d = (-1 : ℝ) ^ (T.card + (e T).card) :=
        congrArg ((-1 : ℝ) ^ ·) hcard.symm
      rw [hd_pow, pow_add, mul_assoc, ← mul_pow]
      norm_num
    rw [hvert1, ← mul_assoc, hpow]
  · intro S _ hS
    have hnex : ∃ j : Fin d, j ∉ S := by
      by_contra h
      push Not at h
      exact hS (Finset.eq_univ_iff_forall.mpr h)
    obtain ⟨j, hjS⟩ := hnex
    have hzero :
        (∑ T : Finset (Fin d),
            (-1 : ℝ) ^ T.card *
              C (boxVertex (fun i ↦ unitInterval.symm (boxVertex a b T i)) 1 S)) = 0 := by
      rw [sum_finset_split j]
      refine Finset.sum_eq_zero fun U hU ↦ ?_
      have hjU : j ∉ U := Finset.notMem_of_mem_powerset_of_notMem hU (Finset.notMem_erase j _)
      have hvert :
          boxVertex (fun i ↦ unitInterval.symm (boxVertex a b (insert j U) i)) 1 S =
            boxVertex (fun i ↦ unitInterval.symm (boxVertex a b U i)) 1 S := by
        ext i
        by_cases hiS : i ∈ S
        · have hij : i ≠ j := fun h ↦ hjS (h ▸ hiS)
          simp [boxVertex_apply, hiS, hij]
        · simp [boxVertex_apply, hiS]
      rw [Finset.card_insert_of_notMem hjU, pow_succ, hvert]
      ring
    rw [hzero, mul_zero]
  · intro hnot
    exact (hnot (Finset.mem_univ _)).elim

/-- The **multivariate survival `d`-copula**
`Ĉ(u) = V_C([1 - u, 1])` of a `d`-copula `C`. -/
def survival {d : ℕ} (C : MultivariateCopula d) : MultivariateCopula d where
  toFun u := hyperrectVol C (fun i ↦ unitInterval.symm (u i)) 1
  grounded' := by
    rintro u ⟨i, hi⟩
    refine hyperrectVol_eq_zero_of_eq C (k := i) ?_
    simp [hi]
  uniform_margin' i t := by
    let a : Fin d → unitInterval :=
      fun j ↦ unitInterval.symm (Function.update (1 : Fin d → unitInterval) i t j)
    have ha_ne {j : Fin d} (hji : j ≠ i) : a j = 0 := by
      simp [a, Function.update_of_ne hji]
    have ha_self : a i = unitInterval.symm t := by simp [a]
    have hpair : ({∅, {i}} : Finset (Finset (Fin d))) ⊆ Finset.univ := Finset.subset_univ _
    have hsum :
        hyperrectVol C a 1 =
          ∑ S ∈ ({∅, {i}} : Finset (Finset (Fin d))),
            (-1 : ℝ) ^ S.card * C (boxVertex a 1 S) := by
      rw [hyperrectVol_def]
      symm
      refine Finset.sum_subset hpair fun S _ hS ↦ ?_
      have hex : ∃ j ∈ S, j ≠ i := by
        by_contra h
        push Not at h
        have hsub : S ⊆ {i} := fun j hj ↦ Finset.mem_singleton.mpr (h j hj)
        rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl <;> simp at hS
      obtain ⟨j, hjS, hji⟩ := hex
      have hzero : boxVertex a 1 S j = 0 := by simp [boxVertex_apply, hjS, ha_ne hji]
      rw [C.map_eq_zero_of_apply_eq_zero hzero, mul_zero]
    rw [hsum, Finset.sum_pair (Finset.singleton_nonempty i).ne_empty.symm]
    have _ : NeZero d := ⟨Fin.pos i |>.ne'⟩
    have hv_sing : boxVertex a 1 {i} =
        Function.update (1 : Fin d → unitInterval) i (unitInterval.symm t) := by
      ext j
      rcases eq_or_ne j i with rfl | hji
      · simp [boxVertex_apply, ha_self]
      · simp [boxVertex_apply, hji]
    rw [Finset.card_empty, pow_zero, one_mul, boxVertex_empty, C.map_one,
      Finset.card_singleton, pow_one, hv_sing, C.uniform_margin]
    simp only [unitInterval.coe_symm_eq]
    ring
  hyperrectVol_nonneg' a b hab := by
    rw [hyperrectVol_survivalFun]
    exact C.hyperrectVol_nonneg fun i ↦ unitInterval.symm_le_symm.mpr (hab i)

/-- Definitional unfolding of `MultivariateCopula.survival`. -/
theorem survival_def {d : ℕ} (C : MultivariateCopula d) (u : Fin d → unitInterval) :
    C.survival u = hyperrectVol C (fun i ↦ unitInterval.symm (u i)) 1 := by
  rw [← toFun_eq_coe]; rfl

/-- Pointwise evaluation of `MultivariateCopula.survival`. -/
@[simp, grind =]
theorem survival_apply {d : ℕ} (C : MultivariateCopula d) (u : Fin d → unitInterval) :
    C.survival u = hyperrectVol C (fun i ↦ unitInterval.symm (u i)) 1 := by
  rw [← toFun_eq_coe]; rfl

/-- **Hyperrectangle volume duality** for the multivariate survival copula:
`V_{Ĉ}([a, b]) = V_C([1 - b, 1 - a])`. -/
theorem hyperrectVol_survival {d : ℕ} (C : MultivariateCopula d) (a b : Fin d → unitInterval) :
    hyperrectVol C.survival a b =
      hyperrectVol C (fun i ↦ unitInterval.symm (b i)) (fun i ↦ unitInterval.symm (a i)) := by
  have hfun : (C.survival : (Fin d → unitInterval) → ℝ) =
      fun u ↦ hyperrectVol C (fun i ↦ unitInterval.symm (u i)) 1 :=
    funext fun u ↦ C.survival_apply u
  rw [hfun]
  exact hyperrectVol_survivalFun C a b

/-- Survival duality on multivariate `d`-copulas is an involution. -/
@[simp]
theorem survival_survival {d : ℕ} (C : MultivariateCopula d) : C.survival.survival = C := by
  ext u
  rw [survival_apply, hyperrectVol_survival]
  have h0 : (fun i : Fin d ↦ unitInterval.symm ((1 : Fin d → unitInterval) i)) = 0 := by
    ext i; simp
  have hu' : (fun i : Fin d ↦ unitInterval.symm (unitInterval.symm (u i))) = u := by
    ext i; simp
  rw [h0, hu', hyperrectVol_def, Finset.sum_eq_single ∅]
  · simp
  · intro S _ hne
    obtain ⟨i, hiS⟩ := Finset.ne_empty_iff_nonempty.mp hne
    have hz : boxVertex (0 : Fin d → unitInterval) u S i = 0 := by simp [boxVertex_apply, hiS]
    rw [C.map_eq_zero_of_apply_eq_zero hz, mul_zero]
  · intro hnot
    exact (hnot (Finset.mem_univ _)).elim

/-- Survival duality `C ↦ C.survival` as an involutive equivalence
`MultivariateCopula d ≃ MultivariateCopula d`. -/
def survivalEquiv {d : ℕ} : MultivariateCopula d ≃ MultivariateCopula d where
  toFun := survival
  invFun := survival
  left_inv := survival_survival
  right_inv := survival_survival

/-- Evaluation of `MultivariateCopula.survivalEquiv` agrees with `MultivariateCopula.survival`. -/
@[simp]
theorem survivalEquiv_apply {d : ℕ} (C : MultivariateCopula d) : survivalEquiv C = C.survival :=
  (rfl)

/-- `MultivariateCopula.survivalEquiv` is self-inverse. -/
@[simp]
theorem survivalEquiv_symm {d : ℕ} : (survivalEquiv (d := d)).symm = survivalEquiv := by
  ext C; rfl

/-- The independence copula `indep d` is self-dual under multivariate survival duality. -/
@[simp]
theorem survival_indep (d : ℕ) : (indep d).survival = indep d := by
  ext u
  rw [survival_apply, hyperrectVol_indep, indep_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Pi.one_apply, Set.Icc.coe_one, unitInterval.coe_symm_eq]
  ring

/-- The comonotonicity copula `frechetUpper d` (`d ≥ 1`) is self-dual under multivariate survival
duality. -/
@[simp]
theorem survival_frechetUpper (d : ℕ) [NeZero d] : (frechetUpper d).survival = frechetUpper d := by
  ext u
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hrep : (frechetUpper d : (Fin d → unitInterval) → ℝ) =
      fun v ↦ μ.real {ω : ℝ | ∀ i : Fin d, ω ≤ v i} := by
    ext v
    have hmeas : MeasurableSet {ω : ℝ | ∀ i : Fin d, ω ≤ v i} := by
      have heq : {ω : ℝ | ∀ i : Fin d, ω ≤ v i} = ⋂ i : Fin d, Set.Iic (v i : ℝ) := by ext; simp
      rw [heq]; exact MeasurableSet.iInter fun _ ↦ measurableSet_Iic
    rw [measureReal_restrict_apply hmeas]
    have hm0 : 0 ≤ frechetUpper d v := (frechetUpper d).nonneg v
    have hm1 : frechetUpper d v ≤ 1 := (frechetUpper d).le_one v
    rw [frechetUpper_apply] at hm1
    have hset : {ω : ℝ | ∀ i : Fin d, ω ≤ v i} ∩ Set.Ioc (0 : ℝ) 1 =
        Set.Ioc 0 (frechetUpper d v) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc, frechetUpper_apply]
      exact ⟨fun ⟨hω, h0, _⟩ ↦ ⟨h0, (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦ hω i⟩,
        fun ⟨h0, hle⟩ ↦
          ⟨fun i ↦ hle.trans (Finset.inf'_le (fun j ↦ (v j : ℝ)) (Finset.mem_univ i)),
            h0, hle.trans hm1⟩⟩
    rw [hset, Real.volume_real_Ioc_of_le hm0, sub_zero]
  have hab : (fun i ↦ unitInterval.symm (u i)) ≤ (1 : Fin d → unitInterval) :=
    fun i ↦ unitInterval.le_one' (t := unitInterval.symm (u i))
  rw [survival_apply]
  conv_lhs => rw [hrep]
  rw [hyperrectVol_measureReal_sublevel μ (fun _ ω ↦ ω) (fun _ ↦ measurable_id) hab]
  have hmeas_ev :
      MeasurableSet {ω : ℝ | ∀ i : Fin d, (unitInterval.symm (u i) : ℝ) < ω ∧ ω ≤ 1} := by
    have heq : {ω : ℝ | ∀ i : Fin d, (unitInterval.symm (u i) : ℝ) < ω ∧ ω ≤ 1} =
        ⋂ i : Fin d, Set.Ioc (unitInterval.symm (u i) : ℝ) 1 := by ext; simp
    rw [heq]; exact MeasurableSet.iInter fun _ ↦ measurableSet_Ioc
  simp only [Pi.one_apply, Set.Icc.coe_one]
  rw [measureReal_restrict_apply hmeas_ev]
  have hm0 : 0 ≤ frechetUpper d u := (frechetUpper d).nonneg u
  have hm1 : frechetUpper d u ≤ 1 := (frechetUpper d).le_one u
  have hm1' : (Finset.univ.inf' Finset.univ_nonempty fun i ↦ (u i : ℝ)) ≤ 1 := by
    simpa only [frechetUpper_apply] using hm1
  have hset : {ω : ℝ | ∀ i : Fin d, (unitInterval.symm (u i) : ℝ) < ω ∧ ω ≤ 1} ∩
      Set.Ioc (0 : ℝ) 1 = Set.Ioc (1 - frechetUpper d u) 1 := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc, unitInterval.coe_symm_eq,
      frechetUpper_apply]
    refine ⟨fun ⟨hω, _, _⟩ ↦ ⟨?_, (hω ⟨0, NeZero.pos d⟩).2⟩,
      fun ⟨hlo, hhi⟩ ↦ ⟨fun i ↦ ⟨?_, hhi⟩, ?_, hhi⟩⟩
    · have hlt : 1 - ω < Finset.univ.inf' Finset.univ_nonempty fun i ↦ (u i : ℝ) :=
        (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ by linarith [(hω i).1]
      linarith
    · have hlt : 1 - ω < Finset.univ.inf' Finset.univ_nonempty fun j ↦ (u j : ℝ) := by linarith
      have hi := hlt.trans_le (Finset.inf'_le (fun j ↦ (u j : ℝ)) (Finset.mem_univ i))
      linarith
    · linarith
  rw [hset, Real.volume_real_Ioc_of_le (by linarith)]
  ring

/-- Survival duality commutes with convex mixtures:
`(mix t C₁ C₂).survival = mix t C₁.survival C₂.survival`. -/
theorem survival_mix {d : ℕ} (t : unitInterval) (C₁ C₂ : MultivariateCopula d) :
    (mix t C₁ C₂).survival = mix t C₁.survival C₂.survival := by
  ext u
  simp only [survival_apply, mix_apply, hyperrectVol_def, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun S _ ↦ by ring
  · exact Finset.sum_congr rfl fun S _ ↦ by ring

/-- Bivariate compatibility: `equivBivariate C.survival = (equivBivariate C).survival`. -/
@[simp]
theorem equivBivariate_survival (C : MultivariateCopula 2) :
    equivBivariate C.survival = (equivBivariate C).survival := by
  ext u v
  rw [equivBivariate_apply, survival_apply, hyperrectVol_two_eq, Copula.survival_apply,
    equivBivariate_apply]
  have h11 : (![(1 : unitInterval), 1] : Fin 2 → unitInterval) = 1 := by
    ext i; fin_cases i <;> rfl
  have h1v : (![(1 : unitInterval), unitInterval.symm v] : Fin 2 → unitInterval) =
      Function.update (1 : Fin 2 → unitInterval) 1 (unitInterval.symm v) := by
    ext i; fin_cases i <;> simp
  have hu1 : (![unitInterval.symm u, (1 : unitInterval)] : Fin 2 → unitInterval) =
      Function.update (1 : Fin 2 → unitInterval) 0 (unitInterval.symm u) := by
    ext i; fin_cases i <;> simp
  simp only [Pi.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h11, h1v, hu1, C.map_one, C.uniform_margin, C.uniform_margin, unitInterval.coe_symm_eq,
    unitInterval.coe_symm_eq]
  ring

/-- Explicit 3-dimensional expansion of the survival copula `C.survival ![u, v, w]`. -/
theorem survival_three_apply (C : MultivariateCopula 3) (u v w : unitInterval) :
    C.survival ![u, v, w] =
      (u : ℝ) + v + w - 2 + C ![unitInterval.symm u, unitInterval.symm v, 1] +
        C ![unitInterval.symm u, 1, unitInterval.symm w] +
        C ![1, unitInterval.symm v, unitInterval.symm w] -
        C ![unitInterval.symm u, unitInterval.symm v, unitInterval.symm w] := by
  rw [survival_apply, hyperrectVol_def]
  let a : Fin 3 → unitInterval := fun i ↦ unitInterval.symm (![u, v, w] i)
  change ∑ S : Finset (Fin 3), (-1 : ℝ) ^ S.card * C (boxVertex a 1 S) = _
  have hsum : ∑ S : Finset (Fin 3), (-1 : ℝ) ^ S.card * C (boxVertex a 1 S) =
      (-1 : ℝ) ^ (∅ : Finset (Fin 3)).card * C (boxVertex a 1 ∅) +
        (-1 : ℝ) ^ ({0} : Finset (Fin 3)).card * C (boxVertex a 1 {0}) +
        (-1 : ℝ) ^ ({1} : Finset (Fin 3)).card * C (boxVertex a 1 {1}) +
        (-1 : ℝ) ^ ({2} : Finset (Fin 3)).card * C (boxVertex a 1 {2}) +
        (-1 : ℝ) ^ ({0, 1} : Finset (Fin 3)).card * C (boxVertex a 1 {0, 1}) +
        (-1 : ℝ) ^ ({0, 2} : Finset (Fin 3)).card * C (boxVertex a 1 {0, 2}) +
        (-1 : ℝ) ^ ({1, 2} : Finset (Fin 3)).card * C (boxVertex a 1 {1, 2}) +
        (-1 : ℝ) ^ ({0, 1, 2} : Finset (Fin 3)).card * C (boxVertex a 1 {0, 1, 2}) := by
    have hpow : (Finset.univ : Finset (Finset (Fin 3))).val =
        ({∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} : Finset (Finset (Fin 3))).val := by
      congr 1; decide
    have hlist :
        ({∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} : Finset (Finset (Fin 3))).val =
        ([∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}] : List (Finset (Fin 3))) := by
      decide
    change (Finset.univ.val.map fun S : Finset (Fin 3) ↦
      (-1 : ℝ) ^ S.card * C (boxVertex a 1 S)).sum = _
    rw [hpow, hlist]
    simp only [Multiset.map_coe, List.map_cons, List.map_nil, Multiset.sum_coe, List.sum_cons,
      List.sum_nil, add_zero]
    ring
  rw [hsum]
  have hv_empty : boxVertex a 1 (∅ : Finset (Fin 3)) = 1 := boxVertex_empty a 1
  have hv0 : boxVertex a 1 ({0} : Finset (Fin 3)) =
      Function.update (1 : Fin 3 → unitInterval) 0 (unitInterval.symm u) := by
    ext i; fin_cases i <;> simp [boxVertex_apply, a]
  have hv1 : boxVertex a 1 ({1} : Finset (Fin 3)) =
      Function.update (1 : Fin 3 → unitInterval) 1 (unitInterval.symm v) := by
    ext i; fin_cases i <;> simp [boxVertex_apply, a]
  have hv2 : boxVertex a 1 ({2} : Finset (Fin 3)) =
      Function.update (1 : Fin 3 → unitInterval) 2 (unitInterval.symm w) := by
    ext i; fin_cases i <;> simp [boxVertex_apply, a]
  have hv01 : boxVertex a 1 ({0, 1} : Finset (Fin 3)) =
      ![unitInterval.symm u, unitInterval.symm v, 1] := by
    ext i; fin_cases i <;> simp [boxVertex_apply, a]
  have hv02 : boxVertex a 1 ({0, 2} : Finset (Fin 3)) =
      ![unitInterval.symm u, 1, unitInterval.symm w] := by
    ext i; fin_cases i <;> simp [boxVertex_apply, a]
  have hv12 : boxVertex a 1 ({1, 2} : Finset (Fin 3)) =
      ![1, unitInterval.symm v, unitInterval.symm w] := by
    ext i; fin_cases i <;> simp [boxVertex_apply, a]
  have hv012 : boxVertex a 1 ({0, 1, 2} : Finset (Fin 3)) =
      ![unitInterval.symm u, unitInterval.symm v, unitInterval.symm w] := by
    ext i; fin_cases i <;> simp [boxVertex_apply, a]
  have hc0 : (∅ : Finset (Fin 3)).card = 0 := by decide
  have hc1a : ({0} : Finset (Fin 3)).card = 1 := by decide
  have hc1b : ({1} : Finset (Fin 3)).card = 1 := by decide
  have hc1c : ({2} : Finset (Fin 3)).card = 1 := by decide
  have hc2a : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  have hc2b : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
  have hc2c : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
  have hc3 : ({0, 1, 2} : Finset (Fin 3)).card = 3 := by decide
  rw [hv_empty, hv0, hv1, hv2, hv01, hv02, hv12, hv012,
    hc0, hc1a, hc1b, hc1c, hc2a, hc2b, hc2c, hc3,
    C.map_one, C.uniform_margin, C.uniform_margin, C.uniform_margin]
  simp only [unitInterval.coe_symm_eq]
  norm_num
  ring

/-! ### 4. Multivariate Farlie–Gumbel–Morgenstern (`fgm`) `d`-Copula Family -/

private lemma hyperrectVol_prod {d : ℕ} (g : Fin d → unitInterval → ℝ)
    (a b : Fin d → unitInterval) :
    hyperrectVol (fun u : Fin d → unitInterval ↦ ∏ i : Fin d, g i (u i)) a b =
      ∏ i : Fin d, (g i (b i) - g i (a i)) := by
  rw [Finset.prod_sub (fun i ↦ g i (b i)) (fun i ↦ g i (a i)) Finset.univ, hyperrectVol_def,
    Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hsplit := (Finset.prod_sdiff (s₁ := S) (s₂ := Finset.univ) (Finset.subset_univ S)
    (f := fun i : Fin d ↦ g i (boxVertex a b S i))).symm
  rw [mul_assoc]
  congr 1
  rw [hsplit]
  exact congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun i hi ↦ by rw [Finset.mem_sdiff] at hi; simp [hi.2])
    (Finset.prod_congr rfl fun i hi ↦ by simp [hi])

private lemma hyperrectVol_fgmFun {d : ℕ} (θ : ℝ) (a b : Fin d → unitInterval) :
    hyperrectVol
        (fun u : Fin d → unitInterval ↦
          (∏ i : Fin d, (u i : ℝ)) * (1 + θ * ∏ i : Fin d, (1 - (u i : ℝ)))) a b =
      (∏ i : Fin d, ((b i : ℝ) - a i)) * (1 + θ * ∏ i : Fin d, (1 - (a i : ℝ) - b i)) := by
  have hdecomp :
      (fun u : Fin d → unitInterval ↦
          (∏ i : Fin d, (u i : ℝ)) * (1 + θ * ∏ i : Fin d, (1 - (u i : ℝ)))) =
        fun u ↦ (∏ i : Fin d, (u i : ℝ)) +
          θ * (∏ i : Fin d, (u i : ℝ) * (1 - (u i : ℝ))) := by
    ext u
    rw [Finset.prod_mul_distrib]
    ring
  have hlin :
      hyperrectVol (fun u : Fin d → unitInterval ↦
          (∏ i : Fin d, (u i : ℝ)) + θ * (∏ i : Fin d, (u i : ℝ) * (1 - (u i : ℝ)))) a b =
        hyperrectVol (fun u : Fin d → unitInterval ↦ ∏ i : Fin d, (u i : ℝ)) a b +
          θ * hyperrectVol (fun u : Fin d → unitInterval ↦
            ∏ i : Fin d, (u i : ℝ) * (1 - (u i : ℝ))) a b := by
    simp only [hyperrectVol_def, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun S _ ↦ by ring
  rw [hdecomp, hlin,
    hyperrectVol_prod (fun _ x ↦ (x : ℝ)) a b,
    hyperrectVol_prod (fun _ x ↦ (x : ℝ) * (1 - (x : ℝ))) a b]
  have hfac :
      (∏ i : Fin d, ((b i : ℝ) * (1 - (b i : ℝ)) - (a i : ℝ) * (1 - (a i : ℝ)))) =
        (∏ i : Fin d, ((b i : ℝ) - a i)) * (∏ i : Fin d, (1 - (a i : ℝ) - b i)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by ring
  rw [hfac]
  ring

private lemma hyperrectVol_fgmFun_nonneg {d : ℕ} {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1)
    {a b : Fin d → unitInterval} (hab : a ≤ b) :
    0 ≤ hyperrectVol
      (fun u : Fin d → unitInterval ↦
        (∏ i : Fin d, (u i : ℝ)) * (1 + θ * ∏ i : Fin d, (1 - (u i : ℝ)))) a b := by
  rw [hyperrectVol_fgmFun]
  have hprod_nonneg : 0 ≤ ∏ i : Fin d, ((b i : ℝ) - a i) :=
    Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hab i)
  have habs_factor : ∀ i : Fin d, |1 - (a i : ℝ) - b i| ≤ 1 := fun i ↦ abs_le.mpr
    ⟨by linarith [unitInterval.le_one (a i), unitInterval.le_one (b i)],
     by linarith [unitInterval.nonneg (a i), unitInterval.nonneg (b i)]⟩
  have habs_prod : |∏ i : Fin d, (1 - (a i : ℝ) - b i)| ≤ 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun i _ ↦ abs_nonneg _) (fun i _ ↦ habs_factor i)
  have habs_mul : |θ * ∏ i : Fin d, (1 - (a i : ℝ) - b i)| ≤ 1 := by
    rw [abs_mul]
    calc |θ| * |∏ i : Fin d, (1 - (a i : ℝ) - b i)|
        ≤ 1 * 1 := mul_le_mul (abs_le.mpr hθ) habs_prod (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  exact mul_nonneg hprod_nonneg (by linarith [(abs_le.mp habs_mul).1])

/-- The **multivariate Farlie–Gumbel–Morgenstern (FGM) `d`-copula**
`C^{FGM}_θ(u) = (∏ i, u i) * (1 + θ * ∏ i, (1 - u i))` for `d ≥ 2` (`[d.AtLeastTwo]`) and
`θ ∈ [-1, 1]`. -/
def fgm {d : ℕ} [d.AtLeastTwo] (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) : MultivariateCopula d where
  toFun u := (∏ i : Fin d, (u i : ℝ)) * (1 + θ * ∏ i : Fin d, (1 - (u i : ℝ)))
  grounded' := fun u ⟨i, hi⟩ ↦ by
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), zero_mul]
  uniform_margin' i t := by
    have hfirst : (∏ j : Fin d, ((Function.update (1 : Fin d → unitInterval) i t j :
        unitInterval) : ℝ)) = t :=
      Finset.prod_eq_single i (fun j _ hji ↦ by simp [hji])
        (fun hi ↦ (hi (Finset.mem_univ i)).elim) |>.trans (by simp)
    have hex_ne : ∃ j : Fin d, j ≠ i := by
      have hd2 : 2 ≤ d := Nat.AtLeastTwo.prop
      rcases eq_or_ne i ⟨0, by omega⟩ with rfl | hi0
      · exact ⟨⟨1, by omega⟩, fun h ↦ by simp [Fin.ext_iff] at h⟩
      · exact ⟨⟨0, by omega⟩, hi0.symm⟩
    obtain ⟨j, hji⟩ := hex_ne
    have hsecond : (∏ k : Fin d,
        (1 - ((Function.update (1 : Fin d → unitInterval) i t k : unitInterval) : ℝ))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hji])
    rw [hfirst, hsecond, mul_zero, add_zero, mul_one]
  hyperrectVol_nonneg' _ _ hab := hyperrectVol_fgmFun_nonneg hθ hab

/-- Definitional unfolding of `MultivariateCopula.fgm`. -/
theorem fgm_def {d : ℕ} [d.AtLeastTwo] (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1)
    (u : Fin d → unitInterval) :
    fgm θ hθ u = (∏ i : Fin d, (u i : ℝ)) * (1 + θ * ∏ i : Fin d, (1 - (u i : ℝ))) := by
  rw [← toFun_eq_coe]; rfl

/-- Pointwise evaluation of `MultivariateCopula.fgm`. -/
@[simp, grind =]
theorem fgm_apply {d : ℕ} [d.AtLeastTwo] (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1)
    (u : Fin d → unitInterval) :
    fgm θ hθ u = (∏ i : Fin d, (u i : ℝ)) * (1 + θ * ∏ i : Fin d, (1 - (u i : ℝ))) := by
  rw [← toFun_eq_coe]; rfl

/-- Exact factored hyperrectangle volume formula for `MultivariateCopula.fgm`. -/
theorem hyperrectVol_fgm {d : ℕ} [d.AtLeastTwo] (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1)
    (a b : Fin d → unitInterval) :
    hyperrectVol (fgm θ hθ) a b =
      (∏ i : Fin d, ((b i : ℝ) - a i)) * (1 + θ * ∏ i : Fin d, (1 - (a i : ℝ) - b i)) := by
  have hfun : (fgm θ hθ : (Fin d → unitInterval) → ℝ) =
      fun u ↦ (∏ i : Fin d, (u i : ℝ)) * (1 + θ * ∏ i : Fin d, (1 - (u i : ℝ))) :=
    funext (fgm_apply θ hθ)
  rw [hfun]
  exact hyperrectVol_fgmFun θ a b

/-- At parameter `θ = 0`, the multivariate FGM copula reduces to `indep d`. -/
@[simp]
theorem fgm_zero {d : ℕ} [d.AtLeastTwo] (h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) :
    fgm (d := d) 0 h0 = indep d := by
  ext u; simp

/-- Every proper subset marginal slice `K ⊂ Finset.univ` of `fgm θ hθ` collapses to the
independence product `∏ i ∈ K, u i`. -/
theorem marginalSlice_fgm_of_ssubset {d : ℕ} [d.AtLeastTwo] (θ : ℝ)
    (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) {K : Finset (Fin d)} (hK : K ⊂ Finset.univ)
    (u : Fin d → unitInterval) :
    (fgm θ hθ).marginalSlice K u = ∏ i ∈ K, (u i : ℝ) := by
  obtain ⟨j, _, hjK⟩ := Finset.exists_of_ssubset hK
  rw [marginalSlice_apply, fgm_apply]
  have hzero : (∏ i : Fin d,
      (1 - ((if i ∈ K then u i else 1 : unitInterval) : ℝ))) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hjK])
  rw [hzero, mul_zero, add_zero, mul_one]
  have hprod : (∏ i : Fin d, ((if i ∈ K then u i else 1 : unitInterval) : ℝ)) =
      ∏ i ∈ K, (u i : ℝ) := by
    have heq : (∏ i : Fin d, ((if i ∈ K then u i else 1 : unitInterval) : ℝ)) =
        ∏ i : Fin d, if i ∈ K then (u i : ℝ) else 1 :=
      Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> simp
    rw [heq, Finset.prod_ite_mem, Finset.univ_inter]
  exact hprod

/-- Every strict lower-dimensional `m`-marginal (`m < d`) of `fgm θ hθ` equals the independence
copula `indep m`. -/
theorem marginal_fgm_of_lt {m d : ℕ} [d.AtLeastTwo] {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1)
    (e : Fin m ↪ Fin d) (hmd : m < d) :
    (fgm θ hθ).marginal e = indep m := by
  ext u
  rw [marginal_apply, fgm_apply, indep_apply]
  have hcard : (Finset.univ.map e).card < (Finset.univ : Finset (Fin d)).card := by
    simpa [Finset.card_map, Finset.card_univ, Fintype.card_fin] using hmd
  have hssub : Finset.univ.map e ⊂ Finset.univ :=
    Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun h ↦ by rw [h] at hcard; exact lt_irrefl _ hcard⟩
  obtain ⟨j, _, hj_img⟩ := Finset.exists_of_ssubset hssub
  have hnex : ¬ ∃ k, e k = j := fun ⟨k, hk⟩ ↦
    hj_img (Finset.mem_map.mpr ⟨k, Finset.mem_univ k, hk⟩)
  have hzero : (∏ i : Fin d,
      (1 - ((if h : ∃ k, e k = i then u h.choose else 1 : unitInterval) : ℝ))) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hnex])
  rw [hzero, mul_zero, add_zero, mul_one]
  have hsub :
      ∏ i : Fin d, ((if h : ∃ k, e k = i then u h.choose else 1 : unitInterval) : ℝ) =
        ∏ i ∈ Finset.univ.map e,
          ((if h : ∃ k, e k = i then u h.choose else 1 : unitInterval) : ℝ) := by
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    have hni : ¬ ∃ k, e k = i := fun ⟨k, hk⟩ ↦
      hi (Finset.mem_map.mpr ⟨k, Finset.mem_univ k, hk⟩)
    simp [hni]
  rw [hsub, Finset.prod_map]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hex : ∃ j, e j = e k := ⟨k, rfl⟩
  have hc : hex.choose = k := e.injective hex.choose_spec
  rw [dite_eq_left hex, hc]

/-- The survival copula of `fgm θ hθ` is `fgm ((-1) ^ d * θ) ...`, preserving `θ` in even
dimensions and negating `θ` in odd dimensions. -/
theorem survival_fgm {d : ℕ} [d.AtLeastTwo] (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    (fgm (d := d) θ hθ).survival =
      fgm (d := d) ((-1 : ℝ) ^ d * θ) (by
        rcases neg_one_pow_eq_or ℝ d with h | h <;> rw [h]
        · simpa using hθ
        · exact ⟨by linarith [hθ.2], by linarith [hθ.1]⟩) := by
  ext u
  rw [survival_apply, hyperrectVol_fgm, fgm_apply]
  have h1 : (∏ i : Fin d, (((1 : Fin d → unitInterval) i : ℝ) - unitInterval.symm (u i))) =
      ∏ i : Fin d, (u i : ℝ) :=
    Finset.prod_congr rfl fun i _ ↦ by simp [unitInterval.coe_symm_eq]
  have h2 :
      (∏ i : Fin d, (1 - (unitInterval.symm (u i) : ℝ) - ((1 : Fin d → unitInterval) i : ℝ))) =
        (-1 : ℝ) ^ d * ∏ i : Fin d, (1 - (u i : ℝ)) := by
    have hterm :
        (∏ i : Fin d, (1 - (unitInterval.symm (u i) : ℝ) - ((1 : Fin d → unitInterval) i : ℝ))) =
          ∏ i : Fin d, -(1 - (u i : ℝ)) :=
      Finset.prod_congr rfl fun i _ ↦ by simp [unitInterval.coe_symm_eq]
    rw [hterm, Finset.prod_neg]
    simp
  rw [h1, h2]
  ring

/-- Bivariate identification: `equivBivariate (fgm θ hθ) = Copula.fgm θ hθ`. -/
@[simp]
theorem equivBivariate_fgm (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    equivBivariate (fgm θ hθ) = Copula.fgm θ hθ := by
  ext u v
  simp only [equivBivariate_apply, fgm_apply, Copula.fgm_apply, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Dimension sharpness counterexample (`d = 1`): at `θ = 1`, the FGM kernel
`u ↦ u₀ * (1 + (1 - u₀))` fails uniform one-dimensional marginals and is not a `1`-copula. -/
theorem not_isMultivariateCopula_fgm_one :
    ¬ IsMultivariateCopula 1
      (fun u : Fin 1 → unitInterval ↦
        (∏ i : Fin 1, (u i : ℝ)) * (1 + (1 : ℝ) * ∏ i : Fin 1, (1 - (u i : ℝ)))) := by
  intro hC
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hm := (isMultivariateCopula_iff.mp hC).2.1 0 half
  simp only [Fin.prod_univ_one, Function.update_self, half] at hm
  norm_num at hm

end MultivariateCopula

end ProbabilityTheory
