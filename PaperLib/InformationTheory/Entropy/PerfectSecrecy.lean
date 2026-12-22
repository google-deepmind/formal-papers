module

public import PaperLib.InformationTheory.Entropy.Conditional

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Shannon Perfect Secrecy, Information-Theoretic Equivalences, and Key-Space Bounds

Information-theoretic secrecy for deterministic-key symmetric encryption `enc : K → M → C`
under independent message distribution `pM : PMF M` and key distribution `pK : PMF K`,
following Shannon's *Communication Theory of Secrecy Systems* (1949):

- Joint plaintext-ciphertext distribution `InformationTheory.cipherJointPMF` and ciphertext
  marginal `InformationTheory.cipherPMF` on arbitrary message, key, and ciphertext types.
- Perfect secrecy `InformationTheory.HasPerfectSecrecy` and its equivalences with uniform
  conditional ciphertext distributions (`hasPerfectSecrecy_iff_likelihood_const`), Bayes posterior
  invariance (`hasPerfectSecrecy_iff_posterior_eq_prior`,
  `hasPerfectSecrecy_iff_fiberCond_map_fst`), product-measure factorization
  (`hasPerfectSecrecy_iff_toMeasure_eq_prod`), vanishing mutual information
  (`hasPerfectSecrecy_iff_mutualInfo_eq_zero`), random-variable independence
  (`hasPerfectSecrecy_iff_indepFun`), and conditional equivocation equality
  (`hasPerfectSecrecy_iff_condEntropyReal_eq`).
- Bijective uniform-key sufficiency / one-time pad principle
  (`hasPerfectSecrecy_of_uniformFintype_bijective`, `cipherPMF_uniformFintype_of_bijective`,
  `mutualInfo_cipherJointPMF_of_uniformFintype_bijective`).
- Shannon's key-space and ciphertext-space cardinality lower bounds
  (`card_support_le_of_hasPerfectSecrecy`, `card_le_of_hasPerfectSecrecy`).
- Non-vacuity and sharpness witnesses on `Bool` and `Unit` (`hasPerfectSecrecy_bool_xor`,
  `hasPerfectSecrecy_bool_xor_iff_eq_uniformFintype`, `exists_bool_xor_hasPerfectSecrecy`,
  `not_hasPerfectSecrecy_unit_key`, `exists_bool_not_hasPerfectSecrecy`).

## Main declarations

- `InformationTheory.cipherJointPMF`, `InformationTheory.cipherJointPMF_def`,
  `InformationTheory.cipherJointPMF_apply`, `InformationTheory.cipherJointPMF_apply_fintype`,
  `InformationTheory.cipherJointPMF_map_fst`, `InformationTheory.cipherPMF`,
  `InformationTheory.cipherPMF_def`, `InformationTheory.cipherJointPMF_map_snd`,
  `InformationTheory.cipherPMF_apply`, `InformationTheory.cipherPMF_apply_fintype`.
- `InformationTheory.HasPerfectSecrecy`, `InformationTheory.hasPerfectSecrecy_def`,
  `InformationTheory.hasPerfectSecrecy_iff`, `InformationTheory.hasPerfectSecrecy_iff_forall`,
  `InformationTheory.hasPerfectSecrecy_iff_eq_prod`,
  `InformationTheory.hasPerfectSecrecy_iff_map_eq`,
  `InformationTheory.hasPerfectSecrecy_iff_likelihood_const`,
  `InformationTheory.hasPerfectSecrecy_iff_posterior_eq_prior`,
  `InformationTheory.hasPerfectSecrecy_iff_fiberCond_map_fst`,
  `InformationTheory.hasPerfectSecrecy_iff_toMeasure_eq_prod`,
  `InformationTheory.hasPerfectSecrecy_iff_mutualInfo_eq_zero`,
  `InformationTheory.hasPerfectSecrecy_iff_indepFun`,
  `InformationTheory.hasPerfectSecrecy_iff_condEntropyReal_eq`.
- `InformationTheory.hasPerfectSecrecy_of_uniformFintype_bijective`,
  `InformationTheory.hasPerfectSecrecy_of_uniformFintype_equiv`,
  `InformationTheory.cipherPMF_uniformFintype_of_bijective`,
  `InformationTheory.mutualInfo_cipherJointPMF_of_uniformFintype_bijective`.
- `InformationTheory.card_support_le_of_hasPerfectSecrecy`,
  `InformationTheory.card_le_of_hasPerfectSecrecy`,
  `InformationTheory.card_le_card_of_hasPerfectSecrecy`.
- `InformationTheory.hasPerfectSecrecy_bool_xor`,
  `InformationTheory.hasPerfectSecrecy_bool_xor_iff_eq_uniformFintype`,
  `InformationTheory.exists_bool_xor_hasPerfectSecrecy`,
  `InformationTheory.not_hasPerfectSecrecy_unit_key`,
  `InformationTheory.exists_bool_not_hasPerfectSecrecy`.

## References

* Michael Stephen Fiske, *Dynamic Level Sets*, arXiv:2602.22530 (2026) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace InformationTheory

section CipherDistributions

variable {M K C : Type*}

/-- Joint plaintext-ciphertext probability mass function induced by independent message
distribution `pM`, key distribution `pK`, and deterministic encryption `enc : K → M → C`. -/
def cipherJointPMF (pM : PMF M) (pK : PMF K) (enc : K → M → C) : PMF (M × C) :=
  (pM.prod pK).map fun mk ↦ (mk.1, enc mk.2 mk.1)

/-- Definitional unfolding of `cipherJointPMF`. -/
lemma cipherJointPMF_def (pM : PMF M) (pK : PMF K) (enc : K → M → C) :
    cipherJointPMF pM pK enc = (pM.prod pK).map fun mk ↦ (mk.1, enc mk.2 mk.1) := by
  rfl

/-- Marginal ciphertext probability mass function obtained by projecting `cipherJointPMF` onto the
ciphertext coordinate. -/
def cipherPMF (pM : PMF M) (pK : PMF K) (enc : K → M → C) : PMF C :=
  (cipherJointPMF pM pK enc).map Prod.snd

/-- Definitional unfolding of `cipherPMF`. -/
lemma cipherPMF_def (pM : PMF M) (pK : PMF K) (enc : K → M → C) :
    cipherPMF pM pK enc = (cipherJointPMF pM pK enc).map Prod.snd := by
  rfl

/-- Pushing `cipherJointPMF pM pK enc` forward along the plaintext projection recovers `pM`. -/
@[simp]
theorem cipherJointPMF_map_fst (pM : PMF M) (pK : PMF K) (enc : K → M → C) :
    (cipherJointPMF pM pK enc).map Prod.fst = pM := by
  classical
  rw [cipherJointPMF_def, PMF.map_comp]
  ext m
  rw [PMF.map_apply, _root_.tsum_prod']
  have hsingle : ∀ m' : M,
      (∑' k : K, if m = m' then (pM.prod pK) (m', k) else 0) =
        if m' = m then pM m else 0 := fun m' ↦ by
    by_cases hm : m = m'
    · subst hm
      simp [PMF.prod_apply, ENNReal.tsum_mul_left, pK.tsum_coe]
    · simp [hm, Ne.symm hm]
  simp_rw [Function.comp_apply, hsingle, tsum_ite_eq]

/-- Pushing `cipherJointPMF pM pK enc` forward along the ciphertext projection yields
`cipherPMF pM pK enc`. -/
@[simp]
theorem cipherJointPMF_map_snd (pM : PMF M) (pK : PMF K) (enc : K → M → C) :
    (cipherJointPMF pM pK enc).map Prod.snd = cipherPMF pM pK enc :=
  (cipherPMF_def pM pK enc).symm

/-- Pointwise mass of `cipherJointPMF pM pK enc` expressed via the key-pushforward likelihood
`pK.map (fun k ↦ enc k m)`. -/
theorem cipherJointPMF_eq_mul_map (pM : PMF M) (pK : PMF K) (enc : K → M → C)
    (m : M) (c : C) :
    cipherJointPMF pM pK enc (m, c) = pM m * (pK.map fun k ↦ enc k m) c := by
  classical
  rw [cipherJointPMF_def, PMF.map_apply, _root_.tsum_prod', tsum_eq_single m]
  · rw [PMF.map_apply, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    by_cases hck : c = enc k m
    · simp [hck, PMF.prod_apply]
    · simp [hck]
  · intro m' hm'
    refine tsum_eq_zero_iff.mpr fun k ↦ ?_
    simp [hm'.symm]

/-- Monadic-bind expression for `cipherJointPMF`. -/
theorem cipherJointPMF_eq_bind (pM : PMF M) (pK : PMF K) (enc : K → M → C) :
    cipherJointPMF pM pK enc = pM.bind fun m ↦ pK.map fun k ↦ (m, enc k m) := by
  classical
  ext ⟨m, c⟩
  rw [cipherJointPMF_eq_mul_map, PMF.bind_apply, tsum_eq_single m]
  · rw [PMF.map_apply, PMF.map_apply]
    congr 1
    exact tsum_congr fun k ↦ by by_cases h : c = enc k m <;> simp [h]
  · intro m' hm'
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun k ↦ by simp [hm'.symm], mul_zero]

/-- Pointwise mass of `cipherPMF pM pK enc` as a `pM`-weighted average of `cipherJointPMF`. -/
theorem cipherPMF_eq_tsum_cipherJointPMF (pM : PMF M) (pK : PMF K) (enc : K → M → C) (c : C) :
    cipherPMF pM pK enc c = ∑' m : M, cipherJointPMF pM pK enc (m, c) := by
  rw [cipherPMF_def, PMF.map_snd_apply]

/-- Pointwise mass of `cipherPMF pM pK enc` as a `pM`-weighted average of key-pushforward
likelihoods. -/
theorem cipherPMF_eq_tsum_map (pM : PMF M) (pK : PMF K) (enc : K → M → C) (c : C) :
    cipherPMF pM pK enc c = ∑' m : M, pM m * (pK.map fun k ↦ enc k m) c := by
  rw [cipherPMF_eq_tsum_cipherJointPMF]
  exact tsum_congr fun m ↦ cipherJointPMF_eq_mul_map pM pK enc m c

/-- Monadic-bind expression for `cipherPMF`. -/
theorem cipherPMF_eq_bind (pM : PMF M) (pK : PMF K) (enc : K → M → C) :
    cipherPMF pM pK enc = pM.bind fun m ↦ pK.map fun k ↦ enc k m := by
  ext c
  rw [cipherPMF_eq_tsum_map, PMF.bind_apply]

/-- Pointwise evaluation of `cipherJointPMF pM pK enc` at `(m, c)`. -/
@[simp, grind =]
theorem cipherJointPMF_apply [DecidableEq C]
    (pM : PMF M) (pK : PMF K) (enc : K → M → C) (m : M) (c : C) :
    cipherJointPMF pM pK enc (m, c) = pM m * ∑' k : K, if enc k m = c then pK k else 0 := by
  classical
  rw [cipherJointPMF_eq_mul_map, PMF.map_apply]
  congr 1
  refine tsum_congr fun k ↦ ?_
  by_cases h : enc k m = c
  · simp [h]
  · simp [h, Ne.symm h]

/-- Pointwise evaluation of `cipherPMF pM pK enc` at `c`. -/
@[simp, grind =]
theorem cipherPMF_apply [DecidableEq C]
    (pM : PMF M) (pK : PMF K) (enc : K → M → C) (c : C) :
    cipherPMF pM pK enc c = ∑' m : M, pM m * ∑' k : K, if enc k m = c then pK k else 0 := by
  rw [cipherPMF_eq_tsum_cipherJointPMF]
  exact tsum_congr fun m ↦ cipherJointPMF_apply pM pK enc m c

/-- Finite-key pointwise evaluation of `cipherJointPMF pM pK enc` at `(m, c)`. -/
theorem cipherJointPMF_apply_fintype [Fintype K] [DecidableEq C]
    (pM : PMF M) (pK : PMF K) (enc : K → M → C) (m : M) (c : C) :
    cipherJointPMF pM pK enc (m, c) = pM m * ∑ k : K, if enc k m = c then pK k else 0 := by
  rw [cipherJointPMF_apply, tsum_fintype]

/-- Finite-key, finite-message pointwise evaluation of `cipherPMF pM pK enc` at `c`. -/
theorem cipherPMF_apply_fintype [Fintype M] [Fintype K] [DecidableEq C]
    (pM : PMF M) (pK : PMF K) (enc : K → M → C) (c : C) :
    cipherPMF pM pK enc c = ∑ m : M, pM m * ∑ k : K, if enc k m = c then pK k else 0 := by
  rw [cipherPMF_eq_tsum_cipherJointPMF, tsum_fintype]
  exact Finset.sum_congr rfl fun m _ ↦ cipherJointPMF_apply_fintype pM pK enc m c

/-- The first marginal of `(cipherJointPMF pM pK enc).toMeasure` is `pM.toMeasure`. -/
@[simp]
theorem toMeasure_cipherJointPMF_fst [MeasurableSpace M] [MeasurableSpace C]
    (pM : PMF M) (pK : PMF K) (enc : K → M → C) :
    (cipherJointPMF pM pK enc).toMeasure.fst = pM.toMeasure := by
  rw [Measure.fst, PMF.toMeasure_map _ _ measurable_fst, cipherJointPMF_map_fst]

/-- The second marginal of `(cipherJointPMF pM pK enc).toMeasure` is
`(cipherPMF pM pK enc).toMeasure`. -/
@[simp]
theorem toMeasure_cipherJointPMF_snd [MeasurableSpace M] [MeasurableSpace C]
    (pM : PMF M) (pK : PMF K) (enc : K → M → C) :
    (cipherJointPMF pM pK enc).toMeasure.snd = (cipherPMF pM pK enc).toMeasure := by
  rw [Measure.snd, PMF.toMeasure_map _ _ measurable_snd, cipherJointPMF_map_snd]

end CipherDistributions

section PerfectSecrecyEquivalences

variable {M K C : Type*}

/-- Shannon's **perfect secrecy** condition for deterministic-key encryption `enc : K → M → C`:
for every message `m` of positive prior probability `pM m ≠ 0` and every ciphertext `c`, the joint
probability `cipherJointPMF pM pK enc (m, c)` factors as `pM m * cipherPMF pM pK enc c`. -/
def HasPerfectSecrecy (pM : PMF M) (pK : PMF K) (enc : K → M → C) : Prop :=
  ∀ m : M, pM m ≠ 0 → ∀ c : C,
    cipherJointPMF pM pK enc (m, c) = pM m * cipherPMF pM pK enc c

/-- Definitional unfolding of `HasPerfectSecrecy`. -/
lemma hasPerfectSecrecy_def (pM : PMF M) (pK : PMF K) (enc : K → M → C) :
    HasPerfectSecrecy pM pK enc =
      ∀ m : M, pM m ≠ 0 → ∀ c : C,
        cipherJointPMF pM pK enc (m, c) = pM m * cipherPMF pM pK enc c := by
  rfl

/-- Characterization of `HasPerfectSecrecy`. -/
@[simp, grind =]
theorem hasPerfectSecrecy_iff (pM : PMF M) (pK : PMF K) (enc : K → M → C) :
    HasPerfectSecrecy pM pK enc ↔
      ∀ m : M, pM m ≠ 0 → ∀ c : C,
        cipherJointPMF pM pK enc (m, c) = pM m * cipherPMF pM pK enc c := by
  exact Iff.rfl

/-- Unconditional factorization characterization of `HasPerfectSecrecy` across all messages
(including null-probability messages). -/
theorem hasPerfectSecrecy_iff_forall (pM : PMF M) (pK : PMF K) (enc : K → M → C) :
    HasPerfectSecrecy pM pK enc ↔
      ∀ m : M, ∀ c : C, cipherJointPMF pM pK enc (m, c) = pM m * cipherPMF pM pK enc c := by
  rw [hasPerfectSecrecy_iff]
  refine ⟨fun h m c ↦ ?_, fun h m _ c ↦ h m c⟩
  by_cases hm : pM m = 0
  · rw [cipherJointPMF_eq_mul_map, hm, zero_mul, zero_mul]
  · exact h m hm c

/-- Product-PMF factorization characterization of `HasPerfectSecrecy`:
`cipherJointPMF pM pK enc = pM.prod (cipherPMF pM pK enc)`. -/
theorem hasPerfectSecrecy_iff_eq_prod (pM : PMF M) (pK : PMF K) (enc : K → M → C) :
    HasPerfectSecrecy pM pK enc ↔ cipherJointPMF pM pK enc = pM.prod (cipherPMF pM pK enc) := by
  rw [hasPerfectSecrecy_iff_forall, PMF.ext_iff, Prod.forall]
  exact forall₂_congr fun m c ↦ by rw [PMF.prod_apply]

/-- Conditional ciphertext-distribution invariance: `HasPerfectSecrecy` holds if and only if for
every message `m` of positive probability, the induced ciphertext distribution
`pK.map (fun k ↦ enc k m)` equals the marginal ciphertext distribution `cipherPMF pM pK enc`. -/
theorem hasPerfectSecrecy_iff_map_eq (pM : PMF M) (pK : PMF K) (enc : K → M → C) :
    HasPerfectSecrecy pM pK enc ↔
      ∀ m : M, pM m ≠ 0 → pK.map (fun k ↦ enc k m) = cipherPMF pM pK enc := by
  rw [hasPerfectSecrecy_iff]
  refine forall₂_congr fun m hm ↦ ?_
  rw [PMF.ext_iff]
  refine forall_congr' fun c ↦ ?_
  rw [cipherJointPMF_eq_mul_map, ENNReal.mul_right_inj hm (pM.apply_ne_top m)]

/-- Shannon's likelihood-constancy criterion: `HasPerfectSecrecy` holds if and only if all
positive-probability messages `m₁, m₂` induce the exact same ciphertext distribution under
`pK`. -/
theorem hasPerfectSecrecy_iff_likelihood_const (pM : PMF M) (pK : PMF K) (enc : K → M → C) :
    HasPerfectSecrecy pM pK enc ↔
      ∀ m₁ m₂ : M, pM m₁ ≠ 0 → pM m₂ ≠ 0 →
        pK.map (fun k ↦ enc k m₁) = pK.map (fun k ↦ enc k m₂) := by
  rw [hasPerfectSecrecy_iff_map_eq]
  refine ⟨fun h m₁ m₂ hm₁ hm₂ ↦ (h m₁ hm₁).trans (h m₂ hm₂).symm, fun h m₁ hm₁ ↦ ?_⟩
  ext c
  rw [cipherPMF_eq_tsum_map]
  have hterm : ∀ m₂ : M, pM m₂ * (pK.map fun k ↦ enc k m₂) c =
      pM m₂ * (pK.map fun k ↦ enc k m₁) c := fun m₂ ↦ by
    by_cases hm₂ : pM m₂ = 0
    · simp [hm₂]
    · rw [h m₂ m₁ hm₂ hm₁]
  simp_rw [hterm, ENNReal.tsum_mul_right, pM.tsum_coe, one_mul]

/-- Bayes posterior invariance characterization of `HasPerfectSecrecy`: for every ciphertext `c`
with nonzero probability, the posterior probability of `m` given `c` equals its prior `pM m`. -/
theorem hasPerfectSecrecy_iff_posterior_eq_prior (pM : PMF M) (pK : PMF K) (enc : K → M → C) :
    HasPerfectSecrecy pM pK enc ↔
      ∀ c : C, cipherPMF pM pK enc c ≠ 0 → ∀ m : M,
        cipherJointPMF pM pK enc (m, c) / cipherPMF pM pK enc c = pM m := by
  rw [hasPerfectSecrecy_iff_forall]
  refine ⟨fun h c hc m ↦ ?_, fun h m c ↦ ?_⟩
  · rw [h m c, ENNReal.mul_div_cancel_right hc ((cipherPMF pM pK enc).apply_ne_top c)]
  · by_cases hc : cipherPMF pM pK enc c = 0
    · have hle : cipherJointPMF pM pK enc (m, c) ≤ cipherPMF pM pK enc c := by
        rw [cipherPMF_eq_tsum_cipherJointPMF]
        exact le_tsum (fun m' ↦ cipherJointPMF pM pK enc (m', c)) m
      rw [hc] at hle ⊢
      rw [mul_zero, le_antisymm hle zero_le]
    · rw [← h c hc m, ENNReal.div_mul_cancel hc ((cipherPMF pM pK enc).apply_ne_top c)]

/-- Evaluation of the first-coordinate marginal of the fiber conditional distribution
`(cipherJointPMF pM pK enc).fiberCond Prod.snd c hc` as the Bayes posterior mass. -/
theorem fiberCond_cipherJointPMF_map_fst_apply (pM : PMF M) (pK : PMF K) (enc : K → M → C)
    (c : C) (hc : (cipherJointPMF pM pK enc).map Prod.snd c ≠ 0) (m : M) :
    ((cipherJointPMF pM pK enc).fiberCond Prod.snd c hc).map Prod.fst m =
      cipherJointPMF pM pK enc (m, c) / cipherPMF pM pK enc c := by
  rw [PMF.map_fst_apply, tsum_eq_single c]
  · rw [PMF.fiberCond_apply, Set.indicator_of_mem rfl, cipherJointPMF_map_snd, div_eq_mul_inv]
  · intro c' hc'
    rw [PMF.fiberCond_apply, Set.indicator_of_notMem (by simp [hc']), zero_mul]

/-- Fiber-conditional posterior characterization of `HasPerfectSecrecy` using `PMF.fiberCond`:
conditioning `cipherJointPMF` on any observed positive-probability ciphertext `c` and projecting
to the plaintext coordinate recovers the prior `pM`. -/
theorem hasPerfectSecrecy_iff_fiberCond_map_fst (pM : PMF M) (pK : PMF K) (enc : K → M → C) :
    HasPerfectSecrecy pM pK enc ↔
      ∀ (c : C) (hc : (cipherJointPMF pM pK enc).map Prod.snd c ≠ 0),
        ((cipherJointPMF pM pK enc).fiberCond Prod.snd c hc).map Prod.fst = pM := by
  rw [hasPerfectSecrecy_iff_posterior_eq_prior]
  refine ⟨fun h c hc ↦ ?_, fun h c hc m ↦ ?_⟩
  · ext m
    have hc' : cipherPMF pM pK enc c ≠ 0 := by rwa [← cipherJointPMF_map_snd]
    rw [fiberCond_cipherJointPMF_map_fst_apply pM pK enc c hc m]
    exact h c hc' m
  · have hc' : (cipherJointPMF pM pK enc).map Prod.snd c ≠ 0 := by
      rwa [cipherJointPMF_map_snd]
    rw [← fiberCond_cipherJointPMF_map_fst_apply pM pK enc c hc' m, h c hc']

private lemma toMeasure_prod_pmf {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (p : PMF X) (q : PMF Y) :
    (p.prod q).toMeasure = p.toMeasure.prod q.toMeasure := by
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [(p.prod q).toMeasure_apply (hs.prod ht), p.toMeasure_apply hs, q.toMeasure_apply ht,
    _root_.tsum_prod']
  have hpoint : ∀ x y, (s ×ˢ t).indicator (p.prod q) (x, y) =
      s.indicator p x * t.indicator q y := fun x y ↦ by
    by_cases hx : x ∈ s <;> by_cases hy : y ∈ t <;> simp [hx, hy]
  simp_rw [hpoint, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

/-- Product-measure factorization characterization of `HasPerfectSecrecy`. -/
theorem hasPerfectSecrecy_iff_toMeasure_eq_prod [MeasurableSpace M] [MeasurableSingletonClass M]
    [MeasurableSpace C] [MeasurableSingletonClass C]
    (pM : PMF M) (pK : PMF K) (enc : K → M → C) :
    HasPerfectSecrecy pM pK enc ↔
      (cipherJointPMF pM pK enc).toMeasure =
        pM.toMeasure.prod (cipherPMF pM pK enc).toMeasure := by
  rw [hasPerfectSecrecy_iff_eq_prod, ← PMF.toMeasure_inj, toMeasure_prod_pmf]

/-- Mutual-information characterization of `HasPerfectSecrecy`: perfect secrecy holds if and only
if the mutual information of the joint plaintext-ciphertext law vanishes. -/
theorem hasPerfectSecrecy_iff_mutualInfo_eq_zero [MeasurableSpace M] [MeasurableSingletonClass M]
    [MeasurableSpace C] [MeasurableSingletonClass C]
    (pM : PMF M) (pK : PMF K) (enc : K → M → C) :
    HasPerfectSecrecy pM pK enc ↔ mutualInfo (cipherJointPMF pM pK enc).toMeasure = 0 := by
  rw [hasPerfectSecrecy_iff_toMeasure_eq_prod, mutualInfo_eq_zero_iff,
    toMeasure_cipherJointPMF_fst, toMeasure_cipherJointPMF_snd]

/-- Independence characterization of `HasPerfectSecrecy`: plaintext and ciphertext projections are
independent under `(cipherJointPMF pM pK enc).toMeasure` if and only if perfect secrecy holds. -/
theorem hasPerfectSecrecy_iff_indepFun [MeasurableSpace M] [MeasurableSingletonClass M]
    [MeasurableSpace C] [MeasurableSingletonClass C]
    (pM : PMF M) (pK : PMF K) (enc : K → M → C) :
    HasPerfectSecrecy pM pK enc ↔
      Prod.fst ⟂ᵢ[(cipherJointPMF pM pK enc).toMeasure] Prod.snd := by
  rw [hasPerfectSecrecy_iff_mutualInfo_eq_zero,
    ← mutualInfoRV_eq_zero_iff_indepFun measurable_fst.aemeasurable measurable_snd.aemeasurable,
    mutualInfoRV_def, show (fun z : M × C ↦ (z.1, z.2)) = id from rfl, Measure.map_id]

/-- Equivocation characterization of `HasPerfectSecrecy` on finite plaintext and ciphertext
alphabets: perfect secrecy holds if and only if the conditional Shannon entropy `H(M | C)` equals
the message entropy `H(M)`. -/
theorem hasPerfectSecrecy_iff_condEntropyReal_eq [Fintype M] [Fintype C]
    [MeasurableSpace M] [MeasurableSingletonClass M]
    [MeasurableSpace C] [MeasurableSingletonClass C]
    (pM : PMF M) (pK : PMF K) (enc : K → M → C) :
    HasPerfectSecrecy pM pK enc ↔
      condEntropyReal (cipherJointPMF pM pK enc).toMeasure = pmfShannonEntropyReal pM := by
  set ρ : Measure (M × C) := (cipherJointPMF pM pK enc).toMeasure
  have hfin : mutualInfo ρ ≠ ∞ := mutualInfo_ne_top_of_fintype ρ
  have hmi : (mutualInfo ρ).toReal = pmfShannonEntropyReal pM - condEntropyReal ρ := by
    rw [toReal_mutualInfo_eq ρ, toMeasure_cipherJointPMF_fst, shannonEntropyReal_toMeasure,
      shannonEntropyReal_eq_snd_add_condEntropyReal ρ]
    ring
  rw [hasPerfectSecrecy_iff_mutualInfo_eq_zero]
  rw [show mutualInfo ρ = 0 ↔ (mutualInfo ρ).toReal = 0 from
    ⟨fun h ↦ by simp [h], fun h ↦ ((ENNReal.toReal_eq_zero_iff _).1 h).resolve_right hfin⟩]
  rw [hmi, sub_eq_zero, eq_comm]

end PerfectSecrecyEquivalences

section BijectiveUniformKey

variable {M K C : Type*}

private lemma map_uniformFintype_of_bijective_apply [Fintype K] [Nonempty K]
    {f : K → C} (hf : Function.Bijective f) (c : C) :
    (PMF.uniformFintype K).map f c = (Fintype.card K : ℝ≥0∞)⁻¹ := by
  classical
  obtain ⟨k₀, hk₀⟩ := hf.surjective c
  rw [PMF.map_apply, tsum_eq_single k₀]
  · simp [hk₀]
  · intro k hk
    exact ite_eq_right_iff.mpr fun h ↦ absurd (hf.injective (hk₀.trans h)).symm hk

/-- **Bijective Uniform-Key Sufficiency (One-Time Pad Principle)**: if the key is uniformly
distributed on a nonempty finite type `K` and for every positive-probability message `m`, the
key-to-ciphertext map `fun k ↦ enc k m` is bijective, then the cipher achieves perfect secrecy. -/
theorem hasPerfectSecrecy_of_uniformFintype_bijective [Fintype K] [Nonempty K]
    (pM : PMF M) (enc : K → M → C)
    (hbij : ∀ m : M, pM m ≠ 0 → Function.Bijective (fun k ↦ enc k m)) :
    HasPerfectSecrecy pM (PMF.uniformFintype K) enc := by
  rw [hasPerfectSecrecy_iff_likelihood_const]
  intro m₁ m₂ hm₁ hm₂
  ext c
  rw [map_uniformFintype_of_bijective_apply (hbij m₁ hm₁) c,
    map_uniformFintype_of_bijective_apply (hbij m₂ hm₂) c]

/-- Equiv-bundled variant of bijective uniform-key sufficiency: if each message `m` determines an
equivalence `e m : K ≃ C`, encrypting via `fun k m ↦ e m k` with uniform key achieves perfect
secrecy for every `pM`. -/
theorem hasPerfectSecrecy_of_uniformFintype_equiv [Fintype K] [Nonempty K]
    (pM : PMF M) (e : M → K ≃ C) :
    HasPerfectSecrecy pM (PMF.uniformFintype K) (fun k m ↦ e m k) :=
  hasPerfectSecrecy_of_uniformFintype_bijective pM (fun k m ↦ e m k) fun m _ ↦ (e m).bijective

/-- Under bijective uniform-key encryption, the marginal ciphertext distribution is uniform on
`C`. -/
theorem cipherPMF_uniformFintype_of_bijective [Fintype K] [Nonempty K] [Fintype C] [Nonempty C]
    (pM : PMF M) (enc : K → M → C)
    (hbij : ∀ m : M, pM m ≠ 0 → Function.Bijective (fun k ↦ enc k m)) :
    cipherPMF pM (PMF.uniformFintype K) enc = PMF.uniformFintype C := by
  obtain ⟨m₀, hm₀⟩ := pM.support_nonempty
  have hsec := hasPerfectSecrecy_of_uniformFintype_bijective pM enc hbij
  have hmap := (hasPerfectSecrecy_iff_map_eq pM (PMF.uniformFintype K) enc).1 hsec m₀
    ((pM.mem_support_iff m₀).1 hm₀)
  have hcard : Fintype.card K = Fintype.card C :=
    Fintype.card_congr (Equiv.ofBijective (fun k ↦ enc k m₀)
      (hbij m₀ ((pM.mem_support_iff m₀).1 hm₀)))
  ext c
  rw [← hmap, map_uniformFintype_of_bijective_apply (hbij m₀ ((pM.mem_support_iff m₀).1 hm₀)) c,
    PMF.uniformFintype_apply, hcard]

/-- Under bijective uniform-key encryption, the mutual information between plaintext and
ciphertext vanishes identically. -/
theorem mutualInfo_cipherJointPMF_of_uniformFintype_bijective [Fintype K] [Nonempty K]
    [MeasurableSpace M] [MeasurableSingletonClass M]
    [MeasurableSpace C] [MeasurableSingletonClass C]
    (pM : PMF M) (enc : K → M → C)
    (hbij : ∀ m : M, pM m ≠ 0 → Function.Bijective (fun k ↦ enc k m)) :
    mutualInfo (cipherJointPMF pM (PMF.uniformFintype K) enc).toMeasure = 0 :=
  (hasPerfectSecrecy_iff_mutualInfo_eq_zero pM (PMF.uniformFintype K) enc).1
    (hasPerfectSecrecy_of_uniformFintype_bijective pM enc hbij)

end BijectiveUniformKey

section KeySpaceCardinality

variable {M K C : Type*}

/-- **Shannon's support-cardinality theorem**: when key and ciphertext alphabets are finite and
unique decryption holds on the message support (`∀ k, pK k ≠ 0 → Set.InjOn (enc k) pM.support`),
perfect secrecy implies `pM.support.ncard ≤ (cipherPMF pM pK enc).support.ncard` and
`pM.support.ncard ≤ pK.support.ncard`. -/
theorem card_support_le_of_hasPerfectSecrecy [Finite K] [Finite C]
    (pM : PMF M) (pK : PMF K) (enc : K → M → C)
    (hsec : HasPerfectSecrecy pM pK enc)
    (hdec : ∀ k : K, pK k ≠ 0 → Set.InjOn (enc k) pM.support) :
    pM.support.ncard ≤ (cipherPMF pM pK enc).support.ncard ∧
      pM.support.ncard ≤ pK.support.ncard := by
  classical
  obtain ⟨k₀, hk₀⟩ := pK.support_nonempty
  have hk₀_ne : pK k₀ ≠ 0 := (pK.mem_support_iff k₀).1 hk₀
  refine ⟨?_, ?_⟩
  · refine Set.ncard_le_ncard_of_injOn (enc k₀) (fun m hm ↦ ?_) (hdec k₀ hk₀_ne) (Set.toFinite _)
    have hm_ne : pM m ≠ 0 := (pM.mem_support_iff m).1 hm
    rw [PMF.mem_support_iff]
    intro hc0
    have hle_j : pM m * pK k₀ ≤ cipherJointPMF pM pK enc (m, enc k₀ m) := by
      rw [cipherJointPMF_apply]
      refine mul_le_mul_right ?_ (pM m)
      exact le_trans (by simp)
        (le_tsum (fun k ↦ if enc k m = enc k₀ m then pK k else 0) k₀)
    have hle_c : cipherJointPMF pM pK enc (m, enc k₀ m) ≤ cipherPMF pM pK enc (enc k₀ m) := by
      rw [cipherPMF_eq_tsum_cipherJointPMF]
      exact le_tsum (fun m' ↦ cipherJointPMF pM pK enc (m', enc k₀ m)) m
    exact mul_ne_zero hm_ne hk₀_ne (le_antisymm ((hle_j.trans hle_c).trans_eq hc0) zero_le)
  · obtain ⟨c₀, hc₀⟩ := (cipherPMF pM pK enc).support_nonempty
    have hc₀_ne : cipherPMF pM pK enc c₀ ≠ 0 := ((cipherPMF pM pK enc).mem_support_iff c₀).1 hc₀
    have hex_key : ∀ m : M, m ∈ pM.support → ∃ k : K, pK k ≠ 0 ∧ enc k m = c₀ := fun m hm ↦ by
      have hm_ne : pM m ≠ 0 := (pM.mem_support_iff m).1 hm
      have hj_ne : cipherJointPMF pM pK enc (m, c₀) ≠ 0 := by
        rw [(hasPerfectSecrecy_iff pM pK enc).1 hsec m hm_ne c₀]
        exact mul_ne_zero hm_ne hc₀_ne
      rw [cipherJointPMF_apply, mul_ne_zero_iff] at hj_ne
      have htsum : (∑' k : K, if enc k m = c₀ then pK k else 0) ≠ 0 := hj_ne.2
      by_contra hnone
      push Not at hnone
      apply htsum
      refine tsum_eq_zero_iff.mpr fun k ↦ ?_
      by_cases henc : enc k m = c₀
      · simp only [henc, ↓reduceIte]
        by_contra hk0
        exact hnone k hk0 henc
      · simp [henc]
    let pickKey : M → K := fun m ↦ if hm : m ∈ pM.support then (hex_key m hm).choose else k₀
    refine Set.ncard_le_ncard_of_injOn pickKey (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ hEq ↦ ?_)
      (Set.toFinite _)
    · rw [PMF.mem_support_iff]
      dsimp only [pickKey]
      rw [dite_eq_left hm]
      exact (hex_key m hm).choose_spec.1
    · have hk₁ := (hex_key m₁ hm₁).choose_spec
      have hk₂ := (hex_key m₂ hm₂).choose_spec
      dsimp only [pickKey] at hEq
      rw [dite_eq_left hm₁, dite_eq_left hm₂] at hEq
      have henc_eq : enc (hex_key m₁ hm₁).choose m₁ = enc (hex_key m₁ hm₁).choose m₂ := by
        rw [hk₁.2, hEq, hk₂.2]
      exact hdec _ hk₁.1 hm₁ hm₂ henc_eq

/-- **Shannon's key-space cardinality theorem**: when key and ciphertext alphabets are finite,
if a cipher achieves perfect secrecy and decryption holds (`∀ k, Injective (enc k)`), then
`pM.support.ncard ≤ Fintype.card C` and `pM.support.ncard ≤ Fintype.card K`. -/
theorem card_le_of_hasPerfectSecrecy [Fintype K] [Fintype C]
    (pM : PMF M) (pK : PMF K) (enc : K → M → C)
    (hsec : HasPerfectSecrecy pM pK enc)
    (hdec : ∀ k : K, Function.Injective (enc k)) :
    pM.support.ncard ≤ Fintype.card C ∧ pM.support.ncard ≤ Fintype.card K := by
  have h := card_support_le_of_hasPerfectSecrecy pM pK enc hsec fun k _ ↦ (hdec k).injOn
  exact ⟨h.1.trans (by simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using
      Set.ncard_le_ncard (Set.subset_univ (cipherPMF pM pK enc).support) (Set.toFinite _)),
    h.2.trans (by simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using
      Set.ncard_le_ncard (Set.subset_univ pK.support) (Set.toFinite _))⟩

/-- Full-support specialization of Shannon's key-space cardinality theorem: when every message
`m : M` has positive prior probability, `Fintype.card M ≤ Fintype.card C` and
`Fintype.card M ≤ Fintype.card K`. -/
theorem card_le_card_of_hasPerfectSecrecy [Fintype M] [Fintype K] [Fintype C]
    (pM : PMF M) (pK : PMF K) (enc : K → M → C)
    (hsupp : ∀ m : M, pM m ≠ 0)
    (hsec : HasPerfectSecrecy pM pK enc)
    (hdec : ∀ k : K, Function.Injective (enc k)) :
    Fintype.card M ≤ Fintype.card C ∧ Fintype.card M ≤ Fintype.card K := by
  have h := card_le_of_hasPerfectSecrecy pM pK enc hsec hdec
  have hsupp_eq : pM.support = Set.univ := by
    ext m
    simp [PMF.mem_support_iff, hsupp m]
  simpa [hsupp_eq, Set.ncard_univ, Nat.card_eq_fintype_card] using h

end KeySpaceCardinality

section Witnesses

/-- The Boolean one-time pad `enc k m := xor m k` with uniform key `PMF.uniformFintype Bool`
achieves perfect secrecy for every prior message distribution `pM : PMF Bool`. -/
theorem hasPerfectSecrecy_bool_xor (pM : PMF Bool) :
    HasPerfectSecrecy pM (PMF.uniformFintype Bool) (fun k m ↦ xor m k) := by
  refine hasPerfectSecrecy_of_uniformFintype_bijective pM (fun k m ↦ xor m k) fun m _ ↦ ?_
  refine ⟨fun k₁ k₂ hk ↦ ?_, fun c ↦ ?_⟩
  · cases m <;> cases k₁ <;> cases k₂ <;> simp at hk <;> rfl
  · cases m <;> cases c <;> first | exact ⟨false, rfl⟩ | exact ⟨true, rfl⟩

/-- For any Boolean message distribution `pM` with full support, XOR encryption achieves perfect
secrecy if and only if the key distribution `pK` is uniform on `Bool`. -/
theorem hasPerfectSecrecy_bool_xor_iff_eq_uniformFintype {pM : PMF Bool}
    (hm₀ : pM false ≠ 0) (hm₁ : pM true ≠ 0) (pK : PMF Bool) :
    HasPerfectSecrecy pM pK (fun k m ↦ xor m k) ↔ pK = PMF.uniformFintype Bool := by
  refine ⟨fun hsec ↦ ?_, fun hk ↦ hk ▸ hasPerfectSecrecy_bool_xor pM⟩
  have hmap := (hasPerfectSecrecy_iff_likelihood_const pM pK (fun k m ↦ xor m k)).1 hsec
    false true hm₀ hm₁
  have hfalse : (pK.map fun k ↦ xor false k) false = pK false := by
    classical
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    simp
  have htrue : (pK.map fun k ↦ xor true k) false = pK true := by
    classical
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    simp
  have hp_eq : pK false = pK true := by
    rw [← hfalse, ← htrue, hmap]
  have hsum : pK false + pK true = 1 := by
    simpa [tsum_fintype, Fintype.sum_bool, add_comm] using pK.tsum_coe
  have h2 : (2 : ℝ≥0∞) * pK false = 1 := by
    rw [two_mul]
    nth_rw 2 [hp_eq]
    exact hsum
  have hval : pK false = (2 : ℝ≥0∞)⁻¹ := by
    have := congrArg ((2 : ℝ≥0∞)⁻¹ * ·) h2
    rwa [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero (by simp), one_mul, mul_one] at this
  ext b
  cases b <;> simp [PMF.uniformFintype_apply, ← hp_eq, hval]

/-- Non-vacuity witness: there exists a decryptable Boolean cipher (`enc k m := xor m k`) that
achieves perfect secrecy with a uniform key for every plaintext distribution `pM : PMF Bool`. -/
theorem exists_bool_xor_hasPerfectSecrecy :
    ∃ enc : Bool → Bool → Bool,
      (∀ k, Function.Bijective (enc k)) ∧
      ∀ pM : PMF Bool, HasPerfectSecrecy pM (PMF.uniformFintype Bool) enc := by
  refine ⟨fun k m ↦ xor m k, fun k ↦ ⟨fun m₁ m₂ hm ↦ ?_, fun c ↦ ?_⟩, hasPerfectSecrecy_bool_xor⟩
  · cases k <;> cases m₁ <;> cases m₂ <;> simp at hm <;> rfl
  · cases k <;> cases c <;> first | exact ⟨false, rfl⟩ | exact ⟨true, rfl⟩

/-- Sharpness of Shannon's key-space bound: no decryptable encryption with key space `Unit` can
achieve perfect secrecy on the uniform Boolean message distribution. -/
theorem not_hasPerfectSecrecy_unit_key (pK : PMF Unit) (enc : Unit → Bool → Bool)
    (hdec : ∀ k : Unit, Function.Injective (enc k)) :
    ¬ HasPerfectSecrecy (PMF.uniformFintype Bool) pK enc := by
  intro hsec
  have hcard := (card_le_card_of_hasPerfectSecrecy (PMF.uniformFintype Bool) pK enc
    (fun m ↦ by simp [PMF.uniformFintype_apply]) hsec hdec).2
  simp at hcard

/-- Sharpness witnesses for `HasPerfectSecrecy` on `Bool`: both a non-uniform key with bijective
encryption (`PMF.pure false` with `xor`) and a uniform key with non-bijective key dependence
(`enc k m := m`) fail perfect secrecy on the uniform Boolean message distribution. -/
theorem exists_bool_not_hasPerfectSecrecy :
    (∃ (pK : PMF Bool) (enc : Bool → Bool → Bool),
      (∀ k, Function.Injective (enc k)) ∧
      ¬ HasPerfectSecrecy (PMF.uniformFintype Bool) pK enc) ∧
    (∃ enc : Bool → Bool → Bool,
      (∀ k, Function.Injective (enc k)) ∧
      ¬ HasPerfectSecrecy (PMF.uniformFintype Bool) (PMF.uniformFintype Bool) enc) := by
  refine ⟨⟨PMF.pure false, fun k m ↦ xor m k, fun k m₁ m₂ hm ↦ ?_, fun hsec ↦ ?_⟩,
    ⟨fun _ m ↦ m, fun _ m₁ m₂ hm ↦ hm, fun hsec ↦ ?_⟩⟩
  · cases k <;> cases m₁ <;> cases m₂ <;> simp at hm <;> rfl
  · have hu : PMF.pure false = PMF.uniformFintype Bool :=
      (hasPerfectSecrecy_bool_xor_iff_eq_uniformFintype
        (by simp [PMF.uniformFintype_apply]) (by simp [PMF.uniformFintype_apply])
        (PMF.pure false)).1 hsec
    have hval := congrArg (fun p : PMF Bool ↦ (p false).toReal) hu
    norm_num [PMF.pure_apply, PMF.uniformFintype_apply] at hval
  · have hmap := (hasPerfectSecrecy_iff_likelihood_const (PMF.uniformFintype Bool)
      (PMF.uniformFintype Bool) (fun _ m ↦ m)).1 hsec false true
      (by simp [PMF.uniformFintype_apply]) (by simp [PMF.uniformFintype_apply])
    have hval := congrArg (fun p : PMF Bool ↦ p false) hmap
    simp at hval

end Witnesses

end InformationTheory

end
