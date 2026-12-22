module

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.InformationTheory.Coding.PlotkinGriesmer
import PaperLib.InformationTheory.Entropy.Polymatroid
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Code Rate, Constrained Maximum Entropy, and Prefix-Collision Rate Bounds

Base-$q$ block-code rates and asymptotic `limsup` bounds, coordinate-tuple subadditivity and
single-exception partition grouping for discrete Shannon entropy, constrained maximum discrete
Shannon entropy under a lower bound on one symbol's mass, and the Della Fiore–Dalai prefix-suffix
collision entropy engine for bounding asymptotic rates of $q$-ary block codes.

## Main declarations
- `PaperLib.PMF.uniformOfFinset`, `PaperLib.InformationTheory.codeRate`,
  `PaperLib.InformationTheory.setCodeRate`,
  `PaperLib.InformationTheory.limsup_codeRate_le_of_eventually`,
  `PaperLib.InformationTheory.limsup_setCodeRate_le_of_eventually`,
  `PaperLib.InformationTheory.pmfShannonEntropyReal_pi_le_sum`,
  `PaperLib.InformationTheory.pmfShannonEntropyReal_grouping_of_injOn_compl`,
  `PaperLib.InformationTheory.pmfShannonEntropyReal_uniformOfFinset`,
  `PaperLib.InformationTheory.log_card_eq_pmfShannonEntropyReal_map_add_mul_log_card`,
  `PaperLib.InformationTheory.constrainedMaxEntropy`,
  `PaperLib.InformationTheory.pmfShannonEntropyReal_le_constrainedMaxEntropy`,
  `PaperLib.InformationTheory.exists_pmf_eq_constrainedMaxEntropy`,
  `PaperLib.InformationTheory.constrainedMaxEntropy_inv_natCast`,
  `PaperLib.InformationTheory.prefixRestrict`,
  `PaperLib.InformationTheory.suffixRestrict`, `PaperLib.InformationTheory.prefixBucket`,
  `PaperLib.InformationTheory.samePrefixPairs`,
  `PaperLib.InformationTheory.log_card_samePrefixPairs_le`,
  `PaperLib.InformationTheory.logb_card_le_of_samePrefix_injOn`,
  `PaperLib.InformationTheory.eventually_codeRate_le_of_samePrefix_injOn`,
  `PaperLib.InformationTheory.limsup_codeRate_le_of_samePrefix_injOn`.

## References

* Stefano Della Fiore, Marco Dalai, *A note on $\overline{2}$-separable codes and $B_2$ codes*,
  arXiv:2106.13196 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter MeasureTheory ProbabilityTheory Set

namespace PaperLib.PMF
section UniformOfFinset
variable {X : Type*}

/-- Uniform probability mass function on a nonempty `S : Finset X` with mass `(|S|)⁻¹` on `S`. -/
def uniformOfFinset (S : Finset X) (hS : S.Nonempty) : _root_.PMF X :=
  _root_.PMF.ofFinset ((S : Set X).indicator fun _ ↦ (S.card : ℝ≥0∞)⁻¹) S
    (by
      rw [Finset.sum_congr rfl fun x hx ↦ Set.indicator_of_mem (Finset.mem_coe.mpr hx) _,
        Finset.sum_const, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hS.card_ne_zero) (ENNReal.natCast_ne_top _)])
    (fun x hx ↦ Set.indicator_of_notMem (Finset.mem_coe.not.mpr hx) _)

/-- Definitional unfolding of `PaperLib.PMF.uniformOfFinset`. -/
lemma uniformOfFinset_def (S : Finset X) (hS : S.Nonempty) :
    uniformOfFinset S hS =
      _root_.PMF.ofFinset ((S : Set X).indicator fun _ ↦ (S.card : ℝ≥0∞)⁻¹) S
        (by
          rw [Finset.sum_congr rfl fun x hx ↦ Set.indicator_of_mem (Finset.mem_coe.mpr hx) _,
            Finset.sum_const, nsmul_eq_mul,
            ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hS.card_ne_zero)
              (ENNReal.natCast_ne_top _)])
        (fun x hx ↦ Set.indicator_of_notMem (Finset.mem_coe.not.mpr hx) _) := by rfl

/-- Pointwise evaluation of `PaperLib.PMF.uniformOfFinset S hS` at `x : X`. -/
@[simp, grind =] lemma apply_uniformOfFinset {S : Finset X} (hS : S.Nonempty) (x : X) :
    uniformOfFinset S hS x = (S : Set X).indicator (fun _ ↦ (S.card : ℝ≥0∞)⁻¹) x := by rfl

/-- The support of `PaperLib.PMF.uniformOfFinset S hS` is `(S : Set X)`. -/
@[simp] lemma uniformOfFinset_support {S : Finset X} (hS : S.Nonempty) :
    (uniformOfFinset S hS).support = (S : Set X) := by
  ext x; by_cases hx : x ∈ S <;> simp [hx, ENNReal.natCast_ne_top]

end UniformOfFinset
end PaperLib.PMF

namespace PaperLib.InformationTheory

open _root_.InformationTheory

/-! ### Base-$q$ block-code rate and asymptotic `limsup` API -/

section CodeRate

/-- Base-$q$ rate $(\log_q |C|) / n$ of a finite block code `C : Finset (Fin n → Fin q)`. -/
def codeRate (q : ℕ) {n : ℕ} (C : Finset (Fin n → Fin q)) : ℝ := Real.logb q C.card / n

/-- Definitional unfolding of `codeRate`. -/
lemma codeRate_def (q : ℕ) {n : ℕ} (C : Finset (Fin n → Fin q)) :
    codeRate q C = Real.logb q C.card / n := by rfl

/-- Base-$q$ rate $(\log_q |C|) / n$ of a block code `C : Set (Fin n → Fin q)`. -/
def setCodeRate (q : ℕ) {n : ℕ} (C : Set (Fin n → Fin q)) : ℝ := Real.logb q C.ncard / n

/-- Definitional unfolding of `setCodeRate`. -/
lemma setCodeRate_def (q : ℕ) {n : ℕ} (C : Set (Fin n → Fin q)) :
    setCodeRate q C = Real.logb q C.ncard / n := by rfl

/-- Coercing a finite code `C : Finset (Fin n → Fin q)` to `Set` preserves the base-$q$ rate. -/
@[simp, grind =] theorem setCodeRate_coe (q : ℕ) {n : ℕ} (C : Finset (Fin n → Fin q)) :
    setCodeRate q (C : Set (Fin n → Fin q)) = codeRate q C := by
  rw [setCodeRate_def, codeRate_def, Set.ncard_coe_finset]

/-- The empty `Finset` code has rate `0`. -/
@[simp, grind =] theorem codeRate_empty (q n : ℕ) :
    codeRate q (∅ : Finset (Fin n → Fin q)) = 0 := by simp [codeRate_def]

/-- The empty `Set` code has rate `0`. -/
@[simp, grind =] theorem setCodeRate_empty (q n : ℕ) :
    setCodeRate q (∅ : Set (Fin n → Fin q)) = 0 := by simp [setCodeRate_def]

/-- Any `Finset` code of block length `0` has rate `0`. -/
@[simp, grind =] theorem codeRate_zero_len (q : ℕ) (C : Finset (Fin 0 → Fin q)) :
    codeRate q C = 0 := by simp [codeRate_def]

/-- Any `Set` code of block length `0` has rate `0`. -/
@[simp, grind =] theorem setCodeRate_zero_len (q : ℕ) (C : Set (Fin 0 → Fin q)) :
    setCodeRate q C = 0 := by simp [setCodeRate_def]

/-- For alphabet size `1 ≤ q`, the base-$q$ rate of any `Finset` code is nonnegative. -/
theorem codeRate_nonneg {q n : ℕ} (hq : 1 ≤ q) (C : Finset (Fin n → Fin q)) :
    0 ≤ codeRate q C := by
  rw [codeRate_def]
  rcases eq_or_lt_of_le hq with rfl | hq2; · simp
  rcases C.eq_empty_or_nonempty with rfl | hC; · simp
  exact div_nonneg (Real.logb_nonneg (by exact_mod_cast hq2) (by exact_mod_cast hC.card_pos))
    (Nat.cast_nonneg n)

/-- For alphabet size `2 ≤ q`, the base-$q$ rate of any `Finset` code is at most `1`. -/
theorem codeRate_le_one {q n : ℕ} (hq : 2 ≤ q) (C : Finset (Fin n → Fin q)) :
    codeRate q C ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  rcases C.eq_empty_or_nonempty with rfl | hC; · simp
  rw [codeRate_def, div_le_one (Nat.cast_pos.mpr hn)]
  have hcard : C.card ≤ q ^ n := (Finset.card_le_univ C).trans_eq (by simp)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hlog := Real.logb_le_logb_of_le hq1 (Nat.cast_pos.mpr hC.card_pos)
    (show (C.card : ℝ) ≤ (q : ℝ) ^ n by exact_mod_cast hcard)
  rwa [Real.logb_pow, Real.logb_self_eq_one hq1, mul_one] at hlog

/-- For alphabet size `1 ≤ q`, the base-$q$ rate of any `Set` code is nonnegative. -/
theorem setCodeRate_nonneg {q n : ℕ} (hq : 1 ≤ q) (C : Set (Fin n → Fin q)) :
    0 ≤ setCodeRate q C := by
  rw [← C.toFinite.coe_toFinset, setCodeRate_coe]; exact codeRate_nonneg hq _

/-- For alphabet size `2 ≤ q`, the base-$q$ rate of any `Set` code is at most `1`. -/
theorem setCodeRate_le_one {q n : ℕ} (hq : 2 ≤ q) (C : Set (Fin n → Fin q)) :
    setCodeRate q C ≤ 1 := by
  rw [← C.toFinite.coe_toFinset, setCodeRate_coe]; exact codeRate_le_one hq _

/-- Any `Finset` code family over an alphabet of size `2 ≤ q` has rate bounded above. -/
theorem isBoundedUnder_codeRate {q : ℕ} (hq : 2 ≤ q) (C : ∀ n : ℕ, Finset (Fin n → Fin q)) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ codeRate q (C n)) :=
  Filter.isBoundedUnder_of ⟨1, fun n ↦ codeRate_le_one hq (C n)⟩

/-- Any `Finset` code family over an alphabet of size `2 ≤ q` has rate cobounded above. -/
theorem isCoboundedUnder_codeRate {q : ℕ} (hq : 2 ≤ q) (C : ∀ n : ℕ, Finset (Fin n → Fin q)) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun n ↦ codeRate q (C n)) :=
  (Filter.isBoundedUnder_of ⟨0, fun n ↦ codeRate_nonneg (by omega) (C n)⟩).isCobounded_flip

/-- Any `Set` code family over an alphabet of size `2 ≤ q` has rate bounded above. -/
theorem isBoundedUnder_setCodeRate {q : ℕ} (hq : 2 ≤ q) (C : ∀ n : ℕ, Set (Fin n → Fin q)) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ setCodeRate q (C n)) :=
  Filter.isBoundedUnder_of ⟨1, fun n ↦ setCodeRate_le_one hq (C n)⟩

/-- Any `Set` code family over an alphabet of size `2 ≤ q` has rate cobounded above. -/
theorem isCoboundedUnder_setCodeRate {q : ℕ} (hq : 2 ≤ q) (C : ∀ n : ℕ, Set (Fin n → Fin q)) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun n ↦ setCodeRate q (C n)) :=
  (Filter.isBoundedUnder_of ⟨0, fun n ↦ setCodeRate_nonneg (by omega) (C n)⟩).isCobounded_flip

/-- Eventual `R + ε` upper bounds for all `ε > 0` imply `limsup (codeRate q (C n)) ≤ R`. -/
theorem limsup_codeRate_le_of_eventually {q : ℕ} (hq : 2 ≤ q)
    {C : ∀ n : ℕ, Finset (Fin n → Fin q)} {R : ℝ}
    (h : ∀ ε > 0, ∀ᶠ n in Filter.atTop, codeRate q (C n) ≤ R + ε) :
    Filter.limsup (fun n ↦ codeRate q (C n)) Filter.atTop ≤ R :=
  le_of_forall_pos_le_add fun ε hε ↦
    Filter.limsup_le_of_le (isCoboundedUnder_codeRate hq C) (h ε hε)

/-- Eventual `R + ε` upper bounds for all `ε > 0` imply `limsup (setCodeRate q (C n)) ≤ R`. -/
theorem limsup_setCodeRate_le_of_eventually {q : ℕ} (hq : 2 ≤ q)
    {C : ∀ n : ℕ, Set (Fin n → Fin q)} {R : ℝ}
    (h : ∀ ε > 0, ∀ᶠ n in Filter.atTop, setCodeRate q (C n) ≤ R + ε) :
    Filter.limsup (fun n ↦ setCodeRate q (C n)) Filter.atTop ≤ R :=
  le_of_forall_pos_le_add fun ε hε ↦
    Filter.limsup_le_of_le (isCoboundedUnder_setCodeRate hq C) (h ε hε)

end CodeRate

/-! ### Coordinate tuple subadditivity and single-exception grouping -/

section SubadditivityAndGrouping

/-- **Coordinate tuple subadditivity of discrete Shannon entropy**: the joint entropy of a `PMF`
on a finite product `∀ i : ι, X i` is at most the sum of its marginal coordinate entropies. -/
theorem pmfShannonEntropyReal_pi_le_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Fintype (X i)] (p : PMF (∀ i : ι, X i)) :
    pmfShannonEntropyReal p ≤ ∑ i : ι, pmfShannonEntropyReal (p.map fun z ↦ z i) := by
  let _ : ∀ i, MeasurableSpace (X i) := fun _ ↦ ⊤
  have _ : ∀ i, MeasurableSingletonClass (X i) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  have hcov : ∀ i : ι, 1 ≤ (Finset.univ.filter fun a : ι ↦ i ∈ ({a} : Finset ι)).card := fun i ↦ by
    rw [show (Finset.univ.filter fun a : ι ↦ i ∈ ({a} : Finset ι)) = {i} by ext a; simp [eq_comm]]
    simp
  have hsh := natCast_mul_shannonEntropyReal_le_sum_subsetEntropyReal p.toMeasure
    Finset.univ (fun i : ι ↦ ({i} : Finset ι)) hcov
  rw [Nat.cast_one, one_mul, shannonEntropyReal_toMeasure] at hsh
  refine hsh.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [subsetEntropyReal_eq_shannonEntropyReal]
  let e : (∀ j : ↥({i} : Finset ι), X j) ≃ᵐ X i :=
    ⟨⟨fun f ↦ f ⟨i, Finset.mem_singleton_self i⟩, fun x j ↦
        (Finset.mem_singleton.mp j.property).symm ▸ x,
      fun f ↦ by ext ⟨j, hj⟩; cases Finset.mem_singleton.mp hj; rfl, fun _ ↦ rfl⟩,
      Measurable.of_discrete, Measurable.of_discrete⟩
  have hmap : (p.toMeasure.map ({i} : Finset ι).restrict).map e =
      (p.map fun z ↦ z i).toMeasure := by
    rw [Measure.map_map e.measurable Measurable.of_discrete,
      ← _root_.PMF.toMeasure_map _ p Measurable.of_discrete]; rfl
  rw [← shannonEntropyReal_map_equiv e (p.toMeasure.map ({i} : Finset ι).restrict), hmap,
    shannonEntropyReal_toMeasure]

/-- **Single-exception partition grouping**: if `g : X → Y` is injective on
`p.support ∩ {x | g x ≠ z₀}`, then all conditional fiber entropies away from `z₀` vanish. -/
theorem pmfShannonEntropyReal_grouping_of_injOn_compl {X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF X) (g : X → Y) (z₀ : Y) (hg : Set.InjOn g (p.support ∩ {x | g x ≠ z₀})) :
    pmfShannonEntropyReal p =
      pmfShannonEntropyReal (p.map g) +
        if hz : p.map g z₀ ≠ 0 then
          (p.map g z₀).toReal * pmfShannonEntropyReal (p.fiberCond g z₀ hz)
        else 0 := by
  classical
  rw [pmfShannonEntropyReal_grouping p g]; congr 1
  refine Finset.sum_eq_single z₀ (fun y _ hyz ↦ ?_) (fun hz₀ ↦ False.elim (hz₀ (Finset.mem_univ _)))
  split_ifs with hy
  · obtain ⟨x₁, hx₁, hgx₁⟩ :=
      (_root_.PMF.mem_support_map_iff g p y).1 (((p.map g).mem_support_iff y).2 hy)
    have hsupp : (p.fiberCond g y hy).support = {x₁} := by
      ext x
      rw [_root_.PMF.support_fiberCond, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_singleton_iff]
      refine ⟨fun ⟨hgx, hx⟩ ↦ hg ⟨hx, ?_⟩ ⟨hx₁, ?_⟩ (hgx.trans hgx₁.symm),
        fun h ↦ h ▸ ⟨hgx₁, hx₁⟩⟩ <;> [ (rw [Set.mem_ofPred_eq, hgx]; exact hyz);
        (rw [Set.mem_ofPred_eq, hgx₁]; exact hyz) ]
    have h1 : p.fiberCond g y hy x₁ = 1 := ((p.fiberCond g y hy).apply_eq_one_iff x₁).2 hsupp
    have hpure : p.fiberCond g y hy = _root_.PMF.pure x₁ := by
      ext x; by_cases hxx₁ : x = x₁
      · subst hxx₁; simp [h1]
      · simp [((p.fiberCond g y hy).apply_eq_zero_iff x).2 (by simp [hsupp, hxx₁]),
          _root_.PMF.pure_apply, hxx₁]
    rw [hpure, pmfShannonEntropyReal_pure, mul_zero]
  · rfl

/-- Real-valued discrete Shannon entropy of `PaperLib.PMF.uniformOfFinset S hS` equals
`Real.log S.card`. -/
@[simp, grind =] theorem pmfShannonEntropyReal_uniformOfFinset {X : Type*} [Fintype X]
    {S : Finset X} (hS : S.Nonempty) :
    pmfShannonEntropyReal (PaperLib.PMF.uniformOfFinset S hS) = Real.log S.card := by
  classical
  rw [pmfShannonEntropyReal_def]
  have hterm : ∀ x : X, Real.negMulLog (PaperLib.PMF.uniformOfFinset S hS x).toReal =
      if x ∈ S then Real.negMulLog (S.card : ℝ)⁻¹ else 0 := fun x ↦ by
    by_cases hx : x ∈ S <;> simp [hx]
  simp_rw [hterm]; rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul]
  simp only [Real.negMulLog_def]; rw [Real.log_inv]
  field_simp [(Nat.cast_pos.mpr hS.card_pos).ne']

private lemma map_uniformOfFinset_apply {X Y : Type*} [DecidableEq Y] {S : Finset X}
    (hS : S.Nonempty) (g : X → Y) (z₀ : Y) :
    (PaperLib.PMF.uniformOfFinset S hS).map g z₀ =
      ((S.filter fun x ↦ g x = z₀).card : ℝ≥0∞) * (S.card : ℝ≥0∞)⁻¹ := by
  rw [_root_.PMF.map_apply, tsum_eq_sum (s := S) fun x hx ↦ by simp [hx]]
  trans (∑ x ∈ S, if g x = z₀ then (S.card : ℝ≥0∞)⁻¹ else 0)
  · exact Finset.sum_congr rfl fun x hx ↦ by
      by_cases hgx : g x = z₀ <;> [simp [hgx, hx]; simp [hgx, Ne.symm hgx]]
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- Pushforward mass at `z₀` of `PaperLib.PMF.uniformOfFinset S hS` along `g : X → Y` equals
`(S.filter (fun x ↦ g x = z₀)).card / S.card`. -/
theorem toReal_map_uniformOfFinset {X Y : Type*} [DecidableEq Y] {S : Finset X}
    (hS : S.Nonempty) (g : X → Y) (z₀ : Y) :
    ((PaperLib.PMF.uniformOfFinset S hS).map g z₀).toReal =
      ((S.filter fun x ↦ g x = z₀).card : ℝ) / S.card := by
  rw [map_uniformOfFinset_apply hS g z₀, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv]

/-- Conditioning `PaperLib.PMF.uniformOfFinset S hS` on a nonempty fiber
`S.filter (fun x ↦ g x = z₀)` yields the uniform `PMF` on that fiber. -/
theorem fiberCond_uniformOfFinset {X Y : Type*} [DecidableEq Y] {S : Finset X}
    (hS : S.Nonempty) (g : X → Y) (z₀ : Y)
    (hz : (PaperLib.PMF.uniformOfFinset S hS).map g z₀ ≠ 0)
    (hS₀ : (S.filter fun x ↦ g x = z₀).Nonempty) :
    (PaperLib.PMF.uniformOfFinset S hS).fiberCond g z₀ hz =
      PaperLib.PMF.uniformOfFinset (S.filter fun x ↦ g x = z₀) hS₀ := by
  ext x; rw [_root_.PMF.fiberCond_apply, map_uniformOfFinset_apply hS g z₀]
  by_cases hxS : x ∈ S
  · by_cases hgx : g x = z₀
    · have hxS₀ : x ∈ S.filter (fun x ↦ g x = z₀) := Finset.mem_filter.mpr ⟨hxS, hgx⟩
      have hcardS_ne : (S.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
      have hcardS_top : (S.card : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
      simp only [Set.mem_preimage, Set.mem_singleton_iff, hgx, Set.indicator_of_mem,
        PaperLib.PMF.apply_uniformOfFinset, Finset.mem_coe, hxS, hxS₀]
      rw [ENNReal.mul_inv (Or.inr (ENNReal.inv_ne_top.mpr hcardS_ne))
          (Or.inr (ENNReal.inv_ne_zero.mpr hcardS_top)),
        inv_inv, mul_comm ((S.filter fun x ↦ g x = z₀).card : ℝ≥0∞)⁻¹, ← mul_assoc,
        ENNReal.inv_mul_cancel hcardS_ne hcardS_top, one_mul]
    · simp [Set.mem_preimage, Set.mem_singleton_iff, hgx]
  · simp [hxS]

/-- **Uniform-PMF single-exception grouping identity**: when `g : X → Y` is injective on
`{x ∈ S | g x ≠ z₀}` for a nonempty `S : Finset X`, `Real.log S.card` decomposes as the entropy
of `(PaperLib.PMF.uniformOfFinset S hS).map g` plus `(|S₀| / |S|) * Real.log |S₀|`. -/
theorem log_card_eq_pmfShannonEntropyReal_map_add_mul_log_card {X Y : Type*} [Finite X]
    [Fintype Y] [DecidableEq Y] {S : Finset X} (hS : S.Nonempty) (g : X → Y) (z₀ : Y)
    (hg : Set.InjOn g {x ∈ (S : Set X) | g x ≠ z₀}) :
    Real.log S.card =
      pmfShannonEntropyReal ((PaperLib.PMF.uniformOfFinset S hS).map g) +
        (((S.filter fun x ↦ g x = z₀).card : ℝ) / S.card) *
          Real.log (S.filter fun x ↦ g x = z₀).card := by
  let _ : Fintype X := Fintype.ofFinite X
  set p := PaperLib.PMF.uniformOfFinset S hS
  set S₀ := S.filter fun x ↦ g x = z₀
  have hg' : Set.InjOn g (p.support ∩ {x | g x ≠ z₀}) := by
    rw [PaperLib.PMF.uniformOfFinset_support]; exact hg
  have hgrp := pmfShannonEntropyReal_grouping_of_injOn_compl p g z₀ hg'
  rw [pmfShannonEntropyReal_uniformOfFinset hS] at hgrp; rw [hgrp]; congr 1
  rcases S₀.eq_empty_or_nonempty with hS₀_emp | hS₀
  · have hmap0 : p.map g z₀ = 0 := by
      rw [map_uniformOfFinset_apply hS g z₀,
        show (S.filter fun x ↦ g x = z₀) = S₀ from rfl, hS₀_emp]; simp
    simp [hmap0, hS₀_emp]
  · have hz : p.map g z₀ ≠ 0 := by
      rw [map_uniformOfFinset_apply hS g z₀]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hS₀.card_ne_zero)
        (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
    rw [dite_eq_left hz, toReal_map_uniformOfFinset hS g z₀,
      fiberCond_uniformOfFinset hS g z₀ hz hS₀, pmfShannonEntropyReal_uniformOfFinset hS₀]

end SubadditivityAndGrouping

/-! ### Constrained maximum discrete Shannon entropy -/

section ConstrainedMaxEntropy

/-- Maximum real-valued discrete Shannon entropy over a `d`-symbol alphabet subject to one
distinguished symbol having probability mass at least `α₀` (when `d⁻¹ ≤ α₀ ≤ 1`). -/
def constrainedMaxEntropy (d : ℕ) (α₀ : ℝ) : ℝ :=
  Real.negMulLog α₀ + Real.negMulLog (1 - α₀) + (1 - α₀) * Real.log ((d : ℝ) - 1)

/-- Definitional unfolding of `constrainedMaxEntropy`. -/
lemma constrainedMaxEntropy_def (d : ℕ) (α₀ : ℝ) :
    constrainedMaxEntropy d α₀ =
      Real.negMulLog α₀ + Real.negMulLog (1 - α₀) + (1 - α₀) * Real.log ((d : ℝ) - 1) := by rfl

/-- At `α₀ = 1`, `constrainedMaxEntropy d 1 = 0`. -/
@[simp, grind =] theorem constrainedMaxEntropy_one (d : ℕ) : constrainedMaxEntropy d 1 = 0 := by
  simp [constrainedMaxEntropy_def]

private lemma sum_ite_constrained_eq_one {D : Type*} [Fintype D] [DecidableEq D]
    (hd : 2 ≤ Fintype.card D) (z₀ : D) (α₀ : ℝ) :
    (∑ z : D, if z = z₀ then α₀ else (1 - α₀) / ((Fintype.card D : ℝ) - 1)) = 1 := by
  have hd1_ne : (Fintype.card D : ℝ) - 1 ≠ 0 := by
    linarith [show (2 : ℝ) ≤ Fintype.card D by exact_mod_cast hd]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z₀)]; simp only [↓reduceIte]
  have hcongr : (∑ z ∈ Finset.univ.erase z₀,
      if z = z₀ then α₀ else (1 - α₀) / ((Fintype.card D : ℝ) - 1)) =
      ∑ _z ∈ Finset.univ.erase z₀, (1 - α₀) / ((Fintype.card D : ℝ) - 1) :=
    Finset.sum_congr rfl fun z hz ↦ by simp [Finset.ne_of_mem_erase hz]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ z₀),
    Finset.card_univ, Nat.cast_sub (by omega), Nat.cast_one, mul_div_cancel₀ _ hd1_ne]; ring

/-- **Constrained maximum discrete Shannon entropy**: on a finite alphabet `D` with
`2 ≤ Fintype.card D`, for `(Fintype.card D : ℝ)⁻¹ ≤ α₀ ≤ 1` and `α₀ ≤ (p z₀).toReal`,
`pmfShannonEntropyReal p ≤ constrainedMaxEntropy (Fintype.card D) α₀`. -/
theorem pmfShannonEntropyReal_le_constrainedMaxEntropy {D : Type*} [Fintype D]
    (hd : 2 ≤ Fintype.card D) (z₀ : D) {α₀ : ℝ}
    (hα_low : (Fintype.card D : ℝ)⁻¹ ≤ α₀) (hα_hi : α₀ ≤ 1)
    (p : PMF D) (hp : α₀ ≤ (p z₀).toReal) :
    pmfShannonEntropyReal p ≤ constrainedMaxEntropy (Fintype.card D) α₀ := by
  classical
  set d := Fintype.card D
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd]
  have hα_pos : 0 < α₀ := lt_of_lt_of_le (inv_pos.mpr hd_pos) hα_low
  rcases eq_or_lt_of_le hα_hi with rfl | hα_lt
  · have hpz1 : (p z₀).toReal = 1 :=
      le_antisymm (ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one z₀)) hp
    have hsum := p.sum_toReal_eq_one
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z₀), hpz1] at hsum
    have hz0 : ∀ z ∈ Finset.univ.erase z₀, (p z).toReal = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).mp (by linarith)
    rw [pmfShannonEntropyReal_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ z₀), hpz1,
      Real.negMulLog_one, zero_add, Finset.sum_eq_zero fun z hz ↦ by simp [hz0 z hz],
      constrainedMaxEntropy_one]
  · have h1α_pos : 0 < 1 - α₀ := sub_pos.mpr hα_lt
    let q : D → ℝ := fun z ↦ if z = z₀ then α₀ else (1 - α₀) / ((d : ℝ) - 1)
    have hq_pos : ∀ z : D, 0 < q z := fun z ↦ by
      dsimp only [q]; split_ifs <;> [exact hα_pos; exact div_pos h1α_pos hd1_pos]
    have hkl := discreteKLDiv_nonneg (p := fun z ↦ (p z).toReal) (q := q)
      (fun _ ↦ ENNReal.toReal_nonneg) (fun z ↦ (hq_pos z).le) p.sum_toReal_eq_one
      (sum_ite_constrained_eq_one hd z₀ α₀) (fun z hqz ↦ False.elim ((hq_pos z).ne' hqz))
    rw [discreteKLDiv_eq_sum] at hkl
    have hkl_exp : (∑ z : D, (p z).toReal * Real.log ((p z).toReal / q z)) =
        -pmfShannonEntropyReal p - ∑ z : D, (p z).toReal * Real.log (q z) := by
      rw [pmfShannonEntropyReal_def, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := p z)) with hp0 | hp_pos <;>
        [simp [← hp0]; (rw [Real.log_div hp_pos.ne' (hq_pos z).ne', Real.negMulLog_def]; ring)]
    have hcross : -∑ z : D, (p z).toReal * Real.log (q z) =
        -(p z₀).toReal * Real.log α₀ -
          (1 - (p z₀).toReal) * Real.log ((1 - α₀) / ((d : ℝ) - 1)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z₀)]
      have hcongr : ∑ z ∈ Finset.univ.erase z₀, (p z).toReal * Real.log (q z) =
          (∑ z ∈ Finset.univ.erase z₀, (p z).toReal) * Real.log ((1 - α₀) / ((d : ℝ) - 1)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun z hz ↦ by simp [q, Finset.ne_of_mem_erase hz]
      have hp_erase : ∑ z ∈ Finset.univ.erase z₀, (p z).toReal = 1 - (p z₀).toReal := by
        have hs := p.sum_toReal_eq_one; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z₀)] at hs
        linarith
      rw [show q z₀ = α₀ by simp [q], hcongr, hp_erase]; ring
    have hcme : constrainedMaxEntropy d α₀ =
        -α₀ * Real.log α₀ - (1 - α₀) * Real.log ((1 - α₀) / ((d : ℝ) - 1)) := by
      rw [constrainedMaxEntropy_def]; simp only [Real.negMulLog_def]
      rw [Real.log_div h1α_pos.ne' hd1_pos.ne']; ring
    have hdiv_le : (1 - α₀) / ((d : ℝ) - 1) ≤ α₀ :=
      (div_le_iff₀ hd1_pos).mpr (by linarith [(inv_le_iff_one_le_mul₀' hd_pos).mp hα_low])
    linarith [mul_nonneg (sub_nonneg.mpr hp)
      (sub_nonneg.mpr (Real.log_le_log (div_pos h1α_pos hd1_pos) hdiv_le))]

/-- Attainment of `constrainedMaxEntropy` for `2 ≤ Fintype.card D` and `0 ≤ α₀ ≤ 1`. -/
theorem exists_pmf_eq_constrainedMaxEntropy {D : Type*} [Fintype D]
    (hd : 2 ≤ Fintype.card D) (z₀ : D) {α₀ : ℝ} (hα_low : 0 ≤ α₀) (hα_hi : α₀ ≤ 1) :
    ∃ p : PMF D,
      (p z₀).toReal = α₀ ∧ pmfShannonEntropyReal p = constrainedMaxEntropy (Fintype.card D) α₀ := by
  classical
  set d := Fintype.card D
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd]
  let q : D → ℝ := fun z ↦ if z = z₀ then α₀ else (1 - α₀) / ((d : ℝ) - 1)
  have hq_nn : ∀ z : D, 0 ≤ q z := fun z ↦ by
    dsimp only [q]; split_ifs <;> [exact hα_low; exact div_nonneg (sub_nonneg.mpr hα_hi) hd1_pos.le]
  have hq_sum : ∑ z : D, ENNReal.ofReal (q z) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ hq_nn z, sum_ite_constrained_eq_one hd z₀ α₀,
      ENNReal.ofReal_one]
  let p : PMF D := _root_.PMF.ofFintype (fun z ↦ ENNReal.ofReal (q z)) hq_sum
  have hp_toReal : ∀ z : D, (p z).toReal = q z := fun z ↦ by
    simp [p, ENNReal.toReal_ofReal (hq_nn z)]
  refine ⟨p, by rw [hp_toReal]; simp [q], ?_⟩
  rw [pmfShannonEntropyReal_def]; simp_rw [hp_toReal]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z₀)]
  have hcongr : ∑ z ∈ Finset.univ.erase z₀, Real.negMulLog (q z) =
      ∑ _z ∈ Finset.univ.erase z₀, Real.negMulLog ((1 - α₀) / ((d : ℝ) - 1)) :=
    Finset.sum_congr rfl fun z hz ↦ by simp [q, Finset.ne_of_mem_erase hz]
  rw [show q z₀ = α₀ by simp [q], hcongr, Finset.sum_const, nsmul_eq_mul,
    Finset.card_erase_of_mem (Finset.mem_univ z₀), Finset.card_univ,
    Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, constrainedMaxEntropy_def]
  rcases eq_or_lt_of_le (sub_nonneg.mpr hα_hi) with h1α0 | h1α_pos
  · simp [show 1 - α₀ = 0 from h1α0.symm]
  · simp only [Real.negMulLog_def]
    rw [Real.log_div h1α_pos.ne' hd1_pos.ne']; field_simp [hd1_pos.ne']; ring

/-- Closed-form specialization of `constrainedMaxEntropy d (1 / q)` in base `q` for `2 ≤ q ≤ d`. -/
theorem constrainedMaxEntropy_inv_natCast {q d : ℕ} (hq : 2 ≤ q) (hd : q ≤ d) :
    constrainedMaxEntropy d (1 / (q : ℝ)) =
      ((1 + ((q : ℝ) - 1) * Real.logb q ((q : ℝ) * ((d : ℝ) - 1) / ((q : ℝ) - 1))) / (q : ℝ)) *
        Real.log q := by
  have hq_pos : (0 : ℝ) < q := by linarith [show (2 : ℝ) ≤ q by exact_mod_cast hq]
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ q by exact_mod_cast hq]
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ d by exact_mod_cast (hq.trans hd)]
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith)
  rw [constrainedMaxEntropy_def]; simp only [Real.negMulLog_def]
  rw [show (1 : ℝ) - 1 / (q : ℝ) = ((q : ℝ) - 1) / (q : ℝ) by field_simp [hq_pos.ne'],
    one_div (q : ℝ), Real.log_inv, Real.log_div hq1_pos.ne' hq_pos.ne', Real.logb,
    Real.log_div (mul_pos hq_pos hd1_pos).ne' hq1_pos.ne', Real.log_mul hq_pos.ne' hd1_pos.ne']
  field_simp [hq_pos.ne', hlogq.ne']; ring

end ConstrainedMaxEntropy

/-! ### Prefix-suffix split, Cauchy–Schwarz, and same-prefix entropy engine -/

section PrefixSuffix

/-- Length-`e` prefix restriction of a word `c : Fin n → α` when `e ≤ n`. -/
def prefixRestrict {n e : ℕ} (he : e ≤ n) {α : Type*} (c : Fin n → α) : Fin e → α :=
  fun i ↦ c ⟨i.val, by omega⟩

/-- Definitional unfolding of `prefixRestrict`. -/
lemma prefixRestrict_def {n e : ℕ} (he : e ≤ n) {α : Type*} (c : Fin n → α) :
    prefixRestrict he c = fun i ↦ c ⟨i.val, by omega⟩ := by rfl

/-- Coordinate evaluation of `prefixRestrict`. -/
@[simp, grind =] lemma prefixRestrict_apply {n e : ℕ} (he : e ≤ n) {α : Type*} (c : Fin n → α)
    (i : Fin e) : prefixRestrict he c i = c ⟨i.val, by omega⟩ := by rfl

/-- Length-`(n - e)` suffix restriction of a word `c : Fin n → α` when `e ≤ n`. -/
def suffixRestrict {n e : ℕ} (he : e ≤ n) {α : Type*} (c : Fin n → α) : Fin (n - e) → α :=
  fun j ↦ c ⟨e + j.val, by omega⟩

/-- Definitional unfolding of `suffixRestrict`. -/
lemma suffixRestrict_def {n e : ℕ} (he : e ≤ n) {α : Type*} (c : Fin n → α) :
    suffixRestrict he c = fun j ↦ c ⟨e + j.val, by omega⟩ := by rfl

/-- Coordinate evaluation of `suffixRestrict`. -/
@[simp, grind =] lemma suffixRestrict_apply {n e : ℕ} (he : e ≤ n) {α : Type*} (c : Fin n → α)
    (j : Fin (n - e)) : suffixRestrict he c j = c ⟨e + j.val, by omega⟩ := by rfl

/-- Words `c₁, c₂ : Fin n → α` with equal `e`-prefixes and equal `(n - e)`-suffixes coincide. -/
theorem eq_of_prefixRestrict_eq_of_suffixRestrict_eq {n e : ℕ} (he : e ≤ n) {α : Type*}
    {c₁ c₂ : Fin n → α} (hp : prefixRestrict he c₁ = prefixRestrict he c₂)
    (hs : suffixRestrict he c₁ = suffixRestrict he c₂) : c₁ = c₂ := by
  funext k
  by_cases hk : k.val < e
  · simpa using congrFun hp ⟨k.val, hk⟩
  · have hj := congrFun hs ⟨k.val - e, by omega⟩
    simp only [suffixRestrict_apply] at hj
    rwa [show (⟨e + (k.val - e), by omega⟩ : Fin n) = k by ext; dsimp; omega] at hj

/-- Subcode of `C` consisting of codewords whose `e`-prefix equals `l : Fin e → α`. -/
def prefixBucket {n e : ℕ} (he : e ≤ n) {α : Type*} [DecidableEq α]
    (C : Finset (Fin n → α)) (l : Fin e → α) : Finset (Fin n → α) :=
  C.filter fun c ↦ prefixRestrict he c = l

/-- Definitional unfolding of `prefixBucket`. -/
lemma prefixBucket_def {n e : ℕ} (he : e ≤ n) {α : Type*} [DecidableEq α]
    (C : Finset (Fin n → α)) (l : Fin e → α) :
    prefixBucket he C l = C.filter fun c ↦ prefixRestrict he c = l := by rfl

/-- Membership characterization for `prefixBucket`. -/
@[simp, grind =] lemma mem_prefixBucket {n e : ℕ} {he : e ≤ n} {α : Type*} [DecidableEq α]
    {C : Finset (Fin n → α)} {l : Fin e → α} {c : Fin n → α} :
    c ∈ prefixBucket he C l ↔ c ∈ C ∧ prefixRestrict he c = l := Finset.mem_filter

/-- Ordered pairs `(c₁, c₂) ∈ C ×ˢ C` sharing the same `e`-prefix. -/
def samePrefixPairs {n e : ℕ} (he : e ≤ n) {α : Type*} [DecidableEq α]
    (C : Finset (Fin n → α)) : Finset ((Fin n → α) × (Fin n → α)) :=
  (C ×ˢ C).filter fun p ↦ prefixRestrict he p.1 = prefixRestrict he p.2

/-- Definitional unfolding of `samePrefixPairs`. -/
lemma samePrefixPairs_def {n e : ℕ} (he : e ≤ n) {α : Type*} [DecidableEq α]
    (C : Finset (Fin n → α)) :
    samePrefixPairs he C =
      (C ×ˢ C).filter fun p ↦ prefixRestrict he p.1 = prefixRestrict he p.2 := by rfl

/-- Membership characterization for `samePrefixPairs`. -/
@[simp, grind =] lemma mem_samePrefixPairs {n e : ℕ} {he : e ≤ n} {α : Type*} [DecidableEq α]
    {C : Finset (Fin n → α)} {p : (Fin n → α) × (Fin n → α)} :
    p ∈ samePrefixPairs he C ↔
      (p.1 ∈ C ∧ p.2 ∈ C) ∧ prefixRestrict he p.1 = prefixRestrict he p.2 := by
  rw [samePrefixPairs_def, Finset.mem_filter, Finset.mem_product]

/-- Partitioning `C` by `e`-prefixes sums `(prefixBucket he C l).card` to `C.card`. -/
@[simp] theorem sum_card_prefixBucket {α : Type*} [Fintype α] [DecidableEq α] {n e : ℕ}
    (he : e ≤ n) (C : Finset (Fin n → α)) :
    ∑ l : Fin e → α, (prefixBucket he C l).card = C.card := by
  simp_rw [prefixBucket_def, Finset.card_filter]; rw [Finset.sum_comm]; simp

/-- Cauchy–Schwarz lower bound `(C.card : ℝ) ^ 2 / (Fintype.card α : ℝ) ^ e` on squared bucket
sizes. -/
theorem div_pow_le_sum_sq_card_prefixBucket {α : Type*} [Fintype α] [DecidableEq α] {n e : ℕ}
    (he : e ≤ n) (C : Finset (Fin n → α)) :
    (C.card : ℝ) ^ 2 / (Fintype.card α : ℝ) ^ e ≤
      ∑ l : Fin e → α, ((prefixBucket he C l).card : ℝ) ^ 2 := by
  rcases eq_or_lt_of_le (by positivity : (0 : ℝ) ≤ (Fintype.card α : ℝ) ^ e) with h0 | hpos
  · rw [← h0, div_zero]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · rw [div_le_iff₀ hpos, mul_comm _ ((Fintype.card α : ℝ) ^ e)]
    have hcs : (∑ l : Fin e → α, ((prefixBucket he C l).card : ℝ)) ^ 2 ≤
        (Finset.univ : Finset (Fin e → α)).card *
          ∑ l : Fin e → α, ((prefixBucket he C l).card : ℝ) ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin e → α))
        (fun _ ↦ (1 : ℝ)) (fun l ↦ ((prefixBucket he C l).card : ℝ))
    have hsum : ∑ l : Fin e → α, ((prefixBucket he C l).card : ℝ) = C.card := by
      exact_mod_cast sum_card_prefixBucket he C
    rwa [hsum, show ((Finset.univ : Finset (Fin e → α)).card : ℝ) = (Fintype.card α : ℝ) ^ e by
      simp] at hcs

private lemma card_product_filter_eq_sum_sq {β γ : Type*} [Fintype γ] [DecidableEq γ]
    (B : Finset β) (f : β → γ) :
    ((B ×ˢ B).filter fun p ↦ f p.1 = f p.2).card =
      ∑ b : γ, (B.filter fun c ↦ f c = b).card ^ 2 := by
  classical
  have hbi : ((B ×ˢ B).filter fun p ↦ f p.1 = f p.2) =
      Finset.univ.biUnion fun b : γ ↦
        (B.filter fun c ↦ f c = b) ×ˢ (B.filter fun c ↦ f c = b) := by
    ext ⟨c₁, c₂⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_univ,
      true_and]
    exact ⟨fun ⟨⟨h1, h2⟩, heq⟩ ↦ ⟨f c₁, ⟨h1, rfl⟩, ⟨h2, heq.symm⟩⟩,
      fun ⟨_, ⟨h1, hb1⟩, ⟨h2, hb2⟩⟩ ↦ ⟨⟨h1, h2⟩, hb1.trans hb2.symm⟩⟩
  rw [hbi, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.card_product, sq]
  · intro b₁ _ b₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    exact fun p hp1 hp2 ↦ hne ((Finset.mem_filter.mp (Finset.mem_product.mp hp1).1).2.symm.trans
      (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).2)

/-- The number of same-prefix ordered pairs equals `∑ l, (prefixBucket he C l).card ^ 2`. -/
theorem card_samePrefixPairs_eq_sum_sq {α : Type*} [Fintype α] [DecidableEq α] {n e : ℕ}
    (he : e ≤ n) (C : Finset (Fin n → α)) :
    (samePrefixPairs he C).card = ∑ l : Fin e → α, (prefixBucket he C l).card ^ 2 :=
  card_product_filter_eq_sum_sq C (prefixRestrict he)

/-- The diagonal `{p ∈ samePrefixPairs he C | p.1 = p.2}` has cardinality `C.card`. -/
@[simp] theorem card_samePrefixPairs_filter_eq {α : Type*} [DecidableEq α] {n e : ℕ} (he : e ≤ n)
    (C : Finset (Fin n → α)) :
    ((samePrefixPairs he C).filter fun p ↦ p.1 = p.2).card = C.card := by
  symm
  refine Finset.card_bij (fun c _ ↦ (c, c))
    (fun c hc ↦ Finset.mem_filter.mpr ⟨mem_samePrefixPairs.mpr ⟨⟨hc, hc⟩, rfl⟩, rfl⟩)
    (fun _ _ _ _ h ↦ (Prod.mk.inj h).1) fun ⟨c₁, c₂⟩ hp ↦ ?_
  obtain ⟨hmem, heq⟩ := Finset.mem_filter.mp hp
  dsimp only at heq; subst heq; exact ⟨c₁, (mem_samePrefixPairs.mp hmem).1.1, rfl⟩

/-- At every suffix coordinate `j : Fin (n - e)`, at least a `(Fintype.card α)⁻¹` fraction of
`samePrefixPairs he C` agree in suffix coordinate `j`. -/
theorem card_samePrefixPairs_le_card_mul_suffix_eq {α : Type*} [Fintype α] [DecidableEq α]
    {n e : ℕ} (he : e ≤ n) (C : Finset (Fin n → α)) (j : Fin (n - e)) :
    (samePrefixPairs he C).card ≤
      Fintype.card α *
        ((samePrefixPairs he C).filter
          fun p ↦ suffixRestrict he p.1 j = suffixRestrict he p.2 j).card := by
  let idx : Fin n := ⟨e + j.val, by omega⟩
  rw [card_samePrefixPairs_eq_sum_sq]
  have hbucket : ∀ l : Fin e → α,
      (prefixBucket he C l).card ^ 2 ≤
        Fintype.card α *
          (((prefixBucket he C l ×ˢ prefixBucket he C l).filter
            fun p ↦ suffixRestrict he p.1 j = suffixRestrict he p.2 j).card) := fun l ↦ by
    have hcs := TauCeti.sq_card_le_card_mul_sum_coordSymbolCount_sq (prefixBucket he C l) idx
    simp_rw [TauCeti.coordSymbolCount_def, ← card_product_filter_eq_sum_sq] at hcs
    exact hcs
  have hbi : ((samePrefixPairs he C).filter
        fun p ↦ suffixRestrict he p.1 j = suffixRestrict he p.2 j) =
      Finset.univ.biUnion fun l : Fin e → α ↦
        (prefixBucket he C l ×ˢ prefixBucket he C l).filter
          fun p ↦ suffixRestrict he p.1 j = suffixRestrict he p.2 j := by
    ext ⟨c₁, c₂⟩
    simp only [Finset.mem_filter, mem_samePrefixPairs, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.mem_product, mem_prefixBucket]
    exact ⟨fun ⟨⟨⟨h1, h2⟩, hp⟩, hs⟩ ↦ ⟨prefixRestrict he c₁, ⟨⟨h1, rfl⟩, ⟨h2, hp.symm⟩⟩, hs⟩,
      fun ⟨l, ⟨⟨h1, hp1⟩, ⟨h2, hp2⟩⟩, hs⟩ ↦ ⟨⟨⟨h1, h2⟩, hp1.trans hp2.symm⟩, hs⟩⟩
  refine (Finset.sum_le_sum fun l _ ↦ hbucket l).trans_eq ?_
  rw [← Finset.mul_sum, hbi, Finset.card_biUnion]
  intro l₁ _ l₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
  exact fun p hp1 hp2 ↦ hne
    ((mem_prefixBucket.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).1).2.symm.trans
      (mem_prefixBucket.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp2).1).1).2)

/-- **Unified same-prefix collision entropy bound**: if `φ : Fin q → Fin q → D` maps equal symbols
and only equal symbols to `z₀`, and the coordinatewise suffix map induced by `φ` is injective on
off-diagonal pairs in `samePrefixPairs he C`, then
`Real.log (samePrefixPairs he C).card ≤ (n - e) * constrainedMaxEntropy |D| (1 / q) +
(q ^ e / |C|) * Real.log |C|`. -/
theorem log_card_samePrefixPairs_le {q : ℕ} (hq : 2 ≤ q) {D : Type*} [Fintype D]
    (hqD : q ≤ Fintype.card D) (z₀ : D) (φ : Fin q → Fin q → D)
    (hφ : ∀ x y, φ x y = z₀ ↔ x = y) {n e : ℕ} (he : e ≤ n)
    (C : Finset (Fin n → Fin q)) (hC : C.Nonempty)
    (hinj : Set.InjOn
      (fun p : (Fin n → Fin q) × (Fin n → Fin q) ↦
        fun j : Fin (n - e) ↦ φ (suffixRestrict he p.1 j) (suffixRestrict he p.2 j))
      {p ∈ (samePrefixPairs he C : Set _) | p.1 ≠ p.2}) :
    Real.log ((samePrefixPairs he C).card : ℝ) ≤
      (n - e : ℝ) * constrainedMaxEntropy (Fintype.card D) (1 / (q : ℝ)) +
        ((q : ℝ) ^ e / C.card) * Real.log C.card := by
  classical
  set S := samePrefixPairs he C
  have ⟨c₀, hc₀⟩ := hC
  have hS : S.Nonempty := ⟨(c₀, c₀), mem_samePrefixPairs.mpr ⟨⟨hc₀, hc₀⟩, rfl⟩⟩
  let Φ : (Fin n → Fin q) × (Fin n → Fin q) → (Fin (n - e) → D) :=
    fun p j ↦ φ (suffixRestrict he p.1 j) (suffixRestrict he p.2 j)
  let Z₀ : Fin (n - e) → D := fun _ ↦ z₀
  have hΦ_eq_iff : ∀ {p : (Fin n → Fin q) × (Fin n → Fin q)}, p ∈ S → (Φ p = Z₀ ↔ p.1 = p.2) :=
    fun hp ↦ ⟨fun hZ ↦ eq_of_prefixRestrict_eq_of_suffixRestrict_eq he
        (mem_samePrefixPairs.mp hp).2 (funext fun j ↦ (hφ _ _).mp (congrFun hZ j)),
      fun heq ↦ funext fun j ↦ (hφ _ _).mpr (by rw [heq])⟩
  have hset_eq : {p ∈ (S : Set _) | Φ p ≠ Z₀} = {p ∈ (S : Set _) | p.1 ≠ p.2} := by
    ext p; change (p ∈ S ∧ Φ p ≠ Z₀) ↔ (p ∈ S ∧ p.1 ≠ p.2)
    exact and_congr_right fun hp ↦ not_congr (hΦ_eq_iff hp)
  have hgrp := log_card_eq_pmfShannonEntropyReal_map_add_mul_log_card hS Φ Z₀ (hset_eq.symm ▸ hinj)
  rw [Finset.filter_congr fun p hp ↦ hΦ_eq_iff hp, card_samePrefixPairs_filter_eq he C] at hgrp
  have hpi := pmfShannonEntropyReal_pi_le_sum ((PaperLib.PMF.uniformOfFinset S hS).map Φ)
  have hfirst : pmfShannonEntropyReal ((PaperLib.PMF.uniformOfFinset S hS).map Φ) ≤
      (n - e : ℝ) * constrainedMaxEntropy (Fintype.card D) (1 / (q : ℝ)) := by
    have hcoord : ∀ j : Fin (n - e),
        pmfShannonEntropyReal (((PaperLib.PMF.uniformOfFinset S hS).map Φ).map fun z ↦ z j) ≤
          constrainedMaxEntropy (Fintype.card D) (1 / (q : ℝ)) := fun j ↦ by
      rw [_root_.PMF.map_comp]
      set pj := (PaperLib.PMF.uniformOfFinset S hS).map
        (fun p : (Fin n → Fin q) × (Fin n → Fin q) ↦
          φ (suffixRestrict he p.1 j) (suffixRestrict he p.2 j))
      have hpj_mass : 1 / (q : ℝ) ≤ (pj z₀).toReal := by
        dsimp only [pj]
        rw [toReal_map_uniformOfFinset hS _ z₀, Finset.filter_congr fun p _ ↦ hφ _ _]
        have hcs_nat := card_samePrefixPairs_le_card_mul_suffix_eq he C j
        rw [Fintype.card_fin] at hcs_nat
        rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr hS.card_pos), one_mul, mul_comm]
        exact_mod_cast hcs_nat
      exact pmfShannonEntropyReal_le_constrainedMaxEntropy (hq.trans hqD) z₀
        (one_div (q : ℝ) ▸ inv_anti₀ (by positivity) (by exact_mod_cast hqD))
        (div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ q)) (Nat.cast_nonneg q)) pj hpj_mass
    refine hpi.trans ((Finset.sum_le_sum fun j _ ↦ hcoord j).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub he]
  have hsecond : ((C.card : ℝ) / S.card) * Real.log C.card ≤
      ((q : ℝ) ^ e / C.card) * Real.log C.card := by
    have hcs := div_pow_le_sum_sq_card_prefixBucket he C
    rw [Fintype.card_fin, show (∑ l : Fin e → Fin q, ((prefixBucket he C l).card : ℝ) ^ 2) =
      S.card by exact_mod_cast (card_samePrefixPairs_eq_sum_sq he C).symm] at hcs
    have hfrac : (C.card : ℝ) / S.card ≤ (q : ℝ) ^ e / C.card := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr hS.card_pos) (Nat.cast_pos.mpr hC.card_pos), ← sq,
        mul_comm]
      exact (div_le_iff₀ (pow_pos (by positivity) e)).mp hcs
    exact mul_le_mul_of_nonneg_right hfrac (Real.log_nonneg (Nat.one_le_cast.mpr hC.card_pos))
  linarith

private lemma two_le_logb_two_of_four_le {M : ℕ} (hM : 4 ≤ M) : 2 ≤ Real.logb 2 (M : ℝ) := by
  have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num)
    (show (2 : ℝ) ^ (2 : ℕ) ≤ M by norm_num; exact_mod_cast hM)
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_ofNat] at hle

private lemma logb_two_mul_sub_logb_nonneg {q M : ℕ} (hq : 2 ≤ q) (hM : 4 ≤ M) :
    0 ≤ Real.logb q (2 * (M : ℝ)) - Real.logb q (Real.logb 2 (M : ℝ)) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hlog2_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at h; linarith
  have hle_2M : Real.logb 2 (M : ℝ) ≤ 2 * (M : ℝ) := by
    rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
    linarith [Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (by omega : 0 < M)),
      mul_le_mul_of_nonneg_left hlog2_half (by positivity : (0 : ℝ) ≤ 2 * M)]
  exact sub_nonneg.mpr
    (Real.logb_le_logb_of_le hq1 (by linarith [two_le_logb_two_of_four_le hM]) hle_2M)

/-- For `2 ≤ q` and `4 ≤ C.card`, the prefix length
`e = ⌊Real.logb q (2 * C.card) - Real.logb q (Real.logb 2 C.card)⌋₊` satisfies `e ≤ n`. -/
theorem natFloor_logb_sub_logb_le_len {q n : ℕ} (hq : 2 ≤ q)
    {C : Finset (Fin n → Fin q)} (hC : 4 ≤ C.card) :
    ⌊Real.logb q (2 * (C.card : ℝ)) - Real.logb q (Real.logb 2 (C.card : ℝ))⌋₊ ≤ n := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hlog2_ge : 2 ≤ Real.logb 2 (C.card : ℝ) := two_le_logb_two_of_four_le hC
  have hlog2_pos : 0 < Real.logb 2 (C.card : ℝ) := by linarith
  have hdiv_le : 2 * (C.card : ℝ) / Real.logb 2 (C.card : ℝ) ≤ (q : ℝ) ^ n := by
    have h1 : 2 * (C.card : ℝ) / Real.logb 2 (C.card : ℝ) ≤ C.card :=
      (div_le_iff₀ hlog2_pos).mpr (by nlinarith)
    have h2 : C.card ≤ q ^ n := (Finset.card_le_univ C).trans_eq (by simp)
    exact h1.trans (by exact_mod_cast h2)
  refine Nat.floor_le_of_le ?_
  rw [← Real.logb_div (by positivity) hlog2_pos.ne']
  exact (Real.logb_le_logb_of_le hq1 (div_pos (by positivity) hlog2_pos) hdiv_le).trans_eq
    (by rw [Real.logb_pow, Real.logb_self_eq_one hq1, mul_one])

/-- At `e = ⌊Real.logb q (2 * C.card) - Real.logb q (Real.logb 2 C.card)⌋₊` with `2 ≤ q` and
`4 ≤ C.card`, `(q ^ e / C.card) * Real.log C.card ≤ 2 * Real.log 2`. -/
theorem pow_natFloor_logb_div_card_mul_log_le {q n : ℕ} (hq : 2 ≤ q)
    {C : Finset (Fin n → Fin q)} (hC : 4 ≤ C.card) :
    ((q : ℝ) ^ ⌊Real.logb q (2 * (C.card : ℝ)) - Real.logb q (Real.logb 2 (C.card : ℝ))⌋₊ /
        C.card) * Real.log C.card ≤ 2 * Real.log 2 := by
  set e := ⌊Real.logb q (2 * (C.card : ℝ)) - Real.logb q (Real.logb 2 (C.card : ℝ))⌋₊
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hM_pos : (0 : ℝ) < C.card := Nat.cast_pos.mpr (by omega)
  have hlog2_pos : 0 < Real.logb 2 (C.card : ℝ) := by linarith [two_le_logb_two_of_four_le hC]
  have hlogM_pos : 0 < Real.log (C.card : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < C.card))
  have he_le : (e : ℝ) ≤ Real.logb q (2 * (C.card : ℝ) / Real.logb 2 (C.card : ℝ)) :=
    (Nat.floor_le (logb_two_mul_sub_logb_nonneg hq hC)).trans_eq
      (Real.logb_div (by positivity) hlog2_pos.ne').symm
  have hpow_le : (q : ℝ) ^ e ≤ 2 * (C.card : ℝ) / Real.logb 2 (C.card : ℝ) := by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le hq1.le he_le).trans_eq
      (Real.rpow_logb (by linarith) hq1.ne' (div_pos (by positivity) hlog2_pos))
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow_le hM_pos.le)
    hlogM_pos.le).trans_eq ?_
  rw [Real.logb]
  field_simp [hM_pos.ne', hlogM_pos.ne', (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

private lemma one_le_sepcode_beta {q d : ℕ} (hq : 2 ≤ q) (hqD : q ≤ d) :
    1 ≤ (1 + ((q : ℝ) - 1) * Real.logb q ((q : ℝ) * ((d : ℝ) - 1) / ((q : ℝ) - 1))) / (q : ℝ) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqd_r : (q : ℝ) ≤ d := by exact_mod_cast hqD
  have hq_pos : (0 : ℝ) < q := by linarith
  have harg_ge : (q : ℝ) ≤ (q : ℝ) * ((d : ℝ) - 1) / ((q : ℝ) - 1) :=
    (le_div_iff₀ (by linarith : (0 : ℝ) < q - 1)).mpr (by nlinarith)
  have hlog_ge : 1 ≤ Real.logb q ((q : ℝ) * ((d : ℝ) - 1) / ((q : ℝ) - 1)) := by
    have hle := Real.logb_le_logb_of_le (by linarith : (1 : ℝ) < q) hq_pos harg_ge
    rwa [Real.logb_self_eq_one (by linarith)] at hle
  rw [one_le_div hq_pos]; nlinarith

/-- **Finite-`n` prefix-suffix upper bound on `Real.logb q C.card`** for `2 ≤ q ≤ Fintype.card D`
and `4 ≤ C.card`. -/
theorem logb_card_le_of_samePrefix_injOn {q : ℕ} (hq : 2 ≤ q) {D : Type*} [Fintype D]
    (hqD : q ≤ Fintype.card D) (z₀ : D) (φ : Fin q → Fin q → D)
    (hφ : ∀ x y, φ x y = z₀ ↔ x = y) {n : ℕ} (C : Finset (Fin n → Fin q)) (hC : 4 ≤ C.card)
    (hinj : ∀ (e : ℕ) (he : e ≤ n),
      Set.InjOn
        (fun p : (Fin n → Fin q) × (Fin n → Fin q) ↦
          fun j : Fin (n - e) ↦ φ (suffixRestrict he p.1 j) (suffixRestrict he p.2 j))
        {p ∈ (samePrefixPairs he C : Set _) | p.1 ≠ p.2}) :
    let β : ℝ :=
      (1 + ((q : ℝ) - 1) * Real.logb q ((q : ℝ) * ((Fintype.card D : ℝ) - 1) / ((q : ℝ) - 1))) /
        (q : ℝ)
    Real.logb q C.card ≤
      (β / (β + 1)) * n +
        ((β - 1) * (Real.logb q (Real.logb 2 C.card) + 1) + 2 * Real.logb q 2) / (β + 1) := by
  intro β
  set e := ⌊Real.logb q (2 * (C.card : ℝ)) - Real.logb q (Real.logb 2 (C.card : ℝ))⌋₊
  have he : e ≤ n := natFloor_logb_sub_logb_le_len hq hC
  have hC_ne : C.Nonempty := Finset.card_pos.mp (by omega)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  have hM_pos : (0 : ℝ) < C.card := Nat.cast_pos.mpr hC_ne.card_pos
  have hqe_pos : (0 : ℝ) < (q : ℝ) ^ e := pow_pos (by linarith) e
  have hcs := div_pow_le_sum_sq_card_prefixBucket he C
  rw [Fintype.card_fin, show (∑ l : Fin e → Fin q, ((prefixBucket he C l).card : ℝ) ^ 2) =
    (samePrefixPairs he C).card by exact_mod_cast (card_samePrefixPairs_eq_sum_sq he C).symm] at hcs
  have hlog_lower : 2 * Real.log C.card - (e : ℝ) * Real.log q ≤
      Real.log ((samePrefixPairs he C).card : ℝ) := by
    have hlog := Real.log_le_log (div_pos (sq_pos_of_pos hM_pos) hqe_pos) hcs
    rwa [Real.log_div (sq_pos_of_pos hM_pos).ne' hqe_pos.ne', Real.log_pow, Real.log_pow,
      Nat.cast_ofNat] at hlog
  have hlog_upper := log_card_samePrefixPairs_le hq hqD z₀ φ hφ he C hC_ne (hinj e he)
  rw [constrainedMaxEntropy_inv_natCast hq hqD] at hlog_upper
  change Real.log ((samePrefixPairs he C).card : ℝ) ≤
    (n - e : ℝ) * (β * Real.log q) + ((q : ℝ) ^ e / C.card) * Real.log C.card at hlog_upper
  have hcomb : 2 * Real.log C.card - (e : ℝ) * Real.log q ≤
      (n - e : ℝ) * (β * Real.log q) + 2 * Real.log 2 :=
    hlog_lower.trans (hlog_upper.trans (by linarith [pow_natFloor_logb_div_card_mul_log_le hq hC]))
  have hdiv : 2 * Real.logb q C.card - e ≤ (n - e : ℝ) * β + 2 * Real.logb q 2 := by
    rw [Real.logb, Real.logb]
    have h1 := div_le_div_of_nonneg_right hcomb hlogq.le
    have hlhs : (2 * Real.log (C.card : ℝ) - (e : ℝ) * Real.log (q : ℝ)) / Real.log (q : ℝ) =
        2 * (Real.log (C.card : ℝ) / Real.log (q : ℝ)) - e := by field_simp [hlogq.ne']
    have hrhs : ((n - e : ℝ) * (β * Real.log (q : ℝ)) + 2 * Real.log 2) / Real.log (q : ℝ) =
        (n - e : ℝ) * β + 2 * (Real.log 2 / Real.log (q : ℝ)) := by field_simp [hlogq.ne']
    linarith
  have hβ_ge1 : 1 ≤ β := one_le_sepcode_beta hq hqD; have hβ1_pos : 0 < β + 1 := by linarith
  have he_gt : Real.logb q (C.card : ℝ) + Real.logb q 2 - Real.logb q (Real.logb 2 (C.card : ℝ)) -
      1 < (e : ℝ) := by
    have hlt := Nat.lt_floor_add_one
      (Real.logb q (2 * (C.card : ℝ)) - Real.logb q (Real.logb 2 (C.card : ℝ)))
    linarith [Real.logb_mul (b := (q : ℝ)) (by norm_num : (2 : ℝ) ≠ 0) hM_pos.ne']
  have hmul_β : (β + 1) * Real.logb q C.card ≤
      β * n + ((β - 1) * (Real.logb q (Real.logb 2 C.card) + 1) + 2 * Real.logb q 2) := by
    linarith [mul_le_mul_of_nonneg_left he_gt.le (by linarith : 0 ≤ β - 1),
      mul_nonneg (by linarith : 0 ≤ β - 1) (Real.logb_nonneg hq1 (by norm_num : (1 : ℝ) ≤ 2))]
  rw [show (β / (β + 1)) * (n : ℝ) +
        ((β - 1) * (Real.logb q (Real.logb 2 C.card) + 1) + 2 * Real.logb q 2) / (β + 1) =
      (β * n + ((β - 1) * (Real.logb q (Real.logb 2 C.card) + 1) + 2 * Real.logb q 2)) /
        (β + 1) by ring, le_div_iff₀' hβ1_pos]; exact hmul_β

private lemma eventually_log_div_le {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop, Real.log (n : ℝ) / (n : ℝ) ≤ δ := by
  rw [Filter.eventually_atTop]; refine ⟨⌈(2 / δ) ^ 2⌉₊ + 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hlog_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt n := by
    linarith [Real.log_sqrt hn_pos.le, Real.log_le_sub_one_of_pos hsqrt_pos]
  have hdiv_sqrt : Real.log (n : ℝ) / (n : ℝ) ≤ 2 / Real.sqrt n :=
    (div_le_div_of_nonneg_right hlog_le hn_pos.le).trans_eq <| by
      calc (2 * Real.sqrt n) / (n : ℝ)
        _ = (2 * Real.sqrt n) / (Real.sqrt n * Real.sqrt n) := by rw [Real.mul_self_sqrt hn_pos.le]
        _ = 2 / Real.sqrt n := mul_div_mul_right 2 (Real.sqrt n) hsqrt_pos.ne'
  have hsq_lt : (2 / δ) ^ 2 < (n : ℝ) := by
    have hn_cast : (⌈(2 / δ) ^ 2⌉₊ : ℝ) + 1 ≤ n := by exact_mod_cast hn
    linarith [Nat.le_ceil ((2 / δ) ^ 2)]
  have h2δ_lt : 2 / δ < Real.sqrt n :=
    (Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt).trans_eq' (Real.sqrt_sq (by positivity : 0 ≤ 2 / δ))
  exact hdiv_sqrt.trans ((div_le_iff₀ hsqrt_pos).mpr
    (by linarith [(div_lt_iff₀ hδ).mp h2δ_lt, mul_comm (Real.sqrt n) δ]))

/-- **Eventual prefix-suffix code-rate upper bound**: for any code family
`C : ∀ n : ℕ, Finset (Fin n → Fin q)` satisfying off-diagonal same-prefix injectivity of the
`φ`-induced suffix map and any `ε > 0`, eventually `codeRate q (C n) ≤ β / (β + 1) + ε`. -/
theorem eventually_codeRate_le_of_samePrefix_injOn {q : ℕ} (hq : 2 ≤ q) {D : Type*} [Fintype D]
    (hqD : q ≤ Fintype.card D) (z₀ : D) (φ : Fin q → Fin q → D)
    (hφ : ∀ x y, φ x y = z₀ ↔ x = y) (C : ∀ n : ℕ, Finset (Fin n → Fin q))
    (hinj : ∀ (n e : ℕ) (he : e ≤ n),
      Set.InjOn
        (fun p : (Fin n → Fin q) × (Fin n → Fin q) ↦
          fun j : Fin (n - e) ↦ φ (suffixRestrict he p.1 j) (suffixRestrict he p.2 j))
        {p ∈ (samePrefixPairs he (C n) : Set _) | p.1 ≠ p.2})
    {ε : ℝ} (hε : 0 < ε) :
    let β : ℝ :=
      (1 + ((q : ℝ) - 1) * Real.logb q ((q : ℝ) * ((Fintype.card D : ℝ) - 1) / ((q : ℝ) - 1))) /
        (q : ℝ)
    ∀ᶠ n in Filter.atTop, codeRate q (C n) ≤ β / (β + 1) + ε := by
  intro β
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  have hβ_ge1 : 1 ≤ β := one_le_sepcode_beta hq hqD; have hβ1_pos : 0 < β + 1 := by linarith
  set K₁ : ℝ := (β - 1) / ((β + 1) * Real.log q)
  set K₂ : ℝ := ((β - 1) * (Real.logb q (Real.logb 2 q) + 1) + 2 * Real.logb q 2) / (β + 1)
  have hK₁_nn : 0 ≤ K₁ := div_nonneg (by linarith) (mul_pos hβ1_pos hlogq).le
  have hlog2q_ge1 : 1 ≤ Real.logb 2 (q : ℝ) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hq)
  have hK₂_pos : 0 < K₂ :=
    div_pos (by nlinarith [Real.logb_nonneg hq1 hlog2q_ge1,
      Real.logb_pos hq1 (by norm_num : (1 : ℝ) < 2)]) hβ1_pos
  set δ : ℝ := ε / (2 * (K₁ + 1))
  have hev_inv : ∀ᶠ n : ℕ in Filter.atTop, max (Real.logb q 4) (2 * K₂) / (n : ℝ) ≤ ε / 2 := by
    rw [Filter.eventually_atTop]; set M := max (Real.logb q 4) (2 * K₂)
    refine ⟨⌈2 * M / ε⌉₊ + 1, fun n hn ↦ (div_le_iff₀ (Nat.cast_pos.mpr (by omega))).mpr ?_⟩
    have hn_cast : (⌈2 * M / ε⌉₊ : ℝ) + 1 ≤ n := by exact_mod_cast hn
    have hlt : 2 * M / ε < n := by linarith [Nat.le_ceil (2 * M / ε)]
    linarith [(div_lt_iff₀ hε).mp hlt, mul_comm (n : ℝ) ε]
  filter_upwards [eventually_log_div_le (div_pos hε (by positivity) : 0 < δ), hev_inv,
    Filter.eventually_atTop.mpr ⟨1, fun _ hn ↦ hn⟩] with n hn_log hn_inv hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  by_cases hcard4 : 4 ≤ (C n).card
  · have hfin := logb_card_le_of_samePrefix_injOn hq hqD z₀ φ hφ (C n) hcard4 (hinj n)
    change Real.logb q (C n).card ≤ (β / (β + 1)) * n +
      ((β - 1) * (Real.logb q (Real.logb 2 (C n).card) + 1) + 2 * Real.logb q 2) / (β + 1) at hfin
    have hlog2_le : Real.logb 2 ((C n).card : ℝ) ≤ (n : ℝ) * Real.logb 2 q := by
      have hcard_pow : ((C n).card : ℝ) ≤ (q : ℝ) ^ n := by
        exact_mod_cast (Finset.card_le_univ (C n)).trans_eq (by simp)
      have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (Nat.cast_pos.mpr (by omega : 0 < (C n).card)) hcard_pow
      rwa [Real.logb_pow] at h1
    have hlogq_log2_le : Real.logb q (Real.logb 2 ((C n).card : ℝ)) ≤
        Real.log (n : ℝ) / Real.log q + Real.logb q (Real.logb 2 q) :=
      (Real.logb_le_logb_of_le hq1 (by linarith [two_le_logb_two_of_four_le hcard4])
        hlog2_le).trans_eq (Real.logb_mul hn_pos.ne' (by linarith))
    have hrem_le :
        (((β - 1) * (Real.logb q (Real.logb 2 (C n).card) + 1) + 2 * Real.logb q 2) / (β + 1)) /
          (n : ℝ) ≤ K₁ * (Real.log (n : ℝ) / (n : ℝ)) + K₂ / (n : ℝ) := by
      have hnum : (β - 1) * (Real.logb q (Real.logb 2 (C n).card) + 1) + 2 * Real.logb q 2 ≤
          (β - 1) * (Real.log (n : ℝ) / Real.log q) +
            ((β - 1) * (Real.logb q (Real.logb 2 q) + 1) + 2 * Real.logb q 2) := by
        linarith [mul_le_mul_of_nonneg_left hlogq_log2_le (by linarith : 0 ≤ β - 1)]
      refine (div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right hnum hβ1_pos.le) hn_pos.le).trans_eq ?_
      dsimp only [K₁, K₂]; field_simp [hβ1_pos.ne', hlogq.ne', hn_pos.ne']
    have hK₁_term : K₁ * (Real.log (n : ℝ) / (n : ℝ)) ≤ ε / 2 :=
      ((mul_le_mul_of_nonneg_left hn_log hK₁_nn).trans
        (by linarith [div_pos hε (by positivity : (0 : ℝ) < 2 * (K₁ + 1))] :
          K₁ * δ ≤ (K₁ + 1) * δ)).trans_eq
        (by dsimp only [δ]; field_simp [(by positivity : (0 : ℝ) < K₁ + 1).ne'])
    have hK₂_term : K₂ / (n : ℝ) ≤ ε / 2 :=
      (div_le_div_of_nonneg_right ((by linarith : K₂ ≤ 2 * K₂).trans (le_max_right _ _))
        hn_pos.le).trans hn_inv
    rw [codeRate_def]; have hdiv_n := div_le_div_of_nonneg_right hfin hn_pos.le
    rw [add_div, mul_div_cancel_right₀ _ hn_pos.ne'] at hdiv_n; linarith
  · rw [codeRate_def]; rcases (C n).eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Finset.card_empty, Nat.cast_zero, Real.logb_zero, zero_div]
      linarith [div_nonneg (by linarith : 0 ≤ β) hβ1_pos.le]
    · have hle4 : ((C n).card : ℝ) ≤ 4 := by exact_mod_cast (by omega : (C n).card ≤ 4)
      have hlog_le := Real.logb_le_logb_of_le hq1 (Nat.cast_pos.mpr hne.card_pos) hle4
      have hdiv_le : Real.logb q ((C n).card : ℝ) / (n : ℝ) ≤ ε / 2 :=
        (div_le_div_of_nonneg_right (hlog_le.trans (le_max_left _ _)) hn_pos.le).trans hn_inv
      linarith [div_nonneg (by linarith : 0 ≤ β) hβ1_pos.le]

/-- **Asymptotic `limsup` prefix-suffix code-rate bound**: for any code family
`C : ∀ n : ℕ, Finset (Fin n → Fin q)` with `2 ≤ q ≤ Fintype.card D` satisfying off-diagonal
same-prefix injectivity of the `φ`-induced suffix map,
`Filter.limsup (fun n ↦ codeRate q (C n)) Filter.atTop ≤ β / (β + 1)`. -/
theorem limsup_codeRate_le_of_samePrefix_injOn {q : ℕ} (hq : 2 ≤ q) {D : Type*} [Fintype D]
    (hqD : q ≤ Fintype.card D) (z₀ : D) (φ : Fin q → Fin q → D)
    (hφ : ∀ x y, φ x y = z₀ ↔ x = y) (C : ∀ n : ℕ, Finset (Fin n → Fin q))
    (hinj : ∀ (n e : ℕ) (he : e ≤ n),
      Set.InjOn
        (fun p : (Fin n → Fin q) × (Fin n → Fin q) ↦
          fun j : Fin (n - e) ↦ φ (suffixRestrict he p.1 j) (suffixRestrict he p.2 j))
        {p ∈ (samePrefixPairs he (C n) : Set _) | p.1 ≠ p.2}) :
    let β : ℝ :=
      (1 + ((q : ℝ) - 1) * Real.logb q ((q : ℝ) * ((Fintype.card D : ℝ) - 1) / ((q : ℝ) - 1))) /
        (q : ℝ)
    Filter.limsup (fun n ↦ codeRate q (C n)) Filter.atTop ≤ β / (β + 1) :=
  limsup_codeRate_le_of_eventually hq fun _ hε ↦
    eventually_codeRate_le_of_samePrefix_injOn hq hqD z₀ φ hφ C hinj hε

end PrefixSuffix
end PaperLib.InformationTheory
end
