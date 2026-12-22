module

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.Combinatorics.LittlewoodOfford
public import Mathlib.Combinatorics.Additive.Dissociation

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Data.Nat.Choose.Central
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Discrete Rényi Entropy Comparisons and Subset-Sum Entropy

Real-valued discrete Rényi entropies `InformationTheory.pmfRenyiEntropyReal`, injective pushforward
invariance, supercritical comparisons ($1 < \alpha \le \beta \le \infty$), boundary limits,
subcritical Bernoulli asymptotics, random variable Rényi entropies `renyiEntropyRV` and
`renyiEntropyRVReal`, Boolean subset sums `boolCubeSubsetSum` and `weightedBernoulliSumPMF`,
`WeightedBernoulliEntropyConjecture`, and block-lacunary sharpness of the constant $2$.

## Main declarations

- `InformationTheory.pmfRenyiEntropyReal`, `InformationTheory.pmfRenyiEntropy_map_of_injective`,
  `InformationTheory.pmfRenyiEntropy_le_div_mul_pmfRenyiEntropy`,
  `InformationTheory.not_exists_const_pmfRenyiEntropyReal_le_of_lt_of_le_one`.
- `InformationTheory.renyiEntropyRV`, `ProbabilityTheory.boolCubeSubsetSum`,
  `ProbabilityTheory.weightedBernoulliSumPMF`, `ProbabilityTheory.blockLacunaryWeight`,
  `ProbabilityTheory.WeightedBernoulliEntropyConjecture`,
  `ProbabilityTheory.forall_lt_two_exists_weightedBernoulliSum_gt`.

## References

* Jiange Li, *Multiplicative comparisons of Rényi entropies for weighted Bernoulli sums*,
  arXiv:2609.01529 (2026) (source licensed under CC0 1.0).
-/
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal Finset Topology
open Filter MeasureTheory Set
namespace InformationTheory
section RealEvaluationsAndInvariance
variable {X Y : Type*}
/-- Real-valued discrete Rényi entropy $H_\alpha(p) \in [0, \infty)$ of order $\alpha$. -/
def pmfRenyiEntropyReal (α : ℝ≥0∞) (p : PMF X) : ℝ := (pmfRenyiEntropy α p).toReal

lemma pmfRenyiEntropyReal_def (α : ℝ≥0∞) (p : PMF X) :
    pmfRenyiEntropyReal α p = (pmfRenyiEntropy α p).toReal := rfl

/-- Real-valued discrete Rényi entropy is nonnegative for every order and distribution. -/
theorem pmfRenyiEntropyReal_nonneg (α : ℝ≥0∞) (p : PMF X) : 0 ≤ pmfRenyiEntropyReal α p :=
  ENNReal.toReal_nonneg

@[simp, grind =] lemma pmfRenyiEntropyReal_pure (α : ℝ≥0∞) (a : X) :
    pmfRenyiEntropyReal α (PMF.pure a) = 0 := by simp [pmfRenyiEntropyReal_def]

private lemma pmfHartleyEntropy_eq_ofReal_of_finite {p : PMF X} (hfin : p.support.Finite) :
    pmfHartleyEntropy p = ENNReal.ofReal (Real.log p.support.ncard) := by
  rw [pmfHartleyEntropy_def, ← hfin.cast_ncard_eq, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
    ENNReal.log_ofReal_of_pos (Nat.cast_pos.mpr ((Set.ncard_pos hfin).mpr p.support_nonempty)),
    EReal.real_coe_toENNReal]

private lemma sum_toReal_support_eq_one {p : PMF X} (hfin : p.support.Finite) :
    ∑ x ∈ hfin.toFinset, (p x).toReal = 1 := by
  rw [← ENNReal.toReal_sum fun x _ ↦ p.apply_ne_top x, (tsum_eq_sum fun x hx ↦
    (p.apply_eq_zero_iff x).mpr (mt hfin.mem_toFinset.mpr hx)).symm.trans p.tsum_coe,
    ENNReal.toReal_one]

/-- Finitely supported probability mass functions have finite Rényi entropy at all orders. -/
theorem pmfRenyiEntropy_ne_top_of_finite_support {p : PMF X} (hfin : p.support.Finite)
    (α : ℝ≥0∞) : pmfRenyiEntropy α p ≠ ∞ :=
  ne_top_of_le_ne_top (by dsimp only; rw [pmfRenyiEntropy_zero,
    pmfHartleyEntropy_eq_ofReal_of_finite hfin]; exact ENNReal.ofReal_ne_top)
    (pmfRenyiEntropy_anti p (zero_le : 0 ≤ α))

/-- Reconstruction `pmfRenyiEntropy α p = ENNReal.ofReal (pmfRenyiEntropyReal α p)`. -/
theorem pmfRenyiEntropy_eq_ofReal_pmfRenyiEntropyReal_of_finite_support {p : PMF X}
    (hfin : p.support.Finite) (α : ℝ≥0∞) :
    pmfRenyiEntropy α p = ENNReal.ofReal (pmfRenyiEntropyReal α p) :=
  (ENNReal.ofReal_toReal (pmfRenyiEntropy_ne_top_of_finite_support hfin α)).symm

/-- For finitely supported `p`, $H_0(p) = \log |\mathrm{supp}(p)|$. -/
theorem pmfRenyiEntropyReal_zero_of_finite {p : PMF X} (hfin : p.support.Finite) :
    pmfRenyiEntropyReal 0 p = Real.log p.support.ncard := by
  rw [pmfRenyiEntropyReal_def, pmfRenyiEntropy_zero, pmfHartleyEntropy_eq_ofReal_of_finite hfin,
    ENNReal.toReal_ofReal (Real.log_nonneg (Nat.one_le_cast.mpr
      ((Set.ncard_pos hfin).mpr p.support_nonempty)))]

/-- For finitely supported `p`, $H_1(p) = \sum_{x \in \mathrm{supp}(p)} -p(x) \log p(x)$. -/
theorem pmfRenyiEntropyReal_one_of_finite {p : PMF X} (hfin : p.support.Finite) :
    pmfRenyiEntropyReal 1 p = ∑ x ∈ hfin.toFinset, -(p x).toReal * Real.log (p x).toReal := by
  have hnn : ∀ x : X, 0 ≤ -(p x).toReal * Real.log (p x).toReal := fun x ↦ by
    nlinarith [ENNReal.toReal_nonneg (a := p x), Real.log_nonpos ENNReal.toReal_nonneg
      (ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x))]
  rw [pmfRenyiEntropyReal_def, pmfRenyiEntropy_one, pmfShannonEntropy_def, tsum_eq_sum fun x hx ↦ by
    rw [(p.apply_eq_zero_iff x).mpr (mt hfin.mem_toFinset.mpr hx)]; simp]
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hnn x,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun x _ ↦ hnn x)]

/-- Unconditional min-entropy formula $H_\infty(p) = -\log(\sup_{x \in X} p(x))$. -/
theorem pmfRenyiEntropyReal_top (p : PMF X) :
    pmfRenyiEntropyReal ∞ p = -Real.log (⨆ x, (p x).toReal) := by
  obtain ⟨a, ha⟩ := p.support_nonempty; have _ : Nonempty X := ⟨a⟩
  have hpos : 0 < ⨆ x, p x := ((p.apply_pos_iff a).mpr ha).trans_le (le_iSup (fun x ↦ p x) a)
  have hle1 : ⨆ x, p x ≤ 1 := iSup_le p.coe_le_one
  have htop : ⨆ x, p x ≠ ∞ := (hle1.trans_lt ENNReal.one_lt_top).ne
  have hbdd : BddAbove (Set.range fun x : X ↦ (p x).toReal) :=
    ⟨1, by rintro _ ⟨x, rfl⟩; exact ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x)⟩
  rw [pmfRenyiEntropyReal_def, pmfRenyiEntropy_top, pmfMinEntropy_def,
    ENNReal.log_pos_real hpos.ne' htop, ← EReal.coe_neg, EReal.real_coe_toENNReal,
    ENNReal.toReal_ofReal (neg_nonneg.mpr (Real.log_nonpos (ENNReal.toReal_pos hpos.ne' htop).le
      (ENNReal.toReal_mono ENNReal.one_ne_top hle1)))]
  congr 2; exact le_antisymm ((ENNReal.toReal_mono ENNReal.ofReal_ne_top (iSup_le fun x ↦
    ENNReal.ofReal_toReal (p.apply_ne_top x) ▸ ENNReal.ofReal_le_ofReal (le_ciSup hbdd x))).trans_eq
    (ENNReal.toReal_ofReal (Real.iSup_nonneg fun _ ↦ ENNReal.toReal_nonneg)))
    (ciSup_le fun x ↦ ENNReal.toReal_mono htop (le_iSup (fun y ↦ p y) x))

/-- When `p.support` is finite, $\sup_{y \in X} p(y)$ is attained on `p.support`. -/
theorem exists_mem_support_toReal_eq_iSup {p : PMF X} (hfin : p.support.Finite) :
    ∃ x ∈ p.support, (p x).toReal = ⨆ y, (p y).toReal := by
  have _ : Nonempty X := p.support_nonempty.nonempty
  obtain ⟨x, hx_mem, hx_max⟩ := hfin.toFinset.exists_max_image (fun y ↦ (p y).toReal)
    (hfin.toFinset_nonempty.mpr p.support_nonempty)
  have hbdd : BddAbove (Set.range fun y : X ↦ (p y).toReal) :=
    ⟨1, by rintro _ ⟨y, rfl⟩; exact ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one y)⟩
  refine ⟨x, hfin.mem_toFinset.mp hx_mem, le_antisymm (le_ciSup hbdd x) (ciSup_le fun y ↦ ?_)⟩
  by_cases hy : y ∈ hfin.toFinset
  · exact hx_max y hy
  · simp [(p.apply_eq_zero_iff y).mpr (mt hfin.mem_toFinset.mpr hy)]

/-- Formula $H_\alpha(p) = (1 - \alpha)^{-1} \log \sum_{x \in \mathrm{supp}(p)} p(x)^\alpha$. -/
theorem pmfRenyiEntropyReal_ofReal_of_finite {p : PMF X} (hfin : p.support.Finite)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) : pmfRenyiEntropyReal (ENNReal.ofReal α) p =
      (1 - α)⁻¹ * Real.log (∑ x ∈ hfin.toFinset, (p x).toReal ^ α) := by
  have ha1 : ENNReal.ofReal α ≠ 1 := fun h ↦ hα1 (by simpa [hα0.le] using congrArg ENNReal.toReal h)
  have hsum : ∑' x, p x ^ α = ENNReal.ofReal (∑ x ∈ hfin.toFinset, (p x).toReal ^ α) := by
    rw [tsum_eq_sum fun x hx ↦ by
      rw [(p.apply_eq_zero_iff x).mpr (mt hfin.mem_toFinset.mpr hx), ENNReal.zero_rpow_of_pos hα0]]
    rw [ENNReal.ofReal_sum_of_nonneg fun x _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hα0.le,
        ENNReal.ofReal_toReal (p.apply_ne_top x)]
  obtain ⟨a, ha_supp⟩ := p.support_nonempty
  have hZ_pos : 0 < ∑ x ∈ hfin.toFinset, (p x).toReal ^ α := ENNReal.ofReal_pos.mp <| hsum ▸
    (ENNReal.rpow_pos ((p.apply_pos_iff a).mpr ha_supp) (p.apply_ne_top a)).trans_le
      (le_tsum (fun x ↦ p x ^ α) a)
  have hEq : pmfRenyiEntropy (ENNReal.ofReal α) p =
      ENNReal.ofReal ((1 - α)⁻¹ * Real.log (∑ x ∈ hfin.toFinset, (p x).toReal ^ α)) := by
    rw [pmfRenyiEntropy_of_ne (ENNReal.ofReal_pos.mpr hα0).ne' ha1 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hα0.le, hsum, ENNReal.log_ofReal_of_pos hZ_pos, ← EReal.coe_mul,
      EReal.real_coe_toENNReal]
  refine (congrArg ENNReal.toReal hEq).trans (ENNReal.toReal_ofReal (le_of_not_gt fun hneg ↦ ?_))
  obtain ⟨b, rfl⟩ := (pmfRenyiEntropy_eq_zero_iff _ _).mp
    (hEq.trans (ENNReal.ofReal_eq_zero.mpr hneg.le))
  rw [show hfin.toFinset = {b} by ext x; simp] at hneg; simp at hneg

/-- Finite-type specialization $H_0(p) = \log |\mathrm{supp}(p)|$. -/
theorem pmfRenyiEntropyReal_zero_fintype [Finite X] (p : PMF X) :
    pmfRenyiEntropyReal 0 p = Real.log p.support.ncard :=
  pmfRenyiEntropyReal_zero_of_finite p.support.toFinite

/-- On a finite type, $H_1(p)$ agrees with `pmfShannonEntropyReal p`. -/
@[simp, grind =] theorem pmfRenyiEntropyReal_one_fintype [Fintype X] (p : PMF X) :
    pmfRenyiEntropyReal 1 p = pmfShannonEntropyReal p := by
  rw [pmfRenyiEntropyReal_def, pmfRenyiEntropy_one, toReal_pmfShannonEntropy]

/-- Finite-type formula $H_\alpha(p) = (1 - \alpha)^{-1} \log \sum_x p(x)^\alpha$. -/
theorem pmfRenyiEntropyReal_ofReal_fintype [Fintype X] {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1)
    (p : PMF X) : pmfRenyiEntropyReal (ENNReal.ofReal α) p =
      (1 - α)⁻¹ * Real.log (∑ x : X, (p x).toReal ^ α) := by
  rw [pmfRenyiEntropyReal_ofReal_of_finite p.support.toFinite hα0 hα1]
  congr 2; refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
  simp [(p.apply_eq_zero_iff x).mpr (mt p.support.toFinite.mem_toFinset.mpr hx),
    Real.zero_rpow hα0.ne']

private lemma pmf_map_apply_of_injective {f : X → Y} (hf : Function.Injective f) (p : PMF X)
    (x : X) : p.map f (f x) = p x := by
  classical exact (PMF.map_apply f p (f x)).trans <|
    (tsum_eq_single x fun x' hx' ↦ by simp [hf.ne hx'.symm]).trans (by simp)

private lemma pmf_map_apply_eq_zero_of_notMem_range {f : X → Y} (p : PMF X) {y : Y}
    (hy : y ∉ Set.range f) : p.map f y = 0 := by
  classical exact (PMF.map_apply f p y).trans <|
    (tsum_congr fun x ↦ ite_eq_right_iff.mpr fun h ↦ (hy ⟨x, h.symm⟩).elim).trans tsum_zero

/-- Extended discrete Rényi entropy is invariant under pushforward along an injective map. -/
theorem pmfRenyiEntropy_map_of_injective {f : X → Y} (hf : Function.Injective f) (α : ℝ≥0∞)
    (p : PMF X) : pmfRenyiEntropy α (p.map f) = pmfRenyiEntropy α p := by
  have htsum : ∀ Φ : Y → ℝ≥0∞, (∀ y ∉ Set.range f, Φ y = 0) → ∑' y, Φ y = ∑' x, Φ (f x) :=
    fun Φ h0 ↦ (tsum_subtype_eq_of_support_subset
      (fun y hy ↦ by_contra fun hnr ↦ hy (h0 y hnr))).symm.trans (tsum_range Φ hf)
  by_cases h0 : α = 0
  · simp only [h0, pmfRenyiEntropy_zero, pmfHartleyEntropy_def, PMF.support_map, hf.encard_image]
  by_cases h1 : α = 1
  · rw [h1, pmfRenyiEntropy_one, pmfRenyiEntropy_one, pmfShannonEntropy_def, pmfShannonEntropy_def,
      htsum _ fun y hy ↦ by simp [pmf_map_apply_eq_zero_of_notMem_range p hy]]
    simp_rw [pmf_map_apply_of_injective hf]
  by_cases htop : α = ∞
  · have hiSup : (⨆ y, p.map f y) = ⨆ x, p x := le_antisymm
      (iSup_le fun y ↦ by
        by_cases hy : y ∈ Set.range f
        · rcases hy with ⟨x, rfl⟩
          exact (pmf_map_apply_of_injective hf p x).le.trans (le_iSup (fun z ↦ p z) x)
        · simp [pmf_map_apply_eq_zero_of_notMem_range p hy])
      (iSup_le fun x ↦ (pmf_map_apply_of_injective hf p x).symm.le.trans
        (le_iSup (fun y ↦ p.map f y) (f x)))
    rw [htop, pmfRenyiEntropy_top, pmfRenyiEntropy_top, pmfMinEntropy_def, pmfMinEntropy_def, hiSup]
  rw [pmfRenyiEntropy_of_ne h0 h1 htop, pmfRenyiEntropy_of_ne h0 h1 htop]; congr 3
  rw [htsum _ fun y hy ↦ by simp [pmf_map_apply_eq_zero_of_notMem_range p hy,
    ENNReal.zero_rpow_of_pos (ENNReal.toReal_pos h0 htop)]]
  simp_rw [pmf_map_apply_of_injective hf]

/-- Real-valued discrete Rényi entropy is invariant under pushforward along an injective map. -/
theorem pmfRenyiEntropyReal_map_of_injective {f : X → Y} (hf : Function.Injective f) (α : ℝ≥0∞)
    (p : PMF X) : pmfRenyiEntropyReal α (p.map f) = pmfRenyiEntropyReal α p :=
  congrArg ENNReal.toReal (pmfRenyiEntropy_map_of_injective hf α p)

/-- Order antotonicity of real-valued Rényi entropy for finitely supported distributions. -/
theorem pmfRenyiEntropyReal_anti_of_finite {p : PMF X} (hfin : p.support.Finite) :
    Antitone (fun α : ℝ≥0∞ ↦ pmfRenyiEntropyReal α p) := fun α _ hαβ ↦
  ENNReal.toReal_mono (pmfRenyiEntropy_ne_top_of_finite_support hfin α) (pmfRenyiEntropy_anti p hαβ)
end RealEvaluationsAndInvariance
section SupercriticalAndBoundaryLimits
variable {X : Type*}

private lemma tsum_rpow_le_rpow_div {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (p : PMF X) :
    ∑' x, p x ^ b ≤ (∑' x, p x ^ a) ^ (b / a) := by
  let Sa : ℝ≥0∞ := ∑' x, p x ^ a
  have hpoint : ∀ x : X, p x ^ b ≤ p x ^ a * Sa ^ ((b - a) / a) := fun x ↦ by
    by_cases hx : p x = 0
    · simp [hx, ENNReal.zero_rpow_of_pos (ha.trans_le hab)]
    · have hpow : p x ^ (b - a) ≤ Sa ^ ((b - a) / a) := by
        conv_lhs => rw [show b - a = a * ((b - a) / a) by field_simp [ha.ne'], ENNReal.rpow_mul]
        exact ENNReal.rpow_le_rpow (le_tsum (fun y ↦ p y ^ a) x)
          (div_nonneg (sub_nonneg.mpr hab) ha.le)
      calc p x ^ b = p x ^ a * p x ^ (b - a) := by
            rw [← ENNReal.rpow_add a (b - a) hx (p.apply_ne_top x), add_sub_cancel]
        _ ≤ p x ^ a * Sa ^ ((b - a) / a) := mul_le_mul_of_nonneg_left hpow zero_le
  obtain ⟨x₀, hx₀⟩ := p.support_nonempty
  have hSa_pos : 0 < Sa := (ENNReal.rpow_pos ((p.apply_pos_iff x₀).mpr hx₀)
    (p.apply_ne_top x₀)).trans_le (le_tsum (fun y ↦ p y ^ a) x₀)
  by_cases hSa_top : Sa = ∞
  · rw [show (∑' x, p x ^ a) = ∞ from hSa_top,
      ENNReal.top_rpow_of_pos (div_pos (ha.trans_le hab) ha)]; exact le_top
  calc ∑' x, p x ^ b ≤ ∑' x, p x ^ a * Sa ^ ((b - a) / a) := tsum_le_tsum hpoint
    _ = Sa ^ (1 + (b - a) / a) := by
        rw [ENNReal.tsum_mul_right, ENNReal.rpow_add 1 _ hSa_pos.ne' hSa_top, ENNReal.rpow_one]
    _ = Sa ^ (b / a) := by congr 1; field_simp [ha.ne']; ring

private lemma renyiReal_ofReal_le_div_mul {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) (p : PMF X) :
    pmfRenyiEntropyReal (ENNReal.ofReal a) p ≤
      ((1 - 1 / b) / (1 - 1 / a)) * pmfRenyiEntropyReal (ENNReal.ofReal b) p := by
  have ha0 := zero_lt_one.trans ha; have hb := ha.trans_le hab; have hb0 := zero_lt_one.trans hb
  obtain ⟨x₀, hx₀⟩ := p.support_nonempty
  have hsum : ∀ {r : ℝ}, 1 < r → 0 < ∑' x, p x ^ r ∧ ∑' x, p x ^ r ≤ 1 := fun {r} hr ↦
    ⟨(ENNReal.rpow_pos ((p.apply_pos_iff x₀).mpr hx₀) (p.apply_ne_top x₀)).trans_le
      (le_tsum (fun y ↦ p y ^ r) x₀), (tsum_le_tsum fun x ↦ by
        simpa using ENNReal.rpow_le_rpow_of_exponent_ge (p.coe_le_one x) hr.le).trans_eq p.tsum_coe⟩
  have hval : ∀ {r : ℝ}, 1 < r → pmfRenyiEntropyReal (ENNReal.ofReal r) p =
      (1 - r)⁻¹ * Real.log (∑' x, p x ^ r).toReal := fun {r} hr ↦ by
    obtain ⟨hpos, hle1⟩ := hsum hr; have hr0 := zero_lt_one.trans hr
    have htop := (hle1.trans_lt ENNReal.one_lt_top).ne
    rw [pmfRenyiEntropyReal_def, pmfRenyiEntropy_of_ne (ENNReal.ofReal_pos.mpr hr0).ne'
      (ENNReal.one_lt_ofReal.mpr hr).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr0.le,
      ENNReal.log_pos_real hpos.ne' htop, ← EReal.coe_mul, EReal.real_coe_toENNReal,
      ENNReal.toReal_ofReal (mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (sub_nonpos.mpr hr.le))
        (Real.log_nonpos (ENNReal.toReal_pos hpos.ne' htop).le
          (ENNReal.toReal_mono ENNReal.one_ne_top hle1)))]
  have hSa_top := ((hsum ha).2.trans_lt ENNReal.one_lt_top).ne
  have hSb_top := ((hsum hb).2.trans_lt ENNReal.one_lt_top).ne
  have hm := ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (div_nonneg hb0.le ha0.le) hSa_top)
    (tsum_rpow_le_rpow_div ha0 hab p)
  rw [← ENNReal.toReal_rpow] at hm
  have hlog : Real.log (∑' x, p x ^ b).toReal ≤ (b / a) * Real.log (∑' x, p x ^ a).toReal := by
    rw [← Real.log_rpow (ENNReal.toReal_pos (hsum ha).1.ne' hSa_top)]
    exact Real.log_le_log (ENNReal.toReal_pos (hsum hb).1.ne' hSb_top) hm
  have hlog2 := mul_le_mul_of_nonneg_left hlog (div_nonneg ha0.le hb0.le)
  rw [show (a / b) * ((b / a) * Real.log (∑' x, p x ^ a).toReal) =
    Real.log (∑' x, p x ^ a).toReal by field_simp [ha0.ne', hb0.ne']] at hlog2
  rw [hval ha, hval hb]
  calc (1 - a)⁻¹ * Real.log (∑' x, p x ^ a).toReal
    _ = -Real.log (∑' x, p x ^ a).toReal / (a - 1) := by
        field_simp [(sub_pos.mpr ha).ne', (show 1 - a ≠ 0 by linarith)]; ring
    _ ≤ -((a / b) * Real.log (∑' x, p x ^ b).toReal) / (a - 1) :=
        div_le_div_of_nonneg_right (neg_le_neg hlog2) (sub_pos.mpr ha).le
    _ = ((1 - 1 / b) / (1 - 1 / a)) * ((1 - b)⁻¹ * Real.log (∑' x, p x ^ b).toReal) := by
        field_simp [ha0.ne', hb0.ne', (sub_pos.mpr ha).ne', (sub_pos.mpr hb).ne',
          (show 1 - 1 / a ≠ 0 by rw [one_div, sub_ne_zero]; exact (inv_lt_one_of_one_lt₀ ha).ne'),
          (show 1 - b ≠ 0 by linarith)]; ring

/-- **Supercritical multiplicative Rényi comparison**: for $1 < \alpha \le \beta \le \infty$
($\alpha < \infty$), $H_\alpha(p) \le \frac{1 - 1/\beta}{1 - 1/\alpha} H_\beta(p)$. -/
theorem pmfRenyiEntropy_le_div_mul_pmfRenyiEntropy {α β : ℝ≥0∞} (hα : 1 < α) (hαtop : α ≠ ∞)
    (hαβ : α ≤ β) (p : PMF X) : pmfRenyiEntropy α p ≤
      ENNReal.ofReal ((1 - (β⁻¹).toReal) / (1 - (α⁻¹).toReal)) * pmfRenyiEntropy β p := by
  have ha : 1 < α.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hαtop).mpr hα
  by_cases hbtop : β = ∞
  · subst hbtop
    rw [ENNReal.inv_top, ENNReal.toReal_zero, sub_zero, ENNReal.toReal_inv, pmfRenyiEntropy_top,
      show 1 / (1 - α.toReal⁻¹) = α.toReal / (α.toReal - 1) by
        field_simp [(zero_lt_one.trans ha).ne', (sub_pos.mpr ha).ne']]
    simpa [ENNReal.ofReal_toReal hαtop] using pmfRenyiEntropy_ofReal_le_mul_pmfMinEntropy ha p
  · have hb : 1 < β.toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hbtop).mpr (hα.trans_le hαβ)
    rw [← ENNReal.ofReal_toReal (pmfRenyiEntropy_ne_top_of_one_lt hα p),
      ← ENNReal.ofReal_toReal (pmfRenyiEntropy_ne_top_of_one_lt (hα.trans_le hαβ) p),
      ENNReal.toReal_inv, ENNReal.toReal_inv, ← one_div, ← one_div, ← ENNReal.ofReal_mul
        (div_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hb.le (zero_lt_one.trans hb).le))
          (sub_nonneg.mpr (div_le_one_of_le₀ ha.le (zero_lt_one.trans ha).le)))]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa [pmfRenyiEntropyReal_def, ENNReal.ofReal_toReal hαtop,
      ENNReal.ofReal_toReal hbtop] using
      renyiReal_ofReal_le_div_mul ha ((ENNReal.toReal_le_toReal hαtop hbtop).mpr hαβ) p

/-- Supercritical comparison $H_\alpha(p) \le \frac{1 - 1/\beta}{1 - 1/\alpha} H_\beta(p)$. -/
theorem pmfRenyiEntropyReal_ofReal_le_div_mul {α β : ℝ} (hα : 1 < α) (hαβ : α < β) (p : PMF X) :
    pmfRenyiEntropyReal (ENNReal.ofReal α) p ≤
      ((1 - 1 / β) / (1 - 1 / α)) * pmfRenyiEntropyReal (ENNReal.ofReal β) p :=
  renyiReal_ofReal_le_div_mul hα hαβ.le p

/-- Supercritical min-entropy bound $H_\alpha(p) \le \frac{\alpha}{\alpha - 1} H_\infty(p)$. -/
theorem pmfRenyiEntropyReal_ofReal_le_mul_top {α : ℝ} (hα : 1 < α) (p : PMF X) :
    pmfRenyiEntropyReal (ENNReal.ofReal α) p ≤ (α / (α - 1)) * pmfRenyiEntropyReal ∞ p := by
  have htr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (pmfMinEntropy_ne_top p))
    (pmfRenyiEntropy_ofReal_le_mul_pmfMinEntropy hα p)
  rwa [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg (zero_lt_one.trans hα).le (sub_pos.mpr hα).le),
    ← pmfRenyiEntropy_top, ← pmfRenyiEntropyReal_def, ← pmfRenyiEntropyReal_def] at htr

private lemma hasDerivAt_sum_support_rpow {p : PMF X} (hfin : p.support.Finite) (α₀ : ℝ) :
    HasDerivAt (fun α : ℝ ↦ ∑ x ∈ hfin.toFinset, (p x).toReal ^ α)
      (∑ x ∈ hfin.toFinset, (p x).toReal ^ α₀ * Real.log (p x).toReal) α₀ :=
  HasDerivAt.fun_sum fun x hx ↦ by
    simpa using ((hasDerivAt_id α₀).hasFDerivAt.const_rpow
      (ENNReal.toReal_pos ((p.mem_support_iff x).mp (hfin.mem_toFinset.mp hx))
        (p.apply_ne_top x))).hasDerivAt

/-- Right-hand boundary limit $\lim_{\alpha \to 0^+} H_\alpha(p) = H_0(p)$ on finite support. -/
theorem tendsto_pmfRenyiEntropyReal_nhdsGT_zero {p : PMF X} (hfin : p.support.Finite) :
    Tendsto (fun α : ℝ ↦ pmfRenyiEntropyReal (ENNReal.ofReal α) p)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (pmfRenyiEntropyReal 0 p)) := by
  have hpos : 0 < (p.support.ncard : ℝ) :=
    Nat.cast_pos.mpr ((Set.ncard_pos hfin).mpr p.support_nonempty)
  have hZ : Tendsto (fun α : ℝ ↦ ∑ x ∈ hfin.toFinset, (p x).toReal ^ α) (nhds 0)
      (nhds (p.support.ncard : ℝ)) := by
    simpa [← Set.ncard_coe_finset] using (hasDerivAt_sum_support_rpow hfin 0).continuousAt.tendsto
  have hinv : Tendsto (fun α : ℝ ↦ (1 - α)⁻¹) (nhds 0) (nhds 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_id).inv₀
      (show (1 : ℝ) - 0 ≠ 0 by norm_num)
  refine ((pmfRenyiEntropyReal_zero_of_finite hfin ▸ one_mul (Real.log p.support.ncard) ▸
    hinv.mul ((Real.continuousAt_log hpos.ne').tendsto.comp hZ)).mono_left
      nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α hα
    using (pmfRenyiEntropyReal_ofReal_of_finite hfin hα.1 hα.2.ne).symm

/-- Punctured boundary limit $\lim_{\alpha \to 1} H_\alpha(p) = H_1(p)$ on finite support. -/
theorem tendsto_pmfRenyiEntropyReal_nhdsNE_one {p : PMF X} (hfin : p.support.Finite) :
    Tendsto (fun α : ℝ ↦ pmfRenyiEntropyReal (ENNReal.ofReal α) p)
      (nhdsWithin 1 {1}ᶜ) (nhds (pmfRenyiEntropyReal 1 p)) := by
  let Z : ℝ → ℝ := fun α ↦ ∑ x ∈ hfin.toFinset, (p x).toReal ^ α
  have hZ1 : Z 1 = 1 := by simp [Z, sum_toReal_support_eq_one hfin]
  have hslope := (show HasDerivAt (fun α ↦ Real.log (Z α))
      (∑ x ∈ hfin.toFinset, (p x).toReal * Real.log (p x).toReal) 1 by
    simpa [Z, sum_toReal_support_eq_one hfin] using (hasDerivAt_sum_support_rpow hfin 1).log
      (by simp [sum_toReal_support_eq_one hfin])).tendsto_slope.neg
  have hlim : Tendsto (fun α : ℝ ↦ (1 - α)⁻¹ * Real.log (Z α))
      (nhdsWithin 1 {1}ᶜ) (nhds (pmfRenyiEntropyReal 1 p)) := by
    rw [pmfRenyiEntropyReal_one_of_finite hfin, show (∑ x ∈ hfin.toFinset, -(p x).toReal *
      Real.log (p x).toReal) = -(∑ x ∈ hfin.toFinset, (p x).toReal * Real.log (p x).toReal)
      by simp [neg_mul]]
    refine hslope.congr' ?_; filter_upwards [self_mem_nhdsWithin] with α _hα
    rw [slope_def_field, hZ1, Real.log_one, sub_zero, show 1 - α = -(α - 1) by ring, inv_neg,
      div_eq_inv_mul, neg_mul]
  exact hlim.congr' <| by
    filter_upwards [Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one))
      self_mem_nhdsWithin] with α hα
      using (pmfRenyiEntropyReal_ofReal_of_finite hfin hα.1 hα.2).symm

/-- Unconditional boundary limit $\lim_{\alpha \to \infty} H_\alpha(p) = H_\infty(p)$. -/
theorem tendsto_pmfRenyiEntropyReal_atTop (p : PMF X) :
    Tendsto (fun α : ℝ ↦ pmfRenyiEntropyReal (ENNReal.ofReal α) p)
      atTop (nhds (pmfRenyiEntropyReal ∞ p)) := by
  have h2 : Tendsto (fun α : ℝ ↦ α / (α - 1)) atTop (nhds 1) :=
    (show Tendsto (fun α : ℝ ↦ (1 - α⁻¹)⁻¹) atTop (nhds 1) by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero).inv₀
        (show (1 : ℝ) - 0 ≠ 0 by norm_num)).congr' <| by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
      field_simp [(zero_lt_one.trans hα).ne', (sub_pos.mpr hα).ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using h2.mul_const (pmfRenyiEntropyReal ∞ p)) ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
    simpa [pmfRenyiEntropyReal_def] using ENNReal.toReal_mono
      (pmfRenyiEntropy_ne_top_of_one_lt (ENNReal.one_lt_ofReal.mpr hα) p)
      (pmfMinEntropy_le_pmfRenyiEntropy_ofReal hα p)
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
      using pmfRenyiEntropyReal_ofReal_le_mul_top hα p
end SupercriticalAndBoundaryLimits
section SubcriticalBernoulli
/-- Binary Bernoulli `PMF Bool` with parameter `q` clamped to `[0, 1]`. -/
def bernoulliPMF (q : ℝ) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ if b then ENNReal.ofReal (min (max q 0) 1)
    else 1 - ENNReal.ofReal (min (max q 0) 1)) (by simp)

lemma bernoulliPMF_def (q : ℝ) : bernoulliPMF q =
    PMF.ofFintype (fun b : Bool ↦ if b then ENNReal.ofReal (min (max q 0) 1)
      else 1 - ENNReal.ofReal (min (max q 0) 1)) (by simp) := rfl

@[simp, grind =] theorem bernoulliPMF_apply_true {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    bernoulliPMF q true = ENNReal.ofReal q := by
  simp [bernoulliPMF, max_eq_left hq0, min_eq_left hq1]

@[simp, grind =] theorem bernoulliPMF_apply_false {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    bernoulliPMF q false = ENNReal.ofReal (1 - q) := by
  simp [bernoulliPMF, max_eq_left hq0, min_eq_left hq1, ENNReal.ofReal_sub 1 hq0]

/-- For `q ∈ (0, 1)`, `bernoulliPMF q` has full support `Set.univ` on `Bool`. -/
theorem support_bernoulliPMF {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (bernoulliPMF q).support = Set.univ := by
  ext b; cases b <;> simp [PMF.mem_support_iff, bernoulliPMF_apply_false hq0.le hq1.le,
    bernoulliPMF_apply_true hq0.le hq1.le, hq0, hq1]

/-- For every `q ∈ (0, 1)`, $H_0(\mathrm{Bern}(q)) = \log 2$. -/
theorem pmfRenyiEntropyReal_zero_bernoulliPMF {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    pmfRenyiEntropyReal 0 (bernoulliPMF q) = Real.log 2 := by
  rw [pmfRenyiEntropyReal_zero_fintype, support_bernoulliPMF hq0 hq1, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_bool]; norm_num

/-- Limit $\lim_{q \to 0^+} H_0(\mathrm{Bern}(q)) = \log 2$. -/
theorem tendsto_pmfRenyiEntropyReal_zero_bernoulliPMF :
    Tendsto (fun q : ℝ ↦ pmfRenyiEntropyReal 0 (bernoulliPMF q))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log 2)) := tendsto_const_nhds.congr' <| by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with q hq
    using (pmfRenyiEntropyReal_zero_bernoulliPMF hq.1 hq.2).symm

private lemma tendsto_rpow_nhdsGT_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun q : ℝ ↦ q ^ r) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  simpa [Real.zero_rpow hr.ne'] using (Real.continuousAt_rpow_const 0 r
    (Or.inr hr.le)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))

private lemma bernoulliPMF_ofReal_eq_and_le {α q : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    pmfRenyiEntropyReal (ENNReal.ofReal α) (bernoulliPMF q) =
        (1 - α)⁻¹ * Real.log (q ^ α + (1 - q) ^ α) ∧
      pmfRenyiEntropyReal (ENNReal.ofReal α) (bernoulliPMF q) ≤ q ^ α / (1 - α) := by
  have heq : pmfRenyiEntropyReal (ENNReal.ofReal α) (bernoulliPMF q) =
      (1 - α)⁻¹ * Real.log (q ^ α + (1 - q) ^ α) := by
    rw [pmfRenyiEntropyReal_ofReal_fintype hα0 hα1.ne (bernoulliPMF q), Fintype.sum_bool,
      bernoulliPMF_apply_true hq0.le hq1.le, bernoulliPMF_apply_false hq0.le hq1.le,
      ENNReal.toReal_ofReal hq0.le, ENNReal.toReal_ofReal (sub_pos.mpr hq1).le]
  have h1q_le := Real.rpow_le_one (sub_pos.mpr hq1).le (sub_lt_self 1 hq0).le hα0.le
  have hlog_le : Real.log (q ^ α + (1 - q) ^ α) ≤ q ^ α := (Real.log_le_sub_one_of_pos
    (add_pos (Real.rpow_pos_of_pos hq0 α) (Real.rpow_pos_of_pos (sub_pos.mpr hq1) α))).trans
    (by linarith)
  exact ⟨heq, heq ▸ (div_eq_inv_mul (q ^ α) (1 - α)).symm ▸
    mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr (sub_pos.mpr hα1).le)⟩

/-- Subcritical Bernoulli asymptotic ($0 < \alpha < 1$):
$\lim_{q \to 0^+} \frac{H_\alpha(\mathrm{Bern}(q))}{q^\alpha / (1 - \alpha)} = 1$. -/
theorem tendsto_pmfRenyiEntropyReal_ofReal_bernoulliPMF_div {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun q : ℝ ↦ pmfRenyiEntropyReal (ENNReal.ofReal α) (bernoulliPMF q) /
      (q ^ α / (1 - α))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hlow : Tendsto (fun q : ℝ ↦ (1 - q ^ (1 - α)) / (q ^ α + 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hd := ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_rpow_nhdsGT_zero (sub_pos.mpr hα1))).div
      ((tendsto_rpow_nhdsGT_zero hα0).add (tendsto_const_nhds (x := (1 : ℝ))))
      (show (0 : ℝ) + 1 ≠ 0 by norm_num)
    rwa [sub_zero, zero_add, div_one] at hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with q hq
    have hqa_pos : 0 < q ^ α := Real.rpow_pos_of_pos hq.1 α
    have h1q_ge : 1 - q ≤ (1 - q) ^ α := by
      simpa using Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr hq.2) (sub_lt_self 1 hq.1).le hα1.le
    have h1q_le := Real.rpow_le_one (sub_pos.mpr hq.2).le (sub_lt_self 1 hq.1).le hα0.le
    have hx_pos := add_pos hqa_pos (Real.rpow_pos_of_pos (sub_pos.mpr hq.2) α)
    have hxq : q < q ^ α := by simpa using Real.rpow_lt_rpow_of_exponent_gt hq.1 hq.2 hα1
    have hlog_ge : (q ^ α - q) / (q ^ α + 1) ≤ Real.log (q ^ α + (1 - q) ^ α) :=
      (div_le_div₀ (by linarith) (by linarith) hx_pos (by linarith)).trans <|
        (show (q ^ α + (1 - q) ^ α - 1) / (q ^ α + (1 - q) ^ α) =
          1 - (q ^ α + (1 - q) ^ α)⁻¹ by field_simp [hx_pos.ne']).le.trans
          (Real.one_sub_inv_le_log_of_pos hx_pos)
    rw [(bernoulliPMF_ofReal_eq_and_le hα0 hα1 hq.1 hq.2).1]
    have hpow : q / q ^ α = q ^ (1 - α) := by rw [Real.rpow_sub hq.1, Real.rpow_one]
    calc (1 - q ^ (1 - α)) / (q ^ α + 1)
      _ = ((q ^ α - q) / (q ^ α + 1)) / q ^ α := by rw [← hpow]; field_simp [hq.1.ne', hqa_pos.ne']
      _ ≤ Real.log (q ^ α + (1 - q) ^ α) / q ^ α := div_le_div_of_nonneg_right hlog_ge hqa_pos.le
      _ = (1 - α)⁻¹ * Real.log (q ^ α + (1 - q) ^ α) / (q ^ α / (1 - α)) := by
          field_simp [(sub_pos.mpr hα1).ne', hqa_pos.ne']
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with q hq
    exact (div_le_one (div_pos (Real.rpow_pos_of_pos hq.1 α) (sub_pos.mpr hα1))).mpr
      (bernoulliPMF_ofReal_eq_and_le hα0 hα1 hq.1 hq.2).2

/-- Critical Shannon Bernoulli asymptotic ($\alpha = 1$):
$\lim_{q \to 0^+} \frac{H_1(\mathrm{Bern}(q))}{q \log(1/q)} = 1$. -/
theorem tendsto_pmfRenyiEntropyReal_one_bernoulliPMF_div :
    Tendsto (fun q : ℝ ↦ pmfRenyiEntropyReal 1 (bernoulliPMF q) / (q * Real.log (1 / q)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have h1eq : ∀ {q : ℝ}, 0 < q → q < 1 → pmfRenyiEntropyReal 1 (bernoulliPMF q) =
      -q * Real.log q - (1 - q) * Real.log (1 - q) := fun hq0 hq1 ↦ by
    rw [pmfRenyiEntropyReal_def, pmfRenyiEntropy_one_bool,
      bernoulliPMF_apply_true hq0.le hq1.le, ENNReal.toReal_ofReal hq0.le,
      ENNReal.toReal_ofReal (Real.binEntropy_nonneg hq0.le hq1.le),
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]; ring
  have hup : Tendsto (fun q : ℝ ↦ 1 + (-Real.log q)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_inv_atTop_zero.comp (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with q hq
    have hden_pos : 0 < q * Real.log (1 / q) :=
      mul_pos hq.1 (by rw [one_div, Real.log_inv]; linarith [Real.log_neg hq.1 hq.2])
    rw [h1eq hq.1 hq.2, one_le_div hden_pos, one_div, Real.log_inv]
    nlinarith [sub_pos.mpr hq.2, Real.log_nonpos (sub_pos.mpr hq.2).le (sub_lt_self 1 hq.1).le]
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with q hq
    have h1q_pos := sub_pos.mpr hq.2; have hlog_neg := Real.log_neg hq.1 hq.2
    have hterm_le : -(1 - q) * Real.log (1 - q) ≤ q := by
      have h := mul_le_mul_of_nonpos_left (Real.one_sub_inv_le_log_of_pos h1q_pos)
        (neg_nonpos.mpr h1q_pos.le)
      rwa [show -(1 - q) * (1 - (1 - q)⁻¹) = q by field_simp [h1q_pos.ne']; ring] at h
    rw [h1eq hq.1 hq.2, one_div, Real.log_inv, div_le_iff₀ (mul_pos hq.1 (neg_pos.mpr hlog_neg))]
    linarith [show (1 + (-Real.log q)⁻¹) * (q * -Real.log q) = -q * Real.log q + q by
      field_simp [hlog_neg.ne]; ring]

/-- **Failure of universal multiplicative Rényi comparisons below critical order $1$**. -/
theorem not_exists_const_pmfRenyiEntropyReal_le_of_lt_of_le_one {α β : ℝ≥0∞}
    (hαβ : α < β) (hβ : β ≤ 1) :
    ¬ ∃ C : ℝ, ∀ p : PMF Bool, pmfRenyiEntropyReal α p ≤ C * pmfRenyiEntropyReal β p := by
  have hbtop := (hβ.trans_lt ENNReal.one_lt_top).ne
  have hatop := ((hαβ.trans_le hβ).trans ENNReal.one_lt_top).ne
  have huv := (ENNReal.toReal_lt_toReal hatop hbtop).mpr hαβ
  have hu0 : 0 ≤ α.toReal := ENNReal.toReal_nonneg
  have hv1 : β.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hβ
  let a : ℝ := (2 * α.toReal + β.toReal) / 3; let b : ℝ := (α.toReal + 2 * β.toReal) / 3
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a, b]; linarith
  have hb_lt1 : b < 1 := by dsimp [b]; linarith
  have hαa : α ≤ ENNReal.ofReal a :=
    ENNReal.ofReal_toReal hatop ▸ ENNReal.ofReal_le_ofReal (by dsimp [a]; linarith)
  have hbβ : ENNReal.ofReal b ≤ β :=
    ENNReal.ofReal_toReal hbtop ▸ ENNReal.ofReal_le_ofReal (by dsimp [b]; linarith)
  rintro ⟨C, hC⟩; let M : ℝ := max C 0
  have hHa := tendsto_pmfRenyiEntropyReal_ofReal_bernoulliPMF_div ha_pos (hab.trans hb_lt1)
  have hrhs : Tendsto (fun q : ℝ ↦ M * ((1 - a) / (1 - b)) * q ^ (b - a))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (tendsto_rpow_nhdsGT_zero (sub_pos.mpr hab)).const_mul (M * ((1 - a) / (1 - b)))
  refine absurd (le_of_tendsto_of_tendsto hHa hrhs ?_) (by norm_num)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with q hq
  have hanti := pmfRenyiEntropyReal_anti_of_finite (bernoulliPMF q).support.toFinite
  have hHb_le := (bernoulliPMF_ofReal_eq_and_le (ha_pos.trans hab) hb_lt1 hq.1 hq.2).2
  have hle := (hanti hαa).trans (((hC (bernoulliPMF q)).trans
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (pmfRenyiEntropyReal_nonneg β _))).trans
    (mul_le_mul_of_nonneg_left ((hanti hbβ).trans hHb_le) (le_max_right C 0)))
  have hqa : 0 < q ^ a := Real.rpow_pos_of_pos hq.1 a
  refine (div_le_div_of_nonneg_right hle
    (div_pos hqa (sub_pos.mpr (hab.trans hb_lt1))).le).trans_eq ?_
  dsimp only [M]; rw [show q ^ b = q ^ a * q ^ (b - a) by rw [← Real.rpow_add hq.1, add_sub_cancel]]
  field_simp [hqa.ne', (sub_pos.mpr (hab.trans hb_lt1)).ne', (sub_pos.mpr hb_lt1).ne']
end SubcriticalBernoulli
section RandomVariableRenyiEntropy
variable {Ω E F : Type*} [MeasurableSpace Ω]
/-- Extended discrete Rényi entropy of `Y : Ω → E` into an arbitrary codomain `E` under `ℙ`. -/
def renyiEntropyRV (α : ℝ≥0∞) (Y : Ω → E) (ℙ : Measure Ω) : ℝ≥0∞ :=
  @dite _ (HasSum (fun y : E ↦ ℙ {ω | Y ω = y}) 1) (Classical.propDecidable _)
    (fun h ↦ pmfRenyiEntropy α ⟨fun y ↦ ℙ {ω | Y ω = y}, h⟩) (fun _ ↦ 0)

lemma renyiEntropyRV_def (α : ℝ≥0∞) (Y : Ω → E) (ℙ : Measure Ω) : renyiEntropyRV α Y ℙ =
    @dite _ (HasSum (fun y : E ↦ ℙ {ω | Y ω = y}) 1) (Classical.propDecidable _)
      (fun h ↦ pmfRenyiEntropy α ⟨fun y ↦ ℙ {ω | Y ω = y}, h⟩) (fun _ ↦ 0) := rfl

/-- Real-valued discrete Rényi entropy of `Y : Ω → E` under `ℙ`. -/
def renyiEntropyRVReal (α : ℝ≥0∞) (Y : Ω → E) (ℙ : Measure Ω) : ℝ := (renyiEntropyRV α Y ℙ).toReal

lemma renyiEntropyRVReal_def (α : ℝ≥0∞) (Y : Ω → E) (ℙ : Measure Ω) :
    renyiEntropyRVReal α Y ℙ = (renyiEntropyRV α Y ℙ).toReal := rfl

/-- Evaluation of `renyiEntropyRV` when the fiber measures sum to `1`. -/
theorem renyiEntropyRV_of_hasSum (α : ℝ≥0∞) {Y : Ω → E} {ℙ : Measure Ω}
    (h : HasSum (fun y : E ↦ ℙ {ω | Y ω = y}) 1) :
    renyiEntropyRV α Y ℙ = pmfRenyiEntropy α (⟨fun y ↦ ℙ {ω | Y ω = y}, h⟩ : PMF E) := by
  rw [renyiEntropyRV_def, dite_eq_left_of_eq_true (eq_true h)]

/-- Evaluation of `renyiEntropyRVReal` when the fiber measures sum to `1`. -/
theorem renyiEntropyRVReal_of_hasSum (α : ℝ≥0∞) {Y : Ω → E} {ℙ : Measure Ω}
    (h : HasSum (fun y : E ↦ ℙ {ω | Y ω = y}) 1) :
    renyiEntropyRVReal α Y ℙ = pmfRenyiEntropyReal α (⟨fun y ↦ ℙ {ω | Y ω = y}, h⟩ : PMF E) := by
  rw [renyiEntropyRVReal_def, renyiEntropyRV_of_hasSum α h]; rfl

/-- Finite-range fiber summability and support containment for `Y : Ω → E` under `ℙ`. -/
theorem hasSum_measure_fiber_of_ae_mem_finset {Y : Ω → E} {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] (hmeas : ∀ y : E, MeasurableSet {ω | Y ω = y})
    {S : Finset E} (hS : ℙ {ω | Y ω ∈ S} = 1) :
    HasSum (fun y : E ↦ ℙ {ω | Y ω = y}) 1 ∧ {y : E | ℙ {ω | Y ω = y} ≠ 0} ⊆ (S : Set E) := by
  have hunion : {ω : Ω | Y ω ∈ S} = ⋃ y ∈ S, {ω : Ω | Y ω = y} := by ext ω; simp
  have hcompl : ℙ ({ω : Ω | Y ω ∈ S}ᶜ) = 0 := by
    rw [measure_compl (hunion ▸ S.measurableSet_biUnion fun y _ ↦ hmeas y) (measure_ne_top ℙ _),
      measure_univ, hS, tsub_self]
  have hout : ∀ y : E, y ∉ S → ℙ {ω | Y ω = y} = 0 := fun y hy ↦
    measure_mono_null (show {ω : Ω | Y ω = y} ⊆ {ω : Ω | Y ω ∈ S}ᶜ from
      fun ω (hω : Y ω = y) (hm : Y ω ∈ S) ↦ hy (hω ▸ hm)) hcompl
  have hsumS : ∑ y ∈ S, ℙ {ω | Y ω = y} = 1 := by
    rw [← measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_left.mpr
      fun ω (hx : Y ω = x) (hy : Y ω = y) ↦ hxy (hx.symm.trans hy)) (fun y _ ↦ hmeas y), ← hunion,
      hS]
  exact ⟨hsumS ▸ hasSum_sum_of_ne_finset_zero hout, fun y hy ↦ by_contra fun hn ↦ hy (hout y hn)⟩

/-- Extended random variable Rényi entropy is invariant under injective post-composition. -/
theorem renyiEntropyRV_comp_of_injective {g : E → F} (hg : Function.Injective g) (α : ℝ≥0∞)
    (Y : Ω → E) (ℙ : Measure Ω) : renyiEntropyRV α (g ∘ Y) ℙ = renyiEntropyRV α Y ℙ := by
  have hfiber_eq : ∀ y : E, ℙ {ω | (g ∘ Y) ω = g y} = ℙ {ω | Y ω = y} := fun y ↦ by
    congr 1; ext ω; simp [hg.eq_iff]
  have hfiber_out : ∀ z : F, z ∉ Set.range g → ℙ {ω | (g ∘ Y) ω = z} = 0 := fun z hz ↦ by
    rw [show {ω : Ω | (g ∘ Y) ω = z} = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ hz ⟨Y ω, hω⟩, measure_empty]
  have hiff : HasSum (fun z : F ↦ ℙ {ω | (g ∘ Y) ω = z}) 1 ↔
      HasSum (fun y : E ↦ ℙ {ω | Y ω = y}) 1 := by
    rw [show (fun y : E ↦ ℙ {ω | Y ω = y}) = (fun z : F ↦ ℙ {ω | (g ∘ Y) ω = z}) ∘ g from
      funext fun y ↦ (hfiber_eq y).symm]
    exact (hg.hasSum_iff fun z hz ↦ hfiber_out z hz).symm
  by_cases hY : HasSum (fun y : E ↦ ℙ {ω | Y ω = y}) 1
  · have hgY := hiff.mpr hY; rw [renyiEntropyRV_of_hasSum α hgY, renyiEntropyRV_of_hasSum α hY]
    let pY : PMF E := ⟨fun y ↦ ℙ {ω | Y ω = y}, hY⟩
    have hmap : (⟨fun z ↦ ℙ {ω | (g ∘ Y) ω = z}, hgY⟩ : PMF F) = pY.map g := by
      ext z; by_cases hz : z ∈ Set.range g
      · rcases hz with ⟨y, rfl⟩; exact (hfiber_eq y).trans (pmf_map_apply_of_injective hg pY y).symm
      · exact (hfiber_out z hz).trans (pmf_map_apply_eq_zero_of_notMem_range pY hz).symm
    rw [hmap, pmfRenyiEntropy_map_of_injective hg]
  · rw [renyiEntropyRV_def, renyiEntropyRV_def,
      dite_eq_right_of_eq_false (eq_false (mt hiff.mp hY)), dite_eq_right_of_eq_false (eq_false hY)]

/-- Real-valued random variable Rényi entropy is invariant under injective post-composition. -/
theorem renyiEntropyRVReal_comp_of_injective {g : E → F} (hg : Function.Injective g) (α : ℝ≥0∞)
    (Y : Ω → E) (ℙ : Measure Ω) : renyiEntropyRVReal α (g ∘ Y) ℙ = renyiEntropyRVReal α Y ℙ := by
  rw [renyiEntropyRVReal_def, renyiEntropyRVReal_def, renyiEntropyRV_comp_of_injective hg]
end RandomVariableRenyiEntropy
end InformationTheory
namespace ProbabilityTheory
section SubsetSumMonoid
variable {ι G : Type*} [Fintype ι] [AddCommMonoid G]
/-- Boolean hypercube subset-sum map $S_w(x) = \sum_{i \in \iota} x_i w_i$. -/
def boolCubeSubsetSum (w : ι → G) (x : ι → Bool) : G := ∑ i, if x i then w i else 0

lemma boolCubeSubsetSum_def (w : ι → G) :
    boolCubeSubsetSum w = fun x : ι → Bool ↦ ∑ i, if x i then w i else 0 := rfl

@[simp, grind =] lemma boolCubeSubsetSum_apply (w : ι → G) (x : ι → Bool) :
    boolCubeSubsetSum w x = ∑ i, if x i then w i else 0 := rfl

@[simp] theorem boolCubeSubsetSum_zero : boolCubeSubsetSum (0 : ι → G) = 0 := by ext x; simp

/-- Discrete probability mass function of `boolCubeSubsetSum w` under uniform Boolean cube law. -/
def weightedBernoulliSumPMF (w : ι → G) : PMF G :=
  let _ : DecidableEq ι := Classical.decEq ι
  (PMF.uniformFintype (ι → Bool)).map (boolCubeSubsetSum w)

lemma weightedBernoulliSumPMF_def [DecidableEq ι] (w : ι → G) :
    weightedBernoulliSumPMF w = (PMF.uniformFintype (ι → Bool)).map (boolCubeSubsetSum w) := by
  dsimp only [weightedBernoulliSumPMF]; congr 1; ext x
  simp [PMF.uniformFintype_apply, Fintype.card_bool]

private lemma uniformFintype_cube_map_apply {α : Type*} [DecidableEq ι] [DecidableEq α]
    (f : (ι → Bool) → α) (y : α) : (PMF.uniformFintype (ι → Bool)).map f y =
      ((Finset.univ.filter fun x ↦ f x = y).card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ Fintype.card ι)⁻¹ := by
  rw [PMF.map_apply, tsum_fintype]
  simp_rw [PMF.uniformFintype_apply, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow,
    Nat.cast_ofNat]
  have hfilt : (∑ a : ι → Bool, if y = f a then ((2 : ℝ≥0∞) ^ Fintype.card ι)⁻¹ else 0) =
      ∑ _a ∈ Finset.univ.filter (fun x ↦ f x = y), ((2 : ℝ≥0∞) ^ Fintype.card ι)⁻¹ := by
    rw [← Finset.sum_filter]; congr 1; ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact eq_comm
  rw [hfilt, Finset.sum_const, nsmul_eq_mul]

/-- Evaluation `weightedBernoulliSumPMF w y = uniformBoolCubeMeasure ι {x | S_w x = y}`. -/
theorem weightedBernoulliSumPMF_apply (w : ι → G) (y : G) :
    weightedBernoulliSumPMF w y = uniformBoolCubeMeasure ι {x | boolCubeSubsetSum w x = y} := by
  classical
  rw [weightedBernoulliSumPMF_def, uniformFintype_cube_map_apply, uniformBoolCubeMeasure_apply,
    div_eq_mul_inv]; congr 2; rw [← Set.ncard_coe_finset]; congr 1; ext x
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]

/-- The support of `weightedBernoulliSumPMF w` is finite for every finite index type `ι`. -/
theorem finite_support_weightedBernoulliSumPMF (w : ι → G) :
    (weightedBernoulliSumPMF w).support.Finite := by
  classical
  rw [weightedBernoulliSumPMF_def, PMF.support_map]; exact (Set.toFinite _).image _

/-- Extended RV Rényi entropy of `boolCubeSubsetSum w` on `uniformBoolCubeMeasure ι`. -/
@[simp] theorem renyiEntropyRV_boolCubeSubsetSum (α : ℝ≥0∞) (w : ι → G) :
    InformationTheory.renyiEntropyRV α (boolCubeSubsetSum w) (uniformBoolCubeMeasure ι) =
      InformationTheory.pmfRenyiEntropy α (weightedBernoulliSumPMF w) := by
  have hsum : HasSum (fun y : G ↦ uniformBoolCubeMeasure ι {x | boolCubeSubsetSum w x = y}) 1 :=
    (funext (weightedBernoulliSumPMF_apply w)) ▸ (weightedBernoulliSumPMF w).hasSum_coe_one
  rw [InformationTheory.renyiEntropyRV_of_hasSum α hsum]
  congr 1; ext y; exact (weightedBernoulliSumPMF_apply w y).symm

/-- Real-valued RV Rényi entropy of `boolCubeSubsetSum w` on `uniformBoolCubeMeasure ι`. -/
@[simp] theorem renyiEntropyRVReal_boolCubeSubsetSum (α : ℝ≥0∞) (w : ι → G) :
    InformationTheory.renyiEntropyRVReal α (boolCubeSubsetSum w) (uniformBoolCubeMeasure ι) =
      InformationTheory.pmfRenyiEntropyReal α (weightedBernoulliSumPMF w) := by
  rw [InformationTheory.renyiEntropyRVReal_def, renyiEntropyRV_boolCubeSubsetSum,
    InformationTheory.pmfRenyiEntropyReal_def]

/-- At `w = 0`, `weightedBernoulliSumPMF 0` is the Dirac mass `PMF.pure 0`. -/
@[simp] theorem weightedBernoulliSumPMF_zero :
    weightedBernoulliSumPMF (0 : ι → G) = PMF.pure 0 := by
  classical
  rw [weightedBernoulliSumPMF_def, boolCubeSubsetSum_zero]; ext y; rw [PMF.map_apply]
  simp only [Pi.zero_apply]; by_cases hy : y = 0
  · subst hy; simp only [↓reduceIte, PMF.pure_apply, (PMF.uniformFintype (ι → Bool)).tsum_coe]
  · simp [hy]

/-- At `w = 0`, `pmfRenyiEntropyReal α (weightedBernoulliSumPMF 0)` vanishes for every `α`. -/
theorem pmfRenyiEntropyReal_weightedBernoulliSumPMF_zero (α : ℝ≥0∞) :
    InformationTheory.pmfRenyiEntropyReal α (weightedBernoulliSumPMF (0 : ι → G)) = 0 := by simp

/-- Unconditional zero-weight inequality $H_0(S_0) \le 2 H_\infty(S_0)$. -/
theorem pmfRenyiEntropyReal_zero_le_two_mul_top_zero :
    InformationTheory.pmfRenyiEntropyReal 0 (weightedBernoulliSumPMF (0 : ι → G)) ≤
      2 * InformationTheory.pmfRenyiEntropyReal ∞ (weightedBernoulliSumPMF (0 : ι → G)) := by simp

/-- When `boolCubeSubsetSum w` is injective, $H_\alpha(S_w) = |\iota| \log 2$ for all $\alpha$. -/
theorem pmfRenyiEntropyReal_weightedBernoulliSumPMF_of_injective {w : ι → G}
    (hinj : Function.Injective (boolCubeSubsetSum w)) (α : ℝ≥0∞) :
    InformationTheory.pmfRenyiEntropyReal α (weightedBernoulliSumPMF w) =
      Fintype.card ι * Real.log 2 := by
  classical
  rw [weightedBernoulliSumPMF_def, InformationTheory.pmfRenyiEntropyReal_map_of_injective hinj,
    InformationTheory.pmfRenyiEntropyReal_def,
    InformationTheory.pmfRenyiEntropy_of_apply_eq_inv_card α fun _ ↦ PMF.uniformFintype_apply _,
    Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))]

/-- Unconditional $H_0(S_w) \le 2 H_\infty(S_w)$ when `boolCubeSubsetSum w` is injective. -/
theorem pmfRenyiEntropyReal_zero_le_two_mul_top_of_injective {w : ι → G}
    (hinj : Function.Injective (boolCubeSubsetSum w)) :
    InformationTheory.pmfRenyiEntropyReal 0 (weightedBernoulliSumPMF w) ≤
      2 * InformationTheory.pmfRenyiEntropyReal ∞ (weightedBernoulliSumPMF w) := by
  rw [pmfRenyiEntropyReal_weightedBernoulliSumPMF_of_injective hinj 0,
    pmfRenyiEntropyReal_weightedBernoulliSumPMF_of_injective hinj ∞]
  nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι), Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
end SubsetSumMonoid
section ConjectureAndDissociation
/-- **Madiman–Jain–Sah–Sawhney Subset-Sum Entropy Conjecture** (Mokshay Madiman and Vishesh Jain,
Ashwin Sah, and Mehtaab Sawhney, *Anticoncentration versus the number of subset sums*,
Advances in Combinatorics 2021:6, eq. (1.2)): $H_0(S_w) \le 2 H_\infty(S_w)$. -/
def WeightedBernoulliEntropyConjecture : Prop := ∀ (n : ℕ) (w : Fin n → ℝ),
  InformationTheory.pmfRenyiEntropyReal 0 (weightedBernoulliSumPMF w) ≤
    2 * InformationTheory.pmfRenyiEntropyReal ∞ (weightedBernoulliSumPMF w)

lemma weightedBernoulliEntropyConjecture_def : WeightedBernoulliEntropyConjecture =
    ∀ (n : ℕ) (w : Fin n → ℝ),
      InformationTheory.pmfRenyiEntropyReal 0 (weightedBernoulliSumPMF w) ≤
        2 * InformationTheory.pmfRenyiEntropyReal ∞ (weightedBernoulliSumPMF w) := rfl

@[simp, grind =] theorem weightedBernoulliEntropyConjecture_iff :
    WeightedBernoulliEntropyConjecture ↔ ∀ (n : ℕ) (w : Fin n → ℝ),
      InformationTheory.pmfRenyiEntropyReal 0 (weightedBernoulliSumPMF w) ≤
        2 * InformationTheory.pmfRenyiEntropyReal ∞ (weightedBernoulliSumPMF w) := Iff.rfl

private lemma weightedBernoulliSumPMF_comp_equiv {ι κ G : Type*} [Fintype ι] [Fintype κ]
    [AddCommMonoid G] (e : κ ≃ ι) (w : ι → G) :
    weightedBernoulliSumPMF (w ∘ e) = weightedBernoulliSumPMF w := by
  classical
  let E : (κ → Bool) ≃ (ι → Bool) := Equiv.arrowCongr e (Equiv.refl Bool)
  have hunif : (PMF.uniformFintype (κ → Bool)).map E = PMF.uniformFintype (ι → Bool) := by
    ext x; rw [PMF.map_apply, tsum_eq_single (E.symm x) fun z hz ↦ by
      simp [show x ≠ E z from fun h ↦ hz (E.injective (by simpa using h.symm))]]
    simp [PMF.uniformFintype_apply, Fintype.card_congr E]
  have hsum_eq : boolCubeSubsetSum (w ∘ e) = boolCubeSubsetSum w ∘ E := by
    ext x; simp only [Function.comp_apply, boolCubeSubsetSum_def]
    exact (Finset.sum_congr rfl fun j _ ↦ by simp [E, Equiv.arrowCongr]).trans
      (e.sum_comp fun i ↦ if E x i then w i else 0)
  rw [weightedBernoulliSumPMF_def, weightedBernoulliSumPMF_def, hsum_eq, ← PMF.map_comp, hunif]

/-- Under `WeightedBernoulliEntropyConjecture`, $H_0(S_w) \le 2 H_\infty(S_w)$ on finite `ι`. -/
theorem pmfRenyiEntropyReal_zero_le_two_mul_top_of_conjecture {ι : Type*} [Fintype ι]
    (h : WeightedBernoulliEntropyConjecture) (w : ι → ℝ) :
    InformationTheory.pmfRenyiEntropyReal 0 (weightedBernoulliSumPMF w) ≤
      2 * InformationTheory.pmfRenyiEntropyReal ∞ (weightedBernoulliSumPMF w) :=
  weightedBernoulliSumPMF_comp_equiv (Fintype.equivFin ι).symm w ▸
    h (Fintype.card ι) (w ∘ (Fintype.equivFin ι).symm)
variable {ι G : Type*} [Fintype ι] [AddCommGroup G]
/-- Injective `w : ι → G` with dissociated range makes `boolCubeSubsetSum w` injective. -/
theorem injective_boolCubeSubsetSum_of_addDissociated {w : ι → G} (hw : Function.Injective w)
    (hdiss : AddDissociated (Set.range w)) : Function.Injective (boolCubeSubsetSum w) := by
  classical
  intro x₁ x₂ hsum
  let A₁ : Finset ι := Finset.univ.filter fun i ↦ x₁ i = true
  let A₂ : Finset ι := Finset.univ.filter fun i ↦ x₂ i = true
  have hsum_img : ∀ (x : ι → Bool),
      ∑ g ∈ (Finset.univ.filter fun i ↦ x i = true).image w, g = boolCubeSubsetSum w x := fun x ↦ by
    rw [Finset.sum_image fun _ _ _ _ hij ↦ hw hij, boolCubeSubsetSum_apply, Finset.sum_filter]
  have hsub : ∀ A : Finset ι, ((A.image w : Finset G) : Set G) ⊆ Set.range w := fun A g hg ↦ by
    rcases Finset.mem_image.mp hg with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
  have himg := hdiss (hsub A₁) (hsub A₂) ((hsum_img x₁).trans (hsum.trans (hsum_img x₂).symm))
  ext i; have hmem : i ∈ A₁ ↔ i ∈ A₂ := by simpa [hw.eq_iff] using Finset.ext_iff.mp himg (w i)
  simp only [A₁, A₂, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  cases hx₁ : x₁ i <;> cases hx₂ : x₂ i <;> simp_all

/-- For injective `w : ι → G` with dissociated range, $H_\alpha(S_w) = |\iota| \log 2$. -/
theorem pmfRenyiEntropyReal_weightedBernoulliSumPMF_of_addDissociated {w : ι → G}
    (hw : Function.Injective w) (hdiss : AddDissociated (Set.range w)) (α : ℝ≥0∞) :
    InformationTheory.pmfRenyiEntropyReal α (weightedBernoulliSumPMF w) =
      Fintype.card ι * Real.log 2 :=
  pmfRenyiEntropyReal_weightedBernoulliSumPMF_of_injective
    (injective_boolCubeSubsetSum_of_addDissociated hw hdiss) α

/-- Unconditional $H_0(S_w) \le 2 H_\infty(S_w)$ for injective weights with dissociated range. -/
theorem pmfRenyiEntropyReal_zero_le_two_mul_top_of_addDissociated {w : ι → G}
    (hw : Function.Injective w) (hdiss : AddDissociated (Set.range w)) :
    InformationTheory.pmfRenyiEntropyReal 0 (weightedBernoulliSumPMF w) ≤
      2 * InformationTheory.pmfRenyiEntropyReal ∞ (weightedBernoulliSumPMF w) :=
  pmfRenyiEntropyReal_zero_le_two_mul_top_of_injective
    (injective_boolCubeSubsetSum_of_addDissociated hw hdiss)
end ConjectureAndDissociation
section BlockLacunarySharpness

/-- Block-lacunary weight family $w^{(m,k)}_{r,j} = (k + 1)^r$ on `Fin m × Fin k`. -/
def blockLacunaryWeight (m k : ℕ) : Fin m × Fin k → ℝ := fun p ↦ ((k + 1 : ℝ) ^ (p.1 : ℕ))

lemma blockLacunaryWeight_def (m k : ℕ) :
    blockLacunaryWeight m k = fun p : Fin m × Fin k ↦ ((k + 1 : ℝ) ^ (p.1 : ℕ)) := rfl

@[simp, grind =] lemma blockLacunaryWeight_apply (m k : ℕ) (p : Fin m × Fin k) :
    blockLacunaryWeight m k p = ((k + 1 : ℝ) ^ (p.1 : ℕ)) := rfl

/-- Symmetry identity $\binom{k}{\lfloor (k+1)/2 \rfloor} = \binom{k}{\lfloor k/2 \rfloor}$. -/
theorem choose_add_one_div_two_eq_choose_div_two (k : ℕ) :
    k.choose ((k + 1) / 2) = k.choose (k / 2) := by
  obtain ⟨n, rfl | rfl⟩ := k.even_or_odd'
  · rw [show (2 * n + 1) / 2 = n by omega, show (2 * n) / 2 = n by omega]
  · rw [show (2 * n + 1 + 1) / 2 = n + 1 by omega, show (2 * n + 1) / 2 = n by omega,
      show n + 1 = (2 * n + 1) - n by omega, Nat.choose_symm (by omega)]

private def blockHamming (k : ℕ) (y : Fin k → Bool) : Fin (k + 1) :=
  ⟨(Finset.univ.filter fun j : Fin k ↦ y j = true).card,
    Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin k))⟩

private def blockDigits (m k : ℕ) (x : Fin m × Fin k → Bool) : Fin m → Fin (k + 1) :=
  fun r ↦ blockHamming k (fun j ↦ x (r, j))

private def baseEvalNat (b : ℕ) {m : ℕ} (d : Fin m → Fin b) : ℕ :=
  ∑ r : Fin m, (d r : ℕ) * b ^ (r : ℕ)

private lemma baseEvalNat_injective {b : ℕ} (hb : 0 < b) :
    ∀ (m : ℕ), Function.Injective (@baseEvalNat b m)
  | 0 => fun d₁ d₂ _ ↦ Subsingleton.elim d₁ d₂
  | m + 1 => fun d₁ d₂ h ↦ by
    have hsucc : ∀ d : Fin (m + 1) → Fin b,
        baseEvalNat b d = (d 0 : ℕ) + b * baseEvalNat b (fun r : Fin m ↦ d r.succ) := fun d ↦ by
      simp only [baseEvalNat, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [Fin.val_succ, pow_succ']; ring
    rw [hsucc, hsucc] at h; have hmod := congrArg (· % b) h
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (d₁ 0).isLt, Nat.mod_eq_of_lt (d₂ 0).isLt] at hmod
    have htail := baseEvalNat_injective hb m
      (Nat.mul_left_cancel hb (Nat.add_left_cancel (hmod ▸ h)))
    ext i; exact Fin.cases hmod (fun r ↦ congrArg Fin.val (congrFun htail r)) i

private lemma entropy_blockLacunary_eq (α : ℝ≥0∞) (m k : ℕ) :
    InformationTheory.pmfRenyiEntropyReal α (weightedBernoulliSumPMF (blockLacunaryWeight m k)) =
      InformationTheory.pmfRenyiEntropyReal α
        ((PMF.uniformFintype (Fin m × Fin k → Bool)).map (blockDigits m k)) := by
  have hcomp : boolCubeSubsetSum (blockLacunaryWeight m k) =
      (fun d ↦ (baseEvalNat (k + 1) d : ℝ)) ∘ blockDigits m k := by
    ext x; rw [Function.comp_apply, boolCubeSubsetSum_apply, Fintype.sum_prod_type, baseEvalNat]
    push_cast; refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp [blockDigits, blockHamming, blockLacunaryWeight]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hinj : Function.Injective (fun d : Fin m → Fin (k + 1) ↦ (baseEvalNat (k + 1) d : ℝ)) :=
    Nat.cast_injective.comp (baseEvalNat_injective (Nat.succ_pos k) m)
  rw [weightedBernoulliSumPMF_def, hcomp, ← PMF.map_comp,
    InformationTheory.pmfRenyiEntropyReal_map_of_injective hinj]

private lemma blockDigitsPMF_toReal (m k : ℕ) (d : Fin m → Fin (k + 1)) :
    (((PMF.uniformFintype (Fin m × Fin k → Bool)).map (blockDigits m k)) d).toReal =
      (∏ r : Fin m, (k.choose (d r : ℕ) : ℝ)) / (2 : ℝ) ^ (m * k) := by
  have hham : ∀ t : Fin (k + 1),
      (Finset.univ.filter fun y : Fin k → Bool ↦ blockHamming k y = t).card = k.choose (t : ℕ) :=
    fun t ↦ (Finset.card_bij (s := Finset.univ.filter fun y ↦ blockHamming k y = t)
      (t := (Finset.univ : Finset (Fin k)).powersetCard (t : ℕ))
      (fun y _ ↦ Finset.univ.filter fun j ↦ y j = true)
      (fun y hy ↦ by
        simpa [Finset.mem_powersetCard, blockHamming] using
          congrArg Fin.val (Finset.mem_filter.mp hy).2)
      (fun y₁ _ y₂ _ hEq ↦ by
        ext j; have hj := Finset.ext_iff.mp hEq j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        cases hy₁ : y₁ j <;> cases hy₂ : y₂ j <;> simp_all)
      (fun A hA ↦ ⟨fun j ↦ decide (j ∈ A), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        ext; simpa [blockHamming] using (Finset.mem_powersetCard.mp hA).2⟩, by ext j; simp⟩)).trans
      (by simp [Finset.card_powersetCard])
  let F : ∀ r : Fin m, Finset (Fin k → Bool) :=
    fun r ↦ Finset.univ.filter fun y ↦ blockHamming k y = d r
  have hfib : (Finset.univ.filter fun x : Fin m × Fin k → Bool ↦ blockDigits m k x = d).card =
      ∏ r : Fin m, k.choose (d r : ℕ) :=
    (Finset.card_bij (t := Fintype.piFinset F) (fun x _ r j ↦ x (r, j))
      (fun x hx ↦ Fintype.mem_piFinset.mpr fun r ↦ by
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
        exact congrFun (Finset.mem_filter.mp hx).2 r)
      (fun x₁ _ x₂ _ hEq ↦ by ext ⟨r, j⟩; exact congrFun (congrFun hEq r) j)
      (fun g hg ↦ ⟨fun p ↦ g p.1 p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        ext r; exact congrArg Fin.val (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hg r)).2⟩,
        by ext r j; rfl⟩)).trans
      ((Fintype.card_piFinset F).trans (Finset.prod_congr rfl fun r _ ↦ hham (d r)))
  rw [uniformFintype_cube_map_apply, hfib, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow]
  simp [div_eq_mul_inv]

/-- Exact Hartley entropy $H_0(S_{w^{(m,k)}}) = m \log(k + 1)$ of block-lacunary subset sums. -/
theorem pmfRenyiEntropyReal_zero_blockLacunaryWeight (m k : ℕ) :
    InformationTheory.pmfRenyiEntropyReal 0
      (weightedBernoulliSumPMF (blockLacunaryWeight m k)) = m * Real.log (k + 1) := by
  rw [entropy_blockLacunary_eq, InformationTheory.pmfRenyiEntropyReal_zero_fintype]
  let q := (PMF.uniformFintype (Fin m × Fin k → Bool)).map (blockDigits m k)
  have hsupp : q.support = Set.univ := Set.eq_univ_of_forall fun d ↦
    (PMF.mem_support_iff q d).mpr fun h0 ↦ by
      have htr : (q d).toReal = 0 := by simp [h0]
      rw [blockDigitsPMF_toReal] at htr
      linarith [div_pos (Finset.prod_pos fun r _ ↦ Nat.cast_pos.mpr
        (Nat.choose_pos (Nat.le_of_lt_succ (d r).isLt)) :
          0 < ∏ r : Fin m, (k.choose (d r : ℕ) : ℝ)) (by positivity : 0 < (2 : ℝ) ^ (m * k))]
  change Real.log q.support.ncard = _
  rw [hsupp, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Real.log_pow]

/-- Exact min-entropy $H_\infty(S_{w^{(m,k)}})$ of block-lacunary subset sums. -/
theorem pmfRenyiEntropyReal_top_blockLacunaryWeight (m k : ℕ) :
    InformationTheory.pmfRenyiEntropyReal ∞
      (weightedBernoulliSumPMF (blockLacunaryWeight m k)) =
      m * ((k : ℝ) * Real.log 2 - Real.log (k.choose (k / 2))) := by
  rw [entropy_blockLacunary_eq, InformationTheory.pmfRenyiEntropyReal_top]
  let q := (PMF.uniformFintype (Fin m × Fin k → Bool)).map (blockDigits m k)
  let d₀ : Fin m → Fin (k + 1) := fun _ ↦ ⟨k / 2, Nat.lt_succ_of_le (Nat.div_le_self k 2)⟩
  have hmax : (⨆ d : Fin m → Fin (k + 1), (q d).toReal) =
      ((k.choose (k / 2) : ℝ) / (2 : ℝ) ^ k) ^ m := by
    have hd₀ : (q d₀).toReal = ((k.choose (k / 2) : ℝ) / (2 : ℝ) ^ k) ^ m := by
      rw [blockDigitsPMF_toReal]; simp [d₀, div_pow, ← pow_mul, mul_comm]
    refine le_antisymm (ciSup_le fun d ↦ ?_)
      (hd₀ ▸ le_ciSup (f := fun d ↦ (q d).toReal) (Set.Finite.bddAbove (Set.toFinite _)) d₀)
    rw [blockDigitsPMF_toReal, div_pow, ← pow_mul, mul_comm k m]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (Finset.prod_le_prod fun r _ ↦
      Nat.choose_le_middle (d r : ℕ) k).trans_eq (by simp)
  change -Real.log (⨆ d, (q d).toReal) = _
  rw [hmax, Real.log_pow, Real.log_div (Nat.cast_pos.mpr
    (Nat.choose_pos (Nat.div_le_self k 2))).ne' (by positivity), Real.log_pow]; ring

private lemma sixteen_pow_le_centralBinom_sq_mul {n : ℕ} (hn : 1 ≤ n) :
    (16 : ℝ) ^ n ≤ (n.centralBinom : ℝ) ^ 2 * (4 * n) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [Nat.centralBinom]
  | succ m _ ih =>
    have hrec : (m + 1 : ℝ) * (m + 1).centralBinom = 2 * (2 * m + 1) * m.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ m
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < (m + 1 : ℝ) ^ 2)
    push_cast; rw [pow_succ 16]
    nlinarith [mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 16 * (m + 1 : ℝ) ^ 2),
      sq_nonneg (m.centralBinom : ℝ), congrArg (· ^ 2) hrec]

/-- Lower central binomial bound $2^k \le 2 \sqrt{k + 1} \binom{k}{\lfloor k/2 \rfloor}$. -/
theorem two_pow_le_two_mul_sqrt_mul_choose_middle (k : ℕ) :
    (2 : ℝ) ^ k ≤ 2 * Real.sqrt (k + 1) * (k.choose (k / 2) : ℝ) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · norm_num
  obtain ⟨n, rfl | rfl⟩ := k.even_or_odd'
  · rw [show (2 * n) / 2 = n by omega, ← Nat.centralBinom_eq_two_mul_choose,
      ← sq_le_sq₀ (by positivity) (by positivity), mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      show ((2 : ℝ) ^ (2 * n)) ^ 2 = 16 ^ n from by
        rw [← pow_mul, show 2 * n * 2 = 4 * n by ring, pow_mul]; norm_num]
    push_cast; nlinarith [sixteen_pow_le_centralBinom_sq_mul (n := n) (by omega),
      sq_nonneg (n.centralBinom : ℝ)]
  · rw [show (2 * n + 1) / 2 = n by omega]
    have hchoose : ((n + 1).centralBinom : ℝ) = 2 * ((2 * n + 1).choose n : ℝ) := by
      rw [Nat.centralBinom_eq_two_mul_choose, mul_add_one, Nat.choose_succ_succ',
        Nat.choose_symm_half]; push_cast; ring
    have h16 := sixteen_pow_le_centralBinom_sq_mul (n := n + 1) (by omega)
    rw [hchoose, show (16 : ℝ) ^ (n + 1) = 4 * ((2 : ℝ) ^ (2 * n + 1)) ^ 2 from by
      rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_mul,
        show 4 * (n + 1) = 2 + (2 * n + 1) * 2 by ring, pow_add, pow_mul]; norm_num] at h16
    rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    push_cast at h16 ⊢; nlinarith [sq_nonneg ((2 * n + 1).choose n : ℝ)]

private lemma half_log_le_sub_log_choose_middle (k : ℕ) :
    2⁻¹ * Real.log ((k : ℝ) + 1) ≤ (k : ℝ) * Real.log 2 - Real.log (k.choose (k / 2)) ∧
      (k : ℝ) * Real.log 2 - Real.log (k.choose (k / 2)) ≤
        2⁻¹ * Real.log ((k : ℝ) + 1) + Real.log 2 := by
  have hc_pos : 0 < (k.choose (k / 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self k 2))
  have hsqrt_pos : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hlog_up := Real.log_le_log (mul_pos hc_pos hsqrt_pos)
    (Nat.choose_middle_mul_sqrt_le_two_pow k)
  rw [Real.log_mul hc_pos.ne' hsqrt_pos.ne', Real.log_sqrt (by positivity), Real.log_pow] at hlog_up
  have hlog_low := Real.log_le_log (by positivity) (two_pow_le_two_mul_sqrt_mul_choose_middle k)
  rw [Real.log_pow, Real.log_mul (by positivity) hc_pos.ne',
    Real.log_mul two_ne_zero hsqrt_pos.ne', Real.log_sqrt (by positivity)] at hlog_low
  exact ⟨by linarith, by linarith⟩

private lemma sub_log_choose_middle_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < (k : ℝ) * Real.log 2 - Real.log (k.choose (k / 2)) :=
  (mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1)))).trans_le
    (half_log_le_sub_log_choose_middle k).1

/-- Asymptotic limit
$\lim_{k \to \infty} \log(k + 1) / (k \log 2 - \log \binom{k}{\lfloor k/2 \rfloor}) = 2$. -/
theorem tendsto_log_div_sub_log_centralBinom_atTop :
    Tendsto (fun k : ℕ ↦
        Real.log (k + 1) / ((k : ℝ) * Real.log 2 - Real.log (k.choose (k / 2))))
      atTop (nhds 2) := by
  have hlog_atTop : Tendsto (fun k : ℕ ↦ Real.log ((k : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
  have hhalf : Tendsto (fun k : ℕ ↦ 2⁻¹ + Real.log 2 / Real.log ((k : ℝ) + 1))
      atTop (nhds (2⁻¹ + 0)) := tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlog_atTop)
  rw [add_zero] at hhalf
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hhalf.inv₀ (by norm_num))
    tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hlogk_pos : 0 < Real.log ((k : ℝ) + 1) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))
    have hD_up := (half_log_le_sub_log_choose_middle k).2
    have hD_pos := sub_log_choose_middle_pos hk
    calc (2⁻¹ + Real.log 2 / Real.log ((k : ℝ) + 1))⁻¹
      _ = Real.log ((k : ℝ) + 1) / (2⁻¹ * Real.log ((k : ℝ) + 1) + Real.log 2) := by
          field_simp [hlogk_pos.ne', (hD_pos.trans_le hD_up).ne']
      _ ≤ Real.log ((k : ℝ) + 1) / _ := div_le_div_of_nonneg_left hlogk_pos.le hD_pos hD_up
  · filter_upwards [eventually_ge_atTop 1] with k hk
    rw [div_le_iff₀ (sub_log_choose_middle_pos hk)]
    linarith [(half_log_le_sub_log_choose_middle k).1]

/-- For $m \ge 1$, $H_0(S_{w^{(m,k)}}) / H_\infty(S_{w^{(m,k)}}) \to 2$ as $k \to \infty$. -/
theorem tendsto_ratio_entropy_blockLacunaryWeight {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun k : ℕ ↦
        InformationTheory.pmfRenyiEntropyReal 0
          (weightedBernoulliSumPMF (blockLacunaryWeight m k)) /
        InformationTheory.pmfRenyiEntropyReal ∞
          (weightedBernoulliSumPMF (blockLacunaryWeight m k))) atTop (nhds 2) := by
  refine tendsto_log_div_sub_log_centralBinom_atTop.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with k _hk
  rw [pmfRenyiEntropyReal_zero_blockLacunaryWeight, pmfRenyiEntropyReal_top_blockLacunaryWeight,
    mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (by omega))]

/-- **Sharpness of the constant $2$ in `WeightedBernoulliEntropyConjecture`**: for every $c < 2$,
there exist $n \in \mathbb{N}$ and $w : \mathrm{Fin}\,n \to \mathbb{R}$ with
$c H_\infty(S_w) < H_0(S_w)$. -/
theorem forall_lt_two_exists_weightedBernoulliSum_gt {c : ℝ} (hc : c < 2) :
    ∃ (n : ℕ) (w : Fin n → ℝ),
      c * InformationTheory.pmfRenyiEntropyReal ∞ (weightedBernoulliSumPMF w) <
        InformationTheory.pmfRenyiEntropyReal 0 (weightedBernoulliSumPMF w) := by
  obtain ⟨k, hk1, hgt⟩ := ((eventually_ge_atTop 1).and
    ((tendsto_ratio_entropy_blockLacunaryWeight (m := 1) le_rfl).eventually
      (Ioi_mem_nhds hc))).exists
  let e : Fin (1 * k) ≃ Fin 1 × Fin k := finProdFinEquiv.symm
  refine ⟨1 * k, blockLacunaryWeight 1 k ∘ e, ?_⟩
  rw [weightedBernoulliSumPMF_comp_equiv e (blockLacunaryWeight 1 k)]
  exact (lt_div_iff₀ (by simpa [pmfRenyiEntropyReal_top_blockLacunaryWeight]
    using sub_log_choose_middle_pos hk1)).mp hgt
end BlockLacunarySharpness
end ProbabilityTheory
end
