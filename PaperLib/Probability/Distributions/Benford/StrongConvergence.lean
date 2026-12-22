module

public import PaperLib.Probability.Distributions.Benford.Basic

import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Strong Benford Convergence, Equidistribution Modulo One, and Leading Digits

Foundational characterizations connecting base-$b$ strong Benford convergence, equidistribution
modulo $1$, weak convergence to `PaperLib.ProbabilityTheory.benfordMeasure`, Fourier criteria on
the unit circle, leading-digit frequencies, and positive scale invariance.

## Main declarations

* `PaperLib.Real.leadingDigit`, `PaperLib.Real.leadingDigit_eq_iff`,
  `PaperLib.Real.existsUnique_mantissa_baseTen`:
  integer leading digit in base $b$ and base-10 scientific notation uniqueness.
* `PaperLib.ProbabilityTheory.IsStrongBenford`,
  `PaperLib.ProbabilityTheory.isStrongBenford_iff_Ico`:
  strong Benford convergence on $[1, b]$ and equivalence with $[1, b)$.
* `PaperLib.ProbabilityTheory.IsEquidistributedModOneRV`,
  `PaperLib.ProbabilityTheory.isStrongBenford_iff_isEquidistributedModOneRV_logb`:
  uniform distribution modulo $1$ for sequences of random variables and the Uniform
  Characterization Theorem.
* `PaperLib.ProbabilityTheory.HasBenfordLeadingDigit`,
  `PaperLib.ProbabilityTheory.IsStrongBenford.hasBenfordLeadingDigit`,
  `PaperLib.ProbabilityTheory.IsStrongBenford.hasBenfordLeadingDigit_ten`:
  weak Benford's law for leading digits derived from strong Benford convergence.
* `PaperLib.ProbabilityTheory.isStrongBenford_iff_tendsToBenford`,
  `PaperLib.ProbabilityTheory.isStrongBenford_iff_forall_tendsto_integral_stdExp_logb_zero`:
  Portmanteau equivalence with weak convergence to `benfordMeasure b` and its torus Fourier
  characterization.
* `PaperLib.ProbabilityTheory.IsStrongBenford.const_mul`: scale invariance of strong Benford
  convergence under positive rescaling.
* `PaperLib.ProbabilityTheory.isStrongBenford_const_benfordMeasure`,
  `PaperLib.ProbabilityTheory.not_isStrongBenford_const`: non-vacuity and separation witnesses.

## References

* Bruce Fang, Ava Irons, Ella Lippelman, Steven J. Miller, *Benford Behavior in Stick
  Fragmentation Problems*, arXiv:2508.17360 (2025) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Topology

namespace PaperLib.Real

/-! ### Base-`b` leading digit and base-10 significand -/

/-- The leading (most significant) digit $\lfloor S_b(x) \rfloor$ of $x \in \mathbb{R}$ in
base $b$, extracted from `PaperLib.Real.mantissa b x`. -/
@[expose] noncomputable def leadingDigit (b x : ℝ) : ℕ :=
  ⌊mantissa b x⌋₊

/-- Definitional unfolding of `PaperLib.Real.leadingDigit`. -/
theorem leadingDigit_def (b x : ℝ) : leadingDigit b x = ⌊mantissa b x⌋₊ := rfl

/-- The base-$b$ leading digit of $1$ is $1$. -/
@[simp, grind =]
theorem leadingDigit_one (b : ℝ) : leadingDigit b 1 = 1 := by
  simp [leadingDigit_def]

/-- For $b \ge 1$, the base-$b$ leading digit of $x$ equals $d$ iff
`PaperLib.Real.mantissa b x` lies in $[d, d + 1)$. -/
theorem leadingDigit_eq_iff {b x : ℝ} (hb : 1 ≤ b) (d : ℕ) :
    leadingDigit b x = d ↔ mantissa b x ∈ Set.Ico (d : ℝ) (d + 1) := by
  rw [leadingDigit_def, Set.mem_Ico,
    Nat.floor_eq_iff (zero_le_one.trans (one_le_mantissa hb x))]

/-- For $b \ge 1$ and all $x \in \mathbb{R}$, the base-$b$ leading digit is at least $1$. -/
theorem one_le_leadingDigit {b : ℝ} (hb : 1 ≤ b) (x : ℝ) : 1 ≤ leadingDigit b x := by
  rw [leadingDigit_def]
  exact Nat.le_floor (by simpa using one_le_mantissa hb x)

/-- For $b > 1$ and all $x \in \mathbb{R}$, the base-$b$ leading digit is strictly below $b$. -/
theorem leadingDigit_lt_base {b : ℝ} (hb : 1 < b) (x : ℝ) : (leadingDigit b x : ℝ) < b := by
  have hm := one_le_mantissa hb.le x
  exact (Nat.floor_le (zero_le_one.trans hm)).trans_lt (mantissa_lt_base hb x)

/-- Existence and uniqueness of the base-10 significand factorization: every $x > 0$ has a unique
representation $x = S_{10}(x) \cdot 10^k$ with $S_{10}(x) \in [1, 10)$ and $k \in \mathbb{Z}$. -/
theorem existsUnique_mantissa_baseTen {x : ℝ} (hx : 0 < x) :
    ∃! p : ℝ × ℤ, p.1 ∈ Set.Ico 1 10 ∧ x = p.1 * (10 : ℝ) ^ p.2 :=
  existsUnique_mantissa_mul_zpow (by norm_num) hx

end PaperLib.Real

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

/-! ### Strong Benford convergence and equidistribution modulo 1 -/

section Predicates

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A sequence of random variables $X : \mathbb{N} \to \Omega \to \mathbb{R}$ converges to
**strong Benford's law** in base $b$ under $P$ if for every $s \in [1, b]$,
$P(S_b(X_N) \le s) \to \log_b(s)$ as $N \to \infty$. -/
@[expose] def IsStrongBenford (b : ℝ) (X : ℕ → Ω → ℝ) (P : Measure Ω := by volume_tac) : Prop :=
  ∀ s ∈ Set.Icc (1 : ℝ) b,
    Tendsto (fun N ↦ P.real {ω | PaperLib.Real.mantissa b (X N ω) ≤ s}) atTop
      (nhds (_root_.Real.logb b s))

/-- Definitional equality for `PaperLib.ProbabilityTheory.IsStrongBenford`. -/
theorem isStrongBenford_def (b : ℝ) (X : ℕ → Ω → ℝ) (P : Measure Ω) :
    IsStrongBenford b X P =
      (∀ s ∈ Set.Icc (1 : ℝ) b,
        Tendsto (fun N ↦ P.real {ω | PaperLib.Real.mantissa b (X N ω) ≤ s}) atTop
          (nhds (_root_.Real.logb b s))) :=
  rfl

@[grind =]
theorem isStrongBenford_iff (b : ℝ) (X : ℕ → Ω → ℝ) (P : Measure Ω) :
    IsStrongBenford b X P ↔
      ∀ s ∈ Set.Icc (1 : ℝ) b,
        Tendsto (fun N ↦ P.real {ω | PaperLib.Real.mantissa b (X N ω) ≤ s}) atTop
          (nhds (_root_.Real.logb b s)) :=
  Iff.rfl

/-- For any probability measure $P$ and base $b > 1$, strong Benford convergence on $[1, b]$ is
equivalent to convergence on the half-open interval $[1, b)$. -/
theorem isStrongBenford_iff_Ico {b : ℝ} (hb : 1 < b) (X : ℕ → Ω → ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    IsStrongBenford b X P ↔
      ∀ s ∈ Set.Ico (1 : ℝ) b,
        Tendsto (fun N ↦ P.real {ω | PaperLib.Real.mantissa b (X N ω) ≤ s}) atTop
          (nhds (_root_.Real.logb b s)) := by
  refine ⟨fun h s hs ↦ h s ⟨hs.1, hs.2.le⟩, fun h s hs ↦ ?_⟩
  rcases hs.2.eq_or_lt with hsb | hlt
  · rw [hsb]
    have huniv (N : ℕ) : {ω | PaperLib.Real.mantissa b (X N ω) ≤ b} = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun ω ↦ (PaperLib.Real.mantissa_lt_base hb (X N ω)).le
    simp_rw [huniv, probReal_univ, _root_.Real.logb_self_eq_one hb]
    exact tendsto_const_nhds
  · exact h s ⟨hs.1, hlt⟩

/-- A sequence of random variables $X : \mathbb{N} \to \Omega \to \mathbb{R}$ converges to being
**equidistributed modulo 1** under $P$ if for every $s \in [0, 1]$,
$P(\{X_N\} \le s) \to s$ as $N \to \infty$. -/
@[expose] def IsEquidistributedModOneRV (X : ℕ → Ω → ℝ) (P : Measure Ω := by volume_tac) : Prop :=
  ∀ s ∈ Set.Icc (0 : ℝ) 1,
    Tendsto (fun N ↦ P.real {ω | Int.fract (X N ω) ≤ s}) atTop (nhds s)

/-- Definitional equality for `PaperLib.ProbabilityTheory.IsEquidistributedModOneRV`. -/
theorem isEquidistributedModOneRV_def (X : ℕ → Ω → ℝ) (P : Measure Ω) :
    IsEquidistributedModOneRV X P =
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        Tendsto (fun N ↦ P.real {ω | Int.fract (X N ω) ≤ s}) atTop (nhds s)) :=
  rfl

@[grind =]
theorem isEquidistributedModOneRV_iff (X : ℕ → Ω → ℝ) (P : Measure Ω) :
    IsEquidistributedModOneRV X P ↔
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        Tendsto (fun N ↦ P.real {ω | Int.fract (X N ω) ≤ s}) atTop (nhds s) :=
  Iff.rfl

/-- For any probability measure $P$, equidistribution modulo 1 on $[0, 1]$ is equivalent to the
condition on $[0, 1)$. -/
theorem isEquidistributedModOneRV_iff_Ico (X : ℕ → Ω → ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    IsEquidistributedModOneRV X P ↔
      ∀ s ∈ Set.Ico (0 : ℝ) 1,
        Tendsto (fun N ↦ P.real {ω | Int.fract (X N ω) ≤ s}) atTop (nhds s) := by
  refine ⟨fun h s hs ↦ h s ⟨hs.1, hs.2.le⟩, fun h s hs ↦ ?_⟩
  rcases hs.2.eq_or_lt with hs1 | hlt
  · rw [hs1]
    have huniv (N : ℕ) : {ω | Int.fract (X N ω) ≤ 1} = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun ω ↦ (Int.fract_lt_one (X N ω)).le
    simp_rw [huniv, probReal_univ]
    exact tendsto_const_nhds
  · exact h s ⟨hs.1, hlt⟩

/-- A sequence of random variables $X : \mathbb{N} \to \Omega \to \mathbb{R}$ exhibits
**Benford's law for the leading digit** in base $b$ under $P$ if for every valid leading digit $d$
($1 \le d$ and $d + 1 \le b$),
$P(\mathrm{leadingDigit}_b(X_N) = d) \to \log_b((d + 1)/d)$. -/
@[expose] def HasBenfordLeadingDigit (b : ℝ) (X : ℕ → Ω → ℝ)
    (P : Measure Ω := by volume_tac) : Prop :=
  ∀ d : ℕ, 1 ≤ d → (d : ℝ) + 1 ≤ b →
    Tendsto (fun N ↦ P.real {ω | PaperLib.Real.leadingDigit b (X N ω) = d}) atTop
      (nhds (_root_.Real.logb b (((d : ℝ) + 1) / d)))

/-- Definitional equality for `PaperLib.ProbabilityTheory.HasBenfordLeadingDigit`. -/
theorem hasBenfordLeadingDigit_def (b : ℝ) (X : ℕ → Ω → ℝ) (P : Measure Ω) :
    HasBenfordLeadingDigit b X P =
      (∀ d : ℕ, 1 ≤ d → (d : ℝ) + 1 ≤ b →
        Tendsto (fun N ↦ P.real {ω | PaperLib.Real.leadingDigit b (X N ω) = d}) atTop
          (nhds (_root_.Real.logb b (((d : ℝ) + 1) / d)))) :=
  rfl

@[grind =]
theorem hasBenfordLeadingDigit_iff (b : ℝ) (X : ℕ → Ω → ℝ) (P : Measure Ω) :
    HasBenfordLeadingDigit b X P ↔
      ∀ d : ℕ, 1 ≤ d → (d : ℝ) + 1 ≤ b →
        Tendsto (fun N ↦ P.real {ω | PaperLib.Real.leadingDigit b (X N ω) = d}) atTop
          (nhds (_root_.Real.logb b (((d : ℝ) + 1) / d))) :=
  Iff.rfl

/-- Base-10 specialization of `PaperLib.ProbabilityTheory.HasBenfordLeadingDigit`:
digits $d \in \{1, \dots, 9\}$. -/
theorem hasBenfordLeadingDigit_iff_ten (X : ℕ → Ω → ℝ) (P : Measure Ω) :
    HasBenfordLeadingDigit 10 X P ↔
      ∀ d : ℕ, 1 ≤ d → d ≤ 9 →
        Tendsto (fun N ↦ P.real {ω | PaperLib.Real.leadingDigit 10 (X N ω) = d}) atTop
          (nhds (_root_.Real.logb 10 (((d : ℝ) + 1) / d))) := by
  refine forall_congr' fun d ↦ imp_congr_right fun _ ↦ ?_
  have hcast : (d : ℝ) + 1 ≤ 10 ↔ d ≤ 9 := by
    constructor
    · intro h
      have hnat : d + 1 ≤ 10 := by exact_mod_cast h
      omega
    · intro h
      exact_mod_cast (by omega : d + 1 ≤ 10)
  rw [hcast]

end Predicates

section EquidistributionAndPortmanteau

variable {Ω : Type*} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
private lemma set_mantissa_le_eq_fract_logb_le {b s : ℝ} (hb : 1 < b) (hs : 0 < s)
    (Y : Ω → ℝ) :
    {ω | Real.mantissa b (Y ω) ≤ s} =
      {ω | Int.fract (Real.logb b (Y ω)) ≤ Real.logb b s} := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  ext ω
  simp only [Set.mem_ofPred_eq]
  rw [PaperLib.Real.mantissa_def]
  constructor
  · intro h
    rw [← _root_.Real.rpow_logb hb0 hb.ne' hs] at h
    exact (_root_.Real.rpow_le_rpow_left_iff hb).mp h
  · intro h
    rw [← _root_.Real.rpow_logb hb0 hb.ne' hs]
    exact (_root_.Real.rpow_le_rpow_left_iff hb).mpr h

/-- **Uniform Characterization Theorem**: a sequence of random variables $X^{(N)}$ converges to
strong Benford's law in base $b > 1$ if and only if $\log_b(X^{(N)})$ converges to being
equidistributed modulo $1$. -/
theorem isStrongBenford_iff_isEquidistributedModOneRV_logb {b : ℝ} (hb : 1 < b)
    (X : ℕ → Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P] :
    IsStrongBenford b X P ↔
      IsEquidistributedModOneRV (fun N ω ↦ _root_.Real.logb b (X N ω)) P := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  rw [isStrongBenford_iff_Ico hb, isEquidistributedModOneRV_iff_Ico]
  constructor
  · intro hB u hu
    have hu0 : 1 ≤ b ^ u := _root_.Real.one_le_rpow hb.le hu.1
    have hub : b ^ u < b := by
      simpa only [_root_.Real.rpow_one] using _root_.Real.rpow_lt_rpow_of_exponent_lt hb hu.2
    have hlog : _root_.Real.logb b (b ^ u) = u := _root_.Real.logb_rpow hb0 hb.ne'
    have hsub := hB (b ^ u) ⟨hu0, hub⟩
    simp_rw [set_mantissa_le_eq_fract_logb_le hb (zero_lt_one.trans_le hu0), hlog] at hsub
    exact hsub
  · intro heq s hs
    have hs0 : 0 < s := zero_lt_one.trans_le hs.1
    have hlog_nonneg : 0 ≤ _root_.Real.logb b s := _root_.Real.logb_nonneg hb hs.1
    have hlog_lt : _root_.Real.logb b s < 1 :=
      (_root_.Real.logb_lt_logb hb hs0 hs.2).trans_eq (_root_.Real.logb_self_eq_one hb)
    have hsub := heq (_root_.Real.logb b s) ⟨hlog_nonneg, hlog_lt⟩
    simpa only [← set_mantissa_le_eq_fract_logb_le hb hs0] using hsub

private lemma benfordMeasure_real_Iic_of_mem_Icc {b s : ℝ} (hb : 1 < b) (hs : s ∈ Set.Icc 1 b) :
    (benfordMeasure b).real (Set.Iic s) = _root_.Real.logb b s := by
  have hIco : Set.Iic s =ᵐ[benfordMeasure b] Set.Ico 1 s := by
    have hmem := ae_mem_Ico_benfordMeasure hb
    have hs_null : ∀ᵐ x ∂benfordMeasure b, x ≠ s :=
      compl_mem_ae_iff.mpr (benfordMeasure_singleton hb s)
    filter_upwards [hmem, hs_null] with x hx hxne
    simp only [Set.mem_Iic, Set.mem_Ico]
    exact ⟨fun h ↦ ⟨hx.1, lt_of_le_of_ne h hxne⟩, fun h ↦ h.2.le⟩
  rw [measureReal_congr hIco, benfordMeasure_real_apply_Ico hb hs.1 hs.2]

private lemma tendsto_map_mantissa_real_Iic {b : ℝ} (hb : 1 < b) {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ N, AEMeasurable (X N) P)
    (hB : IsStrongBenford b X P) (x : ℝ) :
    Tendsto (fun N ↦ (P.map (fun ω ↦ PaperLib.Real.mantissa b (X N ω))).real (Set.Iic x)) atTop
      (nhds ((benfordMeasure b).real (Set.Iic x))) := by
  have hM (N : ℕ) : AEMeasurable (fun ω ↦ PaperLib.Real.mantissa b (X N ω)) P :=
    (PaperLib.Real.measurable_mantissa b).comp_aemeasurable (hX N)
  have hmap_Iic (N : ℕ) :
      (P.map (fun ω ↦ PaperLib.Real.mantissa b (X N ω))).real (Set.Iic x) =
        P.real {ω | PaperLib.Real.mantissa b (X N ω) ≤ x} := by
    rw [measureReal_def, Measure.map_apply_of_aemeasurable (hM N) measurableSet_Iic,
      ← measureReal_def]; rfl
  by_cases hx1 : x < 1
  · have hzero (N : ℕ) :
        (P.map (fun ω ↦ PaperLib.Real.mantissa b (X N ω))).real (Set.Iic x) = 0 := by
      rw [hmap_Iic N]
      have hemp : {ω | PaperLib.Real.mantissa b (X N ω) ≤ x} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦
          not_lt.mpr (PaperLib.Real.one_le_mantissa hb.le (X N ω)) (lt_of_le_of_lt hω hx1)
      rw [hemp, measureReal_empty]
    have hbenf : (benfordMeasure b).real (Set.Iic x) = 0 := by
      have hsub : Set.Iic x ⊆ (Set.Ico 1 b)ᶜ := fun t ht hmem ↦ by
        linarith [Set.mem_Iic.mp ht, hmem.1]
      rw [measureReal_def, measure_mono_null hsub (benfordMeasure_compl_Ico hb),
        ENNReal.toReal_zero]
    simp_rw [hzero, hbenf]
    exact tendsto_const_nhds
  · push Not at hx1
    by_cases hxb : x ≤ b
    · simp_rw [hmap_Iic, benfordMeasure_real_Iic_of_mem_Icc hb ⟨hx1, hxb⟩]
      exact hB x ⟨hx1, hxb⟩
    · push Not at hxb
      have hone (N : ℕ) :
          (P.map (fun ω ↦ PaperLib.Real.mantissa b (X N ω))).real (Set.Iic x) = 1 := by
        rw [hmap_Iic N]
        have huniv : {ω | PaperLib.Real.mantissa b (X N ω) ≤ x} = Set.univ :=
          Set.eq_univ_iff_forall.mpr fun ω ↦
            (PaperLib.Real.mantissa_lt_base hb (X N ω)).le.trans hxb.le
        rw [huniv, probReal_univ]
      have hbenf : (benfordMeasure b).real (Set.Iic x) = 1 := by
        have hae : Set.Iic x =ᵐ[benfordMeasure b] Set.univ :=
          (ae_mem_Ico_benfordMeasure hb).mono fun t ht ↦ by
            simp only [Set.mem_Iic, Set.mem_univ, iff_true]
            exact ht.2.le.trans hxb.le
        rw [measureReal_congr hae, probReal_univ]
      simp_rw [hone, hbenf]
      exact tendsto_const_nhds

/-- Equivalence between strong Benford convergence (`IsStrongBenford`) and weak convergence of the
base-$b$ mantissa distributions to `benfordMeasure b` (`TendsToBenford`). -/
theorem isStrongBenford_iff_tendsToBenford {b : ℝ} (hb : 1 < b) {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ N, AEMeasurable (X N) P) :
    IsStrongBenford b X P ↔ TendsToBenford b X P := by
  have hM (N : ℕ) : AEMeasurable (fun ω ↦ PaperLib.Real.mantissa b (X N ω)) P :=
    (PaperLib.Real.measurable_mantissa b).comp_aemeasurable (hX N)
  have hprob (N : ℕ) : IsProbabilityMeasure (P.map (fun ω ↦ PaperLib.Real.mantissa b (X N ω))) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable (hM N) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  constructor
  · intro hB
    rw [tendsToBenford_iff]
    let S : Set (Set ℝ) := Set.range fun p : ℝ × ℝ ↦ Set.Ioc p.1 p.2
    have hS : IsPiSystem S := by
      rintro _ ⟨⟨a₁, c₁⟩, rfl⟩ _ ⟨⟨a₂, c₂⟩, rfl⟩ _
      exact ⟨(max a₁ a₂, min c₁ c₂), Set.Ioc_inter_Ioc.symm⟩
    have hS_meas : ∀ s ∈ S, MeasurableSet s := by
      rintro _ ⟨⟨a, c⟩, rfl⟩; exact measurableSet_Ioc
    have hS_nbhd : ∀ u : Set ℝ, IsOpen u → ∀ x ∈ u, ∃ s ∈ S, s ∈ nhds x ∧ s ⊆ u := by
      intro u hu x hx
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hu x hx
      refine ⟨Set.Ioc (x - δ / 2) (x + δ / 2), ⟨(x - δ / 2, x + δ / 2), rfl⟩,
        Filter.mem_of_superset (Ioo_mem_nhds (by linarith) (by linarith)) Set.Ioo_subset_Ioc_self,
        fun y hy ↦ hball ?_⟩
      rw [Metric.mem_ball, _root_.Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    refine hS.tendsto_probabilityMeasure_of_tendsto_of_mem hS_meas hS_nbhd ?_
    rintro _ ⟨⟨a, c⟩, rfl⟩
    have hreal : Tendsto
        (fun N ↦ (((P.map (fun ω ↦ PaperLib.Real.mantissa b (X N ω))).toProbabilityMeasure :
          Measure ℝ).real (Set.Ioc a c)))
        atTop
          (nhds (((benfordMeasure b).toProbabilityMeasure : Measure ℝ).real (Set.Ioc a c))) := by
      simp only [Measure.coe_toProbabilityMeasure]
      by_cases hac : a < c
      · have hdiff_sub : Set.Iic a ⊆ Set.Iic c := Set.Iic_subset_Iic.mpr hac.le
        have hIoc_eq : Set.Iic c \ Set.Iic a = Set.Ioc a c := by
          ext t; simp
        have hsdiff (μ : Measure ℝ) [IsProbabilityMeasure μ] :
            μ.real (Set.Ioc a c) = μ.real (Set.Iic c) - μ.real (Set.Iic a) := by
          rw [← hIoc_eq]
          exact measureReal_sdiff hdiff_sub measurableSet_Iic (measure_ne_top μ _)
        simp_rw [fun N ↦ hsdiff (P.map (fun ω ↦ PaperLib.Real.mantissa b (X N ω))),
          hsdiff (benfordMeasure b)]
        exact (tendsto_map_mantissa_real_Iic hb hX hB c).sub
          (tendsto_map_mantissa_real_Iic hb hX hB a)
      · simp only [Set.Ioc_eq_empty hac, measureReal_empty, tendsto_const_nhds]
    have hnnreal : Tendsto
        (fun N ↦
          (((P.map (fun ω ↦ PaperLib.Real.mantissa b (X N ω))).toProbabilityMeasure
            (Set.Ioc a c)) : ℝ))
        atTop (nhds (((benfordMeasure b).toProbabilityMeasure (Set.Ioc a c) : ℝ))) := by
      refine hreal.congr' (Eventually.of_forall fun N ↦ ?_)
      simp only [Measure.coe_toProbabilityMeasure, measureReal_def, ProbabilityMeasure.coeFn_def]
      rfl
    exact NNReal.tendsto_coe.mp hnnreal
  · intro hT s hs
    have hT' := (tendsToBenford_iff b X P).mp hT
    have hfront :
        ((benfordMeasure b).toProbabilityMeasure : Measure ℝ) (frontier (Set.Iic s)) = 0 := by
      rw [frontier_Iic, Measure.coe_toProbabilityMeasure, benfordMeasure_singleton hb s]
    have hlim := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hT' hfront
    have hreal : Tendsto
        (fun N ↦ ((P.map (fun ω ↦ PaperLib.Real.mantissa b (X N ω))).real (Set.Iic s)))
        atTop (nhds ((benfordMeasure b).real (Set.Iic s))) := by
      have hnn := (ENNReal.tendsto_toReal (measure_ne_top (benfordMeasure b) (Set.Iic s))).comp hlim
      simpa only [Function.comp_def, Measure.coe_toProbabilityMeasure, ← measureReal_def] using hnn
    rw [benfordMeasure_real_Iic_of_mem_Icc hb hs] at hreal
    refine hreal.congr fun N ↦ ?_
    rw [measureReal_def, Measure.map_apply_of_aemeasurable (hM N) measurableSet_Iic,
      ← measureReal_def]; rfl

/-- Fourier criterion for strong Benford convergence in base $b > 1$: `IsStrongBenford b X P`
holds iff $\mathbb{E}[e(h \log_b X_N)] \to 0$ for every integer $h \ge 1$. -/
theorem isStrongBenford_iff_forall_tendsto_integral_stdExp_logb_zero {b : ℝ} (hb : 1 < b)
    {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (hX : ∀ N, AEMeasurable (X N) P) :
    IsStrongBenford b X P ↔
      ∀ h : ℕ, 1 ≤ h →
        Tendsto (fun N : ℕ ↦
          ∫ ω, _root_.CircleMethod.stdExp ((h : ℝ) * _root_.Real.logb b (X N ω)) ∂P)
          atTop (nhds 0) :=
  (isStrongBenford_iff_tendsToBenford hb hX).trans
    (tendsToBenford_iff_forall_tendsto_integral_stdExp_logb_zero hb hX)

/-! ### Leading digits and scale invariance -/

private lemma measureReal_mantissa_le_congr {b : ℝ} {P : Measure Ω} {X Y : Ω → ℝ}
    (hXY : X =ᵐ[P] Y) (u : ℝ) :
    P.real {ω | PaperLib.Real.mantissa b (X ω) ≤ u} =
      P.real {ω | PaperLib.Real.mantissa b (Y ω) ≤ u} := by
  refine measureReal_congr ?_
  filter_upwards [hXY] with ω hω
  rw [hω]

private lemma measureReal_leadingDigit_eq_congr {b : ℝ} {P : Measure Ω} {X Y : Ω → ℝ}
    (hXY : X =ᵐ[P] Y) (d : ℕ) :
    P.real {ω | PaperLib.Real.leadingDigit b (X ω) = d} =
      P.real {ω | PaperLib.Real.leadingDigit b (Y ω) = d} := by
  refine measureReal_congr ?_
  filter_upwards [hXY] with ω hω
  rw [hω]

/-- **Weak Benford Law Derivation**: every sequence of random variables satisfying strong Benford
convergence in base $b > 1$ obeys Benford's law for the leading digits. -/
theorem IsStrongBenford.hasBenfordLeadingDigit {b : ℝ} (hb : 1 < b) {X : ℕ → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : ∀ N, AEMeasurable (X N) P)
    (hB : IsStrongBenford b X P) : HasBenfordLeadingDigit b X P := by
  intro d hd1 hdb
  let Y : ℕ → Ω → ℝ := fun N ↦ (hX N).mk (X N)
  have hYm (N : ℕ) : Measurable (Y N) := (hX N).measurable_mk
  have hae (N : ℕ) : X N =ᵐ[P] Y N := (hX N).ae_eq_mk
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hd1_le : (d : ℝ) + 1 ≤ b := hdb
  have hlog_eq :
      _root_.Real.logb b (((d : ℝ) + 1) / d) =
        _root_.Real.logb b ((d : ℝ) + 1) - _root_.Real.logb b d :=
    _root_.Real.logb_div (by positivity) hd_pos.ne'
  rw [hlog_eq, Metric.tendsto_atTop]
  intro ε hε
  have hcont_log : ContinuousAt (_root_.Real.logb b) ((d : ℝ) + 1) :=
    (_root_.Real.continuousAt_log (by positivity)).div_const (_root_.Real.log b)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hcont_log (ε / 2) (half_pos hε)
  set η₁ : ℝ := min (1 / 2) (δ₁ / 2)
  have hη₁_pos : 0 < η₁ := lt_min (by norm_num) (half_pos hδ₁_pos)
  set u₁ : ℝ := (d : ℝ) + 1 - η₁
  have hu₁_mem : u₁ ∈ Set.Icc (1 : ℝ) b :=
    ⟨by linarith [min_le_left (1 / 2 : ℝ) (δ₁ / 2)], by linarith⟩
  have hu₁_close : _root_.Real.logb b ((d : ℝ) + 1) - ε / 2 < _root_.Real.logb b u₁ := by
    have hdist := hδ₁ (show dist u₁ ((d : ℝ) + 1) < δ₁ by
      rw [_root_.Real.dist_eq, abs_lt]
      constructor <;> linarith [min_le_right (1 / 2 : ℝ) (δ₁ / 2)])
    rw [_root_.Real.dist_eq, abs_lt] at hdist
    linarith [hdist.1]
  have hF_u₁ := (hB u₁ hu₁_mem).eventually (Ioi_mem_nhds hu₁_close)
  have hF_d := (hB d ⟨hd_ge1, by linarith⟩).eventually
    (Iio_mem_nhds (by linarith : _root_.Real.logb b d < _root_.Real.logb b d + ε / 2))
  have hlo_ev : ∀ᶠ N in atTop,
      _root_.Real.logb b ((d : ℝ) + 1) - _root_.Real.logb b d - ε <
        P.real {ω | PaperLib.Real.leadingDigit b (X N ω) = d} := by
    refine (hF_u₁.and hF_d).mono fun N ⟨hN₁, hN₂⟩ ↦ ?_
    have hsub : {ω | PaperLib.Real.mantissa b (Y N ω) ≤ u₁} \
        {ω | PaperLib.Real.mantissa b (Y N ω) ≤ d} ⊆
        {ω | PaperLib.Real.leadingDigit b (Y N ω) = d} := by
      intro ω hω
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_le] at hω ⊢
      rw [PaperLib.Real.leadingDigit_eq_iff hb.le]
      exact ⟨hω.2.le, hω.1.trans_lt (by linarith)⟩
    have hdiff_sub : {ω | PaperLib.Real.mantissa b (Y N ω) ≤ d} ⊆
        {ω | PaperLib.Real.mantissa b (Y N ω) ≤ u₁} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      exact le_trans hω (by linarith [min_le_left (1 / 2 : ℝ) (δ₁ / 2)])
    have hle_diff : P.real {ω | PaperLib.Real.mantissa b (Y N ω) ≤ u₁} -
        P.real {ω | PaperLib.Real.mantissa b (Y N ω) ≤ d} ≤
        P.real {ω | PaperLib.Real.leadingDigit b (Y N ω) = d} := by
      rw [← measureReal_sdiff hdiff_sub
        (((PaperLib.Real.measurable_mantissa b).comp (hYm N)) measurableSet_Iic)
        (measure_ne_top P _)]
      exact measureReal_mono hsub
    have hcongr₁ := measureReal_mantissa_le_congr (b := b) (hae N) u₁
    have hcongr₂ := measureReal_mantissa_le_congr (b := b) (hae N) (d : ℝ)
    have hcongr₃ := measureReal_leadingDigit_eq_congr (b := b) (hae N) d
    linarith [hN₁, hN₂]
  have hhi_ev : ∀ᶠ N in atTop,
      P.real {ω | PaperLib.Real.leadingDigit b (X N ω) = d} <
        _root_.Real.logb b ((d : ℝ) + 1) - _root_.Real.logb b d + ε := by
    rcases eq_or_lt_of_le hd1 with rfl | hd_gt1
    · have hF_2 := (hB 2 ⟨by norm_num, by norm_num at hd1_le; exact hd1_le⟩).eventually
        (Iio_mem_nhds (by linarith : _root_.Real.logb b 2 < _root_.Real.logb b 2 + ε))
      refine hF_2.mono fun N hN ↦ ?_
      have hsub : {ω | PaperLib.Real.leadingDigit b (X N ω) = 1} ⊆
          {ω | PaperLib.Real.mantissa b (X N ω) ≤ 2} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq] at hω ⊢
        rw [PaperLib.Real.leadingDigit_eq_iff hb.le] at hω
        exact hω.2.le.trans (by norm_num)
      have hle : P.real {ω | PaperLib.Real.leadingDigit b (X N ω) = 1} ≤
          P.real {ω | PaperLib.Real.mantissa b (X N ω) ≤ 2} := measureReal_mono hsub
      norm_num at hle hN ⊢
      linarith
    · have hcont_d : ContinuousAt (_root_.Real.logb b) (d : ℝ) :=
        (_root_.Real.continuousAt_log hd_pos.ne').div_const (_root_.Real.log b)
      obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hcont_d (ε / 2) (half_pos hε)
      set η₂ : ℝ := min (1 / 2) (δ₂ / 2)
      have hη₂_pos : 0 < η₂ := lt_min (by norm_num) (half_pos hδ₂_pos)
      have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd_gt1
      set u₂ : ℝ := (d : ℝ) - η₂
      have hu₂_mem : u₂ ∈ Set.Icc (1 : ℝ) b :=
        ⟨by linarith [min_le_left (1 / 2 : ℝ) (δ₂ / 2)], by linarith⟩
      have hu₂_close : _root_.Real.logb b d - ε / 2 < _root_.Real.logb b u₂ := by
        have hdist := hδ₂ (show dist u₂ (d : ℝ) < δ₂ by
          rw [_root_.Real.dist_eq, abs_lt]
          constructor <;> linarith [min_le_right (1 / 2 : ℝ) (δ₂ / 2)])
        rw [_root_.Real.dist_eq, abs_lt] at hdist
        linarith [hdist.1]
      have hF_d1 := (hB ((d : ℝ) + 1) ⟨by linarith, hd1_le⟩).eventually
        (Iio_mem_nhds (by linarith : _root_.Real.logb b ((d : ℝ) + 1) <
          _root_.Real.logb b ((d : ℝ) + 1) + ε / 2))
      have hF_u₂ := (hB u₂ hu₂_mem).eventually (Ioi_mem_nhds hu₂_close)
      refine (hF_d1.and hF_u₂).mono fun N ⟨hN₁, hN₂⟩ ↦ ?_
      have hsub : {ω | PaperLib.Real.leadingDigit b (Y N ω) = d} ⊆
          {ω | PaperLib.Real.mantissa b (Y N ω) ≤ (d : ℝ) + 1} \
            {ω | PaperLib.Real.mantissa b (Y N ω) ≤ u₂} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_le] at hω ⊢
        rw [PaperLib.Real.leadingDigit_eq_iff hb.le] at hω
        exact ⟨hω.2.le, by linarith [hω.1]⟩
      have hdiff_sub : {ω | PaperLib.Real.mantissa b (Y N ω) ≤ u₂} ⊆
          {ω | PaperLib.Real.mantissa b (Y N ω) ≤ (d : ℝ) + 1} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq] at hω ⊢
        exact hω.trans (by linarith)
      have hle_diff : P.real {ω | PaperLib.Real.leadingDigit b (Y N ω) = d} ≤
          P.real {ω | PaperLib.Real.mantissa b (Y N ω) ≤ (d : ℝ) + 1} -
            P.real {ω | PaperLib.Real.mantissa b (Y N ω) ≤ u₂} := by
        rw [← measureReal_sdiff hdiff_sub
          (((PaperLib.Real.measurable_mantissa b).comp (hYm N)) measurableSet_Iic)
          (measure_ne_top P _)]
        exact measureReal_mono hsub
      have hcongr₁ := measureReal_mantissa_le_congr (b := b) (hae N) ((d : ℝ) + 1)
      have hcongr₂ := measureReal_mantissa_le_congr (b := b) (hae N) u₂
      have hcongr₃ := measureReal_leadingDigit_eq_congr (b := b) (hae N) d
      linarith [hN₁, hN₂]
  obtain ⟨N₀, hN₀⟩ := (hlo_ev.and hhi_ev).exists_forall_of_atTop
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [_root_.Real.dist_eq, abs_lt]
  exact ⟨by linarith [(hN₀ N hN).1], by linarith [(hN₀ N hN).2]⟩

/-- Base-10 leading-digit law: strong Benford convergence in base 10 implies
$P(\mathrm{leadingDigit}_{10}(X_N) = d) \to \log_{10}((d + 1)/d)$ for all $1 \le d \le 9$. -/
theorem IsStrongBenford.hasBenfordLeadingDigit_ten {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ N, AEMeasurable (X N) P)
    (hB : IsStrongBenford 10 X P) :
    ∀ d : ℕ, 1 ≤ d → d ≤ 9 →
      Tendsto (fun N ↦ P.real {ω | PaperLib.Real.leadingDigit 10 (X N ω) = d}) atTop
        (nhds (_root_.Real.logb 10 (((d : ℝ) + 1) / d))) :=
  (hasBenfordLeadingDigit_iff_ten X P).mp (hB.hasBenfordLeadingDigit (by norm_num) hX)

/-- **Scale invariance** of strong Benford convergence: if $(X_N)$ converges to strong Benford's
law in base $b > 1$ and $c > 0$, then $(c X_N)$ also converges to strong Benford's law. -/
theorem IsStrongBenford.const_mul {b c : ℝ} (hb : 1 < b) (hc : 0 < c) {X : ℕ → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : ∀ N, AEMeasurable (X N) P)
    (hpos : ∀ N, ∀ᵐ ω ∂P, 0 < X N ω) (hB : IsStrongBenford b X P) :
    IsStrongBenford b (fun N ω ↦ c * X N ω) P := by
  have hcm (N : ℕ) : AEMeasurable (fun ω ↦ c * X N ω) P := (hX N).const_mul c
  rw [isStrongBenford_iff_forall_tendsto_integral_stdExp_logb_zero hb hcm]
  have hfour := (isStrongBenford_iff_forall_tendsto_integral_stdExp_logb_zero hb hX).mp hB
  intro h hh
  have hlim : Tendsto (fun N : ℕ ↦
      _root_.CircleMethod.stdExp ((h : ℝ) * _root_.Real.logb b c) *
        ∫ ω, _root_.CircleMethod.stdExp ((h : ℝ) * _root_.Real.logb b (X N ω)) ∂P)
      atTop (nhds 0) := by
    have hmul :=
      (hfour h hh).const_mul (_root_.CircleMethod.stdExp ((h : ℝ) * _root_.Real.logb b c))
    simpa only [mul_zero] using hmul
  refine hlim.congr fun N ↦ ?_
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hpos N] with ω hω
  rw [_root_.Real.logb_mul hc.ne' hω.ne', mul_add, _root_.CircleMethod.stdExp_add]

/-! ### Non-vacuity and separation witnesses -/

/-- Positive witness: constant copies of the identity on `(ℝ, benfordMeasure b)` ($b > 1$)
satisfy `IsStrongBenford b`. -/
theorem isStrongBenford_const_benfordMeasure {b : ℝ} (hb : 1 < b) :
    IsStrongBenford b (fun _ x ↦ x) (benfordMeasure b) := by
  have hM : ∀ _ : ℕ, AEMeasurable (fun x : ℝ ↦ x) (benfordMeasure b) := fun _ ↦ aemeasurable_id
  rw [isStrongBenford_iff_tendsToBenford hb hM]
  exact tendsToBenford_const_of_isBenfordRV (isBenfordRV_id_benfordMeasure hb)

/-- Negative witness: no constant deterministic sequence $(c)$ on a probability space satisfies
`IsStrongBenford b` for any $b > 1$. -/
theorem not_isStrongBenford_const {b : ℝ} (hb : 1 < b) (c : ℝ) (P : Measure Ω)
    [IsProbabilityMeasure P] : ¬ IsStrongBenford b (fun _ _ ↦ c) P := by
  intro hB
  have hT := (isStrongBenford_iff_tendsToBenford hb fun _ ↦ aemeasurable_const).mp hB
  have hB0 : IsBenfordRV b (fun _ ↦ c) P :=
    (tendsToBenford_iff_isBenfordRV_of_identDistrib (Z := fun _ _ ↦ c) (Z₀ := fun _ ↦ c)
      (P := P) fun _ _ ↦ IdentDistrib.refl aemeasurable_const).mp hT
  exact not_isBenfordRV_const hb P c hB0

end EquidistributionAndPortmanteau

end PaperLib.ProbabilityTheory
