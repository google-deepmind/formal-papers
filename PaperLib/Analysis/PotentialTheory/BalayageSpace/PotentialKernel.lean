module

public import PaperLib.Analysis.PotentialTheory.BalayageSpace.HarmonicMeasure
public import PaperLib.MeasureTheory.Function.BoundedBorelMap
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Subharmonicity, the Domination Principle, and Compact Kernel Operators on Balayage Spaces

Subharmonic functions on open sets, the Bliedtner–Hansen domination principle, harmonicity of
kernel potentials off the support of the charge, uniform equicontinuity of potential-kernel
integrals, and compactness of weighted kernel operators on bounded Borel functions on locally
compact Hausdorff second-countable balayage spaces (Bliedtner and Hansen, *Potential Theory — An
Analytic and Probabilistic Approach to Balayage*, Springer, 1986, Chapter III, §4; Hansen,
*Rev. Roumaine Math. Pures Appl.* **66**, 2021, 179–189, §2 & Proposition 4.1).

## Main declarations

* `PaperLib.MeasureTheory.IsSubharmonicOn`, `PaperLib.MeasureTheory.isSubharmonicOn_def`,
  `PaperLib.MeasureTheory.isSubharmonicOn_iff`,
  `PaperLib.MeasureTheory.IsBalayageHarmonicOn.isSubharmonicOn`,
  `PaperLib.MeasureTheory.IsSubharmonicOn.mono`, `PaperLib.MeasureTheory.IsSubharmonicOn.add`,
  `PaperLib.MeasureTheory.IsSubharmonicOn.smul`,
  `PaperLib.MeasureTheory.IsSubharmonicOn.abs_sub_toReal`.
* `PaperLib.MeasureTheory.le_of_isSubharmonicOn_of_le_on_compact`,
  `PaperLib.MeasureTheory.le_of_isContinuousPotential_of_isBalayageHarmonicOn`.
* `PaperLib.MeasureTheory.isBalayageHarmonicOn_compl_lintegral_kernel_mul`,
  `PaperLib.MeasureTheory.tendsto_sup_setLIntegral_kernel_compl`,
  `PaperLib.MeasureTheory.iInf_iSup_setLIntegral_kernel_compl_eq_zero`,
  `PaperLib.MeasureTheory.equicontinuous_lintegral_kernel_mul`,
  `PaperLib.MeasureTheory.isCompactOperator_weightedKernel_of_isCompact_support`.

## References

* Wolfhard Hansen, *Compactness of integral operators and uniform integrability on measure
  spaces*, arXiv:2201.09080 (2022) (source licensed under CC BY 4.0).
-/

open Filter Function MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

public section

/-! ### Subharmonic Functions on Open Sets -/

section SubharmonicOn

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- A function $f : X \to [0, \infty]$ is *subharmonic on $U$* with respect to $(X, W)$ if $f$
is finite on $U$ and satisfies $f(x) \le \int^- z, f(z)\,d\varepsilon_x^{V^c}$ for every
relatively compact open set $V$ with $\overline{V} \subseteq U$ and every $x \in V$. -/
@[expose] def IsSubharmonicOn (W : Set (X → ℝ≥0∞)) [IsBalayageSpace X W] (U : Set X)
    (f : X → ℝ≥0∞) : Prop :=
  (∀ x ∈ U, f x < ⊤) ∧
    ∀ V : Set X, IsOpen V → IsCompact (closure V) → closure V ⊆ U →
      ∀ x ∈ V, f x ≤ ∫⁻ z, f z ∂(balayageMeasure W Vᶜ x)

/-- Unfolding identity for `IsSubharmonicOn`. -/
lemma isSubharmonicOn_def (W : Set (X → ℝ≥0∞)) [IsBalayageSpace X W] (U : Set X)
    (f : X → ℝ≥0∞) :
    IsSubharmonicOn W U f ↔ (∀ x ∈ U, f x < ⊤) ∧
      ∀ V : Set X, IsOpen V → IsCompact (closure V) → closure V ⊆ U →
        ∀ x ∈ V, f x ≤ ∫⁻ z, f z ∂(balayageMeasure W Vᶜ x) := Iff.rfl

@[grind =] lemma isSubharmonicOn_iff {W : Set (X → ℝ≥0∞)} [IsBalayageSpace X W]
    {U : Set X} {f : X → ℝ≥0∞} :
    IsSubharmonicOn W U f ↔ (∀ x ∈ U, f x < ⊤) ∧
      ∀ V : Set X, IsOpen V → IsCompact (closure V) → closure V ⊆ U →
        ∀ x ∈ V, f x ≤ ∫⁻ z, f z ∂(balayageMeasure W Vᶜ x) := Iff.rfl

section API

variable {W : Set (X → ℝ≥0∞)} [IsBalayageSpace X W]

/-- Every function harmonic on $U$ is subharmonic on $U$. -/
theorem IsBalayageHarmonicOn.isSubharmonicOn {U : Set X} {h : X → ℝ≥0∞}
    (hh : IsBalayageHarmonicOn W U h) :
    IsSubharmonicOn W U h :=
  ⟨hh.2.1, fun V hV hVc hVU x hx ↦ (hh.2.2 V hV hVc hVU x hx).ge⟩

/-- Restriction monotonicity of `IsSubharmonicOn` under $U' \subseteq U$. -/
theorem IsSubharmonicOn.mono {U U' : Set X} {f : X → ℝ≥0∞} (hf : IsSubharmonicOn W U f)
    (hsub : U' ⊆ U) : IsSubharmonicOn W U' f :=
  ⟨fun x hx ↦ hf.1 x (hsub hx),
    fun V hV hVc hVU x hx ↦ hf.2 V hV hVc (hVU.trans hsub) x hx⟩

/-- Pointwise sum of two subharmonic functions on $U$ (when the first is measurable) is
subharmonic on $U$. -/
theorem IsSubharmonicOn.add {U : Set X} {f₁ f₂ : X → ℝ≥0∞} (hf₁ : IsSubharmonicOn W U f₁)
    (hf₂ : IsSubharmonicOn W U f₂) (hm₁ : Measurable f₁) : IsSubharmonicOn W U (f₁ + f₂) := by
  refine ⟨fun x hx ↦ ENNReal.add_lt_top.mpr ⟨hf₁.1 x hx, hf₂.1 x hx⟩, fun V hV hVc hVU x hx ↦ ?_⟩
  simp only [Pi.add_apply]; rw [lintegral_add_left hm₁]
  exact add_le_add (hf₁.2 V hV hVc hVU x hx) (hf₂.2 V hV hVc hVU x hx)

/-- Scalar multiple $c \cdot f$ ($c \in \mathbb{R}_{\ge 0}$) of a subharmonic function on $U$ is
subharmonic on $U$. -/
theorem IsSubharmonicOn.smul {U : Set X} {f : X → ℝ≥0∞} (hf : IsSubharmonicOn W U f) (c : ℝ≥0) :
    IsSubharmonicOn W U (c • f) := by
  refine ⟨fun x hx ↦ ENNReal.mul_lt_top ENNReal.coe_lt_top (hf.1 x hx), fun V hV hVc hVU x hx ↦ ?_⟩
  simp only [Pi.smul_apply, ENNReal.smul_def, smul_eq_mul]
  rw [lintegral_const_mul' (c : ℝ≥0∞) f ENNReal.coe_ne_top]
  exact mul_le_mul_of_nonneg_left (hf.2 V hV hVc hVU x hx) zero_le

/-- The absolute difference $|h_1 - h_2|$ of two measurable harmonic functions on $U$ is
subharmonic on $U$. -/
theorem IsSubharmonicOn.abs_sub_toReal {U : Set X} {h₁ h₂ : X → ℝ≥0∞}
    (hh₁ : IsBalayageHarmonicOn W U h₁) (hh₂ : IsBalayageHarmonicOn W U h₂)
    (hm₁ : Measurable h₁) (hm₂ : Measurable h₂) :
    IsSubharmonicOn W U (fun x ↦ ENNReal.ofReal |(h₁ x).toReal - (h₂ x).toReal|) := by
  refine ⟨fun _ _ ↦ ENNReal.ofReal_lt_top, fun V hV hVc hVU x hx ↦ ?_⟩
  let μ := balayageMeasure W Vᶜ x
  have hxU : x ∈ U := hVU (subset_closure hx)
  have hint1 : Integrable (fun z ↦ (h₁ z).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hm₁.aemeasurable
      (hh₁.lintegral_balayageMeasure_eq hV hVc hVU hx ▸ hh₁.ne_top hxU)
  have hint2 : Integrable (fun z ↦ (h₂ z).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hm₂.aemeasurable
      (hh₂.lintegral_balayageMeasure_eq hV hVc hVU hx ▸ hh₂.ne_top hxU)
  have hae1 : ∀ᵐ z ∂μ, h₁ z < ⊤ :=
    ae_lt_top hm₁ (hh₁.lintegral_balayageMeasure_eq hV hVc hVU hx ▸ hh₁.ne_top hxU)
  have hae2 : ∀ᵐ z ∂μ, h₂ z < ⊤ :=
    ae_lt_top hm₂ (hh₂.lintegral_balayageMeasure_eq hV hVc hVU hx ▸ hh₂.ne_top hxU)
  have hmean1 : ∫ z, (h₁ z).toReal ∂μ = (h₁ x).toReal := by
    rw [integral_toReal hm₁.aemeasurable hae1, hh₁.lintegral_balayageMeasure_eq hV hVc hVU hx]
  have hmean2 : ∫ z, (h₂ z).toReal ∂μ = (h₂ x).toReal := by
    rw [integral_toReal hm₂.aemeasurable hae2, hh₂.lintegral_balayageMeasure_eq hV hVc hVU hx]
  have habs_le : |(h₁ x).toReal - (h₂ x).toReal| ≤ ∫ z, |(h₁ z).toReal - (h₂ z).toReal| ∂μ := by
    rw [← hmean1, ← hmean2, ← integral_sub hint1 hint2]
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm fun z ↦ (h₁ z).toReal - (h₂ z).toReal
  exact (ENNReal.ofReal_le_ofReal habs_le).trans_eq
    (ofReal_integral_eq_lintegral_ofReal (hint1.sub hint2).abs
      (Eventually.of_forall fun _ ↦ abs_nonneg _))

end API
end SubharmonicOn

/-! ### Domination Principle -/

section DominationPrinciple

private lemma exists_subset_compactExhaustion {X : Type*} [TopologicalSpace X]
    (K : CompactExhaustion X) {C : Set X} (hC : IsCompact C) :
    ∃ n : ℕ, C ⊆ K n := by
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun n : ℕ ↦ interior (K (n + 1)))
    (fun _ ↦ isOpen_interior) fun z _ ↦ by
      obtain ⟨n, hn⟩ := mem_iUnion.mp (K.iUnion_eq.symm ▸ mem_univ z)
      exact mem_iUnion.mpr ⟨n, K.subset_interior_succ n hn⟩
  exact ⟨t.sup id + 1, ht.trans (iUnion₂_subset fun n hn ↦
    interior_subset.trans (K.subset (Nat.add_le_add_right (Finset.le_sup (f := id) hn) 1)))⟩

section DominationPrincipleMain

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  {W : Set (X → ℝ≥0∞)} [IsBalayageSpace X W]

omit [SecondCountableTopology X] in
private lemma tendsto_sup_setLIntegral_compl_exhaustion {f : X → ℝ≥0∞}
    (hf_vanish : ∀ x : X,
      (⨅ (K : Set X) (_ : IsCompact K), ⨆ A : Set X,
        ∫⁻ z in Kᶜ, f z ∂(balayageMeasure W A x)) = 0)
    (K : CompactExhaustion X) (x : X) :
    Tendsto (fun n : ℕ ↦ ⨆ A : Set X, ∫⁻ z in (K n)ᶜ, f z ∂(balayageMeasure W A x))
      atTop (𝓝 0) := by
  let g : ℕ → ℝ≥0∞ := fun n ↦ ⨆ A : Set X, ∫⁻ z in (K n)ᶜ, f z ∂(balayageMeasure W A x)
  have hg_anti : Antitone g := fun _ _ hmn ↦ iSup_mono fun _ ↦
    lintegral_mono_set (compl_subset_compl.mpr (K.subset hmn))
  have hiInf_eq : (⨅ n : ℕ, g n) = 0 := by
    refine le_antisymm ?_ zero_le
    rw [← hf_vanish x]
    refine le_iInf fun C ↦ le_iInf fun hC ↦ ?_
    obtain ⟨n, hn⟩ := exists_subset_compactExhaustion K hC
    exact (iInf_le g n).trans (iSup_mono fun _ ↦ lintegral_mono_set (compl_subset_compl.mpr hn))
  rw [← hiInf_eq]
  exact tendsto_atTop_iInf hg_anti

/-- **Domination Principle (Bliedtner–Hansen Proposition III.4.3)**: let $L \subseteq X$ be
compact, $u \in W$, and $f : X \to [0, \infty)$ be continuous, finite, subharmonic on $L^c$,
bounded by $u$ on $L$, and vanishing at infinity with respect to exterior balayage integrals.
Then $f \le u$ everywhere on $X$. -/
theorem le_of_isSubharmonicOn_of_le_on_compact {L : Set X} (hL : IsCompact L)
    {u : X → ℝ≥0∞} (hu : u ∈ W) {f : X → ℝ≥0∞}
    (hf_cont : Continuous f) (hf_fin : ∀ x, f x < ⊤) (hf_sub : IsSubharmonicOn W Lᶜ f)
    (hf_le : ∀ z ∈ L, f z ≤ u z)
    (hf_vanish : ∀ x : X,
      (⨅ (K : Set X) (_ : IsCompact K), ⨆ A : Set X,
        ∫⁻ z in Kᶜ, f z ∂(balayageMeasure W A x)) = 0) :
    ∀ x : X, f x ≤ u x := by
  intro x
  obtain ⟨pL, hpL, cL, hcL_pos, hcL_le⟩ :=
    exists_continuousPotential_pos_lower_bound_of_isCompact (W := W) hL
  have h_eps : ∀ ε : ℝ≥0, 0 < ε → f x ≤ u x + (ε : ℝ≥0∞) * pL x := by
    intro ε hε
    let uε : X → ℝ≥0∞ := u + ε • pL
    have huε : uε ∈ W := IsBalayageSpace.add_mem hu (IsBalayageSpace.smul_mem ε hpL.mem)
    have huε_lsc : LowerSemicontinuous uε := IsBalayageSpace.lowerSemicontinuous_mem huε
    let Gε : Set X := {z : X | f z < uε z}
    have hGε_open : IsOpen Gε := isOpen_iff_mem_nhds.mpr fun z hz ↦ by
      obtain ⟨b, hfb, hbu⟩ := exists_between (show f z < uε z from hz)
      filter_upwards [hf_cont.continuousAt.eventually (Iio_mem_nhds hfb), huε_lsc z b hbu]
        with w hw1 hw2 using hw1.trans hw2
    have hL_sub_Gε : L ⊆ Gε := fun z hzL ↦ by
      have hpos : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) * pL z :=
        ENNReal.mul_pos (ENNReal.coe_pos.mpr hε).ne'
          ((ENNReal.coe_pos.mpr hcL_pos).trans_le (hcL_le z hzL)).ne'
      rcases eq_top_or_lt_top (u z) with hu_top | hu_fin
      · change f z < u z + (ε : ℝ≥0∞) * pL z
        rw [hu_top, top_add]
        exact hf_fin z
      · exact (hf_le z hzL).trans_lt (ENNReal.lt_add_right hu_fin.ne hpos.ne')
    obtain ⟨WL, hWL_open, hL_sub_WL, hWL_sub_Gε, _⟩ :=
      exists_open_between_and_isCompact_closure hL hGε_open hL_sub_Gε
    by_cases hxWL : x ∈ closure WL
    · exact (show f x < uε x from hWL_sub_Gε hxWL).le
    · let K := CompactExhaustion.choice X
      have hV_step : ∀ n : ℕ, x ∈ interior (K (n + 1)) →
          f x ≤ uε x + ⨆ A : Set X, ∫⁻ z in (K n)ᶜ, f z ∂(balayageMeasure W A x) := by
        intro n hxn
        let V : Set X := interior (K (n + 1)) \ closure WL
        have hV_open : IsOpen V := isOpen_interior.sdiff isClosed_closure
        have hV_comp : IsCompact (closure V) := (K.isCompact (n + 1)).of_isClosed_subset
          isClosed_closure ((closure_mono Set.sdiff_subset).trans
            ((K.isCompact (n + 1)).isClosed.closure_subset_iff.mpr interior_subset))
        have hV_sub_Lc : closure V ⊆ Lᶜ :=
          (hWL_open.isClosed_compl.closure_subset_iff.mpr
            fun _ (hz : _ ∈ V) hWL ↦ hz.2 (subset_closure hWL)).trans
            (compl_subset_compl.mpr hL_sub_WL)
        let μ := balayageMeasure W Vᶜ x
        have hsub_le : f x ≤ ∫⁻ z in Vᶜ, f z ∂μ := by
          rw [← lintegral_balayageMeasure_compl_eq_setLIntegral_compl hV_open f x]
          exact hf_sub.2 V hV_open hV_comp hV_sub_Lc x ⟨hxn, hxWL⟩
        have hVc_sub : Vᶜ ⊆ Gε ∪ (K n)ᶜ := fun z hz ↦ by
          by_cases hzWL : z ∈ closure WL
          · exact Or.inl (hWL_sub_Gε hzWL)
          · exact Or.inr fun hzKn ↦ hz ⟨K.subset_interior_succ n hzKn, hzWL⟩
        have hGε_le : ∫⁻ z in Gε, f z ∂μ ≤ uε x :=
          (setLIntegral_mono' hGε_open.measurableSet fun _ (hz : f _ < uε _) ↦ hz.le).trans
            ((setLIntegral_le_lintegral Gε uε).trans (lintegral_balayageMeasure_le huε Vᶜ x))
        exact hsub_le.trans ((lintegral_mono_set hVc_sub).trans
          ((lintegral_union_le f Gε (K n)ᶜ).trans (add_le_add hGε_le
            (le_iSup (fun A : Set X ↦ ∫⁻ z in (K n)ᶜ, f z ∂(balayageMeasure W A x)) Vᶜ))))
      have hrhs : Tendsto (fun n : ℕ ↦
          uε x + ⨆ A : Set X, ∫⁻ z in (K n)ᶜ, f z ∂(balayageMeasure W A x))
          atTop (𝓝 (uε x)) := by
        simpa using tendsto_const_nhds.add (tendsto_sup_setLIntegral_compl_exhaustion hf_vanish K x)
      obtain ⟨N, hN⟩ := K.exists_mem x
      exact le_of_tendsto_of_tendsto' tendsto_const_nhds
        (hrhs.comp (tendsto_add_atTop_nat N)) fun n ↦
        hV_step (n + N) (K.subset_interior_succ (n + N) (K.subset (Nat.le_add_left N n) hN))
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  let px : ℝ≥0 := (pL x).toNNReal
  have hpx_coe : (px : ℝ≥0∞) = pL x := ENNReal.coe_toNNReal (hpL.ne_top x)
  have hpx1_pos : 0 < px + 1 := add_pos_of_nonneg_of_pos zero_le zero_lt_one
  refine (h_eps (δ / (px + 1)) (div_pos hδ hpx1_pos)).trans (add_le_add le_rfl ?_)
  rw [← hpx_coe, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) zero_le).trans_eq
    (div_mul_cancel₀ δ hpx1_pos.ne')

/-- **Domination Principle for Continuous Potentials (Bliedtner–Hansen Corollary III.4.5)**: if
$p \in \mathcal{P}(X)$ is harmonic outside a compact set $L \subseteq X$ and $p \le u$ on $L$
for some $u \in W$, then $p \le u$ everywhere on $X$. -/
theorem le_of_isContinuousPotential_of_isBalayageHarmonicOn {L : Set X} (hL : IsCompact L)
    {p u : X → ℝ≥0∞} (hp : p ∈ continuousPotentials W) (hu : u ∈ W)
    (hharm : IsBalayageHarmonicOn W Lᶜ p) (hle : ∀ z ∈ L, p z ≤ u z) :
    ∀ x : X, p x ≤ u x := by
  refine le_of_isSubharmonicOn_of_le_on_compact hL hu hp.continuous hp.lt_top
    hharm.isSubharmonicOn hle fun x ↦ ?_
  refine le_antisymm ?_ zero_le
  rw [← (isPotential_of_mem_continuousPotentials hp).iInf_reduite_compl_eq_zero x]
  exact iInf_mono fun K ↦ iInf_mono fun hK ↦ iSup_le fun A ↦
    setLIntegral_balayageMeasure_le_reduite hK.isClosed.measurableSet.compl p A x

end DominationPrincipleMain

end DominationPrinciple

/-! ### Kernel Potential Harmonicity, Equicontinuity, and Compactness -/

section KernelPotential

/-- **Harmonicity of Kernel Potentials off the Support (Hansen 2021, §2)**: if $G(x, y)$ is
jointly Borel measurable and harmonic in $x$ on $\{y\}^c$ for every $y \in X$, and $g$ is
Borel measurable and supported on $L \subseteq X$ with $x \mapsto \int G(x, y) g(y)\,d\mu(y)$
continuous and finite on $L^c$, then this kernel integral is harmonic on $L^c$. -/
theorem isBalayageHarmonicOn_compl_lintegral_kernel_mul
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {W : Set (X → ℝ≥0∞)} [IsBalayageSpace X W]
    {μ : Measure X} [SFinite μ] {G : X → X → ℝ≥0∞}
    (hG : Measurable (Function.uncurry G))
    (hG_harm : ∀ y, IsBalayageHarmonicOn W {y}ᶜ (fun x ↦ G x y))
    {L : Set X} {g : X → ℝ≥0∞}
    (hg_meas : Measurable g) (hg_supp : ∀ y ∉ L, g y = 0)
    (hg_fin : ∀ x ∈ Lᶜ, (∫⁻ y, G x y * g y ∂μ) < ⊤)
    (hg_cont : ContinuousOn (fun x ↦ ∫⁻ y, G x y * g y ∂μ) Lᶜ) :
    IsBalayageHarmonicOn W Lᶜ (fun x ↦ ∫⁻ y, G x y * g y ∂μ) := by
  refine ⟨hg_cont, hg_fin, fun V hV hVc hVL x hx ↦ ?_⟩
  have hprod_meas : Measurable (Function.uncurry fun z y ↦ G z y * g y) :=
    hG.mul (hg_meas.comp measurable_snd)
  rw [lintegral_lintegral_swap hprod_meas.aemeasurable]
  refine lintegral_congr fun y ↦ ?_
  by_cases hyL : y ∈ L
  · have hV_sub_yc : closure V ⊆ {y}ᶜ :=
      hVL.trans (subset_compl_singleton_iff.mpr fun hyV ↦ hyV hyL)
    have hGy_meas : Measurable (fun x ↦ G x y) := hG.comp measurable_prodMk_right
    rw [lintegral_mul_const (g y) hGy_meas,
      (hG_harm y).lintegral_balayageMeasure_eq hV hVc hV_sub_yc hx]
  · simp [hg_supp y hyL]

private lemma continuous_setLIntegral_kernel_mul_toReal
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    {μ : Measure X} {G : X → X → ℝ≥0∞}
    (hG : Measurable (Function.uncurry G))
    (hG_lsc : ∀ y, LowerSemicontinuous (fun x ↦ G x y))
    {q : X → ℝ≥0∞} (hq_meas : Measurable q)
    (hq_fin : ∀ x, (∫⁻ y, G x y * q y ∂μ) < ⊤)
    (hq_cont : Continuous fun x ↦ (∫⁻ y, G x y * q y ∂μ).toReal)
    {E : Set X} (hE : MeasurableSet E) :
    Continuous fun x ↦ (∫⁻ y in E, G x y * q y ∂μ).toReal := by
  let u : X → ℝ≥0∞ := fun x ↦ ∫⁻ y, G x y * E.indicator q y ∂μ
  let v : X → ℝ≥0∞ := fun x ↦ ∫⁻ y, G x y * Eᶜ.indicator q y ∂μ
  have hGm : ∀ x, Measurable (G x) := fun x ↦ hG.comp measurable_prodMk_left
  have hu_lsc : LowerSemicontinuous u :=
    lowerSemicontinuous_lintegral_mul hGm hG_lsc (hq_meas.indicator hE)
  have hv_lsc : LowerSemicontinuous v :=
    lowerSemicontinuous_lintegral_mul hGm hG_lsc (hq_meas.indicator hE.compl)
  have h1 : ∀ x, u x = ∫⁻ y in E, G x y * q y ∂μ := fun x ↦ by
    rw [← lintegral_indicator hE]
    exact lintegral_congr fun y ↦ by by_cases hy : y ∈ E <;> simp [hy]
  have h2 : ∀ x, v x = ∫⁻ y in Eᶜ, G x y * q y ∂μ := fun x ↦ by
    rw [← lintegral_indicator hE.compl]
    exact lintegral_congr fun y ↦ by by_cases hy : y ∈ E <;> simp [hy]
  have huv_eq : ∀ x, u x + v x = ∫⁻ y, G x y * q y ∂μ := fun x ↦ by
    rw [h1 x, h2 x, lintegral_add_compl (fun y ↦ G x y * q y) hE]
  rw [show (fun x ↦ (∫⁻ y in E, G x y * q y ∂μ).toReal) = fun x ↦ (u x).toReal from
    funext fun x ↦ congr_arg ENNReal.toReal (h1 x).symm]
  exact (continuous_of_lowerSemicontinuous_add hu_lsc hv_lsc
    (fun x ↦ huv_eq x ▸ hq_fin x) (by simpa [huv_eq] using hq_cont)).2.2.1

private lemma abs_sub_setIntegral_kernel_le_sum
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {G : X → X → ℝ≥0∞}
    (hG : Measurable (Function.uncurry G)) {q : X → ℝ≥0∞} (hq_meas : Measurable q)
    (hq_fin : ∀ x, (∫⁻ y, G x y * q y ∂μ) < ⊤)
    (E : Set X) (x x₀ : X) {f : BoundedBorelMap X ℝ} (hf1 : ‖f‖ ≤ 1) :
    |(∫ y in E, f y * (G x y * q y).toReal ∂μ) -
        (∫ y in E, f y * (G x₀ y * q y).toReal ∂μ)| ≤
      (∫⁻ y in E, G x y * q y ∂μ).toReal + (∫⁻ y in E, G x₀ y * q y ∂μ).toReal := by
  have hterm : ∀ z, |∫ y in E, f y * (G z y * q y).toReal ∂μ| ≤
      (∫⁻ y in E, G z y * q y ∂μ).toReal := fun z ↦ by
    have hm : Measurable fun y ↦ G z y * q y := (hG.comp measurable_prodMk_left).mul hq_meas
    have hg : Integrable (fun y ↦ (G z y * q y).toReal) (μ.restrict E) :=
      (integrable_toReal_of_lintegral_ne_top hm.aemeasurable (hq_fin z).ne).integrableOn
    have hfn : Integrable (fun y ↦ f y * (G z y * q y).toReal) (μ.restrict E) :=
      hg.bdd_mul f.measurable.aestronglyMeasurable
        (Eventually.of_forall fun y ↦ by
          simpa only [Real.norm_eq_abs] using (f.norm_coe_le_norm y).trans hf1)
    have hnorm : |∫ y in E, f y * (G z y * q y).toReal ∂μ| ≤
        ∫ y in E, (G z y * q y).toReal ∂μ := by
      refine (norm_integral_le_integral_norm _).trans (integral_mono hfn.norm hg fun y ↦ ?_)
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_of_le_one_left ENNReal.toReal_nonneg ((f.norm_coe_le_norm y).trans hf1)
    exact hnorm.trans_eq (integral_toReal hm.aemeasurable
      (ae_lt_top hm ((setLIntegral_le_lintegral E _).trans_lt (hq_fin z)).ne))
  exact (abs_sub _ _).trans (add_le_add (hterm x) (hterm x₀))

private lemma abs_sub_setIntegral_kernel_le_abs
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {G : X → X → ℝ≥0∞}
    (hG : Measurable (Function.uncurry G)) {q : X → ℝ≥0∞} (hq_meas : Measurable q)
    (hq_fin : ∀ x, (∫⁻ y, G x y * q y ∂μ) < ⊤)
    (E : Set X) (x x₀ : X) {f : BoundedBorelMap X ℝ} (hf1 : ‖f‖ ≤ 1) :
    |(∫ y in E, f y * (G x y * q y).toReal ∂μ) -
        (∫ y in E, f y * (G x₀ y * q y).toReal ∂μ)| ≤
      ∫ y in E, |(G x y * q y).toReal - (G x₀ y * q y).toReal| ∂μ := by
  have hint_g : ∀ z, Integrable (fun y ↦ (G z y * q y).toReal) (μ.restrict E) := fun z ↦
    (integrable_toReal_of_lintegral_ne_top
      ((hG.comp measurable_prodMk_left).mul hq_meas).aemeasurable (hq_fin z).ne).integrableOn
  have hint_fg : ∀ z, Integrable (fun y ↦ f y * (G z y * q y).toReal) (μ.restrict E) := fun z ↦
    (hint_g z).bdd_mul f.measurable.aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by
        simpa only [Real.norm_eq_abs] using (f.norm_coe_le_norm y).trans hf1)
  rw [← integral_sub (hint_fg x) (hint_fg x₀)]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono ((hint_fg x).sub (hint_fg x₀)).norm ((hint_g x).sub (hint_g x₀)).norm
      fun y ↦ ?_)
  simp only [Real.norm_eq_abs, Pi.sub_apply, ← mul_sub, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) ((f.norm_coe_le_norm y).trans hf1)

private lemma pointwise_slice_abs_le
    {g_x g_0 q_y : ℝ≥0∞} {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (h0_lo : ENNReal.ofReal c ≤ g_0) (h0_hi : g_0 < ENNReal.ofReal (c + δ))
    (hq_lt : q_y < ⊤) (hgx_lt : g_x * q_y < ⊤) :
    |(g_x * q_y).toReal - (g_0 * q_y).toReal| ≤
      ((g_x * q_y).toReal - c * (q_y).toReal) +
        2 * ((ENNReal.ofReal c - (g_x ⊓ ENNReal.ofReal c)) * q_y).toReal +
        δ * (q_y).toReal := by
  rcases eq_or_ne q_y 0 with rfl | hq0
  · simp
  · have hgx_fin : g_x < ⊤ := by
      rcases ENNReal.mul_lt_top_iff.mp hgx_lt with ⟨h, _⟩ | rfl | hq0'
      · exact h
      · simp
      · exact absurd hq0' hq0
    have hg0_fin : g_0 < ⊤ := h0_hi.trans ENNReal.ofReal_lt_top
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_sub_of_le inf_le_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hc.le]
    set u := g_x.toReal; set v := g_0.toReal; set r := q_y.toReal
    have hr : 0 ≤ r := ENNReal.toReal_nonneg
    have hcv : c ≤ v := by
      simpa [ENNReal.toReal_ofReal hc.le] using
        (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hg0_fin.ne).mpr h0_lo
    have hvc : v ≤ c + δ := by
      simpa [ENNReal.toReal_ofReal (show 0 ≤ c + δ by linarith)] using
        (ENNReal.toReal_le_toReal hg0_fin.ne ENNReal.ofReal_ne_top).mpr h0_hi.le
    have hmin_eq : (g_x ⊓ ENNReal.ofReal c).toReal = min u c := by
      rcases le_total g_x (ENNReal.ofReal c) with h | h
      · have hR : u ≤ c :=
          ((ENNReal.toReal_le_toReal hgx_fin.ne ENNReal.ofReal_ne_top).mpr h).trans_eq
            (ENNReal.toReal_ofReal hc.le)
        rw [inf_eq_left.mpr h, min_eq_left hR]
      · have hR : c ≤ u :=
          (ENNReal.toReal_ofReal hc.le).symm.trans_le
            ((ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hgx_fin.ne).mpr h)
        rw [inf_eq_right.mpr h, min_eq_right hR]
        exact ENNReal.toReal_ofReal hc.le
    rw [hmin_eq]
    have hreal : |u - v| ≤ (u - c) + 2 * (c - min u c) + δ := by
      rcases le_total u c with huc | huc
      · rw [min_eq_left huc, abs_of_nonpos (by linarith)]; linarith
      · rw [min_eq_right huc]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hmul : |u * r - v * r| ≤ ((u - c) + 2 * (c - min u c) + δ) * r := by
      rw [← sub_mul, abs_mul, abs_of_nonneg hr]
      exact mul_le_mul_of_nonneg_right hreal hr
    linarith

private lemma slice_band_eventually_le
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    {μ : Measure X} {G : X → X → ℝ≥0∞}
    (hG : Measurable (Function.uncurry G))
    (hG_lsc : ∀ y, LowerSemicontinuous (fun x ↦ G x y))
    {q : X → ℝ≥0∞} (hq_meas : Measurable q)
    (hq_fin : ∀ x, (∫⁻ y, G x y * q y ∂μ) < ⊤)
    (hq_cont : Continuous fun x ↦ (∫⁻ y, G x y * q y ∂μ).toReal)
    (x₀ : X) {c δ η : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hη : 0 < η) :
    let E : Set X := {y : X | ENNReal.ofReal c ≤ G x₀ y ∧ G x₀ y < ENNReal.ofReal (c + δ)}
    ∀ᶠ x in 𝓝 x₀,
      ∫ y in E, |(G x y * q y).toReal - (G x₀ y * q y).toReal| ∂μ ≤
        2 * δ * (∫ y in E, (q y).toReal ∂μ) + η := by
  intro E
  have hGm0 : Measurable (G x₀) := hG.comp measurable_prodMk_left
  have hE : MeasurableSet E :=
    (measurableSet_le measurable_const hGm0).inter (measurableSet_lt hGm0 measurable_const)
  have hc_pos : (0 : ℝ≥0∞) < ENNReal.ofReal c := ENNReal.ofReal_pos.mpr hc
  have hq_lint_lt : ∫⁻ y in E, q y ∂μ < ⊤ := by
    have hmul : ENNReal.ofReal c * ∫⁻ y in E, q y ∂μ ≤ ∫⁻ y, G x₀ y * q y ∂μ := by
      rw [← lintegral_const_mul _ hq_meas]
      exact (setLIntegral_mono' hE fun y hy ↦
        mul_le_mul_of_nonneg_right hy.1 zero_le).trans (setLIntegral_le_lintegral E _)
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top hc_pos.ne'] at hmul
    exact (hq_fin x₀).not_ge hmul
  have hint_q : Integrable (fun y ↦ (q y).toReal) (μ.restrict E) :=
    integrable_toReal_of_lintegral_ne_top hq_meas.aemeasurable hq_lint_lt.ne
  have hae_q : ∀ᵐ y ∂(μ.restrict E), q y < ⊤ := ae_lt_top hq_meas hq_lint_lt.ne
  have hint_g : ∀ z, Integrable (fun y ↦ (G z y * q y).toReal) (μ.restrict E) := fun z ↦
    (integrable_toReal_of_lintegral_ne_top
      ((hG.comp measurable_prodMk_left).mul hq_meas).aemeasurable (hq_fin z).ne).integrableOn
  let w : X → X → ℝ≥0∞ := fun x y ↦ (ENNReal.ofReal c - (G x y ⊓ ENNReal.ofReal c)) * q y
  have hw_meas : ∀ x, Measurable (w x) := fun x ↦
    (measurable_const.sub ((hG.comp measurable_prodMk_left).min measurable_const)).mul hq_meas
  have hw_le_cq : ∀ x y, w x y ≤ ENNReal.ofReal c * q y := fun _ _ ↦
    mul_le_mul_of_nonneg_right tsub_le_self zero_le
  have hcq_lint_lt : ∫⁻ y in E, ENNReal.ofReal c * q y ∂μ < ⊤ := by
    rw [lintegral_const_mul _ hq_meas]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hq_lint_lt
  have hlim_w : ∀ᶠ x in 𝓝 x₀, (∫⁻ y in E, w x y ∂μ).toReal < η / 4 := by
    have htend0 : Tendsto (fun x ↦ ∫⁻ y in E, w x y ∂μ) (𝓝 x₀) (𝓝 0) := by
      refine tendsto_nhds_iff_seq_tendsto.mpr fun u hu ↦ ?_
      have hlimsup_le : limsup (fun n ↦ ∫⁻ y in E, w (u n) y ∂μ) atTop ≤ 0 := by
        refine (limsup_lintegral_le (μ := μ.restrict E) (fun y ↦ ENNReal.ofReal c * q y)
          (fun n ↦ hw_meas (u n)) (fun n ↦ Eventually.of_forall (hw_le_cq (u n)))
          hcq_lint_lt.ne).trans ?_
        have hae_zero : ∀ᵐ y ∂(μ.restrict E), limsup (fun n ↦ w (u n) y) atTop = 0 := by
          filter_upwards [ae_restrict_mem hE, hae_q] with y hyE hyq
          have hwy : Tendsto (fun n ↦ w (u n) y) atTop (𝓝 0) := by
            rcases eq_or_ne (q y) 0 with hq0 | _hq0
            · simp [w, hq0]
            · refine ENNReal.tendsto_nhds_zero.mpr fun ε₀ hε₀ ↦ ?_
              have hdiv_pos : 0 < ε₀ / (q y + 1) :=
                ENNReal.div_pos hε₀.ne' (ENNReal.add_ne_top.mpr ⟨hyq.ne, ENNReal.one_ne_top⟩)
              have hlt_c : ENNReal.ofReal c - ε₀ / (q y + 1) < ENNReal.ofReal c :=
                ENNReal.sub_lt_self ENNReal.ofReal_ne_top hc_pos.ne' hdiv_pos.ne'
              filter_upwards [hu.eventually
                (hG_lsc y x₀ (ENNReal.ofReal c - ε₀ / (q y + 1)) (hlt_c.trans_le hyE.1))] with
                n hn
              have hsub_le : ENNReal.ofReal c - (G (u n) y ⊓ ENNReal.ofReal c) ≤
                  ε₀ / (q y + 1) := by
                refine tsub_le_iff_right.mpr ?_
                rcases le_total (G (u n) y) (ENNReal.ofReal c) with hle | hle
                · rw [inf_eq_left.mpr hle]
                  exact (tsub_le_iff_right.mp hn.le).trans (add_comm _ _).le
                · rw [inf_eq_right.mpr hle]
                  exact le_add_self
              calc
                w (u n) y ≤ (ε₀ / (q y + 1)) * q y := mul_le_mul_of_nonneg_right hsub_le zero_le
                _ ≤ (ε₀ / (q y + 1)) * (q y + 1) := mul_le_mul_of_nonneg_left le_self_add zero_le
                _ ≤ ε₀ := (mul_comm _ _).trans_le ENNReal.mul_div_le
          exact hwy.limsup_eq
        rw [lintegral_congr_ae hae_zero, lintegral_zero]
      exact tendsto_order.mpr ⟨fun _ ha ↦ (not_lt_of_ge zero_le ha).elim,
        fun _ ha ↦ eventually_lt_of_limsup_lt (hlimsup_le.trans_lt ha)⟩
    have htendR : Tendsto (fun x ↦ (∫⁻ y in E, w x y ∂μ).toReal) (𝓝 x₀) (𝓝 0) :=
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend0
    exact htendR.eventually (Iio_mem_nhds (by linarith))
  have hcont_E := continuous_setLIntegral_kernel_mul_toReal hG hG_lsc hq_meas hq_fin hq_cont hE
  have hlim_uE : ∀ᶠ x in 𝓝 x₀,
      (∫⁻ y in E, G x y * q y ∂μ).toReal ≤ (∫⁻ y in E, G x₀ y * q y ∂μ).toReal + η / 2 :=
    (hcont_E.continuousAt.eventually
      (Iio_mem_nhds (by linarith :
        (∫⁻ y in E, G x₀ y * q y ∂μ).toReal <
          (∫⁻ y in E, G x₀ y * q y ∂μ).toReal + η / 2))).mono fun _ h ↦ h.le
  have huE0_le : (∫⁻ y in E, G x₀ y * q y ∂μ).toReal ≤
      (c + δ) * ∫ y in E, (q y).toReal ∂μ := by
    have hae0 : ∀ᵐ y ∂(μ.restrict E), G x₀ y * q y < ⊤ :=
      ae_lt_top (hGm0.mul hq_meas) ((setLIntegral_le_lintegral E _).trans_lt (hq_fin x₀)).ne
    have h_eq0 : (∫⁻ y in E, G x₀ y * q y ∂μ).toReal = ∫ y in E, (G x₀ y * q y).toReal ∂μ :=
      (integral_toReal (hGm0.mul hq_meas).aemeasurable hae0).symm
    rw [h_eq0, ← integral_const_mul (c + δ) fun y ↦ (q y).toReal]
    refine integral_mono_ae (hint_g x₀) (hint_q.const_mul _) ?_
    filter_upwards [ae_restrict_mem hE, hae_q] with y hyE _hyq
    rcases eq_or_ne (q y) 0 with hq0 | _hq0
    · simp [hq0]
    · have hvc : (G x₀ y).toReal ≤ c + δ := by
        simpa [ENNReal.toReal_ofReal (by linarith : 0 ≤ c + δ)] using
          (ENNReal.toReal_le_toReal (hyE.2.trans ENNReal.ofReal_lt_top).ne
            ENNReal.ofReal_ne_top).mpr hyE.2.le
      rw [ENNReal.toReal_mul]
      exact mul_le_mul_of_nonneg_right hvc ENNReal.toReal_nonneg
  filter_upwards [hlim_w, hlim_uE] with x hwx hux
  have hae_gx : ∀ᵐ y ∂(μ.restrict E), G x y * q y < ⊤ :=
    ae_lt_top ((hG.comp measurable_prodMk_left).mul hq_meas)
      ((setLIntegral_le_lintegral E _).trans_lt (hq_fin x)).ne
  have hint_w : Integrable (fun y ↦ (w x y).toReal) (μ.restrict E) :=
    integrable_toReal_of_lintegral_ne_top (hw_meas x).aemeasurable
      ((lintegral_mono (hw_le_cq x)).trans_lt hcq_lint_lt).ne
  have hae_w : ∀ᵐ y ∂(μ.restrict E), w x y < ⊤ :=
    ae_lt_top (hw_meas x) ((lintegral_mono (hw_le_cq x)).trans_lt hcq_lint_lt).ne
  have hmono_int : ∫ y in E, |(G x y * q y).toReal - (G x₀ y * q y).toReal| ∂μ ≤
      ∫ y in E, (((G x y * q y).toReal - c * (q y).toReal) +
        2 * (w x y).toReal + δ * (q y).toReal) ∂μ := by
    refine integral_mono_ae ((hint_g x).sub (hint_g x₀)).norm
      (((hint_g x).sub (hint_q.const_mul c)).add (hint_w.const_mul 2) |>.add (hint_q.const_mul δ))
      ?_
    filter_upwards [ae_restrict_mem hE, hae_q, hae_gx] with y hyE hyq hgx
    simpa only [Real.norm_eq_abs] using pointwise_slice_abs_le hc hδ hyE.1 hyE.2 hyq hgx
  have h12 : Integrable (fun y ↦ (G x y * q y).toReal - c * (q y).toReal + 2 * (w x y).toReal)
      (μ.restrict E) := ((hint_g x).sub (hint_q.const_mul c)).add (hint_w.const_mul 2)
  have hlin_int : ∫ y in E, (((G x y * q y).toReal - c * (q y).toReal) +
        2 * (w x y).toReal + δ * (q y).toReal) ∂μ =
      (∫⁻ y in E, G x y * q y ∂μ).toReal - c * (∫ y in E, (q y).toReal ∂μ) +
        2 * (∫⁻ y in E, w x y ∂μ).toReal + δ * (∫ y in E, (q y).toReal ∂μ) := by
    have h_gx_eq : ∫ y in E, (G x y * q y).toReal ∂μ = (∫⁻ y in E, G x y * q y ∂μ).toReal :=
      integral_toReal ((hG.comp measurable_prodMk_left).mul hq_meas).aemeasurable hae_gx
    have hsub_int : ∫ y in E, ((G x y * q y).toReal - c * (q y).toReal) ∂μ =
        (∫⁻ y in E, G x y * q y ∂μ).toReal - c * ∫ y in E, (q y).toReal ∂μ := by
      rw [integral_sub (hint_g x) (hint_q.const_mul c), integral_const_mul, h_gx_eq]
    have hw_int : ∫ y in E, 2 * (w x y).toReal ∂μ = 2 * (∫⁻ y in E, w x y ∂μ).toReal := by
      rw [integral_const_mul, integral_toReal (hw_meas x).aemeasurable hae_w]
    have hδ_int : ∫ y in E, δ * (q y).toReal ∂μ = δ * ∫ y in E, (q y).toReal ∂μ :=
      integral_const_mul δ _
    rw [integral_add h12 (hint_q.const_mul δ),
      integral_add (f := fun y ↦ (G x y * q y).toReal - c * (q y).toReal)
        (g := fun y ↦ 2 * (w x y).toReal) ((hint_g x).sub (hint_q.const_mul c))
        (hint_w.const_mul 2),
      hsub_int, hw_int, hδ_int]
  rw [hlin_int] at hmono_int
  linarith

/-- **Uniform Equicontinuity of Potential-Kernel Integrals (Hansen 2021, §2)**: if $G(x, y)$ is
jointly Borel measurable and lower semicontinuous in $x$, $q \ge 0$ is Borel measurable, and
$x \mapsto \int G(x, y) q(y)\,d\mu(y)$ is everywhere finite with continuous `.toReal`, then
the operators $f \mapsto \int f(y) G(\cdot, y) q(y)\,d\mu(y)$ map the unit ball of
`BoundedBorelMap X ℝ` into an equicontinuous family at every $x_0 \in X$. -/
theorem equicontinuous_lintegral_kernel_mul
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    {μ : Measure X} {G : X → X → ℝ≥0∞}
    (hG : Measurable (Function.uncurry G))
    (hG_lsc : ∀ y, LowerSemicontinuous (fun x ↦ G x y))
    {q : X → ℝ≥0∞} (hq_meas : Measurable q)
    (hq_fin : ∀ x, (∫⁻ y, G x y * q y ∂μ) < ⊤)
    (hq_cont : Continuous fun x ↦ (∫⁻ y, G x y * q y ∂μ).toReal)
    (x₀ : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 x₀, ∀ x ∈ U, ∀ f : BoundedBorelMap X ℝ, ‖f‖ ≤ 1 →
      |(∫ y, f y * (G x y * q y).toReal ∂μ) - (∫ y, f y * (G x₀ y * q y).toReal ∂μ)| ≤ ε := by
  let η : ℝ := ε / 8
  have hη : 0 < η := by positivity
  have hGm0 : Measurable (G x₀) := hG.comp measurable_prodMk_left
  let Z₀ : Set X := {y : X | G x₀ y = 0}
  have hZ₀ : MeasurableSet Z₀ := measurableSet_eq_fun hGm0 measurable_const
  have hZ₀_0 : (∫⁻ y in Z₀, G x₀ y * q y ∂μ).toReal = 0 := by
    have hzero : ∫⁻ y in Z₀, G x₀ y * q y ∂μ = 0 :=
      (setLIntegral_congr_fun hZ₀ fun y (hy : G x₀ y = 0) ↦ by rw [hy, zero_mul]).trans (by simp)
    simp [hzero]
  have hcont_Z₀ := continuous_setLIntegral_kernel_mul_toReal hG hG_lsc hq_meas hq_fin hq_cont hZ₀
  have hU_Z₀ : ∀ᶠ x in 𝓝 x₀, (∫⁻ y in Z₀, G x y * q y ∂μ).toReal < η :=
    hcont_Z₀.continuousAt.eventually (Iio_mem_nhds (by linarith))
  let A : ℕ → Set X := fun n ↦
    {y : X | 0 < G x₀ y ∧
      (G x₀ y < ENNReal.ofReal ((n : ℝ) + 1)⁻¹ ∨ ENNReal.ofReal ((n : ℝ) + 1) ≤ G x₀ y)}
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦
    (measurableSet_lt measurable_const hGm0).inter
      ((measurableSet_lt hGm0 measurable_const).union (measurableSet_le measurable_const hGm0))
  have htend_A : Tendsto (fun n ↦ ∫⁻ y in A n, G x₀ y * q y ∂μ) atTop (𝓝 0) := by
    rw [show (fun n ↦ ∫⁻ y in A n, G x₀ y * q y ∂μ) =
        fun n ↦ ∫⁻ y, (A n).indicator (fun z ↦ G x₀ z * q z) y ∂μ from
      funext fun n ↦ (lintegral_indicator (hA_meas n) _).symm,
      show (0 : ℝ≥0∞) = ∫⁻ _ : X, 0 ∂μ by simp]
    refine tendsto_lintegral_of_dominated_convergence (fun y ↦ G x₀ y * q y)
      (fun n ↦ ((hGm0.mul hq_meas).indicator (hA_meas n)))
      (fun n ↦ Eventually.of_forall fun y ↦ indicator_le_self _ _ y) (hq_fin x₀).ne ?_
    filter_upwards [ae_lt_top (hGm0.mul hq_meas) (hq_fin x₀).ne] with y hy_fin
    rcases eq_or_ne (G x₀ y) 0 with hg0 | hg0
    · simp [A, hg0]
    · rcases eq_or_ne (q y) 0 with hq0 | hq0
      · exact tendsto_const_nhds.congr fun n ↦ by
          by_cases hyA : y ∈ A n <;> simp [hyA, hq0]
      · have hg_lt : G x₀ y < ⊤ := by
          rcases ENNReal.mul_lt_top_iff.mp hy_fin with ⟨h, _⟩ | h | h
          · exact h
          · exact absurd h hg0
          · exact absurd h hq0
        obtain ⟨N₁, hN₁⟩ := exists_nat_gt (G x₀ y).toReal
        obtain ⟨N₂, hN₂⟩ := exists_nat_gt (G x₀ y).toReal⁻¹
        refine tendsto_atTop_of_eventually_const (i₀ := max N₁ N₂) fun n hn ↦ ?_
        have hnotA : y ∉ A n := by
          rintro ⟨_, hlt | hge⟩
          · have h2 : (G x₀ y).toReal⁻¹ < (n : ℝ) + 1 := by
              have hle : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right N₁ N₂).trans hn
              linarith
            have hg_pos : 0 < (G x₀ y).toReal := ENNReal.toReal_pos hg0 hg_lt.ne
            have hlt_r : (G x₀ y).toReal < ((n : ℝ) + 1)⁻¹ := by
              simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ ((n : ℝ) + 1)⁻¹)] using
                (ENNReal.toReal_lt_toReal hg_lt.ne ENNReal.ofReal_ne_top).mpr hlt
            have hmul : ((n : ℝ) + 1) * (G x₀ y).toReal < 1 :=
              (lt_div_iff₀' (by positivity)).mp (by simpa [div_eq_mul_inv] using hlt_r)
            have hmul2 : 1 < ((n : ℝ) + 1) * (G x₀ y).toReal :=
              (inv_lt_iff_one_lt_mul₀ hg_pos).mp h2
            linarith
          · have h1 : (G x₀ y).toReal < (n : ℝ) + 1 := by
              have hle : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left N₁ N₂).trans hn
              linarith
            have hge_r : (n : ℝ) + 1 ≤ (G x₀ y).toReal := by
              simpa [ENNReal.toReal_ofReal (by positivity : 0 ≤ (n : ℝ) + 1)] using
                (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hg_lt.ne).mpr hge
            linarith
        simp [hnotA]
  have htend_AR : Tendsto (fun n ↦ (∫⁻ y in A n, G x₀ y * q y ∂μ).toReal) atTop (𝓝 0) := by
    have hcomp : (fun n ↦ (∫⁻ y in A n, G x₀ y * q y ∂μ).toReal) =
        ENNReal.toReal ∘ fun n ↦ ∫⁻ y in A n, G x₀ y * q y ∂μ := rfl
    rw [hcomp]
    simpa using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend_A
  obtain ⟨N, hNR, hN1⟩ :=
    ((htend_AR.eventually (Iio_mem_nhds hη)).and (eventually_ge_atTop 1)).exists
  let R : Set X := A N
  have hR : MeasurableSet R := hA_meas N
  have hcont_R := continuous_setLIntegral_kernel_mul_toReal hG hG_lsc hq_meas hq_fin hq_cont hR
  have hU_R : ∀ᶠ x in 𝓝 x₀, (∫⁻ y in R, G x y * q y ∂μ).toReal < η :=
    hcont_R.continuousAt.eventually (Iio_mem_nhds hNR)
  let a : ℝ := ((N : ℝ) + 1)⁻¹
  let b : ℝ := (N : ℝ) + 1
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hab : a < b := by
    have hN_ge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have h1 : (1 : ℝ) < (N : ℝ) + 1 := by linarith
    exact (inv_lt_one_of_one_lt₀ h1).trans h1
  let M : Set X := {y : X | ENNReal.ofReal a ≤ G x₀ y ∧ G x₀ y < ENNReal.ofReal b}
  have hM : MeasurableSet M :=
    (measurableSet_le measurable_const hGm0).inter (measurableSet_lt hGm0 measurable_const)
  have hqM_lt : ∫⁻ y in M, q y ∂μ < ⊤ := by
    have hmul : ENNReal.ofReal a * ∫⁻ y in M, q y ∂μ ≤ ∫⁻ y, G x₀ y * q y ∂μ := by
      rw [← lintegral_const_mul _ hq_meas]
      exact (setLIntegral_mono' hM fun y hy ↦
        mul_le_mul_of_nonneg_right hy.1 zero_le).trans (setLIntegral_le_lintegral M _)
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha_pos).ne'] at hmul
    exact (hq_fin x₀).not_ge hmul
  let QM : ℝ := ∫ y in M, (q y).toReal ∂μ
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * (b - a) * (QM + 1) / η)
  let k : ℕ := m + 1
  have hk_pos : (0 : ℝ) < k := by positivity
  let δ : ℝ := (b - a) / k
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hab) hk_pos
  let c : ℕ → ℝ := fun i ↦ a + i * δ
  let E : ℕ → Set X := fun i ↦
    {y : X | ENNReal.ofReal (c i) ≤ G x₀ y ∧ G x₀ y < ENNReal.ofReal (c (i + 1))}
  have hE_meas : ∀ i, MeasurableSet (E i) := fun i ↦
    (measurableSet_le measurable_const hGm0).inter (measurableSet_lt hGm0 measurable_const)
  have hU_slices : ∀ᶠ x in 𝓝 x₀, ∀ i ∈ Finset.range k,
      ∫ y in E i, |(G x y * q y).toReal - (G x₀ y * q y).toReal| ∂μ ≤
        2 * δ * (∫ y in E i, (q y).toReal ∂μ) + η / k := by
    refine (eventually_all_finset (Finset.range k)).mpr fun i _ ↦ ?_
    have hci : 0 < c i := by dsimp [c]; positivity
    have hci1 : c (i + 1) = c i + δ := by dsimp [c]; push_cast; ring
    simpa only [E, hci1] using
      slice_band_eventually_le hG hG_lsc hq_meas hq_fin hq_cont x₀ hci hδ_pos (div_pos hη hk_pos)
  have hev : ∀ᶠ x in 𝓝 x₀, ∀ f : BoundedBorelMap X ℝ, ‖f‖ ≤ 1 →
      |(∫ y, f y * (G x y * q y).toReal ∂μ) - (∫ y, f y * (G x₀ y * q y).toReal ∂μ)| ≤ ε := by
    filter_upwards [hU_Z₀, hU_R, hU_slices] with x hxZ₀ hxR hxM f hf1
    have hint_fg : ∀ z, Integrable (fun y ↦ f y * (G z y * q y).toReal) μ := fun z ↦
      (integrable_toReal_of_lintegral_ne_top
        ((hG.comp measurable_prodMk_left).mul hq_meas).aemeasurable (hq_fin z).ne).bdd_mul
        f.measurable.aestronglyMeasurable
        (Eventually.of_forall fun y ↦ by
          simpa only [Real.norm_eq_abs] using (f.norm_coe_le_norm y).trans hf1)
    have hpart : Z₀ ∪ (R ∪ M) = univ := by
      ext y
      simp only [mem_union, mem_univ, iff_true]
      by_cases hy0 : G x₀ y = 0
      · exact Or.inl hy0
      · have hy_pos : 0 < G x₀ y := pos_iff_ne_zero.mpr hy0
        by_cases hyR : y ∈ R
        · exact Or.inr (Or.inl hyR)
        · exact Or.inr (Or.inr ⟨not_lt.mp fun h ↦ hyR ⟨hy_pos, Or.inl h⟩,
            not_le.mp fun h ↦ hyR ⟨hy_pos, Or.inr h⟩⟩)
    have hdisj1 : Disjoint Z₀ (R ∪ M) := disjoint_left.mpr fun y (hy0 : G x₀ y = 0) hRM ↦ by
      rcases hRM with ⟨hpos, _⟩ | ⟨hlo, _⟩
      · exact hpos.ne' hy0
      · exact (ENNReal.ofReal_pos.mpr ha_pos).not_ge (hy0 ▸ hlo)
    have hdisj2 : Disjoint R M := disjoint_left.mpr fun y hyR hyM ↦ by
      rcases hyR.2 with hlt | hge
      · exact not_lt_of_ge hyM.1 hlt
      · exact not_le_of_gt hyM.2 hge
    have hsplit_all : ∀ z, ∫ y, f y * (G z y * q y).toReal ∂μ =
        (∫ y in Z₀, f y * (G z y * q y).toReal ∂μ) +
        ((∫ y in R, f y * (G z y * q y).toReal ∂μ) +
         ∫ y in M, f y * (G z y * q y).toReal ∂μ) := fun z ↦ by
      rw [← setIntegral_univ, ← hpart,
        setIntegral_union hdisj1 (hR.union hM) (hint_fg z).integrableOn (hint_fg z).integrableOn,
        setIntegral_union hdisj2 hM (hint_fg z).integrableOn (hint_fg z).integrableOn]
    have hZ₀_bound : |(∫ y in Z₀, f y * (G x y * q y).toReal ∂μ) -
        (∫ y in Z₀, f y * (G x₀ y * q y).toReal ∂μ)| ≤ η :=
      (abs_sub_setIntegral_kernel_le_sum hG hq_meas hq_fin Z₀ x x₀ hf1).trans (by linarith)
    have hR_bound : |(∫ y in R, f y * (G x y * q y).toReal ∂μ) -
        (∫ y in R, f y * (G x₀ y * q y).toReal ∂μ)| ≤ 2 * η :=
      (abs_sub_setIntegral_kernel_le_sum hG hq_meas hq_fin R x x₀ hf1).trans (by linarith)
    have hM_union : (⋃ i ∈ Finset.range k, E i) = M := by
      ext y
      simp only [mem_iUnion, Finset.mem_range, exists_prop, E, M, mem_ofPred_eq]
      constructor
      · rintro ⟨i, hik, hlo, hhi⟩
        refine ⟨(ENNReal.ofReal_le_ofReal (by dsimp [c]; nlinarith)).trans hlo,
          hhi.trans_le (ENNReal.ofReal_le_ofReal ?_)⟩
        have hi1 : (i : ℝ) + 1 ≤ k := by exact_mod_cast hik
        dsimp [c, δ]
        calc
          a + ((i + 1 : ℕ) : ℝ) * ((b - a) / k)
              = a + ((i : ℝ) + 1) * ((b - a) / k) := by push_cast; rfl
          _ ≤ a + k * ((b - a) / k) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_right hi1
                (div_nonneg (sub_nonneg.mpr hab.le) hk_pos.le))
          _ = b := by rw [mul_div_cancel₀ _ hk_pos.ne', add_sub_cancel]
      · rintro ⟨hlo, hhi⟩
        have hg0_fin : G x₀ y < ⊤ := hhi.trans ENNReal.ofReal_lt_top
        have hgy_lo : a ≤ (G x₀ y).toReal := by
          simpa [ENNReal.toReal_ofReal ha_pos.le] using
            (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hg0_fin.ne).mpr hlo
        have hgy_hi : (G x₀ y).toReal < b := by
          simpa [ENNReal.toReal_ofReal (by linarith : 0 ≤ b)] using
            (ENNReal.toReal_lt_toReal hg0_fin.ne ENNReal.ofReal_ne_top).mpr hhi
        let idx : ℕ := ⌊((G x₀ y).toReal - a) / δ⌋₊
        have hidx_lt : idx < k := by
          rw [Nat.floor_lt (div_nonneg (sub_nonneg.mpr hgy_lo) hδ_pos.le), div_lt_iff₀ hδ_pos]
          dsimp [δ]
          rw [mul_div_cancel₀ _ hk_pos.ne']
          linarith
        refine ⟨idx, hidx_lt, ?_, ?_⟩
        · have hfl : (idx : ℝ) ≤ ((G x₀ y).toReal - a) / δ :=
            Nat.floor_le (div_nonneg (sub_nonneg.mpr hgy_lo) hδ_pos.le)
          have hci_le : c idx ≤ (G x₀ y).toReal := by
            dsimp [c]; linarith [(le_div_iff₀ hδ_pos).mp hfl]
          exact (ENNReal.ofReal_le_ofReal hci_le).trans_eq (ENNReal.ofReal_toReal hg0_fin.ne)
        · have hfl : ((G x₀ y).toReal - a) / δ < (idx : ℝ) + 1 := Nat.lt_floor_add_one _
          have hlt_ci1 : (G x₀ y).toReal < c (idx + 1) := by
            dsimp [c]; push_cast; linarith [(div_lt_iff₀ hδ_pos).mp hfl]
          rw [← ENNReal.ofReal_toReal hg0_fin.ne]
          exact (ENNReal.ofReal_lt_ofReal_iff (by dsimp [c]; positivity)).mpr hlt_ci1
    have hE_disj : (Finset.range k : Set ℕ).PairwiseDisjoint E := by
      have haux : ∀ i j : ℕ, i < j → Disjoint (E i) (E j) := fun i j hlt ↦
        disjoint_left.mpr fun y hyi hyj ↦ by
          have hi1_le_j : c (i + 1) ≤ c j := by
            have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
            dsimp [c]; push_cast; nlinarith
          exact not_lt_of_ge ((ENNReal.ofReal_le_ofReal hi1_le_j).trans hyj.1) hyi.2
      intro i _ j _ hij
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact haux i j hlt
      · exact absurd rfl hij
      · exact (haux j i hgt).symm
    have hint_absM : Integrable (fun y ↦ |(G x y * q y).toReal - (G x₀ y * q y).toReal|)
        (μ.restrict M) :=
      ((integrable_toReal_of_lintegral_ne_top
          ((hG.comp measurable_prodMk_left).mul hq_meas).aemeasurable
          (hq_fin x).ne).integrableOn.sub
        (integrable_toReal_of_lintegral_ne_top
          ((hG.comp measurable_prodMk_left).mul hq_meas).aemeasurable
          (hq_fin x₀).ne).integrableOn).norm
    have hM_sum_abs : ∫ y in M, |(G x y * q y).toReal - (G x₀ y * q y).toReal| ∂μ =
        ∑ i ∈ Finset.range k, ∫ y in E i, |(G x y * q y).toReal - (G x₀ y * q y).toReal| ∂μ := by
      rw [← hM_union]
      exact integral_biUnion_finset (Finset.range k) (fun i _ ↦ hE_meas i) hE_disj
        fun i hi ↦ IntegrableOn.mono_set hint_absM (hM_union ▸ subset_biUnion_of_mem hi)
    have hM_sum_q : ∑ i ∈ Finset.range k, ∫ y in E i, (q y).toReal ∂μ = QM := by
      dsimp [QM]; rw [← hM_union]
      exact (integral_biUnion_finset (Finset.range k) (fun i _ ↦ hE_meas i) hE_disj
        fun i hi ↦ IntegrableOn.mono_set
          (integrable_toReal_of_lintegral_ne_top hq_meas.aemeasurable hqM_lt.ne)
          (hM_union ▸ subset_biUnion_of_mem hi)).symm
    have hM_bound : |(∫ y in M, f y * (G x y * q y).toReal ∂μ) -
        (∫ y in M, f y * (G x₀ y * q y).toReal ∂μ)| ≤ 2 * η := by
      refine (abs_sub_setIntegral_kernel_le_abs hG hq_meas hq_fin M x x₀ hf1).trans ?_
      rw [hM_sum_abs]
      calc
        ∑ i ∈ Finset.range k, ∫ y in E i, |(G x y * q y).toReal - (G x₀ y * q y).toReal| ∂μ
            ≤ ∑ i ∈ Finset.range k, (2 * δ * (∫ y in E i, (q y).toReal ∂μ) + η / k) :=
              Finset.sum_le_sum fun i hi ↦ hxM i hi
        _ = 2 * δ * (∑ i ∈ Finset.range k, ∫ y in E i, (q y).toReal ∂μ) +
              ∑ _ ∈ Finset.range k, (η / k) := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = 2 * δ * QM + η := by
              rw [hM_sum_q, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                mul_div_cancel₀ _ hk_pos.ne']
        _ ≤ 2 * η := by
              have hδQ : 2 * δ * QM ≤ η := by
                dsimp [δ]
                have hm_lt_k : (m : ℝ) < (k : ℝ) := by dsimp [k]; push_cast; linarith
                have h1 : 2 * (b - a) * (QM + 1) < η * k := by
                  linarith [(div_lt_iff₀ hη).mp (hm.trans hm_lt_k)]
                have h2 : 2 * (b - a) * QM ≤ η * k := by nlinarith
                calc
                  2 * ((b - a) / k) * QM = (2 * (b - a) * QM) / k := by ring
                  _ ≤ (η * k) / k := div_le_div_of_nonneg_right h2 hk_pos.le
                  _ = η := mul_div_cancel_right₀ η hk_pos.ne'
              linarith
    rw [hsplit_all x, hsplit_all x₀]
    have htri : |(∫ y in Z₀, f y * (G x y * q y).toReal ∂μ) +
        ((∫ y in R, f y * (G x y * q y).toReal ∂μ) + ∫ y in M, f y * (G x y * q y).toReal ∂μ) -
        ((∫ y in Z₀, f y * (G x₀ y * q y).toReal ∂μ) +
         ((∫ y in R, f y * (G x₀ y * q y).toReal ∂μ) + ∫ y in M, f y * (G x₀ y * q y).toReal ∂μ))| ≤
        |(∫ y in Z₀, f y * (G x y * q y).toReal ∂μ) - (∫ y in Z₀, f y * (G x₀ y * q y).toReal ∂μ)| +
        (|(∫ y in R, f y * (G x y * q y).toReal ∂μ) - (∫ y in R, f y * (G x₀ y * q y).toReal ∂μ)| +
         |(∫ y in M, f y * (G x y * q y).toReal ∂μ) -
           (∫ y in M, f y * (G x₀ y * q y).toReal ∂μ)|) := by
      have heq : (∫ y in Z₀, f y * (G x y * q y).toReal ∂μ) +
          ((∫ y in R, f y * (G x y * q y).toReal ∂μ) + ∫ y in M, f y * (G x y * q y).toReal ∂μ) -
          ((∫ y in Z₀, f y * (G x₀ y * q y).toReal ∂μ) +
           ((∫ y in R, f y * (G x₀ y * q y).toReal ∂μ) +
             ∫ y in M, f y * (G x₀ y * q y).toReal ∂μ)) =
          ((∫ y in Z₀, f y * (G x y * q y).toReal ∂μ) -
            (∫ y in Z₀, f y * (G x₀ y * q y).toReal ∂μ)) +
          (((∫ y in R, f y * (G x y * q y).toReal ∂μ) -
            (∫ y in R, f y * (G x₀ y * q y).toReal ∂μ)) +
           ((∫ y in M, f y * (G x y * q y).toReal ∂μ) -
             (∫ y in M, f y * (G x₀ y * q y).toReal ∂μ))) := by
        ring
      rw [heq]
      exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    calc
      |(∫ y in Z₀, f y * (G x y * q y).toReal ∂μ) +
          ((∫ y in R, f y * (G x y * q y).toReal ∂μ) + ∫ y in M, f y * (G x y * q y).toReal ∂μ) -
          ((∫ y in Z₀, f y * (G x₀ y * q y).toReal ∂μ) +
           ((∫ y in R, f y * (G x₀ y * q y).toReal ∂μ) +
             ∫ y in M, f y * (G x₀ y * q y).toReal ∂μ))|
          ≤ |(∫ y in Z₀, f y * (G x y * q y).toReal ∂μ) -
              (∫ y in Z₀, f y * (G x₀ y * q y).toReal ∂μ)| +
            (|(∫ y in R, f y * (G x y * q y).toReal ∂μ) -
              (∫ y in R, f y * (G x₀ y * q y).toReal ∂μ)| +
             |(∫ y in M, f y * (G x y * q y).toReal ∂μ) -
               (∫ y in M, f y * (G x₀ y * q y).toReal ∂μ)|) := htri
      _ ≤ η + (2 * η + 2 * η) := add_le_add hZ₀_bound (add_le_add hR_bound hM_bound)
      _ ≤ ε := by dsimp [η]; linarith
  exact ⟨{x | ∀ f : BoundedBorelMap X ℝ, ‖f‖ ≤ 1 →
    |(∫ y, f y * (G x y * q y).toReal ∂μ) - (∫ y, f y * (G x₀ y * q y).toReal ∂μ)| ≤ ε},
    hev, fun _ hx ↦ hx⟩

private lemma setLIntegral_balayageMeasure_le_lintegral_balayageMeasure
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {W : Set (X → ℝ≥0∞)} [IsBalayageSpace X W]
    {u : X → ℝ≥0∞} (hu : u ∈ W) {B A : Set X} (hB : MeasurableSet B) (hBA : B ⊆ A)
    (C : Set X) (x : X) :
    ∫⁻ z in B, u z ∂(balayageMeasure W C x) ≤ ∫⁻ z, u z ∂(balayageMeasure W A x) := by
  obtain ⟨p, hp_mem, hp_mono, hp_sup⟩ :=
    IsBalayageSpace.exists_monotone_continuousPotential_iSup hu
  rw [setLIntegral_congr_fun hB fun z _ ↦ by rw [← hp_sup, iSup_apply],
    lintegral_iSup (fun k ↦ (hp_mem k).continuous.measurable)
      (fun _ _ hmn _ ↦ hp_mono hmn _)]
  refine iSup_le fun k ↦ ?_
  calc
    ∫⁻ z in B, p k z ∂(balayageMeasure W C x)
        ≤ reduite W (p k) B x := setLIntegral_balayageMeasure_le_reduite hB (p k) C x
    _ ≤ reduite W (p k) A x := reduite_mono_set hBA (p k) x
    _ = ∫⁻ z, p k z ∂(balayageMeasure W A x) :=
        (lintegral_balayageMeasure_eq_reduite (hp_mem k) A x).symm
    _ ≤ ∫⁻ z, u z ∂(balayageMeasure W A x) := lintegral_mono (hp_sup ▸ le_iSup p k)

private lemma exists_sigmaFinite_kernel_support_measure
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    {W : Set (X → ℝ≥0∞)} [IsBalayageSpace X W]
    {μ : Measure X} {G : X → X → ℝ≥0∞}
    (hG : Measurable (Function.uncurry G))
    (hG_pot : ∀ y, IsPotential W (fun x ↦ G x y))
    {q : X → ℝ≥0∞} (hq_meas : Measurable q)
    (hq_fin : ∀ x, (∫⁻ y, G x y * q y ∂μ) < ⊤) :
    ∃ ν : Measure X, SigmaFinite ν ∧
      (∀ z : X, ∀ g : X → ℝ≥0∞, Measurable g →
        ∫⁻ y, G z y * (g y * q y) ∂μ = ∫⁻ y, G z y * g y ∂ν) ∧
      ν {y : X | q y = 0} = 0 := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense X
  let S : Set X := ⋃ d ∈ D, {y : X | 0 < G d y}
  have hS : MeasurableSet S := MeasurableSet.biUnion hD_count fun d _ ↦
    measurableSet_lt measurable_const (hG.comp measurable_prodMk_left)
  have hG_zero_compl : ∀ z : X, ∀ y ∉ S, G z y = 0 := by
    intro z y hyS
    by_contra hne
    have hopen : IsOpen {w : X | 0 < G w y} := isOpen_iff_mem_nhds.mpr fun w (hw : 0 < G w y) ↦
      IsBalayageSpace.lowerSemicontinuous_mem (hG_pot y).mem w 0 hw
    obtain ⟨d, hdy, hdD⟩ :=
      hD_dense.inter_open_nonempty {w : X | 0 < G w y} hopen ⟨z, pos_iff_ne_zero.mpr hne⟩
    exact hyS (mem_biUnion hdD hdy)
  let ν : Measure X := (μ.withDensity q).restrict S
  have hν_eq : ∀ z : X, ∀ g : X → ℝ≥0∞, Measurable g →
      ∫⁻ y, G z y * (g y * q y) ∂μ = ∫⁻ y, G z y * g y ∂ν := fun z g hg ↦ by
    have hGm : Measurable (G z) := hG.comp measurable_prodMk_left
    have hrew : (fun y ↦ G z y * (g y * q y)) = q * (G z * g) := by
      ext y; simp only [Pi.mul_apply]; ring
    rw [hrew, ← lintegral_withDensity_eq_lintegral_mul₀ hq_meas.aemeasurable
      (hGm.mul hg).aemeasurable]
    symm
    refine setLIntegral_eq_of_support_subset fun y hy ↦ ?_
    by_contra hyS
    simp [hG_zero_compl z y hyS] at hy
  have hν_zero : ν {y : X | q y = 0} = 0 := by
    have h0set : MeasurableSet {y : X | q y = 0} := measurableSet_eq_fun hq_meas measurable_const
    refine le_antisymm ?_ zero_le
    calc
      ν {y : X | q y = 0} ≤ (μ.withDensity q) {y : X | q y = 0} := Measure.restrict_apply_le _ _
      _ = ∫⁻ y in {y : X | q y = 0}, q y ∂μ := withDensity_apply _ h0set
      _ = 0 := (setLIntegral_congr_fun h0set fun y (hy : q y = 0) ↦ hy).trans (by simp)
  refine ⟨ν, ?_, hν_eq, hν_zero⟩
  rcases isEmpty_or_nonempty X with hE | hne
  · have : IsEmpty X := hE
    infer_instance
  · have : Countable D := hD_count.to_subtype
    have : Nonempty D := hD_dense.nonempty.to_subtype
    obtain ⟨φ, hφ⟩ := exists_surjective_nat (D × ℕ)
    let U : ℕ → Set X := fun n ↦ match n with
      | 0 => Sᶜ
      | m + 1 => {y : X | ENNReal.ofReal (((φ m).2 : ℝ) + 1)⁻¹ ≤ G (φ m).1.val y}
    refine Measure.sigmaFinite_of_countable (countable_range U)
      (forall_mem_range.mpr fun n ↦ ?_) ((sUnion_range (f := U)).trans ?_)
    · cases n with
      | zero =>
        have h0 : ν (U 0) = 0 := by
          dsimp [U, ν]
          rw [Measure.restrict_apply hS.compl, compl_inter_self, measure_empty]
        simp [h0]
      | succ m =>
        have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (((φ m).2 : ℝ) + 1)⁻¹ :=
          ENNReal.ofReal_pos.mpr (by positivity)
        have hmul : ENNReal.ofReal (((φ m).2 : ℝ) + 1)⁻¹ * ν (U (m + 1)) ≤
            ∫⁻ y, G (φ m).1.val y ∂ν := by
          rw [← setLIntegral_const]
          exact (setLIntegral_mono'
            (measurableSet_le measurable_const (hG.comp measurable_prodMk_left))
            fun _ hy ↦ hy).trans (setLIntegral_le_lintegral _ _)
        by_contra htop
        rw [not_lt, top_le_iff] at htop
        have h1 := hν_eq (φ m).1.val 1 measurable_const
        simp only [Pi.one_apply, one_mul, mul_one] at h1
        rw [htop, ENNReal.mul_top hpos.ne', ← h1] at hmul
        exact (hq_fin (φ m).1.val).not_ge hmul
    · ext y
      simp only [mem_iUnion, mem_univ, iff_true]
      by_cases hyS : y ∈ S
      · obtain ⟨d, hdD, hdy⟩ := mem_iUnion₂.mp hyS
        obtain ⟨k, hk⟩ := exists_nat_gt (G d y)⁻¹.toReal
        obtain ⟨m, hm⟩ := hφ (⟨d, hdD⟩, k)
        refine ⟨m + 1, ?_⟩
        change ENNReal.ofReal (((φ m).2 : ℝ) + 1)⁻¹ ≤ G (φ m).1.val y
        rw [hm]
        rcases eq_top_or_lt_top (G d y) with htop | hfin
        · simp [htop]
        · have hpos_r : 0 < (G d y).toReal := ENNReal.toReal_pos hdy.ne' hfin.ne
          have hk' : ((G d y).toReal)⁻¹ < (k : ℝ) + 1 := by
            rw [← ENNReal.toReal_inv]; linarith
          have hle_r : ((k : ℝ) + 1)⁻¹ ≤ (G d y).toReal :=
            (inv_le_comm₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1) hpos_r).mpr hk'.le
          exact (ENNReal.ofReal_le_ofReal hle_r).trans_eq (ENNReal.ofReal_toReal hfin.ne)
      · exact ⟨0, hyS⟩

/-- Vanishing at infinity along `CompactExhaustion.choice X` for exterior balayage integrals of a
everywhere-finite potential-kernel integral $x \mapsto \int^- y, G(x, y) q(y)\,d\mu(y)$. -/
theorem tendsto_sup_setLIntegral_kernel_compl
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {W : Set (X → ℝ≥0∞)} [IsBalayageSpace X W]
    {μ : Measure X} {G : X → X → ℝ≥0∞}
    (hG : Measurable (Function.uncurry G))
    (hG_pot : ∀ y, IsPotential W (fun x ↦ G x y))
    {q : X → ℝ≥0∞} (hq_meas : Measurable q)
    (hq_fin : ∀ x, (∫⁻ y, G x y * q y ∂μ) < ⊤)
    (x : X) :
    Tendsto (fun n : ℕ ↦ ⨆ A : Set X,
        ∫⁻ z in (CompactExhaustion.choice X n)ᶜ,
          (∫⁻ y, G z y * q y ∂μ) ∂(balayageMeasure W A x))
      atTop (𝓝 0) := by
  let K := CompactExhaustion.choice X
  obtain ⟨ν, hν_sigma, hν_eq, _⟩ :=
    exists_sigmaFinite_kernel_support_measure hG hG_pot hq_meas hq_fin
  have hν_1 : ∀ z : X, ∫⁻ y, G z y * q y ∂μ = ∫⁻ y, G z y ∂ν := fun z ↦ by
    simpa using hν_eq z 1 measurable_const
  let F : ℕ → X → ℝ≥0∞ := fun n y ↦ ∫⁻ z, G z y ∂(balayageMeasure W (K n)ᶜ x)
  have hF_meas : ∀ n : ℕ, Measurable (F n) := fun n ↦ hG.lintegral_prod_left'
  have hbound : ∀ n : ℕ, (⨆ A : Set X,
      ∫⁻ z in (K n)ᶜ, (∫⁻ y, G z y * q y ∂μ) ∂(balayageMeasure W A x)) ≤
      ∫⁻ y, F n y ∂ν := fun n ↦ by
    refine iSup_le fun A ↦ ?_
    simp_rw [hν_1]
    have hKc := (K.isCompact n).isClosed.measurableSet.compl
    rw [← lintegral_indicator hKc]
    have h1 : ∀ z, (K n)ᶜ.indicator (fun w ↦ ∫⁻ y, G w y ∂ν) z =
        ∫⁻ y, (K n)ᶜ.indicator (fun w ↦ G w y) z ∂ν := fun z ↦ by
      by_cases hz : z ∈ (K n)ᶜ <;> simp [hz]
    simp_rw [h1]
    have hmeas : Measurable (Function.uncurry fun z y ↦
        (K n)ᶜ.indicator (fun w ↦ G w y) z) := by
      have heq : (Function.uncurry fun z y ↦ (K n)ᶜ.indicator (fun w ↦ G w y) z) =
          ((K n)ᶜ ×ˢ (univ : Set X)).indicator (Function.uncurry G) := by
        ext ⟨z, y⟩; by_cases hz : z ∈ (K n)ᶜ <;> simp [hz]
      rw [heq]
      exact hG.indicator (hKc.prod MeasurableSet.univ)
    rw [lintegral_lintegral_swap hmeas.aemeasurable]
    refine lintegral_mono fun y ↦ ?_
    rw [lintegral_indicator hKc]
    exact setLIntegral_balayageMeasure_le_lintegral_balayageMeasure (hG_pot y).mem
      hKc Subset.rfl A x
  have htend_rhs : Tendsto (fun n : ℕ ↦ ∫⁻ y, F n y ∂ν) atTop (𝓝 0) := by
    rw [show (0 : ℝ≥0∞) = ∫⁻ _ : X, 0 ∂ν by simp]
    refine tendsto_lintegral_of_dominated_convergence (fun y ↦ G x y) hF_meas
      (fun n ↦ Eventually.of_forall fun y ↦ lintegral_balayageMeasure_le (hG_pot y).mem (K n)ᶜ x)
      (by rw [← hν_1 x]; exact (hq_fin x).ne) (Eventually.of_forall fun y ↦ ?_)
    have hanti : Antitone fun n : ℕ ↦ reduite W (fun z ↦ G z y) (K n)ᶜ x := fun _ _ hmn ↦
      reduite_mono_set (compl_subset_compl.mpr (K.subset hmn)) _ x
    have hiInf0 : (⨅ n : ℕ, reduite W (fun z ↦ G z y) (K n)ᶜ x) = 0 := by
      refine le_antisymm ?_ zero_le
      rw [← (hG_pot y).iInf_reduite_compl_eq_zero x]
      refine le_iInf fun C ↦ le_iInf fun hC ↦ ?_
      obtain ⟨n, hn⟩ := exists_subset_compactExhaustion K hC
      exact (iInf_le _ n).trans (reduite_mono_set (compl_subset_compl.mpr hn) _ x)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hiInf0 ▸ tendsto_atTop_iInf hanti) (fun _ ↦ zero_le)
      (fun n ↦ lintegral_balayageMeasure_le_reduite (hG_pot y).mem (K n)ᶜ x)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_rhs
    (fun _ ↦ zero_le) hbound

/-- Infimum over all compact sets $K \subseteq X$ of exterior balayage integrals of an
everywhere-finite potential-kernel integral $x \mapsto \int^- y, G(x, y) q(y)\,d\mu(y)$ vanishes. -/
theorem iInf_iSup_setLIntegral_kernel_compl_eq_zero
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {W : Set (X → ℝ≥0∞)} [IsBalayageSpace X W]
    {μ : Measure X} {G : X → X → ℝ≥0∞}
    (hG : Measurable (Function.uncurry G))
    (hG_pot : ∀ y, IsPotential W (fun x ↦ G x y))
    {q : X → ℝ≥0∞} (hq_meas : Measurable q)
    (hq_fin : ∀ x, (∫⁻ y, G x y * q y ∂μ) < ⊤)
    (x : X) :
    (⨅ (K : Set X) (_ : IsCompact K), ⨆ A : Set X,
      ∫⁻ z in Kᶜ, (∫⁻ y, G z y * q y ∂μ) ∂(balayageMeasure W A x)) = 0 := by
  let K := CompactExhaustion.choice X
  let g : ℕ → ℝ≥0∞ := fun n ↦
    ⨆ A : Set X, ∫⁻ z in (K n)ᶜ, (∫⁻ y, G z y * q y ∂μ) ∂(balayageMeasure W A x)
  have hg_anti : Antitone g := fun _ _ hmn ↦
    iSup_mono fun _ ↦ lintegral_mono_set (compl_subset_compl.mpr (K.subset hmn))
  have hiInf_eq : (⨅ n : ℕ, g n) = 0 :=
    tendsto_nhds_unique (tendsto_atTop_iInf hg_anti)
      (tendsto_sup_setLIntegral_kernel_compl hG hG_pot hq_meas hq_fin x)
  refine le_antisymm ?_ zero_le
  rw [← hiInf_eq]
  exact le_iInf fun n ↦ iInf₂_le (K n) (K.isCompact n)

private lemma exists_harmonicOn_diff_of_norm_le_one
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {W : Set (X → ℝ≥0∞)} [IsBalayageSpace X W]
    {μ : Measure X} {G : X → X → ℝ≥0∞}
    (hG : Measurable (Function.uncurry G))
    (hG_pot : ∀ y, IsPotential W (fun x ↦ G x y))
    (hG_harm : ∀ y, IsBalayageHarmonicOn W {y}ᶜ (fun x ↦ G x y))
    {L : Set X} {q : X → ℝ≥0∞}
    (hq_meas : Measurable q) (hq_supp : ∀ y ∉ L, q y = 0)
    (hq_fin : ∀ x, (∫⁻ y, G x y * q y ∂μ) < ⊤)
    (hq_cont : Continuous fun x ↦ (∫⁻ y, G x y * q y ∂μ).toReal)
    {f : BoundedBorelMap X ℝ} (hf1 : ‖f‖ ≤ 1) :
    ∃ h₁ h₂ : X → ℝ≥0∞, Measurable h₁ ∧ Measurable h₂ ∧
      (∀ x, h₁ x < ⊤) ∧ (∀ x, h₂ x < ⊤) ∧
      IsBalayageHarmonicOn W Lᶜ h₁ ∧ IsBalayageHarmonicOn W Lᶜ h₂ ∧
      ∀ x : X, ∫ y, f y * (G x y * q y).toReal ∂μ = (h₁ x).toReal - (h₂ x).toReal := by
  obtain ⟨ν, hν_sigma, hν_eq, hν_zero⟩ :=
    exists_sigmaFinite_kernel_support_measure hG hG_pot hq_meas hq_fin
  have hG_lsc : ∀ y, LowerSemicontinuous (fun x ↦ G x y) := fun y ↦
    IsBalayageSpace.lowerSemicontinuous_mem (hG_pot y).mem
  let g₁ : X → ℝ≥0∞ := fun y ↦ ENNReal.ofReal ((1 + f y) / 2)
  let g₂ : X → ℝ≥0∞ := fun y ↦ ENNReal.ofReal ((1 - f y) / 2)
  have hg₁_meas : Measurable g₁ :=
    ENNReal.measurable_ofReal.comp ((measurable_const.add f.measurable).div_const 2)
  have hg₂_meas : Measurable g₂ :=
    ENNReal.measurable_ofReal.comp ((measurable_const.sub f.measurable).div_const 2)
  have hg_sum : ∀ y, g₁ y + g₂ y = 1 := fun y ↦ by
    have hfy : |f y| ≤ 1 := (Real.norm_eq_abs (f y)) ▸ (f.norm_coe_le_norm y).trans hf1
    have h1 : 0 ≤ (1 + f y) / 2 := by linarith [(abs_le.mp hfy).1]
    have h2 : 0 ≤ (1 - f y) / 2 := by linarith [(abs_le.mp hfy).2]
    dsimp [g₁, g₂]
    rw [← ENNReal.ofReal_add h1 h2, show (1 + f y) / 2 + (1 - f y) / 2 = 1 by ring,
      ENNReal.ofReal_one]
  let S_q : Set X := {y : X | q y ≠ 0}
  have hSq_meas : MeasurableSet S_q := (measurableSet_eq_fun hq_meas measurable_const).compl
  have hν_Sqc : ν S_qᶜ = 0 := by
    have heq : S_qᶜ = {y : X | q y = 0} := by ext y; simp [S_q]
    rwa [heq]
  let q₁ : X → ℝ≥0∞ := S_q.indicator g₁; let q₂ : X → ℝ≥0∞ := S_q.indicator g₂
  have hq₁_meas : Measurable q₁ := hg₁_meas.indicator hSq_meas
  have hq₂_meas : Measurable q₂ := hg₂_meas.indicator hSq_meas
  let h₁ : X → ℝ≥0∞ := fun x ↦ ∫⁻ y, G x y * q₁ y ∂ν
  let h₂ : X → ℝ≥0∞ := fun x ↦ ∫⁻ y, G x y * q₂ y ∂ν
  have hh₁_eq : ∀ x, h₁ x = ∫⁻ y, G x y * g₁ y ∂ν := fun x ↦ by
    dsimp [h₁, q₁]
    rw [show (fun y ↦ G x y * S_q.indicator g₁ y) = S_q.indicator (fun y ↦ G x y * g₁ y) from
        funext fun y ↦ by by_cases hy : y ∈ S_q <;> simp [hy],
      lintegral_indicator hSq_meas, ← add_zero (∫⁻ y in S_q, G x y * g₁ y ∂ν),
      ← setLIntegral_measure_zero S_qᶜ (fun y ↦ G x y * g₁ y) hν_Sqc,
      lintegral_add_compl (fun y ↦ G x y * g₁ y) hSq_meas]
  have hh₂_eq : ∀ x, h₂ x = ∫⁻ y, G x y * g₂ y ∂ν := fun x ↦ by
    dsimp [h₂, q₂]
    rw [show (fun y ↦ G x y * S_q.indicator g₂ y) = S_q.indicator (fun y ↦ G x y * g₂ y) from
        funext fun y ↦ by by_cases hy : y ∈ S_q <;> simp [hy],
      lintegral_indicator hSq_meas, ← add_zero (∫⁻ y in S_q, G x y * g₂ y ∂ν),
      ← setLIntegral_measure_zero S_qᶜ (fun y ↦ G x y * g₂ y) hν_Sqc,
      lintegral_add_compl (fun y ↦ G x y * g₂ y) hSq_meas]
  have hGm : ∀ x, Measurable (G x) := fun x ↦ hG.comp measurable_prodMk_left
  have hh_sum : ∀ x, h₁ x + h₂ x = ∫⁻ y, G x y * q y ∂μ := fun x ↦ by
    have hadd_lint := lintegral_add_left (μ := ν) (f := fun y ↦ G x y * g₁ y)
      ((hGm x).mul hg₁_meas) (fun y ↦ G x y * g₂ y)
    rw [hh₁_eq x, hh₂_eq x, ← hadd_lint]
    have hcongr : (fun y ↦ G x y * g₁ y + G x y * g₂ y) = fun y ↦ G x y * 1 := by
      ext y; rw [← mul_add, hg_sum y]
    have h1_eq := hν_eq x 1 measurable_const
    simp only [Pi.one_apply, one_mul] at h1_eq
    rw [hcongr, ← h1_eq]
  have hh_fin : ∀ x, h₁ x + h₂ x < ⊤ := fun x ↦ hh_sum x ▸ hq_fin x
  have hh₁_fn : h₁ = fun x ↦ ∫⁻ y, G x y * g₁ y ∂ν := funext hh₁_eq
  have hh₂_fn : h₂ = fun x ↦ ∫⁻ y, G x y * g₂ y ∂ν := funext hh₂_eq
  have hh_cont := continuous_of_lowerSemicontinuous_add
    (hh₁_fn ▸ lowerSemicontinuous_lintegral_mul hGm hG_lsc hg₁_meas)
    (hh₂_fn ▸ lowerSemicontinuous_lintegral_mul hGm hG_lsc hg₂_meas)
    hh_fin (by simpa [hh_sum] using hq_cont)
  refine ⟨h₁, h₂, (hG.mul (hq₁_meas.comp measurable_snd)).lintegral_prod_right',
    (hG.mul (hq₂_meas.comp measurable_snd)).lintegral_prod_right',
    fun x ↦ (ENNReal.add_lt_top.mp (hh_fin x)).1,
    fun x ↦ (ENNReal.add_lt_top.mp (hh_fin x)).2,
    isBalayageHarmonicOn_compl_lintegral_kernel_mul hG hG_harm hq₁_meas
      (fun y hyL ↦ by have : y ∉ S_q := fun hy ↦ hy (hq_supp y hyL); simp [q₁, this])
      (fun x _ ↦ (ENNReal.add_lt_top.mp (hh_fin x)).1) hh_cont.1.continuousOn,
    isBalayageHarmonicOn_compl_lintegral_kernel_mul hG hG_harm hq₂_meas
      (fun y hyL ↦ by have : y ∉ S_q := fun hy ↦ hy (hq_supp y hyL); simp [q₂, this])
      (fun x _ ↦ (ENNReal.add_lt_top.mp (hh_fin x)).2) hh_cont.2.1.continuousOn,
    fun x ↦ ?_⟩
  have hm_prod : Measurable fun y ↦ G x y * q y := (hGm x).mul hq_meas
  have hint_g : Integrable (fun y ↦ (G x y * q y).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hm_prod.aemeasurable (hq_fin x).ne
  have hint_1 : Integrable (fun y ↦ ((1 + f y) / 2) * (G x y * q y).toReal) μ :=
    hint_g.bdd_mul ((measurable_const.add f.measurable).div_const 2).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by
        have hfy : |f y| ≤ 1 := (Real.norm_eq_abs (f y)) ▸ (f.norm_coe_le_norm y).trans hf1
        have hbd : ‖(1 + f y) / 2‖ ≤ (1 : ℝ) := by
          rw [Real.norm_eq_abs, abs_le]
          constructor <;> linarith [(abs_le.mp hfy).1, (abs_le.mp hfy).2]
        exact hbd)
  have hint_2 : Integrable (fun y ↦ ((1 - f y) / 2) * (G x y * q y).toReal) μ :=
    hint_g.bdd_mul ((measurable_const.sub f.measurable).div_const 2).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by
        have hfy : |f y| ≤ 1 := (Real.norm_eq_abs (f y)) ▸ (f.norm_coe_le_norm y).trans hf1
        have hbd : ‖(1 - f y) / 2‖ ≤ (1 : ℝ) := by
          rw [Real.norm_eq_abs, abs_le]
          constructor <;> linarith [(abs_le.mp hfy).1, (abs_le.mp hfy).2]
        exact hbd)
  have hdiff_fn : (fun y ↦ f y * (G x y * q y).toReal) =
      fun y ↦ ((1 + f y) / 2) * (G x y * q y).toReal - ((1 - f y) / 2) * (G x y * q y).toReal := by
    ext y; ring
  have h1_int : ∫ y, ((1 + f y) / 2) * (G x y * q y).toReal ∂μ = (h₁ x).toReal := by
    rw [hh₁_eq x, ← hν_eq x g₁ hg₁_meas]
    have hae : ∀ᵐ y ∂μ, G x y * (g₁ y * q y) < ⊤ :=
      ae_lt_top ((hGm x).mul (hg₁_meas.mul hq_meas))
        (by rw [hν_eq x g₁ hg₁_meas, ← hh₁_eq x]; exact (ENNReal.add_lt_top.mp (hh_fin x)).1.ne)
    have h_eq1 : (∫⁻ y, G x y * (g₁ y * q y) ∂μ).toReal =
        ∫ y, (G x y * (g₁ y * q y)).toReal ∂μ :=
      (integral_toReal ((hGm x).mul (hg₁_meas.mul hq_meas)).aemeasurable hae).symm
    rw [h_eq1]
    refine integral_congr_ae ?_
    filter_upwards [ae_lt_top hm_prod (hq_fin x).ne] with y _hy_fin
    have hfy : |f y| ≤ 1 := (Real.norm_eq_abs (f y)) ▸ (f.norm_coe_le_norm y).trans hf1
    have h1_nn : 0 ≤ (1 + f y) / 2 := by linarith [(abs_le.mp hfy).1]
    have hmul_eq : G x y * (g₁ y * q y) = g₁ y * (G x y * q y) := by ring
    conv_rhs => rw [hmul_eq, ENNReal.toReal_mul]; dsimp [g₁]; rw [ENNReal.toReal_ofReal h1_nn]
  have h2_int : ∫ y, ((1 - f y) / 2) * (G x y * q y).toReal ∂μ = (h₂ x).toReal := by
    rw [hh₂_eq x, ← hν_eq x g₂ hg₂_meas]
    have hae : ∀ᵐ y ∂μ, G x y * (g₂ y * q y) < ⊤ :=
      ae_lt_top ((hGm x).mul (hg₂_meas.mul hq_meas))
        (by rw [hν_eq x g₂ hg₂_meas, ← hh₂_eq x]; exact (ENNReal.add_lt_top.mp (hh_fin x)).2.ne)
    have h_eq2 : (∫⁻ y, G x y * (g₂ y * q y) ∂μ).toReal =
        ∫ y, (G x y * (g₂ y * q y)).toReal ∂μ :=
      (integral_toReal ((hGm x).mul (hg₂_meas.mul hq_meas)).aemeasurable hae).symm
    rw [h_eq2]
    refine integral_congr_ae ?_
    filter_upwards [ae_lt_top hm_prod (hq_fin x).ne] with y _hy_fin
    have hfy : |f y| ≤ 1 := (Real.norm_eq_abs (f y)) ▸ (f.norm_coe_le_norm y).trans hf1
    have h2_nn : 0 ≤ (1 - f y) / 2 := by linarith [(abs_le.mp hfy).2]
    have hmul_eq : G x y * (g₂ y * q y) = g₂ y * (G x y * q y) := by ring
    conv_rhs => rw [hmul_eq, ENNReal.toReal_mul]; dsimp [g₂]; rw [ENNReal.toReal_ofReal h2_nn]
  rw [hdiff_fn, integral_sub hint_1 hint_2, h1_int, h2_int]

/-- **Compactness of Weighted Potential-Kernel Operators on Bounded Borel Maps
(Hansen 2021, Proposition 4.1)**: let $w_0 \in W$ satisfy $0 < w_0 \le 1$, let $G$ be a
jointly Borel measurable potential kernel with $G(\cdot, y)$ harmonic on $\{y\}^c$, and let
$q \ge 0$ be Borel measurable with compact support $L \subseteq X$ such that
$x \mapsto \int G(x, y) q(y)\,d\mu(y)$ is finite with continuous `.toReal`. Then the bounded
linear operator $T : \mathcal{B}_b(X, \mathbb{R}) \to \mathcal{B}_b(X, \mathbb{R})$ defined by
$(Tf)(x) = \int f(y) G(x, y) q(y)\,d\mu(y)$ is a compact operator. -/
theorem isCompactOperator_weightedKernel_of_isCompact_support
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {W : Set (X → ℝ≥0∞)} [IsBalayageSpace X W]
    {w₀ : X → ℝ≥0∞} (hw₀W : w₀ ∈ W) (hw₀_pos : ∀ x, 0 < w₀ x) (hw₀_le : ∀ x, w₀ x ≤ 1)
    {μ : Measure X} {G : X → X → ℝ≥0∞}
    (hG : Measurable (Function.uncurry G))
    (hG_pot : ∀ y, IsPotential W (fun x ↦ G x y))
    (hG_harm : ∀ y, IsBalayageHarmonicOn W {y}ᶜ (fun x ↦ G x y))
    {L : Set X} (hL : IsCompact L) {q : X → ℝ≥0∞}
    (hq_meas : Measurable q) (hq_supp : ∀ y ∉ L, q y = 0)
    (hq_fin : ∀ x, (∫⁻ y, G x y * q y ∂μ) < ⊤)
    (hq_cont : Continuous fun x ↦ (∫⁻ y, G x y * q y ∂μ).toReal)
    (T : BoundedBorelMap X ℝ →L[ℝ] BoundedBorelMap X ℝ)
    (hT : ∀ (f : BoundedBorelMap X ℝ) (x : X), T f x = ∫ y, f y * (G x y * q y).toReal ∂μ) :
    IsCompactOperator T := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap zero_lt_one).mpr ?_
  refine isCompact_iff_totallyBounded_isComplete.mpr
    ⟨TotallyBounded.closure ?_, isClosed_closure.isComplete⟩
  rw [Metric.totallyBounded_iff]
  intro ε hε
  rcases L.eq_empty_or_nonempty with rfl | hLne
  · refine ⟨{0}, finite_singleton 0, ?_⟩
    rintro _ ⟨f, _, rfl⟩
    simp only [mem_iUnion, mem_singleton_iff, exists_prop, exists_eq_left, Metric.mem_ball,
      dist_zero_right]
    have hTf0 : T f = 0 := by
      ext x
      rw [hT f x, BoundedBorelMap.zero_apply]
      have hq0 : ∀ y, q y = 0 := fun y ↦ hq_supp y (notMem_empty y)
      simp [hq0]
    simpa [hTf0] using hε
  · have hw₀_lsc : LowerSemicontinuous w₀ := IsBalayageSpace.lowerSemicontinuous_mem hw₀W
    choose b hb_pos hb_lt using fun z : X ↦ exists_between (hw₀_pos z)
    let r : X → ℝ≥0 := fun z ↦ (b z ⊓ 1).toNNReal
    have hr_pos : ∀ z, 0 < r z := fun z ↦ by
      rw [← ENNReal.coe_pos, ENNReal.coe_toNNReal
        (lt_of_le_of_lt inf_le_right ENNReal.one_lt_top).ne]
      exact lt_inf_iff.mpr ⟨hb_pos z, zero_lt_one⟩
    have hr_lt : ∀ z, (r z : ℝ≥0∞) < w₀ z := fun z ↦ by
      rw [ENNReal.coe_toNNReal (lt_of_le_of_lt inf_le_right ENNReal.one_lt_top).ne]
      exact lt_of_le_of_lt inf_le_left (hb_lt z)
    obtain ⟨s, hscov⟩ := hL.elim_finite_subcover (fun z : X ↦ {w : X | (r z : ℝ≥0∞) < w₀ w})
      (fun z ↦ hw₀_lsc.isOpen_preimage (r z : ℝ≥0∞))
      fun z _ ↦ mem_iUnion.mpr ⟨z, hr_lt z⟩
    obtain ⟨zL, hzL⟩ := hLne
    obtain ⟨z₀, hz₀s, _⟩ := mem_iUnion₂.mp (hscov hzL)
    have hs_ne : s.Nonempty := ⟨z₀, hz₀s⟩
    let c₀ : ℝ≥0 := s.inf' hs_ne r
    have hc₀_pos : 0 < c₀ := (Finset.lt_inf'_iff hs_ne).mpr fun z _ ↦ hr_pos z
    have hc₀_le : ∀ z ∈ L, (c₀ : ℝ≥0∞) ≤ w₀ z := fun z hz ↦ by
      obtain ⟨w, hws, hwz⟩ := mem_iUnion₂.mp (hscov hz)
      exact (ENNReal.coe_le_coe.mpr (Finset.inf'_le r hws)).trans hwz.le
    have hG_lsc : ∀ y, LowerSemicontinuous (fun x ↦ G x y) := fun y ↦
      IsBalayageSpace.lowerSemicontinuous_mem (hG_pot y).mem
    have hT_cont : ∀ f : BoundedBorelMap X ℝ, Continuous (T f) := fun f ↦ by
      by_cases hf0 : ‖f‖ = 0
      · have : f = 0 := norm_eq_zero.mp hf0
        subst this
        have hT0 : ((T 0 : BoundedBorelMap X ℝ) : X → ℝ) = fun _ ↦ 0 := by ext x; simp
        rw [hT0]
        exact continuous_const
      · let g : BoundedBorelMap X ℝ := (‖f‖⁻¹) • f
        have hg1 : ‖g‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg f)),
            inv_mul_cancel₀ hf0]
        have hg_cont : Continuous (T g) := continuous_iff_continuousAt.mpr fun x₀ ↦
          Metric.tendsto_nhds.mpr fun η hη ↦ by
            obtain ⟨U, hU, hU_bound⟩ := equicontinuous_lintegral_kernel_mul hG hG_lsc hq_meas
              hq_fin hq_cont x₀ (half_pos hη)
            filter_upwards [hU] with x hx
            rw [Real.dist_eq, hT g x, hT g x₀]
            exact (hU_bound x hx g hg1).trans_lt (half_lt_self hη)
        have hTf_eq : (T f : X → ℝ) = fun x ↦ ‖f‖ * T g x := by
          ext x
          have : f = ‖f‖ • g := by
            dsimp [g]
            rw [smul_smul]
            change f = (‖f‖ * ‖f‖⁻¹) • f
            rw [mul_inv_cancel₀ hf0, one_smul]
          conv_lhs => rw [this, map_smul, BoundedBorelMap.smul_apply, smul_eq_mul]
        rw [hTf_eq]
        exact continuous_const.mul hg_cont
    have : CompactSpace L := isCompact_iff_compactSpace.mp hL
    have : Nonempty L := ⟨⟨zL, hzL⟩⟩
    let res : BoundedBorelMap X ℝ → (L →ᵇ ℝ) := fun f ↦
      BoundedContinuousFunction.mkOfCompact
        ⟨fun z : L ↦ T f z.val, (hT_cont f).comp continuous_subtypeVal⟩
    let p : X → ℝ := fun x ↦ (∫⁻ y, G x y * q y ∂μ).toReal
    have hT_le_p : ∀ {g : BoundedBorelMap X ℝ}, ‖g‖ ≤ 1 → ∀ x : X, |T g x| ≤ p x := by
      intro g hg1 x
      rw [hT g x]
      have hm : Measurable fun y ↦ G x y * q y := (hG.comp measurable_prodMk_left).mul hq_meas
      have hg_int : Integrable (fun y ↦ (G x y * q y).toReal) μ :=
        integrable_toReal_of_lintegral_ne_top hm.aemeasurable (hq_fin x).ne
      have hfg_int : Integrable (fun y ↦ g y * (G x y * q y).toReal) μ :=
        hg_int.bdd_mul g.measurable.aestronglyMeasurable
          (Eventually.of_forall fun y ↦ by
            simpa only [Real.norm_eq_abs] using (g.norm_coe_le_norm y).trans hg1)
      refine (norm_integral_le_integral_norm _).trans ((integral_mono hfg_int.norm hg_int
        fun y ↦ ?_).trans_eq (integral_toReal hm.aemeasurable (ae_lt_top hm (hq_fin x).ne)))
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_of_le_one_left ENNReal.toReal_nonneg ((g.norm_coe_le_norm y).trans hg1)
    have hp_cont_L : Continuous (fun z : L ↦ p z.val) := hq_cont.comp continuous_subtypeVal
    obtain ⟨z_max, hz_max⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hp_cont_L.continuousOn
    let M : ℝ := max (p z_max) 0
    let A : Set (L →ᵇ ℝ) := res '' Metric.closedBall 0 1
    have hA_in : ∀ g ∈ A, ∀ z : L, g z ∈ Set.Icc (-M) M := by
      rintro _ ⟨f, hf, rfl⟩ z
      have habs : |T f z.val| ≤ p z.val := hT_le_p (by simpa using hf) z.val
      exact abs_le.mp (habs.trans ((hz_max.2 (mem_univ z)).trans (le_max_left _ _)))
    have hA_equi : Equicontinuous ((↑) : A → L → ℝ) := fun z₀ ↦
      Metric.equicontinuousAt_iff_right.mpr fun η hη ↦ by
        obtain ⟨U, hU, hU_bound⟩ := equicontinuous_lintegral_kernel_mul hG hG_lsc hq_meas
          hq_fin hq_cont z₀.val (half_pos hη)
        filter_upwards [continuous_subtypeVal.continuousAt hU] with z hz ⟨_, f, hf, rfl⟩
        have hf1 : ‖f‖ ≤ 1 := by simpa using hf
        change dist (T f z₀.val) (T f z.val) < η
        rw [Real.dist_eq, abs_sub_comm, hT f z.val, hT f z₀.val]
        exact (hU_bound z.val hz f hf1).trans_lt (half_lt_self hη)
    have hA_tb : TotallyBounded A :=
      (isCompact_iff_totallyBounded_isComplete.mp
        (BoundedContinuousFunction.arzela_ascoli (Set.Icc (-M) M) isCompact_Icc A
          (fun g x hg ↦ hA_in g hg x) hA_equi)).1.subset subset_closure
    let δ : ℝ := (ε / 4) * (c₀ : ℝ)
    have hδ_pos : 0 < δ := mul_pos (by linarith) (NNReal.coe_pos.mpr hc₀_pos)
    obtain ⟨sA, hsA_fin, hsA_cov⟩ := Metric.totallyBounded_iff.mp hA_tb δ hδ_pos
    let sA_hit : Set (L →ᵇ ℝ) := {g ∈ sA | (A ∩ Metric.ball g δ).Nonempty}
    have hsA_hit_fin : sA_hit.Finite := hsA_fin.subset fun _ h ↦ h.1
    have : Finite sA_hit := hsA_hit_fin.to_subtype
    choose witness hwit_mem using fun g : sA_hit ↦ g.property.2
    let t₀ : Set (BoundedBorelMap X ℝ) := range fun g : sA_hit ↦ (hwit_mem g).1.choose
    refine ⟨T '' t₀, (finite_range _).image T, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    have hres_mem : res f ∈ A := ⟨f, hf, rfl⟩
    obtain ⟨g, hgsA, hres_ball⟩ := mem_iUnion₂.mp (hsA_cov hres_mem)
    let g' : sA_hit := ⟨g, hgsA, ⟨res f, hres_mem, hres_ball⟩⟩
    let f₀ : BoundedBorelMap X ℝ := (hwit_mem g').1.choose
    have hf₀_spec := (hwit_mem g').1.choose_spec
    have hwit_ball : dist (witness g') g < δ := by simpa [Metric.mem_ball] using (hwit_mem g').2
    have hdist_L : dist (res f) (res f₀) < 2 * δ := by
      calc
        dist (res f) (res f₀) ≤ dist (res f) g + dist g (res f₀) := dist_triangle _ _ _
        _ < δ + δ := add_lt_add hres_ball (by rw [hf₀_spec.2, dist_comm]; exact hwit_ball)
        _ = 2 * δ := by ring
    let c_scale : ℝ≥0 := ⟨2 * δ, by positivity⟩ / c₀
    let Φ : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal |T f x - T f₀ x|
    have hf1 : ‖f‖ ≤ 1 := by simpa using hf
    have hf₀1 : ‖f₀‖ ≤ 1 := by rw [← dist_zero_right]; exact Metric.mem_closedBall.mp hf₀_spec.1
    obtain ⟨h₁, h₂, hh₁_m, hh₂_m, hh₁_f, hh₂_f, hh₁_h, hh₂_h, hTf_eq⟩ :=
      exists_harmonicOn_diff_of_norm_le_one hG hG_pot hG_harm hq_meas hq_supp hq_fin hq_cont hf1
    obtain ⟨h₀₁, h₀₂, hh₀₁_m, hh₀₂_m, hh₀₁_f, hh₀₂_f, hh₀₁_h, hh₀₂_h, hTf₀_eq⟩ :=
      exists_harmonicOn_diff_of_norm_le_one hG hG_pot hG_harm hq_meas hq_supp hq_fin hq_cont hf₀1
    have hΦ_eq : Φ = fun x ↦ ENNReal.ofReal |((h₁ + h₀₂) x).toReal - ((h₂ + h₀₁) x).toReal| := by
      ext x; dsimp [Φ]
      simp only [hT f x, hT f₀ x, hTf_eq x, hTf₀_eq x,
        ENNReal.toReal_add (hh₁_f x).ne (hh₀₂_f x).ne,
        ENNReal.toReal_add (hh₂_f x).ne (hh₀₁_f x).ne]
      congr 2; ring
    have hΦ_sub : IsSubharmonicOn W Lᶜ Φ := by
      rw [hΦ_eq]
      exact IsSubharmonicOn.abs_sub_toReal (hh₁_h.add hh₀₂_h hh₁_m) (hh₂_h.add hh₀₁_h hh₂_m)
        (hh₁_m.add hh₀₂_m) (hh₂_m.add hh₀₁_m)
    have hΦ_le_L : ∀ z ∈ L, Φ z ≤ (c_scale • w₀) z := fun z hzL ↦ by
      have hdist_z : |T f z - T f₀ z| ≤ 2 * δ :=
        (Real.dist_eq _ _).symm.trans_le
          ((BoundedContinuousFunction.dist_coe_le_dist ⟨z, hzL⟩).trans hdist_L.le)
      have hc_eq : ((2 * δ : ℝ)) = (c_scale : ℝ) * (c₀ : ℝ) := by
        dsimp [c_scale]; exact (div_mul_cancel₀ (2 * δ) (NNReal.coe_ne_zero.mpr hc₀_pos.ne')).symm
      calc
        Φ z ≤ ENNReal.ofReal (2 * δ) := ENNReal.ofReal_le_ofReal hdist_z
        _ = (c_scale : ℝ≥0∞) * (c₀ : ℝ≥0∞) := by
              rw [hc_eq, ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
                ENNReal.ofReal_coe_nnreal]
        _ ≤ (c_scale • w₀) z := mul_le_mul_of_nonneg_left (hc₀_le z hzL) zero_le
    have hΦ_le_2p : ∀ x : X, Φ x ≤ ((2 : ℝ≥0) • fun z ↦ ∫⁻ y, G z y * q y ∂μ) x := fun x ↦ by
      have h1 : |T f x| ≤ p x := hT_le_p hf1 x; have h2 : |T f₀ x| ≤ p x := hT_le_p hf₀1 x
      calc
        Φ x ≤ ENNReal.ofReal (2 * p x) :=
          ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans (by linarith))
        _ = ((2 : ℝ≥0) : ℝ≥0∞) * ∫⁻ y, G x y * q y ∂μ := by
              rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
                ENNReal.ofReal_toReal (hq_fin x).ne]; rfl
    have hΦ_vanish : ∀ x : X,
        (⨅ (K : Set X) (_ : IsCompact K), ⨆ A : Set X,
          ∫⁻ z in Kᶜ, Φ z ∂(balayageMeasure W A x)) = 0 := by
      intro x; let K := CompactExhaustion.choice X
      have htend2 : Tendsto (fun n : ℕ ↦ ⨆ A : Set X,
          ∫⁻ z in (K n)ᶜ, ((2 : ℝ≥0) • fun w ↦ ∫⁻ y, G w y * q y ∂μ) z ∂(balayageMeasure W A x))
          atTop (𝓝 0) := by
        have hrew : (fun n : ℕ ↦ ⨆ A : Set X,
            ∫⁻ z in (K n)ᶜ, ((2 : ℝ≥0) • fun w ↦ ∫⁻ y, G w y * q y ∂μ) z ∂(balayageMeasure W A x)) =
            fun n ↦ ((2 : ℝ≥0) : ℝ≥0∞) * ⨆ A : Set X,
              ∫⁻ z in (K n)ᶜ, (∫⁻ y, G z y * q y ∂μ) ∂(balayageMeasure W A x) := by
          ext n; simp only [Pi.smul_apply, ENNReal.smul_def, smul_eq_mul]; rw [ENNReal.mul_iSup]
          congr 1; ext A; exact lintegral_const_mul' ((2 : ℝ≥0) : ℝ≥0∞) _ ENNReal.coe_ne_top
        rw [hrew]
        convert ENNReal.Tendsto.const_mul
          (tendsto_sup_setLIntegral_kernel_compl hG hG_pot hq_meas hq_fin x)
          (Or.inr ENNReal.coe_ne_top) using 2; simp
      refine le_antisymm ?_ zero_le
      refine le_of_tendsto_of_tendsto' tendsto_const_nhds htend2 fun n ↦ ?_
      refine (iInf₂_le (K n) (K.isCompact n)).trans (iSup_mono fun A ↦ ?_)
      exact setLIntegral_mono' (K.isCompact n).isClosed.measurableSet.compl fun z _ ↦ hΦ_le_2p z
    have hdom := le_of_isSubharmonicOn_of_le_on_compact hL
      (IsBalayageSpace.smul_mem c_scale hw₀W)
      (ENNReal.continuous_ofReal.comp ((hT_cont f).sub (hT_cont f₀)).abs)
      (fun _ ↦ ENNReal.ofReal_lt_top) hΦ_sub hΦ_le_L hΦ_vanish
    refine mem_iUnion₂.mpr ⟨T f₀, mem_image_of_mem T (mem_range_self g'), ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    refine ((BoundedBorelMap.norm_le (by positivity)).2 fun x ↦ ?_).trans_lt (half_lt_self hε)
    rw [BoundedBorelMap.sub_apply, Real.norm_eq_abs]
    simp only [Pi.smul_apply, ENNReal.smul_def, smul_eq_mul] at hdom
    have hx_le : Φ x ≤ ENNReal.ofReal (ε / 2) := by
      calc Φ x ≤ (c_scale : ℝ≥0∞) * w₀ x := hdom x
        _ ≤ (c_scale : ℝ≥0∞) := mul_le_of_le_one_right zero_le (hw₀_le x)
        _ = ENNReal.ofReal (ε / 2) := by
              rw [← ENNReal.ofReal_coe_nnreal]
              change ENNReal.ofReal ((2 * δ) / (c₀ : ℝ)) = ENNReal.ofReal (ε / 2)
              dsimp [δ]; congr 1; field_simp [NNReal.coe_ne_zero.mpr hc₀_pos.ne']; norm_num
    simpa [Φ] using (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hx_le
end KernelPotential

end

end PaperLib.MeasureTheory
