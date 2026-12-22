module

public import PaperLib.Probability.SetValuedMartingale.StochasticIntegral

import PaperLib.Probability.SetValuedMartingale.Decomposable
import PaperLib.Probability.SetValuedMartingale.MartingaleSelection

/-!
# Stochastic Integral Representation Theorems for Set-Valued Martingales and Submartingales

This module proves the stochastic integral representation theorems for set-valued martingales and
submartingales taking values in a separable real Hilbert space $H$:

1. **Set-valued martingale representation on $H \times \mathcal{L}_{\mathbb{F}}^2(H)$
   (`MeasureTheory.IsSetValuedMartingale.exists_extSetValuedItoIntegral_ae_eq`)**:
   for any $L^2$-integrably bounded set-valued $\mathbb{F}$-martingale $M = (M_t)_{t \ge 0}$,
   there exists a nonempty family $\mathcal{G} \subseteq H \times \mathcal{L}_{\mathbb{F}}^2(H)$
   (arising from the $L^2$-martingale selectors $\mathrm{MS}^2(M)$) such that
   $M_t = \int_\Theta^t \mathcal{G}\,dB_\tau$ $P$-a.s. for every $t \ge 0$, together with the
   zero-origin specialization
   (`MeasureTheory.IsSetValuedMartingale.exists_setValuedItoIntegral_ae_eq_of_zero`)
   $M_t = \int_0^t G\,dB_\tau$ $P$-a.s. when $M_0 = \{0\}$ $P$-a.s.
2. **Set-valued submartingale representation
   (`MeasureTheory.IsSetValuedSubmartingale.exists_extSetValuedItoIntegral_ae_eq`,
   `MeasureTheory.IsSetValuedSubmartingale.exists_setValuedItoIntegral_ae_eq`)**:
   for any $L^2$-integrably bounded set-valued $\mathbb{F}$-submartingale $F = (F_t)_{t \ge 0}$
   admitting a Castaing representation
   $F_t(\omega) = \overline{\{f_t^k(\omega) : k \in \mathbb{N}\}}$ whose conditional expectations
   satisfy $\mathbb{E}[f_t^k \mid \mathcal{F}_s] \in S_{F_s}(\mathcal{F}_s)$ for all $s < t$ and
   $k \in \mathbb{N}$, there exists a nonempty family
   $\mathcal{G} \subseteq H \times \mathcal{L}_{\mathbb{F}}^2(H)$ such that
   $F_t = \int_\Theta^t \mathcal{G}\,dB_\tau$ $P$-a.s. for every $t \ge 0$; when in addition
   $F_0 = \{0\}$ $P$-a.s., $F_t = \int_0^t G\,dB_\tau$ $P$-a.s. for every $t \ge 0$.

## Main declarations

* `MeasureTheory.IsSetValuedMartingale.exists_extSetValuedItoIntegral_ae_eq`
* `MeasureTheory.IsSetValuedMartingale.exists_setValuedItoIntegral_ae_eq_of_zero`
* `MeasureTheory.IsSetValuedSubmartingale.exists_extSetValuedItoIntegral_ae_eq`
* `MeasureTheory.IsSetValuedSubmartingale.exists_setValuedItoIntegral_ae_eq`

## References

* Luc Tri Tuyen, Vu Thai Luan, *A representation theorem for set-valued submartingales*,
  arXiv:2312.04006 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TopologicalSpace
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace

namespace MeasureTheory

section SetValuedMartingaleAndSubmartingaleRepr

variable {Ω H ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]

omit [SeparableSpace H] in
private lemma surjective_inclusionInDoubleDual_hilbert_repr :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
  intro Φ
  let toD : H →L[ℝ] StrongDual ℝ H :=
    (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv.toContinuousLinearMap
  let y : H := (InnerProductSpace.toDual ℝ H).symm (Φ.comp toD)
  refine ⟨y, ?_⟩
  ext ψ
  have hy_eq : (InnerProductSpace.toDual ℝ H) y = Φ.comp toD :=
    (InnerProductSpace.toDual ℝ H).apply_symm_apply _
  obtain ⟨z, rfl⟩ := (InnerProductSpace.toDual ℝ H).surjective ψ
  have h1 := congrArg (fun f : StrongDual ℝ H ↦ f z) hy_eq
  have hlhs : ((InnerProductSpace.toDual ℝ H) y) z = ((InnerProductSpace.toDual ℝ H) z) y := by
    rw [InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply, real_inner_comm]
  exact hlhs.symm.trans h1

/-- **Stochastic integral representation for non-trivial initial set-valued martingales**:
for any $L^2$-integrably bounded set-valued $\mathbb{F}$-martingale $M = (M_t)_{t \ge 0}$ in a
separable real Hilbert space $H$, there exists a nonempty family
$\mathcal{G} \subseteq H \times \mathcal{L}_{\mathbb{F}}^2(H)$ such that
$M_t = \int_\Theta^t \mathcal{G}\,dB_\tau$ $P$-a.s. for every $t \ge 0$. -/
theorem IsSetValuedMartingale.exists_extSetValuedItoIntegral_ae_eq [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (i : ι) ↦ B i t ω))
    (hnat : ∀ T : ℝ≥0,
      ℱ T ≤ (Filtration.natural (fun u ω (i : ι) ↦ B i u ω) hmeas).nullAugment P T)
    {M : ℝ≥0 → Ω → Set H} (hM : IsSetValuedMartingale M ℱ P)
    (hM_ib : ∀ t : ℝ≥0, IsIntegrablyBounded (ℱ t) P 2 (M t)) :
    ∃ 𝒢 : Set (H × (ι → ℝ≥0 → Ω → H)),
      𝒢.Nonempty ∧ (∀ p ∈ 𝒢, ExtHilbertBrownianIntegrable ℱ P p) ∧
      ∀ t : ℝ≥0, M t =ᵐ[P] extSetValuedItoIntegral hB hc 𝒢 t := by
  have hex_f : ∀ f : martingaleSelectionsL2 M ℱ P,
      ∃ Z : ι → ℝ≥0 → Ω → H, (∀ i, HilbertBrownianIntegrable ℱ P (Z i)) ∧
        ∀ t : ℝ≥0, f.val t =ᵐ[P] fun ω ↦ (∫ ω', f.val 0 ω' ∂P) + hB.multiHilbertIto hc Z t ω :=
    fun f ↦ hB.exists_global_multiHilbertBrownianIntegrable_martingale_ae_eq
      hc hmeas hnat (mem_martingaleSelectionsL2_iff.mp f.property).1
      (mem_martingaleSelectionsL2_iff.mp f.property).2.1
  choose Zf hZf_bi hZf_ae using hex_f
  let 𝒢 : Set (H × (ι → ℝ≥0 → Ω → H)) :=
    Set.range fun f : martingaleSelectionsL2 M ℱ P ↦ (∫ ω', f.val 0 ω' ∂P, Zf f)
  have hMS_ne : (martingaleSelectionsL2 M ℱ P).Nonempty := by
    obtain ⟨ξ₀, hξ₀⟩ := (hM_ib 0).lpSelections_nonempty (ℱ.le 0)
    obtain ⟨f₀, hf₀_mart, _, hf₀_lp, hf₀_mem⟩ :=
      hM.exists_martingale_selection_through surjective_inclusionInDoubleDual_hilbert_repr
        hM_ib 0 hξ₀
    exact ⟨f₀, mem_martingaleSelectionsL2_iff.mpr ⟨hf₀_mart, hf₀_lp, hf₀_mem⟩⟩
  have h𝒢_ne : 𝒢.Nonempty := by
    obtain ⟨f₀, hf₀⟩ := hMS_ne
    exact ⟨(∫ ω', f₀ 0 ω' ∂P, Zf ⟨f₀, hf₀⟩), ⟨⟨f₀, hf₀⟩, rfl⟩⟩
  have h𝒢_int : ∀ p ∈ 𝒢, ExtHilbertBrownianIntegrable ℱ P p := by
    rintro _ ⟨f, rfl⟩
    exact hZf_bi f
  refine ⟨𝒢, h𝒢_ne, h𝒢_int, fun t ↦ ?_⟩
  have himg_eq :
      {u : Lp H 2 P | ∃ p ∈ 𝒢, (u : Ω → H) =ᵐ[P] extHilbertIto hB hc p t} =
        {g : Lp H 2 P | ∃ f ∈ martingaleSelectionsL2 M ℱ P, (g : Ω → H) =ᵐ[P] f t} := by
    ext u
    constructor
    · rintro ⟨_, ⟨f, rfl⟩, hu⟩
      exact ⟨f.val, f.property, hu.trans (hZf_ae f t).symm⟩
    · rintro ⟨f, hf, hu⟩
      exact ⟨(∫ ω', f 0 ω' ∂P, Zf ⟨f, hf⟩), ⟨⟨f, hf⟩, rfl⟩, hu.trans (hZf_ae ⟨f, hf⟩ t)⟩
  have hsel_eq : lpSelections (ℱ t) P 2 (M t) =
      lpSelections (ℱ t) P 2 (extSetValuedItoIntegral hB hc 𝒢 t) := by
    rw [hM.lpSelections_two_eq_decomposableClosure_martingaleSelectionsL2
      surjective_inclusionInDoubleDual_hilbert_repr hM_ib t,
      lpSelections_two_extSetValuedItoIntegral hB hc h𝒢_ne h𝒢_int t, himg_eq]
  exact (lpSelections_eq_iff_ae_eq (ℱ.le t) ENNReal.ofNat_ne_top (hM.1 t)
    (isRandomSet_extSetValuedItoIntegral hB hc h𝒢_ne h𝒢_int t)
    ((hM_ib t).lpSelections_nonempty (ℱ.le t))
    (hsel_eq ▸ (hM_ib t).lpSelections_nonempty (ℱ.le t))).mp hsel_eq

/-- **Zero-origin specialization for set-valued martingales**: if $M_0 = \{0\}$ $P$-a.s., then
$M_t = \int_0^t G\,dB_\tau$ $P$-a.s. for every $t \ge 0$. -/
theorem IsSetValuedMartingale.exists_setValuedItoIntegral_ae_eq_of_zero [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (i : ι) ↦ B i t ω))
    (hnat : ∀ T : ℝ≥0,
      ℱ T ≤ (Filtration.natural (fun u ω (i : ι) ↦ B i u ω) hmeas).nullAugment P T)
    {M : ℝ≥0 → Ω → Set H} (hM : IsSetValuedMartingale M ℱ P)
    (hM_ib : ∀ t : ℝ≥0, IsIntegrablyBounded (ℱ t) P 2 (M t))
    (hM0 : M 0 =ᵐ[P] fun _ ↦ {(0 : H)}) :
    ∃ G : Set (ι → ℝ≥0 → Ω → H),
      G.Nonempty ∧ (∀ Z ∈ G, ∀ i, HilbertBrownianIntegrable ℱ P (Z i)) ∧
      ∀ t : ℝ≥0, M t =ᵐ[P] setValuedItoIntegral hB hc G t := by
  have hex_f : ∀ f : martingaleSelectionsL2 M ℱ P,
      ∃ Z : ι → ℝ≥0 → Ω → H, (∀ i, HilbertBrownianIntegrable ℱ P (Z i)) ∧
        ∀ t : ℝ≥0, f.val t =ᵐ[P] fun ω ↦ (∫ ω', f.val 0 ω' ∂P) + hB.multiHilbertIto hc Z t ω :=
    fun f ↦ hB.exists_global_multiHilbertBrownianIntegrable_martingale_ae_eq
      hc hmeas hnat (mem_martingaleSelectionsL2_iff.mp f.property).1
      (mem_martingaleSelectionsL2_iff.mp f.property).2.1
  choose Zf hZf_bi hZf_ae using hex_f
  let G : Set (ι → ℝ≥0 → Ω → H) := Set.range Zf
  have hMS_ne : (martingaleSelectionsL2 M ℱ P).Nonempty := by
    obtain ⟨ξ₀, hξ₀⟩ := (hM_ib 0).lpSelections_nonempty (ℱ.le 0)
    obtain ⟨f₀, hf₀_mart, _, hf₀_lp, hf₀_mem⟩ :=
      hM.exists_martingale_selection_through surjective_inclusionInDoubleDual_hilbert_repr
        hM_ib 0 hξ₀
    exact ⟨f₀, mem_martingaleSelectionsL2_iff.mpr ⟨hf₀_mart, hf₀_lp, hf₀_mem⟩⟩
  have hG_ne : G.Nonempty := by
    obtain ⟨f₀, hf₀⟩ := hMS_ne
    exact ⟨Zf ⟨f₀, hf₀⟩, ⟨⟨f₀, hf₀⟩, rfl⟩⟩
  have hG_int : ∀ Z ∈ G, ∀ i, HilbertBrownianIntegrable ℱ P (Z i) := by
    rintro _ ⟨f, rfl⟩
    exact hZf_bi f
  have hmean_zero : ∀ f : martingaleSelectionsL2 M ℱ P, (∫ ω', f.val 0 ω' ∂P) = 0 := by
    intro f
    have hf0_ae : f.val 0 =ᵐ[P] fun _ ↦ (0 : H) := by
      filter_upwards [(mem_martingaleSelectionsL2_iff.mp f.property).2.2 0, hM0] with ω hmem h0
      rw [h0, mem_singleton_iff] at hmem
      exact hmem
    rw [integral_congr_ae hf0_ae, integral_zero]
  refine ⟨G, hG_ne, hG_int, fun t ↦ ?_⟩
  have himg_eq :
      {u : Lp H 2 P | ∃ Z ∈ G, (u : Ω → H) =ᵐ[P] hB.multiHilbertIto hc Z t} =
        {g : Lp H 2 P | ∃ f ∈ martingaleSelectionsL2 M ℱ P, (g : Ω → H) =ᵐ[P] f t} := by
    ext u
    constructor
    · rintro ⟨_, ⟨f, rfl⟩, hu⟩
      refine ⟨f.val, f.property, hu.trans ?_⟩
      filter_upwards [hZf_ae f t] with ω hω
      rw [hω, hmean_zero f, zero_add]
    · rintro ⟨f, hf, hu⟩
      refine ⟨Zf ⟨f, hf⟩, ⟨⟨f, hf⟩, rfl⟩, hu.trans ?_⟩
      filter_upwards [hZf_ae ⟨f, hf⟩ t] with ω hω
      rw [hω, hmean_zero ⟨f, hf⟩, zero_add]
  have hsel_eq : lpSelections (ℱ t) P 2 (M t) =
      lpSelections (ℱ t) P 2 (setValuedItoIntegral hB hc G t) := by
    rw [hM.lpSelections_two_eq_decomposableClosure_martingaleSelectionsL2
      surjective_inclusionInDoubleDual_hilbert_repr hM_ib t,
      lpSelections_two_setValuedItoIntegral hB hc hG_ne hG_int t, himg_eq]
  exact (lpSelections_eq_iff_ae_eq (ℱ.le t) ENNReal.ofNat_ne_top (hM.1 t)
    (isRandomSet_setValuedItoIntegral hB hc hG_ne hG_int t)
    ((hM_ib t).lpSelections_nonempty (ℱ.le t))
    (hsel_eq ▸ (hM_ib t).lpSelections_nonempty (ℱ.le t))).mp hsel_eq

/-- **Extended stochastic integral representation for non-singleton initial set-valued
submartingales**: let $F = (F_t)_{t \ge 0}$ be an $L^2$-integrably bounded set-valued
$\mathbb{F}$-submartingale in a separable real Hilbert space $H$ admitting a Castaing
representation $F_t(\omega) = \overline{\{f_t^k(\omega) : k \in \mathbb{N}\}}$ such that
$\mathbb{E}[f_t^k \mid \mathcal{F}_s](\omega) \in F_s(\omega)$ $P$-a.s. for all $s < t$ and
$k \in \mathbb{N}$. Then there exists a nonempty family
$\mathcal{G} \subseteq H \times \mathcal{L}_{\mathbb{F}}^2(H)$ such that
$F_t = \int_\Theta^t \mathcal{G}\,dB_\tau$ $P$-a.s. for every $t \ge 0$. -/
theorem IsSetValuedSubmartingale.exists_extSetValuedItoIntegral_ae_eq [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (i : ι) ↦ B i t ω))
    (hnat : ∀ T : ℝ≥0,
      ℱ T ≤ (Filtration.natural (fun u ω (i : ι) ↦ B i u ω) hmeas).nullAugment P T)
    {F : ℝ≥0 → Ω → Set H} (hF : IsSetValuedSubmartingale F ℱ P)
    (hF_ib : ∀ t : ℝ≥0, IsIntegrablyBounded (ℱ t) P 2 (F t))
    (hcast : ∀ t : ℝ≥0, ∃ f_diag : ℕ → Ω → H,
      (∀ k, MemLp (f_diag k) 2 P) ∧
      (∀ k, StronglyMeasurable[ℱ t] (f_diag k)) ∧
      (∀ ω, F t ω = closure (Set.range fun k ↦ f_diag k ω)) ∧
      ∀ s < t, ∀ k, ∀ᵐ ω ∂P, P[f_diag k | ℱ s] ω ∈ F s ω) :
    ∃ 𝒢 : Set (H × (ι → ℝ≥0 → Ω → H)),
      𝒢.Nonempty ∧ (∀ p ∈ 𝒢, ExtHilbertBrownianIntegrable ℱ P p) ∧
      ∀ t : ℝ≥0, F t =ᵐ[P] extSetValuedItoIntegral hB hc 𝒢 t := by
  choose f_diag hf_lp hf_sm hf_dense hf_ce using hcast
  have hex_M : ∀ idx : ℝ≥0 × ℕ, ∃ M : ℝ≥0 → Ω → H,
      Martingale M ℱ P ∧ (M idx.1 =ᵐ[P] f_diag idx.1 idx.2) ∧
      (∀ t : ℝ≥0, MemLp (M t) 2 P) ∧ ∀ t : ℝ≥0, ∀ᵐ ω ∂P, M t ω ∈ F t ω := by
    rintro ⟨r, k⟩
    have hξ : (hf_lp r k).toLp (f_diag r k) ∈ lpSelections (ℱ r) P 2 (F r) := by
      refine ⟨(hf_sm r k).aestronglyMeasurable.congr (hf_lp r k).coeFn_toLp.symm, ?_⟩
      filter_upwards [(hf_lp r k).coeFn_toLp] with ω hω
      rw [hω, hf_dense r ω]
      exact subset_closure ⟨k, rfl⟩
    obtain ⟨M, hM_mart, hMr, hM_lp, hM_ge⟩ :=
      hF.exists_martingale_selection_from surjective_inclusionInDoubleDual_hilbert_repr
        hF_ib r hξ
    have hMr' : M r =ᵐ[P] f_diag r k := hMr.trans (hf_lp r k).coeFn_toLp
    refine ⟨M, hM_mart, hMr', hM_lp, fun t ↦ ?_⟩
    rcases lt_trichotomy t r with hlt | rfl | hgt
    · have hce_M : M t =ᵐ[P] P[M r | ℱ t] := (hM_mart.condExp_ae_eq hlt.le).symm
      have hce_f : P[M r | ℱ t] =ᵐ[P] P[f_diag r k | ℱ t] := condExp_congr_ae hMr'
      filter_upwards [hce_M.trans hce_f, hf_ce r t hlt k] with ω h1 h2
      rwa [h1]
    · exact hM_ge t le_rfl
    · exact hM_ge t hgt.le
  choose M hM_mart hM_diag hM_lp hM_mem using hex_M
  have hex_Z : ∀ idx : ℝ≥0 × ℕ,
      ∃ Z : ι → ℝ≥0 → Ω → H, (∀ i, HilbertBrownianIntegrable ℱ P (Z i)) ∧
        ∀ t : ℝ≥0, M idx t =ᵐ[P] fun ω ↦ (∫ ω', M idx 0 ω' ∂P) + hB.multiHilbertIto hc Z t ω :=
    fun idx ↦ hB.exists_global_multiHilbertBrownianIntegrable_martingale_ae_eq
      hc hmeas hnat (hM_mart idx) (hM_lp idx)
  choose Zidx hZidx_bi hZidx_ae using hex_Z
  let 𝒢 : Set (H × (ι → ℝ≥0 → Ω → H)) :=
    Set.range fun idx : ℝ≥0 × ℕ ↦ (∫ ω', M idx 0 ω' ∂P, Zidx idx)
  have h𝒢_ne : 𝒢.Nonempty := ⟨(∫ ω', M (0, 0) 0 ω' ∂P, Zidx (0, 0)), ⟨(0, 0), rfl⟩⟩
  have h𝒢_int : ∀ p ∈ 𝒢, ExtHilbertBrownianIntegrable ℱ P p := by
    rintro _ ⟨idx, rfl⟩
    exact hZidx_bi idx
  refine ⟨𝒢, h𝒢_ne, h𝒢_int, fun t ↦ ?_⟩
  let J : Set (Lp H 2 P) :=
    {u : Lp H 2 P | ∃ p ∈ 𝒢, (u : Ω → H) =ᵐ[P] extHilbertIto hB hc p t}
  have hsel_eq : lpSelections (ℱ t) P 2 (F t) = decomposableClosure (ℱ t) J := by
    have hcast_t : lpSelections (ℱ t) P 2 (F t) =
        decomposableClosure (ℱ t) (Set.range fun k : ℕ ↦ (hf_lp t k).toLp (f_diag t k)) :=
      lpSelections_eq_decomposableClosure_of_castaing (ℱ.le t) ENNReal.ofNat_ne_top
        (Eventually.of_forall fun ω ↦ (hF.2.1 t ω).2.1) (hf_lp t) (hf_sm t)
        (Eventually.of_forall fun ω ↦ hf_dense t ω)
    refine Subset.antisymm ?_ ?_
    · rw [hcast_t]
      refine closure_mono
        (decomposableHull_min ?_ (isDecomposable_decomposableHull (𝒜 := ℱ t) J))
      rintro _ ⟨k, rfl⟩
      refine subset_decomposableHull (𝒜 := ℱ t) J
        ⟨(∫ ω', M (t, k) 0 ω' ∂P, Zidx (t, k)), ⟨(t, k), rfl⟩, ?_⟩
      exact ((hf_lp t k).coeFn_toLp).trans ((hM_diag (t, k)).symm.trans (hZidx_ae (t, k) t))
    · refine decomposableClosure_min ?_
        (isClosed_lpSelections (ℱ.le t) (Eventually.of_forall fun ω ↦ (hF.2.1 t ω).2.1))
        (isDecomposable_lpSelections (ℱ.le t) (F t))
      rintro u ⟨_, ⟨idx, rfl⟩, hu⟩
      have hu_M : (u : Ω → H) =ᵐ[P] M idx t := hu.trans (hZidx_ae idx t).symm
      refine ⟨((hM_mart idx).stronglyAdapted t).aestronglyMeasurable.congr hu_M.symm, ?_⟩
      filter_upwards [hu_M, hM_mem idx t] with ω h1 h2
      rwa [h1]
  exact extSetValuedItoIntegral_unique_ae hB hc h𝒢_ne h𝒢_int t (hF.1 t) hsel_eq

/-- **Set-valued submartingale representation theorem (zero initial value)**: under the
hypotheses of `MeasureTheory.IsSetValuedSubmartingale.exists_extSetValuedItoIntegral_ae_eq`, if
in addition $F_0 = \{0\}$ $P$-a.s., then there exists a nonempty family
$G \subseteq \mathcal{L}_{\mathbb{F}}^2(H)$ such that $F_t = \int_0^t G\,dB_\tau$ $P$-a.s. for
every $t \ge 0$. -/
theorem IsSetValuedSubmartingale.exists_setValuedItoIntegral_ae_eq [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (i : ι) ↦ B i t ω))
    (hnat : ∀ T : ℝ≥0,
      ℱ T ≤ (Filtration.natural (fun u ω (i : ι) ↦ B i u ω) hmeas).nullAugment P T)
    {F : ℝ≥0 → Ω → Set H} (hF : IsSetValuedSubmartingale F ℱ P)
    (hF_ib : ∀ t : ℝ≥0, IsIntegrablyBounded (ℱ t) P 2 (F t))
    (hF0 : F 0 =ᵐ[P] fun _ ↦ {(0 : H)})
    (hcast : ∀ t : ℝ≥0, ∃ f_diag : ℕ → Ω → H,
      (∀ k, MemLp (f_diag k) 2 P) ∧
      (∀ k, StronglyMeasurable[ℱ t] (f_diag k)) ∧
      (∀ ω, F t ω = closure (Set.range fun k ↦ f_diag k ω)) ∧
      ∀ s < t, ∀ k, ∀ᵐ ω ∂P, P[f_diag k | ℱ s] ω ∈ F s ω) :
    ∃ G : Set (ι → ℝ≥0 → Ω → H),
      G.Nonempty ∧ (∀ Z ∈ G, ∀ i, HilbertBrownianIntegrable ℱ P (Z i)) ∧
      ∀ t : ℝ≥0, F t =ᵐ[P] setValuedItoIntegral hB hc G t := by
  choose f_diag hf_lp hf_sm hf_dense hf_ce using hcast
  have hex_M : ∀ idx : ℝ≥0 × ℕ, ∃ M : ℝ≥0 → Ω → H,
      Martingale M ℱ P ∧ (M idx.1 =ᵐ[P] f_diag idx.1 idx.2) ∧
      (∀ t : ℝ≥0, MemLp (M t) 2 P) ∧ ∀ t : ℝ≥0, ∀ᵐ ω ∂P, M t ω ∈ F t ω := by
    rintro ⟨r, k⟩
    have hξ : (hf_lp r k).toLp (f_diag r k) ∈ lpSelections (ℱ r) P 2 (F r) := by
      refine ⟨(hf_sm r k).aestronglyMeasurable.congr (hf_lp r k).coeFn_toLp.symm, ?_⟩
      filter_upwards [(hf_lp r k).coeFn_toLp] with ω hω
      rw [hω, hf_dense r ω]
      exact subset_closure ⟨k, rfl⟩
    obtain ⟨M, hM_mart, hMr, hM_lp, hM_ge⟩ :=
      hF.exists_martingale_selection_from surjective_inclusionInDoubleDual_hilbert_repr
        hF_ib r hξ
    have hMr' : M r =ᵐ[P] f_diag r k := hMr.trans (hf_lp r k).coeFn_toLp
    refine ⟨M, hM_mart, hMr', hM_lp, fun t ↦ ?_⟩
    rcases lt_trichotomy t r with hlt | rfl | hgt
    · have hce_M : M t =ᵐ[P] P[M r | ℱ t] := (hM_mart.condExp_ae_eq hlt.le).symm
      have hce_f : P[M r | ℱ t] =ᵐ[P] P[f_diag r k | ℱ t] := condExp_congr_ae hMr'
      filter_upwards [hce_M.trans hce_f, hf_ce r t hlt k] with ω h1 h2
      rwa [h1]
    · exact hM_ge t le_rfl
    · exact hM_ge t hgt.le
  choose M hM_mart hM_diag hM_lp hM_mem using hex_M
  have hex_Z : ∀ idx : ℝ≥0 × ℕ,
      ∃ Z : ι → ℝ≥0 → Ω → H, (∀ i, HilbertBrownianIntegrable ℱ P (Z i)) ∧
        ∀ t : ℝ≥0, M idx t =ᵐ[P] fun ω ↦ (∫ ω', M idx 0 ω' ∂P) + hB.multiHilbertIto hc Z t ω :=
    fun idx ↦ hB.exists_global_multiHilbertBrownianIntegrable_martingale_ae_eq
      hc hmeas hnat (hM_mart idx) (hM_lp idx)
  choose Zidx hZidx_bi hZidx_ae using hex_Z
  have hmean_zero : ∀ idx : ℝ≥0 × ℕ, (∫ ω', M idx 0 ω' ∂P) = 0 := by
    intro idx
    have h0_ae : M idx 0 =ᵐ[P] fun _ ↦ (0 : H) := by
      filter_upwards [hM_mem idx 0, hF0] with ω hmem h0
      rw [h0, mem_singleton_iff] at hmem
      exact hmem
    rw [integral_congr_ae h0_ae, integral_zero]
  let G : Set (ι → ℝ≥0 → Ω → H) := Set.range Zidx
  have hG_ne : G.Nonempty := ⟨Zidx (0, 0), ⟨(0, 0), rfl⟩⟩
  have hG_int : ∀ Z ∈ G, ∀ i, HilbertBrownianIntegrable ℱ P (Z i) := by
    rintro _ ⟨idx, rfl⟩
    exact hZidx_bi idx
  refine ⟨G, hG_ne, hG_int, fun t ↦ ?_⟩
  let J0 : Set (Lp H 2 P) :=
    {u : Lp H 2 P | ∃ Z ∈ G, (u : Ω → H) =ᵐ[P] hB.multiHilbertIto hc Z t}
  have hsel_eq : lpSelections (ℱ t) P 2 (F t) = decomposableClosure (ℱ t) J0 := by
    have hcast_t : lpSelections (ℱ t) P 2 (F t) =
        decomposableClosure (ℱ t) (Set.range fun k : ℕ ↦ (hf_lp t k).toLp (f_diag t k)) :=
      lpSelections_eq_decomposableClosure_of_castaing (ℱ.le t) ENNReal.ofNat_ne_top
        (Eventually.of_forall fun ω ↦ (hF.2.1 t ω).2.1) (hf_lp t) (hf_sm t)
        (Eventually.of_forall fun ω ↦ hf_dense t ω)
    refine Subset.antisymm ?_ ?_
    · rw [hcast_t]
      refine closure_mono
        (decomposableHull_min ?_ (isDecomposable_decomposableHull (𝒜 := ℱ t) J0))
      rintro _ ⟨k, rfl⟩
      refine subset_decomposableHull (𝒜 := ℱ t) J0 ⟨Zidx (t, k), ⟨(t, k), rfl⟩, ?_⟩
      filter_upwards [(hf_lp t k).coeFn_toLp, hM_diag (t, k), hZidx_ae (t, k) t] with ω h1 h2 h3
      rw [h1, ← h2, h3, hmean_zero (t, k), zero_add]
    · refine decomposableClosure_min ?_
        (isClosed_lpSelections (ℱ.le t) (Eventually.of_forall fun ω ↦ (hF.2.1 t ω).2.1))
        (isDecomposable_lpSelections (ℱ.le t) (F t))
      rintro u ⟨_, ⟨idx, rfl⟩, hu⟩
      have hu_M : (u : Ω → H) =ᵐ[P] M idx t := by
        filter_upwards [hu, hZidx_ae idx t] with ω h1 h2
        rw [h1, h2, hmean_zero idx, zero_add]
      refine ⟨((hM_mart idx).stronglyAdapted t).aestronglyMeasurable.congr hu_M.symm, ?_⟩
      filter_upwards [hu_M, hM_mem idx t] with ω h1 h2
      rwa [h1]
  have hsel_set : lpSelections (ℱ t) P 2 (F t) =
      lpSelections (ℱ t) P 2 (setValuedItoIntegral hB hc G t) :=
    hsel_eq.trans (lpSelections_two_setValuedItoIntegral hB hc hG_ne hG_int t).symm
  exact (lpSelections_eq_iff_ae_eq (ℱ.le t) ENNReal.ofNat_ne_top (hF.1 t)
    (isRandomSet_setValuedItoIntegral hB hc hG_ne hG_int t)
    ((hF_ib t).lpSelections_nonempty (ℱ.le t))
    (hsel_set ▸ (hF_ib t).lpSelections_nonempty (ℱ.le t))).mp hsel_set

end SetValuedMartingaleAndSubmartingaleRepr

end MeasureTheory
