module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
import PaperLib.Analysis.AnalyticOMinimality.GabrielovSubanalytic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Multivariate Real-Analytic Łojasiewicz Gradient Inequality

Establishes the **Multivariate Real-Analytic Łojasiewicz Gradient Inequality**
(`AnalyticAt.exists_lojasiewicz_gradient`, together with its uniformized compact constant-level
form `AnalyticAt.exists_uniform_lojasiewicz_gradient_of_isCompact`) on any finite-dimensional real
inner product space `E`: for any real-analytic potential `V : E → ℝ` at `x₀ ∈ E`, there exist a
radius `r > 0`, a constant `C > 0`, and an exponent `θ ∈ Set.Ico (1 / 2) 1` such that
`|V x - V x₀| ^ θ ≤ C * ‖gradient V x‖` for all `x ∈ Metric.ball x₀ r`.

The proof pulls `V` back along an orthonormal coordinate equivalence to `Fin m → ℝ`, restricts to a
compact coordinate box inside `Real.restrictedAnalyticOMinimalStructure`, selects a definable curve
of minimal Euclidean gradient norm on positive level fibers via definable Skolem choice,
differentiates along the curve, and extracts the rational power-law asymptotics from Miller's
valuation theorem
(`Real.OMinimalStructure.exists_unique_power_asymptotics_of_isPolynomiallyBounded`).
An active quadratic witness on `EuclideanSpace ℝ (Fin 2)` is also proved.

## Main declarations

- `AnalyticAt.exists_lojasiewicz_gradient`: multivariate real-analytic Łojasiewicz gradient
  inequality on any finite-dimensional real inner product space.
- `AnalyticAt.exists_uniform_lojasiewicz_gradient_of_isCompact`: uniformized Łojasiewicz gradient
  inequality in a tubular neighborhood of a nonempty compact constant-level set.
- `Real.exists_lojasiewicz_gradient_quadratic_witness`: active witness on
  `EuclideanSpace ℝ (Fin 2)`.

## References

* Seung-Yeal Ha, Hansol Park, Seoyeon Yang, *Relaxation dynamics of SIR-flocks with random
  epidemic states*, arXiv:2110.15539 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology Real.OMinimalStructure
open scoped ENNReal NNReal RealInnerProductSpace Gradient

section AnalyticLojasiewiczGradient

private lemma tendsto_finset_sum_nhds {ι α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] {l : Filter ℝ} (s : Finset ι) {f : ι → ℝ → α} {a : ι → α}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun t ↦ ∑ i ∈ s, f i t) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert hi] using h1.add h2

private lemma exists_Ioo_disjoint_biUnion_fin {α : Type*} {s : Set α} (hs : s.Finite)
    {f : α → Set ℝ} (hf : ∀ a ∈ s, ∃ δ > (0 : ℝ), Ioo 0 δ ∩ f a = ∅) :
    ∃ δ > (0 : ℝ), Ioo 0 δ ∩ (⋃ a ∈ s, f a) = ∅ := by
  classical
  by_cases hne : hs.toFinset.Nonempty
  · choose δ hδ hdisj using fun a (ha : a ∈ s) ↦ hf a ha
    refine ⟨hs.toFinset.inf' hne (fun a ↦ if h : a ∈ s then δ a h else 1),
      (Finset.lt_inf'_iff hne).2 fun a ha ↦ by simp [hs.mem_toFinset.1 ha, hδ],
      eq_empty_of_forall_notMem fun x ⟨hx, hxu⟩ ↦ ?_⟩
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 hxu
    have hle := Finset.inf'_le (fun b ↦ if h : b ∈ s then δ b h else 1) (hs.mem_toFinset.2 ha)
    simp only [ha, ↓reduceDIte] at hle
    exact notMem_empty x <| hdisj a ha ▸ ⟨⟨hx.1, hx.2.trans_le hle⟩, hxa⟩
  · refine ⟨1, one_pos, eq_empty_of_forall_notMem fun x ⟨_, hxu⟩ ↦ ?_⟩
    obtain ⟨a, ha, _⟩ := mem_iUnion₂.1 hxu
    exact hne ⟨a, hs.mem_toFinset.2 ha⟩

private lemma exists_Ioo_disjoint_or_subset_fupi {S : Set ℝ}
    (hS : S.IsFiniteUnionOfPointsAndIntervals) :
    ∃ δ > (0 : ℝ), Ioo 0 δ ∩ S = ∅ ∨ Ioo 0 δ ⊆ S := by
  obtain ⟨F, 𝒥, hF, h𝒥, hopen, hEq⟩ := Set.isFiniteUnionOfPointsAndIntervals_iff_biUnion.1 hS
  by_cases hex : ∃ I ∈ 𝒥, ∃ δ > (0 : ℝ), Ioo 0 δ ⊆ I
  · rcases hex with ⟨I, hI, δ, hδ, hsub⟩
    exact ⟨δ, hδ, Or.inr (hsub.trans (hEq.symm ▸ (subset_biUnion_of_mem (u := id) hI).trans
      subset_union_right))⟩
  · push Not at hex
    have hI_disj : ∀ I ∈ 𝒥, ∃ δ > (0 : ℝ), Ioo 0 δ ∩ I = ∅ := fun I hI ↦ by
      rcases hopen I hI with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
      · exact ⟨1, one_pos, by simp⟩
      · exact False.elim (hex univ hI 1 one_pos (subset_univ _))
      · have hb : b ≤ 0 := by by_contra! h; exact hex (Iio b) hI b h fun _ ht ↦ ht.2
        exact ⟨1, one_pos, eq_empty_of_forall_notMem fun t ⟨h1, h2⟩ ↦ by
          have : t < b := h2; linarith [h1.1]⟩
      · have ha : 0 < a := by
          by_contra! h; exact hex (Ioi a) hI 1 one_pos fun _ ht ↦ h.trans_lt ht.1
        exact ⟨a, ha, eq_empty_of_forall_notMem fun t ⟨h1, h2⟩ ↦ by
          have : a < t := h2; linarith [h1.2]⟩
      · by_cases ha : 0 < a
        · exact ⟨a, ha, eq_empty_of_forall_notMem fun t ⟨h1, h2⟩ ↦ by linarith [h1.2, h2.1]⟩
        · push Not at ha
          have hb : b ≤ 0 := by
            by_contra! h; exact hex (Ioo a b) hI b h fun _ ht ↦ ⟨ha.trans_lt ht.1, ht.2⟩
          exact ⟨1, one_pos, eq_empty_of_forall_notMem fun t ⟨h1, h2⟩ ↦ by
            linarith [h1.1, h2.2]⟩
    have hF_disj : ∀ c ∈ F, ∃ δ > (0 : ℝ), Ioo 0 δ ∩ {c} = ∅ := fun c _ ↦ by
      by_cases hc : 0 < c
      · exact ⟨c, hc, eq_empty_of_forall_notMem fun t ⟨h1, h2⟩ ↦ by
          rw [mem_singleton_iff] at h2; linarith [h1.2]⟩
      · exact ⟨1, one_pos, eq_empty_of_forall_notMem fun t ⟨h1, h2⟩ ↦ by
          rw [mem_singleton_iff] at h2; linarith [h1.1]⟩
    obtain ⟨δ₁, hδ₁, h1⟩ := exists_Ioo_disjoint_biUnion_fin h𝒥 hI_disj
    obtain ⟨δ₂, hδ₂, h2⟩ := exists_Ioo_disjoint_biUnion_fin hF hF_disj
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, Or.inl (eq_empty_of_forall_notMem fun t ⟨ht, htS⟩ ↦ ?_)⟩
    rw [hEq] at htS
    rcases htS with htF | htJ
    · exact notMem_empty t <|
        h2 ▸ ⟨⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩, mem_iUnion₂.2 ⟨t, htF, rfl⟩⟩
    · exact notMem_empty t <| h1 ▸ ⟨⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩, htJ⟩

private lemma isEventuallyDefinableFun_inv_an {D : Real.OMinimalStructure} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {f : ℝ → ℝ}
    (hf : D.IsDefinableFun {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < δ₀} (fun u ↦ f (u 0))) :
    D.IsEventuallyDefinableFun (fun u ↦ f u⁻¹) := by
  let U : Set (Fin 1 → ℝ) := {u | δ₀⁻¹ < u 0}
  have hU : D.IsDefinable U := IsDefinable.const_lt_coord D δ₀⁻¹ 0
  have hinv : D.IsDefinableMap U (fun u : Fin 1 → ℝ ↦ ![(u 0)⁻¹]) :=
    ⟨hU, fun i ↦ by
      fin_cases i
      exact (IsDefinableFun.proj hU 0).inv fun _ hu ↦ ((inv_pos.2 hδ₀).trans hu).ne'⟩
  refine ⟨δ₀⁻¹, hf.comp_map hinv fun _ hu ↦ ?_⟩
  have hpos : (0 : ℝ) < _ := (inv_pos.2 hδ₀).trans hu
  exact ⟨inv_pos.2 hpos, (inv_lt_comm₀ hpos hδ₀).2 hu⟩

private lemma eventually_eq_zero_or_ne_zero_atTop_an {D : Real.OMinimalStructure} {f : ℝ → ℝ}
    (hf : D.IsEventuallyDefinableFun f) :
    (∀ᶠ u in atTop, f u = 0) ∨ (∀ᶠ u in atTop, f u ≠ 0) := by
  obtain ⟨a, ha⟩ := hf
  let M : ℝ := max a 0 + 1
  have hM : 0 < M := by positivity
  have haM : a < M := (le_max_left a 0).trans_lt (lt_add_one _)
  let U : Set (Fin 1 → ℝ) := {t | 0 < t 0 ∧ t 0 < M⁻¹}
  have hU : D.IsDefinable U :=
    (IsDefinable.const_lt_coord D 0 0).inter (IsDefinable.coord_lt_const D 0 M⁻¹)
  have hinv_map : D.IsDefinableMap U (fun t : Fin 1 → ℝ ↦ ![(t 0)⁻¹]) :=
    ⟨hU, fun i ↦ by fin_cases i; exact (IsDefinableFun.proj hU 0).inv fun _ h ↦ h.1.ne'⟩
  have hf_inv : D.IsDefinableFun U (fun t ↦ f (t 0)⁻¹) :=
    ha.comp_map hinv_map fun _ ht ↦ haM.trans ((lt_inv_comm₀ ht.1 hM).mp ht.2)
  have hZ : D.IsDefinable {t : Fin 1 → ℝ | t ∈ U ∧ f (t 0)⁻¹ = 0} :=
    IsDefinable.eq_fun hf_inv (IsDefinableFun.const hU 0)
  obtain ⟨δ, hδ, hdisj | hsub⟩ :=
    exists_Ioo_disjoint_or_subset_fupi hZ.isFiniteUnionOfPointsAndIntervals_fin_one
  · right
    refine (eventually_gt_atTop (max M δ⁻¹)).mono fun u hu h0 ↦ ?_
    have huM : M < u := (le_max_left _ _).trans_lt hu
    have huδ : δ⁻¹ < u := (le_max_right _ _).trans_lt hu
    have hu_pos : 0 < u := hM.trans huM
    have hmem : u⁻¹ ∈ Ioo 0 δ ∩ {t : ℝ | ![t] ∈ {t : Fin 1 → ℝ | t ∈ U ∧ f (t 0)⁻¹ = 0}} := by
      refine ⟨⟨inv_pos.2 hu_pos, (inv_lt_comm₀ hu_pos hδ).2 huδ⟩, ?_⟩
      simp only [mem_ofPred_eq, U, Matrix.cons_val_zero, inv_inv]
      exact ⟨⟨inv_pos.2 hu_pos, inv_strictAnti₀ hM huM⟩, h0⟩
    rw [hdisj] at hmem; exact hmem
  · left
    refine (eventually_gt_atTop δ⁻¹).mono fun u hu ↦ ?_
    have hu_pos : 0 < u := (inv_pos.2 hδ).trans hu
    have hmem := hsub ⟨inv_pos.2 hu_pos, (inv_lt_comm₀ hu_pos hδ).2 hu⟩
    simpa only [mem_ofPred_eq, Matrix.cons_val_zero, inv_inv] using hmem.2

private lemma tendsto_mul_deriv_zero_of_bounded_an
    {f : ℝ → ℝ} (hf : Real.restrictedAnalyticOMinimalStructure.IsEventuallyDefinableFun f)
    (hbdd : ∃ M : ℝ, ∀ᶠ u in atTop, |f u| ≤ M) :
    ∃ a > (0 : ℝ), (∀ u > a, DifferentiableAt ℝ f u) ∧
      Tendsto (fun u ↦ u * deriv f u) atTop (𝓝 0) := by
  rcases eventually_eq_zero_or_ne_zero_atTop_an hf with hzero | hne
  · obtain ⟨a₀, ha₀⟩ := eventually_atTop.1 hzero
    let a : ℝ := max a₀ 0 + 1
    have hda : ∀ u > a, HasDerivAt f 0 u := fun u hu ↦ by
      refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hu] with v hv
      exact ha₀ v (by rw [mem_Ioi] at hv; dsimp [a] at hv; linarith [le_max_left a₀ 0])
    refine ⟨a, by positivity, fun u hu ↦ (hda u hu).differentiableAt,
      tendsto_const_nhds.congr' ((eventually_gt_atTop a).mono fun u hu ↦ by
        dsimp only; rw [(hda u hu).deriv, mul_zero])⟩
  · obtain ⟨a, ha_pos, f', _, hf'_deriv, e, ⟨c, ⟨_, hc_ne, hpow, _, hlog⟩, _⟩, _⟩ :=
      exists_unique_power_asymptotics_of_isPolynomiallyBounded
        Real.isPolynomiallyBounded_restrictedAnalyticOMinimalStructure hf hne
    have he_le : e ≤ 0 := by
      by_contra! he_pos
      obtain ⟨M, hM⟩ := hbdd
      have hc_half : 0 < |c| / 2 := half_pos (abs_pos.2 hc_ne)
      have hev1 : ∀ᶠ u in atTop, |c| / 2 < |f u * u ^ (-e)| :=
        hpow.abs.eventually (Ioi_mem_nhds (half_lt_self (abs_pos.2 hc_ne)))
      have hev2 : ∀ᶠ u in atTop, (|M| + 1) / (|c| / 2) < u ^ e :=
        (tendsto_rpow_atTop he_pos).eventually (eventually_gt_atTop _)
      obtain ⟨u, hu_pos, h1, h2, h3⟩ :=
        ((eventually_gt_atTop (0 : ℝ)).and (hev1.and (hev2.and hM))).exists
      have hfu : |f u| = |f u * u ^ (-e)| * u ^ e := by
        rw [abs_mul, mul_assoc, abs_of_pos (Real.rpow_pos_of_pos hu_pos (-e)),
          ← Real.rpow_add hu_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      have hgt : |M| + 1 < |f u| := by
        rw [hfu]
        have hmul := mul_lt_mul'' h1 h2 hc_half.le (by positivity)
        rwa [mul_div_cancel₀ _ hc_half.ne'] at hmul
      linarith [le_abs_self M]
    have hlim_u : Tendsto (fun u ↦ u * f' u) atTop (𝓝 0) := by
      rcases eq_or_lt_of_le he_le with rfl | he_neg
      · have hmul := hlog.mul (by simpa using hpow : Tendsto f atTop (𝓝 c))
        rw [zero_mul] at hmul
        exact hmul.congr' (hne.mono fun u hu ↦ div_mul_cancel₀ _ hu)
      · have hrpow0 : Tendsto (fun u : ℝ ↦ u ^ e) atTop (𝓝 0) := by
          simpa [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.2 he_neg)
        have hf_lim : Tendsto f atTop (𝓝 0) := by
          have hprod := hpow.mul hrpow0
          rw [mul_zero] at hprod
          refine hprod.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ ?_)
          rw [mul_assoc, ← Real.rpow_add hu, neg_add_cancel, Real.rpow_zero, mul_one]
        have hmul := hlog.mul hf_lim
        rw [mul_zero] at hmul
        exact hmul.congr' (hne.mono fun u hu ↦ div_mul_cancel₀ _ hu)
    refine ⟨a, ha_pos, fun u hu ↦ (hf'_deriv u hu).differentiableAt,
      hlim_u.congr' ((eventually_gt_atTop a).mono fun u hu ↦ by
        dsimp only; rw [(hf'_deriv u hu).deriv])⟩

private lemma tendsto_mul_deriv_nhdsGT_zero_an {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {γ : ℝ → ℝ}
    (hγ_def : Real.restrictedAnalyticOMinimalStructure.IsDefinableFun
      {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < δ₀} (fun u ↦ γ (u 0)))
    (hbdd : ∃ M : ℝ, ∀ t ∈ Ioo 0 δ₀, |γ t| ≤ M) :
    ∃ δ₁ ∈ Ioo 0 δ₀, (∀ t ∈ Ioo 0 δ₁, DifferentiableAt ℝ γ t) ∧
      Tendsto (fun t ↦ t * deriv γ t) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨a, ha_pos, hdiff_f, hlim_f⟩ :=
    tendsto_mul_deriv_zero_of_bounded_an
      (isEventuallyDefinableFun_inv_an hδ₀ hγ_def)
      ⟨M, (eventually_gt_atTop δ₀⁻¹).mono fun u hu ↦
        hM u⁻¹ ⟨inv_pos.2 ((inv_pos.2 hδ₀).trans hu),
          (inv_lt_comm₀ ((inv_pos.2 hδ₀).trans hu) hδ₀).2 hu⟩⟩
  let δ₁ : ℝ := min (δ₀ / 2) (a⁻¹ / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hδ₀) (half_pos (inv_pos.2 ha_pos))
  have hδ₁_lt : δ₁ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀)
  have hδ₁_inv : δ₁ < a⁻¹ := (min_le_right _ _).trans_lt (half_lt_self (inv_pos.2 ha_pos))
  have hchain : ∀ t ∈ Ioo 0 δ₁,
      HasDerivAt γ (deriv (fun u ↦ γ u⁻¹) t⁻¹ * (-(t ^ 2)⁻¹)) t := fun t ht ↦ by
    have hta : a < t⁻¹ := (lt_inv_comm₀ ha_pos ht.1).2 (ht.2.trans hδ₁_inv)
    refine (((hdiff_f t⁻¹ hta).hasDerivAt).comp t
      (hasDerivAt_inv ht.1.ne')).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht.1] with r hr; simp [Function.comp_apply]
  refine ⟨δ₁, ⟨hδ₁_pos, hδ₁_lt⟩, fun t ht ↦ (hchain t ht).differentiableAt, ?_⟩
  have hneg :
      Tendsto (fun t : ℝ ↦ -(t⁻¹ * deriv (fun u ↦ γ u⁻¹) t⁻¹)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [neg_zero, Function.comp_def] using (hlim_f.comp tendsto_inv_nhdsGT_zero).neg
  refine hneg.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ₁_pos] with t ht
  rw [(hchain t ht).deriv]; field_simp [ht.1.ne']

private lemma isDefinableFun_fiber_sInf_an {m : ℕ} {δ₀ : ℝ}
    {A : Set (Fin (1 + m) → ℝ)} {G : (Fin m → ℝ) → ℝ}
    (hA : Real.restrictedAnalyticOMinimalStructure.IsDefinable A)
    (hG : Real.restrictedAnalyticOMinimalStructure.IsDefinableFun
      (Real.compactBox (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℝ))) G)
    (hG_nn : ∀ y ∈ Real.compactBox (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℝ)), 0 ≤ G y)
    (hA_box : ∀ w ∈ A, splitRight w ∈ Real.compactBox (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℝ)))
    (hsub : ∀ t ∈ Ioo 0 δ₀, ∃ y : Fin m → ℝ, Fin.append ![t] y ∈ A) :
    Real.restrictedAnalyticOMinimalStructure.IsDefinableFun
      {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < δ₀}
      (fun u ↦ sInf {r : ℝ | ∃ y : Fin m → ℝ, Fin.append ![u 0] y ∈ A ∧ r = G y}) := by
  classical
  let D := Real.restrictedAnalyticOMinimalStructure
  let Box := Real.compactBox (fun _ : Fin m ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℝ))
  have hBox : D.IsDefinable Box := by
    change D.IsDefinable (Real.compactBox _ _)
    rw [Real.compactBox_def]; exact isDefinable_pi_Icc D _ _
  let G0 : (Fin m → ℝ) → ℝ := fun y ↦ if y ∈ Box then G y else 0
  have hG0_def : D.IsDefinableFun univ G0 := by
    have h1 : D.IsDefinableFun Box G0 := hG.congr fun y hy ↦ (ite_eq_left hy).symm
    have h2 : D.IsDefinableFun Boxᶜ G0 :=
      (IsDefinableFun.const hBox.compl 0).congr fun y hy ↦
        (ite_eq_right (show y ∉ Box from hy)).symm
    rw [← union_compl_self Box]
    exact h1.glue h2 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  let U₀ : Set (Fin 1 → ℝ) := {u | 0 < u 0 ∧ u 0 < δ₀}
  have hU₀ : D.IsDefinable U₀ :=
    (IsDefinable.const_lt_coord D 0 0).inter (IsDefinable.coord_lt_const D 0 δ₀)
  let σA₁ : Fin (1 + m) → Fin (2 + m) :=
    Fin.addCases (fun _ ↦ Fin.castAdd m 0) (fun j ↦ Fin.natAdd 2 j)
  have hlb : D.IsDefinable {u : Fin 2 → ℝ | ∀ y : Fin m → ℝ,
      Fin.append ![u 0] y ∈ A → u 1 ≤ G0 y} := by
    have hcomp_G : D.IsDefinableFun univ (fun w : Fin (2 + m) → ℝ ↦ G0 (splitRight w)) :=
      hG0_def.comp_map ⟨IsDefinable.univ D _, fun i ↦
        IsDefinableFun.proj (IsDefinable.univ D _) (Fin.natAdd 2 i)⟩ (fun _ _ ↦ trivial)
    have hle_set : D.IsDefinable {w : Fin (2 + m) → ℝ |
        w (Fin.castAdd m 1) ≤ G0 (splitRight w)} :=
      (IsDefinable.le_fun (IsDefinableFun.proj (IsDefinable.univ D _) (Fin.castAdd m 1))
        hcomp_G).of_eq (by ext w; simp)
    refine (((hA.preimage_coord σA₁).compl).union hle_set).forall_append.of_eq (Set.ext fun u ↦ ?_)
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, Fin.append_left, splitRight_append]
    refine forall_congr' fun y ↦ ?_
    have hσeq : Fin.append u y ∘ σA₁ = Fin.append ![u 0] y := by
      ext k; refine Fin.addCases (fun i ↦ by fin_cases i; simp [σA₁, Fin.append_left])
        (fun j ↦ by simp [σA₁, Fin.append_right]) k
    rw [hσeq]; tauto
  let σA₂ : Fin (1 + m) → Fin (3 + m) :=
    Fin.addCases (fun _ ↦ Fin.castAdd m 0) (fun j ↦ Fin.natAdd 3 j)
  have hub : D.IsDefinable {u : Fin 2 → ℝ | ∀ ε > (0 : ℝ), ∃ y : Fin m → ℝ,
      Fin.append ![u 0] y ∈ A ∧ G0 y < u 1 + ε} := by
    have hcomp_G : D.IsDefinableFun univ (fun w : Fin (3 + m) → ℝ ↦ G0 (splitRight w)) :=
      hG0_def.comp_map ⟨IsDefinable.univ D _, fun i ↦
        IsDefinableFun.proj (IsDefinable.univ D _) (Fin.natAdd 3 i)⟩ (fun _ _ ↦ trivial)
    have hsum_fun : D.IsDefinableFun univ
        (fun w : Fin (3 + m) → ℝ ↦ w (Fin.castAdd m 1) + w (Fin.castAdd m (Fin.last 2))) :=
      (IsDefinableFun.proj (IsDefinable.univ D _) (Fin.castAdd m 1)).add
        (IsDefinableFun.proj (IsDefinable.univ D _) (Fin.castAdd m (Fin.last 2)))
    have hlt_set : D.IsDefinable {w : Fin (3 + m) → ℝ |
        G0 (splitRight w) < w (Fin.castAdd m 1) + w (Fin.castAdd m (Fin.last 2))} :=
      (IsDefinable.lt_fun hcomp_G hsum_fun).of_eq (by ext w; simp)
    have hex_y := ((hA.preimage_coord σA₂).inter hlt_set).exists_append
    refine ((IsDefinable.const_lt_coord D 0 (Fin.last 2)).compl.union hex_y).forall_snoc.of_eq
      (Set.ext fun u ↦ ?_)
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff, Fin.snoc_last]
    refine forall_congr' fun ε ↦ ?_
    have hiff : (∃ y : Fin m → ℝ, Fin.append (Fin.snoc u ε) y ∘ σA₂ ∈ A ∧
        G0 (splitRight (Fin.append (Fin.snoc u ε) y)) <
          Fin.append (Fin.snoc u ε) y (Fin.castAdd m 1) +
          Fin.append (Fin.snoc u ε) y (Fin.castAdd m (Fin.last 2))) ↔
      (∃ y : Fin m → ℝ, Fin.append ![u 0] y ∈ A ∧ G0 y < u 1 + ε) := by
      refine exists_congr fun y ↦ ?_
      have hσeq : Fin.append (Fin.snoc u ε) y ∘ σA₂ = Fin.append ![u 0] y := by
        ext k; refine Fin.addCases (fun i ↦ by
          fin_cases i; change Fin.append (Fin.snoc u ε) y (Fin.castAdd m 0) = u 0
          rw [Fin.append_left]; exact Fin.snoc_castSucc (α := fun _ ↦ ℝ) ε u 0)
          (fun j ↦ by simp [σA₂, Fin.append_right]) k
      have h1 : Fin.append (Fin.snoc u ε) y (Fin.castAdd m 1) = u 1 := by
        rw [Fin.append_left]; exact Fin.snoc_castSucc (α := fun _ ↦ ℝ) ε u 1
      have h2 : Fin.append (Fin.snoc u ε) y (Fin.castAdd m (Fin.last 2)) = ε := by
        rw [Fin.append_left]; exact Fin.snoc_last (α := fun _ ↦ ℝ) ε u
      rw [hσeq, h1, h2, splitRight_append]
    rw [hiff]; tauto
  refine ((hU₀.preimage_coord Fin.castSucc).inter (hlb.inter hub)).of_eq (Set.ext fun u ↦ ?_)
  have hG0_eq : ∀ y : Fin m → ℝ, Fin.append ![u 0] y ∈ A → G0 y = G y := fun y hy ↦ by
    have hyB : y ∈ Box := by
      have h1 := hA_box _ hy
      rwa [splitRight_append] at h1
    exact ite_eq_left hyB
  change (Fin.init u ∈ U₀ ∧
      (∀ y : Fin m → ℝ, Fin.append ![u 0] y ∈ A → u 1 ≤ G0 y) ∧
      (∀ ε > (0 : ℝ), ∃ y : Fin m → ℝ, Fin.append ![u 0] y ∈ A ∧ G0 y < u 1 + ε)) ↔
    (Fin.init u ∈ U₀ ∧ u 1 = sInf {r : ℝ | ∃ y : Fin m → ℝ,
      Fin.append ![u 0] y ∈ A ∧ r = G y})
  refine and_congr_right fun hu0 ↦ ?_
  have hne : ({r : ℝ | ∃ y : Fin m → ℝ, Fin.append ![u 0] y ∈ A ∧ r = G y}).Nonempty := by
    obtain ⟨y, hy⟩ := hsub (u 0) hu0; exact ⟨G y, y, hy, rfl⟩
  have hbdd : BddBelow {r : ℝ | ∃ y : Fin m → ℝ, Fin.append ![u 0] y ∈ A ∧ r = G y} :=
    ⟨0, by
      rintro _ ⟨y, hy, rfl⟩
      have h1 := hA_box _ hy; rw [splitRight_append] at h1
      exact hG_nn y h1⟩
  constructor
  · rintro ⟨h1, h2⟩
    refine le_antisymm (le_csInf hne (by rintro _ ⟨y, hy, rfl⟩; rw [← hG0_eq y hy]; exact h1 y hy))
      (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨y, hy, hlt⟩ := h2 ε hε
    rw [hG0_eq y hy] at hlt
    exact (csInf_le hbdd ⟨y, hy, rfl⟩).trans hlt.le
  · intro heq; rw [heq]
    refine ⟨fun y hy ↦ by rw [hG0_eq y hy]; exact csInf_le hbdd ⟨y, hy, rfl⟩, fun ε hε ↦ ?_⟩
    obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hε)
    exact ⟨y, hy, by rwa [hG0_eq y hy]⟩

private lemma exists_pos_level_lojasiewicz_box {m : ℕ} {f : (Fin m → ℝ) → ℝ}
    (hf : AnalyticAt ℝ f 0) (hf0 : f 0 = 0) :
    ∃ r > (0 : ℝ), ∃ C > (0 : ℝ), ∃ θ ∈ Ico (1 / 2 : ℝ) 1,
      ∀ y : Fin m → ℝ, ‖y‖ < r → 0 < f y →
        (f y) ^ θ ≤ C * Real.sqrt (∑ i : Fin m, (fderiv ℝ f y (Pi.single i 1)) ^ 2) := by
  let D := Real.restrictedAnalyticOMinimalStructure
  obtain ⟨R₀, hR₀, h_an_ball⟩ := Metric.eventually_nhds_iff_ball.mp hf.eventually_analyticAt
  let ρ : ℝ := R₀ / 2
  have hρ : 0 < ρ := half_pos hR₀
  let F : (Fin m → ℝ) → ℝ := fun z ↦ f (ρ • z)
  let U : Set (Fin m → ℝ) := Metric.ball 0 (3 / 2)
  have hU_open : IsOpen U := Metric.isOpen_ball
  let Box := Real.compactBox (fun _ : Fin m ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℝ))
  have hBox_sub : Box ⊆ U := fun z hz ↦ by
    rw [mem_ball_zero_iff, pi_norm_lt_iff (by norm_num : (0 : ℝ) < 3 / 2)]
    intro i
    have hzi := (Real.mem_compactBox_iff.mp hz) i
    rw [Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [hzi.1], by linarith [hzi.2]⟩
  have hF_an : AnalyticOnNhd ℝ F U := fun z hz ↦ by
    have hlin : AnalyticAt ℝ (fun w : Fin m → ℝ ↦ ρ • w) z :=
      (ρ • ContinuousLinearMap.id ℝ (Fin m → ℝ)).analyticAt z
    have hmem : ρ • z ∈ Metric.ball (0 : Fin m → ℝ) R₀ := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hρ.le]
      have hz' : ‖z‖ < 3 / 2 := mem_ball_zero_iff.mp hz
      change R₀ / 2 * ‖z‖ < R₀
      nlinarith
    exact (h_an_ball (ρ • z) hmem).comp hlin
  have hF_def : D.IsDefinableFun Box F :=
    Real.isDefinableFun_compactBox_restrictedAnalytic_of_analyticOnNhd
      (fun _ ↦ by norm_num) hU_open hBox_sub hF_an
  let Gsq : (Fin m → ℝ) → ℝ := fun z ↦ ∑ i : Fin m, (fderiv ℝ F z (Pi.single i 1)) ^ 2
  have hGsq_an : AnalyticOnNhd ℝ Gsq U := fun z hz ↦ by
    refine Finset.analyticAt_fun_sum _ fun i _ ↦ ?_
    have hfd : AnalyticAt ℝ (fderiv ℝ F) z := hF_an.fderiv_of_isOpen hU_open z hz
    have hev : AnalyticAt ℝ (fun L : (Fin m → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i 1)) (fderiv ℝ F z) :=
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).analyticAt (fderiv ℝ F z)
    exact (hev.comp hfd).pow 2
  have hGsq_def : D.IsDefinableFun Box Gsq :=
    Real.isDefinableFun_compactBox_restrictedAnalytic_of_analyticOnNhd
      (fun _ ↦ by norm_num) hU_open hBox_sub hGsq_an
  let G : (Fin m → ℝ) → ℝ := fun z ↦ Real.sqrt (Gsq z)
  have hG_def : D.IsDefinableFun Box G :=
    hGsq_def.sqrt fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hG_nn : ∀ z ∈ Box, 0 ≤ G z := fun z _ ↦ Real.sqrt_nonneg _
  have hBox_def : D.IsDefinable Box := by
    change D.IsDefinable (Real.compactBox _ _)
    rw [Real.compactBox_def]; exact isDefinable_pi_Icc D _ _
  let A : Set (Fin (1 + m) → ℝ) :=
    {w | 0 < w 0 ∧ splitRight w ∈ Box ∧ F (splitRight w) = w 0}
  have hA_def : D.IsDefinable A := by
    have h1 : D.IsDefinable {w : Fin (1 + m) → ℝ | 0 < w 0} := IsDefinable.const_lt_coord D 0 0
    have h2 : D.IsDefinable {w : Fin (1 + m) → ℝ | splitRight w ∈ Box} :=
      hBox_def.preimage_splitRight (p := 1)
    have hF_lift : D.IsDefinableFun {w : Fin (1 + m) → ℝ | splitRight w ∈ Box}
        (fun w ↦ F (splitRight w)) :=
      hF_def.comp_map ⟨h2, fun i ↦ IsDefinableFun.proj h2 (Fin.natAdd 1 i)⟩ (fun _ hw ↦ hw)
    have h3 : D.IsDefinable {w : Fin (1 + m) → ℝ | splitRight w ∈ Box ∧ F (splitRight w) = w 0} :=
      IsDefinable.eq_fun hF_lift (IsDefinableFun.proj h2 0)
    exact (h1.inter h3).of_eq (by ext w; simp [A])
  let Tset : Set (Fin 1 → ℝ) := {u | ∃ z : Fin m → ℝ, Fin.append u z ∈ A}
  obtain ⟨δ₀, hδ₀, hdisj | hsub⟩ :=
    exists_Ioo_disjoint_or_subset_fupi
      hA_def.exists_append.isFiniteUnionOfPointsAndIntervals_fin_one
  · have hF0 : F 0 = 0 := by simp [F, hf0]
    have hF_cont : ContinuousAt F 0 := (hF_an 0 (mem_ball_self (by norm_num))).continuousAt
    obtain ⟨r₁, hr₁, hr₁_lt⟩ := Metric.eventually_nhds_iff_ball.mp
      (hF_cont.eventually (Iio_mem_nhds (by rw [hF0]; exact hδ₀)))
    let r : ℝ := ρ * min r₁ 1
    have hr_pos : 0 < r := mul_pos hρ (lt_min hr₁ one_pos)
    refine ⟨r, hr_pos, 1, one_pos, 1 / 2, ⟨le_rfl, by norm_num⟩, fun y hy hfy_pos ↦ ?_⟩
    exfalso
    let z : Fin m → ℝ := ρ⁻¹ • y
    have hzy : ρ • z = y := smul_inv_smul₀ hρ.ne' y
    have hz_norm : ‖z‖ < min r₁ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hρ).le, inv_mul_lt_iff₀ hρ]
      exact hy
    have hz_box : z ∈ Box := by
      rw [Real.mem_compactBox_iff]
      intro i
      have hi : |z i| ≤ 1 := (norm_le_pi_norm z i).trans (hz_norm.le.trans (min_le_right _ _))
      exact abs_le.mp hi
    have hFz_lt : F z < δ₀ := hr₁_lt z (mem_ball_zero_iff.mpr (hz_norm.trans_le (min_le_left _ _)))
    have hFz_pos : 0 < F z := by simpa [F, hzy] using hfy_pos
    have hmemT : F z ∈ Ioo 0 δ₀ ∩ {t : ℝ | ![t] ∈ Tset} := by
      refine ⟨⟨hFz_pos, hFz_lt⟩, z, ?_⟩
      change 0 < (Fin.append ![F z] z) 0 ∧ splitRight (Fin.append ![F z] z) ∈ Box ∧
        F (splitRight (Fin.append ![F z] z)) = (Fin.append ![F z] z) 0
      rw [splitRight_append]
      exact ⟨hFz_pos, hz_box, rfl⟩
    rw [hdisj] at hmemT; exact hmemT
  · let g : ℝ → ℝ := fun t ↦ sInf {r : ℝ | ∃ z : Fin m → ℝ, Fin.append ![t] z ∈ A ∧ r = G z}
    have hgt_ne : ∀ t ∈ Ioo 0 δ₀,
        ({r : ℝ | ∃ z : Fin m → ℝ, Fin.append ![t] z ∈ A ∧ r = G z}).Nonempty := fun t ht ↦ by
      obtain ⟨z, hz⟩ := hsub ht; exact ⟨G z, z, hz, rfl⟩
    have hgt_bdd : ∀ t : ℝ, BddBelow {r : ℝ | ∃ z : Fin m → ℝ, Fin.append ![t] z ∈ A ∧ r = G z} :=
      fun _ ↦ ⟨0, by
        rintro _ ⟨z, hz, rfl⟩
        have h1 := hz.2.1; rw [splitRight_append] at h1
        exact hG_nn z h1⟩
    have hg_nn : ∀ t ∈ Ioo 0 δ₀, 0 ≤ g t := fun t ht ↦
      le_csInf (hgt_ne t ht) (by
        rintro _ ⟨z, hz, rfl⟩
        have h1 := hz.2.1; rw [splitRight_append] at h1
        exact hG_nn z h1)
    have hg_le : ∀ (t : ℝ) (z : Fin m → ℝ), Fin.append ![t] z ∈ A → g t ≤ G z :=
      fun t z hz ↦ csInf_le (hgt_bdd t) ⟨z, hz, rfl⟩
    have hg_def : D.IsDefinableFun {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < δ₀} (fun u ↦ g (u 0)) :=
      isDefinableFun_fiber_sInf_an hA_def hG_def hG_nn (fun _ hw ↦ hw.2.1) hsub
    have hSkolem : ∃ s : (Fin 1 → ℝ) → (Fin m → ℝ),
        D.IsDefinableMap univ s ∧
        ∀ t ∈ Ioo 0 δ₀, Fin.append ![t] (s ![t]) ∈ A ∧ G (s ![t]) ≤ 2 * g t + t := by
      let W : Set (Fin (1 + m) → ℝ) := {w | 0 < w 0 ∧ w 0 < δ₀ ∧ splitRight w ∈ Box}
      have hW : D.IsDefinable W :=
        (((IsDefinable.const_lt_coord D 0 0).inter (IsDefinable.coord_lt_const D 0 δ₀)).inter
          (hBox_def.preimage_splitRight (p := 1))).of_eq (by ext w; simp [W]; tauto)
      have hG_W : D.IsDefinableFun W (fun w ↦ G (splitRight w)) :=
        hG_def.comp_map ⟨hW, fun i ↦ IsDefinableFun.proj hW (Fin.natAdd 1 i)⟩ (fun _ hw ↦ hw.2.2)
      have hg_W : D.IsDefinableFun W (fun w ↦ g (w 0)) :=
        hg_def.comp_map (f := fun w : Fin (1 + m) → ℝ ↦ ![w 0])
          ⟨hW, fun i ↦ by fin_cases i; exact IsDefinableFun.proj hW 0⟩
          (fun _ hw ↦ ⟨hw.1, hw.2.1⟩)
      have hrhs_W : D.IsDefinableFun W (fun w ↦ 2 * g (w 0) + w 0) :=
        ((IsDefinableFun.const hW 2).mul hg_W).add (IsDefinableFun.proj hW 0)
      have hB : D.IsDefinable {w : Fin (1 + m) → ℝ | w 0 ∈ Ioo 0 δ₀ ∧ w ∈ A ∧
          G (splitRight w) ≤ 2 * g (w 0) + w 0} :=
        (hA_def.inter (IsDefinable.le_fun hG_W hrhs_W)).of_eq (by
          ext w; simp only [W, A, mem_inter_iff, mem_ofPred_eq, mem_Ioo]; tauto)
      obtain ⟨s, hs_map, hs_sel⟩ := exists_definableMap_skolem (p := 1) (m := m) hB
      refine ⟨s, hs_map, fun t ht ↦ ?_⟩
      obtain ⟨_, ⟨z, hzA, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hgt_ne t ht)
        (lt_add_of_pos_right (g t) ht.1)
      have h0 (y : Fin m → ℝ) : Fin.append ![t] y 0 = t := rfl
      have hsel := hs_sel ![t] ⟨z, ht, hzA, by
        rw [h0 z, splitRight_append]; linarith [hg_nn t ht]⟩
      exact ⟨hsel.2.1, by have h2 := hsel.2.2; rw [h0, splitRight_append] at h2; exact h2⟩
    obtain ⟨s, hs_map, hs_sel⟩ := hSkolem
    let γ : ℝ → Fin m → ℝ := fun t ↦ s ![t]
    let U₀ : Set (Fin 1 → ℝ) := {u | 0 < u 0 ∧ u 0 < δ₀}
    have hU₀ : D.IsDefinable U₀ :=
      (IsDefinable.const_lt_coord D 0 0).inter (IsDefinable.coord_lt_const D 0 δ₀)
    have hγ_coord : ∀ i : Fin m, ∃ δi ∈ Ioo 0 δ₀,
        (∀ t ∈ Ioo 0 δi, DifferentiableAt ℝ (fun r ↦ γ r i) t) ∧
        Tendsto (fun t ↦ t * deriv (fun r ↦ γ r i) t) (𝓝[>] 0) (𝓝 0) := fun i ↦ by
      have hdef_i : D.IsDefinableFun U₀ (fun u ↦ γ (u 0) i) :=
        ((hs_map.2 i).mono hU₀ (subset_univ _)).congr fun u _ ↦ by
          have hu : ![u 0] = u := by ext j; fin_cases j; rfl
          dsimp only [γ]; rw [hu]
      refine tendsto_mul_deriv_nhdsGT_zero_an hδ₀ hdef_i ⟨1, fun t ht ↦ ?_⟩
      have hbox_t : γ t ∈ Box := by
        have h1 := (hs_sel t ht).1.2.1
        rwa [splitRight_append] at h1
      exact abs_le.2 ((Real.mem_compactBox_iff.mp hbox_t) i)
    choose δc hδc_mem hδc_diff hδc_lim using hγ_coord
    let δ₂ : ℝ := if h : (Finset.univ : Finset (Fin m)).Nonempty
      then Finset.univ.inf' h δc else δ₀ / 2
    have hδ₂_pos : 0 < δ₂ := by
      dsimp [δ₂]; split_ifs with h
      · exact (Finset.lt_inf'_iff h).2 fun i _ ↦ (hδc_mem i).1
      · exact half_pos hδ₀
    have hδ₂_le : ∀ i : Fin m, δ₂ ≤ δc i := fun i ↦ by
      have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i, Finset.mem_univ i⟩
      simp only [δ₂, hne, ↓reduceDIte]; exact Finset.inf'_le δc (Finset.mem_univ i)
    have hδ₂_lt : δ₂ < δ₀ := by
      dsimp [δ₂]; split_ifs with h
      · obtain ⟨i, hi⟩ := h; exact (Finset.inf'_le δc hi).trans_lt (hδc_mem i).2
      · exact half_lt_self hδ₀
    have hcurve_ineq : ∀ t ∈ Ioo 0 δ₂,
        1 ≤ (2 * g t + t) * Real.sqrt (∑ i : Fin m, (deriv (fun r ↦ γ r i) t) ^ 2) :=
      fun t ht ↦ by
        have ht₀ : t ∈ Ioo 0 δ₀ := ⟨ht.1, ht.2.trans hδ₂_lt⟩
        have hγ_deriv : HasDerivAt γ (fun i ↦ deriv (fun r ↦ γ r i) t) t :=
          hasDerivAt_pi.2 fun i ↦ (hδc_diff i t ⟨ht.1, ht.2.trans_le (hδ₂_le i)⟩).hasDerivAt
        have hbox_t : γ t ∈ Box := by
          have h1 := (hs_sel t ht₀).1.2.1
          rwa [splitRight_append] at h1
        have hγ_memU : γ t ∈ U := hBox_sub hbox_t
        have hF_diff : HasFDerivAt F (fderiv ℝ F (γ t)) (γ t) :=
          (hF_an (γ t) hγ_memU).differentiableAt.hasFDerivAt
        have hcomp_deriv : HasDerivAt (F ∘ γ) (fderiv ℝ F (γ t) (deriv γ t)) t := by
          rw [hγ_deriv.deriv]
          exact hF_diff.comp_hasDerivAt t hγ_deriv
        have hFγ_eq : (F ∘ γ) =ᶠ[𝓝 t] id := by
          filter_upwards [isOpen_Ioo.mem_nhds ht₀] with r hr
          have h2 := (hs_sel r hr).1.2.2
          rw [splitRight_append] at h2
          exact h2
        have h1_eq : fderiv ℝ F (γ t) (deriv γ t) = 1 :=
          (hcomp_deriv.congr_of_eventuallyEq hFγ_eq.symm).unique (hasDerivAt_id' t)
        have hL_sum : fderiv ℝ F (γ t) (deriv γ t) =
            ∑ i : Fin m, deriv (fun r ↦ γ r i) t * fderiv ℝ F (γ t) (Pi.single i 1) := by
          have hv : deriv γ t = ∑ i : Fin m, (deriv (fun r ↦ γ r i) t) • Pi.single i (1 : ℝ) := by
            rw [hγ_deriv.deriv]
            ext j; simp [Pi.single_apply]
          conv_lhs => rw [hv]
          simp [map_sum, map_smul, smul_eq_mul]
        have hcs_sq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun i : Fin m ↦ fderiv ℝ F (γ t) (Pi.single i 1))
          (fun i : Fin m ↦ deriv (fun r ↦ γ r i) t)
        have h1_le_prod : 1 ≤ G (γ t) * Real.sqrt (∑ i : Fin m, (deriv (fun r ↦ γ r i) t) ^ 2) := by
          have hsq1 : (1 : ℝ) ≤ Gsq (γ t) * ∑ i : Fin m, (deriv (fun r ↦ γ r i) t) ^ 2 := by
            calc (1 : ℝ) = (fderiv ℝ F (γ t) (deriv γ t)) ^ 2 := by rw [h1_eq, one_pow]
              _ = (∑ i : Fin m, fderiv ℝ F (γ t) (Pi.single i 1) *
                    deriv (fun r ↦ γ r i) t) ^ 2 := by
                    rw [hL_sum]
                    congr 1; refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
              _ ≤ Gsq (γ t) * ∑ i : Fin m, (deriv (fun r ↦ γ r i) t) ^ 2 := hcs_sq
          have hsqrt := Real.sqrt_le_sqrt hsq1
          rwa [Real.sqrt_one, Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsqrt
        exact h1_le_prod.trans (mul_le_mul_of_nonneg_right (hs_sel t ht₀).2 (Real.sqrt_nonneg _))
    have ht_deriv_lim : Tendsto
        (fun t ↦ t * Real.sqrt (∑ i : Fin m, (deriv (fun r ↦ γ r i) t) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      have hsum_lim : Tendsto
          (fun t ↦ ∑ i : Fin m, (t * deriv (fun r ↦ γ r i) t) ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have h := tendsto_finset_sum_nhds Finset.univ fun i _ ↦ by
          simpa using (hδc_lim i).pow 2
        rwa [Finset.sum_const_zero] at h
      have hsqrt_lim := (Real.continuous_sqrt.tendsto 0).comp hsum_lim
      rw [Real.sqrt_zero] at hsqrt_lim
      refine hsqrt_lim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      dsimp only [Function.comp_apply]
      have hfac : ∑ i : Fin m, (t * deriv (fun r ↦ γ r i) t) ^ 2 =
          t ^ 2 * ∑ i : Fin m, (deriv (fun r ↦ γ r i) t) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hfac, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
    have hG_ev : D.IsEventuallyDefinableFun (fun u ↦ g u⁻¹) :=
      isEventuallyDefinableFun_inv_an hδ₀ hg_def
    rcases eventually_eq_zero_or_ne_zero_atTop_an hG_ev with hG0 | hGne
    · exfalso
      have hg0_nhds : ∀ᶠ t in 𝓝[>] 0, g t = 0 :=
        (tendsto_inv_nhdsGT_zero.eventually hG0).mono fun t ht ↦ by simpa using ht
      have hge1 : ∀ᶠ t in 𝓝[>] 0,
          (1 : ℝ) ≤ t * Real.sqrt (∑ i : Fin m, (deriv (fun r ↦ γ r i) t) ^ 2) := by
        filter_upwards [Ioo_mem_nhdsGT hδ₂_pos, hg0_nhds] with t ht hgt0
        have := hcurve_ineq t ht; rwa [hgt0, mul_zero, zero_add] at this
      have h10 : (1 : ℝ) ≤ 0 := ge_of_tendsto ht_deriv_lim hge1
      norm_num at h10
    · obtain ⟨_, _, _, _, _, e, ⟨c, ⟨_, hc_ne, hpow, _, _⟩, _⟩, _⟩ :=
        exists_unique_power_asymptotics_of_isPolynomiallyBounded
          Real.isPolynomiallyBounded_restrictedAnalyticOMinimalStructure hG_ev hGne
      have hg_lim : Tendsto (fun t : ℝ ↦ g t * t ^ e) (𝓝[>] 0) (𝓝 c) := by
        refine (hpow.comp tendsto_inv_nhdsGT_zero).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        dsimp only [Function.comp_apply]
        rw [inv_inv, Real.inv_rpow ht.le, Real.rpow_neg ht.le, inv_inv]
      have hc_pos : 0 < c := lt_of_le_of_ne (ge_of_tendsto hg_lim <| by
        filter_upwards [Ioo_mem_nhdsGT hδ₀] with t ht
        exact mul_nonneg (hg_nn t ht) (Real.rpow_pos_of_pos ht.1 e).le) (Ne.symm hc_ne)
      let θ : ℝ := -e
      have hθ_lt : θ < 1 := by
        by_contra! hθ_ge
        have hgt_bdd : ∀ᶠ t in 𝓝[>] 0, g t ≤ (c + 1) * t := by
          filter_upwards [hg_lim.eventually (Iio_mem_nhds (lt_add_one c)),
            Ioo_mem_nhdsGT (lt_min hδ₀ one_pos)] with t hlt ht
          have hexp : t ^ (θ - 1) ≤ 1 :=
            Real.rpow_le_one ht.1.le (ht.2.trans_le (min_le_right _ _)).le (sub_nonneg.2 hθ_ge)
          have hdiv : g t / t ≤ c + 1 := by
            rw [show g t / t = (g t * t ^ e) * t ^ (θ - 1) by
              rw [mul_assoc, ← Real.rpow_add ht.1,
                show e + (θ - 1) = -1 by dsimp [θ]; ring, Real.rpow_neg_one, div_eq_mul_inv]]
            calc (g t * t ^ e) * t ^ (θ - 1)
                ≤ (g t * t ^ e) * 1 := mul_le_mul_of_nonneg_left hexp
                  (mul_nonneg (hg_nn t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩)
                    (Real.rpow_pos_of_pos ht.1 e).le)
              _ ≤ c + 1 := by linarith
          rwa [div_le_iff₀ ht.1] at hdiv
        have hge1 : ∀ᶠ t in 𝓝[>] 0, (1 : ℝ) ≤ (2 * (c + 1) + 1) *
            (t * Real.sqrt (∑ i : Fin m, (deriv (fun r ↦ γ r i) t) ^ 2)) := by
          filter_upwards [Ioo_mem_nhdsGT hδ₂_pos, hgt_bdd] with t ht hgt
          calc (1 : ℝ) ≤ (2 * g t + t) *
                Real.sqrt (∑ i : Fin m, (deriv (fun r ↦ γ r i) t) ^ 2) := hcurve_ineq t ht
            _ ≤ ((2 * (c + 1) + 1) * t) *
                Real.sqrt (∑ i : Fin m, (deriv (fun r ↦ γ r i) t) ^ 2) :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
            _ = (2 * (c + 1) + 1) *
                (t * Real.sqrt (∑ i : Fin m, (deriv (fun r ↦ γ r i) t) ^ 2)) := by ring
        have h10 : (1 : ℝ) ≤ 0 := ge_of_tendsto
          (by simpa using ht_deriv_lim.const_mul (2 * (c + 1) + 1)) hge1
        norm_num at h10
      let θ₀ : ℝ := max θ (1 / 2)
      have hθ₀_mem : θ₀ ∈ Ico (1 / 2 : ℝ) 1 := ⟨le_max_right _ _, max_lt hθ_lt (by norm_num)⟩
      obtain ⟨η₁, hη₁_pos, hη₁_bound⟩ := Metric.mem_nhdsWithin_iff.1
        ((hg_lim.eventually (Ioi_mem_nhds (half_lt_self hc_pos))).and
          (Ioo_mem_nhdsGT (lt_min hδ₀ one_pos)))
      have hlb_all : ∀ t ∈ Ioo 0 η₁, (c / 2) * t ^ θ₀ ≤ g t := fun t ht ↦ by
        have hspec := hη₁_bound
          ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht.1] using ht.2, ht.1⟩
        have hrpow_le : t ^ θ₀ ≤ t ^ θ :=
          Real.rpow_le_rpow_of_exponent_ge ht.1 (hspec.2.2.trans_le (min_le_right _ _)).le
            (le_max_left θ (1 / 2))
        have hmul := mul_le_mul_of_nonneg_right hspec.1.le (Real.rpow_pos_of_pos ht.1 θ).le
        rw [mul_assoc, ← Real.rpow_add ht.1, show e + θ = 0 by dsimp [θ]; ring,
          Real.rpow_zero, mul_one] at hmul
        exact (mul_le_mul_of_nonneg_left hrpow_le (half_pos hc_pos).le).trans hmul
      have hF0 : F 0 = 0 := by simp [F, hf0]
      have hF_cont : ContinuousAt F 0 := (hF_an 0 (mem_ball_self (by norm_num))).continuousAt
      obtain ⟨r₁, hr₁, hr₁_lt⟩ := Metric.eventually_nhds_iff_ball.mp
        (hF_cont.eventually (Iio_mem_nhds (by rw [hF0]; exact hη₁_pos)))
      let r : ℝ := ρ * min r₁ 1
      have hr_pos : 0 < r := mul_pos hρ (lt_min hr₁ one_pos)
      refine ⟨r, hr_pos, 2 * ρ / c, div_pos (mul_pos two_pos hρ) hc_pos, θ₀, hθ₀_mem,
        fun y hy hfy_pos ↦ ?_⟩
      let z : Fin m → ℝ := ρ⁻¹ • y
      have hzy : ρ • z = y := smul_inv_smul₀ hρ.ne' y
      have hz_norm : ‖z‖ < min r₁ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hρ).le, inv_mul_lt_iff₀ hρ]
        exact hy
      have hz_box : z ∈ Box := by
        rw [Real.mem_compactBox_iff]
        intro i
        have hi : |z i| ≤ 1 := (norm_le_pi_norm z i).trans (hz_norm.le.trans (min_le_right _ _))
        exact abs_le.mp hi
      have hFz_eq : F z = f y := by simp [F, hzy]
      have hFz_lt : F z < η₁ :=
        hr₁_lt z (mem_ball_zero_iff.mpr (hz_norm.trans_le (min_le_left _ _)))
      have hFz_Ioo : F z ∈ Ioo 0 η₁ := ⟨hFz_eq ▸ hfy_pos, hFz_lt⟩
      have hmemA : Fin.append ![F z] z ∈ A := by
        change 0 < (Fin.append ![F z] z) 0 ∧ splitRight (Fin.append ![F z] z) ∈ Box ∧
          F (splitRight (Fin.append ![F z] z)) = (Fin.append ![F z] z) 0
        rw [splitRight_append]
        exact ⟨hFz_Ioo.1, hz_box, rfl⟩
      have hG_lb : (c / 2) * (f y) ^ θ₀ ≤ G z := by
        have h12 : (c / 2) * (F z) ^ θ₀ ≤ G z :=
          (hlb_all (F z) hFz_Ioo).trans (hg_le (F z) z hmemA)
        rwa [hFz_eq] at h12
      have hy_ball : y ∈ Metric.ball (0 : Fin m → ℝ) R₀ := by
        have hy_lt : ‖y‖ < ρ := hy.trans_le (mul_le_of_le_one_right hρ.le (min_le_right _ _))
        exact mem_ball_zero_iff.mpr (hy_lt.trans (half_lt_self hR₀))
      have hfd_F : ∀ i : Fin m, fderiv ℝ F z (Pi.single i 1) =
          ρ * fderiv ℝ f y (Pi.single i 1) := fun i ↦ by
        have h1 : HasFDerivAt (fun w : Fin m → ℝ ↦ ρ • w)
            (ρ • ContinuousLinearMap.id ℝ (Fin m → ℝ)) z :=
          (ρ • ContinuousLinearMap.id ℝ (Fin m → ℝ)).hasFDerivAt
        have h2 : HasFDerivAt f (fderiv ℝ f y) (ρ • z) :=
          hzy ▸ (h_an_ball y hy_ball).differentiableAt.hasFDerivAt
        have hcomp : HasFDerivAt F
            ((fderiv ℝ f y).comp (ρ • ContinuousLinearMap.id ℝ (Fin m → ℝ))) z := h2.comp z h1
        rw [hcomp.fderiv]
        simp [smul_eq_mul]
      have hGz_eq : G z = ρ * Real.sqrt (∑ i : Fin m, (fderiv ℝ f y (Pi.single i 1)) ^ 2) := by
        dsimp only [G, Gsq]
        have hsum : ∑ i : Fin m, (fderiv ℝ F z (Pi.single i 1)) ^ 2 =
            ρ ^ 2 * ∑ i : Fin m, (fderiv ℝ f y (Pi.single i 1)) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by rw [hfd_F i]; ring
        rw [hsum, Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ.le]
      rw [hGz_eq] at hG_lb
      have hmul := mul_le_mul_of_nonneg_left hG_lb (div_pos two_pos hc_pos).le
      calc (f y) ^ θ₀
          = (2 / c) * ((c / 2) * (f y) ^ θ₀) := by field_simp [hc_pos.ne']
        _ ≤ (2 / c) * (ρ * Real.sqrt (∑ i : Fin m, (fderiv ℝ f y (Pi.single i 1)) ^ 2)) := hmul
        _ = (2 * ρ / c) * Real.sqrt (∑ i : Fin m, (fderiv ℝ f y (Pi.single i 1)) ^ 2) := by ring

end AnalyticLojasiewiczGradient

namespace AnalyticAt

/-- **Multivariate Real-Analytic Łojasiewicz Gradient Inequality**: for any real-analytic function
`V : E → ℝ` at `x₀` on a finite-dimensional real inner product space `E`, there exist a radius
`r > 0`, a constant `C > 0`, and an exponent `θ ∈ Set.Ico (1 / 2) 1` such that
`|V x - V x₀| ^ θ ≤ C * ‖gradient V x‖` for every `x ∈ Metric.ball x₀ r`. -/
theorem exists_lojasiewicz_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {V : E → ℝ} {x₀ : E}
    (hV : AnalyticAt ℝ V x₀) :
    ∃ r > (0 : ℝ), ∃ C > (0 : ℝ), ∃ θ ∈ Ico (1 / 2 : ℝ) 1,
      ∀ x ∈ Metric.ball x₀ r, |V x - V x₀| ^ θ ≤ C * ‖∇ V x‖ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let m := Module.finrank ℝ E
  let b : OrthonormalBasis (Fin m) ℝ E := stdOrthonormalBasis ℝ E
  let eL : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] E := b.repr.symm
  let toEuc : (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toContinuousLinearMap
  let φ : (Fin m → ℝ) →L[ℝ] E := eL.toLinearIsometry.toContinuousLinearMap.comp toEuc
  let fpos : (Fin m → ℝ) → ℝ := fun y ↦ V (x₀ + φ y) - V x₀
  let fneg : (Fin m → ℝ) → ℝ := fun y ↦ -(V (x₀ + φ y) - V x₀)
  have hfpos_an : AnalyticAt ℝ fpos 0 :=
    (hV.comp_of_eq (analyticAt_const.add (φ.analyticAt 0)) (by simp)).sub analyticAt_const
  have hfneg_an : AnalyticAt ℝ fneg 0 := hfpos_an.neg
  obtain ⟨r₁, hr₁, C₁, hC₁, θ₁, hθ₁, hbnd₁⟩ :=
    exists_pos_level_lojasiewicz_box hfpos_an (by simp [fpos])
  obtain ⟨r₂, hr₂, C₂, hC₂, θ₂, hθ₂, hbnd₂⟩ :=
    exists_pos_level_lojasiewicz_box hfneg_an (by simp [fneg])
  obtain ⟨r₃, hr₃, hV_lt1⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hV.continuousAt.sub continuousAt_const).abs.eventually
      (Iio_mem_nhds (by simp : |V x₀ - V x₀| < 1)))
  obtain ⟨r₄, hr₄, hV_an_ball⟩ := Metric.eventually_nhds_iff_ball.mp hV.eventually_analyticAt
  let r : ℝ := min (min r₁ r₂) (min r₃ r₄)
  have hr : 0 < r := lt_min (lt_min hr₁ hr₂) (lt_min hr₃ hr₄)
  let θ : ℝ := max θ₁ θ₂
  have hθ : θ ∈ Ico (1 / 2 : ℝ) 1 := ⟨hθ₁.1.trans (le_max_left _ _), max_lt hθ₁.2 hθ₂.2⟩
  let C : ℝ := max C₁ C₂
  have hC : 0 < C := lt_max_of_lt_left hC₁
  refine ⟨r, hr, C, hC, θ, hθ, fun x hx ↦ ?_⟩
  let y : Fin m → ℝ := fun i ↦ (b.repr (x - x₀)).ofLp i
  have hφy : x₀ + φ y = x := by
    have h1 : toEuc y = b.repr (x - x₀) := rfl
    change x₀ + eL (toEuc y) = x
    rw [h1]
    simp [eL]
  have hy_norm : ‖y‖ ≤ ‖x - x₀‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg (x - x₀))]
    intro i
    have h1 : |y i| ≤ ‖b.repr (x - x₀)‖ := PiLp.norm_apply_le (b.repr (x - x₀)) i
    rwa [b.repr.norm_map] at h1
  have hx_lt_r : ‖x - x₀‖ < r := by simpa [dist_eq_norm] using mem_ball.mp hx
  have hy_lt1 : ‖y‖ < r₁ :=
    hy_norm.trans_lt (hx_lt_r.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hy_lt2 : ‖y‖ < r₂ :=
    hy_norm.trans_lt (hx_lt_r.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have habs_lt1 : |V x - V x₀| < 1 :=
    hV_lt1 x (mem_ball.mpr ((mem_ball.mp hx).trans_le ((min_le_right _ _).trans (min_le_left _ _))))
  have hx_diff : DifferentiableAt ℝ V x :=
    (hV_an_ball x (mem_ball.mpr ((mem_ball.mp hx).trans_le
      ((min_le_right _ _).trans (min_le_right _ _))))).differentiableAt
  have hgrad_pos : Real.sqrt (∑ i : Fin m, (fderiv ℝ fpos y (Pi.single i 1)) ^ 2) = ‖∇ V x‖ := by
    have hfd_i : ∀ i : Fin m, fderiv ℝ fpos y (Pi.single i 1) = inner ℝ (∇ V x) (b i) := fun i ↦ by
      have hshift : HasFDerivAt (fun z : Fin m → ℝ ↦ x₀ + φ z) φ y :=
        ((hasFDerivAt_const x₀ y).add φ.hasFDerivAt).congr_fderiv (zero_add φ)
      have hV_fderiv : HasFDerivAt V (fderiv ℝ V x) (x₀ + φ y) := hφy ▸ hx_diff.hasFDerivAt
      have hcomp : HasFDerivAt fpos ((fderiv ℝ V x).comp φ) y :=
        ((hV_fderiv.comp y hshift).sub (hasFDerivAt_const (V x₀) y)).congr_fderiv (sub_zero _)
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
      have hφ_single : φ (Pi.single i 1) = b i := by
        change b.repr.symm (WithLp.toLp 2 (Pi.single i (1 : ℝ))) = b i
        rw [PiLp.toLp_single]
        exact b.repr_symm_single i
      rw [hφ_single, ← inner_gradient_left]
    have hparseval : ∑ i : Fin m, (inner ℝ (∇ V x) (b i)) ^ 2 = ‖∇ V x‖ ^ 2 := by
      have h := b.sum_inner_mul_inner (∇ V x) (∇ V x)
      simpa only [pow_two, real_inner_comm (b _), real_inner_self_eq_norm_sq] using h
    simp_rw [hfd_i, hparseval, Real.sqrt_sq (norm_nonneg _)]
  have hgrad_neg : Real.sqrt (∑ i : Fin m, (fderiv ℝ fneg y (Pi.single i 1)) ^ 2) = ‖∇ V x‖ := by
    have hneg_eq : ∀ i : Fin m,
        (fderiv ℝ fneg y (Pi.single i 1)) ^ 2 = (fderiv ℝ fpos y (Pi.single i 1)) ^ 2 := fun i ↦ by
      have : fneg = -fpos := rfl
      rw [this, fderiv_neg, FunLike.coe_neg, Pi.neg_apply, neg_sq]
    simp_rw [hneg_eq, hgrad_pos]
  rcases lt_trichotomy (V x - V x₀) 0 with hneg | hzero | hpos
  · have hfn_pos : 0 < fneg y := by simp [fneg, hφy]; linarith
    have habs_eq : |V x - V x₀| = fneg y := by simp [fneg, hφy, abs_of_neg hneg]
    have h1 := hbnd₂ y hy_lt2 hfn_pos
    rw [← habs_eq, hgrad_neg] at h1
    calc |V x - V x₀| ^ θ
        ≤ |V x - V x₀| ^ θ₂ :=
          Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hneg.ne) habs_lt1.le (le_max_right _ _)
      _ ≤ C₂ * ‖∇ V x‖ := h1
      _ ≤ C * ‖∇ V x‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  · have hθ_ne : θ ≠ 0 := by linarith [hθ.1]
    rw [hzero, abs_zero, Real.zero_rpow hθ_ne]
    exact mul_nonneg hC.le (norm_nonneg _)
  · have hfp_pos : 0 < fpos y := by simpa [fpos, hφy] using hpos
    have habs_eq : |V x - V x₀| = fpos y := by simp [fpos, hφy, abs_of_pos hpos]
    have h1 := hbnd₁ y hy_lt1 hfp_pos
    rw [← habs_eq, hgrad_pos] at h1
    calc |V x - V x₀| ^ θ
        ≤ |V x - V x₀| ^ θ₁ :=
          Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hpos.ne') habs_lt1.le (le_max_left _ _)
      _ ≤ C₁ * ‖∇ V x‖ := h1
      _ ≤ C * ‖∇ V x‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)

/-- **Uniformized Multivariate Real-Analytic Łojasiewicz Gradient Inequality**: if `Ω` is a nonempty
compact subset of a finite-dimensional real inner product space `E` on which `V` takes the constant
value `V_inf` and is real-analytic at every point of `Ω`, then there exist `ε > 0`, `C > 0`, and
`θ ∈ Set.Ico (1 / 2) 1` such that `|V x - V_inf| ^ θ ≤ C * ‖gradient V x‖` for all `x` with
`Metric.infDist x Ω < ε` and `|V x - V_inf| < 1`. -/
theorem exists_uniform_lojasiewicz_gradient_of_isCompact
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {V : E → ℝ} {Ω : Set E} {V_inf : ℝ}
    (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
    (hconst : ∀ z ∈ Ω, V z = V_inf)
    (hV_an : ∀ z ∈ Ω, AnalyticAt ℝ V z) :
    ∃ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∃ θ ∈ Ico (1 / 2 : ℝ) 1,
      ∀ x : E, Metric.infDist x Ω < ε → |V x - V_inf| < 1 →
        |V x - V_inf| ^ θ ≤ C * ‖∇ V x‖ := by
  have hex : ∀ z : Ω, ∃ r C θ : ℝ, 0 < r ∧ 0 < C ∧ θ ∈ Ico (1 / 2 : ℝ) 1 ∧
      ∀ x ∈ Metric.ball z.val r, |V x - V_inf| ^ θ ≤ C * ‖∇ V x‖ := fun z ↦ by
    obtain ⟨r, hr, C, hC, θ, hθ, hb⟩ := (hV_an z.val z.property).exists_lojasiewicz_gradient
    rw [hconst z.val z.property] at hb
    exact ⟨r, C, θ, hr, hC, hθ, hb⟩
  choose r C θ hr hC hθ hb using hex
  have hcover : Ω ⊆ ⋃ z : Ω, Metric.ball z.val (r z / 2) := fun z hz ↦
    mem_iUnion.2 ⟨⟨z, hz⟩, mem_ball_self (half_pos (hr ⟨z, hz⟩))⟩
  obtain ⟨s, hs_cover⟩ := hΩ_comp.elim_finite_subcover
    (fun z : Ω ↦ Metric.ball z.val (r z / 2)) (fun _ ↦ Metric.isOpen_ball) hcover
  have hs_ne : s.Nonempty := by
    obtain ⟨w, hw⟩ := hΩ_ne
    obtain ⟨z, hz, _⟩ := mem_iUnion₂.1 (hs_cover hw)
    exact ⟨z, hz⟩
  let ε : ℝ := s.inf' hs_ne fun z ↦ r z / 2
  let C₀ : ℝ := s.sup' hs_ne C
  let θ₀ : ℝ := s.sup' hs_ne θ
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff hs_ne).2 fun z _ ↦ half_pos (hr z)
  obtain ⟨z₀, hz₀s⟩ := hs_ne
  have hC₀_pos : 0 < C₀ := (hC z₀).trans_le (Finset.le_sup' C hz₀s)
  have hθ₀_mem : θ₀ ∈ Ico (1 / 2 : ℝ) 1 :=
    ⟨(hθ z₀).1.trans (Finset.le_sup' θ hz₀s),
      (Finset.sup'_lt_iff ⟨z₀, hz₀s⟩).2 fun z _ ↦ (hθ z).2⟩
  refine ⟨ε, hε_pos, C₀, hC₀_pos, θ₀, hθ₀_mem, fun x hx hV_lt1 ↦ ?_⟩
  obtain ⟨w, hwΩ, hxw⟩ := (Metric.infDist_lt_iff hΩ_ne).1 hx
  obtain ⟨z, hzs, hwz⟩ := mem_iUnion₂.1 (hs_cover hwΩ)
  have hxz : x ∈ Metric.ball z.val (r z) := by
    rw [mem_ball] at hwz ⊢
    have hε_le : ε ≤ r z / 2 := Finset.inf'_le (f := fun u ↦ r u / 2) hzs
    have htri := dist_triangle x w z.val
    linarith
  by_cases hzero : V x - V_inf = 0
  · have hθ₀_ne : θ₀ ≠ 0 := by linarith [hθ₀_mem.1]
    rw [hzero, abs_zero, Real.zero_rpow hθ₀_ne]
    exact mul_nonneg hC₀_pos.le (norm_nonneg _)
  · calc |V x - V_inf| ^ θ₀
        ≤ |V x - V_inf| ^ θ z :=
          Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hzero) hV_lt1.le (Finset.le_sup' θ hzs)
      _ ≤ C z * ‖∇ V x‖ := hb z x hxz
      _ ≤ C₀ * ‖∇ V x‖ := mul_le_mul_of_nonneg_right (Finset.le_sup' C hzs) (norm_nonneg _)

end AnalyticAt

namespace Real

/-- **Active multivariate witness**: on `EuclideanSpace ℝ (Fin 2)`, the quadratic potential
`V(x) = ‖x‖ ^ 2 / 2` is real-analytic at `0` and satisfies `AnalyticAt.exists_lojasiewicz_gradient`
at `0`. -/
theorem exists_lojasiewicz_gradient_quadratic_witness :
    ∃ r > (0 : ℝ), ∃ C > (0 : ℝ), ∃ θ ∈ Ico (1 / 2 : ℝ) 1,
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r,
        |‖x‖ ^ 2 / 2 - 0| ^ θ ≤ C * ‖∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 / 2) x‖ := by
  have hV_an : AnalyticAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 / 2) 0 := by
    have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 / 2) =
        fun y ↦ ((y.ofLp 0) ^ 2 + (y.ofLp 1) ^ 2) * (1 / 2 : ℝ) := by
      ext y
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity),
        Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs, div_eq_mul_inv]
    rw [heq]
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
    exact (((p0.analyticAt 0).pow 2).add ((p1.analyticAt 0).pow 2)).mul analyticAt_const
  simpa using hV_an.exists_lojasiewicz_gradient

end Real
