module

public import PaperLib.Analysis.FractionalPLaplacian.WspMollification

import PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedPLaplacian.Truncation
import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Graph
import TauCeti.Analysis.Sobolev.LipschitzDomain.ContDiff
import TauCeti.Analysis.Sobolev.LipschitzDomain.PartitionOfUnity
import TauCeti.MeasureTheory.Integral.Lebesgue.Subsequence

/-!
# Smooth Domains and Smooth Compact-Support Density in Homogeneous Fractional Sobolev Spaces

Smooth (`C^∞`) Euclidean domains `MeasureTheory.IsSmoothOpenDomain`, smoothness of open balls,
reduction of bounded smooth domains to bounded Lipschitz domains, and the
Fiscella--Servadei--Valdinoci smooth compact-support density theorem in `W_0^{s,p}(Ω)` (with and
without uniform `L^∞` bounds) together with the characterization of `W_0^{s,p}(Ω)` as the
`W^{s,p}(E)`-closure of `C_c^∞(Ω)` on bounded smooth domains (`1 ≤ p`, `0 < s < 1`).

## Main declarations

* `MeasureTheory.IsSmoothOpenDomain`, `MeasureTheory.isSmoothOpenDomain_def`,
  `MeasureTheory.isSmoothOpenDomain_iff`, `MeasureTheory.IsSmoothOpenDomain.isOpen`,
  `MeasureTheory.IsSmoothOpenDomain.measurableSet`, `MeasureTheory.isSmoothOpenDomain_empty`,
  `MeasureTheory.isSmoothOpenDomain_ball`, `MeasureTheory.IsSmoothOpenDomain.isLipschitzDomain`,
  `MeasureTheory.IsSmoothOpenDomain.exists_isLipschitzDomainWith_image`,
  `MeasureTheory.IsSmoothOpenDomain.exists_linearIsometryEquiv_isLipschitzDomainWith`.
* `MeasureTheory.exists_contDiff_tsupport_subset_tendsto_wspNorm`,
  `MeasureTheory.exists_contDiff_tsupport_subset_tendsto_wspNorm_of_ae_abs_le`,
  `MeasureTheory.memWspZero_iff_exists_contDiff_tsupport_subset_tendsto_wspNorm`,
  `MeasureTheory.exists_ne_zero_contDiff_tsupport_subset_ball_tendsto_wspNorm`.

## References

* Dingding Li, Chao Zhang, *On the solutions of nonlocal 1-Laplacian equation with $L^1$-data*,
  arXiv:2311.00218 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace MeasureTheory

open ContinuousLinearMap Filter Metric Module Set TauCeti TopologicalSpace
open scoped Convolution ENNReal InnerProductSpace NNReal Pointwise Topology

/-! ### Smooth domains (`C^∞` boundary graphs) -/

section SmoothDomainBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An open set `Ω ⊆ E` is a **smooth domain** if around every `x ∈ frontier Ω` there exist rigid
coordinates `e : E ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1)))` sending
`x` to `0`, radii `a, b > 0`, and a graph `φ` with `φ 0 = 0` and `ContDiffAt ℝ (⊤ : ℕ∞) φ 0`
such that on `normalCylinder a b`, `e.symm z ∈ Ω ↔ φ z.snd < z.fst`. -/
def IsSmoothOpenDomain (Ω : Set E) : Prop :=
  IsOpen Ω ∧ ∀ x ∈ frontier Ω,
    ∃ (e : E ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))))
      (φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1)) → ℝ) (a b : ℝ),
      e x = 0 ∧ 0 < a ∧ 0 < b ∧ φ 0 = 0 ∧ ContDiffAt ℝ (⊤ : ℕ∞) φ 0 ∧
      ∀ z ∈ normalCylinder a b, (e.symm z ∈ Ω ↔ φ z.snd < z.fst)

/-- Unfolding lemma for `MeasureTheory.IsSmoothOpenDomain`. -/
theorem isSmoothOpenDomain_def (Ω : Set E) :
    IsSmoothOpenDomain Ω ↔ IsOpen Ω ∧ ∀ x ∈ frontier Ω,
      ∃ (e : E ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))))
        (φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1)) → ℝ) (a b : ℝ),
        e x = 0 ∧ 0 < a ∧ 0 < b ∧ φ 0 = 0 ∧ ContDiffAt ℝ (⊤ : ℕ∞) φ 0 ∧
        ∀ z ∈ normalCylinder a b, (e.symm z ∈ Ω ↔ φ z.snd < z.fst) := Iff.rfl

/-- Characterization of `MeasureTheory.IsSmoothOpenDomain`. -/
@[simp, grind =]
theorem isSmoothOpenDomain_iff (Ω : Set E) :
    IsSmoothOpenDomain Ω ↔ IsOpen Ω ∧ ∀ x ∈ frontier Ω,
      ∃ (e : E ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))))
        (φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1)) → ℝ) (a b : ℝ),
        e x = 0 ∧ 0 < a ∧ 0 < b ∧ φ 0 = 0 ∧ ContDiffAt ℝ (⊤ : ℕ∞) φ 0 ∧
        ∀ z ∈ normalCylinder a b, (e.symm z ∈ Ω ↔ φ z.snd < z.fst) := Iff.rfl

/-- Every smooth domain is an open set. -/
theorem IsSmoothOpenDomain.isOpen {Ω : Set E} (h : IsSmoothOpenDomain Ω) : IsOpen Ω := h.1

/-- Every smooth domain is Borel measurable. -/
theorem IsSmoothOpenDomain.measurableSet [MeasurableSpace E] [BorelSpace E] {Ω : Set E}
    (h : IsSmoothOpenDomain Ω) : MeasurableSet Ω := h.isOpen.measurableSet

/-- The empty set is vacuously a smooth domain. -/
theorem isSmoothOpenDomain_empty : IsSmoothOpenDomain (∅ : Set E) := by simp

/-- Every smooth domain is a pointwise Lipschitz domain. -/
theorem IsSmoothOpenDomain.isLipschitzDomain {Ω : Set E} (hΩ : IsSmoothOpenDomain Ω) :
    Ω.IsLipschitzDomain (EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))) := by
  rw [Set.isLipschitzDomain_iff_forall_exists_isLipschitzDomainAtWith]
  intro x hx
  obtain ⟨e, φ, a, b, hex, ha, hb, hφ0, hφ, hgraph⟩ := hΩ.2 x hx
  obtain ⟨ψ, b', _, _, _, hchart⟩ := exists_isLipschitzChartWith_of_contDiffAt ha hb hφ0
    (hφ.of_le (by simp)) (lt_add_one ‖fderiv ℝ φ 0‖₊) hgraph
  exact ⟨‖fderiv ℝ φ 0‖₊ + 1, (Set.isLipschitzDomainAtWith_iff ..).mpr ⟨e, ψ, a, b', hex, hchart⟩⟩

/-- Any bounded smooth domain `Ω ⊆ E` transports along any linear isometry equivalence `I` to a
bounded Lipschitz domain `(I '' Ω).IsLipschitzDomainWith L` with `0 < L`. -/
theorem IsSmoothOpenDomain.exists_isLipschitzDomainWith_image {Ω : Set E}
    (hΩ : IsSmoothOpenDomain Ω) (hb : Bornology.IsBounded Ω)
    (I : E ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1)))) :
    ∃ L : ℝ≥0, 0 < L ∧ (I '' Ω).IsLipschitzDomainWith L := by
  have hLip := hΩ.isLipschitzDomain.image I.toAffineIsometryEquiv
  have hcoe : (I.toAffineIsometryEquiv : E → _) = I := rfl
  rw [hcoe] at hLip
  have hcpt : IsCompact (frontier (I '' Ω)) := isCompact_of_isClosed_isBounded
    isClosed_frontier ((I.lipschitzWith.isBounded_image hb).closure.subset frontier_subset_closure)
  obtain ⟨L₀, hL₀⟩ := hLip.exists_isLipschitzDomainWith hcpt
  exact ⟨L₀ + 1, by positivity, hL₀.mono le_self_add⟩

end SmoothDomainBasic

section SmoothDomainFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def modelSpaceEquiv [Nontrivial E] :
    E ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))) := by
  have hn : 1 ≤ Module.finrank ℝ E := Module.finrank_pos (R := ℝ) (M := E)
  have hM := (WithLp.linearEquiv 2 ℝ
    (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1)))).symm.finrank_eq
  rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin] at hM
  exact (stdOrthonormalBasis ℝ E).equiv (stdOrthonormalBasis ℝ _) (finCongr (by omega))

/-- **Euclidean balls are smooth domains.** Every open ball `Metric.ball c r` (`0 < r`) in a
nontrivial finite-dimensional real inner product space satisfies `IsSmoothOpenDomain`. -/
theorem isSmoothOpenDomain_ball [Nontrivial E] (c : E) {r : ℝ} (hr : 0 < r) :
    IsSmoothOpenDomain (Metric.ball c r) := by
  let I := modelSpaceEquiv (E := E)
  refine ⟨isOpen_ball, fun x hx ↦ ?_⟩
  have hxc : ‖I c - I x‖ = r := by
    rw [← map_sub, LinearIsometryEquiv.norm_map, ← dist_eq_norm, dist_comm]
    exact frontier_ball_subset_sphere hx
  set u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))) :=
    WithLp.toLp 2 ((1 : ℝ), 0) with hu_def
  set v := r⁻¹ • (I c - I x) with hv_def
  have hu : ‖u‖ = 1 := by rw [hu_def, WithLp.prod_norm_eq_of_L2]; simp
  have hv : ‖v‖ = ‖u‖ := by
    rw [hu, hv_def, norm_smul, hxc, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_cancel₀ hr.ne']
  set R := (ℝ ∙ (v - u))ᗮ.reflection
  have hRu : R u = v := by rw [← Submodule.reflection_sub hv, Submodule.reflection_reflection]
  let e' := (AffineIsometryEquiv.vaddConst ℝ (I x)).symm.trans R.toAffineIsometryEquiv
  let e := I.toAffineIsometryEquiv.trans e'
  have he' : ∀ z, e'.symm z - I c = R (z - r • u) := fun z ↦ by
    have hsymm : e'.symm z = R z + I x := by
      rw [e'.symm_apply_eq]
      simp [e', AffineIsometryEquiv.coe_trans, R, Submodule.reflection_reflection]
    rw [hsymm, map_sub, map_smul, hRu, hv_def, smul_inv_smul₀ hr.ne']; abel
  refine ⟨e, fun y ↦ r - √(r ^ 2 - ‖y‖ ^ 2), r, r, by simp [e, e'], hr, hr, by simp [hr.le],
    contDiffAt_const.sub ((contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt
      (by simp [hr.ne'])), fun z hz ↦ ?_⟩
  have hball := symm_mem_ball_iff_ballGraph_lt (e := AffineIsometryEquiv.vaddConst ℝ (r • u))
    (ρ := r) hr.le (by simp [u, WithLp.smul_fst]) (by simp [u, WithLp.smul_snd]) hz
  rw [mem_normalCylinder] at hz
  have hsymm_eq : e.symm z = I.symm (e'.symm z) := rfl
  rw [mem_ball, dist_eq_norm, hsymm_eq, ← I.norm_map, map_sub, I.apply_symm_apply, he',
    LinearIsometryEquiv.norm_map]
  rw [ballGraph_def] at hball
  simpa [u, WithLp.smul_fst, WithLp.smul_snd, min_eq_left hz.2.2.le] using hball

/-- Every bounded smooth domain in `[Nontrivial E]` admits a linear isometry equivalence `I` to the
product model space and `0 < L` with `(I '' Ω).IsLipschitzDomainWith L`. -/
theorem IsSmoothOpenDomain.exists_linearIsometryEquiv_isLipschitzDomainWith [Nontrivial E]
    {Ω : Set E}
    (hΩ : IsSmoothOpenDomain Ω) (hb : Bornology.IsBounded Ω) :
    ∃ (I : E ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1)))) (L : ℝ≥0),
      0 < L ∧ (I '' Ω).IsLipschitzDomainWith L := by
  obtain ⟨L, hL0, hL⟩ := hΩ.exists_isLipschitzDomainWith_image hb (modelSpaceEquiv (E := E))
  exact ⟨modelSpaceEquiv (E := E), L, hL0, hL⟩

end SmoothDomainFiniteDim

/-! ### Fiscella--Servadei--Valdinoci smooth compact-support density in `W_0^{s,p}(Ω)` -/

section SmoothDensity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma wspNorm_univ_finset_sum_le {ι : Type*} {p : ℝ} (hp : 1 ≤ p) {s : ℝ} (t : Finset ι)
    {f : ι → E → ℝ} (hf : ∀ i ∈ t, MemWsp p s Set.univ (f i)) :
    MemWsp p s Set.univ (fun x ↦ ∑ i ∈ t, f i x) ∧
      wspNorm p s Set.univ (fun x ↦ ∑ i ∈ t, f i x) ≤ ∑ i ∈ t, wspNorm p s Set.univ (f i) := by
  classical
  induction t using Finset.induction with
  | empty =>
    have hp_pos : 0 < p := zero_lt_one.trans_le hp
    have h0 : (fun _ : E ↦ (0 : ℝ)) = 0 := rfl
    simp only [Finset.sum_empty, h0]
    exact ⟨memWsp_zero hp_pos s Set.univ, (wspNorm_zero hp_pos s Set.univ).le⟩
  | @insert a t' hat ih =>
    obtain ⟨hm_sum, hle_sum⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have ha := hf a (Finset.mem_insert_self a t')
    have hfun : (fun x ↦ ∑ i ∈ insert a t', f i x) = f a + fun x ↦ ∑ i ∈ t', f i x := by
      ext x; simp [Finset.sum_insert hat, Pi.add_apply]
    rw [hfun, Finset.sum_insert hat]
    exact ⟨ha.add hp hm_sum, (wspNorm_univ_add_le hp ha hm_sum).trans (by linarith)⟩

private lemma tendsto_finset_sum_zero {ι α : Type*} {l : Filter α} (t : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ t, Tendsto (f i) l (𝓝 0)) : Tendsto (fun a ↦ ∑ i ∈ t, f i a) l (𝓝 0) := by
  classical
  induction t using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | @insert i₀ t' hi₀ ih =>
    simp_rw [Finset.sum_insert hi₀]
    simpa using (hf i₀ (Finset.mem_insert_self i₀ t')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma lintegral_enorm_rpow_le_ofReal_wspNorm_rpow {p : ℝ} (hp : 0 < p) {s : ℝ}
    {u : E → ℝ} (hu : MemWsp p s Set.univ u) :
    ∫⁻ x : E, ‖u x‖ₑ ^ p ∂(volume : Measure E) ≤ ENNReal.ofReal (wspNorm p s Set.univ u ^ p) := by
  have hu_lp : MemLp u (ENNReal.ofReal p) (volume : Measure E) := by
    have h := hu.memLp; rwa [Measure.restrict_univ] at h
  have hfin : ∫⁻ x : E, ‖u x‖ₑ ^ p ∂(volume : Measure E) ≠ ⊤ := by
    have hv : eLpNorm u (ENNReal.ofReal p) (volume : Measure E) < ⊤ := hu_lp.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top hu_lp.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le] at hv
    intro ht; rw [ht, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp)] at hv; exact lt_irrefl ⊤ hv
  have hsum : ENNReal.ofReal (wspNorm p s Set.univ u ^ p) =
      (∫⁻ x : E, ‖u x‖ₑ ^ p ∂(volume : Measure E)) + gagliardoEnergy p s Set.univ u := by
    rw [wspNorm_def, Measure.restrict_univ, ← Real.rpow_mul ENNReal.toReal_nonneg,
      one_div_mul_cancel hp.ne', Real.rpow_one,
      ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨hfin, hu.gagliardoEnergy_ne_top⟩)]
  rw [hsum]; exact le_self_add

private lemma exists_compactSupport_subset_tendsto_wspNorm [Nontrivial E]
    {Ω : Set E} (hΩ : IsSmoothOpenDomain Ω) (hb : Bornology.IsBounded Ω)
    {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) (hs1 : s < 1) {u : E → ℝ} (hu : MemWspZero p s Ω u) :
    ∃ (v : ℕ → E → ℝ) (K : ℕ → Set E) (ε : ℕ → ℝ),
      Tendsto ε atTop (𝓝 0) ∧
      (∀ m, 0 ≤ ε m ∧ IsCompact (K m) ∧ K m ⊆ Ω ∧ MemWsp p s Set.univ (v m) ∧
        (∀ x ∉ K m, v m x = 0) ∧
        (∀ B : ℝ, 0 ≤ B → (∀ x, |u x| ≤ B) → ∀ x, |v m x| ≤ (1 + ε m) * B)) ∧
      Tendsto (fun m ↦ wspNorm p s Set.univ (fun x ↦ v m x - u x)) atTop (𝓝 0) := by
  classical
  let I := modelSpaceEquiv (E := E)
  obtain ⟨L, _, hLip⟩ := hΩ.exists_isLipschitzDomainWith_image hb I
  obtain ⟨t, e', φ, a, b, ψ₀', ψ', hchart', ⟨hψ₀', hψ₀'r, hψ₀'c, hψ₀'Ω⟩, hψ', hsum'⟩ :=
    hLip.exists_contDiff_partitionOfUnity (I.lipschitzWith.isBounded_image hb)
  let e : _ → E ≃ᵃⁱ[ℝ] _ := fun i ↦ I.toAffineIsometryEquiv.trans (e' i)
  let ψ₀ : E → ℝ := ψ₀' ∘ I
  let ψ : _ → E → ℝ := fun i ↦ ψ' i ∘ I
  have hψ₀_diff : ContDiff ℝ (⊤ : ℕ∞) ψ₀ := hψ₀'.comp I.contDiff
  have hψ₀_cpt : HasCompactSupport ψ₀ := hψ₀'c.comp_homeomorph I.toHomeomorph
  have hψ₀_nn : ∀ x, 0 ≤ ψ₀ x := fun x ↦ (hψ₀'r (mem_range_self (I x))).1
  have hψ₀_sub : tsupport ψ₀ ⊆ Ω := fun x hx ↦
    I.injective.mem_set_image.mp (hψ₀'Ω (tsupport_comp_subset_preimage ψ₀' I.continuous hx))
  have hchart : ∀ i ∈ t, Ω.IsLipschitzChartWith L (e i) (φ i) (a i) (b i) ∧
      ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ (∀ x, 0 ≤ ψ i x) ∧ HasCompactSupport (ψ i) ∧
      tsupport (ψ i) ⊆ e i ⁻¹' normalCylinder (a i) (b i) := fun i hi ↦ by
    obtain ⟨-, -, hc', -⟩ := hchart' i hi
    obtain ⟨hcd', hrng', hcpt', hts'⟩ := hψ' i hi
    have hc : Ω.IsLipschitzChartWith L (e i) (φ i) (a i) (b i) := by
      have himg := hc'.image_affineIsometryEquiv I.toAffineIsometryEquiv.symm
      have hset : (I.toAffineIsometryEquiv.symm : _ → E) '' (I '' Ω) = Ω := by
        change I.symm '' (I '' Ω) = Ω; ext x; simp
      rwa [hset, show I.toAffineIsometryEquiv.symm.symm.trans (e' i) = e i from rfl] at himg
    have hrad : a i - 2 * L * b i ≤ a i := by
      have hpos_r := hc'.toIsLipschitzChart.radius_pos
      have hnn_2Lb : (0 : ℝ) ≤ 2 * L * b i := by positivity
      linarith
    exact ⟨hc, hcd'.comp I.contDiff, fun x ↦ (hrng' (mem_range_self (I x))).1,
      hcpt'.comp_homeomorph I.toHomeomorph, fun x hx ↦
      normalCylinder_mono hrad le_rfl
        (hts' (tsupport_comp_subset_preimage (ψ' i) I.continuous hx))⟩
  have hsum : ∀ y ∈ closure Ω, ψ₀ y + ∑ i ∈ t, ψ i y = 1 := fun y hy ↦
    hsum' (I y) (image_closure_subset_closure_image I.continuous (mem_image_of_mem I hy))
  set u₀ : E → ℝ := Ω.indicator u
  have hu_ae : u₀ =ᵐ[(volume : Measure E)] u := by
    filter_upwards [(ae_restrict_iff' hΩ.measurableSet.compl).mp hu.ae_eq_zero_compl] with x hx
    by_cases hxΩ : x ∈ Ω
    · exact Set.indicator_of_mem hxΩ u
    · simp only [u₀, Set.indicator_of_notMem hxΩ, hx hxΩ]
  have hu₀_wsp : MemWsp p s Set.univ u₀ :=
    hu.memWsp_univ.congr_ae (by rw [Measure.restrict_univ]; exact hu_ae.symm)
  have hu₀_decomp : ∀ x : E, u₀ x = ψ₀ x * u₀ x + ∑ i ∈ t, ψ i x * u₀ x := fun x ↦ by
    by_cases hxΩ : x ∈ Ω
    · rw [← Finset.sum_mul, ← add_mul, hsum x (subset_closure hxΩ), one_mul]
    · simp [u₀, hxΩ]
  have hex_δ : ∀ i, ∃ (δ : ℝ) (Klip : ℝ≥0), 0 < δ ∧
      (i ∈ t → cthickening δ (tsupport (ψ i)) ⊆ e i ⁻¹' normalCylinder (a i) (b i) ∧
        LipschitzWith Klip (ψ i)) := fun i ↦ by
    by_cases hi : i ∈ t
    · obtain ⟨-, hcd, -, hcpt, hts⟩ := hchart i hi
      obtain ⟨δ, hδ, hsub⟩ := hcpt.isCompact.exists_cthickening_subset_open
        ((isOpen_normalCylinder _ _).preimage (e i).continuous) hts
      obtain ⟨Klip, hKlip⟩ := hcd.lipschitzWith_of_hasCompactSupport hcpt (by simp)
      exact ⟨δ, Klip, hδ, fun _ ↦ ⟨hsub, hKlip⟩⟩
    · exact ⟨1, 0, one_pos, fun h ↦ (hi h).elim⟩
  choose δ Klip hδ_pos hδ_sub using hex_δ
  let nVec := fun i ↦ (e i).linearIsometryEquiv.symm
    (WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1)))))
  have hn_norm : ∀ i, ‖nVec i‖ = 1 := fun i ↦ by
    simp only [nVec, LinearIsometryEquiv.norm_map]; rw [WithLp.prod_norm_eq_of_L2]; simp
  have he_add : ∀ i (y : E) (τ : ℝ), e i (y + τ • nVec i) = e i y +
      τ • WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1)))) :=
    fun i y τ ↦ by
      dsimp only [nVec]; rw [add_comm y, ← vadd_eq_add, (e i).map_vadd, vadd_eq_add, map_smul,
        LinearIsometryEquiv.apply_symm_apply, add_comm]
  let step := fun i (m : ℕ) ↦ δ i / ((m : ℝ) + 2)
  have hstep_pos : ∀ i m, 0 < step i m := fun i m ↦ div_pos (hδ_pos i) (by positivity)
  have hstep_le : ∀ i m, step i m ≤ δ i := fun i m ↦
    div_le_self (hδ_pos i).le (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hstep_zero : ∀ i, Tendsto (step i) atTop (𝓝 0) := fun i ↦
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let v : ℕ → E → ℝ := fun m x ↦
    ψ₀ x * u₀ x + ∑ i ∈ t, ψ i (x - step i m • nVec i) * u₀ (x - step i m • nVec i)
  let K : ℕ → Set E := fun m ↦
    tsupport ψ₀ ∪ ⋃ i ∈ t, (· + step i m • nVec i) '' (tsupport (ψ i) ∩ closure Ω)
  let ε : ℕ → ℝ := fun m ↦ ∑ i ∈ t, (Klip i : ℝ) * step i m
  have hε_zero : Tendsto ε atTop (𝓝 0) := tendsto_finset_sum_zero t fun i _ ↦ by
    simpa using (hstep_zero i).const_mul (Klip i : ℝ)
  refine ⟨v, K, ε, hε_zero, fun m ↦ ?_, ?_⟩
  · have hε_nn : 0 ≤ ε m := Finset.sum_nonneg fun i _ ↦ mul_nonneg (Klip i).coe_nonneg
      (hstep_pos i m).le
    have hKm_cpt : IsCompact (K m) := hψ₀_cpt.isCompact.union (t.isCompact_biUnion fun i hi ↦
      (((hchart i hi).2.2.2.1.isCompact.inter_right isClosed_closure).image
        (continuous_id.add continuous_const)))
    have hKm_sub : K m ⊆ Ω := Set.union_subset hψ₀_sub (Set.iUnion₂_subset fun i hi ↦ by
      rintro _ ⟨y, ⟨hy_supp, hy_cl⟩, rfl⟩
      obtain ⟨hc_i, -, -, -, -⟩ := hchart i hi
      have hy_cyl := (hδ_sub i hi).1 (self_subset_cthickening _ hy_supp)
      have hx_cyl : e i (y + step i m • nVec i) ∈ normalCylinder (a i) (b i) := by
        refine (hδ_sub i hi).1 (mem_cthickening_of_dist_le _ y (δ i) _ hy_supp ?_)
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hn_norm i, mul_one,
          Real.norm_of_nonneg (hstep_pos i m).le]; exact hstep_le i m
      have hy_le : φ i (e i y).snd ≤ (e i y).fst :=
        (hc_i.toIsLipschitzChart.image_closure_inter_normalCylinder.subset
          ⟨mem_image_of_mem (e i) hy_cl, hy_cyl⟩).1
      refine (hc_i.mem_iff hx_cyl).mpr ?_
      rw [he_add]
      have hfst : (e i y + step i m •
          WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))))).fst =
          (e i y).fst + step i m := by simp
      have hsnd : (e i y + step i m •
          WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))))).snd =
          (e i y).snd := by simp
      rw [hfst, hsnd]; linarith [hstep_pos i m])
    have hvm_wsp : MemWsp p s Set.univ (v m) :=
      (memWsp_mul_of_contDiff_hasCompactSupport hp hs0 hs1 hu₀_wsp hψ₀_diff hψ₀_cpt).add hp
        (wspNorm_univ_finset_sum_le hp t
          (f := fun i x ↦ ψ i (x - step i m • nVec i) * u₀ (x - step i m • nVec i))
          fun i hi ↦ memWsp_comp_sub_right
            (memWsp_mul_of_contDiff_hasCompactSupport hp hs0 hs1 hu₀_wsp (hchart i hi).2.1
              (hchart i hi).2.2.2.1) (step i m • nVec i)).1
    have hvm_zero : ∀ x ∉ K m, v m x = 0 := fun x hx ↦ by
      dsimp only [v]
      rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (Or.inl h)), zero_mul, zero_add]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      set y := x - step i m • nVec i
      by_cases hy_s : y ∈ tsupport (ψ i)
      · have hy_nΩ : y ∉ Ω := fun hyΩ ↦
          hx (Or.inr (mem_iUnion₂.mpr ⟨i, hi, y, ⟨hy_s, subset_closure hyΩ⟩, sub_add_cancel x _⟩))
        simp only [u₀, Set.indicator_of_notMem hy_nΩ, mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hy_s, zero_mul]
    refine ⟨hε_nn, hKm_cpt, hKm_sub, hvm_wsp, hvm_zero, fun B hB huB x ↦ ?_⟩
    by_cases hxK : x ∈ K m
    · have hu₀_bd : ∀ y, |u₀ y| ≤ B := fun y ↦ by
        by_cases hyΩ : y ∈ Ω <;> simp [u₀, hyΩ, hB, huB y]
      have h1 : |v m x| ≤ (ψ₀ x + ∑ i ∈ t, ψ i (x - step i m • nVec i)) * B := by
        rw [add_mul, Finset.sum_mul]
        refine ((abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))).trans
          (add_le_add ?_ (Finset.sum_le_sum fun i hi ↦ ?_))
        · rw [abs_mul, abs_of_nonneg (hψ₀_nn x)]
          exact mul_le_mul_of_nonneg_left (hu₀_bd x) (hψ₀_nn x)
        · have hnn := (hchart i hi).2.2.1 (x - step i m • nVec i)
          rw [abs_mul, abs_of_nonneg hnn]; exact mul_le_mul_of_nonneg_left (hu₀_bd _) hnn
      have h2 : ψ₀ x + ∑ i ∈ t, ψ i (x - step i m • nVec i) ≤ 1 + ε m := by
        have hdiff : ∑ i ∈ t, ψ i (x - step i m • nVec i) - ∑ i ∈ t, ψ i x ≤ ε m := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_le_sum fun i hi ↦ (le_abs_self _).trans ?_
          simpa [Real.dist_eq, dist_eq_norm, sub_right_comm, norm_smul, hn_norm i,
            Real.norm_of_nonneg (hstep_pos i m).le] using
            (hδ_sub i hi).2.dist_le_mul (x - step i m • nVec i) x
        linarith [hsum x (subset_closure (hKm_sub hxK))]
      exact h1.trans (mul_le_mul_of_nonneg_right h2 hB)
    · rw [hvm_zero x hxK, abs_zero]; positivity
  · simp_rw [show ∀ m, wspNorm p s Set.univ (fun x ↦ v m x - u x) =
        wspNorm p s Set.univ (fun x ↦ v m x - u₀ x) from fun m ↦ wspNorm_congr_ae (by
      rw [Measure.restrict_univ]; exact hu_ae.symm.mono fun x hx ↦ by dsimp only; rw [hx])]
    have hsum_tendsto : Tendsto (fun m ↦ ∑ i ∈ t, wspNorm p s Set.univ (fun x ↦
        (ψ i (x - step i m • nVec i) * u₀ (x - step i m • nVec i)) - ψ i x * u₀ x))
        atTop (𝓝 0) := tendsto_finset_sum_zero t fun i hi ↦
      (tendsto_wspNorm_comp_sub_sub hp
        (memWsp_mul_of_contDiff_hasCompactSupport hp hs0 hs1 hu₀_wsp (hchart i hi).2.1
          (hchart i hi).2.2.2.1)).comp
            (by simpa using (hstep_zero i).smul_const (nVec i))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tendsto
      (fun _ ↦ wspNorm_nonneg _ _ _ _) fun m ↦ ?_
    rw [show (fun x ↦ v m x - u₀ x) = fun x ↦ ∑ i ∈ t,
        ((ψ i (x - step i m • nVec i) * u₀ (x - step i m • nVec i)) - ψ i x * u₀ x) from by
      ext x; have h0 := hu₀_decomp x; rw [Finset.sum_sub_distrib]; dsimp only [v]; linarith]
    exact (wspNorm_univ_finset_sum_le hp t fun i hi ↦ by
      have hw_i := memWsp_mul_of_contDiff_hasCompactSupport hp hs0 hs1 hu₀_wsp (hchart i hi).2.1
        (hchart i hi).2.2.2.1
      exact (memWsp_comp_sub_right hw_i (step i m • nVec i)).sub hp hw_i).2

private lemma exists_strictMono_ae_tendsto_of_tendsto_wspNorm {p s : ℝ} (hp : 1 ≤ p)
    {f : ℕ → E → ℝ} {u : E → ℝ} (hfu : ∀ k, MemWsp p s Set.univ (fun x ↦ f k x - u x))
    (htend : Tendsto (fun k ↦ wspNorm p s Set.univ (fun x ↦ f k x - u x)) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ᵐ x ∂(volume : Measure E), Tendsto (fun j ↦ f (σ j) x) atTop (𝓝 (u x)) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hrpow := ((Real.continuous_rpow_const hp_pos.le).tendsto 0).comp htend
  rw [Real.zero_rpow hp_pos.ne'] at hrpow
  have hofReal : Tendsto
      (fun k ↦ ENNReal.ofReal (wspNorm p s Set.univ (fun x ↦ f k x - u x) ^ p)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hrpow
  have hlint : Tendsto (fun k ↦ ∫⁻ x : E, ‖f k x - u x‖ₑ ^ p ∂(volume : Measure E))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hofReal (fun _ ↦ zero_le)
      fun k ↦ lintegral_enorm_rpow_le_ofReal_wspNorm_rpow hp_pos (hfu k)
  obtain ⟨σ, hσ, hae⟩ := exists_strictMono_ae_tendsto_zero_of_tendsto_lintegral
    (fun k ↦ by
      have hlp := (hfu k).memLp; rw [Measure.restrict_univ] at hlp
      exact hlp.aestronglyMeasurable.eNorm.pow_const p) hlint
  refine ⟨σ, hσ, hae.mono fun x hx ↦ ?_⟩
  have h1 := ((ENNReal.continuous_rpow_const (y := 1 / p)).tendsto 0).comp hx
  simp only [Function.comp_def, ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one,
    ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp_pos)] at h1
  rw [tendsto_iff_edist_tendsto_0]; simpa only [eDist_eq_eNorm_sub] using h1

private lemma mollify_compactSupport_seq {Ω : Set E} (hΩ : IsOpen Ω) {p s : ℝ} (hp : 1 ≤ p)
    {u u' : E → ℝ} (hu : MemWsp p s Set.univ u) (hu_ae : u' =ᵐ[(volume : Measure E)] u)
    {w : ℕ → E → ℝ} {K : ℕ → Set E}
    (hwK : ∀ m, IsCompact (K m) ∧ K m ⊆ Ω ∧ MemWsp p s Set.univ (w m) ∧ ∀ x ∉ K m, w m x = 0)
    (hw_tend : Tendsto (fun m ↦ wspNorm p s Set.univ (fun x ↦ w m x - u' x)) atTop (𝓝 0))
    {P : (E → ℝ) → Prop} (hP : ∀ m (ρ : ContDiffBump (0 : E)),
      (∀ B : ℝ, 0 ≤ B → (∀ᵐ x ∂(volume : Measure E), |w m x| ≤ B) → ∀ x,
        |((ρ.normed (volume : Measure E)) ⋆[lsmul ℝ ℝ, (volume : Measure E)] (w m)) x| ≤ B) →
        P ((ρ.normed (volume : Measure E)) ⋆[lsmul ℝ ℝ, (volume : Measure E)] (w m))) :
    ∃ φSeq : ℕ → E → ℝ,
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (φSeq j) ∧ HasCompactSupport (φSeq j) ∧
        tsupport (φSeq j) ⊆ Ω ∧ P (φSeq j)) ∧
      Tendsto (fun j ↦ wspNorm p s Set.univ (fun x ↦ φSeq j x - u x)) atTop (𝓝 0) ∧
      (∀ᵐ x ∂(volume : Measure E), Tendsto (fun j ↦ φSeq j x) atTop (𝓝 (u x))) := by
  have hu'_wsp : MemWsp p s Set.univ u' :=
    hu.congr_ae (by rw [Measure.restrict_univ]; exact hu_ae.symm)
  have hex_ψ : ∀ k : ℕ, ∃ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ Ω ∧ MemWsp p s Set.univ ψ ∧ P ψ ∧
      wspNorm p s Set.univ (fun x ↦ ψ x - u x) < 1 / ((k : ℝ) + 1) := fun k ↦ by
    have hε : 0 < (1 : ℝ) / (2 * ((k : ℝ) + 1)) := by positivity
    obtain ⟨m, hm⟩ := (hw_tend.eventually (gt_mem_nhds hε)).exists
    obtain ⟨hKm, hKmΩ, hwm_wsp, hwm_zero⟩ := hwK m
    obtain ⟨ρ, -, hρ_prop, hρ_tendsto⟩ := exists_shrinking_normed_convolution_tendsto_wspNorm
      hΩ hKm hKmΩ hp hwm_wsp (ae_of_all _ hwm_zero)
    obtain ⟨r, hr⟩ := (hρ_tendsto.eventually (gt_mem_nhds hε)).exists
    obtain ⟨hsmooth, hcpt, hsub, hwsp, hbound⟩ := hρ_prop r
    refine ⟨(ρ r).normed (volume : Measure E) ⋆[lsmul ℝ ℝ, (volume : Measure E)] (w m),
      hsmooth, hcpt, hsub, hwsp, hP m (ρ r) hbound, ?_⟩
    have hu_congr : wspNorm p s Set.univ
        (fun x ↦ ((ρ r).normed (volume : Measure E) ⋆[lsmul ℝ ℝ, (volume : Measure E)] (w m)) x -
          u x) =
        wspNorm p s Set.univ (fun x ↦ ((ρ r).normed (volume : Measure E) ⋆[lsmul ℝ ℝ,
          (volume : Measure E)] (w m)) x - u' x) :=
      wspNorm_congr_ae (by
        rw [Measure.restrict_univ]; exact hu_ae.symm.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hu_congr]
    have htri := wspNorm_univ_sub_le hp hwsp hwm_wsp hu'_wsp
    have hsum : (1 : ℝ) / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 1)) = 1 / ((k : ℝ) + 1) := by
      field_simp; ring
    linarith
  choose ψ hψ_diff hψ_cpt hψ_sub hψ_wsp hψ_P hψ_lt using hex_ψ
  have hψ_tendsto : Tendsto (fun k ↦ wspNorm p s Set.univ (fun x ↦ ψ k x - u x)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ wspNorm_nonneg _ _ _ _) fun k ↦ (hψ_lt k).le
  obtain ⟨τ, hτ, hae⟩ := exists_strictMono_ae_tendsto_of_tendsto_wspNorm hp
    (fun k ↦ (hψ_wsp k).sub hp hu) hψ_tendsto
  exact ⟨fun j ↦ ψ (τ j), fun j ↦ ⟨hψ_diff (τ j), hψ_cpt (τ j), hψ_sub (τ j), hψ_P (τ j)⟩,
    hψ_tendsto.comp hτ.tendsto_atTop, hae⟩

/-- **Fiscella--Servadei--Valdinoci smooth compact-support density theorem.**
On any bounded smooth domain `Ω ⊆ E` (`[Nontrivial E]`) with `1 ≤ p` and `0 < s < 1`, every
`u ∈ W_0^{s,p}(Ω)` admits `φSeq j ∈ C_c^∞(Ω)` converging to `u` in `wspNorm p s Set.univ` and
`volume`-almost everywhere. -/
theorem exists_contDiff_tsupport_subset_tendsto_wspNorm [Nontrivial E]
    {Ω : Set E} (hΩ : IsSmoothOpenDomain Ω) (hb : Bornology.IsBounded Ω)
    {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) (hs1 : s < 1) {u : E → ℝ} (hu : MemWspZero p s Ω u) :
    ∃ φSeq : ℕ → E → ℝ,
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (φSeq j) ∧ HasCompactSupport (φSeq j) ∧ tsupport (φSeq j) ⊆ Ω) ∧
      Tendsto (fun j ↦ wspNorm p s Set.univ (fun x ↦ φSeq j x - u x)) atTop (𝓝 0) ∧
      (∀ᵐ x ∂volume, Tendsto (fun j ↦ φSeq j x) atTop (𝓝 (u x))) := by
  obtain ⟨v, K, _, _, hvK, hv_tendsto⟩ :=
    exists_compactSupport_subset_tendsto_wspNorm hΩ hb hp hs0 hs1 hu
  obtain ⟨φSeq, hφ, htend, hae⟩ := mollify_compactSupport_seq hΩ.isOpen hp hu.memWsp_univ
    Filter.EventuallyEq.rfl (fun m ↦ ⟨(hvK m).2.1, (hvK m).2.2.1, (hvK m).2.2.2.1,
      (hvK m).2.2.2.2.1⟩) hv_tendsto (P := fun _ ↦ True) (fun _ _ _ ↦ trivial)
  exact ⟨φSeq, fun j ↦ ⟨(hφ j).1, (hφ j).2.1, (hφ j).2.2.1⟩, htend, hae⟩

/-- **Bound-preserving Fiscella--Servadei--Valdinoci smooth compact-support density theorem.**
If `0 ≤ B` and `|u| ≤ B` `volume`-a.e., the approximants `φSeq j ∈ C_c^∞(Ω)` additionally satisfy
`|φSeq j x| ≤ B` for every `j` and `x`. -/
theorem exists_contDiff_tsupport_subset_tendsto_wspNorm_of_ae_abs_le [Nontrivial E]
    {Ω : Set E} (hΩ : IsSmoothOpenDomain Ω) (hb : Bornology.IsBounded Ω)
    {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) (hs1 : s < 1) {u : E → ℝ} (hu : MemWspZero p s Ω u)
    {B : ℝ} (hB : 0 ≤ B) (huB : ∀ᵐ x ∂volume, |u x| ≤ B) :
    ∃ φSeq : ℕ → E → ℝ,
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (φSeq j) ∧ HasCompactSupport (φSeq j) ∧ tsupport (φSeq j) ⊆ Ω) ∧
      (∀ j x, |φSeq j x| ≤ B) ∧
      Tendsto (fun j ↦ wspNorm p s Set.univ (fun x ↦ φSeq j x - u x)) atTop (𝓝 0) ∧
      (∀ᵐ x ∂volume, Tendsto (fun j ↦ φSeq j x) atTop (𝓝 (u x))) := by
  set μ : Measure E := volume
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  set u₁ : E → ℝ := Ω.indicator fun x ↦ PDE.symmTrunc B (u x)
  have hu₁_ae : u₁ =ᵐ[μ] u := by
    filter_upwards [(ae_restrict_iff' hΩ.measurableSet.compl).mp hu.ae_eq_zero_compl, huB]
      with x hx₀ hxB
    by_cases hxΩ : x ∈ Ω
    · simp only [u₁, Set.indicator_of_mem hxΩ, PDE.symmTrunc_eq_self hxB]
    · simp only [u₁, Set.indicator_of_notMem hxΩ, hx₀ hxΩ]
  have hu₁_bd : ∀ x, |u₁ x| ≤ B := fun x ↦ by
    by_cases hxΩ : x ∈ Ω <;> simp [u₁, hxΩ, hB, PDE.abs_symmTrunc_le hB]
  have hu₁_wsp : MemWsp p s Set.univ u₁ :=
    hu.memWsp_univ.congr_ae (by rw [Measure.restrict_univ]; exact hu₁_ae.symm)
  have hu₁_zero : MemWspZero p s Ω u₁ := (memWspZero_iff _ _ _ _).mpr ⟨hu₁_wsp, by
    filter_upwards [ae_restrict_mem hΩ.measurableSet.compl] with x hx
    exact Set.indicator_of_notMem hx _⟩
  obtain ⟨v, K, ε, hε_zero, hvK, hv_tendsto⟩ :=
    exists_compactSupport_subset_tendsto_wspNorm hΩ hb hp hs0 hs1 hu₁_zero
  let w : ℕ → E → ℝ := fun m ↦ ((1 + ε m)⁻¹ : ℝ) • v m
  have hw_wsp : ∀ m, MemWsp p s Set.univ (w m) := fun m ↦
    (hvK m).2.2.2.1.smul hp_pos.le (1 + ε m)⁻¹
  have hw_bd : ∀ m x, |w m x| ≤ B := fun m x ↦ by
    have h1pos : 0 < 1 + ε m := by linarith [(hvK m).1]
    rw [show w m x = (1 + ε m)⁻¹ * v m x from rfl, abs_mul, abs_of_pos (inv_pos.mpr h1pos)]
    exact (mul_le_mul_of_nonneg_left ((hvK m).2.2.2.2.2 B hB hu₁_bd x) (inv_pos.mpr h1pos).le
      ).trans_eq (inv_mul_cancel_left₀ h1pos.ne' B)
  have hw_tendsto :
      Tendsto (fun m ↦ wspNorm p s Set.univ (fun x ↦ w m x - u₁ x)) atTop (𝓝 0) := by
    have hrat : Tendsto (fun m ↦ |-(ε m / (1 + ε m))|) atTop (𝓝 0) := by
      have hden : Tendsto (fun m ↦ 1 + ε m) atTop (𝓝 (1 + 0)) := tendsto_const_nhds.add hε_zero
      rw [add_zero] at hden; simpa using (hε_zero.div hden one_ne_zero).neg.abs
    have hmaj : Tendsto (fun m ↦ wspNorm p s Set.univ (fun x ↦ v m x - u₁ x) +
        |-(ε m / (1 + ε m))| * (wspNorm p s Set.univ (fun x ↦ v m x - u₁ x) +
          wspNorm p s Set.univ u₁)) atTop (𝓝 0) := by
      simpa using hv_tendsto.add (hrat.mul (hv_tendsto.add tendsto_const_nhds))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmaj
      (fun _ ↦ wspNorm_nonneg _ _ _ _) fun m ↦ ?_
    have h1pos : 0 < 1 + ε m := by linarith [(hvK m).1]
    have hvm_wsp := (hvK m).2.2.2.1
    have hvm_le : wspNorm p s Set.univ (v m) ≤
        wspNorm p s Set.univ (fun x ↦ v m x - u₁ x) + wspNorm p s Set.univ u₁ := by
      simpa using wspNorm_univ_sub_le hp hvm_wsp hu₁_wsp (memWsp_zero hp_pos s Set.univ)
    rw [show (fun x ↦ w m x - u₁ x) = (v m - u₁) + (-(ε m / (1 + ε m))) • v m from by
      ext x; simp only [w, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [h1pos.ne']; ring]
    calc wspNorm p s Set.univ ((v m - u₁) + (-(ε m / (1 + ε m))) • v m)
        ≤ wspNorm p s Set.univ (fun x ↦ v m x - u₁ x) +
            wspNorm p s Set.univ ((-(ε m / (1 + ε m))) • v m) :=
          wspNorm_univ_add_le hp (hvm_wsp.sub hp hu₁_wsp) (hvm_wsp.smul hp_pos.le _)
      _ = wspNorm p s Set.univ (fun x ↦ v m x - u₁ x) +
            |-(ε m / (1 + ε m))| * wspNorm p s Set.univ (v m) := by
          rw [wspNorm_smul hp_pos s Set.univ]
      _ ≤ wspNorm p s Set.univ (fun x ↦ v m x - u₁ x) +
            |-(ε m / (1 + ε m))| *
              (wspNorm p s Set.univ (fun x ↦ v m x - u₁ x) + wspNorm p s Set.univ u₁) := by gcongr
  obtain ⟨φSeq, hφ, htend, hae⟩ := mollify_compactSupport_seq hΩ.isOpen hp hu.memWsp_univ hu₁_ae
    (fun m ↦ ⟨(hvK m).2.1, (hvK m).2.2.1, hw_wsp m, fun x hx ↦ by
      simp [w, (hvK m).2.2.2.2.1 x hx]⟩)
    hw_tendsto (P := fun φ ↦ ∀ x, |φ x| ≤ B) (fun m _ hb_m ↦ hb_m B hB (ae_of_all _ (hw_bd m)))
  exact ⟨φSeq, fun j ↦ ⟨(hφ j).1, (hφ j).2.1, (hφ j).2.2.1⟩, fun j ↦ (hφ j).2.2.2, htend, hae⟩

/-- **Characterization of `W_0^{s,p}(Ω)` via `C_c^∞(Ω)` closure on bounded smooth domains.** -/
theorem memWspZero_iff_exists_contDiff_tsupport_subset_tendsto_wspNorm [Nontrivial E]
    {Ω : Set E} (hΩ : IsSmoothOpenDomain Ω) (hb : Bornology.IsBounded Ω)
    {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) (hs1 : s < 1) {u : E → ℝ} :
    MemWspZero p s Ω u ↔ MemWsp p s Set.univ u ∧ ∃ φSeq : ℕ → E → ℝ,
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (φSeq j) ∧ HasCompactSupport (φSeq j) ∧ tsupport (φSeq j) ⊆ Ω) ∧
      Tendsto (fun j ↦ wspNorm p s Set.univ (fun x ↦ φSeq j x - u x)) atTop (𝓝 0) := by
  refine ⟨fun hu ↦ ?_, ?_⟩
  · obtain ⟨φSeq, hφ, htend, -⟩ :=
      exists_contDiff_tsupport_subset_tendsto_wspNorm hΩ hb hp hs0 hs1 hu
    exact ⟨hu.memWsp_univ, φSeq, hφ, htend⟩
  · rintro ⟨hu_wsp, φSeq, hφ, htend⟩
    refine (memWspZero_iff _ _ _ _).mpr ⟨hu_wsp, ?_⟩
    obtain ⟨σ, _, hae⟩ := exists_strictMono_ae_tendsto_of_tendsto_wspNorm hp
      (fun j ↦ (memWsp_univ_of_contDiff_hasCompactSupport hp hs0 hs1 (hφ j).1 (hφ j).2.1).sub
        hp hu_wsp) htend
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hΩ.measurableSet.compl] with x hx hxΩ
    have hzero : ∀ j, φSeq (σ j) x = 0 := fun j ↦
      image_eq_zero_of_notMem_tsupport fun hxt ↦ hxΩ ((hφ (σ j)).2.2 hxt)
    exact tendsto_nhds_unique hx (by simp_rw [hzero]; exact tendsto_const_nhds)

/-! ### Non-vacuity witness on the unit ball -/

/-- Concrete non-vacuity witness on `Metric.ball (0 : E) 1`: for `[Nontrivial E]`, `1 ≤ p`, and
`0 < s < 1`, the unit ball is a bounded smooth domain admitting a nonzero bounded function
`u ∈ W_0^{s,p}(Metric.ball (0 : E) 1)` (`|u| ≤ 1`) together with `φSeq j ∈ C_c^∞(Metric.ball 0 1)`
satisfying `|φSeq j x| ≤ 1`, `wspNorm p s Set.univ (φSeq j - u) → 0`, a.e. convergence, and
`φSeq j ≠ 0` eventually. -/
theorem exists_ne_zero_contDiff_tsupport_subset_ball_tendsto_wspNorm [Nontrivial E]
    {p s : ℝ} (hp : 1 ≤ p) (hs0 : 0 < s) (hs1 : s < 1) :
    IsSmoothOpenDomain (Metric.ball (0 : E) 1) ∧ Bornology.IsBounded (Metric.ball (0 : E) 1) ∧
      ∃ (u : E → ℝ) (φSeq : ℕ → E → ℝ), (∃ x ∈ Metric.ball (0 : E) 1, u x ≠ 0) ∧
        MemWspZero p s (Metric.ball (0 : E) 1) u ∧ (∀ x, |u x| ≤ 1) ∧
        (∀ j, ContDiff ℝ (⊤ : ℕ∞) (φSeq j) ∧ HasCompactSupport (φSeq j) ∧
          tsupport (φSeq j) ⊆ Metric.ball (0 : E) 1) ∧
        (∀ j x, |φSeq j x| ≤ 1) ∧
        Tendsto (fun j ↦ wspNorm p s Set.univ (fun x ↦ φSeq j x - u x)) atTop (𝓝 0) ∧
        (∀ᵐ x ∂volume, Tendsto (fun j ↦ φSeq j x) atTop (𝓝 (u x))) ∧
        (∀ᶠ j in atTop, ∃ x ∈ Metric.ball (0 : E) 1, φSeq j x ≠ 0) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hsmooth : IsSmoothOpenDomain (Metric.ball (0 : E) 1) := isSmoothOpenDomain_ball 0 one_pos
  have hbdd : Bornology.IsBounded (Metric.ball (0 : E) 1) := isBounded_ball
  let b : ContDiffBump (0 : E) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let u : E → ℝ := b
  have hb_sub : tsupport u ⊆ Metric.ball (0 : E) 1 := by
    rw [show tsupport u = closedBall (0 : E) b.rOut from b.tsupport_eq]
    exact closedBall_subset_ball (by simp [b]; norm_num)
  have hu_wsp_univ := memWsp_univ_of_contDiff_hasCompactSupport hp hs0 hs1 b.contDiff
    b.hasCompactSupport
  have hu_wsp : MemWspZero p s (Metric.ball (0 : E) 1) u := (memWspZero_iff _ _ _ _).mpr
    ⟨hu_wsp_univ, by
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet.compl] with x hx
      exact image_eq_zero_of_notMem_tsupport fun hxt ↦ hx (hb_sub hxt)⟩
  have hu_bd : ∀ x, |u x| ≤ 1 := fun x ↦ by rw [abs_of_nonneg b.nonneg]; exact b.le_one
  have hu0 : u 0 = 1 := b.one_of_mem_closedBall (mem_closedBall_self (by simp [b]))
  have hu_pos : 0 < wspNorm p s Set.univ u := by
    have hle_lp : (volume : Measure E) (Metric.ball (0 : E) (1 / 4)) ≤
        ∫⁻ x : E, ‖u x‖ₑ ^ p ∂(volume : Measure E) := by
      calc (volume : Measure E) (Metric.ball (0 : E) (1 / 4))
          = ∫⁻ _ in Metric.ball (0 : E) (1 / 4), (1 : ℝ≥0∞) ∂(volume : Measure E) := by simp
        _ ≤ ∫⁻ x in Metric.ball (0 : E) (1 / 4), ‖u x‖ₑ ^ p ∂(volume : Measure E) :=
            setLIntegral_mono' measurableSet_ball fun x hx ↦ by
              simp [show u x = 1 from b.one_of_mem_closedBall (ball_subset_closedBall hx)]
        _ ≤ ∫⁻ x : E, ‖u x‖ₑ ^ p ∂(volume : Measure E) := setLIntegral_le_lintegral _ _
    have hpos_enn : 0 < ENNReal.ofReal (wspNorm p s Set.univ u ^ p) :=
      (measure_ball_pos (volume : Measure E) 0 (by norm_num)).trans_le (hle_lp.trans
        (lintegral_enorm_rpow_le_ofReal_wspNorm_rpow hp_pos hu_wsp_univ))
    by_contra! hnp
    simp [le_antisymm hnp (wspNorm_nonneg _ _ _ _), Real.zero_rpow hp_pos.ne'] at hpos_enn
  obtain ⟨φSeq, hφ, hφ_bd, htend, hae⟩ :=
    exists_contDiff_tsupport_subset_tendsto_wspNorm_of_ae_abs_le hsmooth hbdd hp hs0 hs1
      hu_wsp zero_le_one (ae_of_all _ hu_bd)
  refine ⟨hsmooth, hbdd, u, φSeq, ⟨0, mem_ball_self one_pos, by rw [hu0]; exact one_ne_zero⟩,
    hu_wsp, hu_bd, hφ, hφ_bd, htend, hae, ?_⟩
  filter_upwards [htend.eventually (gt_mem_nhds hu_pos)] with j hj
  by_contra! hall
  have hzero : φSeq j = 0 := funext fun x ↦ by
    by_cases hx : x ∈ Metric.ball (0 : E) 1
    · exact hall x hx
    · exact image_eq_zero_of_notMem_tsupport fun hxt ↦ hx ((hφ j).2.2 hxt)
  have hneg : (fun x ↦ (0 : E → ℝ) x - u x) = -u := by ext x; simp
  exact hj.ne (by rw [hzero, hneg, wspNorm_neg])

end SmoothDensity

end MeasureTheory
