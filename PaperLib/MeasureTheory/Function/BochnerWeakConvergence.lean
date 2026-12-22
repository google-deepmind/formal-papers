module

public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.UniformIntegrable

import PaperLib.MeasureTheory.Function.BochnerCylinderApprox
import PaperLib.MeasureTheory.Function.BochnerDuality
import PaperLib.MeasureTheory.Function.BochnerWeakLimit
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Weak Sequential Compactness in Bochner $L^1$ for Reflexive Banach Spaces

This module establishes the weak sequential extraction step of Dunford's compactness theorem in
Bochner $L^1(\mu; E)$ for reflexive real Banach targets $E$ on a finite measure space
$(\Omega, \Sigma, \mu)$ (Diestel–Uhl, *Vector Measures*, Theorem IV.2.1):

* **Weakly convergent subsequence from boundedness and uniform integrability
  (`MeasureTheory.Lp.exists_tendsto_toWeakSpace_subseq_of_uniformIntegrable`)**:
  Every norm-bounded, uniformly integrable sequence $(u_n)_{n \in \mathbb{N}}$ in $L^1(\mu; E)$
  with $E$ reflexive admits a strictly increasing subsequence $(u_{\sigma(n)})_{n \in \mathbb{N}}$
  converging in `WeakSpace ℝ (Lp E 1 μ)` to some $g \in L^1(\mu; E)$. The proof passes to a
  countably generated sub-$\sigma$-algebra $\Sigma_0 \subseteq \Sigma$ carrying all approximating
  simple functions, diagonalizes over the countable family of finite cylinder atoms,
  differentiates the limiting vector measures via Rieffel–Phillips Radon–Nikodým differentiation,
  and tests weak convergence against Bochner $L^1$–$L^\infty$ dual densities.

## Main declarations

* `MeasureTheory.Lp.exists_tendsto_toWeakSpace_subseq_of_uniformIntegrable`

## References

* Syamantak Das, Tanmoy Paul, *A study on various generalizations of Generalized centers
  $\bm{(GC)}$ in Banach spaces*, arXiv:2311.15818 (2023) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter Function Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory.Lp

section Helpers

private lemma integrable_norm_lp {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] (g : Lp E 1 μ) : Integrable (fun ω ↦ ‖g ω‖) μ :=
  (memLp_one_iff_integrable.mp (Lp.memLp g)).norm

private lemma lp_one_norm_eq_integral {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] (g : Lp E 1 μ) : ‖g‖ = ∫ ω, ‖g ω‖ ∂μ := by
  rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable g),
    integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable g)]

private lemma lp_one_eLpNorm_restrict_eq {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] (g : Lp E 1 μ) (A : Set Ω) :
    eLpNorm (g : Ω → E) 1 (μ.restrict A) = ENNReal.ofReal (∫ ω in A, ‖g ω‖ ∂μ) := by
  have h_lt : eLpNorm (g : Ω → E) 1 (μ.restrict A) < ∞ :=
    (Lp.memLp g).eLpNorm_lt_top.trans_le'
      (eLpNorm_mono_measure _ (Measure.restrict_le_self (s := A)))
  rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable g).restrict] at h_lt ⊢
  rw [integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable g).restrict,
    ENNReal.ofReal_toReal h_lt.ne]

private lemma tendsto_finset_sum_nhds {ι Z : Type*} [AddCommMonoid Z] [TopologicalSpace Z]
    [ContinuousAdd Z] (s : Finset ι) {f : ι → ℕ → Z} {a : ι → Z}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_nat_strongRec_seq {α : Type*} (P : ∀ n : ℕ, (Fin n → α) → α → Prop)
    (hstep : ∀ (n : ℕ) (prev : Fin n → α),
      (∀ i : Fin n, P i.val (fun j : Fin i.val ↦ prev ⟨j.val, lt_trans j.isLt i.isLt⟩) (prev i)) →
      ∃ a : α, P n prev a) :
    ∃ u : ℕ → α, ∀ n : ℕ, P n (fun i : Fin n ↦ u i.val) (u n) := by
  classical
  let a₀ : α := Classical.choose (hstep 0 Fin.elim0 fun i ↦ Fin.elim0 i)
  let u : ℕ → α := Nat.strongRec fun n ih ↦
    if h : ∀ i : Fin n,
        P i.val (fun j : Fin i.val ↦ ih j.val (lt_trans j.isLt i.isLt)) (ih i.val i.isLt) then
      Classical.choose (hstep n (fun i : Fin n ↦ ih i.val i.isLt) h)
    else a₀
  refine ⟨u, fun n ↦ Nat.strong_induction_on n fun n ih ↦ ?_⟩
  have hp : ∀ i : Fin n, P i.val (fun j : Fin i.val ↦ u j.val) (u i.val) := fun i ↦ ih i.val i.isLt
  have heq : u n = Classical.choose (hstep n (fun i : Fin n ↦ u i.val) hp) := by
    unfold u; rw [Nat.strongRec_eq]; exact dite_eq_left hp
  rw [heq]; exact Classical.choose_spec (hstep n (fun i : Fin n ↦ u i.val) hp)

private lemma tendsto_toWeakSpace_of_cauchy_dual {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (hZ : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z))
    {u : ℕ → Z} (hu : ∀ Λ : StrongDual ℝ Z, CauchySeq (fun n ↦ Λ (u n))) :
    ∃ z : Z, Tendsto (fun n ↦ toWeakSpace ℝ Z (u n)) atTop (𝓝 (toWeakSpace ℝ Z z)) := by
  have hb : Bornology.IsBounded (Set.range u) :=
    (TauCeti.NormedSpace.isBounded_iff_forall_dual_isBounded (𝕜 := ℝ)).mpr fun Λ ↦ by
      rw [← Set.range_comp]; exact (hu Λ).isBounded_range
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : Z)
  let C : ℝ := max R 0
  have hu_le : ∀ n, ‖u n‖ ≤ C := fun n ↦ by
    have h1 := hR (Set.mem_range_self n)
    rw [Metric.mem_closedBall, dist_zero_right] at h1; exact h1.trans (le_max_left R 0)
  have hlim : ∀ Λ : StrongDual ℝ Z, ∃ r : ℝ, Tendsto (fun n ↦ Λ (u n)) atTop (𝓝 r) :=
    fun Λ ↦ cauchySeq_tendsto_of_complete (hu Λ)
  let L₀ : StrongDual ℝ Z → ℝ := fun Λ ↦ (hlim Λ).choose
  have hL₀_spec : ∀ Λ : StrongDual ℝ Z, Tendsto (fun n ↦ Λ (u n)) atTop (𝓝 (L₀ Λ)) :=
    fun Λ ↦ (hlim Λ).choose_spec
  let L : StrongDual ℝ (StrongDual ℝ Z) :=
    LinearMap.mkContinuous
      { toFun := L₀
        map_add' := fun Λ₁ Λ₂ ↦ tendsto_nhds_unique (hL₀_spec (Λ₁ + Λ₂))
          (by simpa only [add_apply] using (hL₀_spec Λ₁).add (hL₀_spec Λ₂))
        map_smul' := fun c Λ ↦ tendsto_nhds_unique (hL₀_spec (c • Λ))
          (by simpa only [smul_apply, smul_eq_mul, RingHom.id_apply] using
            (hL₀_spec Λ).const_mul c) }
      C fun Λ ↦ by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [Real.norm_eq_abs]
        refine le_of_tendsto' (hL₀_spec Λ).abs fun n ↦ (Λ.le_opNorm (u n)).trans
          ((mul_le_mul_of_nonneg_left (hu_le n) (norm_nonneg Λ)).trans_eq (mul_comm _ _))
  obtain ⟨z, hz⟩ := hZ L
  refine ⟨z, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun Λ ↦ ?_⟩
  have h_eq : Λ z = L₀ Λ := by
    simpa [L] using congrArg (fun φ : StrongDual ℝ (StrongDual ℝ Z) ↦ φ Λ) hz
  exact h_eq ▸ hL₀_spec Λ

end Helpers

/-! ### Weak Sequential Compactness in Bochner $L^1$ -/

section WeakSeqCompact

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every norm-bounded, uniformly integrable sequence in `Lp E 1 μ` on a finite measure space
with reflexive real Banach target `E` admits a subsequence converging in
`WeakSpace ℝ (Lp E 1 μ)`. -/
theorem exists_tendsto_toWeakSpace_subseq_of_uniformIntegrable
    [IsFiniteMeasure μ]
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {u : ℕ → Lp E 1 μ} {C : ℝ} (hu_norm : ∀ n, ‖u n‖ ≤ C)
    (hu_ui : UniformIntegrable (fun n ↦ (u n : Ω → E)) 1 μ) :
    ∃ (g : Lp E 1 μ) (σ : ℕ → ℕ), StrictMono σ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (Lp E 1 μ) (u (σ n))) atTop
        (𝓝 (toWeakSpace ℝ (Lp E 1 μ) g)) := by
  have : CompleteSpace E := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hE
  let f : ℕ → Ω → E := fun n ↦ (Lp.aestronglyMeasurable (u n)).mk (u n)
  have hf_meas : ∀ n, StronglyMeasurable (f n) := fun n ↦
    (Lp.aestronglyMeasurable (u n)).stronglyMeasurable_mk
  have hf_ae : ∀ n, (u n : Ω → E) =ᵐ[μ] f n := fun n ↦
    (Lp.aestronglyMeasurable (u n)).ae_eq_mk
  have hf_int_norm : ∀ n, ∫ ω, ‖f n ω‖ ∂μ ≤ C := fun n ↦ by
    have heq : ∫ ω, ‖f n ω‖ ∂μ = ‖u n‖ := by
      rw [lp_one_norm_eq_integral]
      exact integral_congr_ae ((hf_ae n).symm.mono fun _ h ↦ by dsimp only; rw [h])
    exact heq.le.trans (hu_norm n)
  let s_nk : ℕ → ℕ → SimpleFunc Ω E := fun n k ↦ (hf_meas n).approx k
  let val_nk : ℕ → ℕ → ℕ → E := fun n k i ↦
    if h : i < (s_nk n k).range.toList.length then (s_nk n k).range.toList[i] else 0
  let P : ℕ → Set Ω := fun m ↦
    let p := (Denumerable.eqv (ℕ × ℕ × ℕ)).symm m
    (s_nk p.1 p.2.1) ⁻¹' {val_nk p.1 p.2.1 p.2.2}
  have hP_meas : ∀ m, MeasurableSet (P m) := fun m ↦
    (s_nk _ _).measurableSet_fiber _
  let mΩ := ‹MeasurableSpace Ω›
  let m₀ : MeasurableSpace Ω := MeasurableSpace.generateFrom (Set.range P)
  have hm₀ : m₀ ≤ mΩ :=
    MeasurableSpace.generateFrom_le (by rintro _ ⟨m, rfl⟩; exact hP_meas m)
  have hf_m₀ : ∀ n, StronglyMeasurable[m₀] (f n) := fun n ↦ by
    refine stronglyMeasurable_of_tendsto (m := m₀) atTop
      (fun k ↦ ?_) (tendsto_pi_nhds.mpr fun ω ↦ (hf_meas n).tendsto_approx ω)
    exact @simpleFunc_stronglyMeasurable_generateFrom Ω E mΩ _ (s_nk n k) P fun y hy ↦ by
      obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hy)
      refine ⟨(Denumerable.eqv (ℕ × ℕ × ℕ)) (n, k, i), ?_⟩
      dsimp [P, val_nk]; rw [Equiv.symm_apply_apply, dite_eq_left hi_lt, hi_eq]
  let trunc : ℕ → E → E := fun M x ↦ if ‖x‖ ≤ (M : ℝ) then x else 0
  let f_trunc : ℕ → ℕ → Ω → E := fun M n ω ↦ trunc M (f n ω)
  have hf_trunc_m₀ : ∀ M n, StronglyMeasurable[m₀] (f_trunc M n) := fun M n ↦ by
    have h_eq : f_trunc M n = {ω | ‖f n ω‖ ≤ (M : ℝ)}.indicator (f n) := by
      ext ω; by_cases h : ‖f n ω‖ ≤ (M : ℝ) <;> simp [f_trunc, trunc, h]
    rw [h_eq]
    exact ((hf_m₀ n).indicator (((hf_m₀ n).norm).measurable measurableSet_Iic))
  have hf_trunc_norm : ∀ M n ω, ‖f_trunc M n ω‖ ≤ (M : ℝ) := fun M n ω ↦ by
    dsimp [f_trunc, trunc]; split_ifs with h
    · exact h
    · simp
  have hf_trunc_le_f : ∀ M n ω, ‖f_trunc M n ω‖ ≤ ‖f n ω‖ := fun M n ω ↦ by
    dsimp [f_trunc, trunc]; split_ifs <;> simp
  have hf_trunc_tail : ∀ r : ℝ, 0 < r → ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ n,
      ∫ ω, ‖f n ω - f_trunc M n ω‖ ∂μ ≤ r := fun r hr ↦ by
    obtain ⟨δ, hδ_pos, hδ⟩ := MeasureTheory.unifIntegrable_iff'.mp hu_ui.unifIntegrable
      (ENNReal.ofReal r) (ENNReal.ofReal_pos.mpr hr)
    by_cases hδ_top : δ = ∞
    · refine ⟨0, fun M _ n ↦ ?_⟩
      have h_int_eq : ∫ ω, ‖f n ω - f_trunc M n ω‖ ∂μ =
          ∫ ω in {ω | (M : ℝ) < ‖f n ω‖}, ‖(u n : Ω → E) ω‖ ∂μ := by
        rw [← integral_indicator (s := {ω | (M : ℝ) < ‖f n ω‖})
          ((hf_meas n).norm.measurable measurableSet_Ioi)]
        refine integral_congr_ae ((hf_ae n).mono fun ω hω ↦ ?_)
        by_cases h : ‖f n ω‖ ≤ (M : ℝ)
        · simp [f_trunc, trunc, h, not_lt.mpr h]
        · have hgt : (M : ℝ) < ‖f n ω‖ := lt_of_not_ge h
          simp [f_trunc, trunc, h, hgt, hω]
      rw [h_int_eq]
      have h1 := hδ n {ω | (M : ℝ) < ‖f n ω‖}
        ((hf_meas n).norm.measurable measurableSet_Ioi) (hδ_top ▸ le_top)
      rw [@lp_one_eLpNorm_restrict_eq Ω E mΩ μ _] at h1
      exact (ENNReal.ofReal_le_ofReal_iff hr.le).mp h1
    · have hδ_real_pos : 0 < δ.toReal := ENNReal.toReal_pos hδ_pos.ne' hδ_top
      obtain ⟨M₀, hM₀⟩ := exists_nat_gt (C / δ.toReal)
      refine ⟨M₀ + 1, fun M hM n ↦ ?_⟩
      have hM_pos : 0 < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have h_markov : (M : ℝ) * (μ {ω | (M : ℝ) < ‖f n ω‖}).toReal ≤ C := by
        calc (M : ℝ) * (μ {ω | (M : ℝ) < ‖f n ω‖}).toReal
          _ ≤ (M : ℝ) * (μ {ω | (M : ℝ) ≤ ‖f n ω‖}).toReal :=
              mul_le_mul_of_nonneg_left
                (ENNReal.toReal_mono (measure_ne_top μ _)
                  (measure_mono fun _ (h : (M : ℝ) < ‖f n _‖) ↦ le_of_lt h))
                hM_pos.le
          _ ≤ ∫ ω, ‖f n ω‖ ∂μ := by
              have h_int_f : Integrable (fun ω ↦ ‖f n ω‖) μ :=
                (@integrable_norm_lp Ω E mΩ μ _ (u n)).congr
                  ((hf_ae n).mono fun _ h ↦ by simp [h])
              have h_mk := mul_meas_ge_le_integral_of_nonneg
                (Eventually.of_forall fun _ ↦ norm_nonneg _) h_int_f (M : ℝ)
              simpa [Measure.real] using h_mk
          _ ≤ C := hf_int_norm n
      have h_meas_le : μ {ω | (M : ℝ) < ‖f n ω‖} ≤ δ := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), ← ENNReal.ofReal_toReal hδ_top]
        refine ENNReal.ofReal_le_ofReal ?_
        have hM_gt : C / δ.toReal < (M : ℝ) :=
          lt_of_lt_of_le hM₀ (by exact_mod_cast (by omega : M₀ ≤ M))
        have h1 : C < (M : ℝ) * δ.toReal := (div_lt_iff₀ hδ_real_pos).mp hM_gt
        nlinarith
      have h_int_eq : ∫ ω, ‖f n ω - f_trunc M n ω‖ ∂μ =
          ∫ ω in {ω | (M : ℝ) < ‖f n ω‖}, ‖(u n : Ω → E) ω‖ ∂μ := by
        rw [← integral_indicator (s := {ω | (M : ℝ) < ‖f n ω‖})
          ((hf_meas n).norm.measurable measurableSet_Ioi)]
        refine integral_congr_ae ((hf_ae n).mono fun ω hω ↦ ?_)
        by_cases h : ‖f n ω‖ ≤ (M : ℝ)
        · simp [f_trunc, trunc, h, not_lt.mpr h]
        · have hgt : (M : ℝ) < ‖f n ω‖ := lt_of_not_ge h
          simp [f_trunc, trunc, h, hgt, hω]
      rw [h_int_eq]
      have h1 := hδ n {ω | (M : ℝ) < ‖f n ω‖}
        ((hf_meas n).norm.measurable measurableSet_Ioi) h_meas_le
      rw [@lp_one_eLpNorm_restrict_eq Ω E mΩ μ _] at h1
      exact (ENNReal.ofReal_le_ofReal_iff hr.le).mp h1
  have hf_trunc_intOn : ∀ M n (S : Set Ω), IntegrableOn (f_trunc M n) S μ := fun M n S ↦
    (integrableOn_const (hs := measure_ne_top μ S)).mono'
      ((hf_trunc_m₀ M n).mono hm₀).aestronglyMeasurable.restrict
      (Eventually.of_forall (hf_trunc_norm M n))
  let ι_idx := ℕ × Σ N : ℕ, (Fin N → Bool)
  have : Nonempty ι_idx := ⟨(0, ⟨0, Fin.elim0⟩)⟩
  obtain ⟨idx, hidx_surj⟩ := exists_surjective_nat ι_idx
  let atom_int : ℕ → ℕ → E := fun k n ↦
    let q := idx k
    ∫ ω in cylinderAtom P q.2.1 q.2.2, f_trunc q.1 n ω ∂μ
  have hatom_int_bdd : ∀ k n, atom_int k n ∈ Metric.closedBall (0 : E) C := fun k n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h_int_f : Integrable (fun ω ↦ ‖f n ω‖) μ :=
      (@integrable_norm_lp Ω E mΩ μ _ (u n)).congr ((hf_ae n).mono fun _ h ↦ by simp [h])
    have hatom_m₀ : MeasurableSet[m₀] (cylinderAtom P (idx k).2.1 (idx k).2.2) :=
      @cylinderAtom_measurableSet Ω P m₀
        (fun m ↦ @MeasurableSpace.measurableSet_generateFrom Ω (Set.range P)
          (P m) (Set.mem_range_self m)) _ _
    calc ‖atom_int k n‖
      _ ≤ ∫ ω in cylinderAtom P (idx k).2.1 (idx k).2.2, ‖f_trunc (idx k).1 n ω‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ω in cylinderAtom P (idx k).2.1 (idx k).2.2, ‖f n ω‖ ∂μ :=
          setIntegral_mono_on
            (integrableOn_univ.mp (hf_trunc_intOn (idx k).1 n univ)).norm.integrableOn
            h_int_f.integrableOn (hm₀ _ hatom_m₀) fun ω _ ↦ hf_trunc_le_f _ _ _
      _ ≤ ∫ ω, ‖f n ω‖ ∂μ :=
          setIntegral_le_integral h_int_f (Eventually.of_forall fun _ ↦ norm_nonneg _)
      _ ≤ C := hf_int_norm n
  have h_ball_seq : ∀ (k : ℕ) (τ : ℕ → ℕ), StrictMono τ →
      ∃ (ρ : ℕ → ℕ) (z : E), StrictMono ρ ∧
        Tendsto (fun n ↦ toWeakSpace ℝ E (atom_int k (τ (ρ n)))) atTop
          (𝓝 (toWeakSpace ℝ E z)) := by
    intro k τ _
    have h_seq_comp : IsSeqCompact (toWeakSpace ℝ E '' Metric.closedBall (0 : E) C) :=
      TauCeti.isSeqCompact_toWeakSpace_of_isCompact
        (TauCeti.isCompact_toWeakSpace_closedBall hE (0 : E) C)
    obtain ⟨w, ⟨z, _, rfl⟩, ρ, hρ_mono, hρ_tendsto⟩ :=
      h_seq_comp (fun n ↦ ⟨atom_int k (τ n), hatom_int_bdd k (τ n), rfl⟩)
    exact ⟨ρ, z, hρ_mono, hρ_tendsto⟩
  obtain ⟨τ_seq, hτ_spec⟩ := exists_nat_strongRec_seq
    (fun (k : ℕ) (prev : Fin k → ℕ → ℕ) (cur : ℕ → ℕ) ↦
      StrictMono cur ∧
      (∀ j : Fin k, ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ cur = prev j ∘ ρ) ∧
      ∃ z : E, Tendsto (fun n ↦ toWeakSpace ℝ E (atom_int k (cur n))) atTop
        (𝓝 (toWeakSpace ℝ E z)))
    fun k prev ih ↦ by
      cases k with
      | zero =>
        obtain ⟨ρ, z, hρ_mono, hρ_lim⟩ := h_ball_seq 0 id strictMono_id
        exact ⟨ρ, hρ_mono, fun j ↦ Fin.elim0 j, z, hρ_lim⟩
      | succ k =>
        let last := prev ⟨k, Nat.lt_succ_self k⟩
        have hlast_mono : StrictMono last := (ih ⟨k, Nat.lt_succ_self k⟩).1
        obtain ⟨ρ, z, hρ_mono, hρ_lim⟩ := h_ball_seq (k + 1) last hlast_mono
        refine ⟨last ∘ ρ, hlast_mono.comp hρ_mono, fun j ↦ ?_, z, ?_⟩
        · by_cases hjk : j.val = k
          · have hj_eq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hjk
            exact hj_eq ▸ ⟨ρ, hρ_mono, rfl⟩
          · rcases j with ⟨jv, hjv⟩; simp only at hjk
            obtain ⟨ρ', hρ'_mono, hρ'_eq⟩ :=
              (ih ⟨k, Nat.lt_succ_self k⟩).2.1
                ⟨jv, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hjv) hjk⟩
            exact ⟨ρ' ∘ ρ, hρ'_mono.comp hρ_mono, by simp [last, hρ'_eq, Function.comp_assoc]⟩
        · change Tendsto (fun n ↦ toWeakSpace ℝ E (atom_int (k + 1) (last (ρ n))))
            atTop (𝓝 (toWeakSpace ℝ E z))
          exact hρ_lim
  let σ : ℕ → ℕ := fun n ↦ τ_seq n n
  have hσ_mono : StrictMono σ := strictMono_nat_of_lt_succ fun n ↦ by
    obtain ⟨ρ, hρ_mono, hρ_eq⟩ := (hτ_spec (n + 1)).2.1 ⟨n, Nat.lt_succ_self n⟩
    have h_lt : n < ρ (n + 1) := lt_of_le_of_lt (hρ_mono.id_le n) (hρ_mono (Nat.lt_succ_self n))
    simpa [σ, hρ_eq] using (hτ_spec n).1 h_lt
  have h_atom_weak : ∀ k : ℕ, ∃ z : E,
      Tendsto (fun n ↦ toWeakSpace ℝ E (atom_int k (σ n))) atTop (𝓝 (toWeakSpace ℝ E z)) :=
    fun k ↦ by
      obtain ⟨z, hz⟩ := (hτ_spec k).2.2
      let φ : ℕ → ℕ := fun m ↦
        (Classical.choose ((hτ_spec (m + k + 1)).2.1 ⟨k, by omega⟩)) (m + k + 1)
      have hφ_eq : ∀ m, τ_seq k (φ m) = σ (m + k + 1) := fun m ↦ by
        have hspec := (Classical.choose_spec ((hτ_spec (m + k + 1)).2.1 ⟨k, by omega⟩)).2
        exact (congrFun hspec (m + k + 1)).symm
      have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun m ↦
        (hτ_spec k).1.lt_iff_lt.mp (by rw [hφ_eq m, hφ_eq (m + 1)]; exact hσ_mono (by omega))
      refine ⟨z, (tendsto_add_atTop_iff_nat (k + 1)).mp ?_⟩
      simpa only [Function.comp_def, ← Nat.add_assoc, hφ_eq] using hz.comp hφ_mono.tendsto_atTop
  have hm₀_atom : ∀ N mask, MeasurableSet[m₀] (cylinderAtom P N mask) := fun N mask ↦
    @cylinderAtom_measurableSet Ω P m₀
      (fun m ↦ @MeasurableSpace.measurableSet_generateFrom Ω (Set.range P)
        (P m) (Set.mem_range_self m)) N mask
  have hm₀_atom_amb : ∀ N mask, MeasurableSet[mΩ] (cylinderAtom P N mask) := fun N mask ↦
    hm₀ _ (hm₀_atom N mask)
  have hex_set_lim : ∀ (M : ℕ) (S : Set Ω), MeasurableSet[m₀] S → ∃ z : E,
      Tendsto (fun n ↦ toWeakSpace ℝ E (∫ ω in S, f_trunc M (σ n) ω ∂μ)) atTop
        (𝓝 (toWeakSpace ℝ E z)) := fun M S hS ↦ by
    refine tendsto_toWeakSpace_of_cauchy_dual hE fun Λ ↦ ?_
    rw [Metric.cauchySeq_iff]; intro ε hε
    let η : ℝ := ε / (3 * (‖Λ‖ + 1))
    have hη_pos : 0 < η := div_pos hε (by positivity)
    obtain ⟨N, M_set, hM_le⟩ :=
      @exists_cylinderAtom_union_symmDiff_le Ω mΩ μ _ P hP_meas S hS
        (η / ((M : ℝ) + 1))
        (div_pos hη_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg M) zero_lt_one))
    let A : Set Ω := ⋃ mask ∈ M_set, cylinderAtom P N mask
    have hA_meas : MeasurableSet[mΩ] A :=
      MeasurableSet.biUnion M_set.countable_toSet fun mask _ ↦ hm₀_atom_amb N mask
    have h_int_A_eq : ∀ n, ∫ ω in A, f_trunc M (σ n) ω ∂μ =
        ∑ mask ∈ M_set, ∫ ω in cylinderAtom P N mask, f_trunc M (σ n) ω ∂μ := fun n ↦
      integral_biUnion_finset M_set (fun mask _ ↦ hm₀_atom_amb N mask)
        ((cylinderAtom_pairwise_disjoint P N).set_pairwise _)
        (fun mask _ ↦ hf_trunc_intOn M (σ n) _)
    have hA_cauchy : CauchySeq (fun n ↦ Λ (∫ ω in A, f_trunc M (σ n) ω ∂μ)) := by
      have h_eq : (fun n ↦ Λ (∫ ω in A, f_trunc M (σ n) ω ∂μ)) =
          fun n ↦ ∑ mask ∈ M_set, Λ (∫ ω in cylinderAtom P N mask, f_trunc M (σ n) ω ∂μ) :=
        funext fun n ↦ by rw [h_int_A_eq n, map_sum]
      rw [h_eq]
      have h_each : ∀ mask : Fin N → Bool, ∃ r : ℝ,
          Tendsto (fun n ↦ Λ (∫ ω in cylinderAtom P N mask, f_trunc M (σ n) ω ∂μ))
            atTop (𝓝 r) := fun mask ↦ by
        obtain ⟨k, hk⟩ := hidx_surj (M, ⟨N, mask⟩)
        obtain ⟨z, hz⟩ := h_atom_weak k
        refine ⟨Λ z, ?_⟩
        have hk_eq : ∀ n, ∫ ω in cylinderAtom P N mask, f_trunc M (σ n) ω ∂μ = atom_int k (σ n) :=
          fun n ↦ by dsimp [atom_int]; rw [hk]
        simpa only [hk_eq] using TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hz Λ
      choose r_lim hr_lim using h_each
      exact (tendsto_finset_sum_nhds M_set (a := r_lim) fun mask _ ↦ hr_lim mask).cauchySeq
    have h_diff_le : ∀ n,
        |Λ (∫ ω in S, f_trunc M (σ n) ω ∂μ) - Λ (∫ ω in A, f_trunc M (σ n) ω ∂μ)| < ε / 3 :=
      fun n ↦ by
        have h_sub : (∫ ω in S, f_trunc M (σ n) ω ∂μ) - (∫ ω in A, f_trunc M (σ n) ω ∂μ) =
            (∫ ω in S \ A, f_trunc M (σ n) ω ∂μ) - (∫ ω in A \ S, f_trunc M (σ n) ω ∂μ) := by
          have h1 := setIntegral_union (s := S ∩ A) (t := S \ A)
            (Set.disjoint_left.mpr fun _ ⟨_, hA⟩ ⟨_, hnA⟩ ↦ hnA hA)
            ((hm₀ S hS).diff hA_meas) (hf_trunc_intOn M (σ n) _) (hf_trunc_intOn M (σ n) _)
          have h2 := setIntegral_union (s := A ∩ S) (t := A \ S)
            (Set.disjoint_left.mpr fun _ ⟨_, hS'⟩ ⟨_, hnS⟩ ↦ hnS hS')
            (hA_meas.diff (hm₀ S hS)) (hf_trunc_intOn M (σ n) _) (hf_trunc_intOn M (σ n) _)
          rw [Set.inter_union_sdiff] at h1; rw [Set.inter_union_sdiff, inter_comm A S] at h2
          rw [h1, h2]; abel
        have h_norm_piece : ∀ T : Set Ω,
            ‖∫ ω in T, f_trunc M (σ n) ω ∂μ‖ ≤ (M : ℝ) * (μ T).toReal := fun T ↦ by
          calc ‖∫ ω in T, f_trunc M (σ n) ω ∂μ‖
            _ ≤ ∫ ω in T, ‖f_trunc M (σ n) ω‖ ∂μ := norm_integral_le_integral_norm _
            _ ≤ ∫ _ in T, (M : ℝ) ∂μ :=
                setIntegral_mono_ae (hf_trunc_intOn M (σ n) T).norm
                  (integrableOn_const (hs := measure_ne_top μ T))
                  (Eventually.of_forall (hf_trunc_norm M (σ n)))
            _ = (M : ℝ) * (μ T).toReal := by simp [Measure.real, mul_comm]
        have h_norm_diff :
            ‖(∫ ω in S, f_trunc M (σ n) ω ∂μ) - (∫ ω in A, f_trunc M (σ n) ω ∂μ)‖ ≤ η := by
          rw [h_sub]
          calc ‖(∫ ω in S \ A, f_trunc M (σ n) ω ∂μ) - (∫ ω in A \ S, f_trunc M (σ n) ω ∂μ)‖
            _ ≤ ‖∫ ω in S \ A, f_trunc M (σ n) ω ∂μ‖ +
                  ‖∫ ω in A \ S, f_trunc M (σ n) ω ∂μ‖ := norm_sub_le _ _
            _ ≤ (M : ℝ) * (μ (S \ A)).toReal + (M : ℝ) * (μ (A \ S)).toReal :=
                add_le_add (h_norm_piece _) (h_norm_piece _)
            _ = (M : ℝ) * (μ (symmDiff S A)).toReal := by
                rw [Set.symmDiff_def,
                  measure_union disjoint_sdiff_sdiff (hA_meas.diff (hm₀ S hS)),
                  ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _), mul_add]
            _ ≤ (M : ℝ) * (η / (M + 1 : ℝ)) :=
                mul_le_mul_of_nonneg_left hM_le (Nat.cast_nonneg M)
            _ = η * ((M : ℝ) / (M + 1 : ℝ)) := by ring
            _ ≤ η * 1 := mul_le_mul_of_nonneg_left
                ((div_le_one (by positivity)).mpr (by linarith)) hη_pos.le
            _ = η := mul_one _
        calc |Λ (∫ ω in S, f_trunc M (σ n) ω ∂μ) - Λ (∫ ω in A, f_trunc M (σ n) ω ∂μ)|
          _ = ‖Λ ((∫ ω in S, f_trunc M (σ n) ω ∂μ) -
              (∫ ω in A, f_trunc M (σ n) ω ∂μ))‖ := by
              rw [← map_sub, Real.norm_eq_abs]
          _ ≤ ‖Λ‖ * ‖(∫ ω in S, f_trunc M (σ n) ω ∂μ) -
              (∫ ω in A, f_trunc M (σ n) ω ∂μ)‖ :=
              Λ.le_opNorm _
          _ ≤ ‖Λ‖ * η := mul_le_mul_of_nonneg_left h_norm_diff (norm_nonneg Λ)
          _ = (ε / 3) * (‖Λ‖ / (‖Λ‖ + 1)) := by dsimp [η]; field_simp
          _ < (ε / 3) * 1 := mul_lt_mul_of_pos_left
              ((div_lt_one (by positivity)).mpr (by linarith)) (by positivity)
          _ = ε / 3 := mul_one _
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hA_cauchy (ε / 3) (by positivity)
    refine ⟨N₀, fun n hn m hm ↦ ?_⟩
    simp_rw [Real.dist_eq] at hN₀; rw [Real.dist_eq]
    have h1 := h_diff_le n; have h2 := h_diff_le m; have h3 := hN₀ n hn m hm
    have h_tri : |Λ (∫ ω in S, f_trunc M (σ n) ω ∂μ) - Λ (∫ ω in S, f_trunc M (σ m) ω ∂μ)| ≤
        |Λ (∫ ω in S, f_trunc M (σ n) ω ∂μ) - Λ (∫ ω in A, f_trunc M (σ n) ω ∂μ)| +
        |Λ (∫ ω in A, f_trunc M (σ n) ω ∂μ) - Λ (∫ ω in A, f_trunc M (σ m) ω ∂μ)| +
        |Λ (∫ ω in A, f_trunc M (σ m) ω ∂μ) - Λ (∫ ω in S, f_trunc M (σ m) ω ∂μ)| :=
      (abs_sub_le _ (Λ (∫ ω in A, f_trunc M (σ m) ω ∂μ)) _).trans
        (add_le_add_left (abs_sub_le _ _ _) _)
    rw [abs_sub_comm (Λ (∫ ω in A, f_trunc M (σ m) ω ∂μ))] at h_tri
    linarith
  let μ₀ : @Measure Ω m₀ := μ.trim hm₀
  have hμ₀_fin : @IsFiniteMeasure Ω m₀ μ₀ :=
    ⟨by rw [trim_measurableSet_eq hm₀ MeasurableSet.univ]; exact measure_lt_top μ univ⟩
  have h_norm_le_of_weak_lim : ∀ {u_seq : ℕ → E} {z : E} {B : ℝ},
      Tendsto (fun n ↦ toWeakSpace ℝ E (u_seq n)) atTop (𝓝 (toWeakSpace ℝ E z)) →
      (∀ n, ‖u_seq n‖ ≤ B) → ‖z‖ ≤ B := fun {u_seq z B} h_lim h_ub ↦ by
    by_cases hz : ‖z‖ = 0
    · exact hz.symm ▸ le_trans (norm_nonneg (u_seq 0)) (h_ub 0)
    · obtain ⟨Λ, hΛ_norm, hΛ_val⟩ := exists_dual_vector ℝ z hz
      have hΛz : Λ z = ‖z‖ := by simpa using hΛ_val
      rw [← hΛz]
      refine le_of_tendsto'
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp h_lim Λ) fun n ↦ ?_
      exact (Real.le_norm_self _).trans ((Λ.le_opNorm _).trans
        (((mul_le_mul_of_nonneg_right hΛ_norm.le (norm_nonneg _)).trans_eq (one_mul _)).trans
          (h_ub n)))
  classical
  let ν_val : ℕ → Set Ω → E := fun M S ↦
    if hS : MeasurableSet[m₀] S then (hex_set_lim M S hS).choose else 0
  have hν_lim : ∀ M S (hS : MeasurableSet[m₀] S),
      Tendsto (fun n ↦ toWeakSpace ℝ E (∫ ω in S, f_trunc M (σ n) ω ∂μ)) atTop
        (𝓝 (toWeakSpace ℝ E (ν_val M S))) := fun M S hS ↦ by
    simp only [ν_val, hS, ↓reduceDIte]; exact (hex_set_lim M S hS).choose_spec
  have hν_bound : ∀ M S, MeasurableSet[m₀] S →
      ‖ν_val M S‖ ≤ (M : ℝ) * (μ₀ S).toReal := fun M S hS ↦ by
    rw [trim_measurableSet_eq hm₀ hS]
    refine h_norm_le_of_weak_lim (hν_lim M S hS) fun n ↦ ?_
    calc ‖∫ ω in S, f_trunc M (σ n) ω ∂μ‖
      _ ≤ ∫ ω in S, ‖f_trunc M (σ n) ω‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in S, (M : ℝ) ∂μ :=
          setIntegral_mono_ae (hf_trunc_intOn M (σ n) S).norm
            (integrableOn_const (hs := measure_ne_top μ S))
            (Eventually.of_forall (hf_trunc_norm M (σ n)))
      _ = (M : ℝ) * (μ S).toReal := by simp [Measure.real, mul_comm]
  let ν_M : ℕ → @VectorMeasure Ω m₀ E _ _ := fun M ↦
    { measureOf' := ν_val M
      empty' := by
        have h0 : Tendsto (fun _ : ℕ ↦ toWeakSpace ℝ E (0 : E)) atTop
            (𝓝 (toWeakSpace ℝ E (ν_val M ∅))) := by simpa using hν_lim M ∅ MeasurableSet.empty
        exact (toWeakSpace ℝ E).injective (tendsto_nhds_unique h0 tendsto_const_nhds)
      not_measurable' := fun _ hS ↦ dite_eq_right hS
      m_iUnion' := fun A hA hdisj ↦ by
        let U : Set Ω := ⋃ i, A i
        have hU : MeasurableSet[m₀] U := MeasurableSet.iUnion hA
        let T : ℕ → Set Ω := fun N ↦ ⋃ i ∈ Finset.range N, A i
        have hT_meas : ∀ N, MeasurableSet[m₀] (T N) := fun N ↦
          MeasurableSet.biUnion (Finset.range N).countable_toSet fun i _ ↦ hA i
        have hT_sum : ∀ N, ν_val M (T N) = ∑ i ∈ Finset.range N, ν_val M (A i) := fun N ↦ by
          have h_rhs : Tendsto (fun n ↦ toWeakSpace ℝ E (∫ ω in T N, f_trunc M (σ n) ω ∂μ)) atTop
              (𝓝 (toWeakSpace ℝ E (∑ i ∈ Finset.range N, ν_val M (A i)))) := by
            have h_eq : (fun n ↦ toWeakSpace ℝ E (∫ ω in T N, f_trunc M (σ n) ω ∂μ)) =
                fun n ↦ ∑ i ∈ Finset.range N,
                  toWeakSpace ℝ E (∫ ω in A i, f_trunc M (σ n) ω ∂μ) :=
              funext fun n ↦ by
                dsimp only [T]
                rw [integral_biUnion_finset (Finset.range N) (fun i _ ↦ hm₀ (A i) (hA i))
                  (hdisj.set_pairwise _) (fun i _ ↦ hf_trunc_intOn M (σ n) _), map_sum]
            rw [h_eq, map_sum]
            exact tendsto_finset_sum_nhds (Finset.range N) fun i _ ↦ hν_lim M (A i) (hA i)
          exact (toWeakSpace ℝ E).injective
            (tendsto_nhds_unique (hν_lim M (T N) (hT_meas N)) h_rhs)
        have h_tail_norm : ∀ N, ‖ν_val M U - ν_val M (T N)‖ ≤ (M : ℝ) * (μ (U \ T N)).toReal :=
          fun N ↦ by
            have h_lim_sub : Tendsto
                (fun n ↦ toWeakSpace ℝ E (∫ ω in U \ T N, f_trunc M (σ n) ω ∂μ)) atTop
                (𝓝 (toWeakSpace ℝ E (ν_val M U - ν_val M (T N)))) := by
              have h_eq : (fun n ↦ toWeakSpace ℝ E (∫ ω in U \ T N, f_trunc M (σ n) ω ∂μ)) =
                  fun n ↦ toWeakSpace ℝ E (∫ ω in U, f_trunc M (σ n) ω ∂μ) -
                    toWeakSpace ℝ E (∫ ω in T N, f_trunc M (σ n) ω ∂μ) := funext fun n ↦ by
                dsimp only [T]
                rw [← map_sub, ← setIntegral_sdiff (hm₀ (T N) (hT_meas N))
                  (hf_trunc_intOn M (σ n) U) (Set.iUnion₂_subset fun i _ ↦ Set.subset_iUnion A i)]
              rw [h_eq, map_sub]; exact (hν_lim M U hU).sub (hν_lim M (T N) (hT_meas N))
            refine h_norm_le_of_weak_lim h_lim_sub fun n ↦ ?_
            calc ‖∫ ω in U \ T N, f_trunc M (σ n) ω ∂μ‖
              _ ≤ ∫ ω in U \ T N, ‖f_trunc M (σ n) ω‖ ∂μ := norm_integral_le_integral_norm _
              _ ≤ ∫ _ in U \ T N, (M : ℝ) ∂μ :=
                  setIntegral_mono_ae (hf_trunc_intOn M (σ n) _).norm
                    (integrableOn_const (hs := measure_ne_top μ _))
                    (Eventually.of_forall (hf_trunc_norm M (σ n)))
              _ = (M : ℝ) * (μ (U \ T N)).toReal := by simp [Measure.real, mul_comm]
        have h_lim_U : Tendsto (fun N ↦ ∑ i ∈ Finset.range N, ν_val M (A i)) atTop
            (𝓝 (ν_val M U)) := by
          simp_rw [← hT_sum]; rw [tendsto_iff_norm_sub_tendsto_zero]
          have h_meas_lim : Tendsto (fun N ↦ (M : ℝ) * (μ (U \ T N)).toReal) atTop (𝓝 0) := by
            have h1 : Tendsto (fun N ↦ μ (U \ T N)) atTop (𝓝 0) := by
              have hsub : ∀ N, T N ⊆ U :=
                fun N ↦ Set.iUnion₂_subset fun i _ ↦ Set.subset_iUnion A i
              have heq : ∀ N, μ (U \ T N) = μ U - μ (T N) := fun N ↦
                measure_sdiff (hsub N) (hm₀ (T N) (hT_meas N)).nullMeasurableSet
                  (measure_ne_top μ _)
              have hTU : ⋃ N, T N = U := by
                ext ω; simp only [T, U, Set.mem_iUnion, Finset.mem_range]
                exact ⟨fun ⟨_, i, _, hω⟩ ↦ ⟨i, hω⟩,
                  fun ⟨i, hω⟩ ↦ ⟨i + 1, i, Nat.lt_succ_self i, hω⟩⟩
              simp_rw [heq, ← tsub_self (μ U)]
              have h_mon := tendsto_measure_iUnion_atTop (μ := μ) (s := T) fun _ _ hN ↦
                Set.biUnion_subset_biUnion_left (Finset.coe_subset.mpr (Finset.range_mono hN))
              exact ENNReal.Tendsto.sub tendsto_const_nhds (hTU ▸ h_mon)
                (.inl (measure_ne_top μ _))
            simpa using tendsto_const_nhds.mul
              ((ENNReal.continuousAt_toReal (by simp)).tendsto.comp h1)
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_meas_lim
            (fun _ ↦ norm_nonneg _) (fun N ↦ (norm_sub_rev _ _).trans_le (h_tail_norm N))
        have h_summ_norm : Summable (fun i ↦ ‖ν_val M (A i)‖) := by
          have h_tsum_ne : (∑' i, μ₀ (A i)) ≠ ∞ := by
            rw [← MeasureTheory.measure_iUnion hdisj hA]; exact measure_ne_top μ₀ _
          exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
            (fun i ↦ hν_bound M (A i) (hA i)) ((ENNReal.summable_toReal h_tsum_ne).mul_left _)
        have h_summ : Summable (fun i ↦ ν_val M (A i)) := h_summ_norm.of_norm
        rw [tendsto_nhds_unique h_lim_U h_summ.hasSum.tendsto_sum_nat]; exact h_summ.hasSum }
  choose g_raw hg_raw_meas hg_raw_bound hg_raw_int using fun M : ℕ ↦
    @exists_stronglyMeasurable_radonNikodym_of_le Ω E m₀ μ₀ hμ₀_fin _ _ hE
      (M : ℝ) (Nat.cast_nonneg M) (ν_M M) (hν_bound M)
  obtain ⟨g, hg_weak⟩ := @exists_weak_subseq_of_radonNikodym_trunc Ω E mΩ μ _ _ _ hE u f hf_ae
    m₀ hm₀ f_trunc hf_trunc_m₀ hf_trunc_norm hf_trunc_tail σ ν_val hν_lim
    g_raw hg_raw_meas hg_raw_bound fun M S hS ↦ by
      rw [← integral_indicator (hm₀ S hS), integral_trim hm₀ ((hg_raw_meas M).indicator hS),
        integral_indicator (mX := m₀) hS]; exact hg_raw_int M S hS
  exact ⟨g, σ, hσ_mono, hg_weak⟩

end WeakSeqCompact

end MeasureTheory.Lp

end
