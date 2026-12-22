module

public import PaperLib.NumericalAnalysis.TimeIntegration.RKCQWeights
public import PaperLib.NumericalAnalysis.TimeIntegration.ButcherOrderExtra

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Runge–Kutta Convolution Quadrature Stability, Spectral Inclusion, and Rank-One Splitting

Develops stability-function asymptotics, exponential-circle spectral inclusion, exact rank-one
spectral splitting of `ButcherTableau.rkcqSymbol`, and classical/stage-order defect bounds for
Runge–Kutta convolution quadrature under standard Lean axioms.

## References

* Khaled Hariz, Sina Ober-Blöbaum, Fernando Jimenez, *On Runge-Kutta convolution quadrature
  based fractional variational integrators*, arXiv:2510.11082 (2025) (source licensed under CC
  BY 4.0).
-/

open Complex Metric Set Filter Topology
open scoped Real Matrix Matrix.Norms.Operator

public section

open ButcherTableau

namespace PaperLib.ButcherTableau
private abbrev CMat (s : ℕ) := Matrix (Fin s) (Fin s) ℂ
private abbrev CVec (s : ℕ) := Fin s → ℂ

/-! ### 0. Internal Matrix, Spectral, and Analytic-Extension Helpers -/

section InternalHelpers
variable {s : ℕ} {T : ButcherTableau s}
private lemma mul_inv_of_det {M : CMat s} (h : M.det ≠ 0) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr h)
private lemma inv_mul_of_det {M : CMat s} (h : M.det ≠ 0) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr h)
private lemma continuousAt_inv_of_det {M : CMat s} (h : M.det ≠ 0) : ContinuousAt Inv.inv M :=
  continuousAt_matrix_inv M (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ h)
private lemma mul_norm_le {A B : CMat s} {a b : ℝ} (hA : ‖A‖ ≤ a) (hB : ‖B‖ ≤ b) :
    ‖A * B‖ ≤ a * b :=
  (norm_mul_le A B).trans (mul_le_mul hA hB (norm_nonneg _) ((norm_nonneg A).trans hA))
private lemma mulVec_norm_le {M : CMat s} {v : CVec s} {a b : ℝ} (hM : ‖M‖ ≤ a) (hv : ‖v‖ ≤ b) :
    ‖M *ᵥ v‖ ≤ a * b :=
  (Matrix.linfty_opNorm_mulVec M v).trans
    (mul_le_mul hM hv (norm_nonneg _) ((norm_nonneg M).trans hM))
private lemma isUnit_complexMatrix_det (hA : IsUnit T.matrix.det) : IsUnit T.complexMatrix.det := by
  have hmap : T.complexMatrix = ofRealHom.mapMatrix T.matrix := rfl
  rw [hmap, ← RingHom.map_det]; exact hA.map ofRealHom
private lemma dotProduct_complexWeights_inv (hA : IsUnit T.matrix.det) :
    T.complexWeights ⬝ᵥ (T.complexMatrix⁻¹ *ᵥ (1 : CVec s)) = 1 - (T.stabilityAtInfinity : ℂ) := by
  have hinv : T.complexMatrix⁻¹ = T.matrix⁻¹.map ofRealHom := Matrix.inv_eq_right_inv (by
    have hmap : T.complexMatrix = T.matrix.map ofRealHom := rfl
    rw [hmap, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hA]; simp)
  rw [hinv, stabilityAtInfinity_def,
    show (T.matrix⁻¹.map ofRealHom) *ᵥ (1 : CVec s) =
      fun i ↦ ((T.matrix⁻¹ *ᵥ (1 : Fin s → ℝ)) i : ℂ) by ext i; simp [Matrix.mulVec, dotProduct],
    show T.complexWeights ⬝ᵥ (fun i ↦ ((T.matrix⁻¹ *ᵥ (1 : Fin s → ℝ)) i : ℂ)) =
      ((T.weights ⬝ᵥ (T.matrix⁻¹ *ᵥ (1 : Fin s → ℝ)) : ℝ) : ℂ) by
      simp [dotProduct, complexWeights_apply]]
  push_cast; ring
private lemma sum_smul_mulVec {ι : Type*} (S : Finset ι) (f : ι → ℂ) (M : ι → CMat s) (v : CVec s) :
    (∑ j ∈ S, f j • M j) *ᵥ v = ∑ j ∈ S, f j • (M j *ᵥ v) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma vecMulVec_mulVec (v u w : CVec s) : Matrix.vecMulVec v u *ᵥ w = (u ⬝ᵥ w) • v := by
  ext i; simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma norm_dotProduct_le (u v : CVec s) : ‖u ⬝ᵥ v‖ ≤ (∑ i : Fin s, ‖u i‖) * ‖v‖ :=
  ((norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ ↦ by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (norm_nonneg _)).trans_eq
    (Finset.sum_mul _ _ _).symm
private lemma norm_dot_mulVec_le (u : CVec s) (M : CMat s) (v : CVec s) :
    ‖u ⬝ᵥ (M *ᵥ v)‖ ≤ (∑ i : Fin s, ‖u i‖) * (‖M‖ * ‖v‖) :=
  (norm_dotProduct_le _ _).trans (mul_le_mul_of_nonneg_left (Matrix.linfty_opNorm_mulVec M v)
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
private lemma det_sub_eq_zero_iff_mem_spectrum (M : CMat s) (μ : ℂ) :
    (μ • (1 : CMat s) - M).det = 0 ↔ μ ∈ spectrum ℂ M := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Algebra.algebraMap_eq_smul_one]
private lemma eventually_ne_zero_cobounded : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, z ≠ 0 := by
  filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with z hz h0; subst h0; norm_num at hz
private lemma exists_norm_gt_of_eventually_cobounded {P : ℂ → Prop}
    (h : ∀ᶠ z in Bornology.cobounded ℂ, P z) : ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, M < ‖z‖ → P z := by
  obtain ⟨r, hr⟩ := (isCobounded_iff_closedBall_compl_subset (0 : ℂ)).mp h
  refine ⟨max r 0 + 1, by positivity, fun z hz ↦ hr ?_⟩
  simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le]; linarith [le_max_left r 0]
private lemma exists_min_re_pos_of_isCompact {Z : Set ℂ} (hZ : IsCompact Z)
    (hpos : ∀ μ ∈ Z, 0 < μ.re) : ∃ δ : ℝ, 0 < δ ∧ ∀ μ ∈ Z, δ < μ.re := by
  by_cases hE : Z = ∅
  · exact ⟨1, zero_lt_one, fun μ hμ ↦ False.elim (by rw [hE] at hμ; exact hμ)⟩
  · obtain ⟨μ₀, hμ₀, hmin⟩ :=
      hZ.exists_isMinOn (ne_empty_iff_nonempty.mp hE) continuous_re.continuousOn
    exact ⟨μ₀.re / 2, half_pos (hpos μ₀ hμ₀), fun μ hμ ↦ by
      have : μ₀.re ≤ μ.re := hmin hμ; linarith [hpos μ₀ hμ₀]⟩
private lemma exists_radialSeq_tendsto {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    ∃ seq : ℕ → ℂ, (∀ n, ‖seq n‖ < 1) ∧ Tendsto seq atTop (𝓝 ζ) := by
  refine ⟨fun n ↦ (((n : ℝ) + 1) / ((n : ℝ) + 2) : ℝ) • ζ, fun n ↦ ?_, ?_⟩
  · have hnn : 0 ≤ ((n : ℝ) + 1) / ((n : ℝ) + 2) := by positivity
    have hlt : ((n : ℝ) + 1) / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    rw [norm_smul, Real.norm_of_nonneg hnn]
    exact (mul_le_mul_of_nonneg_left hζ hnn).trans_lt (by linarith)
  · have hr : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)) atTop (𝓝 (1 : ℝ)) := by
      have heq : (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)) = fun n : ℕ ↦ 1 - ((n : ℝ) + 2)⁻¹ := by
        ext n; have hne : (n : ℝ) + 2 ≠ 0 := by positivity
        field_simp [hne]; ring
      rw [heq]; simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
    simpa using hr.smul_const ζ
private noncomputable def rkcqSymbolExt (T : ButcherTableau s) (ζ : ℂ) : CMat s :=
  T.complexMatrix⁻¹ - (ζ / (1 - ζ * (T.stabilityAtInfinity : ℂ))) •
    (T.complexMatrix⁻¹ * Matrix.vecMulVec (fun _ ↦ 1) T.complexWeights * T.complexMatrix⁻¹)
private lemma one_sub_mul_stabilityAtInfinity_ne_zero {ζ : ℂ}
    (hζ : ‖ζ‖ * ‖T.stabilityAtInfinity‖ < 1) : 1 - ζ * (T.stabilityAtInfinity : ℂ) ≠ 0 :=
  fun h0 ↦ by
    have hlt : ‖ζ * (T.stabilityAtInfinity : ℂ)‖ < 1 := by simpa [norm_mul, norm_real] using hζ
    rw [show ζ * (T.stabilityAtInfinity : ℂ) = 1 by linear_combination -h0, norm_one] at hlt
    exact lt_irrefl 1 hlt
private lemma continuousOn_rkcqSymbolExt (T : ButcherTableau s) {S : Set ℂ}
    (hS : ∀ ζ ∈ S, 1 - ζ * (T.stabilityAtInfinity : ℂ) ≠ 0) : ContinuousOn (rkcqSymbolExt T) S :=
  continuousOn_const.sub ((continuousOn_id.div
    (continuousOn_const.sub (continuousOn_id.mul continuousOn_const)) hS).smul continuousOn_const)
private lemma continuousOn_det_sub {K : Set ℂ} {M₀ : ℝ} {F : ℂ → CMat s} (hF : ContinuousOn F K) :
    ContinuousOn (fun q : ℂ × ℂ ↦ (q.2 • (1 : CMat s) - F q.1).det) (K ×ˢ closedBall (0 : ℂ) M₀) :=
  continuousOn_iff_continuous_domRestrict.mpr <| Continuous.matrix_det <|
    continuousOn_iff_continuous_domRestrict.mp <| (continuousOn_snd.smul continuousOn_const).sub
      (hF.comp continuousOn_fst (fun _ hq ↦ hq.1 : MapsTo Prod.fst (K ×ˢ closedBall (0 : ℂ) M₀) K))
private lemma rkcqSymbol_eq_rkcqSymbolExt_of_le_one (hA : IsUnit T.matrix.det)
    (hinf : ‖T.stabilityAtInfinity‖ < 1) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) (hζ1 : ζ ≠ 1) :
    T.rkcqSymbol ζ = rkcqSymbolExt T ζ := by
  have h1ζ : (1 : ℂ) - ζ ≠ 0 := sub_ne_zero.mpr hζ1.symm
  have h1ζr : 1 - ζ * (T.stabilityAtInfinity : ℂ) ≠ 0 :=
    one_sub_mul_stabilityAtInfinity_ne_zero (by nlinarith [norm_nonneg T.stabilityAtInfinity])
  have hpdet : (T.rkcqPencil ζ).det ≠ 0 := by
    rw [det_rkcqPencil_eq T hA hζ1]
    exact div_ne_zero (mul_ne_zero (isUnit_complexMatrix_det hA).ne_zero h1ζr) h1ζ
  have hcs : ContinuousAt T.rkcqSymbol ζ := by
    rw [funext (rkcqSymbol_def T)]
    exact (continuousAt_inv_of_det hpdet).comp ((funext (rkcqPencil_def T)) ▸
      continuousAt_const.add ((continuousAt_id.div (continuousAt_const.sub continuousAt_id)
        h1ζ).smul continuousAt_const))
  have hce : ContinuousAt (rkcqSymbolExt T) ζ := continuousAt_const.sub ((continuousAt_id.div
    (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)) h1ζr).smul continuousAt_const)
  obtain ⟨seq, hlt, hlim⟩ := exists_radialSeq_tendsto hζ
  have h1 := hcs.tendsto.comp hlim
  rw [show T.rkcqSymbol ∘ seq = rkcqSymbolExt T ∘ seq from
    funext fun n ↦ rkcqSymbol_eq_shermanMorrison hA hinf (hlt n)] at h1
  exact tendsto_nhds_unique h1 (hce.tendsto.comp hlim)
private lemma det_sub_smul_rkcqSymbolExt_mul_eq (hA : IsUnit T.matrix.det)
    (hinf : ‖T.stabilityAtInfinity‖ < 1) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1)
    {μ : ℂ} (hμ : (T.stabilityPencil μ).det ≠ 0) :
    (μ • (1 : CMat s) - rkcqSymbolExt T ζ).det * T.complexMatrix.det *
        (1 - ζ * (T.stabilityAtInfinity : ℂ)) =
      (-1 : ℂ) ^ s * (T.stabilityPencil μ).det * (1 - ζ * T.stabilityFunction μ) := by
  let f : ℂ → ℂ := fun w ↦ (μ • (1 : CMat s) - rkcqSymbolExt T w).det * T.complexMatrix.det *
      (1 - w * (T.stabilityAtInfinity : ℂ))
  let g : ℂ → ℂ := fun w ↦
    (-1 : ℂ) ^ s * (T.stabilityPencil μ).det * (1 - w * T.stabilityFunction μ)
  have hlt : ∀ w : ℂ, ‖w‖ < 1 → f w = g w := fun w hw ↦ by
    have hw1 : w ≠ 1 := fun h ↦ by rw [h, norm_one] at hw; exact lt_irrefl 1 hw
    have hdet := det_sub_smul_rkcqSymbol_mul_eq hA hinf hw hμ
    rw [rkcqSymbol_eq_shermanMorrison hA hinf hw, det_rkcqPencil_eq T hA hw1] at hdet
    simpa [f, mul_assoc] using (div_left_inj₀ (sub_ne_zero.mpr hw1.symm)).mp
      (by simpa [rkcqSymbolExt, g, mul_div_assoc] using hdet : (μ • (1 : CMat s) -
        rkcqSymbolExt T w).det * (T.complexMatrix.det * (1 - w * (T.stabilityAtInfinity : ℂ))) /
        (1 - w) = g w / (1 - w))
  have hf_c : ContinuousOn f (closedBall (0 : ℂ) 1) :=
    (((continuousOn_det_sub (M₀ := ‖μ‖) (continuousOn_rkcqSymbolExt T fun w hw ↦
      one_sub_mul_stabilityAtInfinity_ne_zero (by
        have := mem_closedBall_zero_iff.mp hw; nlinarith [norm_nonneg T.stabilityAtInfinity]))).comp
      (continuousOn_id.prodMk continuousOn_const)
      fun w hw ↦ ⟨hw, mem_closedBall_zero_iff.mpr le_rfl⟩).mul continuousOn_const).mul
      (continuousOn_const.sub (continuousOn_id.mul continuousOn_const))
  obtain ⟨seq, hseq_lt, hseq_lim⟩ := exists_radialSeq_tendsto hζ
  have hf_lim : Tendsto (f ∘ seq) atTop (𝓝 (f ζ)) :=
    (hf_c ζ (mem_closedBall_zero_iff.mpr hζ)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
        (Eventually.of_forall fun n ↦ mem_closedBall_zero_iff.mpr (hseq_lt n).le))
  rw [show f ∘ seq = g ∘ seq from funext fun n ↦ hlt (seq n) (hseq_lt n)] at hf_lim
  exact tendsto_nhds_unique hf_lim ((continuous_const.mul
    (continuous_const.sub (continuous_id.mul continuous_const)) :
    Continuous g).continuousAt.tendsto.comp hseq_lim)
private lemma exists_spectrum_bound_of_isCompact {K : Set ℂ} {F : ℂ → CMat s} (hK : IsCompact K)
    (hF : ContinuousOn F K) : ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ ζ ∈ K, ∀ μ ∈ spectrum ℂ (F ζ), ‖μ‖ ≤ M₀ := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hF
  refine ⟨max M 0 + 1, by positivity, fun ζ hζ μ hμ ↦ ?_⟩
  exact (spectrum.norm_le_norm_of_mem hμ).trans ((hM ζ hζ).trans (by linarith [le_max_left M 0]))
private lemma exists_pos_re_of_continuousOn_spectrum {K : Set ℂ} {F : ℂ → CMat s} (hK : IsCompact K)
    (hF : ContinuousOn F K) {r : ℝ} (hpos : ∀ ζ ∈ K, ∀ μ ∈ spectrum ℂ (F ζ), r ≤ ‖μ‖ → 0 < μ.re) :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ ζ ∈ K, ∀ μ ∈ spectrum ℂ (F ζ), r ≤ ‖μ‖ → c ≤ μ.re ∧ ‖μ‖ ≤ C := by
  obtain ⟨M₀, _, hM₀⟩ := exists_spectrum_bound_of_isCompact hK hF
  set D : ℂ × ℂ → ℂ := fun q ↦ (q.2 • (1 : CMat s) - F q.1).det
  set Z : Set (ℂ × ℂ) := (K ×ˢ closedBall (0 : ℂ) M₀) ∩ D ⁻¹' {0} ∩ {q : ℂ × ℂ | r ≤ ‖q.2‖}
  have hBox : IsCompact (K ×ˢ closedBall (0 : ℂ) M₀) := hK.prod (isCompact_closedBall 0 M₀)
  have hZ_comp : IsCompact Z := hBox.of_isClosed_subset
    (((continuousOn_det_sub hF).preimage_isClosed_of_isClosed hBox.isClosed
      isClosed_singleton).inter
      (isClosed_le continuous_const (continuous_norm.comp continuous_snd)))
    (inter_subset_left.trans inter_subset_left)
  have hmemZ : ∀ ζ ∈ K, ∀ μ ∈ spectrum ℂ (F ζ), r ≤ ‖μ‖ → (ζ, μ) ∈ Z := fun ζ hζ μ hμ hr ↦
    ⟨⟨⟨hζ, mem_closedBall_zero_iff.mpr (hM₀ ζ hζ μ hμ)⟩,
      (det_sub_eq_zero_iff_mem_spectrum (F ζ) μ).mpr hμ⟩, hr⟩
  by_cases hZ_emp : Z = ∅
  · exact ⟨1, 2, zero_lt_one, by norm_num, fun ζ hζ μ hμ hr ↦
      False.elim (by have := hmemZ ζ hζ μ hμ hr; rw [hZ_emp] at this; exact this)⟩
  · obtain ⟨q₀, hq₀Z, hq₀_min⟩ := hZ_comp.exists_isMinOn (ne_empty_iff_nonempty.mp hZ_emp)
      (continuous_re.comp continuous_snd).continuousOn
    exact ⟨q₀.2.re, max M₀ (q₀.2.re + 1),
      hpos q₀.1 hq₀Z.1.1.1 q₀.2 ((det_sub_eq_zero_iff_mem_spectrum _ _).mp hq₀Z.1.2) hq₀Z.2,
      lt_of_lt_of_le (lt_add_one _) (le_max_right _ _), fun ζ hζ μ hμ hr ↦
      ⟨hq₀_min (hmemZ ζ hζ μ hμ hr), (hM₀ ζ hζ μ hμ).trans (le_max_left _ _)⟩⟩
end InternalHelpers

/-! ### 1. Tall-Bushy Butcher Tree Weights and Stability-Function Order Expansion -/

section StabilityAsymptotics
private def tallBushyTree : ℕ → ℕ → ButcherTree
  | 0, l => .node (List.replicate l .leaf)
  | j + 1, l => .node [tallBushyTree j l]
private lemma order_tallBushyTree (j l : ℕ) : (tallBushyTree j l).order = j + l + 1 := by
  induction j with
  | zero => simp [tallBushyTree, ButcherTree.order_node, ButcherTree.order_leaf]; omega
  | succ j ih => simp [tallBushyTree, ButcherTree.order_node, ih]; omega
private lemma density_tallBushyTree_mul_factorial (j l : ℕ) :
    (tallBushyTree j l).density * l.factorial = (j + l + 1).factorial := by
  induction j with
  | zero =>
    rw [show (tallBushyTree 0 l).density = l + 1 by
      simp [tallBushyTree, ButcherTree.density_node, ButcherTree.order_node,
        ButcherTree.order_leaf, ButcherTree.density_leaf]; omega, zero_add, Nat.factorial_succ]
  | succ j ih =>
    rw [show (tallBushyTree (j + 1) l).density = (j + l + 2) * (tallBushyTree j l).density by
      rw [tallBushyTree, ButcherTree.density_node, ← tallBushyTree, order_tallBushyTree]
      simp; omega, mul_assoc, ih]
    conv_rhs => rw [show j + 1 + l + 1 = (j + l + 1) + 1 by omega, Nat.factorial_succ]
private lemma elemWeight_tallBushyTree_gen {s : ℕ} {T : ButcherTableau s} (j l : ℕ)
    (h : l = 0 ∨ T.IsNodeConsistent) :
    T.elemWeight (tallBushyTree j l) = T.matrix ^ j *ᵥ fun i ↦ T.nodes i ^ l := by
  induction j with
  | zero =>
    ext i; simp only [pow_zero, Matrix.one_mulVec]
    rcases h with rfl | hnc
    · simp [tallBushyTree, elemWeight_node]
    · induction l with
      | zero => simp [tallBushyTree, elemWeight_node]
      | succ l ih =>
        simp only [tallBushyTree, List.replicate_succ, elemWeight_node, List.map_cons,
          List.prod_cons, elemWeight_leaf, mul_one] at ih ⊢
        rw [← isNodeConsistent_iff.mp hnc i, ih, pow_succ']
  | succ j ih =>
    ext i; simp only [tallBushyTree, elemWeight_node, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, ih, pow_succ']; rw [← Matrix.mulVec_mulVec]; rfl

/-- Stage order `q ≥ 1` implies node consistency `c_i = ∑_j a_{ij}`. -/
theorem isNodeConsistent_of_hasStageOrder {s q : ℕ} {T : ButcherTableau s}
    (hq : 1 ≤ q) (hstage : T.HasStageOrder q) : T.IsNodeConsistent :=
  isNodeConsistent_iff.mpr fun i ↦ by simpa using ((hasStageOrder_iff.mp hstage) i 1 le_rfl hq).symm
private lemma treeWeight_tallBushy_gen {s p : ℕ} {T : ButcherTableau s} (hord : T.IsOrder p)
    {j l : ℕ} (h : l = 0 ∨ T.IsNodeConsistent) (hjl : j + l + 1 ≤ p) :
    T.weights ⬝ᵥ (T.matrix ^ j *ᵥ fun i ↦ T.nodes i ^ l) =
      (l.factorial : ℝ) / ((j + l + 1).factorial : ℝ) := by
  have htree := hord.treeWeight_eq (τ := tallBushyTree j l) (by rw [order_tallBushyTree]; exact hjl)
  rw [treeWeight_apply, elemWeight_tallBushyTree_gen j l h] at htree
  change ∑ i : Fin s, T.weights i * (T.matrix ^ j *ᵥ fun i ↦ T.nodes i ^ l) i = _
  rw [htree, div_eq_div_iff
    (Nat.cast_ne_zero.mpr (by have := ButcherTree.density_pos (tallBushyTree j l); omega))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_mul, mul_comm]
  exact_mod_cast (density_tallBushyTree_mul_factorial j l).symm

/-- Tall-bushy Butcher tree weight identity: under classical order `p` and node consistency,
`bᵀ A^j c^l = l! / (j + l + 1)!` whenever `j + l + 1 ≤ p`. -/
theorem treeWeight_tallBushy {s p : ℕ} {T : ButcherTableau s} (hord : T.IsOrder p)
    (hnc : T.IsNodeConsistent) {j l : ℕ} (hjl : j + l + 1 ≤ p) :
    dotProduct T.weights (T.matrix ^ j *ᵥ fun i ↦ T.nodes i ^ l) =
      (l.factorial : ℝ) / ((j + l + 1).factorial : ℝ) :=
  treeWeight_tallBushy_gen hord (Or.inr hnc) hjl
private lemma treeWeight_tall {s p : ℕ} {T : ButcherTableau s} (hord : T.IsOrder p)
    {j : ℕ} (hj : j + 1 ≤ p) :
    T.weights ⬝ᵥ (T.matrix ^ j *ᵥ (1 : Fin s → ℝ)) = 1 / ((j + 1).factorial : ℝ) := by
  rw [show (1 : Fin s → ℝ) = fun i ↦ T.nodes i ^ 0 by ext; simp]
  simpa using treeWeight_tallBushy_gen hord (j := j) (l := 0) (Or.inl rfl) (by omega)
private lemma dotProduct_complexWeights_pow_mulVec {s : ℕ} (T : ButcherTableau s) (j : ℕ)
    (v : Fin s → ℝ) :
    T.complexWeights ⬝ᵥ (T.complexMatrix ^ j *ᵥ (fun i ↦ (v i : ℂ))) =
      ((T.weights ⬝ᵥ (T.matrix ^ j *ᵥ v) : ℝ) : ℂ) := by
  have hpow : T.complexMatrix ^ j = (T.matrix ^ j).map ofRealHom := by
    have hmap : T.complexMatrix = ofRealHom.mapMatrix T.matrix := rfl; rw [hmap, ← map_pow]; rfl
  rw [show T.complexMatrix ^ j *ᵥ (fun i ↦ (v i : ℂ)) = fun i ↦ ((T.matrix ^ j *ᵥ v) i : ℂ) by
    rw [hpow]; ext i; simp [Matrix.mulVec, dotProduct]]; simp [dotProduct, complexWeights_apply]
private lemma geom_sum_stabilityPencil_inv {s : ℕ} (T : ButcherTableau s) {z : ℂ}
    (hdet : (T.stabilityPencil z).det ≠ 0) (k : ℕ) :
    (T.stabilityPencil z)⁻¹ = (∑ j ∈ Finset.range k, z ^ j • T.complexMatrix ^ j) +
        (T.stabilityPencil z)⁻¹ * (z ^ k • T.complexMatrix ^ k) := by
  set X : CMat s := z • T.complexMatrix
  have hmul : (1 - X) * (∑ j ∈ Finset.range k, X ^ j) = 1 - X ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']; abel
  have hinv_l : (T.stabilityPencil z)⁻¹ * (1 - X) = 1 := by
    simpa [stabilityPencil_def, X] using inv_mul_of_det hdet
  have hsum_eq : ∑ j ∈ Finset.range k, X ^ j =
      (T.stabilityPencil z)⁻¹ - (T.stabilityPencil z)⁻¹ * X ^ k := by
    rw [← one_mul (∑ j ∈ Finset.range k, X ^ j), ← hinv_l, mul_assoc, hmul, mul_sub, mul_one]
  have hpowX : ∀ j : ℕ, X ^ j = z ^ j • T.complexMatrix ^ j := fun j ↦ by simp [X, smul_pow]
  rw [← hpowX k]; simp_rw [← hpowX]; rw [hsum_eq]; abel
private lemma stabilityPencil_det_ne_zero_and_inv_bound {s : ℕ} (T : ButcherTableau s) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / (2 * (‖T.complexMatrix‖ + 1))) :
    (T.stabilityPencil z).det ≠ 0 ∧ ‖(T.stabilityPencil z)⁻¹‖ ≤ 2 * ‖(1 : CMat s)‖ := by
  have hX : ‖z • T.complexMatrix‖ ≤ 1 / 2 := by
    have hden : (0 : ℝ) < 2 * (‖T.complexMatrix‖ + 1) := by positivity
    rw [norm_smul]
    exact (mul_le_mul hz (by linarith : ‖T.complexMatrix‖ ≤ ‖T.complexMatrix‖ + 1)
      (norm_nonneg _) (by positivity)).trans_eq (by field_simp [hden.ne'])
  have hdet : (T.stabilityPencil z).det ≠ 0 := isUnit_iff_ne_zero.mp <|
    (Matrix.isUnit_iff_isUnit_det _).mp <| stabilityPencil_def T z ▸
      isUnit_one_sub_of_norm_lt_one (hX.trans_lt (by norm_num))
  refine ⟨hdet, ?_⟩
  have hmul : (1 - z • T.complexMatrix) * (T.stabilityPencil z)⁻¹ = 1 := by
    simpa [stabilityPencil_def] using mul_inv_of_det hdet
  rw [sub_mul, one_mul] at hmul
  have hsplit : (T.stabilityPencil z)⁻¹ =
      (1 : CMat s) + (z • T.complexMatrix) * (T.stabilityPencil z)⁻¹ := by rw [← hmul]; abel
  have hle : ‖(T.stabilityPencil z)⁻¹‖ ≤ ‖(1 : CMat s)‖ + (1 / 2) * ‖(T.stabilityPencil z)⁻¹‖ := by
    have h1 := norm_add_le (1 : CMat s) ((z • T.complexMatrix) * (T.stabilityPencil z)⁻¹)
    rw [← hsplit] at h1
    exact h1.trans (add_le_add le_rfl (mul_norm_le hX (le_refl ‖(T.stabilityPencil z)⁻¹‖)))
  linarith

/-- Order-`p` stability-function approximation near `0`: if `T` has classical order `p ≥ 1`,
then on a neighborhood `Metric.ball 0 δ` the stability pencil is nonsingular and
`‖T.stabilityFunction z - Complex.exp z‖ ≤ C * ‖z‖ ^ (p + 1)`. -/
theorem exists_norm_stabilityFunction_sub_cexp_le {s p : ℕ} {T : ButcherTableau s}
    (hp : 1 ≤ p) (hord : T.IsOrder p) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ z ∈ ball (0 : ℂ) δ,
      (T.stabilityPencil z).det ≠ 0 ∧ ‖T.stabilityFunction z - exp z‖ ≤ C * ‖z‖ ^ (p + 1) := by
  let A := T.complexMatrix; let b := T.complexWeights
  set δ : ℝ := min 1 (1 / (2 * (‖A‖ + 1)))
  set C₁ : ℝ := (∑ i : Fin s, ‖b i‖) * ((2 * ‖(1 : CMat s)‖ * ‖A ^ p‖) * ‖(1 : CVec s)‖)
  set C₂ : ℝ := (((p + 1).succ : ℝ) * (((p + 1).factorial * (p + 1) : ℕ) : ℝ)⁻¹)
  refine ⟨δ, lt_min zero_lt_one (by positivity), C₁ + C₂ + 1, by positivity, fun z hz ↦ ?_⟩
  have hz_lt : ‖z‖ < δ := mem_ball_zero_iff.mp hz
  obtain ⟨hdet, hinv_le⟩ :=
    stabilityPencil_det_ne_zero_and_inv_bound T (hz_lt.trans_le (min_le_right _ _)).le
  refine ⟨hdet, ?_⟩
  have hR_exp : T.stabilityFunction z = (∑ k ∈ Finset.range (p + 1), z ^ k / (k.factorial : ℂ)) +
      z ^ (p + 1) * (b ⬝ᵥ (((T.stabilityPencil z)⁻¹ * A ^ p) *ᵥ (1 : CVec s))) := by
    conv_lhs =>
      rw [T.stabilityFunction_of_det_ne_zero hdet, geom_sum_stabilityPencil_inv T hdet p,
        Matrix.add_mulVec, dotProduct_add, mul_add, ← add_assoc]
    congr 1
    · rw [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, add_comm]
      congr 1; rw [sum_smul_mulVec, dotProduct_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [dotProduct_smul, smul_eq_mul,
        show (1 : CVec s) = fun i ↦ (((1 : Fin s → ℝ) i : ℝ) : ℂ) by ext; simp,
        dotProduct_complexWeights_pow_mulVec,
        treeWeight_tall hord (by have := Finset.mem_range.mp hj; omega)]
      push_cast; rw [pow_succ']; ring
    · rw [Matrix.mul_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← mul_assoc,
        ← pow_succ']
  have hrem : ‖z ^ (p + 1) * (b ⬝ᵥ (((T.stabilityPencil z)⁻¹ * A ^ p) *ᵥ 1))‖ ≤
      C₁ * ‖z‖ ^ (p + 1) := by
    rw [norm_mul, norm_pow, mul_comm]
    refine mul_le_mul_of_nonneg_right ((norm_dot_mulVec_le _ _ _).trans ?_)
      (pow_nonneg (norm_nonneg _) _)
    dsimp only [C₁]; gcongr; exact mul_norm_le hinv_le le_rfl
  rw [show T.stabilityFunction z - exp z =
      z ^ (p + 1) * (b ⬝ᵥ (((T.stabilityPencil z)⁻¹ * A ^ p) *ᵥ (1 : CVec s))) -
      (exp z - ∑ k ∈ Finset.range (p + 1), z ^ k / (k.factorial : ℂ)) by rw [hR_exp]; ring]
  have hexp_b' : ‖exp z - ∑ k ∈ Finset.range (p + 1), z ^ k / (k.factorial : ℂ)‖ ≤
      ‖z‖ ^ (p + 1) * C₂ := by
    simpa only [C₂, Nat.cast_mul] using
      exp_bound (x := z) (hz_lt.trans_le (min_le_left _ _)).le (n := p + 1) (Nat.succ_pos p)
  have h1 := (norm_sub_le _ _).trans (add_le_add hrem hexp_b')
  nlinarith [pow_nonneg (norm_nonneg z) (p + 1)]
private lemma differentiableOn_stabilityFunction {s : ℕ} (T : ButcherTableau s) {U : Set ℂ}
    (hU_open : IsOpen U) (hdet : ∀ z ∈ U, (T.stabilityPencil z).det ≠ 0) :
    DifferentiableOn ℂ T.stabilityFunction U := fun z hz ↦ by
  have hpen : DifferentiableAt ℂ T.stabilityPencil z :=
    (funext (stabilityPencil_def T)) ▸
      (differentiableAt_const _).sub (differentiableAt_id.smul_const _)
  have hu : IsUnit (T.stabilityPencil z) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hdet z hz))
  have hinv : DifferentiableAt ℂ (fun w ↦ Ring.inverse (T.stabilityPencil w)) z :=
    show DifferentiableAt ℂ (Ring.inverse ∘ T.stabilityPencil) z from
      (hasFDerivAt_ringInverse (𝕜 := ℂ) hu.unit).differentiableAt.comp z hpen
  have hdot : DifferentiableAt ℂ (fun w ↦ 1 + w * ∑ i : Fin s, T.complexWeights i *
      ∑ j : Fin s, Ring.inverse (T.stabilityPencil w) i j) z :=
    (differentiableAt_const _).add (differentiableAt_id.mul <| DifferentiableAt.fun_sum fun i _ ↦
      (differentiableAt_const _).mul <| DifferentiableAt.fun_sum fun j _ ↦
        let L : CMat s →ₗ[ℂ] ℂ :=
          { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        show DifferentiableAt ℂ (L.toContinuousLinearMap ∘
            fun w ↦ Ring.inverse (T.stabilityPencil w)) z from
          L.toContinuousLinearMap.differentiableAt.comp z hinv)
  exact (hdot.congr_of_eventuallyEq (by
    filter_upwards [hU_open.mem_nhds hz] with w hw
    rw [T.stabilityFunction_of_det_ne_zero (hdet w hw), Matrix.nonsing_inv_eq_ringInverse]
    simp [Matrix.mulVec, dotProduct])).differentiableWithinAt

/-- For any Butcher tableau of classical order `p ≥ 1`, `T.stabilityFunction` is strictly
differentiable at `0` with derivative `1`. -/
theorem hasStrictDerivAt_stabilityFunction_zero {s p : ℕ} {T : ButcherTableau s}
    (hp : 1 ≤ p) (hord : T.IsOrder p) : HasStrictDerivAt T.stabilityFunction 1 0 := by
  obtain ⟨δ, hδ_pos, C, hC_pos, hbound⟩ := exists_norm_stabilityFunction_sub_cexp_le hp hord
  have hdiff := differentiableOn_stabilityFunction T isOpen_ball fun z hz ↦ (hbound z hz).1
  have hstrict : HasStrictDerivAt T.stabilityFunction (deriv T.stabilityFunction 0) 0 :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt
      (by filter_upwards [ball_mem_nhds 0 hδ_pos] with y hy
          exact (hdiff.differentiableAt (isOpen_ball.mem_nhds hy)).hasDerivAt)
      ((hdiff.deriv isOpen_ball).differentiableAt (ball_mem_nhds 0 hδ_pos)).continuousAt
  have hsub_zero : HasDerivAt (fun z ↦ T.stabilityFunction z - exp z) 0 0 := by
    rw [hasDerivAt_iff_isLittleO]
    simp only [stabilityFunction_zero, exp_zero, sub_self, sub_zero, smul_zero]
    rw [Asymptotics.isLittleO_iff]; intro c hc
    filter_upwards [ball_mem_nhds 0 (lt_min hδ_pos (lt_min zero_lt_one (div_pos hc hC_pos)))]
      with z hz
    have ⟨hz_δ, hz_le1, hz_c⟩ : ‖z‖ < δ ∧ ‖z‖ < 1 ∧ ‖z‖ < c / C := by
      simpa only [mem_ball_zero_iff, lt_min_iff] using hz
    calc ‖T.stabilityFunction z - exp z‖ ≤ C * ‖z‖ ^ (p + 1) :=
          (hbound z (mem_ball_zero_iff.mpr hz_δ)).2
      _ ≤ C * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (norm_nonneg z) hz_le1.le (by omega)) hC_pos.le
      _ = (C * ‖z‖) * ‖z‖ := by ring
      _ ≤ c * ‖z‖ := by gcongr; exact (le_div_iff₀' hC_pos).mp hz_c.le
  have hderiv_eq : HasDerivAt T.stabilityFunction 1 0 := by
    simpa using (hsub_zero.add (by simpa using hasDerivAt_exp 0)).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by simp)
  rwa [hderiv_eq.deriv] at hstrict
private lemma stabilityPencil_cobounded_aux {s : ℕ} {T : ButcherTableau s}
    (hA : IsUnit T.matrix.det) :
    let Q : ℂ → CMat s := fun z ↦ z⁻¹ • (1 : CMat s) - T.complexMatrix
    Tendsto Q (Bornology.cobounded ℂ) (𝓝 (-T.complexMatrix)) ∧ (-T.complexMatrix).det ≠ 0 ∧
      ∀ᶠ z in Bornology.cobounded ℂ,
        (T.stabilityPencil z).det ≠ 0 ∧ (T.stabilityPencil z)⁻¹ = z⁻¹ • (Q z)⁻¹ := by
  let A := T.complexMatrix
  have hnegA : (-A).det ≠ 0 := by
    rw [Matrix.det_neg]
    exact mul_ne_zero (neg_one_pow_ne_zero _) (isUnit_complexMatrix_det hA).ne_zero
  let Q : ℂ → CMat s := fun z ↦ z⁻¹ • (1 : CMat s) - A
  have hQ_lim : Tendsto Q (Bornology.cobounded ℂ) (𝓝 (-A)) := by
    simpa [Q, zero_smul, zero_sub] using
      ((tendsto_inv₀_cobounded (α := ℂ)).smul_const (1 : CMat s)).sub_const A
  have hQ_det : ∀ᶠ z in Bornology.cobounded ℂ, (Q z).det ≠ 0 :=
    (continuous_id.matrix_det.continuousAt.tendsto.comp hQ_lim).eventually_ne hnegA
  refine ⟨hQ_lim, hnegA, ?_⟩
  filter_upwards [hQ_det, eventually_ne_zero_cobounded] with z hQz hz
  have hPz : T.stabilityPencil z = z • Q z := by
    dsimp only [Q, A]; rw [stabilityPencil_def, smul_sub, smul_smul, mul_inv_cancel₀ hz, one_smul]
  refine ⟨by rw [hPz, Matrix.det_smul, Fintype.card_fin]; exact mul_ne_zero (pow_ne_zero s hz) hQz,
    by rw [hPz]; exact Matrix.inv_eq_right_inv (by
         rw [smul_mul_smul_comm, mul_inv_cancel₀ hz, one_smul, mul_inv_of_det hQz])⟩

/-- General limit at infinity for the stability function: if `IsUnit T.matrix.det`, then
`T.stabilityFunction z → (T.stabilityAtInfinity : ℂ)` as `|z| → ∞`. -/
theorem tendsto_stabilityFunction_cobounded {s : ℕ} {T : ButcherTableau s}
    (hA : IsUnit T.matrix.det) :
    Tendsto T.stabilityFunction (Bornology.cobounded ℂ) (𝓝 (T.stabilityAtInfinity : ℂ)) := by
  obtain ⟨hQ_lim, hnegA, hev⟩ := stabilityPencil_cobounded_aux hA
  let A := T.complexMatrix; let b := T.complexWeights
  have hlim_val : 1 + b ⬝ᵥ ((-A)⁻¹ *ᵥ 1) = (T.stabilityAtInfinity : ℂ) := by
    rw [show (-A)⁻¹ = -(A⁻¹) from Matrix.inv_eq_right_inv
      (by rw [neg_mul_neg, Matrix.mul_nonsing_inv _ (isUnit_complexMatrix_det hA)]),
      Matrix.neg_mulVec, dotProduct_neg, dotProduct_complexWeights_inv hA]; ring
  have hfn : Tendsto (fun z ↦ 1 + b ⬝ᵥ ((z⁻¹ • (1 : CMat s) - A)⁻¹ *ᵥ 1))
      (Bornology.cobounded ℂ) (𝓝 (T.stabilityAtInfinity : ℂ)) := by
    rw [← hlim_val]
    exact (continuous_const.add (continuous_const.dotProduct
      (continuous_id.matrix_mulVec continuous_const))).continuousAt.tendsto.comp
        ((continuousAt_inv_of_det hnegA).tendsto.comp hQ_lim)
  refine hfn.congr' ?_
  filter_upwards [hev, eventually_ne_zero_cobounded] with z ⟨hdet, hinv⟩ hz
  rw [T.stabilityFunction_of_det_ne_zero hdet, hinv, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
end StabilityAsymptotics

/-! ### 2. Strict Left-Half-Plane Stability and Exponential-Circle Spectral Inclusion -/

section SpectralInclusion
/-- Maximum-modulus strict stability on the open left half-plane: under order `p ≥ 1`,
`IsUnit T.matrix.det`, A-stability, and `‖R(∞)‖ < 1`, we have `‖T.stabilityFunction z‖ < 1`
whenever `z.re < 0`. -/
theorem norm_stabilityFunction_lt_one_of_re_neg {s p : ℕ} {T : ButcherTableau s}
    (hp : 1 ≤ p) (hord : T.IsOrder p) (hA : IsUnit T.matrix.det) (hast : T.IsAStable)
    (hinf : ‖T.stabilityAtInfinity‖ < 1) {z : ℂ} (hz : z.re < 0) :
    ‖T.stabilityFunction z‖ < 1 := by
  rcases (((isAStable_iff.mp hast) z hz.le).2).lt_or_eq with hlt | heq
  · exact hlt
  · exfalso; set U : Set ℂ := {w : ℂ | w.re < 0}
    have hU_open : IsOpen U := isOpen_lt continuous_re continuous_const
    have hU_conv : Convex ℝ U := fun x hx y hy a b ha hb hab ↦ by
      change (a • x + b • y).re < 0; change x.re < 0 at hx; change y.re < 0 at hy
      simp only [add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      rcases ha.eq_or_lt with rfl | ha'
      · rw [zero_add] at hab; rw [hab]; linarith
      · linarith [mul_neg_of_pos_of_neg ha' hx, mul_nonpos_of_nonneg_of_nonpos hb hy.le]
    have hconst := eqOn_of_isPreconnected_of_isMaxOn_norm hU_conv.isPreconnected hU_open
      (differentiableOn_stabilityFunction T hU_open fun w hw ↦ ((isAStable_iff.mp hast) w hw.le).1)
      hz fun w hw ↦ by
        simp only [Function.comp_apply, heq]; exact ((isAStable_iff.mp hast) w hw.le).2
    let seq0 : ℕ → ℂ := fun n ↦ ((-((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
    have hseq0 : Tendsto seq0 atTop (𝓝 0) := by
      have hreal : Tendsto (fun n : ℕ ↦ -((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
        simpa using (tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)).neg
      simpa [Function.comp_def, seq0] using continuous_ofReal.continuousAt.tendsto.comp hreal
    have hR0_eq : T.stabilityFunction z = 1 := by
      have h1 :=
        (hasStrictDerivAt_stabilityFunction_zero hp hord).hasDerivAt.continuousAt.tendsto.comp hseq0
      rw [show T.stabilityFunction ∘ seq0 = fun _ ↦ T.stabilityFunction z from funext fun n ↦
        hconst (show (seq0 n).re < 0 by
          simp only [seq0, ofReal_re]; exact neg_lt_zero.mpr (by positivity)),
        stabilityFunction_zero] at h1
      exact tendsto_nhds_unique tendsto_const_nhds h1
    obtain ⟨M, hM, hbig⟩ := exists_norm_gt_of_eventually_cobounded
      ((tendsto_stabilityFunction_cobounded hA).eventually
        (ball_mem_nhds (T.stabilityAtInfinity : ℂ) (half_pos (sub_pos.mpr hinf))))
    let w : ℂ := ((-(M + 1) : ℝ) : ℂ)
    have hw_re : w.re < 0 := by simp only [w, ofReal_re]; linarith
    have hdist : ‖(1 : ℂ) - (T.stabilityAtInfinity : ℂ)‖ < (1 - ‖T.stabilityAtInfinity‖) / 2 := by
      have := hbig w (by
        simp only [w, norm_real, Real.norm_eq_abs, abs_neg,
          abs_of_pos (by linarith : (0 : ℝ) < M + 1)]; linarith)
      rw [dist_eq_norm, hconst hw_re, hR0_eq] at this; exact this
    have htri := norm_sub_norm_le (1 : ℂ) (T.stabilityAtInfinity : ℂ)
    rw [norm_one, norm_real] at htri; linarith
private lemma re_pos_of_mem_spectrum_rkcqSymbolExt {s p : ℕ} {T : ButcherTableau s}
    (hp : 1 ≤ p) (hord : T.IsOrder p) (hA : IsUnit T.matrix.det) (hast : T.IsAStable)
    (hinf : ‖T.stabilityAtInfinity‖ < 1)
    (himag : ∀ y : ℝ, y ≠ 0 → ‖T.stabilityFunction (I * y)‖ < 1)
    {ζ μ : ℂ} (hζ : ‖ζ‖ ≤ 1) (hμ : μ ∈ spectrum ℂ (rkcqSymbolExt T ζ)) (hne : ζ ≠ 1 ∨ μ ≠ 0) :
    0 < μ.re := by
  by_contra hle; push Not at hle; obtain ⟨hstab_det, _⟩ := (isAStable_iff.mp hast) μ hle
  have hdet_eq := det_sub_smul_rkcqSymbolExt_mul_eq hA hinf hζ hstab_det
  rw [(det_sub_eq_zero_iff_mem_spectrum _ _).mpr hμ, zero_mul, zero_mul] at hdet_eq
  have hprod : ζ * T.stabilityFunction μ = 1 := by
    have := (mul_eq_zero.mp hdet_eq.symm).resolve_left
      (mul_ne_zero (pow_ne_zero s (by norm_num)) hstab_det)
    linear_combination -this
  have hR_ge1 : 1 ≤ ‖T.stabilityFunction μ‖ := by
    have h1 : 1 = ‖ζ‖ * ‖T.stabilityFunction μ‖ := by rw [← norm_mul, hprod, norm_one]
    nlinarith [norm_nonneg (T.stabilityFunction μ)]
  rcases hle.lt_or_eq with hlt | heq
  · linarith [norm_stabilityFunction_lt_one_of_re_neg hp hord hA hast hinf hlt]
  · by_cases him0 : μ.im = 0
    · have h0 : μ = 0 := Complex.ext heq him0
      rw [h0, stabilityFunction_zero, mul_one] at hprod
      exact hne.elim (fun h ↦ h hprod) (fun h ↦ h h0)
    · have hlt := himag μ.im him0
      rw [← (by apply Complex.ext <;> simp [heq] : μ = I * (μ.im : ℂ))] at hlt; linarith

/-- Uniform exponential-circle bound on `T.stabilityFunction`: under order `p ≥ 1`,
`IsUnit T.matrix.det`, A-stability, `‖R(∞)‖ < 1`, and strict stability on the punctured imaginary
axis, for any `0 < σ₀ < σ₂` there exists `h₀ > 0` such that for all `h ∈ (0, h₀]` and
`Re μ ≤ σ₀ h`, `(T.stabilityPencil μ).det ≠ 0` and `‖T.stabilityFunction μ‖ < exp(σ₂ h)`. -/
theorem exists_norm_stabilityFunction_lt_exp_of_re_le {s p : ℕ} {T : ButcherTableau s}
    (hp : 1 ≤ p) (hord : T.IsOrder p) (hA : IsUnit T.matrix.det) (hast : T.IsAStable)
    (hinf : ‖T.stabilityAtInfinity‖ < 1)
    (himag : ∀ y : ℝ, y ≠ 0 → ‖T.stabilityFunction (I * y)‖ < 1)
    {σ₀ σ₂ : ℝ} (hσ₀ : 0 < σ₀) (hσ : σ₀ < σ₂) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h ∈ Ioc 0 h₀, ∀ μ : ℂ, μ.re ≤ σ₀ * h →
      (T.stabilityPencil μ).det ≠ 0 ∧ ‖T.stabilityFunction μ‖ < Real.exp (σ₂ * h) := by
  let R := T.stabilityFunction; let P := T.stabilityPencil
  obtain ⟨M_d, _, hdet_large⟩ := exists_norm_gt_of_eventually_cobounded
    ((stabilityPencil_cobounded_aux hA).2.2.mono fun _ h ↦ h.1)
  have hdet_c : Continuous (fun μ : ℂ ↦ (P μ).det) :=
    continuous_id.matrix_det.comp ((funext (stabilityPencil_def T)) ▸
      continuous_const.sub (continuous_id.smul continuous_const))
  obtain ⟨δ_det, hδ_det_pos, hδ_det⟩ := exists_min_re_pos_of_isCompact
    ((isCompact_closedBall 0 M_d).of_isClosed_subset
      (isClosed_closedBall.inter (isClosed_eq hdet_c continuous_const)) inter_subset_left)
    fun μ hμ ↦ by_contra fun h ↦ ((isAStable_iff.mp hast) μ (not_lt.mp h)).1 hμ.2
  have hdet_re : ∀ μ : ℂ, μ.re ≤ δ_det → (P μ).det ≠ 0 := fun μ hre h0 ↦ by
    by_cases hM : ‖μ‖ ≤ M_d
    · linarith [hδ_det μ ⟨mem_closedBall_zero_iff.mpr hM, h0⟩]
    · exact hdet_large μ (lt_of_not_ge hM) h0
  set V_det : Set ℂ := {μ : ℂ | μ.re < δ_det}
  have hV_open : IsOpen V_det := isOpen_lt continuous_re continuous_const
  have hR_diff : DifferentiableOn ℂ R V_det :=
    differentiableOn_stabilityFunction T hV_open fun μ hμ ↦ hdet_re μ hμ.le
  obtain ⟨M, _, hreg1⟩ := exists_norm_gt_of_eventually_cobounded (P := fun μ ↦ ‖R μ‖ < 1) (by
    have hmem : (T.stabilityAtInfinity : ℂ) ∈ ball (0 : ℂ) 1 := by
      simpa [mem_ball, norm_real] using hinf
    filter_upwards [(tendsto_stabilityFunction_cobounded hA).eventually (isOpen_ball.mem_nhds hmem)]
      with μ hμ; simpa [mem_ball] using hμ)
  have hderiv_c : ContinuousAt (deriv R) 0 := ((hR_diff.deriv hV_open).differentiableAt
    (hV_open.mem_nhds (by simp [V_det, hδ_det_pos]))).continuousAt
  have hderiv0 : deriv R 0 = 1 := (hasStrictDerivAt_stabilityFunction_zero hp hord).hasDerivAt.deriv
  set η : ℝ := (σ₂ - σ₀) / (2 * σ₀)
  obtain ⟨r₁, hr₁_pos, hr₁⟩ :=
    continuousAt_iff.mp hderiv_c η (div_pos (sub_pos.mpr hσ) (by positivity))
  set ε₀ : ℝ := min (r₁ / 2) (δ_det / 4)
  have hcb_V : closedBall (0 : ℂ) ε₀ ⊆ V_det := fun w hw ↦
    lt_of_le_of_lt ((re_le_norm w).trans (mem_closedBall_zero_iff.mp hw))
      (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  have hderiv_b : ∀ w ∈ closedBall (0 : ℂ) ε₀, ‖deriv R w‖ ≤ 1 + η := fun w hw ↦ by
    have hd : ‖deriv R w - 1‖ < η := by
      simpa [dist_eq_norm, hderiv0] using hr₁ (by
        rw [dist_zero_right]
        exact (mem_closedBall_zero_iff.mp hw).trans_lt
          (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁_pos)))
    have htri := norm_add_le (deriv R w - 1) 1; rw [sub_add_cancel, norm_one] at htri; linarith
  set K_med : Set ℂ := closedBall (0 : ℂ) M ∩ {μ : ℂ | ε₀ ≤ ‖μ‖} ∩ {μ : ℂ | μ.re ≤ δ_det / 2}
  have hK_cl : IsClosed K_med :=
    (isClosed_closedBall.inter (isClosed_le continuous_const continuous_norm)).inter
      (isClosed_le continuous_re continuous_const)
  set Z_med : Set ℂ := K_med ∩ {μ : ℂ | 1 ≤ ‖R μ‖}
  have hZ_cl : IsClosed Z_med := by
    have hc : ContinuousOn (fun μ : ℂ ↦ ‖R μ‖) K_med := continuous_norm.comp_continuousOn <|
      hR_diff.continuousOn.mono fun μ hμ ↦ lt_of_le_of_lt hμ.2 (half_lt_self hδ_det_pos)
    simpa [Z_med, preimage, mem_Ici] using hc.preimage_isClosed_of_isClosed hK_cl isClosed_Ici
  obtain ⟨δ_med0, hδ_med0_pos, hδ_med0⟩ := exists_min_re_pos_of_isCompact
    (((isCompact_closedBall 0 M).of_isClosed_subset hK_cl
      (inter_subset_left.trans inter_subset_left)).of_isClosed_subset hZ_cl inter_subset_left)
    fun μ hμ ↦ by
      have hge1 : 1 ≤ ‖R μ‖ := hμ.2; by_contra hle; push Not at hle
      rcases hle.lt_or_eq with hlt | heq
      · linarith [norm_stabilityFunction_lt_one_of_re_neg hp hord hA hast hinf hlt]
      · have him : μ.im ≠ 0 := fun h0 ↦ by
          have h0' : μ = 0 := Complex.ext heq h0; have hε : ε₀ ≤ ‖μ‖ := hμ.1.1.2
          rw [h0', norm_zero] at hε
          linarith [lt_min (half_pos hr₁_pos) (by positivity : (0 : ℝ) < δ_det / 4)]
        have hlt := himag μ.im him
        rw [← (by apply Complex.ext <;> simp [heq] : μ = I * (μ.im : ℂ))] at hlt; linarith
  set δ_med : ℝ := min (δ_det / 2) δ_med0
  refine ⟨min (δ_med / σ₀) (ε₀ / σ₀),
    lt_min (div_pos (lt_min (half_pos hδ_det_pos) hδ_med0_pos) hσ₀)
      (div_pos (lt_min (half_pos hr₁_pos) (by positivity)) hσ₀), fun h hh μ hμ_re ↦ ?_⟩
  have hσh_med : σ₀ * h ≤ δ_med := (le_div_iff₀' hσ₀).mp (hh.2.trans (min_le_left _ _))
  have hexp_gt1 : 1 < Real.exp (σ₂ * h) := Real.one_lt_exp_iff.mpr (mul_pos (hσ₀.trans hσ) hh.1)
  refine ⟨hdet_re μ (by linarith [min_le_left (δ_det / 2) δ_med0]), ?_⟩
  by_cases hM_lt : M < ‖μ‖
  · exact (hreg1 μ hM_lt).trans hexp_gt1
  · push Not at hM_lt; by_cases hε_le : ε₀ ≤ ‖μ‖
    · refine (lt_of_not_ge fun hge ↦ ?_).trans hexp_gt1
      have hmem : μ ∈ Z_med := ⟨⟨⟨mem_closedBall_zero_iff.mpr hM_lt, hε_le⟩,
        (hμ_re.trans hσh_med).trans (min_le_left _ _)⟩, hge⟩
      linarith [hδ_med0 μ hmem, (hμ_re.trans hσh_med).trans (min_le_right _ _)]
    · push Not at hε_le; by_cases hre0 : μ.re ≤ 0
      · exact (((isAStable_iff.mp hast) μ hre0).2).trans_lt hexp_gt1
      · push Not at hre0; let μ₀ : ℂ := I * (μ.im : ℂ)
        have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
          (fun w hw ↦ hR_diff.differentiableAt (hV_open.mem_nhds (hcb_V hw))) hderiv_b
          (convex_closedBall (0 : ℂ) ε₀) (mem_closedBall_zero_iff.mpr (by
            rw [show ‖μ₀‖ = |μ.im| by simp [μ₀, norm_real]]
            exact (abs_im_le_norm μ).trans hε_le.le)) (mem_closedBall_zero_iff.mpr hε_le.le)
        rw [show μ - μ₀ = (μ.re : ℂ) by apply Complex.ext <;> simp [μ₀], norm_real,
          Real.norm_of_nonneg hre0.le] at hmvt
        have hRμ₀ : ‖R μ₀‖ ≤ 1 := ((isAStable_iff.mp hast) μ₀ (by simp [μ₀])).2
        have hcoef : (1 + η) * (σ₀ * h) = ((σ₀ + σ₂) / 2) * h := by
          dsimp only [η]; field_simp [hσ₀.ne']; ring
        have htri := norm_add_le (R μ₀) (R μ - R μ₀); rw [add_sub_cancel] at htri
        have hRμ_le : ‖R μ‖ ≤ 1 + ((σ₀ + σ₂) / 2) * h := by
          linarith [mul_le_mul_of_nonneg_left hμ_re (by dsimp only [η]; positivity : 0 ≤ 1 + η)]
        have hh1 := hh.1
        exact lt_of_le_of_lt hRμ_le (lt_of_lt_of_le (by nlinarith : 1 + ((σ₀ + σ₂) / 2) * h <
          1 + σ₂ * h) (by linarith [Real.add_one_le_exp (σ₂ * h)]))

/-- Exponential-circle spectral inclusion: for `0 < σ₀ < σ₂`, there exists `h₀ > 0` such that
for all `h ∈ (0, h₀]` and `‖ζ‖ ≤ exp(-σ₂ h)`, `spectrum ℂ ((h⁻¹ : ℂ) • T.rkcqSymbol ζ)` lies in
`{w : ℂ | σ₀ < w.re}`. -/
theorem exists_step_spectrum_rkcqSymbol_expCircle {s p : ℕ} {T : ButcherTableau s}
    (hp : 1 ≤ p) (hord : T.IsOrder p) (hA : IsUnit T.matrix.det) (hast : T.IsAStable)
    (hinf : ‖T.stabilityAtInfinity‖ < 1)
    (himag : ∀ y : ℝ, y ≠ 0 → ‖T.stabilityFunction (I * y)‖ < 1)
    {σ₀ σ₂ : ℝ} (hσ₀ : 0 < σ₀) (hσ : σ₀ < σ₂) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h ∈ Ioc 0 h₀, ∀ ζ : ℂ, ‖ζ‖ ≤ Real.exp (-σ₂ * h) →
      spectrum ℂ ((h⁻¹ : ℂ) • T.rkcqSymbol ζ) ⊆ {w : ℂ | σ₀ < w.re} := by
  obtain ⟨h₀, hh₀_pos, hbound⟩ :=
    exists_norm_stabilityFunction_lt_exp_of_re_le hp hord hA hast hinf himag hσ₀ hσ
  refine ⟨h₀, hh₀_pos, fun h hh ζ hζ w hw ↦ ?_⟩
  have hh_pos : 0 < h := hh.1
  have hζ_lt1 : ‖ζ‖ < 1 := hζ.trans_lt (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hmul_mem : (h : ℂ) * w ∈ spectrum ℂ (T.rkcqSymbol ζ) := by
    rw [spectrum.mem_iff]; intro hunit; have hne : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh_pos.ne'
    have hscale : algebraMap ℂ (CMat s) w - (h⁻¹ : ℂ) • T.rkcqSymbol ζ =
        (h⁻¹ : ℂ) • (algebraMap ℂ (CMat s) ((h : ℂ) * w) - T.rkcqSymbol ζ) := by
      simp only [Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul, inv_mul_cancel_left₀ hne]
    exact (spectrum.notMem_iff.mpr (by
      rw [hscale, Algebra.smul_def]
      exact ((isUnit_iff_ne_zero.mpr (inv_ne_zero hne)).map (algebraMap ℂ (CMat s))).mul hunit)) hw
  change σ₀ < w.re; by_contra hle; push Not at hle
  set μ : ℂ := (h : ℂ) * w; have hre : μ.re = h * w.re := by simp [μ]
  obtain ⟨hdet_μ, hR_lt⟩ := hbound h hh μ (by nlinarith)
  have hdet_eq := det_sub_smul_rkcqSymbol_mul_eq hA hinf hζ_lt1 hdet_μ
  have hζ1 : ζ ≠ 1 := fun h1 ↦ by rw [h1, norm_one] at hζ_lt1; exact lt_irrefl 1 hζ_lt1
  have h1ζR : 1 - ζ * T.stabilityFunction μ ≠ 0 := fun h0 ↦ by
    have hlt : ‖ζ * T.stabilityFunction μ‖ < 1 := by
      rw [norm_mul]
      exact ((mul_le_mul_of_nonneg_right hζ (norm_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left hR_lt (Real.exp_pos _))).trans_eq (by rw [← Real.exp_add]; simp)
    rw [show ζ * T.stabilityFunction μ = 1 by linear_combination -h0, norm_one] at hlt
    exact lt_irrefl 1 hlt
  rw [(det_sub_eq_zero_iff_mem_spectrum (T.rkcqSymbol ζ) μ).mpr hmul_mem, zero_mul] at hdet_eq
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero s (by norm_num)) hdet_μ) h1ζR)
    (sub_ne_zero.mpr hζ1.symm) hdet_eq.symm

/-- Uniform spectral positivity and boundedness of `T.rkcqSymbol ζ` on the closed unit disc
away from `ζ = 1`. -/
theorem exists_pos_re_bound_spectrum_rkcqSymbol_away_one {s p : ℕ} {T : ButcherTableau s}
    (hp : 1 ≤ p) (hord : T.IsOrder p) (hA : IsUnit T.matrix.det) (hast : T.IsAStable)
    (hinf : ‖T.stabilityAtInfinity‖ < 1)
    (himag : ∀ y : ℝ, y ≠ 0 → ‖T.stabilityFunction (I * y)‖ < 1) {δ₁ : ℝ} (hδ₁ : 0 < δ₁) :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ c₁ < C₁ ∧ ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → δ₁ ≤ ‖ζ - 1‖ →
      ∀ μ ∈ spectrum ℂ (T.rkcqSymbol ζ), c₁ ≤ μ.re ∧ ‖μ‖ ≤ C₁ := by
  set K : Set ℂ := closedBall (0 : ℂ) 1 ∩ {ζ : ℂ | δ₁ ≤ ‖ζ - 1‖}
  have hK_comp : IsCompact K := (isCompact_closedBall 0 1).of_isClosed_subset
    (isClosed_closedBall.inter (isClosed_le continuous_const
      (continuous_norm.comp (continuous_id.sub continuous_const)))) inter_subset_left
  have hK_ne1 : ∀ ζ ∈ K, ζ ≠ 1 := fun ζ hζ h1 ↦ by
    have hδ : δ₁ ≤ ‖ζ - 1‖ := hζ.2; rw [h1, sub_self, norm_zero] at hδ; linarith
  have hS_c : ContinuousOn (rkcqSymbolExt T) K := continuousOn_rkcqSymbolExt T fun ζ hζ ↦
    one_sub_mul_stabilityAtInfinity_ne_zero (by
      have := mem_closedBall_zero_iff.mp hζ.1; nlinarith [norm_nonneg T.stabilityAtInfinity])
  obtain ⟨c₁, C₁, hc₁, hlt, hbound⟩ := exists_pos_re_of_continuousOn_spectrum hK_comp hS_c (r := 0)
    fun ζ hζ μ hμ _ ↦ re_pos_of_mem_spectrum_rkcqSymbolExt hp hord hA hast hinf himag
      (mem_closedBall_zero_iff.mp hζ.1) hμ (Or.inl (hK_ne1 ζ hζ))
  refine ⟨c₁, C₁, hc₁, hlt, fun ζ hζ hζ1 μ hμ ↦ ?_⟩
  have hζK : ζ ∈ K := ⟨mem_closedBall_zero_iff.mpr hζ, hζ1⟩
  rw [rkcqSymbol_eq_rkcqSymbolExt_of_le_one hA hinf hζ (hK_ne1 ζ hζK)] at hμ
  exact hbound ζ hζK μ hμ (norm_nonneg μ)
end SpectralInclusion

/-! ### 3. Algebraic Eigenvectors, Rank-One Projection, and Local Eigenvalue Branch -/

section RankOneSplitting
/-- Right eigenvector `v(w) = (I - w A)⁻¹ 1` for `T.rkcqSymbol (R(w)⁻¹)`. -/
noncomputable def rkcqRightEigvec {s : ℕ} (T : ButcherTableau s) (w : ℂ) : Fin s → ℂ :=
  (T.stabilityPencil w)⁻¹ *ᵥ (1 : Fin s → ℂ)
/-- Unfolding lemma for `PaperLib.ButcherTableau.rkcqRightEigvec`. -/
lemma rkcqRightEigvec_def {s : ℕ} (T : ButcherTableau s) (w : ℂ) :
    rkcqRightEigvec T w = (T.stabilityPencil w)⁻¹ *ᵥ (1 : Fin s → ℂ) := by rw [rkcqRightEigvec]
/-- Evaluation of `PaperLib.ButcherTableau.rkcqRightEigvec` at `0`. -/
@[simp] theorem rkcqRightEigvec_zero {s : ℕ} (T : ButcherTableau s) : rkcqRightEigvec T 0 = 1 := by
  rw [rkcqRightEigvec_def, stabilityPencil_zero,
    show (1 : CMat s)⁻¹ = 1 from Matrix.inv_eq_right_inv (Matrix.mul_one 1), Matrix.one_mulVec]
/-- Left eigenvector `u(w) = bᵀ (I - w A)⁻¹` for `T.rkcqSymbol (R(w)⁻¹)`. -/
noncomputable def rkcqLeftEigvec {s : ℕ} (T : ButcherTableau s) (w : ℂ) : Fin s → ℂ :=
  T.complexWeights ᵥ* (T.stabilityPencil w)⁻¹
/-- Unfolding lemma for `PaperLib.ButcherTableau.rkcqLeftEigvec`. -/
lemma rkcqLeftEigvec_def {s : ℕ} (T : ButcherTableau s) (w : ℂ) :
    rkcqLeftEigvec T w = T.complexWeights ᵥ* (T.stabilityPencil w)⁻¹ := by rw [rkcqLeftEigvec]
/-- Evaluation of `PaperLib.ButcherTableau.rkcqLeftEigvec` at `0`. -/
@[simp] theorem rkcqLeftEigvec_zero {s : ℕ} (T : ButcherTableau s) :
    rkcqLeftEigvec T 0 = T.complexWeights := by
  rw [rkcqLeftEigvec_def, stabilityPencil_zero,
    show (1 : CMat s)⁻¹ = 1 from Matrix.inv_eq_right_inv (Matrix.mul_one 1), Matrix.vecMul_one]
/-- Rank-one spectral projection `Q(w) = (u(w)ᵀ v(w))⁻¹ v(w) u(w)ᵀ`. -/
noncomputable def rkcqRankOneProj {s : ℕ} (T : ButcherTableau s) (w : ℂ) :
    Matrix (Fin s) (Fin s) ℂ :=
  (dotProduct (rkcqLeftEigvec T w) (rkcqRightEigvec T w))⁻¹ •
    Matrix.vecMulVec (rkcqRightEigvec T w) (rkcqLeftEigvec T w)
/-- Unfolding lemma for `PaperLib.ButcherTableau.rkcqRankOneProj`. -/
lemma rkcqRankOneProj_def {s : ℕ} (T : ButcherTableau s) (w : ℂ) :
    rkcqRankOneProj T w = (dotProduct (rkcqLeftEigvec T w) (rkcqRightEigvec T w))⁻¹ •
      Matrix.vecMulVec (rkcqRightEigvec T w) (rkcqLeftEigvec T w) := by rw [rkcqRankOneProj]
/-- Entrywise formula for `PaperLib.ButcherTableau.rkcqRankOneProj`. -/
@[simp] theorem rkcqRankOneProj_apply {s : ℕ} (T : ButcherTableau s) (w : ℂ) (i j : Fin s) :
    rkcqRankOneProj T w i j = (dotProduct (rkcqLeftEigvec T w) (rkcqRightEigvec T w))⁻¹ *
      (rkcqRightEigvec T w i * rkcqLeftEigvec T w j) := by
  simp [rkcqRankOneProj_def, Matrix.vecMulVec_apply]
private lemma inv_div_one_sub_inv {r : ℂ} (hr : r ≠ 0) (hlt : ‖r⁻¹‖ < 1) :
    r - 1 ≠ 0 ∧ r⁻¹ / (1 - r⁻¹) = (r - 1)⁻¹ := by
  have h1 : r⁻¹ ≠ 1 := fun h ↦ by rw [h, norm_one] at hlt; exact lt_irrefl 1 hlt
  have h2 : r - 1 ≠ 0 := fun h0 ↦ h1 (by simp [sub_eq_zero.mp h0])
  exact ⟨h2, by field_simp [hr, sub_ne_zero.mpr h1.symm, h2]⟩

/-- Exact right eigenvector identity: `γ(R(w)⁻¹) v(w) = w v(w)`. -/
theorem rkcqSymbol_mulVec_rkcqRightEigvec {s : ℕ} {T : ButcherTableau s}
    (hA : IsUnit T.matrix.det) (hinf : ‖T.stabilityAtInfinity‖ < 1) {w : ℂ}
    (hζ : ‖(T.stabilityFunction w)⁻¹‖ < 1) (hdet : (T.stabilityPencil w).det ≠ 0)
    (hR : T.stabilityFunction w ≠ 0) :
    T.rkcqSymbol (T.stabilityFunction w)⁻¹ *ᵥ rkcqRightEigvec T w = w • rkcqRightEigvec T w := by
  set ζ : ℂ := (T.stabilityFunction w)⁻¹; let v := rkcqRightEigvec T w
  obtain ⟨hR1, hfrac⟩ := inv_div_one_sub_inv hR hζ
  have hp_v : T.stabilityPencil w *ᵥ v = (1 : CVec s) := by
    rw [show v = (T.stabilityPencil w)⁻¹ *ᵥ 1 from rkcqRightEigvec_def T w, Matrix.mulVec_mulVec,
      mul_inv_of_det hdet, Matrix.one_mulVec]
  have hAv : w • (T.complexMatrix *ᵥ v) = v - 1 := by
    rw [stabilityPencil_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hp_v
    rw [← hp_v]; abel
  have hdot : w * (T.complexWeights ⬝ᵥ v) = T.stabilityFunction w - 1 := by
    rw [show v = (T.stabilityPencil w)⁻¹ *ᵥ 1 from rkcqRightEigvec_def T w,
      stabilityFunction_of_det_ne_zero T hdet]; ring
  have hpen : T.rkcqPencil ζ *ᵥ (w • v) = v := by
    rw [rkcqPencil_def, Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.smul_mulVec,
      show Matrix.vecMulVec (fun _ : Fin s ↦ (1 : ℂ)) T.complexWeights *ᵥ v =
        (T.complexWeights ⬝ᵥ v) • (1 : CVec s) from vecMulVec_mulVec _ _ _,
      smul_add, hAv, smul_smul, smul_smul,
      show w * (ζ / (1 - ζ)) * (T.complexWeights ⬝ᵥ v) =
        (ζ / (1 - ζ)) * (w * (T.complexWeights ⬝ᵥ v)) by ring,
      hfrac, hdot, inv_mul_cancel₀ hR1, one_smul, sub_add_cancel]
  rw [← Matrix.one_mulVec (w • v), ← rkcqSymbol_mul_rkcqPencil hA hinf hζ,
    ← Matrix.mulVec_mulVec, hpen]

/-- Exact left eigenvector identity: `u(w)ᵀ γ(R(w)⁻¹) = w u(w)ᵀ`. -/
theorem rkcqLeftEigvec_vecMul_rkcqSymbol {s : ℕ} {T : ButcherTableau s}
    (hA : IsUnit T.matrix.det) (hinf : ‖T.stabilityAtInfinity‖ < 1) {w : ℂ}
    (hζ : ‖(T.stabilityFunction w)⁻¹‖ < 1) (hdet : (T.stabilityPencil w).det ≠ 0)
    (hR : T.stabilityFunction w ≠ 0) :
    rkcqLeftEigvec T w ᵥ* T.rkcqSymbol (T.stabilityFunction w)⁻¹ = w • rkcqLeftEigvec T w := by
  set ζ : ℂ := (T.stabilityFunction w)⁻¹; let u := rkcqLeftEigvec T w
  obtain ⟨hR1, hfrac⟩ := inv_div_one_sub_inv hR hζ
  have hu_p : u ᵥ* T.stabilityPencil w = T.complexWeights := by
    rw [show u = T.complexWeights ᵥ* (T.stabilityPencil w)⁻¹ from rkcqLeftEigvec_def T w,
      Matrix.vecMul_vecMul, inv_mul_of_det hdet, Matrix.vecMul_one]
  have huA : w • (u ᵥ* T.complexMatrix) = u - T.complexWeights := by
    rw [stabilityPencil_def, Matrix.vecMul_sub, Matrix.vecMul_one, Matrix.vecMul_smul] at hu_p
    rw [← hu_p]; abel
  have hdot : w * (u ⬝ᵥ (1 : CVec s)) = T.stabilityFunction w - 1 := by
    rw [show u = T.complexWeights ᵥ* (T.stabilityPencil w)⁻¹ from rkcqLeftEigvec_def T w,
      ← Matrix.dotProduct_mulVec, stabilityFunction_of_det_ne_zero T hdet]; ring
  have hpen : (w • u) ᵥ* T.rkcqPencil ζ = u := by
    rw [rkcqPencil_def, Matrix.smul_vecMul, Matrix.vecMul_add, Matrix.vecMul_smul,
      show u ᵥ* Matrix.vecMulVec (fun _ : Fin s ↦ (1 : ℂ)) T.complexWeights =
        (u ⬝ᵥ (1 : CVec s)) • T.complexWeights by
        ext j; simp only [Matrix.vecMul, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply,
          smul_eq_mul, Pi.one_apply, mul_one, one_mul, Finset.sum_mul],
      smul_add, huA, smul_smul, smul_smul,
      show w * (ζ / (1 - ζ)) * (u ⬝ᵥ (1 : CVec s)) =
        (ζ / (1 - ζ)) * (w * (u ⬝ᵥ (1 : CVec s))) by ring,
      hfrac, hdot, inv_mul_cancel₀ hR1, one_smul, sub_add_cancel]
  rw [← Matrix.vecMul_one (w • u), ← rkcqPencil_mul_rkcqSymbol hA hinf hζ,
    ← Matrix.vecMul_vecMul, hpen]

/-- Exact contraction identity: `bᵀ A⁻¹ v(w) = R(w) - R(∞)`. -/
theorem dotProduct_invWeights_rkcqRightEigvec {s : ℕ} {T : ButcherTableau s}
    (hA : IsUnit T.matrix.det) {w : ℂ} (hdet : (T.stabilityPencil w).det ≠ 0) :
    dotProduct T.complexWeights (T.complexMatrix⁻¹ *ᵥ rkcqRightEigvec T w) =
      T.stabilityFunction w - (T.stabilityAtInfinity : ℂ) := by
  have hright : (T.complexMatrix⁻¹ + w • (T.stabilityPencil w)⁻¹) * T.stabilityPencil w =
      T.complexMatrix⁻¹ := by
    rw [Matrix.add_mul, Matrix.smul_mul, inv_mul_of_det hdet, stabilityPencil_def, Matrix.mul_sub,
      Matrix.mul_one, Matrix.mul_smul, Matrix.nonsing_inv_mul _ (isUnit_complexMatrix_det hA)]; abel
  have hmat_id : T.complexMatrix⁻¹ * (T.stabilityPencil w)⁻¹ =
      T.complexMatrix⁻¹ + w • (T.stabilityPencil w)⁻¹ := by
    conv_lhs => rw [← hright]
    rw [Matrix.mul_assoc, mul_inv_of_det hdet, Matrix.mul_one]
  rw [rkcqRightEigvec_def, Matrix.mulVec_mulVec, hmat_id, Matrix.add_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_complexWeights_inv hA,
    stabilityFunction_of_det_ne_zero T hdet]; ring

/-- Idempotence of the rank-one projection `Q(w)^2 = Q(w)` whenever `u(w)ᵀ v(w) ≠ 0`. -/
theorem rkcqRankOneProj_idem {s : ℕ} {T : ButcherTableau s} {w : ℂ}
    (hdot : dotProduct (rkcqLeftEigvec T w) (rkcqRightEigvec T w) ≠ 0) :
    rkcqRankOneProj T w * rkcqRankOneProj T w = rkcqRankOneProj T w := by
  rw [rkcqRankOneProj_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    show Matrix.vecMulVec (rkcqRightEigvec T w) (rkcqLeftEigvec T w) *
      Matrix.vecMulVec (rkcqRightEigvec T w) (rkcqLeftEigvec T w) =
      (rkcqLeftEigvec T w ⬝ᵥ rkcqRightEigvec T w) •
        Matrix.vecMulVec (rkcqRightEigvec T w) (rkcqLeftEigvec T w) by
    ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
      dotProduct, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    smul_smul, inv_mul_cancel_right₀ hdot]

/-- Exact commutation of `T.rkcqSymbol (R(w)⁻¹)` with the rank-one projection `Q(w)`. -/
theorem commute_rkcqSymbol_rkcqRankOneProj {s : ℕ} {T : ButcherTableau s}
    (hA : IsUnit T.matrix.det) (hinf : ‖T.stabilityAtInfinity‖ < 1) {w : ℂ}
    (hζ : ‖(T.stabilityFunction w)⁻¹‖ < 1) (hdet : (T.stabilityPencil w).det ≠ 0)
    (hR : T.stabilityFunction w ≠ 0) :
    Commute (T.rkcqSymbol (T.stabilityFunction w)⁻¹) (rkcqRankOneProj T w) := by
  rw [Commute, SemiconjBy, rkcqRankOneProj_def, Matrix.mul_smul, Matrix.smul_mul]; congr 1
  have hv := rkcqSymbol_mulVec_rkcqRightEigvec hA hinf hζ hdet hR
  have hu := rkcqLeftEigvec_vecMul_rkcqSymbol hA hinf hζ hdet hR
  let G := T.rkcqSymbol (T.stabilityFunction w)⁻¹
  let v := rkcqRightEigvec T w; let u := rkcqLeftEigvec T w
  have hl : G * Matrix.vecMulVec v u = w • Matrix.vecMulVec v u := by
    ext i j; rw [show (G * Matrix.vecMulVec v u) i j = (G *ᵥ v) i * u j by
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
        Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, congrFun hv i]
    simp [Matrix.vecMulVec_apply]; ring
  have hr : Matrix.vecMulVec v u * G = w • Matrix.vecMulVec v u := by
    ext i j; rw [show (Matrix.vecMulVec v u * G) i j = v i * (u ᵥ* G) j by
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.vecMul, dotProduct,
        Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, congrFun hu j]
    simp [Matrix.vecMulVec_apply]; ring
  rw [hl, hr]

/-! #### Helpers for the local eigenvalue branch and defect bounds -/
private lemma spectrum_rkcqSplit_cases {s : ℕ} {T : ButcherTableau s}
    (hA : IsUnit T.matrix.det) (hinf : ‖T.stabilityAtInfinity‖ < 1)
    {ζ w : ℂ} {α₀ : ℝ} (hζ : ‖ζ‖ < 1) (hRw : T.stabilityFunction w = ζ⁻¹)
    (hdet : (T.stabilityPencil w).det ≠ 0) (hR : T.stabilityFunction w ≠ 0)
    (hdot : rkcqLeftEigvec T w ⬝ᵥ rkcqRightEigvec T w ≠ 0)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (T.rkcqSymbol ζ * (1 - rkcqRankOneProj T w) +
      (α₀ : ℂ) • rkcqRankOneProj T w)) :
    μ = (α₀ : ℂ) ∨ (μ ∈ spectrum ℂ (T.rkcqSymbol ζ) ∧ μ ≠ w) := by
  have hζ_eq : (T.stabilityFunction w)⁻¹ = ζ := by rw [hRw, inv_inv]
  set Q := rkcqRankOneProj T w; set B := T.rkcqSymbol ζ * (1 - Q) + (α₀ : ℂ) • Q
  obtain ⟨x, hx_ne, hx_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
    ((det_sub_eq_zero_iff_mem_spectrum B μ).mpr hμ)
  have hBx : B *ᵥ x = μ • x := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hx_eq
    exact (sub_eq_zero.mp hx_eq).symm
  have hQidem : Q * Q = Q := rkcqRankOneProj_idem hdot
  have hQcomm : Commute (T.rkcqSymbol ζ) Q :=
    hζ_eq ▸ commute_rkcqSymbol_rkcqRankOneProj hA hinf (hζ_eq.symm ▸ hζ) hdet hR
  have hQB : Q * B = (α₀ : ℂ) • Q := by
    dsimp only [B]; rw [Matrix.mul_add, Matrix.mul_smul, hQidem, ← Matrix.mul_assoc, ← hQcomm.eq,
      Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, hQidem, sub_self, Matrix.mul_zero, zero_add]
  by_cases hQx : Q *ᵥ x = 0
  · right
    have hγx : T.rkcqSymbol ζ *ᵥ x = μ • x := by
      rw [← hBx]; dsimp only [B]
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, hQx, smul_zero, add_zero, Matrix.mul_sub,
        Matrix.mul_one, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hQx,
        Matrix.mulVec_zero, sub_zero]
    refine ⟨(det_sub_eq_zero_iff_mem_spectrum _ _).mp <| Matrix.exists_mulVec_eq_zero_iff.mp
      ⟨x, hx_ne, by rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hγx, sub_self]⟩,
      fun hμw ↦ hx_ne ?_⟩
    rw [hμw] at hγx
    have hpenx : T.rkcqPencil ζ *ᵥ (w • x) = x := by
      rw [← hγx, Matrix.mulVec_mulVec, rkcqPencil_mul_rkcqSymbol hA hinf hζ, Matrix.one_mulVec]
    set κ : ℂ := w * (ζ / (1 - ζ)) * (T.complexWeights ⬝ᵥ x)
    have hstab_x : T.stabilityPencil w *ᵥ x = κ • (1 : CVec s) := by
      rw [rkcqPencil_def, Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.smul_mulVec,
        show Matrix.vecMulVec (fun _ : Fin s ↦ (1 : ℂ)) T.complexWeights *ᵥ x =
          (T.complexWeights ⬝ᵥ x) • (1 : CVec s) from vecMulVec_mulVec _ _ _,
        smul_add, smul_smul, smul_smul] at hpenx
      rw [stabilityPencil_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      exact (eq_sub_of_add_eq' hpenx).symm
    have hx_prop : x = κ • rkcqRightEigvec T w := by
      rw [← Matrix.one_mulVec x, ← inv_mul_of_det hdet, ← Matrix.mulVec_mulVec, hstab_x,
        Matrix.mulVec_smul, rkcqRightEigvec_def]
    have hQv : Q *ᵥ rkcqRightEigvec T w = rkcqRightEigvec T w := by
      dsimp only [Q]; rw [rkcqRankOneProj_def, Matrix.smul_mulVec, vecMulVec_mulVec, smul_smul,
        inv_mul_cancel₀ hdot, one_smul]
    rw [hx_prop, Matrix.mulVec_smul, hQv] at hQx; rw [hx_prop, hQx]
  · left
    have h1 : (α₀ : ℂ) • (Q *ᵥ x) = μ • (Q *ᵥ x) := by
      rw [← Matrix.smul_mulVec, ← hQB, ← Matrix.mulVec_mulVec, hBx, Matrix.mulVec_smul]
    exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, ← h1, sub_self])).resolve_right hQx)
private lemma exists_rkcqSymbolExt_spectral_gap {s p : ℕ} {T : ButcherTableau s}
    (hp : 1 ≤ p) (hord : T.IsOrder p) (hA : IsUnit T.matrix.det) (hast : T.IsAStable)
    (hinf : ‖T.stabilityAtInfinity‖ < 1)
    (himag : ∀ y : ℝ, y ≠ 0 → ‖T.stabilityFunction (I * y)‖ < 1) {r_inj : ℝ} (hr_inj : 0 < r_inj) :
    ∃ δ_gap c_gap M_S : ℝ, 0 < δ_gap ∧ 0 < c_gap ∧ 0 < M_S ∧
      ∀ ζ ∈ closedBall (1 : ℂ) δ_gap, ∀ μ ∈ spectrum ℂ (rkcqSymbolExt T ζ),
        r_inj ≤ ‖μ‖ → c_gap ≤ μ.re ∧ ‖μ‖ ≤ M_S := by
  set δ_S : ℝ := (1 - ‖T.stabilityAtInfinity‖) / 2
  have hδ_S_pos : 0 < δ_S := half_pos (sub_pos.mpr hinf)
  have hS_c : ContinuousOn (rkcqSymbolExt T) (closedBall (1 : ℂ) δ_S) :=
    continuousOn_rkcqSymbolExt T fun ζ hζ ↦ one_sub_mul_stabilityAtInfinity_ne_zero (by
      have hdist : ‖ζ - 1‖ ≤ δ_S := by simpa [mem_closedBall, dist_eq_norm] using hζ
      have hζ_le : ‖ζ‖ ≤ 1 + δ_S := by
        have := norm_add_le (ζ - 1) 1; rw [sub_add_cancel, norm_one] at this; linarith
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hζ_le (norm_nonneg _))
        (by dsimp only [δ_S]; nlinarith))
  obtain ⟨M_S, _, hspec_b⟩ :=
    exists_spectrum_bound_of_isCompact (isCompact_closedBall (1 : ℂ) δ_S) hS_c
  set Box := closedBall (1 : ℂ) δ_S ×ˢ closedBall (0 : ℂ) M_S
  set D : ℂ × ℂ → ℂ := fun q ↦ (q.2 • (1 : CMat s) - rkcqSymbolExt T q.1).det
  have hBox : IsCompact Box := (isCompact_closedBall 1 δ_S).prod (isCompact_closedBall 0 M_S)
  set Z_bad : Set (ℂ × ℂ) := Box ∩ D ⁻¹' {0} ∩ {q : ℂ × ℂ | r_inj ≤ ‖q.2‖ ∧ q.2.re ≤ 0}
  have hZ_comp : IsCompact Z_bad := hBox.of_isClosed_subset
    (((continuousOn_det_sub hS_c).preimage_isClosed_of_isClosed hBox.isClosed
      isClosed_singleton).inter
      ((isClosed_le continuous_const (continuous_norm.comp continuous_snd)).inter
        (isClosed_le (continuous_re.comp continuous_snd) continuous_const)))
    (inter_subset_left.trans inter_subset_left)
  have hδ_pos : ∃ δ_gap : ℝ, 0 < δ_gap ∧ δ_gap ≤ δ_S ∧
      ∀ ζ ∈ closedBall (1 : ℂ) δ_gap, ∀ μ ∈ spectrum ℂ (rkcqSymbolExt T ζ),
        r_inj ≤ ‖μ‖ → 0 < μ.re := by
    by_cases hZb : Z_bad = ∅
    · refine ⟨δ_S, hδ_S_pos, le_rfl, fun ζ hζ μ hμ hr ↦ by_contra fun hle ↦ ?_⟩
      have hm : (ζ, μ) ∈ Z_bad := ⟨⟨⟨hζ, mem_closedBall_zero_iff.mpr (hspec_b ζ hζ μ hμ)⟩,
        (det_sub_eq_zero_iff_mem_spectrum (rkcqSymbolExt T ζ) μ).mpr hμ⟩, hr, not_lt.mp hle⟩
      rw [hZb] at hm; exact hm
    · obtain ⟨q₀, hq₀Z, hq₀_min⟩ := hZ_comp.exists_isMinOn (ne_empty_iff_nonempty.mp hZb)
        (continuous_norm.comp (continuous_fst.sub (continuous_const (y := (1 : ℂ))))).continuousOn
      have hq₀_ne1 : 0 < ‖q₀.1 - 1‖ := norm_pos_iff.mpr <| sub_ne_zero.mpr fun h1 ↦ by
        have hD1 : D (1, q₀.2) = 0 := by
          rw [show (1, q₀.2) = q₀ from Prod.ext h1.symm rfl]; exact hq₀Z.1.2
        have hpos := re_pos_of_mem_spectrum_rkcqSymbolExt hp hord hA hast hinf himag (by simp)
          ((det_sub_eq_zero_iff_mem_spectrum (rkcqSymbolExt T 1) q₀.2).mp hD1)
          (Or.inr fun h0 ↦ by have := hq₀Z.2.1; rw [h0, norm_zero] at this; linarith)
        linarith [hq₀Z.2.2]
      refine ⟨min δ_S (‖q₀.1 - 1‖ / 2), lt_min hδ_S_pos (half_pos hq₀_ne1), min_le_left _ _,
        fun ζ hζ μ hμ hr ↦ by_contra fun hle ↦ ?_⟩
      have hζS := closedBall_subset_closedBall (min_le_left _ _) hζ
      have hmin : ‖q₀.1 - 1‖ ≤ ‖ζ - 1‖ := hq₀_min (a := (ζ, μ))
        ⟨⟨⟨hζS, mem_closedBall_zero_iff.mpr (hspec_b ζ hζS μ hμ)⟩,
          (det_sub_eq_zero_iff_mem_spectrum (rkcqSymbolExt T ζ) μ).mpr hμ⟩, hr, not_lt.mp hle⟩
      have hle2 : ‖ζ - 1‖ ≤ ‖q₀.1 - 1‖ / 2 :=
        (by simpa [mem_closedBall, dist_eq_norm] using hζ : ‖ζ - 1‖ ≤ _).trans (min_le_right _ _)
      linarith
  obtain ⟨δ_gap, hδ_gap_pos, hδ_gap_le, hpos_re⟩ := hδ_pos
  obtain ⟨c_gap, C_gap, hc_gap, hlt, hbd⟩ := exists_pos_re_of_continuousOn_spectrum
    (isCompact_closedBall 1 δ_gap) (hS_c.mono (closedBall_subset_closedBall hδ_gap_le)) hpos_re
  exact ⟨δ_gap, c_gap, C_gap, hδ_gap_pos, hc_gap, hc_gap.trans hlt, hbd⟩
private lemma norm_z_mul_node_le_one {s : ℕ} (T : ButcherTableau s) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / ((∑ j : Fin s, |T.nodes j|) + 1)) (i : Fin s) :
    ‖z * (T.nodes i : ℂ)‖ ≤ 1 ∧ ‖(T.nodes i : ℂ)‖ ≤ (∑ j : Fin s, |T.nodes j|) + 1 := by
  set M_c : ℝ := (∑ j : Fin s, |T.nodes j|) + 1; have hM_c_pos : 0 < M_c := by positivity
  have hnode : ‖(T.nodes i : ℂ)‖ ≤ M_c := by
    rw [norm_real, Real.norm_eq_abs]
    linarith [Finset.single_le_sum (f := fun k : Fin s ↦ |T.nodes k|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ i)]
  refine ⟨?_, hnode⟩; rw [norm_mul]
  exact (mul_le_mul hz hnode (norm_nonneg _) (by positivity)).trans_eq
    (by field_simp [hM_c_pos.ne'])
private lemma exp_tail_bound_nodes {s : ℕ} (T : ButcherTableau s) {n : ℕ} (hn : 0 < n)
    {z : ℂ} (hz : ‖z‖ ≤ 1 / ((∑ j : Fin s, |T.nodes j|) + 1)) (i : Fin s) :
    ‖exp (z * (T.nodes i : ℂ)) -
      ∑ k ∈ Finset.range n, (z * (T.nodes i : ℂ)) ^ k / (k.factorial : ℂ)‖ ≤
      ((∑ j : Fin s, |T.nodes j|) + 1) ^ n *
        ((n.succ : ℝ) * ((n.factorial * n : ℕ) : ℝ)⁻¹) * ‖z‖ ^ n := by
  obtain ⟨hzc, hnode⟩ := norm_z_mul_node_le_one T hz i
  have hpow : ‖z * (T.nodes i : ℂ)‖ ^ n ≤ ‖z‖ ^ n * ((∑ j : Fin s, |T.nodes j|) + 1) ^ n := by
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnode _)
      (pow_nonneg (norm_nonneg _) _)
  have hexp : ‖exp (z * (T.nodes i : ℂ)) -
      ∑ k ∈ Finset.range n, (z * (T.nodes i : ℂ)) ^ k / (k.factorial : ℂ)‖ ≤
      ‖z * (T.nodes i : ℂ)‖ ^ n * ((n.succ : ℝ) * ((n.factorial * n : ℕ) : ℝ)⁻¹) := by
    simpa only [Nat.cast_mul] using exp_bound hzc hn
  exact (hexp.trans (mul_le_mul_of_nonneg_right hpow (by positivity))).trans_eq (by ring)
private lemma exists_stage_order_defect_bound {s q : ℕ} {T : ButcherTableau s}
    (hq : 1 ≤ q) (hstage : T.HasStageOrder q) :
    ∃ δ_s C_s : ℝ, 0 < δ_s ∧ 0 < C_s ∧ ∀ z ∈ closedBall (0 : ℂ) δ_s, (T.stabilityPencil z).det ≠ 0 ∧
      ‖(fun j : Fin s ↦ exp (z * (T.nodes j : ℂ))) - rkcqRightEigvec T z‖ ≤
        C_s * ‖z‖ ^ (q + 1) := by
  let A := T.complexMatrix; set M_c : ℝ := (∑ j : Fin s, |T.nodes j|) + 1
  set δ_s : ℝ := min (1 / M_c) (1 / (2 * (‖A‖ + 1)))
  set K₁ : ℝ := ((q + 1).succ : ℝ) * (((q + 1).factorial * (q + 1) : ℕ) : ℝ)⁻¹
  set K₂ : ℝ := ((q.succ : ℝ) * ((q.factorial * q : ℕ) : ℝ)⁻¹)
  set C_res : ℝ := M_c ^ (q + 1) * K₁ + ‖A‖ * M_c ^ q * K₂
  refine ⟨δ_s, 2 * ‖(1 : CMat s)‖ * C_res + 1,
    lt_min (by positivity) (by positivity), by positivity,
    fun z hz ↦ ?_⟩
  have hz_le : ‖z‖ ≤ δ_s := mem_closedBall_zero_iff.mp hz
  obtain ⟨hdet, hinv_le⟩ :=
    stabilityPencil_det_ne_zero_and_inv_bound T (hz_le.trans (min_le_right _ _))
  refine ⟨hdet, ?_⟩
  let e_vec : CVec s := fun j ↦ exp (z * (T.nodes j : ℂ))
  let E₁ : CVec s := fun i ↦
    e_vec i - ∑ k ∈ Finset.range (q + 1), (z * (T.nodes i : ℂ)) ^ k / (k.factorial : ℂ)
  let E₂ : CVec s := fun j ↦
    e_vec j - ∑ k ∈ Finset.range q, (z * (T.nodes j : ℂ)) ^ k / (k.factorial : ℂ)
  have hres_eq : T.stabilityPencil z *ᵥ e_vec - (1 : CVec s) = E₁ - z • (A *ᵥ E₂) := by
    ext i
    have hpoly : (∑ k ∈ Finset.range (q + 1), (z * (T.nodes i : ℂ)) ^ k / (k.factorial : ℂ)) - 1 -
        z * ∑ j : Fin s, A i j *
          (∑ k ∈ Finset.range q, (z * (T.nodes j : ℂ)) ^ k / (k.factorial : ℂ)) = 0 := by
      rw [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        add_sub_cancel_right]
      have hswap : z * ∑ j : Fin s, A i j *
            (∑ k ∈ Finset.range q, (z * (T.nodes j : ℂ)) ^ k / (k.factorial : ℂ)) =
          ∑ k ∈ Finset.range q, (z ^ (k + 1) / (k.factorial : ℂ)) *
            ∑ j : Fin s, A i j * (T.nodes j : ℂ) ^ k := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
          rw [mul_pow, pow_succ']; ring
      rw [hswap, sub_eq_zero]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hstC : (∑ j : Fin s, A i j * (T.nodes j : ℂ) ^ k) =
          (T.nodes i : ℂ) ^ (k + 1) / ((k + 1 : ℕ) : ℂ) := by
        simpa [A, complexMatrix_apply] using congrArg Complex.ofReal <|
          (hasStageOrder_iff.mp hstage) i (k + 1) (Nat.succ_pos k)
            (by have := Finset.mem_range.mp hk; omega)
      rw [hstC, mul_pow, Nat.factorial_succ]
      have h1 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      push_cast at h2 ⊢; field_simp [h1, h2]
    have hdiff : e_vec i - 1 - z * ∑ j : Fin s, A i j * e_vec j -
        (E₁ i - z * ∑ j : Fin s, A i j * E₂ j) =
        (∑ k ∈ Finset.range (q + 1), (z * (T.nodes i : ℂ)) ^ k / (k.factorial : ℂ)) - 1 -
        z * ∑ j : Fin s, A i j *
          (∑ k ∈ Finset.range q, (z * (T.nodes j : ℂ)) ^ k / (k.factorial : ℂ)) := by
      dsimp only [E₁, E₂, e_vec]; simp_rw [mul_sub, Finset.sum_sub_distrib, mul_sub]; ring
    rw [show (T.stabilityPencil z *ᵥ e_vec - (1 : CVec s)) i =
        e_vec i - 1 - z * ∑ j : Fin s, A i j * e_vec j by
        simp [A, stabilityPencil_def, Matrix.sub_mulVec, Matrix.smul_mulVec,
          Matrix.mulVec, dotProduct]; ring,
      show (E₁ - z • (A *ᵥ E₂)) i = E₁ i - z * ∑ j : Fin s, A i j * E₂ j by
        simp [Matrix.mulVec, dotProduct]]
    exact sub_eq_zero.mp (hdiff.trans hpoly)
  have hE₁ : ‖E₁‖ ≤ M_c ^ (q + 1) * K₁ * ‖z‖ ^ (q + 1) :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦
      exp_tail_bound_nodes T (n := q + 1) (Nat.succ_pos q) (hz_le.trans (min_le_left _ _)) i
  have hE₂ : ‖E₂‖ ≤ M_c ^ q * K₂ * ‖z‖ ^ q :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦
      exp_tail_bound_nodes T (n := q) (by omega) (hz_le.trans (min_le_left _ _)) j
  have hres_n : ‖E₁ - z • (A *ᵥ E₂)‖ ≤ C_res * ‖z‖ ^ (q + 1) := by
    have h2 : ‖z • (A *ᵥ E₂)‖ ≤ ‖A‖ * M_c ^ q * K₂ * ‖z‖ ^ (q + 1) := by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left (mulVec_norm_le le_rfl hE₂) (norm_nonneg _)).trans_eq
        (by rw [pow_succ']; ring)
    exact (norm_sub_le _ _).trans (by dsimp only [C_res]; linarith)
  rw [show e_vec - rkcqRightEigvec T z = (T.stabilityPencil z)⁻¹ *ᵥ (E₁ - z • (A *ᵥ E₂)) by
    rw [← hres_eq, Matrix.mulVec_sub, Matrix.mulVec_mulVec, inv_mul_of_det hdet, Matrix.one_mulVec,
      rkcqRightEigvec_def]]
  have h1 := mulVec_norm_le hinv_le hres_n; nlinarith [pow_nonneg (norm_nonneg z) (q + 1)]
private lemma exists_classical_order_defect_bound {s p : ℕ} {T : ButcherTableau s}
    (hp : 1 ≤ p) (hord : T.IsOrder p) (hnc : T.IsNodeConsistent) :
    ∃ δ_c C_c : ℝ, 0 < δ_c ∧ 0 < C_c ∧ ∀ z ∈ closedBall (0 : ℂ) δ_c, (T.stabilityPencil z).det ≠ 0 ∧
      ‖rkcqLeftEigvec T z ⬝ᵥ ((fun j : Fin s ↦ exp (z * (T.nodes j : ℂ))) - rkcqRightEigvec T z)‖ ≤
        C_c * ‖z‖ ^ p := by
  let A := T.complexMatrix; let b := T.complexWeights
  let cv : ℕ → CVec s := fun l i ↦ (T.nodes i : ℂ) ^ l
  set M_c : ℝ := (∑ j : Fin s, |T.nodes j|) + 1
  set δ_c : ℝ := min 1 (min (1 / M_c) (1 / (2 * (‖A‖ + 1))))
  set B_b : ℝ := ∑ i : Fin s, ‖b i‖; set I1 : ℝ := ‖(1 : CMat s)‖
  set S_n : ℝ := ∑ j ∈ Finset.range p, ‖A ^ j‖
  set K_p : ℝ := ((p.succ : ℝ) * ((p.factorial * p : ℕ) : ℝ)⁻¹)
  set C_tail : ℝ := ∑ q ∈ Finset.range p ×ˢ Finset.range p,
      (‖b ⬝ᵥ (A ^ q.1 *ᵥ cv q.2)‖ / (q.2.factorial : ℝ) + ‖b ⬝ᵥ (A ^ (q.1 + q.2) *ᵥ (1 : CVec s))‖)
  set C_rem : ℝ := B_b * (S_n * (M_c ^ p * K_p) + (2 * I1) * ‖A ^ p‖ * Real.exp 1 +
      (S_n + 2 * I1) * ((2 * I1) * ‖A ^ p‖) * ‖(1 : CVec s)‖)
  refine ⟨δ_c, C_tail + C_rem + 1, lt_min zero_lt_one (lt_min (by positivity) (by positivity)),
    by positivity, fun z hz ↦ ?_⟩
  have ⟨hz_le1, hz_Mc, hz_A⟩ : ‖z‖ ≤ 1 ∧ ‖z‖ ≤ 1 / M_c ∧ ‖z‖ ≤ 1 / (2 * (‖A‖ + 1)) := by
    simpa only [mem_closedBall_zero_iff, δ_c, le_min_iff] using hz
  obtain ⟨hdet, hinv_le⟩ := stabilityPencil_det_ne_zero_and_inv_bound T hz_A; refine ⟨hdet, ?_⟩
  set M_inv := (T.stabilityPencil z)⁻¹; set S_p : CMat s := ∑ j ∈ Finset.range p, z ^ j • A ^ j
  set R_p : CMat s := M_inv * (z ^ p • A ^ p)
  have hMinv : M_inv = S_p + R_p := geom_sum_stabilityPencil_inv T hdet p
  let e_vec : CVec s := fun j ↦ exp (z * (T.nodes j : ℂ))
  let P_p : CVec s := fun j ↦ ∑ l ∈ Finset.range p, (z * (T.nodes j : ℂ)) ^ l / (l.factorial : ℂ)
  let Δ_p : CVec s := e_vec - P_p
  have hS_le : ‖S_p‖ ≤ S_n := (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
    rw [norm_smul, norm_pow]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hz_le1) (norm_nonneg _)).trans_eq
      (one_mul _)
  have hR_le : ‖R_p‖ ≤ (2 * I1) * ‖A ^ p‖ * ‖z‖ ^ p := by
    have h1 : ‖z ^ p • A ^ p‖ ≤ ‖z‖ ^ p * ‖A ^ p‖ := by rw [norm_smul, norm_pow]
    exact (mul_norm_le hinv_le h1).trans_eq (by dsimp only [I1]; ring)
  have hΔ_le : ‖Δ_p‖ ≤ M_c ^ p * K_p * ‖z‖ ^ p :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ exp_tail_bound_nodes T (by omega) hz_Mc j
  have he_le : ‖e_vec‖ ≤ Real.exp 1 := (pi_norm_le_iff_of_nonneg (Real.exp_pos 1).le).mpr fun j ↦ by
    rw [norm_exp]
    exact Real.exp_le_exp.mpr ((re_le_norm _).trans (norm_z_mul_node_le_one T hz_Mc j).1)
  have hsplit : rkcqLeftEigvec T z ⬝ᵥ (e_vec - rkcqRightEigvec T z) =
      (b ⬝ᵥ (S_p *ᵥ P_p) - b ⬝ᵥ ((S_p * S_p) *ᵥ 1)) +
      b ⬝ᵥ (S_p *ᵥ Δ_p + R_p *ᵥ e_vec - (S_p * R_p) *ᵥ 1 - (R_p * M_inv) *ᵥ 1) := by
    rw [rkcqLeftEigvec_def, rkcqRightEigvec_def, ← Matrix.dotProduct_mulVec]
    have hM1 : M_inv *ᵥ e_vec = S_p *ᵥ P_p + S_p *ᵥ Δ_p + R_p *ᵥ e_vec := by
      conv_lhs => rw [hMinv, Matrix.add_mulVec]; arg 1; rw [show e_vec = P_p + Δ_p by
        dsimp only [Δ_p]; abel, Matrix.mulVec_add]
    have hM2 : M_inv *ᵥ (M_inv *ᵥ (1 : CVec s)) =
        (S_p * S_p) *ᵥ 1 + (S_p * R_p) *ᵥ 1 + (R_p * M_inv) *ᵥ 1 := by
      rw [Matrix.mulVec_mulVec, show M_inv * M_inv = S_p * S_p + S_p * R_p + R_p * M_inv by
        conv_lhs => arg 1; rw [hMinv]
        rw [Matrix.add_mul]; conv_lhs => arg 1; rw [hMinv, Matrix.mul_add],
        Matrix.add_mulVec, Matrix.add_mulVec]
    change b ⬝ᵥ (M_inv *ᵥ (e_vec - M_inv *ᵥ 1)) = _
    rw [Matrix.mulVec_sub, hM1, hM2, show (S_p *ᵥ P_p + S_p *ᵥ Δ_p + R_p *ᵥ e_vec) -
      ((S_p * S_p) *ᵥ 1 + (S_p * R_p) *ᵥ 1 + (R_p * M_inv) *ᵥ 1) = (S_p *ᵥ P_p - (S_p * S_p) *ᵥ 1) +
        (S_p *ᵥ Δ_p + R_p *ᵥ e_vec - (S_p * R_p) *ᵥ 1 - (R_p * M_inv) *ᵥ 1) by abel,
      dotProduct_add, dotProduct_sub]
  let f₁ : ℕ × ℕ → ℂ := fun q ↦
    (z ^ (q.1 + q.2) / (q.2.factorial : ℂ)) * (b ⬝ᵥ (A ^ q.1 *ᵥ cv q.2))
  let f₂ : ℕ × ℕ → ℂ := fun q ↦ z ^ (q.1 + q.2) * (b ⬝ᵥ (A ^ (q.1 + q.2) *ᵥ (1 : CVec s)))
  have hSP_eq : b ⬝ᵥ (S_p *ᵥ P_p) = ∑ q ∈ Finset.range p ×ˢ Finset.range p, f₁ q := by
    rw [Finset.sum_product, sum_smul_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul, show A ^ j *ᵥ P_p =
      ∑ l ∈ Finset.range p, (z ^ l / (l.factorial : ℂ)) • (A ^ j *ᵥ cv l) by
      ext i; simp only [P_p, cv, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pow]; ring,
      dotProduct_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [f₁]; rw [dotProduct_smul, smul_eq_mul, pow_add]; ring
  have hSS_eq : b ⬝ᵥ ((S_p * S_p) *ᵥ (1 : CVec s)) =
      ∑ q ∈ Finset.range p ×ˢ Finset.range p, f₂ q := by
    rw [show S_p * S_p =
        ∑ q ∈ Finset.range p ×ˢ Finset.range p, z ^ (q.1 + q.2) • A ^ (q.1 + q.2) by
      rw [Finset.sum_product]; dsimp only [S_p]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_mul_smul_comm, ← pow_add, ← pow_add],
      sum_smul_mulVec, dotProduct_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [dotProduct_smul, smul_eq_mul]
  have hpoly_le : ‖b ⬝ᵥ (S_p *ᵥ P_p) - b ⬝ᵥ ((S_p * S_p) *ᵥ 1)‖ ≤ C_tail * ‖z‖ ^ p := by
    rw [hSP_eq, hSS_eq, ← Finset.sum_sub_distrib, ← Finset.sum_filter_add_sum_filter_not
      (Finset.range p ×ˢ Finset.range p) (fun q ↦ q.1 + q.2 < p),
      Finset.sum_eq_zero fun q hq ↦ by
        have hlt : q.1 + q.2 < p := (Finset.mem_filter.mp hq).2; dsimp only [f₁, f₂, A, b, cv]
        rw [show (fun i : Fin s ↦ (T.nodes i : ℂ) ^ q.2) = fun i ↦ (((T.nodes i ^ q.2 : ℝ) : ℂ))
            by ext i; push_cast; rfl,
          dotProduct_complexWeights_pow_mulVec, treeWeight_tallBushy hord hnc (by omega),
          show (1 : CVec s) = fun i ↦ (((1 : Fin s → ℝ) i : ℝ) : ℂ) by ext; simp,
          dotProduct_complexWeights_pow_mulVec, treeWeight_tall hord (by omega)]
        have hfac_ne : (q.2.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        push_cast; field_simp [hfac_ne]; ring, zero_add]
    refine (((norm_sum_le _ _).trans <| Finset.sum_le_sum fun q hq ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
        positivity)).trans_eq (Finset.sum_mul _ _ _).symm
    have hpow : ‖z‖ ^ (q.1 + q.2) ≤ ‖z‖ ^ p := pow_le_pow_of_le_one (norm_nonneg _) hz_le1
      (Nat.le_of_not_lt (Finset.mem_filter.mp hq).2)
    have h1 : ‖f₁ q‖ ≤ (‖b ⬝ᵥ (A ^ q.1 *ᵥ cv q.2)‖ / (q.2.factorial : ℝ)) * ‖z‖ ^ p := by
      dsimp only [f₁]; rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
      exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow (by positivity))
        (norm_nonneg _)).trans_eq (by ring)
    have h2 : ‖f₂ q‖ ≤ ‖b ⬝ᵥ (A ^ (q.1 + q.2) *ᵥ (1 : CVec s))‖ * ‖z‖ ^ p := by
      dsimp only [f₂]; rw [norm_mul, norm_pow, mul_comm]
      exact mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    exact (norm_sub_le _ _).trans (by linarith)
  have hrem_le : ‖b ⬝ᵥ (S_p *ᵥ Δ_p + R_p *ᵥ e_vec - (S_p * R_p) *ᵥ 1 - (R_p * M_inv) *ᵥ 1)‖ ≤
      C_rem * ‖z‖ ^ p := by
    have h1 := mulVec_norm_le hS_le hΔ_le; have h2 := mulVec_norm_le hR_le he_le
    have h3 := mulVec_norm_le (mul_norm_le hS_le hR_le) (le_refl ‖(1 : CVec s)‖)
    have h4 := mulVec_norm_le (mul_norm_le hR_le hinv_le) (le_refl ‖(1 : CVec s)‖)
    refine (norm_dotProduct_le _ _).trans ((mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans <|
      (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl).trans
        (by linarith : _ ≤ (S_n * (M_c ^ p * K_p) + (2 * I1) * ‖A ^ p‖ * Real.exp 1 +
          (S_n + 2 * I1) * ((2 * I1) * ‖A ^ p‖) * ‖(1 : CVec s)‖) * ‖z‖ ^ p))
      (by positivity)).trans_eq (by dsimp only [C_rem, B_b]; ring))
  rw [hsplit]; have := (norm_add_le _ _).trans (add_le_add hpoly_le hrem_le)
  nlinarith [pow_nonneg (norm_nonneg z) p]
private lemma exists_local_proj_bounds {s p : ℕ} {T : ButcherTableau s}
    (hp : 1 ≤ p) (hord : T.IsOrder p) :
    ∃ r_eig C_proj : ℝ, 0 < r_eig ∧ 0 < C_proj ∧ ∀ w ∈ closedBall (0 : ℂ) r_eig,
      (T.stabilityPencil w).det ≠ 0 ∧ ‖(T.stabilityPencil w)⁻¹‖ ≤ 2 * ‖(1 : CMat s)‖ ∧
      (1 / 2 : ℝ) ≤ ‖rkcqLeftEigvec T w ⬝ᵥ rkcqRightEigvec T w‖ ∧ ‖rkcqRankOneProj T w‖ ≤ C_proj ∧
      ‖(1 : CMat s) - rkcqRankOneProj T w‖ ≤ C_proj ∧
      ‖(rkcqLeftEigvec T w ⬝ᵥ rkcqRightEigvec T w)⁻¹‖ ≤ C_proj := by
  let P := T.stabilityPencil; let v := rkcqRightEigvec T; let u := rkcqLeftEigvec T
  set r_pen : ℝ := 1 / (2 * (‖T.complexMatrix‖ + 1)); have hr_pen : 0 < r_pen := by positivity
  have hdet_pen : ∀ w ∈ closedBall (0 : ℂ) r_pen, (P w).det ≠ 0 ∧
      ‖(P w)⁻¹‖ ≤ 2 * ‖(1 : CMat s)‖ := fun w hw ↦
    stabilityPencil_det_ne_zero_and_inv_bound T (mem_closedBall_zero_iff.mp hw)
  have hP_c : Continuous P := by
    rw [show P = fun x ↦ 1 - x • T.complexMatrix from funext (stabilityPencil_def T)]
    exact continuous_const.sub (continuous_id.smul continuous_const)
  have hinv_c : ContinuousOn (fun w : ℂ ↦ (P w)⁻¹) (closedBall 0 r_pen) := fun w hw ↦
    ((continuousAt_inv_of_det (hdet_pen w hw).1).comp hP_c.continuousAt).continuousWithinAt
  have hv_c : ContinuousOn v (closedBall (0 : ℂ) r_pen) := by
    rw [show v = fun x ↦ (P x)⁻¹ *ᵥ 1 from funext (rkcqRightEigvec_def T)]
    exact continuousOn_iff_continuous_domRestrict.mpr
      ((continuousOn_iff_continuous_domRestrict.mp hinv_c).matrix_mulVec continuous_const)
  have hu_c : ContinuousOn u (closedBall (0 : ℂ) r_pen) := by
    rw [show u = fun x ↦ T.complexWeights ᵥ* (P x)⁻¹ from funext (rkcqLeftEigvec_def T)]
    exact continuousOn_iff_continuous_domRestrict.mpr
      (continuous_const.matrix_vecMul (continuousOn_iff_continuous_domRestrict.mp hinv_c))
  have hdot_c : ContinuousOn (fun w ↦ u w ⬝ᵥ v w) (closedBall (0 : ℂ) r_pen) :=
    continuousOn_iff_continuous_domRestrict.mpr
      ((continuousOn_iff_continuous_domRestrict.mp hu_c).dotProduct
        (continuousOn_iff_continuous_domRestrict.mp hv_c))
  have hdot0 : u 0 ⬝ᵥ v 0 = 1 := by
    dsimp only [u, v]; rw [rkcqLeftEigvec_zero, rkcqRightEigvec_zero]
    simpa [dotProduct, complexWeights_apply] using congrArg Complex.ofReal
      (isOrderOne_iff.mp ((isOrder_one_iff_isOrderOne T).mp (hord.mono hp)))
  obtain ⟨r_dot, hr_dot_pos, hr_dot⟩ :=
    continuousAt_iff.mp (hdot_c.continuousAt (closedBall_mem_nhds 0 hr_pen)) (1 / 2) (by norm_num)
  set r_eig : ℝ := min r_pen (r_dot / 2)
  have hsub := closedBall_subset_closedBall (x := (0 : ℂ)) (min_le_left r_pen (r_dot / 2))
  have hhalf : ∀ w ∈ closedBall (0 : ℂ) r_eig, (1 / 2 : ℝ) ≤ ‖u w ⬝ᵥ v w‖ := fun w hw ↦ by
    have hd : ‖u w ⬝ᵥ v w - 1‖ < 1 / 2 := by
      simpa [dist_eq_norm, hdot0] using hr_dot (lt_of_le_of_lt (mem_closedBall.mp hw)
        (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_dot_pos)))
    have htri := norm_sub_norm_le (1 : ℂ) (u w ⬝ᵥ v w)
    rw [norm_one, norm_sub_rev] at htri; linarith
  have hQ_c : ContinuousOn (rkcqRankOneProj T) (closedBall (0 : ℂ) r_eig) := by
    rw [funext (rkcqRankOneProj_def T)]
    exact (ContinuousOn.inv₀ (hdot_c.mono hsub) fun w hw h0 ↦ by
      have := hhalf w hw; rw [h0, norm_zero] at this; linarith).smul <|
      continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
        ((continuous_apply i).comp_continuousOn (hv_c.mono hsub)).mul
          ((continuous_apply j).comp_continuousOn (hu_c.mono hsub))
  obtain ⟨M_Q, hM_Q⟩ := (isCompact_closedBall (0 : ℂ) r_eig).exists_bound_of_continuousOn hQ_c
  refine ⟨r_eig, max (max M_Q 0 + ‖(1 : CMat s)‖) 2, lt_min hr_pen (half_pos hr_dot_pos),
    lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun w hw ↦ ?_⟩
  have hp_w := hdet_pen w (hsub hw); have hh_w := hhalf w hw; have hq_w := hM_Q w hw
  refine ⟨hp_w.1, hp_w.2, hh_w,
    (by linarith [le_max_left M_Q 0, norm_nonneg (1 : CMat s)] :
      ‖rkcqRankOneProj T w‖ ≤ max M_Q 0 + ‖(1 : CMat s)‖).trans (le_max_left _ _),
    ((norm_sub_le _ _).trans (by linarith [le_max_left M_Q 0])).trans (le_max_left _ _), ?_⟩
  rw [norm_inv]
  exact ((inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith) : _ ≤ (2 : ℝ)).trans
    (le_max_right _ _)
private lemma norm_stabilityPencil_inv_sub_le {s : ℕ} (T : ButcherTableau s) {z w : ℂ} {B : ℝ}
    (hz : (T.stabilityPencil z).det ≠ 0) (hw : (T.stabilityPencil w).det ≠ 0)
    (hBz : ‖(T.stabilityPencil z)⁻¹‖ ≤ B) (hBw : ‖(T.stabilityPencil w)⁻¹‖ ≤ B) :
    ‖(T.stabilityPencil z)⁻¹ - (T.stabilityPencil w)⁻¹‖ ≤ B * ‖T.complexMatrix‖ * B * ‖w - z‖ := by
  have heq : (T.stabilityPencil z)⁻¹ - (T.stabilityPencil w)⁻¹ =
      (z - w) • ((T.stabilityPencil z)⁻¹ * T.complexMatrix * (T.stabilityPencil w)⁻¹) := by
    rw [show (T.stabilityPencil z)⁻¹ - (T.stabilityPencil w)⁻¹ =
        (T.stabilityPencil z)⁻¹ * (T.stabilityPencil w - T.stabilityPencil z) *
          (T.stabilityPencil w)⁻¹ by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, mul_inv_of_det hw, Matrix.mul_one,
          inv_mul_of_det hz, Matrix.one_mul],
      show T.stabilityPencil w - T.stabilityPencil z = (z - w) • T.complexMatrix by
        rw [stabilityPencil_def, stabilityPencil_def, sub_smul]; abel,
      Matrix.mul_smul, Matrix.smul_mul]
  rw [heq, norm_smul, norm_sub_rev, mul_comm]
  exact mul_le_mul_of_nonneg_right (mul_norm_le (mul_norm_le hBz le_rfl) hBw) (norm_nonneg _)

/-- Local eigenvalue branch `lam(ζ) = R⁻¹(ζ⁻¹)`, uniform rank-one projection bounds, spectral gap
for `γ(ζ)(1 - Q(lam ζ)) + α₀ Q(lam ζ)`, and classical/stage-order defect estimates near `ζ = 1`. -/
theorem exists_rkcqLocalBranch {s p q : ℕ} {T : ButcherTableau s}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hqp : q ≤ p) (hord : T.IsOrder p) (hstage : T.HasStageOrder q)
    (hA : IsUnit T.matrix.det) (hast : T.IsAStable) (hinf : ‖T.stabilityAtInfinity‖ < 1)
    (himag : ∀ y : ℝ, y ≠ 0 → ‖T.stabilityFunction (I * y)‖ < 1) :
    ∃ (δ₁ δ₀ c₂ C₂ α₀ C_ord C_stg C_proj : ℝ) (lam : ℂ → ℂ),
      0 < δ₁ ∧ 0 < δ₀ ∧ 0 < c₂ ∧ c₂ < C₂ ∧ 2 * c₂ < α₀ ∧ α₀ < C₂ ∧
      0 < C_ord ∧ 0 < C_stg ∧ 0 < C_proj ∧
      (∀ ζ ∈ closedBall (1 : ℂ) δ₁, ‖ζ‖ < 1 →
        T.stabilityFunction (lam ζ) = ζ⁻¹ ∧
        (T.stabilityPencil (lam ζ)).det ≠ 0 ∧
        T.stabilityFunction (lam ζ) ≠ 0 ∧
        ‖lam ζ‖ ≤ c₂ ∧
        dotProduct (rkcqLeftEigvec T (lam ζ)) (rkcqRightEigvec T (lam ζ)) ≠ 0 ∧
        ‖rkcqRankOneProj T (lam ζ)‖ ≤ C_proj ∧
        ‖(1 : Matrix (Fin s) (Fin s) ℂ) - rkcqRankOneProj T (lam ζ)‖ ≤ C_proj ∧
        (∀ μ ∈ spectrum ℂ (T.rkcqSymbol ζ * (1 - rkcqRankOneProj T (lam ζ)) +
            (α₀ : ℂ) • rkcqRankOneProj T (lam ζ)),
          2 * c₂ ≤ μ.re ∧ ‖μ‖ ≤ C₂)) ∧
      (∀ z ∈ closedBall (0 : ℂ) δ₀, 0 < z.re →
        exp (-z) ∈ closedBall (1 : ℂ) δ₁ ∧
        ‖exp (-z)‖ < 1 ∧
        ‖lam (exp (-z)) - z‖ ≤ C_ord * ‖z‖ ^ (p + 1) ∧
        ‖(fun j : Fin s ↦ exp (z * (T.nodes j : ℂ))) -
            rkcqRightEigvec T (lam (exp (-z)))‖ ≤ C_stg * ‖z‖ ^ (q + 1) ∧
        ‖dotProduct (rkcqLeftEigvec T (lam (exp (-z))))
            ((fun j : Fin s ↦ exp (z * (T.nodes j : ℂ))) -
              rkcqRightEigvec T (lam (exp (-z))))‖ ≤ C_ord * ‖z‖ ^ p ∧
        ‖(dotProduct (rkcqLeftEigvec T (lam (exp (-z))))
            (rkcqRightEigvec T (lam (exp (-z)))))⁻¹‖ ≤ C_proj) := by
  let R := T.stabilityFunction; let P := T.stabilityPencil
  let v := rkcqRightEigvec T; let u := rkcqLeftEigvec T; let Q := rkcqRankOneProj T
  have hR0 := hasStrictDerivAt_stabilityFunction_zero hp hord
  let g : ℂ → ℂ := hR0.localInverse R 1 0 one_ne_zero; let lam : ℂ → ℂ := fun ζ ↦ g ζ⁻¹
  have hg1 : HasStrictDerivAt g 1 1 := by
    simpa [g, R, stabilityFunction_zero] using hR0.to_localInverse
  have hlam1 : lam 1 = 0 := by
    simpa [lam, g, R, stabilityFunction_zero] using
      (hR0.eventually_left_inverse one_ne_zero).self_of_nhds
  obtain ⟨r_left, hr_l, hr_left⟩ :=
    Metric.eventually_nhds_iff.mp (hR0.eventually_left_inverse one_ne_zero)
  obtain ⟨r_loc, C_proj, hr_loc, hC_proj, hloc⟩ := exists_local_proj_bounds hp hord
  set r_eig : ℝ := min r_loc (r_left / 2); have hr_eig : 0 < r_eig := lt_min hr_loc (half_pos hr_l)
  obtain ⟨δ_gap, c_gap, M_S, hδ_gap, hc_gap, _, hgap⟩ :=
    exists_rkcqSymbolExt_spectral_gap hp hord hA hast hinf himag hr_eig
  set c₂ : ℝ := min (c_gap / 2) r_eig; have hc₂ : 0 < c₂ := lt_min (half_pos hc_gap) hr_eig
  set α₀ : ℝ := 3 * c₂; set C₂ : ℝ := max M_S (4 * c₂)
  obtain ⟨r₁, hr₁, hr₁_ev⟩ := Metric.eventually_nhds_iff.mp (show ∀ᶠ ζ : ℂ in 𝓝 1,
      ζ ≠ 0 ∧ ζ ∈ closedBall (1 : ℂ) δ_gap ∧ R (lam ζ) = ζ⁻¹ ∧ ‖lam ζ‖ ≤ c₂ by
    have hlam_c : ContinuousAt lam 1 :=
      (by simpa [inv_one] using hg1.hasDerivAt.continuousAt : ContinuousAt g (1 : ℂ)⁻¹).comp
        (continuousAt_inv₀ one_ne_zero)
    filter_upwards [eventually_ne_nhds (one_ne_zero : (1 : ℂ) ≠ 0), closedBall_mem_nhds 1 hδ_gap,
      (continuousAt_inv₀ (one_ne_zero : (1 : ℂ) ≠ 0)).tendsto.eventually
        (by simpa [inv_one, stabilityFunction_zero] using hR0.eventually_right_inverse one_ne_zero),
      hlam_c.eventually (closedBall_mem_nhds (lam 1) hc₂)] with ζ h1 h2 h3 h4
    exact ⟨h1, h2, h3, by rwa [hlam1, dist_zero_right] at h4⟩)
  set δ₁ : ℝ := r₁ / 2; have hδ₁ : 0 < δ₁ := half_pos hr₁
  have hblock1 : ∀ ζ ∈ closedBall (1 : ℂ) δ₁, ‖ζ‖ < 1 →
      R (lam ζ) = ζ⁻¹ ∧ (P (lam ζ)).det ≠ 0 ∧ R (lam ζ) ≠ 0 ∧ ‖lam ζ‖ ≤ c₂ ∧
      u (lam ζ) ⬝ᵥ v (lam ζ) ≠ 0 ∧ ‖Q (lam ζ)‖ ≤ C_proj ∧ ‖(1 : CMat s) - Q (lam ζ)‖ ≤ C_proj ∧
      (∀ μ ∈ spectrum ℂ (T.rkcqSymbol ζ * (1 - Q (lam ζ)) + (α₀ : ℂ) • Q (lam ζ)),
        2 * c₂ ≤ μ.re ∧ ‖μ‖ ≤ C₂) := fun ζ hζ hζ_lt1 ↦ by
    obtain ⟨hζ0, hζ_gap, hRlam, hlam_n⟩ :=
      hr₁_ev ((mem_closedBall.mp hζ).trans_lt (half_lt_self hr₁))
    have hl := hloc (lam ζ) (mem_closedBall_zero_iff.mpr
      (hlam_n.trans ((min_le_right _ _).trans (min_le_left _ _))))
    have hRne : R (lam ζ) ≠ 0 := by rw [hRlam]; exact inv_ne_zero hζ0
    have hdot_ne : u (lam ζ) ⬝ᵥ v (lam ζ) ≠ 0 := fun h0 ↦ by
      have := hl.2.2.1; rw [h0, norm_zero] at this; linarith
    refine ⟨hRlam, hl.1, hRne, hlam_n, hdot_ne, hl.2.2.2.1, hl.2.2.2.2.1, fun μ hμ ↦ ?_⟩
    rcases spectrum_rkcqSplit_cases hA hinf hζ_lt1 hRlam hl.1 hRne hdot_ne hμ with
        rfl | ⟨hμ_sp, hμ_ne⟩
    · exact ⟨by simp [α₀]; linarith, by
        rw [norm_real, Real.norm_of_nonneg (by positivity)]
        exact (show α₀ ≤ 4 * c₂ by dsimp only [α₀]; linarith).trans (le_max_right _ _)⟩
    · have hμ_ge : r_eig ≤ ‖μ‖ := by_contra fun hlt ↦ by
        push Not at hlt
        have hdet_μ := (hloc μ (mem_closedBall_zero_iff.mpr (hlt.le.trans (min_le_left _ _)))).1
        have hdet_eq := det_sub_smul_rkcqSymbol_mul_eq hA hinf hζ_lt1 hdet_μ
        rw [(det_sub_eq_zero_iff_mem_spectrum _ _).mpr hμ_sp, zero_mul] at hdet_eq
        have hζ1 : ζ ≠ 1 := fun h ↦ by rw [h, norm_one] at hζ_lt1; exact lt_irrefl 1 hζ_lt1
        have hRμ : R μ = ζ⁻¹ := eq_inv_of_mul_eq_one_right (by
          have := (mul_eq_zero.mp ((div_eq_zero_iff.mp hdet_eq.symm).resolve_right
            (sub_ne_zero.mpr hζ1.symm))).resolve_left
              (mul_ne_zero (pow_ne_zero s (by norm_num)) hdet_μ)
          linear_combination -this)
        have hμ_l : dist μ 0 < r_left := by
          rw [dist_zero_right]
          exact hlt.trans_le ((min_le_right _ _).trans (half_lt_self hr_l).le)
        exact hμ_ne ((hr_left hμ_l).symm.trans (by dsimp only [R] at hRμ; rw [hRμ]))
      have heq_ext : T.rkcqSymbol ζ = rkcqSymbolExt T ζ :=
        rkcqSymbol_eq_shermanMorrison hA hinf hζ_lt1
      obtain ⟨hre, hnorm⟩ := hgap ζ hζ_gap μ (by rwa [← heq_ext]) hμ_ge
      exact ⟨(show 2 * c₂ ≤ c_gap by have := min_le_left (c_gap / 2) r_eig; linarith).trans hre,
        hnorm.trans (le_max_left _ _)⟩
  obtain ⟨δ_R, hδ_R, C_R, hC_R, hR_approx⟩ := exists_norm_stabilityFunction_sub_cexp_le hp hord
  obtain ⟨δ_s, C_s, hδ_s, _, hstg_z⟩ := exists_stage_order_defect_bound hq hstage
  obtain ⟨δ_c, C_c, hδ_c, _, hord_z⟩ :=
    exists_classical_order_defect_bound hp hord (isNodeConsistent_of_hasStageOrder hq hstage)
  obtain ⟨r₀, hr₀, hr₀_ev⟩ := Metric.eventually_nhds_iff.mp (show ∀ᶠ z : ℂ in 𝓝 0,
      ‖z‖ ≤ 1 ∧ z ∈ ball (0 : ℂ) δ_R ∧ z ∈ closedBall (0 : ℂ) δ_s ∧ z ∈ closedBall (0 : ℂ) δ_c ∧
      z ∈ closedBall (0 : ℂ) r_loc ∧ g (R z) = z ∧ exp (-z) ∈ closedBall (1 : ℂ) δ₁ ∧
      ‖g (exp z) - g (R z) - (exp z - R z)‖ ≤ ‖exp z - R z‖ by
    have hlip_ev : ∀ᶠ z : ℂ in 𝓝 0, ‖g (exp z) - g (R z) - (exp z - R z)‖ ≤ ‖exp z - R z‖ := by
      filter_upwards
        [(continuous_exp.continuousAt.prodMk hR0.hasDerivAt.continuousAt).eventually
          (by simpa [exp_zero, R, stabilityFunction_zero] using
            Asymptotics.isLittleO_iff.mp hg1.isLittleO (by norm_num : (0 : ℝ) < 1))] with z hz
      simpa only [one_mul, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_one] using hz
    filter_upwards [closedBall_mem_nhds (0 : ℂ) zero_lt_one, ball_mem_nhds 0 hδ_R,
      closedBall_mem_nhds 0 hδ_s, closedBall_mem_nhds 0 hδ_c, closedBall_mem_nhds 0 hr_loc,
      hR0.eventually_left_inverse one_ne_zero,
      (continuous_exp.comp continuous_neg).continuousAt.eventually
        (by rw [Function.comp_apply, neg_zero, exp_zero]; exact closedBall_mem_nhds 1 hδ₁),
      hlip_ev] with z h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨mem_closedBall_zero_iff.mp h1, h2, h3, h4, h5, h6, h7, h8⟩)
  set I1 : ℝ := ‖(1 : CMat s)‖; set B_b : ℝ := ∑ i : Fin s, ‖T.complexWeights i‖
  set C_lam : ℝ := 2 * C_R; set C_inv : ℝ := (2 * I1) * ‖T.complexMatrix‖ * (2 * I1) * C_lam
  set C_vdiff : ℝ := C_inv * ‖(1 : CVec s)‖; set C_stg : ℝ := C_s + C_vdiff + 1
  set C_ord : ℝ := max C_lam (B_b * C_inv * C_stg + B_b * (2 * I1) * C_vdiff + C_c + 1)
  refine ⟨δ₁, r₀ / 2, c₂, C₂, α₀, C_ord, C_stg, C_proj, lam, hδ₁, half_pos hr₀, hc₂,
    lt_of_lt_of_le (by linarith) (le_max_right _ _), by dsimp only [α₀]; linarith,
    lt_of_lt_of_le (by dsimp only [α₀]; linarith) (le_max_right _ _),
    lt_of_lt_of_le (by positivity) (le_max_left _ _), by positivity, hC_proj, hblock1,
    fun z hz hz_re ↦ ?_⟩
  obtain ⟨hz1, hzR, hzs, hzc, hz_loc, hgz_eq, hexp_mem, hlip⟩ :=
    hr₀_ev ((mem_closedBall.mp hz).trans_lt (half_lt_self hr₀))
  have hexp_lt1 : ‖exp (-z)‖ < 1 := by
    rw [norm_exp, neg_re]; exact Real.exp_lt_one_iff.mpr (by linarith)
  set zt : ℂ := lam (exp (-z))
  have hlam_diff : ‖zt - z‖ ≤ C_lam * ‖z‖ ^ (p + 1) := by
    have hdiff_le : ‖g (exp z) - g (R z)‖ ≤ 2 * ‖R z - exp z‖ := by
      have h1 := norm_sub_le (g (exp z) - g (R z) - (exp z - R z)) (-(exp z - R z))
      simp only [sub_neg_eq_add, sub_add_cancel, norm_neg] at h1
      rw [norm_sub_rev (exp z) (R z)] at h1 hlip; linarith
    rw [show zt - z = g (exp z) - g (R z) by simp [zt, lam, exp_neg, hgz_eq]]
    exact (hdiff_le.trans (mul_le_mul_of_nonneg_left (hR_approx z hzR).2 (by norm_num))).trans_eq
      (by dsimp only [C_lam]; ring)
  have hb1 := hblock1 (exp (-z)) hexp_mem hexp_lt1
  have hzt_loc : zt ∈ closedBall (0 : ℂ) r_loc := mem_closedBall_zero_iff.mpr
    (hb1.2.2.2.1.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hinv_diff : ‖(P z)⁻¹ - (P zt)⁻¹‖ ≤ C_inv * ‖z‖ ^ (p + 1) :=
    ((norm_stabilityPencil_inv_sub_le T (hloc z hz_loc).1 (hloc zt hzt_loc).1 (hloc z hz_loc).2.1
      (hloc zt hzt_loc).2.1).trans (mul_le_mul_of_nonneg_left hlam_diff (by positivity))).trans_eq
      (by dsimp only [C_inv]; ring)
  have hv_diff : ‖v z - v zt‖ ≤ C_vdiff * ‖z‖ ^ (p + 1) := by
    dsimp only [v]; rw [rkcqRightEigvec_def, rkcqRightEigvec_def, ← Matrix.sub_mulVec]
    exact (mulVec_norm_le hinv_diff le_rfl).trans_eq (by dsimp only [C_vdiff]; ring)
  let e_vec : CVec s := fun j ↦ exp (z * (T.nodes j : ℂ))
  have hstg_zt : ‖e_vec - v zt‖ ≤ C_stg * ‖z‖ ^ (q + 1) := by
    have hpow_qp := pow_le_pow_of_le_one (norm_nonneg z) hz1 (by omega : q + 1 ≤ p + 1)
    have h1 : ‖e_vec - v zt‖ ≤ C_s * ‖z‖ ^ (q + 1) + C_vdiff * ‖z‖ ^ (q + 1) := by
      rw [show e_vec - v zt = (e_vec - v z) + (v z - v zt) by abel]
      exact (norm_add_le _ _).trans (add_le_add (hstg_z z hzs).2
        (hv_diff.trans (mul_le_mul_of_nonneg_left hpow_qp (by positivity))))
    dsimp only [C_stg]; nlinarith [pow_nonneg (norm_nonneg z) (q + 1)]
  have hord_zt : ‖u zt ⬝ᵥ (e_vec - v zt)‖ ≤ C_ord * ‖z‖ ^ p := by
    have hpow_p1 : ‖z‖ ^ (p + 1) ≤ ‖z‖ ^ p :=
      pow_le_pow_of_le_one (norm_nonneg z) hz1 (Nat.le_succ p)
    have hstg_le1 : ‖e_vec - v zt‖ ≤ C_stg :=
      (hstg_zt.trans (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg z) hz1)
        (by positivity))).trans_eq (mul_one _)
    have hterm1 : ‖(u zt - u z) ⬝ᵥ (e_vec - v zt)‖ ≤ B_b * C_inv * C_stg * ‖z‖ ^ p := by
      rw [show (u zt - u z) ⬝ᵥ (e_vec - v zt) =
          -(T.complexWeights ⬝ᵥ (((P z)⁻¹ - (P zt)⁻¹) *ᵥ (e_vec - v zt))) by
        dsimp only [u]; rw [rkcqLeftEigvec_def, rkcqLeftEigvec_def, ← Matrix.vecMul_sub,
          ← Matrix.dotProduct_mulVec, ← dotProduct_neg, ← Matrix.neg_mulVec, neg_sub], norm_neg]
      exact (((norm_dot_mulVec_le _ _ _).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul hinv_diff hstg_le1 (norm_nonneg _) (by positivity)) (by positivity))).trans_eq
        (by dsimp only [B_b]; ring)).trans (mul_le_mul_of_nonneg_left hpow_p1 (by positivity))
    have hterm2 : ‖u z ⬝ᵥ (v z - v zt)‖ ≤ B_b * (2 * I1) * C_vdiff * ‖z‖ ^ p := by
      dsimp only [u]; rw [rkcqLeftEigvec_def, ← Matrix.dotProduct_mulVec]
      exact (((norm_dot_mulVec_le _ _ _).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul (hloc z hz_loc).2.1 hv_diff (norm_nonneg _) (by positivity))
        (by positivity))).trans_eq (by dsimp only [B_b]; ring)).trans
        (mul_le_mul_of_nonneg_left hpow_p1 (by positivity))
    rw [show u zt ⬝ᵥ (e_vec - v zt) = (u zt - u z) ⬝ᵥ (e_vec - v zt) +
        u z ⬝ᵥ (v z - v zt) + u z ⬝ᵥ (e_vec - v z) by
      simp only [dotProduct, Pi.sub_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    have htri := (norm_add_le ((u zt - u z) ⬝ᵥ (e_vec - v zt) + u z ⬝ᵥ (v z - v zt))
      (u z ⬝ᵥ (e_vec - v z))).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hcoef : B_b * C_inv * C_stg + B_b * (2 * I1) * C_vdiff + C_c ≤ C_ord :=
      (by linarith : _ ≤ B_b * C_inv * C_stg + B_b * (2 * I1) * C_vdiff + C_c + 1).trans
        (le_max_right _ _)
    refine htri.trans ((add_le_add (add_le_add hterm1 hterm2) (hord_z z hzc).2).trans ?_)
    rw [show B_b * C_inv * C_stg * ‖z‖ ^ p + B_b * (2 * I1) * C_vdiff * ‖z‖ ^ p + C_c * ‖z‖ ^ p =
      (B_b * C_inv * C_stg + B_b * (2 * I1) * C_vdiff + C_c) * ‖z‖ ^ p by ring]
    exact mul_le_mul_of_nonneg_right hcoef (pow_nonneg (norm_nonneg z) p)
  exact ⟨hexp_mem, hexp_lt1,
    hlam_diff.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (norm_nonneg _) _)),
    hstg_zt, hord_zt, (hloc zt hzt_loc).2.2.2.2.2⟩
end RankOneSplitting
end PaperLib.ButcherTableau
