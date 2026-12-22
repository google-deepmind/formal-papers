module

public import PaperLib.Probability.VariationalSPDE.ProgressiveMeasure
public import TauCeti.MeasureTheory.Function.Lp.Dual

import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.MeasureTheory.Function.StronglyMeasurable.ScalarTests
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic

/-!
# Reflexive Bochner Weak Sequential Compactness

Weak sequential compactness in reflexive Bochner spaces `L^p(μ; E)` (`1 < p < ∞`) and their duals
`L^q(μ; V*)` over finite measure spaces `(α, μ)` for separable reflexive Banach spaces `E`, `V`:

- `exists_subseq_tendsto_weak_bochner`: weak sequential compactness in `L^p(μ; E)` tested against
  all `ψ ∈ L^q(μ; E*)`, constructed via diagonal scalar extraction on a countable `ℚ`-span of a
  dense sequence in `E*`, pointwise Hahn–Banach / reflexivity reconstruction, Pettis measurability,
  and simple-function approximation in `L^q(μ; E*)`.
- `exists_subseq_tendsto_weak_bochner_dual`: dual specialization in `L^q(μ; V*)` tested against
  all `v ∈ L^p(μ; V)`.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal

namespace ProbabilityTheory

private lemma exists_diagonal_subseq {P : ℕ → (ℕ → ℕ) → Prop}
    (hshift : ∀ k (φ : ℕ → ℕ) (m : ℕ), P k (fun n ↦ φ (n + m)) → P k φ)
    (hcomp : ∀ k (φ ψ : ℕ → ℕ), StrictMono ψ → P k φ → P k (φ ∘ ψ))
    (hex : ∀ k (φ : ℕ → ℕ), StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P k (φ ∘ ψ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, P k φ := by
  have hstep : ∀ k (φ : ℕ → ℕ), StrictMono φ →
      { ψ : ℕ → ℕ // StrictMono ψ ∧ P k (φ ∘ ψ) } := fun k φ hφ ↦ by
    choose ψ hψ using hex k φ hφ
    exact ⟨ψ, hψ⟩
  let build : ℕ → { φ : ℕ → ℕ // StrictMono φ } :=
    Nat.rec ⟨id, strictMono_id⟩ fun k prev ↦
      let next := hstep k prev.val prev.property
      ⟨prev.val ∘ next.val, prev.property.comp next.property.1⟩
  have hbuild_P : ∀ k, P k (build (k + 1)).val :=
      fun k ↦ (hstep k (build k).val (build k).property).property.2
  have hsub : ∀ a b, a ≤ b → ∃ τ : ℕ → ℕ, StrictMono τ ∧ (build b).val = (build a).val ∘ τ := by
    intro a b hab
    induction hab with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step m _ ih =>
      obtain ⟨τ, hτ, hEq⟩ := ih
      let next := hstep m (build m).val (build m).property
      refine ⟨τ ∘ next.val, hτ.comp next.property.1, ?_⟩
      funext n
      exact congrArg (· (next.val n)) hEq
  let φ : ℕ → ℕ := fun n ↦ (build (n + 1)).val n
  have hφ_strict : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    let next := hstep (n + 1) (build (n + 1)).val (build (n + 1)).property
    have hge : n + 1 ≤ next.val (n + 1) := next.property.1.id_le (n + 1)
    have hlt : n < next.val (n + 1) := Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hge
    exact (build (n + 1)).property hlt
  refine ⟨φ, hφ_strict, fun k ↦ hshift k φ k ?_⟩
  have htail_ex : ∀ n : ℕ, ∃ m : ℕ, φ (n + k) = (build (k + 1)).val m := by
    intro n
    obtain ⟨τ, _, hτ⟩ := hsub (k + 1) (n + k + 1) (by omega)
    exact ⟨τ (n + k), by
      change (build (n + k + 1)).val (n + k) = _
      rw [hτ]; rfl⟩
  choose τ hτ_eq using htail_ex
  have hτ_strict : StrictMono τ := by
    intro a b hab
    have hlt : φ (a + k) < φ (b + k) := hφ_strict (Nat.add_lt_add_right hab k)
    rw [hτ_eq a, hτ_eq b] at hlt
    exact (build (k + 1)).property.lt_iff_lt.mp hlt
  have hfun : (fun n ↦ φ (n + k)) = (build (k + 1)).val ∘ τ := funext hτ_eq
  rw [hfun]
  exact hcomp k (build (k + 1)).val τ hτ_strict (hbuild_P k)

private lemma ae_le_of_forall_setIntegral_le {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hle : ∀ S : Set α, MeasurableSet S → ∫ x in S, f x ∂μ ≤ ∫ x in S, g x ∂μ) :
    ∀ᵐ x ∂μ, f x ≤ g x := by
  have hdiff : Integrable (fun x ↦ g x - f x) μ := hg.sub hf
  let S : Set α := {x | hdiff.aestronglyMeasurable.mk (fun x ↦ g x - f x) x < 0}
  have hS : MeasurableSet S :=
    hdiff.aestronglyMeasurable.stronglyMeasurable_mk.measurable measurableSet_Iio
  have hle0 : ∫ x in S, (g x - f x) ∂μ ≥ 0 := by
    rw [integral_sub hg.integrableOn hf.integrableOn]
    linarith [hle S hS]
  have hmk_eq : (fun x ↦ g x - f x) =ᵐ[μ] hdiff.aestronglyMeasurable.mk (fun x ↦ g x - f x) :=
    hdiff.aestronglyMeasurable.ae_eq_mk
  have hneg_eq : ∫ x in S, (g x - f x) ∂μ =
      ∫ x in S, hdiff.aestronglyMeasurable.mk (fun x ↦ g x - f x) x ∂μ :=
    setIntegral_congr_ae hS (hmk_eq.mono fun _ hx _ ↦ hx)
  have hnonpos : ∫ x in S, hdiff.aestronglyMeasurable.mk (fun x ↦ g x - f x) x ∂μ ≤ 0 :=
    setIntegral_nonpos hS fun x hx ↦ le_of_lt hx
  have hzero : ∫ x in S, (-hdiff.aestronglyMeasurable.mk (fun x ↦ g x - f x) x) ∂μ = 0 := by
    rw [integral_neg]; linarith
  have hpos_ae : ∀ᵐ x ∂(μ.restrict S),
      0 ≤ -hdiff.aestronglyMeasurable.mk (fun x ↦ g x - f x) x :=
    (ae_restrict_mem hS).mono fun x hx ↦ neg_nonneg.mpr (le_of_lt hx)
  have hzero_ae := (integral_eq_zero_iff_of_nonneg_ae hpos_ae
    (hdiff.congr hmk_eq).integrableOn.neg).mp hzero
  have hS_null : μ S = 0 := by
    have hfalse : ∀ᵐ x ∂(μ.restrict S), False := by
      filter_upwards [ae_restrict_mem hS, hzero_ae] with x hx1 hx2
      dsimp only [Pi.zero_apply] at hx2
      linarith [show hdiff.aestronglyMeasurable.mk (fun x ↦ g x - f x) x < 0 from hx1]
    rw [ae_restrict_iff' hS] at hfalse
    have hsub : S ⊆ {x | ¬ (x ∈ S → False)} := fun x hx h ↦ h hx
    exact measure_mono_null hsub (ae_iff.mp hfalse)
  have hcompl : ∀ᵐ x ∂μ, x ∉ S := by
    rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using hS_null
  filter_upwards [hmk_eq, hcompl] with x hx hnx
  have hge : 0 ≤ hdiff.aestronglyMeasurable.mk (fun x ↦ g x - f x) x := not_lt.mp hnx
  linarith

private lemma ennreal_holderConjugate_of_real {p q : ℝ} (hp : 1 < p) (hq : q = p / (p - 1)) :
    (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) := by
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < q := by rw [hq]; exact div_pos hp_pos (by linarith)
  have hsum : p⁻¹ + q⁻¹ = 1 := by rw [hq]; field_simp; ring
  rw [ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos hp_pos,
    ← ENNReal.ofReal_inv_of_pos hq_pos, ← ENNReal.ofReal_add (inv_nonneg.mpr hp_pos.le)
    (inv_nonneg.mpr hq_pos.le), hsum, ENNReal.ofReal_one]

private lemma abs_sub_le_three_terms (a b c d : ℝ) :
    |a - d| ≤ |a - b| + |b - c| + |d - c| := by
  have h1 := abs_add_le ((a - b) + (b - c)) (-(d - c))
  have h2 := abs_add_le (a - b) (b - c)
  rw [abs_neg, show (a - b) + (b - c) + -(d - c) = a - d by ring] at h1
  linarith

private lemma tendsto_integral_mul_of_tendsto_weak_lp {α : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} [IsFiniteMeasure μ] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] {u : ℕ → Lp ℝ p μ} {x : Lp ℝ p μ}
    (hlim : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ p μ) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ p μ) x))) (v : Lp ℝ q μ) :
    Tendsto (fun n ↦ ∫ a, v a * u n a ∂μ) atTop (𝓝 (∫ a, v a * x a ∂μ)) := by
  let φ : StrongDual ℝ (Lp ℝ p μ) := MeasureTheory.Lp.toDual ℝ μ q p v
  have h := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim) φ
  simpa only [φ, MeasureTheory.Lp.toDual_apply] using h

private lemma holder_enorm_apply_le {α E : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : ℝ} (hp : 1 < p) (hq : q = p / (p - 1))
    {ψ : α → StrongDual ℝ E} {u : α → E}
    (hψ : MemLp ψ (ENNReal.ofReal q) μ) (hu : MemLp u (ENNReal.ofReal p) μ) :
    Integrable (fun x ↦ ψ x (u x)) μ ∧
      |∫ x, ψ x (u x) ∂μ| ≤
        (eLpNorm ψ (ENNReal.ofReal q) μ).toReal * (eLpNorm u (ENNReal.ofReal p) μ).toReal := by
  have hconjE : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) :=
    ennreal_holderConjugate_of_real hp hq
  have hconjE' : (ENNReal.ofReal q).HolderConjugate (ENNReal.ofReal p) := hconjE.symm
  let _ : ENNReal.HolderTriple (ENNReal.ofReal q) (ENNReal.ofReal p) 1 :=
    ⟨by rw [inv_one]; exact hconjE'.inv_add_inv_eq_one⟩
  have hmul_int : Integrable (fun x ↦ ‖ψ x‖ * ‖u x‖) μ :=
    memLp_one_iff_integrable.mp (hψ.norm.mul hu.norm)
  have hsm : AEStronglyMeasurable (fun x ↦ ψ x (u x)) μ :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := ℝ)).continuous.comp_aestronglyMeasurable
      (hψ.aestronglyMeasurable.prodMk hu.aestronglyMeasurable)
  have hint : Integrable (fun x ↦ ψ x (u x)) μ :=
    hmul_int.mono' hsm (Eventually.of_forall fun x ↦ (ψ x).le_opNorm (u x))
  refine ⟨hint, ?_⟩
  have h1 : |∫ x, ψ x (u x) ∂μ| ≤ ∫ x, ‖ψ x‖ * ‖u x‖ ∂μ := by
    calc |∫ x, ψ x (u x) ∂μ| ≤ ∫ x, |ψ x (u x)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, ‖ψ x‖ * ‖u x‖ ∂μ :=
          integral_mono hint.abs hmul_int fun x ↦ (ψ x).le_opNorm (u x)
  have h2 : ∫ x, ‖ψ x‖ * ‖u x‖ ∂μ ≤
      (eLpNorm ψ (ENNReal.ofReal q) μ).toReal * (eLpNorm u (ENNReal.ofReal p) μ).toReal := by
    have hnn : 0 ≤ ∫ x, ‖ψ x‖ * ‖u x‖ ∂μ :=
      integral_nonneg fun x ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hle := TauCeti.enorm_integral_mul_le (μ := μ)
      (p := ENNReal.ofReal q) (q := ENNReal.ofReal p) (u := fun x ↦ ‖ψ x‖) (v := fun x ↦ ‖u x‖)
    have htop1 : eLpNorm (fun x ↦ ‖ψ x‖) (ENNReal.ofReal q) μ ≠ ∞ := hψ.norm.eLpNorm_lt_top.ne
    have htop2 : eLpNorm (fun x ↦ ‖u x‖) (ENNReal.ofReal p) μ ≠ ∞ := hu.norm.eLpNorm_lt_top.ne
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top htop1 htop2) hle
    rw [ENNReal.toReal_mul, ← ofReal_norm, Real.norm_of_nonneg hnn,
      ENNReal.toReal_ofReal hnn, eLpNorm_norm ψ hψ.aestronglyMeasurable,
      eLpNorm_norm u hu.aestronglyMeasurable] at hto
    exact hto
  exact h1.trans h2

/-- **Weak sequential compactness in reflexive Bochner spaces `L^p(μ; E)`** (`1 < p < ∞`):
for any finite measure space `(α, μ)`, separable reflexive real Banach space `E`, `1 < p`, and
strongly measurable sequence `u n` uniformly bounded in `L^p(μ; E)` by `M ≥ 0`, there exist a
strictly increasing subsequence `φ` and a strongly measurable limit `u_lim` with
`eLpNorm u_lim (ENNReal.ofReal p) μ ≤ ENNReal.ofReal M` such that
`∫ ψ x (u (φ n) x) ∂μ → ∫ ψ x (u_lim x) ∂μ` for every `ψ ∈ L^q(μ; E*)` (`q = p / (p - 1)`). -/
theorem exists_subseq_tendsto_weak_bochner {α E : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace.SeparableSpace E]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {p : ℝ} (hp : 1 < p) {M : ℝ} (hM_nn : 0 ≤ M)
    {u : ℕ → α → E} (hu_sm : ∀ n, StronglyMeasurable (u n))
    (hu_bd : ∀ n, eLpNorm (u n) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal M) :
    ∃ (φ : ℕ → ℕ) (u_lim : α → E), StrictMono φ ∧ StronglyMeasurable u_lim ∧
      eLpNorm u_lim (ENNReal.ofReal p) μ ≤ ENNReal.ofReal M ∧
      ∀ (ψ : α → StrongDual ℝ E), MemLp ψ (ENNReal.ofReal (p / (p - 1))) μ →
        Tendsto (fun n ↦ ∫ x, ψ x (u (φ n) x) ∂μ) atTop (𝓝 (∫ x, ψ x (u_lim x) ∂μ)) := by
  let _ : TopologicalSpace.SeparableSpace (StrongDual ℝ E) :=
    separableSpace_strongDual_of_reflexive hrefl
  have hp_pos : 0 < p := by linarith
  let q : ℝ := p / (p - 1)
  have hq_pos : 0 < q := div_pos hp_pos (by linarith)
  let pE : ℝ≥0∞ := ENNReal.ofReal p
  let qE : ℝ≥0∞ := ENNReal.ofReal q
  have hpE_gt : 1 < pE := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
    exact (ENNReal.ofReal_lt_ofReal_iff hp_pos).mpr hp
  have hqE_gt : 1 < qE := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
    refine (ENNReal.ofReal_lt_ofReal_iff hq_pos).mpr ?_
    dsimp only [q]; rw [one_lt_div (by linarith)]; linarith
  let _ : Fact (1 ≤ pE) := ⟨hpE_gt.le⟩
  let _ : Fact (1 ≤ qE) := ⟨hqE_gt.le⟩
  let hconj_pq : pE.HolderConjugate qE := ennreal_holderConjugate_of_real hp rfl
  let _ : qE.HolderConjugate pE := hconj_pq.symm
  have hu_lp : ∀ n, MemLp (u n) pE μ := fun n ↦
    memLp_iff_eLpNorm_of_isFiniteMeasure.mpr ((hu_bd n).trans_lt ENNReal.ofReal_lt_top)
  have hcomp_memLp : ∀ (φ₀ : StrongDual ℝ E) (n : ℕ), MemLp (fun x ↦ φ₀ (u n x)) pE μ :=
    fun φ₀ n ↦ ((hu_lp n).norm.const_mul ‖φ₀‖).mono'
      (φ₀.continuous.comp_stronglyMeasurable (hu_sm n)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ φ₀.le_opNorm (u n x))
  let d : ℕ → StrongDual ℝ E := TopologicalSpace.denseSeq (StrongDual ℝ E)
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq (StrongDual ℝ E)
  let qComb : List (ℚ × ℕ) → StrongDual ℝ E := fun l ↦
    (l.map fun r ↦ (r.1 : ℝ) • d r.2).sum
  have hqsm_list : ∀ (r : ℚ) (l : List (ℚ × ℕ)),
      qComb (l.map fun p ↦ (r * p.1, p.2)) = (r : ℝ) • qComb l := by
    intro r l
    induction l with
    | nil => simp [qComb]
    | cons hd tl ih =>
      simp only [qComb, List.map_cons, List.sum_cons, smul_add] at ih ⊢
      rw [ih, Rat.cast_mul, mul_smul]
  obtain ⟨enum, henum_surj⟩ := exists_surjective_nat (List (ℚ × ℕ))
  let scalarSeq : ℕ → ℕ → Lp ℝ pE μ := fun k n ↦
    match k with
    | 0 => (hu_lp n).norm.toLp (fun x ↦ ‖u n x‖)
    | j + 1 => (hcomp_memLp (qComb (enum j)) n).toLp (fun x ↦ qComb (enum j) (u n x))
  have hscalar_bd : ∀ k, ∃ C : ℝ, ∀ n, ‖scalarSeq k n‖ ≤ C := by
    intro k
    cases k with
    | zero =>
      refine ⟨M, fun n ↦ ?_⟩
      rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp (hu_lp n).norm),
        eLpNorm_norm (u n) (hu_sm n).aestronglyMeasurable]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hu_bd n)).trans_eq
        (ENNReal.toReal_ofReal hM_nn)
    | succ j =>
      let φj := qComb (enum j)
      refine ⟨‖φj‖ * M, fun n ↦ ?_⟩
      rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp (hcomp_memLp φj n))]
      have hle : eLpNorm (fun x ↦ φj (u n x)) pE μ ≤ ENNReal.ofReal (‖φj‖ * M) := by
        have h1 : eLpNorm (fun x ↦ φj (u n x)) pE μ ≤
            eLpNorm (fun x ↦ ‖φj‖ * ‖u n x‖) pE μ :=
          eLpNorm_mono_real (φj.continuous.comp_stronglyMeasurable (hu_sm n)).aestronglyMeasurable
            fun x ↦ φj.le_opNorm (u n x)
        have h2 : eLpNorm (fun x ↦ ‖φj‖ * ‖u n x‖) pE μ =
            ‖φj‖ₑ * eLpNorm (u n) pE μ := by
          have hsm := eLpNorm_const_smul ‖φj‖ (fun x ↦ ‖u n x‖) pE μ
          rw [eNorm_norm, eLpNorm_norm (u n) (hu_sm n).aestronglyMeasurable] at hsm
          exact hsm
        calc eLpNorm (fun x ↦ φj (u n x)) pE μ
            ≤ ‖φj‖ₑ * eLpNorm (u n) pE μ := h1.trans_eq h2
          _ ≤ ENNReal.ofReal ‖φj‖ * ENNReal.ofReal M := by
              rw [ofReal_norm]
              gcongr
              exact hu_bd n
          _ = ENNReal.ofReal (‖φj‖ * M) := (ENNReal.ofReal_mul (norm_nonneg _)).symm
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg (norm_nonneg _) hM_nn))
  obtain ⟨φ, hφ_strict, hφ_conv⟩ := exists_diagonal_subseq
    (P := fun k τ ↦ ∃ g : Lp ℝ pE μ,
      Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ pE μ) (scalarSeq k (τ n))) atTop
        (𝓝 (toWeakSpace ℝ (Lp ℝ pE μ) g)))
    (fun k τ m ⟨g, hg⟩ ↦ ⟨g, (tendsto_add_atTop_iff_nat m).mp hg⟩)
    (fun k τ ψ hψ ⟨g, hg⟩ ↦ ⟨g, hg.comp hψ.tendsto_atTop⟩)
    (fun k τ _ ↦ by
      obtain ⟨C, hC⟩ := hscalar_bd k
      obtain ⟨ψ, g, hψ, _, hlim⟩ := exists_subseq_tendsto_weak_lp_of_uniformConvex
        (u := fun n ↦ scalarSeq k (τ n)) hpE_gt ENNReal.ofReal_ne_top (fun n ↦ hC (τ n))
      exact ⟨ψ, hψ, g, hlim⟩)
  choose g_lim hg_lim using hφ_conv
  let hNorm_lp : Lp ℝ pE μ := g_lim 0
  have hhNorm_bd : ‖hNorm_lp‖ ≤ M := by
    refine norm_le_of_tendsto_weak (fun n ↦ ?_) (hg_lim 0)
    rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp (hu_lp (φ n)).norm),
      eLpNorm_norm (u (φ n)) (hu_sm (φ n)).aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hu_bd (φ n))).trans_eq
      (ENNReal.toReal_ofReal hM_nn)
  let hNorm : α → ℝ := (Lp.aestronglyMeasurable hNorm_lp).mk hNorm_lp
  have hhNorm_sm : StronglyMeasurable hNorm :=
    (Lp.aestronglyMeasurable hNorm_lp).stronglyMeasurable_mk
  have hhNorm_ae : (hNorm_lp : α → ℝ) =ᵐ[μ] hNorm := (Lp.aestronglyMeasurable hNorm_lp).ae_eq_mk
  have hrep_idx : ∀ l : List (ℚ × ℕ), ∃ j : ℕ, enum j = l := henum_surj
  choose idx hidx using hrep_idx
  let G : List (ℚ × ℕ) → α → ℝ := fun l ↦
    (Lp.aestronglyMeasurable (g_lim (idx l + 1))).mk (g_lim (idx l + 1))
  have hG_sm : ∀ l, StronglyMeasurable (G l) := fun l ↦
    (Lp.aestronglyMeasurable (g_lim (idx l + 1))).stronglyMeasurable_mk
  have hG_ae : ∀ l, (g_lim (idx l + 1) : α → ℝ) =ᵐ[μ] G l := fun l ↦
    (Lp.aestronglyMeasurable (g_lim (idx l + 1))).ae_eq_mk
  have hsetInt_lim : ∀ (k : ℕ) (S : Set α), MeasurableSet S →
      Tendsto (fun n ↦ ∫ x in S, scalarSeq k (φ n) x ∂μ) atTop (𝓝 (∫ x in S, g_lim k x ∂μ)) := by
    intro k S hS
    let ind : Lp ℝ qE μ := indicatorConstLp qE hS (measure_lt_top μ S).ne (1 : ℝ)
    have hlim := tendsto_integral_mul_of_tendsto_weak_lp (hg_lim k) ind
    have hind_ae := indicatorConstLp_coeFn (p := qE) (hs := hS) (hμs := (measure_lt_top μ S).ne)
      (c := (1 : ℝ))
    have hrew : ∀ f : Lp ℝ pE μ, ∫ x, ind x * f x ∂μ = ∫ x in S, f x ∂μ := fun f ↦ by
      rw [← integral_indicator hS]
      refine integral_congr_ae (hind_ae.mono fun x hx ↦ ?_)
      dsimp only [ind]
      rw [hx]; by_cases hxS : x ∈ S <;> simp [hxS]
    simpa only [hrew] using hlim
  have hG_setInt : ∀ (l : List (ℚ × ℕ)) (S : Set α), MeasurableSet S →
      Tendsto (fun n ↦ ∫ x in S, qComb l (u (φ n) x) ∂μ) atTop (𝓝 (∫ x in S, G l x ∂μ)) := by
    intro l S hS
    have h1 := hsetInt_lim (idx l + 1) S hS
    have h2 : (fun n ↦ ∫ x in S, scalarSeq (idx l + 1) (φ n) x ∂μ) =
        fun n ↦ ∫ x in S, qComb l (u (φ n) x) ∂μ := by
      ext n
      refine setIntegral_congr_ae hS ?_
      filter_upwards [MemLp.coeFn_toLp (hcomp_memLp (qComb (enum (idx l))) (φ n))] with x hx _
      simpa only [scalarSeq, hidx l] using hx
    rw [h2, setIntegral_congr_ae hS ((hG_ae l).mono fun _ hx _ ↦ hx)] at h1
    exact h1
  have hhNorm_setInt : ∀ S : Set α, MeasurableSet S →
      Tendsto (fun n ↦ ∫ x in S, ‖u (φ n) x‖ ∂μ) atTop (𝓝 (∫ x in S, hNorm x ∂μ)) := by
    intro S hS
    have h1 := hsetInt_lim 0 S hS
    have h2 : (fun n ↦ ∫ x in S, scalarSeq 0 (φ n) x ∂μ) =
        fun n ↦ ∫ x in S, ‖u (φ n) x‖ ∂μ := by
      ext n
      refine setIntegral_congr_ae hS ?_
      filter_upwards [MemLp.coeFn_toLp ((hu_lp (φ n)).norm)] with x hx _
      exact hx
    rw [h2, setIntegral_congr_ae hS (hhNorm_ae.mono fun _ hx _ ↦ hx)] at h1
    exact h1
  have hhNorm_nonneg : ∀ᵐ x ∂μ, 0 ≤ hNorm x := by
    refine ae_le_of_forall_setIntegral_le (integrable_zero α ℝ μ)
      ((Lp.memLp hNorm_lp).integrable hpE_gt.le |>.congr hhNorm_ae) fun S hS ↦ ?_
    rw [integral_zero]
    exact ge_of_tendsto (hhNorm_setInt S hS) (Eventually.of_forall fun n ↦
      setIntegral_nonneg hS fun x _ ↦ norm_nonneg _)
  have hG_add_ae : ∀ l₁ l₂ : List (ℚ × ℕ), ∀ᵐ x ∂μ, G (l₁ ++ l₂) x = G l₁ x + G l₂ x := by
    intro l₁ l₂
    have hInt : ∀ l, Integrable (G l) μ := fun l ↦
      ((Lp.memLp (g_lim (idx l + 1))).integrable hpE_gt.le).congr (hG_ae l)
    have hEqInt : ∀ S, MeasurableSet S →
        ∫ x in S, G (l₁ ++ l₂) x ∂μ = ∫ x in S, (G l₁ x + G l₂ x) ∂μ := fun S hS ↦ by
      have h1 := hG_setInt (l₁ ++ l₂) S hS
      have h2 := (hG_setInt l₁ S hS).add (hG_setInt l₂ S hS)
      have hsum : ∀ n, ∫ x in S, qComb (l₁ ++ l₂) (u (φ n) x) ∂μ =
          (∫ x in S, qComb l₁ (u (φ n) x) ∂μ) + ∫ x in S, qComb l₂ (u (φ n) x) ∂μ := fun n ↦ by
        have hpt : ∀ x, qComb (l₁ ++ l₂) (u (φ n) x) =
            qComb l₁ (u (φ n) x) + qComb l₂ (u (φ n) x) := fun x ↦ by
          simp [qComb, List.map_append, List.sum_append]
        simp_rw [hpt]
        have hi : ∀ l, IntegrableOn (fun x ↦ qComb l (u (φ n) x)) S μ := fun l ↦
          ((hcomp_memLp (qComb l) (φ n)).integrable hpE_gt.le).integrableOn
        exact integral_add (hi l₁) (hi l₂)
      simp_rw [hsum] at h1
      rw [integral_add (hInt l₁).integrableOn (hInt l₂).integrableOn]
      exact tendsto_nhds_unique h1 h2
    have hle1 := ae_le_of_forall_setIntegral_le (hInt (l₁ ++ l₂)) ((hInt l₁).add (hInt l₂))
      fun S hS ↦ (hEqInt S hS).le
    have hle2 := ae_le_of_forall_setIntegral_le ((hInt l₁).add (hInt l₂)) (hInt (l₁ ++ l₂))
      fun S hS ↦ (hEqInt S hS).ge
    filter_upwards [hle1, hle2] with x h1 h2; exact le_antisymm h1 h2
  have hG_smul_ae : ∀ (r : ℚ) (l : List (ℚ × ℕ)),
      ∀ᵐ x ∂μ, G (l.map fun p ↦ (r * p.1, p.2)) x = (r : ℝ) * G l x := by
    intro r l
    have hInt : ∀ l', Integrable (G l') μ := fun l' ↦
      ((Lp.memLp (g_lim (idx l' + 1))).integrable hpE_gt.le).congr (hG_ae l')
    have hEqInt : ∀ S, MeasurableSet S →
        ∫ x in S, G (l.map fun p ↦ (r * p.1, p.2)) x ∂μ =
          ∫ x in S, (r : ℝ) * G l x ∂μ := fun S hS ↦ by
      have h1 := hG_setInt (l.map fun p ↦ (r * p.1, p.2)) S hS
      have h2 := (hG_setInt l S hS).const_mul (r : ℝ)
      have hsm : ∀ n, ∫ x in S, qComb (l.map fun p ↦ (r * p.1, p.2)) (u (φ n) x) ∂μ =
          (r : ℝ) * ∫ x in S, qComb l (u (φ n) x) ∂μ := fun n ↦ by
        simp_rw [hqsm_list r l, smul_apply, smul_eq_mul, integral_const_mul]
      simp_rw [hsm] at h1
      rw [integral_const_mul]
      exact tendsto_nhds_unique h1 h2
    have hle1 := ae_le_of_forall_setIntegral_le (hInt _) ((hInt l).const_mul (r : ℝ))
      fun S hS ↦ (hEqInt S hS).le
    have hle2 := ae_le_of_forall_setIntegral_le ((hInt l).const_mul (r : ℝ)) (hInt _)
      fun S hS ↦ (hEqInt S hS).ge
    filter_upwards [hle1, hle2] with x h1 h2; exact le_antisymm h1 h2
  have hG_bound_ae : ∀ l : List (ℚ × ℕ), ∀ᵐ x ∂μ, |G l x| ≤ ‖qComb l‖ * hNorm x := by
    intro l
    have hIntG : Integrable (G l) μ :=
      ((Lp.memLp (g_lim (idx l + 1))).integrable hpE_gt.le).congr (hG_ae l)
    have hIntH : Integrable (fun x ↦ ‖qComb l‖ * hNorm x) μ :=
      (((Lp.memLp hNorm_lp).integrable hpE_gt.le).congr hhNorm_ae).const_mul ‖qComb l‖
    have hpos : ∀ᵐ x ∂μ, G l x ≤ ‖qComb l‖ * hNorm x := by
      refine ae_le_of_forall_setIntegral_le hIntG hIntH fun S hS ↦ ?_
      rw [integral_const_mul]
      refine le_of_tendsto_of_tendsto (hG_setInt l S hS)
        ((hhNorm_setInt S hS).const_mul ‖qComb l‖) (Eventually.of_forall fun n ↦ ?_)
      dsimp only
      rw [← integral_const_mul]
      refine setIntegral_mono_on
        (((hcomp_memLp (qComb l) (φ n)).integrable hpE_gt.le).integrableOn)
        ((((hu_lp (φ n)).norm.const_mul ‖qComb l‖).integrable hpE_gt.le).integrableOn)
        hS fun x _ ↦ (le_abs_self _).trans ((qComb l).le_opNorm (u (φ n) x))
    have hneg : ∀ᵐ x ∂μ, -G l x ≤ ‖qComb l‖ * hNorm x := by
      refine ae_le_of_forall_setIntegral_le hIntG.neg hIntH fun S hS ↦ ?_
      rw [integral_neg, integral_const_mul]
      refine le_of_tendsto_of_tendsto ((hG_setInt l S hS).neg)
        ((hhNorm_setInt S hS).const_mul ‖qComb l‖) (Eventually.of_forall fun n ↦ ?_)
      dsimp only
      rw [← integral_neg, ← integral_const_mul]
      refine setIntegral_mono_on
        (((hcomp_memLp (qComb l) (φ n)).integrable hpE_gt.le).integrableOn.neg)
        ((((hu_lp (φ n)).norm.const_mul ‖qComb l‖).integrable hpE_gt.le).integrableOn)
        hS fun x _ ↦ (neg_le_abs _).trans ((qComb l).le_opNorm (u (φ n) x))
    filter_upwards [hpos, hneg] with x h1 h2
    exact abs_le.mpr ⟨by linarith, h1⟩
  let Ω_good : Set α :=
    {x | 0 ≤ hNorm x} ∩
    (⋂ l₁ : List (ℚ × ℕ), ⋂ l₂ : List (ℚ × ℕ), {x | G (l₁ ++ l₂) x = G l₁ x + G l₂ x}) ∩
    (⋂ r : ℚ, ⋂ l : List (ℚ × ℕ),
      {x | G (l.map fun p ↦ (r * p.1, p.2)) x = (r : ℝ) * G l x}) ∩
    (⋂ l : List (ℚ × ℕ), {x | |G l x| ≤ ‖qComb l‖ * hNorm x})
  have hΩ_meas : MeasurableSet Ω_good := by
    refine (((measurableSet_le measurable_const hhNorm_sm.measurable).inter ?_).inter ?_).inter ?_
    · exact MeasurableSet.iInter fun l₁ ↦ MeasurableSet.iInter fun l₂ ↦
        measurableSet_eq_fun (hG_sm (l₁ ++ l₂)).measurable
          ((hG_sm l₁).measurable.add (hG_sm l₂).measurable)
    · exact MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun l ↦
        measurableSet_eq_fun (hG_sm _).measurable (measurable_const.mul (hG_sm l).measurable)
    · exact MeasurableSet.iInter fun l ↦
        measurableSet_le (continuous_abs.measurable.comp (hG_sm l).measurable)
          (measurable_const.mul hhNorm_sm.measurable)
  have hΩ_ae : ∀ᵐ x ∂μ, x ∈ Ω_good := by
    have ha1 : ∀ᵐ x ∂μ, ∀ l₁ l₂, G (l₁ ++ l₂) x = G l₁ x + G l₂ x :=
      ae_all_iff.mpr fun l₁ ↦ ae_all_iff.mpr fun l₂ ↦ hG_add_ae l₁ l₂
    have ha2 : ∀ᵐ x ∂μ, ∀ (r : ℚ) l,
        G (l.map fun p ↦ (r * p.1, p.2)) x = (r : ℝ) * G l x :=
      ae_all_iff.mpr fun r ↦ ae_all_iff.mpr fun l ↦ hG_smul_ae r l
    have ha3 : ∀ᵐ x ∂μ, ∀ l, |G l x| ≤ ‖qComb l‖ * hNorm x := ae_all_iff.mpr hG_bound_ae
    filter_upwards [hhNorm_nonneg, ha1, ha2, ha3] with x h0 h1 h2 h3
    exact ⟨⟨⟨h0, by simpa using h1⟩, by simpa using h2⟩, by simpa using h3⟩
  have hqComb_dense : DenseRange qComb := by
    rw [denseRange_iff_closure_range]
    have hsub : Set.range d ⊆ Set.range qComb := by
      rintro _ ⟨k, rfl⟩
      exact ⟨[(1, k)], by simp [qComb]⟩
    exact Set.eq_univ_of_subset (closure_mono hsub) hd.closure_range
  have happrox_ex : ∀ ψ : StrongDual ℝ E, ∃ seq : ℕ → List (ℚ × ℕ),
      Tendsto (fun m ↦ qComb (seq m)) atTop (𝓝 ψ) := fun ψ ↦ by
    obtain ⟨seq, hseq⟩ := mem_closure_iff_seq_limit.mp (hqComb_dense ψ)
    choose l hl using fun m ↦ (hseq.1 m)
    exact ⟨l, by simpa only [hl] using hseq.2⟩
  choose approx happrox using happrox_ex
  have hG_lip : ∀ x ∈ Ω_good, ∀ l₁ l₂ : List (ℚ × ℕ),
      |G l₁ x - G l₂ x| ≤ ‖qComb l₁ - qComb l₂‖ * hNorm x := by
    intro x hx l₁ l₂
    let negL : List (ℚ × ℕ) := l₂.map fun p ↦ ((-1 : ℚ) * p.1, p.2)
    have hadd : G (l₁ ++ negL) x = G l₁ x + G negL x :=
      Set.mem_iInter.mp (Set.mem_iInter.mp hx.1.1.2 l₁) negL
    have hsm : G negL x = ((-1 : ℚ) : ℝ) * G l₂ x :=
      Set.mem_iInter.mp (Set.mem_iInter.mp hx.1.2 (-1 : ℚ)) l₂
    have hbd : |G (l₁ ++ negL) x| ≤ ‖qComb (l₁ ++ negL)‖ * hNorm x :=
      Set.mem_iInter.mp hx.2 (l₁ ++ negL)
    have hsm' : G negL x = -G l₂ x := by
      simpa only [Rat.cast_neg, Rat.cast_one, neg_one_mul] using hsm
    have hq_sub : qComb (l₁ ++ negL) = qComb l₁ - qComb l₂ := by
      have hneg : qComb negL = -qComb l₂ := by
        simpa only [Rat.cast_neg, Rat.cast_one, neg_one_smul] using hqsm_list (-1 : ℚ) l₂
      rw [show qComb (l₁ ++ negL) = qComb l₁ + qComb negL by
        simp [qComb, List.map_append, List.sum_append], hneg, sub_eq_add_neg]
    rw [hq_sub, hadd, hsm', ← sub_eq_add_neg] at hbd
    exact hbd
  have hG_cauchy : ∀ x ∈ Ω_good, ∀ (seq : ℕ → List (ℚ × ℕ)) (ψ : StrongDual ℝ E),
      Tendsto (fun m ↦ qComb (seq m)) atTop (𝓝 ψ) →
      CauchySeq (fun m ↦ G (seq m) x) := by
    intro x hx seq ψ hseq
    have hx0 : 0 ≤ hNorm x := hx.1.1.1
    have hc := hseq.cauchySeq
    rw [Metric.cauchySeq_iff] at hc ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hc (ε / (hNorm x + 1)) (div_pos hε (by linarith))
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    rw [Real.dist_eq]
    have hlt := hN m hm k hk
    rw [dist_eq_norm] at hlt
    calc |G (seq m) x - G (seq k) x|
        ≤ ‖qComb (seq m) - qComb (seq k)‖ * hNorm x := hG_lip x hx (seq m) (seq k)
      _ ≤ (ε / (hNorm x + 1)) * hNorm x := mul_le_mul_of_nonneg_right hlt.le hx0
      _ < (ε / (hNorm x + 1)) * (hNorm x + 1) :=
          mul_lt_mul_of_pos_left (by linarith) (div_pos hε (by linarith))
      _ = ε := by field_simp
  let Φ_fun : α → StrongDual ℝ E → ℝ := fun x ψ ↦
    @ite _ (x ∈ Ω_good) (Classical.propDecidable _)
      (limUnder atTop (fun m ↦ G (approx ψ m) x)) 0
  have hΦ_lim : ∀ x ∈ Ω_good, ∀ (seq : ℕ → List (ℚ × ℕ)) (ψ : StrongDual ℝ E),
      Tendsto (fun m ↦ qComb (seq m)) atTop (𝓝 ψ) →
      Tendsto (fun m ↦ G (seq m) x) atTop (𝓝 (Φ_fun x ψ)) := by
    intro x hx seq ψ hseq
    have hbase : Tendsto (fun m ↦ G (approx ψ m) x) atTop (𝓝 (Φ_fun x ψ)) := by
      simp only [Φ_fun, hx, ↓reduceIte]
      exact (hG_cauchy x hx (approx ψ) ψ (happrox ψ)).tendsto_limUnder
    have hdiff0 : Tendsto (fun m ↦ G (seq m) x - G (approx ψ m) x) atTop (𝓝 0) := by
      have hnorm0 : Tendsto (fun m ↦ ‖qComb (seq m) - qComb (approx ψ m)‖ * hNorm x)
          atTop (𝓝 0) := by
        simpa only [sub_self, norm_zero, zero_mul] using
          ((hseq.sub (happrox ψ)).norm).mul_const (hNorm x)
      exact squeeze_zero_norm (fun m ↦ by
        rw [Real.norm_eq_abs]; exact hG_lip x hx (seq m) (approx ψ m)) hnorm0
    simpa only [sub_add_cancel, zero_add] using hdiff0.add hbase
  have hΦ_eq_G : ∀ x ∈ Ω_good, ∀ l : List (ℚ × ℕ), Φ_fun x (qComb l) = G l x := fun x hx l ↦
    tendsto_nhds_unique (hΦ_lim x hx (fun _ ↦ l) (qComb l) tendsto_const_nhds) tendsto_const_nhds
  have hΦ_clm : ∀ x ∈ Ω_good, ∃ Ψ : StrongDual ℝ (StrongDual ℝ E),
      (∀ ψ, Ψ ψ = Φ_fun x ψ) ∧ ‖Ψ‖ ≤ hNorm x := by
    intro x hx
    have hadd : ∀ ψ₁ ψ₂, Φ_fun x (ψ₁ + ψ₂) = Φ_fun x ψ₁ + Φ_fun x ψ₂ := by
      intro ψ₁ ψ₂
      have h1 := hΦ_lim x hx (fun m ↦ approx ψ₁ m ++ approx ψ₂ m) (ψ₁ + ψ₂) (by
        have heq : (fun m ↦ qComb (approx ψ₁ m ++ approx ψ₂ m)) =
            fun m ↦ qComb (approx ψ₁ m) + qComb (approx ψ₂ m) := by
          ext m; simp [qComb, List.map_append, List.sum_append]
        rw [heq]; exact (happrox ψ₁).add (happrox ψ₂))
      have h2 := (hΦ_lim x hx (approx ψ₁) ψ₁ (happrox ψ₁)).add
        (hΦ_lim x hx (approx ψ₂) ψ₂ (happrox ψ₂))
      have hseq_eq : (fun m ↦ G (approx ψ₁ m ++ approx ψ₂ m) x) =
          fun m ↦ G (approx ψ₁ m) x + G (approx ψ₂ m) x := by
        ext m; exact Set.mem_iInter.mp (Set.mem_iInter.mp hx.1.1.2 (approx ψ₁ m)) (approx ψ₂ m)
      rw [hseq_eq] at h1
      exact tendsto_nhds_unique h1 h2
    have hbd : ∀ ψ, |Φ_fun x ψ| ≤ hNorm x * ‖ψ‖ := by
      intro ψ
      have h1 := (hΦ_lim x hx (approx ψ) ψ (happrox ψ)).abs
      have h2 := ((happrox ψ).norm).const_mul (hNorm x)
      refine le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun m ↦ ?_)
      dsimp only
      rw [mul_comm]
      exact Set.mem_iInter.mp hx.2 (approx ψ m)
    have hsmul_rat : ∀ (r : ℚ) (ψ : StrongDual ℝ E),
        Φ_fun x ((r : ℝ) • ψ) = (r : ℝ) * Φ_fun x ψ := by
      intro r ψ
      let seq : ℕ → List (ℚ × ℕ) := fun m ↦ (approx ψ m).map fun p ↦ (r * p.1, p.2)
      have h1 := hΦ_lim x hx seq ((r : ℝ) • ψ) (by
        have heq : (fun m ↦ qComb (seq m)) = fun m ↦ (r : ℝ) • qComb (approx ψ m) :=
          funext fun m ↦ hqsm_list r (approx ψ m)
        rw [heq]; exact tendsto_const_nhds.smul (happrox ψ))
      have h2 := (hΦ_lim x hx (approx ψ) ψ (happrox ψ)).const_mul (r : ℝ)
      have hseq_eq : (fun m ↦ G (seq m) x) = fun m ↦ (r : ℝ) * G (approx ψ m) x := by
        ext m; exact Set.mem_iInter.mp (Set.mem_iInter.mp hx.1.2 r) (approx ψ m)
      rw [hseq_eq] at h1
      exact tendsto_nhds_unique h1 h2
    have hsmul : ∀ (c : ℝ) (ψ : StrongDual ℝ E), Φ_fun x (c • ψ) = c * Φ_fun x ψ := by
      intro c ψ
      obtain ⟨rseq, hrseq⟩ := mem_closure_iff_seq_limit.mp (Rat.denseRange_cast c)
      choose rn hrn using fun m ↦ hrseq.1 m
      have hlim_r : Tendsto (fun m ↦ (rn m : ℝ)) atTop (𝓝 c) := by
        simpa only [hrn] using hrseq.2
      have hlim_rhs : Tendsto (fun m ↦ (rn m : ℝ) * Φ_fun x ψ) atTop (𝓝 (c * Φ_fun x ψ)) :=
        hlim_r.mul_const (Φ_fun x ψ)
      have hlim_lhs : Tendsto (fun m ↦ Φ_fun x ((rn m : ℝ) • ψ)) atTop (𝓝 (Φ_fun x (c • ψ))) := by
        have hdiff0 : Tendsto (fun m ↦ Φ_fun x ((rn m : ℝ) • ψ) - Φ_fun x (c • ψ))
            atTop (𝓝 0) := by
          have hsub : ∀ m, Φ_fun x ((rn m : ℝ) • ψ) - Φ_fun x (c • ψ) =
              Φ_fun x (((rn m : ℝ) - c) • ψ) := fun m ↦ by
            have hneg : Φ_fun x (-(c • ψ)) = -Φ_fun x (c • ψ) := by
              have h0 : Φ_fun x 0 = 0 := by simpa using hbd 0
              have := hadd (c • ψ) (-(c • ψ)); rw [add_neg_cancel, h0] at this; linarith
            have h1 := hadd ((rn m : ℝ) • ψ) (-(c • ψ))
            rw [← sub_eq_add_neg, hneg, ← sub_eq_add_neg] at h1
            rw [sub_smul, h1]
          simp_rw [hsub]
          have hnorm0 : Tendsto (fun m ↦ hNorm x * ‖((rn m : ℝ) - c) • ψ‖) atTop (𝓝 0) := by
            simpa only [sub_self, zero_smul, norm_zero, mul_zero] using
              (((hlim_r.sub (tendsto_const_nhds (x := c))).smul
                (tendsto_const_nhds (x := ψ))).norm).const_mul (hNorm x)
          exact squeeze_zero_norm (fun m ↦ by rw [Real.norm_eq_abs]; exact hbd _) hnorm0
        simpa only [sub_add_cancel, zero_add] using
          hdiff0.add (tendsto_const_nhds (x := Φ_fun x (c • ψ)))
      simp_rw [hsmul_rat] at hlim_lhs
      exact tendsto_nhds_unique hlim_lhs hlim_rhs
    let L : StrongDual ℝ E →ₗ[ℝ] ℝ :=
      { toFun := Φ_fun x
        map_add' := hadd
        map_smul' := fun c ψ ↦ by simpa only [RingHom.id_apply, smul_eq_mul] using hsmul c ψ }
    let Ψ : StrongDual ℝ (StrongDual ℝ E) :=
      L.mkContinuous (hNorm x) fun ψ ↦ by rw [Real.norm_eq_abs]; exact hbd ψ
    refine ⟨Ψ, fun _ ↦ rfl, LinearMap.mkContinuous_norm_le L hx.1.1.1 _⟩
  have hu_lim_ex : ∀ x : α, ∃ v : E,
      (x ∈ Ω_good → (∀ ψ : StrongDual ℝ E, ψ v = Φ_fun x ψ) ∧ ‖v‖ ≤ hNorm x) ∧
      (x ∉ Ω_good → v = 0) := by
    intro x
    by_cases hx : x ∈ Ω_good
    · obtain ⟨Ψ, hΨ_eq, hΨ_norm⟩ := hΦ_clm x hx
      obtain ⟨v, hv⟩ := hrefl Ψ
      refine ⟨v, fun _ ↦ ⟨fun ψ ↦ ?_, ?_⟩, fun h ↦ (h hx).elim⟩
      · have h1 := congrFun (congrArg DFunLike.coe hv) ψ
        simpa only [NormedSpace.dual_def, hΨ_eq] using h1
      · have h2 : ‖v‖ = ‖Ψ‖ :=
          ((NormedSpace.inclusionInDoubleDualLi ℝ).norm_map v).symm.trans (congrArg norm hv)
        exact h2.le.trans hΨ_norm
    · exact ⟨0, fun h ↦ (hx h).elim, fun _ ↦ rfl⟩
  choose u_lim hu_lim_good hu_lim_bad using hu_lim_ex
  have hu_lim_sm : StronglyMeasurable u_lim := by
    refine (TauCeti.stronglyMeasurable_iff_isSeparable_scalar_tests (𝕜 := ℝ) u_lim).mpr
      ⟨.of_separableSpace _, fun ψ ↦ ?_⟩
    have hfun : (fun x ↦ ψ (u_lim x)) = fun x ↦ Φ_fun x ψ := by
      ext x
      by_cases hx : x ∈ Ω_good
      · exact (hu_lim_good x hx).1 ψ
      · simp only [Φ_fun, hx, ↓reduceIte, hu_lim_bad x hx, map_zero]
    rw [hfun]
    refine measurable_of_tendsto_metrizable (f := fun m x ↦ Ω_good.indicator (G (approx ψ m)) x)
      (fun m ↦ (hG_sm (approx ψ m)).measurable.indicator hΩ_meas) (tendsto_pi_nhds.mpr fun x ↦ ?_)
    by_cases hx : x ∈ Ω_good
    · simp only [indicator_of_mem hx]
      exact hΦ_lim x hx (approx ψ) ψ (happrox ψ)
    · simp only [Φ_fun, hx, ↓reduceIte, indicator_of_notMem hx]
      exact tendsto_const_nhds
  have hu_lim_bd : eLpNorm u_lim pE μ ≤ ENNReal.ofReal M := by
    have hle : eLpNorm u_lim pE μ ≤ eLpNorm hNorm pE μ := by
      refine eLpNorm_mono_ae hu_lim_sm.aestronglyMeasurable ?_
      filter_upwards [hΩ_ae] with x hx
      rw [Real.norm_of_nonneg hx.1.1.1]
      exact (hu_lim_good x hx).2
    have hnorm_eq : eLpNorm hNorm pE μ = eLpNorm (hNorm_lp : α → ℝ) pE μ :=
      eLpNorm_congr_ae hhNorm_ae.symm
    have hlp_le : eLpNorm (hNorm_lp : α → ℝ) pE μ ≤ ENNReal.ofReal M := by
      rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top hNorm_lp)]
      exact ENNReal.ofReal_le_ofReal (by rwa [← Lp.norm_def])
    exact hle.trans (hnorm_eq ▸ hlp_le)
  have hu_lim_lp : MemLp u_lim pE μ :=
    memLp_iff_eLpNorm_of_isFiniteMeasure.mpr (hu_lim_bd.trans_lt ENNReal.ofReal_lt_top)
  have hweak_qComb : ∀ (l : List (ℚ × ℕ)) (S : Set α), MeasurableSet S →
      Tendsto (fun n ↦ ∫ x in S, qComb l (u (φ n) x) ∂μ) atTop
        (𝓝 (∫ x in S, qComb l (u_lim x) ∂μ)) := by
    intro l S hS
    have hlim := hG_setInt l S hS
    have hcongr : ∫ x in S, G l x ∂μ = ∫ x in S, qComb l (u_lim x) ∂μ := by
      refine setIntegral_congr_ae hS (hΩ_ae.mono fun x hx _ ↦ ?_)
      rw [(hu_lim_good x hx).1 (qComb l), hΦ_eq_G x hx l]
    rwa [hcongr] at hlim
  have hweak_const : ∀ (ψ₀ : StrongDual ℝ E) (S : Set α), MeasurableSet S →
      Tendsto (fun n ↦ ∫ x in S, ψ₀ (u (φ n) x) ∂μ) atTop (𝓝 (∫ x in S, ψ₀ (u_lim x) ∂μ)) := by
    intro ψ₀ S hS
    rw [Metric.tendsto_atTop]
    intro ε hε
    let Cμ : ℝ := (μ univ).toReal ^ q⁻¹ + 1
    have hCμ : 0 < Cμ := by positivity
    let δ : ℝ := ε / (3 * (M + 1) * Cμ)
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨_, ⟨l, rfl⟩, hl⟩ := Metric.mem_closure_iff.mp (hqComb_dense ψ₀) δ hδ
    rw [dist_eq_norm] at hl
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hweak_qComb l S hS)) (ε / 3) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hsf_norm : ∀ (w : α → E), MemLp w pE μ → eLpNorm w pE μ ≤ ENNReal.ofReal M →
        |∫ x in S, (ψ₀ - qComb l) (w x) ∂μ| ≤ ε / 3 := by
      intro w hw hw_bd
      let ψind : α → StrongDual ℝ E := S.indicator (fun _ ↦ ψ₀ - qComb l)
      have hψind_lp : MemLp ψind qE μ :=
        (memLp_const (ψ₀ - qComb l)).indicator hS.nullMeasurableSet
      have hhold := (holder_enorm_apply_le hp rfl hψind_lp hw).2
      have heq_ind : ∫ x, ψind x (w x) ∂μ = ∫ x in S, (ψ₀ - qComb l) (w x) ∂μ := by
        rw [← integral_indicator hS]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        by_cases hxS : x ∈ S <;> simp [ψind, hxS]
      rw [heq_ind] at hhold
      have hψ_eLp : (eLpNorm ψind qE μ).toReal ≤ ‖ψ₀ - qComb l‖ * (μ univ).toReal ^ q⁻¹ := by
        have h1 : eLpNorm ψind qE μ ≤ eLpNorm (fun _ : α ↦ ψ₀ - qComb l) qE μ :=
          eLpNorm_mono hψind_lp.aestronglyMeasurable fun x ↦ by
            by_cases hxS : x ∈ S <;> simp [ψind, hxS]
        have h2 : eLpNorm (fun _ : α ↦ ψ₀ - qComb l) qE μ =
            ‖ψ₀ - qComb l‖ₑ * μ univ ^ (1 / qE.toReal) :=
          eLpNorm_const' (ψ₀ - qComb l) (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top
        rw [h2, ENNReal.toReal_ofReal hq_pos.le, one_div] at h1
        have htop : ‖ψ₀ - qComb l‖ₑ * μ univ ^ q⁻¹ ≠ ∞ :=
          ENNReal.mul_ne_top eNorm_ne_top (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr hq_pos.le)
            (measure_ne_top μ univ)).ne
        have h3 := ENNReal.toReal_mono htop h1
        rwa [ENNReal.toReal_mul, toReal_eNorm, ← ENNReal.toReal_rpow] at h3
      have hw_eLp : (eLpNorm w pE μ).toReal ≤ M :=
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top hw_bd).trans_eq (ENNReal.toReal_ofReal hM_nn)
      have hprod_le : (eLpNorm ψind qE μ).toReal * (eLpNorm w pE μ).toReal ≤
          δ * Cμ * (M + 1) := by
        calc (eLpNorm ψind qE μ).toReal * (eLpNorm w pE μ).toReal
            ≤ (‖ψ₀ - qComb l‖ * (μ univ).toReal ^ q⁻¹) * M :=
              mul_le_mul hψ_eLp hw_eLp ENNReal.toReal_nonneg
                (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg ENNReal.toReal_nonneg _))
          _ ≤ (δ * Cμ) * (M + 1) := by
              refine mul_le_mul ?_ (by linarith) hM_nn (mul_nonneg hδ.le hCμ.le)
              exact mul_le_mul hl.le (by dsimp only [Cμ]; linarith)
                (Real.rpow_nonneg ENNReal.toReal_nonneg _) hδ.le
      have hEq : δ * Cμ * (M + 1) = ε / 3 := by dsimp only [δ]; field_simp
      exact hhold.trans (hprod_le.trans_eq hEq)
    have h_int_fn : ∀ (f : StrongDual ℝ E) (w : α → E), MemLp w pE μ →
        IntegrableOn (fun x ↦ f (w x)) S μ := fun f w hw ↦
      ((holder_enorm_apply_le hp rfl (memLp_const f) hw).1).integrableOn
    have hsplit_n : ∫ x in S, ψ₀ (u (φ n) x) ∂μ - ∫ x in S, qComb l (u (φ n) x) ∂μ =
        ∫ x in S, (ψ₀ - qComb l) (u (φ n) x) ∂μ := by
      rw [← integral_sub (h_int_fn ψ₀ _ (hu_lp (φ n))) (h_int_fn (qComb l) _ (hu_lp (φ n)))]
      rfl
    have hsplit_lim : ∫ x in S, ψ₀ (u_lim x) ∂μ - ∫ x in S, qComb l (u_lim x) ∂μ =
        ∫ x in S, (ψ₀ - qComb l) (u_lim x) ∂μ := by
      rw [← integral_sub (h_int_fn ψ₀ _ hu_lim_lp) (h_int_fn (qComb l) _ hu_lim_lp)]
      rfl
    have hN_n := hN n hn
    rw [Real.dist_eq] at hN_n ⊢
    have h1 := hsf_norm (u (φ n)) (hu_lp (φ n)) (hu_bd (φ n))
    have h2 := hsf_norm u_lim hu_lim_lp hu_lim_bd
    rw [← hsplit_n] at h1
    rw [← hsplit_lim] at h2
    have htri := abs_sub_le_three_terms (∫ x in S, ψ₀ (u (φ n) x) ∂μ)
      (∫ x in S, qComb l (u (φ n) x) ∂μ) (∫ x in S, qComb l (u_lim x) ∂μ)
      (∫ x in S, ψ₀ (u_lim x) ∂μ)
    linarith
  have hsf_memLp : ∀ f : SimpleFunc α (StrongDual ℝ E), MemLp f qE μ := fun f ↦
    (memLp_top_of_bound f.stronglyMeasurable.aestronglyMeasurable
      ((f.range.sup (fun y ↦ (‖y‖₊ : ℝ≥0)) : ℝ≥0) : ℝ)
      (Eventually.of_forall fun x ↦ by
        exact_mod_cast
          Finset.le_sup (f := fun y ↦ (‖y‖₊ : ℝ≥0)) (f.mem_range_self x))).mono_exponent le_top
  have hweak_sf : ∀ s : SimpleFunc α (StrongDual ℝ E),
      Tendsto (fun n ↦ ∫ x, s x (u (φ n) x) ∂μ) atTop (𝓝 (∫ x, s x (u_lim x) ∂μ)) := by
    intro s
    refine SimpleFunc.induction (motive := fun f : SimpleFunc α (StrongDual ℝ E) ↦
      Tendsto (fun n ↦ ∫ x, f x (u (φ n) x) ∂μ) atTop (𝓝 (∫ x, f x (u_lim x) ∂μ))) ?_ ?_ s
    · intro ψ₀ S hS
      have hrew : ∀ w : α → E, ∫ x, SimpleFunc.piecewise S hS (SimpleFunc.const α ψ₀)
          (SimpleFunc.const α 0) x (w x) ∂μ = ∫ x in S, ψ₀ (w x) ∂μ := fun w ↦ by
        rw [← integral_indicator hS]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        by_cases hxS : x ∈ S <;> simp [SimpleFunc.piecewise_apply, hxS]
      simp_rw [hrew]
      exact hweak_const ψ₀ S hS
    · intro f g _ hf hg
      have hadd_w : ∀ w : α → E, MemLp w pE μ →
          ∫ x, (f + g) x (w x) ∂μ = (∫ x, f x (w x) ∂μ) + ∫ x, g x (w x) ∂μ := fun w hw ↦ by
        have hfi := (holder_enorm_apply_le hp rfl (hsf_memLp f) hw).1
        have hgi := (holder_enorm_apply_le hp rfl (hsf_memLp g) hw).1
        rw [← integral_add hfi hgi]
        rfl
      simp_rw [hadd_w (u (φ _)) (hu_lp (φ _)), hadd_w u_lim hu_lim_lp]
      exact hf.add hg
  refine ⟨φ, u_lim, hφ_strict, hu_lim_sm, hu_lim_bd, fun ψ hψ ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ψ_lp : Lp (StrongDual ℝ E) qE μ := hψ.toLp ψ
  obtain ⟨s_lp, hs_dist⟩ := Metric.denseRange_iff.mp
    (MeasureTheory.Lp.simpleFunc.denseRange (E := StrongDual ℝ E) (μ := μ)
      (p := qE) ENNReal.ofReal_ne_top) ψ_lp (ε / (3 * (M + 1))) (div_pos hε (by positivity))
  let s : SimpleFunc α (StrongDual ℝ E) := MeasureTheory.Lp.simpleFunc.toSimpleFunc s_lp
  have hs_coe : (s : α → StrongDual ℝ E) =ᵐ[μ] (s_lp : α → StrongDual ℝ E) :=
    MeasureTheory.Lp.simpleFunc.toSimpleFunc_eq_toFun s_lp
  have hdiff_eLp : (eLpNorm (ψ - (s : α → StrongDual ℝ E)) qE μ).toReal < ε / (3 * (M + 1)) := by
    have hae : (ψ - (s : α → StrongDual ℝ E)) =ᵐ[μ]
        ((ψ_lp - (s_lp : Lp (StrongDual ℝ E) qE μ) : Lp (StrongDual ℝ E) qE μ) :
          α → StrongDual ℝ E) := by
      filter_upwards [MemLp.coeFn_toLp hψ, hs_coe,
        Lp.coeFn_sub ψ_lp (s_lp : Lp (StrongDual ℝ E) qE μ)] with x h1 h2 h3
      simp only [Pi.sub_apply] at h3 ⊢
      rw [h3, h1, h2]
    rw [eLpNorm_congr_ae hae, ← Lp.norm_def, ← dist_eq_norm]
    exact hs_dist
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hweak_sf s)) (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdiff_bd : ∀ w : α → E, MemLp w pE μ → eLpNorm w pE μ ≤ ENNReal.ofReal M →
      |∫ x, ψ x (w x) ∂μ - ∫ x, s x (w x) ∂μ| ≤ ε / 3 := by
    intro w hw hw_bd
    have hsi := (holder_enorm_apply_le hp rfl (hsf_memLp s) hw).1
    have hψi := (holder_enorm_apply_le hp rfl hψ hw).1
    have hsub : ∫ x, ψ x (w x) ∂μ - ∫ x, s x (w x) ∂μ =
        ∫ x, (ψ - (s : α → StrongDual ℝ E)) x (w x) ∂μ := by
      rw [← integral_sub hψi hsi]; rfl
    rw [hsub]
    have hhold := (holder_enorm_apply_le hp rfl (hψ.sub (hsf_memLp s)) hw).2
    have hw_r : (eLpNorm w pE μ).toReal ≤ M :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hw_bd).trans_eq (ENNReal.toReal_ofReal hM_nn)
    calc |∫ x, (ψ - (s : α → StrongDual ℝ E)) x (w x) ∂μ|
        ≤ (eLpNorm (ψ - (s : α → StrongDual ℝ E)) qE μ).toReal * (eLpNorm w pE μ).toReal := hhold
      _ ≤ (ε / (3 * (M + 1))) * M :=
          mul_le_mul hdiff_eLp.le hw_r ENNReal.toReal_nonneg (div_nonneg hε.le (by positivity))
      _ ≤ (ε / (3 * (M + 1))) * (M + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hε.le (by positivity))
      _ = ε / 3 := by field_simp
  have hN_n := hN n hn
  rw [Real.dist_eq] at hN_n ⊢
  have h1 := hdiff_bd (u (φ n)) (hu_lp (φ n)) (hu_bd (φ n))
  have h2 := hdiff_bd u_lim hu_lim_lp hu_lim_bd
  have htri := abs_sub_le_three_terms (∫ x, ψ x (u (φ n) x) ∂μ) (∫ x, s x (u (φ n) x) ∂μ)
    (∫ x, s x (u_lim x) ∂μ) (∫ x, ψ x (u_lim x) ∂μ)
  linarith

/-- Dual specialization of `exists_subseq_tendsto_weak_bochner`: weak sequential compactness in
`L^q(μ; V*)` paired against all test fields `v ∈ L^p(μ; V)`. -/
theorem exists_subseq_tendsto_weak_bochner_dual {α V : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} [IsFiniteMeasure μ] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace.SeparableSpace V]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    {p : ℝ} (hp : 1 < p) {M : ℝ} (hM_nn : 0 ≤ M)
    {η : ℕ → α → StrongDual ℝ V} (hη_sm : ∀ n, StronglyMeasurable (η n))
    (hη_bd : ∀ n, eLpNorm (η n) (ENNReal.ofReal (p / (p - 1))) μ ≤ ENNReal.ofReal M) :
    ∃ (φ : ℕ → ℕ) (η_lim : α → StrongDual ℝ V), StrictMono φ ∧ StronglyMeasurable η_lim ∧
      eLpNorm η_lim (ENNReal.ofReal (p / (p - 1))) μ ≤ ENNReal.ofReal M ∧
      ∀ (v : α → V), MemLp v (ENNReal.ofReal p) μ →
        Tendsto (fun n ↦ ∫ x, η (φ n) x (v x) ∂μ) atTop (𝓝 (∫ x, η_lim x (v x) ∂μ)) := by
  let _ : TopologicalSpace.SeparableSpace (StrongDual ℝ V) :=
    separableSpace_strongDual_of_reflexive hrefl
  have hq : 1 < p / (p - 1) := by rw [one_lt_div (by linarith)]; linarith
  have hq_conj : (p / (p - 1)) / (p / (p - 1) - 1) = p := by field_simp; ring
  have hdual_refl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (StrongDual ℝ V)) :=
    TauCeti.surjective_inclusionInDoubleDual_strongDual hrefl
  obtain ⟨φ, η_lim, hφ, hsm, hbd, hweak⟩ :=
    exists_subseq_tendsto_weak_bochner hdual_refl hq hM_nn hη_sm hη_bd
  refine ⟨φ, η_lim, hφ, hsm, hbd, fun v hv ↦ ?_⟩
  let J : V →L[ℝ] StrongDual ℝ (StrongDual ℝ V) := NormedSpace.inclusionInDoubleDual ℝ V
  have hJv : MemLp (fun x ↦ J (v x)) (ENNReal.ofReal ((p / (p - 1)) / (p / (p - 1) - 1))) μ := by
    rw [hq_conj]
    exact (hv.norm.const_mul ‖J‖).mono'
      (J.continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ J.le_opNorm (v x))
  simpa only [J, NormedSpace.dual_def] using hweak (fun x ↦ J (v x)) hJv

end ProbabilityTheory
