module

public import PaperLib.Dynamics.ConformalIFS.NonAutonomous.Pressure
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import PaperLib.MeasureTheory.Geometric.PointwiseFrostman
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Probability.ProductMeasure
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Bowen's Formula for Non-Autonomous Conformal Iterated Function Systems

This module establishes Rempe-Gillen and Urbański (2016) Theorem 1.1 (Bowen's formula) for
non-autonomous conformal iterated function systems (NCIFSs) under standard Lean axioms:

1. **Unconditional upper bound**: `Dynamics.IsNonAutonomousCIFS.dimH_limitSet_le_ncifsBowenDim`
   proves `dimH h.limitSet ≤ ncifsBowenDim φ X` for every NCIFS on a nontrivial
   finite-dimensional real inner product space, without requiring subexponential alphabet growth.
2. **Subexponential lower bound and Bowen's formula**: under `Dynamics.IsSubexponentiallyBounded I`,
   `Dynamics.IsNonAutonomousCIFS.ncifsBowenDim_le_dimH_limitSet` and
   `Dynamics.IsNonAutonomousCIFS.dimH_limitSet_eq_ncifsBowenDim` establish
   `dimH h.limitSet = ncifsBowenDim φ X`, together with the `sSup`/`sInf` characterizations,
   ambient dimension bound `dimH_limitSet_le_finrank`, and nonnegative-pressure lower bound
   `ofReal_le_dimH_limitSet_of_nonneg_ncifsLowerPressure`.
3. **Non-vacuity witnesses**: exact Hausdorff dimension `0 < dimH = log 2 / log 3 < 1` of the
   middle-thirds Cantor non-autonomous limit set (`Dynamics.dimH_limitSet_cantor_eq`,
   `Dynamics.dimH_limitSet_cantor_lt_one`, `Dynamics.dimH_limitSet_cantor_pos`).

## Main declarations

- `Dynamics.IsNonAutonomousCIFS.dimH_limitSet_le_ncifsBowenDim`
- `Dynamics.IsNonAutonomousCIFS.ofReal_le_ncifsBowenDim_of_nonneg_ncifsLowerPressure`
- `Dynamics.IsNonAutonomousCIFS.ncifsBowenDim_le_dimH_limitSet`
- `Dynamics.IsNonAutonomousCIFS.dimH_limitSet_eq_ncifsBowenDim`
- `Dynamics.IsNonAutonomousCIFS.dimH_limitSet_eq_ncifsBowenDim_V`
- `Dynamics.IsNonAutonomousCIFS.dimH_limitSet_eq_sSup_pos`
- `Dynamics.IsNonAutonomousCIFS.dimH_limitSet_eq_sInf_lt_zero`
- `Dynamics.IsNonAutonomousCIFS.ofReal_le_dimH_limitSet_of_nonneg_ncifsLowerPressure`
- `Dynamics.IsNonAutonomousCIFS.dimH_limitSet_le_finrank`
- `Dynamics.dimH_limitSet_cantor_eq`, `Dynamics.dimH_limitSet_cantor_lt_one`,
  `Dynamics.dimH_limitSet_cantor_pos`

## References

* Yuto Nakajima, Hiroki Takahasi, *Hausdorff dimension of sets with restricted, slowly growing
  partial quotients in semi-regular continued fractions*, arXiv:2209.08318 (2022) (source
  licensed under CC0 1.0).
-/

public section

open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

namespace Dynamics

universe u

/-! ### Section 1: Block Flattening and Prefix Subsets -/

section BlockFlat

private lemma heq_segWord_idx {I : ℕ → Type u} {m len : ℕ} (w : SegWord I m len)
    {k₁ k₂ : Fin len} (hk : k₁.val = k₂.val) : w k₁ ≍ w k₂ := congr_arg_heq w (Fin.ext hk)

private def flatBlock {I : ℕ → Type u} (L₀ : ℕ) :
    ∀ {K : ℕ}, SegWord (fun k ↦ SegWord I (k * L₀) L₀) 0 K → SegWord I 0 (K * L₀)
  | 0, _ => (SegWord.nil 0).castLen (Nat.zero_mul L₀).symm
  | K + 1, b => (segWordAppend (flatBlock L₀ b.init)
      ((b (Fin.last K)).castStart (by simp))).castLen (Nat.succ_mul K L₀).symm

private lemma flatBlock_snoc {I : ℕ → Type u} (L₀ : ℕ) {K : ℕ}
    (u : SegWord (fun k ↦ SegWord I (k * L₀) L₀) 0 K) (a : SegWord I ((0 + K) * L₀) L₀) :
    flatBlock L₀ (u.snoc a) =
      (segWordAppend (flatBlock L₀ u) (a.castStart (by simp))).castLen
        (Nat.succ_mul K L₀).symm := by
  simp [flatBlock]

private lemma flatBlock_apply_mul_add {I : ℕ → Type u} {L₀ : ℕ} (hL₀ : 0 < L₀) :
    ∀ {K : ℕ} (b : SegWord (fun k ↦ SegWord I (k * L₀) L₀) 0 K)
      {q r : ℕ} (hq : q < K) (hr : r < L₀) (hqr : q * L₀ + r < K * L₀),
      (flatBlock L₀ b) ⟨q * L₀ + r, hqr⟩ ≍ (b ⟨q, hq⟩) ⟨r, hr⟩
  | 0, _, _, _, hq, _, _ => absurd hq (Nat.not_lt_zero _)
  | K + 1, b, q, r, hq, hr, hqr => by
    have hcl : (flatBlock L₀ b) ⟨q * L₀ + r, hqr⟩ ≍
        segWordAppend (flatBlock L₀ b.init) ((b (Fin.last K)).castStart (by simp))
          ⟨q * L₀ + r, (Nat.succ_mul K L₀).symm ▸ hqr⟩ := by
      dsimp only [flatBlock]
      rw [SegWord.castLen_apply]
      exact (cast_heq _ _).trans (heq_segWord_idx _ rfl)
    refine hcl.trans ?_
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hq) with hq' | hq_eq
    · have hlt : q * L₀ + r < K * L₀ := by nlinarith
      have hidx : (⟨q * L₀ + r, (Nat.succ_mul K L₀).symm ▸ hqr⟩ : Fin (K * L₀ + L₀)) =
          Fin.castAdd L₀ ⟨q * L₀ + r, hlt⟩ := rfl
      rw [hidx, segWordAppend_castAdd]
      exact (flatBlock_apply_mul_add hL₀ b.init hq' hr hlt).trans (by
        rw [SegWord.init_apply]; exact HEq.rfl)
    · have hidx : (⟨q * L₀ + r, (Nat.succ_mul K L₀).symm ▸ hqr⟩ : Fin (K * L₀ + L₀)) =
          Fin.natAdd (K * L₀) ⟨r, hr⟩ := Fin.ext (by simp [hq_eq])
      rw [hidx, segWordAppend_natAdd]
      refine (cast_heq _ _).trans ?_
      rw [SegWord.castStart_apply]
      exact (cast_heq _ _).trans
        (congr_arg_heq (fun k : Fin (K + 1) ↦ (b k) ⟨r, hr⟩)
          (Fin.ext ((Fin.val_last K).trans hq_eq.symm)))

private lemma flatBlock_injective {I : ℕ → Type u} {L₀ : ℕ} (hL₀ : 0 < L₀) {K : ℕ} :
    Function.Injective (flatBlock (I := I) L₀ (K := K)) := by
  intro b₁ b₂ h
  ext q r
  have hqr : q.val * L₀ + r.val < K * L₀ := by nlinarith [q.isLt, r.isLt]
  have h1 := flatBlock_apply_mul_add hL₀ b₁ q.isLt r.isLt hqr
  have h2 := flatBlock_apply_mul_add hL₀ b₂ q.isLt r.isLt hqr
  rw [h] at h1
  exact eq_of_heq (h1.symm.trans h2)

private lemma flatBlock_isPrefix_imp {I : ℕ → Type u} {L₀ : ℕ} (hL₀ : 0 < L₀)
    {K₁ K₂ : ℕ} {b₁ : SegWord (fun k ↦ SegWord I (k * L₀) L₀) 0 K₁}
    {b₂ : SegWord (fun k ↦ SegWord I (k * L₀) L₀) 0 K₂}
    (hp : (flatBlock L₀ b₁).IsPrefix (flatBlock L₀ b₂)) : b₁.IsPrefix b₂ := by
  obtain ⟨hlen, hpref⟩ := SegWord.isPrefix_iff.mp hp
  have hK : K₁ ≤ K₂ := Nat.le_of_mul_le_mul_right hlen hL₀
  rw [SegWord.isPrefix_iff]
  refine ⟨hK, fun q ↦ ?_⟩
  ext r
  have h1 : q.val * L₀ + r.val < K₁ * L₀ := by nlinarith [q.isLt, r.isLt]
  have h2 : q.val * L₀ + r.val < K₂ * L₀ := lt_of_lt_of_le h1 hlen
  have he1 := flatBlock_apply_mul_add hL₀ b₁ q.isLt r.isLt h1
  have he2 := flatBlock_apply_mul_add hL₀ b₂ (lt_of_lt_of_le q.isLt hK) r.isLt h2
  have heq_f : (flatBlock L₀ b₁) ⟨q.val * L₀ + r.val, h1⟩ =
      (flatBlock L₀ b₂) ⟨q.val * L₀ + r.val, h2⟩ := hpref ⟨q.val * L₀ + r.val, h1⟩
  exact eq_of_heq (he1.symm.trans ((heq_of_eq heq_f).trans he2))

private def blockUnpack {I : ℕ → Type u} {L₀ : ℕ} (hL₀ : 0 < L₀)
    (ω : ∀ k, SegWord I (k * L₀) L₀) (n : ℕ) : I n :=
  cast (congrArg I (Nat.div_add_mod' n L₀)) ((ω (n / L₀)) ⟨n % L₀, Nat.mod_lt n hL₀⟩)

private lemma heq_block_app {I : ℕ → Type u} {L₀ : ℕ} (ω : ∀ k, SegWord I (k * L₀) L₀)
    {k₁ k₂ : ℕ} (hk : k₁ = k₂) {r₁ r₂ : Fin L₀} (hr : r₁ = r₂) :
    (ω k₁) r₁ ≍ (ω k₂) r₂ := by
  subst hk hr; exact HEq.rfl

private lemma flatBlock_segRestrict {I : ℕ → Type u} {L₀ : ℕ} (hL₀ : 0 < L₀)
    (ω : ∀ k, SegWord I (k * L₀) L₀) (K : ℕ) :
    flatBlock L₀ (segRestrict ω 0 K) = segRestrict (blockUnpack hL₀ ω) 0 (K * L₀) := by
  ext j
  apply eq_of_heq
  have hq : j.val / L₀ < K := Nat.div_lt_of_lt_mul (Nat.mul_comm K L₀ ▸ j.isLt)
  have hr : j.val % L₀ < L₀ := Nat.mod_lt j.val hL₀
  have hqr : j.val / L₀ * L₀ + j.val % L₀ = j.val := Nat.div_add_mod' j.val L₀
  have hflat := flatBlock_apply_mul_add hL₀ (segRestrict ω 0 K) hq hr (by rw [hqr]; exact j.isLt)
  have hj_idx : (⟨j.val / L₀ * L₀ + j.val % L₀, by rw [hqr]; exact j.isLt⟩ : Fin (K * L₀)) = j :=
    Fin.ext hqr
  rw [hj_idx] at hflat
  refine hflat.trans ?_
  rw [segRestrict_apply, segRestrict_apply, blockUnpack]
  exact (heq_block_app ω (by simp : 0 + j.val / L₀ = (0 + j.val) / L₀)
    (Fin.ext (by simp : j.val % L₀ = (0 + j.val) % L₀))).trans (cast_heq _ _).symm

private lemma continuous_blockUnpack {I : ℕ → Type u} {L₀ : ℕ} (hL₀ : 0 < L₀)
    [∀ n, TopologicalSpace (I n)] [∀ k, TopologicalSpace (SegWord I (k * L₀) L₀)]
    [∀ k, DiscreteTopology (SegWord I (k * L₀) L₀)] :
    Continuous (blockUnpack (I := I) hL₀) :=
  continuous_pi fun n ↦
    (continuous_of_discreteTopology (f := fun w : SegWord I ((n / L₀) * L₀) L₀ ↦
      cast (congrArg I (Nat.div_add_mod' n L₀)) (w ⟨n % L₀, Nat.mod_lt n hL₀⟩))).comp
      (continuous_apply (n / L₀))

private lemma ncifsDerivSupNorm_flatBlock_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {I : ℕ → Type u} {φ : ∀ n, I n → E → E} {X V : Set E} [Nontrivial E]
    (h : IsNonAutonomousCIFS φ X V) {C : ℝ} (hC : 1 ≤ C)
    (hbdp : ∀ (m len : ℕ) (w : SegWord I m len), ∀ x ∈ V, ∀ y ∈ V,
      ‖fderiv ℝ (segWordMap φ w) y‖ ≤ C * ‖fderiv ℝ (segWordMap φ w) x‖)
    (L₀ : ℕ) : ∀ {K : ℕ} (b : SegWord (fun k ↦ SegWord I (k * L₀) L₀) 0 K),
      (C⁻¹) ^ K * (∏ k : Fin K, ncifsDerivSupNorm φ V (b k)) ≤
        ncifsDerivSupNorm φ V (flatBlock L₀ b)
  | 0, _ => by
    simp [flatBlock, ncifsDerivSupNorm_zero φ h.nonempty_V]
  | K + 1, b => by
    have hCpos := zero_lt_one.trans_le hC
    have ih := ncifsDerivSupNorm_flatBlock_ge h hC hbdp L₀ b.init
    have hstep := h.le_ncifsDerivSupNorm_append hCpos hbdp
      (flatBlock L₀ b.init) ((b (Fin.last K)).castStart (by simp))
    simp only [ncifsDerivSupNorm_castStart] at hstep
    have heq : flatBlock L₀ b = (segWordAppend (flatBlock L₀ b.init)
        ((b (Fin.last K)).castStart (by simp))).castLen (Nat.succ_mul K L₀).symm := rfl
    rw [heq, ncifsDerivSupNorm_castLen, pow_succ', Fin.prod_univ_castSucc]
    calc (C⁻¹ * (C⁻¹) ^ K) * ((∏ k : Fin K, ncifsDerivSupNorm φ V (b k.castSucc)) *
            ncifsDerivSupNorm φ V (b (Fin.last K)))
        = C⁻¹ * ((C⁻¹) ^ K * ∏ k : Fin K, ncifsDerivSupNorm φ V (b.init k)) *
            ncifsDerivSupNorm φ V (b (Fin.last K)) := by
            simp only [SegWord.init_apply]; ring
      _ ≤ C⁻¹ * ncifsDerivSupNorm φ V (flatBlock L₀ b.init) *
            ncifsDerivSupNorm φ V (b (Fin.last K)) := by
            have hnn := ncifsDerivSupNorm_nonneg φ V (b (Fin.last K))
            gcongr
      _ ≤ ncifsDerivSupNorm φ V (segWordAppend (flatBlock L₀ b.init)
            ((b (Fin.last K)).castStart (by simp))) := hstep

private lemma segWordMap_image_X_subset_of_isPrefix {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {I : ℕ → Type u} {φ : ∀ n, I n → E → E} {X V : Set E} (h : IsNonAutonomousCIFS φ X V)
    {m len₁ len₂ : ℕ} {u : SegWord I m len₁} {v : SegWord I m len₂} (hp : u.IsPrefix v) :
    segWordMap φ v '' X ⊆ segWordMap φ u '' X := by
  obtain ⟨hlen, hpref⟩ := SegWord.isPrefix_iff.mp hp
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hlen
  let v' : SegWord I m (len₁ + d) := v.castLen hd
  let sp := segWordSplit v'
  have hsp1 : sp.1 = u := by
    ext i
    rw [segWordSplit_fst_apply]
    apply eq_of_heq
    have h1 : v' (Fin.castAdd d i) ≍ v (Fin.castLE hlen i) := by
      dsimp only [v']
      rw [SegWord.castLen_apply]
      exact (cast_heq _ _).trans (heq_segWord_idx v rfl)
    exact h1.trans (heq_of_eq (hpref i).symm)
  have hrec : segWordAppend u sp.2 = v' := by
    rw [← hsp1]
    dsimp only [sp]
    rw [← segWordAddEquiv_apply m len₁ d, ← segWordAddEquiv_symm_apply m len₁ d,
      Equiv.symm_apply_apply]
  rintro _ ⟨x, hx, rfl⟩
  have hv_eq : segWordMap φ v x = segWordMap φ v' x := (segWordMap_castLen φ hd v x).symm
  rw [hv_eq, ← hrec, segWordMap_append]
  exact ⟨segWordMap φ sp.2 x, h.segWordMap_mapsTo_X sp.2 hx, rfl⟩

private lemma heq_ncifsDerivSupNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : ℕ → Type u} (φ : ∀ n, I n → E → E) (S : Set E)
    {m₁ m₂ len : ℕ} (hm : m₁ = m₂) (w₁ : SegWord I m₁ len) (w₂ : SegWord I m₂ len)
    (hw : w₁ ≍ w₂) : ncifsDerivSupNorm φ S w₁ = ncifsDerivSupNorm φ S w₂ := by
  subst hm; cases hw; rfl

end BlockFlat

/-! ### Section 2: Upper Bound on Hausdorff Dimension -/

section BowenFormula

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {I : ℕ → Type u} {φ : ∀ n, I n → E → E} {X V : Set E}

private lemma dimH_limitSet_le_of_ncifsLowerPressure_neg [Nontrivial E]
    (h : IsNonAutonomousCIFS φ X V) {t : ℝ≥0} (ht : ncifsLowerPressure φ X t < 0) :
    dimH h.limitSet ≤ (t : ℝ≥0∞) := by
  have htV : ncifsLowerPressure φ V t < 0 := h.ncifsLowerPressure_X_eq_V t ▸ ht
  obtain ⟨δ, hδ_pos, hP_lt⟩ :
      ∃ δ : ℝ, 0 < δ ∧ ncifsLowerPressure φ V t < ((-δ : ℝ) : EReal) := by
    rcases eq_or_ne (ncifsLowerPressure φ V t) ⊥ with hbot | hnbot
    · exact ⟨1, one_pos, hbot ▸ EReal.bot_lt_coe _⟩
    · have hntop : ncifsLowerPressure φ V t ≠ ⊤ := (htV.trans (EReal.coe_lt_top 0)).ne
      lift ncifsLowerPressure φ V t to ℝ using ⟨hntop, hnbot⟩ with p
      rw [← EReal.coe_zero, EReal.coe_lt_coe_iff] at htV
      refine ⟨-p / 2, by linarith, ?_⟩
      rw [EReal.coe_lt_coe_iff]; linarith
  have hfreq_lt : ∃ᶠ n : ℕ in atTop,
      (if ncifsPartition φ V 0 n t = ⊤ then (⊤ : EReal)
      else if ncifsPartition φ V 0 n t = 0 then (⊥ : EReal)
      else ((Real.log (ncifsPartition φ V 0 n t).toReal / (n : ℝ) : ℝ) : EReal)) <
        ((-δ : ℝ) : EReal) := by
    rw [ncifsLowerPressure_def] at hP_lt
    by_contra hnot
    have hev : ∀ᶠ n : ℕ in atTop, ((-δ : ℝ) : EReal) ≤
        if ncifsPartition φ V 0 n t = ⊤ then (⊤ : EReal)
        else if ncifsPartition φ V 0 n t = 0 then (⊥ : EReal)
        else ((Real.log (ncifsPartition φ V 0 n t).toReal / (n : ℝ) : ℝ) : EReal) := by
      simpa only [Filter.not_frequently, not_lt] using hnot
    exact hP_lt.not_ge (Filter.le_liminf_of_le (h := hev))
  have hfreq_part : ∃ᶠ n : ℕ in atTop,
      ncifsPartition φ V 0 n t ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) * δ)) := by
    refine (hfreq_lt.and_eventually (eventually_ge_atTop 1)).mono fun n ⟨hn_lt, hn1⟩ ↦ ?_
    simp only [(h.ncifsPartition_lt_top V 0 n t).ne, (h.ncifsPartition_pos 0 n t).ne',
      ↓reduceIte, EReal.coe_lt_coe_iff] at hn_lt
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hlog : Real.log (ncifsPartition φ V 0 n t).toReal < -(n : ℝ) * δ := by
      rw [div_lt_iff₀ hn_pos] at hn_lt; linarith
    have hle := (Real.exp_lt_exp.mpr hlog).le
    rw [Real.exp_log (ENNReal.toReal_pos (h.ncifsPartition_pos 0 n t).ne'
      (h.ncifsPartition_lt_top V 0 n t).ne)] at hle
    rw [← ENNReal.ofReal_toReal (h.ncifsPartition_lt_top V 0 n t).ne]
    exact ENNReal.ofReal_le_ofReal hle
  have _ : ∀ k, Finite (I k) := h.finite_index
  have _ : ∀ n, Countable (SegWord I 0 n) := fun _ ↦ inferInstance
  obtain ⟨C_d, hCd_nn, γ, hγ, L_contr, hdiam_pow⟩ := h.exists_diam_wordMap_le_pow
  obtain ⟨D₁, hD₁, hdiam_X⟩ := h.exists_diam_image_X_bounds
  have hD₁p : 0 < D₁ := zero_lt_one.trans_le hD₁
  let r_cov : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (C_d * γ ^ n)
  have hr_cov : Tendsto r_cov atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ C_d * γ ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C_d)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hγ.1.le hγ.2)
    simpa [r_cov, Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h0
  let cov : ∀ n : ℕ, SegWord I 0 n → Set E := fun _ w ↦ segWordMap φ w '' X
  have hμH_le := MeasureTheory.Measure.hausdorffMeasure_le_liminf_tsum (t : ℝ) h.limitSet
    r_cov hr_cov cov (eventually_ge_atTop L_contr |>.mono fun n hn w ↦ by
      rw [← ENNReal.ofReal_toReal (h.isCompact_segWordMap_image_X w).isBounded.ediam_ne_top]
      exact ENNReal.ofReal_le_ofReal (hdiam_pow 0 n hn w))
    (Eventually.of_forall fun n _ hx ↦ by
      rw [IsNonAutonomousCIFS.limitSet_def] at hx
      obtain ⟨ω, rfl⟩ := hx
      exact mem_iUnion.mpr ⟨segRestrict ω 0 n, h.codingMap_mem_segWordMap_image ω n⟩)
  have hsum_le : ∀ n : ℕ,
      (∑' w : SegWord I 0 n, ediam (cov n w) ^ (t : ℝ)) ≤
        ENNReal.ofReal (D₁ ^ (t : ℝ)) * ncifsPartition φ V 0 n t := fun n ↦ by
    rw [ncifsPartition_def, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun w ↦ ?_
    rw [← ENNReal.ofReal_toReal (h.isCompact_segWordMap_image_X w).isBounded.ediam_ne_top]
    refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hdiam_X 0 n w).2)
      t.coe_nonneg).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hD₁p.le (ncifsDerivSupNorm_nonneg _ _ _))
      t.coe_nonneg, Real.mul_rpow hD₁p.le (ncifsDerivSupNorm_nonneg _ _ _),
      ENNReal.ofReal_mul (Real.rpow_nonneg hD₁p.le _)]
  have htend_rhs : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal (D₁ ^ (t : ℝ)) * ENNReal.ofReal (Real.exp (-(n : ℝ) * δ)))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) * δ)) atTop (𝓝 0) := by
      refine (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ_pos))).congr fun n ↦ ?_
      rw [← Real.exp_natCast_mul, mul_neg, neg_mul]
    have h1 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (-(n : ℝ) * δ))) atTop (𝓝 0) := by
      simpa [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp h0
    simpa [mul_zero] using ENNReal.Tendsto.const_mul h1 (Or.inr ENNReal.ofReal_ne_top)
  have hμH0 : μH[(t : ℝ)] h.limitSet = 0 := by
    refine nonpos_iff_eq_zero.mp (hμH_le.trans (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_))
    rw [zero_add]
    refine Filter.liminf_le_of_frequently_le' ?_
    have hev_lt := htend_rhs.eventually (gt_mem_nhds (ENNReal.coe_pos.mpr hε))
    exact (hfreq_part.and_eventually hev_lt).mono fun n ⟨hn_p, hn_lt⟩ ↦
      (hsum_le n).trans ((mul_le_mul_of_nonneg_left hn_p zero_le).trans hn_lt.le)
  exact dimH_le_of_hausdorffMeasure_ne_top (by simp [hμH0])

/-- **Unconditional Upper Bound**: for every NCIFS on a nontrivial space,
`dimH h.limitSet ≤ ncifsBowenDim φ X`. -/
theorem IsNonAutonomousCIFS.dimH_limitSet_le_ncifsBowenDim [Nontrivial E]
    (h : IsNonAutonomousCIFS φ X V) : dimH h.limitSet ≤ ncifsBowenDim φ X := by
  rw [h.ncifsBowenDim_eq_sInf_lt_zero]
  exact le_iInf₂ fun _ ht ↦ dimH_limitSet_le_of_ncifsLowerPressure_neg h ht

/-- If `0 ≤ s` and `0 ≤ ncifsLowerPressure φ X s`, then `ENNReal.ofReal s ≤ ncifsBowenDim φ X`.
-/
theorem IsNonAutonomousCIFS.ofReal_le_ncifsBowenDim_of_nonneg_ncifsLowerPressure [Nontrivial E]
    (h : IsNonAutonomousCIFS φ X V) {s : ℝ} (hs : 0 ≤ s)
    (hP : 0 ≤ ncifsLowerPressure φ X s) : ENNReal.ofReal s ≤ ncifsBowenDim φ X := by
  rw [h.ncifsBowenDim_eq_sInf_lt_zero, ← Real.coe_toNNReal s hs, ENNReal.ofReal_coe_nnreal]
  refine le_iInf₂ fun t ht ↦ ?_
  rw [ENNReal.coe_le_coe]
  by_contra hlt; push Not at hlt
  have hle : (t : ℝ) ≤ s := by
    simpa [Real.coe_toNNReal s hs] using (NNReal.coe_lt_coe.mpr hlt).le
  exact (ht.trans_le (hP.trans (h.ncifsLowerPressure_antitone hle))).false

/-! ### Section 3: Lower Bound under Subexponential Alphabet Growth -/

private lemma exists_card_segWord_le_exp {I : ℕ → Type u}
    (hsub : IsSubexponentiallyBounded I) {L₀ : ℕ} (hL₀ : 0 < L₀) {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ k : ℕ, (Nat.card (SegWord I (k * L₀) L₀) : ℝ) ≤
      M * Real.exp (η * ((k + 1) * L₀ : ℕ)) := by
  obtain ⟨hfin, htend⟩ := (isSubexponentiallyBounded_iff I).mp hsub
  have _ : ∀ n, Finite (I n) := hfin
  let η' : ℝ := η / (L₀ : ℝ)
  have hη' : 0 < η' := div_pos hη (Nat.cast_pos.mpr hL₀)
  obtain ⟨N₂, hN₂⟩ :=
    Filter.eventually_atTop.mp ((htend.eventually (gt_mem_nhds hη')).and (eventually_ge_atTop 1))
  have hN₂_ge1 : 1 ≤ N₂ := (hN₂ N₂ le_rfl).2
  have hN₂_pos : 0 < N₂ := hN₂_ge1
  let C_I : ℕ := (Finset.range N₂).sup' ⟨0, Finset.mem_range.mpr hN₂_pos⟩
    fun n ↦ max 1 (Nat.card (I n))
  have hC_I_ge1 : (1 : ℝ) ≤ C_I := by
    exact_mod_cast (le_max_left 1 (Nat.card (I 0))).trans
      (Finset.le_sup' (fun n ↦ max 1 (Nat.card (I n))) (Finset.mem_range.mpr hN₂_pos))
  have hI_bound : ∀ n : ℕ, (Nat.card (I n) : ℝ) ≤ (C_I : ℝ) * Real.exp (η' * n) := fun n ↦ by
    rcases lt_or_ge n N₂ with hn | hn
    · have hle : (Nat.card (I n) : ℝ) ≤ C_I := by
        exact_mod_cast (le_max_right 1 (Nat.card (I n))).trans
          (Finset.le_sup' (fun m ↦ max 1 (Nat.card (I m))) (Finset.mem_range.mpr hn))
      exact hle.trans (le_mul_of_one_le_right (zero_le_one.trans hC_I_ge1)
        (Real.one_le_exp (mul_nonneg hη'.le (Nat.cast_nonneg n))))
    · have hn_spec := hN₂ n hn
      have hn1 : 1 ≤ n := hN₂_ge1.trans hn
      have hcard_exp : (Nat.card (I n) : ℝ) ≤ Real.exp (η' * n) := by
        rcases eq_or_ne (Nat.card (I n)) 0 with h0 | hne
        · rw [h0, Nat.cast_zero]; exact (Real.exp_pos _).le
        · have hpos : (0 : ℝ) < Nat.card (I n) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
          have hlog : Real.log (Nat.card (I n) : ℝ) ≤ η' * n :=
            (div_lt_iff₀ (Nat.cast_pos.mpr hn1)).mp hn_spec.1 |>.le
          calc (Nat.card (I n) : ℝ) = Real.exp (Real.log (Nat.card (I n) : ℝ)) :=
                (Real.exp_log hpos).symm
            _ ≤ Real.exp (η' * n) := Real.exp_le_exp.mpr hlog
      exact hcard_exp.trans (le_mul_of_one_le_left (Real.exp_pos _).le hC_I_ge1)
  refine ⟨(C_I : ℝ) ^ L₀, one_le_pow₀ hC_I_ge1, fun k ↦ ?_⟩
  let _ : ∀ n, Fintype (I n) := fun n ↦ Fintype.ofFinite (I n)
  have hcard_prod : Nat.card (SegWord I (k * L₀) L₀) =
      ∏ j : Fin L₀, Nat.card (I (k * L₀ + j.val)) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr (SegWord.equivFun I (k * L₀) L₀),
      Fintype.card_pi]
    simp_rw [Nat.card_eq_fintype_card]
  rw [hcard_prod, Nat.cast_prod]
  have hterm : ∀ j : Fin L₀, (Nat.card (I (k * L₀ + j.val)) : ℝ) ≤
      (C_I : ℝ) * Real.exp (η' * ((k + 1) * L₀ : ℕ)) := fun j ↦ by
    refine (hI_bound (k * L₀ + j.val)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (zero_le_one.trans hC_I_ge1))
    refine mul_le_mul_of_nonneg_left ?_ hη'.le
    exact_mod_cast show k * L₀ + j.val ≤ (k + 1) * L₀ by rw [Nat.succ_mul]; omega
  calc ∏ j : Fin L₀, (Nat.card (I (k * L₀ + j.val)) : ℝ)
      ≤ ∏ _j : Fin L₀, ((C_I : ℝ) * Real.exp (η' * ((k + 1) * L₀ : ℕ))) :=
          Finset.prod_le_prod₀ (fun j _ ↦ Nat.cast_nonneg _) fun j _ ↦ hterm j
    _ = (C_I : ℝ) ^ L₀ * (Real.exp (η' * ((k + 1) * L₀ : ℕ))) ^ L₀ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
    _ = (C_I : ℝ) ^ L₀ * Real.exp (η * ((k + 1) * L₀ : ℕ)) := by
          rw [← Real.exp_natCast_mul]
          congr 2; dsimp [η']; field_simp [(Nat.cast_pos.mpr hL₀).ne']

private lemma ofReal_le_dimH_limitSet_of_lt_ncifsLowerPressure_pos [Nontrivial E]
    (h : IsNonAutonomousCIFS φ X V) (hsub : IsSubexponentiallyBounded I)
    {t₀ t' : ℝ} (ht₀ : 0 < t₀) (ht' : t₀ < t') (hP : 0 < ncifsLowerPressure φ X t') :
    ENNReal.ofReal t₀ ≤ dimH h.limitSet := by
  classical
  have ht'_pos : 0 < t' := ht₀.trans ht'
  have hPV : 0 < ncifsLowerPressure φ V t' := h.ncifsLowerPressure_X_eq_V t' ▸ hP
  obtain ⟨δ, hδ_pos, hP_gt⟩ :
      ∃ δ : ℝ, 0 < δ ∧ ((2 * δ : ℝ) : EReal) < ncifsLowerPressure φ V t' := by
    rcases eq_or_ne (ncifsLowerPressure φ V t') ⊤ with htop | hntop
    · exact ⟨1, one_pos, htop ▸ EReal.coe_lt_top _⟩
    · have hnbot : ncifsLowerPressure φ V t' ≠ ⊥ := (EReal.bot_lt_coe 0 |>.trans hPV).ne'
      lift ncifsLowerPressure φ V t' to ℝ using ⟨hntop, hnbot⟩ with p
      rw [← EReal.coe_zero, EReal.coe_lt_coe_iff] at hPV
      exact ⟨p / 3, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  have hev_N₁ : ∃ N₁ : ℕ, 1 ≤ N₁ ∧ ∀ n : ℕ, N₁ ≤ n →
      Real.exp (2 * (n : ℝ) * δ) ≤ (ncifsPartition φ V 0 n t').toReal := by
    rw [ncifsLowerPressure_def] at hP_gt
    have hev := (Filter.eventually_lt_of_lt_liminf hP_gt).and (eventually_ge_atTop 1)
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hev
    have hN₁_ge : 1 ≤ N₁ := (hN₁ N₁ le_rfl).2
    refine ⟨N₁, hN₁_ge, fun n hn ↦ ?_⟩
    obtain ⟨hlt, hn1⟩ := hN₁ n hn
    simp only [(h.ncifsPartition_lt_top V 0 n t').ne, (h.ncifsPartition_pos 0 n t').ne',
      ↓reduceIte, EReal.coe_lt_coe_iff] at hlt
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hlog : 2 * (n : ℝ) * δ ≤ Real.log (ncifsPartition φ V 0 n t').toReal := by
      rw [lt_div_iff₀ hn_pos] at hlt; linarith
    have hexp := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log (ENNReal.toReal_pos (h.ncifsPartition_pos 0 n t').ne'
      (h.ncifsPartition_lt_top V 0 n t').ne)] at hexp
  obtain ⟨N₁, hN₁_pos, hZ_exp⟩ := hev_N₁
  obtain ⟨C, hC1, hbdp⟩ := h.bdp
  have hCpos : 0 < C := zero_lt_one.trans_le hC1
  let L₀ : ℕ := Nat.ceil (t' * Real.log C / δ) + 1
  have hL₀_pos : 0 < L₀ := Nat.succ_pos _
  have hL₀_ge : t' * Real.log C ≤ (L₀ : ℝ) * δ := by
    have h1 := (Nat.le_ceil (t' * Real.log C / δ)).trans (Nat.cast_le.mpr (Nat.le_succ _))
    rw [div_le_iff₀ hδ_pos] at h1; exact h1
  let Z_blk : ℕ → ℝ := fun k ↦ (ncifsPartition φ V (k * L₀) L₀ t').toReal
  have hZ_blk_pos : ∀ k : ℕ, 0 < Z_blk k := fun k ↦
    ENNReal.toReal_pos (h.ncifsPartition_pos (k * L₀) L₀ t').ne'
      (h.ncifsPartition_lt_top V (k * L₀) L₀ t').ne
  let Z_prod : ℕ → ℝ := fun K ↦ ∏ k ∈ Finset.range K, Z_blk k
  have hZ_prod_pos : ∀ K : ℕ, 0 < Z_prod K := fun K ↦
    Finset.prod_pos fun k _ ↦ hZ_blk_pos k
  let fC₀ : ℕ → ℝ := fun K ↦ max 1 (C ^ ((K : ℝ) * t') / Z_prod K)
  let C₀ : ℝ := (Finset.range (N₁ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N₁)⟩ fC₀
  have hC₀_ge1 : 1 ≤ C₀ :=
    (le_max_left 1 _).trans
      (Finset.le_sup' fC₀ (Finset.mem_range.mpr (Nat.succ_pos N₁)))
  have hC₀_bound : ∀ K : ℕ, C ^ ((K : ℝ) * t') / Z_prod K ≤ C₀ := fun K ↦ by
    rcases lt_or_ge K (N₁ + 1) with hlt | hge
    · exact (le_max_right 1 _).trans (Finset.le_sup' fC₀ (Finset.mem_range.mpr hlt))
    · have hKL : N₁ ≤ K * L₀ := (Nat.le_succ N₁).trans
        (hge.trans (Nat.le_mul_of_pos_right K hL₀_pos))
      have hsubm : (ncifsPartition φ V 0 (K * L₀) t').toReal ≤ Z_prod K := by
        have hlt_top : (∏ k ∈ Finset.range K, ncifsPartition φ V (k * L₀) L₀ t') ≠ ⊤ :=
          ENNReal.prod_ne_top fun k _ ↦ (h.ncifsPartition_lt_top V (k * L₀) L₀ t').ne
        have hm := ENNReal.toReal_mono hlt_top
          (by simpa using h.ncifsPartition_le_prod 0 K L₀ ht'_pos.le)
        rwa [ENNReal.toReal_prod] at hm
      have hC_exp : C ^ ((K : ℝ) * t') ≤ Real.exp (((K * L₀ : ℕ) : ℝ) * δ) := by
        rw [Real.rpow_def_of_pos hCpos, Nat.cast_mul]
        exact Real.exp_le_exp.mpr (by
          calc Real.log C * ((K : ℝ) * t') = (K : ℝ) * (t' * Real.log C) := by ring
            _ ≤ (K : ℝ) * ((L₀ : ℝ) * δ) :=
                mul_le_mul_of_nonneg_left hL₀_ge (Nat.cast_nonneg K)
            _ = (K : ℝ) * (L₀ : ℝ) * δ := by ring)
      have hdiv1 : C ^ ((K : ℝ) * t') / Z_prod K ≤ 1 := by
        rw [div_le_one (hZ_prod_pos K)]
        refine hC_exp.trans ((Real.exp_le_exp.mpr (by
          have : (0 : ℝ) ≤ ((K * L₀ : ℕ) : ℝ) * δ := by positivity
          linarith)).trans (hZ_exp (K * L₀) hKL |>.trans hsubm))
      exact hdiv1.trans hC₀_ge1
  let A : ℕ → Type u := fun k ↦ SegWord I (k * L₀) L₀
  have _ : ∀ n, Finite (I n) := h.finite_index
  have _ : ∀ n, Nonempty (I n) := h.nonempty_index
  let _ : ∀ n, Fintype (I n) := fun n ↦ Fintype.ofFinite (I n)
  let _ : ∀ k, Fintype (A k) := fun _ ↦ inferInstance
  let _ : ∀ k, TopologicalSpace (A k) := fun _ ↦ ⊥
  let _ : ∀ k, DiscreteTopology (A k) := fun _ ↦ ⟨rfl⟩
  let _ : ∀ k, MeasurableSpace (A k) := fun _ ↦ ⊤
  let _ : ∀ k, DiscreteMeasurableSpace (A k) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  let _ : ∀ n, TopologicalSpace (I n) := fun _ ↦ ⊥
  let _ : ∀ n, DiscreteTopology (I n) := fun _ ↦ ⟨rfl⟩
  let castA : ∀ {k : ℕ}, A (0 + k) → A k := fun {k} a ↦ cast (congrArg A (Nat.zero_add k)) a
  have hcastA_norm : ∀ {k : ℕ} (a : A (0 + k)),
      ncifsDerivSupNorm φ V (castA (k := k) a) = ncifsDerivSupNorm φ V a := fun {k} a ↦
    heq_ncifsDerivSupNorm φ V (congrArg (· * L₀) (Nat.zero_add k)).symm (castA (k := k) a) a
      (cast_heq (congrArg A (Nat.zero_add k)) a)
  let p : ∀ k : ℕ, A k → ℝ := fun k a ↦ ncifsDerivSupNorm φ V a ^ t' / Z_blk k
  have hp0 : ∀ k (a : A k), 0 ≤ p k a := fun k a ↦
    div_nonneg (Real.rpow_nonneg (ncifsDerivSupNorm_nonneg φ V a) t') (hZ_blk_pos k).le
  have hp1 : ∀ k : ℕ, ∑ a : A k, p k a = 1 := fun k ↦ by
    dsimp [p, Z_blk]
    rw [← Finset.sum_div, ncifsPartition_def, tsum_fintype,
      ← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦
        Real.rpow_nonneg (ncifsDerivSupNorm_nonneg φ V a) t'),
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun a _ ↦
        Real.rpow_nonneg (ncifsDerivSupNorm_nonneg φ V a) t'),
      div_self (by
        have hpos := h.ncifsPartition_pos (k * L₀) L₀ t'
        rw [ncifsPartition_def, tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦
          Real.rpow_nonneg (ncifsDerivSupNorm_nonneg φ V a) t')] at hpos
        exact (ENNReal.ofReal_pos.mp hpos).ne')]
  let μ_k : ∀ k : ℕ, Measure (A k) := fun k ↦
    Measure.sum fun a : A k ↦ ENNReal.ofReal (p k a) • Measure.dirac a
  have hμ_prob : ∀ k : ℕ, IsProbabilityMeasure (μ_k k) := fun k ↦ ⟨by
    simp only [μ_k, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, smul_eq_mul, indicator_univ, Pi.one_apply,
      mul_one, ← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hp0 k a), hp1 k, ENNReal.ofReal_one]⟩
  have hμ_sing : ∀ k (a : A k), μ_k k {a} = ENNReal.ofReal (p k a) := fun k a ↦ by
    dsimp only [μ_k]
    rw [Measure.sum_apply _ (MeasurableSet.singleton a), tsum_fintype]
    simp only [smul_apply, Measure.dirac_apply' _ (MeasurableSet.singleton a), smul_eq_mul,
      indicator_singleton]
    rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [Ne.symm hba]) (by simp)]
    simp
  let ν : Measure (∀ k, A k) := Measure.infinitePi μ_k
  let wordCyl : ∀ {K : ℕ}, SegWord A 0 K → Set (∀ k, A k) := fun {K} b ↦
    Set.pi (Finset.range K : Set ℕ) (fun k ↦ if hk : k < K then {castA (b ⟨k, hk⟩)} else univ)
  have hν_cyl : ∀ {K : ℕ} (b : SegWord A 0 K),
      ν (wordCyl b) = ∏ k : Fin K, ENNReal.ofReal (p k.val (castA (b k))) := fun {K} b ↦ by
    rw [Measure.infinitePi_pi _ (fun _ _ ↦ by split_ifs <;> trivial),
      ← Fin.prod_univ_eq_prod_range
        (fun k ↦ μ_k k (if hk : k < K then {castA (b ⟨k, hk⟩)} else univ)) K]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp [k.isLt, hμ_sing]
  let φ_map : (∀ k, A k) → E := h.codingMap ∘ blockUnpack hL₀_pos
  have hφ_cont : Continuous φ_map := h.continuous_codingMap.comp (continuous_blockUnpack hL₀_pos)
  let μ_E : Measure E := ν.map φ_map
  have hμE_limitSet : μ_E h.limitSet ≠ 0 := fun h0 ↦ one_ne_zero <| by
    have h1 : μ_E (range φ_map) = 1 := by
      rw [Measure.map_apply hφ_cont.measurable (isCompact_range hφ_cont).isClosed.measurableSet,
        preimage_range, measure_univ]
    refine h1 ▸ measure_mono_null ?_ h0
    rintro _ ⟨ω, rfl⟩
    rw [IsNonAutonomousCIFS.limitSet_def]
    exact ⟨blockUnpack hL₀_pos ω, rfl⟩
  obtain ⟨D₁, hD₁, hdiam_X⟩ := h.exists_diam_image_X_bounds
  have hD₁p : 0 < D₁ := zero_lt_one.trans_le hD₁
  have hcyl_bound : ∀ {K : ℕ} (b : SegWord A 0 K),
      ν (wordCyl b) ≤
        ENNReal.ofReal (C₀ * D₁ ^ t' * diam (segWordMap φ (flatBlock L₀ b) '' X) ^ t') := by
    intro K b
    rw [hν_cyl b, ← ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ hp0 k.val (castA (b k)))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hprod_p : (∏ k : Fin K, p k.val (castA (b k))) =
        (∏ k : Fin K, ncifsDerivSupNorm φ V (b k) ^ t') / Z_prod K := by
      dsimp [p, Z_prod]
      simp_rw [hcastA_norm]
      rw [Finset.prod_div_distrib, Fin.prod_univ_eq_prod_range (fun k ↦ Z_blk k) K]
    have hnorm_prod_aux : ∀ {n : ℕ} (g : Fin n → ℝ), (∀ k, 0 ≤ g k) →
        ∏ k : Fin n, g k ^ t' = (∏ k : Fin n, g k) ^ t' := by
      intro n g hg; induction n with
      | zero => simp
      | succ n ih =>
        rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc,
          ih (fun i ↦ g i.castSucc) (fun i ↦ hg i.castSucc),
          Real.mul_rpow (Finset.prod_nonneg fun i _ ↦ hg i.castSucc) (hg (Fin.last n))]
    have hnorm_prod : ∏ k : Fin K, ncifsDerivSupNorm φ V (b k) ^ t' =
        (∏ k : Fin K, ncifsDerivSupNorm φ V (b k)) ^ t' :=
      hnorm_prod_aux _ fun _ ↦ ncifsDerivSupNorm_nonneg _ _ _
    have hpow_flat := Real.rpow_le_rpow
      (mul_nonneg (pow_nonneg (inv_nonneg.mpr hCpos.le) K)
        (Finset.prod_nonneg fun _ _ ↦ ncifsDerivSupNorm_nonneg _ _ _))
      (ncifsDerivSupNorm_flatBlock_ge h hC1 hbdp L₀ b) ht'_pos.le
    rw [Real.mul_rpow (pow_nonneg (inv_nonneg.mpr hCpos.le) K)
        (Finset.prod_nonneg fun _ _ ↦ ncifsDerivSupNorm_nonneg _ _ _),
      ← Real.rpow_natCast (C⁻¹), ← Real.rpow_mul (inv_nonneg.mpr hCpos.le),
      Real.inv_rpow hCpos.le, ← Real.rpow_neg hCpos.le] at hpow_flat
    have hprod_le_flat : ∏ k : Fin K, ncifsDerivSupNorm φ V (b k) ^ t' ≤
        C ^ ((K : ℝ) * t') * ncifsDerivSupNorm φ V (flatBlock L₀ b) ^ t' := by
      rw [hnorm_prod]
      have hmul := mul_le_mul_of_nonneg_left hpow_flat
        (Real.rpow_pos_of_pos hCpos ((K : ℝ) * t')).le
      have hsimp : C ^ ((K : ℝ) * t') * ((C ^ (-((K : ℝ) * t'))) *
          (∏ k : Fin K, ncifsDerivSupNorm φ V (b k)) ^ t') =
          (∏ k : Fin K, ncifsDerivSupNorm φ V (b k)) ^ t' := by
        rw [← mul_assoc, ← Real.rpow_add hCpos, add_neg_cancel, Real.rpow_zero, one_mul]
      simpa [hsimp, mul_comm (C ^ ((K : ℝ) * t'))] using hmul
    have hdiam_pow_b : ncifsDerivSupNorm φ V (flatBlock L₀ b) ^ t' ≤
        D₁ ^ t' * diam (segWordMap φ (flatBlock L₀ b) '' X) ^ t' := by
      have hle : ncifsDerivSupNorm φ V (flatBlock L₀ b) ≤
          D₁ * diam (segWordMap φ (flatBlock L₀ b) '' X) := by
        calc ncifsDerivSupNorm φ V (flatBlock L₀ b)
            = D₁ * (D₁⁻¹ * ncifsDerivSupNorm φ V (flatBlock L₀ b)) := by field_simp [hD₁p.ne']
          _ ≤ D₁ * diam (segWordMap φ (flatBlock L₀ b) '' X) :=
              mul_le_mul_of_nonneg_left (hdiam_X 0 (K * L₀) (flatBlock L₀ b)).1 hD₁p.le
      exact (Real.rpow_le_rpow (ncifsDerivSupNorm_nonneg _ _ _) hle ht'_pos.le).trans_eq
        (Real.mul_rpow hD₁p.le diam_nonneg)
    calc (∏ k : Fin K, p k.val (castA (b k)))
        = (∏ k : Fin K, ncifsDerivSupNorm φ V (b k) ^ t') / Z_prod K := hprod_p
      _ ≤ (C ^ ((K : ℝ) * t') * ncifsDerivSupNorm φ V (flatBlock L₀ b) ^ t') / Z_prod K :=
          div_le_div_of_nonneg_right hprod_le_flat (hZ_prod_pos K).le
      _ = (C ^ ((K : ℝ) * t') / Z_prod K) * ncifsDerivSupNorm φ V (flatBlock L₀ b) ^ t' := by
          ring
      _ ≤ C₀ * (D₁ ^ t' * diam (segWordMap φ (flatBlock L₀ b) '' X) ^ t') :=
          mul_le_mul (hC₀_bound K) hdiam_pow_b
            (Real.rpow_nonneg (ncifsDerivSupNorm_nonneg _ _ _) t') (zero_le_one.trans hC₀_ge1)
      _ = C₀ * D₁ ^ t' * diam (segWordMap φ (flatBlock L₀ b) '' X) ^ t' := by ring
  obtain ⟨M_ov, _, hoverlap⟩ := h.exists_bounded_overlap
  obtain ⟨C_d₀, _, γ, hγ, L_contr, hdiam_pow⟩ := h.exists_diam_wordMap_le_pow
  let C_d : ℝ := max 1 C_d₀
  have hCd_ge1 : 1 ≤ C_d := le_max_left _ _
  have hdiam_pow' : ∀ (m len : ℕ), L_contr ≤ len → ∀ (w : SegWord I m len),
      diam (segWordMap φ w '' X) ≤ C_d * γ ^ len := fun m len hlen w ↦
    (hdiam_pow m len hlen w).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hγ.1.le _))
  let L_γ : ℝ := -Real.log γ
  have hL_γ : 0 < L_γ := neg_pos.mpr (Real.log_neg hγ.1 hγ.2)
  let d : ℕ := Module.finrank ℝ E
  let ε : ℝ := min (L_γ / 4) ((t' - t₀) * L_γ / (4 * ((d : ℝ) + 1)))
  have hε_pos : 0 < ε := lt_min (by linarith) (div_pos (mul_pos (sub_pos.mpr ht') hL_γ)
    (by positivity))
  have hε_gap : L_γ / 2 ≤ L_γ - 2 * ε := by
    have : ε ≤ L_γ / 4 := min_le_left _ _; linarith
  have hgap_pos : 0 < L_γ - 2 * ε := by linarith
  let α : ℝ := 2 * ε / (L_γ - 2 * ε)
  have hα_pos : 0 < α := div_pos (by positivity) hgap_pos
  have hdα_le : (d : ℝ) * α ≤ t' - t₀ := by
    have hε2 : ε ≤ (t' - t₀) * L_γ / (4 * ((d : ℝ) + 1)) := min_le_right _ _
    have hα_le : α ≤ 4 * ε / L_γ := by
      dsimp [α]; rw [div_le_div_iff₀ hgap_pos hL_γ]; nlinarith
    have h4ε : 4 * ε / L_γ ≤ (t' - t₀) / ((d : ℝ) + 1) := by
      rw [div_le_iff₀ hL_γ]
      calc 4 * ε ≤ 4 * ((t' - t₀) * L_γ / (4 * ((d : ℝ) + 1))) := by linarith [hε2]
        _ = (t' - t₀) / ((d : ℝ) + 1) * L_γ := by field_simp [show ((d : ℝ) + 1) ≠ 0 by positivity]
    have h1 : (d : ℝ) * α ≤ (d : ℝ) * ((t' - t₀) / ((d : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (hα_le.trans h4ε) (Nat.cast_nonneg d)
    have h3 : (d : ℝ) * ((t' - t₀) / ((d : ℝ) + 1)) ≤ t' - t₀ := by
      calc (d : ℝ) * ((t' - t₀) / ((d : ℝ) + 1))
          = (t' - t₀) * ((d : ℝ) / ((d : ℝ) + 1)) := by ring
        _ ≤ (t' - t₀) * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by linarith))
              (sub_pos.mpr ht').le
        _ = t' - t₀ := mul_one _
    exact h1.trans h3
  obtain ⟨M_sub, _, hsub_card⟩ :=
    exists_card_segWord_le_exp hsub hL₀_pos (show 0 < t' * ε by positivity)
  let c₃ : ℝ := min (Real.exp (-2 * ε * (L_contr : ℝ))) (C_d ^ (-α))
  have hc₃_pos : 0 < c₃ :=
    lt_min (Real.exp_pos _) (Real.rpow_pos_of_pos (zero_lt_one.trans_le hCd_ge1) _)
  let r_geom : ℝ := Real.exp (-(t' * ε * (L₀ : ℝ)))
  have hr_geom0 : 0 ≤ r_geom := (Real.exp_pos _).le
  have hr_geom1 : r_geom < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  let C₁ : ℝ := (M_ov : ℝ) * (1 + 4 / c₃) ^ d * C₀ * (D₁ / 2) ^ t'
  let C₂ : ℝ := (M_ov : ℝ) * M_sub * C₀ * D₁ ^ t' * (1 - r_geom)⁻¹
  let C_final : ℝ := C₁ + C₂ + 1
  refine ofReal_le_dimH_of_eventually_measure_ball_le_mul hμE_limitSet fun z _ ↦
    ⟨C_final, by positivity, ?_⟩
  have hr_top : min 1 (diam X) > 0 := lt_min one_pos h.diam_X_pos
  filter_upwards [Ioo_mem_nhdsGT hr_top] with r ⟨hr0, hr_lt⟩
  have hr_le1 : r ≤ 1 := hr_lt.le.trans (min_le_left _ _)
  have hr_diamX : r < diam X := hr_lt.trans_le (min_le_right _ _)
  let S_stop : Set (Σ K : ℕ, SegWord A 0 K) :=
    {b | 1 ≤ b.1 ∧ (ball z r ∩ (segWordMap φ (flatBlock L₀ b.2) '' X)).Nonempty ∧
      diam (segWordMap φ (flatBlock L₀ b.2) '' X) < r / 2 ∧
      ∀ K', 1 ≤ K' → K' < b.1 → ∀ u : SegWord A 0 K',
        u.IsPrefix b.2 → r / 2 ≤ diam (segWordMap φ (flatBlock L₀ u) '' X)}
  let S₁ : Set (Σ K : ℕ, SegWord A 0 K) :=
    {b ∈ S_stop | r * Real.exp (-2 * ε * ((b.1 * L₀ : ℕ) : ℝ)) ≤
      diam (segWordMap φ (flatBlock L₀ b.2) '' X)}
  let S₂ : ∀ K : ℕ, Set (SegWord A 0 K) := fun K ↦
    {b : SegWord A 0 K | (⟨K, b⟩ : Σ K', SegWord A 0 K') ∈ S_stop ∧
      diam (segWordMap φ (flatBlock L₀ b) '' X) <
        r * Real.exp (-2 * ε * ((K * L₀ : ℕ) : ℝ))}
  have hcov : φ_map ⁻¹' ball z r ⊆
      (⋃ b ∈ S₁, wordCyl b.2) ∪ ⋃ K : ℕ, ⋃ b ∈ S₂ K, wordCyl b := by
    intro ω hω
    have hex_K : ∃ K : ℕ, 1 ≤ K ∧
        diam (segWordMap φ (flatBlock L₀ (segRestrict ω 0 K)) '' X) < r / 2 := by
      have hp : Tendsto (fun m : ℕ ↦ C_d * γ ^ ((m + 1) * L₀)) atTop (𝓝 0) := by
        simpa [mul_zero] using (tendsto_const_nhds (x := C_d)).mul
          ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ.1.le hγ.2).comp
            (tendsto_atTop_atTop_of_monotone
              (fun _ _ hij ↦ Nat.mul_le_mul_right L₀ (Nat.succ_le_succ hij))
              fun m ↦ ⟨m, (Nat.le_succ m).trans (Nat.le_mul_of_pos_right (m + 1) hL₀_pos)⟩))
      obtain ⟨m, hm1, hm_lt⟩ := ((eventually_ge_atTop L_contr).and
        (hp.eventually (gt_mem_nhds (half_pos hr0)))).exists
      refine ⟨m + 1, Nat.succ_pos m, (hdiam_pow' 0 ((m + 1) * L₀)
        (hm1.trans ((Nat.le_succ m).trans (Nat.le_mul_of_pos_right (m + 1) hL₀_pos)))
        _).trans_lt hm_lt⟩
    let K := Nat.find hex_K
    have hK_spec := Nat.find_spec hex_K
    let b : SegWord A 0 K := segRestrict ω 0 K
    have hb_ne : (ball z r ∩ (segWordMap φ (flatBlock L₀ b) '' X)).Nonempty :=
      ⟨φ_map ω, hω, by
        change h.codingMap (blockUnpack hL₀_pos ω) ∈
          segWordMap φ (flatBlock L₀ (segRestrict ω 0 K)) '' X
        rw [flatBlock_segRestrict hL₀_pos ω K]
        exact h.codingMap_mem_segWordMap_image (blockUnpack hL₀_pos ω) (K * L₀)⟩
    have hb_min : ∀ K', 1 ≤ K' → K' < K → ∀ u : SegWord A 0 K',
        u.IsPrefix b → r / 2 ≤ diam (segWordMap φ (flatBlock L₀ u) '' X) := by
      intro K' hK'1 hK'_lt u hu
      have hu_eq : u = segRestrict ω 0 K' := by
        refine SegWord.ext fun k ↦ ?_
        simpa [b, segRestrict_apply] using (SegWord.isPrefix_iff.mp hu).2 k
      rw [hu_eq]
      exact not_lt.mp fun hlt ↦ Nat.find_min hex_K hK'_lt ⟨hK'1, hlt⟩
    have hb_stop : (⟨K, b⟩ : Σ K', SegWord A 0 K') ∈ S_stop :=
      ⟨hK_spec.1, hb_ne, hK_spec.2, hb_min⟩
    have hω_cyl : ω ∈ wordCyl b := by
      simp only [wordCyl, Set.mem_pi, Finset.coe_range, mem_Iio]
      intro k hk
      simp only [hk, ↓reduceDIte, mem_singleton_iff, castA, b, segRestrict_apply]
      exact eq_of_heq ((cast_heq _ _).trans (congr_arg_heq ω (Nat.zero_add k))).symm
    rcases le_or_gt (r * Real.exp (-2 * ε * ((K * L₀ : ℕ) : ℝ)))
        (diam (segWordMap φ (flatBlock L₀ b) '' X)) with hlarge | hsmall
    · exact Or.inl (mem_biUnion ⟨hb_stop, hlarge⟩ hω_cyl)
    · exact Or.inr (mem_iUnion.mpr ⟨K, mem_biUnion ⟨hb_stop, hsmall⟩ hω_cyl⟩)
  have hS₁_pair : S₁.Pairwise fun b₁ b₂ ↦
      (flatBlock L₀ b₁.2).NotPrefixComparable (flatBlock L₀ b₂.2) := by
    have step : ∀ {u v : Σ K : ℕ, SegWord A 0 K}, u ∈ S₁ → v ∈ S₁ → u ≠ v →
        ¬ (flatBlock L₀ u.2).IsPrefix (flatBlock L₀ v.2) := by
      intro ⟨K₁, b₁⟩ ⟨K₂, b₂⟩ hu hv hne hpref
      have hbu := SegWord.isPrefix_iff.mp (flatBlock_isPrefix_imp hL₀_pos hpref)
      rcases eq_or_lt_of_le hbu.1 with hK | hlt
      · subst hK
        have heq : b₁ = b₂ := SegWord.ext fun k ↦ by simpa using hbu.2 k
        exact hne (by subst heq; rfl)
      · linarith [hu.1.2.2.1, hv.1.2.2.2 K₁ hu.1.1 hlt b₁ (SegWord.isPrefix_iff.mpr hbu)]
    intro u hu v hv huv
    rw [SegWord.notPrefixComparable_def]
    exact ⟨step hu hv huv, step hv hu huv.symm⟩
  have hS₁_exp : ∀ {K : ℕ} {b : SegWord A 0 K}, (⟨K, b⟩ : Σ K', SegWord A 0 K') ∈ S₁ →
      L_contr ≤ K * L₀ → Real.exp ((L_γ - 2 * ε) * ((K * L₀ : ℕ) : ℝ)) ≤ C_d / r := by
    intro K b hb hge
    have hd := hb.2.trans (hdiam_pow' 0 (K * L₀) hge (flatBlock L₀ b))
    have hpow_exp : γ ^ (K * L₀) = Real.exp (-L_γ * ((K * L₀ : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast γ (K * L₀), Real.rpow_def_of_pos hγ.1]
      congr 1; dsimp [L_γ]; ring
    rw [hpow_exp] at hd
    have h1 : r * Real.exp ((L_γ - 2 * ε) * ((K * L₀ : ℕ) : ℝ)) *
          Real.exp (-L_γ * ((K * L₀ : ℕ) : ℝ)) ≤
        C_d * Real.exp (-L_γ * ((K * L₀ : ℕ) : ℝ)) := by
      calc r * Real.exp ((L_γ - 2 * ε) * ((K * L₀ : ℕ) : ℝ)) *
              Real.exp (-L_γ * ((K * L₀ : ℕ) : ℝ))
          = r * (Real.exp ((L_γ - 2 * ε) * ((K * L₀ : ℕ) : ℝ)) *
              Real.exp (-L_γ * ((K * L₀ : ℕ) : ℝ))) := by ring
        _ = r * Real.exp (-2 * ε * ((K * L₀ : ℕ) : ℝ)) := by
              rw [← Real.exp_add]; congr 2; ring
        _ ≤ C_d * Real.exp (-L_γ * ((K * L₀ : ℕ) : ℝ)) := hd
    exact (le_div_iff₀' hr0).mpr (le_of_mul_le_mul_right h1 (Real.exp_pos _))
  have hS₁_fin : S₁.Finite := by
    let K_max : ℕ := max L_contr (Nat.ceil (Real.log (C_d / r) / ((L_γ - 2 * ε) * (L₀ : ℝ))))
    have hsub_fin : S₁ ⊆
        (((Finset.range (K_max + 1)).sigma fun K ↦
          (Finset.univ : Finset (SegWord A 0 K)) : Finset (Σ K : ℕ, SegWord A 0 K)) :
          Set (Σ K : ℕ, SegWord A 0 K)) := by
      rintro ⟨K, b⟩ hb
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_univ, and_true]
      refine Nat.lt_succ_of_le ?_
      rcases lt_or_ge (K * L₀) L_contr with hlt | hge
      · exact (Nat.le_mul_of_pos_right K hL₀_pos).trans (hlt.le.trans (le_max_left _ _))
      · have hlog : (L_γ - 2 * ε) * ((K * L₀ : ℕ) : ℝ) ≤ Real.log (C_d / r) := by
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) (hS₁_exp hb hge)
        have hKL_le : (K : ℝ) ≤ Real.log (C_d / r) / ((L_γ - 2 * ε) * (L₀ : ℝ)) := by
          have hden : 0 < (L_γ - 2 * ε) * (L₀ : ℝ) :=
            mul_pos hgap_pos (Nat.cast_pos.mpr hL₀_pos)
          rw [le_div_iff₀ hden]
          calc (K : ℝ) * ((L_γ - 2 * ε) * (L₀ : ℝ))
              = (L_γ - 2 * ε) * ((K * L₀ : ℕ) : ℝ) := by push_cast; ring
            _ ≤ Real.log (C_d / r) := hlog
        exact ((Nat.cast_le (α := ℝ)).mp (hKL_le.trans (Nat.le_ceil _))).trans (le_max_right _ _)
    exact (Finset.finite_toSet _).subset hsub_fin
  have hS₁_diam : ∀ b ∈ S₁, c₃ * r ^ (1 + α) ≤ diam (segWordMap φ (flatBlock L₀ b.2) '' X) := by
    rintro ⟨K, b⟩ hb
    rcases lt_or_ge (K * L₀) L_contr with hlt | hge
    · have hexp_ge : c₃ ≤ Real.exp (-2 * ε * ((K * L₀ : ℕ) : ℝ)) :=
        (min_le_left _ _).trans (Real.exp_le_exp.mpr (by
          have hle : ((K * L₀ : ℕ) : ℝ) ≤ (L_contr : ℝ) := Nat.cast_le.mpr hlt.le
          nlinarith [hε_pos]))
      have hr_pow : r ^ (1 + α) ≤ r := by
        rw [Real.rpow_add hr0, Real.rpow_one]
        exact mul_le_of_le_one_right hr0.le (Real.rpow_le_one hr0.le hr_le1 hα_pos.le)
      calc c₃ * r ^ (1 + α) ≤ c₃ * r := mul_le_mul_of_nonneg_left hr_pow hc₃_pos.le
        _ ≤ Real.exp (-2 * ε * ((K * L₀ : ℕ) : ℝ)) * r :=
            mul_le_mul_of_nonneg_right hexp_ge hr0.le
        _ = r * Real.exp (-2 * ε * ((K * L₀ : ℕ) : ℝ)) := by ring
        _ ≤ diam (segWordMap φ (flatBlock L₀ b) '' X) := hb.2
    · have hCd_r_pos : 0 < C_d / r := div_pos (zero_lt_one.trans_le hCd_ge1) hr0
      have hrpow := Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) (hS₁_exp hb hge)
        (neg_nonpos.mpr hα_pos.le)
      have hrhs_eq : (Real.exp ((L_γ - 2 * ε) * ((K * L₀ : ℕ) : ℝ))) ^ (-α) =
          Real.exp (-2 * ε * ((K * L₀ : ℕ) : ℝ)) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
        congr 1
        have hα_mul : α * (L_γ - 2 * ε) = 2 * ε := by
          dsimp [α]; field_simp [hgap_pos.ne']
        calc (L_γ - 2 * ε) * ((K * L₀ : ℕ) : ℝ) * (-α)
            = -(α * (L_γ - 2 * ε)) * ((K * L₀ : ℕ) : ℝ) := by ring
          _ = -2 * ε * ((K * L₀ : ℕ) : ℝ) := by rw [hα_mul]; ring
      have hlhs_eq : (C_d / r) ^ (-α) = C_d ^ (-α) * r ^ α := by
        rw [Real.rpow_neg hCd_r_pos.le, Real.div_rpow (zero_lt_one.trans_le hCd_ge1).le hr0.le,
          inv_div, Real.rpow_neg (zero_lt_one.trans_le hCd_ge1).le, div_eq_inv_mul]
      rw [hrhs_eq, hlhs_eq] at hrpow
      calc c₃ * r ^ (1 + α) = c₃ * (r * r ^ α) := by rw [Real.rpow_add hr0, Real.rpow_one]
        _ ≤ C_d ^ (-α) * (r * r ^ α) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = r * (C_d ^ (-α) * r ^ α) := by ring
        _ ≤ r * Real.exp (-2 * ε * ((K * L₀ : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hrpow hr0.le
        _ ≤ diam (segWordMap φ (flatBlock L₀ b) '' X) := hb.2
  have hS₁_meas : ν (⋃ b ∈ hS₁_fin.toFinset, wordCyl b.2) ≤ ENNReal.ofReal (C₁ * r ^ t₀) := by
    let r_S₁ : ℝ := c₃ * r ^ (1 + α)
    have hrS₁_pos : 0 < r_S₁ := mul_pos hc₃_pos (Real.rpow_pos_of_pos hr0 _)
    let r_nn : ℝ≥0 := Real.toNNReal r
    let ε_nn : ℝ≥0 := Real.toNNReal (r_S₁ / 2)
    obtain ⟨C_cov, _, hC_cov, hC_card⟩ := TauCeti.exists_finset_isCover_of_subset_closedBall
      (Real.toNNReal_pos.mpr (half_pos hrS₁_pos)).ne'
      (Subset.rfl : closedBall z r_nn ⊆ closedBall z r_nn)
    let flatSigma : (Σ K : ℕ, SegWord A 0 K) → (Σ n : ℕ, SegWord I 0 n) :=
      fun b ↦ ⟨b.1 * L₀, flatBlock L₀ b.2⟩
    have hflat_inj : Function.Injective flatSigma := by
      rintro ⟨K₁, b₁⟩ ⟨K₂, b₂⟩ h_eq
      have hlen : K₁ * L₀ = K₂ * L₀ := congrArg Sigma.fst h_eq
      have hK : K₁ = K₂ := Nat.mul_right_cancel hL₀_pos hlen
      subst hK
      have hb_eq : flatBlock L₀ b₁ = flatBlock L₀ b₂ := by
        simpa [flatSigma] using h_eq
      rw [flatBlock_injective hL₀_pos hb_eq]
    have hF_sub : hS₁_fin.toFinset ⊆ C_cov.biUnion fun c ↦
        hS₁_fin.toFinset.filter fun b ↦
          (ball c r_S₁ ∩ (segWordMap φ (flatBlock L₀ b.2) '' X)).Nonempty := fun b hb ↦ by
      have hbS₁ := hS₁_fin.mem_toFinset.mp hb
      obtain ⟨y, hy_ball, hy_im⟩ := hbS₁.1.2.1
      obtain ⟨c, hcC, hyc⟩ := hC_cov (by
        rw [mem_closedBall, Real.coe_toNNReal r hr0.le]; exact (mem_ball.mp hy_ball).le)
      refine Finset.mem_biUnion.mpr ⟨c, hcC, Finset.mem_filter.mpr ⟨hb, y, ?_, hy_im⟩⟩
      rw [mem_ball]
      have hed := (ENNReal.toReal_le_toReal (edist_ne_top y c) ENNReal.coe_ne_top).mpr hyc
      rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg, ENNReal.coe_toReal,
        Real.coe_toNNReal _ (half_pos hrS₁_pos).le] at hed
      linarith
    have hFc_le : ∀ c ∈ C_cov, (hS₁_fin.toFinset.filter fun b ↦
        (ball c r_S₁ ∩ (segWordMap φ (flatBlock L₀ b.2) '' X)).Nonempty).card ≤ M_ov := by
      intro c _
      let Fc := hS₁_fin.toFinset.filter fun b ↦
        (ball c r_S₁ ∩ (segWordMap φ (flatBlock L₀ b.2) '' X)).Nonempty
      rw [← Finset.card_image_of_injective Fc hflat_inj]
      refine hoverlap c hrS₁_pos (Fc.image flatSigma) ?_ ?_
      · simp only [Finset.coe_image]
        rintro _ ⟨b₁, hb₁, rfl⟩ _ ⟨b₂, hb₂, rfl⟩ hne
        exact hS₁_pair (hS₁_fin.mem_toFinset.mp (Finset.mem_filter.mp hb₁).1)
          (hS₁_fin.mem_toFinset.mp (Finset.mem_filter.mp hb₂).1)
          fun h_eq ↦ hne (congrArg flatSigma h_eq)
      · simp only [Finset.mem_image]
        rintro _ ⟨b, hb, rfl⟩
        have hbF := Finset.mem_filter.mp hb
        exact ⟨hbF.2, (half_le_self hrS₁_pos.le).trans
          (hS₁_diam b (hS₁_fin.mem_toFinset.mp hbF.1))⟩
    have hC_card_le : (C_cov.card : ℝ) ≤ (1 + 4 / c₃) ^ d * r ^ (-(d : ℝ) * α) := by
      have hratio : 1 + 2 * (r_nn : ℝ) / (ε_nn : ℝ) ≤ (1 + 4 / c₃) * r ^ (-α) := by
        rw [Real.coe_toNNReal r hr0.le, Real.coe_toNNReal _ (half_pos hrS₁_pos).le]
        have h1_le : 1 ≤ r ^ (-α) := by
          rw [Real.rpow_neg hr0.le, one_le_inv_iff₀]
          exact ⟨Real.rpow_pos_of_pos hr0 _, Real.rpow_le_one hr0.le hr_le1 hα_pos.le⟩
        have hdiv_eq : 2 * r / (r_S₁ / 2) = (4 / c₃) * r ^ (-α) := by
          dsimp [r_S₁]
          rw [Real.rpow_add hr0, Real.rpow_one, Real.rpow_neg hr0.le]
          field_simp [hr0.ne', hc₃_pos.ne', (Real.rpow_pos_of_pos hr0 α).ne']
          ring
        rw [hdiv_eq]
        calc 1 + 4 / c₃ * r ^ (-α) ≤ r ^ (-α) + 4 / c₃ * r ^ (-α) := by linarith
          _ = (1 + 4 / c₃) * r ^ (-α) := by ring
      have hpow := pow_le_pow_left₀ (by positivity) hratio d
      rw [mul_pow, ← Real.rpow_natCast (r ^ (-α)) d, ← Real.rpow_mul hr0.le] at hpow
      refine hC_card.trans (hpow.trans_eq ?_)
      congr 2; dsimp [d]; ring
    have hS₁_card : (hS₁_fin.toFinset.card : ℝ) ≤
        (M_ov : ℝ) * (1 + 4 / c₃) ^ d * r ^ (-(d : ℝ) * α) := by
      have hle : hS₁_fin.toFinset.card ≤ C_cov.card * M_ov :=
        (Finset.card_le_card hF_sub).trans (Finset.card_biUnion_le.trans
          ((Finset.sum_le_card_nsmul C_cov _ M_ov hFc_le).trans_eq (smul_eq_mul _ _)))
      have hreal : (hS₁_fin.toFinset.card : ℝ) ≤ (C_cov.card : ℝ) * (M_ov : ℝ) := by
        exact_mod_cast hle
      calc (hS₁_fin.toFinset.card : ℝ) ≤ (C_cov.card : ℝ) * (M_ov : ℝ) := hreal
        _ ≤ ((1 + 4 / c₃) ^ d * r ^ (-(d : ℝ) * α)) * (M_ov : ℝ) :=
            mul_le_mul_of_nonneg_right hC_card_le (Nat.cast_nonneg _)
        _ = (M_ov : ℝ) * (1 + 4 / c₃) ^ d * r ^ (-(d : ℝ) * α) := by ring
    have hterm_S₁ : ∀ b ∈ hS₁_fin.toFinset,
        ν (wordCyl b.2) ≤ ENNReal.ofReal (C₀ * (D₁ / 2) ^ t' * r ^ t') := by
      intro b hb
      have hdiam_lt := (hS₁_fin.mem_toFinset.mp hb).1.2.2.1
      have hpow_le : diam (segWordMap φ (flatBlock L₀ b.2) '' X) ^ t' ≤ (r / 2) ^ t' :=
        Real.rpow_le_rpow diam_nonneg hdiam_lt.le ht'_pos.le
      refine (hcyl_bound b.2).trans (ENNReal.ofReal_le_ofReal ?_)
      calc C₀ * D₁ ^ t' * diam (segWordMap φ (flatBlock L₀ b.2) '' X) ^ t'
          ≤ C₀ * D₁ ^ t' * (r / 2) ^ t' :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = C₀ * (D₁ / 2) ^ t' * r ^ t' := by
              rw [Real.div_rpow hr0.le zero_le_two, Real.div_rpow hD₁p.le zero_le_two]; ring
    calc ν (⋃ b ∈ hS₁_fin.toFinset, wordCyl b.2)
        ≤ ∑ b ∈ hS₁_fin.toFinset, ν (wordCyl b.2) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _b ∈ hS₁_fin.toFinset, ENNReal.ofReal (C₀ * (D₁ / 2) ^ t' * r ^ t') :=
          Finset.sum_le_sum hterm_S₁
      _ = ENNReal.ofReal ((hS₁_fin.toFinset.card : ℝ) * (C₀ * (D₁ / 2) ^ t' * r ^ t')) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (C₁ * r ^ t₀) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hr_exp : r ^ (-(d : ℝ) * α) * r ^ t' ≤ r ^ t₀ := by
            rw [← Real.rpow_add hr0]
            exact Real.rpow_le_rpow_of_exponent_ge hr0 hr_le1 (by linarith [hdα_le])
          calc (hS₁_fin.toFinset.card : ℝ) * (C₀ * (D₁ / 2) ^ t' * r ^ t')
              ≤ ((M_ov : ℝ) * (1 + 4 / c₃) ^ d * r ^ (-(d : ℝ) * α)) *
                  (C₀ * (D₁ / 2) ^ t' * r ^ t') :=
                  mul_le_mul_of_nonneg_right hS₁_card (by positivity)
            _ = C₁ * (r ^ (-(d : ℝ) * α) * r ^ t') := by dsimp [C₁]; ring
            _ ≤ C₁ * r ^ t₀ := mul_le_mul_of_nonneg_left hr_exp (by positivity)
  have hS₂_meas : ∀ K : ℕ, ν (⋃ b ∈ (Set.toFinite (S₂ K)).toFinset, wordCyl b) ≤
      ENNReal.ofReal (C₁ * 0 + (M_ov : ℝ) * M_sub * C₀ * D₁ ^ t' * r ^ t₀ * r_geom ^ K) := by
    intro K
    rw [mul_zero, zero_add]
    cases K with
    | zero =>
      have hemp : (Set.toFinite (S₂ 0)).toFinset = ∅ := by
        ext b; simp only [Set.Finite.mem_toFinset, Finset.notMem_empty, iff_false]
        intro hb; exact Nat.not_succ_le_zero 0 hb.1.1
      rw [hemp]; simp
    | succ K' =>
      let finS₂ := (Set.toFinite (S₂ (K' + 1))).toFinset
      let P_K : Finset (SegWord A 0 K') := Finset.univ.filter fun u ↦
        (ball z r ∩ (segWordMap φ (flatBlock L₀ u) '' X)).Nonempty ∧
          r / 2 ≤ diam (segWordMap φ (flatBlock L₀ u) '' X)
      have hP_card : P_K.card ≤ M_ov := by
        let embed : SegWord A 0 K' → Σ n : ℕ, SegWord I 0 n :=
          fun u ↦ ⟨K' * L₀, flatBlock L₀ u⟩
        have hemb_inj : Function.Injective embed := by
          intro u₁ u₂ h_eq
          exact flatBlock_injective hL₀_pos (by simpa [embed] using h_eq)
        rw [← Finset.card_image_of_injective P_K hemb_inj]
        refine hoverlap z hr0 (P_K.image embed) ?_ ?_
        · simp only [Finset.coe_image]
          rintro _ ⟨u₁, _, rfl⟩ _ ⟨u₂, _, rfl⟩ hne
          exact SegWord.notPrefixComparable_of_ne fun h_eq ↦ hne (congrArg (Sigma.mk _) h_eq)
        · simp only [Finset.mem_image]
          rintro _ ⟨u, hu, rfl⟩
          exact (Finset.mem_filter.mp hu).2
      have hS₂_sub : finS₂.image (segWordSuccEquiv A 0 K') ⊆
          P_K ×ˢ (Finset.univ : Finset (A (0 + K'))) := by
        rintro ⟨u, a⟩ hua
        simp only [Finset.mem_image] at hua
        obtain ⟨b, hb, h_eq⟩ := hua
        rw [segWordSuccEquiv_apply, Prod.mk.injEq] at h_eq
        obtain ⟨rfl, rfl⟩ := h_eq
        have hb' : b ∈ S₂ (K' + 1) := (Set.Finite.mem_toFinset (Set.toFinite _)).mp hb
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
          Finset.mem_univ _⟩
        · obtain ⟨y, hy_b, hy_im⟩ := hb'.1.2.1
          have hsub : segWordMap φ (flatBlock L₀ b) '' X ⊆
              segWordMap φ (flatBlock L₀ b.init) '' X := by
            have hb_snoc : b = b.init.snoc (b (Fin.last K')) := (SegWord.snoc_init_last b).symm
            rw [hb_snoc, flatBlock_snoc]
            rintro _ ⟨x, hx, rfl⟩
            simp only [segWordMap_castLen, segWordMap_append, segWordMap_castStart,
              SegWord.init_snoc]
            exact ⟨segWordMap φ (b (Fin.last K')) x, h.segWordMap_mapsTo_X _ hx, rfl⟩
          exact ⟨y, hy_b, hsub hy_im⟩
        · cases K' with
          | zero =>
            have him_X : segWordMap φ (flatBlock L₀ b.init) '' X = X := by
              ext x; simp [flatBlock]
            rw [him_X]; linarith [hr_diamX]
          | succ m =>
            have hpref : b.init.IsPrefix b :=
              SegWord.isPrefix_iff.mpr ⟨Nat.le_succ _, fun k ↦ by rw [SegWord.init_apply]; rfl⟩
            exact hb'.1.2.2.2 (m + 1) (Nat.succ_pos m) (Nat.lt_succ_self _) b.init hpref
      have hS₂_card : (finS₂.card : ℝ) ≤
          (M_ov : ℝ) * M_sub * Real.exp (t' * ε * (((K' + 1) * L₀ : ℕ) : ℝ)) := by
        have hc1 : finS₂.card ≤ P_K.card * Fintype.card (A (0 + K')) := by
          calc finS₂.card = (finS₂.image (segWordSuccEquiv A 0 K')).card :=
                (Finset.card_image_of_injective _ (segWordSuccEquiv A 0 K').injective).symm
            _ ≤ (P_K ×ˢ (Finset.univ : Finset (A (0 + K')))).card :=
                Finset.card_le_card hS₂_sub
            _ = P_K.card * Fintype.card (A (0 + K')) := Finset.card_product _ _
        have hc2 : (Fintype.card (A (0 + K')) : ℝ) ≤
            M_sub * Real.exp (t' * ε * (((K' + 1) * L₀ : ℕ) : ℝ)) := by
          simpa [A, Nat.zero_add, Nat.card_eq_fintype_card] using hsub_card K'
        calc (finS₂.card : ℝ) ≤ (P_K.card : ℝ) * (Fintype.card (A (0 + K')) : ℝ) := by
              exact_mod_cast hc1
          _ ≤ (M_ov : ℝ) * (M_sub * Real.exp (t' * ε * (((K' + 1) * L₀ : ℕ) : ℝ))) :=
              mul_le_mul (by exact_mod_cast hP_card) hc2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          _ = (M_ov : ℝ) * M_sub * Real.exp (t' * ε * (((K' + 1) * L₀ : ℕ) : ℝ)) := by ring
      have hterm_S₂ : ∀ b ∈ finS₂, ν (wordCyl b) ≤ ENNReal.ofReal
          (C₀ * D₁ ^ t' * r ^ t' * Real.exp (-2 * t' * ε * (((K' + 1) * L₀ : ℕ) : ℝ))) := by
        intro b hb
        have hdiam_lt := ((Set.Finite.mem_toFinset (Set.toFinite _)).mp hb).2
        have hpow_le : diam (segWordMap φ (flatBlock L₀ b) '' X) ^ t' ≤
            r ^ t' * Real.exp (-2 * t' * ε * (((K' + 1) * L₀ : ℕ) : ℝ)) := by
          refine (Real.rpow_le_rpow diam_nonneg hdiam_lt.le ht'_pos.le).trans_eq ?_
          rw [Real.mul_rpow hr0.le (Real.exp_pos _).le, Real.rpow_def_of_pos (Real.exp_pos _),
            Real.log_exp]
          congr 2; ring
        refine (hcyl_bound b).trans (ENNReal.ofReal_le_ofReal ?_)
        calc C₀ * D₁ ^ t' * diam (segWordMap φ (flatBlock L₀ b) '' X) ^ t'
            ≤ C₀ * D₁ ^ t' *
                (r ^ t' * Real.exp (-2 * t' * ε * (((K' + 1) * L₀ : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_left hpow_le (by positivity)
          _ = C₀ * D₁ ^ t' * r ^ t' * Real.exp (-2 * t' * ε * (((K' + 1) * L₀ : ℕ) : ℝ)) := by
                ring
      calc ν (⋃ b ∈ finS₂, wordCyl b)
          ≤ ∑ b ∈ finS₂, ν (wordCyl b) := measure_biUnion_finset_le _ _
        _ ≤ ∑ _b ∈ finS₂, ENNReal.ofReal
              (C₀ * D₁ ^ t' * r ^ t' * Real.exp (-2 * t' * ε * (((K' + 1) * L₀ : ℕ) : ℝ))) :=
            Finset.sum_le_sum hterm_S₂
        _ = ENNReal.ofReal ((finS₂.card : ℝ) *
              (C₀ * D₁ ^ t' * r ^ t' * Real.exp (-2 * t' * ε * (((K' + 1) * L₀ : ℕ) : ℝ)))) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ENNReal.ofReal ((M_ov : ℝ) * M_sub * C₀ * D₁ ^ t' * r ^ t₀ * r_geom ^ (K' + 1)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hr_t : r ^ t' ≤ r ^ t₀ :=
              Real.rpow_le_rpow_of_exponent_ge hr0 hr_le1 ht'.le
            have hexp_eq : Real.exp (t' * ε * (((K' + 1) * L₀ : ℕ) : ℝ)) *
                Real.exp (-2 * t' * ε * (((K' + 1) * L₀ : ℕ) : ℝ)) = r_geom ^ (K' + 1) := by
              dsimp [r_geom]
              rw [← Real.exp_add, ← Real.exp_natCast_mul]
              congr 1; push_cast; ring
            calc (finS₂.card : ℝ) *
                    (C₀ * D₁ ^ t' * r ^ t' * Real.exp (-2 * t' * ε * (((K' + 1) * L₀ : ℕ) : ℝ)))
                ≤ ((M_ov : ℝ) * M_sub * Real.exp (t' * ε * (((K' + 1) * L₀ : ℕ) : ℝ))) *
                    (C₀ * D₁ ^ t' * r ^ t' *
                      Real.exp (-2 * t' * ε * (((K' + 1) * L₀ : ℕ) : ℝ))) :=
                    mul_le_mul_of_nonneg_right hS₂_card (by positivity)
              _ = (M_ov : ℝ) * M_sub * C₀ * D₁ ^ t' * r ^ t' *
                    (Real.exp (t' * ε * (((K' + 1) * L₀ : ℕ) : ℝ)) *
                      Real.exp (-2 * t' * ε * (((K' + 1) * L₀ : ℕ) : ℝ))) := by ring
              _ = (M_ov : ℝ) * M_sub * C₀ * D₁ ^ t' * r ^ t' * r_geom ^ (K' + 1) := by
                    rw [hexp_eq]
              _ ≤ (M_ov : ℝ) * M_sub * C₀ * D₁ ^ t' * r ^ t₀ * r_geom ^ (K' + 1) := by
                    gcongr
  have hS₂_tsum : ν (⋃ K : ℕ, ⋃ b ∈ (Set.toFinite (S₂ K)).toFinset, wordCyl b) ≤
      ENNReal.ofReal (C₂ * r ^ t₀) := by
    have hsum_geom : Summable fun K : ℕ ↦
        ((M_ov : ℝ) * M_sub * C₀ * D₁ ^ t' * r ^ t₀) * r_geom ^ K :=
      (summable_geometric_of_lt_one hr_geom0 hr_geom1).mul_left _
    have htsum_eq : ∑' K : ℕ, ENNReal.ofReal
          ((M_ov : ℝ) * M_sub * C₀ * D₁ ^ t' * r ^ t₀ * r_geom ^ K) =
        ENNReal.ofReal (C₂ * r ^ t₀) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun K ↦ by positivity) hsum_geom, tsum_mul_left,
        tsum_geometric_of_lt_one hr_geom0 hr_geom1]
      congr 1; dsimp [C₂]; ring
    calc ν (⋃ K : ℕ, ⋃ b ∈ (Set.toFinite (S₂ K)).toFinset, wordCyl b)
        ≤ ∑' K : ℕ, ν (⋃ b ∈ (Set.toFinite (S₂ K)).toFinset, wordCyl b) := measure_iUnion_le _
      _ ≤ ∑' K : ℕ, ENNReal.ofReal ((M_ov : ℝ) * M_sub * C₀ * D₁ ^ t' * r ^ t₀ * r_geom ^ K) :=
          tsum_le_tsum fun K ↦ by simpa using hS₂_meas K
      _ = ENNReal.ofReal (C₂ * r ^ t₀) := htsum_eq
  calc μ_E (ball z r) = ν (φ_map ⁻¹' ball z r) :=
        Measure.map_apply hφ_cont.measurable isOpen_ball.measurableSet
    _ ≤ ν ((⋃ b ∈ hS₁_fin.toFinset, wordCyl b.2) ∪
          ⋃ K : ℕ, ⋃ b ∈ (Set.toFinite (S₂ K)).toFinset, wordCyl b) :=
        measure_mono (hcov.trans fun ω hω ↦ by
          simp only [mem_union, mem_iUnion, hS₁_fin.mem_toFinset, Set.Finite.mem_toFinset] at hω ⊢
          exact hω)
    _ ≤ ν (⋃ b ∈ hS₁_fin.toFinset, wordCyl b.2) +
          ν (⋃ K : ℕ, ⋃ b ∈ (Set.toFinite (S₂ K)).toFinset, wordCyl b) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (C₁ * r ^ t₀) + ENNReal.ofReal (C₂ * r ^ t₀) :=
        add_le_add hS₁_meas hS₂_tsum
    _ ≤ ENNReal.ofReal (C_final * r ^ t₀) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hr_nn : 0 ≤ r ^ t₀ := (Real.rpow_pos_of_pos hr0 t₀).le
        dsimp [C_final]; nlinarith

/-- **Subexponential Lower Bound**: if `IsSubexponentiallyBounded I` and `Nontrivial E`, then
`ncifsBowenDim φ X ≤ dimH h.limitSet`. -/
theorem IsNonAutonomousCIFS.ncifsBowenDim_le_dimH_limitSet [Nontrivial E]
    (h : IsNonAutonomousCIFS φ X V) (hsub : IsSubexponentiallyBounded I) :
    ncifsBowenDim φ X ≤ dimH h.limitSet := by
  rw [h.ncifsBowenDim_eq_sSup_pos]
  refine iSup₂_le fun t htP ↦ ?_
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  · have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0)
    by_contra hlt; push Not at hlt
    obtain ⟨t₀, ht₀_dim, ht₀_t⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
    let t₀' : ℝ := max (t₀ : ℝ) ((t : ℝ) / 2)
    have ht₀'_pos : 0 < t₀' := lt_of_lt_of_le (half_pos ht_pos) (le_max_right _ _)
    have ht₀'_lt : t₀' < (t : ℝ) :=
      max_lt (NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp ht₀_t)) (half_lt_self ht_pos)
    have hdim_le : ENNReal.ofReal t₀' ≤ dimH h.limitSet :=
      ofReal_le_dimH_limitSet_of_lt_ncifsLowerPressure_pos h hsub ht₀'_pos ht₀'_lt htP
    have ht₀_le : (t₀ : ℝ≥0∞) ≤ ENNReal.ofReal t₀' := by
      rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
    exact ht₀_dim.not_ge (ht₀_le.trans hdim_le)

/-- **Bowen's Formula for Non-Autonomous Conformal IFS** (Rempe-Gillen–Urbański 2016, Theorem 1.1):
if `IsSubexponentiallyBounded I` and `Nontrivial E`, then `dimH h.limitSet = ncifsBowenDim φ X`. -/
theorem IsNonAutonomousCIFS.dimH_limitSet_eq_ncifsBowenDim [Nontrivial E]
    (h : IsNonAutonomousCIFS φ X V) (hsub : IsSubexponentiallyBounded I) :
    dimH h.limitSet = ncifsBowenDim φ X :=
  le_antisymm h.dimH_limitSet_le_ncifsBowenDim (h.ncifsBowenDim_le_dimH_limitSet hsub)

/-- Bowen's formula expressed via the ambient Bowen dimension `ncifsBowenDim φ V`. -/
theorem IsNonAutonomousCIFS.dimH_limitSet_eq_ncifsBowenDim_V [Nontrivial E]
    (h : IsNonAutonomousCIFS φ X V) (hsub : IsSubexponentiallyBounded I) :
    dimH h.limitSet = ncifsBowenDim φ V :=
  (h.dimH_limitSet_eq_ncifsBowenDim hsub).trans h.ncifsBowenDim_X_eq_V

/-- Hausdorff dimension of the limit set as the supremum of positive-pressure exponents. -/
theorem IsNonAutonomousCIFS.dimH_limitSet_eq_sSup_pos [Nontrivial E]
    (h : IsNonAutonomousCIFS φ X V) (hsub : IsSubexponentiallyBounded I) :
    dimH h.limitSet = ⨆ (t : ℝ≥0) (_ : 0 < ncifsLowerPressure φ X t), (t : ℝ≥0∞) :=
  (h.dimH_limitSet_eq_ncifsBowenDim hsub).trans h.ncifsBowenDim_eq_sSup_pos

/-- Hausdorff dimension of the limit set as the infimum of negative-pressure exponents. -/
theorem IsNonAutonomousCIFS.dimH_limitSet_eq_sInf_lt_zero [Nontrivial E]
    (h : IsNonAutonomousCIFS φ X V) (hsub : IsSubexponentiallyBounded I) :
    dimH h.limitSet = ⨅ (t : ℝ≥0) (_ : ncifsLowerPressure φ X t < 0), (t : ℝ≥0∞) :=
  (h.dimH_limitSet_eq_ncifsBowenDim hsub).trans h.ncifsBowenDim_eq_sInf_lt_zero

/-- Lower dimension bound from nonnegative lower topological pressure under subexponential
alphabet growth. -/
theorem IsNonAutonomousCIFS.ofReal_le_dimH_limitSet_of_nonneg_ncifsLowerPressure [Nontrivial E]
    (h : IsNonAutonomousCIFS φ X V) (hsub : IsSubexponentiallyBounded I)
    {s : ℝ} (hs : 0 ≤ s) (hP : 0 ≤ ncifsLowerPressure φ X s) :
    ENNReal.ofReal s ≤ dimH h.limitSet :=
  (h.ofReal_le_ncifsBowenDim_of_nonneg_ncifsLowerPressure hs hP).trans
    (h.ncifsBowenDim_le_dimH_limitSet hsub)

/-- The Hausdorff dimension of any NCIFS limit set is at most `Module.finrank ℝ E`. -/
theorem IsNonAutonomousCIFS.dimH_limitSet_le_finrank (h : IsNonAutonomousCIFS φ X V) :
    dimH h.limitSet ≤ (Module.finrank ℝ E : ℝ≥0∞) := by
  rcases subsingleton_or_nontrivial E with hsub | _
  · have hsub_s : h.limitSet.Subsingleton := fun _ _ _ _ ↦ Subsingleton.elim _ _
    simp [hsub_s.dimH_zero]
  · exact h.dimH_limitSet_le_ncifsBowenDim.trans h.ncifsBowenDim_le_finrank

end BowenFormula

/-! ### Section 4: Non-Vacuity Witnesses -/

section NonVacuity

/-- Exact Hausdorff dimension of the middle-thirds Cantor non-autonomous limit set equals
`log 2 / log 3`. -/
theorem dimH_limitSet_cantor_eq :
    dimH isNonAutonomousCIFS_cantor.limitSet = ENNReal.ofReal (Real.log 2 / Real.log 3) := by
  rw [isNonAutonomousCIFS_cantor.dimH_limitSet_eq_ncifsBowenDim isSubexponentiallyBounded_cantor,
    ncifsBowenDim_cantor]

/-- Non-vacuity witness: the middle-thirds Cantor limit set has Hausdorff dimension strictly less
than `1`. -/
theorem dimH_limitSet_cantor_lt_one : dimH isNonAutonomousCIFS_cantor.limitSet < 1 := by
  rw [dimH_limitSet_cantor_eq, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
    ((div_lt_one (Real.log_pos (by norm_num))).mpr (Real.log_lt_log (by norm_num) (by norm_num)))

/-- Non-vacuity witness: the middle-thirds Cantor limit set has strictly positive Hausdorff
dimension. -/
theorem dimH_limitSet_cantor_pos : 0 < dimH isNonAutonomousCIFS_cantor.limitSet := by
  rw [dimH_limitSet_cantor_eq, ENNReal.ofReal_pos]
  exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

end NonVacuity

end Dynamics
