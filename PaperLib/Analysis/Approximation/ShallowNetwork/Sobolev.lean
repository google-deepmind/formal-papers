module

public import PaperLib.Analysis.Approximation.ShallowNetwork.Basic
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Restriction
public import TauCeti.Analysis.Sobolev.Wkp.Zero

import PaperLib.Analysis.Approximation.ShallowNetwork.PolynomialSynthesis
import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.PartitionOfUnity
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Leibniz
import TauCeti.Analysis.Sobolev.Wkp.ShiftedMollification

/-!
# Hornik Sobolev Universal Approximation for Shallow Neural Networks

Sobolev-space (`TauCeti.Wkp`) universal approximation theory for shallow neural networks on
`EuclideanSpace ℝ (Fin d)`:

1. Canonical embedding `ofContDiffWkp` of global $C^k(\mathbb{R}^d)$ functions and shallow networks
   `evalWkp` into `TauCeti.Wkp volume Ω p k` on bounded open sets $\Omega \subset \mathbb{R}^d$
   for all $1 \le p \le \infty$ and $k \in \mathbb{N}$, with quantitative Sobolev norm control from
   uniform derivative bounds on $\overline{\Omega}$, Sobolev width classes `wkpWidthClass`, and
   hypothesis submodules `wkpSubmodule`.
2. Global-smooth Sobolev submodule `smoothWkpSubmodule` ($S_p^k(\Omega)$) containing
   $W_0^{k,p}(\Omega)$ (`TauCeti.wkp0Submodule`) in its closure for all $1 \le p \le \infty$, and
   width-threshold shallow-network approximation on $\overline{S_p^k(\Omega)}$ and
   $W_0^{k,p}(\Omega)$ for bounded non-constant $C^k(\mathbb{R})$ activations.
3. Coordinate splitting `euclideanConsEquiv` and Euclidean bounded Lipschitz-domain density of
   whole-space test functions (`denseRange_restrictL_ofTestFunctionₗ_of_isLipschitzDomain`) for
   all $d, k \in \mathbb{N}$ and $1 \le p < \infty$.
4. Hornik's (1991) Sobolev universal approximation theorem in full `TauCeti.Wkp volume Ω p k` on
   bounded Lipschitz domains for bounded non-constant $C^k(\mathbb{R})$ activations and
   `Real.tanh`, concrete Lipschitz balls and intervals, and positive/sharpness witnesses.

## Main declarations

* `ShallowNetwork.ofContDiffWkp`, `ShallowNetwork.norm_ofContDiffWkp_le_of_iteratedFDeriv_le`,
  `ShallowNetwork.evalWkp`, `ShallowNetwork.wkpWidthClass`, `ShallowNetwork.wkpSubmodule`,
  `ShallowNetwork.iUnion_wkpWidthClass_eq_wkpSubmodule`,
  `ShallowNetwork.biUnion_pos_wkpWidthClass_eq_wkpSubmodule`.
* `ShallowNetwork.smoothWkpSubmodule`, `ShallowNetwork.wkp0Submodule_le_closure_smoothWkpSubmodule`,
  `ShallowNetwork.exists_width_evalWkp_sub_lt_of_mem_closure_smoothWkpSubmodule`,
  `ShallowNetwork.topologicalClosure_wkpSubmodule_eq_smoothWkpSubmodule`,
  `ShallowNetwork.exists_width_evalWkp_sub_lt_of_mem_wkp0Submodule`.
* `ShallowNetwork.euclideanConsEquiv`,
  `ShallowNetwork.denseRange_restrictL_ofTestFunctionₗ_of_isLipschitzDomain`,
  `ShallowNetwork.smoothWkpSubmodule_topologicalClosure_eq_top_of_isLipschitzDomain`.
* `ShallowNetwork.topologicalClosure_wkpSubmodule_eq_top_of_isLipschitzDomain`,
  `ShallowNetwork.dense_iUnion_wkpWidthClass_of_isLipschitzDomain`,
  `ShallowNetwork.dense_biUnion_pos_wkpWidthClass_of_isLipschitzDomain`,
  `ShallowNetwork.exists_width_evalWkp_sub_lt_of_isLipschitzDomain`,
  `ShallowNetwork.dense_biUnion_pos_wkpWidthClass_tanh_of_isLipschitzDomain`,
  `ShallowNetwork.exists_width_evalWkp_tanh_sub_lt_of_isLipschitzDomain`.
* `ShallowNetwork.isLipschitzDomain_ball_succ`, `ShallowNetwork.ball_fin1_eq_setOf_lt`,
  `ShallowNetwork.isLipschitzDomain_Ioo_fin1`, `ShallowNetwork.witness_tanh_approx_wkp_ball_fin2`,
  `ShallowNetwork.witness_const_activation_not_dense_wkp_ball_fin1`.

## References

* Mingxing Weng, Zhiping Mao, Jie Shen, *Deep collocation method: A framework for solving PDEs
  using neural networks with error control*, arXiv:2502.17203 (2025) (source licensed under CC
  BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal

namespace ShallowNetwork

/-! ### Section 1: Embedding `C^k` functions and shallow networks into `TauCeti.Wkp` -/

section ClassicalEmbeddingDefs

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Canonical Sobolev class in `TauCeti.Wkp volume Ω p k` represented by a globally `C^k` function
on a bounded open domain `Ω`. -/
def ofContDiffWkp (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {k : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ (k : ℕ∞) f) : TauCeti.Wkp volume Ω p k :=
  Classical.choose (TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := Ω) (p := p) k isOpen_univ hf.contDiffOn
    hΩ.isCompact_closure subset_closure (subset_univ _))

/-- Sobolev class in `TauCeti.Wkp volume Ω p k` realized by a shallow network with `C^k` `σ`. -/
def evalWkp (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {k : ℕ} {σ : ℝ → ℝ} (hσ : ContDiff ℝ (k : ℕ∞) σ)
    {N : ℕ} (P : Params d N) : TauCeti.Wkp volume Ω p k :=
  ofContDiffWkp hΩ p (contDiff_eval hσ P)

/-- Sobolev elements in `TauCeti.Wkp volume Ω p k` realizable by a width-`N` network. -/
def wkpWidthClass (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {k : ℕ} {σ : ℝ → ℝ} (hσ : ContDiff ℝ (k : ℕ∞) σ) (N : ℕ) :
    Set (TauCeti.Wkp volume Ω p k) :=
  {u | ∃ P : Params d N, evalWkp hΩ p hσ P = u}

/-- Real linear span of all single-neuron Sobolev classes `evalWkp hΩ p hσ (Params.single 1 w b)`.
-/
def wkpSubmodule (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] {k : ℕ} {σ : ℝ → ℝ} (hσ : ContDiff ℝ (k : ℕ∞) σ) :
    Submodule ℝ (TauCeti.Wkp volume Ω p k) :=
  Submodule.span ℝ {u | ∃ (w : EuclideanSpace ℝ (Fin d)) (b : ℝ),
    u = evalWkp hΩ p hσ (Params.single 1 w b)}

end ClassicalEmbeddingDefs

section ClassicalEmbeddingProps

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The `L^p(Ω)` value component of `ofContDiffWkp hΩ p hf` agrees a.e. on `Ω` with `f`. -/
theorem ofContDiffWkp_value_ae (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {k : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ (k : ℕ∞) f) :
    (TauCeti.Wkp.value k (ofContDiffWkp hΩ p hf) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f :=
  Classical.choose_spec (TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := Ω) (p := p) k isOpen_univ hf.contDiffOn
    hΩ.isCompact_closure subset_closure (subset_univ _))

/-- Uniqueness of the `C^k` Sobolev class from its a.e. value on `Ω`. -/
theorem ofContDiffWkp_eq_of_value_ae (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {k : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ (k : ℕ∞) f)
    {u : TauCeti.Wkp volume Ω p k}
    (hu : (TauCeti.Wkp.value k u : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f) :
    u = ofContDiffWkp hΩ p hf :=
  TauCeti.Wkp.ext k (Lp.ext (hu.trans (ofContDiffWkp_value_ae hΩ hf).symm))

/-- Congruence of `ofContDiffWkp` under a.e. equality on `Ω`. -/
theorem ofContDiffWkp_congr_ae (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {k : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ (k : ℕ∞) f) (hg : ContDiff ℝ (k : ℕ∞) g)
    (hfg : f =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] g) :
    ofContDiffWkp hΩ p hf = ofContDiffWkp hΩ p hg :=
  ofContDiffWkp_eq_of_value_ae hΩ hg ((ofContDiffWkp_value_ae hΩ hf).trans hfg)

/-- The zero function embeds as `0 : TauCeti.Wkp volume Ω p k`. -/
theorem ofContDiffWkp_zero (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {k : ℕ} :
    ofContDiffWkp hΩ p
      (contDiff_const : ContDiff ℝ (k : ℕ∞) (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ))) = 0 := by
  symm; refine ofContDiffWkp_eq_of_value_ae hΩ _ ?_
  rw [← TauCeti.Wkp.valueL_apply, map_zero]
  exact Lp.coeFn_zero ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))

/-- `ofContDiffWkp` preserves addition of `C^k` functions. -/
theorem ofContDiffWkp_add (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {k : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ (k : ℕ∞) f) (hg : ContDiff ℝ (k : ℕ∞) g) :
    ofContDiffWkp hΩ p (hf.add hg) = ofContDiffWkp hΩ p hf + ofContDiffWkp hΩ p hg := by
  symm; refine ofContDiffWkp_eq_of_value_ae hΩ (hf.add hg) ?_; rw [TauCeti.Wkp.value_add]
  filter_upwards [Lp.coeFn_add (TauCeti.Wkp.value k (ofContDiffWkp hΩ p hf))
    (TauCeti.Wkp.value k (ofContDiffWkp hΩ p hg)),
    ofContDiffWkp_value_ae (p := p) hΩ hf, ofContDiffWkp_value_ae (p := p) hΩ hg] with x ha h1 h2
  rw [ha, Pi.add_apply, h1, h2]

/-- `ofContDiffWkp` preserves scalar multiplication of `C^k` functions. -/
theorem ofContDiffWkp_smul (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {k : ℕ} (c : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ (k : ℕ∞) f) :
    ofContDiffWkp hΩ p (contDiff_const.mul hf : ContDiff ℝ (k : ℕ∞) fun x ↦ c * f x) =
      c • ofContDiffWkp hΩ p hf := by
  symm; refine ofContDiffWkp_eq_of_value_ae hΩ _ ?_; rw [TauCeti.Wkp.value_smul]
  filter_upwards [Lp.coeFn_smul c (TauCeti.Wkp.value k (ofContDiffWkp hΩ p hf)),
    ofContDiffWkp_value_ae (p := p) hΩ hf] with x hs hfx
  rw [hs, Pi.smul_apply, smul_eq_mul, hfx]

/-- `ofContDiffWkp` preserves subtraction of `C^k` functions. -/
theorem ofContDiffWkp_sub (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {k : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ (k : ℕ∞) f) (hg : ContDiff ℝ (k : ℕ∞) g) :
    ofContDiffWkp hΩ p (hf.sub hg) = ofContDiffWkp hΩ p hf - ofContDiffWkp hΩ p hg := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ (ofContDiffWkp hΩ p hg), ← ofContDiffWkp_smul hΩ (-1) hg,
    ← ofContDiffWkp_add hΩ hf]
  exact ofContDiffWkp_congr_ae hΩ _ _ (.of_forall fun x ↦ by simp [sub_eq_add_neg])

/-- Quantitative Sobolev norm bound for `ofContDiffWkp` from uniform bounds on all Fréchet
derivatives through order `k` on `closure Ω` (valid for all `1 ≤ p ≤ ∞`). -/
theorem norm_ofContDiffWkp_le_of_iteratedFDeriv_le
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {k : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ (k : ℕ∞) f) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ j ≤ k, ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ‖iteratedFDeriv ℝ j f x‖ ≤ B) :
    ‖ofContDiffWkp hΩ p hf‖ ≤
      ((k + 1 : ℕ) : ℝ) *
        (((volume (Ω : Set (EuclideanSpace ℝ (Fin d)))) ^ p.toReal⁻¹).toReal * B) := by
  have hpow_ne : (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))) ^ p.toReal⁻¹ ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      ((measure_mono subset_closure).trans_lt hΩ.isCompact_closure.measure_lt_top).ne
  refine (TauCeti.Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn k
    (ofContDiffWkp hΩ p hf) hf.contDiffOn (ofContDiffWkp_value_ae hΩ hf)).trans ?_
  calc ∑ i ∈ Finset.range (k + 1),
          lpNorm (iteratedFDeriv ℝ i f) p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
      ≤ ∑ _i ∈ Finset.range (k + 1),
          (((volume (Ω : Set (EuclideanSpace ℝ (Fin d)))) ^ p.toReal⁻¹).toReal * B) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
            ‖iteratedFDeriv ℝ i f x‖ ≤ B := by
          filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
          exact hbound i hik x (subset_closure hx)
        have he : eLpNorm (iteratedFDeriv ℝ i f) p
              (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤
            (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))) ^ p.toReal⁻¹ * ENNReal.ofReal B := by
          simpa [Measure.restrict_apply_univ] using eLpNorm_le_of_ae_bound (p := p)
            (hf.continuous_iteratedFDeriv (by exact_mod_cast hik)).aestronglyMeasurable hae
        rw [lpNorm, ← ENNReal.toReal_ofReal hB, ← ENNReal.toReal_mul]
        exact ENNReal.toReal_mono (ENNReal.mul_ne_top hpow_ne ENNReal.ofReal_ne_top) he
    _ = ((k + 1 : ℕ) : ℝ) *
          (((volume (Ω : Set (EuclideanSpace ℝ (Fin d)))) ^ p.toReal⁻¹).toReal * B) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Quantitative Sobolev error bound between two `C^k` functions from uniform derivative error
bounds on `closure Ω`. -/
theorem norm_ofContDiffWkp_sub_le_of_iteratedFDeriv_sub_le
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {k : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ (k : ℕ∞) f)
    (hg : ContDiff ℝ (k : ℕ∞) g) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ j ≤ k, ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ‖iteratedFDeriv ℝ j (fun y ↦ f y - g y) x‖ ≤ B) :
    ‖ofContDiffWkp hΩ p hf - ofContDiffWkp hΩ p hg‖ ≤
      ((k + 1 : ℕ) : ℝ) *
        (((volume (Ω : Set (EuclideanSpace ℝ (Fin d)))) ^ p.toReal⁻¹).toReal * B) := by
  rw [← ofContDiffWkp_sub hΩ hf hg]
  exact norm_ofContDiffWkp_le_of_iteratedFDeriv_le hΩ (hf.sub hg) hB hbound

/-- Definitional equation for `ShallowNetwork.evalWkp`. -/
theorem evalWkp_def (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {k : ℕ} {σ : ℝ → ℝ} (hσ : ContDiff ℝ (k : ℕ∞) σ) {N : ℕ} (P : Params d N) :
    evalWkp hΩ p hσ P = ofContDiffWkp hΩ p (contDiff_eval hσ P) := by rfl

/-- The `L^p(Ω)` value of `evalWkp hΩ p hσ P` agrees almost everywhere on `Ω` with `eval σ P`. -/
theorem evalWkp_value_ae (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {k : ℕ} {σ : ℝ → ℝ} (hσ : ContDiff ℝ (k : ℕ∞) σ) {N : ℕ} (P : Params d N) :
    (TauCeti.Wkp.value k (evalWkp hΩ p hσ P) : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] eval σ P :=
  ofContDiffWkp_value_ae hΩ (contDiff_eval hσ P)

@[simp, grind =] theorem evalWkp_zero
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {k : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (k : ℕ∞) σ) (N : ℕ) : evalWkp hΩ p hσ (Params.zero d N) = 0 :=
  (ofContDiffWkp_congr_ae hΩ _ _ (.of_forall fun x ↦ eval_zero σ x)).trans
    (ofContDiffWkp_zero hΩ)

@[simp, grind =] theorem evalWkp_zero_width
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {k : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (k : ℕ∞) σ) (P : Params d 0) : evalWkp hΩ p hσ P = 0 :=
  (ofContDiffWkp_congr_ae hΩ _ _ (.of_forall fun x ↦ eval_zero_width σ P x)).trans
    (ofContDiffWkp_zero hΩ)

@[simp, grind =] theorem evalWkp_append
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {k M N : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (k : ℕ∞) σ) (P : Params d M) (Q : Params d N) :
    evalWkp hΩ p hσ (P.append Q) = evalWkp hΩ p hσ P + evalWkp hΩ p hσ Q :=
  (ofContDiffWkp_congr_ae hΩ _ _ (.of_forall fun x ↦ eval_append σ P Q x)).trans
    (ofContDiffWkp_add hΩ _ _)

/-- Zero-padding parameters to width `N ≥ M` preserves the Sobolev network class. -/
theorem evalWkp_pad (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {k M N : ℕ} {σ : ℝ → ℝ} (hσ : ContDiff ℝ (k : ℕ∞) σ) (P : Params d M) (h : M ≤ N) :
    evalWkp hΩ p hσ (P.pad N) = evalWkp hΩ p hσ P :=
  ofContDiffWkp_congr_ae hΩ _ _ (.of_forall fun x ↦ eval_pad σ P h x)

/-- Scaling the output weights of `P` scales its Sobolev network class linearly. -/
theorem evalWkp_smul_weights (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {k N : ℕ} {σ : ℝ → ℝ} (hσ : ContDiff ℝ (k : ℕ∞) σ) (P : Params d N) (c : ℝ) :
    evalWkp hΩ p hσ (P.withWeights (c • P.weights)) = c • evalWkp hΩ p hσ P :=
  (ofContDiffWkp_congr_ae hΩ _ _ (.of_forall fun x ↦ eval_smul_weights σ P c x)).trans
    (ofContDiffWkp_smul hΩ c _)

/-- Definitional equation for `ShallowNetwork.wkpWidthClass`. -/
theorem wkpWidthClass_def (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {k : ℕ} {σ : ℝ → ℝ} (hσ : ContDiff ℝ (k : ℕ∞) σ) (N : ℕ) :
    wkpWidthClass hΩ p hσ N = {u | ∃ P : Params d N, evalWkp hΩ p hσ P = u} := by rfl

@[simp, grind =] theorem mem_wkpWidthClass
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {k N : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (k : ℕ∞) σ) {u : TauCeti.Wkp volume Ω p k} :
    u ∈ wkpWidthClass hΩ p hσ N ↔ ∃ P : Params d N, evalWkp hΩ p hσ P = u := by rfl

@[simp, grind =] theorem wkpWidthClass_zero
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {k : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (k : ℕ∞) σ) : wkpWidthClass hΩ p hσ 0 = {0} := by
  ext u; simp only [mem_wkpWidthClass, mem_singleton_iff, evalWkp_zero_width]
  exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨Params.zero d 0, h.symm⟩⟩

/-- Sobolev width classes are nested monotonically in the width via zero-padding. -/
theorem wkpWidthClass_mono (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {k M N : ℕ} {σ : ℝ → ℝ} (hσ : ContDiff ℝ (k : ℕ∞) σ) (h : M ≤ N) :
    wkpWidthClass hΩ p hσ M ⊆ wkpWidthClass hΩ p hσ N := fun _ ⟨P, hu⟩ ↦
  ⟨P.pad N, (evalWkp_pad hΩ hσ P h).trans hu⟩

/-- Definitional equation for `ShallowNetwork.wkpSubmodule`. -/
theorem wkpSubmodule_def (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {k : ℕ} {σ : ℝ → ℝ} (hσ : ContDiff ℝ (k : ℕ∞) σ) :
    wkpSubmodule hΩ p hσ = Submodule.span ℝ {u | ∃ (w : EuclideanSpace ℝ (Fin d)) (b : ℝ),
      u = evalWkp hΩ p hσ (Params.single 1 w b)} := by rfl

/-- Every finite-width shallow network Sobolev class lies in `wkpSubmodule hΩ p hσ`. -/
theorem evalWkp_mem_wkpSubmodule (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {k N : ℕ} {σ : ℝ → ℝ} (hσ : ContDiff ℝ (k : ℕ∞) σ) (P : Params d N) :
    evalWkp hΩ p hσ P ∈ wkpSubmodule hΩ p hσ := by
  have heq : evalWkp hΩ p hσ P =
      ∑ i : Fin N, P.weights i • evalWkp hΩ p hσ (Params.single 1 (P.dirs i) (P.biases i)) := by
    symm; refine ofContDiffWkp_eq_of_value_ae hΩ (contDiff_eval hσ P) ?_
    filter_upwards [TauCeti.Wkp.value_finsetSum_ae k Finset.univ
        (fun i : Fin N ↦ P.weights i • evalWkp hΩ p hσ (Params.single 1 (P.dirs i) (P.biases i))),
      ae_all_iff.2 fun i : Fin N ↦ Lp.coeFn_smul (P.weights i)
        (TauCeti.Wkp.value k (evalWkp hΩ p hσ (Params.single 1 (P.dirs i) (P.biases i)))),
      ae_all_iff.2 fun i : Fin N ↦
        evalWkp_value_ae (p := p) hΩ hσ (Params.single 1 (P.dirs i) (P.biases i))]
      with x hsum hsmul hsingle
    rw [hsum, eval_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TauCeti.Wkp.value_smul, hsmul i, Pi.smul_apply, smul_eq_mul, hsingle i,
      eval_single, one_mul]
  rw [heq]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨P.dirs i, P.biases i, rfl⟩)

/-- The union of all Sobolev width classes (`N ∈ ℕ`) coincides with `wkpSubmodule hΩ p hσ`. -/
theorem iUnion_wkpWidthClass_eq_wkpSubmodule
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {k : ℕ} {σ : ℝ → ℝ} (hσ : ContDiff ℝ (k : ℕ∞) σ) :
    (⋃ N : ℕ, wkpWidthClass hΩ p hσ N) =
      (wkpSubmodule hΩ p hσ : Set (TauCeti.Wkp volume Ω p k)) := by
  apply Subset.antisymm (iUnion_subset fun _ _ h ↦ by
    rcases h with ⟨P, hu⟩; exact hu ▸ evalWkp_mem_wkpSubmodule hΩ hσ P)
  intro u hu; rw [SetLike.mem_coe, wkpSubmodule_def] at hu
  induction hu using Submodule.span_induction with
  | mem v hv => rcases hv with ⟨w, b, rfl⟩; exact mem_iUnion.mpr ⟨1, Params.single 1 w b, rfl⟩
  | zero => exact mem_iUnion.mpr ⟨0, Params.zero d 0, evalWkp_zero hΩ hσ 0⟩
  | add v₁ v₂ _ _ ih₁ ih₂ =>
    rcases mem_iUnion.mp ih₁ with ⟨M, P, rfl⟩; rcases mem_iUnion.mp ih₂ with ⟨N, Q, rfl⟩
    exact mem_iUnion.mpr ⟨M + N, P.append Q, evalWkp_append hΩ hσ P Q⟩
  | smul c v _ ih =>
    rcases mem_iUnion.mp ih with ⟨N, P, rfl⟩
    exact mem_iUnion.mpr ⟨N, P.withWeights (c • P.weights), evalWkp_smul_weights hΩ hσ P c⟩

/-- The union of positive-width Sobolev classes (`N ≥ 1`) coincides with `wkpSubmodule hΩ p hσ`. -/
theorem biUnion_pos_wkpWidthClass_eq_wkpSubmodule
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {k : ℕ} {σ : ℝ → ℝ} (hσ : ContDiff ℝ (k : ℕ∞) σ) :
    (⋃ N ≥ 1, wkpWidthClass hΩ p hσ N) =
      (wkpSubmodule hΩ p hσ : Set (TauCeti.Wkp volume Ω p k)) := by
  rw [← iUnion_wkpWidthClass_eq_wkpSubmodule hΩ hσ]
  apply Subset.antisymm (iUnion₂_subset fun N _ ↦ subset_iUnion (wkpWidthClass hΩ p hσ) N)
  refine iUnion_subset fun N ↦ ?_
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · exact (wkpWidthClass_mono hΩ hσ (Nat.zero_le 1)).trans
      (subset_biUnion_of_mem (u := wkpWidthClass hΩ p hσ) (s := {n : ℕ | 1 ≤ n}) (le_refl 1))
  · exact subset_biUnion_of_mem (u := wkpWidthClass hΩ p hσ) (s := {n : ℕ | 1 ≤ n}) hpos

/-- Membership in `wkpSubmodule hΩ p hσ` is equivalent to realizability at some finite width. -/
theorem mem_wkpSubmodule_iff_exists_params
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {k : ℕ} {σ : ℝ → ℝ} (hσ : ContDiff ℝ (k : ℕ∞) σ) {u : TauCeti.Wkp volume Ω p k} :
    u ∈ wkpSubmodule hΩ p hσ ↔ ∃ (N : ℕ) (P : Params d N), evalWkp hΩ p hσ P = u := by
  rw [← SetLike.mem_coe, ← iUnion_wkpWidthClass_eq_wkpSubmodule hΩ hσ]; simp

end ClassicalEmbeddingProps

/-! ### Section 2: Global-smooth Sobolev submodule `S_p^k(Ω)` and `W_0^{k,p}(Ω)` approximation -/

section SmoothSubmoduleDef

variable {d : ℕ}

/-- Submodule of `TauCeti.Wkp volume Ω p k` represented a.e. on `Ω` by a globally smooth (`C^∞`)
function. Its closure is $S_p^k(\Omega)$. -/
def smoothWkpSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) : Submodule ℝ (TauCeti.Wkp volume Ω p k) where
  carrier := {u | ∃ ψ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ ψ ∧
    (TauCeti.Wkp.value k u : EuclideanSpace ℝ (Fin d) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] ψ}
  zero_mem' := ⟨0, contDiff_const, by
    rw [show TauCeti.Wkp.value k (0 : TauCeti.Wkp volume Ω p k) = 0 by
      rw [← TauCeti.Wkp.valueL_apply, map_zero]]
    exact Lp.coeFn_zero ℝ p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))⟩
  add_mem' := by
    rintro u v ⟨ψ₁, hψ₁, hu⟩ ⟨ψ₂, hψ₂, hv⟩
    refine ⟨ψ₁ + ψ₂, hψ₁.add hψ₂, ?_⟩; rw [TauCeti.Wkp.value_add]
    filter_upwards [Lp.coeFn_add (TauCeti.Wkp.value k u) (TauCeti.Wkp.value k v), hu, hv]
      with x hadd h1 h2
    rw [hadd, Pi.add_apply, Pi.add_apply, h1, h2]
  smul_mem' := by
    rintro c u ⟨ψ, hψ, hu⟩
    refine ⟨fun x ↦ c * ψ x, contDiff_const.mul hψ, ?_⟩; rw [TauCeti.Wkp.value_smul]
    filter_upwards [Lp.coeFn_smul c (TauCeti.Wkp.value k u), hu] with x hsmul h1
    rw [hsmul, Pi.smul_apply, smul_eq_mul, h1]

/-- Definitional equation for `ShallowNetwork.smoothWkpSubmodule`. -/
theorem smoothWkpSubmodule_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) :
    (smoothWkpSubmodule Ω p k : Set (TauCeti.Wkp volume Ω p k)) =
      {u | ∃ ψ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ ψ ∧
        (TauCeti.Wkp.value k u : EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] ψ} := by rfl

end SmoothSubmoduleDef

section SmoothSubmoduleProps

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {p : ℝ≥0∞} [Fact (1 ≤ p)]

@[simp, grind =] theorem mem_smoothWkpSubmodule {k : ℕ} {u : TauCeti.Wkp volume Ω p k} :
    u ∈ smoothWkpSubmodule Ω p k ↔ ∃ ψ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ ψ ∧
      (TauCeti.Wkp.value k u : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] ψ := by rfl

/-- Every globally smooth function embedded via `ofContDiffWkp` lies in `smoothWkpSubmodule`. -/
theorem ofContDiffWkp_mem_smoothWkpSubmodule
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {k : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ofContDiffWkp hΩ p (hψ.of_le (WithTop.coe_le_coe.mpr le_top) : ContDiff ℝ (k : ℕ∞) ψ) ∈
      smoothWkpSubmodule Ω p k :=
  ⟨ψ, hψ, ofContDiffWkp_value_ae hΩ (hψ.of_le (WithTop.coe_le_coe.mpr le_top))⟩

/-- Every test function on `Ω` embedded into `TauCeti.Wkp` lies in `smoothWkpSubmodule`. -/
theorem ofTestFunctionₗ_mem_smoothWkpSubmodule (k : ℕ) (φ : 𝓓(Ω, ℝ)) :
    TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := p) k φ ∈ smoothWkpSubmodule Ω p k :=
  ⟨(φ : EuclideanSpace ℝ (Fin d) → ℝ), φ.contDiff, by
    rw [TauCeti.Wkp.value_ofTestFunctionₗ]; exact TauCeti.testFunctionLp_apply_ae p φ⟩

/-- Every whole-space test function restricted to `Ω` lies in `smoothWkpSubmodule Ω p k`. -/
theorem restrictL_ofTestFunctionₗ_mem_smoothWkpSubmodule (k : ℕ)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    TauCeti.Wkp.restrictL (le_top : Ω ≤ ⊤) k
      (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := p) k φ) ∈ smoothWkpSubmodule Ω p k :=
  ⟨(φ : EuclideanSpace ℝ (Fin d) → ℝ), φ.contDiff,
    TauCeti.Wkp.value_restrictL_ofTestFunctionₗ_ae (le_top : Ω ≤ ⊤) k φ⟩

/-- On an arbitrary open `Ω` and `1 ≤ p ≤ ∞`, `W_0^{k,p}(Ω) ≤ closure (smoothWkpSubmodule)`. -/
theorem wkp0Submodule_le_closure_smoothWkpSubmodule (k : ℕ) :
    (TauCeti.wkp0Submodule volume Ω p k).toSubmodule ≤
      (smoothWkpSubmodule Ω p k).topologicalClosure :=
  TauCeti.wkp0Submodule_subset_of_isClosed k (smoothWkpSubmodule Ω p k).isClosed_topologicalClosure
    fun φ ↦ Submodule.le_topologicalClosure _ (ofTestFunctionₗ_mem_smoothWkpSubmodule k φ)

/-- Sobolev approximation of any globally `C^k` function on a bounded open set `Ω` by a shallow
network with bounded non-constant `C^k` activation `σ` (for all `1 ≤ p ≤ ∞`). -/
theorem exists_evalWkp_sub_lt_of_contDiff
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {k : ℕ}
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ (k : ℕ∞) σ) (hbdd : ∃ M : ℝ, ∀ t : ℝ, |σ t| ≤ M)
    (hnc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContDiff ℝ (k : ℕ∞) ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (P : Params d N), ‖evalWkp hΩ p hσ P - ofContDiffWkp hΩ p hψ‖ < ε := by
  let M₀ : ℝ := ((k + 1 : ℕ) : ℝ) *
    ((volume (Ω : Set (EuclideanSpace ℝ (Fin d)))) ^ p.toReal⁻¹).toReal
  have hC : 0 < M₀ + 1 := by positivity
  obtain ⟨N, P, hP⟩ := exists_eval_iteratedFDeriv_sub_lt hσ hbdd hnc hΩ.isCompact_closure hψ
    (div_pos hε hC)
  refine ⟨N, P, (norm_ofContDiffWkp_sub_le_of_iteratedFDeriv_sub_le (p := p) hΩ
    (contDiff_eval hσ P) hψ (div_pos hε hC).le fun j hj x hx ↦ (hP j hj x hx).le).trans_lt ?_⟩
  calc ((k + 1 : ℕ) : ℝ) *
          (((volume (Ω : Set (EuclideanSpace ℝ (Fin d)))) ^ p.toReal⁻¹).toReal * (ε / (M₀ + 1)))
      = M₀ * (ε / (M₀ + 1)) := by simp only [M₀]; ring
    _ < (M₀ + 1) * (ε / (M₀ + 1)) := mul_lt_mul_of_pos_right (lt_add_one M₀) (div_pos hε hC)
    _ = ε := mul_div_cancel₀ ε hC.ne'

/-- **Width-threshold shallow-network approximation on `closure (smoothWkpSubmodule Ω p k)`.**
Valid on any bounded open set `Ω`, for all `1 ≤ p ≤ ∞` and bounded non-constant `C^k` `σ`. -/
theorem exists_width_evalWkp_sub_lt_of_mem_closure_smoothWkpSubmodule
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {k : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (k : ℕ∞) σ) (hbdd : ∃ M : ℝ, ∀ t : ℝ, |σ t| ≤ M)
    (hnc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂) {u : TauCeti.Wkp volume Ω p k}
    (hu : u ∈ (smoothWkpSubmodule Ω p k).topologicalClosure) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ P : Params d N, ‖evalWkp hΩ p hσ P - u‖ < ε := by
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hu
  obtain ⟨v, ⟨ψ, hψ, hvψ⟩, hvu⟩ := hu (ε / 2) (half_pos hε)
  have hψk : ContDiff ℝ (k : ℕ∞) ψ := hψ.of_le (WithTop.coe_le_coe.mpr le_top)
  have hveq : v = ofContDiffWkp hΩ p hψk := ofContDiffWkp_eq_of_value_ae hΩ hψk hvψ
  obtain ⟨N₀, P₀, hP₀⟩ :=
    exists_evalWkp_sub_lt_of_contDiff (p := p) hΩ hσ hbdd hnc hψk (half_pos hε)
  refine ⟨N₀, fun N hN ↦ ⟨P₀.pad N, ?_⟩⟩
  rw [evalWkp_pad hΩ hσ P₀ hN]
  have hdist : ‖ofContDiffWkp hΩ p hψk - u‖ < ε / 2 := by
    rw [← hveq]; rwa [dist_comm, dist_eq_norm] at hvu
  calc ‖evalWkp hΩ p hσ P₀ - u‖
      = ‖(evalWkp hΩ p hσ P₀ - ofContDiffWkp hΩ p hψk) + (ofContDiffWkp hΩ p hψk - u)‖ := by
        abel_nf
    _ ≤ ‖evalWkp hΩ p hσ P₀ - ofContDiffWkp hΩ p hψk‖ + ‖ofContDiffWkp hΩ p hψk - u‖ :=
        norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hP₀ hdist
    _ = ε := add_halves ε

/-- `smoothWkpSubmodule Ω p k` lies inside the Sobolev closure of `wkpSubmodule hΩ p hσ`. -/
theorem smoothWkpSubmodule_le_topologicalClosure_wkpSubmodule
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {k : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (k : ℕ∞) σ) (hbdd : ∃ M : ℝ, ∀ t : ℝ, |σ t| ≤ M)
    (hnc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂) :
    smoothWkpSubmodule Ω p k ≤ (wkpSubmodule hΩ p hσ).topologicalClosure := by
  intro u hu; rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_width_evalWkp_sub_lt_of_mem_closure_smoothWkpSubmodule (p := p) hΩ
    hσ hbdd hnc (Submodule.le_topologicalClosure _ hu) hε
  obtain ⟨P, hP⟩ := hN₀ N₀ le_rfl
  exact ⟨evalWkp hΩ p hσ P, evalWkp_mem_wkpSubmodule hΩ hσ P, by rwa [dist_comm, dist_eq_norm]⟩

/-- The closure of `smoothWkpSubmodule Ω p k` is contained in the closure of `wkpSubmodule`. -/
theorem topologicalClosure_smoothWkpSubmodule_le_wkpSubmodule
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {k : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (k : ℕ∞) σ) (hbdd : ∃ M : ℝ, ∀ t : ℝ, |σ t| ≤ M)
    (hnc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂) :
    (smoothWkpSubmodule Ω p k).topologicalClosure ≤ (wkpSubmodule hΩ p hσ).topologicalClosure :=
  Submodule.topologicalClosure_minimal _
    (smoothWkpSubmodule_le_topologicalClosure_wkpSubmodule hΩ hσ hbdd hnc)
    (wkpSubmodule hΩ p hσ).isClosed_topologicalClosure

/-- For bounded non-constant `C^∞` `σ`, `closure (wkpSubmodule) = closure (smoothWkpSubmodule)`. -/
theorem topologicalClosure_wkpSubmodule_eq_smoothWkpSubmodule
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {k : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) (hbdd : ∃ M : ℝ, ∀ t : ℝ, |σ t| ≤ M) (hnc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂) :
    (wkpSubmodule hΩ p
      (hσ.of_le (WithTop.coe_le_coe.mpr le_top) : ContDiff ℝ (k : ℕ∞) σ)).topologicalClosure =
      (smoothWkpSubmodule Ω p k).topologicalClosure := by
  refine le_antisymm ?_ (topologicalClosure_smoothWkpSubmodule_le_wkpSubmodule hΩ
    (hσ.of_le (WithTop.coe_le_coe.mpr le_top)) hbdd hnc)
  refine Submodule.topologicalClosure_minimal _ (le_trans ?_ (Submodule.le_topologicalClosure _))
    (smoothWkpSubmodule Ω p k).isClosed_topologicalClosure
  intro u hu; obtain ⟨N, P, rfl⟩ := (mem_wkpSubmodule_iff_exists_params hΩ _).mp hu
  exact ⟨eval σ P, contDiff_eval hσ P, evalWkp_value_ae hΩ _ P⟩

/-- On any bounded open `Ω` and `1 ≤ p ≤ ∞`, `W_0^{k,p}(Ω) ≤ closure (wkpSubmodule)`. -/
theorem wkp0Submodule_le_topologicalClosure_wkpSubmodule
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {k : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (k : ℕ∞) σ) (hbdd : ∃ M : ℝ, ∀ t : ℝ, |σ t| ≤ M)
    (hnc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂) :
    (TauCeti.wkp0Submodule volume Ω p k).toSubmodule ≤ (wkpSubmodule hΩ p hσ).topologicalClosure :=
  (wkp0Submodule_le_closure_smoothWkpSubmodule k).trans
    (topologicalClosure_smoothWkpSubmodule_le_wkpSubmodule hΩ hσ hbdd hnc)

/-- **Zero-boundary Sobolev approximation on arbitrary bounded open domains** (`1 ≤ p ≤ ∞`). -/
theorem exists_width_evalWkp_sub_lt_of_mem_wkp0Submodule
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {k : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ (k : ℕ∞) σ) (hbdd : ∃ M : ℝ, ∀ t : ℝ, |σ t| ≤ M)
    (hnc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂) {u : TauCeti.Wkp volume Ω p k}
    (hu : u ∈ TauCeti.wkp0Submodule volume Ω p k) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ P : Params d N, ‖evalWkp hΩ p hσ P - u‖ < ε :=
  exists_width_evalWkp_sub_lt_of_mem_closure_smoothWkpSubmodule hΩ hσ hbdd hnc
    (wkp0Submodule_le_closure_smoothWkpSubmodule k hu) hε

end SmoothSubmoduleProps

/-! ### Section 3: Euclidean coordinate splitting and bounded Lipschitz-domain smooth density -/

section EuclideanLipschitzDensity

/-- Canonical linear isometry splitting the first coordinate off `EuclideanSpace ℝ (Fin (m + 1))`
to identify it with `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))`. -/
def euclideanConsEquiv (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) where
  toFun x := WithLp.toLp 2 (x.ofLp 0, WithLp.toLp 2 fun i : Fin m ↦ x.ofLp i.succ)
  invFun z := WithLp.toLp 2 (Fin.cons z.fst z.snd.ofLp)
  left_inv x := by ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  right_inv z := by apply WithLp.ofLp_injective; apply Prod.ext <;> [simp; (ext i; simp)]
  map_add' x y := by apply WithLp.ofLp_injective; apply Prod.ext <;> [simp; (ext i; simp)]
  map_smul' c x := by apply WithLp.ofLp_injective; apply Prod.ext <;> [simp; (ext i; simp)]
  norm_map' x := by
    rw [WithLp.prod_norm_eq_of_L2, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1; rw [Fin.sum_univ_succ, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp [Real.norm_eq_abs]

@[simp, grind =] theorem euclideanConsEquiv_apply_fst {m : ℕ}
    (x : EuclideanSpace ℝ (Fin (m + 1))) : (euclideanConsEquiv m x).fst = x.ofLp 0 := by rfl

@[simp, grind =] theorem euclideanConsEquiv_apply_snd {m : ℕ}
    (x : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin m) :
    ((euclideanConsEquiv m x).snd).ofLp i = x.ofLp i.succ := by rfl

@[simp, grind =] theorem euclideanConsEquiv_symm_apply_zero {m : ℕ}
    (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) :
    ((euclideanConsEquiv m).symm z).ofLp 0 = z.fst := by rfl

@[simp, grind =] theorem euclideanConsEquiv_symm_apply_succ {m : ℕ}
    (z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) (i : Fin m) :
    ((euclideanConsEquiv m).symm z).ofLp i.succ = z.snd.ofLp i := by rfl

private def polyChartNormal {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) : F :=
  e.linearIsometryEquiv.symm (WithLp.toLp 2 ((1 : ℝ), (0 : E)))

private lemma chart_add_smul_polyChartNormal {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (x : F) (s : ℝ) :
    e (x + s • polyChartNormal e) = e x + s • WithLp.toLp 2 ((1 : ℝ), (0 : E)) := by
  rw [add_comm x, ← vadd_eq_add, e.map_vadd, vadd_eq_add, map_smul, polyChartNormal,
    LinearIsometryEquiv.apply_symm_apply, add_comm]

private lemma polyChart_ballCondition {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens F} {L : ℝ≥0}
    {e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (hc : (Ω : Set F).IsLipschitzChartWith L e φ a b)
    {K : Set F} {δ : ℝ} (hKC : cthickening δ K ⊆ e ⁻¹' TauCeti.normalCylinder a b)
    {s r : ℝ} (hrs : (L + 1) * r ≤ s) (hsδ : s + r ≤ δ) (hrδ : 2 * r ≤ δ)
    {x : F} (hx : x ∈ Ω) :
    closedBall (x + s • polyChartNormal e) r ⊆ Ω ∨
      Disjoint (closedBall (x + s • polyChartNormal e) r) K := by
  by_cases hdis : Disjoint (closedBall (x + s • polyChartNormal e) r) K
  · exact Or.inr hdis
  left; obtain ⟨y, hyB, hyK⟩ := not_disjoint_iff.1 hdis; rw [mem_closedBall] at hyB
  have hr : 0 ≤ r := dist_nonneg.trans hyB; have hs : 0 ≤ s := le_trans (by positivity) hrs
  have hn : dist x (x + s • polyChartNormal e) = s := by
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hs]
    simp [polyChartNormal]
  have hxΩ := (hc.mem_iff (hKC (mem_cthickening_of_dist_le x y δ K hyK (by
    linarith [dist_triangle x (x + s • polyChartNormal e) y,
      dist_comm y (x + s • polyChartNormal e)])))).1 hx
  intro z hz; rw [mem_closedBall] at hz
  refine (hc.mem_iff (hKC (mem_cthickening_of_dist_le z y δ K hyK (by
    linarith [dist_triangle z (x + s • polyChartNormal e) y,
      dist_comm y (x + s • polyChartNormal e)])))).2 ?_
  set w := e z - e (x + s • polyChartNormal e) with hw
  have hwr : ‖w‖ ≤ r := by rw [hw, ← dist_eq_norm, e.dist_map]; exact hz
  have hez : e z = e x + s • WithLp.toLp 2 ((1 : ℝ), (0 : E)) + w := by
    rw [hw, chart_add_smul_polyChartNormal, add_sub_cancel]
  have hfst : (e z).fst = (e x).fst + s + w.fst := by rw [hez]; simp
  have hsnd : (e z).snd = (e x).snd + w.snd := by rw [hez]; simp
  have hw1 : -r ≤ w.fst := by
    have h1 := WithLp.norm_fst_le (x := w); rw [Real.norm_eq_abs] at h1; linarith [neg_abs_le w.fst]
  have hLip : φ (e z).snd ≤ φ (e x).snd + L * r := by
    have h := hc.lipschitzWith.dist_le_mul (e z).snd (e x).snd
    rw [Real.dist_eq, hsnd, dist_eq_norm, add_sub_cancel_left] at h
    have hL : (L : ℝ) * ‖w.snd‖ ≤ L * r :=
      mul_le_mul_of_nonneg_left ((WithLp.norm_snd_le (x := w)).trans hwr) L.coe_nonneg
    rw [hsnd]; linarith [le_abs_self (φ ((e x).snd + w.snd) - φ (e x).snd)]
  rw [hfst]; nlinarith

private abbrev polyTestClosure {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (mu : Measure F) [mu.IsAddHaarMeasure] (Ω : Opens F) (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ) :
    Submodule ℝ (TauCeti.Wkp mu Ω p k) :=
  (LinearMap.range ((TauCeti.Wkp.restrictL (le_top : Ω ≤ ⊤) k).toLinearMap ∘ₗ
    TauCeti.Wkp.ofTestFunctionₗ (mu := mu) (p := p) k)).topologicalClosure

private def shrinkBump {F : Type*} [NormedAddCommGroup F]
    (c : ℝ) (hc : 0 < c) (j : ℕ) : ContDiffBump (0 : F) :=
  ⟨c * (1 / ((j : ℝ) + 1)) / 2, c * (1 / ((j : ℝ) + 1)), by positivity,
    half_lt_self (by positivity)⟩

private lemma tendsto_shrinkBump_rOut {F : Type*} [NormedAddCommGroup F]
    (c : ℝ) (hc : 0 < c) : Tendsto (fun j ↦ (shrinkBump (F := F) c hc j).rOut) atTop (𝓝 0) := by
  simpa [shrinkBump] using (tendsto_const_nhds (x := c)).mul tendsto_one_div_add_atTop_nhds_zero_nat

private lemma mul_one_div_add_le {c : ℝ} (hc : 0 ≤ c) (j : ℕ) :
    c * (1 / ((j : ℝ) + 1)) ≤ c :=
  mul_le_of_le_one_right hc
    ((div_le_one (by positivity)).mpr (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]))

private lemma mem_polyTestClosure_of_subset {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {mu : Measure F} [mu.IsAddHaarMeasure] {Ω : Opens F} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {K : Set F} (hK : IsCompact K) (hKΩ : K ⊆ Ω) (k : ℕ)
    (w : TauCeti.Wkp mu Ω p k) (hw : ∀ᵐ x ∂mu.restrict Ω, x ∉ K → TauCeti.Wkp.value k w x = 0) :
    w ∈ polyTestClosure mu Ω p k := by
  change w ∈ closure (range fun psi : 𝓓((⊤ : Opens F), ℝ) ↦
    TauCeti.Wkp.restrictL (le_top : Ω ≤ ⊤) k
      (TauCeti.Wkp.ofTestFunctionₗ (mu := mu) (p := p) k psi))
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open Ω.isOpen hKΩ
  refine TauCeti.Wkp.mem_closure_range_restrictL_ofTestFunctionₗ_top_of_shift hp hK
    (tendsto_shrinkBump_rOut (F := F) (δ / 2) (half_pos hδ))
    (tendsto_const_nhds (x := (0 : F))) (fun j x _ ↦ ?_) k w hw
  rw [add_zero]
  by_cases hdis : Disjoint (closedBall x (shrinkBump (F := F) (δ / 2) (half_pos hδ) j).rOut) K
  · exact Or.inr hdis
  left; obtain ⟨y, hyB, hyK⟩ := not_disjoint_iff.1 hdis; intro z hz
  refine hδΩ (mem_cthickening_of_dist_le z y δ K hyK ?_)
  rw [mem_closedBall] at hyB hz; rw [dist_comm] at hyB
  simp only [shrinkBump] at hyB hz
  linarith [dist_triangle z x y, mul_one_div_add_le (half_pos hδ).le j]

private lemma mem_polyTestClosure_of_chart {F E : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {mu : Measure F} [mu.IsAddHaarMeasure] {Ω : Opens F} {L : ℝ≥0} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) {e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (hc : (Ω : Set F).IsLipschitzChartWith L e φ a b)
    {K : Set F} (hK : IsCompact K) (hKC : K ⊆ e ⁻¹' TauCeti.normalCylinder a b)
    (k : ℕ) (w : TauCeti.Wkp mu Ω p k)
    (hw : ∀ᵐ x ∂mu.restrict Ω, x ∉ K → TauCeti.Wkp.value k w x = 0) :
    w ∈ polyTestClosure mu Ω p k := by
  change w ∈ closure (range fun psi : 𝓓((⊤ : Opens F), ℝ) ↦
    TauCeti.Wkp.restrictL (le_top : Ω ≤ ⊤) k
      (TauCeti.Wkp.ofTestFunctionₗ (mu := mu) (p := p) k psi))
  obtain ⟨δ, hδ, hδC⟩ := hK.exists_cthickening_subset_open
    ((TauCeti.isOpen_normalCylinder a b).preimage e.continuous) hKC
  have hL : (0 : ℝ) < L + 1 := by positivity
  have hc' : 0 < δ / 2 / (L + 1) := div_pos (half_pos hδ) hL
  let s : ℕ → ℝ := fun j ↦ δ / 2 * (1 / ((j : ℝ) + 1))
  have hshift : Tendsto (fun j : ℕ ↦ s j • polyChartNormal e) atTop (𝓝 0) := by
    simpa [s] using ((tendsto_const_nhds (x := δ / 2)).mul
      tendsto_one_div_add_atTop_nhds_zero_nat).smul_const (polyChartNormal e)
  refine TauCeti.Wkp.mem_closure_range_restrictL_ofTestFunctionₗ_top_of_shift hp hK
    (tendsto_shrinkBump_rOut (F := F) (δ / 2 / (L + 1)) hc') hshift (fun j x hx ↦ ?_) k w hw
  have hsδ : s j ≤ δ / 2 := mul_one_div_add_le (half_pos hδ).le j
  have hr_eq : (shrinkBump (F := F) (δ / 2 / (L + 1)) hc' j).rOut = s j / (L + 1) := by
    simp [shrinkBump, s, div_mul_eq_mul_div]
  have hrs : (shrinkBump (F := F) (δ / 2 / (L + 1)) hc' j).rOut ≤ s j := by
    rw [hr_eq]; exact div_le_self (by positivity) (by linarith [L.coe_nonneg])
  refine polyChart_ballCondition hc hδC ?_ (by linarith) (by linarith) hx
  rw [hr_eq, mul_div_cancel₀ _ hL.ne']

/-- **Density of whole-space test functions in `TauCeti.Wkp` on Euclidean bounded Lipschitz
domains.** For every `d k : ℕ` and `1 ≤ p < ∞`, restrictions of test functions on `ℝ^d` are dense
in `TauCeti.Wkp volume Ω p k`. -/
theorem denseRange_restrictL_ofTestFunctionₗ_of_isLipschitzDomain {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hLip : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (d - 1)))) (k : ℕ) :
    DenseRange fun ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) ↦
      TauCeti.Wkp.restrictL (le_top : Ω ≤ ⊤) k
        (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := p) k ψ) := by
  classical
  cases d with
  | zero =>
    intro u
    by_cases h0 : (0 : EuclideanSpace ℝ (Fin 0)) ∈ Ω
    · have huniv : (Ω : Set (EuclideanSpace ℝ (Fin 0))) = univ :=
        eq_univ_of_forall fun x ↦ by rw [Subsingleton.elim x 0]; exact h0
      exact TauCeti.Wkp.mem_closure_range_restrictL_ofTestFunctionₗ_top_of_shift hp isCompact_univ
        (tendsto_shrinkBump_rOut (F := EuclideanSpace ℝ (Fin 0)) 1 zero_lt_one)
        (tendsto_const_nhds (x := (0 : EuclideanSpace ℝ (Fin 0))))
        (fun _ _ _ ↦ Or.inl (by rw [huniv]; exact subset_univ _))
        k u (.of_forall fun x hx ↦ absurd (mem_univ x) hx)
    · have hempty : (Ω : Set (EuclideanSpace ℝ (Fin 0))) = ∅ :=
        eq_empty_of_forall_notMem fun x hx ↦ h0 (Subsingleton.elim 0 x ▸ hx)
      have hu0 : u = 0 := by
        apply TauCeti.Wkp.ext k; apply Lp.ext
        filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
        exact False.elim (by rw [hempty] at hx; exact hx)
      refine subset_closure ⟨0, ?_⟩; dsimp only; rw [map_zero, map_zero, hu0]
  | succ m =>
    intro u; change u ∈ polyTestClosure volume Ω p k
    let eSplit : EuclideanSpace ℝ (Fin (m + 1)) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) :=
      (euclideanConsEquiv m).toAffineIsometryEquiv
    have heSplit_cd : ContDiff ℝ ∞
        (eSplit : EuclideanSpace ℝ (Fin (m + 1)) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) :=
      (euclideanConsEquiv m).toContinuousLinearEquiv.toContinuousLinearMap.contDiff
    let Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) := eSplit '' (Ω : Set _)
    have hb' : Bornology.IsBounded Ω' := eSplit.lipschitzWith.isBounded_image hΩ
    obtain ⟨L, hΩ'L⟩ := ((isLipschitzDomain_image_iff eSplit).mpr hLip).exists_isLipschitzDomainWith
      (isCompact_of_isClosed_isBounded isClosed_frontier
        (hb'.closure.subset frontier_subset_closure))
    obtain ⟨t, e, φ, a, b, ψ₀, ψ, hchart, ⟨hψ₀, -, hψ₀c, hψ₀Ω⟩, hψ, hsum⟩ :=
      hΩ'L.exists_contDiff_partitionOfUnity hb'
    have hts_pull : ∀ f : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) → ℝ,
        tsupport (f ∘ eSplit) = eSplit ⁻¹' tsupport f := fun f ↦
      tsupport_comp_eq_preimage f eSplit.toHomeomorph
    have hcpt_pull : ∀ {f : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) → ℝ},
        HasCompactSupport f → HasCompactSupport (f ∘ eSplit) := fun {f} hf ↦ by
      rw [HasCompactSupport, hts_pull f]
      exact eSplit.toHomeomorph.isClosedEmbedding.isCompact_preimage hf
    have hψ₀'_sub : tsupport (ψ₀ ∘ eSplit) ⊆ (Ω : Set _) := by
      rw [hts_pull]; rintro y hy; rcases hψ₀Ω hy with ⟨z, hz, hzy⟩; exact eSplit.injective hzy ▸ hz
    obtain ⟨w₀, hw₀⟩ := TauCeti.Wkp.exists_value_ae_eq_mul_of_hasCompactSupport k
      (hψ₀.comp heSplit_cd) (hcpt_pull hψ₀c) u
    have hpiece : ∀ x : t, ∃ w : TauCeti.Wkp volume Ω p k,
        (TauCeti.Wkp.value k w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict Ω]
          fun y ↦ (ψ x ∘ eSplit) y * TauCeti.Wkp.value k u y := fun x ↦
      TauCeti.Wkp.exists_value_ae_eq_mul_of_hasCompactSupport k
          ((hψ x x.property).1.comp heSplit_cd)
        (hcpt_pull (hψ x x.property).2.2.1) u
    choose w hw using hpiece
    have hvanish : ∀ {c : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {v : TauCeti.Wkp volume Ω p k},
        (TauCeti.Wkp.value k v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =ᵐ[volume.restrict Ω]
          (fun y ↦ c y * TauCeti.Wkp.value k u y) →
        ∀ᵐ y ∂volume.restrict Ω, y ∉ tsupport c → TauCeti.Wkp.value k v y = 0 := fun hv ↦ by
      filter_upwards [hv] with y hy hyK
      rw [hy, image_eq_zero_of_notMem_tsupport hyK, zero_mul]
    have hu : u = w₀ + ∑ x : t, w x := by
      apply TauCeti.Wkp.ext k; apply Lp.ext
      filter_upwards [Lp.coeFn_add (TauCeti.Wkp.value k w₀) (TauCeti.Wkp.value k (∑ x : t, w x)),
        TauCeti.Wkp.value_finsetSum_ae k Finset.univ w, hw₀, ae_all_iff.2 hw,
        ae_restrict_mem Ω.isOpen.measurableSet] with y hadd hfin h₀ hx hyΩ
      rw [TauCeti.Wkp.value_add, hadd, Pi.add_apply, hfin, h₀]; simp only [hx]
      rw [← Finset.sum_mul, ← add_mul, Finset.sum_coe_sort t (fun x ↦ (ψ x ∘ eSplit) y)]
      simp only [Function.comp_apply]
      rw [hsum (eSplit y) (subset_closure ⟨y, hyΩ, rfl⟩), one_mul]
    rw [hu]
    refine Submodule.add_mem _
      (mem_polyTestClosure_of_subset hp (hcpt_pull hψ₀c) hψ₀'_sub k w₀ (hvanish hw₀))
      (Submodule.sum_mem _ fun x _ ↦ ?_)
    obtain ⟨-, -, hc, hab⟩ := hchart x x.property; obtain ⟨-, -, -, hts_x⟩ := hψ x x.property
    have hc' : (Ω : Set _).IsLipschitzChartWith L (eSplit.trans (e x)) (φ x) (a x) (b x) := by
      have h1 := hc.image_affineIsometryEquiv eSplit.symm
      have hΩ_eq : eSplit.symm '' Ω' = (Ω : Set _) := by
        simp [Ω', Set.image_image, eSplit.symm_apply_apply]
      rwa [hΩ_eq, AffineIsometryEquiv.symm_symm] at h1
    have hts' : tsupport (ψ x ∘ eSplit) ⊆
        (eSplit.trans (e x)) ⁻¹' TauCeti.normalCylinder (a x) (b x) := by
      rw [hts_pull]
      refine preimage_mono (hts_x.trans (preimage_mono (TauCeti.normalCylinder_mono ?_ le_rfl)))
      have : (0 : ℝ) ≤ 2 * L * b x := by have := hc.toIsLipschitzChart.radius_pos; positivity
      linarith
    exact mem_polyTestClosure_of_chart hp hc' (hcpt_pull (hψ x x.property).2.2.1) hts' k (w x)
      (hvanish (hw x))

/-- On a bounded Euclidean Lipschitz domain `Ω` with `1 ≤ p < ∞`, globally smooth Sobolev functions
are dense in `TauCeti.Wkp volume Ω p k`. -/
theorem smoothWkpSubmodule_topologicalClosure_eq_top_of_isLipschitzDomain {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hLip : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (d - 1)))) (k : ℕ) :
    (smoothWkpSubmodule Ω p k).topologicalClosure = ⊤ := by
  rw [eq_top_iff]; intro u _; rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  exact closure_mono
    (by rintro _ ⟨φ, rfl⟩; exact restrictL_ofTestFunctionₗ_mem_smoothWkpSubmodule k φ)
    (denseRange_restrictL_ofTestFunctionₗ_of_isLipschitzDomain hp hΩ hLip k u)

end EuclideanLipschitzDensity

/-! ### Section 4: Hornik Sobolev universal approximation on bounded Lipschitz domains -/

section HornikSobolev

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Hornik (1991) Sobolev universal approximation theorem (submodule form).** For a bounded
Euclidean Lipschitz domain `Ω`, `1 ≤ p < ∞`, `k ∈ ℕ`, and bounded non-constant `C^k` `σ`,
`wkpSubmodule hΩ p hσ` is dense in `TauCeti.Wkp volume Ω p k`. -/
theorem topologicalClosure_wkpSubmodule_eq_top_of_isLipschitzDomain (hp : p ≠ ⊤)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hLip : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzDomain (EuclideanSpace ℝ (Fin (d - 1))))
    {k : ℕ} {σ : ℝ → ℝ} (hσ : ContDiff ℝ (k : ℕ∞) σ) (hbdd : ∃ M : ℝ, ∀ t : ℝ, |σ t| ≤ M)
    (hnc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂) : (wkpSubmodule hΩ p hσ).topologicalClosure = ⊤ := by
  rw [eq_top_iff, ← smoothWkpSubmodule_topologicalClosure_eq_top_of_isLipschitzDomain hp hΩ hLip k]
  exact topologicalClosure_smoothWkpSubmodule_le_wkpSubmodule hΩ hσ hbdd hnc

/-- **Hornik Sobolev universal approximation (union of all width classes).** -/
theorem dense_iUnion_wkpWidthClass_of_isLipschitzDomain (hp : p ≠ ⊤)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hLip : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzDomain (EuclideanSpace ℝ (Fin (d - 1))))
    {k : ℕ} {σ : ℝ → ℝ} (hσ : ContDiff ℝ (k : ℕ∞) σ) (hbdd : ∃ M : ℝ, ∀ t : ℝ, |σ t| ≤ M)
    (hnc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂) : Dense (⋃ N : ℕ, wkpWidthClass hΩ p hσ N) := by
  rw [iUnion_wkpWidthClass_eq_wkpSubmodule hΩ hσ]; intro u
  have h := topologicalClosure_wkpSubmodule_eq_top_of_isLipschitzDomain hp hΩ hLip hσ hbdd hnc
  rw [← Submodule.topologicalClosure_coe, SetLike.mem_coe, h]; trivial

/-- **Hornik Sobolev universal approximation (union of positive-width classes `N ≥ 1`).** -/
theorem dense_biUnion_pos_wkpWidthClass_of_isLipschitzDomain (hp : p ≠ ⊤)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hLip : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzDomain (EuclideanSpace ℝ (Fin (d - 1))))
    {k : ℕ} {σ : ℝ → ℝ} (hσ : ContDiff ℝ (k : ℕ∞) σ) (hbdd : ∃ M : ℝ, ∀ t : ℝ, |σ t| ≤ M)
    (hnc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂) : Dense (⋃ N ≥ 1, wkpWidthClass hΩ p hσ N) := by
  rw [biUnion_pos_wkpWidthClass_eq_wkpSubmodule hΩ hσ, ← iUnion_wkpWidthClass_eq_wkpSubmodule hΩ hσ]
  exact dense_iUnion_wkpWidthClass_of_isLipschitzDomain hp hΩ hLip hσ hbdd hnc

/-- **Hornik Sobolev universal approximation (width-threshold form).** For every `u ∈ W^{k,p}(Ω)`
and `ε > 0`, width-`N` networks approximate `u` within `ε` for all `N ≥ N₀`. -/
theorem exists_width_evalWkp_sub_lt_of_isLipschitzDomain (hp : p ≠ ⊤)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hLip : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzDomain (EuclideanSpace ℝ (Fin (d - 1))))
    {k : ℕ} {σ : ℝ → ℝ} (hσ : ContDiff ℝ (k : ℕ∞) σ) (hbdd : ∃ M : ℝ, ∀ t : ℝ, |σ t| ≤ M)
    (hnc : ∃ t₁ t₂ : ℝ, σ t₁ ≠ σ t₂) (u : TauCeti.Wkp volume Ω p k) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ P : Params d N, ‖evalWkp hΩ p hσ P - u‖ < ε :=
  exists_width_evalWkp_sub_lt_of_mem_closure_smoothWkpSubmodule hΩ hσ hbdd hnc
    (by
      rw [smoothWkpSubmodule_topologicalClosure_eq_top_of_isLipschitzDomain hp hΩ hLip k]
      trivial) hε

/-- **Hornik Sobolev density specialized to `Real.tanh` (positive-width union).** -/
theorem dense_biUnion_pos_wkpWidthClass_tanh_of_isLipschitzDomain (hp : p ≠ ⊤)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hLip : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzDomain (EuclideanSpace ℝ (Fin (d - 1))))
    (k : ℕ) :
    Dense (⋃ N ≥ 1, wkpWidthClass hΩ p
      (contDiff_tanh.of_le (WithTop.coe_le_coe.mpr le_top) : ContDiff ℝ (k : ℕ∞) Real.tanh) N) :=
  dense_biUnion_pos_wkpWidthClass_of_isLipschitzDomain hp hΩ hLip
    (contDiff_tanh.of_le (WithTop.coe_le_coe.mpr le_top)) ⟨1, abs_tanh_le_one⟩
    ⟨0, 1, tanh_nonconstant⟩

/-- **Hornik Sobolev width-threshold approximation specialized to `Real.tanh`.** -/
theorem exists_width_evalWkp_tanh_sub_lt_of_isLipschitzDomain (hp : p ≠ ⊤)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hLip : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzDomain (EuclideanSpace ℝ (Fin (d - 1))))
    {k : ℕ} (u : TauCeti.Wkp volume Ω p k) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ P : Params d N,
      ‖evalWkp hΩ p
        (contDiff_tanh.of_le (WithTop.coe_le_coe.mpr le_top) : ContDiff ℝ (k : ℕ∞) Real.tanh)
        P - u‖ < ε :=
  exists_width_evalWkp_sub_lt_of_isLipschitzDomain hp hΩ hLip
    (contDiff_tanh.of_le (WithTop.coe_le_coe.mpr le_top)) ⟨1, abs_tanh_le_one⟩
    ⟨0, 1, tanh_nonconstant⟩ u hε

end HornikSobolev

/-! ### Section 5: Concrete Euclidean Lipschitz domains and positive / sharpness witnesses -/

section ConcreteDomainsAndWitnesses

/-- Every open Euclidean ball of positive radius in `EuclideanSpace ℝ (Fin (d + 1))` is a
Lipschitz domain modelled on `EuclideanSpace ℝ (Fin d)`. -/
theorem isLipschitzDomain_ball_succ {d : ℕ} (c : EuclideanSpace ℝ (Fin (d + 1)))
    {r : ℝ} (hr : 0 < r) : (ball c r).IsLipschitzDomain (EuclideanSpace ℝ (Fin d)) := by
  let e : EuclideanSpace ℝ (Fin (d + 1)) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) :=
    (euclideanConsEquiv d).toAffineIsometryEquiv
  have hball : (ball (e c) r).IsLipschitzDomain (EuclideanSpace ℝ (Fin d)) :=
    (TauCeti.isLipschitzDomainWith_ball (e c) hr (zero_lt_one' ℝ≥0)).isLipschitzDomain
  have himg : e '' ball c r = ball (e c) r := by
    ext z; simp only [mem_image, mem_ball]
    refine ⟨?_, fun hz ↦ ⟨e.symm z, ?_, e.apply_symm_apply z⟩⟩
    · rintro ⟨x, hx, rfl⟩; rwa [e.dist_map]
    · rw [← e.dist_map, e.apply_symm_apply]; exact hz
  exact (isLipschitzDomain_image_iff e).mp (himg.symm ▸ hball)

/-- In `EuclideanSpace ℝ (Fin 1)`, an open coordinate interval `(a, b)` equals the open Euclidean
ball centered at `(a + b) / 2` of radius `(b - a) / 2`. -/
theorem ball_fin1_eq_setOf_lt (a b : ℝ) :
    {x : EuclideanSpace ℝ (Fin 1) | a < x.ofLp 0 ∧ x.ofLp 0 < b} =
      ball (WithLp.toLp 2 ![(a + b) / 2]) ((b - a) / 2) := by
  ext x
  simp only [mem_ofPred_eq, mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one,
    PiLp.sub_apply, Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _), abs_lt, Matrix.cons_val_zero]
  constructor <;> intro h <;> constructor <;> linarith

/-- Every nonempty bounded open interval `{x : EuclideanSpace ℝ (Fin 1) | a < x 0 ∧ x 0 < b}`
(`a < b`) is a Lipschitz domain modelled on `EuclideanSpace ℝ (Fin 0)`. -/
theorem isLipschitzDomain_Ioo_fin1 {a b : ℝ} (hab : a < b) :
    {x : EuclideanSpace ℝ (Fin 1) | a < x.ofLp 0 ∧ x.ofLp 0 < b}.IsLipschitzDomain
      (EuclideanSpace ℝ (Fin 0)) := by
  rw [ball_fin1_eq_setOf_lt a b]; exact isLipschitzDomain_ball_succ _ (by linarith)

/-- Positive `[Nontrivial]` witness: on the open unit ball in `EuclideanSpace ℝ (Fin 2)`, shallow
`Real.tanh` networks approximate `x ↦ x.ofLp 0` in `W^{1,2}(B(0, 1))` within `1 / 10`. -/
theorem witness_tanh_approx_wkp_ball_fin2 :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    let hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) := isBounded_ball
    let u : TauCeti.Wkp volume Ω 2 1 :=
      ofContDiffWkp hΩ 2 ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.of_le
        (WithTop.coe_le_coe.mpr le_top) : ContDiff ℝ (1 : ℕ∞) _)
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ P : Params 2 N,
      ‖evalWkp hΩ 2
        (contDiff_tanh.of_le (WithTop.coe_le_coe.mpr le_top) : ContDiff ℝ (1 : ℕ∞) Real.tanh)
        P - u‖ < 1 / 10 := by
  intro Ω hΩ u
  exact exists_width_evalWkp_tanh_sub_lt_of_isLipschitzDomain (p := 2) ENNReal.ofNat_ne_top
    hΩ (isLipschitzDomain_ball_succ (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one) u (by norm_num)

/-- Sharpness witness for non-constancy: on the open unit ball in `EuclideanSpace ℝ (Fin 1)`,
shallow networks with constant activation `fun _ ↦ c` are not dense in `W^{1,2}(B(0, 1))`. -/
theorem witness_const_activation_not_dense_wkp_ball_fin1 (c : ℝ) :
    let Ω : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨ball 0 1, isOpen_ball⟩
    let hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1))) := isBounded_ball
    ¬ Dense (⋃ N : ℕ, wkpWidthClass hΩ 2
      (contDiff_const : ContDiff ℝ (1 : ℕ∞) (fun _ : ℝ ↦ c)) N) := by
  intro Ω hΩ hdense
  have hσ : ContDiff ℝ (1 : ℕ∞) (fun _ : ℝ ↦ c) := contDiff_const
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x.ofLp 0
  have hf : ContDiff ℝ (1 : ℕ∞) f :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.of_le (WithTop.coe_le_coe.mpr le_top)
  let u : TauCeti.Wkp volume Ω 2 1 := ofContDiffWkp hΩ 2 hf
  have hgu_ae : (TauCeti.Wkp.iteratedGradient 0 u :
        EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))] gradient f := by
    simpa only [TauCeti.iteratedGradientChain_zero] using
      TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 0 u hf.contDiffOn
        (ofContDiffWkp_value_ae hΩ hf)
  have hgu_pos : 0 < ‖TauCeti.Wkp.iteratedGradient 0 u‖ := by
    rw [norm_pos_iff]; intro hzero
    have hae0 : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1))), gradient f x = 0 := by
      filter_upwards [hgu_ae, Lp.coeFn_zero (EuclideanSpace ℝ (Fin 1)) 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1))))] with x h1 h2
      rw [hzero] at h1; exact h1.symm.trans h2
    have : NeZero (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨fun h0 ↦
      (isOpen_ball.measure_pos volume (nonempty_ball.mpr zero_lt_one)).ne' (by
        simpa [Ω, Measure.restrict_apply_univ] using congrArg (fun μ : Measure _ ↦ μ univ) h0)⟩
    obtain ⟨x, hgx⟩ := hae0.exists
    have hd : HasGradientAt f (WithLp.toLp 2 ![1]) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have heq : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (WithLp.toLp 2 ![1]) =
          EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) := by
        ext y; rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
        simp [Matrix.vecHead]
      exact heq ▸ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
    rw [hd.gradient] at hgx
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hgx; norm_num at h0
  obtain ⟨v, hv, hdist⟩ := Metric.mem_closure_iff.mp (hdense u)
    ‖TauCeti.Wkp.iteratedGradient 0 u‖ hgu_pos
  rcases mem_iUnion.mp hv with ⟨N, P, rfl⟩
  have hconst : eval (fun _ ↦ c) P = fun _ ↦ (∑ i : Fin N, P.weights i * c) := by
    funext x; simp [eval_def, ridgeAtom_def]
  have hgv0 : TauCeti.Wkp.iteratedGradient 0 (evalWkp hΩ 2 hσ P) = 0 := by
    refine Lp.ext (Filter.EventuallyEq.trans ?_
      (Lp.coeFn_zero _ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1))))).symm)
    filter_upwards [TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 0 (evalWkp hΩ 2 hσ P)
      (contDiff_eval hσ P).contDiffOn (evalWkp_value_ae hΩ hσ P)] with x hx
    rw [hx, TauCeti.iteratedGradientChain_zero, hconst]; simp [gradient]
  have hle : ‖TauCeti.Wkp.iteratedGradient 0 u‖ ≤ ‖u - evalWkp hΩ 2 hσ P‖ := by
    have hsub : TauCeti.Wkp.iteratedGradient 0 (u - evalWkp hΩ 2 hσ P) =
        TauCeti.Wkp.iteratedGradient 0 u := by
      rw [← TauCeti.Wkp.iteratedGradientL_apply, map_sub,
        TauCeti.Wkp.iteratedGradientL_apply, TauCeti.Wkp.iteratedGradientL_apply, hgv0, sub_zero]
    rw [← hsub]; exact TauCeti.Wkp.norm_iteratedGradient_le 0 (u - evalWkp hΩ 2 hσ P)
  rw [dist_eq_norm] at hdist; linarith

end ConcreteDomainsAndWitnesses

end ShallowNetwork
