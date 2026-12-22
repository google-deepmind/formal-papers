module

public import PaperLib.Geometry.Hyperbolic.HyperboloidExpLog
public import PaperLib.Geometry.Hyperbolic.MobiusGyrovector

/-!
# Lorentz Parallel Transport, Weighted Centroids, and Stereographic Isometries

Intrinsic closed-form Lorentzian parallel transport along geodesics on
`HyperboloidSpace E` and `PaperLib.ScaledHyperboloid E r`, weighted Lorentzian centroids
(Fréchet–cosh means) with exact optimality and uniqueness, the radius-`r` stereographic isometry
onto `Metric.ball (0 : E) r`, and the zero-curvature flatness limits (`r → ∞`) on
`PaperLib.PoincareBall` over any real inner product space `E`.

## Main definitions

- `PaperLib.HyperboloidSpace.parallelTransport`,
  `PaperLib.HyperboloidSpace.parallelTransportEquiv`:
  unit-curvature Lorentz parallel transport along geodesics and its mutual-inverse linear
  equivalence on `HyperboloidSpace E`.
- `PaperLib.ScaledHyperboloid.parallelTransport`,
  `PaperLib.ScaledHyperboloid.parallelTransportEquiv`:
  arbitrary-radius `r > 0` (curvature `-1 / r ^ 2`) Lorentz parallel transport and linear
  equivalence on `PaperLib.ScaledHyperboloid E r`.
- `PaperLib.HyperboloidSpace.lorentzCentroid`, `PaperLib.ScaledHyperboloid.lorentzCentroid`:
  weighted Lorentzian centroids (Fréchet–cosh means) on unit and scaled hyperboloids.
- `PaperLib.ScaledHyperboloid.toPoincare`, `PaperLib.ScaledHyperboloid.ofPoincare`,
  `PaperLib.ScaledHyperboloid.poincareEquiv`:
  radius-`r` hyperboloid–Poincaré stereographic projection, inverse, and equivalence onto
  `Metric.ball (0 : E) r`.

## Main results

- `PaperLib.HyperboloidSpace.one_sub_lorentzForm_pos`,
  `PaperLib.HyperboloidSpace.val_parallelTransport`,
  `PaperLib.HyperboloidSpace.lorentzForm_parallelTransport`,
  `PaperLib.HyperboloidSpace.tangentNorm_parallelTransport`,
  `PaperLib.HyperboloidSpace.lorentzIsometry_parallelTransport`:
  positivity of the transport denominator, ambient formula, Lorentzian bilinear-form and
  tangent-norm preservation, and equivariance under orthochronous Lorentz transformations.
- `PaperLib.ScaledHyperboloid.sq_sub_lorentzForm_pos`,
  `PaperLib.ScaledHyperboloid.lorentzForm_parallelTransport`,
  `PaperLib.ScaledHyperboloid.tangentNorm_parallelTransport`:
  scaled transport denominator positivity and Lorentzian isometry API.
- `PaperLib.HyperboloidSpace.sum_smul_mem_futureCone`,
  `PaperLib.HyperboloidSpace.lorentzIsometry_lorentzCentroid`,
  `PaperLib.HyperboloidSpace.sum_mul_cosh_dist_lorentzCentroid_le`,
  `PaperLib.HyperboloidSpace.sum_mul_cosh_dist_eq_lorentzCentroid_iff`,
  `PaperLib.ScaledHyperboloid.sum_mul_cosh_lorentzDist_lorentzCentroid_le`,
  `PaperLib.ScaledHyperboloid.sum_mul_cosh_lorentzDist_eq_lorentzCentroid_iff`:
  future-cone membership, Lorentz equivariance, and global Fréchet–cosh optimality with unique
  minimizer characterization on unit and scaled hyperboloids.
- `PaperLib.ScaledHyperboloid.poincareDistR_toPoincare`,
  `PaperLib.ScaledHyperboloid.lorentzDist_ofPoincare`,
  `PaperLib.PoincareBall.tendsto_conformalFactorR_atTop`,
  `PaperLib.PoincareBall.tendsto_mobiusAddR_atTop`,
  `PaperLib.PoincareBall.tendsto_poincareDistR_atTop`:
  exact radius-`r` stereographic metric isometry and zero-curvature flatness limits as `r → ∞`.

## References

- J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, Springer, 2006,
  DOI `10.1007/978-0-387-47322-2`.
- M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer, 1999,
  DOI `10.1007/978-3-662-12494-9`.
- A. A. Ungar, *Analytic Hyperbolic Geometry and Albert Einstein's Special Theory of Relativity*,
  World Scientific, 2008, DOI `10.1142/9789812772305`.
- M. Nickel and D. Kiela, *Learning Continuous Hierarchies in the Lorentz Model of Hyperbolic
  Geometry*, ICML 2018, `arXiv:1806.03417`.
* Sarang Patil, Zeyong Zhang, Yiran Huang, Tengfei Ma, Mengjia Xu, *Hyperbolic Large Language
  Models*, arXiv:2509.05757 (2025) (source licensed under CC BY 4.0).
-/

public section
open PaperLib.Geometry.Hyperbolic

open Set
open TauCeti
open Metric hiding PoincareBall
open scoped InnerProductSpace

namespace PaperLib

/-! ### Private ambient Lorentz parallel-transport and cone helpers -/

section AmbientHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma lorentzForm_transport_right {c : ℝ} {P Q : ℝ × E}
    (hQQ : lorentzForm Q Q = -c) (hc : c - lorentzForm P Q ≠ 0) (V : ℝ × E) :
    lorentzForm Q (V + (lorentzForm Q V / (c - lorentzForm P Q)) • (P + Q)) = 0 := by
  rw [map_add, map_smul, smul_eq_mul, map_add, hQQ, lorentzForm_comm Q P]
  field_simp [hc]; ring

private lemma lorentzForm_transport_left {c : ℝ} {P Q : ℝ × E}
    (hPP : lorentzForm P P = -c) (hc : c - lorentzForm P Q ≠ 0) {V : ℝ × E}
    (hPV : lorentzForm P V = 0) :
    lorentzForm P (V + (lorentzForm Q V / (c - lorentzForm P Q)) • (P + Q)) =
      -lorentzForm Q V := by
  rw [map_add, map_smul, smul_eq_mul, map_add, hPP, hPV, zero_add]
  field_simp [hc]; ring

private lemma lorentzTransport_cancel {c : ℝ} {P Q : ℝ × E}
    (hPP : lorentzForm P P = -c) (hc : c - lorentzForm P Q ≠ 0) {V : ℝ × E}
    (hPV : lorentzForm P V = 0) :
    (V + (lorentzForm Q V / (c - lorentzForm P Q)) • (P + Q)) +
        (lorentzForm P (V + (lorentzForm Q V / (c - lorentzForm P Q)) • (P + Q)) /
          (c - lorentzForm Q P)) • (Q + P) = V := by
  rw [lorentzForm_transport_left hPP hc hPV, lorentzForm_comm Q P, add_comm Q P, neg_div,
    neg_smul, add_neg_cancel_right]

private lemma lorentzForm_lorentzTransport {c : ℝ} {P Q : ℝ × E}
    (hPP : lorentzForm P P = -c) (hQQ : lorentzForm Q Q = -c) (hc : c - lorentzForm P Q ≠ 0)
    {U V : ℝ × E} (hPU : lorentzForm P U = 0) (hPV : lorentzForm P V = 0) :
    lorentzForm (U + (lorentzForm Q U / (c - lorentzForm P Q)) • (P + Q))
        (V + (lorentzForm Q V / (c - lorentzForm P Q)) • (P + Q)) =
      lorentzForm U V := by
  have hUP : lorentzForm U P = 0 := by rw [lorentzForm_comm, hPU]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hPP, hQQ, hPV, hUP,
    lorentzForm_comm Q P, lorentzForm_comm U Q, zero_add]
  field_simp [hc]; ring

private lemma sum_smul_mem_futureCone_aux {ι : Type*} {s : Finset ι} {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hne : ∃ i ∈ s, 0 < w i) {v : ι → ℝ × E}
    (hv : ∀ i ∈ s, v i ∈ futureCone E) :
    (∑ i ∈ s, w i • v i) ∈ futureCone E := by
  rw [TauCeti.mem_futureCone, Prod.snd_sum, Prod.fst_sum]
  simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
  have h1 : ‖∑ i ∈ s, w i • (v i).2‖ ≤ ∑ i ∈ s, w i * ‖(v i).2‖ := by
    refine (norm_sum_le s (fun i ↦ w i • (v i).2)).trans_eq ?_
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw i hi)]
  have h2 : ∑ i ∈ s, w i * ‖(v i).2‖ < ∑ i ∈ s, w i * (v i).1 := by
    obtain ⟨i₀, hi₀, hw₀⟩ := hne
    refine Finset.sum_lt_sum (fun i hi ↦ ?_) ⟨i₀, hi₀, ?_⟩
    · exact mul_le_mul_of_nonneg_left (TauCeti.mem_futureCone.mp (hv i hi)).le (hw i hi)
    · exact mul_lt_mul_of_pos_left (TauCeti.mem_futureCone.mp (hv i₀ hi₀)) hw₀
  exact h1.trans_lt h2

end AmbientHelpers

/-! ### Unit-curvature Lorentz parallel transport -/

namespace HyperboloidSpace

section ParallelTransport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On `HyperboloidSpace E`, `1 - lorentzForm p q` is strictly positive because
`lorentzForm p q = -Real.cosh (dist p q) ≤ -1`. -/
theorem one_sub_lorentzForm_pos (p q : HyperboloidSpace E) :
    0 < 1 - lorentzForm (p.toHyperboloid : ℝ × E) q.toHyperboloid := by
  linarith [Real.one_le_cosh (dist p q), HyperboloidSpace.cosh_dist p q]

/-- **Unit-curvature Lorentz parallel transport**
`Hyperboloid.tangent p.toHyperboloid →ₗ[ℝ] Hyperboloid.tangent q.toHyperboloid` along the geodesic
from `p` to `q`, sending `v` to `v + (lorentzForm q v / (1 - lorentzForm p q)) • (p + q)`. -/
noncomputable def parallelTransport (p q : HyperboloidSpace E) :
    Hyperboloid.tangent p.toHyperboloid →ₗ[ℝ] Hyperboloid.tangent q.toHyperboloid where
  toFun v :=
    ⟨(v : ℝ × E) +
        (lorentzForm (q.toHyperboloid : ℝ × E) v /
          (1 - lorentzForm (p.toHyperboloid : ℝ × E) q.toHyperboloid)) •
          ((p.toHyperboloid : ℝ × E) + q.toHyperboloid), by
      have hzero := lorentzForm_transport_right
        (HyperboloidSpace.lorentzForm_self_eq_neg_one q)
        (one_sub_lorentzForm_pos p q).ne' (v : ℝ × E)
      rw [Hyperboloid.mem_tangent]
      rw [lorentzForm_apply, sub_eq_zero] at hzero; exact hzero⟩
  map_add' u v := by
    apply Subtype.ext
    simp only [Submodule.coe_add, map_add, add_div, add_smul]; abel
  map_smul' c v := by
    apply Subtype.ext
    simp only [Submodule.coe_smul_of_tower, map_smul, smul_eq_mul, mul_div_assoc, smul_add,
      smul_smul, RingHom.id_apply]

/-- Definitional unfolding of `PaperLib.HyperboloidSpace.parallelTransport`. -/
lemma parallelTransport_def (p q : HyperboloidSpace E)
    (v : Hyperboloid.tangent p.toHyperboloid) :
    parallelTransport p q v =
      ⟨(v : ℝ × E) +
          (lorentzForm (q.toHyperboloid : ℝ × E) v /
            (1 - lorentzForm (p.toHyperboloid : ℝ × E) q.toHyperboloid)) •
            ((p.toHyperboloid : ℝ × E) + q.toHyperboloid), by
        have hzero := lorentzForm_transport_right
          (HyperboloidSpace.lorentzForm_self_eq_neg_one q)
          (one_sub_lorentzForm_pos p q).ne' (v : ℝ × E)
        rw [Hyperboloid.mem_tangent]
        rw [lorentzForm_apply, sub_eq_zero] at hzero; exact hzero⟩ := by
  rw [parallelTransport]; rfl

/-- Closed-form ambient formula for `PaperLib.HyperboloidSpace.parallelTransport`. -/
theorem val_parallelTransport (p q : HyperboloidSpace E)
    (v : Hyperboloid.tangent p.toHyperboloid) :
    ((parallelTransport p q v : Hyperboloid.tangent q.toHyperboloid) : ℝ × E) =
      (v : ℝ × E) +
        (lorentzForm (q.toHyperboloid : ℝ × E) v /
          (1 - lorentzForm (p.toHyperboloid : ℝ × E) q.toHyperboloid)) •
          ((p.toHyperboloid : ℝ × E) + q.toHyperboloid) := by rfl

@[simp, grind =]
theorem parallelTransport_self (p : HyperboloidSpace E)
    (v : Hyperboloid.tangent p.toHyperboloid) : parallelTransport p p v = v := by
  apply Subtype.ext
  rw [val_parallelTransport, Hyperboloid.lorentzForm_eq_zero_of_mem_tangent p.toHyperboloid
      v.property,
    zero_div, zero_smul, add_zero]

@[simp, grind =]
theorem parallelTransport_comp_cancel (p q : HyperboloidSpace E)
    (v : Hyperboloid.tangent p.toHyperboloid) :
    parallelTransport q p (parallelTransport p q v) = v := by
  apply Subtype.ext
  rw [val_parallelTransport, val_parallelTransport]
  exact lorentzTransport_cancel (HyperboloidSpace.lorentzForm_self_eq_neg_one p)
    (one_sub_lorentzForm_pos p q).ne'
    (Hyperboloid.lorentzForm_eq_zero_of_mem_tangent p.toHyperboloid v.property)

/-- Lorentz parallel transport as a linear equivalence
`Hyperboloid.tangent p.toHyperboloid ≃ₗ[ℝ] Hyperboloid.tangent q.toHyperboloid` with inverse
`parallelTransport q p`. -/
noncomputable def parallelTransportEquiv (p q : HyperboloidSpace E) :
    Hyperboloid.tangent p.toHyperboloid ≃ₗ[ℝ] Hyperboloid.tangent q.toHyperboloid where
  toFun := parallelTransport p q
  invFun := parallelTransport q p
  left_inv := parallelTransport_comp_cancel p q
  right_inv := parallelTransport_comp_cancel q p
  map_add' := (parallelTransport p q).map_add
  map_smul' := (parallelTransport p q).map_smul

@[simp, grind =]
theorem parallelTransportEquiv_apply (p q : HyperboloidSpace E)
    (v : Hyperboloid.tangent p.toHyperboloid) :
    parallelTransportEquiv p q v = parallelTransport p q v := by rfl

@[simp, grind =]
theorem parallelTransportEquiv_symm_apply (p q : HyperboloidSpace E)
    (w : Hyperboloid.tangent q.toHyperboloid) :
    (parallelTransportEquiv p q).symm w = parallelTransport q p w := by rfl

/-- Unit-curvature Lorentz parallel transport preserves the Lorentz bilinear pairing on tangent
spaces. -/
theorem lorentzForm_parallelTransport (p q : HyperboloidSpace E)
    (u v : Hyperboloid.tangent p.toHyperboloid) :
    lorentzForm ((parallelTransport p q u : Hyperboloid.tangent q.toHyperboloid) : ℝ × E)
        (parallelTransport p q v : Hyperboloid.tangent q.toHyperboloid) =
      lorentzForm (u : ℝ × E) v := by
  rw [val_parallelTransport, val_parallelTransport]
  exact lorentzForm_lorentzTransport (HyperboloidSpace.lorentzForm_self_eq_neg_one p)
    (HyperboloidSpace.lorentzForm_self_eq_neg_one q) (one_sub_lorentzForm_pos p q).ne'
    (Hyperboloid.lorentzForm_eq_zero_of_mem_tangent p.toHyperboloid u.property)
    (Hyperboloid.lorentzForm_eq_zero_of_mem_tangent p.toHyperboloid v.property)

/-- Unit-curvature Lorentz parallel transport preserves `PaperLib.HyperboloidSpace.tangentNorm`. -/
@[simp, grind =]
theorem tangentNorm_parallelTransport (p q : HyperboloidSpace E)
    (v : Hyperboloid.tangent p.toHyperboloid) :
    tangentNorm q (parallelTransport p q v) = tangentNorm p v := by
  rw [tangentNorm_def, tangentNorm_def, lorentzForm_parallelTransport]

/-- Equivariance of `PaperLib.HyperboloidSpace.parallelTransport` under
`HyperboloidSpace.lorentzIsometry`. -/
theorem lorentzIsometry_parallelTransport {L : (ℝ × E) →L[ℝ] ℝ × E}
    (hq : ∀ u, minkowskiNormSq (L u) = minkowskiNormSq u)
    (hL : MapsTo L (futureCone E) (futureCone E)) (p q : HyperboloidSpace E)
    (v : Hyperboloid.tangent p.toHyperboloid) :
    (⟨L ((parallelTransport p q v : Hyperboloid.tangent q.toHyperboloid) : ℝ × E),
        lorentzMap_mem_tangent hq hL q (parallelTransport p q v)⟩ :
        Hyperboloid.tangent
          (HyperboloidSpace.lorentzIsometry hq hL q).toHyperboloid) =
      parallelTransport (HyperboloidSpace.lorentzIsometry hq hL p)
        (HyperboloidSpace.lorentzIsometry hq hL q)
        ⟨L (v : ℝ × E), lorentzMap_mem_tangent hq hL p v⟩ := by
  apply Subtype.ext
  change L ((parallelTransport p q v : Hyperboloid.tangent q.toHyperboloid) : ℝ × E) =
    ((parallelTransport (HyperboloidSpace.lorentzIsometry hq hL p)
        (HyperboloidSpace.lorentzIsometry hq hL q)
        ⟨L (v : ℝ × E), lorentzMap_mem_tangent hq hL p v⟩ :
        Hyperboloid.tangent
          (HyperboloidSpace.lorentzIsometry hq hL q).toHyperboloid) : ℝ × E)
  rw [val_parallelTransport, val_parallelTransport,
    HyperboloidSpace.val_lorentzIsometry, HyperboloidSpace.val_lorentzIsometry,
    Hyperboloid.lorentzForm_map_eq hq, Hyperboloid.lorentzForm_map_eq hq, map_add, map_smul,
    map_add]

end ParallelTransport

/-! ### Weighted Lorentzian centroid on `HyperboloidSpace` -/

section Centroid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Any nonnegatively weighted sum of points of `HyperboloidSpace E` with at least one
strictly positive weight lies in `TauCeti.futureCone E`. -/
theorem sum_smul_mem_futureCone {ι : Type*} {s : Finset ι} {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hne : ∃ i ∈ s, 0 < w i) (p : ι → HyperboloidSpace E) :
    (∑ i ∈ s, w i • ((p i).toHyperboloid : ℝ × E)) ∈ futureCone E :=
  sum_smul_mem_futureCone_aux hw hne
    (fun i _ ↦ HyperboloidSpace.mem_futureCone (p i))

/-- The **weighted Lorentzian centroid** (Fréchet–cosh mean) of a finite family of points on
`HyperboloidSpace E`, defined as `hyperboloidNormalize (∑ i ∈ s, w i • p i)`. -/
noncomputable def lorentzCentroid {ι : Type*} {s : Finset ι} {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hne : ∃ i ∈ s, 0 < w i)
    (p : ι → HyperboloidSpace E) : HyperboloidSpace E :=
  HyperboloidSpace.ofHyperboloid
    ⟨hyperboloidNormalize (∑ i ∈ s, w i • ((p i).toHyperboloid : ℝ × E)),
      hyperboloidNormalize_mem (sum_smul_mem_futureCone hw hne p)⟩

/-- Definitional unfolding of `PaperLib.HyperboloidSpace.lorentzCentroid`. -/
lemma lorentzCentroid_def {ι : Type*} {s : Finset ι} {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hne : ∃ i ∈ s, 0 < w i)
    (p : ι → HyperboloidSpace E) :
    lorentzCentroid hw hne p =
      HyperboloidSpace.ofHyperboloid
        ⟨hyperboloidNormalize (∑ i ∈ s, w i • ((p i).toHyperboloid : ℝ × E)),
          hyperboloidNormalize_mem (sum_smul_mem_futureCone hw hne p)⟩ := by
  rw [lorentzCentroid]

/-- Ambient formula for `PaperLib.HyperboloidSpace.lorentzCentroid`. -/
theorem val_lorentzCentroid {ι : Type*} {s : Finset ι} {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hne : ∃ i ∈ s, 0 < w i)
    (p : ι → HyperboloidSpace E) :
    ((lorentzCentroid hw hne p).toHyperboloid : ℝ × E) =
      hyperboloidNormalize (∑ i ∈ s, w i • ((p i).toHyperboloid : ℝ × E)) := by
  rfl

/-- Equivariance of `PaperLib.HyperboloidSpace.lorentzCentroid` under
`HyperboloidSpace.lorentzIsometry`. -/
theorem lorentzIsometry_lorentzCentroid {L : (ℝ × E) →L[ℝ] ℝ × E}
    (hq : ∀ u, minkowskiNormSq (L u) = minkowskiNormSq u)
    (hL : MapsTo L (futureCone E) (futureCone E)) {ι : Type*} {s : Finset ι} {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hne : ∃ i ∈ s, 0 < w i) (p : ι → HyperboloidSpace E) :
    HyperboloidSpace.lorentzIsometry hq hL (lorentzCentroid hw hne p) =
      lorentzCentroid hw hne (fun i ↦ HyperboloidSpace.lorentzIsometry hq hL (p i)) := by
  apply HyperboloidSpace.ext
  rw [HyperboloidSpace.val_lorentzIsometry, val_lorentzCentroid, val_lorentzCentroid,
    ← hyperboloidNormalize_map hq, map_sum]
  refine congrArg hyperboloidNormalize (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [map_smul, HyperboloidSpace.val_lorentzIsometry]

/-- Exact linear-functional representation of the weighted Fréchet–cosh objective on
`HyperboloidSpace E`. -/
theorem sum_mul_cosh_dist_eq {ι : Type*} {s : Finset ι} {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hne : ∃ i ∈ s, 0 < w i)
    (p : ι → HyperboloidSpace E) (q : HyperboloidSpace E) :
    ∑ i ∈ s, w i * Real.cosh (dist q (p i)) =
      Real.sqrt (minkowskiNormSq (∑ i ∈ s, w i • ((p i).toHyperboloid : ℝ × E))) *
        Real.cosh (dist q (lorentzCentroid hw hne p)) := by
  let S : ℝ × E := ∑ i ∈ s, w i • ((p i).toHyperboloid : ℝ × E)
  let c := lorentzCentroid hw hne p
  have hS_pos : 0 < minkowskiNormSq S := minkowskiNormSq_pos (sum_smul_mem_futureCone hw hne p)
  have hsqrt_pos : 0 < Real.sqrt (minkowskiNormSq S) := Real.sqrt_pos.mpr hS_pos
  have hS_eq : S = Real.sqrt (minkowskiNormSq S) • (c.toHyperboloid : ℝ × E) := by
    rw [show c = lorentzCentroid hw hne p from rfl, val_lorentzCentroid, hyperboloidNormalize_def,
      smul_smul, mul_inv_cancel₀ hsqrt_pos.ne', one_smul]
  calc
    ∑ i ∈ s, w i * Real.cosh (dist q (p i))
        = ∑ i ∈ s, -(w i * lorentzForm (q.toHyperboloid : ℝ × E) (p i).toHyperboloid) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [HyperboloidSpace.cosh_dist, mul_neg]
    _ = -lorentzForm (q.toHyperboloid : ℝ × E) S := by
          rw [map_sum, Finset.sum_neg_distrib]
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
    _ = -lorentzForm (q.toHyperboloid : ℝ × E)
          (Real.sqrt (minkowskiNormSq S) • (c.toHyperboloid : ℝ × E)) := by rw [← hS_eq]
    _ = Real.sqrt (minkowskiNormSq S) * Real.cosh (dist q c) := by
          rw [map_smul, smul_eq_mul, HyperboloidSpace.cosh_dist]; ring

/-- Global **Fréchet–cosh optimality** of `PaperLib.HyperboloidSpace.lorentzCentroid`. -/
theorem sum_mul_cosh_dist_lorentzCentroid_le {ι : Type*} {s : Finset ι} {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hne : ∃ i ∈ s, 0 < w i)
    (p : ι → HyperboloidSpace E) (q : HyperboloidSpace E) :
    ∑ i ∈ s, w i * Real.cosh (dist (lorentzCentroid hw hne p) (p i)) ≤
      ∑ i ∈ s, w i * Real.cosh (dist q (p i)) := by
  rw [sum_mul_cosh_dist_eq hw hne p, sum_mul_cosh_dist_eq hw hne p, dist_self, Real.cosh_zero,
    mul_one]
  exact le_mul_of_one_le_right (Real.sqrt_nonneg _) (Real.one_le_cosh _)

/-- The weighted Fréchet–cosh objective on `HyperboloidSpace E` attains its global
minimum at `q` if and only if `q = lorentzCentroid hw hne p`. -/
theorem sum_mul_cosh_dist_eq_lorentzCentroid_iff {ι : Type*} {s : Finset ι} {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hne : ∃ i ∈ s, 0 < w i)
    (p : ι → HyperboloidSpace E) (q : HyperboloidSpace E) :
    ∑ i ∈ s, w i * Real.cosh (dist q (p i)) =
        ∑ i ∈ s, w i * Real.cosh (dist (lorentzCentroid hw hne p) (p i)) ↔
      q = lorentzCentroid hw hne p := by
  have hm_pos :
      0 < Real.sqrt (minkowskiNormSq (∑ i ∈ s, w i • ((p i).toHyperboloid : ℝ × E))) :=
    Real.sqrt_pos.mpr (minkowskiNormSq_pos (sum_smul_mem_futureCone hw hne p))
  rw [sum_mul_cosh_dist_eq hw hne p, sum_mul_cosh_dist_eq hw hne p, dist_self, Real.cosh_zero,
    mul_one, mul_eq_left₀ hm_pos.ne']
  refine ⟨fun h ↦ eq_of_dist_eq_zero ?_, fun h ↦ by subst h; simp⟩
  have ha := congrArg Real.arcosh h
  rw [Real.arcosh_cosh dist_nonneg, ← Real.cosh_zero, Real.arcosh_cosh le_rfl] at ha
  exact ha

end Centroid

end HyperboloidSpace

/-! ### Radius-`r` Lorentz parallel transport, centroid, and stereographic isometry -/

namespace ScaledHyperboloid

section ScaledParallelTransport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For `0 < r` and `x y : ScaledHyperboloid E r`, `r ^ 2 - lorentzForm x y` is strictly
positive. -/
theorem sq_sub_lorentzForm_pos {r : ℝ} (hr : 0 < r) (x y : ScaledHyperboloid E r) :
    0 < r ^ 2 - lorentzForm (x : ℝ × E) y := by
  linarith [lorentzForm_le_neg_sq hr x y, sq_pos_of_pos hr]

/-- **Radius-`r` Lorentz parallel transport** `tangent x →ₗ[ℝ] tangent y` along the unique
geodesic joining `x` and `y` on `PaperLib.ScaledHyperboloid E r`, sending `v` to
`v + (lorentzForm y v / (r ^ 2 - lorentzForm x y)) • (x + y)`. -/
noncomputable def parallelTransport {r : ℝ} (hr : 0 < r) (x y : ScaledHyperboloid E r) :
    tangent x →ₗ[ℝ] tangent y where
  toFun v :=
    ⟨(v : ℝ × E) +
        (lorentzForm (y : ℝ × E) v / (r ^ 2 - lorentzForm (x : ℝ × E) y)) •
          ((x : ℝ × E) + y), by
      have hzero := lorentzForm_transport_right
        (lorentzForm_self_eq y) (sq_sub_lorentzForm_pos hr x y).ne' (v : ℝ × E)
      rw [mem_tangent]
      rw [lorentzForm_apply, sub_eq_zero] at hzero; exact hzero⟩
  map_add' u v := by
    apply Subtype.ext
    simp only [Submodule.coe_add, map_add, add_div, add_smul]; abel
  map_smul' c v := by
    apply Subtype.ext
    simp only [Submodule.coe_smul_of_tower, map_smul, smul_eq_mul, mul_div_assoc, smul_add,
      smul_smul, RingHom.id_apply]

/-- Definitional unfolding of `PaperLib.ScaledHyperboloid.parallelTransport`. -/
lemma parallelTransport_def {r : ℝ} (hr : 0 < r) (x y : ScaledHyperboloid E r)
    (v : tangent x) :
    parallelTransport hr x y v =
      ⟨(v : ℝ × E) +
          (lorentzForm (y : ℝ × E) v / (r ^ 2 - lorentzForm (x : ℝ × E) y)) •
            ((x : ℝ × E) + y), by
        have hzero := lorentzForm_transport_right
          (lorentzForm_self_eq y) (sq_sub_lorentzForm_pos hr x y).ne' (v : ℝ × E)
        rw [mem_tangent]
        rw [lorentzForm_apply, sub_eq_zero] at hzero; exact hzero⟩ := by
  rw [parallelTransport]; rfl

/-- Closed-form ambient formula for `PaperLib.ScaledHyperboloid.parallelTransport`. -/
theorem val_parallelTransport {r : ℝ} (hr : 0 < r) (x y : ScaledHyperboloid E r)
    (v : tangent x) :
    ((parallelTransport hr x y v : tangent y) : ℝ × E) =
      (v : ℝ × E) +
        (lorentzForm (y : ℝ × E) v / (r ^ 2 - lorentzForm (x : ℝ × E) y)) •
          ((x : ℝ × E) + y) := by rfl

@[simp, grind =]
theorem parallelTransport_self {r : ℝ} (hr : 0 < r) (x : ScaledHyperboloid E r)
    (v : tangent x) : parallelTransport hr x x v = v := by
  apply Subtype.ext
  rw [val_parallelTransport, lorentzForm_eq_zero_of_mem_tangent v.property, zero_div, zero_smul,
    add_zero]

@[simp, grind =]
theorem parallelTransport_comp_cancel {r : ℝ} (hr : 0 < r) (x y : ScaledHyperboloid E r)
    (v : tangent x) :
    parallelTransport hr y x (parallelTransport hr x y v) = v := by
  apply Subtype.ext
  rw [val_parallelTransport, val_parallelTransport]
  exact lorentzTransport_cancel (lorentzForm_self_eq x) (sq_sub_lorentzForm_pos hr x y).ne'
    (lorentzForm_eq_zero_of_mem_tangent v.property)

/-- Radius-`r` Lorentz parallel transport as a linear equivalence `tangent x ≃ₗ[ℝ] tangent y`
with inverse `parallelTransport hr y x`. -/
noncomputable def parallelTransportEquiv {r : ℝ} (hr : 0 < r) (x y : ScaledHyperboloid E r) :
    tangent x ≃ₗ[ℝ] tangent y where
  toFun := parallelTransport hr x y
  invFun := parallelTransport hr y x
  left_inv := parallelTransport_comp_cancel hr x y
  right_inv := parallelTransport_comp_cancel hr y x
  map_add' := (parallelTransport hr x y).map_add
  map_smul' := (parallelTransport hr x y).map_smul

@[simp, grind =]
theorem parallelTransportEquiv_apply {r : ℝ} (hr : 0 < r) (x y : ScaledHyperboloid E r)
    (v : tangent x) :
    parallelTransportEquiv hr x y v = parallelTransport hr x y v := by rfl

@[simp, grind =]
theorem parallelTransportEquiv_symm_apply {r : ℝ} (hr : 0 < r) (x y : ScaledHyperboloid E r)
    (w : tangent y) :
    (parallelTransportEquiv hr x y).symm w = parallelTransport hr y x w := by rfl

/-- Radius-`r` Lorentz parallel transport preserves the Lorentz bilinear form on tangent spaces. -/
theorem lorentzForm_parallelTransport {r : ℝ} (hr : 0 < r) (x y : ScaledHyperboloid E r)
    (u v : tangent x) :
    lorentzForm ((parallelTransport hr x y u : tangent y) : ℝ × E)
        (parallelTransport hr x y v : tangent y) =
      lorentzForm (u : ℝ × E) v := by
  rw [val_parallelTransport, val_parallelTransport]
  exact lorentzForm_lorentzTransport (lorentzForm_self_eq x) (lorentzForm_self_eq y)
    (sq_sub_lorentzForm_pos hr x y).ne'
    (lorentzForm_eq_zero_of_mem_tangent u.property) (lorentzForm_eq_zero_of_mem_tangent v.property)

/-- Radius-`r` Lorentz parallel transport preserves `PaperLib.ScaledHyperboloid.tangentNorm`. -/
@[simp, grind =]
theorem tangentNorm_parallelTransport {r : ℝ} (hr : 0 < r) (x y : ScaledHyperboloid E r)
    (v : tangent x) :
    tangentNorm y (parallelTransport hr x y v) = tangentNorm x v := by
  rw [tangentNorm_def, tangentNorm_def, lorentzForm_parallelTransport]

end ScaledParallelTransport

section ScaledBasic

variable {E : Type*} [NormedAddCommGroup E]

/-- For `0 < r`, every point of `PaperLib.ScaledHyperboloid E r` lies in `TauCeti.futureCone E`. -/
theorem mem_futureCone {r : ℝ} (hr : 0 < r) (x : ScaledHyperboloid E r) :
    (x : ℝ × E) ∈ futureCone E := by
  have hx := mem_scaledHyperboloid.mp x.property
  rw [minkowskiNormSq_def] at hx
  rw [TauCeti.mem_futureCone]
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hx.1.le two_ne_zero).1
    (by nlinarith [sq_pos_of_pos hr])

end ScaledBasic

section ScaledCentroid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Any nonnegatively weighted sum of points of `PaperLib.ScaledHyperboloid E r` (`0 < r`) with
at least one strictly positive weight lies in `TauCeti.futureCone E`. -/
theorem sum_smul_mem_futureCone {r : ℝ} (hr : 0 < r) {ι : Type*} {s : Finset ι} {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hne : ∃ i ∈ s, 0 < w i) (p : ι → ScaledHyperboloid E r) :
    (∑ i ∈ s, w i • (p i : ℝ × E)) ∈ futureCone E :=
  sum_smul_mem_futureCone_aux hw hne (fun i _ ↦ mem_futureCone hr (p i))

private lemma hyperboloidNormalize_smul_pos {c : ℝ} (hc : 0 < c) (v : ℝ × E) :
    hyperboloidNormalize (c • v) = hyperboloidNormalize v := by
  rw [hyperboloidNormalize_def, hyperboloidNormalize_def, minkowskiNormSq_smul,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, smul_smul, mul_inv, mul_comm c⁻¹,
    mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

/-- The **scaled weighted Lorentzian centroid** on `PaperLib.ScaledHyperboloid E r` for `0 < r`,
defined as `r • hyperboloidNormalize (∑ i ∈ s, w i • p i)`. -/
noncomputable def lorentzCentroid {r : ℝ} (hr : 0 < r) {ι : Type*} {s : Finset ι}
    {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hne : ∃ i ∈ s, 0 < w i)
    (p : ι → ScaledHyperboloid E r) : ScaledHyperboloid E r :=
  ⟨r • hyperboloidNormalize (∑ i ∈ s, w i • (p i : ℝ × E)), by
    have hmem := hyperboloidNormalize_mem (sum_smul_mem_futureCone hr hw hne p)
    rw [mem_hyperboloid] at hmem
    rw [mem_scaledHyperboloid, minkowskiNormSq_smul, hmem.2, mul_one]
    exact ⟨by simpa only [Prod.smul_fst, smul_eq_mul] using mul_pos hr hmem.1, rfl⟩⟩

/-- Definitional unfolding of `PaperLib.ScaledHyperboloid.lorentzCentroid`. -/
lemma lorentzCentroid_def {r : ℝ} (hr : 0 < r) {ι : Type*} {s : Finset ι}
    {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hne : ∃ i ∈ s, 0 < w i)
    (p : ι → ScaledHyperboloid E r) :
    lorentzCentroid hr hw hne p =
      ⟨r • hyperboloidNormalize (∑ i ∈ s, w i • (p i : ℝ × E)), by
        have hmem := hyperboloidNormalize_mem (sum_smul_mem_futureCone hr hw hne p)
        rw [mem_hyperboloid] at hmem
        rw [mem_scaledHyperboloid, minkowskiNormSq_smul, hmem.2, mul_one]
        exact ⟨by simpa only [Prod.smul_fst, smul_eq_mul] using mul_pos hr hmem.1, rfl⟩⟩ := by
  rw [lorentzCentroid]

/-- Ambient formula for `PaperLib.ScaledHyperboloid.lorentzCentroid`. -/
theorem val_lorentzCentroid {r : ℝ} (hr : 0 < r) {ι : Type*} {s : Finset ι} {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hne : ∃ i ∈ s, 0 < w i) (p : ι → ScaledHyperboloid E r) :
    (lorentzCentroid hr hw hne p : ℝ × E) =
      r • hyperboloidNormalize (∑ i ∈ s, w i • (p i : ℝ × E)) := by rfl

/-- Compatibility between `PaperLib.ScaledHyperboloid.lorentzCentroid` and
`PaperLib.HyperboloidSpace.lorentzCentroid` under `PaperLib.ScaledHyperboloid.toUnit`. -/
theorem toUnit_lorentzCentroid {r : ℝ} (hr : 0 < r) {ι : Type*} {s : Finset ι} {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hne : ∃ i ∈ s, 0 < w i) (p : ι → ScaledHyperboloid E r) :
    toUnit hr (lorentzCentroid hr hw hne p) =
      HyperboloidSpace.lorentzCentroid hw hne (fun i ↦ toUnit hr (p i)) := by
  apply HyperboloidSpace.ext
  rw [val_toUnit, val_lorentzCentroid, inv_smul_smul₀ hr.ne',
    HyperboloidSpace.val_lorentzCentroid,
    ← hyperboloidNormalize_smul_pos (inv_pos.mpr hr), Finset.smul_sum]
  refine congrArg hyperboloidNormalize (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [smul_comm, val_toUnit]

/-- Global **Fréchet–cosh optimality** of `PaperLib.ScaledHyperboloid.lorentzCentroid` on
`PaperLib.ScaledHyperboloid E r`. -/
theorem sum_mul_cosh_lorentzDist_lorentzCentroid_le {r : ℝ} (hr : 0 < r) {ι : Type*}
    {s : Finset ι} {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hne : ∃ i ∈ s, 0 < w i)
    (p : ι → ScaledHyperboloid E r) (q : ScaledHyperboloid E r) :
    ∑ i ∈ s, w i * Real.cosh (lorentzDist r (lorentzCentroid hr hw hne p) (p i) / r) ≤
      ∑ i ∈ s, w i * Real.cosh (lorentzDist r q (p i) / r) := by
  have h := HyperboloidSpace.sum_mul_cosh_dist_lorentzCentroid_le hw hne
    (fun i ↦ toUnit hr (p i)) (toUnit hr q)
  rw [← toUnit_lorentzCentroid hr hw hne p] at h
  simpa only [lorentzDist_eq_mul_dist_toUnit hr, mul_div_cancel_left₀ _ hr.ne'] using h

/-- The scaled weighted Fréchet–cosh objective attains its global minimum at `q` if and only if
`q = lorentzCentroid hr hw hne p`. -/
theorem sum_mul_cosh_lorentzDist_eq_lorentzCentroid_iff {r : ℝ} (hr : 0 < r) {ι : Type*}
    {s : Finset ι} {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hne : ∃ i ∈ s, 0 < w i)
    (p : ι → ScaledHyperboloid E r) (q : ScaledHyperboloid E r) :
    ∑ i ∈ s, w i * Real.cosh (lorentzDist r q (p i) / r) =
        ∑ i ∈ s, w i * Real.cosh (lorentzDist r (lorentzCentroid hr hw hne p) (p i) / r) ↔
      q = lorentzCentroid hr hw hne p := by
  have h := HyperboloidSpace.sum_mul_cosh_dist_eq_lorentzCentroid_iff hw hne
    (fun i ↦ toUnit hr (p i)) (toUnit hr q)
  rw [← toUnit_lorentzCentroid hr hw hne p, (toUnit hr).apply_eq_iff_eq] at h
  simpa only [lorentzDist_eq_mul_dist_toUnit hr, mul_div_cancel_left₀ _ hr.ne'] using h

end ScaledCentroid

section Stereographic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Radius-`r` hyperboloid–Poincaré stereographic projection** sending `(t, x)` on
`PaperLib.ScaledHyperboloid E r` to `(r / (r + t)) • x`, landing in `Metric.ball (0 : E) r` when
`0 < r`. -/
noncomputable def toPoincare {r : ℝ} (x : ScaledHyperboloid E r) : E :=
  (r / (r + (x : ℝ × E).1)) • (x : ℝ × E).2

/-- Definitional unfolding of `PaperLib.ScaledHyperboloid.toPoincare`. -/
lemma toPoincare_def {r : ℝ} (x : ScaledHyperboloid E r) :
    toPoincare x = (r / (r + (x : ℝ × E).1)) • (x : ℝ × E).2 := by rfl

private lemma toPoincare_eq_r_smul_hyperboloidToPoincare {r : ℝ} (hr : 0 < r)
    (x : ScaledHyperboloid E r) :
    toPoincare x = r • (hyperboloidToPoincare (toUnit hr x)).val := by
  have ht : 0 < r + (x : ℝ × E).1 := add_pos hr (time_pos x)
  rw [toPoincare_def, val_hyperboloidToPoincare, val_toUnit, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, smul_smul, smul_smul]
  congr 1; field_simp [hr.ne', ht.ne']

/-- Every image of `PaperLib.ScaledHyperboloid.toPoincare` lies strictly inside
`Metric.ball 0 r`. -/
theorem norm_toPoincare_lt {r : ℝ} (hr : 0 < r) (x : ScaledHyperboloid E r) :
    ‖toPoincare x‖ < r := by
  rw [toPoincare_eq_r_smul_hyperboloidToPoincare hr x, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  exact mul_lt_of_lt_one_right hr (hyperboloidToPoincare (toUnit hr x)).norm_lt_one

/-- Membership form of `norm_toPoincare_lt`: `toPoincare x ∈ Metric.ball (0 : E) r`. -/
theorem toPoincare_mem_ball {r : ℝ} (hr : 0 < r) (x : ScaledHyperboloid E r) :
    toPoincare x ∈ Metric.ball (0 : E) r :=
  mem_ball_zero_iff.mpr (norm_toPoincare_lt hr x)

@[simp, grind =]
theorem toPoincare_origin {r : ℝ} (hr : 0 < r) :
    toPoincare (origin hr : ScaledHyperboloid E r) = 0 := by simp [toPoincare_def]

/-- **Inverse radius-`r` stereographic projection** lifting `u ∈ Metric.ball (0 : E) r` onto
`PaperLib.ScaledHyperboloid E r`. -/
noncomputable def ofPoincare {r : ℝ} (hr : 0 < r) (u : Metric.ball (0 : E) r) :
    ScaledHyperboloid E r :=
  ⟨(r * (r ^ 2 + ‖u.val‖ ^ 2) / (r ^ 2 - ‖u.val‖ ^ 2),
      (2 * r ^ 2 / (r ^ 2 - ‖u.val‖ ^ 2)) • u.val), by
    have hu : ‖u.val‖ < r := mem_ball_zero_iff.mp u.property
    have hden : 0 < r ^ 2 - ‖u.val‖ ^ 2 :=
      sub_pos.mpr (sq_lt_sq' (by linarith [norm_nonneg u.val]) hu)
    rw [mem_scaledHyperboloid, minkowskiNormSq_def]
    refine ⟨div_pos (mul_pos hr (by positivity)) hden, ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity), abs_of_pos hden,
      mul_pow]
    field_simp [hden.ne']; ring⟩

/-- Ambient formula for `PaperLib.ScaledHyperboloid.ofPoincare`. -/
theorem val_ofPoincare {r : ℝ} (hr : 0 < r) (u : Metric.ball (0 : E) r) :
    (ofPoincare hr u : ℝ × E) =
      (r * (r ^ 2 + ‖u.val‖ ^ 2) / (r ^ 2 - ‖u.val‖ ^ 2),
        (2 * r ^ 2 / (r ^ 2 - ‖u.val‖ ^ 2)) • u.val) := by rfl

private lemma ofPoincare_eq_toUnit_symm_hyperboloidToPoincare {r : ℝ} (hr : 0 < r)
    (u : Metric.ball (0 : E) r) :
    ofPoincare hr u =
      (toUnit hr).symm
        (hyperboloidToPoincare.symm
          (Metric.PoincareBall.ofBall ⟨r⁻¹ • u.val, mem_ball_zero_iff.mpr (by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_mul_lt_iff₀ hr, mul_one]
            exact mem_ball_zero_iff.mp u.property)⟩)) := by
  have hu : ‖u.val‖ < r := mem_ball_zero_iff.mp u.property
  have hden : r ^ 2 - ‖u.val‖ ^ 2 ≠ 0 :=
    (sub_pos.mpr (sq_lt_sq' (by linarith [norm_nonneg u.val]) hu)).ne'
  have hden' : 1 - ‖r⁻¹ • u.val‖ ^ 2 ≠ 0 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, mul_pow, inv_pow,
      show 1 - (r ^ 2)⁻¹ * ‖u.val‖ ^ 2 = (r ^ 2 - ‖u.val‖ ^ 2) / r ^ 2 by
        field_simp [hr.ne']]
    exact div_ne_zero hden (pow_ne_zero 2 hr.ne')
  apply Subtype.ext
  rw [val_ofPoincare, val_toUnit_symm, val_hyperboloidToPoincare_symm]
  simp only [Metric.PoincareBall.toBall_ofBall, Prod.smul_mk, smul_eq_mul, smul_smul,
    norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, mul_pow, inv_pow]
  apply Prod.ext <;> field_simp [hr.ne', hden, hden']

private lemma poincareBall_inv_smul_toPoincare {r : ℝ} (hr : 0 < r)
    (x : ScaledHyperboloid E r) :
    Metric.PoincareBall.ofBall ⟨r⁻¹ • toPoincare x, mem_ball_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_mul_lt_iff₀ hr, mul_one]
        exact norm_toPoincare_lt hr x)⟩ =
      hyperboloidToPoincare (toUnit hr x) := by
  apply Metric.PoincareBall.toBall.injective; apply Subtype.ext
  change r⁻¹ • toPoincare x = (hyperboloidToPoincare (toUnit hr x)).val
  rw [toPoincare_eq_r_smul_hyperboloidToPoincare hr x, inv_smul_smul₀ hr.ne']

@[simp, grind =]
theorem ofPoincare_toPoincare {r : ℝ} (hr : 0 < r) (x : ScaledHyperboloid E r) :
    ofPoincare hr ⟨toPoincare x, toPoincare_mem_ball hr x⟩ = x := by
  rw [ofPoincare_eq_toUnit_symm_hyperboloidToPoincare, poincareBall_inv_smul_toPoincare hr,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]

@[simp, grind =]
theorem toPoincare_ofPoincare {r : ℝ} (hr : 0 < r) (u : Metric.ball (0 : E) r) :
    toPoincare (ofPoincare hr u) = u.val := by
  rw [toPoincare_eq_r_smul_hyperboloidToPoincare hr,
    ofPoincare_eq_toUnit_symm_hyperboloidToPoincare,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply, Metric.PoincareBall.val_ofBall,
    smul_inv_smul₀ hr.ne']

/-- The stereographic equivalence `PaperLib.ScaledHyperboloid E r ≃ Metric.ball (0 : E) r` for
`0 < r`. -/
noncomputable def poincareEquiv {r : ℝ} (hr : 0 < r) :
    ScaledHyperboloid E r ≃ Metric.ball (0 : E) r where
  toFun x := ⟨toPoincare x, toPoincare_mem_ball hr x⟩
  invFun := ofPoincare hr
  left_inv := ofPoincare_toPoincare hr
  right_inv u := Subtype.ext (toPoincare_ofPoincare hr u)

@[simp, grind =]
theorem poincareEquiv_apply {r : ℝ} (hr : 0 < r) (x : ScaledHyperboloid E r) :
    (poincareEquiv hr x).val = toPoincare x := by rfl

@[simp, grind =]
theorem poincareEquiv_symm_apply {r : ℝ} (hr : 0 < r) (u : Metric.ball (0 : E) r) :
    (poincareEquiv hr).symm u = ofPoincare hr u := by rfl

/-- **Exact radius-`r` stereographic metric isometry**: `PaperLib.PoincareBall.poincareDistR r`
on `Metric.ball 0 r` pulls back via `toPoincare` to `lorentzDist r` on
`PaperLib.ScaledHyperboloid E r`. -/
theorem poincareDistR_toPoincare {r : ℝ} (hr : 0 < r) (x y : ScaledHyperboloid E r) :
    PoincareBall.poincareDistR r (toPoincare x) (toPoincare y) =
      lorentzDist r x y := by
  rw [PoincareBall.poincareDistR_eq_two_mul_r_dist hr (norm_toPoincare_lt hr x)
    (norm_toPoincare_lt hr y), poincareBall_inv_smul_toPoincare hr x,
    poincareBall_inv_smul_toPoincare hr y, mul_assoc, mul_left_comm 2 r,
    ← dist_hyperboloidToPoincare, ← lorentzDist_eq_mul_dist_toUnit hr]

/-- Inverse form of `poincareDistR_toPoincare` via `ofPoincare`. -/
theorem lorentzDist_ofPoincare {r : ℝ} (hr : 0 < r) (u v : Metric.ball (0 : E) r) :
    lorentzDist r (ofPoincare hr u) (ofPoincare hr v) =
      PoincareBall.poincareDistR r u.val v.val := by
  rw [← poincareDistR_toPoincare hr, toPoincare_ofPoincare, toPoincare_ofPoincare]

end Stereographic

end ScaledHyperboloid

/-! ### Concrete `[Nontrivial]` witness on `E = ℝ` -/

namespace HyperboloidSpace

-- Concrete nontrivial witness on `E = ℝ` exercising `parallelTransport` and `lorentzCentroid`
-- (including Lorentzian norm preservation, mutual-inverse transport, and strict Fréchet–cosh
-- optimality).
example :
    ∃ (p₀ p₁ : HyperboloidSpace ℝ) (v : Hyperboloid.tangent p₀.toHyperboloid)
      (w : Fin 2 → ℝ) (hw : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ w i)
      (hne : ∃ i ∈ (Finset.univ : Finset (Fin 2)), 0 < w i),
      let p : Fin 2 → HyperboloidSpace ℝ := ![p₀, p₁]
      let c := lorentzCentroid hw hne p
      p₀ ≠ p₁ ∧ c ≠ p₀ ∧ tangentNorm p₀ v = 1 ∧
        tangentNorm p₁ (parallelTransport p₀ p₁ v) = 1 ∧
        parallelTransport p₁ p₀ (parallelTransport p₀ p₁ v) = v ∧
        ∑ i ∈ (Finset.univ : Finset (Fin 2)), w i * Real.cosh (dist c (p i)) <
          ∑ i ∈ (Finset.univ : Finset (Fin 2)), w i * Real.cosh (dist p₀ (p i)) := by
  let p₀ : HyperboloidSpace ℝ := HyperboloidSpace.origin
  have hp₁_mem : ((13 / 5 : ℝ), (12 / 5 : ℝ)) ∈ hyperboloid ℝ := by
    rw [mem_hyperboloid, minkowskiNormSq_def, Real.norm_eq_abs, sq_abs]; norm_num
  let p₁ : HyperboloidSpace ℝ := HyperboloidSpace.ofHyperboloid
    ⟨(13 / 5, 12 / 5), hp₁_mem⟩
  have hv_mem : ((0 : ℝ), (1 : ℝ)) ∈ Hyperboloid.tangent p₀.toHyperboloid := by
    rw [Hyperboloid.mem_tangent, HyperboloidSpace.val_origin]; simp
  let v : Hyperboloid.tangent p₀.toHyperboloid := ⟨(0, 1), hv_mem⟩
  let w : Fin 2 → ℝ := ![7, 5]
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ w i := by
    intro i _; fin_cases i <;> norm_num [w]
  have hne : ∃ i ∈ (Finset.univ : Finset (Fin 2)), 0 < w i :=
    ⟨0, Finset.mem_univ 0, by norm_num [w]⟩
  let p : Fin 2 → HyperboloidSpace ℝ := ![p₀, p₁]
  let c := lorentzCentroid hw hne p
  have hc_val : (c.toHyperboloid : ℝ × ℝ) = (5 / 4, 3 / 4) := by
    have hsum :
        (∑ i ∈ (Finset.univ : Finset (Fin 2)), w i • ((p i).toHyperboloid : ℝ × ℝ)) =
          (20, 12) := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, p, w, p₀, p₁,
        HyperboloidSpace.val_origin,
        HyperboloidSpace.val_toHyperboloid_ofHyperboloid]
      ext <;> norm_num
    have hmink : minkowskiNormSq ((20 : ℝ), (12 : ℝ)) = 256 := by
      rw [minkowskiNormSq_def, Real.norm_eq_abs, sq_abs]; norm_num
    rw [show c = lorentzCentroid hw hne p from rfl, val_lorentzCentroid, hsum,
      hyperboloidNormalize_def, hmink, show (256 : ℝ) = 16 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    ext <;> norm_num
  have hp_ne : p₀ ≠ p₁ := by
    intro h
    have hfst := congrArg (fun z : HyperboloidSpace ℝ ↦ (z.toHyperboloid : ℝ × ℝ).1) h
    norm_num [p₀, p₁] at hfst
  have hc_ne : c ≠ p₀ := by
    intro h
    have hfst := congrArg (fun z : HyperboloidSpace ℝ ↦ (z.toHyperboloid : ℝ × ℝ).1) h
    rw [hc_val, HyperboloidSpace.val_origin] at hfst; norm_num at hfst
  have htn_v : tangentNorm p₀ v = 1 := by
    rw [tangentNorm_def, lorentzForm_apply]; simp [v]
  have htn_tr : tangentNorm p₁ (parallelTransport p₀ p₁ v) = 1 := by
    rw [tangentNorm_parallelTransport, htn_v]
  have hcancel : parallelTransport p₁ p₀ (parallelTransport p₀ p₁ v) = v :=
    parallelTransport_comp_cancel p₀ p₁ v
  have hc_obj : ∑ i ∈ (Finset.univ : Finset (Fin 2)), w i * Real.cosh (dist c (p i)) = 16 := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, p, w, HyperboloidSpace.cosh_dist,
      hc_val, p₀, p₁, HyperboloidSpace.val_origin,
      HyperboloidSpace.val_toHyperboloid_ofHyperboloid, lorentzForm_apply]
    norm_num
  have hp0_obj :
      ∑ i ∈ (Finset.univ : Finset (Fin 2)), w i * Real.cosh (dist p₀ (p i)) = 20 := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, p, w, HyperboloidSpace.cosh_dist,
      p₀, p₁, HyperboloidSpace.val_origin,
      HyperboloidSpace.val_toHyperboloid_ofHyperboloid, lorentzForm_apply]
    norm_num
  exact ⟨p₀, p₁, v, w, hw, hne, hp_ne, hc_ne, htn_v, htn_tr, hcancel, by linarith⟩

end HyperboloidSpace

/-! ### Zero-curvature flatness limits (`r → ∞`) on `PaperLib.PoincareBall` -/

namespace PoincareBall

section FlatnessLimits

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E]

private lemma tendsto_one_sub_norm_sq_div_atTop (x : E) :
    Tendsto (fun r : ℝ ↦ 1 - ‖x‖ ^ 2 / r ^ 2) atTop (𝓝 1) := by
  have hr2 : Tendsto (fun r : ℝ ↦ r ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
  simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hr2)

/-- Zero-curvature flatness limit of the conformal factor: for every fixed `x : E`,
`conformalFactorR r x → 2` as `r → ∞`. -/
theorem tendsto_conformalFactorR_atTop (x : E) :
    Tendsto (fun r ↦ conformalFactorR r x) atTop (𝓝 2) := by
  have hlim : Tendsto (fun r : ℝ ↦ 2 * (1 - ‖x‖ ^ 2 / r ^ 2)⁻¹) atTop (𝓝 2) := by
    simpa only [inv_one, mul_one] using
      ((tendsto_one_sub_norm_sq_div_atTop x).inv₀ one_ne_zero).const_mul (2 : ℝ)
  refine hlim.congr fun r ↦ ?_
  rw [conformalFactorR_def]; exact (div_eq_mul_inv _ _).symm

/-- Zero-curvature flatness limit of Möbius addition: for every fixed `x y : E`,
`mobiusAddR r x y → x + y` as `r → ∞` in any real inner product space `E`. -/
theorem tendsto_mobiusAddR_atTop [InnerProductSpace ℝ E] (x y : E) :
    Tendsto (fun r ↦ mobiusAddR r x y) atTop (𝓝 (x + y)) := by
  let a : ℝ → ℝ := fun r ↦ r⁻¹ ^ 2
  have hc : Tendsto a atTop (𝓝 0) := by
    simpa only [zero_pow two_ne_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
  have hc2 : Tendsto (fun r ↦ 2 * a r * ⟪x, y⟫_ℝ) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (hc.const_mul (2 : ℝ)).mul_const ⟪x, y⟫_ℝ
  have h4 : Tendsto (fun r ↦ a r ^ 2 * ‖x‖ ^ 2 * ‖y‖ ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow two_ne_zero, zero_mul] using
      ((hc.pow 2).mul_const (‖x‖ ^ 2)).mul_const (‖y‖ ^ 2)
  have hden : Tendsto
      (fun r ↦ (1 + 2 * a r * ⟪x, y⟫_ℝ + a r ^ 2 * ‖x‖ ^ 2 * ‖y‖ ^ 2)⁻¹)
      atTop (𝓝 1) := by
    simpa only [add_zero, inv_one] using
      ((hc2.const_add (1 : ℝ)).add h4).inv₀ (by norm_num : (1 : ℝ) + 0 + 0 ≠ 0)
  have hx_c : Tendsto
      (fun r ↦ 1 + 2 * a r * ⟪x, y⟫_ℝ + a r * ‖y‖ ^ 2) atTop (𝓝 1) := by
    simpa only [add_zero, zero_mul] using (hc2.const_add (1 : ℝ)).add (hc.mul_const (‖y‖ ^ 2))
  have hy_c : Tendsto (fun r ↦ 1 - a r * ‖x‖ ^ 2) atTop (𝓝 1) := by
    simpa only [sub_zero, zero_mul] using (hc.mul_const (‖x‖ ^ 2)).const_sub (1 : ℝ)
  have hlim : Tendsto
      (fun r ↦ (1 + 2 * a r * ⟪x, y⟫_ℝ + a r ^ 2 * ‖x‖ ^ 2 * ‖y‖ ^ 2)⁻¹ •
        ((1 + 2 * a r * ⟪x, y⟫_ℝ + a r * ‖y‖ ^ 2) • x + (1 - a r * ‖x‖ ^ 2) • y))
      atTop (𝓝 (x + y)) := by
    simpa only [one_smul] using hden.smul ((hx_c.smul_const x).add (hy_c.smul_const y))
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with r hr
  exact (mobiusAddR_eq hr x y).symm

private lemma arcosh_one_add_eq_two_mul_arsinh_sqrt {t : ℝ} (ht : 0 ≤ t) :
    Real.arcosh (1 + t) = 2 * Real.arsinh (Real.sqrt (t / 2)) := by
  have hs : 0 ≤ 2 * Real.arsinh (Real.sqrt (t / 2)) := by
    have : 0 ≤ Real.arsinh (Real.sqrt (t / 2)) :=
      Real.arsinh_nonneg_iff.mpr (Real.sqrt_nonneg _)
    positivity
  have hcosh : Real.cosh (2 * Real.arsinh (Real.sqrt (t / 2))) = 1 + t := by
    have h2 := Real.cosh_two_mul (Real.arsinh (Real.sqrt (t / 2)))
    have hsq := Real.cosh_sq_sub_sinh_sq (Real.arsinh (Real.sqrt (t / 2)))
    rw [Real.sinh_arsinh, Real.sq_sqrt (by positivity)] at h2 hsq; linarith
  rw [← hcosh, Real.arcosh_cosh hs]

private lemma radius_bounds_of_ge_max {x y : E} {r : ℝ} (hr : max ‖x‖ ‖y‖ + 1 ≤ r) :
    0 < r ∧ 0 < r ^ 2 - ‖x‖ ^ 2 ∧ 0 < r ^ 2 - ‖y‖ ^ 2 := by
  have hr0 : 0 < r := by linarith [le_max_left ‖x‖ ‖y‖, norm_nonneg x]
  have hx_lt : ‖x‖ < r := by linarith [le_max_left ‖x‖ ‖y‖]
  have hy_lt : ‖y‖ < r := by linarith [le_max_right ‖x‖ ‖y‖]
  exact ⟨hr0, sub_pos.mpr (sq_lt_sq' (by linarith [norm_nonneg x]) hx_lt),
    sub_pos.mpr (sq_lt_sq' (by linarith [norm_nonneg y]) hy_lt)⟩

/-- Zero-curvature flatness limit of the scaled Poincaré distance: for every fixed `x y : E`,
`poincareDistR r x y → 2 * dist x y` as `r → ∞`. -/
theorem tendsto_poincareDistR_atTop (x y : E) :
    Tendsto (fun r ↦ poincareDistR r x y) atTop (𝓝 (2 * dist x y)) := by
  by_cases hxy : x = y
  · subst hxy; simp
  · set d : ℝ := ‖x - y‖
    have hd_pos : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hr_event : ∀ᶠ r : ℝ in atTop, max ‖x‖ ‖y‖ + 1 ≤ r := eventually_ge_atTop _
    let q : ℝ → ℝ := fun r ↦ (1 - ‖x‖ ^ 2 / r ^ 2) * (1 - ‖y‖ ^ 2 / r ^ 2)
    have hdenom : Tendsto (fun r ↦ Real.sqrt (q r)) atTop (𝓝 1) := by
      simpa only [q, mul_one, Real.sqrt_one] using
        ((tendsto_one_sub_norm_sq_div_atTop x).mul (tendsto_one_sub_norm_sq_div_atTop y)).sqrt
    let s : ℝ → ℝ :=
      fun r ↦ r * d / Real.sqrt ((r ^ 2 - ‖x‖ ^ 2) * (r ^ 2 - ‖y‖ ^ 2))
    have hrs : Tendsto (fun r ↦ r * s r) atTop (𝓝 d) := by
      have hlim : Tendsto (fun r ↦ d * (Real.sqrt (q r))⁻¹) atTop (𝓝 d) := by
        simpa only [inv_one, mul_one] using (hdenom.inv₀ one_ne_zero).const_mul d
      refine hlim.congr' ?_
      filter_upwards [hr_event] with r hr
      obtain ⟨hr0, hrx, hry⟩ := radius_bounds_of_ge_max hr
      have hsqrt_eq : Real.sqrt ((r ^ 2 - ‖x‖ ^ 2) * (r ^ 2 - ‖y‖ ^ 2)) =
          r ^ 2 * Real.sqrt (q r) := by
        rw [show (r ^ 2 - ‖x‖ ^ 2) * (r ^ 2 - ‖y‖ ^ 2) = r ^ 4 * q r by
              simp only [q]; field_simp [hr0.ne'],
          Real.sqrt_mul (by positivity), show r ^ 4 = (r ^ 2) ^ 2 by ring,
          Real.sqrt_sq (by positivity)]
      simp only [s, hsqrt_eq]
      field_simp [hr0.ne', (Real.sqrt_pos.mpr (mul_pos hrx hry)).ne']
    have hs_tendsto : Tendsto s atTop (𝓝[>] 0) := by
      have hs0 : Tendsto s atTop (𝓝 0) := by
        have hdiv : Tendsto (fun r ↦ (r * s r) * r⁻¹) atTop (𝓝 0) := by
          simpa only [mul_zero] using hrs.mul tendsto_inv_atTop_zero
        refine hdiv.congr' ?_
        filter_upwards [hr_event] with r hr
        obtain ⟨hr0, _, _⟩ := radius_bounds_of_ge_max hr
        field_simp [hr0.ne']
      refine tendsto_nhdsWithin_iff.mpr ⟨hs0, ?_⟩
      filter_upwards [hr_event] with r hr
      obtain ⟨hr0, hrx, hry⟩ := radius_bounds_of_ge_max hr
      exact div_pos (mul_pos hr0 hd_pos) (Real.sqrt_pos.mpr (mul_pos hrx hry))
    have hslope : Tendsto (fun t : ℝ ↦ Real.arsinh t / t) (𝓝[>] 0) (𝓝 1) := by
      have hd0 := (Real.hasDerivAt_arsinh 0).tendsto_slope_zero_right
      simp only [zero_add, Real.arsinh_zero, sub_zero, sq, mul_zero, add_zero, Real.sqrt_one,
        inv_one, smul_eq_mul, inv_mul_eq_div] at hd0
      exact hd0
    have hratio : Tendsto (fun r ↦ Real.arsinh (s r) / s r) atTop (𝓝 1) :=
      hslope.comp hs_tendsto
    have hprod : Tendsto (fun r ↦ 2 * ((r * s r) * (Real.arsinh (s r) / s r)))
        atTop (𝓝 (2 * dist x y)) := by
      simpa only [mul_one, dist_eq_norm, d] using (hrs.mul hratio).const_mul (2 : ℝ)
    refine hprod.congr' ?_
    filter_upwards [hr_event] with r hr
    obtain ⟨hr0, hrx, hry⟩ := radius_bounds_of_ge_max hr
    have ht_nonneg : 0 ≤ 2 * r ^ 2 * d ^ 2 / ((r ^ 2 - ‖x‖ ^ 2) * (r ^ 2 - ‖y‖ ^ 2)) := by
      positivity
    have hs_eq : Real.sqrt
        (2 * r ^ 2 * d ^ 2 / ((r ^ 2 - ‖x‖ ^ 2) * (r ^ 2 - ‖y‖ ^ 2)) / 2) = s r := by
      rw [show 2 * r ^ 2 * d ^ 2 / ((r ^ 2 - ‖x‖ ^ 2) * (r ^ 2 - ‖y‖ ^ 2)) / 2 =
          (r * d) ^ 2 / ((r ^ 2 - ‖x‖ ^ 2) * (r ^ 2 - ‖y‖ ^ 2)) by ring,
        Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (mul_nonneg hr0.le hd_pos.le)]
    have hs_pos : 0 < s r :=
      div_pos (mul_pos hr0 hd_pos) (Real.sqrt_pos.mpr (mul_pos hrx hry))
    rw [poincareDistR_def, show ‖x - y‖ = d from rfl,
      arcosh_one_add_eq_two_mul_arsinh_sqrt ht_nonneg, hs_eq]
    field_simp [hs_pos.ne']

end FlatnessLimits

end PoincareBall

end PaperLib
