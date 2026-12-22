module

public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Probability.Distributions.Dirichlet.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Probability.Distributions.Dirichlet.Aggregation
import TauCeti.Probability.Distributions.Dirichlet.Factorization
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Beta
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet

/-!
# Dirichlet Block Bipartition Neutrality and Complex Sphere Born Laws

For a Dirichlet vector indexed by a disjoint union `ι ⊕ κ` of nonempty finite types, splitting the
vector into the total mass on the left block `ι`, the renormalized probability vector on `ι`, and
the renormalized probability vector on `κ` produces three mutually independent components with
laws `Beta(∑ i, a (.inl i), ∑ j, a (.inr j))`, `Dir(a ∘ .inl)`, and `Dir(a ∘ .inr)`. Conversely,
combining an independent Beta fraction and two Dirichlet block vectors reconstructs the joint
Dirichlet law on `ι ⊕ κ`.

We also establish the complex analogues of the real unit-sphere squared-coordinate theorem under
standard Lean axioms: the squared coordinate magnitudes of a uniform point on the unit sphere of
`EuclideanSpace ℂ ι`—and equivalently the normalized squared moduli of independent standard proper
complex Gaussian scalars—follow the flat Dirichlet law `dirichletMeasure (fun _ : ι ↦ 1)`.

## Main definitions

* `PaperLib.Probability.dirichletBipartitionSplit`: splits a vector on `ι ⊕ κ` into its left-block
  sum and normalized left and right subvectors.
* `PaperLib.Probability.dirichletBipartitionJoin`: combines a split fraction `r` and two subvectors
  into `r • p` on `ι` and `(1 - r) • q` on `κ`.
* `PaperLib.Probability.complexEuclideanToReal`: real linear isometric equivalence between
  `EuclideanSpace ℂ ι` and `EuclideanSpace ℝ (ι ⊕ ι)`.

## Main results

* `PaperLib.Probability.map_dirichletBipartitionSplit_dirichletMeasure`: block neutrality and Beta
  split law for `dirichletMeasure` on `ι ⊕ κ`.
* `PaperLib.Probability.map_dirichletBipartitionJoin_prod`: inverse Dirichlet synthesis from an
  independent Beta split ratio and two Dirichlet block laws.
* `PaperLib.Probability.map_sq_norm_uniformSphereMeasure_complex`: squared coordinate magnitudes on
  the complex Euclidean unit sphere follow the flat Dirichlet distribution.
* `PaperLib.Probability.map_dirichletNormalize_norm_sq_properComplexGaussianScalar`: normalized
  squared moduli of independent standard proper complex Gaussians follow the flat Dirichlet law.

## References

* R. J. Connor, J. E. Mosimann, *Concepts of independence for proportions with a generalization of
  the Dirichlet distribution*, J. Amer. Statist. Assoc. 64 (1969), 194–206,
  `doi:10.1080/01621459.1969.10500963`.
* S. Kotz, N. Balakrishnan, N. L. Johnson, *Continuous Multivariate Distributions*, Vol. 1, 2nd
  ed., Wiley, 2000, Chapter 49, `ISBN 978-0-471-18387-7`.
* W. K. Wootters, *Random quantum states*, Found. Phys. 20 (1990), 1365–1378,
  `doi:10.1007/BF01883491`.
* I. Bengtsson, K. Życzkowski, *Geometry of Quantum States*, Cambridge University Press, 2006,
  Chapter 7, `ISBN 978-0-521-81451-5`.
* Sangchul Oh, *Frozen-Tree Sampling Refutes Quantum Advantage of Random Circuit Sampling*,
  arXiv:2607.04054 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Set Metric
open scoped BigOperators

namespace PaperLib.Probability

section Bipartition

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Split a vector indexed by `ι ⊕ κ` into the total mass on `ι` together with the renormalized
vectors on `ι` and on `κ`. -/
def dirichletBipartitionSplit (x : EuclideanSpace ℝ (ι ⊕ κ)) :
    ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ κ :=
  (∑ i, x (Sum.inl i),
    dirichletNormalize (fun i ↦ x (Sum.inl i)),
    dirichletNormalize (fun j ↦ x (Sum.inr j)))

/-- Combine a block fraction `z.1` and two vectors `(z.2.1, z.2.2)` into a vector on `ι ⊕ κ` by
scaling the left block by `z.1` and the right block by `1 - z.1`. -/
def dirichletBipartitionJoin (z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) :
    EuclideanSpace ℝ (ι ⊕ κ) :=
  (EuclideanSpace.equiv (ι ⊕ κ) ℝ).symm
    (Sum.elim (fun i ↦ z.1 * z.2.1 i) (fun j ↦ (1 - z.1) * z.2.2 j))

/-- The first component of `dirichletBipartitionSplit` is the sum over the left block. -/
@[simp]
theorem dirichletBipartitionSplit_fst (x : EuclideanSpace ℝ (ι ⊕ κ)) :
    (dirichletBipartitionSplit x).1 = ∑ i, x (Sum.inl i) := by
  simp [dirichletBipartitionSplit]

/-- The second component of `dirichletBipartitionSplit` normalizes the left block. -/
@[simp]
theorem dirichletBipartitionSplit_snd_fst (x : EuclideanSpace ℝ (ι ⊕ κ)) :
    (dirichletBipartitionSplit x).2.1 = dirichletNormalize (fun i ↦ x (Sum.inl i)) := by
  simp [dirichletBipartitionSplit]

/-- The third component of `dirichletBipartitionSplit` normalizes the right block. -/
@[simp]
theorem dirichletBipartitionSplit_snd_snd (x : EuclideanSpace ℝ (ι ⊕ κ)) :
    (dirichletBipartitionSplit x).2.2 = dirichletNormalize (fun j ↦ x (Sum.inr j)) := by
  simp [dirichletBipartitionSplit]

omit [Fintype ι] [Fintype κ] in
/-- Left-block coordinates of `dirichletBipartitionJoin` are scaled by `z.1`. -/
@[simp]
theorem dirichletBipartitionJoin_inl (z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) (i : ι) :
    dirichletBipartitionJoin z (Sum.inl i) = z.1 * z.2.1 i := by
  simp [dirichletBipartitionJoin]

omit [Fintype ι] [Fintype κ] in
/-- Right-block coordinates of `dirichletBipartitionJoin` are scaled by `1 - z.1`. -/
@[simp]
theorem dirichletBipartitionJoin_inr (z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) (j : κ) :
    dirichletBipartitionJoin z (Sum.inr j) = (1 - z.1) * z.2.2 j := by
  simp [dirichletBipartitionJoin]

/-- `dirichletBipartitionSplit` is measurable on `EuclideanSpace ℝ (ι ⊕ κ)`. -/
@[fun_prop]
theorem measurable_dirichletBipartitionSplit :
    Measurable (dirichletBipartitionSplit (ι := ι) (κ := κ)) := by
  unfold dirichletBipartitionSplit
  fun_prop

omit [Fintype ι] [Fintype κ] in
/-- `dirichletBipartitionJoin` is measurable on the product parameter space. -/
@[fun_prop]
theorem measurable_dirichletBipartitionJoin :
    Measurable (dirichletBipartitionJoin (ι := ι) (κ := κ)) := by
  unfold dirichletBipartitionJoin
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun k ↦ ?_)
  cases k <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop

/-- Joining unit-sum left and right vectors yields a unit-sum vector on `ι ⊕ κ`. -/
theorem sum_dirichletBipartitionJoin {z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ κ}
    (hp : ∑ i, z.2.1 i = 1) (hq : ∑ j, z.2.2 j = 1) :
    ∑ k, dirichletBipartitionJoin z k = 1 := by
  simp only [Fintype.sum_sum_type, dirichletBipartitionJoin_inl, dirichletBipartitionJoin_inr,
    ← Finset.mul_sum, hp, hq, mul_one]
  ring

/-- Joining a bipartition-split unit-sum vector recovers the original vector whenever both block
sums are nonzero. -/
@[simp]
theorem dirichletBipartitionJoin_split {x : EuclideanSpace ℝ (ι ⊕ κ)}
    (hx : ∑ k, x k = 1) (hl : ∑ i, x (Sum.inl i) ≠ 0) (hr : ∑ j, x (Sum.inr j) ≠ 0) :
    dirichletBipartitionJoin (dirichletBipartitionSplit x) = x := by
  have hright : 1 - ∑ i, x (Sum.inl i) = ∑ j, x (Sum.inr j) := by
    rw [Fintype.sum_sum_type] at hx
    linarith
  ext k
  cases k with
  | inl i =>
    simp [dirichletNormalize_apply, mul_div_cancel₀ _ hl]
  | inr j =>
    simp [dirichletNormalize_apply, hright, mul_div_cancel₀ _ hr]

/-- Splitting a joined vector recovers the split ratio and both unit-sum block vectors whenever
the ratio avoids the degenerate endpoints `0` and `1`. -/
@[simp]
theorem dirichletBipartitionSplit_join {z : ℝ × EuclideanSpace ℝ ι × EuclideanSpace ℝ κ}
    (hp : ∑ i, z.2.1 i = 1) (hq : ∑ j, z.2.2 j = 1) (h0 : z.1 ≠ 0) (h1 : z.1 ≠ 1) :
    dirichletBipartitionSplit (dirichletBipartitionJoin z) = z := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [← Finset.mul_sum, hp]
  · ext i
    simp [dirichletNormalize_const_mul h0, dirichletNormalize_apply, hp]
  · ext j
    have h1' : 1 - z.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    simp [dirichletNormalize_const_mul h1', dirichletNormalize_apply, hq]

private lemma map_rearrange_four {α β γ₁ γ₂ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ₁] [MeasurableSpace γ₂]
    (μa : Measure α) (μg₁ : Measure γ₁) (μb : Measure β) (μg₂ : Measure γ₂)
    [IsProbabilityMeasure μa] [IsProbabilityMeasure μg₁]
    [IsProbabilityMeasure μb] [IsProbabilityMeasure μg₂] :
    ((μa.prod μg₁).prod (μb.prod μg₂)).map
      (fun z ↦ (((z.1.1, z.2.1), z.2.2), z.1.2)) =
      (((μa.prod μb).prod μg₂).prod μg₁) := by
  have h1 : (μa.prod μg₁).prod (μb.prod μg₂) =
      ((μg₁.prod μa).prod (μb.prod μg₂)).map (Prod.map Prod.swap id) := by
    rw [← Measure.map_prod_map _ _ measurable_swap measurable_id, Measure.prod_swap, Measure.map_id]
  have h2 : (μg₁.prod μa).prod (μb.prod μg₂) =
      (μg₁.prod (μa.prod (μb.prod μg₂))).map MeasurableEquiv.prodAssoc.symm :=
    (measurePreserving_prodAssoc μg₁ μa (μb.prod μg₂)).symm.map_eq.symm
  have h3 : μa.prod (μb.prod μg₂) =
      ((μa.prod μb).prod μg₂).map MeasurableEquiv.prodAssoc :=
    (measurePreserving_prodAssoc μa μb μg₂).map_eq.symm
  have h4 : μg₁.prod (((μa.prod μb).prod μg₂).map MeasurableEquiv.prodAssoc) =
      (μg₁.prod ((μa.prod μb).prod μg₂)).map (Prod.map id MeasurableEquiv.prodAssoc) := by
    rw [← Measure.map_prod_map _ _ measurable_id MeasurableEquiv.prodAssoc.measurable,
      Measure.map_id]
  have h5 : μg₁.prod ((μa.prod μb).prod μg₂) =
      (((μa.prod μb).prod μg₂).prod μg₁).map Prod.swap := by
    rw [Measure.prod_swap]
  rw [h1, h2, h3, h4, h5]
  repeat rw [Measure.map_map (by fun_prop) (by fun_prop)]
  convert Measure.map_id (μ := (((μa.prod μb).prod μg₂).prod μg₁))
  ext ⟨⟨⟨a, b⟩, g₂⟩, g₁⟩ <;> rfl

/-- **Dirichlet Block Bipartition / Neutrality Theorem.** Splitting a Dirichlet vector on `ι ⊕ κ`
into its left-block mass and renormalized left and right subvectors yields the product of a Beta
law with shapes `(∑ i, a (.inl i), ∑ j, a (.inr j))` and the two block Dirichlet laws. -/
theorem map_dirichletBipartitionSplit_dirichletMeasure [Nonempty ι] [Nonempty κ]
    {a : ι ⊕ κ → ℝ} (ha : ∀ k, 0 < a k) :
    (dirichletMeasure a).map dirichletBipartitionSplit =
      (betaMeasure (∑ i, a (Sum.inl i)) (∑ j, a (Sum.inr j))).prod
        ((dirichletMeasure (fun i ↦ a (Sum.inl i))).prod
          (dirichletMeasure (fun j ↦ a (Sum.inr j)))) := by
  have hι : ∀ i, 0 < a (Sum.inl i) := fun i ↦ ha (Sum.inl i)
  have hκ : ∀ j, 0 < a (Sum.inr j) := fun j ↦ ha (Sum.inr j)
  have hA : 0 < ∑ i, a (Sum.inl i) := Finset.sum_pos (fun i _ ↦ hι i) Finset.univ_nonempty
  have hB : 0 < ∑ j, a (Sum.inr j) := Finset.sum_pos (fun j _ ↦ hκ j) Finset.univ_nonempty
  have : Nonempty (ι ⊕ κ) := ⟨Sum.inl (Classical.arbitrary ι)⟩
  let μ₁ := Measure.pi fun i : ι ↦ gammaMeasure (a (Sum.inl i)) 1
  let μ₂ := Measure.pi fun j : κ ↦ gammaMeasure (a (Sum.inr j)) 1
  let δ₁ := dirichletMeasure fun i : ι ↦ a (Sum.inl i)
  let δ₂ := dirichletMeasure fun j : κ ↦ a (Sum.inr j)
  let γ₁ := gammaMeasure (∑ i, a (Sum.inl i)) 1
  let γ₂ := gammaMeasure (∑ j, a (Sum.inr j)) 1
  let _ (i : ι) := isProbabilityMeasure_gammaMeasure (hι i) one_pos
  let _ (j : κ) := isProbabilityMeasure_gammaMeasure (hκ j) one_pos
  let _ (k : ι ⊕ κ) := isProbabilityMeasure_gammaMeasure (ha k) one_pos
  let _ := isProbabilityMeasure_dirichletMeasure hι
  let _ := isProbabilityMeasure_dirichletMeasure hκ
  let _ := isProbabilityMeasure_gammaMeasure hA one_pos
  let _ := isProbabilityMeasure_gammaMeasure hB one_pos
  have hfac₁ : μ₁.map (fun x ↦ (dirichletNormalize x, ∑ i, x i)) = δ₁.prod γ₁ :=
    map_dirichletNormalize_sum_pi_gammaMeasure hι one_pos
  have hfac₂ : μ₂.map (fun y ↦ (dirichletNormalize y, ∑ j, y j)) = δ₂.prod γ₂ :=
    map_dirichletNormalize_sum_pi_gammaMeasure hκ one_pos
  have hpi : (μ₁.prod μ₂).map
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ κ ↦ ℝ)).symm =
      Measure.pi (fun k : ι ⊕ κ ↦ gammaMeasure (a k) 1) :=
    (measurePreserving_sumPiEquivProdPi
      (fun k : ι ⊕ κ ↦ gammaMeasure (a k) 1)).symm.map_eq
  have hprod : (μ₁.prod μ₂).map
      (Prod.map (fun x ↦ (dirichletNormalize x, ∑ i, x i))
        (fun y ↦ (dirichletNormalize y, ∑ j, y j))) =
      (δ₁.prod γ₁).prod (δ₂.prod γ₂) := by
    rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), hfac₁, hfac₂]
  have hratio : (((δ₁.prod δ₂).prod γ₂).prod γ₁).map
      (fun z ↦ (z.2 / (z.2 + z.1.2), z.1.1)) =
      (betaMeasure (∑ i, a (Sum.inl i)) (∑ j, a (Sum.inr j))).prod (δ₁.prod δ₂) :=
    (δ₁.prod δ₂).map_prod_prod_gammaMeasure_div_add hA hB one_pos
  rw [dirichletMeasure_of_pos ha, ← hpi,
    Measure.map_map measurable_dirichletBipartitionSplit measurable_dirichletNormalize,
    Measure.map_map (by fun_prop) (by fun_prop),
    ← hratio, ← map_rearrange_four δ₁ γ₁ δ₂ γ₂, ← hprod,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  refine Measure.map_congr ?_
  have hpos : ∀ᵐ z ∂μ₁.prod μ₂, 0 < (∑ i, z.1 i) + (∑ j, z.2 j) := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const (by fun_prop))).mpr ?_
    filter_upwards [ae_pos_sum_pi_gammaMeasure (fun i ↦ a (Sum.inl i)) (fun _ ↦ 1)] with x hx
    filter_upwards [ae_pos_sum_pi_gammaMeasure (fun j ↦ a (Sum.inr j)) (fun _ ↦ 1)] with y hy
    exact add_pos hx hy
  filter_upwards [hpos] with z hz
  have he (k : ι ⊕ κ) :
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ κ ↦ ℝ)).symm z k =
        Sum.elim z.1 z.2 k := by
    cases k <;> rfl
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [Function.comp_def, dirichletNormalize_apply, he, ← Finset.sum_div]
  · simp only [Function.comp_def, dirichletBipartitionSplit_snd_fst]
    have hl : (fun i ↦ dirichletNormalize
        ((MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ κ ↦ ℝ)).symm z) (Sum.inl i)) =
        fun i ↦ ((∑ i', z.1 i') + (∑ j', z.2 j'))⁻¹ * z.1 i := by
      funext i
      simp [dirichletNormalize_apply, he, div_eq_mul_inv, mul_comm]
    rw [hl, dirichletNormalize_const_mul (inv_ne_zero hz.ne')]
    rfl
  · simp only [Function.comp_def, dirichletBipartitionSplit_snd_snd]
    have hr : (fun j ↦ dirichletNormalize
        ((MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ κ ↦ ℝ)).symm z) (Sum.inr j)) =
        fun j ↦ ((∑ i', z.1 i') + (∑ j', z.2 j'))⁻¹ * z.2 j := by
      funext j
      simp [dirichletNormalize_apply, he, div_eq_mul_inv, mul_comm]
    rw [hr, dirichletNormalize_const_mul (inv_ne_zero hz.ne')]
    rfl

/-- **Dirichlet Block Synthesis Theorem.** Combining an independent `Beta(∑ a_L, ∑ a_R)` ratio with
independent left and right Dirichlet vectors via `dirichletBipartitionJoin` reconstructs
`dirichletMeasure a` on `ι ⊕ κ`. -/
theorem map_dirichletBipartitionJoin_prod [Nonempty ι] [Nonempty κ]
    {a : ι ⊕ κ → ℝ} (ha : ∀ k, 0 < a k) :
    ((betaMeasure (∑ i, a (Sum.inl i)) (∑ j, a (Sum.inr j))).prod
      ((dirichletMeasure (fun i ↦ a (Sum.inl i))).prod
        (dirichletMeasure (fun j ↦ a (Sum.inr j))))).map
      dirichletBipartitionJoin = dirichletMeasure a := by
  have : Nonempty (ι ⊕ κ) := ⟨Sum.inl (Classical.arbitrary ι)⟩
  rw [← map_dirichletBipartitionSplit_dirichletMeasure ha,
    Measure.map_map measurable_dirichletBipartitionJoin measurable_dirichletBipartitionSplit]
  calc
    _ = (dirichletMeasure a).map id := by
      refine Measure.map_congr ?_
      filter_upwards [ae_pos_dirichletMeasure (a := a),
        ae_sum_eq_one_dirichletMeasure (a := a)] with x hx hsum
      exact dirichletBipartitionJoin_split hsum
        (Finset.sum_pos (fun i _ ↦ hx (Sum.inl i)) Finset.univ_nonempty).ne'
        (Finset.sum_pos (fun j _ ↦ hx (Sum.inr j)) Finset.univ_nonempty).ne'
    _ = _ := Measure.map_id

end Bipartition

section ComplexBornLaw

/-- Real linear isometric equivalence identifying `EuclideanSpace ℂ ι` with real and imaginary
coordinate blocks in `EuclideanSpace ℝ (ι ⊕ ι)`. -/
def complexEuclideanToReal (ι : Type*) [Fintype ι] :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ι ⊕ ι) where
  toFun z := WithLp.toLp 2 (Sum.elim (fun i ↦ (z.ofLp i).re) (fun i ↦ (z.ofLp i).im))
  invFun x := WithLp.toLp 2 (fun i ↦ (x (Sum.inl i) : ℂ) + (x (Sum.inr i) : ℂ) * Complex.I)
  left_inv z := by
    ext i
    simp
  right_inv x := by
    ext k
    cases k <;> simp
  map_add' z w := by
    ext k
    cases k <;> simp [PiLp.add_apply]
  map_smul' r z := by
    ext k
    cases k <;> simp [PiLp.smul_apply]
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]

/-- Left-block coordinate of `complexEuclideanToReal` is the real part. -/
@[simp]
theorem complexEuclideanToReal_inl {ι : Type*} [Fintype ι] (z : EuclideanSpace ℂ ι) (i : ι) :
    complexEuclideanToReal ι z (Sum.inl i) = (z.ofLp i).re := by
  simp [complexEuclideanToReal]

/-- Right-block coordinate of `complexEuclideanToReal` is the imaginary part. -/
@[simp]
theorem complexEuclideanToReal_inr {ι : Type*} [Fintype ι] (z : EuclideanSpace ℂ ι) (i : ι) :
    complexEuclideanToReal ι z (Sum.inr i) = (z.ofLp i).im := by
  simp [complexEuclideanToReal]

/-- Squared modulus of the `i`-th coordinate of `(complexEuclideanToReal ι).symm x`. -/
@[simp]
theorem norm_sq_complexEuclideanToReal_symm {ι : Type*} [Fintype ι]
    (x : EuclideanSpace ℝ (ι ⊕ ι)) (i : ι) :
    ‖((complexEuclideanToReal ι).symm x).ofLp i‖ ^ 2 =
      x (Sum.inl i) ^ 2 + x (Sum.inr i) ^ 2 := by
  have hsymm : ((complexEuclideanToReal ι).symm x).ofLp i =
      (x (Sum.inl i) : ℂ) + (x (Sum.inr i) : ℂ) * Complex.I := by
    unfold complexEuclideanToReal
    rfl
  rw [hsymm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
  ring

/-- **Complex Sphere Born-Probability Law.** The squared coordinate magnitudes of a uniform point
on the unit sphere of `EuclideanSpace ℂ ι` follow the flat Dirichlet distribution
`dirichletMeasure (fun _ : ι ↦ 1)`. In dimension zero both measures vanish. -/
theorem map_sq_norm_uniformSphereMeasure_complex {ι : Type*} [Fintype ι] :
    (uniformSphereMeasure (EuclideanSpace ℂ ι)).map
        (fun u ↦ WithLp.toLp 2 (fun i ↦ ‖u.val.ofLp i‖ ^ 2)) =
      dirichletMeasure (fun _ : ι ↦ 1) := by
  classical
  rcases isEmpty_or_nonempty ι with _ | _
  · have hsub : IsEmpty (sphere (0 : EuclideanSpace ℂ ι) 1) := by
      refine ⟨fun u ↦ ?_⟩
      have hu : u.val = 0 := Subsingleton.elim _ _
      have hnorm : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
      rw [hu, norm_zero] at hnorm
      exact zero_ne_one hnorm
    have hzero : uniformSphereMeasure (EuclideanSpace ℂ ι) = 0 := Subsingleton.elim _ _
    rw [hzero, Measure.map_zero, dirichletMeasure_of_isEmpty]
  · let f : ι ⊕ ι → ι := Sum.elim id id
    have hf : Function.Surjective f := fun i ↦ ⟨Sum.inl i, rfl⟩
    have hiso := LinearIsometryEquiv.map_uniformSphereMeasure (complexEuclideanToReal ι).symm
    rw [← hiso, Measure.map_map (by fun_prop) (by fun_prop)]
    have hagg := map_euclideanFiberSum_dirichletMeasure (f := f) hf
      (a := fun _ : ι ⊕ ι ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num)
    have hpar : (fun j : ι ↦ ∑ k : ι ⊕ ι with f k = j, (1 / 2 : ℝ)) = fun _ : ι ↦ 1 := by
      funext j
      have hset : (Finset.univ.filter fun k : ι ⊕ ι ↦ f k = j) = {Sum.inl j, Sum.inr j} := by
        ext k
        cases k <;> simp [f, eq_comm]
      rw [hset, Finset.sum_pair Sum.inl_ne_inr]
      norm_num
    rw [hpar] at hagg
    rw [← hagg, ← map_sq_uniformSphereMeasure (ι := ι ⊕ ι),
      Measure.map_map (by fun_prop) (by fun_prop)]
    refine congrArg (Measure.map · (uniformSphereMeasure (EuclideanSpace ℝ (ι ⊕ ι)))) ?_
    funext u
    ext i
    have hset : (Finset.univ.filter fun k : ι ⊕ ι ↦ f k = i) = {Sum.inl i, Sum.inr i} := by
      ext k
      cases k <;> simp [f, eq_comm]
    simp [euclideanFiberSum_apply, hset, Finset.sum_pair Sum.inl_ne_inr]

/-- **Complex Gaussian Born-Probability Law.** Normalizing the squared moduli of independent
standard proper complex Gaussian scalars produces the flat Dirichlet law
`dirichletMeasure (fun _ : ι ↦ 1)`. -/
theorem map_dirichletNormalize_norm_sq_properComplexGaussianScalar {ι : Type*} [Fintype ι]
    [Nonempty ι] :
    (Measure.pi fun _ : ι ↦ properComplexGaussianScalar).map
        (fun c ↦ dirichletNormalize (fun i ↦ ‖c i‖ ^ 2)) =
      dirichletMeasure (fun _ : ι ↦ 1) := by
  have hsq : (Measure.pi fun _ : ι ↦ properComplexGaussianScalar).map (fun c i ↦ ‖c i‖ ^ 2) =
      Measure.pi (fun _ : ι ↦ gammaMeasure 1 1) := by
    rw [Measure.pi_map_pi (f := fun _ (z : ℂ) ↦ ‖z‖ ^ 2) (fun _ ↦ by fun_prop)]
    simp only [map_norm_sq_properComplexGaussianScalar, expMeasure]
  have hcomp : (fun c : ι → ℂ ↦ dirichletNormalize (fun i ↦ ‖c i‖ ^ 2)) =
      dirichletNormalize ∘ (fun c i ↦ ‖c i‖ ^ 2) := rfl
  rw [hcomp, ← Measure.map_map measurable_dirichletNormalize (by fun_prop), hsq]
  exact map_dirichletNormalize_pi_gammaMeasure (fun _ ↦ one_pos) one_pos

end ComplexBornLaw

-- Non-vacuity witness on non-trivial blocks `Fin 2 ⊕ Fin 3`.
example :
    (dirichletMeasure (fun _ : Fin 2 ⊕ Fin 3 ↦ (1 : ℝ))).map dirichletBipartitionSplit =
      (betaMeasure 2 3).prod
        ((dirichletMeasure (fun _ : Fin 2 ↦ (1 : ℝ))).prod
          (dirichletMeasure (fun _ : Fin 3 ↦ (1 : ℝ)))) := by
  simpa using map_dirichletBipartitionSplit_dirichletMeasure
    (ι := Fin 2) (κ := Fin 3) (a := fun _ ↦ (1 : ℝ)) (fun _ ↦ one_pos)

end PaperLib.Probability
