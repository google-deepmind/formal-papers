module

public import PaperLib.NumericalAnalysis.SimplexSpline.Bivariate
public import PaperLib.NumericalAnalysis.SimplexSpline.SmoothingCofactor

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Fin.SuccPred

/-!
# Local Polynomiality and Cross-Knotline Smoothness of Bivariate Simplex Splines

Reusable Layer 3 regularity theory for planar bivariate simplex splines `bivSpline K` and
area-normalized splines `areaSpline A K` (Micchelli 1979; Cohen--Lyche--Riesenfeld 2013):
off-knotline local degree-`≤ d` polynomiality and $C^\infty$ smoothness, two-sided polynomial
representation across an isolated knotline `{ℓ = 0}`, and exact $C^{d + 1 - m}$ ($C^{d - m + 1}$)
cross-knotline smoothness when $m = \mathrm{knotCountOnLine}(K, \ell) \le d + 1$, proved via
Micchelli's recurrence and the Wang--Chui--Wang smoothing cofactor theorem.

## Main declarations

* `SimplexSpline.IsOffKnotLines`, `SimplexSpline.IsOffKnotLines_def`,
  `SimplexSpline.isOffKnotLines_iff`, `SimplexSpline.IsOffKnotLines.comp_succAbove`:
  predicate characterizing points off all knotlines spanned by distinct knot pairs.
* `SimplexSpline.bivSpline_eq_polyEval2_on_ball_off_knotlines`,
  `SimplexSpline.contDiffAt_bivSpline_of_isOffKnotLines`,
  `SimplexSpline.contDiffAt_areaSpline_of_isOffKnotLines`: local polynomiality and $C^\infty$
  regularity at off-knotline points.
* `SimplexSpline.exists_poly_two_sides_across_line`: two-sided degree-`≤ d` polynomial
  representation on the two open half-balls across an isolated knotline.
* `SimplexSpline.knotCountOnLine`, `SimplexSpline.knotCountOnLine_def`,
  `SimplexSpline.knotCountOnLine_comp_succAbove_of_eq_zero`,
  `SimplexSpline.knotCountOnLine_comp_succAbove_of_ne_zero`,
  `SimplexSpline.contDiffOn_bivSpline_across_line`,
  `SimplexSpline.contDiffOn_areaSpline_across_line`: knot multiplicity on a line and exact
  $C^{d + 1 - m}$ smoothness across a knotline containing $m \le d + 1$ knots.
* `SimplexSpline.xAxisLine`, `SimplexSpline.crossLineDegreeOneKnots`,
  `SimplexSpline.crossLineDegreeTwoKnots`, `SimplexSpline.exists_degree_one_cross_line_witness`,
  `SimplexSpline.exists_degree_two_cross_line_witness`: concrete nontrivial degree-$1$ ($C^0$) and
  degree-$2$ ($C^1$) cross-knotline witnesses with $m = 2$ and strictly positive value on the line.

## References

* Salah Eddargani, Carla Manni, Hendrik Speleers, *Quadrature rules for splines of high
  smoothness on uniformly refined triangles*, arXiv:2412.06678 (2024) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Filter Finset Set
open scoped Topology

namespace SimplexSpline

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev Mv2 := MvPolynomial (Fin 2) ℝ

private noncomputable abbrev e0 : E2 := EuclideanSpace.single 0 1

private noncomputable abbrev e1 : E2 := EuclideanSpace.single 1 1

/-! ### 1. Affine Signed-Area and Line-Geometry Helpers -/

section Helpers

private noncomputable def signedAreaAffine (u v : E2) : E2 →ᵃ[ℝ] ℝ where
  toFun := signedArea u v
  linear :=
    { toFun := fun z ↦ ((v 0 - u 0) * z 1 - (v 1 - u 1) * z 0) / 2
      map_add' := fun _ _ ↦ by simp only [PiLp.add_apply]; ring
      map_smul' := fun _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  map_vadd' _ _ := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    simp only [vadd_eq_add, signedArea_def, PiLp.add_apply]; ring

private lemma contDiff_signedArea (u v : E2) : ContDiff ℝ (⊤ : WithTop ℕ∞) (signedArea u v) :=
  contDiff_affineMap (signedAreaAffine u v)

private lemma mul_mem_restrictTotalDegree {d₁ d₂ : ℕ} {P Q : Mv2}
    (hP : P ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d₁)
    (hQ : Q ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d₂) :
    P * Q ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ (d₁ + d₂) := by
  rw [MvPolynomial.mem_restrictTotalDegree] at hP hQ ⊢
  exact (MvPolynomial.totalDegree_mul P Q).trans (Nat.add_le_add hP hQ)

private lemma c_mul_affineToMvPoly_mem {c : ℝ} (ℓ : E2 →ᵃ[ℝ] ℝ) :
    MvPolynomial.C c * affineToMvPoly ℓ ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1 := by
  rw [MvPolynomial.mem_restrictTotalDegree]
  exact (MvPolynomial.totalDegree_mul _ _).trans <| by
    simpa [MvPolynomial.totalDegree_C] using totalDegree_affineToMvPoly_le ℓ

private noncomputable def baryPolyComb (u v w : E2) (Pa Pb Pc : Mv2) : Mv2 :=
  let D := signedArea u v w
  Pa * (MvPolynomial.C D⁻¹ * affineToMvPoly (signedAreaAffine v w)) +
  Pb * (MvPolynomial.C D⁻¹ * affineToMvPoly (signedAreaAffine w u)) +
  Pc * (MvPolynomial.C D⁻¹ * affineToMvPoly (signedAreaAffine u v))

private lemma baryPolyComb_mem {d : ℕ} {u v w : E2} {Pa Pb Pc : Mv2}
    (hPa : Pa ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d)
    (hPb : Pb ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d)
    (hPc : Pc ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d) :
    baryPolyComb u v w Pa Pb Pc ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ (d + 1) :=
  Submodule.add_mem _ (Submodule.add_mem _
    (mul_mem_restrictTotalDegree hPa (c_mul_affineToMvPoly_mem _))
    (mul_mem_restrictTotalDegree hPb (c_mul_affineToMvPoly_mem _)))
    (mul_mem_restrictTotalDegree hPc (c_mul_affineToMvPoly_mem _))

private lemma polyEval2_baryPolyComb (u v w x : E2) (Pa Pb Pc : Mv2) :
    polyEval2 (baryPolyComb u v w Pa Pb Pc) x =
      (signedArea x v w / signedArea u v w) * polyEval2 Pa x +
      (signedArea u x w / signedArea u v w) * polyEval2 Pb x +
      (signedArea u v x / signedArea u v w) * polyEval2 Pc x := by
  dsimp only [baryPolyComb]
  simp only [map_add, Pi.add_apply, polyEval2_mul, polyEval2_affineToMvPoly]
  have hC : ∀ r : ℝ, polyEval2 (MvPolynomial.C r) x = r := fun r ↦ by
    rw [polyEval2_apply, MvPolynomial.eval_C]
  change polyEval2 Pa x * (polyEval2 (MvPolynomial.C (signedArea u v w)⁻¹) x * signedArea v w x) +
    polyEval2 Pb x * (polyEval2 (MvPolynomial.C (signedArea u v w)⁻¹) x * signedArea w u x) +
    polyEval2 Pc x * (polyEval2 (MvPolynomial.C (signedArea u v w)⁻¹) x * signedArea u v x) = _
  rw [hC, (signedArea_cycle x v w).symm,
    show signedArea u x w = signedArea w u x by rw [signedArea_cycle, signedArea_cycle]]; ring

private lemma affine_normal_pos {ℓ : E2 →ᵃ[ℝ] ℝ} (hℓ : ℓ.linear ≠ 0) :
    0 < ℓ.linear (ℓ.linear e0 • e0 + ℓ.linear e1 • e1) := by
  have hne : ℓ.linear e0 ≠ 0 ∨ ℓ.linear e1 ≠ 0 := by
    by_contra! h; apply hℓ; ext x
    rw [euclidean2_basis_expand x, map_add, map_smul, map_smul, h.1, h.2]; simp
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← sq, ← sq]
  rcases hne with h0 | h1 <;> positivity

private lemma signedArea_eq_mul_affine {ℓ : E2 →ᵃ[ℝ] ℝ} (hℓ : ℓ.linear ≠ 0) {u v : E2}
    (hu : ℓ u = 0) (hv : ℓ v = 0) (huv : u ≠ v) :
    ∃ κ : ℝ, κ ≠ 0 ∧ ∀ x : E2, signedArea u v x = κ * ℓ x := by
  let a := ℓ.linear e0; let b := ℓ.linear e1; let s := a ^ 2 + b ^ 2
  have hs : 0 < s := by
    simpa only [map_add, map_smul, smul_eq_mul, ← sq, a, b, s] using affine_normal_pos hℓ
  have hℓp : ∀ p : E2, ℓ p = a * (p 0 - u 0) + b * (p 1 - u 1) := fun p ↦ by
    have h1 : ℓ p = ℓ.linear (p - u) := by simpa [vadd_eq_add, hu] using ℓ.map_vadd u (p - u)
    rw [h1, euclidean2_basis_expand (p - u), map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp only [PiLp.sub_apply, a, b]; ring
  have hvu : a * (v 0 - u 0) + b * (v 1 - u 1) = 0 := by rw [← hℓp v, hv]
  let c := b * (v 0 - u 0) - a * (v 1 - u 1)
  have hdv : 0 < (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 := by
    have hne : v 0 - u 0 ≠ 0 ∨ v 1 - u 1 ≠ 0 := by
      by_contra! h
      exact huv (by ext i; fin_cases i <;> simp [sub_eq_zero.mp h.1, sub_eq_zero.mp h.2])
    rcases hne with h0 | h1 <;> positivity
  have hc : c ≠ 0 := fun hc0 ↦ by
    have hsq : c ^ 2 + (a * (v 0 - u 0) + b * (v 1 - u 1)) ^ 2 =
        s * ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) := by dsimp [c, s]; ring
    rw [hc0, hvu] at hsq; linarith [mul_pos hs hdv]
  refine ⟨c / (2 * s), div_ne_zero hc (by positivity), fun x ↦ ?_⟩
  rw [signedArea_def, hℓp x]; have hs2 : (2 * s : ℝ) ≠ 0 := by positivity
  field_simp [hs2]; dsimp [c, s]
  linear_combination -(b * (x 0 - u 0) - a * (x 1 - u 1)) * hvu

private lemma signedArea_ne_zero_of_affine_ne_zero {ℓ : E2 →ᵃ[ℝ] ℝ} (hℓ : ℓ.linear ≠ 0)
    {u v w : E2} (hu : ℓ u = 0) (hv : ℓ v = 0) (huv : u ≠ v) (hw : ℓ w ≠ 0) :
    signedArea u v w ≠ 0 :=
  let ⟨_, hκ, h⟩ := signedArea_eq_mul_affine hℓ hu hv huv; h w ▸ mul_ne_zero hκ hw

private lemma signedArea_div_eq_affine_div {ℓ : E2 →ᵃ[ℝ] ℝ} (hℓ : ℓ.linear ≠ 0)
    {u v w : E2} (hu : ℓ u = 0) (hv : ℓ v = 0) (huv : u ≠ v) (x : E2) :
    signedArea u v x / signedArea u v w = ℓ x / ℓ w :=
  let ⟨_, hκ, h⟩ := signedArea_eq_mul_affine hℓ hu hv huv
  by rw [h x, h w, mul_div_mul_left _ _ hκ]

private lemma bivSpline_recurrence_triple {d : ℕ} {K : Fin (d + 4) → E2}
    {a b c : Fin (d + 4)} (hD : signedArea (K a) (K b) (K c) ≠ 0) (x : E2) :
    bivSpline K x =
      (signedArea x (K b) (K c) / signedArea (K a) (K b) (K c)) *
        bivSpline (K ∘ a.succAbove) x +
      (signedArea (K a) x (K c) / signedArea (K a) (K b) (K c)) *
        bivSpline (K ∘ b.succAbove) x +
      (signedArea (K a) (K b) x / signedArea (K a) (K b) (K c)) *
        bivSpline (K ∘ c.succAbove) x := by
  have hab : a ≠ b := fun h ↦ hD (by rw [h, signedArea_self_left])
  have hbc : b ≠ c := fun h ↦ hD (by rw [h, signedArea_self_right])
  have hac : a ≠ c := fun h ↦ hD (by rw [h, signedArea_self_outer])
  have hsum3 : ∀ {M : Type} [AddCommMonoid M] (f : Fin (d + 4) → M),
      (∀ i, i ∉ ({a, b, c} : Finset (Fin (d + 4))) → f i = 0) → ∑ i, f i = f a + f b + f c :=
    fun f hf ↦ by
      rw [← sum_subset (subset_univ ({a, b, c} : Finset _)) (fun i _ hi ↦ hf i hi),
        sum_insert (by simp [hab, hac]), sum_insert (by simp [hbc]), sum_singleton, add_assoc]
  let D := signedArea (K a) (K b) (K c)
  let β : Fin (d + 4) → ℝ := fun i ↦
    if i = a then signedArea x (K b) (K c) / D
    else if i = b then signedArea (K a) x (K c) / D
    else if i = c then signedArea (K a) (K b) x / D else 0
  have hβ0 : ∀ i, i ∉ ({a, b, c} : Finset (Fin (d + 4))) → β i = 0 := fun i hi ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [β, hi.1, hi.2.1, hi.2.2]
  rw [bivSpline_recurrence ⟨a, b, c, hD⟩ x β
      (by rw [hsum3 β hβ0]
          simpa [β, D, hab.symm, hac.symm, hbc.symm] using sum_signedArea_div hD x)
      (by rw [hsum3 (fun i ↦ β i • K i) (fun i hi ↦ by rw [hβ0 i hi, zero_smul])]
          simpa [β, D, hab.symm, hac.symm, hbc.symm] using (sum_signedArea_smul hD x).symm),
    hsum3 (fun i ↦ β i * bivSpline (K ∘ i.succAbove) x) (fun i hi ↦ by rw [hβ0 i hi, zero_mul])]
  simp [β, D, hab.symm, hac.symm, hbc.symm]

private lemma exists_ball_same_sign_signedArea {u v x₀ : E2} (h : signedArea u v x₀ ≠ 0) :
    ∃ ε > 0, ∀ x ∈ Metric.ball x₀ ε,
      (0 < signedArea u v x ↔ 0 < signedArea u v x₀) ∧ signedArea u v x ≠ 0 := by
  have hc := (contDiff_signedArea u v).continuous.continuousAt (x := x₀)
  rcases lt_or_gt_of_ne h with hlt | hgt
  · obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (hc.preimage_mem_nhds (Iio_mem_nhds hlt))
    exact ⟨ε, hε, fun x hx ↦ ⟨iff_of_false (hsub hx).not_gt hlt.not_gt, (hsub hx).ne⟩⟩
  · obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (hc.preimage_mem_nhds (Ioi_mem_nhds hgt))
    exact ⟨ε, hε, fun x hx ↦ ⟨iff_of_true (hsub hx) hgt, (hsub hx).ne'⟩⟩

private lemma baseSpline_eq_of_same_signs {K : Fin 3 → E2} {x y : E2}
    (hx : ∀ i j : Fin 3, K i ≠ K j → signedArea (K i) (K j) x ≠ 0)
    (hy : ∀ i j : Fin 3, K i ≠ K j → signedArea (K i) (K j) y ≠ 0)
    (hsgn : ∀ i j : Fin 3, K i ≠ K j →
      (0 < signedArea (K i) (K j) x ↔ 0 < signedArea (K i) (K j) y)) :
    baseSpline K x = baseSpline K y := by
  rw [baseSpline_def, baseSpline_def]
  by_cases h0 : signedArea (K 0) (K 1) (K 2) = 0; · simp [h0]
  have hhp_ne : ∀ {u v z : E2}, signedArea u v z ≠ 0 →
      (halfPlanePos u v z ↔ 0 < signedArea u v z) := fun {u v z} hz ↦ ⟨fun hp ↦ by
    rw [halfPlanePos_def] at hp; rcases hp with hp | ⟨hp, -⟩ | ⟨hp, -, -⟩
    exacts [hp, absurd hp hz, absurd hp hz], fun hp ↦ by rw [halfPlanePos_def]; exact Or.inl hp⟩
  have hhp : ∀ i j : Fin 3, K i ≠ K j →
      (halfPlanePos (K i) (K j) x ↔ halfPlanePos (K i) (K j) y) :=
    fun i j hij ↦ (hhp_ne (hx i j hij)).trans ((hsgn i j hij).trans (hhp_ne (hy i j hij)).symm)
  have h01 : K 0 ≠ K 1 := fun h ↦ h0 (by rw [h, signedArea_self_left])
  have h12 : K 1 ≠ K 2 := fun h ↦ h0 (by rw [h, signedArea_self_right])
  have h20 : K 2 ≠ K 0 := fun h ↦ h0 (by rw [h, signedArea_self_outer])
  have hmem : memHalfOpenTriangle (K 0) (K 1) (K 2) x ↔
      memHalfOpenTriangle (K 0) (K 1) (K 2) y := by
    rw [memHalfOpenTriangle_def, memHalfOpenTriangle_def, hhp 0 1 h01, hhp 1 2 h12, hhp 2 0 h20,
      hhp 0 2 h20.symm, hhp 2 1 h12.symm, hhp 1 0 h01.symm]
  rw [ite_eq_right h0, ite_eq_right h0]
  by_cases hm : memHalfOpenTriangle (K 0) (K 1) (K 2) x
  · rw [ite_eq_left hm, ite_eq_left (hmem.mp hm)]
  · rw [ite_eq_right hm, ite_eq_right (mt hmem.mpr hm)]

private lemma exists_mem_ball_pos_and_neg_affine {ℓ : E2 →ᵃ[ℝ] ℝ} (hℓ : ℓ.linear ≠ 0)
    {x₀ : E2} (hx₀ : ℓ x₀ = 0) {ε : ℝ} (hε : 0 < ε) :
    (∃ y ∈ Metric.ball x₀ ε, ℓ y < 0) ∧ (∃ y ∈ Metric.ball x₀ ε, 0 < ℓ y) := by
  let v : E2 := ℓ.linear e0 • e0 + ℓ.linear e1 • e1
  have hv_pos : 0 < ℓ.linear v := affine_normal_pos hℓ
  have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr fun h ↦ by simp [h] at hv_pos
  let t : ℝ := ε / (2 * ‖v‖); have ht : 0 < t := div_pos hε (by positivity)
  have hℓt : ∀ s : ℝ, ℓ (x₀ + s • v) = s * ℓ.linear v := fun s ↦ by
    simpa [vadd_eq_add, add_comm, hx₀] using ℓ.map_vadd x₀ (s • v)
  have hball : ∀ s : ℝ, |s| = t → x₀ + s • v ∈ Metric.ball x₀ ε := fun s hs ↦ by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hs]
    dsimp [t]; rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hv_norm.ne']; linarith
  exact ⟨⟨x₀ + (-t) • v, hball (-t) (by rw [abs_neg, abs_of_pos ht]), by rw [hℓt]; nlinarith⟩,
    ⟨x₀ + t • v, hball t (abs_of_pos ht), by rw [hℓt]; exact mul_pos ht hv_pos⟩⟩

end Helpers

/-! ### 2. Off-Knotline Local Polynomiality and $C^\infty$ Regularity -/

section OffKnotLines

/-- Predicate asserting that `x` lies off all knotlines spanned by distinct pairs of knots in `K`.
-/
def IsOffKnotLines {n : ℕ} (K : Fin n → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ i j : Fin n, K i ≠ K j → signedArea (K i) (K j) x ≠ 0

/-- Definitional unfolding of `SimplexSpline.IsOffKnotLines`. -/
theorem IsOffKnotLines_def {n : ℕ} (K : Fin n → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    IsOffKnotLines K x = (∀ i j : Fin n, K i ≠ K j → signedArea (K i) (K j) x ≠ 0) := rfl

@[simp, grind =]
theorem isOffKnotLines_iff {n : ℕ} {K : Fin n → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} :
    IsOffKnotLines K x ↔ ∀ i j : Fin n, K i ≠ K j → signedArea (K i) (K j) x ≠ 0 := Iff.rfl

/-- Lying off all knotlines is preserved when removing a knot. -/
theorem IsOffKnotLines.comp_succAbove {n : ℕ} {K : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (h : IsOffKnotLines K x) (i : Fin (n + 1)) :
    IsOffKnotLines (K ∘ i.succAbove) x :=
  fun a b hab ↦ h (i.succAbove a) (i.succAbove b) hab

/-- **Off-knotline local polynomiality**: if `x₀` lies off all knotlines of `K`, then `bivSpline K`
agrees on an open ball around `x₀` with a bivariate polynomial of total degree at most `d`. -/
theorem bivSpline_eq_polyEval2_on_ball_off_knotlines {d : ℕ}
    (K : Fin (d + 3) → EuclideanSpace ℝ (Fin 2)) {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : IsOffKnotLines K x₀) :
    ∃ ε > 0, ∃ P ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d,
      ∀ x ∈ Metric.ball x₀ ε, bivSpline K x = polyEval2 P x := by
  induction d with
  | zero =>
    choose r hr_pos hr using fun p : Fin 3 × Fin 3 ↦
      (by
        by_cases hne : K p.1 = K p.2
        · exact ⟨1, zero_lt_one, fun _ _ h ↦ absurd hne h⟩
        · obtain ⟨ε, hε, hball⟩ := exists_ball_same_sign_signedArea (hx₀ p.1 p.2 hne)
          exact ⟨ε, hε, fun x hx _ ↦ hball x hx⟩ :
        ∃ ε > 0, ∀ x ∈ Metric.ball x₀ ε, K p.1 ≠ K p.2 →
          (0 < signedArea (K p.1) (K p.2) x ↔ 0 < signedArea (K p.1) (K p.2) x₀) ∧
          signedArea (K p.1) (K p.2) x ≠ 0)
    let ε := univ.inf' univ_nonempty r
    refine ⟨ε, (lt_inf'_iff _).mpr fun p _ ↦ hr_pos p, MvPolynomial.C (baseSpline K x₀),
      by rw [MvPolynomial.mem_restrictTotalDegree]; simp, fun x hx ↦ ?_⟩
    have hsub : ∀ p : Fin 3 × Fin 3, x ∈ Metric.ball x₀ (r p) := fun p ↦
      Metric.ball_subset_ball (inf'_le r (mem_univ p)) hx
    rw [bivSpline_zero, polyEval2_apply, MvPolynomial.eval_C]
    exact baseSpline_eq_of_same_signs (fun i j hij ↦ (hr (i, j) x (hsub (i, j)) hij).2) hx₀
      (fun i j hij ↦ (hr (i, j) x (hsub (i, j)) hij).1)
  | succ d ih =>
    by_cases hK : hasPositiveArea K
    · obtain ⟨a, b, c, hD⟩ := hK
      obtain ⟨εa, hεa, Pa, hPa, ha⟩ := ih (K ∘ a.succAbove) (hx₀.comp_succAbove a)
      obtain ⟨εb, hεb, Pb, hPb, hb⟩ := ih (K ∘ b.succAbove) (hx₀.comp_succAbove b)
      obtain ⟨εc, hεc, Pc, hPc, hc⟩ := ih (K ∘ c.succAbove) (hx₀.comp_succAbove c)
      refine ⟨min εa (min εb εc), lt_min hεa (lt_min hεb hεc),
        baryPolyComb (K a) (K b) (K c) Pa Pb Pc, baryPolyComb_mem hPa hPb hPc, fun x hx ↦ ?_⟩
      rw [bivSpline_recurrence_triple hD x,
        ha x (Metric.ball_subset_ball (min_le_left _ _) hx),
        hb x (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hx),
        hc x (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hx),
        polyEval2_baryPolyComb]
    · exact ⟨1, zero_lt_one, 0, Submodule.zero_mem _, fun x _ ↦ by
        rw [bivSpline_eq_zero_of_not_hasPositiveArea hK, map_zero, Pi.zero_apply]⟩

/-- Every bivariate simplex spline is $C^\infty$ at any point lying off all its knotlines. -/
theorem contDiffAt_bivSpline_of_isOffKnotLines {d : ℕ}
    (K : Fin (d + 3) → EuclideanSpace ℝ (Fin 2)) {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : IsOffKnotLines K x₀) :
    ContDiffAt ℝ (⊤ : WithTop ℕ∞) (bivSpline K) x₀ := by
  obtain ⟨ε, hε, P, _, hP⟩ := bivSpline_eq_polyEval2_on_ball_off_knotlines K hx₀
  exact (contDiff_polyEval2 P).contDiffAt.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ hε) fun x hx ↦ hP x hx)

/-- Every area-normalized bivariate simplex spline is $C^\infty$ at any off-knotline point. -/
theorem contDiffAt_areaSpline_of_isOffKnotLines {d : ℕ} (A : ℝ)
    (K : Fin (d + 3) → EuclideanSpace ℝ (Fin 2)) {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : IsOffKnotLines K x₀) :
    ContDiffAt ℝ (⊤ : WithTop ℕ∞) (areaSpline A K) x₀ := by
  rw [show areaSpline A K = fun x ↦ A * bivSpline K x from funext (areaSpline_def A K)]
  exact contDiffAt_const.mul (contDiffAt_bivSpline_of_isOffKnotLines K hx₀)

end OffKnotLines

/-! ### 3. Two-Sided Polynomial Representation Across a Knotline -/

section TwoSidedPoly

/-- **Two-sided polynomial representation across a knotline**: if `ℓ.linear ≠ 0`, `ℓ x₀ = 0`, and
`x₀` lies on no other knotline of `K`, then on a small open ball around `x₀`, `bivSpline K` agrees
with a degree-`≤ d` polynomial `Pm` on `{ℓ < 0}` and a degree-`≤ d` polynomial `Pp` on `{0 < ℓ}`.
-/
theorem exists_poly_two_sides_across_line {d : ℕ}
    (K : Fin (d + 3) → EuclideanSpace ℝ (Fin 2))
    {ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ} (hℓ : ℓ.linear ≠ 0)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : ℓ x₀ = 0)
    (hother : ∀ i j : Fin (d + 3), K i ≠ K j → ¬ (ℓ (K i) = 0 ∧ ℓ (K j) = 0) →
      signedArea (K i) (K j) x₀ ≠ 0) :
    ∃ ε > 0, ∃ Pm ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d,
      ∃ Pp ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d,
        ∀ x ∈ Metric.ball x₀ ε,
          (ℓ x < 0 → bivSpline K x = polyEval2 Pm x) ∧
          (0 < ℓ x → bivSpline K x = polyEval2 Pp x) := by
  induction d with
  | zero =>
    choose r hr_pos hr using fun p : Fin 3 × Fin 3 ↦
      (by
        by_cases hcond : K p.1 ≠ K p.2 ∧ ¬ (ℓ (K p.1) = 0 ∧ ℓ (K p.2) = 0)
        · obtain ⟨ε, hε, hball⟩ := exists_ball_same_sign_signedArea (hother p.1 p.2 hcond.1 hcond.2)
          exact ⟨ε, hε, fun x hx _ _ ↦ hball x hx⟩
        · exact ⟨1, zero_lt_one, fun _ _ h1 h2 ↦ absurd ⟨h1, h2⟩ hcond⟩ :
        ∃ ε > 0, ∀ x ∈ Metric.ball x₀ ε, K p.1 ≠ K p.2 → ¬ (ℓ (K p.1) = 0 ∧ ℓ (K p.2) = 0) →
          (0 < signedArea (K p.1) (K p.2) x ↔ 0 < signedArea (K p.1) (K p.2) x₀) ∧
          signedArea (K p.1) (K p.2) x ≠ 0)
    let ε := univ.inf' univ_nonempty r
    have hε : 0 < ε := (lt_inf'_iff _).mpr fun p _ ↦ hr_pos p
    obtain ⟨⟨ym, hym_ball, hym_neg⟩, ⟨yp, hyp_ball, hyp_pos⟩⟩ :=
      exists_mem_ball_pos_and_neg_affine hℓ hx₀ hε
    have hne_side : ∀ {z : E2}, z ∈ Metric.ball x₀ ε → ℓ z ≠ 0 →
        ∀ i j : Fin 3, K i ≠ K j → signedArea (K i) (K j) z ≠ 0 := fun {z} hz hℓz i j hij ↦ by
      by_cases hon : ℓ (K i) = 0 ∧ ℓ (K j) = 0
      · exact signedArea_ne_zero_of_affine_ne_zero hℓ hon.1 hon.2 hij hℓz
      · exact (hr (i, j) z (Metric.ball_subset_ball (inf'_le r (mem_univ (i, j))) hz) hij hon).2
    have hsame_side : ∀ {x y : E2}, x ∈ Metric.ball x₀ ε → y ∈ Metric.ball x₀ ε →
        0 < ℓ x * ℓ y → ∀ i j : Fin 3, K i ≠ K j →
          (0 < signedArea (K i) (K j) x ↔ 0 < signedArea (K i) (K j) y) :=
      fun {x y} hx hy hprod i j hij ↦ by
        by_cases hon : ℓ (K i) = 0 ∧ ℓ (K j) = 0
        · obtain ⟨κ, hκ, hκeq⟩ := signedArea_eq_mul_affine hℓ hon.1 hon.2 hij
          rw [hκeq x, hκeq y]
          have hℓx : ℓ x ≠ 0 := fun h ↦ by simp [h] at hprod
          rcases lt_or_gt_of_ne hκ with hκ' | hκ' <;>
            rcases lt_or_gt_of_ne hℓx with hx' | hx' <;>
            constructor <;> intro h <;> nlinarith
        · exact ((hr (i, j) x (Metric.ball_subset_ball (inf'_le r (mem_univ (i, j))) hx)
              hij hon).1).trans
            ((hr (i, j) y (Metric.ball_subset_ball (inf'_le r (mem_univ (i, j))) hy)
              hij hon).1).symm
    refine ⟨ε, hε, MvPolynomial.C (baseSpline K ym),
      by rw [MvPolynomial.mem_restrictTotalDegree]; simp,
      MvPolynomial.C (baseSpline K yp),
      by rw [MvPolynomial.mem_restrictTotalDegree]; simp, fun x hx ↦ ⟨fun hℓx ↦ ?_, fun hℓx ↦ ?_⟩⟩
    · rw [bivSpline_zero, polyEval2_apply, MvPolynomial.eval_C]
      exact baseSpline_eq_of_same_signs (hne_side hx hℓx.ne) (hne_side hym_ball hym_neg.ne)
        (hsame_side hx hym_ball (mul_pos_of_neg_of_neg hℓx hym_neg))
    · rw [bivSpline_zero, polyEval2_apply, MvPolynomial.eval_C]
      exact baseSpline_eq_of_same_signs (hne_side hx hℓx.ne') (hne_side hyp_ball hyp_pos.ne')
        (hsame_side hx hyp_ball (mul_pos hℓx hyp_pos))
  | succ d ih =>
    by_cases hK : hasPositiveArea K
    · obtain ⟨a, b, c, hD⟩ := hK
      have hsub : ∀ m : Fin (d + 4), ∀ i j : Fin (d + 3),
          (K ∘ m.succAbove) i ≠ (K ∘ m.succAbove) j →
          ¬ (ℓ ((K ∘ m.succAbove) i) = 0 ∧ ℓ ((K ∘ m.succAbove) j) = 0) →
          signedArea ((K ∘ m.succAbove) i) ((K ∘ m.succAbove) j) x₀ ≠ 0 :=
        fun m i j hij hon ↦ hother (m.succAbove i) (m.succAbove j) hij hon
      obtain ⟨εa, hεa, Pam, hPam, Pap, hPap, ha⟩ := ih (K ∘ a.succAbove) (hsub a)
      obtain ⟨εb, hεb, Pbm, hPbm, Pbp, hPbp, hb⟩ := ih (K ∘ b.succAbove) (hsub b)
      obtain ⟨εc, hεc, Pcm, hPcm, Pcp, hPcp, hc⟩ := ih (K ∘ c.succAbove) (hsub c)
      refine ⟨min εa (min εb εc), lt_min hεa (lt_min hεb hεc),
        baryPolyComb (K a) (K b) (K c) Pam Pbm Pcm, baryPolyComb_mem hPam hPbm hPcm,
        baryPolyComb (K a) (K b) (K c) Pap Pbp Pcp, baryPolyComb_mem hPap hPbp hPcp,
        fun x hx ↦ ?_⟩
      have hxa := Metric.ball_subset_ball (min_le_left _ _) hx
      have hxb := Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hx
      have hxc := Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hx
      exact ⟨fun hℓx ↦ by
        rw [bivSpline_recurrence_triple hD x, (ha x hxa).1 hℓx, (hb x hxb).1 hℓx,
          (hc x hxc).1 hℓx, polyEval2_baryPolyComb],
        fun hℓx ↦ by
        rw [bivSpline_recurrence_triple hD x, (ha x hxa).2 hℓx, (hb x hxb).2 hℓx,
          (hc x hxc).2 hℓx, polyEval2_baryPolyComb]⟩
    · exact ⟨1, zero_lt_one, 0, Submodule.zero_mem _, 0, Submodule.zero_mem _, fun x _ ↦
        ⟨fun _ ↦ by rw [bivSpline_eq_zero_of_not_hasPositiveArea hK, map_zero, Pi.zero_apply],
         fun _ ↦ by rw [bivSpline_eq_zero_of_not_hasPositiveArea hK, map_zero, Pi.zero_apply]⟩⟩

end TwoSidedPoly

/-! ### 4. Exact $C^{d-m+1}$ Smoothness Across a Knotline -/

section AcrossLine

/-- Number of knot indices `i : Fin n` for which `K i` lies on the line `{x | ℓ x = 0}`. -/
noncomputable def knotCountOnLine {n : ℕ} (K : Fin n → EuclideanSpace ℝ (Fin 2))
    (ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) : ℕ :=
  have := Classical.decPred fun i : Fin n ↦ ℓ (K i) = 0
  (Finset.univ.filter fun i : Fin n ↦ ℓ (K i) = 0).card

/-- Definitional unfolding of `SimplexSpline.knotCountOnLine`. -/
theorem knotCountOnLine_def {n : ℕ} (K : Fin n → EuclideanSpace ℝ (Fin 2))
    (ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    knotCountOnLine K ℓ =
      (have := Classical.decPred fun i : Fin n ↦ ℓ (K i) = 0
       (Finset.univ.filter fun i : Fin n ↦ ℓ (K i) = 0).card) := rfl

private lemma knotCountOnLine_eq_card_filter {n : ℕ} (K : Fin n → E2) (ℓ : E2 →ᵃ[ℝ] ℝ)
    [DecidablePred fun i : Fin n ↦ ℓ (K i) = 0] :
    knotCountOnLine K ℓ = (Finset.univ.filter fun i : Fin n ↦ ℓ (K i) = 0).card := by
  rw [knotCountOnLine_def]
  exact congrArg Finset.card (Finset.filter_congr_decidable Finset.univ _ _)

private lemma knotCountOnLine_comp_succAbove_eq_card_erase {n : ℕ}
    (K : Fin (n + 1) → E2) (ℓ : E2 →ᵃ[ℝ] ℝ) (i : Fin (n + 1))
    [DecidablePred fun j : Fin (n + 1) ↦ ℓ (K j) = 0] :
    knotCountOnLine (K ∘ i.succAbove) ℓ =
      ((Finset.univ.filter fun j : Fin (n + 1) ↦ ℓ (K j) = 0).erase i).card := by
  classical
  rw [knotCountOnLine_eq_card_filter]
  have hmap :
      (Finset.univ.filter fun j : Fin n ↦ ℓ ((K ∘ i.succAbove) j) = 0).map
          ⟨i.succAbove, Fin.succAbove_right_injective⟩ =
        (Finset.univ.filter fun j : Fin (n + 1) ↦ ℓ (K j) = 0).erase i := by
    ext k
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Function.comp_apply, Finset.mem_erase]
    exact ⟨fun ⟨j, hj, h⟩ ↦ h ▸ ⟨Fin.succAbove_ne i j, hj⟩,
      fun ⟨hne, hk⟩ ↦ let ⟨j, hj⟩ := Fin.exists_succAbove_eq hne; ⟨j, hj.symm ▸ hk, hj⟩⟩
  rw [← Finset.card_map ⟨i.succAbove, Fin.succAbove_right_injective⟩, hmap]

/-- Removing a knot lying on `{ℓ = 0}` decreases `knotCountOnLine` by `1`. -/
theorem knotCountOnLine_comp_succAbove_of_eq_zero {n : ℕ}
    (K : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) {ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ}
    {i : Fin (n + 1)} (hi : ℓ (K i) = 0) :
    knotCountOnLine (K ∘ i.succAbove) ℓ + 1 = knotCountOnLine K ℓ := by
  classical
  rw [knotCountOnLine_comp_succAbove_eq_card_erase, knotCountOnLine_eq_card_filter]
  exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

/-- Removing a knot lying off `{ℓ = 0}` preserves `knotCountOnLine`. -/
theorem knotCountOnLine_comp_succAbove_of_ne_zero {n : ℕ}
    (K : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) {ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ}
    {i : Fin (n + 1)} (hi : ℓ (K i) ≠ 0) :
    knotCountOnLine (K ∘ i.succAbove) ℓ = knotCountOnLine K ℓ := by
  classical
  rw [knotCountOnLine_comp_succAbove_eq_card_erase, knotCountOnLine_eq_card_filter,
    Finset.erase_eq_of_notMem (by simp [hi])]

private lemma exists_not_on_line_of_knotCountOnLine_lt {n : ℕ}
    {K : Fin n → E2} {ℓ : E2 →ᵃ[ℝ] ℝ} (h : knotCountOnLine K ℓ < n) :
    ∃ c : Fin n, ℓ (K c) ≠ 0 := by
  classical
  by_contra! hall
  rw [knotCountOnLine_eq_card_filter] at h
  have heq : (Finset.univ.filter fun i : Fin n ↦ ℓ (K i) = 0) = Finset.univ := by
    ext i; simp [hall i]
  rw [heq, Finset.card_univ, Fintype.card_fin] at h; exact lt_irrefl n h

private lemma two_le_knotCountOnLine_of_pair {n : ℕ} {K : Fin n → E2} {ℓ : E2 →ᵃ[ℝ] ℝ}
    {a b : Fin n} (hab : K a ≠ K b) (ha : ℓ (K a) = 0) (hb : ℓ (K b) = 0) :
    2 ≤ knotCountOnLine K ℓ := by
  classical
  rw [knotCountOnLine_eq_card_filter]
  have hsub : ({a, b} : Finset (Fin n)) ⊆ Finset.univ.filter fun i : Fin n ↦ ℓ (K i) = 0 := by
    intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp [ha, hb]
  exact (Finset.card_pair fun h ↦ hab (congrArg K h)).symm.trans_le (Finset.card_le_card hsub)

private lemma eq_polyEval2_on_line_of_continuousOn {ℓ : E2 →ᵃ[ℝ] ℝ} (hℓ : ℓ.linear ≠ 0)
    {x₀ : E2} {ε : ℝ} {g : E2 → ℝ} {Qp : Mv2}
    (hg : ContinuousOn g (Metric.ball x₀ ε))
    (hpos : ∀ x ∈ Metric.ball x₀ ε, 0 < ℓ x → g x = polyEval2 Qp x)
    {x : E2} (hx : x ∈ Metric.ball x₀ ε) (hℓx : ℓ x = 0) :
    g x = polyEval2 Qp x := by
  let v : E2 := ℓ.linear e0 • e0 + ℓ.linear e1 • e1
  have hv_pos : 0 < ℓ.linear v := affine_normal_pos hℓ
  let φ : ℝ → E2 := fun t ↦ x + t • v
  have hc : Continuous φ := continuous_const.add (continuous_id.smul continuous_const)
  have hφ : Tendsto φ (nhdsWithin 0 (Ioi 0)) (𝓝 x) :=
    (by simpa [φ] using hc.continuousAt.tendsto (x := (0 : ℝ)) :
      Tendsto φ (𝓝 0) (𝓝 x)).mono_left nhdsWithin_le_nhds
  have hev : (g ∘ φ) =ᶠ[nhdsWithin 0 (Ioi 0)] (polyEval2 Qp ∘ φ) := by
    filter_upwards [hφ.eventually (Metric.isOpen_ball.mem_nhds hx), self_mem_nhdsWithin] with
      t ht ht0
    refine hpos (φ t) ht ?_
    have hℓt : ℓ (φ t) = t * ℓ.linear v := by
      simpa [φ, vadd_eq_add, add_comm, hℓx] using ℓ.map_vadd x (t • v)
    rw [hℓt]; exact mul_pos ht0 hv_pos
  exact tendsto_nhds_unique
    ((hg.continuousAt (Metric.isOpen_ball.mem_nhds hx)).tendsto.comp hφ)
    (((contDiff_polyEval2 Qp).continuous.continuousAt.tendsto.comp hφ).congr' hev.symm)

private lemma contDiffOn_mul_affine_of_factor {r : ℕ} {ℓ : E2 →ᵃ[ℝ] ℝ}
    {x₀ : E2} {ε : ℝ} {g : E2 → ℝ} {Qm Qp R : Mv2}
    (htwo : ∀ x ∈ Metric.ball x₀ ε,
      (ℓ x < 0 → g x = polyEval2 Qm x) ∧ (0 < ℓ x → g x = polyEval2 Qp x))
    (hfac : Qp - Qm = affineToMvPoly ℓ ^ r * R) :
    ContDiffOn ℝ r (fun x ↦ ℓ x * g x) (Metric.ball x₀ ε) := by
  refine ((((contDiff_affineMap ℓ).mul (contDiff_polyEval2 Qm)).of_le le_top).add
    (contDiff_mul_posPow_affine ((contDiff_polyEval2 R).of_le le_top) ℓ)).contDiffOn.congr
      fun x hx ↦ ?_
  rcases lt_trichotomy (ℓ x) 0 with hlt | heq | hgt
  · rw [(htwo x hx).1 hlt, posPow_of_neg hlt, mul_zero, add_zero]
  · rw [heq, zero_mul, zero_mul, zero_add, posPow_succ_zero, mul_zero]
  · have hdiff : polyEval2 Qp x - polyEval2 Qm x = ℓ x ^ r * polyEval2 R x := by
      rw [← Pi.sub_apply, ← map_sub, hfac, polyEval2_mul, polyEval2_pow, polyEval2_affineToMvPoly]
    rw [(htwo x hx).2 hgt, posPow_of_nonneg hgt.le, pow_succ']; linear_combination ℓ x * hdiff

private lemma contDiffOn_bivSpline_of_isOffKnotLines {d : ℕ} (r : ℕ)
    (K : Fin (d + 3) → E2) {x₀ : E2} (hx₀ : IsOffKnotLines K x₀) :
    ∃ ε > 0, ContDiffOn ℝ r (bivSpline K) (Metric.ball x₀ ε) := by
  obtain ⟨ε, hε, P, _, hP⟩ := bivSpline_eq_polyEval2_on_ball_off_knotlines K hx₀
  exact ⟨ε, hε, ((contDiff_polyEval2 P).of_le le_top).contDiffOn.congr fun x hx ↦ hP x hx⟩

/-- **Exact $C^{d-m+1}$ cross-knotline smoothness of bivariate simplex splines**:
if `ℓ.linear ≠ 0`, `ℓ x₀ = 0`, `x₀` lies on no other knotline of `K`, and at most `d + 1` knots
of `K` lie on `{ℓ = 0}`, then `bivSpline K` is `C^{d + 1 - m}` (equivalently `C^{d - m + 1}` in
`ℤ`, where `m = knotCountOnLine K ℓ`) on an open ball around `x₀`. -/
theorem contDiffOn_bivSpline_across_line {d : ℕ}
    (K : Fin (d + 3) → EuclideanSpace ℝ (Fin 2))
    {ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ} (hℓ : ℓ.linear ≠ 0)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : ℓ x₀ = 0)
    (hother : ∀ i j : Fin (d + 3), K i ≠ K j → ¬ (ℓ (K i) = 0 ∧ ℓ (K j) = 0) →
      signedArea (K i) (K j) x₀ ≠ 0)
    (hm : knotCountOnLine K ℓ ≤ d + 1) :
    ∃ ε > 0, ContDiffOn ℝ (d + 1 - knotCountOnLine K ℓ : ℕ)
      (bivSpline K) (Metric.ball x₀ ε) := by
  induction d with
  | zero =>
    exact contDiffOn_bivSpline_of_isOffKnotLines _ K fun i j hij ↦
      hother i j hij fun hon ↦ by have := two_le_knotCountOnLine_of_pair hij hon.1 hon.2; omega
  | succ d ih =>
    by_cases hpair : ∃ a b : Fin (d + 4), K a ≠ K b ∧ ℓ (K a) = 0 ∧ ℓ (K b) = 0
    · obtain ⟨a, b, hab, ha0, hb0⟩ := hpair
      have hm2 : 2 ≤ knotCountOnLine K ℓ := two_le_knotCountOnLine_of_pair hab ha0 hb0
      obtain ⟨c, hc0⟩ :=
        exists_not_on_line_of_knotCountOnLine_lt (by omega : knotCountOnLine K ℓ < d + 4)
      have hD : signedArea (K a) (K b) (K c) ≠ 0 :=
        signedArea_ne_zero_of_affine_ne_zero hℓ ha0 hb0 hab hc0
      have hsub : ∀ m : Fin (d + 4), ∀ i j : Fin (d + 3),
          (K ∘ m.succAbove) i ≠ (K ∘ m.succAbove) j →
          ¬ (ℓ ((K ∘ m.succAbove) i) = 0 ∧ ℓ ((K ∘ m.succAbove) j) = 0) →
          signedArea ((K ∘ m.succAbove) i) ((K ∘ m.succAbove) j) x₀ ≠ 0 :=
        fun m i j hij hon ↦ hother (m.succAbove i) (m.succAbove j) hij hon
      have hma := knotCountOnLine_comp_succAbove_of_eq_zero K ha0
      have hmb := knotCountOnLine_comp_succAbove_of_eq_zero K hb0
      have hmc := knotCountOnLine_comp_succAbove_of_ne_zero K hc0
      obtain ⟨εa, hεa, hcd_a⟩ := ih (K ∘ a.succAbove) (hsub a) (by omega)
      obtain ⟨εb, hεb, hcd_b⟩ := ih (K ∘ b.succAbove) (hsub b) (by omega)
      rw [show d + 1 - knotCountOnLine (K ∘ a.succAbove) ℓ =
          d + 1 + 1 - knotCountOnLine K ℓ by omega] at hcd_a
      rw [show d + 1 - knotCountOnLine (K ∘ b.succAbove) ℓ =
          d + 1 + 1 - knotCountOnLine K ℓ by omega] at hcd_b
      obtain ⟨εc₀, hεc₀, Qm, _, Qp, _, htwo⟩ :=
        exists_poly_two_sides_across_line (K ∘ c.succAbove) hℓ hx₀ (hsub c)
      have hterm_c : ∃ εc > 0, ContDiffOn ℝ (d + 1 + 1 - knotCountOnLine K ℓ : ℕ)
          (fun x ↦ ℓ x * bivSpline (K ∘ c.succAbove) x) (Metric.ball x₀ εc) := by
        by_cases hmtop : knotCountOnLine K ℓ = d + 2
        · refine ⟨εc₀, hεc₀, ?_⟩
          rw [show d + 1 + 1 - knotCountOnLine K ℓ = 0 by omega]
          exact contDiffOn_mul_affine_of_factor (R := Qp - Qm) htwo (by simp)
        · obtain ⟨εc₁, hεc₁, hcd_c⟩ := ih (K ∘ c.succAbove) (hsub c) (by omega)
          let εc := min εc₀ εc₁; have hεc : 0 < εc := lt_min hεc₀ hεc₁
          have htwo' := fun x hx ↦ htwo x (Metric.ball_subset_ball (min_le_left εc₀ εc₁) hx)
          have hcd_c' := hcd_c.mono (Metric.ball_subset_ball (min_le_right εc₀ εc₁))
          have hpiece : ContDiffOn ℝ (d + 1 - knotCountOnLine (K ∘ c.succAbove) ℓ : ℕ)
              (fun x ↦ if 0 ≤ ℓ x then polyEval2 (Qp - Qm) x else 0) (Metric.ball x₀ εc) := by
            refine (hcd_c'.sub ((contDiff_polyEval2 Qm).of_le le_top).contDiffOn).congr
              fun x hx ↦ ?_
            rcases lt_trichotomy (ℓ x) 0 with hlt | heq | hgt
            · simp only [not_le.mpr hlt, ↓reduceIte, (htwo' x hx).1 hlt, sub_self]
            · simp only [heq.symm.le, ↓reduceIte, map_sub, Pi.sub_apply]
              rw [eq_polyEval2_on_line_of_continuousOn hℓ hcd_c'.continuousOn
                (fun y hy ↦ (htwo' y hy).2) hx heq]
            · simp only [hgt.le, ↓reduceIte, (htwo' x hx).2 hgt, map_sub, Pi.sub_apply]
          obtain ⟨R, hR⟩ := dvd_pow_of_contDiffOn_piecewise_line hℓ Metric.isOpen_ball
            ⟨x₀, Metric.mem_ball_self hεc, hx₀⟩ hpiece
          refine ⟨εc, hεc, ?_⟩
          rw [show d + 1 + 1 - knotCountOnLine K ℓ =
              (d + 1 - knotCountOnLine (K ∘ c.succAbove) ℓ) + 1 by omega]
          exact contDiffOn_mul_affine_of_factor htwo' hR
      obtain ⟨εc, hεc, hcd_c⟩ := hterm_c
      have hw_a : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun x ↦ signedArea (K b) (K c) x /
          signedArea (K a) (K b) (K c)) := (contDiff_signedArea (K b) (K c)).div_const _
      have hw_b : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun x ↦ signedArea (K c) (K a) x /
          signedArea (K a) (K b) (K c)) := (contDiff_signedArea (K c) (K a)).div_const _
      refine ⟨min εa (min εb εc), lt_min hεa (lt_min hεb hεc),
        ((((hw_a.of_le le_top).contDiffOn.mul
              (hcd_a.mono (Metric.ball_subset_ball (min_le_left _ _)))).add
            ((hw_b.of_le le_top).contDiffOn.mul
              (hcd_b.mono (Metric.ball_subset_ball
                ((min_le_right _ _).trans (min_le_left _ _)))))).add
          ((contDiffOn_const (c := (ℓ (K c))⁻¹)).mul
            (hcd_c.mono (Metric.ball_subset_ball
              ((min_le_right _ _).trans (min_le_right _ _)))))).congr fun x _ ↦ ?_⟩
      rw [bivSpline_recurrence_triple hD x, signedArea_div_eq_affine_div hℓ ha0 hb0 hab x,
        (signedArea_cycle x (K b) (K c)).symm,
        show signedArea (K a) x (K c) = signedArea (K c) (K a) x by
          rw [signedArea_cycle, signedArea_cycle]]; ring
    · push Not at hpair
      exact contDiffOn_bivSpline_of_isOffKnotLines _ K fun i j hij ↦
        hother i j hij fun hon ↦ hpair i j hij hon.1 hon.2

/-- **Exact $C^{d-m+1}$ cross-knotline smoothness of area-normalized bivariate simplex splines**:
if `ℓ.linear ≠ 0`, `ℓ x₀ = 0`, `x₀` lies on no other knotline of `K`, and at most `d + 1` knots
of `K` lie on `{ℓ = 0}`, then `areaSpline A K` is `C^{d + 1 - m}` on an open ball around `x₀`. -/
theorem contDiffOn_areaSpline_across_line {d : ℕ} (A : ℝ)
    (K : Fin (d + 3) → EuclideanSpace ℝ (Fin 2))
    {ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ} (hℓ : ℓ.linear ≠ 0)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : ℓ x₀ = 0)
    (hother : ∀ i j : Fin (d + 3), K i ≠ K j → ¬ (ℓ (K i) = 0 ∧ ℓ (K j) = 0) →
      signedArea (K i) (K j) x₀ ≠ 0)
    (hm : knotCountOnLine K ℓ ≤ d + 1) :
    ∃ ε > 0, ContDiffOn ℝ (d + 1 - knotCountOnLine K ℓ : ℕ)
      (areaSpline A K) (Metric.ball x₀ ε) := by
  obtain ⟨ε, hε, hcd⟩ := contDiffOn_bivSpline_across_line K hℓ hx₀ hother hm
  refine ⟨ε, hε, ?_⟩
  rw [show areaSpline A K = fun x ↦ A * bivSpline K x from funext (areaSpline_def A K)]
  exact contDiffOn_const.mul hcd

end AcrossLine

/-! ### 5. Concrete Nontrivial Cross-Knotline Smoothness Witnesses -/

section Witnesses

/-- Coordinate-0 projection affine functional `x ↦ x 0` whose zero set is the vertical axis. -/
noncomputable def xAxisLine : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap.toAffineMap

/-- Definitional unfolding of `SimplexSpline.xAxisLine`. -/
theorem xAxisLine_def :
    xAxisLine = (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap.toAffineMap := rfl

/-- Four planar knots `(0,0), (0,1), (1,0), (-1,0)` with two knots on `x = 0` (degree `1`, `C^0`).
-/
noncomputable def crossLineDegreeOneKnots : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0]]

/-- Definitional unfolding of `SimplexSpline.crossLineDegreeOneKnots`. -/
theorem crossLineDegreeOneKnots_def : crossLineDegreeOneKnots =
    ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![0, 1],
      WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0]] := rfl

/-- Five planar knots `(0,0), (0,1), (1,0), (-1,0), (2,1)` with two knots on `x = 0` (degree `2`,
`C^1`). -/
noncomputable def crossLineDegreeTwoKnots : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 0],
    WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![2, 1]]

/-- Definitional unfolding of `SimplexSpline.crossLineDegreeTwoKnots`. -/
theorem crossLineDegreeTwoKnots_def : crossLineDegreeTwoKnots =
    ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 0],
      WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![2, 1]] := rfl

private lemma xAxisLine_linear_ne_zero : xAxisLine.linear ≠ 0 := fun h ↦ by
  simpa [xAxisLine_def, e0] using congrArg (fun f : E2 →ₗ[ℝ] ℝ ↦ f e0) h

private lemma crossLineDegreeOne_val :
    bivSpline crossLineDegreeOneKnots (WithLp.toLp 2 ![0, (1 / 2 : ℝ)]) = 1 / 2 := by
  set x₀ : E2 := WithLp.toLp 2 ![0, (1 / 2 : ℝ)]
  have hpos : hasPositiveArea crossLineDegreeOneKnots :=
    ⟨0, 1, 2, by simp [crossLineDegreeOneKnots_def, signedArea_def]⟩
  let β : Fin 4 → ℝ := ![1 / 2, 1 / 2, 0, 0]
  rw [bivSpline_recurrence hpos x₀ β (by rw [Fin.sum_univ_four]; norm_num [β])
      (by ext j; rw [Fin.sum_univ_four]; fin_cases j <;> simp [β, crossLineDegreeOneKnots_def, x₀]),
    Fin.sum_univ_four]
  have h0 : bivSpline (crossLineDegreeOneKnots ∘ (0 : Fin 4).succAbove) x₀ = 1 := by
    rw [bivSpline_zero, baseSpline_def]
    have hA : signedArea (crossLineDegreeOneKnots 1) (crossLineDegreeOneKnots 2)
        (crossLineDegreeOneKnots 3) = -1 := by
      simp [crossLineDegreeOneKnots_def, signedArea_def]; norm_num
    have hmem : memHalfOpenTriangle (crossLineDegreeOneKnots 1) (crossLineDegreeOneKnots 2)
        (crossLineDegreeOneKnots 3) x₀ :=
      memHalfOpenTriangle_of_pos_barycentric (by linarith)
        (by rw [hA]; simp [crossLineDegreeOneKnots_def, x₀, signedArea_def]; norm_num)
        (by rw [hA]; simp [crossLineDegreeOneKnots_def, x₀, signedArea_def]; norm_num)
        (by rw [hA]; simp [crossLineDegreeOneKnots_def, x₀, signedArea_def]; norm_num)
    simp only [Function.comp_apply, Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show (2 : Fin 3).succ = (3 : Fin 4) from rfl, hA, neg_eq_zero, one_ne_zero, ↓reduceIte,
      hmem, triArea_def, abs_neg, abs_one, inv_one]
  have h1 : bivSpline (crossLineDegreeOneKnots ∘ (1 : Fin 4).succAbove) x₀ = 0 := by
    rw [bivSpline_zero, baseSpline_def]
    have hA : signedArea (crossLineDegreeOneKnots 0) (crossLineDegreeOneKnots 2)
        (crossLineDegreeOneKnots 3) = 0 := by simp [crossLineDegreeOneKnots_def, signedArea_def]
    simp only [Function.comp_apply, show (1 : Fin 4).succAbove 0 = 0 from rfl,
      show (1 : Fin 4).succAbove 1 = 2 from rfl, show (1 : Fin 4).succAbove 2 = 3 from rfl,
      hA, ↓reduceIte]
  rw [h0, h1]; norm_num [β]

/-- **Degree-1 cross-knotline witness**: `crossLineDegreeOneKnots` has exactly `m = 2` knots on
`x = 0`, takes strictly positive value `1 / 2` at `(0, 1 / 2)`, and is `C^0` on an open ball
around `(0, 1 / 2)`. -/
theorem exists_degree_one_cross_line_witness :
    knotCountOnLine crossLineDegreeOneKnots xAxisLine = 2 ∧
    0 < bivSpline crossLineDegreeOneKnots (WithLp.toLp 2 ![0, (1 / 2 : ℝ)]) ∧
    ∃ ε > 0, ContDiffOn ℝ (0 : ℕ) (bivSpline crossLineDegreeOneKnots)
      (Metric.ball (WithLp.toLp 2 ![0, (1 / 2 : ℝ)]) ε) := by
  classical
  set x₀ : E2 := WithLp.toLp 2 ![0, (1 / 2 : ℝ)]
  have hm : knotCountOnLine crossLineDegreeOneKnots xAxisLine = 2 := by
    rw [knotCountOnLine_eq_card_filter,
      show (Finset.univ.filter fun i : Fin 4 ↦
        xAxisLine (crossLineDegreeOneKnots i) = 0) = {0, 1} by
        ext i; fin_cases i <;> simp [xAxisLine_def, crossLineDegreeOneKnots_def]]
    decide
  have hcd := contDiffOn_bivSpline_across_line crossLineDegreeOneKnots xAxisLine_linear_ne_zero
    (x₀ := x₀) (by simp [xAxisLine_def, x₀])
    (fun i j hij hon ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [xAxisLine_def, crossLineDegreeOneKnots_def, signedArea_def, x₀] at hij hon ⊢ <;>
        norm_num) (by omega)
  rw [hm] at hcd; exact ⟨hm, by rw [crossLineDegreeOne_val]; norm_num, hcd⟩

/-- **Degree-2 cross-knotline witness**: `crossLineDegreeTwoKnots` has exactly `m = 2` knots on
`x = 0`, is strictly positive at `(0, 1 / 2)`, and is `C^1` on an open ball around `(0, 1 / 2)`. -/
theorem exists_degree_two_cross_line_witness :
    knotCountOnLine crossLineDegreeTwoKnots xAxisLine = 2 ∧
    0 < bivSpline crossLineDegreeTwoKnots (WithLp.toLp 2 ![0, (1 / 2 : ℝ)]) ∧
    ∃ ε > 0, ContDiffOn ℝ (1 : ℕ) (bivSpline crossLineDegreeTwoKnots)
      (Metric.ball (WithLp.toLp 2 ![0, (1 / 2 : ℝ)]) ε) := by
  classical
  set x₀ : E2 := WithLp.toLp 2 ![0, (1 / 2 : ℝ)]
  have hm : knotCountOnLine crossLineDegreeTwoKnots xAxisLine = 2 := by
    rw [knotCountOnLine_eq_card_filter,
      show (Finset.univ.filter fun i : Fin 5 ↦
        xAxisLine (crossLineDegreeTwoKnots i) = 0) = {0, 1} by
        ext i; fin_cases i <;> simp [xAxisLine_def, crossLineDegreeTwoKnots_def]]
    decide
  have hpos_val : 0 < bivSpline crossLineDegreeTwoKnots x₀ := by
    have hpos : hasPositiveArea crossLineDegreeTwoKnots :=
      ⟨0, 1, 2, by simp [crossLineDegreeTwoKnots_def, signedArea_def]⟩
    let β : Fin 5 → ℝ := ![0, 1 / 4, 0, 1 / 2, 1 / 4]
    rw [bivSpline_recurrence hpos x₀ β (by rw [Fin.sum_univ_five]; norm_num [β])
        (by ext j; rw [Fin.sum_univ_five]
            fin_cases j <;> simp [β, crossLineDegreeTwoKnots_def, x₀] <;> norm_num),
      Fin.sum_univ_five]
    have hnn1 := bivSpline_nonneg (crossLineDegreeTwoKnots ∘ (1 : Fin 5).succAbove) x₀
    have hnn3 := bivSpline_nonneg (crossLineDegreeTwoKnots ∘ (3 : Fin 5).succAbove) x₀
    have h4 : bivSpline (crossLineDegreeTwoKnots ∘ (4 : Fin 5).succAbove) x₀ = 1 / 2 := by
      rw [show crossLineDegreeTwoKnots ∘ (4 : Fin 5).succAbove = crossLineDegreeOneKnots from
        funext fun i ↦ by fin_cases i <;> rfl]
      exact crossLineDegreeOne_val
    have hβ0 : β 0 = 0 := rfl; have hβ1' : β 1 = 1 / 4 := rfl; have hβ2 : β 2 = 0 := rfl
    have hβ3 : β 3 = 1 / 2 := rfl; have hβ4 : β 4 = 1 / 4 := rfl
    rw [hβ0, hβ1', hβ2, hβ3, hβ4, h4]; linarith
  have hcd := contDiffOn_bivSpline_across_line crossLineDegreeTwoKnots xAxisLine_linear_ne_zero
    (x₀ := x₀) (by simp [xAxisLine_def, x₀])
    (fun i j hij hon ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [xAxisLine_def, crossLineDegreeTwoKnots_def, signedArea_def, x₀] at hij hon ⊢ <;>
        norm_num) (by omega)
  rw [hm] at hcd; exact ⟨hm, hpos_val, hcd⟩

end Witnesses

end SimplexSpline
