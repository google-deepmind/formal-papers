module

public import PaperLib.Algebra.Tropical.Hypersurface.Defs
public import PaperLib.Analysis.Convex.CenteredLogRatio
public import PaperLib.Analysis.PolyhedralBanach.Polytope

import PaperLib.Geometry.Convex.Epigraph.Recession
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Polyhedron.Boundary
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Regular Subdivisions, Epigraph Duality, and Zero-Sum Tropical Minimization

This module develops regular polyhedral subdivisions of Newton polytopes induced by support-indexed
tropical polynomials, epigraph slope duality, tropical minimization on the zero-sum hyperplane
`Convexity.zeroSumHyperplane (Fin n)`, and the interior dual-cell characterization of boundedness
for tropical cells over $\mathbb{R}^n$:

1. **Tropical Homogeneity**:
   `IsHomogeneous` together with translation-shift laws along `1 : Fin n → ℝ`.
2. **Epigraphs, Slope Faces, and Regular Subdivision Duality**:
   `epigraph` (convexity, closedness, and polyhedrality), `epigraphSlopeFace`, `normalCellOfSlope`
   (`Prod.fst '' f.epigraphSlopeFace m = f.normalCellOfSlope m`), the pointwise Fenchel–Legendre
   duality `x ∈ f.normalCellOfSlope m ↔ m ∈ f.dualCellPolytope x`, the Fundamental Regular
   Subdivision Cover Theorem (`m ∈ f.newtonPolytope ↔ (f.normalCellOfSlope m).Nonempty ↔
   ∃ x, m ∈ f.dualCellPolytope x`), intrinsic-interior slope duality
   (`f.normalCellOfSlope m = f.closedCell (f.activeMonomials x₀)`), and classification of nonempty
   proper exposed faces of `f.epigraph`.
3. **Minimization on the Zero-Sum Hyperplane**:
   barycenter characterization of `IsMinOn f.eval (Convexity.zeroSumHyperplane (Fin n) : Set _) x`,
   existence of a minimizer iff the homogeneous barycenter lies in `f.newtonPolytope`, and
   central-cell identification when the barycenter lies in
   `intrinsicInterior ℝ (f.dualCellPolytope x₀)`.
4. **Interior Dual Cells and Boundedness Duality**:
   `IsInteriorDualCell`, equivalence with avoiding proper exposed faces of `f.newtonPolytope`, and
   the characterization showing that when
   `vectorSpan ℝ f.newtonPolytope = Convexity.zeroSumHyperplane (Fin n)`, boundedness (and
   `Convex.IsCompactPolyhedron`) of `f.closedCell B ∩ Convexity.zeroSumHyperplane (Fin n)` holds
   if and only if the corresponding dual cell meets `intrinsicInterior ℝ f.newtonPolytope`.
5. **Planar Homogeneous Witnesses**:
   concrete bounded interior-cell and unbounded boundary-cell witnesses on `Fin 2 → ℝ`.

## Main declarations

- `TropicalPolynomial.IsHomogeneous`, `TropicalPolynomial.IsHomogeneous.eval_add_smul_one`,
  `TropicalPolynomial.IsHomogeneous.activeMonomials_add_smul_one`,
  `TropicalPolynomial.IsHomogeneous.mem_closedCell_add_smul_one_iff`,
  `TropicalPolynomial.IsHomogeneous.closedCell_add_smul_one`
- `TropicalPolynomial.epigraph`, `TropicalPolynomial.epigraphSlopeFace`,
  `TropicalPolynomial.normalCellOfSlope`, `TropicalPolynomial.fst_image_epigraphSlopeFace`,
  `TropicalPolynomial.mem_normalCellOfSlope_iff_mem_dualCellPolytope`,
  `TropicalPolynomial.regularSubdivision_cover_tfae`,
  `TropicalPolynomial.normalCellOfSlope_eq_closedCell_of_mem_intrinsicInterior_dualCellPolytope`,
  `TropicalPolynomial.normalCellOfSlope_eq_closedCell_of_mem_intrinsicInterior`,
  `TropicalPolynomial.exists_epigraphSlopeFace_of_isExposed_epigraph`,
  `TropicalPolynomial.exists_closedCell_fst_image_of_isExposed_epigraph`
- `TropicalPolynomial.bary_dotProduct_sub_eval`,
  `TropicalPolynomial.isMinOn_zeroSumHyperplane_iff_mem_normalCellOfSlope`,
  `TropicalPolynomial.mem_zeroSumHyperplane_and_isMinOn_iff`,
  `TropicalPolynomial.exists_isMinOn_zeroSumHyperplane_iff_barycenter_mem_newtonPolytope`,
  `TropicalPolynomial.setOf_isMinOn_zeroSumHyperplane_eq_closedCell_inter`
- `TropicalPolynomial.IsInteriorDualCell`,
  `TropicalPolynomial.isInteriorDualCell_iff_not_subset_proper_exposed_face`,
  `TropicalPolynomial.isBounded_closedCell_inter_zeroSumHyperplane_iff`,
  `TropicalPolynomial.isBounded_closedCell_activeMonomials_inter_zeroSumHyperplane_iff`,
  `TropicalPolynomial.isCompactPolyhedron_closedCell_activeMonomials_inter_zeroSumHyperplane_iff`

## References

* Shelby Cox, Mark Curiel, *The tropical polytope is the set of all weighted tropical
  Fermat-Weber points*, arXiv:2310.07732 (2023) (source licensed under CC BY 4.0).
-/

public section

open Set

namespace TropicalPolynomial

section PrivateHelpers

private lemma continuous_dotProduct_right {n : ℕ} (v : Fin n → ℝ) :
    Continuous (fun x : Fin n → ℝ ↦ dotProduct v x) :=
  continuous_finsetSum _ fun _ _ ↦ continuous_const.mul (continuous_apply _)

private def dotLinear {n : ℕ} (v : Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun x := dotProduct v x
  map_add' := dotProduct_add v
  map_smul' c x := dotProduct_smul c v x

private def dotAffine {n : ℕ} (v : Fin n → ℝ) (c : ℝ) : (Fin n → ℝ) →ᵃ[ℝ] ℝ where
  toFun x := c + dotProduct v x
  linear := dotLinear v
  map_vadd' p x := by simp [dotLinear, vadd_eq_add, dotProduct_add]; ring

private def dotContAffine {n : ℕ} (v : Fin n → ℝ) (c : ℝ) : (Fin n → ℝ) →ᴬ[ℝ] ℝ where
  toFun x := c + dotProduct v x
  linear := dotLinear v
  map_vadd' p x := by simp [dotLinear, vadd_eq_add, dotProduct_add]; ring
  cont := continuous_const.add (continuous_dotProduct_right v)

private lemma dotContAffine_apply {n : ℕ} (v : Fin n → ℝ) (c : ℝ) (x : Fin n → ℝ) :
    dotContAffine v c x = c + dotProduct v x := rfl

private lemma linearMap_eq_dotProduct {n : ℕ} (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) :
    ∃ v : Fin n → ℝ, ∀ x : Fin n → ℝ, L x = dotProduct v x := by
  refine ⟨fun i ↦ L (Pi.single i 1), fun x ↦ ?_⟩
  conv_lhs => rw [pi_eq_sum_univ x, map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct, mul_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2; ext j; simp [Pi.single_apply, eq_comm]

private lemma strongDual_prod_eq_dotProduct {n : ℕ}
    (Φ : StrongDual ℝ ((Fin n → ℝ) × ℝ)) :
    ∃ (v : Fin n → ℝ) (α : ℝ), ∀ x t, Φ (x, t) = dotProduct v x + α * t := by
  obtain ⟨v, hv⟩ := linearMap_eq_dotProduct (Φ.toLinearMap.comp (LinearMap.inl ℝ (Fin n → ℝ) ℝ))
  refine ⟨v, Φ (0, 1), fun x t ↦ ?_⟩
  have hsplit : (x, t) = (x, (0 : ℝ)) + t • ((0 : Fin n → ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hsplit, map_add, map_smul, smul_eq_mul]
  rw [← hv x]; simp [mul_comm]

private lemma dotProduct_affineMap_le_of_mem_convexHull {n : ℕ} {s : Set (Fin n → ℝ)}
    {v m : Fin n → ℝ} {C : ℝ} (h : ∀ w ∈ s, dotProduct v w ≤ C)
    (hm : m ∈ convexHull ℝ s) : dotProduct v m ≤ C := by
  have h1 := TauCeti.le_of_forall_le_of_mem_convexHull (a := dotAffine v 0)
    (b := AffineMap.const ℝ (Fin n → ℝ) C)
    (fun w hw ↦ by simpa [dotAffine] using h w hw) hm
  simpa [dotAffine] using h1

end PrivateHelpers

/-! ### 1. Tropical Homogeneity -/

section Homogeneity

variable {n : ℕ}

/-- A tropical polynomial `f` is *homogeneous of degree `d`* if every exponent `w ∈ f.support`
has coordinate sum `∑ j, w j = d`. -/
def IsHomogeneous (f : TropicalPolynomial n) (d : ℝ) : Prop :=
  ∀ w ∈ f.support, ∑ j : Fin n, w j = d

/-- Defining formula for `TropicalPolynomial.IsHomogeneous`. -/
lemma isHomogeneous_def (f : TropicalPolynomial n) (d : ℝ) :
    f.IsHomogeneous d = (∀ w ∈ f.support, ∑ j : Fin n, w j = d) := by rfl

/-- Characterization of `TropicalPolynomial.IsHomogeneous`. -/
@[simp, grind =] lemma isHomogeneous_iff {f : TropicalPolynomial n} {d : ℝ} :
    f.IsHomogeneous d ↔ ∀ w ∈ f.support, ∑ j : Fin n, w j = d := Iff.rfl

/-- Translation covariance of `f.eval` under diagonal shifts `x + c • 1` when `f` is homogeneous
of degree `d` and has nonempty support. -/
theorem IsHomogeneous.eval_add_smul_one {f : TropicalPolynomial n} {d : ℝ}
    (hf : f.IsHomogeneous d) (hne : f.support.Nonempty) (x : Fin n → ℝ) (c : ℝ) :
    f.eval (x + c • (1 : Fin n → ℝ)) = f.eval x + c * d := by
  rw [eval_eq_sup' hne, eval_eq_sup' hne]
  refine le_antisymm (Finset.sup'_le _ _ fun w hw ↦ ?_) ?_
  · rw [add_dotProduct, smul_dotProduct, one_dotProduct, hf w hw, smul_eq_mul]
    have hle := Finset.le_sup' (fun u ↦ f.coeff u + dotProduct x u) hw
    linarith
  · obtain ⟨w, hw, hmax⟩ := f.support.exists_max_image (fun u ↦ f.coeff u + dotProduct x u) hne
    have hsup : f.support.sup' hne (fun u ↦ f.coeff u + dotProduct x u) =
        f.coeff w + dotProduct x w :=
      le_antisymm (Finset.sup'_le _ _ fun u hu ↦ hmax u hu)
        (Finset.le_sup' (fun u ↦ f.coeff u + dotProduct x u) hw)
    rw [hsup]
    have hle := Finset.le_sup' (fun u ↦ f.coeff u + dotProduct (x + c • (1 : Fin n → ℝ)) u) hw
    rw [add_dotProduct, smul_dotProduct, one_dotProduct, hf w hw, smul_eq_mul] at hle
    linarith

/-- Shifting `x` by `c • 1` leaves `f.activeMonomials` invariant when `f` is homogeneous. -/
theorem IsHomogeneous.activeMonomials_add_smul_one {f : TropicalPolynomial n} {d : ℝ}
    (hf : f.IsHomogeneous d) (x : Fin n → ℝ) (c : ℝ) :
    f.activeMonomials (x + c • (1 : Fin n → ℝ)) = f.activeMonomials x := by
  ext w
  simp only [mem_activeMonomials]
  refine and_congr_right fun hw ↦ forall_congr' fun w' ↦ imp_congr_right fun hw' ↦ ?_
  simp only [add_dotProduct, smul_dotProduct, one_dotProduct, hf w hw, hf w' hw', smul_eq_mul]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Membership in `f.closedCell B` (`B ⊆ f.support`) is invariant under diagonal shifts `x + c • 1`
for homogeneous `f`. -/
theorem IsHomogeneous.mem_closedCell_add_smul_one_iff {f : TropicalPolynomial n} {d : ℝ}
    (hf : f.IsHomogeneous d) {B : Finset (Fin n → ℝ)} (hB : B ⊆ f.support)
    (x : Fin n → ℝ) (c : ℝ) :
    x + c • (1 : Fin n → ℝ) ∈ f.closedCell B ↔ x ∈ f.closedCell B := by
  simp only [mem_closedCell]
  refine forall₂_congr fun w hw ↦ forall₂_congr fun w' hw' ↦ ?_
  simp only [add_dotProduct, smul_dotProduct, one_dotProduct, hf w (hB hw), hf w' hw', smul_eq_mul]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Diagonal shifts preserve `f.closedCell B` setwise when `f` is homogeneous and
`B ⊆ f.support`. -/
theorem IsHomogeneous.closedCell_add_smul_one {f : TropicalPolynomial n} {d : ℝ}
    (hf : f.IsHomogeneous d) {B : Finset (Fin n → ℝ)} (hB : B ⊆ f.support) (c : ℝ) :
    (fun x : Fin n → ℝ ↦ x + c • (1 : Fin n → ℝ)) '' f.closedCell B = f.closedCell B := by
  ext y
  refine ⟨?_, fun hy ↦ ⟨y + (-c) • (1 : Fin n → ℝ), ?_, by simp [neg_smul]⟩⟩
  · rintro ⟨x, hx, rfl⟩
    exact (hf.mem_closedCell_add_smul_one_iff hB x c).mpr hx
  · exact (hf.mem_closedCell_add_smul_one_iff hB y (-c)).mpr hy

end Homogeneity

/-! ### 2. Epigraph, Slope Faces, and Regular Subdivision Duality -/

section EpigraphAndRegularSubdivision

variable {n : ℕ}

/-- The epigraph `{(x, t) ∈ ℝⁿ × ℝ | f.eval x ≤ t}` of a tropical polynomial `f`. -/
def epigraph (f : TropicalPolynomial n) : Set ((Fin n → ℝ) × ℝ) :=
  {p : (Fin n → ℝ) × ℝ | f.eval p.1 ≤ p.2}

/-- Defining set formula for `TropicalPolynomial.epigraph`. -/
lemma epigraph_def (f : TropicalPolynomial n) :
    f.epigraph = {p : (Fin n → ℝ) × ℝ | f.eval p.1 ≤ p.2} := by rfl

/-- Membership characterization for `TropicalPolynomial.epigraph`. -/
@[simp, grind =] lemma mem_epigraph_iff {f : TropicalPolynomial n} {p : (Fin n → ℝ) × ℝ} :
    p ∈ f.epigraph ↔ f.eval p.1 ≤ p.2 := Iff.rfl

private def epiAffine (w : Fin n → ℝ) (a : ℝ) : ((Fin n → ℝ) × ℝ) →ᴬ[ℝ] ℝ where
  toFun p := a + dotProduct p.1 w - p.2
  linear :=
    { toFun := fun q ↦ dotProduct q.1 w - q.2
      map_add' := fun a b ↦ by simp only [Prod.fst_add, Prod.snd_add, add_dotProduct]; ring
      map_smul' := fun c a ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul, RingHom.id_apply]
        ring }
  map_vadd' p v := by
    simp only [vadd_eq_add, Prod.fst_add, Prod.snd_add, add_dotProduct, LinearMap.coe_mk,
      AddHom.coe_mk]
    ring
  cont := (continuous_const.add
    ((continuous_dotProduct_right w).comp continuous_fst |>.congr fun p ↦
      dotProduct_comm w p.1)).sub continuous_snd

/-- `f.epigraph` is a convex polyhedron in $\mathbb{R}^n \times \mathbb{R}$. -/
theorem isConvexPolyhedron_epigraph (f : TropicalPolynomial n) :
    TauCeti.IsConvexPolyhedron f.epigraph := by
  rcases f.support.eq_empty_or_nonempty with hemp | hne
  · let g0 : ((Fin n → ℝ) × ℝ) →ᴬ[ℝ] ℝ :=
      { toFun := fun p ↦ -p.2
        linear := -LinearMap.snd ℝ (Fin n → ℝ) ℝ
        map_vadd' := fun p v ↦ by simp [vadd_eq_add]; ring
        cont := continuous_snd.neg }
    have heq : f.epigraph = {p : (Fin n → ℝ) × ℝ | g0 p ≤ 0} := by
      ext p
      simp [mem_epigraph_iff, eval_of_support_eq_empty hemp, g0]
    rw [heq]
    exact TauCeti.isConvexPolyhedron_setOf_le g0
  · have heq : f.epigraph =
        {p : (Fin n → ℝ) × ℝ | ∀ w : f.support, epiAffine w.val (f.coeff w.val) p ≤ 0} := by
      ext p
      rw [mem_epigraph_iff, eval_eq_sup' hne]
      simp only [Set.mem_ofPred_eq, Subtype.forall, epiAffine, ContinuousAffineMap.coe_mk]
      rw [Finset.sup'_le_iff]
      exact forall₂_congr fun w _ ↦ ⟨fun h ↦ sub_nonpos.mpr h, fun h ↦ sub_nonpos.mp h⟩
    rw [heq]
    exact TauCeti.isConvexPolyhedron_setOf_forall fun w : f.support ↦ epiAffine w.val
        (f.coeff w.val)

/-- The epigraph of `f` is convex. -/
theorem convex_epigraph (f : TropicalPolynomial n) : Convex ℝ f.epigraph :=
  f.isConvexPolyhedron_epigraph.convex

/-- The epigraph of `f` is topologically closed. -/
theorem isClosed_epigraph (f : TropicalPolynomial n) : IsClosed f.epigraph :=
  f.isConvexPolyhedron_epigraph.isClosed

/-- The exposed slope face of `f.epigraph` maximizing `(x, t) ↦ m ⬝ᵥ x - t`. -/
def epigraphSlopeFace (f : TropicalPolynomial n) (m : Fin n → ℝ) : Set ((Fin n → ℝ) × ℝ) :=
  {p ∈ f.epigraph | ∀ q ∈ f.epigraph, dotProduct m q.1 - q.2 ≤ dotProduct m p.1 - p.2}

/-- Defining set formula for `TropicalPolynomial.epigraphSlopeFace`. -/
lemma epigraphSlopeFace_def (f : TropicalPolynomial n) (m : Fin n → ℝ) :
    f.epigraphSlopeFace m =
      {p ∈ f.epigraph | ∀ q ∈ f.epigraph, dotProduct m q.1 - q.2 ≤ dotProduct m p.1 - p.2} := by
  rfl

/-- Membership characterization for `TropicalPolynomial.epigraphSlopeFace` using `epigraph`. -/
lemma mem_epigraphSlopeFace_iff_epigraph {f : TropicalPolynomial n} {m : Fin n → ℝ}
    {p : (Fin n → ℝ) × ℝ} :
    p ∈ f.epigraphSlopeFace m ↔
      p ∈ f.epigraph ∧ ∀ q ∈ f.epigraph, dotProduct m q.1 - q.2 ≤ dotProduct m p.1 - p.2 :=
  Iff.rfl

/-- Simp-normal membership characterization for `TropicalPolynomial.epigraphSlopeFace`. -/
@[simp, grind =] lemma mem_epigraphSlopeFace_iff {f : TropicalPolynomial n} {m : Fin n → ℝ}
    {p : (Fin n → ℝ) × ℝ} :
    p ∈ f.epigraphSlopeFace m ↔
      f.eval p.1 ≤ p.2 ∧ ∀ q : (Fin n → ℝ) × ℝ, f.eval q.1 ≤ q.2 →
        dotProduct m q.1 - q.2 ≤ dotProduct m p.1 - p.2 :=
  Iff.rfl

/-- Every `epigraphSlopeFace` is an exposed face of `f.epigraph`. -/
theorem isExposed_epigraphSlopeFace (f : TropicalPolynomial n) (m : Fin n → ℝ) :
    IsExposed ℝ f.epigraph (f.epigraphSlopeFace m) := by
  intro _
  let L : StrongDual ℝ ((Fin n → ℝ) × ℝ) :=
    { toFun := fun p ↦ dotProduct m p.1 - p.2
      map_add' := fun a b ↦ by simp only [Prod.fst_add, Prod.snd_add, dotProduct_add]; ring
      map_smul' := fun c a ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul, RingHom.id_apply]
        ring
      cont := ((continuous_dotProduct_right m).comp continuous_fst).sub continuous_snd }
  exact ⟨L, rfl⟩

/-- Every point `(x, t)` in `f.epigraphSlopeFace m` lies on the graph `t = f.eval x`. -/
theorem snd_eq_eval_of_mem_epigraphSlopeFace {f : TropicalPolynomial n} {m : Fin n → ℝ}
    {p : (Fin n → ℝ) × ℝ} (hp : p ∈ f.epigraphSlopeFace m) : p.2 = f.eval p.1 := by
  rw [mem_epigraphSlopeFace_iff] at hp
  have hle := hp.2 (p.1, f.eval p.1) le_rfl
  dsimp only at hle
  linarith [hp.1]

/-- The normal cell in $\mathbb{R}^n$ of slope `m`: all maximizers of `y ↦ m ⬝ᵥ y - f.eval y`. -/
def normalCellOfSlope (f : TropicalPolynomial n) (m : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | ∀ y : Fin n → ℝ, dotProduct m y - f.eval y ≤ dotProduct m x - f.eval x}

/-- Defining set formula for `TropicalPolynomial.normalCellOfSlope`. -/
lemma normalCellOfSlope_def (f : TropicalPolynomial n) (m : Fin n → ℝ) :
    f.normalCellOfSlope m =
      {x : Fin n → ℝ | ∀ y : Fin n → ℝ, dotProduct m y - f.eval y ≤ dotProduct m x - f.eval x} :=
  by rfl

/-- Membership characterization for `TropicalPolynomial.normalCellOfSlope`. -/
@[simp, grind =] lemma mem_normalCellOfSlope_iff {f : TropicalPolynomial n} {m x : Fin n → ℝ} :
    x ∈ f.normalCellOfSlope m ↔
      ∀ y : Fin n → ℝ, dotProduct m y - f.eval y ≤ dotProduct m x - f.eval x :=
  Iff.rfl

/-- `f.normalCellOfSlope m` is convex. -/
theorem convex_normalCellOfSlope (f : TropicalPolynomial n) (m : Fin n → ℝ) :
    Convex ℝ (f.normalCellOfSlope m) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab y
  have h1 : f.eval (a • x₁ + b • x₂) ≤ a * f.eval x₁ + b * f.eval x₂ := by
    rcases f.support.eq_empty_or_nonempty with hemp | hne
    · simp only [eval_of_support_eq_empty hemp]; linarith
    · rw [eval_eq_sup' hne, Finset.sup'_le_iff]
      intro w hw
      have hle1 := mul_le_mul_of_nonneg_left (coeff_add_dotProduct_le_eval hw x₁) ha
      have hle2 := mul_le_mul_of_nonneg_left (coeff_add_dotProduct_le_eval hw x₂) hb
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      have hc : (a + b) * f.coeff w = f.coeff w := by rw [hab, one_mul]
      linarith
  have hm1 := mul_le_mul_of_nonneg_left (hx₁ y) ha
  have hm2 := mul_le_mul_of_nonneg_left (hx₂ y) hb
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hlin : (a + b) * (dotProduct m y - f.eval y) = dotProduct m y - f.eval y := by
    rw [hab, one_mul]
  linarith

/-- Projecting `f.epigraphSlopeFace m` onto $\mathbb{R}^n$ yields `f.normalCellOfSlope m`. -/
theorem fst_image_epigraphSlopeFace (f : TropicalPolynomial n) (m : Fin n → ℝ) :
    Prod.fst '' f.epigraphSlopeFace m = f.normalCellOfSlope m := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨(x, f.eval x), ?_, rfl⟩⟩
  · rintro ⟨p, hp, rfl⟩ y
    have hsnd := snd_eq_eval_of_mem_epigraphSlopeFace hp
    have hp' := (mem_epigraphSlopeFace_iff.mp hp).2 (y, f.eval y) le_rfl
    dsimp only at hp'
    linarith
  · rw [mem_epigraphSlopeFace_iff]
    refine ⟨le_rfl, fun q hq ↦ ?_⟩
    have hxy := hx q.1
    linarith

/-- Pointwise Fenchel–Legendre subdifferential duality: when `f.support` is nonempty,
`x ∈ f.normalCellOfSlope m` holds if and only if `m ∈ f.dualCellPolytope x`. -/
theorem mem_normalCellOfSlope_iff_mem_dualCellPolytope {f : TropicalPolynomial n}
    (hf : f.support.Nonempty) {m x : Fin n → ℝ} :
    x ∈ f.normalCellOfSlope m ↔ m ∈ f.dualCellPolytope x := by
  constructor
  · intro hx
    by_contra hnot
    have hDcomp : IsCompact (f.dualCellPolytope x) :=
      (f.activeMonomials x).finite_toSet.isCompact_convexHull ℝ
    obtain ⟨L, u, hLm, hu⟩ :=
      geometric_hahn_banach_point_closed (f.convex_dualCellPolytope x) hDcomp.isClosed hnot
    obtain ⟨v, hv⟩ := linearMap_eq_dotProduct L.toLinearMap
    have hv' : ∀ z, L z = dotProduct v z := fun z ↦ hv z
    have hvw : ∀ w ∈ f.activeMonomials x, dotProduct v m < dotProduct v w := fun w hw ↦ by
      have huw := hu w (subset_convexHull ℝ _ (Finset.mem_coe.mpr hw))
      rw [hv' m] at hLm
      rw [hv' w] at huw
      exact hLm.trans huw
    let B := f.activeMonomials x
    let R := f.support \ B
    have hB_lt : ∀ w ∈ B, dotProduct (-v) w < dotProduct (-v) m := fun w hw ↦ by
      simpa [neg_dotProduct] using hvw w hw
    have hR_lt : ∀ w ∈ R, f.coeff w + dotProduct x w < f.eval x := fun w hw ↦ by
      obtain ⟨hwS, hwB⟩ := Finset.mem_sdiff.mp hw
      exact lt_of_le_of_ne (coeff_add_dotProduct_le_eval hwS x) fun heq ↦
        hwB ((f.mem_activeMonomials_iff_eq_eval x hwS).mpr heq)
    have hex_eps : ∃ ε : ℝ, 0 < ε ∧
        ∀ w ∈ R, f.coeff w + dotProduct (x + ε • (-v)) w <
          f.eval x + ε * dotProduct (-v) m := by
      rcases R.eq_empty_or_nonempty with hRe | hRne
      · exact ⟨1, zero_lt_one, fun w hw ↦ by simp [hRe] at hw⟩
      · obtain ⟨w₀, hw₀, hw₀max⟩ := R.exists_max_image (fun w ↦ f.coeff w + dotProduct x w) hRne
        let δ : ℝ := f.eval x - (f.coeff w₀ + dotProduct x w₀)
        have hδ : 0 < δ := sub_pos.mpr (hR_lt w₀ hw₀)
        let M : ℝ := 1 + R.sup' hRne (fun w ↦ |dotProduct (-v) (w - m)|)
        have hM : 0 < M := by
          let ⟨w₁, hw₁⟩ := hRne
          have h0 : 0 ≤ R.sup' hRne (fun w ↦ |dotProduct (-v) (w - m)|) :=
            (abs_nonneg _).trans (Finset.le_sup' (fun w ↦ |dotProduct (-v) (w - m)|) hw₁)
          linarith
        refine ⟨δ / M, div_pos hδ hM, fun w hw ↦ ?_⟩
        have hgap : f.coeff w + dotProduct x w ≤ f.eval x - δ := by
          have := hw₀max w hw
          dsimp only [δ]
          linarith
        have hdiff : dotProduct (-v) w - dotProduct (-v) m < M := by
          have h1 : dotProduct (-v) w - dotProduct (-v) m ≤ |dotProduct (-v) (w - m)| := by
            rw [dotProduct_sub]; exact le_abs_self _
          have h2 : |dotProduct (-v) (w - m)| ≤
              R.sup' hRne (fun u ↦ |dotProduct (-v) (u - m)|) :=
            Finset.le_sup' (fun u ↦ |dotProduct (-v) (u - m)|) hw
          dsimp only [M]
          linarith
        have hmul : (δ / M) * (dotProduct (-v) w - dotProduct (-v) m) < δ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ hM]
          exact mul_lt_mul_of_pos_left hdiff hδ
        rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
        linarith
    obtain ⟨ε, hεpos, hεR⟩ := hex_eps
    let y : Fin n → ℝ := x + ε • (-v)
    have heval_lt : f.eval y < f.eval x + ε * dotProduct (-v) m := by
      rw [eval_eq_sup' hf, Finset.sup'_lt_iff]
      intro w hw
      by_cases hwB : w ∈ B
      · have hact : f.coeff w + dotProduct x w = f.eval x :=
          (f.mem_activeMonomials_iff_eq_eval x hw).mp hwB
        have hlt' : ε * dotProduct (-v) w < ε * dotProduct (-v) m :=
          mul_lt_mul_of_pos_left (hB_lt w hwB) hεpos
        dsimp only [y]
        rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
        linarith
      · exact hεR w (Finset.mem_sdiff.mpr ⟨hw, hwB⟩)
    have hle := hx y
    have hy_dot : dotProduct m y - dotProduct m x = ε * dotProduct (-v) m := by
      dsimp only [y]
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm m (-v)]
      ring
    linarith
  · intro hm y
    have hact : ∀ w ∈ (f.activeMonomials x : Set (Fin n → ℝ)),
        dotProduct (y - x) w ≤ f.eval y - f.eval x := fun w hw ↦ by
      have hw' := Finset.mem_coe.mp hw
      have hws : w ∈ f.support := f.activeMonomials_subset_support x hw'
      have hx_eq : f.coeff w + dotProduct x w = f.eval x :=
        (f.mem_activeMonomials_iff_eq_eval x hws).mp hw'
      have hy_le : f.coeff w + dotProduct y w ≤ f.eval y := coeff_add_dotProduct_le_eval hws y
      rw [sub_dotProduct]
      linarith
    have hm_le := dotProduct_affineMap_le_of_mem_convexHull hact hm
    rw [sub_dotProduct, dotProduct_comm y m, dotProduct_comm x m] at hm_le
    linarith

/-- **Regular Subdivision Cover Lemma**: when `f.support` is nonempty, every slope
`m ∈ f.newtonPolytope` admits a nonempty normal cell `f.normalCellOfSlope m`. -/
theorem normalCellOfSlope_nonempty_of_mem_newtonPolytope {f : TropicalPolynomial n}
    (hf : f.support.Nonempty) {m : Fin n → ℝ} (hm : m ∈ f.newtonPolytope) :
    (f.normalCellOfSlope m).Nonempty := by
  let lift : (Fin n → ℝ) → (Fin n → ℝ) × ℝ := fun w ↦ (w, f.coeff w)
  let S : Set ((Fin n → ℝ) × ℝ) := lift '' (f.support : Set (Fin n → ℝ))
  let P : Set ((Fin n → ℝ) × ℝ) := convexHull ℝ S
  have hPcomp : IsCompact P := (f.support.finite_toSet.image lift).isCompact_convexHull ℝ
  have hfst : LinearMap.fst ℝ (Fin n → ℝ) ℝ '' S = (f.support : Set (Fin n → ℝ)) := by
    ext w; simp [S, lift]
  have hm_proj : m ∈ LinearMap.fst ℝ (Fin n → ℝ) ℝ '' P := by
    rw [LinearMap.image_convexHull, hfst]; exact hm
  obtain ⟨p₀, hp₀, hp₀_fst⟩ := hm_proj
  let T : Set ℝ := {t : ℝ | (m, t) ∈ P}
  have hTne : T.Nonempty := ⟨p₀.2, by simpa [T, ← hp₀_fst] using hp₀⟩
  have hTbdd : BddAbove T :=
    BddAbove.mono (t := Prod.snd '' P) (fun t (ht : (m, t) ∈ P) ↦ ⟨(m, t), ht, rfl⟩)
      (hPcomp.image continuous_snd).bddAbove
  have hTclosed : IsClosed T :=
    hPcomp.isClosed.preimage (continuous_const.prodMk continuous_id)
  let tStar : ℝ := sSup T
  have htStar_mem : (m, tStar) ∈ P := by
    change tStar ∈ T
    rw [← hTclosed.closure_eq]
    exact csSup_mem_closure hTne hTbdd
  let Gfin : Finset ((Fin n → ℝ) × ℝ) :=
    f.support.image (fun w ↦ (w - m, f.coeff w - tStar))
  let C : PointedCone ℝ ((Fin n → ℝ) × ℝ) := PointedCone.hull ℝ (Gfin : Set ((Fin n → ℝ) × ℝ))
  have h01 : ((0 : Fin n → ℝ), (1 : ℝ)) ∉ (C : Set ((Fin n → ℝ) × ℝ)) := by
    intro hmem
    obtain ⟨c, hsupp, hc_nn, hsum⟩ := PointedCone.mem_hull_set.mp hmem
    let Λ : ℝ := ∑ y ∈ c.support, c y
    have hΛ_nn : 0 ≤ Λ := Finset.sum_nonneg fun y _ ↦ hc_nn y
    have hΛ_ne : Λ ≠ 0 := by
      intro h0
      have hc0 : ∀ y ∈ c.support, c y = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hc_nn y).mp h0
      have hzero : c.sum (fun y r ↦ r • y) = 0 :=
        Finset.sum_eq_zero fun y hy ↦ by simp [hc0 y hy]
      rw [hzero] at hsum
      have h1 := congrArg Prod.snd hsum
      norm_num at h1
    have hΛ_pos : 0 < Λ := lt_of_le_of_ne hΛ_nn (Ne.symm hΛ_ne)
    let μ : ((Fin n → ℝ) × ℝ) → ℝ := fun y ↦ Λ⁻¹ * c y
    have hμ_nn : ∀ y ∈ c.support, 0 ≤ μ y := fun y _ ↦
      mul_nonneg (inv_nonneg.mpr hΛ_pos.le) (hc_nn y)
    have hμ_sum : ∑ y ∈ c.support, μ y = 1 := by
      simp only [μ, ← Finset.mul_sum]; exact inv_mul_cancel₀ hΛ_pos.ne'
    let q : (Fin n → ℝ) × ℝ := ∑ y ∈ c.support, μ y • (y + (m, tStar))
    have hqP : q ∈ P := by
      refine (convex_convexHull ℝ S).sum_mem hμ_nn hμ_sum fun y hy ↦ ?_
      obtain ⟨w, hw, hw_eq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hsupp hy))
      refine subset_convexHull ℝ S ⟨w, hw, ?_⟩
      dsimp only [lift]
      refine Prod.ext (funext fun i ↦ ?_) ?_
      · have hi := congrFun (congrArg Prod.fst hw_eq) i
        dsimp only at hi; simp only [Pi.sub_apply] at hi
        exact show w i = y.1 i + m i by linarith
      · have hs := congrArg Prod.snd hw_eq
        dsimp only at hs
        exact show f.coeff w = y.2 + tStar by linarith
    have hq_eq : q = (m, tStar + Λ⁻¹) := by
      have h1 : ∑ y ∈ c.support, μ y • y = (0, Λ⁻¹) := by
        calc ∑ y ∈ c.support, μ y • y
            = Λ⁻¹ • ∑ y ∈ c.support, c y • y := by
              rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_; simp [μ, smul_smul]
          _ = Λ⁻¹ • ((0 : Fin n → ℝ), (1 : ℝ)) := by
              rw [show (∑ y ∈ c.support, c y • y) = c.sum (fun y r ↦ r • y) from rfl, hsum]
          _ = ((0 : Fin n → ℝ), Λ⁻¹) := by ext <;> simp
      have h2 : ∑ y ∈ c.support, μ y • (m, tStar) = (m, tStar) := by
        rw [← Finset.sum_smul, hμ_sum, one_smul]
      calc q = ∑ y ∈ c.support, (μ y • y + μ y • (m, tStar)) :=
              Finset.sum_congr rfl fun y _ ↦ smul_add _ _ _
        _ = (∑ y ∈ c.support, μ y • y) + ∑ y ∈ c.support, μ y • (m, tStar) := Finset.sum_add_distrib
        _ = (m, tStar + Λ⁻¹) := by rw [h1, h2]; ext <;> simp [add_comm]
    have hqT : tStar + Λ⁻¹ ∈ T := by change (m, tStar + Λ⁻¹) ∈ P; rwa [← hq_eq]
    have hle := le_csSup hTbdd hqT
    linarith [inv_pos.mpr hΛ_pos]
  have hC_fg : C.FG := ⟨Gfin, rfl⟩
  have hC_closed : IsClosed (C : Set ((Fin n → ℝ) × ℝ)) := by
    obtain ⟨F, hF⟩ := Submodule.FG.cone_dualFG hC_fg
    rw [show (C : Set ((Fin n → ℝ) × ℝ)) = ⋂ φ ∈ (F : Set (Module.Dual ℝ ((Fin n → ℝ) × ℝ))),
        {p : (Fin n → ℝ) × ℝ | 0 ≤ φ p} from by rw [← hF]; ext p; simp [PointedCone.mem_dual]]
    exact isClosed_biInter fun φ _ ↦ isClosed_le continuous_const φ.continuous_of_finiteDimensional
  obtain ⟨Φ, u, hΦ01, hΦC⟩ := geometric_hahn_banach_point_closed C.convex hC_closed h01
  have hu_lt : u < 0 := by simpa using hΦC 0 C.zero_mem
  have hΦ_nn : ∀ b ∈ C, 0 ≤ Φ b := fun b hb ↦ by
    by_contra hneg; push Not at hneg
    let r : ℝ := (|u| + 1) / (-Φ b)
    have hrb :=
      hΦC (r • b) (PointedCone.smul_mem C (div_nonneg (by positivity) (neg_pos.mpr hneg).le) hb)
    have hval : Φ (r • b) = -(|u| + 1) := by
      rw [map_smul, smul_eq_mul]; dsimp only [r]; field_simp [hneg.ne]
    linarith [neg_le_abs u]
  obtain ⟨v, α, hΦ_eq⟩ := strongDual_prod_eq_dotProduct Φ
  have hα_neg : α < 0 := by
    have h0 : Φ (0, 1) = α := by simp [hΦ_eq]
    linarith
  let x : Fin n → ℝ := α⁻¹ • v
  refine ⟨x, fun y ↦ ?_⟩
  have hlow : tStar + dotProduct y m ≤ f.eval y := by
    have hS_le : ∀ p ∈ S, p.2 + dotProduct y p.1 ≤ f.eval y := by
      rintro p ⟨w, hw, rfl⟩; simpa [lift, add_comm] using coeff_add_dotProduct_le_eval hw y
    let L : ((Fin n → ℝ) × ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun p ↦ p.2 + dotProduct y p.1
        map_add' := fun p q ↦ by simp only [Prod.snd_add, Prod.fst_add, dotProduct_add]; ring
        map_smul' := fun c p ↦ by
          simp only [Prod.smul_snd, Prod.smul_fst, dotProduct_smul, smul_eq_mul, RingHom.id_apply]
          ring }
    exact TauCeti.le_of_forall_le_of_mem_convexHull (a := L.toAffineMap)
      (b := AffineMap.const ℝ _ (f.eval y)) hS_le htStar_mem
  have hhigh : f.eval x ≤ tStar + dotProduct x m := by
    rw [eval_eq_sup' hf, Finset.sup'_le_iff]
    intro w hw
    have hwC : (w - m, f.coeff w - tStar) ∈ C :=
      PointedCone.subset_hull (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hw))
    have hnn := hΦ_nn _ hwC
    rw [hΦ_eq] at hnn
    have hnegα : 0 < (-α)⁻¹ := inv_pos.mpr (neg_pos.mpr hα_neg)
    have hscaled := mul_nonneg hnegα.le hnn
    have hcalc : (-α)⁻¹ * (dotProduct v (w - m) + α * (f.coeff w - tStar)) =
        -(dotProduct x (w - m)) - (f.coeff w - tStar) := by
      dsimp only [x]; rw [smul_dotProduct, smul_eq_mul]; field_simp [hα_neg.ne]; ring
    rw [hcalc, dotProduct_sub] at hscaled
    linarith
  rw [dotProduct_comm m y, dotProduct_comm m x]
  linarith

/-- When `f.support` is nonempty, `m ∈ f.newtonPolytope` iff `f.normalCellOfSlope m` is
nonempty. -/
theorem mem_newtonPolytope_iff_normalCellOfSlope_nonempty {f : TropicalPolynomial n}
    (hf : f.support.Nonempty) (m : Fin n → ℝ) :
    m ∈ f.newtonPolytope ↔ (f.normalCellOfSlope m).Nonempty :=
  ⟨fun hm ↦ normalCellOfSlope_nonempty_of_mem_newtonPolytope hf hm,
   fun ⟨x, hx⟩ ↦ f.dualCellPolytope_subset_newtonPolytope x
     ((mem_normalCellOfSlope_iff_mem_dualCellPolytope hf).mp hx)⟩

/-- When `f.support` is nonempty, `f.normalCellOfSlope m` is nonempty iff `m` belongs to some
dual cell `f.dualCellPolytope x`. -/
theorem normalCellOfSlope_nonempty_iff_exists_mem_dualCellPolytope {f : TropicalPolynomial n}
    (hf : f.support.Nonempty) (m : Fin n → ℝ) :
    (f.normalCellOfSlope m).Nonempty ↔ ∃ x : Fin n → ℝ, m ∈ f.dualCellPolytope x :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨x, (mem_normalCellOfSlope_iff_mem_dualCellPolytope hf).mp hx⟩,
   fun ⟨x, hx⟩ ↦ ⟨x, (mem_normalCellOfSlope_iff_mem_dualCellPolytope hf).mpr hx⟩⟩

/-- When `f.support` is nonempty, `f.newtonPolytope` is covered by the dual cells
`f.dualCellPolytope x`. -/
theorem mem_newtonPolytope_iff_exists_mem_dualCellPolytope {f : TropicalPolynomial n}
    (hf : f.support.Nonempty) (m : Fin n → ℝ) :
    m ∈ f.newtonPolytope ↔ ∃ x : Fin n → ℝ, m ∈ f.dualCellPolytope x :=
  (mem_newtonPolytope_iff_normalCellOfSlope_nonempty hf m).trans
    (normalCellOfSlope_nonempty_iff_exists_mem_dualCellPolytope hf m)

/-- **Fundamental Regular Subdivision Cover Theorem**: for nonempty `f.support` and `m : Fin n → ℝ`,
membership in `f.newtonPolytope`, nonemptiness of `f.normalCellOfSlope m`, and membership in some
`f.dualCellPolytope x` are mutually equivalent. -/
theorem regularSubdivision_cover_tfae {f : TropicalPolynomial n}
    (hf : f.support.Nonempty) (m : Fin n → ℝ) :
    [ m ∈ f.newtonPolytope,
      (f.normalCellOfSlope m).Nonempty,
      ∃ x : Fin n → ℝ, m ∈ f.dualCellPolytope x ].TFAE := by
  tfae_have 1 ↔ 2 := mem_newtonPolytope_iff_normalCellOfSlope_nonempty hf m
  tfae_have 2 ↔ 3 := normalCellOfSlope_nonempty_iff_exists_mem_dualCellPolytope hf m
  tfae_finish

/-- **Intrinsic Interior Slope Duality (Dual → Primal)**: if `m` lies in the intrinsic interior of
`f.dualCellPolytope x₀`, then `f.normalCellOfSlope m = f.closedCell (f.activeMonomials x₀)`. -/
theorem normalCellOfSlope_eq_closedCell_of_mem_intrinsicInterior_dualCellPolytope
    {f : TropicalPolynomial n} (hf : f.support.Nonempty) {x₀ m : Fin n → ℝ}
    (hm : m ∈ intrinsicInterior ℝ (f.dualCellPolytope x₀)) :
    f.normalCellOfSlope m = f.closedCell (f.activeMonomials x₀) := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [mem_closedCell_iff_subset_activeMonomials (f.activeMonomials_subset_support x₀)]
    intro w hw
    have hws := f.activeMonomials_subset_support x₀ hw
    have hact₀ : f.coeff w + dotProduct x₀ w = f.eval x₀ :=
      (f.mem_activeMonomials_iff_eq_eval x₀ hws).mp hw
    have hle_B : ∀ u ∈ (f.activeMonomials x₀ : Set (Fin n → ℝ)),
        dotProduct (x - x₀) u ≤ f.eval x - f.eval x₀ := fun u hu ↦ by
      have hu' := Finset.mem_coe.mp hu
      have hus := f.activeMonomials_subset_support x₀ hu'
      have hu₀ : f.coeff u + dotProduct x₀ u = f.eval x₀ :=
        (f.mem_activeMonomials_iff_eq_eval x₀ hus).mp hu'
      have hux : f.coeff u + dotProduct x u ≤ f.eval x := coeff_add_dotProduct_le_eval hus x
      rw [sub_dotProduct]; linarith
    have hm_le : dotProduct (x - x₀) m ≤ f.eval x - f.eval x₀ :=
      dotProduct_affineMap_le_of_mem_convexHull hle_B (intrinsicInterior_subset hm)
    have hx_le := hx x₀
    rw [sub_dotProduct, dotProduct_comm x m, dotProduct_comm x₀ m] at hm_le
    have hm_eq :
        dotAffine (x - x₀) 0 m = AffineMap.const ℝ (Fin n → ℝ) (f.eval x - f.eval x₀) m := by
      simp only [dotAffine, AffineMap.coe_mk, zero_add, AffineMap.const_apply]
      rw [sub_dotProduct, dotProduct_comm x m, dotProduct_comm x₀ m]; linarith
    have hw_eq := TauCeti.eq_of_le_of_mem_intrinsicInterior (a := dotAffine (x - x₀) 0)
      (b := AffineMap.const ℝ _ (f.eval x - f.eval x₀))
      (fun u hu ↦ by simpa [dotAffine] using hle_B u hu)
      (by simpa [dualCellPolytope_eq] using hm) hm_eq
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr hw))
    simp only [dotAffine, AffineMap.coe_mk, zero_add, AffineMap.const_apply, sub_dotProduct]
      at hw_eq
    exact (f.mem_activeMonomials_iff_eq_eval x hws).mpr (by rw [monomialEval_apply]; linarith)
  · have hsub : f.activeMonomials x₀ ⊆ f.activeMonomials x :=
      (f.mem_closedCell_iff_subset_activeMonomials (f.activeMonomials_subset_support x₀)).mp hx
    have hm_dual : m ∈ f.dualCellPolytope x :=
      convexHull_mono (Finset.coe_subset.mpr hsub) (intrinsicInterior_subset hm)
    exact (mem_normalCellOfSlope_iff_mem_dualCellPolytope hf).mpr hm_dual

/-- **Intrinsic Interior Slope Duality (Primal → Dual)**: if
`x₀ ∈ intrinsicInterior ℝ (f.normalCellOfSlope m)`, then
`f.normalCellOfSlope m = f.closedCell (f.activeMonomials x₀)` and `m ∈ f.dualCellPolytope x₀`. -/
theorem normalCellOfSlope_eq_closedCell_of_mem_intrinsicInterior {f : TropicalPolynomial n}
    (hf : f.support.Nonempty) {m x₀ : Fin n → ℝ}
    (hx₀ : x₀ ∈ intrinsicInterior ℝ (f.normalCellOfSlope m)) :
    f.normalCellOfSlope m = f.closedCell (f.activeMonomials x₀) ∧ m ∈ f.dualCellPolytope x₀ := by
  have hx₀_cell : x₀ ∈ f.normalCellOfSlope m := intrinsicInterior_subset hx₀
  have hm_dual : m ∈ f.dualCellPolytope x₀ :=
    (mem_normalCellOfSlope_iff_mem_dualCellPolytope hf).mp hx₀_cell
  refine ⟨?_, hm_dual⟩
  ext y
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · rw [mem_closedCell_iff_subset_activeMonomials (f.activeMonomials_subset_support x₀)]
    intro w hw
    have hws := f.activeMonomials_subset_support x₀ hw
    have hw₀ : f.coeff w + dotProduct x₀ w = f.eval x₀ :=
      (f.mem_activeMonomials_iff_eq_eval x₀ hws).mp hw
    let g : (Fin n → ℝ) →ᵃ[ℝ] ℝ := dotAffine (m - w) (f.eval x₀ - dotProduct m x₀ - f.coeff w)
    have hg_nn : ∀ z ∈ f.normalCellOfSlope m, 0 ≤ g z := fun z hz ↦ by
      have hz₁ := hz x₀
      have hzw := coeff_add_dotProduct_le_eval hws z
      simp only [g, dotAffine, AffineMap.coe_mk, sub_dotProduct, dotProduct_comm w z]
      linarith
    have hgx₀ : g x₀ = 0 := by
      simp only [g, dotAffine, AffineMap.coe_mk, sub_dotProduct, dotProduct_comm w x₀]
      linarith
    have hgy := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior hg_nn hx₀ hgx₀ hy
    have hy₁ := hy x₀
    have hy₂ := hx₀_cell y
    simp only [g, dotAffine, AffineMap.coe_mk, sub_dotProduct, dotProduct_comm w y] at hgy
    exact (f.mem_activeMonomials_iff_eq_eval y hws).mpr (by rw [monomialEval_apply]; linarith)
  · have hsub : f.activeMonomials x₀ ⊆ f.activeMonomials y :=
      (f.mem_closedCell_iff_subset_activeMonomials (f.activeMonomials_subset_support x₀)).mp hy
    exact (mem_normalCellOfSlope_iff_mem_dualCellPolytope hf).mpr
      (convexHull_mono (Finset.coe_subset.mpr hsub) hm_dual)

/-- Every slope `m ∈ f.newtonPolytope` admits an intrinsic-interior witness `x₀` realizing
`f.normalCellOfSlope m = f.closedCell (f.activeMonomials x₀)`. -/
theorem exists_mem_intrinsicInterior_normalCellOfSlope {f : TropicalPolynomial n}
    (hf : f.support.Nonempty) {m : Fin n → ℝ} (hm : m ∈ f.newtonPolytope) :
    ∃ x₀ ∈ intrinsicInterior ℝ (f.normalCellOfSlope m),
      f.normalCellOfSlope m = f.closedCell (f.activeMonomials x₀) ∧ m ∈ f.dualCellPolytope x₀ := by
  obtain ⟨x₀, hx₀⟩ :=
    (normalCellOfSlope_nonempty_of_mem_newtonPolytope hf hm).intrinsicInterior
      (f.convex_normalCellOfSlope m)
  exact ⟨x₀, hx₀, normalCellOfSlope_eq_closedCell_of_mem_intrinsicInterior hf hx₀⟩

/-- Every nonempty proper exposed face of `f.epigraph` equals `f.epigraphSlopeFace m` for some
slope `m ∈ f.newtonPolytope`. -/
theorem exists_epigraphSlopeFace_of_isExposed_epigraph {f : TropicalPolynomial n}
    (hf : f.support.Nonempty) {F : Set ((Fin n → ℝ) × ℝ)} (hF : IsExposed ℝ f.epigraph F)
    (hFne : F.Nonempty) (hFproper : F ≠ f.epigraph) :
    ∃ m ∈ f.newtonPolytope, F = f.epigraphSlopeFace m := by
  obtain ⟨L, hL⟩ := hF hFne
  obtain ⟨v, α, hL_eq⟩ := strongDual_prod_eq_dotProduct L
  obtain ⟨p₀, hp₀F⟩ := hFne
  have hp₀ : p₀ ∈ f.epigraph ∧ ∀ q ∈ f.epigraph, L q ≤ L p₀ := by rwa [hL] at hp₀F
  have hα_le : α ≤ 0 := by
    have hup : (p₀.1, p₀.2 + 1) ∈ f.epigraph := by
      rw [mem_epigraph_iff]; linarith [mem_epigraph_iff.mp hp₀.1]
    have hle := hp₀.2 _ hup
    rw [hL_eq, hL_eq] at hle
    linarith
  have hα_ne : α ≠ 0 := by
    intro hα0
    have hv_bd : ∀ x : Fin n → ℝ, dotProduct v x ≤ dotProduct v p₀.1 := fun x ↦ by
      have hle := hp₀.2 (x, f.eval x) (mem_epigraph_iff.mpr le_rfl)
      rw [hL_eq, hL_eq, hα0] at hle
      simpa using hle
    have hv0 : v = 0 := by
      have hvv := hv_bd (p₀.1 + v)
      rw [dotProduct_add] at hvv
      have hsq : dotProduct v v = 0 := le_antisymm (by linarith)
        (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i))
      have hcomp := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (v i)).mp hsq
      ext i; exact mul_self_eq_zero.mp (hcomp i (Finset.mem_univ i))
    apply hFproper
    rw [hL]
    ext q
    simp only [Set.mem_ofPred_eq, hL_eq, hv0, hα0, zero_dotProduct, zero_mul, add_zero, le_refl,
      implies_true, and_true]
  have hα_neg : α < 0 := lt_of_le_of_ne hα_le hα_ne
  let c : ℝ := (-α)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (neg_pos.mpr hα_neg)
  let m : Fin n → ℝ := c • v
  have hF_eq : F = f.epigraphSlopeFace m := by
    rw [hL]
    ext p
    simp only [Set.mem_ofPred_eq, mem_epigraphSlopeFace_iff_epigraph]
    refine and_congr_right fun _ ↦ forall₂_congr fun q _ ↦ ?_
    have hscale (r : (Fin n → ℝ) × ℝ) : c * L r = dotProduct m r.1 - r.2 := by
      rw [hL_eq, mul_add, smul_dotProduct, smul_eq_mul]
      have hcα : c * (α * r.2) = -r.2 := by dsimp [c]; field_simp [hα_neg.ne]
      rw [hcα]; ring
    rw [← hscale p, ← hscale q]
    exact ⟨fun h ↦ mul_le_mul_of_nonneg_left h hc_pos.le,
      fun h ↦ le_of_mul_le_mul_left h hc_pos⟩
  have hm_cell : (f.normalCellOfSlope m).Nonempty := by
    rw [← fst_image_epigraphSlopeFace, ← hF_eq]
    exact ⟨p₀.1, p₀, hp₀F, rfl⟩
  exact ⟨m, (mem_newtonPolytope_iff_normalCellOfSlope_nonempty hf m).mpr hm_cell, hF_eq⟩

/-- The $\mathbb{R}^n$-projection of any nonempty proper exposed face of `f.epigraph` equals
`f.closedCell (f.activeMonomials x₀)` for some `x₀ : Fin n → ℝ`. -/
theorem exists_closedCell_fst_image_of_isExposed_epigraph {f : TropicalPolynomial n}
    (hf : f.support.Nonempty) {F : Set ((Fin n → ℝ) × ℝ)} (hF : IsExposed ℝ f.epigraph F)
    (hFne : F.Nonempty) (hFproper : F ≠ f.epigraph) :
    ∃ x₀ : Fin n → ℝ, Prod.fst '' F = f.closedCell (f.activeMonomials x₀) := by
  obtain ⟨m, hm, rfl⟩ := exists_epigraphSlopeFace_of_isExposed_epigraph hf hF hFne hFproper
  obtain ⟨x₀, _, hcell, _⟩ := exists_mem_intrinsicInterior_normalCellOfSlope hf hm
  exact ⟨x₀, by rw [fst_image_epigraphSlopeFace, hcell]⟩

end EpigraphAndRegularSubdivision

/-! ### 3. Minimization on the Zero-Sum Hyperplane -/

section ZeroSumMinimization

variable {n : ℕ}

/-- Exact barycenter identity for a homogeneous tropical polynomial of degree `d`:
`((d / n) • 1) ⬝ᵥ y - f.eval y = -f.eval (Convexity.zeroSumProj (Fin n) y)`. -/
theorem bary_dotProduct_sub_eval {f : TropicalPolynomial n} {d : ℝ} [Nonempty (Fin n)]
    (hf_ne : f.support.Nonempty) (hf_hom : f.IsHomogeneous d) (y : Fin n → ℝ) :
    dotProduct ((d / (n : ℝ)) • (1 : Fin n → ℝ)) y - f.eval y =
      -f.eval (Convexity.zeroSumProj (Fin n) y : Fin n → ℝ) := by
  let c : ℝ := (∑ j : Fin n, y j) / (n : ℝ)
  have hy_split :
      y = (Convexity.zeroSumProj (Fin n) y : Fin n → ℝ) + c • (1 : Fin n → ℝ) := by
    ext i; simp [Convexity.zeroSumProj_apply, c]
  have heval : f.eval y = f.eval (Convexity.zeroSumProj (Fin n) y : Fin n → ℝ) + c * d := by
    conv_lhs => rw [hy_split]
    exact hf_hom.eval_add_smul_one hf_ne (Convexity.zeroSumProj (Fin n) y : Fin n → ℝ) c
  have hdot : dotProduct ((d / (n : ℝ)) • (1 : Fin n → ℝ)) y = c * d := by
    rw [smul_dotProduct, one_dotProduct, smul_eq_mul]
    dsimp only [c]; ring
  rw [hdot, heval]; ring

/-- For `x ∈ Convexity.zeroSumHyperplane (Fin n)`, `x` minimizes `f.eval` on
`Convexity.zeroSumHyperplane (Fin n)` iff `x` belongs to the normal cell of the homogeneous
barycenter `(d / n) • 1`. -/
theorem isMinOn_zeroSumHyperplane_iff_mem_normalCellOfSlope {f : TropicalPolynomial n} {d : ℝ}
    (hf_ne : f.support.Nonempty) (hf_hom : f.IsHomogeneous d)
    {x : Fin n → ℝ} (hx : x ∈ Convexity.zeroSumHyperplane (Fin n)) :
    IsMinOn f.eval (Convexity.zeroSumHyperplane (Fin n) : Set (Fin n → ℝ)) x ↔
      x ∈ f.normalCellOfSlope ((d / (n : ℝ)) • (1 : Fin n → ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun _ y ↦ Subsingleton.elim y x ▸ le_rfl,
      fun _ ↦ isMinOn_iff.mpr fun z _ ↦ Subsingleton.elim x z ▸ le_rfl⟩
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    rw [isMinOn_iff, mem_normalCellOfSlope_iff]
    have hbx : dotProduct ((d / (n : ℝ)) • (1 : Fin n → ℝ)) x - f.eval x = -f.eval x := by
      rw [bary_dotProduct_sub_eval hf_ne hf_hom x, Convexity.zeroSumProj_of_mem hx]
    constructor
    · intro hmin y
      rw [bary_dotProduct_sub_eval hf_ne hf_hom y, hbx]
      exact neg_le_neg (hmin _ (Convexity.zeroSumProj (Fin n) y).property)
    · intro hcell z hz
      have hle := hcell z
      rw [bary_dotProduct_sub_eval hf_ne hf_hom z, Convexity.zeroSumProj_of_mem hz, hbx] at hle
      exact neg_le_neg_iff.mp hle

/-- Joint zero-sum minimization characterization:
`x ∈ Convexity.zeroSumHyperplane (Fin n) ∧ IsMinOn f.eval ... x` holds iff
`x ∈ Convexity.zeroSumHyperplane (Fin n) ∧ x ∈ f.normalCellOfSlope ((d / n) • 1)`. -/
theorem mem_zeroSumHyperplane_and_isMinOn_iff {f : TropicalPolynomial n} {d : ℝ}
    (hf_ne : f.support.Nonempty) (hf_hom : f.IsHomogeneous d) (x : Fin n → ℝ) :
    (x ∈ Convexity.zeroSumHyperplane (Fin n) ∧
        IsMinOn f.eval (Convexity.zeroSumHyperplane (Fin n) : Set (Fin n → ℝ)) x) ↔
      x ∈ Convexity.zeroSumHyperplane (Fin n) ∧
        x ∈ f.normalCellOfSlope ((d / (n : ℝ)) • (1 : Fin n → ℝ)) :=
  ⟨fun ⟨hx, hmin⟩ ↦ ⟨hx, (isMinOn_zeroSumHyperplane_iff_mem_normalCellOfSlope hf_ne hf_hom hx).mp
      hmin⟩,
   fun ⟨hx, hcell⟩ ↦ ⟨hx, (isMinOn_zeroSumHyperplane_iff_mem_normalCellOfSlope hf_ne hf_hom hx).mpr
      hcell⟩⟩

/-- A homogeneous tropical polynomial `f` attains a minimum on
`Convexity.zeroSumHyperplane (Fin n)` iff the barycenter `(d / n) • 1` belongs to
`f.newtonPolytope`. -/
theorem exists_isMinOn_zeroSumHyperplane_iff_barycenter_mem_newtonPolytope
    {f : TropicalPolynomial n} {d : ℝ} (hf_ne : f.support.Nonempty)
    (hf_hom : f.IsHomogeneous d) :
    (∃ x ∈ Convexity.zeroSumHyperplane (Fin n),
        IsMinOn f.eval (Convexity.zeroSumHyperplane (Fin n) : Set (Fin n → ℝ)) x) ↔
      (d / (n : ℝ)) • (1 : Fin n → ℝ) ∈ f.newtonPolytope := by
  let bary : Fin n → ℝ := (d / (n : ℝ)) • (1 : Fin n → ℝ)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun _ ↦ let ⟨w, hw⟩ := hf_ne
        by rw [newtonPolytope_eq]; convert subset_convexHull ℝ _ (Finset.mem_coe.mpr hw),
      fun _ ↦ ⟨0, (Convexity.zeroSumHyperplane (Fin 0)).zero_mem,
        isMinOn_iff.mpr fun z _ ↦ Subsingleton.elim (0 : Fin 0 → ℝ) z ▸ le_rfl⟩⟩
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    constructor
    · rintro ⟨x, hx, hmin⟩
      exact (mem_newtonPolytope_iff_normalCellOfSlope_nonempty hf_ne bary).mpr
        ⟨x, (isMinOn_zeroSumHyperplane_iff_mem_normalCellOfSlope hf_ne hf_hom hx).mp hmin⟩
    · intro hbary
      obtain ⟨y, hy⟩ := normalCellOfSlope_nonempty_of_mem_newtonPolytope hf_ne hbary
      let py : Fin n → ℝ := Convexity.zeroSumProj (Fin n) y
      have hpy_mem : py ∈ Convexity.zeroSumHyperplane (Fin n) :=
        (Convexity.zeroSumProj (Fin n) y).property
      refine ⟨py, hpy_mem,
        (isMinOn_zeroSumHyperplane_iff_mem_normalCellOfSlope hf_ne hf_hom hpy_mem).mpr fun z ↦ ?_⟩
      have hpy : dotProduct bary py - f.eval py = dotProduct bary y - f.eval y := by
        rw [bary_dotProduct_sub_eval hf_ne hf_hom py,
          Convexity.zeroSumProj_of_mem hpy_mem, bary_dotProduct_sub_eval hf_ne hf_hom y]
      rw [hpy]; exact hy z

/-- When the homogeneous barycenter `(d / n) • 1` lies in the intrinsic interior of
`f.dualCellPolytope x₀`, the set of minimizers of `f.eval` on `Convexity.zeroSumHyperplane (Fin n)`
equals `f.closedCell (f.activeMonomials x₀) ∩ Convexity.zeroSumHyperplane (Fin n)`. -/
theorem setOf_isMinOn_zeroSumHyperplane_eq_closedCell_inter {f : TropicalPolynomial n} {d : ℝ}
    (hf_ne : f.support.Nonempty) (hf_hom : f.IsHomogeneous d) {x₀ : Fin n → ℝ}
    (hbary : (d / (n : ℝ)) • (1 : Fin n → ℝ) ∈ intrinsicInterior ℝ (f.dualCellPolytope x₀)) :
    {x : Fin n → ℝ | x ∈ Convexity.zeroSumHyperplane (Fin n) ∧
        IsMinOn f.eval (Convexity.zeroSumHyperplane (Fin n) : Set (Fin n → ℝ)) x} =
      f.closedCell (f.activeMonomials x₀) ∩
        (Convexity.zeroSumHyperplane (Fin n) : Set (Fin n → ℝ)) := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, SetLike.mem_coe]
  rw [mem_zeroSumHyperplane_and_isMinOn_iff hf_ne hf_hom x,
    normalCellOfSlope_eq_closedCell_of_mem_intrinsicInterior_dualCellPolytope hf_ne hbary,
    and_comm]

end ZeroSumMinimization

/-! ### 4. Interior Dual Cells and Boundedness Duality -/

section InteriorDualAndBoundedness

variable {n : ℕ}

/-- A subset `D ⊆ ℝⁿ` is an *interior dual cell* of `f` if `D` meets the intrinsic interior of
`f.newtonPolytope`. -/
def IsInteriorDualCell (f : TropicalPolynomial n) (D : Set (Fin n → ℝ)) : Prop :=
  (D ∩ intrinsicInterior ℝ f.newtonPolytope).Nonempty

/-- Defining formula for `TropicalPolynomial.IsInteriorDualCell`. -/
lemma isInteriorDualCell_def (f : TropicalPolynomial n) (D : Set (Fin n → ℝ)) :
    f.IsInteriorDualCell D = (D ∩ intrinsicInterior ℝ f.newtonPolytope).Nonempty := by rfl

/-- Simp-normal characterization of `TropicalPolynomial.IsInteriorDualCell`. -/
@[simp, grind =] lemma isInteriorDualCell_iff {f : TropicalPolynomial n}
    {D : Set (Fin n → ℝ)} :
    f.IsInteriorDualCell D ↔
      (D ∩ intrinsicInterior ℝ (convexHull ℝ (f.support : Set (Fin n → ℝ)))).Nonempty :=
  Iff.rfl

/-- Characterization of `TropicalPolynomial.IsInteriorDualCell` in terms of `f.newtonPolytope`. -/
lemma isInteriorDualCell_iff_newtonPolytope {f : TropicalPolynomial n} {D : Set (Fin n → ℝ)} :
    f.IsInteriorDualCell D ↔ (D ∩ intrinsicInterior ℝ f.newtonPolytope).Nonempty :=
  Iff.rfl

/-- A nonempty convex subset `D ⊆ f.newtonPolytope` is an interior dual cell iff it is not
contained in any proper exposed face of `f.newtonPolytope`. -/
theorem isInteriorDualCell_iff_not_subset_proper_exposed_face {f : TropicalPolynomial n}
    {D : Set (Fin n → ℝ)} (hDne : D.Nonempty) (hDconv : Convex ℝ D)
    (hDsub : D ⊆ f.newtonPolytope) :
    f.IsInteriorDualCell D ↔
      ∀ F : Set (Fin n → ℝ), IsExposed ℝ f.newtonPolytope F → D ⊆ F → F = f.newtonPolytope := by
  rw [isInteriorDualCell_iff_newtonPolytope]
  constructor
  · rintro ⟨m, hmD, hmInt⟩ F hF hDF
    exact hF.eq_of_mem_intrinsicInterior (hDF hmD) hmInt
  · intro hnot
    by_contra hdisj
    obtain ⟨d₀, hd₀Int⟩ := hDne.intrinsicInterior hDconv
    have hd₀D : d₀ ∈ D := intrinsicInterior_subset hd₀Int
    have hd₀P : d₀ ∈ f.newtonPolytope := hDsub hd₀D
    have hPpoly : Convex.IsPolytope f.newtonPolytope := ⟨f.support, rfl⟩
    let F : Set (Fin n → ℝ) := Convex.minimalFace f.newtonPolytope d₀
    have hFface : Convex.IsFace f.newtonPolytope F := Convex.isFace_minimalFace hPpoly hd₀P
    have hFexp : IsExposed ℝ f.newtonPolytope F := Convex.isFace_iff.mp hFface
    have hd₀F : d₀ ∈ F := Convex.mem_minimalFace f.newtonPolytope d₀
    have hFproper : F ≠ f.newtonPolytope := by
      intro heq
      apply hdisj
      refine ⟨d₀, hd₀D, ?_⟩
      rw [← heq]
      exact Convex.mem_intrinsicInterior_minimalFace hPpoly hd₀P
    obtain ⟨L, hL⟩ := hFexp ⟨d₀, hd₀F⟩
    have hd₀L : ∀ y ∈ f.newtonPolytope, L y ≤ L d₀ := by
      have := hd₀F
      rw [hL] at this
      exact this.2
    have hDF : D ⊆ F := fun y hyD ↦ by
      rw [hL]
      refine ⟨hDsub hyD, fun z hzP ↦ ?_⟩
      let g : (Fin n → ℝ) →ᵃ[ℝ] ℝ :=
        AffineMap.const ℝ (Fin n → ℝ) (L d₀) - L.toLinearMap.toAffineMap
      have hg_nn : ∀ u ∈ D, 0 ≤ g u := fun u huD ↦ by
        simp only [g, FunLike.coe_sub, Pi.sub_apply, AffineMap.const_apply,
          LinearMap.coe_toAffineMap, ContinuousLinearMap.coe_coe, sub_nonneg]
        exact hd₀L u (hDsub huD)
      have hgy := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior hg_nn hd₀Int (by simp [g]) hyD
      simp only [g, FunLike.coe_sub, Pi.sub_apply, AffineMap.const_apply,
        LinearMap.coe_toAffineMap, ContinuousLinearMap.coe_coe, sub_eq_zero] at hgy
      linarith [hd₀L z hzP]
    exact hFproper (hnot F hFexp hDF)

/-- A dual cell polytope `f.dualCellPolytope x₀` (for nonempty `f.support`) is an interior dual
cell iff it is not contained in any proper exposed face of `f.newtonPolytope`. -/
theorem isInteriorDualCell_dualCellPolytope_iff_not_subset_proper_exposed_face
    {f : TropicalPolynomial n} (hf : f.support.Nonempty) (x₀ : Fin n → ℝ) :
    f.IsInteriorDualCell (f.dualCellPolytope x₀) ↔
      ∀ F : Set (Fin n → ℝ), IsExposed ℝ f.newtonPolytope F →
        f.dualCellPolytope x₀ ⊆ F → F = f.newtonPolytope :=
  isInteriorDualCell_iff_not_subset_proper_exposed_face
    (Set.Nonempty.mono (subset_convexHull ℝ _) (Finset.coe_nonempty.mpr
      (f.activeMonomials_nonempty hf x₀)))
    (f.convex_dualCellPolytope x₀) (f.dualCellPolytope_subset_newtonPolytope x₀)

/-- Every closed tropical cell `f.closedCell B` is a convex polyhedron in $\mathbb{R}^n$. -/
theorem isConvexPolyhedron_closedCell (f : TropicalPolynomial n) (B : Finset (Fin n → ℝ)) :
    TauCeti.IsConvexPolyhedron (f.closedCell B) := by
  have heq : f.closedCell B =
      {x : Fin n → ℝ | ∀ p : B × f.support,
        dotContAffine (p.2.val - p.1.val) (f.coeff p.2.val - f.coeff p.1.val) x ≤ 0} := by
    ext x
    simp only [mem_closedCell, Set.mem_ofPred_eq, Prod.forall, Subtype.forall,
      dotContAffine_apply, sub_dotProduct]
    refine forall₄_congr fun w _ u _ ↦ ?_
    rw [dotProduct_comm u x, dotProduct_comm w x]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_forall _

private lemma sub_zeroSumProj_mem_span_one {n : ℕ} [Nonempty (Fin n)] (x : Fin n → ℝ) :
    x - (Convexity.zeroSumProj (Fin n) x : Fin n → ℝ) ∈
      Submodule.span ℝ {(1 : Fin n → ℝ)} := by
  rw [Submodule.mem_span_singleton]
  refine ⟨(∑ j : Fin n, x j) / (n : ℝ), ?_⟩
  ext i
  simp [Convexity.zeroSumProj_apply]

private lemma isConvexPolyhedron_zeroSumHyperplane (n : ℕ) :
    TauCeti.IsConvexPolyhedron (Convexity.zeroSumHyperplane (Fin n) : Set (Fin n → ℝ)) := by
  have heq : (Convexity.zeroSumHyperplane (Fin n) : Set (Fin n → ℝ)) =
      {x : Fin n → ℝ | ∀ b : Bool,
        (if b then dotContAffine (1 : Fin n → ℝ) 0
         else dotContAffine (-1 : Fin n → ℝ) 0) x ≤ 0} := by
    ext x
    simp only [SetLike.mem_coe, Convexity.mem_zeroSumHyperplane, Set.mem_ofPred_eq,
      Bool.forall_bool, Bool.false_eq_true, ↓reduceIte, dotContAffine_apply, zero_add,
      neg_dotProduct, one_dotProduct]
    exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ by linarith⟩
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_forall _

/-- `f.closedCell B ∩ Convexity.zeroSumHyperplane (Fin n)` is a convex polyhedron in
$\mathbb{R}^n$. -/
theorem isConvexPolyhedron_closedCell_inter_zeroSumHyperplane (f : TropicalPolynomial n)
    (B : Finset (Fin n → ℝ)) :
    TauCeti.IsConvexPolyhedron
      (f.closedCell B ∩ (Convexity.zeroSumHyperplane (Fin n) : Set (Fin n → ℝ))) :=
  (f.isConvexPolyhedron_closedCell B).inter (isConvexPolyhedron_zeroSumHyperplane n)

/-- When nonempty, `f.closedCell B ∩ Convexity.zeroSumHyperplane (Fin n)` is a
`Convex.IsCompactPolyhedron` iff it is bounded. -/
theorem isCompactPolyhedron_closedCell_inter_zeroSumHyperplane_iff_isBounded
    {f : TropicalPolynomial n} {B : Finset (Fin n → ℝ)}
    (hne : (f.closedCell B ∩ (Convexity.zeroSumHyperplane (Fin n) : Set (Fin n → ℝ))).Nonempty) :
    Convex.IsCompactPolyhedron
        (f.closedCell B ∩ (Convexity.zeroSumHyperplane (Fin n) : Set (Fin n → ℝ))) ↔
      Bornology.IsBounded
        (f.closedCell B ∩ (Convexity.zeroSumHyperplane (Fin n) : Set (Fin n → ℝ))) :=
  ⟨fun h ↦ h.isCompact.isBounded,
   fun hbd ↦ ⟨hne, Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨(f.isClosed_closedCell B).inter (Convexity.isClosed_zeroSumHyperplane (Fin n)), hbd⟩,
    isConvexPolyhedron_closedCell_inter_zeroSumHyperplane f B⟩⟩

/-- If `vectorSpan ℝ f.newtonPolytope ≤ Convexity.zeroSumHyperplane (Fin n)`, then `f` is
homogeneous of some degree `d`. -/
theorem isHomogeneous_of_vectorSpan_newtonPolytope_le_zeroSumHyperplane {f : TropicalPolynomial n}
    (hspan : vectorSpan ℝ f.newtonPolytope ≤ Convexity.zeroSumHyperplane (Fin n)) :
    ∃ d : ℝ, f.IsHomogeneous d := by
  rcases f.support.eq_empty_or_nonempty with hemp | ⟨w₀, hw₀⟩
  · exact ⟨0, fun w hw ↦ by simp [hemp] at hw⟩
  · refine ⟨∑ j : Fin n, w₀ j, fun w hw ↦ ?_⟩
    have hv : w - w₀ ∈ Convexity.zeroSumHyperplane (Fin n) := hspan
      (vsub_mem_vectorSpan ℝ (subset_convexHull ℝ _ (Finset.mem_coe.mpr hw))
        (subset_convexHull ℝ _ (Finset.mem_coe.mpr hw₀)))
    rw [Convexity.mem_zeroSumHyperplane] at hv
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, sub_eq_zero] at hv
    exact hv

/-- When `[Nonempty (Fin n)]` and
`vectorSpan ℝ f.newtonPolytope ≤ Convexity.zeroSumHyperplane (Fin n)`, `Convexity.zeroSumProj
(Fin n) x₀` belongs to
`f.closedCell (f.activeMonomials x₀) ∩ Convexity.zeroSumHyperplane (Fin n)`. -/
theorem zeroSumProj_mem_closedCell_activeMonomials_inter_zeroSumHyperplane
    {f : TropicalPolynomial n} [Nonempty (Fin n)]
    (hspan : vectorSpan ℝ f.newtonPolytope ≤ Convexity.zeroSumHyperplane (Fin n))
    (x₀ : Fin n → ℝ) :
    (Convexity.zeroSumProj (Fin n) x₀ : Fin n → ℝ) ∈
      f.closedCell (f.activeMonomials x₀) ∩
        (Convexity.zeroSumHyperplane (Fin n) : Set (Fin n → ℝ)) := by
  obtain ⟨d, hf_hom⟩ := isHomogeneous_of_vectorSpan_newtonPolytope_le_zeroSumHyperplane hspan
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (sub_zeroSumProj_mem_span_one x₀)
  have hx₀_cell : x₀ ∈ f.closedCell (f.activeMonomials x₀) :=
    (f.mem_closedCell_iff_subset_activeMonomials
      (f.activeMonomials_subset_support x₀)).mpr Subset.rfl
  have hx₀_eq : x₀ = (Convexity.zeroSumProj (Fin n) x₀ : Fin n → ℝ) + c • (1 : Fin n → ℝ) := by
    rw [add_comm, hc, sub_add_cancel]
  refine ⟨?_, (Convexity.zeroSumProj (Fin n) x₀).property⟩
  rw [← hf_hom.mem_closedCell_add_smul_one_iff (f.activeMonomials_subset_support x₀)
    (Convexity.zeroSumProj (Fin n) x₀ : Fin n → ℝ) c, ← hx₀_eq]
  exact hx₀_cell

/-- **Interior Dual Cell Boundedness Duality**: assuming
`vectorSpan ℝ f.newtonPolytope = Convexity.zeroSumHyperplane (Fin n)`, `B ⊆ f.support` is
nonempty, and `K := f.closedCell B ∩ Convexity.zeroSumHyperplane (Fin n)` is nonempty, `K` is
bounded iff `convexHull ℝ B` is an interior dual cell of `f`. -/
theorem isBounded_closedCell_inter_zeroSumHyperplane_iff {f : TropicalPolynomial n}
    (hspan : vectorSpan ℝ f.newtonPolytope = Convexity.zeroSumHyperplane (Fin n))
    {B : Finset (Fin n → ℝ)} (hBsub : B ⊆ f.support) (hBne : B.Nonempty)
    (hK : (f.closedCell B ∩ (Convexity.zeroSumHyperplane (Fin n) : Set (Fin n → ℝ))).Nonempty) :
    Bornology.IsBounded
        (f.closedCell B ∩ (Convexity.zeroSumHyperplane (Fin n) : Set (Fin n → ℝ))) ↔
      f.IsInteriorDualCell (convexHull ℝ (B : Set (Fin n → ℝ))) := by
  let K : Set (Fin n → ℝ) :=
    f.closedCell B ∩ (Convexity.zeroSumHyperplane (Fin n) : Set (Fin n → ℝ))
  let D : Set (Fin n → ℝ) := convexHull ℝ (B : Set (Fin n → ℝ))
  have hDne : D.Nonempty := Set.Nonempty.mono (subset_convexHull ℝ _) (Finset.coe_nonempty.mpr hBne)
  have hDsub : D ⊆ f.newtonPolytope := convexHull_mono hBsub
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · constructor
    · intro _
      refine ⟨0, ?_, ?_⟩
      · obtain ⟨w, hw⟩ := hBne
        rw [Subsingleton.elim (0 : Fin 0 → ℝ) w]
        exact subset_convexHull ℝ _ (Finset.mem_coe.mpr hw)
      · obtain ⟨w₀, hw₀⟩ := hBne
        have hP : f.newtonPolytope = {0} := by
          ext x
          rw [Subsingleton.elim x 0]
          simp only [Set.mem_singleton_iff, iff_true]
          rw [Subsingleton.elim (0 : Fin 0 → ℝ) w₀]
          exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (hBsub hw₀))
        rw [hP, intrinsicInterior_singleton, Set.mem_singleton_iff]
    · intro _
      exact (Metric.isBounded_iff_subset_closedBall (c := (0 : Fin 0 → ℝ))).mpr
        ⟨0, fun x _ ↦ by simp [Subsingleton.elim x 0]⟩
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    constructor
    · intro hKbd
      by_contra hnot
      have hnot_face : ¬ ∀ F : Set (Fin n → ℝ),
          IsExposed ℝ f.newtonPolytope F → D ⊆ F → F = f.newtonPolytope := by
        rwa [← isInteriorDualCell_iff_not_subset_proper_exposed_face hDne (convex_convexHull ℝ _)
          hDsub]
      push Not at hnot_face
      obtain ⟨F, hFexp, hDF, hFne_P⟩ := hnot_face
      have hFne : F.Nonempty := hDne.mono hDF
      obtain ⟨L, hL⟩ := hFexp hFne
      obtain ⟨u, hu⟩ := linearMap_eq_dotProduct L.toLinearMap
      let v : Fin n → ℝ := Convexity.zeroSumProj (Fin n) u
      have hv_zero : v ∈ Convexity.zeroSumHyperplane (Fin n) :=
          (Convexity.zeroSumProj (Fin n) u).property
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (sub_zeroSumProj_mem_span_one u)
      have hv_diff : ∀ y ∈ f.newtonPolytope, ∀ z ∈ f.newtonPolytope,
          dotProduct v y - dotProduct v z = L y - L z := fun y hy z hz ↦ by
        have hyz : y - z ∈ Convexity.zeroSumHyperplane (Fin n) :=
          hspan ▸ vsub_mem_vectorSpan ℝ hy hz
        have huv : u - v = c • (1 : Fin n → ℝ) := hc.symm
        have hperp : dotProduct (u - v) (y - z) = 0 := by
          rw [huv, smul_dotProduct, one_dotProduct,
            Convexity.mem_zeroSumHyperplane.mp hyz, smul_zero]
        rw [sub_dotProduct, dotProduct_sub, dotProduct_sub] at hperp
        have hu' (a : Fin n → ℝ) : L a = dotProduct u a := hu a
        rw [hu' y, hu' z]; linarith
      have hB_le : ∀ w ∈ B, ∀ w' ∈ f.support, dotProduct v w' ≤ dotProduct v w :=
          fun w hw w' hw' ↦ by
        have hwF : w ∈ F := hDF (subset_convexHull ℝ _ (Finset.mem_coe.mpr hw))
        rw [hL] at hwF
        have hw'P : w' ∈ f.newtonPolytope := subset_convexHull ℝ _ (Finset.mem_coe.mpr hw')
        have hLe := hwF.2 w' hw'P
        have hdiff := hv_diff w' hw'P w (hDsub (subset_convexHull ℝ _ (Finset.mem_coe.mpr hw)))
        linarith
      obtain ⟨w₀, hw₀B⟩ := hBne
      have hw₀F : w₀ ∈ F := hDF (subset_convexHull ℝ _ (Finset.mem_coe.mpr hw₀B))
      have hFsubP : F ⊆ f.newtonPolytope := fun y hy ↦ by rw [hL] at hy; exact hy.1
      obtain ⟨q₀, hq₀P, hq₀nF⟩ : ∃ q₀ ∈ f.newtonPolytope, q₀ ∉ F := by
        by_contra hall; push Not at hall
        exact hFne_P (Subset.antisymm hFsubP hall)
      have hq₀_lt : dotProduct v q₀ < dotProduct v w₀ := by
        have hw₀' := hw₀F
        rw [hL] at hw₀'
        have hlt : L q₀ < L w₀ := lt_of_le_of_ne (hw₀'.2 q₀ hq₀P) fun heq ↦ hq₀nF (by
          rw [hL]; exact ⟨hq₀P, fun z hzP ↦ heq ▸ hw₀'.2 z hzP⟩)
        have hdiff :=
          hv_diff q₀ hq₀P w₀ (hDsub (subset_convexHull ℝ _ (Finset.mem_coe.mpr hw₀B)))
        linarith
      have hv_ne : v ≠ 0 := fun hv0 ↦ by
        simp only [hv0, zero_dotProduct, lt_self_iff_false] at hq₀_lt
      obtain ⟨z₀, hz₀_cell, hz₀_zero⟩ := hK
      have hray : ∀ t : ℝ, 0 ≤ t → z₀ + t • v ∈ K := fun t ht ↦ by
        refine ⟨fun w hw w' hw' ↦ ?_, (Convexity.zeroSumHyperplane (Fin n)).add_mem hz₀_zero
          ((Convexity.zeroSumHyperplane (Fin n)).smul_mem t hv_zero)⟩
        have hz₀_le := hz₀_cell w hw w' hw'
        have hvt_le := mul_le_mul_of_nonneg_left (hB_le w hw w' hw') ht
        rw [add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul,
          smul_eq_mul, dotProduct_comm v w', dotProduct_comm v w] at *
        linarith
      obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : Fin n → ℝ)).mp hKbd
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      let t : ℝ := (max R 0 + ‖z₀‖ + 1) / ‖v‖
      have ht_pos : 0 < t := div_pos (by positivity) hv_pos
      have hbd : ‖z₀ + t • v‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR (hray t ht_pos.le)
      have htri : ‖t • v‖ ≤ ‖z₀ + t • v‖ + ‖z₀‖ := by
        simpa [add_sub_cancel_left] using norm_sub_le (z₀ + t • v) z₀
      have htv : ‖t • v‖ = max R 0 + ‖z₀‖ + 1 := by
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le, div_mul_cancel₀ _ hv_pos.ne']
      linarith [le_max_left R 0]
    · rintro ⟨m, hmD, hmInt⟩
      by_contra hKbd
      have hKconv : Convex ℝ K :=
        (f.convex_closedCell B).inter (Convexity.zeroSumHyperplane (Fin n)).convex
      have hKclosed : IsClosed K :=
        (f.isClosed_closedCell B).inter (Convexity.isClosed_zeroSumHyperplane (Fin n))
      obtain ⟨v, hv_rec, hv_ne⟩ :=
        Convex.exists_nonzero_mem_recessionCone_of_not_isBounded hKconv hKclosed hK hKbd
      obtain ⟨z₀, hz₀_cell, hz₀_zero⟩ := hK
      have hv_zero : v ∈ Convexity.zeroSumHyperplane (Fin n) := by
        have hz1 : z₀ + (1 : ℝ) • v ∈ K :=
          Set.mem_recessionCone.mp hv_rec z₀ ⟨hz₀_cell, hz₀_zero⟩ 1 zero_le_one
        rw [one_smul] at hz1
        simpa [add_sub_cancel_left] using
          (Convexity.zeroSumHyperplane (Fin n)).sub_mem hz1.2 hz₀_zero
      have hB_le : ∀ w ∈ B, ∀ w' ∈ f.support, dotProduct v w' ≤ dotProduct v w :=
          fun w hw w' hw' ↦ by
        by_contra hlt; push Not at hlt
        have hden : 0 < dotProduct v w' - dotProduct v w := sub_pos.mpr hlt
        let t : ℝ := (|f.coeff w + dotProduct z₀ w - (f.coeff w' + dotProduct z₀ w')| + 1) /
          (dotProduct v w' - dotProduct v w)
        have ht_pos : 0 < t := div_pos (by positivity) hden
        have hzt :=
          (Set.mem_recessionCone.mp hv_rec z₀ ⟨hz₀_cell, hz₀_zero⟩ t ht_pos.le).1 w hw w' hw'
        rw [add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul,
          smul_eq_mul] at hzt
        have hmul : t * (dotProduct v w' - dotProduct v w) =
            |f.coeff w + dotProduct z₀ w - (f.coeff w' + dotProduct z₀ w')| + 1 := by
          dsimp [t]; field_simp [hden.ne']
        linarith [le_abs_self (f.coeff w + dotProduct z₀ w - (f.coeff w' + dotProduct z₀ w'))]
      have hm_le : ∀ w' ∈ f.support, dotProduct v w' ≤ dotProduct v m := fun w' hw' ↦ by
        have h1 : ∀ w ∈ (B : Set (Fin n → ℝ)), dotProduct (-v) w ≤ -dotProduct v w' :=
            fun w hw ↦ by
          rw [neg_dotProduct]; exact neg_le_neg (hB_le w (Finset.mem_coe.mp hw) w' hw')
        have h2 := dotProduct_affineMap_le_of_mem_convexHull h1 hmD
        rw [neg_dotProduct] at h2; linarith
      have hP_eq : ∀ p ∈ f.newtonPolytope, dotProduct v p = dotProduct v m := fun p hp ↦ by
        have heq := TauCeti.eq_of_le_of_mem_intrinsicInterior (a := dotAffine v 0)
          (b := AffineMap.const ℝ (Fin n → ℝ) (dotProduct v m))
          (fun w' hw' ↦ by simpa [dotAffine] using hm_le w' (Finset.mem_coe.mp hw'))
          hmInt (by simp [dotAffine]) hp
        simpa [dotAffine] using heq
      have hv_span : v ∈ vectorSpan ℝ f.newtonPolytope := hspan ▸ hv_zero
      open scoped Pointwise in
      have hv_dot_of : ∀ u ∈ Submodule.span ℝ (f.newtonPolytope -ᵥ f.newtonPolytope),
          dotProduct v u = 0 := fun u hu ↦ by
        refine Submodule.span_induction ?_ (dotProduct_zero v)
          (fun a b _ _ ha hb ↦ by rw [dotProduct_add, ha, hb, add_zero])
          (fun c a _ ha ↦ by rw [dotProduct_smul, ha, smul_zero]) hu
        rintro w hw
        rcases Set.mem_vsub.mp hw with ⟨p, hp, q, hq, rfl⟩
        rw [vsub_eq_sub, dotProduct_sub, hP_eq p hp, hP_eq q hq, sub_self]
      have hv_dot : dotProduct v v = 0 := hv_dot_of v (by rwa [← vectorSpan_def])
      have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (v i)).mp hv_dot
      exact hv_ne (funext fun i ↦ mul_self_eq_zero.mp (hsq i (Finset.mem_univ i)))

/-- Under `vectorSpan ℝ f.newtonPolytope = Convexity.zeroSumHyperplane (Fin n)`, for nonempty
`B ⊆ f.support` with `(f.closedCell B ∩ Convexity.zeroSumHyperplane (Fin n)).Nonempty`,
`f.closedCell B ∩ Convexity.zeroSumHyperplane (Fin n)` is a `Convex.IsCompactPolyhedron` iff
`convexHull ℝ B` is an interior dual cell of `f`. -/
theorem isCompactPolyhedron_closedCell_inter_zeroSumHyperplane_iff {f : TropicalPolynomial n}
    (hspan : vectorSpan ℝ f.newtonPolytope = Convexity.zeroSumHyperplane (Fin n))
    {B : Finset (Fin n → ℝ)} (hBsub : B ⊆ f.support) (hBne : B.Nonempty)
    (hK : (f.closedCell B ∩ (Convexity.zeroSumHyperplane (Fin n) : Set (Fin n → ℝ))).Nonempty) :
    Convex.IsCompactPolyhedron
        (f.closedCell B ∩ (Convexity.zeroSumHyperplane (Fin n) : Set (Fin n → ℝ))) ↔
      f.IsInteriorDualCell (convexHull ℝ (B : Set (Fin n → ℝ))) :=
  (isCompactPolyhedron_closedCell_inter_zeroSumHyperplane_iff_isBounded hK).trans
    (isBounded_closedCell_inter_zeroSumHyperplane_iff hspan hBsub hBne hK)

private lemma nonempty_closedCell_activeMonomials_inter_zeroSumHyperplane
    {f : TropicalPolynomial n}
    (hspan : vectorSpan ℝ f.newtonPolytope ≤ Convexity.zeroSumHyperplane (Fin n))
    (x₀ : Fin n → ℝ) :
    (f.closedCell (f.activeMonomials x₀) ∩
      (Convexity.zeroSumHyperplane (Fin n) : Set (Fin n → ℝ))).Nonempty := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨x₀, (f.mem_closedCell_iff_subset_activeMonomials
      (f.activeMonomials_subset_support x₀)).mpr Subset.rfl, by simp⟩
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    exact ⟨Convexity.zeroSumProj (Fin n) x₀,
      zeroSumProj_mem_closedCell_activeMonomials_inter_zeroSumHyperplane hspan x₀⟩

/-- Under `vectorSpan ℝ f.newtonPolytope = Convexity.zeroSumHyperplane (Fin n)`,
`f.closedCell (f.activeMonomials x₀) ∩ Convexity.zeroSumHyperplane (Fin n)` is bounded iff
`f.dualCellPolytope x₀` is an interior dual cell of `f`. -/
theorem isBounded_closedCell_activeMonomials_inter_zeroSumHyperplane_iff {f : TropicalPolynomial n}
    (hf : f.support.Nonempty)
    (hspan : vectorSpan ℝ f.newtonPolytope = Convexity.zeroSumHyperplane (Fin n))
    (x₀ : Fin n → ℝ) :
    Bornology.IsBounded
        (f.closedCell (f.activeMonomials x₀) ∩
          (Convexity.zeroSumHyperplane (Fin n) : Set (Fin n → ℝ))) ↔
      f.IsInteriorDualCell (f.dualCellPolytope x₀) :=
  isBounded_closedCell_inter_zeroSumHyperplane_iff hspan (f.activeMonomials_subset_support x₀)
    (f.activeMonomials_nonempty hf x₀)
    (nonempty_closedCell_activeMonomials_inter_zeroSumHyperplane hspan.le x₀)

/-- Under `vectorSpan ℝ f.newtonPolytope = Convexity.zeroSumHyperplane (Fin n)`,
`f.closedCell (f.activeMonomials x₀) ∩ Convexity.zeroSumHyperplane (Fin n)` is a
`Convex.IsCompactPolyhedron` iff `f.dualCellPolytope x₀` is an interior dual cell of `f`. -/
theorem isCompactPolyhedron_closedCell_activeMonomials_inter_zeroSumHyperplane_iff
    {f : TropicalPolynomial n} (hf : f.support.Nonempty)
    (hspan : vectorSpan ℝ f.newtonPolytope = Convexity.zeroSumHyperplane (Fin n))
    (x₀ : Fin n → ℝ) :
    Convex.IsCompactPolyhedron
        (f.closedCell (f.activeMonomials x₀) ∩
          (Convexity.zeroSumHyperplane (Fin n) : Set (Fin n → ℝ))) ↔
      f.IsInteriorDualCell (f.dualCellPolytope x₀) :=
  isCompactPolyhedron_closedCell_inter_zeroSumHyperplane_iff hspan
    (f.activeMonomials_subset_support x₀) (f.activeMonomials_nonempty hf x₀)
    (nonempty_closedCell_activeMonomials_inter_zeroSumHyperplane hspan.le x₀)

/-- Direction-of-`affineSpan` formulation of
`isBounded_closedCell_activeMonomials_inter_zeroSumHyperplane_iff`. -/
theorem isBounded_closedCell_activeMonomials_inter_zeroSumHyperplane_iff_direction
    {f : TropicalPolynomial n} (hf : f.support.Nonempty)
    (hdir : (affineSpan ℝ f.newtonPolytope).direction = Convexity.zeroSumHyperplane (Fin n))
    (x₀ : Fin n → ℝ) :
    Bornology.IsBounded
        (f.closedCell (f.activeMonomials x₀) ∩
          (Convexity.zeroSumHyperplane (Fin n) : Set (Fin n → ℝ))) ↔
      f.IsInteriorDualCell (f.dualCellPolytope x₀) :=
  isBounded_closedCell_activeMonomials_inter_zeroSumHyperplane_iff hf
    (by rwa [← direction_affineSpan ℝ f.newtonPolytope]) x₀

end InteriorDualAndBoundedness

/-! ### 5. Planar Homogeneous Witnesses -/

section PlanarWitnesses

/-- Degree-2 planar homogeneous tropical polynomial
$f(x_0, x_1) = \max(2 x_0, 1 + x_0 + x_1, 2 x_1)$. -/
noncomputable def planarQuadTropPoly : TropicalPolynomial 2 where
  support := {![2, 0], ![1, 1], ![0, 2]}
  coeff w := if w = ![1, 1] then 1 else 0

private lemma planarQuadTropPoly_support_nonempty : planarQuadTropPoly.support.Nonempty :=
  ⟨![2, 0], by simp [planarQuadTropPoly]⟩

private lemma vectorSpan_planarQuadTropPoly :
    vectorSpan ℝ planarQuadTropPoly.newtonPolytope = Convexity.zeroSumHyperplane (Fin 2) := by
  let w₁ : Fin 2 → ℝ := ![1, 1]; let w₂ : Fin 2 → ℝ := ![0, 2]
  have hw_sum : ∀ w ∈ (planarQuadTropPoly.support : Set (Fin 2 → ℝ)), w 0 + w 1 = 2 := by
    intro w hw; simp only [planarQuadTropPoly, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hw; rcases hw with rfl | rfl | rfl <;> norm_num
  refine le_antisymm ?_ ?_
  · rw [← direction_affineSpan, newtonPolytope_eq, affineSpan_convexHull, direction_affineSpan,
      vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [SetLike.mem_coe, Convexity.mem_zeroSumHyperplane, Fin.sum_univ_two]
    have ha2 := hw_sum a ha; have hb2 := hw_sum b hb
    simp only [vsub_eq_sub, Pi.sub_apply]; linarith
  · intro v hv; rw [Convexity.mem_zeroSumHyperplane, Fin.sum_univ_two] at hv
    have hw₁P : w₁ ∈ planarQuadTropPoly.newtonPolytope :=
      subset_convexHull ℝ _ (by simp [planarQuadTropPoly, w₁])
    have hw₂P : w₂ ∈ planarQuadTropPoly.newtonPolytope :=
      subset_convexHull ℝ _ (by simp [planarQuadTropPoly, w₂])
    have hv_eq : v = v 0 • (w₁ - w₂) := by ext i; fin_cases i <;> simp [w₁, w₂]; linarith
    rw [hv_eq]; exact (vectorSpan ℝ _).smul_mem (v 0) (vsub_mem_vectorSpan ℝ hw₁P hw₂P)

/-- Positive and negative duality witnesses on `Fin 2 → ℝ`: for `planarQuadTropPoly`, the origin
gives an interior dual cell and a bounded central cell on `Convexity.zeroSumHyperplane (Fin 2)`,
whereas `(2, 0)` gives a boundary vertex dual cell and an unbounded ray on
`Convexity.zeroSumHyperplane (Fin 2)`. -/
theorem exists_isInteriorDualCell_bounded_and_unbounded_fin_two :
    ∃ (f : TropicalPolynomial 2) (x₀ x₁ : Fin 2 → ℝ),
      f.support.Nonempty ∧
      f.IsHomogeneous 2 ∧
      vectorSpan ℝ f.newtonPolytope = Convexity.zeroSumHyperplane (Fin 2) ∧
      f.IsInteriorDualCell (f.dualCellPolytope x₀) ∧
      Bornology.IsBounded
        (f.closedCell (f.activeMonomials x₀) ∩
          (Convexity.zeroSumHyperplane (Fin 2) : Set (Fin 2 → ℝ))) ∧
      Convex.IsCompactPolyhedron
        (f.closedCell (f.activeMonomials x₀) ∩
          (Convexity.zeroSumHyperplane (Fin 2) : Set (Fin 2 → ℝ))) ∧
      ¬ f.IsInteriorDualCell (f.dualCellPolytope x₁) ∧
      ¬ Bornology.IsBounded
        (f.closedCell (f.activeMonomials x₁) ∩
          (Convexity.zeroSumHyperplane (Fin 2) : Set (Fin 2 → ℝ))) := by
  let f := planarQuadTropPoly
  let w₀ : Fin 2 → ℝ := ![2, 0]; let w₁ : Fin 2 → ℝ := ![1, 1]; let w₂ : Fin 2 → ℝ := ![0, 2]
  have hf_ne : f.support.Nonempty := planarQuadTropPoly_support_nonempty
  have hf_hom : f.IsHomogeneous 2 := fun w hw ↦ by
    simp only [f, planarQuadTropPoly, Finset.mem_insert, Finset.mem_singleton] at hw
    rw [Fin.sum_univ_two]; rcases hw with rfl | rfl | rfl <;> norm_num
  have hspan : vectorSpan ℝ f.newtonPolytope = Convexity.zeroSumHyperplane (Fin 2) :=
    vectorSpan_planarQuadTropPoly
  let x₀ : Fin 2 → ℝ := 0; let x₁ : Fin 2 → ℝ := ![2, 0]
  have hact0 : f.activeMonomials x₀ = {w₁} := by
    ext w; simp only [f, planarQuadTropPoly, x₀, mem_activeMonomials, Finset.mem_insert,
      Finset.mem_singleton, zero_dotProduct, add_zero]
    refine ⟨?_, fun h ↦ h ▸ ⟨Or.inr (Or.inl rfl), fun w' hw' ↦ by
      rcases hw' with rfl | rfl | rfl <;> norm_num [w₁]⟩⟩
    rintro ⟨(rfl | rfl | rfl), hmax⟩
    · have h1 := hmax w₁ (by simp [w₁]); simp [w₁] at h1; norm_num at h1
    · rfl
    · have h1 := hmax w₁ (by simp [w₁]); simp [w₁] at h1; norm_num at h1
  have hw1_int : w₁ ∈ intrinsicInterior ℝ f.newtonPolytope := by
    rw [TauCeti.mem_intrinsicInterior_iff_eventually]
    refine ⟨subset_affineSpan ℝ _ (subset_convexHull ℝ _ (by simp [f, planarQuadTropPoly, w₁])), ?_⟩
    have hev : ∀ᶠ y : Fin 2 → ℝ in nhds w₁, y 0 ∈ Ioo (0 : ℝ) 2 :=
      ((continuous_apply (0 : Fin 2)).continuousAt (x := w₁)).eventually
        (isOpen_Ioo.mem_nhds (by norm_num [w₁]))
    filter_upwards [hev] with y hy0 hyA
    have hy_sub : y - w₁ ∈ Convexity.zeroSumHyperplane (Fin 2) := by
      rw [← hspan, ← direction_affineSpan]
      exact AffineSubspace.vsub_mem_direction hyA
        (subset_affineSpan ℝ _ (subset_convexHull ℝ _ (by simp [f, planarQuadTropPoly, w₁])))
    rw [Convexity.mem_zeroSumHyperplane, Fin.sum_univ_two] at hy_sub
    have hy_sum : y 0 + y 1 = 2 := by
      simp only [Pi.sub_apply, w₁, Matrix.cons_val_zero, Matrix.cons_val_one] at hy_sub; linarith
    let t : ℝ := y 0 / 2
    have hy_comb : t • w₀ + (1 - t) • w₂ = y := by ext i; fin_cases i <;> simp [t, w₀, w₂]; linarith
    rw [← hy_comb, newtonPolytope_eq]
    exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp [f, planarQuadTropPoly, w₀]))
      (subset_convexHull ℝ _ (by simp [f, planarQuadTropPoly, w₂]))
      (by dsimp [t]; linarith [hy0.1]) (by dsimp [t]; linarith [hy0.2]) (by ring)
  have hint0 : f.IsInteriorDualCell (f.dualCellPolytope x₀) := by
    rw [isInteriorDualCell_iff_newtonPolytope, dualCellPolytope_eq, hact0]
    exact ⟨w₁, subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_singleton_self w₁)), hw1_int⟩
  have hact1 : f.activeMonomials x₁ = {w₀} := by
    ext w; simp only [f, planarQuadTropPoly, x₁, mem_activeMonomials, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨?_, fun h ↦ h ▸ ⟨Or.inl rfl, fun w' hw' ↦ by
      rcases hw' with rfl | rfl | rfl <;> simp [w₀, dotProduct, Fin.sum_univ_two]; norm_num⟩⟩
    rintro ⟨(rfl | rfl | rfl), hmax⟩
    · rfl
    · have h0 := hmax w₀ (by simp [w₀])
      simp [w₀, dotProduct, Fin.sum_univ_two] at h0; norm_num at h0
    · have h0 := hmax w₀ (by simp [w₀])
      simp [w₀, dotProduct, Fin.sum_univ_two] at h0; norm_num at h0
  have hnot_int1 : ¬ f.IsInteriorDualCell (f.dualCellPolytope x₁) := by
    rw [isInteriorDualCell_dualCellPolytope_iff_not_subset_proper_exposed_face hf_ne x₁]
    intro hall
    let L : StrongDual ℝ (Fin 2 → ℝ) := ContinuousLinearMap.proj (0 : Fin 2)
    let F : Set (Fin 2 → ℝ) := {w ∈ f.newtonPolytope | ∀ y ∈ f.newtonPolytope, L y ≤ L w}
    have hFexp : IsExposed ℝ f.newtonPolytope F := fun _ ↦ ⟨L, rfl⟩
    have h_le2 : ∀ y ∈ f.newtonPolytope, y 0 ≤ 2 := fun y hy ↦ by
      have h0 : ∀ w ∈ (f.support : Set (Fin 2 → ℝ)), dotProduct w₀ w ≤ 4 := fun w hw ↦ by
        simp only [f, planarQuadTropPoly, Finset.coe_insert, Finset.coe_singleton,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rcases hw with rfl | rfl | rfl <;> simp [w₀, dotProduct, Fin.sum_univ_two] <;> norm_num
      have h1 := dotProduct_affineMap_le_of_mem_convexHull h0 hy
      simp only [w₀, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        zero_mul, add_zero] at h1
      linarith
    have hw₀F : w₀ ∈ F := ⟨subset_convexHull ℝ _ (by simp [f, planarQuadTropPoly, w₀]),
      fun y hy ↦ by simpa [L, w₀] using h_le2 y hy⟩
    have hsubF : f.dualCellPolytope x₁ ⊆ F := by
      rw [dualCellPolytope_eq, hact1, Finset.coe_singleton, convexHull_singleton]
      exact Set.singleton_subset_iff.mpr hw₀F
    have hw₁F : w₁ ∈ F := (hall F hFexp hsubF).symm ▸
      subset_convexHull ℝ _ (by simp [f, planarQuadTropPoly, w₁])
    have hw₁_le : L w₀ ≤ L w₁ :=
      hw₁F.2 w₀ (subset_convexHull ℝ _ (by simp [f, planarQuadTropPoly, w₀]))
    simp only [L, ContinuousLinearMap.proj_apply, w₀, w₁, Matrix.cons_val_zero] at hw₁_le
    norm_num at hw₁_le
  have hbd0 := (isBounded_closedCell_activeMonomials_inter_zeroSumHyperplane_iff hf_ne hspan x₀).mpr
    hint0
  have hcp0 :=
    (isCompactPolyhedron_closedCell_activeMonomials_inter_zeroSumHyperplane_iff hf_ne hspan x₀).mpr
      hint0
  have hnbd1 : ¬ Bornology.IsBounded (f.closedCell (f.activeMonomials x₁) ∩
      (Convexity.zeroSumHyperplane (Fin 2) : Set (Fin 2 → ℝ))) := fun h ↦ hnot_int1
    ((isBounded_closedCell_activeMonomials_inter_zeroSumHyperplane_iff hf_ne hspan x₁).mp h)
  exact ⟨f, x₀, x₁, hf_ne, hf_hom, hspan, hint0, hbd0, hcp0, hnot_int1, hnbd1⟩

end PlanarWitnesses

end TropicalPolynomial
