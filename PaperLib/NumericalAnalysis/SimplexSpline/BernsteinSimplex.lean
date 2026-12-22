module

public import PaperLib.NumericalAnalysis.FiniteElement.SimplexLattice
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.LinearAlgebra.AffineSpace.Basis

import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Simplicial Bernstein--Bézier Polynomials and Face Restriction

Arbitrary-dimension simplicial Bernstein--Bézier representation on a `k`-dimensional real vector
space `E` equipped with `S : Affine.Simplex ℝ E k` (`Module.finrank ℝ E = k`): simplicial
multi-indices and face support, affine barycentric coordinates and Bernstein polynomials, the
Bernstein--Bézier basis and face-restriction characterization, permutation and affine covariance,
and explicit quadratic planar triangle examples.

## Main declarations

* `SimplexSpline.SimplexMultiIndex`, `SimplexSpline.simplexMultiIndexEquivPrincipalLattice`,
  `SimplexSpline.card_simplexMultiIndex`, `SimplexSpline.SimplexMultiIndex.IsSupportedOn`,
  `SimplexSpline.SimplexMultiIndex.supportedEquiv`, `Module.polyFunPullbackEquiv`
* `Affine.Simplex.toAffineBasis`, `Affine.Simplex.barycentricCoordAffine`,
  `Affine.Simplex.bernsteinPoly`, `Affine.Simplex.bernsteinBasis`,
  `Affine.Simplex.bernsteinCoeff`, `Affine.Simplex.eq_sum_bernsteinCoeff_mul_bernsteinPoly`,
  `Affine.Simplex.eqOn_zero_convexHull_image_points_iff_bernsteinCoeff_eq_zero`,
  `Affine.Simplex.eqOn_convexHull_image_points_iff_bernsteinCoeff_eq`,
  `Affine.Simplex.stdPlanarTriangle`,
  `Affine.Simplex.stdPlanarTriangle_edge_restriction_benchmark`

## References

* Maritza Sirvent, Tatyana Sorokina, Nelly Villamizar, Beihui Yuan, *Multivariate polynomial
  splines on generalized oranges*, arXiv:2307.09627 (2023) (source licensed under CC BY 4.0).
-/

public section
open scoped Nat

/-! ### 1. Simplicial Multi-Indices and Face Support -/

namespace SimplexSpline

/-- Homogeneous `(k + 1)`-tuples `α : Fin (k + 1) → ℕ` summing to `d`. -/
abbrev SimplexMultiIndex (k d : ℕ) : Type := {α : Fin (k + 1) → ℕ // ∑ a : Fin (k + 1), α a = d}

/-- Computable `Fintype` structure on `SimplexSpline.SimplexMultiIndex k d`. -/
instance instFintypeSimplexMultiIndex (k d : ℕ) : Fintype (SimplexMultiIndex k d) :=
  Fintype.ofFinset (p := {α : Fin (k + 1) → ℕ | ∑ a : Fin (k + 1), α a = d})
    (Finset.finAntidiagonal (k + 1) d) fun _ ↦ Finset.mem_finAntidiagonal

/-- Canonical multi-index `(d, 0, …, 0)` in `SimplexSpline.SimplexMultiIndex k d`. -/
instance instInhabitedSimplexMultiIndex (k d : ℕ) : Inhabited (SimplexMultiIndex k d) :=
  ⟨⟨Pi.single 0 d, by simp⟩⟩

namespace SimplexMultiIndex
section Basic
variable {k k' m d : ℕ}

@[simp, grind =] theorem sum_eq (α : SimplexMultiIndex k d) : ∑ a : Fin (k + 1), α.val a = d :=
  α.property

/-- Every component of a degree-`d` simplicial multi-index is at most `d`. -/
theorem apply_le (α : SimplexMultiIndex k d) (a : Fin (k + 1)) : α.val a ≤ d :=
  (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)).trans α.sum_eq.le

/-- At degree `d = 0`, `SimplexMultiIndex k 0` has at most one element. -/
instance instSubsingletonZero (k : ℕ) : Subsingleton (SimplexMultiIndex k 0) :=
  ⟨fun α β ↦ Subtype.ext <| funext fun a ↦ by
    rw [Nat.eq_zero_of_le_zero (α.apply_le a), Nat.eq_zero_of_le_zero (β.apply_le a)]⟩

/-- Reindex a simplicial multi-index along `e : Fin (k + 1) ≃ Fin (k' + 1)` via `α ∘ e.symm`. -/
def reindex (α : SimplexMultiIndex k d) (e : Fin (k + 1) ≃ Fin (k' + 1)) :
    SimplexMultiIndex k' d :=
  ⟨α.val ∘ e.symm, by
    simpa only [Function.comp_apply] using (Equiv.sum_comp e.symm α.val).trans α.property⟩

@[simp, grind =] theorem reindex_apply (α : SimplexMultiIndex k d)
    (e : Fin (k + 1) ≃ Fin (k' + 1)) (a : Fin (k' + 1)) :
    (α.reindex e).val a = α.val (e.symm a) := by rfl

@[simp] theorem reindex_refl (α : SimplexMultiIndex k d) : α.reindex (Equiv.refl _) = α := by
  ext a; simp

@[simp] theorem reindex_trans {k₃ : ℕ} (α : SimplexMultiIndex k d)
    (e₁₂ : Fin (k + 1) ≃ Fin (k' + 1)) (e₂₃ : Fin (k' + 1) ≃ Fin (k₃ + 1)) :
    α.reindex (e₁₂.trans e₂₃) = (α.reindex e₁₂).reindex e₂₃ := by ext a; simp

@[simp] theorem reindex_symm_reindex (α : SimplexMultiIndex k d)
    (e : Fin (k + 1) ≃ Fin (k' + 1)) : (α.reindex e).reindex e.symm = α := by ext a; simp

@[simp] theorem reindex_reindex_symm (β : SimplexMultiIndex k' d)
    (e : Fin (k + 1) ≃ Fin (k' + 1)) : (β.reindex e.symm).reindex e = β := by ext a; simp

/-- Equivalence `SimplexMultiIndex k d ≃ SimplexMultiIndex k' d` induced by `e`. -/
def reindexEquiv (e : Fin (k + 1) ≃ Fin (k' + 1)) :
    SimplexMultiIndex k d ≃ SimplexMultiIndex k' d :=
  ⟨fun α ↦ α.reindex e, fun β ↦ β.reindex e.symm, fun α ↦ α.reindex_symm_reindex e,
    fun β ↦ β.reindex_reindex_symm e⟩

@[simp, grind =] theorem reindexEquiv_apply (e : Fin (k + 1) ≃ Fin (k' + 1))
    (α : SimplexMultiIndex k d) : reindexEquiv e α = α.reindex e := by rfl

@[simp, grind =] theorem reindexEquiv_symm (e : Fin (k + 1) ≃ Fin (k' + 1)) :
    (reindexEquiv e (d := d)).symm = reindexEquiv e.symm := by rfl

/-- Multinomial coefficients are invariant under reindexing of simplicial multi-indices. -/
@[simp, grind =] theorem multinomial_reindex (α : SimplexMultiIndex k d)
    (e : Fin (k + 1) ≃ Fin (k' + 1)) :
    Nat.multinomial Finset.univ (α.reindex e).val = Nat.multinomial Finset.univ α.val := by
  rw [Nat.multinomial, Nat.multinomial, (α.reindex e).sum_eq, α.sum_eq]
  congr 1; simp only [reindex_apply]; exact Equiv.prod_comp e.symm fun a ↦ (α.val a)!

/-- A simplicial multi-index `α` is supported on `J` when `α.1 a = 0` for every `a ∉ J`. -/
@[expose] def IsSupportedOn (α : SimplexMultiIndex k d) (J : Finset (Fin (k + 1))) : Prop :=
  ∀ a : Fin (k + 1), a ∉ J → α.val a = 0

@[grind =] theorem isSupportedOn_iff {α : SimplexMultiIndex k d} {J : Finset (Fin (k + 1))} :
    α.IsSupportedOn J ↔ ∀ a : Fin (k + 1), a ∉ J → α.val a = 0 := Iff.rfl

/-- Decidability of `SimplexMultiIndex.IsSupportedOn`. -/
instance instDecidableIsSupportedOn (α : SimplexMultiIndex k d) (J : Finset (Fin (k + 1))) :
    Decidable (α.IsSupportedOn J) := inferInstanceAs (Decidable (∀ a, a ∉ J → α.val a = 0))

@[simp, grind =] theorem isSupportedOn_univ (α : SimplexMultiIndex k d) :
    α.IsSupportedOn Finset.univ := fun _ h ↦ (h (Finset.mem_univ _)).elim

@[simp, grind =] theorem isSupportedOn_empty_iff {α : SimplexMultiIndex k d} :
    α.IsSupportedOn ∅ ↔ d = 0 := by
  refine ⟨fun h ↦ ?_, fun hd a _ ↦ by subst hd; exact Nat.eq_zero_of_le_zero (α.apply_le a)⟩
  rw [← α.sum_eq]; exact Finset.sum_eq_zero fun a _ ↦ h a (Finset.notMem_empty a)

/-- Monotonicity of `IsSupportedOn` in the vertex subset `J`. -/
theorem IsSupportedOn.mono {α : SimplexMultiIndex k d} {J₁ J₂ : Finset (Fin (k + 1))}
    (hJ : J₁ ⊆ J₂) (hα : α.IsSupportedOn J₁) : α.IsSupportedOn J₂ :=
  fun a ha ↦ hα a fun ha₁ ↦ ha (hJ ha₁)

@[simp, grind =] theorem isSupportedOn_inter_iff {α : SimplexMultiIndex k d}
    {J₁ J₂ : Finset (Fin (k + 1))} :
    α.IsSupportedOn (J₁ ∩ J₂) ↔ α.IsSupportedOn J₁ ∧ α.IsSupportedOn J₂ := by
  simp only [isSupportedOn_iff, Finset.mem_inter, not_and_or]
  exact ⟨fun h ↦ ⟨fun a ha ↦ h a (Or.inl ha), fun a ha ↦ h a (Or.inr ha)⟩,
    fun ⟨h₁, h₂⟩ a ha ↦ ha.elim (h₁ a) (h₂ a)⟩

/-- If `α` is supported on `J`, its entries over `J` sum to `d`. -/
theorem IsSupportedOn.sum_eq {α : SimplexMultiIndex k d} {J : Finset (Fin (k + 1))}
    (hα : α.IsSupportedOn J) : ∑ a ∈ J, α.val a = d := by
  rw [Finset.sum_subset (Finset.subset_univ J) fun a _ ha ↦ hα a ha, α.sum_eq]

@[simp, grind =] theorem isSupportedOn_reindex_iff (α : SimplexMultiIndex k d)
    (e : Fin (k + 1) ≃ Fin (k' + 1)) (J : Finset (Fin (k + 1))) :
    (α.reindex e).IsSupportedOn (J.map e.toEmbedding) ↔ α.IsSupportedOn J := by
  simp only [isSupportedOn_iff, reindex_apply, Finset.mem_map_equiv]
  exact ⟨fun h a ha ↦ by simpa using h (e a) (by simpa using ha), fun h b hb ↦ h (e.symm b) hb⟩

/-- Bijection between `J`-supported multi-indices (`|J| = m + 1`) and `SimplexMultiIndex m d`. -/
def supportedEquiv {J : Finset (Fin (k + 1))} (hJ : J.card = m + 1) :
    {α : SimplexMultiIndex k d // α.IsSupportedOn J} ≃ SimplexMultiIndex m d where
  toFun α := ⟨fun i ↦ α.val.val (J.orderEmbOfFin hJ i), by
    have hmap := Finset.sum_map Finset.univ (J.orderEmbOfFin hJ).toEmbedding α.val.val
    simp only [RelEmbedding.coe_toEmbedding, Finset.map_orderEmbOfFin_univ,
      α.property.sum_eq] at hmap
    exact hmap.symm⟩
  invFun β := ⟨⟨fun a ↦ if ha : a ∈ J then β.val ((J.orderIsoOfFin hJ).symm ⟨a, ha⟩) else 0, by
    rw [← Finset.sum_subset (Finset.subset_univ J) fun a _ ha ↦ by simp [ha],
      ← Finset.sum_attach J]
    exact (Fintype.sum_equiv (J.orderIsoOfFin hJ).toEquiv.symm _ β.val
      fun _ ↦ by simp).trans β.sum_eq⟩, fun a ha ↦ by simp [ha]⟩
  left_inv α := by
    ext a; by_cases ha : a ∈ J
    · have ha' : J.orderEmbOfFin hJ ((J.orderIsoOfFin hJ).symm ⟨a, ha⟩) = a := by
        rw [← Finset.coe_orderIsoOfFin_apply]
        exact congrArg Subtype.val ((J.orderIsoOfFin hJ).apply_symm_apply ⟨a, ha⟩)
      simp [ha, ha']
    · simp [ha, α.property a ha]
  right_inv β := by
    ext i; have hi : J.orderEmbOfFin hJ i ∈ J := J.orderEmbOfFin_mem hJ i
    have hsub : (⟨J.orderEmbOfFin hJ i, hi⟩ : J) = J.orderIsoOfFin hJ i :=
      Subtype.ext (Finset.coe_orderIsoOfFin_apply J hJ i).symm
    change (if h : J.orderEmbOfFin hJ i ∈ J then
      β.val ((J.orderIsoOfFin hJ).symm ⟨J.orderEmbOfFin hJ i, h⟩) else 0) = β.val i
    simp [hi, hsub]

@[simp, grind =] theorem supportedEquiv_apply {J : Finset (Fin (k + 1))} (hJ : J.card = m + 1)
    (α : {α : SimplexMultiIndex k d // α.IsSupportedOn J}) (i : Fin (m + 1)) :
    (supportedEquiv hJ α).val i = α.val.val (J.orderEmbOfFin hJ i) := by rfl

/-- Multinomial coefficients are preserved under `SimplexMultiIndex.supportedEquiv`. -/
@[simp, grind =] theorem multinomial_supportedEquiv {J : Finset (Fin (k + 1))}
    (hJ : J.card = m + 1) (α : {α : SimplexMultiIndex k d // α.IsSupportedOn J}) :
    Nat.multinomial Finset.univ (supportedEquiv hJ α).val =
      Nat.multinomial Finset.univ α.val.val := by
  rw [Nat.multinomial, Nat.multinomial, (supportedEquiv hJ α).sum_eq, α.val.sum_eq]; congr 1
  have hp := Finset.prod_map Finset.univ (J.orderEmbOfFin hJ).toEmbedding fun a ↦ (α.val.val a)!
  rw [RelEmbedding.coe_toEmbedding, Finset.map_orderEmbOfFin_univ] at hp
  rw [show (∏ i, ((supportedEquiv hJ α).val i)!) = ∏ a ∈ J, (α.val.val a)! from hp.symm,
    Finset.prod_subset (Finset.subset_univ J)]
  intro a _ ha; simp [α.property a ha]
end Basic
end SimplexMultiIndex

/-- Bijection between `SimplexMultiIndex k d` and `MvPolynomial.PrincipalLattice k d`. -/
def simplexMultiIndexEquivPrincipalLattice (k d : ℕ) :
    SimplexMultiIndex k d ≃ MvPolynomial.PrincipalLattice k d where
  toFun α := ⟨Fin.init α.val, by
    have hsum : ∑ j : Fin k, α.val (Fin.castSucc j) + α.val (Fin.last k) = d := by
      rw [← Fin.sum_univ_castSucc, α.sum_eq]
    exact (by simp [Fin.init_def] : ∑ j, Fin.init α.val j = ∑ j, α.val (Fin.castSucc j)).trans_le
      ((Nat.le_add_right _ _).trans_eq hsum)⟩
  invFun β := ⟨Fin.snoc β.val (MvPolynomial.barycentricSlack β), by
    rw [Fin.sum_univ_castSucc]; simp⟩
  left_inv α := Subtype.ext <| by
    have hsum := α.sum_eq; rw [Fin.sum_univ_castSucc] at hsum
    have hlast : d - ∑ j : Fin k, α.val (Fin.castSucc j) = α.val (Fin.last k) := by omega
    simpa [MvPolynomial.barycentricSlack_def, Fin.init_def, hlast] using Fin.snoc_init_self α.val
  right_inv β := Subtype.ext <| by ext j; simp [Fin.init_def]

@[simp, grind =] theorem simplexMultiIndexEquivPrincipalLattice_apply {k d : ℕ}
    (α : SimplexMultiIndex k d) (j : Fin k) :
    (simplexMultiIndexEquivPrincipalLattice k d α).val j = α.val (Fin.castSucc j) := by rfl

@[simp, grind =] theorem barycentricSlack_simplexMultiIndexEquivPrincipalLattice {k d : ℕ}
    (α : SimplexMultiIndex k d) :
    MvPolynomial.barycentricSlack (simplexMultiIndexEquivPrincipalLattice k d α) =
      α.val (Fin.last k) := by
  have hsum := α.sum_eq; rw [Fin.sum_univ_castSucc] at hsum
  rw [MvPolynomial.barycentricSlack_def]; simp only [simplexMultiIndexEquivPrincipalLattice_apply]
  omega

@[simp, grind =] theorem simplexMultiIndexEquivPrincipalLattice_symm_apply_castSucc {k d : ℕ}
    (β : MvPolynomial.PrincipalLattice k d) (j : Fin k) :
    ((simplexMultiIndexEquivPrincipalLattice k d).symm β).val (Fin.castSucc j) = β.val j := by
  simp [simplexMultiIndexEquivPrincipalLattice]

@[simp, grind =] theorem simplexMultiIndexEquivPrincipalLattice_symm_apply_last {k d : ℕ}
    (β : MvPolynomial.PrincipalLattice k d) :
    ((simplexMultiIndexEquivPrincipalLattice k d).symm β).val (Fin.last k) =
      MvPolynomial.barycentricSlack β := by simp [simplexMultiIndexEquivPrincipalLattice]

/-- **Stars-and-bars cardinality**: `Fintype.card (SimplexMultiIndex k d) = (d + k).choose k`. -/
@[simp] theorem card_simplexMultiIndex (k d : ℕ) :
    Fintype.card (SimplexMultiIndex k d) = (d + k).choose k := by
  rw [Fintype.card_congr (simplexMultiIndexEquivPrincipalLattice k d),
    MvPolynomial.card_principalLattice, add_comm k d, Nat.choose_symm_add]
end SimplexSpline

/-! ### 2. Affine Pullback on Polynomial Spaces and Barycentric Coordinates -/

namespace Module
section Pullback
variable {E E' : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup E'] [Module ℝ E'] [FiniteDimensional ℝ E']

/-- Affine pullback linear equivalence `polyFunSubmodule E' d ≃ₗ[ℝ] polyFunSubmodule E d`
induced by `Φ : E ≃ᵃ[ℝ] E'`, sending `p ↦ p ∘ Φ`. -/
noncomputable def polyFunPullbackEquiv (Φ : E ≃ᵃ[ℝ] E') (d : ℕ) :
    Module.polyFunSubmodule E' d ≃ₗ[ℝ] Module.polyFunSubmodule E d where
  toFun p := ⟨p.val ∘ Φ, by
    let e' := (Module.finBasis ℝ E').equivFun.toAffineEquiv
    obtain ⟨q, hq, hval⟩ := (Module.mem_polyFunSubmodule_iff_of_affineEquiv e').mp p.property
    exact (Module.mem_polyFunSubmodule_iff_of_affineEquiv (Φ.trans e')).mpr
      ⟨q, hq, fun x ↦ hval (Φ x)⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun q := ⟨q.val ∘ Φ.symm, by
    let e := (Module.finBasis ℝ E).equivFun.toAffineEquiv
    obtain ⟨r, hr, hval⟩ := (Module.mem_polyFunSubmodule_iff_of_affineEquiv e).mp q.property
    exact (Module.mem_polyFunSubmodule_iff_of_affineEquiv (Φ.symm.trans e)).mpr
      ⟨r, hr, fun y ↦ hval (Φ.symm y)⟩⟩
  left_inv p := by ext y; simp
  right_inv q := by ext x; simp

@[simp, grind =] theorem polyFunPullbackEquiv_apply (Φ : E ≃ᵃ[ℝ] E') (d : ℕ)
    (p : Module.polyFunSubmodule E' d) (x : E) :
    (Module.polyFunPullbackEquiv Φ d p).val x = p.val (Φ x) := by rfl
end Pullback
end Module

namespace Affine.Simplex
open SimplexSpline

section BarycentricAndBernstein
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {k : ℕ}

/-- Canonical `AffineBasis (Fin (k + 1)) ℝ E` of a full-dimensional `k`-simplex `S` in `E`. -/
noncomputable def toAffineBasis (S : Affine.Simplex ℝ E k) (hdim : Module.finrank ℝ E = k) :
    AffineBasis (Fin (k + 1)) ℝ E := ⟨S.points, S.independent, S.affineSpan_eq_top hdim⟩

theorem toAffineBasis_def (S : Affine.Simplex ℝ E k) (hdim : Module.finrank ℝ E = k) :
    S.toAffineBasis hdim = ⟨S.points, S.independent, S.affineSpan_eq_top hdim⟩ := by rfl

@[simp, grind =] theorem toAffineBasis_apply (S : Affine.Simplex ℝ E k)
    (hdim : Module.finrank ℝ E = k) (a : Fin (k + 1)) :
    S.toAffineBasis hdim a = S.points a := by rfl

/-- The `a`-th affine barycentric coordinate functional `λ_a : E →ᵃ[ℝ] ℝ` of `S`. -/
noncomputable def barycentricCoordAffine (S : Affine.Simplex ℝ E k)
    (hdim : Module.finrank ℝ E = k) (a : Fin (k + 1)) : E →ᵃ[ℝ] ℝ :=
  (S.toAffineBasis hdim).coord a

theorem barycentricCoordAffine_def (S : Affine.Simplex ℝ E k) (hdim : Module.finrank ℝ E = k)
    (a : Fin (k + 1)) : S.barycentricCoordAffine hdim a = (S.toAffineBasis hdim).coord a := by rfl

@[simp] theorem sum_barycentricCoordAffine_eq_one (S : Affine.Simplex ℝ E k)
    (hdim : Module.finrank ℝ E = k) (x : E) :
    ∑ a : Fin (k + 1), S.barycentricCoordAffine hdim a x = 1 :=
  (S.toAffineBasis hdim).sum_coord_apply_eq_one x

@[simp] theorem sum_barycentricCoordAffine_smul_points (S : Affine.Simplex ℝ E k)
    (hdim : Module.finrank ℝ E = k) (x : E) :
    ∑ a : Fin (k + 1), S.barycentricCoordAffine hdim a x • S.points a = x :=
  (S.toAffineBasis hdim).linear_combination_coord_eq_self x

theorem affineCombination_barycentricCoordAffine (S : Affine.Simplex ℝ E k)
    (hdim : Module.finrank ℝ E = k) (x : E) :
    Finset.univ.affineCombination ℝ S.points (fun a ↦ S.barycentricCoordAffine hdim a x) = x :=
  (S.toAffineBasis hdim).affineCombination_coord_eq_self x

@[simp, grind =] theorem barycentricCoordAffine_points (S : Affine.Simplex ℝ E k)
    (hdim : Module.finrank ℝ E = k) (a b : Fin (k + 1)) :
    S.barycentricCoordAffine hdim a (S.points b) = if a = b then 1 else 0 :=
  (S.toAffineBasis hdim).coord_apply a b

/-- Evaluating `barycentricCoordAffine` on `∑ b, w b • v_b` with `∑ b, w b = 1` recovers `w a`. -/
theorem barycentricCoordAffine_sum_smul (S : Affine.Simplex ℝ E k) (hdim : Module.finrank ℝ E = k)
    {w : Fin (k + 1) → ℝ} (hw : ∑ b : Fin (k + 1), w b = 1) (a : Fin (k + 1)) :
    S.barycentricCoordAffine hdim a (∑ b : Fin (k + 1), w b • S.points b) = w a := by
  rw [← Finset.univ.affineCombination_eq_linear_combination S.points w hw]
  exact (S.toAffineBasis hdim).coord_apply_combination_of_mem (Finset.mem_univ a) hw

/-- **Pointwise uniqueness of affine barycentric weights**. -/
theorem eq_barycentricCoordAffine_of_sum_smul_eq (S : Affine.Simplex ℝ E k)
    (hdim : Module.finrank ℝ E = k) {x : E} {w : Fin (k + 1) → ℝ}
    (hw : ∑ b : Fin (k + 1), w b = 1) (hx : ∑ b : Fin (k + 1), w b • S.points b = x)
    (a : Fin (k + 1)) : w a = S.barycentricCoordAffine hdim a x := by
  subst hx; exact (S.barycentricCoordAffine_sum_smul hdim hw a).symm

/-- Existence and uniqueness of affine barycentric weights of every `x : E`. -/
theorem existsUnique_barycentricCoordAffine_weights (S : Affine.Simplex ℝ E k)
    (hdim : Module.finrank ℝ E = k) (x : E) :
    ∃! w : Fin (k + 1) → ℝ, (∑ a, w a = 1) ∧ ∑ a, w a • S.points a = x :=
  ⟨fun a ↦ S.barycentricCoordAffine hdim a x,
    ⟨S.sum_barycentricCoordAffine_eq_one hdim x, S.sum_barycentricCoordAffine_smul_points hdim x⟩,
    fun _ ⟨hw, hx⟩ ↦ funext (S.eq_barycentricCoordAffine_of_sum_smul_eq hdim hw hx)⟩

/-- **Functional uniqueness of `barycentricCoordAffine`**. -/
theorem eq_barycentricCoordAffine_of_forall_sum_eq (S : Affine.Simplex ℝ E k)
    (hdim : Module.finrank ℝ E = k) {ℓ : Fin (k + 1) → (E →ᵃ[ℝ] ℝ)}
    (hsum : ∀ x : E, ∑ a : Fin (k + 1), ℓ a x = 1)
    (hpt : ∀ x : E, ∑ a : Fin (k + 1), ℓ a x • S.points a = x) (a : Fin (k + 1)) :
    ℓ a = S.barycentricCoordAffine hdim a := by
  ext x; exact S.eq_barycentricCoordAffine_of_sum_smul_eq hdim (hsum x) (hpt x) a

/-- First `k` barycentric coordinates agree with `(S.refAffineEquiv hdim).symm`. -/
theorem barycentricCoordAffine_castSucc_eq_refAffineEquiv_symm (S : Affine.Simplex ℝ E k)
    (hdim : Module.finrank ℝ E = k) (j : Fin k) (x : E) :
    S.barycentricCoordAffine hdim (Fin.castSucc j) x = (S.refAffineEquiv hdim).symm x j := by
  let y : Fin k → ℝ := (S.refAffineEquiv hdim).symm x
  let w : Fin (k + 1) → ℝ := Fin.snoc y (1 - ∑ i : Fin k, y i)
  have hw : ∑ a : Fin (k + 1), w a = 1 := by rw [Fin.sum_univ_castSucc]; simp [w]
  have hx : ∑ a : Fin (k + 1), w a • S.points a = x := by
    rw [Fin.sum_univ_castSucc]; simp only [w, Fin.snoc_castSucc, Fin.snoc_last]
    rw [add_comm, ← S.refAffineEquiv_apply_eq_barycentric hdim y]
    exact (S.refAffineEquiv hdim).apply_symm_apply x
  simpa [w, y] using (S.eq_barycentricCoordAffine_of_sum_smul_eq hdim hw hx (Fin.castSucc j)).symm

/-- Final barycentric coordinate `λ_k(x) = 1 - ∑ j, (S.refAffineEquiv hdim).symm x j`. -/
theorem barycentricCoordAffine_last_eq_refAffineEquiv_symm (S : Affine.Simplex ℝ E k)
    (hdim : Module.finrank ℝ E = k) (x : E) :
    S.barycentricCoordAffine hdim (Fin.last k) x =
      1 - ∑ j : Fin k, (S.refAffineEquiv hdim).symm x j := by
  have h := S.sum_barycentricCoordAffine_eq_one hdim x; rw [Fin.sum_univ_castSucc] at h
  simp_rw [S.barycentricCoordAffine_castSucc_eq_refAffineEquiv_symm hdim] at h; linarith

/-- Convex-hull characterization: `x ∈ convexHull ℝ (Set.range S.points)` iff all `λ_a(x) ≥ 0`. -/
theorem mem_convexHull_range_points_iff_barycentricCoordAffine_nonneg (S : Affine.Simplex ℝ E k)
    (hdim : Module.finrank ℝ E = k) {x : E} :
    x ∈ convexHull ℝ (Set.range S.points) ↔
      ∀ a : Fin (k + 1), 0 ≤ S.barycentricCoordAffine hdim a x := by
  rw [S.convexHull_eq_closedInterior]
  conv_lhs => rw [← S.affineCombination_barycentricCoordAffine hdim x]
  rw [S.affineCombination_mem_closedInterior_iff (S.sum_barycentricCoordAffine_eq_one hdim x)]
  refine ⟨fun h a ↦ (h a).1, fun h a ↦ ⟨h a, ?_⟩⟩
  rw [← S.sum_barycentricCoordAffine_eq_one hdim x]
  exact Finset.single_le_sum (fun b _ ↦ h b) (Finset.mem_univ a)

/-- Face membership characterization: for nonempty `J`, `x ∈ convexHull ℝ (S.points '' J)` iff all
barycentric coordinates are nonnegative and vanish outside `J`. -/
theorem mem_convexHull_image_points_iff (S : Affine.Simplex ℝ E k) (hdim : Module.finrank ℝ E = k)
    {J : Finset (Fin (k + 1))} (hJ : J.Nonempty) {x : E} :
    x ∈ convexHull ℝ (S.points '' (J : Set (Fin (k + 1)))) ↔
      (∀ a : Fin (k + 1), 0 ≤ S.barycentricCoordAffine hdim a x) ∧
        ∀ a : Fin (k + 1), a ∉ J → S.barycentricCoordAffine hdim a x = 0 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hJ)
  rw [← S.range_face_points hm, (S.face hm).convexHull_eq_closedInterior]
  conv_lhs => rw [← S.affineCombination_barycentricCoordAffine hdim x]
  rw [S.affineCombination_mem_closedInterior_face_iff_nonneg hm
    (S.sum_barycentricCoordAffine_eq_one hdim x)]
  refine ⟨fun ⟨hpos, hzero⟩ ↦ ⟨fun a ↦ ?_, hzero⟩, fun ⟨hpos, hzero⟩ ↦ ⟨fun a _ ↦ hpos a, hzero⟩⟩
  by_cases ha : a ∈ J
  · exact hpos a ha
  · simp [hzero a ha]

/-- The simplicial Bernstein polynomial `B^S_α : E → ℝ` of degree `d` on `S`. -/
noncomputable def bernsteinPoly (S : Affine.Simplex ℝ E k) (hdim : Module.finrank ℝ E = k)
    (d : ℕ) (α : SimplexMultiIndex k d) (x : E) : ℝ :=
  (Nat.multinomial Finset.univ α.val : ℝ) * ∏ a, S.barycentricCoordAffine hdim a x ^ α.val a

theorem bernsteinPoly_def (S : Affine.Simplex ℝ E k) (hdim : Module.finrank ℝ E = k)
    (d : ℕ) (α : SimplexMultiIndex k d) (x : E) :
    S.bernsteinPoly hdim d α x = (Nat.multinomial Finset.univ α.val : ℝ) *
      ∏ a : Fin (k + 1), S.barycentricCoordAffine hdim a x ^ α.val a := by rfl

/-- Explicit factorial-ratio formula `B^S_α(x) = (d! / ∏ a, (α_a)!) * ∏ a, λ_a(x)^{α_a}`. -/
theorem bernsteinPoly_eq_factorial_div (S : Affine.Simplex ℝ E k) (hdim : Module.finrank ℝ E = k)
    (d : ℕ) (α : SimplexMultiIndex k d) (x : E) :
    S.bernsteinPoly hdim d α x = ((d ! : ℝ) / ∏ a : Fin (k + 1), ((α.val a)! : ℝ)) *
      ∏ a : Fin (k + 1), S.barycentricCoordAffine hdim a x ^ α.val a := by
  rw [bernsteinPoly_def]; congr 1
  have hspec : (∏ a, ((α.val a)! : ℝ)) * (Nat.multinomial Finset.univ α.val : ℝ) = (d ! : ℝ) := by
    have hnat := Nat.multinomial_spec Finset.univ α.val; rw [α.sum_eq] at hnat; exact_mod_cast hnat
  have hne : (∏ a : Fin (k + 1), ((α.val a)! : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (α.val a))
  exact eq_div_of_mul_eq hne (by linarith)

@[simp, grind =] theorem bernsteinPoly_zero (S : Affine.Simplex ℝ E k)
    (hdim : Module.finrank ℝ E = k) (α : SimplexMultiIndex k 0) (x : E) :
    S.bernsteinPoly hdim 0 α x = 1 := by
  have hα : α.val = 0 := funext fun a ↦ Nat.eq_zero_of_le_zero (α.apply_le a)
  simp [bernsteinPoly_def, hα, Nat.multinomial]

/-- Every simplicial Bernstein polynomial `B^S_α` belongs to `Module.polyFunSubmodule E d`. -/
theorem bernsteinPoly_mem_polyFunSubmodule (S : Affine.Simplex ℝ E k)
    (hdim : Module.finrank ℝ E = k) (d : ℕ) (α : SimplexMultiIndex k d) :
    S.bernsteinPoly hdim d α ∈ Module.polyFunSubmodule E d := by
  rw [Module.mem_polyFunSubmodule_iff_of_affineEquiv (S.refAffineEquiv hdim).symm]
  let L : Fin (k + 1) → MvPolynomial (Fin k) ℝ :=
    Fin.snoc (fun j : Fin k ↦ MvPolynomial.X j) (1 - ∑ j : Fin k, MvPolynomial.X j)
  have hL_deg : ∀ a : Fin (k + 1), (L a).totalDegree ≤ 1 :=
    Fin.lastCases (by
      simp only [L, Fin.snoc_last, sub_eq_add_neg]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
      rw [← neg_one_smul ℝ (∑ j : Fin k, (MvPolynomial.X j : MvPolynomial (Fin k) ℝ))]
      exact (MvPolynomial.totalDegree_smul_le (-1 : ℝ) _).trans
        ((MvPolynomial.totalDegree_finsetSum _ _).trans (by simp [MvPolynomial.totalDegree_X])))
      fun j ↦ by simp [L, MvPolynomial.totalDegree_X]
  have hL_eval : ∀ (x : E) (a : Fin (k + 1)),
      MvPolynomial.eval ((S.refAffineEquiv hdim).symm x) (L a) =
        S.barycentricCoordAffine hdim a x := fun x ↦
    Fin.lastCases (by simp [L, S.barycentricCoordAffine_last_eq_refAffineEquiv_symm hdim x])
      fun j ↦ by simp [L, S.barycentricCoordAffine_castSucc_eq_refAffineEquiv_symm hdim j x]
  refine ⟨MvPolynomial.C (Nat.multinomial Finset.univ α.val : ℝ) *
      ∏ a : Fin (k + 1), L a ^ α.val a, ?_, fun x ↦ by simp [bernsteinPoly_def, hL_eval]⟩
  rw [MvPolynomial.mem_restrictTotalDegree]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_; rw [MvPolynomial.totalDegree_C, zero_add]
  exact (MvPolynomial.totalDegree_finsetProd _ _).trans <|
    (Finset.sum_le_sum fun a _ ↦ MvPolynomial.totalDegree_pow _ _).trans <|
      (Finset.sum_le_sum fun a _ ↦ Nat.mul_le_mul_left _ (hL_deg a)).trans_eq (by simp [α.sum_eq])

/-- Each affine barycentric coordinate belongs to `Module.polyFunSubmodule E 1`. -/
theorem barycentricCoordAffine_mem_polyFunSubmodule (S : Affine.Simplex ℝ E k)
    (hdim : Module.finrank ℝ E = k) (a : Fin (k + 1)) :
    (S.barycentricCoordAffine hdim a : E → ℝ) ∈ Module.polyFunSubmodule E 1 := by
  have heq : (S.barycentricCoordAffine hdim a : E → ℝ) =
      S.bernsteinPoly hdim 1 ⟨Pi.single a 1, by simp⟩ := by
    ext x; rw [bernsteinPoly_def, Nat.multinomial_single, Nat.cast_one, one_mul,
      Finset.prod_eq_single a (fun b _ hb ↦ by simp [hb]) (by simp)]; simp
  exact heq ▸ S.bernsteinPoly_mem_polyFunSubmodule hdim 1 _

/-- Simplicial Bernstein polynomials are nonnegative on `convexHull ℝ (Set.range S.points)`. -/
theorem bernsteinPoly_nonneg (S : Affine.Simplex ℝ E k) (hdim : Module.finrank ℝ E = k)
    (d : ℕ) (α : SimplexMultiIndex k d) {x : E}
    (hx : x ∈ convexHull ℝ (Set.range S.points)) : 0 ≤ S.bernsteinPoly hdim d α x := by
  have hlam := (S.mem_convexHull_range_points_iff_barycentricCoordAffine_nonneg hdim).mp hx
  exact mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun a _ ↦ pow_nonneg (hlam a) _)

/-- **Partition of unity**: `∑ α : SimplexMultiIndex k d, S.bernsteinPoly hdim d α x = 1`. -/
@[simp] theorem sum_bernsteinPoly_eq_one (S : Affine.Simplex ℝ E k)
    (hdim : Module.finrank ℝ E = k) (d : ℕ) (x : E) :
    ∑ α : SimplexMultiIndex k d, S.bernsteinPoly hdim d α x = 1 := by
  have hpow := Finset.sum_pow_eq_sum_piAntidiag Finset.univ
    (fun a ↦ S.barycentricCoordAffine hdim a x) d
  rw [S.sum_barycentricCoordAffine_eq_one hdim x, one_pow] at hpow
  exact (Finset.sum_bij (fun (α : SimplexMultiIndex k d) _ ↦ α.val)
    (fun α _ ↦ Finset.mem_piAntidiag.mpr ⟨α.sum_eq, fun _ _ ↦ Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun f hf ↦ ⟨⟨f, (Finset.mem_piAntidiag.mp hf).1⟩, Finset.mem_univ _, rfl⟩)
    fun _ _ ↦ by rw [bernsteinPoly_def]).trans hpow.symm

/-- On a face `convexHull ℝ (S.points '' J)`, `B^S_α` vanishes whenever `¬ α.IsSupportedOn J`. -/
theorem bernsteinPoly_eq_zero_of_mem_face_of_not_isSupportedOn (S : Affine.Simplex ℝ E k)
    (hdim : Module.finrank ℝ E = k) {d : ℕ} {α : SimplexMultiIndex k d}
    {J : Finset (Fin (k + 1))} (hJ : J.Nonempty) {x : E}
    (hx : x ∈ convexHull ℝ (S.points '' (J : Set (Fin (k + 1)))))
    (hα : ¬ α.IsSupportedOn J) : S.bernsteinPoly hdim d α x = 0 := by
  rw [SimplexMultiIndex.isSupportedOn_iff] at hα; push Not at hα
  obtain ⟨a, haJ, hane⟩ := hα
  have hzero := ((S.mem_convexHull_image_points_iff hdim hJ).mp hx).2 a haJ
  rw [bernsteinPoly_def, Finset.prod_eq_zero (Finset.mem_univ a) (by rw [hzero, zero_pow hane]),
    mul_zero]

/-! ### 3. Bernstein Basis, Bernstein--Bézier Coefficients, and Face Restriction -/

/-- The degree-`d` Bernstein polynomials span `Module.polyFunSubmodule E d`. -/
theorem span_bernsteinPoly_eq_polyFunSubmodule (S : Affine.Simplex ℝ E k)
    (hdim : Module.finrank ℝ E = k) (d : ℕ) :
    Submodule.span ℝ (Set.range (S.bernsteinPoly hdim d)) = Module.polyFunSubmodule E d := by
  refine le_antisymm (Submodule.span_le.mpr fun _ ⟨α, hα⟩ ↦
    hα ▸ S.bernsteinPoly_mem_polyFunSubmodule hdim d α) ?_
  let e := (S.refAffineEquiv hdim).symm
  rw [Module.polyFunSubmodule_eq_evalFunSubmodule e d, MvPolynomial.evalFunSubmodule_def,
    MvPolynomial.restrictTotalDegree_eq_span, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  have hdeg : ∑ j, s j ≤ d := by simpa [Finsupp.degree_eq_sum, Finsupp.sum_fintype] using hs
  let m : ℕ := ∑ j : Fin k, s j
  let sExt : Fin (k + 1) → ℕ := Fin.snoc (fun j : Fin k ↦ s j) 0
  have hsExt_sum : ∑ a : Fin (k + 1), sExt a = m := by rw [Fin.sum_univ_castSucc]; simp [sExt, m]
  let mkIdx : ∀ β : Fin (k + 1) → ℕ, ∑ a, β a = d - m → SimplexMultiIndex k d := fun β hβ ↦
    ⟨sExt + β, by simp only [Pi.add_apply, Finset.sum_add_distrib, hsExt_sum, hβ]; omega⟩
  have hfn : MvPolynomial.evalFunLM e (MvPolynomial.monomial s 1) =
      ∑ β ∈ (Finset.piAntidiag Finset.univ (d - m)).attach,
        ((Nat.multinomial Finset.univ β.val : ℝ) *
          (Nat.multinomial Finset.univ (mkIdx β.val
            (Finset.mem_piAntidiag.mp β.property).1).val : ℝ)⁻¹) •
          S.bernsteinPoly hdim d (mkIdx β.val (Finset.mem_piAntidiag.mp β.property).1) := by
    ext x; simp only [MvPolynomial.evalFunLM_apply, MvPolynomial.eval_monomial, one_mul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hmon : (s.prod fun j n ↦ e x j ^ n) =
        ∏ a : Fin (k + 1), S.barycentricCoordAffine hdim a x ^ sExt a := by
      rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_castSucc]
      simp only [sExt, Fin.snoc_castSucc, Fin.snoc_last, pow_zero, mul_one]
      exact Finset.prod_congr rfl fun j _ ↦ by
        rw [S.barycentricCoordAffine_castSucc_eq_refAffineEquiv_symm hdim j x]
    have hone := Finset.sum_pow_eq_sum_piAntidiag Finset.univ
      (fun a ↦ S.barycentricCoordAffine hdim a x) (d - m)
    rw [S.sum_barycentricCoordAffine_eq_one hdim x, one_pow] at hone
    rw [hmon, ← mul_one (∏ a : Fin (k + 1), S.barycentricCoordAffine hdim a x ^ sExt a),
      hone, Finset.mul_sum, ← Finset.sum_attach (Finset.piAntidiag Finset.univ (d - m))]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    set α := mkIdx β.val (Finset.mem_piAntidiag.mp β.property).1
    have hc_ne : (Nat.multinomial Finset.univ α.val : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.multinomial_pos Finset.univ α.val).ne'
    have hprod : (∏ a, S.barycentricCoordAffine hdim a x ^ sExt a) *
        (∏ a, S.barycentricCoordAffine hdim a x ^ β.val a) =
          ∏ a, S.barycentricCoordAffine hdim a x ^ α.val a := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun a _ ↦ (pow_add _ (sExt a) (β.val a)).symm
    rw [bernsteinPoly_def, ← hprod]; field_simp [hc_ne]
  rw [hfn]
  exact Submodule.sum_mem _ fun β _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- Submodule-level spanning of `Module.polyFunSubmodule E d` by the Bernstein polynomials. -/
theorem top_le_span_bernsteinPoly (S : Affine.Simplex ℝ E k) (hdim : Module.finrank ℝ E = k)
    (d : ℕ) : ⊤ ≤ Submodule.span ℝ (Set.range fun α : SimplexMultiIndex k d ↦
      (⟨S.bernsteinPoly hdim d α, S.bernsteinPoly_mem_polyFunSubmodule hdim d α⟩ :
        Module.polyFunSubmodule E d)) := by
  intro p _
  have hp : p.val ∈ Submodule.span ℝ (Set.range (S.bernsteinPoly hdim d)) := by
    rw [S.span_bernsteinPoly_eq_polyFunSubmodule hdim d]; exact p.property
  have hmap : Submodule.map (Module.polyFunSubmodule E d).subtype
      (Submodule.span ℝ (Set.range fun α : SimplexMultiIndex k d ↦
        (⟨S.bernsteinPoly hdim d α, S.bernsteinPoly_mem_polyFunSubmodule hdim d α⟩ :
          Module.polyFunSubmodule E d))) =
      Submodule.span ℝ (Set.range (S.bernsteinPoly hdim d)) := by
    rw [Submodule.map_span, ← Set.range_comp]; rfl
  rw [← hmap, Submodule.mem_map] at hp; obtain ⟨q, hq, hqp⟩ := hp; rwa [← Subtype.ext hqp]

/-- Linear independence of the Bernstein polynomials in `Module.polyFunSubmodule E d`. -/
theorem linearIndependent_bernsteinPoly_subtype (S : Affine.Simplex ℝ E k)
    (hdim : Module.finrank ℝ E = k) (d : ℕ) :
    LinearIndependent ℝ (fun α : SimplexMultiIndex k d ↦
      (⟨S.bernsteinPoly hdim d α, S.bernsteinPoly_mem_polyFunSubmodule hdim d α⟩ :
        Module.polyFunSubmodule E d)) := by
  refine linearIndependent_of_top_le_span_of_card_eq_finrank
    (S.top_le_span_bernsteinPoly hdim d) ?_
  rw [card_simplexMultiIndex, Module.finrank_polyFunSubmodule, hdim, add_comm d k,
    Nat.choose_symm_add]

/-- Linear independence of the degree-`d` Bernstein polynomials in `E → ℝ`. -/
theorem linearIndependent_bernsteinPoly (S : Affine.Simplex ℝ E k) (hdim : Module.finrank ℝ E = k)
    (d : ℕ) : LinearIndependent ℝ (S.bernsteinPoly hdim d) :=
  (S.linearIndependent_bernsteinPoly_subtype hdim d).map'
    (Module.polyFunSubmodule E d).subtype (Submodule.ker_subtype _)

/-- **Bernstein Basis Theorem**: the degree-`d` simplicial Bernstein polynomials form an `ℝ`-basis
of `Module.polyFunSubmodule E d`. -/
noncomputable def bernsteinBasis (S : Affine.Simplex ℝ E k) (hdim : Module.finrank ℝ E = k)
    (d : ℕ) : Module.Basis (SimplexMultiIndex k d) ℝ (Module.polyFunSubmodule E d) :=
  Module.Basis.mk (S.linearIndependent_bernsteinPoly_subtype hdim d)
    (S.top_le_span_bernsteinPoly hdim d)

theorem bernsteinBasis_def (S : Affine.Simplex ℝ E k) (hdim : Module.finrank ℝ E = k) (d : ℕ) :
    S.bernsteinBasis hdim d = Module.Basis.mk (S.linearIndependent_bernsteinPoly_subtype hdim d)
      (S.top_le_span_bernsteinPoly hdim d) := by rfl

theorem coe_bernsteinBasis (S : Affine.Simplex ℝ E k) (hdim : Module.finrank ℝ E = k)
    (d : ℕ) (α : SimplexMultiIndex k d) :
    ((S.bernsteinBasis hdim d α : Module.polyFunSubmodule E d) : E → ℝ) =
      S.bernsteinPoly hdim d α := by rw [bernsteinBasis_def, Module.Basis.coe_mk]

@[simp, grind =] theorem bernsteinBasis_apply (S : Affine.Simplex ℝ E k)
    (hdim : Module.finrank ℝ E = k) (d : ℕ) (α : SimplexMultiIndex k d) (x : E) :
    (S.bernsteinBasis hdim d α : Module.polyFunSubmodule E d).val x =
      S.bernsteinPoly hdim d α x := congrFun (S.coe_bernsteinBasis hdim d α) x

/-- The `α`-th Bernstein--Bézier coordinate functional `c_α : Module.polyFunSubmodule E d →ₗ[ℝ] ℝ`
associated with `S.bernsteinBasis hdim d`. -/
noncomputable def bernsteinCoeff (S : Affine.Simplex ℝ E k) (hdim : Module.finrank ℝ E = k)
    (d : ℕ) (α : SimplexMultiIndex k d) : Module.polyFunSubmodule E d →ₗ[ℝ] ℝ :=
  (S.bernsteinBasis hdim d).coord α

theorem bernsteinCoeff_def (S : Affine.Simplex ℝ E k) (hdim : Module.finrank ℝ E = k)
    (d : ℕ) (α : SimplexMultiIndex k d) :
    S.bernsteinCoeff hdim d α = (S.bernsteinBasis hdim d).coord α := by rfl

@[simp, grind =] theorem bernsteinCoeff_bernsteinBasis (S : Affine.Simplex ℝ E k)
    (hdim : Module.finrank ℝ E = k) (d : ℕ) (α β : SimplexMultiIndex k d) :
    S.bernsteinCoeff hdim d α (S.bernsteinBasis hdim d β) = if α = β then 1 else 0 := by
  rw [bernsteinCoeff_def, Module.Basis.coord_apply, Module.Basis.repr_self]
  simp [Finsupp.single_apply]

@[simp] theorem sum_bernsteinCoeff_smul_bernsteinBasis (S : Affine.Simplex ℝ E k)
    (hdim : Module.finrank ℝ E = k) (d : ℕ) (p : Module.polyFunSubmodule E d) :
    ∑ α, S.bernsteinCoeff hdim d α p • S.bernsteinBasis hdim d α = p :=
  (S.bernsteinBasis hdim d).sum_repr p

@[simp] theorem sum_bernsteinCoeff_mul_bernsteinPoly (S : Affine.Simplex ℝ E k)
    (hdim : Module.finrank ℝ E = k) (d : ℕ) (p : Module.polyFunSubmodule E d) (x : E) :
    ∑ α, S.bernsteinCoeff hdim d α p * S.bernsteinPoly hdim d α x = p.val x := by
  have h := congrArg (fun q : Module.polyFunSubmodule E d ↦ q.val x)
    (S.sum_bernsteinCoeff_smul_bernsteinBasis hdim d p)
  simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    S.bernsteinBasis_apply] at h; exact h

/-- **Bernstein--Bézier expansion**: `p(x) = ∑ α, c_α(p) * B^S_α(x)`. -/
theorem eq_sum_bernsteinCoeff_mul_bernsteinPoly (S : Affine.Simplex ℝ E k)
    (hdim : Module.finrank ℝ E = k) (d : ℕ) (p : Module.polyFunSubmodule E d) (x : E) :
    p.val x = ∑ α, S.bernsteinCoeff hdim d α p * S.bernsteinPoly hdim d α x :=
  (S.sum_bernsteinCoeff_mul_bernsteinPoly hdim d p x).symm

/-- **Uniqueness of Bernstein--Bézier coefficients**. -/
theorem eq_bernsteinCoeff_of_forall_eq_sum (S : Affine.Simplex ℝ E k)
    (hdim : Module.finrank ℝ E = k) {d : ℕ} {p : Module.polyFunSubmodule E d}
    {c : SimplexMultiIndex k d → ℝ}
    (hp : ∀ x : E, p.val x = ∑ α, c α * S.bernsteinPoly hdim d α x)
    (α : SimplexMultiIndex k d) : c α = S.bernsteinCoeff hdim d α p := by
  have hsub : p = ∑ β, c β • S.bernsteinBasis hdim d β := by
    ext x; simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, S.bernsteinBasis_apply, hp x]
  rw [hsub, map_sum]; simp [map_smul, smul_eq_mul]

/-- Two polynomials in `Module.polyFunSubmodule E d` are equal iff all Bernstein--Bézier
coefficients coincide. -/
theorem ext_bernsteinCoeff (S : Affine.Simplex ℝ E k) (hdim : Module.finrank ℝ E = k)
    {d : ℕ} {p q : Module.polyFunSubmodule E d}
    (h : ∀ α, S.bernsteinCoeff hdim d α p = S.bernsteinCoeff hdim d α q) : p = q := by
  rw [← S.sum_bernsteinCoeff_smul_bernsteinBasis hdim d p,
    ← S.sum_bernsteinCoeff_smul_bernsteinBasis hdim d q]; simp_rw [h]

private noncomputable def stdRefSimplex (m : ℕ) : Affine.Simplex ℝ (Fin m → ℝ) m :=
  let v : Fin m → (Fin m → ℝ) := fun j ↦ Pi.single j 1
  let pts : Fin (m + 1) → (Fin m → ℝ) := Fin.snoc v 0
  { points := pts
    independent := by
      rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (Fin.last m)]
      have heq : (fun i : {x : Fin (m + 1) // x ≠ Fin.last m} ↦
          pts i -ᵥ pts (Fin.last m)) ∘ finSuccAboveEquiv (Fin.last m) = v := by
        ext j i; simp [pts, vsub_eq_sub, finSuccAboveEquiv_apply]
      rw [← linearIndependent_equiv (finSuccAboveEquiv (Fin.last m)), heq]
      have hbv : (Pi.basisFun ℝ (Fin m) : Fin m → (Fin m → ℝ)) = v :=
        funext fun j ↦ Pi.basisFun_apply ℝ (Fin m) j
      exact hbv ▸ (Pi.basisFun ℝ (Fin m)).linearIndependent }

/-- **Zero-on-face characterization**: for nonempty `J`, `r` vanishes on
`convexHull ℝ (S.points '' J)` iff `S.bernsteinCoeff hdim d α r = 0` for all `J`-supported `α`. -/
theorem eqOn_zero_convexHull_image_points_iff_bernsteinCoeff_eq_zero (S : Affine.Simplex ℝ E k)
    (hdim : Module.finrank ℝ E = k) {d : ℕ} {J : Finset (Fin (k + 1))} (hJ : J.Nonempty)
    (r : Module.polyFunSubmodule E d) :
    Set.EqOn r.val 0 (convexHull ℝ (S.points '' (J : Set (Fin (k + 1))))) ↔
      ∀ α, α.IsSupportedOn J → S.bernsteinCoeff hdim d α r = 0 := by
  refine ⟨fun hvanish α hα ↦ ?_, fun hcoeff x hx ↦ ?_⟩
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hJ)
    let S₀ := stdRefSimplex m
    have hdim₀ : Module.finrank ℝ (Fin m → ℝ) = m := Module.finrank_fin_fun ℝ
    let eJ := SimplexMultiIndex.supportedEquiv (d := d) hm
    let q : Module.polyFunSubmodule (Fin m → ℝ) d :=
      ∑ β, S.bernsteinCoeff hdim d (eJ.symm β).val r • S₀.bernsteinBasis hdim₀ d β
    have hq_hull : ∀ u ∈ convexHull ℝ (Set.range S₀.points), q.val u = 0 := fun u hu ↦ by
      have hu_pos :=
        (S₀.mem_convexHull_range_points_iff_barycentricCoordAffine_nonneg hdim₀).mp hu
      let w : Fin (m + 1) → ℝ := fun i ↦ S₀.barycentricCoordAffine hdim₀ i u
      let wExt : Fin (k + 1) → ℝ := fun a ↦
        if ha : a ∈ J then w ((J.orderIsoOfFin hm).symm ⟨a, ha⟩) else 0
      have hwExt_sum : ∑ a : Fin (k + 1), wExt a = 1 := by
        rw [← Finset.sum_subset (Finset.subset_univ J) fun a _ ha ↦ by simp [wExt, ha],
          ← Finset.sum_attach J]
        exact (Fintype.sum_equiv (J.orderIsoOfFin hm).toEquiv.symm _ w
          fun _ ↦ by simp [wExt]).trans (S₀.sum_barycentricCoordAffine_eq_one hdim₀ u)
      let x : E := ∑ a : Fin (k + 1), wExt a • S.points a
      have hlamx : ∀ a, S.barycentricCoordAffine hdim a x = wExt a :=
        S.barycentricCoordAffine_sum_smul hdim hwExt_sum
      have hx_mem : x ∈ convexHull ℝ (S.points '' (J : Set (Fin (k + 1)))) := by
        rw [S.mem_convexHull_image_points_iff hdim hJ]
        refine ⟨fun a ↦ ?_, fun a ha ↦ by simp [hlamx a, wExt, ha]⟩
        by_cases ha : a ∈ J <;> simp [hlamx a, wExt, ha, w, hu_pos _]
      have hrx : r.val x = 0 := hvanish hx_mem
      rw [S.eq_sum_bernsteinCoeff_mul_bernsteinPoly hdim d r x] at hrx
      have hfilt : ∑ γ, S.bernsteinCoeff hdim d γ r * S.bernsteinPoly hdim d γ x =
          ∑ γ : {γ : SimplexMultiIndex k d // γ.IsSupportedOn J},
            S.bernsteinCoeff hdim d γ.val r * S.bernsteinPoly hdim d γ.val x := by
        refine (Finset.sum_subset (Finset.filter_subset (fun γ ↦ γ.IsSupportedOn J) Finset.univ)
          fun γ _ hγ ↦ ?_).symm.trans (Finset.sum_subtype _ (fun _ ↦ Finset.mem_filter_univ _) _)
        rw [S.bernsteinPoly_eq_zero_of_mem_face_of_not_isSupportedOn hdim hJ hx_mem
          (by simpa using hγ), mul_zero]
      have hpoly_eq : ∀ β,
          S.bernsteinPoly hdim d (eJ.symm β).val x = S₀.bernsteinPoly hdim₀ d β u := fun β ↦ by
        set γ := eJ.symm β
        have hmult : Nat.multinomial Finset.univ γ.val.val = Nat.multinomial Finset.univ β.val := by
          rw [← SimplexMultiIndex.multinomial_supportedEquiv hm γ, eJ.apply_symm_apply]
        have hprod : (∏ a, S.barycentricCoordAffine hdim a x ^ γ.val.val a) =
            ∏ i, S₀.barycentricCoordAffine hdim₀ i u ^ β.val i := by
          simp_rw [hlamx]
          rw [← Finset.prod_subset (Finset.subset_univ J) fun a _ ha ↦ by simp [γ.property a ha]]
          have hp := Finset.prod_map Finset.univ (J.orderEmbOfFin hm).toEmbedding
            fun a ↦ wExt a ^ γ.val.val a
          rw [RelEmbedding.coe_toEmbedding, Finset.map_orderEmbOfFin_univ] at hp; rw [hp]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hi : J.orderEmbOfFin hm i ∈ J := J.orderEmbOfFin_mem hm i
          have hsub : (⟨J.orderEmbOfFin hm i, hi⟩ : J) = J.orderIsoOfFin hm i :=
            Subtype.ext (Finset.coe_orderIsoOfFin_apply J hm i).symm
          have hwi : wExt (J.orderEmbOfFin hm i) = w i := by
            simp only [wExt, hi, dite_true, hsub, OrderIso.symm_apply_apply]
          have hgi : γ.val.val (J.orderEmbOfFin hm i) = β.val i := by
            change (eJ γ).val i = β.val i; rw [eJ.apply_symm_apply]
          rw [hwi, hgi]
        simp [bernsteinPoly_def, hmult, hprod]
      have hq_val : q.val u = ∑ β,
          S.bernsteinCoeff hdim d (eJ.symm β).val r * S₀.bernsteinPoly hdim₀ d β u := by
        simp [q, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hq_val]; simp_rw [← hpoly_eq]
      rw [Equiv.sum_comp eJ.symm fun γ ↦
        S.bernsteinCoeff hdim d γ.val r * S.bernsteinPoly hdim d γ.val x, ← hfilt, hrx]
    have hq_zero : q = 0 := Subtype.ext <|
      S₀.eq_zero_of_forall_apply_principalNode_eq_zero hdim₀ q.property fun ν ↦
        hq_hull _ (S₀.principalNode_mem_convexHull ν)
    have hc := congrArg (S₀.bernsteinCoeff hdim₀ d (eJ ⟨α, hα⟩)) hq_zero
    simp only [q, map_zero, map_sum, map_smul, smul_eq_mul,
      S₀.bernsteinCoeff_bernsteinBasis] at hc
    simpa [eJ.symm_apply_apply] using hc
  · rw [Pi.zero_apply, S.eq_sum_bernsteinCoeff_mul_bernsteinPoly hdim d r x]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    by_cases hα : α.IsSupportedOn J
    · rw [hcoeff α hα, zero_mul]
    · rw [S.bernsteinPoly_eq_zero_of_mem_face_of_not_isSupportedOn hdim hJ hx hα, mul_zero]

/-- **Face restriction of Bernstein--Bézier representations**: `p` and `q` agree on
`convexHull ℝ (S.points '' J)` iff their `J`-supported Bernstein--Bézier coefficients agree. -/
theorem eqOn_convexHull_image_points_iff_bernsteinCoeff_eq (S : Affine.Simplex ℝ E k)
    (hdim : Module.finrank ℝ E = k) {d : ℕ} {J : Finset (Fin (k + 1))} (hJ : J.Nonempty)
    (p q : Module.polyFunSubmodule E d) :
    Set.EqOn p.val q.val (convexHull ℝ (S.points '' (J : Set (Fin (k + 1))))) ↔
      ∀ α, α.IsSupportedOn J → S.bernsteinCoeff hdim d α p = S.bernsteinCoeff hdim d α q := by
  have heq : Set.EqOn p.val q.val (convexHull ℝ (S.points '' (J : Set (Fin (k + 1))))) ↔
      Set.EqOn (p - q).val 0 (convexHull ℝ (S.points '' (J : Set (Fin (k + 1))))) := by
    simp [Set.EqOn, sub_eq_zero]
  rw [heq, S.eqOn_zero_convexHull_image_points_iff_bernsteinCoeff_eq_zero hdim hJ (p - q)]
  simp [map_sub, sub_eq_zero]
end BarycentricAndBernstein

/-! ### 4. Permutation and Affine Covariance and Quadratic Planar Benchmarks -/

section Covariance
variable {E E' : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup E'] [Module ℝ E'] [FiniteDimensional ℝ E'] {k : ℕ}

@[simp] theorem toAffineBasis_reindex (S : Affine.Simplex ℝ E k) (hdim : Module.finrank ℝ E = k)
    (σ : Equiv.Perm (Fin (k + 1))) :
    (S.reindex σ).toAffineBasis hdim = (S.toAffineBasis hdim).reindex σ := AffineBasis.ext rfl

/-- Vertex-permutation covariance of `barycentricCoordAffine`. -/
@[simp, grind =] theorem barycentricCoordAffine_reindex (S : Affine.Simplex ℝ E k)
    (hdim : Module.finrank ℝ E = k) (σ : Equiv.Perm (Fin (k + 1))) (a : Fin (k + 1)) :
    (S.reindex σ).barycentricCoordAffine hdim a = S.barycentricCoordAffine hdim (σ.symm a) := by
  rw [barycentricCoordAffine_def, S.toAffineBasis_reindex hdim σ, AffineBasis.coord_reindex,
    barycentricCoordAffine_def]

/-- Vertex-permutation covariance of `bernsteinPoly`. -/
@[simp, grind =] theorem bernsteinPoly_reindex (S : Affine.Simplex ℝ E k)
    (hdim : Module.finrank ℝ E = k) (σ : Equiv.Perm (Fin (k + 1))) (d : ℕ)
    (α : SimplexMultiIndex k d) :
    (S.reindex σ).bernsteinPoly hdim d (α.reindex σ) = S.bernsteinPoly hdim d α := by
  ext x; simp only [bernsteinPoly_def, SimplexMultiIndex.multinomial_reindex,
    barycentricCoordAffine_reindex, SimplexMultiIndex.reindex_apply]
  congr 1; exact Equiv.prod_comp σ.symm fun a ↦ S.barycentricCoordAffine hdim a x ^ α.val a

@[simp, grind =] theorem bernsteinBasis_reindex (S : Affine.Simplex ℝ E k)
    (hdim : Module.finrank ℝ E = k) (σ : Equiv.Perm (Fin (k + 1))) (d : ℕ)
    (α : SimplexMultiIndex k d) :
    (S.reindex σ).bernsteinBasis hdim d (α.reindex σ) = S.bernsteinBasis hdim d α :=
  Subtype.ext (by rw [coe_bernsteinBasis, coe_bernsteinBasis, S.bernsteinPoly_reindex hdim σ d α])

/-- Vertex-permutation covariance of `bernsteinCoeff`. -/
@[simp, grind =] theorem bernsteinCoeff_reindex (S : Affine.Simplex ℝ E k)
    (hdim : Module.finrank ℝ E = k) (σ : Equiv.Perm (Fin (k + 1))) (d : ℕ)
    (α : SimplexMultiIndex k d) :
    (S.reindex σ).bernsteinCoeff hdim d (α.reindex σ) = S.bernsteinCoeff hdim d α := by
  ext p
  refine ((S.reindex σ).eq_bernsteinCoeff_of_forall_eq_sum hdim
    (c := fun γ ↦ S.bernsteinCoeff hdim d (γ.reindex σ.symm) p)
    (fun x ↦ ?_) (α.reindex σ)).symm.trans (by simp)
  rw [S.eq_sum_bernsteinCoeff_mul_bernsteinPoly hdim d p x]
  refine (Equiv.sum_comp (SimplexMultiIndex.reindexEquiv σ.symm)
    fun β ↦ S.bernsteinCoeff hdim d β p * S.bernsteinPoly hdim d β x).symm.trans ?_
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hpoly := S.bernsteinPoly_reindex hdim σ d (γ.reindex σ.symm)
  simp only [SimplexMultiIndex.reindex_reindex_symm] at hpoly; simp [hpoly]

/-- Affine covariance of `barycentricCoordAffine` under `Φ : E ≃ᵃ[ℝ] E'`. -/
@[simp, grind =] theorem barycentricCoordAffine_map_affineEquiv (S : Affine.Simplex ℝ E k)
    (hdim : Module.finrank ℝ E = k) (Φ : E ≃ᵃ[ℝ] E') (hdim' : Module.finrank ℝ E' = k)
    (a : Fin (k + 1)) (x : E) :
    (S.map Φ.toAffineMap Φ.injective).barycentricCoordAffine hdim' a (Φ x) =
      S.barycentricCoordAffine hdim a x := by
  have hx : Φ x = ∑ b : Fin (k + 1),
      S.barycentricCoordAffine hdim b x • (S.map Φ.toAffineMap Φ.injective).points b := by
    have hcomb := congrArg Φ.toAffineMap (S.affineCombination_barycentricCoordAffine hdim x)
    rw [Finset.univ.map_affineCombination S.points _ (S.sum_barycentricCoordAffine_eq_one hdim x)
      Φ.toAffineMap, Finset.univ.affineCombination_eq_linear_combination _ _
        (S.sum_barycentricCoordAffine_eq_one hdim x)] at hcomb; exact hcomb.symm
  exact ((S.map Φ.toAffineMap Φ.injective).eq_barycentricCoordAffine_of_sum_smul_eq hdim'
    (S.sum_barycentricCoordAffine_eq_one hdim x) hx.symm a).symm

@[simp] theorem barycentricCoordAffine_map_affineEquiv_comp (S : Affine.Simplex ℝ E k)
    (hdim : Module.finrank ℝ E = k) (Φ : E ≃ᵃ[ℝ] E') (hdim' : Module.finrank ℝ E' = k)
    (a : Fin (k + 1)) :
    ((S.map Φ.toAffineMap Φ.injective).barycentricCoordAffine hdim' a).comp Φ.toAffineMap =
      S.barycentricCoordAffine hdim a := by
  ext x; exact S.barycentricCoordAffine_map_affineEquiv hdim Φ hdim' a x

/-- Affine covariance of `bernsteinPoly` under `Φ : E ≃ᵃ[ℝ] E'`. -/
@[simp, grind =] theorem bernsteinPoly_map_affineEquiv (S : Affine.Simplex ℝ E k)
    (hdim : Module.finrank ℝ E = k) (Φ : E ≃ᵃ[ℝ] E') (hdim' : Module.finrank ℝ E' = k) (d : ℕ)
    (α : SimplexMultiIndex k d) (x : E) :
    (S.map Φ.toAffineMap Φ.injective).bernsteinPoly hdim' d α (Φ x) =
      S.bernsteinPoly hdim d α x := by
  simp [bernsteinPoly_def, S.barycentricCoordAffine_map_affineEquiv hdim Φ hdim']

/-- Affine covariance of `bernsteinCoeff` under pullback along `Φ : E ≃ᵃ[ℝ] E'`. -/
@[simp, grind =] theorem bernsteinCoeff_map_affineEquiv (S : Affine.Simplex ℝ E k)
    (hdim : Module.finrank ℝ E = k) (Φ : E ≃ᵃ[ℝ] E') (hdim' : Module.finrank ℝ E' = k) (d : ℕ)
    (α : SimplexMultiIndex k d) (p : Module.polyFunSubmodule E' d) :
    S.bernsteinCoeff hdim d α (Module.polyFunPullbackEquiv Φ d p) =
      (S.map Φ.toAffineMap Φ.injective).bernsteinCoeff hdim' d α p := by
  refine (S.eq_bernsteinCoeff_of_forall_eq_sum hdim
    (c := fun β ↦ (S.map Φ.toAffineMap Φ.injective).bernsteinCoeff hdim' d β p)
    (fun x ↦ ?_) α).symm
  rw [Module.polyFunPullbackEquiv_apply,
    (S.map Φ.toAffineMap Φ.injective).eq_sum_bernsteinCoeff_mul_bernsteinPoly hdim' d p (Φ x)]
  simp_rw [S.bernsteinPoly_map_affineEquiv hdim Φ hdim' d _ x]
end Covariance

section PlanarBenchmarks
/-- The standard right planar triangle in `EuclideanSpace ℝ (Fin 2)` with vertices
`v_0 = (1, 0)`, `v_1 = (0, 1)`, and `v_2 = (0, 0)`. -/
noncomputable def stdPlanarTriangle : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  let pts : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, 0]
  { points := pts
    independent := by
      rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (Fin.last 2)]
      have heq : (fun i : {x : Fin 3 // x ≠ Fin.last 2} ↦ pts i -ᵥ pts (Fin.last 2)) ∘
          finSuccAboveEquiv (Fin.last 2) = fun j : Fin 2 ↦ EuclideanSpace.single j (1 : ℝ) := by
        ext j i; fin_cases j <;> fin_cases i <;>
          simp [pts, vsub_eq_sub, finSuccAboveEquiv_apply, Fin.succAbove]
      rw [← linearIndependent_equiv (finSuccAboveEquiv (Fin.last 2)), heq]
      exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).linearIndependent }

@[simp, grind =] theorem stdPlanarTriangle_points_zero :
    stdPlanarTriangle.points 0 = EuclideanSpace.single 0 1 := by simp [stdPlanarTriangle]

@[simp, grind =] theorem stdPlanarTriangle_points_one :
    stdPlanarTriangle.points 1 = EuclideanSpace.single 1 1 := by simp [stdPlanarTriangle]

@[simp, grind =] theorem stdPlanarTriangle_points_two :
    stdPlanarTriangle.points 2 = 0 := by simp [stdPlanarTriangle]

/-- Explicit affine barycentric coordinates `λ_0(x) = x_0`, `λ_1(x) = x_1`, and
`λ_2(x) = 1 - x_0 - x_1` on `stdPlanarTriangle`. -/
theorem barycentricCoordAffine_stdPlanarTriangle (x : EuclideanSpace ℝ (Fin 2)) :
    stdPlanarTriangle.barycentricCoordAffine finrank_euclideanSpace_fin 0 x = x.ofLp 0 ∧
      stdPlanarTriangle.barycentricCoordAffine finrank_euclideanSpace_fin 1 x = x.ofLp 1 ∧
      stdPlanarTriangle.barycentricCoordAffine finrank_euclideanSpace_fin 2 x =
        1 - x.ofLp 0 - x.ofLp 1 := by
  let w : Fin 3 → ℝ := ![x.ofLp 0, x.ofLp 1, 1 - x.ofLp 0 - x.ofLp 1]
  have hw : ∑ a : Fin 3, w a = 1 := by rw [Fin.sum_univ_three]; simp [w]
  have hx : ∑ a : Fin 3, w a • stdPlanarTriangle.points a = x := by
    ext j; rw [Fin.sum_univ_three]; fin_cases j <;> simp [w]
  have h := stdPlanarTriangle.eq_barycentricCoordAffine_of_sum_smul_eq
    finrank_euclideanSpace_fin hw hx
  exact ⟨(h 0).symm, (h 1).symm, (h 2).symm⟩

/-- **Planar quadratic Bernstein benchmark**: on `stdPlanarTriangle`, `B_{(1, 1, 0)}(x) =
2 * x_0 * x_1` and `B_{(1, 1, 0)}(1/3, 1/3) = 2 / 9`. -/
theorem bernsteinPoly_stdPlanarTriangle_one_one_zero :
    (∀ x : EuclideanSpace ℝ (Fin 2),
      stdPlanarTriangle.bernsteinPoly finrank_euclideanSpace_fin 2 ⟨![1, 1, 0], by decide⟩ x =
        2 * x.ofLp 0 * x.ofLp 1) ∧
    stdPlanarTriangle.bernsteinPoly finrank_euclideanSpace_fin 2 ⟨![1, 1, 0], by decide⟩
      ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 3, 1 / 3]) = 2 / 9 := by
  have hval : ∀ x : EuclideanSpace ℝ (Fin 2),
      stdPlanarTriangle.bernsteinPoly finrank_euclideanSpace_fin 2 ⟨![1, 1, 0], by decide⟩ x =
        2 * x.ofLp 0 * x.ofLp 1 := fun x ↦ by
    obtain ⟨h0, h1, h2⟩ := barycentricCoordAffine_stdPlanarTriangle x
    rw [bernsteinPoly_def, Nat.multinomial_univ_three, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, h0, h1, h2, pow_one, pow_zero, mul_one]; norm_num; ring
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- **Planar quadratic Bernstein--Bézier expansion and edge-restriction benchmark**: at degree
`d = 2` on `stdPlanarTriangle`, `p(x) = x_0^2 + x_0 * x_1` and `q(x) = x_0^2` are distinct, agree
on the edge `convexHull ℝ (stdPlanarTriangle.points '' {0, 2})`, share all `{0, 2}`-supported
Bernstein--Bézier coefficients, and differ at `α = (1, 1, 0)` (`1/2` vs `0`). -/
theorem stdPlanarTriangle_edge_restriction_benchmark :
    let α : SimplexMultiIndex 2 2 := ⟨![1, 1, 0], by decide⟩
    ∃ p q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 2,
      (∀ x : EuclideanSpace ℝ (Fin 2), p.val x = x.ofLp 0 ^ 2 + x.ofLp 0 * x.ofLp 1) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), q.val x = x.ofLp 0 ^ 2) ∧ p ≠ q ∧
      Set.EqOn p.val q.val
        (convexHull ℝ (stdPlanarTriangle.points '' (({0, 2} : Finset (Fin 3)) : Set (Fin 3)))) ∧
      (∀ β, β.IsSupportedOn ({0, 2} : Finset (Fin 3)) →
        stdPlanarTriangle.bernsteinCoeff finrank_euclideanSpace_fin 2 β p =
          stdPlanarTriangle.bernsteinCoeff finrank_euclideanSpace_fin 2 β q) ∧
      stdPlanarTriangle.bernsteinCoeff finrank_euclideanSpace_fin 2 α p = 1 / 2 ∧
      stdPlanarTriangle.bernsteinCoeff finrank_euclideanSpace_fin 2 α q = 0 := by
  intro α
  let α200 : SimplexMultiIndex 2 2 := ⟨![2, 0, 0], by decide⟩
  let q := stdPlanarTriangle.bernsteinBasis finrank_euclideanSpace_fin 2 α200
  let p := q + (1 / 2 : ℝ) • stdPlanarTriangle.bernsteinBasis finrank_euclideanSpace_fin 2 α
  have hq_eval : ∀ x : EuclideanSpace ℝ (Fin 2), q.val x = x.ofLp 0 ^ 2 := fun x ↦ by
    obtain ⟨h0, h1, h2⟩ := barycentricCoordAffine_stdPlanarTriangle x
    rw [stdPlanarTriangle.bernsteinBasis_apply, bernsteinPoly_def, Nat.multinomial_univ_three,
      Fin.prod_univ_three]
    simp only [α200, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, h0, h1, h2, pow_zero, mul_one]; norm_num
  have hp_eval : ∀ x : EuclideanSpace ℝ (Fin 2), p.val x = x.ofLp 0 ^ 2 + x.ofLp 0 * x.ofLp 1 :=
    fun x ↦ by
      simp only [p, Submodule.coe_add, SetLike.val_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hq_eval x, stdPlanarTriangle.bernsteinBasis_apply]
      rw [bernsteinPoly_stdPlanarTriangle_one_one_zero.1 x]; ring
  have hα_ne : α ≠ α200 := by decide
  have hcp : stdPlanarTriangle.bernsteinCoeff finrank_euclideanSpace_fin 2 α p = 1 / 2 := by
    simp [p, q, map_add, map_smul, smul_eq_mul, hα_ne]
  have hcq : stdPlanarTriangle.bernsteinCoeff finrank_euclideanSpace_fin 2 α q = 0 := by
    simp [q, hα_ne]
  have hpq_ne : p ≠ q := fun heq ↦ by
    have hc := congrArg (stdPlanarTriangle.bernsteinCoeff finrank_euclideanSpace_fin 2 α) heq
    rw [hcp, hcq] at hc; norm_num at hc
  have hsupp_eq : ∀ β, β.IsSupportedOn ({0, 2} : Finset (Fin 3)) →
      stdPlanarTriangle.bernsteinCoeff finrank_euclideanSpace_fin 2 β p =
        stdPlanarTriangle.bernsteinCoeff finrank_euclideanSpace_fin 2 β q := fun β hβ ↦ by
    have hβ_ne : β ≠ α := fun h ↦ by
      subst h; exact (by decide : ¬ α.IsSupportedOn ({0, 2} : Finset (Fin 3))) hβ
    simp [p, map_add, map_smul, smul_eq_mul, hβ_ne]
  have heqOn := (stdPlanarTriangle.eqOn_convexHull_image_points_iff_bernsteinCoeff_eq
    finrank_euclideanSpace_fin ⟨0, by simp⟩ p q).mpr hsupp_eq
  exact ⟨p, q, hp_eval, hq_eval, hpq_ne, heqOn, hsupp_eq, hcp, hcq⟩
end PlanarBenchmarks
end Affine.Simplex
