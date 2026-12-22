module

public import PaperLib.Geometry.Toric.NewtonPolygon
public import PaperLib.Geometry.Toric.NormalFan
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import TauCeti.Algebra.MvPolynomial.Fin.Two
public import TauCeti.AlgebraicGeometry.Curves.Category
public import TauCeti.AlgebraicGeometry.Curves.PlaneCurve.Genus
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.Geometry.Toric.Algebraic.Fan.DenseTorus
public import TauCeti.Geometry.Toric.Algebraic.Fan.Over

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Order.PiLex
import Mathlib.RingTheory.Nullstellensatz
import PaperLib.AlgebraicGeometry.Toric.PolygonCurveBertini.Bridge
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.AntiEquivalence
import TauCeti.RingTheory.MvPolynomial.CommonZero

/-!
# Newton Polygons, Toric Hypersurface Bertini Smoothness, and Baker–Khovanskii Genus

For a 2D lattice polygon $P = \mathrm{conv}(i_2(S)) \subset \mathbb{R}^2$ with inward normal fan
$\Phi = \Sigma_P$, every $f_c = \sum_{m \in L} c(m) \chi^m \in \mathbb{C}[\mathbb{Z}^2]$ supported
in $L = P \cap \mathbb{Z}^2$ defines an ideal sheaf $\mathcal{I}_\Phi(f_c)$ cutting out
$\overline{V_T(f_c)} \subset X_\Phi$.

## Main definitions
- `planarEuclideanDual`, `toricLaurentPoly`, `mvPolyToLaurent`, `toricEulerDeriv`,
  `toricInitialForm`, `planarCharacterEquiv`, `laurentToDenseTorusSection`,
  `toricHypersurfaceIdealSheaf`: planar duality, Laurent polynomials, Euler derivations, initial
  face forms, and toric hypersurface ideal sheaves in `namespace PaperLib.AlgebraicGeometry`.

## Main results
- `khovanskii_toricPolygonCurve_nondegeneracy`: principal $A$-determinant face nondegeneracy
  proved under standard Lean axioms.
- `khovanskii_toricPolygonCurve_bertini`, `khovanskii_toricPolygonCurve_bertini_monicSlice`:
  Baker–Khovanskii–Bertini smoothness and genus theorem and monic-slice openness.
- `fermatPlaneCurve_simplex_bertini_baseCase`, `collinearSegment_not_irreducible_toricLaurentPoly`:
  unconditional Fermat simplex base case and collinear sharpness.

## References
- H. F. Baker, Trans. Cambridge Philos. Soc. **15** (1893), 403–450.
- D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*, GSM **124**, AMS, 2011, Prop. 10.5.8.
- W. Fulton, *Algebraic Curves*, Benjamin, 1969, Section 8.3.
- I. M. Gel'fand, M. M. Kapranov, A. V. Zelevinsky, *Discriminants, Resultants, and
  Multidimensional Determinants*, Birkhäuser, 1994, Chapter 10.
- A. G. Khovanskii, Funct. Anal. Appl. **11** (1977), 289–296 (DOI: `10.1007/bf01077143`).
* David A. Cox, *Notes on Three Formulas of Abel*, arXiv:2410.03745 (2024) (source licensed
  under CC BY 4.0).
-/

public section
noncomputable section
open AlgebraicGeometry CategoryTheory Multiplicative MvPolynomial
  TauCeti TauCeti.Toric TauCeti.AlgebraicGeometry

namespace PaperLib.AlgebraicGeometry

/-! ### 1. Planar Euclidean Duality, Laurent Supports, Euler Derivations & Toric Hypersurfaces -/
private def planarEuclideanDualLin : (Fin 2 → ℝ) ≃ₗ[ℝ] StrongDual ℝ (Fin 2 → ℝ) where
  toFun p := p 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
    p 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  map_add' p q := by ext v; simp [add_mul, add_add_add_comm]
  map_smul' r p := by ext v; simp [mul_assoc]
  invFun φ i := φ (Pi.single i 1)
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv φ := by
    ext v; have hv : v = v 0 • Pi.single 0 (1 : ℝ) + v 1 • Pi.single 1 (1 : ℝ) := by
      ext i; fin_cases i <;> simp
    conv_rhs => rw [hv]
    rw [map_add, map_smul, map_smul]; simp [smul_eq_mul, mul_comm]
/-- Continuous $\mathbb{R}$-linear duality $\mathbb{R}^2 \simeq_L (\mathbb{R}^2)^*$ sending
$(p_0, p_1)$ to $v \mapsto p_0 v_0 + p_1 v_1$. -/
def planarEuclideanDual : (Fin 2 → ℝ) ≃L[ℝ] StrongDual ℝ (Fin 2 → ℝ) :=
  planarEuclideanDualLin.toContinuousLinearEquiv
@[simp, grind =] theorem planarEuclideanDual_apply (p v : Fin 2 → ℝ) :
    planarEuclideanDual p v = p 0 * v 0 + p 1 * v 1 := (rfl)
@[simp, grind =] theorem planarEuclideanDual_symm_apply (φ : StrongDual ℝ (Fin 2 → ℝ)) (i : Fin 2) :
    planarEuclideanDual.symm φ i = φ (Pi.single i 1) := (rfl)
@[grind =] theorem planarEuclideanDual_intCastVec_compLeft (m n : Fin 2 → ℤ) :
    planarEuclideanDual (intCastVec m) (((Int.castAddHom ℝ).compLeft (Fin 2)) n) =
      (planarDot m n : ℝ) := by simp [planarDot_def]
private lemma coeff_finset_sum {ι G : Type*} (s : Finset ι)
    (f : ι → AddMonoidAlgebra ℂ G) (m : G) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, AddMonoidAlgebra.coeff_add,
      add_apply, ih]
/-- The bivariate Laurent polynomial $\sum_{m \in L} c(m) \chi^m \in \mathbb{C}[\mathbb{Z}^2]$. -/
def toricLaurentPoly (L : Finset (Fin 2 → ℤ)) (c : L → ℂ) : AddMonoidAlgebra ℂ (Fin 2 → ℤ) :=
  ∑ m : L, AddMonoidAlgebra.single m.val (c m)
theorem toricLaurentPoly_def (L : Finset (Fin 2 → ℤ)) (c : L → ℂ) :
    toricLaurentPoly L c = ∑ m : L, AddMonoidAlgebra.single m.val (c m) := (rfl)
@[simp, grind =] theorem toricLaurentPoly_coeff (L : Finset (Fin 2 → ℤ)) (c : L → ℂ)
    (m : Fin 2 → ℤ) : (toricLaurentPoly L c).coeff m = if hm : m ∈ L then c ⟨m, hm⟩ else 0 := by
  classical
  rw [toricLaurentPoly_def, coeff_finset_sum]; split_ifs with hm
  · rw [Finset.sum_eq_single (⟨m, hm⟩ : L)]
    · simp
    · intro x _ hne; simp [show x.val ≠ m from fun h ↦ hne (Subtype.ext h)]
    · intro hnot; exact absurd (Finset.mem_univ (⟨m, hm⟩ : L)) hnot
  · exact Finset.sum_eq_zero fun x _ ↦ by simp [show x.val ≠ m from fun h ↦ hm (h ▸ x.property)]
theorem toricLaurentPoly_apply_mem (L : Finset (Fin 2 → ℤ)) (c : L → ℂ) {m : Fin 2 → ℤ}
    (hm : m ∈ L) : (toricLaurentPoly L c).coeff m = c ⟨m, hm⟩ := by simp [hm]
theorem toricLaurentPoly_apply_not_mem (L : Finset (Fin 2 → ℤ)) (c : L → ℂ) {m : Fin 2 → ℤ}
    (hm : m ∉ L) : (toricLaurentPoly L c).coeff m = 0 := by simp [hm]
@[grind =] theorem mem_laurentSupport_toricLaurentPoly_iff (L : Finset (Fin 2 → ℤ))
    (c : L → ℂ) (m : Fin 2 → ℤ) :
    m ∈ laurentSupport (toricLaurentPoly L c) ↔ ∃ hm : m ∈ L, c ⟨m, hm⟩ ≠ 0 := by
  rw [mem_laurentSupport_iff, toricLaurentPoly_coeff]; by_cases hm : m ∈ L <;> simp [hm]
/-- Nonvanishing at extreme lattice points preserves the Newton polygon hull. -/
theorem newtonPolygonHull_toricLaurentPoly_eq_of_extremePoints {S L : Finset (Fin 2 → ℤ)}
    {c : L → ℂ} (hSL : S ⊆ L) (hLP : ∀ m ∈ L, intCastVec m ∈ newtonPolygonHull S)
    (hext : ∀ m : L, intCastVec m.val ∈ (newtonPolygonHull S).extremePoints ℝ → c m ≠ 0) :
    newtonPolygonHull (laurentSupport (toricLaurentPoly L c)) = newtonPolygonHull S := by
  apply Set.Subset.antisymm
  · rw [newtonPolygonHull_def]; refine convexHull_min ?_ (convex_newtonPolygonHull S)
    rintro _ ⟨m, hm, rfl⟩; exact hLP m ((mem_laurentSupport_toricLaurentPoly_iff L c m).1 hm).1
  · have hSfin : ((intCastVec (d := 2)) '' (S : Set (Fin 2 → ℤ))).Finite := S.finite_toSet.image _
    have hext_sub : (newtonPolygonHull S).extremePoints ℝ ⊆
        (intCastVec (d := 2)) '' (S : Set (Fin 2 → ℤ)) :=
      newtonPolygonHull_def S ▸ extremePoints_convexHull_subset
    have hP_eq : convexHull ℝ ((newtonPolygonHull S).extremePoints ℝ) = newtonPolygonHull S := by
      rw [← ((hSfin.subset hext_sub).isCompact_convexHull ℝ).isClosed.closure_eq]
      exact closure_convexHull_extremePoints (hSfin.isCompact_convexHull ℝ)
        (convex_newtonPolygonHull S)
    rw [← hP_eq, newtonPolygonHull_def]; refine convexHull_mono fun x hx ↦ ?_
    obtain ⟨m, hmS, rfl⟩ := hext_sub hx
    exact ⟨m, (mem_laurentSupport_toricLaurentPoly_iff L c m).2 ⟨hSL hmS, hext ⟨m, hSL hmS⟩ hx⟩,
      rfl⟩
/-- Canonical embedding $\mathbb{C}[X_0, X_1] \hookrightarrow \mathbb{C}[\mathbb{Z}^2]$. -/
def mvPolyToLaurent : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] AddMonoidAlgebra ℂ (Fin 2 → ℤ) :=
  aeval ![AddMonoidAlgebra.single ![1, 0] (1 : ℂ), AddMonoidAlgebra.single ![0, 1] (1 : ℂ)]
theorem mvPolyToLaurent_def : mvPolyToLaurent =
    aeval ![AddMonoidAlgebra.single ![1, 0] (1 : ℂ), AddMonoidAlgebra.single ![0, 1] (1 : ℂ)] :=
  (rfl)
@[simp] theorem mvPolyToLaurent_monomial (s : Fin 2 →₀ ℕ) (a : ℂ) :
    mvPolyToLaurent (monomial s a) = AddMonoidAlgebra.single ![(s 0 : ℤ), (s 1 : ℤ)] a := by
  rw [mvPolyToLaurent_def, aeval_monomial_fin_two, Algebra.algebraMap_eq_smul_one,
    AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_pow, one_pow, one_pow,
    AddMonoidAlgebra.single_mul_single, one_mul, smul_mul_assoc, one_mul]
  change a • AddMonoidAlgebra.single (s 0 • ![1, 0] + s 1 • ![0, 1]) (1 : ℂ) = _
  rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]; congr 1; ext i; fin_cases i <;> simp
@[simp] theorem mvPolyToLaurent_coeff_natCast (g : MvPolynomial (Fin 2) ℂ) (a b : ℕ) :
    (mvPolyToLaurent g).coeff ![(a : ℤ), (b : ℤ)] =
      g.coeff (Finsupp.single 0 a + Finsupp.single 1 b) := by
  induction g using MvPolynomial.induction_on' with
  | add p q hp hq => simp [map_add, AddMonoidAlgebra.coeff_add, hp, hq]
  | monomial s c =>
    rw [mvPolyToLaurent_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      coeff_monomial]; by_cases hs : Finsupp.single 0 a + Finsupp.single 1 b = s
    · subst hs; simp
    · simp only [hs, ↓reduceIte]; split_ifs with h
      · exfalso; apply hs; have h0 := congrFun h 0; have h1 := congrFun h 1
        ext i; fin_cases i <;> simp at h0 h1 ⊢ <;> omega
      · rfl
theorem mvPolyToLaurent_injective : Function.Injective mvPolyToLaurent := by
  intro p q hpq; ext s
  have hs : s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by ext i; fin_cases i <;> simp
  rw [hs, ← mvPolyToLaurent_coeff_natCast, hpq, mvPolyToLaurent_coeff_natCast]
theorem laurentSupport_mvPolyToLaurent (g : MvPolynomial (Fin 2) ℂ) :
    laurentSupport (mvPolyToLaurent g) = g.support.image (fun s ↦ ![(s 0 : ℤ), (s 1 : ℤ)]) := by
  classical
  ext m; rw [mem_laurentSupport_iff, Finset.mem_image]; refine ⟨fun hm ↦ ?_, ?_⟩
  · conv at hm => lhs; rw [g.as_sum, map_sum, coeff_finset_sum]
    obtain ⟨s, hs, hsne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    by_cases heq : (![(s 0 : ℤ), (s 1 : ℤ)] : Fin 2 → ℤ) = m
    · exact ⟨s, hs, heq⟩
    · simp [mvPolyToLaurent_monomial, heq] at hsne
  · rintro ⟨s, hs, rfl⟩
    rw [mvPolyToLaurent_coeff_natCast, ← (show s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1)
      by ext i; fin_cases i <;> simp)]
    exact mem_support_iff.1 hs
theorem mvPolyToLaurent_eq_toricLaurentPoly {L : Finset (Fin 2 → ℤ)} (g : MvPolynomial (Fin 2) ℂ)
    (hg : ∀ s ∈ g.support, (![(s 0 : ℤ), (s 1 : ℤ)] : Fin 2 → ℤ) ∈ L) :
    mvPolyToLaurent g = toricLaurentPoly L (fun m ↦ (mvPolyToLaurent g).coeff m.val) := by
  ext m; rw [toricLaurentPoly_coeff]; split_ifs with hm
  · rfl
  · by_contra hne
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1
      (laurentSupport_mvPolyToLaurent g ▸ (mem_laurentSupport_iff _ m).2 hne)
    exact hm (hg s hs)
/-- The $j$-th toric Euler derivation $D_j = x_j \partial_{x_j}$ on $\mathbb{C}[\mathbb{Z}^2]$. -/
def toricEulerDeriv (j : Fin 2) :
    AddMonoidAlgebra ℂ (Fin 2 → ℤ) →ₗ[ℂ] AddMonoidAlgebra ℂ (Fin 2 → ℤ) where
  toFun f := .ofCoeff <| .onFinset f.coeff.support (fun m ↦ (m j : ℂ) * f.coeff m)
    fun _ hm ↦ Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hm)
  map_add' f g := by ext m; simp [mul_add]
  map_smul' r f := by ext m; simp [mul_left_comm]
@[simp, grind =] theorem toricEulerDeriv_coeff (j : Fin 2) (f : AddMonoidAlgebra ℂ (Fin 2 → ℤ))
    (m : Fin 2 → ℤ) : (toricEulerDeriv j f).coeff m = (m j : ℂ) * f.coeff m := (rfl)
@[simp, grind =] theorem toricEulerDeriv_single (j : Fin 2) (m : Fin 2 → ℤ) (a : ℂ) :
    toricEulerDeriv j (AddMonoidAlgebra.single m a) =
      AddMonoidAlgebra.single m ((m j : ℂ) * a) := by
  ext m'; simp only [toricEulerDeriv_coeff, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h <;> simp [h]
theorem toricEulerDeriv_mvPolyToLaurent (j : Fin 2) (g : MvPolynomial (Fin 2) ℂ) :
    toricEulerDeriv j (mvPolyToLaurent g) = mvPolyToLaurent (X j * pderiv j g) := by
  induction g using MvPolynomial.induction_on' with
  | add p q hp hq => simp [map_add, mul_add, hp, hq]
  | monomial s a =>
    rw [mvPolyToLaurent_monomial, toricEulerDeriv_single, X_mul_pderiv_monomial, smul_monomial,
      mvPolyToLaurent_monomial]; fin_cases j <;> simp
/-- Initial face polynomial $\mathrm{in}_n(f_c) \in \mathbb{C}[\mathbb{Z}^2]$ in direction $n$. -/
def toricInitialForm (L : Finset (Fin 2 → ℤ)) (c : L → ℂ) (n : Fin 2 → ℤ) :
    AddMonoidAlgebra ℂ (Fin 2 → ℤ) :=
  ∑ m ∈ L.attach with ∀ m' ∈ L, planarDot m.val n ≤ planarDot m' n,
    AddMonoidAlgebra.single m.val (c m)
@[simp] theorem toricInitialForm_coeff (L : Finset (Fin 2 → ℤ)) (c : L → ℂ) (n m : Fin 2 → ℤ) :
    (toricInitialForm L c n).coeff m = if hm : m ∈ L then
      if ∀ m' ∈ L, planarDot m n ≤ planarDot m' n then c ⟨m, hm⟩ else 0 else 0 := by
  classical
  rw [toricInitialForm, coeff_finset_sum]; split_ifs with hm hmin
  · rw [Finset.sum_eq_single (⟨m, hm⟩ : L)]
    · simp
    · intro x _ hne; simp [show x.val ≠ m from fun h ↦ hne (Subtype.ext h)]
    · intro hnot; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_attach L ⟨m, hm⟩, hmin⟩) hnot
  · exact Finset.sum_eq_zero fun x hmem ↦ by
      simp [show x.val ≠ m from fun h ↦ hmin (h ▸ (Finset.mem_filter.1 hmem).2)]
  · exact Finset.sum_eq_zero fun x _ ↦ by simp [show x.val ≠ m from fun h ↦ hm (h ▸ x.property)]
@[simp] theorem toricInitialForm_zero (L : Finset (Fin 2 → ℤ)) (c : L → ℂ) :
    toricInitialForm L c 0 = toricLaurentPoly L c := by ext m; simp
private def evalTorusUnits (z₀ z₁ : ℂˣ) : AddMonoidAlgebra ℂ (Fin 2 → ℤ) →+* ℂ :=
  AddMonoidAlgebra.liftNCRingHom (RingHom.id ℂ)
    { toFun := fun m : Multiplicative (Fin 2 → ℤ) ↦ ((z₀ ^ m.toAdd 0 * z₁ ^ m.toAdd 1 : ℂˣ) : ℂ)
      map_one' := by simp
      map_mul' := fun _ _ ↦ by simp only [toAdd_mul, Pi.add_apply, zpow_add, Units.val_mul]; ring }
    fun _ _ ↦ Commute.all _ _
private lemma evalTorusUnits_single (z₀ z₁ : ℂˣ) (m : Fin 2 → ℤ) (a : ℂ) :
    evalTorusUnits z₀ z₁ (AddMonoidAlgebra.single m a) = a * (z₀ : ℂ) ^ m 0 * (z₁ : ℂ) ^ m 1 := by
  simp [evalTorusUnits, mul_assoc]
private lemma isUnit_addMonoidAlgebra_iff_exists_single (u : AddMonoidAlgebra ℂ (Fin 2 → ℤ)) :
    IsUnit u ↔ ∃ (m : Fin 2 → ℤ) (a : ℂ), a ≠ 0 ∧ u = AddMonoidAlgebra.single m a := by
  classical
  refine ⟨?_, fun ⟨m, a, ha, h⟩ ↦ h ▸ ⟨⟨AddMonoidAlgebra.single m a,
    AddMonoidAlgebra.single (-m) a⁻¹,
    by rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_inv_cancel₀ ha]; rfl,
    by rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, inv_mul_cancel₀ ha]; rfl⟩, rfl⟩⟩
  rintro ⟨⟨u, v, huv, _⟩, rfl⟩; let emb : (Fin 2 → ℤ) ↪ Lex (Fin 2 → ℤ) := ⟨toLex, toLex.injective⟩
  have extr (f : AddMonoidAlgebra ℂ (Fin 2 → ℤ)) (hf : f.coeff.support.Nonempty) :
      ∃ a b : Fin 2 → ℤ, a ∈ f.coeff.support ∧ b ∈ f.coeff.support ∧
        ∀ m ∈ f.coeff.support, toLex a ≤ toLex m ∧ toLex m ≤ toLex b :=
    ⟨ofLex ((f.coeff.support.map emb).min' hf.map), ofLex ((f.coeff.support.map emb).max' hf.map),
      by simpa [emb] using Finset.min'_mem (f.coeff.support.map emb) hf.map,
      by simpa [emb] using Finset.max'_mem (f.coeff.support.map emb) hf.map,
      fun m hm ↦ ⟨by simpa using (Finset.min'_le (f.coeff.support.map emb) (toLex m)
          (Finset.mem_map_of_mem emb hm)),
        by simpa using (Finset.le_max' (f.coeff.support.map emb) (toLex m)
          (Finset.mem_map_of_mem emb hm))⟩⟩
  obtain ⟨u_min, u_max, hu_min, hu_max, hle_u⟩ := extr u
    (Finsupp.support_nonempty_iff.2 fun h ↦ by simp [AddMonoidAlgebra.coeff_eq_zero.1 h] at huv)
  obtain ⟨v_min, v_max, hv_min, hv_max, hle_v⟩ := extr v
    (Finsupp.support_nonempty_iff.2 fun h ↦ by simp [AddMonoidAlgebra.coeff_eq_zero.1 h] at huv)
  have hzero {u₀ v₀ : Fin 2 → ℤ} (hu₀ : u₀ ∈ u.coeff.support) (hv₀ : v₀ ∈ v.coeff.support)
      (huniq : ∀ a ∈ u.coeff.support, ∀ b ∈ v.coeff.support, a + b = u₀ + v₀ →
        a = u₀ ∧ b = v₀) : u₀ + v₀ = 0 := by
    have hc : (u * v).coeff (u₀ + v₀) = u.coeff u₀ * v.coeff v₀ := by
      rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum_eq_single u₀]
      · rw [Finsupp.sum_eq_single v₀]
        · simp
        · intro b _ hne; simp [hne]
        · intro hnot; exact absurd hnot (Finsupp.mem_support_iff.1 hv₀)
      · intro a ha hne; rw [Finsupp.sum]; refine Finset.sum_eq_zero fun b hb ↦ ?_
        simp [show a + b ≠ u₀ + v₀ from fun hs ↦
          hne (huniq a (Finsupp.mem_support_iff.2 ha) b hb hs).1]
      · intro hnot; exact absurd hnot (Finsupp.mem_support_iff.1 hu₀)
    have hne : (u * v).coeff (u₀ + v₀) ≠ 0 :=
      hc ▸ mul_ne_zero (Finsupp.mem_support_iff.1 hu₀) (Finsupp.mem_support_iff.1 hv₀)
    rw [huv, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hne
    simpa using hne
  have hmin0 : u_min + v_min = 0 := hzero hu_min hv_min fun a ha b hb hs ↦ by
    have hlex : toLex a + toLex b = toLex u_min + toLex v_min := by
      simpa [toLex_add] using congrArg toLex hs
    exact ⟨toLex.injective (le_antisymm (le_of_add_le_add_right
        (hlex.le.trans (add_le_add le_rfl (hle_v b hb).1))) (hle_u a ha).1),
      toLex.injective (le_antisymm (le_of_add_le_add_left
        (hlex.le.trans (add_le_add (hle_u a ha).1 le_rfl))) (hle_v b hb).1)⟩
  have hmax0 : u_max + v_max = 0 := hzero hu_max hv_max fun a ha b hb hs ↦ by
    have hlex : toLex a + toLex b = toLex u_max + toLex v_max := by
      simpa [toLex_add] using congrArg toLex hs
    exact ⟨toLex.injective (le_antisymm (hle_u a ha).2
        (le_of_add_le_add_right ((add_le_add le_rfl (hle_v b hb).2).trans hlex.ge))),
      toLex.injective (le_antisymm (hle_v b hb).2
        (le_of_add_le_add_left ((add_le_add (hle_u a ha).2 le_rfl).trans hlex.ge)))⟩
  have hminmax : toLex u_max ≤ toLex u_min := le_of_add_le_add_right
    ((add_le_add le_rfl (hle_v v_max hv_max).1).trans
      (by rw [← toLex_add, ← toLex_add, hmax0, hmin0]))
  refine ⟨u_min, u.coeff u_min, Finsupp.mem_support_iff.1 hu_min, ?_⟩
  ext m; simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hm : m ∈ u.coeff.support
  · rw [toLex.injective (le_antisymm ((hle_u m hm).2.trans hminmax) (hle_u m hm).1)]; simp
  · simp [show m ≠ u_min from fun h ↦ hm (h.symm ▸ hu_min), Finsupp.notMem_support_iff.1 hm]
/-- Affine polynomial irreducibility and Jacobian smoothness from Laurent initial forms. -/
theorem irreducible_and_jacobian_eq_top_of_mvPolyToLaurent {L : Finset (Fin 2 → ℤ)} {c : L → ℂ}
    {g : MvPolynomial (Fin 2) ℂ} (hL_nn : ∀ m ∈ L, 0 ≤ m 0 ∧ 0 ≤ m 1) (h0L : (0 : Fin 2 → ℤ) ∈ L)
    (hg : mvPolyToLaurent g = toricLaurentPoly L c) (hg0 : g.coeff 0 ≠ 0)
    (hirr : Irreducible (toricLaurentPoly L c)) (hjac : ∀ n : Fin 2 → ℤ, Ideal.span
      {toricInitialForm L c n, toricEulerDeriv 0 (toricInitialForm L c n),
        toricEulerDeriv 1 (toricInitialForm L c n)} = ⊤) :
    Irreducible g ∧ Ideal.span {g, pderiv 0 g, pderiv 1 g} = ⊤ := by
  classical
  refine ⟨⟨fun hu ↦ hirr.not_isUnit (hg ▸ hu.map mvPolyToLaurent), fun p q hpq ↦ ?_⟩, ?_⟩
  · have hmul : toricLaurentPoly L c = mvPolyToLaurent p * mvPolyToLaurent q := by
      rw [← hg, hpq, map_mul]
    have h0_mul : g.coeff 0 = p.coeff 0 * q.coeff 0 := by
      change constantCoeff g = _; rw [hpq, map_mul]; rfl
    have unit_of_laurent {r : MvPolynomial (Fin 2) ℂ} (hr0 : r.coeff 0 ≠ 0)
        (hru : IsUnit (mvPolyToLaurent r)) : IsUnit r := by
      obtain ⟨m, a, ha, hrm⟩ := (isUnit_addMonoidAlgebra_iff_exists_single _).1 hru
      have hc0 : (mvPolyToLaurent r).coeff ![0, 0] = r.coeff 0 := by
        simpa using mvPolyToLaurent_coeff_natCast r 0 0
      simp only [hrm, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hc0
      split_ifs at hc0 with hm0
      · subst hm0; rw [mvPolyToLaurent_injective (hrm.trans (mvPolyToLaurent_monomial 0 a).symm)]
        exact (IsUnit.mk0 a ha).map C
      · exact absurd hc0.symm hr0
    exact (hirr.isUnit_or_isUnit hmul).imp
      (unit_of_laurent (left_ne_zero_of_mul (h0_mul ▸ hg0)))
      (unit_of_laurent (right_ne_zero_of_mul (h0_mul ▸ hg0)))
  · by_contra hne_top
    set I : Ideal (MvPolynomial (Fin 2) ℂ) := Ideal.span {g, pderiv 0 g, pderiv 1 g}
    have hzl_ne : (zeroLocus ℂ I).Nonempty := by
      rw [← Set.ne_empty_iff_nonempty]; intro hemp
      have h1rad : (1 : MvPolynomial (Fin 2) ℂ) ∈ I.radical := by
        rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), hemp]; exact fun _ hx ↦ False.elim hx
      obtain ⟨k, hk⟩ := h1rad; rw [one_pow] at hk; exact hne_top ((Ideal.eq_top_iff_one I).2 hk)
    obtain ⟨x, hxI⟩ := hzl_ne; have hx_vec : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
    have hxg : aeval x g = 0 := hxI g (Ideal.subset_span (Or.inl rfl))
    have hxd (j : Fin 2) : aeval x (pderiv j g) = 0 := by
      fin_cases j <;> [exact hxI _ (Ideal.subset_span (Or.inr (Or.inl rfl)));
        exact hxI _ (Ideal.subset_span (Or.inr (Or.inr rfl)))]
    let n : Fin 2 → ℤ := fun i ↦ if x i = 0 then 1 else 0
    let z₀ : ℂˣ := if h0 : x 0 = 0 then 1 else Units.mk0 (x 0) h0
    let z₁ : ℂˣ := if h1 : x 1 = 0 then 1 else Units.mk0 (x 1) h1
    have hmin_iff (m : Fin 2 → ℤ) (hm : m ∈ L) :
        (∀ m' ∈ L, planarDot m n ≤ planarDot m' n) ↔ (x 0 = 0 → m 0 = 0) ∧ (x 1 = 0 → m 1 = 0) := by
      have h0_nn (m' : Fin 2 → ℤ) (hm' : m' ∈ L) : 0 ≤ planarDot m' n := by
        obtain ⟨h0, h1⟩ := hL_nn m' hm'
        have : 0 ≤ n 0 := by dsimp [n]; split_ifs <;> omega
        have : 0 ≤ n 1 := by dsimp [n]; split_ifs <;> omega
        simp only [planarDot_def]; positivity
      refine ⟨fun hle ↦ ?_, fun ⟨h0, h1⟩ m' hm' ↦ ?_⟩
      · have hle0 := hle 0 h0L; obtain ⟨hm0, hm1⟩ := hL_nn m hm
        simp only [planarDot_def, Pi.zero_apply, zero_mul, add_zero, n] at hle0
        exact ⟨fun hx0 ↦ by simp only [hx0, ↓reduceIte] at hle0; split_ifs at hle0 <;> omega,
          fun hx1 ↦ by simp only [hx1, ↓reduceIte] at hle0; split_ifs at hle0 <;> omega⟩
      · have hd0 : planarDot m n = 0 := by
          simp only [planarDot_def, n]
          by_cases hx0 : x 0 = 0 <;> by_cases hx1 : x 1 = 0 <;> simp [hx0, hx1, h0, h1]
        exact hd0.le.trans (h0_nn m' hm')
    have hinit_sum : toricInitialForm L c n =
        ∑ s ∈ g.support with (x 0 = 0 → s 0 = 0) ∧ (x 1 = 0 → s 1 = 0),
          AddMonoidAlgebra.single ![(s 0 : ℤ), (s 1 : ℤ)] (g.coeff s) := by
      ext m; rw [toricInitialForm_coeff]
      have hlhs : (if hm : m ∈ L then
          if ∀ m' ∈ L, planarDot m n ≤ planarDot m' n then c ⟨m, hm⟩ else 0 else 0) =
          if (x 0 = 0 → m 0 = 0) ∧ (x 1 = 0 → m 1 = 0) then (mvPolyToLaurent g).coeff m
          else 0 := by by_cases hm : m ∈ L <;> simp [hg, toricLaurentPoly_coeff, hm, hmin_iff]
      rw [hlhs]; conv_lhs => rw [g.as_sum, map_sum]
      rw [coeff_finset_sum, coeff_finset_sum, Finset.sum_filter]; split_ifs with hcond
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [mvPolyToLaurent_monomial]; split_ifs with hscond
        · rfl
        · simp [show (![(s 0 : ℤ), (s 1 : ℤ)] : Fin 2 → ℤ) ≠ m from fun h ↦ hscond
            ⟨fun hx0 ↦ Int.ofNat.inj (by simpa [← h] using hcond.1 hx0),
              fun hx1 ↦ Int.ofNat.inj (by simpa [← h] using hcond.2 hx1)⟩]
      · symm; refine Finset.sum_eq_zero fun s _ ↦ ?_
        split_ifs with hscond
        · simp [show (![(s 0 : ℤ), (s 1 : ℤ)] : Fin 2 → ℤ) ≠ m from fun h ↦ hcond
            ⟨fun hx0 ↦ by rw [← h]; simp [hscond.1 hx0],
              fun hx1 ↦ by rw [← h]; simp [hscond.2 hx1]⟩]
        · rfl
    have hmon_ev (s : Fin 2 →₀ ℕ) :
        (if (x 0 = 0 → s 0 = 0) ∧ (x 1 = 0 → s 1 = 0) then
          (z₀ : ℂ) ^ (s 0 : ℤ) * (z₁ : ℂ) ^ (s 1 : ℤ) else 0) = x 0 ^ s 0 * x 1 ^ s 1 := by
      by_cases hx0 : x 0 = 0 <;> by_cases hx1 : x 1 = 0 <;>
        by_cases hs0 : s 0 = 0 <;> by_cases hs1 : s 1 = 0 <;>
        simp [z₀, z₁, hx0, hx1, hs0, hs1, zero_pow]
    have hev0 : evalTorusUnits z₀ z₁ (toricInitialForm L c n) = 0 := by
      rw [hinit_sum, map_sum, Finset.sum_filter]; refine (?_ : _ = aeval x g).trans hxg
      conv_rhs => rw [hx_vec, g.as_sum, map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [evalTorusUnits_single, aeval_monomial_fin_two, ← hmon_ev]; split_ifs <;> simp [mul_assoc]
    have hevd (j : Fin 2) :
        evalTorusUnits z₀ z₁ (toricEulerDeriv j (toricInitialForm L c n)) = 0 := by
      rw [hinit_sum, map_sum, map_sum, Finset.sum_filter]
      have hsum : (∑ s ∈ g.support, if (x 0 = 0 → s 0 = 0) ∧ (x 1 = 0 → s 1 = 0) then
            evalTorusUnits z₀ z₁
              (toricEulerDeriv j (AddMonoidAlgebra.single ![(s 0 : ℤ), (s 1 : ℤ)] (g.coeff s)))
          else 0) = aeval x (X j * pderiv j g) := by
        conv_rhs => rw [hx_vec, g.as_sum, map_sum, Finset.mul_sum, map_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [toricEulerDeriv_single, evalTorusUnits_single, X_mul_pderiv_monomial, smul_monomial,
          aeval_monomial_fin_two, ← hmon_ev]; fin_cases j <;> (split_ifs <;> simp [mul_assoc])
      rw [hsum, map_mul, hxd j, mul_zero]
    have hker : Ideal.span {toricInitialForm L c n, toricEulerDeriv 0 (toricInitialForm L c n),
        toricEulerDeriv 1 (toricInitialForm L c n)} ≤ RingHom.ker (evalTorusUnits z₀ z₁) := by
      rw [Ideal.span_le]; rintro y (rfl | rfl | rfl); exacts [hev0, hevd 0, hevd 1]
    exact one_ne_zero ((map_one (evalTorusUnits z₀ z₁)).symm.trans (hker (by rw [hjac n]; trivial)))
/-! ### 1.5. Dense-Torus Coordinate Sections & Toric Hypersurface Ideal Sheaves -/
/-- Additive equivalence $\mathbb{Z}^2 \simeq_+ \mathrm{Hom}_{\mathbb{Z}}(\mathbb{Z}^2, \mathbb{Z})$
induced by `planarDot`. -/
def planarCharacterEquiv : (Fin 2 → ℤ) ≃+ ((Fin 2 → ℤ) →+ ℤ) where
  toFun m := AddMonoidHom.mk' (planarDot m) (planarDot_add_right m)
  invFun φ := ![φ ![1, 0], φ ![0, 1]]
  left_inv m := by ext i; fin_cases i <;> simp [planarDot_def]
  right_inv φ := AddMonoidHom.ext fun n ↦ by
    change planarDot ![φ ![1, 0], φ ![0, 1]] n = φ n
    have hn : n = n 0 • ![1, 0] + n 1 • ![0, 1] := by ext i; fin_cases i <;> simp
    conv_rhs => rw [hn]
    rw [map_add, map_zsmul, map_zsmul]; simp [planarDot_def, mul_comm]
  map_add' m₁ m₂ := AddMonoidHom.ext fun n ↦ by simp [planarDot_add_left]
@[simp, grind =] theorem planarCharacterEquiv_apply (m n : Fin 2 → ℤ) :
    planarCharacterEquiv m n = planarDot m n := (rfl)
@[simp, grind =] theorem planarCharacterEquiv_symm_apply (φ : (Fin 2 → ℤ) →+ ℤ) :
    planarCharacterEquiv.symm φ = ![φ ![1, 0], φ ![0, 1]] := (rfl)
/-- Canonical ring isomorphism identifying $\mathbb{C}[\mathbb{Z}^2]$ with $\Gamma(T_\Phi, \top)$.
-/
def laurentToDenseTorusSection (Φ : Fan ((Int.castAddHom ℝ).compLeft (Fin 2))) :
    AddMonoidAlgebra ℂ (Fin 2 → ℤ) ≃+* Γ(Φ.denseTorus, ⊤) :=
  ((AddMonoidAlgebra.domCongr ℂ ℂ planarCharacterEquiv).trans
    ((AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ ((Fin 2 → ℤ) →+ ℤ)).trans
      (denseTorusCoordinateRingEquiv Φ.lattice).symm)).toRingEquiv.trans
    (Scheme.ΓSpecIso (.of (affineCoordinateRing Φ.lattice ⊥))).commRingCatIsoToRingEquiv.symm
theorem laurentToDenseTorusSection_def (Φ : Fan ((Int.castAddHom ℝ).compLeft (Fin 2))) :
    laurentToDenseTorusSection Φ =
      (((AddMonoidAlgebra.domCongr ℂ ℂ planarCharacterEquiv).trans
        ((AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ ((Fin 2 → ℤ) →+ ℤ)).trans
          (denseTorusCoordinateRingEquiv Φ.lattice).symm)).toRingEquiv.trans
        (Scheme.ΓSpecIso
          (.of (affineCoordinateRing Φ.lattice ⊥))).commRingCatIsoToRingEquiv.symm) := (rfl)
/-- Pushed-forward ideal sheaf $(j_\Phi)_*(s_\Phi(f))$ cutting out $\overline{V_T(f)} \subseteq
X_\Phi$. -/
def toricHypersurfaceIdealSheaf (Φ : Fan ((Int.castAddHom ℝ).compLeft (Fin 2)))
    (hne : Nonempty Φ.cones) (f : AddMonoidAlgebra ℂ (Fin 2 → ℤ)) :
    Φ.algebraicRealization.IdealSheafData :=
  (Scheme.IdealSheafData.ofIdealTop (Ideal.span {laurentToDenseTorusSection Φ f})).map
    (Φ.denseTorusι hne)
theorem toricHypersurfaceIdealSheaf_def (Φ : Fan ((Int.castAddHom ℝ).compLeft (Fin 2)))
    (hne : Nonempty Φ.cones) (f : AddMonoidAlgebra ℂ (Fin 2 → ℤ)) :
    toricHypersurfaceIdealSheaf Φ hne f =
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span {laurentToDenseTorusSection Φ f})).map
        (Φ.denseTorusι hne) := (rfl)
@[simp] theorem toricHypersurfaceIdealSheaf_laurentMonomialShift
    (Φ : Fan ((Int.castAddHom ℝ).compLeft (Fin 2))) (hne : Nonempty Φ.cones) (t : Fin 2 → ℤ)
    (f : AddMonoidAlgebra ℂ (Fin 2 → ℤ)) :
    toricHypersurfaceIdealSheaf Φ hne (laurentMonomialShift t f) =
      toricHypersurfaceIdealSheaf Φ hne f := by
  rw [toricHypersurfaceIdealSheaf_def, toricHypersurfaceIdealSheaf_def, laurentMonomialShift_def,
    map_mul]
  obtain ⟨u, hu_eq⟩ : IsUnit (laurentToDenseTorusSection Φ (AddMonoidAlgebra.single t (1 : ℂ))) :=
    ((isUnit_addMonoidAlgebra_iff_exists_single _).2 ⟨t, 1, one_ne_zero, rfl⟩).map
      (laurentToDenseTorusSection Φ)
  have hspan : Ideal.span {(u : Γ(Φ.denseTorus, ⊤)) * laurentToDenseTorusSection Φ f} =
      Ideal.span {laurentToDenseTorusSection Φ f} := by
    apply le_antisymm <;> rw [Ideal.span_singleton_le_iff_mem]
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    · simpa [← mul_assoc] using Ideal.mul_mem_left _ (↑u⁻¹ : Γ(Φ.denseTorus, ⊤))
        (Ideal.subset_span (rfl : (u : Γ(Φ.denseTorus, ⊤)) * laurentToDenseTorusSection Φ f ∈ _))
  rw [← hu_eq, hspan]
/-- Every bounded finite facet polyhedron with a strict interior point has a nonempty normal fan. -/
theorem nonempty_normalFan_cones {ι N V : Type*} [AddCommGroup N] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [Finite ι] {i : N →+ V} {u : ι → N} {b : ι → ℝ} (hi : IsIntegralLattice i)
    (hbdd : Bornology.IsBounded (facetPolyhedron i u b))
    (h_int : ∃ x₀ ∈ facetPolyhedron i u b, activeSet (facetPairing i u) b x₀ = ∅) :
    Nonempty (normalFan hi hbdd h_int).cones :=
  let ⟨x₀, hx₀, _⟩ := h_int
  ⟨⟨activeNormalCone i u b x₀, (mem_normalFan_cones hi hbdd h_int).2 ⟨x₀, hx₀, rfl⟩⟩⟩
/-! ### 2. Principal $A$-Determinant Face Nondegeneracy (Standard Lean Axioms) -/
private lemma evalTorusUnits_toricLaurentPoly (z₀ z₁ : ℂˣ) (F : Finset (Fin 2 → ℤ)) (c : F → ℂ) :
    evalTorusUnits z₀ z₁ (toricLaurentPoly F c) =
      ∑ m : F, c m * (z₀ : ℂ) ^ m.val 0 * (z₁ : ℂ) ^ m.val 1 := by
  rw [toricLaurentPoly_def, map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ evalTorusUnits_single z₀ z₁ m.val (c m)
private lemma evalTorusUnits_toricEulerDeriv_toricLaurentPoly (z₀ z₁ : ℂˣ)
    (F : Finset (Fin 2 → ℤ)) (c : F → ℂ) (j : Fin 2) :
    evalTorusUnits z₀ z₁ (toricEulerDeriv j (toricLaurentPoly F c)) =
      ∑ m : F, (m.val j : ℂ) * c m * (z₀ : ℂ) ^ m.val 0 * (z₁ : ℂ) ^ m.val 1 := by
  rw [toricLaurentPoly_def, map_sum, map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [toricEulerDeriv_single, evalTorusUnits_single]
private lemma isHomogeneous_rename {σ τ : Type*} (f : σ → τ) {p : MvPolynomial σ ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) : (rename f p).IsHomogeneous d := by
  rw [p.as_sum, map_sum]; refine IsHomogeneous.sum _ _ d fun s hs ↦ ?_
  rw [rename_monomial]; refine isHomogeneous_monomial (R := ℂ) (p.coeff s) ?_
  change (Finsupp.mapDomain f s).sum (fun _ c ↦ c) = d
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  simpa [Finsupp.weight_apply] using hp (mem_support_iff.1 hs)
private lemma ideal_span_three_eq_top_of_no_torus_zero
    (f₀ f₁ f₂ : AddMonoidAlgebra ℂ (Fin 2 → ℤ))
    (hno : ∀ z₀ z₁ : ℂˣ, ¬ (evalTorusUnits z₀ z₁ f₀ = 0 ∧
      evalTorusUnits z₀ z₁ f₁ = 0 ∧ evalTorusUnits z₀ z₁ f₂ = 0)) :
    Ideal.span ({f₀, f₁, f₂} : Set (AddMonoidAlgebra ℂ (Fin 2 → ℤ))) = ⊤ := by
  by_contra hne_top
  let gen : Fin 4 → AddMonoidAlgebra ℂ (Fin 2 → ℤ)
    | 0 => AddMonoidAlgebra.single ![1, 0] 1 | 1 => AddMonoidAlgebra.single ![0, 1] 1
    | 2 => AddMonoidAlgebra.single ![-1, 0] 1 | 3 => AddMonoidAlgebra.single ![0, -1] 1
  let π : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] AddMonoidAlgebra ℂ (Fin 2 → ℤ) := aeval gen
  have hπ_single (m : Fin 2 → ℤ) (a : ℂ) :
      ∃ g : MvPolynomial (Fin 4) ℂ, π g = AddMonoidAlgebra.single m a := by
    refine ⟨MvPolynomial.C a * X 0 ^ (m 0).toNat * X 2 ^ (-m 0).toNat *
      X 1 ^ (m 1).toNat * X 3 ^ (-m 1).toNat, ?_⟩
    have h1 : π (MvPolynomial.C a) = AddMonoidAlgebra.single 0 a := by
      simp [π, Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def,
        AddMonoidAlgebra.smul_single]
    simp only [map_mul, map_pow, h1, π, aeval_X, gen, AddMonoidAlgebra.single_pow, one_pow,
      AddMonoidAlgebra.single_mul_single, mul_one]
    have hvec : (0 : Fin 2 → ℤ) + (m 0).toNat • (![1, 0] : Fin 2 → ℤ) +
        (-m 0).toNat • (![-1, 0] : Fin 2 → ℤ) + (m 1).toNat • (![0, 1] : Fin 2 → ℤ) +
        (-m 1).toNat • (![0, -1] : Fin 2 → ℤ) = m := by
      ext i; simp only [Pi.add_apply, Pi.zero_apply, nsmul_eq_mul]
      fin_cases i <;> simp <;> omega
    rw [hvec]
  have hπ_surj : Function.Surjective π := fun f ↦ by
    classical
    have hf : f = ∑ m ∈ f.coeff.support, AddMonoidAlgebra.single m (f.coeff m) := by
      ext m; rw [coeff_finset_sum]
      by_cases hm : m ∈ f.coeff.support
      · rw [Finset.sum_eq_single m (fun _ _ hne ↦ by simp [hne]) (fun h ↦ absurd hm h)]; simp
      · exact (Finsupp.notMem_support_iff.1 hm).trans
          (Finset.sum_eq_zero fun x hx ↦ by simp [show x ≠ m from fun h ↦ hm (h ▸ hx)]).symm
    choose g hg using fun m : Fin 2 → ℤ ↦ hπ_single m (f.coeff m)
    exact ⟨∑ m ∈ f.coeff.support, g m, by rw [map_sum]; simpa [hg] using hf.symm⟩
  set I : Ideal (AddMonoidAlgebra ℂ (Fin 2 → ℤ)) := Ideal.span ({f₀, f₁, f₂} : Set _)
  set J : Ideal (MvPolynomial (Fin 4) ℂ) := Ideal.comap π.toRingHom I
  have hJ_ne : J ≠ ⊤ := fun htop ↦ hne_top ((Ideal.eq_top_iff_one I).2 (by
    simpa [J] using (htop ▸ Submodule.mem_top : (1 : _) ∈ J)))
  obtain ⟨w, hw⟩ : (zeroLocus ℂ J).Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]; intro hemp
    have h1rad : (1 : MvPolynomial (Fin 4) ℂ) ∈ J.radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), hemp]; exact fun _ hx ↦ False.elim hx
    obtain ⟨k, hk⟩ := h1rad; rw [one_pow] at hk; exact hJ_ne ((Ideal.eq_top_iff_one J).2 hk)
  have hinv (i j : Fin 4) (hsum : gen i * gen j = 1) : w i * w j = 1 :=
    sub_eq_zero.1 (by simpa using hw _ (show π (X i * X j - 1) ∈ I by
      rw [map_sub, map_mul, map_one]; simp only [π, aeval_X, hsum, sub_self]; exact I.zero_mem))
  have hw02 : w 0 * w 2 = 1 := hinv 0 2 (by
    dsimp only [gen]; rw [AddMonoidAlgebra.single_mul_single, one_mul,
      show (![1, 0] + ![-1, 0] : Fin 2 → ℤ) = 0 by ext i; fin_cases i <;> simp,
      ← AddMonoidAlgebra.one_def])
  have hw13 : w 1 * w 3 = 1 := hinv 1 3 (by
    dsimp only [gen]; rw [AddMonoidAlgebra.single_mul_single, one_mul,
      show (![0, 1] + ![0, -1] : Fin 2 → ℤ) = 0 by ext i; fin_cases i <;> simp,
      ← AddMonoidAlgebra.one_def])
  have hw0 : w 0 ≠ 0 := left_ne_zero_of_mul (hw02.trans_ne one_ne_zero)
  have hw1 : w 1 ≠ 0 := left_ne_zero_of_mul (hw13.trans_ne one_ne_zero)
  let z₀ : ℂˣ := Units.mk0 (w 0) hw0; let z₁ : ℂˣ := Units.mk0 (w 1) hw1
  have hev_comp : (evalTorusUnits z₀ z₁).comp π.toRingHom = (aeval w).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [π, Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def,
        AddMonoidAlgebra.smul_single, evalTorusUnits_single]
    · intro i; fin_cases i
      · simp [π, gen, evalTorusUnits_single, z₀, z₁]
      · simp [π, gen, evalTorusUnits_single, z₀, z₁]
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, π, aeval_X, gen,
          evalTorusUnits_single, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          one_mul, zpow_neg_one, zpow_zero, mul_one, z₀, Units.val_mk0]
        exact mul_left_cancel₀ hw0 (by rw [mul_inv_cancel₀ hw0]; exact hw02.symm)
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, π, aeval_X, gen,
          evalTorusUnits_single, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          one_mul, zpow_zero, zpow_neg_one, z₁, Units.val_mk0]
        exact mul_left_cancel₀ hw1 (by rw [mul_inv_cancel₀ hw1]; exact hw13.symm)
  have hev_mem {f : AddMonoidAlgebra ℂ (Fin 2 → ℤ)} (hf : f ∈ I) : evalTorusUnits z₀ z₁ f = 0 := by
    obtain ⟨g, rfl⟩ := hπ_surj f
    exact (congrArg (fun φ : MvPolynomial (Fin 4) ℂ →+* ℂ ↦ φ g) hev_comp).trans (hw g hf)
  exact hno z₀ z₁ ⟨hev_mem (Ideal.subset_span (Or.inl rfl)),
    hev_mem (Ideal.subset_span (Or.inr (Or.inl rfl))),
    hev_mem (Ideal.subset_span (Or.inr (Or.inr rfl)))⟩
private def boundedSumFinset : (n d : ℕ) → Finset (Fin n → ℕ)
  | 0, 0 => {Fin.elim0}
  | 0, _ + 1 => ∅
  | n + 1, d => (Finset.range (d + 1)).biUnion fun k ↦
      (boundedSumFinset n (d - k)).image (Fin.cons (α := fun _ ↦ ℕ) k)
private lemma mem_boundedSumFinset {n d : ℕ} {f : Fin n → ℕ} :
    f ∈ boundedSumFinset n d ↔ ∑ i : Fin n, f i = d := by
  induction n generalizing d with
  | zero => cases d <;> simp [boundedSumFinset, Subsingleton.elim f Fin.elim0]
  | succ n ih =>
    simp only [boundedSumFinset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, ih]
    refine ⟨fun ⟨k, hk, g, hg, hfg⟩ ↦ ?_, fun hf ↦ ?_⟩
    · subst hfg; rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; omega
    · have hsucc := Fin.sum_univ_succ f
      refine ⟨f 0, by omega, fun i ↦ f i.succ, by dsimp only; omega, ?_⟩
      ext i; cases i using Fin.cases <;> simp
private lemma sum_range_add_choose (m d : ℕ) :
    ∑ j ∈ Finset.range (d + 1), (j + m).choose m = (d + m + 1).choose (m + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih, show d + 1 + m = d + m + 1 by omega, add_comm]
    exact (Nat.choose_succ_succ (d + m + 1) m).symm
private lemma card_boundedSumFinset (m d : ℕ) :
    (boundedSumFinset (m + 1) d).card = (d + m).choose m := by
  induction m generalizing d with
  | zero =>
    rw [show boundedSumFinset 1 d = {![d]} by
      ext f; rw [mem_boundedSumFinset, Finset.mem_singleton, Fin.sum_univ_one]
      exact ⟨fun h ↦ by ext i; fin_cases i; exact h, fun h ↦ by subst h; rfl⟩]; simp
  | succ m ih =>
    have hdisj : Set.PairwiseDisjoint (Finset.range (d + 1) : Set ℕ)
        (fun k ↦ (boundedSumFinset (m + 1) (d - k)).image
          (Fin.cons (α := fun _ ↦ ℕ) k)) := fun k₁ _ k₂ _ hne ↦ by
      rw [Function.onFun, Finset.disjoint_left]; intro f hf1 hf2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hf1; obtain ⟨_, _, h2⟩ := Finset.mem_image.1 hf2
      exact hne (by simpa using congrFun h2.symm 0)
    rw [boundedSumFinset, Finset.card_biUnion hdisj]
    have hcard (k : ℕ) : ((boundedSumFinset (m + 1) (d - k)).image
        (Fin.cons (α := fun _ ↦ ℕ) k)).card = (d - k + m).choose m := by
      rw [Finset.card_image_of_injective _
        (fun _ _ h ↦ by ext i; simpa using congrFun h i.succ), ih]
    simp_rw [hcard]
    rw [show ∑ k ∈ Finset.range (d + 1), (d - k + m).choose m =
        ∑ j ∈ Finset.range (d + 1), (j + m).choose m by
      simpa only [Nat.add_sub_cancel_right] using
        Finset.sum_range_reflect (fun j ↦ (j + m).choose m) (d + 1),
      sum_range_add_choose, show d + m + 1 = d + (m + 1) by omega]
private lemma choose_mul_prod_eq (d M r : ℕ) (hM : 1 ≤ M) :
    (d + M + r).choose (M + r) * (∏ k ∈ Finset.range (r + 1), (M + k)) =
      (d + (M - 1)).choose (M - 1) * (∏ k ∈ Finset.range (r + 1), (d + M + k)) := by
  induction r with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.prod_singleton, add_zero]
    have hstep := Nat.add_one_mul_choose_eq (d + (M - 1)) (M - 1)
    rw [show d + (M - 1) + 1 = d + M by omega, show M - 1 + 1 = M by omega] at hstep; linarith
  | succ r ih =>
    rw [Finset.prod_range_succ (fun k ↦ M + k) (r + 1),
      Finset.prod_range_succ (fun k ↦ d + M + k) (r + 1)]
    have hstep := Nat.add_one_mul_choose_eq (d + M + r) (M + r)
    have h1 : (d + M + (r + 1)).choose (M + (r + 1)) * (M + (r + 1)) =
        (d + M + (r + 1)) * (d + M + r).choose (M + r) := by
      simpa [add_assoc] using hstep.symm
    calc _ = ((d + M + (r + 1)).choose (M + (r + 1)) * (M + (r + 1))) *
          ∏ k ∈ Finset.range (r + 1), (M + k) := by ring
      _ = ((d + M + r).choose (M + r) * ∏ k ∈ Finset.range (r + 1), (M + k)) *
          (d + M + (r + 1)) := by rw [h1]; ring
      _ = _ := by rw [ih]; ring
private lemma exists_deg_choose_gt (M r B : ℕ) (hM : 1 ≤ M) :
    ∃ d : ℕ, (d + (M - 1)).choose (M - 1) * (2 * B * d + 1) ^ r <
      (d + M + r).choose (M + r) := by
  let d : ℕ := (2 * B + 1) ^ r * (M + r) ^ (r + 1) + 1
  have hd_pos : 1 ≤ d := Nat.le_add_left 1 _
  refine ⟨d, ?_⟩
  have hprod_le : ∏ k ∈ Finset.range (r + 1), (M + k) ≤ (M + r) ^ (r + 1) := by
    simpa using Finset.prod_le_prod (s := Finset.range (r + 1)) (f := fun k ↦ M + k)
      (g := fun _ ↦ M + r) (fun k hk ↦ by rw [Finset.mem_range] at hk; omega)
  have hprod_ge : d ^ (r + 1) ≤ ∏ k ∈ Finset.range (r + 1), (d + M + k) := by
    simpa using Finset.prod_le_prod (s := Finset.range (r + 1)) (f := fun _ ↦ d)
      (g := fun k ↦ d + M + k) (fun k _ ↦ by omega)
  have hpow_le : (2 * B * d + 1) ^ r ≤ (2 * B + 1) ^ r * d ^ r := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by nlinarith) r
  have hstrict : (2 * B * d + 1) ^ r * (∏ k ∈ Finset.range (r + 1), (M + k)) <
      ∏ k ∈ Finset.range (r + 1), (d + M + k) := calc
    _ ≤ ((2 * B + 1) ^ r * d ^ r) * (M + r) ^ (r + 1) := Nat.mul_le_mul hpow_le hprod_le
    _ = ((2 * B + 1) ^ r * (M + r) ^ (r + 1)) * d ^ r := by ring
    _ < d * d ^ r := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.pow_pos (by omega))
    _ = d ^ (r + 1) := by rw [pow_succ']
    _ ≤ _ := hprod_ge
  exact Nat.lt_of_mul_lt_mul_right (by
    rw [choose_mul_prod_eq d M r hM, mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left hstrict (Nat.choose_pos (Nat.le_add_left _ _)))
private lemma exists_homogeneous_annihilator_of_linearParam
    {M r : ℕ} (hM : 1 ≤ M) (B : ℕ)
    (Φ : MvPolynomial (Fin (M + r + 1)) ℂ →ₐ[ℂ]
      AddMonoidAlgebra ℂ ((Fin M → ℕ) × (Fin r → ℤ)))
    (hΦ : ∀ i : Fin (M + r + 1), ∀ uv ∈ (Φ (X i)).coeff.support,
      (∑ j : Fin M, uv.1 j) = 1 ∧ ∀ k : Fin r, -(B : ℤ) ≤ uv.2 k ∧ uv.2 k ≤ B) :
    ∃ (Δ : MvPolynomial (Fin (M + r + 1)) ℂ) (d : ℕ),
      Δ ≠ 0 ∧ Δ.IsHomogeneous d ∧ Φ Δ = 0 := by
  classical
  obtain ⟨d, hd_lt⟩ := exists_deg_choose_gt M r B hM
  let E_src := boundedSumFinset (M + r + 1) d
  let box : Finset (Fin r → ℤ) :=
    Fintype.piFinset fun _ : Fin r ↦ Finset.Icc (-(B * d : ℤ)) (B * d : ℤ)
  let E_tgt := boundedSumFinset M d ×ˢ box
  have hcard_lt : E_tgt.card < E_src.card := by
    have hbox : box.card = (2 * B * d + 1) ^ r := by
      simp only [box, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      rw [show (B * d : ℤ) + 1 - -(B * d : ℤ) = ((2 * B * d + 1 : ℕ) : ℤ) by push_cast; ring,
        Int.toNat_natCast]
    have htgt : E_tgt.card = (d + (M - 1)).choose (M - 1) * (2 * B * d + 1) ^ r := by
      rw [Finset.card_product, hbox]
      obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩; rw [card_boundedSumFinset]; simp
    have hsrc : E_src.card = (d + M + r).choose (M + r) := by
      simpa [E_src, add_assoc] using card_boundedSumFinset (M + r) d
    rw [htgt, hsrc]; exact hd_lt
  let suppBd (d' : ℕ) (f : AddMonoidAlgebra ℂ ((Fin M → ℕ) × (Fin r → ℤ))) : Prop :=
    ∀ uv ∈ f.coeff.support, (∑ j, uv.1 j) = d' ∧
      ∀ k, -(B * d' : ℤ) ≤ uv.2 k ∧ uv.2 k ≤ B * d'
  have hsupp_mul : ∀ {d₁ d₂ f g}, suppBd d₁ f → suppBd d₂ g → suppBd (d₁ + d₂) (f * g) := by
    intro d₁ d₂ f g hf hg uv huv
    rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mul, Finsupp.sum] at huv
    obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero huv; rw [Finsupp.sum] at hne
    obtain ⟨b, hb, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hab : a + b = uv := by by_contra h; simp [h] at hne2
    obtain ⟨ha1, ha2⟩ := hf a ha; obtain ⟨hb1, hb2⟩ := hg b hb; subst hab
    refine ⟨by simp [Finset.sum_add_distrib, ha1, hb1], fun k ↦ ?_⟩
    have := ha2 k; have := hb2 k
    simp only [Prod.snd_add, Pi.add_apply]; push_cast; constructor <;> linarith
  have hsupp_one : suppBd 0 1 := fun uv huv ↦ by
    rw [AddMonoidAlgebra.one_def, Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply] at huv
    split_ifs at huv with h
    · subst h; simp
    · exact absurd rfl huv
  have hsupp_pow (i : Fin (M + r + 1)) (n : ℕ) : suppBd n (Φ (X i) ^ n) := by
    induction n with
    | zero => rw [pow_zero]; exact hsupp_one
    | succ n ih => rw [pow_succ]; exact hsupp_mul ih (fun uv huv ↦ by simpa using hΦ i uv huv)
  have hsupp_mon (s : Fin (M + r + 1) → ℕ) (hs : s ∈ E_src) :
      (Φ (monomial (Finsupp.equivFunOnFinite.symm s) 1)).coeff.support ⊆ E_tgt := by
    rw [show monomial (Finsupp.equivFunOnFinite.symm s) (1 : ℂ) =
        ∏ i : Fin (M + r + 1), X i ^ s i by
      rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]; rfl,
      map_prod]; simp_rw [map_pow]
    have hprod_supp : ∀ t : Finset (Fin (M + r + 1)),
        suppBd (∑ i ∈ t, s i) (∏ i ∈ t, Φ (X i) ^ s i) := fun t ↦ by
      induction t using Finset.induction_on with
      | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact hsupp_one
      | insert a t hat ih =>
        rw [Finset.prod_insert hat, Finset.sum_insert hat]; exact hsupp_mul (hsupp_pow a (s a)) ih
    intro uv huv; obtain ⟨hu, hv⟩ := hprod_supp Finset.univ uv huv
    rw [mem_boundedSumFinset.1 hs] at hu hv
    exact Finset.mem_product.2 ⟨mem_boundedSumFinset.2 hu,
      Fintype.mem_piFinset.2 fun k ↦ Finset.mem_Icc.2 (hv k)⟩
  let toPoly (a : E_src → ℂ) : MvPolynomial (Fin (M + r + 1)) ℂ :=
    ∑ s : E_src, a s • monomial (Finsupp.equivFunOnFinite.symm s.val) (1 : ℂ)
  let T : (E_src → ℂ) →ₗ[ℂ] (E_tgt → ℂ) :=
    { toFun := fun a uv ↦ (Φ (toPoly a)).coeff uv.val
      map_add' := fun a b ↦ by
        ext uv; simp only [toPoly, Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add,
          AddMonoidAlgebra.coeff_add, add_apply]
      map_smul' := fun c a ↦ by
        ext uv; simp only [toPoly, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum,
          map_smul, AddMonoidAlgebra.coeff_smul, smul_apply, RingHom.id_apply] }
  have hnot_inj : ¬ Function.Injective T := fun hinj ↦
    not_lt_of_ge (LinearMap.finrank_le_finrank_of_injective hinj)
      (by simpa [Module.finrank_pi, Fintype.card_coe] using hcard_lt)
  obtain ⟨a, ha0, hTa⟩ : ∃ a : E_src → ℂ, a ≠ 0 ∧ T a = 0 := by
    by_contra h; push Not at h
    exact hnot_inj fun a₁ a₂ hT ↦ sub_eq_zero.1 (by_contra fun hne ↦
      h (a₁ - a₂) hne (by rw [map_sub, hT, sub_self]))
  refine ⟨toPoly a, d, ?_, ?_, ?_⟩
  · intro h0; apply ha0; ext s₀
    have hc := congrArg (fun p : MvPolynomial (Fin (M + r + 1)) ℂ ↦
      p.coeff (Finsupp.equivFunOnFinite.symm s₀.val)) h0
    simp only [toPoly, coeff_sum, AddMonoidAlgebra.coeff_smul, smul_apply, coeff_monomial,
      smul_eq_mul, AddMonoidAlgebra.coeff_zero, zero_apply] at hc
    rw [Finset.sum_eq_single s₀ (fun s _ hsne ↦ by simp [hsne.symm])
      (fun hnot ↦ absurd (Finset.mem_univ s₀) hnot)] at hc
    simpa using hc
  · refine IsHomogeneous.sum _ _ d fun s _ ↦ ?_
    rw [smul_monomial, smul_eq_mul, mul_one]; refine isHomogeneous_monomial (R := ℂ) (a s) ?_
    change (Finsupp.equivFunOnFinite.symm s.val).sum (fun _ c ↦ c) = d
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; exact mem_boundedSumFinset.1 s.property
  · ext uv; rw [AddMonoidAlgebra.coeff_zero, zero_apply]
    by_cases huv : uv ∈ E_tgt
    · exact congrFun hTa ⟨uv, huv⟩
    · apply Finsupp.notMem_support_iff.1; dsimp only [toPoly]; rw [map_sum]
      intro hmem; rw [Finsupp.mem_support_iff, coeff_finset_sum] at hmem
      obtain ⟨s, _, hsne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmem
      rw [map_smul, AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul] at hsne
      exact huv (hsupp_mon s.val s.property (Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hsne)))
private def evalParamAlg {M r : ℕ} (c_rest : Fin M → ℂ) (t : Fin r → ℂˣ) :
    AddMonoidAlgebra ℂ ((Fin M → ℕ) × (Fin r → ℤ)) →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ ((Fin M → ℕ) × (Fin r → ℤ))
    { toFun := fun uv : Multiplicative ((Fin M → ℕ) × (Fin r → ℤ)) ↦
        (∏ j : Fin M, c_rest j ^ uv.toAdd.1 j) * (∏ k : Fin r, (t k : ℂ) ^ uv.toAdd.2 k)
      map_one' := by simp
      map_mul' := fun x y ↦ by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, Pi.add_apply, pow_add,
          zpow_add₀ (Units.ne_zero _), Finset.prod_mul_distrib]; ring }
private lemma evalParamAlg_single {M r : ℕ} (c_rest : Fin M → ℂ) (t : Fin r → ℂˣ)
    (u : Fin M → ℕ) (v : Fin r → ℤ) (a : ℂ) :
    evalParamAlg c_rest t (AddMonoidAlgebra.single (u, v) a) =
      a * (∏ j : Fin M, c_rest j ^ u j) * (∏ k : Fin r, (t k : ℂ) ^ v k) := by
  simp [evalParamAlg, mul_assoc]
private lemma exists_poly_of_affine_elim {F : Finset (Fin 2 → ℤ)} {r : ℕ}
    (pts : Fin (r + 1) → Fin 2 → ℤ) (hpts_mem : ∀ a, pts a ∈ F)
    (hpts_inj : Function.Injective pts)
    (coeffs : Fin (r + 1) → (Fin 2 → ℤ) → ℂ) (exps : Fin (r + 1) → (Fin 2 → ℤ) → (Fin r → ℤ))
    (hsolve : ∀ (c : F → ℂ) (z₀ z₁ : ℂˣ),
      evalTorusUnits z₀ z₁ (toricLaurentPoly F c) = 0 →
      evalTorusUnits z₀ z₁ (toricEulerDeriv 0 (toricLaurentPoly F c)) = 0 →
      evalTorusUnits z₀ z₁ (toricEulerDeriv 1 (toricLaurentPoly F c)) = 0 →
      ∃ t : Fin r → ℂˣ, ∀ a : Fin (r + 1),
        c ⟨pts a, hpts_mem a⟩ = -(∑ m : ↥(F \ Finset.univ.image pts),
          coeffs a m.val * c ⟨m.val, (Finset.mem_sdiff.1 m.property).1⟩ *
          ∏ k : Fin r, (t k : ℂ) ^ exps a m.val k)) :
    ∃ (Δ : MvPolynomial F ℂ) (d : ℕ), Δ ≠ 0 ∧ Δ.IsHomogeneous d ∧
      ∀ c : F → ℂ, aeval c Δ ≠ 0 →
        Ideal.span ({toricLaurentPoly F c, toricEulerDeriv 0 (toricLaurentPoly F c),
          toricEulerDeriv 1 (toricLaurentPoly F c)} :
            Set (AddMonoidAlgebra ℂ (Fin 2 → ℤ))) = ⊤ := by
  classical
  let P_set : Finset (Fin 2 → ℤ) := Finset.univ.image pts
  let F_rest : Finset (Fin 2 → ℤ) := F \ P_set
  by_cases hrest : F_rest = ∅
  · refine ⟨X ⟨pts 0, hpts_mem 0⟩, 1, X_ne_zero _, isHomogeneous_X ℂ _, fun c hc ↦ ?_⟩
    apply ideal_span_three_eq_top_of_no_torus_zero; intro z₀ z₁ ⟨h0, h1, h2⟩
    obtain ⟨t, ht⟩ := hsolve c z₀ z₁ h0 h1 h2; have hs0 := ht 0
    rw [Finset.sum_eq_zero fun m _ ↦ False.elim (by simpa [F_rest, P_set, hrest] using m.property),
      neg_zero] at hs0; exact hc (by simpa using hs0)
  · have hM : 1 ≤ F_rest.card := Finset.one_le_card.2 (Finset.ne_empty_iff_nonempty.1 hrest)
    set M := F_rest.card
    let e_rest : Fin M ≃ F_rest := (Fintype.equivFinOfCardEq (by simp [M])).symm
    have hcard_F : F.card = M + r + 1 := by
      have hP_sub : P_set ⊆ F := fun m hm ↦ by
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hm; exact hpts_mem a
      have hP : P_set.card = r + 1 := by
        rw [Finset.card_image_of_injective _ hpts_inj, Finset.card_univ, Fintype.card_fin]
      have := Finset.card_sdiff_add_card_eq_card hP_sub; dsimp only [M, F_rest]; omega
    let e_fn : Fin (M + r + 1) → F := fun i ↦
      if hi : i.val < M then
        ⟨(e_rest ⟨i.val, hi⟩).val, (Finset.mem_sdiff.1 (e_rest ⟨i.val, hi⟩).property).1⟩
      else ⟨pts ⟨i.val - M, by omega⟩, hpts_mem _⟩
    have he_inj : Function.Injective e_fn := fun a b hab ↦ by
      dsimp only [e_fn] at hab; split_ifs at hab with ha hb hb
      · exact Fin.ext (by simpa using congrArg Fin.val (e_rest.injective
          (Subtype.ext (congrArg (Subtype.val : F → Fin 2 → ℤ) hab))))
      · exfalso; exact (Finset.mem_sdiff.1 (e_rest ⟨a.val, ha⟩).property).2 (Finset.mem_image.2
          ⟨⟨b.val - M, by omega⟩, Finset.mem_univ _, (congrArg (Subtype.val : F → _) hab).symm⟩)
      · exfalso; exact (Finset.mem_sdiff.1 (e_rest ⟨b.val, hb⟩).property).2 (Finset.mem_image.2
          ⟨⟨a.val - M, by omega⟩, Finset.mem_univ _, congrArg (Subtype.val : F → _) hab⟩)
      · have hval := congrArg Fin.val (hpts_inj (congrArg (Subtype.val : F → Fin 2 → ℤ) hab))
        dsimp only at hval; exact Fin.ext (by omega)
    let e : Fin (M + r + 1) ≃ F := Equiv.ofBijective e_fn
      ((Fintype.bijective_iff_injective_and_card e_fn).2 ⟨he_inj, by simp [hcard_F]⟩)
    let B : ℕ := (Finset.univ : Finset (Fin (r + 1) × F × Fin r)).sup fun x ↦
      (exps x.1 x.2.1.val x.2.2).natAbs
    let Φ_img (i : Fin (M + r + 1)) : AddMonoidAlgebra ℂ ((Fin M → ℕ) × (Fin r → ℤ)) :=
      if hi : i.val < M then AddMonoidAlgebra.single (Pi.single ⟨i.val, hi⟩ 1, 0) 1
      else -∑ j : Fin M, AddMonoidAlgebra.single
        (Pi.single j 1, exps ⟨i.val - M, by omega⟩ (e_rest j).val)
        (coeffs ⟨i.val - M, by omega⟩ (e_rest j).val)
    let Φ : MvPolynomial (Fin (M + r + 1)) ℂ →ₐ[ℂ]
        AddMonoidAlgebra ℂ ((Fin M → ℕ) × (Fin r → ℤ)) := aeval Φ_img
    have hΦ_supp : ∀ i : Fin (M + r + 1), ∀ uv ∈ (Φ (X i)).coeff.support,
        (∑ j : Fin M, uv.1 j) = 1 ∧ ∀ k : Fin r, -(B : ℤ) ≤ uv.2 k ∧ uv.2 k ≤ B := by
      intro i uv huv; rw [aeval_X] at huv; dsimp only [Φ_img] at huv
      split_ifs at huv with hi
      · rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at huv
        split_ifs at huv with heq
        · subst heq; exact ⟨by simp [Pi.single_apply], fun k ↦ by simp⟩
        · exact absurd rfl huv
      · rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_neg, neg_apply, neg_ne_zero,
          coeff_finset_sum] at huv
        obtain ⟨j, _, hjne⟩ := Finset.exists_ne_zero_of_sum_ne_zero huv
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hjne
        split_ifs at hjne with heq
        · subst heq; refine ⟨by simp [Pi.single_apply], fun k ↦ ?_⟩
          have hle : (exps ⟨i.val - M, by omega⟩ (e_rest j).val k).natAbs ≤ B :=
            Finset.le_sup (f := fun x : Fin (r + 1) × F × Fin r ↦ (exps x.1 x.2.1.val x.2.2).natAbs)
              (Finset.mem_univ (⟨i.val - M, by omega⟩,
                ⟨(e_rest j).val, (Finset.mem_sdiff.1 (e_rest j).property).1⟩, k))
          dsimp only; omega
        · exact absurd rfl hjne
    obtain ⟨Δ₀, d, hΔ₀_ne, hΔ₀_hom, hΦΔ₀⟩ :=
      exists_homogeneous_annihilator_of_linearParam hM B Φ hΦ_supp
    refine ⟨rename e Δ₀, d, fun h0 ↦ hΔ₀_ne (rename_injective e e.injective (by simp [h0])),
      isHomogeneous_rename e hΔ₀_hom, fun c hc ↦ ?_⟩
    apply ideal_span_three_eq_top_of_no_torus_zero; intro z₀ z₁ ⟨h0, h1, h2⟩
    obtain ⟨t, ht⟩ := hsolve c z₀ z₁ h0 h1 h2
    let c_rest : Fin M → ℂ := fun j ↦ c ⟨(e_rest j).val, (Finset.mem_sdiff.1 (e_rest j).property).1⟩
    have hprod_single (j : Fin M) :
        ∏ j' : Fin M, c_rest j' ^ (Pi.single j 1 : Fin M → ℕ) j' = c_rest j := by
      rw [Finset.prod_eq_single j (fun _ _ hj' ↦ by simp [Pi.single_eq_of_ne hj'])
        (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
    have hcomp : (evalParamAlg c_rest t).comp Φ = aeval (c ∘ e) := by
      apply algHom_ext; intro i
      simp only [AlgHom.comp_apply, Φ, aeval_X, Function.comp_apply, e, Equiv.ofBijective_apply,
        e_fn, Φ_img]
      split_ifs with hi
      · rw [evalParamAlg_single, hprod_single]; simp [c_rest]
      · rw [map_neg, map_sum, ht ⟨i.val - M, by omega⟩]; congr 1
        refine Fintype.sum_equiv e_rest _ _ fun j ↦ by rw [evalParamAlg_single, hprod_single]
    exact hc (by rw [aeval_rename, ← DFunLike.congr_fun hcomp Δ₀, AlgHom.comp_apply, hΦΔ₀,
      map_zero])
private lemma extract_linear_relation {F : Finset (Fin 2 → ℤ)} {r : ℕ}
    (pts : Fin (r + 1) → Fin 2 → ℤ) (hpts_mem : ∀ a, pts a ∈ F)
    (c : F → ℂ) (z₀ z₁ : ℂˣ) (a : Fin (r + 1)) (Li : (Fin 2 → ℤ) → ℂ)
    (hsum0 : ∑ m : F, Li m.val * c m * (z₀ : ℂ) ^ m.val 0 * (z₁ : ℂ) ^ m.val 1 = 0)
    (hval : ∀ b : Fin (r + 1), Li (pts b) = if b = a then 1 else 0) :
    c ⟨pts a, hpts_mem a⟩ = -(∑ m : ↥(F \ Finset.univ.image pts),
      Li m.val * c ⟨m.val, (Finset.mem_sdiff.1 m.property).1⟩ *
      ((z₀ : ℂ) ^ (m.val 0 - pts a 0) * (z₁ : ℂ) ^ (m.val 1 - pts a 1))) := by
  classical
  have hzpi : (z₀ : ℂ) ^ pts a 0 * (z₁ : ℂ) ^ pts a 1 ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ (Units.ne_zero z₀)) (zpow_ne_zero _ (Units.ne_zero z₁))
  apply mul_right_cancel₀ hzpi; rw [neg_mul, Finset.sum_mul, eq_neg_iff_add_eq_zero, ← hsum0]
  let P_sub : Finset F := Finset.univ.image fun b : Fin (r + 1) ↦ (⟨pts b, hpts_mem b⟩ : F)
  rw [← Finset.sum_add_sum_compl P_sub]; congr 1
  · rw [Finset.sum_eq_single (⟨pts a, hpts_mem a⟩ : F)]
    · rw [hval a]; simp [mul_assoc]
    · intro m hm hne; obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hm
      rw [hval b]; simp [show b ≠ a from fun h ↦ hne (by subst h; rfl)]
    · intro hnot; exact absurd (Finset.mem_image.2 ⟨a, Finset.mem_univ a, rfl⟩) hnot
  · refine Finset.sum_bij (fun (m : ↥(F \ Finset.univ.image pts)) _ ↦
        (⟨m.val, (Finset.mem_sdiff.1 m.property).1⟩ : F)) ?_
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : F → Fin 2 → ℤ) h)) ?_ ?_
    · intro m _; rw [Finset.mem_compl]; intro hmem; obtain ⟨b, _, hb⟩ := Finset.mem_image.1 hmem
      exact (Finset.mem_sdiff.1 m.property).2 (Finset.mem_image.2 ⟨b, Finset.mem_univ b,
        congrArg (Subtype.val : F → Fin 2 → ℤ) hb⟩)
    · intro m hm; rw [Finset.mem_compl] at hm
      exact ⟨⟨m.val, Finset.mem_sdiff.2 ⟨m.property, fun h ↦ by
        obtain ⟨b, _, hb⟩ := Finset.mem_image.1 h
        exact hm (Finset.mem_image.2 ⟨b, Finset.mem_univ b, Subtype.ext hb⟩)⟩⟩,
        Finset.mem_univ _, Subtype.ext rfl⟩
    · intro m _
      have hz0 : (z₀ : ℂ) ^ (m.val 0 - pts a 0) * (z₀ : ℂ) ^ pts a 0 = (z₀ : ℂ) ^ m.val 0 := by
        rw [← zpow_add₀ (Units.ne_zero z₀), sub_add_cancel]
      have hz1 : (z₁ : ℂ) ^ (m.val 1 - pts a 1) * (z₁ : ℂ) ^ pts a 1 = (z₁ : ℂ) ^ m.val 1 := by
        rw [← zpow_add₀ (Units.ne_zero z₁), sub_add_cancel]
      linear_combination
        (Li m.val * c _ * (z₁ : ℂ) ^ (m.val 1 - pts a 1) * (z₁ : ℂ) ^ pts a 1) * hz0 +
        (Li m.val * c _ * (z₀ : ℂ) ^ m.val 0) * hz1
private lemma sum_affine_eq_zero {F : Finset (Fin 2 → ℤ)} (c : F → ℂ) (z₀ z₁ : ℂˣ)
    (h0 : ∑ m : F, c m * (z₀ : ℂ) ^ m.val 0 * (z₁ : ℂ) ^ m.val 1 = 0)
    (h1 : ∑ m : F, (m.val 0 : ℂ) * c m * (z₀ : ℂ) ^ m.val 0 * (z₁ : ℂ) ^ m.val 1 = 0)
    (h2 : ∑ m : F, (m.val 1 : ℂ) * c m * (z₀ : ℂ) ^ m.val 0 * (z₁ : ℂ) ^ m.val 1 = 0)
    (α β γ : ℂ) (f : (Fin 2 → ℤ) → ℂ)
    (hf : ∀ m : F, f m.val = α + β * (m.val 0 : ℂ) + γ * (m.val 1 : ℂ)) :
    ∑ m : F, f m.val * c m * (z₀ : ℂ) ^ m.val 0 * (z₁ : ℂ) ^ m.val 1 = 0 := by
  have hcomb : α * (∑ m : F, c m * (z₀ : ℂ) ^ m.val 0 * (z₁ : ℂ) ^ m.val 1) +
      β * (∑ m : F, (m.val 0 : ℂ) * c m * (z₀ : ℂ) ^ m.val 0 * (z₁ : ℂ) ^ m.val 1) +
      γ * (∑ m : F, (m.val 1 : ℂ) * c m * (z₀ : ℂ) ^ m.val 0 * (z₁ : ℂ) ^ m.val 1) = 0 := by
    rw [h0, h1, h2]; ring
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib] at hcomb
  rw [← hcomb]; exact Finset.sum_congr rfl fun m _ ↦ by rw [hf m]; ring
private lemma exists_nondegeneracy_poly_for_subset (F : Finset (Fin 2 → ℤ)) (hF : F.Nonempty) :
    ∃ (Δ : MvPolynomial F ℂ) (d : ℕ), Δ ≠ 0 ∧ Δ.IsHomogeneous d ∧
      ∀ c : F → ℂ, aeval c Δ ≠ 0 →
        Ideal.span ({toricLaurentPoly F c, toricEulerDeriv 0 (toricLaurentPoly F c),
          toricEulerDeriv 1 (toricLaurentPoly F c)} :
            Set (AddMonoidAlgebra ℂ (Fin 2 → ℤ))) = ⊤ := by
  classical
  by_cases h2D : ∃ p₀ ∈ F, ∃ p₁ ∈ F, ∃ p₂ ∈ F,
      (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0) ≠ 0
  · obtain ⟨p₀, hp₀, p₁, hp₁, p₂, hp₂, hdet_int⟩ := h2D
    have h01 : p₀ ≠ p₁ := fun h ↦ hdet_int (by subst h; ring)
    have h02 : p₀ ≠ p₂ := fun h ↦ hdet_int (by subst h; ring)
    have h12 : p₁ ≠ p₂ := fun h ↦ hdet_int (by subst h; ring)
    set δ : ℂ := (((p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0) : ℤ) : ℂ)
    have : δ ≠ 0 := Int.cast_ne_zero.2 hdet_int
    let pts : Fin 3 → Fin 2 → ℤ := ![p₀, p₁, p₂]
    have hpts_mem : ∀ a, pts a ∈ F := fun a ↦ by fin_cases a <;> assumption
    have hpts_inj : Function.Injective pts := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;>
        simp [pts, h01, h02, h12, h01.symm, h02.symm, h12.symm] at hab ⊢
    let coeffs : Fin 3 → (Fin 2 → ℤ) → ℂ := ![
      fun m ↦ (((p₁ 0 * p₂ 1 - p₁ 1 * p₂ 0) + (p₁ 1 - p₂ 1) * m 0 +
        (p₂ 0 - p₁ 0) * m 1 : ℤ) : ℂ) / δ,
      fun m ↦ (((p₂ 0 * p₀ 1 - p₂ 1 * p₀ 0) + (p₂ 1 - p₀ 1) * m 0 +
        (p₀ 0 - p₂ 0) * m 1 : ℤ) : ℂ) / δ,
      fun m ↦ (((p₀ 0 * p₁ 1 - p₀ 1 * p₁ 0) + (p₀ 1 - p₁ 1) * m 0 +
        (p₁ 0 - p₀ 0) * m 1 : ℤ) : ℂ) / δ]
    refine exists_poly_of_affine_elim pts hpts_mem hpts_inj coeffs (fun a m ↦ m - pts a) ?_
    intro c z₀ z₁ h0 h1 h2
    rw [evalTorusUnits_toricLaurentPoly] at h0
    rw [evalTorusUnits_toricEulerDeriv_toricLaurentPoly] at h1 h2
    refine ⟨![z₀, z₁], fun a ↦ ?_⟩
    have hsum0 : ∑ m : F, coeffs a m.val * c m * (z₀ : ℂ) ^ m.val 0 * (z₁ : ℂ) ^ m.val 1 = 0 := by
      have haff (α β γ : ℤ) (h : ∀ m : F, coeffs a m.val = (α : ℂ) / δ + (β : ℂ) / δ * m.val 0 +
          (γ : ℂ) / δ * m.val 1) := sum_affine_eq_zero c z₀ z₁ h0 h1 h2 _ _ _ (coeffs a) h
      fin_cases a
      · exact haff (p₁ 0 * p₂ 1 - p₁ 1 * p₂ 0) (p₁ 1 - p₂ 1) (p₂ 0 - p₁ 0)
          fun m ↦ by dsimp [coeffs]; push_cast; ring
      · exact haff (p₂ 0 * p₀ 1 - p₂ 1 * p₀ 0) (p₂ 1 - p₀ 1) (p₀ 0 - p₂ 0)
          fun m ↦ by dsimp [coeffs]; push_cast; ring
      · exact haff (p₀ 0 * p₁ 1 - p₀ 1 * p₁ 0) (p₀ 1 - p₁ 1) (p₁ 0 - p₀ 0)
          fun m ↦ by dsimp [coeffs]; push_cast; ring
    have hval : ∀ b : Fin 3, coeffs a (pts b) = if b = a then 1 else 0 := fun b ↦ by
      fin_cases a <;> fin_cases b <;> dsimp [coeffs, pts, δ] <;> field_simp <;> push_cast <;> ring
    simpa [Fin.prod_univ_two, Pi.sub_apply] using
      extract_linear_relation pts hpts_mem c z₀ z₁ a (coeffs a) hsum0 hval
  · push Not at h2D; obtain ⟨p₀, hp₀⟩ := hF
    by_cases h1pt : F = {p₀}
    · refine ⟨X ⟨p₀, hp₀⟩, 1, X_ne_zero _, isHomogeneous_X ℂ _, fun c hc ↦ ?_⟩
      apply ideal_span_three_eq_top_of_no_torus_zero; intro z₀ z₁ ⟨h0, _, _⟩
      rw [evalTorusUnits_toricLaurentPoly, Finset.sum_eq_single (⟨p₀, hp₀⟩ : F)
        (fun m _ hne ↦ absurd
          (Subtype.ext (Finset.mem_singleton.1 (by simpa [h1pt] using m.property)))
          hne) (fun hnot ↦ absurd (Finset.mem_univ _) hnot)] at h0
      exact mul_ne_zero (mul_ne_zero (by simpa using hc) (zpow_ne_zero _ (Units.ne_zero z₀)))
        (zpow_ne_zero _ (Units.ne_zero z₁)) h0
    · obtain ⟨p₁, hp₁, h10⟩ : ∃ p₁ ∈ F, p₁ ≠ p₀ := by
        by_contra! h; apply h1pt; ext m; simp only [Finset.mem_singleton]
        exact ⟨fun hm ↦ h m hm, fun hm ↦ hm ▸ hp₀⟩
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin 2, p₁ j₀ ≠ p₀ j₀ := by by_contra! h; exact h10 (funext h)
      let w : Fin 2 → ℤ := p₁ - p₀; let g : ℕ := Nat.gcd (w 0).natAbs (w 1).natAbs
      have hg_pos : 0 < g := Nat.pos_of_ne_zero fun h0 ↦ h10 (by
        have ⟨h0', h1'⟩ := Nat.gcd_eq_zero_iff.1 h0
        ext i; fin_cases i
        · exact sub_eq_zero.1 (Int.natAbs_eq_zero.1 h0')
        · exact sub_eq_zero.1 (Int.natAbs_eq_zero.1 h1'))
      let v : Fin 2 → ℤ := ![w 0 / (g : ℤ), w 1 / (g : ℤ)]
      have hgv : (g : ℤ) * v 0 = w 0 ∧ (g : ℤ) * v 1 = w 1 :=
        ⟨Int.mul_ediv_cancel' (Int.natCast_dvd.2 (Nat.gcd_dvd_left _ _)),
          Int.mul_ediv_cancel' (Int.natCast_dvd.2 (Nat.gcd_dvd_right _ _))⟩
      have hbez : Int.gcdA (v 0) (v 1) * v 0 + Int.gcdB (v 0) (v 1) * v 1 = 1 := by
        have hnat (i : Fin 2) (hi : (g : ℤ) * v i = w i) : (v i).natAbs = (w i).natAbs / g :=
          Nat.eq_div_of_mul_eq_right (Nat.ne_of_gt hg_pos)
            (by simpa [Int.natAbs_mul] using congrArg Int.natAbs hi)
        have hgcd1 : Int.gcd (v 0) (v 1) = 1 := by
          change Nat.Coprime (v 0).natAbs (v 1).natAbs
          rw [hnat 0 hgv.1, hnat 1 hgv.2]; exact Nat.coprime_div_gcd_div_gcd hg_pos
        have := Int.gcd_eq_gcd_ab (v 0) (v 1); rw [hgcd1] at this; push_cast at this; linarith
      let k_of (m : Fin 2 → ℤ) : ℤ :=
        Int.gcdA (v 0) (v 1) * (m 0 - p₀ 0) + Int.gcdB (v 0) (v 1) * (m 1 - p₀ 1)
      have hk_eq {m : Fin 2 → ℤ} (hm : m ∈ F) :
          m 0 - p₀ 0 = k_of m * v 0 ∧ m 1 - p₀ 1 = k_of m * v 1 := by
        have hcol_v : v 0 * (m 1 - p₀ 1) = v 1 * (m 0 - p₀ 0) := by
          have hmul : (g : ℤ) * (v 0 * (m 1 - p₀ 1) - v 1 * (m 0 - p₀ 0)) = 0 := by
            have hw0 : (g : ℤ) * v 0 = p₁ 0 - p₀ 0 := hgv.1
            have hw1 : (g : ℤ) * v 1 = p₁ 1 - p₀ 1 := hgv.2
            linear_combination (m 1 - p₀ 1) * hw0 - (m 0 - p₀ 0) * hw1 + h2D p₀ hp₀ p₁ hp₁ m hm
          exact sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_left
            (Int.natCast_ne_zero.2 (Nat.ne_of_gt hg_pos)))
        exact ⟨by dsimp [k_of]; linear_combination (m 0 - p₀ 0) * hbez.symm +
            Int.gcdB (v 0) (v 1) * hcol_v.symm,
          by dsimp [k_of]; linear_combination (m 1 - p₀ 1) * hbez.symm +
            Int.gcdA (v 0) (v 1) * hcol_v⟩
      set δ₁ : ℂ := ((p₁ j₀ - p₀ j₀ : ℤ) : ℂ)
      have : δ₁ ≠ 0 := Int.cast_ne_zero.2 (sub_ne_zero.2 hj₀)
      let pts : Fin 2 → Fin 2 → ℤ := ![p₀, p₁]
      have hpts_mem : ∀ a, pts a ∈ F := fun a ↦ by fin_cases a <;> assumption
      have hpts_inj : Function.Injective pts := fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> simp [pts, h10, h10.symm] at hab ⊢
      let coeffs : Fin 2 → (Fin 2 → ℤ) → ℂ :=
        ![fun m ↦ ((p₁ j₀ - m j₀ : ℤ) : ℂ) / δ₁, fun m ↦ ((m j₀ - p₀ j₀ : ℤ) : ℂ) / δ₁]
      let exps : Fin 2 → (Fin 2 → ℤ) → (Fin 1 → ℤ) :=
        ![fun m ↦ ![k_of m], fun m ↦ ![k_of m - k_of p₁]]
      refine exists_poly_of_affine_elim pts hpts_mem hpts_inj coeffs exps ?_
      intro c z₀ z₁ h0 h1 h2
      rw [evalTorusUnits_toricLaurentPoly] at h0
      rw [evalTorusUnits_toricEulerDeriv_toricLaurentPoly] at h1 h2
      let t₀ : ℂˣ := z₀ ^ v 0 * z₁ ^ v 1
      have ht_pow {m : Fin 2 → ℤ} (hm : m ∈ F) :
          (t₀ : ℂ) ^ k_of m = (z₀ : ℂ) ^ (m 0 - p₀ 0) * (z₁ : ℂ) ^ (m 1 - p₀ 1) := by
        obtain ⟨hk0, hk1⟩ := hk_eq hm
        dsimp [t₀]; rw [mul_zpow, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val,
          ← zpow_mul, ← zpow_mul, mul_comm (v 0), mul_comm (v 1), ← hk0, ← hk1]
      have ht_pow1 {m : Fin 2 → ℤ} (hm : m ∈ F) :
          (t₀ : ℂ) ^ (k_of m - k_of p₁) = (z₀ : ℂ) ^ (m 0 - p₁ 0) * (z₁ : ℂ) ^ (m 1 - p₁ 1) := by
        rw [zpow_sub₀ (Units.ne_zero t₀), ht_pow hm, ht_pow hp₁, mul_div_mul_comm,
          ← zpow_sub₀ (Units.ne_zero z₀), ← zpow_sub₀ (Units.ne_zero z₁)]
        congr 2 <;> ring
      refine ⟨![t₀], fun a ↦ ?_⟩
      have hsum0 : ∑ m : F, coeffs a m.val * c m * (z₀ : ℂ) ^ m.val 0 * (z₁ : ℂ) ^ m.val 1 = 0 := by
        have haff (α β γ : ℂ) (h : ∀ m : F, coeffs a m.val = α + β * m.val 0 + γ * m.val 1) :=
          sum_affine_eq_zero c z₀ z₁ h0 h1 h2 α β γ (coeffs a) h
        fin_cases a <;> fin_cases j₀
        · exact haff ((p₁ 0 : ℂ) / δ₁) (-1 / δ₁) 0 fun m ↦ by dsimp [coeffs]; push_cast; ring
        · exact haff ((p₁ 1 : ℂ) / δ₁) 0 (-1 / δ₁) fun m ↦ by dsimp [coeffs]; push_cast; ring
        · exact haff (-(p₀ 0 : ℂ) / δ₁) (1 / δ₁) 0 fun m ↦ by dsimp [coeffs]; push_cast; ring
        · exact haff (-(p₀ 1 : ℂ) / δ₁) 0 (1 / δ₁) fun m ↦ by dsimp [coeffs]; push_cast; ring
      have hval : ∀ b : Fin 2, coeffs a (pts b) = if b = a then 1 else 0 := fun b ↦ by
        fin_cases a <;> fin_cases b <;> dsimp [coeffs, pts, δ₁] <;>
          field_simp <;> push_cast <;> ring
      rw [extract_linear_relation pts hpts_mem c z₀ z₁ a (coeffs a) hsum0 hval]
      congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hmF : m.val ∈ F := (Finset.mem_sdiff.1 m.property).1
      fin_cases a <;> simp [exps, pts, ht_pow hmF, ht_pow1 hmF]
/-- **Toric Principal $A$-Determinant Face Nondegeneracy** (Gel'fand–Kapranov–Zelevinsky 1994,
Chapter 10; Khovanskii 1977; Cox–Little–Schenck 2011, Section 10.5), proved under standard Lean
axioms via affine elimination on every nonempty face of $P \cap \mathbb{Z}^2$. -/
theorem khovanskii_toricPolygonCurve_nondegeneracy
    (S : Finset (Fin 2 → ℤ)) (hInt : (interior (newtonPolygonHull S)).Nonempty)
    (L : Finset (Fin 2 → ℤ)) (hL : ∀ m : Fin 2 → ℤ, m ∈ L ↔ intCastVec m ∈ newtonPolygonHull S) :
    ∃ (Δ : MvPolynomial L ℂ) (d : ℕ), Δ ≠ 0 ∧ Δ.IsHomogeneous d ∧
      ∀ c : L → ℂ, aeval c Δ ≠ 0 →
        ∀ n : Fin 2 → ℤ, Ideal.span {toricInitialForm L c n,
          toricEulerDeriv 0 (toricInitialForm L c n),
          toricEulerDeriv 1 (toricInitialForm L c n)} = ⊤ := by
  classical
  have hL_ne : L.Nonempty := by
    obtain ⟨x, hx⟩ := hInt
    have hS_ne : S.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      exact (Set.notMem_empty x) ((by simp [hemp, newtonPolygonHull_def] :
        newtonPolygonHull S = ∅) ▸ interior_subset hx)
    obtain ⟨m, hm⟩ := hS_ne; exact ⟨m, (hL m).2 (subset_newtonPolygonHull S ⟨m, hm, rfl⟩)⟩
  let S_sub : Finset (Finset (Fin 2 → ℤ)) := L.powerset.filter Finset.Nonempty
  choose Δ_sub d_sub hΔ_ne hΔ_hom hΔ_prop using
    fun F : {F : Finset (Fin 2 → ℤ) // F ∈ S_sub} ↦
      exists_nondegeneracy_poly_for_subset F.val (Finset.mem_filter.1 F.property).2
  let incl (F : {F : Finset (Fin 2 → ℤ) // F ∈ S_sub}) (m : F.val) : L :=
    ⟨m.val, Finset.mem_powerset.1 (Finset.mem_filter.1 F.property).1 m.property⟩
  have hincl_inj (F : {F : Finset (Fin 2 → ℤ) // F ∈ S_sub}) : Function.Injective (incl F) :=
    fun _ _ hab ↦ Subtype.ext (congrArg (Subtype.val : L → Fin 2 → ℤ) hab)
  let Δ_lift (F : {F : Finset (Fin 2 → ℤ) // F ∈ S_sub}) : MvPolynomial L ℂ :=
    rename (incl F) (Δ_sub F)
  refine ⟨∏ F : {F : Finset (Fin 2 → ℤ) // F ∈ S_sub}, Δ_lift F,
      ∑ F : {F : Finset (Fin 2 → ℤ) // F ∈ S_sub}, d_sub F, ?_, ?_, fun c hc n ↦ ?_⟩
  · exact Finset.prod_ne_zero_iff.2 fun F _ h0 ↦
      hΔ_ne F (rename_injective (incl F) (hincl_inj F) (by simp [Δ_lift, h0]))
  · exact IsHomogeneous.prod _ _ _ fun F _ ↦ isHomogeneous_rename (incl F) (hΔ_hom F)
  · let F_n : Finset (Fin 2 → ℤ) := L.filter fun m ↦ ∀ m' ∈ L, planarDot m n ≤ planarDot m' n
    have hFn_ne : F_n.Nonempty := by
      obtain ⟨m₀, hm₀L, hmin⟩ := Finset.exists_min_image L (fun m ↦ planarDot m n) hL_ne
      exact ⟨m₀, Finset.mem_filter.2 ⟨hm₀L, hmin⟩⟩
    let F_idx : {F : Finset (Fin 2 → ℤ) // F ∈ S_sub} :=
      ⟨F_n, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ L), hFn_ne⟩⟩
    have hΔ_Fn : aeval (c ∘ incl F_idx) (Δ_sub F_idx) ≠ 0 := fun h0 ↦ by
      apply hc; rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ F_idx) (by simp [Δ_lift, aeval_rename, h0])
    have hform_eq : toricInitialForm L c n = toricLaurentPoly F_n (c ∘ incl F_idx) := by
      ext m; rw [toricInitialForm_coeff, toricLaurentPoly_coeff]
      by_cases hmL : m ∈ L
      · by_cases hmin : ∀ m' ∈ L, planarDot m n ≤ planarDot m' n
        · have hmF : m ∈ F_n := Finset.mem_filter.2 ⟨hmL, hmin⟩
          simp only [hmL, hmF, ↓reduceDIte, Function.comp_apply, incl]; split_ifs; rfl
        · have hmF : m ∉ F_n := fun h ↦ hmin (Finset.mem_filter.1 h).2
          simp only [hmL, hmin, hmF, ↓reduceDIte, ↓reduceIte]
      · have hmF : m ∉ F_n := fun h ↦ hmL (Finset.mem_filter.1 h).1
        simp only [hmL, hmF, ↓reduceDIte]
    rw [hform_eq]; exact hΔ_prop F_idx (c ∘ incl F_idx) hΔ_Fn
/-! ### 2.5. Baker–Khovanskii–Bertini Theorem & Monic-Slice Consequences -/
/-- **Baker–Khovanskii–Bertini Theorem for Planar Lattice Polygons** (Khovanskii 1977;
Cox–Little–Schenck 2011, Section 10.5, Proposition 10.5.8; Baker 1893). -/
theorem khovanskii_toricPolygonCurve_bertini
    (S : Finset (Fin 2 → ℤ)) (hInt : (interior (newtonPolygonHull S)).Nonempty)
    (L : Finset (Fin 2 → ℤ)) (hL : ∀ m : Fin 2 → ℤ, m ∈ L ↔ intCastVec m ∈ newtonPolygonHull S)
    {ι : Type*} [Finite ι] (u : ι → Fin 2 → ℤ) (b : ι → ℝ)
    (hbdd : Bornology.IsBounded (facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin 2)) u b))
    (h_int : ∃ x₀ ∈ facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin 2)) u b,
      activeSet (facetPairing ((Int.castAddHom ℝ).compLeft (Fin 2)) u) b x₀ = ∅)
    (hPoly : planarEuclideanDual '' newtonPolygonHull S =
      facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin 2)) u b) :
    ∃ (Δ : MvPolynomial L ℂ) (d : ℕ), Δ ≠ 0 ∧ Δ.IsHomogeneous d ∧
      ∀ c : L → ℂ, aeval c Δ ≠ 0 →
        Irreducible (toricLaurentPoly L c) ∧
        ∃ (C : RegularProjectiveCurveCat ℂ) (e : C.toScheme ≅ (toricHypersurfaceIdealSheaf
            (normalFan (isIntegralLattice_intCast 2) hbdd h_int)
            (nonempty_normalFan_cones (isIntegralLattice_intCast 2) hbdd h_int)
            (toricLaurentPoly L c)).subscheme),
          e.hom.IsOver (Spec (.of ℂ)) ∧ genus ℂ C.toScheme.functionField =
            {m : Fin 2 → ℤ | intCastVec m ∈ interior (newtonPolygonHull S)}.ncard := by
  classical
  obtain ⟨Δ₁, d₁, hΔ₁_ne, hΔ₁_hom, hΔ₁⟩ := khovanskii_toricPolygonCurve_nondegeneracy S hInt L hL
  have hsh Φ hne f : toricCurveIdealSheaf Φ hne f = toricHypersurfaceIdealSheaf Φ hne f := by
    have hch : planarCharEquiv = planarCharacterEquiv :=
      AddEquiv.ext fun m ↦ AddMonoidHom.ext fun n ↦ by
        rw [planarCharEquiv_apply, planarCharacterEquiv_apply]
    rw [toricCurveIdealSheaf_def, toricHypersurfaceIdealSheaf_def,
      laurentToDenseTorusSectionPlanar_def, laurentToDenseTorusSection_def, hch]; rfl
  have hnd : ∀ c : L → ℂ, aeval c Δ₁ ≠ 0 → ∀ (n : Fin 2 → ℤ) (a b : ℂ), a ≠ 0 → b ≠ 0 →
      let F_n : Finset L :=
        Finset.univ.filter fun m : L ↦ ∀ m' ∈ L, planarDot m.val n ≤ planarDot m' n
      (∑ m ∈ F_n, c m * a ^ m.val 0 * b ^ m.val 1) = 0 →
      (∑ m ∈ F_n, c m * (m.val 0 : ℂ) * a ^ m.val 0 * b ^ m.val 1) ≠ 0 ∨
        (∑ m ∈ F_n, c m * (m.val 1 : ℂ) * a ^ m.val 0 * b ^ m.val 1) ≠ 0 := by
    intro c hc n a b ha hb F_n h0; by_contra hboth; push Not at hboth
    let ev := evalTorusUnits (Units.mk0 a ha) (Units.mk0 b hb)
    have hF : (L.attach.filter fun m : L ↦ ∀ m' ∈ L, planarDot m.val n ≤ planarDot m' n) = F_n := by
      ext m; simp [F_n]
    have hker : Ideal.span {toricInitialForm L c n, toricEulerDeriv 0 (toricInitialForm L c n),
        toricEulerDeriv 1 (toricInitialForm L c n)} ≤ RingHom.ker ev := Ideal.span_le.2 <| by
      rintro x (rfl | rfl | rfl)
      · simpa [ev, toricInitialForm, map_sum, hF, evalTorusUnits_single] using h0
      · simpa [ev, toricInitialForm, map_sum, hF, evalTorusUnits_single, mul_comm, mul_left_comm,
          mul_assoc] using hboth.1
      · simpa [ev, toricInitialForm, map_sum, hF, evalTorusUnits_single, mul_comm, mul_left_comm,
          mul_assoc] using hboth.2
    have h1 : (1 : AddMonoidAlgebra ℂ (Fin 2 → ℤ)) ∈ Ideal.span {toricInitialForm L c n,
        toricEulerDeriv 0 (toricInitialForm L c n), toricEulerDeriv 1 (toricInitialForm L c n)} :=
      by rw [hΔ₁ c hc n]; trivial
    exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [ev] using hker h1)
  obtain ⟨Δ, d, hΔ_ne, hΔ_hom, hΔ⟩ := khovanskii_toricPolygonCurve_bertini_of_faceNondegeneracy S
    hInt L hL (fun p ↦ planarEuclideanDual p) planarEuclideanDual_apply u b hbdd h_int hPoly
    (nonempty_normalFan_cones (isIntegralLattice_intCast 2) hbdd h_int) Δ₁ d₁ hΔ₁_ne hΔ₁_hom hnd
  refine ⟨Δ, d, hΔ_ne, hΔ_hom, fun c hc ↦ ?_⟩; rw [← hsh, toricLaurentPoly_def]; exact hΔ c hc
/-- **Dehomogenized Monic-Slice Openness**: normalizing $c(v_0) = 1$ cuts out a *nonzero*
polynomial $\Delta_{v_0}$ with full Newton polygon, irreducibility, smoothness, and genus. -/
theorem khovanskii_toricPolygonCurve_bertini_monicSlice
    (S : Finset (Fin 2 → ℤ)) (hInt : (interior (newtonPolygonHull S)).Nonempty)
    (L : Finset (Fin 2 → ℤ)) (hL : ∀ m : Fin 2 → ℤ, m ∈ L ↔ intCastVec m ∈ newtonPolygonHull S)
    {ι : Type*} [Finite ι] (u : ι → Fin 2 → ℤ) (b : ι → ℝ)
    (hbdd : Bornology.IsBounded (facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin 2)) u b))
    (h_int : ∃ x₀ ∈ facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin 2)) u b,
      activeSet (facetPairing ((Int.castAddHom ℝ).compLeft (Fin 2)) u) b x₀ = ∅)
    (hPoly : planarEuclideanDual '' newtonPolygonHull S =
      facetPolyhedron ((Int.castAddHom ℝ).compLeft (Fin 2)) u b) (v₀ : L) :
    ∃ Δ_slice : MvPolynomial {m : L // m ≠ v₀} ℂ, Δ_slice ≠ 0 ∧
      ∀ c' : {m : L // m ≠ v₀} → ℂ, aeval c' Δ_slice ≠ 0 →
        let c : L → ℂ := fun m ↦ if h : m = v₀ then 1 else c' ⟨m, h⟩
        c v₀ = 1 ∧
        newtonPolygonHull (laurentSupport (toricLaurentPoly L c)) = newtonPolygonHull S ∧
        Irreducible (toricLaurentPoly L c) ∧ (∀ n : Fin 2 → ℤ, Ideal.span {toricInitialForm L c n,
          toricEulerDeriv 0 (toricInitialForm L c n),
          toricEulerDeriv 1 (toricInitialForm L c n)} = ⊤) ∧
        ∃ (C : RegularProjectiveCurveCat ℂ) (e : C.toScheme ≅ (toricHypersurfaceIdealSheaf
            (normalFan (isIntegralLattice_intCast 2) hbdd h_int)
            (nonempty_normalFan_cones (isIntegralLattice_intCast 2) hbdd h_int)
            (toricLaurentPoly L c)).subscheme),
          e.hom.IsOver (Spec (.of ℂ)) ∧ genus ℂ C.toScheme.functionField =
            {m : Fin 2 → ℤ | intCastVec m ∈ interior (newtonPolygonHull S)}.ncard := by
  classical
  obtain ⟨Δ₁, d₁, hΔ₁_ne, hΔ₁_hom, hΔ₁⟩ := khovanskii_toricPolygonCurve_nondegeneracy S hInt L hL
  obtain ⟨Δ₂, d₂, hΔ₂_ne, hΔ₂_hom, hΔ₂⟩ :=
    khovanskii_toricPolygonCurve_bertini S hInt L hL u b hbdd h_int hPoly
  let E : Finset L := Finset.univ.filter fun m : L ↦
    intCastVec m.val ∈ (newtonPolygonHull S).extremePoints ℝ
  let Δ_ext : MvPolynomial L ℂ := ∏ m ∈ E, X m
  have hΔ_ext_hom : Δ_ext.IsHomogeneous E.card := by
    rw [Finset.card_eq_sum_ones]
    exact IsHomogeneous.prod E (fun m ↦ X m) (fun _ ↦ 1) (fun m _ ↦ isHomogeneous_X ℂ m)
  have hΔ_ext_ne : Δ_ext ≠ 0 := Finset.prod_ne_zero_iff.2 fun m _ ↦ X_ne_zero m
  let Δ : MvPolynomial L ℂ := Δ₁ * Δ₂ * Δ_ext
  have hΔ_hom : Δ.IsHomogeneous (d₁ + d₂ + E.card) := (hΔ₁_hom.mul hΔ₂_hom).mul hΔ_ext_hom
  have hΔ_ne : Δ ≠ 0 := mul_ne_zero (mul_ne_zero hΔ₁_ne hΔ₂_ne) hΔ_ext_ne
  have hSL : S ⊆ L := fun m hm ↦ (hL m).2 (subset_newtonPolygonHull S ⟨m, hm, rfl⟩)
  let σ : MvPolynomial L ℂ →ₐ[ℂ] MvPolynomial {m : L // m ≠ v₀} ℂ :=
    aeval (fun m : L ↦ if h : m = v₀ then 1 else X ⟨m, h⟩)
  let proj (s : L →₀ ℕ) : {m : L // m ≠ v₀} →₀ ℕ :=
    Finsupp.comapDomain Subtype.val s Subtype.val_injective.injOn
  have hσ_mon (s : L →₀ ℕ) (a : ℂ) : σ (monomial s a) = monomial (proj s) a := by
    induction s using Finsupp.induction with
    | zero =>
      have hp0 : proj 0 = 0 := by ext x; simp [proj]
      dsimp only [σ]; rw [hp0, monomial_zero', monomial_zero', aeval_C,
        Algebra.algebraMap_eq_smul_one, ← C_mul', mul_one]
    | single_add m k s' _ _ ih =>
      rw [show monomial (Finsupp.single m k + s') a = X m ^ k * monomial s' a by
        rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul], map_mul, map_pow, ih]
      dsimp only [σ]; rw [aeval_X]; by_cases hm : m = v₀
      · subst hm; simp only [↓reduceDIte, one_pow, one_mul]; refine congrArg (monomial · a) ?_
        ext ⟨x, hx⟩; simp [proj, Finsupp.comapDomain_apply, ne_comm.1 hx]
      · simp only [hm, ↓reduceDIte]; rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul]
        refine congrArg (monomial · a) ?_
        ext y; simp only [proj, Finsupp.comapDomain_apply, add_apply, Finsupp.single_apply,
          Subtype.ext_iff]
  have hσ_ne : σ Δ ≠ 0 := by
    obtain ⟨s₀, hs₀⟩ := Finset.ne_empty_iff_nonempty.1 (mt support_eq_empty.1 hΔ_ne)
    intro hzero; have hc0 : (σ Δ).coeff (proj s₀) = Δ.coeff s₀ := by
      conv_lhs => rw [Δ.as_sum]
      rw [map_sum, coeff_sum]; simp_rw [hσ_mon, coeff_monomial]; rw [Finset.sum_eq_single s₀]
      · simp
      · intro s hs hsne
        have hne_p : proj s ≠ proj s₀ := fun hrest ↦ hsne (by
          have hdeg_s : ∑ m : L, s m = d₁ + d₂ + E.card := by
            simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hΔ_hom (mem_support_iff.1 hs)
          have hdeg_s₀ : ∑ m : L, s₀ m = d₁ + d₂ + E.card := by
            simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hΔ_hom (mem_support_iff.1 hs₀)
          have hsub (m : L) (hm : m ≠ v₀) : s m = s₀ m := by
            simpa [proj, Finsupp.comapDomain_apply] using DFunLike.congr_fun hrest ⟨m, hm⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)] at hdeg_s hdeg_s₀
          have herase : ∑ x ∈ Finset.univ.erase v₀, s x = ∑ x ∈ Finset.univ.erase v₀, s₀ x :=
            Finset.sum_congr rfl fun x hx ↦ hsub x (Finset.ne_of_mem_erase hx)
          ext m; by_cases hm : m = v₀ <;> [ (subst hm; omega); exact hsub m hm ])
        simp [hne_p.symm]
      · intro hnot; exact absurd hs₀ hnot
    simp [hzero] at hc0; exact (mem_support_iff.1 hs₀) hc0.symm
  refine ⟨σ Δ, hσ_ne, fun c' hc' ↦ ?_⟩
  let c : L → ℂ := fun m ↦ if h : m = v₀ then 1 else c' ⟨m, h⟩
  have haeval : aeval c' (σ Δ) = aeval c Δ := by
    suffices (aeval c').comp σ = aeval c from DFunLike.congr_fun this Δ
    apply algHom_ext; intro m; simp only [AlgHom.comp_apply, σ, aeval_X]
    split_ifs with hm <;> simp [c, hm]
  have hc_Δ : aeval c Δ ≠ 0 := haeval ▸ hc'
  have hc_Δ₁ : aeval c Δ₁ ≠ 0 := fun h0 ↦ hc_Δ (by simp [Δ, map_mul, h0])
  have hc_Δ₂ : aeval c Δ₂ ≠ 0 := fun h0 ↦ hc_Δ (by simp [Δ, map_mul, h0])
  have hext : ∀ m : L, intCastVec m.val ∈ (newtonPolygonHull S).extremePoints ℝ → c m ≠ 0 :=
    fun m hm hm0 ↦ hc_Δ (by
      have hprod0 : aeval c Δ_ext = 0 := by
        dsimp only [Δ_ext]; rw [map_prod]
        exact Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ m, hm⟩) (by simp [hm0])
      simp [Δ, map_mul, hprod0])
  obtain ⟨hirr, hcurve⟩ := hΔ₂ c hc_Δ₂
  exact ⟨by simp,
    newtonPolygonHull_toricLaurentPoly_eq_of_extremePoints hSL (fun m hm ↦ (hL m).1 hm) hext,
    hirr, hΔ₁ c hc_Δ₁, hcurve⟩
/-! ### 3. Unmarked Base Cases & Sharpness Counterexamples Under Standard Lean Axioms -/
/-- The affine Fermat plane polynomial $g_n = X_1^n + X_0^n + 1 \in \mathbb{C}[X_0, X_1]$. -/
def fermatPlanePoly (n : ℕ) : MvPolynomial (Fin 2) ℂ := X 1 ^ n + X 0 ^ n + 1
/-- The homogeneous Fermat polynomial $F_n = X_0^n + X_1^n + X_2^n$. -/
def fermatHomogeneousPoly (n : ℕ) : MvPolynomial (Fin 3) ℂ := X 0 ^ n + X 1 ^ n + X 2 ^ n
theorem isHomogeneous_fermatHomogeneousPoly (n : ℕ) :
    (fermatHomogeneousPoly n).IsHomogeneous n :=
  ((isHomogeneous_X_pow (R := ℂ) (0 : Fin 3) n).add
    (isHomogeneous_X_pow (R := ℂ) (1 : Fin 3) n)).add (isHomogeneous_X_pow (R := ℂ) (2 : Fin 3) n)
/-- **Unconditional Base Case on the Standard Simplex $\Delta_n$** (standard Lean axioms). -/
theorem fermatPlaneCurve_simplex_bertini_baseCase {n : ℕ} (hn : 1 ≤ n) :
    let hi := isIntegralLattice_intCast 2
    (isDelzant_simplex (κ := Fin 2) (Nat.cast_pos.2 (by omega) : (0 : ℝ) < n)).normalFan hi =
      Fan.projectiveSpace (Pi.basisFun ℤ (Fin 2)) hi ∧
    Irreducible (fermatPlanePoly n) ∧ (fermatPlanePoly n).totalDegree = n ∧
    (fermatPlanePoly n).coeff (Finsupp.single 1 n) = 1 ∧
    Ideal.span {fermatPlanePoly n, pderiv 0 (fermatPlanePoly n), pderiv 1 (fermatPlanePoly n)} =
      ⊤ ∧
    Ideal.span {inftyChart n (fermatPlanePoly n), pderiv 0 (inftyChart n (fermatPlanePoly n)),
      pderiv 1 (inftyChart n (fermatPlanePoly n))} = ⊤ ∧
    Ideal.span {mvPolyToLaurent (fermatPlanePoly n),
      toricEulerDeriv 0 (mvPolyToLaurent (fermatPlanePoly n)),
      toricEulerDeriv 1 (mvPolyToLaurent (fermatPlanePoly n))} = ⊤ ∧
    ∃ C : RegularProjectiveCurveCat ℂ,
      C.toScheme = projectivePlaneCurve (isHomogeneous_fermatHomogeneousPoly n) ∧
      genus ℂ C.toScheme.functionField = (n - 1) * (n - 2) / 2 ∧
      {m : Fin 2 → ℤ | 1 ≤ m 0 ∧ 1 ≤ m 1 ∧ m 0 + m 1 ≤ (n : ℤ) - 1}.ncard =
        (n - 1) * (n - 2) / 2 := by
  intro hi; have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hpderiv_F (j : Fin 3) : pderiv j (fermatHomogeneousPoly n) =
      MvPolynomial.C (n : ℂ) * X j ^ (n - 1) := by
    rw [fermatHomogeneousPoly, map_add, map_add, pderiv_pow, pderiv_pow, pderiv_pow, C_eq_natCast]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by fin_cases j <;> simp) with rfl | rfl | rfl <;>
      simp [pderiv_X]
  have hsm : ∀ b : Fin 3 → ℂ, b ≠ 0 → aeval b (fermatHomogeneousPoly n) = 0 →
      ∃ j : Fin 3, aeval b (pderiv j (fermatHomogeneousPoly n)) ≠ 0 := by
    intro b hb _; have ⟨j, hbj⟩ : ∃ j : Fin 3, b j ≠ 0 := by by_contra! h; exact hb (funext h)
    exact ⟨j, by rw [hpderiv_F j]; simp [hn_ne, pow_ne_zero _ hbj]⟩
  have hdehom : dehomogenize 2 (fermatHomogeneousPoly n) = fermatPlanePoly n := by
    simp only [fermatHomogeneousPoly, fermatPlanePoly, map_add, map_pow, dehomogenize_X]
    change X 0 ^ n + X 1 ^ n + 1 ^ n = _; rw [one_pow]; abel
  have hinfty : inftyChart n (fermatPlanePoly n) = fermatPlanePoly n := by
    rw [← hdehom, inftyChart_dehomogenize (isHomogeneous_fermatHomogeneousPoly n), hdehom]
    simp only [fermatHomogeneousPoly, fermatPlanePoly, map_add, map_pow, dehomogenize_X]
    let ins := Fin.insertNth (α := fun _ ↦ MvPolynomial (Fin 2) ℂ) 0 1 X
    change rename (Equiv.swap (0 : Fin 2) 1) (ins 0) ^ n +
        rename (Equiv.swap (0 : Fin 2) 1) (ins (Fin.succ 0)) ^ n +
        rename (Equiv.swap (0 : Fin 2) 1) (ins (Fin.succ 1)) ^ n = _
    simp only [ins, Fin.insertNth_zero, Fin.cons_zero, Fin.cons_succ, cast_eq, map_one, one_pow,
      rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right]; abel
  have hcoeff_Y : (fermatPlanePoly n).coeff (Finsupp.single 1 n) = 1 := by
    have h01 : Finsupp.single (1 : Fin 2) n ≠ Finsupp.single 0 n := fun h ↦ by
      have := DFunLike.congr_fun h 1; simp at this; omega
    simp [fermatPlanePoly, AddMonoidAlgebra.coeff_add, add_apply, coeff_X_pow, coeff_one,
      h01, show n ≠ 0 by omega]
  have hdeg_g : (fermatPlanePoly n).totalDegree = n := le_antisymm
    (by dsimp [fermatPlanePoly]; exact (totalDegree_add _ _).trans (max_le
      ((totalDegree_add _ _).trans (max_le (by simp [totalDegree_X_pow])
        (by simp [totalDegree_X_pow]))) (by simp)))
    (by simpa using le_totalDegree (mem_support_iff.2 (hcoeff_Y.trans_ne one_ne_zero)))
  have hirr_g : Irreducible (fermatPlanePoly n) := by
    have hnot_u : ¬ IsUnit (fermatPlanePoly n) := fun hu ↦ by
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) (by omega : 0 < n)
      exact (hu.map (aeval ![0, z])).ne_zero
        (by simp [fermatPlanePoly, hz, zero_pow (show n ≠ 0 by omega)])
    have hm := irreducible_map_dehomogenize (K := ℂ) le_rfl (isHomogeneous_fermatHomogeneousPoly n)
      hsm 2 (hdehom.symm ▸ hnot_u)
    rwa [hdehom, Algebra.algebraMap_self, map_id] at hm
  have hx_pderiv (j : Fin 2) :
      X j * pderiv j (fermatPlanePoly n) = MvPolynomial.C (n : ℂ) * X j ^ n := by
    rw [fermatPlanePoly, map_add, map_add, pderiv_pow, pderiv_pow, pderiv_one, C_eq_natCast]
    have hp : X j * ((n : MvPolynomial (Fin 2) ℂ) * X j ^ (n - 1)) =
        (n : MvPolynomial (Fin 2) ℂ) * X j ^ n := by
      rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hn]
    rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl <;> simpa [pderiv_X] using hp
  have hid : (1 : MvPolynomial (Fin 2) ℂ) = fermatPlanePoly n -
      MvPolynomial.C (n : ℂ)⁻¹ * (X 0 * pderiv 0 (fermatPlanePoly n)) -
      MvPolynomial.C (n : ℂ)⁻¹ * (X 1 * pderiv 1 (fermatPlanePoly n)) := by
    rw [hx_pderiv 0, hx_pderiv 1, ← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hn_ne,
      map_one, one_mul, one_mul, fermatPlanePoly]; ring
  have hjac_g : Ideal.span
      {fermatPlanePoly n, pderiv 0 (fermatPlanePoly n), pderiv 1 (fermatPlanePoly n)} = ⊤ := by
    rw [Ideal.eq_top_iff_one, hid]
    refine Ideal.sub_mem _ (Ideal.sub_mem _ (Ideal.subset_span (by simp)) ?_) ?_ <;>
      rw [← mul_assoc] <;> exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  have hjac_torus : Ideal.span {mvPolyToLaurent (fermatPlanePoly n),
      toricEulerDeriv 0 (mvPolyToLaurent (fermatPlanePoly n)),
      toricEulerDeriv 1 (mvPolyToLaurent (fermatPlanePoly n))} = ⊤ := by
    rw [Ideal.eq_top_iff_one, show (1 : AddMonoidAlgebra ℂ (Fin 2 → ℤ)) = mvPolyToLaurent 1 from
      (map_one _).symm, hid, map_sub, map_sub, map_mul mvPolyToLaurent (MvPolynomial.C (n : ℂ)⁻¹),
      map_mul mvPolyToLaurent (MvPolynomial.C (n : ℂ)⁻¹), ← toricEulerDeriv_mvPolyToLaurent,
      ← toricEulerDeriv_mvPolyToLaurent]
    refine Ideal.sub_mem _ (Ideal.sub_mem _ (Ideal.subset_span (by simp)) ?_) ?_ <;>
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  have hCurveInst : Fact (Irreducible (fermatHomogeneousPoly n)) :=
    ⟨irreducible_of_isHomogeneous le_rfl (isHomogeneous_fermatHomogeneousPoly n) (by omega) hsm⟩
  let C_proj : RegularProjectiveCurveCat ℂ := RegularProjectiveCurveCat.ofRegularProperCurveCat
    (@RegularProperCurveCat.of ℂ _ (projectivePlaneCurve (isHomogeneous_fermatHomogeneousPoly n))
      inferInstance (projectivePlaneCurve.isCurveOver (isHomogeneous_fermatHomogeneousPoly n) hsm)
      (projectivePlaneCurve.isDiscreteValuationRing_stalk
        (isHomogeneous_fermatHomogeneousPoly n) hsm))
  have hcard_int : {m : Fin 2 → ℤ | 1 ≤ m 0 ∧ 1 ≤ m 1 ∧ m 0 + m 1 ≤ (n : ℤ) - 1}.ncard =
      (n - 1) * (n - 2) / 2 := by
    classical
    let pt (a b : ℕ) : Fin 2 → ℤ := ![(a : ℤ) + 1, (b : ℤ) + 1]
    let row (a : ℕ) : Finset (Fin 2 → ℤ) := (Finset.range (n - 2 - a)).image (pt a)
    let T : Finset (Fin 2 → ℤ) := (Finset.range (n - 1)).biUnion row
    have hT_eq : (T : Set (Fin 2 → ℤ)) =
        {m : Fin 2 → ℤ | 1 ≤ m 0 ∧ 1 ≤ m 1 ∧ m 0 + m 1 ≤ (n : ℤ) - 1} := by
      ext m; simp only [T, row, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_image, Set.mem_ofPred_eq]
      refine ⟨fun ⟨a, _, b, hb, hm⟩ ↦ by subst hm; dsimp [pt]; omega, fun ⟨_, _, _⟩ ↦ ?_⟩
      refine ⟨(m 0 - 1).toNat, by omega, (m 1 - 1).toNat, by omega, ?_⟩
      ext i; fin_cases i <;> simp [pt] <;> omega
    have hdisj : Set.PairwiseDisjoint (Finset.range (n - 1) : Set ℕ) row := fun a₁ _ a₂ _ hne ↦ by
      rw [Function.onFun, Finset.disjoint_left]; intro v hv1 hv2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hv1; obtain ⟨_, _, h⟩ := Finset.mem_image.1 hv2
      have := congrFun h.symm 0; dsimp [pt] at this; omega
    rw [← hT_eq, Set.ncard_coe_finset, Finset.card_biUnion hdisj]
    have hrow_card (a : ℕ) : (row a).card = n - 2 - a := by
      dsimp [row]; rw [Finset.card_image_of_injective _ fun b₁ b₂ h ↦ by
        have := congrFun h 1; dsimp [pt] at this; omega, Finset.card_range]
    simp_rw [hrow_card]; rcases eq_or_lt_of_le hn with rfl | hn2
    · simp
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
      simpa only [Nat.add_sub_cancel_right] using
        (Finset.sum_range_reflect (fun i ↦ i) (k + 1)).trans (Finset.sum_range_id (k + 1))
  exact ⟨normalFan_simplex_eq_projectiveSpace hi (Nat.cast_pos.2 (by omega)),
    hirr_g, hdeg_g, hcoeff_Y, hjac_g, by rwa [hinfty], hjac_torus, C_proj, rfl,
    projectivePlaneCurve.genus_functionField (isHomogeneous_fermatHomogeneousPoly n) hsm, hcard_int⟩
/-- The collinear support $S_{\mathrm{seg}} = \{(0, 0), (0, 1), (0, 2)\} \subset \mathbb{Z}^2$. -/
def collinearSegmentSupport : Finset (Fin 2 → ℤ) := {![0, 0], ![0, 1], ![0, 2]}
/-- **Sharpness Counterexample Dropping `(interior P).Nonempty`** (standard Lean axioms). -/
theorem collinearSegment_not_irreducible_toricLaurentPoly :
    (∀ m : Fin 2 → ℤ,
      m ∈ collinearSegmentSupport ↔ intCastVec m ∈ newtonPolygonHull collinearSegmentSupport) ∧
    interior (newtonPolygonHull collinearSegmentSupport) = ∅ ∧
    ∀ c : collinearSegmentSupport → ℂ, c ⟨![0, 0], by simp [collinearSegmentSupport]⟩ ≠ 0 →
      c ⟨![0, 2], by simp [collinearSegmentSupport]⟩ ≠ 0 →
      ¬ Irreducible (toricLaurentPoly collinearSegmentSupport c) := by
  have hHull_sub : newtonPolygonHull collinearSegmentSupport ⊆
      {x : Fin 2 → ℝ | x 0 = 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2} := by
    rw [newtonPolygonHull_def]; refine convexHull_min ?_ fun x hx y hy a b ha hb hab ↦ ?_
    · rintro _ ⟨m, hm, rfl⟩
      simp only [collinearSegmentSupport, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_singleton] at hm; rcases hm with rfl | rfl | rfl <;> simp
    · simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
      exact ⟨by rw [hx.1, hy.1]; ring, by nlinarith, by nlinarith⟩
  refine ⟨fun m ↦ ⟨fun hm ↦ subset_newtonPolygonHull _ ⟨m, hm, rfl⟩, fun hm ↦ ?_⟩,
    Set.eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_, fun c hc0 hc2 hirr ↦ ?_⟩
  · obtain ⟨hm0, hm1_ge, hm1_le⟩ := hHull_sub hm
    simp only [intCastVec_apply] at hm0 hm1_ge hm1_le
    have h0 : m 0 = 0 := by exact_mod_cast hm0
    have h1a : 0 ≤ m 1 := by exact_mod_cast hm1_ge
    have h1b : m 1 ≤ 2 := by exact_mod_cast hm1_le
    simp only [collinearSegmentSupport, Finset.mem_insert, Finset.mem_singleton]
    rcases (show m 1 = 0 ∨ m 1 = 1 ∨ m 1 = 2 by omega) with h1 | h1 | h1 <;>
      first | (left; ext i; fin_cases i <;> assumption)
            | (right; left; ext i; fin_cases i <;> assumption)
            | (right; right; ext i; fin_cases i <;> assumption)
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      (mem_interior_iff_mem_nhds.1 (interior_mono hHull_sub hx))
    have hx0 : x 0 = 0 := (hball (Metric.mem_ball_self hε)).1
    have hmem := (hball (show x + ![ε / 2, 0] ∈ Metric.ball x ε by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, pi_norm_lt_iff hε]
      intro i; fin_cases i <;> [simp [abs_of_pos hε, half_lt_self hε]; simp [hε]])).1
    simp only [Pi.add_apply, Matrix.cons_val_zero, hx0, zero_add] at hmem; linarith
  · set c₀ : ℂ := c ⟨![0, 0], by simp [collinearSegmentSupport]⟩
    set c₁ : ℂ := c ⟨![0, 1], by simp [collinearSegmentSupport]⟩
    set c₂ : ℂ := c ⟨![0, 2], by simp [collinearSegmentSupport]⟩
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (c₁ ^ 2 - 4 * c₂ * c₀) (by omega : 0 < 2)
    have h4c : (4 * c₂ : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hc2
    let β₂ : ℂ := (c₁ + s) * (4 * c₂)⁻¹
    have hmid : 2 * c₂ * β₂ + (c₁ - s) * 2⁻¹ = c₁ := by
      dsimp [β₂]; field_simp [h4c]; ring
    have hβ : (c₁ - s) * β₂ = c₀ := by
      dsimp [β₂]; field_simp [h4c]; linear_combination -hs
    let lin (α β : ℂ) : AddMonoidAlgebra ℂ (Fin 2 → ℤ) :=
      AddMonoidAlgebra.single ![0, 1] α + AddMonoidAlgebra.single 0 β
    have hnot_u {α β : ℂ} (hα : α ≠ 0) (hβ0 : β ≠ 0) : ¬ IsUnit (lin α β) := fun hu ↦ by
      obtain ⟨m, a, _, hma⟩ := (isUnit_addMonoidAlgebra_iff_exists_single _).1 hu
      have hc1 : α = if ![0, 1] = m then a else 0 := by
        simpa [lin, Finsupp.single_apply] using congrArg (fun f ↦ f.coeff ![0, 1]) hma
      have hc0' : β = if 0 = m then a else 0 := by
        simpa [lin, Finsupp.single_apply] using congrArg (fun f ↦ f.coeff 0) hma
      by_cases hm1 : ![0, 1] = m
      · subst hm1
        exact hβ0 (by simpa [show (0 : Fin 2 → ℤ) ≠ ![0, 1] from
          fun h ↦ zero_ne_one (congrFun h 1)] using hc0')
      · exact hα (by simpa [hm1] using hc1)
    have hfac : toricLaurentPoly collinearSegmentSupport c =
        lin (2 * c₂) (c₁ - s) * lin 2⁻¹ β₂ := by
      have h11 : (![0, 1] + ![0, 1] : Fin 2 → ℤ) = ![0, 2] := by ext i; fin_cases i <;> simp
      have h00 : (0 : Fin 2 → ℤ) = ![0, 0] := by ext i; fin_cases i <;> simp
      have hexp : lin (2 * c₂) (c₁ - s) * lin 2⁻¹ β₂ = AddMonoidAlgebra.single ![0, 2] c₂ +
          AddMonoidAlgebra.single ![0, 1] c₁ + AddMonoidAlgebra.single ![0, 0] c₀ := by
        dsimp [lin]; rw [add_mul, mul_add, mul_add, AddMonoidAlgebra.single_mul_single,
          AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
          AddMonoidAlgebra.single_mul_single, h11, add_zero, zero_add, zero_add, h00,
          show (2 * c₂) * (2⁻¹ : ℂ) = c₂ by ring, hβ]
        conv_rhs => rw [← hmid, AddMonoidAlgebra.single_add]
        abel
      rw [hexp]; ext m; rw [toricLaurentPoly_coeff]; split_ifs with hm
      · rcases (by simpa [collinearSegmentSupport] using hm :
            m = ![0, 0] ∨ m = ![0, 1] ∨ m = ![0, 2]) with rfl | rfl | rfl <;> simp [c₀, c₁, c₂]
      · have hnem (v : Fin 2 → ℤ) (hv : v ∈ collinearSegmentSupport) : v ≠ m := fun h ↦ hm (h ▸ hv)
        simp [hnem ![0, 2] (by simp [collinearSegmentSupport]),
          hnem ![0, 1] (by simp [collinearSegmentSupport]),
          hnem ![0, 0] (by simp [collinearSegmentSupport])]
    rcases hirr.isUnit_or_isUnit hfac with hu₁ | hu₂
    · exact hnot_u (mul_ne_zero two_ne_zero hc2) (left_ne_zero_of_mul (hβ ▸ hc0)) hu₁
    · exact hnot_u (inv_ne_zero two_ne_zero) (right_ne_zero_of_mul (hβ ▸ hc0)) hu₂
end PaperLib.AlgebraicGeometry
end
