module

public import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.LineBundle
public import PaperLib.AlgebraicGeometry.LineBundle.ProjectiveMorphism.ProjectiveSpace
public import PaperLib.AlgebraicGeometry.Picard.Ample
public import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Dehomogenization

import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.LinearSystem
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.AffineScheme.ComparableCover
import TauCeti.AlgebraicGeometry.AffineScheme.Factorial
import TauCeti.AlgebraicGeometry.AffineScheme.Factorization
import TauCeti.AlgebraicGeometry.AffineScheme.PrimesOver
import TauCeti.AlgebraicGeometry.AffineScheme.PullbackOpen
import TauCeti.AlgebraicGeometry.AffineScheme.RelativeHom
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.Modules.Dual
import TauCeti.CategoryTheory.Monoidal.Rigid.OfClosed

/-!
# Dividing Out Effective Cartier Divisors and Rational Maps to Projective Space

Given a homogeneous polynomial map `F₀, …, Fₙ` of uniform degree `d` on `ℙⁿ_R` and a `Spec R`-scheme
morphism `f : Y ⟶ projectiveSpace R n` whose pullback base locus ideal sheaf `J := I.comap f` is
effective Cartier, dividing out the canonical section of `𝒪_Y(J)` produces a globally generated
line bundle `L_div := K ⊗ J.sheaf` and chart-compatible morphism `Φ : Y ⟶ projectiveSpace R N`.

## Main declarations

* `AlgebraicGeometry.monomialTupleSection`, `AlgebraicGeometry.tupleOfDegree`,
  `AlgebraicGeometry.homogSection`, and
  `AlgebraicGeometry.sectionRatio_homogSection_eq_projectiveSpaceChartHom`: global sections of
  `L.npow d` induced by homogeneous polynomials of degree `d` and their chart formula via
  `TauCeti.dehomogenize`.
* `AlgebraicGeometry.zeroLocusIdealSheaf_comap`,
  `AlgebraicGeometry.sectionRatio_pullbackSectionsLE`: pullback compatibility of zero-locus ideal
  sheaves and section ratios along arbitrary scheme morphisms.
* `AlgebraicGeometry.dividedLineBundle`, `AlgebraicGeometry.dividedSection`,
  `AlgebraicGeometry.dividedLineBundleTensorDivisorIso`,
  `AlgebraicGeometry.zeroLocusIdealSheaf_dividedSection`,
  `AlgebraicGeometry.nonvanishingLocus_dividedSection_inf_compl`,
  `AlgebraicGeometry.sectionRatio_dividedSection`, and
  `AlgebraicGeometry.isGeneratingSectionFamily_dividedSection`: division of global sections by an
  effective Cartier ideal sheaf `J`.
* `AlgebraicGeometry.exists_morphism_projectiveSpace_of_principalization`: end-to-end
  extension of a rational map defined by homogeneous polynomials of uniform degree along a
  principalization morphism `f : Y ⟶ projectiveSpace R n`.

## References

* Juliusz Banecki, *Homotopy properties of regular mappings into real retract rational
  varieties*, arXiv:2505.11203 (2025) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory Opposite TopologicalSpace MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.InvertibleSheaf

namespace AlgebraicGeometry

universe u

/-! ### 1. Homogeneous Polynomial Sections and Dehomogenization -/

section HomogeneousSections

variable {R : Type u} [CommRing R] {n : ℕ}

/-- Monomial tensor-power section of `(L.npow d).obj` associated to an index tuple
`w : Fin d → Fin (n + 1)` and global sections `s : Fin (n + 1) → Γ(L.obj, ⊤)`. -/
noncomputable def monomialTupleSection {X : Scheme.{u}} (L : InvertibleSheaf X)
    (s : Fin (n + 1) → Γ(L.obj, ⊤)) :
    (d : ℕ) → (Fin d → Fin (n + 1)) → Γ((L.npow d).obj, ⊤) :=
  Nat.rec (motive := fun k ↦ (Fin k → Fin (n + 1)) → Γ((L.npow k).obj, ⊤))
    (fun _ ↦ (InvertibleSheaf.trivialObjIsoUnit X).inv.app ⊤ (1 : Γ(X, ⊤)))
    (fun k ih w ↦ tmulSection (L.npow k) L ⊤ (ih (w ∘ Fin.castSucc)) (s (w (Fin.last k))))

/-- Definitional unfolding of `monomialTupleSection`. -/
theorem monomialTupleSection_def {X : Scheme.{u}} (L : InvertibleSheaf X)
    (s : Fin (n + 1) → Γ(L.obj, ⊤)) (d : ℕ) (w : Fin d → Fin (n + 1)) :
    monomialTupleSection L s d w =
      Nat.rec (motive := fun k ↦ (Fin k → Fin (n + 1)) → Γ((L.npow k).obj, ⊤))
        (fun _ ↦ (InvertibleSheaf.trivialObjIsoUnit X).inv.app ⊤ (1 : Γ(X, ⊤)))
        (fun k ih w' ↦ tmulSection (L.npow k) L ⊤ (ih (w' ∘ Fin.castSucc)) (s (w' (Fin.last k))))
        d w := by
  rfl

/-- Degree-zero evaluation of `monomialTupleSection` is the unit section of `L.npow 0`. -/
@[simp]
theorem monomialTupleSection_zero {X : Scheme.{u}} (L : InvertibleSheaf X)
    (s : Fin (n + 1) → Γ(L.obj, ⊤)) (w : Fin 0 → Fin (n + 1)) :
    monomialTupleSection L s 0 w =
      (InvertibleSheaf.trivialObjIsoUnit X).inv.app ⊤ (1 : Γ(X, ⊤)) := by
  rfl

/-- Successor evaluation of `monomialTupleSection` appends `s (w (Fin.last k))` via `tmulSection`.
-/
@[simp]
theorem monomialTupleSection_succ {X : Scheme.{u}} (L : InvertibleSheaf X)
    (s : Fin (n + 1) → Γ(L.obj, ⊤)) (k : ℕ) (w : Fin (k + 1) → Fin (n + 1)) :
    monomialTupleSection L s (k + 1) w =
      tmulSection (L.npow k) L ⊤
        (monomialTupleSection L s k (w ∘ Fin.castSucc)) (s (w (Fin.last k))) := by
  rfl

/-- An open contained in `L.obj.nonvanishingLocus s` is contained in the nonvanishing locus of
`L.npowSection k ⊤ s` for every `k : ℕ`. -/
theorem le_nonvanishingLocus_npowSection {X : Scheme.{u}} (L : InvertibleSheaf X)
    (s : Γ(L.obj, ⊤)) {U : X.Opens} (hU : U ≤ L.obj.nonvanishingLocus s) (k : ℕ) :
    U ≤ (L.npow k).obj.nonvanishingLocus (L.npowSection k ⊤ s) := by
  cases k with
  | zero =>
    rw [L.nonvanishingLocus_npowSection_zero ⊤ s]
    exact le_top
  | succ m =>
    rw [L.nonvanishingLocus_npowSection_of_pos (Nat.succ_pos m) ⊤ s]
    exact hU

/-- Multiplicativity of `sectionRatio` under `tmulSection` for `L.npow (k + 1)`. -/
theorem sectionRatio_npow_tmulSection {X : Scheme.{u}} (L : InvertibleSheaf X)
    (s : Γ(L.obj, ⊤)) {k : ℕ} (u₁ : Γ((L.npow k).obj, ⊤)) (u₂ : Γ(L.obj, ⊤))
    {U : X.Opens} (hU : U ≤ L.obj.nonvanishingLocus s)
    (hUk : U ≤ (L.npow k).obj.nonvanishingLocus (L.npowSection k ⊤ s))
    (hUk1 : U ≤ (L.npow (k + 1)).obj.nonvanishingLocus (L.npowSection (k + 1) ⊤ s)) :
    X.presheaf.map (homOfLE hUk1).op
        ((L.npow (k + 1)).sectionRatio (fun x ↦ x) (L.npowSection (k + 1) ⊤ s)
          (tmulSection (L.npow k) L ⊤ u₁ u₂)) =
      X.presheaf.map (homOfLE hUk).op
          ((L.npow k).sectionRatio (fun x ↦ x) (L.npowSection k ⊤ s) u₁) *
        X.presheaf.map (homOfLE hU).op (L.sectionRatio (fun x ↦ x) s u₂) := by
  refine ((InvertibleSheaf.eq_map_sectionRatio_iff (L.npow (k + 1)) (fun x ↦ x) _ _ hUk1
    _).mpr ?_).symm
  have hsmul :
      (X.presheaf.map (homOfLE hUk).op
          ((L.npow k).sectionRatio (fun x ↦ x) (L.npowSection k ⊤ s) u₁) *
        X.presheaf.map (homOfLE hU).op (L.sectionRatio (fun x ↦ x) s u₂)) •
        ((L.npow k).tensorProduct L).obj.presheaf.map U.leTop.op
          (tmulSection (L.npow k) L ⊤ (L.npowSection k ⊤ s) s) =
      ((L.npow k).tensorProduct L).obj.presheaf.map U.leTop.op
        (tmulSection (L.npow k) L ⊤ u₁ u₂) := by
    rw [map_tmulSection, map_tmulSection, mul_smul, ← tmulSection_smul_right,
      InvertibleSheaf.map_sectionRatio_smul L (fun x ↦ x) s u₂ hU, ← tmulSection_smul_left,
      InvertibleSheaf.map_sectionRatio_smul (L.npow k) (fun x ↦ x) _ u₁ hUk]
  rw [L.npowSection_succ k ⊤ s]
  exact hsmul

/-- Section ratio of `monomialTupleSection L s d w` against `L.npowSection d ⊤ (s i)` factors as
the product of `L.sectionRatio (fun x ↦ x) (s i) (s (w r))`. -/
theorem sectionRatio_monomialTupleSection {X : Scheme.{u}} (L : InvertibleSheaf X)
    (s : Fin (n + 1) → Γ(L.obj, ⊤)) (i : Fin (n + 1)) (d : ℕ) (w : Fin d → Fin (n + 1))
    {U : X.Opens} (hU : U ≤ L.obj.nonvanishingLocus (s i))
    (hUd : U ≤ (L.npow d).obj.nonvanishingLocus (L.npowSection d ⊤ (s i))) :
    X.presheaf.map (homOfLE hUd).op
        ((L.npow d).sectionRatio (fun x ↦ x) (L.npowSection d ⊤ (s i))
          (monomialTupleSection L s d w)) =
      ∏ r : Fin d, X.presheaf.map (homOfLE hU).op
        (L.sectionRatio (fun x ↦ x) (s i) (s (w r))) := by
  induction d with
  | zero =>
    simp only [Fin.prod_univ_zero]
    have heq : monomialTupleSection L s 0 w = L.npowSection 0 ⊤ (s i) := by
      rw [monomialTupleSection_zero, L.npowSection_zero]
    rw [heq, InvertibleSheaf.sectionRatio_self, map_one]
  | succ k ih =>
    have hUk : U ≤ (L.npow k).obj.nonvanishingLocus (L.npowSection k ⊤ (s i)) :=
      le_nonvanishingLocus_npowSection L (s i) hU k
    rw [monomialTupleSection_succ, sectionRatio_npow_tmulSection L (s i) _ _ hU hUk hUd,
      ih (w ∘ Fin.castSucc) hUk, Fin.prod_univ_castSucc]
    rfl

private lemma list_flatMap_replicate_length (m : Fin (n + 1) →₀ ℕ) :
    ((List.finRange (n + 1)).flatMap fun j ↦ List.replicate (m j) j).length =
      m.sum (fun _ k ↦ k) := by
  rw [List.length_flatMap]
  simp only [List.length_replicate, ← List.ofFn_eq_map, List.sum_ofFn]
  exact (Finsupp.sum_fintype m (fun _ k ↦ k) (fun _ ↦ rfl)).symm

/-- Deterministic `Fin d → Fin (n + 1)` tuple enumerating each index `j` with multiplicity `m j`
when `m.sum (fun _ k ↦ k) = d`. -/
def tupleOfDegree (m : Fin (n + 1) →₀ ℕ) (d : ℕ) (hm : m.sum (fun _ k ↦ k) = d) :
    Fin d → Fin (n + 1) :=
  fun r ↦
    ((List.finRange (n + 1)).flatMap fun j ↦ List.replicate (m j) j)[r.val]'
      (by rw [list_flatMap_replicate_length, hm]; exact r.isLt)

/-- Definitional unfolding of `tupleOfDegree`. -/
theorem tupleOfDegree_def (m : Fin (n + 1) →₀ ℕ) (d : ℕ) (hm : m.sum (fun _ k ↦ k) = d)
    (r : Fin d) :
    tupleOfDegree m d hm r =
      ((List.finRange (n + 1)).flatMap fun j ↦ List.replicate (m j) j)[r.val]'
        (by rw [list_flatMap_replicate_length, hm]; exact r.isLt) := by
  rfl

private lemma prod_fin_list_get {α M : Type*} [CommMonoid M] (l : List α) (f : α → M) :
    ∏ r : Fin l.length, f l[r.val] = (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    change (∏ r : Fin (t.length + 1), f (a :: t)[r.val]) = _
    rw [Fin.prod_univ_succ, List.map_cons, List.prod_cons]
    simpa only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
      using congrArg (f a * ·) ih

/-- Product along `tupleOfDegree m d hm` equals the monomial product `∏ j, f j ^ m j`. -/
theorem prod_tupleOfDegree {M : Type*} [CommMonoid M] (m : Fin (n + 1) →₀ ℕ) (d : ℕ)
    (hm : m.sum (fun _ k ↦ k) = d) (f : Fin (n + 1) → M) :
    ∏ r : Fin d, f (tupleOfDegree m d hm r) = ∏ j : Fin (n + 1), f j ^ m j := by
  let l := (List.finRange (n + 1)).flatMap fun j ↦ List.replicate (m j) j
  have hl : l.length = d := (list_flatMap_replicate_length m).trans hm
  have h1 : ∏ r : Fin d, f (tupleOfDegree m d hm r) = ∏ r : Fin l.length, f l[r.val] :=
    Fintype.prod_equiv (finCongr hl).symm _ _ fun _ ↦ rfl
  rw [h1, prod_fin_list_get]
  dsimp only [l]
  rw [List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map]
  simp only [Function.comp_def, List.map_replicate, List.prod_replicate,
    ← List.ofFn_eq_map, List.prod_ofFn]

variable (R) in
/-- Global section of `(L.npow d).obj` induced by a polynomial `F : MvPolynomial (Fin (n + 1)) R`
of degree `d`, obtained by summing its degree-`d` homogeneous terms. -/
noncomputable def homogSection {X : Scheme.{u}} [X.Over (Spec (.of R))] (L : InvertibleSheaf X)
    (s : Fin (n + 1) → Γ(L.obj, ⊤)) (d : ℕ) (F : MvPolynomial (Fin (n + 1)) R) :
    Γ((L.npow d).obj, ⊤) :=
  ∑ m ∈ F.support,
    if hm : m.sum (fun _ k ↦ k) = d then
      ((X.baseRingToStructurePresheaf R).app (op ⊤) (F.coeff m)) •
        monomialTupleSection L s d (tupleOfDegree m d hm)
    else 0

/-- Definitional unfolding of `homogSection`. -/
theorem homogSection_def {X : Scheme.{u}} [X.Over (Spec (.of R))] (L : InvertibleSheaf X)
    (s : Fin (n + 1) → Γ(L.obj, ⊤)) (d : ℕ) (F : MvPolynomial (Fin (n + 1)) R) :
    homogSection R L s d F =
      ∑ m ∈ F.support,
        if hm : m.sum (fun _ k ↦ k) = d then
          ((X.baseRingToStructurePresheaf R).app (op ⊤) (F.coeff m)) •
            monomialTupleSection L s d (tupleOfDegree m d hm)
        else 0 := by
  rfl

private lemma sectionRatio_zero_num {X : Scheme.{u}} (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) :
    L.sectionRatio (fun x ↦ x) s 0 = 0 := by
  have h := ((InvertibleSheaf.eq_map_sectionRatio_iff L (fun x ↦ x) s 0 le_rfl 0).mpr
    (by rw [zero_smul, map_zero])).symm
  simpa using h

private lemma sectionRatio_sum_num {X : Scheme.{u}} {α : Type*} (t : Finset α)
    (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) (g : α → Γ(L.obj, ⊤)) :
    L.sectionRatio (fun x ↦ x) s (∑ a ∈ t, g a) =
      ∑ a ∈ t, L.sectionRatio (fun x ↦ x) s (g a) := by
  classical
  induction t using Finset.induction with
  | empty => simp [sectionRatio_zero_num]
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, InvertibleSheaf.sectionRatio_add, ih]

private lemma sectionRatio_smul_top_num {X : Scheme.{u}} (L : InvertibleSheaf X)
    (s u : Γ(L.obj, ⊤)) (c : Γ(X, ⊤)) {U : X.Opens} (hU : U ≤ L.obj.nonvanishingLocus s) :
    X.presheaf.map (homOfLE hU).op (L.sectionRatio (fun x ↦ x) s (c • u)) =
      X.presheaf.map U.leTop.op c *
        X.presheaf.map (homOfLE hU).op (L.sectionRatio (fun x ↦ x) s u) := by
  refine ((InvertibleSheaf.eq_map_sectionRatio_iff L (fun x ↦ x) s (c • u) hU _).mpr ?_).symm
  rw [mul_smul, InvertibleSheaf.map_sectionRatio_smul L (fun x ↦ x) s u hU,
    ← Scheme.Modules.map_smul]

/-- For a homogeneous polynomial `F` of degree `d`, the section ratio of `homogSection R L s d F`
against `L.npowSection d ⊤ (s i)` on `L.obj.nonvanishingLocus (s i)` equals
`L.projectiveSpaceChartHom R s i (TauCeti.dehomogenize i F)`. -/
theorem sectionRatio_homogSection_eq_projectiveSpaceChartHom {X : Scheme.{u}}
    [X.Over (Spec (.of R))] (L : InvertibleSheaf X) (s : Fin (n + 1) → Γ(L.obj, ⊤))
    (i : Fin (n + 1)) (d : ℕ) (F : MvPolynomial (Fin (n + 1)) R)
    (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R d)
    (hUd : L.obj.nonvanishingLocus (s i) ≤
      (L.npow d).obj.nonvanishingLocus (L.npowSection d ⊤ (s i))) :
    X.presheaf.map (homOfLE hUd).op
        ((L.npow d).sectionRatio (fun x ↦ x) (L.npowSection d ⊤ (s i))
          (homogSection R L s d F)) =
      L.projectiveSpaceChartHom R s i (TauCeti.dehomogenize i F) := by
  let U := L.obj.nonvanishingLocus (s i)
  let _ : Algebra R Γ(X, U) := ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
  have haeval : L.projectiveSpaceChartHom R s i (TauCeti.dehomogenize i F) =
      MvPolynomial.aeval (fun k : Fin (n + 1) ↦ L.sectionRatio (fun x ↦ x) (s i) (s k)) F := by
    rw [InvertibleSheaf.projectiveSpaceChartHom_def]
    change MvPolynomial.aeval
        (fun j : Fin n ↦ L.sectionRatio (fun x ↦ x) (s i) (s (i.succAbove j)))
        (TauCeti.dehomogenize i F) = _
    rw [TauCeti.aeval_dehomogenize]
    congr 2
    funext k
    rcases eq_or_ne k i with rfl | hki
    · rw [Fin.insertNth_apply_same, InvertibleSheaf.sectionRatio_self]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hki
      rw [Fin.insertNth_apply_succAbove]
  rw [haeval, homogSection_def, sectionRatio_sum_num, map_sum]
  conv_rhs => rw [F.as_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm_supp ↦ ?_
  have hm_deg : m.sum (fun _ k ↦ k) = d := by
    simpa [Finsupp.weight_apply] using
      (MvPolynomial.mem_homogeneousSubmodule d F).mp hF (MvPolynomial.mem_support_iff.mp hm_supp)
  rw [dite_eq_left hm_deg, sectionRatio_smul_top_num,
    sectionRatio_monomialTupleSection L s i d _ le_rfl hUd]
  simp only [homOfLE_refl, op_id, X.presheaf.map_id, ConcreteCategory.id_apply]
  rw [prod_tupleOfDegree (f := fun k ↦ L.sectionRatio (fun x ↦ x) (s i) (s k)),
    MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  have hnat : X.presheaf.map U.leTop.op ((X.baseRingToStructurePresheaf R).app (op ⊤) (F.coeff m)) =
      (X.baseRingToStructurePresheaf R).app (op U) (F.coeff m) :=
    (ConcreteCategory.congr_hom ((X.baseRingToStructurePresheaf R).naturality U.leTop.op)
      (F.coeff m)).symm
  rw [hnat]
  rfl

end HomogeneousSections

/-! ### 2. Pullback Compatibility of Zero-Locus Ideal Sheaves and Section Ratios -/

section PullbackCompatibility

private lemma map_pullbackSectionsLE_top {X Y : Scheme.{u}} (f : Y ⟶ X) (K : InvertibleSheaf X)
    {U : X.Opens} {W : Y.Opens} (hW : W ≤ f ⁻¹ᵁ U) (w : Γ(K.obj, ⊤)) :
    ((InvertibleSheaf.pullback f).obj K).obj.presheaf.map W.leTop.op
        (f.pullbackSectionsLE K.obj ⊤ ⊤ f.preimage_top.ge w) =
      f.pullbackSectionsLE K.obj U W hW (K.obj.presheaf.map U.leTop.op w) := by
  rw [Scheme.Hom.pullbackSectionsLE_map f K.obj ⊤ W (le_top.trans f.preimage_top.ge) U.leTop hW w]
  change ((Scheme.Modules.pullback f).obj K.obj).presheaf.map W.leTop.op
      (f.pullbackSectionsLE K.obj ⊤ ⊤ f.preimage_top.ge w) = _
  rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSectionsLE_apply,
    ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
  congr 2

/-- Pulling back global sections along `f : Y ⟶ X` commutes with `sectionRatio`. -/
theorem sectionRatio_pullbackSectionsLE {X Y : Scheme.{u}} (f : Y ⟶ X) (K : InvertibleSheaf X)
    (u v : Γ(K.obj, ⊤)) {W : Y.Opens} (hW : W ≤ f ⁻¹ᵁ K.obj.nonvanishingLocus u)
    (hW' : W ≤ ((InvertibleSheaf.pullback f).obj K).obj.nonvanishingLocus
      (f.pullbackSectionsLE K.obj ⊤ ⊤ f.preimage_top.ge u)) :
    Y.presheaf.map (homOfLE hW').op
        (((InvertibleSheaf.pullback f).obj K).sectionRatio (fun x ↦ x)
          (f.pullbackSectionsLE K.obj ⊤ ⊤ f.preimage_top.ge u)
          (f.pullbackSectionsLE K.obj ⊤ ⊤ f.preimage_top.ge v)) =
      f.appLE (K.obj.nonvanishingLocus u) W hW (K.sectionRatio (fun x ↦ x) u v) := by
  refine ((InvertibleSheaf.eq_map_sectionRatio_iff ((InvertibleSheaf.pullback f).obj K)
    (fun x ↦ x) _ _ hW' _).mpr ?_).symm
  rw [map_pullbackSectionsLE_top f K hW u, map_pullbackSectionsLE_top f K hW v]
  have hsmul : f.appLE (K.obj.nonvanishingLocus u) W hW (K.sectionRatio (fun x ↦ x) u v) •
      f.pullbackSectionsLE K.obj (K.obj.nonvanishingLocus u) W hW
        (K.obj.presheaf.map (K.obj.nonvanishingLocus u).leTop.op u) =
      f.pullbackSectionsLE K.obj (K.obj.nonvanishingLocus u) W hW
        (K.obj.presheaf.map (K.obj.nonvanishingLocus u).leTop.op v) := by
    rw [← (f.pullbackSectionsLE K.obj (K.obj.nonvanishingLocus u) W hW).map_smulₛₗ]
    congr 1
    simpa using InvertibleSheaf.map_sectionRatio_smul K (fun x ↦ x) u v le_rfl
  exact hsmul

/-- Pulling back an ideal sheaf of a global section agrees with the zero-locus ideal sheaf of the
pulled-back global section. -/
theorem zeroLocusIdealSheaf_comap {X Y : Scheme.{u}} (f : Y ⟶ X) (K : InvertibleSheaf X)
    (u : Γ(K.obj, ⊤)) :
    (K.zeroLocusIdealSheaf u).comap f =
      ((InvertibleSheaf.pullback f).obj K).zeroLocusIdealSheaf
        (f.pullbackSectionsLE K.obj ⊤ ⊤ f.preimage_top.ge u) := by
  let K' := (InvertibleSheaf.pullback f).obj K
  let u' := f.pullbackSectionsLE K.obj ⊤ ⊤ f.preimage_top.ge u
  have hchart (y : Y) : ∃ W : Y.affineOpens, y ∈ W.val ∧
      ((K.zeroLocusIdealSheaf u).comap f).ideal W = (K'.zeroLocusIdealSheaf u').ideal W := by
    obtain ⟨V, t, hxV⟩ := Scheme.Modules.exists_mem_trivialization K.obj (f.base y)
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hxV V.isOpen
    let U' : X.affineOpens := ⟨U, hU⟩
    obtain ⟨V', t', hyV'⟩ := Scheme.Modules.exists_mem_trivialization K'.obj y
    have hyUV' : y ∈ (f ⁻¹ᵁ U) ⊓ V' := ⟨hxU, hyV'⟩
    obtain ⟨_, ⟨W, hW, rfl⟩, hyW, hWV⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open hyUV' ((f ⁻¹ᵁ U) ⊓ V').isOpen
    let W' : Y.affineOpens := ⟨W, hW⟩
    have hUV' : U ≤ V := hUV
    have hWU : W ≤ f ⁻¹ᵁ U := hWV.trans inf_le_left
    have hWV' : W ≤ V' := hWV.trans inf_le_right
    refine ⟨W', hyW, ?_⟩
    let a : Γ(X, U) := Scheme.Modules.trivializationCoordinate K.obj t (homOfLE hUV')
      (K.obj.presheaf.map U.leTop.op u)
    have hLHS : ((K.zeroLocusIdealSheaf u).comap f).ideal W' =
        Ideal.span {f.appLE U W hWU a} := by
      rw [Scheme.IdealSheafData.ideal_comap_of_le (K.zeroLocusIdealSheaf u) f U' W' hWU,
        K.zeroLocusIdealSheaf_ideal_eq_span t U' hUV' u, Ideal.map_span, Set.image_singleton]
    let eU : Γ(K.obj, U) :=
      K.obj.presheaf.map (homOfLE hUV').op (Scheme.Modules.trivializationGenerator K.obj t)
    have huU : K.obj.presheaf.map U.leTop.op u = a • eU :=
      Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator K.obj t
        (homOfLE hUV') _
    let eW : Γ(K'.obj, W) := f.pullbackSectionsLE K.obj U W hWU eU
    have hu'W : K'.obj.presheaf.map W.leTop.op u' = (f.appLE U W hWU a) • eW := by
      rw [map_pullbackSectionsLE_top f K hWU u, huU]
      exact (f.pullbackSectionsLE K.obj U W hWU).map_smulₛₗ a eU
    let c : Γ(Y, W) := Scheme.Modules.trivializationCoordinate K'.obj t' (homOfLE hWV') eW
    have hc_unit : IsUnit c := by
      have hnonvan_eU : K.obj.nonvanishingLocus eU = U := by
        dsimp only [eU]
        rw [Scheme.Modules.nonvanishingLocus_map,
          Scheme.Modules.nonvanishingLocus_trivializationGenerator, inf_eq_left.mpr hUV']
      have hnonvan_eW : K'.obj.nonvanishingLocus eW = W := by
        dsimp only [eW]
        rw [InvertibleSheaf.nonvanishingLocus_pullbackSectionsLE, hnonvan_eU, inf_eq_left.mpr hWU]
      have hbij := (Scheme.Modules.le_nonvanishingLocus_iff (M := K'.obj) eW (𝟙 W)).mp
        hnonvan_eW.symm.le W (𝟙 W)
      let eW' := K'.obj.presheaf.map (homOfLE hWV').op
        (Scheme.Modules.trivializationGenerator K'.obj t')
      obtain ⟨r, hr⟩ := hbij.2 eW'
      beta_reduce at hr
      rw [Category.comp_id, op_id, K'.obj.presheaf.map_id, ConcreteCategory.id_apply] at hr
      have hrc : r * c = 1 := by
        have hcoord := congrArg
          (Scheme.Modules.trivializationCoordinate K'.obj t' (homOfLE hWV')) hr
        dsimp only [eW'] at hcoord
        rw [LinearEquiv.map_smul,
          Scheme.Modules.trivializationCoordinate_map_trivializationGenerator,
          smul_eq_mul] at hcoord
        exact hcoord
      exact (Units.mkOfMulEqOne c r ((mul_comm c r).trans hrc)).isUnit
    have hRHS : (K'.zeroLocusIdealSheaf u').ideal W' =
        Ideal.span {f.appLE U W hWU a} := by
      rw [K'.zeroLocusIdealSheaf_ideal_eq_span t' W' hWV' u', hu'W, LinearEquiv.map_smul,
        smul_eq_mul, Ideal.span_singleton_mul_right_unit hc_unit]
    exact hLHS.trans hRHS.symm
  choose W hyW hWeq using hchart
  exact Scheme.IdealSheafData.ext_of_iSup_eq_top W
    (eq_top_iff.mpr fun y _ ↦ Opens.mem_iSup.mpr ⟨y, hyW y⟩) hWeq

end PullbackCompatibility

/-! ### 3. Dividing Out an Effective Cartier Ideal Sheaf -/

section EffectiveCartierDivision

variable {Y : Scheme.{u}}

/-- The divided line bundle `K ⊗ I.sheaf` obtained by twisting `K` by an effective Cartier ideal
sheaf `J`. -/
noncomputable def dividedLineBundle (K : InvertibleSheaf Y) {J : Y.IdealSheafData}
    (hJ : J.IsEffectiveCartier) : InvertibleSheaf Y :=
  K.tensorProduct hJ.toInvertibleSheaf

/-- Definitional unfolding of `dividedLineBundle`. -/
theorem dividedLineBundle_def (K : InvertibleSheaf Y) {J : Y.IdealSheafData}
    (hJ : J.IsEffectiveCartier) :
    dividedLineBundle K hJ = K.tensorProduct hJ.toInvertibleSheaf := by
  rfl

/-- If `K.zeroLocusIdealSheaf u ≤ J`, then every section in the image of `K.dualEvaluationHom u`
lies in `J.sections`. -/
theorem mem_sections_of_zeroLocusIdealSheaf_le {K : InvertibleSheaf Y} {J : Y.IdealSheafData}
    {u : Γ(K.obj, ⊤)} (hu : K.zeroLocusIdealSheaf u ≤ J) (U : Y.Opens)
    (α : Γ((InvertibleSheaf.dual K).obj, U)) :
    (K.dualEvaluationHom u).app U α ∈ J.sections U := by
  have h1 : (K.dualEvaluationHom u).app U α ∈ (K.zeroLocusIdealSheaf u).sections U := by
    rw [K.zeroLocusIdealSheaf_def]
    exact Scheme.Modules.Hom.app_mem_imageIdealSheaf_sections _ U α
  have h2 := (K.zeroLocusIdealSheaf u).mem_sections_iff.mp h1
  refine J.mem_sections_iff.mpr ?_
  rw [← Scheme.IdealSheafData.inclusion_subschemeι hu]
  exact (congrArg ((Scheme.IdealSheafData.inclusion hu).app _) h2).trans (map_zero _)

/-- Global section of `dividedLineBundle K hJ` obtained by dividing a section `u ∈ Γ(K.obj, ⊤)`
vanishing along `J` by the canonical section of `hJ.divisorLineBundle`. -/
noncomputable def dividedSection (K : InvertibleSheaf Y) {J : Y.IdealSheafData}
    (hJ : J.IsEffectiveCartier) (u : Γ(K.obj, ⊤)) (hu : K.zeroLocusIdealSheaf u ≤ J) :
    Γ((dividedLineBundle K hJ).obj, ⊤) :=
  let lift : (ihom K.obj).obj (𝟙_ Y.Modules) ⟶ hJ.toInvertibleSheaf.obj :=
    eqToHom K.dual_obj_eq_ihom.symm ≫
      J.sheafLift (K.dualEvaluationHom u) (mem_sections_of_zeroLocusIdealSheaf_le hu) ≫
      eqToHom hJ.toInvertibleSheaf_obj.symm
  let η₀ : 𝟙_ Y.Modules ⟶ (ihom K.obj).obj (𝟙_ Y.Modules) ⊗ K.obj :=
    MonoidalClosed.id K.obj ≫
      (asIso (TauCeti.dualTensorIhom (C := Y.Modules) K.obj)).inv.app K.obj
  let hL_obj : (K.tensorProduct hJ.toInvertibleSheaf).obj = (dividedLineBundle K hJ).obj :=
    congrArg (fun L : InvertibleSheaf Y ↦ L.obj) (dividedLineBundle_def K hJ).symm
  let τ : 𝟙_ Y.Modules ⟶ (dividedLineBundle K hJ).obj :=
    η₀ ≫ (β_ _ K.obj).hom ≫ (K.obj ◁ lift) ≫
      (tensorProductObjIso K hJ.toInvertibleSheaf).inv ≫ eqToHom hL_obj
  (dividedLineBundle K hJ).obj.unitHomEquivTop τ

/-- Definitional unfolding of `dividedSection`. -/
theorem dividedSection_def (K : InvertibleSheaf Y) {J : Y.IdealSheafData}
    (hJ : J.IsEffectiveCartier) (u : Γ(K.obj, ⊤)) (hu : K.zeroLocusIdealSheaf u ≤ J) :
    dividedSection K hJ u hu =
      (dividedLineBundle K hJ).obj.unitHomEquivTop
        ((MonoidalClosed.id K.obj ≫
            (asIso (TauCeti.dualTensorIhom (C := Y.Modules) K.obj)).inv.app K.obj) ≫
          (β_ _ K.obj).hom ≫
          (K.obj ◁ (eqToHom K.dual_obj_eq_ihom.symm ≫
            J.sheafLift (K.dualEvaluationHom u) (mem_sections_of_zeroLocusIdealSheaf_le hu) ≫
            eqToHom hJ.toInvertibleSheaf_obj.symm)) ≫
          (tensorProductObjIso K hJ.toInvertibleSheaf).inv ≫
          eqToHom (congrArg (fun L : InvertibleSheaf Y ↦ L.obj)
            (dividedLineBundle_def K hJ).symm)) := by
  rfl

private noncomputable def dualEvalIso (L : InvertibleSheaf Y) :
    L.obj ⊗ L.dual.obj ≅ 𝟙_ Y.Modules :=
  whiskerLeftIso L.obj (eqToIso L.dual_obj) ≪≫
    (evaluationDualIsoSheaf L : _ ≅ 𝟙_ Y.Modules)

private lemma dualEvalIso_hom (L : InvertibleSheaf Y) :
    (dualEvalIso L).hom =
      L.obj ◁ eqToHom L.dual_obj_eq_ihom ≫ (ihom.ev L.obj).app (𝟙_ Y.Modules) := by
  have hev : (evaluationDualIsoSheaf L : _ ≅ 𝟙_ Y.Modules).hom =
      (ihom.ev L.obj).app (𝟙_ Y.Modules) := by
    rw [evaluationDualIsoSheaf_hom]
    rfl
  calc (dualEvalIso L).hom
      = L.obj ◁ eqToHom L.dual_obj ≫ (evaluationDualIsoSheaf L : _ ≅ 𝟙_ Y.Modules).hom := rfl
    _ = L.obj ◁ eqToHom L.dual_obj ≫ (ihom.ev L.obj).app (𝟙_ Y.Modules) :=
        congrArg (_ ≫ ·) hev
    _ = L.obj ◁ eqToHom L.dual_obj_eq_ihom ≫ (ihom.ev L.obj).app (𝟙_ Y.Modules) := rfl

/-- Canonical monoidal isomorphism
`(dividedLineBundle K hJ).tensorProduct hJ.divisorLineBundle ≅ K`. -/
noncomputable def dividedLineBundleTensorDivisorIso (K : InvertibleSheaf Y)
    {J : Y.IdealSheafData} (hJ : J.IsEffectiveCartier) :
    (dividedLineBundle K hJ).tensorProduct hJ.divisorLineBundle ≅ K :=
  let hL_obj : (dividedLineBundle K hJ).obj = (K.tensorProduct hJ.toInvertibleSheaf).obj :=
    congrArg (fun L : InvertibleSheaf Y ↦ L.obj) (dividedLineBundle_def K hJ)
  let hdiv_dual : hJ.divisorLineBundle.obj = hJ.toInvertibleSheaf.dual.obj :=
    congrArg (fun L : InvertibleSheaf Y ↦ L.obj) hJ.divisorLineBundle_def
  let evIso : hJ.toInvertibleSheaf.obj ⊗ hJ.divisorLineBundle.obj ≅ 𝟙_ Y.Modules :=
    whiskerLeftIso hJ.toInvertibleSheaf.obj (eqToIso hdiv_dual) ≪≫
      dualEvalIso hJ.toInvertibleSheaf
  ObjectProperty.isoMk (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y)
    (tensorProductObjIso (dividedLineBundle K hJ) hJ.divisorLineBundle ≪≫
      whiskerRightIso (eqToIso hL_obj) hJ.divisorLineBundle.obj ≪≫
      whiskerRightIso (tensorProductObjIso K hJ.toInvertibleSheaf) hJ.divisorLineBundle.obj ≪≫
      α_ K.obj hJ.toInvertibleSheaf.obj hJ.divisorLineBundle.obj ≪≫
      whiskerLeftIso K.obj evIso ≪≫
      ρ_ K.obj)

/-- Definitional unfolding of the underlying module morphism of
`dividedLineBundleTensorDivisorIso`. -/
theorem dividedLineBundleTensorDivisorIso_hom (K : InvertibleSheaf Y)
    {J : Y.IdealSheafData} (hJ : J.IsEffectiveCartier) :
    (dividedLineBundleTensorDivisorIso K hJ).hom.hom =
      (tensorProductObjIso (dividedLineBundle K hJ) hJ.divisorLineBundle).hom ≫
        eqToHom (congrArg (fun L : InvertibleSheaf Y ↦ L.obj) (dividedLineBundle_def K hJ)) ▷
          hJ.divisorLineBundle.obj ≫
        (tensorProductObjIso K hJ.toInvertibleSheaf).hom ▷ hJ.divisorLineBundle.obj ≫
        (α_ K.obj hJ.toInvertibleSheaf.obj hJ.divisorLineBundle.obj).hom ≫
        K.obj ◁ ((hJ.toInvertibleSheaf.obj ◁ eqToHom
          ((congrArg (fun L : InvertibleSheaf Y ↦ L.obj) hJ.divisorLineBundle_def).trans
            (InvertibleSheaf.dual_obj_eq_ihom hJ.toInvertibleSheaf))) ≫
          (ihom.ev hJ.toInvertibleSheaf.obj).app (𝟙_ Y.Modules)) ≫
        (ρ_ K.obj).hom := by
  dsimp only [dividedLineBundleTensorDivisorIso, ObjectProperty.isoMk, ObjectProperty.homMk]
  rw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom,
    whiskerRightIso_hom, whiskerRightIso_hom, whiskerLeftIso_hom, eqToIso.hom]
  congr 4
  rw [Iso.trans_hom, whiskerLeftIso_hom, eqToIso.hom, dualEvalIso_hom,
    ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, eqToHom_trans]

private lemma unitHomEquivTop_tmulSection (L₁ L₂ : InvertibleSheaf Y)
    (α : 𝟙_ Y.Modules ⟶ L₁.obj) (β : 𝟙_ Y.Modules ⟶ L₂.obj) :
    tmulSection L₁ L₂ ⊤ (L₁.obj.unitHomEquivTop α) (L₂.obj.unitHomEquivTop β) =
      (L₁.tensorProduct L₂).obj.unitHomEquivTop
        (((λ_ (𝟙_ Y.Modules)).inv ≫ (α ⊗ₘ β) ≫ (tensorProductObjIso L₁ L₂).inv :
          𝟙_ Y.Modules ⟶ (L₁.tensorProduct L₂).obj)) := by
  let F := Scheme.Modules.sectionsFunctor (X := Y) ⊤
  let e1 : F.obj (𝟙_ Y.Modules) := Functor.LaxMonoidal.ε F (1 : Γ(Y, ⊤))
  have he1 : e1 = (1 : Y.ringCatSheaf.obj.obj (op ⊤)) := by
    change Functor.LaxMonoidal.ε F (1 : Γ(Y, ⊤)) = (1 : Γ(Y, ⊤))
    rw [Scheme.Modules.sectionsFunctor_ε]
    rfl
  have hlu : (λ_ (F.obj (𝟙_ Y.Modules))).hom ((1 : Γ(Y, ⊤)) ⊗ₜ[Γ(Y, ⊤)] e1) = e1 :=
    (ModuleCat.MonoidalCategory.leftUnitor_hom_apply (1 : Γ(Y, ⊤)) e1).trans (one_smul _ e1)
  have happ := ConcreteCategory.congr_hom (Functor.LaxMonoidal.left_unitality F (𝟙_ Y.Modules))
    ((1 : Γ(Y, ⊤)) ⊗ₜ[Γ(Y, ⊤)] e1)
  have hrhs : (Functor.LaxMonoidal.ε F ▷ F.obj (𝟙_ Y.Modules) ≫
      Functor.LaxMonoidal.μ F (𝟙_ Y.Modules) (𝟙_ Y.Modules) ≫ F.map (λ_ (𝟙_ Y.Modules)).hom)
      ((1 : Γ(Y, ⊤)) ⊗ₜ[Γ(Y, ⊤)] e1) =
      F.map (λ_ (𝟙_ Y.Modules)).hom
        (Functor.LaxMonoidal.μ F (𝟙_ Y.Modules) (𝟙_ Y.Modules) (e1 ⊗ₜ e1)) := by
    change F.map (λ_ (𝟙_ Y.Modules)).hom
      (Functor.LaxMonoidal.μ F (𝟙_ Y.Modules) (𝟙_ Y.Modules)
        ((Functor.LaxMonoidal.ε F ▷ F.obj (𝟙_ Y.Modules)) ((1 : Γ(Y, ⊤)) ⊗ₜ[Γ(Y, ⊤)] e1))) = _
    congr 2
  have ht : e1 = F.map (λ_ (𝟙_ Y.Modules)).hom
      (Functor.LaxMonoidal.μ F (𝟙_ Y.Modules) (𝟙_ Y.Modules) (e1 ⊗ₜ e1)) :=
    hlu.symm.trans (happ.trans hrhs)
  have hcomp := ConcreteCategory.congr_hom
    (show F.map (λ_ (𝟙_ Y.Modules)).hom ≫ F.map (λ_ (𝟙_ Y.Modules)).inv =
        𝟙 (F.obj (𝟙_ Y.Modules ⊗ 𝟙_ Y.Modules)) by
      rw [← F.map_comp, Iso.hom_inv_id, F.map_id])
    (Functor.LaxMonoidal.μ F (𝟙_ Y.Modules) (𝟙_ Y.Modules) (e1 ⊗ₜ e1))
  have hμ_inv : Functor.LaxMonoidal.μ F (𝟙_ Y.Modules) (𝟙_ Y.Modules) (e1 ⊗ₜ e1) =
      F.map (λ_ (𝟙_ Y.Modules)).inv e1 :=
    ((congrArg (F.map (λ_ (𝟙_ Y.Modules)).inv) ht).trans hcomp).symm
  have h1 : L₁.obj.unitHomEquivTop α = F.map α e1 := by
    rw [Scheme.Modules.unitHomEquivTop_apply L₁.obj α, Scheme.Modules.sectionsFunctor_map, he1]
    rfl
  have h2 : L₂.obj.unitHomEquivTop β = F.map β e1 := by
    rw [Scheme.Modules.unitHomEquivTop_apply L₂.obj β, Scheme.Modules.sectionsFunctor_map, he1]
    rfl
  have hnat := ConcreteCategory.congr_hom (Functor.LaxMonoidal.μ_natural F α β) (e1 ⊗ₜ e1)
  have htm : F.map α e1 ⊗ₜ[Γ(Y, ⊤)] F.map β e1 = (F.map α ⊗ₘ F.map β) (e1 ⊗ₜ e1) := rfl
  have hμ : Functor.LaxMonoidal.μ F L₁.obj L₂.obj ((F.map α ⊗ₘ F.map β) (e1 ⊗ₜ e1)) =
      F.map ((λ_ (𝟙_ Y.Modules)).inv ≫ (α ⊗ₘ β)) e1 := by
    rw [← ConcreteCategory.comp_apply, hnat, ConcreteCategory.comp_apply, hμ_inv,
      ← ConcreteCategory.comp_apply, ← F.map_comp]
  rw [tmulSection_def, h1, h2, htm]
  change ((L₁.tensorProductObjIso L₂).inv.app ⊤)
      (Functor.LaxMonoidal.μ F L₁.obj L₂.obj ((F.map α ⊗ₘ F.map β) (e1 ⊗ₜ e1))) = _
  rw [hμ]
  change (F.map (tensorProductObjIso L₁ L₂).inv)
      (F.map ((λ_ (𝟙_ Y.Modules)).inv ≫ (α ⊗ₘ β)) e1) = _
  rw [← ConcreteCategory.comp_apply, ← F.map_comp, Category.assoc]
  let g : 𝟙_ Y.Modules ⟶ (L₁.tensorProduct L₂).obj :=
    (λ_ (𝟙_ Y.Modules)).inv ≫ (α ⊗ₘ β) ≫ (tensorProductObjIso L₁ L₂).inv
  have h3 : (L₁.tensorProduct L₂).obj.unitHomEquivTop g = F.map g e1 := by
    rw [Scheme.Modules.unitHomEquivTop_apply (L₁.tensorProduct L₂).obj g,
      Scheme.Modules.sectionsFunctor_map, he1]
    rfl
  exact h3.symm

private lemma eval_canonical_eq_ι (M₁ M₂ : Y.Modules) (hM : M₁ = M₂)
    (D : Y.Modules) (hD_ihom₁ : D = (ihom M₁).obj (𝟙_ Y.Modules))
    (hD_ihom₂ : D = (ihom M₂).obj (𝟙_ Y.Modules))
    (ι : M₂ ⟶ 𝟙_ Y.Modules) (σ : 𝟙_ Y.Modules ⟶ D)
    (hσ : σ ≫ eqToHom hD_ihom₂ = curry ((ρ_ M₂).hom ≫ ι)) :
    (ρ_ M₁).inv ≫ M₁ ◁ σ ≫ (M₁ ◁ eqToHom hD_ihom₁) ≫
      (ihom.ev M₁).app (𝟙_ Y.Modules) = eqToHom hM ≫ ι := by
  subst hM; subst hD_ihom₁
  have hD : hD_ihom₂ = rfl := rfl
  rw [hD, eqToHom_refl, Category.comp_id] at hσ
  simp only [eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.id_comp, hσ,
    ← MonoidalClosed.uncurry_eq, uncurry_curry, Iso.inv_hom_id_assoc]

/-- Multiplying `dividedSection K hJ u hu` with `hJ.canonicalSection` and applying
`dividedLineBundleTensorDivisorIso` recovers `u`. -/
@[simp]
theorem dividedLineBundleTensorDivisorIso_hom_app_tmulSection (K : InvertibleSheaf Y)
    {J : Y.IdealSheafData} (hJ : J.IsEffectiveCartier) (u : Γ(K.obj, ⊤))
    (hu : K.zeroLocusIdealSheaf u ≤ J) :
    (dividedLineBundleTensorDivisorIso K hJ).hom.hom.app ⊤
      (tmulSection (dividedLineBundle K hJ) hJ.divisorLineBundle ⊤
        (dividedSection K hJ u hu) hJ.canonicalSection) = u := by
  let L_div := dividedLineBundle K hJ
  let D := hJ.divisorLineBundle
  let Φ := dividedLineBundleTensorDivisorIso K hJ
  let η₀ : 𝟙_ Y.Modules ⟶ (ihom K.obj).obj (𝟙_ Y.Modules) ⊗ K.obj :=
    MonoidalClosed.id K.obj ≫
      (asIso (TauCeti.dualTensorIhom (C := Y.Modules) K.obj)).inv.app K.obj
  let ℓ : (ihom K.obj).obj (𝟙_ Y.Modules) ⟶ hJ.toInvertibleSheaf.obj :=
    eqToHom K.dual_obj_eq_ihom.symm ≫
      J.sheafLift (K.dualEvaluationHom u) (mem_sections_of_zeroLocusIdealSheaf_le hu) ≫
      eqToHom hJ.toInvertibleSheaf_obj.symm
  let hL_obj : (K.tensorProduct hJ.toInvertibleSheaf).obj = L_div.obj :=
    congrArg (fun L : InvertibleSheaf Y ↦ L.obj) (dividedLineBundle_def K hJ).symm
  let τ : 𝟙_ Y.Modules ⟶ L_div.obj :=
    η₀ ≫ (β_ _ K.obj).hom ≫ (K.obj ◁ ℓ) ≫
      (tensorProductObjIso K hJ.toInvertibleSheaf).inv ≫ eqToHom hL_obj
  let σ : 𝟙_ Y.Modules ⟶ D.obj := D.obj.unitHomEquivTop.symm hJ.canonicalSection
  have hdiv : dividedSection K hJ u hu = L_div.obj.unitHomEquivTop τ := rfl
  have hcan : hJ.canonicalSection = D.obj.unitHomEquivTop σ := (Equiv.apply_symm_apply _ _).symm
  let f : 𝟙_ Y.Modules ⟶ (L_div.tensorProduct D).obj :=
    (λ_ (𝟙_ Y.Modules)).inv ≫ (τ ⊗ₘ σ) ≫ (tensorProductObjIso L_div D).inv
  have hcomp_eq : Φ.hom.hom.app ⊤ ((L_div.tensorProduct D).obj.unitHomEquivTop f) =
      K.obj.unitHomEquivTop (f ≫ Φ.hom.hom) :=
    (Scheme.Modules.unitHomEquivTop_comp (M := (L_div.tensorProduct D).obj) (N := K.obj)
      f Φ.hom.hom).symm
  rw [hdiv, hcan, unitHomEquivTop_tmulSection]
  change Φ.hom.hom.app ⊤ ((L_div.tensorProduct D).obj.unitHomEquivTop f) = u
  rw [hcomp_eq]
  let ι : J.sheaf ⟶ 𝟙_ Y.Modules := J.sheafι
  have hσ : σ ≫ eqToHom hJ.divisorLineBundle_obj_eq_ihom =
      curry ((ρ_ J.sheaf).hom ≫ ι) := by
    have h0 : σ = curry ((ρ_ J.sheaf).hom ≫ ι) ≫
        eqToHom hJ.divisorLineBundle_obj_eq_ihom.symm := hJ.unitHomEquivTop_symm_canonicalSection
    rw [h0, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  let u_hom : 𝟙_ Y.Modules ⟶ K.obj := K.obj.unitHomEquivTop.symm u
  have hcomp : f ≫ Φ.hom.hom = u_hom := by
    dsimp only [f, Φ, L_div, D]
    rw [dividedLineBundleTensorDivisorIso_hom]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    have hτ : ((τ ⊗ₘ σ) ≫ eqToHom hL_obj.symm ▷ hJ.divisorLineBundle.obj) ≫
        (tensorProductObjIso K hJ.toInvertibleSheaf).hom ▷ hJ.divisorLineBundle.obj =
        ((η₀ ≫ (β_ _ K.obj).hom ≫ (K.obj ◁ ℓ)) ⊗ₘ σ) := by
      rw [tensorHom_comp_whiskerRight, tensorHom_comp_whiskerRight]
      congr 1
      dsimp only [τ]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        Iso.inv_hom_id, Category.comp_id]
    rw [← Category.assoc (τ ⊗ₘ σ), ← Category.assoc ((τ ⊗ₘ σ) ≫ _), hτ]
    have hmid : (η₀ ≫ (β_ _ K.obj).hom ≫ (K.obj ◁ ℓ)) ⊗ₘ σ =
        ((η₀ ≫ (β_ _ K.obj).hom ≫ (K.obj ◁ ℓ)) ▷ (𝟙_ Y.Modules)) ≫
          ((K.obj ⊗ hJ.toInvertibleSheaf.obj) ◁ σ) := by
      rw [tensorHom_def]
    rw [hmid, ← Category.assoc (λ_ (𝟙_ Y.Modules)).inv,
      show (λ_ (𝟙_ Y.Modules)).inv = (ρ_ (𝟙_ Y.Modules)).inv from unitors_inv_equal,
      ← Category.assoc (ρ_ _).inv, ← rightUnitor_inv_naturality,
      Category.assoc _ (ρ_ _).inv]
    have htri : ((ρ_ (K.obj ⊗ hJ.toInvertibleSheaf.obj)).inv ≫
        (K.obj ⊗ hJ.toInvertibleSheaf.obj) ◁ σ) ≫
        (α_ K.obj hJ.toInvertibleSheaf.obj D.obj).hom =
        K.obj ◁ ((ρ_ hJ.toInvertibleSheaf.obj).inv ≫ (hJ.toInvertibleSheaf.obj ◁ σ)) := by
      rw [Category.assoc, associator_naturality_right, ← Category.assoc,
        MonoidalCategory.whiskerLeft_comp]
      congr 1
      monoidal
    rw [Category.assoc, ← Category.assoc _ (α_ _ _ _).hom, htri]
    have hD_ihom₁ : D.obj = (ihom hJ.toInvertibleSheaf.obj).obj (𝟙_ Y.Modules) :=
      (congrArg (fun L : InvertibleSheaf Y ↦ L.obj) hJ.divisorLineBundle_def).trans
        (InvertibleSheaf.dual_obj_eq_ihom hJ.toInvertibleSheaf)
    have hev_raw := eval_canonical_eq_ι hJ.toInvertibleSheaf.obj J.sheaf hJ.toInvertibleSheaf_obj
      D.obj hD_ihom₁ hJ.divisorLineBundle_obj_eq_ihom ι σ hσ
    have hev : K.obj ◁ ((ρ_ hJ.toInvertibleSheaf.obj).inv ≫ (hJ.toInvertibleSheaf.obj ◁ σ)) ≫
        K.obj ◁ ((hJ.toInvertibleSheaf.obj ◁ eqToHom hD_ihom₁) ≫
          (ihom.ev hJ.toInvertibleSheaf.obj).app (𝟙_ Y.Modules)) =
        K.obj ◁ (eqToHom hJ.toInvertibleSheaf_obj ≫ ι) := by
      rw [← MonoidalCategory.whiskerLeft_comp]
      exact congrArg (K.obj ◁ ·) hev_raw
    rw [← Category.assoc (K.obj ◁ _) (K.obj ◁ _), hev]
    rw [Category.assoc η₀, Category.assoc (β_ _ K.obj).hom,
      ← Category.assoc (K.obj ◁ ℓ) (K.obj ◁ _), ← MonoidalCategory.whiskerLeft_comp]
    let φ : (ihom K.obj).obj (𝟙_ Y.Modules) ⟶ 𝟙_ Y.Modules :=
      (Scheme.Modules.dualHomUnitEquiv K.obj).symm u_hom
    have hlift : ℓ ≫ eqToHom hJ.toInvertibleSheaf_obj ≫ ι = φ := by
      have h1 : J.sheafLift (K.dualEvaluationHom u)
          (mem_sections_of_zeroLocusIdealSheaf_le hu) ≫ J.sheafι = K.dualEvaluationHom u :=
        J.sheafLift_ι _ _
      have h2 : eqToHom K.dual_obj_eq_ihom.symm ≫ K.dualEvaluationHom u = φ := by
        calc eqToHom K.dual_obj_eq_ihom.symm ≫ K.dualEvaluationHom u
            = eqToHom K.dual_obj_eq_ihom.symm ≫ eqToHom K.dual_obj_eq_ihom ≫ φ := by
              congr 1; rw [K.dualEvaluationHom_def]
          _ = φ := by rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
      dsimp only [ℓ]
      rw [Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      exact (congrArg (eqToHom K.dual_obj_eq_ihom.symm ≫ ·) h1).trans h2
    rw [hlift]
    have hbr : (β_ _ K.obj).hom ≫ (K.obj ◁ φ) = (φ ▷ K.obj) ≫ (β_ (𝟙_ Y.Modules) K.obj).hom :=
      (BraidedCategory.braiding_naturality_left φ K.obj).symm
    rw [← Category.assoc (β_ _ K.obj).hom, hbr, Category.assoc (φ ▷ K.obj),
      CategoryTheory.braiding_tensorUnit_left_assoc, Iso.inv_hom_id, Category.comp_id]
    have hinv_app :
        (asIso (TauCeti.dualTensorIhom (C := Y.Modules) K.obj)).inv.app K.obj =
          inv ((TauCeti.dualTensorIhom (C := Y.Modules) K.obj).app K.obj) := by
      let e := asIso (TauCeti.dualTensorIhom (C := Y.Modules) K.obj)
      have h1 : e.hom.app K.obj ≫ e.inv.app K.obj = 𝟙 _ := by
        rw [← NatTrans.comp_app, e.hom_inv_id, NatTrans.id_app]
      have h2 : e.inv.app K.obj ≫ e.hom.app K.obj = 𝟙 _ := by
        rw [← NatTrans.comp_app, e.inv_hom_id, NatTrans.id_app]
      have : IsIso ((TauCeti.dualTensorIhom (C := Y.Modules) K.obj).app K.obj) :=
        ⟨⟨e.inv.app K.obj, h1, h2⟩⟩
      exact IsIso.eq_inv_of_hom_inv_id h1
    dsimp only [η₀]
    rw [hinv_app]
    exact (Scheme.Modules.dualHomUnitEquiv_apply K.obj φ).symm.trans
      (Equiv.apply_symm_apply _ _)
  exact (congrArg K.obj.unitHomEquivTop hcomp).trans (K.obj.unitHomEquivTop.apply_symm_apply u)

/-- Zero-locus factorization of `dividedSection`:
`(dividedLineBundle K hJ).zeroLocusIdealSheaf (dividedSection K hJ u hu) * J =
K.zeroLocusIdealSheaf u`. -/
theorem zeroLocusIdealSheaf_dividedSection (K : InvertibleSheaf Y) {J : Y.IdealSheafData}
    (hJ : J.IsEffectiveCartier) (u : Γ(K.obj, ⊤)) (hu : K.zeroLocusIdealSheaf u ≤ J) :
    (dividedLineBundle K hJ).zeroLocusIdealSheaf (dividedSection K hJ u hu) * J =
      K.zeroLocusIdealSheaf u := by
  let L_div := dividedLineBundle K hJ
  let Φ := dividedLineBundleTensorDivisorIso K hJ
  let e : ((L_div.tensorProduct hJ.divisorLineBundle).obj) ≅ K.obj :=
    { hom := Φ.hom.hom
      inv := Φ.inv.hom
      hom_inv_id := congrArg (fun α ↦ α.hom) Φ.hom_inv_id
      inv_hom_id := congrArg (fun α ↦ α.hom) Φ.inv_hom_id }
  calc
    L_div.zeroLocusIdealSheaf (dividedSection K hJ u hu) * J
        = L_div.zeroLocusIdealSheaf (dividedSection K hJ u hu) *
            hJ.divisorLineBundle.zeroLocusIdealSheaf hJ.canonicalSection :=
          congrArg (L_div.zeroLocusIdealSheaf (dividedSection K hJ u hu) * ·)
            hJ.zeroLocusIdealSheaf_canonicalSection.symm
    _ = (L_div.tensorProduct hJ.divisorLineBundle).zeroLocusIdealSheaf
          (tmulSection L_div hJ.divisorLineBundle ⊤
            (dividedSection K hJ u hu) hJ.canonicalSection) :=
        (zeroLocusIdealSheaf_tmulSection L_div hJ.divisorLineBundle _ _).symm
    _ = K.zeroLocusIdealSheaf u := by
        rw [← zeroLocusIdealSheaf_iso_app e, dividedLineBundleTensorDivisorIso_hom_app_tmulSection]

/-- Nonvanishing locus of `dividedSection K hJ u hu` intersected with `J.support.compl` equals
`K.obj.nonvanishingLocus u`. -/
theorem nonvanishingLocus_dividedSection_inf_compl (K : InvertibleSheaf Y) {J : Y.IdealSheafData}
    (hJ : J.IsEffectiveCartier) (u : Γ(K.obj, ⊤)) (hu : K.zeroLocusIdealSheaf u ≤ J) :
    (dividedLineBundle K hJ).obj.nonvanishingLocus (dividedSection K hJ u hu) ⊓ J.support.compl =
      K.obj.nonvanishingLocus u := by
  let L_div := dividedLineBundle K hJ
  let Φ := dividedLineBundleTensorDivisorIso K hJ
  calc
    L_div.obj.nonvanishingLocus (dividedSection K hJ u hu) ⊓ J.support.compl
        = L_div.obj.nonvanishingLocus (dividedSection K hJ u hu) ⊓
            hJ.divisorLineBundle.obj.nonvanishingLocus hJ.canonicalSection :=
          congrArg (L_div.obj.nonvanishingLocus (dividedSection K hJ u hu) ⊓ ·)
            hJ.nonvanishingLocus_canonicalSection.symm
    _ = (L_div.tensorProduct hJ.divisorLineBundle).obj.nonvanishingLocus
          (tmulSection L_div hJ.divisorLineBundle ⊤
            (dividedSection K hJ u hu) hJ.canonicalSection) :=
        (nonvanishingLocus_tmulSection L_div hJ.divisorLineBundle ⊤ _ _).symm
    _ = K.obj.nonvanishingLocus u := by
        rw [← nonvanishingLocus_iso_hom_app Φ,
          dividedLineBundleTensorDivisorIso_hom_app_tmulSection]

/-- Compatibility of `sectionRatio` under division by an effective Cartier divisor `J`. -/
theorem sectionRatio_dividedSection (K : InvertibleSheaf Y) {J : Y.IdealSheafData}
    (hJ : J.IsEffectiveCartier) (u₁ u₂ : Γ(K.obj, ⊤))
    (hu₁ : K.zeroLocusIdealSheaf u₁ ≤ J) (hu₂ : K.zeroLocusIdealSheaf u₂ ≤ J)
    {W : Y.Opens} (hW : W ≤ K.obj.nonvanishingLocus u₁)
    (hW' : W ≤ (dividedLineBundle K hJ).obj.nonvanishingLocus (dividedSection K hJ u₁ hu₁)) :
    Y.presheaf.map (homOfLE hW').op
        ((dividedLineBundle K hJ).sectionRatio (fun x ↦ x)
          (dividedSection K hJ u₁ hu₁) (dividedSection K hJ u₂ hu₂)) =
      Y.presheaf.map (homOfLE hW).op (K.sectionRatio (fun x ↦ x) u₁ u₂) := by
  let L_div := dividedLineBundle K hJ
  let D := hJ.divisorLineBundle
  let Φ := dividedLineBundleTensorDivisorIso K hJ
  let t₁ := dividedSection K hJ u₁ hu₁
  let t₂ := dividedSection K hJ u₂ hu₂
  have hW_tmul : W ≤ (L_div.tensorProduct D).obj.nonvanishingLocus
      (tmulSection L_div D ⊤ t₁ hJ.canonicalSection) := by
    rw [nonvanishingLocus_tmulSection, hJ.nonvanishingLocus_canonicalSection,
      nonvanishingLocus_dividedSection_inf_compl]
    exact hW
  have h1 : Y.presheaf.map (homOfLE hW_tmul).op
        ((L_div.tensorProduct D).sectionRatio (fun x ↦ x)
          (tmulSection L_div D ⊤ t₁ hJ.canonicalSection)
          (tmulSection L_div D ⊤ t₂ hJ.canonicalSection)) =
      Y.presheaf.map (homOfLE hW).op (K.sectionRatio (fun x ↦ x) u₁ u₂) := by
    have hs := sectionRatio_hom_app Φ (tmulSection L_div D ⊤ t₁ hJ.canonicalSection)
      (tmulSection L_div D ⊤ t₂ hJ.canonicalSection) hW_tmul
    have h_app {a₁ a₂ : Γ(K.obj, ⊤)} (ha₁ : a₁ = u₁) (ha₂ : a₂ = u₂)
        (h : W ≤ K.obj.nonvanishingLocus a₁) :
        Y.presheaf.map (homOfLE h).op (K.sectionRatio (fun x ↦ x) a₁ a₂) =
          Y.presheaf.map (homOfLE hW).op (K.sectionRatio (fun x ↦ x) u₁ u₂) := by
      subst ha₁; subst ha₂; rfl
    exact hs.symm.trans (h_app
      (dividedLineBundleTensorDivisorIso_hom_app_tmulSection K hJ u₁ hu₁)
      (dividedLineBundleTensorDivisorIso_hom_app_tmulSection K hJ u₂ hu₂) _)
  rw [← h1]
  refine (InvertibleSheaf.eq_map_sectionRatio_iff (L_div.tensorProduct D) (fun x ↦ x) _ _
    hW_tmul _).mpr ?_
  rw [map_tmulSection, map_tmulSection, ← tmulSection_smul_left,
    InvertibleSheaf.map_sectionRatio_smul L_div (fun x ↦ x) t₁ t₂ hW']

/-- If `u : ι → Γ(K.obj, ⊤)` generates `J` as an ideal sheaf
(`⨆ k, K.zeroLocusIdealSheaf (u k) = J`), then the divided sections
`dividedSection K hJ (u k) _` form a generating section family of `dividedLineBundle K hJ`. -/
theorem isGeneratingSectionFamily_dividedSection {ι : Type*} (K : InvertibleSheaf Y)
    {J : Y.IdealSheafData} (hJ : J.IsEffectiveCartier) (u : ι → Γ(K.obj, ⊤))
    (hsup : (⨆ k : ι, K.zeroLocusIdealSheaf (u k)) = J) :
    (dividedLineBundle K hJ).IsGeneratingSectionFamily
      (fun k ↦ dividedSection K hJ (u k) (le_iSup _ k |>.trans_eq hsup)) := by
  let L_div := dividedLineBundle K hJ
  let t : ι → Γ(L_div.obj, ⊤) := fun k ↦ dividedSection K hJ (u k) (le_iSup _ k |>.trans_eq hsup)
  rw [InvertibleSheaf.isGeneratingSectionFamily_iff, eq_top_iff]
  intro y _
  obtain ⟨V, tr, hyV⟩ := Scheme.Modules.exists_mem_trivialization L_div.obj y
  obtain ⟨U, hUV, hyU, g, hg_reg, hg_span⟩ := hJ.exists_eq_span_singleton_le V hyV
  let a : ι → Γ(Y, U) := fun k ↦
    Scheme.Modules.trivializationCoordinate L_div.obj tr (homOfLE hUV)
      (L_div.obj.presheaf.map U.val.leTop.op (t k))
  have hI_eq : (⨆ k : ι, L_div.zeroLocusIdealSheaf (t k) * J) = J := by
    refine Eq.trans ?_ hsup
    refine iSup_congr fun k ↦ ?_
    exact zeroLocusIdealSheaf_dividedSection K hJ (u k) _
  have hideal : (⨆ k : ι, Ideal.span {a k}) * Ideal.span {g} = Ideal.span {g} := by
    have hUeq := congrArg (fun I : Y.IdealSheafData ↦ I.ideal U) hI_eq
    rw [Scheme.IdealSheafData.ideal_iSup, iSup_apply] at hUeq
    have hterm (k : ι) : (L_div.zeroLocusIdealSheaf (t k) * J).ideal U =
        Ideal.span {a k} * Ideal.span {g} := by
      rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply,
        L_div.zeroLocusIdealSheaf_ideal_eq_span tr U hUV (t k), hg_span]
    simp_rw [hterm, ← Ideal.iSup_mul] at hUeq
    rwa [hg_span] at hUeq
  have hg_mem : g ∈ (⨆ k : ι, Ideal.span {a k}) * Ideal.span {g} := by
    rw [hideal]
    exact Ideal.subset_span rfl
  obtain ⟨b, hb_mem, hb_eq⟩ := Submodule.mem_mul_span_singleton.mp hg_mem
  have hb_one : b = 1 := by
    apply hg_reg
    change g * b = g * 1
    rw [mul_comm g b, mul_one]
    exact hb_eq
  have h1_mem : (1 : Γ(Y, U)) ∈ ⨆ k : ι, Ideal.span {a k} := hb_one ▸ hb_mem
  by_contra hnot
  have hU_aff : IsAffineOpen U.val := U.property
  have hle : (⨆ k : ι, Ideal.span {a k}) ≤ (hU_aff.primeIdealOf ⟨y, hyU⟩).asIdeal := by
    refine iSup_le fun k ↦ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
    rw [SetLike.mem_coe]
    by_contra hnot_mem
    rw [← hU_aff.mem_basicOpen_iff_notMem_primeIdealOf ⟨y, hyU⟩ (a k)] at hnot_mem
    have hmem : y ∈ U.val ⊓ L_div.obj.nonvanishingLocus (t k) := by
      rw [← Scheme.Modules.nonvanishingLocus_map (M := L_div.obj) U.val.leTop (t k),
        Scheme.Modules.nonvanishingLocus_eq_basicOpen tr (homOfLE hUV) _]
      exact hnot_mem
    exact hnot (Opens.mem_iSup.mpr ⟨k, hmem.2⟩)
  exact (hU_aff.primeIdealOf ⟨y, hyU⟩).isPrime.ne_top
    (Ideal.eq_top_of_isUnit_mem _ (hle h1_mem) isUnit_one)

end EffectiveCartierDivision

/-! ### 4. End-to-End Extension Theorem for Projective Morphisms -/

section ProjectiveExtension

variable {R : Type u} [CommRing R] {n N : ℕ}

/-- Given homogeneous polynomials `F : Fin (N + 1) → MvPolynomial (Fin (n + 1)) R` of uniform
degree `d` cutting out `I` on `projectiveSpace R n` and a morphism
`f : Y ⟶ projectiveSpace R n` principalizing `I` (so `J := I.comap f` is effective Cartier),
there exists a `Spec R`-morphism `Φ : Y ⟶ projectiveSpace R N` extending the rational map
`[F₀ : ⋯ : F_N]` everywhere on `Y` and matching the dehomogenized ratios `F_j / F_k` on each
chart overlap. -/
theorem exists_morphism_projectiveSpace_of_principalization
    (F : Fin (N + 1) → MvPolynomial (Fin (n + 1)) R) (d : ℕ)
    (hF : ∀ k : Fin (N + 1), F k ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R d)
    {Y : Scheme.{u}} [Y.Over (Spec (.of R))]
    (f : Y ⟶ projectiveSpace R n)
    (hJ : ((⨆ k : Fin (N + 1),
      ((projectiveSpaceTwistingOne R n).npow d).zeroLocusIdealSheaf
        (homogSection R (projectiveSpaceTwistingOne R n)
          (projectiveSpaceCoordSection R n) d (F k))).comap f).IsEffectiveCartier) :
    let O1 := projectiveSpaceTwistingOne R n
    let Z := projectiveSpaceCoordSection R n
    let Od := O1.npow d
    let F_sec := fun k ↦ homogSection R O1 Z d (F k)
    let I := ⨆ k : Fin (N + 1), Od.zeroLocusIdealSheaf (F_sec k)
    ∃ Φ : Y ⟶ projectiveSpace R N, Scheme.Hom.IsOver Φ (Spec (.of R)) ∧
      (∀ k : Fin (N + 1),
        f ⁻¹ᵁ Od.obj.nonvanishingLocus (F_sec k) ≤ Φ ⁻¹ᵁ projectiveSpaceBasicOpen R N k ∧
        Φ ⁻¹ᵁ projectiveSpaceBasicOpen R N k ⊓ f ⁻¹ᵁ I.support.compl =
          f ⁻¹ᵁ Od.obj.nonvanishingLocus (F_sec k)) ∧
      (∀ (i : Fin (n + 1)) (k : Fin (N + 1)) (W : Y.Opens)
        (hW : W ≤ f ⁻¹ᵁ (projectiveSpaceBasicOpen R n i ⊓ Od.obj.nonvanishingLocus (F_sec k)))
        (hW_Phi : W ≤ Φ ⁻¹ᵁ projectiveSpaceBasicOpen R N k)
        (hW_i : W ≤ f ⁻¹ᵁ O1.obj.nonvanishingLocus (Z i)),
        ∃ (u_k : Γ(Y, W)ˣ) (ψ : MvPolynomial (Fin N) R →+* Γ(Y, W)),
          Φ.resLE (projectiveSpaceBasicOpen R N k) W hW_Phi ≫
              (projectiveSpaceChartIsoSpec R N k).hom =
            W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ) ∧
          (∀ r : R, ψ (MvPolynomial.C r) = (Y.baseRingToStructurePresheaf R).app (op W) r) ∧
          (u_k : Γ(Y, W)) =
            f.appLE (O1.obj.nonvanishingLocus (Z i)) W hW_i
              (O1.projectiveSpaceChartHom R Z i (TauCeti.dehomogenize i (F k))) ∧
          (∀ j : Fin N,
            ψ (MvPolynomial.X j) =
              f.appLE (Od.obj.nonvanishingLocus (F_sec k)) W
                (hW.trans (fun _ hx ↦ hx.2))
                (Od.sectionRatio (fun x ↦ x) (F_sec k) (F_sec (k.succAbove j))) ∧
            ψ (MvPolynomial.X j) * (u_k : Γ(Y, W)) =
              f.appLE (O1.obj.nonvanishingLocus (Z i)) W hW_i
                (O1.projectiveSpaceChartHom R Z i
                  (TauCeti.dehomogenize i (F (k.succAbove j)))))) := by
  intro O1 Z Od F_sec I
  let J := I.comap f
  let K := (InvertibleSheaf.pullback f).obj Od
  let u : Fin (N + 1) → Γ(K.obj, ⊤) :=
    fun k ↦ f.pullbackSectionsLE Od.obj ⊤ ⊤ f.preimage_top.ge (F_sec k)
  have hsup : (⨆ k : Fin (N + 1), K.zeroLocusIdealSheaf (u k)) = J := by
    dsimp only [J, I]
    rw [(Scheme.IdealSheafData.map_gc f).l_iSup]
    exact iSup_congr fun k ↦ (zeroLocusIdealSheaf_comap f Od (F_sec k)).symm
  let L_div := dividedLineBundle K hJ
  let t : Fin (N + 1) → Γ(L_div.obj, ⊤) :=
    fun k ↦ dividedSection K hJ (u k) (le_iSup _ k |>.trans_eq hsup)
  have ht : L_div.IsGeneratingSectionFamily t :=
    isGeneratingSectionFamily_dividedSection K hJ u hsup
  let Φ := L_div.toProjectiveSpace R t ht
  refine ⟨Φ, inferInstance, fun k ↦ ?_, fun i k W hW hW_Phi hW_i ↦ ?_⟩
  · have hnonvan_u : K.obj.nonvanishingLocus (u k) = f ⁻¹ᵁ Od.obj.nonvanishingLocus (F_sec k) := by
      dsimp only [K, u]
      rw [InvertibleSheaf.nonvanishingLocus_pullbackSectionsLE, top_inf_eq]
    have hpre : Φ ⁻¹ᵁ projectiveSpaceBasicOpen R N k = L_div.obj.nonvanishingLocus (t k) :=
      L_div.toProjectiveSpace_preimage_basicOpen t ht k
    have hdiv_compl : L_div.obj.nonvanishingLocus (t k) ⊓ J.support.compl =
        f ⁻¹ᵁ Od.obj.nonvanishingLocus (F_sec k) := by
      rw [nonvanishingLocus_dividedSection_inf_compl K hJ (u k) _, hnonvan_u]
    have hJ_compl : J.support.compl = f ⁻¹ᵁ I.support.compl := by
      dsimp only [J]
      ext y
      simp only [Scheme.IdealSheafData.support_comap]
      rfl
    constructor
    · rw [hpre, ← hdiv_compl]
      exact inf_le_left
    · rw [hpre, ← hJ_compl, hdiv_compl]
  · let V_k := L_div.obj.nonvanishingLocus (t k)
    have hW_Vk : W ≤ V_k := by
      dsimp only [V_k]
      rwa [← L_div.toProjectiveSpace_preimage_basicOpen (R := R) t ht k]
    have hW_uk : W ≤ K.obj.nonvanishingLocus (u k) := by
      dsimp only [K, u]
      rw [InvertibleSheaf.nonvanishingLocus_pullbackSectionsLE, top_inf_eq]
      exact hW.trans fun _ hx ↦ hx.2
    let ψ : MvPolynomial (Fin N) R →+* Γ(Y, W) :=
      (Y.presheaf.map (homOfLE hW_Vk).op).hom.comp (L_div.projectiveSpaceChartHom R t k)
    have hres_comp : Φ.resLE (projectiveSpaceBasicOpen R N k) W hW_Phi =
        Y.homOfLE hW_Vk ≫ Φ.resLE (projectiveSpaceBasicOpen R N k) V_k
          (L_div.toProjectiveSpace_preimage_basicOpen t ht k).ge := by
      rw [← cancel_mono (projectiveSpaceBasicOpen R N k).ι, Scheme.Hom.resLE_comp_ι,
        Category.assoc, Scheme.Hom.resLE_comp_ι, Scheme.homOfLE_ι_assoc]
    have hchart_spec : Φ.resLE (projectiveSpaceBasicOpen R N k) W hW_Phi ≫
          (projectiveSpaceChartIsoSpec R N k).hom =
        W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ) := by
      rw [hres_comp, Category.assoc, L_div.resLE_toProjectiveSpace_comp_chartIsoSpec t ht k,
        ← Category.assoc, ← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map W V_k hW_Vk,
        Category.assoc, ← Spec.map_comp]
      exact congrArg (W.toSpecΓ ≫ Spec.map ·) (CommRingCat.hom_ext <| RingHom.ext fun _ ↦ rfl)
    let U_i := O1.obj.nonvanishingLocus (Z i)
    have hU_di : U_i ≤ Od.obj.nonvanishingLocus (O1.npowSection d ⊤ (Z i)) :=
      le_nonvanishingLocus_npowSection O1 (Z i) le_rfl d
    let U_ik : (projectiveSpace R n).Opens :=
      projectiveSpaceBasicOpen R n i ⊓ Od.obj.nonvanishingLocus (F_sec k)
    have hU_ik_i : U_ik ≤ U_i := by
      have hi : projectiveSpaceBasicOpen R n i = U_i :=
        (nonvanishingLocus_projectiveSpaceCoordSection R n i).symm
      exact inf_le_left.trans_eq hi
    have hU_ik_k : U_ik ≤ Od.obj.nonvanishingLocus (F_sec k) := inf_le_right
    have hU_ik_di : U_ik ≤ Od.obj.nonvanishingLocus (O1.npowSection d ⊤ (Z i)) :=
      hU_ik_i.trans hU_di
    let a_k_U : Γ(projectiveSpace R n, U_i) :=
      O1.projectiveSpaceChartHom R Z i (TauCeti.dehomogenize i (F k))
    have ha_k_ratio : a_k_U =
        (projectiveSpace R n).presheaf.map (homOfLE hU_di).op
          (Od.sectionRatio (fun x ↦ x) (O1.npowSection d ⊤ (Z i)) (F_sec k)) :=
      (sectionRatio_homogSection_eq_projectiveSpaceChartHom O1 Z i d (F k) (hF k) hU_di).symm
    let a_k_ik : Γ(projectiveSpace R n, U_ik) :=
      (projectiveSpace R n).presheaf.map (homOfLE hU_ik_i).op a_k_U
    have ha_k_ik_eq : a_k_ik =
        (projectiveSpace R n).presheaf.map (homOfLE hU_ik_di).op
          (Od.sectionRatio (fun x ↦ x) (O1.npowSection d ⊤ (Z i)) (F_sec k)) := by
      dsimp only [a_k_ik]
      rw [ha_k_ratio, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
      rfl
    let u_ik : Γ(projectiveSpace R n, U_ik)ˣ :=
      Od.overlapRatioUnit (F_sec k) (O1.npowSection d ⊤ (Z i)) hU_ik_k hU_ik_di
    have hu_ik_val : (u_ik : Γ(projectiveSpace R n, U_ik)) = a_k_ik :=
      (InvertibleSheaf.overlapRatioUnit_val Od (F_sec k) (O1.npowSection d ⊤ (Z i))
        hU_ik_k hU_ik_di).trans ha_k_ik_eq.symm
    let u_k : Γ(Y, W)ˣ := Units.map (f.appLE U_ik W hW).hom.toMonoidHom u_ik
    have hu_k_val : (u_k : Γ(Y, W)) = f.appLE U_i W hW_i a_k_U := by
      change (f.appLE U_ik W hW) (u_ik : Γ(projectiveSpace R n, U_ik)) = _
      rw [hu_ik_val]
      dsimp only [a_k_ik]
      exact ConcreteCategory.congr_hom (f.map_appLE hW (homOfLE hU_ik_i).op) a_k_U
    refine ⟨u_k, ψ, hchart_spec, fun r ↦ ?_, hu_k_val, fun j ↦ ?_⟩
    · change Y.presheaf.map (homOfLE hW_Vk).op
          (L_div.projectiveSpaceChartHom R t k (MvPolynomial.C r)) = _
      rw [InvertibleSheaf.projectiveSpaceChartHom_C]
      exact (ConcreteCategory.congr_hom
        ((Y.baseRingToStructurePresheaf R).naturality (homOfLE hW_Vk).op) r).symm
    · have hψ_X : ψ (MvPolynomial.X j) =
          f.appLE (Od.obj.nonvanishingLocus (F_sec k)) W (hW.trans fun _ hx ↦ hx.2)
            (Od.sectionRatio (fun x ↦ x) (F_sec k) (F_sec (k.succAbove j))) := by
        change Y.presheaf.map (homOfLE hW_Vk).op
          (L_div.projectiveSpaceChartHom R t k (MvPolynomial.X j)) = _
        rw [InvertibleSheaf.projectiveSpaceChartHom_X,
          sectionRatio_dividedSection K hJ (u k) (u (k.succAbove j)) _ _ hW_uk hW_Vk,
          sectionRatio_pullbackSectionsLE f Od (F_sec k) (F_sec (k.succAbove j)) _ hW_uk]
      refine ⟨hψ_X, ?_⟩
      rw [hψ_X, hu_k_val]
      have hres_lhs : f.appLE (Od.obj.nonvanishingLocus (F_sec k)) W (hW.trans fun _ hx ↦ hx.2)
            (Od.sectionRatio (fun x ↦ x) (F_sec k) (F_sec (k.succAbove j))) =
          f.appLE U_ik W hW
            ((projectiveSpace R n).presheaf.map (homOfLE hU_ik_k).op
              (Od.sectionRatio (fun x ↦ x) (F_sec k) (F_sec (k.succAbove j)))) :=
        (ConcreteCategory.congr_hom (f.map_appLE hW (homOfLE hU_ik_k).op) _).symm
      have hres_ak : f.appLE U_i W hW_i a_k_U = f.appLE U_ik W hW a_k_ik :=
        (ConcreteCategory.congr_hom (f.map_appLE hW (homOfLE hU_ik_i).op) a_k_U).symm
      let a_j_U := O1.projectiveSpaceChartHom R Z i (TauCeti.dehomogenize i (F (k.succAbove j)))
      have ha_j_ratio : a_j_U =
          (projectiveSpace R n).presheaf.map (homOfLE hU_di).op
            (Od.sectionRatio (fun x ↦ x) (O1.npowSection d ⊤ (Z i)) (F_sec (k.succAbove j))) :=
        (sectionRatio_homogSection_eq_projectiveSpaceChartHom O1 Z i d (F (k.succAbove j))
          (hF (k.succAbove j)) hU_di).symm
      have hres_aj : f.appLE U_i W hW_i a_j_U =
          f.appLE U_ik W hW
            ((projectiveSpace R n).presheaf.map (homOfLE hU_ik_di).op
              (Od.sectionRatio (fun x ↦ x) (O1.npowSection d ⊤ (Z i))
                (F_sec (k.succAbove j)))) := by
        rw [ha_j_ratio]
        have hcomp :
            (projectiveSpace R n).presheaf.map (homOfLE hU_ik_i).op
                ((projectiveSpace R n).presheaf.map (homOfLE hU_di).op
                  (Od.sectionRatio (fun x ↦ x) (O1.npowSection d ⊤ (Z i))
                    (F_sec (k.succAbove j)))) =
              (projectiveSpace R n).presheaf.map (homOfLE hU_ik_di).op
                (Od.sectionRatio (fun x ↦ x) (O1.npowSection d ⊤ (Z i))
                  (F_sec (k.succAbove j))) := by
          rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
          rfl
        rw [← hcomp]
        exact (ConcreteCategory.congr_hom (f.map_appLE hW (homOfLE hU_ik_i).op) _).symm
      rw [hres_lhs, hres_ak, hres_aj, ← map_mul]
      congr 1
      rw [ha_k_ik_eq]
      refine (InvertibleSheaf.eq_map_sectionRatio_iff Od (fun x ↦ x) _ _ hU_ik_di _).mpr ?_
      rw [mul_smul, InvertibleSheaf.map_sectionRatio_smul Od (fun x ↦ x) _ _ hU_ik_di,
        InvertibleSheaf.map_sectionRatio_smul Od (fun x ↦ x) _ _ hU_ik_k]

end ProjectiveExtension

end AlgebraicGeometry

end
