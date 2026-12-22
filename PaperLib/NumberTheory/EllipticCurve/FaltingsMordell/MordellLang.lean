/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.GroupTheory.Torsion.DivisionSubgroup
public import PaperLib.Meta.Megatheorem
public import PaperLib.AlgebraicGeometry.AbelianVariety.AbelianSubvariety

import PaperLib.NumberTheory.FaltingsMordell.AbelianSubvarietyDescent
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.WorkedExamples.Curve37a1
import TauCeti.AlgebraicGeometry.IdealSheaf.Section

/-!
# Faltings's Subvariety Theorem and the Characteristic-Zero Mordell–Lang Theorem

This module declares the canonical `megatheorem` pillar for subvarieties of abelian varieties — the
full characteristic-zero Mordell–Lang Theorem for subgroups of finite rational rank
(`mordellLang_charZero`, Faltings 1991/1994, Raynaud 1983, Hindry 1988, McQuillan 1995, Vojta
1996) — deduces Faltings's Subvariety Theorem over number fields (`faltings_abelianSubvariety`,
Faltings 1991/1994) as a `@[megatheorem_corollary]` via the Mordell–Weil theorem and Galois
descent of abelian subvarieties from `AlgebraicClosure K` to `K`, derives all standard
`@[megatheorem_corollary]` consequences, and proves in Lean under standard Lean axioms both
nontrivial base-case witnesses and hypothesis-sharpness counterexamples.

## Main results

All public declarations live in `namespace PaperLib.AlgebraicGeometry.AbelianVariety`.

* **Closure and special-locus helpers (under standard Lean axioms)**: `zariskiClosure_empty`,
  `zariskiClosure_iUnion`, `translateSubscheme_zeroSubscheme`, `zariskiClosure_singleton`, and
  `rationalPointsIn_translateSubscheme_subset_specialLocus`.
* **Megatheorem pillar**:
  - `mordellLang_charZero`: finite abelian-coset decomposition and Zariski closure identity for
    `X(Ω) ∩ Γ` when `Ω` is algebraically closed of characteristic `0` and `Γ ≤ A(Ω)` has
    finite rational rank.
* **`@[megatheorem_corollary]` consequences**:
  - Faltings's Subvariety Theorem over number fields: `faltings_abelianSubvariety`, deduced from
    `mordellLang_charZero`, `mordellWeil_fg`, and `isAbelianSubvariety_map_of_galois_invariant`.
  - Division-subgroup Mordell–Lang: `mordellLang_charZero_divisionSubgroup`.
  - Raynaud's Manin–Mumford theorem and coset-free torsion finiteness: `maninMumford_charZero`.
  - Number-field special-locus, coset-free, base-change coset-free, simple, and geometrically
    simple finiteness: `faltings_abelianSubvariety_corollaries`.
  - Characteristic-zero finite-rank special-locus, coset-free, and simple finiteness:
    `mordellLang_specialLocus_and_simple`.
  - Base-change finite-rank and torsion finiteness for geometrically simple abelian varieties:
    `finite_baseChange_of_isGeometricallySimple_of_ne_bot`.
* **Base-case witnesses (under standard Lean axioms)**: `faltings_abelianSubvariety_of_finite`,
  `faltings_abelianSubvariety_top`, `faltings_abelianSubvariety_zeroSubscheme`,
  `exists_nontrivial_faltings_abelianSubvariety_zeroSubscheme`,
  `faltings_abelianSubvariety_trivial`, `mordellLang_charZero_of_finite`,
  `mordellLang_charZero_top`, `mordellLang_charZero_bot_subgroup`, and
  `mordellLang_charZero_zeroSubscheme`.
* **Hypothesis-sharpness counterexamples (under standard Lean axioms)**:
  `exists_rat_product_proper_subscheme_infinite_rationalPoints`,
  `exists_rat_geometricallySimple_infinite_rationalPoints`, and
  `exists_algClosed_proper_subscheme_infinite_torsion`.

## References

* G. Faltings, *Diophantine approximation on abelian varieties*, *Ann. of Math.* (2) **133**
  (1991), no. 3, 549–576, `doi:10.2307/2944319`.
* G. Faltings, *The general case of S. Lang's conjecture*, in *Barsotti Symposium in Algebraic
  Geometry* (Abano Terme, 1991), Perspectives in Mathematics **15**, Academic Press, San Diego,
  CA, 1994, pp. 175–182, `doi:10.1016/B978-0-12-197270-7.50012-7`.
* M. Raynaud, *Courbes sur une variété abélienne et points de torsion*, *Invent. Math.* **71**
  (1983), no. 1, 207–233, `doi:10.1007/BF01393342`; and *Sous-variétés d'une variété abélienne
  et points de torsion*, in *Arithmetic and Geometry*, Vol. I, Progress in Mathematics **35**,
  Birkhäuser, Boston, MA, 1983, pp. 327–352.
* M. Hindry, *Autour d'une conjecture de Serge Lang*, *Invent. Math.* **94** (1988), no. 3,
  575–603.
* M. McQuillan, *Division points on semi-abelian varieties*, *Invent. Math.* **120** (1995),
  no. 1, 143–157, `doi:10.1007/BF01241125`.
* P. Vojta, *Integral points on subvarieties of semiabelian varieties, I*, *Invent. Math.* **126**
  (1996), no. 1, 133–181, `doi:10.1007/s002220050092`.
* M. Hindry and J. H. Silverman, *Diophantine Geometry: An Introduction*, Graduate Texts in
  Mathematics **201**, Springer, New York, 2000, `doi:10.1007/978-1-4612-1210-2`.
* S. Lang, *Fundamentals of Diophantine Geometry*, Springer, New York, 1983,
  `doi:10.1007/978-1-4757-1810-2`.
-/

public section

open PaperLib.AddCommGroup PaperLib.AddSubgroup

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.AbelianVariety
open scoped TauCeti.AlgebraicGeometry.AbelianVariety.Hom

namespace PaperLib.AlgebraicGeometry.AbelianVariety

universe u

noncomputable section

/-! ### Part 0 — Zariski-closure and special-locus helpers (under standard Lean axioms) -/

section Helpers

variable {K : Type u} [Field K]

/-- The Zariski closure of the empty set of rational points is empty. -/
@[simp]
theorem zariskiClosure_empty (A : AbelianVariety K) : zariskiClosure A ∅ = ∅ := by
  rw [zariskiClosure_def, Set.image_empty, closure_empty]

/-- The Zariski closure of a finite union of sets of rational points equals the union of their
Zariski closures. -/
theorem zariskiClosure_iUnion {κ : Type*} [Finite κ] (A : AbelianVariety K)
    (S : κ → Set (RationalPoints A)) :
    zariskiClosure A (⋃ i, S i) = ⋃ i, zariskiClosure A (S i) := by
  simp only [zariskiClosure_def, Set.image_iUnion, closure_iUnion_of_finite]

private lemma comap_eq_map_inv_aux {S : Scheme.{u}} (e : S ≅ S) (I : S.IdealSheafData) :
    I.comap e.hom = I.map e.inv := by
  apply le_antisymm
  · rw [Scheme.IdealSheafData.le_map_iff_comap_le, ← Scheme.IdealSheafData.comap_comp,
      e.inv_hom_id, Scheme.IdealSheafData.comap_id]
  · rw [← Scheme.IdealSheafData.comap_id (I.map e.inv), ← e.hom_inv_id,
      Scheme.IdealSheafData.comap_comp]
    exact Scheme.IdealSheafData.comap_mono _ (Scheme.IdealSheafData.comap_map_le _ _)

private lemma toPoint_zero_left_aux (A : AbelianVariety K) :
    (PointGroup.toPoint (0 : (RationalPoints A))).left = A.zeroSection :=
  congrArg Over.Hom.left <| by
    rw [PointGroup.toPoint_zero, CategoryTheory.Hom.one_def,
      isTerminalTensorUnit.hom_ext (toUnit _) (𝟙 _), Category.id_comp]

private lemma toPoint_left_comp_hom_aux (A : AbelianVariety K) (x : (RationalPoints A)) :
    (PointGroup.toPoint x).left ≫ A.toOver.hom = 𝟙 (Spec (.of K)) := by
  simpa only [Over.tensorUnit_hom] using (PointGroup.toPoint x).w

/-- Translating `zeroSubscheme A` by `x : A(K)` yields the kernel ideal sheaf of `x`. -/
theorem translateSubscheme_zeroSubscheme (A : AbelianVariety K) (x : (RationalPoints A)) :
    translateSubscheme A x (zeroSubscheme A) = (PointGroup.toPoint x).left.ker := by
  let e : A.toScheme ≅ A.toScheme :=
    (Over.forget (Spec (.of K))).mapIso (translateOver A (-x))
  have he_inv : e.inv = (translateOver A x).hom.left := by
    change (translateOver A (-x)).inv.left = _
    rw [translateOver_inv, neg_neg]
  have hcomp : A.zeroSection ≫ (translateOver A x).hom.left = (PointGroup.toPoint x).left := by
    rw [← toPoint_zero_left_aux A]
    simpa only [Over.comp_left, add_zero] using
      congrArg Over.Hom.left (comp_translateOver_hom A x 0)
  rw [translateSubscheme_def, zeroSubscheme_eq_zeroSection_ker,
    show (translateOver A (-x)).hom.left = e.hom from rfl, comap_eq_map_inv_aux e, he_inv,
    Scheme.IdealSheafData.map_ker, hcomp]

/-- The Zariski closure of a singleton `{x} ⊆ A(K)` equals the support of
`translateSubscheme A x (zeroSubscheme A)`. -/
@[simp]
theorem zariskiClosure_singleton (A : AbelianVariety K) (x : (RationalPoints A)) :
    zariskiClosure A {x} = ((translateSubscheme A x (zeroSubscheme A)).support : Set A.toScheme) :=
  by
  have : Subsingleton (𝟙_ (Over (Spec (.of K)))).left :=
    inferInstanceAs (Subsingleton (Spec (.of K)))
  have : IsClosedImmersion (PointGroup.toPoint x).left :=
    (PointGroup.toPoint x).left.isClosedImmersion_of_comp_eq_id (toPoint_left_comp_hom_aux A x)
  have hrange : Set.range (PointGroup.toPoint x).left = {pointUnderlying A x} := by
    ext z
    simp only [Set.mem_range, Set.mem_singleton_iff, pointUnderlying_def]
    refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun hz ↦ ⟨IsLocalRing.closedPoint K, hz.symm⟩⟩
    rw [← hp, Subsingleton.elim p (IsLocalRing.closedPoint K)]
  rw [translateSubscheme_zeroSubscheme, Scheme.Hom.support_ker, hrange, zariskiClosure_def,
    Set.image_singleton]

/-- Every `K`-rational point on a translate `x + B ⊆ X` of a positive-dimensional abelian
subvariety `B` belongs to the Kawamata–Ueno special locus `specialLocus A X`. -/
theorem rationalPointsIn_translateSubscheme_subset_specialLocus {A : AbelianVariety K}
    {X B : A.toScheme.IdealSheafData} {x : (RationalPoints A)}
    (hB : IsPositiveDimAbelianSubvariety A B) (hle : X ≤ translateSubscheme A x B) :
    RationalPointsIn A (translateSubscheme A x B) ⊆ specialLocus A X := by
  intro y hy
  have hyx : y - x ∈ RationalPointsIn A B := mem_rationalPointsIn_translateSubscheme_iff.mp hy
  refine mem_specialLocus_iff.mpr ⟨B, hB, ?_⟩
  have htr : translateSubscheme A y B = translateSubscheme A x B := by
    rw [← add_sub_cancel x y, translateSubscheme_add,
      hB.isAbelianSubvariety.translateSubscheme_eq_self hyx]
  rwa [htr]

private lemma isIrreducible_subset_biUnion_closed {α : Type*} {κ : Type*} [TopologicalSpace α]
    {S : Set α} (hS : IsIrreducible S) (F : Finset κ) {W : κ → Set α}
    (hW : ∀ i ∈ F, IsClosed (W i)) (hsub : S ⊆ ⋃ i ∈ F, W i) :
    ∃ i ∈ F, S ⊆ W i := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
      Set.subset_empty_iff] at hsub
    exact absurd hsub hS.nonempty.ne_empty
  | @insert a s ha ih =>
    have hsub' : S ⊆ W a ∪ ⋃ i ∈ s, W i := by
      simpa only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left] using hsub
    have hcl_a : IsClosed (W a) := hW a (Finset.mem_insert_self a s)
    have hcl_s : IsClosed (⋃ i ∈ s, W i) :=
      s.finite_toSet.isClosed_biUnion fun i hi ↦ hW i (Finset.mem_insert_of_mem hi)
    by_cases hSa : S ⊆ W a
    · exact ⟨a, Finset.mem_insert_self a s, hSa⟩
    · by_cases hSs : S ⊆ ⋃ i ∈ s, W i
      · obtain ⟨i, hi, hSi⟩ := ih (fun j hj ↦ hW j (Finset.mem_insert_of_mem hj)) hSs
        exact ⟨i, Finset.mem_insert_of_mem hi, hSi⟩
      · exfalso
        have hUa : (S ∩ (W a)ᶜ).Nonempty := Set.not_subset.mp hSa
        have hUs : (S ∩ (⋃ i ∈ s, W i)ᶜ).Nonempty := Set.not_subset.mp hSs
        obtain ⟨z, hzS, hza, hzs⟩ := hS.isPreirreducible (W a)ᶜ (⋃ i ∈ s, W i)ᶜ
          hcl_a.isOpen_compl hcl_s.isOpen_compl hUa hUs
        rcases hsub' hzS with h | h
        · exact hza h
        · exact hzs h

end Helpers

/-! ### Part 1 — Characteristic-zero Mordell–Lang megatheorem pillar -/

section Megatheorems

/-- **Characteristic-Zero Mordell–Lang Theorem**: for every abelian variety `A` over an
algebraically closed field `Ω` of characteristic `0`, every closed `Ω`-subscheme
`X : A.toScheme.IdealSheafData`, and every subgroup `Γ ≤ A(Ω)` of finite rational rank, there
exist `m : ℕ`, points `x : Fin m → A(Ω)` in `X(Ω) ∩ Γ`, and abelian subvarieties
`B : Fin m → A.toScheme.IdealSheafData` such that each `x_i + B_i ⊆ X`,
`X(Ω) ∩ Γ = ⋃ i, (x_i + B_i)(Ω) ∩ Γ`, and the Zariski closure of `X(Ω) ∩ Γ` equals
`⋃ i, (x_i + B_i).support`.

Literature references:
- G. Faltings, *Diophantine approximation on abelian varieties*, *Ann. of Math.* (2) **133**
  (1991), no. 3, 549–576, `doi:10.2307/2944319` (number-field case);
- G. Faltings, *The general case of S. Lang's conjecture*, in *Barsotti Symposium in Algebraic
  Geometry* (Abano Terme, 1991), Perspect. Math. **15**, Academic Press, San Diego, CA, 1994,
  pp. 175–182, `doi:10.1016/B978-0-12-197270-7.50012-7` (finitely generated case);
- M. Raynaud, *Courbes sur une variété abélienne et points de torsion*, *Invent. Math.* **71**
  (1983), no. 1, 207–233, `doi:10.1007/BF01393342`, and *Sous-variétés d'une variété abélienne
  et points de torsion*, in *Arithmetic and Geometry*, Vol. I, Progr. Math. **35**, Birkhäuser,
  Boston, MA, 1983, pp. 327–352 (torsion / Manin–Mumford case);
- M. Hindry, *Autour d'une conjecture de Serge Lang*, *Invent. Math.* **94** (1988), no. 3,
  575–603 (reduction from division groups to finitely generated subgroups);
- M. McQuillan, *Division points on semi-abelian varieties*, *Invent. Math.* **120** (1995),
  no. 1, 143–157, `doi:10.1007/BF01241125` (full finite-rank / division-subgroup theorem);
- P. Vojta, *Integral points on subvarieties of semiabelian varieties, I*, *Invent. Math.* **126**
  (1996), no. 1, 133–181, `doi:10.1007/s002220050092` (Diophantine-approximation proof).

Justification: Proving the characteristic-zero Mordell–Lang theorem from scratch requires well
over 5,000 lines of absent arithmetic-geometry machinery: Vojta's Diophantine-approximation
method and Mumford's height inequality combined with Faltings's product theorem and
vanishing-index estimates (Faltings 1991, 1994; Vojta 1996); Raynaud's Manin–Mumford theorem via
`p`-adic models and `p`-divisible groups (Raynaud 1983); and the Hindry–McQuillan descent from
finite-rational-rank / division subgroups to finitely generated subgroups (Hindry 1988; McQuillan
1995). -/
megatheorem mordellLang_charZero {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
    (A : AbelianVariety Ω) (X : A.toScheme.IdealSheafData)
    (Γ : AddSubgroup (RationalPoints A)) (hΓ : HasFiniteRatRank Γ) :
    ∃ (m : ℕ) (x : Fin m → (RationalPoints A)) (B : Fin m → A.toScheme.IdealSheafData),
      (∀ i, x i ∈ RationalPointsIn A X ∧ x i ∈ Γ ∧ IsAbelianSubvariety A (B i) ∧
        X ≤ translateSubscheme A (x i) (B i)) ∧
      RationalPointsIn A X ∩ (Γ : Set (RationalPoints A)) =
        ⋃ i, RationalPointsIn A (translateSubscheme A (x i) (B i)) ∩
          (Γ : Set (RationalPoints A)) ∧
      zariskiClosure A (RationalPointsIn A X ∩ (Γ : Set (RationalPoints A))) =
        ⋃ i, (translateSubscheme A (x i) (B i)).support

end Megatheorems

/-! ### Part 2 — Standard `@[megatheorem_corollary]` consequences -/

section Corollaries

/-- **Faltings's Subvariety Theorem (Lang's Rational-Point Conjecture)** (G. Faltings,
*Diophantine approximation on abelian varieties*, *Ann. of Math.* (2) **133** (1991), no. 3,
549–576, `doi:10.2307/2944319`; G. Faltings, *The general case of S. Lang's conjecture*, in
*Barsotti Symposium in Algebraic Geometry*, Perspect. Math. **15**, Academic Press, 1994,
pp. 175–182, `doi:10.1016/B978-0-12-197270-7.50012-7`):
for every abelian variety `A` over a number field `K` and every closed `K`-subscheme
`X : A.toScheme.IdealSheafData`, there exist `m : ℕ`, `K`-rational points `x : Fin m → A(K)`, and
`B : Fin m → A.toScheme.IdealSheafData` such that each `x i ∈ X(K)` with `x_i + B_i ⊆ X`,
`X(K) = ⋃ i, (x_i + B_i)(K)`, and the Zariski closure of `X(K)` in `A` equals
`⋃ i, (x_i + B_i).support`.

Deduced from `mordellLang_charZero`, `mordellWeil_fg`, and Galois descent of abelian subvarieties
from `AlgebraicClosure K` to `K`. -/
@[megatheorem_corollary]
theorem faltings_abelianSubvariety {K : Type u} [Field K] [NumberField K]
    (A : AbelianVariety K) (X : A.toScheme.IdealSheafData) :
    ∃ (m : ℕ) (x : Fin m → (RationalPoints A)) (B : Fin m → A.toScheme.IdealSheafData),
      (∀ i, x i ∈ RationalPointsIn A X ∧ IsAbelianSubvariety A (B i) ∧
        X ≤ translateSubscheme A (x i) (B i)) ∧
      RationalPointsIn A X = ⋃ i, RationalPointsIn A (translateSubscheme A (x i) (B i)) ∧
      zariskiClosure A (RationalPointsIn A X) =
        ⋃ i, (translateSubscheme A (x i) (B i)).support := by
  classical
  let Ω := AlgebraicClosure K
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : AddGroup.FG (RationalPoints A) := mordellWeil_fg A
  let φ := baseChangeRationalPointsMap Ω A
  have hfg : φ.range.FG := AddGroup.fg_of_surjective φ.rangeRestrict_surjective
  have hΓ : HasFiniteRatRank φ.range := AddSubgroup.hasFiniteRatRank_of_fg hfg
  let AΩ := A.baseChange Ω
  let XΩ := baseChangeSubscheme Ω A X
  obtain ⟨m₀, x₀, B₀, hprops₀, hcov₀, hzar₀⟩ := mordellLang_charZero AΩ XΩ φ.range hΓ
  let W₀ : Fin m₀ → Set AΩ.toScheme := fun j ↦ (translateSubscheme AΩ (x₀ j) (B₀ j)).support
  -- Prune `(x₀, B₀)` to the maximal elements of `{W₀ j | j : Fin m₀}` under inclusion.
  let F : Finset (Set AΩ.toScheme) := Finset.univ.image W₀
  let S_W : Finset (Set AΩ.toScheme) := F.filter (fun s ↦ Maximal (· ∈ F) s)
  have hsub_max : ∀ j : Fin m₀, ∃ s ∈ S_W, W₀ j ⊆ s := by
    intro j
    obtain ⟨s, hle, hmax⟩ := F.exists_le_maximal (Finset.mem_image_of_mem W₀ (Finset.mem_univ j))
    exact ⟨s, Finset.mem_filter.mpr ⟨hmax.prop, hmax⟩, hle⟩
  let m : ℕ := Fintype.card S_W
  let eFin : Fin m ≃ S_W := (Fintype.equivFin S_W).symm
  have hex_idx : ∀ s : S_W, ∃ j : Fin m₀, W₀ j = s.val := fun s ↦ by
    have hsF : s.val ∈ F := (Finset.mem_filter.mp s.property).1
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hsF
    exact ⟨j, hj⟩
  let idx : Fin m → Fin m₀ := fun i ↦ Classical.choose (hex_idx (eFin i))
  let x' : Fin m → (RationalPoints AΩ) := fun i ↦ x₀ (idx i)
  let B' : Fin m → AΩ.toScheme.IdealSheafData := fun i ↦ B₀ (idx i)
  let W : Fin m → Set AΩ.toScheme := fun i ↦ W₀ (idx i)
  have hW_eq_eFin : ∀ i : Fin m, W i = (eFin i).val :=
    fun i ↦ Classical.choose_spec (hex_idx (eFin i))
  have hW_closed : ∀ i : Fin m, IsClosed (W i) :=
    fun i ↦ (translateSubscheme AΩ (x' i) (B' i)).support.isClosed
  have hW_irred : ∀ i : Fin m, IsIrreducible (W i) :=
    fun i ↦ (hprops₀ (idx i)).2.2.1.isIrreducible_support_translateSubscheme (x' i)
  have hW_antichain : ∀ i j : Fin m, W i ⊆ W j → i = j := by
    intro i j hij
    have hmax_i : Maximal (· ∈ F) (eFin i).val := (Finset.mem_filter.mp (eFin i).property).2
    have hjF : (eFin j).val ∈ F := (Finset.mem_filter.mp (eFin j).property).1
    rw [hW_eq_eFin i, hW_eq_eFin j] at hij
    have hji : (eFin j).val ⊆ (eFin i).val := hmax_i.le_of_ge hjF hij
    exact eFin.injective (Subtype.ext (Set.Subset.antisymm hij hji))
  have hW_union : (⋃ i : Fin m, W i) = ⋃ j : Fin m₀, W₀ j := by
    apply Set.Subset.antisymm
    · exact Set.iUnion_subset fun i ↦ Set.subset_iUnion W₀ (idx i)
    · refine Set.iUnion_subset fun j ↦ ?_
      obtain ⟨s, hs, hjs⟩ := hsub_max j
      refine hjs.trans ?_
      have hs_eq : W (eFin.symm ⟨s, hs⟩) = s := by
        rw [hW_eq_eFin, Equiv.apply_symm_apply]
      rw [← hs_eq]
      exact Set.subset_iUnion W (eFin.symm ⟨s, hs⟩)
  -- Every maximal component `W i` is Galois-invariant.
  let S : Set AΩ.toScheme := pointUnderlying AΩ ''
    (RationalPointsIn AΩ XΩ ∩ (φ.range : Set (RationalPoints AΩ)))
  have hZ_eq : closure S = ⋃ i : Fin m, W i := by
    rw [hW_union, ← hzar₀, zariskiClosure_def]
  have hW_gal : ∀ (σ : Ω ≃ₐ[K] Ω) (i : Fin m),
      (abelianBaseChangeAut A Ω σ).hom '' W i = W i := by
    -- Helper: any `σ` permutes the maximal components `W i`.
    have hperm : ∀ (σ : Ω ≃ₐ[K] Ω) (i : Fin m),
        ∃ k : Fin m, (abelianBaseChangeAut A Ω σ).hom '' W i = W k := by
      intro σ i
      let fσ := (abelianBaseChangeAut A Ω σ).hom
      have hS_img : fσ '' S = S := by
        ext z
        constructor
        · rintro ⟨w, ⟨q, ⟨hqX, ⟨y, rfl⟩⟩, rfl⟩, rfl⟩
          rw [abelianBaseChangeAut_hom_pointUnderlying_baseChangeRationalPointsMap]
          exact ⟨φ y, ⟨hqX, ⟨y, rfl⟩⟩, rfl⟩
        · rintro ⟨q, ⟨hqX, ⟨y, rfl⟩⟩, rfl⟩
          refine ⟨pointUnderlying AΩ (φ y), ⟨φ y, ⟨hqX, ⟨y, rfl⟩⟩, rfl⟩, ?_⟩
          exact abelianBaseChangeAut_hom_pointUnderlying_baseChangeRationalPointsMap A σ y
      have hZ_img : fσ '' closure S = closure S := by
        have hc := fσ.homeomorph.image_closure S
        change fσ '' closure S = closure (fσ '' S) at hc
        rw [hc, hS_img]
      have hsubZ : fσ '' W i ⊆ ⋃ k ∈ (Finset.univ : Finset (Fin m)), W k := by
        have h1 : fσ '' W i ⊆ fσ '' closure S :=
          Set.image_mono (hZ_eq ▸ Set.subset_iUnion W i)
        rw [hZ_img, hZ_eq] at h1
        simpa only [Finset.mem_univ, Set.iUnion_true] using h1
      have hirr : IsIrreducible (fσ '' W i) :=
        (hW_irred i).image fσ fσ.continuous.continuousOn
      obtain ⟨k, -, hik⟩ := isIrreducible_subset_biUnion_closed hirr Finset.univ
        (fun k _ ↦ hW_closed k) hsubZ
      -- Apply the same inclusion for `σ.symm` to `W k`.
      let fσ' := (abelianBaseChangeAut A Ω σ.symm).hom
      have hS_img' : fσ' '' S = S := by
        ext z
        constructor
        · rintro ⟨w, ⟨q, ⟨hqX, ⟨y, rfl⟩⟩, rfl⟩, rfl⟩
          rw [abelianBaseChangeAut_hom_pointUnderlying_baseChangeRationalPointsMap]
          exact ⟨φ y, ⟨hqX, ⟨y, rfl⟩⟩, rfl⟩
        · rintro ⟨q, ⟨hqX, ⟨y, rfl⟩⟩, rfl⟩
          refine ⟨pointUnderlying AΩ (φ y), ⟨φ y, ⟨hqX, ⟨y, rfl⟩⟩, rfl⟩, ?_⟩
          exact abelianBaseChangeAut_hom_pointUnderlying_baseChangeRationalPointsMap A σ.symm y
      have hZ_img' : fσ' '' closure S = closure S := by
        have hc := fσ'.homeomorph.image_closure S
        change fσ' '' closure S = closure (fσ' '' S) at hc
        rw [hc, hS_img']
      have hsubZ' : fσ' '' W k ⊆ ⋃ l ∈ (Finset.univ : Finset (Fin m)), W l := by
        have h1 : fσ' '' W k ⊆ fσ' '' closure S :=
          Set.image_mono (hZ_eq ▸ Set.subset_iUnion W k)
        rw [hZ_img', hZ_eq] at h1
        simpa only [Finset.mem_univ, Set.iUnion_true] using h1
      obtain ⟨l, -, hkl⟩ := isIrreducible_subset_biUnion_closed
        ((hW_irred k).image fσ' fσ'.continuous.continuousOn) Finset.univ
        (fun l _ ↦ hW_closed l) hsubZ'
      have hcomp_id : ∀ z, fσ' (fσ z) = z := fun z ↦ by
        change ((abelianBaseChangeAut A Ω σ).hom ≫ (abelianBaseChangeAut A Ω σ.symm).hom) z = z
        rw [← abelianBaseChangeAut_inv_eq_symm, Iso.hom_inv_id]; rfl
      have hcomp_id' : ∀ z, fσ (fσ' z) = z := fun z ↦ by
        change ((abelianBaseChangeAut A Ω σ.symm).hom ≫ (abelianBaseChangeAut A Ω σ).hom) z = z
        rw [← abelianBaseChangeAut_inv_eq_symm, Iso.inv_hom_id]; rfl
      have hWi_sub_Wl : W i ⊆ W l := fun z hz ↦ by
        have h1 : fσ z ∈ W k := hik ⟨z, hz, rfl⟩
        have h2 : fσ' (fσ z) ∈ W l := hkl ⟨fσ z, h1, rfl⟩
        rwa [hcomp_id] at h2
      have hli : l = i := (hW_antichain i l hWi_sub_Wl).symm
      subst hli
      refine ⟨k, Set.Subset.antisymm hik fun z hz ↦ ?_⟩
      exact ⟨fσ' z, hkl ⟨z, hz, rfl⟩, hcomp_id' z⟩
    intro σ i
    obtain ⟨k, hk⟩ := hperm σ i
    -- Find a point of `S` lying in `W i` and in no other `W j` (`j ≠ i`).
    let U : Set AΩ.toScheme := (⋃ j ∈ Finset.univ.erase i, W j)ᶜ
    have hU_open : IsOpen U :=
      (Finset.finite_toSet _).isClosed_biUnion (fun j _ ↦ hW_closed j) |>.isOpen_compl
    have hnot_sub : ¬ W i ⊆ ⋃ j ∈ Finset.univ.erase i, W j := fun hsub ↦ by
      obtain ⟨j, hj, hij⟩ := isIrreducible_subset_biUnion_closed (hW_irred i)
        (Finset.univ.erase i) (fun j _ ↦ hW_closed j) hsub
      exact (Finset.mem_erase.mp hj).1 (hW_antichain i j hij).symm
    obtain ⟨w, hwWi, hwU⟩ := Set.not_subset.mp hnot_sub
    have hw_cl : w ∈ closure S := hZ_eq ▸ Set.mem_iUnion.mpr ⟨i, hwWi⟩
    obtain ⟨p, hpU, hpS⟩ := mem_closure_iff.mp hw_cl U hU_open hwU
    have hpWi : p ∈ W i := by
      have hpZ : p ∈ ⋃ j : Fin m, W j := hZ_eq ▸ subset_closure hpS
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hpZ
      by_cases hji : j = i
      · exact hji ▸ hj
      · exfalso
        exact hpU (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) hj)
    obtain ⟨q, ⟨-, ⟨y, rfl⟩⟩, rfl⟩ := hpS
    have hpWk : pointUnderlying AΩ (φ y) ∈ W k := by
      rw [← hk]
      exact ⟨pointUnderlying AΩ (φ y), hpWi,
        abelianBaseChangeAut_hom_pointUnderlying_baseChangeRationalPointsMap A σ y⟩
    have hki : k = i := by
      by_contra hne
      exact hpU (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ k⟩) hpWk)
    rwa [hki] at hk
  -- Choose `K`-rational representatives `y i : A(K)` with `φ (y i) = x' i`.
  let y : Fin m → (RationalPoints A) := fun i ↦ Classical.choose (hprops₀ (idx i)).2.1
  have hy_spec : ∀ i : Fin m, φ (y i) = x' i :=
    fun i ↦ Classical.choose_spec (hprops₀ (idx i)).2.1
  -- Show each `B' i` is `Gal(Ω/K)`-invariant and descend it to `B i` over `K`.
  have hB'_gal : ∀ (i : Fin m) (σ : Ω ≃ₐ[K] Ω),
      (B' i).comap (abelianBaseChangeAut A Ω σ).hom = B' i := by
    intro i σ
    refine (hprops₀ (idx i)).2.2.1.comap_iso_eq_of_support_eq (abelianBaseChangeAut A Ω σ) ?_
    ext z
    simp only [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage,
      Set.mem_preimage]
    let T := (translateOver AΩ (x' i)).hom.left
    let Tinv := (translateOver AΩ (-x' i)).hom.left
    have hTTinv : ∀ u : AΩ.toScheme, Tinv (T u) = u := fun u ↦ by
      change ((translateOver AΩ (x' i)).hom.left ≫ (translateOver AΩ (-x' i)).hom.left) u = u
      rw [← Over.comp_left, ← translateOver_inv, Iso.hom_inv_id]; rfl
    have hmem_W : ∀ u : AΩ.toScheme, u ∈ ((B' i).support : Set AΩ.toScheme) ↔ T u ∈ W i :=
      fun u ↦ by
        change u ∈ (B' i).support ↔ T u ∈ (translateSubscheme AΩ (x' i) (B' i)).support
        rw [support_translateSubscheme]
        change u ∈ (B' i).support ↔ Tinv (T u) ∈ (B' i).support
        rw [hTTinv u]
    have hcomm : T ((abelianBaseChangeAut A Ω σ).hom z) =
        (abelianBaseChangeAut A Ω σ).hom (T z) := by
      change ((abelianBaseChangeAut A Ω σ).hom ≫ (translateOver AΩ (x' i)).hom.left) z =
        ((translateOver AΩ (x' i)).hom.left ≫ (abelianBaseChangeAut A Ω σ).hom) z
      rw [← hy_spec i, translateOver_hom_comp_abelianBaseChangeAut]
    change (abelianBaseChangeAut A Ω σ).hom z ∈ ((B' i).support : Set AΩ.toScheme) ↔
      z ∈ ((B' i).support : Set AΩ.toScheme)
    rw [hmem_W, hmem_W, hcomm]
    have hinj := (abelianBaseChangeAut A Ω σ).hom.homeomorph.injective
    constructor
    · intro h
      have h1 : (abelianBaseChangeAut A Ω σ).hom (T z) ∈
          (abelianBaseChangeAut A Ω σ).hom '' W i := by rwa [hW_gal σ i]
      obtain ⟨u, hu, hzu⟩ := h1
      exact hinj hzu ▸ hu
    · intro h
      rw [← hW_gal σ i]
      exact ⟨T z, h, rfl⟩
  let B : Fin m → A.toScheme.IdealSheafData := fun i ↦ (B' i).map (baseChangeProj Ω A)
  have hB_ab : ∀ i : Fin m, IsAbelianSubvariety A (B i) :=
    fun i ↦ (isAbelianSubvariety_map_of_galois_invariant A (B' i) (hprops₀ (idx i)).2.2.1
      (hB'_gal i)).1
  have hB_bc : ∀ i : Fin m, baseChangeSubscheme Ω A (B i) = B' i :=
    fun i ↦ (isAbelianSubvariety_map_of_galois_invariant A (B' i) (hprops₀ (idx i)).2.2.1
      (hB'_gal i)).2
  have htr_bc : ∀ i : Fin m,
      baseChangeSubscheme Ω A (translateSubscheme A (y i) (B i)) =
        translateSubscheme AΩ (x' i) (B' i) := fun i ↦ by
    rw [baseChangeSubscheme_translateSubscheme, hy_spec i, hB_bc i]
  -- Assemble the three conclusions over `K`.
  have hprops : ∀ i : Fin m, y i ∈ RationalPointsIn A X ∧ IsAbelianSubvariety A (B i) ∧
      X ≤ translateSubscheme A (y i) (B i) := fun i ↦ by
    refine ⟨?_, hB_ab i, ?_⟩
    · rw [← mem_rationalPointsIn_baseChangeSubscheme_iff Ω A X (y i), hy_spec i]
      exact (hprops₀ (idx i)).1
    · rw [← baseChangeSubscheme_le_iff (L := Ω) A, htr_bc i]
      exact (hprops₀ (idx i)).2.2.2
  have hcov : RationalPointsIn A X =
      ⋃ i : Fin m, RationalPointsIn A (translateSubscheme A (y i) (B i)) := by
    apply Set.Subset.antisymm
    · intro z hz
      have hzΩ : φ z ∈ RationalPointsIn AΩ XΩ ∩ (φ.range : Set (RationalPoints AΩ)) :=
        ⟨(mem_rationalPointsIn_baseChangeSubscheme_iff Ω A X z).mpr hz, ⟨z, rfl⟩⟩
      rw [hcov₀, Set.mem_iUnion] at hzΩ
      obtain ⟨j, hzj, -⟩ := hzΩ
      obtain ⟨s, hs, hjs⟩ := hsub_max j
      let i : Fin m := eFin.symm ⟨s, hs⟩
      have hWi_eq : W i = s := by rw [hW_eq_eFin, Equiv.apply_symm_apply]
      have hsupp_sub : (translateSubscheme AΩ (x₀ j) (B₀ j)).support ≤
          (translateSubscheme AΩ (x' i) (B' i)).support := by
        change W₀ j ⊆ W i
        rwa [hWi_eq]
      have hid_le : translateSubscheme AΩ (x' i) (B' i) ≤ translateSubscheme AΩ (x₀ j) (B₀ j) := by
        rw [(hprops₀ (idx i)).2.2.1.translateSubscheme_eq_vanishingIdeal_support (x' i),
          (hprops₀ j).2.2.1.translateSubscheme_eq_vanishingIdeal_support (x₀ j)]
        exact Scheme.IdealSheafData.vanishingIdeal_antimono hsupp_sub
      have hzi : φ z ∈ RationalPointsIn AΩ (translateSubscheme AΩ (x' i) (B' i)) :=
        rationalPointsIn_antitone AΩ hid_le hzj
      rw [← htr_bc i, mem_rationalPointsIn_baseChangeSubscheme_iff Ω A] at hzi
      exact Set.mem_iUnion.mpr ⟨i, hzi⟩
    · exact Set.iUnion_subset fun i ↦ rationalPointsIn_antitone A (hprops i).2.2
  have hzar : zariskiClosure A (RationalPointsIn A X) =
      ⋃ i : Fin m, (translateSubscheme A (y i) (B i)).support := by
    apply Set.Subset.antisymm
    · rw [hcov, zariskiClosure_iUnion]
      refine Set.iUnion_mono fun i ↦ ?_
      rw [zariskiClosure_def]
      refine closure_minimal ?_ (translateSubscheme A (y i) (B i)).support.isClosed
      rintro _ ⟨z, hz, rfl⟩
      exact mem_rationalPointsIn_iff_pointUnderlying_mem_support.mp hz
    · intro p hp
      obtain ⟨q, rfl⟩ := (surjective_iff _).mp (surjective_baseChangeProj (L := Ω) A) p
      have hq_in : q ∈ ⋃ i : Fin m, W i := by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
        refine Set.mem_iUnion.mpr ⟨i, ?_⟩
        change q ∈ (translateSubscheme AΩ (x' i) (B' i)).support
        rw [← htr_bc i, baseChangeSubscheme_def, Scheme.IdealSheafData.support_comap]
        exact hi
      have hq_cl : q ∈ closure S := hZ_eq ▸ hq_in
      have hS_pre : S ⊆ baseChangeProj Ω A ⁻¹' (pointUnderlying A '' RationalPointsIn A X) := by
        rintro _ ⟨_, ⟨hzX, ⟨z, rfl⟩⟩, rfl⟩
        rw [Set.mem_preimage, baseChangeProj_pointUnderlying_baseChangeRationalPointsMap]
        exact ⟨z, (mem_rationalPointsIn_baseChangeSubscheme_iff Ω A X z).mp hzX, rfl⟩
      have hcl_pre : closure S ⊆
          baseChangeProj Ω A ⁻¹' zariskiClosure A (RationalPointsIn A X) := by
        rw [zariskiClosure_def]
        refine closure_minimal (hS_pre.trans (Set.preimage_mono subset_closure)) ?_
        exact isClosed_closure.preimage (baseChangeProj Ω A).continuous
      exact hcl_pre hq_cl
  exact ⟨m, y, B, hprops, hcov, hzar⟩

/-- **Division-subgroup Mordell–Lang theorem**: if `Γ₀ ≤ A(Ω)` is finitely generated and
`Γ ≤ (PaperLib.AddSubgroup.divisionSubgroup Γ₀)`, then `X(Ω) ∩ Γ` and its Zariski closure are
  covered by finitely
many abelian cosets `x_i + B_i ⊆ X` with `x_i ∈ X(Ω) ∩ Γ`. -/
@[megatheorem_corollary]
theorem mordellLang_charZero_divisionSubgroup {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    [CharZero Ω] (A : AbelianVariety Ω) (X : A.toScheme.IdealSheafData)
    {Γ Γ₀ : AddSubgroup (RationalPoints A)} (hΓ₀ : Γ₀.FG)
    (hle : Γ ≤ (PaperLib.AddSubgroup.divisionSubgroup Γ₀)) :
    ∃ (m : ℕ) (x : Fin m → (RationalPoints A)) (B : Fin m → A.toScheme.IdealSheafData),
      (∀ i, x i ∈ RationalPointsIn A X ∧ x i ∈ Γ ∧ IsAbelianSubvariety A (B i) ∧
        X ≤ translateSubscheme A (x i) (B i)) ∧
      RationalPointsIn A X ∩ (Γ : Set (RationalPoints A)) =
        ⋃ i, RationalPointsIn A (translateSubscheme A (x i) (B i)) ∩
          (Γ : Set (RationalPoints A)) ∧
      zariskiClosure A (RationalPointsIn A X ∩ (Γ : Set (RationalPoints A))) =
        ⋃ i, (translateSubscheme A (x i) (B i)).support :=
  mordellLang_charZero A X Γ
    ((AddSubgroup.hasFiniteRatRank_iff_le_divisionSubgroup_fg Γ).mpr ⟨Γ₀, hΓ₀, hle⟩)

/-- **Characteristic-zero Mordell–Lang special-locus, coset-free, and simple finiteness**: over an
algebraically closed field `Ω` of characteristic `0`, for any finite-rank subgroup `Γ ≤ A(Ω)`:
1. `((X(Ω) ∩ Γ) \ specialLocus A X).Finite`;
2. `IsCosetFree A X → (X(Ω) ∩ Γ).Finite`;
3. `IsSimple A → X ≠ ⊥ → (X(Ω) ∩ Γ).Finite`. -/
@[megatheorem_corollary]
theorem mordellLang_specialLocus_and_simple {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
    (A : AbelianVariety Ω) (X : A.toScheme.IdealSheafData)
    (Γ : AddSubgroup (RationalPoints A)) (hΓ : HasFiniteRatRank Γ) :
    ((RationalPointsIn A X ∩ (Γ : Set (RationalPoints A))) \ specialLocus A X).Finite ∧
      (IsCosetFree A X → (RationalPointsIn A X ∩ (Γ : Set (RationalPoints A))).Finite) ∧
      (IsSimple A → X ≠ ⊥ → (RationalPointsIn A X ∩ (Γ : Set (RationalPoints A))).Finite) := by
  have hdiff : ((RationalPointsIn A X ∩ (Γ : Set (RationalPoints A))) \ specialLocus A X).Finite
    := by
    obtain ⟨m, x, B, hprops, hcov, _⟩ := mordellLang_charZero A X Γ hΓ
    refine (Set.finite_range x).subset fun y ⟨hyXΓ, hySp⟩ ↦ ?_
    rw [hcov, Set.mem_iUnion] at hyXΓ
    obtain ⟨i, hyi, _⟩ := hyXΓ; obtain ⟨_, _, hBi, hle⟩ := hprops i
    by_cases hzero : B i = zeroSubscheme A
    · rw [hzero, rationalPointsIn_translateSubscheme_zeroSubscheme, Set.mem_singleton_iff] at hyi
      exact ⟨i, hyi.symm⟩
    · have hpos := (isPositiveDimAbelianSubvariety_iff A (B i)).mpr ⟨hBi, hzero⟩
      exact absurd (rationalPointsIn_translateSubscheme_subset_specialLocus hpos hle hyi) hySp
  have hcf : IsCosetFree A X → (RationalPointsIn A X ∩ (Γ : Set (RationalPoints A))).Finite :=
    fun hX ↦ by rwa [(isCosetFree_iff_specialLocus_eq_empty A X).mp hX, Set.sdiff_empty] at hdiff
  exact ⟨hdiff, hcf, fun hA hX ↦ hcf (isCosetFree_of_isSimple_of_ne_bot hA hX)⟩

/-- **Raynaud's Manin–Mumford Theorem** (M. Raynaud, *Sous-variétés d'une variété abélienne et
points de torsion*, in *Arithmetic and Geometry*, Vol. I, Progr. Math. **35**, Birkhäuser,
Boston, MA, 1983, pp. 327–352; curve case *Courbes sur une variété abélienne et points de
torsion*, *Invent. Math.* **71** (1983), no. 1, 207–233, `doi:10.1007/BF01393342`): for every
closed subscheme `X` of an abelian variety `A` over an algebraically closed field `Ω` of
characteristic `0`:
1. there exist finitely many torsion points `t_i ∈ X(Ω) ∩ A(Ω)_tors` and abelian subvarieties
   `B_i ≤ A` such that each `t_i + B_i` is a torsion coset contained in `X`,
   `X(Ω) ∩ A(Ω)_tors = ⋃ i, (t_i + B_i)(Ω) ∩ A(Ω)_tors`, and the Zariski closure of
   `X(Ω) ∩ A(Ω)_tors` in `A` equals `⋃ i, (t_i + B_i).support`;
2. if `X` is coset-free, then `X(Ω) ∩ A(Ω)_tors` is finite. -/
@[megatheorem_corollary]
theorem maninMumford_charZero {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
    (A : AbelianVariety Ω) (X : A.toScheme.IdealSheafData) :
    (∃ (m : ℕ) (t : Fin m → (RationalPoints A)) (B : Fin m → A.toScheme.IdealSheafData),
      (∀ i, t i ∈ RationalPointsIn A X ∧ t i ∈ AddCommGroup.torsion (RationalPoints A) ∧
        IsAbelianSubvariety A (B i) ∧ IsTorsionCoset A (translateSubscheme A (t i) (B i)) ∧
        X ≤ translateSubscheme A (t i) (B i)) ∧
      RationalPointsIn A X ∩ (AddCommGroup.torsion (RationalPoints A) : Set (RationalPoints A)) =
        ⋃ i, RationalPointsIn A (translateSubscheme A (t i) (B i)) ∩
          (AddCommGroup.torsion (RationalPoints A) : Set (RationalPoints A)) ∧
      zariskiClosure A
          (RationalPointsIn A X ∩
            (AddCommGroup.torsion (RationalPoints A) : Set (RationalPoints A))) =
        ⋃ i, (translateSubscheme A (t i) (B i)).support) ∧
      (IsCosetFree A X →
        (RationalPointsIn A X ∩
          (AddCommGroup.torsion (RationalPoints A) : Set (RationalPoints A))).Finite) := by
  have htor := AddSubgroup.hasFiniteRatRank_torsion (RationalPoints A)
  refine ⟨?_, (mordellLang_specialLocus_and_simple A X _ htor).2.1⟩
  obtain ⟨m, t, B, hprops, hcov, hzar⟩ := mordellLang_charZero A X _ htor
  refine ⟨m, t, B, fun i ↦ ?_, hcov, hzar⟩
  obtain ⟨htX, htTor, hBi, hle⟩ := hprops i
  exact ⟨htX, htTor, hBi, (isTorsionCoset_iff A _).mpr ⟨t i, B i, htTor, hBi, rfl⟩, hle⟩

/-- **Arithmetic corollaries of Faltings's subvariety theorem over number fields**: for any closed
subscheme `X` of an abelian variety `A` over an algebraic number field `K`:
1. `(X(K) \ specialLocus A X).Finite`;
2. `IsCosetFree A X → (X(K)).Finite`;
3. for any algebraically closed extension `Ω / K`,
   `IsCosetFree (A.baseChange Ω) (baseChangeSubscheme Ω A X) → (X(K)).Finite`;
4. `IsSimple A → X ≠ ⊥ → (X(K)).Finite`;
5. `IsGeometricallySimple A → X ≠ ⊥ → (X(K)).Finite`. -/
@[megatheorem_corollary]
theorem faltings_abelianSubvariety_corollaries {K : Type u} [Field K] [NumberField K]
    (A : AbelianVariety K) (X : A.toScheme.IdealSheafData) :
    (RationalPointsIn A X \ specialLocus A X).Finite ∧
      (IsCosetFree A X → (RationalPointsIn A X).Finite) ∧
      (∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra K Ω],
        IsCosetFree (A.baseChange Ω) (baseChangeSubscheme Ω A X) →
          (RationalPointsIn A X).Finite) ∧
      (IsSimple A → X ≠ ⊥ → (RationalPointsIn A X).Finite) ∧
      (IsGeometricallySimple A → X ≠ ⊥ → (RationalPointsIn A X).Finite) := by
  have hdiff : (RationalPointsIn A X \ specialLocus A X).Finite := by
    obtain ⟨m, x, B, hprops, hcov, _⟩ := faltings_abelianSubvariety A X
    refine (Set.finite_range x).subset fun y ⟨hyX, hySp⟩ ↦ ?_
    rw [hcov, Set.mem_iUnion] at hyX; obtain ⟨i, hyi⟩ := hyX; obtain ⟨_, hBi, hle⟩ := hprops i
    by_cases hzero : B i = zeroSubscheme A
    · rw [hzero, rationalPointsIn_translateSubscheme_zeroSubscheme, Set.mem_singleton_iff] at hyi
      exact ⟨i, hyi.symm⟩
    · have hpos := (isPositiveDimAbelianSubvariety_iff A (B i)).mpr ⟨hBi, hzero⟩
      exact absurd (rationalPointsIn_translateSubscheme_subset_specialLocus hpos hle hyi) hySp
  have hcf : IsCosetFree A X → (RationalPointsIn A X).Finite := fun hX ↦ by
    rwa [(isCosetFree_iff_specialLocus_eq_empty A X).mp hX, Set.sdiff_empty] at hdiff
  have hgeom : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra K Ω],
      IsCosetFree (A.baseChange Ω) (baseChangeSubscheme Ω A X) →
        (RationalPointsIn A X).Finite := fun Ω _ _ _ hX ↦ by
    have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
    have : AddGroup.FG (RationalPoints A) := mordellWeil_fg A
    let φ := baseChangeRationalPointsMap Ω A
    have hfg : φ.range.FG := AddGroup.fg_of_surjective φ.rangeRestrict_surjective
    have hfin := (mordellLang_specialLocus_and_simple (A.baseChange Ω)
      (baseChangeSubscheme Ω A X) φ.range (AddSubgroup.hasFiniteRatRank_of_fg hfg)).2.1 hX
    refine (hfin.preimage (baseChangeRationalPointsMap_injective Ω A).injOn).subset fun x hx ↦ ?_
    exact ⟨(mem_rationalPointsIn_baseChangeSubscheme_iff Ω A X x).mpr hx, ⟨x, rfl⟩⟩
  refine ⟨hdiff, hcf, hgeom, fun hA hX ↦ hcf (isCosetFree_of_isSimple_of_ne_bot hA hX),
    fun hA hX ↦ hgeom (AlgebraicClosure K) (isCosetFree_of_isSimple_of_ne_bot
      ((isGeometricallySimple_iff A).mp hA (AlgebraicClosure K))
      (baseChangeSubscheme_ne_bot_of_ne_bot (AlgebraicClosure K) hX))⟩

/-- **Base-change Mordell–Lang and Manin–Mumford finiteness for geometrically simple abelian
varieties**: for a geometrically simple abelian variety `A` over a characteristic-`0` field `K`
(in particular any number field), any proper closed `K`-subscheme `X ≠ ⊥`, and any algebraically
closed extension `Ω / K`, the base-changed subscheme `X_Ω` meets every finite-rank subgroup
`Γ ≤ A_Ω(Ω)` — and in particular `A_Ω(Ω)_tors` — in a finite set. -/
@[megatheorem_corollary]
theorem finite_baseChange_of_isGeometricallySimple_of_ne_bot {K Ω : Type u} [Field K]
    [CharZero K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] {A : AbelianVariety K}
    (hA : IsGeometricallySimple A) {X : A.toScheme.IdealSheafData} (hX : X ≠ ⊥) :
    (∀ (Γ : AddSubgroup (RationalPoints (A.baseChange Ω))), HasFiniteRatRank
        Γ →
      (RationalPointsIn (A.baseChange Ω) (baseChangeSubscheme Ω A X) ∩
        (Γ : Set (RationalPoints (A.baseChange Ω)))).Finite) ∧
      (RationalPointsIn (A.baseChange Ω) (baseChangeSubscheme Ω A X) ∩
        (AddCommGroup.torsion (RationalPoints (A.baseChange Ω)) :
          Set (RationalPoints (A.baseChange Ω)))).Finite := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have hfin : ∀ (Γ : AddSubgroup (RationalPoints (A.baseChange Ω))),
      HasFiniteRatRank Γ →
      (RationalPointsIn (A.baseChange Ω) (baseChangeSubscheme Ω A X) ∩
        (Γ : Set (RationalPoints (A.baseChange Ω)))).Finite := fun Γ hΓ ↦
    (mordellLang_specialLocus_and_simple (A.baseChange Ω) (baseChangeSubscheme Ω A X) Γ hΓ).2.2
      ((isGeometricallySimple_iff A).mp hA Ω) (baseChangeSubscheme_ne_bot_of_ne_bot Ω hX)
  exact ⟨hfin, hfin _ (AddSubgroup.hasFiniteRatRank_torsion (RationalPoints (A.baseChange Ω)))⟩

end Corollaries

/-! ### Part 3 — Base-case (under standard Lean axioms) witnesses -/

section BaseCases

/-- Under standard Lean axioms, finite-points base case of `faltings_abelianSubvariety`: over any
field `K`, whenever
`RationalPointsIn A X` is finite, both the coset decomposition and the Zariski closure identity
hold using `0`-dimensional cosets `x_i + {0}`. -/
theorem faltings_abelianSubvariety_of_finite {K : Type u} [Field K]
    (A : AbelianVariety K) {X : A.toScheme.IdealSheafData}
    (hfin : (RationalPointsIn A X).Finite) :
    ∃ (m : ℕ) (x : Fin m → (RationalPoints A)) (B : Fin m → A.toScheme.IdealSheafData),
      (∀ i, x i ∈ RationalPointsIn A X ∧ IsAbelianSubvariety A (B i) ∧
        X ≤ translateSubscheme A (x i) (B i)) ∧
      RationalPointsIn A X = ⋃ i, RationalPointsIn A (translateSubscheme A (x i) (B i)) ∧
      zariskiClosure A (RationalPointsIn A X) =
        ⋃ i, (translateSubscheme A (x i) (B i)).support := by
  classical
  let s := hfin.toFinset
  let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
  let x : Fin (Fintype.card s) → (RationalPoints A) := fun i ↦ (e i).val
  have hset : RationalPointsIn A X = ⋃ i, {x i} := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨fun hy ↦ ⟨e.symm ⟨y, hfin.mem_toFinset.mpr hy⟩, by simp [x]⟩,
      fun ⟨i, hy⟩ ↦ hy ▸ hfin.mem_toFinset.mp (e i).property⟩
  refine ⟨Fintype.card s, x, fun _ ↦ zeroSubscheme A, fun i ↦ ?_, ?_, ?_⟩
  · have hxi : x i ∈ RationalPointsIn A X := hfin.mem_toFinset.mp (e i).property
    refine ⟨hxi, isAbelianSubvariety_zeroSubscheme A, ?_⟩
    rw [translateSubscheme_zeroSubscheme]
    exact mem_rationalPointsIn_iff.mp hxi
  · simpa only [rationalPointsIn_translateSubscheme_zeroSubscheme] using hset
  · rw [hset, zariskiClosure_iUnion]
    simp only [zariskiClosure_singleton]

/-- Base case (under standard Lean axioms) (`m = 0`) of `faltings_abelianSubvariety` for the empty
closed subscheme
`X = ⊤`. -/
theorem faltings_abelianSubvariety_top {K : Type u} [Field K] (A : AbelianVariety K) :
    ∃ (m : ℕ) (x : Fin m → (RationalPoints A)) (B : Fin m → A.toScheme.IdealSheafData),
      (∀ i, x i ∈ RationalPointsIn A ⊤ ∧ IsAbelianSubvariety A (B i) ∧
        ⊤ ≤ translateSubscheme A (x i) (B i)) ∧
      RationalPointsIn A ⊤ = ⋃ i, RationalPointsIn A (translateSubscheme A (x i) (B i)) ∧
      zariskiClosure A (RationalPointsIn A ⊤) =
        ⋃ i, (translateSubscheme A (x i) (B i)).support :=
  ⟨0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, by simp, by simp⟩

/-- Base case (under standard Lean axioms) (`m = 1`) of `faltings_abelianSubvariety` for the origin
closed subscheme
`X = zeroSubscheme A` on any abelian variety `A`. -/
theorem faltings_abelianSubvariety_zeroSubscheme {K : Type u} [Field K] (A : AbelianVariety K) :
    ∃ (m : ℕ) (x : Fin m → (RationalPoints A)) (B : Fin m → A.toScheme.IdealSheafData),
      (∀ i, x i ∈ RationalPointsIn A (zeroSubscheme A) ∧ IsAbelianSubvariety A (B i) ∧
        zeroSubscheme A ≤ translateSubscheme A (x i) (B i)) ∧
      RationalPointsIn A (zeroSubscheme A) =
        ⋃ i, RationalPointsIn A (translateSubscheme A (x i) (B i)) ∧
      zariskiClosure A (RationalPointsIn A (zeroSubscheme A)) =
        ⋃ i, (translateSubscheme A (x i) (B i)).support :=
  ⟨1, fun _ ↦ 0, fun _ ↦ zeroSubscheme A,
    fun _ ↦ ⟨by simp, isAbelianSubvariety_zeroSubscheme A, by simp⟩,
    by simp,
    by rw [rationalPointsIn_zeroSubscheme, zariskiClosure_singleton]; simp [Set.iUnion_const]⟩

/-- Concrete nontrivial dimension-`1` witness under standard Lean axioms for
`faltings_abelianSubvariety` on the
elliptic curve `y² = x³ - x` over `ℚ` at `X = zeroSubscheme E`. -/
theorem exists_nontrivial_faltings_abelianSubvariety_zeroSubscheme :
    ∃ (E : AbelianVariety ℚ), E.dim = 1 ∧
      ∃ (m : ℕ) (x : Fin m → (RationalPoints E)) (B : Fin m → E.toScheme.IdealSheafData),
        0 < m ∧
        (∀ i, x i ∈ RationalPointsIn E (zeroSubscheme E) ∧ IsAbelianSubvariety E (B i) ∧
          zeroSubscheme E ≤ translateSubscheme E (x i) (B i)) ∧
        RationalPointsIn E (zeroSubscheme E) =
          ⋃ i, RationalPointsIn E (translateSubscheme E (x i) (B i)) ∧
        zariskiClosure E (RationalPointsIn E (zeroSubscheme E)) =
          ⋃ i, (translateSubscheme E (x i) (B i)).support := by
  let W : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩
  have hW : W.IsElliptic := ⟨Ne.isUnit <| by
    norm_num [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]⟩
  let E : AbelianVariety ℚ := @WeierstrassCurve.toAbelianVariety ℚ _ W hW
  exact ⟨E, @WeierstrassCurve.dim_toAbelianVariety ℚ _ W hW,
    1, fun _ ↦ 0, fun _ ↦ zeroSubscheme E, Nat.one_pos,
    fun _ ↦ ⟨by simp, isAbelianSubvariety_zeroSubscheme E, by simp⟩,
    by simp,
    by rw [rationalPointsIn_zeroSubscheme, zariskiClosure_singleton]; simp [Set.iUnion_const]⟩

/-- Base case (under standard Lean axioms) of `faltings_abelianSubvariety` on the `0`-dimensional
trivial abelian
variety `trivial K` for any closed subscheme `X`. -/
theorem faltings_abelianSubvariety_trivial (K : Type u) [Field K]
    (X : (trivial K).toScheme.IdealSheafData) :
    ∃ (m : ℕ) (x : Fin m →(RationalPoints  (trivial K)))
      (B : Fin m → (trivial K).toScheme.IdealSheafData),
      (∀ i, x i ∈ RationalPointsIn (trivial K) X ∧ IsAbelianSubvariety (trivial K) (B i) ∧
        X ≤ translateSubscheme (trivial K) (x i) (B i)) ∧
      RationalPointsIn (trivial K) X =
        ⋃ i, RationalPointsIn (trivial K) (translateSubscheme (trivial K) (x i) (B i)) ∧
      zariskiClosure (trivial K) (RationalPointsIn (trivial K) X) =
        ⋃ i, (translateSubscheme (trivial K) (x i) (B i)).support := by
  have : Subsingleton (RationalPoints (trivial K)) :=
    subsingleton_rationalPoints_of_dim_eq_zero (dim_trivial K)
  exact faltings_abelianSubvariety_of_finite (trivial K) (Set.toFinite _)

/-- Under standard Lean axioms, finite-intersection base case of `mordellLang_charZero`: over any
field `Ω`, whenever
`X(Ω) ∩ Γ` is finite, both the coset decomposition and the Zariski closure identity hold using
`0`-dimensional cosets `x_i + {0}`. -/
theorem mordellLang_charZero_of_finite {Ω : Type u} [Field Ω]
    (A : AbelianVariety Ω) {X : A.toScheme.IdealSheafData}
    {Γ : AddSubgroup (RationalPoints A)}
    (hfin : (RationalPointsIn A X ∩ (Γ : Set (RationalPoints A))).Finite) :
    ∃ (m : ℕ) (x : Fin m → (RationalPoints A)) (B : Fin m → A.toScheme.IdealSheafData),
      (∀ i, x i ∈ RationalPointsIn A X ∧ x i ∈ Γ ∧ IsAbelianSubvariety A (B i) ∧
        X ≤ translateSubscheme A (x i) (B i)) ∧
      RationalPointsIn A X ∩ (Γ : Set (RationalPoints A)) =
        ⋃ i, RationalPointsIn A (translateSubscheme A (x i) (B i)) ∩
          (Γ : Set (RationalPoints A)) ∧
      zariskiClosure A (RationalPointsIn A X ∩ (Γ : Set (RationalPoints A))) =
        ⋃ i, (translateSubscheme A (x i) (B i)).support := by
  classical
  let s := hfin.toFinset
  let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
  let x : Fin (Fintype.card s) → (RationalPoints A) := fun i ↦ (e i).val
  have hset : RationalPointsIn A X ∩ (Γ : Set (RationalPoints A)) = ⋃ i, {x i} := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨fun hy ↦ ⟨e.symm ⟨y, hfin.mem_toFinset.mpr hy⟩, by simp [x]⟩,
      fun ⟨i, hy⟩ ↦ hy ▸ hfin.mem_toFinset.mp (e i).property⟩
  refine ⟨Fintype.card s, x, fun _ ↦ zeroSubscheme A, fun i ↦ ?_, ?_, ?_⟩
  · have hxi := hfin.mem_toFinset.mp (e i).property
    refine ⟨hxi.1, hxi.2, isAbelianSubvariety_zeroSubscheme A, ?_⟩
    rw [translateSubscheme_zeroSubscheme]; exact mem_rationalPointsIn_iff.mp hxi.1
  · ext y
    simp only [Set.mem_iUnion, rationalPointsIn_translateSubscheme_zeroSubscheme, Set.mem_inter_iff,
      Set.mem_singleton_iff]
    refine ⟨fun hy ↦ ⟨e.symm ⟨y, hfin.mem_toFinset.mpr hy⟩, by simp [x], hy.2⟩, ?_⟩
    rintro ⟨i, rfl, _⟩; exact hfin.mem_toFinset.mp (e i).property
  · rw [hset, zariskiClosure_iUnion]; simp only [zariskiClosure_singleton]

/-- Base case (under standard Lean axioms) (`m = 0`) of `mordellLang_charZero` for the empty closed
subscheme
`X = ⊤`. -/
theorem mordellLang_charZero_top {Ω : Type u} [Field Ω] (A : AbelianVariety Ω)
    (Γ : AddSubgroup (RationalPoints A)) :
    ∃ (m : ℕ) (x : Fin m → (RationalPoints A)) (B : Fin m → A.toScheme.IdealSheafData),
      (∀ i, x i ∈ RationalPointsIn A ⊤ ∧ x i ∈ Γ ∧ IsAbelianSubvariety A (B i) ∧
        ⊤ ≤ translateSubscheme A (x i) (B i)) ∧
      RationalPointsIn A ⊤ ∩ (Γ : Set (RationalPoints A)) =
        ⋃ i, RationalPointsIn A (translateSubscheme A (x i) (B i)) ∩
          (Γ : Set (RationalPoints A)) ∧
      zariskiClosure A (RationalPointsIn A ⊤ ∩ (Γ : Set (RationalPoints A))) =
        ⋃ i, (translateSubscheme A (x i) (B i)).support :=
  ⟨0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, by simp, by simp⟩

/-- Base case (under standard Lean axioms) of `mordellLang_charZero` for the trivial subgroup `Γ =
⊥`. -/
theorem mordellLang_charZero_bot_subgroup {Ω : Type u} [Field Ω] (A : AbelianVariety Ω)
    (X : A.toScheme.IdealSheafData) :
    ∃ (m : ℕ) (x : Fin m → (RationalPoints A)) (B : Fin m → A.toScheme.IdealSheafData),
      (∀ i, x i ∈ RationalPointsIn A X ∧ x i ∈ (⊥ : AddSubgroup (RationalPoints A)) ∧
        IsAbelianSubvariety A (B i) ∧ X ≤ translateSubscheme A (x i) (B i)) ∧
      RationalPointsIn A X ∩ ((⊥ : AddSubgroup (RationalPoints A)) : Set (RationalPoints A)) =
        ⋃ i, RationalPointsIn A (translateSubscheme A (x i) (B i)) ∩
          ((⊥ : AddSubgroup (RationalPoints A)) : Set (RationalPoints A)) ∧
      zariskiClosure A
          (RationalPointsIn A X ∩ ((⊥ : AddSubgroup (RationalPoints A)) : Set (RationalPoints A))) =
        ⋃ i, (translateSubscheme A (x i) (B i)).support :=
  mordellLang_charZero_of_finite A ((Set.finite_singleton (0 : (RationalPoints A))).subset
    fun _ hx ↦ Set.mem_singleton_iff.mpr hx.2)

/-- Base case (under standard Lean axioms) of `mordellLang_charZero` for the origin closed subscheme
`X = zeroSubscheme A` and any subgroup `Γ ≤ A(Ω)`. -/
theorem mordellLang_charZero_zeroSubscheme {Ω : Type u} [Field Ω] (A : AbelianVariety Ω)
    (Γ : AddSubgroup (RationalPoints A)) :
    ∃ (m : ℕ) (x : Fin m → (RationalPoints A)) (B : Fin m → A.toScheme.IdealSheafData),
      (∀ i, x i ∈ RationalPointsIn A (zeroSubscheme A) ∧ x i ∈ Γ ∧
        IsAbelianSubvariety A (B i) ∧ zeroSubscheme A ≤ translateSubscheme A (x i) (B i)) ∧
      RationalPointsIn A (zeroSubscheme A) ∩ (Γ : Set (RationalPoints A)) =
        ⋃ i, RationalPointsIn A (translateSubscheme A (x i) (B i)) ∩
          (Γ : Set (RationalPoints A)) ∧
      zariskiClosure A (RationalPointsIn A (zeroSubscheme A) ∩ (Γ : Set (RationalPoints A))) =
        ⋃ i, (translateSubscheme A (x i) (B i)).support :=
  mordellLang_charZero_of_finite A (by rw [rationalPointsIn_zeroSubscheme]; exact
    (Set.finite_singleton 0).inter_of_left _)

end BaseCases

/-! ### Part 4 — Under standard Lean axioms, hypothesis-sharpness counterexamples -/

section Sharpness

private lemma infinite_rationalPoints_curve37a1 :
    Infinite (RationalPoints (TauCeti.WorkedExamples.curve37a1.baseChange ℚ).toAbelianVariety) := by
  let W : WeierstrassCurve ℚ := TauCeti.WorkedExamples.curve37a1.baseChange ℚ
  have hinj : Function.Injective (fun n : ℕ ↦ n • TauCeti.WorkedExamples.curve37a1Point) :=
    injective_nsmul_iff_not_isOfFinAddOrder.mpr
      TauCeti.WorkedExamples.not_isOfFinAddOrder_curve37a1Point
  have : Infinite W.toAffine.Point := Infinite.of_injective _ hinj
  exact Infinite.of_injective (toAbelianVarietyRationalPointsAddEquiv W).symm
    (toAbelianVarietyRationalPointsAddEquiv W).symm.injective

private lemma secondFactor_spec {K : Type u} [Field K] (E : AbelianVariety K) (hdim : E.dim = 1) :
    let j : E ⟶ E.prod E := AbelianVariety.prod.lift (1 : E ⟶ E) (𝟙 E)
    let X : (E.prod E).toScheme.IdealSheafData := (Hom.toSchemeHom j).ker
    IsClosedImmersion (Hom.toSchemeHom j) ∧
      X ≠ ⊥ ∧ ¬ IsCosetFree (E.prod E) X ∧ ¬ IsSimple (E.prod E) ∧
      Function.Injective (RationalPoints.map j) := by
  intro j X
  have hdim_ne : E.dim ≠ 0 := by rw [hdim]; exact one_ne_zero
  have hsec :
      Hom.toSchemeHom j ≫ Hom.toSchemeHom (AbelianVariety.prod.snd E E) = 𝟙 E.toScheme := by
    rw [← Hom.toSchemeHom_comp, AbelianVariety.prod.lift_snd, Hom.toSchemeHom_id]
  have : IsSeparated (Hom.toSchemeHom (AbelianVariety.prod.snd E E)) := by
    have : IsSeparated (Hom.toSchemeHom (AbelianVariety.prod.snd E E) ≫ E.toOver.hom) := by
      rw [Over.w]; infer_instance
    exact IsSeparated.of_comp (Hom.toSchemeHom (AbelianVariety.prod.snd E E)) E.toOver.hom
  have hci : IsClosedImmersion (Hom.toSchemeHom j) :=
    (Hom.toSchemeHom j).isClosedImmersion_of_comp_eq_id hsec
  have hpos : IsPositiveDimAbelianSubvariety (E.prod E) X :=
    (isPositiveDimAbelianSubvariety_def (E.prod E) X).mpr ⟨E, j, hdim_ne, hci, rfl⟩
  have hne : X ≠ ⊥ := fun hbot ↦ by
    have : IsIso (Hom.toSchemeHom j) := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr hbot
    have heq : E.dim = (E.prod E).dim :=
      (asIso (Hom.toSchemeHom j)).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq
    rw [dim_prod, hdim] at heq; exact absurd heq (by decide)
  have hnotcf : ¬ IsCosetFree (E.prod E) X := fun hcf ↦
    (isCosetFree_iff (E.prod E) X).mp hcf 0 X hpos (by rw [translateSubscheme_zero])
  have hnotsimp : ¬ IsSimple (E.prod E) := fun hsimp ↦
    hnotcf (isCosetFree_of_isSimple_of_ne_bot hsimp hne)
  have hinj : Function.Injective (RationalPoints.map j) :=
    Function.LeftInverse.injective (g := RationalPoints.map (AbelianVariety.prod.snd E E))
      fun x ↦ by
        change
          ((RationalPoints.map (AbelianVariety.prod.snd E E)).comp (RationalPoints.map j)) x = x
        rw [← RationalPoints.map_comp, AbelianVariety.prod.lift_snd, RationalPoints.map_id]; rfl
  exact ⟨hci, hne, hnotcf, hnotsimp, hinj⟩

/-- **Sharpness of `IsCosetFree` and `IsSimple` for rational-point finiteness**: on `E.prod E` for
Cremona's elliptic curve `37a1` (`y² + y = x³ - x`) over `ℚ`, the proper closed subscheme
`X = ker (prod.lift 1 (𝟙 E))` satisfies `X ≠ ⊥`, `¬ IsCosetFree (E.prod E) X`,
`¬ IsSimple (E.prod E)`, and `(RationalPointsIn (E.prod E) X).Infinite`. -/
theorem exists_rat_product_proper_subscheme_infinite_rationalPoints :
    ∃ (E : AbelianVariety ℚ) (X : (E.prod E).toScheme.IdealSheafData),
      E.dim = 1 ∧ X = (Hom.toSchemeHom (AbelianVariety.prod.lift (1 : E ⟶ E) (𝟙 E))).ker ∧
      X ≠ ⊥ ∧ ¬ IsCosetFree (E.prod E) X ∧ ¬ IsSimple (E.prod E) ∧
      (RationalPointsIn (E.prod E) X).Infinite := by
  let W : WeierstrassCurve ℚ := TauCeti.WorkedExamples.curve37a1.baseChange ℚ
  let E : AbelianVariety ℚ := W.toAbelianVariety
  have hdim : E.dim = 1 := W.dim_toAbelianVariety
  obtain ⟨hci, hne, hnotcf, hnotsimp, hinj⟩ := secondFactor_spec E hdim
  have : Infinite (RationalPoints E) := infinite_rationalPoints_curve37a1
  refine ⟨E, (Hom.toSchemeHom (AbelianVariety.prod.lift (1 : E ⟶ E) (𝟙 E))).ker, hdim, rfl, hne,
    hnotcf, hnotsimp, ?_⟩
  rw [rationalPointsIn_ker_eq_range_map (AbelianVariety.prod.lift (1 : E ⟶ E) (𝟙 E))]
  exact Set.infinite_range_of_injective hinj

/-- **Sharpness of `X ≠ ⊥` for geometrically simple finiteness**: Cremona's elliptic curve
`37a1` (`y² + y = x³ - x`) over `ℚ` is `1`-dimensional, simple, and geometrically simple, yet
its full ambient subscheme `⊥` has infinitely many `ℚ`-rational points. -/
theorem exists_rat_geometricallySimple_infinite_rationalPoints :
    ∃ (E : AbelianVariety ℚ), E.dim = 1 ∧ IsSimple E ∧ IsGeometricallySimple E ∧
      (RationalPointsIn E ⊥).Infinite := by
  let W : WeierstrassCurve ℚ := TauCeti.WorkedExamples.curve37a1.baseChange ℚ
  let E : AbelianVariety ℚ := W.toAbelianVariety
  have : Infinite (RationalPoints E) := infinite_rationalPoints_curve37a1
  refine ⟨E, W.dim_toAbelianVariety, isSimple_toAbelianVariety W,
    isGeometricallySimple_toAbelianVariety W, ?_⟩
  rw [rationalPointsIn_bot]; exact Set.infinite_univ

/-- **Sharpness of `IsCosetFree` for Manin–Mumford and Mordell–Lang finiteness**: on `E.prod E`
for `y² = x³ - x` base-changed to `Ω = AlgebraicClosure ℚ`, the proper closed subscheme
`X = ker (prod.lift 1 (𝟙 E))` satisfies `X ≠ ⊥`, `¬ IsCosetFree (E.prod E) X`, and contains
infinitely many torsion points of `(E.prod E)(Ω)`. -/
theorem exists_algClosed_proper_subscheme_infinite_torsion :
    ∃ (E : AbelianVariety (AlgebraicClosure ℚ)) (X : (E.prod E).toScheme.IdealSheafData),
      E.dim = 1 ∧ X = (Hom.toSchemeHom (AbelianVariety.prod.lift (1 : E ⟶ E) (𝟙 E))).ker ∧
      X ≠ ⊥ ∧ ¬ IsCosetFree (E.prod E) X ∧
      (RationalPointsIn (E.prod E) X ∩
        (AddCommGroup.torsion (RationalPoints (E.prod E)) :
          Set (RationalPoints (E.prod E)))).Infinite := by
  classical
  let W : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩
  have hW : W.IsElliptic := ⟨Ne.isUnit <| by
    norm_num [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]⟩
  let Ω := AlgebraicClosure ℚ
  let W' : WeierstrassCurve Ω := W.map (algebraMap ℚ Ω)
  let E : AbelianVariety Ω := (@WeierstrassCurve.toAbelianVariety ℚ _ W hW).baseChange Ω
  have hdim : E.dim = 1 := by
    rw [dim_baseChange]
    exact @WeierstrassCurve.dim_toAbelianVariety ℚ _ W hW
  obtain ⟨hci, hne, hnotcf, _, hinj⟩ := secondFactor_spec E hdim
  let j : E ⟶ E.prod E := AbelianVariety.prod.lift (1 : E ⟶ E) (𝟙 E)
  have hinfTorW' : Infinite (AddCommGroup.torsion W'.toAffine.Point) := by
    by_contra hnotinf
    have : Finite (AddCommGroup.torsion W'.toAffine.Point) := not_infinite_iff_finite.mp hnotinf
    let N : ℕ := Nat.card (AddCommGroup.torsion W'.toAffine.Point) + 1
    have hNpos : 0 < N := Nat.succ_pos _
    have hNchar : ((N : ℤ) : Ω) ≠ 0 := by
      rw [Int.cast_natCast]
      exact Nat.cast_ne_zero.mpr hNpos.ne'
    have hinjN : Function.Injective
        (fun x : AddSubgroup.torsionBy W'.toAffine.Point (N : ℤ) ↦
          (⟨x.val, by
            rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
            refine ⟨N, hNpos, ?_⟩
            have hx : (N : ℤ) • x.val = 0 := x.property
            rwa [natCast_zsmul] at hx⟩ : AddCommGroup.torsion W'.toAffine.Point)) :=
      fun x y h ↦ Subtype.ext
        (congrArg (Subtype.val : AddCommGroup.torsion W'.toAffine.Point → _) h)
    have hle : Nat.card (AddSubgroup.torsionBy W'.toAffine.Point (N : ℤ)) ≤
        Nat.card (AddCommGroup.torsion W'.toAffine.Point) :=
      Nat.card_le_card_of_injective _ hinjN
    rw [W'.natCard_torsionBy hNchar, Int.natAbs_natCast] at hle
    have hsq : N ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
    omega
  let e : (RationalPoints E) ≃+ W'.toAffine.Point :=
    (RationalPoints.ofIso
      (@WeierstrassCurve.toAbelianVarietyBaseChangeIso ℚ _ W hW Ω _ _)).symm.trans
      (toAbelianVarietyRationalPointsAddEquiv W')
  let f : AddCommGroup.torsion W'.toAffine.Point →(RationalPoints  (E.prod E)) :=
    fun x ↦ RationalPoints.map j (e.symm x.val)
  have hf_inj : Function.Injective f := fun x y hxy ↦
    Subtype.ext (e.symm.injective (hinj hxy))
  refine ⟨E, (Hom.toSchemeHom j).ker, hdim, rfl, hne, hnotcf, ?_⟩
  refine (Set.infinite_range_of_injective hf_inj).mono ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [rationalPointsIn_ker_eq_range_map j]
    exact ⟨e.symm x.val, rfl⟩
  · obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
      ((AddCommGroup.mem_torsion x.val).mp x.property)
    exact (AddCommGroup.mem_torsion _).mpr <| isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨n, hn, by rw [← map_nsmul, ← map_nsmul, hnx, map_zero, map_zero]⟩

end Sharpness

end

end PaperLib.AlgebraicGeometry.AbelianVariety
