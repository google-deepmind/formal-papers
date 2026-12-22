/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Category.StarAlgCat.Adjunction
public import PaperLib.Analysis.OperatorAlgebraClassification.IntCrossedProduct
public import PaperLib.Analysis.OperatorSpace.KadisonSchwarz
public import Mathlib.GroupTheory.PresentedGroup
public import TauCeti.Analysis.CStarAlgebra.Quotient

import PaperLib.Analysis.OperatorSpace.Choi
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Data.Finsupp.Encodable
import Mathlib.SetTheory.Cardinal.Free
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.Matrix.Order

/-!
# Universal Group and Spherical $C^*$-Algebras and Concrete $2 \times 2$ Block Dilations

Constructions of universal unital $C^*$-algebras, explicit $2 \times 2$ block dilations,
and universal unital completely positive (UCP) map constructors:

1. **Universal full group $C^*$-algebras (`CStarAlgebra.FullGroupCStar G`)**: built via
   `CStarAlgebra.EnvelopingCStar` on `MonoidAlgebra ℂ G` (using `GroupStarAlgebra`), with
   `FullGroupCStar.ofGroup`, universe-polymorphic `FullGroupCStar.lift`, `hom_ext`, nontriviality,
   and separability (`separableSpace_fullGroupCStar_of_countable`). Specialized to
   `FreeGroupCStar d` (`freeUnitaryTuple d`) and `FreeSymmetryCStar d` (`freeSymmetryTuple d`).
2. **Universal spherical $C^*$-algebra (`CStarAlgebra.SphericalCStar d`)**: realized as
   `UniversalContractionCStar d ⧸ sphericalIdeal d`, with `sphericalGen d`,
   `sum_star_mul_sphericalGen`, universe-polymorphic `SphericalCStar.lift`, `hom_ext`,
   nontriviality ($d \ge 1$), and separability.
3. **Concrete $2 \times 2$ block dilations and universal UCP maps**: `symmetryDilation`,
   `halmosUnitaryDilation`, `sphericalDilation`, `CStarMatrix.topLeftCP`, and
   `FreeSymmetryCStar.exists_ucp_map_tuple`, `FreeGroupCStar.exists_ucp_map_tuple`,
   `SphericalCStar.exists_ucp_map_tuple`.

## Main declarations

- `CStarAlgebra.FullGroupCStar`, `CStarAlgebra.FullGroupCStar.ofGroup`,
  `CStarAlgebra.FullGroupCStar.lift`, `CStarAlgebra.FullGroupCStar.lift_ofGroup`,
  `CStarAlgebra.FullGroupCStar.hom_ext`, `CStarAlgebra.separableSpace_fullGroupCStar_of_countable`.
- `CStarAlgebra.FreeGroupCStar`, `CStarAlgebra.freeUnitaryTuple`,
  `CStarAlgebra.FreeGroupCStar.lift`, `CStarAlgebra.FreeSymmetryGroup`,
  `CStarAlgebra.FreeSymmetryCStar`, `CStarAlgebra.freeSymmetryTuple`,
  `CStarAlgebra.FreeSymmetryCStar.lift`.
- `CStarAlgebra.UniversalContractionCStar`, `CStarAlgebra.SphericalCStar`,
  `CStarAlgebra.sphericalGen`, `CStarAlgebra.sum_star_mul_sphericalGen`,
  `CStarAlgebra.SphericalCStar.lift`, `CStarAlgebra.SphericalCStar.hom_ext`.
- `CStarAlgebra.symmetryDilation`, `CStarAlgebra.halmosUnitaryDilation`,
  `CStarAlgebra.sphericalDilation`, `CStarMatrix.topLeftCP`,
  `CStarAlgebra.FreeSymmetryCStar.exists_ucp_map_tuple`,
  `CStarAlgebra.FreeGroupCStar.exists_ucp_map_tuple`,
  `CStarAlgebra.SphericalCStar.exists_ucp_map_tuple`.

## Source correspondence

- Universal group and spherical $C^*$-algebras and $2 \times 2$ block dilations supporting
  operator-space and lifting-theoretic applications in `PaperLib.Analysis.OperatorSpace`.

## References

* Douglas Farenick, Chi-Kwong Li, Sushil Singla, *Geometry of essential matrix ranges and the
  Smith–Ward problem for operator systems*, arXiv:2510.08322 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Set TopologicalSpace
open scoped CStarAlgebra ComplexOrder GroupStarAlgebra MatrixOrder

universe u w

/-! ### Private Helpers -/

private lemma norm_one_le_one_cstar {B : Type*} [CStarAlgebra B] : ‖(1 : B)‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial B with _ | _
  · rw [Subsingleton.elim (1 : B) 0, norm_zero]; exact zero_le_one
  · rw [norm_one]

private lemma norm_unitary_le_one {B : Type*} [CStarAlgebra B] (u : unitary B) :
    ‖(u : B)‖ ≤ 1 := by
  have hsq : ‖(u : B)‖ * ‖(u : B)‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self, Unitary.coe_star_mul_self]; exact norm_one_le_one_cstar
  nlinarith [norm_nonneg (u : B)]

private lemma exists_rat_complex_dist_lt (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℚ × ℚ, ‖z - ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)‖ < ε := by
  obtain ⟨a, ha₁, ha₂⟩ := exists_rat_btwn (sub_lt_self z.re (by linarith : (0 : ℝ) < ε / 2))
  obtain ⟨b, hb₁, hb₂⟩ := exists_rat_btwn (sub_lt_self z.im (by linarith : (0 : ℝ) < ε / 2))
  refine ⟨(a, b), ?_⟩
  have hre : ‖((z.re - (a : ℝ) : ℝ) : ℂ)‖ < ε / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  have him : ‖((z.im - (b : ℝ) : ℝ) : ℂ) * Complex.I‖ < ε / 2 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hdeq : z - ((a : ℂ) + (b : ℂ) * Complex.I) =
      ((z.re - (a : ℝ) : ℝ) : ℂ) + ((z.im - (b : ℝ) : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [sub_eq_add_neg]
  rw [hdeq]; exact (norm_add_le _ _).trans_lt (by linarith)

private lemma separableSpace_of_dense_span_countable {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [Countable ι]
    (f : ι → E) (hf : Dense (Submodule.span ℂ (Set.range f) : Set E)) :
    SeparableSpace E := by
  classical
  let φ : (ι →₀ ℚ × ℚ) → E := fun g ↦
    g.sum fun i q ↦ ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I) • f i
  refine ⟨⟨Set.range φ, Set.countable_range φ, ?_⟩⟩
  have hsub : (Submodule.span ℂ (Set.range f) : Set E) ⊆ closure (Set.range φ) := by
    intro x hx
    rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hx
    obtain ⟨c, rfl⟩ := hx
    refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
    by_cases hsupp : c.support = ∅
    · refine ⟨φ 0, ⟨0, rfl⟩, ?_⟩
      have hc0 : c = 0 := Finsupp.support_eq_empty.mp hsupp
      subst hc0; simpa [φ] using hε
    · have hcard : 0 < (c.support.card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hsupp))
      have hpick : ∀ i ∈ c.support, ∃ q : ℚ × ℚ,
          ‖c i - ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I)‖ <
            ε / ((c.support.card : ℝ) * (‖f i‖ + 1)) := fun i _ ↦
        exists_rat_complex_dist_lt (c i) (div_pos hε (mul_pos hcard (by positivity)))
      choose q hq using hpick
      let g : ι →₀ ℚ × ℚ :=
        Finsupp.onFinset c.support (fun i ↦ if hi : i ∈ c.support then q i hi else 0)
          (fun i hi ↦ by by_contra hmem; simp [hmem] at hi)
      refine ⟨φ g, ⟨g, rfl⟩, ?_⟩
      have hsum_g : φ g = ∑ i ∈ c.support, (((g i).1 : ℂ) + ((g i).2 : ℂ) * Complex.I) • f i := by
        dsimp only [φ]; rw [Finsupp.sum]
        exact Finset.sum_subset Finsupp.support_onFinset_subset fun i _ hi ↦ by
          have hgi : g i = 0 := Finsupp.notMem_support_iff.mp hi; simp [hgi]
      rw [dist_eq_norm, Finsupp.sum, hsum_g, ← Finset.sum_sub_distrib]
      calc ‖∑ i ∈ c.support, (c i • f i - (((g i).1 : ℂ) + ((g i).2 : ℂ) * Complex.I) • f i)‖
          ≤ ∑ i ∈ c.support, ‖c i • f i - (((g i).1 : ℂ) + ((g i).2 : ℂ) * Complex.I) • f i‖ :=
            norm_sum_le _ _
        _ < ∑ _i ∈ c.support, (ε / (c.support.card : ℝ)) := by
            refine Finset.sum_lt_sum_of_nonempty (Finset.ne_empty_iff_nonempty.mp hsupp)
              fun i hi ↦ ?_
            have hgi : g i = q i hi := by
              dsimp only [g]; rw [Finsupp.onFinset_apply, dite_eq_left hi]
            rw [hgi, ← sub_smul, norm_smul]
            have hpos : 0 < ‖f i‖ + 1 := by positivity
            calc ‖c i - ((q i hi).1 + (q i hi).2 * Complex.I)‖ * ‖f i‖
                ≤ ‖c i - ((q i hi).1 + (q i hi).2 * Complex.I)‖ * (‖f i‖ + 1) :=
                  mul_le_mul_of_nonneg_left (lt_add_one _).le (norm_nonneg _)
              _ < (ε / ((c.support.card : ℝ) * (‖f i‖ + 1))) * (‖f i‖ + 1) :=
                  mul_lt_mul_of_pos_right (hq i hi) hpos
              _ = ε / (c.support.card : ℝ) := by field_simp [hcard.ne', hpos.ne']
        _ = ε := by rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard.ne']
  exact fun x ↦ closure_minimal hsub isClosed_closure (hf.closure_eq.symm ▸ Set.mem_univ x)

private lemma monoidAlgebra_eq_sum_single {M : Type*} (x : MonoidAlgebra ℂ M) :
    x = ∑ g ∈ x.coeff.support, MonoidAlgebra.single g (x.coeff g) := by
  apply MonoidAlgebra.coeff_injective
  have hsum : ∀ (s : Finset M) (f : M → MonoidAlgebra ℂ M),
      (∑ g ∈ s, f g).coeff = ∑ g ∈ s, (f g).coeff := by
    intro s f; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, MonoidAlgebra.coeff_add, ih]
  rw [hsum]; simpa [Finsupp.sum] using (Finsupp.sum_single x.coeff).symm

/-! ### Section 1: Universal Full Group $C^*$-Algebras -/

namespace CStarAlgebra

section FullGroupCStar

/-- The $\ell^1$ bounding function $x \mapsto \sum_{g \in \mathrm{supp}(x)} \|x_g\|$ on
`MonoidAlgebra ℂ G`. -/
def groupL1Bound {G : Type u} (x : MonoidAlgebra ℂ G) : ℝ := ∑ g ∈ x.coeff.support, ‖x.coeff g‖

/-- `groupL1Bound` is pointwise nonnegative. -/
theorem groupL1Bound_nonneg {G : Type u} (x : MonoidAlgebra ℂ G) : 0 ≤ groupL1Bound x :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Every unitary representation `ρ : G →* unitary B` into a unital $C^*$-algebra induces a
$*$-homomorphism on `MonoidAlgebra ℂ G` bounded pointwise by `groupL1Bound`. -/
theorem norm_liftUnitary_le_groupL1Bound {G : Type u} [Group G] {B : Type w} [CStarAlgebra B]
    (ρ : G →* unitary B) (x : MonoidAlgebra ℂ G) :
    ‖MonoidAlgebra.liftUnitary ℂ ρ x‖ ≤ groupL1Bound x := by
  conv_lhs => rw [monoidAlgebra_eq_sum_single x]
  rw [map_sum]
  calc ‖∑ g ∈ x.coeff.support, MonoidAlgebra.liftUnitary ℂ ρ (MonoidAlgebra.single g (x.coeff g))‖
      ≤ ∑ g ∈ x.coeff.support,
          ‖MonoidAlgebra.liftUnitary ℂ ρ (MonoidAlgebra.single g (x.coeff g))‖ := norm_sum_le _ _
    _ ≤ ∑ g ∈ x.coeff.support, ‖x.coeff g‖ := by
        refine Finset.sum_le_sum fun g _ ↦ ?_
        rw [MonoidAlgebra.liftUnitary_apply_single, norm_smul]
        exact mul_le_of_le_one_right (norm_nonneg _) (norm_unitary_le_one (ρ g))

/-- The universal full group $C^*$-algebra $C^*(G)$ of a group `G : Type u`, constructed in the
same universe via `EnvelopingCStar` applied to `MonoidAlgebra ℂ G` with `groupL1Bound`. -/
abbrev FullGroupCStar (G : Type u) [Group G] : Type u :=
  EnvelopingCStar (MonoidAlgebra ℂ G) groupL1Bound groupL1Bound_nonneg

namespace FullGroupCStar

variable {G : Type u} [Group G]

/-- Canonical unitary group homomorphism $G \to \mathcal{U}(C^*(G))$. -/
def ofGroup : G →* unitary (FullGroupCStar G) where
  toFun g :=
    ⟨EnvelopingCStar.of (MonoidAlgebra.single g 1), by
      rw [Unitary.mem_iff]
      constructor
      · rw [← map_star, ← map_mul, MonoidAlgebra.star_single_of_group,
          MonoidAlgebra.single_mul_single, star_one, inv_mul_cancel, one_mul,
          ← MonoidAlgebra.one_def, map_one]
      · rw [← map_star, ← map_mul, MonoidAlgebra.star_single_of_group,
          MonoidAlgebra.single_mul_single, star_one, mul_inv_cancel, one_mul,
          ← MonoidAlgebra.one_def, map_one]⟩
  map_one' := Subtype.ext <| by
    change EnvelopingCStar.of (MonoidAlgebra.single (1 : G) 1) = 1
    rw [← MonoidAlgebra.one_def, map_one]
  map_mul' g h := Subtype.ext <| by
    change EnvelopingCStar.of (MonoidAlgebra.single (g * h) 1) =
      EnvelopingCStar.of (MonoidAlgebra.single g 1) * EnvelopingCStar.of (MonoidAlgebra.single h 1)
    rw [← map_mul, MonoidAlgebra.single_mul_single, one_mul]

/-- Underlying element formula for `FullGroupCStar.ofGroup`. -/
theorem ofGroup_def (g : G) :
    (ofGroup g : FullGroupCStar G) = EnvelopingCStar.of (MonoidAlgebra.single g 1) := rfl

/-- Universal property of $C^*(G)$: any unitary representation `ρ : G →* unitary B` into a unital
$C^*$-algebra `B : Type w` extends uniquely to `FullGroupCStar G →⋆ₐ[ℂ] B`. -/
def lift {B : Type w} [CStarAlgebra B] (ρ : G →* unitary B) : FullGroupCStar G →⋆ₐ[ℂ] B :=
  EnvelopingCStar.lift (MonoidAlgebra.liftUnitary ℂ ρ) (norm_liftUnitary_le_groupL1Bound ρ)

/-- The universal lift `FullGroupCStar.lift ρ` agrees with `ρ` on `ofGroup g`. -/
@[simp, grind =] theorem lift_ofGroup {B : Type w} [CStarAlgebra B] (ρ : G →* unitary B) (g : G) :
    lift ρ (ofGroup g : FullGroupCStar G) = (ρ g : B) := by
  rw [ofGroup_def, lift, EnvelopingCStar.lift_of, MonoidAlgebra.liftUnitary_apply_single, one_smul]

/-- Unital $*$-homomorphisms out of `FullGroupCStar G` are uniquely determined on `ofGroup`. -/
theorem hom_ext {B : Type w} [CStarAlgebra B] {φ ψ : FullGroupCStar G →⋆ₐ[ℂ] B}
    (h : ∀ g : G, φ (ofGroup g : FullGroupCStar G) = ψ (ofGroup g : FullGroupCStar G)) :
    φ = ψ := by
  refine EnvelopingCStar.hom_ext fun x ↦ ?_
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single g c =>
    have hsc : MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : ℂ) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hsc, map_smul, map_smul, map_smul, ← ofGroup_def, h g]

end FullGroupCStar

/-- Every full group $C^*$-algebra `FullGroupCStar G` is nontrivial. -/
instance instNontrivialFullGroupCStar (G : Type u) [Group G] : Nontrivial (FullGroupCStar G) :=
  EnvelopingCStar.nontrivial_of_hom (D := ℂ) (MonoidAlgebra.liftUnitary ℂ (1 : G →* unitary ℂ))
    (norm_liftUnitary_le_groupL1Bound (1 : G →* unitary ℂ))

/-- For any countable group `G`, `FullGroupCStar G` is separable. -/
theorem separableSpace_fullGroupCStar_of_countable (G : Type u) [Group G] [Countable G] :
    SeparableSpace (FullGroupCStar G) := by
  refine separableSpace_of_dense_span_countable
    (fun g : G ↦ (FullGroupCStar.ofGroup g : FullGroupCStar G)) ?_
  have hrange : Set.range (EnvelopingCStar.of (R := MonoidAlgebra ℂ G)
      (B := groupL1Bound) (hB := groupL1Bound_nonneg)) ⊆
      (Submodule.span ℂ (Set.range fun g : G ↦
        (FullGroupCStar.ofGroup g : FullGroupCStar G)) : Set (FullGroupCStar G)) := by
    rintro _ ⟨x, rfl⟩
    induction x using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | single g c =>
      have hsc : MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : ℂ) := by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hsc, map_smul]
      exact Submodule.smul_mem _ c
        (Submodule.subset_span ⟨g, (FullGroupCStar.ofGroup_def g).symm⟩)
  exact (EnvelopingCStar.denseRange_of (R := MonoidAlgebra ℂ G) (B := groupL1Bound)
    (hB := groupL1Bound_nonneg)).mono hrange

/-- Typeclass separability instance for `FullGroupCStar G` when `G` is countable. -/
instance instSeparableSpaceFullGroupCStar (G : Type u) [Group G] [Countable G] :
    SeparableSpace (FullGroupCStar G) :=
  separableSpace_fullGroupCStar_of_countable G

end FullGroupCStar

/-! ### Free Group and Free Symmetry $C^*$-Algebras -/

section FreeGroupAndSymmetry

/-- The universal full free group $C^*$-algebra $C^*(\mathbb{F}_d)$ on `d` unitary generators. -/
abbrev FreeGroupCStar (d : ℕ) : Type := FullGroupCStar (FreeGroup (Fin d))

/-- The canonical `d`-tuple of universal unitary generators of `FreeGroupCStar d`. -/
def freeUnitaryTuple (d : ℕ) : Fin d → FreeGroupCStar d :=
  fun i ↦ (FullGroupCStar.ofGroup (FreeGroup.of i) : FreeGroupCStar d)

/-- Definitional formula for `freeUnitaryTuple`. -/
theorem freeUnitaryTuple_def (d : ℕ) (i : Fin d) :
    freeUnitaryTuple d i = (FullGroupCStar.ofGroup (FreeGroup.of i) : FreeGroupCStar d) := rfl

/-- Each generator `freeUnitaryTuple d i` is unitary in `FreeGroupCStar d`. -/
theorem freeUnitaryTuple_mem_unitary (d : ℕ) (i : Fin d) :
    freeUnitaryTuple d i ∈ unitary (FreeGroupCStar d) :=
  (FullGroupCStar.ofGroup (FreeGroup.of i)).property

namespace FreeGroupCStar

/-- Universal property of `FreeGroupCStar d`: any `d`-tuple of unitaries `u : Fin d → unitary B`
in a unital $C^*$-algebra `B : Type w` extends uniquely to `FreeGroupCStar d →⋆ₐ[ℂ] B`. -/
def lift {d : ℕ} {B : Type w} [CStarAlgebra B] (u : Fin d → unitary B) :
    FreeGroupCStar d →⋆ₐ[ℂ] B :=
  FullGroupCStar.lift (FreeGroup.lift u)

/-- Evaluation of `FreeGroupCStar.lift u` on the canonical unitary generator `freeUnitaryTuple`. -/
@[simp, grind =] theorem lift_freeUnitaryTuple {d : ℕ} {B : Type w} [CStarAlgebra B]
    (u : Fin d → unitary B) (i : Fin d) : lift u (freeUnitaryTuple d i) = (u i : B) := by
  rw [lift, freeUnitaryTuple_def, FullGroupCStar.lift_ofGroup, FreeGroup.lift_apply_of]

/-- Unital $*$-homomorphisms out of `FreeGroupCStar d` are uniquely determined on
`freeUnitaryTuple d`. -/
theorem hom_ext {d : ℕ} {B : Type w} [CStarAlgebra B] {φ ψ : FreeGroupCStar d →⋆ₐ[ℂ] B}
    (h : ∀ i : Fin d, φ (freeUnitaryTuple d i) = ψ (freeUnitaryTuple d i)) : φ = ψ := by
  refine FullGroupCStar.hom_ext fun g ↦ ?_
  let ρ₁ : FreeGroup (Fin d) →* unitary B :=
    (Unitary.map (StarMonoidHom.ofClass φ)).toMonoidHom.comp FullGroupCStar.ofGroup
  let ρ₂ : FreeGroup (Fin d) →* unitary B :=
    (Unitary.map (StarMonoidHom.ofClass ψ)).toMonoidHom.comp FullGroupCStar.ofGroup
  have hρ : ρ₁ = ρ₂ := by
    apply FreeGroup.lift.symm.injective; funext i; exact Subtype.ext (h i)
  exact congrArg Subtype.val (DFunLike.congr_fun hρ g)

end FreeGroupCStar

/-- `FreeGroupCStar d` is separable for every `d : ℕ`. -/
instance instSeparableSpaceFreeGroupCStar (d : ℕ) : SeparableSpace (FreeGroupCStar d) := by
  exact separableSpace_fullGroupCStar_of_countable (FreeGroup (Fin d))

/-- The $d$-fold free product $\mathbb{Z}_2^{*d}$ generated by `d` involutions. -/
abbrev FreeSymmetryGroup (d : ℕ) : Type :=
  PresentedGroup (Set.range fun i : Fin d ↦ FreeGroup.of i * FreeGroup.of i)

/-- `FreeSymmetryGroup d` is countable as a quotient of `FreeGroup (Fin d)`. -/
instance instCountableFreeSymmetryGroup (d : ℕ) : Countable (FreeSymmetryGroup d) :=
  Function.Surjective.countable
    (f := PresentedGroup.mk (Set.range fun i : Fin d ↦ FreeGroup.of i * FreeGroup.of i))
    fun x ↦ PresentedGroup.induction_on (C := fun y ↦ ∃ a, PresentedGroup.mk _ a = y) x
      fun z ↦ ⟨z, rfl⟩

/-- The universal $C^*$-algebra $C^*(\mathbb{Z}_2^{*d})$ generated by `d` symmetries. -/
abbrev FreeSymmetryCStar (d : ℕ) : Type := FullGroupCStar (FreeSymmetryGroup d)

/-- The canonical `d`-tuple of universal symmetries generating `FreeSymmetryCStar d`. -/
def freeSymmetryTuple (d : ℕ) : Fin d → FreeSymmetryCStar d :=
  fun i ↦ (FullGroupCStar.ofGroup (G := FreeSymmetryGroup d) (PresentedGroup.of i) :
    FreeSymmetryCStar d)

/-- Definitional formula for `freeSymmetryTuple`. -/
theorem freeSymmetryTuple_def (d : ℕ) (i : Fin d) :
    freeSymmetryTuple d i =
      (FullGroupCStar.ofGroup (G := FreeSymmetryGroup d) (PresentedGroup.of i) :
        FreeSymmetryCStar d) := rfl

private lemma presentedGroup_of_mul_self (d : ℕ) (i : Fin d) :
    (PresentedGroup.of i : FreeSymmetryGroup d) * PresentedGroup.of i = 1 := by
  change PresentedGroup.mk _ (FreeGroup.of i) * PresentedGroup.mk _ (FreeGroup.of i) = 1
  rw [← map_mul]; exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨i, rfl⟩)

/-- Each generator `freeSymmetryTuple d i` squares to `1`. -/
@[simp] theorem freeSymmetryTuple_mul_self (d : ℕ) (i : Fin d) :
    freeSymmetryTuple d i * freeSymmetryTuple d i = 1 := by
  rw [freeSymmetryTuple_def]
  change ((FullGroupCStar.ofGroup (G := FreeSymmetryGroup d) (PresentedGroup.of i) *
    FullGroupCStar.ofGroup (G := FreeSymmetryGroup d) (PresentedGroup.of i) :
      unitary (FreeSymmetryCStar d)) : FreeSymmetryCStar d) = 1
  rw [← map_mul, presentedGroup_of_mul_self, map_one, OneMemClass.coe_one]

/-- Each generator `freeSymmetryTuple d i` is self-adjoint. -/
theorem freeSymmetryTuple_isSelfAdjoint (d : ℕ) (i : Fin d) :
    IsSelfAdjoint (freeSymmetryTuple d i) := by
  rw [isSelfAdjoint_iff, freeSymmetryTuple_def]
  have hinv : (PresentedGroup.of i : FreeSymmetryGroup d)⁻¹ = PresentedGroup.of i :=
    inv_eq_of_mul_eq_one_left (presentedGroup_of_mul_self d i)
  calc star (FullGroupCStar.ofGroup (G := FreeSymmetryGroup d) (PresentedGroup.of i) :
          FreeSymmetryCStar d)
      = ((FullGroupCStar.ofGroup (G := FreeSymmetryGroup d) (PresentedGroup.of i))⁻¹ :
          unitary (FreeSymmetryCStar d)) := rfl
    _ = (FullGroupCStar.ofGroup (G := FreeSymmetryGroup d)
          ((PresentedGroup.of i : FreeSymmetryGroup d)⁻¹) : FreeSymmetryCStar d) := by rw [map_inv]
    _ = (FullGroupCStar.ofGroup (G := FreeSymmetryGroup d) (PresentedGroup.of i) :
          FreeSymmetryCStar d) := by rw [hinv]

namespace FreeSymmetryCStar

/-- Universal property of `FreeSymmetryCStar d`: any `d`-tuple of symmetries `u : Fin d → B`
(`IsSelfAdjoint (u i) ∧ u i * u i = 1`) in a unital $C^*$-algebra `B : Type w` extends uniquely
to `FreeSymmetryCStar d →⋆ₐ[ℂ] B`. -/
def lift {d : ℕ} {B : Type w} [CStarAlgebra B] (u : Fin d → B)
    (hu : ∀ i : Fin d, IsSelfAdjoint (u i) ∧ u i * u i = 1) : FreeSymmetryCStar d →⋆ₐ[ℂ] B :=
  let v : Fin d → unitary B := fun i ↦
    ⟨u i, Unitary.mem_iff.mpr
      ⟨by rw [(hu i).1.star_eq]; exact (hu i).2, by rw [(hu i).1.star_eq]; exact (hu i).2⟩⟩
  let ρ : FreeSymmetryGroup d →* unitary B :=
    PresentedGroup.toGroup (f := v) fun r hr ↦ by
      rcases hr with ⟨i, rfl⟩
      rw [map_mul, FreeGroup.lift_apply_of]; exact Subtype.ext (hu i).2
  FullGroupCStar.lift ρ

/-- Evaluation of `FreeSymmetryCStar.lift u hu` on `freeSymmetryTuple d i`. -/
@[simp, grind =] theorem lift_freeSymmetryTuple {d : ℕ} {B : Type w} [CStarAlgebra B]
    (u : Fin d → B) (hu : ∀ i : Fin d, IsSelfAdjoint (u i) ∧ u i * u i = 1) (i : Fin d) :
    lift u hu (freeSymmetryTuple d i) = u i := by
  rw [lift, freeSymmetryTuple_def, FullGroupCStar.lift_ofGroup]
  exact congrArg Subtype.val (PresentedGroup.toGroup.of (x := i) _)

/-- Unital $*$-homomorphisms out of `FreeSymmetryCStar d` are uniquely determined on
`freeSymmetryTuple d`. -/
theorem hom_ext {d : ℕ} {B : Type w} [CStarAlgebra B] {φ ψ : FreeSymmetryCStar d →⋆ₐ[ℂ] B}
    (h : ∀ i : Fin d, φ (freeSymmetryTuple d i) = ψ (freeSymmetryTuple d i)) : φ = ψ := by
  refine FullGroupCStar.hom_ext fun g ↦ ?_
  let ρ₁ : FreeSymmetryGroup d →* unitary B :=
    (Unitary.map (StarMonoidHom.ofClass φ)).toMonoidHom.comp FullGroupCStar.ofGroup
  let ρ₂ : FreeSymmetryGroup d →* unitary B :=
    (Unitary.map (StarMonoidHom.ofClass ψ)).toMonoidHom.comp FullGroupCStar.ofGroup
  have hρ : ρ₁ = ρ₂ := PresentedGroup.ext fun i ↦ Subtype.ext (h i)
  exact congrArg Subtype.val (DFunLike.congr_fun hρ g)

end FreeSymmetryCStar

/-- `FreeSymmetryCStar d` is separable for every `d : ℕ`. -/
instance instSeparableSpaceFreeSymmetryCStar (d : ℕ) : SeparableSpace (FreeSymmetryCStar d) :=
  separableSpace_fullGroupCStar_of_countable (FreeSymmetryGroup d)

end FreeGroupAndSymmetry

/-! ### Section 2: Universal Spherical $C^*$-Algebra $\mathcal{P}_d^{\mathbb{C}}$ -/

section SphericalCStar

/-- The $\ell^1$ word-coefficient norm on `TauCeti.StarPolynomial ℂ ι`, obtained by viewing
star polynomials in `MonoidAlgebra ℂ (FreeMonoid (ι × Bool))`. -/
def starPolyL1Bound {ι : Type*} (p : TauCeti.StarPolynomial ℂ ι) : ℝ :=
  let m := FreeAlgebra.equivMonoidAlgebraFreeMonoid (TauCeti.StarPolynomial.toFreeAlgebra ℂ ι p)
  ∑ w ∈ m.coeff.support, ‖m.coeff w‖

/-- `starPolyL1Bound` is pointwise nonnegative. -/
theorem starPolyL1Bound_nonneg {ι : Type*} (p : TauCeti.StarPolynomial ℂ ι) :
    0 ≤ starPolyL1Bound p := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Any contraction family `c : ι → B` in a unital $C^*$-algebra `B` yields an evaluation
homomorphism on `TauCeti.StarPolynomial ℂ ι` bounded pointwise by `starPolyL1Bound`. -/
theorem norm_starPolynomial_lift_le_starPolyL1Bound {ι : Type*} {B : Type w} [CStarAlgebra B]
    (c : ι → B) (hc : ∀ i, ‖c i‖ ≤ 1) (p : TauCeti.StarPolynomial ℂ ι) :
    ‖TauCeti.StarPolynomial.lift c p‖ ≤ starPolyL1Bound p := by
  let m : MonoidAlgebra ℂ (FreeMonoid (ι × Bool)) :=
    FreeAlgebra.equivMonoidAlgebraFreeMonoid (TauCeti.StarPolynomial.toFreeAlgebra ℂ ι p)
  let evalWord : FreeMonoid (ι × Bool) →* B := FreeMonoid.lift (TauCeti.StarPolynomial.withStar c)
  have heval_eq : TauCeti.StarPolynomial.lift c p =
      MonoidAlgebra.lift ℂ B (FreeMonoid (ι × Bool)) evalWord m := by
    rw [TauCeti.StarPolynomial.lift_apply]
    have hcomp : (MonoidAlgebra.lift ℂ B (FreeMonoid (ι × Bool)) evalWord).comp
        (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := ι × Bool)).toAlgHom =
        FreeAlgebra.lift ℂ (TauCeti.StarPolynomial.withStar c) := by
      refine FreeAlgebra.hom_ext (funext fun x ↦ ?_)
      simp only [Function.comp_apply, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply]
      change MonoidAlgebra.lift ℂ B (FreeMonoid (ι × Bool)) evalWord
        (FreeAlgebra.equivMonoidAlgebraFreeMonoid (FreeAlgebra.ι ℂ x)) = _
      have hι : FreeAlgebra.equivMonoidAlgebraFreeMonoid (FreeAlgebra.ι ℂ x) =
          MonoidAlgebra.single (FreeMonoid.of x) (1 : ℂ) := FreeAlgebra.lift_ι_apply _ x
      rw [hι, MonoidAlgebra.lift_single, one_smul]; exact FreeMonoid.lift_eval_of _ x
    exact (DFunLike.congr_fun hcomp (TauCeti.StarPolynomial.toFreeAlgebra ℂ ι p)).symm
  have hword_norm : ∀ w : FreeMonoid (ι × Bool), ‖evalWord w‖ ≤ 1 := fun ⟨l⟩ ↦ by
    induction l with
    | nil => simpa [map_one] using norm_one_le_one_cstar (B := B)
    | cons x u ih =>
      have hmul : FreeMonoid.ofList (x :: u) = FreeMonoid.of x * FreeMonoid.ofList u := rfl
      rw [hmul, map_mul]
      have hx : ‖evalWord (FreeMonoid.of x)‖ ≤ 1 := by
        change ‖TauCeti.StarPolynomial.withStar c x‖ ≤ 1
        rcases x with ⟨i, _ | _⟩
        · simpa using hc i
        · simpa [norm_star] using hc i
      exact (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (evalWord (FreeMonoid.ofList u))])
  rw [heval_eq]
  conv_lhs => rw [monoidAlgebra_eq_sum_single m]
  rw [map_sum]
  calc ‖∑ w ∈ m.coeff.support, MonoidAlgebra.lift ℂ B (FreeMonoid (ι × Bool)) evalWord
          (MonoidAlgebra.single w (m.coeff w))‖
      ≤ ∑ w ∈ m.coeff.support, ‖MonoidAlgebra.lift ℂ B (FreeMonoid (ι × Bool)) evalWord
          (MonoidAlgebra.single w (m.coeff w))‖ := norm_sum_le _ _
    _ ≤ ∑ w ∈ m.coeff.support, ‖m.coeff w‖ := by
        refine Finset.sum_le_sum fun w _ ↦ ?_
        rw [MonoidAlgebra.lift_single, norm_smul]
        exact mul_le_of_le_one_right (norm_nonneg _) (hword_norm w)

/-- The universal unital $C^*$-algebra generated by `d` contractions, built via `EnvelopingCStar`
on `TauCeti.StarPolynomial ℂ (Fin d)` with `starPolyL1Bound`. -/
abbrev UniversalContractionCStar (d : ℕ) : Type :=
  EnvelopingCStar (TauCeti.StarPolynomial ℂ (Fin d)) starPolyL1Bound starPolyL1Bound_nonneg

/-- `UniversalContractionCStar d` is separable for every `d : ℕ`. -/
theorem separableSpace_universalContractionCStar (d : ℕ) :
    SeparableSpace (UniversalContractionCStar d) := by
  let word : List (Fin d × Bool) → UniversalContractionCStar d := fun w ↦
    EnvelopingCStar.of (w.map (TauCeti.StarPolynomial.withStar
      (TauCeti.StarPolynomial.X (R := ℂ) (ι := Fin d)))).prod
  refine separableSpace_of_dense_span_countable word ?_
  have hrange : Set.range (EnvelopingCStar.of (R := TauCeti.StarPolynomial ℂ (Fin d))
      (B := starPolyL1Bound) (hB := starPolyL1Bound_nonneg)) ⊆
      (Submodule.span ℂ (Set.range word) : Set (UniversalContractionCStar d)) := by
    rintro _ ⟨p, rfl⟩
    have hp : p ∈ Submodule.span ℂ (Set.range fun w : List (Fin d × Bool) ↦
        (w.map (TauCeti.StarPolynomial.withStar
          (TauCeti.StarPolynomial.X (R := ℂ) (ι := Fin d)))).prod) := by
      rw [TauCeti.StarPolynomial.span_range_list_prod_withStar]; exact Submodule.mem_top
    have hmap := Submodule.mem_map_of_mem (f := (EnvelopingCStar.of
      (R := TauCeti.StarPolynomial ℂ (Fin d)) (B := starPolyL1Bound)
      (hB := starPolyL1Bound_nonneg)).toLinearMap) hp
    rw [Submodule.map_span, ← Set.range_comp] at hmap; exact hmap
  exact (EnvelopingCStar.denseRange_of (R := TauCeti.StarPolynomial ℂ (Fin d))
    (B := starPolyL1Bound) (hB := starPolyL1Bound_nonneg)).mono hrange

/-- Typeclass separability instance for `UniversalContractionCStar d`. -/
instance instSeparableSpaceUniversalContractionCStar (d : ℕ) :
    SeparableSpace (UniversalContractionCStar d) :=
  separableSpace_universalContractionCStar d

/-- The defining spherical relation $\sum_{i=1}^d z_i^* z_i - 1$ inside
`UniversalContractionCStar d`. -/
def sphericalRel (d : ℕ) : UniversalContractionCStar d :=
  (∑ i : Fin d, star (EnvelopingCStar.of (TauCeti.StarPolynomial.X i)) *
    EnvelopingCStar.of (TauCeti.StarPolynomial.X i)) - 1

/-- The closed two-sided ideal of `UniversalContractionCStar d` generated by `sphericalRel d`. -/
def sphericalIdeal (d : ℕ) : TwoSidedIdeal (UniversalContractionCStar d) :=
  (TwoSidedIdeal.span {sphericalRel d}).topologicalClosure

/-- `sphericalIdeal d` is norm-closed in `UniversalContractionCStar d`. -/
instance instIsClosedSphericalIdeal (d : ℕ) :
    IsClosed (sphericalIdeal d : Set (UniversalContractionCStar d)) :=
  TwoSidedIdeal.isClosed_topologicalClosure _

/-- The universal spherical $C^*$-algebra
$\mathcal{P}_d^{\mathbb{C}} = C^*\langle z_1, \dots, z_d \mid \sum_{i=1}^d z_i^* z_i = 1 \rangle$,
realized as `UniversalContractionCStar d ⧸ sphericalIdeal d`. -/
abbrev SphericalCStar (d : ℕ) : Type := UniversalContractionCStar d ⧸ sphericalIdeal d

/-- The canonical generators $z_1, \dots, z_d$ of `SphericalCStar d`. -/
def sphericalGen (d : ℕ) (i : Fin d) : SphericalCStar d :=
  TwoSidedIdeal.Quotient.mk (sphericalIdeal d) (EnvelopingCStar.of (TauCeti.StarPolynomial.X i))

/-- Definitional formula for `sphericalGen`. -/
theorem sphericalGen_def (d : ℕ) (i : Fin d) :
    sphericalGen d i = TwoSidedIdeal.Quotient.mk (sphericalIdeal d)
      (EnvelopingCStar.of (TauCeti.StarPolynomial.X i)) := rfl

/-- Defining spherical relation $\sum_{i=1}^d z_i^* z_i = 1$ in `SphericalCStar d`. -/
theorem sum_star_mul_sphericalGen (d : ℕ) :
    ∑ i : Fin d, star (sphericalGen d i) * sphericalGen d i = 1 := by
  rw [← sub_eq_zero]
  have hrel : sphericalRel d ∈ sphericalIdeal d :=
    TwoSidedIdeal.le_topologicalClosure _ (TwoSidedIdeal.subset_span (Set.mem_singleton _))
  simpa [sphericalGen, sphericalRel, map_sub, map_sum, map_mul, TwoSidedIdeal.Quotient.mk_star,
    TwoSidedIdeal.Quotient.mk_one] using
    (TwoSidedIdeal.Quotient.eq_zero_iff_mem (I := sphericalIdeal d)).mpr hrel

/-- Every component of a row contraction $\sum_{i=1}^d c_i^* c_i \le 1$ in a unital $C^*$-algebra
satisfies $\|c_i\| \le 1$. -/
theorem norm_le_one_of_sum_star_mul_le_one {d : ℕ} {B : Type w} [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] {c : Fin d → B}
    (hc : ∑ i : Fin d, star (c i) * c i ≤ 1) (i : Fin d) : ‖c i‖ ≤ 1 := by
  have hle : star (c i) * c i ≤ 1 :=
    (Finset.single_le_sum (fun j _ ↦ star_mul_self_nonneg (c j)) (Finset.mem_univ i)).trans hc
  have hnorm : ‖star (c i) * c i‖ ≤ 1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg (star (c i) * c i) (star_mul_self_nonneg (c i))).mpr hle
  rw [CStarRing.norm_star_mul_self] at hnorm; nlinarith [norm_nonneg (c i)]

namespace SphericalCStar

/-- Universal property of `SphericalCStar d`: any `d`-tuple `c : Fin d → B` in a unital
$C^*$-algebra `B : Type w` satisfying $\sum_{i=1}^d c_i^* c_i = 1$ extends uniquely to
`SphericalCStar d →⋆ₐ[ℂ] B`. -/
def lift {d : ℕ} {B : Type w} [CStarAlgebra B] (c : Fin d → B)
    (hc : ∑ i : Fin d, star (c i) * c i = 1) : SphericalCStar d →⋆ₐ[ℂ] B := by
  have hnorm : ∀ i : Fin d, ‖c i‖ ≤ 1 := fun i ↦ by
    let _ : PartialOrder B := CStarAlgebra.spectralOrder B
    have _ : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
    exact norm_le_one_of_sum_star_mul_le_one hc.le i
  let ψ₀ : UniversalContractionCStar d →⋆ₐ[ℂ] B :=
    EnvelopingCStar.lift (TauCeti.StarPolynomial.lift c)
      (norm_starPolynomial_lift_le_starPolyL1Bound c hnorm)
  have hker : sphericalIdeal d ≤ TwoSidedIdeal.ker ψ₀ := by
    rw [sphericalIdeal, TwoSidedIdeal.topologicalClosure_le_iff _ _
      (TwoSidedIdeal.isClosed_ker (map_continuous ψ₀)), TwoSidedIdeal.span_le]
    rintro _ rfl
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
    simp only [sphericalRel, map_sub, map_sum, map_mul, map_star, map_one, ψ₀,
      EnvelopingCStar.lift_of, TauCeti.StarPolynomial.lift_X, hc, sub_self]
  exact TwoSidedIdeal.Quotient.liftUnitalStarAlgHom (sphericalIdeal d) ψ₀
    fun a ha ↦ (TwoSidedIdeal.mem_ker ψ₀).mp (hker ha)

/-- Evaluation of `SphericalCStar.lift c hc` on the canonical generator `sphericalGen d i`. -/
@[simp, grind =] theorem lift_sphericalGen {d : ℕ} {B : Type w} [CStarAlgebra B]
    (c : Fin d → B) (hc : ∑ i : Fin d, star (c i) * c i = 1) (i : Fin d) :
    lift c hc (sphericalGen d i) = c i := by simp [lift, sphericalGen]

/-- Unital $*$-homomorphisms out of `SphericalCStar d` are uniquely determined on
`sphericalGen d`. -/
theorem hom_ext {d : ℕ} {B : Type w} [CStarAlgebra B] {φ ψ : SphericalCStar d →⋆ₐ[ℂ] B}
    (h : ∀ i : Fin d, φ (sphericalGen d i) = ψ (sphericalGen d i)) : φ = ψ := by
  refine TwoSidedIdeal.Quotient.starAlgHom_ext (EnvelopingCStar.hom_ext fun p ↦ ?_)
  have hpoly : (φ.comp (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom (sphericalIdeal d))).comp
      EnvelopingCStar.of =
      (ψ.comp (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom (sphericalIdeal d))).comp
        EnvelopingCStar.of :=
    TauCeti.StarPolynomial.hom_ext fun i ↦ by
      simp only [StarAlgHom.comp_apply, TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_apply]
      exact h i
  exact DFunLike.congr_fun hpoly p

end SphericalCStar

/-- For $d \ge 1$, the universal spherical $C^*$-algebra `SphericalCStar d` is nontrivial. -/
theorem nontrivial_sphericalCStar {d : ℕ} (hd : 1 ≤ d) : Nontrivial (SphericalCStar d) := by
  let i₀ : Fin d := ⟨0, hd⟩
  let c : Fin d → ℂ := fun i ↦ if i = i₀ then 1 else 0
  have hc : ∑ i : Fin d, star (c i) * c i = 1 := by
    rw [Finset.sum_eq_single i₀]
    · simp [c]
    · intro j _ hj; simp [c, hj]
    · intro h; exact False.elim (h (Finset.mem_univ i₀))
  refine ⟨⟨1, 0, fun h10 ↦ one_ne_zero (α := ℂ) ?_⟩⟩
  have h := congrArg (SphericalCStar.lift c hc) h10; simp at h

/-- `SphericalCStar d` is separable for every `d : ℕ`. -/
instance instSeparableSpaceSphericalCStar (d : ℕ) : SeparableSpace (SphericalCStar d) :=
  (TwoSidedIdeal.Quotient.mkUnitalStarAlgHom_surjective (sphericalIdeal d)).denseRange
    |>.separableSpace (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub,
        TwoSidedIdeal.Quotient.coe_mkUnitalStarAlgHom]
      exact TwoSidedIdeal.Quotient.norm_mk_le (sphericalIdeal d) (x - y)).continuous

end SphericalCStar

/-! ### Section 3: Concrete $2 \times 2$ Block Dilations and Universal UCP Maps -/

section BlockDilations

/-- The $2 \times 2$ symmetry dilation
$\begin{pmatrix} h & (1 - h^2)^{1/2} \\ (1 - h^2)^{1/2} & -h \end{pmatrix}$ of a self-adjoint
contraction `h` (`IsSelfAdjoint h`, `‖h‖ ≤ 1`) in any unital $C^*$-algebra `B`. -/
def symmetryDilation {B : Type w} [CStarAlgebra B] {h : B}
    (_hsa : IsSelfAdjoint h) (_hn : ‖h‖ ≤ 1) : CStarMatrix (Fin 2) (Fin 2) B :=
  let _ : PartialOrder B := CStarAlgebra.spectralOrder B
  have _ : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  let d : B := CFC.sqrt (1 - h * h)
  CStarMatrix.twoByTwo h d d (-h)

/-- The $(0, 0)$ entry of `symmetryDilation hsa hn` is `h`. -/
@[simp, grind =] theorem symmetryDilation_apply_zero_zero {B : Type w} [CStarAlgebra B]
    {h : B} (hsa : IsSelfAdjoint h) (hn : ‖h‖ ≤ 1) : symmetryDilation hsa hn 0 0 = h := rfl

/-- `symmetryDilation hsa hn` is self-adjoint in `CStarMatrix (Fin 2) (Fin 2) B`. -/
theorem isSelfAdjoint_symmetryDilation {B : Type w} [CStarAlgebra B]
    {h : B} (hsa : IsSelfAdjoint h) (hn : ‖h‖ ≤ 1) :
    IsSelfAdjoint (symmetryDilation hsa hn) := by
  let _ : PartialOrder B := CStarAlgebra.spectralOrder B
  have _ : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  have hd_sa : star (CFC.sqrt (1 - h * h)) = CFC.sqrt (1 - h * h) :=
    (CFC.sqrt_nonneg (1 - h * h)).isSelfAdjoint.star_eq
  rw [isSelfAdjoint_iff, symmetryDilation, CStarMatrix.star_twoByTwo, hsa.star_eq, hd_sa,
    star_neg, hsa.star_eq]

/-- `symmetryDilation hsa hn` squares to the identity in `CStarMatrix (Fin 2) (Fin 2) B`. -/
@[simp] theorem symmetryDilation_mul_self {B : Type w} [CStarAlgebra B]
    {h : B} (hsa : IsSelfAdjoint h) (hn : ‖h‖ ≤ 1) :
    symmetryDilation hsa hn * symmetryDilation hsa hn = 1 := by
  let _ : PartialOrder B := CStarAlgebra.spectralOrder B
  have _ : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  have hhh_nn : 0 ≤ h * h := by simpa [hsa.star_eq] using star_mul_self_nonneg h
  have hsub : 0 ≤ 1 - h * h := by
    rw [sub_nonneg]
    refine (CStarAlgebra.norm_le_one_iff_of_nonneg (h * h) hhh_nn).mp ?_
    have hnorm : ‖h * h‖ = ‖h‖ * ‖h‖ := by
      simpa [hsa.star_eq] using CStarRing.norm_star_mul_self (x := h)
    rw [hnorm]; nlinarith [norm_nonneg h]
  let d : B := CFC.sqrt (1 - h * h)
  have hd_sq : d * d = 1 - h * h := CFC.sqrt_mul_sqrt_self _ hsub
  have h1 : Commute (1 - h * h) h := by rw [commute_iff_eq]; noncomm_ring
  have hcomm : Commute d h := h1.cfcₙ_nnreal NNReal.sqrt
  rw [symmetryDilation, CStarMatrix.twoByTwo_mul]
  change CStarMatrix.twoByTwo (h * h + d * d) (h * d + d * -h)
    (d * h + -h * d) (d * d + -h * -h) = 1
  rw [hd_sq, mul_neg, neg_mul, neg_mul_neg, hcomm.eq,
    show h * h + (1 - h * h) = 1 by abel, show h * d + -(h * d) = 0 by abel,
    show (1 - h * h) + h * h = 1 by abel]
  exact CStarMatrix.twoByTwo_one

/-- The Halmos $2 \times 2$ unitary dilation
$\begin{pmatrix} c & (1 - c c^*)^{1/2} \\ (1 - c^* c)^{1/2} & -c^* \end{pmatrix}$
of a contraction `c` (`‖c‖ ≤ 1`) in any unital $C^*$-algebra `B`. -/
def halmosUnitaryDilation {B : Type w} [CStarAlgebra B] {c : B} (_hn : ‖c‖ ≤ 1) :
    CStarMatrix (Fin 2) (Fin 2) B :=
  let _ : PartialOrder B := CStarAlgebra.spectralOrder B
  have _ : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  CStarMatrix.twoByTwo c (CFC.sqrt (1 - c * star c)) (CFC.sqrt (1 - star c * c)) (-star c)

/-- Definitional unfolding of `CStarAlgebra.halmosUnitaryDilation`. -/
theorem halmosUnitaryDilation_def {B : Type w} [CStarAlgebra B] {c : B} (hn : ‖c‖ ≤ 1) :
    halmosUnitaryDilation hn =
      let _ : PartialOrder B := CStarAlgebra.spectralOrder B
      have _ : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
      CStarMatrix.twoByTwo c (CFC.sqrt (1 - c * star c))
        (CFC.sqrt (1 - star c * c)) (-star c) := rfl

/-- The $(0, 0)$ entry of `halmosUnitaryDilation hn` is `c`. -/
@[simp, grind =] theorem halmosUnitaryDilation_apply_zero_zero {B : Type w} [CStarAlgebra B]
    {c : B} (hn : ‖c‖ ≤ 1) : halmosUnitaryDilation hn 0 0 = c := rfl

/-- The $(1, 1)$ entry of `halmosUnitaryDilation hn` is `-star c`. -/
@[simp, grind =] theorem halmosUnitaryDilation_apply_one_one {B : Type w} [CStarAlgebra B]
    {c : B} (hn : ‖c‖ ≤ 1) : halmosUnitaryDilation hn 1 1 = -star c := rfl

private lemma halmos_intertwine {B : Type w} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {c : B} (hn : ‖c‖ ≤ 1) : CFC.sqrt (1 - c * star c) * c = c * CFC.sqrt (1 - star c * c) := by
  have h1 : 0 ≤ 1 - c * star c := by
    rw [sub_nonneg]
    refine (CStarAlgebra.norm_le_one_iff_of_nonneg (c * star c) (mul_star_self_nonneg c)).mp ?_
    rw [CStarRing.norm_self_mul_star]; nlinarith [norm_nonneg c]
  have h2 : 0 ≤ 1 - star c * c := by
    rw [sub_nonneg]
    refine (CStarAlgebra.norm_le_one_iff_of_nonneg (star c * c) (star_mul_self_nonneg c)).mp ?_
    rw [CStarRing.norm_star_mul_self]; nlinarith [norm_nonneg c]
  let d₁ : B := CFC.sqrt (1 - c * star c)
  let d₂ : B := CFC.sqrt (1 - star c * c)
  let P : CStarMatrix (Fin 2) (Fin 2) B :=
    CStarMatrix.twoByTwo (1 - c * star c) 0 0 (1 - star c * c)
  let Q : CStarMatrix (Fin 2) (Fin 2) B := CStarMatrix.twoByTwo d₁ 0 0 d₂
  let R : CStarMatrix (Fin 2) (Fin 2) B := CStarMatrix.twoByTwo 0 c 0 0
  have hP_nn : 0 ≤ P := CStarMatrix.nonneg_twoByTwo_diag_iff.mpr ⟨h1, h2⟩
  have hQ_nn : 0 ≤ Q := CStarMatrix.nonneg_twoByTwo_diag_iff.mpr
    ⟨CFC.sqrt_nonneg _, CFC.sqrt_nonneg _⟩
  have hQ_eq : CFC.sqrt P = Q := by
    rw [CFC.sqrt_eq_iff P Q hP_nn hQ_nn]
    simp [P, Q, d₁, d₂, CFC.sqrt_mul_sqrt_self _ h1, CFC.sqrt_mul_sqrt_self _ h2]
  have hPR : Commute P R := by
    rw [commute_iff_eq]
    simp only [P, R, CStarMatrix.twoByTwo_mul, mul_zero, zero_mul, add_zero, zero_add]
    congr 1; noncomm_ring
  have hQR : Commute Q R := by rw [← hQ_eq]; exact hPR.cfcₙ_nnreal NNReal.sqrt
  simpa [Q, R] using congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) B ↦ M 0 1) hQR.eq

/-- `halmosUnitaryDilation hn` is a unitary element of `CStarMatrix (Fin 2) (Fin 2) B`. -/
theorem halmosUnitaryDilation_mem_unitary {B : Type w} [CStarAlgebra B] {c : B} (hn : ‖c‖ ≤ 1) :
    halmosUnitaryDilation hn ∈ unitary (CStarMatrix (Fin 2) (Fin 2) B) := by
  let _ : PartialOrder B := CStarAlgebra.spectralOrder B
  have _ : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  have h1 : 0 ≤ 1 - c * star c := by
    rw [sub_nonneg]
    refine (CStarAlgebra.norm_le_one_iff_of_nonneg (c * star c) (mul_star_self_nonneg c)).mp ?_
    rw [CStarRing.norm_self_mul_star]; nlinarith [norm_nonneg c]
  have h2 : 0 ≤ 1 - star c * c := by
    rw [sub_nonneg]
    refine (CStarAlgebra.norm_le_one_iff_of_nonneg (star c * c) (star_mul_self_nonneg c)).mp ?_
    rw [CStarRing.norm_star_mul_self]; nlinarith [norm_nonneg c]
  let d₁ : B := CFC.sqrt (1 - c * star c)
  let d₂ : B := CFC.sqrt (1 - star c * c)
  have hd₁_sa : star d₁ = d₁ := (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
  have hd₂_sa : star d₂ = d₂ := (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
  have hd₁_sq : d₁ * d₁ = 1 - c * star c := CFC.sqrt_mul_sqrt_self _ h1
  have hd₂_sq : d₂ * d₂ = 1 - star c * c := CFC.sqrt_mul_sqrt_self _ h2
  have hinter : d₁ * c = c * d₂ := halmos_intertwine hn
  have hinter_star : star c * d₁ = d₂ * star c := by
    simpa [star_mul, hd₁_sa, hd₂_sa] using congrArg star hinter
  rw [Unitary.mem_iff]
  constructor
  · change star (CStarMatrix.twoByTwo c d₁ d₂ (-star c)) *
      CStarMatrix.twoByTwo c d₁ d₂ (-star c) = 1
    simp only [CStarMatrix.star_twoByTwo, CStarMatrix.twoByTwo_mul, star_neg, star_star,
      hd₁_sa, hd₂_sa, hd₁_sq, hd₂_sq]
    rw [show star c * c + (1 - star c * c) = 1 by abel,
      show star c * d₁ + d₂ * -star c = 0 by rw [mul_neg, hinter_star, add_neg_cancel],
      show d₁ * c + -c * d₂ = 0 by rw [neg_mul, hinter, add_neg_cancel],
      show (1 - c * star c) + -c * -star c = 1 by rw [neg_mul_neg]; abel]
    exact CStarMatrix.twoByTwo_one
  · change CStarMatrix.twoByTwo c d₁ d₂ (-star c) *
      star (CStarMatrix.twoByTwo c d₁ d₂ (-star c)) = 1
    simp only [CStarMatrix.star_twoByTwo, CStarMatrix.twoByTwo_mul, star_neg, star_star,
      hd₁_sa, hd₂_sa, hd₁_sq, hd₂_sq]
    rw [show c * star c + (1 - c * star c) = 1 by abel,
      show c * d₂ + d₁ * -c = 0 by rw [mul_neg, ← hinter, add_neg_cancel],
      show d₂ * star c + -star c * d₁ = 0 by rw [neg_mul, hinter_star, add_neg_cancel],
      show (1 - star c * c) + -star c * -c = 1 by rw [neg_mul_neg]; abel]
    exact CStarMatrix.twoByTwo_one

/-- Left-unitary identity for `halmosUnitaryDilation hn`. -/
@[simp] theorem star_halmosUnitaryDilation_mul_self {B : Type w} [CStarAlgebra B] {c : B}
    (hn : ‖c‖ ≤ 1) : star (halmosUnitaryDilation hn) * halmosUnitaryDilation hn = 1 :=
  (Unitary.mem_iff.mp (halmosUnitaryDilation_mem_unitary hn)).1

/-- Right-unitary identity for `halmosUnitaryDilation hn`. -/
@[simp] theorem halmosUnitaryDilation_mul_star_self {B : Type w} [CStarAlgebra B] {c : B}
    (hn : ‖c‖ ≤ 1) : halmosUnitaryDilation hn * star (halmosUnitaryDilation hn) = 1 :=
  (Unitary.mem_iff.mp (halmosUnitaryDilation_mem_unitary hn)).2

/-- The $2 \times 2$ spherical dilation of a row contraction `c : Fin d → B`
($\sum_{i=1}^d c_i^* c_i \le 1$, $d \ge 1$) in any unital $C^*$-algebra `B`. -/
def sphericalDilation {B : Type w} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {d : ℕ} (_hd : 1 ≤ d) {c : Fin d → B} (hc : ∑ i : Fin d, star (c i) * c i ≤ 1) :
    Fin d → CStarMatrix (Fin 2) (Fin 2) B :=
  if 2 ≤ d then
    fun i ↦
      if i.val = 0 then
        CStarMatrix.twoByTwo (c i) 0 (CFC.sqrt (1 - ∑ j : Fin d, star (c j) * c j)) 0
      else if i.val = 1 then CStarMatrix.twoByTwo (c i) 0 0 1
      else CStarMatrix.twoByTwo (c i) 0 0 0
  else
    fun i ↦ halmosUnitaryDilation (norm_le_one_of_sum_star_mul_le_one hc i)

/-- Every component `sphericalDilation hd hc i` has $(0, 0)$ entry equal to `c i`. -/
@[simp, grind =] theorem sphericalDilation_apply_zero_zero {B : Type w} [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] {d : ℕ} (hd : 1 ≤ d) {c : Fin d → B}
    (hc : ∑ i : Fin d, star (c i) * c i ≤ 1) (i : Fin d) :
    sphericalDilation hd hc i 0 0 = c i := by
  by_cases h2 : 2 ≤ d
  · simp only [sphericalDilation, h2, ↓reduceIte]
    split_ifs <;> rfl
  · simp only [sphericalDilation, h2, ↓reduceIte]; rfl

/-- The dilated tuple `sphericalDilation hd hc` satisfies the exact spherical relation
$\sum_{i=1}^d \tilde c_i^* \tilde c_i = 1$ in `CStarMatrix (Fin 2) (Fin 2) B`. -/
theorem sum_star_mul_sphericalDilation {B : Type w} [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] {d : ℕ} (hd : 1 ≤ d) {c : Fin d → B}
    (hc : ∑ i : Fin d, star (c i) * c i ≤ 1) :
    ∑ i : Fin d, star (sphericalDilation hd hc i) * sphericalDilation hd hc i = 1 := by
  by_cases h2 : 2 ≤ d
  · set r : B := CFC.sqrt (1 - ∑ i : Fin d, star (c i) * c i)
    have hr_sa : star r = r := (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
    have hr_sq : r * r = 1 - ∑ i : Fin d, star (c i) * c i :=
      CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr hc)
    have hterm : ∀ i : Fin d,
        star (sphericalDilation hd hc i) * sphericalDilation hd hc i =
          CStarMatrix.twoByTwo (star (c i) * c i + if i.val = 0 then r * r else 0) 0 0
            (if i.val = 1 then 1 else 0) := fun i ↦ by
      simp only [sphericalDilation, h2, ↓reduceIte]
      by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceIte, CStarMatrix.star_twoByTwo, CStarMatrix.twoByTwo_mul,
          star_zero, mul_zero, zero_mul, add_zero]
        exact congrArg (fun x ↦ CStarMatrix.twoByTwo (star (c i) * c i + x) 0 0 0)
          (by change star r * r = r * r; rw [hr_sa])
      · by_cases hi1 : i.val = 1
        · simp [hi1]
        · simp [hi0, hi1]
    simp_rw [hterm]
    ext a b
    rw [CStarMatrix.sum_apply]
    fin_cases a <;> fin_cases b
    · change (∑ i : Fin d, (star (c i) * c i + if i.val = 0 then r * r else 0)) = 1
      rw [Finset.sum_add_distrib]
      have hrsum : (∑ i : Fin d, if i.val = 0 then r * r else 0) = r * r := by
        rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin d)]
        · simp
        · intro i _ hi; have hne : i.val ≠ 0 := fun h ↦ hi (Fin.ext h); simp [hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [hrsum, hr_sq]; abel
    · change (∑ _i : Fin d, (0 : B)) = 0; simp
    · change (∑ _i : Fin d, (0 : B)) = 0; simp
    · change (∑ i : Fin d, if i.val = 1 then (1 : B) else 0) = 1
      rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin d)]
      · simp
      · intro i _ hi; have hne : i.val ≠ 1 := fun h ↦ hi (Fin.ext h); simp [hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
  · have hd1 : d = 1 := by omega
    subst hd1; simp [sphericalDilation]

end BlockDilations

end CStarAlgebra

namespace CStarMatrix

/-- The $(0, 0)$ corner compression `M ↦ M 0 0` as a unital completely positive map
`CStarMatrix (Fin 2) (Fin 2) B →CP B` for any unital $C^*$-algebra `B`. -/
def topLeftCP (B : Type w) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] :
    CStarMatrix (Fin 2) (Fin 2) B →CP B where
  toLinearMap :=
    { toFun := fun M ↦ M 0 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_cstarMatrix_nonneg' := fun k X hX ↦ by
    have hY : 0 ≤ CStarMatrix.blockNonUnitalStarAlgEquiv X :=
      (CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff X).mpr hX
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg] at hY ⊢
    intro v
    let w : Fin k × Fin 2 → B := fun p ↦ if p.2 = 0 then v p.1 else 0
    have hw := hY w
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hsum : (∑ i : Fin k, ∑ j : Fin k, star (v i) * (X i j) 0 0 * v j) =
        ∑ p : Fin k × Fin 2, ∑ q : Fin k × Fin 2,
          star (w p) * CStarMatrix.blockNonUnitalStarAlgEquiv X p q * w q := by
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, w, ↓reduceIte, h10,
        star_zero, zero_mul, mul_zero, add_zero, Finset.sum_const_zero,
        CStarMatrix.blockNonUnitalStarAlgEquiv_apply]
    change 0 ≤ ∑ i : Fin k, ∑ j : Fin k, star (v i) * (X i j) 0 0 * v j
    rw [hsum]; exact hw

/-- Evaluation of `CStarMatrix.topLeftCP B` at a $2 \times 2$ matrix `M` is `M 0 0`. -/
@[simp, grind =] theorem topLeftCP_apply {B : Type w} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (M : CStarMatrix (Fin 2) (Fin 2) B) : topLeftCP B M = M 0 0 := rfl

/-- `CStarMatrix.topLeftCP B` is unital. -/
theorem topLeftCP_one (B : Type w) [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] : topLeftCP B 1 = 1 := rfl

end CStarMatrix

namespace CStarAlgebra

section UniversalUCP

/-- Spectral partial order on `EnvelopingCStar R B hB`. -/
instance instPartialOrderEnvelopingCStar {R : Type u} [Ring R] [StarRing R] [Algebra ℂ R]
    [StarModule ℂ R] {B : R → ℝ} {hB : ∀ x, 0 ≤ B x} :
    PartialOrder (EnvelopingCStar R B hB) := CStarAlgebra.spectralOrder _

/-- Spectral star-ordered ring structure on `EnvelopingCStar R B hB`. -/
instance instStarOrderedRingEnvelopingCStar {R : Type u} [Ring R] [StarRing R] [Algebra ℂ R]
    [StarModule ℂ R] {B : R → ℝ} {hB : ∀ x, 0 ≤ B x} :
    StarOrderedRing (EnvelopingCStar R B hB) := CStarAlgebra.spectralOrderedRing _

/-- Spectral partial order on `SphericalCStar d`. -/
instance instPartialOrderSphericalCStar (d : ℕ) : PartialOrder (SphericalCStar d) :=
  CStarAlgebra.spectralOrder _

/-- Spectral star-ordered ring structure on `SphericalCStar d`. -/
instance instStarOrderedRingSphericalCStar (d : ℕ) : StarOrderedRing (SphericalCStar d) :=
  CStarAlgebra.spectralOrderedRing _

private def compressTopLeftCP {A : Type*} {B : Type w} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (π : A →⋆ₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) B) : A →CP B where
  toLinearMap := (CStarMatrix.topLeftCP B).toLinearMap.comp π.toLinearMap
  map_cstarMatrix_nonneg' := fun k M hM ↦ by
    have hπM : 0 ≤ M.map π := CompletelyPositiveMapClass.map_cstarMatrix_nonneg' π k M hM
    have hres := (CStarMatrix.topLeftCP B).map_cstarMatrix_nonneg' k (M.map π) hπM
    convert hres using 1; ext i j; rfl

/-- Universal UCP map constructor from `FreeSymmetryCStar d`: every `d`-tuple of self-adjoint
contractions in a unital $C^*$-algebra `B` is the image of `freeSymmetryTuple d` under a UCP map
`FreeSymmetryCStar d →CP B`. -/
theorem FreeSymmetryCStar.exists_ucp_map_tuple {d : ℕ} {B : Type w} [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] (h : Fin d → B)
    (hh : ∀ i : Fin d, IsSelfAdjoint (h i) ∧ ‖h i‖ ≤ 1) :
    ∃ Φ : FreeSymmetryCStar d →CP B, Φ 1 = 1 ∧ ∀ i : Fin d, Φ (freeSymmetryTuple d i) = h i := by
  let U : Fin d → CStarMatrix (Fin 2) (Fin 2) B := fun i ↦ symmetryDilation (hh i).1 (hh i).2
  let π : FreeSymmetryCStar d →⋆ₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) B :=
    FreeSymmetryCStar.lift U fun i ↦
      ⟨isSelfAdjoint_symmetryDilation (hh i).1 (hh i).2,
       symmetryDilation_mul_self (hh i).1 (hh i).2⟩
  refine ⟨compressTopLeftCP π, ?_, fun i ↦ ?_⟩
  · change (π 1) 0 0 = 1; rw [map_one]; rfl
  · change (π (freeSymmetryTuple d i)) 0 0 = h i
    rw [FreeSymmetryCStar.lift_freeSymmetryTuple]; rfl

/-- Universal UCP map constructor from `FreeGroupCStar d`: every `d`-tuple of contractions in a
unital $C^*$-algebra `B` is the image of `freeUnitaryTuple d` under a UCP map
`FreeGroupCStar d →CP B`. -/
theorem FreeGroupCStar.exists_ucp_map_tuple {d : ℕ} {B : Type w} [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] (c : Fin d → B) (hc : ∀ i : Fin d, ‖c i‖ ≤ 1) :
    ∃ Φ : FreeGroupCStar d →CP B, Φ 1 = 1 ∧ ∀ i : Fin d, Φ (freeUnitaryTuple d i) = c i := by
  let U : Fin d → unitary (CStarMatrix (Fin 2) (Fin 2) B) := fun i ↦
    ⟨halmosUnitaryDilation (hc i), halmosUnitaryDilation_mem_unitary (hc i)⟩
  let π : FreeGroupCStar d →⋆ₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) B := FreeGroupCStar.lift U
  refine ⟨compressTopLeftCP π, ?_, fun i ↦ ?_⟩
  · change (π 1) 0 0 = 1; rw [map_one]; rfl
  · change (π (freeUnitaryTuple d i)) 0 0 = c i
    rw [FreeGroupCStar.lift_freeUnitaryTuple]; rfl

/-- Universal UCP map constructor from `SphericalCStar d` ($d \ge 1$): every row contraction
`c : Fin d → B` ($\sum_{i=1}^d c_i^* c_i \le 1$) in a unital $C^*$-algebra `B` is the image of
`sphericalGen d` under a UCP map `SphericalCStar d →CP B`. -/
theorem SphericalCStar.exists_ucp_map_tuple {d : ℕ} (hd : 1 ≤ d) {B : Type w} [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] (c : Fin d → B)
    (hc : ∑ i : Fin d, star (c i) * c i ≤ 1) :
    ∃ Φ : SphericalCStar d →CP B, Φ 1 = 1 ∧ ∀ i : Fin d, Φ (sphericalGen d i) = c i := by
  let π : SphericalCStar d →⋆ₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) B :=
    SphericalCStar.lift (sphericalDilation hd hc) (sum_star_mul_sphericalDilation hd hc)
  refine ⟨compressTopLeftCP π, ?_, fun i ↦ ?_⟩
  · change (π 1) 0 0 = 1; rw [map_one]; rfl
  · change (π (sphericalGen d i)) 0 0 = c i
    rw [SphericalCStar.lift_sphericalGen, sphericalDilation_apply_zero_zero]

end UniversalUCP

end CStarAlgebra

end
