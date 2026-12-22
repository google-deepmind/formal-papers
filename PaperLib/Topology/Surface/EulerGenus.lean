module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Homological
public import TauCeti.AlgebraicTopology.Singular.SurfaceGenus
public import TauCeti.Topology.CWComplex.Classical.Covering
public import TauCeti.Topology.CWComplex.Classical.RealProjective.Basic
public import TauCeti.Topology.CWComplex.Classical.RealProjective.Grassmannian
public import TauCeti.Topology.CWComplex.Classical.RealProjective.Inclusion

import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Covering
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Puncture
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Surface.Basic
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Surface.Cover
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Torus
import TauCeti.AlgebraicTopology.Cellular.RealProjective.Homology
import TauCeti.AlgebraicTopology.Singular.Torus.Basic
import TauCeti.Analysis.Complex.RiemannSurface.PowerMap
import TauCeti.Topology.Covering.Clopen
import TauCeti.Topology.Covering.Quotient

/-!
# Homological Surface Genus, Covering Constraints, and Topological Riemann--Hurwitz

This module develops homotopy invariance and canonical evaluations of the rational homological
surface genus (`TauCeti.surfaceGenus`), the Euler characteristic of real projective spaces
(`TauCeti.RealProjectiveSpace`), the closed homologically oriented Euler--genus inequality and
puncture formula, finite-sheeted covering divisibility, self-covering rigidity, Kneser's covering
genus inequality, and the topological Riemann--Hurwitz formula for finite-locus branched surface
maps:

1. **Homological surface genus (`surfaceGenus`)**: homotopy and homeomorphism invariance,
   vanishing on empty and subsingleton spaces, higher-dimensional spheres (`n ≥ 2`), the Riemann
   sphere `OnePoint ℂ`, and all real projective spaces `RealProjectiveSpace n`, together with exact
   torus evaluations `surfaceGenus (ι → Circle) = Nat.card ι / 2`,
   `surfaceGenus (Circle × Circle) = 1`, `surfaceGenus (Fin (2 * m) → Circle) = m`, and realization
   of every natural number on compact connected Hausdorff `[Nontrivial]` spaces.
2. **Real projective Euler characteristics**: `2 * eulerChar (RealProjectiveSpace n) = 1 + (-1) ^ n`
   and the parity formulas `eulerChar (RealProjectiveSpace (2 * k)) = 1`,
   `eulerChar (RealProjectiveSpace 2) = 1`, and
   `eulerChar (RealProjectiveSpace (2 * k + 1)) = 0`.
3. **Closed oriented surface Euler--genus bound and punctures**: for a compact connected Hausdorff
   surface `M` of finite CW type charted on a two-dimensional real normed space `E` with a
   homological orientation `o`, `eulerChar M ≤ 2 - 2 * surfaceGenus M` with equality iff `b₁(M)` is
   even, `eulerChar M = 2 ↔ b₁(M) = 0`, and puncturing any Hausdorff two-dimensional charted space
   at a finite set `S` satisfies `eulerChar ↥Sᶜ = eulerChar X - S.ncard`.
4. **Finite-sheeted covering constraints and Kneser's inequality**: finite CW lifting,
   multiplicativity and divisibility of `eulerChar`, exact sign trichotomy preservation,
   non-existence of finite-fiber covering maps `ℝP² → S²`, `S¹ × S¹ → S²`, and `S² → S¹ × S¹`,
   self-covering Euler rigidity (`χ(E) = χ(B) ≠ 0 → d = 1` and `d = 1 → IsHomeomorph p`), and
   Kneser's genus relation `(g_E : ℤ) - 1 = d * ((g_B : ℤ) - 1)` with `g_B ≤ g_E` (`g_B ≥ 1`) and
   `g_B < g_E` (`g_B ≥ 2`, `d ≥ 2`).
5. **Topological Riemann--Hurwitz formula**: for a continuous map `f : X → Y` between Hausdorff
   spaces of finite CW type charted on two-dimensional real normed spaces that restricts outside a
   finite locus `B ⊆ Y` (with `f ⁻¹' B` finite) to a `d`-sheeted finite-fiber covering map,
   `eulerChar X = d * eulerChar Y - (d * B.ncard - (f ⁻¹' B).ncard)` and, under local multiplicity
   summation `∑ᶠ x ∈ f ⁻¹' {y}, e x = d` (`e x ≥ 1`),
   `eulerChar X = d * eulerChar Y - ∑ᶠ x ∈ f ⁻¹' B, (e x - 1)`, witnessed by a concrete branched
   double cover of `OnePoint ℂ`.

## Main declarations

- `ContinuousMap.HomotopyEquiv.surfaceGenus_eq`, `Homeomorph.surfaceGenus_eq`: homotopy and
  homeomorphism invariance of `TauCeti.surfaceGenus`.
- `TauCeti.surfaceGenus_of_isEmpty`, `TauCeti.surfaceGenus_of_subsingleton`,
  `TauCeti.surfaceGenus_sphere_of_two_le`, `TauCeti.surfaceGenus_onePoint_complex`,
  `TauCeti.surfaceGenus_realProjectiveSpace`: genus-zero evaluations.
- `TauCeti.surfaceGenus_pi_circle`, `TauCeti.surfaceGenus_fin_circle`,
  `TauCeti.surfaceGenus_circle_prod_circle`, `TauCeti.surfaceGenus_fin_two_mul_circle`,
  `TauCeti.exists_compact_connected_nontrivial_surfaceGenus_eq`: torus genus formulas and
  all-`ℕ` realization.
- `TauCeti.RealProjectiveSpace.two_mul_eulerChar`,
  `TauCeti.RealProjectiveSpace.eulerChar_two_mul`,
  `TauCeti.RealProjectiveSpace.eulerChar_two`,
  `TauCeti.RealProjectiveSpace.eulerChar_two_mul_add_one`: Euler characteristics of `ℝPⁿ`.
- `TauCeti.HomologicalOrientation.eulerChar_le_two_sub_two_mul_surfaceGenus`,
  `TauCeti.HomologicalOrientation.eulerChar_eq_two_sub_two_mul_surfaceGenus_iff`,
  `TauCeti.HomologicalOrientation.eulerChar_eq_two_iff`,
  `TauCeti.HomologicalOrientation.surfaceGenus_eq_zero_of_eulerChar_eq_two`,
  `TauCeti.eulerChar_compl_of_finite_of_finrank_eq_two`,
  `TauCeti.HomologicalOrientation.eulerChar_compl_le_two_sub_two_mul_surfaceGenus_sub`:
  closed oriented Euler--genus inequality, parity criterion, and puncture formulas.
- `TauCeti.eulerChar_dvd_of_isCoveringMap`,
  `TauCeti.eulerChar_pos_iff_of_isCoveringMap`,
  `TauCeti.eulerChar_eq_zero_iff_of_isCoveringMap`,
  `TauCeti.eulerChar_neg_iff_of_isCoveringMap`,
  `TauCeti.not_exists_isCoveringMap_realProjectiveSpace_two_sphere`,
  `TauCeti.not_exists_isCoveringMap_torus_sphere`,
  `TauCeti.not_exists_isCoveringMap_sphere_torus`: covering divisibility, sign trichotomy, and
  covering non-existence theorems.
- `TauCeti.degree_eq_one_of_isCoveringMap_of_eulerChar_eq`,
  `TauCeti.bijective_of_natCard_fiber_eq_one`,
  `TauCeti.homeomorphOfIsCoveringMapOfNatCardEqOne`,
  `TauCeti.isHomeomorph_of_isCoveringMap_of_natCard_eq_one`: self-covering Euler rigidity.
- `TauCeti.kneser_genus_sub_one_eq_mul`,
  `TauCeti.kneser_genus_le_of_isCoveringMap`,
  `TauCeti.kneser_genus_lt_of_isCoveringMap`: Kneser's covering genus identity and inequalities.
- `TauCeti.finiteCWType_compl_preimage_of_isCoveringMap`,
  `TauCeti.eulerChar_eq_of_isCoveringMap_compl`,
  `TauCeti.ncard_preimage_le_mul_ncard_of_finsum_eq`,
  `TauCeti.finsum_sub_one_eq_mul_ncard_sub_ncard`,
  `TauCeti.eulerChar_riemannHurwitz_of_isCoveringMap_compl`,
  `TauCeti.exists_nontrivial_riemannHurwitz_branched_witness`: topological Riemann--Hurwitz formula
  and non-vacuity witness.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Limits Metric Module OnePoint Set Topology

/-! ### Homotopy invariance and evaluations of homological surface genus -/

/-- A homotopy equivalence between topological spaces preserves `TauCeti.surfaceGenus`. -/
theorem ContinuousMap.HomotopyEquiv.surfaceGenus_eq {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) :
    TauCeti.surfaceGenus X = TauCeti.surfaceGenus Y := by
  rw [TauCeti.surfaceGenus_def, TauCeti.surfaceGenus_def,
    (e.singularHomologyIso (ModuleCat.of ℚ ℚ) 1).toLinearEquiv.finrank_eq]

/-- A homeomorphism between topological spaces preserves `TauCeti.surfaceGenus`. -/
theorem Homeomorph.surfaceGenus_eq {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    TauCeti.surfaceGenus X = TauCeti.surfaceGenus Y :=
  e.toHomotopyEquiv.surfaceGenus_eq

namespace TauCeti

section SurfaceGenusEvaluations

/-- An empty topological space has homological surface genus `0`. -/
@[simp, grind =]
theorem surfaceGenus_of_isEmpty (X : Type) [TopologicalSpace X] [IsEmpty X] :
    surfaceGenus X = 0 := by
  have hz : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)).obj
      (TopCat.of X)) :=
    (isZero_reducedSingularHomologyFunctor_of_isEmpty (ModuleCat.of ℚ ℚ) (TopCat.of X) 1).of_iso
      ((reducedSingularHomologySuccIso (ModuleCat.of ℚ ℚ) 0).app (TopCat.of X)).symm
  have := ModuleCat.isZero_iff_subsingleton.1 hz
  rw [surfaceGenus_def, finrank_zero_of_subsingleton, Nat.zero_div]

/-- Any topological space with at most one point (empty or contractible singleton) has homological
surface genus `0`. -/
@[simp, grind =]
theorem surfaceGenus_of_subsingleton (X : Type) [TopologicalSpace X] [Subsingleton X] :
    surfaceGenus X = 0 := by
  rcases isEmpty_or_nonempty X with _ | _
  · exact surfaceGenus_of_isEmpty X
  · exact surfaceGenus_eq_zero_of_contractibleSpace X

/-- The unit sphere in a real normed vector space of dimension at least `3` has homological surface
genus `0`. -/
theorem surfaceGenus_sphere_of_finrank_ge_three {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hE : 3 ≤ finrank ℝ E) :
    surfaceGenus (sphere (0 : E) 1) = 0 := by
  obtain ⟨d, hd⟩ : ∃ d, finrank ℝ E = d + 1 := ⟨finrank ℝ E - 1, by omega⟩
  have hne : (1 : ℕ) ≠ d := by omega
  rw [surfaceGenus_def,
    ModuleCat.finrank_singularHomology_sphere_of_finrank_eq_succ (ModuleCat.of ℚ ℚ) hd 1]
  simp [hne]

/-- For every `n ≥ 2`, the Euclidean `n`-sphere `Sⁿ` has homological surface genus `0`. -/
theorem surfaceGenus_sphere_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    surfaceGenus (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) = 0 := by
  apply surfaceGenus_sphere_of_finrank_ge_three
  rw [finrank_euclideanSpace_fin]
  omega

/-- For every `n ≥ 2`, `TopCat.sphere.{0} n` has homological surface genus `0`. -/
theorem surfaceGenus_topCatSphere_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    surfaceGenus (TopCat.sphere.{0} n) = 0 := by
  have hne : (1 : ℕ) ≠ n := by omega
  rw [surfaceGenus_def, ModuleCat.finrank_singularHomology_sphere (ModuleCat.of ℚ ℚ) n 1]
  simp [hne]

/-- The Riemann sphere `OnePoint ℂ` has homological surface genus `0`. -/
@[simp, grind =]
theorem surfaceGenus_onePoint_complex : surfaceGenus (OnePoint ℂ) = 0 := by
  have heq : finrank ℝ ℂ + 1 = Fintype.card (Fin 3) := by
    rw [Complex.finrank_real_complex]
    rfl
  rw [(onePointEquivSphereOfFinrankEq (V := ℂ) (ι := Fin 3) heq).surfaceGenus_eq]
  exact surfaceGenus_sphere_of_two_le (n := 2) (by omega)

/-- Every real projective space `RealProjectiveSpace n` (`n : ℕ`) has homological surface genus
`0`. -/
@[simp]
theorem surfaceGenus_realProjectiveSpace (n : ℕ) :
    surfaceGenus (RealProjectiveSpace n) = 0 := by
  rw [surfaceGenus_def,
    RealProjectiveSpace.finrank_singularHomology_of_two_ne_zero (two_ne_zero' ℚ) 1]
  split_ifs <;> rfl

/-- Homeomorphism identifying `Circle` with `TopCat.sphere.{0} 1`. -/
def circleHomeomorphTopCatSphereOne : Circle ≃ₜ TopCat.sphere.{0} 1 :=
  Circle.homeomorphSphere.trans <|
    (sphereHomeomorphOfFinrankEq
      (Complex.finrank_real_complex.trans (finrank_euclideanSpace_ulift_fin.{0} 2).symm)).trans
      (diskBoundaryHomeomorph.{0} 2).symm

/-- A finite product of copies of `TopCat.sphere.{0} 1` indexed by `ι` has homological surface
genus `Nat.card ι / 2`. -/
@[simp]
theorem surfaceGenus_pi_topCatSphere_one (ι : Type) [Finite ι] :
    surfaceGenus (ι → TopCat.sphere.{0} 1) = Nat.card ι / 2 := by
  rw [surfaceGenus_def, ModuleCat.finrank_singularHomology_torus (ModuleCat.of ℚ ℚ) ι 1,
    Nat.choose_one_right, finrank_self ℚ, mul_one]

/-- A finite product torus `ι → Circle` has homological surface genus `Nat.card ι / 2`. -/
@[simp]
theorem surfaceGenus_pi_circle (ι : Type) [Finite ι] :
    surfaceGenus (ι → Circle) = Nat.card ι / 2 := by
  rw [(Homeomorph.piCongrRight fun _ : ι ↦ circleHomeomorphTopCatSphereOne).surfaceGenus_eq,
    surfaceGenus_pi_topCatSphere_one]

/-- The `n`-dimensional torus `Fin n → Circle` has homological surface genus `n / 2`. -/
theorem surfaceGenus_fin_circle (n : ℕ) :
    surfaceGenus (Fin n → Circle) = n / 2 := by
  rw [surfaceGenus_pi_circle, Nat.card_fin]

/-- The two-dimensional product torus `Circle × Circle` has homological surface genus `1`. -/
@[simp, grind =]
theorem surfaceGenus_circle_prod_circle :
    surfaceGenus (Circle × Circle) = 1 := by
  rw [← (Homeomorph.piFinTwo fun _ ↦ Circle).surfaceGenus_eq, surfaceGenus_fin_circle]

/-- The `2m`-dimensional torus `Fin (2 * m) → Circle` has homological surface genus `m`. -/
theorem surfaceGenus_fin_two_mul_circle (m : ℕ) :
    surfaceGenus (Fin (2 * m) → Circle) = m := by
  rw [surfaceGenus_fin_circle, Nat.mul_div_right _ two_pos]

private lemma nontrivial_circle : Nontrivial Circle := by
  refine ⟨⟨1, -1, ?_⟩⟩
  intro h
  have hc := congrArg (fun z : Circle ↦ (z : ℂ)) h
  norm_num at hc

private lemma connectedSpace_circle : ConnectedSpace Circle :=
  have _ : ConnectedSpace (sphere (0 : ℂ) 1) :=
    isConnected_iff_connectedSpace.1 <| isConnected_sphere (by
      rw [← finrank_eq_rank, Complex.finrank_real_complex]
      exact_mod_cast one_lt_two) (0 : ℂ) zero_le_one
  Circle.homeomorphSphere.symm.surjective.connectedSpace Circle.homeomorphSphere.symm.continuous

/-- Every natural number `m : ℕ` is realized as `surfaceGenus X` on a compact, connected,
Hausdorff, `[Nontrivial]` topological space `X`. -/
theorem exists_compact_connected_nontrivial_surfaceGenus_eq (m : ℕ) :
    ∃ (X : Type) (_ : TopologicalSpace X),
      CompactSpace X ∧ ConnectedSpace X ∧ T2Space X ∧ Nontrivial X ∧ surfaceGenus X = m := by
  have _ : ConnectedSpace Circle := connectedSpace_circle
  have _ : Nontrivial Circle := nontrivial_circle
  refine ⟨Fin (2 * m + 1) → Circle, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ?_⟩
  rw [surfaceGenus_fin_circle]
  omega

end SurfaceGenusEvaluations

/-! ### Euler characteristic of real projective spaces -/

namespace RealProjectiveSpace

/-- Every fiber of the antipodal covering map `mk n : Sⁿ → ℝPⁿ` is finite. -/
theorem finite_fiber_mk (n : ℕ) (x : RealProjectiveSpace n) :
    Finite ↥(mk n ⁻¹' {x}) :=
  (isQuotientCoveringMap_mk n).finite_fiber x

/-- Every fiber of the antipodal covering map `mk n : Sⁿ → ℝPⁿ` has cardinality `2`. -/
theorem natCard_fiber_mk (n : ℕ) (x : RealProjectiveSpace n) :
    Nat.card ↥(mk n ⁻¹' {x}) = 2 := by
  induction x using RealProjectiveSpace.inductionOn with
  | h y =>
    have hne : y ≠ -y := ne_neg_of_mem_unit_sphere ℝ y
    have hset : mk n ⁻¹' {mk n y} = {y, -y} := by
      ext z
      simp [mk_eq_mk_iff]
    rw [Nat.card_coe_set_eq, hset, Set.ncard_pair hne]

/-- Twice the Euler characteristic of `RealProjectiveSpace n` equals `1 + (-1) ^ n`. -/
theorem two_mul_eulerChar (n : ℕ) :
    2 * eulerChar (RealProjectiveSpace n) = 1 + (-1 : ℤ) ^ n := by
  have h := eulerChar_eq_mul_of_isCoveringMap (isCoveringMap_mk n) (finite_fiber_mk n)
    (natCard_fiber_mk n)
  have hS : eulerChar (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) = 1 + (-1 : ℤ) ^ n :=
    eulerChar_sphere (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n + 1))
  omega

/-- Even-dimensional real projective spaces `ℝP^{2k}` have Euler characteristic `1`. -/
@[simp]
theorem eulerChar_two_mul (k : ℕ) :
    eulerChar (RealProjectiveSpace (2 * k)) = 1 := by
  have h := two_mul_eulerChar (2 * k)
  rw [pow_mul, neg_one_sq, one_pow] at h
  omega

/-- The real projective plane `ℝP²` has Euler characteristic `1`. -/
@[simp, grind =]
theorem eulerChar_two : eulerChar (RealProjectiveSpace 2) = 1 :=
  eulerChar_two_mul 1

/-- Odd-dimensional real projective spaces `ℝP^{2k+1}` have Euler characteristic `0`. -/
@[simp]
theorem eulerChar_two_mul_add_one (k : ℕ) :
    eulerChar (RealProjectiveSpace (2 * k + 1)) = 0 := by
  have h := two_mul_eulerChar (2 * k + 1)
  rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one] at h
  omega

end RealProjectiveSpace

/-! ### Closed oriented surface Euler--genus bound and finite punctures -/

/-- Removing a finite subset `S` from a Hausdorff space `X` charted on a two-dimensional real
normed space `E` decreases the Euler characteristic by `S.ncard` whenever `X` and `↥Sᶜ` have finite
CW type. -/
theorem eulerChar_compl_of_finite_of_finrank_eq_two {X : Type*} {E : Type*}
    [TopologicalSpace X] [T2Space X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X] {S : Set X} (hn : finrank ℝ E = 2) (hS : S.Finite)
    [FiniteCWType X] [FiniteCWType ↥Sᶜ] :
    eulerChar ↥Sᶜ = eulerChar X - (S.ncard : ℤ) := by
  rw [eulerChar_compl_of_finite (E := E) hS, hn]
  ring

namespace HomologicalOrientation

section ClosedSurfaceBounds

variable {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [FiniteCWType M] (o : HomologicalOrientation M E 2) (hn : finrank ℝ E = 2)

include o hn

/-- For a compact connected Hausdorff space `M` of finite CW type charted on a two-dimensional real
normed space `E` with a homological orientation `o`, `eulerChar M ≤ 2 - 2 * surfaceGenus M`. -/
theorem eulerChar_le_two_sub_two_mul_surfaceGenus :
    eulerChar M ≤ 2 - 2 * (surfaceGenus M : ℤ) := by
  rw [o.eulerChar_eq_two_sub_finrank_singularHomology_one hn, surfaceGenus_def]
  omega

/-- Equality `eulerChar M = 2 - 2 * surfaceGenus M` holds if and only if the first rational Betti
number `finrank ℚ H₁(M; ℚ)` is even. -/
theorem eulerChar_eq_two_sub_two_mul_surfaceGenus_iff :
    eulerChar M = 2 - 2 * (surfaceGenus M : ℤ) ↔
      Even (finrank ℚ
        (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)).obj
          (TopCat.of M))) := by
  set b₁ := finrank ℚ
    (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of M))
  rw [o.eulerChar_eq_two_sub_finrank_singularHomology_one hn, surfaceGenus_def]
  change (2 - (b₁ : ℤ) = 2 - 2 * ((b₁ / 2 : ℕ) : ℤ)) ↔ Even b₁
  constructor
  · intro h
    have hb : b₁ = 2 * (b₁ / 2) := by omega
    exact ⟨b₁ / 2, hb.trans (two_mul _)⟩
  · rintro ⟨k, hk⟩
    omega

/-- For a closed homologically oriented surface `M` of finite CW type, `eulerChar M = 2` if and
only if `finrank ℚ H₁(M; ℚ) = 0`. -/
theorem eulerChar_eq_two_iff :
    eulerChar M = 2 ↔
      finrank ℚ
        (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)).obj
          (TopCat.of M)) = 0 := by
  rw [o.eulerChar_eq_two_sub_finrank_singularHomology_one hn]
  omega

/-- If a closed homologically oriented surface `M` of finite CW type has `eulerChar M = 2`, then
`surfaceGenus M = 0`. -/
theorem surfaceGenus_eq_zero_of_eulerChar_eq_two (hχ : eulerChar M = 2) :
    surfaceGenus M = 0 := by
  rw [surfaceGenus_def, (o.eulerChar_eq_two_iff hn).1 hχ, Nat.zero_div]

/-- Puncturing a closed homologically oriented surface `M` at a finite set `S` (such that `↥Sᶜ`
has finite CW type) gives `eulerChar ↥Sᶜ ≤ 2 - 2 * surfaceGenus M - S.ncard`. -/
theorem eulerChar_compl_le_two_sub_two_mul_surfaceGenus_sub {S : Set M} (hS : S.Finite)
    [FiniteCWType ↥Sᶜ] :
    eulerChar ↥Sᶜ ≤ 2 - 2 * (surfaceGenus M : ℤ) - (S.ncard : ℤ) := by
  rw [eulerChar_compl_of_finite_of_finrank_eq_two hn hS]
  have h := o.eulerChar_le_two_sub_two_mul_surfaceGenus hn
  omega

end ClosedSurfaceBounds

end HomologicalOrientation

/-! ### Finite-sheeted covering divisibility, self-covering rigidity, and Kneser's inequality -/

section CoveringAndKneser

universe u v

/-- In a `d`-sheeted finite-fiber covering map `p : E → B` over a space `B` of finite CW type,
`eulerChar B` divides `eulerChar E` in `ℤ`. -/
theorem eulerChar_dvd_of_isCoveringMap {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    [FiniteCWType B] {p : E → B} (hp : IsCoveringMap p) (hfin : ∀ b : B, Finite ↥(p ⁻¹' {b}))
    {d : ℕ} (hd : ∀ b : B, Nat.card ↥(p ⁻¹' {b}) = d) :
    eulerChar B ∣ @eulerChar E _ (hp.finiteCWType hfin) := by
  let _ : FiniteCWType E := hp.finiteCWType hfin
  rw [eulerChar_eq_mul_of_isCoveringMap hp hfin hd]
  exact ⟨d, mul_comm _ _⟩

/-- Sign preservation (`> 0`) of Euler characteristic along a `d`-sheeted covering map with
`1 ≤ d`. -/
theorem eulerChar_pos_iff_of_isCoveringMap {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    [FiniteCWType B] {p : E → B} (hp : IsCoveringMap p) (hfin : ∀ b : B, Finite ↥(p ⁻¹' {b}))
    {d : ℕ} (hd_pos : 1 ≤ d) (hd : ∀ b : B, Nat.card ↥(p ⁻¹' {b}) = d) :
    0 < @eulerChar E _ (hp.finiteCWType hfin) ↔ 0 < eulerChar B := by
  let _ : FiniteCWType E := hp.finiteCWType hfin
  rw [eulerChar_eq_mul_of_isCoveringMap hp hfin hd]
  have hdZ : (0 : ℤ) < (d : ℤ) := by omega
  exact mul_pos_iff_of_pos_left hdZ

/-- Vanishing equivalence (`= 0`) of Euler characteristic along a `d`-sheeted covering map with
`1 ≤ d`. -/
theorem eulerChar_eq_zero_iff_of_isCoveringMap {E B : Type u} [TopologicalSpace E]
    [TopologicalSpace B] [FiniteCWType B] {p : E → B} (hp : IsCoveringMap p)
    (hfin : ∀ b : B, Finite ↥(p ⁻¹' {b})) {d : ℕ} (hd_pos : 1 ≤ d)
    (hd : ∀ b : B, Nat.card ↥(p ⁻¹' {b}) = d) :
    @eulerChar E _ (hp.finiteCWType hfin) = 0 ↔ eulerChar B = 0 := by
  let _ : FiniteCWType E := hp.finiteCWType hfin
  rw [eulerChar_eq_mul_of_isCoveringMap hp hfin hd, mul_eq_zero]
  have hdZ : (d : ℤ) ≠ 0 := by omega
  exact or_iff_right hdZ

/-- Sign preservation (`< 0`) of Euler characteristic along a `d`-sheeted covering map with
`1 ≤ d`. -/
theorem eulerChar_neg_iff_of_isCoveringMap {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    [FiniteCWType B] {p : E → B} (hp : IsCoveringMap p) (hfin : ∀ b : B, Finite ↥(p ⁻¹' {b}))
    {d : ℕ} (hd_pos : 1 ≤ d) (hd : ∀ b : B, Nat.card ↥(p ⁻¹' {b}) = d) :
    @eulerChar E _ (hp.finiteCWType hfin) < 0 ↔ eulerChar B < 0 := by
  let _ : FiniteCWType E := hp.finiteCWType hfin
  rw [eulerChar_eq_mul_of_isCoveringMap hp hfin hd]
  have hdZ : (1 : ℤ) ≤ (d : ℤ) := Nat.cast_le.2 hd_pos
  constructor
  · intro h
    by_contra hB
    have hB0 : 0 ≤ eulerChar B := not_lt.1 hB
    have hprod : 0 ≤ (d : ℤ) * eulerChar B := mul_nonneg (by omega) hB0
    linarith
  · intro h
    nlinarith [hdZ, h]

private theorem exists_pos_constant_card_of_isCoveringMap
    {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
    [Nonempty E] [ConnectedSpace B] {p : E → B}
    (hp : IsCoveringMap p) (hfin : ∀ b : B, Finite ↥(p ⁻¹' {b})) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ b : B, Nat.card ↥(p ⁻¹' {b}) = d := by
  obtain ⟨e₀⟩ := ‹Nonempty E›
  let b₀ := p e₀
  have _ : Finite ↥(p ⁻¹' {b₀}) := hfin b₀
  have _ : Nonempty ↥(p ⁻¹' {b₀}) := ⟨⟨e₀, rfl⟩⟩
  refine ⟨Nat.card ↥(p ⁻¹' {b₀}), Nat.card_pos, fun b ↦ ?_⟩
  obtain ⟨ν⟩ := hp.nonempty_fiber_equiv b b₀
  exact Nat.card_congr ν

/-- There is no covering map with finite fibers from `RealProjectiveSpace 2` onto the `2`-sphere. -/
theorem not_exists_isCoveringMap_realProjectiveSpace_two_sphere :
    ¬ ∃ p : RealProjectiveSpace 2 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        IsCoveringMap p ∧ ∀ y, Finite ↥(p ⁻¹' {y}) := by
  rintro ⟨p, hp, hfin⟩
  have _ : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    connectedSpace_euclideanSphere (by simp)
  obtain ⟨d, _, hd⟩ := exists_pos_constant_card_of_isCoveringMap hp hfin
  have hχ := eulerChar_eq_mul_of_isCoveringMap hp hfin hd
  have hE : eulerChar (RealProjectiveSpace 2) = 1 := RealProjectiveSpace.eulerChar_two
  have hB : eulerChar (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = 2 := by
    rw [eulerChar_sphere (n := 2) (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))]
    norm_num
  rw [hE, hB] at hχ
  omega

/-- There is no covering map with finite fibers from the torus `Circle × Circle` onto the
`2`-sphere. -/
theorem not_exists_isCoveringMap_torus_sphere :
    ¬ ∃ p : Circle × Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        IsCoveringMap p ∧ ∀ y, Finite ↥(p ⁻¹' {y}) := by
  rintro ⟨p, hp, hfin⟩
  have _ : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    connectedSpace_euclideanSphere (by simp)
  obtain ⟨d, _, hd⟩ := exists_pos_constant_card_of_isCoveringMap hp hfin
  have hχ := eulerChar_eq_mul_of_isCoveringMap hp hfin hd
  have hE : eulerChar (Circle × Circle) = 0 := by
    rw [eulerChar_prod, eulerChar_circle, zero_mul]
  have hB : eulerChar (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = 2 := by
    rw [eulerChar_sphere (n := 2) (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))]
    norm_num
  rw [hE, hB] at hχ
  omega

/-- There is no covering map with finite fibers from the `2`-sphere onto the torus
`Circle × Circle`. -/
theorem not_exists_isCoveringMap_sphere_torus :
    ¬ ∃ p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Circle × Circle,
        IsCoveringMap p ∧ ∀ y, Finite ↥(p ⁻¹' {y}) := by
  rintro ⟨p, hp, hfin⟩
  have _ : ConnectedSpace Circle := connectedSpace_circle
  obtain ⟨d, _, hd⟩ := exists_pos_constant_card_of_isCoveringMap hp hfin
  have hχ := eulerChar_eq_mul_of_isCoveringMap hp hfin hd
  have hE : eulerChar (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = 2 := by
    rw [eulerChar_sphere (n := 2) (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))]
    norm_num
  have hB : eulerChar (Circle × Circle) = 0 := by
    rw [eulerChar_prod, eulerChar_circle, zero_mul]
  rw [hE, hB] at hχ
  omega

/-- Self-covering Euler rigidity: if a `d`-sheeted finite-fiber covering map `p : E → B` over a
space `B` of finite CW type satisfies `eulerChar E = eulerChar B` and `eulerChar B ≠ 0`, then
`d = 1`. -/
theorem degree_eq_one_of_isCoveringMap_of_eulerChar_eq {E B : Type u} [TopologicalSpace E]
    [TopologicalSpace B] [FiniteCWType B] {p : E → B} (hp : IsCoveringMap p)
    (hfin : ∀ b : B, Finite ↥(p ⁻¹' {b})) {d : ℕ} (hd : ∀ b : B, Nat.card ↥(p ⁻¹' {b}) = d)
    (hχ : @eulerChar E _ (hp.finiteCWType hfin) = eulerChar B)
    (hne : eulerChar B ≠ 0) : d = 1 := by
  let _ : FiniteCWType E := hp.finiteCWType hfin
  have hmul := eulerChar_eq_mul_of_isCoveringMap hp hfin hd
  have hzero : ((d : ℤ) - 1) * eulerChar B = 0 := by linear_combination hχ - hmul
  rcases mul_eq_zero.1 hzero with hd1 | hb0
  · omega
  · exact absurd hb0 hne

/-- A map whose fibers are all finite of `Nat.card` equal to `1` is bijective. -/
theorem bijective_of_natCard_fiber_eq_one {E : Type u} {B : Type v} {p : E → B}
    (hfin : ∀ b : B, Finite ↥(p ⁻¹' {b})) (hd : ∀ b : B, Nat.card ↥(p ⁻¹' {b}) = 1) :
    Function.Bijective p := by
  refine ⟨fun x₁ x₂ hx ↦ ?_, fun b ↦ ?_⟩
  · have _ : Finite ↥(p ⁻¹' {p x₂}) := hfin (p x₂)
    have hsub : Subsingleton ↥(p ⁻¹' {p x₂}) :=
      Finite.card_le_one_iff_subsingleton.1 (by rw [hd (p x₂)])
    exact congrArg Subtype.val (hsub.elim ⟨x₁, hx⟩ ⟨x₂, rfl⟩)
  · have _ : Finite ↥(p ⁻¹' {b}) := hfin b
    obtain ⟨⟨x, hx⟩⟩ := (Nat.card_pos_iff.1 (by rw [hd b]; exact one_pos)).1
    exact ⟨x, hx⟩

/-- A `1`-sheeted finite-fiber covering map packaged as a bundled `Homeomorph`. -/
def homeomorphOfIsCoveringMapOfNatCardEqOne {E : Type u} {B : Type v} [TopologicalSpace E]
    [TopologicalSpace B] {p : E → B} (hp : IsCoveringMap p)
    (hfin : ∀ b : B, Finite ↥(p ⁻¹' {b})) (hd : ∀ b : B, Nat.card ↥(p ⁻¹' {b}) = 1) :
    E ≃ₜ B :=
  let hbij := bijective_of_natCard_fiber_eq_one hfin hd
  { toEquiv := Equiv.ofBijective p hbij
    continuous_toFun := hp.continuous
    continuous_invFun := by
      rw [continuous_def]
      intro U hU
      have himg : ((Equiv.ofBijective p hbij).symm) ⁻¹' U = p '' U := by
        ext b
        constructor
        · intro hb
          exact ⟨(Equiv.ofBijective p hbij).symm b, hb,
            (Equiv.ofBijective p hbij).apply_symm_apply b⟩
        · rintro ⟨x, hx, rfl⟩
          change (Equiv.ofBijective p hbij).symm ((Equiv.ofBijective p hbij) x) ∈ U
          rwa [(Equiv.ofBijective p hbij).symm_apply_apply]
      change IsOpen (((Equiv.ofBijective p hbij).symm) ⁻¹' U)
      rw [himg]
      exact hp.isOpenMap U hU }

/-- Applying `homeomorphOfIsCoveringMapOfNatCardEqOne` evaluates the covering map `p`. -/
@[simp, grind =]
theorem homeomorphOfIsCoveringMapOfNatCardEqOne_apply {E : Type u} {B : Type v}
    [TopologicalSpace E] [TopologicalSpace B] {p : E → B} (hp : IsCoveringMap p)
    (hfin : ∀ b : B, Finite ↥(p ⁻¹' {b})) (hd : ∀ b : B, Nat.card ↥(p ⁻¹' {b}) = 1) (x : E) :
    homeomorphOfIsCoveringMapOfNatCardEqOne hp hfin hd x = p x := by
  rfl

/-- Any `1`-sheeted finite-fiber covering map is a homeomorphism (`IsHomeomorph p`). -/
theorem isHomeomorph_of_isCoveringMap_of_natCard_eq_one {E : Type u} {B : Type v}
    [TopologicalSpace E] [TopologicalSpace B] {p : E → B} (hp : IsCoveringMap p)
    (hfin : ∀ b : B, Finite ↥(p ⁻¹' {b})) (hd : ∀ b : B, Nat.card ↥(p ⁻¹' {b}) = 1) :
    IsHomeomorph p :=
  isHomeomorph_iff_exists_homeomorph.2
    ⟨homeomorphOfIsCoveringMapOfNatCardEqOne hp hfin hd, by
      funext x
      exact homeomorphOfIsCoveringMapOfNatCardEqOne_apply hp hfin hd x⟩

/-- Kneser's covering genus identity: if `p : E → B` is a `d`-sheeted finite-fiber covering map
over `B` of finite CW type and `eulerChar E = 2 - 2 * gE`, `eulerChar B = 2 - 2 * gB`, then
`(gE : ℤ) - 1 = d * ((gB : ℤ) - 1)`. -/
theorem kneser_genus_sub_one_eq_mul {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    [FiniteCWType B] {p : E → B} (hp : IsCoveringMap p) (hfin : ∀ b : B, Finite ↥(p ⁻¹' {b}))
    {d gE gB : ℕ} (hd : ∀ b : B, Nat.card ↥(p ⁻¹' {b}) = d)
    (hE : @eulerChar E _ (hp.finiteCWType hfin) = 2 - 2 * (gE : ℤ))
    (hB : eulerChar B = 2 - 2 * (gB : ℤ)) :
    (gE : ℤ) - 1 = (d : ℤ) * ((gB : ℤ) - 1) := by
  let _ : FiniteCWType E := hp.finiteCWType hfin
  have hmul := eulerChar_eq_mul_of_isCoveringMap hp hfin hd
  have h2 : 2 * ((gE : ℤ) - 1) = 2 * ((d : ℤ) * ((gB : ℤ) - 1)) := by
    linear_combination -hmul + hE - (d : ℤ) * hB
  linarith

/-- Kneser's covering genus inequality (`gB ≥ 1`): for a `d`-sheeted finite-fiber covering (`d ≥ 1`)
with `eulerChar E = 2 - 2 * gE`, `eulerChar B = 2 - 2 * gB`, and `1 ≤ gB`, one has `gB ≤ gE`. -/
theorem kneser_genus_le_of_isCoveringMap {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    [FiniteCWType B] {p : E → B} (hp : IsCoveringMap p) (hfin : ∀ b : B, Finite ↥(p ⁻¹' {b}))
    {d gE gB : ℕ} (hd_pos : 1 ≤ d) (hd : ∀ b : B, Nat.card ↥(p ⁻¹' {b}) = d)
    (hE : @eulerChar E _ (hp.finiteCWType hfin) = 2 - 2 * (gE : ℤ))
    (hB : eulerChar B = 2 - 2 * (gB : ℤ)) (hgB : 1 ≤ gB) :
    gB ≤ gE := by
  have hk := kneser_genus_sub_one_eq_mul hp hfin hd hE hB
  have hdZ : (1 : ℤ) ≤ (d : ℤ) := Nat.cast_le.2 hd_pos
  have hgBZ : (1 : ℤ) ≤ (gB : ℤ) := Nat.cast_le.2 hgB
  have hge : (gB : ℤ) - 1 ≤ (gE : ℤ) - 1 := by
    rw [hk]
    nlinarith [hdZ, hgBZ]
  omega

/-- Strict Kneser covering genus inequality (`gB ≥ 2`, `d ≥ 2`): under the hypotheses of Kneser's
identity, if `2 ≤ gB` and `2 ≤ d`, then `gB < gE`. -/
theorem kneser_genus_lt_of_isCoveringMap {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    [FiniteCWType B] {p : E → B} (hp : IsCoveringMap p) (hfin : ∀ b : B, Finite ↥(p ⁻¹' {b}))
    {d gE gB : ℕ} (hd : ∀ b : B, Nat.card ↥(p ⁻¹' {b}) = d)
    (hE : @eulerChar E _ (hp.finiteCWType hfin) = 2 - 2 * (gE : ℤ))
    (hB : eulerChar B = 2 - 2 * (gB : ℤ)) (hgB : 2 ≤ gB) (hd2 : 2 ≤ d) :
    gB < gE := by
  have hk := kneser_genus_sub_one_eq_mul hp hfin hd hE hB
  have hdZ : (2 : ℤ) ≤ (d : ℤ) := Nat.cast_le.2 hd2
  have hgBZ : (2 : ℤ) ≤ (gB : ℤ) := Nat.cast_le.2 hgB
  have hgt : (gB : ℤ) - 1 < (gE : ℤ) - 1 := by
    rw [hk]
    nlinarith [hdZ, hgBZ]
  omega

end CoveringAndKneser

/-! ### Topological Riemann--Hurwitz formula for finite-locus branched surface maps -/

section RiemannHurwitz

universe u v w₁ w₂

/-- If `Y \ B` has finite CW type and `f` restricts to a finite-fiber covering map
`↥(f ⁻¹' B)ᶜ → ↥Bᶜ`, then `↥(f ⁻¹' B)ᶜ` has finite CW type. -/
theorem finiteCWType_compl_preimage_of_isCoveringMap {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} {B : Set Y} [FiniteCWType ↥Bᶜ]
    (hcov : IsCoveringMap (fun x : ↥(f ⁻¹' B)ᶜ ↦ (⟨f x.val, x.property⟩ : ↥Bᶜ)))
    (hfin : ∀ y : ↥Bᶜ, Finite ↥((fun x : ↥(f ⁻¹' B)ᶜ ↦ (⟨f x.val, x.property⟩ : ↥Bᶜ)) ⁻¹' {y})) :
    FiniteCWType ↥(f ⁻¹' B)ᶜ :=
  hcov.finiteCWType hfin

/-- Topological Riemann--Hurwitz formula in branch-cardinality form: if `X` and `Y` are Hausdorff
spaces of finite CW type charted on two-dimensional real normed spaces `EX` and `EY`, `B ⊆ Y` and
`f ⁻¹' B ⊆ X` are finite, `↥Bᶜ` has finite CW type, and `f` restricts to a `d`-sheeted finite-fiber
covering map `↥(f ⁻¹' B)ᶜ → ↥Bᶜ`, then
`eulerChar X = d * eulerChar Y - (d * B.ncard - (f ⁻¹' B).ncard)`. -/
theorem eulerChar_eq_of_isCoveringMap_compl {X Y : Type u} {EX : Type w₁} {EY : Type w₂}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
    [NormedAddCommGroup EY] [NormedSpace ℝ EY] [FiniteDimensional ℝ EY]
    [ChartedSpace EX X] [ChartedSpace EY Y] [FiniteCWType X] [FiniteCWType Y]
    (hEX : finrank ℝ EX = 2) (hEY : finrank ℝ EY = 2)
    {f : X → Y} {B : Set Y} (hB : B.Finite) (hfB : (f ⁻¹' B).Finite) [FiniteCWType ↥Bᶜ]
    (hcov : IsCoveringMap (fun x : ↥(f ⁻¹' B)ᶜ ↦ (⟨f x.val, x.property⟩ : ↥Bᶜ)))
    (hfin : ∀ y : ↥Bᶜ, Finite ↥((fun x : ↥(f ⁻¹' B)ᶜ ↦ (⟨f x.val, x.property⟩ : ↥Bᶜ)) ⁻¹' {y}))
    {d : ℕ}
    (hd : ∀ y : ↥Bᶜ, Nat.card ↥((fun x : ↥(f ⁻¹' B)ᶜ ↦ (⟨f x.val, x.property⟩ : ↥Bᶜ)) ⁻¹' {y}) =
      d) :
    eulerChar X = (d : ℤ) * eulerChar Y - ((d : ℤ) * (B.ncard : ℤ) - ((f ⁻¹' B).ncard : ℤ)) := by
  have _ : FiniteCWType ↥(f ⁻¹' B)ᶜ := finiteCWType_compl_preimage_of_isCoveringMap hcov hfin
  have hmul : eulerChar ↥(f ⁻¹' B)ᶜ = (d : ℤ) * eulerChar ↥Bᶜ :=
    eulerChar_eq_mul_of_isCoveringMap hcov hfin hd
  have hpX : eulerChar ↥(f ⁻¹' B)ᶜ = eulerChar X - ((f ⁻¹' B).ncard : ℤ) :=
    eulerChar_compl_of_finite_of_finrank_eq_two hEX hfB
  have hpY : eulerChar ↥Bᶜ = eulerChar Y - (B.ncard : ℤ) :=
    eulerChar_compl_of_finite_of_finrank_eq_two hEY hB
  linear_combination hmul - hpX + (d : ℤ) * hpY

private lemma finsum_ramification_aux {X : Type u} {Y : Type v} {f : X → Y} {B : Set Y}
    (hB : B.Finite) (hfB : (f ⁻¹' B).Finite) {e : X → ℕ} {d : ℕ}
    (hsum : ∀ y ∈ B, ∑ᶠ x ∈ f ⁻¹' {y}, e x = d) (hpos : ∀ x ∈ f ⁻¹' B, 1 ≤ e x) :
    (∑ x ∈ hfB.toFinset, (e x - 1)) + (f ⁻¹' B).ncard = d * B.ncard := by
  classical
  have hfib_sum : ∀ y ∈ hB.toFinset, (∑ x ∈ hfB.toFinset with f x = y, e x) = d := by
    intro y hy
    have hyB : y ∈ B := hB.mem_toFinset.1 hy
    have hsub : f ⁻¹' {y} ⊆ f ⁻¹' B := fun x hx ↦ by
      rw [mem_preimage]
      have hxy : f x = y := hx
      exact hxy ▸ hyB
    rw [← hsum y hyB, finsum_mem_eq_finite_toFinset_sum _ (hfB.subset hsub)]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext x
    simp only [Finset.mem_filter, Finite.mem_toFinset, mem_preimage, mem_singleton_iff]
    exact ⟨fun ⟨_, hxy⟩ ↦ hxy, fun hxy ↦ ⟨hxy ▸ hyB, hxy⟩⟩
  have htotal : (∑ x ∈ hfB.toFinset, e x) = d * B.ncard := by
    have hmap : ∀ x ∈ hfB.toFinset, f x ∈ hB.toFinset := fun x hx ↦
      hB.mem_toFinset.2 (hfB.mem_toFinset.1 hx)
    rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.sum_congr rfl hfib_sum,
      Finset.sum_const, smul_eq_mul, mul_comm, Set.ncard_eq_toFinset_card B hB]
  have hone : (f ⁻¹' B).ncard = ∑ _x ∈ hfB.toFinset, 1 := by
    rw [Finset.sum_const, smul_eq_mul, mul_one, Set.ncard_eq_toFinset_card (f ⁻¹' B) hfB]
  rw [hone, ← Finset.sum_add_distrib, ← htotal]
  exact Finset.sum_congr rfl fun x hx ↦ Nat.sub_add_cancel (hpos x (hfB.mem_toFinset.1 hx))

/-- If local multiplicities `e : X → ℕ` satisfy `∑ᶠ x ∈ f ⁻¹' {y}, e x = d` for all `y ∈ B` and
`1 ≤ e x` on `f ⁻¹' B`, then `(f ⁻¹' B).ncard ≤ d * B.ncard`. -/
theorem ncard_preimage_le_mul_ncard_of_finsum_eq {X : Type u} {Y : Type v} {f : X → Y}
    {B : Set Y} (hB : B.Finite) (hfB : (f ⁻¹' B).Finite) {e : X → ℕ} {d : ℕ}
    (hsum : ∀ y ∈ B, ∑ᶠ x ∈ f ⁻¹' {y}, e x = d) (hpos : ∀ x ∈ f ⁻¹' B, 1 ≤ e x) :
    (f ⁻¹' B).ncard ≤ d * B.ncard := by
  have h := finsum_ramification_aux hB hfB hsum hpos
  omega

/-- If local multiplicities `e : X → ℕ` satisfy `∑ᶠ x ∈ f ⁻¹' {y}, e x = d` for all `y ∈ B` and
`1 ≤ e x` on `f ⁻¹' B`, then the ramification sum equals `d * B.ncard - (f ⁻¹' B).ncard` in `ℕ`. -/
theorem finsum_sub_one_eq_mul_ncard_sub_ncard {X : Type u} {Y : Type v} {f : X → Y} {B : Set Y}
    (hB : B.Finite) (hfB : (f ⁻¹' B).Finite) {e : X → ℕ} {d : ℕ}
    (hsum : ∀ y ∈ B, ∑ᶠ x ∈ f ⁻¹' {y}, e x = d) (hpos : ∀ x ∈ f ⁻¹' B, 1 ≤ e x) :
    (∑ᶠ x ∈ f ⁻¹' B, (e x - 1)) = d * B.ncard - (f ⁻¹' B).ncard := by
  classical
  have h := finsum_ramification_aux hB hfB hsum hpos
  rw [finsum_mem_eq_finite_toFinset_sum _ hfB]
  omega

/-- Topological Riemann--Hurwitz formula with local multiplicities: under the finite-locus covering
hypotheses and local multiplicity summation `∑ᶠ x ∈ f ⁻¹' {y}, e x = d` (`1 ≤ e x` on `f ⁻¹' B`),
`eulerChar X = d * eulerChar Y - ((∑ᶠ x ∈ f ⁻¹' B, (e x - 1) : ℕ) : ℤ)`. -/
theorem eulerChar_riemannHurwitz_of_isCoveringMap_compl {X Y : Type u} {EX : Type w₁}
    {EY : Type w₂} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
    [NormedAddCommGroup EY] [NormedSpace ℝ EY] [FiniteDimensional ℝ EY]
    [ChartedSpace EX X] [ChartedSpace EY Y] [FiniteCWType X] [FiniteCWType Y]
    (hEX : finrank ℝ EX = 2) (hEY : finrank ℝ EY = 2)
    {f : X → Y} {B : Set Y} (hB : B.Finite) (hfB : (f ⁻¹' B).Finite) [FiniteCWType ↥Bᶜ]
    (hcov : IsCoveringMap (fun x : ↥(f ⁻¹' B)ᶜ ↦ (⟨f x.val, x.property⟩ : ↥Bᶜ)))
    (hfin : ∀ y : ↥Bᶜ, Finite ↥((fun x : ↥(f ⁻¹' B)ᶜ ↦ (⟨f x.val, x.property⟩ : ↥Bᶜ)) ⁻¹' {y}))
    {d : ℕ}
    (hd : ∀ y : ↥Bᶜ, Nat.card ↥((fun x : ↥(f ⁻¹' B)ᶜ ↦ (⟨f x.val, x.property⟩ : ↥Bᶜ)) ⁻¹' {y}) = d)
    {e : X → ℕ} (hsum : ∀ y ∈ B, ∑ᶠ x ∈ f ⁻¹' {y}, e x = d)
    (hpos : ∀ x ∈ f ⁻¹' B, 1 ≤ e x) :
    eulerChar X = (d : ℤ) * eulerChar Y - ((∑ᶠ x ∈ f ⁻¹' B, (e x - 1) : ℕ) : ℤ) := by
  have hχ := eulerChar_eq_of_isCoveringMap_compl hEX hEY hB hfB hcov hfin hd
  have hle := ncard_preimage_le_mul_ncard_of_finsum_eq hB hfB hsum hpos
  have hram := finsum_sub_one_eq_mul_ncard_sub_ncard hB hfB hsum hpos
  rw [hram, Nat.cast_sub hle, Nat.cast_mul]
  exact hχ

/-! ### Non-vacuity witness for topological Riemann--Hurwitz -/

private def sqOnePoint : OnePoint ℂ → OnePoint ℂ := OnePoint.map fun z : ℂ ↦ z ^ 2

private def zeroInftySet : Set (OnePoint ℂ) := {((0 : ℂ) : OnePoint ℂ), ∞}

private lemma coe_mem_compl_zeroInftySet {z : ℂ} (hz : z ∈ ({(0 : ℂ)}ᶜ : Set ℂ)) :
    ((z : ℂ) : OnePoint ℂ) ∈ zeroInftySetᶜ := by
  rintro (h | h)
  · exact hz (OnePoint.coe_injective h)
  · exact OnePoint.coe_ne_infty z h

private def complZeroInftyHomeomorph : ↥(zeroInftySetᶜ) ≃ₜ ↥({(0 : ℂ)}ᶜ : Set ℂ) where
  toFun x := ⟨affineChart x.val, by
    rcases x with ⟨x, hx⟩
    induction x using OnePoint.rec with
    | infty => exact absurd (Or.inr rfl) hx
    | coe z =>
      simp only [affineChart_coe, mem_compl_iff, mem_singleton_iff]
      intro hz
      exact hx (Or.inl (congrArg _ hz))⟩
  invFun z := ⟨(z.val : OnePoint ℂ), coe_mem_compl_zeroInftySet z.property⟩
  left_inv x := by
    rcases x with ⟨x, hx⟩
    induction x using OnePoint.rec with
    | infty => exact absurd (Or.inr rfl) hx
    | coe z =>
      apply Subtype.ext
      simp
  right_inv z := by
    apply Subtype.ext
    simp
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine affineChart.continuousOn.comp_continuous continuous_subtypeVal fun x ↦ ?_
    rw [affineChart_source, mem_compl_iff, mem_singleton_iff]
    exact fun h ↦ x.property (Or.inr h)
  continuous_invFun :=
    (OnePoint.continuous_coe.comp continuous_subtypeVal).subtype_mk fun z ↦
      coe_mem_compl_zeroInftySet z.property

private lemma preimage_sqOnePoint_zeroInfty : sqOnePoint ⁻¹' zeroInftySet = zeroInftySet := by
  ext x
  induction x using OnePoint.rec with
  | infty => simp [sqOnePoint, zeroInftySet]
  | coe z => simp [sqOnePoint, zeroInftySet, OnePoint.map_some]

private lemma isCoveringMap_sqOnePoint_restrict :
    IsCoveringMap
      (fun x : ↥(sqOnePoint ⁻¹' zeroInftySet)ᶜ ↦ (⟨sqOnePoint x.val,
        x.property⟩ : ↥zeroInftySetᶜ)) := by
  have hcov : IsCoveringMap (({(0 : ℂ)}ᶜ : Set ℂ).restrictPreimage fun z : ℂ ↦ z ^ 2) :=
    (isCoveringMapOn_npow (𝕜 := ℂ) 2 (by norm_num)).isCoveringMap_restrictPreimage
  have hpre : ((fun z : ℂ ↦ z ^ 2) ⁻¹' ({(0 : ℂ)}ᶜ : Set ℂ)) = ({(0 : ℂ)}ᶜ : Set ℂ) := by
    ext z; simp
  let eDom : ↥(sqOnePoint ⁻¹' zeroInftySet)ᶜ ≃ₜ ↥((fun z : ℂ ↦ z ^ 2) ⁻¹' ({(0 : ℂ)}ᶜ : Set ℂ)) :=
    (Homeomorph.setCongr (congrArg Compl.compl preimage_sqOnePoint_zeroInfty)).trans <|
      complZeroInftyHomeomorph.trans (Homeomorph.setCongr hpre.symm)
  have hcomp : complZeroInftyHomeomorph.symm ∘
      (({(0 : ℂ)}ᶜ : Set ℂ).restrictPreimage fun z : ℂ ↦ z ^ 2) ∘ eDom =
      (fun x : ↥(sqOnePoint ⁻¹' zeroInftySet)ᶜ ↦ (⟨sqOnePoint x.val,
        x.property⟩ : ↥zeroInftySetᶜ)) := by
    funext x
    rcases x with ⟨x, hx⟩
    induction x using OnePoint.rec with
    | infty =>
      exfalso
      apply hx
      simp [sqOnePoint, zeroInftySet]
    | coe z =>
      apply Subtype.ext
      change (((affineChart (z : OnePoint ℂ)) ^ 2 : ℂ) : OnePoint ℂ) = sqOnePoint (z : OnePoint ℂ)
      simp [sqOnePoint, OnePoint.map_some]
  rw [← hcomp]
  exact (hcov.comp_homeomorph eDom).homeomorph_comp complZeroInftyHomeomorph.symm

private lemma sqOnePoint_restrict_fiber (y : ↥zeroInftySetᶜ) :
    Finite
        ↥((fun x : ↥(sqOnePoint ⁻¹' zeroInftySet)ᶜ ↦
          (⟨sqOnePoint x.val, x.property⟩ : ↥zeroInftySetᶜ)) ⁻¹' {y}) ∧
      Nat.card
        ↥((fun x : ↥(sqOnePoint ⁻¹' zeroInftySet)ᶜ ↦
          (⟨sqOnePoint x.val, x.property⟩ : ↥zeroInftySetᶜ)) ⁻¹' {y}) = 2 := by
  let w : ℂ := complZeroInftyHomeomorph y
  have hw0 : w ≠ 0 := (complZeroInftyHomeomorph y).property
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq w (n := 2) two_pos
  have hr0 : r ≠ 0 := by
    intro h
    apply hw0
    rw [← hr, h]
    norm_num
  have hne : -r ≠ r := by
    intro h
    apply hr0
    have h2 : (2 : ℂ) * r = 0 := by linear_combination -h
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  have hy_eq : y.val = (w : OnePoint ℂ) :=
    (congrArg Subtype.val (complZeroInftyHomeomorph.symm_apply_apply y)).symm
  have hr_mem : ((r : ℂ) : OnePoint ℂ) ∈ (sqOnePoint ⁻¹' zeroInftySet)ᶜ := by
    rw [preimage_sqOnePoint_zeroInfty]
    exact coe_mem_compl_zeroInftySet hr0
  have hnr_mem : (((-r : ℂ) : OnePoint ℂ)) ∈ (sqOnePoint ⁻¹' zeroInftySet)ᶜ := by
    rw [preimage_sqOnePoint_zeroInfty]
    exact coe_mem_compl_zeroInftySet (neg_ne_zero.2 hr0)
  let f_res :=
    fun x : ↥(sqOnePoint ⁻¹' zeroInftySet)ᶜ ↦ (⟨sqOnePoint x.val, x.property⟩ : ↥zeroInftySetᶜ)
  have hset : f_res ⁻¹' {y} =
      {⟨((r : ℂ) : OnePoint ℂ), hr_mem⟩, ⟨(((-r : ℂ) : OnePoint ℂ)), hnr_mem⟩} := by
    ext ⟨x, hx⟩
    simp only [mem_preimage, mem_singleton_iff, mem_insert_iff, Subtype.mk.injEq]
    induction x using OnePoint.rec with
    | infty =>
      exfalso
      apply hx
      simp [sqOnePoint, zeroInftySet]
    | coe z =>
      have hsq : f_res ⟨(z : OnePoint ℂ), hx⟩ = y ↔ z ^ 2 = w := by
        rw [Subtype.ext_iff]
        simp only [f_res, sqOnePoint, OnePoint.map_some, hy_eq, OnePoint.coe_eq_coe]
      rw [hsq, ← hr, sq_eq_sq_iff_eq_or_eq_neg, OnePoint.coe_eq_coe, OnePoint.coe_eq_coe]
  have hpair_ne :
      (⟨((r : ℂ) : OnePoint ℂ), hr_mem⟩ : ↥(sqOnePoint ⁻¹' zeroInftySet)ᶜ) ≠
      ⟨(((-r : ℂ) : OnePoint ℂ)), hnr_mem⟩ := by
    intro h
    exact hne.symm (OnePoint.coe_injective (congrArg Subtype.val h))
  have hfin_set : (f_res ⁻¹' {y}).Finite := by
    rw [hset]
    exact (finite_singleton _).insert _
  refine ⟨hfin_set.to_subtype, ?_⟩
  rw [Nat.card_coe_set_eq, hset, Set.ncard_pair hpair_ne]

/-- Non-vacuity witness for the topological Riemann--Hurwitz theorem: the quadratic map `z ↦ z ^ 2`
on the `[Nontrivial]` Riemann sphere `OnePoint ℂ` with branch locus `{0, ∞}` satisfies all
hypotheses with covering degree `d = 2` and positive total ramification `∑ (e(x) - 1) = 2`. -/
theorem exists_nontrivial_riemannHurwitz_branched_witness :
    ∃ (X Y EX EY : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : Nontrivial X)
      (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : Nontrivial Y)
      (_ : NormedAddCommGroup EX) (_ : NormedSpace ℝ EX) (_ : FiniteDimensional ℝ EX)
      (_ : NormedAddCommGroup EY) (_ : NormedSpace ℝ EY) (_ : FiniteDimensional ℝ EY)
      (_ : ChartedSpace EX X) (_ : ChartedSpace EY Y)
      (_ : FiniteCWType X) (_ : FiniteCWType Y)
      (f : X → Y) (B : Set Y) (_ : FiniteCWType ↥Bᶜ) (e : X → ℕ) (d : ℕ),
      Continuous f ∧
      finrank ℝ EX = 2 ∧
      finrank ℝ EY = 2 ∧
      B.Finite ∧
      (f ⁻¹' B).Finite ∧
      IsCoveringMap (fun x : ↥(f ⁻¹' B)ᶜ ↦ (⟨f x.val, x.property⟩ : ↥Bᶜ)) ∧
      (∀ y : ↥Bᶜ, Finite ↥((fun x : ↥(f ⁻¹' B)ᶜ ↦ (⟨f x.val, x.property⟩ : ↥Bᶜ)) ⁻¹' {y})) ∧
      (∀ y : ↥Bᶜ, Nat.card ↥((fun x : ↥(f ⁻¹' B)ᶜ ↦ (⟨f x.val, x.property⟩ : ↥Bᶜ)) ⁻¹' {y}) = d) ∧
      (∀ y ∈ B, ∑ᶠ x ∈ f ⁻¹' {y}, e x = d) ∧
      (∀ x ∈ f ⁻¹' B, 1 ≤ e x) ∧
      d = 2 ∧
      (∑ᶠ x ∈ f ⁻¹' B, (e x - 1)) = 2 := by
  have _ : FiniteCWType ↥({(0 : ℂ)}ᶜ : Set ℂ) :=
    (complSingletonHomotopyEquivSphere (0 : ℂ)).finiteCWType
  have hcwB : FiniteCWType ↥zeroInftySetᶜ := complZeroInftyHomeomorph.finiteCWType
  have hnt : Nontrivial (OnePoint ℂ) := ⟨⟨((0 : ℂ) : OnePoint ℂ), ∞, OnePoint.coe_ne_infty 0⟩⟩
  have hBfin : zeroInftySet.Finite := (finite_singleton _).insert _
  have hfBfin : (sqOnePoint ⁻¹' zeroInftySet).Finite := by
    rw [preimage_sqOnePoint_zeroInfty]
    exact hBfin
  refine ⟨OnePoint ℂ, OnePoint ℂ, ℂ, ℂ,
    inferInstance, inferInstance, hnt,
    inferInstance, inferInstance, hnt,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance,
    inferInstance, inferInstance,
    sqOnePoint, zeroInftySet, hcwB, fun _ ↦ 2, 2,
    (RiemannSurface.mdifferentiable_onePointMap_pow (n := 2) (by decide)).continuous,
    Complex.finrank_real_complex, Complex.finrank_real_complex,
    hBfin, hfBfin,
    isCoveringMap_sqOnePoint_restrict,
    fun y ↦ (sqOnePoint_restrict_fiber y).1,
    fun y ↦ (sqOnePoint_restrict_fiber y).2,
    ?_, fun _ _ ↦ le_of_lt one_lt_two, rfl, ?_⟩
  · intro y hy
    rcases hy with rfl | rfl
    · have h0 : sqOnePoint ⁻¹' {((0 : ℂ) : OnePoint ℂ)} = {((0 : ℂ) : OnePoint ℂ)} := by
        ext x
        induction x using OnePoint.rec <;> simp [sqOnePoint, OnePoint.map_some]
      rw [h0, finsum_mem_singleton]
    · have hinf : sqOnePoint ⁻¹' {(∞ : OnePoint ℂ)} = {(∞ : OnePoint ℂ)} := by
        ext x
        induction x using OnePoint.rec with
        | infty => simp [sqOnePoint]
        | coe z => simp [sqOnePoint]
      rw [hinf, finsum_mem_singleton]
  · rw [preimage_sqOnePoint_zeroInfty, zeroInftySet]
    have hne0 : ((0 : ℂ) : OnePoint ℂ) ≠ ∞ := OnePoint.coe_ne_infty 0
    rw [finsum_mem_insert _ hne0 (finite_singleton ∞), finsum_mem_singleton]
    rfl

end RiemannHurwitz

end TauCeti
