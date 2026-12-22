module

public import PaperLib.Optimization.SumOfSquares.FlatTruncation

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Product Quadratic Modules, Bounded-Degree Certificates, and Separable Putinar Approximation

This module develops four connected components of real polynomial optimization and semidefinite
hierarchies:

1. **Product quadratic modules and Archimedean lifting**: `productQMGenerators G`, the lifted
   generator set `⋃ i, MvPolynomial.rename (Sigma.mk i) '' G i` in `MvPolynomial (Σ i, τ i) R`,
   product characterization of `MvPolynomial.basicClosedSet (productQMGenerators G)`, Tychonoff
   compactness transfer, and **Archimedean product lifting**
   (`isArchimedeanQuadraticModule_productQMGenerators`), together with finite-product Putinar
   membership and compactness corollaries.
2. **Bounded-degree quadratic modules and localizing-matrix weak duality**:
   `IsBoundedQuadraticModule` encoding degree-`2k` Putinar certificates `σ₀ + ∑ j, σg j * g j`
   using the ceiling half-degree `polyHalfDegree (g j) = ((g j).totalDegree + 1) / 2` (preventing
   odd-degree overflow), full cone and convexity API, exhaustion equivalence with
   `AddSubmonoid.quadraticModuleClosure (Set.range g)`, Gram-matrix LMI equivalence, and
   localizing-matrix weak duality (`IsBoundedQuadraticModule.rieszLinearMap_nonneg`).
3. **Separable SOS and Putinar upper-cover approximation**: uniform Stone–Weierstrass upper-cover
   approximation of continuous nonnegative functions on compact subsets by polynomial squares
   `q ^ 2` (`exists_sq_lt_add_of_nonneg_of_isCompact`) and separable bounded-degree Putinar
   upper-cover certificates (`exists_boundedQuadraticModule_separable_approx`).
4. **Nontrivial `Fin 2` witnesses**: positive and negative non-vacuity witnesses for product
   quadratic modules and `IsBoundedQuadraticModule`, and an explicit `deg = 3`, `k = 2` sharpness
   witness showing floor half-degree `3 / 2 = 1` overflows degree `2 * 2 = 4` while
   `polyHalfDegree` preserves `(σg * g).totalDegree ≤ 2 * k`.

## Main declarations

- `Optimization.SumOfSquares.productQMGenerators`,
  `Optimization.SumOfSquares.mem_basicClosedSet_productQMGenerators_iff`,
  `Optimization.SumOfSquares.isArchimedeanQuadraticModule_productQMGenerators`,
  `Optimization.SumOfSquares.isCompact_basicClosedSet_productQMGenerators`,
  `Optimization.SumOfSquares.mem_quadraticModuleClosure_productQMGenerators_of_forall_eval_pos`.
- `Optimization.SumOfSquares.IsBoundedQuadraticModule`,
  `Optimization.SumOfSquares.IsBoundedQuadraticModule.totalDegree_le_two_mul`,
  `Optimization.SumOfSquares.IsBoundedQuadraticModule.mono`,
  `Optimization.SumOfSquares.convex_setOf_isBoundedQuadraticModule`,
  `Optimization.SumOfSquares.mem_quadraticModuleClosure_range_iff_exists_isBoundedQuadraticModule`,
  `Optimization.SumOfSquares.IsBoundedQuadraticModule.rieszLinearMap_nonneg`,
  `Optimization.SumOfSquares.isBoundedQuadraticModule_iff_exists_posSemidef`.
- `Optimization.SumOfSquares.exists_sq_lt_add_of_nonneg_of_isCompact`,
  `Optimization.SumOfSquares.exists_boundedQuadraticModule_separable_approx`.
- `Optimization.SumOfSquares.isArchimedeanQuadraticModule_productQMGenerators_fin2`,
  `Optimization.SumOfSquares.isBoundedQuadraticModule_box_fin2`,
  `Optimization.SumOfSquares.not_isBoundedQuadraticModule_neg_one_fin2`,
  `Optimization.SumOfSquares.oddDegree_floor_vs_polyHalfDegree_sharpness_fin2`.

## References

* Rui Soares Barbosa, Tom Douce, Pierre-Emmanuel Emeriau, Elham Kashefi, Shane Mansfield,
  *Continuous-variable nonlocality and contextuality*, arXiv:1905.08267 (2019) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open MvPolynomial Set
open scoped Matrix

namespace Optimization.SumOfSquares

/-! ### Product quadratic modules and Archimedean product lifting -/

section ProductQuadraticModule

/-- Monotonicity of `AddSubmonoid.quadraticModuleClosure` with respect to generator inclusion. -/
theorem quadraticModuleClosure_mono {R : Type*} [CommSemiring R] {G₁ G₂ : Set R} (h : G₁ ⊆ G₂) :
    AddSubmonoid.quadraticModuleClosure G₁ ≤ AddSubmonoid.quadraticModuleClosure G₂ :=
  (AddSubmonoid.quadraticModuleClosure_le_iff
    (AddSubmonoid.isQuadraticModule_quadraticModuleClosure G₂)).mpr
    (h.trans (AddSubmonoid.subset_quadraticModuleClosure G₂))

/-- Pushing forward a quadratic module closure along a ring homomorphism lands inside the
quadratic module closure of the image generators. -/
theorem map_mem_quadraticModuleClosure_image {A B : Type*} [CommSemiring A] [CommSemiring B]
    (φ : A →+* B) {G : Set A} {p : A} (hp : p ∈ AddSubmonoid.quadraticModuleClosure G) :
    φ p ∈ AddSubmonoid.quadraticModuleClosure (φ '' G) := by
  let M' : AddSubmonoid A :=
    (AddSubmonoid.quadraticModuleClosure (φ '' G)).comap φ.toAddMonoidHom
  have hM' : M'.IsQuadraticModule := by
    have hImg := AddSubmonoid.isQuadraticModule_quadraticModuleClosure (φ '' G)
    refine AddSubmonoid.isQuadraticModule_iff.mpr ⟨?_, fun a x hx ↦ ?_⟩
    · change φ 1 ∈ AddSubmonoid.quadraticModuleClosure (φ '' G)
      rw [map_one]
      exact hImg.one_mem
    · change φ (a ^ 2 * x) ∈ AddSubmonoid.quadraticModuleClosure (φ '' G)
      rw [map_mul, map_pow]
      exact hImg.sq_mul_mem (φ a) hx
  exact (AddSubmonoid.quadraticModuleClosure_le_iff hM').mpr
    (fun g hg ↦ AddSubmonoid.subset_quadraticModuleClosure (φ '' G) ⟨g, hg, rfl⟩) hp

/-- Pushing forward a quadratic module on `MvPolynomial σ₁ R` along variable renaming
`MvPolynomial.rename f` lands inside the quadratic module generated by the renamed image. -/
theorem rename_mem_quadraticModuleClosure_image {σ₁ σ₂ R : Type*} [CommSemiring R] (f : σ₁ → σ₂)
    {G : Set (MvPolynomial σ₁ R)} {p : MvPolynomial σ₁ R}
    (hp : p ∈ AddSubmonoid.quadraticModuleClosure G) :
    MvPolynomial.rename f p ∈
      AddSubmonoid.quadraticModuleClosure (MvPolynomial.rename f '' G) :=
  map_mem_quadraticModuleClosure_image (MvPolynomial.rename f).toRingHom hp

/-- Variable renaming preserves `IsBoundedDegreeSOS d`. -/
theorem IsBoundedDegreeSOS.rename {σ₁ σ₂ : Type*} {d : ℕ} {p : MvPolynomial σ₁ ℝ}
    (hp : IsBoundedDegreeSOS d p) (f : σ₁ → σ₂) :
    IsBoundedDegreeSOS d (MvPolynomial.rename f p) := by
  obtain ⟨k, h, hdeg, rfl⟩ := isBoundedDegreeSOS_iff.mp hp
  refine isBoundedDegreeSOS_iff.mpr ⟨k, fun j ↦ MvPolynomial.rename f (h j), fun j ↦
    (MvPolynomial.totalDegree_rename_le f (h j)).trans (hdeg j), ?_⟩
  simp only [map_sum, map_pow]

/-- The product generator set in `MvPolynomial (Σ i, τ i) R` obtained by lifting each factor
generator set `G i ⊆ MvPolynomial (τ i) R` along `MvPolynomial.rename (Sigma.mk i)`. -/
noncomputable def productQMGenerators {ι : Type*} {τ : ι → Type*} {R : Type*} [CommSemiring R]
    (G : ∀ i : ι, Set (MvPolynomial (τ i) R)) : Set (MvPolynomial (Σ i, τ i) R) :=
  ⋃ i : ι, MvPolynomial.rename (Sigma.mk i) '' G i

/-- Definitional formula for `Optimization.SumOfSquares.productQMGenerators`. -/
theorem productQMGenerators_def {ι : Type*} {τ : ι → Type*} {R : Type*} [CommSemiring R]
    (G : ∀ i : ι, Set (MvPolynomial (τ i) R)) :
    productQMGenerators G = ⋃ i : ι, MvPolynomial.rename (Sigma.mk i) '' G i := rfl

/-- Membership characterization of `Optimization.SumOfSquares.productQMGenerators`. -/
@[simp, grind =] theorem mem_productQMGenerators_iff {ι : Type*} {τ : ι → Type*} {R : Type*}
    [CommSemiring R] {G : ∀ i : ι, Set (MvPolynomial (τ i) R)}
    {p : MvPolynomial (Σ i, τ i) R} :
    p ∈ productQMGenerators G ↔ ∃ i : ι, ∃ g ∈ G i, MvPolynomial.rename (Sigma.mk i) g = p := by
  simp only [productQMGenerators_def, Set.mem_iUnion, Set.mem_image]

/-- Every lifted factor generator `MvPolynomial.rename (Sigma.mk i) g` with `g ∈ G i` belongs to
`productQMGenerators G`. -/
theorem rename_sigma_mk_mem_productQMGenerators {ι : Type*} {τ : ι → Type*} {R : Type*}
    [CommSemiring R] {G : ∀ i : ι, Set (MvPolynomial (τ i) R)} {i : ι}
    {g : MvPolynomial (τ i) R} (hg : g ∈ G i) :
    MvPolynomial.rename (Sigma.mk i) g ∈ productQMGenerators G :=
  mem_productQMGenerators_iff.mpr ⟨i, g, hg, rfl⟩

/-- The range of a sigma-indexed family of lifted polynomials equals `productQMGenerators` of the
factor ranges. -/
theorem range_rename_sigma_eq_productQMGenerators {ι : Type*} {τ : ι → Type*} {κ : ι → Type*}
    {R : Type*} [CommSemiring R] (g : ∀ i : ι, κ i → MvPolynomial (τ i) R) :
    Set.range (fun p : Σ i, κ i ↦ MvPolynomial.rename (Sigma.mk p.1) (g p.1 p.2)) =
      productQMGenerators (fun i ↦ Set.range (g i)) := by
  ext f
  simp only [Set.mem_range, Sigma.exists, mem_productQMGenerators_iff, exists_exists_eq_and]

/-- Coordinatewise characterization of the basic closed semialgebraic locus cut out by
`productQMGenerators G`. -/
theorem mem_basicClosedSet_productQMGenerators_iff {ι : Type*} {τ : ι → Type*} {R : Type*}
    [CommSemiring R] [Preorder R] {G : ∀ i : ι, Set (MvPolynomial (τ i) R)}
    {x : (Σ i, τ i) → R} :
    x ∈ MvPolynomial.basicClosedSet (productQMGenerators G) ↔
      ∀ i : ι, (fun t ↦ x ⟨i, t⟩) ∈ MvPolynomial.basicClosedSet (G i) := by
  simp only [MvPolynomial.mem_basicClosedSet_iff, mem_productQMGenerators_iff]
  refine ⟨fun h i g hg ↦ ?_, fun h f ⟨i, g, hg, hfg⟩ ↦ ?_⟩
  · have hev := h (MvPolynomial.rename (Sigma.mk i) g) ⟨i, g, hg, rfl⟩
    rwa [MvPolynomial.eval_rename] at hev
  · rw [← hfg, MvPolynomial.eval_rename]
    exact h i g hg

/-- Identification of `MvPolynomial.basicClosedSet (productQMGenerators G)` as the preimage of
the product of factor loci `Set.pi Set.univ (fun i ↦ MvPolynomial.basicClosedSet (G i))` under
`Equiv.piCurry`. -/
theorem basicClosedSet_productQMGenerators_eq_preimage {ι : Type*} {τ : ι → Type*} {R : Type*}
    [CommSemiring R] [Preorder R] (G : ∀ i : ι, Set (MvPolynomial (τ i) R)) :
    MvPolynomial.basicClosedSet (productQMGenerators G) =
      (Equiv.piCurry fun (_ : ι) (_ : τ _) ↦ R) ⁻¹'
        Set.pi Set.univ fun i : ι ↦ MvPolynomial.basicClosedSet (G i) := by
  ext x
  rw [Set.mem_preimage, Set.mem_univ_pi, mem_basicClosedSet_productQMGenerators_iff]
  rfl

/-- Tychonoff compactness transfer for `MvPolynomial.basicClosedSet (productQMGenerators G)`:
if every factor locus `MvPolynomial.basicClosedSet (G i)` is compact, then so is the product
locus. -/
theorem isCompact_basicClosedSet_productQMGenerators_of_isCompact {ι : Type*} {τ : ι → Type*}
    {R : Type*} [CommSemiring R] [Preorder R] [TopologicalSpace R]
    {G : ∀ i : ι, Set (MvPolynomial (τ i) R)}
    (hG : ∀ i : ι, IsCompact (MvPolynomial.basicClosedSet (G i))) :
    IsCompact (MvPolynomial.basicClosedSet (productQMGenerators G)) := by
  let e : ((Σ i, τ i) → R) ≃ₜ (∀ i : ι, τ i → R) :=
    { toEquiv := Equiv.piCurry fun (_ : ι) (_ : τ _) ↦ R
      continuous_toFun :=
        continuous_pi fun i ↦ continuous_pi fun t ↦ continuous_apply (⟨i, t⟩ : Σ j, τ j)
      continuous_invFun :=
        continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1) }
  rw [basicClosedSet_productQMGenerators_eq_preimage]
  exact e.isCompact_preimage.mpr (isCompact_univ_pi hG)

/-- **Archimedean Product Lifting**: if `AddSubmonoid.quadraticModuleClosure (G i)` is
Archimedean for every index `i : ι`, then
`AddSubmonoid.quadraticModuleClosure (productQMGenerators G)` is Archimedean on
`MvPolynomial (Σ i, τ i) ℝ`. -/
theorem isArchimedeanQuadraticModule_productQMGenerators {ι : Type*} {τ : ι → Type*}
    {G : ∀ i : ι, Set (MvPolynomial (τ i) ℝ)}
    (hG : ∀ i : ι, (AddSubmonoid.quadraticModuleClosure (G i)).IsArchimedeanQuadraticModule) :
    (AddSubmonoid.quadraticModuleClosure (productQMGenerators G)).IsArchimedeanQuadraticModule := by
  refine AddSubmonoid.isArchimedeanQuadraticModule_iff_forall_X_sq.mpr
    ⟨AddSubmonoid.isQuadraticModule_quadraticModuleClosure _, fun ⟨i, t⟩ ↦ ?_⟩
  obtain ⟨N, hN⟩ := (AddSubmonoid.isArchimedeanQuadraticModule_iff_forall_X_sq.mp (hG i)).2 t
  have hpush := rename_mem_quadraticModuleClosure_image (Sigma.mk i) hN
  have hmono : AddSubmonoid.quadraticModuleClosure
        (MvPolynomial.rename (Sigma.mk i) '' G i) ≤
      AddSubmonoid.quadraticModuleClosure (productQMGenerators G) :=
    quadraticModuleClosure_mono
      (Set.subset_iUnion (fun j ↦ MvPolynomial.rename (Sigma.mk j) '' G j) i)
  refine ⟨N, hmono ?_⟩
  simpa only [map_sub, map_natCast, map_pow, MvPolynomial.rename_X] using hpush

/-- Compactness of `MvPolynomial.basicClosedSet (productQMGenerators G)` whenever each factor
quadratic module `AddSubmonoid.quadraticModuleClosure (G i)` is Archimedean. -/
theorem isCompact_basicClosedSet_productQMGenerators {ι : Type*} {τ : ι → Type*}
    {G : ∀ i : ι, Set (MvPolynomial (τ i) ℝ)}
    (hG : ∀ i : ι, (AddSubmonoid.quadraticModuleClosure (G i)).IsArchimedeanQuadraticModule) :
    IsCompact (MvPolynomial.basicClosedSet (productQMGenerators G)) := by
  rw [← MvPolynomial.basicClosedSet_quadraticModuleClosure (productQMGenerators G)]
  exact (isArchimedeanQuadraticModule_productQMGenerators hG).isCompact_basicClosedSet

/-- `CompactSpace` instance witness for the subtype
`MvPolynomial.basicClosedSet (productQMGenerators G)` whenever every factor quadratic module is
Archimedean. -/
theorem compactSpace_basicClosedSet_productQMGenerators {ι : Type*} {τ : ι → Type*}
    {G : ∀ i : ι, Set (MvPolynomial (τ i) ℝ)}
    (hG : ∀ i : ι, (AddSubmonoid.quadraticModuleClosure (G i)).IsArchimedeanQuadraticModule) :
    CompactSpace (MvPolynomial.basicClosedSet (productQMGenerators G)) :=
  isCompact_iff_compactSpace.mp (isCompact_basicClosedSet_productQMGenerators hG)

/-- **Product Putinar Membership Corollary**: for a finite family `[Finite ι]` of finite variable
sets `[∀ i, Finite (τ i)]`, if each `AddSubmonoid.quadraticModuleClosure (G i)` is Archimedean,
then every polynomial strictly positive on `MvPolynomial.basicClosedSet (productQMGenerators G)`
belongs to `AddSubmonoid.quadraticModuleClosure (productQMGenerators G)`. -/
theorem mem_quadraticModuleClosure_productQMGenerators_of_forall_eval_pos {ι : Type*}
    [Finite ι] {τ : ι → Type*} [∀ i, Finite (τ i)]
    {G : ∀ i : ι, Set (MvPolynomial (τ i) ℝ)}
    (hG : ∀ i : ι, (AddSubmonoid.quadraticModuleClosure (G i)).IsArchimedeanQuadraticModule)
    {f : MvPolynomial (Σ i, τ i) ℝ}
    (hf : ∀ x ∈ MvPolynomial.basicClosedSet (productQMGenerators G), 0 < eval x f) :
    f ∈ AddSubmonoid.quadraticModuleClosure (productQMGenerators G) := by
  refine MvPolynomial.mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule
    (isArchimedeanQuadraticModule_productQMGenerators hG) fun x hx ↦ ?_
  rw [MvPolynomial.basicClosedSet_quadraticModuleClosure] at hx
  exact hf x hx

end ProductQuadraticModule

/-! ### Bounded-degree quadratic modules and localizing-matrix weak duality -/

section BoundedQuadraticModule

variable {σ : Type*}

/-- A polynomial `p : MvPolynomial σ ℝ` belongs to the order-`k` bounded-degree quadratic module
generated by `g : Fin m → MvPolynomial σ ℝ` if `p = σ₀ + ∑ j, σg j * g j` for some
`IsBoundedDegreeSOS k σ₀` and multipliers `σg j` satisfying
`IsBoundedDegreeSOS (k - polyHalfDegree (g j)) (σg j)` when `(g j).totalDegree ≤ 2 * k` and
`σg j = 0` otherwise. -/
def IsBoundedQuadraticModule {m : ℕ} (g : Fin m → MvPolynomial σ ℝ) (k : ℕ)
    (p : MvPolynomial σ ℝ) : Prop :=
  ∃ (σ₀ : MvPolynomial σ ℝ) (σg : Fin m → MvPolynomial σ ℝ),
    IsBoundedDegreeSOS k σ₀ ∧
    (∀ j : Fin m,
      if (g j).totalDegree ≤ 2 * k then
        IsBoundedDegreeSOS (k - polyHalfDegree (g j)) (σg j)
      else σg j = 0) ∧
    p = σ₀ + ∑ j : Fin m, σg j * g j

/-- Definitional formula for `Optimization.SumOfSquares.IsBoundedQuadraticModule`. -/
theorem isBoundedQuadraticModule_def {m : ℕ} (g : Fin m → MvPolynomial σ ℝ) (k : ℕ)
    (p : MvPolynomial σ ℝ) :
    IsBoundedQuadraticModule g k p =
      (∃ (σ₀ : MvPolynomial σ ℝ) (σg : Fin m → MvPolynomial σ ℝ),
        IsBoundedDegreeSOS k σ₀ ∧
        (∀ j : Fin m,
          if (g j).totalDegree ≤ 2 * k then
            IsBoundedDegreeSOS (k - polyHalfDegree (g j)) (σg j)
          else σg j = 0) ∧
        p = σ₀ + ∑ j : Fin m, σg j * g j) := rfl

/-- Characterization of `Optimization.SumOfSquares.IsBoundedQuadraticModule`. -/
@[simp, grind =] theorem isBoundedQuadraticModule_iff {m : ℕ}
    {g : Fin m → MvPolynomial σ ℝ} {k : ℕ} {p : MvPolynomial σ ℝ} :
    IsBoundedQuadraticModule g k p ↔
      ∃ (σ₀ : MvPolynomial σ ℝ) (σg : Fin m → MvPolynomial σ ℝ),
        IsBoundedDegreeSOS k σ₀ ∧
        (∀ j : Fin m,
          if (g j).totalDegree ≤ 2 * k then
            IsBoundedDegreeSOS (k - polyHalfDegree (g j)) (σg j)
          else σg j = 0) ∧
        p = σ₀ + ∑ j : Fin m, σg j * g j := Iff.rfl

private lemma totalDegree_finset_sum_le_qm {κ : Type*} (s : Finset κ)
    (f : κ → MvPolynomial σ ℝ) {n : ℕ} (hf : ∀ i ∈ s, (f i).totalDegree ≤ n) :
    (∑ i ∈ s, f i).totalDegree ≤ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans <|
      max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isBoundedDegreeSOS_sq_mul {d : ℕ} (a : MvPolynomial σ ℝ)
    {s : MvPolynomial σ ℝ} (hs : IsBoundedDegreeSOS d s) :
    IsBoundedDegreeSOS (d + a.totalDegree) (a ^ 2 * s) := by
  obtain ⟨k, h, hdeg, rfl⟩ := isBoundedDegreeSOS_iff.mp hs
  refine isBoundedDegreeSOS_iff.mpr ⟨k, fun j ↦ a * h j, fun j ↦ ?_, ?_⟩
  · exact (MvPolynomial.totalDegree_mul _ _).trans
      ((Nat.add_le_add_left (hdeg j) _).trans_eq (add_comm _ _))
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Zero belongs to `IsBoundedQuadraticModule g k` for every `g` and `k`. -/
theorem isBoundedQuadraticModule_zero {m : ℕ} (g : Fin m → MvPolynomial σ ℝ) (k : ℕ) :
    IsBoundedQuadraticModule g k (0 : MvPolynomial σ ℝ) :=
  ⟨0, fun _ ↦ 0, isBoundedDegreeSOS_zero k, fun j ↦ by
    split_ifs
    · exact isBoundedDegreeSOS_zero _
    · rfl, by simp⟩

/-- Every nonnegative constant polynomial `C r` belongs to `IsBoundedQuadraticModule g k`. -/
theorem isBoundedQuadraticModule_C {m : ℕ} (g : Fin m → MvPolynomial σ ℝ) (k : ℕ)
    {r : ℝ} (hr : 0 ≤ r) : IsBoundedQuadraticModule g k (C r : MvPolynomial σ ℝ) :=
  ⟨C r, fun _ ↦ 0, isBoundedDegreeSOS_C k hr, fun j ↦ by
    split_ifs
    · exact isBoundedDegreeSOS_zero _
    · rfl, by simp⟩

/-- The constant polynomial `1` belongs to `IsBoundedQuadraticModule g k` for every `g` and `k`. -/
theorem isBoundedQuadraticModule_one {m : ℕ} (g : Fin m → MvPolynomial σ ℝ) (k : ℕ) :
    IsBoundedQuadraticModule g k (1 : MvPolynomial σ ℝ) := by
  simpa only [map_one] using isBoundedQuadraticModule_C g k zero_le_one

/-- Every bounded-degree sum of squares of half-degree `k` belongs to
`IsBoundedQuadraticModule g k`. -/
theorem IsBoundedDegreeSOS.isBoundedQuadraticModule {m : ℕ} (g : Fin m → MvPolynomial σ ℝ)
    {k : ℕ} {p : MvPolynomial σ ℝ} (hp : IsBoundedDegreeSOS k p) :
    IsBoundedQuadraticModule g k p :=
  ⟨p, fun _ ↦ 0, hp, fun j ↦ by
    split_ifs
    · exact isBoundedDegreeSOS_zero _
    · rfl, by simp⟩

/-- Each generator `g j` with `(g j).totalDegree ≤ 2 * k` belongs to
`IsBoundedQuadraticModule g k`. -/
theorem isBoundedQuadraticModule_gen {m : ℕ} (g : Fin m → MvPolynomial σ ℝ) {k : ℕ}
    (j : Fin m) (hj : (g j).totalDegree ≤ 2 * k) :
    IsBoundedQuadraticModule g k (g j) := by
  classical
  refine ⟨0, fun i ↦ if i = j then 1 else 0, isBoundedDegreeSOS_zero k, fun i ↦ ?_, ?_⟩
  · by_cases hi : i = j
    · subst hi
      simp only [↓reduceIte, hj, isBoundedDegreeSOS_one]
    · by_cases hdeg : (g i).totalDegree ≤ 2 * k
      · simp only [hi, ↓reduceIte, hdeg, isBoundedDegreeSOS_zero]
      · simp only [hi, ↓reduceIte, hdeg]
  · simp [Finset.sum_ite_eq']

/-- `IsBoundedQuadraticModule g k` is closed under addition. -/
theorem IsBoundedQuadraticModule.add {m : ℕ} {g : Fin m → MvPolynomial σ ℝ} {k : ℕ}
    {p q : MvPolynomial σ ℝ} (hp : IsBoundedQuadraticModule g k p)
    (hq : IsBoundedQuadraticModule g k q) : IsBoundedQuadraticModule g k (p + q) := by
  obtain ⟨σ₀₁, σg₁, hσ₀₁, hσg₁, rfl⟩ := hp
  obtain ⟨σ₀₂, σg₂, hσ₀₂, hσg₂, rfl⟩ := hq
  refine ⟨σ₀₁ + σ₀₂, fun j ↦ σg₁ j + σg₂ j, hσ₀₁.add hσ₀₂, fun j ↦ ?_, ?_⟩
  · have h1 := hσg₁ j
    have h2 := hσg₂ j
    split_ifs at h1 h2 ⊢
    · exact h1.add h2
    · simp [h1, h2]
  · simp only [add_mul, Finset.sum_add_distrib]
    abel

/-- `IsBoundedQuadraticModule g k` is closed under nonnegative real scalar multiplication. -/
theorem IsBoundedQuadraticModule.smul {m : ℕ} {g : Fin m → MvPolynomial σ ℝ} {k : ℕ}
    {c : ℝ} (hc : 0 ≤ c) {p : MvPolynomial σ ℝ} (hp : IsBoundedQuadraticModule g k p) :
    IsBoundedQuadraticModule g k (c • p) := by
  obtain ⟨σ₀, σg, hσ₀, hσg, rfl⟩ := hp
  refine ⟨c • σ₀, fun j ↦ c • σg j, hσ₀.smul hc, fun j ↦ ?_, ?_⟩
  · have hj := hσg j
    split_ifs at hj ⊢
    · exact hj.smul hc
    · simp [hj]
  · simp only [smul_add, Finset.smul_sum, smul_mul_assoc]

/-- Finite sums of elements in `IsBoundedQuadraticModule g k` remain in
`IsBoundedQuadraticModule g k`. -/
theorem IsBoundedQuadraticModule.sum {ι : Type*} {m : ℕ} {g : Fin m → MvPolynomial σ ℝ}
    {k : ℕ} {s : Finset ι} {f : ι → MvPolynomial σ ℝ}
    (hf : ∀ i ∈ s, IsBoundedQuadraticModule g k (f i)) :
    IsBoundedQuadraticModule g k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isBoundedQuadraticModule_zero g k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Monotonicity of `IsBoundedQuadraticModule g` with respect to the relaxation order `k₁ ≤ k₂`. -/
theorem IsBoundedQuadraticModule.mono {m : ℕ} {g : Fin m → MvPolynomial σ ℝ} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) {p : MvPolynomial σ ℝ} (hp : IsBoundedQuadraticModule g k₁ p) :
    IsBoundedQuadraticModule g k₂ p := by
  obtain ⟨σ₀, σg, hσ₀, hσg, rfl⟩ := hp
  refine ⟨σ₀, σg, hσ₀.mono hk, fun j ↦ ?_, rfl⟩
  have hj := hσg j
  by_cases h1 : (g j).totalDegree ≤ 2 * k₁ <;> by_cases h2 : (g j).totalDegree ≤ 2 * k₂
  · simp only [h1, ↓reduceIte] at hj
    simp only [h2, ↓reduceIte]
    exact hj.mono (Nat.sub_le_sub_right hk _)
  · exact absurd (h1.trans (Nat.mul_le_mul_left 2 hk)) h2
  · simp only [h1, ↓reduceIte] at hj
    simp only [h2, ↓reduceIte, hj, isBoundedDegreeSOS_zero]
  · simp only [h1, ↓reduceIte] at hj
    simp only [h2, ↓reduceIte, hj]

/-- Every polynomial admitting an order-`k` certificate `IsBoundedQuadraticModule g k p` has total
degree at most `2 * k`, thanks to the ceiling half-degree `polyHalfDegree`. -/
theorem IsBoundedQuadraticModule.totalDegree_le_two_mul {m : ℕ} {g : Fin m → MvPolynomial σ ℝ}
    {k : ℕ} {p : MvPolynomial σ ℝ} (hp : IsBoundedQuadraticModule g k p) :
    p.totalDegree ≤ 2 * k := by
  obtain ⟨σ₀, σg, hσ₀, hσg, rfl⟩ := hp
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le hσ₀.totalDegree_le ?_)
  refine totalDegree_finset_sum_le_qm Finset.univ _ fun j _ ↦ ?_
  have hj := hσg j
  split_ifs at hj with hdeg
  · have hhalf : polyHalfDegree (g j) ≤ k := polyHalfDegree_le_iff.mpr hdeg
    have hg_le : (g j).totalDegree ≤ 2 * polyHalfDegree (g j) :=
      totalDegree_le_two_mul_polyHalfDegree (g j)
    have hσ_le : (σg j).totalDegree ≤ 2 * (k - polyHalfDegree (g j)) := hj.totalDegree_le
    exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  · simp [hj]

/-- Every polynomial satisfying `IsBoundedQuadraticModule g k p` evaluates nonnegatively on the
basic closed semialgebraic locus `MvPolynomial.basicClosedSet (Set.range g)`. -/
theorem IsBoundedQuadraticModule.eval_nonneg {m : ℕ} {g : Fin m → MvPolynomial σ ℝ} {k : ℕ}
    {p : MvPolynomial σ ℝ} (hp : IsBoundedQuadraticModule g k p) {x : σ → ℝ}
    (hx : x ∈ MvPolynomial.basicClosedSet (Set.range g)) : 0 ≤ eval x p := by
  obtain ⟨σ₀, σg, hσ₀, hσg, rfl⟩ := hp
  rw [map_add, map_sum]
  refine add_nonneg (hσ₀.eval_nonneg x) (Finset.sum_nonneg fun j _ ↦ ?_)
  rw [map_mul]
  have hj := hσg j
  split_ifs at hj
  · exact mul_nonneg (hj.eval_nonneg x)
      ((MvPolynomial.mem_basicClosedSet_iff.mp hx) (g j) ⟨j, rfl⟩)
  · simp [hj]

/-- Every certificate in `IsBoundedQuadraticModule g k` belongs to the generated quadratic module
`AddSubmonoid.quadraticModuleClosure (Set.range g)`. -/
theorem IsBoundedQuadraticModule.mem_quadraticModuleClosure {m : ℕ}
    {g : Fin m → MvPolynomial σ ℝ} {k : ℕ} {p : MvPolynomial σ ℝ}
    (hp : IsBoundedQuadraticModule g k p) :
    p ∈ AddSubmonoid.quadraticModuleClosure (Set.range g) := by
  obtain ⟨σ₀, σg, hσ₀, hσg, rfl⟩ := hp
  set M := AddSubmonoid.quadraticModuleClosure (Set.range g)
  have hM := AddSubmonoid.isQuadraticModule_quadraticModuleClosure (Set.range g)
  refine M.add_mem (hM.mem_of_isSumSq hσ₀.isSumSq) (sum_mem fun j _ ↦ ?_)
  have hj := hσg j
  split_ifs at hj
  · exact hM.isSumSq_mul_mem hj.isSumSq (AddSubmonoid.subset_quadraticModuleClosure _ ⟨j, rfl⟩)
  · simp [hj]

/-- The order-`k` bounded-degree quadratic module cone `{p | IsBoundedQuadraticModule g k p}` is
convex in `MvPolynomial σ ℝ`. -/
theorem convex_setOf_isBoundedQuadraticModule (σ : Type*) {m : ℕ}
    (g : Fin m → MvPolynomial σ ℝ) (k : ℕ) :
    Convex ℝ {p : MvPolynomial σ ℝ | IsBoundedQuadraticModule g k p} :=
  fun _ hp _ hq _ _ ha hb _ ↦ (hp.smul ha).add (hq.smul hb)

/-- **Exhaustion of the Generated Quadratic Module**: a polynomial `p` belongs to
`AddSubmonoid.quadraticModuleClosure (Set.range g)` if and only if `IsBoundedQuadraticModule g k p`
holds for some finite relaxation order `k : ℕ`. -/
theorem mem_quadraticModuleClosure_range_iff_exists_isBoundedQuadraticModule {m : ℕ}
    {g : Fin m → MvPolynomial σ ℝ} {p : MvPolynomial σ ℝ} :
    p ∈ AddSubmonoid.quadraticModuleClosure (Set.range g) ↔
      ∃ k : ℕ, IsBoundedQuadraticModule g k p := by
  refine ⟨fun hp ↦ ?_, fun ⟨_, hk⟩ ↦ hk.mem_quadraticModuleClosure⟩
  let M_bdd : AddSubmonoid (MvPolynomial σ ℝ) :=
    { carrier := {q : MvPolynomial σ ℝ | ∃ k : ℕ, IsBoundedQuadraticModule g k q}
      zero_mem' := ⟨0, isBoundedQuadraticModule_zero g 0⟩
      add_mem' := fun ⟨k₁, hq₁⟩ ⟨k₂, hq₂⟩ ↦
        ⟨max k₁ k₂, (hq₁.mono (le_max_left k₁ k₂)).add (hq₂.mono (le_max_right k₁ k₂))⟩ }
  have hM_qm : M_bdd.IsQuadraticModule := by
    refine AddSubmonoid.isQuadraticModule_iff.mpr ⟨⟨0, isBoundedQuadraticModule_one g 0⟩, ?_⟩
    rintro a q ⟨k, σ₀, σg, hσ₀, hσg, rfl⟩
    refine ⟨k + a.totalDegree, a ^ 2 * σ₀, fun j ↦ a ^ 2 * σg j,
      isBoundedDegreeSOS_sq_mul a hσ₀, fun j ↦ ?_, ?_⟩
    · have hj := hσg j
      by_cases h1 : (g j).totalDegree ≤ 2 * k <;>
        by_cases h2 : (g j).totalDegree ≤ 2 * (k + a.totalDegree)
      · have hhalf : polyHalfDegree (g j) ≤ k := polyHalfDegree_le_iff.mpr h1
        simp only [h1, ↓reduceIte] at hj
        simp only [h2, ↓reduceIte]
        have hsub : k - polyHalfDegree (g j) + a.totalDegree =
            k + a.totalDegree - polyHalfDegree (g j) := by omega
        exact hsub ▸ isBoundedDegreeSOS_sq_mul a hj
      · exact absurd (h1.trans (by omega)) h2
      · simp only [h1, ↓reduceIte] at hj
        simp only [h2, ↓reduceIte, hj, mul_zero, isBoundedDegreeSOS_zero]
      · simp only [h1, ↓reduceIte] at hj
        simp only [h2, ↓reduceIte, hj, mul_zero]
    · rw [mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  refine (AddSubmonoid.quadraticModuleClosure_le_iff hM_qm).mpr ?_ hp
  rintro _ ⟨j, rfl⟩
  exact ⟨polyHalfDegree (g j),
    isBoundedQuadraticModule_gen g j (totalDegree_le_two_mul_polyHalfDegree (g j))⟩

/-- **Localizing-Matrix Weak Duality**: over finitely many variables (`[Finite σ]`), if a linear
functional `L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ` has positive semidefinite order-`k` moment matrix and
positive semidefinite localizing matrices `localizingMatrix (k - polyHalfDegree (g j)) (g j) L` for
every constraint `g j` of degree at most `2 * k`, then `0 ≤ L p` for every
`IsBoundedQuadraticModule g k p`. -/
theorem IsBoundedQuadraticModule.rieszLinearMap_nonneg [Finite σ] {m : ℕ}
    {g : Fin m → MvPolynomial σ ℝ} {k : ℕ} {p : MvPolynomial σ ℝ}
    (hp : IsBoundedQuadraticModule g k p) {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hM : (momentMatrix k L).PosSemidef)
    (hloc : ∀ j : Fin m, (g j).totalDegree ≤ 2 * k →
      (localizingMatrix (k - polyHalfDegree (g j)) (g j) L).PosSemidef) :
    0 ≤ L p := by
  obtain ⟨σ₀, σg, hσ₀, hσg, rfl⟩ := hp
  rw [map_add, map_sum]
  refine add_nonneg (posSemidef_momentMatrix_iff.mp hM σ₀ hσ₀) (Finset.sum_nonneg fun j _ ↦ ?_)
  have hj := hσg j
  split_ifs at hj with hdeg
  · rw [mul_comm]
    exact posSemidef_localizingMatrix_iff.mp (hloc j hdeg) (σg j) hj
  · simp [hj]

/-- **Gram-Matrix LMI Characterization of `IsBoundedQuadraticModule`**: over `[Fintype σ]`,
`IsBoundedQuadraticModule g k p` holds if and only if `p` admits a sum-of-Gram-polynomials
representation with positive semidefinite Gram matrices of sizes `BoundedDegreeIndex σ k` and
`BoundedDegreeIndex σ (k - polyHalfDegree (g j))` (vanishing when `2 * k < (g j).totalDegree`). -/
theorem isBoundedQuadraticModule_iff_exists_posSemidef [Fintype σ] {m : ℕ}
    {g : Fin m → MvPolynomial σ ℝ} {k : ℕ} {p : MvPolynomial σ ℝ} :
    IsBoundedQuadraticModule g k p ↔
      ∃ (Q₀ : Matrix (BoundedDegreeIndex σ k) (BoundedDegreeIndex σ k) ℝ)
        (Q : ∀ j : Fin m,
          Matrix (BoundedDegreeIndex σ (k - polyHalfDegree (g j)))
            (BoundedDegreeIndex σ (k - polyHalfDegree (g j))) ℝ),
        Q₀.PosSemidef ∧ (∀ j : Fin m, (Q j).PosSemidef) ∧
        (∀ j : Fin m, ¬ (g j).totalDegree ≤ 2 * k → Q j = 0) ∧
        p = gramPoly Q₀ + ∑ j : Fin m, gramPoly (Q j) * g j := by
  refine ⟨fun hp ↦ ?_, fun ⟨Q₀, Q, hQ₀, hQ, hQ_van, hp⟩ ↦ ?_⟩
  · obtain ⟨σ₀, σg, hσ₀, hσg, rfl⟩ := hp
    obtain ⟨Q₀, hQ₀, rfl⟩ := isBoundedDegreeSOS_iff_exists_posSemidef.mp hσ₀
    have hQj : ∀ j : Fin m,
        ∃ Qj : Matrix (BoundedDegreeIndex σ (k - polyHalfDegree (g j)))
          (BoundedDegreeIndex σ (k - polyHalfDegree (g j))) ℝ,
          Qj.PosSemidef ∧ (¬ (g j).totalDegree ≤ 2 * k → Qj = 0) ∧ gramPoly Qj = σg j := by
      intro j
      have hj := hσg j
      by_cases hdeg : (g j).totalDegree ≤ 2 * k
      · simp only [hdeg, ↓reduceIte] at hj
        obtain ⟨Qj, hQj, hgram⟩ := isBoundedDegreeSOS_iff_exists_posSemidef.mp hj
        exact ⟨Qj, hQj, fun hnot ↦ absurd hdeg hnot, hgram⟩
      · simp only [hdeg, ↓reduceIte] at hj
        exact ⟨0, Matrix.PosSemidef.zero, fun _ ↦ rfl, by simp [hj]⟩
    choose Q hQ hQ_van hgram using hQj
    refine ⟨Q₀, Q, hQ₀, hQ, hQ_van, ?_⟩
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hgram j]
  · refine ⟨gramPoly Q₀, fun j ↦ gramPoly (Q j),
      isBoundedDegreeSOS_gramPoly_of_posSemidef hQ₀, fun j ↦ ?_, hp⟩
    split_ifs with hdeg
    · exact isBoundedDegreeSOS_gramPoly_of_posSemidef (hQ j)
    · change gramPoly (Q j) = 0
      rw [hQ_van j hdeg, gramPoly_zero]

end BoundedQuadraticModule

/-! ### Nonnegative square SOS approximation and separable Putinar certificates -/

section SeparablePutinar

/-- **Uniform Square SOS Upper Approximation on Compact Sets**: for any compact `K ⊆ σ → ℝ`, any
nonnegative continuous function `f : C(K, ℝ)`, and any `δ > 0`, there exists a polynomial
`q : MvPolynomial σ ℝ` such that `IsBoundedDegreeSOS q.totalDegree (q ^ 2)` and
`f x < eval x.1 (q ^ 2) < f x + δ` for all `x : K`. -/
theorem exists_sq_lt_add_of_nonneg_of_isCompact {σ : Type*} {K : Set (σ → ℝ)}
    (hK : IsCompact K) (f : C(K, ℝ)) (hf : ∀ x : K, 0 ≤ f x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : MvPolynomial σ ℝ,
      IsBoundedDegreeSOS q.totalDegree (q ^ 2) ∧
      ∀ x : K, f x < eval x.val (q ^ 2) ∧ eval x.val (q ^ 2) < f x + δ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let evalAlgHom : MvPolynomial σ ℝ →ₐ[ℝ] C(K, ℝ) :=
    { toFun := fun q ↦ ⟨fun x : K ↦ eval x.val q, (continuous_eval q).comp continuous_subtypeVal⟩
      map_one' := by ext; simp
      map_mul' := fun _ _ ↦ by ext; simp
      map_zero' := by ext; simp
      map_add' := fun _ _ ↦ by ext; simp
      commutes' := fun _ ↦ by ext; simp }
  have hsep : evalAlgHom.range.SeparatesPoints := fun x y hxy ↦ by
    obtain ⟨i, hi⟩ : ∃ i : σ, x.val i ≠ y.val i := by
      by_contra hall
      push Not at hall
      exact hxy (Subtype.ext (funext hall))
    exact ⟨fun z : K ↦ z.val i, ⟨evalAlgHom (X i), ⟨X i, rfl⟩, by ext z; simp [evalAlgHom]⟩, hi⟩
  have hdense :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints evalAlgHom.range hsep
  let s : C(K, ℝ) := ⟨fun x : K ↦ Real.sqrt (f x + δ / 2), (f.continuous.add continuous_const).sqrt⟩
  have hs_mem : s ∈ closure (evalAlgHom.range : Set C(K, ℝ)) :=
    show s ∈ evalAlgHom.range.topologicalClosure by rw [hdense]; trivial
  let C₀ : ℝ := 1 + 2 * ‖s‖
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; positivity
  let η : ℝ := min 1 ((δ / 4) / C₀)
  have hη_pos : 0 < η := lt_min one_pos (div_pos (by positivity) hC₀_pos)
  obtain ⟨_, ⟨q, rfl⟩, hq_dist⟩ := Metric.mem_closure_iff.mp hs_mem η hη_pos
  have hq_approx : ∀ x : K, |eval x.val q - s x| < η := fun x ↦ by
    have hlt : dist (evalAlgHom q x) (s x) < η :=
      (ContinuousMap.dist_apply_le_dist (f := evalAlgHom q) (g := s) x).trans_lt
        (dist_comm s (evalAlgHom q) ▸ hq_dist)
    simpa [evalAlgHom, Real.dist_eq] using hlt
  refine ⟨q, isBoundedDegreeSOS_sq le_rfl, fun x ↦ ?_⟩
  have hsq : s x ^ 2 = f x + δ / 2 := Real.sq_sqrt (by linarith [hf x])
  have hdiff : |eval x.val q - s x| < η := hq_approx x
  have hnorm : |s x| ≤ ‖s‖ := by
    simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm s x
  have hsum_le : |eval x.val q + s x| ≤ C₀ := by
    calc |eval x.val q + s x| = |(eval x.val q - s x) + 2 * s x| := by ring_nf
      _ ≤ |eval x.val q - s x| + |2 * s x| := abs_add_le _ _
      _ = |eval x.val q - s x| + 2 * |s x| := by
        rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      _ ≤ η + 2 * ‖s‖ := add_le_add hdiff.le (mul_le_mul_of_nonneg_left hnorm two_pos.le)
      _ ≤ 1 + 2 * ‖s‖ := add_le_add_left (min_le_left _ _) _
  have herr : |eval x.val (q ^ 2) - (f x + δ / 2)| < δ / 2 := by
    have hfac : eval x.val (q ^ 2) - (f x + δ / 2) =
        (eval x.val q - s x) * (eval x.val q + s x) := by
      rw [map_pow, ← hsq]; ring
    rw [hfac, abs_mul]
    calc |eval x.val q - s x| * |eval x.val q + s x|
        ≤ η * C₀ := mul_le_mul hdiff.le hsum_le (abs_nonneg _) hη_pos.le
      _ ≤ ((δ / 4) / C₀) * C₀ := mul_le_mul_of_nonneg_right (min_le_right _ _) hC₀_pos.le
      _ = δ / 4 := div_mul_cancel₀ _ hC₀_pos.ne'
      _ < δ / 2 := by linarith
  have habs := abs_lt.mp herr
  exact ⟨by linarith, by linarith⟩

/-- **Separable Putinar Upper-Cover Certificate**: given a finite index type `[Fintype ι]`, an
Archimedean constraint family `g : Fin m → MvPolynomial σ ℝ` in finitely many variables
`[Finite σ]`, coordinate maps `π : ∀ i, τ i → σ` projecting `basicClosedSet (Set.range g)` into
compact sets `K i : Set (τ i → ℝ)`, nonnegative continuous functions `f i : C(K i, ℝ)` summing to
at least `1` on `basicClosedSet (Set.range g)`, and `ε > 0`, there exist a common relaxation order
`k : ℕ` and polynomials `q : ∀ i, MvPolynomial (τ i) ℝ` such that each `q i ^ 2` satisfies
`IsBoundedDegreeSOS k`, `f i y < eval y.1 (q i ^ 2) < f i y + ε` on `K i`, and
`(∑ i, MvPolynomial.rename (π i) (q i ^ 2)) - 1` satisfies `IsBoundedQuadraticModule g k`. -/
theorem exists_boundedQuadraticModule_separable_approx
    {σ ι : Type*} [Finite σ] [Fintype ι] {τ : ι → Type*} {m : ℕ}
    {g : Fin m → MvPolynomial σ ℝ}
    (hg_arch : (AddSubmonoid.quadraticModuleClosure (Set.range g)).IsArchimedeanQuadraticModule)
    {K : ∀ i : ι, Set (τ i → ℝ)} (hK : ∀ i : ι, IsCompact (K i))
    (π : ∀ i : ι, τ i → σ)
    (hπ : ∀ i : ι, ∀ x ∈ MvPolynomial.basicClosedSet (Set.range g), (fun t ↦ x (π i t)) ∈ K i)
    (f : ∀ i : ι, C(K i, ℝ)) (hf : ∀ (i : ι) (y : K i), 0 ≤ f i y)
    (hcover : ∀ (x : σ → ℝ) (hx : x ∈ MvPolynomial.basicClosedSet (Set.range g)),
      1 ≤ ∑ i : ι, f i ⟨fun t ↦ x (π i t), hπ i x hx⟩)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (q : ∀ i : ι, MvPolynomial (τ i) ℝ),
      (∀ i : ι, IsBoundedDegreeSOS k (q i ^ 2)) ∧
      (∀ (i : ι) (y : K i),
        f i y < eval y.val (q i ^ 2) ∧ eval y.val (q i ^ 2) < f i y + ε) ∧
      IsBoundedQuadraticModule g k ((∑ i : ι, MvPolynomial.rename (π i) (q i ^ 2)) - 1) := by
  classical
  have hsingle : ∀ i : ι, ∃ qi : MvPolynomial (τ i) ℝ,
      IsBoundedDegreeSOS qi.totalDegree (qi ^ 2) ∧
      ∀ y : K i, f i y < eval y.val (qi ^ 2) ∧ eval y.val (qi ^ 2) < f i y + ε :=
    fun i ↦ exists_sq_lt_add_of_nonneg_of_isCompact (hK i) (f i) (hf i) hε
  choose q hq_sos hq_bound using hsingle
  let P : MvPolynomial σ ℝ := (∑ i : ι, MvPolynomial.rename (π i) (q i ^ 2)) - 1
  have hP_pos : ∀ x ∈ MvPolynomial.basicClosedSet
      (AddSubmonoid.quadraticModuleClosure (Set.range g) : Set (MvPolynomial σ ℝ)),
      0 < eval x P := by
    intro x hx
    rw [MvPolynomial.basicClosedSet_quadraticModuleClosure] at hx
    have hevP : eval x P = (∑ i : ι, eval (fun t ↦ x (π i t)) (q i ^ 2)) - 1 := by
      simp only [P, map_sub, map_sum, map_one]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ MvPolynomial.eval_rename (π i) x (q i ^ 2)
    rw [hevP]
    rcases isEmpty_or_nonempty ι with _ | _
    · have hcov := hcover x hx
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at hcov
      linarith
    · have hlt : ∑ i : ι, f i ⟨fun t ↦ x (π i t), hπ i x hx⟩ <
          ∑ i : ι, eval (fun t ↦ x (π i t)) (q i ^ 2) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ (hq_bound i _).1
      linarith [hcover x hx]
  have hP_mem : P ∈ AddSubmonoid.quadraticModuleClosure (Set.range g) :=
    MvPolynomial.mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule hg_arch hP_pos
  obtain ⟨k₁, hk₁⟩ := mem_quadraticModuleClosure_range_iff_exists_isBoundedQuadraticModule.mp hP_mem
  let k : ℕ := max k₁ (Finset.univ.sup fun i : ι ↦ (q i).totalDegree)
  refine ⟨k, q, fun i ↦ (hq_sos i).mono ?_, hq_bound, hk₁.mono (le_max_left _ _)⟩
  exact (Finset.le_sup (f := fun j : ι ↦ (q j).totalDegree) (Finset.mem_univ i)).trans
    (le_max_right _ _)

end SeparablePutinar

/-! ### Nontrivial `Fin 2` witnesses -/

section Witnesses

/-- Positive and negative non-vacuity witness for product quadratic modules on `Fin 2 × Fin 2`:
lifting the unit-box quadratic modules on `Fin 2` produces an Archimedean quadratic module that
omits `-1`. -/
theorem isArchimedeanQuadraticModule_productQMGenerators_fin2 :
    let G : Fin 2 → Set (MvPolynomial (Fin 2) ℝ) :=
      fun _ ↦ {1 - X 0 ^ 2, 1 - X 1 ^ 2}
    (AddSubmonoid.quadraticModuleClosure (productQMGenerators G)).IsArchimedeanQuadraticModule ∧
      (-1 : MvPolynomial (Σ _ : Fin 2, Fin 2) ℝ) ∉
        AddSubmonoid.quadraticModuleClosure (productQMGenerators G) := by
  intro G
  have hfac : ∀ i : Fin 2,
      (AddSubmonoid.quadraticModuleClosure (G i)).IsArchimedeanQuadraticModule := fun i ↦ by
    refine AddSubmonoid.isArchimedeanQuadraticModule_iff_forall_X_sq.mpr
      ⟨AddSubmonoid.isQuadraticModule_quadraticModuleClosure _, fun j ↦ ⟨1, ?_⟩⟩
    fin_cases j <;> exact AddSubmonoid.subset_quadraticModuleClosure (G i) (by simp [G])
  refine ⟨isArchimedeanQuadraticModule_productQMGenerators hfac, fun hmem ↦ ?_⟩
  have h0 : (0 : (Σ _ : Fin 2, Fin 2) → ℝ) ∈
      MvPolynomial.basicClosedSet (productQMGenerators G) := by
    rw [mem_basicClosedSet_productQMGenerators_iff]
    intro i f hf
    rcases hf with rfl | rfl <;> simp
  rw [← MvPolynomial.basicClosedSet_quadraticModuleClosure] at h0
  have hge := (MvPolynomial.mem_basicClosedSet_iff.mp h0) _ hmem
  simp only [map_neg, map_one] at hge
  linarith

/-- Positive non-vacuity witness on `Fin 2`: `2 - X 0 ^ 2 - X 1 ^ 2` belongs to the order-`1`
bounded-degree quadratic module generated by `![1 - X 0 ^ 2, 1 - X 1 ^ 2]`. -/
theorem isBoundedQuadraticModule_box_fin2 :
    let g : Fin 2 → MvPolynomial (Fin 2) ℝ := ![1 - X 0 ^ 2, 1 - X 1 ^ 2]
    IsBoundedQuadraticModule g 1 ((2 : MvPolynomial (Fin 2) ℝ) - X 0 ^ 2 - X 1 ^ 2) := by
  intro g
  have hg0 : (g 0).totalDegree ≤ 2 * 1 := by
    simp only [g, Matrix.cons_val_zero]
    exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (by simp))
  have hg1 : (g 1).totalDegree ≤ 2 * 1 := by
    simp only [g, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (by simp))
  have hsum : (2 : MvPolynomial (Fin 2) ℝ) - X 0 ^ 2 - X 1 ^ 2 = g 0 + g 1 := by
    simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [hsum]
  exact (isBoundedQuadraticModule_gen g 0 hg0).add (isBoundedQuadraticModule_gen g 1 hg1)

/-- Negative non-tautology witness on `Fin 2`: the basic closed set of `![1 - X 0 ^ 2, 1 - X 1 ^ 2]`
is nonempty, and `-1` never belongs to `IsBoundedQuadraticModule g k` for any `k : ℕ`. -/
theorem not_isBoundedQuadraticModule_neg_one_fin2 :
    let g : Fin 2 → MvPolynomial (Fin 2) ℝ := ![1 - X 0 ^ 2, 1 - X 1 ^ 2]
    (MvPolynomial.basicClosedSet (Set.range g)).Nonempty ∧
      ∀ k : ℕ, ¬ IsBoundedQuadraticModule g k (-1 : MvPolynomial (Fin 2) ℝ) := by
  intro g
  have h0 : (0 : Fin 2 → ℝ) ∈ MvPolynomial.basicClosedSet (Set.range g) := by
    rintro _ ⟨j, rfl⟩
    fin_cases j <;> simp [g]
  refine ⟨⟨0, h0⟩, fun k hk ↦ ?_⟩
  have hge := hk.eval_nonneg h0
  simp only [map_neg, map_one] at hge
  linarith

private lemma totalDegree_one_sub_X_zero_cube :
    ((1 : MvPolynomial (Fin 2) ℝ) - X 0 ^ 3).totalDegree = 3 := by
  have hle : ((1 : MvPolynomial (Fin 2) ℝ) - X 0 ^ 3).totalDegree ≤ 3 := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
    exact (MvPolynomial.totalDegree_pow (X 0) 3).trans (by simp)
  have hge : 3 ≤ ((1 : MvPolynomial (Fin 2) ℝ) - X 0 ^ 3).totalDegree := by
    let α : Fin 2 →₀ ℕ := Finsupp.single 0 3
    have hcoeff : ((1 : MvPolynomial (Fin 2) ℝ) - X 0 ^ 3).coeff α = -1 := by
      have h1 : (1 : MvPolynomial (Fin 2) ℝ).coeff α = 0 := by
        rw [coeff_one, ite_eq_right]
        intro h0
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h0
        simp [α] at this
      have h2 : ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 3).coeff α = 1 := by
        rw [X_pow_eq_monomial, coeff_monomial, ite_eq_left rfl]
      rw [AddMonoidAlgebra.coeff_sub, sub_apply, h1, h2]
      norm_num
    have hmem : α ∈ ((1 : MvPolynomial (Fin 2) ℝ) - X 0 ^ 3).support :=
      MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; norm_num)
    simpa [α] using MvPolynomial.le_totalDegree hmem
  exact le_antisymm hle hge

private lemma totalDegree_X_zero_sq_mul_one_sub_X_zero_cube :
    ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 * (1 - X 0 ^ 3)).totalDegree = 5 := by
  have hle : ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 * (1 - X 0 ^ 3)).totalDegree ≤ 5 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [totalDegree_one_sub_X_zero_cube]
    have hsq : ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_pow (X 0) 2).trans (by simp)
    omega
  have hge : 5 ≤ ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 * (1 - X 0 ^ 3)).totalDegree := by
    let α : Fin 2 →₀ ℕ := Finsupp.single 0 5
    have hrew : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 * (1 - X 0 ^ 3) =
        X 0 ^ 2 - X 0 ^ 5 := by ring
    have hcoeff :
        (X (0 : Fin 2) ^ 2 - X (0 : Fin 2) ^ 5 : MvPolynomial (Fin 2) ℝ).coeff α = -1 := by
      have h2 : ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2).coeff α = 0 := by
        rw [X_pow_eq_monomial, coeff_monomial, ite_eq_right]
        intro h0
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h0
        simp [α] at this
      have h5 : ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 5).coeff α = 1 := by
        rw [X_pow_eq_monomial, coeff_monomial, ite_eq_left rfl]
      rw [AddMonoidAlgebra.coeff_sub, sub_apply, h2, h5]
      norm_num
    have hmem : α ∈ ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 * (1 - X 0 ^ 3)).support :=
      MvPolynomial.mem_support_iff.mpr (by rw [hrew, hcoeff]; norm_num)
    simpa [α] using MvPolynomial.le_totalDegree hmem
  exact le_antisymm hle hge

/-- **Ceiling vs. Floor Half-Degree Sharpness Witness (`deg = 3`, `k = 2`)**: for the cubic
polynomial `g₀ = 1 - X 0 ^ 3` on `Fin 2`, `g₀.totalDegree = 3` gives floor half-degree
`3 / 2 = 1` versus ceiling half-degree `polyHalfDegree g₀ = 2`. Under floor truncation at order
`k = 2`, the quadratic multiplier `σ_bad = X 0 ^ 2` satisfies `IsBoundedDegreeSOS (2 - 1) σ_bad`
while `(σ_bad * g₀).totalDegree = 5 > 2 * 2`, overflowing the degree-`4` Putinar budget. Using
`polyHalfDegree g₀ = 2`, every multiplier `σg` in `IsBoundedDegreeSOS (2 - 2) σg` keeps
`(σg * g₀).totalDegree ≤ 3 ≤ 4`, so `g₀` belongs to `IsBoundedQuadraticModule ![g₀, 1 - X 1 ^ 2] 2`
while `σ_bad * g₀` is excluded. -/
theorem oddDegree_floor_vs_polyHalfDegree_sharpness_fin2 :
    let g₀ : MvPolynomial (Fin 2) ℝ := 1 - X 0 ^ 3
    let g : Fin 2 → MvPolynomial (Fin 2) ℝ := ![g₀, 1 - X 1 ^ 2]
    let σ_bad : MvPolynomial (Fin 2) ℝ := X 0 ^ 2
    g₀.totalDegree = 3 ∧
      g₀.totalDegree / 2 = 1 ∧
      polyHalfDegree g₀ = 2 ∧
      IsBoundedDegreeSOS (2 - g₀.totalDegree / 2) σ_bad ∧
      (σ_bad * g₀).totalDegree = 5 ∧
      2 * 2 < (σ_bad * g₀).totalDegree ∧
      (∀ σg : MvPolynomial (Fin 2) ℝ, IsBoundedDegreeSOS (2 - polyHalfDegree g₀) σg →
        (σg * g₀).totalDegree ≤ 3) ∧
      IsBoundedQuadraticModule g 2 g₀ ∧
      ¬ IsBoundedQuadraticModule g 2 (σ_bad * g₀) := by
  intro g₀ g σ_bad
  have hg₀ : g₀.totalDegree = 3 := totalDegree_one_sub_X_zero_cube
  have hpoly : polyHalfDegree g₀ = 2 := by rw [polyHalfDegree_def, hg₀]
  have hbad_sos : IsBoundedDegreeSOS (2 - g₀.totalDegree / 2) σ_bad := by
    rw [hg₀]
    exact isBoundedDegreeSOS_sq (by simp)
  have hbad_deg : (σ_bad * g₀).totalDegree = 5 := totalDegree_X_zero_sq_mul_one_sub_X_zero_cube
  have hgood_bound : ∀ σg : MvPolynomial (Fin 2) ℝ,
      IsBoundedDegreeSOS (2 - polyHalfDegree g₀) σg → (σg * g₀).totalDegree ≤ 3 := by
    intro σg hσg
    rw [hpoly] at hσg
    exact (MvPolynomial.totalDegree_mul _ _).trans (by
      have h1 := hσg.totalDegree_le
      omega)
  have hmem : IsBoundedQuadraticModule g 2 g₀ :=
    isBoundedQuadraticModule_gen g 0 (by simp [g, hg₀])
  have hnot : ¬ IsBoundedQuadraticModule g 2 (σ_bad * g₀) := fun h ↦ by
    have hle := h.totalDegree_le_two_mul
    omega
  exact ⟨hg₀, by omega, hpoly, hbad_sos, hbad_deg, by omega, hgood_bound, hmem, hnot⟩

end Witnesses

end Optimization.SumOfSquares
