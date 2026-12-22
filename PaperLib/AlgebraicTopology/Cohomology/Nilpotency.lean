module

public import PaperLib.AlgebraicTopology.SingularHomology.SphereDegree.Applications
public import PaperLib.AlgebraicTopology.SingularHomology.SphereDegree.Basic
public import PaperLib.AlgebraicTopology.SingularHomology.SphereDegree.CoeffChange
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.Geometry.Manifold.ChartedSpace
public import TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic
public import TauCeti.Topology.Homotopy.LusternikSchnirelmann.CupLength

import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
import TauCeti.AlgebraicTopology.Cohomology.Manifold
import TauCeti.AlgebraicTopology.Cohomology.Sphere.Product
import TauCeti.Topology.Homotopy.LusternikSchnirelmann.Sphere

/-!
# Open-Cover Cup-Product Nilpotency, Mapping Degree, and Cup-Length Bounds

At the cohomological level, `TopCat.singularRelativeCup` requires no contractibility or
nullhomotopy hypothesis on open subsets: whenever classes restrict to zero on subsets open in their
union, pair exactness lifts each class to relative cohomology and lifts their cup product relative
to the union, which vanishes when the union equals `X`. Building on this principle, we establish:

1. **Open-cover restriction lifting, iterated cup vanishing, and cup-power nilpotency** in general
   `k`-linear abelian monoidal categories (binary case) and over commutative rings (finite covers).
2. **Dimensional and gap-degree upper bounds on `TauCeti.lsCupLength`** (including compact
   topological `n`-manifolds) and **cohomological mapping degree on `TopCat.sphere (n + 1)`**.
3. **Sharpness and non-vacuity witnesses** on `S^1 × S^1`, `S^2 × S^2`, `S^2`, and `S^1`.

## Main declarations

- `TopCat.exists_singularCohomologyπ_eq_singularCup_of_restrict_eq_zero`,
  `TopCat.singularCup_eq_zero_of_open_cover_restrict_eq_zero`: binary open-cover relative lifting
  and vanishing in `k`-linear abelian monoidal categories.
- `TopCat.singularCohomologyOne`, `TopCat.singularCupProd`, `TopCat.singularCupPow`,
  `TauCeti.IsOpenCoverRestrictedCupProduct`: unit class, iterated cup products, cup powers, and
  open-cover restricted cup-product predicate over commutative rings.
- `TauCeti.IsOpenCoverRestrictedCupProduct.exists_singularCohomologyπ_eq`,
  `TopCat.singularCupProd_eq_zero_of_open_cover_restrict_eq_zero`,
  `TopCat.singularCupPow_succ_eq_zero_of_open_cover_restrict_eq_zero`: finite open-cover lifting,
  iterated cup vanishing, and cup-power nilpotency.
- `TauCeti.lsCupLength_le_div_of_isZero_singularCohomology`,
  `TauCeti.mul_lsCupLength_le_of_isZero_singularCohomology`,
  `TauCeti.lsCupLength_le_of_compactSpace_manifold`: cohomological vanishing, gap-degree, and
  compact-manifold upper bounds on `TauCeti.lsCupLength`.
- `TauCeti.singularCohomologyMap_topCatSphere`,
  `TauCeti.bijective_singularCohomologyMap_topCatSphere_iff`,
  `TauCeti.singularCohomologyMap_diskBoundaryNeg`: cohomological mapping degree on spheres.
- `TauCeti.lsCupLength_pi_two_circle_int`, `TauCeti.lsCupLength_prod_topCatSphere_one_int`,
  `TauCeti.lsCupLength_two_sphere_int`: two-torus versus two-sphere cup-length witnesses.

## References

* Jaesung Kwon, *Non-vanishing mod $p$ of derived Hecke algebras of multiplicative groups over
  number fields, II*, arXiv:2610.21278 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicTopology Metric
  Module Set

universe w v u

/-! ### Binary open-cover lifting and cup-product vanishing -/

namespace TopPair

section PairLift

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] {R M : C}
  {k : Type*} [Ring k] [Linear k C]

/-- Exactness of the pair cohomology sequence `H^n(X, A; R, M) ⟶ H^n(X; R, M) ⟶ H^n(A; R, M)`
in element form: any class `α ∈ H^n(X; R, M)` restricting to `0` along `P.map` lifts to
`H^n(X, A; R, M)` along `P.singularCohomologyπ`. -/
theorem exists_singularCohomologyπ_eq_of_singularCohomologyMap_eq_zero (P : TopPair.{w}) {n : ℕ}
    {α : P.fst.singularCohomology R k M n}
    (hα : TopCat.singularCohomologyMap P.map n α = 0) :
    ∃ z : P.singularCohomology R k M n, P.singularCohomologyπ R k M n z = α :=
  (ShortComplex.moduleCat_exact_iff _).mp (P.singularCohomology_exact_space R k M n) α hα

end PairLift

end TopPair

namespace TopCat

section BinaryOpenCover

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] [MonoidalCategory C]
  [MonoidalPreadditive C] (k : Type*) [CommRing k] [Linear k C] [MonoidalLinear k C]
  {R S T M N L : C} {X : TopCat.{w}}

/-- **Binary open-cover relative lifting of cup products.** Let `U, V ⊆ X` be subsets open in
`U ∪ V`, and let `α ∈ H^p(X; R, M)` and `β ∈ H^q(X; S, N)` be singular cohomology classes of
arbitrary degrees `p, q ≥ 0` (`p + q = n`). If `α|_U = 0` and `β|_V = 0`, then `α ⌣ β` lies in
the image of `(TopPair.ofSubset (U ∪ V)).singularCohomologyπ T k L n`. -/
theorem exists_singularCohomologyπ_eq_singularCup_of_restrict_eq_zero
    (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L) {U V : Set X}
    (hU : IsOpen ((↑) ⁻¹' U : Set ↥(U ∪ V))) (hV : IsOpen ((↑) ⁻¹' V : Set ↥(U ∪ V)))
    (p q n : ℕ) (h : p + q = n)
    {α : X.singularCohomology R k M p} {β : X.singularCohomology S k N q}
    (hα : TopCat.singularCohomologyMap (TopPair.ofSubset U).map p α = 0)
    (hβ : TopCat.singularCohomologyMap (TopPair.ofSubset V).map q β = 0) :
    ∃ z : (TopPair.ofSubset (U ∪ V)).singularCohomology T k L n,
      (TopPair.ofSubset (U ∪ V)).singularCohomologyπ T k L n z =
        X.singularCup k u μ p q n h α β := by
  obtain ⟨za, rfl⟩ := TopPair.exists_singularCohomologyπ_eq_of_singularCohomologyMap_eq_zero
    (TopPair.ofSubset U) hα
  obtain ⟨zb, rfl⟩ := TopPair.exists_singularCohomologyπ_eq_of_singularCohomologyMap_eq_zero
    (TopPair.ofSubset V) hβ
  exact ⟨TopCat.singularRelativeCup k u μ U V hU hV p q n h za zb,
    TopCat.singularCohomologyπ_singularRelativeCup k u μ U V hU hV p q n h za zb⟩

/-- Specialization of `TopCat.exists_singularCohomologyπ_eq_singularCup_of_restrict_eq_zero` to
open subsets `U, V ⊆ X`. -/
theorem exists_singularCohomologyπ_eq_singularCup_of_isOpen_restrict_eq_zero
    (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L) {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (p q n : ℕ) (h : p + q = n)
    {α : X.singularCohomology R k M p} {β : X.singularCohomology S k N q}
    (hα : TopCat.singularCohomologyMap (TopPair.ofSubset U).map p α = 0)
    (hβ : TopCat.singularCohomologyMap (TopPair.ofSubset V).map q β = 0) :
    ∃ z : (TopPair.ofSubset (U ∪ V)).singularCohomology T k L n,
      (TopPair.ofSubset (U ∪ V)).singularCohomologyπ T k L n z =
        X.singularCup k u μ p q n h α β :=
  exists_singularCohomologyπ_eq_singularCup_of_restrict_eq_zero k u μ
    (hU.preimage continuous_subtypeVal) (hV.preimage continuous_subtypeVal) p q n h hα hβ

/-- **Binary open-cover vanishing of cup products.** If `U, V ⊆ X` are open in `U ∪ V` with
`U ∪ V = Set.univ`, and `α ∈ H^p(X; R, M)` and `β ∈ H^q(X; S, N)` restrict to `0` on `U` and `V`
respectively, then `α ⌣ β = 0` in `H^n(X; T, L)` (`p + q = n`). -/
theorem singularCup_eq_zero_of_open_cover_restrict_eq_zero
    (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L) {U V : Set X}
    (hU : IsOpen ((↑) ⁻¹' U : Set ↥(U ∪ V))) (hV : IsOpen ((↑) ⁻¹' V : Set ↥(U ∪ V)))
    (hUV : U ∪ V = Set.univ) (p q n : ℕ) (h : p + q = n)
    {α : X.singularCohomology R k M p} {β : X.singularCohomology S k N q}
    (hα : TopCat.singularCohomologyMap (TopPair.ofSubset U).map p α = 0)
    (hβ : TopCat.singularCohomologyMap (TopPair.ofSubset V).map q β = 0) :
    X.singularCup k u μ p q n h α β = 0 := by
  have hex := exists_singularCohomologyπ_eq_singularCup_of_restrict_eq_zero
    k u μ hU hV p q n h hα hβ
  rw [hUV] at hex
  obtain ⟨z, hz⟩ := hex
  rw [← hz]
  exact (ConcreteCategory.congr_hom (TopPair.singularCohomologyπ_ofSubset_univ X n) z).trans rfl

/-- Specialization of `TopCat.singularCup_eq_zero_of_open_cover_restrict_eq_zero` when `U` and `V`
are open in `X` and `U ∪ V = Set.univ`. -/
theorem singularCup_eq_zero_of_isOpen_cover_restrict_eq_zero
    (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L) {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) (p q n : ℕ) (h : p + q = n)
    {α : X.singularCohomology R k M p} {β : X.singularCohomology S k N q}
    (hα : TopCat.singularCohomologyMap (TopPair.ofSubset U).map p α = 0)
    (hβ : TopCat.singularCohomologyMap (TopPair.ofSubset V).map q β = 0) :
    X.singularCup k u μ p q n h α β = 0 :=
  singularCup_eq_zero_of_open_cover_restrict_eq_zero k u μ
    (hU.preimage continuous_subtypeVal) (hV.preimage continuous_subtypeVal) hUV p q n h hα hβ

end BinaryOpenCover

/-! ### Iterated cup products, cup powers, and finite open-cover nilpotency -/

section IteratedCup

attribute [local instance high] ModuleCat.hasColimitsOfShape

variable (X : TopCat.{w}) (k : Type w) [CommRing k]

/-- The degree-zero cup-product identity class `1 ∈ H^0(X; k)` with coefficients in a commutative
ring `k`, represented by the constant singular `0`-cocycle taking value `𝟙 (𝟙_ (ModuleCat k))` on
every vertex of `X`. -/
def singularCohomologyOne :
    X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 0 :=
  (X.singularCochainComplex (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k))).homologyπ 0
    (X.constSingularCocycle k (𝟙 (𝟙_ (ModuleCat.{w} k))))

/-- Explicit cocycle presentation of `TopCat.singularCohomologyOne`. -/
theorem singularCohomologyOne_def :
    X.singularCohomologyOne k =
      (X.singularCochainComplex (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k))).homologyπ 0
        (X.constSingularCocycle k (𝟙 (𝟙_ (ModuleCat.{w} k)))) :=
  (rfl)

/-- Pullback along any continuous map `f : X ⟶ Y` preserves the unit class
`singularCohomologyOne`. -/
@[simp, grind =]
theorem singularCohomologyMap_singularCohomologyOne {Y : TopCat.{w}} (f : X ⟶ Y) :
    TopCat.singularCohomologyMap f 0 (Y.singularCohomologyOne k) =
      X.singularCohomologyOne k :=
  TopCat.singularCohomologyMap_homologyπ_constSingularCocycle f k (𝟙 (𝟙_ (ModuleCat.{w} k)))

/-- `X.singularCohomologyOne k` is a left unit for the singular cup product. -/
@[simp, grind =]
theorem singularCup_singularCohomologyOne_left {q : ℕ} (h : 0 + q = q)
    (b : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) q) :
    X.singularCup k (λ_ (𝟙_ (ModuleCat.{w} k))).inv (λ_ (𝟙_ (ModuleCat.{w} k))).hom 0 q q h
      (X.singularCohomologyOne k) b = b :=
  X.singularCup_constSingularCocycle_left k (η := 𝟙 _) rfl
    (by rw [id_whiskerRight, Category.id_comp]) h b

/-- `X.singularCohomologyOne k` is a right unit for the singular cup product, up to the degree
cast `p + 0 = q`. -/
@[simp, grind =]
theorem singularCup_singularCohomologyOne_right {p q : ℕ} (h : p + 0 = q)
    (a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p) :
    X.singularCup k (λ_ (𝟙_ (ModuleCat.{w} k))).inv (λ_ (𝟙_ (ModuleCat.{w} k))).hom p 0 q h
      a (X.singularCohomologyOne k) =
      (eqToHom (congrArg (X.singularCohomology _ k _) ((add_zero p).symm.trans h)) :
        X.singularCohomology _ k _ p ⟶ X.singularCohomology _ k _ q) a := by
  have hpq : p = q := (add_zero p).symm.trans h
  subst hpq
  rw [eqToHom_refl, ModuleCat.id_apply]
  refine X.singularCup_constSingularCocycle_right k (η := 𝟙 _) ?_ ?_ h a
  · rw [whiskerLeft_id, Category.comp_id, Category.comp_id, unitors_inv_equal]
  · rw [whiskerLeft_id, Category.id_comp]
    refine ModuleCat.MonoidalCategory.tensor_ext fun x y ↦ ?_
    rw [ModuleCat.MonoidalCategory.leftUnitor_hom_apply,
      ModuleCat.MonoidalCategory.rightUnitor_hom_apply, smul_eq_mul, smul_eq_mul, mul_comm]

/-- **Right-nested finite cup product** `α 0 ⌣ (α 1 ⌣ ⋯ ⌣ α (m - 1))` in
`H^{∑ i, p i}(X; k)` of an `m`-tuple of singular cohomology classes `α i ∈ H^{p i}(X; k)` of
arbitrary nonnegative degrees `p i : ℕ` over a commutative ring `k` (equal to
`X.singularCohomologyOne k` when `m = 0`). -/
def singularCupProd :
    (m : ℕ) → (p : Fin m → ℕ) →
      ((i : Fin m) → X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (p i)) →
      X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (∑ i : Fin m, p i)
  | 0, _, _ => X.singularCohomologyOne k
  | m + 1, p, α =>
    X.singularCup k (λ_ (𝟙_ (ModuleCat.{w} k))).inv (λ_ (𝟙_ (ModuleCat.{w} k))).hom
      (p 0) (∑ i : Fin m, p i.succ) (∑ i : Fin (m + 1), p i)
      (Fin.sum_univ_succ p).symm (α 0)
      (singularCupProd m (fun i ↦ p i.succ) (fun i ↦ α i.succ))

/-- Explicit recursive characterization of `TopCat.singularCupProd`. -/
theorem singularCupProd_def :
    ∀ (m : ℕ) (p : Fin m → ℕ)
      (α : (i : Fin m) →
        X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (p i)),
      X.singularCupProd k m p α =
        match m, p, α with
        | 0, _, _ => X.singularCohomologyOne k
        | m + 1, p, α =>
          X.singularCup k (λ_ (𝟙_ (ModuleCat.{w} k))).inv (λ_ (𝟙_ (ModuleCat.{w} k))).hom
            (p 0) (∑ i : Fin m, p i.succ) (∑ i : Fin (m + 1), p i)
            (Fin.sum_univ_succ p).symm (α 0)
            (X.singularCupProd k m (fun i ↦ p i.succ) (fun i ↦ α i.succ))
  | 0, _, _ => rfl
  | _ + 1, _, _ => rfl

/-- The empty right-nested cup product equals the unit class `X.singularCohomologyOne k`. -/
@[simp, grind =]
theorem singularCupProd_zero (p : Fin 0 → ℕ)
    (α : (i : Fin 0) →
      X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (p i)) :
    X.singularCupProd k 0 p α = X.singularCohomologyOne k :=
  (rfl)

/-- A right-nested `(m + 1)`-fold cup product peels off the leading factor `α 0` cupped with the
tail `m`-fold cup product. -/
@[simp, grind =]
theorem singularCupProd_succ (m : ℕ) (p : Fin (m + 1) → ℕ)
    (α : (i : Fin (m + 1)) →
      X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (p i)) :
    X.singularCupProd k (m + 1) p α =
      X.singularCup k (λ_ (𝟙_ (ModuleCat.{w} k))).inv (λ_ (𝟙_ (ModuleCat.{w} k))).hom
        (p 0) (∑ i : Fin m, p i.succ) (∑ i : Fin (m + 1), p i)
        (Fin.sum_univ_succ p).symm (α 0)
        (X.singularCupProd k m (fun i ↦ p i.succ) (fun i ↦ α i.succ)) :=
  (rfl)

/-- Naturality of `TopCat.singularCupProd` under continuous maps `f : X ⟶ Y`. -/
theorem singularCohomologyMap_singularCupProd {Y : TopCat.{w}} (f : X ⟶ Y) :
    ∀ (m : ℕ) (p : Fin m → ℕ)
      (α : (i : Fin m) →
        Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (p i)),
      TopCat.singularCohomologyMap f (∑ i : Fin m, p i) (Y.singularCupProd k m p α) =
        X.singularCupProd k m p (fun i ↦ TopCat.singularCohomologyMap f (p i) (α i))
  | 0, _, _ => singularCohomologyMap_singularCohomologyOne X k f
  | m + 1, p, α => by
    rw [singularCupProd_succ, singularCupProd_succ, ← TopCat.singularCup_naturality,
      singularCohomologyMap_singularCupProd f m (fun i ↦ p i.succ) (fun i ↦ α i.succ)]

/-- **Right-nested `m`-fold cup power** `α^{\smile m} ∈ H^{p * m}(X; k)` of a singular cohomology
class `α ∈ H^p(X; k)` of arbitrary degree `p ≥ 0` over a commutative ring `k`. -/
def singularCupPow {p : ℕ}
    (α : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p) :
    (m : ℕ) → X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (p * m)
  | 0 => X.singularCohomologyOne k
  | m + 1 =>
    X.singularCup k (λ_ (𝟙_ (ModuleCat.{w} k))).inv (λ_ (𝟙_ (ModuleCat.{w} k))).hom
      p (p * m) (p * (m + 1)) (Nat.add_comm p (p * m)) α (singularCupPow α m)

/-- Explicit recursive characterization of `TopCat.singularCupPow`. -/
theorem singularCupPow_def {p : ℕ}
    (α : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p) :
    ∀ m : ℕ, X.singularCupPow k α m =
      match m with
      | 0 => X.singularCohomologyOne k
      | m + 1 =>
        X.singularCup k (λ_ (𝟙_ (ModuleCat.{w} k))).inv (λ_ (𝟙_ (ModuleCat.{w} k))).hom
          p (p * m) (p * (m + 1)) (Nat.add_comm p (p * m)) α (X.singularCupPow k α m)
  | 0 => rfl
  | _ + 1 => rfl

/-- The `0`-th cup power of any singular cohomology class is the unit class
`X.singularCohomologyOne k`. -/
@[simp, grind =]
theorem singularCupPow_zero {p : ℕ}
    (α : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p) :
    X.singularCupPow k α 0 = X.singularCohomologyOne k :=
  (rfl)

/-- The `(m + 1)`-st cup power of `α` is the cup product of `α` with its `m`-th cup power. -/
@[simp, grind =]
theorem singularCupPow_succ {p : ℕ}
    (α : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p) (m : ℕ) :
    X.singularCupPow k α (m + 1) =
      X.singularCup k (λ_ (𝟙_ (ModuleCat.{w} k))).inv (λ_ (𝟙_ (ModuleCat.{w} k))).hom
        p (p * m) (p * (m + 1)) (Nat.add_comm p (p * m)) α (X.singularCupPow k α m) :=
  (rfl)

/-- Up to the degree cast `p * 1 = p`, the first cup power `X.singularCupPow k α 1` is `α`. -/
theorem singularCupPow_one {p : ℕ}
    (α : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p) :
    X.singularCupPow k α 1 =
      (eqToHom (congrArg (X.singularCohomology _ k _) (mul_one p).symm) :
        X.singularCohomology _ k _ p ⟶ X.singularCohomology _ k _ (p * 1)) α :=
  X.singularCup_singularCohomologyOne_right k (Nat.add_comm p 0) α

/-- Naturality of `TopCat.singularCupPow` under continuous maps `f : X ⟶ Y`. -/
theorem singularCohomologyMap_singularCupPow {Y : TopCat.{w}} (f : X ⟶ Y) {p : ℕ}
    (α : Y.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p) :
    ∀ m : ℕ, TopCat.singularCohomologyMap f (p * m) (Y.singularCupPow k α m) =
      X.singularCupPow k (TopCat.singularCohomologyMap f p α) m
  | 0 => singularCohomologyMap_singularCohomologyOne X k f
  | m + 1 => by
    rw [singularCupPow_succ, singularCupPow_succ, ← TopCat.singularCup_naturality,
      singularCohomologyMap_singularCupPow f α m]

end IteratedCup

end TopCat

namespace TauCeti

section OpenCoverNilpotency

attribute [local instance high] ModuleCat.hasColimitsOfShape

/-- `IsOpenCoverRestrictedCupProduct X k m U x` asserts that `x ∈ H^d(X; k)` is a right-nested
cup product `a_0 ⌣ (a_1 ⌣ ⋯ ⌣ a_{m-1})` of `m ≥ 1` singular cohomology classes of arbitrary
nonnegative degrees `p_i ≥ 0` (`d = p_0 + ⋯ + p_{m-1}`) such that each factor `a_i` restricts to
`0` on the subset `U i ⊆ X`. -/
inductive IsOpenCoverRestrictedCupProduct (X : TopCat.{w}) (k : Type w) [CommRing k] :
    (m : ℕ) → (Fin m → Set X) → {d : ℕ} →
      X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) d → Prop
  /-- A single cohomology class restricting to zero on `U 0` is a restricted product of
  length `1`. -/
  | single {U : Fin 1 → Set X} {p : ℕ}
      {a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p}
      (ha : TopCat.singularCohomologyMap (TopPair.ofSubset (U 0)).map p a = 0) :
      IsOpenCoverRestrictedCupProduct X k 1 U a
  /-- Cupping a class restricting to zero on `U 0` with a restricted product along `U ∘ Fin.succ`
  yields a restricted product of length `m + 1`. -/
  | cup {m : ℕ} {U : Fin (m + 1) → Set X} {p q d : ℕ} (h : p + q = d)
      {a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p}
      (ha : TopCat.singularCohomologyMap (TopPair.ofSubset (U 0)).map p a = 0)
      {y : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) q}
      (hy : IsOpenCoverRestrictedCupProduct X k m (fun i ↦ U i.succ) y) :
      IsOpenCoverRestrictedCupProduct X k (m + 1) U
        (X.singularCup k (λ_ (𝟙_ (ModuleCat.{w} k))).inv (λ_ (𝟙_ (ModuleCat.{w} k))).hom
          p q d h a y)

namespace IsOpenCoverRestrictedCupProduct

variable {X : TopCat.{w}} {k : Type w} [CommRing k]

/-- Every `IsOpenCoverRestrictedCupProduct` has positive length `0 < m`. -/
theorem pos {m : ℕ} {U : Fin m → Set X} {d : ℕ}
    {x : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) d}
    (hx : IsOpenCoverRestrictedCupProduct X k m U x) : 0 < m := by
  cases hx <;> omega

private lemma one_elim {m : ℕ} {U : Fin m → Set X} {d : ℕ}
    {x : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) d}
    (hx : IsOpenCoverRestrictedCupProduct X k m U x) (hm : m = 1) :
    ∀ i : Fin m, TopCat.singularCohomologyMap (TopPair.ofSubset (U i)).map d x = 0 := by
  induction hx with
  | single ha => intro i; rwa [Fin.fin_one_eq_zero i]
  | @cup m' _ _ _ _ _ _ _ _ hy _ => have := hy.pos; omega

/-- A length-`1` restricted cup product is precisely a cohomology class restricting to zero on
`U 0`. -/
@[simp, grind =]
theorem one_iff {U : Fin 1 → Set X} {d : ℕ}
    {x : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) d} :
    IsOpenCoverRestrictedCupProduct X k 1 U x ↔
      TopCat.singularCohomologyMap (TopPair.ofSubset (U 0)).map d x = 0 :=
  ⟨fun hx ↦ hx.one_elim rfl 0, single⟩

/-- **Finite open-cover relative lifting.** If `U : Fin m → Set X` is a family of open subsets of
`X` and `x ∈ H^d(X; k)` is an `m`-fold cup product of classes restricting to `0` on `U i`, then `x`
lifts to `H^d(X, ⋃ i, U i; k)` along `singularCohomologyπ`. -/
theorem exists_singularCohomologyπ_eq {m : ℕ} {U : Fin m → Set X} {d : ℕ}
    {x : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) d}
    (hx : IsOpenCoverRestrictedCupProduct X k m U x) (hU : ∀ i, IsOpen (U i)) :
    ∃ z : (TopPair.ofSubset (⋃ i, U i)).singularCohomology (𝟙_ (ModuleCat.{w} k)) k
        (𝟙_ (ModuleCat.{w} k)) d,
      (TopPair.ofSubset (⋃ i, U i)).singularCohomologyπ (𝟙_ (ModuleCat.{w} k)) k
        (𝟙_ (ModuleCat.{w} k)) d z = x := by
  have restrict {S S' : Set X} (hS : S' ⊆ S) {e : ℕ}
      (z : (TopPair.ofSubset S).singularCohomology (𝟙_ (ModuleCat.{w} k)) k
        (𝟙_ (ModuleCat.{w} k)) e) :
      ∃ z', (TopPair.ofSubset S').singularCohomologyπ (𝟙_ (ModuleCat.{w} k)) k
        (𝟙_ (ModuleCat.{w} k)) e z' =
          (TopPair.ofSubset S).singularCohomologyπ (𝟙_ (ModuleCat.{w} k)) k
            (𝟙_ (ModuleCat.{w} k)) e z :=
    ⟨_, ConcreteCategory.congr_hom
      (TopPair.singularCohomologyMap_ofSubsetMap_id_comp_singularCohomologyπ
        (fun _ hx ↦ hS hx) e) z⟩
  induction hx with
  | single ha =>
    obtain ⟨z, rfl⟩ := TopPair.exists_singularCohomologyπ_eq_of_singularCohomologyMap_eq_zero
      (TopPair.ofSubset _) ha
    exact restrict (iUnion_subset fun i ↦ by rw [Fin.fin_one_eq_zero i]) z
  | @cup m U p q d h a ha y hy ih =>
    obtain ⟨za, rfl⟩ := TopPair.exists_singularCohomologyπ_eq_of_singularCohomologyMap_eq_zero
      (TopPair.ofSubset (U 0)) ha
    obtain ⟨zy, rfl⟩ := ih fun i ↦ hU i.succ
    let V : Set X := ⋃ i : Fin m, U i.succ
    have hU0 : IsOpen ((↑) ⁻¹' U 0 : Set ↥(U 0 ∪ V)) :=
      (hU 0).preimage continuous_subtypeVal
    have hV : IsOpen ((↑) ⁻¹' V : Set ↥(U 0 ∪ V)) :=
      (isOpen_iUnion fun i : Fin m ↦ hU i.succ).preimage continuous_subtypeVal
    rw [← TopCat.singularCohomologyπ_singularRelativeCup (X := X) k (λ_ _).inv
      (λ_ _).hom (U 0) V hU0 hV p q d h za zy]
    refine restrict (iUnion_subset fun i ↦ ?_) _
    induction i using Fin.cases with
    | zero => exact subset_union_left
    | succ i => exact (subset_iUnion (fun j : Fin m ↦ U j.succ) i).trans subset_union_right

/-- **Finite open-cover vanishing.** If `U : Fin m → Set X` is an open cover of `X`
(`⋃ i, U i = Set.univ`) and `x ∈ H^d(X; k)` satisfies `IsOpenCoverRestrictedCupProduct X k m U x`,
then `x = 0`. -/
theorem eq_zero_of_iUnion_eq_univ {m : ℕ} {U : Fin m → Set X} {d : ℕ}
    {x : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) d}
    (hx : IsOpenCoverRestrictedCupProduct X k m U x)
    (hU : ∀ i, IsOpen (U i)) (hcover : ⋃ i, U i = Set.univ) : x = 0 := by
  have hex := hx.exists_singularCohomologyπ_eq hU
  rw [hcover] at hex
  obtain ⟨z, hz⟩ := hex
  rw [← hz]
  exact (ConcreteCategory.congr_hom (TopPair.singularCohomologyπ_ofSubset_univ X d) z).trans rfl

end IsOpenCoverRestrictedCupProduct

end OpenCoverNilpotency

end TauCeti

namespace TopCat

section FiniteOpenCoverTheorems

attribute [local instance high] ModuleCat.hasColimitsOfShape

variable {X : TopCat.{w}} {k : Type w} [CommRing k]

private lemma isOpenCoverRestrictedCupProduct_single_eqToHom {U : Fin 1 → Set X} {p q : ℕ}
    (hpq : p = q) {a : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p}
    (ha : TopCat.singularCohomologyMap (TopPair.ofSubset (U 0)).map p a = 0) :
    TauCeti.IsOpenCoverRestrictedCupProduct X k 1 U
      ((eqToHom (congrArg (X.singularCohomology _ k _) hpq) :
        X.singularCohomology _ k _ p ⟶ X.singularCohomology _ k _ q) a) := by
  subst hpq
  rw [eqToHom_refl, ModuleCat.id_apply]
  exact .single ha

/-- For `m + 1 ≥ 1`, if each `α i ∈ H^{p i}(X; k)` restricts to `0` on `U i`, then
`X.singularCupProd k (m + 1) p α` satisfies `TauCeti.IsOpenCoverRestrictedCupProduct`. -/
theorem isOpenCoverRestrictedCupProduct_singularCupProd :
    ∀ (m : ℕ) {U : Fin (m + 1) → Set X} (p : Fin (m + 1) → ℕ)
      {α : (i : Fin (m + 1)) →
        X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (p i)},
      (∀ i, TopCat.singularCohomologyMap (TopPair.ofSubset (U i)).map (p i) (α i) = 0) →
      TauCeti.IsOpenCoverRestrictedCupProduct X k (m + 1) U (X.singularCupProd k (m + 1) p α)
  | 0, _, p, α, hα => by
    have h1 : X.singularCupProd k 1 p α =
        X.singularCup k (λ_ (𝟙_ (ModuleCat.{w} k))).inv (λ_ (𝟙_ (ModuleCat.{w} k))).hom
          (p 0) 0 (∑ i : Fin 1, p i) ((add_zero (p 0)).trans (Fin.sum_univ_one p).symm) (α 0)
          (X.singularCohomologyOne k) := rfl
    rw [h1, X.singularCup_singularCohomologyOne_right k]
    exact isOpenCoverRestrictedCupProduct_single_eqToHom (Fin.sum_univ_one p).symm (hα 0)
  | m + 1, _, p, _, hα =>
    .cup (Fin.sum_univ_succ p).symm (hα 0)
      (isOpenCoverRestrictedCupProduct_singularCupProd m (fun i ↦ p i.succ) (fun i ↦ hα i.succ))

/-- **Relative lifting of finite iterated cup products.** For `m + 1` open subsets `U i ⊆ X` and
classes `α i ∈ H^{p i}(X; k)` (`p i ≥ 0`) with `α i|_{U i} = 0`, the iterated cup product
`X.singularCupProd k (m + 1) p α` lifts to `H^{∑ i, p i}(X, ⋃ i, U i; k)`. -/
theorem exists_singularCohomologyπ_eq_singularCupProd_of_restrict_eq_zero
    {m : ℕ} {U : Fin (m + 1) → Set X} (hU : ∀ i, IsOpen (U i)) (p : Fin (m + 1) → ℕ)
    {α : (i : Fin (m + 1)) →
      X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (p i)}
    (hα : ∀ i, TopCat.singularCohomologyMap (TopPair.ofSubset (U i)).map (p i) (α i) = 0) :
    ∃ z : (TopPair.ofSubset (⋃ i, U i)).singularCohomology (𝟙_ (ModuleCat.{w} k)) k
        (𝟙_ (ModuleCat.{w} k)) (∑ i, p i),
      (TopPair.ofSubset (⋃ i, U i)).singularCohomologyπ (𝟙_ (ModuleCat.{w} k)) k
        (𝟙_ (ModuleCat.{w} k)) (∑ i, p i) z = X.singularCupProd k (m + 1) p α :=
  (isOpenCoverRestrictedCupProduct_singularCupProd m p hα).exists_singularCohomologyπ_eq hU

/-- **Finite open-cover vanishing for `TopCat.singularCupProd`.** If `U : Fin (m + 1) → Set X` is an
open cover of `X` (`⋃ i, U i = Set.univ`) and each `α i ∈ H^{p i}(X; k)` (`p i ≥ 0`) restricts to
`0` on `U i`, then `X.singularCupProd k (m + 1) p α = 0`. -/
theorem singularCupProd_eq_zero_of_open_cover_restrict_eq_zero
    {m : ℕ} {U : Fin (m + 1) → Set X} (hU : ∀ i, IsOpen (U i)) (hcover : ⋃ i, U i = Set.univ)
    (p : Fin (m + 1) → ℕ)
    {α : (i : Fin (m + 1)) →
      X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (p i)}
    (hα : ∀ i, TopCat.singularCohomologyMap (TopPair.ofSubset (U i)).map (p i) (α i) = 0) :
    X.singularCupProd k (m + 1) p α = 0 :=
  (isOpenCoverRestrictedCupProduct_singularCupProd m p hα).eq_zero_of_iUnion_eq_univ hU hcover

private lemma isOpenCoverRestrictedCupProduct_singularCupPow_succ :
    ∀ (m : ℕ) {U : Fin (m + 1) → Set X} {p : ℕ}
      {α : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p},
      (∀ i, TopCat.singularCohomologyMap (TopPair.ofSubset (U i)).map p α = 0) →
      TauCeti.IsOpenCoverRestrictedCupProduct X k (m + 1) U (X.singularCupPow k α (m + 1))
  | 0, _, p, α, hα => by
    rw [X.singularCupPow_one k α]
    exact isOpenCoverRestrictedCupProduct_single_eqToHom (mul_one p).symm (hα 0)
  | m + 1, _, p, _, hα =>
    .cup (Nat.add_comm p (p * (m + 1))) (hα 0)
      (isOpenCoverRestrictedCupProduct_singularCupPow_succ m fun i ↦ hα i.succ)

/-- **Relative lifting of `(m + 1)`-fold cup powers.** If `U : Fin (m + 1) → Set X` are open in `X`
and `α ∈ H^p(X; k)` (`p ≥ 0`) restricts to `0` on every `U i`, then `X.singularCupPow k α (m + 1)`
lifts to `H^{p * (m + 1)}(X, ⋃ i, U i; k)`. -/
theorem exists_singularCohomologyπ_eq_singularCupPow_succ_of_restrict_eq_zero
    {m : ℕ} {U : Fin (m + 1) → Set X} (hU : ∀ i, IsOpen (U i)) {p : ℕ}
    {α : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p}
    (hα : ∀ i, TopCat.singularCohomologyMap (TopPair.ofSubset (U i)).map p α = 0) :
    ∃ z : (TopPair.ofSubset (⋃ i, U i)).singularCohomology (𝟙_ (ModuleCat.{w} k)) k
        (𝟙_ (ModuleCat.{w} k)) (p * (m + 1)),
      (TopPair.ofSubset (⋃ i, U i)).singularCohomologyπ (𝟙_ (ModuleCat.{w} k)) k
        (𝟙_ (ModuleCat.{w} k)) (p * (m + 1)) z = X.singularCupPow k α (m + 1) :=
  (isOpenCoverRestrictedCupProduct_singularCupPow_succ m hα).exists_singularCohomologyπ_eq hU

/-- **Open-cover cup-power nilpotency.** If `U : Fin (m + 1) → Set X` is an `(m + 1)`-element open
cover of `X` (`⋃ i, U i = Set.univ`) and `α ∈ H^p(X; k)` (`p ≥ 0`) restricts to `0` on every `U i`,
then its `(m + 1)`-fold cup power vanishes: `X.singularCupPow k α (m + 1) = 0`. -/
theorem singularCupPow_succ_eq_zero_of_open_cover_restrict_eq_zero
    {m : ℕ} {U : Fin (m + 1) → Set X} (hU : ∀ i, IsOpen (U i)) (hcover : ⋃ i, U i = Set.univ)
    {p : ℕ} {α : X.singularCohomology (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) p}
    (hα : ∀ i, TopCat.singularCohomologyMap (TopPair.ofSubset (U i)).map p α = 0) :
    X.singularCupPow k α (m + 1) = 0 :=
  (isOpenCoverRestrictedCupProduct_singularCupPow_succ m hα).eq_zero_of_iUnion_eq_univ hU hcover

end FiniteOpenCoverTheorems

end TopCat

namespace TauCeti

/-! ### Dimensional and gap-degree upper bounds on Lusternik–Schnirelmann cup length -/

section CupLengthBounds

attribute [local instance high] ModuleCat.hasColimitsOfShape

/-- If every positive-degree cohomology group `H^e(X; k)` with `0 < e < r` vanishes, then every
nonzero `n`-fold positive-degree cup product `x ∈ H^d(X; k)` has total degree `r * n ≤ d`. -/
theorem IsPositiveDegreeCupProduct.mul_le_degree {X : Type u} [TopologicalSpace X]
    {k : Type u} [CommRing k] {r n d : ℕ}
    (hgap : ∀ e, 0 < e → e < r →
      IsZero ((TopCat.of X).singularCohomology (𝟙_ (ModuleCat.{u} k)) k (𝟙_ (ModuleCat.{u} k)) e))
    {x : (TopCat.of X).singularCohomology (𝟙_ (ModuleCat.{u} k)) k (𝟙_ (ModuleCat.{u} k)) d}
    (hx : IsPositiveDegreeCupProduct X k n x) (hx0 : x ≠ 0) :
    r * n ≤ d := by
  induction hx with
  | @single p hp a =>
    rw [mul_one]
    by_contra! hlt
    have hz := hgap p (Nat.pos_of_ne_zero hp) hlt
    exact hx0 (@Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero hz) a 0)
  | @cup n p q d hp h a y hy ih =>
    have ha0 : a ≠ 0 := fun ha ↦ hx0 (by rw [ha, map_zero, LinearMap.zero_apply])
    have hy0 : y ≠ 0 := fun hy' ↦ hx0 (by rw [hy', map_zero])
    have hp_ge : r ≤ p := by
      by_contra! hlt
      have hz := hgap p (Nat.pos_of_ne_zero hp) hlt
      exact ha0 (@Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero hz) a 0)
    have hq_ge : r * n ≤ q := ih hy0
    rw [Nat.mul_succ]
    omega

/-- **Gap-degree quotient bound on cup length.** If `0 < r`, `H^d(X; k) = 0` for `0 < d < r`, and
`H^d(X; k) = 0` for `d > N`, then `lsCupLength X k ≤ (N / r : ℕ)`. -/
theorem lsCupLength_le_div_of_isZero_singularCohomology {X : Type u} [TopologicalSpace X]
    {k : Type u} [CommRing k] {r N : ℕ} (hr : 0 < r)
    (hgap : ∀ d, 0 < d → d < r →
      IsZero ((TopCat.of X).singularCohomology (𝟙_ (ModuleCat.{u} k)) k (𝟙_ (ModuleCat.{u} k)) d))
    (hvan : ∀ d > N,
      IsZero ((TopCat.of X).singularCohomology (𝟙_ (ModuleCat.{u} k)) k
        (𝟙_ (ModuleCat.{u} k)) d)) :
    lsCupLength X k ≤ (N / r : ℕ) := by
  refine lsCupLength_le_iff.mpr fun n d x hx hx0 ↦ ?_
  have hrn : r * n ≤ d := hx.mul_le_degree hgap hx0
  have hdN : d ≤ N := by
    by_contra! hgt
    have hz := hvan d hgt
    exact hx0 (@Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero hz) x 0)
  have hn : n ≤ N / r := (Nat.le_div_iff_mul_le hr).mpr (by rw [mul_comm]; exact hrn.trans hdN)
  exact_mod_cast hn

/-- **Gap-degree multiplicative bound on cup length.** If `0 < r`, `H^d(X; k) = 0` for `0 < d < r`,
and `H^d(X; k) = 0` for `d > N`, then `(r : ℕ∞) * lsCupLength X k ≤ N`. -/
theorem mul_lsCupLength_le_of_isZero_singularCohomology {X : Type u} [TopologicalSpace X]
    {k : Type u} [CommRing k] {r N : ℕ} (hr : 0 < r)
    (hgap : ∀ d, 0 < d → d < r →
      IsZero ((TopCat.of X).singularCohomology (𝟙_ (ModuleCat.{u} k)) k (𝟙_ (ModuleCat.{u} k)) d))
    (hvan : ∀ d > N,
      IsZero ((TopCat.of X).singularCohomology (𝟙_ (ModuleCat.{u} k)) k
        (𝟙_ (ModuleCat.{u} k)) d)) :
    (r : ℕ∞) * lsCupLength X k ≤ N := by
  have hle := lsCupLength_le_div_of_isZero_singularCohomology hr hgap hvan
  calc (r : ℕ∞) * lsCupLength X k ≤ (r : ℕ∞) * (N / r : ℕ) := by gcongr
    _ = ((r * (N / r) : ℕ) : ℕ∞) := by norm_cast
    _ ≤ N := by exact_mod_cast Nat.mul_div_le N r

/-- **Cup-length upper bound for compact topological manifolds (hereditary coefficients).** For any
compact Hausdorff space `M` modelled on a real normed space `E` of finite dimension `n` over a
commutative ring `k` of global projective dimension at most `1`, `lsCupLength M k ≤ n`. -/
theorem lsCupLength_le_of_compactSpace_manifold {k : Type w} [CommRing k]
    [∀ V : ModuleCat.{w} k, HasProjectiveDimensionLE V 1]
    {M E : Type w} [TopologicalSpace M] [T2Space M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [CompactSpace M]
    {n : ℕ} (hn : finrank ℝ E = n) :
    lsCupLength M k ≤ n := by
  have : Module.Projective k (𝟙_ (ModuleCat.{w} k)) := inferInstanceAs (Module.Projective k k)
  exact lsCupLength_le_of_subsingleton fun d hd ↦
    ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_compactSpace (M := M)
      (𝟙_ (ModuleCat.{w} k)) (𝟙_ (ModuleCat.{w} k)) hn hd)

/-- **Cup-length upper bound for compact topological manifolds over a principal ideal domain.**
For any compact Hausdorff topological `n`-manifold `M` modelled on `E` (`finrank ℝ E = n`) and any
principal ideal domain `k`, `lsCupLength M k ≤ n`. -/
theorem lsCupLength_le_of_compactSpace_manifold_of_isPrincipalIdealRing
    {k : Type w} [CommRing k] [NoZeroDivisors k] [IsPrincipalIdealRing k]
    {M E : Type w} [TopologicalSpace M] [T2Space M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [CompactSpace M]
    {n : ℕ} (hn : finrank ℝ E = n) :
    lsCupLength M k ≤ n :=
  lsCupLength_le_of_compactSpace_manifold hn

end CupLengthBounds

/-! ### Cohomological mapping degree on spheres -/

section SphereDegreeCohomology

variable {k : Type w} [CommRing k]

/-- **Cohomological action of sphere self-maps.** For any continuous self-map
`f : C(TopCat.sphere (n + 1), TopCat.sphere (n + 1))` and any `k`-module `M`, the induced pullback
`f^*` on `H^{n+1}(S^{n+1}; k, M)` acts as scalar multiplication by `TauCeti.sphereDegree k f`. -/
theorem singularCohomologyMap_topCatSphere (M : ModuleCat.{w} k) {n : ℕ}
    (f : C(TopCat.sphere.{w} (n + 1), TopCat.sphere.{w} (n + 1)))
    (α : (TopCat.sphere.{w} (n + 1)).singularCohomology (ModuleCat.of k k) k M (n + 1)) :
    TopCat.singularCohomologyMap (TopCat.ofHom f) (n + 1) α =
      sphereDegree k f • α := by
  apply (singularCohomologyTopCatSphereEquiv k M n).injective
  rw [map_smul, singularCohomologyTopCatSphereEquiv_apply,
    singularCohomologyTopCatSphereEquiv_apply, TopCat.singularKronecker_naturality,
    ModuleCat.comp_apply, singularHomologyFunctor_map_topCatSphereGenerator, map_smul]

/-- **Cohomological mapping degree on the dual fundamental generator.** On `TopCat.sphere (n + 1)`,
pullback along `f` sends `singularCohomologyTopCatSphereGenerator k n` to
`sphereDegree k f • singularCohomologyTopCatSphereGenerator k n`. -/
@[simp, grind =]
theorem singularCohomologyMap_topCatSphereGenerator {n : ℕ}
    (f : C(TopCat.sphere.{w} (n + 1), TopCat.sphere.{w} (n + 1))) :
    TopCat.singularCohomologyMap (TopCat.ofHom f) (n + 1)
        (singularCohomologyTopCatSphereGenerator k n) =
      sphereDegree k f • singularCohomologyTopCatSphereGenerator k n :=
  singularCohomologyMap_topCatSphere (𝟙_ (ModuleCat.{w} k)) f
    (singularCohomologyTopCatSphereGenerator k n)

/-- **Unit characterization of cohomological bijectivity on spheres.** For any continuous self-map
`f` of `TopCat.sphere (n + 1)` over a commutative ring `k`, the induced map on top cohomology
`H^{n+1}(S^{n+1}; k)` is bijective if and only if `sphereDegree k f` is a unit in `k`. -/
theorem bijective_singularCohomologyMap_topCatSphere_iff {n : ℕ}
    (f : C(TopCat.sphere.{w} (n + 1), TopCat.sphere.{w} (n + 1))) :
    Function.Bijective (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k)
        (M := 𝟙_ (ModuleCat.{w} k)) (TopCat.ofHom f) (n + 1)) ↔
      IsUnit (sphereDegree k f) := by
  let e := singularCohomologyTopCatSphereEquiv k (𝟙_ (ModuleCat.{w} k)) n
  let g := TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} k)) (k := k)
    (M := 𝟙_ (ModuleCat.{w} k)) (TopCat.ofHom f) (n + 1)
  have hcomp : ((e : _ → k) ∘ g) ∘ (e.symm : k → _) = (fun x : k ↦ sphereDegree k f * x) := by
    ext x
    change e (TopCat.singularCohomologyMap (TopCat.ofHom f) (n + 1) (e.symm x)) =
      sphereDegree k f * x
    rw [singularCohomologyMap_topCatSphere (𝟙_ (ModuleCat.{w} k)) f (e.symm x),
      map_smul, e.apply_symm_apply, smul_eq_mul]
  have hbij : Function.Bijective g ↔ Function.Bijective (fun x : k ↦ sphereDegree k f * x) := by
    rw [← hcomp, (Function.Bijective.of_comp_iff' e.bijective g).symm,
      (e.symm.bijective.of_comp_iff ((e : _ → k) ∘ g)).symm]
  rw [hbij]
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨u, hu⟩ := h.2 1
    exact ⟨⟨sphereDegree k f, u, hu, ( mul_comm u (sphereDegree k f) ).trans hu⟩, rfl⟩
  · rintro ⟨u, hu⟩
    rw [← hu]
    exact u.mulLeft_bijective

/-- **Antipodal action on top sphere cohomology.** The antipodal morphism `diskBoundaryNeg (n + 2)`
on `TopCat.sphere (n + 1) = TopCat.diskBoundary (n + 2)` acts on `H^{n+1}(S^{n+1}; k, M)` as
multiplication by `(-1) ^ (n + 2)`. -/
@[simp, grind =]
theorem singularCohomologyMap_diskBoundaryNeg (M : ModuleCat.{w} k) (n : ℕ)
    (α : (TopCat.sphere.{w} (n + 1)).singularCohomology (ModuleCat.of k k) k M (n + 1)) :
    TopCat.singularCohomologyMap (diskBoundaryNeg.{w} (n + 2) :
        TopCat.sphere.{w} (n + 1) ⟶ TopCat.sphere.{w} (n + 1)) (n + 1) α =
      (-1 : k) ^ (n + 2) • α :=
  (singularCohomologyMap_topCatSphere M (n := n) (diskBoundaryNeg.{w} (n + 2)).hom α).trans
    (by rw [sphereDegree_diskBoundaryNeg])

variable (k) in
/-- Antipodal action on the dual fundamental generator
`singularCohomologyTopCatSphereGenerator k n`. -/
theorem singularCohomologyMap_diskBoundaryNeg_generator (n : ℕ) :
    TopCat.singularCohomologyMap (diskBoundaryNeg.{w} (n + 2) :
        TopCat.sphere.{w} (n + 1) ⟶ TopCat.sphere.{w} (n + 1)) (n + 1)
        (singularCohomologyTopCatSphereGenerator k n) =
      (-1 : k) ^ (n + 2) • singularCohomologyTopCatSphereGenerator k n :=
  singularCohomologyMap_diskBoundaryNeg (𝟙_ (ModuleCat.{w} k)) n
    (singularCohomologyTopCatSphereGenerator k n)

end SphereDegreeCohomology

/-! ### Non-vacuity and sharpness witnesses: two-torus vs. two-sphere -/

section Witnesses

attribute [local instance high] ModuleCat.hasColimitsOfShape

/-- Over any commutative ring `k`, the singular cohomology of the two-torus
`TopCat.sphere 1 ⊗ TopCat.sphere 1` vanishes in every degree `d > 2`. -/
theorem isZero_singularCohomology_sphere_one_prod_sphere_one_of_gt_two
    (k : Type w) [CommRing k] {d : ℕ} (hd : 2 < d) :
    IsZero ((TopCat.sphere.{w} 1 ⊗ TopCat.sphere.{w} 1).singularCohomology
      (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) d) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = (n + 1) + (0 + 1) := ⟨d - 2, by omega⟩
  have hn1 : (n + 1) + 1 ≠ 1 := by omega
  have hn2 : n + 1 ≠ 1 := by omega
  let x₀ : TopCat.sphere.{w} (0 + 1) := ULift.up ⟨EuclideanSpace.single 0 1, by simp⟩
  let e := TopCat.singularCohomologySphereProdSlantEquiv (k := k) (𝟙_ (ModuleCat.{w} k))
    (TopCat.sphere.{w} 1) x₀ (n + 1)
  have hz1 : IsZero ((TopCat.sphere.{w} 1).singularCohomology (𝟙_ (ModuleCat.{w} k)) k
      (𝟙_ (ModuleCat.{w} k)) ((n + 1) + (0 + 1))) :=
    isZero_singularCohomology_topCatSphere_of_ne k (𝟙_ (ModuleCat.{w} k)) 1 (n + 1) hn1
  have hz2 : IsZero ((TopCat.sphere.{w} 1).singularCohomology (𝟙_ (ModuleCat.{w} k)) k
      (𝟙_ (ModuleCat.{w} k)) (n + 1)) :=
    isZero_singularCohomology_topCatSphere_of_ne k (𝟙_ (ModuleCat.{w} k)) 1 n hn2
  have : Subsingleton ((TopCat.sphere.{w} 1).singularCohomology (𝟙_ (ModuleCat.{w} k)) k
      (𝟙_ (ModuleCat.{w} k)) ((n + 1) + (0 + 1))) := ModuleCat.subsingleton_of_isZero hz1
  have : Subsingleton ((TopCat.sphere.{w} 1).singularCohomology (𝟙_ (ModuleCat.{w} k)) k
      (𝟙_ (ModuleCat.{w} k)) (n + 1)) := ModuleCat.subsingleton_of_isZero hz2
  have : Subsingleton ((TopCat.sphere.{w} 1 ⊗ TopCat.sphere.{w} 1).singularCohomology
      (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) ((n + 1) + (0 + 1))) :=
    e.injective.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

private def piTwoCircleHomeomorphProdTopCatSphere :
    (Fin 2 → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ≃ₜ
      TopCat.sphere.{0} 1 × TopCat.sphere.{0} 1 :=
  Homeomorph.finTwoArrow.trans (Homeomorph.ulift.symm.prodCongr Homeomorph.ulift.symm)

/-- **Exact integral cup length of `TopCat.sphere 1 × TopCat.sphere 1`.** Combining cross-product
Kronecker detection (`natCast_le_lsCupLength_pi_sphere`) with `H^d(S^1 × S^1; ℤ) = 0` for `d > 2`
yields `lsCupLength (TopCat.sphere 1 × TopCat.sphere 1) ℤ = 2`. -/
theorem lsCupLength_prod_topCatSphere_one_int :
    lsCupLength (TopCat.sphere.{0} 1 × TopCat.sphere.{0} 1) ℤ = 2 := by
  have hge : (2 : ℕ∞) ≤ lsCupLength (Fin 2 → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ℤ :=
    natCast_le_lsCupLength_pi_sphere (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2))
      (fun _ ↦ by simp) ℤ
  rw [piTwoCircleHomeomorphProdTopCatSphere.toHomotopyEquiv.lsCupLength_eq] at hge
  exact le_antisymm
    (lsCupLength_le_of_subsingleton fun _ hd ↦
      ModuleCat.subsingleton_of_isZero
        (isZero_singularCohomology_sphere_one_prod_sphere_one_of_gt_two ℤ hd))
    hge

/-- **Exact integral cup length of the two-torus `Fin 2 → S^1`.** The Cartesian product of two
Euclidean unit circles has integral Lusternik–Schnirelmann cup length `2`. -/
theorem lsCupLength_pi_two_circle_int :
    lsCupLength (Fin 2 → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ℤ = 2 :=
  piTwoCircleHomeomorphProdTopCatSphere.toHomotopyEquiv.lsCupLength_eq.trans
    lsCupLength_prod_topCatSphere_one_int

/-- **Contrast witness on `S^2`:** the integral Lusternik–Schnirelmann cup length of the Euclidean
`2`-sphere in `ℝ^3` is `1` (strictly less than `lsCupLength (S^1 × S^1) ℤ = 2`, attaining the
gap-degree bound `⌊2 / 2⌋ = 1`). -/
theorem lsCupLength_two_sphere_int :
    lsCupLength (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℤ = 1 :=
  lsCupLength_sphere (by simp) ℤ

private lemma exists_singularCupPow_two_ne_zero_prod_topCatSphere_two_of_two_ne_zero
    (k : Type w) [CommRing k] (h2 : (2 : k) ≠ 0) :
    ∃ α : (TopCat.sphere.{w} 2 ⊗ TopCat.sphere.{w} 2).singularCohomology
        (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 2,
      (TopCat.sphere.{w} 2 ⊗ TopCat.sphere.{w} 2).singularCupPow k α 2 ≠ 0 := by
  let S2 := TopCat.sphere.{w} 2
  let θ := singularCohomologyTopCatSphereGenerator k 1
  let γ := singularHomologyTopCatSphereGenerator k 1
  let pr₁ := CartesianMonoidalCategory.fst S2 S2
  let pr₂ := CartesianMonoidalCategory.snd S2 S2
  let a := TopCat.singularCohomologyMap (k := k) pr₁ 2 θ
  let b := TopCat.singularCohomologyMap (k := k) pr₂ 2 θ
  refine ⟨a + b, fun h0 ↦ ?_⟩
  have hsq_sphere : S2.singularCup k (λ_ _).inv (λ_ _).hom 2 2 4 rfl θ θ = 0 := by
    have hz := isZero_singularCohomology_topCatSphere_of_ne k (𝟙_ (ModuleCat.{w} k)) 2 3
      (by omega)
    exact @Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero hz) _ 0
  have ha2 : (S2 ⊗ S2).singularCup k (λ_ _).inv (λ_ _).hom 2 2 4 rfl a a = 0 := by
    rw [TopCat.singularCup_naturality, hsq_sphere, map_zero]
  have hb2 : (S2 ⊗ S2).singularCup k (λ_ _).inv (λ_ _).hom 2 2 4 rfl b b = 0 := by
    rw [TopCat.singularCup_naturality, hsq_sphere, map_zero]
  have hμ_comm : (β_ (𝟙_ (ModuleCat.{w} k)) (𝟙_ (ModuleCat.{w} k))).hom ≫
      (λ_ (𝟙_ (ModuleCat.{w} k))).hom = (λ_ (𝟙_ (ModuleCat.{w} k))).hom := by
    refine ModuleCat.MonoidalCategory.tensor_ext fun x y ↦ ?_
    rw [ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.MonoidalCategory.braiding_hom_apply,
      ModuleCat.MonoidalCategory.leftUnitor_hom_apply,
      ModuleCat.MonoidalCategory.leftUnitor_hom_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  have hcomm : (S2 ⊗ S2).singularCup k (λ_ _).inv (λ_ _).hom 2 2 4 rfl b a =
      (S2 ⊗ S2).singularCup k (λ_ _).inv (λ_ _).hom 2 2 4 rfl a b := by
    simpa using (S2 ⊗ S2).singularCup_gradedComm_tensorUnit k hμ_comm (h := (rfl : 2 + 2 = 4)) a b
  have hpow : (S2 ⊗ S2).singularCupPow k (a + b) 2 =
      (2 : k) • (S2 ⊗ S2).singularCup k (λ_ _).inv (λ_ _).hom 2 2 4 rfl a b := by
    have hstep : (S2 ⊗ S2).singularCupPow k (a + b) 2 =
        (S2 ⊗ S2).singularCup k (λ_ _).inv (λ_ _).hom 2 2 4 rfl (a + b) (a + b) := by
      rw [TopCat.singularCupPow_succ, TopCat.singularCupPow_one]
      rfl
    rw [hstep, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ha2, hb2, zero_add,
      add_zero, hcomm, two_smul]
  rw [hpow] at h0
  let z := ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} k) 4).map
    (λ_ (𝟙_ (ModuleCat.{w} k))).hom).app (S2 ⊗ S2)
    (TopCat.singularHomologyCross S2 S2 (𝟙_ (ModuleCat.{w} k)) (𝟙_ (ModuleCat.{w} k)) 2 2 4 rfl
      (γ ⊗ₜ γ))
  have hz := TopCat.singularKronecker_singularCup_fst_snd_singularHomologyCross
    (k := k) (X := S2) (Y := S2) (p := 2) (q := 2) (n := 4) rfl θ θ γ γ
  rw [singularKronecker_singularCohomologyTopCatSphereGenerator, mul_one] at hz
  rw [two_smul] at h0
  let ab := (S2 ⊗ S2).singularCup k (λ_ _).inv (λ_ _).hom 2 2 4 rfl a b
  have hev := ConcreteCategory.congr_hom (congrArg ((S2 ⊗ S2).singularKronecker k 4) h0) z
  rw [map_add, map_zero] at hev
  have hev' : (ConcreteCategory.hom ((S2 ⊗ S2).singularKronecker k 4 ab) z +
      ConcreteCategory.hom ((S2 ⊗ S2).singularKronecker k 4 ab) z : k) = 0 := hev
  rw [hz, one_add_one_eq_two] at hev'
  exact h2 hev'

/-- Positive non-vacuity witness for `TopCat.singularCupPow` in positive degree over `ℤ`: on
`S^2 × S^2`, there exists `α ∈ H^2(S^2 × S^2; ℤ)` with `singularCupPow ℤ α 2 ≠ 0`. -/
theorem exists_singularCupPow_two_ne_zero_prod_topCatSphere_two :
    ∃ α : (TopCat.sphere.{0} 2 ⊗ TopCat.sphere.{0} 2).singularCohomology
        (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 2,
      (TopCat.sphere.{0} 2 ⊗ TopCat.sphere.{0} 2).singularCupPow ℤ α 2 ≠ 0 :=
  exists_singularCupPow_two_ne_zero_prod_topCatSphere_two_of_two_ne_zero ℤ (by decide)

/-- Negative witness for `TopCat.singularCupPow`: on any sphere `TopCat.sphere (n + 1)`, every
class `α ∈ H^{n+1}(S^{n+1}; k)` has vanishing cup square `singularCupPow k α 2 = 0`. -/
theorem singularCupPow_two_eq_zero_topCatSphere (k : Type w) [CommRing k] (n : ℕ)
    (α : (TopCat.sphere.{w} (n + 1)).singularCohomology
      (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) (n + 1)) :
    (TopCat.sphere.{w} (n + 1)).singularCupPow k α 2 = 0 := by
  have hz := isZero_singularCohomology_topCatSphere_of_ne k (𝟙_ (ModuleCat.{w} k)) (n + 1)
    (n + 1 + n) (by omega)
  have hdeg : (n + 1) * 2 = (n + 1 + n) + 1 := by omega
  rw [← hdeg] at hz
  exact @Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero hz) _ 0

private lemma exists_isOpenCoverRestrictedCupProduct_of_nontrivial (k : Type w) [CommRing k]
    [Nontrivial k] :
    ∃ (U : Fin 1 → Set (TopCat.sphere.{w} 1))
      (x : (TopCat.sphere.{w} 1).singularCohomology
        (𝟙_ (ModuleCat.{w} k)) k (𝟙_ (ModuleCat.{w} k)) 1),
      (∀ i, IsOpen (U i)) ∧ x ≠ 0 ∧
        IsOpenCoverRestrictedCupProduct (TopCat.sphere.{w} 1) k 1 U x := by
  let hS := diskBoundaryHomeomorph.{w} 2
  let q : sphere (0 : EuclideanSpace ℝ (ULift.{w} (Fin 2))) 1 :=
    ⟨EuclideanSpace.single (ULift.up 0) 1, by simp⟩
  let x₀ : TopCat.sphere.{w} 1 := hS.symm q
  let θ := singularCohomologyTopCatSphereGenerator k 0
  have hopen : IsOpen ({x₀}ᶜ : Set (TopCat.sphere.{w} 1)) := by
    have hpre : ({x₀}ᶜ : Set (TopCat.sphere.{w} 1)) = hS ⁻¹' ({q}ᶜ : Set _) := by
      ext y
      exact not_congr hS.toEquiv.eq_symm_apply
    rw [hpre]
    exact isOpen_compl_singleton.preimage hS.continuous
  refine ⟨fun _ ↦ {x₀}ᶜ, θ, fun _ ↦ hopen, ?_, ?_⟩
  · intro h0
    have h1 : ((TopCat.sphere.{w} 1).singularKronecker k 1 θ)
        (singularHomologyTopCatSphereGenerator k 0) = (1 : k) :=
      singularKronecker_singularCohomologyTopCatSphereGenerator k 0
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  · refine .single ?_
    have hnull : (TopPair.ofSubset ({x₀}ᶜ : Set (TopCat.sphere.{w} 1))).map.hom.Nullhomotopic := by
      let Punc : Type w := ↥({q}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (ULift.{w} (Fin 2))) 1))
      let f₁ : C((TopPair.ofSubset ({x₀}ᶜ : Set (TopCat.sphere.{w} 1))).snd, Punc) :=
        ⟨fun y ↦ ⟨hS y.val, fun hq ↦
          y.property ((hS.symm_apply_apply y.val).symm.trans (congrArg hS.symm hq))⟩,
          (hS.continuous.comp continuous_subtypeVal).subtype_mk _⟩
      let hS_inv : C(sphere (0 : EuclideanSpace ℝ (ULift.{w} (Fin 2))) 1, TopCat.sphere.{w} 1) :=
        ⟨fun z ↦ hS.symm z, hS.symm.continuous⟩
      obtain ⟨c, ⟨H⟩⟩ := nullhomotopic_inclusion_sphere_compl_singleton q
      refine ⟨hS_inv c, ⟨?_⟩⟩
      have heq : (TopPair.ofSubset ({x₀}ᶜ : Set (TopCat.sphere.{w} 1))).map.hom =
          (hS_inv.comp (ContinuousMap.subtypeVal ({q}ᶜ : Set _))).comp f₁ :=
        ContinuousMap.ext fun y ↦ (hS.symm_apply_apply y.val).symm
      rw [heq]
      exact ((ContinuousMap.Homotopy.refl hS_inv).comp H).comp (ContinuousMap.Homotopy.refl f₁)
    rw [TopCat.singularCohomologyMap_eq_zero_of_nullhomotopic hnull one_ne_zero]
    rfl

/-- Positive witness for `TauCeti.IsOpenCoverRestrictedCupProduct`: on `TopCat.sphere 1` over `ℤ`,
the generator `θ₁ ∈ H^1(S^1; ℤ)` is nonzero yet restricts to `0` on a punctured circle. -/
theorem exists_isOpenCoverRestrictedCupProduct :
    ∃ (U : Fin 1 → Set (TopCat.sphere.{0} 1))
      (x : (TopCat.sphere.{0} 1).singularCohomology
        (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 1),
      (∀ i, IsOpen (U i)) ∧ x ≠ 0 ∧
        IsOpenCoverRestrictedCupProduct (TopCat.sphere.{0} 1) ℤ 1 U x :=
  exists_isOpenCoverRestrictedCupProduct_of_nontrivial ℤ

/-- Negative (non-tautology) witness for `TauCeti.IsOpenCoverRestrictedCupProduct`: on
`TopCat.sphere 1` over `ℤ`, the generator `θ₁ ∈ H^1(S^1; ℤ)` does not satisfy
`IsOpenCoverRestrictedCupProduct` with respect to `fun _ ↦ Set.univ`. -/
theorem exists_not_isOpenCoverRestrictedCupProduct :
    ∃ (U : Fin 1 → Set (TopCat.sphere.{0} 1))
      (x : (TopCat.sphere.{0} 1).singularCohomology
        (𝟙_ (ModuleCat.{0} ℤ)) ℤ (𝟙_ (ModuleCat.{0} ℤ)) 1),
      (∀ i, IsOpen (U i)) ∧
        ¬ IsOpenCoverRestrictedCupProduct (TopCat.sphere.{0} 1) ℤ 1 U x := by
  refine ⟨fun _ ↦ Set.univ, singularCohomologyTopCatSphereGenerator ℤ 0, fun _ ↦ isOpen_univ,
    fun hx ↦ ?_⟩
  have h0 := hx.eq_zero_of_iUnion_eq_univ (fun _ ↦ isOpen_univ) (iUnion_const Set.univ)
  have h1 := singularKronecker_singularCohomologyTopCatSphereGenerator ℤ 0
  rw [h0, map_zero] at h1
  exact Int.zero_ne_one h1

end Witnesses

end TauCeti
