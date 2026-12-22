module

public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Basic
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.AlgebraicTopology.Singular.BettiNumber
public import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence

import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import TauCeti.AlgebraicTopology.Singular.Kunneth.Basic

/-!
# Field Homology Equivalences and Künneth Betti Numbers

This module develops field-coefficient singular homology equivalences (specializing to rational
homology equivalences at $k = \mathbb{Q}$), preservation of Betti numbers, cohomology dimensions,
and Euler characteristics of finite CW types, the Künneth convolution formula for singular Betti
numbers over a field, and explicit Betti-number evaluations on spheres and complex projective
spaces.

## Main declarations
- `ContinuousMap.IsFieldHomologyEquiv`: predicate asserting that $f : C(X, Y)$ induces an
  isomorphism on singular homology with coefficients in a division ring $k$ in every degree,
  preserving finite-dimensionality, Betti numbers, cohomology dimensions, and Euler characteristics
  of finite CW types.
- `TopCat.finite_singularHomology_prod`: preservation of degreewise finite-dimensional singular
  homology under binary products over a field.
- `TauCeti.bettiNumber_prod_eq_sum_antidiagonal`, `TauCeti.bettiNumber_prod`: Künneth Betti-number
  convolution over a field.
- `TauCeti.bettiNumber_topCatSphere`, `TauCeti.bettiNumber_complexProjectiveSpace`: explicit Betti
  numbers of `TopCat.sphere` and complex projective spaces.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology

/-! ### Field Homology Equivalences and Preservation of Topological Invariants -/

namespace ContinuousMap

section DivisionRing

universe u

variable (k : Type u) [DivisionRing k]
  {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A continuous map $f : X \to Y$ is a $k$-homology equivalence (for a division ring $k$, in
particular a rational homology equivalence when $k = \mathbb{Q}$) if for every $n \in \mathbb{N}$
the induced $k$-linear map $f_* : H_n(X; k) \to H_n(Y; k)$ is an isomorphism. -/
def IsFieldHomologyEquiv (f : C(X, Y)) : Prop :=
  ∀ n : ℕ, IsIso (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).map
    (TopCat.ofHom f))

/-- Definitional expansion of `ContinuousMap.IsFieldHomologyEquiv`. -/
lemma isFieldHomologyEquiv_def (f : C(X, Y)) :
    f.IsFieldHomologyEquiv k = ∀ n : ℕ,
      IsIso (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).map
        (TopCat.ofHom f)) :=
  rfl

/-- Characterization of `ContinuousMap.IsFieldHomologyEquiv` as degreewise isomorphisms on
singular homology with coefficients in `k`. -/
@[simp, grind =]
theorem isFieldHomologyEquiv_iff (f : C(X, Y)) :
    f.IsFieldHomologyEquiv k ↔ ∀ n : ℕ,
      IsIso (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).map
        (TopCat.ofHom f)) :=
  Iff.rfl

variable (X) in
/-- The identity continuous map on $X$ is a $k$-homology equivalence. -/
theorem IsFieldHomologyEquiv.id :
    (ContinuousMap.id X).IsFieldHomologyEquiv k := fun n ↦ by
  rw [TopCat.ofHom_id, CategoryTheory.Functor.map_id]
  infer_instance

variable {k}

/-- $k$-homology equivalences are closed under composition. -/
theorem IsFieldHomologyEquiv.comp {g : C(Y, Z)} {f : C(X, Y)}
    (hg : g.IsFieldHomologyEquiv k) (hf : f.IsFieldHomologyEquiv k) :
    (g.comp f).IsFieldHomologyEquiv k := fun n ↦ by
  have := hg n
  have := hf n
  rw [TopCat.ofHom_comp, CategoryTheory.Functor.map_comp]
  infer_instance

/-- Left cancellation (two-out-of-three) for $k$-homology equivalences: if $g \circ f$ and $g$ are
$k$-homology equivalences, then $f$ is a $k$-homology equivalence. -/
theorem IsFieldHomologyEquiv.of_comp_left {g : C(Y, Z)} {f : C(X, Y)}
    (hgf : (g.comp f).IsFieldHomologyEquiv k) (hg : g.IsFieldHomologyEquiv k) :
    f.IsFieldHomologyEquiv k := fun n ↦ by
  let F := (singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)
  have hcomp : IsIso (F.map (TopCat.ofHom f) ≫ F.map (TopCat.ofHom g)) := by
    rw [← F.map_comp, ← TopCat.ofHom_comp]
    exact hgf n
  have := hg n
  exact IsIso.of_isIso_comp_right (F.map (TopCat.ofHom f)) (F.map (TopCat.ofHom g))

/-- Right cancellation (two-out-of-three) for $k$-homology equivalences: if $g \circ f$ and $f$ are
$k$-homology equivalences, then $g$ is a $k$-homology equivalence. -/
theorem IsFieldHomologyEquiv.of_comp_right {g : C(Y, Z)} {f : C(X, Y)}
    (hgf : (g.comp f).IsFieldHomologyEquiv k) (hf : f.IsFieldHomologyEquiv k) :
    g.IsFieldHomologyEquiv k := fun n ↦ by
  let F := (singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)
  have hcomp : IsIso (F.map (TopCat.ofHom f) ≫ F.map (TopCat.ofHom g)) := by
    rw [← F.map_comp, ← TopCat.ofHom_comp]
    exact hgf n
  have := hf n
  exact IsIso.of_isIso_comp_left (F.map (TopCat.ofHom f)) (F.map (TopCat.ofHom g))

variable (k) in
/-- Every homotopy equivalence is a $k$-homology equivalence. -/
theorem HomotopyEquiv.isFieldHomologyEquiv (e : ContinuousMap.HomotopyEquiv X Y) :
    e.toFun.IsFieldHomologyEquiv k := fun n ↦ by
  rw [← e.singularHomologyIso_hom (ModuleCat.of k k) n]
  infer_instance

variable (k) in
/-- Every weak homotopy equivalence is a $k$-homology equivalence. -/
theorem IsWeakHomotopyEquivalence.isFieldHomologyEquiv {f : C(X, Y)}
    (hf : f.IsWeakHomotopyEquivalence) :
    f.IsFieldHomologyEquiv k := fun n ↦
  hf.isIso_singularHomologyMap (ModuleCat.of k k) n

/-- The $k$-linear isomorphism $H_n(X; k) \simeq_k H_n(Y; k)$ induced in degree $n$ by a
$k$-homology equivalence $f : C(X, Y)$. -/
def IsFieldHomologyEquiv.singularHomologyLinearEquiv {f : C(X, Y)}
    (hf : f.IsFieldHomologyEquiv k) (n : ℕ) :
    (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).obj (TopCat.of X)) ≃ₗ[k]
      (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).obj (TopCat.of Y)) :=
  (@asIso _ _ _ _ _ (hf n)).toLinearEquiv

/-- Evaluation of `hf.singularHomologyLinearEquiv n` agrees with the induced homology map of `f`.
-/
@[simp]
lemma IsFieldHomologyEquiv.singularHomologyLinearEquiv_apply {f : C(X, Y)}
    (hf : f.IsFieldHomologyEquiv k) (n : ℕ)
    (x : ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).obj
      (TopCat.of X)) :
    hf.singularHomologyLinearEquiv n x =
      (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).map
        (TopCat.ofHom f)).hom x :=
  rfl

/-- A $k$-homology equivalence preserves finite-dimensionality of singular homology in every
degree. -/
theorem IsFieldHomologyEquiv.finite_singularHomology_iff {f : C(X, Y)}
    (hf : f.IsFieldHomologyEquiv k) (n : ℕ) :
    Module.Finite k (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).obj
      (TopCat.of X)) ↔
    Module.Finite k (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).obj
      (TopCat.of Y)) :=
  Module.Finite.equiv_iff (hf.singularHomologyLinearEquiv n)

/-- A $k$-homology equivalence preserves singular Betti numbers in every degree:
$b_n(X; k) = b_n(Y; k)$. -/
theorem IsFieldHomologyEquiv.bettiNumber_eq {f : C(X, Y)}
    (hf : f.IsFieldHomologyEquiv k) (n : ℕ) :
    TauCeti.bettiNumber k X n = TauCeti.bettiNumber k Y n := by
  rw [TauCeti.bettiNumber_def, TauCeti.bettiNumber_def]
  exact (hf.singularHomologyLinearEquiv n).finrank_eq

/-- If $f : X \to Y$ is a $k$-homology equivalence between spaces of finite CW type, then $X$ and
$Y$ have the same topological Euler characteristic: $\chi(X) = \chi(Y)$. -/
theorem IsFieldHomologyEquiv.eulerChar_eq {f : C(X, Y)}
    (hf : f.IsFieldHomologyEquiv k) [TauCeti.FiniteCWType X] [TauCeti.FiniteCWType Y] :
    TauCeti.eulerChar X = TauCeti.eulerChar Y := by
  rw [TauCeti.eulerChar_eq_finsum_finrank_singularHomology X k,
    TauCeti.eulerChar_eq_finsum_finrank_singularHomology Y k]
  exact finsum_congr fun n ↦ by rw [(hf.singularHomologyLinearEquiv n).finrank_eq]

end DivisionRing

section FieldCohomology

universe u

variable {k : Type u} [Field k] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Over a field $k$, a $k$-homology equivalence preserves finite-dimensionality of singular
cohomology in every degree. -/
theorem IsFieldHomologyEquiv.finite_singularCohomology_iff {f : C(X, Y)}
    (hf : f.IsFieldHomologyEquiv k) (n : ℕ) :
    Module.Finite k ((TopCat.of X).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) ↔
      Module.Finite k
        ((TopCat.of Y).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) := by
  rw [TopCat.finite_singularCohomology_iff, TopCat.finite_singularCohomology_iff]
  exact hf.finite_singularHomology_iff n

/-- Over a field $k$, a $k$-homology equivalence preserves singular cohomology dimensions, matching
the common Betti number $b_n(X; k) = b_n(Y; k)$. -/
theorem IsFieldHomologyEquiv.finrank_singularCohomology_eq {f : C(X, Y)}
    (hf : f.IsFieldHomologyEquiv k) (n : ℕ) :
    Module.finrank k ((TopCat.of X).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) =
      Module.finrank k
        ((TopCat.of Y).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) := by
  rw [TopCat.finrank_singularCohomology, TopCat.finrank_singularCohomology]
  exact (hf.singularHomologyLinearEquiv n).finrank_eq

end FieldCohomology

section Witnesses

private lemma nontrivial_complexProjectiveSpace {m : ℕ} (hm : 0 < m) :
    Nontrivial (TauCeti.ComplexProjectiveSpace m) := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  let _ : Unique (TauCeti.ComplexProjectiveSpace m) :=
    uniqueOfSubsingleton (Classical.arbitrary _)
  have h2 : Module.finrank ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) 2).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of (TauCeti.ComplexProjectiveSpace m))) = 1 :=
    ((TauCeti.ComplexProjectiveSpace.singularHomologyIso (ModuleCat.of ℚ ℚ)
      (n := m) (i := 1) hm).toLinearEquiv.finrank_eq).trans (Module.finrank_self ℚ)
  have h0 : Module.finrank ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) 2).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of (TauCeti.ComplexProjectiveSpace m))) = 0 := by
    rw [ModuleCat.finrank_singularHomology_of_contractibleSpace]
    simp
  omega

/-- Positive non-vacuity witness: the identity map on $\mathbb{CP}^1$ is a $\mathbb{Q}$-homology
equivalence between nontrivial spaces. -/
theorem exists_isFieldHomologyEquiv_rat :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y) (_ : Nontrivial X)
      (_ : Nontrivial Y) (f : C(X, Y)), f.IsFieldHomologyEquiv ℚ :=
  ⟨TauCeti.ComplexProjectiveSpace 1, TauCeti.ComplexProjectiveSpace 1, inferInstance,
    inferInstance, nontrivial_complexProjectiveSpace (by omega),
    nontrivial_complexProjectiveSpace (by omega),
    ContinuousMap.id _, IsFieldHomologyEquiv.id ℚ _⟩

/-- Negative non-vacuity witness: a constant map $\mathbb{CP}^1 \to \mathbb{CP}^2$ between
nontrivial spaces is not a $\mathbb{Q}$-homology equivalence, since
$b_4(\mathbb{CP}^1; \mathbb{Q}) = 0 \ne 1 = b_4(\mathbb{CP}^2; \mathbb{Q})$. -/
theorem exists_not_isFieldHomologyEquiv_rat :
    ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y) (_ : Nontrivial X)
      (_ : Nontrivial Y) (f : C(X, Y)), ¬f.IsFieldHomologyEquiv ℚ := by
  refine ⟨TauCeti.ComplexProjectiveSpace 1, TauCeti.ComplexProjectiveSpace 2, inferInstance,
    inferInstance, nontrivial_complexProjectiveSpace (by omega),
    nontrivial_complexProjectiveSpace (by omega),
    ContinuousMap.const _ (Classical.arbitrary _), fun hf ↦ ?_⟩
  have hb := hf.bettiNumber_eq 4
  have hb1 : TauCeti.bettiNumber ℚ (TauCeti.ComplexProjectiveSpace 1) 4 = 0 := by
    rw [TauCeti.bettiNumber_def]
    have hzero : Limits.IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) 4).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of (TauCeti.ComplexProjectiveSpace 1))) :=
      TauCeti.ComplexProjectiveSpace.isZero_singularHomology_of_lt (ModuleCat.of ℚ ℚ)
        (n := 1) (k := 4) (by omega)
    have := ModuleCat.subsingleton_of_isZero hzero
    exact Module.finrank_zero_of_subsingleton
  have hb2 : TauCeti.bettiNumber ℚ (TauCeti.ComplexProjectiveSpace 2) 4 = 1 := by
    rw [TauCeti.bettiNumber_def]
    exact ((TauCeti.ComplexProjectiveSpace.singularHomologyIso (ModuleCat.of ℚ ℚ)
      (n := 2) (i := 2) (by omega)).toLinearEquiv.finrank_eq).trans (Module.finrank_self ℚ)
  omega

end Witnesses

end ContinuousMap

/-! ### Künneth Betti Convolution and Explicit Betti Numbers -/

namespace TopCat

section ProdFinite

universe u

variable {k : Type u} [Field k] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

variable (k X Y) in
private def prodSingularHomologyTensorEquiv (n : ℕ) :
    (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).obj
      (TopCat.of (X × Y))) ≃ₗ[k]
    (((singularHomologyFunctor (ModuleCat.{u} k) n).obj
      (ModuleCat.of k k ⊗ ModuleCat.of k k)).obj (TopCat.of X ⊗ TopCat.of Y)) :=
  ((((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).mapIso
      (TopCat.isoOfHomeo (Homeomorph.refl (X × Y)))) ≪≫
    (((singularHomologyFunctor (ModuleCat.{u} k) n).mapIso
      (λ_ (ModuleCat.of k k)).symm).app (TopCat.of X ⊗ TopCat.of Y))).toLinearEquiv

/-- Over a field $k$, if $X$ and $Y$ have degreewise finite-dimensional singular homology, then
$X \times Y$ has degreewise finite-dimensional singular homology. -/
theorem finite_singularHomology_prod
    (hX : ∀ p, Module.Finite k
      (((singularHomologyFunctor (ModuleCat.{u} k) p).obj (ModuleCat.of k k)).obj (TopCat.of X)))
    (hY : ∀ q, Module.Finite k
      (((singularHomologyFunctor (ModuleCat.{u} k) q).obj (ModuleCat.of k k)).obj (TopCat.of Y)))
    (n : ℕ) :
    Module.Finite k (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).obj
      (TopCat.of (X × Y))) :=
  let _ := hX
  let _ := hY
  Module.Finite.equiv (prodSingularHomologyTensorEquiv k X Y n).symm

end ProdFinite

end TopCat

namespace TauCeti

section KunnethBetti

universe u

variable (k : Type u) [Field k] (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]

/-- Künneth formula for singular Betti numbers over a field (antidiagonal form): when $X$ and $Y$
have degreewise finite-dimensional singular homology over $k$,
$b_n(X \times Y; k) = \sum_{p + q = n} b_p(X; k) \, b_q(Y; k)$. -/
theorem bettiNumber_prod_eq_sum_antidiagonal
    (hX : ∀ p, Module.Finite k
      (((singularHomologyFunctor (ModuleCat.{u} k) p).obj (ModuleCat.of k k)).obj (TopCat.of X)))
    (hY : ∀ q, Module.Finite k
      (((singularHomologyFunctor (ModuleCat.{u} k) q).obj (ModuleCat.of k k)).obj (TopCat.of Y)))
    (n : ℕ) :
    bettiNumber k (X × Y) n =
      ∑ pq ∈ Finset.antidiagonal n, bettiNumber k X pq.1 * bettiNumber k Y pq.2 := by
  let _ := hX
  let _ := hY
  rw [bettiNumber_def, (TopCat.prodSingularHomologyTensorEquiv k X Y n).finrank_eq,
    TopCat.finrank_singularHomology_tensor]
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  rw [bettiNumber_def, bettiNumber_def]

/-- Künneth convolution formula for singular Betti numbers over a field: when $X$ and $Y$ have
degreewise finite-dimensional singular homology over $k$,
$b_n(X \times Y; k) = \sum_{p = 0}^n b_p(X; k) \, b_{n - p}(Y; k)$. -/
theorem bettiNumber_prod
    (hX : ∀ p, Module.Finite k
      (((singularHomologyFunctor (ModuleCat.{u} k) p).obj (ModuleCat.of k k)).obj (TopCat.of X)))
    (hY : ∀ q, Module.Finite k
      (((singularHomologyFunctor (ModuleCat.{u} k) q).obj (ModuleCat.of k k)).obj (TopCat.of Y)))
    (n : ℕ) :
    bettiNumber k (X × Y) n =
      ∑ p ∈ Finset.range (n + 1), bettiNumber k X p * bettiNumber k Y (n - p) := by
  rw [bettiNumber_prod_eq_sum_antidiagonal k X Y hX hY n,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

end KunnethBetti

section ExplicitBetti

universe u

/-- Explicit Betti numbers of `TopCat.sphere d` ($d \ge 1$) over a division ring $k$:
$b_j(S^d; k) = 1$ if $j = 0$ or $j = d$, and $0$ otherwise. -/
theorem bettiNumber_topCatSphere (k : Type u) [DivisionRing k] {d : ℕ} (hd : 0 < d) (j : ℕ) :
    bettiNumber k (TopCat.sphere.{u} d) j = if j = 0 ∨ j = d then 1 else 0 := by
  rw [bettiNumber_def, ModuleCat.finrank_singularHomology_sphere, Module.finrank_self]
  by_cases hj0 : j = 0 <;> by_cases hjd : j = d <;> simp_all

/-- Explicit Betti numbers of complex projective space $\mathbb{CP}^m$ over a division ring $k$:
$b_j(\mathbb{CP}^m; k) = 1$ if $j$ is even and $j \le 2m$, and $0$ otherwise. -/
theorem bettiNumber_complexProjectiveSpace (k : Type) [DivisionRing k] (m j : ℕ) :
    bettiNumber k (ComplexProjectiveSpace m) j = if Even j ∧ j ≤ 2 * m then 1 else 0 := by
  rw [bettiNumber_def]
  rcases Nat.even_or_odd j with hjeven | hjodd
  · obtain ⟨i, rfl⟩ := hjeven.exists_two_nsmul
    rw [two_nsmul]
    by_cases him : i ≤ m
    · have hcond : Even (i + i) ∧ i + i ≤ 2 * m := ⟨⟨i, rfl⟩, by omega⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
      have heq : i + i = 2 * i := by omega
      rw [heq]
      exact ((ComplexProjectiveSpace.singularHomologyIso (ModuleCat.of k k) him).toLinearEquiv
        |>.finrank_eq).trans (Module.finrank_self k)
    · have hlt : 2 * m < i + i := by omega
      have hcond : ¬(Even (i + i) ∧ i + i ≤ 2 * m) := fun h ↦ by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
      have hzero : Limits.IsZero (((singularHomologyFunctor (ModuleCat.{0} k) (i + i)).obj
          (ModuleCat.of k k)).obj (TopCat.of (ComplexProjectiveSpace m))) :=
        ComplexProjectiveSpace.isZero_singularHomology_of_lt (ModuleCat.of k k)
          (n := m) (k := i + i) hlt
      have := ModuleCat.subsingleton_of_isZero hzero
      exact Module.finrank_zero_of_subsingleton
  · have hcond : ¬(Even j ∧ j ≤ 2 * m) := fun h ↦ (Nat.not_even_iff_odd.mpr hjodd) h.1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
    have hzero : Limits.IsZero (((singularHomologyFunctor (ModuleCat.{0} k) j).obj
        (ModuleCat.of k k)).obj (TopCat.of (ComplexProjectiveSpace m))) :=
      ComplexProjectiveSpace.isZero_singularHomology_of_odd (ModuleCat.of k k)
        (n := m) (k := j) hjodd
    have := ModuleCat.subsingleton_of_isZero hzero
    exact Module.finrank_zero_of_subsingleton

end ExplicitBetti

end TauCeti
