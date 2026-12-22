module

public import PaperLib.Topology.Algebra.Group.ComfortRoss
public import Mathlib.Topology.AlexandrovDiscrete
public import Mathlib.Topology.Algebra.PontryaginDual

import PaperLib.Topology.Algebra.Group.BohrTopology
import PaperLib.Topology.LocallyCompactGroupLie.Basic

/-!
# Compact-Discrete Pontryagin Reflexivity, Product Duality, and Compact Divisibility

This file establishes functoriality and product decompositions of the Pontryagin dual
(`PontryaginDual.congr`, `PontryaginDual.prodMulEquiv`, `PontryaginDual.piMulEquiv`), the canonical
bidual evaluation homomorphism `PontryaginDual.bidualEvalHom`, Pontryagin reflexivity for all
discrete abelian groups (`PontryaginDual.discreteEvalEquiv`) and all compact Hausdorff abelian
groups (`PontryaginDual.compactEvalEquiv`), and the equivalence between connectedness, dual
torsion-freeness, and divisibility on compact Hausdorff abelian groups.

## Main declarations

* `PontryaginDual.congr`, `PontryaginDual.bidualEvalMonoidHom`,
  `PontryaginDual.continuous_bidualEvalMonoidHom`, `PontryaginDual.bidualEvalHom`,
  `PontryaginDual.isHomeomorph_bidualEvalHom_of_continuousMulEquiv`: contravariant functorial
  isomorphisms and canonical bidual evaluation $A \to \widehat{\widehat{A}}$.
* `PontryaginDual.prodMulEquiv`, `PontryaginDual.isHomeomorph_bidualEvalHom_prod`,
  `PontryaginDual.piMulEquiv`: binary and finite product decompositions
  $\widehat{A \times B} \simeq \widehat{A} \times \widehat{B}$ and
  $\widehat{\prod_i A_i} \simeq \prod_i \widehat{A_i}$.
* `PontryaginDual.discretePointwiseEquiv`, `PontryaginDual.discreteEvalEquiv`,
  `PontryaginDual.compactEvalEquiv`: Pontryagin biduality for discrete and compact Hausdorff
  abelian groups.
* `PontryaginDual.instHasUniqueRootsOfPreconnectedSpace`,
  `PontryaginDual.isMulTorsionFree_iff_connectedSpace`,
  `TopologicalGroup.exists_pow_eq_of_connectedSpace`,
  `TopologicalGroup.divisibleByAdditiveOfConnectedSpace`,
  `TopologicalGroup.connectedSpace_iff_forall_exists_pow_eq`: equivalence between connectedness of
  a compact Hausdorff abelian group $C$, torsion-freeness of $\widehat{C}$, and divisibility of $C$.
* `PontryaginDual.isHomeomorph_bidualEvalHom_circle`,
  `PontryaginDual.isHomeomorph_bidualEvalHom_multiplicative_int`,
  `PontryaginDual.not_isMulTorsionFree_multiplicative_zmod_two`,
  `TopologicalAddGroup.not_forall_exists_nsmul_eq_zmod_two`: concrete positive and sharpness
  witnesses.
-/

@[expose] public section

noncomputable section

open Filter Function Set Topology
open scoped Pointwise Topology

/-! ### Section 1: Functoriality, Bidual Evaluation, and Finite Product Duality -/

namespace PontryaginDual

section FunctorialityAndBidual

variable {A B C : Type*} [Monoid A] [TopologicalSpace A]
  [Monoid B] [TopologicalSpace B] [Monoid C] [TopologicalSpace C]

/-- The Pontryagin dual map of the identity continuous monoid homomorphism is the identity. -/
@[simp]
theorem map_id : map (ContinuousMonoidHom.id A) = ContinuousMonoidHom.id (PontryaginDual A) := by
  ext χ a; rfl

/-- Functorial topological group isomorphism `PontryaginDual A ≃ₜ* PontryaginDual B` induced by a
continuous multiplicative equivalence `e : A ≃ₜ* B` via precomposition with `e.symm`. -/
def congr (e : A ≃ₜ* B) : PontryaginDual A ≃ₜ* PontryaginDual B where
  toFun := map e.symm.toContinuousMonoidHom
  invFun := map e.toContinuousMonoidHom
  left_inv χ := by ext a; simp
  right_inv ψ := by ext b; simp
  map_mul' χ₁ χ₂ := _root_.map_mul (map e.symm.toContinuousMonoidHom) χ₁ χ₂
  continuous_toFun := (map e.symm.toContinuousMonoidHom).continuous
  continuous_invFun := (map e.toContinuousMonoidHom).continuous

/-- Definitional characterization of `PontryaginDual.congr`. -/
lemma congr_def (e : A ≃ₜ* B) :
    (congr e : PontryaginDual A → PontryaginDual B) = map e.symm.toContinuousMonoidHom := rfl

@[simp, grind =]
theorem congr_apply (e : A ≃ₜ* B) (χ : PontryaginDual A) (b : B) : congr e χ b = χ (e.symm b) := rfl

@[simp, grind =]
theorem congr_symm_apply (e : A ≃ₜ* B) (ψ : PontryaginDual B) (a : A) :
    (congr e).symm ψ a = ψ (e a) := rfl

@[simp]
theorem congr_refl :
    congr (ContinuousMulEquiv.refl A) = ContinuousMulEquiv.refl (PontryaginDual A) := by
  ext χ a; rfl

@[simp]
theorem congr_symm (e : A ≃ₜ* B) : (congr e).symm = congr e.symm := rfl

@[simp]
theorem congr_trans (e₁ : A ≃ₜ* B) (e₂ : B ≃ₜ* C) :
    congr (e₁.trans e₂) = (congr e₁).trans (congr e₂) := by ext χ c; rfl

variable (A) in
/-- Canonical bidual evaluation monoid homomorphism `A →* PontryaginDual (PontryaginDual A)`
sending `a : A` to the continuous character `χ ↦ χ a` on `PontryaginDual A`. -/
def bidualEvalMonoidHom : A →* PontryaginDual (PontryaginDual A) where
  toFun a :=
    { toFun := fun χ ↦ χ a, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      continuous_toFun := continuous_eval_const (F := A →ₜ* Circle) a }
  map_one' := PontryaginDual.ext fun χ ↦ _root_.map_one χ
  map_mul' a₁ a₂ := PontryaginDual.ext fun χ ↦ _root_.map_mul χ a₁ a₂

/-- Definitional characterization of `bidualEvalMonoidHom`. -/
lemma bidualEvalMonoidHom_def (a : A) :
    (bidualEvalMonoidHom A a : PontryaginDual A → Circle) = fun χ ↦ χ a := rfl

@[simp, grind =]
theorem bidualEvalMonoidHom_apply (a : A) (χ : PontryaginDual A) :
    bidualEvalMonoidHom A a χ = χ a := rfl

variable (A) in
/-- On a weakly locally compact topological monoid `A`, canonical bidual evaluation
`bidualEvalMonoidHom A : A → PontryaginDual (PontryaginDual A)` is continuous. -/
theorem continuous_bidualEvalMonoidHom [WeaklyLocallyCompactSpace A] :
    Continuous (bidualEvalMonoidHom A) :=
  ContinuousMonoidHom.continuous_of_continuous_uncurry (bidualEvalMonoidHom A)
    ((continuous_eval (F := A →ₜ* Circle)).comp continuous_swap)

variable (A) in
/-- Bundled continuous canonical bidual evaluation homomorphism
`A →ₜ* PontryaginDual (PontryaginDual A)` on a weakly locally compact topological monoid `A`. -/
def bidualEvalHom [WeaklyLocallyCompactSpace A] :
    A →ₜ* PontryaginDual (PontryaginDual A) :=
  ⟨bidualEvalMonoidHom A, continuous_bidualEvalMonoidHom A⟩

/-- Definitional characterization of `bidualEvalHom`. -/
lemma bidualEvalHom_def [WeaklyLocallyCompactSpace A] :
    (bidualEvalHom A).toMonoidHom = bidualEvalMonoidHom A := rfl

@[simp]
theorem coe_bidualEvalHom [WeaklyLocallyCompactSpace A] :
    ((bidualEvalHom A : A →* PontryaginDual (PontryaginDual A))) = bidualEvalMonoidHom A := rfl

@[simp, grind =]
theorem bidualEvalHom_apply [WeaklyLocallyCompactSpace A] (a : A) (χ : PontryaginDual A) :
    bidualEvalHom A a χ = χ a := rfl

/-- Naturality of `bidualEvalHom` with respect to continuous monoid homomorphisms. -/
theorem map_map_bidualEvalHom [WeaklyLocallyCompactSpace A] [WeaklyLocallyCompactSpace B]
    (f : A →ₜ* B) (a : A) : map (map f) (bidualEvalHom A a) = bidualEvalHom B (f a) := by
  ext ψ; rfl

/-- Compatibility of `bidualEvalHom` with `PontryaginDual.congr` applied twice. -/
@[simp]
theorem congr_congr_bidualEvalHom [WeaklyLocallyCompactSpace A] [WeaklyLocallyCompactSpace B]
    (e : A ≃ₜ* B) (a : A) : congr (congr e) (bidualEvalHom A a) = bidualEvalHom B (e a) := by
  ext ψ; rfl

/-- Transfer of `IsHomeomorph (bidualEvalHom _)` across a topological monoid isomorphism. -/
theorem isHomeomorph_bidualEvalHom_of_continuousMulEquiv [WeaklyLocallyCompactSpace A]
    [WeaklyLocallyCompactSpace B] (e : A ≃ₜ* B) (hB : IsHomeomorph (bidualEvalHom B)) :
    IsHomeomorph (bidualEvalHom A) := by
  have hcomp : (bidualEvalHom A : A → PontryaginDual (PontryaginDual A)) =
      (congr (congr e)).symm ∘ bidualEvalHom B ∘ e :=
    funext fun a ↦ (congr (congr e)).injective <| by
      rw [Function.comp_apply, Function.comp_apply, ContinuousMulEquiv.apply_symm_apply,
        congr_congr_bidualEvalHom]
  rw [hcomp]
  exact (congr (congr e)).symm.toHomeomorph.isHomeomorph.comp (hB.comp e.toHomeomorph.isHomeomorph)

end FunctorialityAndBidual

section ProductDuality

/-- **Binary product Pontryagin duality**: for any topological monoids `A` and `B`, the Pontryagin
dual `PontryaginDual (A × B)` is canonically isomorphic as a topological group to
`PontryaginDual A × PontryaginDual B`. -/
def prodMulEquiv (A B : Type*) [Monoid A] [TopologicalSpace A]
    [Monoid B] [TopologicalSpace B] :
    PontryaginDual (A × B) ≃ₜ* PontryaginDual A × PontryaginDual B :=
  let inl : A →ₜ* A × B :=
    { toFun := fun a ↦ (a, 1), map_one' := rfl,
      map_mul' := fun _ _ ↦ Prod.ext rfl (one_mul 1).symm,
      continuous_toFun := continuous_id.prodMk continuous_const }
  let inr : B →ₜ* A × B :=
    { toFun := fun b ↦ (1, b), map_one' := rfl,
      map_mul' := fun _ _ ↦ Prod.ext (one_mul 1).symm rfl,
      continuous_toFun := continuous_const.prodMk continuous_id }
  let fst : A × B →ₜ* A :=
    { toFun := Prod.fst, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      continuous_toFun := continuous_fst }
  let snd : A × B →ₜ* B :=
    { toFun := Prod.snd, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      continuous_toFun := continuous_snd }
  { toFun := fun χ ↦ (map inl χ, map inr χ)
    invFun := fun p ↦ map fst p.1 * map snd p.2
    left_inv := fun χ ↦ PontryaginDual.ext fun ⟨a, b⟩ ↦ by
      change χ (a, 1) * χ (1, b) = χ (a, b)
      rw [← _root_.map_mul, Prod.mk_mul_mk, mul_one, one_mul]
    right_inv := fun ⟨χ₁, χ₂⟩ ↦ Prod.ext
      (PontryaginDual.ext fun a ↦ by change χ₁ a * χ₂ 1 = χ₁ a; rw [_root_.map_one, mul_one])
      (PontryaginDual.ext fun b ↦ by change χ₁ 1 * χ₂ b = χ₂ b; rw [_root_.map_one, one_mul])
    map_mul' := fun _ _ ↦ rfl
    continuous_toFun := (map inl).continuous.prodMk (map inr).continuous
    continuous_invFun :=
      ((map fst).continuous.comp continuous_fst).mul ((map snd).continuous.comp continuous_snd) }

/-- Definitional characterization of `PontryaginDual.prodMulEquiv`. -/
lemma prodMulEquiv_def {A B : Type*} [Monoid A] [TopologicalSpace A]
    [Monoid B] [TopologicalSpace B] (χ : PontryaginDual (A × B)) :
    (∀ a : A, (prodMulEquiv A B χ).1 a = χ (a, 1)) ∧
      (∀ b : B, (prodMulEquiv A B χ).2 b = χ (1, b)) := ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =]
theorem prodMulEquiv_apply_fst {A B : Type*} [Monoid A] [TopologicalSpace A]
    [Monoid B] [TopologicalSpace B] (χ : PontryaginDual (A × B)) (a : A) :
    (prodMulEquiv A B χ).1 a = χ (a, 1) := rfl

@[simp, grind =]
theorem prodMulEquiv_apply_snd {A B : Type*} [Monoid A] [TopologicalSpace A]
    [Monoid B] [TopologicalSpace B] (χ : PontryaginDual (A × B)) (b : B) :
    (prodMulEquiv A B χ).2 b = χ (1, b) := rfl

@[simp, grind =]
theorem prodMulEquiv_symm_apply {A B : Type*} [Monoid A] [TopologicalSpace A]
    [Monoid B] [TopologicalSpace B] (p : PontryaginDual A × PontryaginDual B) (x : A × B) :
    (prodMulEquiv A B).symm p x = p.1 x.1 * p.2 x.2 := rfl

/-- If canonical bidual evaluation is a homeomorphism on `A` and on `B`, then it is a homeomorphism
on `A × B`. -/
theorem isHomeomorph_bidualEvalHom_prod {A B : Type*} [Monoid A] [TopologicalSpace A]
    [WeaklyLocallyCompactSpace A] [Monoid B] [TopologicalSpace B] [WeaklyLocallyCompactSpace B]
    (hA : IsHomeomorph (bidualEvalHom A)) (hB : IsHomeomorph (bidualEvalHom B)) :
    IsHomeomorph (bidualEvalHom (A × B)) := by
  let eBidual : PontryaginDual (PontryaginDual (A × B)) ≃ₜ*
      PontryaginDual (PontryaginDual A) × PontryaginDual (PontryaginDual B) :=
    (congr (prodMulEquiv A B)).trans (prodMulEquiv (PontryaginDual A) (PontryaginDual B))
  have hcomp : (bidualEvalHom (A × B) : A × B → PontryaginDual (PontryaginDual (A × B))) =
      eBidual.symm ∘ Prod.map (bidualEvalHom A) (bidualEvalHom B) :=
    funext fun ⟨a, b⟩ ↦ eBidual.injective <| by
      rw [Function.comp_apply, eBidual.apply_symm_apply]
      exact Prod.ext
        (PontryaginDual.ext fun χ₁ ↦ by
          change χ₁ a * (1 : PontryaginDual B) b = χ₁ a; simp)
        (PontryaginDual.ext fun χ₂ ↦ by
          change (1 : PontryaginDual A) a * χ₂ b = χ₂ b; simp)
  rw [hcomp]
  exact eBidual.symm.toHomeomorph.isHomeomorph.comp (hA.prodMap hB)

/-- Projection `∀ j, A j →ₜ* A i` onto the `i`-th factor of a product of topological monoids. -/
def piProjContinuousMonoidHom {ι : Type*} (A : ι → Type*)
    [∀ i, Monoid (A i)] [∀ i, TopologicalSpace (A i)] (i : ι) : (∀ j, A j) →ₜ* A i where
  toFun x := x i
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_apply i

/-- Inclusion `A i →ₜ* ∀ j, A j` into the `i`-th factor of a product of topological monoids. -/
def piSingleHom {ι : Type*} [DecidableEq ι] (A : ι → Type*)
    [∀ i, Monoid (A i)] [∀ i, TopologicalSpace (A i)] (i : ι) : A i →ₜ* (∀ j, A j) where
  toFun := Pi.mulSingle i
  map_one' := Pi.mulSingle_one i
  map_mul' x y := Pi.mulSingle_op₂ (fun _ ↦ (· * ·)) (fun _ ↦ one_mul 1) i x y
  continuous_toFun := continuous_pi fun j ↦ by
    by_cases h : j = i
    · subst h; simpa using continuous_id'
    · simpa [Pi.mulSingle, h] using continuous_const

@[simp, grind =]
theorem piProjContinuousMonoidHom_apply {ι : Type*} {A : ι → Type*}
    [∀ i, Monoid (A i)] [∀ i, TopologicalSpace (A i)] (i : ι) (x : ∀ j, A j) :
    piProjContinuousMonoidHom A i x = x i := rfl

@[simp, grind =]
theorem piSingleHom_apply {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    [∀ i, Monoid (A i)] [∀ i, TopologicalSpace (A i)] (i : ι) (a : A i) :
    piSingleHom A i a = Pi.mulSingle i a := rfl

/-- **Finite product Pontryagin duality**: for any finite index type `ι` and family of commutative
topological monoids `A : ι → Type*`, `PontryaginDual (∀ i, A i)` is canonically isomorphic as a
topological group to `∀ i, PontryaginDual (A i)`. -/
def piMulEquiv {ι : Type*} [Fintype ι] (A : ι → Type*) [∀ i, CommMonoid (A i)]
    [∀ i, TopologicalSpace (A i)] :
    PontryaginDual (∀ i, A i) ≃ₜ* (∀ i, PontryaginDual (A i)) := by
  classical
  refine
    { toFun := fun χ i ↦ map (piSingleHom A i) χ
      invFun := fun ψ ↦ ∏ i : ι, map (piProjContinuousMonoidHom A i) (ψ i)
      left_inv := fun χ ↦ PontryaginDual.ext fun x ↦ ?_
      right_inv := fun ψ ↦ funext fun j ↦ PontryaginDual.ext fun a ↦ ?_
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun :=
        continuous_pi fun i ↦ (map (piSingleHom A i)).continuous
      continuous_invFun := by
        suffices ∀ s : Finset ι, Continuous (fun ψ : ∀ i, PontryaginDual (A i) ↦
            ∏ i ∈ s, map (piProjContinuousMonoidHom A i) (ψ i)) from this Finset.univ
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert i s hi ih =>
          have hf : Continuous (fun ψ : ∀ k, PontryaginDual (A k) ↦
              map (piProjContinuousMonoidHom A i) (ψ i)) :=
            (map (piProjContinuousMonoidHom A i)).continuous.comp (continuous_apply i)
          simp only [Finset.prod_insert hi]
          exact hf.mul ih }
  · let evx : PontryaginDual (∀ i, A i) →* Circle := bidualEvalMonoidHom (∀ i, A i) x
    change evx (∏ i : ι, map (piProjContinuousMonoidHom A i)
      (map (piSingleHom A i) χ)) = χ x
    rw [_root_.map_prod]
    have hx : (∏ i : ι, Pi.mulSingle i (x i)) = x :=
      funext fun j ↦ by
        rw [Finset.prod_apply, Finset.prod_eq_single j]
        · exact Pi.mulSingle_eq_same j (x j)
        · intro i _ hij; exact Pi.mulSingle_eq_of_ne hij.symm (x i)
        · intro hj; exact (hj (Finset.mem_univ j)).elim
    calc (∏ i : ι, χ (Pi.mulSingle i (x i)))
        = χ (∏ i : ι, Pi.mulSingle i (x i)) := (_root_.map_prod χ _ Finset.univ).symm
      _ = χ x := congrArg χ hx
  · let evja : PontryaginDual (∀ i, A i) →* Circle :=
      bidualEvalMonoidHom (∀ i, A i) (Pi.mulSingle j a)
    change evja (∏ i : ι, map (piProjContinuousMonoidHom A i) (ψ i)) = ψ j a
    rw [_root_.map_prod, Finset.prod_eq_single j]
    · change ψ j (Pi.mulSingle j a j) = ψ j a; rw [Pi.mulSingle_eq_same]
    · intro i _ hij
      change ψ i (Pi.mulSingle j a i) = 1
      rw [Pi.mulSingle_eq_of_ne hij, _root_.map_one]
    · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- Pointwise evaluation of `(piMulEquiv A).symm` as a finite product of coordinate characters. -/
@[simp, grind =]
theorem piMulEquiv_symm_apply {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, CommMonoid (A i)]
    [∀ i, TopologicalSpace (A i)] (ψ : ∀ i, PontryaginDual (A i)) (x : ∀ i, A i) :
    (piMulEquiv A).symm ψ x = ∏ i : ι, ψ i (x i) := by
  classical
  let evx : PontryaginDual (∀ i, A i) →* Circle := bidualEvalMonoidHom (∀ i, A i) x
  change evx (∏ i : ι, map (piProjContinuousMonoidHom A i) (ψ i)) = ∏ i : ι, ψ i (x i)
  exact _root_.map_prod evx _ Finset.univ

/-- Coordinate evaluation of `piMulEquiv A` on `Pi.mulSingle`. -/
@[simp, grind =]
theorem piMulEquiv_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, CommMonoid (A i)] [∀ i, TopologicalSpace (A i)]
    (χ : PontryaginDual (∀ i, A i)) (i : ι) (a : A i) :
    piMulEquiv A χ i a = χ (Pi.mulSingle i a) := by
  change χ (@Pi.mulSingle ι A _ (Classical.decEq ι) i a) = χ (Pi.mulSingle i a)
  rw [Subsingleton.elim (Classical.decEq ι) ‹DecidableEq ι›]

end ProductDuality

/-! ### Section 2: Compact and Discrete Pontryagin Reflexivity -/

section CompactDiscreteDuality

/-- On any discrete topological group `G`, the compact-open Pontryagin dual `PontryaginDual G` and
the pointwise character group `TopologicalGroup.PointwiseCharacterGroup G` are canonically
isomorphic as topological groups. -/
def discretePointwiseEquiv (G : Type*) [Group G] [TopologicalSpace G] [DiscreteTopology G] :
    PontryaginDual G ≃ₜ* TopologicalGroup.PointwiseCharacterGroup G :=
  let e : PontryaginDual G ≃* TopologicalGroup.PointwiseCharacterGroup G :=
    { toFun := TopologicalGroup.PointwiseCharacterGroup.ofContinuousMonoidHom
      invFun := TopologicalGroup.PointwiseCharacterGroup.toContinuousMonoidHom
      left_inv :=
        TopologicalGroup.PointwiseCharacterGroup.toContinuousMonoidHom_ofContinuousMonoidHom
      right_inv :=
        TopologicalGroup.PointwiseCharacterGroup.ofContinuousMonoidHom_toContinuousMonoidHom
      map_mul' := fun _ _ ↦ Subtype.ext (PointwiseContinuousMap.ext fun _ ↦ rfl) }
  let hc : Continuous e :=
    (PointwiseContinuousMap.continuous_iff_forall_eval.mpr fun g ↦
      continuous_eval_const (F := G →ₜ* Circle) g).subtype_mk _
  { e with
    continuous_toFun := hc
    continuous_invFun := (hc.homeoOfEquivCompactToT2 (f := e.toEquiv)).symm.continuous }

/-- Definitional characterization of `discretePointwiseEquiv`. -/
lemma discretePointwiseEquiv_def (G : Type*) [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (χ : PontryaginDual G) :
    discretePointwiseEquiv G χ =
      TopologicalGroup.PointwiseCharacterGroup.ofContinuousMonoidHom χ := rfl

@[simp, grind =]
theorem discretePointwiseEquiv_apply {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (χ : PontryaginDual G) (g : G) :
    (discretePointwiseEquiv G χ).val g = χ g := rfl

@[simp, grind =]
theorem discretePointwiseEquiv_symm_apply {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (χ : TopologicalGroup.PointwiseCharacterGroup G) (g : G) :
    (discretePointwiseEquiv G).symm χ g = χ.val g := rfl

/-- On any discrete group `G`, `bidualEvalHom G` is surjective onto
`PontryaginDual (PontryaginDual G)`. -/
theorem surjective_bidualEvalHom_of_discreteTopology (G : Type*) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] : Surjective (bidualEvalHom G) := by
  intro Φ
  let eSymm : TopologicalGroup.PointwiseCharacterGroup G →ₜ* PontryaginDual G :=
    (discretePointwiseEquiv G).symm.toContinuousMonoidHom
  let Φ' : TopologicalGroup.PointwiseCharacterGroup (TopologicalGroup.PointwiseCharacterGroup G) :=
    TopologicalGroup.PointwiseCharacterGroup.ofContinuousMonoidHom (Φ.comp eSymm)
  obtain ⟨g, hg⟩ := TopologicalGroup.surjective_evalCharacterHom G Φ'
  refine ⟨g, PontryaginDual.ext fun χ ↦ ?_⟩
  have hχ : χ g = Φ ((discretePointwiseEquiv G).symm (discretePointwiseEquiv G χ)) :=
    congrArg (fun ψ ↦ ψ.val (discretePointwiseEquiv G χ)) hg
  rwa [ContinuousMulEquiv.symm_apply_apply] at hχ

/-- On any discrete abelian group `G`, `bidualEvalHom G` is injective. -/
theorem injective_bidualEvalHom_of_discreteTopology (G : Type*) [CommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] : Injective (bidualEvalHom G) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  by_contra hne
  obtain ⟨φ, hφ⟩ := AddCommGroup.exists_addMonoidHom_unitAddCircle_apply_ne_zero
    (fun h ↦ hne (Additive.ofMul.injective h) : Additive.ofMul g ≠ 0)
  let eCircle := TopologicalAddGroup.unitAddCircleEquivAdditiveCircle
  let χ : PontryaginDual G :=
    { toFun := fun x ↦ Additive.toMul (eCircle (φ (Additive.ofMul x))), map_one' := by simp,
      map_mul' := fun x y ↦ by rw [ofMul_mul, map_add, map_add, toMul_add],
      continuous_toFun := continuous_of_discreteTopology }
  have hzero : eCircle (φ (Additive.ofMul g)) = 0 :=
    Additive.toMul.injective (DFunLike.congr_fun hg χ)
  exact hφ (eCircle.injective (hzero.trans (map_zero eCircle).symm))

/-- **Discrete Pontryagin biduality**: for every discrete abelian group `G`, canonical evaluation
`bidualEvalHom G` is a topological group isomorphism `G ≃ₜ* PontryaginDual (PontryaginDual G)`. -/
def discreteEvalEquiv (G : Type*) [CommGroup G] [TopologicalSpace G] [DiscreteTopology G] :
    G ≃ₜ* PontryaginDual (PontryaginDual G) :=
  { MulEquiv.ofBijective (bidualEvalHom G)
      ⟨injective_bidualEvalHom_of_discreteTopology G,
        surjective_bidualEvalHom_of_discreteTopology G⟩ with
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }

/-- Definitional characterization of `discreteEvalEquiv`. -/
lemma discreteEvalEquiv_def (G : Type*) [CommGroup G] [TopologicalSpace G] [DiscreteTopology G]
    (g : G) : discreteEvalEquiv G g = bidualEvalHom G g := rfl

@[simp, grind =]
theorem discreteEvalEquiv_apply {G : Type*} [CommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] (g : G) (χ : PontryaginDual G) : discreteEvalEquiv G g χ = χ g := rfl

@[simp, grind =]
theorem apply_discreteEvalEquiv_symm {G : Type*} [CommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] (Φ : PontryaginDual (PontryaginDual G)) (χ : PontryaginDual G) :
    χ ((discreteEvalEquiv G).symm Φ) = Φ χ :=
  DFunLike.congr_fun ((discreteEvalEquiv G).apply_symm_apply Φ) χ

@[simp]
theorem discreteEvalEquiv_symm_bidualEvalHom {G : Type*} [CommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] (g : G) : (discreteEvalEquiv G).symm (bidualEvalHom G g) = g :=
  (discreteEvalEquiv G).symm_apply_apply g

/-- On any compact Hausdorff abelian topological group `K`, `bidualEvalHom K` is injective. -/
theorem injective_bidualEvalHom_of_compactSpace (K : Type*) [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [T2Space K] : Injective (bidualEvalHom K) := by
  intro x y hxy
  by_contra hne
  obtain ⟨χ, hχ⟩ := TopologicalGroup.exists_character_apply_ne_of_compactSpace hne
  exact hχ (DFunLike.congr_fun hxy χ)

/-- On any compact abelian topological group `K`, `bidualEvalMonoidHom K` is surjective onto
`PontryaginDual (PontryaginDual K)`. -/
theorem surjective_bidualEvalMonoidHom_of_compactSpace (K : Type*) [CommGroup K]
    [TopologicalSpace K] [CompactSpace K] :
    Surjective (bidualEvalMonoidHom K) := by
  classical
  intro Φ
  let ev : K → (PontryaginDual K → Circle) := fun k χ ↦ χ k
  have hev_closed : IsClosed (Set.range ev) :=
    (isCompact_range (continuous_pi fun χ ↦ χ.continuous)).isClosed
  by_contra hnot
  have hmem : (Set.range ev)ᶜ ∈ 𝓝 (Φ : PontryaginDual K → Circle) :=
    hev_closed.isOpen_compl.mem_nhds fun ⟨k, hk⟩ ↦
      hnot ⟨k, PontryaginDual.ext fun χ ↦ congrFun hk χ⟩
  rw [nhds_pi, Filter.mem_pi'] at hmem
  obtain ⟨I, t, ht, hI_sub⟩ := hmem
  let m := I.card
  let eI : Fin m ≃ I := I.equivFin.symm
  let α : K →ₜ* (Fin m → Circle) :=
    { toFun := fun k i ↦ (eI i).val k, map_one' := funext fun i ↦ _root_.map_one (eI i).val,
      map_mul' := fun k₁ k₂ ↦ funext fun i ↦ _root_.map_mul (eI i).val k₁ k₂,
      continuous_toFun := continuous_pi fun i ↦ (eI i).val.continuous }
  let H : Subgroup (Fin m → Circle) := α.toMonoidHom.range
  let y₀ : Fin m → Circle := fun i ↦ Φ (eI i).val
  have hy₀_not : y₀ ∉ H := fun ⟨k, hk⟩ ↦
    hI_sub (fun χ hχ ↦ by
      have hχeq : ev k χ = Φ χ := by simpa [ev, α, y₀] using congrFun hk (eI.symm ⟨χ, hχ⟩)
      rw [hχeq]; exact mem_of_mem_nhds (ht χ)) ⟨k, rfl⟩
  have _ : T1Space ((Fin m → Circle) ⧸ H) :=
    QuotientGroup.t1Space_iff.mpr (isCompact_range α.continuous).isClosed
  obtain ⟨ψbar, hψbar⟩ := TopologicalGroup.exists_character_apply_ne_of_compactSpace
    (fun h1 ↦ hy₀_not ((QuotientGroup.eq_one_iff y₀).mp h1) :
      (QuotientGroup.mk y₀ : (Fin m → Circle) ⧸ H) ≠ 1)
  let ψ : (Fin m → Circle) →ₜ* Circle :=
    ψbar.comp ⟨QuotientGroup.mk' H, QuotientGroup.continuous_mk⟩
  have hψ_ne : ψ y₀ ≠ 1 := fun h1 ↦ hψbar (h1.trans (_root_.map_one ψbar).symm)
  have hψ_H : ∀ k : K, ψ (α k) = 1 := fun k ↦ by
    have hmk1 : (QuotientGroup.mk (α k) : (Fin m → Circle) ⧸ H) = 1 :=
      (QuotientGroup.eq_one_iff (α k)).mpr ⟨k, rfl⟩
    change ψbar (QuotientGroup.mk (α k)) = 1
    rw [hmk1, _root_.map_one]
  let topSub : Subgroup (Fin m → Circle) := ⊤
  obtain ⟨r, hr⟩ := TopologicalGroup.exists_monomial_eq_of_isClosed_subgroup_fin_circle
    topSub isClosed_univ (ψ.comp ⟨topSub.subtype, continuous_subtypeVal⟩)
  have hψ_eq : ∀ z : Fin m → Circle, ψ z = ∏ i : Fin m, (z i) ^ (r i) := fun z ↦ hr ⟨z, trivial⟩
  let χ₀ : PontryaginDual K := ∏ i : Fin m, ((eI i).val) ^ (r i)
  have hχ₀_one : χ₀ = 1 := PontryaginDual.ext fun k ↦ by
    let evk : PontryaginDual K →* Circle := bidualEvalMonoidHom K k
    change evk χ₀ = 1
    rw [show χ₀ = ∏ i : Fin m, ((eI i).val) ^ (r i) from rfl, _root_.map_prod]
    have hprod : (∏ i : Fin m, evk (((eI i).val) ^ (r i))) = ∏ i : Fin m, (α k i) ^ (r i) :=
      Finset.prod_congr rfl fun i _ ↦ map_zpow evk (eI i).val (r i)
    rw [hprod, ← hψ_eq (α k), hψ_H k]
  have h1 : Φ χ₀ = ∏ i : Fin m, (y₀ i) ^ (r i) := by
    rw [show χ₀ = ∏ i : Fin m, ((eI i).val) ^ (r i) from rfl, _root_.map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ map_zpow Φ (eI i).val (r i)
  exact hψ_ne ((hψ_eq y₀).trans (h1.symm.trans (by rw [hχ₀_one, _root_.map_one])))

/-- **Compact Pontryagin biduality**: for every compact Hausdorff abelian topological group `K`,
canonical evaluation `bidualEvalHom K` is a topological group isomorphism
`K ≃ₜ* PontryaginDual (PontryaginDual K)`. -/
def compactEvalEquiv (K : Type*) [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [T2Space K] :
    K ≃ₜ* PontryaginDual (PontryaginDual K) :=
  let e := MulEquiv.ofBijective (bidualEvalHom K)
    ⟨injective_bidualEvalHom_of_compactSpace K,
      surjective_bidualEvalMonoidHom_of_compactSpace K⟩
  let hc : Continuous e := (bidualEvalHom K).continuous
  { e with
    continuous_toFun := hc
    continuous_invFun := (hc.homeoOfEquivCompactToT2 (f := e.toEquiv)).symm.continuous }

/-- Definitional characterization of `compactEvalEquiv`. -/
lemma compactEvalEquiv_def (K : Type*) [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [T2Space K] (k : K) :
    compactEvalEquiv K k = bidualEvalHom K k := rfl

@[simp, grind =]
theorem compactEvalEquiv_apply {K : Type*} [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [T2Space K] (k : K) (χ : PontryaginDual K) :
    compactEvalEquiv K k χ = χ k := rfl

@[simp, grind =]
theorem apply_compactEvalEquiv_symm {K : Type*} [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
    (Φ : PontryaginDual (PontryaginDual K)) (χ : PontryaginDual K) :
    χ ((compactEvalEquiv K).symm Φ) = Φ χ :=
  DFunLike.congr_fun ((compactEvalEquiv K).apply_symm_apply Φ) χ

@[simp]
theorem compactEvalEquiv_symm_bidualEvalHom {K : Type*} [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [T2Space K] (k : K) :
    (compactEvalEquiv K).symm (bidualEvalHom K k) = k :=
  (compactEvalEquiv K).symm_apply_apply k

end CompactDiscreteDuality

/-! ### Section 3: Connectedness, Dual Torsion-Freeness, and Divisibility -/

private lemma pow_apply {M : Type*} [Monoid M] [TopologicalSpace M]
    (χ : PontryaginDual M) (n : ℕ) (m : M) : (χ ^ n) m = (χ m) ^ n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [pow_succ, pow_succ, ← ih]; rfl

/-- For any preconnected topological monoid `M`, the Pontryagin dual `PontryaginDual M` has unique
roots (and in particular is torsion-free). -/
instance instHasUniqueRootsOfPreconnectedSpace (M : Type*) [Monoid M] [TopologicalSpace M]
    [PreconnectedSpace M] : HasUniqueRoots (PontryaginDual M) where
  pow_left_injective n hn χ₁ χ₂ hpow := by
    classical
    have hpow' : χ₁ ^ n = χ₂ ^ n := hpow
    let χ : PontryaginDual M := χ₁ * χ₂⁻¹
    have hχ_pow : χ ^ n = 1 := by rw [mul_pow, inv_pow, hpow', mul_inv_cancel]
    have hχ_one : χ = 1 := by
      let P : Polynomial ℂ := Polynomial.X ^ n - 1
      have hP_ne : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hn) 1
      let S : Finset ℂ := P.roots.toFinset.erase 1
      let f : M → ℂ := fun m ↦ (χ m : ℂ)
      have hf_cont : Continuous f := continuous_subtypeVal.comp χ.continuous
      have hcov : ∀ m : M, f m = 1 ∨ f m ∈ (S : Set ℂ) := fun m ↦ by
        by_cases hm1 : f m = 1
        · exact Or.inl hm1
        · refine Or.inr (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hm1, ?_⟩))
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
          have h1 := congrArg (fun z : Circle ↦ (z : ℂ)) (DFunLike.congr_fun hχ_pow m)
          rw [pow_apply] at h1
          have hmn : (f m) ^ n = 1 := by simpa [f] using h1
          simp [P, hmn]
      have hcompl : (f ⁻¹' ({1} : Set ℂ))ᶜ = f ⁻¹' (S : Set ℂ) := by
        ext m
        simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun hne ↦ (hcov m).resolve_left hne, fun hmS h1 ↦ (Finset.mem_erase.mp hmS).1 h1⟩
      have hclopen : IsClopen (f ⁻¹' ({1} : Set ℂ)) :=
        ⟨isClosed_singleton.preimage hf_cont,
          isClosed_compl_iff.mp (hcompl ▸ S.finite_toSet.isClosed.preimage hf_cont)⟩
      rcases isClopen_iff.mp hclopen with hempty | huniv
      · exfalso
        have h1mem : (1 : M) ∈ f ⁻¹' ({1} : Set ℂ) := by simp [f]
        rw [hempty] at h1mem
        exact h1mem
      · refine PontryaginDual.ext fun m ↦ Subtype.ext ?_
        have hm : m ∈ f ⁻¹' ({1} : Set ℂ) := huniv ▸ Set.mem_univ m
        exact hm
    exact mul_inv_eq_one.mp hχ_one

/-- **Connectedness vs. dual torsion-freeness**: for a compact abelian topological group `C`,
`PontryaginDual C` is torsion-free if and only if `C` is connected. -/
theorem isMulTorsionFree_iff_connectedSpace (C : Type*) [CommGroup C] [TopologicalSpace C]
    [IsTopologicalGroup C] [CompactSpace C] :
    IsMulTorsionFree (PontryaginDual C) ↔ ConnectedSpace C := by
  refine ⟨fun htf ↦ ?_, fun _ ↦ inferInstance⟩
  rw [connectedSpace_iff_univ]
  refine ⟨univ_nonempty, ?_⟩
  rw [← preconnectedSpace_iff_univ]
  by_contra hnot
  have htop : Subgroup.connectedComponentOfOne C ≠ ⊤ := fun htop ↦
    hnot ⟨by
      have huniv : (Subgroup.connectedComponentOfOne C : Set C) = Set.univ :=
        congrArg SetLike.coe htop
      change IsPreconnected Set.univ
      rw [← huniv]; exact isPreconnected_connectedComponent⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : C, c₀ ∉ Subgroup.connectedComponentOfOne C := by
    by_contra hall; push Not at hall; exact htop (eq_top_iff.mpr fun x _ ↦ hall x)
  let Q := C ⧸ Subgroup.connectedComponentOfOne C
  let q₀ : Q := QuotientGroup.mk c₀
  have hq₀_ne : q₀ ≠ 1 := fun h1 ↦ hc₀ ((QuotientGroup.eq_one_iff c₀).mp h1)
  obtain ⟨U, _, hU_sub⟩ :=
    TopologicalGroup.exists_compact_openSubgroup_subset_of_totallyDisconnectedSpace
      (G := Q) (isClosed_singleton.isOpen_compl.mem_nhds hq₀_ne.symm)
  let F := Q ⧸ U.toSubgroup
  have _ : DiscreteTopology F := QuotientGroup.discreteTopology U.isOpen
  have _ : Finite F := finite_of_compact_of_discrete
  have _ : Fintype F := Fintype.ofFinite F
  let f₀ : F := QuotientGroup.mk q₀
  have hf₀_ne : f₀ ≠ 1 := fun h1 ↦ hU_sub ((QuotientGroup.eq_one_iff q₀).mp h1) rfl
  obtain ⟨ψ, hψ⟩ := TopologicalGroup.exists_character_apply_ne_of_compactSpace hf₀_ne
  let πF : C →ₜ* F :=
    { toFun := fun c ↦ QuotientGroup.mk (QuotientGroup.mk c : Q), map_one' := rfl,
      map_mul' := fun _ _ ↦ rfl,
      continuous_toFun := QuotientGroup.continuous_mk.comp QuotientGroup.continuous_mk }
  let χ : PontryaginDual C := ψ.comp πF
  have hχ_ne : χ ≠ 1 := fun h1 ↦ hψ <|
    (show ψ f₀ = 1 from DFunLike.congr_fun h1 c₀).trans (_root_.map_one ψ).symm
  let m : ℕ := Fintype.card F
  have hm_ne : m ≠ 0 := Fintype.card_pos.ne'
  have hχ_pow : χ ^ m = 1 := PontryaginDual.ext fun c ↦ by
    rw [pow_apply]
    change (ψ (πF c)) ^ m = 1
    rw [← map_pow, pow_card_eq_one, _root_.map_one]
  exact hχ_ne (htf.eq_of_pow_eq_pow_of_commute hm_ne (Commute.one_right χ) (by simpa using hχ_pow))

end PontryaginDual

namespace TopologicalGroup

/-- If `C` is a compact Hausdorff abelian topological group whose Pontryagin dual is torsion-free,
then every element of `C` admits an `n`-th root for every `n ≠ 0`. -/
theorem exists_pow_eq_of_isMulTorsionFree_pontryaginDual {C : Type*} [CommGroup C]
    [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C] [T2Space C]
    [htf : IsMulTorsionFree (PontryaginDual C)] (c : C) {n : ℕ} (hn : n ≠ 0) :
    ∃ x : C, x ^ n = c := by
  let pHom : Additive (PontryaginDual C) →+ Additive (PontryaginDual C) :=
    { toFun := fun χ ↦ n • χ, map_zero' := smul_zero n, map_add' := smul_add n }
  have hp_inj : Injective pHom := fun a b hab ↦ by
    have hpow : Additive.toMul a ^ n = Additive.toMul b ^ n := by
      simpa [pHom, toMul_nsmul] using congrArg Additive.toMul hab
    exact Additive.toMul.injective
      (htf.eq_of_pow_eq_pow_of_commute hn (Commute.all _ _) hpow)
  let eCircle := TopologicalAddGroup.unitAddCircleEquivAdditiveCircle
  let φc : Additive (PontryaginDual C) →+ UnitAddCircle :=
    { toFun := fun χ ↦ eCircle.symm (Additive.ofMul ((Additive.toMul χ) c)), map_zero' := by simp,
      map_add' := fun χ₁ χ₂ ↦ by
        change eCircle.symm (Additive.ofMul ((Additive.toMul χ₁) c * (Additive.toMul χ₂) c)) = _
        rw [ofMul_mul, map_add] }
  obtain ⟨ψ_add, hψ_comp⟩ := AddCommGroup.exists_addMonoidHom_unitAddCircle_comp_eq hp_inj φc
  let Ψ : PontryaginDual (PontryaginDual C) :=
    { toFun := fun χ ↦ Additive.toMul (eCircle (ψ_add (Additive.ofMul χ))), map_one' := by simp,
      map_mul' := fun χ₁ χ₂ ↦ by rw [ofMul_mul, map_add, map_add, toMul_add],
      continuous_toFun := continuous_of_discreteTopology }
  let x : C := (PontryaginDual.compactEvalEquiv C).symm Ψ
  refine ⟨x,
    (PontryaginDual.injective_bidualEvalHom_of_compactSpace C) (PontryaginDual.ext fun χ ↦ ?_)⟩
  have h1 : ψ_add (Additive.ofMul (χ ^ n)) = φc (Additive.ofMul χ) := by
    simpa [pHom, ofMul_pow] using DFunLike.congr_fun hψ_comp (Additive.ofMul χ)
  have hΨ_pow : Ψ (χ ^ n) = χ c := by
    change Additive.toMul (eCircle (ψ_add (Additive.ofMul (χ ^ n)))) = χ c
    rw [h1]; simp [φc]
  calc PontryaginDual.bidualEvalHom C (x ^ n) χ
      = (χ x) ^ n := map_pow χ x n
    _ = (Ψ χ) ^ n := by rw [PontryaginDual.apply_compactEvalEquiv_symm]
    _ = Ψ (χ ^ n) := (map_pow Ψ χ n).symm
    _ = PontryaginDual.bidualEvalHom C c χ := hΨ_pow

/-- **Divisibility of connected compact Hausdorff abelian groups**: every element of a connected
compact Hausdorff abelian topological group `C` admits an `n`-th root for every `n ≠ 0`. -/
theorem exists_pow_eq_of_connectedSpace {C : Type*} [CommGroup C] [TopologicalSpace C]
    [IsTopologicalGroup C] [CompactSpace C] [T2Space C] [ConnectedSpace C]
    (c : C) {n : ℕ} (hn : n ≠ 0) : ∃ x : C, x ^ n = c :=
  exists_pow_eq_of_isMulTorsionFree_pontryaginDual c hn

/-- Choice of `n`-th root in a connected compact Hausdorff abelian topological group `C`
(returning `1` when `n = 0`). -/
def connectedNthRoot {C : Type*} [CommGroup C] [TopologicalSpace C]
    [IsTopologicalGroup C] [CompactSpace C] [T2Space C] [ConnectedSpace C] (c : C) (n : ℕ) : C :=
  if hn : n = 0 then 1 else Classical.choose (exists_pow_eq_of_connectedSpace c hn)

@[simp]
theorem connectedNthRoot_pow {C : Type*} [CommGroup C] [TopologicalSpace C]
    [IsTopologicalGroup C] [CompactSpace C] [T2Space C] [ConnectedSpace C]
    (c : C) {n : ℕ} (hn : n ≠ 0) : connectedNthRoot c n ^ n = c := by
  unfold connectedNthRoot
  split_ifs with h0
  · exact (hn h0).elim
  · exact Classical.choose_spec (exists_pow_eq_of_connectedSpace c hn)

/-- `Additive C` is a divisible `ℤ`-module (`IsDivisibleBy (Additive C) ℤ`) for every connected
compact Hausdorff abelian topological group `C`. -/
theorem divisibleByAdditiveOfConnectedSpace (C : Type*) [CommGroup C] [TopologicalSpace C]
    [IsTopologicalGroup C] [CompactSpace C] [T2Space C] [ConnectedSpace C] :
    IsDivisibleBy (Additive C) ℤ := by
  have : IsDivisibleBy (Additive C) ℕ :=
    ⟨fun a {n} hn ↦ by
      obtain ⟨x, hx⟩ := exists_pow_eq_of_connectedSpace (Additive.toMul a) hn
      exact ⟨Additive.ofMul x, Additive.toMul.injective (by simpa [toMul_nsmul] using hx)⟩⟩
  exact inferInstance

/-- **Connectedness vs. divisibility**: a compact Hausdorff abelian topological group `C` is
connected if and only if every element has an `n`-th root for every `n ≠ 0`. -/
theorem connectedSpace_iff_forall_exists_pow_eq (C : Type*) [CommGroup C] [TopologicalSpace C]
    [IsTopologicalGroup C] [CompactSpace C] [T2Space C] :
    ConnectedSpace C ↔ ∀ (c : C) (n : ℕ), n ≠ 0 → ∃ x : C, x ^ n = c := by
  rw [← PontryaginDual.isMulTorsionFree_iff_connectedSpace]
  refine ⟨fun htf c n hn ↦
    @exists_pow_eq_of_isMulTorsionFree_pontryaginDual C _ _ _ _ _ htf c n hn, fun hdiv ↦ ?_⟩
  refine { eq_of_pow_eq_pow_of_commute := fun n hn χ₁ χ₂ _ hpow ↦ PontryaginDual.ext fun c ↦ ?_ }
  obtain ⟨x, rfl⟩ := hdiv c n hn
  have hx := DFunLike.congr_fun hpow x
  rw [PontryaginDual.pow_apply, PontryaginDual.pow_apply] at hx
  simpa [map_pow] using hx

end TopologicalGroup

/-! ### Section 4: Concrete Witnesses and Sharpness -/

namespace PontryaginDual

/-- Positive witness: `bidualEvalHom Circle` is a homeomorphism on the infinite compact connected
abelian Lie group `Circle`. -/
theorem isHomeomorph_bidualEvalHom_circle : IsHomeomorph (bidualEvalHom Circle) :=
  (compactEvalEquiv Circle).toHomeomorph.isHomeomorph

/-- Positive witness: `bidualEvalHom (Multiplicative ℤ)` is a homeomorphism on the infinite
non-compact discrete abelian group `Multiplicative ℤ`. -/
theorem isHomeomorph_bidualEvalHom_multiplicative_int :
    IsHomeomorph (bidualEvalHom (Multiplicative ℤ)) :=
  (discreteEvalEquiv (Multiplicative ℤ)).toHomeomorph.isHomeomorph

/-- Sharpness witness for `instHasUniqueRootsOfPreconnectedSpace`: the disconnected compact
abelian group `Multiplicative (ZMod 2)` has torsion in its Pontryagin dual. -/
theorem not_isMulTorsionFree_multiplicative_zmod_two :
    ¬ IsMulTorsionFree (PontryaginDual (Multiplicative (ZMod 2))) := by
  rw [isMulTorsionFree_iff_connectedSpace]
  intro hconn
  have hcl : IsClopen ({Multiplicative.ofAdd (0 : ZMod 2)} : Set (Multiplicative (ZMod 2))) :=
    ⟨isClosed_discrete _, isOpen_discrete _⟩
  rcases isClopen_iff.mp hcl with hempty | huniv
  · exact Set.notMem_empty _ (hempty ▸ Set.mem_singleton (Multiplicative.ofAdd (0 : ZMod 2)))
  · have hmem : Multiplicative.ofAdd (1 : ZMod 2) ∈
        ({Multiplicative.ofAdd (0 : ZMod 2)} : Set (Multiplicative (ZMod 2))) :=
      huniv ▸ Set.mem_univ _
    exact one_ne_zero (Multiplicative.ofAdd.injective (Set.mem_singleton_iff.mp hmem))

end PontryaginDual

namespace TopologicalAddGroup

/-- Sharpness witness for `connectedSpace_iff_forall_exists_pow_eq`: the finite compact abelian
group `ZMod 2` fails divisibility at `n = 2`. -/
theorem not_forall_exists_nsmul_eq_zmod_two :
    ¬ ∀ (c : ZMod 2) (n : ℕ), n ≠ 0 → ∃ x : ZMod 2, n • x = c := by
  intro hdiv
  obtain ⟨x, hx⟩ := hdiv 1 2 (by decide)
  fin_cases x <;> revert hx <;> decide

end TopologicalAddGroup

end
