module

public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.ChangeOfGroups

import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality
import TauCeti.RepresentationTheory.Rep.ChangeOfGroup

/-!
# Conjugation Functoriality and Triviality of Inner Automorphisms in Group Cohomology

Conjugation functoriality, triviality of inner automorphisms in every degree, and quotient-group
conjugation actions on normal-subgroup cohomology for `groupCohomology` (`Rep k G` over any
commutative ring `k` and group `G`):

1. **Inner conjugation and explicit prism homotopy**: `innerConjResHom` and `conjResHom` form
   inner-conjugated compatible pairs. On `Rep.standardComplex`, `standardComplexRightMul` preserves
   augmentation and is `k[G]`-chain-homotopic to `𝟙` via `standardComplexPrism`
   (`standardComplexPrismHomotopy`), giving `innerConjStandardCochainHomotopyId`,
   `map_innerConj_eq_id`, `map_eq_of_conj`, and low-degree coboundary formulas.
2. **Normal-subgroup conjugation and quotient descent**: for normal `N : Subgroup G`, `conjActMap`
   and `conjActLinearEquiv` act trivially on `N` and descend to `quotientCohomologyRep` with fixed
   submodule `conjInvariants` and restricted restriction `resToConjInvariants`.
3. **Concrete `C₃ ⋊ C₂` witness**: `DihedralThree` proves `H¹(C₃, ZMod 3) ≃ₗ[ℤ] ZMod 3`,
   `γ_{s, 1}(z₀) = -z₀ ≠ z₀`, `conjInvariants = ⊥`, and `γ_{r, 1}(z₀) = z₀`.

## Main declarations

* `groupCohomology.innerConjResHom`, `groupCohomology.conjResHom`,
  `groupCohomology.rightMulActionHom`, `groupCohomology.standardComplexRightMul`,
  `groupCohomology.standardPrismTuple`, `groupCohomology.standardComplexPrism`,
  `groupCohomology.standardComplexPrismHomotopy`,
  `groupCohomology.innerConjStandardCochainHomotopyId`.
* `groupCohomology.map_innerConj_eq_id`, `groupCohomology.map_eq_of_conj`,
  `groupCohomology.coe_mapCocycles₁_innerConj_sub`,
  `groupCohomology.coe_mapCocycles₂_innerConj_sub`.
* `groupCohomology.normalConjHom`, `groupCohomology.normalConjResHom`,
  `groupCohomology.conjActMap`, `groupCohomology.conjActLinearEquiv`,
  `groupCohomology.quotientCohomologyRep`, `groupCohomology.conjInvariants`,
  `groupCohomology.resToConjInvariants`, `groupCohomology.DihedralThree`,
  `groupCohomology.DihedralThree.dihedralThreeH1LinearEquiv`.
-/

public section

open CategoryTheory Rep

universe u

namespace groupCohomology

section CompatiblePairs

variable {k G H : Type u} [CommRing k] [Group G] [Group H]

/-- Universal inner-conjugation representation morphism `Res(MulAut.conj g⁻¹)(A) ⟶ A` acting on
vectors as `a ↦ A.ρ g a`. -/
noncomputable def innerConjResHom (A : Rep.{u} k G) (g : G) :
    Rep.res (MulAut.conj g⁻¹).toMonoidHom A ⟶ A :=
  Rep.ofHom ⟨A.ρ g, fun x ↦ by
    ext a; simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv,
      ← Rep.ρ_mul]; congr 2; group⟩

/-- Defining expression for `innerConjResHom`. -/
theorem innerConjResHom_def (A : Rep.{u} k G) (g : G) : innerConjResHom A g =
    Rep.ofHom ⟨A.ρ g, fun x ↦ by
      ext a; simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv,
        ← Rep.ρ_mul]; congr 2; group⟩ := (rfl)

@[simp] theorem innerConjResHom_hom_toLinearMap (A : Rep.{u} k G) (g : G) :
    (dsimp% only (innerConjResHom A g).hom.toLinearMap) = A.ρ g := (rfl)

/-- `innerConjResHom A g` evaluates at `a : A` to `A.ρ g a`. -/
@[simp, grind =] theorem innerConjResHom_hom_apply (A : Rep.{u} k G) (g : G) (a : A) :
    (dsimp% only ((innerConjResHom A g).hom a)) = A.ρ g a := (rfl)

/-- Conjugated compatible coefficient morphism `Res((MulAut.conj g⁻¹).comp f)(A) ⟶ B` acting on
vectors as `a ↦ φ (A.ρ g a)` for `f : H →* G` and `φ : Res(f)(A) ⟶ B`. -/
noncomputable def conjResHom {A : Rep.{u} k G} {B : Rep.{u} k H}
    (f : H →* G) (φ : Rep.res f A ⟶ B) (g : G) :
    Rep.res ((MulAut.conj g⁻¹).toMonoidHom.comp f) A ⟶ B :=
  (Rep.resFunctor f).map (innerConjResHom A g) ≫ φ

/-- Defining factorization of `conjResHom` through `innerConjResHom`. -/
theorem conjResHom_def {A : Rep.{u} k G} {B : Rep.{u} k H}
    (f : H →* G) (φ : Rep.res f A ⟶ B) (g : G) :
    conjResHom f φ g = (Rep.resFunctor f).map (innerConjResHom A g) ≫ φ := (rfl)

@[simp] theorem conjResHom_hom_toLinearMap {A : Rep.{u} k G} {B : Rep.{u} k H}
    (f : H →* G) (φ : Rep.res f A ⟶ B) (g : G) :
    (dsimp% only (conjResHom f φ g).hom.toLinearMap) = φ.hom.toLinearMap ∘ₗ A.ρ g := (rfl)

/-- `conjResHom f φ g` evaluates at `a : A` to `φ.hom (A.ρ g a)`. -/
@[simp, grind =] theorem conjResHom_hom_apply {A : Rep.{u} k G} {B : Rep.{u} k H}
    (f : H →* G) (φ : Rep.res f A ⟶ B) (g : G) (a : A) :
    (dsimp% only ((conjResHom f φ g).hom a)) = φ.hom (A.ρ g a) := (rfl)

/-! ### Standard-resolution right-translation homotopy and triviality of inner automorphisms -/

private lemma val_succAbove_cases {m : ℕ} (p : Fin (m + 1)) (i : Fin m) :
    (i.val < p.val ∧ (p.succAbove i).val = i.val) ∨
      (p.val ≤ i.val ∧ (p.succAbove i).val = i.val + 1) := by
  by_cases h : i.val < p.val
  · exact .inl ⟨h, by rw [Fin.succAbove_of_castSucc_lt p i (Fin.lt_def.2 h), Fin.val_castSucc]⟩
  · have hle := Nat.not_lt.1 h
    exact .inr ⟨hle, by rw [Fin.succAbove_of_le_castSucc p i (Fin.le_iff_val_le_val.2 hle),
      Fin.val_succ]⟩

private lemma fin_sum_castSucc_sub_succ {M : Type*} [AddCommGroup M] :
    ∀ (m : ℕ) (F : Fin (m + 2) → M),
      (∑ j : Fin (m + 1), (F j.castSucc - F j.succ)) = F 0 - F (Fin.last (m + 1))
  | 0, _ => by rw [Fin.sum_univ_one]; rfl
  | m + 1, F => by
    rw [Fin.sum_univ_castSucc]
    have hsum : (∑ i : Fin (m + 1), (F i.castSucc.castSucc - F i.castSucc.succ)) =
        F 0 - F (Fin.last (m + 1)).castSucc :=
      (Finset.sum_congr rfl fun i _ ↦ by
        rw [show i.castSucc.succ = i.succ.castSucc from Fin.ext rfl]).trans
        (fin_sum_castSucc_sub_succ m (fun q ↦ F q.castSucc))
    rw [hsum, Fin.succ_last]; abel

private def prismOffDiagEquiv (n : ℕ) :
    Fin (n + 2) × Fin (n + 1) ≃ Fin (n + 2) × Fin (n + 1) where
  toFun ub :=
    if h : ub.1.val ≤ ub.2.val then (ub.2.succ, ⟨ub.1.val, Nat.lt_of_le_of_lt h ub.2.isLt⟩)
    else (ub.2.castSucc, ⟨ub.1.val - 1, by omega⟩)
  invFun ja := if h : ja.2.val < ja.1.val then (ja.2.castSucc, ⟨ja.1.val - 1, by omega⟩)
    else (ja.2.succ, ⟨ja.1.val, by omega⟩)
  left_inv := fun ⟨u, b⟩ ↦ by
    by_cases h : u.val ≤ b.val
    · simp only [h, ↓reduceDIte, Fin.val_succ, Nat.lt_succ_of_le h]; ext <;> simp
    · have h2 : ¬ u.val - 1 < b.val := by omega
      simp only [h, ↓reduceDIte, Fin.val_castSucc, h2]
      exact Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp))
  right_inv := fun ⟨j, a⟩ ↦ by
    by_cases h : a.val < j.val
    · have h2 : a.val ≤ j.val - 1 := by omega
      simp only [h, ↓reduceDIte, Fin.val_castSucc, h2]
      exact Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp))
    · have h2 : ¬ a.val + 1 ≤ j.val := by omega
      simp only [h, ↓reduceDIte, Fin.val_succ, h2]; ext <;> simp

variable (G) in
/-- `G`-equivariant right-translation `(x₀, …, xₙ) ↦ (x₀ * g, …, xₙ * g)` on `(n + 1)`-tuples. -/
def rightMulActionHom (g : G) (n : ℕ) : (Fin (n + 1) → G) →ₑ[MonoidHom.id G] (Fin (n + 1) → G) where
  toFun x i := x i * g
  map_smul' h x := by ext i; exact mul_assoc h (x i) g

/-- Defining expression for `rightMulActionHom`. -/
theorem rightMulActionHom_def (g : G) (n : ℕ) : rightMulActionHom G g n =
    { toFun := fun x i ↦ x i * g, map_smul' := fun h x ↦ by ext i; exact mul_assoc h (x i) g } :=
  (rfl)

@[simp, grind =] theorem rightMulActionHom_apply (g : G) (n : ℕ) (x : Fin (n + 1) → G)
    (i : Fin (n + 1)) : rightMulActionHom G g n x i = x i * g := (rfl)

@[simp] theorem rightMulActionHom_toFun (g : G) (n : ℕ) (x : Fin (n + 1) → G) :
    (rightMulActionHom G g n).toFun x = fun i ↦ x i * g := (rfl)

variable (k G) in
/-- `k[G]`-linear chain endomorphism of `Rep.standardComplex k G` induced by pointwise right
multiplication `(x₀, …, xₙ) ↦ (x₀ * g, …, xₙ * g)` on standard generators. -/
noncomputable def standardComplexRightMul (g : G) :
    Rep.standardComplex k G ⟶ Rep.standardComplex k G where
  f m := (rightMulActionHom G g m).toRepRes
  comm' i j hij := by
    subst i; refine Rep.ofMulAction_hom_ext (X := Fin (j + 2) → G) fun x ↦ ?_
    change ((Rep.standardComplex k G).d (j + 1) j).hom.toLinearMap
        (((rightMulActionHom G g (j + 1)).toRepRes).hom.toLinearMap (MonoidAlgebra.single x 1)) =
      ((rightMulActionHom G g j).toRepRes).hom.toLinearMap
        (((Rep.standardComplex k G).d (j + 1) j).hom.toLinearMap (MonoidAlgebra.single x 1))
    rw [Rep.standardComplex.d_eq, MulActionHom.toRepRes_hom_toLinearMap,
      MulActionHom.toRepRes_hom_toLinearMap]
    change Rep.standardComplex.d k G (j + 1) (MonoidAlgebra.mapDomainLinearMap k k
        (rightMulActionHom G g (j + 1)).toFun (MonoidAlgebra.single x 1)) =
      MonoidAlgebra.mapDomainLinearMap k k (rightMulActionHom G g j).toFun
        (Rep.standardComplex.d k G (j + 1) (MonoidAlgebra.single x 1))
    simp [Rep.standardComplex.d_of, Function.comp_def]

/-- Degree-`n` component of `standardComplexRightMul`. -/
theorem standardComplexRightMul_f (g : G) (n : ℕ) :
    (standardComplexRightMul k G g).f n = (rightMulActionHom G g n).toRepRes := (rfl)

@[simp, grind =] theorem standardComplexRightMul_f_hom_single (g : G) (n : ℕ)
    (x : Fin (n + 1) → G) (r : k) :
    ((standardComplexRightMul k G g).f n).hom (MonoidAlgebra.single x r) =
      MonoidAlgebra.single (fun i ↦ x i * g) r :=
  MulActionHom.toRepRes_hom_single (rightMulActionHom G g n) x r

/-- Right multiplication on `Rep.standardComplex k G` preserves `Rep.standardComplex.ε k G`. -/
@[simp, reassoc] theorem standardComplexRightMul_zero_comp_ε (g : G) :
    (standardComplexRightMul k G g).f 0 ≫ Rep.standardComplex.ε k G =
      Rep.standardComplex.ε k G := by
  rw [TauCeti.Rep.standardComplex.ε_eq_permutationAugmentation, standardComplexRightMul_f]
  exact MulActionHom.toRepRes_comp_permutationAugmentation (rightMulActionHom G g 0)

/-- Right multiplication on `Rep.standardComplex k G` preserves `(Rep.standardResolution k G).π`
in degree `0`. -/
@[reassoc (attr := simp)] theorem standardComplexRightMul_zero_comp_π (g : G) :
    (standardComplexRightMul k G g).f 0 ≫ (Rep.standardResolution k G).π.f 0 =
      (Rep.standardResolution k G).π.f 0 := by
  refine Rep.ofMulAction_hom_ext (X := Fin 1 → G) fun x ↦ ?_
  exact ((congrArg ((Rep.standardResolution k G).π.f 0).hom
    (standardComplexRightMul_f_hom_single g 0 x 1)).trans
      (TauCeti.Rep.standardResolution_π_f_zero_single _ 1)).trans
      (TauCeti.Rep.standardResolution_π_f_zero_single x 1).symm

variable (G) in
/-- `G`-equivariant `j`-th prism tuple map sending `(x₀, …, xₙ)` to
`(x₀, …, xⱼ, xⱼ * g, …, xₙ * g)`. -/
def standardPrismTuple (g : G) (n : ℕ) (j : Fin (n + 1)) :
    (Fin (n + 1) → G) →ₑ[MonoidHom.id G] (Fin (n + 2) → G) where
  toFun x i := if h : i.val ≤ j.val then x ⟨i.val, Nat.lt_of_le_of_lt h j.isLt⟩
    else x ⟨i.val - 1, by omega⟩ * g
  map_smul' h x := by ext i; by_cases hi : i.val ≤ j.val <;> simp [hi, mul_assoc]

/-- Defining expression for `standardPrismTuple`. -/
theorem standardPrismTuple_def (g : G) (n : ℕ) (j : Fin (n + 1)) :
    standardPrismTuple G g n j =
      { toFun := fun x i ↦ if h : i.val ≤ j.val then x ⟨i.val, Nat.lt_of_le_of_lt h j.isLt⟩
          else x ⟨i.val - 1, by omega⟩ * g
        map_smul' := fun h x ↦ by ext i; by_cases hi : i.val ≤ j.val <;> simp [hi, mul_assoc] } :=
  (rfl)

@[simp, grind =] theorem standardPrismTuple_apply (g : G) (n : ℕ) (j : Fin (n + 1))
    (x : Fin (n + 1) → G) (i : Fin (n + 2)) :
    standardPrismTuple G g n j x i = if h : i.val ≤ j.val then
      x ⟨i.val, Nat.lt_of_le_of_lt h j.isLt⟩ else x ⟨i.val - 1, by omega⟩ * g := (rfl)

variable (k G) in
/-- Explicit `k[G]`-linear prism operator `sₙ : Pₙ(G) ⟶ Pₙ₊₁(G)` on `Rep.standardComplex k G`,
sending `(x₀, …, xₙ)` to `∑ j : Fin (n + 1), (-1)^j • (x₀, …, xⱼ, xⱼ * g, …, xₙ * g)`. -/
noncomputable def standardComplexPrism (g : G) (n : ℕ) :
    (Rep.standardComplex k G).X n ⟶ (Rep.standardComplex k G).X (n + 1) :=
  ∑ j : Fin (n + 1), (-1 : k) ^ j.val •
    ((standardPrismTuple G g n j).toRepRes :
      (Rep.standardComplex k G).X n ⟶ (Rep.standardComplex k G).X (n + 1))

/-- Defining expression for `standardComplexPrism`. -/
theorem standardComplexPrism_def (g : G) (n : ℕ) : standardComplexPrism k G g n =
    ∑ j : Fin (n + 1), (-1 : k) ^ j.val • ((standardPrismTuple G g n j).toRepRes :
      (Rep.standardComplex k G).X n ⟶ (Rep.standardComplex k G).X (n + 1)) := (rfl)

@[simp, grind =] theorem standardComplexPrism_hom_single (g : G) (n : ℕ)
    (x : Fin (n + 1) → G) (r : k) :
    (standardComplexPrism k G g n).hom (MonoidAlgebra.single x r) =
      ∑ j : Fin (n + 1),
        MonoidAlgebra.single (standardPrismTuple G g n j x) (r * (-1 : k) ^ j.val) := by
  change (∑ j : Fin (n + 1), (-1 : k) ^ j.val •
      ((standardPrismTuple G g n j).toRepRes :
        (Rep.standardComplex k G).X n ⟶ (Rep.standardComplex k G).X (n + 1))).hom
      (MonoidAlgebra.single x r) = _
  rw [Rep.sum_hom, Representation.IntertwiningMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsmul : ((-1 : k) ^ j.val • ((standardPrismTuple G g n j).toRepRes :
      (Rep.standardComplex k G).X n ⟶ (Rep.standardComplex k G).X (n + 1))).hom
      (MonoidAlgebra.single x r) = (-1 : k) ^ j.val •
        ((standardPrismTuple G g n j).toRepRes (k := k)).hom (MonoidAlgebra.single x r) := rfl
  rw [hsmul, MulActionHom.toRepRes_hom_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_comm]
  rfl

/-- Degree-`0` chain-homotopy boundary equation `∂₁ ∘ s₀ = R_{g, 0} - id` for
`standardComplexPrism`. -/
theorem standardComplexPrism_zero_comp_d (g : G) :
    standardComplexPrism k G g 0 ≫ (Rep.standardComplex k G).d 1 0 =
      (standardComplexRightMul k G g).f 0 - 𝟙 ((Rep.standardComplex k G).X 0) := by
  refine Rep.ofMulAction_hom_ext (X := Fin 1 → G) fun x ↦ ?_
  change ((Rep.standardComplex k G).d 1 0).hom.toLinearMap
      ((standardComplexPrism k G g 0).hom (MonoidAlgebra.single x 1)) =
    (((rightMulActionHom G g 0).toRepRes :
      (Rep.standardComplex k G).X 0 ⟶ (Rep.standardComplex k G).X 0) - 𝟙 _).hom
      (MonoidAlgebra.single x 1)
  rw [Rep.standardComplex.d_eq, standardComplexPrism_hom_single, Fin.sum_univ_one]
  change Rep.standardComplex.d k G 1
      (MonoidAlgebra.single (standardPrismTuple G g 0 0 x) (1 * (-1 : k) ^ (0 : Fin 1).val)) =
    ((rightMulActionHom G g 0).toRepRes).hom (MonoidAlgebra.single x 1) - MonoidAlgebra.single x 1
  rw [Fin.val_zero, pow_zero, mul_one, Rep.standardComplex.d_of, Fin.sum_univ_two,
    MulActionHom.toRepRes_hom_single]
  have h0 : standardPrismTuple G g 0 0 x ∘ (0 : Fin 2).succAbove =
      (rightMulActionHom G g 0).toFun x := by ext i; rw [Fin.eq_zero i]; rfl
  have h1 : standardPrismTuple G g 0 0 x ∘ (1 : Fin 2).succAbove = x := by
    ext i; rw [Fin.eq_zero i]; rfl
  rw [h0, h1, Fin.val_zero, pow_zero, Fin.val_one, pow_one,
    show (-1 : k) = -(1 : k) from rfl, MonoidAlgebra.single_neg, sub_eq_add_neg]

private lemma prismTuple_comp_offDiag_le {g : G} {n : ℕ} (x : Fin (n + 2) → G)
    {u : Fin (n + 2)} {b : Fin (n + 1)} (hub : u.val ≤ b.val) :
    standardPrismTuple G g (n + 1) b.succ x ∘ u.castSucc.succAbove =
      standardPrismTuple G g n b (x ∘ u.succAbove) := by
  ext i; have hv := val_succAbove_cases u.castSucc i; rw [Fin.val_castSucc] at hv
  simp only [Function.comp_apply, standardPrismTuple_apply, Fin.val_succ]
  split_ifs with h1 h2 h2 <;> try omega
  · have hv2 := val_succAbove_cases u ⟨i.val, Nat.lt_of_le_of_lt h2 b.isLt⟩
    exact congrArg x (Fin.ext (by dsimp only at hv2 ⊢; omega))
  · have hv2 := val_succAbove_cases u ⟨i.val - 1, by omega⟩
    exact congrArg (· * g) (congrArg x (Fin.ext (by dsimp only at hv2 ⊢; omega)))

private lemma prismTuple_comp_offDiag_gt {g : G} {n : ℕ} (x : Fin (n + 2) → G)
    {u : Fin (n + 2)} {b : Fin (n + 1)} (hub : ¬ u.val ≤ b.val) :
    standardPrismTuple G g (n + 1) b.castSucc x ∘ u.succ.succAbove =
      standardPrismTuple G g n b (x ∘ u.succAbove) := by
  ext i; have hv := val_succAbove_cases u.succ i; rw [Fin.val_succ] at hv
  simp only [Function.comp_apply, standardPrismTuple_apply, Fin.val_castSucc]
  split_ifs with h1 h2 h2 <;> try omega
  · have hv2 := val_succAbove_cases u ⟨i.val, Nat.lt_of_le_of_lt h2 b.isLt⟩
    exact congrArg x (Fin.ext (by dsimp only at hv2 ⊢; omega))
  · have hv2 := val_succAbove_cases u ⟨i.val - 1, by omega⟩
    exact congrArg (· * g) (congrArg x (Fin.ext (by dsimp only at hv2 ⊢; omega)))

/-- Positive-degree chain-homotopy boundary equation `∂_{n+2} ∘ s_{n+1} + s_n ∘ ∂_{n+1} =
R_{g, n+1} - id` for `standardComplexPrism`. -/
theorem standardComplexPrism_succ_comp_d_add_d_comp (g : G) (n : ℕ) :
    standardComplexPrism k G g (n + 1) ≫ (Rep.standardComplex k G).d (n + 2) (n + 1) +
        (Rep.standardComplex k G).d (n + 1) n ≫ standardComplexPrism k G g n =
      (standardComplexRightMul k G g).f (n + 1) - 𝟙 ((Rep.standardComplex k G).X (n + 1)) := by
  refine Rep.ofMulAction_hom_ext (X := Fin (n + 2) → G) fun x ↦ ?_
  let M : Fin (n + 2) → Fin (n + 3) → MonoidAlgebra k (Fin (n + 2) → G) := fun j p ↦
    MonoidAlgebra.single (standardPrismTuple G g (n + 1) j x ∘ p.succAbove)
      ((-1 : k) ^ (j.val + p.val))
  let W : Fin (n + 3) → MonoidAlgebra k (Fin (n + 2) → G) := fun q ↦
    MonoidAlgebra.single (fun i : Fin (n + 2) ↦ if i.val < q.val then x i else x i * g) 1
  have hL : (((Rep.standardComplex k G).d (n + 2) (n + 1)).hom.toLinearMap
      ((standardComplexPrism k G g (n + 1)).hom (MonoidAlgebra.single x 1)) :
        MonoidAlgebra k (Fin (n + 2) → G)) = ∑ j : Fin (n + 2), ∑ p : Fin (n + 3), M j p := by
    rw [Rep.standardComplex.d_eq, standardComplexPrism_hom_single]
    change Rep.standardComplex.d k G (n + 2) (∑ j : Fin (n + 2),
      MonoidAlgebra.single (standardPrismTuple G g (n + 1) j x) (1 * (-1 : k) ^ j.val)) = _
    rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_mul, Rep.standardComplex.d_single]
    exact Finset.sum_congr rfl fun p _ ↦ by dsimp only [M]; rw [pow_add]
  have hR : ((standardComplexPrism k G g n).hom
      (((Rep.standardComplex k G).d (n + 1) n).hom.toLinearMap (MonoidAlgebra.single x 1)) :
        MonoidAlgebra k (Fin (n + 2) → G)) = ∑ u : Fin (n + 2), ∑ b : Fin (n + 1),
          MonoidAlgebra.single (standardPrismTuple G g n b (x ∘ u.succAbove))
            ((-1 : k) ^ (u.val + b.val)) := by
    rw [Rep.standardComplex.d_eq]
    change (standardComplexPrism k G g n).hom.toLinearMap
      (Rep.standardComplex.d k G (n + 1) (MonoidAlgebra.single x 1)) = _
    rw [Rep.standardComplex.d_of, map_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    change (standardComplexPrism k G g n).hom
      (MonoidAlgebra.single (x ∘ u.succAbove) ((-1 : k) ^ u.val)) = _
    rw [standardComplexPrism_hom_single]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [pow_add]
  have hRHS : ((((standardComplexRightMul k G g).f (n + 1) -
      𝟙 ((Rep.standardComplex k G).X (n + 1))).hom (MonoidAlgebra.single x 1)) :
        MonoidAlgebra k (Fin (n + 2) → G)) =
      MonoidAlgebra.single (fun i ↦ x i * g) 1 - MonoidAlgebra.single x 1 := by
    change ((standardComplexRightMul k G g).f (n + 1)).hom (MonoidAlgebra.single x 1) -
      MonoidAlgebra.single x 1 = _
    rw [standardComplexRightMul_f_hom_single]; rfl
  have hsplit : (∑ j : Fin (n + 2), ∑ p : Fin (n + 3), M j p) =
      (∑ j : Fin (n + 2), (W j.castSucc - W j.succ)) +
        ∑ j : Fin (n + 2), ∑ a : Fin (n + 1), M j (j.castSucc.succAbove (j.succAbove a)) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_succAbove (M j) j.castSucc,
      Fin.sum_univ_succAbove (fun q ↦ M j (j.castSucc.succAbove q)) j,
      Fin.succAbove_of_le_castSucc _ _ (le_refl _), ← add_assoc]; congr 1
    have hd1 : M j j.castSucc = W j.castSucc := by
      dsimp only [M, W]; rw [Fin.val_castSucc, ← two_mul, pow_mul, neg_one_sq, one_pow]
      congr 1; ext i; have hv := val_succAbove_cases j.castSucc i; rw [Fin.val_castSucc] at hv
      simp only [Function.comp_apply, standardPrismTuple_apply]
      split_ifs with h1 h2 h2 <;> try omega
      · exact congrArg x (Fin.ext (by dsimp only; omega))
      · exact congrArg (· * g) (congrArg x (Fin.ext (by dsimp only; omega)))
    have hd2 : M j j.succ = -W j.succ := by
      dsimp only [M, W]
      have hpow : (-1 : k) ^ (j.val + j.succ.val) = -1 := by
        rw [Fin.val_succ, ← add_assoc, ← two_mul, pow_add, pow_mul, neg_one_sq, one_pow,
          pow_one, one_mul]
      rw [hpow, show (-1 : k) = -(1 : k) from rfl, MonoidAlgebra.single_neg]; congr 2; ext i
      have hv := val_succAbove_cases j.succ i; rw [Fin.val_succ] at hv
      simp only [Function.comp_apply, standardPrismTuple_apply, Fin.val_succ]
      split_ifs with h1 h2 h2 <;> try omega
      · exact congrArg x (Fin.ext (by dsimp only; omega))
      · exact congrArg (· * g) (congrArg x (Fin.ext (by dsimp only; omega)))
    rw [hd1, hd2, sub_eq_add_neg]
  have hcancel : (∑ j : Fin (n + 2), ∑ a : Fin (n + 1),
        M j (j.castSucc.succAbove (j.succAbove a))) +
      (∑ u : Fin (n + 2), ∑ b : Fin (n + 1),
        MonoidAlgebra.single (standardPrismTuple G g n b (x ∘ u.succAbove))
          ((-1 : k) ^ (u.val + b.val))) = 0 := by
    let F : Fin (n + 2) × Fin (n + 1) → MonoidAlgebra k (Fin (n + 2) → G) :=
      fun ja ↦ M ja.1 (ja.1.castSucc.succAbove (ja.1.succAbove ja.2))
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
      ← Equiv.sum_comp (prismOffDiagEquiv n) F, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun ⟨u, b⟩ _ ↦ ?_
    dsimp only [prismOffDiagEquiv, Equiv.coe_fn_mk, F, M]
    by_cases hub : u.val ≤ b.val
    · simp only [hub, ↓reduceDIte]
      have hp : b.succ.castSucc.succAbove
          (b.succ.succAbove ⟨u.val, Nat.lt_of_le_of_lt hub b.isLt⟩) = u.castSucc := by
        have hv1 := val_succAbove_cases b.succ ⟨u.val, Nat.lt_of_le_of_lt hub b.isLt⟩
        have hv2 := val_succAbove_cases b.succ.castSucc
          (b.succ.succAbove ⟨u.val, Nat.lt_of_le_of_lt hub b.isLt⟩)
        exact Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc] at hv1 hv2 ⊢; omega)
      rw [hp, prismTuple_comp_offDiag_le x hub, Fin.val_succ, Fin.val_castSucc,
        show b.val + 1 + u.val = (u.val + b.val) + 1 by omega, pow_succ, mul_neg_one,
        MonoidAlgebra.single_neg, neg_add_cancel]
    · simp only [hub, ↓reduceDIte]
      have hp : b.castSucc.castSucc.succAbove
          (b.castSucc.succAbove ⟨u.val - 1, by omega⟩) = u.succ := by
        have hv1 := val_succAbove_cases b.castSucc ⟨u.val - 1, by omega⟩
        have hv2 := val_succAbove_cases b.castSucc.castSucc
          (b.castSucc.succAbove ⟨u.val - 1, by omega⟩)
        exact Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc] at hv1 hv2 ⊢; omega)
      rw [hp, prismTuple_comp_offDiag_gt x hub, Fin.val_castSucc, Fin.val_succ,
        show b.val + (u.val + 1) = (u.val + b.val) + 1 by omega, pow_succ, mul_neg_one,
        MonoidAlgebra.single_neg, neg_add_cancel]
  have hw0 : W 0 = MonoidAlgebra.single (fun i ↦ x i * g) 1 := rfl
  have hwl : W (Fin.last (n + 2)) = MonoidAlgebra.single x 1 := by
    dsimp only [W]; congr 1; ext i; exact ite_eq_left_iff.2 fun h ↦ (h i.isLt).elim
  have hmid : (∑ j : Fin (n + 2), ∑ p : Fin (n + 3), M j p) +
      (∑ u : Fin (n + 2), ∑ b : Fin (n + 1),
        MonoidAlgebra.single (standardPrismTuple G g n b (x ∘ u.succAbove))
          ((-1 : k) ^ (u.val + b.val))) =
      MonoidAlgebra.single (fun i ↦ x i * g) 1 - MonoidAlgebra.single x 1 := by
    rw [hsplit, fin_sum_castSucc_sub_succ (n + 1) W, add_assoc, hcancel, add_zero, hw0, hwl]
  exact ((congrArg₂ (· + ·) hL hR).trans hmid).trans hRHS.symm

variable (k G) in
/-- Explicit `k[G]`-linear prism chain homotopy from `standardComplexRightMul k G g` to the
identity chain map `𝟙 (Rep.standardComplex k G)` with components `standardComplexPrism k G g n`. -/
noncomputable def standardComplexPrismHomotopy (g : G) :
    Homotopy (standardComplexRightMul k G g) (𝟙 (Rep.standardComplex k G)) where
  hom i j := if h : i + 1 = j then standardComplexPrism k G g i ≫ eqToHom (by rw [h]) else 0
  zero i j hij := by change ¬ (i + 1 = j) at hij; simp [hij]
  comm i := by
    cases i with
    | zero =>
      rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, zero_add]
      simp only [↓reduceDIte, eqToHom_refl, Category.comp_id, HomologicalComplex.id_f]
      change _ = standardComplexPrism k G g 0 ≫ (Rep.standardComplex k G).d 1 0 + _
      rw [standardComplexPrism_zero_comp_d, sub_add_cancel]
    | succ n =>
      rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex]
      simp only [↓reduceDIte, eqToHom_refl, Category.comp_id, HomologicalComplex.id_f]
      rw [add_comm ((Rep.standardComplex k G).d (n + 1) n ≫ _),
        standardComplexPrism_succ_comp_d_add_d_comp, sub_add_cancel]

@[simp] theorem standardComplexPrismHomotopy_hom_succ (g : G) (n : ℕ) :
    (standardComplexPrismHomotopy k G g).hom n (n + 1) = standardComplexPrism k G g n := by
  simp [standardComplexPrismHomotopy]

/-- Cochain pullback on `Hom_{k[G]}(Rep.standardComplex k G, A)` along `(MulAut.conj g⁻¹,
innerConjResHom A g)` coincides with precomposition by `standardComplexRightMul k G g`. -/
theorem linearYonedaObjMap_innerConj_standardComplexMap (A : Rep.{u} k G) (g : G) :
    (MulAut.conj g⁻¹).toMonoidHom.linearYonedaObjMap (innerConjResHom A g)
        (MulAut.conj g⁻¹).toMonoidHom.standardComplexMap =
      (TauCeti.ChainComplex.linearYonedaFunctor k A).map (standardComplexRightMul k G g).op := by
  refine HomologicalComplex.hom_ext _ _ fun m ↦ ModuleCat.hom_ext <|
    LinearMap.ext fun (ψ : (Rep.standardComplex k G).X m ⟶ A) ↦ ?_
  have hL := (MulAut.conj g⁻¹).toMonoidHom.linearYonedaObjMap_f_apply (innerConjResHom A g)
    (MulAut.conj g⁻¹).toMonoidHom.standardComplexMap m ψ
  have hR := TauCeti.ChainComplex.linearYonedaFunctor_map_f_hom_apply k A
    (standardComplexRightMul k G g).op m ψ
  refine hL.trans (Eq.trans ?_ hR.symm)
  refine Rep.ofMulAction_hom_ext (X := Fin (m + 1) → G) fun x ↦ ?_
  change (innerConjResHom A g).hom
      (ψ.hom ((((MulAut.conj g⁻¹).toMonoidHom.standardComplexMap).f m).hom
        (MonoidAlgebra.single x 1))) =
    ψ.hom (((standardComplexRightMul k G g).f m).hom (MonoidAlgebra.single x 1))
  rw [MonoidHom.standardComplexMap_f, standardComplexRightMul_f]
  have hs1 := MulActionHom.toRepRes_hom_single (k := k)
    ((MulAut.conj g⁻¹).toMonoidHom.standardComplexMulActionHom m) x 1
  have hs2 := MulActionHom.toRepRes_hom_single (k := k) (rightMulActionHom G g m) x 1
  refine (congrArg (fun v ↦ (innerConjResHom A g).hom (ψ.hom v)) hs1).trans ?_
  refine Eq.trans ?_ (congrArg ψ.hom hs2).symm; rw [innerConjResHom_hom_apply]
  refine (Rep.hom_comm_apply ψ g _).symm.trans (congrArg ψ.hom ?_)
  change Representation.ofMulAction k G (Fin (m + 1) → G) g
      (MonoidAlgebra.single ((MulAut.conj g⁻¹).toMonoidHom ∘ x) 1) =
    MonoidAlgebra.single (fun i ↦ x i * g) 1
  rw [Representation.ofMulAction_single]; congr 1; ext i; simp [mul_assoc]

/-- Basis-tuple identity `(ψ ∘ R_{g, n})(x₀, …, xₙ) = ι_g (ψ (g⁻¹ x₀ g, …, g⁻¹ xₙ g))` for
homogeneous `k[G]`-linear `n`-cochains `ψ : (Rep.standardComplex k G).X n ⟶ A`. -/
theorem standardComplexRightMul_comp_hom_single (A : Rep.{u} k G) (g : G) (n : ℕ)
    (ψ : (Rep.standardComplex k G).X n ⟶ A) (x : Fin (n + 1) → G) :
    ((standardComplexRightMul k G g).f n ≫ ψ).hom (MonoidAlgebra.single x 1) =
      (innerConjResHom A g).hom
        (ψ.hom (MonoidAlgebra.single ((MulAut.conj g⁻¹).toMonoidHom ∘ x) 1)) := by
  have heq := congrArg
    (fun F ↦ (F.f n ψ : (Rep.standardComplex k G).X n ⟶ A).hom (MonoidAlgebra.single x 1))
    (linearYonedaObjMap_innerConj_standardComplexMap A g).symm
  have hL := (MulAut.conj g⁻¹).toMonoidHom.linearYonedaObjMap_f_apply (innerConjResHom A g)
    (MulAut.conj g⁻¹).toMonoidHom.standardComplexMap n ψ
  refine heq.trans ((congrArg (fun φ : (Rep.standardComplex k G).X n ⟶ A ↦
    φ.hom (MonoidAlgebra.single x 1)) hL).trans ?_)
  change (innerConjResHom A g).hom
      (ψ.hom ((((MulAut.conj g⁻¹).toMonoidHom.standardComplexMap).f n).hom
        (MonoidAlgebra.single x 1))) = _
  rw [MonoidHom.standardComplexMap_f]
  exact congrArg (fun v ↦ (innerConjResHom A g).hom (ψ.hom v))
    (MulActionHom.toRepRes_hom_single
      ((MulAut.conj g⁻¹).toMonoidHom.standardComplexMulActionHom n) x 1)

/-- Cochain homotopy on `(Rep.standardComplex k G).linearYonedaObj k A` from the cochain map
induced by `(MulAut.conj g⁻¹, innerConjResHom A g)` to the identity cochain map. -/
noncomputable def innerConjStandardCochainHomotopyId (A : Rep.{u} k G) (g : G) :
    Homotopy
      ((MulAut.conj g⁻¹).toMonoidHom.linearYonedaObjMap (innerConjResHom A g)
        (MulAut.conj g⁻¹).toMonoidHom.standardComplexMap)
      (𝟙 ((Rep.standardComplex k G).linearYonedaObj k A)) :=
  (Homotopy.ofEq (linearYonedaObjMap_innerConj_standardComplexMap A g)).trans <|
    ((standardComplexPrismHomotopy k G g).linearYonedaFunctorMap k A).trans <|
      Homotopy.ofEq (by rw [op_id, CategoryTheory.Functor.map_id]; rfl)

/-- Inner automorphisms act trivially on group cohomology in every degree `n : ℕ`: for any `g : G`
and `A : Rep k G`, `(MulAut.conj g⁻¹, innerConjResHom A g)` induces `𝟙 (groupCohomology A n)`. -/
theorem map_innerConj_eq_id (A : Rep.{u} k G) (g : G) (n : ℕ) :
    groupCohomology.map (MulAut.conj g⁻¹).toMonoidHom (innerConjResHom A g) n =
      𝟙 (groupCohomology A n) := by
  have hα : (((MulAut.conj g⁻¹).toMonoidHom).standardComplexMap (k := k)).f 0 ≫
      (Rep.resFunctor (MulAut.conj g⁻¹).toMonoidHom).map
        ((Rep.standardResolution k G).π.f 0) = (Rep.standardResolution k G).π.f 0 := by
    refine Rep.ofMulAction_hom_ext (X := Fin 1 → G) fun x ↦ ?_
    change ((Rep.standardResolution k G).π.f 0).hom
        (((((MulAut.conj g⁻¹).toMonoidHom).standardComplexMap (k := k)).f 0).hom
          (MonoidAlgebra.single x 1)) =
      ((Rep.standardResolution k G).π.f 0).hom (MonoidAlgebra.single x 1)
    rw [MonoidHom.standardComplexMap_f]
    exact ((congrArg ((Rep.standardResolution k G).π.f 0).hom
      (MulActionHom.toRepRes_hom_single
        (((MulAut.conj g⁻¹).toMonoidHom).standardComplexMulActionHom 0) x 1)).trans
        (TauCeti.Rep.standardResolution_π_f_zero_single _ 1)).trans
        (TauCeti.Rep.standardResolution_π_f_zero_single x 1).symm
  have hnat := ((MulAut.conj g⁻¹).toMonoidHom).groupCohomologyIso_inv_naturality
    (innerConjResHom A g) (Rep.standardResolution k G) (Rep.standardResolution k G)
    ((MulAut.conj g⁻¹).toMonoidHom).standardComplexMap hα n
  have hhom : HomologicalComplex.homologyMap
      (((MulAut.conj g⁻¹).toMonoidHom).linearYonedaObjMap (innerConjResHom A g)
        ((MulAut.conj g⁻¹).toMonoidHom).standardComplexMap) n =
      𝟙 (((Rep.standardResolution k G).complex.linearYonedaObj k A).homology n) :=
    ((innerConjStandardCochainHomotopyId A g).homologyMap_eq n).trans
      (HomologicalComplex.homologyMap_id _ n)
  exact (cancel_epi (groupCohomologyIso A n (Rep.standardResolution k G)).inv).1 <|
    hnat.symm.trans ((congrArg
      (· ≫ (groupCohomologyIso A n (Rep.standardResolution k G)).inv) hhom).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm))

/-- Conjugating `(f, φ)` by `g : G` via `conjResHom f φ g` preserves `Hⁿ(G, A) ⟶ Hⁿ(H, B)`. -/
theorem map_conjResHom {A : Rep.{u} k G} {B : Rep.{u} k H}
    (f : H →* G) (φ : Rep.res f A ⟶ B) (g : G) (n : ℕ) :
    groupCohomology.map ((MulAut.conj g⁻¹).toMonoidHom.comp f) (conjResHom f φ g) n =
      groupCohomology.map f φ n := by
  rw [conjResHom_def, groupCohomology.map_comp]
  exact (congrArg (· ≫ groupCohomology.map f φ n) (map_innerConj_eq_id A g n)).trans
    (Category.id_comp _)

/-- General conjugation invariance of group cohomology in every degree `n : ℕ`. -/
theorem map_eq_of_conj {A : Rep.{u} k G} {B : Rep.{u} k H}
    {f f' : H →* G} {φ : Rep.res f A ⟶ B} {φ' : Rep.res f' A ⟶ B} (g : G)
    (hf : ∀ h : H, f' h = g⁻¹ * f h * g) (hφ : ∀ a : A, φ'.hom a = φ.hom (A.ρ g a)) (n : ℕ) :
    groupCohomology.map f' φ' n = groupCohomology.map f φ n := by
  have hfeq : f' = (MulAut.conj g⁻¹).toMonoidHom.comp f := by
    ext h; simpa [MulAut.conj_apply] using hf h
  exact (groupCohomology.map_congr hfeq (by ext a; exact hφ a) n).trans (map_conjResHom f φ g n)

/-! ### Explicit low-degree coboundary formulas -/

/-- On `1`-cocycles `c ∈ Z¹(G, A)`, inner conjugation differs from `c` by `d₀₁ A (c g)`. -/
theorem coe_mapCocycles₁_innerConj_sub (A : Rep.{u} k G) (g : G) (c : cocycles₁ A) :
    ⇑(mapCocycles₁ (MulAut.conj g⁻¹).toMonoidHom (innerConjResHom A g) c - c) = d₀₁ A (c g) := by
  funext x
  change (mapCocycles₁ (MulAut.conj g⁻¹).toMonoidHom (innerConjResHom A g) c : G → A) x - c x =
    (d₀₁ A).hom (c g) x
  rw [TauCeti.groupCohomology.mapCocycles₁_apply, innerConjResHom_hom_apply, d₀₁_hom_apply]
  have h1 := (mem_cocycles₁_iff c).1 c.property g (g⁻¹ * x * g)
  have h2 := (mem_cocycles₁_iff c).1 c.property x g
  rw [show (MulAut.conj g⁻¹).toMonoidHom x = g⁻¹ * x * g by simp]
  rw [show g * (g⁻¹ * x * g) = x * g by group, h2] at h1
  linear_combination (norm := abel) -h1

/-- On `2`-cocycles `c ∈ Z²(G, A)`, inner conjugation differs from `c` by
`d₁₂ A (fun x ↦ c (g, g⁻¹ * x * g) - c (x, g))`. -/
theorem coe_mapCocycles₂_innerConj_sub (A : Rep.{u} k G) (g : G) (c : cocycles₂ A) :
    ⇑(mapCocycles₂ (MulAut.conj g⁻¹).toMonoidHom (innerConjResHom A g) c - c) =
      d₁₂ A (fun x ↦ c (g, g⁻¹ * x * g) - c (x, g)) := by
  funext ⟨x, y⟩
  change (mapCocycles₂ (MulAut.conj g⁻¹).toMonoidHom (innerConjResHom A g) c :
      G × G → A) (x, y) - c (x, y) =
    (d₁₂ A).hom (fun z ↦ c (g, g⁻¹ * z * g) - c (z, g)) (x, y)
  rw [TauCeti.groupCohomology.mapCocycles₂_apply, innerConjResHom_hom_apply, d₁₂_hom_apply,
    show (MulAut.conj g⁻¹).toMonoidHom x = g⁻¹ * x * g by simp,
    show (MulAut.conj g⁻¹).toMonoidHom y = g⁻¹ * y * g by simp, map_sub]
  have h1 := (mem_cocycles₂_iff c).1 c.property g (g⁻¹ * x * g) (g⁻¹ * y * g)
  have h2 := (mem_cocycles₂_iff c).1 c.property x g (g⁻¹ * y * g)
  have h3 := (mem_cocycles₂_iff c).1 c.property x y g
  rw [show g * (g⁻¹ * x * g) = x * g by group,
    show (g⁻¹ * x * g) * (g⁻¹ * y * g) = g⁻¹ * (x * y) * g by group] at h1
  rw [show g * (g⁻¹ * y * g) = y * g by group] at h2
  linear_combination (norm := abel) -h1 + h2 - h3

end CompatiblePairs

/-! ### Normal-subgroup conjugation action, quotient representation, and invariants -/

section NormalConjHom

variable {G : Type u} [Group G]

/-- Inverse conjugation `x ↦ g⁻¹ * x * g` on a normal subgroup `N : Subgroup G` as `N →* N`. -/
def normalConjHom (N : Subgroup G) [N.Normal] (g : G) : N →* N :=
  (MulAut.conjNormal g⁻¹).toMonoidHom

/-- Defining expression for `normalConjHom`. -/
theorem normalConjHom_def (N : Subgroup G) [N.Normal] (g : G) :
    normalConjHom N g = (MulAut.conjNormal g⁻¹).toMonoidHom := (rfl)

/-- `normalConjHom N g` sends `x : N` to the element of `N` with ambient coercion `g⁻¹ * x * g`. -/
@[simp, grind =] theorem coe_normalConjHom_apply (N : Subgroup G) [N.Normal] (g : G) (x : N) :
    (normalConjHom N g x : G) = g⁻¹ * (x : G) * g := by simp [normalConjHom]

@[simp, grind =] theorem normalConjHom_one (N : Subgroup G) [N.Normal] :
    normalConjHom N (1 : G) = MonoidHom.id N := by ext x; simp

@[simp, grind =] theorem normalConjHom_mul (N : Subgroup G) [N.Normal] (g h : G) :
    normalConjHom N (g * h) = (normalConjHom N h).comp (normalConjHom N g) := by
  ext x; simp [mul_assoc]

@[simp] theorem subtype_comp_normalConjHom (N : Subgroup G) [N.Normal] (g : G) :
    N.subtype.comp (normalConjHom N g) = (MulAut.conj g⁻¹).toMonoidHom.comp N.subtype := by
  ext x; simp

end NormalConjHom

section NormalSubgroup

variable {k G : Type u} [CommRing k] [Group G]

/-- Representation morphism `Res(normalConjHom N g)(Res_N A) ⟶ Res_N A` acting as `A.ρ g`. -/
noncomputable def normalConjResHom (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (g : G) :
    Rep.res (normalConjHom N g) (Rep.res N.subtype A) ⟶ Rep.res N.subtype A :=
  Rep.ofHom ⟨A.ρ g, fun x ↦ by
    ext a; simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, coe_normalConjHom_apply,
      ← Rep.ρ_mul]; congr 2; group⟩

/-- Defining expression for `normalConjResHom`. -/
theorem normalConjResHom_def (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (g : G) :
    normalConjResHom A N g = Rep.ofHom ⟨A.ρ g, fun x ↦ by
      ext a; simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, coe_normalConjHom_apply,
        ← Rep.ρ_mul]; congr 2; group⟩ := (rfl)

@[simp] theorem normalConjResHom_hom_toLinearMap (A : Rep.{u} k G) (N : Subgroup G) [N.Normal]
    (g : G) : (dsimp% only (normalConjResHom A N g).hom.toLinearMap) = A.ρ g := (rfl)

/-- `normalConjResHom A N g` evaluates at `a : A` to `A.ρ g a`. -/
@[simp, grind =] theorem normalConjResHom_hom_apply (A : Rep.{u} k G) (N : Subgroup G) [N.Normal]
    (g : G) (a : A) : (dsimp% only ((normalConjResHom A N g).hom a)) = A.ρ g a := (rfl)

/-- The `k`-linear endomorphism of `Hⁿ(N, Res_N A)` in `ModuleCat k` induced by conjugation by
`g : G` on `N` and `A.ρ g` on `A`. -/
noncomputable def conjActMap (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (g : G) (n : ℕ) :
    groupCohomology (Rep.res N.subtype A) n ⟶ groupCohomology (Rep.res N.subtype A) n :=
  groupCohomology.map (normalConjHom N g) (normalConjResHom A N g) n

/-- Defining expression for `conjActMap`. -/
theorem conjActMap_def (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (g : G) (n : ℕ) :
    conjActMap A N g n = groupCohomology.map (normalConjHom N g) (normalConjResHom A N g) n := (rfl)

/-- Conjugation by `1 : G` acts as the identity on `Hⁿ(N, Res_N A)`. -/
@[simp, grind =] theorem conjActMap_one (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (n : ℕ) :
    conjActMap A N 1 n = 𝟙 (groupCohomology (Rep.res N.subtype A) n) := by
  rw [conjActMap_def, ← groupCohomology.map_id (G := N) (B := Rep.res N.subtype A) n]
  refine groupCohomology.map_congr (normalConjHom_one N) ?_ n
  rw [normalConjResHom_hom_toLinearMap, map_one, Module.End.one_eq_id]; rfl

/-- Left-action composition law for normal-subgroup conjugation on cohomology. -/
@[reassoc] theorem conjActMap_mul (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (g h : G) (n : ℕ) :
    conjActMap A N (g * h) n = conjActMap A N h n ≫ conjActMap A N g n := by
  rw [conjActMap_def, conjActMap_def, conjActMap_def, ← groupCohomology.map_comp]
  exact groupCohomology.map_congr (normalConjHom_mul N g h) (by ext a; simp) n

@[simp, grind =] theorem conjActMap_mul_apply (A : Rep.{u} k G) (N : Subgroup G) [N.Normal]
    (g h : G) (n : ℕ) (x : groupCohomology (Rep.res N.subtype A) n) :
    (conjActMap A N (g * h) n).hom x =
      (conjActMap A N g n).hom ((conjActMap A N h n).hom x) := by
  rw [conjActMap_mul, ModuleCat.hom_comp, LinearMap.comp_apply]

/-- Every element `g ∈ N` acts trivially on `Hⁿ(N, Res_N A)` under `conjActMap`. -/
theorem conjActMap_eq_id_of_mem (A : Rep.{u} k G) (N : Subgroup G) [N.Normal]
    {g : G} (hg : g ∈ N) (n : ℕ) :
    conjActMap A N g n = 𝟙 (groupCohomology (Rep.res N.subtype A) n) := by
  rw [conjActMap_def, ← groupCohomology.map_id (G := N) (B := Rep.res N.subtype A) n]
  exact map_eq_of_conj (⟨g, hg⟩ : N) (fun y ↦ by ext; simp) (fun _ ↦ rfl) n

@[simp, grind =] theorem conjActMap_coe (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (x : N)
    (n : ℕ) : conjActMap A N (x : G) n = 𝟙 (groupCohomology (Rep.res N.subtype A) n) :=
  conjActMap_eq_id_of_mem A N x.property n

/-- Conjugation by `g : G` on `Hⁿ(N, Res_N A)` as a `k`-linear automorphism. -/
noncomputable def conjActLinearEquiv (A : Rep.{u} k G) (N : Subgroup G) [N.Normal]
    (g : G) (n : ℕ) :
    groupCohomology (Rep.res N.subtype A) n ≃ₗ[k] groupCohomology (Rep.res N.subtype A) n :=
  LinearEquiv.ofLinearMap (conjActMap A N g n).hom (conjActMap A N g⁻¹ n).hom
    (by rw [← ModuleCat.hom_comp, ← conjActMap_mul, mul_inv_cancel, conjActMap_one,
      ModuleCat.hom_id])
    (by rw [← ModuleCat.hom_comp, ← conjActMap_mul, inv_mul_cancel, conjActMap_one,
      ModuleCat.hom_id])

/-- Defining expression for `conjActLinearEquiv`. -/
theorem conjActLinearEquiv_def (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (g : G) (n : ℕ) :
    (conjActLinearEquiv A N g n).toLinearMap = (conjActMap A N g n).hom := (rfl)

@[simp, grind =] theorem conjActLinearEquiv_apply (A : Rep.{u} k G) (N : Subgroup G) [N.Normal]
    (g : G) (n : ℕ) (x : groupCohomology (Rep.res N.subtype A) n) :
    conjActLinearEquiv A N g n x = (conjActMap A N g n).hom x := (rfl)

@[simp, grind =] theorem conjActLinearEquiv_symm (A : Rep.{u} k G) (N : Subgroup G) [N.Normal]
    (g : G) (n : ℕ) :
    (conjActLinearEquiv A N g n).symm = conjActLinearEquiv A N g⁻¹ n := LinearEquiv.ext fun _ ↦ rfl

/-- Conjugation by `1 : G` induces the identity `k`-linear equivalence on `Hⁿ(N, Res_N A)`. -/
@[simp, grind =] theorem conjActLinearEquiv_one (A : Rep.{u} k G) (N : Subgroup G) [N.Normal]
    (n : ℕ) :
    conjActLinearEquiv A N 1 n = LinearEquiv.refl k (groupCohomology (Rep.res N.subtype A) n) := by
  ext x; simp

/-- Group multiplication law for `conjActLinearEquiv`. -/
theorem conjActLinearEquiv_mul (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (g h : G) (n : ℕ) :
    conjActLinearEquiv A N (g * h) n =
      (conjActLinearEquiv A N h n).trans (conjActLinearEquiv A N g n) := by ext x; simp

/-- Elements of `N` induce the identity `k`-linear automorphism on `Hⁿ(N, Res_N A)`. -/
theorem conjActLinearEquiv_of_mem (A : Rep.{u} k G) (N : Subgroup G) [N.Normal]
    {g : G} (hg : g ∈ N) (n : ℕ) :
    conjActLinearEquiv A N g n = LinearEquiv.refl k (groupCohomology (Rep.res N.subtype A) n) := by
  ext x; simp [conjActMap_eq_id_of_mem A N hg n]

/-- Group homomorphism `G →* (Hⁿ(N, Res_N A) ≃ₗ[k] Hⁿ(N, Res_N A))` via `conjActLinearEquiv`. -/
noncomputable def conjActLinearEquivHom (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (n : ℕ) :
    G →* (groupCohomology (Rep.res N.subtype A) n ≃ₗ[k] groupCohomology (Rep.res N.subtype A) n) :=
  { toFun g := conjActLinearEquiv A N g n, map_one' := conjActLinearEquiv_one A N n,
    map_mul' g h := conjActLinearEquiv_mul A N g h n }

@[simp, grind =] theorem conjActLinearEquivHom_apply (A : Rep.{u} k G) (N : Subgroup G) [N.Normal]
    (n : ℕ) (g : G) (x : groupCohomology (Rep.res N.subtype A) n) :
    conjActLinearEquivHom A N n g x = (conjActMap A N g n).hom x := (rfl)

/-- The `k`-linear representation of `G` on `Hⁿ(N, Res_N A)` defined by `conjActMap`. -/
noncomputable def cohomologyConjRepresentation (A : Rep.{u} k G) (N : Subgroup G) [N.Normal]
    (n : ℕ) : Representation k G (groupCohomology (Rep.res N.subtype A) n) where
  toFun g := (conjActMap A N g n).hom
  map_one' := by rw [conjActMap_one, ModuleCat.hom_id, Module.End.one_eq_id]
  map_mul' g h := by rw [conjActMap_mul, ModuleCat.hom_comp, Module.End.mul_eq_comp]

@[simp, grind =] theorem cohomologyConjRepresentation_apply (A : Rep.{u} k G) (N : Subgroup G)
    [N.Normal] (n : ℕ) (g : G) (x : groupCohomology (Rep.res N.subtype A) n) :
    cohomologyConjRepresentation A N n g x = (conjActMap A N g n).hom x := (rfl)

/-- The restriction of `cohomologyConjRepresentation A N n` to `N` is trivial. -/
instance instIsTrivialCompCohomologyConjRepresentation (A : Rep.{u} k G) (N : Subgroup G)
    [N.Normal] (n : ℕ) :
    Representation.IsTrivial ((cohomologyConjRepresentation A N n).comp N.subtype) where
  out x := by ext y; simp

/-- Representation of `G ⧸ N` on `Hⁿ(N, Res_N A)` descended from `cohomologyConjRepresentation`. -/
noncomputable abbrev quotientCohomologyRep (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (n : ℕ) :
    Rep.{u} k (G ⧸ N) := Rep.of ((cohomologyConjRepresentation A N n).ofQuotient N)

/-- On `(g : G ⧸ N)`, `quotientCohomologyRep A N n` acts as `(conjActMap A N g n).hom`. -/
@[simp, grind =] theorem quotientCohomologyRep_ρ_mk (A : Rep.{u} k G) (N : Subgroup G) [N.Normal]
    (n : ℕ) (g : G) :
    (dsimp% only ((quotientCohomologyRep A N n).ρ (g : G ⧸ N))) = (conjActMap A N g n).hom :=
  LinearMap.ext (Representation.ofQuotient_coe_apply (cohomologyConjRepresentation A N n) N g)

/-- The submodule `Hⁿ(N, A)^{G/N}` of conjugation-invariant classes in `Hⁿ(N, Res_N A)`. -/
@[expose] noncomputable def conjInvariants (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (n : ℕ) :
    Submodule k (groupCohomology (Rep.res N.subtype A) n) :=
  (quotientCohomologyRep A N n).ρ.invariants

/-- Defining expression for `groupCohomology.conjInvariants`. -/
theorem conjInvariants_def (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (n : ℕ) :
    conjInvariants A N n = (quotientCohomologyRep A N n).ρ.invariants := rfl

/-- Membership in `conjInvariants A N n` characterized via all elements `g : G`. -/
@[simp, grind =] theorem mem_conjInvariants_iff (A : Rep.{u} k G) (N : Subgroup G) [N.Normal]
    (n : ℕ) (x : groupCohomology (Rep.res N.subtype A) n) :
    x ∈ conjInvariants A N n ↔ ∀ g : G, (conjActMap A N g n).hom x = x := by
  change (∀ q : G ⧸ N, (quotientCohomologyRep A N n).ρ q x = x) ↔
    ∀ g : G, (conjActMap A N g n).hom x = x
  refine ⟨fun h g ↦ by simpa using h (g : G ⧸ N), fun h q ↦ ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q; simpa using h g

/-- Membership in `conjInvariants A N n` characterized via quotient elements `q : G ⧸ N`. -/
@[grind =] theorem mem_conjInvariants_iff_forall_quotient (A : Rep.{u} k G) (N : Subgroup G)
    [N.Normal] (n : ℕ) (x : groupCohomology (Rep.res N.subtype A) n) :
    x ∈ conjInvariants A N n ↔ ∀ q : G ⧸ N, (quotientCohomologyRep A N n).ρ q x = x := Iff.rfl

@[reassoc (attr := simp)] theorem map_subtype_comp_conjActMap (A : Rep.{u} k G) (N : Subgroup G)
    [N.Normal] (g : G) (n : ℕ) :
    groupCohomology.map N.subtype (𝟙 (Rep.res N.subtype A)) n ≫ conjActMap A N g n =
      groupCohomology.map N.subtype (𝟙 (Rep.res N.subtype A)) n := by
  rw [conjActMap_def, ← groupCohomology.map_comp]
  exact map_eq_of_conj g (fun y ↦ by simp) (fun _ ↦ rfl) n

/-- Every restricted cohomology class coming from `Hⁿ(G, A)` lies in `conjInvariants A N n`. -/
theorem res_mem_conjInvariants (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (n : ℕ)
    (x : groupCohomology A n) :
    (groupCohomology.map N.subtype (𝟙 (Rep.res N.subtype A)) n).hom x ∈ conjInvariants A N n :=
  (mem_conjInvariants_iff A N n _).2 fun g ↦ congr(($(map_subtype_comp_conjActMap A N g n)).hom x)

/-- Restriction morphism `Hⁿ(G, A) ⟶ Hⁿ(N, A)^{G/N}` with codomain `conjInvariants A N n`. -/
noncomputable def resToConjInvariants (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (n : ℕ) :
    groupCohomology A n ⟶ ModuleCat.of k (conjInvariants A N n) :=
  ModuleCat.ofHom <| (groupCohomology.map N.subtype (𝟙 (Rep.res N.subtype A)) n).hom.codRestrict
    (conjInvariants A N n) (res_mem_conjInvariants A N n)

/-- Defining expression for `groupCohomology.resToConjInvariants`. -/
theorem resToConjInvariants_def (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (n : ℕ) :
    resToConjInvariants A N n = ModuleCat.ofHom
      ((groupCohomology.map N.subtype (𝟙 (Rep.res N.subtype A)) n).hom.codRestrict
        (conjInvariants A N n) (res_mem_conjInvariants A N n)) := (rfl)

@[simp, grind =] theorem coe_resToConjInvariants_apply (A : Rep.{u} k G) (N : Subgroup G)
    [N.Normal] (n : ℕ) (x : groupCohomology A n) :
    ((resToConjInvariants A N n).hom x : groupCohomology (Rep.res N.subtype A) n) =
      (groupCohomology.map N.subtype (𝟙 (Rep.res N.subtype A)) n).hom x := (rfl)

/-- Composing `resToConjInvariants A N n` with the submodule inclusion recovers restriction. -/
@[reassoc (attr := simp)] theorem resToConjInvariants_comp_subtype (A : Rep.{u} k G)
    (N : Subgroup G) [N.Normal] (n : ℕ) :
    resToConjInvariants A N n ≫ ModuleCat.ofHom (conjInvariants A N n).subtype =
      groupCohomology.map N.subtype (𝟙 (Rep.res N.subtype A)) n := by ext x; rfl

/-! ### Naturality in `G`-equivariant coefficient morphisms -/

/-- Naturality of `normalConjResHom` with respect to a `G`-equivariant morphism `ψ : A ⟶ B`. -/
@[reassoc] theorem normalConjResHom_naturality {A B : Rep.{u} k G} (ψ : A ⟶ B) (N : Subgroup G)
    [N.Normal] (g : G) :
    (Rep.resFunctor (normalConjHom N g)).map ((Rep.resFunctor N.subtype).map ψ) ≫
        normalConjResHom B N g =
      normalConjResHom A N g ≫ (Rep.resFunctor N.subtype).map ψ := by
  ext a; exact (Rep.hom_comm_apply ψ g a).symm

/-- Naturality of `conjActMap` with respect to a `G`-equivariant morphism `ψ : A ⟶ B`. -/
@[reassoc] theorem conjActMap_naturality {A B : Rep.{u} k G} (ψ : A ⟶ B) (N : Subgroup G)
    [N.Normal] (g : G) (n : ℕ) :
    groupCohomology.map (MonoidHom.id N) ((Rep.resFunctor N.subtype).map ψ) n ≫
        conjActMap B N g n =
      conjActMap A N g n ≫
        groupCohomology.map (MonoidHom.id N) ((Rep.resFunctor N.subtype).map ψ) n := by
  rw [conjActMap_def, conjActMap_def, ← groupCohomology.map_comp, ← groupCohomology.map_comp]
  refine groupCohomology.map_congr (by ext x; rfl) ?_ n
  simpa using congrArg (fun f ↦ f.hom.toLinearMap) (normalConjResHom_naturality ψ N g)

/-- `(G ⧸ N)`-equivariant morphism `quotientCohomologyRep A N n ⟶ quotientCohomologyRep B N n`
induced by a `G`-equivariant morphism `ψ : A ⟶ B`. -/
noncomputable def quotientCohomologyRepMap {A B : Rep.{u} k G} (ψ : A ⟶ B) (N : Subgroup G)
    [N.Normal] (n : ℕ) :
    quotientCohomologyRep A N n ⟶ quotientCohomologyRep B N n :=
  Rep.ofHom
    { toLinearMap := (groupCohomology.map (MonoidHom.id N) ((Rep.resFunctor N.subtype).map ψ) n).hom
      isIntertwining' q := by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        ext x; simpa using congr(($(conjActMap_naturality ψ N g n)).hom x).symm }

/-- Underlying linear map of `groupCohomology.quotientCohomologyRepMap`. -/
theorem quotientCohomologyRepMap_def {A B : Rep.{u} k G} (ψ : A ⟶ B) (N : Subgroup G) [N.Normal]
    (n : ℕ) : (quotientCohomologyRepMap ψ N n).hom.toLinearMap =
      (groupCohomology.map (MonoidHom.id N) ((Rep.resFunctor N.subtype).map ψ) n).hom := (rfl)

@[simp, grind =] theorem quotientCohomologyRepMap_hom_apply {A B : Rep.{u} k G} (ψ : A ⟶ B)
    (N : Subgroup G) [N.Normal] (n : ℕ) (x : groupCohomology (Rep.res N.subtype A) n) :
    (quotientCohomologyRepMap ψ N n).hom x =
      (groupCohomology.map (MonoidHom.id N) ((Rep.resFunctor N.subtype).map ψ) n).hom x := (rfl)

/-- Naturality of `resToConjInvariants` with respect to a `G`-equivariant morphism `ψ : A ⟶ B`. -/
@[reassoc] theorem resToConjInvariants_naturality {A B : Rep.{u} k G} (ψ : A ⟶ B) (N : Subgroup G)
    [N.Normal] (n : ℕ) :
    resToConjInvariants A N n ≫ (Rep.invariantsFunctor k (G ⧸ N)).map
        (quotientCohomologyRepMap ψ N n) =
      groupCohomology.map (MonoidHom.id G) ψ n ≫ resToConjInvariants B N n := by
  refine ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext ?_
  change (groupCohomology.map (MonoidHom.id N) ((Rep.resFunctor N.subtype).map ψ) n).hom
      ((resToConjInvariants A N n).hom x).val =
    ((resToConjInvariants B N n).hom ((groupCohomology.map (MonoidHom.id G) ψ n).hom x)).val
  rw [coe_resToConjInvariants_apply, coe_resToConjInvariants_apply, ← LinearMap.comp_apply,
    ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← ModuleCat.hom_comp,
    ← groupCohomology.map_comp, ← groupCohomology.map_comp]
  exact congr($(groupCohomology.map_congr rfl (by ext a; rfl) n).hom x)

end NormalSubgroup

/-! ### Concrete `C₃ ⋊ C₂` conjugation calculation and non-vacuity witnesses -/

section Witnesses

/-- Inversion action of `C₂` on `C₃` defining the dihedral group `C₃ ⋊ C₂` of order `6`. -/
def dihedralThreeAutHom : Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod 3)) where
  toFun q := if q.toAdd = 0 then 1 else MulEquiv.inv (Multiplicative (ZMod 3))
  map_one' := rfl
  map_mul' q₁ q₂ := by ext x; revert q₁ q₂ x; decide

/-- The non-abelian dihedral group `C₃ ⋊ C₂` of order `6`. -/
abbrev DihedralThree : Type :=
  Multiplicative (ZMod 3) ⋊[dihedralThreeAutHom] Multiplicative (ZMod 2)

namespace DihedralThree

/-- `DihedralThree` is a nontrivial group. -/
instance instNontrivial : Nontrivial DihedralThree :=
  ⟨SemidirectProduct.inr (Multiplicative.ofAdd 1), 1, by decide⟩

/-- The cyclic normal subgroup `N = C₃ ≤ C₃ ⋊ C₂` given by `ker SemidirectProduct.rightHom`. -/
abbrev normalSubgroup : Subgroup DihedralThree :=
  (SemidirectProduct.rightHom : DihedralThree →* Multiplicative (ZMod 2)).ker

/-- Trivial `ℤ`-linear representation of `C₃ ⋊ C₂` on `ZMod 3`. -/
noncomputable abbrev trivialRep : Rep ℤ DihedralThree := Rep.trivial ℤ DihedralThree (ZMod 3)

/-- The reflection generator `s ∈ C₃ ⋊ C₂` of order `2` outside `normalSubgroup`. -/
def reflElem : DihedralThree := SemidirectProduct.inr (Multiplicative.ofAdd 1)

/-- The generator `r ∈ normalSubgroup` of order `3`. -/
def rotGen : normalSubgroup := ⟨SemidirectProduct.inl (Multiplicative.ofAdd 1), rfl⟩

/-- Ambient element `r ∈ C₃ ⋊ C₂` of the rotation generator `rotGen`. -/
abbrev rotElem : DihedralThree := rotGen.val

/-- `reflElem` is distinct from `1`. -/
theorem reflElem_ne_one : reflElem ≠ 1 := by decide

/-- `reflElem` does not belong to `normalSubgroup`. -/
theorem reflElem_notMem_normalSubgroup : reflElem ∉ normalSubgroup := by decide

/-- `rotElem` belongs to `normalSubgroup`. -/
theorem rotElem_mem_normalSubgroup : rotElem ∈ normalSubgroup := rotGen.property

/-- `rotElem` is a non-identity element of `DihedralThree`. -/
theorem rotElem_ne_one : rotElem ≠ 1 := by decide

/-- Conjugating `rotElem` by `reflElem` inverts `rotElem` (`s⁻¹ * r * s = r⁻¹`). -/
theorem reflElem_conj_rotElem : reflElem⁻¹ * rotElem * reflElem = rotElem⁻¹ := by decide

/-- Canonical additive isomorphism `Additive normalSubgroup ≃+ ZMod 3`. -/
def normalAddEquiv : Additive normalSubgroup ≃+ ZMod 3 where
  toFun n := n.toMul.val.left.toAdd
  invFun z := Additive.ofMul ⟨SemidirectProduct.inl (Multiplicative.ofAdd z), rfl⟩
  left_inv n := Additive.toMul.injective <| Subtype.ext <| by
    have hr : n.toMul.val.right = 1 := n.toMul.property; ext <;> simp [hr]
  right_inv _ := rfl
  map_add' x y := by
    change ((x.toMul * y.toMul : normalSubgroup) : DihedralThree).left.toAdd =
      x.toMul.val.left.toAdd + y.toMul.val.left.toAdd
    have hx : x.toMul.val.right = 1 := x.toMul.property; simp [hx]

private def homToZModThreeLinearEquiv : (Additive normalSubgroup →+ ZMod 3) ≃ₗ[ℤ] ZMod 3 where
  toFun φ := φ (Additive.ofMul rotGen)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun z := { toFun x := normalAddEquiv x * z, map_zero' := by simp,
                map_add' x y := by rw [map_add, add_mul] }
  left_inv φ := AddMonoidHom.ext_iff.2 fun x ↦ by
    change normalAddEquiv x * φ (Additive.ofMul rotGen) = φ x
    have hx : x = (normalAddEquiv x).val • Additive.ofMul rotGen := by
      apply Additive.toMul.injective; apply Subtype.ext
      rw [toMul_nsmul, Subgroup.coe_pow, toMul_ofMul]
      have hval : (normalAddEquiv x).val = x.toMul.val.left.toAdd.val := rfl
      rw [hval]
      rcases x.toMul with ⟨⟨a, b⟩, hb⟩
      change SemidirectProduct.mk a b = rotElem ^ a.toAdd.val; revert a b hb; decide
    conv_rhs => rw [hx, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]
  right_inv z := one_mul z

/-- Explicit `ℤ`-linear isomorphism `H¹(C₃, Res_{C₃} (ZMod 3)) ≃ₗ[ℤ] ZMod 3` evaluating a
`1`-cocycle at `rotGen`. -/
noncomputable def dihedralThreeH1LinearEquiv :
    groupCohomology (Rep.res normalSubgroup.subtype trivialRep) 1 ≃ₗ[ℤ] ZMod 3 :=
  (H1IsoOfIsTrivial (Rep.res normalSubgroup.subtype trivialRep)).toLinearEquiv.trans
    homToZModThreeLinearEquiv

@[simp] theorem dihedralThreeH1LinearEquiv_H1π
    (c : cocycles₁ (Rep.res normalSubgroup.subtype trivialRep)) :
    dihedralThreeH1LinearEquiv (H1π (Rep.res normalSubgroup.subtype trivialRep) c) = c rotGen :=
  H1IsoOfIsTrivial_H1π_apply_apply c (Additive.ofMul rotGen)

/-- Canonical generator `z₀ ∈ H¹(C₃, Res_{C₃} (ZMod 3))` mapped to `1 : ZMod 3`. -/
noncomputable def h1Gen : groupCohomology (Rep.res normalSubgroup.subtype trivialRep) 1 :=
  dihedralThreeH1LinearEquiv.symm 1

@[simp] theorem dihedralThreeH1LinearEquiv_h1Gen : dihedralThreeH1LinearEquiv h1Gen = 1 :=
  dihedralThreeH1LinearEquiv.apply_symm_apply 1

/-- The generator `h1Gen` of `H¹(C₃, Res_{C₃} (ZMod 3))` is nonzero. -/
theorem h1Gen_ne_zero : h1Gen ≠ 0 := fun h ↦ by
  have h1 := congrArg dihedralThreeH1LinearEquiv h; simp at h1

/-- Conjugation by the reflection `reflElem` acts as negation on `H¹(C₃, Res_{C₃} (ZMod 3))`. -/
@[simp] theorem conjActMap_reflElem_apply
    (z : groupCohomology (Rep.res normalSubgroup.subtype trivialRep) 1) :
    (conjActMap trivialRep normalSubgroup reflElem 1).hom z = -z := by
  induction z using H1_induction_on with | @h c => ?_
  apply dihedralThreeH1LinearEquiv.injective
  rw [conjActMap_def, H1π_comp_map_apply, map_neg, dihedralThreeH1LinearEquiv_H1π,
    dihedralThreeH1LinearEquiv_H1π]
  change (normalConjResHom trivialRep normalSubgroup reflElem).hom
      (c (normalConjHom normalSubgroup reflElem rotGen)) = -c rotGen
  rw [normalConjResHom_hom_apply]
  have hconj : normalConjHom normalSubgroup reflElem rotGen = rotGen⁻¹ := by
    apply Subtype.ext; rw [coe_normalConjHom_apply, Subgroup.coe_inv]; exact reflElem_conj_rotElem
  exact (congrArg c hconj).trans (cocycles₁_map_inv c rotGen)

/-- Conjugation by `reflElem` sends `h1Gen` to `-h1Gen`. -/
theorem conjActMap_reflElem_h1Gen :
    (conjActMap trivialRep normalSubgroup reflElem 1).hom h1Gen = -h1Gen :=
  conjActMap_reflElem_apply h1Gen

/-- Conjugation by `reflElem` moves `h1Gen` (`γ_{s, 1}(z₀) ≠ z₀`). -/
theorem conjActMap_reflElem_h1Gen_ne :
    (conjActMap trivialRep normalSubgroup reflElem 1).hom h1Gen ≠ h1Gen := by
  rw [conjActMap_reflElem_h1Gen]; intro h
  have h1 := congrArg dihedralThreeH1LinearEquiv h
  rw [map_neg, dihedralThreeH1LinearEquiv_h1Gen] at h1; revert h1; decide

/-- On `C₃ ⋊ C₂` with trivial `ZMod 3` coefficients, `H¹(C₃, ZMod 3)^{C₂} = ⊥`. -/
@[simp] theorem conjInvariants_eq_bot : conjInvariants trivialRep normalSubgroup 1 = ⊥ := by
  rw [eq_bot_iff]; intro z hz
  have h := (mem_conjInvariants_iff trivialRep normalSubgroup 1 z).1 hz reflElem
  rw [conjActMap_reflElem_apply] at h; rw [Submodule.mem_bot]
  apply dihedralThreeH1LinearEquiv.injective
  have h2 := congrArg dihedralThreeH1LinearEquiv h; rw [map_neg] at h2; rw [map_zero]
  exact (by decide : ∀ v : ZMod 3, -v = v → v = 0) _ h2

/-- `conjInvariants trivialRep normalSubgroup 1` is a subsingleton. -/
instance instSubsingletonConjInvariants :
    Subsingleton (conjInvariants trivialRep normalSubgroup 1) :=
  ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext <| by
    rw [conjInvariants_eq_bot, Submodule.mem_bot] at hx hy; change x = y; rw [hx, hy]⟩

/-- `conjInvariants trivialRep normalSubgroup 1` is strictly smaller than `⊤`. -/
theorem conjInvariants_lt_top : conjInvariants trivialRep normalSubgroup 1 < ⊤ := by
  rw [conjInvariants_eq_bot, bot_lt_iff_ne_bot]; intro h
  exact h1Gen_ne_zero ((Submodule.mem_bot ℤ).1 (h ▸ Submodule.mem_top))

/-- Conjugation by the non-identity normal generator `rotElem ∈ normalSubgroup` fixes `h1Gen`. -/
theorem conjActMap_rotElem_h1Gen :
    (conjActMap trivialRep normalSubgroup rotElem 1).hom h1Gen = h1Gen := by
  rw [conjActMap_eq_id_of_mem _ _ rotElem_mem_normalSubgroup 1, ModuleCat.id_apply]

end DihedralThree

/-- Non-tautology witness: on `C₃ ⋊ C₂`, the reflection acts nontrivially on `H¹(C₃, ZMod 3)`. -/
theorem exists_conjActMap_ne_self :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (N : Subgroup G) (_ : N.Normal)
      (A : Rep ℤ G) (g : G) (x : groupCohomology (Rep.res N.subtype A) 1),
      (conjActMap A N g 1).hom x ≠ x :=
  ⟨DihedralThree, inferInstance, inferInstance, DihedralThree.normalSubgroup, inferInstance,
    DihedralThree.trivialRep, DihedralThree.reflElem, DihedralThree.h1Gen,
    DihedralThree.conjActMap_reflElem_h1Gen_ne⟩

/-- Non-tautology witness: `conjInvariants A N 1` can be strictly smaller than `H¹(N, Res_N A)`. -/
theorem exists_conjInvariants_lt_top :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (N : Subgroup G) (_ : N.Normal) (A : Rep ℤ G),
      conjInvariants A N 1 < ⊤ :=
  ⟨DihedralThree, inferInstance, inferInstance, DihedralThree.normalSubgroup, inferInstance,
    DihedralThree.trivialRep, DihedralThree.conjInvariants_lt_top⟩

/-- Non-vacuity witness for inner-automorphism triviality on `C₃ ⋊ C₂`. -/
theorem exists_nontrivial_innerConj_eq_id :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (N : Subgroup G) (_ : N.Normal)
      (A : Rep ℤ G) (g : G) (_ : g ∈ N) (_ : g ≠ 1)
      (x : groupCohomology (Rep.res N.subtype A) 1),
      x ≠ 0 ∧ (conjActMap A N g 1).hom x = x :=
  ⟨DihedralThree, inferInstance, inferInstance, DihedralThree.normalSubgroup, inferInstance,
    DihedralThree.trivialRep, DihedralThree.rotElem, DihedralThree.rotElem_mem_normalSubgroup,
    DihedralThree.rotElem_ne_one, DihedralThree.h1Gen, DihedralThree.h1Gen_ne_zero,
    DihedralThree.conjActMap_rotElem_h1Gen⟩

end Witnesses

end groupCohomology

end
