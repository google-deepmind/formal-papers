module

public import PaperLib.AlgebraicTopology.SegalGammaSet.EilenbergMacLane
public import Mathlib.Algebra.GroupWithZero.Equiv
public import Mathlib.Algebra.GroupWithZero.Hom

import Mathlib.Basic.Sign.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Pointed Monoid Smash Products, Level-$1$ Monoids, and Universe Lifts

This module develops the $\Gamma^{\mathrm{op}}$ middle-four interchange coherence isomorphisms, the
pointed smash product $M \wedge N$ of monoids with zero together with its coproduct universal
property on commutative targets, the level-$1$ monoid with zero $A(1_+)$ of an
$\mathbb{S}$-algebra, and universe lifts for $\mathbb{S}$-modules, $\mathbb{S}$-algebras, and the
spherical monoid algebra $\mathbb{S}[\pm 1]$.

## Main declarations

- `SegalGammaOp.smashLeftUnitor_mk_one`, `SegalGammaOp.smashRightUnitor_mk_one`,
  `SegalGammaOp.smashBraiding_mk_one`, `SegalGammaOp.smashAssociator_mk_one`,
  `SegalGammaOp.smashMiddleFour`, `SegalGammaOp.smashMiddleFour_naturality`: arity-$1$ coherence
  identities and the middle-four interchange isomorphism in $\Gamma^{\mathrm{op}}$.
- `SegalGammaSet.MonoidWithZeroSmash`, `SegalGammaSet.MonoidWithZeroSmash.smashMk`,
  `SegalGammaSet.MonoidWithZeroSmash.smashInl`, `SegalGammaSet.MonoidWithZeroSmash.smashInr`,
  `SegalGammaSet.MonoidWithZeroSmash.liftHom`, `SegalGammaSet.MonoidWithZeroSmash.liftHomEquiv`,
  `SegalGammaSet.MonoidWithZeroSmash.exists_nontrivial_smash`,
  `SegalGammaSet.MonoidWithZeroSmash.not_noZeroDivisors_smash_zmod_four`: pointed smash product
  $M \wedge N$ of monoids with zero, its coproduct universal property for commutative targets,
  and positive and negative `NoZeroDivisors` witnesses.
- `SAlgebra.Obj1`, `SAlgebra.commMonoidWithZeroObj1`, `SAlgebra.Hom.toObj1Hom`,
  `SegalGammaSet.emObj1Equiv`, `SModule.ulift`, `SAlgebra.ulift`, `SegalGammaSet.spmSAlgebraU`,
  `SegalGammaSet.isCommSAlgebra_spmSAlgebraU`, `SegalGammaSet.spmToEmSAlgebraHomU`,
  `SegalGammaSet.spmSAlgebraUEps`, `SegalGammaSet.spmToEmSAlgebraHomU_eps`: level-$1$ monoid
  with zero of an $\mathbb{S}$-algebra, universe lifts of $\mathbb{S}$-modules and
  $\mathbb{S}$-algebras, and the canonical morphism $\mathbb{S}[\pm 1] \longrightarrow HR$ in
  arbitrary universe $u$.

## References

* Alain Connes, Caterina Consani, *The Absolute Twistor Line and the Geometry of
  $\overline{\text{Spec}\, \mathbf Z}$*, arXiv:2609.00299 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open CategoryTheory

section SegalGammaCoherence

namespace SegalGammaOp

private lemma hom_ext_smashPair {X Y Z : SegalGammaOp} {f g : smash X Y ⟶ Z}
    (h : ∀ (i : Fin X.arity) (j : Fin Y.arity), f (smashPair i j) = g (smashPair i j)) : f = g :=
  hom_ext fun z ↦ by
    rcases eq_zero_or_exists_smashPair z with rfl | ⟨i, j, rfl⟩ <;> [simp; exact h i j]

private lemma fin_one_mul_eq_zero (i : Fin (1 * 1)) : i = 0 :=
  Fin.ext (by have := i.isLt; omega)

private lemma fin_one_mul_mul_eq_zero (i : Fin (1 * 1 * 1)) : i = 0 :=
  Fin.ext (by have := i.isLt; omega)

private lemma smashPair_zero_zero_mk_one :
    smashPair (0 : Fin 1) (0 : Fin 1) = (0 : Fin (1 * 1)).succ := by
  rcases Fin.eq_zero_or_eq_succ (smashPair (0 : Fin 1) (0 : Fin 1)) with h | ⟨r, h⟩
  · exact absurd h (smashPair_ne_zero 0 0)
  · rw [fin_one_mul_eq_zero r] at h; exact h

/-- At arity $1_+$, `SegalGammaOp.smashLeftUnitor` is the identity on $1_+$. -/
@[grind =] lemma smashLeftUnitor_mk_one :
    (smashLeftUnitor (mk 1)).hom = 𝟙 (mk 1) := by
  refine hom_ext (Fin.cases (by simp) fun j ↦ ?_)
  rw [fin_one_mul_eq_zero j, ← smashPair_zero_zero_mk_one, smashLeftUnitor_hom_smashPair]; rfl

/-- At arity $1_+$, `SegalGammaOp.smashRightUnitor` is the identity on $1_+$. -/
@[simp, grind =] lemma smashRightUnitor_mk_one :
    (smashRightUnitor (mk 1)).hom = 𝟙 (mk 1) := by
  refine hom_ext (Fin.cases (by simp) fun i ↦ ?_)
  rw [fin_one_mul_eq_zero i, ← smashPair_zero_zero_mk_one, smashRightUnitor_hom_smashPair]; rfl

/-- At arity $1_+$, `SegalGammaOp.smashBraiding` is the identity on $1_+$. -/
@[simp, grind =] lemma smashBraiding_mk_one :
    (smashBraiding (mk 1) (mk 1)).hom = 𝟙 (mk 1) := by
  refine hom_ext (Fin.cases (by simp) fun i ↦ ?_)
  rw [fin_one_mul_eq_zero i, ← smashPair_zero_zero_mk_one, smashBraiding_hom_smashPair]; rfl

/-- At arity $1_+$, `SegalGammaOp.smashAssociator` is the identity on $1_+$. -/
@[simp, grind =] lemma smashAssociator_mk_one :
    (smashAssociator (mk 1) (mk 1) (mk 1)).hom = 𝟙 (mk 1) := by
  refine hom_ext (Fin.cases (by simp) fun i ↦ ?_)
  rw [fin_one_mul_mul_eq_zero i]
  have h1 : finProdFinEquiv ((0 : Fin 1), (0 : Fin 1)) = 0 := fin_one_mul_eq_zero _
  have h2 : smashPair (finProdFinEquiv ((0 : Fin 1), (0 : Fin 1))) (0 : Fin 1) =
      (0 : Fin (1 * 1 * 1)).succ := by
    rw [h1]; exact smashPair_zero_zero_mk_one
  rw [← h2, smashAssociator_hom_smashPair, h1, smashPair_zero_zero_mk_one]; rfl

/-- Canonical middle-four interchange isomorphism
$(X_1 \wedge X_2) \wedge (Y_1 \wedge Y_2) \cong (X_1 \wedge Y_1) \wedge (X_2 \wedge Y_2)$ in
$\Gamma^{\mathrm{op}}$. -/
def smashMiddleFour (X₁ X₂ Y₁ Y₂ : SegalGammaOp) :
    smash (smash X₁ X₂) (smash Y₁ Y₂) ≅ smash (smash X₁ Y₁) (smash X₂ Y₂) :=
  isoOfNonzeroEquiv <|
    finProdFinEquiv.symm.trans <|
      ((finProdFinEquiv.symm.prodCongr finProdFinEquiv.symm).trans
        { toFun := fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
          invFun := fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }).trans <|
        (finProdFinEquiv.prodCongr finProdFinEquiv).trans finProdFinEquiv

/-- Forward action of `SegalGammaOp.smashMiddleFour` on nested `SegalGammaOp.smashPair`s. -/
@[simp, grind =] lemma smashMiddleFour_hom_smashPair (X₁ X₂ Y₁ Y₂ : SegalGammaOp)
    (i₁ : Fin X₁.arity) (i₂ : Fin X₂.arity) (j₁ : Fin Y₁.arity) (j₂ : Fin Y₂.arity) :
    (smashMiddleFour X₁ X₂ Y₁ Y₂).hom
        (smashPair (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂))) =
      smashPair (finProdFinEquiv (i₁, j₁)) (finProdFinEquiv (i₂, j₂)) := by
  simp [smashMiddleFour, smashPair_def]

/-- Inverse action of `SegalGammaOp.smashMiddleFour` on nested `SegalGammaOp.smashPair`s. -/
@[simp, grind =] lemma smashMiddleFour_inv_smashPair (X₁ X₂ Y₁ Y₂ : SegalGammaOp)
    (i₁ : Fin X₁.arity) (i₂ : Fin X₂.arity) (j₁ : Fin Y₁.arity) (j₂ : Fin Y₂.arity) :
    (smashMiddleFour X₁ X₂ Y₁ Y₂).inv
        (smashPair (finProdFinEquiv (i₁, j₁)) (finProdFinEquiv (i₂, j₂))) =
      smashPair (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) := by
  simp [smashMiddleFour, smashPair_def]

private lemma hom_ext_smashMiddleFour {X₁ X₂ Y₁ Y₂ Z : SegalGammaOp}
    {f g : smash (smash X₁ X₂) (smash Y₁ Y₂) ⟶ Z}
    (h : ∀ (i₁ : Fin X₁.arity) (i₂ : Fin X₂.arity) (j₁ : Fin Y₁.arity) (j₂ : Fin Y₂.arity),
      f (smashPair (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂))) =
        g (smashPair (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)))) :
    f = g :=
  hom_ext_smashPair fun i j ↦ by
    obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective j
    exact h i₁ i₂ j₁ j₂

/-- Quadrifunctorial naturality of `SegalGammaOp.smashMiddleFour` in `SegalGammaOp`. -/
theorem smashMiddleFour_naturality {X₁ X₂ Y₁ Y₂ X₁' X₂' Y₁' Y₂' : SegalGammaOp}
    (f₁ : X₁ ⟶ X₁') (f₂ : X₂ ⟶ X₂') (g₁ : Y₁ ⟶ Y₁') (g₂ : Y₂ ⟶ Y₂') :
    smashMap (smashMap f₁ f₂) (smashMap g₁ g₂) ≫ (smashMiddleFour X₁' X₂' Y₁' Y₂').hom =
      (smashMiddleFour X₁ X₂ Y₁ Y₂).hom ≫ smashMap (smashMap f₁ g₁) (smashMap f₂ g₂) := by
  refine hom_ext_smashMiddleFour fun i₁ i₂ j₁ j₂ ↦ ?_
  simp only [comp_apply, smashMiddleFour_hom_smashPair]
  rcases Fin.eq_zero_or_eq_succ (f₁ i₁.succ) with hf₁ | ⟨i₁', hf₁⟩
  · have hL : smashMap f₁ f₂ (smashPair i₁ i₂) = 0 :=
      smashMap_smashPair_of_left_zero f₁ f₂ i₂ hf₁
    have hR : smashMap f₁ g₁ (smashPair i₁ j₁) = 0 :=
      smashMap_smashPair_of_left_zero f₁ g₁ j₁ hf₁
    rw [smashMap_smashPair_of_left_zero _ _ _ hL, map_zero,
      smashMap_smashPair_of_left_zero _ _ _ hR]
  · rcases Fin.eq_zero_or_eq_succ (f₂ i₂.succ) with hf₂ | ⟨i₂', hf₂⟩
    · have hL : smashMap f₁ f₂ (smashPair i₁ i₂) = 0 :=
        smashMap_smashPair_of_right_zero f₁ f₂ i₁ hf₂
      have hR : smashMap f₂ g₂ (smashPair i₂ j₂) = 0 :=
        smashMap_smashPair_of_left_zero f₂ g₂ j₂ hf₂
      rw [smashMap_smashPair_of_left_zero _ _ _ hL, map_zero,
        smashMap_smashPair_of_right_zero _ _ _ hR]
    · rcases Fin.eq_zero_or_eq_succ (g₁ j₁.succ) with hg₁ | ⟨j₁', hg₁⟩
      · have hL : smashMap g₁ g₂ (smashPair j₁ j₂) = 0 :=
          smashMap_smashPair_of_left_zero g₁ g₂ j₂ hg₁
        have hR : smashMap f₁ g₁ (smashPair i₁ j₁) = 0 :=
          smashMap_smashPair_of_right_zero f₁ g₁ i₁ hg₁
        rw [smashMap_smashPair_of_right_zero _ _ _ hL, map_zero,
          smashMap_smashPair_of_left_zero _ _ _ hR]
      · rcases Fin.eq_zero_or_eq_succ (g₂ j₂.succ) with hg₂ | ⟨j₂', hg₂⟩
        · have hL : smashMap g₁ g₂ (smashPair j₁ j₂) = 0 :=
            smashMap_smashPair_of_right_zero g₁ g₂ j₁ hg₂
          have hR : smashMap f₂ g₂ (smashPair i₂ j₂) = 0 :=
            smashMap_smashPair_of_right_zero f₂ g₂ i₂ hg₂
          rw [smashMap_smashPair_of_right_zero _ _ _ hL, map_zero,
            smashMap_smashPair_of_right_zero _ _ _ hR]
        · rw [smashMap_smashPair_of_succ_succ _ _ (smashMap_smashPair_of_succ_succ f₁ f₂ hf₁ hf₂)
              (smashMap_smashPair_of_succ_succ g₁ g₂ hg₁ hg₂),
            smashMiddleFour_hom_smashPair,
            smashMap_smashPair_of_succ_succ _ _ (smashMap_smashPair_of_succ_succ f₁ g₁ hf₁ hg₁)
              (smashMap_smashPair_of_succ_succ f₂ g₂ hf₂ hg₂)]

/-- Compatibility of `SegalGammaOp.smashMiddleFour` with `SegalGammaOp.smashLeftUnitor`. -/
lemma smashMiddleFour_leftUnitor (X Y : SegalGammaOp) :
    (smashMiddleFour (mk 1) X (mk 1) Y).hom ≫ (smashLeftUnitor (smash X Y)).hom =
      smashMap (smashLeftUnitor X).hom (smashLeftUnitor Y).hom := by
  refine hom_ext_smashMiddleFour fun u₁ i u₂ j ↦ ?_
  rw [Subsingleton.elim u₁ 0, Subsingleton.elim u₂ 0, comp_apply,
    smashMiddleFour_hom_smashPair (mk 1) X (mk 1) Y 0 i 0 j]
  have h0 : finProdFinEquiv ((0 : Fin 1), (0 : Fin 1)) = (0 : Fin 1) := fin_one_mul_eq_zero _
  change (smashLeftUnitor (smash X Y)).hom
      (smashPair (finProdFinEquiv ((0 : Fin 1), (0 : Fin 1))) (finProdFinEquiv (i, j))) =
    smashMap (smashLeftUnitor X).hom (smashLeftUnitor Y).hom
      (smashPair (finProdFinEquiv (0, i)) (finProdFinEquiv (0, j)))
  rw [h0, smashLeftUnitor_hom_smashPair]
  have h1 : (smashLeftUnitor X).hom (smashPair (0 : Fin 1) i) = i.succ :=
    smashLeftUnitor_hom_smashPair X 0 i
  have h2 : (smashLeftUnitor Y).hom (smashPair (0 : Fin 1) j) = j.succ :=
    smashLeftUnitor_hom_smashPair Y 0 j
  exact (smashMap_smashPair_of_succ_succ _ _ h1 h2).symm

/-- Compatibility of `SegalGammaOp.smashMiddleFour` with `SegalGammaOp.smashRightUnitor`. -/
lemma smashMiddleFour_rightUnitor (X Y : SegalGammaOp) :
    (smashMiddleFour X (mk 1) Y (mk 1)).hom ≫ (smashRightUnitor (smash X Y)).hom =
      smashMap (smashRightUnitor X).hom (smashRightUnitor Y).hom := by
  refine hom_ext_smashMiddleFour fun i u₁ j u₂ ↦ ?_
  rw [Subsingleton.elim u₁ 0, Subsingleton.elim u₂ 0, comp_apply,
    smashMiddleFour_hom_smashPair X (mk 1) Y (mk 1) i 0 j 0]
  have h0 : finProdFinEquiv ((0 : Fin 1), (0 : Fin 1)) = (0 : Fin 1) := fin_one_mul_eq_zero _
  change (smashRightUnitor (smash X Y)).hom
      (smashPair (finProdFinEquiv (i, j)) (finProdFinEquiv ((0 : Fin 1), (0 : Fin 1)))) =
    smashMap (smashRightUnitor X).hom (smashRightUnitor Y).hom
      (smashPair (finProdFinEquiv (i, 0)) (finProdFinEquiv (j, 0)))
  rw [h0, smashRightUnitor_hom_smashPair]
  have h1 : (smashRightUnitor X).hom (smashPair i (0 : Fin 1)) = i.succ :=
    smashRightUnitor_hom_smashPair X i 0
  have h2 : (smashRightUnitor Y).hom (smashPair j (0 : Fin 1)) = j.succ :=
    smashRightUnitor_hom_smashPair Y j 0
  exact (smashMap_smashPair_of_succ_succ _ _ h1 h2).symm

/-- Compatibility of `SegalGammaOp.smashMiddleFour` with `SegalGammaOp.smashBraiding`. -/
lemma smashMiddleFour_braiding (X₁ X₂ Y₁ Y₂ : SegalGammaOp) :
    (smashMiddleFour X₁ X₂ Y₁ Y₂).hom ≫ (smashBraiding (smash X₁ Y₁) (smash X₂ Y₂)).hom =
      smashMap (smashBraiding X₁ X₂).hom (smashBraiding Y₁ Y₂).hom ≫
        (smashMiddleFour X₂ X₁ Y₂ Y₁).hom := by
  refine hom_ext_smashMiddleFour fun i₁ i₂ j₁ j₂ ↦ ?_
  simp only [comp_apply, smashMiddleFour_hom_smashPair, smashBraiding_hom_smashPair]
  have h1 : (smashBraiding X₁ X₂).hom (smashPair i₁ i₂) = smashPair i₂ i₁ :=
    smashBraiding_hom_smashPair X₁ X₂ i₁ i₂
  have h2 : (smashBraiding Y₁ Y₂).hom (smashPair j₁ j₂) = smashPair j₂ j₁ :=
    smashBraiding_hom_smashPair Y₁ Y₂ j₁ j₂
  rw [smashMap_smashPair_of_succ_succ _ _ h1 h2, smashMiddleFour_hom_smashPair]

/-- Compatibility of `SegalGammaOp.smashMiddleFour` with `SegalGammaOp.smashAssociator`. -/
lemma smashMiddleFour_assoc (X₁ X₂ X₃ Y₁ Y₂ Y₃ : SegalGammaOp) :
    (smashMiddleFour (smash X₁ X₂) X₃ (smash Y₁ Y₂) Y₃).hom ≫
        smashMap (smashMiddleFour X₁ X₂ Y₁ Y₂).hom (𝟙 (smash X₃ Y₃)) ≫
          (smashAssociator (smash X₁ Y₁) (smash X₂ Y₂) (smash X₃ Y₃)).hom =
      smashMap (smashAssociator X₁ X₂ X₃).hom (smashAssociator Y₁ Y₂ Y₃).hom ≫
        (smashMiddleFour X₁ (smash X₂ X₃) Y₁ (smash Y₂ Y₃)).hom ≫
          smashMap (𝟙 (smash X₁ Y₁)) (smashMiddleFour X₂ X₃ Y₂ Y₃).hom := by
  refine hom_ext_smashMiddleFour fun i₁₂ i₃ j₁₂ j₃ ↦ ?_
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := finProdFinEquiv.surjective i₁₂
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective j₁₂
  simp only [comp_apply]
  rw [smashMiddleFour_hom_smashPair (smash X₁ X₂) X₃ (smash Y₁ Y₂) Y₃]
  have hL1 : smashMap (smashMiddleFour X₁ X₂ Y₁ Y₂).hom (𝟙 (smash X₃ Y₃))
      (smashPair (finProdFinEquiv (finProdFinEquiv (i₁, i₂), finProdFinEquiv (j₁, j₂)))
        (finProdFinEquiv (i₃, j₃))) =
      smashPair (finProdFinEquiv (finProdFinEquiv (i₁, j₁), finProdFinEquiv (i₂, j₂)))
        (finProdFinEquiv (i₃, j₃)) :=
    smashMap_smashPair_of_succ_succ _ _ (smashMiddleFour_hom_smashPair X₁ X₂ Y₁ Y₂ i₁ i₂ j₁ j₂) rfl
  change ((smashAssociator (smash X₁ Y₁) (smash X₂ Y₂) (smash X₃ Y₃)).hom)
      (smashMap (smashMiddleFour X₁ X₂ Y₁ Y₂).hom (𝟙 (smash X₃ Y₃))
        (smashPair (finProdFinEquiv (finProdFinEquiv (i₁, i₂), finProdFinEquiv (j₁, j₂)))
          (finProdFinEquiv (i₃, j₃)))) = _
  rw [hL1, smashAssociator_hom_smashPair]
  have hR1 : smashMap (smashAssociator X₁ X₂ X₃).hom (smashAssociator Y₁ Y₂ Y₃).hom
      (smashPair (finProdFinEquiv (finProdFinEquiv (i₁, i₂), i₃))
        (finProdFinEquiv (finProdFinEquiv (j₁, j₂), j₃))) =
      smashPair (finProdFinEquiv (i₁, finProdFinEquiv (i₂, i₃)))
        (finProdFinEquiv (j₁, finProdFinEquiv (j₂, j₃))) :=
    smashMap_smashPair_of_succ_succ _ _
      (smashAssociator_hom_smashPair X₁ X₂ X₃ i₁ i₂ i₃)
      (smashAssociator_hom_smashPair Y₁ Y₂ Y₃ j₁ j₂ j₃)
  rw [hR1, smashMiddleFour_hom_smashPair X₁ (smash X₂ X₃) Y₁ (smash Y₂ Y₃)]
  exact (smashMap_smashPair_of_succ_succ _ _ rfl
    (smashMiddleFour_hom_smashPair X₂ X₃ Y₂ Y₃ i₂ i₃ j₂ j₃)).symm

/-- Factorization of `SegalGammaOp.smashRightUnitor` on a smash product through
`SegalGammaOp.smashMiddleFour`. -/
lemma smashMiddleFour_rightUnitor_factor (X₁ X₂ : SegalGammaOp) :
    (smashMiddleFour X₁ X₂ (mk 1) (mk 1)).hom ≫
        smashMap (smashRightUnitor X₁).hom (smashRightUnitor X₂).hom =
      (smashRightUnitor (smash X₁ X₂)).hom := by
  refine hom_ext_smashMiddleFour fun i₁ i₂ u₁ u₂ ↦ ?_
  rw [Subsingleton.elim u₁ 0, Subsingleton.elim u₂ 0, comp_apply,
    smashMiddleFour_hom_smashPair X₁ X₂ (mk 1) (mk 1) i₁ i₂ 0 0]
  have h0 : finProdFinEquiv ((0 : Fin 1), (0 : Fin 1)) = (0 : Fin 1) := fin_one_mul_eq_zero _
  change smashMap (smashRightUnitor X₁).hom (smashRightUnitor X₂).hom
      (smashPair (finProdFinEquiv (i₁, (0 : Fin 1))) (finProdFinEquiv (i₂, (0 : Fin 1)))) =
    (smashRightUnitor (smash X₁ X₂)).hom
      (smashPair (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv ((0 : Fin 1), (0 : Fin 1))))
  rw [h0, smashRightUnitor_hom_smashPair]
  exact smashMap_smashPair_of_succ_succ _ _
    (smashRightUnitor_hom_smashPair X₁ i₁ 0) (smashRightUnitor_hom_smashPair X₂ i₂ 0)

/-- Factorization of `SegalGammaOp.smashLeftUnitor` on a smash product through
`SegalGammaOp.smashMiddleFour`. -/
lemma smashMiddleFour_leftUnitor_factor (Y₁ Y₂ : SegalGammaOp) :
    (smashMiddleFour (mk 1) (mk 1) Y₁ Y₂).hom ≫
        smashMap (smashLeftUnitor Y₁).hom (smashLeftUnitor Y₂).hom =
      (smashLeftUnitor (smash Y₁ Y₂)).hom := by
  refine hom_ext_smashMiddleFour fun u₁ u₂ j₁ j₂ ↦ ?_
  rw [Subsingleton.elim u₁ 0, Subsingleton.elim u₂ 0, comp_apply,
    smashMiddleFour_hom_smashPair (mk 1) (mk 1) Y₁ Y₂ 0 0 j₁ j₂]
  have h0 : finProdFinEquiv ((0 : Fin 1), (0 : Fin 1)) = (0 : Fin 1) := fin_one_mul_eq_zero _
  change smashMap (smashLeftUnitor Y₁).hom (smashLeftUnitor Y₂).hom
      (smashPair (finProdFinEquiv ((0 : Fin 1), j₁)) (finProdFinEquiv ((0 : Fin 1), j₂))) =
    (smashLeftUnitor (smash Y₁ Y₂)).hom
      (smashPair (finProdFinEquiv ((0 : Fin 1), (0 : Fin 1))) (finProdFinEquiv (j₁, j₂)))
  rw [h0, smashLeftUnitor_hom_smashPair]
  exact smashMap_smashPair_of_succ_succ _ _
    (smashLeftUnitor_hom_smashPair Y₁ 0 j₁) (smashLeftUnitor_hom_smashPair Y₂ 0 j₂)

/-- Cancellation of inverse unitors across `SegalGammaOp.smashMiddleFour`. -/
lemma smashMiddleFour_unitor_inv_mul (X Y : SegalGammaOp) :
    smashMap (smashRightUnitor X).inv (smashLeftUnitor Y).inv ≫
        (smashMiddleFour X (mk 1) (mk 1) Y).hom ≫
          smashMap (smashRightUnitor X).hom (smashLeftUnitor Y).hom =
      𝟙 (smash X Y) := by
  refine hom_ext_smashPair fun i j ↦ ?_
  simp only [comp_apply, id_apply]
  have h1 := smashMap_smashPair_of_succ_succ (smashRightUnitor X).inv (smashLeftUnitor Y).inv
    (smashRightUnitor_inv_succ X i) (smashLeftUnitor_inv_succ Y j)
  rw [h1, smashMiddleFour_hom_smashPair]
  exact smashMap_smashPair_of_succ_succ _ _
    (smashRightUnitor_hom_smashPair X i 0) (smashLeftUnitor_hom_smashPair Y 0 j)

/-- Decomposition of `SegalGammaOp.smashMiddleFour` into associators and braiding. -/
lemma smashMiddleFour_eq_associator_braiding (X₁ X₂ Y₁ Y₂ : SegalGammaOp) :
    (smashMiddleFour X₁ X₂ Y₁ Y₂).hom =
      (smashAssociator X₁ X₂ (smash Y₁ Y₂)).hom ≫
        smashMap (𝟙 X₁) (smashAssociator X₂ Y₁ Y₂).inv ≫
          smashMap (𝟙 X₁) (smashMap (smashBraiding X₂ Y₁).hom (𝟙 Y₂)) ≫
            smashMap (𝟙 X₁) (smashAssociator Y₁ X₂ Y₂).hom ≫
              (smashAssociator X₁ Y₁ (smash X₂ Y₂)).inv := by
  refine hom_ext_smashMiddleFour fun i₁ i₂ j₁ j₂ ↦ ?_
  simp only [comp_apply, smashMiddleFour_hom_smashPair, smashAssociator_hom_smashPair]
  have h2 : smashMap (𝟙 X₁) (smashAssociator X₂ Y₁ Y₂).inv
      (smashPair i₁ (finProdFinEquiv (i₂, finProdFinEquiv (j₁, j₂)))) =
      smashPair i₁ (finProdFinEquiv (finProdFinEquiv (i₂, j₁), j₂)) :=
    smashMap_smashPair_of_succ_succ (𝟙 X₁) (smashAssociator X₂ Y₁ Y₂).inv
      (i := i₁) (i' := i₁) rfl (smashAssociator_inv_smashPair X₂ Y₁ Y₂ i₂ j₁ j₂)
  have h3 : smashMap (𝟙 X₁) (smashMap (smashBraiding X₂ Y₁).hom (𝟙 Y₂))
      (smashPair i₁ (finProdFinEquiv (finProdFinEquiv (i₂, j₁), j₂))) =
      smashPair i₁ (finProdFinEquiv (finProdFinEquiv (j₁, i₂), j₂)) :=
    smashMap_smashPair_of_succ_succ (𝟙 X₁) (smashMap (smashBraiding X₂ Y₁).hom (𝟙 Y₂))
      (i := i₁) (i' := i₁) rfl
      (smashMap_smashPair_of_succ_succ (smashBraiding X₂ Y₁).hom (𝟙 Y₂)
        (smashBraiding_hom_smashPair X₂ Y₁ i₂ j₁) rfl)
  have h4 : smashMap (𝟙 X₁) (smashAssociator Y₁ X₂ Y₂).hom
      (smashPair i₁ (finProdFinEquiv (finProdFinEquiv (j₁, i₂), j₂))) =
      smashPair i₁ (finProdFinEquiv (j₁, finProdFinEquiv (i₂, j₂))) :=
    smashMap_smashPair_of_succ_succ (𝟙 X₁) (smashAssociator Y₁ X₂ Y₂).hom
      (i := i₁) (i' := i₁) rfl (smashAssociator_hom_smashPair Y₁ X₂ Y₂ j₁ i₂ j₂)
  rw [h2, h3, h4, smashAssociator_inv_smashPair]

end SegalGammaOp

end SegalGammaCoherence

section PointedMonoidSmash

universe u v w

namespace SegalGammaSet

/-- Pointed smash product $M \wedge N$ of monoids with zero, realized on the carrier
`Option ({m : M // m ≠ 0} × {n : N // n ≠ 0})` with `0 = none`. -/
def MonoidWithZeroSmash (M : Type u) (N : Type v) [Zero M] [Zero N] : Type (max u v) :=
  Option ({m : M // m ≠ 0} × {n : N // n ≠ 0})

namespace MonoidWithZeroSmash

section Zero

variable {M : Type u} {N : Type v} [Zero M] [Zero N]

/-- Distinguished basepoint $0$ of `MonoidWithZeroSmash`, equal to `none`. -/
instance instZero : Zero (MonoidWithZeroSmash M N) := ⟨none⟩

/-- Definitional unfolding of $0 \in M \wedge N$ as `none`. -/
lemma zero_def : (0 : MonoidWithZeroSmash M N) = (none : Option _) := rfl

/-- Smash constructor $m \wedge n \in M \wedge N$, collapsing $0 \wedge n$ and $m \wedge 0$ to
$0$. -/
noncomputable def smashMk (m : M) (n : N) : MonoidWithZeroSmash M N := by
  classical
  exact if hm : m = 0 then (0 : MonoidWithZeroSmash M N)
    else if hn : n = 0 then (0 : MonoidWithZeroSmash M N)
    else (some (⟨m, hm⟩, ⟨n, hn⟩) : MonoidWithZeroSmash M N)

/-- Left zero absorption for `MonoidWithZeroSmash.smashMk`. -/
@[simp, grind =] lemma smashMk_zero_left (n : N) : smashMk (0 : M) n = 0 := by
  classical
  dsimp only [smashMk]; simp

/-- Right zero absorption for `MonoidWithZeroSmash.smashMk`. -/
@[simp, grind =] lemma smashMk_zero_right (m : M) : smashMk m (0 : N) = 0 := by
  classical
  dsimp only [smashMk]; simp

/-- Characterization of when `MonoidWithZeroSmash.smashMk` equals $0$. -/
@[simp, grind =] lemma smashMk_eq_zero_iff {m : M} {n : N} :
    smashMk m n = (0 : MonoidWithZeroSmash M N) ↔ m = 0 ∨ n = 0 := by
  classical
  dsimp only [smashMk]
  by_cases hm : m = 0
  · simp [hm]
  · by_cases hn : n = 0
    · simp [hm, hn]
    · simp only [hm, hn, ↓reduceDIte, or_self, iff_false]
      intro h0
      have h1 : (some (⟨m, hm⟩, ⟨n, hn⟩) : Option ({m : M // m ≠ 0} × {n : N // n ≠ 0})) =
          none := h0
      cases h1

/-- Evaluation of `MonoidWithZeroSmash.smashMk` on nonzero factors. -/
lemma smashMk_of_ne_zero {m : M} {n : N} (hm : m ≠ 0) (hn : n ≠ 0) :
    smashMk m n = (some (⟨m, hm⟩, ⟨n, hn⟩) : Option _) := by
  classical
  dsimp only [smashMk]
  simp only [hm, hn, ↓reduceDIte]
  rfl

/-- Equality criterion for nonzero elements formed via `MonoidWithZeroSmash.smashMk`. -/
lemma smashMk_inj {m₁ m₂ : M} {n₁ n₂ : N} (hm₁ : m₁ ≠ 0) (hn₁ : n₁ ≠ 0)
    (h : smashMk m₁ n₁ = smashMk m₂ n₂) : m₁ = m₂ ∧ n₁ = n₂ := by
  by_cases hm₂ : m₂ = 0
  · subst hm₂; rw [smashMk_zero_left] at h
    exact absurd (smashMk_eq_zero_iff.mp h) (by simp [hm₁, hn₁])
  · by_cases hn₂ : n₂ = 0
    · subst hn₂; rw [smashMk_zero_right] at h
      exact absurd (smashMk_eq_zero_iff.mp h) (by simp [hm₁, hn₁])
    · rw [smashMk_of_ne_zero hm₁ hn₁, smashMk_of_ne_zero hm₂ hn₂] at h
      have hp := Option.some.inj h
      exact ⟨congrArg Subtype.val (Prod.mk.inj hp).1, congrArg Subtype.val (Prod.mk.inj hp).2⟩

/-- Every element of `MonoidWithZeroSmash` is of the form `MonoidWithZeroSmash.smashMk`. -/
lemma exists_smashMk (x : MonoidWithZeroSmash M N) : ∃ m n, x = smashMk m n := by
  cases x with
  | none => exact ⟨0, 0, (smashMk_zero_left 0).symm⟩
  | some p => exact ⟨p.1.val, p.2.val, (smashMk_of_ne_zero p.1.property p.2.property).symm⟩

/-- Every element of `MonoidWithZeroSmash` is either $0$ or `MonoidWithZeroSmash.smashMk` of
nonzero factors. -/
lemma eq_zero_or_exists_smashMk (x : MonoidWithZeroSmash M N) :
    x = 0 ∨ ∃ (m : M) (n : N), m ≠ 0 ∧ n ≠ 0 ∧ x = smashMk m n := by
  cases x with
  | none => exact Or.inl rfl
  | some p =>
    exact Or.inr ⟨p.1.val, p.2.val, p.1.property, p.2.property,
      (smashMk_of_ne_zero p.1.property p.2.property).symm⟩

/-- Non-triviality of `MonoidWithZeroSmash` when both factors are nontrivial. -/
instance instNontrivial [Nontrivial M] [Nontrivial N] :
    Nontrivial (MonoidWithZeroSmash M N) := by
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  obtain ⟨n, hn⟩ := exists_ne (0 : N)
  exact ⟨⟨smashMk m n, 0, fun h ↦ by simp [hm, hn] at h⟩⟩

end Zero

section Algebraic

variable {M : Type u} {N : Type v}

/-- Raw multiplication helper on `MonoidWithZeroSmash`. -/
noncomputable def mulAux [Mul M] [Zero M] [Mul N] [Zero N] :
    MonoidWithZeroSmash M N → MonoidWithZeroSmash M N → MonoidWithZeroSmash M N
  | none, _ | _, none => none
  | some p, some q => smashMk (p.1.val * q.1.val) (p.2.val * q.2.val)

/-- Componentwise multiplication formula for `MonoidWithZeroSmash.mulAux` on
`MonoidWithZeroSmash.smashMk`. -/
lemma mulAux_smashMk [MulZeroClass M] [MulZeroClass N] (m₁ m₂ : M) (n₁ n₂ : N) :
    mulAux (smashMk m₁ n₁) (smashMk m₂ n₂) = smashMk (m₁ * m₂) (n₁ * n₂) := by
  by_cases hm₁ : m₁ = 0
  · subst hm₁; rw [smashMk_zero_left, zero_mul, smashMk_zero_left]; rfl
  · by_cases hn₁ : n₁ = 0
    · subst hn₁; rw [smashMk_zero_right, zero_mul, smashMk_zero_right]; rfl
    · by_cases hm₂ : m₂ = 0
      · subst hm₂; rw [smashMk_zero_left, mul_zero, smashMk_zero_left]
        rw [smashMk_of_ne_zero hm₁ hn₁]; rfl
      · by_cases hn₂ : n₂ = 0
        · subst hn₂; rw [smashMk_zero_right, mul_zero, smashMk_zero_right]
          rw [smashMk_of_ne_zero hm₁ hn₁]; rfl
        · rw [smashMk_of_ne_zero hm₁ hn₁, smashMk_of_ne_zero hm₂ hn₂]; rfl

/-- `MonoidWithZero` structure on `MonoidWithZeroSmash` with unit $1 \wedge 1$ and componentwise
smash multiplication. -/
noncomputable instance instMonoidWithZero [MonoidWithZero M] [MonoidWithZero N] :
    MonoidWithZero (MonoidWithZeroSmash M N) where
  zero := 0
  one := smashMk 1 1
  mul := mulAux
  zero_mul _ := rfl
  mul_zero x := by cases x <;> rfl
  one_mul x := by
    obtain ⟨m, n, rfl⟩ := exists_smashMk x
    change mulAux (smashMk 1 1) (smashMk m n) = smashMk m n
    rw [mulAux_smashMk, one_mul, one_mul]
  mul_one x := by
    obtain ⟨m, n, rfl⟩ := exists_smashMk x
    change mulAux (smashMk m n) (smashMk 1 1) = smashMk m n
    rw [mulAux_smashMk, mul_one, mul_one]
  mul_assoc x y z := by
    obtain ⟨m₁, n₁, rfl⟩ := exists_smashMk x
    obtain ⟨m₂, n₂, rfl⟩ := exists_smashMk y
    obtain ⟨m₃, n₃, rfl⟩ := exists_smashMk z
    change mulAux (mulAux (smashMk m₁ n₁) (smashMk m₂ n₂)) (smashMk m₃ n₃) =
      mulAux (smashMk m₁ n₁) (mulAux (smashMk m₂ n₂) (smashMk m₃ n₃))
    simp only [mulAux_smashMk, mul_assoc]

/-- The multiplicative identity in `MonoidWithZeroSmash` is $1 \wedge 1$. -/
@[simp, grind =] lemma smashMk_one_one [MonoidWithZero M] [MonoidWithZero N] :
    smashMk (1 : M) (1 : N) = 1 := rfl

/-- Multiplication of `MonoidWithZeroSmash.smashMk` elements is componentwise. -/
@[simp, grind =] lemma smashMk_mul_smashMk [MonoidWithZero M] [MonoidWithZero N]
    (m₁ m₂ : M) (n₁ n₂ : N) :
    smashMk m₁ n₁ * smashMk m₂ n₂ = smashMk (m₁ * m₂) (n₁ * n₂) :=
  mulAux_smashMk m₁ m₂ n₁ n₂

/-- Commutative `CommMonoidWithZero` structure on `MonoidWithZeroSmash` when both factors are
commutative. -/
noncomputable instance instCommMonoidWithZero [CommMonoidWithZero M] [CommMonoidWithZero N] :
    CommMonoidWithZero (MonoidWithZeroSmash M N) :=
  { instMonoidWithZero with
    mul_comm := fun x y ↦ by
      obtain ⟨m₁, n₁, rfl⟩ := exists_smashMk x
      obtain ⟨m₂, n₂, rfl⟩ := exists_smashMk y
      simp only [smashMk_mul_smashMk, mul_comm] }

/-- Absence of zero divisors in `MonoidWithZeroSmash` when both factors have no zero divisors. -/
instance instNoZeroDivisors [MonoidWithZero M] [MonoidWithZero N]
    [NoZeroDivisors M] [NoZeroDivisors N] :
    NoZeroDivisors (MonoidWithZeroSmash M N) where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} hxy := by
    rcases eq_zero_or_exists_smashMk x with rfl | ⟨m₁, n₁, hm₁, hn₁, rfl⟩
    · exact Or.inl rfl
    · rcases eq_zero_or_exists_smashMk y with rfl | ⟨m₂, n₂, hm₂, hn₂, rfl⟩
      · exact Or.inr rfl
      · rw [smashMk_mul_smashMk, smashMk_eq_zero_iff] at hxy
        rcases hxy with hm | hn
        · rcases eq_zero_or_eq_zero_of_mul_eq_zero hm with rfl | rfl <;> contradiction
        · rcases eq_zero_or_eq_zero_of_mul_eq_zero hn with rfl | rfl <;> contradiction

/-- Canonical left inclusion $M \to^{*_0} M \wedge N$ sending $m \mapsto m \wedge 1$. -/
noncomputable def smashInl (M : Type u) (N : Type v) [MonoidWithZero M] [MonoidWithZero N] :
    M →*₀ MonoidWithZeroSmash M N where
  toFun m := smashMk m 1
  map_zero' := smashMk_zero_left 1
  map_one' := smashMk_one_one
  map_mul' m₁ m₂ := by simp only [smashMk_mul_smashMk, mul_one]

/-- Pointwise evaluation of `MonoidWithZeroSmash.smashInl`. -/
@[simp, grind =] lemma smashInl_apply (M : Type u) (N : Type v)
    [MonoidWithZero M] [MonoidWithZero N] (m : M) :
    smashInl M N m = smashMk m 1 := rfl

/-- Canonical right inclusion $N \to^{*_0} M \wedge N$ sending $n \mapsto 1 \wedge n$. -/
noncomputable def smashInr (M : Type u) (N : Type v) [MonoidWithZero M] [MonoidWithZero N] :
    N →*₀ MonoidWithZeroSmash M N where
  toFun n := smashMk 1 n
  map_zero' := smashMk_zero_right 1
  map_one' := smashMk_one_one
  map_mul' n₁ n₂ := by simp only [smashMk_mul_smashMk, one_mul]

/-- Pointwise evaluation of `MonoidWithZeroSmash.smashInr`. -/
@[simp, grind =] lemma smashInr_apply (M : Type u) (N : Type v)
    [MonoidWithZero M] [MonoidWithZero N] (n : N) :
    smashInr M N n = smashMk 1 n := rfl

/-- Decomposing `MonoidWithZeroSmash.smashMk` as a product of left and right inclusions. -/
lemma smashInl_mul_smashInr [MonoidWithZero M] [MonoidWithZero N] (m : M) (n : N) :
    smashInl M N m * smashInr M N n = smashMk m n := by
  simp only [smashInl_apply, smashInr_apply, smashMk_mul_smashMk, mul_one, one_mul]

/-- Universal lift $M \wedge N \to^{*_0} P$ of a pair of monoid-with-zero homomorphisms into a
commutative monoid with zero $P$. -/
noncomputable def liftHom {P : Type w} [MonoidWithZero M] [MonoidWithZero N] [CommMonoidWithZero P]
    (f : M →*₀ P) (g : N →*₀ P) : MonoidWithZeroSmash M N →*₀ P where
  toFun
    | none => 0
    | some p => f p.1.val * g p.2.val
  map_zero' := rfl
  map_one' := by
    by_cases h1 : (1 : M) = 0
    · have hf0 : (1 : P) = 0 := by rw [← f.map_one, h1, f.map_zero]
      change (match smashMk (1 : M) (1 : N) with | none => 0 | some p => f p.1.val * g p.2.val) = 1
      rw [h1, smashMk_zero_left, zero_def, hf0]
    · by_cases h2 : (1 : N) = 0
      · have hg0 : (1 : P) = 0 := by rw [← g.map_one, h2, g.map_zero]
        change (match smashMk (1 : M) (1 : N) with
          | none => 0 | some p => f p.1.val * g p.2.val) = 1
        rw [h2, smashMk_zero_right, zero_def, hg0]
      · change (match smashMk (1 : M) (1 : N) with
          | none => 0 | some p => f p.1.val * g p.2.val) = 1
        rw [smashMk_of_ne_zero h1 h2]; simp
  map_mul' x y := by
    obtain ⟨m₁, n₁, rfl⟩ := exists_smashMk x
    obtain ⟨m₂, n₂, rfl⟩ := exists_smashMk y
    have eval_smashMk (a : M) (b : N) :
        (match smashMk a b with | none => (0 : P) | some p => f p.1.val * g p.2.val) =
          f a * g b := by
      by_cases ha : a = 0
      · subst ha; rw [smashMk_zero_left, zero_def, f.map_zero, zero_mul]
      · by_cases hb : b = 0
        · subst hb; rw [smashMk_zero_right, zero_def, g.map_zero, mul_zero]
        · rw [smashMk_of_ne_zero ha hb]
    rw [smashMk_mul_smashMk, eval_smashMk, eval_smashMk, eval_smashMk, f.map_mul, g.map_mul,
      mul_mul_mul_comm]

/-- Evaluation of `MonoidWithZeroSmash.liftHom` on `MonoidWithZeroSmash.smashMk`. -/
@[simp, grind =] lemma liftHom_smashMk {P : Type w} [MonoidWithZero M] [MonoidWithZero N]
    [CommMonoidWithZero P] (f : M →*₀ P) (g : N →*₀ P) (m : M) (n : N) :
    liftHom f g (smashMk m n) = f m * g n := by
  by_cases hm : m = 0
  · subst hm; rw [smashMk_zero_left, map_zero, f.map_zero, zero_mul]
  · by_cases hn : n = 0
    · subst hn; rw [smashMk_zero_right, map_zero, g.map_zero, mul_zero]
    · change (match smashMk m n with | none => (0 : P) | some p => f p.1.val * g p.2.val) = _
      rw [smashMk_of_ne_zero hm hn]

/-- Precomposing `MonoidWithZeroSmash.liftHom` with `MonoidWithZeroSmash.smashInl` recovers the
left homomorphism. -/
@[simp, grind =] lemma liftHom_comp_smashInl {P : Type w} [MonoidWithZero M] [MonoidWithZero N]
    [CommMonoidWithZero P] (f : M →*₀ P) (g : N →*₀ P) :
    (liftHom f g).comp (smashInl M N) = f := by
  ext m; simp [g.map_one]

/-- Precomposing `MonoidWithZeroSmash.liftHom` with `MonoidWithZeroSmash.smashInr` recovers the
right homomorphism. -/
@[simp, grind =] lemma liftHom_comp_smashInr {P : Type w} [MonoidWithZero M] [MonoidWithZero N]
    [CommMonoidWithZero P] (f : M →*₀ P) (g : N →*₀ P) :
    (liftHom f g).comp (smashInr M N) = g := by
  ext n; simp [f.map_one]

/-- Coproduct universal bijection
`(MonoidWithZeroSmash M N →*₀ P) ≃ (M →*₀ P) × (N →*₀ P)` for commutative monoids with zero
`M`, `N`, `P`. -/
noncomputable def liftHomEquiv (M : Type u) (N : Type v) (P : Type w)
    [CommMonoidWithZero M] [CommMonoidWithZero N] [CommMonoidWithZero P] :
    (MonoidWithZeroSmash M N →*₀ P) ≃ (M →*₀ P) × (N →*₀ P) where
  toFun h := (h.comp (smashInl M N), h.comp (smashInr M N))
  invFun fg := liftHom fg.1 fg.2
  left_inv h := by
    ext x
    obtain ⟨m, n, rfl⟩ := exists_smashMk x
    rw [liftHom_smashMk, MonoidWithZeroHom.comp_apply, MonoidWithZeroHom.comp_apply,
      ← h.map_mul, smashInl_mul_smashInr]
  right_inv fg := Prod.ext (liftHom_comp_smashInl fg.1 fg.2) (liftHom_comp_smashInr fg.1 fg.2)

/-- Forward evaluation of `MonoidWithZeroSmash.liftHomEquiv`. -/
@[simp, grind =] lemma liftHomEquiv_apply {P : Type w} [CommMonoidWithZero M]
    [CommMonoidWithZero N] [CommMonoidWithZero P] (h : MonoidWithZeroSmash M N →*₀ P) :
    liftHomEquiv M N P h = (h.comp (smashInl M N), h.comp (smashInr M N)) := rfl

/-- Inverse evaluation of `MonoidWithZeroSmash.liftHomEquiv`. -/
@[simp, grind =] lemma liftHomEquiv_symm_apply {P : Type w} [CommMonoidWithZero M]
    [CommMonoidWithZero N] [CommMonoidWithZero P] (fg : (M →*₀ P) × (N →*₀ P)) :
    (liftHomEquiv M N P).symm fg = liftHom fg.1 fg.2 := rfl

end Algebraic

section Witnesses

/-- Positive witness: `MonoidWithZeroSmash SignType SignType` is nontrivial, has no zero divisors,
and contains a non-unit involution `smashMk (-1) 1`. -/
theorem nontrivial_smash_signType :
    Nontrivial (MonoidWithZeroSmash SignType SignType) ∧
      NoZeroDivisors (MonoidWithZeroSmash SignType SignType) ∧
        smashMk (-1 : SignType) (1 : SignType) ≠ 0 ∧
          smashMk (-1 : SignType) (1 : SignType) ≠ 1 ∧
            smashMk (-1 : SignType) (1 : SignType) * smashMk (-1 : SignType) (1 : SignType) = 1 :=
  ⟨inferInstance, inferInstance,
    fun h ↦ by simp at h,
    fun h ↦ by
      have h1 := smashMk_inj (by decide : (-1 : SignType) ≠ 0) (by decide : (1 : SignType) ≠ 0)
        (h.trans smashMk_one_one.symm)
      exact absurd h1.1 (by decide),
    by simp⟩

/-- Existential non-vacuity witness for `MonoidWithZeroSmash` and `NoZeroDivisors`. -/
theorem exists_nontrivial_smash :
    ∃ (M N : Type) (_ : CommMonoidWithZero M) (_ : CommMonoidWithZero N),
      Nontrivial (MonoidWithZeroSmash M N) ∧ NoZeroDivisors (MonoidWithZeroSmash M N) :=
  ⟨SignType, SignType, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Negative witness: `MonoidWithZeroSmash (ZMod 4) SignType` fails `NoZeroDivisors` because
`smashMk 2 1 ≠ 0` yet `smashMk 2 1 * smashMk 2 1 = 0`. -/
theorem not_noZeroDivisors_smash_zmod_four :
    ¬ NoZeroDivisors (MonoidWithZeroSmash (ZMod 4) SignType) := fun _ ↦ by
  have hne : smashMk (2 : ZMod 4) (1 : SignType) ≠ 0 := by
    rw [ne_eq, smashMk_eq_zero_iff]; decide
  have hmul : smashMk (2 : ZMod 4) (1 : SignType) * smashMk (2 : ZMod 4) (1 : SignType) = 0 := by
    rw [smashMk_mul_smashMk, show (2 : ZMod 4) * 2 = 0 by decide, smashMk_zero_left]
  exact hne ((mul_self_eq_zero).mp hmul)

/-- Existential sharpness witness showing that `MonoidWithZeroSmash` can be nontrivial while
failing `NoZeroDivisors` when a factor has zero divisors. -/
theorem exists_not_noZeroDivisors_smash :
    ∃ (M N : Type) (_ : CommMonoidWithZero M) (_ : CommMonoidWithZero N),
      Nontrivial (MonoidWithZeroSmash M N) ∧ ¬ NoZeroDivisors (MonoidWithZeroSmash M N) :=
  have : Nontrivial (ZMod 4) := ⟨⟨0, 2, by decide⟩⟩
  ⟨ZMod 4, SignType, inferInstance, inferInstance, inferInstance,
    not_noZeroDivisors_smash_zmod_four⟩

end Witnesses

end MonoidWithZeroSmash

end SegalGammaSet

end PointedMonoidSmash

section LevelOneAndUlift

universe v u

namespace SAlgebra

/-- Level-$1$ monoid with zero $A(1_+)$ of an $\mathbb{S}$-algebra $A$. -/
@[ext] structure Obj1 (A : SAlgebra.{u}) : Type u where
  /-- Underlying element in $A(1_+)$. -/
  val : A.obj 1

namespace Obj1

/-- `MonoidWithZero` structure on `SAlgebra.Obj1` induced by `A.one`, `A.zero 1`, and `A.mul` at
arity $k = \ell = 1$. -/
instance instMonoidWithZero (A : SAlgebra.{u}) : MonoidWithZero A.Obj1 where
  zero := ⟨A.zero 1⟩
  one := ⟨A.one⟩
  mul x y := ⟨A.mul x.val y.val⟩
  zero_mul y := Obj1.ext (A.mul_zero_left y.val)
  mul_zero x := Obj1.ext (A.mul_zero_right x.val)
  one_mul y := Obj1.ext (by
    have h := A.one_mul y.val
    rw [SegalGammaOp.smashLeftUnitor_mk_one] at h
    exact (A.map_id 1 _).symm.trans h)
  mul_one x := Obj1.ext (by
    have h := A.mul_one x.val
    rw [SegalGammaOp.smashRightUnitor_mk_one] at h
    exact (A.map_id 1 _).symm.trans h)
  mul_assoc x y z := Obj1.ext (by
    have h := A.mul_assoc x.val y.val z.val
    rw [SegalGammaOp.smashAssociator_mk_one] at h
    exact (A.map_id 1 _).symm.trans h)

/-- Underlying value of $0 \in A.\mathrm{Obj1}$. -/
@[simp, grind =] lemma zero_val (A : SAlgebra.{u}) : (0 : A.Obj1).val = A.zero 1 := rfl

/-- Underlying value of $1 \in A.\mathrm{Obj1}$. -/
@[simp, grind =] lemma one_val (A : SAlgebra.{u}) : (1 : A.Obj1).val = A.one := rfl

/-- Underlying value of multiplication in `SAlgebra.Obj1`. -/
@[simp, grind =] lemma mul_val (A : SAlgebra.{u}) (x y : A.Obj1) :
    (x * y).val = A.mul x.val y.val := rfl

end Obj1

/-- `CommMonoidWithZero` structure on `SAlgebra.Obj1` for a commutative $\mathbb{S}$-algebra. -/
@[instance_reducible] def commMonoidWithZeroObj1 (A : SAlgebra.{u}) (hA : IsCommSAlgebra A) :
    CommMonoidWithZero A.Obj1 :=
  { Obj1.instMonoidWithZero A with
    mul_comm := fun x y ↦ Obj1.ext (by
      change A.mul x.val y.val = A.mul y.val x.val
      have h := hA x.val y.val
      rw [SegalGammaOp.smashBraiding_mk_one] at h
      exact (A.map_id 1 _).symm.trans h) }

/-- Level-$1$ `MonoidWithZeroHom` induced by an $\mathbb{S}$-algebra morphism $A \longrightarrow
B$. -/
def Hom.toObj1Hom {A B : SAlgebra.{u}} (φ : A ⟶ B) : A.Obj1 →*₀ B.Obj1 where
  toFun x := ⟨φ.toHom.app 1 x.val⟩
  map_zero' := Obj1.ext (SModule.app_zero φ.toHom 1)
  map_one' := Obj1.ext φ.map_one
  map_mul' x y := Obj1.ext (φ.map_mul x.val y.val)

/-- Pointwise evaluation of `SAlgebra.Hom.toObj1Hom`. -/
@[simp, grind =] lemma Hom.toObj1Hom_apply {A B : SAlgebra.{u}} (φ : A ⟶ B) (x : A.Obj1) :
    (φ.toObj1Hom x).val = φ.toHom.app 1 x.val := rfl

/-- `SAlgebra.Hom.toObj1Hom` sends the identity morphism to the identity homomorphism. -/
@[simp, grind =] lemma Hom.toObj1Hom_id (A : SAlgebra.{u}) :
    (𝟙 A : A ⟶ A).toObj1Hom = MonoidWithZeroHom.id A.Obj1 := rfl

/-- `SAlgebra.Hom.toObj1Hom` preserves composition of $\mathbb{S}$-algebra morphisms. -/
@[simp, grind =] lemma Hom.toObj1Hom_comp {A B C : SAlgebra.{u}} (φ : A ⟶ B) (ψ : B ⟶ C) :
    (φ ≫ ψ).toObj1Hom = ψ.toObj1Hom.comp φ.toObj1Hom := rfl

end SAlgebra

namespace SegalGammaSet

/-- Multiplicative equivalence identifying `(emSAlgebra R).Obj1` with `R` (and preserving $0$ and
$1$ as `MonoidWithZero`s) for any semiring `R`. -/
def emObj1Equiv (R : Type u) [Semiring R] : (emSAlgebra R).Obj1 ≃* R where
  toFun x := x.val 0
  invFun r := ⟨fun _ ↦ r⟩
  left_inv x := SAlgebra.Obj1.ext (funext fun i ↦ congrArg x.val (Subsingleton.elim 0 i))
  right_inv _ := rfl
  map_mul' x y := by
    let x' : Fin 1 → R := x.val
    let y' : Fin 1 → R := y.val
    change (emSAlgebra R).mul x' y' (finProdFinEquiv ((0 : Fin 1), (0 : Fin 1))) = x' 0 * y' 0
    rw [emSAlgebra_mul_finProdFinEquiv]

/-- Forward evaluation of `emObj1Equiv`. -/
@[simp, grind =] lemma emObj1Equiv_apply (R : Type u) [Semiring R] (x : (emSAlgebra R).Obj1) :
    emObj1Equiv R x = x.val 0 := rfl

/-- Inverse evaluation of `emObj1Equiv`. -/
@[simp, grind =] lemma emObj1Equiv_symm_apply (R : Type u) [Semiring R] (r : R) (i : Fin 1) :
    ((emObj1Equiv R).symm r).val i = r := rfl

/-- `emObj1Equiv` maps $0$ to $0 \in R$. -/
@[grind =] lemma emObj1Equiv_zero (R : Type u) [Semiring R] :
    emObj1Equiv R 0 = 0 := rfl

/-- `emObj1Equiv` maps $1$ to $1 \in R$. -/
@[grind =] lemma emObj1Equiv_one (R : Type u) [Semiring R] :
    emObj1Equiv R 1 = 1 := rfl

end SegalGammaSet

namespace SModule

/-- Universe-lifted $\mathbb{S}$-module `ULift.{v, u} (M.obj k)` at each arity $k \in
\mathbb{N}$. -/
def ulift (M : SModule.{u}) : SModule.{max u v} where
  obj k := ULift.{v, u} (M.obj k)
  zero k := ULift.up (M.zero k)
  subsingleton_zero := ⟨fun x y ↦ ULift.ext
    ((M.eq_zero_of_zero x.down).trans (M.eq_zero_of_zero y.down).symm)⟩
  map f x := ULift.up (M.map f x.down)
  map_zero f := congrArg ULift.up (M.map_zero f)
  map_id k x := ULift.ext (M.map_id k x.down)
  map_comp f g x := congrArg ULift.up (M.map_comp f g x.down)

/-- Level-$k$ carrier of `SModule.ulift`. -/
@[simp, grind =] lemma ulift_obj (M : SModule.{u}) (k : ℕ) :
    (M.ulift.{v, u}).obj k = ULift.{v, u} (M.obj k) := rfl

/-- Level-$k$ basepoint of `SModule.ulift`. -/
@[simp, grind =] lemma ulift_zero (M : SModule.{u}) (k : ℕ) :
    (M.ulift.{v, u}).zero k = ULift.up (M.zero k) := rfl

/-- Functorial action on `SModule.ulift`. -/
@[simp, grind =] lemma ulift_map (M : SModule.{u}) {k ℓ : ℕ}
    (f : SegalGammaOp.mk k ⟶ SegalGammaOp.mk ℓ) (x : (M.ulift.{v, u}).obj k) :
    (M.ulift.{v, u}).map f x = ULift.up (M.map f x.down) := rfl

/-- Universe-lifted morphism of $\mathbb{S}$-modules. -/
def Hom.ulift {M N : SModule.{u}} (φ : M ⟶ N) : M.ulift.{v, u} ⟶ N.ulift.{v, u} :=
  homMk (fun k x ↦ ULift.up (φ.app k x.down))
    (fun k ↦ congrArg ULift.up (app_zero φ k))
    (fun f x ↦ congrArg ULift.up (naturality φ f x.down))

/-- Levelwise evaluation of `SModule.Hom.ulift`. -/
@[simp, grind =] lemma Hom.ulift_app {M N : SModule.{u}} (φ : M ⟶ N) (k : ℕ)
    (x : (M.ulift.{v, u}).obj k) :
    (Hom.ulift.{v, u} φ).app k x = ULift.up (φ.app k x.down) := rfl

end SModule

namespace SAlgebra

/-- Universe-lifted $\mathbb{S}$-algebra over `SModule.ulift`. -/
def ulift (A : SAlgebra.{u}) : SAlgebra.{max u v} where
  toSModule := A.toSModule.ulift.{v, u}
  one := ULift.up A.one
  mul x y := ULift.up (A.mul x.down y.down)
  mul_zero_left y := congrArg ULift.up (A.mul_zero_left y.down)
  mul_zero_right x := congrArg ULift.up (A.mul_zero_right x.down)
  mul_naturality f g x y := congrArg ULift.up (A.mul_naturality f g x.down y.down)
  one_mul y := ULift.ext (A.one_mul y.down)
  mul_one x := ULift.ext (A.mul_one x.down)
  mul_assoc x y z := congrArg ULift.up (A.mul_assoc x.down y.down z.down)

/-- Underlying $\mathbb{S}$-module of `SAlgebra.ulift`. -/
@[simp, grind =] lemma ulift_toSModule (A : SAlgebra.{u}) :
    (A.ulift.{v, u}).toSModule = A.toSModule.ulift.{v, u} := rfl

/-- Unit element of `SAlgebra.ulift`. -/
@[simp, grind =] lemma ulift_one (A : SAlgebra.{u}) :
    (A.ulift.{v, u}).one = ULift.up A.one := rfl

/-- Smash multiplication of `SAlgebra.ulift`. -/
@[simp, grind =] lemma ulift_mul (A : SAlgebra.{u}) {k ℓ : ℕ}
    (x : (A.ulift.{v, u}).obj k) (y : (A.ulift.{v, u}).obj ℓ) :
    (A.ulift.{v, u}).mul x y = ULift.up (A.mul x.down y.down) := rfl

/-- Universe-lifted morphism of $\mathbb{S}$-algebras. -/
def Hom.ulift {A B : SAlgebra.{u}} (φ : A ⟶ B) : A.ulift.{v, u} ⟶ B.ulift.{v, u} where
  toHom := SModule.Hom.ulift.{v, u} φ.toHom
  map_one := congrArg ULift.up φ.map_one
  map_mul x y := congrArg ULift.up (φ.map_mul x.down y.down)

/-- Underlying $\mathbb{S}$-module morphism of `SAlgebra.Hom.ulift`. -/
@[simp, grind =] lemma Hom.ulift_toHom {A B : SAlgebra.{u}} (φ : A ⟶ B) :
    (Hom.ulift.{v, u} φ).toHom = SModule.Hom.ulift.{v, u} φ.toHom := rfl

end SAlgebra

/-- Universe lifting preserves commutativity of an $\mathbb{S}$-algebra. -/
theorem IsCommSAlgebra.ulift {A : SAlgebra.{u}} (hA : IsCommSAlgebra A) :
    IsCommSAlgebra A.ulift.{v, u} := fun x y ↦
  congrArg ULift.up (hA x.down y.down)

namespace SegalGammaSet

/-- Universe-lifted spherical monoid $\mathbb{S}$-algebra $\mathbb{S}[\pm 1]$ in universe `u`. -/
def spmSAlgebraU : SAlgebra.{u} := SAlgebra.ulift.{u, 0} spmSAlgebra

/-- The universe-lifted spherical monoid $\mathbb{S}$-algebra $\mathbb{S}[\pm 1]$ is
commutative. -/
theorem isCommSAlgebra_spmSAlgebraU : IsCommSAlgebra spmSAlgebraU.{u} :=
  isCommSAlgebra_spmSAlgebra.ulift

/-- Canonical sign element $-1 \in \mathbb{S}[\pm 1](1_+)$ in `spmSAlgebraU`. -/
def spmSAlgebraUEps : spmSAlgebraU.{u}.obj 1 := ULift.up (SpmElem.neg 0)

/-- The canonical sign element `spmSAlgebraUEps` squares to $1$ in `spmSAlgebraU`. -/
@[simp, grind =] lemma spmSAlgebraUEps_mul_self :
    spmSAlgebraU.{u}.mul spmSAlgebraUEps spmSAlgebraUEps = spmSAlgebraU.{u}.one := by
  change ULift.up (SpmElem.mul (SpmElem.neg (0 : Fin 1)) (SpmElem.neg (0 : Fin 1))) =
    ULift.up (SpmElem.pos (0 : Fin 1))
  have h : SpmElem.neg (0 : Fin 1) = SpmElem.mkSign (-1) (0 : Fin 1).succ := rfl
  have hp : SegalGammaOp.smashPair (0 : Fin 1) (0 : Fin 1) = (0 : Fin 1).succ := by
    rcases Fin.eq_zero_or_eq_succ (SegalGammaOp.smashPair (0 : Fin 1) (0 : Fin 1)) with
      h0 | ⟨r, hr⟩
    · exact absurd h0 (SegalGammaOp.smashPair_ne_zero 0 0)
    · have hr0 : r = 0 := Fin.ext (by have := r.isLt; omega)
      rw [hr0] at hr; exact hr
  rw [h, SpmElem.mul_mkSign, show (-1 : SignType) * -1 = 1 by decide, sphereMul_succ_succ, hp]
  rfl

/-- In `spmSAlgebraU.Obj1`, the sign element `spmSAlgebraUEps` squares to $1$. -/
@[simp, grind =] lemma spmSAlgebraUEps_obj1_sq :
    (⟨spmSAlgebraUEps.{u}⟩ : spmSAlgebraU.{u}.Obj1) * ⟨spmSAlgebraUEps.{u}⟩ = 1 :=
  SAlgebra.Obj1.ext spmSAlgebraUEps_mul_self

private lemma spmToEmU_naturality (R : Type u) [Ring R] {k ℓ : ℕ}
    (f : SegalGammaOp.mk k ⟶ SegalGammaOp.mk ℓ) (w : SpmElem k) :
    SpmElem.toEm R (SpmElem.map f w) = emMapFun f (SpmElem.toEm R w) := funext fun j ↦ by
  obtain ⟨c, x, rfl⟩ := SpmElem.exists_mkSign w
  rw [SpmElem.map_mkSign, SpmElem.toEm_mkSign, emMapFun_def]
  refine Fin.cases (by simp [(Fin.succ_ne_zero _).symm]) (fun i ↦ ?_) x
  rw [Finset.sum_eq_single i]
  · simp [SpmElem.toEm_mkSign]
  · intro i' _ hii'; rw [SpmElem.toEm_mkSign]; simp [Fin.succ_inj, hii'.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma spmToEmU_map_mul (R : Type u) [Ring R] {k ℓ : ℕ} (w₁ : SpmElem k) (w₂ : SpmElem ℓ) :
    SpmElem.toEm R (SpmElem.mul w₁ w₂) =
      (emSAlgebra R).mul (SpmElem.toEm R w₁) (SpmElem.toEm R w₂) := funext fun p ↦ by
  obtain ⟨⟨i', j'⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨c₁, x, rfl⟩ := SpmElem.exists_mkSign w₁
  obtain ⟨c₂, y, rfl⟩ := SpmElem.exists_mkSign w₂
  rw [emSAlgebra_mul_finProdFinEquiv, SpmElem.mul_mkSign, SpmElem.toEm_mkSign,
    SpmElem.toEm_mkSign, SpmElem.toEm_mkSign, SignType.coe_mul]
  refine Fin.cases (by simp [(Fin.succ_ne_zero _).symm]) (fun i ↦ ?_) x
  refine Fin.cases (by simp [(Fin.succ_ne_zero _).symm]) (fun j ↦ ?_) y
  rw [sphereMul_succ_succ]
  change (if SegalGammaOp.smashPair i j = SegalGammaOp.smashPair i' j' then _ else 0) = _
  simp only [SegalGammaOp.smashPair_inj, Fin.succ_inj]; split_ifs <;> simp_all

/-- Canonical $\mathbb{S}$-algebra morphism $\mathbb{S}[\pm 1] \longrightarrow HR$ for a ring $R$
in arbitrary universe `u`. -/
def spmToEmSAlgebraHomU (R : Type u) [Ring R] : SAlgebra.Hom spmSAlgebraU.{u} (emSAlgebra R) where
  toHom := SModule.homMk (fun _ w ↦ SpmElem.toEm R w.down) (fun _ ↦ rfl)
    (fun f w ↦ by exact spmToEmU_naturality R f w.down)
  map_one := funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl
  map_mul w₁ w₂ := by exact spmToEmU_map_mul R w₁.down w₂.down

/-- Levelwise evaluation of `spmToEmSAlgebraHomU`. -/
@[simp, grind =] lemma spmToEmSAlgebraHomU_toHom_app (R : Type u) [Ring R] (k : ℕ)
    (w : spmSAlgebraU.{u}.obj k) :
    (spmToEmSAlgebraHomU R).toHom.app k w = SpmElem.toEm R w.down := rfl

/-- `spmToEmSAlgebraHomU` sends `spmSAlgebraUEps` to the constant $-1$ tuple in $HR(1_+)$. -/
@[grind =] theorem spmToEmSAlgebraHomU_eps (R : Type u) [Ring R] :
    (spmToEmSAlgebraHomU R).toHom.app 1 spmSAlgebraUEps.{u} = fun _ ↦ (-1 : R) :=
  funext fun i ↦ by rw [Subsingleton.elim i 0, spmToEmSAlgebraHomU_toHom_app]; rfl

end SegalGammaSet

end LevelOneAndUlift
