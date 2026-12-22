module

public import PaperLib.Combinatorics.Digraph.PathJoinProduct

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# Augmented Join Chain Maps and Component Extraction for GLMY Path Complexes

This module develops the chain-level augmented join product on GLMY path complexes and its
bidegree component extraction over any commutative ring `R` under standard Lean axioms:

1. **Allowed and $\partial$-invariant join maps (`CommRing R`)**: `regInl_mem_allowedSubmodule`,
   `regInr_mem_allowedSubmodule`, `regJoin_mem_allowedSubmodule`,
   `joinPath_mem_augAllowedSubmodule`, `joinPath_mem_augInvariantSubmodule`, degree reindexing
   `PathComplex.augInvariantCast` and `PathComplex.augChainCast`, bilinear maps
   `augInvariantJoin` and `augChainJoin` satisfying the graded Leibniz boundary rule, and
   `PathComplex.augStdInnerStructure` multiplicativity and bidegree orthogonality.
2. **Component extraction and allowed decomposition (`CommRing R`)**: injective bidegree indexing
   `joinPathIndex`, component projections `joinAugEval` and `augJoinEval`, orthogonality
   (`augJoinEval_joinPath_eq`, `augJoinEval_joinPath_of_ne`), and the allowed-chain decomposition
   identity over bidegrees `(m - 1, r - m)`.

## Literature references

- A. Grigor'yan, Y. Muranov, S.-T. Yau, *Homologies of digraphs and Künneth formulas*, Comm. Anal.
  Geom. 25 (2017), 969–1018.
- A. Grigor'yan, Y. Lin, Y. Muranov, S.-T. Yau, *Path complexes and their homologies*, J. Math.
  Sci. 248 (2020), no. 5, 564–599.

## Main declarations

- `PathHomology.regInl_mem_allowedSubmodule`, `PathHomology.regInr_mem_allowedSubmodule`,
  `PathHomology.regJoin_mem_allowedSubmodule`
- `PathHomology.joinPath_mem_augAllowedSubmodule`,
  `PathHomology.joinPath_mem_augInvariantSubmodule`, `PathHomology.augInvariantJoin`,
  `PathHomology.augInvariantBoundary_augInvariantJoin`, `PathHomology.augChainJoin`
- `PathHomology.augStdInnerStructure_augChainJoin_eq`,
  `PathHomology.augStdInnerStructure_augChainJoin_of_ne`
- `PathHomology.joinPathIndex`, `PathHomology.joinAugEval`, `PathHomology.augJoinEval`,
  `PathHomology.augJoinEval_joinPath_eq`, `PathHomology.augJoinEval_joinPath_of_ne`,
  `PathHomology.sum_tensorLift_joinPath_augJoinEval_eq`,
  `PathHomology.augJoinEval_mem_range_allowedSubmodule`

## References

* Alexander Grigor'yan, Yong Lin, Shing-Tung Yau, *Torsion of digraphs and path complexes*,
  arXiv:2012.07302 (2020) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory
open scoped TensorProduct

universe u v w

namespace PathHomology

section AllowedAndInvariantJoin
variable {V : Type*} {X : Type u} {Y : Type v}

/-- Canonical linear equivalence identifying `RegularPathSpace R V p` with
`AugmentedRegularSpace R V (p : ℤ)`. -/
noncomputable def augOfRegular (R : Type*) [CommRing R] (V : Type*) (p : ℕ) :
    RegularPathSpace R V p ≃ₗ[R] AugmentedRegularSpace R V (p : ℤ) :=
  LinearEquiv.refl R _

/-- `augOfRegular R V p v` is definitionally equal to `v` in `AugmentedRegularSpace R V (p : ℤ)`.
-/
theorem augOfRegular_eq {R : Type*} [CommRing R] {V : Type*} {p : ℕ}
    (v : RegularPathSpace R V p) :
    augOfRegular R V p v = v := by rfl

private def regPathCast {p q : ℕ} (h : p = q) (γ : RegularPath V p) : RegularPath V q :=
  ⟨γ.val ∘ Fin.cast (by rw [h]),
    ElementaryPath.isRegular_iff.mpr fun k ↦
      (ElementaryPath.isRegular_iff.mp γ.property) ⟨k.val, by omega⟩⟩

private theorem regPathCast_rfl {p : ℕ} (γ : RegularPath V p) : regPathCast rfl γ = γ :=
  RegularPath.ext fun _ ↦ rfl

private theorem regPathCast_injective {p q : ℕ} (h : p = q) :
    Function.Injective (regPathCast (V := V) h) := by
  subst h; intro a b hab; simpa [regPathCast_rfl] using hab

/-- `regInl R p` maps `PX.allowedSubmodule R p` into `(PX.join PY).allowedSubmodule R p`. -/
theorem regInl_mem_allowedSubmodule {PX : PathComplex X} {PY : PathComplex Y} {R : Type*}
    [CommRing R] {p : ℕ} {u : RegularPathSpace R X p} (hu : u ∈ PX.allowedSubmodule R p) :
    regInl (Y := Y) R p u ∈ (PX.join PY).allowedSubmodule R p := by
  rw [PathComplex.allowedSubmodule_eq_span] at hu
  refine Submodule.span_induction (p := fun u _ ↦ regInl (Y := Y) R p u ∈
      (PX.join PY).allowedSubmodule R p)
    ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun _ _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ _ ha) hu
  rintro _ ⟨x, hx, rfl⟩
  rw [regInl_regBasisElem]
  exact (PX.join PY).regBasisElem_mem_allowedSubmodule
    ((PathComplex.mem_join_allowed_iff PX PY).mpr (Or.inl ⟨x, hx, rfl⟩))

/-- `regInr R q` maps `PY.allowedSubmodule R q` into `(PX.join PY).allowedSubmodule R q`. -/
theorem regInr_mem_allowedSubmodule {PX : PathComplex X} {PY : PathComplex Y} {R : Type*}
    [CommRing R] {q : ℕ} {v : RegularPathSpace R Y q} (hv : v ∈ PY.allowedSubmodule R q) :
    regInr (X := X) R q v ∈ (PX.join PY).allowedSubmodule R q := by
  rw [PathComplex.allowedSubmodule_eq_span] at hv
  refine Submodule.span_induction (p := fun v _ ↦ regInr (X := X) R q v ∈
      (PX.join PY).allowedSubmodule R q)
    ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun _ _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ _ ha) hv
  rintro _ ⟨y, hy, rfl⟩
  rw [regInr_regBasisElem]
  exact (PX.join PY).regBasisElem_mem_allowedSubmodule
    ((PathComplex.mem_join_allowed_iff PX PY).mpr (Or.inr (Or.inl ⟨y, hy, rfl⟩)))

/-- `regJoin R p q` maps allowed `p`- and `q`-chains into
`(PX.join PY).allowedSubmodule R (p + q + 1)`. -/
theorem regJoin_mem_allowedSubmodule {PX : PathComplex X} {PY : PathComplex Y} {R : Type*}
    [CommRing R] {p q : ℕ} {u : RegularPathSpace R X p} {v : RegularPathSpace R Y q}
    (hu : u ∈ PX.allowedSubmodule R p) (hv : v ∈ PY.allowedSubmodule R q) :
    regJoin R p q u v ∈ (PX.join PY).allowedSubmodule R (p + q + 1) := by
  rw [PathComplex.allowedSubmodule_eq_span] at hu hv
  refine Submodule.span_induction (p := fun u _ ↦ regJoin R p q u v ∈
      (PX.join PY).allowedSubmodule R (p + q + 1))
    ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ ha hb)
    (fun _ _ _ ha ↦ by rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ _ ha) hu
  rintro _ ⟨x, hx, rfl⟩
  refine Submodule.span_induction (p := fun v _ ↦ regJoin R p q (regBasisElem R x) v ∈
      (PX.join PY).allowedSubmodule R (p + q + 1))
    ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun _ _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ _ ha) hv
  rintro _ ⟨y, hy, rfl⟩
  rw [regJoin_regBasisElem]
  exact (PX.join PY).regBasisElem_mem_allowedSubmodule
    ((PathComplex.mem_join_allowed_iff PX PY).mpr
      (Or.inr (Or.inr ⟨p, q, rfl, x, y, hx, hy, rfl⟩)))

@[simp] theorem augCast_mem_augAllowedSubmodule_iff {P : PathComplex V} {R : Type*} [CommRing R]
    {i j : ℤ} (h : i = j) {v : AugmentedRegularSpace R V i} :
    augCast R V h v ∈ P.augAllowedSubmodule R j ↔ v ∈ P.augAllowedSubmodule R i := by
  subst h; simp

@[simp] theorem augCast_mem_augInvariantSubmodule_iff {P : PathComplex V} {R : Type*} [CommRing R]
    {i j : ℤ} (h : i = j) {v : AugmentedRegularSpace R V i} :
    augCast R V h v ∈ P.augInvariantSubmodule R j ↔ v ∈ P.augInvariantSubmodule R i := by
  subst h; simp

private theorem int_cases_aug (i : ℤ) : (∃ p : ℕ, i = (p : ℤ)) ∨ i = -1 ∨ i < -1 := by
  cases i with
  | ofNat p => exact Or.inl ⟨p, rfl⟩
  | negSucc k =>
    cases k with
    | zero => exact Or.inr (Or.inl rfl)
    | succ k' => exact Or.inr (Or.inr (by rw [Int.negSucc_eq]; omega))

private theorem augCast_augOfRegular_mem_augAllowedSubmodule_iff {P : PathComplex V}
    {R : Type*} [CommRing R] {p : ℕ} {j : ℤ} (h : (p : ℤ) = j) (v : RegularPathSpace R V p) :
    augCast R V h (augOfRegular R V p v) ∈ P.augAllowedSubmodule R j ↔
      v ∈ P.allowedSubmodule R p := by
  rw [augCast_mem_augAllowedSubmodule_iff]; rfl

/-- `joinPath R i j` maps `PX.augAllowedSubmodule R i` and `PY.augAllowedSubmodule R j` into
`(PX.join PY).augAllowedSubmodule R (i + j + 1)`. -/
theorem joinPath_mem_augAllowedSubmodule {PX : PathComplex X} {PY : PathComplex Y} {R : Type*}
    [CommRing R] {i j : ℤ} {u : AugmentedRegularSpace R X i} {v : AugmentedRegularSpace R Y j}
    (hu : u ∈ PX.augAllowedSubmodule R i) (hv : v ∈ PY.augAllowedSubmodule R j) :
    joinPath R i j u v ∈ (PX.join PY).augAllowedSubmodule R (i + j + 1) := by
  rcases int_cases_aug i with ⟨p, rfl⟩ | rfl | hi
  · rcases int_cases_aug j with ⟨q, rfl⟩ | rfl | hj
    · let u' : RegularPathSpace R X p := (augOfRegular R X p).symm u
      let v' : RegularPathSpace R Y q := (augOfRegular R Y q).symm v
      have hu' : u' ∈ PX.allowedSubmodule R p := hu
      have hv' : v' ∈ PY.allowedSubmodule R q := hv
      change joinPath R (p : ℤ) (q : ℤ) u' v' ∈
        (PX.join PY).augAllowedSubmodule R ((p : ℤ) + (q : ℤ) + 1)
      rw [joinPath_ofNat_ofNat]
      exact (regJoin_mem_allowedSubmodule hu' hv' :
        regJoin R p q u' v' ∈ (PX.join PY).allowedSubmodule R (p + q + 1))
    · let u' : RegularPathSpace R X p := (augOfRegular R X p).symm u
      have hu' : u' ∈ PX.allowedSubmodule R p := hu
      change joinPath R (p : ℤ) (-1) u' v ∈ (PX.join PY).augAllowedSubmodule R ((p : ℤ) + -1 + 1)
      rw [joinPath_ofNat_negOne]
      refine Submodule.smul_mem _ _ ?_
      rw [← augOfRegular_eq (regInl R p u'), augCast_augOfRegular_mem_augAllowedSubmodule_iff]
      exact regInl_mem_allowedSubmodule hu'
    · rw [joinPath_lt_negOne_right R hj]
      exact Submodule.zero_mem _
  · rcases int_cases_aug j with ⟨q, rfl⟩ | rfl | hj
    · let v' : RegularPathSpace R Y q := (augOfRegular R Y q).symm v
      have hv' : v' ∈ PY.allowedSubmodule R q := hv
      change joinPath R (-1) (q : ℤ) u v' ∈ (PX.join PY).augAllowedSubmodule R (-1 + (q : ℤ) + 1)
      rw [joinPath_negOne_ofNat]
      refine Submodule.smul_mem _ _ ?_
      rw [← augOfRegular_eq (regInr R q v'), augCast_augOfRegular_mem_augAllowedSubmodule_iff]
      exact regInr_mem_allowedSubmodule hv'
    · rw [joinPath_negOne_negOne]
      refine Submodule.smul_mem _ _ ?_
      change augEmptyElem R (X ⊕ Y) ∈ (PX.join PY).augAllowedSubmodule R (-1)
      rw [PathComplex.augAllowedSubmodule_negOne]
      exact Submodule.mem_top
    · rw [joinPath_lt_negOne_right R hj]
      exact Submodule.zero_mem _
  · rw [joinPath_lt_negOne_left R hi]
    exact Submodule.zero_mem _

/-- Membership in `P.augInvariantSubmodule R i` characterized uniformly across all `i : ℤ`. -/
theorem PathComplex.mem_augInvariantSubmodule_iff (P : PathComplex V) {R : Type*} [CommRing R]
    {i : ℤ} {v : AugmentedRegularSpace R V i} :
    v ∈ P.augInvariantSubmodule R i ↔
      v ∈ P.augAllowedSubmodule R i ∧ augBoundary R V i v ∈ P.augAllowedSubmodule R (i - 1) := by
  rcases int_cases_aug i with ⟨p, rfl⟩ | rfl | hi
  · cases p with
    | zero =>
      let v' : RegularPathSpace R V 0 := (augOfRegular R V 0).symm v
      have hv0 : v ∈ P.augInvariantSubmodule R (0 : ℤ) ↔ v' ∈ P.invariantSubmodule R 0 := by rfl
      have hvA0 : v ∈ P.augAllowedSubmodule R (0 : ℤ) ↔ v' ∈ P.allowedSubmodule R 0 := by rfl
      have hbd0 : augBoundary R V (0 : ℤ) v = augmentation R V v' := augBoundary_zero_apply v'
      change v ∈ P.augInvariantSubmodule R 0 ↔
        v ∈ P.augAllowedSubmodule R 0 ∧ augBoundary R V 0 v ∈ P.augAllowedSubmodule R (0 - 1)
      rw [hv0, hvA0, hbd0, PathComplex.invariantSubmodule_zero]
      simp [PathComplex.augAllowedSubmodule_negOne]
    | succ p' =>
      let v' : RegularPathSpace R V (p' + 1) := (augOfRegular R V (p' + 1)).symm v
      have hvp : v ∈ P.augInvariantSubmodule R (((p' + 1 : ℕ) : ℤ)) ↔
          v' ∈ P.invariantSubmodule R (p' + 1) := by rfl
      have hvAp : v ∈ P.augAllowedSubmodule R (((p' + 1 : ℕ) : ℤ)) ↔
          v' ∈ P.allowedSubmodule R (p' + 1) := by rfl
      have hbdp : augBoundary R V (((p' + 1 : ℕ) : ℤ)) v =
          augCast R V (by simp [Int.ofNat_eq_natCast] :
            Int.ofNat p' = ((p' + 1 : ℕ) : ℤ) - 1)
            (augOfRegular R V p' (regularBoundary R V p' v')) := rfl
      rw [hvp, hvAp, hbdp, PathComplex.mem_invariantSubmodule_succ,
        augCast_augOfRegular_mem_augAllowedSubmodule_iff]
  · simp only [PathComplex.augInvariantSubmodule_negOne, PathComplex.augAllowedSubmodule_negOne,
      Submodule.mem_top, true_and]
    have hb : augBoundary R V (-1) v = 0 := by
      change augBoundary R V (Int.negSucc 0) v = 0
      rw [augBoundary_negSucc, LinearMap.zero_apply]
    rw [hb]
    exact ⟨fun _ ↦ Submodule.zero_mem _, fun _ ↦ trivial⟩
  · simp only [PathComplex.augInvariantSubmodule_eq_bot_of_lt_negOne P R hi,
      PathComplex.augAllowedSubmodule_eq_bot_of_lt_negOne P R hi,
      PathComplex.augAllowedSubmodule_eq_bot_of_lt_negOne P R (by omega : i - 1 < -1),
      Submodule.mem_bot]
    have hb : augBoundary R V i v = 0 := by
      have : ∀ (k : ℕ), i = Int.negSucc (k + 1) → augBoundary R V i v = 0 := by
        rintro k rfl; rw [augBoundary_negSucc, LinearMap.zero_apply]
      exact this (-2 - i).toNat (by rw [Int.negSucc_eq]; omega)
    simp [hb]

/-- `joinPath R i j` maps `PX.augInvariantSubmodule R i` and `PY.augInvariantSubmodule R j` into
`(PX.join PY).augInvariantSubmodule R (i + j + 1)`. -/
theorem joinPath_mem_augInvariantSubmodule {PX : PathComplex X} {PY : PathComplex Y} {R : Type*}
    [CommRing R] {i j : ℤ} {u : AugmentedRegularSpace R X i} {v : AugmentedRegularSpace R Y j}
    (hu : u ∈ PX.augInvariantSubmodule R i) (hv : v ∈ PY.augInvariantSubmodule R j) :
    joinPath R i j u v ∈ (PX.join PY).augInvariantSubmodule R (i + j + 1) := by
  rw [PathComplex.mem_augInvariantSubmodule_iff]
  have huA := PX.augInvariantSubmodule_le_augAllowedSubmodule R i hu
  have hvA := PY.augInvariantSubmodule_le_augAllowedSubmodule R j hv
  refine ⟨joinPath_mem_augAllowedSubmodule huA hvA, ?_⟩
  rw [augBoundary_joinPath]
  have hbu := PX.augInvariantSubmodule_le_augAllowedSubmodule R (i - 1)
    (PX.augBoundary_mem_augInvariantSubmodule hu)
  have hbv := PY.augInvariantSubmodule_le_augAllowedSubmodule R (j - 1)
    (PY.augBoundary_mem_augInvariantSubmodule hv)
  refine Submodule.add_mem _ ?_ ?_
  · rw [augCast_mem_augAllowedSubmodule_iff]
    exact joinPath_mem_augAllowedSubmodule hbu hvA
  · rcases Int.units_eq_one_or (i + 1).negOnePow with hu1 | hu1
    · rw [hu1, one_smul, augCast_mem_augAllowedSubmodule_iff]
      exact joinPath_mem_augAllowedSubmodule huA hbv
    · rw [hu1, Units.neg_smul, one_smul]
      refine Submodule.neg_mem _ ?_
      rw [augCast_mem_augAllowedSubmodule_iff]
      exact joinPath_mem_augAllowedSubmodule huA hbv

/-- Linear equivalence reindexing `P.augInvariantSubmodule R i` along `h : i = j`. -/
noncomputable def PathComplex.augInvariantCast (P : PathComplex V) (R : Type*) [CommRing R]
    {i j : ℤ} (h : i = j) : P.augInvariantSubmodule R i ≃ₗ[R] P.augInvariantSubmodule R j where
  toFun v := ⟨augCast R V h v.val, (augCast_mem_augInvariantSubmodule_iff h).mpr v.property⟩
  invFun w :=
    ⟨augCast R V h.symm w.val, (augCast_mem_augInvariantSubmodule_iff h.symm).mpr w.property⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  left_inv v := Subtype.ext (by simp)
  right_inv w := Subtype.ext (by simp)

@[simp, grind =] theorem PathComplex.augInvariantCast_coe (P : PathComplex V) (R : Type*)
    [CommRing R] {i j : ℤ} (h : i = j) (v : P.augInvariantSubmodule R i) :
    (P.augInvariantCast R h v : AugmentedRegularSpace R V j) = augCast R V h v.val := by rfl

@[simp] theorem PathComplex.augInvariantCast_rfl (P : PathComplex V) (R : Type*) [CommRing R]
    (i : ℤ) : P.augInvariantCast R (rfl : i = i) = LinearEquiv.refl R _ := by
  ext v; simp

@[simp] theorem PathComplex.augInvariantCast_symm (P : PathComplex V) (R : Type*) [CommRing R]
    {i j : ℤ} (h : i = j) : (P.augInvariantCast R h).symm = P.augInvariantCast R h.symm := by
  subst h; simp

@[simp] theorem PathComplex.augInvariantCast_cast (P : PathComplex V) (R : Type*) [CommRing R]
    {i j k : ℤ} (h₁ : i = j) (h₂ : j = k) (v : P.augInvariantSubmodule R i) :
    P.augInvariantCast R h₂ (P.augInvariantCast R h₁ v) =
      P.augInvariantCast R (h₁.trans h₂) v := by
  subst h₁ h₂; simp

/-- Compatibility of `augInvariantBoundary` with degree reindexing `augInvariantCast`. -/
theorem PathComplex.augInvariantBoundary_augInvariantCast (P : PathComplex V) (R : Type*)
    [CommRing R] {i j : ℤ} (h : i = j) (v : P.augInvariantSubmodule R i) :
    P.augInvariantBoundary R j (P.augInvariantCast R h v) =
      P.augInvariantCast R (congrArg (· - 1) h) (P.augInvariantBoundary R i v) := by
  subst h; simp

/-- Bilinear join product restricted to augmented $\partial$-invariant chain submodules:
$\widetilde{\Omega}_i(P_X; R) \otimes_R \widetilde{\Omega}_j(P_Y; R) \to
\widetilde{\Omega}_{i+j+1}(P_X \ast P_Y; R)$. -/
noncomputable def augInvariantJoin (PX : PathComplex X) (PY : PathComplex Y) (R : Type*)
    [CommRing R] (i j : ℤ) :
    PX.augInvariantSubmodule R i →ₗ[R] PY.augInvariantSubmodule R j →ₗ[R]
      (PX.join PY).augInvariantSubmodule R (i + j + 1) where
  toFun u :=
    { toFun := fun v ↦
        ⟨joinPath R i j u.val v.val, joinPath_mem_augInvariantSubmodule u.property v.property⟩
      map_add' := fun v₁ v₂ ↦ Subtype.ext (map_add (joinPath R i j u.val) v₁.val v₂.val)
      map_smul' := fun r v ↦ Subtype.ext (map_smul (joinPath R i j u.val) r v.val) }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦
    Subtype.ext (LinearMap.congr_fun (map_add (joinPath R i j) u₁.val u₂.val) v.val)
  map_smul' r u := LinearMap.ext fun v ↦
    Subtype.ext (LinearMap.congr_fun (map_smul (joinPath R i j) r u.val) v.val)

@[simp, grind =] theorem augInvariantJoin_coe (PX : PathComplex X) (PY : PathComplex Y)
    (R : Type*) [CommRing R] {i j : ℤ} (u : PX.augInvariantSubmodule R i)
    (v : PY.augInvariantSubmodule R j) :
    (augInvariantJoin PX PY R i j u v : AugmentedRegularSpace R (X ⊕ Y) (i + j + 1)) =
      joinPath R i j u.val v.val := by rfl

/-- Graded Leibniz boundary rule on `augInvariantJoin` for all `i, j : ℤ`. -/
theorem augInvariantBoundary_augInvariantJoin (PX : PathComplex X) (PY : PathComplex Y)
    (R : Type*) [CommRing R] (i j : ℤ) (u : PX.augInvariantSubmodule R i)
    (v : PY.augInvariantSubmodule R j) :
    (PX.join PY).augInvariantBoundary R (i + j + 1) (augInvariantJoin PX PY R i j u v) =
      (PX.join PY).augInvariantCast R (by omega)
        (augInvariantJoin PX PY R (i - 1) j (PX.augInvariantBoundary R i u) v) +
      (i + 1).negOnePow • (PX.join PY).augInvariantCast R (by omega)
        (augInvariantJoin PX PY R i (j - 1) u (PY.augInvariantBoundary R j v)) := by
  apply Subtype.ext
  simp [augBoundary_joinPath]

/-- Linear equivalence reindexing `((P.augmentedChainComplex R).X i)` along `h : i = j`. -/
noncomputable def PathComplex.augChainCast (P : PathComplex V) (R : Type w) [CommRing R]
    {i j : ℤ} (h : i = j) :
    ((P.augmentedChainComplex R).X i) ≃ₗ[R] ((P.augmentedChainComplex R).X j) := by
  subst h; exact LinearEquiv.refl R _

@[simp] theorem PathComplex.augChainCast_rfl (P : PathComplex V) (R : Type w) [CommRing R]
    (i : ℤ) : P.augChainCast R (rfl : i = i) = LinearEquiv.refl R _ := by rfl

@[simp] theorem PathComplex.augChainCast_symm (P : PathComplex V) (R : Type w) [CommRing R]
    {i j : ℤ} (h : i = j) : (P.augChainCast R h).symm = P.augChainCast R h.symm := by
  subst h; rfl

theorem PathComplex.augChainCast_cast (P : PathComplex V) (R : Type w) [CommRing R]
    {i j k : ℤ} (h₁ : i = j) (h₂ : j = k) (v : (P.augmentedChainComplex R).X i) :
    P.augChainCast R h₂ (P.augChainCast R h₁ v) = P.augChainCast R (h₁.trans h₂) v := by
  subst h₁ h₂; rfl

/-- Compatibility of `augChainCast` with `augChainComplexXEquiv` and `augInvariantCast`. -/
theorem PathComplex.augChainComplexXEquiv_augChainCast (P : PathComplex V) (R : Type w)
    [CommRing R] {i j : ℤ} (h : i = j) (v : (P.augmentedChainComplex R).X i) :
    P.augChainComplexXEquiv R j (P.augChainCast R h v) =
      P.augInvariantCast R h (P.augChainComplexXEquiv R i v) := by
  subst h; simp [PathComplex.augChainCast_rfl, PathComplex.augInvariantCast_rfl]; rfl

/-- Compatibility of `augChainCast` with `augInvariantCast`. -/
theorem PathComplex.augChainCast_eq_augInvariantCast (P : PathComplex V) (R : Type w)
    [CommRing R] {i j : ℤ} (h : i = j) (v : P.augInvariantSubmodule R i) :
    P.augChainCast R h ((P.augChainComplexXEquiv R i).symm v) =
      (P.augChainComplexXEquiv R j).symm (P.augInvariantCast R h v) := by
  subst h; simp [PathComplex.augChainCast_rfl, PathComplex.augInvariantCast_rfl]; rfl

/-- `ℤ`-graded bilinear join product on augmented GLMY chain complexes. -/
noncomputable def augChainJoin (PX : PathComplex X) (PY : PathComplex Y) (R : Type w)
    [CommRing R] (i j : ℤ) :
    ((PX.augmentedChainComplex R).X i) →ₗ[R] ((PY.augmentedChainComplex R).X j) →ₗ[R]
      (((PX.join PY).augmentedChainComplex R).X (i + j + 1)) :=
  augInvariantJoin PX PY R i j

theorem augChainJoin_apply (PX : PathComplex X) (PY : PathComplex Y) (R : Type w)
    [CommRing R] (i j : ℤ) (u : PX.augInvariantSubmodule R i)
    (v : PY.augInvariantSubmodule R j) :
    augChainJoin PX PY R i j ((PX.augChainComplexXEquiv R i).symm u)
        ((PY.augChainComplexXEquiv R j).symm v) =
      ((PX.join PY).augChainComplexXEquiv R (i + j + 1)).symm
        (augInvariantJoin PX PY R i j u v) := by
  rfl

/-- Multiplicativity of the augmented standard real inner product under `augChainJoin`. -/
theorem augStdInnerStructure_augChainJoin_eq (PX : PathComplex X) (PY : PathComplex Y)
    (i j : ℤ) (u₁ v₁ : (PX.augmentedChainComplex ℝ).X i)
    (u₂ v₂ : (PY.augmentedChainComplex ℝ).X j) :
    ((PX.join PY).augStdInnerStructure (i + j + 1)).inner
        (augChainJoin PX PY ℝ i j u₁ u₂) (augChainJoin PX PY ℝ i j v₁ v₂) =
      (PX.augStdInnerStructure i).inner u₁ v₁ * (PY.augStdInnerStructure j).inner u₂ v₂ := by
  simp only [PathComplex.augStdInnerStructure_inner]
  exact augStdPairing_joinPath_eq ℝ i j _ _ _ _

/-- Orthogonality of `augChainJoin` summands of distinct bidegrees under
`augStdInnerStructure`. -/
theorem augStdInnerStructure_augChainJoin_of_ne (PX : PathComplex X) (PY : PathComplex Y)
    {i₁ j₁ i₂ j₂ : ℤ} (h : i₁ + j₁ + 1 = i₂ + j₂ + 1) (hi : i₁ ≠ i₂)
    (u₁ : (PX.augmentedChainComplex ℝ).X i₁) (u₂ : (PY.augmentedChainComplex ℝ).X j₁)
    (v₁ : (PX.augmentedChainComplex ℝ).X i₂) (v₂ : (PY.augmentedChainComplex ℝ).X j₂) :
    ((PX.join PY).augStdInnerStructure (i₂ + j₂ + 1)).inner
        ((PX.join PY).augChainCast ℝ h (augChainJoin PX PY ℝ i₁ j₁ u₁ u₂))
        (augChainJoin PX PY ℝ i₂ j₂ v₁ v₂) = 0 := by
  simp only [PathComplex.augStdInnerStructure_inner, PathComplex.augChainComplexXEquiv_augChainCast,
    PathComplex.augInvariantCast_coe]
  exact augStdPairing_joinPath_of_ne ℝ h hi _ _ _ _

end AllowedAndInvariantJoin

section ComponentExtraction
variable {X : Type u} {Y : Type v}

/-- Left augmented bidegree `(m : ℤ) - 1` for `m : Fin (r + 2)`. -/
@[expose] def joinBidegLeft (r : ℕ) (m : Fin (r + 2)) : ℤ := (m.val : ℤ) - 1

/-- Right augmented bidegree `(r : ℤ) - (m : ℤ)` for `m : Fin (r + 2)`. -/
@[expose] def joinBidegRight (r : ℕ) (m : Fin (r + 2)) : ℤ := (r : ℤ) - (m.val : ℤ)

theorem joinBidegLeft_def (r : ℕ) (m : Fin (r + 2)) : joinBidegLeft r m = (m.val : ℤ) - 1 := rfl

theorem joinBidegRight_def (r : ℕ) (m : Fin (r + 2)) :
    joinBidegRight r m = (r : ℤ) - (m.val : ℤ) := rfl

theorem joinBideg_add_eq (r : ℕ) (m : Fin (r + 2)) :
    joinBidegLeft r m + joinBidegRight r m + 1 = (r : ℤ) := by
  dsimp [joinBidegLeft, joinBidegRight]; omega

theorem neg_one_le_joinBidegLeft (r : ℕ) (m : Fin (r + 2)) : -1 ≤ joinBidegLeft r m := by
  dsimp [joinBidegLeft]; omega

theorem neg_one_le_joinBidegRight (r : ℕ) (m : Fin (r + 2)) : -1 ≤ joinBidegRight r m := by
  dsimp [joinBidegRight]; have := m.isLt; omega

theorem joinBidegLeft_injective (r : ℕ) : Function.Injective (joinBidegLeft r) := by
  intro a b hab; dsimp [joinBidegLeft] at hab; exact Fin.ext (by omega)

/-- Canonical injection of augmented path pairs `AugPath X i × AugPath Y j` into
`RegularPath (X ⊕ Y) r` whenever `-1 ≤ i`, `-1 ≤ j`, and `i + j + 1 = (r : ℤ)`. -/
def joinPathIndex {i j : ℤ} {r : ℕ} (hi : -1 ≤ i) (hj : -1 ≤ j) (h : i + j + 1 = (r : ℤ)) :
    AugPath X i × AugPath Y j → RegularPath (X ⊕ Y) r :=
  match i, j with
  | Int.negSucc 0, Int.negSucc 0 => fun _ ↦ False.elim (by omega)
  | Int.negSucc 0, Int.ofNat q => fun p ↦
    regPathCast (by simp [Int.negSucc_eq] at h; omega : q = r) (p.2.inr (X := X))
  | Int.ofNat p', Int.negSucc 0 => fun p ↦
    regPathCast (by simp [Int.negSucc_eq] at h; omega : p' = r) (p.1.inl (Y := Y))
  | Int.ofNat p', Int.ofNat q' => fun p ↦
    regPathCast (by simp [Int.ofNat_eq_natCast] at h; omega : p' + q' + 1 = r) (p.1.join p.2)
  | Int.negSucc (_ + 1), _ => fun _ ↦ False.elim (by omega)
  | _, Int.negSucc (_ + 1) => fun _ ↦ False.elim (by omega)

theorem joinPathIndex_injective {i j : ℤ} {r : ℕ} (hi : -1 ≤ i) (hj : -1 ≤ j)
    (h : i + j + 1 = (r : ℤ)) :
    Function.Injective (joinPathIndex (X := X) (Y := Y) hi hj h) := by
  cases i with
  | negSucc ki =>
    cases ki with
    | zero =>
      cases j with
      | negSucc kj => cases kj <;> exact False.elim (by omega)
      | ofNat q =>
        have hqr : q = r := by rw [Int.negSucc_eq, Int.ofNat_eq_natCast] at h; omega
        subst hqr
        intro a b hab
        have h2 := RegularPath.inr_injective (regPathCast_injective rfl hab)
        let a1 : AugPath X (-1) := a.1
        let b1 : AugPath X (-1) := b.1
        exact Prod.ext (Subsingleton.elim a1 b1) h2
    | succ _ => exact False.elim (by omega)
  | ofNat p' =>
    cases j with
    | negSucc kj =>
      cases kj with
      | zero =>
        have hpr : p' = r := by rw [Int.negSucc_eq, Int.ofNat_eq_natCast] at h; omega
        subst hpr
        intro a b hab
        have h1 := RegularPath.inl_injective (regPathCast_injective rfl hab)
        let a2 : AugPath Y (-1) := a.2
        let b2 : AugPath Y (-1) := b.2
        exact Prod.ext h1 (Subsingleton.elim a2 b2)
      | succ _ => exact False.elim (by omega)
    | ofNat q' =>
      have hpqr : p' + q' + 1 = r := by
        rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast] at h; omega
      subst hpqr
      intro a b hab
      have h12 := RegularPath.join_injective (regPathCast_injective rfl hab)
      exact Prod.ext (congrArg Prod.fst h12) (congrArg Prod.snd h12)

private theorem joinPathIndex_side {i j : ℤ} {r : ℕ} (hi : -1 ≤ i) (hj : -1 ≤ j)
    (h : i + j + 1 = (r : ℤ)) (ab : AugPath X i × AugPath Y j) :
    (∀ m : Fin (r + 1), (m : ℤ) ≤ i → ((joinPathIndex hi hj h ab).val m).isLeft) ∧
      (∀ m : Fin (r + 1), i < (m : ℤ) → ((joinPathIndex hi hj h ab).val m).isRight) := by
  cases i with
  | negSucc ki =>
    cases ki with
    | zero =>
      cases j with
      | negSucc kj => cases kj <;> exact False.elim (by omega)
      | ofNat q =>
        have hqr : q = r := by rw [Int.negSucc_eq, Int.ofNat_eq_natCast] at h; omega
        subst hqr
        let b' : RegularPath Y q := ab.2
        refine ⟨fun m hm ↦ absurd hm (by rw [Int.negSucc_eq]; omega), fun m _ ↦ ?_⟩
        change ((regPathCast rfl (b'.inr (X := X))).val m).isRight = true
        rw [regPathCast_rfl, RegularPath.inr_coe, ElementaryPath.inr_apply]; rfl
    | succ _ => exact False.elim (by omega)
  | ofNat p' =>
    cases j with
    | negSucc kj =>
      cases kj with
      | zero =>
        have hpr : p' = r := by rw [Int.negSucc_eq, Int.ofNat_eq_natCast] at h; omega
        subst hpr
        let a' : RegularPath X p' := ab.1
        refine ⟨fun m _ ↦ ?_, fun m hm ↦ ?_⟩
        · change ((regPathCast rfl (a'.inl (Y := Y))).val m).isLeft = true
          rw [regPathCast_rfl, RegularPath.inl_coe, ElementaryPath.inl_apply]; rfl
        · rw [Int.ofNat_eq_natCast] at hm; exfalso; have := m.isLt; omega
      | succ _ => exact False.elim (by omega)
    | ofNat q' =>
      have hpqr : p' + q' + 1 = r := by
        rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast] at h; omega
      subst hpqr
      let a' : RegularPath X p' := ab.1
      let b' : RegularPath Y q' := ab.2
      refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
      · rw [Int.ofNat_eq_natCast] at hm
        have hm' : (⟨m.val, by omega⟩ : Fin (p' + q' + 1 + 1)) =
            ⟨(⟨m.val, by omega⟩ : Fin (p' + 1)).val, by omega⟩ := rfl
        change ((regPathCast rfl (a'.join b')).val m).isLeft = true
        rw [regPathCast_rfl]; change ((a'.join b').val ⟨m.val, by omega⟩).isLeft = true
        rw [hm', RegularPath.join_coe, ElementaryPath.join_inl_part]; rfl
      · rw [Int.ofNat_eq_natCast] at hm
        have hm' : (⟨m.val, by omega⟩ : Fin (p' + q' + 1 + 1)) =
            ⟨p' + 1 + (⟨m.val - (p' + 1), by omega⟩ : Fin (q' + 1)).val, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        change ((regPathCast rfl (a'.join b')).val m).isRight = true
        rw [regPathCast_rfl]; change ((a'.join b').val ⟨m.val, by omega⟩).isRight = true
        rw [hm', RegularPath.join_coe, ElementaryPath.join_inr_part]; rfl

private theorem joinPathIndex_ne_of_ne {i₁ j₁ i₂ j₂ : ℤ} {r : ℕ}
    (hi₁ : -1 ≤ i₁) (hj₁ : -1 ≤ j₁) (h₁ : i₁ + j₁ + 1 = (r : ℤ))
    (hi₂ : -1 ≤ i₂) (hj₂ : -1 ≤ j₂) (h₂ : i₂ + j₂ + 1 = (r : ℤ))
    (hne : i₁ ≠ i₂) (a : AugPath X i₁ × AugPath Y j₁) (b : AugPath X i₂ × AugPath Y j₂) :
    joinPathIndex hi₁ hj₁ h₁ a ≠ joinPathIndex hi₂ hj₂ h₂ b := by
  intro heq
  have hs1 := joinPathIndex_side hi₁ hj₁ h₁ a
  have hs2 := joinPathIndex_side hi₂ hj₂ h₂ b
  rw [heq] at hs1
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · let m : Fin (r + 1) := ⟨(i₁ + 1).toNat, by omega⟩
    exact absurd (hs2.1 m (by simp only [m]; omega))
      (Sum.not_isLeft.mpr (hs1.2 m (by simp only [m]; omega)))
  · exact hne rfl
  · let m : Fin (r + 1) := ⟨(i₂ + 1).toNat, by omega⟩
    exact absurd (hs1.1 m (by simp only [m]; omega))
      (Sum.not_isLeft.mpr (hs2.2 m (by simp only [m]; omega)))

private theorem augCast_joinPath_augBasisElem {R : Type w} [CommRing R] {i j : ℤ} {r : ℕ}
    (hi : -1 ≤ i) (hj : -1 ≤ j) (h : i + j + 1 = (r : ℤ))
    (a : AugPath X i) (b : AugPath Y j) :
    augCast R (X ⊕ Y) h (joinPath R i j (augBasisElem R a) (augBasisElem R b)) =
      augOfRegular R (X ⊕ Y) r (regBasisElem R (joinPathIndex hi hj h (a, b))) := by
  cases i with
  | negSucc ki =>
    cases ki with
    | zero =>
      cases j with
      | negSucc kj => cases kj <;> exact False.elim (by omega)
      | ofNat q =>
        have hqr : q = r := by rw [Int.negSucc_eq, Int.ofNat_eq_natCast] at h; omega
        subst hqr
        let b' : RegularPath Y q := b
        change augCast R (X ⊕ Y) h
            (joinPath R (-1) (q : ℤ) (augBasisElem R a)
              (augBasisElem R (i := (q : ℤ)) b')) = _
        rw [joinPath_augBasisElem_negOne_ofNat]
        change augCast R (X ⊕ Y) h
            (augCast R (X ⊕ Y) _ (augOfRegular R (X ⊕ Y) q (regBasisElem R (b'.inr (X := X))))) =
          augOfRegular R (X ⊕ Y) q (regBasisElem R (regPathCast rfl (b'.inr (X := X))))
        rw [augCast_cast, augCast_rfl, LinearEquiv.refl_apply, regPathCast_rfl]
    | succ _ => exact False.elim (by omega)
  | ofNat p' =>
    cases j with
    | negSucc kj =>
      cases kj with
      | zero =>
        have hpr : p' = r := by rw [Int.negSucc_eq, Int.ofNat_eq_natCast] at h; omega
        subst hpr
        let a' : RegularPath X p' := a
        change augCast R (X ⊕ Y) h
            (joinPath R (p' : ℤ) (-1) (augBasisElem R (i := (p' : ℤ)) a')
              (augBasisElem R b)) = _
        rw [joinPath_augBasisElem_ofNat_negOne]
        change augCast R (X ⊕ Y) h
            (augCast R (X ⊕ Y) _ (augOfRegular R (X ⊕ Y) p' (regBasisElem R (a'.inl (Y := Y))))) =
          augOfRegular R (X ⊕ Y) p' (regBasisElem R (regPathCast rfl (a'.inl (Y := Y))))
        rw [augCast_cast, augCast_rfl, LinearEquiv.refl_apply, regPathCast_rfl]
      | succ _ => exact False.elim (by omega)
    | ofNat q' =>
      have hpqr : p' + q' + 1 = r := by
        rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast] at h; omega
      subst hpqr
      let a' : RegularPath X p' := a
      let b' : RegularPath Y q' := b
      change augCast R (X ⊕ Y) h
          (joinPath R (p' : ℤ) (q' : ℤ) (augBasisElem R (i := (p' : ℤ)) a')
            (augBasisElem R (i := (q' : ℤ)) b')) = _
      rw [joinPath_augBasisElem_ofNat_ofNat]
      change augCast R (X ⊕ Y) (rfl : ((p' + q' + 1 : ℕ) : ℤ) = ((p' + q' + 1 : ℕ) : ℤ))
          (augOfRegular R (X ⊕ Y) (p' + q' + 1) (regBasisElem R (a'.join b'))) =
        augOfRegular R (X ⊕ Y) (p' + q' + 1)
          (regBasisElem R (regPathCast rfl (a'.join b')))
      rw [augCast_rfl, LinearEquiv.refl_apply, regPathCast_rfl]

private theorem augCast_joinPath_augBasisElem_cast {R : Type w} [CommRing R] {r : ℕ}
    {m₀ : Fin (r + 2)} {i j : ℤ} (hi_eq : joinBidegLeft r m₀ = i)
    (hj_eq : joinBidegRight r m₀ = j) (hi : -1 ≤ i) (hj : -1 ≤ j) (h : i + j + 1 = (r : ℤ))
    (a : AugPath X i) (b : AugPath Y j) :
    augOfRegular R (X ⊕ Y) r (regBasisElem R (joinPathIndex hi hj h (a, b))) =
      augCast R (X ⊕ Y) (joinBideg_add_eq r m₀)
        (joinPath R (joinBidegLeft r m₀) (joinBidegRight r m₀)
          (augCast R X hi_eq.symm (augBasisElem R a))
          (augCast R Y hj_eq.symm (augBasisElem R b))) := by
  subst hi_eq hj_eq
  simpa using (augCast_joinPath_augBasisElem hi hj h a b).symm

/-- Extract the `(i, j)`-bidegree tensor component from a regular `r`-chain on `X ⊕ Y`. -/
noncomputable def joinAugEval (R : Type w) [CommRing R] {i j : ℤ} {r : ℕ}
    (hi : -1 ≤ i) (hj : -1 ≤ j) (h : i + j + 1 = (r : ℤ)) :
    RegularPathSpace R (X ⊕ Y) r →ₗ[R]
      AugmentedRegularSpace R X i ⊗[R] AugmentedRegularSpace R Y j :=
  (finsuppTensorFinsupp' R (AugPath X i) (AugPath Y j)).symm.toLinearMap.comp
    (Finsupp.lcomapDomain (M := R) (R := R)
      (joinPathIndex hi hj h) (joinPathIndex_injective hi hj h))

theorem joinAugEval_def (R : Type w) [CommRing R] {i j : ℤ} {r : ℕ}
    (hi : -1 ≤ i) (hj : -1 ≤ j) (h : i + j + 1 = (r : ℤ)) :
    joinAugEval (X := X) (Y := Y) R hi hj h =
      (finsuppTensorFinsupp' R (AugPath X i) (AugPath Y j)).symm.toLinearMap.comp
        (Finsupp.lcomapDomain (M := R) (R := R)
          (joinPathIndex hi hj h) (joinPathIndex_injective hi hj h)) := by
  rfl

private theorem lcomapDomain_regBasisElem_joinPathIndex (R : Type w) [CommRing R]
    {i j : ℤ} {r : ℕ} (hi : -1 ≤ i) (hj : -1 ≤ j) (h : i + j + 1 = (r : ℤ))
    (a : AugPath X i) (b : AugPath Y j) :
    Finsupp.lcomapDomain (M := R) (R := R) (joinPathIndex (X := X) (Y := Y) hi hj h)
        (joinPathIndex_injective hi hj h) (regBasisElem R (joinPathIndex hi hj h (a, b))) =
      Finsupp.single (a, b) (1 : R) := by
  ext p
  change regBasisElem R (joinPathIndex hi hj h (a, b)) (joinPathIndex hi hj h p) =
    Finsupp.single (a, b) (1 : R) p
  by_cases hp : (a, b) = p
  · subst hp; simp
  · have hne : joinPathIndex hi hj h (a, b) ≠ joinPathIndex hi hj h p :=
      fun heq ↦ hp (joinPathIndex_injective hi hj h heq)
    rw [regBasisElem_of_ne hne, Finsupp.single_eq_of_ne (Ne.symm hp)]

private theorem lcomapDomain_regBasisElem_of_ne (R : Type w) [CommRing R]
    {i j : ℤ} {r : ℕ} (hi : -1 ≤ i) (hj : -1 ≤ j) (h : i + j + 1 = (r : ℤ))
    {γ : RegularPath (X ⊕ Y) r} (hγ : ∀ p, joinPathIndex hi hj h p ≠ γ) :
    Finsupp.lcomapDomain (M := R) (R := R) (joinPathIndex (X := X) (Y := Y) hi hj h)
        (joinPathIndex_injective hi hj h) (regBasisElem R γ) = 0 := by
  ext p
  change regBasisElem R γ (joinPathIndex hi hj h p) = 0
  exact regBasisElem_of_ne (Ne.symm (hγ p))

private theorem joinAugEval_regBasisElem_joinPathIndex (R : Type w) [CommRing R]
    {i j : ℤ} {r : ℕ} (hi : -1 ≤ i) (hj : -1 ≤ j) (h : i + j + 1 = (r : ℤ))
    (a : AugPath X i) (b : AugPath Y j) :
    joinAugEval (X := X) (Y := Y) R hi hj h
        (regBasisElem R (joinPathIndex hi hj h (a, b))) =
      augBasisElem R a ⊗ₜ[R] augBasisElem R b := by
  rw [joinAugEval_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    lcomapDomain_regBasisElem_joinPathIndex]
  simpa [augBasisElem_def] using
    finsuppTensorFinsupp'_symm_single_eq_single_one_tmul R (AugPath X i) (AugPath Y j) (a, b) 1

/-- Extract the `(i, j)`-bidegree tensor component from an arbitrary degree-`k` augmented regular
chain on `X ⊕ Y` whenever `i + j + 1 = k`. -/
noncomputable def augJoinEval (R : Type w) [CommRing R] (i j : ℤ) {k : ℤ}
    (h : i + j + 1 = k) :
    AugmentedRegularSpace R (X ⊕ Y) k →ₗ[R]
      AugmentedRegularSpace R X i ⊗[R] AugmentedRegularSpace R Y j :=
  match k with
  | Int.negSucc 0 =>
    if hi : i = -1 then
      if hj : j = -1 then
        (FunLike.evalLinearMap R (AugmentedRegularSpace R (X ⊕ Y) (-1))
          (augEmpty (X ⊕ Y))).smulRight
          (augCast R X hi.symm (augEmptyElem R X) ⊗ₜ[R] augCast R Y hj.symm (augEmptyElem R Y))
      else 0
    else 0
  | Int.negSucc (_ + 1) => 0
  | Int.ofNat r =>
    if hi : -1 ≤ i then
      if hj : -1 ≤ j then
        (joinAugEval R hi hj h).comp (augOfRegular R (X ⊕ Y) r).symm.toLinearMap
      else 0
    else 0

@[simp] theorem augJoinEval_negOne (R : Type w) [CommRing R]
    (h : (-1 : ℤ) + (-1) + 1 = -1)
    (w : AugmentedRegularSpace R (X ⊕ Y) (-1)) :
    augJoinEval (X := X) (Y := Y) R (-1) (-1) h w =
      w (augEmpty (X ⊕ Y)) • (augEmptyElem R X ⊗ₜ[R] augEmptyElem R Y) := by
  change (if hi : (-1 : ℤ) = -1 then
    if hj : (-1 : ℤ) = -1 then
      (FunLike.evalLinearMap R (AugmentedRegularSpace R (X ⊕ Y) (-1))
        (augEmpty (X ⊕ Y))).smulRight
        (augCast R X hi.symm (augEmptyElem R X) ⊗ₜ[R] augCast R Y hj.symm (augEmptyElem R Y))
    else 0 else 0) w = _
  simp

@[simp] theorem augJoinEval_ofNat (R : Type w) [CommRing R] {i j : ℤ} {r : ℕ}
    (hi : -1 ≤ i) (hj : -1 ≤ j) (h : i + j + 1 = (r : ℤ))
    (w : RegularPathSpace R (X ⊕ Y) r) :
    augJoinEval (X := X) (Y := Y) R i j h (augOfRegular R (X ⊕ Y) r w) =
      joinAugEval R hi hj h w := by
  change (if hi' : -1 ≤ i then
    if hj' : -1 ≤ j then
      (joinAugEval R hi' hj' h).comp (augOfRegular R (X ⊕ Y) r).symm.toLinearMap
    else 0 else 0) (augOfRegular R (X ⊕ Y) r w) = _
  rw [dite_eq_left hi, dite_eq_left hj, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply]

/-- `augJoinEval` recovers the pure tensor `u ⊗ₜ v` from `joinPath R i j u v` when `-1 ≤ i` and
`-1 ≤ j`. -/
@[simp] theorem augJoinEval_joinPath_eq (R : Type w) [CommRing R] {i j : ℤ} {k : ℤ}
    (hi : -1 ≤ i) (hj : -1 ≤ j) (h : i + j + 1 = k)
    (u : AugmentedRegularSpace R X i) (v : AugmentedRegularSpace R Y j) :
    augJoinEval (X := X) (Y := Y) R i j h (augCast R (X ⊕ Y) h (joinPath R i j u v)) =
      u ⊗ₜ[R] v := by
  classical
  cases k with
  | negSucc n =>
    cases n with
    | zero =>
      have hi1 : i = -1 := by rw [Int.negSucc_eq] at h; omega
      have hj1 : j = -1 := by rw [Int.negSucc_eq] at h; omega
      subst hi1 hj1
      have hsub : h = (by decide : (-1 : ℤ) + (-1) + 1 = -1) := Subsingleton.elim _ _
      rw [hsub, augCast_rfl, LinearEquiv.refl_apply, joinPath_negOne_negOne, augJoinEval_negOne,
        smul_apply, augEmptyElem_apply, smul_eq_mul, mul_one, mul_smul,
        ← TensorProduct.tmul_smul (x := augEmptyElem R X), TensorProduct.smul_tmul']
      congr 1
      · ext a; rw [eq_augEmpty a, smul_apply, augEmptyElem_apply, smul_eq_mul, mul_one]
      · ext b; rw [eq_augEmpty b, smul_apply, augEmptyElem_apply, smul_eq_mul, mul_one]
    | succ _ => exact False.elim (by rw [Int.negSucc_eq] at h; omega)
  | ofNat r =>
    have hr : i + j + 1 = (r : ℤ) := by simpa [Int.ofNat_eq_natCast] using h
    have hcast : ∀ z : AugmentedRegularSpace R (X ⊕ Y) (i + j + 1),
        augJoinEval (X := X) (Y := Y) R i j h (augCast R (X ⊕ Y) h z) =
          augJoinEval (X := X) (Y := Y) R i j hr (augCast R (X ⊕ Y) hr z) := fun z ↦ by
      congr 2
    rw [hcast]
    clear h hcast
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add _ _ ha hb => simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, ha, hb]
    | single a c =>
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add _ _ ha hb => simp only [map_add, TensorProduct.tmul_add, ha, hb]
      | single b d =>
        have ha : Finsupp.single a c = c • augBasisElem R a := by simp [augBasisElem_def]
        have hb : Finsupp.single b d = d • augBasisElem R b := by simp [augBasisElem_def]
        rw [ha, hb]
        simp only [map_smul, LinearMap.smul_apply]
        rw [augCast_joinPath_augBasisElem hi hj hr a b, augJoinEval_ofNat R hi hj hr,
          joinAugEval_regBasisElem_joinPathIndex, smul_comm d c, ← TensorProduct.tmul_smul,
          TensorProduct.smul_tmul']

/-- `augJoinEval` annihilates `joinPath R i' j' u v` whenever `i ≠ i'`. -/
@[simp] theorem augJoinEval_joinPath_of_ne (R : Type w) [CommRing R] {i j i' j' k : ℤ}
    (h : i + j + 1 = k) (h' : i' + j' + 1 = k) (hne : i ≠ i')
    (u : AugmentedRegularSpace R X i') (v : AugmentedRegularSpace R Y j') :
    augJoinEval (X := X) (Y := Y) R i j h
        (augCast R (X ⊕ Y) h' (joinPath R i' j' u v)) = 0 := by
  classical
  by_cases hi : -1 ≤ i
  · by_cases hj : -1 ≤ j
    · by_cases hi' : -1 ≤ i'
      · by_cases hj' : -1 ≤ j'
        · cases k with
          | negSucc n =>
            cases n with
            | zero =>
              have : i = -1 := by rw [Int.negSucc_eq] at h; omega
              have : i' = -1 := by rw [Int.negSucc_eq] at h'; omega
              exact absurd (by omega) hne
            | succ _ => exact False.elim (by rw [Int.negSucc_eq] at h; omega)
          | ofNat r =>
            have hr : i + j + 1 = (r : ℤ) := by simpa [Int.ofNat_eq_natCast] using h
            have hr' : i' + j' + 1 = (r : ℤ) := by simpa [Int.ofNat_eq_natCast] using h'
            have hcast : ∀ z : AugmentedRegularSpace R (X ⊕ Y) (i' + j' + 1),
                augJoinEval (X := X) (Y := Y) R i j h (augCast R (X ⊕ Y) h' z) =
                  augJoinEval (X := X) (Y := Y) R i j hr (augCast R (X ⊕ Y) hr' z) :=
              fun z ↦ by congr 2
            rw [hcast]
            clear h h' hcast
            induction u using Finsupp.induction_linear with
            | zero => simp
            | add _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, add_zero]
            | single a c =>
              induction v using Finsupp.induction_linear with
              | zero => simp
              | add _ _ ha hb => simp only [map_add, ha, hb, add_zero]
              | single b d =>
                have ha : Finsupp.single a c = c • augBasisElem R a := by simp [augBasisElem_def]
                have hb : Finsupp.single b d = d • augBasisElem R b := by simp [augBasisElem_def]
                rw [ha, hb]
                simp only [map_smul, LinearMap.smul_apply]
                rw [augCast_joinPath_augBasisElem hi' hj' hr' a b, augJoinEval_ofNat R hi hj hr,
                  joinAugEval_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
                  lcomapDomain_regBasisElem_of_ne R hi hj hr
                    (fun p ↦ joinPathIndex_ne_of_ne hi hj hr hi' hj' hr' hne p (a, b)),
                  map_zero, smul_zero, smul_zero]
        · rw [joinPath_lt_negOne_right R (by omega), map_zero, map_zero]
      · rw [joinPath_lt_negOne_left R (by omega), map_zero, map_zero]
    · have : IsEmpty (AugPath Y j) := isEmpty_augPath_of_lt_negOne (by omega)
      have hsub : Subsingleton (AugmentedRegularSpace R Y j) :=
        ⟨fun y₁ y₂ ↦ Finsupp.ext fun b ↦ isEmptyElim b⟩
      have hv0 : ∀ y : AugmentedRegularSpace R X i ⊗[R] AugmentedRegularSpace R Y j, y = 0 :=
        fun y ↦ by induction y using TensorProduct.inductionOn with
          | tmul _ b => rw [Subsingleton.elim b 0, TensorProduct.tmul_zero]
          | add _ _ hx hy => rw [hx, hy, add_zero]
      exact hv0 _
  · have : IsEmpty (AugPath X i) := isEmpty_augPath_of_lt_negOne (by omega)
    have hsub : Subsingleton (AugmentedRegularSpace R X i) :=
      ⟨fun x₁ x₂ ↦ Finsupp.ext fun a ↦ isEmptyElim a⟩
    have hv0 : ∀ x : AugmentedRegularSpace R X i ⊗[R] AugmentedRegularSpace R Y j, x = 0 :=
      fun x ↦ by induction x using TensorProduct.inductionOn with
        | tmul a _ => rw [Subsingleton.elim a 0, TensorProduct.zero_tmul]
        | add _ _ hx hy => rw [hx, hy, add_zero]
    exact hv0 _

private theorem isJoinOf_exists_bideg_basis {PX : PathComplex X} {PY : PathComplex Y} {R : Type w}
    [CommRing R] {r : ℕ} {γ : RegularPath (X ⊕ Y) r} (hγ : γ ∈ (PX.join PY).allowed r) :
    ∃ (m₀ : Fin (r + 2)) (u : AugmentedRegularSpace R X (joinBidegLeft r m₀))
      (v : AugmentedRegularSpace R Y (joinBidegRight r m₀)),
      u ∈ PX.augAllowedSubmodule R (joinBidegLeft r m₀) ∧
      v ∈ PY.augAllowedSubmodule R (joinBidegRight r m₀) ∧
      augOfRegular R (X ⊕ Y) r (regBasisElem R γ) =
        augCast R (X ⊕ Y) (joinBideg_add_eq r m₀) (joinPath R _ _ u v) := by
  rw [PathComplex.mem_join_allowed_iff] at hγ
  rcases hγ with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨p, q, hpq, x, y, hx, hy, rfl⟩
  · refine ⟨Fin.last (r + 1),
      augCast R X (by simp [joinBidegLeft] : (r : ℤ) = joinBidegLeft r (Fin.last (r + 1)))
        (augBasisElem R (i := (r : ℤ)) x),
      augCast R Y (by simp [joinBidegRight] : (-1 : ℤ) = joinBidegRight r (Fin.last (r + 1)))
        (augEmptyElem R Y), ?_, ?_, ?_⟩
    · rw [augCast_mem_augAllowedSubmodule_iff, PathComplex.augAllowedSubmodule_ofNat,
        augBasisElem_ofNat]
      exact PX.regBasisElem_mem_allowedSubmodule hx
    · rw [augCast_mem_augAllowedSubmodule_iff, PathComplex.augAllowedSubmodule_negOne]
      exact Submodule.mem_top
    · rw [augEmptyElem_def, ← augCast_joinPath_augBasisElem_cast (R := R) (r := r)
        (m₀ := Fin.last (r + 1)) (i := (r : ℤ)) (j := -1)
        (by simp [joinBidegLeft]) (by simp [joinBidegRight]) (by omega) (by omega) (by omega)
        x (augEmpty Y)]
      congr 2
  · refine ⟨0,
      augCast R X (by simp [joinBidegLeft] : (-1 : ℤ) = joinBidegLeft r 0) (augEmptyElem R X),
      augCast R Y (by simp [joinBidegRight] : (r : ℤ) = joinBidegRight r 0)
        (augBasisElem R (i := (r : ℤ)) y), ?_, ?_, ?_⟩
    · rw [augCast_mem_augAllowedSubmodule_iff, PathComplex.augAllowedSubmodule_negOne]
      exact Submodule.mem_top
    · rw [augCast_mem_augAllowedSubmodule_iff, PathComplex.augAllowedSubmodule_ofNat,
        augBasisElem_ofNat]
      exact PY.regBasisElem_mem_allowedSubmodule hy
    · rw [augEmptyElem_def, ← augCast_joinPath_augBasisElem_cast (R := R) (r := r)
        (m₀ := 0) (i := -1) (j := (r : ℤ))
        (by simp [joinBidegLeft]) (by simp [joinBidegRight]) (by omega) (by omega) (by omega)
        (augEmpty X) y]
      congr 2
  · let m₀ : Fin (r + 2) := ⟨p + 1, by omega⟩
    refine ⟨m₀,
      augCast R X (by simp [m₀, joinBidegLeft] : (p : ℤ) = joinBidegLeft r m₀)
        (augBasisElem R (i := (p : ℤ)) x),
      augCast R Y (by simp [m₀, joinBidegRight]; omega : (q : ℤ) = joinBidegRight r m₀)
        (augBasisElem R (i := (q : ℤ)) y), ?_, ?_, ?_⟩
    · rw [augCast_mem_augAllowedSubmodule_iff, PathComplex.augAllowedSubmodule_ofNat,
        augBasisElem_ofNat]
      exact PX.regBasisElem_mem_allowedSubmodule hx
    · rw [augCast_mem_augAllowedSubmodule_iff, PathComplex.augAllowedSubmodule_ofNat,
        augBasisElem_ofNat]
      exact PY.regBasisElem_mem_allowedSubmodule hy
    · rw [← augCast_joinPath_augBasisElem_cast (R := R) (r := r)
        (m₀ := m₀) (i := (p : ℤ)) (j := (q : ℤ))
        (by simp [m₀, joinBidegLeft]) (by simp [m₀, joinBidegRight]; omega)
        (by omega) (by omega) (by omega) x y]
      congr 2

/-- Every allowed `r`-chain `w` in `PX.join PY` decomposes as the sum of its bidegree components
`(m - 1, r - m)` over `m : Fin (r + 2)`. -/
theorem sum_tensorLift_joinPath_augJoinEval_eq (PX : PathComplex X) (PY : PathComplex Y)
    (R : Type w) [CommRing R] (r : ℕ) {w : RegularPathSpace R (X ⊕ Y) r}
    (hw : w ∈ (PX.join PY).allowedSubmodule R r) :
    (∑ m : Fin (r + 2), augCast R (X ⊕ Y) (joinBideg_add_eq r m)
      (TensorProduct.lift (joinPath R (joinBidegLeft r m) (joinBidegRight r m))
        (augJoinEval R (joinBidegLeft r m) (joinBidegRight r m) (joinBideg_add_eq r m)
          (augOfRegular R (X ⊕ Y) r w)))) =
      augOfRegular R (X ⊕ Y) r w := by
  rw [PathComplex.allowedSubmodule_eq_span] at hw
  refine Submodule.span_induction (p := fun w _ ↦
      (∑ m : Fin (r + 2), augCast R (X ⊕ Y) (joinBideg_add_eq r m)
        (TensorProduct.lift (joinPath R (joinBidegLeft r m) (joinBidegRight r m))
          (augJoinEval R (joinBidegLeft r m) (joinBidegRight r m) (joinBideg_add_eq r m)
            (augOfRegular R (X ⊕ Y) r w)))) =
        augOfRegular R (X ⊕ Y) r w)
    ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by simp only [map_add, Finset.sum_add_distrib, ha, hb])
    (fun c _ _ ha ↦ by simp only [map_smul]; rw [← Finset.smul_sum, ha]) hw
  rintro _ ⟨γ, hγ, rfl⟩
  obtain ⟨m₀, u, v, _, _, hreg⟩ := isJoinOf_exists_bideg_basis (R := R) hγ
  rw [hreg, Finset.sum_eq_single m₀]
  · rw [augJoinEval_joinPath_eq R (neg_one_le_joinBidegLeft r m₀)
      (neg_one_le_joinBidegRight r m₀), TensorProduct.lift.tmul]
  · intro m _ hm
    rw [augJoinEval_joinPath_of_ne R (joinBideg_add_eq r m) (joinBideg_add_eq r m₀)
      (fun heq ↦ hm (joinBidegLeft_injective r heq)), map_zero, map_zero]
  · intro hm₀; exact absurd (Finset.mem_univ m₀) hm₀

/-- Bidegree component `augJoinEval` of an allowed `r`-chain in `PX.join PY` lies in the
image of `PX.augAllowedSubmodule ⊗ PY.augAllowedSubmodule` whenever `i + j + 1 = (r : ℤ)`. -/
theorem augJoinEval_mem_range_allowedSubmodule_gen (PX : PathComplex X) (PY : PathComplex Y)
    (R : Type w) [CommRing R] {i j : ℤ} {r : ℕ} (h : i + j + 1 = (r : ℤ))
    {w : RegularPathSpace R (X ⊕ Y) r} (hw : w ∈ (PX.join PY).allowedSubmodule R r) :
    augJoinEval R i j h (augOfRegular R (X ⊕ Y) r w) ∈
      LinearMap.range (TensorProduct.map
        (PX.augAllowedSubmodule R i).subtype (PY.augAllowedSubmodule R j).subtype) := by
  rw [PathComplex.allowedSubmodule_eq_span] at hw
  refine Submodule.span_induction (p := fun w _ ↦
      augJoinEval R i j h (augOfRegular R (X ⊕ Y) r w) ∈
        LinearMap.range (TensorProduct.map
          (PX.augAllowedSubmodule R i).subtype (PY.augAllowedSubmodule R j).subtype))
    ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by simp only [map_add]; exact Submodule.add_mem _ ha hb)
    (fun c _ _ ha ↦ by simp only [map_smul]; exact Submodule.smul_mem _ _ ha) hw
  rintro _ ⟨γ, hγ, rfl⟩
  obtain ⟨m₀, u, v, hu, hv, hreg⟩ := isJoinOf_exists_bideg_basis (R := R) hγ
  rw [hreg]
  by_cases hi : i = joinBidegLeft r m₀
  · have hj : j = joinBidegRight r m₀ := by
      have := joinBideg_add_eq r m₀; omega
    subst hi hj
    rw [augJoinEval_joinPath_eq R (neg_one_le_joinBidegLeft r m₀)
      (neg_one_le_joinBidegRight r m₀)]
    exact ⟨⟨u, hu⟩ ⊗ₜ[R] ⟨v, hv⟩, rfl⟩
  · rw [augJoinEval_joinPath_of_ne R h (joinBideg_add_eq r m₀) hi]
    exact Submodule.zero_mem _

/-- Each bidegree component `augJoinEval` of an allowed `r`-chain in `PX.join PY` lies in the
image of `PX.augAllowedSubmodule ⊗ PY.augAllowedSubmodule`. -/
theorem augJoinEval_mem_range_allowedSubmodule (PX : PathComplex X) (PY : PathComplex Y)
    (R : Type w) [CommRing R] (r : ℕ) (m : Fin (r + 2)) {w : RegularPathSpace R (X ⊕ Y) r}
    (hw : w ∈ (PX.join PY).allowedSubmodule R r) :
    augJoinEval R (joinBidegLeft r m) (joinBidegRight r m) (joinBideg_add_eq r m)
        (augOfRegular R (X ⊕ Y) r w) ∈
      LinearMap.range (TensorProduct.map
        (PX.augAllowedSubmodule R (joinBidegLeft r m)).subtype
        (PY.augAllowedSubmodule R (joinBidegRight r m)).subtype) :=
  augJoinEval_mem_range_allowedSubmodule_gen PX PY R (joinBideg_add_eq r m) hw

end ComponentExtraction
end PathHomology
