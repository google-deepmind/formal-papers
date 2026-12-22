module

public import PaperLib.Combinatorics.Digraph.PathHomology
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Map
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Augmented GLMY Path Complexes and Joins of Digraphs and Path Complexes

This module develops the augmented GLMY path complex $\widetilde{\Omega}_\bullet(P; R)$, reduced
path homology $\widetilde{H}_p(P; R)$, and joins of digraphs and path complexes under standard Lean
axioms:

1. **Augmented regular path spaces and boundary (`PathHomology.AugmentedRegularSpace`)**:
   `AugPath` extending regular `p`-paths (`p ≥ 0`) by the empty path in degree `-1` and empty
   index type in degrees `≤ -2`, augmentation map `augmentation`, degree-indexed boundary
   `augBoundary` satisfying $\partial^2 = 0$, and standard pairing `augStdPairing`.
2. **Augmented chain complex and reduced path homology**: `PathComplex.augAllowedSubmodule`,
   `PathComplex.augInvariantSubmodule`, `PathComplex.augmentedChainComplex`,
   `PathComplex.reducedPathHomology`, vanishing in degree `-1`
   (`PathComplex.subsingleton_reducedPathHomology_negOne`), isomorphism with unreduced
   homology in positive degrees (`PathComplex.reducedPathHomologySuccEquiv`), degree-`0` rank
   relation, and reduced Euler characteristic
   `PathComplex.reducedEulerChar_eq_eulerChar_sub_one`.
3. **Digraph and path-complex joins**: `Digraph.join`, `Digraph.IsLoopless.join`,
   `Digraph.Iso.join`, `RegularPath.join`, `PathComplex.join`, and compatibility
   `Digraph.pathComplex_join`.

## Literature references

- A. Grigor'yan, Y. Lin, Y. Muranov, S.-T. Yau, *Homotopy theory for digraphs*, Pure Appl. Math.
  Q. 10 (2014), no. 4, 619–674.
- A. Grigor'yan, Y. Muranov, S.-T. Yau, *Homologies of digraphs and Künneth formulas*, Comm. Anal.
  Geom. 25 (2017), 969–1018.
- A. Grigor'yan, Y. Lin, Y. Muranov, S.-T. Yau, *Path complexes and their homologies*, J. Math.
  Sci. 248 (2020), no. 5, 564–599.

## Main declarations

- `PathHomology.AugPath`, `PathHomology.AugmentedRegularSpace`, `PathHomology.augBoundary`,
  `PathHomology.augStdPairing`, `PathHomology.augStdRegInnerCore`
- `PathHomology.PathComplex.augmentedChainComplex`, `PathHomology.PathComplex.reducedPathHomology`,
  `PathHomology.PathComplex.reducedEulerChar`,
  `PathHomology.PathComplex.reducedEulerChar_eq_eulerChar_sub_one`
- `Digraph.join`, `Digraph.IsLoopless.join`, `PathHomology.PathComplex.join`,
  `Digraph.pathComplex_join`

## References

* Alexander Grigor'yan, Yong Lin, Shing-Tung Yau, *Torsion of digraphs and path complexes*,
  arXiv:2012.07302 (2020) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory

universe u v w

namespace PathHomology

section AugmentedSpaces
variable {R : Type u} {V : Type v}

/-- `ℤ`-graded index type for augmented regular paths on `V`: `RegularPath V p` in degree
`p ≥ 0`, a singleton empty path `PUnit` in degree `-1`, and `PEmpty` in degrees `≤ -2`. -/
@[expose] def AugPath (V : Type v) : ℤ → Type v
  | Int.ofNat p => RegularPath V p
  | Int.negSucc 0 => PUnit.{v + 1}
  | Int.negSucc (_ + 1) => PEmpty.{v + 1}

/-- The augmented regular `R`-module $\widetilde{\mathcal{R}}_i(V; R)$ in degree `i : ℤ`. -/
abbrev AugmentedRegularSpace (R : Type*) [Zero R] (V : Type v) (i : ℤ) : Type _ :=
  AugPath V i →₀ R

/-- The canonical empty path $e$ of length `-1`. -/
@[expose] def augEmpty (V : Type v) : AugPath V (-1) := PUnit.unit

theorem eq_augEmpty (x : AugPath V (-1)) : x = augEmpty V := rfl

instance instSubsingletonAugPathNegOne : Subsingleton (AugPath V (-1)) :=
  ⟨fun x y ↦ (eq_augEmpty x).trans (eq_augEmpty y).symm⟩

instance instFiniteAugPath [Finite V] (i : ℤ) : Finite (AugPath V i) := by
  cases i with
  | ofNat p => exact Subtype.finite
  | negSucc k =>
    cases k with
    | zero => exact inferInstanceAs (Finite PUnit.{v + 1})
    | succ _ => exact inferInstanceAs (Finite PEmpty.{v + 1})

theorem isEmpty_augPath_of_lt_negOne {i : ℤ} (hi : i < -1) : IsEmpty (AugPath V i) := by
  cases i with
  | ofNat _ => rw [Int.ofNat_eq_natCast] at hi; exact absurd hi (by omega)
  | negSucc k =>
    cases k with
    | zero => exact absurd hi (by decide)
    | succ _ => exact inferInstanceAs (IsEmpty PEmpty.{v + 1})

/-- Basis element $e_\gamma \in \widetilde{\mathcal{R}}_i(V; R)$ associated with `γ : AugPath V i`.
-/
@[expose] noncomputable def augBasisElem (R : Type*) [Semiring R] {V : Type v} {i : ℤ}
    (γ : AugPath V i) : AugmentedRegularSpace R V i :=
  Finsupp.single γ 1

theorem augBasisElem_def (R : Type*) [Semiring R] {V : Type v} {i : ℤ} (γ : AugPath V i) :
    augBasisElem R γ = Finsupp.single γ 1 := rfl

@[simp] theorem augBasisElem_self [Semiring R] {i : ℤ} (γ : AugPath V i) :
    augBasisElem R γ γ = 1 := Finsupp.single_eq_same

theorem augBasisElem_of_ne [Semiring R] {i : ℤ} {γ δ : AugPath V i} (h : γ ≠ δ) :
    augBasisElem R γ δ = 0 := Finsupp.single_eq_of_ne h.symm

@[simp] theorem augBasisElem_ofNat [Semiring R] {p : ℕ} (γ : RegularPath V p) :
    augBasisElem R (i := (p : ℤ)) γ = regBasisElem R γ :=
  (regBasisElem_def R γ).symm

/-- Empty-path generator $e \in \widetilde{\mathcal{R}}_{-1}(V; R)$. -/
@[expose] noncomputable def augEmptyElem (R : Type*) [Semiring R] (V : Type v) :
    AugmentedRegularSpace R V (-1) :=
  augBasisElem R (augEmpty V)

theorem augEmptyElem_def (R : Type*) [Semiring R] (V : Type v) :
    augEmptyElem R V = augBasisElem R (augEmpty V) := rfl

@[simp] theorem augEmptyElem_apply [Semiring R] {V : Type v} :
    augEmptyElem R V (augEmpty V) = 1 :=
  augBasisElem_self (augEmpty V)

/-- Transport `AugPath V i` along `h : i = j`. -/
@[expose] def AugPath.cast {V : Type v} {i j : ℤ} (h : i = j) (γ : AugPath V i) : AugPath V j :=
  h ▸ γ

@[simp] theorem AugPath.cast_rfl {V : Type v} {i : ℤ} (γ : AugPath V i) :
    γ.cast rfl = γ := rfl

@[simp] theorem AugPath.cast_cast {V : Type v} {i j k : ℤ} (h₁ : i = j) (h₂ : j = k)
    (γ : AugPath V i) : (γ.cast h₁).cast h₂ = γ.cast (h₁.trans h₂) := by subst h₁ h₂; rfl

theorem AugPath.cast_injective {V : Type v} {i j : ℤ} (h : i = j) :
    Function.Injective (AugPath.cast (V := V) h) := by
  subst h; exact fun _ _ heq ↦ heq

/-- Linear equivalence reindexing `AugmentedRegularSpace R V i` along `h : i = j`. -/
@[expose] noncomputable def augCast (R : Type*) [CommRing R] (V : Type v) {i j : ℤ} (h : i = j) :
    AugmentedRegularSpace R V i ≃ₗ[R] AugmentedRegularSpace R V j :=
  by subst h; exact LinearEquiv.refl R _

@[simp] theorem augCast_rfl (R : Type*) [CommRing R] (V : Type v) (i : ℤ) :
    augCast R V (rfl : i = i) = LinearEquiv.refl R (AugmentedRegularSpace R V i) := rfl

@[simp] theorem augCast_symm (R : Type*) [CommRing R] (V : Type v) {i j : ℤ} (h : i = j) :
    (augCast R V h).symm = augCast R V h.symm := by subst h; rfl

@[simp] theorem augCast_cast (R : Type*) [CommRing R] (V : Type v) {i j k : ℤ}
    (h₁ : i = j) (h₂ : j = k) (v : AugmentedRegularSpace R V i) :
    augCast R V h₂ (augCast R V h₁ v) = augCast R V (h₁.trans h₂) v := by subst h₁ h₂; rfl

@[simp] theorem augCast_augBasisElem (R : Type*) [CommRing R] {V : Type v} {i j : ℤ} (h : i = j)
    (γ : AugPath V i) :
    augCast R V h (augBasisElem R γ) = augBasisElem R (γ.cast h) := by subst h; rfl

@[simp] theorem augCast_apply (R : Type*) [CommRing R] {V : Type v} {i j : ℤ} (h : i = j)
    (v : AugmentedRegularSpace R V i) (γ : AugPath V j) :
    augCast R V h v γ = v (γ.cast h.symm) := by subst h; rfl

/-- Augmentation map $\varepsilon : \mathcal{R}_0(V; R) \to \widetilde{\mathcal{R}}_{-1}(V; R)$
sending every vertex basis element $e_v$ to the empty path $e$. -/
noncomputable def augmentation (R : Type*) [CommRing R] (V : Type v) :
    RegularPathSpace R V 0 →ₗ[R] AugmentedRegularSpace R V (-1) :=
  Finsupp.lmapDomain R R fun _ ↦ augEmpty V

theorem augmentation_def (R : Type*) [CommRing R] (V : Type v) :
    augmentation R V = Finsupp.lmapDomain R R fun _ ↦ augEmpty V := by rfl

@[simp, grind =] theorem augmentation_regBasisElem (R : Type*) [CommRing R] {V : Type v}
    (γ : RegularPath V 0) :
    augmentation R V (regBasisElem R γ) = augEmptyElem R V := by
  rw [augmentation_def, regBasisElem_def, augEmptyElem_def, augBasisElem_def]
  exact Finsupp.mapDomain_single

theorem augmentation_surjective (R : Type*) [CommRing R] {V : Type v} [Nonempty V] :
    Function.Surjective (augmentation R V) := by
  intro w; obtain ⟨v⟩ := ‹Nonempty V›
  refine ⟨w (augEmpty V) • regBasisElem R (RegularPath.singleton v), ?_⟩
  rw [map_smul, augmentation_regBasisElem]
  ext x; rw [eq_augEmpty x, smul_apply, augEmptyElem_apply, smul_eq_mul, mul_one]

/-- Augmentation kills the degree-`0` regular boundary ($\varepsilon \circ \partial_0 = 0$). -/
@[simp] theorem augmentation_comp_regularBoundary_zero (R : Type*) [CommRing R] (V : Type v) :
    (augmentation R V).comp (regularBoundary R V 0) = 0 := by
  refine Finsupp.lhom_ext' fun γ ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
  rw [← regBasisElem_def, regularBoundary_regBasisElem_zero, map_sub,
    augmentation_regBasisElem, augmentation_regBasisElem, sub_self]

@[simp] theorem augmentation_regularBoundary_zero [CommRing R] (v : RegularPathSpace R V 1) :
    augmentation R V (regularBoundary R V 0 v) = 0 :=
  LinearMap.congr_fun (augmentation_comp_regularBoundary_zero R V) v

/-- Degree-indexed augmented regular boundary operator
$\partial_i : \widetilde{\mathcal{R}}_i(V; R) \to \widetilde{\mathcal{R}}_{i-1}(V; R)$. -/
@[expose] noncomputable def augBoundary (R : Type u) [CommRing R] (V : Type v) :
    (i : ℤ) → AugmentedRegularSpace R V i →ₗ[R] AugmentedRegularSpace R V (i - 1)
  | Int.ofNat 0 => augmentation R V
  | Int.ofNat (p + 1) =>
    (augCast R V (by simp [Int.ofNat_eq_natCast] :
      Int.ofNat p = Int.ofNat (p + 1) - 1)).toLinearMap.comp (regularBoundary R V p)
  | Int.negSucc _ => 0

@[simp] theorem augBoundary_zero_apply [CommRing R] (v : RegularPathSpace R V 0) :
    augBoundary R V 0 v = augmentation R V v := rfl

@[simp] theorem augBoundary_succ_apply [CommRing R] (p : ℕ) (v : RegularPathSpace R V (p + 1)) :
    augBoundary R V ((p : ℤ) + 1) v =
      augCast R V (by simp [Int.ofNat_eq_natCast] : Int.ofNat p = ((p : ℤ) + 1) - 1)
        (regularBoundary R V p v) := rfl

@[simp] theorem augBoundary_negSucc [CommRing R] (k : ℕ) :
    augBoundary R V (Int.negSucc k) = 0 := rfl

/-- The augmented regular boundary satisfies $\partial_{i-1} \circ \partial_i = 0$ in all
degrees `i : ℤ`. -/
@[simp] theorem augBoundary_augBoundary [CommRing R] (i : ℤ) (v : AugmentedRegularSpace R V i) :
    augBoundary R V (i - 1) (augBoundary R V i v) = 0 := by
  cases i with
  | negSucc _ => simp
  | ofNat p =>
    cases p with
    | zero => rfl
    | succ m =>
      have hc : ∀ (j : ℤ) (hj : Int.ofNat m = j) (w : RegularPathSpace R V m),
          augBoundary R V j (augCast R V hj (w : AugmentedRegularSpace R V (Int.ofNat m))) =
            augCast R V (congrArg (· - 1) hj)
              (augBoundary R V (Int.ofNat m) (w : AugmentedRegularSpace R V (Int.ofNat m))) := by
        rintro _ rfl w; rfl
      let v' : RegularPathSpace R V (m + 1) := v
      change augBoundary R V ((m : ℤ) + 1 - 1) (augBoundary R V ((m : ℤ) + 1) v') = 0
      rw [augBoundary_succ_apply, hc]
      cases m with
      | zero =>
        change augCast R V _ (augBoundary R V 0 (regularBoundary R V 0 v')) = 0
        rw [augBoundary_zero_apply, augmentation_regularBoundary_zero, map_zero]
      | succ k =>
        change augCast R V _ (augBoundary R V ((k : ℤ) + 1) (regularBoundary R V (k + 1) v')) = 0
        rw [augBoundary_succ_apply]
        have hz : (regularBoundary R V k (regularBoundary R V (k + 1) v') :
            AugmentedRegularSpace R V (Int.ofNat k)) =
            (0 : AugmentedRegularSpace R V (Int.ofNat k)) :=
          regularBoundary_regularBoundary (R := R) (p := k) v'
        rw [hz, map_zero, map_zero]

/-- Bilinear standard inner pairing on $\widetilde{\mathcal{R}}_i(V; R)$ over any commutative ring
`R`, defined by $\langle u, v \rangle = \sum_{\gamma} u(\gamma) v(\gamma)$. -/
noncomputable def augStdPairing (R : Type u) [CommRing R] (V : Type v) (i : ℤ) :
    AugmentedRegularSpace R V i →ₗ[R] AugmentedRegularSpace R V i →ₗ[R] R where
  toFun u :=
    { toFun := fun v ↦ u.sum fun γ c ↦ c * v γ
      map_add' := fun v₁ v₂ ↦ by simp_rw [add_apply, mul_add]; exact Finsupp.sum_add
      map_smul' := fun r v ↦ by
        simp only [smul_apply, smul_eq_mul, RingHom.id_apply, Finsupp.sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun γ _ ↦ by ring }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ by
    change (u₁ + u₂).sum (fun γ c ↦ c * v γ) =
      u₁.sum (fun γ c ↦ c * v γ) + u₂.sum (fun γ c ↦ c * v γ)
    exact Finsupp.sum_add_index' (fun _ ↦ zero_mul (v _)) (fun _ c₁ c₂ ↦ add_mul c₁ c₂ (v _))
  map_smul' r u := LinearMap.ext fun v ↦ by
    change (r • u).sum (fun γ c ↦ c * v γ) = r * u.sum (fun γ c ↦ c * v γ)
    rw [Finsupp.sum_smul_index' (fun _ ↦ zero_mul (v _)), Finsupp.mul_sum]
    exact Finsupp.sum_congr fun _ _ ↦ by rw [smul_eq_mul, mul_assoc]

theorem augStdPairing_apply [CommRing R] {i : ℤ} (u v : AugmentedRegularSpace R V i) :
    augStdPairing R V i u v = u.sum fun γ c ↦ c * v γ := by rfl

@[simp] theorem augStdPairing_augBasisElem_self [CommRing R] {i : ℤ} (γ : AugPath V i) :
    augStdPairing R V i (augBasisElem R γ) (augBasisElem R γ) = 1 := by
  rw [augStdPairing_apply, augBasisElem_def, Finsupp.sum_single_index (zero_mul _), one_mul,
    Finsupp.single_eq_same]

@[simp] theorem augStdPairing_augBasisElem_of_ne [CommRing R] {i : ℤ} {γ δ : AugPath V i}
    (h : γ ≠ δ) :
    augStdPairing R V i (augBasisElem R γ) (augBasisElem R δ) = 0 := by
  rw [augStdPairing_apply, augBasisElem_def, Finsupp.sum_single_index (zero_mul _), one_mul,
    augBasisElem_of_ne h.symm]

@[simp] theorem augStdPairing_augCast [CommRing R] {i j : ℤ} (h : i = j)
    (u v : AugmentedRegularSpace R V i) :
    augStdPairing R V j (augCast R V h u) (augCast R V h v) = augStdPairing R V i u v := by
  subst h; rfl

theorem augStdPairing_comm [CommRing R] {i : ℤ} (u v : AugmentedRegularSpace R V i) :
    augStdPairing R V i u v = augStdPairing R V i v u := by
  classical
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u₁ u₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | single γ c =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v₁ v₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | single δ d =>
      rw [augStdPairing_apply, augStdPairing_apply, Finsupp.sum_single_index (zero_mul _),
        Finsupp.sum_single_index (zero_mul _)]
      by_cases h : γ = δ <;> simp [h, mul_comm]

/-- Standard real inner product core on $\widetilde{\mathcal{R}}_i(V; \mathbb{R})$. -/
@[instance_reducible] noncomputable def augStdRegInnerCore (V : Type v) (i : ℤ) :
    InnerProductSpace.Core ℝ (AugmentedRegularSpace ℝ V i) where
  inner u v := augStdPairing ℝ V i u v
  conj_inner_symm u v := by
    change augStdPairing ℝ V i v u = augStdPairing ℝ V i u v; exact augStdPairing_comm v u
  re_inner_nonneg u := by
    change 0 ≤ augStdPairing ℝ V i u u
    rw [augStdPairing_apply]
    exact Finset.sum_nonneg fun γ _ ↦ mul_self_nonneg (u γ)
  add_left u₁ u₂ v := LinearMap.congr_fun (map_add (augStdPairing ℝ V i) u₁ u₂) v
  smul_left u v r := by
    change augStdPairing ℝ V i (r • u) v = r * augStdPairing ℝ V i u v
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  definite u hu := by
    change augStdPairing ℝ V i u u = 0 at hu
    rw [augStdPairing_apply] at hu
    change (∑ δ ∈ u.support, u δ * u δ) = 0 at hu
    ext γ; simp only [FunLike.coe_zero, Pi.zero_apply]; by_contra hne
    have hle : u γ * u γ ≤ ∑ δ ∈ u.support, u δ * u δ :=
      Finset.single_le_sum (fun δ _ ↦ mul_self_nonneg (u δ)) (Finsupp.mem_support_iff.mpr hne)
    linarith [mul_self_pos.mpr hne]

@[simp] theorem augStdRegInnerCore_inner (V : Type v) (i : ℤ)
    (u v : AugmentedRegularSpace ℝ V i) :
    (augStdRegInnerCore V i).inner u v = augStdPairing ℝ V i u v := by rfl

end AugmentedSpaces

namespace PathComplex
section AugmentedComplex
variable {R : Type u} {V : Type v}

/-- Augmented allowed submodule $\widetilde{\mathcal{A}}_i(P; R) \subseteq
\widetilde{\mathcal{R}}_i(V; R)$: `P.allowedSubmodule R p` in degree `p ≥ 0`, `⊤` in degree `-1`,
and `⊥` in degrees `≤ -2`. -/
@[expose] noncomputable def augAllowedSubmodule (P : PathComplex V) (R : Type*) [CommRing R] :
    (i : ℤ) → Submodule R (AugmentedRegularSpace R V i)
  | Int.ofNat p => P.allowedSubmodule R p
  | Int.negSucc 0 => ⊤
  | Int.negSucc (_ + 1) => ⊥

@[simp] theorem augAllowedSubmodule_ofNat (P : PathComplex V) (R : Type*) [CommRing R] (p : ℕ) :
    P.augAllowedSubmodule R (p : ℤ) = P.allowedSubmodule R p := rfl

@[simp] theorem augAllowedSubmodule_negOne (P : PathComplex V) (R : Type*) [CommRing R] :
    P.augAllowedSubmodule R (-1) = ⊤ := rfl

@[simp] theorem augAllowedSubmodule_negSucc_succ (P : PathComplex V) (R : Type*) [CommRing R]
    (k : ℕ) : P.augAllowedSubmodule R (Int.negSucc (k + 1)) = ⊥ := rfl

theorem augAllowedSubmodule_eq_bot_of_lt_negOne (P : PathComplex V) (R : Type*) [CommRing R]
    {i : ℤ} (hi : i < -1) : P.augAllowedSubmodule R i = ⊥ := by
  cases i with
  | ofNat _ => rw [Int.ofNat_eq_natCast] at hi; exact absurd hi (by omega)
  | negSucc k => cases k with | zero => exact absurd hi (by decide) | succ _ => rfl

/-- Augmented $\partial$-invariant submodule $\widetilde{\Omega}_i(P; R)$:
`P.invariantSubmodule R p` in degree `p ≥ 0`, `⊤` in degree `-1`, and `⊥` in degrees `≤ -2`. -/
@[expose] noncomputable def augInvariantSubmodule (P : PathComplex V) (R : Type*) [CommRing R] :
    (i : ℤ) → Submodule R (AugmentedRegularSpace R V i)
  | Int.ofNat p => P.invariantSubmodule R p
  | Int.negSucc 0 => ⊤
  | Int.negSucc (_ + 1) => ⊥

@[simp] theorem augInvariantSubmodule_ofNat (P : PathComplex V) (R : Type*) [CommRing R] (p : ℕ) :
    P.augInvariantSubmodule R (p : ℤ) = P.invariantSubmodule R p := rfl

@[simp] theorem augInvariantSubmodule_negOne (P : PathComplex V) (R : Type*) [CommRing R] :
    P.augInvariantSubmodule R (-1) = ⊤ := rfl

@[simp] theorem augInvariantSubmodule_negSucc_succ (P : PathComplex V) (R : Type*) [CommRing R]
    (k : ℕ) : P.augInvariantSubmodule R (Int.negSucc (k + 1)) = ⊥ := rfl

theorem augInvariantSubmodule_eq_bot_of_lt_negOne (P : PathComplex V) (R : Type*) [CommRing R]
    {i : ℤ} (hi : i < -1) : P.augInvariantSubmodule R i = ⊥ := by
  cases i with
  | ofNat _ => rw [Int.ofNat_eq_natCast] at hi; exact absurd hi (by omega)
  | negSucc k => cases k with | zero => exact absurd hi (by decide) | succ _ => rfl

theorem augInvariantSubmodule_le_augAllowedSubmodule (P : PathComplex V) (R : Type*) [CommRing R]
    (i : ℤ) : P.augInvariantSubmodule R i ≤ P.augAllowedSubmodule R i := by
  cases i with
  | ofNat p => exact P.invariantSubmodule_le_allowedSubmodule R p
  | negSucc k => cases k <;> exact le_rfl

/-- `augBoundary R V i` maps `P.augInvariantSubmodule R i` into
`P.augInvariantSubmodule R (i - 1)`. -/
theorem augBoundary_mem_augInvariantSubmodule (P : PathComplex V) {R : Type*} [CommRing R]
    {i : ℤ} {v : AugmentedRegularSpace R V i} (hv : v ∈ P.augInvariantSubmodule R i) :
    augBoundary R V i v ∈ P.augInvariantSubmodule R (i - 1) := by
  cases i with
  | negSucc _ => rw [augBoundary_negSucc, LinearMap.zero_apply]; exact Submodule.zero_mem _
  | ofNat p =>
    cases p with
    | zero => exact Submodule.mem_top
    | succ m =>
      have hc : ∀ (j : ℤ) (hj : Int.ofNat m = j) (w : AugmentedRegularSpace R V (Int.ofNat m)),
          w ∈ P.augInvariantSubmodule R (Int.ofNat m) →
            augCast R V hj w ∈ P.augInvariantSubmodule R j := by
        rintro _ rfl w hw; exact hw
      exact hc _ (by simp [Int.ofNat_eq_natCast]) _
        (P.regularBoundary_mem_invariantSubmodule (R := R) (p := m) hv)

/-- Restricted differential on augmented $\partial$-invariant chains
$\widetilde{\partial}_i : \widetilde{\Omega}_i(P; R) \to \widetilde{\Omega}_{i-1}(P; R)$. -/
noncomputable def augInvariantBoundary (P : PathComplex V) (R : Type u) [CommRing R] (i : ℤ) :
    P.augInvariantSubmodule R i →ₗ[R] P.augInvariantSubmodule R (i - 1) :=
  ((augBoundary R V i).domRestrict (P.augInvariantSubmodule R i)).codRestrict
    (P.augInvariantSubmodule R (i - 1)) fun v ↦ P.augBoundary_mem_augInvariantSubmodule v.property

@[simp, grind =] theorem augInvariantBoundary_coe (P : PathComplex V) (R : Type u) [CommRing R]
    {i : ℤ} (v : P.augInvariantSubmodule R i) :
    (P.augInvariantBoundary R i v : AugmentedRegularSpace R V (i - 1)) =
      augBoundary R V i v.val := by rfl

@[simp] theorem augInvariantBoundary_comp_augInvariantBoundary (P : PathComplex V) (R : Type u)
    [CommRing R] (i : ℤ) :
    (P.augInvariantBoundary R (i - 1)).comp (P.augInvariantBoundary R i) = 0 := by
  ext v : 1; apply Subtype.ext; simp

@[simp] theorem augInvariantBoundary_augInvariantBoundary (P : PathComplex V) {R : Type u}
    [CommRing R] {i : ℤ} (v : P.augInvariantSubmodule R i) :
    P.augInvariantBoundary R (i - 1) (P.augInvariantBoundary R i v) = 0 :=
  LinearMap.congr_fun (P.augInvariantBoundary_comp_augInvariantBoundary R i) v

/-- Graded objects of `P.augmentedChainComplex R`. -/
@[expose] noncomputable def augChainComplexX (P : PathComplex V) (R : Type u) [CommRing R]
    (i : ℤ) : ModuleCat.{max u v} R :=
  ModuleCat.of R (P.augInvariantSubmodule R i)

/-- Differentials of `P.augmentedChainComplex R`. -/
@[expose] noncomputable def augChainComplexD (P : PathComplex V) (R : Type u) [CommRing R]
    (i j : ℤ) : P.augChainComplexX R i ⟶ P.augChainComplexX R j :=
  if h : j = i - 1 then
    ModuleCat.ofHom (P.augInvariantBoundary R i) ≫ eqToHom (by subst h; rfl)
  else 0

private theorem augChainComplexD_comp_eq_zero (P : PathComplex V) (R : Type u) [CommRing R]
    (i : ℤ) :
    P.augChainComplexD R i (i - 1) ≫ P.augChainComplexD R (i - 1) (i - 1 - 1) = 0 := by
  dsimp only [augChainComplexD]; rw [dite_eq_left rfl, dite_eq_left rfl]
  change (ModuleCat.ofHom (P.augInvariantBoundary R i) ≫ 𝟙 _) ≫
    (ModuleCat.ofHom (P.augInvariantBoundary R (i - 1)) ≫ 𝟙 _) = 0
  rw [Category.comp_id, Category.comp_id, ← ModuleCat.ofHom_comp,
    P.augInvariantBoundary_comp_augInvariantBoundary R i, ModuleCat.ofHom_zero]

/-- `ℤ`-graded augmented GLMY chain complex $\widetilde{\Omega}_\bullet(P; R)$ in
`ModuleCat.{max u v} R`. -/
@[expose] noncomputable def augmentedChainComplex (P : PathComplex V) (R : Type u) [CommRing R] :
    ChainComplex (ModuleCat.{max u v} R) ℤ where
  X := P.augChainComplexX R
  d := P.augChainComplexD R
  shape i j hij := by
    change (if h : j = i - 1 then _ else 0) = 0
    split_ifs with h
    · exact absurd (by rw [ComplexShape.down_Rel]; omega) hij
    · rfl
  d_comp_d' i j k hij hjk := by
    rw [ComplexShape.down_Rel] at hij hjk
    have hij' : j = i - 1 := by omega
    have hjk' : k = j - 1 := by omega
    subst hij' hjk'; exact P.augChainComplexD_comp_eq_zero R i

@[simp] theorem augmentedChainComplex_X (P : PathComplex V) (R : Type u) [CommRing R] (i : ℤ) :
    (P.augmentedChainComplex R).X i = ModuleCat.of R (P.augInvariantSubmodule R i) := rfl

@[simp] theorem augmentedChainComplex_d (P : PathComplex V) (R : Type u) [CommRing R] (i : ℤ) :
    (P.augmentedChainComplex R).d i (i - 1) = ModuleCat.ofHom (P.augInvariantBoundary R i) := by
  ext v; change (P.augChainComplexD R i (i - 1)) v = P.augInvariantBoundary R i v
  simp only [augChainComplexD, ↓reduceDIte]; rfl

private theorem augmentedChainComplex_d_of_eq (P : PathComplex V) (R : Type u) [CommRing R]
    {i j : ℤ} (h : j = i - 1) :
    (P.augmentedChainComplex R).d i j =
      ModuleCat.ofHom (P.augInvariantBoundary R i) ≫ eqToHom (by subst h; rfl) := by
  subst h; rw [augmentedChainComplex_d]; exact (Category.comp_id _).symm

/-- Definitional linear equivalence
`((P.augmentedChainComplex R).X i) ≃ₗ[R] P.augInvariantSubmodule R i`. -/
@[expose] noncomputable def augChainComplexXEquiv (P : PathComplex V) (R : Type u) [CommRing R]
    (i : ℤ) : ((P.augmentedChainComplex R).X i) ≃ₗ[R] P.augInvariantSubmodule R i :=
  LinearEquiv.refl R (P.augInvariantSubmodule R i)

private theorem augChainComplexX_eqToHom_coe (P : PathComplex V) (R : Type u) [CommRing R]
    {i j : ℤ} (h : i = j) (v : P.augInvariantSubmodule R i) :
    ((P.augChainComplexXEquiv R j ((eqToHom (congrArg (P.augmentedChainComplex R).X h) :
      (P.augmentedChainComplex R).X i ⟶ (P.augmentedChainComplex R).X j)
      ((P.augChainComplexXEquiv R i).symm v)) :
      P.augInvariantSubmodule R j) : AugmentedRegularSpace R V j) = augCast R V h v.val := by
  subst h; rfl

private theorem augmentedChainComplex_d_succ_apply (P : PathComplex V) (R : Type u) [CommRing R]
    (p : ℕ) (v : P.invariantSubmodule R (p + 1)) :
    P.augChainComplexXEquiv R (Int.ofNat p)
      ((P.augmentedChainComplex R).d (Int.ofNat (p + 1)) (Int.ofNat p)
        ((P.augChainComplexXEquiv R (Int.ofNat (p + 1))).symm v)) = P.invariantBoundary R p v := by
  have hp : (Int.ofNat p : ℤ) = Int.ofNat (p + 1) - 1 := by simp [Int.ofNat_eq_natCast]
  apply Subtype.ext
  let v' : P.augInvariantSubmodule R (Int.ofNat (p + 1)) := v
  have hd : P.augChainComplexXEquiv R (Int.ofNat p)
      ((P.augmentedChainComplex R).d (Int.ofNat (p + 1)) (Int.ofNat p)
        ((P.augChainComplexXEquiv R (Int.ofNat (p + 1))).symm v')) =
      P.augChainComplexXEquiv R (Int.ofNat p)
        ((eqToHom (congrArg (P.augmentedChainComplex R).X hp.symm) :
          (P.augmentedChainComplex R).X (Int.ofNat (p + 1) - 1) ⟶
            (P.augmentedChainComplex R).X (Int.ofNat p))
          ((P.augChainComplexXEquiv R (Int.ofNat (p + 1) - 1)).symm
            (P.augInvariantBoundary R (Int.ofNat (p + 1)) v'))) := by
    rw [P.augmentedChainComplex_d_of_eq R hp]; rfl
  let w : AugmentedRegularSpace R V (Int.ofNat p) := regularBoundary R V p v.val
  have hcast : ((P.augInvariantBoundary R (Int.ofNat (p + 1)) v' :
      AugmentedRegularSpace R V (Int.ofNat (p + 1) - 1))) = augCast R V hp w := rfl
  change ((P.augChainComplexXEquiv R (Int.ofNat p)
      ((P.augmentedChainComplex R).d (Int.ofNat (p + 1)) (Int.ofNat p)
        ((P.augChainComplexXEquiv R (Int.ofNat (p + 1))).symm v')) :
      P.augInvariantSubmodule R (Int.ofNat p)) : AugmentedRegularSpace R V (Int.ofNat p)) =
      (P.invariantBoundary R p v : RegularPathSpace R V p)
  rw [hd, augChainComplexX_eqToHom_coe P R hp.symm, hcast, augCast_cast, augCast_rfl,
    LinearEquiv.refl_apply, invariantBoundary_coe]

theorem subsingleton_augmentedChainComplex_X_of_lt_negOne (P : PathComplex V) (R : Type u)
    [CommRing R] {i : ℤ} (hi : i < -1) :
    Subsingleton ((P.augmentedChainComplex R).X i) := by
  refine (P.augChainComplexXEquiv R i).toEquiv.subsingleton_congr.mpr ?_
  rw [P.augInvariantSubmodule_eq_bot_of_lt_negOne R hi]; infer_instance

instance instModuleFiniteAugInvariantSubmodule {R : Type u} [CommRing R] [IsNoetherianRing R]
    [Finite V] (P : PathComplex V) (i : ℤ) : Module.Finite R (P.augInvariantSubmodule R i) := by
  cases i with
  | ofNat p => exact P.instModuleFiniteInvariantSubmodule (R := R) p
  | negSucc k =>
    cases k with
    | zero =>
      change Module.Finite R (P.augInvariantSubmodule R (-1))
      rw [augInvariantSubmodule_negOne]
      have : IsNoetherian R (AugmentedRegularSpace R V (-1)) :=
        isNoetherian_of_isNoetherianRing_of_finite R _
      infer_instance
    | succ k => rw [augInvariantSubmodule_negSucc_succ]; infer_instance

instance instModuleFiniteAugmentedChainComplexX {R : Type u} [CommRing R] [IsNoetherianRing R]
    [Finite V] (P : PathComplex V) (i : ℤ) :
    Module.Finite R ((P.augmentedChainComplex R).X i) :=
  Module.Finite.equiv (P.augChainComplexXEquiv R i).symm

/-- The `i`-th reduced GLMY path homology $\widetilde{H}_i(P; R) :=
H_i(\widetilde{\Omega}_\bullet(P; R))$. -/
noncomputable def reducedPathHomology (P : PathComplex V) (R : Type u) [CommRing R] (i : ℤ) :
    ModuleCat.{max u v} R :=
  (P.augmentedChainComplex R).homology i

theorem reducedPathHomology_def (P : PathComplex V) (R : Type u) [CommRing R] (i : ℤ) :
    P.reducedPathHomology R i = (P.augmentedChainComplex R).homology i := by rfl

/-- In degrees `i < -1`, reduced path homology vanishes. -/
theorem subsingleton_reducedPathHomology_of_lt_negOne (P : PathComplex V) (R : Type u)
    [CommRing R] {i : ℤ} (hi : i < -1) : Subsingleton (P.reducedPathHomology R i) := by
  have hsub : Subsingleton ((P.augmentedChainComplex R).X i) :=
    P.subsingleton_augmentedChainComplex_X_of_lt_negOne R hi
  have hsurj := (P.augmentedChainComplex R).moduleCatKerHomologyClass_surjective
    (ChainComplex.next ℤ i)
  exact ⟨fun a b ↦ by
    obtain ⟨x, rfl⟩ := hsurj a; obtain ⟨y, rfl⟩ := hsurj b; rw [Subsingleton.elim x y]⟩

private theorem augmentedChainComplex_d_zero_negOne_apply (P : PathComplex V) (R : Type u)
    [CommRing R] (v : P.augInvariantSubmodule R (0 : ℤ)) :
    P.augChainComplexXEquiv R (-1)
      ((P.augmentedChainComplex R).d ((0 : ℤ)) (-1)
        ((P.augChainComplexXEquiv R (0 : ℤ)).symm v)) =
      ⟨augmentation R V v.val, Submodule.mem_top⟩ := by
  apply Subtype.ext
  change ((P.augChainComplexXEquiv R ((0 : ℤ) - 1)
      ((P.augmentedChainComplex R).d (0 : ℤ) ((0 : ℤ) - 1)
        ((P.augChainComplexXEquiv R (0 : ℤ)).symm v)) :
      P.augInvariantSubmodule R ((0 : ℤ) - 1)) : AugmentedRegularSpace R V ((0 : ℤ) - 1)) =
      augmentation R V v.val
  rw [P.augmentedChainComplex_d R 0]; rfl

private theorem augChainComplex_negOne_eq_d (P : PathComplex V) (R : Type u) [CommRing R]
    (γ₀ : RegularPath V 0) (hγ₀ : γ₀ ∈ P.allowed 0)
    (z : (P.augmentedChainComplex R).X (-1)) :
    ∃ pre : (P.augmentedChainComplex R).X (0 : ℤ),
      (P.augmentedChainComplex R).d (0 : ℤ) (-1) pre = z := by
  have hz0 : regBasisElem R γ₀ ∈ P.augInvariantSubmodule R (0 : ℤ) := by
    change regBasisElem R γ₀ ∈ P.invariantSubmodule R 0
    rw [invariantSubmodule_zero]; exact P.regBasisElem_mem_allowedSubmodule hγ₀
  let pre0 : P.augInvariantSubmodule R (0 : ℤ) :=
    ⟨(P.augChainComplexXEquiv R (-1) z).val (augEmpty V) • regBasisElem R γ₀,
      Submodule.smul_mem _ _ hz0⟩
  refine ⟨(P.augChainComplexXEquiv R 0).symm pre0, (P.augChainComplexXEquiv R (-1)).injective <|
    Subtype.ext ?_⟩
  rw [P.augmentedChainComplex_d_zero_negOne_apply R pre0]
  change augmentation R V (_ • regBasisElem R γ₀) = (P.augChainComplexXEquiv R (-1) z).val
  rw [map_smul, augmentation_regBasisElem]
  ext e; rw [eq_augEmpty e, smul_apply, augEmptyElem_apply, smul_eq_mul, mul_one]

/-- In degree `-1`, reduced path homology vanishes for every path complex `P`
($\widetilde{H}_{-1}(P; R) = 0$). -/
theorem subsingleton_reducedPathHomology_negOne (P : PathComplex V) (R : Type u) [CommRing R] :
    Subsingleton (P.reducedPathHomology R (-1)) := by
  obtain ⟨γ₀, hγ₀⟩ := P.allowed_zero_nonempty
  let K := P.augmentedChainComplex R
  have hprev : (ComplexShape.down ℤ).prev (-1 : ℤ) = (0 : ℤ) := by rw [ChainComplex.prev]; omega
  have h0 : ∀ z : K.cycles (-1), K.homologyπ (-1) z = 0 := fun z ↦ by
    rw [K.moduleCat_homologyπ_eq_zero_iff (n := (-1 : ℤ)) hprev z]
    obtain ⟨pre, hpre⟩ := P.augChainComplex_negOne_eq_d R γ₀ hγ₀ (K.iCycles (-1) z)
    exact ⟨pre, K.moduleCat_iCycles_injective (-1)
      (by rw [K.moduleCat_iCycles_toCycles_apply, hpre])⟩
  have hsurj := K.moduleCat_homologyπ_surjective (-1)
  exact ⟨fun a b ↦ by obtain ⟨x, rfl⟩ := hsurj a; obtain ⟨y, rfl⟩ := hsurj b; rw [h0 x, h0 y]⟩

private noncomputable def augChainComplexXOfNatEquiv (P : PathComplex V) (R : Type u)
    [CommRing R] (p : ℕ) :
    ((P.augmentedChainComplex R).X (Int.ofNat p)) ≃ₗ[R] P.invariantSubmodule R p :=
  P.augChainComplexXEquiv R (Int.ofNat p)

/-- Positive-degree reduced path homology agrees with unreduced path homology
($\widetilde{H}_{p+1}(P; R) \simeq_R H_{p+1}(P; R)$). -/
noncomputable def reducedPathHomologySuccEquiv (P : PathComplex V) (R : Type u) [CommRing R]
    (p : ℕ) : P.reducedPathHomology R ((p + 1 : ℕ) : ℤ) ≃ₗ[R] P.pathHomology R (p + 1) :=
  let K := P.augmentedChainComplex R
  let n : ℤ := Int.ofNat (p + 1); let q : ℤ := Int.ofNat (p + 2)
  let eN := P.augChainComplexXOfNatEquiv R (p + 1); let eQ := P.augChainComplexXOfNatEquiv R (p + 2)
  have hm : (ComplexShape.down ℤ).next n = n - 1 := ChainComplex.next ℤ n
  have hq : (ComplexShape.down ℤ).prev n = q := by
    rw [ChainComplex.prev]; simp only [n, q, Int.ofNat_eq_natCast]; omega
  let Z : Submodule R (K.X n) := (LinearMap.ker (P.invariantBoundary R p)).comap eN.toLinearMap
  have hd_iff : ∀ x : K.X n, K.d n (n - 1) x = 0 ↔ x ∈ Z := fun x ↦ by
    have hdx : P.augChainComplexXEquiv R (n - 1) (K.d n (n - 1) x) =
        P.augInvariantBoundary R n (P.augChainComplexXEquiv R n x) := by
      rw [P.augmentedChainComplex_d R n]; rfl
    have h0 : K.d n (n - 1) x = 0 ↔
        P.augInvariantBoundary R n (P.augChainComplexXEquiv R n x) = 0 :=
      by rw [← hdx]; exact (P.augChainComplexXEquiv R (n - 1)).map_eq_zero_iff
    have hp : Int.ofNat p = n - 1 := by simp [n, Int.ofNat_eq_natCast]
    rw [h0, Subtype.ext_iff, augInvariantBoundary_coe]
    let v : P.invariantSubmodule R (p + 1) := eN x
    let w : AugmentedRegularSpace R V (Int.ofNat p) := regularBoundary R V p v.val
    have hbd : augBoundary R V n (eN x).val = augCast R V hp w := rfl
    change augBoundary R V n (eN x).val = 0 ↔ P.invariantBoundary R p v = 0
    rw [hbd, (augCast R V hp).map_eq_zero_iff, Subtype.ext_iff, invariantBoundary_coe]; rfl
  have hj : ∀ z : Z, K.d n (n - 1) (Z.subtype z) = 0 := fun z ↦ (hd_iff z.val).mpr z.property
  have hsurj := K.moduleCatHomologyClass_surjective hm Z.subtype hj fun x hx ↦
    ⟨⟨x, (hd_iff x).mp hx⟩, rfl⟩
  let f : P.invariantSubmodule R (p + 2) →ₗ[R] Z :=
    (eN.symm.toLinearMap.comp (P.invariantBoundary R (p + 1))).codRestrict Z fun v ↦ by
      change (P.invariantBoundary R p) (eN (eN.symm (P.invariantBoundary R (p + 1) v))) = 0
      rw [eN.apply_symm_apply, P.invariantBoundary_invariantBoundary v]
  have hker : LinearMap.ker (K.moduleCatHomologyClass hm Z.subtype hj) = LinearMap.range f := by
    ext z; rw [LinearMap.mem_ker, K.moduleCatHomologyClass_eq_zero_iff hm Z.subtype hj hq,
      LinearMap.mem_range]
    refine exists_congr fun y ↦ ?_
    have hdn : eN (K.d q n y) = P.invariantBoundary R (p + 1) (eQ y) :=
      P.augmentedChainComplex_d_succ_apply R (p + 1) (eQ y)
    exact ⟨fun hy ↦ Subtype.ext (eN.injective (by have h1 := congrArg eN hy; rwa [hdn] at h1)),
      fun hy ↦ eN.injective (hdn.trans (congrArg (fun x : Z ↦ eN x.val) hy))⟩
  let eZ : Z ≃ₗ[R] LinearMap.ker (P.invariantBoundary R p) :=
    (eN.submoduleMap Z).trans (LinearEquiv.ofEq _ _ (by
      ext w; simp only [Z, Submodule.mem_map, Submodule.mem_comap, LinearEquiv.coe_toLinearMap]
      exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hw ↦ ⟨eN.symm w, by
        change (P.invariantBoundary R p) (eN (eN.symm w)) = 0
        rw [eN.apply_symm_apply]; exact hw, eN.apply_symm_apply w⟩⟩))
  have heZ_range : (LinearMap.range f).map eZ.toLinearMap =
      LinearMap.range ((P.invariantBoundary R (p + 1)).codRestrict
        (LinearMap.ker (P.invariantBoundary R p)) fun v ↦
          P.invariantBoundary_invariantBoundary v) := by
    ext ⟨w, hw⟩; simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_toLinearMap]
    exact ⟨by rintro ⟨_, ⟨y, rfl⟩, heq⟩; exact ⟨y, Subtype.ext <|
        (eN.apply_symm_apply _).symm.trans (congrArg Subtype.val heq)⟩,
      by rintro ⟨y, hy⟩; exact ⟨f y, ⟨y, rfl⟩, Subtype.ext <|
        (eN.apply_symm_apply _).trans (congrArg Subtype.val hy)⟩⟩
  let eRed := ((K.moduleCatHomologyClass hm Z.subtype hj).quotKerEquivOfSurjective hsurj).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans (Submodule.Quotient.equiv _ _ eZ heZ_range))
  eRed.trans (P.pathHomologySuccEquiv R p).symm

/-- Splitting equivalence between unreduced degree-`0` path homology and reduced degree-`0` path
homology plus a free rank-`1` summand:
$H_0(P; R) \simeq_R \widetilde{H}_0(P; R) \times R$. -/
noncomputable def pathHomologyZeroEquivReducedProd (P : PathComplex V) (R : Type u) [CommRing R] :
    P.pathHomology R 0 ≃ₗ[R] (P.reducedPathHomology R 0 × R) :=
  let γ₀ := P.allowed_zero_nonempty.choose; let hγ₀ := P.allowed_zero_nonempty.choose_spec
  let K := P.augmentedChainComplex R
  let e0 := P.augChainComplexXOfNatEquiv R 0; let e1 := P.augChainComplexXOfNatEquiv R 1
  let ε : K.X (0 : ℤ) →ₗ[R] R :=
    ((FunLike.evalLinearMap R (AugmentedRegularSpace R V (-1)) (augEmpty V)).comp
      (augmentation R V)).comp
      ((P.invariantSubmodule R 0).subtype.comp e0.toLinearMap)
  have hε_eq : ∀ x : P.invariantSubmodule R 0,
      ε (e0.symm x) = (augmentation R V x.val) (augEmpty V) := fun x ↦ by
    dsimp only [ε]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, e0.apply_symm_apply]
    rfl
  let Z := LinearMap.ker ε
  have hm : (ComplexShape.down ℤ).next (0 : ℤ) = (0 : ℤ) - 1 := ChainComplex.next ℤ 0
  have hq : (ComplexShape.down ℤ).prev (0 : ℤ) = Int.ofNat 1 := by simp
  have hd0 : ∀ x : K.X (0 : ℤ), K.d 0 ((0 : ℤ) - 1) x = 0 ↔ x ∈ Z := fun x ↦ by
    have hdx : P.augChainComplexXEquiv R ((0 : ℤ) - 1) (K.d 0 ((0 : ℤ) - 1) x) =
        P.augInvariantBoundary R 0 (P.augChainComplexXEquiv R 0 x) := by
      rw [P.augmentedChainComplex_d R 0]; rfl
    have h0 : K.d 0 ((0 : ℤ) - 1) x = 0 ↔
        P.augInvariantBoundary R 0 (P.augChainComplexXEquiv R 0 x) = 0 :=
      by rw [← hdx]; exact (P.augChainComplexXEquiv R ((0 : ℤ) - 1)).map_eq_zero_iff
    rw [h0, Subtype.ext_iff, augInvariantBoundary_coe, LinearMap.mem_ker]
    change augmentation R V (e0 x).val = 0 ↔ ε x = 0
    have he := hε_eq (e0 x); rw [e0.symm_apply_apply] at he; rw [he]
    exact ⟨fun h ↦ by rw [h]; rfl, fun h ↦ by ext e; rw [eq_augEmpty e]; exact h⟩
  have hj : ∀ z : Z, K.d 0 ((0 : ℤ) - 1) (Z.subtype z) = 0 := fun z ↦ (hd0 z.val).mpr z.property
  have hsurj := K.moduleCatHomologyClass_surjective hm Z.subtype hj fun x hx ↦
    ⟨⟨x, (hd0 x).mp hx⟩, rfl⟩
  let b : P.invariantSubmodule R 1 →ₗ[R] Z :=
    (e0.symm.toLinearMap.comp (P.invariantBoundary R 0)).codRestrict Z fun v ↦ by
      change ε (e0.symm (P.invariantBoundary R 0 v)) = 0
      rw [hε_eq, invariantBoundary_coe, augmentation_regularBoundary_zero]; rfl
  have hker : LinearMap.ker (K.moduleCatHomologyClass hm Z.subtype hj) = LinearMap.range b := by
    ext z; rw [LinearMap.mem_ker, K.moduleCatHomologyClass_eq_zero_iff hm Z.subtype hj hq,
      LinearMap.mem_range]
    refine exists_congr fun y ↦ ?_
    have hd1 : e0 (K.d (Int.ofNat 1) (0 : ℤ) y) = P.invariantBoundary R 0 (e1 y) :=
      P.augmentedChainComplex_d_succ_apply R 0 (e1 y)
    exact ⟨fun hy ↦ Subtype.ext (e0.injective (by have h1 := congrArg e0 hy; rwa [hd1] at h1)),
      fun hy ↦ e0.injective (hd1.trans (congrArg (fun x : Z ↦ e0 x.val) hy))⟩
  let eRed0 :=
    ((K.moduleCatHomologyClass hm Z.subtype hj).quotKerEquivOfSurjective hsurj).symm.trans
      (Submodule.quotEquivOfEq _ _ hker)
  let g₀ : K.X (0 : ℤ) := e0.symm ⟨regBasisElem R γ₀, by
    rw [invariantSubmodule_zero]; exact P.regBasisElem_mem_allowedSubmodule hγ₀⟩
  have hg₀ : ε g₀ = 1 := by
    dsimp only [g₀]; rw [hε_eq, augmentation_regBasisElem, augEmptyElem_apply]
  let splitProj : K.X (0 : ℤ) →ₗ[R] Z :=
    (LinearMap.id - LinearMap.smulRight ε g₀).codRestrict Z fun x ↦ by
      change ε (x - ε x • g₀) = 0; rw [map_sub, map_smul, hg₀, smul_eq_mul, mul_one, sub_self]
  let splitEquiv : P.invariantSubmodule R 0 ≃ₗ[R] (Z × R) := e0.symm.trans
    { toFun := fun x ↦ (splitProj x, ε x)
      invFun := fun xr ↦ xr.1.val + xr.2 • g₀
      map_add' := fun x y ↦ Prod.ext (map_add splitProj x y) (map_add ε x y)
      map_smul' := fun c x ↦ Prod.ext (map_smul splitProj c x) (map_smul ε c x)
      left_inv := fun x ↦ sub_add_cancel _ _
      right_inv := fun ⟨z, r⟩ ↦ Prod.ext (Subtype.ext <| by
        change (z.val + r • g₀) - ε (z.val + r • g₀) • g₀ = z.val
        rw [map_add, map_smul, z.property, hg₀, zero_add, smul_eq_mul, mul_one,
          add_sub_cancel_right])
        (by dsimp only; rw [map_add, map_smul, z.property, hg₀, zero_add, smul_eq_mul, mul_one]) }
  have him : (LinearMap.range (P.invariantBoundary R 0)).map splitEquiv.toLinearMap =
      (LinearMap.range b).prod ⊥ := by
    ext ⟨z, r⟩
    simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_prod, Submodule.mem_bot,
      LinearEquiv.coe_toLinearMap]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨y, rfl⟩, hy⟩
      have hε : ε (e0.symm (P.invariantBoundary R 0 y)) = 0 := by
        rw [hε_eq, invariantBoundary_coe, augmentation_regularBoundary_zero]; rfl
      refine ⟨⟨y, ?_⟩, (congrArg Prod.snd hy).symm.trans hε⟩
      have hfst : splitProj (e0.symm (P.invariantBoundary R 0 y)) = z := congrArg Prod.fst hy
      rw [← hfst]; apply Subtype.ext
      change (b y : K.X (0 : ℤ)) =
        e0.symm (P.invariantBoundary R 0 y) - ε (e0.symm (P.invariantBoundary R 0 y)) • g₀
      rw [hε, zero_smul, sub_zero]; rfl
    · rintro ⟨⟨y, hy⟩, rfl⟩
      have hε : ε (e0.symm (P.invariantBoundary R 0 y)) = 0 := by
        rw [hε_eq, invariantBoundary_coe, augmentation_regularBoundary_zero]; rfl
      refine ⟨P.invariantBoundary R 0 y, ⟨y, rfl⟩, Prod.ext (Subtype.ext ?_) hε⟩
      change e0.symm (P.invariantBoundary R 0 y) -
        ε (e0.symm (P.invariantBoundary R 0 y)) • g₀ = z.val
      rw [hε, zero_smul, sub_zero]; exact congrArg Subtype.val hy
  let qLin : (Z × R) →ₗ[R] ((Z ⧸ LinearMap.range b) × R) :=
    (LinearMap.range b).mkQ.prodMap LinearMap.id
  have hqKer : LinearMap.ker qLin = (LinearMap.range b).prod ⊥ := by ext ⟨z, r⟩; simp [qLin]
  let qEquiv := (Submodule.Quotient.equiv _ _ splitEquiv him).trans
    ((Submodule.quotEquivOfEq _ _ hqKer.symm).trans
      (qLin.quotKerEquivOfSurjective ((Submodule.mkQ_surjective _).prodMap Function.surjective_id)))
  (P.pathHomologyZeroEquiv R).trans (qEquiv.trans (LinearEquiv.prodCongr eRed0.symm
    (LinearEquiv.refl R R)))

/-- Over a field `R` and finite vertex type `V`, `finrank R (P.pathHomology R 0) =
finrank R (P.reducedPathHomology R 0) + 1`. -/
theorem finrank_pathHomology_zero_eq_reduced_add_one (P : PathComplex V) (R : Type u) [Field R]
    [Finite V] :
    Module.finrank R (P.pathHomology R 0) = Module.finrank R (P.reducedPathHomology R 0) + 1 := by
  have : IsNoetherian R (P.augInvariantSubmodule R (0 : ℤ)) :=
    isNoetherian_of_isNoetherianRing_of_finite R _
  have : Module.Finite R (P.reducedPathHomology R 0) :=
    Module.Finite.of_surjective ((P.augmentedChainComplex R).moduleCatKerHomologyClass
      (ChainComplex.next ℤ 0)) ((P.augmentedChainComplex R).moduleCatKerHomologyClass_surjective _)
  rw [(P.pathHomologyZeroEquivReducedProd R).finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- Reduced Euler characteristic $\widetilde{\chi}(P; R) :=
\chi(\widetilde{\Omega}_\bullet(P; R))$. -/
noncomputable def reducedEulerChar (P : PathComplex V) (R : Type u) [CommRing R] : ℤ :=
  (P.augmentedChainComplex R).eulerChar

theorem reducedEulerChar_def (P : PathComplex V) (R : Type u) [CommRing R] :
    P.reducedEulerChar R = (P.augmentedChainComplex R).eulerChar := by rfl

/-- Over any ring `R` satisfying `StrongRankCondition` (in particular any field or nontrivial
commutative ring), if `P.HasBoundedInvariant R`, then
$\widetilde{\chi}(P; R) = \chi(P; R) - 1$. -/
theorem reducedEulerChar_eq_eulerChar_sub_one (P : PathComplex V) (R : Type u) [CommRing R]
    [StrongRankCondition R] (hP : P.HasBoundedInvariant R) :
    P.reducedEulerChar R = (P.chainComplex R).eulerChar - 1 := by
  classical
  obtain ⟨N, hN⟩ := (P.hasBoundedInvariant_iff R).mp hP
  let S : Finset ℤ := Finset.Icc (-1 : ℤ) (N : ℤ)
  have hS_aug : GradedObject.finrankSupport (P.augmentedChainComplex R).X ⊆ S := by
    intro i hi; rw [Finset.mem_coe, Finset.mem_Icc]
    cases i with
    | negSucc k =>
      cases k with
      | zero => exact ⟨le_rfl, by omega⟩
      | succ k =>
        have : Subsingleton ((P.augmentedChainComplex R).X (Int.negSucc (k + 1))) :=
          P.subsingleton_augmentedChainComplex_X_of_lt_negOne R (by omega)
        exact absurd Module.finrank_zero_of_subsingleton hi
    | ofNat p =>
      rw [Int.ofNat_eq_natCast]; refine ⟨by omega, ?_⟩
      by_contra hgt
      have : Subsingleton ((P.augmentedChainComplex R).X (Int.ofNat p)) := hN p (by omega)
      exact hi Module.finrank_zero_of_subsingleton
  have hS_unred : GradedObject.finrankSupport (P.chainComplex R).X ⊆ S := by
    intro i hi; rw [Finset.mem_coe, Finset.mem_Icc]
    cases i with
    | negSucc k =>
      have : Subsingleton ((P.chainComplex R).X (Int.negSucc k)) :=
        P.subsingleton_chainComplex_X_of_lt_zero R (Int.negSucc_lt_zero k)
      exact absurd Module.finrank_zero_of_subsingleton hi
    | ofNat p =>
      rw [Int.ofNat_eq_natCast]; refine ⟨by omega, ?_⟩
      by_contra hgt
      have : Subsingleton ((P.chainComplex R).X (Int.ofNat p)) := hN p (by omega)
      exact hi Module.finrank_zero_of_subsingleton
  rw [reducedEulerChar_def,
    HomologicalComplex.eulerChar_eq_sum_finSet_of_finrankSupport_subset _ S hS_aug,
    HomologicalComplex.eulerChar_eq_sum_finSet_of_finrankSupport_subset _ S hS_unred]
  have hsplit : S = insert (-1 : ℤ) (Finset.Icc (0 : ℤ) (N : ℤ)) := by
    ext x; simp only [S, Finset.mem_insert, Finset.mem_Icc]; omega
  have hnot : (-1 : ℤ) ∉ Finset.Icc (0 : ℤ) (N : ℤ) := by simp
  rw [hsplit, Finset.sum_insert hnot, Finset.sum_insert hnot]
  have hχ_negOne : ((ComplexShape.down ℤ).χ (-1 : ℤ) : ℤ) = -1 := by
    change (((-1 : ℤ).negOnePow) : ℤ) = -1; decide
  have hfin_aug : Module.finrank R ((P.augmentedChainComplex R).X (-1)) = 1 := by
    rw [(P.augChainComplexXEquiv R (-1)).finrank_eq, augInvariantSubmodule_negOne, finrank_top]
    let eNeg : AugPath V (-1) ≃ Unit :=
      ⟨fun _ ↦ (), fun _ ↦ augEmpty V, fun x ↦ eq_augEmpty x, fun _ ↦ rfl⟩
    let e : AugmentedRegularSpace R V (-1) ≃ₗ[R] R := (Finsupp.domLCongr eNeg).trans
      ((Finsupp.linearEquivFunOnFinite R R Unit).trans (LinearEquiv.funUnique Unit R R))
    rw [e.finrank_eq, Module.finrank_self]
  have hfin_unred : Module.finrank R ((P.chainComplex R).X (-1)) = 0 := by
    have : Subsingleton ((P.chainComplex R).X (-1)) :=
      P.subsingleton_chainComplex_X_of_lt_zero R (by decide)
    exact Module.finrank_zero_of_subsingleton
  have htail :
      ∑ i ∈ Finset.Icc (0 : ℤ) (N : ℤ),
        (((ComplexShape.down ℤ).χ i : ℤ) *
          Module.finrank R ((P.augmentedChainComplex R).X i)) =
      ∑ i ∈ Finset.Icc (0 : ℤ) (N : ℤ),
        (((ComplexShape.down ℤ).χ i : ℤ) * Module.finrank R ((P.chainComplex R).X i)) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le (Finset.mem_Icc.mp hi).1
    rw [(P.augChainComplexXEquiv R (p : ℤ)).finrank_eq, (P.chainComplexXEquiv R p).finrank_eq]; rfl
  rw [hχ_negOne, hfin_aug, hfin_unred, htail]; ring

/-- Standard real inner product core on `P.augInvariantSubmodule ℝ i`. -/
@[instance_reducible] noncomputable def augStdInnerCore (P : PathComplex V) (i : ℤ) :
    InnerProductSpace.Core ℝ (P.augInvariantSubmodule ℝ i) where
  inner u v := augStdPairing ℝ V i u.val v.val
  conj_inner_symm u v := by
    change augStdPairing ℝ V i v.val u.val = augStdPairing ℝ V i u.val v.val
    exact augStdPairing_comm v.val u.val
  re_inner_nonneg u := by
    change 0 ≤ augStdPairing ℝ V i u.val u.val
    rw [augStdPairing_apply]
    exact Finset.sum_nonneg fun γ _ ↦ mul_self_nonneg (u.val γ)
  add_left u₁ u₂ v := by
    change augStdPairing ℝ V i (u₁ + u₂).val v.val =
      augStdPairing ℝ V i u₁.val v.val + augStdPairing ℝ V i u₂.val v.val
    simp [map_add]
  smul_left u v r := by
    change augStdPairing ℝ V i (r • u).val v.val = r * augStdPairing ℝ V i u.val v.val
    simp [map_smul]
  definite u hu := Subtype.ext ((augStdRegInnerCore V i).definite u.val (by
    change augStdPairing ℝ V i u.val u.val = 0 at hu; exact hu))

@[simp] theorem augStdInnerCore_inner (P : PathComplex V) (i : ℤ)
    (u v : P.augInvariantSubmodule ℝ i) :
    (P.augStdInnerCore i).inner u v = augStdPairing ℝ V i u.val v.val := by rfl

/-- Standard real inner product structure on `P.augmentedChainComplex ℝ`. -/
@[instance_reducible] noncomputable def augStdInnerStructure (P : PathComplex V) :
    ∀ i : ℤ, InnerProductSpace.Core ℝ ((P.augmentedChainComplex ℝ).X i) := fun i ↦
  { inner := fun u v ↦ augStdPairing ℝ V i (P.augChainComplexXEquiv ℝ i u).val
      (P.augChainComplexXEquiv ℝ i v).val
    conj_inner_symm := fun u v ↦ by
      change augStdPairing ℝ V i _ _ = augStdPairing ℝ V i _ _
      exact augStdPairing_comm _ _
    re_inner_nonneg := fun u ↦ (P.augStdInnerCore i).re_inner_nonneg _
    add_left := fun u₁ u₂ v ↦ by
      change augStdPairing ℝ V i (P.augChainComplexXEquiv ℝ i (u₁ + u₂)).val _ =
        augStdPairing ℝ V i _ _ + augStdPairing ℝ V i _ _
      rw [map_add]; exact (P.augStdInnerCore i).add_left _ _ _
    smul_left := fun u v r ↦ by
      change augStdPairing ℝ V i (P.augChainComplexXEquiv ℝ i (r • u)).val _ =
        r * augStdPairing ℝ V i _ _
      rw [map_smul]; exact (P.augStdInnerCore i).smul_left _ _ r
    definite := fun u hu ↦ by
      have hzero := (P.augStdInnerCore i).definite (P.augChainComplexXEquiv ℝ i u) hu
      rw [← map_zero (P.augChainComplexXEquiv ℝ i)] at hzero
      exact (P.augChainComplexXEquiv ℝ i).injective hzero }

@[simp] theorem augStdInnerStructure_inner (P : PathComplex V) (i : ℤ)
    (u v : (P.augmentedChainComplex ℝ).X i) :
    (P.augStdInnerStructure i).inner u v =
      augStdPairing ℝ V i (P.augChainComplexXEquiv ℝ i u).val
        (P.augChainComplexXEquiv ℝ i v).val := by rfl

/-- In degree `-1`, the adjoint of `augInvariantBoundary 0` pairs `augInvariantBoundary 0 u` with
`c` identically to pairing `u` with the sum of all vertex basis elements `∑ v, c(e) • e_v`. -/
theorem augStdPairing_augInvariantBoundary_zero (P : PathComplex V) [Fintype V]
    (u : P.augInvariantSubmodule ℝ 0) (c : P.augInvariantSubmodule ℝ (-1)) :
    augStdPairing ℝ V (-1) (P.augInvariantBoundary ℝ 0 u).val c.val =
      augStdPairing ℝ V 0 u.val (∑ v : V, c.val (augEmpty V) •
        augCast ℝ V (rfl : Int.ofNat 0 = (0 : ℤ))
          (regBasisElem ℝ (RegularPath.singleton v))) := by
  classical
  let w : AugmentedRegularSpace ℝ V 0 := ∑ v : V, c.val (augEmpty V) •
    augCast ℝ V (rfl : Int.ofNat 0 = (0 : ℤ)) (regBasisElem ℝ (RegularPath.singleton v))
  have hgen : ∀ u₀ : AugmentedRegularSpace ℝ V (Int.ofNat 0),
      augStdPairing ℝ V (-1) (augBoundary ℝ V (Int.ofNat 0) u₀) c.val =
        augStdPairing ℝ V (Int.ofNat 0) u₀ w := fun u₀ ↦ by
    induction u₀ using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [map_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, ha, hb]
    | single γ r =>
      have hs : (Finsupp.single γ r : AugmentedRegularSpace ℝ V (Int.ofNat 0)) =
          r • augBasisElem ℝ γ := by ext; simp [augBasisElem_def]
      rw [hs, map_smul, map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
        smul_eq_mul, smul_eq_mul]; congr 1
      have hc : c.val = c.val (augEmpty V) • augEmptyElem ℝ V := by
        ext e; rw [eq_augEmpty e, smul_apply, augEmptyElem_apply, smul_eq_mul, mul_one]
      let γ₀ : RegularPath V 0 := γ
      have hbd : augBoundary ℝ V (Int.ofNat 0) (augBasisElem ℝ γ) =
          augmentation ℝ V (regBasisElem ℝ γ₀) := by
        rw [augBasisElem_ofNat (R := ℝ) γ₀]; rfl
      rw [hbd, augmentation_regBasisElem, hc, map_smul, smul_eq_mul, augEmptyElem_def,
        augStdPairing_augBasisElem_self, mul_one, augStdPairing_apply, augBasisElem_def,
        Finsupp.sum_single_index (zero_mul _), one_mul]
      change c.val (augEmpty V) = w γ₀
      have hw : w γ₀ = ∑ v : V, (c.val (augEmpty V) •
          regBasisElem ℝ (RegularPath.singleton v)) γ₀ :=
        map_sum (FunLike.evalAddMonoidHom (RegularPathSpace ℝ V 0) γ₀)
          (fun v : V ↦ c.val (augEmpty V) • regBasisElem ℝ (RegularPath.singleton v)) Finset.univ
      rw [hw, Finset.sum_eq_single (γ₀.val 0)]
      · rw [← RegularPath.eq_singleton γ₀, smul_apply, regBasisElem_self, smul_eq_mul,
          mul_one]
      · intro v _ hv
        have hne : RegularPath.singleton v ≠ γ₀ := fun h ↦
          hv (RegularPath.singleton_injective (h.trans (RegularPath.eq_singleton γ₀)))
        rw [smul_apply, regBasisElem_of_ne hne, smul_eq_mul, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
  exact hgen u.val

end AugmentedComplex
end PathComplex
end PathHomology

namespace Digraph
section Join
variable {X : Type u} {Y : Type v} {X' : Type w} {Y' : Type*}

/-- Join digraph `GX * GY` on `X ⊕ Y`: retains all arcs of `GX` and `GY` and adds every arc
`Sum.inl x → Sum.inr y`, with no arcs from `Sum.inr y` to `Sum.inl x`. -/
@[expose] def join (GX : Digraph X) (GY : Digraph Y) : Digraph (X ⊕ Y) where
  Adj u v := match u, v with
    | .inl x, .inl x' => GX.Adj x x'
    | .inr y, .inr y' => GY.Adj y y'
    | .inl _, .inr _ => True
    | .inr _, .inl _ => False

lemma join_def (GX : Digraph X) (GY : Digraph Y) :
    GX.join GY = ⟨fun u v ↦ match u, v with
      | .inl x, .inl x' => GX.Adj x x'
      | .inr y, .inr y' => GY.Adj y y'
      | .inl _, .inr _ => True
      | .inr _, .inl _ => False⟩ := rfl

@[simp, grind =] theorem join_adj_inl_inl (GX : Digraph X) (GY : Digraph Y) (x x' : X) :
    (GX.join GY).Adj (.inl x) (.inl x') ↔ GX.Adj x x' := Iff.rfl

@[simp, grind =] theorem join_adj_inr_inr (GX : Digraph X) (GY : Digraph Y) (y y' : Y) :
    (GX.join GY).Adj (.inr y) (.inr y') ↔ GY.Adj y y' := Iff.rfl

@[simp] theorem join_adj_inl_inr (GX : Digraph X) (GY : Digraph Y) (x : X) (y : Y) :
    (GX.join GY).Adj (.inl x) (.inr y) := trivial

@[simp] theorem join_adj_inr_inl (GX : Digraph X) (GY : Digraph Y) (y : Y) (x : X) :
    ¬ (GX.join GY).Adj (.inr y) (.inl x) := not_false

instance instDecidableRelJoinAdj (GX : Digraph X) (GY : Digraph Y)
    [DecidableRel GX.Adj] [DecidableRel GY.Adj] : DecidableRel (GX.join GY).Adj := fun u v ↦ by
  cases u with
  | inl x => cases v with
    | inl x' => exact inferInstanceAs (Decidable (GX.Adj x x'))
    | inr y => exact isTrue trivial
  | inr y => cases v with
    | inl x => exact isFalse not_false
    | inr y' => exact inferInstanceAs (Decidable (GY.Adj y y'))

/-- The join of two loopless digraphs is loopless. -/
theorem IsLoopless.join {GX : Digraph X} {GY : Digraph Y} (hX : GX.IsLoopless)
    (hY : GY.IsLoopless) : (GX.join GY).IsLoopless := by
  intro v; cases v with
  | inl x => exact hX.not_adj_self x
  | inr y => exact hY.not_adj_self y

/-- Join of digraph isomorphisms. -/
def Iso.join {GX : Digraph X} {GX' : Digraph X'} {GY : Digraph Y} {GY' : Digraph Y'}
    (φX : GX.Iso GX') (φY : GY.Iso GY') : (GX.join GY).Iso (GX'.join GY') where
  toEquiv := φX.toEquiv.sumCongr φY.toEquiv
  map_rel_iff' {u v} := by
    cases u <;> cases v <;> simp [φX.map_rel_iff, φY.map_rel_iff]

end Join
end Digraph

namespace PathHomology
section JoinPaths
variable {X : Type u} {Y : Type v} {R : Type w}

/-- Map an elementary `p`-path on `X` to `X ⊕ Y` via `Sum.inl`. -/
@[expose] def ElementaryPath.inl {p : ℕ} (γ : ElementaryPath X p) : ElementaryPath (X ⊕ Y) p :=
  γ.map Sum.inl

/-- Map an elementary `p`-path on `Y` to `X ⊕ Y` via `Sum.inr`. -/
@[expose] def ElementaryPath.inr {p : ℕ} (γ : ElementaryPath Y p) : ElementaryPath (X ⊕ Y) p :=
  γ.map Sum.inr

@[simp, grind =] theorem ElementaryPath.inl_apply {p : ℕ} (γ : ElementaryPath X p)
    (k : Fin (p + 1)) : (γ.inl (Y := Y)) k = .inl (γ k) := by
  rw [ElementaryPath.inl, ElementaryPath.map_apply]

@[simp, grind =] theorem ElementaryPath.inr_apply {p : ℕ} (γ : ElementaryPath Y p)
    (k : Fin (p + 1)) : (γ.inr (X := X)) k = .inr (γ k) := by
  rw [ElementaryPath.inr, ElementaryPath.map_apply]

/-- Concatenate an elementary `p`-path on `X` and an elementary `q`-path on `Y` into an
elementary `(p + q + 1)`-path on `X ⊕ Y`. -/
@[expose] def ElementaryPath.join {p q : ℕ} (x : ElementaryPath X p) (y : ElementaryPath Y q) :
    ElementaryPath (X ⊕ Y) (p + q + 1) :=
  fun k ↦ if h : k.val ≤ p then .inl (x ⟨k.val, Nat.lt_succ_of_le h⟩)
    else .inr (y ⟨k.val - (p + 1), by omega⟩)

theorem ElementaryPath.join_apply {p q : ℕ} (x : ElementaryPath X p)
    (y : ElementaryPath Y q) (k : Fin (p + q + 2)) :
    (x.join y) k = if h : k.val ≤ p then .inl (x ⟨k.val, Nat.lt_succ_of_le h⟩)
      else .inr (y ⟨k.val - (p + 1), by omega⟩) := by rfl

@[simp] theorem ElementaryPath.join_inl_part {p q : ℕ} (x : ElementaryPath X p)
    (y : ElementaryPath Y q) (k : Fin (p + 1)) :
    (x.join y) ⟨k.val, by omega⟩ = .inl (x k) := by
  have hk : k.val ≤ p := Nat.lt_succ_iff.mp k.isLt
  dsimp only [ElementaryPath.join]; split_ifs; rfl

@[simp] theorem ElementaryPath.join_inr_part {p q : ℕ} (x : ElementaryPath X p)
    (y : ElementaryPath Y q) (l : Fin (q + 1)) :
    (x.join y) ⟨p + 1 + l.val, by omega⟩ = .inr (y l) := by
  have hgt : ¬ p + 1 + l.val ≤ p := by omega
  dsimp only [ElementaryPath.join]; split_ifs
  congr 2; exact Fin.ext (by simp)

private theorem isRegular_join {p q : ℕ} {x : ElementaryPath X p}
    {y : ElementaryPath Y q} (hx : x.IsRegular) (hy : y.IsRegular) : (x.join y).IsRegular := by
  rw [ElementaryPath.isRegular_iff] at hx hy ⊢
  intro k
  by_cases h1 : k.val < p
  · have ha := ElementaryPath.join_inl_part x y ⟨k.val, by omega⟩
    have hb := ElementaryPath.join_inl_part x y ⟨k.val + 1, by omega⟩
    change (x.join y) ⟨k.val, _⟩ ≠ (x.join y) ⟨k.val + 1, _⟩
    rw [ha, hb]; exact fun heq ↦ hx ⟨k.val, h1⟩ (Sum.inl.inj heq)
  · by_cases h2 : k.val = p
    · have ha : (x.join y) k.castSucc = .inl (x ⟨p, Nat.lt_succ_self p⟩) := by
        have h' : k.castSucc = ⟨p, by omega⟩ := Fin.ext (by simp [h2])
        rw [h']; exact ElementaryPath.join_inl_part x y ⟨p, Nat.lt_succ_self p⟩
      have hb : (x.join y) k.succ = .inr (y 0) := by
        have h' : k.succ = ⟨p + 1 + (0 : Fin (q + 1)).val, by omega⟩ := Fin.ext (by simp [h2])
        rw [h']; exact ElementaryPath.join_inr_part x y 0
      rw [ha, hb]; exact Sum.inl_ne_inr
    · have ha : (x.join y) k.castSucc = .inr (y ⟨k.val - (p + 1), by omega⟩) := by
        have h' : k.castSucc = ⟨p + 1 + (k.val - (p + 1)), by omega⟩ := Fin.ext (by simp; omega)
        rw [h']; exact ElementaryPath.join_inr_part x y ⟨k.val - (p + 1), by omega⟩
      have hb : (x.join y) k.succ = .inr (y ⟨k.val - (p + 1) + 1, by omega⟩) := by
        have h' : k.succ = ⟨p + 1 + (k.val - (p + 1) + 1), by omega⟩ := Fin.ext (by simp; omega)
        rw [h']; exact ElementaryPath.join_inr_part x y ⟨k.val - (p + 1) + 1, by omega⟩
      rw [ha, hb]; exact fun heq ↦ hy ⟨k.val - (p + 1), by omega⟩ (Sum.inr.inj heq)

/-- Map a regular `p`-path on `X` into `X ⊕ Y` via `Sum.inl`. -/
@[expose] def RegularPath.inl {p : ℕ} (x : RegularPath X p) : RegularPath (X ⊕ Y) p :=
  ⟨x.val.inl, x.property.map Sum.inl_injective⟩

/-- Map a regular `p`-path on `Y` into `X ⊕ Y` via `Sum.inr`. -/
@[expose] def RegularPath.inr {p : ℕ} (y : RegularPath Y p) : RegularPath (X ⊕ Y) p :=
  ⟨y.val.inr, y.property.map Sum.inr_injective⟩

/-- Join (concatenation) of a regular `p`-path on `X` and a regular `q`-path on `Y`. -/
@[expose] def RegularPath.join {p q : ℕ} (x : RegularPath X p) (y : RegularPath Y q) :
    RegularPath (X ⊕ Y) (p + q + 1) :=
  ⟨x.val.join y.val, by exact isRegular_join x.property y.property⟩

@[simp] theorem RegularPath.inl_coe {p : ℕ} (x : RegularPath X p) :
    (x.inl (Y := Y)).val = x.val.inl := rfl

@[simp] theorem RegularPath.inr_coe {p : ℕ} (y : RegularPath Y p) :
    (y.inr (X := X)).val = y.val.inr := rfl

@[simp] theorem RegularPath.join_coe {p q : ℕ} (x : RegularPath X p) (y : RegularPath Y q) :
    (x.join y).val = x.val.join y.val := rfl

theorem RegularPath.inl_injective {p : ℕ} :
    Function.Injective (RegularPath.inl (X := X) (Y := Y) (p := p)) := fun _ _ h ↦
  RegularPath.ext fun k ↦ Sum.inl.inj (β := Y) <| by
    have hk := congrArg (fun z ↦ z.val k) h
    simpa [RegularPath.inl_coe, ElementaryPath.inl_apply] using hk

theorem RegularPath.inr_injective {p : ℕ} :
    Function.Injective (RegularPath.inr (X := X) (Y := Y) (p := p)) := fun _ _ h ↦
  RegularPath.ext fun k ↦ Sum.inr.inj (α := X) <| by
    have hk := congrArg (fun z ↦ z.val k) h
    simpa [RegularPath.inr_coe, ElementaryPath.inr_apply] using hk

theorem RegularPath.join_injective {p q : ℕ} :
    Function.Injective (fun xy : RegularPath X p × RegularPath Y q ↦ xy.1.join xy.2) := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  ext1
  · exact RegularPath.ext fun k ↦ Sum.inl.inj (β := Y) <| by
      have hk := congrArg (fun z ↦ z.val ⟨k.val, by omega⟩) h
      simpa only [RegularPath.join_coe, ElementaryPath.join_inl_part] using hk
  · exact RegularPath.ext fun l ↦ Sum.inr.inj (α := X) <| by
      have hl := congrArg (fun z ↦ z.val ⟨p + 1 + l.val, by omega⟩) h
      simpa only [RegularPath.join_coe, ElementaryPath.join_inr_part] using hl

/-- Predicate characterizing allowed `r`-paths in the join `PX.join PY`. -/
@[expose] def RegularPath.IsJoinOf (PX : PathComplex X) (PY : PathComplex Y) :
    ∀ {r : ℕ}, RegularPath (X ⊕ Y) r → Prop
  | r, γ => (∃ x ∈ PX.allowed r, γ = x.inl) ∨ (∃ y ∈ PY.allowed r, γ = y.inr) ∨
      ∃ (p q : ℕ) (h : p + q + 1 = r) (x : RegularPath X p) (y : RegularPath Y q),
        x ∈ PX.allowed p ∧ y ∈ PY.allowed q ∧
          γ = ⟨(x.join y).val ∘ Fin.cast (by rw [h]),
            ElementaryPath.isRegular_iff.mpr fun k ↦
              (ElementaryPath.isRegular_iff.mp (x.join y).property) ⟨k.val, by omega⟩⟩

private theorem RegularPath.dropLast_inl {p : ℕ} (x : RegularPath X (p + 1)) :
    (x.inl (Y := Y)).dropLast = x.dropLast.inl :=
  RegularPath.ext fun _ ↦ by
    simp only [RegularPath.dropLast_coe, ElementaryPath.dropLast_apply, RegularPath.inl_coe,
      ElementaryPath.inl_apply]

private theorem RegularPath.dropFirst_inl {p : ℕ} (x : RegularPath X (p + 1)) :
    (x.inl (Y := Y)).dropFirst = x.dropFirst.inl :=
  RegularPath.ext fun _ ↦ by
    simp only [RegularPath.dropFirst_coe, ElementaryPath.dropFirst_apply, RegularPath.inl_coe,
      ElementaryPath.inl_apply]

private theorem RegularPath.dropLast_inr {p : ℕ} (y : RegularPath Y (p + 1)) :
    (y.inr (X := X)).dropLast = y.dropLast.inr :=
  RegularPath.ext fun _ ↦ by
    simp only [RegularPath.dropLast_coe, ElementaryPath.dropLast_apply, RegularPath.inr_coe,
      ElementaryPath.inr_apply]

private theorem RegularPath.dropFirst_inr {p : ℕ} (y : RegularPath Y (p + 1)) :
    (y.inr (X := X)).dropFirst = y.dropFirst.inr :=
  RegularPath.ext fun _ ↦ by
    simp only [RegularPath.dropFirst_coe, ElementaryPath.dropFirst_apply, RegularPath.inr_coe,
      ElementaryPath.inr_apply]

private theorem isJoinOf_dropLast {PX : PathComplex X} {PY : PathComplex Y} {r : ℕ}
    {γ : RegularPath (X ⊕ Y) (r + 1)} (hγ : RegularPath.IsJoinOf PX PY γ) :
    RegularPath.IsJoinOf PX PY γ.dropLast := by
  rcases hγ with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨p, q, hpq, x, y, hx, hy, rfl⟩
  · exact Or.inl ⟨x.dropLast, PX.dropLast_mem hx, RegularPath.dropLast_inl x⟩
  · exact Or.inr (Or.inl ⟨y.dropLast, PY.dropLast_mem hy, RegularPath.dropLast_inr y⟩)
  · cases q with
    | zero =>
      obtain rfl : p = r := by omega
      refine Or.inl ⟨x, hx, RegularPath.ext fun k ↦ ?_⟩
      rw [RegularPath.dropLast_coe, ElementaryPath.dropLast_apply, RegularPath.inl_coe,
        ElementaryPath.inl_apply]
      exact ElementaryPath.join_inl_part x.val y.val k
    | succ q' =>
      refine Or.inr (Or.inr ⟨p, q', by omega, x, y.dropLast, hx, PY.dropLast_mem hy,
        RegularPath.ext fun k ↦ ?_⟩)
      rw [RegularPath.dropLast_coe, ElementaryPath.dropLast_apply]
      change (x.join y).val ⟨k.val, by omega⟩ = (x.join y.dropLast).val ⟨k.val, by omega⟩
      rw [RegularPath.join_coe, RegularPath.join_coe]; dsimp only [ElementaryPath.join]
      split_ifs with hk
      · rfl
      · rw [RegularPath.dropLast_coe, ElementaryPath.dropLast_apply]; rfl

private theorem isJoinOf_dropFirst {PX : PathComplex X} {PY : PathComplex Y} {r : ℕ}
    {γ : RegularPath (X ⊕ Y) (r + 1)} (hγ : RegularPath.IsJoinOf PX PY γ) :
    RegularPath.IsJoinOf PX PY γ.dropFirst := by
  rcases hγ with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨p, q, hpq, x, y, hx, hy, rfl⟩
  · exact Or.inl ⟨x.dropFirst, PX.dropFirst_mem hx, RegularPath.dropFirst_inl x⟩
  · exact Or.inr (Or.inl ⟨y.dropFirst, PY.dropFirst_mem hy, RegularPath.dropFirst_inr y⟩)
  · cases p with
    | zero =>
      obtain rfl : q = r := by omega
      refine Or.inr (Or.inl ⟨y, hy, RegularPath.ext fun k ↦ ?_⟩)
      rw [RegularPath.dropFirst_coe, ElementaryPath.dropFirst_apply, RegularPath.inr_coe,
        ElementaryPath.inr_apply]
      have h' : (⟨k.val + 1, by omega⟩ : Fin (0 + q + 1 + 1)) = ⟨0 + 1 + k.val, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      change (x.val.join y.val) ⟨k.val + 1, by omega⟩ = .inr (y.val k)
      rw [h']; exact ElementaryPath.join_inr_part x.val y.val k
    | succ p' =>
      refine Or.inr (Or.inr ⟨p', q, by omega, x.dropFirst, y, PX.dropFirst_mem hx, hy,
        RegularPath.ext fun k ↦ ?_⟩)
      rw [RegularPath.dropFirst_coe, ElementaryPath.dropFirst_apply]
      change (x.join y).val ⟨k.val + 1, by omega⟩ = (x.dropFirst.join y).val ⟨k.val, by omega⟩
      rw [RegularPath.join_coe, RegularPath.join_coe]; dsimp only [ElementaryPath.join]
      split_ifs with h1 h2
      · rw [RegularPath.dropFirst_coe, ElementaryPath.dropFirst_apply]; rfl
      · omega
      · omega
      · refine congrArg (fun idx ↦ Sum.inr (y.val idx)) (Fin.ext ?_)
        change k.val + 1 - (p' + 1 + 1) = k.val - (p' + 1); omega

/-- Join of two GLMY path complexes `PX` on `X` and `PY` on `Y`. -/
def PathComplex.join (PX : PathComplex X) (PY : PathComplex Y) : PathComplex (X ⊕ Y) where
  allowed r := {γ : RegularPath (X ⊕ Y) r | RegularPath.IsJoinOf PX PY γ}
  exists_nonempty :=
    let ⟨x, hx⟩ := PX.allowed_zero_nonempty
    ⟨0, x.inl, Or.inl ⟨x, hx, rfl⟩⟩
  dropLast_mem {_ _} hγ := isJoinOf_dropLast hγ
  dropFirst_mem {_ _} hγ := isJoinOf_dropFirst hγ

theorem PathComplex.mem_join_allowed_iff (PX : PathComplex X) (PY : PathComplex Y) {r : ℕ}
    {γ : RegularPath (X ⊕ Y) r} :
    γ ∈ (PX.join PY).allowed r ↔ RegularPath.IsJoinOf PX PY γ := Iff.rfl

private theorem digraph_join_path_split {GX : Digraph X} {GY : Digraph Y} {r : ℕ}
    (γ : ElementaryPath (X ⊕ Y) r)
    (hγ : ∀ k : Fin r, (GX.join GY).Adj (γ k.castSucc) (γ k.succ)) :
    (∀ k : Fin (r + 1), ∃ x, γ k = .inl x) ∨
      (∀ k : Fin (r + 1), ∃ y, γ k = .inr y) ∨
      ∃ p q : ℕ, ∃ (_ : p + q + 1 = r),
        (∀ k : Fin (p + 1), ∃ x, γ ⟨k.val, by omega⟩ = .inl x) ∧
        (∀ l : Fin (q + 1), ∃ y, γ ⟨p + 1 + l.val, by omega⟩ = .inr y) := by
  have hno_rev : ∀ i j : Fin (r + 1), i ≤ j → (∃ y, γ i = .inr y) → ∃ y', γ j = .inr y' := by
    intro i j hij ⟨y, hy⟩
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hij)
    induction d generalizing i y with
    | zero => obtain rfl : i = j := Fin.ext (by omega); exact ⟨y, hy⟩
    | succ d ih =>
      let i' : Fin r := ⟨i.val, by omega⟩
      have hadj := hγ i'
      cases h0 : γ i'.succ with
      | inl x => exfalso; change γ i'.castSucc = .inr y at hy; rw [hy, h0] at hadj; exact hadj
      | inr y₁ =>
        exact ih i'.succ (Fin.le_def.mpr (by dsimp [i']; omega)) y₁ h0 (by dsimp [i']; omega)
  by_cases hallL : ∀ k : Fin (r + 1), ∃ x, γ k = .inl x
  · exact Or.inl hallL
  · have hexR : ∃ k : Fin (r + 1), ∃ y, γ k = .inr y := by
      push Not at hallL; obtain ⟨k, hk⟩ := hallL
      cases h : γ k with
      | inl x => exact absurd h (hk x)
      | inr y => exact ⟨k, y, h⟩
    classical
    let S : Finset (Fin (r + 1)) := Finset.univ.filter fun k ↦ (γ k).isRight
    have hS : S.Nonempty := by
      obtain ⟨k, y, hy⟩ := hexR; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, by simp [hy]⟩⟩
    let k₀ : Fin (r + 1) := S.min' hS
    have hR_ge : ∀ l : Fin (r + 1), k₀ ≤ l → ∃ y, γ l = .inr y := fun l hl ↦
      hno_rev k₀ l hl (Sum.isRight_iff.mp (Finset.mem_filter.mp (S.min'_mem hS)).2)
    cases hk0 : k₀.val with
    | zero => exact Or.inr (Or.inl fun l ↦ hR_ge l (Fin.le_def.mpr (by omega)))
    | succ p =>
      let q := r - (p + 1)
      have hpq : p + q + 1 = r := by have := k₀.isLt; omega
      refine Or.inr (Or.inr ⟨p, q, hpq, fun k ↦ ?_, fun l ↦ ?_⟩)
      · have hnotR : ¬ (γ ⟨k.val, by omega⟩).isRight := fun hr ↦
          absurd (Finset.min'_le S ⟨k.val, by omega⟩
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩))
            (not_le_of_gt (Fin.lt_def.mpr (by change k.val < k₀.val; omega)))
        cases hck : γ ⟨k.val, by omega⟩ with
        | inl x => exact ⟨x, rfl⟩
        | inr y => exact absurd (by simp [hck]) hnotR
      · exact hR_ge ⟨p + 1 + l.val, by omega⟩
          (Fin.le_def.mpr (by change k₀.val ≤ p + 1 + l.val; omega))

/-- Path complex of a digraph join equals the join of the path complexes:
`P(GX * GY) = P(GX) * P(GY)`. -/
theorem _root_.Digraph.pathComplex_join [Nonempty X] [Nonempty Y] (GX : Digraph X) (GY : Digraph Y)
    (hGX : GX.IsLoopless) (hGY : GY.IsLoopless) :
    (GX.join GY).pathComplex (hGX.join hGY) = (GX.pathComplex hGX).join (GY.pathComplex hGY) := by
  ext r γ
  rw [Digraph.mem_pathComplex_allowed_iff, PathComplex.mem_join_allowed_iff]
  refine ⟨fun hγ ↦ ?_, fun hγ k ↦ ?_⟩
  · rcases digraph_join_path_split γ.val hγ with hL | hR | ⟨p, q, hpq, hL, hR⟩
    · choose x hx using hL
      have hxreg : ElementaryPath.IsRegular (x : ElementaryPath X r) :=
        ElementaryPath.isRegular_iff.mpr fun k hk ↦ by
          have hadj := hγ k; rw [hx k.castSucc, hx k.succ, hk] at hadj
          exact hGX.not_adj_self _ hadj
      refine Or.inl ⟨⟨x, hxreg⟩, Digraph.mem_pathComplex_allowed_iff.mpr fun k ↦ ?_,
        RegularPath.ext fun k ↦ ?_⟩
      · have hadj := hγ k; rwa [hx k.castSucc, hx k.succ] at hadj
      · rw [RegularPath.inl_coe, ElementaryPath.inl_apply]; exact hx k
    · choose y hy using hR
      have hyreg : ElementaryPath.IsRegular (y : ElementaryPath Y r) :=
        ElementaryPath.isRegular_iff.mpr fun k hk ↦ by
          have hadj := hγ k; rw [hy k.castSucc, hy k.succ, hk] at hadj
          exact hGY.not_adj_self _ hadj
      refine Or.inr (Or.inl ⟨⟨y, hyreg⟩, Digraph.mem_pathComplex_allowed_iff.mpr fun k ↦ ?_,
        RegularPath.ext fun k ↦ ?_⟩)
      · have hadj := hγ k; rwa [hy k.castSucc, hy k.succ] at hadj
      · rw [RegularPath.inr_coe, ElementaryPath.inr_apply]; exact hy k
    · choose x hx using hL; choose y hy using hR
      have hx_adj : ∀ k : Fin p, GX.Adj (x k.castSucc) (x k.succ) := fun k ↦ by
        have hadj := hγ ⟨k.val, by omega⟩
        have ha : γ.val (⟨k.val, by omega⟩ : Fin r).castSucc = .inl (x k.castSucc) := hx k.castSucc
        have hb : γ.val (⟨k.val, by omega⟩ : Fin r).succ = .inl (x k.succ) := hx k.succ
        rwa [ha, hb] at hadj
      have hy_adj : ∀ l : Fin q, GY.Adj (y l.castSucc) (y l.succ) := fun l ↦ by
        have hadj := hγ ⟨p + 1 + l.val, by omega⟩
        have ha : γ.val (⟨p + 1 + l.val, by omega⟩ : Fin r).castSucc = .inr (y l.castSucc) :=
          hy l.castSucc
        have hb : γ.val (⟨p + 1 + l.val, by omega⟩ : Fin r).succ = .inr (y l.succ) := by
          simpa [add_assoc] using hy l.succ
        rwa [ha, hb] at hadj
      let rx : RegularPath X p :=
        ⟨x, ElementaryPath.isRegular_iff.mpr fun k hk ↦ hGX.not_adj_self _ (hk ▸ hx_adj k)⟩
      let ry : RegularPath Y q :=
        ⟨y, ElementaryPath.isRegular_iff.mpr fun l hl ↦ hGY.not_adj_self _ (hl ▸ hy_adj l)⟩
      refine Or.inr (Or.inr ⟨p, q, hpq, rx, ry, Digraph.mem_pathComplex_allowed_iff.mpr hx_adj,
        Digraph.mem_pathComplex_allowed_iff.mpr hy_adj, RegularPath.ext fun k ↦ ?_⟩)
      change γ.val k = (rx.join ry).val ⟨k.val, by omega⟩
      rw [RegularPath.join_coe]; dsimp only [ElementaryPath.join]
      split_ifs with hk
      · exact hx ⟨k.val, Nat.lt_succ_of_le hk⟩
      · have hsub : k = ⟨p + 1 + (k.val - (p + 1)), by omega⟩ := Fin.ext (by simp; omega)
        conv_lhs => rw [hsub]
        exact hy ⟨k.val - (p + 1), by omega⟩
  · rcases hγ with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨p, q, hpq, x, y, hx, hy, rfl⟩
    · rw [RegularPath.inl_coe, ElementaryPath.inl_apply, ElementaryPath.inl_apply]
      exact Digraph.mem_pathComplex_allowed_iff.mp hx k
    · rw [RegularPath.inr_coe, ElementaryPath.inr_apply, ElementaryPath.inr_apply]
      exact Digraph.mem_pathComplex_allowed_iff.mp hy k
    · by_cases hk : k.val < p
      · change (GX.join GY).Adj ((x.join y).val ⟨k.val, by omega⟩)
          ((x.join y).val ⟨k.val + 1, by omega⟩)
        rw [RegularPath.join_coe, ElementaryPath.join_inl_part x.val y.val ⟨k.val, by omega⟩,
          ElementaryPath.join_inl_part x.val y.val ⟨k.val + 1, by omega⟩]
        exact Digraph.mem_pathComplex_allowed_iff.mp hx ⟨k.val, hk⟩
      · by_cases hk' : k.val = p
        · have h1 : (⟨k.val, by omega⟩ : Fin (p + q + 1 + 1)) = ⟨p, by omega⟩ :=
            Fin.ext (by simp [hk'])
          have h2 : (⟨k.val + 1, by omega⟩ : Fin (p + q + 1 + 1)) =
              ⟨p + 1 + (0 : Fin (q + 1)).val, by omega⟩ := Fin.ext (by simp [hk'])
          change (GX.join GY).Adj ((x.join y).val ⟨k.val, by omega⟩)
            ((x.join y).val ⟨k.val + 1, by omega⟩)
          rw [RegularPath.join_coe, h1, h2,
            ElementaryPath.join_inl_part x.val y.val ⟨p, Nat.lt_succ_self p⟩,
            ElementaryPath.join_inr_part x.val y.val 0]; trivial
        · have h1 : (⟨k.val, by omega⟩ : Fin (p + q + 1 + 1)) =
              ⟨p + 1 + (k.val - (p + 1)), by omega⟩ := Fin.ext (by simp; omega)
          have h2 : (⟨k.val + 1, by omega⟩ : Fin (p + q + 1 + 1)) =
              ⟨p + 1 + (k.val - (p + 1) + 1), by omega⟩ := Fin.ext (by simp; omega)
          change (GX.join GY).Adj ((x.join y).val ⟨k.val, by omega⟩)
            ((x.join y).val ⟨k.val + 1, by omega⟩)
          rw [RegularPath.join_coe, h1, h2,
            ElementaryPath.join_inr_part x.val y.val ⟨k.val - (p + 1), by omega⟩,
            ElementaryPath.join_inr_part x.val y.val ⟨k.val - (p + 1) + 1, by omega⟩]
          exact Digraph.mem_pathComplex_allowed_iff.mp hy ⟨k.val - (p + 1), by omega⟩

end JoinPaths
end PathHomology
