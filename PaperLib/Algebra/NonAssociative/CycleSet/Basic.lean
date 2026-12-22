module

public import PaperLib.Algebra.LeftBrace.Retraction
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Cycle Set Constructions, Automorphism Groups, Products, and Transpose Cycle Sets

This module develops fundamental algebraic and categorical constructions on Rump's cycle sets
(`YangBaxter.CycleSet`) across arbitrary cardinalities: square-free cycle sets
(`PaperLib.YangBaxter.CycleSet.IsSquareFree`), permutation (Lyubashenko) cycle sets attached to
arbitrary permutations (`PaperLib.YangBaxter.CycleSet.ofPerm`,
`PaperLib.YangBaxter.CycleSet.IsPermutation`) together with an explicit four-element
non-permutation square-free model (`PaperLib.YangBaxter.CycleSet.squareFreeFour`), conjugation
transport along set bijections (`PaperLib.YangBaxter.CycleSet.mapEquiv`,
`PaperLib.YangBaxter.CycleSet.equivMapEquiv`), the automorphism group of a cycle set
(`PaperLib.YangBaxter.CycleSetAut`) and its centralizer isomorphism on permutation cycle sets
(`PaperLib.YangBaxter.CycleSet.ofPermAutMulEquivCentralizer`), direct products and
indecomposability projections (`PaperLib.YangBaxter.CycleSet.instCycleSetProd`,
`PaperLib.YangBaxter.CycleSet.IsIndecomposable.of_prod_left`), the First Isomorphism Theorem and
descended map uniqueness for surjective cycle set homomorphisms
(`PaperLib.YangBaxter.CycleSetHom.quotientKerEquivOfSurjective`,
`PaperLib.YangBaxter.CycleSetHom.quotientKerEquivOfSurjective_unique`), and Rump's transpose
cycle sets (`PaperLib.YangBaxter.CycleSet.IsTranspose`,
`PaperLib.YangBaxter.CycleSet.transpose`), culminating in irretractability of every transpose
cycle set (`PaperLib.YangBaxter.CycleSet.IsTranspose.injective_sigma`), Rump's four-element
non-degenerate transpose model (`PaperLib.YangBaxter.CycleSet.rumpTransposeFour`), and concrete
separating witnesses.

## Main declarations

- `PaperLib.YangBaxter.CycleSet.IsSquareFree`,
  `PaperLib.YangBaxter.CycleSet.IsSquareFree.toIsNondegenerate`,
  `PaperLib.YangBaxter.CycleSet.ofPerm`, `PaperLib.YangBaxter.CycleSet.IsPermutation`,
  `PaperLib.YangBaxter.CycleSet.IsPermutation.isNondegenerate`,
  `PaperLib.YangBaxter.CycleSet.squareFreeFour`: square-free and permutation cycle sets, their
  unconditional non-degeneracy, and the four-element non-permutation square-free cycle set.
- `PaperLib.YangBaxter.CycleSet.mapEquiv`, `PaperLib.YangBaxter.CycleSet.equivMapEquiv`,
  `PaperLib.YangBaxter.CycleSet.exists_cycleSetEquiv_toEquiv_eq_iff`: conjugation transport of
  cycle sets along bijections and classification of isomorphic cycle set structures.
- `PaperLib.YangBaxter.CycleSetAut`, `PaperLib.YangBaxter.CycleSetAut.toPermMonoidHom`,
  `PaperLib.YangBaxter.CycleSet.IsAutPerm`, `PaperLib.YangBaxter.CycleSet.isAutPerm_iff_mul_eq`,
  `PaperLib.YangBaxter.CycleSet.mapEquiv_eq_self_iff`,
  `PaperLib.YangBaxter.CycleSet.ofPermAutMulEquivCentralizer`: automorphism group of a cycle set,
  permutation conjugation criterion, and centralizer isomorphism
  $\mathrm{Aut}(X, \cdot_\sigma) \simeq \mathcal{Z}_{\mathrm{Sym}(X)}(\sigma)$.
- `PaperLib.YangBaxter.CycleSet.instCycleSetProd`, `PaperLib.YangBaxter.CycleSet.fstHom`,
  `PaperLib.YangBaxter.CycleSet.sndHom`, `PaperLib.YangBaxter.CycleSetEquiv.prodCongr`,
  `PaperLib.YangBaxter.CycleSet.IsIndecomposable.of_prod_left`,
  `PaperLib.YangBaxter.CycleSet.IsIndecomposable.of_prod_right`,
  `PaperLib.YangBaxter.CycleSet.isIndecomposable_zmod`,
  `PaperLib.YangBaxter.CycleSet.not_isIndecomposable_prod_zmod_three`: Cartesian products,
  indecomposability projections, and counterexample on $\mathbb{Z}/3\mathbb{Z} \times
  \mathbb{Z}/3\mathbb{Z}$.
- `PaperLib.YangBaxter.CycleSetHom.quotientKerEquivOfSurjective`,
  `PaperLib.YangBaxter.CycleSetHom.quotientKerEquivOfSurjective_unique`,
  `PaperLib.YangBaxter.CycleSetHom.toCycleSetHom_quotientKerEquivOfSurjective_unique`: First
  Isomorphism Theorem $X / \ker(f) \simeq Y$ and uniqueness of the descended map for surjective
  cycle set homomorphisms.
- `PaperLib.YangBaxter.CycleSet.IsTranspose`, `PaperLib.YangBaxter.CycleSet.isTranspose_iff`,
  `PaperLib.YangBaxter.CycleSet.transpose`, `PaperLib.YangBaxter.CycleSet.instIsTransposeProd`,
  `PaperLib.YangBaxter.CycleSet.IsTranspose.injective_sigma`,
  `PaperLib.YangBaxter.CycleSet.rumpTransposeFour`,
  `PaperLib.YangBaxter.CycleSet.isNondegenerate_rumpTransposeFour`,
  `PaperLib.YangBaxter.CycleSet.isTranspose_rumpTransposeFour`: transpose cycle sets, product
  closure, irretractability, and Rump's four-element non-degenerate transpose model.
- `PaperLib.YangBaxter.CycleSet.exists_nontrivial_isSquareFree`,
  `PaperLib.YangBaxter.CycleSet.exists_nontrivial_not_isSquareFree`,
  `PaperLib.YangBaxter.CycleSet.exists_nontrivial_isSquareFree_and_not_isPermutation`,
  `PaperLib.YangBaxter.CycleSet.exists_nontrivial_isPermutation`,
  `PaperLib.YangBaxter.CycleSet.exists_nontrivial_not_isPermutation`,
  `PaperLib.YangBaxter.CycleSet.exists_nontrivial_isTranspose`,
  `PaperLib.YangBaxter.CycleSet.exists_nontrivial_not_isTranspose`: nontrivial separation
  witnesses.

## References

- W. Rump, *A decomposition theorem for square-free unitary solutions of the quantum Yang--Baxter
  equation*, Advances in Mathematics 193 (2005), 40--55 (online 2004),
  doi:10.1016/j.aim.2004.03.019.
- W. Rump, *Braces, radical rings, and the quantum Yang--Baxter equation*, Journal of Algebra
  307 (2007), no. 1, 153--170 (online 2006), doi:10.1016/j.jalgebra.2006.03.040.
- P. Etingof, T. Schedler, and A. Soloviev, *Set-theoretical solutions to the quantum
  Yang--Baxter equation*, Duke Mathematical Journal 100 (1999), no. 2, 169--209,
  doi:10.1215/s0012-7094-99-10007-x.
- C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer-Verlag, New York,
  1995, ISBN 0-387-94370-6, doi:10.1007/978-1-4612-0783-2.
* Arpan Kanrar, Saikat Panja, *Cycle matrices: A combinatorial approach to the set-theoretic
  solutions of the Quantum Yang-Baxter Equation*, arXiv:2303.09398 (2023) (source licensed under
  CC BY 4.0).
-/

public section

namespace PaperLib

namespace YangBaxter

open _root_.YangBaxter

namespace CycleSet

open _root_.YangBaxter.CycleSet

/-! ### Square-Free and Permutation Cycle Sets -/

/-- A cycle set $X$ is square-free if its squaring map satisfies $x \cdot x = x$ for all
$x \in X$. -/
class IsSquareFree (X : Type*) [CycleSet X] : Prop where
  /-- Pointwise idempotency of the diagonal squaring map: $\mathrm{sqMap}_X(x) = x$. -/
  sqMap_eq : ∀ x : X, sqMap X x = x

section SquareFree

variable {X : Type*} [CycleSet X]

/-- Characterization of `PaperLib.YangBaxter.CycleSet.IsSquareFree` via
`YangBaxter.CycleSet.sqMap`. -/
theorem isSquareFree_iff : IsSquareFree X ↔ ∀ x : X, sqMap X x = x :=
  ⟨fun h ↦ h.sqMap_eq, fun h ↦ ⟨h⟩⟩

/-- In a square-free cycle set, $\sigma_x(x) = x$ for every $x \in X$. -/
@[simp, grind =] theorem sigma_self [IsSquareFree X] (x : X) : sigma x x = x :=
  IsSquareFree.sqMap_eq x

/-- In a square-free cycle set, `sqMap X x = x` for every $x \in X$. -/
@[grind =] theorem sqMap_eq_self [IsSquareFree X] (x : X) : sqMap X x = x :=
  IsSquareFree.sqMap_eq x

/-- Every square-free cycle set is non-degenerate because its squaring map is the identity. -/
instance IsSquareFree.toIsNondegenerate [IsSquareFree X] : IsNondegenerate X where
  bijective_sqMap := by
    rw [show sqMap X = id from funext IsSquareFree.sqMap_eq]
    exact Function.bijective_id

end SquareFree

/-- The trivial cycle set on any type $Y$ is square-free. -/
theorem isSquareFree_trivial (Y : Type*) : @IsSquareFree Y (trivial Y) :=
  @IsSquareFree.mk Y (trivial Y) fun _ ↦ rfl

end CycleSet

namespace CycleSetEquiv

/-- Being square-free is invariant under cycle set equivalences. -/
theorem isSquareFree_iff {X Y : Type*} [CycleSet X] [CycleSet Y] (e : CycleSetEquiv X Y) :
    CycleSet.IsSquareFree X ↔ CycleSet.IsSquareFree Y := by
  rw [CycleSet.isSquareFree_iff, CycleSet.isSquareFree_iff]
  refine ⟨fun h y ↦ ?_, fun h x ↦ EquivLike.injective e ?_⟩
  · rw [← e.apply_symm_apply y, ← e.map_sqMap, h]
  · rw [e.map_sqMap, h]

end CycleSetEquiv

namespace CycleSet

open _root_.YangBaxter.CycleSet

section PermutationCycleSet

/-- The permutation (Lyubashenko) cycle set $(X, \cdot_\sigma)$ associated to a permutation
$\sigma \in \mathrm{Sym}(X)$, with constant left multiplications $\sigma_x = \sigma$. -/
@[expose, instance_reducible] def ofPerm {X : Type*} (σ : Equiv.Perm X) : CycleSet X where
  sigma _ := σ
  cycle_eq _ _ _ := rfl

/-- Definitional equality for `PaperLib.YangBaxter.CycleSet.ofPerm`. -/
lemma ofPerm_def {X : Type*} (σ : Equiv.Perm X) :
    ofPerm σ = ⟨fun _ ↦ σ, fun _ _ _ ↦ rfl⟩ := rfl

@[simp] lemma ofPerm_sigma_apply {X : Type*} (σ : Equiv.Perm X) (x y : X) :
    @sigma X (ofPerm σ) x y = σ y := rfl

@[simp] lemma ofPerm_sigma_symm_apply {X : Type*} (σ : Equiv.Perm X) (x y : X) :
    (@sigma X (ofPerm σ) x).symm y = σ.symm y := rfl

/-- Every permutation cycle set `ofPerm σ` is non-degenerate. -/
theorem isNondegenerate_ofPerm {X : Type*} (σ : Equiv.Perm X) :
    @IsNondegenerate X (ofPerm σ) :=
  @IsNondegenerate.mk X (ofPerm σ) σ.bijective

/-- The permutation cycle set of the identity permutation coincides with `trivial`. -/
@[simp, grind =] theorem ofPerm_one_eq_trivial (X : Type*) :
    ofPerm (1 : Equiv.Perm X) = trivial X := rfl

/-- On `ZMod n`, `ofPerm (Equiv.addRight 1)` recovers `YangBaxter.CycleSet.zmod n`. -/
theorem ofPerm_addRight_one_eq_zmod (n : ℕ) :
    ofPerm (Equiv.addRight (1 : ZMod n)) = zmod n := rfl

/-- The squaring permutation `sqEquiv` of `ofPerm σ` is $\sigma$. -/
@[simp] theorem sqEquiv_ofPerm {X : Type*} (σ : Equiv.Perm X) :
    @sqEquiv X (ofPerm σ) (isNondegenerate_ofPerm σ) = σ :=
  Equiv.ext fun _ ↦ rfl

/-- Rump's associated Yang--Baxter solution on `ofPerm σ` is the Lyubashenko solution
$(x, y) \mapsto (\sigma^{-1}(y), \sigma(x))$. -/
@[simp] theorem toYBE_ofPerm {X : Type*} (σ : Equiv.Perm X) (x y : X) :
    @toYBE X (ofPerm σ) (x, y) = (σ.symm y, σ x) := rfl

/-- A permutation cycle set `ofPerm σ` is square-free if and only if $\sigma = 1$. -/
theorem isSquareFree_ofPerm_iff {X : Type*} (σ : Equiv.Perm X) :
    @IsSquareFree X (ofPerm σ) ↔ σ = 1 := by
  rw [@isSquareFree_iff X (ofPerm σ), Equiv.ext_iff]
  rfl

/-- Predicate that a cycle set $X$ is a permutation cycle set: there exists
$\sigma \in \mathrm{Sym}(X)$ such that $\sigma_x = \sigma$ for all $x \in X$. -/
@[expose] def IsPermutation (X : Type*) [CycleSet X] : Prop :=
  ∃ σ : Equiv.Perm X, ∀ x : X, sigma x = σ

/-- Definitional equality for `PaperLib.YangBaxter.CycleSet.IsPermutation`. -/
lemma isPermutation_def (X : Type*) [CycleSet X] :
    IsPermutation X = (∃ σ : Equiv.Perm X, ∀ x : X, sigma x = σ) := rfl

@[grind =] lemma isPermutation_iff {X : Type*} [CycleSet X] :
    IsPermutation X ↔ ∃ σ : Equiv.Perm X, ∀ x : X, sigma x = σ := Iff.rfl

/-- A cycle set $X$ (possibly empty) satisfies `IsPermutation X` iff all left multiplications
$\sigma_x$ agree pairwise. -/
theorem isPermutation_iff_forall_sigma_eq {X : Type*} [CycleSet X] :
    IsPermutation X ↔ ∀ x y : X, sigma x = sigma y := by
  refine ⟨fun ⟨σ, hσ⟩ x y ↦ (hσ x).trans (hσ y).symm, fun h ↦ ?_⟩
  rcases isEmpty_or_nonempty X with hE | hN
  · exact ⟨1, fun x ↦ isEmptyElim x⟩
  · obtain ⟨x₀⟩ := hN
    exact ⟨sigma x₀, fun x ↦ h x x₀⟩

/-- For any $\sigma \in \mathrm{Sym}(X)$, `ofPerm σ` satisfies `IsPermutation`. -/
theorem isPermutation_ofPerm {X : Type*} (σ : Equiv.Perm X) :
    @IsPermutation X (ofPerm σ) :=
  ⟨σ, fun _ ↦ rfl⟩

/-- Every permutation cycle set structure on $X$ is equal to `ofPerm σ` for some
$\sigma \in \mathrm{Sym}(X)$. -/
theorem IsPermutation.exists_ofPerm_eq {X : Type*} [c : CycleSet X] (h : IsPermutation X) :
    ∃ σ : Equiv.Perm X, c = ofPerm σ := by
  obtain ⟨σ, hσ⟩ := h
  exact ⟨σ, _root_.YangBaxter.CycleSet.ext fun x y ↦ by rw [hσ x]; rfl⟩

/-- Every permutation cycle set is unconditionally non-degenerate (for arbitrary, possibly empty,
$X$). -/
theorem IsPermutation.isNondegenerate {X : Type*} [CycleSet X] (h : IsPermutation X) :
    IsNondegenerate X := by
  obtain ⟨σ, hσ⟩ := h
  have hsq : sqMap X = σ := funext fun x ↦ by rw [sqMap_apply, hσ x]
  exact ⟨hsq ▸ σ.bijective⟩

/-- Left multiplication permutations $\sigma_x \in \mathrm{Sym}(\mathrm{Fin}\,4)$ of the
four-element non-permutation square-free cycle set, defined by $\sigma_0 = \sigma_1 = (2\; 3)$ and
$\sigma_2 = \sigma_3 = (0\; 1)$. -/
@[expose] def squareFreeFourSigma (x : Fin 4) : Equiv.Perm (Fin 4) :=
  if x < 2 then Equiv.swap 2 3 else Equiv.swap 0 1

/-- Definitional equality for `PaperLib.YangBaxter.CycleSet.squareFreeFourSigma`. -/
lemma squareFreeFourSigma_def (x : Fin 4) :
    squareFreeFourSigma x = if x < 2 then Equiv.swap 2 3 else Equiv.swap 0 1 := rfl

@[simp, grind =] lemma squareFreeFourSigma_zero :
    squareFreeFourSigma 0 = Equiv.swap 2 3 := rfl

@[simp, grind =] lemma squareFreeFourSigma_one :
    squareFreeFourSigma 1 = Equiv.swap 2 3 := rfl

@[simp, grind =] lemma squareFreeFourSigma_two :
    squareFreeFourSigma 2 = Equiv.swap 0 1 := rfl

@[simp, grind =] lemma squareFreeFourSigma_three :
    squareFreeFourSigma 3 = Equiv.swap 0 1 := rfl

/-- Explicit four-element non-permutation square-free cycle set on `Fin 4` with left
multiplications $\sigma_0 = \sigma_1 = (2\; 3)$ and $\sigma_2 = \sigma_3 = (0\; 1)$. -/
@[expose, instance_reducible] def squareFreeFour : CycleSet (Fin 4) where
  sigma := squareFreeFourSigma
  cycle_eq := by decide

/-- Definitional equality for `PaperLib.YangBaxter.CycleSet.squareFreeFour`. -/
lemma squareFreeFour_def :
    squareFreeFour.sigma = squareFreeFourSigma := rfl

@[simp, grind =] lemma squareFreeFour_sigma_eq (x : Fin 4) :
    @sigma (Fin 4) squareFreeFour x = squareFreeFourSigma x := rfl

/-- The four-element cycle set `PaperLib.YangBaxter.CycleSet.squareFreeFour` is square-free. -/
theorem isSquareFree_squareFreeFour : @IsSquareFree (Fin 4) squareFreeFour :=
  (@isSquareFree_iff (Fin 4) squareFreeFour).mpr (by decide)

/-- The four-element cycle set `PaperLib.YangBaxter.CycleSet.squareFreeFour` is
non-degenerate. -/
theorem isNondegenerate_squareFreeFour : @IsNondegenerate (Fin 4) squareFreeFour :=
  @IsSquareFree.toIsNondegenerate (Fin 4) squareFreeFour isSquareFree_squareFreeFour

/-- The four-element square-free cycle set `PaperLib.YangBaxter.CycleSet.squareFreeFour` is not a
permutation cycle set because $\sigma_0(0) = 0 \neq 1 = \sigma_2(0)$. -/
theorem not_isPermutation_squareFreeFour : ¬ @IsPermutation (Fin 4) squareFreeFour := by
  rw [@isPermutation_iff_forall_sigma_eq (Fin 4) squareFreeFour]
  intro h
  have h02 : squareFreeFourSigma 0 0 = squareFreeFourSigma 2 0 := Equiv.congr_fun (h 0 2) 0
  exact absurd h02 (by decide)

end PermutationCycleSet

end CycleSet

namespace CycleSetEquiv

private lemma isPermutation_of_equiv {X Y : Type*} [CycleSet X] [CycleSet Y]
    (e : CycleSetEquiv X Y) (h : CycleSet.IsPermutation X) : CycleSet.IsPermutation Y := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨e.toEquiv.permCongr σ, fun v ↦ Equiv.ext fun w ↦ ?_⟩
  calc
    _root_.YangBaxter.CycleSet.sigma v w =
        _root_.YangBaxter.CycleSet.sigma (e (e.symm v)) (e (e.symm w)) := by
      rw [e.apply_symm_apply, e.apply_symm_apply]
    _ = e (_root_.YangBaxter.CycleSet.sigma (e.symm v) (e.symm w)) := (e.map_sigma _ _).symm
    _ = e (σ (e.symm w)) := by rw [hσ (e.symm v)]
    _ = (e.toEquiv.permCongr σ) w := rfl

/-- Being a permutation cycle set is invariant under cycle set equivalences. -/
theorem isPermutation_iff {X Y : Type*} [CycleSet X] [CycleSet Y] (e : CycleSetEquiv X Y) :
    CycleSet.IsPermutation X ↔ CycleSet.IsPermutation Y :=
  ⟨isPermutation_of_equiv e, isPermutation_of_equiv e.symm⟩

end CycleSetEquiv

namespace CycleSet

open _root_.YangBaxter.CycleSet

/-! ### Bijection Transport of Cycle Set Structures -/

section MapEquiv

variable {X Y Z : Type*} [CycleSet X]

/-- Conjugation transport of a cycle set structure on $X$ along an equivalence $e : X \simeq Y$,
with left multiplications $y_1 \star y_2 = e(\sigma_{e^{-1}(y_1)}(e^{-1}(y_2)))$. -/
@[expose, instance_reducible] def mapEquiv (e : X ≃ Y) : CycleSet Y where
  sigma y := e.permCongr (sigma (e.symm y))
  cycle_eq y₁ y₂ y₃ := by
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rw [cycle_eq]

/-- Definitional equality for `PaperLib.YangBaxter.CycleSet.mapEquiv`. -/
lemma mapEquiv_def (e : X ≃ Y) :
    (mapEquiv e).sigma = fun y ↦ e.permCongr (sigma (e.symm y)) := rfl

@[simp] lemma mapEquiv_sigma_apply (e : X ≃ Y) (y₁ y₂ : Y) :
    @sigma Y (mapEquiv e) y₁ y₂ = e (sigma (e.symm y₁) (e.symm y₂)) := rfl

@[simp] lemma mapEquiv_sigma_symm_apply (e : X ≃ Y) (y₁ y₂ : Y) :
    (@sigma Y (mapEquiv e) y₁).symm y₂ = e ((sigma (e.symm y₁)).symm (e.symm y₂)) := rfl

/-- Canonical cycle set isomorphism $X \simeq (Y, \mathrm{mapEquiv}(e))$ with underlying bijection
$e$. -/
@[expose] def equivMapEquiv (e : X ≃ Y) : @CycleSetEquiv X Y _ (mapEquiv e) :=
  let _ : CycleSet Y := mapEquiv e
  { toEquiv := e
    map_sigma' x₁ x₂ := by
      rw [mapEquiv_sigma_apply, Equiv.toFun_as_coe, e.symm_apply_apply, e.symm_apply_apply] }

/-- Definitional equality for `PaperLib.YangBaxter.CycleSet.equivMapEquiv`. -/
lemma equivMapEquiv_def (e : X ≃ Y) :
    (@_root_.YangBaxter.CycleSetEquiv.toEquiv X Y _ (mapEquiv e) (equivMapEquiv e)) = e := rfl

@[simp] lemma equivMapEquiv_apply (e : X ≃ Y) (x : X) :
    equivMapEquiv e x = e x := rfl

@[simp] lemma equivMapEquiv_toEquiv (e : X ≃ Y) :
    (@_root_.YangBaxter.CycleSetEquiv.toEquiv X Y _ (mapEquiv e) (equivMapEquiv e)) = e := rfl

@[simp] lemma equivMapEquiv_symm_apply (e : X ≃ Y) (y : Y) :
    (@_root_.YangBaxter.CycleSetEquiv.symm X Y _ (mapEquiv e) (equivMapEquiv e)) y =
      e.symm y := rfl

/-- Non-degeneracy is preserved by `PaperLib.YangBaxter.CycleSet.mapEquiv`. -/
theorem isNondegenerate_mapEquiv [IsNondegenerate X] (e : X ≃ Y) :
    @IsNondegenerate Y (mapEquiv e) :=
  (@_root_.YangBaxter.CycleSetEquiv.isNondegenerate_iff X Y _ (mapEquiv e)
    (equivMapEquiv e)).mp ‹_›

/-- Equivalence of non-degeneracy across `PaperLib.YangBaxter.CycleSet.mapEquiv`. -/
theorem isNondegenerate_mapEquiv_iff (e : X ≃ Y) :
    @IsNondegenerate Y (mapEquiv e) ↔ IsNondegenerate X :=
  (@_root_.YangBaxter.CycleSetEquiv.isNondegenerate_iff X Y _ (mapEquiv e)
    (equivMapEquiv e)).symm

/-- Transporting a cycle set along `Equiv.refl` recovers the original cycle set. -/
@[simp, grind =] theorem mapEquiv_refl : mapEquiv (Equiv.refl X) = ‹CycleSet X› :=
  _root_.YangBaxter.CycleSet.ext fun _ _ ↦ rfl

/-- Transporting sequentially along $e_1 : X \simeq Y$ and $e_2 : Y \simeq Z$ equals transporting
along $e_1.\mathrm{trans}\; e_2$. -/
theorem mapEquiv_trans (e₁ : X ≃ Y) (e₂ : Y ≃ Z) :
    @mapEquiv Y Z (mapEquiv e₁) e₂ = mapEquiv (e₁.trans e₂) :=
  _root_.YangBaxter.CycleSet.ext fun _ _ ↦ rfl

/-- Classification of transported cycle set structures: a cycle set structure `cY` on $Y$ admits a
cycle set isomorphism from $X$ with underlying bijection $e : X \simeq Y$ if and only if
`cY = mapEquiv e`. -/
theorem exists_cycleSetEquiv_toEquiv_eq_iff (cY : CycleSet Y) (e : X ≃ Y) :
    (∃ f : @CycleSetEquiv X Y _ cY, f.toEquiv = e) ↔ cY = mapEquiv e := by
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun h ↦ h ▸ ⟨equivMapEquiv e, rfl⟩⟩
  let _ : CycleSet Y := cY
  refine _root_.YangBaxter.CycleSet.ext fun y₁ y₂ ↦ ?_
  rw [mapEquiv_sigma_apply, ← hf]
  calc
    sigma y₁ y₂ = sigma (f (f.symm y₁)) (f (f.symm y₂)) := by
      rw [f.apply_symm_apply, f.apply_symm_apply]
    _ = f (sigma (f.symm y₁) (f.symm y₂)) := (f.map_sigma _ _).symm
    _ = f.toEquiv (sigma (f.toEquiv.symm y₁) (f.toEquiv.symm y₂)) := rfl

end MapEquiv

end CycleSet

namespace CycleSetEquiv

open _root_.YangBaxter.CycleSetEquiv

/-- Every cycle set equivalence $f : X \simeq Y$ identifies the target cycle set structure with
`PaperLib.YangBaxter.CycleSet.mapEquiv f.toEquiv`. -/
theorem eq_mapEquiv {X Y : Type*} [CycleSet X] [cY : CycleSet Y] (f : CycleSetEquiv X Y) :
    cY = CycleSet.mapEquiv f.toEquiv :=
  (CycleSet.exists_cycleSetEquiv_toEquiv_eq_iff cY f.toEquiv).mp ⟨f, rfl⟩

/-! ### Automorphism Group Structure on `CycleSetEquiv X X` -/

section AutGroup

variable {X : Type*} [CycleSet X]

/-- Identity automorphism `1 = CycleSetEquiv.refl X` on `CycleSetEquiv X X`. -/
instance instOne : One (CycleSetEquiv X X) where
  one := _root_.YangBaxter.CycleSetEquiv.refl X

/-- Composition multiplication `(e₁ * e₂) x = e₁ (e₂ x)` (`e₂.trans e₁`) on
`CycleSetEquiv X X`. -/
instance instMul : Mul (CycleSetEquiv X X) where
  mul e₁ e₂ := e₂.trans e₁

/-- Inverse automorphism `e⁻¹ = e.symm` on `CycleSetEquiv X X`. -/
instance instInv : Inv (CycleSetEquiv X X) where
  inv := _root_.YangBaxter.CycleSetEquiv.symm

/-- Division `e₁ / e₂ = e₁ * e₂⁻¹` on `CycleSetEquiv X X`. -/
instance instDiv : Div (CycleSetEquiv X X) where
  div e₁ e₂ := e₁ * e₂⁻¹

/-- Natural number powers on `CycleSetEquiv X X`. -/
instance instNatPow : Pow (CycleSetEquiv X X) ℕ where
  pow e n := npowRec n e

/-- Integer powers on `CycleSetEquiv X X`. -/
instance instIntPow : Pow (CycleSetEquiv X X) ℤ where
  pow e n := zpowRec npowRec n e

/-- Group structure on `CycleSetEquiv X X` under composition `(e₁ * e₂) x = e₁ (e₂ x)`. -/
instance instGroup : Group (CycleSetEquiv X X) where
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  npow n e := e ^ n
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  zpow n e := e ^ n
  zpow_zero' _ := rfl
  zpow_succ' _ _ := rfl
  zpow_neg' _ _ := rfl
  div_eq_mul_inv _ _ := rfl
  inv_mul_cancel e := ext e.symm_apply_apply

/-- Inhabited instance on `CycleSetEquiv X X` via the identity automorphism. -/
instance instInhabited : Inhabited (CycleSetEquiv X X) := ⟨1⟩

lemma one_def : (1 : CycleSetEquiv X X) = _root_.YangBaxter.CycleSetEquiv.refl X := rfl

lemma mul_def (e₁ e₂ : CycleSetEquiv X X) : e₁ * e₂ = e₂.trans e₁ := rfl

lemma inv_def (e : CycleSetEquiv X X) : e⁻¹ = e.symm := rfl

@[simp, grind =] lemma one_apply (x : X) : (1 : CycleSetEquiv X X) x = x := rfl

@[simp, grind =] lemma mul_apply (e₁ e₂ : CycleSetEquiv X X) (x : X) :
    (e₁ * e₂) x = e₁ (e₂ x) := rfl

@[simp, grind =] lemma inv_apply (e : CycleSetEquiv X X) (x : X) : e⁻¹ x = e.symm x := rfl

@[simp, grind =] lemma div_apply (e₁ e₂ : CycleSetEquiv X X) (x : X) :
    (e₁ / e₂) x = e₁ (e₂.symm x) := rfl

@[simp, grind =] lemma toEquiv_one : (1 : CycleSetEquiv X X).toEquiv = 1 := rfl

@[simp, grind =] lemma toEquiv_mul (e₁ e₂ : CycleSetEquiv X X) :
    (e₁ * e₂).toEquiv = e₁.toEquiv * e₂.toEquiv := rfl

@[simp, grind =] lemma toEquiv_inv (e : CycleSetEquiv X X) :
    e⁻¹.toEquiv = e.toEquiv⁻¹ := rfl

/-- Canonical faithful `MulAction` of `CycleSetEquiv X X` on $X$ by evaluation. -/
instance instMulAction : MulAction (CycleSetEquiv X X) X where
  smul e x := e x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[grind =] lemma smul_def (e : CycleSetEquiv X X) (x : X) : e • x = e x := rfl

end AutGroup

end CycleSetEquiv

/-- The automorphism group $\mathrm{Aut}(X, \cdot)$ of a cycle set $X$. -/
abbrev CycleSetAut (X : Type*) [CycleSet X] := CycleSetEquiv X X

namespace CycleSetAut

section PermEmbedding

variable {X : Type*} [CycleSet X]

variable (X) in
/-- Forgetful group homomorphism $\mathrm{Aut}(X, \cdot) \to \mathrm{Sym}(X)$. -/
@[expose] def toPermMonoidHom : CycleSetAut X →* Equiv.Perm X where
  toFun := _root_.YangBaxter.CycleSetEquiv.toEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Definitional equality for `PaperLib.YangBaxter.CycleSetAut.toPermMonoidHom`. -/
lemma toPermMonoidHom_def :
    (toPermMonoidHom X : CycleSetAut X → Equiv.Perm X) =
      _root_.YangBaxter.CycleSetEquiv.toEquiv := rfl

@[simp, grind =] lemma toPermMonoidHom_apply (e : CycleSetAut X) :
    toPermMonoidHom X e = e.toEquiv := rfl

/-- Injectivity of `PaperLib.YangBaxter.CycleSetAut.toPermMonoidHom`. -/
theorem toPermMonoidHom_injective : Function.Injective (toPermMonoidHom X) :=
  fun _ _ h ↦ _root_.YangBaxter.CycleSetEquiv.ext (Equiv.congr_fun h)

end PermEmbedding

end CycleSetAut

namespace CycleSet

open _root_.YangBaxter.CycleSet

section AutPerm

variable {X : Type*} [CycleSet X]

variable (X) in
/-- Predicate that a permutation $\alpha \in \mathrm{Sym}(X)$ is an automorphism of the cycle set
$X$, i.e., $\alpha(\sigma_x(y)) = \sigma_{\alpha(x)}(\alpha(y))$ for all $x, y \in X$. -/
@[expose] def IsAutPerm (α : Equiv.Perm X) : Prop :=
  ∀ x y : X, α (sigma x y) = sigma (α x) (α y)

variable (X) in
/-- Definitional equality for `PaperLib.YangBaxter.CycleSet.IsAutPerm`. -/
lemma isAutPerm_def (α : Equiv.Perm X) :
    IsAutPerm X α = ∀ x y : X, α (sigma x y) = sigma (α x) (α y) := rfl

@[grind =] lemma isAutPerm_iff {α : Equiv.Perm X} :
    IsAutPerm X α ↔ ∀ x y : X, α (sigma x y) = sigma (α x) (α y) := Iff.rfl

/-- Conjugation criterion: $\alpha \in \mathrm{Sym}(X)$ is a cycle set automorphism iff
$\alpha \circ \sigma_x = \sigma_{\alpha(x)} \circ \alpha$ in $\mathrm{Sym}(X)$ for all $x \in X$. -/
theorem isAutPerm_iff_mul_eq {α : Equiv.Perm X} :
    IsAutPerm X α ↔ ∀ x : X, α * sigma x = sigma (α x) * α := by
  simp only [isAutPerm_iff, Equiv.ext_iff, Equiv.Perm.mul_apply]

/-- Transporting a cycle set $X$ along $\alpha \in \mathrm{Sym}(X)$ fixes the cycle set structure
iff $\alpha$ satisfies `IsAutPerm X α`. -/
theorem mapEquiv_eq_self_iff (α : Equiv.Perm X) :
    mapEquiv α = ‹CycleSet X› ↔ IsAutPerm X α := by
  refine ⟨fun hm x y ↦ ?_, fun h ↦ _root_.YangBaxter.CycleSet.ext fun u v ↦ ?_⟩
  · have hxy := congr_arg (fun cs : CycleSet X ↦ @sigma X cs (α x) (α y)) hm
    simpa only [mapEquiv_sigma_apply, Equiv.symm_apply_apply] using hxy
  · rw [mapEquiv_sigma_apply, h (α.symm u) (α.symm v), α.apply_symm_apply, α.apply_symm_apply]

end AutPerm

end CycleSet

namespace CycleSetAut

/-- Package a permutation $\alpha \in \mathrm{Sym}(X)$ satisfying
`PaperLib.YangBaxter.CycleSet.IsAutPerm X α` as an element of `CycleSetAut X`. -/
@[expose] def ofIsAutPerm {X : Type*} [CycleSet X] {α : Equiv.Perm X}
    (h : CycleSet.IsAutPerm X α) : CycleSetAut X where
  toEquiv := α
  map_sigma' := h

/-- Definitional equality for `PaperLib.YangBaxter.CycleSetAut.ofIsAutPerm`. -/
lemma ofIsAutPerm_def {X : Type*} [CycleSet X] {α : Equiv.Perm X} (h : CycleSet.IsAutPerm X α) :
    (ofIsAutPerm h).toEquiv = α := rfl

@[simp, grind =] lemma ofIsAutPerm_apply {X : Type*} [CycleSet X] {α : Equiv.Perm X}
    (h : CycleSet.IsAutPerm X α) (x : X) : ofIsAutPerm h x = α x := rfl

@[simp, grind =] lemma toEquiv_ofIsAutPerm {X : Type*} [CycleSet X] {α : Equiv.Perm X}
    (h : CycleSet.IsAutPerm X α) : (ofIsAutPerm h).toEquiv = α := rfl

end CycleSetAut

namespace CycleSet

open _root_.YangBaxter.CycleSet

section CentralizerIso

/-- On `ofPerm σ`, a permutation $\alpha \in \mathrm{Sym}(X)$ satisfies `IsAutPerm` if and only if
$\alpha$ lies in the centralizer of $\{\sigma\}$ in $\mathrm{Sym}(X)$ (for arbitrary, possibly
empty, $X$). -/
theorem isAutPerm_ofPerm_iff {X : Type*} (σ α : Equiv.Perm X) :
    @IsAutPerm X (ofPerm σ) α ↔ α ∈ Subgroup.centralizer ({σ} : Set (Equiv.Perm X)) := by
  rw [Subgroup.mem_centralizer_singleton_iff]
  exact ⟨fun h ↦ Equiv.ext fun y ↦ h y y, fun h _ y ↦ Equiv.congr_fun h y⟩

/-- Canonical group isomorphism $\mathrm{Aut}(X, \cdot_\sigma) \simeq
\mathcal{Z}_{\mathrm{Sym}(X)}(\sigma)$ identifying the automorphism group of the permutation cycle
set `ofPerm σ` with the centralizer of $\sigma$ in $\mathrm{Sym}(X)$ (unconditionally for all
types $X$). -/
@[expose] def ofPermAutMulEquivCentralizer {X : Type*} (σ : Equiv.Perm X) :
    @CycleSetAut X (ofPerm σ) ≃* Subgroup.centralizer ({σ} : Set (Equiv.Perm X)) :=
  let _ : CycleSet X := ofPerm σ
  { toFun e := ⟨e.toEquiv, (isAutPerm_ofPerm_iff σ e.toEquiv).mp e.map_sigma'⟩
    invFun α := CycleSetAut.ofIsAutPerm ((isAutPerm_ofPerm_iff σ α.val).mpr α.property)
    left_inv _ := _root_.YangBaxter.CycleSetEquiv.ext fun _ ↦ rfl
    right_inv _ := Subtype.ext (Equiv.ext fun _ ↦ rfl)
    map_mul' _ _ := Subtype.ext (Equiv.ext fun _ ↦ rfl) }

/-- Definitional equality for `PaperLib.YangBaxter.CycleSet.ofPermAutMulEquivCentralizer`. -/
lemma ofPermAutMulEquivCentralizer_def {X : Type*} (σ : Equiv.Perm X)
    (e : @CycleSetAut X (ofPerm σ)) :
    (ofPermAutMulEquivCentralizer σ e : Equiv.Perm X) =
      @_root_.YangBaxter.CycleSetEquiv.toEquiv X X (ofPerm σ) (ofPerm σ) e := rfl

@[simp] lemma coe_ofPermAutMulEquivCentralizer_apply {X : Type*} (σ : Equiv.Perm X)
    (e : @CycleSetAut X (ofPerm σ)) :
    (ofPermAutMulEquivCentralizer σ e : Equiv.Perm X) =
      @_root_.YangBaxter.CycleSetEquiv.toEquiv X X (ofPerm σ) (ofPerm σ) e := rfl

@[simp] lemma ofPermAutMulEquivCentralizer_symm_apply {X : Type*} (σ : Equiv.Perm X)
    (α : Subgroup.centralizer ({σ} : Set (Equiv.Perm X))) (x : X) :
    (ofPermAutMulEquivCentralizer σ).symm α x = (α : Equiv.Perm X) x := rfl

end CentralizerIso

/-! ### Direct Products and Indecomposability Projections -/

section Prod

variable {X Y : Type*} [CycleSet X] [CycleSet Y]

/-- Direct product cycle set structure on $X \times Y$ with coordinatewise left multiplications
$(x_1, y_1) \cdot (x_2, y_2) = (x_1 \cdot x_2, y_1 \cdot y_2)$. -/
instance instCycleSetProd : CycleSet (X × Y) where
  sigma p := Equiv.prodCongr (sigma p.1) (sigma p.2)
  cycle_eq p q r := Prod.ext (cycle_eq p.1 q.1 r.1) (cycle_eq p.2 q.2 r.2)

@[simp, grind =] lemma prod_sigma_apply (p q : X × Y) :
    sigma p q = (sigma p.1 q.1, sigma p.2 q.2) := rfl

@[simp, grind =] lemma prod_sigma_symm_apply (p q : X × Y) :
    (sigma p).symm q = ((sigma p.1).symm q.1, (sigma p.2).symm q.2) := rfl

/-- Functional decomposition of `sqMap (X × Y)` as `Prod.map (sqMap X) (sqMap Y)`. -/
@[simp, grind =] lemma sqMap_prod : sqMap (X × Y) = Prod.map (sqMap X) (sqMap Y) := rfl

/-- Coordinatewise formula for `sqMap (X × Y)` on a pair $p \in X \times Y$. -/
@[grind =] lemma prod_sqMap_apply (p : X × Y) :
    sqMap (X × Y) p = (sqMap X p.1, sqMap Y p.2) := rfl

/-- The direct product of non-degenerate cycle sets is non-degenerate. -/
instance instIsNondegenerateProd [IsNondegenerate X] [IsNondegenerate Y] :
    IsNondegenerate (X × Y) where
  bijective_sqMap := IsNondegenerate.bijective_sqMap.prodMap IsNondegenerate.bijective_sqMap

/-- The direct product of square-free cycle sets is square-free. -/
instance instIsSquareFreeProd [IsSquareFree X] [IsSquareFree Y] : IsSquareFree (X × Y) where
  sqMap_eq p := Prod.ext (IsSquareFree.sqMap_eq p.1) (IsSquareFree.sqMap_eq p.2)

variable (X Y) in
/-- First coordinate projection homomorphism $X \times Y \to X$. -/
@[expose] def fstHom : CycleSetHom (X × Y) X where
  toFun := Prod.fst
  map_sigma' _ _ := rfl

/-- Definitional equality for `PaperLib.YangBaxter.CycleSet.fstHom`. -/
lemma fstHom_def : (fstHom X Y : X × Y → X) = Prod.fst := rfl

@[simp, grind =] lemma fstHom_apply (p : X × Y) : fstHom X Y p = p.1 := rfl

variable (X Y) in
/-- Second coordinate projection homomorphism $X \times Y \to Y$. -/
@[expose] def sndHom : CycleSetHom (X × Y) Y where
  toFun := Prod.snd
  map_sigma' _ _ := rfl

/-- Definitional equality for `PaperLib.YangBaxter.CycleSet.sndHom`. -/
lemma sndHom_def : (sndHom X Y : X × Y → Y) = Prod.snd := rfl

@[simp, grind =] lemma sndHom_apply (p : X × Y) : sndHom X Y p = p.2 := rfl

/-- If a product cycle set $X \times Y$ is indecomposable, then its left factor $X$ is
indecomposable. -/
theorem IsIndecomposable.of_prod_left (h : _root_.YangBaxter.CycleSet.IsIndecomposable (X × Y)) :
    _root_.YangBaxter.CycleSet.IsIndecomposable X :=
  have : Nonempty Y := h.1.map Prod.snd
  h.of_surjective (fstHom X Y) Prod.fst_surjective

/-- If a product cycle set $X \times Y$ is indecomposable, then its right factor $Y$ is
indecomposable. -/
theorem IsIndecomposable.of_prod_right (h : _root_.YangBaxter.CycleSet.IsIndecomposable (X × Y)) :
    _root_.YangBaxter.CycleSet.IsIndecomposable Y :=
  have : Nonempty X := h.1.map Prod.fst
  h.of_surjective (sndHom X Y) Prod.snd_surjective

end Prod

end CycleSet

namespace CycleSetEquiv

/-- Product of two cycle set equivalences $e_1 : X_1 \simeq Y_1$ and $e_2 : X_2 \simeq Y_2$. -/
@[expose] def prodCongr {X₁ Y₁ X₂ Y₂ : Type*} [CycleSet X₁] [CycleSet Y₁] [CycleSet X₂]
    [CycleSet Y₂] (e₁ : CycleSetEquiv X₁ Y₁) (e₂ : CycleSetEquiv X₂ Y₂) :
    CycleSetEquiv (X₁ × X₂) (Y₁ × Y₂) where
  toEquiv := e₁.toEquiv.prodCongr e₂.toEquiv
  map_sigma' p q := Prod.ext (e₁.map_sigma p.1 q.1) (e₂.map_sigma p.2 q.2)

/-- Definitional equality for `PaperLib.YangBaxter.CycleSetEquiv.prodCongr`. -/
lemma prodCongr_def {X₁ Y₁ X₂ Y₂ : Type*} [CycleSet X₁] [CycleSet Y₁] [CycleSet X₂] [CycleSet Y₂]
    (e₁ : CycleSetEquiv X₁ Y₁) (e₂ : CycleSetEquiv X₂ Y₂) :
    (prodCongr e₁ e₂).toEquiv = e₁.toEquiv.prodCongr e₂.toEquiv := rfl

@[simp, grind =] lemma prodCongr_apply {X₁ Y₁ X₂ Y₂ : Type*}
    [CycleSet X₁] [CycleSet Y₁] [CycleSet X₂] [CycleSet Y₂]
    (e₁ : CycleSetEquiv X₁ Y₁) (e₂ : CycleSetEquiv X₂ Y₂) (p : X₁ × X₂) :
    prodCongr e₁ e₂ p = (e₁ p.1, e₂ p.2) := rfl

@[simp, grind =] lemma prodCongr_symm_apply {X₁ Y₁ X₂ Y₂ : Type*}
    [CycleSet X₁] [CycleSet Y₁] [CycleSet X₂] [CycleSet Y₂]
    (e₁ : CycleSetEquiv X₁ Y₁) (e₂ : CycleSetEquiv X₂ Y₂) (p : Y₁ × Y₂) :
    (prodCongr e₁ e₂).symm p = (e₁.symm p.1, e₂.symm p.2) := rfl

end CycleSetEquiv

namespace CycleSet

open _root_.YangBaxter.CycleSet

section ZModProdCounterexample

private lemma addRight_one_zpow_apply {n : ℕ} (k : ℤ) (a : ZMod n) :
    ((Equiv.addRight (1 : ZMod n)) ^ k) a = a + (k : ZMod n) := by
  induction k using Int.induction_on generalizing a with
  | zero => simp
  | succ m ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih, Equiv.coe_addRight, Int.cast_add, Int.cast_one,
      add_assoc, add_comm (1 : ZMod n)]
  | pred m ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, Equiv.Perm.inv_def]
    change a + -1 + (-m : ℤ) = a + ((-(m : ℤ) - 1 : ℤ) : ZMod n)
    rw [Int.cast_sub, Int.cast_one, sub_eq_add_neg, add_assoc, add_comm (-1 : ZMod n)]

/-- For every $n \in \mathbb{N}$ (including $n = 0$, where `ZMod 0 = ℤ`), the cyclic shift cycle
set `YangBaxter.CycleSet.zmod n` on $\mathbb{Z}/n\mathbb{Z}$ is indecomposable. -/
theorem isIndecomposable_zmod (n : ℕ) : @IsIndecomposable (ZMod n) (zmod n) := by
  let _ : CycleSet (ZMod n) := zmod n
  refine ⟨⟨0⟩, ⟨fun a b ↦ ?_⟩⟩
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (b - a)
  refine ⟨⟨sigma (0 : ZMod n), sigma_mem_permGroup 0⟩ ^ k, ?_⟩
  change ((Equiv.addRight (1 : ZMod n)) ^ k) a = b
  rw [addRight_one_zpow_apply, hk, add_sub_cancel]

/-- The cyclic shift cycle set `zmod 3` on $\mathbb{Z}/3\mathbb{Z}$ is indecomposable. -/
theorem isIndecomposable_zmod_three : @IsIndecomposable (ZMod 3) (zmod 3) :=
  isIndecomposable_zmod 3

/-- Counterexample to the converse of `IsIndecomposable.of_prod_left` and
`IsIndecomposable.of_prod_right`: although `(ZMod 3, zmod 3)` is indecomposable, the direct product
`(ZMod 3, zmod 3) × (ZMod 3, zmod 3)` is not indecomposable because $p_1 - p_2 \in
\mathbb{Z}/3\mathbb{Z}$ is invariant under $\mathcal{G}(\mathrm{ZMod}\,3 \times
\mathrm{ZMod}\,3)$. -/
theorem not_isIndecomposable_prod_zmod_three :
    ¬ @IsIndecomposable (ZMod 3 × ZMod 3) (@instCycleSetProd _ _ (zmod 3) (zmod 3)) := by
  let _ : CycleSet (ZMod 3) := zmod 3
  intro hind
  obtain ⟨⟨g, hg⟩, hgp⟩ := hind.2.exists_smul_eq ((0 : ZMod 3), (0 : ZMod 3)) (1, 0)
  have hinv : ∀ q : ZMod 3 × ZMod 3, (g q).1 - (g q).2 = q.1 - q.2 := by
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨p, rfl⟩ q
      exact add_sub_add_right_eq_sub q.1 q.2 1
    · intro q
      rfl
    · intro g₁ g₂ _ _ ih₁ ih₂ q
      exact (ih₁ (g₂ q)).trans (ih₂ q)
    · intro g₁ _ ih q
      have hq := ih (g₁.symm q)
      rw [g₁.apply_symm_apply] at hq
      exact hq.symm
  have h01 : ((1 : ZMod 3), (0 : ZMod 3)).1 - ((1 : ZMod 3), (0 : ZMod 3)).2 = 0 - 0 := by
    rw [← hgp]
    exact hinv (0, 0)
  exact absurd h01 (by decide)

end ZModProdCounterexample

end CycleSet

/-! ### First Isomorphism Theorem for Cycle Sets -/

namespace CycleSetHom

open _root_.YangBaxter.CycleSetHom

section FirstIsomorphism

variable {X Y : Type*} [CycleSet X] [CycleSet Y]

/-- First Isomorphism Theorem for cycle sets: any surjective cycle set homomorphism $f : X \to Y$
descends to a cycle set isomorphism $X / \ker(f) \simeq Y$ sending $[x] \mapsto f(x)$. -/
@[expose] noncomputable def quotientKerEquivOfSurjective (f : CycleSetHom X Y)
    (hf : Function.Surjective f) : CycleSetEquiv (Quotient (Setoid.ker f)) Y where
  toEquiv := Setoid.quotientKerEquivOfSurjective f hf
  map_sigma' q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun x y ↦ f.map_sigma x y

/-- Definitional equality for
`PaperLib.YangBaxter.CycleSetHom.quotientKerEquivOfSurjective`. -/
lemma quotientKerEquivOfSurjective_def (f : CycleSetHom X Y) (hf : Function.Surjective f) :
    (quotientKerEquivOfSurjective f hf).toEquiv =
      Setoid.quotientKerEquivOfSurjective f hf := rfl

@[simp, grind =] lemma quotientKerEquivOfSurjective_apply (f : CycleSetHom X Y)
    (hf : Function.Surjective f) (x : X) :
    quotientKerEquivOfSurjective f hf (Quotient.mk (Setoid.ker f) x) = f x := rfl

@[simp, grind =] theorem symm_quotientKerEquivOfSurjective_apply (f : CycleSetHom X Y)
    (hf : Function.Surjective f) (x : X) :
    (quotientKerEquivOfSurjective f hf).symm (f x) = Quotient.mk (Setoid.ker f) x :=
  (quotientKerEquivOfSurjective f hf).toEquiv.symm_apply_eq.mpr rfl

/-- Factorization of a surjective cycle set homomorphism $f : X \to Y$ through
`YangBaxter.CycleSet.quotientMk (Setoid.ker f)`. -/
theorem quotientKerEquivOfSurjective_comp_quotientMk (f : CycleSetHom X Y)
    (hf : Function.Surjective f) :
    (quotientKerEquivOfSurjective f hf).toCycleSetHom.comp
      (_root_.YangBaxter.CycleSet.quotientMk (Setoid.ker f)) = f :=
  ext fun _ ↦ rfl

/-- Uniqueness of the descended map in the First Isomorphism Theorem: any map
$g : X / \ker(f) \to Y$ satisfying $g([x]) = f(x)$ for every $x \in X$ coincides with
`quotientKerEquivOfSurjective f hf`. -/
theorem quotientKerEquivOfSurjective_unique (f : CycleSetHom X Y) (hf : Function.Surjective f)
    {g : Quotient (Setoid.ker f) → Y}
    (hg : ∀ x : X, g (Quotient.mk (Setoid.ker f) x) = f x) :
    g = ⇑(quotientKerEquivOfSurjective f hf) :=
  funext fun q ↦ Quotient.inductionOn q hg

/-- Uniqueness of the descended cycle set homomorphism in the First Isomorphism Theorem: any
cycle set homomorphism $g : X / \ker(f) \to Y$ factoring $f$ through
`YangBaxter.CycleSet.quotientMk (Setoid.ker f)` equals
`(quotientKerEquivOfSurjective f hf).toCycleSetHom`. -/
theorem toCycleSetHom_quotientKerEquivOfSurjective_unique (f : CycleSetHom X Y)
    (hf : Function.Surjective f) {g : CycleSetHom (Quotient (Setoid.ker f)) Y}
    (hg : g.comp (_root_.YangBaxter.CycleSet.quotientMk (Setoid.ker f)) = f) :
    g = (quotientKerEquivOfSurjective f hf).toCycleSetHom :=
  ext (congr_fun (quotientKerEquivOfSurjective_unique f hf fun x ↦ DFunLike.congr_fun hg x))

end FirstIsomorphism

end CycleSetHom

/-! ### Transpose Cycle Sets and Irretractability -/

namespace CycleSet

open _root_.YangBaxter.CycleSet

/-- Rump's class of transpose cycle sets: cycle sets $(X, \cdot)$ whose opposite binary operation
$x \star y := y \cdot x = \sigma_y(x)$ also defines a cycle set on $X$. -/
class IsTranspose (X : Type*) [CycleSet X] : Prop where
  /-- The opposite operation $(x, y) \mapsto \sigma_y(x)$ satisfies `IsCycleSetMul`. -/
  isCycleSetMul_flip : IsCycleSetMul (fun x y : X ↦ sigma y x)

section Transpose

variable {X : Type*} [CycleSet X]

/-- Characterization of `IsTranspose X` via bijectivity of right translations $x \mapsto x \cdot y$
and the right cycle identity $(z \cdot x) \cdot (y \cdot x) = (z \cdot y) \cdot (x \cdot y)$. -/
theorem isTranspose_iff :
    IsTranspose X ↔
      (∀ y : X, Function.Bijective (fun x : X ↦ sigma x y)) ∧
        ∀ x y z : X, sigma (sigma z x) (sigma y x) = sigma (sigma z y) (sigma x y) :=
  ⟨fun h ↦ h.isCycleSetMul_flip, fun h ↦ ⟨h⟩⟩

variable (X) in
/-- The opposite (transposed) cycle set $(X, \star)$ with $x \star y = \sigma_y(x)$ associated to a
transpose cycle set $X$. -/
@[expose, instance_reducible] noncomputable def transpose [IsTranspose X] : CycleSet X :=
  ofIsCycleSetMul IsTranspose.isCycleSetMul_flip

variable (X) in
/-- Definitional equality for `PaperLib.YangBaxter.CycleSet.transpose`. -/
lemma transpose_def [IsTranspose X] :
    transpose X = ofIsCycleSetMul IsTranspose.isCycleSetMul_flip := rfl

@[simp, grind =] lemma transpose_sigma_apply [IsTranspose X] (x y : X) :
    @sigma X (transpose X) x y = sigma y x := rfl

variable (X) in
/-- The squaring map of `transpose X` coincides identically with `sqMap X`. -/
theorem transpose_sqMap_eq [IsTranspose X] :
    @sqMap X (transpose X) = sqMap X := rfl

variable (X) in
/-- If $X$ is a non-degenerate transpose cycle set, `transpose X` is non-degenerate. -/
theorem isNondegenerate_transpose [IsTranspose X] [IsNondegenerate X] :
    @IsNondegenerate X (transpose X) :=
  @IsNondegenerate.mk X (transpose X) ‹IsNondegenerate X›.bijective_sqMap

variable (X) in
/-- Equivalence of non-degeneracy between `transpose X` and $X$. -/
theorem isNondegenerate_transpose_iff [IsTranspose X] :
    @IsNondegenerate X (transpose X) ↔ IsNondegenerate X :=
  (@isNondegenerate_iff X (transpose X)).trans (@isNondegenerate_iff X _).symm

variable (X) in
/-- For any transpose cycle set $X$, `transpose X` is itself a transpose cycle set. -/
theorem isTranspose_transpose [IsTranspose X] :
    @IsTranspose X (transpose X) :=
  @IsTranspose.mk X (transpose X) (isCycleSetMul_sigma X)

variable (X) in
/-- Transposing twice recovers the original cycle set structure on $X$. -/
@[simp, grind =] theorem transpose_transpose [IsTranspose X] :
    @transpose X (transpose X) (isTranspose_transpose X) = ‹CycleSet X› :=
  _root_.YangBaxter.CycleSet.ext fun _ _ ↦ rfl

/-- Every transpose cycle set is irretractable: the map $x \mapsto \sigma_x$ is injective. -/
theorem IsTranspose.injective_sigma [IsTranspose X] :
    Function.Injective (sigma : X → Equiv.Perm X) :=
  fun x _ hxy ↦ ((isTranspose_iff.mp ‹IsTranspose X›).1 x).1 (Equiv.congr_fun hxy x)

/-- On any nontrivial carrier $X$, no permutation cycle set is a transpose cycle set. -/
theorem IsPermutation.not_isTranspose [Nontrivial X] (h : IsPermutation X) : ¬ IsTranspose X := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  obtain ⟨σ, hσ⟩ := h
  exact fun ht ↦ hab (@IsTranspose.injective_sigma X _ ht a b ((hσ a).trans (hσ b).symm))

end Transpose

/-- Direct products of transpose cycle sets are transpose cycle sets. -/
instance instIsTransposeProd {X Y : Type*} [CycleSet X] [CycleSet Y]
    [IsTranspose X] [IsTranspose Y] : IsTranspose (X × Y) := by
  rw [isTranspose_iff]
  refine ⟨fun q ↦ ((isTranspose_iff.mp ‹IsTranspose X›).1 q.1).prodMap
      ((isTranspose_iff.mp ‹IsTranspose Y›).1 q.2),
    fun p q r ↦ Prod.ext ((isTranspose_iff.mp ‹IsTranspose X›).2 p.1 q.1 r.1)
      ((isTranspose_iff.mp ‹IsTranspose Y›).2 p.2 q.2 r.2)⟩

end CycleSet

namespace CycleSetEquiv

private lemma isTranspose_of_equiv {X Y : Type*} [CycleSet X] [CycleSet Y]
    (e : CycleSetEquiv X Y) (hX : CycleSet.IsTranspose X) : CycleSet.IsTranspose Y := by
  rw [CycleSet.isTranspose_iff] at hX ⊢
  refine ⟨fun y ↦ ?_, fun y₁ y₂ y₃ ↦ ?_⟩
  · have hcomp : (fun y' : Y ↦ _root_.YangBaxter.CycleSet.sigma y' y) =
        ⇑e ∘ (fun x : X ↦ _root_.YangBaxter.CycleSet.sigma x (e.symm y)) ∘ ⇑e.symm :=
      funext fun y' ↦ by
        simp only [Function.comp_apply, e.map_sigma, e.apply_symm_apply]
    rw [hcomp]
    exact (EquivLike.bijective e).comp
      ((hX.1 (e.symm y)).comp (EquivLike.bijective e.symm))
  · rw [← e.apply_symm_apply y₁, ← e.apply_symm_apply y₂, ← e.apply_symm_apply y₃]
    simp only [← e.map_sigma, hX.2]

/-- Being a transpose cycle set is invariant under cycle set equivalences. -/
theorem isTranspose_iff {X Y : Type*} [CycleSet X] [CycleSet Y] (e : CycleSetEquiv X Y) :
    CycleSet.IsTranspose X ↔ CycleSet.IsTranspose Y :=
  ⟨isTranspose_of_equiv e, isTranspose_of_equiv e.symm⟩

end CycleSetEquiv

namespace CycleSet

open _root_.YangBaxter.CycleSet

/-! ### Explicit Four-Element Transpose Model and Separation Witnesses -/

section Witnesses

/-- Explicit $4 \times 4$ multiplication matrix on `Fin 4` defining Rump's four-element
non-degenerate transpose cycle set, with rows $(1\; 3)$, $(0\; 1\; 2\; 3)$, $(0\; 3\; 2\; 1)$, and
$(0\; 2)$. -/
@[expose] def rumpTransposeFourMatrix : Matrix (Fin 4) (Fin 4) (Fin 4) :=
  Matrix.of ![![0, 3, 2, 1], ![1, 2, 3, 0], ![3, 0, 1, 2], ![2, 1, 0, 3]]

/-- Definitional equality for `PaperLib.YangBaxter.CycleSet.rumpTransposeFourMatrix`. -/
lemma rumpTransposeFourMatrix_def :
    rumpTransposeFourMatrix =
      Matrix.of ![![0, 3, 2, 1], ![1, 2, 3, 0], ![3, 0, 1, 2], ![2, 1, 0, 3]] := rfl

/-- Rump's explicit four-element non-degenerate transpose cycle set on `Fin 4` with multiplication
table `PaperLib.YangBaxter.CycleSet.rumpTransposeFourMatrix`, i.e., $x \cdot y = M_{x, y}$. -/
@[expose, instance_reducible] def rumpTransposeFour : CycleSet (Fin 4) where
  sigma x :=
    { toFun := rumpTransposeFourMatrix x
      invFun := rumpTransposeFourMatrix (![0, 2, 1, 3] x)
      left_inv := (by decide : ∀ a y : Fin 4,
        rumpTransposeFourMatrix (![0, 2, 1, 3] a) (rumpTransposeFourMatrix a y) = y) x
      right_inv := (by decide : ∀ a y : Fin 4,
        rumpTransposeFourMatrix a (rumpTransposeFourMatrix (![0, 2, 1, 3] a) y) = y) x }
  cycle_eq := (by decide : ∀ x y z : Fin 4,
    rumpTransposeFourMatrix (rumpTransposeFourMatrix x y) (rumpTransposeFourMatrix x z) =
      rumpTransposeFourMatrix (rumpTransposeFourMatrix y x) (rumpTransposeFourMatrix y z))

/-- Definitional equality for left multiplication in
`PaperLib.YangBaxter.CycleSet.rumpTransposeFour`. -/
lemma rumpTransposeFour_def (x y : Fin 4) :
    @sigma (Fin 4) rumpTransposeFour x y = rumpTransposeFourMatrix x y := rfl

@[simp, grind =] lemma rumpTransposeFour_sigma_apply (x y : Fin 4) :
    @sigma (Fin 4) rumpTransposeFour x y = rumpTransposeFourMatrix x y := rfl

@[simp, grind =] lemma rumpTransposeFour_sigma_symm_apply (x y : Fin 4) :
    (@sigma (Fin 4) rumpTransposeFour x).symm y = rumpTransposeFourMatrix (![0, 2, 1, 3] x) y :=
  rfl

/-- Rump's four-element transpose cycle set `PaperLib.YangBaxter.CycleSet.rumpTransposeFour` is
non-degenerate (its diagonal squaring map is the transposition $(1\; 2)$). -/
theorem isNondegenerate_rumpTransposeFour :
    @IsNondegenerate (Fin 4) rumpTransposeFour := by
  let _ : CycleSet (Fin 4) := rumpTransposeFour
  exact isNondegenerate_iff_injective.mpr (by decide)

/-- Rump's four-element cycle set `PaperLib.YangBaxter.CycleSet.rumpTransposeFour` is a transpose
cycle set. -/
theorem isTranspose_rumpTransposeFour :
    @IsTranspose (Fin 4) rumpTransposeFour := by
  let _ : CycleSet (Fin 4) := rumpTransposeFour
  rw [isTranspose_iff]
  refine ⟨fun y ↦ Finite.injective_iff_bijective.mp fun ⦃x₁ x₂⦄ h ↦
      (by decide : ∀ b a₁ a₂ : Fin 4,
        rumpTransposeFourMatrix a₁ b = rumpTransposeFourMatrix a₂ b → a₁ = a₂) y x₁ x₂ h,
    (by decide : ∀ x y z : Fin 4,
      rumpTransposeFourMatrix (rumpTransposeFourMatrix z x) (rumpTransposeFourMatrix y x) =
        rumpTransposeFourMatrix (rumpTransposeFourMatrix z y) (rumpTransposeFourMatrix x y))⟩

/-- Positive witness for `PaperLib.YangBaxter.CycleSet.IsSquareFree` on a nontrivial carrier. -/
theorem exists_nontrivial_isSquareFree :
    ∃ (Y : Type) (inst : CycleSet Y), Nontrivial Y ∧ @IsSquareFree Y inst :=
  ⟨ZMod 2, trivial (ZMod 2), inferInstance, isSquareFree_trivial (ZMod 2)⟩

/-- Negative witness for `PaperLib.YangBaxter.CycleSet.IsSquareFree` on a nontrivial carrier. -/
theorem exists_nontrivial_not_isSquareFree :
    ∃ (Y : Type) (inst : CycleSet Y), Nontrivial Y ∧ ¬ @IsSquareFree Y inst :=
  ⟨ZMod 2, zmod 2, inferInstance, fun h ↦ absurd (@h.sqMap_eq 0) (by decide)⟩

/-- Separating witness: there exists a nontrivial square-free cycle set that is not a permutation
cycle set (`Fin 4` equipped with `PaperLib.YangBaxter.CycleSet.squareFreeFour`). -/
theorem exists_nontrivial_isSquareFree_and_not_isPermutation :
    ∃ (Y : Type) (inst : CycleSet Y),
      Nontrivial Y ∧ @IsSquareFree Y inst ∧ ¬ @IsPermutation Y inst :=
  ⟨Fin 4, squareFreeFour, inferInstance, isSquareFree_squareFreeFour,
    not_isPermutation_squareFreeFour⟩

/-- Positive witness for `PaperLib.YangBaxter.CycleSet.IsPermutation` on a nontrivial carrier. -/
theorem exists_nontrivial_isPermutation :
    ∃ (Y : Type) (inst : CycleSet Y), Nontrivial Y ∧ @IsPermutation Y inst :=
  ⟨ZMod 2, zmod 2, inferInstance, ⟨Equiv.addRight 1, fun _ ↦ rfl⟩⟩

/-- Negative witness for `PaperLib.YangBaxter.CycleSet.IsPermutation` on a nontrivial carrier. -/
theorem exists_nontrivial_not_isPermutation :
    ∃ (Y : Type) (inst : CycleSet Y), Nontrivial Y ∧ ¬ @IsPermutation Y inst :=
  ⟨Fin 4, rumpFour, inferInstance,
    fun ⟨_, hσ⟩ ↦ rumpFourSigma_zero_ne_one ((hσ 0).trans (hσ 1).symm)⟩

/-- Positive witness for a nontrivial non-degenerate transpose cycle set (`Fin 4` equipped with
`PaperLib.YangBaxter.CycleSet.rumpTransposeFour`). -/
theorem exists_nontrivial_isTranspose :
    ∃ (Y : Type) (inst : CycleSet Y),
      Nontrivial Y ∧ @IsNondegenerate Y inst ∧ @IsTranspose Y inst :=
  ⟨Fin 4, rumpTransposeFour, inferInstance, isNondegenerate_rumpTransposeFour,
    isTranspose_rumpTransposeFour⟩

/-- Negative witness for `PaperLib.YangBaxter.CycleSet.IsTranspose` on a nontrivial carrier. -/
theorem exists_nontrivial_not_isTranspose :
    ∃ (Y : Type) (inst : CycleSet Y), Nontrivial Y ∧ ¬ @IsTranspose Y inst :=
  ⟨ZMod 2, trivial (ZMod 2), inferInstance,
    @IsPermutation.not_isTranspose (ZMod 2) (trivial (ZMod 2)) inferInstance (⟨1, fun _ ↦ rfl⟩)⟩

end Witnesses

end CycleSet

end YangBaxter

end PaperLib
