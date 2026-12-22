module

public import PaperLib.GroupTheory.GroupAction.GroupoidCardinality
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import TauCeti.GroupTheory.SurfaceGroup.LowGenus
public import TauCeti.RepresentationTheory.CharacterTable.FrobeniusSchur.InvolutionCount

import TauCeti.RepresentationTheory.CharacterTable.Dixon.Rational.Dihedral.Four
import TauCeti.RepresentationTheory.CharacterTable.Dixon.Rational.QuaternionEight
import TauCeti.RepresentationTheory.CharacterTable.IdempotentDecomposition

/-!
# Untwisted Dijkgraaf--Witten State Sums and Frobenius--Mednykh Surface Formulas

This module develops the untwisted Dijkgraaf--Witten partition function $\mathcal{Z}_G(\pi)$ of a
monoid or fundamental group $\pi$ with finite gauge group $G$ as the Baez--Dolan homotopy
cardinality of the conjugation action groupoid of flat $G$-bundles, constructs the commutator
element $\Omega_G$ and square-sum element $\Sigma_G$ in $k[G]$, establishes their central scalar
action on irreducible representations and Fourier coefficient expansions, proves the
Mednykh--Frobenius orientable and Frobenius--Schur nonorientable closed-surface state-sum formulas
in arbitrary genus, and evaluates low-genus, finite abelian, and $D_4$ vs.\ $Q_8$ state sums.

## Main definitions

- `PaperLib.SurfaceGroup.Orientable.closedHomEquiv`,
  `PaperLib.SurfaceGroup.Nonorientable.closedHomEquiv`: closed-surface word bijections and
  finiteness of $\mathrm{Hom}(S^\pm(g, m), G)$ for finite $G$
- `PaperLib.MonoidAlgebra.commutatorElement`, `PaperLib.MonoidAlgebra.squareSumElement`:
  central commutator and square-sum elements $\Omega_G, \Sigma_G \in k[G]$
- `PaperLib.CategoryTheory.Groupoid.dijkgraafWittenPartition`: untwisted Dijkgraaf--Witten
  partition function $\mathcal{Z}_G(\pi) = \lvert G \ltimes \mathrm{Hom}(\pi, G)
  \rvert_{\mathrm{hom}}$

## Main results

- `PaperLib.CategoryTheory.Groupoid.dijkgraafWittenPartition_eq_div`,
  `PaperLib.CategoryTheory.Groupoid.dijkgraafWittenPartition_eq_homotopyCard_singleObj_functor`:
  evaluation $\mathcal{Z}_G(\pi) = \lvert \mathrm{Hom}(\pi, G) \rvert / \lvert G \rvert$ and
  bridge to `PaperLib.CategoryTheory.Groupoid.homotopyCard (SingleObj π ⥤ SingleObj G)`
- `PaperLib.RepresentationTheory.characterDegree_cast_ne_zero`,
  `PaperLib.MonoidAlgebra.asAlgebraHom_commutatorElement`,
  `PaperLib.MonoidAlgebra.asAlgebraHom_squareSumElement`,
  `PaperLib.MonoidAlgebra.card_orientableWord_eq_sum`,
  `PaperLib.MonoidAlgebra.card_commutator_eq_card_mul_sum_div`,
  `PaperLib.MonoidAlgebra.card_nonorientableWord_succ_eq_sum`: central scalar action, Fourier
  coefficient inversion, and Frobenius's commutator formula
- `PaperLib.SurfaceGroup.card_monoidHom_orientable_eq_card_mul_sum`,
  `PaperLib.CategoryTheory.Groupoid.dijkgraafWittenPartition_orientable_cast`,
  `PaperLib.SurfaceGroup.card_monoidHom_nonorientable_succ_eq_card_mul_sum`,
  `PaperLib.CategoryTheory.Groupoid.dijkgraafWittenPartition_nonorientable_succ_cast`:
  Mednykh--Frobenius orientable and Frobenius--Schur nonorientable closed-surface state-sum
  formulas
- `PaperLib.CategoryTheory.Groupoid.dijkgraafWittenPartition_orientable_of_commGroup`,
  `dijkgraafWittenPartition_dihedralGroupFour_orientable_eq`,
  `dijkgraafWittenPartition_dihedralGroupFour_nonorientable_one_zero_ne`:
  low-genus evaluations, finite abelian state sums, and $D_4$ vs.\ $Q_8$ separation

## References

- R. Dijkgraaf and E. Witten, *Topological gauge theories and group cohomology*, Comm. Math. Phys.
  129 (1990), 393--429, doi:10.1007/bf02096988
- J. C. Baez and J. Dolan, *From Finite Sets to Feynman Diagrams*, in *Mathematics Unlimited —
  2001 and Beyond*, Springer, 2001, doi:10.1007/978-3-642-56478-9_3
- I. M. Isaacs, *Finite Group Theory*, American Mathematical Society, 2008, doi:10.1090/gsm/092
- J.-P. Serre, *Linear Representations of Finite Groups*, Springer, 1977,
  doi:10.1007/978-1-4684-9458-7
* Gabriel Wong, *Edge modes, extended TQFT, and measurement based quantum computation*,
  arXiv:2312.00605 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped MonoidAlgebra PaperLib.CategoryTheory PaperLib.CategoryTheory.SingleObj
open scoped PaperLib.CategoryTheory.ActionCategory

universe u v w u₁ u₂

namespace PaperLib

/-! ### Representation varieties and low-genus / abelian bijections for surface groups -/

namespace SurfaceGroup

namespace Orientable

open TauCeti.SurfaceGroup TauCeti.SurfaceGroup.Orientable

/-- For any finite group `G`, the set of homomorphisms `Orientable g m →* G` is finite. -/
scoped instance instFiniteMonoidHom {G : Type u} [Group G] [Finite G] (g m : ℕ) :
    Finite (Orientable g m →* G) := Finite.of_equiv _ homEquiv.symm

/-- Bijection `(Orientable g 0 →* G) ≃ {(α, β) // orientableWord α β Fin.elim0 = 1}`. -/
def closedHomEquiv (g : ℕ) (G : Type u) [Group G] : (Orientable g 0 →* G) ≃
    {p : (Fin g → G) × (Fin g → G) // orientableWord p.1 p.2 Fin.elim0 = 1} where
  toFun f := ⟨(fun i ↦ f (a g 0 i), fun i ↦ f (b g 0 i)), by
    have h := (homEquiv f).property
    have h1 : (homEquiv f : (Fin g → G) × (Fin g → G) × (Fin 0 → G)).1 = fun i ↦ f (a g 0 i) :=
      congrArg Prod.fst (homEquiv_apply f)
    have h2 : (homEquiv f : (Fin g → G) × (Fin g → G) × (Fin 0 → G)).2.1 = fun i ↦ f (b g 0 i) :=
      congrArg (Prod.fst ∘ Prod.snd) (homEquiv_apply f)
    rwa [h1, h2, Subsingleton.elim (homEquiv f).val.2.2 Fin.elim0] at h⟩
  invFun p := lift p.val.1 p.val.2 Fin.elim0 p.property
  left_inv f := hom_ext (fun i ↦ by simp) (fun i ↦ by simp) (fun j ↦ j.elim0)
  right_inv p := Subtype.ext <| Prod.ext (funext fun i ↦ by simp) (funext fun i ↦ by simp)

section Group
variable {G : Type u} [Group G]

/-- The first coordinate of `closedHomEquiv g G f` evaluates `f` on the generator `a g 0 i`. -/
@[simp] theorem closedHomEquiv_apply_fst {g : ℕ} (f : Orientable g 0 →* G) (i : Fin g) :
    (closedHomEquiv g G f).val.1 i = f (a g 0 i) := by rfl

/-- The second coordinate of `closedHomEquiv g G f` evaluates `f` on the generator `b g 0 i`. -/
@[simp] theorem closedHomEquiv_apply_snd {g : ℕ} (f : Orientable g 0 →* G) (i : Fin g) :
    (closedHomEquiv g G f).val.2 i = f (b g 0 i) := by rfl

/-- `(closedHomEquiv g G).symm p` is the universal homomorphism `lift p.1.1 p.1.2 Fin.elim0 p.2`. -/
@[simp] theorem closedHomEquiv_symm_apply {g : ℕ}
    (p : {p : (Fin g → G) × (Fin g → G) // orientableWord p.1 p.2 Fin.elim0 = 1}) :
    (closedHomEquiv g G).symm p = lift p.val.1 p.val.2 Fin.elim0 p.property := by rfl

variable (G) in
/-- Because `Orientable 0 0` is trivial, there is a unique homomorphism `Orientable 0 0 →* G`. -/
scoped instance instUniqueMonoidHomZeroZero : Unique (Orientable 0 0 →* G) where
  default := 1
  uniq f := MonoidHom.ext fun x ↦ by rw [Subsingleton.elim x 1, map_one, MonoidHom.one_apply]

variable (G) in
/-- Because `Orientable 0 0 →* G` is `Unique`, `Nat.card (Orientable 0 0 →* G) = 1`. -/
theorem card_monoidHom_zero_zero : Nat.card (Orientable 0 0 →* G) = 1 := Nat.card_unique

variable (G) in
/-- Homomorphisms `Orientable 1 0 →* G` correspond bijectively to commuting pairs in `G × G`. -/
def torusHomEquivCommute : (Orientable 1 0 →* G) ≃ {q : G × G // Commute q.1 q.2} where
  toFun f := ⟨(f (a 1 0 0), f (b 1 0 0)), commute_torus_a_b.map f⟩
  invFun q := lift (fun _ ↦ q.val.1) (fun _ ↦ q.val.2) Fin.elim0 <| by
    simp only [orientableWord_def, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
      mul_one]
    rw [mul_assoc _ _ q.val.2, q.property.eq]; group
  left_inv f := hom_ext (fun i ↦ by rw [Subsingleton.elim i 0]; simp)
    (fun i ↦ by rw [Subsingleton.elim i 0]; simp) (fun j ↦ j.elim0)
  right_inv q := Subtype.ext <| Prod.ext (by simp) (by simp)

/-- `torusHomEquivCommute G f` sends `f` to the commuting pair `(f (a 1 0 0), f (b 1 0 0))`. -/
@[simp] theorem torusHomEquivCommute_apply_coe (f : Orientable 1 0 →* G) :
    (torusHomEquivCommute G f : G × G) = (f (a 1 0 0), f (b 1 0 0)) := by rfl

/-- Evaluating `(torusHomEquivCommute G).symm q` on `a 1 0 0` returns `q.1.1`. -/
@[simp] theorem torusHomEquivCommute_symm_apply_a (q : {q : G × G // Commute q.1 q.2}) :
    (torusHomEquivCommute G).symm q (a 1 0 0) = q.val.1 := by simp [torusHomEquivCommute]

/-- Evaluating `(torusHomEquivCommute G).symm q` on `b 1 0 0` returns `q.1.2`. -/
@[simp] theorem torusHomEquivCommute_symm_apply_b (q : {q : G × G // Commute q.1 q.2}) :
    (torusHomEquivCommute G).symm q (b 1 0 0) = q.val.2 := by simp [torusHomEquivCommute]

variable (G) in
/-- `Nat.card (Orientable 1 0 →* G) = Nat.card G * Nat.card (ConjClasses G)`. -/
theorem card_monoidHom_one_zero :
    Nat.card (Orientable 1 0 →* G) = Nat.card G * Nat.card (ConjClasses G) := by
  rw [Nat.card_congr (torusHomEquivCommute G),
    MulAction.card_commute_pairs_eq_card_mul_card_conjClasses]

end Group

/-- Into an abelian group `A`, `Orientable g 0 →* A` corresponds to `(Fin g → A) × (Fin g → A)`. -/
def abelianClosedHomEquiv (g : ℕ) (A : Type u) [CommGroup A] :
    (Orientable g 0 →* A) ≃ (Fin g → A) × (Fin g → A) :=
  (closedHomEquiv g A).trans
    { toFun := Subtype.val, invFun := fun p ↦ ⟨p, by simp [orientableWord_def]⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ rfl }

section CommGroup
variable {A : Type u} [CommGroup A]

/-- `abelianClosedHomEquiv g A f` evaluates `f` on the generators `a g 0` and `b g 0`. -/
@[simp] theorem abelianClosedHomEquiv_apply {g : ℕ} (f : Orientable g 0 →* A) :
    abelianClosedHomEquiv g A f = (fun i ↦ f (a g 0 i), fun i ↦ f (b g 0 i)) := by rfl

variable (A) in
/-- For any finite abelian group `A`, `Nat.card (Orientable g 0 →* A) = Nat.card A ^ (2 * g)`. -/
theorem card_monoidHom_of_commGroup [Finite A] (g : ℕ) :
    Nat.card (Orientable g 0 →* A) = Nat.card A ^ (2 * g) := by
  let _ := Fintype.ofFinite A
  rw [Nat.card_congr (abelianClosedHomEquiv g A), Nat.card_prod, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card, ← pow_add, two_mul]

end CommGroup
end Orientable

namespace Nonorientable

open TauCeti.SurfaceGroup TauCeti.SurfaceGroup.Nonorientable

/-- For any finite group `G`, the set of homomorphisms `Nonorientable g m →* G` is finite. -/
scoped instance instFiniteMonoidHom {G : Type u} [Group G] [Finite G] (g m : ℕ) :
    Finite (Nonorientable g m →* G) := Finite.of_equiv _ homEquiv.symm

/-- Bijection `(Nonorientable g 0 →* G) ≃ {κ // nonorientableWord κ Fin.elim0 = 1}`. -/
def closedHomEquiv (g : ℕ) (G : Type u) [Group G] :
    (Nonorientable g 0 →* G) ≃ {κ : Fin g → G // nonorientableWord κ Fin.elim0 = 1} where
  toFun f := ⟨fun i ↦ f (c g 0 i), by
    have h := (homEquiv f).property
    have h1 : (homEquiv f : (Fin g → G) × (Fin 0 → G)).1 = fun i ↦ f (c g 0 i) :=
      congrArg Prod.fst (homEquiv_apply f)
    rwa [h1, Subsingleton.elim (homEquiv f).val.2 Fin.elim0] at h⟩
  invFun κ := lift κ.val Fin.elim0 κ.property
  left_inv f := hom_ext (fun i ↦ by simp) (fun j ↦ j.elim0)
  right_inv κ := Subtype.ext <| funext fun i ↦ by simp

variable {G : Type u} [Group G]

/-- `closedHomEquiv g G f` evaluates `f` on the crosscap generator `c g 0 i`. -/
@[simp] theorem closedHomEquiv_apply {g : ℕ} (f : Nonorientable g 0 →* G) (i : Fin g) :
    (closedHomEquiv g G f).val i = f (c g 0 i) := by rfl

/-- `(closedHomEquiv g G).symm κ` is the universal homomorphism `lift κ.1 Fin.elim0 κ.2`. -/
@[simp] theorem closedHomEquiv_symm_apply {g : ℕ}
    (κ : {κ : Fin g → G // nonorientableWord κ Fin.elim0 = 1}) :
    (closedHomEquiv g G).symm κ = lift κ.val Fin.elim0 κ.property := by rfl

variable (G) in
/-- Homomorphisms `Nonorientable 1 0 →* G` correspond bijectively to `{x : G // x ^ 2 = 1}`. -/
def projectivePlaneHomEquivSqEqOne : (Nonorientable 1 0 →* G) ≃ {x : G // x ^ 2 = 1} where
  toFun f := ⟨f (c 1 0 0), by simpa [nonorientableWord_def] using (closedHomEquiv 1 G f).property⟩
  invFun x := lift (fun _ ↦ x.val) Fin.elim0 <| by simpa [nonorientableWord_def] using x.property
  left_inv f := hom_ext (fun i ↦ by rw [Subsingleton.elim i 0]; simp) (fun j ↦ j.elim0)
  right_inv x := Subtype.ext (by simp)

/-- `projectivePlaneHomEquivSqEqOne G f` evaluates `f` on the generator `c 1 0 0`. -/
@[simp] theorem projectivePlaneHomEquivSqEqOne_apply_coe (f : Nonorientable 1 0 →* G) :
    (projectivePlaneHomEquivSqEqOne G f : G) = f (c 1 0 0) := by rfl

/-- Evaluating `(projectivePlaneHomEquivSqEqOne G).symm x` on `c 1 0 0` returns `x.1`. -/
@[simp] theorem projectivePlaneHomEquivSqEqOne_symm_apply_c (x : {x : G // x ^ 2 = 1}) :
    (projectivePlaneHomEquivSqEqOne G).symm x (c 1 0 0) = x.val := by
  simp [projectivePlaneHomEquivSqEqOne]

variable (G) in
/-- `Nat.card (Nonorientable 1 0 →* G) = Nat.card {x : G // x ^ 2 = 1}`. -/
theorem card_monoidHom_one_zero :
    Nat.card (Nonorientable 1 0 →* G) = Nat.card {x : G // x ^ 2 = 1} :=
  Nat.card_congr (projectivePlaneHomEquivSqEqOne G)

end Nonorientable
end SurfaceGroup

/-! ### Nonvanishing character degrees and degree spectra of $D_4$ and $Q_8$ -/

namespace RepresentationTheory

open TauCeti

section DegreeUnit
variable (k : Type u) {G : Type v} [Field k] [IsAlgClosed k] [Group G]
  [Invertible (Nat.card G : k)]

/-- Over algebraically closed `k` with `Invertible (Nat.card G : k)`, `(characterDegree k i : k)` is
a unit (without `CharZero k`). -/
theorem isUnit_characterDegree_cast (i : Fin (Nat.card (ConjClasses G))) :
    IsUnit (characterDegree k i : k) := by
  rw [← irreducibleCharacter_one, ← character_irreducibleRepresentation]
  exact _root_.Representation.isUnit_char_one (irreducibleRepresentation k i)

/-- Over algebraically closed `k` with `Invertible (Nat.card G : k)`,
`(characterDegree k i : k) ≠ 0`. -/
theorem characterDegree_cast_ne_zero (i : Fin (Nat.card (ConjClasses G))) :
    (characterDegree k i : k) ≠ 0 :=
  (isUnit_characterDegree_cast k i).ne_zero

private theorem card_div_characterDegree_zpow_mul_deg (i : Fin (Nat.card (ConjClasses G)))
    (m : ℤ) : ((Nat.card G : k) / (characterDegree k i : k)) ^ m * (characterDegree k i : k) =
      (Nat.card G : k) * ((Nat.card G : k) / (characterDegree k i : k)) ^ (m - 1) := by
  have hG : (Nat.card G : k) ≠ 0 := Invertible.ne_zero (Nat.card G : k)
  have hd : (characterDegree k i : k) ≠ 0 := characterDegree_cast_ne_zero k i
  set q : k := (Nat.card G : k) / (characterDegree k i : k)
  have hq : q ≠ 0 := div_ne_zero hG hd
  have hqd : q * (characterDegree k i : k) = (Nat.card G : k) := div_mul_cancel₀ _ hd
  conv_lhs => rw [show m = (m - 1) + 1 by omega, zpow_add₀ hq, zpow_one]
  rw [mul_assoc, hqd, mul_comm]

end DegreeUnit

private theorem exists_equiv_characterDegree_of_integerSpec {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] (d : ClassData G) (hn : d.numClasses = 5)
    {omega table : Matrix (Fin d.numClasses) (Fin d.numClasses) ℤ} {deg : Fin d.numClasses → ℕ}
    (hspec : d.IsIntegerCharacterTableSpec omega table deg)
    (hdeg : ∀ j : Fin 5, deg (finCongr hn.symm j) = (![1, 1, 1, 1, 2] : Fin 5 → ℕ) j) :
    ∃ e : Fin 5 ≃ Fin (Nat.card (ConjClasses G)),
      ∀ j : Fin 5, characterDegree ℂ (G := G) (e j) = (![1, 1, 1, 1, 2] : Fin 5 → ℕ) j := by
  obtain ⟨σ, hσ⟩ := characterTable_unique_rows hspec.isCharacterTableSpec
  let e₀ : Fin 5 ≃ Fin d.numClasses := finCongr hn.symm
  let e₁ : Fin d.numClasses ≃ Fin (Nat.card (ConjClasses G)) :=
    finCongr d.numClasses_eq_card_conjClasses
  refine ⟨(e₀.trans e₁).trans σ, fun j ↦ ?_⟩
  have h1 := congrArg (fun M ↦ M (e₁ (e₀ j)) (ConjClasses.mk 1)) hσ
  simp only [Matrix.submatrix_apply, id_eq, characterTable_one] at h1
  rw [← d.classOf_index 1, ClassData.complexTableOfInteger_apply_classOf,
    hspec.table_index_one, hdeg j] at h1
  exact_mod_cast h1.symm

/-- The five complex irreducible character degrees of `DihedralGroup 4` are `(1, 1, 1, 1, 2)`. -/
theorem exists_equiv_characterDegree_dihedralGroupFour :
    ∃ e : Fin 5 ≃ Fin (Nat.card (ConjClasses (DihedralGroup 4))),
      ∀ j : Fin 5,
        characterDegree ℂ (G := DihedralGroup 4) (e j) = (![1, 1, 1, 1, 2] : Fin 5 → ℕ) j :=
  exists_equiv_characterDegree_of_integerSpec (dihedralClassData 4)
    numClasses_dihedralClassData_four isIntegerCharacterTableSpec_dihedralGroupFour
    fun j ↦ by rw [dihedralGroupFourCharacterDegrees_apply]; fin_cases j <;> rfl

/-- The five complex irreducible character degrees of `QuaternionGroup 2` are `(1, 1, 1, 1, 2)`. -/
theorem exists_equiv_characterDegree_quaternionGroupTwo :
    ∃ e : Fin 5 ≃ Fin (Nat.card (ConjClasses (QuaternionGroup 2))),
      ∀ j : Fin 5,
        characterDegree ℂ (G := QuaternionGroup 2) (e j) = (![1, 1, 1, 1, 2] : Fin 5 → ℕ) j :=
  exists_equiv_characterDegree_of_integerSpec (quaternionClassData 2)
    numClasses_quaternionClassData_two isIntegerCharacterTableSpec_quaternionGroupTwo
    fun j ↦ by rw [quaternionGroupTwoCharacterDegrees_apply]; fin_cases j <;> rfl

end RepresentationTheory

/-! ### Commutator and square-sum elements, central scalar action, and Fourier inversion -/

namespace MonoidAlgebra

open _root_.MonoidAlgebra

private theorem coeff_sum_single_one {k : Type u} {G : Type v} {ι : Type*}
    [Semiring k] [Fintype ι] (w : ι → G) (z : G) :
    (∑ x : ι, single (w x) (1 : k)).coeff z = (Nat.card {x : ι // w x = z} : k) := by
  classical
  rw [coeff_sum, sum_apply]
  simp only [coeff_single, Finsupp.single_apply]
  simp_rw [eq_comm (a := z)]
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem mem_center_of_commute_of {k : Type u} {G : Type v} [CommSemiring k] [Monoid G]
    {x : k[G]} (hcomm : ∀ h : G, of k G h * x = x * of k G h) : x ∈ Subalgebra.center k k[G] := by
  rw [Subalgebra.mem_center_iff]
  intro u
  induction u using _root_.MonoidAlgebra.induction_on with
  | of h => exact hcomm h
  | add a b ha hb => rw [mul_add, add_mul, ha, hb]
  | smul r a ha => rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ha]

section SquareSumWord
variable (k : Type u) (G : Type v) [Semiring k] [Monoid G]

/-- **Square-Sum Element** $\Sigma_G = \sum_{c \in G} c^2 \in k[G]$. -/
noncomputable def squareSumElement [Finite G] : k[G] :=
  let _ := Fintype.ofFinite G; ∑ c : G, single (c ^ 2) (1 : k)

/-- Definitional formula for `squareSumElement k G` as $\sum_{c \in G} c^2$. -/
theorem squareSumElement_def [Finite G] :
    squareSumElement k G = let _ := Fintype.ofFinite G; ∑ c : G, single (c ^ 2) (1 : k) := by rfl

/-- Evaluation of `squareSumElement k G` against any ambient `Fintype G` instance. -/
theorem squareSumElement_eq_sum [Fintype G] :
    squareSumElement k G = ∑ c : G, single (c ^ 2) (1 : k) :=
  congrArg (fun i : Fintype G ↦ @Finset.sum G k[G] _ (@Finset.univ G i) fun c ↦ single (c ^ 2) 1)
    (Subsingleton.elim _ _)

/-- Expansion of $\Sigma_G^g$ as the sum of nonorientable surface words over $\kappa \in G^g$. -/
theorem squareSumElement_pow_eq_sum [Fintype G] (g : ℕ) :
    squareSumElement k G ^ g = ∑ κ : Fin g → G,
      single (TauCeti.SurfaceGroup.nonorientableWord κ Fin.elim0) (1 : k) := by
  induction g with
  | zero =>
    rw [pow_zero, Fintype.sum_unique]; simp [TauCeti.SurfaceGroup.nonorientableWord_def, one_def]
  | succ g ih =>
    rw [pow_succ', ih, squareSumElement_eq_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, single_mul_single, mul_one]; rw [← Fintype.sum_prod_type']
    let e : G × (Fin g → G) ≃ (Fin (g + 1) → G) :=
      { toFun := fun ⟨c, κ⟩ ↦ Fin.cons c κ, invFun := fun κ' ↦ (κ' 0, Fin.tail κ')
        left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp, right_inv := fun _ ↦ by ext; simp }
    refine Fintype.sum_equiv e _ _ fun ⟨c, κ⟩ ↦ ?_
    simp only [e, Equiv.coe_fn_mk, TauCeti.SurfaceGroup.nonorientableWord_def, List.ofFn_zero,
      List.prod_nil, mul_one, List.ofFn_succ, List.prod_cons, Fin.cons_zero, Fin.cons_succ]

variable {k G}

/-- The coefficient of `z` in `squareSumElement k G` counts solutions `c : G` to `c ^ 2 = z`. -/
@[simp, grind =] theorem coeff_squareSumElement [Finite G] (z : G) :
    (squareSumElement k G).coeff z = (Nat.card {c : G // c ^ 2 = z} : k) := by
  let _ := Fintype.ofFinite G; rw [squareSumElement_eq_sum, coeff_sum_single_one]

/-- `(squareSumElement k G ^ g).coeff z` counts solutions to `nonorientableWord κ Fin.elim0 = z`. -/
@[simp, grind =] theorem coeff_squareSumElement_pow [Finite G] (g : ℕ) (z : G) :
    (squareSumElement k G ^ g).coeff z =
      (Nat.card {κ : Fin g → G //
        TauCeti.SurfaceGroup.nonorientableWord κ Fin.elim0 = z} : k) := by
  let _ := Fintype.ofFinite G; rw [squareSumElement_pow_eq_sum, coeff_sum_single_one]

end SquareSumWord

section CommutatorWord
variable (k : Type u) (G : Type v) [Semiring k] [Group G]

/-- **Commutator Element** $\Omega_G = \sum_{a \in G} \sum_{b \in G} a^{-1} b^{-1} a b \in k[G]$. -/
noncomputable def commutatorElement [Finite G] : k[G] :=
  let _ := Fintype.ofFinite G; ∑ a : G, ∑ b : G, single (a⁻¹ * b⁻¹ * a * b) (1 : k)

/-- Definitional formula for `commutatorElement k G` as
$\sum_{a, b \in G} a^{-1} b^{-1} a b$. -/
theorem commutatorElement_def [Finite G] : commutatorElement k G =
    let _ := Fintype.ofFinite G; ∑ a : G, ∑ b : G, single (a⁻¹ * b⁻¹ * a * b) (1 : k) := by rfl

/-- Evaluation of `commutatorElement k G` against any ambient `Fintype G` instance. -/
theorem commutatorElement_eq_sum [Fintype G] :
    commutatorElement k G = ∑ a : G, ∑ b : G, single (a⁻¹ * b⁻¹ * a * b) (1 : k) :=
  congrArg (fun i : Fintype G ↦ @Finset.sum G k[G] _ (@Finset.univ G i) fun a ↦
    @Finset.sum G k[G] _ (@Finset.univ G i) fun b ↦ single (a⁻¹ * b⁻¹ * a * b) 1)
    (Subsingleton.elim _ _)

/-- Expansion of $\Omega_G^g$ as the sum of orientable surface words over $(\alpha, \beta)$. -/
theorem commutatorElement_pow_eq_sum [Fintype G] (g : ℕ) :
    commutatorElement k G ^ g = ∑ p : (Fin g → G) × (Fin g → G),
      single (TauCeti.SurfaceGroup.orientableWord p.1 p.2 Fin.elim0) (1 : k) := by
  induction g with
  | zero =>
    rw [pow_zero, Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_unique]
    simp [TauCeti.SurfaceGroup.orientableWord_def, one_def]
  | succ g ih =>
    rw [pow_succ', ih, commutatorElement_eq_sum, Finset.sum_mul]
    simp_rw [Finset.sum_mul, Finset.mul_sum, single_mul_single, mul_one]
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    let e : (G × G) × ((Fin g → G) × (Fin g → G)) ≃ (Fin (g + 1) → G) × (Fin (g + 1) → G) :=
      { toFun := fun ⟨⟨a, b⟩, ⟨α, β⟩⟩ ↦ (Fin.cons a α, Fin.cons b β)
        invFun := fun ⟨α', β'⟩ ↦ ((α' 0, β' 0), (Fin.tail α', Fin.tail β'))
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by ext <;> simp
        right_inv := fun ⟨_, _⟩ ↦ by ext <;> simp }
    refine Fintype.sum_equiv e _ _ fun ⟨⟨a, b⟩, ⟨α, β⟩⟩ ↦ ?_
    simp only [e, Equiv.coe_fn_mk, TauCeti.SurfaceGroup.orientableWord_def, List.ofFn_zero,
      List.prod_nil, mul_one, List.ofFn_succ, List.prod_cons, Fin.cons_zero, Fin.cons_succ]

variable {k G} in
/-- The coefficient of `z` in `commutatorElement k G` counts pairs `(a, b)` with
`a⁻¹ * b⁻¹ * a * b = z`. -/
@[simp, grind =] theorem coeff_commutatorElement [Finite G] (z : G) :
    (commutatorElement k G).coeff z =
      (Nat.card {p : G × G // p.1⁻¹ * p.2⁻¹ * p.1 * p.2 = z} : k) := by
  let _ := Fintype.ofFinite G
  rw [commutatorElement_eq_sum, ← Fintype.sum_prod_type', coeff_sum_single_one]

variable {k G} in
/-- `(commutatorElement k G ^ g).coeff z` counts solutions to `orientableWord α β Fin.elim0 = z`. -/
@[simp, grind =] theorem coeff_commutatorElement_pow [Finite G] (g : ℕ) (z : G) :
    (commutatorElement k G ^ g).coeff z =
      (Nat.card {p : (Fin g → G) × (Fin g → G) //
        TauCeti.SurfaceGroup.orientableWord p.1 p.2 Fin.elim0 = z} : k) := by
  let _ := Fintype.ofFinite G; rw [commutatorElement_pow_eq_sum, coeff_sum_single_one]

/-- At `z = 1`, `(commutatorElement k G ^ g).coeff 1 = (Nat.card (Orientable g 0 →* G) : k)`. -/
theorem coeff_commutatorElement_pow_one [Finite G] (g : ℕ) :
    (commutatorElement k G ^ g).coeff 1 =
      (Nat.card (TauCeti.SurfaceGroup.Orientable g 0 →* G) : k) := by
  rw [coeff_commutatorElement_pow,
    Nat.card_congr (SurfaceGroup.Orientable.closedHomEquiv g G).symm]

/-- At `z = 1`, `(squareSumElement k G ^ g).coeff 1 = (Nat.card (Nonorientable g 0 →* G) : k)`. -/
theorem coeff_squareSumElement_pow_one [Finite G] (g : ℕ) :
    (squareSumElement k G ^ g).coeff 1 =
      (Nat.card (TauCeti.SurfaceGroup.Nonorientable g 0 →* G) : k) := by
  rw [coeff_squareSumElement_pow,
    Nat.card_congr (SurfaceGroup.Nonorientable.closedHomEquiv g G).symm]

end CommutatorWord

section Center
variable (k : Type u) (G : Type v) [CommSemiring k] [Group G] [Finite G]

/-- The commutator element $\Omega_G$ lies in the center $Z(k[G])$ of the group algebra. -/
theorem commutatorElement_mem_center : commutatorElement k G ∈ Subalgebra.center k k[G] := by
  let _ := Fintype.ofFinite G
  refine mem_center_of_commute_of fun h ↦ ?_
  simp only [commutatorElement_eq_sum, of_apply, Finset.mul_sum, Finset.sum_mul,
    single_mul_single, mul_one]
  let conjEq : G ≃ G := ⟨fun x ↦ h * x * h⁻¹, fun x ↦ h⁻¹ * x * h,
    fun _ ↦ by group, fun _ ↦ by group⟩
  refine Fintype.sum_equiv conjEq _ _ fun a ↦ Fintype.sum_equiv conjEq _ _ fun b ↦ ?_
  dsimp only [conjEq, Equiv.coe_fn_mk]; congr 1; group

/-- The commutator element $\Omega_G$ bundled in `Subalgebra.center k k[G]`. -/
noncomputable def commutatorElementCenter : Subalgebra.center k k[G] :=
  ⟨commutatorElement k G, commutatorElement_mem_center k G⟩

/-- Coercing `commutatorElementCenter k G` to `k[G]` yields `commutatorElement k G`. -/
@[simp] theorem commutatorElementCenter_coe :
    (commutatorElementCenter k G : k[G]) = commutatorElement k G := by rfl

/-- The square-sum element $\Sigma_G$ lies in the center $Z(k[G])$ of the group algebra. -/
theorem squareSumElement_mem_center : squareSumElement k G ∈ Subalgebra.center k k[G] := by
  let _ := Fintype.ofFinite G
  refine mem_center_of_commute_of fun h ↦ ?_
  simp only [squareSumElement_eq_sum, of_apply, Finset.mul_sum, Finset.sum_mul,
    single_mul_single, mul_one]
  refine Fintype.sum_equiv ⟨fun x ↦ h * x * h⁻¹, fun x ↦ h⁻¹ * x * h,
    fun _ ↦ by group, fun _ ↦ by group⟩ _ _ fun c ↦ ?_
  simp only [Equiv.coe_fn_mk, sq]; congr 1; group

/-- The square-sum element $\Sigma_G$ bundled in `Subalgebra.center k k[G]`. -/
noncomputable def squareSumElementCenter : Subalgebra.center k k[G] :=
  ⟨squareSumElement k G, squareSumElement_mem_center k G⟩

/-- Coercing `squareSumElementCenter k G` to `k[G]` yields `squareSumElement k G`. -/
@[simp] theorem squareSumElementCenter_coe :
    (squareSumElementCenter k G : k[G]) = squareSumElement k G := by rfl

end Center

private noncomputable def conjOrbitSum (k : Type u) {G : Type v}
    [Semiring k] [Group G] [Fintype G] (a : G) : k[G] :=
  ∑ b : G, single (b⁻¹ * a * b) (1 : k)

private theorem conjOrbitSum_mem_center (k : Type u) {G : Type v}
    [CommSemiring k] [Group G] [Fintype G] (a : G) :
    conjOrbitSum k a ∈ Subalgebra.center k k[G] :=
  mem_center_of_commute_of fun h ↦ by
    simp only [conjOrbitSum, of_apply, Finset.mul_sum, Finset.sum_mul, single_mul_single, mul_one]
    refine Fintype.sum_equiv ⟨fun c ↦ c * h⁻¹, fun c ↦ c * h,
      fun _ ↦ by group, fun _ ↦ by group⟩ _ _ fun c ↦ ?_
    dsimp only [Equiv.coe_fn_mk]; congr 1; group

section AlgClosedFinite
variable {k : Type u} {G : Type v} [Field k] [IsAlgClosed k] [Group G] [Finite G]
  [Invertible (Nat.card G : k)]

/-- On any irreducible `ρ`, `commutatorElement k G` acts as
`((Nat.card G : k) / (Module.finrank k V : k)) ^ 2 • LinearMap.id`. -/
theorem asAlgebraHom_commutatorElement {V : Type w} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : Representation k G V) [ρ.IsIrreducible] :
    ρ.asAlgebraHom (commutatorElement k G) =
      (((Nat.card G : k) / (Module.finrank k V : k)) ^ 2) • LinearMap.id := by
  classical
  let _ := Fintype.ofFinite G
  have hd : (Module.finrank k V : k) ≠ 0 := by
    rw [← ρ.char_one]; exact (Representation.isUnit_char_one ρ).ne_zero
  have horbit : ∀ a : G, ρ.asAlgebraHom (conjOrbitSum k a) =
      (((Nat.card G : k) / (Module.finrank k V : k)) * ρ.character a) • LinearMap.id := fun a ↦ by
    let za : Subalgebra.center k k[G] := ⟨conjOrbitSum k a, conjOrbitSum_mem_center k a⟩
    have htr := TauCeti.Representation.trace_asAlgebraHom_center ρ za
    have htr2 : LinearMap.trace k V (ρ.asAlgebraHom (conjOrbitSum k a)) =
        (Nat.card G : k) * ρ.character a := by
      rw [conjOrbitSum, map_sum, map_sum]
      have hconj : ∀ b : G,
          LinearMap.trace k V (ρ.asAlgebraHom (single (b⁻¹ * a * b) (1 : k))) =
            ρ.character a := fun b ↦ by
        rw [Representation.asAlgebraHom_single, one_smul]
        change ρ.character (b⁻¹ * a * b) = ρ.character a
        have hb : b⁻¹ * a * b = b⁻¹ * a * (b⁻¹)⁻¹ := by group
        rw [hb, ρ.char_conj]
      simp_rw [hconj]; simp [Nat.card_eq_fintype_card]
    have hω : TauCeti.Representation.centralCharacter ρ za =
        ((Nat.card G : k) / (Module.finrank k V : k)) * ρ.character a := by
      refine mul_right_cancel₀ hd ?_; rw [htr.symm.trans htr2]; field_simp
    simpa [za, hω] using TauCeti.Representation.asAlgebraHom_center ρ za
  have hsplit : commutatorElement k G = ∑ a : G, single a⁻¹ (1 : k) * conjOrbitSum k a := by
    rw [commutatorElement_eq_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by
      simp only [conjOrbitSum, Finset.mul_sum, single_mul_single, mul_one, mul_assoc]
  have hcsum : ρ.asAlgebraHom (TauCeti.Representation.characterSum ρ) =
      ((Nat.card G : k) / (Module.finrank k V : k)) • LinearMap.id := by
    have hid := TauCeti.Representation.asAlgebraHom_primitiveCentralIdempotent ρ ρ
    rw [ite_eq_left ⟨Representation.Equiv.refl ρ⟩,
      ← TauCeti.Representation.primitiveCentralIdempotentCenter_coe,
      TauCeti.Representation.primitiveCentralIdempotentCenter_eq_smul,
      SetLike.val_smul, TauCeti.Representation.characterSumCenter_coe,
      map_smul, ρ.char_one] at hid
    have hG : (Nat.card G : k) ≠ 0 := Invertible.ne_zero (Nat.card G : k)
    have hinv : ((Nat.card G : k) / (Module.finrank k V : k)) *
        ((Nat.card G : k)⁻¹ * (Module.finrank k V : k)) = 1 := by field_simp
    rw [← one_smul k (ρ.asAlgebraHom _), ← hinv, mul_smul, hid]
  rw [hsplit, map_sum]
  have hterm : ∀ a : G, ρ.asAlgebraHom (single a⁻¹ (1 : k) * conjOrbitSum k a) =
      ((Nat.card G : k) / (Module.finrank k V : k)) • (ρ.character a • ρ a⁻¹) := fun a ↦ by
    rw [map_mul, Representation.asAlgebraHom_single, one_smul, horbit a,
      Algebra.mul_smul_comm, Module.End.mul_eq_comp, LinearMap.comp_id, mul_smul]
  simp_rw [hterm, ← Finset.smul_sum]
  have hinv_sum : (∑ a : G, ρ.character a • ρ a⁻¹) =
      ρ.asAlgebraHom (TauCeti.Representation.characterSum ρ) := by
    rw [TauCeti.Representation.asAlgebraHom_characterSum]
    exact Fintype.sum_equiv (Equiv.inv G) _ _ fun a ↦ by simp
  rw [hinv_sum, hcsum, smul_smul, sq]

/-- Central character value of `commutatorElementCenter k G` on irreducible `ρ`. -/
@[simp] theorem centralCharacter_commutatorElementCenter {V : Type w} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : Representation k G V) [ρ.IsIrreducible] :
    TauCeti.Representation.centralCharacter ρ (commutatorElementCenter k G) =
      ((Nat.card G : k) / (Module.finrank k V : k)) ^ 2 := by
  have hd : (Module.finrank k V : k) ≠ 0 := by
    rw [← ρ.char_one]; exact (Representation.isUnit_char_one ρ).ne_zero
  have htr := TauCeti.Representation.trace_asAlgebraHom_center ρ (commutatorElementCenter k G)
  rw [commutatorElementCenter_coe, asAlgebraHom_commutatorElement, map_smul, LinearMap.trace_id,
    smul_eq_mul] at htr
  exact mul_right_cancel₀ hd htr.symm

variable (k) in
/-- Scalar action of `commutatorElement k G` on `TauCeti.irreducibleRepresentation k i`. -/
theorem asAlgebraHom_irreducibleRepresentation_commutatorElement
    (i : Fin (Nat.card (ConjClasses G))) :
    (TauCeti.irreducibleRepresentation k i).asAlgebraHom (commutatorElement k G) =
      (((Nat.card G : k) / (TauCeti.characterDegree k i : k)) ^ 2) • LinearMap.id := by
  simpa [Module.finrank_fin_fun] using
    asAlgebraHom_commutatorElement (TauCeti.irreducibleRepresentation k i)

/-- **Fourier Coefficient Inversion in Semisimple Group Algebras**: for any `u : k[G]` and `z : G`,
`u.coeff z = |G|⁻¹ * ∑ i, characterDegree k i * tr(ρ_i(u) * ρ_i(z⁻¹))`. -/
theorem coeff_eq_inv_card_mul_sum_characterDegree_mul_trace (u : k[G]) (z : G) :
    u.coeff z = (Nat.card G : k)⁻¹ *
      ∑ i : Fin (Nat.card (ConjClasses G)),
        (TauCeti.characterDegree k i : k) *
          LinearMap.trace k _ ((TauCeti.irreducibleRepresentation k i).asAlgebraHom u *
            (TauCeti.irreducibleRepresentation k i) z⁻¹) := by
  classical
  let _ := Fintype.ofFinite G
  have hdecomp := TauCeti.Representation.sum_primitiveCentralIdempotent_mul
    (TauCeti.irreducibleRepresentation k)
    (TauCeti.pairwise_isEmpty_equiv_irreducibleRepresentation k) (by simp) u
  conv_lhs => rw [← hdecomp]
  rw [coeff_sum, sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set ρ := TauCeti.irreducibleRepresentation k i
  have hcomm : TauCeti.Representation.primitiveCentralIdempotent ρ * u =
      ((Nat.card G : k)⁻¹ * (TauCeti.characterDegree k i : k)) •
        (u * TauCeti.Representation.characterSum ρ) := by
    have hc := Subalgebra.mem_center_iff.mp
      (TauCeti.Representation.primitiveCentralIdempotent_mem_center ρ) u
    rw [← hc, ← TauCeti.Representation.primitiveCentralIdempotentCenter_coe,
      TauCeti.Representation.primitiveCentralIdempotentCenter_eq_smul,
      SetLike.val_smul, TauCeti.Representation.characterSumCenter_coe,
      Algebra.mul_smul_comm, ρ.char_one, Module.finrank_fin_fun]
  rw [hcomm, coeff_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
  congr 2
  rw [coeff_mul_apply_left, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  have hu : u = ∑ x : G, u.coeff x • single x (1 : k) := by ext y; simp [coeff_sum, coeff_single]
  conv_rhs => rw [hu]
  rw [map_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [TauCeti.Representation.characterSum_coeff, mul_inv_rev, inv_inv,
    map_smul, Representation.asAlgebraHom_single, one_smul, Algebra.smul_mul_assoc,
    map_smul, smul_eq_mul, ← map_mul ρ]
  change u.coeff x * ρ.character (z⁻¹ * x) = u.coeff x * ρ.character (x * z⁻¹)
  have hconj : z⁻¹ * x = z⁻¹ * (x * z⁻¹) * (z⁻¹)⁻¹ := by group
  rw [hconj, ρ.char_conj]

variable (k)

/-- Fourier expansion of `(commutatorElement k G ^ g).coeff z` for every `g : ℕ` and `z : G`:
`∑ i, (|G| / d_i) ^ (2 * (g : ℤ) - 1) * χ_i(z⁻¹)`. -/
theorem coeff_commutatorElement_pow_eq_sum (g : ℕ) (z : G) :
    (commutatorElement k G ^ g).coeff z =
      ∑ i : Fin (Nat.card (ConjClasses G)),
        ((Nat.card G : k) / (TauCeti.characterDegree k i : k)) ^ (2 * (g : ℤ) - 1) *
          TauCeti.irreducibleCharacter k i z⁻¹ := by
  rw [coeff_eq_inv_card_mul_sum_characterDegree_mul_trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set q : k := (Nat.card G : k) / (TauCeti.characterDegree k i : k)
  rw [map_pow, asAlgebraHom_irreducibleRepresentation_commutatorElement,
    ← Module.End.one_eq_id, smul_pow, one_pow, Algebra.smul_mul_assoc, one_mul,
    map_smul, smul_eq_mul, ← pow_mul]
  change (Nat.card G : k)⁻¹ *
      ((TauCeti.characterDegree k i : k) *
        (q ^ (2 * g) * (TauCeti.irreducibleRepresentation k i).character z⁻¹)) =
    q ^ (2 * (g : ℤ) - 1) * TauCeti.irreducibleCharacter k i z⁻¹
  have hdeg := RepresentationTheory.card_div_characterDegree_zpow_mul_deg k i (2 * (g : ℤ))
  rw [show (2 * (g : ℤ)) = ((2 * g : ℕ) : ℤ) by push_cast; rfl, zpow_natCast] at hdeg
  rw [TauCeti.character_irreducibleRepresentation]
  have hcancel : (Nat.card G : k)⁻¹ * ((TauCeti.characterDegree k i : k) * q ^ (2 * g)) =
      q ^ (2 * (g : ℤ) - 1) := by
    rw [mul_comm (TauCeti.characterDegree k i : k), hdeg,
      inv_mul_cancel_left₀ (Invertible.ne_zero (Nat.card G : k))]
    congr 1
  linear_combination TauCeti.irreducibleCharacter k i z⁻¹ * hcancel

/-- Character-sum count of orientable handle tuples `(α, β) ∈ G^g × G^g` solving
`orientableWord α β Fin.elim0 = z`, valid for every `g : ℕ` and `z : G`. -/
theorem card_orientableWord_eq_sum (g : ℕ) (z : G) :
    (Nat.card {p : (Fin g → G) × (Fin g → G) //
      TauCeti.SurfaceGroup.orientableWord p.1 p.2 Fin.elim0 = z} : k) =
      ∑ i : Fin (Nat.card (ConjClasses G)),
        ((Nat.card G : k) / (TauCeti.characterDegree k i : k)) ^ (2 * (g : ℤ) - 1) *
          TauCeti.irreducibleCharacter k i z⁻¹ := by
  rw [← coeff_commutatorElement_pow, coeff_commutatorElement_pow_eq_sum]

/-- **Frobenius's Commutator Formula**: `#{(a, b) | a⁻¹ b⁻¹ a b = z} = |G| ∑ i, χ_i(z) / d_i`. -/
theorem card_commutator_eq_card_mul_sum_div (z : G) :
    (Nat.card {p : G × G // p.1⁻¹ * p.2⁻¹ * p.1 * p.2 = z} : k) = (Nat.card G : k) *
      ∑ i : Fin (Nat.card (ConjClasses G)),
        TauCeti.irreducibleCharacter k i z / (TauCeti.characterDegree k i : k) := by
  have hinv : ∀ a b : G, (a⁻¹ * b⁻¹ * a * b)⁻¹ = b⁻¹ * a⁻¹ * b * a := fun _ _ ↦ by group
  have hswap : {p : G × G // p.1⁻¹ * p.2⁻¹ * p.1 * p.2 = z} ≃
      {p : G × G // p.1⁻¹ * p.2⁻¹ * p.1 * p.2 = z⁻¹} :=
    ⟨fun ⟨⟨a, b⟩, h⟩ ↦ ⟨(b, a), by rw [← hinv, h]⟩,
     fun ⟨⟨b, a⟩, h⟩ ↦ ⟨(a, b), by rw [← hinv, h, inv_inv]⟩,
     fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
  rw [Nat.card_congr hswap, ← coeff_commutatorElement, ← pow_one (commutatorElement k G),
    coeff_commutatorElement_pow_eq_sum, inv_inv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; norm_num; ring

end AlgClosedFinite

section AlgClosedFintype
variable {k : Type} {G : Type v} [Field k] [IsAlgClosed k] [Group G] [Fintype G]
  [Invertible (Nat.card G : k)]

/-- Central character value of `squareSumElementCenter k G` on an irreducible representation `ρ`. -/
@[simp] theorem centralCharacter_squareSumElementCenter {V : Type w} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : Representation k G V) [ρ.IsIrreducible] :
    TauCeti.Representation.centralCharacter ρ (squareSumElementCenter k G) =
      TauCeti.Representation.frobeniusSchurIndicator ρ *
        ((Nat.card G : k) / (Module.finrank k V : k)) := by
  have hd : (Module.finrank k V : k) ≠ 0 := by
    rw [← ρ.char_one]; exact (Representation.isUnit_char_one ρ).ne_zero
  have htr := TauCeti.Representation.trace_asAlgebraHom_center ρ (squareSumElementCenter k G)
  have htr2 : LinearMap.trace k V (ρ.asAlgebraHom (squareSumElement k G)) =
      (Nat.card G : k) * TauCeti.Representation.frobeniusSchurIndicator ρ := by
    rw [squareSumElement_eq_sum, map_sum, map_sum,
      TauCeti.Representation.frobeniusSchurIndicator_def, ← mul_assoc,
      mul_inv_cancel₀ (Invertible.ne_zero (Nat.card G : k)), one_mul]
    refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [Representation.asAlgebraHom_single, one_smul]; rfl
  refine mul_right_cancel₀ hd ?_
  rw [squareSumElementCenter_coe] at htr; rw [htr.symm.trans htr2]; field_simp

/-- On any finite-dimensional irreducible representation `ρ`, `squareSumElement k G` acts as
`(frobeniusSchurIndicator ρ * (Nat.card G / Module.finrank k V)) • LinearMap.id`. -/
theorem asAlgebraHom_squareSumElement {V : Type w} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : Representation k G V) [ρ.IsIrreducible] :
    ρ.asAlgebraHom (squareSumElement k G) =
      (TauCeti.Representation.frobeniusSchurIndicator ρ *
        ((Nat.card G : k) / (Module.finrank k V : k))) • LinearMap.id := by
  simpa [centralCharacter_squareSumElementCenter] using
    TauCeti.Representation.asAlgebraHom_center ρ (squareSumElementCenter k G)

variable (k)

/-- Scalar action of `squareSumElement k G` on `TauCeti.irreducibleRepresentation k i`. -/
theorem asAlgebraHom_irreducibleRepresentation_squareSumElement
    (i : Fin (Nat.card (ConjClasses G))) :
    (TauCeti.irreducibleRepresentation k i).asAlgebraHom (squareSumElement k G) =
      (TauCeti.frobeniusSchurIndicatorRow k i *
        ((Nat.card G : k) / (TauCeti.characterDegree k i : k))) • LinearMap.id := by
  rw [TauCeti.frobeniusSchurIndicatorRow_def]
  simpa [Module.finrank_fin_fun] using
    asAlgebraHom_squareSumElement (TauCeti.irreducibleRepresentation k i)

/-- Fourier expansion of `(squareSumElement k G ^ (g + 1)).coeff z` for every `g : ℕ` and `z : G`:
`∑ i, frobeniusSchurIndicatorRow k i ^ (g + 1) * (|G| / d_i) ^ g * χ_i(z⁻¹)`. -/
theorem coeff_squareSumElement_pow_succ_eq_sum (g : ℕ) (z : G) :
    (squareSumElement k G ^ (g + 1)).coeff z =
      ∑ i : Fin (Nat.card (ConjClasses G)),
        TauCeti.frobeniusSchurIndicatorRow k i ^ (g + 1) *
          ((Nat.card G : k) / (TauCeti.characterDegree k i : k)) ^ g *
          TauCeti.irreducibleCharacter k i z⁻¹ := by
  rw [coeff_eq_inv_card_mul_sum_characterDegree_mul_trace, Finset.mul_sum]
  have hG : (Nat.card G : k) ≠ 0 := Invertible.ne_zero (Nat.card G : k)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hd : (TauCeti.characterDegree k i : k) ≠ 0 :=
    RepresentationTheory.characterDegree_cast_ne_zero k i
  set q : k := (Nat.card G : k) / (TauCeti.characterDegree k i : k)
  have hqd : (Nat.card G : k)⁻¹ * ((TauCeti.characterDegree k i : k) * q) = 1 := by
    simp only [q]; field_simp
  rw [map_pow, asAlgebraHom_irreducibleRepresentation_squareSumElement,
    ← Module.End.one_eq_id, smul_pow, one_pow, Algebra.smul_mul_assoc, one_mul,
    map_smul, smul_eq_mul]
  change (Nat.card G : k)⁻¹ *
      ((TauCeti.characterDegree k i : k) *
        ((TauCeti.frobeniusSchurIndicatorRow k i * q) ^ (g + 1) *
          (TauCeti.irreducibleRepresentation k i).character z⁻¹)) =
    TauCeti.frobeniusSchurIndicatorRow k i ^ (g + 1) * q ^ g * TauCeti.irreducibleCharacter k i z⁻¹
  rw [TauCeti.character_irreducibleRepresentation, mul_pow, pow_succ q g]
  linear_combination (TauCeti.frobeniusSchurIndicatorRow k i ^ (g + 1) * q ^ g *
    TauCeti.irreducibleCharacter k i z⁻¹) * hqd

/-- Character-sum count of nonorientable crosscap tuples `κ ∈ G^{g + 1}` solving
`nonorientableWord κ Fin.elim0 = z`, valid for every `g : ℕ` and `z : G`. -/
theorem card_nonorientableWord_succ_eq_sum (g : ℕ) (z : G) :
    (Nat.card {κ : Fin (g + 1) → G //
      TauCeti.SurfaceGroup.nonorientableWord κ Fin.elim0 = z} : k) =
      ∑ i : Fin (Nat.card (ConjClasses G)),
        TauCeti.frobeniusSchurIndicatorRow k i ^ (g + 1) *
          ((Nat.card G : k) / (TauCeti.characterDegree k i : k)) ^ g *
          TauCeti.irreducibleCharacter k i z⁻¹ := by
  rw [← coeff_squareSumElement_pow, coeff_squareSumElement_pow_succ_eq_sum]

end AlgClosedFintype
end MonoidAlgebra

/-! ### Surface homomorphism counts and untwisted Dijkgraaf--Witten state sums -/

namespace SurfaceGroup

open TauCeti.SurfaceGroup

/-- **Mednykh--Frobenius Orientable Surface Formula**: `(Nat.card (Orientable g 0 →* G) : k) =
|G| * ∑ i, (|G| / d_i) ^ (2g - 2)` for every `g : ℕ`. -/
theorem card_monoidHom_orientable_eq_card_mul_sum (k : Type u) (G : Type v)
    [Field k] [IsAlgClosed k] [Group G] [Finite G] [Invertible (Nat.card G : k)] (g : ℕ) :
    (Nat.card (Orientable g 0 →* G) : k) = (Nat.card G : k) *
      ∑ i : Fin (Nat.card (ConjClasses G)),
        ((Nat.card G : k) / (TauCeti.characterDegree k i : k)) ^ (2 * (g : ℤ) - 2) := by
  rw [← MonoidAlgebra.coeff_commutatorElement_pow_one,
    MonoidAlgebra.coeff_commutatorElement_pow_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inv_one, TauCeti.irreducibleCharacter_one,
    RepresentationTheory.card_div_characterDegree_zpow_mul_deg k i (2 * (g : ℤ) - 1)]
  congr 2; omega

/-- **Frobenius--Schur Nonorientable Surface Formula**: for any finite group `G` and algebraically
closed `k` with `Invertible (Nat.card G : k)`, `(Nat.card (Nonorientable (g + 1) 0 →* G) : k) =
|G| * ∑ i, ν₂(χ_i) ^ (g + 1) * (|G| / d_i) ^ (g - 1)`. -/
theorem card_monoidHom_nonorientable_succ_eq_card_mul_sum (k : Type) (G : Type v)
    [Field k] [IsAlgClosed k] [Group G] [Fintype G] [Invertible (Nat.card G : k)] (g : ℕ) :
    (Nat.card (Nonorientable (g + 1) 0 →* G) : k) = (Nat.card G : k) *
      ∑ i : Fin (Nat.card (ConjClasses G)),
        TauCeti.frobeniusSchurIndicatorRow k i ^ (g + 1) *
          ((Nat.card G : k) / (TauCeti.characterDegree k i : k)) ^ ((g : ℤ) - 1) := by
  rw [← MonoidAlgebra.coeff_squareSumElement_pow_one,
    MonoidAlgebra.coeff_squareSumElement_pow_succ_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdeg := RepresentationTheory.card_div_characterDegree_zpow_mul_deg k i (g : ℤ)
  rw [zpow_natCast] at hdeg
  rw [inv_one, TauCeti.irreducibleCharacter_one, mul_assoc, hdeg]
  ring

end SurfaceGroup

namespace CategoryTheory.Groupoid

open _root_.CategoryTheory
open scoped PaperLib.SurfaceGroup.Orientable PaperLib.SurfaceGroup.Nonorientable

section PartitionDef
variable (G : Type u₁) (π : Type u₂) [Group G] [Finite G] [Monoid π] [Finite (π →* G)]

/-- **Untwisted Dijkgraaf--Witten Partition Function** $\mathcal{Z}_G(\pi)$ of a monoid `π` with
finite gauge group `G`: the homotopy cardinality of `ActionCategory G (MonoidHom.ConjHom π G)`. -/
noncomputable def dijkgraafWittenPartition : ℚ :=
  homotopyCard (ActionCategory G (MonoidHom.ConjHom π G))

/-- Definitional formula for `dijkgraafWittenPartition G π` as the homotopy cardinality of
`ActionCategory G (MonoidHom.ConjHom π G)`. -/
theorem dijkgraafWittenPartition_def :
    dijkgraafWittenPartition G π = homotopyCard (ActionCategory G (MonoidHom.ConjHom π G)) := by rfl

/-- `dijkgraafWittenPartition G π` evaluates to `(Nat.card (π →* G) : ℚ) / (Nat.card G : ℚ)`. -/
@[simp, grind =] theorem dijkgraafWittenPartition_eq_div :
    dijkgraafWittenPartition G π = (Nat.card (π →* G) : ℚ) / (Nat.card G : ℚ) := by
  rw [dijkgraafWittenPartition_def, homotopyCard_actionCategory,
    Nat.card_congr (MonoidHom.ConjHom.equiv π G)]

/-- Bridge `dijkgraafWittenPartition G π = homotopyCard (SingleObj π ⥤ SingleObj G)`. -/
theorem dijkgraafWittenPartition_eq_homotopyCard_singleObj_functor :
    dijkgraafWittenPartition G π = homotopyCard (SingleObj π ⥤ SingleObj G) := by
  rw [dijkgraafWittenPartition_def,
    homotopyCard_congr (SingleObj.singleObjFunctorEquivalence π G).symm]

/-- Because `1 : π →* G` always exists, `0 < dijkgraafWittenPartition G π`. -/
theorem dijkgraafWittenPartition_pos : 0 < dijkgraafWittenPartition G π := by
  rw [dijkgraafWittenPartition_def, homotopyCard_pos_iff]
  exact ⟨ActionCategory.objEquiv G (MonoidHom.ConjHom π G) ⟨1⟩⟩

end PartitionDef

/-- Invariance of `dijkgraafWittenPartition` across multiplicative equivalences of `G` and `π`. -/
theorem dijkgraafWittenPartition_congr {G₁ G₂ : Type*} {π₁ π₂ : Type*}
    [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
    [Monoid π₁] [Finite (π₁ →* G₁)] [Monoid π₂] [Finite (π₂ →* G₂)]
    (eG : G₁ ≃* G₂) (eπ : π₁ ≃* π₂) :
    dijkgraafWittenPartition G₁ π₁ = dijkgraafWittenPartition G₂ π₂ := by
  have hequiv : (π₁ →* G₁) ≃ (π₂ →* G₂) :=
    { toFun := fun f ↦ (eG : G₁ →* G₂).comp (f.comp (eπ.symm : π₂ →* π₁))
      invFun := fun f ↦ (eG.symm : G₂ →* G₁).comp (f.comp (eπ : π₁ →* π₂))
      left_inv := fun f ↦ by ext x; simp, right_inv := fun f ↦ by ext x; simp }
  rw [dijkgraafWittenPartition_eq_div, dijkgraafWittenPartition_eq_div,
    Nat.card_congr hequiv, Nat.card_congr eG.toEquiv]

/-- **Mednykh--Frobenius Orientable State-Sum Formula** in characteristic zero:
`(dijkgraafWittenPartition G (Orientable g 0) : k) = ∑ i, (|G| / d_i) ^ (2g - 2)`. -/
theorem dijkgraafWittenPartition_orientable_cast (k : Type u) (G : Type v)
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G] (g : ℕ) :
    (dijkgraafWittenPartition G (TauCeti.SurfaceGroup.Orientable g 0) : k) =
      ∑ i : Fin (Nat.card (ConjClasses G)),
        ((Nat.card G : k) / (TauCeti.characterDegree k i : k)) ^ (2 * (g : ℤ) - 2) := by
  have hG : (Nat.card G : k) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [dijkgraafWittenPartition_eq_div, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
    SurfaceGroup.card_monoidHom_orientable_eq_card_mul_sum, mul_div_cancel_left₀ _ hG]

/-- **Frobenius--Schur Nonorientable State-Sum Formula** in characteristic zero:
`(dijkgraafWittenPartition G (Nonorientable (g + 1) 0) : k) =
∑ i, ν₂(χ_i) ^ (g + 1) * (|G| / d_i) ^ (g - 1)`. -/
theorem dijkgraafWittenPartition_nonorientable_succ_cast (k : Type) (G : Type v)
    [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G] (g : ℕ) :
    (dijkgraafWittenPartition G (TauCeti.SurfaceGroup.Nonorientable (g + 1) 0) : k) =
      ∑ i : Fin (Nat.card (ConjClasses G)),
        TauCeti.frobeniusSchurIndicatorRow k i ^ (g + 1) *
          ((Nat.card G : k) / (TauCeti.characterDegree k i : k)) ^ ((g : ℤ) - 1) := by
  have hG : (Nat.card G : k) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [dijkgraafWittenPartition_eq_div, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
    SurfaceGroup.card_monoidHom_nonorientable_succ_eq_card_mul_sum,
    mul_div_cancel_left₀ _ hG]

section LowGenusAndAbelian
variable (G : Type u) [Group G] [Finite G]

/-- **Sphere State Sum**: $\mathcal{Z}_G(S^+(0, 0)) = \lvert G \rvert^{-1}$. -/
theorem dijkgraafWittenPartition_orientable_zero_zero :
    dijkgraafWittenPartition G (TauCeti.SurfaceGroup.Orientable 0 0) = (Nat.card G : ℚ)⁻¹ := by
  rw [dijkgraafWittenPartition_eq_div, SurfaceGroup.Orientable.card_monoidHom_zero_zero,
    Nat.cast_one, one_div]

/-- **Torus State Sum**: $\mathcal{Z}_G(S^+(1, 0)) = \lvert \mathrm{Conj}(G) \rvert$. -/
theorem dijkgraafWittenPartition_orientable_one_zero :
    dijkgraafWittenPartition G (TauCeti.SurfaceGroup.Orientable 1 0) =
      Nat.card (ConjClasses G) := by
  have hG : (Nat.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [dijkgraafWittenPartition_eq_div, SurfaceGroup.Orientable.card_monoidHom_one_zero,
    Nat.cast_mul, mul_div_cancel_left₀ _ hG]

/-- **Real Projective Plane State Sum**: $\mathcal{Z}_G(S^-(1, 0)) = \#\{c^2 = 1\} / |G|$. -/
theorem dijkgraafWittenPartition_nonorientable_one_zero :
    dijkgraafWittenPartition G (TauCeti.SurfaceGroup.Nonorientable 1 0) =
      (Nat.card {c : G // c ^ 2 = 1} : ℚ) / (Nat.card G : ℚ) := by
  rw [dijkgraafWittenPartition_eq_div, SurfaceGroup.Nonorientable.card_monoidHom_one_zero]

end LowGenusAndAbelian

/-- **Finite Abelian Orientable State Sum**: $\mathcal{Z}_A(S^+(g, 0)) = |A|^{2g - 1}$. -/
theorem dijkgraafWittenPartition_orientable_of_commGroup (A : Type u) [CommGroup A] [Finite A]
    (g : ℕ) : dijkgraafWittenPartition A (TauCeti.SurfaceGroup.Orientable g 0) =
      (Nat.card A : ℚ) ^ (2 * (g : ℤ) - 1) := by
  have hA : (Nat.card A : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [dijkgraafWittenPartition_eq_div, SurfaceGroup.Orientable.card_monoidHom_of_commGroup,
    Nat.cast_pow, zpow_sub₀ hA, zpow_one,
    show (2 * (g : ℤ)) = ((2 * g : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]

private theorem dijkgraafWittenPartition_orientable_of_degrees_eight {G : Type*} [Group G]
    [Finite G] (hcard : Nat.card G = 8)
    (hdeg : ∃ e : Fin 5 ≃ Fin (Nat.card (ConjClasses G)),
      ∀ j : Fin 5, TauCeti.characterDegree ℂ (G := G) (e j) = (![1, 1, 1, 1, 2] : Fin 5 → ℕ) j)
    (g : ℕ) : dijkgraafWittenPartition G (TauCeti.SurfaceGroup.Orientable g 0) =
      4 * (8 : ℚ) ^ (2 * (g : ℤ) - 2) + (4 : ℚ) ^ (2 * (g : ℤ) - 2) := by
  refine Rat.cast_injective (α := ℂ) ?_
  rw [dijkgraafWittenPartition_orientable_cast ℂ G g]
  obtain ⟨e, he⟩ := hdeg
  have hcC : (Nat.card G : ℂ) = 8 := by rw [hcard]; norm_num
  rw [← Fintype.sum_equiv e
    (fun j ↦ ((8 : ℂ) / ((![1, 1, 1, 1, 2] : Fin 5 → ℕ) j : ℂ)) ^ (2 * (g : ℤ) - 2))
    (fun i ↦ ((Nat.card G : ℂ) / (TauCeti.characterDegree ℂ i : ℂ)) ^ (2 * (g : ℤ) - 2))
    (fun j ↦ by rw [hcC, he j]), Fin.sum_univ_five]
  rw [show ((![1, 1, 1, 1, 2] : Fin 5 → ℕ) 0 : ℂ) = 1 by norm_num,
    show ((![1, 1, 1, 1, 2] : Fin 5 → ℕ) 1 : ℂ) = 1 by norm_num,
    show ((![1, 1, 1, 1, 2] : Fin 5 → ℕ) 2 : ℂ) = 1 by norm_num,
    show ((![1, 1, 1, 1, 2] : Fin 5 → ℕ) 3 : ℂ) = 1 by norm_num,
    show ((![1, 1, 1, 1, 2] : Fin 5 → ℕ) 4 : ℂ) = 2 by norm_num,
    div_one, show ((8 : ℂ) / (2 : ℂ)) = (4 : ℂ) by norm_num]
  push_cast; ring

/-- Orientable state sum of `DihedralGroup 4` ($D_4$): `4 * 8 ^ (2g - 2) + 4 ^ (2g - 2)`. -/
theorem dijkgraafWittenPartition_dihedralGroupFour_orientable (g : ℕ) :
    dijkgraafWittenPartition (DihedralGroup 4) (TauCeti.SurfaceGroup.Orientable g 0) =
      4 * (8 : ℚ) ^ (2 * (g : ℤ) - 2) + (4 : ℚ) ^ (2 * (g : ℤ) - 2) :=
  dijkgraafWittenPartition_orientable_of_degrees_eight DihedralGroup.nat_card
    RepresentationTheory.exists_equiv_characterDegree_dihedralGroupFour g

/-- Orientable state sum of `QuaternionGroup 2` ($Q_8$): `4 * 8 ^ (2g - 2) + 4 ^ (2g - 2)`. -/
theorem dijkgraafWittenPartition_quaternionGroupTwo_orientable (g : ℕ) :
    dijkgraafWittenPartition (QuaternionGroup 2) (TauCeti.SurfaceGroup.Orientable g 0) =
      4 * (8 : ℚ) ^ (2 * (g : ℤ) - 2) + (4 : ℚ) ^ (2 * (g : ℤ) - 2) :=
  dijkgraafWittenPartition_orientable_of_degrees_eight
    (Nat.card_eq_fintype_card.trans QuaternionGroup.card)
    RepresentationTheory.exists_equiv_characterDegree_quaternionGroupTwo g

/-- **Isospectral Orientable Coincidence of $D_4$ and $Q_8$** at every genus `g : ℕ`. -/
theorem dijkgraafWittenPartition_dihedralGroupFour_orientable_eq (g : ℕ) :
    dijkgraafWittenPartition (DihedralGroup 4) (TauCeti.SurfaceGroup.Orientable g 0) =
      dijkgraafWittenPartition (QuaternionGroup 2) (TauCeti.SurfaceGroup.Orientable g 0) := by
  rw [dijkgraafWittenPartition_dihedralGroupFour_orientable,
    dijkgraafWittenPartition_quaternionGroupTwo_orientable]

/-- On `Nonorientable 1 0`, `DihedralGroup 4` has `6` solutions to `c ^ 2 = 1`, giving `3 / 4`. -/
theorem dijkgraafWittenPartition_dihedralGroupFour_nonorientable_one_zero :
    dijkgraafWittenPartition (DihedralGroup 4) (TauCeti.SurfaceGroup.Nonorientable 1 0) =
      3 / 4 := by
  rw [dijkgraafWittenPartition_nonorientable_one_zero, DihedralGroup.nat_card,
    show Nat.card {c : DihedralGroup 4 // c ^ 2 = 1} = 6 by rw [Nat.card_eq_fintype_card]; decide]
  norm_num

/-- On `Nonorientable 1 0`, `QuaternionGroup 2` has `2` solutions to `c ^ 2 = 1`, giving `1 / 4`. -/
theorem dijkgraafWittenPartition_quaternionGroupTwo_nonorientable_one_zero :
    dijkgraafWittenPartition (QuaternionGroup 2) (TauCeti.SurfaceGroup.Nonorientable 1 0) =
      1 / 4 := by
  rw [dijkgraafWittenPartition_nonorientable_one_zero,
    show Nat.card {c : QuaternionGroup 2 // c ^ 2 = 1} = 2 by rw [Nat.card_eq_fintype_card]; decide,
    Nat.card_eq_fintype_card, QuaternionGroup.card]
  norm_num

/-- **Nonorientable State-Sum Separation of $D_4$ and $Q_8$** on `Nonorientable 1 0`. -/
theorem dijkgraafWittenPartition_dihedralGroupFour_nonorientable_one_zero_ne :
    dijkgraafWittenPartition (DihedralGroup 4) (TauCeti.SurfaceGroup.Nonorientable 1 0) ≠
      dijkgraafWittenPartition (QuaternionGroup 2) (TauCeti.SurfaceGroup.Nonorientable 1 0) := by
  rw [dijkgraafWittenPartition_dihedralGroupFour_nonorientable_one_zero,
    dijkgraafWittenPartition_quaternionGroupTwo_nonorientable_one_zero]; norm_num

end CategoryTheory.Groupoid

namespace SurfaceGroup

open TauCeti.SurfaceGroup

/-- **All-Genus Orientable Homomorphism Coincidence of $D_4$ and $Q_8$** at every `g : ℕ`. -/
theorem card_monoidHom_orientable_dihedralGroupFour_eq_quaternionGroupTwo (g : ℕ) :
    Nat.card (Orientable g 0 →* DihedralGroup 4) =
      Nat.card (Orientable g 0 →* QuaternionGroup 2) := by
  have hZ := CategoryTheory.Groupoid.dijkgraafWittenPartition_dihedralGroupFour_orientable_eq g
  rw [CategoryTheory.Groupoid.dijkgraafWittenPartition_eq_div,
    CategoryTheory.Groupoid.dijkgraafWittenPartition_eq_div] at hZ
  have hD : (Nat.card (DihedralGroup 4) : ℚ) = 8 := by rw [DihedralGroup.nat_card]; norm_num
  have hQ : (Nat.card (QuaternionGroup 2) : ℚ) = 8 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]; norm_num
  rw [hD, hQ, div_left_inj₀ (by norm_num : (8 : ℚ) ≠ 0)] at hZ
  exact_mod_cast hZ

end SurfaceGroup

end PaperLib
