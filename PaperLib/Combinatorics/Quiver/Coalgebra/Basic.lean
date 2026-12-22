module

public import PaperLib.Combinatorics.Quiver.Coalgebra.Deconcat
public import Mathlib.RingTheory.Coalgebra.GroupLike

/-!
# The Path Coalgebra of a Quiver

This module constructs the path coalgebra `Quiver.PathCoalgebra R V` of an arbitrary
universe-polymorphic quiver `V` over a commutative semiring `R`, endowed with its free `R`-module
basis indexed by `TauCeti.Quiver.TotalPath V`, length-`0` counit, and path-deconcatenation
coproduct.

Unlike the unital path algebra `kQ`, which requires vertex finiteness to form `1 = ∑ v, e_v`,
every directed path of length `n` admits only `n + 1` prefix-suffix splittings regardless of vertex
or arrow cardinalities. Consequently, `Quiver.PathCoalgebra R V` is a coassociative, counital
`R`-coalgebra for any `[CommSemiring R]` and any `[Quiver V]`, with group-like vertex elements and
skew-primitive arrow elements.

## Main declarations

* `Quiver.PathCoalgebra`, `Quiver.PathCoalgebra.single`, `Quiver.PathCoalgebra.ofPath`,
  `Quiver.PathCoalgebra.ofVertex`, `Quiver.PathCoalgebra.ofArrow`, `Quiver.PathCoalgebra.basis`:
  carrier, canonical basis, linear independence, and `[Nontrivial]` instance.
* `Quiver.PathCoalgebra.counit`, `Quiver.PathCoalgebra.comul`,
  `Quiver.PathCoalgebra.instCoalgebraStruct`, `Quiver.PathCoalgebra.instCoalgebra`:
  counit, path-deconcatenation coproduct, and coassociative counital `Coalgebra` structure.
* `Quiver.PathCoalgebra.isGroupLikeElem_ofVertex`, `Quiver.PathCoalgebra.comul_ofArrow`,
  `Quiver.PathCoalgebra.comul_ofTwoArrows`,
  `Quiver.PathCoalgebra.not_isGroupLikeElem_ofPath_of_length_pos`,
  `Quiver.PathCoalgebra.not_isGroupLikeElem_ofArrow`: explicit degree-`0`, degree-`1`, and
  degree-`2` coproduct and group-like characterizations.

## References

* Yang Mo, *The structure of simply colored coalgebras*, arXiv:2301.08462 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped TensorProduct

universe v u w

namespace Quiver

/-- The path coalgebra of a quiver `V` over `R`: the free `R`-module on `TauCeti.Quiver.TotalPath V`
equipped with the length-`0` counit and path-deconcatenation coproduct. Defined as a semireducible
carrier so `Coalgebra R (PathCoalgebra R V)` resolves uniquely to path deconcatenation rather than
`Finsupp.instCoalgebra`. -/
def PathCoalgebra (R : Type w) (V : Type u) [Zero R] [Quiver.{v} V] : Type _ :=
  TauCeti.Quiver.TotalPath V →₀ R

namespace PathCoalgebra

section AddCommMonoid

variable {R : Type w} {V : Type u} [AddCommMonoid R] [Quiver.{v} V]

/-- Additive commutative monoid structure on `PathCoalgebra R V`. -/
noncomputable instance instAddCommMonoid : AddCommMonoid (PathCoalgebra R V) where
  __ := (inferInstance : AddCommMonoid (TauCeti.Quiver.TotalPath V →₀ R))
  nsmul := fun n f ↦ (inferInstance : SMul ℕ (TauCeti.Quiver.TotalPath V →₀ R)).smul n f

/-- Default zero element of `PathCoalgebra R V`. -/
noncomputable instance instInhabited : Inhabited (PathCoalgebra R V) := ⟨0⟩

/-- Scalar multiple `c • [x]` of the basis element attached to an indexed path `x`. -/
noncomputable def single (x : TauCeti.Quiver.TotalPath V) (c : R) : PathCoalgebra R V :=
  Finsupp.single x c

/-- Scaling any path basis element by `0` gives `0` in `PathCoalgebra R V`. -/
@[simp, grind =] theorem single_zero (x : TauCeti.Quiver.TotalPath V) :
    (single x (0 : R) : PathCoalgebra R V) = 0 := Finsupp.single_zero x

/-- `PathCoalgebra.single x` is additive in the scalar coefficient. -/
theorem single_add (x : TauCeti.Quiver.TotalPath V) (c d : R) :
    (single x (c + d) : PathCoalgebra R V) = single x c + single x d := Finsupp.single_add x c d

/-- Linear induction principle on `PathCoalgebra R V`. -/
@[elab_as_elim] theorem induction_linear {motive : PathCoalgebra R V → Prop}
    (z : PathCoalgebra R V) (zero : motive 0) (add : ∀ f g, motive f → motive g → motive (f + g))
    (single : ∀ x c, motive (PathCoalgebra.single x c)) : motive z :=
  Finsupp.induction_linear (motive := motive) z zero add single

end AddCommMonoid

/-- Additive commutative group structure on `PathCoalgebra R V` over a ring of coefficients. -/
noncomputable instance instAddCommGroup {R : Type w} {V : Type u} [AddCommGroup R] [Quiver.{v} V] :
    AddCommGroup (PathCoalgebra R V) where
  __ := (inferInstance : AddCommGroup (TauCeti.Quiver.TotalPath V →₀ R))
  nsmul := fun n f ↦ (inferInstance : SMul ℕ (TauCeti.Quiver.TotalPath V →₀ R)).smul n f
  zsmul := fun n f ↦ (inferInstance : SMul ℤ (TauCeti.Quiver.TotalPath V →₀ R)).smul n f

section ModuleAndBasis

variable {R : Type w} {V : Type u} [Semiring R] [Quiver.{v} V]

/-- `R`-module structure on `PathCoalgebra R V`. -/
noncomputable instance instModule : Module R (PathCoalgebra R V) where
  __ := (inferInstance : Module R (TauCeti.Quiver.TotalPath V →₀ R))
  smul := fun r f ↦ (inferInstance : SMul R (TauCeti.Quiver.TotalPath V →₀ R)).smul r f

/-- Left scalar multiplication on `PathCoalgebra.single x c` multiplies the coefficient by `r`. -/
@[simp, grind =] theorem smul_single (r : R) (x : TauCeti.Quiver.TotalPath V) (c : R) :
    r • (single x c : PathCoalgebra R V) = single x (r * c) := Finsupp.smul_single r x c

variable (R) in
/-- Canonical basis element `[x]` of `PathCoalgebra R V` attached to a total path `x`. -/
noncomputable def ofPath (x : TauCeti.Quiver.TotalPath V) : PathCoalgebra R V := single x 1

/-- Defining equation for `Quiver.PathCoalgebra.ofPath`. -/
theorem ofPath_def (x : TauCeti.Quiver.TotalPath V) : ofPath R x = single x (1 : R) := rfl

/-- Express `single x c` as the scalar multiple `c • ofPath R x`. -/
theorem single_eq_smul_ofPath (x : TauCeti.Quiver.TotalPath V) (c : R) :
    single x c = c • ofPath R x := by rw [ofPath_def, smul_single, mul_one]

variable (R) in
/-- Stationary degree-`0` basis element `[e_v]` attached to a vertex `v : V`. -/
noncomputable def ofVertex (v : V) : PathCoalgebra R V := ofPath R ⟨v, v, Path.nil⟩

/-- Defining equation for `Quiver.PathCoalgebra.ofVertex`. -/
theorem ofVertex_def (v : V) : ofVertex R v = ofPath R ⟨v, v, Path.nil⟩ := rfl

variable (R) in
/-- Degree-`1` basis element `[e]` attached to an arrow `e : a ⟶ b`. -/
noncomputable def ofArrow {a b : V} (e : a ⟶ b) : PathCoalgebra R V := ofPath R ⟨a, b, e.toPath⟩

/-- Defining equation for `Quiver.PathCoalgebra.ofArrow`. -/
theorem ofArrow_def {a b : V} (e : a ⟶ b) : ofArrow R e = ofPath R ⟨a, b, e.toPath⟩ := rfl

variable (R V) in
/-- Canonical `R`-basis of `PathCoalgebra R V` indexed by `TauCeti.Quiver.TotalPath V`. -/
noncomputable def basis : Module.Basis (TauCeti.Quiver.TotalPath V) R (PathCoalgebra R V) :=
  Finsupp.basisSingleOne

/-- `PathCoalgebra R V` is free over `R`. -/
noncomputable instance instModuleFree : Module.Free R (PathCoalgebra R V) :=
  Module.Free.of_basis (basis R V)

/-- Defining equation for `Quiver.PathCoalgebra.basis`. -/
theorem basis_def :
    (basis R V : Module.Basis (TauCeti.Quiver.TotalPath V) R (PathCoalgebra R V)) =
      Finsupp.basisSingleOne := rfl

/-- Evaluating `basis R V` on a total path `x` yields `ofPath R x`. -/
@[simp, grind =] theorem basis_apply (x : TauCeti.Quiver.TotalPath V) : basis R V x = ofPath R x :=
  congrFun Finsupp.coe_basisSingleOne x

/-- The coordinate representation of `single x c` in `basis R V` is `Finsupp.single x c`. -/
@[simp, grind =] theorem basis_repr_single (x : TauCeti.Quiver.TotalPath V) (c : R) :
    (basis R V).repr (single x c) = Finsupp.single x c := by
  rw [single_eq_smul_ofPath, map_smul, ← basis_apply, Module.Basis.repr_self,
    Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The coordinate representation of `ofPath R x` in `basis R V` is `Finsupp.single x 1`. -/
@[simp, grind =] theorem basis_repr_ofPath (x : TauCeti.Quiver.TotalPath V) :
    (basis R V).repr (ofPath R x) = Finsupp.single x 1 := basis_repr_single x 1

/-- The coordinate representation of `ofVertex R v` in `basis R V`. -/
@[simp, grind =] theorem basis_repr_ofVertex (v : V) :
    (basis R V).repr (ofVertex R v) = Finsupp.single ⟨v, v, Path.nil⟩ 1 :=
  basis_repr_ofPath ⟨v, v, Path.nil⟩

/-- The coordinate representation of `ofArrow R e` in `basis R V`. -/
@[simp, grind =] theorem basis_repr_ofArrow {a b : V} (e : a ⟶ b) :
    (basis R V).repr (ofArrow R e) = Finsupp.single ⟨a, b, e.toPath⟩ 1 :=
  basis_repr_ofPath ⟨a, b, e.toPath⟩

/-- The path basis elements `ofPath R` are `R`-linearly independent. -/
theorem linearIndependent_ofPath :
    LinearIndependent R (ofPath R : TauCeti.Quiver.TotalPath V → PathCoalgebra R V) := by
  simpa only [funext basis_apply] using (basis R V).linearIndependent

/-- Over a nontrivial semiring `R`, the canonical path embedding `ofPath R` is injective. -/
theorem ofPath_injective [Nontrivial R] :
    Function.Injective (ofPath R : TauCeti.Quiver.TotalPath V → PathCoalgebra R V) := by
  rw [← funext basis_apply]; exact (basis R V).injective

/-- Over a nontrivial semiring `R`, every vertex basis element `ofVertex R v` is nonzero. -/
theorem ofVertex_ne_zero [Nontrivial R] (v : V) : ofVertex R v ≠ 0 := by
  rw [ofVertex_def, ← basis_apply]; exact (basis R V).ne_zero _

/-- Over a nontrivial semiring `R`, every arrow basis element `ofArrow R e` is nonzero. -/
theorem ofArrow_ne_zero [Nontrivial R] {a b : V} (e : a ⟶ b) : ofArrow R e ≠ 0 := by
  rw [ofArrow_def, ← basis_apply]; exact (basis R V).ne_zero _

/-- `PathCoalgebra R V` is nontrivial whenever `R` is nontrivial and `V` is nonempty. -/
instance instNontrivial [Nontrivial R] [Nonempty V] : Nontrivial (PathCoalgebra R V) :=
  let ⟨v⟩ := ‹Nonempty V›
  ⟨⟨ofVertex R v, 0, ofVertex_ne_zero v⟩⟩

end ModuleAndBasis

/-! ### Counit, deconcatenation coproduct, and `Coalgebra` instance -/

section Coalgebra

variable {R : Type w} {V : Type u} [CommSemiring R] [Quiver.{v} V]

variable (R V) in
/-- Counit `ε : PathCoalgebra R V →ₗ[R] R` (`1` on length-`0` paths, `0` on length `≥ 1`). -/
protected noncomputable def counit : PathCoalgebra R V →ₗ[R] R :=
  (basis R V).constr R fun x ↦ if x.2.2.length = 0 then 1 else 0

/-- Defining equation for `Quiver.PathCoalgebra.counit`. -/
theorem counit_def :
    PathCoalgebra.counit R V =
      (basis R V).constr R fun x ↦ if x.2.2.length = 0 then (1 : R) else 0 := rfl

variable (R V) in
/-- Deconcatenation coproduct `Δ` summing `[δ^L_{i, j}(x)] ⊗ₜ [δ^R_{i, j}(x)]` over
`(i, j) ∈ Finset.antidiagonal x.2.2.length`. -/
protected noncomputable def comul :
    PathCoalgebra R V →ₗ[R] PathCoalgebra R V ⊗[R] PathCoalgebra R V :=
  (basis R V).constr R fun x ↦
    ∑ ij ∈ (Finset.antidiagonal x.2.2.length).attach,
      ofPath R (x.deconcatLeft ij.val.1 ij.val.2 (Finset.mem_antidiagonal.mp ij.property)) ⊗ₜ[R]
        ofPath R (x.deconcatRight ij.val.1 ij.val.2 (Finset.mem_antidiagonal.mp ij.property))

/-- Defining equation for `Quiver.PathCoalgebra.comul`. -/
theorem comul_def :
    PathCoalgebra.comul R V =
      (basis R V).constr R fun x ↦
        ∑ ij ∈ (Finset.antidiagonal x.2.2.length).attach,
          ofPath R (x.deconcatLeft ij.val.1 ij.val.2 (Finset.mem_antidiagonal.mp ij.property)) ⊗ₜ[R]
            ofPath R (x.deconcatRight ij.val.1 ij.val.2
                (Finset.mem_antidiagonal.mp ij.property)) := rfl

/-- `CoalgebraStruct` instance on `PathCoalgebra R V`. -/
noncomputable instance instCoalgebraStruct : CoalgebraStruct R (PathCoalgebra R V) where
  comul := PathCoalgebra.comul R V
  counit := PathCoalgebra.counit R V

/-- Counit evaluation on a path basis element `ofPath R x`. -/
@[simp, grind =] theorem counit_ofPath (x : TauCeti.Quiver.TotalPath V) :
    Coalgebra.counit (R := R) (ofPath R x) = if x.2.2.length = 0 then 1 else 0 := by
  simpa only [Coalgebra.counit, instCoalgebraStruct, counit_def, basis_apply] using
    (basis R V).constr_basis R (fun y ↦ if y.2.2.length = 0 then (1 : R) else 0) x

/-- Counit evaluation on a scaled basis element `single x c`. -/
@[simp, grind =] theorem counit_single (x : TauCeti.Quiver.TotalPath V) (c : R) :
    Coalgebra.counit (R := R) (single x c) = if x.2.2.length = 0 then c else 0 := by
  rw [single_eq_smul_ofPath, map_smul, counit_ofPath, smul_eq_mul]; split_ifs <;> simp

/-- Deconcatenation coproduct formula on a path basis element `ofPath R x`. -/
theorem comul_ofPath (x : TauCeti.Quiver.TotalPath V) :
    Coalgebra.comul (R := R) (ofPath R x) =
      ∑ ij ∈ (Finset.antidiagonal x.2.2.length).attach,
        ofPath R (x.deconcatLeft ij.val.1 ij.val.2 (Finset.mem_antidiagonal.mp ij.property)) ⊗ₜ[R]
          ofPath R (x.deconcatRight ij.val.1 ij.val.2
              (Finset.mem_antidiagonal.mp ij.property)) := by
  simpa only [Coalgebra.comul, instCoalgebraStruct, comul_def, basis_apply] using
    (basis R V).constr_basis R _ x

/-- Deconcatenation coproduct formula on a scaled basis element `single x c`. -/
theorem comul_single (x : TauCeti.Quiver.TotalPath V) (c : R) :
    Coalgebra.comul (R := R) (single x c) =
      c • ∑ ij ∈ (Finset.antidiagonal x.2.2.length).attach,
        ofPath R (x.deconcatLeft ij.val.1 ij.val.2 (Finset.mem_antidiagonal.mp ij.property)) ⊗ₜ[R]
          ofPath R (x.deconcatRight ij.val.1 ij.val.2
              (Finset.mem_antidiagonal.mp ij.property)) := by
  rw [single_eq_smul_ofPath, map_smul, comul_ofPath]

private theorem comul_ofPath_eq_sum_range {a b : V} (p : Path a b) :
    Coalgebra.comul (R := R) (ofPath R ⟨a, b, p⟩) =
      ∑ j ∈ Finset.range (p.length + 1),
        if hj : j ≤ p.length then
          ofPath R ⟨a, (p.splitRight j hj).1, (p.splitRight j hj).2.1⟩ ⊗ₜ[R]
            ofPath R ⟨(p.splitRight j hj).1, b, (p.splitRight j hj).2.2⟩
        else 0 := by
  rw [comul_ofPath]; symm
  refine Finset.sum_bij
    (fun j hj ↦ ⟨(p.length - j, j),
      Finset.mem_antidiagonal.mpr (by dsimp only; have := Finset.mem_range.mp hj; omega)⟩)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ h ↦ (Prod.ext_iff.mp (Subtype.mk.inj h)).2) ?_ ?_
  · rintro ⟨⟨i, j⟩, hij⟩ _
    have hsum : i + j = p.length := Finset.mem_antidiagonal.mp hij
    exact ⟨j, Finset.mem_range.mpr (by omega), Subtype.ext (Prod.ext (by dsimp only; omega) rfl)⟩
  · intro j hj
    have hle : j ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [hle, ↓reduceDIte]
    rw [TauCeti.Quiver.TotalPath.deconcatLeft_def, TauCeti.Quiver.TotalPath.deconcatRight_def]

private theorem rTensor_counit_comul_ofPath (x : TauCeti.Quiver.TotalPath V) :
    (Coalgebra.counit (R := R)).rTensor (PathCoalgebra R V) (Coalgebra.comul (ofPath R x)) =
      1 ⊗ₜ[R] ofPath R x := by
  obtain ⟨a, b, p⟩ := x
  rw [comul_ofPath_eq_sum_range, map_sum, Finset.sum_eq_single p.length]
  · rw [dite_eq_left le_rfl, Path.splitRight_self]; simp
  · intro j hj hne
    have hle : j ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : p.length - j ≠ 0 := by omega
    simp [hle, hsub]
  · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hmem

private theorem lTensor_counit_comul_ofPath (x : TauCeti.Quiver.TotalPath V) :
    (Coalgebra.counit (R := R)).lTensor (PathCoalgebra R V) (Coalgebra.comul (ofPath R x)) =
      ofPath R x ⊗ₜ[R] 1 := by
  obtain ⟨a, b, p⟩ := x
  rw [comul_ofPath_eq_sum_range, map_sum, Finset.sum_eq_single 0]
  · rw [dite_eq_left (Nat.zero_le _), Path.splitRight_zero]; simp
  · intro j hj hne
    have hle : j ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp [hle, hne]
  · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) hmem

private noncomputable def appendArrow [DecidableEq V] {b c : V} (e : b ⟶ c) :
    PathCoalgebra R V →ₗ[R] PathCoalgebra R V :=
  (basis R V).constr R fun y ↦
    if hy : y.2.1 = b then ofPath R ⟨y.1, c, (hy ▸ y.2.2).cons e⟩ else 0

private theorem appendArrow_ofPath [DecidableEq V] {b c : V} (e : b ⟶ c)
    (y : TauCeti.Quiver.TotalPath V) :
    appendArrow (R := R) e (ofPath R y) =
      if hy : y.2.1 = b then ofPath R ⟨y.1, c, (hy ▸ y.2.2).cons e⟩ else 0 := by
  rw [← basis_apply, appendArrow, Module.Basis.constr_basis]

private theorem comul_ofPath_cons [DecidableEq V] {a b c : V} (p : Path a b) (e : b ⟶ c) :
    Coalgebra.comul (R := R) (ofPath R ⟨a, c, p.cons e⟩) =
      ofPath R ⟨a, c, p.cons e⟩ ⊗ₜ[R] ofVertex R c +
        ((appendArrow (R := R) e).lTensor (PathCoalgebra R V))
          (Coalgebra.comul (R := R) (ofPath R ⟨a, b, p⟩)) := by
  rw [comul_ofPath_eq_sum_range (p.cons e), Finset.sum_range_succ']
  conv_lhs => rw [add_comm]
  rw [comul_ofPath_eq_sum_range p, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hle : j ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hle' : j + 1 ≤ (p.cons e).length := Nat.succ_le_succ hle
  simp only [hle, hle', ↓reduceDIte, LinearMap.lTensor_tmul, appendArrow_ofPath,
    Path.splitRight_cons_succ]

private theorem coassoc_ofPath (x : TauCeti.Quiver.TotalPath V) :
    TensorProduct.assoc R (PathCoalgebra R V) (PathCoalgebra R V) (PathCoalgebra R V)
        ((Coalgebra.comul (R := R)).rTensor (PathCoalgebra R V) (Coalgebra.comul (ofPath R x))) =
      (Coalgebra.comul (R := R)).lTensor (PathCoalgebra R V) (Coalgebra.comul (ofPath R x)) := by
  classical
  obtain ⟨a, b, p⟩ := x
  induction p with
  | nil =>
    have hnil : Coalgebra.comul (R := R) (ofPath R ⟨a, a, Path.nil⟩) =
        ofPath R ⟨a, a, Path.nil⟩ ⊗ₜ[R] ofPath R ⟨a, a, Path.nil⟩ := by
      rw [comul_ofPath_eq_sum_range]; erw [Finset.sum_range_one]
      rw [dite_eq_left (Nat.zero_le _), Path.splitRight_zero]
    simp [hnil]
  | @cons b c p e ih =>
    let appendE : PathCoalgebra R V →ₗ[R] PathCoalgebra R V := appendArrow (R := R) e
    have hstep (u : PathCoalgebra R V) :
        Coalgebra.comul (R := R) (appendE u) =
          appendE u ⊗ₜ[R] ofVertex R c +
            appendE.lTensor (PathCoalgebra R V) (Coalgebra.comul u) := by
      induction u using induction_linear with
      | zero => simp
      | add f g ihf ihg =>
        rw [map_add, map_add, map_add, map_add, ihf, ihg, TensorProduct.add_tmul]; abel
      | single y r =>
        rw [single_eq_smul_ofPath, map_smul, map_smul, ← TensorProduct.smul_tmul', map_smul,
          map_smul, ← smul_add]
        congr 1
        obtain ⟨s, t, q⟩ := y
        by_cases ht : t = b
        · subst ht
          simp only [appendE, appendArrow_ofPath, ↓reduceDIte]
          exact comul_ofPath_cons q e
        · have hkill : appendE.lTensor (PathCoalgebra R V) (Coalgebra.comul (ofPath R ⟨s, t, q⟩)) =
              0 := by
            rw [comul_ofPath_eq_sum_range q, map_sum]
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hle : j ≤ q.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            simp [hle, appendE, appendArrow_ofPath, ht]
          simp [appendE, appendArrow_ofPath, ht, hkill]
    have hcomul_vertex : Coalgebra.comul (R := R) (ofVertex R c) =
        ofVertex R c ⊗ₜ[R] ofVertex R c := by
      rw [ofVertex_def, comul_ofPath_eq_sum_range]; erw [Finset.sum_range_one]
      rw [dite_eq_left (Nat.zero_le _), Path.splitRight_zero]
    have hcons : Coalgebra.comul (R := R) (ofPath R ⟨a, c, p.cons e⟩) =
        ofPath R ⟨a, c, p.cons e⟩ ⊗ₜ[R] ofVertex R c +
          appendE.lTensor (PathCoalgebra R V) (Coalgebra.comul (ofPath R ⟨a, b, p⟩)) :=
      comul_ofPath_cons p e
    have hlTensor_step :
        (Coalgebra.comul (R := R)).lTensor (PathCoalgebra R V) ∘ₗ
          appendE.lTensor (PathCoalgebra R V) =
          ((TensorProduct.mk R _ _).flip (ofVertex R c)).lTensor (PathCoalgebra R V) ∘ₗ
            appendE.lTensor (PathCoalgebra R V) +
            (appendE.lTensor (PathCoalgebra R V)).lTensor (PathCoalgebra R V) ∘ₗ
              (Coalgebra.comul (R := R)).lTensor (PathCoalgebra R V) := by
      ext u w; simp [hstep w, TensorProduct.tmul_add]
    rw [hcons, map_add, map_add, map_add]
    simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.add_tmul,
      map_add, TensorProduct.assoc_tmul, hcons, hcomul_vertex]
    have hrTensor_comm :
        TensorProduct.assoc R (PathCoalgebra R V) (PathCoalgebra R V) (PathCoalgebra R V)
          ((Coalgebra.comul (R := R)).rTensor (PathCoalgebra R V)
            (appendE.lTensor (PathCoalgebra R V) (Coalgebra.comul (ofPath R ⟨a, b, p⟩)))) =
          (appendE.lTensor (PathCoalgebra R V)).lTensor (PathCoalgebra R V)
            (TensorProduct.assoc R (PathCoalgebra R V) (PathCoalgebra R V) (PathCoalgebra R V)
              ((Coalgebra.comul (R := R)).rTensor (PathCoalgebra R V)
                (Coalgebra.comul (ofPath R ⟨a, b, p⟩)))) := by
      have hmap :
          (TensorProduct.assoc R (PathCoalgebra R V) (PathCoalgebra R V)
              (PathCoalgebra R V)).toLinearMap ∘ₗ
            (Coalgebra.comul (R := R)).rTensor (PathCoalgebra R V) ∘ₗ
              appendE.lTensor (PathCoalgebra R V) =
            (appendE.lTensor (PathCoalgebra R V)).lTensor (PathCoalgebra R V) ∘ₗ
              (TensorProduct.assoc R (PathCoalgebra R V) (PathCoalgebra R V)
                (PathCoalgebra R V)).toLinearMap ∘ₗ
                (Coalgebra.comul (R := R)).rTensor (PathCoalgebra R V) := by
        refine TensorProduct.ext' fun u w ↦ ?_
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.lTensor_tmul,
          LinearMap.rTensor_tmul]
        refine TensorProduct.inductionOn (Coalgebra.comul (R := R) u)
          (fun x₁ x₂ ↦ rfl) fun z₁ z₂ hz₁ hz₂ ↦ ?_
        simp only [TensorProduct.add_tmul, map_add, hz₁, hz₂]
      exact LinearMap.congr_fun hmap (Coalgebra.comul (ofPath R ⟨a, b, p⟩))
    have hassoc_tmul (z : PathCoalgebra R V ⊗[R] PathCoalgebra R V) :
        TensorProduct.assoc R (PathCoalgebra R V) (PathCoalgebra R V) (PathCoalgebra R V)
          (z ⊗ₜ[R] ofVertex R c) =
          (((TensorProduct.mk R (PathCoalgebra R V) (PathCoalgebra R V)).flip
            (ofVertex R c)).lTensor (PathCoalgebra R V)) z := by
      refine TensorProduct.inductionOn z (fun x₁ x₂ ↦ rfl) fun z₁ z₂ hz₁ hz₂ ↦ ?_
      simp only [TensorProduct.add_tmul, map_add, hz₁, hz₂]
    have hlTensor_eval :=
      LinearMap.congr_fun hlTensor_step (Coalgebra.comul (ofPath R ⟨a, b, p⟩))
    simp only [LinearMap.comp_apply, LinearMap.add_apply] at hlTensor_eval
    rw [hassoc_tmul, hrTensor_comm, ih, hlTensor_eval]
    abel

/-- Coassociative, counital `R`-coalgebra structure on `PathCoalgebra R V` for any commutative
semiring `R` and arbitrary quiver `V`. -/
noncomputable instance instCoalgebra : Coalgebra R (PathCoalgebra R V) where
  coassoc := (basis R V).ext fun x ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, basis_apply]; exact
        coassoc_ofPath x
  rTensor_counit_comp_comul := (basis R V).ext fun x ↦ by
    simp only [LinearMap.comp_apply, TensorProduct.mk_apply, basis_apply]
    exact rTensor_counit_comul_ofPath x
  lTensor_counit_comp_comul := (basis R V).ext fun x ↦ by
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply, basis_apply]
    exact lTensor_counit_comul_ofPath x

/-! ### Explicit degree-`0`, degree-`1`, and degree-`2` formulas -/

/-- The counit evaluates to `1` on every vertex basis element `ofVertex R v`. -/
@[simp, grind =] theorem counit_ofVertex (v : V) :
    Coalgebra.counit (R := R) (ofVertex R v) = 1 := by simp [ofVertex_def]

/-- Every vertex basis element `ofVertex R v` satisfies `Δ([e_v]) = [e_v] ⊗ₜ [e_v]`. -/
@[simp, grind =] theorem comul_ofVertex (v : V) :
    Coalgebra.comul (R := R) (ofVertex R v) = ofVertex R v ⊗ₜ[R] ofVertex R v := by
  rw [ofVertex_def, comul_ofPath_eq_sum_range]; erw [Finset.sum_range_one]
  rw [dite_eq_left (Nat.zero_le _), Path.splitRight_zero]

/-- Every stationary vertex basis element `ofVertex R v` is group-like in `PathCoalgebra R V`. -/
theorem isGroupLikeElem_ofVertex (v : V) : IsGroupLikeElem R (ofVertex R v) :=
  ⟨counit_ofVertex v, comul_ofVertex v⟩

/-- The counit vanishes on every arrow basis element `ofArrow R e`. -/
@[simp, grind =] theorem counit_ofArrow {a b : V} (e : a ⟶ b) :
    Coalgebra.counit (R := R) (ofArrow R e) = 0 := by simp [ofArrow_def]

/-- Every arrow basis element `ofArrow R e` (`e : a ⟶ b`) is `(ofVertex R a, ofVertex R b)`-skew
primitive: `Δ([e]) = [e_a] ⊗ₜ [e] + [e] ⊗ₜ [e_b]`. -/
@[simp, grind =] theorem comul_ofArrow {a b : V} (e : a ⟶ b) :
    Coalgebra.comul (R := R) (ofArrow R e) =
      ofVertex R a ⊗ₜ[R] ofArrow R e + ofArrow R e ⊗ₜ[R] ofVertex R b := by
  rw [ofArrow_def, comul_ofPath_eq_sum_range]
  erw [Finset.sum_range_succ, Finset.sum_range_one]
  rw [dite_eq_left (Nat.zero_le _), dite_eq_left le_rfl, Path.splitRight_zero, Path.splitRight_self]
  dsimp only
  rw [← ofVertex_def, ← ofVertex_def, ← ofArrow_def, add_comm]

/-- Explicit degree-`2` coproduct of composable arrows `e₁ : a ⟶ b` and `e₂ : b ⟶ c`:
`Δ([e₁ · e₂]) = [e_a] ⊗ₜ [e₁ · e₂] + [e₁] ⊗ₜ [e₂] + [e₁ · e₂] ⊗ₜ [e_c]`. -/
@[simp, grind =] theorem comul_ofTwoArrows {a b c : V} (e₁ : a ⟶ b) (e₂ : b ⟶ c) :
    Coalgebra.comul (R := R) (ofPath R ⟨a, c, e₁.toPath.cons e₂⟩) =
      ofVertex R a ⊗ₜ[R] ofPath R ⟨a, c, e₁.toPath.cons e₂⟩ +
        ofArrow R e₁ ⊗ₜ[R] ofArrow R e₂ +
        ofPath R ⟨a, c, e₁.toPath.cons e₂⟩ ⊗ₜ[R] ofVertex R c := by
  rw [comul_ofPath_eq_sum_range]
  erw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h1 : e₁.toPath.length ≤ (e₁.toPath.cons e₂).length := by simp
  rw [dite_eq_left (Nat.zero_le _), dite_eq_left h1, dite_eq_left le_rfl]
  rw [Path.splitRight_zero, Path.splitRight_self]
  have hmid : (e₁.toPath.cons e₂).splitRight e₁.toPath.length h1 = ⟨b, e₁.toPath, e₂.toPath⟩ :=
    Path.splitRight_comp e₁.toPath e₂.toPath h1
  rw [hmid]
  dsimp only
  rw [← ofVertex_def, ← ofVertex_def, ← ofArrow_def, ← ofArrow_def]
  abel

/-- No positive-length path basis element is group-like over `[Nontrivial R]`. -/
theorem not_isGroupLikeElem_ofPath_of_length_pos [Nontrivial R] {x : TauCeti.Quiver.TotalPath V}
    (hx : 0 < x.2.2.length) : ¬ IsGroupLikeElem R (ofPath R x) := fun h ↦ by
  have hc := h.counit_eq_one; simp [Nat.ne_of_gt hx] at hc

/-- No arrow basis element `ofArrow R e` is group-like over `[Nontrivial R]`. -/
theorem not_isGroupLikeElem_ofArrow [Nontrivial R] {a b : V} (e : a ⟶ b) :
    ¬ IsGroupLikeElem R (ofArrow R e) :=
  not_isGroupLikeElem_ofPath_of_length_pos (by simp)

end Coalgebra

end PathCoalgebra

end Quiver
