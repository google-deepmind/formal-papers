module

public import PaperLib.RingTheory.GradedAlgebra.Equiv
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Rat.Init
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.GroupTheory.Perm.Fin
public import TauCeti.Algebra.MonoidAlgebra.Twisted.Basic
public import TauCeti.Algebra.MonoidAlgebra.Twisted.Grading
public import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Tactic.TFAE

/-!
# Canonical Gradings, Splitting of Finite Abelian Group Algebras, and Kochetov's Theorem

Develops canonical internal `Additive G`-gradings on `MonoidAlgebra K M` and
`TauCeti.twistedMonoidAlgebra K G α`, the five-way splitting `TFAE` for finite abelian group
algebras, uniqueness of Fourier splitting up to coordinate permutation, Kochetov's coboundary
and splitting theorem for twisted group algebras, and concrete `[Nontrivial]` separating
witnesses (`C₂` over `ℚ`, `C₂` over `ZMod 2`, `C₄` over `ℚ`, and `S₃` over `ℚ`).

## Main declarations

- **Gradings (`MonoidAlgebra`)**: `gradeBy`, `gradeByEquivFinsupp`, `finrank_gradeBy`,
  `instGradedMonoidGradeBy`, `gradeByDecompose`, `instGradedAlgebraGradeBy`, `isInternal_gradeBy`,
  `grade`, `finrank_grade`, `instGradedAlgebraGrade`, `isInternal_grade`, `subgroupGrade`,
  `finrank_subgroupGrade`, `instGradedAlgebraSubgroupGrade`, `isInternal_subgroupGrade`.
- **Gradings (`TauCeti.TwistedMonoidAlgebra`)**: `mem_grade_iff`, `gradeLinearEquiv`,
  `finrank_grade`, `decompose_grade_of`, `isInternal_grade`, `gradedEquivOfCoboundary`,
  `monoidAlgebraGradedEquiv` (over upstream `TauCeti.TwistedMonoidAlgebra.grade`).
- **Splitting `TFAE` & uniqueness (`MonoidAlgebra`)**: `hasEnoughRootsOfUnity_exponent_iff`,
  `natCard_ne_zero_of_hasEnoughRootsOfUnity`, `card_monoidHom_le_card`,
  `hasEnoughRootsOfUnity_of_card_le`, `algHomEquivChar`, `fourierAlgHom`, `charIdem`,
  `charIdem_mul_single`, `single_mul_charIdem`, `fourierAlgHom_charIdem`,
  `charIdem_mul_charIdem`, `isIdempotentElem_charIdem`, `sum_charIdem`, `fourierAlgEquiv`,
  `split_tfae`, `isMulCommutative_of_algEquiv_pi`, `comm_of_mulEquiv_monoidHom`,
  `algEquiv_pi_eq_comp_perm`, `algEquiv_pi_apply_eq_fourierAlgHom`.
- **Kochetov's theorem (`TauCeti.TwistedMonoidAlgebra`)**: `coboundaryOfAlgHom`,
  `exists_coboundary_of_algHom`, `gradedAlgEquivOfAlgHom`, `split_monoidAlgebra_of_pi_equiv`,
  `hasEnoughRootsOfUnity_of_algEquiv_pi`, `nonempty_monoidAlgebra_pi_self_of_algEquiv_pi`.
- **Witnesses (`MonoidAlgebra`)**: `hasEnoughRootsOfUnity_rat_zmod_two`,
  `nonempty_algEquiv_rat_zmod_two_fin_two`, `not_hasEnoughRootsOfUnity_zmod_two`,
  `not_nonempty_algEquiv_zmod_two`, `not_hasEnoughRootsOfUnity_rat_zmod_four`,
  `not_nonempty_algEquiv_rat_zmod_four`, `not_nonempty_algEquiv_perm_fin_three`.
-/

@[expose] public section

open DirectSum Module
open scoped GradedAlgebra

/-! ### 1. Canonical `Additive G`-gradings on `MonoidAlgebra` -/

namespace MonoidAlgebra

section GradeByBasic
variable (K : Type*) {M ι : Type*} [CommSemiring K]

/-- Homogeneous submodule of `MonoidAlgebra K M` supported on `f ⁻¹' {i}`. -/
def gradeBy (f : M → ι) (i : ι) : Submodule K (MonoidAlgebra K M) where
  carrier := { a | ∀ m, m ∈ a.coeff.support → f m = i }
  zero_mem' _ h := by cases h
  add_mem' {a b} ha hb m h := by
    classical exact (Finset.mem_union.mp (Finsupp.support_add h)).elim (ha m) (hb m)
  smul_mem' _ _ h m hm := h m (Finsupp.support_smul hm)

theorem gradeBy_def (f : M → ι) (i : ι) :
    (gradeBy K f i : Set (MonoidAlgebra K M)) = { a | ∀ m, m ∈ a.coeff.support → f m = i } := rfl

@[simp, grind =] theorem mem_gradeBy_iff (f : M → ι) (i : ι) (a : MonoidAlgebra K M) :
    a ∈ gradeBy K f i ↔ ∀ m ∈ a.coeff.support, f m = i := Iff.rfl

theorem mem_gradeBy_iff_support_subset (f : M → ι) (i : ι) (a : MonoidAlgebra K M) :
    a ∈ gradeBy K f i ↔ (a.coeff.support : Set M) ⊆ f ⁻¹' {i} :=
  ⟨fun h _ hm ↦ h _ hm, fun h _ hm ↦ h hm⟩

variable {K} in
theorem single_mem_gradeBy (f : M → ι) (m : M) (r : K) :
    single m r ∈ gradeBy K f (f m) :=
  fun _ hx ↦ by rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hx)]

variable {K} in
theorem single_mem_gradeBy_of_eq {f : M → ι} {m : M} {i : ι} (h : f m = i) (r : K) :
    single m r ∈ gradeBy K f i := h ▸ single_mem_gradeBy f m r

/-- Linear equivalence between `gradeBy K f i` and finitely supported functions on `f ⁻¹' {i}`. -/
noncomputable def gradeByEquivFinsupp (f : M → ι) (i : ι) :
    gradeBy K f i ≃ₗ[K] (f ⁻¹' {i} →₀ K) where
  toFun x := x.val.coeff.subtypeDomain (· ∈ f ⁻¹' {i})
  invFun y := ⟨ofCoeff (y.mapDomain Subtype.val), fun m hm ↦ by
    classical
    rw [coeff_ofCoeff] at hm
    obtain ⟨⟨_, ha⟩, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hm)
    exact ha⟩
  map_add' _ _ := by ext m; simp [Finsupp.subtypeDomain_apply]
  map_smul' _ _ := by ext m; simp [Finsupp.subtypeDomain_apply]
  left_inv x := by
    classical
    refine Subtype.ext (coeff_injective (Finsupp.ext fun m ↦ ?_))
    rw [coeff_ofCoeff]
    by_cases hm : m ∈ f ⁻¹' {i}
    · exact (Finsupp.mapDomain_apply_of_injective Subtype.val_injective
        (x.val.coeff.subtypeDomain (· ∈ f ⁻¹' {i})) ⟨m, hm⟩).trans Finsupp.subtypeDomain_apply
    · have h0 : x.val.coeff m = 0 := by
        by_contra hne; exact hm (x.property m (Finsupp.mem_support_iff.mpr hne))
      rw [h0, Finsupp.mapDomain_of_notMem_range]; rintro ⟨⟨_, ha⟩, rfl⟩; exact hm ha
  right_inv y := by
    ext ⟨m, hm⟩; rw [Finsupp.subtypeDomain_apply]
    exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective y ⟨m, hm⟩

/-- Each graded piece `MonoidAlgebra.gradeBy K f i` is a free `K`-module. -/
instance instFreeGradeBy (f : M → ι) (i : ι) : Module.Free K (gradeBy K f i) :=
  Module.Free.of_equiv (gradeByEquivFinsupp K f i).symm

/-- The rank of `MonoidAlgebra.gradeBy K f i` equals `Nat.card (f ⁻¹' {i})`. -/
theorem finrank_gradeBy [StrongRankCondition K] (f : M → ι) (i : ι) :
    Module.finrank K (gradeBy K f i) = Nat.card (f ⁻¹' {i}) := by
  rw [(gradeByEquivFinsupp K f i).finrank_eq]
  exact Module.finrank_eq_nat_card_basis (Finsupp.basisSingleOne (ι := f ⁻¹' {i}) (R := K))
end GradeByBasic

section GradeByMonoid
variable {K M G : Type*} [CommSemiring K] [Monoid M] [Monoid G]

/-- Multiplicative grading law on `MonoidAlgebra.gradeBy` along `f : M →* G` in `Additive G`. -/
instance instGradedMonoidGradeBy (f : M →* G) :
    SetLike.GradedMonoid (gradeBy K (fun m ↦ Additive.ofMul (f m))) where
  one_mem m h := by
    rw [one_def] at h
    obtain rfl : m = 1 := Finset.mem_singleton.mp (Finsupp.support_single_subset h); simp
  mul_mem i j a b ha hb c hc := by
    classical
    obtain ⟨ma, hma, mb, hmb, rfl⟩ := Finset.mem_mul.mp (support_coeff_mul_subset a b hc)
    change Additive.ofMul (f (ma * mb)) = i + j; rw [map_mul, ofMul_mul]
    exact congrArg₂ (· + ·) (ha ma hma) (hb mb hmb)

/-- Canonical decomposition algebra homomorphism for `MonoidAlgebra.gradeBy`. -/
noncomputable def gradeByDecompose [DecidableEq G] (f : M →* G) :
    MonoidAlgebra K M →ₐ[K] ⨁ i : Additive G, gradeBy K (fun m ↦ Additive.ofMul (f m)) i :=
  lift K _ M {
    toFun m := DirectSum.of (fun i ↦ gradeBy K (fun m ↦ Additive.ofMul (f m)) i)
      (Additive.ofMul (f m)) ⟨single m 1, single_mem_gradeBy (fun m ↦ Additive.ofMul (f m)) m 1⟩
    map_one' := DirectSum.of_eq_of_gradedMonoid_eq (by congr 2 <;> simp [one_def])
    map_mul' m₁ m₂ := by
      have hmul : Additive.ofMul (f (m₁ * m₂)) = Additive.ofMul (f m₁) + Additive.ofMul (f m₂) :=
        by rw [map_mul, ofMul_mul]
      simpa [DirectSum.of_mul_of, GradedMonoid.GMul.mul, single_mul_single, mul_one] using
        (DirectSum.of_eq_of_gradedMonoid_eq <| Sigma.subtype_ext hmul.symm rfl).symm }

@[simp] theorem gradeByDecompose_single [DecidableEq G] (f : M →* G) (m : M) (r : K) :
    gradeByDecompose (K := K) f (single m r) =
      DirectSum.of (fun i ↦ gradeBy K (fun m ↦ Additive.ofMul (f m)) i) (Additive.ofMul (f m))
        ⟨single m r, single_mem_gradeBy (fun m ↦ Additive.ofMul (f m)) m r⟩ := by
  refine (lift_single _ _ _).trans ((DirectSum.of_smul K _ _ _).symm.trans ?_)
  refine DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext rfl ?_)
  change r • single m (1 : K) = single m r; rw [smul_single, smul_eq_mul, mul_one]

/-- Internal `GradedAlgebra` instance for `MonoidAlgebra.gradeBy` along `f : M →* G`. -/
noncomputable instance instGradedAlgebraGradeBy [DecidableEq G] (f : M →* G) :
    GradedAlgebra (gradeBy K (fun m ↦ Additive.ofMul (f m))) :=
  GradedAlgebra.ofAlgHom _ (gradeByDecompose f) (by ext m; simp) fun i ⟨x, hx⟩ ↦ by
    classical
    have hsum : x = ∑ m ∈ x.coeff.support.attach, single m.val (x.coeff m.val) := by
      rw [Finset.sum_attach (f := fun m ↦ single m (x.coeff m))]
      exact (coeff_injective <| by rw [coeff_sum]; exact Finsupp.sum_single x.coeff).symm
    change gradeByDecompose (K := K) f x = _
    calc gradeByDecompose (K := K) f x
        = ∑ m ∈ x.coeff.support.attach, gradeByDecompose (K :=
            K) f (single m.val (x.coeff m.val)) := by
            conv_lhs => rw [hsum]; rw [map_sum]
      _ = ∑ m ∈ x.coeff.support.attach,
            DirectSum.of (fun j ↦ gradeBy K (fun m ↦ Additive.ofMul (f m)) j) i
              ⟨single m.val (x.coeff m.val),
                single_mem_gradeBy_of_eq (f :=
                    fun m ↦ Additive.ofMul (f m)) (hx m.val m.property) _⟩ :=
          Finset.sum_congr rfl fun m _ ↦ by
            rw [gradeByDecompose_single]
            exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext (hx m.val m.property) rfl)
      _ = DirectSum.of (fun j ↦ gradeBy K (fun m ↦ Additive.ofMul (f m)) j) i ⟨x, hx⟩ := by
          rw [← map_sum]; congr 1; exact Subtype.ext (by simpa [Submodule.coe_sum] using hsum.symm)

theorem decompose_gradeBy_single [DecidableEq G] (f : M →* G) (m : M) (r : K) :
    DirectSum.decompose (gradeBy K (fun m ↦ Additive.ofMul (f m))) (single m r) =
      DirectSum.of (fun i ↦ gradeBy K (fun m ↦ Additive.ofMul (f m)) i) (Additive.ofMul (f m))
        ⟨single m r, single_mem_gradeBy (fun m ↦ Additive.ofMul (f m)) m r⟩ :=
  gradeByDecompose_single f m r

/-- `MonoidAlgebra.gradeBy` along `f : M →* G` defines an internal direct sum decomposition. -/
theorem isInternal_gradeBy [DecidableEq G] (f : M →* G) :
    DirectSum.IsInternal (gradeBy K (fun m ↦ Additive.ofMul (f m))) :=
  DirectSum.Decomposition.isInternal _
end GradeByMonoid

section Grade
variable (K : Type*) {M : Type*} [CommSemiring K]

/-- The canonical `Additive M`-grading on `MonoidAlgebra K M`. -/
def grade (g : Additive M) : Submodule K (MonoidAlgebra K M) := gradeBy K Additive.ofMul g

theorem grade_def (g : Additive M) : grade K g = gradeBy K Additive.ofMul g := rfl

@[simp, grind =] theorem mem_grade_iff (g : Additive M) (a : MonoidAlgebra K M) :
    a ∈ grade K g ↔ ∀ m ∈ a.coeff.support, m = g.toMul := by
  simp only [grade_def, mem_gradeBy_iff]
  exact ⟨fun h m hm ↦ congrArg Additive.toMul (h m hm), fun h m hm ↦ by rw [h m hm]; rfl⟩

theorem mem_grade_iff_support_subset (g : Additive M) (a : MonoidAlgebra K M) :
    a ∈ grade K g ↔ a.coeff.support ⊆ {g.toMul} := by simp [Finset.subset_iff]

variable {K} in
theorem single_mem_grade (m : M) (r : K) : single m r ∈ grade K (Additive.ofMul m) :=
  single_mem_gradeBy Additive.ofMul m r

/-- Each canonical homogeneous piece `MonoidAlgebra.grade K g` is a free `K`-module. -/
instance instFreeGrade (g : Additive M) : Module.Free K (grade K g) :=
  inferInstanceAs (Module.Free K (gradeBy K Additive.ofMul g))

/-- Each canonical homogeneous piece `MonoidAlgebra.grade K g` has rank `1`. -/
@[simp] theorem finrank_grade [StrongRankCondition K] (g : Additive M) :
    Module.finrank K (grade K g) = 1 := by
  rw [grade_def, finrank_gradeBy]
  have : Unique (Additive.ofMul ⁻¹' {g}) :=
    { default := ⟨g.toMul, rfl⟩, uniq := fun ⟨_, hm⟩ ↦ Subtype.ext (congrArg Additive.toMul hm) }
  exact Nat.card_unique

variable {K}
/-- Multiplicative grading law on `MonoidAlgebra.grade K`. -/
instance instGradedMonoidGrade [Monoid M] :
    SetLike.GradedMonoid (grade K : Additive M → Submodule K (MonoidAlgebra K M)) :=
  inferInstanceAs (SetLike.GradedMonoid
    (gradeBy K (fun m : M ↦ Additive.ofMul (MonoidHom.id M m))))

/-- Internal `GradedAlgebra` instance on `MonoidAlgebra.grade K`. -/
noncomputable instance instGradedAlgebraGrade [Monoid M] [DecidableEq M] :
    GradedAlgebra (grade K : Additive M → Submodule K (MonoidAlgebra K M)) :=
  inferInstanceAs (GradedAlgebra (gradeBy K (fun m : M ↦ Additive.ofMul (MonoidHom.id M m))))

/-- The canonical grading `MonoidAlgebra.grade K` is an internal direct sum decomposition. -/
theorem isInternal_grade [Monoid M] [DecidableEq M] :
    DirectSum.IsInternal (grade K : Additive M → Submodule K (MonoidAlgebra K M)) :=
  DirectSum.Decomposition.isInternal _
end Grade

section SubgroupGrade
variable (K : Type*) {G : Type*} [CommSemiring K] [Group G]

/-- The canonical `Additive G`-grading on `MonoidAlgebra K H` induced by `H ≤ G`. -/
def subgroupGrade (H : Subgroup G) (g : Additive G) : Submodule K (MonoidAlgebra K H) :=
  gradeBy K (fun h : H ↦ Additive.ofMul (h : G)) g

theorem subgroupGrade_def (H : Subgroup G) (g : Additive G) :
    subgroupGrade K H g = gradeBy K (fun h : H ↦ Additive.ofMul (h : G)) g := rfl

@[simp, grind =] theorem mem_subgroupGrade_iff (H : Subgroup G) (g : Additive G)
    (a : MonoidAlgebra K H) :
    a ∈ subgroupGrade K H g ↔ ∀ h ∈ a.coeff.support, (h : G) = g.toMul := by
  simp only [subgroupGrade_def, mem_gradeBy_iff]
  exact ⟨fun hx h hh ↦ congrArg Additive.toMul (hx h hh), fun hx h hh ↦ by rw [hx h hh]; rfl⟩

variable {K} in
theorem single_mem_subgroupGrade {H : Subgroup G} (h : H) (r : K) :
    single h r ∈ subgroupGrade K H (Additive.ofMul (h : G)) :=
  single_mem_gradeBy (fun x : H ↦ Additive.ofMul (x : G)) h r

/-- Each homogeneous piece `MonoidAlgebra.subgroupGrade K H g` is a free `K`-module. -/
instance instFreeSubgroupGrade (H : Subgroup G) (g : Additive G) :
    Module.Free K (subgroupGrade K H g) :=
  inferInstanceAs (Module.Free K (gradeBy K (fun h : H ↦ Additive.ofMul (h : G)) g))

/-- The rank of `MonoidAlgebra.subgroupGrade K H g` is `1` if `g.toMul ∈ H` and `0` otherwise. -/
theorem finrank_subgroupGrade [StrongRankCondition K] (H : Subgroup G) (g : Additive G)
    [Decidable (g.toMul ∈ H)] :
    Module.finrank K (subgroupGrade K H g) = if g.toMul ∈ H then 1 else 0 := by
  rw [subgroupGrade_def, finrank_gradeBy]
  split_ifs with hg
  · have : Unique ((fun h : H ↦ Additive.ofMul (h : G)) ⁻¹' {g}) :=
      { default := ⟨⟨g.toMul, hg⟩, rfl⟩
        uniq := fun ⟨_, hh⟩ ↦ Subtype.ext (Subtype.ext (congrArg Additive.toMul hh)) }
    exact Nat.card_unique
  · have : IsEmpty ((fun h : H ↦ Additive.ofMul (h : G)) ⁻¹' {g}) :=
      ⟨fun ⟨h, hh⟩ ↦ hg (congrArg Additive.toMul hh ▸ h.property)⟩
    simp

variable {K}
/-- Multiplicative grading law on `MonoidAlgebra.subgroupGrade K H`. -/
instance instGradedMonoidSubgroupGrade (H : Subgroup G) :
    SetLike.GradedMonoid (subgroupGrade K H) :=
  inferInstanceAs (SetLike.GradedMonoid (gradeBy K (fun h : H ↦ Additive.ofMul (H.subtype h))))

/-- Internal `GradedAlgebra` instance on `MonoidAlgebra.subgroupGrade K H`. -/
noncomputable instance instGradedAlgebraSubgroupGrade [DecidableEq G] (H : Subgroup G) :
    GradedAlgebra (subgroupGrade K H) :=
  inferInstanceAs (GradedAlgebra (gradeBy K (fun h : H ↦ Additive.ofMul (H.subtype h))))

/-- `MonoidAlgebra.subgroupGrade K H` is an internal direct sum decomposition of `K[H]`. -/
theorem isInternal_subgroupGrade [DecidableEq G] (H : Subgroup G) :
    DirectSum.IsInternal (subgroupGrade K H) := DirectSum.Decomposition.isInternal _
end SubgroupGrade

end MonoidAlgebra

/-! ### 2. Canonical `Additive G`-grading on `TauCeti.twistedMonoidAlgebra` -/

namespace TauCeti.TwistedMonoidAlgebra

section TwistedGrading
variable (K : Type*) {G : Type*} [CommSemiring K] [Monoid G] {α : G → G → Kˣ} [IsFactorSet α]

@[simp, grind =] theorem mem_grade_iff (g : Additive G) (x : twistedMonoidAlgebra K G α) :
    x ∈ grade K G α g ↔ ∃ r : K, r • (of g.toMul : twistedMonoidAlgebra K G α) = x := by
  rw [grade, gradeByHom_def, gradeBy_eq_span_basis]
  have hset : (basis K G α) '' {h : G | AddMonoidHom.id (Additive G) (Additive.ofMul h) = g} =
      {(of g.toMul : twistedMonoidAlgebra K G α)} := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, AddMonoidHom.id_apply, basis_apply,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨h, hh, hy⟩ ↦ by rw [← hy, ← hh]; rfl, fun hy ↦ ⟨g.toMul, rfl, hy.symm⟩⟩
  rw [hset, Submodule.mem_span_singleton]

variable {K} in
theorem of_mem_grade (g : G) :
    (of g : twistedMonoidAlgebra K G α) ∈ grade K G α (Additive.ofMul g) :=
  of_mem_gradeByHom K G α (AddMonoidHom.id (Additive G)) g

variable {K} in
theorem smul_of_mem_grade (r : K) (g : G) :
    r • (of g : twistedMonoidAlgebra K G α) ∈ grade K G α (Additive.ofMul g) :=
  smul_of_mem_gradeByHom K G α (AddMonoidHom.id (Additive G)) r g

/-- Explicit `K`-linear equivalence identifying each homogeneous piece `grade K G α g` with `K`. -/
noncomputable def gradeLinearEquiv (g : Additive G) : K ≃ₗ[K] grade K G α g where
  toFun r := ⟨r • of g.toMul, (mem_grade_iff K g _).mpr ⟨r, rfl⟩⟩
  invFun x := (basis K G α).repr x.val g.toMul
  map_add' r s := Subtype.ext (add_smul r s _)
  map_smul' r s := Subtype.ext (mul_smul r s _)
  left_inv r := by
    simp only [map_smul, ← basis_apply K G α g.toMul, Basis.repr_self, _root_.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]
  right_inv x := by
    rcases x with ⟨x, hx⟩; obtain ⟨r, rfl⟩ := (mem_grade_iff K g x).mp hx
    exact Subtype.ext <| by
      simp only [map_smul, ← basis_apply K G α g.toMul, Basis.repr_self, _root_.smul_apply,
        Finsupp.single_eq_same, smul_eq_mul, mul_one]

/-- Each homogeneous piece `grade K G α g` of `twistedMonoidAlgebra K G α` has rank `1`. -/
@[simp] theorem finrank_grade [StrongRankCondition K] (g : Additive G) :
    Module.finrank K (grade K G α g) = 1 := by
  rw [← (gradeLinearEquiv K (α := α) g).finrank_eq, Module.finrank_self]

theorem decompose_grade_of [DecidableEq G] (g : G) :
    DirectSum.decompose (grade K G α) (of g) =
      DirectSum.of (fun i ↦ grade K G α i) (Additive.ofMul g) ⟨of g, of_mem_grade g⟩ :=
  DirectSum.decompose_of_mem (grade K G α) (of_mem_grade g)

/-- `TauCeti.TwistedMonoidAlgebra.grade K G α` is an internal direct sum decomposition. -/
theorem isInternal_grade [DecidableEq G] : DirectSum.IsInternal (grade K G α) :=
  DirectSum.Decomposition.isInternal _
end TwistedGrading

section GradedEquivs
variable {K G : Type*} [CommSemiring K] [Monoid G] [DecidableEq G]

section CoboundaryGraded
variable (α β : G → G → Kˣ) [IsFactorSet α] [IsFactorSet β]
  (c : G → Kˣ) (hc : ∀ g h : G, β g h * c (g * h) = α g h * (c g * c h))

/-- Upgrade `equivOfCoboundary` to a graded `K`-algebra equivalence between the canonical
`Additive G`-gradings on `twistedMonoidAlgebra K G β` and `twistedMonoidAlgebra K G α`. -/
noncomputable def gradedEquivOfCoboundary : grade K G β ≃ₐᵍ[K] grade K G α :=
  { equivOfCoboundary α β c hc, (equivOfCoboundary α β c hc).toAlgHom with
    map_mem := fun {i _} hx ↦ by
      obtain ⟨r, rfl⟩ := (mem_grade_iff K i _).mp hx
      change equivOfCoboundary α β c hc (r • of i.toMul) ∈ grade K G α i
      refine (mem_grade_iff K i _).mpr ⟨r * (c i.toMul : K), ?_⟩
      rw [map_smul, equivOfCoboundary_of, smul_smul] }

theorem gradedEquivOfCoboundary_def :
    (gradedEquivOfCoboundary α β c hc).toAlgEquiv = equivOfCoboundary α β c hc := rfl

@[simp, grind =] theorem gradedEquivOfCoboundary_apply (x : twistedMonoidAlgebra K G β) :
    gradedEquivOfCoboundary α β c hc x = equivOfCoboundary α β c hc x := rfl

theorem gradedEquivOfCoboundary_of (g : G) :
    gradedEquivOfCoboundary α β c hc (of g) = (c g : K) • of g := equivOfCoboundary_of α β c hc g
end CoboundaryGraded

variable (K G) in
/-- Upgrade `monoidAlgebraEquiv` to a graded `K`-algebra equivalence between the canonical
`Additive G`-gradings of `twistedMonoidAlgebra K G 1` and `MonoidAlgebra K G`. -/
noncomputable def monoidAlgebraGradedEquiv :
    grade K G (1 : G → G → Kˣ) ≃ₐᵍ[K] MonoidAlgebra.grade K :=
  { monoidAlgebraEquiv K G, (monoidAlgebraEquiv K G).toAlgHom with
    map_mem := fun {i _} hx ↦ by
      obtain ⟨r, rfl⟩ := (mem_grade_iff K i _).mp hx
      change monoidAlgebraEquiv K G (r • of i.toMul) ∈ MonoidAlgebra.grade K i
      rw [map_smul, monoidAlgebraEquiv_of, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      exact MonoidAlgebra.single_mem_grade i.toMul r }

theorem monoidAlgebraGradedEquiv_def :
    (monoidAlgebraGradedEquiv K G).toAlgEquiv = monoidAlgebraEquiv K G := rfl

@[simp, grind =] theorem monoidAlgebraGradedEquiv_apply
    (x : twistedMonoidAlgebra K G (1 : G → G → Kˣ)) :
    monoidAlgebraGradedEquiv K G x = monoidAlgebraEquiv K G x := rfl

theorem monoidAlgebraGradedEquiv_of (g : G) :
    monoidAlgebraGradedEquiv K G (of g) = MonoidAlgebra.single g (1 : K) :=
  monoidAlgebraEquiv_of K G g
end GradedEquivs

end TauCeti.TwistedMonoidAlgebra

/-! ### 3. Roots of unity, Fourier transform, character idempotents, and splitting `TFAE` -/

namespace MonoidAlgebra

section RootsOfUnity
variable {K G : Type*} [CommRing K]

private theorem card_monoidHom_eq_prod_roots {ι : Type*} [Fintype ι] {n : ι → ℕ}
    (hpos : ∀ i, 1 < n i) [CommGroup G] (e : G ≃* ((i : ι) → Multiplicative (ZMod (n i)))) :
    Nat.card (G →* Kˣ) = ∏ i : ι, Nat.card (rootsOfUnity (n i) K) ∧ Nat.card G = ∏ i : ι, n i := by
  classical
  let e' := e.monoidHomCongrLeft.trans
    (Pi.monoidHomMulEquiv (fun i ↦ Multiplicative (ZMod (n i))) Kˣ)
  have hci (i : ι) : Nat.card (Multiplicative (ZMod (n i))) = n i := by
    have : NeZero (n i) := NeZero.of_gt (hpos i)
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  refine ⟨?_, ?_⟩
  · rw [Nat.card_congr e'.toEquiv, Nat.card_pi]
    refine Finset.prod_congr rfl fun i _ ↦ Nat.card_congr <|
      ((IsCyclic.monoidHom_mulEquiv_rootsOfUnity (Multiplicative (ZMod (n i))) Kˣ).some.trans
        (by rw [hci i]; exact rootsOfUnityUnitsMulEquiv K (n i))).toEquiv
  · rw [Nat.card_congr e.toEquiv, Nat.card_pi]
    exact Finset.prod_congr rfl fun i _ ↦ hci i

variable [IsDomain K]

/-- Over an integral domain `K` and finite abelian group `G`, `K` has enough
`Monoid.exponent G`-th roots of unity iff every `g : G` has `¬ ringChar K ∣ orderOf g` and a
primitive `orderOf g`-th root of unity in `K`. -/
theorem hasEnoughRootsOfUnity_exponent_iff [CommGroup G] [Finite G] :
    HasEnoughRootsOfUnity K (Monoid.exponent G) ↔
      ∀ g : G, ¬ (ringChar K ∣ orderOf g) ∧ ∃ ζ : K, IsPrimitiveRoot ζ (orderOf g) := by
  refine ⟨fun _ g ↦ ?_, fun h ↦ ?_⟩
  · have : NeZero (orderOf g) := ⟨(orderOf_pos g).ne'⟩
    have : HasEnoughRootsOfUnity K (orderOf g) :=
      HasEnoughRootsOfUnity.of_dvd K (Monoid.order_dvd_exponent g)
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (orderOf g)
    exact ⟨fun hdvd ↦ hζ.neZero'.out ((ringChar.spec K (orderOf g)).mpr hdvd), ζ, hζ⟩
  · obtain ⟨g₀, hg₀⟩ := Monoid.exists_orderOf_eq_exponent (G := G) Monoid.ExponentExists.of_finite
    obtain ⟨_, ζ, hζ⟩ := h g₀
    exact ⟨⟨ζ, hg₀ ▸ hζ⟩, rootsOfUnity.isCyclic K (Monoid.exponent G)⟩

/-- If an integral domain `K` has enough `Monoid.exponent G`-th roots of unity for a finite
abelian group `G`, then `(Nat.card G : K) ≠ 0`. -/
theorem natCard_ne_zero_of_hasEnoughRootsOfUnity [CommGroup G] [Finite G]
    [HasEnoughRootsOfUnity K (Monoid.exponent G)] : (Nat.card G : K) ≠ 0 := by
  intro hzero
  have hdvd : ringChar K ∣ Nat.card G := ringChar.dvd hzero
  have : NeZero (ringChar K) :=
    ⟨fun h0 ↦ (Nat.card_pos (α := G)).ne' (zero_dvd_iff.mp (h0 ▸ hdvd))⟩
  have : Fact (ringChar K).Prime := CharP.char_is_prime_of_pos K (ringChar K)
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := G) (ringChar K) hdvd
  exact ((hasEnoughRootsOfUnity_exponent_iff (K := K) (G := G)).mp ‹_› g).1 (hg ▸ dvd_refl _)

/-- For any finite abelian group `G` and integral domain `K`, `Nat.card (G →* Kˣ) ≤ Nat.card G`. -/
theorem card_monoidHom_le_card [CommGroup G] [Finite G] : Nat.card (G →* Kˣ) ≤ Nat.card G := by
  obtain ⟨ι, _, n, hpos, he⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite G
  obtain ⟨hD, hG⟩ := card_monoidHom_eq_prod_roots (K := K) hpos he.some
  rw [hD, hG]
  exact Finset.prod_le_prod fun i _ ↦ by
    have : NeZero (n i) := NeZero.of_gt (hpos i); exact card_rootsOfUnity K (n i)

/-- If a finite abelian group `G` admits at least `Nat.card G` distinct characters into `Kˣ` over
an integral domain `K`, then `K` has enough `Monoid.exponent G`-th roots of unity. -/
theorem hasEnoughRootsOfUnity_of_card_le [CommGroup G] [Finite G]
    (hcard : Nat.card G ≤ Nat.card (G →* Kˣ)) : HasEnoughRootsOfUnity K (Monoid.exponent G) := by
  classical
  obtain ⟨ι, _, n, hpos, he⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite G
  let e := he.some
  obtain ⟨hD, hG⟩ := card_monoidHom_eq_prod_roots (K := K) hpos e
  have hbound (i : ι) : Nat.card (rootsOfUnity (n i) K) ≤ n i := by
    have : NeZero (n i) := NeZero.of_gt (hpos i); exact card_rootsOfUnity K (n i)
  have heq_each (i : ι) : Nat.card (rootsOfUnity (n i) K) = n i := by
    by_contra hne; refine not_lt_of_ge (hG ▸ hD ▸ hcard) ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ n (Finset.mem_univ i)]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Finset.prod_le_prod fun j _ ↦ hbound j))
      (Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne (hbound i) hne)
        (Finset.prod_pos fun j _ ↦ zero_lt_one.trans (hpos j)))
  have hdvd_exp (i : ι) : n i ∣ Monoid.exponent G := by
    have hord : n i = orderOf (e.symm (Pi.mulSingle i (Multiplicative.ofAdd 1))) := by
      simpa only [MulEquiv.orderOf_eq, orderOf_piMulSingle, orderOf_ofAdd_eq_addOrderOf] using
        (ZMod.addOrderOf_one (n i)).symm
    exact hord ▸ Monoid.order_dvd_exponent _
  have hdvd_card (i : ι) : n i ∣ Nat.card (rootsOfUnity (Monoid.exponent G) K) := by
    have hni : NeZero (n i) := NeZero.of_gt (hpos i)
    have : HasEnoughRootsOfUnity K (n i) := HasEnoughRootsOfUnity.of_card_le (heq_each i).ge
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (n i)
    let u : rootsOfUnity (Monoid.exponent G) K := ⟨(hζ.isUnit hni.out).unit, by
      rw [mem_rootsOfUnity, ← Units.val_inj, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
      obtain ⟨k, hk⟩ := hdvd_exp i; rw [hk, pow_mul, hζ.pow_eq_one, one_pow, Units.val_one]⟩
    have hu_ord : orderOf u = n i := by
      rw [Subgroup.orderOf_mk, ← orderOf_units, IsUnit.unit_spec, ← hζ.eq_orderOf]
    exact hu_ord ▸ orderOf_dvd_natCard u
  have hexp_dvd_lcm : Monoid.exponent G ∣ Finset.univ.lcm n := by
    refine Monoid.exponent_dvd_of_forall_pow_eq_one fun g ↦ e.injective ?_
    rw [map_pow, map_one]; ext i; simp only [Pi.pow_apply, Pi.one_apply]
    obtain ⟨k, hk⟩ := Finset.dvd_lcm (f := n) (Finset.mem_univ i)
    have : NeZero (n i) := NeZero.of_gt (hpos i)
    have hni_pow : (e g i) ^ n i = 1 := by
      change Multiplicative.ofAdd (n i • (e g i).toAdd) = 1
      rw [show n i • (e g i).toAdd = 0 by simp]; rfl
    rw [hk, pow_mul, hni_pow, one_pow]
  exact HasEnoughRootsOfUnity.of_card_le <|
    Nat.le_of_dvd Nat.card_pos (dvd_trans hexp_dvd_lcm (Finset.lcm_dvd fun i _ ↦ hdvd_card i))
end RootsOfUnity

section FourierHom
variable {K G : Type*} [CommSemiring K]

/-- Bijection between `MonoidAlgebra K G →ₐ[K] K` and multiplicative characters `G →* Kˣ`. -/
noncomputable def algHomEquivChar [Group G] : (MonoidAlgebra K G →ₐ[K] K) ≃ (G →* Kˣ) where
  toFun f :=
    { toFun := fun g ↦ ((Group.isUnit g).map (of K G) |>.map f.toMonoidHom).unit
      map_one' := Units.ext <| by simp [of_apply, ← one_def]
      map_mul' := fun g h ↦ Units.ext <| by simp [of_apply, ← map_mul, single_mul_single] }
  invFun χ := lift K K G ((Units.coeHom K).comp χ)
  left_inv f := algHom_ext (fun g ↦ by simp [of_apply]) (AlgHom.ext fun r ↦ by
    have hr : single (1 : G) r = r • (1 : MonoidAlgebra K G) := by
      rw [one_def, smul_single, smul_eq_mul, mul_one]
    simp [hr, smul_eq_mul])
  right_inv χ := by ext g; simp [of_apply]

@[simp, grind =] theorem coe_algHomEquivChar_apply [Group G] (f : MonoidAlgebra K G →ₐ[K] K)
    (g : G) : (algHomEquivChar f g : K) = f (single g 1) := by simp [algHomEquivChar, of_apply]

@[simp, grind =] theorem algHomEquivChar_symm_single [Group G] (χ : G →* Kˣ) (g : G) (r : K) :
    algHomEquivChar.symm χ (single g r) = r * (χ g : K) := by
  simp [algHomEquivChar, smul_eq_mul]

private theorem injective_evalChar_of_algEquiv [Nontrivial K] [Group G] {ι : Type*}
    (φ : MonoidAlgebra K G ≃ₐ[K] (ι → K)) :
    Function.Injective fun i : ι ↦
      algHomEquivChar ((Pi.evalAlgHom K (fun _ : ι ↦ K) i).comp φ.toAlgHom) := by
  classical
  intro i j hij
  obtain ⟨x, hx⟩ := φ.surjective (Pi.single (M := fun _ : ι ↦ K) i (1 : K))
  have hval : φ x i = φ x j := AlgHom.congr_fun (algHomEquivChar.injective hij) x
  rw [hx, Pi.single_eq_same] at hval
  by_contra hne; rw [Pi.single_eq_of_ne (Ne.symm hne)] at hval; exact one_ne_zero hval

variable (K G) in
/-- Fourier evaluation `K`-algebra homomorphism `MonoidAlgebra K G →ₐ[K] ((G →* Kˣ) → K)`. -/
noncomputable def fourierAlgHom [Monoid G] : MonoidAlgebra K G →ₐ[K] ((G →* Kˣ) → K) :=
  AlgHom.pi fun χ : G →* Kˣ ↦ lift K K G ((Units.coeHom K).comp χ)

theorem fourierAlgHom_def [Monoid G] :
    fourierAlgHom K G = AlgHom.pi fun χ : G →* Kˣ ↦ lift K K G ((Units.coeHom K).comp χ) := rfl

@[simp, grind =] theorem fourierAlgHom_single [Monoid G] (g : G) (r : K) (χ : G →* Kˣ) :
    fourierAlgHom K G (single g r) χ = r * (χ g : K) := by simp [fourierAlgHom_def, smul_eq_mul]

theorem fourierAlgHom_single_one [Monoid G] (g : G) (χ : G →* Kˣ) :
    fourierAlgHom K G (single g 1) χ = (χ g : K) := by simp

/-- If `MonoidAlgebra K G ≃ₐ[K] (ι → K)` over a nontrivial commutative semiring `K`, then `G`
is commutative. -/
theorem isMulCommutative_of_algEquiv_pi [Nontrivial K] [Monoid G] {ι : Type*}
    (ψ : MonoidAlgebra K G ≃ₐ[K] (ι → K)) (g h : G) : g * h = h * g := by
  have hsingle : single (g * h) (1 : K) = single (h * g) (1 : K) := ψ.injective <| by
    rw [show single (g * h) (1 : K) = single g 1 * single h 1 by simp,
      show single (h * g) (1 : K) = single h 1 * single g 1 by simp, map_mul, map_mul, mul_comm]
  have hcoeff := congrArg (fun x : MonoidAlgebra K G ↦ x.coeff (g * h)) hsingle
  classical
  simp only [coeff_single, Finsupp.single_apply, ite_eq_left] at hcoeff
  by_contra hne; rw [ite_eq_right hne] at hcoeff; exact one_ne_zero hcoeff

/-- If a monoid `G` is isomorphic to its character group `G →* Kˣ`, then `G` is commutative. -/
theorem comm_of_mulEquiv_monoidHom [Monoid G] (e : (G →* Kˣ) ≃* G) (g h : G) : g * h = h * g := by
  obtain ⟨χ, rfl⟩ := e.surjective g; obtain ⟨ψ, rfl⟩ := e.surjective h
  rw [← map_mul, ← map_mul, mul_comm]
end FourierHom

private theorem natCard_eq_of_algEquiv_pi {K G ι : Type*} [Field K] [Monoid G] [Finite ι]
    (ψ : MonoidAlgebra K G ≃ₐ[K] (ι → K)) : Nat.card G = Nat.card ι := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hrank := ψ.toLinearEquiv.finrank_eq
  rw [Module.finrank_eq_nat_card_basis (MonoidAlgebra.basis G K), Module.finrank_pi,
    ← Nat.card_eq_fintype_card] at hrank
  exact hrank

section CharIdem
variable {K G : Type*} [Field K] [Group G] [Fintype G]

/-- Primitive central idempotent associated to a character `χ : G →* Kˣ`. -/
noncomputable def charIdem (χ : G →* Kˣ) : MonoidAlgebra K G :=
  ((Nat.card G : K)⁻¹) • ∑ g : G, ((χ g⁻¹ : Kˣ) : K) • single g 1

theorem charIdem_def (χ : G →* Kˣ) :
    charIdem (K := K) χ = ((Nat.card G : K)⁻¹) • ∑ g : G, ((χ g⁻¹ : Kˣ) : K) • single g 1 := rfl

@[simp, grind =] theorem coeff_charIdem (χ : G →* Kˣ) (g : G) :
    (charIdem (K := K) χ).coeff g = (Nat.card G : K)⁻¹ * ((χ g⁻¹ : Kˣ) : K) := by
  classical
  rw [charIdem_def, coeff_smul_apply, coeff_sum, _root_.sum_apply, smul_eq_mul]; congr 1
  rw [Finset.sum_eq_single g]
  · simp [coeff_single]
  · intro b _ hbg; simp [coeff_single, hbg]
  · intro h; exact (h (Finset.mem_univ g)).elim

/-- Right multiplication of `charIdem χ` by `single h 1` scales by `χ h`. -/
@[simp] theorem charIdem_mul_single (χ : G →* Kˣ) (h : G) :
    charIdem (K := K) χ * single h 1 = ((χ h : Kˣ) : K) • charIdem (K := K) χ := by
  rw [charIdem_def, smul_mul_assoc, smul_comm ((χ h : Kˣ) : K)]; congr 1
  rw [Finset.sum_mul, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g ↦ ?_
  change ((χ g⁻¹ : Kˣ) : K) • single g (1 : K) * single h 1 =
    ((χ h : Kˣ) : K) • (((χ (g * h)⁻¹ : Kˣ) : K) • single (g * h) 1)
  rw [smul_mul_assoc, single_mul_single, mul_one, smul_smul, ← Units.val_mul, ← map_mul,
    mul_inv_rev, mul_inv_cancel_left]

/-- Left multiplication of `charIdem χ` by `single h 1` scales by `χ h`. -/
@[simp] theorem single_mul_charIdem (χ : G →* Kˣ) (h : G) :
    single h 1 * charIdem (K := K) χ = ((χ h : Kˣ) : K) • charIdem (K := K) χ := by
  rw [charIdem_def, mul_smul_comm, smul_comm ((χ h : Kˣ) : K)]; congr 1
  rw [Finset.mul_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g ↦ ?_
  change single h (1 : K) * (((χ g⁻¹ : Kˣ) : K) • single g 1) =
    ((χ h : Kˣ) : K) • (((χ (h * g)⁻¹ : Kˣ) : K) • single (h * g) 1)
  rw [mul_smul_comm, single_mul_single, mul_one, smul_smul, ← Units.val_mul, mul_inv_rev,
    map_mul, mul_left_comm, ← map_mul, mul_inv_cancel, map_one, mul_one]

private theorem sum_inv_mul_char_eq_ite [DecidableEq (G →* Kˣ)] (χ ψ : G →* Kˣ) :
    ∑ g : G, ((χ g⁻¹ : Kˣ) : K) * ((ψ g : Kˣ) : K) =
      if ψ = χ then (Nat.card G : K) else 0 := by
  have hrewrite (g : G) : ((χ g⁻¹ : Kˣ) : K) * ((ψ g : Kˣ) : K) =
      ((Units.coeHom K).comp (χ⁻¹ * ψ)) g := by simp [Units.val_mul]
  simp_rw [hrewrite]; split_ifs with h
  · subst h; simp [Nat.card_eq_fintype_card]
  · refine sum_hom_units_eq_zero _ fun heq ↦ h ?_
    exact (inv_mul_eq_one.mp (by ext g; simpa using DFunLike.congr_fun heq g)).symm

/-- `fourierAlgHom` sends `charIdem χ` to `Pi.single χ 1` when `(Nat.card G : K) ≠ 0`. -/
theorem fourierAlgHom_charIdem [DecidableEq (G →* Kˣ)] (hcard : (Nat.card G : K) ≠ 0)
    (χ : G →* Kˣ) : fourierAlgHom K G (charIdem (K := K) χ) = Pi.single χ 1 := by
  ext ψ
  simp only [charIdem_def, map_smul, map_sum, Pi.smul_apply, Finset.sum_apply,
    fourierAlgHom_single_one, smul_eq_mul, Pi.single_apply]
  rw [sum_inv_mul_char_eq_ite]; split_ifs
  · exact inv_mul_cancel₀ hcard
  · exact mul_zero _

/-- Orthogonality of character idempotents when `(Nat.card G : K) ≠ 0`. -/
theorem charIdem_mul_charIdem [DecidableEq (G →* Kˣ)] (hcard : (Nat.card G : K) ≠ 0)
    (χ ψ : G →* Kˣ) :
    charIdem (K := K) χ * charIdem (K := K) ψ = if χ = ψ then charIdem (K := K) χ else 0 := by
  conv_lhs => rw [charIdem_def ψ]
  rw [mul_smul_comm, Finset.mul_sum]; simp_rw [mul_smul_comm, charIdem_mul_single, smul_smul]
  rw [← Finset.sum_smul, smul_smul, sum_inv_mul_char_eq_ite ψ χ]
  split_ifs with h
  · subst h; rw [inv_mul_cancel₀ hcard, one_smul]
  · simp

/-- Each character idempotent `charIdem χ` is idempotent when `(Nat.card G : K) ≠ 0`. -/
theorem isIdempotentElem_charIdem (hcard : (Nat.card G : K) ≠ 0) (χ : G →* Kˣ) :
    IsIdempotentElem (charIdem (K := K) χ) := by
  classical
  change charIdem (K := K) χ * charIdem (K := K) χ = charIdem (K := K) χ
  rw [charIdem_mul_charIdem hcard χ χ, ite_eq_left rfl]
end CharIdem

section FourierEquiv
variable {K G : Type*} [Field K] [CommGroup G] [HasEnoughRootsOfUnity K (Monoid.exponent G)]

/-- Over a finite abelian group with enough roots of unity, the character idempotents sum to `1`. -/
@[simp] theorem sum_charIdem [Fintype G] : ∑ χ : G →* Kˣ, charIdem (K := K) χ = 1 := by
  classical
  have hcard : (Nat.card G : K) ≠ 0 := natCard_ne_zero_of_hasEnoughRootsOfUnity
  ext g; rw [coeff_sum, _root_.sum_apply]; simp_rw [coeff_charIdem]
  rw [← Finset.mul_sum, CommGroup.sum_monoidHom_apply_eq_ite, inv_eq_one, one_def, coeff_single,
    Finsupp.single_apply]
  by_cases hg : g = 1
  · subst hg; simp only [ite_eq_left]; exact inv_mul_cancel₀ hcard
  · simp [hg]

variable (K G) in
/-- **Fourier isomorphism** `MonoidAlgebra K G ≃ₐ[K] ((G →* Kˣ) → K)` for a finite abelian group
`G` over a field `K` with enough `Monoid.exponent G`-th roots of unity. -/
noncomputable def fourierAlgEquiv [Finite G] : MonoidAlgebra K G ≃ₐ[K] ((G →* Kˣ) → K) :=
  let _ : Fintype G := Fintype.ofFinite G
  AlgEquiv.ofBijective (fourierAlgHom K G) <| by
    classical
    have hcard : (Nat.card G : K) ≠ 0 := natCard_ne_zero_of_hasEnoughRootsOfUnity
    refine ⟨fun x y hxy ↦ ?_, fun f ↦ ⟨∑ χ : G →* Kˣ, f χ • charIdem (K := K) χ, ?_⟩⟩
    · have hleft (z : MonoidAlgebra K G) :
          ∑ χ : G →* Kˣ, fourierAlgHom K G z χ • charIdem (K := K) χ = z := by
        induction z using induction_linear with
        | zero => simp
        | add a b ha hb =>
          simp only [map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib, ha, hb]
        | single g r =>
          simp only [fourierAlgHom_single, mul_smul]; rw [← Finset.smul_sum]
          have hmul : ∑ χ : G →* Kˣ, ((χ g : Kˣ) : K) • charIdem (K := K) χ = single g 1 := by
            simp_rw [← charIdem_mul_single]; rw [← Finset.sum_mul, sum_charIdem, one_mul]
          rw [hmul, smul_single, smul_eq_mul, mul_one]
      rw [← hleft x, ← hleft y, hxy]
    · ext ψ; simp [fourierAlgHom_charIdem hcard, Pi.single_apply]

theorem fourierAlgEquiv_def [Finite G] : (fourierAlgEquiv K G).toAlgHom = fourierAlgHom K G := rfl

@[simp, grind =] theorem fourierAlgEquiv_apply [Finite G] (x : MonoidAlgebra K G) :
    fourierAlgEquiv K G x = fourierAlgHom K G x := rfl

@[simp] theorem fourierAlgEquiv_single [Finite G] (g : G) (r : K) (χ : G →* Kˣ) :
    fourierAlgEquiv K G (single g r) χ = r * (χ g : K) := fourierAlgHom_single g r χ

@[simp, grind =] theorem fourierAlgEquiv_symm_apply [Fintype G] (f : (G →* Kˣ) → K) :
    (fourierAlgEquiv K G).symm f = ∑ χ : G →* Kˣ, f χ • charIdem (K := K) χ := by
  classical
  have hcard : (Nat.card G : K) ≠ 0 := natCard_ne_zero_of_hasEnoughRootsOfUnity
  apply (fourierAlgEquiv K G).injective; rw [AlgEquiv.apply_symm_apply]
  ext ψ; simp [fourierAlgEquiv_apply, fourierAlgHom_charIdem hcard, Pi.single_apply]

theorem fourierAlgEquiv_charIdem [Fintype G] [DecidableEq (G →* Kˣ)] (χ : G →* Kˣ) :
    fourierAlgEquiv K G (charIdem (K := K) χ) = Pi.single χ 1 :=
  fourierAlgHom_charIdem natCard_ne_zero_of_hasEnoughRootsOfUnity χ

theorem fourierAlgEquiv_symm_piSingle [Fintype G] [DecidableEq (G →* Kˣ)]
    (χ : G →* Kˣ) : (fourierAlgEquiv K G).symm (Pi.single χ 1) = charIdem (K := K) χ := by
  apply (fourierAlgEquiv K G).injective; rw [AlgEquiv.apply_symm_apply, fourierAlgEquiv_charIdem]
end FourierEquiv

/-- **Splitting `TFAE` for finite abelian group algebras**: over a field `K` and finite abelian
group `G`, dual self-isomorphism, Fourier splitting `K[G] ≃ₐ[K] ((G →* Kˣ) → K)`, product splitting
`K[G] ≃ₐ[K] (G → K)`, `HasEnoughRootsOfUnity K (Monoid.exponent G)`, and the elementwise
characteristic/primitive-root criterion are all equivalent. -/
theorem split_tfae (K G : Type*) [Field K] [CommGroup G] [Finite G] :
    [ Nonempty ((G →* Kˣ) ≃* G),
      Nonempty (MonoidAlgebra K G ≃ₐ[K] ((G →* Kˣ) → K)),
      Nonempty (MonoidAlgebra K G ≃ₐ[K] (G → K)),
      HasEnoughRootsOfUnity K (Monoid.exponent G),
      ∀ g : G, ¬ (ringChar K ∣ orderOf g) ∧ ∃ ζ : K, IsPrimitiveRoot ζ (orderOf g) ].TFAE := by
  tfae_have 1 → 4 := fun ⟨e⟩ ↦ hasEnoughRootsOfUnity_of_card_le (Nat.card_congr e.toEquiv).symm.le
  tfae_have 2 → 4 := fun ⟨φ⟩ ↦ hasEnoughRootsOfUnity_of_card_le (natCard_eq_of_algEquiv_pi φ).le
  tfae_have 3 → 4 := fun ⟨φ⟩ ↦ hasEnoughRootsOfUnity_of_card_le
    (Nat.card_le_card_of_injective _ (injective_evalChar_of_algEquiv φ))
  tfae_have 4 → 1 := fun _ ↦ CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G K
  tfae_have 4 → 2 := fun _ ↦ ⟨fourierAlgEquiv K G⟩
  tfae_have 4 → 3 := fun _ ↦ by
    obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G K
    exact ⟨(fourierAlgEquiv K G).trans (AlgEquiv.piCongrLeft' K (fun _ ↦ K) e.toEquiv)⟩
  tfae_have 4 ↔ 5 := hasEnoughRootsOfUnity_exponent_iff
  tfae_finish

/-! ### 4. Uniqueness of Fourier splitting up to coordinate permutation -/

section Uniqueness
variable {K G ι : Type*} [Field K] [Group G]

/-- **Uniqueness of the Fourier isomorphism up to coordinate permutation**: for any finite group
`G` (not assumed abelian), any finite type `ι`, and any `ψ : MonoidAlgebra K G ≃ₐ[K] (ι → K)`,
there exists a unique bijection `σ : ι ≃ (G →* Kˣ)` such that
`ψ (single g 1) i = (σ i g : K)` for all `g : G` and `i : ι`. -/
theorem algEquiv_pi_eq_comp_perm [Finite G] [Finite ι] (ψ : MonoidAlgebra K G ≃ₐ[K] (ι → K)) :
    ∃! σ : ι ≃ (G →* Kˣ), ∀ g : G, ∀ i : ι, ψ (single g 1) i = (σ i g : K) := by
  let instComm : CommGroup G := { ‹Group G› with mul_comm := isMulCommutative_of_algEquiv_pi ψ }
  let toChar : ι → (G →* Kˣ) := fun i ↦
    algHomEquivChar ((Pi.evalAlgHom K (fun _ : ι ↦ K) i).comp ψ.toAlgHom)
  have hinj : Function.Injective toChar := injective_evalChar_of_algEquiv ψ
  have hle₁ : Nat.card ι ≤ Nat.card (G →* Kˣ) := Nat.card_le_card_of_injective toChar hinj
  have hle₂ : Nat.card (G →* Kˣ) ≤ Nat.card G := @card_monoidHom_le_card K G _ _ instComm _
  have hbij : Function.Bijective toChar := (Nat.bijective_iff_injective_and_card toChar).mpr
    ⟨hinj, le_antisymm hle₁ (natCard_eq_of_algEquiv_pi ψ ▸ hle₂)⟩
  refine ⟨Equiv.ofBijective toChar hbij, fun g i ↦ ?_, fun τ hτ ↦ ?_⟩
  · change ψ (single g 1) i = (toChar i g : K); rw [coe_algHomEquivChar_apply]; rfl
  · ext i g; refine (hτ g i).symm.trans ?_
    change ψ (single g 1) i = (toChar i g : K); rw [coe_algHomEquivChar_apply]; rfl

/-- Full-element form of Fourier uniqueness: if `σ : ι ≃ (G →* Kˣ)` matches `ψ` on `single g 1`,
then `ψ x i = fourierAlgHom K G x (σ i)` for all `x : MonoidAlgebra K G` and `i : ι`. -/
theorem algEquiv_pi_apply_eq_fourierAlgHom (ψ : MonoidAlgebra K G ≃ₐ[K] (ι → K))
    {σ : ι ≃ (G →* Kˣ)} (hσ : ∀ g : G, ∀ i : ι, ψ (single g 1) i = (σ i g : K))
    (x : MonoidAlgebra K G) (i : ι) : ψ x i = fourierAlgHom K G x (σ i) := by
  induction x using induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single g r =>
    rw [show single g r = r • single g 1 by simp [smul_single], map_smul, Pi.smul_apply, hσ g i,
      map_smul, Pi.smul_apply, fourierAlgHom_single_one]
end Uniqueness

end MonoidAlgebra

/-! ### 5. Kochetov's coboundary and splitting theorem for twisted group algebras -/

namespace TauCeti.TwistedMonoidAlgebra

section CoboundaryFromAlgHom
variable {K H : Type*} [CommSemiring K]

/-- Over a nontrivial commutative semiring `K`, `twistedMonoidAlgebra K H α` is nontrivial. -/
instance instNontrivial [Nontrivial K] [Monoid H] {α : H → H → Kˣ} [IsFactorSet α] :
    Nontrivial (twistedMonoidAlgebra K H α) := by
  refine ⟨1, 0, fun h ↦ one_ne_zero (α := K) ?_⟩
  have h1 : ((of (1 : H) : twistedMonoidAlgebra K H α) : Module.End K (H →₀ K))
      (Finsupp.single (1 : H) (1 : K)) = 0 := by rw [of_one, h]; rfl
  simpa [coe_of, twistedTranslation_single, IsFactorSet.one_left] using
    congrArg (fun f : H →₀ K ↦ f (1 : H)) h1

variable [Group H] {α : H → H → Kˣ} [IsFactorSet α]

/-- Cochain `c : H → Kˣ` extracted from `π : twistedMonoidAlgebra K H α →ₐ[K] K` via `π (of h)`. -/
noncomputable def coboundaryOfAlgHom (π : twistedMonoidAlgebra K H α →ₐ[K] K) (h : H) : Kˣ :=
  ((isUnit_of (k := K) (α := α) h).map π.toMonoidHom).unit

theorem coboundaryOfAlgHom_def (π : twistedMonoidAlgebra K H α →ₐ[K] K) (h : H) :
    coboundaryOfAlgHom π h = ((isUnit_of (k := K) (α := α) h).map π.toMonoidHom).unit := rfl

@[simp, grind =] theorem coe_coboundaryOfAlgHom (π : twistedMonoidAlgebra K H α →ₐ[K] K) (h : H) :
    (coboundaryOfAlgHom π h : K) = π (of h) := IsUnit.unit_spec _

@[simp] theorem coboundaryOfAlgHom_one (π : twistedMonoidAlgebra K H α →ₐ[K] K) :
    coboundaryOfAlgHom π 1 = 1 := Units.ext <| by simp

/-- **Coboundary identity**: `coboundaryOfAlgHom π` trivializes the factor set `α`. -/
theorem coboundaryOfAlgHom_spec (π : twistedMonoidAlgebra K H α →ₐ[K] K) (g h : H) :
    α g h * coboundaryOfAlgHom π (g * h) = coboundaryOfAlgHom π g * coboundaryOfAlgHom π h :=
  Units.ext <| by
    simp only [Units.val_mul, coe_coboundaryOfAlgHom]
    calc (α g h : K) * π (of (g * h)) = π ((α g h : K) • of (g * h)) := by
          rw [map_smul, smul_eq_mul]
      _ = π (of g * of h) := by rw [of_mul_of]
      _ = π (of g) * π (of h) := map_mul π _ _

/-- Any `π : twistedMonoidAlgebra K H α →ₐ[K] K` witnesses that `α` is a coboundary. -/
theorem exists_coboundary_of_algHom (π : twistedMonoidAlgebra K H α →ₐ[K] K) :
    ∃ c : H → Kˣ, c 1 = 1 ∧ ∀ g h : H, α g h * c (g * h) = c g * c h :=
  ⟨coboundaryOfAlgHom π, coboundaryOfAlgHom_one π, coboundaryOfAlgHom_spec π⟩

/-- Graded `K`-algebra equivalence `twistedMonoidAlgebra K H α ≃ₐᵍ[K] MonoidAlgebra K H` induced
by any `K`-algebra homomorphism `π : twistedMonoidAlgebra K H α →ₐ[K] K`. -/
noncomputable def gradedAlgEquivOfAlgHom [DecidableEq H]
    (π : twistedMonoidAlgebra K H α →ₐ[K] K) : grade K H α ≃ₐᵍ[K] MonoidAlgebra.grade K :=
  GradedAlgEquiv.trans
    (gradedEquivOfCoboundary (1 : H → H → Kˣ) α (coboundaryOfAlgHom π)
      (fun g h ↦ by simpa using coboundaryOfAlgHom_spec π g h))
    (monoidAlgebraGradedEquiv K H)

theorem gradedAlgEquivOfAlgHom_def [DecidableEq H] (π : twistedMonoidAlgebra K H α →ₐ[K] K) :
    gradedAlgEquivOfAlgHom π = GradedAlgEquiv.trans
      (gradedEquivOfCoboundary (1 : H → H → Kˣ) α (coboundaryOfAlgHom π)
        (fun g h ↦ by simpa using coboundaryOfAlgHom_spec π g h))
      (monoidAlgebraGradedEquiv K H) := rfl

@[simp, grind =] theorem gradedAlgEquivOfAlgHom_of [DecidableEq H]
    (π : twistedMonoidAlgebra K H α →ₐ[K] K) (h : H) :
    gradedAlgEquivOfAlgHom π (of h) = MonoidAlgebra.single h (π (of h)) := by
  simp [gradedAlgEquivOfAlgHom_def, map_smul, MonoidAlgebra.smul_single]

/-- **Kochetov's coboundary and splitting theorem (general form)**: if `K` is a nontrivial
commutative semiring, `H` is a group, and `φ : twistedMonoidAlgebra K H α ≃ₐ[K] (ι → K)`, then `α`
is a coboundary, `twistedMonoidAlgebra K H α ≃ₐᵍ[K] MonoidAlgebra K H`,
`MonoidAlgebra K H ≃ₐ[K] (ι → K)`, and `H` is automatically commutative. -/
theorem split_monoidAlgebra_of_pi_equiv [Nontrivial K] [DecidableEq H] {ι : Type*}
    (φ : twistedMonoidAlgebra K H α ≃ₐ[K] (ι → K)) :
    (∃ c : H → Kˣ, c 1 = 1 ∧ ∀ g h : H, α g h * c (g * h) = c g * c h) ∧
      Nonempty (grade K H α ≃ₐᵍ[K] MonoidAlgebra.grade K) ∧
      Nonempty (MonoidAlgebra K H ≃ₐ[K] (ι → K)) ∧ (∀ g h : H, g * h = h * g) := by
  have ⟨i₀⟩ : Nonempty ι := by
    by_contra hempty; have : IsEmpty ι := not_nonempty_iff.mp hempty
    have : Subsingleton (twistedMonoidAlgebra K H α) := φ.toEquiv.subsingleton
    exact false_of_nontrivial_of_subsingleton (twistedMonoidAlgebra K H α)
  let π := (Pi.evalAlgHom K (fun _ : ι ↦ K) i₀).comp φ.toAlgHom
  let e : grade K H α ≃ₐᵍ[K] MonoidAlgebra.grade K := gradedAlgEquivOfAlgHom π
  exact ⟨exists_coboundary_of_algHom π, ⟨e⟩, ⟨e.toAlgEquiv.symm.trans φ⟩,
    MonoidAlgebra.isMulCommutative_of_algEquiv_pi (e.toAlgEquiv.symm.trans φ)⟩
end CoboundaryFromAlgHom

section KochetovField
variable {K H ι : Type*} [Field K] [CommGroup H] [Finite H] [Finite ι]
  {α : H → H → Kˣ} [IsFactorSet α]

/-- Over a field `K` and finite abelian group `H`, if `twistedMonoidAlgebra K H α ≃ₐ[K] (ι → K)`,
then `K` has enough `Monoid.exponent H`-th roots of unity. -/
theorem hasEnoughRootsOfUnity_of_algEquiv_pi (φ : twistedMonoidAlgebra K H α ≃ₐ[K] (ι → K)) :
    HasEnoughRootsOfUnity K (Monoid.exponent H) := by
  classical
  obtain ⟨_, _, ⟨ψ⟩, _⟩ := split_monoidAlgebra_of_pi_equiv φ
  obtain ⟨σ, _, _⟩ := MonoidAlgebra.algEquiv_pi_eq_comp_perm ψ
  exact MonoidAlgebra.hasEnoughRootsOfUnity_of_card_le
    (MonoidAlgebra.natCard_eq_of_algEquiv_pi ψ ▸ (Nat.card_congr σ).le)

/-- **Kochetov's splitting theorem**: over a field `K` and finite abelian group `H`, if
`twistedMonoidAlgebra K H α ≃ₐ[K] (ι → K)`, then `MonoidAlgebra K H ≃ₐ[K] (H → K)`. -/
theorem nonempty_monoidAlgebra_pi_self_of_algEquiv_pi
    (φ : twistedMonoidAlgebra K H α ≃ₐ[K] (ι → K)) :
    Nonempty (MonoidAlgebra K H ≃ₐ[K] (H → K)) :=
  ((MonoidAlgebra.split_tfae K H).out 4 3).mp (hasEnoughRootsOfUnity_of_algEquiv_pi φ)
end KochetovField

end TauCeti.TwistedMonoidAlgebra

/-! ### 6. Concrete `[Nontrivial]` separating witnesses -/

namespace MonoidAlgebra

private theorem exponent_multiplicative_zmod (n : ℕ) :
    Monoid.exponent (Multiplicative (ZMod n)) = n :=
  Nat.dvd_antisymm
    (Monoid.exponent_dvd_of_forall_pow_eq_one fun g ↦ by
      change Multiplicative.ofAdd (n • g.toAdd) = 1; rw [show n • g.toAdd = 0 by simp]; rfl)
    (by simpa only [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one] using
      Monoid.order_dvd_exponent (Multiplicative.ofAdd (1 : ZMod n)))

/-- Positive witness: `ℚ` has enough `2`nd roots of unity for `Multiplicative (ZMod 2)`. -/
theorem hasEnoughRootsOfUnity_rat_zmod_two :
    HasEnoughRootsOfUnity ℚ (Monoid.exponent (Multiplicative (ZMod 2))) := by
  rw [exponent_multiplicative_zmod 2]
  exact ⟨⟨-1, IsPrimitiveRoot.neg_one 0 (by decide)⟩, rootsOfUnity.isCyclic ℚ 2⟩

/-- Positive witness: `ℚ[C₂]` splits completely as `Fin 2 → ℚ`. -/
theorem nonempty_algEquiv_rat_zmod_two_fin_two :
    Nonempty (MonoidAlgebra ℚ (Multiplicative (ZMod 2)) ≃ₐ[ℚ] (Fin 2 → ℚ)) := by
  obtain ⟨φ⟩ := ((split_tfae ℚ (Multiplicative (ZMod 2))).out 4 3).mp
    hasEnoughRootsOfUnity_rat_zmod_two
  exact ⟨φ.trans (AlgEquiv.piCongrLeft' ℚ (fun _ ↦ ℚ)
    (Multiplicative.toAdd.trans (ZMod.finEquiv 2).symm.toEquiv))⟩

/-- Negative witness (bad characteristic): `ZMod 2` lacks enough roots for `C₂`. -/
theorem not_hasEnoughRootsOfUnity_zmod_two :
    ¬ HasEnoughRootsOfUnity (ZMod 2) (Monoid.exponent (Multiplicative (ZMod 2))) := by
  intro hroot
  have hndvd := ((hasEnoughRootsOfUnity_exponent_iff (K := ZMod 2)
    (G := Multiplicative (ZMod 2))).mp hroot (Multiplicative.ofAdd (1 : ZMod 2))).1
  rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one, ringChar.eq (ZMod 2) 2] at hndvd
  exact hndvd (dvd_refl 2)

/-- Negative witness (bad characteristic): `(ZMod 2)[C₂]` does not split as `C₂ → ZMod 2`. -/
theorem not_nonempty_algEquiv_zmod_two :
    ¬ Nonempty (MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2)) ≃ₐ[ZMod 2]
      (Multiplicative (ZMod 2) → ZMod 2)) :=
  fun h ↦ not_hasEnoughRootsOfUnity_zmod_two
    (((split_tfae (ZMod 2) (Multiplicative (ZMod 2))).out 3 4).mp h)

/-- Negative witness (char `0`, missing 4th root): `ℚ` lacks enough roots for `C₄`. -/
theorem not_hasEnoughRootsOfUnity_rat_zmod_four :
    ¬ HasEnoughRootsOfUnity ℚ (Monoid.exponent (Multiplicative (ZMod 4))) := by
  intro hroot; rw [exponent_multiplicative_zmod 4] at hroot
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℚ 4
  rcases sq_eq_one_iff.mp (show (ζ ^ 2) ^ 2 = 1 by rw [← pow_mul]; exact hζ.pow_eq_one) with
    h1 | hm1
  · have := hζ.dvd_of_pow_eq_one 2 h1; omega
  · have hnonneg : (0 : ℚ) ≤ ζ ^ 2 := sq_nonneg ζ
    rw [hm1] at hnonneg; exact absurd hnonneg (by norm_num)

/-- Negative witness (missing root of unity): `ℚ[C₄]` does not split as `C₄ → ℚ`. -/
theorem not_nonempty_algEquiv_rat_zmod_four :
    ¬ Nonempty (MonoidAlgebra ℚ (Multiplicative (ZMod 4)) ≃ₐ[ℚ]
      (Multiplicative (ZMod 4) → ℚ)) :=
  fun h ↦ not_hasEnoughRootsOfUnity_rat_zmod_four
    (((split_tfae ℚ (Multiplicative (ZMod 4))).out 3 4).mp h)

/-- Negative witness (nonabelian group): `ℚ[S₃]` is not isomorphic to `ι → ℚ` for any `ι`. -/
theorem not_nonempty_algEquiv_perm_fin_three (ι : Type*) :
    ¬ Nonempty (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) ≃ₐ[ℚ] (ι → ℚ)) := by
  rintro ⟨ψ⟩
  have hval := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0)
    (isMulCommutative_of_algEquiv_pi ψ (Equiv.swap (0 : Fin 3) 1) (Equiv.swap 1 2))
  revert hval; decide

end MonoidAlgebra
