module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.GroupTheory.Frattini
public import Mathlib.GroupTheory.Rank

import Mathlib.Order.ZornAtoms
import TauCeti.GroupTheory.Gaschutz
import TauCeti.GroupTheory.GroupAction.Free

/-!
# Eulerian Generating-Tuple Functions, Möbius Inversion, and Frattini Rank

Given a group `G` and an index type `ι`, Hall's *Eulerian generating-tuple count*
`PaperLib.Group.eulerianCard G ι` (`φ(G, ι)`) is the natural-number cardinality of the set of
generating `ι`-tuples `{x : ι → G // Subgroup.closure (Set.range x) = ⊤}`, with `n`-th
specialization `PaperLib.Group.eulerianRank G n = PaperLib.Group.eulerianCard G (Fin n)`
(`φ_n(G)`). Along a group homomorphism `f : G →* H` and an `ι`-tuple `h : ι → H`, Gaschütz's
*generating lift multiplicity* `PaperLib.MonoidHom.generatingLiftCard f h` (`N_f(h)`) counts
generating `ι`-tuples `x : ι → G` lifting `h` (`f ∘ x = h`).

This module establishes:
1. Universal free-group lifting bijections between generating `ι`-tuples of `G` and surjective
   homomorphisms `FreeGroup ι →* G`, invariance of `PaperLib.Group.eulerianCard` across
   `G ≃* G'` and `ι ≃ ι'`, the minimal generator rank threshold
   `0 < PaperLib.Group.eulerianRank G n ↔ Group.rank G ≤ n` for finite `G`, and the free
   `MulAut G` action showing `Nat.card (MulAut G)` divides `PaperLib.Group.eulerianCard G ι`.
2. Hall's subgroup-lattice partition `∑ L ≤ K, φ(L, ι) = |K|^{|ι|}` (in both typeclass-free
   `finsum` form and `Finset.Iic` form) and Hall's downward Möbius inversion formula
   `(φ(K, ι) : ℤ) = ∑ L ≤ K, μ(L, K) * |L|^{|ι|}` on `Subgroup G`.
3. Gaschütz's uniform lift multiplicity invariance `N_f(h) = N_f(h') ≤ |ker f|^{|ι|}`, the exact
   product and ratio formulas `φ(G, ι) = φ(H, ι) * N_f(h)` and `N_f(h) = φ(G, ι) / φ(H, ι)`,
   unconditional divisibility `φ(H, ι) ∣ φ(G, ι)` along surjections of finite groups, and
   cardinality-preserving finite generating-subset lifting.
4. The coatomic Frattini kernel characterization (`f.ker ≤ frattini G` iff no proper subgroup maps
   onto `H` iff every lift of `h` generates `G`), saturation `N_f(h) = |ker f|^{|ι|} ↔
   f.ker ≤ frattini G`, Zorn coatomicity `PaperLib.Group.FG.isCoatomic_subgroup` for finitely
   generated groups, Frattini quotient rank invariance
   `Group.rank (G ⧸ frattini G) = Group.rank G`, infinite generator-lifting failure on
   `Multiplicative ℤ →* Multiplicative (ZMod 5)`, and nontrivial evaluations on
   `Multiplicative (ZMod 4)` and `Multiplicative (ZMod 2 × ZMod 2)`.

## Main declarations

- `PaperLib.Group.eulerianCard`, `PaperLib.Group.eulerianRank`,
  `PaperLib.Group.eulerianCard_pos_of_closure_range_eq_top`,
  `PaperLib.MonoidHom.generatingLiftCard`:
  Eulerian generating-tuple count `φ(G, ι)`, `n`-th Eulerian number `φ_n(G)`, and generating lift
  multiplicity `N_f(h)`.
- `PaperLib.Group.generatingTupleEquivSurjectiveFreeGroupLift`,
  `PaperLib.Group.eulerianCard_eq_card_surjective_freeGroupHom`,
  `PaperLib.Group.generatingTupleEquivCongr`, `PaperLib.Group.eulerianCard_congr`,
  `PaperLib.Group.eulerianRank_congr`:
  universal free-group epimorphism bijection and isomorphism invariance.
- `PaperLib.Group.eulerianRank_pos_iff_rank_le`,
  `PaperLib.Group.eulerianRank_eq_zero_iff_lt_rank`:
  rank threshold for `PaperLib.Group.eulerianRank` on finite groups.
- `PaperLib.Group.instMulActionMulAutGeneratingTuple`,
  `PaperLib.Group.instIsCancelSMulMulAutGeneratingTuple`, `PaperLib.MulAut.card_dvd_eulerianCard`:
  free `MulAut G` action on generating tuples and automorphism-order divisibility.
- `PaperLib.Subgroup.finsum_eulerianCard_eq_card_pow`,
  `PaperLib.Group.finsum_eulerianCard_eq_card_pow`,
  `PaperLib.Subgroup.sum_Iic_eulerianCard_eq_card_pow`,
  `PaperLib.Group.sum_Iic_eulerianCard_eq_card_pow`,
  `PaperLib.Subgroup.eulerianCard_eq_sum_Iic_mu_mul_card_pow`,
  `PaperLib.Group.eulerianCard_eq_sum_Iic_mu_mul_card_pow`:
  Hall's subgroup-lattice partition and downward Möbius inversion formulas.
- `PaperLib.MonoidHom.generatingLiftCard_congr`,
  `PaperLib.MonoidHom.generatingLiftCard_le_card_ker_pow`,
  `PaperLib.MonoidHom.eulerianCard_pos_of_closure_range_eq_top`,
  `PaperLib.MonoidHom.eulerianCard_eq_mul_generatingLiftCard`,
  `PaperLib.MonoidHom.generatingLiftCard_eq_div_eulerianCard`,
  `PaperLib.MonoidHom.eulerianCard_dvd_of_surjective`,
  `PaperLib.MonoidHom.exists_finset_card_eq_and_coe_image_eq_and_closure_eq_top`,
  `PaperLib.MonoidHom.exists_finset_card_eq_and_image_eq_and_closure_eq_top`:
  Gaschütz's lift multiplicity bounds, quotient formula, divisibility, and finite set lifting.
- `PaperLib.MonoidHom.ker_le_frattini_tfae`,
  `PaperLib.MonoidHom.ker_le_frattini_iff_forall_map_eq_top`,
  `PaperLib.MonoidHom.ker_le_frattini_iff_forall_comp_eq_closure_eq_top`,
  `PaperLib.MonoidHom.eulerianCard_eq_card_ker_pow_mul_of_ker_le_frattini`,
  `PaperLib.MonoidHom.generatingLiftCard_eq_card_ker_pow_iff_ker_le_frattini`,
  `PaperLib.MonoidHom.eulerianCard_eq_card_ker_pow_mul_iff_ker_le_frattini`:
  coatomic Frattini kernel equivalences and lift-multiplicity saturation.
- `PaperLib.Group.FG.isCoatomic_subgroup`, `PaperLib.Group.rank_quotient_eq_of_le_frattini`,
  `PaperLib.Group.FG.rank_quotient_frattini`:
  coatomicity of `Subgroup G` and Frattini rank invariance for finitely generated groups.
- `PaperLib.Group.intModFiveMulHom`, `PaperLib.Group.intModFiveMulHom_apply`,
  `PaperLib.Group.intModFiveMulHom_surjective`,
  `PaperLib.Group.not_exists_comp_intModFiveMulHom_eq_two_and_closure_eq_top`,
  `PaperLib.Group.eulerianRank_multiplicative_zmod_four_one`,
  `PaperLib.Group.eulerianRank_multiplicative_zmod_two_prod_one`:
  infinite counterexample to Gaschütz's lemma and concrete nontrivial evaluations.
-/

public section

namespace PaperLib.Group

section Definitions

/-- Hall's Eulerian generating-tuple count `φ(G, ι)` of a group `G` indexed by `ι`: the
natural-number cardinality `Nat.card` of the type of `ι`-tuples `x : ι → G` whose range generates
`G` (`Subgroup.closure (Set.range x) = ⊤`). -/
noncomputable def eulerianCard (G ι : Type*) [Group G] : ℕ :=
  Nat.card {x : ι → G // Subgroup.closure (Set.range x) = ⊤}

/-- Definitional unfolding of `PaperLib.Group.eulerianCard`. -/
theorem eulerianCard_def (G ι : Type*) [Group G] :
    eulerianCard G ι = Nat.card {x : ι → G // Subgroup.closure (Set.range x) = ⊤} := by rfl

/-- Over an empty index type, a subsingleton group has a unique generating tuple. -/
@[simp, grind =]
theorem eulerianCard_of_isEmpty_of_subsingleton (G ι : Type*) [Group G] [IsEmpty ι]
    [Subsingleton G] :
    eulerianCard G ι = 1 := by
  rw [eulerianCard_def]
  have : Unique {x : ι → G // Subgroup.closure (Set.range x) = ⊤} :=
    { default := ⟨isEmptyElim, Subsingleton.elim _ _⟩
      uniq := fun ⟨x, _⟩ ↦ Subtype.ext (funext isEmptyElim) }
  exact Nat.card_unique

/-- Over an empty index type, a nontrivial group admits no generating tuple. -/
@[simp, grind =]
theorem eulerianCard_of_isEmpty_of_nontrivial (G ι : Type*) [Group G] [IsEmpty ι]
    [Nontrivial G] :
    eulerianCard G ι = 0 := by
  rw [eulerianCard_def]
  refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨x, hx⟩ ↦ ?_⟩)
  rw [Set.range_eq_empty x, Subgroup.closure_empty] at hx
  exact bot_ne_top hx

/-- Every `ι`-tuple into a trivial group generates it, so `PaperLib.Group.eulerianCard G ι = 1`
when `G` is a subsingleton (for any index type `ι`, since `ι → G` is a subsingleton). -/
@[simp, grind =]
theorem eulerianCard_subsingleton (G ι : Type*) [Group G] [Subsingleton G] :
    eulerianCard G ι = 1 := by
  rw [eulerianCard_def]
  have : Unique {x : ι → G // Subgroup.closure (Set.range x) = ⊤} :=
    { default := ⟨fun _ ↦ 1, Subsingleton.elim _ _⟩
      uniq := fun ⟨x, _⟩ ↦ Subtype.ext (Subsingleton.elim _ _) }
  exact Nat.card_unique

/-- Hall's `n`-th Eulerian number `φ_n(G)` of a group `G`, counting generating `n`-tuples
`Fin n → G`. -/
noncomputable def eulerianRank (G : Type*) [Group G] (n : ℕ) : ℕ :=
  eulerianCard G (Fin n)

/-- Definitional unfolding of `PaperLib.Group.eulerianRank`. -/
theorem eulerianRank_def (G : Type*) [Group G] (n : ℕ) :
    eulerianRank G n = eulerianCard G (Fin n) := by rfl

/-- For a subsingleton group `G`, `PaperLib.Group.eulerianRank G n = 1` for every `n : ℕ`. -/
@[simp, grind =]
theorem eulerianRank_subsingleton (G : Type*) [Group G] [Subsingleton G] (n : ℕ) :
    eulerianRank G n = 1 :=
  eulerianCard_subsingleton G (Fin n)

/-- If `G` and `ι` are finite and `h : ι → G` generates `G`, then
`0 < PaperLib.Group.eulerianCard G ι`. -/
theorem eulerianCard_pos_of_closure_range_eq_top {G ι : Type*} [Group G] [Finite G] [Finite ι]
    {h : ι → G} (hh : Subgroup.closure (Set.range h) = ⊤) :
    0 < eulerianCard G ι := by
  rw [eulerianCard_def, Nat.card_pos_iff]
  exact ⟨⟨⟨h, hh⟩⟩, inferInstance⟩

/-- The `0`-th Eulerian number of a subsingleton group equals `1` (convenience specialization of
`PaperLib.Group.eulerianRank_subsingleton`). -/
theorem eulerianRank_zero_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    eulerianRank G 0 = 1 :=
  eulerianRank_subsingleton G 0

/-- The `0`-th Eulerian number of a nontrivial group equals `0`. -/
@[simp, grind =]
theorem eulerianRank_zero_of_nontrivial (G : Type*) [Group G] [Nontrivial G] :
    eulerianRank G 0 = 0 :=
  eulerianCard_of_isEmpty_of_nontrivial G (Fin 0)

end Definitions

end PaperLib.Group

namespace PaperLib.MonoidHom

/-- Gaschütz's generating lift multiplicity `N_f(h)` of an `ι`-tuple `h : ι → H` along a group
homomorphism `f : G →* H`: the natural-number cardinality of the set of generating `ι`-tuples
`x : ι → G` satisfying `f ∘ x = h`. -/
noncomputable def generatingLiftCard {G H ι : Type*} [Group G] [Group H]
    (f : G →* H) (h : ι → H) : ℕ :=
  Nat.card {x : ι → G // f ∘ x = h ∧ Subgroup.closure (Set.range x) = ⊤}

/-- Definitional unfolding of `PaperLib.MonoidHom.generatingLiftCard`. -/
theorem generatingLiftCard_def {G H ι : Type*} [Group G] [Group H] (f : G →* H) (h : ι → H) :
    generatingLiftCard f h =
      Nat.card {x : ι → G // f ∘ x = h ∧ Subgroup.closure (Set.range x) = ⊤} := by rfl

end PaperLib.MonoidHom

namespace PaperLib.Group

section FreeGroupAndAutomorphisms

/-- Universal lifting `FreeGroup.lift` restricts to an equivalence between generating `ι`-tuples of
`G` and surjective group homomorphisms `FreeGroup ι →* G`, with inverse `ψ ↦ ψ ∘ FreeGroup.of`. -/
def generatingTupleEquivSurjectiveFreeGroupLift (G ι : Type*) [Group G] :
    {x : ι → G // Subgroup.closure (Set.range x) = ⊤} ≃
      {ψ : FreeGroup ι →* G // Function.Surjective ψ} where
  toFun x := ⟨FreeGroup.lift x.val,
    FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr x.property⟩
  invFun ψ := ⟨ψ.val ∘ FreeGroup.of,
    FreeGroup.lift_surjective_iff_closure_range_eq_top.mp
      ((FreeGroup.lift.apply_symm_apply ψ.val).symm ▸ ψ.property)⟩
  left_inv x := Subtype.ext (FreeGroup.lift.symm_apply_apply x.val)
  right_inv ψ := Subtype.ext (FreeGroup.lift.apply_symm_apply ψ.val)

/-- Forward coercion of `generatingTupleEquivSurjectiveFreeGroupLift` as `FreeGroup.lift`. -/
@[simp, grind =]
theorem generatingTupleEquivSurjectiveFreeGroupLift_apply_coe {G ι : Type*} [Group G]
    (x : {x : ι → G // Subgroup.closure (Set.range x) = ⊤}) :
    (generatingTupleEquivSurjectiveFreeGroupLift G ι x : FreeGroup ι →* G) =
      FreeGroup.lift x.val := by rfl

/-- Inverse coercion of `generatingTupleEquivSurjectiveFreeGroupLift` via `FreeGroup.of`. -/
@[simp, grind =]
theorem generatingTupleEquivSurjectiveFreeGroupLift_symm_apply_coe {G ι : Type*} [Group G]
    (ψ : {ψ : FreeGroup ι →* G // Function.Surjective ψ}) :
    ((generatingTupleEquivSurjectiveFreeGroupLift G ι).symm ψ : ι → G) =
      ψ.val ∘ FreeGroup.of := by rfl

/-- Hall's Eulerian count `PaperLib.Group.eulerianCard G ι` equals the cardinality of the set of
surjective homomorphisms from `FreeGroup ι` onto `G`. -/
theorem eulerianCard_eq_card_surjective_freeGroupHom (G ι : Type*) [Group G] :
    eulerianCard G ι = Nat.card {ψ : FreeGroup ι →* G // Function.Surjective ψ} :=
  Nat.card_congr (generatingTupleEquivSurjectiveFreeGroupLift G ι)

/-- Transport of generating `ι`-tuples along a group isomorphism `eG : G ≃* G'` and an index
equivalence `eI : ι ≃ ι'`. -/
def generatingTupleEquivCongr {G G' ι ι' : Type*} [Group G] [Group G']
    (eG : G ≃* G') (eI : ι ≃ ι') :
    {x : ι → G // Subgroup.closure (Set.range x) = ⊤} ≃
      {y : ι' → G' // Subgroup.closure (Set.range y) = ⊤} where
  toFun x := ⟨eG ∘ x.val ∘ eI.symm, by
    rw [Set.range_comp eG, eI.symm.surjective.range_comp, ← MulEquiv.coe_toMonoidHom,
      ← MonoidHom.map_closure, x.property, Subgroup.map_top_of_surjective _ eG.surjective]⟩
  invFun y := ⟨eG.symm ∘ y.val ∘ eI, by
    rw [Set.range_comp eG.symm, eI.surjective.range_comp, ← MulEquiv.coe_toMonoidHom,
      ← MonoidHom.map_closure, y.property, Subgroup.map_top_of_surjective _ eG.symm.surjective]⟩
  left_inv x := Subtype.ext <| funext fun i ↦ by simp
  right_inv y := Subtype.ext <| funext fun i' ↦ by simp

/-- Underlying tuple of `PaperLib.Group.generatingTupleEquivCongr eG eI x`. -/
@[simp, grind =]
theorem generatingTupleEquivCongr_apply_coe {G G' ι ι' : Type*} [Group G] [Group G']
    (eG : G ≃* G') (eI : ι ≃ ι') (x : {x : ι → G // Subgroup.closure (Set.range x) = ⊤}) :
    (generatingTupleEquivCongr eG eI x : ι' → G') = eG ∘ x.val ∘ eI.symm := by rfl

/-- Underlying tuple of `(PaperLib.Group.generatingTupleEquivCongr eG eI).symm y`. -/
@[simp, grind =]
theorem generatingTupleEquivCongr_symm_apply_coe {G G' ι ι' : Type*} [Group G] [Group G']
    (eG : G ≃* G') (eI : ι ≃ ι') (y : {y : ι' → G' // Subgroup.closure (Set.range y) = ⊤}) :
    ((generatingTupleEquivCongr eG eI).symm y : ι → G) = eG.symm ∘ y.val ∘ eI := by rfl

/-- `PaperLib.Group.eulerianCard` is invariant under group isomorphisms and index bijections. -/
theorem eulerianCard_congr {G G' ι ι' : Type*} [Group G] [Group G']
    (eG : G ≃* G') (eI : ι ≃ ι') :
    eulerianCard G ι = eulerianCard G' ι' :=
  Nat.card_congr (generatingTupleEquivCongr eG eI)

/-- `PaperLib.Group.eulerianRank` is invariant under group isomorphisms. -/
theorem eulerianRank_congr {G G' : Type*} [Group G] [Group G'] (eG : G ≃* G') (n : ℕ) :
    eulerianRank G n = eulerianRank G' n :=
  eulerianCard_congr eG (Equiv.refl (Fin n))

/-- For a finite group `G`, the `n`-th Eulerian number `PaperLib.Group.eulerianRank G n` is
positive if and only if the minimal generator rank `Group.rank G` is at most `n`. -/
theorem eulerianRank_pos_iff_rank_le (G : Type*) [Group G] [Finite G] (n : ℕ) :
    0 < eulerianRank G n ↔ _root_.Group.rank G ≤ n := by
  classical
  cases nonempty_fintype G
  rw [eulerianRank_def, eulerianCard_def, Nat.card_pos_iff]
  refine ⟨fun ⟨⟨x, hx⟩, _⟩ ↦ ?_, fun hn ↦ ⟨?_, inferInstance⟩⟩
  · refine (_root_.Group.rank_le (S := Finset.univ.image x) ?_).trans
      (Finset.card_image_le.trans (by simp))
    simpa [Finset.coe_image] using hx
  · obtain ⟨S, hScard, hS⟩ := _root_.Group.rank_spec G
    rcases S.eq_empty_or_nonempty with rfl | ⟨g₀, hg₀⟩
    · have : Subsingleton G := by
        rw [← _root_.Group.rank_eq_zero_iff, ← hScard, Finset.card_empty]
      exact ⟨fun _ ↦ 1, Subsingleton.elim _ _⟩
    · let e := S.equivFin
      let x : Fin n → G := fun i ↦
        if hi : i.val < S.card then (e.symm ⟨i.val, hi⟩ : G) else g₀
      refine ⟨x, ?_⟩
      have hrange : Set.range x = (S : Set G) := by
        ext g
        simp only [Set.mem_range, Finset.mem_coe]
        refine ⟨?_, fun hg ↦ ?_⟩
        · rintro ⟨i, rfl⟩
          dsimp only [x]
          split_ifs with hi
          · exact (e.symm ⟨i.val, hi⟩).property
          · exact hg₀
        · let j := e ⟨g, hg⟩
          refine ⟨⟨j.val, j.isLt.trans_le (hScard ▸ hn)⟩, ?_⟩
          simp [x, j, j.isLt]
      rw [hrange, hS]

/-- For a finite group `G`, `PaperLib.Group.eulerianRank G n = 0` if and only if
`n < Group.rank G`. -/
theorem eulerianRank_eq_zero_iff_lt_rank (G : Type*) [Group G] [Finite G] (n : ℕ) :
    eulerianRank G n = 0 ↔ n < _root_.Group.rank G := by
  rw [← not_iff_not, ← ne_eq, ← Nat.pos_iff_ne_zero, eulerianRank_pos_iff_rank_le, not_lt]

/-- Pointwise postcomposition action of `MulAut G` on generating `ι`-tuples of `G`. -/
scoped instance instMulActionMulAutGeneratingTuple {G ι : Type*} [Group G] :
    MulAction (MulAut G) {x : ι → G // Subgroup.closure (Set.range x) = ⊤} where
  smul α x := ⟨α ∘ x.val, by
    rw [Set.range_comp, ← MulEquiv.coe_toMonoidHom, ← MonoidHom.map_closure, x.property,
      Subgroup.map_top_of_surjective _ α.surjective]⟩
  one_smul _ := Subtype.ext rfl
  mul_smul _ _ _ := Subtype.ext rfl

/-- Underlying tuple of the `MulAut G` action `α • x` on a generating tuple `x`. -/
@[simp, grind =]
theorem coe_smul_generatingTuple {G ι : Type*} [Group G] (α : MulAut G)
    (x : {x : ι → G // Subgroup.closure (Set.range x) = ⊤}) :
    ((α • x : {x : ι → G // Subgroup.closure (Set.range x) = ⊤}) : ι → G) = α ∘ x.val := by rfl

/-- Equivalence between generating `ι`-tuples of `G` and `{x : ι → G // ...}` induced by
`PaperLib.Group.generatingTupleEquivCongr` on the identity isomorphisms is `Equiv.refl`. -/
@[simp]
theorem generatingTupleEquivCongr_refl (G ι : Type*) [Group G] :
    generatingTupleEquivCongr (MulEquiv.refl G) (Equiv.refl ι) = Equiv.refl _ := by
  ext x i
  rfl

/-- The action of `MulAut G` on generating `ι`-tuples of `G` is free (`IsCancelSMul`), because an
automorphism fixing every coordinate of a generating tuple fixes `G` pointwise. -/
scoped instance instIsCancelSMulMulAutGeneratingTuple {G ι : Type*} [Group G] :
    IsCancelSMul (MulAut G) {x : ι → G // Subgroup.closure (Set.range x) = ⊤} :=
  isCancelSMul_iff_eq_one_of_smul_eq.mpr fun α x hα ↦
    MulEquiv.toMonoidHom_injective <| MonoidHom.eq_of_eqOn_dense x.property fun _ hg ↦ by
      obtain ⟨i, rfl⟩ := hg
      exact congr_fun (congr_arg Subtype.val hα) i

end FreeGroupAndAutomorphisms

end PaperLib.Group

namespace PaperLib

open scoped PaperLib.Group in
/-- The order `Nat.card (MulAut G)` of the automorphism group divides Hall's Eulerian count
`PaperLib.Group.eulerianCard G ι` (unconditionally in `ℕ`, and in particular for finite `G` and
`ι`). -/
theorem MulAut.card_dvd_eulerianCard (G ι : Type*) [_root_.Group G] :
    Nat.card (_root_.MulAut G) ∣ Group.eulerianCard G ι :=
  MulAction.natCard_dvd_natCard_of_isCancelSMul
    (G := _root_.MulAut G) (X := {x : ι → G // _root_.Subgroup.closure (Set.range x) = ⊤})

section HallMoebiusInversion

/-- Equivalence between `ι`-tuples in `G` generating a subgroup `L ≤ G` and generating `ι`-tuples
of `L` viewed as a group. -/
private def closureRangeEqEquiv {G ι : Type*} [_root_.Group G] (L : _root_.Subgroup G) :
    {x : ι → G // _root_.Subgroup.closure (Set.range x) = L} ≃
      {y : ι → L // _root_.Subgroup.closure (Set.range y) = ⊤} where
  toFun x := ⟨fun i ↦ ⟨x.val i, by
      have hi : x.val i ∈ _root_.Subgroup.closure (Set.range x.val) :=
        _root_.Subgroup.subset_closure (Set.mem_range_self i)
      rwa [x.property] at hi⟩, by
    apply _root_.Subgroup.map_injective L.subtype_injective
    rw [_root_.MonoidHom.map_closure, ← Set.range_comp, ← _root_.MonoidHom.range_eq_map,
      L.range_subtype]
    exact x.property⟩
  invFun y := ⟨fun i ↦ (y.val i : G), by
    have hmap := congr_arg (_root_.Subgroup.map L.subtype) y.property
    rwa [_root_.MonoidHom.map_closure, ← Set.range_comp, ← _root_.MonoidHom.range_eq_map,
      L.range_subtype] at hmap⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- **Hall's subgroup-lattice partition identity (`finsum` form).** For any subgroup `K ≤ G` of a
finite group `G` and any finite index type `ι`, the counts `PaperLib.Group.eulerianCard L ι` over
all subgroups `L ≤ K` sum to `Nat.card K ^ Nat.card ι`. -/
theorem Subgroup.finsum_eulerianCard_eq_card_pow {G : Type*} (ι : Type*) [_root_.Group G]
    [Finite G] [Finite ι] (K : _root_.Subgroup G) :
    (∑ᶠ L : {L : _root_.Subgroup G // L ≤ K}, Group.eulerianCard L.val ι) =
      Nat.card K ^ Nat.card ι := by
  classical
  cases nonempty_fintype G
  cases nonempty_fintype ι
  let _ : Fintype (_root_.Subgroup G) := .ofInjective _ SetLike.coe_injective
  rw [finsum_eq_sum_of_fintype]
  have hcard : Nat.card K ^ Nat.card ι =
      Fintype.card {x : ι → G // _root_.Subgroup.closure (Set.range x) ≤ K} := by
    simp only [Nat.card_eq_fintype_card, ← Fintype.card_fun]
    refine Fintype.card_congr
      { toFun := fun y ↦ ⟨fun i ↦ (y i : G), by
          rw [_root_.Subgroup.closure_le, Set.range_subset_iff]
          exact fun i ↦ (y i).property⟩
        invFun := fun x i ↦ ⟨x.val i,
          (_root_.Subgroup.closure_le K).mp x.property (Set.mem_range_self i)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hcard]
  let f : {x : ι → G // _root_.Subgroup.closure (Set.range x) ≤ K} →
      {L : _root_.Subgroup G // L ≤ K} :=
    fun x ↦ ⟨_root_.Subgroup.closure (Set.range x.val), x.property⟩
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun L _ ↦ ?_
  rw [Group.eulerianCard_def, ← Nat.card_congr (closureRangeEqEquiv L.val),
    Nat.card_eq_fintype_card, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun x ↦ ⟨⟨x.val, by rw [x.property]; exact L.property⟩,
        by simp [f, Subtype.ext_iff, x.property]⟩
      invFun := fun y ↦ ⟨y.val.val, by simpa [f, Subtype.ext_iff] using y.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- **Hall's subgroup-lattice partition identity for `G` (`finsum` form).** Over a finite group `G`
and finite index type `ι`,
`∑ᶠ H : Subgroup G, PaperLib.Group.eulerianCard H ι = Nat.card G ^ Nat.card ι`. -/
theorem Group.finsum_eulerianCard_eq_card_pow (G ι : Type*) [_root_.Group G] [Finite G]
    [Finite ι] :
    (∑ᶠ H : _root_.Subgroup G, Group.eulerianCard H ι) = Nat.card G ^ Nat.card ι := by
  classical
  cases nonempty_fintype G
  let _ : Fintype (_root_.Subgroup G) := .ofInjective _ SetLike.coe_injective
  have htop := Subgroup.finsum_eulerianCard_eq_card_pow ι (⊤ : _root_.Subgroup G)
  rw [_root_.Subgroup.card_top] at htop
  rw [← htop, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact Fintype.sum_equiv
    { toFun := fun H ↦ ⟨H, le_top⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
    _ _ fun _ ↦ rfl

/-- **Hall's subgroup-lattice partition identity (`Finset.Iic` form).** For any subgroup `K ≤ G`
of a finite group `G` and finite index type `ι`,
`∑ L ∈ Finset.Iic K, PaperLib.Group.eulerianCard L ι = Nat.card K ^ Nat.card ι`. -/
theorem Subgroup.sum_Iic_eulerianCard_eq_card_pow {G : Type*} (ι : Type*) [_root_.Group G]
    [Finite G] [Finite ι] [LocallyFiniteOrder (_root_.Subgroup G)] (K : _root_.Subgroup G) :
    ∑ L ∈ Finset.Iic K, Group.eulerianCard L ι = Nat.card K ^ Nat.card ι := by
  classical
  cases nonempty_fintype G
  let _ : Fintype (_root_.Subgroup G) := .ofInjective _ SetLike.coe_injective
  rw [← Subgroup.finsum_eulerianCard_eq_card_pow ι K, finsum_eq_sum_of_fintype,
    ← (Finset.Iic K).sum_coe_sort]
  exact Fintype.sum_equiv
    { toFun := fun L ↦ ⟨L.val, Finset.mem_Iic.mp L.property⟩
      invFun := fun L ↦ ⟨L.val, Finset.mem_Iic.mpr L.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
    _ _ fun _ ↦ rfl

/-- **Hall's subgroup-lattice partition identity for `G` (`Finset.Iic` form).** -/
theorem Group.sum_Iic_eulerianCard_eq_card_pow (G ι : Type*) [_root_.Group G]
    [Finite G] [Finite ι] [LocallyFiniteOrder (_root_.Subgroup G)] :
    ∑ H ∈ Finset.Iic (⊤ : _root_.Subgroup G), Group.eulerianCard H ι =
      Nat.card G ^ Nat.card ι := by
  simpa [_root_.Subgroup.card_top] using
    Subgroup.sum_Iic_eulerianCard_eq_card_pow ι (⊤ : _root_.Subgroup G)

/-- **Hall's Möbius inversion formula on lower subgroup intervals.** In `ℤ`, for every subgroup
`K ≤ G` of a finite group `G` and finite index type `ι`,
`(PaperLib.Group.eulerianCard K ι : ℤ) = ∑ L ∈ Finset.Iic K, μ(L, K) * |L|^{|ι|}`. -/
theorem Subgroup.eulerianCard_eq_sum_Iic_mu_mul_card_pow {G : Type*} (ι : Type*) [_root_.Group G]
    [Finite G] [Finite ι] [LocallyFiniteOrder (_root_.Subgroup G)]
    [DecidableEq (_root_.Subgroup G)] (K : _root_.Subgroup G) :
    (Group.eulerianCard K ι : ℤ) =
      ∑ L ∈ Finset.Iic K, IncidenceAlgebra.mu ℤ L K * (Nat.card L : ℤ) ^ Nat.card ι := by
  refine IncidenceAlgebra.moebius_inversion_bot
    (fun L : _root_.Subgroup G ↦ (Group.eulerianCard L ι : ℤ))
    (fun L : _root_.Subgroup G ↦ (Nat.card L : ℤ) ^ Nat.card ι) (fun L ↦ ?_) K
  exact_mod_cast (Subgroup.sum_Iic_eulerianCard_eq_card_pow ι L).symm

/-- **Hall's Möbius inversion formula for `PaperLib.Group.eulerianCard G ι`.** In `ℤ`, for a
finite group `G` and finite index type `ι`,
`(PaperLib.Group.eulerianCard G ι : ℤ) = ∑ H ∈ Finset.Iic ⊤, μ(H, ⊤) * |H|^{|ι|}`. -/
theorem Group.eulerianCard_eq_sum_Iic_mu_mul_card_pow (G ι : Type*) [_root_.Group G]
    [Finite G] [Finite ι] [LocallyFiniteOrder (_root_.Subgroup G)]
    [DecidableEq (_root_.Subgroup G)] :
    (Group.eulerianCard G ι : ℤ) =
      ∑ H ∈ Finset.Iic (⊤ : _root_.Subgroup G),
        IncidenceAlgebra.mu ℤ H ⊤ * (Nat.card H : ℤ) ^ Nat.card ι := by
  have htop : Group.eulerianCard G ι = Group.eulerianCard (⊤ : _root_.Subgroup G) ι :=
    Group.eulerianCard_congr _root_.Subgroup.topEquiv.symm (Equiv.refl ι)
  rw [htop]
  exact Subgroup.eulerianCard_eq_sum_Iic_mu_mul_card_pow ι ⊤

end HallMoebiusInversion

end PaperLib

namespace PaperLib.MonoidHom

section LiftMultiplicity

/-- Equivalence between the full lift fiber `{x : ι → G // f ∘ x = h}` of a surjective
homomorphism `f : G →* H` and `ι → f.ker`. -/
private noncomputable def compEqEquivPiKer {G H ι : Type*} [Group G] [Group H] (f : G →* H)
    (hf : Function.Surjective f) (h : ι → H) :
    {x : ι → G // f ∘ x = h} ≃ (ι → f.ker) := by
  choose x₀ hx₀ using fun i ↦ hf (h i)
  exact
    { toFun := fun x i ↦ ⟨(x₀ i)⁻¹ * x.val i, by
        rw [_root_.MonoidHom.mem_ker, map_mul, map_inv, hx₀ i,
          show f (x.val i) = h i from congr_fun x.property i, inv_mul_cancel]⟩
      invFun := fun k ↦ ⟨fun i ↦ x₀ i * (k i : G), funext fun i ↦ by
        rw [Function.comp_apply, map_mul, hx₀ i, _root_.MonoidHom.mem_ker.mp (k i).property,
          mul_one]⟩
      left_inv := fun x ↦ Subtype.ext <| funext fun i ↦ mul_inv_cancel_left _ _
      right_inv := fun k ↦ funext fun i ↦ Subtype.ext <| inv_mul_cancel_left _ _ }

/-- **Gaschütz's uniform lift multiplicity invariance.** For a finite group `G` and finite index
type `ι`, any two generating `ι`-tuples `h, h' : ι → H` have equal generating lift multiplicity
`PaperLib.MonoidHom.generatingLiftCard f h = PaperLib.MonoidHom.generatingLiftCard f h'` along
`f : G →* H`. -/
theorem generatingLiftCard_congr {G H ι : Type*} [Group G] [Group H] [Finite G] [Finite ι]
    (f : G →* H) {h h' : ι → H}
    (hh : Subgroup.closure (Set.range h) = ⊤) (hh' : Subgroup.closure (Set.range h') = ⊤) :
    generatingLiftCard f h = generatingLiftCard f h' :=
  f.card_comp_eq_and_closure_range_eq_congr ⊤ hh hh'

/-- Along a surjective group homomorphism `f : G →* H` with `G` and `ι` finite, the generating lift
multiplicity `PaperLib.MonoidHom.generatingLiftCard f h` of any tuple `h : ι → H` is at most
`Nat.card f.ker ^ Nat.card ι`. -/
theorem generatingLiftCard_le_card_ker_pow {G H ι : Type*} [Group G] [Group H] [Finite G]
    [Finite ι] (f : G →* H) (hf : Function.Surjective f) (h : ι → H) :
    generatingLiftCard f h ≤ Nat.card f.ker ^ Nat.card ι := by
  classical
  cases nonempty_fintype G
  cases nonempty_fintype ι
  have hfib : Fintype.card {x : ι → G // f ∘ x = h} = Nat.card f.ker ^ Nat.card ι := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (compEqEquivPiKer f hf h), Nat.card_fun]
  rw [generatingLiftCard_def, Nat.card_eq_fintype_card, ← hfib]
  refine Fintype.card_le_of_injective
    (fun x : {x : ι → G // f ∘ x = h ∧ Subgroup.closure (Set.range x) = ⊤} ↦
      (⟨x.val, x.property.1⟩ : {x : ι → G // f ∘ x = h})) ?_
  intro x y hxy
  exact Subtype.ext (congr_arg (Subtype.val : {x : ι → G // f ∘ x = h} → _) hxy)

/-- If `f : G →* H` is surjective from a finite group `G` and `h : ι → H` generates `H` with `ι`
finite, then `0 < PaperLib.Group.eulerianCard H ι`. -/
theorem eulerianCard_pos_of_closure_range_eq_top {G H ι : Type*} [Group G] [Group H]
    [Finite G] [Finite ι] (f : G →* H) (hf : Function.Surjective f) {h : ι → H}
    (hh : Subgroup.closure (Set.range h) = ⊤) :
    0 < PaperLib.Group.eulerianCard H ι := by
  have : Finite H := Finite.of_surjective f hf
  exact PaperLib.Group.eulerianCard_pos_of_closure_range_eq_top hh

/-- **Gaschütz's Eulerian product formula.** Along a surjective homomorphism `f : G →* H` from a
finite group `G` with `ι` finite, for every generating `ι`-tuple `h : ι → H`,
`PaperLib.Group.eulerianCard G ι =
PaperLib.Group.eulerianCard H ι * PaperLib.MonoidHom.generatingLiftCard f h`. -/
theorem eulerianCard_eq_mul_generatingLiftCard {G H ι : Type*} [Group G] [Group H]
    [Finite G] [Finite ι] (f : G →* H) (hf : Function.Surjective f) {h : ι → H}
    (hh : Subgroup.closure (Set.range h) = ⊤) :
    PaperLib.Group.eulerianCard G ι =
      PaperLib.Group.eulerianCard H ι * generatingLiftCard f h := by
  classical
  have : Finite H := Finite.of_surjective f hf
  cases nonempty_fintype G
  cases nonempty_fintype H
  cases nonempty_fintype ι
  let ΩG := {x : ι → G // Subgroup.closure (Set.range x) = ⊤}
  let ΩH := {y : ι → H // Subgroup.closure (Set.range y) = ⊤}
  let π : ΩG → ΩH := fun x ↦ ⟨f ∘ x.val, by
    rw [Set.range_comp, ← _root_.MonoidHom.map_closure, x.property,
      Subgroup.map_top_of_surjective f hf]⟩
  rw [PaperLib.Group.eulerianCard_def, PaperLib.Group.eulerianCard_def, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := π) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  have hfib : ∀ y : ΩH,
      (Finset.univ.filter fun x : ΩG ↦ π x = y).card = generatingLiftCard f h := by
    intro y
    rw [← generatingLiftCard_congr f y.property hh, generatingLiftCard_def,
      Nat.card_eq_fintype_card,
      ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun x ↦ ⟨x.val.val, ⟨congr_arg Subtype.val (Finset.mem_filter.mp x.property).2,
        x.val.property⟩⟩
        invFun := fun x ↦ ⟨⟨x.val, x.property.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext x.property.1⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [Finset.sum_congr rfl fun y _ ↦ hfib y, Finset.sum_const, smul_eq_mul]

/-- **Gaschütz's Eulerian quotient formula.** Along a surjective homomorphism `f : G →* H` from a
finite group `G` with `ι` finite, for every generating `ι`-tuple `h : ι → H`,
`PaperLib.MonoidHom.generatingLiftCard f h =
PaperLib.Group.eulerianCard G ι / PaperLib.Group.eulerianCard H ι` (where the denominator is
strictly positive by `PaperLib.MonoidHom.eulerianCard_pos_of_closure_range_eq_top`). -/
theorem generatingLiftCard_eq_div_eulerianCard {G H ι : Type*} [Group G] [Group H]
    [Finite G] [Finite ι] (f : G →* H) (hf : Function.Surjective f) {h : ι → H}
    (hh : Subgroup.closure (Set.range h) = ⊤) :
    generatingLiftCard f h =
      PaperLib.Group.eulerianCard G ι / PaperLib.Group.eulerianCard H ι := by
  have hpos := eulerianCard_pos_of_closure_range_eq_top f hf hh
  rw [eulerianCard_eq_mul_generatingLiftCard f hf hh, Nat.mul_div_right _ hpos]

/-- **Eulerian divisibility along surjections.** For any surjective homomorphism `f : G →* H` from
a finite group `G` and any finite index type `ι`, `PaperLib.Group.eulerianCard H ι` divides
`PaperLib.Group.eulerianCard G ι`. -/
theorem eulerianCard_dvd_of_surjective {G H ι : Type*} [Group G] [Group H]
    [Finite G] [Finite ι] (f : G →* H) (hf : Function.Surjective f) :
    PaperLib.Group.eulerianCard H ι ∣ PaperLib.Group.eulerianCard G ι := by
  by_cases hex : ∃ h : ι → H, Subgroup.closure (Set.range h) = ⊤
  · obtain ⟨h, hh⟩ := hex
    exact ⟨generatingLiftCard f h, eulerianCard_eq_mul_generatingLiftCard f hf hh⟩
  · have hG0 : PaperLib.Group.eulerianCard G ι = 0 := by
      rw [PaperLib.Group.eulerianCard_def]
      refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨x, hx⟩ ↦ hex ⟨f ∘ x, ?_⟩⟩)
      rw [Set.range_comp, ← _root_.MonoidHom.map_closure, hx, Subgroup.map_top_of_surjective f hf]
    rw [hG0]
    exact dvd_zero _

/-- **Gaschütz's finite generating-subset lifting (`DecidableEq`-free form).** Let `f : G →* H` be
a surjective homomorphism from a finite group `G`, and let `S : Finset H` generate `H` with
`Group.rank G ≤ S.card`. Then there exists `T : Finset G` with `T.card = S.card`,
`f '' (T : Set G) = (S : Set H)`, and `Subgroup.closure (T : Set G) = ⊤`. -/
theorem exists_finset_card_eq_and_coe_image_eq_and_closure_eq_top {G H : Type*}
    [Group G] [Group H] [Finite G] (f : G →* H) (hf : Function.Surjective f)
    {S : Finset H} (hS : Subgroup.closure (S : Set H) = ⊤) (hrank : Group.rank G ≤ S.card) :
    ∃ T : Finset G,
      T.card = S.card ∧ f '' (T : Set G) = (S : Set H) ∧ Subgroup.closure (T : Set G) = ⊤ := by
  classical
  have hpos : 0 < PaperLib.Group.eulerianCard G S := by
    rw [PaperLib.Group.eulerianCard_congr (MulEquiv.refl G) S.equivFin,
      ← PaperLib.Group.eulerianRank_def]
    exact (PaperLib.Group.eulerianRank_pos_iff_rank_le G S.card).mpr hrank
  obtain ⟨⟨g, hg⟩, -⟩ := Nat.card_pos_iff.mp hpos
  have hh : Subgroup.closure (Set.range (Subtype.val : S → H)) = ⊤ := by
    simpa [Subtype.range_coe] using hS
  obtain ⟨g', hg'comp, hg'gen⟩ := f.exists_comp_eq_and_closure_range_eq_top_of_surjective hf hg hh
  have hinj : Function.Injective g' :=
    Function.Injective.of_comp (f := f) (hg'comp.symm ▸ Subtype.coe_injective)
  refine ⟨Finset.univ.map ⟨g', hinj⟩, ?_, ?_, ?_⟩
  · simp
  · rw [Finset.coe_map, Finset.coe_univ, Set.image_univ, Function.Embedding.coeFn_mk,
      ← Set.range_comp, hg'comp, Subtype.range_coe]
  · simpa [Finset.coe_map] using hg'gen

/-- **Gaschütz's finite generating-subset lifting (`Finset.image` form).** -/
theorem exists_finset_card_eq_and_image_eq_and_closure_eq_top {G H : Type*}
    [Group G] [Group H] [Finite G] [DecidableEq H] (f : G →* H) (hf : Function.Surjective f)
    {S : Finset H} (hS : Subgroup.closure (S : Set H) = ⊤) (hrank : Group.rank G ≤ S.card) :
    ∃ T : Finset G,
      T.card = S.card ∧ T.image f = S ∧ Subgroup.closure (T : Set G) = ⊤ := by
  obtain ⟨T, hcard, himg, hgen⟩ :=
    exists_finset_card_eq_and_coe_image_eq_and_closure_eq_top f hf hS hrank
  exact ⟨T, hcard, Finset.coe_injective (by simpa [Finset.coe_image] using himg), hgen⟩

end LiftMultiplicity

section FrattiniKernel

/-- **Frattini kernel characterization for generator lifting.** In any group `G` whose subgroup
lattice is coatomic, along a surjective homomorphism `f : G →* H` and a generating `ι`-tuple
`h : ι → H` (with zero finiteness assumptions), the following three conditions are equivalent:
1. `f.ker ≤ frattini G`;
2. every subgroup `K ≤ G` mapping onto `H` (`K.map f = ⊤`) equals `⊤`;
3. every `ι`-tuple `x : ι → G` lifting `h` (`f ∘ x = h`) generates `G`. -/
theorem ker_le_frattini_tfae {G H ι : Type*} [Group G] [Group H]
    [IsCoatomic (Subgroup G)] (f : G →* H) (hf : Function.Surjective f)
    {h : ι → H} (hh : Subgroup.closure (Set.range h) = ⊤) :
    [f.ker ≤ frattini G,
      ∀ K : Subgroup G, K.map f = ⊤ → K = ⊤,
      ∀ x : ι → G, f ∘ x = h → Subgroup.closure (Set.range x) = ⊤].TFAE := by
  tfae_have 1 → 2 := fun hker K hK ↦ by
    refine frattini_nongenerating (eq_top_iff.mpr fun g _ ↦ ?_)
    have hfg : f g ∈ K.map f := by rw [hK]; trivial
    obtain ⟨k, hk, hfk⟩ := Subgroup.mem_map.mp hfg
    rw [← mul_inv_cancel_left k g]
    refine Subgroup.mul_mem_sup hk (hker ?_)
    rw [_root_.MonoidHom.mem_ker, map_mul, map_inv, hfk, inv_mul_cancel]
  tfae_have 2 → 3 := fun hmap x hx ↦ hmap (Subgroup.closure (Set.range x)) <| by
    rw [_root_.MonoidHom.map_closure, ← Set.range_comp, hx, hh]
  tfae_have 3 → 1 := fun hlift ↦ by
    simp_rw [frattini, Order.radical, le_iInf_iff]
    intro M (hM : IsCoatom M)
    by_contra hnot
    have hsup : M ⊔ f.ker = ⊤ := hM.2 _ (lt_of_le_of_ne le_sup_left fun heq ↦
      hnot (le_sup_right.trans_eq heq.symm))
    have hMmap : M.map f = ⊤ := by
      have htop : (M ⊔ f.ker).map f = ⊤ := by
        rw [hsup, Subgroup.map_top_of_surjective f hf]
      rwa [Subgroup.map_sup, Subgroup.map_ker_self, sup_bot_eq] at htop
    have hex : ∀ i : ι, ∃ m ∈ M, f m = h i := fun i ↦
      Subgroup.mem_map.mp (by rw [hMmap]; trivial)
    choose x hxM hxf using hex
    have htop : Subgroup.closure (Set.range x) = ⊤ := hlift x (funext hxf)
    have hMtop : M = ⊤ := top_le_iff.mp <| by
      rw [← htop, Subgroup.closure_le, Set.range_subset_iff]
      exact hxM
    exact hM.1 hMtop
  tfae_finish

/-- In a group `G` with coatomic subgroup lattice, a surjective homomorphism `f : G →* H` satisfies
`f.ker ≤ frattini G` if and only if no proper subgroup of `G` maps onto `H`. -/
theorem ker_le_frattini_iff_forall_map_eq_top {G H : Type*} [Group G] [Group H]
    [IsCoatomic (Subgroup G)] (f : G →* H) (hf : Function.Surjective f) :
    f.ker ≤ frattini G ↔ ∀ K : Subgroup G, K.map f = ⊤ → K = ⊤ :=
  (ker_le_frattini_tfae f (h := (_root_.id : H → H)) hf
    (by rw [Set.range_id, Subgroup.closure_univ])).out 1 2

/-- In a group `G` with coatomic subgroup lattice, along a surjective homomorphism `f : G →* H` and
a generating `ι`-tuple `h : ι → H`, `f.ker ≤ frattini G` holds if and only if every lift `x` of `h`
along `f` generates `G`. -/
theorem ker_le_frattini_iff_forall_comp_eq_closure_eq_top {G H ι : Type*} [Group G] [Group H]
    [IsCoatomic (Subgroup G)] (f : G →* H) (hf : Function.Surjective f)
    {h : ι → H} (hh : Subgroup.closure (Set.range h) = ⊤) :
    f.ker ≤ frattini G ↔ ∀ x : ι → G, f ∘ x = h → Subgroup.closure (Set.range x) = ⊤ :=
  (ker_le_frattini_tfae f hf hh).out 1 3

/-- When `G` and `ι` are finite, `f : G →* H` is surjective, and `f.ker ≤ frattini G`, Hall's
Eulerian counts satisfy `PaperLib.Group.eulerianCard G ι = Nat.card f.ker ^ Nat.card ι *
PaperLib.Group.eulerianCard H ι`. -/
theorem eulerianCard_eq_card_ker_pow_mul_of_ker_le_frattini {G H ι : Type*} [Group G] [Group H]
    [Finite G] [Finite ι] (f : G →* H) (hf : Function.Surjective f)
    (hker : f.ker ≤ frattini G) :
    PaperLib.Group.eulerianCard G ι =
      Nat.card f.ker ^ Nat.card ι * PaperLib.Group.eulerianCard H ι := by
  by_cases hex : ∃ h : ι → H, Subgroup.closure (Set.range h) = ⊤
  · obtain ⟨h, hh⟩ := hex
    have hall : ∀ x : ι → G, f ∘ x = h → Subgroup.closure (Set.range x) = ⊤ :=
      (ker_le_frattini_iff_forall_comp_eq_closure_eq_top f hf hh).mp hker
    have hlift : generatingLiftCard f h = Nat.card f.ker ^ Nat.card ι := by
      rw [generatingLiftCard_def, ← Nat.card_fun, ← Nat.card_congr (compEqEquivPiKer f hf h)]
      exact Nat.card_congr
        { toFun := fun x ↦ ⟨x.val, x.property.1⟩
          invFun := fun x ↦ ⟨x.val, ⟨x.property, hall x.val x.property⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [eulerianCard_eq_mul_generatingLiftCard f hf hh, hlift, mul_comm]
  · have hH0 : PaperLib.Group.eulerianCard H ι = 0 := by
      rw [PaperLib.Group.eulerianCard_def]
      exact Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨h, hh⟩ ↦ hex ⟨h, hh⟩⟩)
    have hG0 : PaperLib.Group.eulerianCard G ι = 0 := by
      rw [PaperLib.Group.eulerianCard_def]
      refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨x, hx⟩ ↦ hex ⟨f ∘ x, ?_⟩⟩)
      rw [Set.range_comp, ← _root_.MonoidHom.map_closure, hx, Subgroup.map_top_of_surjective f hf]
    rw [hH0, hG0, mul_zero]

/-- For finite `G` and `ι`, a surjective homomorphism `f : G →* H`, and a generating `ι`-tuple `h`
of `H`, the generating lift multiplicity attains `Nat.card f.ker ^ Nat.card ι` if and only if
`f.ker ≤ frattini G`. -/
theorem generatingLiftCard_eq_card_ker_pow_iff_ker_le_frattini {G H ι : Type*}
    [Group G] [Group H] [Finite G] [Finite ι] (f : G →* H) (hf : Function.Surjective f)
    {h : ι → H} (hh : Subgroup.closure (Set.range h) = ⊤) :
    generatingLiftCard f h = Nat.card f.ker ^ Nat.card ι ↔ f.ker ≤ frattini G := by
  classical
  cases nonempty_fintype G
  cases nonempty_fintype ι
  have hfib : Fintype.card {x : ι → G // f ∘ x = h} = Nat.card f.ker ^ Nat.card ι := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (compEqEquivPiKer f hf h), Nat.card_fun]
  rw [ker_le_frattini_iff_forall_comp_eq_closure_eq_top f hf hh, generatingLiftCard_def,
    Nat.card_eq_fintype_card, ← hfib]
  let p : {x : ι → G // f ∘ x = h} → Prop := fun x ↦ Subgroup.closure (Set.range x.val) = ⊤
  have heq : Fintype.card {x : ι → G // f ∘ x = h ∧ Subgroup.closure (Set.range x) = ⊤} =
      (Finset.univ.filter p).card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun x ↦ ⟨⟨x.val, x.property.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        x.property.2⟩⟩
        invFun := fun x ↦ ⟨x.val.val, ⟨x.val.property, (Finset.mem_filter.mp x.property).2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [heq, ← Finset.card_univ, Finset.card_filter_eq_iff]
  exact ⟨fun hall x hx ↦ hall ⟨x, hx⟩ (Finset.mem_univ _), fun hall x _ ↦ hall x.val x.property⟩

/-- For finite `G` and `ι`, a surjective homomorphism `f : G →* H`, and a generating `ι`-tuple `h`
of `H`,
`PaperLib.Group.eulerianCard G ι = Nat.card f.ker ^ Nat.card ι * PaperLib.Group.eulerianCard H ι`
holds if and only if `f.ker ≤ frattini G`. -/
theorem eulerianCard_eq_card_ker_pow_mul_iff_ker_le_frattini {G H ι : Type*}
    [Group G] [Group H] [Finite G] [Finite ι] (f : G →* H) (hf : Function.Surjective f)
    {h : ι → H} (hh : Subgroup.closure (Set.range h) = ⊤) :
    PaperLib.Group.eulerianCard G ι =
        Nat.card f.ker ^ Nat.card ι * PaperLib.Group.eulerianCard H ι ↔
      f.ker ≤ frattini G := by
  have hpos := eulerianCard_pos_of_closure_range_eq_top f hf hh
  rw [← generatingLiftCard_eq_card_ker_pow_iff_ker_le_frattini f hf hh,
    eulerianCard_eq_mul_generatingLiftCard f hf hh, mul_comm (Nat.card f.ker ^ Nat.card ι),
    Nat.mul_right_inj hpos.ne']

end FrattiniKernel

end PaperLib.MonoidHom

namespace PaperLib.Group

section FinitelyGeneratedAndSharpness

/-- **Coatomicity of the subgroup lattice of a finitely generated group.** Every proper subgroup of
a finitely generated group `G` is contained in a maximal proper subgroup. -/
theorem FG.isCoatomic_subgroup (G : Type*) [Group G] [_root_.Group.FG G] :
    IsCoatomic (Subgroup G) := by
  classical
  refine IsCoatomic.of_isChain_bounded fun c hc hne htop ↦ ?_
  obtain ⟨S, -, hS⟩ := _root_.Group.rank_spec G
  refine ⟨sSup c, fun hsup ↦ ?_, fun _ hK ↦ le_sSup hK⟩
  have hS_ex : ∀ T : Finset G, (↑T : Set G) ⊆ (↑(sSup c) : Set G) → ∃ K ∈ c, (↑T : Set G) ⊆ K := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      obtain ⟨K₀, hK₀⟩ := hne
      exact fun _ ↦ ⟨K₀, hK₀, by simp⟩
    | insert a T _ ih =>
      intro hsub
      have ha : a ∈ sSup c := hsub (Finset.mem_coe.mpr (Finset.mem_insert_self a T))
      obtain ⟨Ka, hKa, haK⟩ := (Subgroup.mem_sSup_of_directedOn hne hc.directedOn).mp ha
      obtain ⟨KT, hKT, hTK⟩ := ih (Set.Subset.trans
        (Finset.coe_subset.mpr (Finset.subset_insert a T)) hsub)
      obtain ⟨K, hKc, hKaK, hKTK⟩ := hc.directedOn Ka hKa KT hKT
      refine ⟨K, hKc, ?_⟩
      rw [Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨hKaK haK, Set.Subset.trans hTK hKTK⟩
  obtain ⟨K, hKc, hSK⟩ := hS_ex S (by simp [hsup])
  have hKtop : K = ⊤ := top_le_iff.mp <| by
    rw [← hS, Subgroup.closure_le]
    exact hSK
  exact htop (hKtop ▸ hKc)

/-- Quotienting a finitely generated group `G` by a normal subgroup `N ≤ frattini G` preserves its
minimal generator rank `Group.rank`. -/
theorem rank_quotient_eq_of_le_frattini {G : Type*} [Group G] [_root_.Group.FG G]
    {N : Subgroup G} [N.Normal] (hN : N ≤ frattini G) :
    _root_.Group.rank (G ⧸ N) = _root_.Group.rank G := by
  classical
  have : IsCoatomic (Subgroup G) := FG.isCoatomic_subgroup G
  refine le_antisymm
    (_root_.Group.rank_le_of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)) ?_
  obtain ⟨S, hScard, hS⟩ := _root_.Group.rank_spec (G ⧸ N)
  choose x hx using fun s : S ↦ QuotientGroup.mk'_surjective N s.val
  have hh : Subgroup.closure (Set.range (Subtype.val : S → G ⧸ N)) = ⊤ := by
    simpa [Subtype.range_coe] using hS
  have hker : (QuotientGroup.mk' N).ker ≤ frattini G := by
    rwa [QuotientGroup.ker_mk']
  have htop : Subgroup.closure (Set.range x) = ⊤ :=
    (PaperLib.MonoidHom.ker_le_frattini_iff_forall_comp_eq_closure_eq_top
      (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N) hh).mp hker x (funext hx)
  refine (_root_.Group.rank_le (S := Finset.univ.image x) ?_).trans
    (Finset.card_image_le.trans (by simp [hScard]))
  simpa [Finset.coe_image] using htop

/-- The Frattini quotient `G ⧸ frattini G` of a finitely generated group `G` has the same minimal
generator rank as `G` (without requiring a separate `[IsCoatomic (Subgroup G)]` assumption). -/
@[simp]
theorem FG.rank_quotient_frattini (G : Type*) [Group G] [_root_.Group.FG G] :
    _root_.Group.rank (G ⧸ frattini G) = _root_.Group.rank G :=
  rank_quotient_eq_of_le_frattini le_rfl

/-- Multiplicative reduction modulo `5` homomorphism `Multiplicative ℤ →* Multiplicative (ZMod 5)`
witnessing the failure of Gaschütz's generator-lifting lemma when the source group is infinite. -/
def intModFiveMulHom : Multiplicative ℤ →* Multiplicative (ZMod 5) :=
  AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 5))

/-- Pointwise evaluation of `PaperLib.Group.intModFiveMulHom`. -/
theorem intModFiveMulHom_apply (x : Multiplicative ℤ) :
    intModFiveMulHom x = Multiplicative.ofAdd ((Multiplicative.toAdd x : ℤ) : ZMod 5) := by rfl

/-- Evaluation of `PaperLib.Group.intModFiveMulHom` on `Multiplicative.ofAdd m`. -/
@[simp, grind =]
theorem intModFiveMulHom_ofAdd (m : ℤ) :
    intModFiveMulHom (Multiplicative.ofAdd m) = Multiplicative.ofAdd (m : ZMod 5) := by rfl

/-- `PaperLib.Group.intModFiveMulHom` is surjective. -/
theorem intModFiveMulHom_surjective : Function.Surjective intModFiveMulHom := fun y ↦
  ⟨Multiplicative.ofAdd (Multiplicative.toAdd y).val, by simp [intModFiveMulHom]⟩

/-- The residue class `Multiplicative.ofAdd 2` generates `Multiplicative (ZMod 5)` as a `1`-tuple,
yet admits no generating lift in `Multiplicative ℤ` along `PaperLib.Group.intModFiveMulHom`. -/
theorem not_exists_comp_intModFiveMulHom_eq_two_and_closure_eq_top :
    ¬ ∃ x : Fin 1 → Multiplicative ℤ,
      intModFiveMulHom ∘ x = (fun _ ↦ Multiplicative.ofAdd (2 : ZMod 5)) ∧
        Subgroup.closure (Set.range x) = ⊤ := by
  rintro ⟨x, hxcomp, hxgen⟩
  have hmod : ((Multiplicative.toAdd (x 0) : ℤ) : ZMod 5) = 2 := by
    have hx0 := congr_fun hxcomp 0
    simpa [intModFiveMulHom] using congr_arg Multiplicative.toAdd hx0
  have hz : Subgroup.zpowers (x 0) = ⊤ := by
    rw [Subgroup.zpowers_eq_closure]
    simpa [Set.range_unique] using hxgen
  have hmem : Multiplicative.ofAdd (1 : ℤ) ∈ Subgroup.zpowers (x 0) := hz.symm ▸ trivial
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hmul : k * Multiplicative.toAdd (x 0) = 1 := by
    simpa [zsmul_eq_mul] using congr_arg Multiplicative.toAdd hk
  have hunit : Multiplicative.toAdd (x 0) = 1 ∨ Multiplicative.toAdd (x 0) = -1 :=
    (Int.eq_one_or_neg_one_of_mul_eq_one' hmul).imp (fun h ↦ h.2) (fun h ↦ h.2)
  rcases hunit with h1 | hm1
  · rw [h1] at hmod
    exact absurd hmod (by decide)
  · rw [hm1] at hmod
    exact absurd hmod (by decide)

/-- Concrete positive evaluation on a nontrivial cyclic group: the cyclic group
`Multiplicative (ZMod 4)` of order `4` has `2` generating `1`-tuples (`ofAdd 1` and `ofAdd 3`). -/
theorem eulerianRank_multiplicative_zmod_four_one :
    eulerianRank (Multiplicative (ZMod 4)) 1 = 2 := by
  classical
  have heq : {x : Fin 1 → Multiplicative (ZMod 4) // Subgroup.closure (Set.range x) = ⊤} ≃
      {a : ZMod 4 // a = 1 ∨ a = 3} :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨Multiplicative.toAdd (x 0), by
        have hmem : Multiplicative.ofAdd (1 : ZMod 4) ∈ Subgroup.zpowers (x 0) := by
          have hx' : Subgroup.zpowers (x 0) = ⊤ := by
            rw [Subgroup.zpowers_eq_closure]
            simpa [Set.range_unique] using hx
          rw [hx']; trivial
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
        have h1 : k • Multiplicative.toAdd (x 0) = 1 := congr_arg Multiplicative.toAdd hk
        have hcases : ∀ a : ZMod 4, k • a = 1 → a = 1 ∨ a = 3 := by
          intro a ha
          rcases (by decide : ∀ a : ZMod 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) a with
            rfl | rfl | rfl | rfl
          · rw [zsmul_zero] at ha; exact absurd ha (by decide)
          · exact Or.inl rfl
          · have h2 : (2 : ZMod 4) * (k • (2 : ZMod 4)) = 0 := by
              rw [zsmul_eq_mul, ← mul_assoc, mul_comm (2 : ZMod 4), mul_assoc]
              simp [show (2 : ZMod 4) * 2 = 0 by decide]
            rw [ha, mul_one] at h2
            exact absurd h2 (by decide)
          · exact Or.inr rfl
        exact hcases _ h1⟩
      invFun := fun ⟨a, ha⟩ ↦ ⟨fun _ ↦ Multiplicative.ofAdd a, by
        rw [Set.range_const, ← Subgroup.zpowers_eq_closure, eq_top_iff]
        intro y _
        rw [Subgroup.mem_zpowers_iff]
        rcases ha with rfl | rfl
        · refine ⟨(Multiplicative.toAdd y).val, ?_⟩
          apply Multiplicative.toAdd.injective
          simp
        · refine ⟨(-(Multiplicative.toAdd y)).val, ?_⟩
          apply Multiplicative.toAdd.injective
          have h3 : (3 : ZMod 4) = -1 := by decide
          change ((-(Multiplicative.toAdd y)).val : ℤ) • (3 : ZMod 4) = Multiplicative.toAdd y
          simp [h3]⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext <| funext fun i ↦ by fin_cases i; rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [eulerianRank_def, eulerianCard_def, Nat.card_congr heq, Nat.card_eq_fintype_card]
  decide

/-- Concrete zero evaluation on a nontrivial non-cyclic group: the Klein four-group
`Multiplicative (ZMod 2 × ZMod 2)` has `0` generating `1`-tuples. -/
theorem eulerianRank_multiplicative_zmod_two_prod_one :
    eulerianRank (Multiplicative (ZMod 2 × ZMod 2)) 1 = 0 := by
  rw [eulerianRank_def, eulerianCard_def]
  refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨x, hx⟩ ↦ ?_⟩)
  have hz : Subgroup.zpowers (x 0) = ⊤ := by
    rw [Subgroup.zpowers_eq_closure]
    simpa [Set.range_unique] using hx
  have hmem1 : Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2) ∈ Subgroup.zpowers (x 0) :=
    hz.symm ▸ trivial
  have hmem2 : Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2) ∈ Subgroup.zpowers (x 0) :=
    hz.symm ▸ trivial
  obtain ⟨k₁, hk₁⟩ := Subgroup.mem_zpowers_iff.mp hmem1
  obtain ⟨k₂, hk₂⟩ := Subgroup.mem_zpowers_iff.mp hmem2
  have h1 : k₁ • Multiplicative.toAdd (x 0) = (1, 0) := congr_arg Multiplicative.toAdd hk₁
  have h2 : k₂ • Multiplicative.toAdd (x 0) = (0, 1) := congr_arg Multiplicative.toAdd hk₂
  set a := Multiplicative.toAdd (x 0)
  rcases (by decide : ∀ p : ZMod 2 × ZMod 2,
      p = (0, 0) ∨ p = (0, 1) ∨ p = (1, 0) ∨ p = (1, 1)) a with ha | ha | ha | ha
  · rw [ha, show ((0, 0) : ZMod 2 × ZMod 2) = 0 from rfl, zsmul_zero] at h1
    exact absurd h1 (by decide)
  · have hf : (k₁ • a).1 = 0 := by rw [ha]; simp
    rw [h1] at hf; exact absurd hf (by decide)
  · have hs : (k₂ • a).2 = 0 := by rw [ha]; simp
    rw [h2] at hs; exact absurd hs (by decide)
  · have heq : (k₁ • a).1 = (k₁ • a).2 := by rw [ha]; rfl
    rw [h1] at heq; exact absurd heq (by decide)

end FinitelyGeneratedAndSharpness

end PaperLib.Group
