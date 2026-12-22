module

public import PaperLib.Algebra.EvolutionAlgebra.Support
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Natural Vectors, Rank Criterion, and Complete Evolution Algebras

Theory of natural vectors and complete evolution algebras (Boudi–Cabrera Casado–Siles Molina):

1. **Natural vectors (`EvolutionAlgebra.IsNaturalVector`)**:
   An element `u : E` is a *natural vector* over `K` if it belongs to a natural `K`-basis of `E`.
   We establish the basic API (`isNaturalVector_def`, `isNaturalVector_iff`,
   `IsNaturalVector.of_basis`, `IsNaturalVector.exists_basis`,
   `IsNaturalVector.isEvolutionAlgebra`, `IsNaturalVector.ne_zero`, `isNaturalVector_congr`).
2. **Natural-vector rank criterion**:
   For any natural vector `u` in a finite-dimensional evolution algebra `E` over a field `K` with
   natural basis `b`, the squares `{b i * b i | i ∈ support b u}` span a subspace of dimension at
   most `1` (`finrank_span_mul_self_le_one_of_isNaturalVector`), forcing `(support b u).card ≤ 1`
   whenever those squares are linearly independent
   (`card_support_le_one_of_isNaturalVector_of_linearIndependent`). When `u` is a nonzero
   idempotent (`u * u = u ≠ 0`), this span has dimension `1` in every characteristic
   (`finrank_span_mul_self_eq_one_of_isNaturalVector_of_isNonzeroIdempotent`), and over any field
   with `char K ≠ 2` (`[NeZero (2 : K)]`), `u` is a natural vector if and only if that span has
   dimension `1` (`isNaturalVector_iff_finrank_span_mul_self_eq_one_of_isNonzeroIdempotent`).
3. **Complete evolution algebras (`EvolutionAlgebra.IsComplete`)**:
   An evolution algebra `E` is complete if every non-unital subalgebra `S` admits a natural basis
   that extends to a natural basis of `E`. In any complete evolution algebra over a field `K`, every
   nonzero element `u` satisfying `u * u = c • u` is a natural vector
   (`IsComplete.isNaturalVector_of_mul_self_eq`), and every square-zero element lies in
   `NonAssocAlgebra.annihilator K E` (`IsComplete.mem_annihilator_of_mul_self_eq_zero`). Over an
   algebraically closed field, the nonzero basis squares `{b i * b i | b i * b i ≠ 0}` are
   linearly independent (`IsComplete.linearIndependent_mul_self_of_ne_zero`). For any natural
   basis `b`, projecting onto `I := {i : ι // b i * b i ≠ 0}` yields a surjective non-unital
   algebra homomorphism `projAnnihilator b hb : E →ₙₐ[K] OfMatrix ωBar` with kernel
   `NonAssocAlgebra.annihilator K E` and complete quotient model `OfMatrix ωBar`
   (`IsComplete.quotient_annihilator`).
4. **Non-vacuity and sharpness witnesses**:
   Explicit witnesses on `ℚ`, `ℝ`, and `ZMod 2` demonstrating non-basis natural idempotents, failure
   of the rank-one idempotent converse in characteristic `2`, a 2-dimensional complete non-perfect
   real evolution algebra whose nonzero basis squares are linearly dependent (showing sharpness of
   `[IsAlgClosed K]`), and failure of completeness on `OfMatrix (nonEvolutionSubalgMatrix ℚ)`.

## Main declarations

- `EvolutionAlgebra.IsNaturalVector`, `EvolutionAlgebra.isNaturalVector_def`,
  `EvolutionAlgebra.isNaturalVector_iff`, `EvolutionAlgebra.IsNaturalVector.of_basis`,
  `EvolutionAlgebra.IsNaturalVector.exists_basis`,
  `EvolutionAlgebra.IsNaturalVector.isEvolutionAlgebra`,
  `EvolutionAlgebra.IsNaturalVector.ne_zero`, `EvolutionAlgebra.isNaturalVector_congr`
- `EvolutionAlgebra.finrank_span_mul_self_le_one_of_isNaturalVector`,
  `EvolutionAlgebra.card_support_le_one_of_isNaturalVector_of_linearIndependent`,
  `EvolutionAlgebra.finrank_span_mul_self_eq_one_of_isNaturalVector_of_isNonzeroIdempotent`,
  `EvolutionAlgebra.isNaturalVector_iff_finrank_span_mul_self_eq_one_of_isNonzeroIdempotent`
- `EvolutionAlgebra.IsComplete`, `EvolutionAlgebra.isComplete_def`,
  `EvolutionAlgebra.isComplete_iff`, `EvolutionAlgebra.IsComplete.isEvolutionAlgebra`,
  `EvolutionAlgebra.IsComplete.exists_naturalBasis_extension`,
  `EvolutionAlgebra.isComplete_congr`, `EvolutionAlgebra.IsComplete.isNaturalVector_of_mul_self_eq`,
  `EvolutionAlgebra.IsComplete.mem_annihilator_of_mul_self_eq_zero`,
  `EvolutionAlgebra.IsComplete.linearIndependent_mul_self_of_ne_zero`,
  `EvolutionAlgebra.projAnnihilator`, `EvolutionAlgebra.projAnnihilator_def`,
  `EvolutionAlgebra.projAnnihilator_apply`, `EvolutionAlgebra.surjective_projAnnihilator`,
  `EvolutionAlgebra.IsComplete.ker_projAnnihilator`,
  `EvolutionAlgebra.isComplete_of_surjective_ker_eq_annihilator`,
  `EvolutionAlgebra.IsComplete.quotient_annihilator`

## Source correspondence

- Boudi, Y., Cabrera Casado, Y., and Siles Molina, M., *Natural bases in evolution algebras*
  (`Theorem 2.4` and complete evolution algebras / annihilator quotient reduction).
- Extends `PaperLib.Algebra.EvolutionAlgebra.Basic` and
  `PaperLib.Algebra.EvolutionAlgebra.Support`.

## References

* Xabier García-Martínez, Andrés Pérez-Rodríguez, *A note on complete evolution algebras*,
  arXiv:2512.12418 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v w
open scoped NonUnitalAlgEquiv

namespace EvolutionAlgebra

/-! ### 1. Natural vectors -/

section NaturalVector
variable {K : Type u} {E : Type v} [CommSemiring K] [NonUnitalNonAssocSemiring E] [Module K E]

variable (K E) in
/-- An element `u : E` is a *natural vector* over `K` if there exists a natural `K`-basis of `E`
containing `u`. -/
def IsNaturalVector (u : E) : Prop :=
  ∃ (T : Set E) (b : Module.Basis T K E), IsNaturalBasis b ∧ (∀ x : T, b x = x.val) ∧ u ∈ T

theorem isNaturalVector_def (u : E) :
    IsNaturalVector K E u =
      ∃ (T : Set E) (b : Module.Basis T K E),
        IsNaturalBasis b ∧ (∀ x : T, b x = x.val) ∧ u ∈ T := rfl

@[simp, grind =] theorem isNaturalVector_iff (u : E) :
    IsNaturalVector K E u ↔
      ∃ (T : Set E) (b : Module.Basis T K E),
        IsNaturalBasis b ∧ (∀ x : T, b x = x.val) ∧ u ∈ T := Iff.rfl

/-- Any element `b i₀` of a natural `K`-basis `b` of `E` is a natural vector. -/
theorem IsNaturalVector.of_basis {ι : Type*} (b : Module.Basis ι K E) (hb : IsNaturalBasis b)
    (i₀ : ι) : IsNaturalVector K E (b i₀) := by
  by_cases hK : Nontrivial K
  · let e : ι ≃ Set.range b := Equiv.ofInjective b b.injective
    refine ⟨Set.range b, b.reindex e, fun x y hxy ↦ ?_, fun x ↦ ?_, ⟨i₀, rfl⟩⟩
    · simp only [Module.Basis.reindex_apply]
      exact (isNaturalBasis_iff b).mp hb _ _ (e.symm.injective.ne hxy)
    · rw [Module.Basis.reindex_apply]
      exact congrArg Subtype.val (e.apply_symm_apply x)
  · rw [not_nontrivial_iff_subsingleton] at hK
    have hsubE : Subsingleton E := Module.subsingleton K E
    let T : Set E := {b i₀}
    have hli : LinearIndependent K (fun x : T ↦ x.val) := by
      intro l₁ l₂ _; exact Subsingleton.elim l₁ l₂
    let c : Module.Basis T K E :=
      Module.Basis.mk hli
        (fun y _ ↦ by
          rw [Subsingleton.elim y (b i₀)]
          exact Submodule.subset_span ⟨⟨b i₀, Set.mem_singleton _⟩, rfl⟩)
    refine ⟨T, c, fun x y hxy ↦ (hxy (Subsingleton.elim x y)).elim, fun x ↦ ?_,
      Set.mem_singleton (b i₀)⟩
    rw [Module.Basis.coe_mk]

/-- Extract a natural `K`-basis of `E` indexed by a subset `T : Set E` containing `u`. -/
theorem IsNaturalVector.exists_basis {u : E} (hu : IsNaturalVector K E u) :
    ∃ (T : Set E) (b : Module.Basis T K E),
      IsNaturalBasis b ∧ (∀ x : T, b x = x.val) ∧ u ∈ T := hu

/-- Any algebra possessing a natural vector is an evolution algebra. -/
theorem IsNaturalVector.isEvolutionAlgebra {u : E} (hu : IsNaturalVector K E u) :
    IsEvolutionAlgebra K E :=
  let ⟨_, b, hb, _⟩ := hu
  IsEvolutionAlgebra.of_basis b hb

/-- Over a nontrivial commutative semiring, every natural vector is nonzero. -/
theorem IsNaturalVector.ne_zero [Nontrivial K] {u : E} (hu : IsNaturalVector K E u) : u ≠ 0 := by
  obtain ⟨T, b, _, hval, huT⟩ := hu
  have hne := b.ne_zero ⟨u, huT⟩
  rwa [hval ⟨u, huT⟩] at hne

/-- Being a natural vector is invariant under non-unital algebra equivalence. -/
theorem isNaturalVector_congr {B : Type w} [NonUnitalNonAssocSemiring B] [Module K B]
    (e : E ≃ₙₐ[K] B) (u : E) :
    IsNaturalVector K E u ↔ IsNaturalVector K B (e u) := by
  constructor
  · rintro ⟨T, b, hb, hval, huT⟩
    have hu' := IsNaturalVector.of_basis
      (b.map (NonAssocAlgebra.toLinearEquiv e)) (hb.map e) ⟨u, huT⟩
    simpa [hval ⟨u, huT⟩] using hu'
  · rintro ⟨T, b, hb, hval, huT⟩
    have hu' := IsNaturalVector.of_basis
      (b.map (NonAssocAlgebra.toLinearEquiv e.symm)) (hb.map e.symm) ⟨e u, huT⟩
    simpa [hval ⟨e u, huT⟩] using hu'

end NaturalVector

/-! ### 2. Boudi–Cabrera Casado–Siles Molina Natural-Vector Rank Criterion -/

section RankCriterion
variable {ι : Type*} {K : Type u} {E : Type v} [Finite ι] [Field K]
  [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]

/-- **Natural-vector rank bound**: if `u` is a natural vector in a finite-dimensional evolution
`K`-algebra `E` with natural basis `b`, then `{b i * b i | i ∈ support b u}` spans a subspace of
`K`-dimension at most `1`. -/
theorem finrank_span_mul_self_le_one_of_isNaturalVector (b : Module.Basis ι K E)
    (hb : IsNaturalBasis b) {u : E} (hu : IsNaturalVector K E u) :
    Module.finrank K (Submodule.span K ((fun i ↦ b i * b i) '' (support b u : Set ι))) ≤ 1 := by
  classical
  have : FiniteDimensional K E := Module.Finite.of_basis b
  obtain ⟨T, c, hc, hval, huT⟩ := hu
  let u₀ : T := ⟨u, huT⟩
  have hu₀ : c u₀ = u := hval u₀
  let L : E →ₗ[K] E := LinearMap.mulLeft K u
  have hrange_le : LinearMap.range L ≤ Submodule.span K {u * u} := by
    rintro _ ⟨y, rfl⟩
    change u * y ∈ Submodule.span K {u * u}
    rw [← sum_support_smul_basis c y, Finset.mul_sum]
    refine Submodule.sum_mem _ fun t _ ↦ ?_
    rw [mul_smul_comm]
    by_cases ht : t = u₀
    · subst ht; rw [hu₀]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · have hmul0 : u * c t = 0 := by
        rw [← hu₀]
        exact (isNaturalBasis_iff c).mp hc u₀ t (Ne.symm ht)
      rw [hmul0, smul_zero]
      exact Submodule.zero_mem _
  have hspan_le : Submodule.span K ((fun i ↦ b i * b i) '' (support b u : Set ι)) ≤
      LinearMap.range L := by
    rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    have hxi : b.repr u i ≠ 0 := mem_support_iff.mp (Finset.mem_coe.mp hi)
    refine ⟨(b.repr u i)⁻¹ • b i, ?_⟩
    change u * ((b.repr u i)⁻¹ • b i) = b i * b i
    rw [mul_smul_comm, hb.mul_basis_eq_smul_mul_self u i, inv_smul_smul₀ hxi]
  have hle_uu :
      Submodule.span K ((fun i ↦ b i * b i) '' (support b u : Set ι)) ≤
        Submodule.span K {u * u} :=
    hspan_le.trans hrange_le
  refine (Submodule.finrank_mono hle_uu).trans ?_
  exact finrank_le_one ⟨u * u, Submodule.subset_span (Set.mem_singleton _)⟩ fun ⟨z, hz⟩ ↦ by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hz
    exact ⟨a, Subtype.ext ha⟩

/-- If `u` is a natural vector and `{b i * b i | i ∈ support b u}` is linearly independent, then
`support b u` has cardinality at most `1`. -/
theorem card_support_le_one_of_isNaturalVector_of_linearIndependent (b : Module.Basis ι K E)
    (hb : IsNaturalBasis b) {u : E} (hu : IsNaturalVector K E u)
    (hli : LinearIndependent K (fun i : support b u ↦ b i * b i)) :
    (support b u).card ≤ 1 := by
  have hrange : Set.range (fun i : support b u ↦ b i.val * b i.val) =
      (fun i ↦ b i * b i) '' (support b u : Set ι) := by
    ext z; simp
  have hfin : Module.finrank K
      (Submodule.span K ((fun i ↦ b i * b i) '' (support b u : Set ι))) =
      (support b u).card := by
    rw [← hrange, Module.finrank_eq_card_basis (Module.Basis.span hli), Fintype.card_coe]
  exact hfin ▸ finrank_span_mul_self_le_one_of_isNaturalVector b hb hu

/-- In arbitrary characteristic, if `u` is both a nonzero idempotent and a natural vector, then
`{b i * b i | i ∈ support b u}` spans a `1`-dimensional subspace. -/
theorem finrank_span_mul_self_eq_one_of_isNaturalVector_of_isNonzeroIdempotent
    (b : Module.Basis ι K E) (hb : IsNaturalBasis b) {u : E}
    (hu_idem : NonAssocAlgebra.IsNonzeroIdempotent u) (hu : IsNaturalVector K E u) :
    Module.finrank K (Submodule.span K ((fun i ↦ b i * b i) '' (support b u : Set ι))) = 1 := by
  have : FiniteDimensional K E := Module.Finite.of_basis b
  let W : Submodule K E := Submodule.span K ((fun i ↦ b i * b i) '' (support b u : Set ι))
  have huW : u ∈ W := by
    rw [← hu_idem.2, hb.mul_eq_sum_support]
    exact Submodule.sum_mem _ fun i hi ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_coe.mpr hi, rfl⟩)
  have hW_ne : W ≠ ⊥ := fun hbot ↦ hu_idem.1 ((Submodule.mem_bot K).mp (hbot ▸ huW))
  have hge : 1 ≤ Module.finrank K W := Submodule.one_le_finrank_iff.mpr hW_ne
  exact le_antisymm (finrank_span_mul_self_le_one_of_isNaturalVector b hb hu) hge

private theorem exists_mul_self_eq_smul_of_finrank_eq_one (b : Module.Basis ι K E)
    (hb : IsNaturalBasis b) {u : E} (hu_idem : NonAssocAlgebra.IsNonzeroIdempotent u)
    (hfin : Module.finrank K
      (Submodule.span K ((fun i ↦ b i * b i) '' (support b u : Set ι))) = 1) :
    ∃ α : ι → K, ∀ i ∈ support b u, b i * b i = α i • u := by
  have : FiniteDimensional K E := Module.Finite.of_basis b
  let W : Submodule K E := Submodule.span K ((fun i ↦ b i * b i) '' (support b u : Set ι))
  have huW : u ∈ W := by
    rw [← hu_idem.2, hb.mul_eq_sum_support]
    exact Submodule.sum_mem _ fun i hi ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_coe.mpr hi, rfl⟩)
  let uW : W := ⟨u, huW⟩
  have huW0 : uW ≠ 0 := fun h0 ↦ hu_idem.1 (congrArg Subtype.val h0)
  have htop : Submodule.span K ({uW} : Set W) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_singleton huW0, hfin]
  have hex : ∀ i : ι, ∃ c : K, i ∈ support b u → b i * b i = c • u := fun i ↦ by
    by_cases hi : i ∈ support b u
    · have hmemW : b i * b i ∈ W := Submodule.subset_span ⟨i, Finset.mem_coe.mpr hi, rfl⟩
      have hmemTop : (⟨b i * b i, hmemW⟩ : W) ∈ Submodule.span K ({uW} : Set W) :=
        htop ▸ Submodule.mem_top
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmemTop
      exact ⟨c, fun _ ↦ (congrArg Subtype.val hc).symm⟩
    · exact ⟨0, fun h ↦ (hi h).elim⟩
  choose α hα using hex
  exact ⟨α, hα⟩

/-- **Boudi–Cabrera Casado–Siles Molina rank criterion (`char K ≠ 2`)**: for a nonzero idempotent
`u` in a finite-dimensional evolution `K`-algebra `E` (`[NeZero (2 : K)]`) with natural basis `b`,
`u` is a natural vector if and only if `{b i * b i | i ∈ support b u}` spans a `1`-dimensional
subspace. -/
theorem isNaturalVector_iff_finrank_span_mul_self_eq_one_of_isNonzeroIdempotent
    [NeZero (2 : K)] (b : Module.Basis ι K E) (hb : IsNaturalBasis b) {u : E}
    (hu : NonAssocAlgebra.IsNonzeroIdempotent u) :
    IsNaturalVector K E u ↔
      Module.finrank K (Submodule.span K ((fun i ↦ b i * b i) '' (support b u : Set ι))) = 1 := by
  refine ⟨finrank_span_mul_self_eq_one_of_isNaturalVector_of_isNonzeroIdempotent b hb hu, ?_⟩
  intro hfin
  classical
  have : FiniteDimensional K E := Module.Finite.of_basis b
  obtain ⟨α, hα⟩ := exists_mul_self_eq_smul_of_finrank_eq_one b hb hu hfin
  let S : Finset ι := support b u
  let V : Submodule K E := Submodule.span K (b '' (S : Set ι))
  let Vc : Submodule K E := Submodule.span K (b '' {j : ι | j ∉ S})
  have huV : u ∈ V := (mem_span_coe_finset_iff_support_subset b S u).mpr Finset.Subset.rfl
  let uV : V := ⟨u, huV⟩
  let B : LinearMap.BilinForm K V :=
    LinearMap.mk₂ K (fun x y : V ↦ ∑ i : S, b.repr x.val i.val * b.repr y.val i.val * α i.val)
      (fun x₁ x₂ y ↦ by
        simp only [Submodule.coe_add, map_add, add_apply, add_mul, Finset.sum_add_distrib])
      (fun r x y ↦ by
        simp only [SetLike.val_smul, map_smul, smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring)
      (fun x y₁ y₂ ↦ by
        simp only [Submodule.coe_add, map_add, add_apply, mul_add, add_mul,
          Finset.sum_add_distrib])
      (fun r x y ↦ by
        simp only [SetLike.val_smul, map_smul, smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring)
  have hB_symm : B.IsSymm := ⟨fun x y ↦ Finset.sum_congr rfl fun i _ ↦
    mul_comm (b.repr x.val i.val) (b.repr y.val i.val) ▸ rfl⟩
  have hmul_eq : ∀ x y : V, x.val * y.val = B x y • u := fun x y ↦ by
    rw [hb.mul_eq_sum_support]
    have hxS : support b x.val ⊆ S :=
        (mem_span_coe_finset_iff_support_subset b S x.val).mp x.property
    rw [Finset.sum_subset hxS (fun i _ hni ↦ by
      simp [(not_not.mp (mem_support_iff.not.mp hni) : b.repr x.val i = 0)])]
    rw [← Finset.sum_coe_sort S]
    change ∑ i : S, (b.repr x.val i.val * b.repr y.val i.val) • (b i.val * b i.val) =
      (∑ i : S, b.repr x.val i.val * b.repr y.val i.val * α i.val) • u
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hα i.val i.property, smul_smul]
  have huB : B uV uV = 1 := by
    have h1 : B uV uV • u = (1 : K) • u := by rw [← hmul_eq uV uV, one_smul]; exact hu.2
    have h2 : (B uV uV - 1) • u = 0 := by rw [sub_smul, h1, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hu.1)
  have huB_ne : B uV uV ≠ 0 := huB ▸ one_ne_zero
  let U : Submodule K V := (K ∙ uV).orthogonalBilin B
  have hcomplU : IsCompl (K ∙ uV) U := LinearMap.isCompl_span_singleton_orthogonal huB_ne
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  obtain ⟨v', hv'⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (B := B.restrict U) (LinearMap.BilinForm.isSymm_iff.mp (hB_symm.restrict U))
  let d := Module.finrank K U
  let vV : Module.Basis (Fin (d + 1)) K V :=
    Module.Basis.mkFinCons uV v'
      (fun c y hy hc ↦ by
        rw [add_eq_zero_iff_neg_eq] at hc
        rw [← hc, Submodule.neg_mem_iff] at hy
        have hdisj := hcomplU.disjoint
        rw [Submodule.disjoint_def] at hdisj
        have h0 := hdisj (c • uV) (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) hy
        exact (smul_eq_zero.mp h0).resolve_right fun h ↦ huB_ne (h.symm ▸ map_zero _))
      (fun y ↦ ⟨-B uV y, fun z hz ↦ by
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
        rw [map_smul, LinearMap.smul_apply, map_add, map_smul, smul_eq_mul, smul_eq_mul,
          huB, mul_one, add_neg_cancel, mul_zero]⟩)
  have hvV_ortho : ∀ p q : Fin (d + 1), p ≠ q → (vV p).val * (vV q).val = 0 := by
    intro p q hpq
    rw [hmul_eq]
    suffices hB0 : B (vV p) (vV q) = 0 by rw [hB0, zero_smul]
    rw [Module.Basis.coe_mkFinCons]
    refine Fin.cases (fun q hpq ↦ ?_) (fun p' q hpq ↦ ?_) p q hpq
    · refine Fin.cases (fun h ↦ (h rfl).elim) (fun q' _ ↦ ?_) q hpq
      simpa using (v' q').prop uV (Submodule.mem_span_singleton_self uV)
    · refine Fin.cases (fun _ ↦ ?_) (fun q' hpq' ↦ ?_) q hpq
      · rw [hB_symm.eq]
        simpa using (v' p').prop uV (Submodule.mem_span_singleton_self uV)
      · exact hv' ((Fin.succ_injective d).ne_iff.mp hpq')
  have hcomplV : IsCompl V Vc := by
    refine ⟨Submodule.disjoint_def.mpr fun x hxV hxVc ↦ ?_, ?_⟩
    · rw [mem_span_coe_finset_iff_support_subset] at hxV
      rw [mem_span_image_iff_support_subset] at hxVc
      rw [← support_eq_empty_iff (R := K) (b := b) (x := x), Finset.eq_empty_iff_forall_notMem]
      exact fun i hi ↦ hxVc hi (hxV hi)
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      rw [← sum_support_smul_basis b x,
        ← Finset.sum_filter_add_sum_filter_not (support b x) (fun i ↦ i ∈ S)]
      have h1 : (∑ i ∈ (support b x).filter (fun i ↦ i ∈ S), b.repr x i • b i) ∈ V :=
        Submodule.sum_mem V fun i hi ↦ Submodule.smul_mem V _
          (Submodule.subset_span ⟨i, Finset.mem_coe.mpr (Finset.mem_filter.mp hi).2, rfl⟩)
      have h2 : (∑ i ∈ (support b x).filter (fun i ↦ ¬ (i ∈ S)), b.repr x i • b i) ∈ Vc :=
        Submodule.sum_mem Vc fun i hi ↦ Submodule.smul_mem Vc _
          (Submodule.subset_span ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩)
      exact Submodule.mem_sup.mpr ⟨_, h1, _, h2, rfl⟩
  let bVc0 : Module.Basis {j : ι // j ∉ S} K
      (Submodule.span K (Set.range fun j : {j : ι // j ∉ S} ↦ b j.val)) :=
    Module.Basis.span (b.linearIndependent.comp Subtype.val Subtype.val_injective)
  have hrangeVc : (Set.range fun j : {j : ι // j ∉ S} ↦ b j.val) = b '' {j : ι | j ∉ S} := by
    ext z; simp
  let bVc : Module.Basis {j : ι // j ∉ S} K Vc :=
    bVc0.map (LinearEquiv.ofEq _ _ (congrArg (Submodule.span K) hrangeVc))
  let ball : Module.Basis (Fin (d + 1) ⊕ {j : ι // j ∉ S}) K E :=
    (vV.prod bVc).map (Submodule.prodEquivOfIsCompl V Vc hcomplV)
  have hball_nat : IsNaturalBasis ball := by
    rintro (p | i) (q | j) hne
    · have hpq : p ≠ q := fun h ↦ hne (congrArg Sum.inl h)
      simpa [ball] using hvV_ortho p q hpq
    · have hdisj : Disjoint (support b (vV p).val) (support b (b j.val)) := by
        rw [support_basis b j.val, Finset.disjoint_singleton_right]
        exact fun hj ↦ j.property ((mem_span_coe_finset_iff_support_subset b S (vV p).val).mp
            (vV p).property hj)
      simpa [ball, bVc, bVc0] using hb.mul_eq_zero_of_disjoint_support hdisj
    · have hdisj : Disjoint (support b (b i.val)) (support b (vV q).val) := by
        rw [support_basis b i.val, Finset.disjoint_singleton_left]
        exact fun hi ↦ i.property ((mem_span_coe_finset_iff_support_subset b S (vV q).val).mp
            (vV q).property hi)
      simpa [ball, bVc, bVc0] using hb.mul_eq_zero_of_disjoint_support hdisj
    · have hij : i.val ≠ j.val := fun h ↦ hne (congrArg Sum.inr (Subtype.ext h))
      simpa [ball, bVc, bVc0] using (isNaturalBasis_iff b).mp hb i.val j.val hij
  have hball0 : ball (Sum.inl 0) = u := by
    simp [ball, vV]
    rfl
  exact hball0 ▸ IsNaturalVector.of_basis ball hball_nat (Sum.inl 0)

end RankCriterion

/-! ### 3. Complete evolution algebras and annihilator quotient -/

section Complete
variable {K : Type u} {E : Type v} [CommSemiring K] [NonUnitalNonAssocSemiring E] [Module K E]

variable (K E) in
/-- An evolution algebra `E` over `K` is *complete* if it admits a natural basis and every
non-unital `K`-subalgebra `S` of `E` admits a natural basis extending to a natural basis of `E`. -/
def IsComplete : Prop :=
  IsEvolutionAlgebra K E ∧
    ∀ S : NonUnitalSubalgebra K E,
      ∃ (U : Set S) (bS : Module.Basis U K S), IsNaturalBasis bS ∧
        ∃ (T : Set E) (b : Module.Basis T K E) (f : U → T),
          IsNaturalBasis b ∧ Function.Injective f ∧ ∀ x : U, (bS x : E) = b (f x)

theorem isComplete_def :
    IsComplete K E =
      (IsEvolutionAlgebra K E ∧
        ∀ S : NonUnitalSubalgebra K E,
          ∃ (U : Set S) (bS : Module.Basis U K S), IsNaturalBasis bS ∧
            ∃ (T : Set E) (b : Module.Basis T K E) (f : U → T),
              IsNaturalBasis b ∧ Function.Injective f ∧ ∀ x : U, (bS x : E) = b (f x)) := rfl

@[simp, grind =] theorem isComplete_iff :
    IsComplete K E ↔
      IsEvolutionAlgebra K E ∧
        ∀ S : NonUnitalSubalgebra K E,
          ∃ (U : Set S) (bS : Module.Basis U K S), IsNaturalBasis bS ∧
            ∃ (T : Set E) (b : Module.Basis T K E) (f : U → T),
              IsNaturalBasis b ∧ Function.Injective f ∧ ∀ x : U, (bS x : E) = b (f x) :=
  Iff.rfl

/-- Every complete evolution algebra is in particular an evolution algebra. -/
theorem IsComplete.isEvolutionAlgebra (h : IsComplete K E) : IsEvolutionAlgebra K E := h.1

/-- In a complete evolution algebra, every non-unital subalgebra `S` admits a natural basis
extending to a natural basis of `E`. -/
theorem IsComplete.exists_naturalBasis_extension (h : IsComplete K E)
    (S : NonUnitalSubalgebra K E) :
    ∃ (U : Set S) (bS : Module.Basis U K S), IsNaturalBasis bS ∧
      ∃ (T : Set E) (b : Module.Basis T K E) (f : U → T),
        IsNaturalBasis b ∧ Function.Injective f ∧ ∀ x : U, (bS x : E) = b (f x) :=
  h.2 S

private def subalgebraEquivOfEquiv {B : Type w} [NonUnitalNonAssocSemiring B] [Module K B]
    (e : E ≃ₙₐ[K] B) (S : NonUnitalSubalgebra K B) :
    S.comap e.toNonUnitalAlgHom ≃ₙₐ[K] S where
  toFun x := ⟨e x.val, x.property⟩
  invFun y := ⟨e.symm y.val, by simp [e.apply_symm_apply, y.property]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_add' x y := Subtype.ext (map_add e x.val y.val)
  map_mul' x y := Subtype.ext (map_mul e x.val y.val)
  map_smul' r x := Subtype.ext (map_smul e r x.val)

private theorem isComplete_of_equiv {B : Type w} [NonUnitalNonAssocSemiring B] [Module K B]
    (e : E ≃ₙₐ[K] B) (hE : IsComplete K E) : IsComplete K B := by
  refine ⟨(isEvolutionAlgebra_congr e).mp hE.isEvolutionAlgebra, fun S ↦ ?_⟩
  obtain ⟨U, bS, hbS, T, b, f, hb, hf, hcompat⟩ :=
    hE.exists_naturalBasis_extension (S.comap e.toNonUnitalAlgHom)
  let eS := subalgebraEquivOfEquiv e S
  let eqU : U ≃ (eS '' U) := Equiv.Set.image eS U eS.injective
  let eqT : T ≃ (e '' T) := Equiv.Set.image e T e.injective
  let bS' : Module.Basis (eS '' U) K S :=
    (bS.map (NonAssocAlgebra.toLinearEquiv eS)).reindex eqU
  let b' : Module.Basis (e '' T) K B :=
    (b.map (NonAssocAlgebra.toLinearEquiv e)).reindex eqT
  refine ⟨eS '' U, bS', fun x y hxy ↦ ?_, e '' T, b', fun x ↦ eqT (f (eqU.symm x)),
    fun x y hxy ↦ ?_, eqT.injective.comp (hf.comp eqU.symm.injective), fun x ↦ ?_⟩
  · simp only [bS', Module.Basis.reindex_apply]
    exact (isNaturalBasis_iff _).mp (hbS.map eS) _ _ (eqU.symm.injective.ne hxy)
  · simp only [b', Module.Basis.reindex_apply]
    exact (isNaturalBasis_iff _).mp (hb.map e) _ _ (eqT.symm.injective.ne hxy)
  · simp only [bS', b', Module.Basis.reindex_apply, Module.Basis.map_apply,
      NonAssocAlgebra.toLinearEquiv_apply, Equiv.symm_apply_apply]
    change e (bS (eqU.symm x) : E) = e (b (f (eqU.symm x)))
    rw [hcompat (eqU.symm x)]

/-- Completeness is invariant under non-unital algebra equivalence. -/
theorem isComplete_congr {B : Type w} [NonUnitalNonAssocSemiring B] [Module K B]
    (e : E ≃ₙₐ[K] B) : IsComplete K E ↔ IsComplete K B :=
  ⟨isComplete_of_equiv e, isComplete_of_equiv e.symm⟩

end Complete

section CompleteField
variable {K : Type u} {E : Type v} [Field K] [NonUnitalNonAssocRing E] [Module K E]
  [IsScalarTower K E E] [SMulCommClass K E E]

/-- In a complete evolution algebra over a field `K`, every nonzero element `u` satisfying
`u * u = c • u` for some `c : K` is a natural vector. -/
theorem IsComplete.isNaturalVector_of_mul_self_eq (hcomp : IsComplete K E)
    {u : E} (hu0 : u ≠ 0) {c : K} (hsq : u * u = c • u) : IsNaturalVector K E u := by
  classical
  have hmul : ∀ x y : E, x ∈ Submodule.span K {u} → y ∈ Submodule.span K {u} →
      x * y ∈ Submodule.span K {u} := by
    intro x y hx hy
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hsq, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
  let S : NonUnitalSubalgebra K E := (Submodule.span K {u}).toNonUnitalSubalgebra hmul
  obtain ⟨U, bS, _, T, b, f, hb, _, hcompat⟩ := hcomp.exists_naturalBasis_extension S
  have huS : (⟨u, Submodule.subset_span (Set.mem_singleton u)⟩ : S) ≠ 0 :=
    fun h0 ↦ hu0 (congrArg Subtype.val h0)
  have hU_ne : Nonempty U := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hzero : (⟨u, Submodule.subset_span (Set.mem_singleton u)⟩ : S) = 0 :=
      bS.repr.injective (Finsupp.ext fun x ↦ isEmptyElim x)
    exact huS hzero
  obtain ⟨x₀⟩ := hU_ne
  have hx₀S : (bS x₀ : E) ∈ Submodule.span K {u} := (bS x₀).property
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx₀S
  have ha0 : a ≠ 0 := fun h0 ↦ bS.ne_zero x₀ (Subtype.ext (by simp [← ha, h0]))
  let t₀ : T := f x₀
  let w : T → Kˣ := fun t ↦ if t = t₀ then Units.mk0 a⁻¹ (inv_ne_zero ha0) else 1
  let b' : Module.Basis T K E := b.unitsSMul w
  have hb'_nat : IsNaturalBasis b' := fun t₁ t₂ hne ↦ by
    simp only [b', Module.Basis.unitsSMul_apply, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [(isNaturalBasis_iff b).mp hb t₁ t₂ hne, smul_zero]
  have hb't₀ : b' t₀ = u := by
    simp only [b', Module.Basis.unitsSMul_apply, w, ite_true, t₀]
    rw [← hcompat x₀, ← ha, Units.smul_def, Units.val_mk0, inv_smul_smul₀ ha0]
  exact hb't₀ ▸ IsNaturalVector.of_basis b' hb'_nat t₀

/-- In a complete evolution algebra over a field `K`, every square-zero element (`v * v = 0`)
belongs to the two-sided annihilator `NonAssocAlgebra.annihilator K E`. -/
theorem IsComplete.mem_annihilator_of_mul_self_eq_zero (hcomp : IsComplete K E)
    {v : E} (hv : v * v = 0) : v ∈ NonAssocAlgebra.annihilator K E := by
  by_cases hv0 : v = 0
  · subst hv0; exact Submodule.zero_mem _
  · have hnv : IsNaturalVector K E v :=
      hcomp.isNaturalVector_of_mul_self_eq hv0 (c := 0) (by simpa using hv)
    obtain ⟨T, b, hb, hval, hvT⟩ := hnv
    let v₀ : T := ⟨v, hvT⟩
    have hv₀ : b v₀ = v := hval v₀
    rw [NonAssocAlgebra.mem_annihilator_iff]
    intro y
    have hvy : v * y = 0 := by
      rw [← sum_support_smul_basis b y, Finset.mul_sum]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [mul_smul_comm]
      by_cases ht : t = v₀
      · subst ht; rw [hv₀, hv, smul_zero]
      · rw [← hv₀, (isNaturalBasis_iff b).mp hb v₀ t (Ne.symm ht), smul_zero]
    exact ⟨hvy, hb.comm v y ▸ hvy⟩

/-- Over an algebraically closed field `K`, in any complete evolution algebra `E` with natural basis
`b`, the family of nonzero basis squares `fun i : {i : ι // b i * b i ≠ 0} ↦ b i.1 * b i.1` is
`K`-linearly independent. -/
theorem IsComplete.linearIndependent_mul_self_of_ne_zero [IsAlgClosed K]
    (hcomp : IsComplete K E) {ι : Type*} (b : Module.Basis ι K E) (hb : IsNaturalBasis b) :
    LinearIndependent K (fun i : {i : ι // b i * b i ≠ 0} ↦ b i.val * b i.val) := by
  rw [linearIndependent_iff']
  intro s c hsum i₀ hi₀
  by_contra hc₀
  have hsqrt : ∀ i : {i : ι // b i * b i ≠ 0}, ∃ e : K, e ^ 2 = c i :=
    fun i ↦ IsAlgClosed.exists_pow_nat_eq (c i) (by decide : 0 < 2)
  choose e he using hsqrt
  let v : E := ∑ i ∈ s, e i • b i.val
  have hv_sq : v * v = 0 := by
    calc v * v
        = (∑ i ∈ s, e i • b i.val) * (∑ j ∈ s, e j • b j.val) := rfl
      _ = ∑ i ∈ s, e i • b i.val * (∑ j ∈ s, e j • b j.val) := Finset.sum_mul _ _ _
      _ = ∑ i ∈ s, c i • (b i.val * b i.val) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_eq_single i]
        · rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← sq, he i]
        · intro j _ hji
          rw [smul_mul_assoc, mul_smul_comm, smul_smul,
            (isNaturalBasis_iff b).mp hb i.val j.val (Subtype.coe_ne_coe.mpr hji.symm), smul_zero]
        · intro hni; exact (hni ‹_›).elim
      _ = 0 := hsum
  have hv_ann : v ∈ NonAssocAlgebra.annihilator K E :=
    hcomp.mem_annihilator_of_mul_self_eq_zero hv_sq
  have hmul_zero : v * b i₀.val = 0 := (NonAssocAlgebra.mem_annihilator_iff.mp hv_ann (b i₀.val)).1
  have hmul_eq : v * b i₀.val = e i₀ • (b i₀.val * b i₀.val) := by
    rw [Finset.sum_mul, Finset.sum_eq_single i₀]
    · rw [smul_mul_assoc]
    · intro j _ hji
      rw [smul_mul_assoc,
        (isNaturalBasis_iff b).mp hb j.val i₀.val (Subtype.coe_ne_coe.mpr hji), smul_zero]
    · intro hni; exact (hni hi₀).elim
  rw [hmul_eq] at hmul_zero
  have he₀ : e i₀ ≠ 0 := fun h ↦ hc₀ (by simpa [h] using (he i₀).symm)
  have hbi₀ : b i₀.val * b i₀.val = 0 := by
    simpa [inv_smul_smul₀ he₀] using congrArg ((e i₀)⁻¹ • ·) hmul_zero
  exact i₀.property hbi₀

end CompleteField

section QuotientAnnihilator
variable {ι : Type*} {K : Type u} {E : Type v} [Field K]
  [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]

/-- Canonical non-unital `K`-algebra homomorphism projecting `E` onto the coordinates
`I := {i : ι // b i * b i ≠ 0}` with nonzero basis squares, modeled as `OfMatrix ωBar` where
`ωBar = Matrix.of fun i j ↦ structureMatrix b i.1 j.1`. -/
noncomputable def projAnnihilator (b : Module.Basis ι K E) (hb : IsNaturalBasis b)
    [Fintype {i : ι // b i * b i ≠ 0}] :
    E →ₙₐ[K] OfMatrix (Matrix.of fun i j : {i : ι // b i * b i ≠ 0} ↦
      structureMatrix b i.val j.val) where
  toFun x := (ofMatrixEquiv (Matrix.of fun i j : {i : ι // b i * b i ≠ 0} ↦
    structureMatrix b i.val j.val)).symm fun j ↦ b.repr x j.val
  map_zero' := funext fun j ↦ by
    rw [ofMatrixEquiv_symm_apply, ofMatrix_zero_apply, map_zero, zero_apply]
  map_add' x y := funext fun j ↦ by simp; rfl
  map_smul' r x := funext fun j ↦ by simp; rfl
  map_mul' x y := funext fun j ↦ by
    classical
    rw [ofMatrix_mul_apply, hb.mul_eq_sum_support, map_sum]
    change FunLike.evalAddMonoidHom (ι →₀ K) j.val
        (∑ i ∈ support b x, b.repr ((b.repr x i * b.repr y i) • (b i * b i))) = _
    rw [map_sum,
      ← Finset.sum_filter_add_sum_filter_not (support b x) (fun i : ι ↦ b i * b i ≠ 0)]
    have hzero : ∑ i ∈ (support b x).filter (fun i : ι ↦ ¬ (b i * b i ≠ 0)),
        FunLike.evalAddMonoidHom (ι →₀ K) j.val
          (b.repr ((b.repr x i * b.repr y i) • (b i * b i))) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hbi : b i * b i = 0 := not_not.mp (Finset.mem_filter.mp hi).2
      simp [hbi]
    rw [hzero, add_zero]
    let s₀ : Finset {i : ι // b i * b i ≠ 0} :=
      Finset.univ.filter (fun i : {i : ι // b i * b i ≠ 0} ↦ i.val ∈ support b x)
    have hbij : (∑ i ∈ (support b x).filter (fun i : ι ↦ b i * b i ≠ 0),
        FunLike.evalAddMonoidHom (ι →₀ K) j.val
          (b.repr ((b.repr x i * b.repr y i) • (b i * b i)))) =
        ∑ i ∈ s₀, structureMatrix b i.val j.val * (b.repr x i.val * b.repr y i.val) := by
      refine Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩)
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).1⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun i hi ↦ ⟨i.val, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, i.property⟩,
          Subtype.ext rfl⟩)
        (fun i _ ↦ ?_)
      simp only [FunLike.evalAddMonoidHom_apply, map_smul, smul_apply, smul_eq_mul,
        structureMatrix_apply]
      ring
    rw [hbij]
    refine Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun i _ hni ↦ ?_
    have hxi0 : b.repr x i.val = 0 := by
      by_contra hne
      exact hni (Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_support_iff.mpr hne⟩)
    simp [hxi0]

theorem projAnnihilator_def (b : Module.Basis ι K E) (hb : IsNaturalBasis b)
    [Fintype {i : ι // b i * b i ≠ 0}] :
    ⇑(projAnnihilator b hb) = fun x (j : {i : ι // b i * b i ≠ 0}) ↦ b.repr x j.val := rfl

theorem projAnnihilator_apply (b : Module.Basis ι K E) (hb : IsNaturalBasis b)
    [Fintype {i : ι // b i * b i ≠ 0}] (x : E) (j : {i : ι // b i * b i ≠ 0}) :
    projAnnihilator b hb x j = b.repr x j.val := rfl

/-- `projAnnihilator b hb` is always surjective. -/
theorem surjective_projAnnihilator (b : Module.Basis ι K E) (hb : IsNaturalBasis b)
    [Fintype {i : ι // b i * b i ≠ 0}] :
    Function.Surjective (projAnnihilator b hb) := by
  intro y
  refine ⟨∑ i : {i : ι // b i * b i ≠ 0}, y i • b i.val, funext fun j ↦ ?_⟩
  rw [projAnnihilator_apply, map_sum]
  change FunLike.evalAddMonoidHom (ι →₀ K) j.val
      (∑ i : {i : ι // b i * b i ≠ 0}, b.repr (y i • b i.val)) = y j
  rw [map_sum, Finset.sum_eq_single j]
  · simp [b.repr_self]
  · intro i _ hij
    simp only [FunLike.evalAddMonoidHom_apply, map_smul, b.repr_self, Finsupp.smul_single,
      smul_eq_mul, mul_one]
    exact Finsupp.single_eq_of_ne (Subtype.coe_ne_coe.mpr hij.symm)
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- In a complete evolution algebra over a field `K`, the kernel of `projAnnihilator b hb`
coincides with `NonAssocAlgebra.annihilator K E`. -/
theorem IsComplete.ker_projAnnihilator (hcomp : IsComplete K E) (b : Module.Basis ι K E)
    (hb : IsNaturalBasis b) [Fintype {i : ι // b i * b i ≠ 0}] :
    LinearMap.ker (projAnnihilator b hb :
      E →ₗ[K] OfMatrix (Matrix.of fun i j : {i : ι // b i * b i ≠ 0} ↦
        structureMatrix b i.val j.val)) =
      NonAssocAlgebra.annihilator K E := by
  ext x
  rw [LinearMap.mem_ker, NonAssocAlgebra.mem_annihilator_iff]
  constructor
  · intro hker
    have hsq : x * x = 0 := by
      rw [hb.mul_eq_sum_support]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      by_cases hbi : b i * b i = 0
      · rw [hbi, smul_zero]
      · have h0 : b.repr x i = 0 := by
          have h1 := congrFun hker (⟨i, hbi⟩ : {i : ι // b i * b i ≠ 0})
          change projAnnihilator b hb x (⟨i, hbi⟩ : {i : ι // b i * b i ≠ 0}) = 0 at h1
          rw [projAnnihilator_apply] at h1
          exact h1
        exact False.elim (mem_support_iff.mp hi h0)
    exact NonAssocAlgebra.mem_annihilator_iff.mp (hcomp.mem_annihilator_of_mul_self_eq_zero hsq)
  · intro hann
    funext j
    change b.repr x j.val = 0
    have h0 : x * b j.val = 0 := (hann (b j.val)).1
    rw [hb.mul_basis_eq_smul_mul_self x j.val] at h0
    exact (smul_eq_zero.mp h0).resolve_right j.property

private noncomputable def basisOfSurjectiveKerEqAnnihilator
    {F : Type w} [NonUnitalNonAssocRing F] [Module K F]
    (hcomp : IsComplete K E) (π : E →ₙₐ[K] F) (hsurj : Function.Surjective π)
    (hker : LinearMap.ker (π : E →ₗ[K] F) = NonAssocAlgebra.annihilator K E)
    {T : Type*} (c : Module.Basis T K E) (hc : IsNaturalBasis c) :
    Module.Basis {t : T // c t * c t ≠ 0} K F := by
  refine Module.Basis.mk (v := fun t : {t : T // c t * c t ≠ 0} ↦ π (c t.val)) ?_ ?_
  · rw [linearIndependent_iff']
    intro s g hsum t₀ ht₀
    have hmem : (∑ t ∈ s, g t • c t.val) ∈ LinearMap.ker (π : E →ₗ[K] F) := by
      rw [LinearMap.mem_ker]
      change π (∑ t ∈ s, g t • c t.val) = 0
      simpa [map_sum, map_smul] using hsum
    rw [hker, NonAssocAlgebra.mem_annihilator_iff] at hmem
    have hmul := (hmem (c t₀.val)).1
    rw [Finset.sum_mul, Finset.sum_eq_single t₀] at hmul
    · rw [smul_mul_assoc] at hmul
      exact (smul_eq_zero.mp hmul).resolve_right t₀.property
    · intro t _ ht
      rw [smul_mul_assoc, (isNaturalBasis_iff c).mp hc t.val t₀.val (Subtype.coe_ne_coe.mpr ht),
        smul_zero]
    · intro hnt; exact (hnt ht₀).elim
  · intro y _
    obtain ⟨x, rfl⟩ := hsurj y
    rw [← sum_support_smul_basis c x, map_sum]
    refine Submodule.sum_mem _ fun t _ ↦ ?_
    rw [map_smul]
    by_cases ht : c t * c t = 0
    · have ht_ann : c t ∈ NonAssocAlgebra.annihilator K E :=
        hcomp.mem_annihilator_of_mul_self_eq_zero ht
      rw [← hker, LinearMap.mem_ker] at ht_ann
      change π (c t) = 0 at ht_ann
      rw [ht_ann, smul_zero]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨t, ht⟩, rfl⟩)

/-- If `E` is a complete evolution algebra over `K` and `π : E →ₙₐ[K] F` is a surjective
non-unital algebra homomorphism with `ker π = annihilator K E`, then `F` is also a complete
evolution algebra over `K`. -/
theorem isComplete_of_surjective_ker_eq_annihilator
    {F : Type w} [NonUnitalNonAssocRing F] [Module K F]
    (hcomp : IsComplete K E) (π : E →ₙₐ[K] F) (hsurj : Function.Surjective π)
    (hker : LinearMap.ker (π : E →ₗ[K] F) = NonAssocAlgebra.annihilator K E) :
    IsComplete K F := by
  classical
  obtain ⟨T₀, b₀, hb₀⟩ := hcomp.isEvolutionAlgebra
  let bF_init := basisOfSurjectiveKerEqAnnihilator hcomp π hsurj hker b₀ hb₀
  have hbF_init : IsNaturalBasis bF_init := fun t₁ t₂ ht ↦ by
    simp only [bF_init, basisOfSurjectiveKerEqAnnihilator, Module.Basis.coe_mk, ← map_mul π]
    rw [(isNaturalBasis_iff b₀).mp hb₀ t₁.val t₂.val (Subtype.coe_ne_coe.mpr ht), map_zero]
  refine ⟨IsEvolutionAlgebra.of_basis bF_init hbF_init, fun Sbar ↦ ?_⟩
  let S : NonUnitalSubalgebra K E := Sbar.comap π
  obtain ⟨U, bS, hbS, T, c, f, hc, hf, hcompat⟩ := hcomp.exists_naturalBasis_extension S
  let bF₀ := basisOfSurjectiveKerEqAnnihilator hcomp π hsurj hker c hc
  have hbF₀ : IsNaturalBasis bF₀ := fun t₁ t₂ ht ↦ by
    simp only [bF₀, basisOfSurjectiveKerEqAnnihilator, Module.Basis.coe_mk, ← map_mul π]
    rw [(isNaturalBasis_iff c).mp hc t₁.val t₂.val (Subtype.coe_ne_coe.mpr ht), map_zero]
  let U₀ := {u : U // (bS u : E) * (bS u : E) ≠ 0}
  let f₀ : U₀ → {t : T // c t * c t ≠ 0} :=
      fun u ↦ ⟨f u.val, by rw [← hcompat u.val]; exact u.property⟩
  have hf₀ : Function.Injective f₀ := fun u₁ u₂ h ↦ Subtype.ext (hf (congrArg Subtype.val h))
  let ψ : U₀ → Sbar := fun u ↦ ⟨π (bS u.val : E), (bS u.val).property⟩
  have hψ_li : LinearIndependent K ψ := by
    refine LinearIndependent.of_comp Sbar.toSubmodule.subtype ?_
    have hcomp_eq : (Sbar.toSubmodule.subtype ∘ ψ) = bF₀ ∘ f₀ := funext fun u ↦ by
      simp [ψ, bF₀, basisOfSurjectiveKerEqAnnihilator, f₀, hcompat u.val]
    rw [hcomp_eq]
    exact bF₀.linearIndependent.comp f₀ hf₀
  have hψ_span : ⊤ ≤ Submodule.span K (Set.range ψ) := by
    rintro ⟨y, hy⟩ _
    obtain ⟨x, hx_eq⟩ := hsurj y
    have hxS : x ∈ S := by simpa [S, hx_eq] using hy
    let xS : S := ⟨x, hxS⟩
    have hx_sum : x = ∑ u ∈ support bS xS, bS.repr xS u • (bS u : E) := by
      simpa using congrArg Subtype.val (sum_support_smul_basis bS xS).symm
    have hy_sum : (⟨y, hy⟩ : Sbar) =
        ∑ u ∈ support bS xS, bS.repr xS u • (⟨π (bS u : E), (bS u).property⟩ : Sbar) := by
      apply NonUnitalSubalgebraClass.subtype_injective Sbar
      rw [map_sum]
      change y = ∑ u ∈ support bS xS,
        ((NonUnitalSubalgebraClass.subtype Sbar)
          (bS.repr xS u • (⟨π (bS u : E), (bS u).property⟩ : Sbar)))
      rw [← hx_eq, hx_sum, map_sum]
      exact Finset.sum_congr rfl fun u _ ↦ by
        rw [map_smul, map_smul]; rfl
    rw [hy_sum]
    refine Submodule.sum_mem _ fun u _ ↦ ?_
    by_cases hu : (bS u : E) * (bS u : E) = 0
    · have hu_ann : (bS u : E) ∈ NonAssocAlgebra.annihilator K E :=
        hcomp.mem_annihilator_of_mul_self_eq_zero hu
      rw [← hker, LinearMap.mem_ker] at hu_ann
      change π (bS u : E) = 0 at hu_ann
      have h0 : (⟨π (bS u : E), (bS u).property⟩ : Sbar) = 0 := Subtype.ext hu_ann
      rw [h0, smul_zero]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨u, hu⟩, rfl⟩)
  let bS₀ : Module.Basis U₀ K Sbar := Module.Basis.mk hψ_li hψ_span
  have hbS₀ : IsNaturalBasis bS₀ := fun u₁ u₂ hu ↦ by
    apply Subtype.ext
    simp only [MulMemClass.coe_mul, ZeroMemClass.coe_zero, bS₀, Module.Basis.coe_mk, ψ, ← map_mul π]
    have hmul0 : (bS u₁.val : E) * (bS u₂.val : E) = 0 := by
      simpa using congrArg Subtype.val
        ((isNaturalBasis_iff bS).mp hbS u₁.val u₂.val (Subtype.coe_ne_coe.mpr hu))
    rw [hmul0, map_zero]
  let eqU : U₀ ≃ Set.range bS₀ := Equiv.ofInjective bS₀ bS₀.injective
  let eqT : {t : T // c t * c t ≠ 0} ≃ Set.range bF₀ := Equiv.ofInjective bF₀ bF₀.injective
  let bSbar : Module.Basis (Set.range bS₀) K Sbar := bS₀.reindex eqU
  let cBar : Module.Basis (Set.range bF₀) K F := bF₀.reindex eqT
  refine ⟨Set.range bS₀, bSbar, fun z₁ z₂ hz ↦ ?_, Set.range bF₀, cBar,
    fun z ↦ eqT (f₀ (eqU.symm z)), fun z₁ z₂ hz ↦ ?_,
    eqT.injective.comp (hf₀.comp eqU.symm.injective), fun z ↦ ?_⟩
  · simp only [bSbar, Module.Basis.reindex_apply]
    exact (isNaturalBasis_iff bS₀).mp hbS₀ _ _ (eqU.symm.injective.ne hz)
  · simp only [cBar, Module.Basis.reindex_apply]
    exact (isNaturalBasis_iff bF₀).mp hbF₀ _ _ (eqT.symm.injective.ne hz)
  · simp only [bSbar, cBar, Module.Basis.reindex_apply, Equiv.symm_apply_apply]
    simp [bS₀, bF₀, basisOfSurjectiveKerEqAnnihilator, ψ, f₀, hcompat (eqU.symm z).val]

/-- **Quotient-by-annihilator theorem for complete evolution algebras**: for a complete evolution
algebra `E` over a field `K` with natural basis `b : Module.Basis ι K E`, letting
`I := {i : ι // b i * b i ≠ 0}` and
`ωBar : Matrix I I K := Matrix.of fun i j ↦ structureMatrix b i.1 j.1`, the projection
`projAnnihilator b hb : E →ₙₐ[K] OfMatrix ωBar` is surjective with kernel
`NonAssocAlgebra.annihilator K E`, and `OfMatrix ωBar` is a complete evolution algebra. -/
theorem IsComplete.quotient_annihilator (hcomp : IsComplete K E) (b : Module.Basis ι K E)
    (hb : IsNaturalBasis b) [Fintype {i : ι // b i * b i ≠ 0}] :
    let I := {i : ι // b i * b i ≠ 0}
    let ωBar : Matrix I I K := Matrix.of fun i j ↦ structureMatrix b i.val j.val
    Function.Surjective (projAnnihilator b hb) ∧
      LinearMap.ker (projAnnihilator b hb : E →ₗ[K] OfMatrix ωBar) =
        NonAssocAlgebra.annihilator K E ∧
      IsComplete K (OfMatrix ωBar) :=
  ⟨surjective_projAnnihilator b hb, hcomp.ker_projAnnihilator b hb,
    isComplete_of_surjective_ker_eq_annihilator hcomp (projAnnihilator b hb)
      (surjective_projAnnihilator b hb) (hcomp.ker_projAnnihilator b hb)⟩

end QuotientAnnihilator

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- In the 2-dimensional evolution algebra over `ℚ` with `e₀² = e₁² = e₀ + e₁`, the element
`u = (1 / 2) • (e₀ + e₁)` is a nonzero idempotent with `support u = {0, 1}` that is nonetheless a
natural vector (`IsNaturalVector`). -/
theorem exists_isNaturalVector_card_support_eq_two_rat :
    ∃ u : OfMatrix (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℚ)),
      NonAssocAlgebra.IsNonzeroIdempotent u ∧
      (support (stdBasis (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℚ))) u).card = 2 ∧
      IsNaturalVector ℚ (OfMatrix (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℚ))) u := by
  let ω : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun _ _ ↦ 1
  let b := stdBasis ω
  let u : OfMatrix ω := (1 / 2 : ℚ) • (b 0 + b 1)
  have hu_ne : u ≠ 0 := by
    intro h0
    have h00 := congrFun h0 0
    simp [u, b, ofMatrix_smul_apply, ofMatrix_add_apply, stdBasis_apply, ofMatrix_zero_apply] at h00
  have hu_sq : u * u = u := funext fun j ↦ by
    rw [ofMatrix_mul_apply, Fin.sum_univ_two]
    fin_cases j <;>
      simp [u, b, ω, ofMatrix_smul_apply, ofMatrix_add_apply, stdBasis_apply] <;> norm_num
  have hu_idem : NonAssocAlgebra.IsNonzeroIdempotent u := ⟨hu_ne, hu_sq⟩
  have hsupp : support b u = {0, 1} := by
    ext j
    rw [mem_support_iff]
    fin_cases j <;> simp [u, b, map_smul, map_add, b.repr_self]
  have hcard : (support b u).card = 2 := by rw [hsupp]; decide
  have hfin : Module.finrank ℚ
      (Submodule.span ℚ ((fun i ↦ b i * b i) '' (support b u : Set (Fin 2)))) = 1 := by
    have hsq0 : b 0 * b 0 = b 0 + b 1 := funext fun j ↦ by
      fin_cases j <;> simp [b, ω, ofMatrix_mul_apply, ofMatrix_add_apply, stdBasis_apply]
    have hsq1 : b 1 * b 1 = b 0 + b 1 := funext fun j ↦ by
      fin_cases j <;> simp [b, ω, ofMatrix_mul_apply, ofMatrix_add_apply, stdBasis_apply]
    have himg : ((fun i ↦ b i * b i) '' (support b u : Set (Fin 2))) = {b 0 + b 1} := by
      ext z
      simp only [Set.mem_image, Finset.mem_coe, hsupp, Finset.mem_insert, Finset.mem_singleton,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl | rfl, rfl⟩
        · exact hsq0
        · exact hsq1
      · rintro rfl
        exact ⟨0, Or.inl rfl, hsq0⟩
    rw [himg]
    change Module.finrank ℚ (ℚ ∙ (b 0 + b 1)) = 1
    rw [finrank_span_singleton]
    intro h0
    have h00 := congrFun h0 0
    simp [b, ofMatrix_add_apply, stdBasis_apply, ofMatrix_zero_apply] at h00
  have hnv : IsNaturalVector ℚ (OfMatrix ω) u :=
    (isNaturalVector_iff_finrank_span_mul_self_eq_one_of_isNonzeroIdempotent b
      (isNaturalBasis_stdBasis ω) hu_idem).mpr hfin
  exact ⟨u, hu_idem, hcard, hnv⟩

/-- In the 2-dimensional diagonal evolution algebra `OfMatrix (diagMatrix (Fin 2) ℚ)`, `e₀ + e₁`
is a nonzero idempotent that is not a natural vector. -/
theorem not_isNaturalVector_add_diag_fin2_rat :
    ¬ IsNaturalVector ℚ (OfMatrix (diagMatrix (Fin 2) ℚ))
      (stdBasis (diagMatrix (Fin 2) ℚ) 0 + stdBasis (diagMatrix (Fin 2) ℚ) 1) := by
  let ω := diagMatrix (Fin 2) ℚ
  let b := stdBasis ω
  intro hnv
  have hle := finrank_span_mul_self_le_one_of_isNaturalVector b (isNaturalBasis_stdBasis ω) hnv
  have hsupp : support b (b 0 + b 1) = {0, 1} := by
    ext j; rw [mem_support_iff]; fin_cases j <;> simp [b, map_add, b.repr_self]
  have hsq0 : b 0 * b 0 = b 0 := funext fun j ↦ by
    fin_cases j <;> simp [b, ω, diagMatrix_apply, stdBasis_apply]
  have hsq1 : b 1 * b 1 = b 1 := funext fun j ↦ by
    fin_cases j <;> simp [b, ω, diagMatrix_apply, stdBasis_apply]
  have himg : ((fun i ↦ b i * b i) '' (support b (b 0 + b 1) : Set (Fin 2))) = {b 0, b 1} := by
    ext z
    simp only [Set.mem_image, Finset.mem_coe, hsupp, Finset.mem_insert, Finset.mem_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl | rfl, rfl⟩
      · exact Or.inl hsq0
      · exact Or.inr hsq1
    · rintro (rfl | rfl)
      · exact ⟨0, Or.inl rfl, hsq0⟩
      · exact ⟨1, Or.inr rfl, hsq1⟩
  have htop : Submodule.span ℚ ((fun i ↦ b i * b i) '' (support b (b 0 + b 1) : Set (Fin 2))) =
      ⊤ := by
    rw [himg, eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Submodule.subset_span (Set.mem_insert _ _)
    · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  rw [htop, finrank_top, finrank_ofMatrix, Fintype.card_fin] at hle
  omega

private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem zmod2_fin3_ortho_ne_zero :
    ∀ x y : Fin 3 → ZMod 2, x ≠ 0 → y ≠ 0 → x ≠ y →
      x 0 + x 1 + x 2 = 0 → y 0 + y 1 + y 2 = 0 →
      x 0 * y 0 + x 1 * y 1 + x 2 * y 2 ≠ 0 := by
  intro x y hx0 hy0 hxy hxsum hysum hdot
  have h2 : (1 + 1 : ZMod 2) = 0 := rfl
  rcases zmod2_eq_zero_or_one (x 0) with a0 | a0 <;>
    rcases zmod2_eq_zero_or_one (x 1) with a1 | a1 <;>
    rcases zmod2_eq_zero_or_one (x 2) with a2 | a2 <;>
    rcases zmod2_eq_zero_or_one (y 0) with b0 | b0 <;>
    rcases zmod2_eq_zero_or_one (y 1) with b1 | b1 <;>
    rcases zmod2_eq_zero_or_one (y 2) with b2 | b2
  all_goals
    rw [a0, a1, a2] at hxsum hdot
    rw [b0, b1, b2] at hysum hdot
    simp only [h2, zero_add, add_zero, mul_zero, mul_one] at hxsum hysum hdot
    first
    | exact one_ne_zero hxsum
    | exact one_ne_zero hysum
    | exact one_ne_zero hdot
    | exact hx0 (funext fun i ↦ by fin_cases i; exact a0; exact a1; exact a2)
    | exact hy0 (funext fun i ↦ by fin_cases i; exact b0; exact b1; exact b2)
    | exact hxy (funext fun i ↦ by
        fin_cases i
        · exact a0.trans b0.symm
        · exact a1.trans b1.symm
        · exact a2.trans b2.symm)

private theorem charTwo_fin3_hfin
    (ω : Matrix (Fin 3) (Fin 3) (ZMod 2)) (hω : ω = Matrix.of fun _ _ ↦ 1)
    (b : Module.Basis (Fin 3) (ZMod 2) (OfMatrix ω)) (hb : b = stdBasis ω)
    (u : OfMatrix ω) (hu : u = b 0 + b 1 + b 2) :
    NonAssocAlgebra.IsNonzeroIdempotent u ∧
      Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) ((fun i ↦ b i * b i) '' (support b u : Set (Fin 3)))) = 1 := by
  classical
  subst hω hb hu
  set ω : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.of fun _ _ ↦ 1
  set b := stdBasis ω
  set u : OfMatrix ω := b 0 + b 1 + b 2
  have hu012 : u 0 = 1 ∧ u 1 = 1 ∧ u 2 = 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [u, b, ofMatrix_add_apply, stdBasis_apply]
  have hu_ne : u ≠ 0 := by
    intro h0
    have h00 := congrFun h0 0
    rw [hu012.1, ofMatrix_zero_apply] at h00
    exact one_ne_zero h00
  have hu_sq : u * u = u := by
    have h111 : (1 * (1 * 1) + 1 * (1 * 1) + 1 * (1 * 1) : ZMod 2) = 1 := rfl
    refine funext fun j ↦ ?_
    rw [ofMatrix_mul_apply, Fin.sum_univ_three]
    fin_cases j
    · change ω 0 0 * (u 0 * u 0) + ω 1 0 * (u 1 * u 1) + ω 2 0 * (u 2 * u 2) = u 0
      simp only [ω, hu012.1, hu012.2.1, hu012.2.2, Matrix.of_apply, h111]
    · change ω 0 1 * (u 0 * u 0) + ω 1 1 * (u 1 * u 1) + ω 2 1 * (u 2 * u 2) = u 1
      simp only [ω, hu012.1, hu012.2.1, hu012.2.2, Matrix.of_apply, h111]
    · change ω 0 2 * (u 0 * u 0) + ω 1 2 * (u 1 * u 1) + ω 2 2 * (u 2 * u 2) = u 2
      simp only [ω, hu012.1, hu012.2.1, hu012.2.2, Matrix.of_apply, h111]
  have hu_idem : NonAssocAlgebra.IsNonzeroIdempotent u := ⟨hu_ne, hu_sq⟩
  have hsupp : support b u = {0, 1, 2} := by
    ext j; rw [mem_support_iff]; fin_cases j <;> simp [u, b, map_add, b.repr_self]
  have hsq_all : ∀ i : Fin 3, b i * b i = u := fun i ↦ funext fun j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [u, b, ω, ofMatrix_mul_apply, ofMatrix_add_apply, stdBasis_apply]
  have hu_smul0 : ∀ a : ZMod 2, a • u = 0 → a = 0 := fun a ha ↦ by
    have h0 := congrFun ha 0
    rw [ofMatrix_smul_apply, hu012.1, mul_one, ofMatrix_zero_apply] at h0
    exact h0
  have hfin : Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) ((fun i ↦ b i * b i) '' (support b u : Set (Fin 3)))) = 1 := by
    have himg : ((fun i ↦ b i * b i) '' (support b u : Set (Fin 3))) = {u} := by
      ext z
      simp only [Set.mem_image, Finset.mem_coe, hsupp, Finset.mem_insert, Finset.mem_singleton,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, _, rfl⟩; exact hsq_all i
      · rintro rfl; exact ⟨0, Or.inl rfl, hsq_all 0⟩
    rw [himg]
    have hli_u : LinearIndependent (ZMod 2)
        (fun _ : Unit ↦ (⟨u, Submodule.subset_span (Set.mem_singleton u)⟩ :
          Submodule.span (ZMod 2) ({u} : Set (OfMatrix ω)))) := by
      intro l₁ l₂ h
      have hsub : (l₁ () - l₂ ()) • u = 0 := by
        have hval := congrArg Subtype.val h
        simp only [Finsupp.linearCombination_unique, sub_smul, sub_eq_zero] at hval ⊢
        exact hval
      exact Finsupp.ext fun _ ↦ sub_eq_zero.mp (hu_smul0 _ hsub)
    have hge : (1 : Cardinal) ≤
        Module.rank (ZMod 2) (Submodule.span (ZMod 2) ({u} : Set (OfMatrix ω))) := by
      simpa using LinearIndependent.cardinal_le_rank hli_u
    have hle : Module.rank (ZMod 2) (Submodule.span (ZMod 2) ({u} : Set (OfMatrix ω))) ≤ 1 := by
      simpa using rank_span_le ({u} : Set (OfMatrix ω))
    exact Module.finrank_eq_of_rank_eq (by rw [le_antisymm hle hge, Nat.cast_one])
  exact ⟨hu_idem, hfin⟩

/-- Sharpness of `[NeZero (2 : K)]` in
`isNaturalVector_iff_finrank_span_mul_self_eq_one_of_isNonzeroIdempotent`: over `ZMod 2`, the
3-dimensional evolution algebra with all structure constants `1` contains the nonzero idempotent
`u = e₀ + e₁ + e₂` whose basis squares span a `1`-dimensional subspace, yet `u` is not a natural
vector. -/
theorem exists_charTwo_rankOne_idempotent_not_isNaturalVector :
    ∃ u : OfMatrix (Matrix.of fun _ _ : Fin 3 ↦ (1 : ZMod 2)),
      NonAssocAlgebra.IsNonzeroIdempotent u ∧
      Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2)
          ((fun i ↦ stdBasis (Matrix.of fun _ _ : Fin 3 ↦ (1 : ZMod 2)) i *
            stdBasis (Matrix.of fun _ _ : Fin 3 ↦ (1 : ZMod 2)) i) ''
            (support (stdBasis (Matrix.of fun _ _ : Fin 3 ↦ (1 : ZMod 2))) u : Set (Fin 3)))) =
        1 ∧
      ¬ IsNaturalVector (ZMod 2) (OfMatrix (Matrix.of fun _ _ : Fin 3 ↦ (1 : ZMod 2))) u := by
  classical
  let ω : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.of fun _ _ ↦ 1
  let b := stdBasis ω
  let u : OfMatrix ω := b 0 + b 1 + b 2
  have hu012 : u 0 = 1 ∧ u 1 = 1 ∧ u 2 = 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [u, b, ofMatrix_add_apply, stdBasis_apply]
  have hu_ne : u ≠ 0 := by
    intro h0
    have h00 := congrFun h0 0
    rw [hu012.1, ofMatrix_zero_apply] at h00
    exact one_ne_zero h00
  have hu_smul0 : ∀ a : ZMod 2, a • u = 0 → a = 0 := fun a ha ↦ by
    have h0 := congrFun ha 0
    rw [ofMatrix_smul_apply, hu012.1, mul_one, ofMatrix_zero_apply] at h0
    exact h0
  obtain ⟨hu_idem, hfin⟩ := charTwo_fin3_hfin ω rfl b rfl u rfl
  refine ⟨u, hu_idem, hfin, ?_⟩
  rintro ⟨T, c, hc, hval, huT⟩
  let u₀ : T := ⟨u, huT⟩
  have hex_v1 : ∃ v₁ : T, v₁ ≠ u₀ := by
    by_contra h
    push Not at h
    have hb0_mem : b 0 ∈ Submodule.span (ZMod 2) {u} := by
      have hspan : b 0 ∈ Submodule.span (ZMod 2) (Set.range c) := c.span_eq.symm ▸ Submodule.mem_top
      have hle : Submodule.span (ZMod 2) (Set.range c) ≤ Submodule.span (ZMod 2) {u} := by
        rw [Submodule.span_le]
        rintro _ ⟨v, rfl⟩
        rw [h v, hval u₀]
        exact Submodule.mem_span_singleton_self u
      exact hle hspan
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hb0_mem
    have h0 : a * 1 = 1 := by
      have h' := congrFun ha 0
      simpa [b, stdBasis_apply, ofMatrix_smul_apply, hu012.1] using h'
    have h1 : a * 1 = 0 := by
      have h' := congrFun ha 1
      simpa [b, stdBasis_apply, ofMatrix_smul_apply, hu012.2.1] using h'
    exact one_ne_zero (h0.symm.trans h1)
  obtain ⟨v₁, hv₁u⟩ := hex_v1
  have hex_v2 : ∃ v₂ : T, v₂ ≠ u₀ ∧ v₂ ≠ v₁ := by
    by_contra h
    push Not at h
    have hmem4 : ∀ z : OfMatrix ω,
        z = 0 ∨ z = u ∨ z = c v₁ ∨ z = u + c v₁ := fun z ↦ by
      have hz : z ∈ (ZMod 2 ∙ u) ⊔ (ZMod 2 ∙ c v₁) := by
        have hspan : z ∈ Submodule.span (ZMod 2) (Set.range c) := c.span_eq.symm ▸ Submodule.mem_top
        have hle : Submodule.span (ZMod 2) (Set.range c) ≤ (ZMod 2 ∙ u) ⊔ (ZMod 2 ∙ c v₁) := by
          rw [Submodule.span_le]
          rintro _ ⟨v, rfl⟩
          rcases eq_or_ne v u₀ with rfl | hvu
          · rw [hval u₀]
            exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self u)
          · rw [h v hvu]
            exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self (c v₁))
        exact hle hspan
      obtain ⟨z₁, hz₁, z₂, hz₂, hsum⟩ := Submodule.mem_sup.mp hz
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz₁
      obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hz₂
      rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one d with rfl | rfl
      · exact Or.inl (by simpa using hsum.symm)
      · exact Or.inr (Or.inr (Or.inl (by simpa using hsum.symm)))
      · exact Or.inr (Or.inl (by simpa using hsum.symm))
      · exact Or.inr (Or.inr (Or.inr (by simpa using hsum.symm)))
    have hb_mem2 : ∀ i : Fin 3, b i = c v₁ ∨ b i = u + c v₁ := fun i ↦ by
      rcases hmem4 (b i) with hi | hi | hi | hi
      · exfalso
        have h' := congrFun hi i
        simp [b, stdBasis_apply, ofMatrix_zero_apply] at h'
      · exfalso
        have h' := congrFun hi (i + 1)
        fin_cases i <;> simp [b, stdBasis_apply, hu012.1, hu012.2.1, hu012.2.2] at h'
      · exact Or.inl hi
      · exact Or.inr hi
    rcases hb_mem2 0 with h0 | h0 <;>
      rcases hb_mem2 1 with h1 | h1 <;>
      rcases hb_mem2 2 with h2 | h2
    all_goals
      first
      | (have h' := congrFun (h0.trans h1.symm) 0; simp [b, stdBasis_apply] at h')
      | (have h' := congrFun (h0.trans h2.symm) 0; simp [b, stdBasis_apply] at h')
      | (have h' := congrFun (h1.trans h2.symm) 1; simp [b, stdBasis_apply] at h')
  obtain ⟨v₂, hv₂u, hv₁₂⟩ := hex_v2
  have hv₁₂' : v₁ ≠ v₂ := hv₁₂.symm
  have hmul_formula : ∀ x y : OfMatrix ω,
      x * y = (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) • u := fun x y ↦ funext fun j ↦ by
    rw [ofMatrix_mul_apply, Fin.sum_univ_three, ofMatrix_smul_apply]
    fin_cases j <;>
      simp [u, b, ω, ofMatrix_add_apply, stdBasis_apply]
  have hortho_u : ∀ v : T, v ≠ u₀ → (c v : Fin 3 → ZMod 2) 0 + (c v : Fin 3 → ZMod 2) 1 +
      (c v : Fin 3 → ZMod 2) 2 = 0 := fun v hvu ↦ by
    have hu_eq : u = c u₀ := (hval u₀).symm
    have hmul0 : u * c v = 0 := by
      rw [hu_eq]
      exact (isNaturalBasis_iff c).mp hc u₀ v hvu.symm
    rw [hmul_formula u (c v)] at hmul0
    have hcoef := hu_smul0 _ hmul0
    simpa [hu012.1, hu012.2.1, hu012.2.2] using hcoef
  have hmul12 : c v₁ * c v₂ = 0 := (isNaturalBasis_iff c).mp hc v₁ v₂ hv₁₂'
  rw [hmul_formula (c v₁) (c v₂)] at hmul12
  have hdot0 := hu_smul0 _ hmul12
  exact zmod2_fin3_ortho_ne_zero (c v₁) (c v₂)
    (c.ne_zero v₁) (c.ne_zero v₂) (c.injective.ne hv₁₂')
    (hortho_u v₁ hv₁u) (hortho_u v₂ hv₂u) hdot0

private theorem isComplete_real_witness_aux (ω : Matrix (Fin 2) (Fin 2) ℝ)
    (hω : ω = Matrix.of fun _ j ↦ if j = 0 then 1 else 0) :
    IsComplete ℝ (OfMatrix ω) := by
  classical
  let E := OfMatrix ω
  let b := stdBasis ω
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  refine ⟨isEvolutionAlgebra_ofMatrix ω, fun S ↦ ?_⟩
  have : FiniteDimensional ℝ S := FiniteDimensional.of_injective S.toSubmodule.subtype
    Subtype.coe_injective
  have hle2 : Module.finrank ℝ S ≤ 2 := by
    have h := Submodule.finrank_le S.toSubmodule
    rw [finrank_ofMatrix, Fintype.card_fin] at h
    exact h
  rcases Nat.lt_trichotomy (Module.finrank ℝ S) 1 with h0 | h1 | hgt
  · have hfin0 : Module.finrank ℝ S = 0 := by omega
    have hbot : S.toSubmodule = ⊥ := Submodule.finrank_eq_zero.mp hfin0
    let bS : Module.Basis (∅ : Set S) ℝ S :=
      Module.Basis.mk (v := fun x : (∅ : Set S) ↦ x.val)
        (by exact (fun l₁ l₂ _ ↦ Finsupp.ext fun x ↦ absurd x.property (Set.notMem_empty _) :
          Function.Injective (Finsupp.linearCombination ℝ (fun x : (∅ : Set S) ↦ x.val))))
        (fun y _ ↦ by
          have hy0 : y = 0 := Subtype.ext ((Submodule.mem_bot ℝ).mp (hbot ▸ y.property))
          rw [hy0]; exact Submodule.zero_mem _)
    let eqB : Fin 2 ≃ Set.range b := Equiv.ofInjective b b.injective
    let bE : Module.Basis (Set.range b) ℝ E := b.reindex eqB
    refine ⟨∅, bS, fun x ↦ absurd x.property (Set.notMem_empty _), Set.range b, bE,
      fun x ↦ absurd x.property (Set.notMem_empty _), fun x y hxy ↦ ?_,
      fun x ↦ absurd x.property (Set.notMem_empty _), fun x ↦ absurd x.property
          (Set.notMem_empty _)⟩
    simp only [bE, Module.Basis.reindex_apply]
    exact (isNaturalBasis_iff b).mp (isNaturalBasis_stdBasis ω) _ _ (eqB.symm.injective.ne hxy)
  · have hS_ne : S.toSubmodule ≠ ⊥ := by
      rw [← Submodule.one_le_finrank_iff (R := ℝ)]
      exact h1.ge
    obtain ⟨v0, hv0_mem, hv0_ne⟩ := (Submodule.ne_bot_iff S.toSubmodule).mp hS_ne
    let vS : S := ⟨v0, hv0_mem⟩
    have hvS0 : vS ≠ 0 := fun h ↦ hv0_ne (congrArg Subtype.val h)
    have hvS_top : Submodule.span ℝ ({vS} : Set S) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      change Module.finrank ℝ (ℝ ∙ vS) = Module.finrank ℝ S
      rw [finrank_span_singleton hvS0, h1]
    have hvS_span : ∀ w : S, ∃ c : ℝ, c • vS = w := fun w ↦
      Submodule.mem_span_singleton.mp (hvS_top ▸ Submodule.mem_top)
    let v : E := vS.val
    have hv0 : v ≠ 0 := hv0_ne
    let x : ℝ := v 0
    let y : ℝ := v 1
    have hxy_ne : x ^ 2 + y ^ 2 ≠ 0 := by
      intro h
      have hx0 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      have hy0 : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      apply hv0
      funext j; fin_cases j
      · exact hx0
      · exact hy0
    let w : E := (ofMatrixEquiv ω).symm ![-y, x]
    have hw0 : w 0 = -y := rfl
    have hw1 : w 1 = x := rfl
    have hvw_mul : v * w = 0 := funext fun j ↦ by
      rw [ofMatrix_mul_apply, Fin.sum_univ_two, ofMatrix_zero_apply]
      fin_cases j
      · simp [v, w, x, y, hω]; ring
      · simp [v, w, x, y, hω]
    have hvw_li : LinearIndependent ℝ ![v, w] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h0 := congrFun hg 0
      have h1' := congrFun hg 1
      rw [Fin.sum_univ_two] at h0 h1'
      have h0' : g 0 * x + g 1 * (-y) = 0 := by
        rw [ofMatrix_add_apply, ofMatrix_smul_apply, ofMatrix_smul_apply,
          ofMatrix_zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_zero, hw0] at h0
        exact h0
      have h1'' : g 0 * y + g 1 * x = 0 := by
        rw [ofMatrix_add_apply, ofMatrix_smul_apply, ofMatrix_smul_apply,
          ofMatrix_zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_zero, hw1] at h1'
        exact h1'
      have hg0 : g 0 = 0 := by
        have hcomb : (x ^ 2 + y ^ 2) * g 0 = 0 := by
          calc (x ^ 2 + y ^ 2) * g 0
              = x * (g 0 * x + g 1 * (-y)) + y * (g 0 * y + g 1 * x) := by ring
            _ = x * 0 + y * 0 := by rw [h0', h1'']
            _ = 0 := by ring
        exact (mul_eq_zero.mp hcomb).resolve_left hxy_ne
      have hg1 : g 1 = 0 := by
        have hcomb : (x ^ 2 + y ^ 2) * g 1 = 0 := by
          calc (x ^ 2 + y ^ 2) * g 1
              = (-y) * (g 0 * x + g 1 * (-y)) + x * (g 0 * y + g 1 * x) := by ring
            _ = (-y) * 0 + x * 0 := by rw [h0', h1'']
            _ = 0 := by ring
        exact (mul_eq_zero.mp hcomb).resolve_left hxy_ne
      fin_cases i
      · exact hg0
      · exact hg1
    let c2 : Module.Basis (Fin 2) ℝ E :=
      basisOfLinearIndependentOfCardEqFinrank hvw_li
        (by rw [Fintype.card_fin, finrank_ofMatrix, Fintype.card_fin])
    have hc2_0 : c2 0 = v := by simp [c2, coe_basisOfLinearIndependentOfCardEqFinrank]
    have hc2_1 : c2 1 = w := by simp [c2, coe_basisOfLinearIndependentOfCardEqFinrank]
    have hc2_nat : IsNaturalBasis c2 := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · change c2 0 * c2 1 = 0; rw [hc2_0, hc2_1]; exact hvw_mul
      · change c2 1 * c2 0 = 0; rw [hc2_1, hc2_0, mul_comm]; exact hvw_mul
      · exact (hij rfl).elim
    let eqT : Fin 2 ≃ Set.range c2 := Equiv.ofInjective c2 c2.injective
    let c : Module.Basis (Set.range c2) ℝ E := c2.reindex eqT
    let bS : Module.Basis ({vS} : Set S) ℝ S :=
      Module.Basis.mk (v := fun z : ({vS} : Set S) ↦ z.val)
        (by
          rw [Fintype.linearIndependent_iff]
          intro g hg ⟨z, hz⟩
          subst hz
          have hg0 : g ⟨vS, Set.mem_singleton vS⟩ • vS = 0 := by
            simpa using hg
          exact (smul_eq_zero.mp hg0).resolve_right hvS0)
        (fun w _ ↦ by
          obtain ⟨r, rfl⟩ := hvS_span w
          exact Submodule.smul_mem _ r (Submodule.subset_span ⟨⟨vS, Set.mem_singleton vS⟩, rfl⟩))
    let vT : Set.range c2 := ⟨v, ⟨0, hc2_0⟩⟩
    refine ⟨{vS}, bS, fun z₁ z₂ hz ↦ (hz (Subtype.ext (z₁.property.trans z₂.property.symm))).elim,
      Set.range c2, c, fun _ ↦ vT, fun z₁ z₂ hz ↦ ?_,
      fun z₁ z₂ _ ↦ Subtype.ext (z₁.property.trans z₂.property.symm), fun z ↦ ?_⟩
    · simp only [c, Module.Basis.reindex_apply]
      exact (isNaturalBasis_iff c2).mp hc2_nat _ _ (eqT.symm.injective.ne hz)
    · have hz_eq : z = ⟨vS, Set.mem_singleton vS⟩ := Subtype.ext z.property
      subst hz_eq
      change (bS ⟨vS, Set.mem_singleton vS⟩ : E) = c vT
      have hbS_val : bS ⟨vS, Set.mem_singleton vS⟩ = vS := by dsimp [bS]; rw [Module.Basis.coe_mk]
      rw [hbS_val, Module.Basis.reindex_apply]
      exact (congrArg Subtype.val (eqT.apply_symm_apply vT)).symm
  · have hfin2 : Module.finrank ℝ S = 2 := by omega
    have htop : S.toSubmodule = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        (by change Module.finrank ℝ S = Module.finrank ℝ E
            rw [hfin2, finrank_ofMatrix, Fintype.card_fin])
    have hbS_mem : ∀ i : Fin 2, b i ∈ S := fun i ↦ by
      rw [← NonUnitalSubalgebra.mem_toSubmodule, htop]
      exact Submodule.mem_top
    let bS2 : Module.Basis (Fin 2) ℝ S :=
      Module.Basis.mk (v := fun i : Fin 2 ↦ (⟨b i, hbS_mem i⟩ : S))
        (LinearIndependent.of_comp S.toSubmodule.subtype b.linearIndependent)
        (fun ⟨y, hy⟩ _ ↦ by
          have hy_span : y ∈ Submodule.span ℝ (Set.range b) := by
            rw [b.span_eq]; exact Submodule.mem_top
          obtain ⟨c, hc_eq⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy_span
          rw [Finsupp.sum_fintype c (fun i a ↦ a • b i) (fun i ↦ zero_smul ℝ (b i))] at hc_eq
          have hsum_eq : (⟨y, hy⟩ : S) = ∑ i : Fin 2, c i • (⟨b i, hbS_mem i⟩ : S) := by
            apply Subtype.ext; simpa using hc_eq.symm
          rw [hsum_eq]
          exact Submodule.sum_mem _ fun i _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    let eqU : Fin 2 ≃ Set.range bS2 := Equiv.ofInjective bS2 bS2.injective
    let eqT : Fin 2 ≃ Set.range b := Equiv.ofInjective b b.injective
    let bS : Module.Basis (Set.range bS2) ℝ S := bS2.reindex eqU
    let c : Module.Basis (Set.range b) ℝ E := b.reindex eqT
    refine ⟨Set.range bS2, bS, fun z₁ z₂ hz ↦ ?_, Set.range b, c,
      fun z ↦ eqT (eqU.symm z), fun z₁ z₂ hz ↦ ?_,
      eqT.injective.comp eqU.symm.injective, fun z ↦ ?_⟩
    · apply Subtype.ext
      simp only [MulMemClass.coe_mul, ZeroMemClass.coe_zero, bS, Module.Basis.reindex_apply,
        bS2, Module.Basis.coe_mk]
      exact (isNaturalBasis_iff b).mp (isNaturalBasis_stdBasis ω) _ _ (eqU.symm.injective.ne hz)
    · simp only [c, Module.Basis.reindex_apply]
      exact (isNaturalBasis_iff b).mp (isNaturalBasis_stdBasis ω) _ _ (eqT.symm.injective.ne hz)
    · simp only [bS, c, Module.Basis.reindex_apply, Equiv.symm_apply_apply, bS2,
        Module.Basis.coe_mk]

private theorem not_linearIndependent_mul_self_real_aux (ω : Matrix (Fin 2) (Fin 2) ℝ)
    (hω : ω = Matrix.of fun _ j ↦ if j = 0 then 1 else 0) :
    ¬ LinearIndependent ℝ
      (fun i : {i : Fin 2 // stdBasis ω i * stdBasis ω i ≠ 0} ↦
        stdBasis ω i.val * stdBasis ω i.val) := by
  classical
  let b := stdBasis ω
  have hsq : ∀ i : Fin 2, b i * b i = b 0 := fun i ↦ funext fun j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [b, hω, ofMatrix_mul_apply, stdBasis_apply]
  intro hli
  have hb0_ne : b 0 * b 0 ≠ 0 := by rw [hsq 0]; exact b.ne_zero 0
  have hb1_ne : b 1 * b 1 ≠ 0 := by rw [hsq 1]; exact b.ne_zero 0
  let i₀ : {i : Fin 2 // b i * b i ≠ 0} := ⟨0, hb0_ne⟩
  let i₁ : {i : Fin 2 // b i * b i ≠ 0} := ⟨1, hb1_ne⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by
    have h01 : (0 : Fin 2) = 1 := congrArg Subtype.val h
    exact absurd h01 (by decide)
  have hsum : ∑ i ∈ ({i₀, i₁} : Finset {i : Fin 2 // b i * b i ≠ 0}),
      (if i = i₀ then (1 : ℝ) else -1) • (b i.val * b i.val) = 0 := by
    have hi₀ : i₀.val = 0 := rfl
    have hi₁ : i₁.val = 1 := rfl
    rw [Finset.sum_pair hi₀₁]
    simp [hi₀₁.symm, hi₀, hi₁, hsq 0, hsq 1]
  have hcoef := linearIndependent_iff'.mp hli {i₀, i₁}
    (fun i ↦ if i = i₀ then (1 : ℝ) else -1) hsum i₀ (Finset.mem_insert_self _ _)
  simp at hcoef

/-- The 2-dimensional real evolution algebra with `e₀² = e₁² = e₀` is complete over `ℝ`, while
its nonzero basis squares `e₀²` and `e₁²` are linearly dependent (showing sharpness of
`[IsAlgClosed K]` in `IsComplete.linearIndependent_mul_self_of_ne_zero`). -/
theorem exists_isComplete_not_linearIndependent_mul_self_real :
    IsComplete ℝ (OfMatrix (Matrix.of fun (_ j : Fin 2) ↦ if j = 0 then (1 : ℝ) else 0)) ∧
      ¬ LinearIndependent ℝ
        (fun i : {i : Fin 2 //
            stdBasis (Matrix.of fun (_ j : Fin 2) ↦ if j = 0 then (1 : ℝ) else 0) i *
            stdBasis (Matrix.of fun (_ j : Fin 2) ↦ if j = 0 then (1 : ℝ) else 0) i ≠ 0} ↦
          stdBasis (Matrix.of fun (_ j : Fin 2) ↦ if j = 0 then (1 : ℝ) else 0) i.val *
          stdBasis (Matrix.of fun (_ j : Fin 2) ↦ if j = 0 then (1 : ℝ) else 0) i.val) :=
  ⟨isComplete_real_witness_aux _ rfl, not_linearIndependent_mul_self_real_aux _ rfl⟩

/-- The 3-dimensional evolution algebra `OfMatrix (nonEvolutionSubalgMatrix ℚ)` is not complete
over `ℚ`, since its 2-dimensional subalgebra `nonEvolutionSubalg ℚ` admits no natural basis. -/
theorem not_isComplete_ofMatrix_nonEvolutionSubalgMatrix_rat :
    ¬ IsComplete ℚ (OfMatrix (nonEvolutionSubalgMatrix ℚ)) := by
  intro hcomp
  obtain ⟨_, bS, hbS, _⟩ := hcomp.exists_naturalBasis_extension (nonEvolutionSubalg ℚ)
  exact not_isEvolutionAlgebra_nonEvolutionSubalg ℚ (IsEvolutionAlgebra.of_basis bS hbS)

end Witnesses

end EvolutionAlgebra
