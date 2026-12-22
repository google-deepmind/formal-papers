module

public import PaperLib.Computability.EffectiveAlgebra.Presentation
public import Mathlib.GroupTheory.FinitelyPresentedGroup

import PaperLib.GroupTheory.Presentation.ClaphamEmbedding.CenterRopeTrick
import PaperLib.GroupTheory.Presentation.ClaphamEmbedding.CountableReduction
import PaperLib.GroupTheory.Presentation.ClaphamEmbedding.DecidableBenign
import Mathlib.GroupTheory.Subgroup.Center
import TauCeti.Computability.RE

/-!
# Word-Problem and Center-Preserving Embeddings into Finitely Presented Groups

This module formalizes, unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), the computability-theoretic foundations, converse necessity obstructions, base cases,
hypothesis-sharpness counterexample, and Ould Houcine's and Clapham's theorems for center-preserving
and word-problem-preserving embeddings of countably presented groups into finitely presented groups:

1. **Foundations and Converse Necessity**:
   - Generator-commutator characterization of center membership in a presented group
     (`PresentedGroup.mem_center_mk_iff_forall_of`).
   - Decidability (`ComputablePred`) and computable enumerability (`REPred`) of center membership
     in any finitely generated presentation with solvable word problem
     (`PresentedGroup.computablePred_mem_center_of_finite`,
     `PresentedGroup.rePred_mem_center_of_finite`).
   - Converse word-problem descent along any injective group homomorphism lifting computably to
     generating words (`PresentedGroup.hasSolvableWordProblem_of_computable_embedding`) and
     converse center-membership decidability along any center-preserving computable embedding into a
     finitely generated presentation with solvable word problem
     (`PresentedGroup.computablePred_mem_center_of_center_preserving_embedding`).
   - Finite presentability of `PresentedGroup (S : Set (FreeGroup (Fin m)))` for every
     `S : Finset (FreeGroup (Fin m))` (`PresentedGroup.isFinitelyPresented_of_finset`).
2. **Base Cases and Hypothesis-Sharpness Counterexample**:
   - Unconditional identity-embedding witness for every finite relator set
     `S₀ : Finset (FreeGroup (Fin n))` with solvable word problem
     (`PresentedGroup.exists_finitelyPresented_embedding_of_finset`).
   - Unconditional word-problem solvability for every free presentation `∅ : Set (FreeGroup α)` on
     a `Primcodable` alphabet (`PresentedGroup.hasSolvableWordProblem_empty`), together with a
     concrete non-abelian witness on the rank-`2` free group `FreeGroup (Fin 2)` proving
     nontriviality, non-commutativity of the generators, and a center- and
     word-problem-preserving finitely presented embedding
     (`PresentedGroup.exists_finitelyPresented_embedding_freeGroup_fin_two`).
   - Hypothesis-sharpness counterexample on the c.e. diagonal-halting presentation
     `PresentedGroup.natGenRelators Nat.Partrec.diagonalHaltingSet`, refuting the existence of any
     computable injective embedding into a finitely presented group with solvable word problem when
     the solvable-word-problem hypothesis is dropped
     (`PresentedGroup.not_exists_solvableWP_embedding_diagonalHaltingSet`).
3. **Ould Houcine's and Clapham's Embedding Theorems**:
   - **Ould Houcine's Center- and Word-Problem-Preserving Embedding Theorem**
     (`PresentedGroup.ouldHoucine_exists_finitelyPresented_embedding_preserving_center`,
     Ould Houcine 2007, *J. Algebra* **307**, 1–23, Theorems I and II): every presentation
     `rels : Set (FreeGroup α)` over `[Primcodable α]` with solvable word problem and decidable
     center membership embeds computably into a finitely presented group
     `PresentedGroup (S : Set (FreeGroup (Fin m)))` with solvable word problem via an embedding `ι`
     satisfying `(Subgroup.center (PresentedGroup rels)).map ι = Subgroup.center _`.
   - **Clapham–Ould Houcine Theorem for Finitely Generated Groups**
     (`PresentedGroup.clapham_exists_finitelyPresented_embedding_of_finite`, Clapham 1967,
     *Proc. London Math. Soc.* (3) **17**, 419–430; Ould Houcine 2007, Theorem II): when `α` is
     finite, decidability of center membership holds automatically from `HasSolvableWordProblem`,
     yielding a center- and word-problem-preserving finitely presented embedding from
     `HasSolvableWordProblem rels` alone.
   - **Exact Equivalence Characterization**
     (`PresentedGroup.exists_finitelyPresented_embedding_preserving_center_iff`): a presentation on
     `[Primcodable α]` has both solvable word problem and decidable center membership if and only if
     it admits a center-preserving computable embedding into a finitely presented group with
     solvable word problem.

## Main declarations

* `PresentedGroup.mem_center_mk_iff_forall_of`,
  `PresentedGroup.computablePred_mem_center_of_finite`,
  `PresentedGroup.rePred_mem_center_of_finite`.
* `PresentedGroup.hasSolvableWordProblem_of_computable_embedding`,
  `PresentedGroup.computablePred_mem_center_of_center_preserving_embedding`,
  `PresentedGroup.isFinitelyPresented_of_finset`.
* `PresentedGroup.exists_finitelyPresented_embedding_of_finset`,
  `PresentedGroup.hasSolvableWordProblem_empty`,
  `PresentedGroup.nontrivial_presentedGroup_empty_fin_two`,
  `PresentedGroup.exists_finitelyPresented_embedding_freeGroup_fin_two`,
  `PresentedGroup.not_exists_solvableWP_embedding_diagonalHaltingSet`.
* `PresentedGroup.ouldHoucine_exists_finitelyPresented_embedding_preserving_center`,
  `PresentedGroup.clapham_exists_finitelyPresented_embedding_of_finite`,
  `PresentedGroup.exists_finitelyPresented_embedding_preserving_center_iff`.

## References

* Isaac Goldbring, *Computable presentations of reduced group C*-algebras of groups with the
  rapid decay property*, arXiv:2610.05990 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v

namespace PresentedGroup

/-! ### 1. Foundations, Converse Necessity, Base Cases, and Sharpness Counterexamples -/

section CenterGenerators

/-- An element `mk rels w` lies in the center `Subgroup.center (PresentedGroup rels)` if and only if
its commutator `w * FreeGroup.of a * w⁻¹ * (FreeGroup.of a)⁻¹` vanishes in `PresentedGroup rels` for
every generator `a : α`. -/
theorem mem_center_mk_iff_forall_of {α : Type*} {rels : Set (FreeGroup α)} {w : FreeGroup α} :
    mk rels w ∈ Subgroup.center (PresentedGroup rels) ↔
      ∀ a : α, mk rels (w * FreeGroup.of a * w⁻¹ * (FreeGroup.of a)⁻¹) = 1 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hc a
    have hca : mk rels (FreeGroup.of a) * mk rels w = mk rels w * mk rels (FreeGroup.of a) :=
      hc (mk rels (FreeGroup.of a))
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, ← hca]
    group
  · intro ha g
    let C : Subgroup (PresentedGroup rels) :=
      { carrier := {x : PresentedGroup rels | x * mk rels w = mk rels w * x}
        one_mem' := by simp
        mul_mem' := fun {x y} hx hy ↦ by
          calc (x * y) * mk rels w
              = x * (y * mk rels w) := mul_assoc x y _
            _ = x * (mk rels w * y) := by rw [hy]
            _ = (x * mk rels w) * y := (mul_assoc x _ y).symm
            _ = (mk rels w * x) * y := by rw [hx]
            _ = mk rels w * (x * y) := mul_assoc _ x y
        inv_mem' := fun {x} hx ↦ by
          calc x⁻¹ * mk rels w
              = x⁻¹ * (mk rels w * x) * x⁻¹ := by group
            _ = x⁻¹ * (x * mk rels w) * x⁻¹ := by rw [← hx]
            _ = mk rels w * x⁻¹ := by group }
    refine generated_by rels C (fun a ↦ ?_) g
    change PresentedGroup.of a * mk rels w = mk rels w * PresentedGroup.of a
    have h1 := ha a
    rw [map_mul, map_mul, map_mul, map_inv, map_inv] at h1
    change mk rels w * PresentedGroup.of a * (mk rels w)⁻¹ * (PresentedGroup.of a)⁻¹ = 1 at h1
    have h2 := congrArg (· * (PresentedGroup.of a * mk rels w)) h1
    simpa [mul_assoc] using h2.symm

end CenterGenerators

section FiniteCenterDecidability

private lemma computablePred_forall_commutator_list {α : Type*} [Primcodable α]
    {rels : Set (FreeGroup α)} (hWP : HasSolvableWordProblem rels) :
    ∀ L : List α, ComputablePred fun w : FreeGroup α ↦
      ∀ a ∈ L, mk rels (w * FreeGroup.of a * w⁻¹ * (FreeGroup.of a)⁻¹) = 1
  | [] => (Computable.computablePred (p := fun _ : FreeGroup α ↦ True)
      (Computable.const true)).of_eq fun _ ↦ by simp
  | a :: L => by
    have hcomm : Computable fun w : FreeGroup α ↦
        w * FreeGroup.of a * w⁻¹ * (FreeGroup.of a)⁻¹ :=
      ((Computable.id.mul (Computable.const (FreeGroup.of a))).mul Computable.id.inv).mul
        (Computable.const (FreeGroup.of a)⁻¹)
    have hhead : ComputablePred fun w : FreeGroup α ↦
        mk rels (w * FreeGroup.of a * w⁻¹ * (FreeGroup.of a)⁻¹) = 1 :=
      ComputablePred.computable_of_manyOneReducible ⟨_, hcomm, fun _ ↦ Iff.rfl⟩
        (hasSolvableWordProblem_iff.mp hWP)
    exact (hhead.and (computablePred_forall_commutator_list hWP L)).of_eq fun w ↦ by
      simp [List.mem_cons, forall_eq_or_imp]

/-- In any presentation `rels : Set (FreeGroup α)` on a finite `Primcodable` alphabet `α` with
solvable word problem, membership in the center `Subgroup.center (PresentedGroup rels)` is
decidable (`ComputablePred`) on `FreeGroup α`. -/
theorem computablePred_mem_center_of_finite {α : Type*} [Finite α] [Primcodable α]
    {rels : Set (FreeGroup α)} (hWP : HasSolvableWordProblem rels) :
    ComputablePred fun w : FreeGroup α ↦
      mk rels w ∈ Subgroup.center (PresentedGroup rels) := by
  let _ : Fintype α := Fintype.ofFinite α
  let L : List α := (Finset.univ : Finset α).toList
  have hmem : ∀ a : α, a ∈ L := fun a ↦ Finset.mem_toList.mpr (Finset.mem_univ a)
  refine (computablePred_forall_commutator_list hWP L).of_eq fun w ↦ ?_
  rw [mem_center_mk_iff_forall_of]
  exact ⟨fun h a ↦ h a (hmem a), fun h a _ ↦ h a⟩

/-- In any presentation `rels : Set (FreeGroup α)` on a finite `Primcodable` alphabet `α` with
solvable word problem, membership in the center `Subgroup.center (PresentedGroup rels)` is
computably enumerable (`REPred`) on `FreeGroup α`. -/
theorem rePred_mem_center_of_finite {α : Type*} [Finite α] [Primcodable α]
    {rels : Set (FreeGroup α)} (hWP : HasSolvableWordProblem rels) :
    REPred fun w : FreeGroup α ↦
      mk rels w ∈ Subgroup.center (PresentedGroup rels) :=
  (computablePred_mem_center_of_finite hWP).to_re

end FiniteCenterDecidability

section ConverseNecessity

/-- **Converse Word-Problem Descent**: if `ι : PresentedGroup rels₁ →* PresentedGroup rels₂` is an
injective group homomorphism intertwined with a computable word homomorphism
`φ : FreeGroup α →* FreeGroup β` (`∀ w, ι (mk rels₁ w) = mk rels₂ (φ w)`), and `rels₂` has solvable
word problem, then `rels₁` has solvable word problem. -/
theorem hasSolvableWordProblem_of_computable_embedding {α : Type u} {β : Type v}
    [Primcodable α] [Primcodable β] {rels₁ : Set (FreeGroup α)} {rels₂ : Set (FreeGroup β)}
    {φ : FreeGroup α →* FreeGroup β} {ι : PresentedGroup rels₁ →* PresentedGroup rels₂}
    (hφ : Computable φ) (hι : Function.Injective ι)
    (hcomm : ∀ w : FreeGroup α, ι (mk rels₁ w) = mk rels₂ (φ w))
    (hWP₂ : HasSolvableWordProblem rels₂) : HasSolvableWordProblem rels₁ := by
  rw [hasSolvableWordProblem_iff] at hWP₂ ⊢
  refine ComputablePred.computable_of_manyOneReducible ⟨φ, hφ, fun w ↦ ?_⟩ hWP₂
  rw [← hcomm w, map_eq_one_iff ι hι]

/-- **Converse Center-Decidability Descent**: if `ι : PresentedGroup rels₁ →* PresentedGroup rels₂`
is an injective group homomorphism into a finitely generated presentation (`[Finite β]`) with
solvable word problem, intertwined with a computable homomorphism `φ : FreeGroup α →* FreeGroup β`,
and `ι` maps the center of `PresentedGroup rels₁` onto the center of `PresentedGroup rels₂`
(`(Subgroup.center (PresentedGroup rels₁)).map ι = Subgroup.center (PresentedGroup rels₂)`), then
center membership `{w : FreeGroup α | mk rels₁ w ∈ Subgroup.center (PresentedGroup rels₁)}` is
decidable (`ComputablePred`). -/
theorem computablePred_mem_center_of_center_preserving_embedding {α : Type u} {β : Type v}
    [Primcodable α] [Finite β] [Primcodable β]
    {rels₁ : Set (FreeGroup α)} {rels₂ : Set (FreeGroup β)}
    {φ : FreeGroup α →* FreeGroup β} {ι : PresentedGroup rels₁ →* PresentedGroup rels₂}
    (hφ : Computable φ) (hι : Function.Injective ι)
    (hcomm : ∀ w : FreeGroup α, ι (mk rels₁ w) = mk rels₂ (φ w))
    (hZ : (Subgroup.center (PresentedGroup rels₁)).map ι =
      Subgroup.center (PresentedGroup rels₂))
    (hWP₂ : HasSolvableWordProblem rels₂) :
    ComputablePred fun w : FreeGroup α ↦
      mk rels₁ w ∈ Subgroup.center (PresentedGroup rels₁) := by
  have hCenter₂ : ComputablePred fun v : FreeGroup β ↦
      mk rels₂ v ∈ Subgroup.center (PresentedGroup rels₂) :=
    computablePred_mem_center_of_finite hWP₂
  refine ComputablePred.computable_of_manyOneReducible ⟨φ, hφ, fun w ↦ ?_⟩ hCenter₂
  dsimp only
  rw [← hcomm w, ← hZ, Subgroup.mem_map]
  exact ⟨fun hw ↦ ⟨mk rels₁ w, hw, rfl⟩, fun ⟨_, hx, hxeq⟩ ↦ (hι hxeq) ▸ hx⟩

/-- Every group `PresentedGroup (S : Set (FreeGroup (Fin m)))` presented by a finite set of relators
`S : Finset (FreeGroup (Fin m))` on `Fin m` is finitely presented. -/
theorem isFinitelyPresented_of_finset {m : ℕ} (S : Finset (FreeGroup (Fin m))) :
    Group.IsFinitelyPresented (PresentedGroup (S : Set (FreeGroup (Fin m)))) := by
  have _ : Finite (S : Set (FreeGroup (Fin m))) := S.finite_toSet.to_subtype
  infer_instance

end ConverseNecessity

section BaseCasesAndSharpness

/-- **Unconditional Finite-Presentation Base Case**: every group presented by a finite relator
`Finset` `S₀ : Finset (FreeGroup (Fin n))` with solvable word problem embeds (via the identity
homomorphism) into a finitely presented group `PresentedGroup (S : Set (FreeGroup (Fin m)))` with
solvable word problem while preserving the center. -/
theorem exists_finitelyPresented_embedding_of_finset {n : ℕ}
    (S₀ : Finset (FreeGroup (Fin n)))
    (hWP : HasSolvableWordProblem (S₀ : Set (FreeGroup (Fin n)))) :
    ∃ (m : ℕ) (S : Finset (FreeGroup (Fin m)))
      (φ : FreeGroup (Fin n) →* FreeGroup (Fin m))
      (ι : PresentedGroup (S₀ : Set (FreeGroup (Fin n))) →*
        PresentedGroup (S : Set (FreeGroup (Fin m)))),
      Computable φ ∧
      Function.Injective ι ∧
      (∀ w : FreeGroup (Fin n),
        ι (mk (S₀ : Set (FreeGroup (Fin n))) w) =
          mk (S : Set (FreeGroup (Fin m))) (φ w)) ∧
      (Subgroup.center (PresentedGroup (S₀ : Set (FreeGroup (Fin n))))).map ι =
        Subgroup.center (PresentedGroup (S : Set (FreeGroup (Fin m)))) ∧
      HasSolvableWordProblem (S : Set (FreeGroup (Fin m))) :=
  ⟨n, S₀, MonoidHom.id _, MonoidHom.id _, Computable.id, Function.injective_id,
    fun _ ↦ rfl, Subgroup.map_id _, hWP⟩

/-- **Unconditional Free-Group Word Problem**: for any `Primcodable` alphabet `α`, the empty-relator
presentation `∅ : Set (FreeGroup α)` has solvable word problem. -/
theorem hasSolvableWordProblem_empty {α : Type*} [Primcodable α] :
    HasSolvableWordProblem (∅ : Set (FreeGroup α)) := by
  rw [hasSolvableWordProblem_iff_computablePred_normalClosure]
  refine (Computable.id.computablePred_eq (Computable.const (1 : FreeGroup α))).of_eq fun w ↦ ?_
  rw [Subgroup.normalClosure_empty, Subgroup.mem_bot]
  rfl

/-- The presented free group `PresentedGroup (∅ : Set (FreeGroup (Fin 2)))` of rank `2` is
nontrivial (and non-abelian). -/
theorem nontrivial_presentedGroup_empty_fin_two :
    Nontrivial (PresentedGroup (∅ : Set (FreeGroup (Fin 2)))) := by
  refine ⟨⟨PresentedGroup.of (0 : Fin 2), 1, fun h ↦ ?_⟩⟩
  have h1 : FreeGroup.of (0 : Fin 2) ∈ Subgroup.normalClosure (∅ : Set (FreeGroup (Fin 2))) :=
    mk_eq_one_iff.mp h
  rw [Subgroup.normalClosure_empty, Subgroup.mem_bot] at h1
  exact FreeGroup.of_ne_one (0 : Fin 2) h1

/-- **Concrete Non-Abelian Base Witness**: the rank-`2` free presentation
`∅ : Set (FreeGroup (Fin 2))` is nontrivial and non-abelian, and unconditionally admits a
computable, injective, center-preserving, and word-problem-preserving embedding into a finitely
presented group with solvable word problem. -/
theorem exists_finitelyPresented_embedding_freeGroup_fin_two :
    Nontrivial (PresentedGroup (∅ : Set (FreeGroup (Fin 2)))) ∧
      PresentedGroup.of (rels := (∅ : Set (FreeGroup (Fin 2)))) 0 *
        PresentedGroup.of (rels := (∅ : Set (FreeGroup (Fin 2)))) 1 ≠
      PresentedGroup.of (rels := (∅ : Set (FreeGroup (Fin 2)))) 1 *
        PresentedGroup.of (rels := (∅ : Set (FreeGroup (Fin 2)))) 0 ∧
      ∃ (m : ℕ) (S : Finset (FreeGroup (Fin m)))
        (φ : FreeGroup (Fin 2) →* FreeGroup (Fin m))
        (ι : PresentedGroup (∅ : Set (FreeGroup (Fin 2))) →*
          PresentedGroup (S : Set (FreeGroup (Fin m)))),
        Computable φ ∧
        Function.Injective ι ∧
        (∀ w : FreeGroup (Fin 2),
          ι (mk (∅ : Set (FreeGroup (Fin 2))) w) =
            mk (S : Set (FreeGroup (Fin m))) (φ w)) ∧
        (Subgroup.center (PresentedGroup (∅ : Set (FreeGroup (Fin 2))))).map ι =
          Subgroup.center (PresentedGroup (S : Set (FreeGroup (Fin m)))) ∧
        HasSolvableWordProblem (S : Set (FreeGroup (Fin m))) := by
  refine ⟨nontrivial_presentedGroup_empty_fin_two, ?_, ?_⟩
  · intro hcomm
    have hmul : mk (∅ : Set (FreeGroup (Fin 2)))
        (FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹) = 1 := by
      rw [map_mul, map_mul, map_mul, map_inv, map_inv]
      change PresentedGroup.of 0 * PresentedGroup.of 1 *
        (PresentedGroup.of 0)⁻¹ * (PresentedGroup.of 1)⁻¹ = 1
      rw [hcomm]
      group
    have hmem := mk_eq_one_iff.mp hmul
    rw [Subgroup.normalClosure_empty, Subgroup.mem_bot] at hmem
    let σ₀ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let σ₁ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let ψ : FreeGroup (Fin 2) →* Equiv.Perm (Fin 3) :=
      FreeGroup.lift fun i ↦ if i = 0 then σ₀ else σ₁
    have hψ : ψ (FreeGroup.of 0 * FreeGroup.of 1 *
        (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹) = 1 := by
      rw [hmem, map_one]
    have hne : σ₀ * σ₁ * σ₀⁻¹ * σ₁⁻¹ ≠ 1 := by decide
    apply hne
    simpa only [ψ, map_mul, map_inv, FreeGroup.lift_apply_of, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide] using hψ
  · rw [← Finset.coe_empty (α := FreeGroup (Fin 2))]
    exact exists_finitelyPresented_embedding_of_finset (∅ : Finset (FreeGroup (Fin 2)))
      (by rw [Finset.coe_empty]; exact hasSolvableWordProblem_empty)

/-- **Hypothesis-Sharpness Counterexample**: the diagonal-halting generator presentation
`natGenRelators Nat.Partrec.diagonalHaltingSet` on `FreeGroup ℕ` is computably enumerable
(`REPred`), yet admits **no** computable injective embedding into any finitely presented group
`PresentedGroup (S : Set (FreeGroup (Fin m)))` with solvable word problem — demonstrating that the
`HasSolvableWordProblem` hypothesis in Ould Houcine's and Clapham's theorems cannot be relaxed to
mere computable enumerability of the relators. -/
theorem not_exists_solvableWP_embedding_diagonalHaltingSet :
    REPred (· ∈ natGenRelators Nat.Partrec.diagonalHaltingSet) ∧
      ¬ ∃ (m : ℕ) (S : Finset (FreeGroup (Fin m)))
          (φ : FreeGroup ℕ →* FreeGroup (Fin m))
          (ι : PresentedGroup (natGenRelators Nat.Partrec.diagonalHaltingSet) →*
            PresentedGroup (S : Set (FreeGroup (Fin m)))),
          Computable φ ∧
          Function.Injective ι ∧
          (∀ w : FreeGroup ℕ,
            ι (mk (natGenRelators Nat.Partrec.diagonalHaltingSet) w) =
              mk (S : Set (FreeGroup (Fin m))) (φ w)) ∧
          HasSolvableWordProblem (S : Set (FreeGroup (Fin m))) := by
  refine ⟨rePred_natGenRelators_iff.mpr PaperLib.Nat.Partrec.rePred_mem_diagonalHaltingSet, ?_⟩
  rintro ⟨m, S, φ, ι, hφ, hι, hcomm, hWPS⟩
  have hWP : HasSolvableWordProblem (natGenRelators Nat.Partrec.diagonalHaltingSet) :=
    hasSolvableWordProblem_of_computable_embedding hφ hι hcomm hWPS
  exact isOneOneComplete_mk_natGenRelators_diagonalHaltingSet.isManyOneComplete.not_computablePred
    (hasSolvableWordProblem_iff.mp hWP)

end BaseCasesAndSharpness

/-! ### 2. Ould Houcine's and Clapham's Center- and Word-Problem-Preserving Embedding Theorems -/

/-- **Ould Houcine's Center- and Word-Problem-Preserving Embedding Theorem** (A. Ould Houcine,
*Embeddings in finitely presented groups which preserve the center*, J. Algebra **307** (2007),
1–23, Theorems I and II; strengthening C. R. J. Clapham, *An embedding theorem for finitely
generated groups*, Proc. London Math. Soc. (3) **17** (1967), 419–430): every group presentation
`rels : Set (FreeGroup α)` on a `Primcodable` alphabet `α` with solvable word problem and decidable
center membership embeds into a finitely presented group
`PresentedGroup (S : Set (FreeGroup (Fin m)))` with solvable word problem via an injective
homomorphism `ι` lifted by a computable homomorphism `φ : FreeGroup α →* FreeGroup (Fin m)` and
satisfying `(Subgroup.center (PresentedGroup rels)).map ι = Subgroup.center _`. -/
theorem ouldHoucine_exists_finitelyPresented_embedding_preserving_center
    {α : Type u} [Primcodable α] (rels : Set (FreeGroup α))
    (hWP : HasSolvableWordProblem rels)
    (hCenter : ComputablePred fun w : FreeGroup α ↦
      mk rels w ∈ Subgroup.center (PresentedGroup rels)) :
    ∃ (m : ℕ) (S : Finset (FreeGroup (Fin m)))
      (φ : FreeGroup α →* FreeGroup (Fin m))
      (ι : PresentedGroup rels →* PresentedGroup (S : Set (FreeGroup (Fin m)))),
      Computable φ ∧
      Function.Injective ι ∧
      (∀ w : FreeGroup α,
        ι (mk rels w) = mk (S : Set (FreeGroup (Fin m))) (φ w)) ∧
      (Subgroup.center (PresentedGroup rels)).map ι =
        Subgroup.center (PresentedGroup (S : Set (FreeGroup (Fin m)))) ∧
      HasSolvableWordProblem (S : Set (FreeGroup (Fin m))) := by
  obtain ⟨rels₁, φ₁, ι₁, hφ₁, hι₁, hcomm₁, hZ₁, hWP₁⟩ :=
    PaperLib.ClaphamEmbedding.exists_fin_four_embedding_preserving_center rels hWP hCenter
  have hN₁ : PaperLib.ClaphamEmbedding.IsStronglyBenign (Subgroup.normalClosure rels₁) :=
    PaperLib.ClaphamEmbedding.isStronglyBenign_of_computablePred
      (hasSolvableWordProblem_iff_computablePred_normalClosure.mp hWP₁)
  have hZ₁_sb : PaperLib.ClaphamEmbedding.IsStronglyBenign
      ((Subgroup.center (PresentedGroup rels₁)).comap (mk rels₁)) :=
    PaperLib.ClaphamEmbedding.isStronglyBenign_of_computablePred
      (computablePred_mem_center_of_finite hWP₁)
  obtain ⟨m, S, φ₂, ι₂, hφ₂, hι₂, hcomm₂, hZ₂, hWP₂⟩ :=
    PaperLib.ClaphamEmbedding.exists_fp_embedding_preserving_center_of_stronglyBenign
      rels₁ hWP₁ hN₁ hZ₁_sb
  refine ⟨m, S, φ₂.comp φ₁, ι₂.comp ι₁, hφ₂.comp hφ₁, hι₂.comp hι₁, fun w ↦ ?_, ?_, hWP₂⟩
  · rw [MonoidHom.comp_apply, hcomm₁ w, hcomm₂ (φ₁ w), MonoidHom.comp_apply]
  · rw [← Subgroup.map_map, hZ₁, hZ₂]

/-- **Clapham–Ould Houcine Embedding Theorem for Finitely Generated Groups** (C. R. J. Clapham,
*Proc. London Math. Soc.* (3) **17** (1967), 419–430; A. Ould Houcine, *J. Algebra* **307** (2007),
1–23, Theorem II): every finitely generated presentation `rels : Set (FreeGroup α)` (`[Finite α]`,
`[Primcodable α]`) with solvable word problem embeds computably into a finitely presented group
`PresentedGroup (S : Set (FreeGroup (Fin m)))` with solvable word problem while preserving the
center. -/
theorem clapham_exists_finitelyPresented_embedding_of_finite
    {α : Type u} [Finite α] [Primcodable α] (rels : Set (FreeGroup α))
    (hWP : HasSolvableWordProblem rels) :
    ∃ (m : ℕ) (S : Finset (FreeGroup (Fin m)))
      (φ : FreeGroup α →* FreeGroup (Fin m))
      (ι : PresentedGroup rels →* PresentedGroup (S : Set (FreeGroup (Fin m)))),
      Computable φ ∧
      Function.Injective ι ∧
      (∀ w : FreeGroup α,
        ι (mk rels w) = mk (S : Set (FreeGroup (Fin m))) (φ w)) ∧
      (Subgroup.center (PresentedGroup rels)).map ι =
        Subgroup.center (PresentedGroup (S : Set (FreeGroup (Fin m)))) ∧
      HasSolvableWordProblem (S : Set (FreeGroup (Fin m))) :=
  ouldHoucine_exists_finitelyPresented_embedding_preserving_center rels hWP
    (computablePred_mem_center_of_finite hWP)

/-- **Exact Characterization of Center- and Word-Problem-Preserving Finitely Presented
Embeddability** (Ould Houcine 2007, Theorems I and II): a presentation `rels : Set (FreeGroup α)`
over `[Primcodable α]` has both solvable word problem and decidable center membership if and only if
it admits a computable, injective, center-preserving embedding into a finitely presented group
`PresentedGroup (S : Set (FreeGroup (Fin m)))` with solvable word problem. -/
theorem exists_finitelyPresented_embedding_preserving_center_iff
    {α : Type u} [Primcodable α] (rels : Set (FreeGroup α)) :
    (HasSolvableWordProblem rels ∧
      ComputablePred fun w : FreeGroup α ↦
        mk rels w ∈ Subgroup.center (PresentedGroup rels)) ↔
    ∃ (m : ℕ) (S : Finset (FreeGroup (Fin m)))
      (φ : FreeGroup α →* FreeGroup (Fin m))
      (ι : PresentedGroup rels →* PresentedGroup (S : Set (FreeGroup (Fin m)))),
      Computable φ ∧
      Function.Injective ι ∧
      (∀ w : FreeGroup α,
        ι (mk rels w) = mk (S : Set (FreeGroup (Fin m))) (φ w)) ∧
      (Subgroup.center (PresentedGroup rels)).map ι =
        Subgroup.center (PresentedGroup (S : Set (FreeGroup (Fin m)))) ∧
      HasSolvableWordProblem (S : Set (FreeGroup (Fin m))) :=
  ⟨fun ⟨hWP, hCenter⟩ ↦
      ouldHoucine_exists_finitelyPresented_embedding_preserving_center rels hWP hCenter,
   fun ⟨_, _, _, _, hφ, hι, hcomm, hZ, hWPS⟩ ↦
      ⟨hasSolvableWordProblem_of_computable_embedding hφ hι hcomm hWPS,
       computablePred_mem_center_of_center_preserving_embedding hφ hι hcomm hZ hWPS⟩⟩

end PresentedGroup

end
