module

public import Mathlib.Order.CompleteLattice.Defs
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.GaloisConnection.Defs

import Mathlib.Data.Fintype.Order
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Tactic.FinCases

/-!
# Poset-Valued Adjoint Functor Theorem

This module develops the poset-valued Adjoint Functor Theorem for maps `f : L → L'` (and duals
`u : L → L'`) from a complete lattice `L` into an arbitrary preorder or poset `L'` that need not
carry a complete-lattice structure, generalizing the complete-lattice criterion in
`PaperLib.Algebra.Order.InvolutiveQuantale`.

## Main declarations

- `Order.rightAdjointOfIsLUB`: candidate right adjoint `y ↦ sSup {x : L | f x ≤ y}` into a
  complete lattice `L`.
- `Order.monotone_of_forall_isLUB_sSup`, `Order.galoisConnection_rightAdjointOfIsLUB`,
  `Order.forall_isLUB_sSup_iff_exists_galoisConnection`,
  `Order.forall_isLUB_iff_exists_galoisConnection`,
  `Order.existsUnique_galoisConnection_right_of_isLUB`: a map `L → L'` from a complete lattice
  into a preorder preserves all arbitrary suprema (in the sense of `IsLUB`) if and only if it
  admits a (necessarily unique) right adjoint.
- `Order.forall_isLUB_sSup_iff_map_sSup`: identification of the `IsLUB` condition with
  `f (sSup S) = sSup (f '' S)` when `L'` is itself a complete lattice.
- `Order.leftAdjointOfIsGLB`, `Order.monotone_of_forall_isGLB_sInf`,
  `Order.galoisConnection_leftAdjointOfIsGLB`,
  `Order.forall_isGLB_sInf_iff_exists_galoisConnection`,
  `Order.forall_isGLB_iff_exists_galoisConnection`,
  `Order.existsUnique_galoisConnection_left_of_isGLB`,
  `Order.forall_isGLB_sInf_iff_map_sInf`: dual left-adjoint criteria for infimum preservation.
- Concrete poset witnesses into the incomplete poset `ℕ` (`Order.not_bddAbove_univ_nat`,
  `Order.existsUnique_galoisConnection_finThreeSquare`,
  `Order.not_exists_galoisConnection_const_one`, `Order.not_exists_galoisConnection_setFinTwoStep`).

## References

* Soichiro Fujii, *Completeness and injectivity*, arXiv:2005.05311 (2020) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace Order

section RightAdjoint

variable {L : Type*} {L' : Type*} [CompleteLattice L] [Preorder L']

/-- Candidate right adjoint of `f : L → L'` mapping `y : L'` to `sSup {x : L | f x ≤ y}` in a
complete lattice `L`. -/
def rightAdjointOfIsLUB (f : L → L') : L' → L :=
  fun y ↦ sSup {x : L | f x ≤ y}

/-- Definitional formula for `Order.rightAdjointOfIsLUB`. -/
theorem rightAdjointOfIsLUB_def (f : L → L') :
    rightAdjointOfIsLUB f = fun y ↦ sSup {x : L | f x ≤ y} := rfl

/-- Pointwise evaluation of `Order.rightAdjointOfIsLUB`. -/
@[simp, grind =]
theorem rightAdjointOfIsLUB_apply (f : L → L') (y : L') :
    rightAdjointOfIsLUB f y = sSup {x : L | f x ≤ y} := rfl

/-- Any map from a complete lattice to a preorder that sends `sSup S` to a least upper bound of
`f '' S` is monotone. -/
theorem monotone_of_forall_isLUB_sSup {f : L → L'}
    (hf : ∀ S : Set L, IsLUB (f '' S) (f (sSup S))) : Monotone f := by
  intro a b hab
  have hsup : sSup ({a, b} : Set L) = b := by rw [sSup_pair, sup_eq_right.mpr hab]
  have hlub : IsLUB (f '' {a, b}) (f b) := by
    have h := hf ({a, b} : Set L)
    rwa [hsup] at h
  exact hlub.1 ⟨a, Or.inl rfl, rfl⟩

/-- If `f : L → L'` preserves arbitrary suprema (in the sense of `IsLUB`), then `f` is left adjoint
to `Order.rightAdjointOfIsLUB f`. -/
theorem galoisConnection_rightAdjointOfIsLUB {f : L → L'}
    (hf : ∀ S : Set L, IsLUB (f '' S) (f (sSup S))) :
    GaloisConnection f (rightAdjointOfIsLUB f) := by
  intro x y
  constructor
  · intro hxy
    exact le_sSup hxy
  · intro hxu
    have hle₁ : f x ≤ f (rightAdjointOfIsLUB f y) :=
      monotone_of_forall_isLUB_sSup hf hxu
    have hyub : y ∈ upperBounds (f '' {z : L | f z ≤ y}) := by
      rintro _ ⟨z, hz, rfl⟩
      exact hz
    exact hle₁.trans ((hf {z : L | f z ≤ y}).2 hyub)

/-- **Poset-Valued Adjoint Functor Theorem (right-adjoint existence).** A map `f : L → L'` from a
complete lattice `L` into a preorder `L'` preserves all suprema (`IsLUB`) if and only if it admits a
right adjoint `u : L' → L`. -/
theorem forall_isLUB_sSup_iff_exists_galoisConnection (f : L → L') :
    (∀ S : Set L, IsLUB (f '' S) (f (sSup S))) ↔ ∃ u : L' → L, GaloisConnection f u :=
  ⟨fun hf ↦ ⟨rightAdjointOfIsLUB f, galoisConnection_rightAdjointOfIsLUB hf⟩,
    fun ⟨_, gc⟩ S ↦ gc.isLUB_l_image (isLUB_sSup S)⟩

/-- Preservation of all existing least upper bounds `IsLUB S x` by `f : L → L'` is equivalent to
the existence of a right adjoint `u : L' → L`. -/
theorem forall_isLUB_iff_exists_galoisConnection (f : L → L') :
    (∀ (S : Set L) (x : L), IsLUB S x → IsLUB (f '' S) (f x)) ↔
      ∃ u : L' → L, GaloisConnection f u :=
  ⟨fun hf ↦ (forall_isLUB_sSup_iff_exists_galoisConnection f).mp fun S ↦
      hf S (sSup S) (isLUB_sSup S),
    fun ⟨_, gc⟩ _ _ hx ↦ gc.isLUB_l_image hx⟩

/-- Every supremum-preserving map from a complete lattice `L` into a preorder `L'` admits a unique
right adjoint `u : L' → L`. -/
theorem existsUnique_galoisConnection_right_of_isLUB {f : L → L'}
    (hf : ∀ S : Set L, IsLUB (f '' S) (f (sSup S))) :
    ∃! u : L' → L, GaloisConnection f u :=
  ⟨rightAdjointOfIsLUB f, galoisConnection_rightAdjointOfIsLUB hf, fun _ gc ↦ funext fun _ ↦
    gc.u_unique (galoisConnection_rightAdjointOfIsLUB hf) fun _ ↦ rfl⟩

end RightAdjoint

/-- When the target `L'` is also a complete lattice, the `IsLUB` supremum-preservation condition
coincides with `∀ S : Set L, f (sSup S) = sSup (f '' S)`. -/
theorem forall_isLUB_sSup_iff_map_sSup {L L' : Type*} [CompleteLattice L] [CompleteLattice L']
    (f : L → L') :
    (∀ S : Set L, IsLUB (f '' S) (f (sSup S))) ↔ ∀ S : Set L, f (sSup S) = sSup (f '' S) :=
  forall_congr' fun _ ↦ isLUB_iff_sSup_eq.trans eq_comm

section LeftAdjoint

variable {L : Type*} {L' : Type*} [CompleteLattice L] [Preorder L']

/-- Candidate left adjoint of `u : L → L'` mapping `y : L'` to `sInf {x : L | y ≤ u x}` in a
complete lattice `L`. -/
def leftAdjointOfIsGLB (u : L → L') : L' → L :=
  fun y ↦ sInf {x : L | y ≤ u x}

/-- Definitional formula for `Order.leftAdjointOfIsGLB`. -/
theorem leftAdjointOfIsGLB_def (u : L → L') :
    leftAdjointOfIsGLB u = fun y ↦ sInf {x : L | y ≤ u x} := rfl

/-- Pointwise evaluation of `Order.leftAdjointOfIsGLB`. -/
@[simp, grind =]
theorem leftAdjointOfIsGLB_apply (u : L → L') (y : L') :
    leftAdjointOfIsGLB u y = sInf {x : L | y ≤ u x} := rfl

/-- Any map from a complete lattice to a preorder that sends `sInf S` to a greatest lower bound of
`u '' S` is monotone. -/
theorem monotone_of_forall_isGLB_sInf {u : L → L'}
    (hu : ∀ S : Set L, IsGLB (u '' S) (u (sInf S))) : Monotone u := by
  intro a b hab
  have hinf : sInf ({a, b} : Set L) = a := by rw [sInf_pair, inf_eq_left.mpr hab]
  have hglb : IsGLB (u '' {a, b}) (u a) := by
    have h := hu ({a, b} : Set L)
    rwa [hinf] at h
  exact hglb.1 ⟨b, Or.inr rfl, rfl⟩

/-- If `u : L → L'` preserves arbitrary infima (in the sense of `IsGLB`), then
`Order.leftAdjointOfIsGLB u` is left adjoint to `u`. -/
theorem galoisConnection_leftAdjointOfIsGLB {u : L → L'}
    (hu : ∀ S : Set L, IsGLB (u '' S) (u (sInf S))) :
    GaloisConnection (leftAdjointOfIsGLB u) u := by
  intro y x
  constructor
  · intro hux
    have hle₁ : u (leftAdjointOfIsGLB u y) ≤ u x :=
      monotone_of_forall_isGLB_sInf hu hux
    have hylb : y ∈ lowerBounds (u '' {z : L | y ≤ u z}) := by
      rintro _ ⟨z, hz, rfl⟩
      exact hz
    exact ((hu {z : L | y ≤ u z}).2 hylb).trans hle₁
  · intro hyx
    exact sInf_le hyx

/-- **Dual Poset-Valued Adjoint Functor Theorem (left-adjoint existence).** A map `u : L → L'`
from a complete lattice `L` into a preorder `L'` preserves all infima (`IsGLB`) if and only if it
admits a left adjoint `l : L' → L`. -/
theorem forall_isGLB_sInf_iff_exists_galoisConnection (u : L → L') :
    (∀ S : Set L, IsGLB (u '' S) (u (sInf S))) ↔ ∃ l : L' → L, GaloisConnection l u :=
  ⟨fun hu ↦ ⟨leftAdjointOfIsGLB u, galoisConnection_leftAdjointOfIsGLB hu⟩,
    fun ⟨_, gc⟩ S ↦ gc.isGLB_u_image (isGLB_sInf S)⟩

/-- Preservation of all existing greatest lower bounds `IsGLB S x` by `u : L → L'` is equivalent
to the existence of a left adjoint `l : L' → L`. -/
theorem forall_isGLB_iff_exists_galoisConnection (u : L → L') :
    (∀ (S : Set L) (x : L), IsGLB S x → IsGLB (u '' S) (u x)) ↔
      ∃ l : L' → L, GaloisConnection l u :=
  ⟨fun hu ↦ (forall_isGLB_sInf_iff_exists_galoisConnection u).mp fun S ↦
      hu S (sInf S) (isGLB_sInf S),
    fun ⟨_, gc⟩ _ _ hx ↦ gc.isGLB_u_image hx⟩

/-- Every infimum-preserving map from a complete lattice `L` into a preorder `L'` admits a unique
left adjoint `l : L' → L`. -/
theorem existsUnique_galoisConnection_left_of_isGLB {u : L → L'}
    (hu : ∀ S : Set L, IsGLB (u '' S) (u (sInf S))) :
    ∃! l : L' → L, GaloisConnection l u :=
  ⟨leftAdjointOfIsGLB u, galoisConnection_leftAdjointOfIsGLB hu, fun _ gc ↦ funext fun _ ↦
    gc.l_unique (galoisConnection_leftAdjointOfIsGLB hu) fun _ ↦ rfl⟩

end LeftAdjoint

/-- When the target `L'` is also a complete lattice, the `IsGLB` infimum-preservation condition
coincides with `∀ S : Set L, u (sInf S) = sInf (u '' S)`. -/
theorem forall_isGLB_sInf_iff_map_sInf {L L' : Type*} [CompleteLattice L] [CompleteLattice L']
    (u : L → L') :
    (∀ S : Set L, IsGLB (u '' S) (u (sInf S))) ↔ ∀ S : Set L, u (sInf S) = sInf (u '' S) :=
  forall_congr' fun _ ↦ isGLB_iff_sInf_eq.trans eq_comm

section NonCompleteLatticeWitnesses

/-- The poset `ℕ` is not bounded above on `Set.univ`, hence admits no complete lattice
top element while serving as a genuine incomplete-poset target for the adjoint functor theorem. -/
theorem not_bddAbove_univ_nat : ¬ BddAbove (Set.univ : Set ℕ) := by
  rintro ⟨n, hn⟩
  exact Nat.not_succ_le_self n (hn (Set.mem_univ (n + 1)))

/-- Sample order-preserving map `i ↦ i.val ^ 2` from the three-element complete lattice `Fin 3`
into the incomplete poset `ℕ`. -/
def finThreeSquare (i : Fin 3) : ℕ :=
  i.val * i.val

/-- Evaluation formula for `Order.finThreeSquare`. -/
@[simp, grind =]
theorem finThreeSquare_apply (i : Fin 3) : finThreeSquare i = i.val * i.val := rfl

private lemma sSup_eq_of_mem_finThree {S : Set (Fin 3)} {a : Fin 3} (ha : a ∈ S)
    (hle : ∀ x ∈ S, x ≤ a) : sSup S = a :=
  le_antisymm (sSup_le hle) (le_sSup ha)

/-- `Order.finThreeSquare : Fin 3 → ℕ` preserves all arbitrary suprema into the incomplete poset
`ℕ`, and hence admits a unique right adjoint `ℕ → Fin 3`. -/
theorem existsUnique_galoisConnection_finThreeSquare :
    ∃! u : ℕ → Fin 3, GaloisConnection finThreeSquare u := by
  apply existsUnique_galoisConnection_right_of_isLUB
  intro S
  classical
  by_cases h2 : (2 : Fin 3) ∈ S
  · have hs : sSup S = 2 := sSup_eq_of_mem_finThree h2 fun x _ ↦ Nat.le_of_lt_succ x.isLt
    rw [hs]
    refine ⟨?_, fun b hb ↦ hb ⟨2, h2, rfl⟩⟩
    rintro _ ⟨x, _, rfl⟩
    have hx : x.val ≤ 2 := Nat.le_of_lt_succ x.isLt
    exact Nat.mul_le_mul hx hx
  · by_cases h1 : (1 : Fin 3) ∈ S
    · have hs : sSup S = 1 := sSup_eq_of_mem_finThree h1 fun x hx ↦ by
        fin_cases x
        · decide
        · decide
        · exact absurd hx h2
      rw [hs]
      refine ⟨?_, fun b hb ↦ hb ⟨1, h1, rfl⟩⟩
      rintro _ ⟨x, hx, rfl⟩
      fin_cases x
      · decide
      · decide
      · exact absurd hx h2
    · by_cases h0 : (0 : Fin 3) ∈ S
      · have hs : sSup S = 0 := sSup_eq_of_mem_finThree h0 fun x hx ↦ by
          fin_cases x
          · exact le_rfl
          · exact absurd hx h1
          · exact absurd hx h2
        rw [hs]
        refine ⟨?_, fun b hb ↦ hb ⟨0, h0, rfl⟩⟩
        rintro _ ⟨x, hx, rfl⟩
        fin_cases x
        · exact le_rfl
        · exact absurd hx h1
        · exact absurd hx h2
      · have hS : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
          fin_cases x
          · exact h0 hx
          · exact h1 hx
          · exact h2 hx
        rw [hS, Set.image_empty, sSup_empty]
        exact ⟨fun _ hx ↦ False.elim hx, fun b _ ↦ Nat.zero_le b⟩

/-- The constant map `fun _ : Fin 3 ↦ (1 : ℕ)` preserves all nonempty suprema, yet fails empty
supremum preservation (`⊥` in `Fin 3` is sent to `1`, not the least element `0` of `ℕ`) and
therefore admits no right adjoint. -/
theorem not_exists_galoisConnection_const_one :
    ¬ ∃ u : ℕ → Fin 3, GaloisConnection (fun _ : Fin 3 ↦ (1 : ℕ)) u := by
  rintro ⟨u, gc⟩
  have h1 : (1 : ℕ) ≤ 0 := (gc 0 0).mpr (Fin.zero_le (u 0))
  exact Nat.not_succ_le_zero 0 h1

/-- Monotone map `Set (Fin 2) → ℕ` preserving `⊥` while strictly inflating binary joins from `1`
to `3`. -/
noncomputable def setFinTwoStep (s : Set (Fin 2)) : ℕ :=
  if s = ∅ then 0 else if s = Set.univ then 3 else 1

/-- Evaluation of `Order.setFinTwoStep` on `∅`. -/
@[simp, grind =]
theorem setFinTwoStep_empty : setFinTwoStep ∅ = 0 := by
  simp [setFinTwoStep]

/-- Evaluation of `Order.setFinTwoStep` on `Set.univ`. -/
@[simp, grind =]
theorem setFinTwoStep_univ : setFinTwoStep Set.univ = 3 := by
  have hne : (Set.univ : Set (Fin 2)) ≠ ∅ := by
    intro h
    exact absurd (h ▸ Set.mem_univ (0 : Fin 2)) (Set.notMem_empty _)
  simp [setFinTwoStep, hne]

/-- Evaluation of `Order.setFinTwoStep` on proper nonempty subsets of `Fin 2`. -/
theorem setFinTwoStep_of_ne {s : Set (Fin 2)} (hne : s ≠ ∅) (hnu : s ≠ Set.univ) :
    setFinTwoStep s = 1 := by
  simp [setFinTwoStep, hne, hnu]

/-- `Order.setFinTwoStep` is monotone and preserves the empty supremum, yet fails binary join
preservation on `{0} ∪ {1} = Set.univ` and therefore admits no right adjoint. -/
theorem not_exists_galoisConnection_setFinTwoStep :
    Monotone setFinTwoStep ∧
      ¬ ∃ u : ℕ → Set (Fin 2), GaloisConnection setFinTwoStep u := by
  refine ⟨fun s t hst ↦ ?_, ?_⟩
  · classical
    by_cases hs : s = ∅
    · simp [hs]
    · by_cases ht : t = Set.univ
      · rw [ht, setFinTwoStep_univ]
        by_cases hsu : s = Set.univ
        · simp [hsu]
        · rw [setFinTwoStep_of_ne hs hsu]; decide
      · have hsnu : s ≠ Set.univ := fun hsu ↦ ht (Set.eq_univ_of_univ_subset (hsu ▸ hst))
        have htne : t ≠ ∅ := fun hte ↦ hs (Set.eq_empty_of_subset hst hte)
        rw [setFinTwoStep_of_ne hs hsnu, setFinTwoStep_of_ne htne ht]
  · rintro ⟨u, gc⟩
    have hu0 : ({0} : Set (Fin 2)) ≤ u 1 := (gc {0} 1).mp (by
      rw [setFinTwoStep_of_ne (Set.singleton_nonempty 0).ne_empty]
      intro h
      have : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := h ▸ Set.mem_univ (1 : Fin 2)
      simp at this)
    have hu1 : ({1} : Set (Fin 2)) ≤ u 1 := (gc {1} 1).mp (by
      rw [setFinTwoStep_of_ne (Set.singleton_nonempty 1).ne_empty]
      intro h
      have : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := h ▸ Set.mem_univ (0 : Fin 2)
      simp at this)
    have huniv : (Set.univ : Set (Fin 2)) ≤ u 1 := fun x _ ↦ by
      fin_cases x
      · exact hu0 rfl
      · exact hu1 rfl
    have hle : (3 : ℕ) ≤ 1 := by
      simpa only [setFinTwoStep_univ] using (gc Set.univ 1).mpr huniv
    exact (by decide : ¬ (3 : ℕ) ≤ 1) hle

end NonCompleteLatticeWitnesses

end Order
