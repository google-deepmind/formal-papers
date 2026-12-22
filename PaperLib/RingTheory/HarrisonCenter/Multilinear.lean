module

public import PaperLib.Algebra.Group.SymmetricMultilinear
public import PaperLib.LinearAlgebra.Multilinear.Radical
public import Mathlib.Algebra.DirectSum.Idempotents
public import TauCeti.LinearAlgebra.Projection

import TauCeti.RingTheory.Idempotents.Module

/-!
# Harrison Centers and Orthogonal Decompositions of Symmetric Multilinear Maps

Given a commutative ring `R`, `R`-modules `M` and `N`, `d ≥ 3`, and a symmetric `R`-multilinear map
`Θ : M^d → N`, this module develops D. K. Harrison's center algebra `MultilinearMap.harrisonCenter`
(`Z(M, Θ) ⊆ End_R(M)`) and its relationship with internal `Θ`-orthogonal direct sum decompositions:

1. **Harrison center and slot mobility**: `Θ.harrisonCenter hd hΘ : Subalgebra R (Module.End R M)`
   consists of endomorphisms commuting across slots `0` and `1` of `Θ`, which move freely across all
   slots (`MultilinearMap.apply_update_eq_apply_update`,
   `MultilinearMap.mem_harrisonCenter_iff_forall_ne`) and compose via a three-slot braid (`3 ≤ d`).
2. **Commutativity, idempotent collapse, and transport**: a four-step braid places `(φ * ψ - ψ * φ)`
   into `Θ.slotRadical 0` (`MultilinearMap.sub_mul_apply_mem_slotRadical`), yielding commutativity
   under nondegeneracy (`MultilinearMap.mul_comm_of_isNondegenerate`,
   `MultilinearMap.harrisonCenterCommRing`), idempotent diagonal collapse
   (`MultilinearMap.apply_comp_idempotent_eq_update`), and `LinearEquiv` conjugation transport
   (`MultilinearMap.harrisonCenterCongrEquiv`).
3. **Orthogonal decompositions and product centers**: `MultilinearMap.IsOrthogonalSubmodules` gives
   the diagonal sum rule (`MultilinearMap.IsOrthogonalSubmodules.apply_sum_eq_sum`), a bijection
   with `CompleteOrthogonalIdempotents` in `Z(M, Θ)`
   (`MultilinearMap.orthogonalIdempotentsEquivSubmodules`), and under `Θ.IsNondegenerate` the
   product `R`-algebra equivalence `Z(M, Θ) ≃ₐ[R] ∀ a, Z(V a, Θ|_{V a})`
   (`MultilinearMap.harrisonCenterPiAlgEquiv`, `MultilinearMap.harrisonCenterRangePiAlgEquiv`).
4. **Sharpness and non-vacuity witnesses on `ℚ²`**: counterexamples at `d = 2`
   (`MultilinearMap.exists_not_mul_closed_ratDotBilinearFinTwo`) and degenerate `d = 3`
   (`MultilinearMap.exists_mul_ne_comm_harrisonCenter_ratFirstCoordCubicFinTwo`), plus a joint
   non-vacuity witness (`MultilinearMap.ratDiagCubicFinTwo`).

## Main declarations

* `MultilinearMap.IsSymmetric.compLinearMap`, `MultilinearMap.IsSymmetric.slotRadical_eq`,
  `MultilinearMap.IsSymmetric.isNondegenerate_iff_isSlotNondegenerate`.
* `MultilinearMap.harrisonCenter`, `MultilinearMap.mem_harrisonCenter_iff`,
  `MultilinearMap.apply_update_eq_apply_update`, `MultilinearMap.mem_harrisonCenter_iff_forall_ne`.
* `MultilinearMap.sub_mul_apply_mem_slotRadical`, `MultilinearMap.mul_comm_of_isSlotNondegenerate`,
  `MultilinearMap.mul_comm_of_isNondegenerate`, `MultilinearMap.harrisonCenterCommRing`,
  `MultilinearMap.apply_comp_idempotent_eq_update`, `MultilinearMap.harrisonCenterCongrEquiv`.
* `MultilinearMap.IsOrthogonalSubmodules`, `MultilinearMap.orthogonalSubmoduleIdempotent`,
  `MultilinearMap.orthogonalIdempotentsEquivSubmodules`, `MultilinearMap.harrisonCenterPiAlgEquiv`,
  `MultilinearMap.harrisonCenterRangePiAlgEquiv`.
* `MultilinearMap.ratDotBilinearFinTwo`, `MultilinearMap.ratFirstCoordCubicFinTwo`,
  `MultilinearMap.ratDiagCubicFinTwo`,
  `MultilinearMap.exists_not_mul_closed_ratDotBilinearFinTwo`,
  `MultilinearMap.exists_mul_ne_comm_harrisonCenter_ratFirstCoordCubicFinTwo`,
  `MultilinearMap.exists_nontrivial_completeOrthogonalIdempotents_ratDiagCubicFinTwo`.

## References

* Hua-Lin Huang, Lili Liao, Huajun Lu, Chi Zhang, *Harrison center and products of sums of
  powers*, arXiv:2210.03401 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MultilinearMap

/-! ### Symmetry under pullback and equality of slot radicals -/

section SymmetricPreliminaries

variable {R ι M M' N : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid M'] [AddCommMonoid N]
  [Module R M] [Module R M'] [Module R N]

/-- Precomposing a symmetric multilinear map with the same linear map in every slot yields a
symmetric multilinear map. -/
theorem IsSymmetric.compLinearMap {m : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N}
    (hm : m.IsSymmetric) (f : M' →ₗ[R] M) : (m.compLinearMap fun _ ↦ f).IsSymmetric := by
  rw [isSymmetric_iff]; intro σ v; simpa [Function.comp_def] using hm.apply_comp σ (f ∘ v)

/-- All slot radicals of a symmetric multilinear map coincide. -/
theorem IsSymmetric.slotRadical_eq {m : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N}
    (hm : m.IsSymmetric) (i j : ι) : m.slotRadical i = m.slotRadical j := by
  classical
  simpa [hm (Equiv.swap i j)] using (slotRadical_domDomCongr (Equiv.swap i j) m i).symm

/-- For a symmetric multilinear map, nondegeneracy in slot `i` is equivalent to nondegeneracy in
slot `j`. -/
theorem IsSymmetric.isSlotNondegenerate_iff {m : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N}
    (hm : m.IsSymmetric) (i j : ι) : m.IsSlotNondegenerate i ↔ m.IsSlotNondegenerate j := by
  rw [isSlotNondegenerate_def, isSlotNondegenerate_def, hm.slotRadical_eq i j]

/-- A symmetric multilinear map is slotwise nondegenerate if and only if it is nondegenerate in a
given slot `i`. -/
theorem IsSymmetric.isNondegenerate_iff_isSlotNondegenerate
    {m : MultilinearMap (RingHom.id R) (fun _ : ι ↦ M) N}
    (hm : m.IsSymmetric) (i : ι) : m.IsNondegenerate ↔ m.IsSlotNondegenerate i :=
  ⟨fun h ↦ h i, fun h j ↦ (hm.isSlotNondegenerate_iff i j).mp h⟩

end SymmetricPreliminaries

/-! ### Harrison center of a symmetric multilinear map for `d ≥ 3` -/

private lemma update_comp_perm {α β : Type*} [DecidableEq α] (v : α → β) (σ : Equiv.Perm α)
    (a : α) (x : β) : Function.update v (σ a) x ∘ σ = Function.update (v ∘ σ) a x := by
  ext t; simp [Function.update_apply, σ.injective.eq_iff]

section HarrisonCenter

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {d : ℕ}

private lemma apply_update_eq_of_zero_one (hd : 3 ≤ d)
    {Θ : MultilinearMap (RingHom.id R) (fun _ : Fin d ↦ M) N} (hΘ : Θ.IsSymmetric)
    (φ : Module.End R M)
    (h01 : ∀ v : Fin d → M,
      Θ (Function.update v ⟨0, by omega⟩ (φ (v ⟨0, by omega⟩))) =
        Θ (Function.update v ⟨1, by omega⟩ (φ (v ⟨1, by omega⟩))))
    (i j : Fin d) (v : Fin d → M) :
    Θ (Function.update v i (φ (v i))) = Θ (Function.update v j (φ (v j))) := by
  let s₀ : Fin d := ⟨0, by omega⟩
  let s₁ : Fin d := ⟨1, by omega⟩
  have hs₀₁ : s₀ ≠ s₁ := by simp [s₀, s₁]
  have h_to_zero : ∀ k : Fin d,
      Θ (Function.update v k (φ (v k))) = Θ (Function.update v s₀ (φ (v s₀))) := by
    intro k
    rcases eq_or_ne k s₀ with rfl | hk0
    · rfl
    · let σ : Equiv.Perm (Fin d) := Equiv.swap s₁ k
      have hσ0 : σ s₀ = s₀ := Equiv.swap_apply_of_ne_of_ne hs₀₁ hk0.symm
      have hσ1 : σ s₁ = k := Equiv.swap_apply_left s₁ k
      have h1 : Function.update (v ∘ σ) s₁ (φ ((v ∘ σ) s₁)) =
          Function.update v k (φ (v k)) ∘ σ := by
        rw [← update_comp_perm, hσ1, Function.comp_apply, hσ1]
      have h0 : Function.update (v ∘ σ) s₀ (φ ((v ∘ σ) s₀)) =
          Function.update v s₀ (φ (v s₀)) ∘ σ := by
        rw [← update_comp_perm, hσ0, Function.comp_apply, hσ0]
      have hmid : Θ (Function.update (v ∘ σ) s₁ (φ ((v ∘ σ) s₁))) =
          Θ (Function.update (v ∘ σ) s₀ (φ ((v ∘ σ) s₀))) := (h01 (v ∘ σ)).symm
      rw [← hΘ.apply_comp σ (Function.update v k (φ (v k))), ← h1, hmid, h0, hΘ.apply_comp σ]
  exact (h_to_zero i).trans (h_to_zero j).symm

/-- The **Harrison center** `Z(M, Θ)` of a symmetric `d`-multilinear map `Θ : M^d → N` (`3 ≤ d`),
defined as the `R`-subalgebra of `Module.End R M` consisting of endomorphisms `φ` satisfying
`Θ(φ(v₀), v₁, v₂, …) = Θ(v₀, φ(v₁), v₂, …)` for all `v : Fin d → M`. -/
def harrisonCenter (Θ : MultilinearMap (RingHom.id R) (fun _ : Fin d ↦ M) N) (hd : 3 ≤ d)
    (hΘ : Θ.IsSymmetric) : Subalgebra R (Module.End R M) where
  carrier := {φ : Module.End R M | ∀ v : Fin d → M,
    Θ (Function.update v ⟨0, by omega⟩ (φ (v ⟨0, by omega⟩))) =
      Θ (Function.update v ⟨1, by omega⟩ (φ (v ⟨1, by omega⟩)))}
  mul_mem' {φ ψ} hφ hψ v := by
    let s₀ : Fin d := ⟨0, by omega⟩
    let s₁ : Fin d := ⟨1, by omega⟩
    let s₂ : Fin d := ⟨2, by omega⟩
    have hs₀₂ : s₀ ≠ s₂ := by simp [s₀, s₂]
    have hs₁₂ : s₁ ≠ s₂ := by simp [s₁, s₂]
    have hφ_all := apply_update_eq_of_zero_one hd hΘ φ hφ
    have hψ_all := apply_update_eq_of_zero_one hd hΘ ψ hψ
    let v₁ := Function.update v s₀ (ψ (v s₀))
    let v₂ := Function.update v s₂ (φ (v s₂))
    let v₃ := Function.update v s₁ (ψ (v s₁))
    calc Θ (Function.update v s₀ ((φ * ψ) (v s₀)))
        = Θ (Function.update v₁ s₂ (φ (v₁ s₂))) := by simpa [v₁] using hφ_all s₀ s₂ v₁
      _ = Θ (Function.update v₂ s₁ (ψ (v₂ s₁))) := by
            rw [show Function.update v₁ s₂ (φ (v₁ s₂)) = Function.update v₂ s₀ (ψ (v₂ s₀)) by
              simp [v₁, v₂, Function.update_comm hs₀₂, hs₀₂, hs₀₂.symm]]
            exact hψ_all s₀ s₁ v₂
      _ = Θ (Function.update v s₁ ((φ * ψ) (v s₁))) := by
            rw [show Function.update v₂ s₁ (ψ (v₂ s₁)) = Function.update v₃ s₂ (φ (v₃ s₂)) by
              simp [v₂, v₃, Function.update_comm hs₁₂.symm, hs₁₂, hs₁₂.symm], hφ_all s₂ s₁ v₃]
            simp [v₃]
  one_mem' v := by simp
  add_mem' {φ ψ} hφ hψ v := by simp only [LinearMap.add_apply, Θ.map_update_add]; rw [hφ v, hψ v]
  zero_mem' v := by simp
  algebraMap_mem' r v := by
    simp only [Module.algebraMap_end_apply, Θ.map_update_smul, Function.update_eq_self]

/-- Underlying carrier characterization of `MultilinearMap.harrisonCenter`. -/
theorem harrisonCenter_def (Θ : MultilinearMap (RingHom.id R) (fun _ : Fin d ↦ M) N) (hd : 3 ≤ d)
    (hΘ : Θ.IsSymmetric) :
    (Θ.harrisonCenter hd hΘ : Set (Module.End R M)) =
      {φ : Module.End R M | ∀ v : Fin d → M,
        Θ (Function.update v ⟨0, by omega⟩ (φ (v ⟨0, by omega⟩))) =
          Θ (Function.update v ⟨1, by omega⟩ (φ (v ⟨1, by omega⟩)))} := rfl

section ImplicitCenter

variable {Θ : MultilinearMap (RingHom.id R) (fun _ : Fin d ↦ M) N} {hd : 3 ≤ d} {hΘ : Θ.IsSymmetric}

/-- Membership criterion for `MultilinearMap.harrisonCenter`. -/
@[simp, grind =]
theorem mem_harrisonCenter_iff {φ : Module.End R M} :
    φ ∈ Θ.harrisonCenter hd hΘ ↔
      ∀ v : Fin d → M,
        Θ (Function.update v ⟨0, by omega⟩ (φ (v ⟨0, by omega⟩))) =
          Θ (Function.update v ⟨1, by omega⟩ (φ (v ⟨1, by omega⟩))) := Iff.rfl

/-- Any endomorphism `φ ∈ Θ.harrisonCenter hd hΘ` can be moved from any slot `i` to any slot `j` of
`Θ`. -/
theorem apply_update_eq_apply_update {φ : Module.End R M} (hφ : φ ∈ Θ.harrisonCenter hd hΘ)
    (i j : Fin d) (v : Fin d → M) :
    Θ (Function.update v i (φ (v i))) = Θ (Function.update v j (φ (v j))) :=
  apply_update_eq_of_zero_one hd hΘ φ hφ i j v

/-- Characterization of `MultilinearMap.harrisonCenter` by mobility across all pairs of distinct
slots `i ≠ j`. -/
theorem mem_harrisonCenter_iff_forall_ne {φ : Module.End R M} :
    φ ∈ Θ.harrisonCenter hd hΘ ↔
      ∀ (i j : Fin d), i ≠ j → ∀ v : Fin d → M,
        Θ (Function.update v i (φ (v i))) = Θ (Function.update v j (φ (v j))) :=
  ⟨fun hφ i j _ v ↦ apply_update_eq_apply_update hφ i j v,
    fun h ↦ h ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)⟩

/-- Characterization of `MultilinearMap.harrisonCenter` by mobility across all slot pairs
`i, j : Fin d`. -/
theorem mem_harrisonCenter_iff_forall {φ : Module.End R M} :
    φ ∈ Θ.harrisonCenter hd hΘ ↔
      ∀ (i j : Fin d) (v : Fin d → M),
        Θ (Function.update v i (φ (v i))) = Θ (Function.update v j (φ (v j))) :=
  ⟨fun hφ i j v ↦ apply_update_eq_apply_update hφ i j v,
    fun h ↦ h ⟨0, by omega⟩ ⟨1, by omega⟩⟩

/-- **Four-step commutator-in-radical identity**: for any two elements `φ, ψ` of
`Θ.harrisonCenter hd hΘ` and any `x : M`, `(φ.1 * ψ.1 - ψ.1 * φ.1) x` belongs to
`Θ.slotRadical ⟨0, by omega⟩`. -/
theorem sub_mul_apply_mem_slotRadical (φ ψ : Θ.harrisonCenter hd hΘ) (x : M) :
    (φ.val * ψ.val - ψ.val * φ.val) x ∈ Θ.slotRadical ⟨0, by omega⟩ := by
  let s₀ : Fin d := ⟨0, by omega⟩
  let s₁ : Fin d := ⟨1, by omega⟩
  let s₂ : Fin d := ⟨2, by omega⟩
  have hs₀₁ : s₀ ≠ s₁ := by simp [s₀, s₁]
  have hs₀₂ : s₀ ≠ s₂ := by simp [s₀, s₂]
  have hs₁₂ : s₁ ≠ s₂ := by simp [s₁, s₂]
  rw [mem_slotRadical_iff_update]; intro v
  let w := Function.update v s₀ x
  let w₁ := Function.update w s₀ (ψ.val (w s₀))
  let w₂ := Function.update w s₁ (φ.val (w s₁))
  let w₃ := Function.update w s₂ (ψ.val (w s₂))
  let w₄ := Function.update w s₀ (φ.val (w s₀))
  have hbraid : Θ (Function.update w s₀ (φ.val (ψ.val (w s₀)))) =
      Θ (Function.update w s₀ (ψ.val (φ.val (w s₀)))) := by
    calc Θ (Function.update w s₀ (φ.val (ψ.val (w s₀))))
        = Θ (Function.update w₁ s₁ (φ.val (w₁ s₁))) := by
            simpa [w₁] using apply_update_eq_apply_update φ.property s₀ s₁ w₁
      _ = Θ (Function.update w₂ s₂ (ψ.val (w₂ s₂))) := by
            rw [show Function.update w₁ s₁ (φ.val (w₁ s₁)) =
                Function.update w₂ s₀ (ψ.val (w₂ s₀)) by
              simp [w₁, w₂, Function.update_comm hs₀₁, hs₀₁, hs₀₁.symm]]
            exact apply_update_eq_apply_update ψ.property s₀ s₂ w₂
      _ = Θ (Function.update w₃ s₀ (φ.val (w₃ s₀))) := by
            rw [show Function.update w₂ s₂ (ψ.val (w₂ s₂)) =
                Function.update w₃ s₁ (φ.val (w₃ s₁)) by
              simp [w₂, w₃, Function.update_comm hs₁₂, hs₁₂, hs₁₂.symm]]
            exact apply_update_eq_apply_update φ.property s₁ s₀ w₃
      _ = Θ (Function.update w s₀ (ψ.val (φ.val (w s₀)))) := by
            rw [show Function.update w₃ s₀ (φ.val (w₃ s₀)) =
                Function.update w₄ s₂ (ψ.val (w₄ s₂)) by
              simp [w₃, w₄, Function.update_comm hs₀₂.symm, hs₀₂, hs₀₂.symm],
              apply_update_eq_apply_update ψ.property s₂ s₀ w₄]
            simp [w₄]
  have hw0 : w s₀ = x := Function.update_self s₀ x v
  have hupd : ∀ y : M, Function.update v s₀ y = Function.update w s₀ y := fun y ↦ by simp [w]
  change Θ (Function.update v s₀ (φ.val (ψ.val x) - ψ.val (φ.val x))) = 0
  rw [Θ.map_update_sub, hupd, hupd, ← hw0, hbraid, sub_self]

/-- When `Θ` is nondegenerate in slot `0`, `Θ.harrisonCenter hd hΘ` is commutative. -/
theorem mul_comm_of_isSlotNondegenerate (h0 : Θ.IsSlotNondegenerate ⟨0, by omega⟩)
    (a b : Θ.harrisonCenter hd hΘ) : a * b = b * a := by
  ext x; exact sub_eq_zero.mp (by
    simpa [LinearMap.sub_apply] using
      h0.eq_zero_of_mem_slotRadical (sub_mul_apply_mem_slotRadical a b x))

/-- When `Θ` is slotwise nondegenerate, `Θ.harrisonCenter hd hΘ` is commutative. -/
theorem mul_comm_of_isNondegenerate (hnd : Θ.IsNondegenerate)
    (a b : Θ.harrisonCenter hd hΘ) : a * b = b * a :=
  mul_comm_of_isSlotNondegenerate (hnd ⟨0, by omega⟩) a b

/-- **Idempotent diagonal collapse**: for an idempotent `e ∈ Θ.harrisonCenter hd hΘ` and any tuple
`v : Fin d → M`, applying `e` in every coordinate of `Θ` equals applying `e` in slot `0` alone. -/
theorem apply_comp_idempotent_eq_update {e : Θ.harrisonCenter hd hΘ} (he : IsIdempotentElem e)
    (v : Fin d → M) :
    Θ (fun s ↦ e.val (v s)) = Θ (Function.update v ⟨0, by omega⟩ (e.val (v ⟨0, by omega⟩))) := by
  let s₀ : Fin d := ⟨0, by omega⟩
  have he2 : ∀ x : M, e.val (e.val x) = e.val x := fun x ↦ by
    simpa using LinearMap.congr_fun (congrArg Subtype.val he.eq) x
  let w : Finset (Fin d) → Fin d → M := fun S s ↦ if s ∈ insert s₀ S then e.val (v s) else v s
  have hind : ∀ S : Finset (Fin d), s₀ ∉ S → Θ (w S) = Θ (w ∅) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; rfl
    | insert a S haS ih =>
      intro hs₀
      have has₀ : a ≠ s₀ := fun h ↦ hs₀ (h ▸ Finset.mem_insert_self a S)
      have hs₀S : s₀ ∉ S := fun h ↦ hs₀ (Finset.mem_insert_of_mem h)
      have hw0 : w S s₀ = e.val (v s₀) := by simp [w]
      have hupd_a : w (insert a S) = Function.update (w S) a (e.val (w S a)) := by
        ext t
        by_cases hta : t = a
        · subst hta; simp [w, has₀, haS]
        · simp [w, hta]
      have hupd_0 : Function.update (w S) s₀ (e.val (w S s₀)) = w S := by
        rw [hw0, he2, ← hw0, Function.update_eq_self]
      rw [hupd_a, apply_update_eq_apply_update e.property a s₀ (w S), hupd_0, ih hs₀S]
  have hall : w (Finset.univ.erase s₀) = fun s ↦ e.val (v s) := by ext s; simp [w]
  have hempty : w ∅ = Function.update v s₀ (e.val (v s₀)) := by
    ext s; by_cases hs : s = s₀ <;> simp [w, hs]
  simpa only [hall, hempty] using hind (Finset.univ.erase s₀) (Finset.notMem_erase s₀ Finset.univ)

/-- Idempotent diagonal collapse into an arbitrary slot `i : Fin d`. -/
theorem apply_comp_idempotent_eq_update_slot {e : Θ.harrisonCenter hd hΘ} (he : IsIdempotentElem e)
    (i : Fin d) (v : Fin d → M) :
    Θ (fun s ↦ e.val (v s)) = Θ (Function.update v i (e.val (v i))) :=
  (apply_comp_idempotent_eq_update he v).trans
      (apply_update_eq_apply_update e.property ⟨0, by omega⟩ i v)

end ImplicitCenter

/-- Canonical `CommRing` structure on `Θ.harrisonCenter hd hΘ` when `Θ` is slotwise
nondegenerate. -/
@[instance_reducible]
def harrisonCenterCommRing (Θ : MultilinearMap (RingHom.id R) (fun _ : Fin d ↦ M) N) (hd : 3 ≤ d)
    (hΘ : Θ.IsSymmetric) (hnd : Θ.IsNondegenerate) : CommRing (Θ.harrisonCenter hd hΘ) :=
  { (inferInstance : Ring (Θ.harrisonCenter hd hΘ)) with
    mul_comm := mul_comm_of_isNondegenerate hnd }

section CongrEquiv

variable (Θ : MultilinearMap (RingHom.id R) (fun _ : Fin d ↦ M) N) (hd : 3 ≤ d) (hΘ : Θ.IsSymmetric)
  {M' : Type*} [AddCommGroup M'] [Module R M'] (e : M ≃ₗ[R] M')

/-- Conjugation by `e : M ≃ₗ[R] M'` transports `Θ.harrisonCenter` to the pullback along `e.symm`. -/
def harrisonCenterCongrEquiv :
    Θ.harrisonCenter hd hΘ ≃ₐ[R]
      (Θ.compLinearMap fun _ ↦ e.symm.toLinearMap).harrisonCenter hd
        (hΘ.compLinearMap e.symm.toLinearMap) where
  toFun φ := ⟨LinearEquiv.conjAlgEquiv R e φ.val, fun u ↦ by
    have hpull : ∀ i : Fin d,
        (fun s ↦ e.symm (Function.update u i (LinearEquiv.conjAlgEquiv R e φ.val (u i)) s)) =
          Function.update (fun s ↦ e.symm (u s)) i (φ.val (e.symm (u i))) := fun i ↦ by
      ext s; by_cases hs : s = i <;> simp [hs]
    simpa only [compLinearMap_apply, LinearEquiv.coe_toLinearMap, hpull] using
      φ.property (fun s ↦ e.symm (u s))⟩
  invFun ψ := ⟨(LinearEquiv.conjAlgEquiv R e).symm ψ.val, fun v ↦ by
    have hpush : ∀ i : Fin d,
        (fun s ↦ e.symm (Function.update (fun t ↦ e (v t)) i (ψ.val (e (v i))) s)) =
          Function.update v i (((LinearEquiv.conjAlgEquiv R e).symm ψ.val) (v i)) := fun i ↦ by
      ext s; by_cases hs : s = i <;> simp [hs]
    simpa only [compLinearMap_apply, LinearEquiv.coe_toLinearMap, hpush] using
      ψ.property (fun t ↦ e (v t))⟩
  left_inv φ := Subtype.ext ((LinearEquiv.conjAlgEquiv R e).left_inv φ.val)
  right_inv ψ := Subtype.ext ((LinearEquiv.conjAlgEquiv R e).right_inv ψ.val)
  map_mul' φ₁ φ₂ := Subtype.ext (map_mul (LinearEquiv.conjAlgEquiv R e) φ₁.val φ₂.val)
  map_add' φ₁ φ₂ := Subtype.ext (map_add (LinearEquiv.conjAlgEquiv R e) φ₁.val φ₂.val)
  map_smul' r φ := Subtype.ext (map_smul (LinearEquiv.conjAlgEquiv R e) r φ.val)

@[simp, grind =]
theorem coe_harrisonCenterCongrEquiv_apply (φ : Θ.harrisonCenter hd hΘ) :
    ((Θ.harrisonCenterCongrEquiv hd hΘ e φ :
      (Θ.compLinearMap fun _ ↦ e.symm.toLinearMap).harrisonCenter hd
        (hΘ.compLinearMap e.symm.toLinearMap)) : Module.End R M') =
      LinearEquiv.conjAlgEquiv R e φ.val := rfl

/-- Pointwise evaluation of `MultilinearMap.harrisonCenterCongrEquiv`. -/
@[grind =]
theorem harrisonCenterCongrEquiv_apply_apply (φ : Θ.harrisonCenter hd hΘ) (x : M') :
    (Θ.harrisonCenterCongrEquiv hd hΘ e φ).val x = e (φ.val (e.symm x)) := rfl

@[simp, grind =]
theorem coe_harrisonCenterCongrEquiv_symm_apply
    (ψ : (Θ.compLinearMap fun _ ↦ e.symm.toLinearMap).harrisonCenter hd
      (hΘ.compLinearMap e.symm.toLinearMap)) :
    (((Θ.harrisonCenterCongrEquiv hd hΘ e).symm ψ : Θ.harrisonCenter hd hΘ) : Module.End R M) =
      (LinearEquiv.conjAlgEquiv R e).symm ψ.val := rfl

/-- Pointwise evaluation of `(MultilinearMap.harrisonCenterCongrEquiv).symm`. -/
@[grind =]
theorem harrisonCenterCongrEquiv_symm_apply_apply
    (ψ : (Θ.compLinearMap fun _ ↦ e.symm.toLinearMap).harrisonCenter hd
      (hΘ.compLinearMap e.symm.toLinearMap)) (x : M) :
    ((Θ.harrisonCenterCongrEquiv hd hΘ e).symm ψ).val x = e.symm (ψ.val (e x)) := rfl

end CongrEquiv

end HarrisonCenter

/-! ### Orthogonal submodule decompositions and product Harrison center -/

section OrthogonalSubmodulesDef

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] {d : ℕ}

/-- An indexed family `V : α → Submodule R M` of submodules is **`Θ`-orthogonal** if `Θ v = 0`
whenever each `v s` belongs to `V (idx s)` and two slots have distinct indices `idx s ≠ idx t`. -/
def IsOrthogonalSubmodules (Θ : MultilinearMap (RingHom.id R) (fun _ : Fin d ↦ M) N) {α : Type*}
    (V : α → Submodule R M) : Prop :=
  ∀ (idx : Fin d → α) (v : Fin d → M), (∀ s, v s ∈ V (idx s)) → (∃ s t, idx s ≠ idx t) → Θ v = 0

/-- Explicit definition of `MultilinearMap.IsOrthogonalSubmodules`. -/
theorem isOrthogonalSubmodules_def (Θ : MultilinearMap (RingHom.id R) (fun _ : Fin d ↦ M) N)
    {α : Type*} (V : α → Submodule R M) : Θ.IsOrthogonalSubmodules V =
      ∀ (idx : Fin d → α) (v : Fin d → M),
        (∀ s, v s ∈ V (idx s)) → (∃ s t, idx s ≠ idx t) → Θ v = 0 := rfl

@[simp, grind =]
theorem isOrthogonalSubmodules_iff {Θ : MultilinearMap (RingHom.id R) (fun _ : Fin d ↦ M) N}
    {α : Type*} {V : α → Submodule R M} : Θ.IsOrthogonalSubmodules V ↔
      ∀ (idx : Fin d → α) (v : Fin d → M),
        (∀ s, v s ∈ V (idx s)) → (∃ s t, idx s ≠ idx t) → Θ v = 0 := Iff.rfl

/-- **Diagonal sum rule** for a `Θ`-orthogonal family of submodules (`1 ≤ d`): expanding `Θ` across
finite sums `∑ a, u s a` (`u s a ∈ V a`) kills all mixed-index terms and leaves `∑ a, Θ(u · a)`. -/
theorem IsOrthogonalSubmodules.apply_sum_eq_sum
    {Θ : MultilinearMap (RingHom.id R) (fun _ : Fin d ↦ M) N}
    {α : Type*} [Fintype α] {V : α → Submodule R M} (horth : Θ.IsOrthogonalSubmodules V)
    (hd : 1 ≤ d) (u : Fin d → α → M) (hu : ∀ s a, u s a ∈ V a) :
    Θ (fun s ↦ ∑ a : α, u s a) = ∑ a : α, Θ (fun s ↦ u s a) := by
  let s₀ : Fin d := ⟨0, hd⟩
  rw [MultilinearMap.map_sum (M := fun _ : Fin d ↦ M) (α := fun _ : Fin d ↦ α) Θ u]
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun a : α ↦ fun _ : Fin d ↦ a))]
  · rw [Finset.sum_image]
    intro a₁ _ a₂ _ hEq
    exact congrFun hEq s₀
  · intro idx _ hnot
    refine horth idx (fun s ↦ u s (idx s)) (fun s ↦ hu s (idx s)) ?_
    by_contra! hall
    exact hnot (Finset.mem_image.mpr ⟨idx s₀, Finset.mem_univ _, funext fun s ↦ hall s₀ s⟩)

end OrthogonalSubmodulesDef

section OrthogonalDecompositions

open scoped Pointwise

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {d : ℕ}

/-- If `Θ` is slotwise nondegenerate and `M = ⨁ a, V a` is an internal `Θ`-orthogonal direct sum
decomposition, then the restriction of `Θ` to each summand `V a` is slotwise nondegenerate. -/
theorem IsNondegenerate.compLinearMap_subtype_of_isInternal
    {Θ : MultilinearMap (RingHom.id R) (fun _ : Fin d ↦ M) N} (hd : 1 ≤ d) {α : Type*} [Finite α]
    [DecidableEq α] {V : α → Submodule R M} (hnd : Θ.IsNondegenerate)
    (hV : DirectSum.IsInternal V) (horth : Θ.IsOrthogonalSubmodules V) (a : α) :
    (Θ.compLinearMap fun _ ↦ (V a).subtype).IsNondegenerate := by
  cases nonempty_fintype α
  intro i; rw [isSlotNondegenerate_iff]; intro x hx; apply Subtype.ext
  refine (hnd i).eq_zero_of_mem_slotRadical ?_
  rw [mem_slotRadical_iff]; intro m hm
  let proj : ∀ b, M →ₗ[R] V b :=
    TauCeti.internalProjection hV.submodule_iSupIndep hV.submodule_iSup_eq_top
  have hm_sum : m = fun s ↦ ∑ b : α, ((proj b (m s) : V b) : M) := funext fun s ↦
    (TauCeti.sum_coe_internalProjection hV.submodule_iSupIndep hV.submodule_iSup_eq_top (m s)).symm
  rw [hm_sum, horth.apply_sum_eq_sum hd (fun s b ↦ ((proj b (m s) : V b) : M))
    (fun s b ↦ (proj b (m s)).property)]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  rcases eq_or_ne b a with rfl | hba
  · exact hx (fun s ↦ proj b (m s)) (by
      rw [hm]
      exact TauCeti.internalProjection_apply hV.submodule_iSupIndep hV.submodule_iSup_eq_top x)
  · exact Θ.map_coord_zero i (by
      rw [hm]
      simpa using TauCeti.internalProjection_apply_of_ne
        hV.submodule_iSupIndep hV.submodule_iSup_eq_top hba.symm x)

section RangeAndRestriction

variable {Θ : MultilinearMap (RingHom.id R) (fun _ : Fin d ↦ M) N} {hd : 3 ≤ d} {hΘ : Θ.IsSymmetric}

/-- Given a `CompleteOrthogonalIdempotents` family `e : α → Θ.harrisonCenter hd hΘ`, the ranges
`LinearMap.range (e a).1` form an internal direct sum decomposition of `M`. -/
theorem isInternal_range_of_completeOrthogonalIdempotents {α : Type*} [Fintype α] [DecidableEq α]
    {e : α → Θ.harrisonCenter hd hΘ} (he : CompleteOrthogonalIdempotents e) :
    DirectSum.IsInternal (fun a ↦ LinearMap.range (e a).val) := by
  have he' : CompleteOrthogonalIdempotents (fun a ↦ (e a).val) :=
    he.map (Θ.harrisonCenter hd hΘ).val.toRingHom
  have hrange : (fun a ↦ LinearMap.range (e a).val) = fun a ↦ (e a).val • (⊤ : Submodule R M) := by
    ext a x; rw [Submodule.pointwise_smul_def, Submodule.map_top]; rfl
  rw [hrange]
  exact TauCeti.isInternal_smul_top he'

/-- Given an `OrthogonalIdempotents` family `e : α → Θ.harrisonCenter hd hΘ`, the image submodules
`LinearMap.range (e a).1` are `Θ`-orthogonal. -/
theorem isOrthogonalSubmodules_range_of_orthogonalIdempotents {α : Type*}
    {e : α → Θ.harrisonCenter hd hΘ} (he : OrthogonalIdempotents e) :
    Θ.IsOrthogonalSubmodules (fun a ↦ LinearMap.range (e a).val) := by
  intro idx v hv ⟨s, t, hst⟩
  have hidem : ∀ a : α, IsIdempotentElem (e a).val :=
    fun a ↦ (he.idem a).map (Θ.harrisonCenter hd hΘ).val.toRingHom
  have hvs : (e (idx s)).val (v s) = v s :=
    (LinearMap.IsIdempotentElem.mem_range_iff (hidem (idx s))).mp (hv s)
  have hvt : (e (idx t)).val (v t) = v t :=
    (LinearMap.IsIdempotentElem.mem_range_iff (hidem (idx t))).mp (hv t)
  have horth : (e (idx s)).val ((e (idx t)).val (v t)) = 0 := by
    simpa using LinearMap.congr_fun (congrArg Subtype.val (he.ortho hst)) (v t)
  have hupd : v = Function.update v s ((e (idx s)).val (v s)) := by simp [hvs]
  rw [hupd, apply_update_eq_apply_update (e (idx s)).property s t v, ← hvt, horth]
  exact Θ.map_coord_zero t (Function.update_self t 0 v)

/-- Given a `CompleteOrthogonalIdempotents` family `e : α → Θ.harrisonCenter hd hΘ`, the image
submodules `LinearMap.range (e a).1` are `Θ`-orthogonal. -/
theorem isOrthogonalSubmodules_range_of_completeOrthogonalIdempotents {α : Type*} [Fintype α]
    {e : α → Θ.harrisonCenter hd hΘ} (he : CompleteOrthogonalIdempotents e) :
    Θ.IsOrthogonalSubmodules (fun a ↦ LinearMap.range (e a).val) :=
  isOrthogonalSubmodules_range_of_orthogonalIdempotents he.toOrthogonalIdempotents

/-- Under `Θ.IsNondegenerate`, every `φ ∈ Θ.harrisonCenter hd hΘ` commutes with each central
idempotent `e` and therefore leaves `LinearMap.range e.1` invariant. -/
theorem mapsTo_range_of_mem_harrisonCenter (hnd : Θ.IsNondegenerate)
    (φ e : Θ.harrisonCenter hd hΘ) (he : IsIdempotentElem e) ⦃x : M⦄
    (hx : x ∈ LinearMap.range e.val) : φ.val x ∈ LinearMap.range e.val := by
  have hex : e.val x = x :=
    (LinearMap.IsIdempotentElem.mem_range_iff (he.map (Θ.harrisonCenter hd hΘ).val.toRingHom)).mp hx
  have hcomm : φ.val (e.val x) = e.val (φ.val x) :=
    LinearMap.congr_fun (congrArg Subtype.val (mul_comm_of_isNondegenerate hnd φ e)) x
  rw [← hex, hcomm]
  exact LinearMap.mem_range_self e.val (φ.val x)

/-- Restricting `φ ∈ Θ.harrisonCenter hd hΘ` to a `φ.1`-invariant submodule `W` produces an element
of the restricted Harrison center `(Θ.compLinearMap fun _ ↦ W.subtype).harrisonCenter`. -/
theorem restrict_mem_harrisonCenter {W : Submodule R M} (φ : Θ.harrisonCenter hd hΘ)
    (hW : ∀ ⦃x : M⦄, x ∈ W → φ.val x ∈ W) :
    φ.val.restrict hW ∈
      (Θ.compLinearMap fun _ ↦ W.subtype).harrisonCenter hd (hΘ.compLinearMap W.subtype) := by
  intro w
  have hcoe : ∀ i : Fin d,
      (fun s ↦ (Function.update w i (φ.val.restrict hW (w i)) s : M)) =
        Function.update (fun s ↦ (w s : M)) i (φ.val (w i)) := fun i ↦ by
    ext s; by_cases hs : s = i <;> simp [hs]
  simpa only [compLinearMap_apply, Submodule.coe_subtype, hcoe] using φ.property (fun s ↦ (w s : M))

/-- Assembling a family of summand central endomorphisms `ψ a ∈ Z(V a, Θ|_{V a})` along projections
`proj : ∀ a, M →ₗ[R] V a` summing to the identity produces an element of `Θ.harrisonCenter`. -/
theorem sum_comp_mem_harrisonCenter {α : Type*} [Fintype α] {V : α → Submodule R M}
    (horth : Θ.IsOrthogonalSubmodules V) (proj : ∀ a, M →ₗ[R] V a)
    (hsum : ∀ x : M, ∑ a : α, (proj a x : M) = x)
    (ψ : ∀ a : α, (Θ.compLinearMap fun _ ↦ (V a).subtype).harrisonCenter hd
      (hΘ.compLinearMap (V a).subtype)) :
    (∑ a : α, (V a).subtype ∘ₗ (ψ a).val ∘ₗ proj a) ∈ Θ.harrisonCenter hd hΘ := by
  intro v
  have hd1 : 1 ≤ d := by omega
  have hexp : ∀ i : Fin d,
      Θ (Function.update v i ((∑ a : α, (V a).subtype ∘ₗ (ψ a).val ∘ₗ proj a) (v i))) =
        ∑ a : α, (Θ.compLinearMap fun _ ↦ (V a).subtype)
          (Function.update (fun s ↦ proj a (v s)) i ((ψ a).val (proj a (v i)))) := by
    intro i
    let u : Fin d → α → M := fun s a ↦
      if s = i then ((ψ a).val (proj a (v i)) : M) else (proj a (v s) : M)
    have hu_mem : ∀ s a, u s a ∈ V a := fun s a ↦ by by_cases hsi : s = i <;> simp [u, hsi]
    have hu_sum : (fun s ↦ ∑ a : α, u s a) =
        Function.update v i ((∑ a : α, (V a).subtype ∘ₗ (ψ a).val ∘ₗ proj a) (v i)) := by
      ext s
      by_cases hsi : s = i
      · subst hsi; simp [u]
      · simpa [u, hsi] using hsum (v s)
    rw [← hu_sum, horth.apply_sum_eq_sum hd1 u hu_mem]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [compLinearMap_apply]
    refine congrArg Θ (funext fun s ↦ ?_)
    by_cases hsi : s = i <;> simp [u, hsi]
  rw [hexp ⟨0, by omega⟩, hexp ⟨1, by omega⟩]
  exact Finset.sum_congr rfl fun a _ ↦ (ψ a).property (fun s ↦ proj a (v s))

end RangeAndRestriction

section InternalProjections

variable (Θ : MultilinearMap (RingHom.id R) (fun _ : Fin d ↦ M) N) (hd : 3 ≤ d) (hΘ : Θ.IsSymmetric)
  {α : Type*} [Fintype α] [DecidableEq α] {V : α → Submodule R M}
  (hV : DirectSum.IsInternal V) (horth : Θ.IsOrthogonalSubmodules V)

/-- Canonical projection idempotent in `Θ.harrisonCenter hd hΘ` onto the `a`-th summand of an
internal `Θ`-orthogonal direct sum decomposition `V : α → Submodule R M`. -/
noncomputable def orthogonalSubmoduleIdempotent (a : α) : Θ.harrisonCenter hd hΘ :=
  ⟨(V a).subtype ∘ₗ TauCeti.internalProjection hV.submodule_iSupIndep hV.submodule_iSup_eq_top a,
    by
      let ψ : ∀ b : α, (Θ.compLinearMap fun _ ↦ (V b).subtype).harrisonCenter hd
          (hΘ.compLinearMap (V b).subtype) := fun b ↦ if b = a then 1 else 0
      have hmem := sum_comp_mem_harrisonCenter (hd := hd) (hΘ := hΘ) horth
        (TauCeti.internalProjection hV.submodule_iSupIndep hV.submodule_iSup_eq_top)
        (TauCeti.sum_coe_internalProjection hV.submodule_iSupIndep hV.submodule_iSup_eq_top) ψ
      have heq : (∑ b : α, (V b).subtype ∘ₗ (ψ b).val ∘ₗ
          TauCeti.internalProjection hV.submodule_iSupIndep hV.submodule_iSup_eq_top b) =
          (V a).subtype ∘ₗ
            TauCeti.internalProjection hV.submodule_iSupIndep hV.submodule_iSup_eq_top a :=
        LinearMap.ext fun x ↦ by
          rw [LinearMap.sum_apply,
            Finset.sum_eq_single a (fun b _ hba ↦ by simp [ψ, hba]) (by simp)]
          simp [ψ]
      rwa [heq] at hmem⟩

/-- Underlying endomorphism formula for `MultilinearMap.orthogonalSubmoduleIdempotent`. -/
theorem coe_orthogonalSubmoduleIdempotent_def (a : α) :
    ((Θ.orthogonalSubmoduleIdempotent hd hΘ hV horth a : Θ.harrisonCenter hd hΘ) :
      Module.End R M) =
      (V a).subtype ∘ₗ
        TauCeti.internalProjection hV.submodule_iSupIndep hV.submodule_iSup_eq_top a := rfl

/-- `MultilinearMap.orthogonalSubmoduleIdempotent` maps every `x : M` into `V a`. -/
theorem orthogonalSubmoduleIdempotent_apply_mem (a : α) (x : M) :
    (Θ.orthogonalSubmoduleIdempotent hd hΘ hV horth a).val x ∈ V a :=
  (TauCeti.internalProjection hV.submodule_iSupIndep hV.submodule_iSup_eq_top a x).property

/-- `MultilinearMap.orthogonalSubmoduleIdempotent` acts as the identity on `V a`. -/
@[simp, grind =]
theorem coe_orthogonalSubmoduleIdempotent_apply_of_mem {a : α} {x : M} (hx : x ∈ V a) :
    (Θ.orthogonalSubmoduleIdempotent hd hΘ hV horth a).val x = x := by
  simp [coe_orthogonalSubmoduleIdempotent_def,
    TauCeti.internalProjection_apply_of_mem hV.submodule_iSupIndep hV.submodule_iSup_eq_top hx]

/-- `MultilinearMap.orthogonalSubmoduleIdempotent` annihilates `V b` for `b ≠ a`. -/
theorem coe_orthogonalSubmoduleIdempotent_apply_of_mem_ne {a b : α} (hba : b ≠ a) {x : M}
    (hx : x ∈ V b) : (Θ.orthogonalSubmoduleIdempotent hd hΘ hV horth a).val x = 0 := by
  simp [coe_orthogonalSubmoduleIdempotent_def,
    TauCeti.internalProjection_apply_eq_zero_of_mem_of_ne
      hV.submodule_iSupIndep hV.submodule_iSup_eq_top hba hx]

/-- The canonical projections of an internal `Θ`-orthogonal direct sum decomposition form a
`CompleteOrthogonalIdempotents` family in `Θ.harrisonCenter hd hΘ`. -/
theorem completeOrthogonalIdempotents_orthogonalSubmoduleIdempotent :
    CompleteOrthogonalIdempotents (Θ.orthogonalSubmoduleIdempotent hd hΘ hV horth) := by
  rw [CompleteOrthogonalIdempotents.iff_ortho_complete]
  refine ⟨fun a b hab ↦ Subtype.ext (LinearMap.ext fun x ↦ ?_),
    Subtype.ext (LinearMap.ext fun x ↦ ?_)⟩
  · exact Θ.coe_orthogonalSubmoduleIdempotent_apply_of_mem_ne hd hΘ hV horth hab.symm
      (Θ.orthogonalSubmoduleIdempotent_apply_mem hd hΘ hV horth b x)
  · rw [show ((∑ a, Θ.orthogonalSubmoduleIdempotent hd hΘ hV horth a :
        Θ.harrisonCenter hd hΘ) : Module.End R M) =
        ∑ a, (Θ.orthogonalSubmoduleIdempotent hd hΘ hV horth a).val from
      _root_.map_sum (Θ.harrisonCenter hd hΘ).val _ Finset.univ]
    simpa [LinearMap.sum_apply, coe_orthogonalSubmoduleIdempotent_def] using
      TauCeti.sum_coe_internalProjection hV.submodule_iSupIndep hV.submodule_iSup_eq_top x

/-- The range of `Θ.orthogonalSubmoduleIdempotent hd hΘ hV horth a` is `V a`. -/
@[simp, grind =]
theorem range_orthogonalSubmoduleIdempotent (a : α) :
    LinearMap.range (Θ.orthogonalSubmoduleIdempotent hd hΘ hV horth a).val = V a := by
  refine le_antisymm ?_
    fun x hx ↦ ⟨x, Θ.coe_orthogonalSubmoduleIdempotent_apply_of_mem hd hΘ hV horth hx⟩
  rintro _ ⟨x, rfl⟩
  exact Θ.orthogonalSubmoduleIdempotent_apply_mem hd hΘ hV horth a x

end InternalProjections

/-- Reconstructing canonical projections from the ranges of a `CompleteOrthogonalIdempotents`
family `e` in `Θ.harrisonCenter hd hΘ` recovers `e`. -/
@[simp]
theorem orthogonalSubmoduleIdempotent_range
    {Θ : MultilinearMap (RingHom.id R) (fun _ : Fin d ↦ M) N}
    {hd : 3 ≤ d} {hΘ : Θ.IsSymmetric} {α : Type*} [Fintype α] [DecidableEq α]
    {e : α → Θ.harrisonCenter hd hΘ} (he : CompleteOrthogonalIdempotents e) :
    Θ.orthogonalSubmoduleIdempotent hd hΘ
        (isInternal_range_of_completeOrthogonalIdempotents he)
        (isOrthogonalSubmodules_range_of_completeOrthogonalIdempotents he) = e := by
  ext a x
  have hcomp : ∑ b : α, (e b).val = 1 := (he.map (Θ.harrisonCenter hd hΘ).val.toRingHom).complete
  have hsum : ∑ b : α, (e b).val x = x := by
    simpa [LinearMap.sum_apply] using LinearMap.congr_fun hcomp x
  let hV := isInternal_range_of_completeOrthogonalIdempotents he
  let horth := isOrthogonalSubmodules_range_of_completeOrthogonalIdempotents he
  calc
    (Θ.orthogonalSubmoduleIdempotent hd hΘ hV horth a).val x
        = (Θ.orthogonalSubmoduleIdempotent hd hΘ hV horth a).val (∑ b : α, (e b).val x) := by
            rw [hsum]
    _ = ∑ b : α, (Θ.orthogonalSubmoduleIdempotent hd hΘ hV horth a).val ((e b).val x) :=
          _root_.map_sum (Θ.orthogonalSubmoduleIdempotent hd hΘ hV horth a).val _ Finset.univ
    _ = (e a).val x := by
          refine Finset.sum_eq_single a (fun b _ hba ↦ ?_) (by simp) |>.trans ?_
          · exact Θ.coe_orthogonalSubmoduleIdempotent_apply_of_mem_ne hd hΘ hV horth hba
              (LinearMap.mem_range_self _ x)
          · exact Θ.coe_orthogonalSubmoduleIdempotent_apply_of_mem hd hΘ hV horth
              (LinearMap.mem_range_self _ x)

section IdempotentSubmoduleEquiv

variable (Θ : MultilinearMap (RingHom.id R) (fun _ : Fin d ↦ M) N) (hd : 3 ≤ d) (hΘ : Θ.IsSymmetric)
  (α : Type*) [Fintype α] [DecidableEq α]

/-- Canonical bijection between complete families of orthogonal idempotents in
`Θ.harrisonCenter hd hΘ` and internal `Θ`-orthogonal direct sum decompositions of `M`. -/
noncomputable def orthogonalIdempotentsEquivSubmodules :
    {e : α → Θ.harrisonCenter hd hΘ // CompleteOrthogonalIdempotents e} ≃
      {V : α → Submodule R M // DirectSum.IsInternal V ∧ Θ.IsOrthogonalSubmodules V} where
  toFun e := ⟨fun a ↦ LinearMap.range (e.val a).val,
    isInternal_range_of_completeOrthogonalIdempotents e.property,
    isOrthogonalSubmodules_range_of_completeOrthogonalIdempotents e.property⟩
  invFun V := ⟨Θ.orthogonalSubmoduleIdempotent hd hΘ V.property.1 V.property.2,
    Θ.completeOrthogonalIdempotents_orthogonalSubmoduleIdempotent hd hΘ V.property.1 V.property.2⟩
  left_inv e := Subtype.ext (orthogonalSubmoduleIdempotent_range e.property)
  right_inv V := Subtype.ext (funext
      (Θ.range_orthogonalSubmoduleIdempotent hd hΘ V.property.1 V.property.2))

/-- Forward evaluation of `MultilinearMap.orthogonalIdempotentsEquivSubmodules`. -/
@[simp, grind =]
theorem orthogonalIdempotentsEquivSubmodules_apply
    (e : {e : α → Θ.harrisonCenter hd hΘ // CompleteOrthogonalIdempotents e}) (a : α) :
    (Θ.orthogonalIdempotentsEquivSubmodules hd hΘ α e).val a = LinearMap.range (e.val a).val := rfl

/-- Inverse evaluation of `MultilinearMap.orthogonalIdempotentsEquivSubmodules`. -/
@[simp, grind =]
theorem orthogonalIdempotentsEquivSubmodules_symm_apply
    (V : {V : α → Submodule R M // DirectSum.IsInternal V ∧ Θ.IsOrthogonalSubmodules V}) (a : α) :
    ((Θ.orthogonalIdempotentsEquivSubmodules hd hΘ α).symm V).val a =
      Θ.orthogonalSubmoduleIdempotent hd hΘ V.property.1 V.property.2 a := rfl

end IdempotentSubmoduleEquiv

/-- Under `Θ.IsNondegenerate`, every `φ ∈ Θ.harrisonCenter hd hΘ` preserves every summand `V a` of
an internal `Θ`-orthogonal direct sum decomposition. -/
theorem mapsTo_of_mem_harrisonCenter_of_isInternal
    {Θ : MultilinearMap (RingHom.id R) (fun _ : Fin d ↦ M) N}
    {hd : 3 ≤ d} {hΘ : Θ.IsSymmetric} {α : Type*} [Finite α] [DecidableEq α]
    {V : α → Submodule R M} (hnd : Θ.IsNondegenerate) (hV : DirectSum.IsInternal V)
    (horth : Θ.IsOrthogonalSubmodules V) (φ : Θ.harrisonCenter hd hΘ) (a : α) ⦃x : M⦄
    (hx : x ∈ V a) : φ.val x ∈ V a := by
  cases nonempty_fintype α
  let p := Θ.orthogonalSubmoduleIdempotent hd hΘ hV horth
  have hp := Θ.completeOrthogonalIdempotents_orthogonalSubmoduleIdempotent hd hΘ hV horth
  rw [← Θ.range_orthogonalSubmoduleIdempotent hd hΘ hV horth a] at hx ⊢
  exact mapsTo_range_of_mem_harrisonCenter hnd φ (p a) (hp.idem a) hx

/-- Product `R`-algebra equivalence from `Θ.harrisonCenter hd hΘ` onto `∀ a, Z(V a, Θ|_{V a})`
built from any `Θ`-orthogonal family `V` invariant under `Z(M, Θ)` equipped with projections `proj`
summing to the identity and satisfying `proj a|_{V b} = δ_{a, b}`. -/
def harrisonCenterSplitAlgEquiv (Θ : MultilinearMap (RingHom.id R) (fun _ : Fin d ↦ M) N)
    (hd : 3 ≤ d) (hΘ : Θ.IsSymmetric) {α : Type*} [Fintype α] {V : α → Submodule R M}
    (horth : Θ.IsOrthogonalSubmodules V)
    (hinv : ∀ (φ : Θ.harrisonCenter hd hΘ) (a : α) ⦃x : M⦄, x ∈ V a → φ.val x ∈ V a)
    (proj : ∀ a, M →ₗ[R] V a) (hsum : ∀ x : M, ∑ a : α, (proj a x : M) = x)
    (hsame : ∀ (b : α) (y : V b), proj b (y : M) = y)
    (hne : ∀ ⦃a b : α⦄, a ≠ b → ∀ y : V b, proj a (y : M) = 0) :
    Θ.harrisonCenter hd hΘ ≃ₐ[R]
      ∀ a : α, (Θ.compLinearMap fun _ ↦ (V a).subtype).harrisonCenter hd
        (hΘ.compLinearMap (V a).subtype) where
  toFun φ a := ⟨φ.val.restrict (hinv φ a), restrict_mem_harrisonCenter φ (hinv φ a)⟩
  invFun ψ := ⟨∑ a : α, (V a).subtype ∘ₗ (ψ a).val ∘ₗ proj a,
    sum_comp_mem_harrisonCenter horth proj hsum ψ⟩
  left_inv φ := by
    ext x
    calc
      (∑ a : α, (V a).subtype ∘ₗ (φ.val.restrict (hinv φ a)) ∘ₗ proj a) x
          = ∑ a : α, φ.val (proj a x : M) := by simp
      _ = φ.val (∑ a : α, (proj a x : M)) := (_root_.map_sum φ.val _ Finset.univ).symm
      _ = φ.val x := by rw [hsum]
  right_inv ψ := by
    ext b y
    change (∑ a : α, (V a).subtype ∘ₗ (ψ a).val ∘ₗ proj a) y = ((ψ b).val y : M)
    rw [LinearMap.sum_apply]
    refine Finset.sum_eq_single b (fun a _ hab ↦ ?_) (by simp) |>.trans ?_
    · simp [hne hab y]
    · simp [hsame b y]
  map_mul' _ _ := by ext a x; rfl
  map_add' _ _ := by ext a x; rfl
  map_smul' _ _ := by ext a x; rfl

/-- Computable product `R`-algebra equivalence from `Θ.harrisonCenter hd hΘ` onto the indexed
product of restricted Harrison centers over `LinearMap.range (e a).1` for a
`CompleteOrthogonalIdempotents` family `e : α → Θ.harrisonCenter hd hΘ`. -/
def harrisonCenterRangePiAlgEquiv (Θ : MultilinearMap (RingHom.id R) (fun _ : Fin d ↦ M) N)
    (hd : 3 ≤ d) (hΘ : Θ.IsSymmetric) {α : Type*} [Fintype α] (hnd : Θ.IsNondegenerate)
    {e : α → Θ.harrisonCenter hd hΘ} (he : CompleteOrthogonalIdempotents e) :
    Θ.harrisonCenter hd hΘ ≃ₐ[R]
      ∀ a : α, (Θ.compLinearMap fun _ ↦ (LinearMap.range (e a).val).subtype).harrisonCenter hd
        (hΘ.compLinearMap (LinearMap.range (e a).val).subtype) :=
  Θ.harrisonCenterSplitAlgEquiv hd hΘ
    (isOrthogonalSubmodules_range_of_completeOrthogonalIdempotents he)
    (fun φ a ↦ mapsTo_range_of_mem_harrisonCenter hnd φ (e a) (he.idem a))
    (fun a ↦ (e a).val.rangeRestrict)
    (fun x ↦ by
      have hcomp : ∑ a : α, (e a).val = 1 :=
        (he.map (Θ.harrisonCenter hd hΘ).val.toRingHom).complete
      simpa [LinearMap.sum_apply] using LinearMap.congr_fun hcomp x)
    (fun b y ↦ Subtype.ext <| (LinearMap.IsIdempotentElem.mem_range_iff
      ((he.idem b).map (Θ.harrisonCenter hd hΘ).val.toRingHom)).mp y.property)
    (fun a b hab y ↦ Subtype.ext <| by
      obtain ⟨z, hz⟩ := y.property
      rw [← hz]; simpa using LinearMap.congr_fun (congrArg Subtype.val (he.ortho hab)) z)

/-- Evaluation of `MultilinearMap.harrisonCenterRangePiAlgEquiv` on a vector `x`. -/
@[simp, grind =]
theorem coe_harrisonCenterRangePiAlgEquiv_apply
    (Θ : MultilinearMap (RingHom.id R) (fun _ : Fin d ↦ M) N)
    (hd : 3 ≤ d) (hΘ : Θ.IsSymmetric) {α : Type*} [Fintype α] (hnd : Θ.IsNondegenerate)
    {e : α → Θ.harrisonCenter hd hΘ} (he : CompleteOrthogonalIdempotents e)
    (φ : Θ.harrisonCenter hd hΘ) (a : α) (x : LinearMap.range (e a).val) :
    (((Θ.harrisonCenterRangePiAlgEquiv hd hΘ hnd he φ a).val x : LinearMap.range (e a).val) : M) =
      φ.val x := rfl

section PiAlgEquiv

variable (Θ : MultilinearMap (RingHom.id R) (fun _ : Fin d ↦ M) N) (hd : 3 ≤ d) (hΘ : Θ.IsSymmetric)
  {α : Type*} [Fintype α] [DecidableEq α] {V : α → Submodule R M}
  (hnd : Θ.IsNondegenerate) (hV : DirectSum.IsInternal V) (horth : Θ.IsOrthogonalSubmodules V)

/-- **Product `R`-algebra decomposition of the Harrison center**: when `Θ` is slotwise
nondegenerate and `V : α → Submodule R M` is an internal `Θ`-orthogonal direct sum decomposition of
`M`, restricting endomorphisms to each summand `V a` gives a canonical `R`-algebra isomorphism
`Z(M, Θ) ≃ₐ[R] ∀ a, Z(V a, Θ|_{V a})`. -/
noncomputable def harrisonCenterPiAlgEquiv :
    Θ.harrisonCenter hd hΘ ≃ₐ[R]
      ∀ a : α, (Θ.compLinearMap fun _ ↦ (V a).subtype).harrisonCenter hd
        (hΘ.compLinearMap (V a).subtype) :=
  Θ.harrisonCenterSplitAlgEquiv hd hΘ horth
    (mapsTo_of_mem_harrisonCenter_of_isInternal hnd hV horth)
    (TauCeti.internalProjection hV.submodule_iSupIndep hV.submodule_iSup_eq_top)
    (TauCeti.sum_coe_internalProjection hV.submodule_iSupIndep hV.submodule_iSup_eq_top)
    (fun _ y ↦ TauCeti.internalProjection_apply hV.submodule_iSupIndep hV.submodule_iSup_eq_top y)
    (fun _ _ hab y ↦ TauCeti.internalProjection_apply_of_ne
      hV.submodule_iSupIndep hV.submodule_iSup_eq_top hab.symm y)

/-- Forward evaluation of `MultilinearMap.harrisonCenterPiAlgEquiv` on `x : V a`. -/
@[simp, grind =]
theorem coe_harrisonCenterPiAlgEquiv_apply (φ : Θ.harrisonCenter hd hΘ) (a : α) (x : V a) :
    (((Θ.harrisonCenterPiAlgEquiv hd hΘ hnd hV horth φ a).val x : V a) : M) = φ.val x := rfl

/-- Inverse evaluation of `MultilinearMap.harrisonCenterPiAlgEquiv` on a vector `x ∈ V b`. -/
theorem coe_harrisonCenterPiAlgEquiv_symm_apply_of_mem
    (ψ : ∀ a : α, (Θ.compLinearMap fun _ ↦ (V a).subtype).harrisonCenter hd
      (hΘ.compLinearMap (V a).subtype))
    {b : α} {x : M} (hx : x ∈ V b) :
    ((Θ.harrisonCenterPiAlgEquiv hd hΘ hnd hV horth).symm ψ).val x = ((ψ b).val ⟨x, hx⟩ : M) := by
  simpa only [coe_harrisonCenterPiAlgEquiv_apply] using
    congrArg (fun g ↦ ((g b).val ⟨x, hx⟩ : M))
      ((Θ.harrisonCenterPiAlgEquiv hd hΘ hnd hV horth).apply_symm_apply ψ)

end PiAlgEquiv

end OrthogonalDecompositions

/-! ### Sharpness counterexamples and joint non-vacuity witnesses on `ℚ²` -/

section SharpnessWitnesses

/-- The symmetric bilinear dot product `B(u, v) = u 0 * v 0 + u 1 * v 1` on `Fin 2 → ℚ`. -/
def ratDotBilinearFinTwo : MultilinearMap (RingHom.id ℚ) (fun _ : Fin 2 ↦ Fin 2 → ℚ) ℚ :=
  (MultilinearMap.mkPiAlgebra ℚ (Fin 2) ℚ).compLinearMap (fun _ ↦ LinearMap.proj (0 : Fin 2)) +
    (MultilinearMap.mkPiAlgebra ℚ (Fin 2) ℚ).compLinearMap (fun _ ↦ LinearMap.proj (1 : Fin 2))

/-- Explicit definition of `MultilinearMap.ratDotBilinearFinTwo`. -/
theorem ratDotBilinearFinTwo_def : ratDotBilinearFinTwo =
    (MultilinearMap.mkPiAlgebra ℚ (Fin 2) ℚ).compLinearMap (fun _ ↦ LinearMap.proj (0 : Fin 2)) +
      (MultilinearMap.mkPiAlgebra ℚ (Fin 2) ℚ).compLinearMap
        (fun _ ↦ LinearMap.proj (1 : Fin 2)) := rfl

@[simp, grind =]
theorem ratDotBilinearFinTwo_apply (m : Fin 2 → Fin 2 → ℚ) :
    ratDotBilinearFinTwo m = m 0 0 * m 1 0 + m 0 1 * m 1 1 := by
  simp [ratDotBilinearFinTwo_def, Fin.prod_univ_two]

/-- `MultilinearMap.ratDotBilinearFinTwo` is symmetric. -/
theorem isSymmetric_ratDotBilinearFinTwo : ratDotBilinearFinTwo.IsSymmetric :=
  ((isSymmetric_mkPiAlgebra (R := ℚ) (ι := Fin 2)).compLinearMap
    (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 0)).add
    ((isSymmetric_mkPiAlgebra (R := ℚ) (ι := Fin 2)).compLinearMap
      (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 1))

/-- `MultilinearMap.ratDotBilinearFinTwo` is slotwise nondegenerate. -/
theorem isNondegenerate_ratDotBilinearFinTwo : ratDotBilinearFinTwo.IsNondegenerate := by
  rw [isSymmetric_ratDotBilinearFinTwo.isNondegenerate_iff_isSlotNondegenerate 0,
    isSlotNondegenerate_iff]
  intro x hx
  have h0 : x 0 = 0 := by simpa using hx ![x, ![1, 0]] rfl
  have h1 : x 1 = 0 := by simpa using hx ![x, ![0, 1]] rfl
  ext i; fin_cases i <;> assumption

/-- **Sharpness of `3 ≤ d`**: for the symmetric nondegenerate bilinear dot product
`ratDotBilinearFinTwo` on `Fin 2 → ℚ` (`d = 2`), the set of self-adjoint endomorphisms
`{φ : Module.End ℚ (Fin 2 → ℚ) | ∀ u v, B ![φ u, v] = B ![u, φ v]}` is not closed under
multiplication. -/
theorem exists_not_mul_closed_ratDotBilinearFinTwo :
    ∃ φ ψ : Module.End ℚ (Fin 2 → ℚ),
      (∀ u v : Fin 2 → ℚ, ratDotBilinearFinTwo ![φ u, v] = ratDotBilinearFinTwo ![u, φ v]) ∧
      (∀ u v : Fin 2 → ℚ, ratDotBilinearFinTwo ![ψ u, v] = ratDotBilinearFinTwo ![u, ψ v]) ∧
      ¬ ∀ u v : Fin 2 → ℚ,
        ratDotBilinearFinTwo ![(φ * ψ) u, v] = ratDotBilinearFinTwo ![u, (φ * ψ) v] := by
  let φ : Module.End ℚ (Fin 2 → ℚ) :=
    LinearMap.single ℚ (fun _ : Fin 2 ↦ ℚ) 0 ∘ₗ LinearMap.proj 0 -
      LinearMap.single ℚ (fun _ : Fin 2 ↦ ℚ) 1 ∘ₗ LinearMap.proj 1
  let ψ : Module.End ℚ (Fin 2 → ℚ) :=
    LinearMap.single ℚ (fun _ : Fin 2 ↦ ℚ) 0 ∘ₗ LinearMap.proj 1 +
      LinearMap.single ℚ (fun _ : Fin 2 ↦ ℚ) 1 ∘ₗ LinearMap.proj 0
  refine ⟨φ, ψ, fun u v ↦ by simp [φ], fun u v ↦ by simp [ψ]; ring, fun hmul ↦ ?_⟩
  have hbad := hmul ![1, 0] ![0, 1]; simp [φ, ψ] at hbad; norm_num at hbad

/-- The degenerate symmetric trilinear map `Θ(u, v, w) = u 0 * v 0 * w 0` on `Fin 2 → ℚ`. -/
def ratFirstCoordCubicFinTwo : MultilinearMap (RingHom.id ℚ) (fun _ : Fin 3 ↦ Fin 2 → ℚ) ℚ :=
  (MultilinearMap.mkPiAlgebra ℚ (Fin 3) ℚ).compLinearMap (fun _ ↦ LinearMap.proj (0 : Fin 2))

/-- Explicit definition of `MultilinearMap.ratFirstCoordCubicFinTwo`. -/
theorem ratFirstCoordCubicFinTwo_def : ratFirstCoordCubicFinTwo =
    (MultilinearMap.mkPiAlgebra ℚ (Fin 3) ℚ).compLinearMap
      (fun _ ↦ LinearMap.proj (0 : Fin 2)) := rfl

/-- Evaluating `MultilinearMap.ratFirstCoordCubicFinTwo` at `m` computes `m 0 0 * m 1 0 * m 2 0`. -/
@[simp, grind =]
theorem ratFirstCoordCubicFinTwo_apply (m : Fin 3 → Fin 2 → ℚ) :
    ratFirstCoordCubicFinTwo m = m 0 0 * m 1 0 * m 2 0 := by
  simp [ratFirstCoordCubicFinTwo_def, Fin.prod_univ_three, mul_assoc]

/-- `MultilinearMap.ratFirstCoordCubicFinTwo` is symmetric. -/
theorem isSymmetric_ratFirstCoordCubicFinTwo : ratFirstCoordCubicFinTwo.IsSymmetric :=
  (isSymmetric_mkPiAlgebra (R := ℚ) (ι := Fin 3)).compLinearMap
    (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 0)

/-- `MultilinearMap.ratFirstCoordCubicFinTwo` is not slotwise nondegenerate. -/
theorem not_isNondegenerate_ratFirstCoordCubicFinTwo :
    ¬ ratFirstCoordCubicFinTwo.IsNondegenerate := fun hnd ↦ by
  have hmem : (![0, 1] : Fin 2 → ℚ) ∈ ratFirstCoordCubicFinTwo.slotRadical 0 := fun m hm ↦ by
    simp [hm]
  exact one_ne_zero (α := ℚ)
    (by simpa using congrFun (hnd.eq_zero_of_mem_slotRadical hmem) (1 : Fin 2))

/-- **Sharpness of `IsNondegenerate`**: for the degenerate symmetric trilinear map
`ratFirstCoordCubicFinTwo` on `Fin 2 → ℚ` (`d = 3`), its Harrison center is not commutative. -/
theorem exists_mul_ne_comm_harrisonCenter_ratFirstCoordCubicFinTwo :
    ∃ a b : ratFirstCoordCubicFinTwo.harrisonCenter (by decide)
      isSymmetric_ratFirstCoordCubicFinTwo, a * b ≠ b * a := by
  refine ⟨⟨LinearMap.single ℚ (fun _ : Fin 2 ↦ ℚ) 1 ∘ₗ LinearMap.proj 1, fun _ ↦ by simp⟩,
    ⟨LinearMap.single ℚ (fun _ : Fin 2 ↦ ℚ) 1 ∘ₗ LinearMap.proj 0, fun _ ↦ by simp⟩, fun hEq ↦ ?_⟩
  have hval := congrFun (LinearMap.congr_fun (congrArg Subtype.val hEq) ![1, 0]) 1
  simp at hval

/-- The nondegenerate symmetric diagonal trilinear map
`Θ(u, v, w) = u 0 * v 0 * w 0 + u 1 * v 1 * w 1` on `Fin 2 → ℚ`. -/
def ratDiagCubicFinTwo : MultilinearMap (RingHom.id ℚ) (fun _ : Fin 3 ↦ Fin 2 → ℚ) ℚ :=
  (MultilinearMap.mkPiAlgebra ℚ (Fin 3) ℚ).compLinearMap (fun _ ↦ LinearMap.proj (0 : Fin 2)) +
    (MultilinearMap.mkPiAlgebra ℚ (Fin 3) ℚ).compLinearMap (fun _ ↦ LinearMap.proj (1 : Fin 2))

/-- Explicit definition of `MultilinearMap.ratDiagCubicFinTwo`. -/
theorem ratDiagCubicFinTwo_def : ratDiagCubicFinTwo =
    (MultilinearMap.mkPiAlgebra ℚ (Fin 3) ℚ).compLinearMap (fun _ ↦ LinearMap.proj (0 : Fin 2)) +
      (MultilinearMap.mkPiAlgebra ℚ (Fin 3) ℚ).compLinearMap
        (fun _ ↦ LinearMap.proj (1 : Fin 2)) := rfl

@[simp, grind =]
theorem ratDiagCubicFinTwo_apply (m : Fin 3 → Fin 2 → ℚ) :
    ratDiagCubicFinTwo m = m 0 0 * m 1 0 * m 2 0 + m 0 1 * m 1 1 * m 2 1 := by
  simp [ratDiagCubicFinTwo_def, Fin.prod_univ_three, mul_assoc]

/-- `MultilinearMap.ratDiagCubicFinTwo` is symmetric. -/
theorem isSymmetric_ratDiagCubicFinTwo : ratDiagCubicFinTwo.IsSymmetric :=
  ((isSymmetric_mkPiAlgebra (R := ℚ) (ι := Fin 3)).compLinearMap
    (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 0)).add
    ((isSymmetric_mkPiAlgebra (R := ℚ) (ι := Fin 3)).compLinearMap
      (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 1))

/-- `MultilinearMap.ratDiagCubicFinTwo` is slotwise nondegenerate. -/
theorem isNondegenerate_ratDiagCubicFinTwo : ratDiagCubicFinTwo.IsNondegenerate := by
  rw [isSymmetric_ratDiagCubicFinTwo.isNondegenerate_iff_isSlotNondegenerate 0,
    isSlotNondegenerate_iff]
  intro x hx
  have h0 : x 0 = 0 := by simpa using hx ![x, ![1, 0], ![1, 0]] rfl
  have h1 : x 1 = 0 := by simpa using hx ![x, ![0, 1], ![0, 1]] rfl
  ext i; fin_cases i <;> assumption

/-- **Joint non-vacuity witness on `ℚ²`**: `ratDiagCubicFinTwo` is symmetric and slotwise
nondegenerate of degree `3`, and its Harrison center admits a complete family of two nonzero
orthogonal idempotents. -/
theorem exists_nontrivial_completeOrthogonalIdempotents_ratDiagCubicFinTwo :
    ∃ e : Fin 2 → ratDiagCubicFinTwo.harrisonCenter (by decide) isSymmetric_ratDiagCubicFinTwo,
      CompleteOrthogonalIdempotents e ∧ ∀ i : Fin 2, e i ≠ 0 := by
  let hd3 : 3 ≤ 3 := Nat.le_refl 3
  let e : Fin 2 → ratDiagCubicFinTwo.harrisonCenter hd3 isSymmetric_ratDiagCubicFinTwo :=
    fun i ↦ ⟨LinearMap.single ℚ (fun _ : Fin 2 ↦ ℚ) i ∘ₗ LinearMap.proj i, fun v ↦ by
      fin_cases i <;> simp⟩
  refine ⟨e, CompleteOrthogonalIdempotents.iff_ortho_complete.mpr
    ⟨fun i j hij ↦ Subtype.ext (LinearMap.ext fun x ↦ by fin_cases i <;> fin_cases j <;>
      simp [e] at hij ⊢), Subtype.ext (LinearMap.ext fun x ↦ ?_)⟩, fun i h0 ↦ ?_⟩
  · rw [show ((∑ j, e j : ratDiagCubicFinTwo.harrisonCenter hd3
        isSymmetric_ratDiagCubicFinTwo) : Module.End ℚ (Fin 2 → ℚ)) = ∑ j, (e j).val from
      _root_.map_sum (ratDiagCubicFinTwo.harrisonCenter hd3
        isSymmetric_ratDiagCubicFinTwo).val e Finset.univ]
    ext k; fin_cases k <;> simp [e, Fin.sum_univ_two]
  · have hval := congrFun (LinearMap.congr_fun (congrArg Subtype.val h0) (Pi.single i 1)) i
    simp [e] at hval

end SharpnessWitnesses

end MultilinearMap
