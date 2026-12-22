module

public import Mathlib.Data.Matrix.Basic

import PaperLib.LinearAlgebra.Matrix.ThreeUnitSum
import Mathlib.Algebra.BigOperators.Fin

/-!
# Endomorphisms of Finite Direct Powers as Sums of Three Automorphisms

For any additive abelian group `G`, the endomorphism ring `AddMonoid.End (G × G)` is canonically
isomorphic as a ring to `Matrix (Fin 2) (Fin 2) (AddMonoid.End G)`, and more generally
`AddMonoid.End (Fin n → G)` is canonically isomorphic to `Matrix (Fin n) (Fin n) (AddMonoid.End G)`.
Combining these ring equivalences with Henriksen's three-unit matrix decomposition
(`PaperLib.LinearAlgebra.Matrix.ThreeUnitSum`) shows that every endomorphism of `G × G` (and
every endomorphism of `Fin n → G` for `2 ≤ n`) is a sum of three automorphisms.

## Main declarations

- `AddMonoid.End.prodRingEquivMatrixFinTwo` and `AddMonoid.End.piRingEquivMatrix`: canonical ring
  isomorphisms from `AddMonoid.End (G × G)` and `AddMonoid.End (Fin n → G)` to matrix rings over
  `AddMonoid.End G`.
- `AddMonoid.End.addAutOfUnit`: bundled conversion from `(AddMonoid.End G)ˣ` to `AddAut G`.
- `AddMonoid.End.exists_addAut_add_addAut_add_addAut_prod` and
  `AddMonoid.End.exists_addAut_add_addAut_add_addAut_pi`: every endomorphism of `G × G` (and
  `Fin n → G` for `2 ≤ n`) is a sum of three additive automorphisms.
- `AddMonoid.End.fst_eq_addAut_sum_int_prod`: positive witness on `ℤ × ℤ`.

## References

* Andrey R. Chekhlov, Peter V. Danchev, *Solution to the Uniformly Fully Inert Subgroups Problem
  for Abelian Groups*, arXiv:2307.15932 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace AddMonoid.End

section DirectPowerRingEquiv

variable (G : Type*) [AddCommGroup G]

private lemma sum_end_apply {ι : Type*} (s : Finset ι) (f : ι → AddMonoid.End G) (x : G) :
    (∑ k ∈ s, f k) x = ∑ k ∈ s, f k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg (fun y ↦ f a x + y) ih

/-- Canonical ring isomorphism `AddMonoid.End (G × G) ≃+* Matrix (Fin 2) (Fin 2) (AddMonoid.End G)`
identifying each endomorphism of a direct square with its `2 × 2` endomorphism matrix. -/
def prodRingEquivMatrixFinTwo :
    AddMonoid.End (G × G) ≃+* Matrix (Fin 2) (Fin 2) (AddMonoid.End G) where
  toFun φ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => (AddMonoidHom.fst G G).comp (φ.comp (AddMonoidHom.inl G G))
    | 0, 1 => (AddMonoidHom.fst G G).comp (φ.comp (AddMonoidHom.inr G G))
    | 1, 0 => (AddMonoidHom.snd G G).comp (φ.comp (AddMonoidHom.inl G G))
    | 1, 1 => (AddMonoidHom.snd G G).comp (φ.comp (AddMonoidHom.inr G G))
  invFun M :=
    { toFun := fun p ↦ (M 0 0 p.1 + M 0 1 p.2, M 1 0 p.1 + M 1 1 p.2)
      map_zero' := by simp
      map_add' := fun p q ↦ by ext <;> simp [add_assoc, add_left_comm] }
  left_inv φ := by
    apply AddMonoidHom.ext
    intro p
    have hp : p = (p.1, 0) + (0, p.2) := by ext <;> simp
    ext
    · change (φ (p.1, 0)).1 + (φ (0, p.2)).1 = (φ p).1
      conv_rhs => rw [hp, map_add]
      rfl
    · change (φ (p.1, 0)).2 + (φ (0, p.2)).2 = (φ p).2
      conv_rhs => rw [hp, map_add]
      rfl
  right_inv M := by
    ext i j x
    fin_cases i <;> fin_cases j
    · change M 0 0 x + M 0 1 0 = M 0 0 x; simp
    · change M 0 0 0 + M 0 1 x = M 0 1 x; simp
    · change M 1 0 x + M 1 1 0 = M 1 0 x; simp
    · change M 1 0 0 + M 1 1 x = M 1 1 x; simp
  map_mul' φ ψ := by
    ext i j x
    rw [Matrix.mul_apply, sum_end_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j
    · have hdecomp : ψ (x, 0) = ((ψ (x, 0)).1, 0) + (0, (ψ (x, 0)).2) := by ext <;> simp
      change (φ (ψ (x, 0))).1 = (φ ((ψ (x, 0)).1, 0)).1 + (φ (0, (ψ (x, 0)).2)).1
      conv_lhs => rw [hdecomp, map_add]
      rfl
    · have hdecomp : ψ (0, x) = ((ψ (0, x)).1, 0) + (0, (ψ (0, x)).2) := by ext <;> simp
      change (φ (ψ (0, x))).1 = (φ ((ψ (0, x)).1, 0)).1 + (φ (0, (ψ (0, x)).2)).1
      conv_lhs => rw [hdecomp, map_add]
      rfl
    · have hdecomp : ψ (x, 0) = ((ψ (x, 0)).1, 0) + (0, (ψ (x, 0)).2) := by ext <;> simp
      change (φ (ψ (x, 0))).2 = (φ ((ψ (x, 0)).1, 0)).2 + (φ (0, (ψ (x, 0)).2)).2
      conv_lhs => rw [hdecomp, map_add]
      rfl
    · have hdecomp : ψ (0, x) = ((ψ (0, x)).1, 0) + (0, (ψ (0, x)).2) := by ext <;> simp
      change (φ (ψ (0, x))).2 = (φ ((ψ (0, x)).1, 0)).2 + (φ (0, (ψ (0, x)).2)).2
      conv_lhs => rw [hdecomp, map_add]
      rfl
  map_add' φ ψ := by
    ext i j x
    fin_cases i <;> fin_cases j <;> rfl

/-- Definitional specification of `AddMonoid.End.prodRingEquivMatrixFinTwo`. -/
theorem prodRingEquivMatrixFinTwo_def (φ : AddMonoid.End (G × G)) (i j : Fin 2) :
    prodRingEquivMatrixFinTwo G φ i j =
      match i, j with
      | 0, 0 => (AddMonoidHom.fst G G).comp (φ.comp (AddMonoidHom.inl G G))
      | 0, 1 => (AddMonoidHom.fst G G).comp (φ.comp (AddMonoidHom.inr G G))
      | 1, 0 => (AddMonoidHom.snd G G).comp (φ.comp (AddMonoidHom.inl G G))
      | 1, 1 => (AddMonoidHom.snd G G).comp (φ.comp (AddMonoidHom.inr G G)) := by
  rfl

@[simp, grind =]
theorem prodRingEquivMatrixFinTwo_zero_zero (φ : AddMonoid.End (G × G)) :
    prodRingEquivMatrixFinTwo G φ 0 0 =
      (AddMonoidHom.fst G G).comp (φ.comp (AddMonoidHom.inl G G)) := by
  rfl

@[simp, grind =]
theorem prodRingEquivMatrixFinTwo_zero_one (φ : AddMonoid.End (G × G)) :
    prodRingEquivMatrixFinTwo G φ 0 1 =
      (AddMonoidHom.fst G G).comp (φ.comp (AddMonoidHom.inr G G)) := by
  rfl

@[simp, grind =]
theorem prodRingEquivMatrixFinTwo_one_zero (φ : AddMonoid.End (G × G)) :
    prodRingEquivMatrixFinTwo G φ 1 0 =
      (AddMonoidHom.snd G G).comp (φ.comp (AddMonoidHom.inl G G)) := by
  rfl

@[simp, grind =]
theorem prodRingEquivMatrixFinTwo_one_one (φ : AddMonoid.End (G × G)) :
    prodRingEquivMatrixFinTwo G φ 1 1 =
      (AddMonoidHom.snd G G).comp (φ.comp (AddMonoidHom.inr G G)) := by
  rfl

@[simp, grind =]
theorem prodRingEquivMatrixFinTwo_symm_apply
    (M : Matrix (Fin 2) (Fin 2) (AddMonoid.End G)) (p : G × G) :
    (prodRingEquivMatrixFinTwo G).symm M p =
      (M 0 0 p.1 + M 0 1 p.2, M 1 0 p.1 + M 1 1 p.2) := by
  rfl

/-- Canonical ring isomorphism `AddMonoid.End (Fin n → G) ≃+* Matrix (Fin n) (Fin n)
(AddMonoid.End G)` for any `n : ℕ`. -/
def piRingEquivMatrix (n : ℕ) :
    AddMonoid.End (Fin n → G) ≃+* Matrix (Fin n) (Fin n) (AddMonoid.End G) where
  toFun φ := Matrix.of fun i j ↦
    (Pi.evalAddMonoidHom (fun _ : Fin n ↦ G) i).comp
      (φ.comp (AddMonoidHom.single (fun _ : Fin n ↦ G) j))
  invFun M :=
    { toFun := fun v i ↦ ∑ j : Fin n, M i j (v j)
      map_zero' := by ext i; simp
      map_add' := fun u v ↦ by
        ext i
        simp [Finset.sum_add_distrib] }
  left_inv φ := by
    ext v i
    have hv : v = ∑ j : Fin n, Pi.single j (v j) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      ∑ j : Fin n, φ (Pi.single j (v j)) i
        = (∑ j : Fin n, φ (Pi.single j (v j))) i := (Finset.sum_apply i _ _).symm
      _ = φ (∑ j : Fin n, Pi.single j (v j)) i := by rw [map_sum]
      _ = φ v i := by rw [← hv]
  right_inv M := by
    ext i j x
    change ∑ k : Fin n, M i k ((Pi.single j x : Fin n → G) k) = M i j x
    simp [Pi.single_apply, apply_ite (M i _)]
  map_mul' φ ψ := by
    ext i j x
    have hdecomp : ψ (Pi.single j x) = ∑ k : Fin n, Pi.single k (ψ (Pi.single j x) k) := by
      ext m
      simp [Finset.sum_apply, Pi.single_apply]
    let toMat : AddMonoid.End (Fin n → G) → Matrix (Fin n) (Fin n) (AddMonoid.End G) :=
      fun θ ↦ Matrix.of fun r s ↦
        (Pi.evalAddMonoidHom (fun _ : Fin n ↦ G) r).comp
          (θ.comp (AddMonoidHom.single (fun _ : Fin n ↦ G) s))
    have hL : toMat (φ * ψ) i j x = φ (ψ (Pi.single j x)) i := rfl
    have hR : (toMat φ * toMat ψ) i j x =
        ∑ k : Fin n, φ (Pi.single k (ψ (Pi.single j x) k)) i := by
      rw [Matrix.mul_apply, sum_end_apply]
      rfl
    change toMat (φ * ψ) i j x = (toMat φ * toMat ψ) i j x
    rw [hL, hR]
    conv_lhs => rw [hdecomp, map_sum]
    exact Finset.sum_apply i _ _
  map_add' φ ψ := by
    ext i j x
    change (φ (Pi.single j x) + ψ (Pi.single j x)) i =
      (φ (Pi.single j x)) i + (ψ (Pi.single j x)) i
    rfl

/-- Definitional specification of `AddMonoid.End.piRingEquivMatrix`. -/
theorem piRingEquivMatrix_def (n : ℕ) (φ : AddMonoid.End (Fin n → G)) (i j : Fin n) :
    piRingEquivMatrix G n φ i j =
      (Pi.evalAddMonoidHom (fun _ : Fin n ↦ G) i).comp
        (φ.comp (AddMonoidHom.single (fun _ : Fin n ↦ G) j)) := by
  rfl

@[simp, grind =]
theorem piRingEquivMatrix_apply (n : ℕ) (φ : AddMonoid.End (Fin n → G)) (i j : Fin n) :
    piRingEquivMatrix G n φ i j =
      (Pi.evalAddMonoidHom (fun _ : Fin n ↦ G) i).comp
        (φ.comp (AddMonoidHom.single (fun _ : Fin n ↦ G) j)) := by
  rfl

@[simp, grind =]
theorem piRingEquivMatrix_symm_apply (n : ℕ)
    (M : Matrix (Fin n) (Fin n) (AddMonoid.End G)) (v : Fin n → G) (i : Fin n) :
    (piRingEquivMatrix G n).symm M v i = ∑ j : Fin n, M i j (v j) := by
  rfl

end DirectPowerRingEquiv

section AutomorphismSum

variable {G : Type*} [AddCommGroup G]

/-- Converts a unit of `AddMonoid.End G` into an additive automorphism `AddAut G`. -/
def addAutOfUnit (u : (AddMonoid.End G)ˣ) : AddAut G where
  toFun := (u : AddMonoid.End G)
  invFun := ((u⁻¹ : (AddMonoid.End G)ˣ) : AddMonoid.End G)
  left_inv x := by
    change (((u⁻¹ : (AddMonoid.End G)ˣ) * u : (AddMonoid.End G)ˣ) : AddMonoid.End G) x = x
    simp
  right_inv x := by
    change ((u * (u⁻¹ : (AddMonoid.End G)ˣ) : (AddMonoid.End G)ˣ) : AddMonoid.End G) x = x
    simp
  map_add' := map_add (u : AddMonoid.End G)

/-- Definitional specification of `AddMonoid.End.addAutOfUnit`. -/
theorem addAutOfUnit_def (u : (AddMonoid.End G)ˣ) :
    (addAutOfUnit u).toAddMonoidHom = (u : AddMonoid.End G) := by
  rfl

@[simp, grind =]
theorem coe_addAutOfUnit (u : (AddMonoid.End G)ˣ) :
    ((addAutOfUnit u : AddAut G) : G →+ G) = (u : AddMonoid.End G) := by
  rfl

@[simp, grind =]
theorem addAutOfUnit_apply (u : (AddMonoid.End G)ˣ) (x : G) :
    addAutOfUnit u x = (u : AddMonoid.End G) x := by
  rfl

/-- Every endomorphism of a direct square `G × G` of an abelian group is the sum of three
automorphisms of `G × G`. -/
theorem exists_addAut_add_addAut_add_addAut_prod (φ : AddMonoid.End (G × G)) :
    ∃ α₁ α₂ α₃ : AddAut (G × G),
      φ = α₁.toAddMonoidHom + α₂.toAddMonoidHom + α₃.toAddMonoidHom := by
  let e := prodRingEquivMatrixFinTwo G
  obtain ⟨U₁, U₂, U₃, h₁, h₂, h₃, hsum⟩ :=
    Matrix.exists_isUnit_add_isUnit_add_isUnit_fin_two (e φ)
  rcases h₁.map e.symm.toMonoidHom with ⟨u₁, hu₁⟩
  rcases h₂.map e.symm.toMonoidHom with ⟨u₂, hu₂⟩
  rcases h₃.map e.symm.toMonoidHom with ⟨u₃, hu₃⟩
  refine ⟨addAutOfUnit u₁, addAutOfUnit u₂, addAutOfUnit u₃, ?_⟩
  simp only [addAutOfUnit_def, hu₁, hu₂, hu₃]
  calc
    φ = e.symm (e φ) := (e.symm_apply_apply φ).symm
    _ = e.symm (U₁ + U₂ + U₃) := by rw [hsum]
    _ = e.symm U₁ + e.symm U₂ + e.symm U₃ := by simp [map_add]

/-- Every endomorphism of a finite direct power `Fin n → G` (`2 ≤ n`) of an abelian group is the
sum of three automorphisms of `Fin n → G`. -/
theorem exists_addAut_add_addAut_add_addAut_pi {n : ℕ} (hn : 2 ≤ n)
    (φ : AddMonoid.End (Fin n → G)) :
    ∃ α₁ α₂ α₃ : AddAut (Fin n → G),
      φ = α₁.toAddMonoidHom + α₂.toAddMonoidHom + α₃.toAddMonoidHom := by
  let e := piRingEquivMatrix G n
  obtain ⟨U₁, U₂, U₃, h₁, h₂, h₃, hsum⟩ :=
    Matrix.exists_isUnit_add_isUnit_add_isUnit hn (e φ)
  rcases h₁.map e.symm.toMonoidHom with ⟨u₁, hu₁⟩
  rcases h₂.map e.symm.toMonoidHom with ⟨u₂, hu₂⟩
  rcases h₃.map e.symm.toMonoidHom with ⟨u₃, hu₃⟩
  refine ⟨addAutOfUnit u₁, addAutOfUnit u₂, addAutOfUnit u₃, ?_⟩
  simp only [addAutOfUnit_def, hu₁, hu₂, hu₃]
  calc
    φ = e.symm (e φ) := (e.symm_apply_apply φ).symm
    _ = e.symm (U₁ + U₂ + U₃) := by rw [hsum]
    _ = e.symm U₁ + e.symm U₂ + e.symm U₃ := by simp [map_add]

/-- Positive witness on `ℤ × ℤ`: the first-coordinate projection endomorphism `(x, y) ↦ (x, 0)`
decomposes explicitly as the sum of three automorphisms of `ℤ × ℤ`. -/
theorem fst_eq_addAut_sum_int_prod :
    ∃ α₁ α₂ α₃ : AddAut (ℤ × ℤ),
      (AddMonoidHom.inl ℤ ℤ).comp (AddMonoidHom.fst ℤ ℤ) =
        α₁.toAddMonoidHom + α₂.toAddMonoidHom + α₃.toAddMonoidHom :=
  exists_addAut_add_addAut_add_addAut_prod
    ((AddMonoidHom.inl ℤ ℤ).comp (AddMonoidHom.fst ℤ ℤ))

end AutomorphismSum

end AddMonoid.End
