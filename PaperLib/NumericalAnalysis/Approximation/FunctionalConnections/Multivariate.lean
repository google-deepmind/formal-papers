module

public import PaperLib.NumericalAnalysis.Approximation.FunctionalConnections.CoordinateSlice

/-!
# Recursive Multivariate Theory of Functional Connections

This module develops the recursive `n`-dimensional Theory of Functional Connections (TFC) on
arbitrary finite product domains `(j : Fin n) → A j`, folding single-coordinate steps
`FunctionalConnections.coordStepWith` (and field-level `FunctionalConnections.coordStep`) across
lists of coordinates and `List.finRange n`.

Under scalar-action compatibility, invertible scalar support matrices, pairwise commutation of
coordinate-slice operators, and boundary compatibility of the target slice functions, the
recursive TFC operator simultaneously satisfies all coordinate constraints across every dimension,
reproduces simultaneous solutions, is idempotent, and parametrizes the full constrained affine
subspace.

## Main declarations

- Ring-level recursive `n`-dimensional TFC operators:
  `FunctionalConnections.recursiveFoldWith`, `FunctionalConnections.recursiveFoldWith_def`,
  `FunctionalConnections.recursiveFoldWith_nil`, `FunctionalConnections.recursiveFoldWith_cons`,
  `FunctionalConnections.recursiveFoldWith_append`,
  `FunctionalConnections.sliceOp_recursiveFoldWith`,
  `FunctionalConnections.recursiveFoldWith_eq_self`, `FunctionalConnections.recursiveWith`,
  `FunctionalConnections.recursiveWith_def`, `FunctionalConnections.apply_recursiveWith`,
  `FunctionalConnections.recursiveWith_eq_self`, `FunctionalConnections.recursiveWith_idempotent`,
  `FunctionalConnections.range_recursiveWith_eq`.
- Field-level recursive `n`-dimensional TFC operators:
  `FunctionalConnections.recursiveFold`, `FunctionalConnections.recursiveFold_def`,
  `FunctionalConnections.recursive`, `FunctionalConnections.recursive_def`,
  `FunctionalConnections.apply_recursive`, `FunctionalConnections.recursive_eq_self`,
  `FunctionalConnections.recursive_idempotent`, `FunctionalConnections.range_recursive_eq`.

## References

* Carl Leake, *The Theory of Functional Connections on Vector Spaces*, arXiv:2302.10223 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace FunctionalConnections

section Recursive

section CommRing

variable {n : ℕ} {A : Fin n → Type*} {ι : Fin n → Type*} [∀ k, Fintype (ι k)]
variable {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]

/-- Sequential composition of `FunctionalConnections.coordStepWith` along a list `order` of
coordinates on `(j : Fin n) → A j`. -/
def recursiveFoldWith (order : List (Fin n)) (C : (k : Fin n) → ι k → (A k → V) →ₗ[F] V)
    (κ : (k : Fin n) → ι k → CoordComplement A k → V) (s : (k : Fin n) → ι k → A k → F)
    (α : (k : Fin n) → Matrix (ι k) (ι k) F) (g : ((j : Fin n) → A j) → V) :
    ((j : Fin n) → A j) → V :=
  order.foldl (fun u k ↦ coordStepWith k (C k) (κ k) (s k) (α k) u) g

/-- Definitional unfolding of `FunctionalConnections.recursiveFoldWith`. -/
theorem recursiveFoldWith_def (order : List (Fin n)) (C : (k : Fin n) → ι k → (A k → V) →ₗ[F] V)
    (κ : (k : Fin n) → ι k → CoordComplement A k → V) (s : (k : Fin n) → ι k → A k → F)
    (α : (k : Fin n) → Matrix (ι k) (ι k) F) (g : ((j : Fin n) → A j) → V) :
    recursiveFoldWith order C κ s α g =
      order.foldl (fun u k ↦ coordStepWith k (C k) (κ k) (s k) (α k) u) g :=
  rfl

/-- Folding over the empty coordinate list returns `g` unchanged. -/
@[simp, grind =]
theorem recursiveFoldWith_nil (C : (k : Fin n) → ι k → (A k → V) →ₗ[F] V)
    (κ : (k : Fin n) → ι k → CoordComplement A k → V) (s : (k : Fin n) → ι k → A k → F)
    (α : (k : Fin n) → Matrix (ι k) (ι k) F) (g : ((j : Fin n) → A j) → V) :
    recursiveFoldWith [] C κ s α g = g :=
  rfl

/-- Folding over `k :: ks` applies `coordStepWith k` first and then folds `ks`. -/
@[simp, grind =]
theorem recursiveFoldWith_cons (k : Fin n) (ks : List (Fin n))
    (C : (k : Fin n) → ι k → (A k → V) →ₗ[F] V) (κ : (k : Fin n) → ι k → CoordComplement A k → V)
    (s : (k : Fin n) → ι k → A k → F) (α : (k : Fin n) → Matrix (ι k) (ι k) F)
    (g : ((j : Fin n) → A j) → V) :
    recursiveFoldWith (k :: ks) C κ s α g =
      recursiveFoldWith ks C κ s α (coordStepWith k (C k) (κ k) (s k) (α k) g) :=
  rfl

/-- Folding over `l₁ ++ l₂` composes the folds over `l₁` and `l₂`. -/
theorem recursiveFoldWith_append (l₁ l₂ : List (Fin n))
    (C : (k : Fin n) → ι k → (A k → V) →ₗ[F] V) (κ : (k : Fin n) → ι k → CoordComplement A k → V)
    (s : (k : Fin n) → ι k → A k → F) (α : (k : Fin n) → Matrix (ι k) (ι k) F)
    (g : ((j : Fin n) → A j) → V) :
    recursiveFoldWith (l₁ ++ l₂) C κ s α g =
      recursiveFoldWith l₂ C κ s α (recursiveFoldWith l₁ C κ s α g) :=
  List.foldl_append

/-- If `g` already satisfies the constraints for every coordinate `k ∈ order`, then
`FunctionalConnections.recursiveFoldWith` returns `g` unchanged. -/
theorem recursiveFoldWith_eq_self {order : List (Fin n)}
    {C : (k : Fin n) → ι k → (A k → V) →ₗ[F] V} {κ : (k : Fin n) → ι k → CoordComplement A k → V}
    {s : (k : Fin n) → ι k → A k → F} {α : (k : Fin n) → Matrix (ι k) (ι k) F}
    {g : ((j : Fin n) → A j) → V} (hg : ∀ k ∈ order, ∀ i, sliceOp k (C k i) g = κ k i) :
    recursiveFoldWith order C κ s α g = g := by
  induction order with
  | nil => rfl
  | cons k ks ih =>
    rw [recursiveFoldWith_cons, coordStepWith_eq_self (hg k List.mem_cons_self)]
    exact ih fun l hl ↦ hg l (List.mem_cons_of_mem k hl)

/-- Full `n`-dimensional recursive TFC operator over a commutative ring `F`, folding
`FunctionalConnections.coordStepWith` across `List.finRange n`. -/
def recursiveWith (C : (k : Fin n) → ι k → (A k → V) →ₗ[F] V)
    (κ : (k : Fin n) → ι k → CoordComplement A k → V) (s : (k : Fin n) → ι k → A k → F)
    (α : (k : Fin n) → Matrix (ι k) (ι k) F) (g : ((j : Fin n) → A j) → V) :
    ((j : Fin n) → A j) → V :=
  recursiveFoldWith (List.finRange n) C κ s α g

/-- Definitional unfolding of `FunctionalConnections.recursiveWith`. -/
theorem recursiveWith_def (C : (k : Fin n) → ι k → (A k → V) →ₗ[F] V)
    (κ : (k : Fin n) → ι k → CoordComplement A k → V) (s : (k : Fin n) → ι k → A k → F)
    (α : (k : Fin n) → Matrix (ι k) (ι k) F) (g : ((j : Fin n) → A j) → V) :
    recursiveWith C κ s α g = recursiveFoldWith (List.finRange n) C κ s α g :=
  rfl

/-- If `g` satisfies all constraints across all `n` coordinates, then
`FunctionalConnections.recursiveWith` returns `g` unchanged. -/
theorem recursiveWith_eq_self {C : (k : Fin n) → ι k → (A k → V) →ₗ[F] V}
    {κ : (k : Fin n) → ι k → CoordComplement A k → V} {s : (k : Fin n) → ι k → A k → F}
    {α : (k : Fin n) → Matrix (ι k) (ι k) F} {g : ((j : Fin n) → A j) → V}
    (hg : ∀ k i, sliceOp k (C k i) g = κ k i) :
    recursiveWith C κ s α g = g :=
  recursiveFoldWith_eq_self fun k _ i ↦ hg k i

end CommRing

section Decidable

variable {n : ℕ} {A : Fin n → Type*} {ι : Fin n → Type*}
variable [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
variable {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
variable {C : (k : Fin n) → ι k → (A k → V) →ₗ[F] V} {C_F : (k : Fin n) → ι k → (A k → F) →ₗ[F] F}
variable {κ : (k : Fin n) → ι k → CoordComplement A k → V} {s : (k : Fin n) → ι k → A k → F}
variable {α : (k : Fin n) → Matrix (ι k) (ι k) F}

/-- **Simultaneous constraint satisfaction for a duplicate-free coordinate list**: if `order.Nodup`
and the coordinates in `order` satisfy scalar-action compatibility, support-matrix right-inversion,
pairwise commutation, and boundary compatibility, then `recursiveFoldWith order C κ s α g` satisfies
every constraint of every coordinate `k ∈ order`. -/
theorem sliceOp_recursiveFoldWith {order : List (Fin n)} (hnodup : order.Nodup)
    (hcompat : ∀ k ∈ order, ∀ i (f : A k → F) (v : V), C k i (fun a ↦ f a • v) = C_F k i f • v)
    (hα : ∀ k ∈ order, supportMatrix (C_F k) (s k) * α k = 1)
    (hcomm : ∀ k ∈ order, ∀ l ∈ order, k ≠ l →
      ∀ (i : ι k) (j : ι l) (h : ((r : Fin n) → A r) → V) (x : (r : Fin n) → A r),
        C l j (fun a_l ↦ C k i (fun a_k ↦ h (Function.update (Function.update x l a_l) k a_k))) =
          C k i (fun a_k ↦ C l j (fun a_l ↦ h (Function.update (Function.update x k a_k) l a_l))))
    (hbdry : ∀ k ∈ order, ∀ l ∈ order, k ≠ l →
      ∀ (i : ι k) (j : ι l) (x : (r : Fin n) → A r),
        C l j (fun a_l ↦ κ k i (removeCoord k (Function.update x l a_l))) =
          C k i (fun a_k ↦ κ l j (removeCoord l (Function.update x k a_k))))
    (g : ((j : Fin n) → A j) → V) {k : Fin n} (hk : k ∈ order) (i : ι k) :
    sliceOp k (C k i) (recursiveFoldWith order C κ s α g) = κ k i := by
  induction order using List.reverseRecOn with
  | nil => cases hk
  | append_singleton ks m ih =>
    rw [List.nodup_append] at hnodup
    rcases hnodup with ⟨hks, _, hdisj⟩
    have hm_not_mem : m ∉ ks := fun hm ↦ hdisj m hm m (List.mem_singleton.mpr rfl) rfl
    have hsub : ∀ r ∈ ks, r ∈ ks ++ [m] := fun r hr ↦ List.mem_append_left [m] hr
    have hm_mem : m ∈ ks ++ [m] := List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
    rw [recursiveFoldWith_append, recursiveFoldWith_cons, recursiveFoldWith_nil]
    rcases List.mem_append.mp hk with hkm | hkm
    · have hmk : m ≠ k := fun h ↦ hm_not_mem (h ▸ hkm)
      exact sliceOp_coordStepWith_other hmk
        (fun j x ↦ hcomm m hm_mem k (hsub k hkm) hmk j i (recursiveFoldWith ks C κ s α g) x)
        (fun j x ↦ hbdry m hm_mem k (hsub k hkm) hmk j i x)
        (ih hks (fun r hr ↦ hcompat r (hsub r hr)) (fun r hr ↦ hα r (hsub r hr))
          (fun r hr l hl ↦ hcomm r (hsub r hr) l (hsub l hl))
          (fun r hr l hl ↦ hbdry r (hsub r hr) l (hsub l hl)) hkm)
    · rw [List.mem_singleton] at hkm
      subst hkm
      exact sliceOp_coordStepWith (hcompat k hm_mem) (hα k hm_mem)
        (recursiveFoldWith ks C κ s α g) i

/-- **Simultaneous `n`-dimensional constraint satisfaction**: under scalar-action compatibility,
invertible support matrices, pairwise commutation, and boundary compatibility,
`recursiveWith C κ s α g` satisfies all constraints in every coordinate. -/
theorem apply_recursiveWith
    (hcompat : ∀ k i (f : A k → F) (v : V), C k i (fun a ↦ f a • v) = C_F k i f • v)
    (hα : ∀ k, supportMatrix (C_F k) (s k) * α k = 1)
    (hcomm : ∀ {k l : Fin n}, k ≠ l →
      ∀ (i : ι k) (j : ι l) (h : ((r : Fin n) → A r) → V) (x : (r : Fin n) → A r),
        C l j (fun a_l ↦ C k i (fun a_k ↦ h (Function.update (Function.update x l a_l) k a_k))) =
          C k i (fun a_k ↦ C l j (fun a_l ↦ h (Function.update (Function.update x k a_k) l a_l))))
    (hbdry : ∀ {k l : Fin n}, k ≠ l →
      ∀ (i : ι k) (j : ι l) (x : (r : Fin n) → A r),
        C l j (fun a_l ↦ κ k i (removeCoord k (Function.update x l a_l))) =
          C k i (fun a_k ↦ κ l j (removeCoord l (Function.update x k a_k))))
    (g : ((j : Fin n) → A j) → V) (k : Fin n) (i : ι k) :
    sliceOp k (C k i) (recursiveWith C κ s α g) = κ k i :=
  sliceOp_recursiveFoldWith (List.nodup_finRange n)
    (fun k _ ↦ hcompat k) (fun k _ ↦ hα k)
    (fun _ _ _ _ hkl ↦ hcomm hkl) (fun _ _ _ _ hkl ↦ hbdry hkl)
    g (List.mem_finRange k) i

/-- **Idempotence of `FunctionalConnections.recursiveWith`** under compatibility, invertible
support matrices, pairwise commutation, and boundary compatibility. -/
theorem recursiveWith_idempotent
    (hcompat : ∀ k i (f : A k → F) (v : V), C k i (fun a ↦ f a • v) = C_F k i f • v)
    (hα : ∀ k, supportMatrix (C_F k) (s k) * α k = 1)
    (hcomm : ∀ {k l : Fin n}, k ≠ l →
      ∀ (i : ι k) (j : ι l) (h : ((r : Fin n) → A r) → V) (x : (r : Fin n) → A r),
        C l j (fun a_l ↦ C k i (fun a_k ↦ h (Function.update (Function.update x l a_l) k a_k))) =
          C k i (fun a_k ↦ C l j (fun a_l ↦ h (Function.update (Function.update x k a_k) l a_l))))
    (hbdry : ∀ {k l : Fin n}, k ≠ l →
      ∀ (i : ι k) (j : ι l) (x : (r : Fin n) → A r),
        C l j (fun a_l ↦ κ k i (removeCoord k (Function.update x l a_l))) =
          C k i (fun a_k ↦ κ l j (removeCoord l (Function.update x k a_k))))
    (g : ((j : Fin n) → A j) → V) :
    recursiveWith C κ s α (recursiveWith C κ s α g) = recursiveWith C κ s α g :=
  recursiveWith_eq_self (apply_recursiveWith hcompat hα hcomm hbdry g)

/-- **Surjectivity onto the multivariate constrained subspace**: the range of
`recursiveWith C κ s α` equals the set of functions satisfying every coordinate constraint. -/
theorem range_recursiveWith_eq
    (hcompat : ∀ k i (f : A k → F) (v : V), C k i (fun a ↦ f a • v) = C_F k i f • v)
    (hα : ∀ k, supportMatrix (C_F k) (s k) * α k = 1)
    (hcomm : ∀ {k l : Fin n}, k ≠ l →
      ∀ (i : ι k) (j : ι l) (h : ((r : Fin n) → A r) → V) (x : (r : Fin n) → A r),
        C l j (fun a_l ↦ C k i (fun a_k ↦ h (Function.update (Function.update x l a_l) k a_k))) =
          C k i (fun a_k ↦ C l j (fun a_l ↦ h (Function.update (Function.update x k a_k) l a_l))))
    (hbdry : ∀ {k l : Fin n}, k ≠ l →
      ∀ (i : ι k) (j : ι l) (x : (r : Fin n) → A r),
        C l j (fun a_l ↦ κ k i (removeCoord k (Function.update x l a_l))) =
          C k i (fun a_k ↦ κ l j (removeCoord l (Function.update x k a_k)))) :
    Set.range (recursiveWith C κ s α) =
      {u : ((j : Fin n) → A j) → V | ∀ k i, sliceOp k (C k i) u = κ k i} := by
  ext u
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  exact ⟨by rintro ⟨g, rfl⟩ k i; exact apply_recursiveWith hcompat hα hcomm hbdry g k i,
    fun hu ↦ ⟨u, recursiveWith_eq_self hu⟩⟩

end Decidable

section Field

variable {n : ℕ} {A : Fin n → Type*} {ι : Fin n → Type*}
variable [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Sequential composition of coordinate TFC steps over a field `F`, inverting each scalar support
matrix `supportMatrix (C_F k) (s k)`. -/
noncomputable def recursiveFold (order : List (Fin n)) (C : (k : Fin n) → ι k → (A k → V) →ₗ[F] V)
    (C_F : (k : Fin n) → ι k → (A k → F) →ₗ[F] F) (κ : (k : Fin n) → ι k → CoordComplement A k → V)
    (s : (k : Fin n) → ι k → A k → F) (g : ((j : Fin n) → A j) → V) : ((j : Fin n) → A j) → V :=
  recursiveFoldWith order C κ s (fun k ↦ (supportMatrix (C_F k) (s k))⁻¹) g

/-- Definitional unfolding of `FunctionalConnections.recursiveFold`. -/
theorem recursiveFold_def (order : List (Fin n)) (C : (k : Fin n) → ι k → (A k → V) →ₗ[F] V)
    (C_F : (k : Fin n) → ι k → (A k → F) →ₗ[F] F) (κ : (k : Fin n) → ι k → CoordComplement A k → V)
    (s : (k : Fin n) → ι k → A k → F) (g : ((j : Fin n) → A j) → V) :
    recursiveFold order C C_F κ s g =
      recursiveFoldWith order C κ s (fun k ↦ (supportMatrix (C_F k) (s k))⁻¹) g :=
  rfl

/-- Full `n`-dimensional recursive TFC operator over a field `F`, inverting each scalar support
matrix `supportMatrix (C_F k) (s k)` along `List.finRange n`. -/
noncomputable def recursive (C : (k : Fin n) → ι k → (A k → V) →ₗ[F] V)
    (C_F : (k : Fin n) → ι k → (A k → F) →ₗ[F] F) (κ : (k : Fin n) → ι k → CoordComplement A k → V)
    (s : (k : Fin n) → ι k → A k → F) (g : ((j : Fin n) → A j) → V) : ((j : Fin n) → A j) → V :=
  recursiveWith C κ s (fun k ↦ (supportMatrix (C_F k) (s k))⁻¹) g

/-- Definitional unfolding of `FunctionalConnections.recursive`. -/
theorem recursive_def (C : (k : Fin n) → ι k → (A k → V) →ₗ[F] V)
    (C_F : (k : Fin n) → ι k → (A k → F) →ₗ[F] F) (κ : (k : Fin n) → ι k → CoordComplement A k → V)
    (s : (k : Fin n) → ι k → A k → F) (g : ((j : Fin n) → A j) → V) :
    recursive C C_F κ s g =
      recursiveWith C κ s (fun k ↦ (supportMatrix (C_F k) (s k))⁻¹) g :=
  rfl

variable {C : (k : Fin n) → ι k → (A k → V) →ₗ[F] V} {C_F : (k : Fin n) → ι k → (A k → F) →ₗ[F] F}
variable {κ : (k : Fin n) → ι k → CoordComplement A k → V} {s : (k : Fin n) → ι k → A k → F}

/-- **Simultaneous `n`-dimensional constraint satisfaction over a field `F`**. -/
theorem apply_recursive
    (hcompat : ∀ k i (f : A k → F) (v : V), C k i (fun a ↦ f a • v) = C_F k i f • v)
    (hdet : ∀ k, (supportMatrix (C_F k) (s k)).det ≠ 0)
    (hcomm : ∀ {k l : Fin n}, k ≠ l →
      ∀ (i : ι k) (j : ι l) (h : ((r : Fin n) → A r) → V) (x : (r : Fin n) → A r),
        C l j (fun a_l ↦ C k i (fun a_k ↦ h (Function.update (Function.update x l a_l) k a_k))) =
          C k i (fun a_k ↦ C l j (fun a_l ↦ h (Function.update (Function.update x k a_k) l a_l))))
    (hbdry : ∀ {k l : Fin n}, k ≠ l →
      ∀ (i : ι k) (j : ι l) (x : (r : Fin n) → A r),
        C l j (fun a_l ↦ κ k i (removeCoord k (Function.update x l a_l))) =
          C k i (fun a_k ↦ κ l j (removeCoord l (Function.update x k a_k))))
    (g : ((j : Fin n) → A j) → V) (k : Fin n) (i : ι k) :
    sliceOp k (C k i) (recursive C C_F κ s g) = κ k i :=
  apply_recursiveWith hcompat
    (fun k ↦ Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet k))) hcomm hbdry g k i

/-- If `g` already satisfies all constraints across all `n` coordinates, then
`FunctionalConnections.recursive` returns `g` unchanged. -/
theorem recursive_eq_self {g : ((j : Fin n) → A j) → V} (hg : ∀ k i, sliceOp k (C k i) g = κ k i) :
    recursive C C_F κ s g = g :=
  recursiveWith_eq_self hg

/-- **Idempotence of `FunctionalConnections.recursive`** over a field `F`. -/
theorem recursive_idempotent
    (hcompat : ∀ k i (f : A k → F) (v : V), C k i (fun a ↦ f a • v) = C_F k i f • v)
    (hdet : ∀ k, (supportMatrix (C_F k) (s k)).det ≠ 0)
    (hcomm : ∀ {k l : Fin n}, k ≠ l →
      ∀ (i : ι k) (j : ι l) (h : ((r : Fin n) → A r) → V) (x : (r : Fin n) → A r),
        C l j (fun a_l ↦ C k i (fun a_k ↦ h (Function.update (Function.update x l a_l) k a_k))) =
          C k i (fun a_k ↦ C l j (fun a_l ↦ h (Function.update (Function.update x k a_k) l a_l))))
    (hbdry : ∀ {k l : Fin n}, k ≠ l →
      ∀ (i : ι k) (j : ι l) (x : (r : Fin n) → A r),
        C l j (fun a_l ↦ κ k i (removeCoord k (Function.update x l a_l))) =
          C k i (fun a_k ↦ κ l j (removeCoord l (Function.update x k a_k))))
    (g : ((j : Fin n) → A j) → V) :
    recursive C C_F κ s (recursive C C_F κ s g) = recursive C C_F κ s g :=
  recursiveWith_idempotent hcompat
    (fun k ↦ Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet k))) hcomm hbdry g

/-- **Range characterization of `FunctionalConnections.recursive`** over a field `F`. -/
theorem range_recursive_eq
    (hcompat : ∀ k i (f : A k → F) (v : V), C k i (fun a ↦ f a • v) = C_F k i f • v)
    (hdet : ∀ k, (supportMatrix (C_F k) (s k)).det ≠ 0)
    (hcomm : ∀ {k l : Fin n}, k ≠ l →
      ∀ (i : ι k) (j : ι l) (h : ((r : Fin n) → A r) → V) (x : (r : Fin n) → A r),
        C l j (fun a_l ↦ C k i (fun a_k ↦ h (Function.update (Function.update x l a_l) k a_k))) =
          C k i (fun a_k ↦ C l j (fun a_l ↦ h (Function.update (Function.update x k a_k) l a_l))))
    (hbdry : ∀ {k l : Fin n}, k ≠ l →
      ∀ (i : ι k) (j : ι l) (x : (r : Fin n) → A r),
        C l j (fun a_l ↦ κ k i (removeCoord k (Function.update x l a_l))) =
          C k i (fun a_k ↦ κ l j (removeCoord l (Function.update x k a_k)))) :
    Set.range (recursive C C_F κ s) =
      {u : ((j : Fin n) → A j) → V | ∀ k i, sliceOp k (C k i) u = κ k i} :=
  range_recursiveWith_eq hcompat
    (fun k ↦ Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet k))) hcomm hbdry

end Field

end Recursive

end FunctionalConnections

end
