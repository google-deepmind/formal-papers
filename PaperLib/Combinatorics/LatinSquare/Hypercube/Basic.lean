module

public import PaperLib.Combinatorics.LatinSquare.Orthogonality
public import PaperLib.InformationTheory.Coding.NonlinearMDS.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Defs

/-!
# Latin Hypercubes, $s$-ary Quasigroups, and Partial Hypercube Graph Codes

This module develops $s$-dimensional Latin hypercubes (`LatinSquare.IsLatinHypercube`,
`LatinSquare.LatinHypercube`), their $s$-ary quasigroup divisions
(`LatinSquare.LatinHypercube.div`), partial Latin hypercubes
(`LatinSquare.IsPartialLatinHypercube`), total and partial hypercube graph codes
(`LatinSquare.hypercubeGraph`, `LatinSquare.partialHypercubeGraph`), the Hamming-distance
characterization (`LatinSquare.isPartialLatinHypercube_iff_dist_ge_two`), and concrete positive
and negative witnesses over `ZMod 3`.

## Main declarations

* `LatinSquare.IsLatinHypercube`, `LatinSquare.isLatinHypercube_iff_existsUnique`,
  `LatinSquare.isLatinHypercube_iff_injective`, `LatinSquare.isLatinHypercube_iff_surjective`,
  `LatinSquare.isLatinHypercube_finTwo_iff`.
* `LatinSquare.LatinHypercube`, `LatinSquare.LatinHypercube.lineEquiv`,
  `LatinSquare.LatinHypercube.div`, `LatinSquare.LatinHypercube.ofExistsUnique`,
  `LatinSquare.LatinHypercube.equivLatinSquare`, `LatinSquare.LatinHypercube.finSum`,
  `LatinSquare.LatinHypercube.prod`.
* `LatinSquare.IsPartialLatinHypercube`, `LatinSquare.PartialHypercubeRefines`,
  `LatinSquare.PartialHypercubeExtends`, `LatinSquare.isPartialLatinHypercube_finTwo_iff`,
  `LatinSquare.hypercubeGraph`, `LatinSquare.partialHypercubeGraph`,
  `LatinSquare.partialHypercubeExtends_iff_graph_subset`,
  `LatinSquare.isPartialLatinHypercube_iff_dist_ge_two`.
* `LatinSquare.exists_isLatinHypercube_and_not_finThree`,
  `LatinSquare.exists_isPartialLatinHypercube_and_not_finThree`.

## References

* Vladimir N. Potapov, *Embedding in MDS codes and Latin cubes*, arXiv:2109.14962 (2021) (source
  licensed under CC BY 4.0).
-/

public section

namespace LatinSquare

open TauCeti

/-! ### Unbundled $s$-dimensional Latin hypercubes and $s$-ary quasigroup characterization -/

section HypercubePredicates

/-- An $s$-ary array `L : (Fin s → α) → α` is an **$s$-dimensional Latin hypercube** (equivalently
the Cayley table of an $s$-ary quasigroup) if fixing any `s - 1` arguments yields a bijection in
the remaining coordinate. -/
def IsLatinHypercube {s : ℕ} {α : Type*} (L : (Fin s → α) → α) : Prop :=
  ∀ (k : Fin s) (x : Fin s → α), Function.Bijective (fun a ↦ L (Function.update x k a))

/-- Definitional expansion of `LatinSquare.IsLatinHypercube`. -/
theorem isLatinHypercube_def {s : ℕ} {α : Type*} (L : (Fin s → α) → α) :
    IsLatinHypercube L =
      ∀ (k : Fin s) (x : Fin s → α), Function.Bijective (fun a ↦ L (Function.update x k a)) :=
  (rfl)

/-- Characterization of `LatinSquare.IsLatinHypercube`. -/
@[simp, grind =]
theorem isLatinHypercube_iff {s : ℕ} {α : Type*} {L : (Fin s → α) → α} :
    IsLatinHypercube L ↔
      ∀ (k : Fin s) (x : Fin s → α), Function.Bijective (fun a ↦ L (Function.update x k a)) :=
  Iff.rfl

/-- An $s$-ary operation `L : (Fin s → α) → α` is a Latin hypercube if and only if every equation
`L (Function.update x k a) = z` admits a unique solution `a : α` ($s$-ary quasigroup axiom). -/
theorem isLatinHypercube_iff_existsUnique {s : ℕ} {α : Type*} {L : (Fin s → α) → α} :
    IsLatinHypercube L ↔
      ∀ (k : Fin s) (x : Fin s → α) (z : α), ∃! a : α, L (Function.update x k a) = z := by
  simp only [isLatinHypercube_iff, Function.bijective_iff_existsUnique]

/-- On a finite carrier `α`, `IsLatinHypercube L` holds iff every axis-line map is injective. -/
theorem isLatinHypercube_iff_injective {α : Type*} [Finite α] {s : ℕ} {L : (Fin s → α) → α} :
    IsLatinHypercube L ↔
      ∀ (k : Fin s) (x : Fin s → α), Function.Injective (fun a ↦ L (Function.update x k a)) := by
  simp only [isLatinHypercube_iff, Finite.injective_iff_bijective]

/-- On a finite carrier `α`, `IsLatinHypercube L` holds iff every axis-line map is surjective. -/
theorem isLatinHypercube_iff_surjective {α : Type*} [Finite α] {s : ℕ} {L : (Fin s → α) → α} :
    IsLatinHypercube L ↔
      ∀ (k : Fin s) (x : Fin s → α), Function.Surjective (fun a ↦ L (Function.update x k a)) := by
  simp only [isLatinHypercube_iff, Finite.surjective_iff_bijective]

private lemma finTwo_vec_eq {α : Type*} (x : Fin 2 → α) : ![x 0, x 1] = x := by
  ext ⟨k, hk⟩
  match k with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => omega

private lemma update_finTwo_zero {α : Type*} (x : Fin 2 → α) (a : α) :
    Function.update x 0 a = ![a, x 1] := by
  ext ⟨k, hk⟩
  match k with
  | 0 => simp
  | 1 => simp
  | _ + 2 => omega

private lemma update_finTwo_one {α : Type*} (x : Fin 2 → α) (a : α) :
    Function.update x 1 a = ![x 0, a] := by
  ext ⟨k, hk⟩
  match k with
  | 0 => simp
  | 1 => simp
  | _ + 2 => omega

/-- A $2$-dimensional array `L : (Fin 2 → α) → α` is a Latin hypercube if and only if
`fun x y ↦ L ![x, y]` is a Latin square. -/
theorem isLatinHypercube_finTwo_iff {α : Type*} {L : (Fin 2 → α) → α} :
    IsLatinHypercube L ↔ IsLatinSquare (fun x y ↦ L ![x, y]) := by
  rw [isLatinHypercube_iff, isLatinSquare_iff]
  constructor
  · intro h
    refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · simpa only [update_finTwo_one, Matrix.cons_val_zero] using h 1 ![x, x]
    · simpa only [update_finTwo_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using
        h 0 ![y, y]
  · rintro ⟨hrow, hcol⟩ ⟨k, hk⟩ x
    match k with
    | 0 => simpa only [Fin.mk_zero, update_finTwo_zero] using hcol (x 1)
    | 1 => simpa only [Fin.mk_one, update_finTwo_one] using hrow (x 0)
    | _ + 2 => omega

end HypercubePredicates

/-! ### Bundled `LatinHypercube` and $s$-ary quasigroup divisions -/

/-- A bundled $s$-dimensional Latin hypercube on `α`, equivalently an $s$-ary quasigroup `(α, f)`
where every `1`-coordinate section is a bijection on `α`. -/
structure LatinHypercube (s : ℕ) (α : Type*) where
  /-- Underlying $s$-ary operation `(Fin s → α) → α`. -/
  toFun : (Fin s → α) → α
  /-- Every axis-line map `a ↦ toFun (Function.update x k a)` is bijective. -/
  line_bijective :
    ∀ (k : Fin s) (x : Fin s → α), Function.Bijective (fun a ↦ toFun (Function.update x k a))

namespace LatinHypercube

section Basic

variable {s : ℕ} {α : Type*}

/-- Coercion of a `LatinHypercube s α` to its underlying $s$-ary operation. -/
instance instCoeFun : CoeFun (LatinHypercube s α) (fun _ ↦ (Fin s → α) → α) :=
  ⟨LatinHypercube.toFun⟩

/-- Two Latin hypercubes are equal if and only if their underlying operations agree pointwise. -/
@[ext]
lemma ext {L₁ L₂ : LatinHypercube s α} (h : ∀ x, L₁ x = L₂ x) : L₁ = L₂ := by
  cases L₁; cases L₂; congr; exact funext h

/-- Evaluating a constructed `LatinHypercube` returns `f x`. -/
@[simp]
lemma mk_apply (f : (Fin s → α) → α)
    (h : ∀ (k : Fin s) (x : Fin s → α), Function.Bijective (fun a ↦ f (Function.update x k a)))
    (x : Fin s → α) :
    (⟨f, h⟩ : LatinHypercube s α) x = f x :=
  (rfl)

/-- The underlying operation of a bundled `LatinHypercube` satisfies `IsLatinHypercube`. -/
theorem isLatinHypercube (L : LatinHypercube s α) : IsLatinHypercube L :=
  L.line_bijective

/-- The axis-line bijection `Equiv.Perm α` along direction `k` at base tuple `x`. -/
noncomputable def lineEquiv (L : LatinHypercube s α) (k : Fin s) (x : Fin s → α) :
    Equiv.Perm α :=
  Equiv.ofBijective (fun a ↦ L (Function.update x k a)) (L.line_bijective k x)

/-- Definitional expansion of `LatinHypercube.lineEquiv`. -/
theorem lineEquiv_def (L : LatinHypercube s α) (k : Fin s) (x : Fin s → α) :
    L.lineEquiv k x =
      Equiv.ofBijective (fun a ↦ L (Function.update x k a)) (L.line_bijective k x) :=
  (rfl)

@[simp, grind =]
theorem lineEquiv_apply (L : LatinHypercube s α) (k : Fin s) (x : Fin s → α) (a : α) :
    L.lineEquiv k x a = L (Function.update x k a) :=
  (rfl)

/-- The $k$-th quasigroup division `L.div k x z`, the unique solution `a` to
`L (Function.update x k a) = z`. -/
noncomputable def div (L : LatinHypercube s α) (k : Fin s) (x : Fin s → α) (z : α) : α :=
  (L.lineEquiv k x).symm z

/-- Definitional expansion of `LatinHypercube.div`. -/
theorem div_def (L : LatinHypercube s α) (k : Fin s) (x : Fin s → α) (z : α) :
    L.div k x z = (L.lineEquiv k x).symm z :=
  (rfl)

@[simp, grind =]
theorem apply_div (L : LatinHypercube s α) (k : Fin s) (x : Fin s → α) (z : α) :
    L (Function.update x k (L.div k x z)) = z :=
  (L.lineEquiv k x).apply_symm_apply z

@[simp, grind =]
theorem div_apply (L : LatinHypercube s α) (k : Fin s) (x : Fin s → α) (a : α) :
    L.div k x (L (Function.update x k a)) = a :=
  (L.lineEquiv k x).symm_apply_apply a

/-- Unique solvability characterization of `LatinHypercube.div`. -/
theorem div_eq_iff (L : LatinHypercube s α) (k : Fin s) (x : Fin s → α) (z a : α) :
    L.div k x z = a ↔ L (Function.update x k a) = z :=
  (L.lineEquiv k x).symm_apply_eq.trans eq_comm

/-- For fixed `k` and `x`, the $k$-th quasigroup division `z ↦ L.div k x z` is bijective. -/
theorem div_bijective (L : LatinHypercube s α) (k : Fin s) (x : Fin s → α) :
    Function.Bijective (L.div k x) :=
  (L.lineEquiv k x).symm.bijective

/-- Construct a `LatinHypercube s α` from an $s$-ary quasigroup operation satisfying unique
solvability along every coordinate. -/
def ofExistsUnique {f : (Fin s → α) → α}
    (h : ∀ (k : Fin s) (x : Fin s → α) (z : α), ∃! a : α, f (Function.update x k a) = z) :
    LatinHypercube s α where
  toFun := f
  line_bijective := isLatinHypercube_iff_existsUnique.mpr h

@[simp, grind =]
theorem ofExistsUnique_apply {f : (Fin s → α) → α}
    (h : ∀ (k : Fin s) (x : Fin s → α) (z : α), ∃! a : α, f (Function.update x k a) = z)
    (x : Fin s → α) :
    ofExistsUnique h x = f x :=
  (rfl)

/-- Canonical equivalence between $2$-dimensional Latin hypercubes and `LatinSquare α`. -/
def equivLatinSquare : LatinHypercube 2 α ≃ LatinSquare α where
  toFun L :=
    ⟨fun x y ↦ L ![x, y], (isLatinHypercube_finTwo_iff.mp L.isLatinHypercube).1,
      (isLatinHypercube_finTwo_iff.mp L.isLatinHypercube).2⟩
  invFun L :=
    ⟨fun x ↦ L (x 0) (x 1),
      (isLatinHypercube_finTwo_iff (L := fun x ↦ L (x 0) (x 1))).mpr (by
        simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using L.isLatinSquare)⟩
  left_inv L := by
    ext x
    simp [finTwo_vec_eq x]
  right_inv L := by
    ext x y
    simp

@[simp]
theorem equivLatinSquare_apply (L : LatinHypercube 2 α) (x y : α) :
    equivLatinSquare L x y = L ![x, y] :=
  (rfl)

@[simp]
theorem equivLatinSquare_symm_apply (L : LatinSquare α) (x : Fin 2 → α) :
    equivLatinSquare.symm L x = L (x 0) (x 1) :=
  (rfl)

/-- Addition hypercube `(x₁, ..., xₛ) ↦ ∑ i, xᵢ` over any abelian group `A`. -/
def finSum (s : ℕ) (A : Type*) [AddCommGroup A] : LatinHypercube s A where
  toFun x := ∑ i : Fin s, x i
  line_bijective k x := by
    have heq : (fun a : A ↦ ∑ i : Fin s, Function.update x k a i) =
        fun a ↦ a + (∑ i ∈ Finset.univ.erase k, x i) := by
      ext a
      rw [← Finset.add_sum_erase Finset.univ (Function.update x k a) (Finset.mem_univ k),
        Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      exact Function.update_of_ne (Finset.ne_of_mem_erase hi) a x
    rw [heq]
    exact (Equiv.addRight _).bijective

@[simp, grind =]
theorem finSum_apply (s : ℕ) (A : Type*) [AddCommGroup A] (x : Fin s → A) :
    finSum s A x = ∑ i : Fin s, x i :=
  (rfl)

/-- Direct product of two $s$-dimensional Latin hypercubes on `α` and `β`. -/
def prod {β : Type*} (L₁ : LatinHypercube s α) (L₂ : LatinHypercube s β) :
    LatinHypercube s (α × β) where
  toFun x := (L₁ (fun i ↦ (x i).1), L₂ (fun i ↦ (x i).2))
  line_bijective k x := by
    have hcomp : (fun a : α × β ↦
        (L₁ (fun i ↦ Function.update x k a i |>.1),
          L₂ (fun i ↦ Function.update x k a i |>.2))) =
        Prod.map (fun a₁ ↦ L₁ (Function.update (fun i ↦ (x i).1) k a₁))
          (fun a₂ ↦ L₂ (Function.update (fun i ↦ (x i).2) k a₂)) := by
      ext ⟨a₁, a₂⟩
      · dsimp [Prod.map]; congr 1; funext i; by_cases hi : i = k <;> simp [hi]
      · dsimp [Prod.map]; congr 1; funext i; by_cases hi : i = k <;> simp [hi]
    rw [hcomp]
    exact (L₁.line_bijective k (fun i ↦ (x i).1)).prodMap
      (L₂.line_bijective k (fun i ↦ (x i).2))

@[simp, grind =]
theorem prod_apply {β : Type*} (L₁ : LatinHypercube s α) (L₂ : LatinHypercube s β)
    (x : Fin s → α × β) :
    (L₁.prod L₂) x = (L₁ (fun i ↦ (x i).1), L₂ (fun i ↦ (x i).2)) :=
  (rfl)

end Basic

end LatinHypercube

/-! ### Partial Latin hypercubes and $s$-dimensional MDS graph codes -/

section PartialAndGraph

/-- A partial $s$-ary table `P : (Fin s → α) → Option α` is a **partial Latin hypercube** (or
partial $s$-ary quasigroup) if no symbol occurs twice along any axis-parallel line. -/
def IsPartialLatinHypercube {s : ℕ} {α : Type*} (P : (Fin s → α) → Option α) : Prop :=
  ∀ (k : Fin s) (x : Fin s → α) (a₁ a₂ z : α),
    P (Function.update x k a₁) = some z → P (Function.update x k a₂) = some z → a₁ = a₂

/-- Definitional expansion of `LatinSquare.IsPartialLatinHypercube`. -/
theorem isPartialLatinHypercube_def {s : ℕ} {α : Type*} (P : (Fin s → α) → Option α) :
    IsPartialLatinHypercube P =
      ∀ (k : Fin s) (x : Fin s → α) (a₁ a₂ z : α),
        P (Function.update x k a₁) = some z → P (Function.update x k a₂) = some z → a₁ = a₂ :=
  (rfl)

@[simp, grind =]
theorem isPartialLatinHypercube_iff {s : ℕ} {α : Type*} {P : (Fin s → α) → Option α} :
    IsPartialLatinHypercube P ↔
      ∀ (k : Fin s) (x : Fin s → α) (a₁ a₂ z : α),
        P (Function.update x k a₁) = some z → P (Function.update x k a₂) = some z → a₁ = a₂ :=
  Iff.rfl

/-- Partial refinement relation `PartialHypercubeRefines P P'` on partial $s$-ary tables. -/
def PartialHypercubeRefines {s : ℕ} {α β : Type*} (P P' : (Fin s → α) → Option β) : Prop :=
  ∀ x z, P x = some z → P' x = some z

/-- Definitional expansion of `LatinSquare.PartialHypercubeRefines`. -/
theorem partialHypercubeRefines_def {s : ℕ} {α β : Type*} (P P' : (Fin s → α) → Option β) :
    PartialHypercubeRefines P P' = ∀ x z, P x = some z → P' x = some z :=
  (rfl)

@[simp, grind =]
theorem partialHypercubeRefines_iff {s : ℕ} {α β : Type*} {P P' : (Fin s → α) → Option β} :
    PartialHypercubeRefines P P' ↔ ∀ x z, P x = some z → P' x = some z :=
  Iff.rfl

/-- Total extension relation `PartialHypercubeExtends P L` for partial $s$-ary tables. -/
def PartialHypercubeExtends {s : ℕ} {α β : Type*}
    (P : (Fin s → α) → Option β) (L : (Fin s → α) → β) : Prop :=
  ∀ x z, P x = some z → L x = z

/-- Definitional expansion of `LatinSquare.PartialHypercubeExtends`. -/
theorem partialHypercubeExtends_def {s : ℕ} {α β : Type*}
    (P : (Fin s → α) → Option β) (L : (Fin s → α) → β) :
    PartialHypercubeExtends P L = ∀ x z, P x = some z → L x = z :=
  (rfl)

@[simp, grind =]
theorem partialHypercubeExtends_iff {s : ℕ} {α β : Type*}
    {P : (Fin s → α) → Option β} {L : (Fin s → α) → β} :
    PartialHypercubeExtends P L ↔ ∀ x z, P x = some z → L x = z :=
  Iff.rfl

/-- A partial $2$-dimensional table `P : (Fin 2 → α) → Option α` is a partial Latin hypercube iff
`fun r c ↦ P ![r, c]` is a partial Latin square. -/
theorem isPartialLatinHypercube_finTwo_iff {α : Type*} {P : (Fin 2 → α) → Option α} :
    IsPartialLatinHypercube P ↔ IsPartialLatinSquare (fun r c ↦ P ![r, c]) := by
  rw [isPartialLatinHypercube_iff, isPartialLatinSquare_iff]
  constructor
  · intro h
    refine ⟨fun r c₁ c₂ z h₁ h₂ ↦ ?_, fun c r₁ r₂ z h₁ h₂ ↦ ?_⟩
    · exact h 1 ![r, r] c₁ c₂ z
        (by simpa only [update_finTwo_one, Matrix.cons_val_zero] using h₁)
        (by simpa only [update_finTwo_one, Matrix.cons_val_zero] using h₂)
    · exact h 0 ![c, c] r₁ r₂ z
        (by simpa only [update_finTwo_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          using h₁)
        (by simpa only [update_finTwo_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          using h₂)
  · rintro ⟨hrow, hcol⟩ ⟨k, hk⟩ x a₁ a₂ z h₁ h₂
    match k with
    | 0 =>
      simp only [Fin.mk_zero, update_finTwo_zero] at h₁ h₂
      exact hcol (x 1) a₁ a₂ z h₁ h₂
    | 1 =>
      simp only [Fin.mk_one, update_finTwo_one] at h₁ h₂
      exact hrow (x 0) a₁ a₂ z h₁ h₂
    | _ + 2 => omega

/-- The graph code of a single $s$-ary operation `L : (Fin s → α) → α` inside `Fin (s + 1) → α`,
placing `L x` at the last coordinate `Fin.last s`. -/
def hypercubeGraph {s : ℕ} {α : Type*} (L : (Fin s → α) → α) : Set (Fin (s + 1) → α) :=
  {y | L (fun i ↦ y i.castSucc) = y (Fin.last s)}

/-- Definitional expansion of `LatinSquare.hypercubeGraph`. -/
theorem hypercubeGraph_def {s : ℕ} {α : Type*} (L : (Fin s → α) → α) :
    hypercubeGraph L = {y | L (fun i ↦ y i.castSucc) = y (Fin.last s)} :=
  (rfl)

@[simp, grind =]
theorem mem_hypercubeGraph {s : ℕ} {α : Type*} {L : (Fin s → α) → α} {y : Fin (s + 1) → α} :
    y ∈ hypercubeGraph L ↔ L (fun i ↦ y i.castSucc) = y (Fin.last s) :=
  Iff.rfl

/-- The filled-entry graph code of a partial $s$-ary table `P` inside `Fin (s + 1) → α`. -/
def partialHypercubeGraph {s : ℕ} {α : Type*} (P : (Fin s → α) → Option α) :
    Set (Fin (s + 1) → α) :=
  {y | P (fun i ↦ y i.castSucc) = some (y (Fin.last s))}

/-- Definitional expansion of `LatinSquare.partialHypercubeGraph`. -/
theorem partialHypercubeGraph_def {s : ℕ} {α : Type*} (P : (Fin s → α) → Option α) :
    partialHypercubeGraph P = {y | P (fun i ↦ y i.castSucc) = some (y (Fin.last s))} :=
  (rfl)

@[simp, grind =]
theorem mem_partialHypercubeGraph {s : ℕ} {α : Type*} {P : (Fin s → α) → Option α}
    {y : Fin (s + 1) → α} :
    y ∈ partialHypercubeGraph P ↔ P (fun i ↦ y i.castSucc) = some (y (Fin.last s)) :=
  Iff.rfl

/-- A total operation `L` extends `P` if and only if `partialHypercubeGraph P ⊆ hypercubeGraph L`.
-/
theorem partialHypercubeExtends_iff_graph_subset {s : ℕ} {α : Type*}
    {P : (Fin s → α) → Option α} {L : (Fin s → α) → α} :
    PartialHypercubeExtends P L ↔ partialHypercubeGraph P ⊆ hypercubeGraph L := by
  constructor
  · intro h y hy
    exact h _ _ hy
  · intro h x z hP
    let y : Fin (s + 1) → α := Fin.snoc x z
    have hyP : y ∈ partialHypercubeGraph P := by
      simp only [mem_partialHypercubeGraph, y, Fin.snoc_castSucc, Fin.snoc_last]
      exact hP
    have hyL := h hyP
    simp only [mem_hypercubeGraph, y, Fin.snoc_castSucc, Fin.snoc_last] at hyL
    exact hyL

/-- Distance characterization of partial Latin hypercubes: `P` is a partial Latin hypercube iff
distinct codewords in `partialHypercubeGraph P` have Hamming distance at least `2`. -/
theorem isPartialLatinHypercube_iff_dist_ge_two {s : ℕ} {α : Type*} [DecidableEq α]
    {P : (Fin s → α) → Option α} :
    IsPartialLatinHypercube P ↔
      ∀ x ∈ partialHypercubeGraph P, ∀ y ∈ partialHypercubeGraph P,
        x ≠ y → 2 ≤ hammingDist x y := by
  classical
  constructor
  · intro hP x hx y hy hxy
    let x₀ : Fin s → α := fun i ↦ x i.castSucc
    let y₀ : Fin s → α := fun i ↦ y i.castSucc
    have hx₀y₀ : x₀ ≠ y₀ := by
      intro heq
      have hlast : some (x (Fin.last s)) = some (y (Fin.last s)) := by
        rw [← mem_partialHypercubeGraph.mp hx, ← mem_partialHypercubeGraph.mp hy]
        exact congrArg P heq
      have hl : x (Fin.last s) = y (Fin.last s) := Option.some.inj hlast
      apply hxy
      ext j
      refine Fin.lastCases hl (fun i ↦ congrFun heq i) j
    have hpos : 0 < hammingDist x₀ y₀ := hammingDist_pos.mpr hx₀y₀
    have hproj_le : hammingDist x₀ y₀ ≤ hammingDist x y := by
      rw [hammingDist, hammingDist]
      have hsub : (Finset.univ.filter fun i : Fin s ↦ x₀ i ≠ y₀ i).map
          ⟨Fin.castSucc, Fin.castSucc_injective s⟩ ⊆
          Finset.univ.filter fun j : Fin (s + 1) ↦ x j ≠ y j := by
        intro j hj
        rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi
      calc (Finset.univ.filter fun i : Fin s ↦ x₀ i ≠ y₀ i).card
          = ((Finset.univ.filter fun i : Fin s ↦ x₀ i ≠ y₀ i).map
              ⟨Fin.castSucc, Fin.castSucc_injective s⟩).card := (Finset.card_map _).symm
        _ ≤ (Finset.univ.filter fun j : Fin (s + 1) ↦ x j ≠ y j).card :=
          Finset.card_le_card hsub
    by_cases h2 : 2 ≤ hammingDist x₀ y₀
    · exact h2.trans hproj_le
    · have h1 : hammingDist x₀ y₀ = 1 := by omega
      rw [hammingDist, Finset.card_eq_one] at h1
      obtain ⟨k, hk⟩ := h1
      have hxk : x₀ k ≠ y₀ k := by
        have hm : k ∈ Finset.univ.filter (fun i ↦ x₀ i ≠ y₀ i) :=
          hk ▸ Finset.mem_singleton_self k
        exact (Finset.mem_filter.mp hm).2
      have hupd : y₀ = Function.update x₀ k (y₀ k) := by
        ext i
        by_cases hi : i = k
        · subst hi; simp
        · have hni : i ∉ Finset.univ.filter (fun j ↦ x₀ j ≠ y₀ j) := by
            rw [hk, Finset.mem_singleton]; exact hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hni
          simp [hi, hni]
      have hlast_ne : x (Fin.last s) ≠ y (Fin.last s) := by
        intro hl
        have hx' : P (Function.update x₀ k (x₀ k)) = some (x (Fin.last s)) := by
          simpa only [Function.update_eq_self] using mem_partialHypercubeGraph.mp hx
        have hy' : P (Function.update x₀ k (y₀ k)) = some (x (Fin.last s)) := by
          rw [← hupd, hl]; exact mem_partialHypercubeGraph.mp hy
        exact hxk (hP k x₀ (x₀ k) (y₀ k) (x (Fin.last s)) hx' hy')
      have hsub : insert (Fin.last s) {k.castSucc} ⊆
          Finset.univ.filter fun j : Fin (s + 1) ↦ x j ≠ y j := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hj with rfl | rfl
        · exact hlast_ne
        · exact hxk
      have hne_lk : Fin.last s ≠ k.castSucc := (Fin.castSucc_ne_last k).symm
      rw [← Finset.card_pair hne_lk]
      exact Finset.card_le_card hsub
  · intro hdist k x a₁ a₂ z h₁ h₂
    by_contra hne
    let y₁ : Fin (s + 1) → α := Fin.snoc (Function.update x k a₁) z
    let y₂ : Fin (s + 1) → α := Fin.snoc (Function.update x k a₂) z
    have hy₁ : y₁ ∈ partialHypercubeGraph P := by
      simp only [mem_partialHypercubeGraph, y₁, Fin.snoc_castSucc, Fin.snoc_last]; exact h₁
    have hy₂ : y₂ ∈ partialHypercubeGraph P := by
      simp only [mem_partialHypercubeGraph, y₂, Fin.snoc_castSucc, Fin.snoc_last]; exact h₂
    have hyne : y₁ ≠ y₂ := fun heq ↦ by
      have hk := congrFun heq k.castSucc
      simp only [y₁, y₂, Fin.snoc_castSucc, Function.update_self] at hk
      exact hne hk
    have hsub : (Finset.univ.filter fun j : Fin (s + 1) ↦ y₁ j ≠ y₂ j) ⊆ {k.castSucc} := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine Fin.lastCases
        (fun hl ↦ False.elim (hl (by simp only [y₁, y₂, Fin.snoc_last]))) (fun i hi ↦ ?_) j hj
      by_cases hik : i = k
      · simp [hik]
      · exfalso; apply hi
        simp only [y₁, y₂, Fin.snoc_castSucc, Function.update_of_ne hik]
    have hd : hammingDist y₁ y₂ ≤ 1 := by
      calc hammingDist y₁ y₂
          ≤ ({k.castSucc} : Finset (Fin (s + 1))).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton _
    exact absurd (hdist y₁ hy₁ y₂ hy₂ hyne) (by omega)

end PartialAndGraph

/-! ### Concrete witnesses over `ZMod 3` -/

section Witnesses

/-- Positive and negative witnesses for `IsLatinHypercube` on `Fin 3 → ZMod 3`. -/
theorem exists_isLatinHypercube_and_not_finThree :
    (∃ L : (Fin 3 → ZMod 3) → ZMod 3, IsLatinHypercube L) ∧
      ∃ L : (Fin 3 → ZMod 3) → ZMod 3, ¬ IsLatinHypercube L := by
  refine ⟨⟨LatinHypercube.finSum 3 (ZMod 3), (LatinHypercube.finSum 3 (ZMod 3)).isLatinHypercube⟩,
    ⟨fun _ ↦ 0, fun h ↦ ?_⟩⟩
  have h01 : (0 : ZMod 3) = 1 := (h 0 0).injective rfl
  revert h01
  decide

/-- Positive (non-empty and non-total) and negative witnesses for `IsPartialLatinHypercube` on
`Fin 3 → ZMod 3`. -/
theorem exists_isPartialLatinHypercube_and_not_finThree :
    (∃ P : (Fin 3 → ZMod 3) → Option (ZMod 3),
        P 0 = some 0 ∧ P ![0, 0, 1] = none ∧ IsPartialLatinHypercube P) ∧
      ∃ P : (Fin 3 → ZMod 3) → Option (ZMod 3), ¬ IsPartialLatinHypercube P := by
  refine ⟨⟨fun x ↦ if x = 0 then some 0 else none, rfl, by decide, ?_⟩,
    ⟨fun _ ↦ some 0, fun h ↦ ?_⟩⟩
  · intro k x a₁ a₂ z h₁ h₂
    dsimp only at h₁ h₂
    split_ifs at h₁ h₂ with ha₁ ha₂
    have heq := congrFun (ha₁.trans ha₂.symm) k
    simpa using heq
  · have h01 : (0 : ZMod 3) = 1 := h 0 0 0 1 0 rfl rfl
    revert h01
    decide

end Witnesses

end LatinSquare
