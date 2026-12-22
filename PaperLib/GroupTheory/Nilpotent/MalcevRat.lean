module

public import PaperLib.GroupTheory.Nilpotent.MalcevBasis
public import PaperLib.GroupTheory.QuotientGroup.Saturation
public import PaperLib.GroupTheory.Torsion.ReducedUlm
public import Mathlib.GroupTheory.Nilpotent

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Roots

/-!
# Rational Mal'cev Coordinates and Hall Polynomial Completion

Given a Mal'cev basis `a : Fin m → G` (`ha : Group.IsMalcevBasis a`) of a finitely generated
torsion-free nilpotent group `G`, Hall's polynomial multiplication and powering theorems allow
extending group multiplication and rational powering `MalcevRat.powℚ` to rational coordinate
vectors `Fin m → ℚ`. By Zariski density of `ℤ^k` inside `ℚ^k`, `Group.MalcevRat ha` is a
torsion-free divisible nilpotent group of class at most `m` containing `G` as a subgroup with full
isolator, and any homomorphism `G₁ →* G₂` extends uniquely to `Group.MalcevRat.liftHom`.

## Main declarations

- `Group.MalcevRat`, `Group.MalcevRat.one`, `Group.MalcevRat.mul`, `Group.MalcevRat.inv`,
  `Group.MalcevRat.powℚ`, `Group.MalcevRat.instGroup`, `Group.instIsDivisibleMalcevRat`,
  `Group.instIsMulTorsionFreeMalcevRat`, `Group.instIsNilpotentMalcevRat`,
  `Group.MalcevRat.nilpotencyClass_le`
- `Group.MalcevRat.incl`, `Group.MalcevRat.incl_injective`,
  `Group.MalcevRat.isolator_range_incl_eq_top`, `Group.MalcevRat.liftHom`,
  `Group.MalcevRat.liftHom_comp_incl`, `Group.MalcevRat.liftHom_eq_of_comp_incl`,
  `Group.MalcevRat.liftHom_id`, `Group.MalcevRat.liftHom_comp`,
  `Group.MalcevRat.liftHom_injective`, `Group.MalcevRat.liftHom_powℚ`
- `Group.not_isDivisible_heisenberg_int`, `Group.malcevRat_heisenberg_int_witness`

## References

* Anatolij Dvurečenskij, Omid Zahiri, *Representation and Embedding of Pseudo MV-algebras with
  Square Roots II. Closures*, arXiv:2306.06114 (2023) (source licensed under CC BY 4.0).
-/

public section

open PaperLib.AddCommGroup PaperLib.AddSubgroup

open Subgroup

universe u v

/-! ### 1. Zariski Density of Integer Tuples in Rational Multivariate Polynomials -/

section ZariskiDensity

private lemma eval_finSuccEquiv_eq {k : ℕ} (v : Fin k → ℚ) (z : ℚ)
    (P : MvPolynomial (Fin (k + 1)) ℚ) :
    ((MvPolynomial.finSuccEquiv ℚ k P).map (MvPolynomial.eval v)).eval z =
      MvPolynomial.eval (Fin.cons z v) P := by
  let lhs : MvPolynomial (Fin (k + 1)) ℚ →+* ℚ := (Polynomial.evalRingHom z).comp
    ((Polynomial.mapRingHom (MvPolynomial.eval v)).comp
      (MvPolynomial.finSuccEquiv ℚ k).toRingHom)
  change lhs P = MvPolynomial.eval (Fin.cons z v) P
  congr 1
  refine MvPolynomial.ringHom_ext (fun q ↦ ?_) fun i ↦ ?_
  · change Polynomial.eval z
        (Polynomial.map (MvPolynomial.eval v)
          (MvPolynomial.finSuccEquiv ℚ k (MvPolynomial.C q))) =
      MvPolynomial.eval (Fin.cons z v) (MvPolynomial.C q)
    rw [MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
      Polynomial.map_C, MvPolynomial.eval_C, Polynomial.eval_C, MvPolynomial.eval_C]
  · induction i using Fin.cases with
    | zero =>
      change Polynomial.eval z
          (Polynomial.map (MvPolynomial.eval v)
            (MvPolynomial.finSuccEquiv ℚ k (MvPolynomial.X 0))) =
        MvPolynomial.eval (Fin.cons z v) (MvPolynomial.X 0)
      rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X, Polynomial.eval_X,
        MvPolynomial.eval_X, Fin.cons_zero]
    | succ i =>
      change Polynomial.eval z
          (Polynomial.map (MvPolynomial.eval v)
            (MvPolynomial.finSuccEquiv ℚ k (MvPolynomial.X i.succ))) =
        MvPolynomial.eval (Fin.cons z v) (MvPolynomial.X i.succ)
      rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, MvPolynomial.eval_X,
        Polynomial.eval_C, MvPolynomial.eval_X, Fin.cons_succ]

private lemma mvPolynomial_eq_zero_of_eval_int_eq_zero_fin :
    ∀ {k : ℕ} (P : MvPolynomial (Fin k) ℚ),
      (∀ v : Fin k → ℤ, MvPolynomial.eval (fun i ↦ (v i : ℚ)) P = 0) → P = 0
  | 0, P, h => by
    have h0 := h 0
    have heq : (fun i : Fin 0 ↦ ((0 : Fin 0 → ℤ) i : ℚ)) = Fin.elim0 :=
      funext fun i ↦ Fin.elim0 i
    have hP := MvPolynomial.eq_C_of_isEmpty P
    rw [heq, hP, MvPolynomial.eval_C] at h0
    rw [hP, h0, map_zero]
  | k + 1, P, h => by
    let p : Polynomial (MvPolynomial (Fin k) ℚ) := MvPolynomial.finSuccEquiv ℚ k P
    have hp : p = 0 := by
      apply AddMonoidAlgebra.ext; apply DFunLike.ext; intro d; change p.coeff d = 0
      apply mvPolynomial_eq_zero_of_eval_int_eq_zero_fin (p.coeff d)
      intro u
      have hu_poly : p.map (MvPolynomial.eval (fun i ↦ (u i : ℚ))) = 0 := by
        apply Polynomial.eq_zero_of_infinite_isRoot
        refine (Set.infinite_range_of_injective Int.cast_injective).mono ?_
        rintro _ ⟨z, rfl⟩
        change ((p.map (MvPolynomial.eval (fun i ↦ (u i : ℚ)))).eval (z : ℚ)) = 0
        rw [eval_finSuccEquiv_eq]
        have hcons : Fin.cons (z : ℚ) (fun i ↦ (u i : ℚ)) =
            fun i ↦ (((Fin.cons z u : Fin (k + 1) → ℤ) i : ℤ) : ℚ) := by
          ext i; induction i using Fin.cases <;> rfl
        rw [hcons]
        exact h (Fin.cons z u)
      simpa [Polynomial.coeff_map] using congrArg (fun q : Polynomial ℚ ↦ q.coeff d) hu_poly
    exact (MvPolynomial.finSuccEquiv ℚ k).injective (hp.trans (map_zero _).symm)

private lemma mvPolynomial_eq_zero_of_eval_int_eq_zero {σ : Type*} [Finite σ]
    (P : MvPolynomial σ ℚ)
    (h : ∀ v : σ → ℤ, MvPolynomial.eval (fun s ↦ (v s : ℚ)) P = 0) : P = 0 := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  let P' : MvPolynomial (Fin k) ℚ := MvPolynomial.rename e P
  have hP' : P' = 0 := mvPolynomial_eq_zero_of_eval_int_eq_zero_fin P' fun v ↦ by
    simp only [P', MvPolynomial.eval_rename]; simpa [Function.comp_def] using h (v ∘ e)
  exact (MvPolynomial.renameEquiv ℚ e).injective (hP'.trans (map_zero _).symm)

private lemma mvPolynomial_eval_eq_of_eval_int_eq {σ : Type*} [Finite σ]
    {P Q : MvPolynomial σ ℚ}
    (h : ∀ v : σ → ℤ, MvPolynomial.eval (fun s ↦ (v s : ℚ)) P =
      MvPolynomial.eval (fun s ↦ (v s : ℚ)) Q)
    (v : σ → ℚ) : MvPolynomial.eval v P = MvPolynomial.eval v Q := by
  have hsub : P - Q = 0 :=
    mvPolynomial_eq_zero_of_eval_int_eq_zero (P - Q) fun u ↦ by rw [map_sub, h u, sub_self]
  rw [sub_eq_zero.mp hsub]

end ZariskiDensity

namespace Group

/-! ### 2. Rational Mal'cev Coordinates on a Group with a Mal'cev Basis -/

section MalcevRat

/-- The rational Mal'cev completion `MalcevRat ha` of a group `G` equipped with a Mal'cev basis
`a : Fin m → G`, represented globally by rational coordinate vectors `Fin m → ℚ`. -/
@[ext]
structure MalcevRat {G : Type*} [Group G] {m : ℕ} {a : Fin m → G}
    (ha : IsMalcevBasis a) where
  /-- Coordinate vector in `Fin m → ℚ` relative to the Mal'cev basis `a`. -/
  coords : Fin m → ℚ

section Ops

variable {G : Type*} [Group G] {m : ℕ} {a : Fin m → G}

/-- Eta identity reconstructing a `MalcevRat ha` element from its coordinate vector. -/
theorem MalcevRat.mk_coords {ha : IsMalcevBasis a} (x : MalcevRat ha) :
    (⟨x.coords⟩ : MalcevRat ha) = x := rfl

private noncomputable def mulPoly (ha : IsMalcevBasis a) :
    Fin m → MvPolynomial (Fin m ⊕ Fin m) ℚ := ha.exists_mvPolynomial_mul.choose

private lemma mulPoly_spec (ha : IsMalcevBasis a) (x y : Fin m → ℤ) (i : Fin m) :
    (ha.coords (malcevProd a x * malcevProd a y) i : ℚ) =
      MvPolynomial.eval (Sum.elim (fun j ↦ (x j : ℚ)) (fun j ↦ (y j : ℚ))) (mulPoly ha i) :=
  ha.exists_mvPolynomial_mul.choose_spec x y i

private noncomputable def zpowPoly (ha : IsMalcevBasis a) :
    Fin m → MvPolynomial (Fin m ⊕ Unit) ℚ := ha.exists_mvPolynomial_zpow.choose

private lemma zpowPoly_spec (ha : IsMalcevBasis a) (x : Fin m → ℤ) (z : ℤ) (i : Fin m) :
    (ha.coords ((malcevProd a x) ^ z) i : ℚ) =
      MvPolynomial.eval (Sum.elim (fun j ↦ (x j : ℚ)) (fun _ ↦ (z : ℚ))) (zpowPoly ha i) :=
  ha.exists_mvPolynomial_zpow.choose_spec x z i

/-- Identity element `1` of `MalcevRat ha`, having zero Mal'cev coordinates. -/
noncomputable def MalcevRat.one (ha : IsMalcevBasis a) : MalcevRat ha := ⟨0⟩

/-- Multiplication on `MalcevRat ha` defined by evaluating Hall's multiplication polynomials. -/
noncomputable def MalcevRat.mul {ha : IsMalcevBasis a} (x y : MalcevRat ha) : MalcevRat ha :=
  ⟨fun i ↦ MvPolynomial.eval (Sum.elim x.coords y.coords) (mulPoly ha i)⟩

/-- Rational powering `x ^ q` on `MalcevRat ha` defined by evaluating Hall's powering
polynomials. -/
noncomputable def MalcevRat.powℚ {ha : IsMalcevBasis a} (x : MalcevRat ha) (q : ℚ) :
    MalcevRat ha :=
  ⟨fun i ↦ MvPolynomial.eval (Sum.elim x.coords (fun _ ↦ q)) (zpowPoly ha i)⟩

/-- Multiplicative inverse on `MalcevRat ha`, defined as `MalcevRat.powℚ x (-1)`. -/
noncomputable def MalcevRat.inv {ha : IsMalcevBasis a} (x : MalcevRat ha) : MalcevRat ha :=
  MalcevRat.powℚ x (-1)

private noncomputable def mulPolyComp {σ : Type*} (ha : IsMalcevBasis a)
    (F₁ F₂ : Fin m → MvPolynomial σ ℚ) (i : Fin m) : MvPolynomial σ ℚ :=
  MvPolynomial.aeval (Sum.elim F₁ F₂) (mulPoly ha i)

private noncomputable def zpowPolyComp {σ : Type*} (ha : IsMalcevBasis a)
    (F : Fin m → MvPolynomial σ ℚ) (Q : MvPolynomial σ ℚ) (i : Fin m) : MvPolynomial σ ℚ :=
  MvPolynomial.aeval (Sum.elim F (fun _ ↦ Q)) (zpowPoly ha i)

private lemma eval_aeval_rat {σ τ : Type*} (v : σ → ℚ) (g : τ → MvPolynomial σ ℚ)
    (φ : MvPolynomial τ ℚ) :
    MvPolynomial.eval v (MvPolynomial.aeval g φ) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval v (g i)) φ := by
  have hcomp : (MvPolynomial.eval v).comp (algebraMap ℚ (MvPolynomial σ ℚ)) = RingHom.id ℚ := by
    ext q; simp
  rw [MvPolynomial.map_aeval, hcomp]
  rfl

private lemma eval_mulPolyComp {σ : Type*} (ha : IsMalcevBasis a)
    (F₁ F₂ : Fin m → MvPolynomial σ ℚ) (v : σ → ℚ) (i : Fin m) :
    MvPolynomial.eval v (mulPolyComp ha F₁ F₂ i) =
      (MalcevRat.mul (⟨fun j ↦ MvPolynomial.eval v (F₁ j)⟩ : MalcevRat ha)
        ⟨fun j ↦ MvPolynomial.eval v (F₂ j)⟩).coords i := by
  have hsum : (fun x ↦ MvPolynomial.eval v (Sum.elim F₁ F₂ x)) =
      Sum.elim (fun j ↦ MvPolynomial.eval v (F₁ j)) (fun j ↦ MvPolynomial.eval v (F₂ j)) := by
    ext (j | j) <;> rfl
  rw [mulPolyComp, eval_aeval_rat, hsum]; rfl

private lemma eval_zpowPolyComp {σ : Type*} (ha : IsMalcevBasis a)
    (F : Fin m → MvPolynomial σ ℚ) (Q : MvPolynomial σ ℚ) (v : σ → ℚ) (i : Fin m) :
    MvPolynomial.eval v (zpowPolyComp ha F Q i) =
      (MalcevRat.powℚ (⟨fun j ↦ MvPolynomial.eval v (F j)⟩ : MalcevRat ha)
        (MvPolynomial.eval v Q)).coords i := by
  have hsum : (fun x : Fin m ⊕ Unit ↦ MvPolynomial.eval v (Sum.elim F (fun _ ↦ Q) x)) =
      Sum.elim (fun j ↦ MvPolynomial.eval v (F j)) (fun _ ↦ MvPolynomial.eval v Q) := by
    ext (j | ⟨⟩) <;> rfl
  rw [zpowPolyComp, eval_aeval_rat, hsum]; rfl

private lemma eval_mulPolyComp_int {σ : Type*} (ha : IsMalcevBasis a)
    {F₁ F₂ : Fin m → MvPolynomial σ ℚ} {v : σ → ℤ} {g₁ g₂ : G}
    (h₁ : ∀ j, MvPolynomial.eval (fun s ↦ (v s : ℚ)) (F₁ j) = (ha.coords g₁ j : ℚ))
    (h₂ : ∀ j, MvPolynomial.eval (fun s ↦ (v s : ℚ)) (F₂ j) = (ha.coords g₂ j : ℚ))
    (i : Fin m) :
    MvPolynomial.eval (fun s ↦ (v s : ℚ)) (mulPolyComp ha F₁ F₂ i) =
      (ha.coords (g₁ * g₂) i : ℚ) := by
  rw [mulPolyComp, eval_aeval_rat]
  have hsum : (fun x : Fin m ⊕ Fin m ↦
      MvPolynomial.eval (fun s ↦ (v s : ℚ)) (Sum.elim F₁ F₂ x)) =
      Sum.elim (fun j ↦ (ha.coords g₁ j : ℚ)) (fun j ↦ (ha.coords g₂ j : ℚ)) := by
    ext (j | j) <;> simp [h₁, h₂]
  rw [hsum, ← mulPoly_spec, ha.malcevProd_coords, ha.malcevProd_coords]

private lemma eval_zpowPolyComp_int {σ : Type*} (ha : IsMalcevBasis a)
    {F : Fin m → MvPolynomial σ ℚ} {Q : MvPolynomial σ ℚ} {v : σ → ℤ} {g : G} {z : ℤ}
    (hF : ∀ j, MvPolynomial.eval (fun s ↦ (v s : ℚ)) (F j) = (ha.coords g j : ℚ))
    (hQ : MvPolynomial.eval (fun s ↦ (v s : ℚ)) Q = (z : ℚ)) (i : Fin m) :
    MvPolynomial.eval (fun s ↦ (v s : ℚ)) (zpowPolyComp ha F Q i) =
      (ha.coords (g ^ z) i : ℚ) := by
  rw [zpowPolyComp, eval_aeval_rat]
  have hsum : (fun x : Fin m ⊕ Unit ↦
      MvPolynomial.eval (fun s ↦ (v s : ℚ)) (Sum.elim F (fun _ ↦ Q) x)) =
      Sum.elim (fun j ↦ (ha.coords g j : ℚ)) (fun _ ↦ (z : ℚ)) := by
    ext (j | ⟨⟩) <;> simp [hF, hQ]
  rw [hsum, ← zpowPoly_spec, ha.malcevProd_coords]

private lemma mul_one_aux (ha : IsMalcevBasis a) (x : MalcevRat ha) :
    MalcevRat.mul x (MalcevRat.one ha) = x := by
  ext i
  have h := mvPolynomial_eval_eq_of_eval_int_eq (σ := Fin m)
    (P := mulPolyComp ha MvPolynomial.X 0 i) (Q := MvPolynomial.X i)
    (fun v ↦ by
      rw [eval_mulPolyComp_int ha (g₁ := malcevProd a v) (g₂ := 1)
        (fun j ↦ by simp [ha.coords_malcevProd]) (fun j ↦ by simp),
        mul_one, ha.coords_malcevProd, MvPolynomial.eval_X])
    x.coords
  rw [eval_mulPolyComp] at h
  have hzero : (⟨fun _ ↦ (0 : ℚ)⟩ : MalcevRat ha) = MalcevRat.one ha := by ext; rfl
  simpa [hzero, MalcevRat.mk_coords] using h

private lemma one_mul_aux (ha : IsMalcevBasis a) (x : MalcevRat ha) :
    MalcevRat.mul (MalcevRat.one ha) x = x := by
  ext i
  have h := mvPolynomial_eval_eq_of_eval_int_eq (σ := Fin m)
    (P := mulPolyComp ha 0 MvPolynomial.X i) (Q := MvPolynomial.X i)
    (fun v ↦ by
      rw [eval_mulPolyComp_int ha (g₁ := 1) (g₂ := malcevProd a v)
        (fun j ↦ by simp) (fun j ↦ by simp [ha.coords_malcevProd]),
        one_mul, ha.coords_malcevProd, MvPolynomial.eval_X])
    x.coords
  rw [eval_mulPolyComp] at h
  have hzero : (⟨fun _ ↦ (0 : ℚ)⟩ : MalcevRat ha) = MalcevRat.one ha := by ext; rfl
  simpa [hzero, MalcevRat.mk_coords] using h

private lemma mul_assoc_aux (ha : IsMalcevBasis a) (x y z : MalcevRat ha) :
    MalcevRat.mul (MalcevRat.mul x y) z = MalcevRat.mul x (MalcevRat.mul y z) := by
  ext i
  let X₁ : Fin m → MvPolynomial (Fin m ⊕ Fin m ⊕ Fin m) ℚ := fun j ↦ MvPolynomial.X (Sum.inl j)
  let X₂ : Fin m → MvPolynomial (Fin m ⊕ Fin m ⊕ Fin m) ℚ :=
    fun j ↦ MvPolynomial.X (Sum.inr (Sum.inl j))
  let X₃ : Fin m → MvPolynomial (Fin m ⊕ Fin m ⊕ Fin m) ℚ :=
    fun j ↦ MvPolynomial.X (Sum.inr (Sum.inr j))
  have h := mvPolynomial_eval_eq_of_eval_int_eq
    (P := mulPolyComp ha (mulPolyComp ha X₁ X₂) X₃ i)
    (Q := mulPolyComp ha X₁ (mulPolyComp ha X₂ X₃) i)
    (fun v ↦ by
      let g₁ := malcevProd a (fun j ↦ v (Sum.inl j))
      let g₂ := malcevProd a (fun j ↦ v (Sum.inr (Sum.inl j)))
      let g₃ := malcevProd a (fun j ↦ v (Sum.inr (Sum.inr j)))
      rw [eval_mulPolyComp_int ha (g₁ := g₁ * g₂) (g₂ := g₃)
        (fun j ↦ eval_mulPolyComp_int ha (g₁ := g₁) (g₂ := g₂)
          (fun _ ↦ by simp [X₁, g₁, ha.coords_malcevProd])
          (fun _ ↦ by simp [X₂, g₂, ha.coords_malcevProd]) j)
        (fun _ ↦ by simp [X₃, g₃, ha.coords_malcevProd])]
      rw [eval_mulPolyComp_int ha (g₁ := g₁) (g₂ := g₂ * g₃)
        (fun _ ↦ by simp [X₁, g₁, ha.coords_malcevProd])
        (fun j ↦ eval_mulPolyComp_int ha (g₁ := g₂) (g₂ := g₃)
          (fun _ ↦ by simp [X₂, g₂, ha.coords_malcevProd])
          (fun _ ↦ by simp [X₃, g₃, ha.coords_malcevProd]) j), mul_assoc])
    (Sum.elim x.coords (Sum.elim y.coords z.coords))
  simpa [eval_mulPolyComp, X₁, X₂, X₃] using h

private lemma powℚ_zero_aux (ha : IsMalcevBasis a) (x : MalcevRat ha) :
    MalcevRat.powℚ x 0 = MalcevRat.one ha := by
  ext i
  have h := mvPolynomial_eval_eq_of_eval_int_eq (σ := Fin m)
    (P := zpowPolyComp ha MvPolynomial.X 0 i) (Q := 0)
    (fun v ↦ by
      rw [eval_zpowPolyComp_int ha (g := malcevProd a v) (z := 0)
        (fun _ ↦ by simp [ha.coords_malcevProd]) (by simp),
        zpow_zero, ha.coords_one, Pi.zero_apply, Int.cast_zero, map_zero])
    x.coords
  simpa [eval_zpowPolyComp, MalcevRat.one] using h

private lemma powℚ_add_aux (ha : IsMalcevBasis a) (x : MalcevRat ha) (p q : ℚ) :
    MalcevRat.powℚ x (p + q) = MalcevRat.mul (MalcevRat.powℚ x p) (MalcevRat.powℚ x q) := by
  ext i
  let X₀ : Fin m → MvPolynomial (Fin m ⊕ Unit ⊕ Unit) ℚ := fun j ↦ MvPolynomial.X (Sum.inl j)
  let P₀ : MvPolynomial (Fin m ⊕ Unit ⊕ Unit) ℚ := MvPolynomial.X (Sum.inr (Sum.inl ()))
  let Q₀ : MvPolynomial (Fin m ⊕ Unit ⊕ Unit) ℚ := MvPolynomial.X (Sum.inr (Sum.inr ()))
  have h := mvPolynomial_eval_eq_of_eval_int_eq
    (P := zpowPolyComp ha X₀ (P₀ + Q₀) i)
    (Q := mulPolyComp ha (zpowPolyComp ha X₀ P₀) (zpowPolyComp ha X₀ Q₀) i)
    (fun v ↦ by
      let g := malcevProd a (fun j ↦ v (Sum.inl j))
      let a₁ := v (Sum.inr (Sum.inl ()))
      let a₂ := v (Sum.inr (Sum.inr ()))
      rw [eval_zpowPolyComp_int ha (g := g) (z := a₁ + a₂)
        (fun _ ↦ by simp [X₀, g, ha.coords_malcevProd]) (by simp [P₀, Q₀, a₁, a₂])]
      rw [eval_mulPolyComp_int ha (g₁ := g ^ a₁) (g₂ := g ^ a₂)
        (fun j ↦ eval_zpowPolyComp_int ha (g := g) (z := a₁)
          (fun _ ↦ by simp [X₀, g, ha.coords_malcevProd]) (by simp [P₀, a₁]) j)
        (fun j ↦ eval_zpowPolyComp_int ha (g := g) (z := a₂)
          (fun _ ↦ by simp [X₀, g, ha.coords_malcevProd]) (by simp [Q₀, a₂]) j), ← zpow_add])
    (Sum.elim x.coords (Sum.elim (fun _ ↦ p) (fun _ ↦ q)))
  simpa [eval_zpowPolyComp, eval_mulPolyComp, X₀, P₀, Q₀] using h

private lemma inv_mul_cancel_aux (ha : IsMalcevBasis a) (x : MalcevRat ha) :
    MalcevRat.mul (MalcevRat.inv x) x = MalcevRat.one ha := by
  ext i
  have h := mvPolynomial_eval_eq_of_eval_int_eq (σ := Fin m)
    (P := mulPolyComp ha (zpowPolyComp ha MvPolynomial.X (-1)) MvPolynomial.X i) (Q := 0)
    (fun v ↦ by
      let g := malcevProd a v
      rw [eval_mulPolyComp_int ha (g₁ := g ^ (-1 : ℤ)) (g₂ := g)
        (fun j ↦ eval_zpowPolyComp_int ha (g := g) (z := -1)
          (fun _ ↦ by simp [g, ha.coords_malcevProd]) (by simp) j)
        (fun _ ↦ by simp [g, ha.coords_malcevProd]),
        zpow_neg_one, inv_mul_cancel, ha.coords_one, Pi.zero_apply, Int.cast_zero, map_zero])
    x.coords
  simpa [eval_mulPolyComp, eval_zpowPolyComp, MalcevRat.inv, MalcevRat.one] using h

/-- Group structure on `MalcevRat ha` extending multiplication from `G` via Hall's polynomials. -/
@[no_expose]
noncomputable instance MalcevRat.instGroup (ha : IsMalcevBasis a) : Group (MalcevRat ha) where
  mul := MalcevRat.mul
  one := MalcevRat.one ha
  inv := MalcevRat.inv
  mul_assoc := mul_assoc_aux ha
  one_mul := one_mul_aux ha
  mul_one := mul_one_aux ha
  inv_mul_cancel := inv_mul_cancel_aux ha

/-- The identity element `1` of `MalcevRat ha` has zero coordinate vector. -/
@[simp]
theorem MalcevRat.one_coords (ha : IsMalcevBasis a) : (1 : MalcevRat ha).coords = 0 := by
  change (MalcevRat.one ha).coords = 0; rfl

/-- `MalcevRat.one ha` equals `1`. -/
theorem MalcevRat.one_eq (ha : IsMalcevBasis a) : MalcevRat.one ha = 1 := by
  change MalcevRat.one ha = MalcevRat.one ha; rfl

/-- `MalcevRat.mul x y` equals `x * y`. -/
theorem MalcevRat.mul_eq {ha : IsMalcevBasis a} (x y : MalcevRat ha) :
    MalcevRat.mul x y = x * y := by
  change MalcevRat.mul x y = MalcevRat.mul x y; rfl

/-- `MalcevRat.inv x` equals `x⁻¹`. -/
theorem MalcevRat.inv_eq {ha : IsMalcevBasis a} (x : MalcevRat ha) :
    MalcevRat.inv x = x⁻¹ := by
  change MalcevRat.inv x = MalcevRat.inv x; rfl

/-- The group inverse on `MalcevRat ha` is given by `powℚ x (-1)`. -/
theorem MalcevRat.inv_eq_powℚ {ha : IsMalcevBasis a} (x : MalcevRat ha) :
    x⁻¹ = MalcevRat.powℚ x (-1) := by
  change MalcevRat.inv x = MalcevRat.powℚ x (-1); rfl

/-- Rational power `x ^ 0 = 1` on `MalcevRat ha`. -/
@[simp]
theorem MalcevRat.powℚ_zero {ha : IsMalcevBasis a} (x : MalcevRat ha) :
    MalcevRat.powℚ x 0 = 1 := powℚ_zero_aux ha x

/-- Rational power `x ^ 1 = x` on `MalcevRat ha`. -/
@[simp]
theorem MalcevRat.powℚ_one {ha : IsMalcevBasis a} (x : MalcevRat ha) :
    MalcevRat.powℚ x 1 = x := by
  ext i
  have h := mvPolynomial_eval_eq_of_eval_int_eq (σ := Fin m)
    (P := zpowPolyComp ha MvPolynomial.X 1 i) (Q := MvPolynomial.X i)
    (fun v ↦ by
      rw [eval_zpowPolyComp_int ha (g := malcevProd a v) (z := 1)
        (fun _ ↦ by simp [ha.coords_malcevProd]) (by simp),
        zpow_one, ha.coords_malcevProd, MvPolynomial.eval_X])
    x.coords
  simpa [eval_zpowPolyComp] using h

/-- Rational power `1 ^ q = 1` on `MalcevRat ha`. -/
@[simp]
theorem MalcevRat.one_powℚ (ha : IsMalcevBasis a) (q : ℚ) :
    MalcevRat.powℚ (1 : MalcevRat ha) q = 1 := by
  ext i
  have h := mvPolynomial_eval_eq_of_eval_int_eq (σ := Unit)
    (P := zpowPolyComp ha 0 (MvPolynomial.X ()) i) (Q := 0)
    (fun v ↦ by
      rw [eval_zpowPolyComp_int ha (g := 1) (z := v ()) (fun _ ↦ by simp) (by simp),
        one_zpow, ha.coords_one, Pi.zero_apply, Int.cast_zero, map_zero])
    (fun _ ↦ q)
  rw [eval_zpowPolyComp] at h
  have hzero : (⟨fun _ ↦ (0 : ℚ)⟩ : MalcevRat ha) = (1 : MalcevRat ha) := by
    ext; simp [MalcevRat.one_coords]
  simpa [hzero] using h

/-- Rational power additivity `powℚ x (p + q) = powℚ x p * powℚ x q`. -/
theorem MalcevRat.powℚ_add {ha : IsMalcevBasis a} (x : MalcevRat ha) (p q : ℚ) :
    MalcevRat.powℚ x (p + q) = MalcevRat.powℚ x p * MalcevRat.powℚ x q := powℚ_add_aux ha x p q

/-- Rational power inversion `powℚ x (-q) = (powℚ x q)⁻¹`. -/
theorem MalcevRat.powℚ_neg {ha : IsMalcevBasis a} (x : MalcevRat ha) (q : ℚ) :
    MalcevRat.powℚ x (-q) = (MalcevRat.powℚ x q)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← MalcevRat.powℚ_add, neg_add_cancel, MalcevRat.powℚ_zero]

/-- Rational power multiplicativity `powℚ (powℚ x p) q = powℚ x (p * q)`. -/
theorem MalcevRat.powℚ_mul {ha : IsMalcevBasis a} (x : MalcevRat ha) (p q : ℚ) :
    MalcevRat.powℚ (MalcevRat.powℚ x p) q = MalcevRat.powℚ x (p * q) := by
  ext i
  let X₀ : Fin m → MvPolynomial (Fin m ⊕ Unit ⊕ Unit) ℚ := fun j ↦ MvPolynomial.X (Sum.inl j)
  let P₀ : MvPolynomial (Fin m ⊕ Unit ⊕ Unit) ℚ := MvPolynomial.X (Sum.inr (Sum.inl ()))
  let Q₀ : MvPolynomial (Fin m ⊕ Unit ⊕ Unit) ℚ := MvPolynomial.X (Sum.inr (Sum.inr ()))
  have h := mvPolynomial_eval_eq_of_eval_int_eq
    (P := zpowPolyComp ha (zpowPolyComp ha X₀ P₀) Q₀ i)
    (Q := zpowPolyComp ha X₀ (P₀ * Q₀) i)
    (fun v ↦ by
      let g := malcevProd a (fun j ↦ v (Sum.inl j))
      let a₁ := v (Sum.inr (Sum.inl ()))
      let a₂ := v (Sum.inr (Sum.inr ()))
      rw [eval_zpowPolyComp_int ha (g := g ^ a₁) (z := a₂)
        (fun j ↦ eval_zpowPolyComp_int ha (g := g) (z := a₁)
          (fun _ ↦ by simp [X₀, g, ha.coords_malcevProd]) (by simp [P₀, a₁]) j)
        (by simp [Q₀, a₂])]
      rw [eval_zpowPolyComp_int ha (g := g) (z := a₁ * a₂)
        (fun _ ↦ by simp [X₀, g, ha.coords_malcevProd]) (by simp [P₀, Q₀, a₁, a₂]), ← zpow_mul])
    (Sum.elim x.coords (Sum.elim (fun _ ↦ p) (fun _ ↦ q)))
  simpa [eval_zpowPolyComp, X₀, P₀, Q₀] using h

/-- Natural number powers on `MalcevRat ha` coincide with `powℚ`. -/
theorem MalcevRat.npow_eq_powℚ {ha : IsMalcevBasis a} (x : MalcevRat ha) (n : ℕ) :
    x ^ n = MalcevRat.powℚ x (n : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, MalcevRat.powℚ_add, MalcevRat.powℚ_one]

/-- Integer powers on `MalcevRat ha` coincide with `powℚ`. -/
theorem MalcevRat.zpow_eq_powℚ {ha : IsMalcevBasis a} (x : MalcevRat ha) (k : ℤ) :
    x ^ k = MalcevRat.powℚ x (k : ℚ) := by
  cases k with
  | ofNat n => simp [MalcevRat.npow_eq_powℚ]
  | negSucc n =>
    simp only [zpow_negSucc, MalcevRat.npow_eq_powℚ, Int.cast_negSucc]
    rw [← MalcevRat.powℚ_neg]

end Ops

section StructureInstances

open scoped commutatorElement

variable {G : Type*} [Group G] {m : ℕ} {a : Fin m → G} (ha : IsMalcevBasis a)

/-- `MalcevRat ha` is divisible (`Group.IsDivisible`): every element has an `n`-th root
`MalcevRat.powℚ x (1 / n)` for `0 < n`. -/
instance instIsDivisibleMalcevRat : Group.IsDivisible (MalcevRat ha) where
  exists_pow_eq x n hn := by
    refine ⟨MalcevRat.powℚ x (1 / (n : ℚ)), ?_⟩
    rw [MalcevRat.npow_eq_powℚ, MalcevRat.powℚ_mul,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr hn.ne'), MalcevRat.powℚ_one]

/-- `MalcevRat ha` is torsion-free (`IsMulTorsionFree`). -/
instance instIsMulTorsionFreeMalcevRat : IsMulTorsionFree (MalcevRat ha) := by
  rw [Group.isMulTorsionFree_iff_pow_eq_one]
  intro n hn x hxn
  have h : MalcevRat.powℚ (x ^ n) (1 / (n : ℚ)) = MalcevRat.powℚ 1 (1 / (n : ℚ)) := by rw [hxn]
  rw [MalcevRat.npow_eq_powℚ, MalcevRat.powℚ_mul,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr hn.ne'), MalcevRat.powℚ_one,
    MalcevRat.one_powℚ] at h
  exact h

private noncomputable def maskVars {σ : Type*} (k : ℕ) (f : Fin m → MvPolynomial σ ℚ) :
    Fin m → MvPolynomial σ ℚ :=
  fun j ↦ if k ≤ j.val then f j else 0

private lemma coords_malcevProd_mem_sub (a : Fin m → G) (i : Fin (m + 1)) (u : Fin m → ℤ) :
    malcevProd a (fun j : Fin m ↦ if i.val ≤ j.val then u j else 0) ∈ malcevSubgroup a i := by
  rw [malcevProd_def]
  refine Subgroup.list_prod_mem _ fun g hg ↦ ?_
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hg
  by_cases hj : i.val ≤ j.val
  · simpa [hj] using zpow_mem (a_mem_malcevSubgroup a hj) (u j)
  · simp [hj]

private lemma mul_coords_lt_zero (i : Fin (m + 1)) {x y : MalcevRat ha}
    (hx : ∀ j : Fin m, j.val < i.val → x.coords j = 0)
    (hy : ∀ j : Fin m, j.val < i.val → y.coords j = 0) :
    ∀ j : Fin m, j.val < i.val → (x * y).coords j = 0 := by
  intro j hj
  let X₁ : Fin m → MvPolynomial (Fin m ⊕ Fin m) ℚ :=
    maskVars i.val fun l ↦ MvPolynomial.X (Sum.inl l)
  let X₂ : Fin m → MvPolynomial (Fin m ⊕ Fin m) ℚ :=
    maskVars i.val fun l ↦ MvPolynomial.X (Sum.inr l)
  have heq := mvPolynomial_eval_eq_of_eval_int_eq (P := mulPolyComp ha X₁ X₂ j) (Q := 0)
    (fun v ↦ by
      let u₁ : Fin m → ℤ := fun l ↦ if i.val ≤ l.val then v (Sum.inl l) else 0
      let u₂ : Fin m → ℤ := fun l ↦ if i.val ≤ l.val then v (Sum.inr l) else 0
      rw [eval_mulPolyComp_int ha (g₁ := malcevProd a u₁) (g₂ := malcevProd a u₂)
        (fun l ↦ by
          by_cases hl : i.val ≤ l.val <;> simp [X₁, maskVars, hl, u₁, ha.coords_malcevProd])
        (fun l ↦ by
          by_cases hl : i.val ≤ l.val <;> simp [X₂, maskVars, hl, u₂, ha.coords_malcevProd])]
      have hmem : malcevProd a u₁ * malcevProd a u₂ ∈ malcevSubgroup a i :=
        mul_mem (coords_malcevProd_mem_sub a i _) (coords_malcevProd_mem_sub a i _)
      rw [(ha.mem_malcevSubgroup_iff_forall_lt_coords_eq_zero i _).mp hmem j hj]; simp)
    (Sum.elim x.coords y.coords)
  have hx' : (fun l ↦ MvPolynomial.eval (Sum.elim x.coords y.coords) (X₁ l)) = x.coords := by
    ext l; by_cases hl : i.val ≤ l.val
    · simp [X₁, maskVars, hl]
    · simp [X₁, maskVars, hl, hx l (Nat.lt_of_not_le hl)]
  have hy' : (fun l ↦ MvPolynomial.eval (Sum.elim x.coords y.coords) (X₂ l)) = y.coords := by
    ext l; by_cases hl : i.val ≤ l.val
    · simp [X₂, maskVars, hl]
    · simp [X₂, maskVars, hl, hy l (Nat.lt_of_not_le hl)]
  rw [eval_mulPolyComp, hx', hy', map_zero] at heq
  simpa [MalcevRat.mul_eq, MalcevRat.mk_coords] using heq

private lemma powℚ_coords_lt_zero (i : Fin (m + 1)) {x : MalcevRat ha}
    (hx : ∀ j : Fin m, j.val < i.val → x.coords j = 0) (q : ℚ) :
    ∀ j : Fin m, j.val < i.val → (MalcevRat.powℚ x q).coords j = 0 := by
  intro j hj
  let X₀ : Fin m → MvPolynomial (Fin m ⊕ Unit) ℚ :=
    maskVars i.val fun l ↦ MvPolynomial.X (Sum.inl l)
  let Q₀ : MvPolynomial (Fin m ⊕ Unit) ℚ := MvPolynomial.X (Sum.inr ())
  have heq := mvPolynomial_eval_eq_of_eval_int_eq (P := zpowPolyComp ha X₀ Q₀ j) (Q := 0)
    (fun v ↦ by
      let u : Fin m → ℤ := fun l ↦ if i.val ≤ l.val then v (Sum.inl l) else 0
      rw [eval_zpowPolyComp_int ha (g := malcevProd a u) (z := v (Sum.inr ()))
        (fun l ↦ by
          by_cases hl : i.val ≤ l.val <;> simp [X₀, maskVars, hl, u, ha.coords_malcevProd])
        (by simp [Q₀])]
      have hmem : (malcevProd a u) ^ v (Sum.inr ()) ∈ malcevSubgroup a i :=
        zpow_mem (coords_malcevProd_mem_sub a i _) _
      rw [(ha.mem_malcevSubgroup_iff_forall_lt_coords_eq_zero i _).mp hmem j hj]; simp)
    (Sum.elim x.coords fun _ ↦ q)
  have hx' : (fun l ↦ MvPolynomial.eval (Sum.elim x.coords fun _ ↦ q) (X₀ l)) = x.coords := by
    ext l; by_cases hl : i.val ≤ l.val
    · simp [X₀, maskVars, hl]
    · simp [X₀, maskVars, hl, hx l (Nat.lt_of_not_le hl)]
  have hq' : MvPolynomial.eval (Sum.elim x.coords fun _ ↦ q) Q₀ = q := by simp [Q₀]
  rw [eval_zpowPolyComp, hx', hq', map_zero] at heq
  simpa [MalcevRat.mk_coords] using heq

private lemma inv_coords_lt_zero (i : Fin (m + 1)) {x : MalcevRat ha}
    (hx : ∀ j : Fin m, j.val < i.val → x.coords j = 0) :
    ∀ j : Fin m, j.val < i.val → x⁻¹.coords j = 0 :=
  MalcevRat.inv_eq_powℚ x ▸ powℚ_coords_lt_zero ha i hx (-1)

private lemma comm_coords_lt_zero (i : Fin m) (g : MalcevRat ha) {y : MalcevRat ha}
    (hy : ∀ j : Fin m, j.val < i.castSucc.val → y.coords j = 0) :
    ∀ j : Fin m, j.val < i.succ.val → ⁅g, y⁆.coords j = 0 := by
  intro j hj
  let X₁ : Fin m → MvPolynomial (Fin m ⊕ Fin m) ℚ := fun l ↦ MvPolynomial.X (Sum.inl l)
  let X₂ : Fin m → MvPolynomial (Fin m ⊕ Fin m) ℚ :=
    maskVars i.val fun l ↦ MvPolynomial.X (Sum.inr l)
  let Pcomm := mulPolyComp ha (mulPolyComp ha X₁ X₂)
    (mulPolyComp ha (zpowPolyComp ha X₁ (-1)) (zpowPolyComp ha X₂ (-1)))
  have heq := mvPolynomial_eval_eq_of_eval_int_eq (P := Pcomm j) (Q := 0)
    (fun v ↦ by
      let g₀ := malcevProd a (fun l ↦ v (Sum.inl l))
      let u : Fin m → ℤ := fun l ↦ if i.val ≤ l.val then v (Sum.inr l) else 0
      let y₀ := malcevProd a u
      rw [eval_mulPolyComp_int ha (g₁ := g₀ * y₀) (g₂ := g₀ ^ (-1 : ℤ) * y₀ ^ (-1 : ℤ))
        (fun l ↦ eval_mulPolyComp_int ha (g₁ := g₀) (g₂ := y₀)
          (fun _ ↦ by simp [X₁, g₀, ha.coords_malcevProd])
          (fun s ↦ by
            change MvPolynomial.eval (fun r ↦ (v r : ℚ))
              (if i.val ≤ s.val then MvPolynomial.X (Sum.inr s) else 0) =
              ((ha.coords (malcevProd a u) s : ℤ) : ℚ)
            rw [ha.coords_malcevProd]
            dsimp only [u]
            split_ifs <;> simp) l)
        (fun l ↦ eval_mulPolyComp_int ha (g₁ := g₀ ^ (-1 : ℤ)) (g₂ := y₀ ^ (-1 : ℤ))
          (fun s ↦ eval_zpowPolyComp_int ha (g := g₀) (z := -1)
            (fun _ ↦ by simp [X₁, g₀, ha.coords_malcevProd]) (by simp) s)
          (fun s ↦ eval_zpowPolyComp_int ha (g := y₀) (z := -1)
            (fun r ↦ by
              change MvPolynomial.eval (fun t ↦ (v t : ℚ))
                (if i.val ≤ r.val then MvPolynomial.X (Sum.inr r) else 0) =
                ((ha.coords (malcevProd a u) r : ℤ) : ℚ)
              rw [ha.coords_malcevProd]
              dsimp only [u]
              split_ifs <;> simp) (by simp) s) l)]
      have hmem : g₀ * y₀ * (g₀ ^ (-1 : ℤ) * y₀ ^ (-1 : ℤ)) ∈ malcevSubgroup a i.succ := by
        rw [zpow_neg_one, zpow_neg_one, ← mul_assoc, ← commutatorElement_def]
        exact ha.commutator_top_malcevSubgroup_le i
          (Subgroup.commutator_mem_commutator (Subgroup.mem_top g₀)
            (coords_malcevProd_mem_sub a i.castSucc _))
      rw [(ha.mem_malcevSubgroup_iff_forall_lt_coords_eq_zero i.succ _).mp hmem j hj]; simp)
    (Sum.elim g.coords y.coords)
  have hx₁ : ∀ l, MvPolynomial.eval (Sum.elim g.coords y.coords) (X₁ l) = g.coords l :=
    fun l ↦ by simp [X₁]
  have hy' : ∀ l, MvPolynomial.eval (Sum.elim g.coords y.coords) (X₂ l) = y.coords l := by
    intro l
    change MvPolynomial.eval (Sum.elim g.coords y.coords)
      (if i.val ≤ l.val then MvPolynomial.X (Sum.inr l) else 0) = y.coords l
    split_ifs with hl
    · simp
    · simp [hy l (Nat.lt_of_not_le hl)]
  have mk_eta : ∀ z : MalcevRat ha, (⟨fun l ↦ z.coords l⟩ : MalcevRat ha) = z := fun _ ↦ rfl
  have hinvg : MalcevRat.powℚ g (-1) = g⁻¹ := (MalcevRat.inv_eq_powℚ g).symm
  have hinvy : MalcevRat.powℚ y (-1) = y⁻¹ := (MalcevRat.inv_eq_powℚ y).symm
  dsimp only [Pcomm] at heq
  simp only [eval_mulPolyComp, eval_zpowPolyComp, hx₁, hy', mk_eta, map_neg, map_one,
    map_zero, hinvg, hinvy, MalcevRat.mul_eq] at heq
  simpa [commutatorElement_def, mul_assoc] using heq

private def ratTrailingSubgroup (i : Fin (m + 1)) : Subgroup (MalcevRat ha) where
  carrier := {x : MalcevRat ha | ∀ j : Fin m, j.val < i.val → x.coords j = 0}
  one_mem' j _ := by simp
  mul_mem' hx hy := mul_coords_lt_zero ha i hx hy
  inv_mem' hx := inv_coords_lt_zero ha i hx

private lemma ratTrailingSubgroup_commutator (i : Fin m) :
    ⁅(⊤ : Subgroup (MalcevRat ha)), ratTrailingSubgroup ha i.castSucc⁆ ≤
      ratTrailingSubgroup ha i.succ := by
  rw [Subgroup.commutator_le]
  exact fun g _ y hy ↦ comm_coords_lt_zero ha i g hy

private lemma ratTrailingSubgroup_normal (i : Fin m) :
    (ratTrailingSubgroup ha i.succ).Normal where
  conj_mem y hy g := by
    have hcomm : ⁅g, y⁆ ∈ ratTrailingSubgroup ha i.succ :=
      comm_coords_lt_zero ha i g fun j hj ↦ hy j (lt_trans hj (Nat.lt_succ_self _))
    have hmul : ⁅g, y⁆ * y = g * y * g⁻¹ := by
      rw [commutatorElement_def, mul_assoc, inv_mul_cancel, mul_one]
    exact hmul ▸ mul_mem hcomm hy

private lemma lcs_le_ratTrailingSubgroup :
    ∀ i : ℕ, (hi : i ≤ m) →
      (⊤ : Subgroup (MalcevRat ha)).lowerCentralSeries i ≤
        ratTrailingSubgroup ha ⟨i, Nat.lt_succ_of_le hi⟩
  | 0, _ => by
    rw [Subgroup.lowerCentralSeries_zero]
    exact fun _ _ j hj ↦ absurd hj (Nat.not_lt_zero _)
  | i + 1, hi => by
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_comm]
    exact (Subgroup.commutator_mono le_rfl
      (lcs_le_ratTrailingSubgroup i (Nat.le_of_succ_le hi))).trans
      (ratTrailingSubgroup_commutator ha ⟨i, hi⟩)

/-- `MalcevRat ha` is nilpotent (`Group.IsNilpotent`). -/
instance instIsNilpotentMalcevRat : Group.IsNilpotent (MalcevRat ha) := by
  refine Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨m, ?_⟩
  rw [eq_bot_iff]
  refine (lcs_le_ratTrailingSubgroup ha m le_rfl).trans fun x hx ↦ ?_
  rw [Subgroup.mem_bot]; ext j; exact hx j j.isLt

/-- The nilpotency class of `MalcevRat ha` is at most the Mal'cev basis length `m`. -/
theorem MalcevRat.nilpotencyClass_le : Group.nilpotencyClass (MalcevRat ha) ≤ m := by
  refine Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp ?_
  rw [eq_bot_iff]
  refine (lcs_le_ratTrailingSubgroup ha m le_rfl).trans fun x hx ↦ ?_
  rw [Subgroup.mem_bot]; ext j; exact hx j j.isLt

end StructureInstances

section InclAndLift

variable {G : Type*} [Group G] {m : ℕ} {a : Fin m → G}

/-- Canonical group homomorphism `G →* MalcevRat ha` sending `g` to its integer Mal'cev
coordinates viewed inside `ℚ`. -/
noncomputable def MalcevRat.incl (ha : IsMalcevBasis a) : G →* MalcevRat ha where
  toFun g := ⟨fun i ↦ (ha.coords g i : ℚ)⟩
  map_one' := by ext i; simp
  map_mul' g₁ g₂ := by
    ext i
    change (ha.coords (g₁ * g₂) i : ℚ) =
      MvPolynomial.eval (Sum.elim (fun j ↦ (ha.coords g₁ j : ℚ)) (fun j ↦ (ha.coords g₂ j : ℚ)))
        (mulPoly ha i)
    rw [← mulPoly_spec, ha.malcevProd_coords, ha.malcevProd_coords]

/-- Evaluation of the `i`-th coordinate of `MalcevRat.incl ha g`. -/
@[simp]
theorem MalcevRat.incl_apply_coords (ha : IsMalcevBasis a) (g : G) (i : Fin m) :
    (MalcevRat.incl ha g).coords i = (ha.coords g i : ℚ) := by
  change (⟨fun j ↦ (ha.coords g j : ℚ)⟩ : MalcevRat ha).coords i = _; rfl

/-- Coordinate vector of `MalcevRat.incl ha g`. -/
theorem MalcevRat.incl_coords (ha : IsMalcevBasis a) (g : G) :
    (MalcevRat.incl ha g).coords = fun i ↦ (ha.coords g i : ℚ) := by
  ext i; exact MalcevRat.incl_apply_coords ha g i

/-- `MalcevRat.incl ha : G →* MalcevRat ha` is injective. -/
theorem MalcevRat.incl_injective (ha : IsMalcevBasis a) :
    Function.Injective (MalcevRat.incl ha) := by
  intro g₁ g₂ h
  have hcoords : ha.coords g₁ = ha.coords g₂ := by
    ext i; exact Int.cast_injective (congrFun (congrArg MalcevRat.coords h) i)
  rw [← ha.malcevProd_coords g₁, ← ha.malcevProd_coords g₂, hcoords]

private lemma list_ofFn_eval_poly {G' : Type*} [Group G'] {m' : ℕ} {a' : Fin m' → G'}
    (ha' : IsMalcevBasis a') {σ : Type*} :
    ∀ (k : ℕ) (b : Fin k → MalcevRat ha') (E : Fin k → MvPolynomial σ ℚ),
      ∃ R : Fin m' → MvPolynomial σ ℚ, ∀ (v : σ → ℚ) (j : Fin m'),
        MvPolynomial.eval v (R j) =
          ((List.ofFn fun i : Fin k ↦
            MalcevRat.powℚ (b i) (MvPolynomial.eval v (E i))).prod).coords j
  | 0, _, _ => ⟨0, fun v j ↦ by simp⟩
  | k + 1, b, E => by
    obtain ⟨R', hR'⟩ := list_ofFn_eval_poly ha' k (b ∘ Fin.succ) (E ∘ Fin.succ)
    let F₀ : Fin m' → MvPolynomial σ ℚ :=
      zpowPolyComp ha' (fun j ↦ MvPolynomial.C ((b 0).coords j)) (E 0)
    refine ⟨mulPolyComp ha' F₀ R', fun v j ↦ ?_⟩
    rw [eval_mulPolyComp, List.ofFn_succ, List.prod_cons]
    have hF₀ : (⟨fun l ↦ MvPolynomial.eval v (F₀ l)⟩ : MalcevRat ha') =
        MalcevRat.powℚ (b 0) (MvPolynomial.eval v (E 0)) := by
      ext l; dsimp only [F₀]; rw [eval_zpowPolyComp]; simp [MalcevRat.mk_coords]
    have hR'' : (⟨fun l ↦ MvPolynomial.eval v (R' l)⟩ : MalcevRat ha') =
        (List.ofFn fun i : Fin k ↦
          MalcevRat.powℚ (b i.succ) (MvPolynomial.eval v (E i.succ))).prod := by
      ext l; exact hR' v l
    rw [hF₀, hR'', MalcevRat.mul_eq]

private lemma list_ofFn_map_incl {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (φ : G₁ →* G₂) {n : ℕ} (u : Fin n → G₁) :
    (List.ofFn fun i : Fin n ↦ φ (u i)).prod = φ (List.ofFn u).prod := by
  rw [map_list_prod, List.map_ofFn]; rfl

private lemma list_ofFn_incl_pow_eq (ha : IsMalcevBasis a) (u : Fin m → ℤ) :
    (List.ofFn fun i : Fin m ↦
        MalcevRat.powℚ (MalcevRat.incl ha (a i)) (u i : ℚ)).prod =
      MalcevRat.incl ha (malcevProd a u) := by
  have hitem : ∀ i : Fin m, MalcevRat.powℚ (MalcevRat.incl ha (a i)) (u i : ℚ) =
      MalcevRat.incl ha (a i ^ u i) := fun i ↦ by rw [← MalcevRat.zpow_eq_powℚ, map_zpow]
  simp only [hitem]
  rw [list_ofFn_map_incl (MalcevRat.incl ha) (fun i ↦ a i ^ u i), ← malcevProd_def]

/-- Every element `x : MalcevRat ha` factors as the ordered product
`∏ i, powℚ (incl ha (a i)) (x.coords i)`. -/
theorem MalcevRat.prod_powℚ_incl_coords (ha : IsMalcevBasis a) (x : MalcevRat ha) :
    (List.ofFn fun i : Fin m ↦ MalcevRat.powℚ (MalcevRat.incl ha (a i)) (x.coords i)).prod =
      x := by
  obtain ⟨R, hR⟩ := list_ofFn_eval_poly ha m (fun i ↦ MalcevRat.incl ha (a i)) MvPolynomial.X
  ext j
  have hpoly := mvPolynomial_eval_eq_of_eval_int_eq (P := R j) (Q := MvPolynomial.X j)
    (fun u ↦ by
      simp only [hR (fun i ↦ (u i : ℚ)) j, MvPolynomial.eval_X,
        list_ofFn_incl_pow_eq ha u, MalcevRat.incl_apply_coords, ha.coords_malcevProd])
    x.coords
  simpa [hR x.coords j] using hpoly

/-- The image of `MalcevRat.incl ha` has isolator equal to `⊤` in `MalcevRat ha`. -/
theorem MalcevRat.isolator_range_incl_eq_top (ha : IsMalcevBasis a) :
    (MalcevRat.incl ha).range.isolator = ⊤ := by
  rw [eq_top_iff]; intro x _; rw [← MalcevRat.prod_powℚ_incl_coords ha x]
  refine Subgroup.list_prod_mem _ fun y hy ↦ ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
  rw [Subgroup.mem_isolator_iff]
  intro K hHK hKsat
  let q := x.coords i
  have hpow : MalcevRat.powℚ (MalcevRat.incl ha (a i)) q ^ q.den ∈ K := by
    refine hHK ⟨a i ^ q.num, ?_⟩
    rw [MalcevRat.npow_eq_powℚ, MalcevRat.powℚ_mul, Rat.mul_den_eq_num,
      ← MalcevRat.zpow_eq_powℚ, ← map_zpow]
  exact (Submonoid.powSaturated_iff_npow.mp hKsat q.den _ hpow).resolve_left q.pos.ne'

/-- Canonical extension of a group homomorphism `f : G₁ →* G₂` to rational Mal'cev completions
`MalcevRat ha₁ →* MalcevRat ha₂`. -/
noncomputable def MalcevRat.liftHom {G₁ G₂ : Type*} [Group G₁] [Group G₂] {m₁ m₂ : ℕ}
    {a₁ : Fin m₁ → G₁} {a₂ : Fin m₂ → G₂} (ha₁ : IsMalcevBasis a₁) (ha₂ : IsMalcevBasis a₂)
    (f : G₁ →* G₂) : MalcevRat ha₁ →* MalcevRat ha₂ where
  toFun x := (List.ofFn fun i : Fin m₁ ↦
    MalcevRat.powℚ (MalcevRat.incl ha₂ (f (a₁ i))) (x.coords i)).prod
  map_one' := by
    have hone : (List.ofFn fun i : Fin m₁ ↦
        MalcevRat.powℚ (MalcevRat.incl ha₂ (f (a₁ i))) ((1 : MalcevRat ha₁).coords i)).prod =
        (List.ofFn fun _ : Fin m₁ ↦ (1 : MalcevRat ha₂)).prod := by
      congr 1; ext i; simp
    rw [hone]
    exact Subgroup.list_prod_mem (⊥ : Subgroup (MalcevRat ha₂)) fun z hz ↦ by
      obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hz; rfl
  map_mul' x y := by
    obtain ⟨R₁, hR₁⟩ := list_ofFn_eval_poly ha₂ m₁
      (fun i ↦ MalcevRat.incl ha₂ (f (a₁ i)))
      (fun i : Fin m₁ ↦ MvPolynomial.X (Sum.inl i : Fin m₁ ⊕ Fin m₁))
    obtain ⟨R₂, hR₂⟩ := list_ofFn_eval_poly ha₂ m₁
      (fun i ↦ MalcevRat.incl ha₂ (f (a₁ i)))
      (fun i : Fin m₁ ↦ MvPolynomial.X (Sum.inr i : Fin m₁ ⊕ Fin m₁))
    obtain ⟨R₁₂, hR₁₂⟩ := list_ofFn_eval_poly ha₂ m₁
      (fun i ↦ MalcevRat.incl ha₂ (f (a₁ i))) (mulPoly ha₁)
    ext j
    have hint : ∀ (u : Fin m₁ ⊕ Fin m₁ → ℤ) (i : Fin m₁),
        MalcevRat.powℚ (MalcevRat.incl ha₂ (f (a₁ i)))
          (MvPolynomial.eval (fun s ↦ (u s : ℚ)) (mulPoly ha₁ i)) =
        MalcevRat.incl ha₂
          (f (a₁ i ^ ha₁.coords (malcevProd a₁ (fun l ↦ u (Sum.inl l)) *
            malcevProd a₁ (fun l ↦ u (Sum.inr l))) i)) := fun u i ↦ by
      have hsum : (fun s : Fin m₁ ⊕ Fin m₁ ↦ (u s : ℚ)) =
          Sum.elim (fun l ↦ (u (Sum.inl l) : ℚ)) (fun l ↦ (u (Sum.inr l) : ℚ)) := by
        ext (l | l) <;> rfl
      rw [hsum, ← mulPoly_spec ha₁ (fun l ↦ u (Sum.inl l)) (fun l ↦ u (Sum.inr l)) i,
        ← MalcevRat.zpow_eq_powℚ, map_zpow, map_zpow]
    have hpoly := mvPolynomial_eval_eq_of_eval_int_eq (P := R₁₂ j) (Q := mulPolyComp ha₂ R₁ R₂ j)
      (fun u ↦ by
        let g₁ := malcevProd a₁ (fun l ↦ u (Sum.inl l))
        let g₂ := malcevProd a₁ (fun l ↦ u (Sum.inr l))
        have hLHS : (List.ofFn fun i : Fin m₁ ↦
            MalcevRat.powℚ (MalcevRat.incl ha₂ (f (a₁ i)))
              (MvPolynomial.eval (fun s ↦ (u s : ℚ)) (mulPoly ha₁ i))).prod =
            MalcevRat.incl ha₂ (f (g₁ * g₂)) := by
          simp only [hint]
          rw [list_ofFn_map_incl (MalcevRat.incl ha₂), list_ofFn_map_incl f,
            ← malcevProd_def, ha₁.malcevProd_coords]
        have hL₁ : (List.ofFn fun i : Fin m₁ ↦
            MalcevRat.powℚ (MalcevRat.incl ha₂ (f (a₁ i)))
              (MvPolynomial.eval (fun s ↦ (u s : ℚ)) (MvPolynomial.X (Sum.inl i)))).prod =
            MalcevRat.incl ha₂ (f g₁) := by
          have hitem : ∀ i : Fin m₁,
              MalcevRat.powℚ (MalcevRat.incl ha₂ (f (a₁ i))) (u (Sum.inl i) : ℚ) =
                MalcevRat.incl ha₂ (f (a₁ i ^ u (Sum.inl i))) := fun i ↦ by
            rw [← MalcevRat.zpow_eq_powℚ, map_zpow, map_zpow]
          simp only [MvPolynomial.eval_X, hitem]
          rw [list_ofFn_map_incl (MalcevRat.incl ha₂), list_ofFn_map_incl f, ← malcevProd_def]
        have hL₂ : (List.ofFn fun i : Fin m₁ ↦
            MalcevRat.powℚ (MalcevRat.incl ha₂ (f (a₁ i)))
              (MvPolynomial.eval (fun s ↦ (u s : ℚ)) (MvPolynomial.X (Sum.inr i)))).prod =
            MalcevRat.incl ha₂ (f g₂) := by
          have hitem : ∀ i : Fin m₁,
              MalcevRat.powℚ (MalcevRat.incl ha₂ (f (a₁ i))) (u (Sum.inr i) : ℚ) =
                MalcevRat.incl ha₂ (f (a₁ i ^ u (Sum.inr i))) := fun i ↦ by
            rw [← MalcevRat.zpow_eq_powℚ, map_zpow, map_zpow]
          simp only [MvPolynomial.eval_X, hitem]
          rw [list_ofFn_map_incl (MalcevRat.incl ha₂), list_ofFn_map_incl f, ← malcevProd_def]
        rw [hR₁₂ (fun s ↦ (u s : ℚ)) j, hLHS, eval_mulPolyComp]
        have h1 : (⟨fun l ↦ MvPolynomial.eval (fun s ↦ (u s : ℚ)) (R₁ l)⟩ : MalcevRat ha₂) =
            MalcevRat.incl ha₂ (f g₁) := by
          ext l; exact (hR₁ (fun s ↦ (u s : ℚ)) l).trans (congrArg (fun z ↦ z.coords l) hL₁)
        have h2 : (⟨fun l ↦ MvPolynomial.eval (fun s ↦ (u s : ℚ)) (R₂ l)⟩ : MalcevRat ha₂) =
            MalcevRat.incl ha₂ (f g₂) := by
          ext l; exact (hR₂ (fun s ↦ (u s : ℚ)) l).trans (congrArg (fun z ↦ z.coords l) hL₂)
        rw [h1, h2, MalcevRat.mul_eq, ← map_mul, ← map_mul])
      (Sum.elim x.coords y.coords)
    rw [hR₁₂ (Sum.elim x.coords y.coords) j, eval_mulPolyComp] at hpoly
    have hx' : (⟨fun l ↦ MvPolynomial.eval (Sum.elim x.coords y.coords) (R₁ l)⟩ : MalcevRat ha₂) =
        (List.ofFn fun i : Fin m₁ ↦
          MalcevRat.powℚ (MalcevRat.incl ha₂ (f (a₁ i))) (x.coords i)).prod := by
      ext l; simpa using hR₁ (Sum.elim x.coords y.coords) l
    have hy' : (⟨fun l ↦ MvPolynomial.eval (Sum.elim x.coords y.coords) (R₂ l)⟩ : MalcevRat ha₂) =
        (List.ofFn fun i : Fin m₁ ↦
          MalcevRat.powℚ (MalcevRat.incl ha₂ (f (a₁ i))) (y.coords i)).prod := by
      ext l; simpa using hR₂ (Sum.elim x.coords y.coords) l
    rw [hx', hy', MalcevRat.mul_eq] at hpoly
    change (List.ofFn fun i : Fin m₁ ↦
        MalcevRat.powℚ (MalcevRat.incl ha₂ (f (a₁ i))) ((x * y).coords i)).prod.coords j = _
    have hmul_coord : ∀ i : Fin m₁,
        (x * y).coords i = MvPolynomial.eval (Sum.elim x.coords y.coords) (mulPoly ha₁ i) :=
      fun _ ↦ rfl
    simpa [hmul_coord] using hpoly

/-- Evaluation formula for `MalcevRat.liftHom`. -/
theorem MalcevRat.liftHom_apply {G₁ G₂ : Type*} [Group G₁] [Group G₂] {m₁ m₂ : ℕ}
    {a₁ : Fin m₁ → G₁} {a₂ : Fin m₂ → G₂} (ha₁ : IsMalcevBasis a₁) (ha₂ : IsMalcevBasis a₂)
    (f : G₁ →* G₂) (x : MalcevRat ha₁) :
    MalcevRat.liftHom ha₁ ha₂ f x =
      (List.ofFn fun i : Fin m₁ ↦
        MalcevRat.powℚ (MalcevRat.incl ha₂ (f (a₁ i))) (x.coords i)).prod := by
  change (List.ofFn fun i : Fin m₁ ↦
    MalcevRat.powℚ (MalcevRat.incl ha₂ (f (a₁ i))) (x.coords i)).prod = _; rfl

/-- `MalcevRat.liftHom` extends `f` along the canonical inclusions `MalcevRat.incl`. -/
@[simp]
theorem MalcevRat.liftHom_incl {G₁ G₂ : Type*} [Group G₁] [Group G₂] {m₁ m₂ : ℕ}
    {a₁ : Fin m₁ → G₁} {a₂ : Fin m₂ → G₂} (ha₁ : IsMalcevBasis a₁) (ha₂ : IsMalcevBasis a₂)
    (f : G₁ →* G₂) (g : G₁) :
    MalcevRat.liftHom ha₁ ha₂ f (MalcevRat.incl ha₁ g) = MalcevRat.incl ha₂ (f g) := by
  rw [MalcevRat.liftHom_apply]
  have hitem : ∀ i : Fin m₁,
      MalcevRat.powℚ (MalcevRat.incl ha₂ (f (a₁ i))) ((MalcevRat.incl ha₁ g).coords i) =
        MalcevRat.incl ha₂ (f (a₁ i ^ ha₁.coords g i)) := fun i ↦ by
    rw [MalcevRat.incl_apply_coords, ← MalcevRat.zpow_eq_powℚ, map_zpow, map_zpow]
  simp only [hitem]
  rw [list_ofFn_map_incl (MalcevRat.incl ha₂), list_ofFn_map_incl f, ← malcevProd_def,
    ha₁.malcevProd_coords]

/-- Composition identity `(liftHom ha₁ ha₂ f).comp (incl ha₁) = (incl ha₂).comp f`. -/
theorem MalcevRat.liftHom_comp_incl {G₁ G₂ : Type*} [Group G₁] [Group G₂] {m₁ m₂ : ℕ}
    {a₁ : Fin m₁ → G₁} {a₂ : Fin m₂ → G₂} (ha₁ : IsMalcevBasis a₁) (ha₂ : IsMalcevBasis a₂)
    (f : G₁ →* G₂) :
    (MalcevRat.liftHom ha₁ ha₂ f).comp (MalcevRat.incl ha₁) = (MalcevRat.incl ha₂).comp f :=
  MonoidHom.ext (MalcevRat.liftHom_incl ha₁ ha₂ f)

private lemma MalcevRat.pow_injective {ha : IsMalcevBasis a} {n : ℕ} (hn : 0 < n) :
    Function.Injective (fun x : MalcevRat ha ↦ x ^ n) := by
  intro x y hxy
  change x ^ n = y ^ n at hxy
  have h := congrArg (fun z ↦ MalcevRat.powℚ z (1 / (n : ℚ))) hxy
  rw [MalcevRat.npow_eq_powℚ, MalcevRat.npow_eq_powℚ, MalcevRat.powℚ_mul, MalcevRat.powℚ_mul,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr hn.ne'), MalcevRat.powℚ_one,
    MalcevRat.powℚ_one] at h
  exact h

/-- Two homomorphisms from `MalcevRat ha₁` into a group `H` with unique positive integer roots
that agree on `MalcevRat.incl ha₁` are equal everywhere. -/
theorem MalcevRat.eq_of_comp_incl_eq {G₁ H : Type*} [Group G₁] [Group H]
    {m₁ : ℕ} {a₁ : Fin m₁ → G₁} (ha₁ : IsMalcevBasis a₁) {φ₁ φ₂ : MalcevRat ha₁ →* H}
    (hpow : ∀ {n : ℕ}, 0 < n → Function.Injective (fun y : H ↦ y ^ n))
    (h : φ₁.comp (MalcevRat.incl ha₁) = φ₂.comp (MalcevRat.incl ha₁)) : φ₁ = φ₂ := by
  let E : Subgroup (MalcevRat ha₁) := MonoidHom.eqLocus φ₁ φ₂
  have hle : (MalcevRat.incl ha₁).range ≤ E := by
    rintro _ ⟨g, rfl⟩; exact congrArg (fun ψ : G₁ →* H ↦ ψ g) h
  have hsat : E.toSubmonoid.PowSaturated := by
    rw [Submonoid.powSaturated_iff_npow]
    intro n x hxn
    by_cases hn : n = 0
    · exact Or.inl hn
    · right
      change φ₁ (x ^ n) = φ₂ (x ^ n) at hxn
      rw [map_pow, map_pow] at hxn
      exact hpow (Nat.pos_of_ne_zero hn) hxn
  have htop : ⊤ ≤ E := by
    rw [← MalcevRat.isolator_range_incl_eq_top ha₁]; exact Subgroup.isolator_le hle hsat
  exact MonoidHom.ext fun x ↦ htop (Subgroup.mem_top x)

/-- Uniqueness of `MalcevRat.liftHom`: any homomorphism `φ : MalcevRat ha₁ →* MalcevRat ha₂`
extending `f` along `incl` equals `liftHom ha₁ ha₂ f`. -/
theorem MalcevRat.liftHom_eq_of_comp_incl {G₁ G₂ : Type*} [Group G₁] [Group G₂] {m₁ m₂ : ℕ}
    {a₁ : Fin m₁ → G₁} {a₂ : Fin m₂ → G₂} (ha₁ : IsMalcevBasis a₁) (ha₂ : IsMalcevBasis a₂)
    (f : G₁ →* G₂) {φ : MalcevRat ha₁ →* MalcevRat ha₂}
    (h : φ.comp (MalcevRat.incl ha₁) = (MalcevRat.incl ha₂).comp f) :
    φ = MalcevRat.liftHom ha₁ ha₂ f :=
  MalcevRat.eq_of_comp_incl_eq ha₁ (fun hn ↦ MalcevRat.pow_injective hn)
    (h.trans (MalcevRat.liftHom_comp_incl ha₁ ha₂ f).symm)

/-- Identity functoriality: `MalcevRat.liftHom ha ha (MonoidHom.id G) = MonoidHom.id _`. -/
@[simp]
theorem MalcevRat.liftHom_id (ha : IsMalcevBasis a) :
    MalcevRat.liftHom ha ha (MonoidHom.id G) = MonoidHom.id (MalcevRat ha) :=
  (MalcevRat.liftHom_eq_of_comp_incl ha ha (MonoidHom.id G) rfl).symm

/-- Composition functoriality for `MalcevRat.liftHom`. -/
theorem MalcevRat.liftHom_comp {G₁ G₂ G₃ : Type*} [Group G₁] [Group G₂] [Group G₃]
    {m₁ m₂ m₃ : ℕ} {a₁ : Fin m₁ → G₁} {a₂ : Fin m₂ → G₂} {a₃ : Fin m₃ → G₃}
    (ha₁ : IsMalcevBasis a₁) (ha₂ : IsMalcevBasis a₂) (ha₃ : IsMalcevBasis a₃)
    (f : G₁ →* G₂) (g : G₂ →* G₃) :
    (MalcevRat.liftHom ha₂ ha₃ g).comp (MalcevRat.liftHom ha₁ ha₂ f) =
      MalcevRat.liftHom ha₁ ha₃ (g.comp f) := by
  refine MalcevRat.liftHom_eq_of_comp_incl ha₁ ha₃ (g.comp f) ?_
  rw [MonoidHom.comp_assoc, MalcevRat.liftHom_comp_incl, ← MonoidHom.comp_assoc,
    MalcevRat.liftHom_comp_incl, MonoidHom.comp_assoc]

private lemma list_ofFn_prod_eq_mul_of_lt_one {M : Type*} [Monoid M] :
    ∀ {k : ℕ} (f : Fin k → M) (i : Fin k),
      (∀ l : Fin k, l.val < i.val → f l = 1) →
      (List.ofFn f).prod =
        f i * (List.ofFn fun l : Fin k ↦ if i.val < l.val then f l else 1).prod
  | 0, _, i, _ => Fin.elim0 i
  | k + 1, f, i, h => by
    induction i using Fin.cases with
    | zero =>
      simp only [List.ofFn_succ, List.prod_cons, Fin.val_zero, lt_self_iff_false, ↓reduceIte,
        one_mul, Fin.val_succ, Nat.zero_lt_succ]
    | succ i' =>
      have h0 : f 0 = 1 := h 0 (Nat.zero_lt_succ _)
      rw [List.ofFn_succ, List.prod_cons, h0, one_mul,
        list_ofFn_prod_eq_mul_of_lt_one (fun l : Fin k ↦ f l.succ) i'
          (fun l hl ↦ h l.succ (Nat.succ_lt_succ hl)),
        List.ofFn_succ, List.prod_cons]
      simp [Fin.val_succ]

private lemma exists_pow_mem_range_incl (ha : IsMalcevBasis a) (x : MalcevRat ha) :
    ∃ n : ℕ, 0 < n ∧ ∃ g : G, MalcevRat.incl ha g = x ^ n := by
  have hstep : ∀ j : ℕ, (hj : j ≤ m) →
      ∃ n : ℕ, 0 < n ∧ ∃ g : G,
        (MalcevRat.incl ha g)⁻¹ * x ^ n ∈
          ratTrailingSubgroup ha ⟨j, Nat.lt_succ_of_le hj⟩ := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨1, Nat.one_pos, 1, fun l hl ↦ absurd hl (Nat.not_lt_zero _)⟩
    | succ j ih =>
      intro hj
      obtain ⟨n, hn, g, hr⟩ := ih (Nat.le_of_succ_le hj)
      let i : Fin m := ⟨j, hj⟩
      let r : MalcevRat ha := (MalcevRat.incl ha g)⁻¹ * x ^ n
      have hxr : x ^ n = MalcevRat.incl ha g * r := eq_mul_of_inv_mul_eq rfl
      let q : ℚ := r.coords i
      let u : MalcevRat ha := MalcevRat.powℚ (MalcevRat.incl ha (a i)) q
      have hu_inv_r : u⁻¹ * r ∈ ratTrailingSubgroup ha i.succ := by
        have hrfact : r = u * (List.ofFn fun l : Fin m ↦
            if i.val < l.val then MalcevRat.powℚ (MalcevRat.incl ha (a l)) (r.coords l)
            else 1).prod :=
          (MalcevRat.prod_powℚ_incl_coords ha r).symm.trans
            (list_ofFn_prod_eq_mul_of_lt_one
              (fun l : Fin m ↦ MalcevRat.powℚ (MalcevRat.incl ha (a l)) (r.coords l)) i
              fun l hl ↦ by rw [hr l hl, MalcevRat.powℚ_zero])
        have htail : (List.ofFn fun l : Fin m ↦
            if i.val < l.val then MalcevRat.powℚ (MalcevRat.incl ha (a l)) (r.coords l)
            else 1).prod ∈ ratTrailingSubgroup ha i.succ := by
          refine Subgroup.list_prod_mem _ fun y hy ↦ ?_
          obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hy
          split_ifs with hl
          · refine powℚ_coords_lt_zero ha i.succ (fun t ht ↦ ?_) (r.coords l)
            rw [MalcevRat.incl_apply_coords]
            have hmem : a l ∈ malcevSubgroup a i.succ := a_mem_malcevSubgroup a hl
            rw [(ha.mem_malcevSubgroup_iff_forall_lt_coords_eq_zero i.succ _).mp hmem t ht]
            simp
          · exact one_mem _
        exact (inv_mul_eq_iff_eq_mul.mpr hrfact).symm ▸ htail
      have : (ratTrailingSubgroup ha i.succ).Normal := ratTrailingSubgroup_normal ha i
      let π := QuotientGroup.mk' (ratTrailingSubgroup ha i.succ)
      have hcomm_π : Commute (π (MalcevRat.incl ha g)) (π r) := by
        have h1 : π (MalcevRat.incl ha g * r * (MalcevRat.incl ha g)⁻¹ * r⁻¹) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr (comm_coords_lt_zero ha i (MalcevRat.incl ha g) hr)
        simp only [map_mul, map_inv] at h1
        exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h1)
      have hπr : π r = π u := (QuotientGroup.eq.mpr hu_inv_r).symm
      have hud : u ^ q.den = MalcevRat.incl ha (a i ^ q.num) := by
        dsimp only [u]
        rw [MalcevRat.npow_eq_powℚ, MalcevRat.powℚ_mul, Rat.mul_den_eq_num,
          ← MalcevRat.zpow_eq_powℚ, ← map_zpow]
      have hπeq : π (MalcevRat.incl ha (g ^ q.den * a i ^ q.num)) = π (x ^ (n * q.den)) := by
        calc π (MalcevRat.incl ha (g ^ q.den * a i ^ q.num))
            = π (MalcevRat.incl ha g) ^ q.den * π u ^ q.den := by
              rw [map_mul, map_mul, map_pow, map_pow, ← hud, map_pow]
          _ = π (MalcevRat.incl ha g) ^ q.den * π r ^ q.den := by rw [hπr]
          _ = (π (MalcevRat.incl ha g) * π r) ^ q.den := (hcomm_π.mul_pow q.den).symm
          _ = π (x ^ (n * q.den)) := by rw [← map_mul, ← hxr, ← map_pow, ← pow_mul]
      exact ⟨n * q.den, Nat.mul_pos hn q.pos, g ^ q.den * a i ^ q.num,
        QuotientGroup.eq.mp hπeq⟩
  obtain ⟨n, hn, g, hbot⟩ := hstep m le_rfl
  refine ⟨n, hn, g, ?_⟩
  have h1 : (MalcevRat.incl ha g)⁻¹ * x ^ n = 1 := by
    ext l; exact hbot l l.isLt
  exact inv_mul_eq_one.mp h1

/-- Injectivity of `f : G₁ →* G₂` implies injectivity of `MalcevRat.liftHom ha₁ ha₂ f`. -/
theorem MalcevRat.liftHom_injective {G₁ G₂ : Type*} [Group G₁] [Group G₂] {m₁ m₂ : ℕ}
    {a₁ : Fin m₁ → G₁} {a₂ : Fin m₂ → G₂} (ha₁ : IsMalcevBasis a₁) (ha₂ : IsMalcevBasis a₂)
    {f : G₁ →* G₂} (hf : Function.Injective f) :
    Function.Injective (MalcevRat.liftHom ha₁ ha₂ f) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro x hx
  obtain ⟨n, hn, g, hgn⟩ := exists_pow_mem_range_incl ha₁ x
  have hincl : MalcevRat.incl ha₂ (f g) = 1 := by
    rw [← MalcevRat.liftHom_incl ha₁ ha₂ f g, hgn, map_pow, MonoidHom.mem_ker.mp hx, one_pow]
  have hfg1 : f g = 1 :=
    (MalcevRat.incl_injective ha₂).eq_iff.mp (hincl.trans (map_one (MalcevRat.incl ha₂)).symm)
  have hg1 : g = 1 := hf (hfg1.trans (map_one f).symm)
  have hxn1 : x ^ n = 1 := by rw [← hgn, hg1, map_one]
  exact (Group.isMulTorsionFree_iff_pow_eq_one.mp (instIsMulTorsionFreeMalcevRat ha₁)) n hn x hxn1

/-- `MalcevRat.liftHom` commutes with rational powering `MalcevRat.powℚ`. -/
theorem MalcevRat.liftHom_powℚ {G₁ G₂ : Type*} [Group G₁] [Group G₂] {m₁ m₂ : ℕ}
    {a₁ : Fin m₁ → G₁} {a₂ : Fin m₂ → G₂} (ha₁ : IsMalcevBasis a₁) (ha₂ : IsMalcevBasis a₂)
    (f : G₁ →* G₂) (x : MalcevRat ha₁) (q : ℚ) :
    MalcevRat.liftHom ha₁ ha₂ f (MalcevRat.powℚ x q) =
      MalcevRat.powℚ (MalcevRat.liftHom ha₁ ha₂ f x) q := by
  apply MalcevRat.pow_injective q.pos
  change (MalcevRat.liftHom ha₁ ha₂ f (MalcevRat.powℚ x q)) ^ q.den =
    (MalcevRat.powℚ (MalcevRat.liftHom ha₁ ha₂ f x) q) ^ q.den
  rw [← map_pow, MalcevRat.npow_eq_powℚ, MalcevRat.npow_eq_powℚ,
    MalcevRat.powℚ_mul, MalcevRat.powℚ_mul, Rat.mul_den_eq_num,
    ← MalcevRat.zpow_eq_powℚ, ← MalcevRat.zpow_eq_powℚ, map_zpow]

end InclAndLift

end MalcevRat


/-! ### 3. Concrete Non-Degenerate and Negative Witnesses -/

section Witnesses

/-- Negative divisibility witness: `TauCeti.HeisenbergGroup ℤ` is not divisible. -/
theorem not_isDivisible_heisenberg_int : ¬ IsDivisible (TauCeti.HeisenbergGroup ℤ) := by
  intro h
  obtain ⟨g, hg⟩ := h.exists_pow_eq ⟨1, 0, 0⟩ 2 Nat.two_pos
  have hx : 2 * g.x = 1 := by
    have hgx := congrArg TauCeti.HeisenbergGroup.x hg
    simp only [sq, TauCeti.HeisenbergGroup.mul_x] at hgx; linarith
  omega


/-- Non-degenerate non-abelian witness via `MalcevRat`: `MalcevRat` on the standard
3-element Mal'cev basis of `TauCeti.HeisenbergGroup ℤ` is nontrivial, non-commutative,
nilpotent of class `2`, divisible, torsion-free, and embeds `TauCeti.HeisenbergGroup ℤ` with
full isolator. -/
theorem malcevRat_heisenberg_int_witness :
    let R := MalcevRat TauCeti.HeisenbergGroup.isMalcevBasis_int
    Nontrivial R ∧ IsNilpotent R ∧ IsDivisible R ∧ IsMulTorsionFree R ∧
      ¬ IsMulCommutative R ∧
      Function.Injective (MalcevRat.incl TauCeti.HeisenbergGroup.isMalcevBasis_int) ∧
      (MalcevRat.incl TauCeti.HeisenbergGroup.isMalcevBasis_int).range.isolator = ⊤ := by
  intro R
  refine ⟨?_, inferInstance, inferInstance, inferInstance, ?_,
    MalcevRat.incl_injective _, MalcevRat.isolator_range_incl_eq_top _⟩
  · exact ⟨1, MalcevRat.incl _ ⟨1, 0, 0⟩, fun h ↦ by
      have h' : MalcevRat.incl TauCeti.HeisenbergGroup.isMalcevBasis_int 1 =
          MalcevRat.incl TauCeti.HeisenbergGroup.isMalcevBasis_int ⟨1, 0, 0⟩ := (map_one _).trans h
      have h1 : (1 : TauCeti.HeisenbergGroup ℤ) = ⟨1, 0, 0⟩ := MalcevRat.incl_injective _ h'
      have h01 : (0 : ℤ) = 1 := congrArg TauCeti.HeisenbergGroup.x h1
      omega⟩
  · intro hcomm
    have hxy := hcomm.is_comm.comm
      (MalcevRat.incl TauCeti.HeisenbergGroup.isMalcevBasis_int ⟨1, 0, 0⟩)
      (MalcevRat.incl TauCeti.HeisenbergGroup.isMalcevBasis_int ⟨0, 1, 0⟩)
    rw [← map_mul, ← map_mul] at hxy
    have hz := congrArg TauCeti.HeisenbergGroup.z (MalcevRat.incl_injective _ hxy)
    simp [TauCeti.HeisenbergGroup.mul_z] at hz


end Witnesses

end Group
