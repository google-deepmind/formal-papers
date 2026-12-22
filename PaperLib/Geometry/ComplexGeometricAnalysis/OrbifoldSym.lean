module

public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldDual

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric Powers of the Cotangent Bundle `E₀(n) = (Sym^{2n} Ω¹_{ℙ²})(6n)`

This file defines the graded `ℂ[X₀, X₁, X₂]`-module `E0 n` representing
`(Sym^{2n} Ω¹_{ℙ²})(6n)` in divided-coefficient form, establishes its Euler
short exact sequence on Čech complexes, computes `χ(E0 n) = (2n + 1)³`, and
proves the elementary `O_d(n²)` upper bound on the cokernel of multiplication
by `X₂^{d - 2}` from degree `-1` into degree `d - 3`.
-/

@[expose] public section

namespace Projectivization

/-! ### Part 1: Triangular index helpers -/

/-- First exponent `a` of a triangular index `(a, b, c)` with `a + b + c = N`. -/
def triA {N : ℕ} (idx : TriIndex N) : ℕ := idx.val.1.val

/-- Second exponent `b` of a triangular index `(a, b, c)` with `a + b + c = N`. -/
def triB {N : ℕ} (idx : TriIndex N) : ℕ := idx.val.2.val

/-- Third exponent `c = N - a - b` of a triangular index `(a, b, c)`. -/
def triC {N : ℕ} (idx : TriIndex N) : ℕ := N - idx.val.1.val - idx.val.2.val

/-- Construct a `TriIndex N` from `a, b` with `a + b ≤ N`. -/
def mkTri (N a b : ℕ) (h : a + b ≤ N) : TriIndex N :=
  ⟨(⟨a, by omega⟩, ⟨b, by omega⟩), h⟩

@[simp] theorem triA_mkTri (N a b : ℕ) (h : a + b ≤ N) :
    triA (mkTri N a b h) = a := rfl

@[simp] theorem triB_mkTri (N a b : ℕ) (h : a + b ≤ N) :
    triB (mkTri N a b h) = b := rfl

@[simp] theorem triC_mkTri (N a b : ℕ) (h : a + b ≤ N) :
    triC (mkTri N a b h) = N - a - b := rfl

theorem triA_add_triB_add_triC {N : ℕ} (idx : TriIndex N) :
    triA idx + triB idx + triC idx = N := by
  have h := idx.property
  simp only [triA, triB, triC]
  omega

theorem mkTri_triA_triB {N : ℕ} (idx : TriIndex N) :
    mkTri N (triA idx) (triB idx) idx.property = idx := by
  ext <;> rfl

/-- Shift `(a, b, c) ↦ (a + 1, b, c)` from `TriIndex (N - 1)` to `TriIndex N`. -/
def triInc0 {N : ℕ} (hN : 0 < N) (idx : TriIndex (N - 1)) : TriIndex N :=
  mkTri N (triA idx + 1) (triB idx) (by have := idx.property; simp only [triA, triB]; omega)

/-- Shift `(a, b, c) ↦ (a, b + 1, c)` from `TriIndex (N - 1)` to `TriIndex N`. -/
def triInc1 {N : ℕ} (hN : 0 < N) (idx : TriIndex (N - 1)) : TriIndex N :=
  mkTri N (triA idx) (triB idx + 1) (by have := idx.property; simp only [triA, triB]; omega)

/-- Shift `(a, b, c) ↦ (a, b, c + 1)` from `TriIndex (N - 1)` to `TriIndex N`. -/
def triInc2 {N : ℕ} (hN : 0 < N) (idx : TriIndex (N - 1)) : TriIndex N :=
  mkTri N (triA idx) (triB idx) (by have := idx.property; simp only [triA, triB]; omega)

@[simp] theorem triA_triInc0 {N : ℕ} (hN : 0 < N) (idx : TriIndex (N - 1)) :
    triA (triInc0 hN idx) = triA idx + 1 := rfl

@[simp] theorem triB_triInc0 {N : ℕ} (hN : 0 < N) (idx : TriIndex (N - 1)) :
    triB (triInc0 hN idx) = triB idx := rfl

@[simp] theorem triA_triInc1 {N : ℕ} (hN : 0 < N) (idx : TriIndex (N - 1)) :
    triA (triInc1 hN idx) = triA idx := rfl

@[simp] theorem triB_triInc1 {N : ℕ} (hN : 0 < N) (idx : TriIndex (N - 1)) :
    triB (triInc1 hN idx) = triB idx + 1 := rfl

@[simp] theorem triA_triInc2 {N : ℕ} (hN : 0 < N) (idx : TriIndex (N - 1)) :
    triA (triInc2 hN idx) = triA idx := rfl

@[simp] theorem triB_triInc2 {N : ℕ} (hN : 0 < N) (idx : TriIndex (N - 1)) :
    triB (triInc2 hN idx) = triB idx := rfl

/-! ### Part 2: Ambient module, Euler morphism, and `symCotangent N` (`E0 n`) -/

/-- The ambient free graded module `S(2N)^{TriIndex N}` for degree-`N` symmetric forms. -/
noncomputable def symCotangentAmbient (N : ℕ) : GradedP2Module :=
  gradedPi fun (_ : TriIndex N) ↦ twistedPoly (2 * (N : ℤ))

/-- The target free graded module `S(2N + 1)^{TriIndex (N - 1)}` of the Euler map. -/
noncomputable def symCotangentTarget (N : ℕ) : GradedP2Module :=
  gradedPi fun (_ : TriIndex (N - 1)) ↦ twistedPoly (2 * (N : ℤ) + 1)

/-- The Euler contraction morphism `S(2N)^{TriIndex N} → S(2N + 1)^{TriIndex (N - 1)}`
in divided coefficients: `(E f)_{a,b,c} = X₀ f_{a+1,b,c} + X₁ f_{a,b+1,c} + X₂ f_{a,b,c+1}`. -/
noncomputable def symCotangentEulerHom (N : ℕ) (hN : 0 < N) :
    GradedP2Hom (symCotangentAmbient N) (symCotangentTarget N) where
  map k :=
    { toFun := fun f idx ↦
        ⟨MvPolynomial.X 0 * (f (triInc0 hN idx)).val +
          MvPolynomial.X 1 * (f (triInc1 hN idx)).val +
          MvPolynomial.X 2 * (f (triInc2 hN idx)).val, by
          have h0 := mulX_mem_homogSubmodule 0 (f (triInc0 hN idx)).property
          have h1 := mulX_mem_homogSubmodule 1 (f (triInc1 hN idx)).property
          have h2 := mulX_mem_homogSubmodule 2 (f (triInc2 hN idx)).property
          rw [show k + (2 * (N : ℤ) + 1) = (k + 2 * (N : ℤ)) + 1 by omega]
          exact Submodule.add_mem _ (Submodule.add_mem _ h0 h1) h2⟩,
      map_add' := fun f g ↦ funext fun idx ↦ Subtype.ext (by
        change MvPolynomial.X 0 * ((f _).val + (g _).val) +
          MvPolynomial.X 1 * ((f _).val + (g _).val) +
          MvPolynomial.X 2 * ((f _).val + (g _).val) =
          (MvPolynomial.X 0 * (f _).val + MvPolynomial.X 1 * (f _).val +
              MvPolynomial.X 2 * (f _).val) +
          (MvPolynomial.X 0 * (g _).val + MvPolynomial.X 1 * (g _).val +
              MvPolynomial.X 2 * (g _).val)
        ring),
      map_smul' := fun c f ↦ funext fun idx ↦ Subtype.ext (by
        change MvPolynomial.X 0 * (c • (f _).val) +
          MvPolynomial.X 1 * (c • (f _).val) +
          MvPolynomial.X 2 * (c • (f _).val) = c • _
        simp only [smul_add, mul_smul_comm]) }
  map_act i k f := funext fun idx ↦ Subtype.ext (by
    let f0 := f (triInc0 hN idx)
    let f1 := f (triInc1 hN idx)
    let f2 := f (triInc2 hN idx)
    let p : (twistedPoly (2 * (N : ℤ) + 1)).piece k :=
      ⟨MvPolynomial.X 0 * f0.val + MvPolynomial.X 1 * f1.val + MvPolynomial.X 2 * f2.val, by
        rw [show k + (2 * (N : ℤ) + 1) = (k + 2 * (N : ℤ)) + 1 by omega]
        exact Submodule.add_mem _ (Submodule.add_mem _
          (mulX_mem_homogSubmodule 0 f0.property) (mulX_mem_homogSubmodule 1 f1.property))
          (mulX_mem_homogSubmodule 2 f2.property)⟩
    have h0 : ((twistedPoly (2 * (N : ℤ))).act i k f0).val = MvPolynomial.X i * f0.val :=
      twistedPoly_act_val (2 * (N : ℤ)) i k f0
    have h1 : ((twistedPoly (2 * (N : ℤ))).act i k f1).val = MvPolynomial.X i * f1.val :=
      twistedPoly_act_val (2 * (N : ℤ)) i k f1
    have h2 : ((twistedPoly (2 * (N : ℤ))).act i k f2).val = MvPolynomial.X i * f2.val :=
      twistedPoly_act_val (2 * (N : ℤ)) i k f2
    have hp : ((twistedPoly (2 * (N : ℤ) + 1)).act i k p).val = MvPolynomial.X i * p.val :=
      twistedPoly_act_val (2 * (N : ℤ) + 1) i k p
    change MvPolynomial.X 0 * ((twistedPoly (2 * (N : ℤ))).act i k f0).val +
      MvPolynomial.X 1 * ((twistedPoly (2 * (N : ℤ))).act i k f1).val +
      MvPolynomial.X 2 * ((twistedPoly (2 * (N : ℤ))).act i k f2).val =
      ((twistedPoly (2 * (N : ℤ) + 1)).act i k p).val
    rw [h0, h1, h2, hp]
    change MvPolynomial.X 0 * (MvPolynomial.X i * f0.val) +
      MvPolynomial.X 1 * (MvPolynomial.X i * f1.val) +
      MvPolynomial.X 2 * (MvPolynomial.X i * f2.val) =
      MvPolynomial.X i * (MvPolynomial.X 0 * f0.val + MvPolynomial.X 1 * f1.val +
        MvPolynomial.X 2 * f2.val)
    ring)

@[simp] theorem symCotangentEulerHom_apply_val (N : ℕ) (hN : 0 < N) (k : ℤ)
    (f : (symCotangentAmbient N).piece k) (idx : TriIndex (N - 1)) :
    ((symCotangentEulerHom N hN).map k f idx).val =
      MvPolynomial.X 0 * (f (triInc0 hN idx)).val +
      MvPolynomial.X 1 * (f (triInc1 hN idx)).val +
      MvPolynomial.X 2 * (f (triInc2 hN idx)).val := rfl

/-- The submodule `symCotangentSubmodule N ⊆ symCotangentAmbient N` cut out by Euler relations. -/
noncomputable def symCotangentSubmodule (N : ℕ) : GradedP2Submodule (symCotangentAmbient N) where
  sub k :=
    { carrier := { f | ∀ (a b c : ℕ) (h : a + b + c + 1 = N),
        MvPolynomial.X 0 * (f (mkTri N (a + 1) b (by omega))).val +
        MvPolynomial.X 1 * (f (mkTri N a (b + 1) (by omega))).val +
        MvPolynomial.X 2 * (f (mkTri N a b (by omega))).val = 0 },
      zero_mem' := fun _ _ _ _ ↦ by
        change MvPolynomial.X 0 * 0 + MvPolynomial.X 1 * 0 + MvPolynomial.X 2 * 0 = 0
        ring,
      add_mem' := fun hf hg a b c h ↦ by
        have h1 := hf a b c h
        have h2 := hg a b c h
        change MvPolynomial.X 0 * ((_ : HomogPoly _).val + (_ : HomogPoly _).val) +
          MvPolynomial.X 1 * ((_ : HomogPoly _).val + (_ : HomogPoly _).val) +
          MvPolynomial.X 2 * ((_ : HomogPoly _).val + (_ : HomogPoly _).val) = 0
        linear_combination h1 + h2,
      smul_mem' := fun c f hf a b d h ↦ by
        have h1 := hf a b d h
        change MvPolynomial.X 0 * (c • (_ : HomogPoly _).val) +
          MvPolynomial.X 1 * (c • (_ : HomogPoly _).val) +
          MvPolynomial.X 2 * (c • (_ : HomogPoly _).val) = 0
        rw [mul_smul_comm, mul_smul_comm, mul_smul_comm, ← smul_add, ← smul_add, h1, smul_zero] }
  act_mem i k f hf a b c h := by
    have h1 := hf a b c h
    change MvPolynomial.X 0 *
        ((twistedPoly (2 * (N : ℤ))).act i k (f (mkTri N (a + 1) b (by omega)))).val +
      MvPolynomial.X 1 *
        ((twistedPoly (2 * (N : ℤ))).act i k (f (mkTri N a (b + 1) (by omega)))).val +
      MvPolynomial.X 2 *
        ((twistedPoly (2 * (N : ℤ))).act i k (f (mkTri N a b (by omega)))).val = 0
    rw [twistedPoly_act_val, twistedPoly_act_val, twistedPoly_act_val]
    linear_combination MvPolynomial.X i * h1

/-- The graded `ℂ[X₀, X₁, X₂]`-module `symCotangent N` representing `(Sym^N Ω¹_{ℙ²})(3N)`. -/
noncomputable def symCotangent (N : ℕ) : GradedP2Module := (symCotangentSubmodule N).toModule

theorem symCotangent_euler (N : ℕ) (k : ℤ) (f : (symCotangent N).piece k) (a b c : ℕ)
    (h : a + b + c + 1 = N) :
    MvPolynomial.X 0 * (f.val (mkTri N (a + 1) b (by omega))).val +
    MvPolynomial.X 1 * (f.val (mkTri N a (b + 1) (by omega))).val +
    MvPolynomial.X 2 * (f.val (mkTri N a b (by omega))).val = 0 :=
  f.property a b c h

theorem symCotangent_act_val (N : ℕ) (i : Fin 3) (k : ℤ) (f : (symCotangent N).piece k)
    (idx : TriIndex N) :
    (((symCotangent N).act i k f).val idx).val = MvPolynomial.X i * (f.val idx).val :=
  twistedPoly_act_val (2 * (N : ℤ)) i k (f.val idx)

theorem symCotangent_castPiece_val (N : ℕ) {a b : ℤ} (h : a = b) (f : (symCotangent N).piece a)
    (idx : TriIndex N) :
    (((symCotangent N).castPiece h f).val idx).val = (f.val idx).val := by
  subst h; rfl

theorem symCotangent_actPow_val (N : ℕ) (i : Fin 3) (m : ℕ) (k : ℤ) (f : (symCotangent N).piece k)
    (idx : TriIndex N) :
    (((symCotangent N).actPow i m k f).val idx).val = MvPolynomial.X i ^ m * (f.val idx).val := by
  induction m with
  | zero =>
    rw [GradedP2Module.actPow_zero, symCotangent_castPiece_val, pow_zero, one_mul]
  | succ m ih =>
    rw [GradedP2Module.actPow_succ, symCotangent_castPiece_val, symCotangent_act_val, ih,
      pow_succ']
    ring

theorem symCotangent_actMonom_val (N : ℕ) (a b c : ℕ) (k : ℤ) (f : (symCotangent N).piece k)
    (idx : TriIndex N) :
    (((symCotangent N).actMonom a b c k f).val idx).val =
      MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c * (f.val idx).val := by
  rw [GradedP2Module.actMonom_apply, symCotangent_castPiece_val, symCotangent_actPow_val,
    symCotangent_actPow_val, symCotangent_actPow_val]
  ring

theorem symCotangent_actHomog_val (N : ℕ) {d : ℕ} {P : MvPolynomial (Fin 3) ℂ}
    (hP : P.IsHomogeneous d) (k : ℤ) (f : (symCotangent N).piece k) (idx : TriIndex N) :
    (((symCotangent N).actHomog d P k f).val idx).val = P * (f.val idx).val := by
  have hS : ∀ (S : Finset (Fin 3 →₀ ℕ)), (∀ e ∈ S, e 0 + e 1 + e 2 = d) →
      (((symCotangent N).actHomog d (∑ e ∈ S, MvPolynomial.monomial e
          (P.coeff e)) k f).val idx).val =
        (∑ e ∈ S, MvPolynomial.monomial e (P.coeff e)) * (f.val idx).val := by
    intro S hdeg
    classical
    induction S using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty, zero_mul]
      have h0 : (symCotangent N).actHomog d 0 k f = 0 := by
        rw [show (0 : MvPolynomial (Fin 3) ℂ) = (0 : ℂ) • 0 by simp,
          GradedP2Module.actHomog_smul, zero_smul]
      rw [h0]; rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hact_add : (symCotangent N).actHomog d
          (MvPolynomial.monomial a (P.coeff a) +
            ∑ e ∈ s, MvPolynomial.monomial e (P.coeff e)) k f =
          (symCotangent N).actHomog d (MvPolynomial.monomial a (P.coeff a)) k f +
          (symCotangent N).actHomog d (∑ e ∈ s, MvPolynomial.monomial e (P.coeff e)) k f :=
        GradedP2Module.actHomog_add (symCotangent N) d _ _ k f
      rw [hact_add]
      have hadd :
          (((symCotangent N).actHomog d (MvPolynomial.monomial a (P.coeff a)) k f +
            (symCotangent N).actHomog d (∑ e ∈ s, MvPolynomial.monomial e (P.coeff e)) k f).val
              idx).val =
          (((symCotangent N).actHomog d (MvPolynomial.monomial a (P.coeff a)) k f).val idx).val +
          (((symCotangent N).actHomog d
            (∑ e ∈ s, MvPolynomial.monomial e (P.coeff e)) k f).val idx).val := rfl
      rw [hadd, ih (fun e he ↦ hdeg e (Finset.mem_insert_of_mem he)),
        GradedP2Module.actHomog_monomial (symCotangent N) d a (P.coeff a)
          (hdeg a (Finset.mem_insert_self a s)) k f]
      have hdeg_a : k + ((a 0 + a 1 + a 2 : ℕ) : ℤ) = k + (d : ℤ) := by
        have := hdeg a (Finset.mem_insert_self a s)
        omega
      have hsm :
          ((P.coeff a • (symCotangent N).castPiece hdeg_a
            ((symCotangent N).actMonom (a 0) (a 1) (a 2) k f)).val idx).val =
          P.coeff a • (((symCotangent N).castPiece hdeg_a
            ((symCotangent N).actMonom (a 0) (a 1) (a 2) k f)).val idx).val := rfl
      rw [hsm, symCotangent_castPiece_val, symCotangent_actMonom_val, MvPolynomial.monomial_eq,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three,
        MvPolynomial.C_mul', add_mul, smul_mul_assoc]
  have hdegP : ∀ e ∈ P.support, e 0 + e 1 + e 2 = d := by
    intro e he
    have := mem_homogSubmodule_iff_isHomogeneous.mpr hP e he
    omega
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  exact hS P.support hdegP

instance symCotangent_piece_finiteDimensional (N : ℕ) (k : ℤ) :
    FiniteDimensional ℂ ((symCotangent N).piece k) := by
  let incl : (symCotangent N).piece k →ₗ[ℂ] (TriIndex N → HomogPoly (k + 2 * (N : ℤ))) :=
    { toFun := fun x ↦ x.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact FiniteDimensional.of_injective incl (fun _ _ h ↦ Subtype.ext h)

/-- The ambient free graded module `S(4n)^{TriIndex (2n)}`. -/
noncomputable abbrev symAmbient (n : ℕ) : GradedP2Module := symCotangentAmbient (2 * n)

/-- The target free graded module `S(4n + 1)^{TriIndex (2n - 1)}` of the Euler map. -/
noncomputable abbrev eulerTarget (n : ℕ) : GradedP2Module := symCotangentTarget (2 * n)

/-- The Euler contraction morphism `S(4n)^{TriIndex (2n)} → S(4n + 1)^{TriIndex (2n - 1)}`. -/
noncomputable abbrev eulerHom (n : ℕ) (hn : 0 < n) :
    GradedP2Hom (symAmbient n) (eulerTarget n) :=
  symCotangentEulerHom (2 * n) (by omega)

@[simp] theorem eulerHom_apply_val (n : ℕ) (hn : 0 < n) (k : ℤ)
    (f : (symAmbient n).piece k) (idx : TriIndex (2 * n - 1)) :
    ((eulerHom n hn).map k f idx).val =
      MvPolynomial.X 0 * (f (triInc0 (by omega) idx)).val +
      MvPolynomial.X 1 * (f (triInc1 (by omega) idx)).val +
      MvPolynomial.X 2 * (f (triInc2 (by omega) idx)).val := rfl

/-- The submodule `E0Submodule n ⊆ symAmbient n` cut out by the Euler relations. -/
noncomputable abbrev E0Submodule (n : ℕ) : GradedP2Submodule (symAmbient n) :=
  symCotangentSubmodule (2 * n)

/-- The graded `ℂ[X₀, X₁, X₂]`-module `E0 n` representing `(Sym^{2n} Ω¹_{ℙ²})(6n)`. -/
noncomputable abbrev E0 (n : ℕ) : GradedP2Module := symCotangent (2 * n)

theorem E0_euler (n : ℕ) (k : ℤ) (f : (E0 n).piece k) (a b c : ℕ) (h : a + b + c + 1 = 2 * n) :
    MvPolynomial.X 0 * (f.val (mkTri (2 * n) (a + 1) b (by omega))).val +
    MvPolynomial.X 1 * (f.val (mkTri (2 * n) a (b + 1) (by omega))).val +
    MvPolynomial.X 2 * (f.val (mkTri (2 * n) a b (by omega))).val = 0 :=
  symCotangent_euler (2 * n) k f a b c h

theorem E0_act_val (n : ℕ) (i : Fin 3) (k : ℤ) (f : (E0 n).piece k) (idx : TriIndex (2 * n)) :
    (((E0 n).act i k f).val idx).val = MvPolynomial.X i * (f.val idx).val :=
  symCotangent_act_val (2 * n) i k f idx

theorem E0_castPiece_val (n : ℕ) {a b : ℤ} (h : a = b) (f : (E0 n).piece a)
    (idx : TriIndex (2 * n)) :
    (((E0 n).castPiece h f).val idx).val = (f.val idx).val :=
  symCotangent_castPiece_val (2 * n) h f idx

theorem E0_actPow_val (n : ℕ) (i : Fin 3) (m : ℕ) (k : ℤ) (f : (E0 n).piece k)
    (idx : TriIndex (2 * n)) :
    (((E0 n).actPow i m k f).val idx).val = MvPolynomial.X i ^ m * (f.val idx).val :=
  symCotangent_actPow_val (2 * n) i m k f idx

theorem E0_actMonom_val (n : ℕ) (a b c : ℕ) (k : ℤ) (f : (E0 n).piece k)
    (idx : TriIndex (2 * n)) :
    (((E0 n).actMonom a b c k f).val idx).val =
      MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b * MvPolynomial.X 2 ^ c * (f.val idx).val :=
  symCotangent_actMonom_val (2 * n) a b c k f idx

theorem E0_actHomog_val (n : ℕ) {d : ℕ} {P : MvPolynomial (Fin 3) ℂ} (hP : P.IsHomogeneous d)
    (k : ℤ) (f : (E0 n).piece k) (idx : TriIndex (2 * n)) :
    (((E0 n).actHomog d P k f).val idx).val = P * (f.val idx).val :=
  symCotangent_actHomog_val (2 * n) hP k f idx

/-! ### Part 3: Euler short exact sequence and `χ(symCotangent N) = (N + 1)³` -/

/-- Recursive polynomial lift inverting the Euler contraction on `D(z)`. -/
private noncomputable def eulerLift (x y z : MvPolynomial (Fin 3) ℂ)
    (g : ℕ → ℕ → ℕ → MvPolynomial (Fin 3) ℂ) : ℕ → ℕ → ℕ → MvPolynomial (Fin 3) ℂ
  | _, _, 0 => 0
  | u, v, w + 1 =>
      z ^ w * g u v w - x * eulerLift x y z g (u + 1) v w - y * eulerLift x y z g u (v + 1) w

private lemma eulerLift_homog_aux {x y z : MvPolynomial (Fin 3) ℂ}
    (hx : x.IsHomogeneous 1) (hy : y.IsHomogeneous 1) (hz : z.IsHomogeneous 1)
    {D : ℕ} {g : ℕ → ℕ → ℕ → MvPolynomial (Fin 3) ℂ}
    (hg : ∀ u v w, (g u v w).IsHomogeneous D) :
    ∀ w, 1 ≤ w → ∀ u v, (eulerLift x y z g u v w).IsHomogeneous (D + w - 1) := by
  intro w
  induction w with
  | zero => intro h; omega
  | succ w ih =>
    intro _ u v
    simp only [eulerLift]
    have ht1 : (z ^ w * g u v w).IsHomogeneous (D + (w + 1) - 1) := by
      have hzw : (z ^ w).IsHomogeneous w := by simpa using hz.pow w
      rw [show D + (w + 1) - 1 = w + D by omega]
      exact hzw.mul (hg u v w)
    have ht2 : (x * eulerLift x y z g (u + 1) v w).IsHomogeneous (D + (w + 1) - 1) := by
      rcases Nat.eq_zero_or_pos w with rfl | hw
      · simp only [eulerLift, mul_zero]; exact MvPolynomial.isHomogeneous_zero (Fin 3) ℂ _
      · rw [show D + (w + 1) - 1 = 1 + (D + w - 1) by omega]
        exact hx.mul (ih hw (u + 1) v)
    have ht3 : (y * eulerLift x y z g u (v + 1) w).IsHomogeneous (D + (w + 1) - 1) := by
      rcases Nat.eq_zero_or_pos w with rfl | hw
      · simp only [eulerLift, mul_zero]; exact MvPolynomial.isHomogeneous_zero (Fin 3) ℂ _
      · rw [show D + (w + 1) - 1 = 1 + (D + w - 1) by omega]
        exact hy.mul (ih hw u (v + 1))
    exact (ht1.sub ht2).sub ht3

private lemma eulerLift_mul_isHomogeneous {x y z : MvPolynomial (Fin 3) ℂ}
    (hx : x.IsHomogeneous 1) (hy : y.IsHomogeneous 1) (hz : z.IsHomogeneous 1)
    {D N : ℕ} {g : ℕ → ℕ → ℕ → MvPolynomial (Fin 3) ℂ}
    (hg : ∀ u v w, (g u v w).IsHomogeneous D) {u v w : ℕ} (hw : w ≤ N) (hN : 1 ≤ N) :
    (z ^ (N - w) * eulerLift x y z g u v w).IsHomogeneous (D + N - 1) := by
  rcases Nat.eq_zero_or_pos w with rfl | hwpos
  · simp only [eulerLift, mul_zero]
    exact MvPolynomial.isHomogeneous_zero (Fin 3) ℂ _
  · have hzw : (z ^ (N - w)).IsHomogeneous (N - w) := by simpa using hz.pow (N - w)
    rw [show D + N - 1 = (N - w) + (D + w - 1) by omega]
    exact hzw.mul (eulerLift_homog_aux hx hy hz hg w hwpos u v)

private lemma eulerLift_spec (x y z : MvPolynomial (Fin 3) ℂ)
    (g : ℕ → ℕ → ℕ → MvPolynomial (Fin 3) ℂ) {N u v w : ℕ} (hw : w + 1 ≤ N) :
    x * (z ^ (N - w) * eulerLift x y z g (u + 1) v w) +
    y * (z ^ (N - w) * eulerLift x y z g u (v + 1) w) +
    z * (z ^ (N - (w + 1)) * eulerLift x y z g u v (w + 1)) =
    z ^ N * g u v w := by
  have hpow1 : z * z ^ (N - (w + 1)) = z ^ (N - w) := by
    rw [← pow_succ', show N - (w + 1) + 1 = N - w by omega]
  have hpow2 : z ^ (N - w) * z ^ w = z ^ N := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  simp only [eulerLift]
  calc
    x * (z ^ (N - w) * eulerLift x y z g (u + 1) v w) +
        y * (z ^ (N - w) * eulerLift x y z g u (v + 1) w) +
        z * (z ^ (N - (w + 1)) * (z ^ w * g u v w -
          x * eulerLift x y z g (u + 1) v w - y * eulerLift x y z g u (v + 1) w))
      = x * (z ^ (N - w) * eulerLift x y z g (u + 1) v w) +
        y * (z ^ (N - w) * eulerLift x y z g u (v + 1) w) +
        (z * z ^ (N - (w + 1))) * (z ^ w * g u v w -
          x * eulerLift x y z g (u + 1) v w - y * eulerLift x y z g u (v + 1) w) := by ring
    _ = z ^ (N - w) * z ^ w * g u v w := by rw [hpow1]; ring
    _ = z ^ N * g u v w := by rw [hpow2]

/-- The Euler sequence `0 → symCotangent N → symCotangentAmbient N → symCotangentTarget N → 0`
is short exact on Čech complexes for every `N ≥ 1`. -/
theorem cechComplex_symCotangent_isShortExact (N : ℕ) (hN : 0 < N) :
    ThreeTermComplex.IsShortExact
      (cechMap (symCotangentSubmodule N).inclusion) (cechMap (symCotangentEulerHom N hN)) := by
  refine cechComplex_isShortExact (symCotangentSubmodule N).inclusion
    (symCotangentEulerHom N hN)
    (fun _ _ _ h ↦ Subtype.ext h)
    (fun k f ↦ funext fun idx ↦ Subtype.ext (by
      rw [symCotangentEulerHom_apply_val]
      have hsum := triA_add_triB_add_triC idx
      have he := symCotangent_euler N k f (triA idx) (triB idx) (triC idx) (by omega)
      have h0 : triInc0 hN idx = mkTri N (triA idx + 1) (triB idx) (by omega) := rfl
      have h1 : triInc1 hN idx = mkTri N (triA idx) (triB idx + 1) (by omega) := rfl
      have h2 : triInc2 hN idx = mkTri N (triA idx) (triB idx) (by omega) := rfl
      rw [h0, h1, h2]
      exact he))
    (fun k f hf ↦ by
      refine ⟨⟨f, fun a b c habc ↦ ?_⟩, rfl⟩
      let idx : TriIndex (N - 1) := mkTri (N - 1) a b (by omega)
      have hidx := congrArg (fun g : (symCotangentTarget N).piece k ↦ (g idx).val) hf
      rw [symCotangentEulerHom_apply_val] at hidx
      exact hidx)
    (fun i k g ↦ ?_)
  let D : ℕ := k + 2 * N + 1
  let gFun : ℕ → ℕ → ℕ → MvPolynomial (Fin 3) ℂ := fun a b c ↦
    if h : a + b + c = N - 1 then
      (g (mkTri (N - 1) a b (by omega))).val
    else 0
  have hg_hom : ∀ a b c, (gFun a b c).IsHomogeneous D := fun a b c ↦ by
    dsimp only [gFun]
    split_ifs with h
    · have hm : (g (mkTri (N - 1) a b (by omega))).val ∈ homogSubmodule (D : ℤ) := by
        rw [show (D : ℤ) = (k : ℤ) + (2 * (N : ℤ) + 1) by omega]
        exact (g (mkTri (N - 1) a b (by omega))).property
      exact mem_homogSubmodule_iff_isHomogeneous.mp hm
    · exact MvPolynomial.isHomogeneous_zero (Fin 3) ℂ _
  have hX : ∀ j : Fin 3, (MvPolynomial.X j : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 :=
    fun j ↦ MvPolynomial.isHomogeneous_X ℂ j
  have hD : ((k : ℤ) + (N : ℕ)) + 2 * (N : ℤ) = ((D + N - 1 : ℕ) : ℤ) := by omega
  have hg_eq : ∀ idx : TriIndex (N - 1),
      gFun (triA idx) (triB idx) (triC idx) = (g idx).val := fun idx ↦ by
    have hsum := triA_add_triB_add_triC idx
    simp only [gFun, hsum, ↓reduceDIte]
    congr 2
  have hact_gen : ∀ (j : Fin 3) (m : ℕ) (idx : TriIndex (N - 1)),
      (((symCotangentTarget N).actPow j m k g) idx).val = MvPolynomial.X j ^ m * (g idx).val := by
    intro j m idx
    induction m with
    | zero =>
      rw [GradedP2Module.actPow_zero]
      have hcp : ∀ {u v : ℤ} (h : u = v) (x : (symCotangentTarget N).piece u),
          (((symCotangentTarget N).castPiece h x) idx).val = (x idx).val := by
        intro u v h x; subst h; rfl
      rw [hcp, pow_zero, one_mul]
    | succ m ihm =>
      rw [GradedP2Module.actPow_succ]
      have hcp : ∀ {u v : ℤ} (h : u = v) (x : (symCotangentTarget N).piece u),
          (((symCotangentTarget N).castPiece h x) idx).val = (x idx).val := by
        intro u v h x; subst h; rfl
      rw [hcp]
      change ((twistedPoly (2 * (N : ℤ) + 1)).act j _
        (((symCotangentTarget N).actPow j m k g) idx)).val = _
      rw [twistedPoly_act_val, ihm, pow_succ']; ring
  fin_cases i
  · let g' : ℕ → ℕ → ℕ → MvPolynomial (Fin 3) ℂ := fun b c a ↦ gFun a b c
    have hg' : ∀ b c a, (g' b c a).IsHomogeneous D := fun b c a ↦ hg_hom a b c
    let b : (symCotangentAmbient N).piece ((k : ℤ) + (N : ℕ)) := fun idx ↦
      ⟨MvPolynomial.X 0 ^ (N - triA idx) *
          eulerLift (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 0) g'
            (triB idx) (triC idx) (triA idx), by
        rw [hD, mem_homogSubmodule_iff_isHomogeneous]
        have ha : triA idx ≤ N := by have := idx.property; simp only [triA]; omega
        exact eulerLift_mul_isHomogeneous (hX 1) (hX 2) (hX 0) hg' ha hN⟩
    refine ⟨N, b, funext fun idx ↦ Subtype.ext ?_⟩
    rw [symCotangentEulerHom_apply_val]
    change _ = (((symCotangentTarget N).actPow 0 N k g) idx).val
    rw [hact_gen 0 N idx, ← hg_eq idx]
    have hsum := triA_add_triB_add_triC idx
    have hc0 : triC (triInc0 hN idx) = triC idx := by
      simp only [triC, triInc0, triA, triB, mkTri]; omega
    have hc1 : triC (triInc1 hN idx) = triC idx := by
      simp only [triC, triInc1, triA, triB, mkTri]; omega
    have hc2 : triC (triInc2 hN idx) = triC idx + 1 := by
      simp only [triC, triInc2, triA, triB, mkTri]; omega
    have hspec := eulerLift_spec (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 0) g'
      (N := N) (u := triB idx) (v := triC idx) (w := triA idx) (by omega)
    dsimp only [b]
    rw [triA_triInc0, triB_triInc0, hc0, triA_triInc1, triB_triInc1, hc1,
      triA_triInc2, triB_triInc2, hc2]
    linear_combination hspec
  · let g' : ℕ → ℕ → ℕ → MvPolynomial (Fin 3) ℂ := fun c a b ↦ gFun a b c
    have hg' : ∀ c a b, (g' c a b).IsHomogeneous D := fun c a b ↦ hg_hom a b c
    let b : (symCotangentAmbient N).piece ((k : ℤ) + (N : ℕ)) := fun idx ↦
      ⟨MvPolynomial.X 1 ^ (N - triB idx) *
          eulerLift (MvPolynomial.X 2) (MvPolynomial.X 0) (MvPolynomial.X 1) g'
            (triC idx) (triA idx) (triB idx), by
        rw [hD, mem_homogSubmodule_iff_isHomogeneous]
        have hb : triB idx ≤ N := by have := idx.property; simp only [triB]; omega
        exact eulerLift_mul_isHomogeneous (hX 2) (hX 0) (hX 1) hg' hb hN⟩
    refine ⟨N, b, funext fun idx ↦ Subtype.ext ?_⟩
    rw [symCotangentEulerHom_apply_val]
    change _ = (((symCotangentTarget N).actPow 1 N k g) idx).val
    rw [hact_gen 1 N idx, ← hg_eq idx]
    have hsum := triA_add_triB_add_triC idx
    have hc0 : triC (triInc0 hN idx) = triC idx := by
      simp only [triC, triInc0, triA, triB, mkTri]; omega
    have hc1 : triC (triInc1 hN idx) = triC idx := by
      simp only [triC, triInc1, triA, triB, mkTri]; omega
    have hc2 : triC (triInc2 hN idx) = triC idx + 1 := by
      simp only [triC, triInc2, triA, triB, mkTri]; omega
    have hspec := eulerLift_spec (MvPolynomial.X 2) (MvPolynomial.X 0) (MvPolynomial.X 1) g'
      (N := N) (u := triC idx) (v := triA idx) (w := triB idx) (by omega)
    dsimp only [b]
    rw [triA_triInc0, triB_triInc0, hc0, triA_triInc1, triB_triInc1, hc1,
      triA_triInc2, triB_triInc2, hc2]
    linear_combination hspec
  · let b : (symCotangentAmbient N).piece ((k : ℤ) + (N : ℕ)) := fun idx ↦
      ⟨MvPolynomial.X 2 ^ (N - triC idx) *
          eulerLift (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) gFun
            (triA idx) (triB idx) (triC idx), by
        rw [hD, mem_homogSubmodule_iff_isHomogeneous]
        have hc : triC idx ≤ N := by simp only [triC]; omega
        exact eulerLift_mul_isHomogeneous (hX 0) (hX 1) (hX 2) hg_hom hc hN⟩
    refine ⟨N, b, funext fun idx ↦ Subtype.ext ?_⟩
    rw [symCotangentEulerHom_apply_val]
    change _ = (((symCotangentTarget N).actPow 2 N k g) idx).val
    rw [hact_gen 2 N idx, ← hg_eq idx]
    have hsum := triA_add_triB_add_triC idx
    have hc0 : triC (triInc0 hN idx) = triC idx := by
      simp only [triC, triInc0, triA, triB, mkTri]; omega
    have hc1 : triC (triInc1 hN idx) = triC idx := by
      simp only [triC, triInc1, triA, triB, mkTri]; omega
    have hc2 : triC (triInc2 hN idx) = triC idx + 1 := by
      simp only [triC, triInc2, triA, triB, mkTri]; omega
    have hspec := eulerLift_spec (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) gFun
      (N := N) (u := triA idx) (v := triB idx) (w := triC idx) (by omega)
    dsimp only [b]
    rw [triA_triInc0, triB_triInc0, hc0, triA_triInc1, triB_triInc1, hc1,
      triA_triInc2, triB_triInc2, hc2]
    linear_combination hspec

theorem cechComplex_E0_isShortExact (n : ℕ) (hn : 0 < n) :
    ThreeTermComplex.IsShortExact
      (cechMap (E0Submodule n).inclusion) (cechMap (eulerHom n hn)) :=
  cechComplex_symCotangent_isShortExact (2 * n) (by omega)

private noncomputable def symCotangent_zero_iso :
    ThreeTermComplex.Iso (cechComplex (symCotangent 0)) (cechComplex (twistedPoly 0)) := by
  let z0 : TriIndex 0 := mkTri 0 0 0 (by omega)
  let f : GradedP2Hom (symCotangent 0) (twistedPoly 0) :=
    { map := fun k ↦
        { toFun := fun x ↦ ⟨(x.val z0).val, by simpa using (x.val z0).property⟩,
          map_add' := fun _ _ ↦ rfl,
          map_smul' := fun _ _ ↦ rfl },
      map_act := fun i k x ↦ Subtype.ext (by
        change (((symCotangent 0).act i k x).val z0).val = ((twistedPoly 0).act i k _).val
        rw [symCotangent_act_val, twistedPoly_act_val]; rfl) }
  let g : GradedP2Hom (twistedPoly 0) (symCotangent 0) :=
    { map := fun k ↦
        { toFun := fun p ↦ ⟨fun _ ↦ ⟨p.val, by simpa using p.property⟩, fun a b c h ↦ by omega⟩,
          map_add' := fun _ _ ↦ rfl,
          map_smul' := fun _ _ ↦ rfl },
      map_act := fun i k p ↦ Subtype.ext (funext fun idx ↦ Subtype.ext (by
        change ((twistedPoly 0).act i k p).val = (((symCotangent 0).act i k _).val idx).val
        rw [twistedPoly_act_val, symCotangent_act_val]; rfl)) }
  refine cechIsoOfInv f g (fun k p ↦ Subtype.ext rfl) (fun k x ↦ Subtype.ext (funext fun idx ↦ ?_))
  have hidx : idx = z0 := by
    have := idx.property
    ext <;> dsimp [z0, mkTri] <;> omega
  rw [hidx]
  exact Subtype.ext rfl

theorem isFiniteCohomology_symCotangent (N : ℕ) :
    (cechComplex (symCotangent N)).IsFiniteCohomology := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact symCotangent_zero_iso.isFiniteCohomology_iff.mpr (isFiniteCohomology_twistedPoly 0)
  · have hB := (cechComplex_pi_eulerChar
      (fun (_ : TriIndex N) ↦ twistedPoly (2 * (N : ℤ)))
      (fun _ ↦ isFiniteCohomology_twistedPoly _)).1
    have hC := (cechComplex_pi_eulerChar
      (fun (_ : TriIndex (N - 1)) ↦ twistedPoly (2 * (N : ℤ) + 1))
      (fun _ ↦ isFiniteCohomology_twistedPoly _)).1
    exact ThreeTermComplex.isFiniteCohomology_left
      (cechComplex_symCotangent_isShortExact N hN) hB hC

theorem eulerChar_symCotangent (N : ℕ) :
    (cechComplex (symCotangent N)).eulerChar = ((N : ℤ) + 1) ^ 3 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h := symCotangent_zero_iso.eulerChar_eq
    have h0 := two_mul_eulerChar_twistedPoly 0
    simp only [Nat.cast_zero, zero_add, one_pow]
    linarith
  · obtain ⟨hBfin, hBchi⟩ := cechComplex_pi_eulerChar
      (fun (_ : TriIndex N) ↦ twistedPoly (2 * (N : ℤ)))
      (fun _ ↦ isFiniteCohomology_twistedPoly _)
    obtain ⟨hCfin, hCchi⟩ := cechComplex_pi_eulerChar
      (fun (_ : TriIndex (N - 1)) ↦ twistedPoly (2 * (N : ℤ) + 1))
      (fun _ ↦ isFiniteCohomology_twistedPoly _)
    have hses := ThreeTermComplex.eulerChar_ses (cechComplex_symCotangent_isShortExact N hN)
      (isFiniteCohomology_symCotangent N) hBfin hCfin
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hBchi hCchi
    have hcardB : (2 : ℤ) * (Fintype.card (TriIndex N) : ℤ) =
        ((N : ℤ) + 2) * ((N : ℤ) + 1) := by
      have := two_mul_card_triIndex N
      exact_mod_cast this
    have hcardC : (2 : ℤ) * (Fintype.card (TriIndex (N - 1)) : ℤ) =
        ((N : ℤ) + 1) * (N : ℤ) := by
      have h : 2 * Fintype.card (TriIndex (N - 1)) = (N + 1) * N :=
        (two_mul_card_triIndex (N - 1)).trans (by congr 1 <;> omega)
      exact_mod_cast h
    have hchiB := two_mul_eulerChar_twistedPoly (2 * (N : ℤ))
    have hchiC := two_mul_eulerChar_twistedPoly (2 * (N : ℤ) + 1)
    have h4B : 4 * (cechComplex (symCotangentAmbient N)).eulerChar =
        ((N : ℤ) + 2) * ((N : ℤ) + 1) *
          ((2 * (N : ℤ) + 2) * (2 * (N : ℤ) + 1)) := by
      calc
        4 * (cechComplex (symCotangentAmbient N)).eulerChar
          = (2 * (Fintype.card (TriIndex N) : ℤ)) *
              (2 * (cechComplex (twistedPoly (2 * (N : ℤ)))).eulerChar) := by
                change 4 * (cechComplex (gradedPi _)).eulerChar = _
                rw [hBchi]; ring
        _ = _ := by rw [hcardB, hchiB]
    have h4C : 4 * (cechComplex (symCotangentTarget N)).eulerChar =
        ((N : ℤ) + 1) * (N : ℤ) *
          ((2 * (N : ℤ) + 3) * (2 * (N : ℤ) + 2)) := by
      calc
        4 * (cechComplex (symCotangentTarget N)).eulerChar
          = (2 * (Fintype.card (TriIndex (N - 1)) : ℤ)) *
              (2 * (cechComplex (twistedPoly (2 * (N : ℤ) + 1))).eulerChar) := by
                change 4 * (cechComplex (gradedPi _)).eulerChar = _
                rw [hCchi]; ring
        _ = _ := by rw [hcardC, hchiC]; ring
    have h4E : 4 * (cechComplex (symCotangent N)).eulerChar = 4 * ((N : ℤ) + 1) ^ 3 := by
      have hses' : (cechComplex (symCotangentAmbient N)).eulerChar =
          (cechComplex (symCotangent N)).eulerChar +
            (cechComplex (symCotangentTarget N)).eulerChar :=
        hses
      linear_combination h4B - h4C - 4 * hses'
    omega

theorem isFiniteCohomology_E0 (n : ℕ) :
    (cechComplex (E0 n)).IsFiniteCohomology :=
  isFiniteCohomology_symCotangent (2 * n)

theorem eulerChar_E0 (n : ℕ) :
    (cechComplex (E0 n)).eulerChar = (2 * (n : ℤ) + 1) ^ 3 := by
  simpa [E0] using eulerChar_symCotangent (2 * n)

/-! ### Part 4: Elementary upper bound on `(symCotangent N)_t / X₂^m (symCotangent N)_{t - m}` -/

/-- Image of multiplication by `X₂^m` from degree `t - m` into degree `t` in `symCotangent N`. -/
noncomputable def symCotangentMulX2PowRange (N m : ℕ) (t : ℤ) :
    Submodule ℂ ((symCotangent N).piece t) :=
  LinearMap.range
    (((symCotangent N).castPiece (by omega : (t - m) + m = t)).toLinearMap.comp
      ((symCotangent N).actPow 2 m (t - m)))

/-- Image of multiplication by `X₂^m` from degree `t - m` into degree `t` in `E0 n`. -/
noncomputable abbrev E0MulX2PowRange (n m : ℕ) (t : ℤ) : Submodule ℂ ((E0 n).piece t) :=
  symCotangentMulX2PowRange (2 * n) m t

/-- Restriction algebra endomorphism setting `X₂ ↦ 0` while fixing `X₀, X₁`. -/
private noncomputable def evalX2Zero :
    MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, 0]

private lemma evalX2Zero_X0 : evalX2Zero (MvPolynomial.X 0) = MvPolynomial.X 0 := by
  simp [evalX2Zero]

private lemma evalX2Zero_X1 : evalX2Zero (MvPolynomial.X 1) = MvPolynomial.X 1 := by
  simp [evalX2Zero]

private lemma evalX2Zero_X2 : evalX2Zero (MvPolynomial.X 2) = 0 := by
  simp [evalX2Zero]

private lemma evalX2Zero_monomial (d : Fin 3 →₀ ℕ) (c : ℂ) :
    evalX2Zero (MvPolynomial.monomial d c) = if d 2 = 0 then MvPolynomial.monomial d c else 0 := by
  have hC : evalX2Zero (MvPolynomial.C c) = MvPolynomial.C c := by simp [evalX2Zero]
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three,
    map_mul, map_mul, map_mul, hC, map_pow, map_pow, map_pow,
    evalX2Zero_X0, evalX2Zero_X1, evalX2Zero_X2]
  by_cases hd : d 2 = 0
  · simp [hd]
  · simp [hd, zero_pow hd]

private lemma evalX2Zero_coeff (p : MvPolynomial (Fin 3) ℂ) (e : Fin 3 →₀ ℕ) :
    (evalX2Zero p).coeff e = if e 2 = 0 then p.coeff e else 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [evalX2Zero_monomial]
    by_cases hd : d 2 = 0
    · simp only [hd, ↓reduceIte]
      by_cases he : e 2 = 0
      · simp [he]
      · simp only [he, ↓reduceIte, MvPolynomial.coeff_monomial]
        have hne : e ≠ d := by rintro rfl; exact he hd
        simp [hne]
    · simp only [hd, ↓reduceIte, AddMonoidAlgebra.coeff_zero]
      by_cases he : e 2 = 0
      · simp only [he, ↓reduceIte, MvPolynomial.coeff_monomial]
        have hne : e ≠ d := by rintro rfl; exact hd he
        simp [hne]
      · simp [he]
  | add p q ihp ihq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, add_apply, ihp, ihq]
    split_ifs <;> ring

private lemma div_X2_of_evalX2Zero_eq_zero {d : ℤ} {p : HomogPoly d}
    (hp : evalX2Zero p.val = 0) :
    ∃ q : HomogPoly (d - 1), p.val = MvPolynomial.X 2 * q.val := by
  have hpos : ∀ e ∈ p.val.support, 1 ≤ e 2 := by
    intro e he
    by_contra h0
    have he2 : e 2 = 0 := by omega
    have hc := congrArg (fun r : MvPolynomial (Fin 3) ℂ ↦ r.coeff e) hp
    simp only [evalX2Zero_coeff, he2, ↓reduceIte, AddMonoidAlgebra.coeff_zero] at hc
    exact MvPolynomial.mem_support_iff.mp he hc
  let qPoly : MvPolynomial (Fin 3) ℂ :=
    ∑ e ∈ p.val.support, MvPolynomial.monomial (e - Finsupp.single 2 1) (p.val.coeff e)
  have hq_mem : qPoly ∈ homogSubmodule (d - 1) := by
    refine Submodule.sum_mem _ fun e he ↦ fun e' he' ↦ ?_
    have hne : (MvPolynomial.monomial (e - Finsupp.single 2 1) (p.val.coeff e)).coeff e' ≠ 0 :=
      MvPolynomial.mem_support_iff.mp he'
    rw [MvPolynomial.coeff_monomial] at hne
    have heq : e' = e - Finsupp.single 2 1 := by
      by_contra h
      simp [h] at hne
    subst heq
    have hdeg := p.property e he
    have he2 := hpos e he
    simp only [Finsupp.tsub_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte]
    omega
  refine ⟨⟨qPoly, hq_mem⟩, ?_⟩
  rw [Finset.mul_sum]
  conv_lhs => rw [p.val.as_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have he2 := hpos e he
  rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  have hfeq : Finsupp.single 2 1 + (e - Finsupp.single 2 1) = e := by
    ext i
    fin_cases i <;> simp
    omega
  rw [hfeq]

theorem finrank_symCotangent_mod_X2_le (N : ℕ) (t : ℤ) :
    Module.finrank ℂ ((symCotangent N).piece t ⧸ symCotangentMulX2PowRange N 1 t) ≤
      (N + 1) * ((t + 2 * (N : ℤ)).toNat + 1) := by
  let D : ℕ := (t + 2 * (N : ℤ)).toNat
  let resMap : (symCotangent N).piece t →ₗ[ℂ] (Fin (N + 1) → Fin (D + 1) → ℂ) :=
    { toFun := fun f c i ↦
        (evalX2Zero (f.val (mkTri N 0 (N - c.val) (by omega))).val).coeff
          (Finsupp.single 0 i.val + Finsupp.single 1 (D - i.val)),
      map_add' := fun f g ↦ funext fun c ↦ funext fun i ↦ by
        change (evalX2Zero ((f.val _).val + (g.val _).val)).coeff _ = _
        rw [map_add evalX2Zero, AddMonoidAlgebra.coeff_add]; rfl,
      map_smul' := fun r f ↦ funext fun c ↦ funext fun i ↦ by
        change (evalX2Zero (r • (f.val _).val)).coeff _ = _
        rw [map_smul, AddMonoidAlgebra.coeff_smul]; rfl }
  have hker_le : symCotangentMulX2PowRange N 1 t ≤ LinearMap.ker resMap := by
    rintro f ⟨g, rfl⟩
    ext c i
    change (evalX2Zero ((((symCotangent N).castPiece _
      ((symCotangent N).actPow 2 1 (t - 1) g)).val _).val)).coeff _ = 0
    rw [symCotangent_castPiece_val, symCotangent_actPow_val, pow_one, map_mul, evalX2Zero_X2,
      zero_mul]
    simp
  have hle_ker : LinearMap.ker resMap ≤ symCotangentMulX2PowRange N 1 t := by
    intro f hf
    have h0 : ∀ c : Fin (N + 1),
        evalX2Zero (f.val (mkTri N 0 (N - c.val) (by omega))).val = 0 := by
      intro c
      ext e
      simp only [evalX2Zero_coeff, AddMonoidAlgebra.coeff_zero]
      by_cases he2 : e 2 = 0
      · simp only [he2, ↓reduceIte]
        by_contra hne
        have hmem : e ∈ (f.val (mkTri N 0 (N - c.val) (by omega))).val.support :=
          MvPolynomial.mem_support_iff.mpr hne
        have hdeg := (f.val (mkTri N 0 (N - c.val) (by omega))).property e hmem
        have hD_eq : (D : ℤ) = t + 2 * (N : ℤ) := Int.toNat_of_nonneg (by omega)
        have he0_le : e 0 ≤ D := by omega
        have he_eq : Finsupp.single 0 (e 0) + Finsupp.single 1 (D - e 0) = e := by
          ext j
          simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_apply]
          fin_cases j <;> simp <;> omega
        have hfc := congrFun (congrFun hf c) ⟨e 0, by omega⟩
        change (evalX2Zero (f.val (mkTri N 0 (N - c.val) (by omega))).val).coeff
            (Finsupp.single 0 (e 0) + Finsupp.single 1 (D - e 0)) = 0 at hfc
        simp only [he_eq, evalX2Zero_coeff, he2, ↓reduceIte] at hfc
        exact hne hfc
      · simp [he2]
    have hall : ∀ (a b c : ℕ) (h : a + b + c = N),
        evalX2Zero (f.val (mkTri N a b (by omega))).val = 0 := by
      intro a
      induction a with
      | zero =>
        intro b c h
        have hb : b = N - c := by omega
        subst hb
        exact h0 ⟨c, by omega⟩
      | succ a ih =>
        intro b c h
        have he := congrArg evalX2Zero (f.property a b c (by omega))
        rw [map_add, map_add, map_mul, map_mul, map_mul, map_zero,
          evalX2Zero_X0, evalX2Zero_X1, evalX2Zero_X2, zero_mul, add_zero,
          ih (b + 1) c (by omega), mul_zero, add_zero] at he
        exact (mul_eq_zero.mp he).resolve_left (MvPolynomial.X_ne_zero 0)
    have hdiv : ∀ idx : TriIndex N,
        ∃ q : HomogPoly ((t - 1) + 2 * (N : ℤ)), (f.val idx).val = MvPolynomial.X 2 * q.val := by
      intro idx
      have hsum := triA_add_triB_add_triC idx
      have hz := hall (triA idx) (triB idx) (triC idx) hsum
      rw [mkTri_triA_triB] at hz
      obtain ⟨q, hq⟩ := div_X2_of_evalX2Zero_eq_zero hz
      exact ⟨⟨q.val, by rw [show (t - 1) + 2 * (N : ℤ) =
          (t + 2 * (N : ℤ)) - 1 by omega]; exact q.property⟩,
        hq⟩
    choose q hq using hdiv
    have hq_eul : ∀ (a b c : ℕ) (h : a + b + c + 1 = N),
        MvPolynomial.X 0 * (q (mkTri N (a + 1) b (by omega))).val +
        MvPolynomial.X 1 * (q (mkTri N a (b + 1) (by omega))).val +
        MvPolynomial.X 2 * (q (mkTri N a b (by omega))).val = 0 := by
      intro a b c h
      have hmul : MvPolynomial.X 2 *
          (MvPolynomial.X 0 * (q (mkTri N (a + 1) b (by omega))).val +
           MvPolynomial.X 1 * (q (mkTri N a (b + 1) (by omega))).val +
           MvPolynomial.X 2 * (q (mkTri N a b (by omega))).val) = 0 := by
        have he := f.property a b c h
        rw [hq (mkTri N (a + 1) b (by omega)),
          hq (mkTri N a (b + 1) (by omega)),
          hq (mkTri N a b (by omega))] at he
        linear_combination he
      exact (mul_eq_zero.mp hmul).resolve_left (MvPolynomial.X_ne_zero 2)
    let q' : (symCotangent N).piece (t - 1) := ⟨q, hq_eul⟩
    refine ⟨q', Subtype.ext (funext fun idx ↦ Subtype.ext ?_)⟩
    change (((symCotangent N).castPiece _ ((symCotangent N).actPow 2 1 (t - 1) q')).val idx).val =
      (f.val idx).val
    rw [symCotangent_castPiece_val, symCotangent_actPow_val, pow_one, hq idx]
  let qMap : ((symCotangent N).piece t ⧸ symCotangentMulX2PowRange N 1 t) →ₗ[ℂ]
      (Fin (N + 1) → Fin (D + 1) → ℂ) :=
    Submodule.liftQ (symCotangentMulX2PowRange N 1 t) resMap hker_le
  have hinj : Function.Injective qMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [Submodule.Quotient.mk_eq_zero]
    exact hle_ker hx
  calc
    Module.finrank ℂ ((symCotangent N).piece t ⧸ symCotangentMulX2PowRange N 1 t)
      ≤ Module.finrank ℂ (Fin (N + 1) → Fin (D + 1) → ℂ) :=
        LinearMap.finrank_le_finrank_of_injective hinj
    _ = (N + 1) * (D + 1) := by
        rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          Module.finrank_fin_fun, smul_eq_mul]

private lemma symCotangentMulX2PowRange_succ_le (N m : ℕ) (t : ℤ) :
    symCotangentMulX2PowRange N (m + 1) t ≤ symCotangentMulX2PowRange N m t := by
  rintro f ⟨g, rfl⟩
  refine ⟨(symCotangent N).castPiece (by omega : (t - (m + 1 : ℕ)) + 1 = t - m)
    ((symCotangent N).act 2 (t - (m + 1 : ℕ)) g), Subtype.ext (funext fun idx ↦ Subtype.ext ?_)⟩
  change (((symCotangent N).castPiece _ ((symCotangent N).actPow 2 m (t - m) _)).val idx).val =
    (((symCotangent N).castPiece _ ((symCotangent N).actPow 2 (m + 1) (t - (m + 1 : ℕ)) g)).val
      idx).val
  rw [symCotangent_castPiece_val, symCotangent_actPow_val, symCotangent_castPiece_val,
    symCotangent_act_val, symCotangent_castPiece_val, symCotangent_actPow_val, pow_succ]
  ring

theorem finrank_symCotangent_mod_X2_pow_le (N m : ℕ) (t : ℤ) :
    Module.finrank ℂ ((symCotangent N).piece t ⧸ symCotangentMulX2PowRange N m t) ≤
      ∑ j ∈ Finset.range m, (N + 1) * ((t - j + 2 * (N : ℤ)).toNat + 1) := by
  induction m with
  | zero =>
    rw [Finset.sum_range_zero]
    have htop : symCotangentMulX2PowRange N 0 t = ⊤ := by
      rw [eq_top_iff]
      intro f _
      refine ⟨(symCotangent N).castPiece (by omega : t = t - (0 : ℕ)) f,
        Subtype.ext (funext fun idx ↦ Subtype.ext ?_)⟩
      change (((symCotangent N).castPiece _ ((symCotangent N).actPow 2 0 _ _)).val idx).val =
        (f.val idx).val
      rw [symCotangent_castPiece_val, symCotangent_actPow_val, symCotangent_castPiece_val,
        pow_zero, one_mul]
    have hsub : Subsingleton ((symCotangent N).piece t ⧸ symCotangentMulX2PowRange N 0 t) := by
      rw [htop]; infer_instance
    rw [Module.finrank_zero_of_subsingleton]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    let hle := symCotangentMulX2PowRange_succ_le N m t
    let π : ((symCotangent N).piece t ⧸ symCotangentMulX2PowRange N (m + 1) t) →ₗ[ℂ]
        ((symCotangent N).piece t ⧸ symCotangentMulX2PowRange N m t) :=
      Submodule.factor hle
    have hπ_surj : Function.Surjective π := Submodule.factor_surjective hle
    have hrn := LinearMap.finrank_range_add_finrank_ker π
    rw [LinearMap.range_eq_top.mpr hπ_surj, finrank_top] at hrn
    let mulM : (symCotangent N).piece (t - m) →ₗ[ℂ] LinearMap.ker π :=
      { toFun := fun g ↦
          ⟨Submodule.Quotient.mk ((symCotangent N).castPiece (by omega : (t - m) + m = t)
              ((symCotangent N).actPow 2 m (t - m) g)), by
            change Submodule.Quotient.mk _ = 0
            rw [Submodule.Quotient.mk_eq_zero]
            exact ⟨g, rfl⟩⟩,
        map_add' := fun a b ↦ Subtype.ext (by simp [map_add]),
        map_smul' := fun c a ↦ Subtype.ext (by simp [map_smul]) }
    have hmul_ker : symCotangentMulX2PowRange N 1 (t - m) ≤ LinearMap.ker mulM := by
      rintro g ⟨h, rfl⟩
      apply Subtype.ext
      change Submodule.Quotient.mk _ = 0
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨(symCotangent N).castPiece (by omega : (t - m) - 1 = t - (m + 1 : ℕ)) h,
        Subtype.ext (funext fun idx ↦ Subtype.ext ?_)⟩
      change (((symCotangent N).castPiece _
          ((symCotangent N).actPow 2 (m + 1) _ ((symCotangent N).castPiece _ h))).val idx).val =
        (((symCotangent N).castPiece _ ((symCotangent N).actPow 2 m _
          ((symCotangent N).castPiece _ ((symCotangent N).actPow 2 1 _ h)))).val idx).val
      rw [symCotangent_castPiece_val, symCotangent_actPow_val, symCotangent_castPiece_val,
        symCotangent_castPiece_val, symCotangent_actPow_val, symCotangent_castPiece_val,
        symCotangent_actPow_val, pow_one, pow_succ]
      ring
    let ψ : ((symCotangent N).piece (t - m) ⧸ symCotangentMulX2PowRange N 1 (t - m)) →ₗ[ℂ]
        LinearMap.ker π :=
      Submodule.liftQ (symCotangentMulX2PowRange N 1 (t - m)) mulM hmul_ker
    have hψ_surj : Function.Surjective ψ := by
      rintro ⟨x, hx⟩
      obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change Submodule.Quotient.mk f = 0 at hx
      rw [Submodule.Quotient.mk_eq_zero] at hx
      rcases hx with ⟨g, rfl⟩
      exact ⟨Submodule.Quotient.mk g, rfl⟩
    have hker_le : Module.finrank ℂ (LinearMap.ker π) ≤
        Module.finrank ℂ ((symCotangent N).piece (t - m) ⧸
          symCotangentMulX2PowRange N 1 (t - m)) :=
      LinearMap.finrank_le_finrank_of_surjective hψ_surj
    have hstep := finrank_symCotangent_mod_X2_le N (t - m)
    omega

theorem finrank_E0_mod_X2_le (n : ℕ) (t : ℤ) :
    Module.finrank ℂ ((E0 n).piece t ⧸ E0MulX2PowRange n 1 t) ≤
      (2 * n + 1) * ((t + 4 * n).toNat + 1) := by
  have h := finrank_symCotangent_mod_X2_le (2 * n) t
  have hcast : 2 * ((2 * n : ℕ) : ℤ) = 4 * (n : ℤ) := by push_cast; ring
  rw [hcast] at h
  exact h

theorem finrank_E0_mod_X2_pow_le (n m : ℕ) (t : ℤ) :
    Module.finrank ℂ ((E0 n).piece t ⧸ E0MulX2PowRange n m t) ≤
      ∑ j ∈ Finset.range m, (2 * n + 1) * ((t - j + 4 * n).toNat + 1) := by
  have h := finrank_symCotangent_mod_X2_pow_le (2 * n) m t
  have hcast : 2 * ((2 * n : ℕ) : ℤ) = 4 * (n : ℤ) := by push_cast; ring
  simp_rw [hcast] at h
  exact h

theorem finrank_E0_mod_X2_pow_d_le (n d : ℕ) (hd : 3 ≤ d) :
    Module.finrank ℂ ((E0 n).piece ((d : ℤ) - 3) ⧸ E0MulX2PowRange n (d - 2) ((d : ℤ) - 3)) ≤
      (d - 2) * (2 * n + 1) * (4 * n + d) := by
  have h := finrank_E0_mod_X2_pow_le n (d - 2) ((d : ℤ) - 3)
  have hsum :
      ∑ j ∈ Finset.range (d - 2),
        (2 * n + 1) * ((((d : ℤ) - 3) - j + 4 * n).toNat + 1) ≤
      ∑ _j ∈ Finset.range (d - 2), (2 * n + 1) * (4 * n + d) := by
    refine Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_left _ ?_
    omega
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul, ← mul_assoc] at hsum
  exact h.trans hsum

end Projectivization

end
