/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldTwisted
public import Mathlib.LinearAlgebra.Dual.Defs

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Linear Quotients, Supported Modules, and Graded Serre Duality

Computes the Čech Euler characteristic of linear-form quotients `S(k) / L·S(k - 1)`
(`quotLinear a k`), evaluates the Euler characteristic of graded modules supported in the open
locus `D(X₀ X₁ X₂)` (`cechComplex_supported_Dxyz`), and constructs the graded Serre duality
injection `serreDualMap : Dual ℂ H²(M) ↪ GradedP2Hom M (twistedPoly (-3))`.

## Main declarations

* `Projectivization.linearFormPoly`
* `Projectivization.quotLinear`
* `Projectivization.eulerChar_quotLinear`
* `Projectivization.cechComplex_supported_Dxyz`
* `Projectivization.serreDualMap`
* `Projectivization.serreDualMap_injective`
-/

@[expose] public section

namespace Projectivization

/-! ### Part 3: Linear-form quotient `S(k) / L·S(k - 1)` -/

/-- The homogeneous linear polynomial `a₀ X₀ + a₁ X₁ + a₂ X₂` associated to `a : Fin 3 → ℂ`. -/
noncomputable def linearFormPoly (a : Fin 3 → ℂ) : MvPolynomial (Fin 3) ℂ :=
  a 0 • MvPolynomial.X 0 + a 1 • MvPolynomial.X 1 + a 2 • MvPolynomial.X 2

theorem linearFormPoly_def (a : Fin 3 → ℂ) :
    linearFormPoly a =
      a 0 • MvPolynomial.X 0 + a 1 • MvPolynomial.X 1 + a 2 • MvPolynomial.X 2 := rfl

theorem linearFormPoly_isHomogeneous (a : Fin 3 → ℂ) :
    (linearFormPoly a).IsHomogeneous 1 := by
  have hsmul : ∀ (c : ℂ) (i : Fin 3),
      (c • MvPolynomial.X i : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 := fun c i ↦ by
    rw [MvPolynomial.smul_eq_C_mul]
    exact (MvPolynomial.isHomogeneous_X ℂ i).C_mul c
  exact ((hsmul (a 0) 0).add (hsmul (a 1) 1)).add (hsmul (a 2) 2)

theorem linearFormPoly_ne_zero {a : Fin 3 → ℂ} (ha : a ≠ 0) : linearFormPoly a ≠ 0 := by
  intro h0
  apply ha; ext i
  have hc := congrArg (fun p : MvPolynomial (Fin 3) ℂ ↦ p.coeff (Finsupp.single i 1)) h0
  fin_cases i <;>
    simpa [linearFormPoly, MvPolynomial.X, Finsupp.single_eq_single_iff] using hc

/-- Multiplication by `linearFormPoly a` as a morphism `twistedPoly (k - 1) → twistedPoly k`. -/
noncomputable def mulLinearFormHom (a : Fin 3 → ℂ) (k : ℤ) :
    GradedP2Hom (twistedPoly (k - 1)) (twistedPoly k) where
  map n :=
    { toFun := fun p ↦ ⟨linearFormPoly a * p.val, by
        rw [show n + k = (n + (k - 1)) + (1 : ℕ) by push_cast; omega]
        exact mul_mem_homogSubmodule (linearFormPoly_isHomogeneous a) p.property⟩,
      map_add' := fun p q ↦ Subtype.ext (mul_add _ _ _),
      map_smul' := fun c p ↦ Subtype.ext (mul_smul_comm _ _ _) }
  map_act i n p := Subtype.ext (by
    change linearFormPoly a * (MvPolynomial.X i * p.val) =
      MvPolynomial.X i * (linearFormPoly a * p.val)
    ring)

@[simp] theorem mulLinearFormHom_apply_val (a : Fin 3 → ℂ) (k n : ℤ)
    (p : (twistedPoly (k - 1)).piece n) :
    ((mulLinearFormHom a k).map n p).val = linearFormPoly a * p.val := rfl

/-- The image submodule `L · S(k - 1) ⊆ S(k)`. -/
noncomputable def linearFormSubmodule (a : Fin 3 → ℂ) (k : ℤ) :
    GradedP2Submodule (twistedPoly k) where
  sub n := LinearMap.range ((mulLinearFormHom a k).map n)
  act_mem i n x hx := by
    rcases hx with ⟨p, rfl⟩
    exact ⟨(twistedPoly (k - 1)).act i n p, (mulLinearFormHom a k).map_act i n p⟩

/-- The quotient graded module `S(k) / L · S(k - 1)` supported on the line `{L = 0}`. -/
noncomputable def quotLinear (a : Fin 3 → ℂ) (k : ℤ) : GradedP2Module :=
  gradedQuot (linearFormSubmodule a k)

theorem isFiniteCohomology_quotLinear {a : Fin 3 → ℂ} (ha : a ≠ 0) (k : ℤ) :
    (cechComplex (quotLinear a k)).IsFiniteCohomology := by
  have hses : ThreeTermComplex.IsShortExact
      (cechMap (mulLinearFormHom a k)) (cechMap (gradedQuotMk (linearFormSubmodule a k))) :=
    cechComplex_isShortExact (mulLinearFormHom a k) (gradedQuotMk (linearFormSubmodule a k))
      (fun n p q hpq ↦ Subtype.ext (mul_left_cancel₀ (linearFormPoly_ne_zero ha)
        (congrArg Subtype.val hpq)))
      (fun n p ↦ by
        change Submodule.Quotient.mk ((mulLinearFormHom a k).map n p) = 0
        rw [Submodule.Quotient.mk_eq_zero]; exact ⟨p, rfl⟩)
      (fun n y hy ↦ by
        change Submodule.Quotient.mk y = 0 at hy
        rwa [Submodule.Quotient.mk_eq_zero] at hy)
      (fun i n c ↦ by
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ c
        refine ⟨0, (twistedPoly k).castPiece (by omega) y, ?_⟩
        change (gradedQuotMk (linearFormSubmodule a k)).map _ _ =
          (gradedQuot (linearFormSubmodule a k)).actPow i 0 _
            ((gradedQuotMk (linearFormSubmodule a k)).map _ y)
        rw [(gradedQuotMk (linearFormSubmodule a k)).map_castPiece, GradedP2Module.actPow_zero])
  exact ThreeTermComplex.isFiniteCohomology_right hses
    (isFiniteCohomology_twistedPoly (k - 1)) (isFiniteCohomology_twistedPoly k)

theorem eulerChar_quotLinear {a : Fin 3 → ℂ} (ha : a ≠ 0) (k : ℤ) :
    (cechComplex (quotLinear a k)).eulerChar = k + 1 := by
  have hses : ThreeTermComplex.IsShortExact
      (cechMap (mulLinearFormHom a k)) (cechMap (gradedQuotMk (linearFormSubmodule a k))) :=
    cechComplex_isShortExact (mulLinearFormHom a k) (gradedQuotMk (linearFormSubmodule a k))
      (fun n p q hpq ↦ Subtype.ext (mul_left_cancel₀ (linearFormPoly_ne_zero ha)
        (congrArg Subtype.val hpq)))
      (fun n p ↦ by
        change Submodule.Quotient.mk ((mulLinearFormHom a k).map n p) = 0
        rw [Submodule.Quotient.mk_eq_zero]; exact ⟨p, rfl⟩)
      (fun n y hy ↦ by
        change Submodule.Quotient.mk y = 0 at hy
        rwa [Submodule.Quotient.mk_eq_zero] at hy)
      (fun i n c ↦ by
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ c
        refine ⟨0, (twistedPoly k).castPiece (by omega) y, ?_⟩
        change (gradedQuotMk (linearFormSubmodule a k)).map _ _ =
          (gradedQuot (linearFormSubmodule a k)).actPow i 0 _
            ((gradedQuotMk (linearFormSubmodule a k)).map _ y)
        rw [(gradedQuotMk (linearFormSubmodule a k)).map_castPiece, GradedP2Module.actPow_zero])
  have hchi := ThreeTermComplex.eulerChar_ses hses
    (isFiniteCohomology_twistedPoly (k - 1))
    (isFiniteCohomology_twistedPoly k)
    (isFiniteCohomology_quotLinear ha k)
  have h1 := two_mul_eulerChar_twistedPoly (k - 1)
  have h2 := two_mul_eulerChar_twistedPoly k
  change (cechComplex (gradedQuot (linearFormSubmodule a k))).eulerChar = k + 1
  linarith

/-! ### Part 4: Modules supported in `D(X₀ X₁ X₂)` -/

private lemma castPiece_actHomog (M : GradedP2Module) (d : ℕ) (P : MvPolynomial (Fin 3) ℂ)
    {k k' : ℤ} (h : k = k') (x : M.piece k) :
    M.actHomog d P k' (M.castPiece h x) =
      M.castPiece (by rw [h]) (M.actHomog d P k x) := by
  subst h; rfl

private lemma actHomog_actPow_comm (M : GradedP2Module) {d : ℕ} {P : MvPolynomial (Fin 3) ℂ}
    (hP : P.IsHomogeneous d) (j : Fin 3) (r : ℕ) (k : ℤ) (y : M.piece k) :
    M.actHomog d P (k + r) (M.actPow j r k y) =
      M.castPiece (by omega) (M.actPow j r (k + d) (M.actHomog d P k y)) := by
  induction r with
  | zero =>
    simp only [GradedP2Module.actPow_zero]
    rw [castPiece_actHomog, GradedP2Module.castPiece_trans]
  | succ r ihr =>
    rw [GradedP2Module.actPow_succ, castPiece_actHomog]
    have hcomm1 := congrArg (M.castPiece (show (k + r) + d + 1 = k + (r + 1 : ℕ) + d by
      push_cast; omega)) (M.actHomog_act_comm hP j (k + r) (M.actPow j r k y))
    simp only [GradedP2Module.castPiece_trans] at hcomm1
    rw [← hcomm1, ihr, GradedP2Module.castPiece_act, GradedP2Module.actPow_succ,
      GradedP2Module.castPiece_trans, GradedP2Module.castPiece_trans]

private lemma inv_pow_rel (M : GradedP2Module) (i j : Fin 3)
    {N : ℕ} {Q : MvPolynomial (Fin 3) ℂ} (hQ : Q.IsHomogeneous N)
    (hrel : ∀ (k : ℤ) (x : M.piece k),
      M.castPiece (by push_cast; omega) (M.actPow i (N + 1) k x) =
        M.act j (k + N) (M.actHomog N Q k x))
    (m : ℕ) (k : ℤ) (x : M.piece k) :
    M.castPiece (show k + (m * (N + 1) : ℕ) = (k + (m * N : ℕ)) + m by push_cast; ring)
        (M.actPow i (m * (N + 1)) k x) =
      M.actPow j m (k + (m * N : ℕ)) (M.actHomog (m * N) (Q ^ m) k x) := by
  induction m with
  | zero =>
    have h0 : M.actPow i (0 * (N + 1)) k x = M.castPiece (by simp) x := by
      rw [M.actPow_congr i (Nat.zero_mul _), GradedP2Module.actPow_zero,
        GradedP2Module.castPiece_trans]
    have h0' : M.actHomog (0 * N) (Q ^ 0) k x = M.castPiece (by simp) x := by
      have hcongr : ∀ {a b : ℕ} (hab : a = b) (R : MvPolynomial (Fin 3) ℂ),
          M.actHomog a R k x = M.castPiece (by subst hab; rfl) (M.actHomog b R k x) := by
        intro a b hab; subst hab; intro _; rfl
      rw [hcongr (Nat.zero_mul N), pow_zero,
        show (1 : MvPolynomial (Fin 3) ℂ) = MvPolynomial.monomial 0 1 from rfl,
        M.actHomog_monomial 0 0 1 (by simp), one_smul]
      change M.castPiece _ (M.actMonom 0 0 0 k x) = _
      rw [GradedP2Module.actMonom_apply]
      simp only [GradedP2Module.actPow_zero, GradedP2Module.castPiece_trans]
    rw [h0, h0', GradedP2Module.actPow_zero, GradedP2Module.castPiece_trans]
  | succ m ih =>
    have hmul : M.castPiece (show k + ((m + 1) * (N + 1) : ℕ) =
        (k + ((m + 1) * N : ℕ)) + (m + 1 : ℕ) by push_cast; ring)
        (M.actPow i ((m + 1) * (N + 1)) k x) =
        M.castPiece (show (k + (m * (N + 1) : ℕ)) + (N + 1 : ℕ) =
            (k + ((m + 1) * N : ℕ)) + (m + 1 : ℕ) by push_cast; ring)
          (M.actPow i (N + 1) (k + (m * (N + 1) : ℕ)) (M.actPow i (m * (N + 1)) k x)) := by
      rw [M.actPow_congr i (show (m + 1) * (N + 1) = m * (N + 1) + (N + 1) by ring),
        M.actPow_add, GradedP2Module.castPiece_trans, GradedP2Module.castPiece_trans]
    have hr := congrArg (M.castPiece (show (k + (m * (N + 1) : ℕ)) + N + 1 =
        (k + ((m + 1) * N : ℕ)) + (m + 1 : ℕ) by push_cast; ring))
      (hrel (k + (m * (N + 1) : ℕ)) (M.actPow i (m * (N + 1)) k x))
    simp only [GradedP2Module.castPiece_trans] at hr
    have ih' := congrArg (M.castPiece (show (k + (m * N : ℕ)) + m =
        k + (m * (N + 1) : ℕ) by push_cast; ring)) ih
    simp only [GradedP2Module.castPiece_trans, GradedP2Module.castPiece_refl] at ih'
    have hQm : (Q ^ m).IsHomogeneous (m * N) := by
      have := hQ.pow m; rwa [mul_comm] at this
    have hQmul := M.actHomog_mul hQ hQm k x
    rw [show Q * Q ^ m = Q ^ (m + 1) by rw [pow_succ']] at hQmul
    have hcongr_h : ∀ {a b : ℕ} (hab : a = b) (R : MvPolynomial (Fin 3) ℂ),
        M.actHomog a R k x = M.castPiece (by subst hab; rfl) (M.actHomog b R k x) := by
      intro a b hab; subst hab; intro _; rfl
    have hQmul' := congrArg (M.castPiece (show k + (N + m * N : ℕ) =
        (k + (m * N : ℕ)) + N by push_cast; ring)) hQmul
    simp only [GradedP2Module.castPiece_trans, GradedP2Module.castPiece_refl] at hQmul'
    rw [hcongr_h (show N + m * N = (m + 1) * N by ring) (Q ^ (m + 1)),
      GradedP2Module.castPiece_trans] at hQmul'
    rw [hmul, hr, ih', castPiece_actHomog, GradedP2Module.castPiece_act,
      GradedP2Module.castPiece_trans, actHomog_actPow_comm M hQ j m,
      GradedP2Module.castPiece_act, GradedP2Module.castPiece_trans, ← hQmul',
      GradedP2Module.castPiece_actPow, GradedP2Module.castPiece_act,
      GradedP2Module.castPiece_trans, GradedP2Module.actPow_succ]

private lemma res12_bijective_of_inv (M : GradedP2Module) (i j : Fin 3)
    {N : ℕ} {Q : MvPolynomial (Fin 3) ℂ} (hQ : Q.IsHomogeneous N)
    (hrel : ∀ (k : ℤ) (x : M.piece k),
      M.castPiece (by push_cast; omega) (M.actPow i (N + 1) k x) =
        M.act j (k + N) (M.actHomog N Q k x)) :
    Function.Bijective (res12 M i j) := by
  have hpow := inv_pow_rel M i j hQ hrel
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a
    induction a using Quotient.ind with | _ p =>
    intro h0
    change res12 M i j (GradedLoc.mk (T := step1 M i) p.1 p.2) =
      GradedLoc.mk (T := step2 M i j) 0 0 at h0
    rw [res12_mk, GradedLoc.mk_eq_iff] at h0
    rcases h0 with ⟨K, hpK, _, hK⟩
    simp only [map_zero, shiftTo_apply, iterStep_step2, GradedP2Module.castPiece_actPow,
      GradedP2Module.castPiece_trans] at hK
    have hK0 : M.actPow j K ((p.1 * 1 : ℕ) + (K - p.1 : ℕ))
        (M.actPow i (K - p.1) (p.1 * 1 : ℕ) p.2) = 0 := by
      have hcomm : M.actPow j K ((p.1 * 1 : ℕ) + (K - p.1 : ℕ))
          (M.actPow i (K - p.1) (p.1 * 1 : ℕ) p.2) =
          M.castPiece (by push_cast; omega)
            (M.actPow j (K - p.1) (((p.1 * 1 : ℕ) + p.1) + (K - p.1 : ℕ))
              (M.actPow i (K - p.1) ((p.1 * 1 : ℕ) + p.1) (M.actPow j p.1 (p.1 * 1 : ℕ) p.2))) := by
        rw [M.actPow_comm i j (K - p.1) p.1, GradedP2Module.castPiece_actPow,
          M.actPow_congr j (show K = p.1 + (K - p.1) by omega), M.actPow_add j p.1 (K - p.1),
          GradedP2Module.castPiece_trans, GradedP2Module.castPiece_trans]
      rw [hcomm]
      have hK' := congrArg (M.castPiece (show ((K * 2 : ℕ) : ℤ) =
        ((p.1 * 1 : ℕ) : ℤ) + (K - p.1 : ℕ) + K by push_cast; omega)) hK
      simpa only [GradedP2Module.castPiece_trans, map_zero] using hK'
    have hQK : (Q ^ K).IsHomogeneous (K * N) := by
      have := hQ.pow K; rwa [mul_comm] at this
    have hmulQ := congrArg (M.actHomog (K * N) (Q ^ K) _) hK0
    rw [map_zero, actHomog_actPow_comm M hQK j K] at hmulQ
    have hKpow : M.actPow i (K * (N + 1)) ((p.1 * 1 : ℕ) + (K - p.1 : ℕ))
        (M.actPow i (K - p.1) (p.1 * 1 : ℕ) p.2) = 0 := by
      have hp := hpow K ((p.1 * 1 : ℕ) + (K - p.1 : ℕ))
        (M.actPow i (K - p.1) (p.1 * 1 : ℕ) p.2)
      have h0' := congrArg (M.castPiece (show
          ((((p.1 * 1 : ℕ) : ℤ) + (K - p.1 : ℕ)) + K) + (K * N : ℕ) =
          ((((p.1 * 1 : ℕ) : ℤ) + (K - p.1 : ℕ)) + (K * N : ℕ)) + K by push_cast; ring)) hmulQ
      simp only [GradedP2Module.castPiece_trans, GradedP2Module.castPiece_refl, map_zero] at h0'
      rw [h0'] at hp
      have hp' := congrArg (M.castPiece (show
          ((((p.1 * 1 : ℕ) : ℤ) + (K - p.1 : ℕ)) + (K * N : ℕ)) + K =
          (((p.1 * 1 : ℕ) : ℤ) + (K - p.1 : ℕ)) + (K * (N + 1) : ℕ) by push_cast; ring)) hp
      simpa only [GradedP2Module.castPiece_trans, GradedP2Module.castPiece_refl, map_zero] using hp'
    change GradedLoc.mk (T := step1 M i) p.1 p.2 = GradedLoc.mk (T := step1 M i) 0 0
    rw [GradedLoc.mk_eq_iff]
    refine ⟨K + K * (N + 1), by omega, Nat.zero_le _, ?_⟩
    simp only [map_zero, shiftTo_apply, iterStep_step1, GradedP2Module.castPiece_trans]
    rw [M.actPow_congr i (show K + K * (N + 1) - p.1 = (K - p.1) + K * (N + 1) by omega),
      M.actPow_add, hKpow, map_zero, map_zero, map_zero]
  · intro b
    induction b using Quotient.ind with | _ q =>
    let r := q.1
    let R := r * (N + 2)
    have hrR : r ≤ R := by dsimp [R]; nlinarith
    have hreq : R - r = r * (N + 1) := Nat.sub_eq_of_eq_add (by dsimp [R]; ring)
    let num : M.piece (R * 1 : ℕ) :=
      M.castPiece (by dsimp [R]; ring) (M.actHomog (r * N) (Q ^ r) (r * 2 : ℕ) q.2)
    refine ⟨GradedLoc.mk (T := step1 M i) R num, ?_⟩
    change res12 M i j (GradedLoc.mk (T := step1 M i) R num) =
      GradedLoc.mk (T := step2 M i j) r q.2
    rw [res12_mk, GradedLoc.mk_eq_iff]
    refine ⟨R, le_rfl, hrR, ?_⟩
    simp only [shiftTo_refl, shiftTo_apply, iterStep_step2, GradedP2Module.castPiece_trans]
    dsimp only [num]
    rw [GradedP2Module.castPiece_actPow, GradedP2Module.castPiece_trans]
    have hsplit_j : M.actPow j R ((r * 2 : ℕ) + (r * N : ℕ))
        (M.actHomog (r * N) (Q ^ r) (r * 2 : ℕ) q.2) =
        M.castPiece (by rw [hreq]; dsimp [R]; ring)
          (M.actPow j (R - r) (((r * 2 : ℕ) + (r * N : ℕ)) + r)
            (M.actPow j r ((r * 2 : ℕ) + (r * N : ℕ))
              (M.actHomog (r * N) (Q ^ r) (r * 2 : ℕ) q.2))) := by
      rw [M.actPow_congr j (show R = r + (R - r) by omega), M.actPow_add,
        GradedP2Module.castPiece_trans]
    rw [hsplit_j, ← hpow r (r * 2 : ℕ) q.2, GradedP2Module.castPiece_actPow,
      GradedP2Module.castPiece_trans, GradedP2Module.castPiece_trans,
      M.actPow_congr i hreq, GradedP2Module.castPiece_actPow, GradedP2Module.castPiece_trans]

private lemma res12'_bijective_of_inv (M : GradedP2Module) (i j : Fin 3)
    {N : ℕ} {Q : MvPolynomial (Fin 3) ℂ} (hQ : Q.IsHomogeneous N)
    (hrel : ∀ (k : ℤ) (x : M.piece k),
      M.castPiece (by push_cast; omega) (M.actPow j (N + 1) k x) =
        M.act i (k + N) (M.actHomog N Q k x)) :
    Function.Bijective (res12' M i j) := by
  let sw : GradedLoc M 2 (step2 M j i) ≃ₗ[ℂ] GradedLoc M 2 (step2 M i j) := by
    have hstep : ∀ k x, step2 M j i k x = step2 M i j k x := fun k x ↦ by
      rw [step2_apply, step2_apply, M.act_comm j i]
    have hiter : ∀ (n : ℕ) (k : ℤ) (x : M.piece k),
        iterStep M 2 (step2 M j i) n k x = iterStep M 2 (step2 M i j) n k x := by
      intro n; induction n with
      | zero => intro _ _; rfl
      | succ n ih => intro k x; rw [iterStep_succ, iterStep_succ, ih, hstep]
    have hsh : ∀ {r N' : ℕ} (h : r ≤ N') (x : M.piece (r * 2 : ℕ)),
        shiftTo M 2 (step2 M j i) h x = shiftTo M 2 (step2 M i j) h x := fun h x ↦ by
      rw [shiftTo_apply, shiftTo_apply, hiter]
    exact
      { toFun := Quotient.lift (fun p ↦ GradedLoc.mk (T := step2 M i j) p.1 p.2)
          fun p q ⟨K, h1, h2, h⟩ ↦ GradedLoc.mk_eq_iff.mpr ⟨K, h1, h2, by rw [← hsh, ← hsh, h]⟩,
        invFun := Quotient.lift (fun p ↦ GradedLoc.mk (T := step2 M j i) p.1 p.2)
          fun p q ⟨K, h1, h2, h⟩ ↦ GradedLoc.mk_eq_iff.mpr ⟨K, h1, h2, by rw [hsh, hsh, h]⟩,
        left_inv := fun a ↦ by induction a using Quotient.ind with | _ p => rfl,
        right_inv := fun a ↦ by induction a using Quotient.ind with | _ p => rfl,
        map_add' := fun a b ↦ by
          induction a using Quotient.ind with | _ a =>
          induction b using Quotient.ind with | _ b =>
          change GradedLoc.mk (T := step2 M i j) (max a.1 b.1) _ =
            GradedLoc.mk (T := step2 M i j) a.1 a.2 + GradedLoc.mk (T := step2 M i j) b.1 b.2
          rw [GradedLoc.add_mk, hsh, hsh],
        map_smul' := fun c a ↦ by induction a using Quotient.ind with | _ a => rfl }
  have hcomp : (res12' M i j : GradedLoc M 1 (step1 M j) → GradedLoc M 2 (step2 M i j)) =
      sw ∘ res12 M j i := funext fun x ↦ by
    induction x using Quotient.ind with | _ p => rfl
  rw [hcomp]
  exact sw.bijective.comp (res12_bijective_of_inv M j i hQ hrel)

private lemma res23_bijective_of_inv (M : GradedP2Module) (i j l : Fin 3)
    (hijl : ({i, j, l} : Finset (Fin 3)) = Finset.univ)
    {N : ℕ} {Q : MvPolynomial (Fin 3) ℂ} (hQ : Q.IsHomogeneous N)
    (hrel : ∀ (k : ℤ) (x : M.piece k),
      M.castPiece (by push_cast; omega) (M.actPow i (N + 1) k x) =
        M.act l (k + N) (M.actHomog N Q k x))
    (h12 : Function.Bijective (res12 M i j))
    (h12' : Function.Bijective (res12 M i l)) :
    Function.Bijective (res23 M i j l hijl) := by
  have _ := h12
  have _ := h12'
  have hpow := inv_pow_rel M i l hQ hrel
  have hperm : ∀ (n : ℕ) (d : ℤ) (x : M.piece d),
      M.actMonom n n n d x = M.castPiece (by push_cast; omega)
        (M.actPow l n ((d + n) + n) (M.actPow j n (d + n) (M.actPow i n d x))) := by
    intro n d x
    have h012 : ∀ y : M.piece d,
        M.actMonom n n n d y = M.castPiece (by push_cast; omega)
          (M.actPow 2 n ((d + n) + n) (M.actPow 1 n (d + n) (M.actPow 0 n d y))) := fun y ↦ by
      rw [GradedP2Module.actMonom_apply]
    fin_cases i <;> fin_cases j <;> fin_cases l <;>
      try (exfalso; revert hijl; decide)
    · exact h012 x
    · rw [h012 x]; change _ = M.castPiece _ (M.actPow 1 n _ (M.actPow 2 n _ (M.actPow 0 n _ x)))
      rw [M.actPow_comm 1 2 n n, GradedP2Module.castPiece_trans]
    · rw [h012 x]; change _ = M.castPiece _ (M.actPow 2 n _ (M.actPow 0 n _ (M.actPow 1 n _ x)))
      rw [M.actPow_comm 0 1 n n, GradedP2Module.castPiece_actPow, GradedP2Module.castPiece_trans]
    · rw [h012 x]; change _ = M.castPiece _ (M.actPow 0 n _ (M.actPow 2 n _ (M.actPow 1 n _ x)))
      rw [M.actPow_comm 0 2 n n, GradedP2Module.castPiece_trans, M.actPow_comm 0 1 n n,
        GradedP2Module.castPiece_actPow, GradedP2Module.castPiece_trans]
    · rw [h012 x]; change _ = M.castPiece _ (M.actPow 1 n _ (M.actPow 0 n _ (M.actPow 2 n _ x)))
      rw [M.actPow_comm 0 2 n n, GradedP2Module.castPiece_actPow, GradedP2Module.castPiece_trans,
        M.actPow_comm 1 2 n n, GradedP2Module.castPiece_trans]
    · rw [h012 x]; change _ = M.castPiece _ (M.actPow 0 n _ (M.actPow 1 n _ (M.actPow 2 n _ x)))
      rw [M.actPow_comm 1 2 n n, GradedP2Module.castPiece_actPow, GradedP2Module.castPiece_trans,
        M.actPow_comm 0 2 n n, GradedP2Module.castPiece_trans, M.actPow_comm 0 1 n n,
        GradedP2Module.castPiece_actPow, GradedP2Module.castPiece_trans]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a
    induction a using Quotient.ind with | _ p =>
    intro h0
    change res23 M i j l hijl (GradedLoc.mk (T := step2 M i j) p.1 p.2) =
      GradedLoc.mk (T := step3 M) 0 0 at h0
    rw [res23_mk, GradedLoc.mk_eq_iff] at h0
    rcases h0 with ⟨K, hpK, _, hK⟩
    simp only [map_zero, shiftTo_apply, iterStep_step3, GradedP2Module.castPiece_actMonom,
      GradedP2Module.castPiece_trans] at hK
    rw [hperm (K - p.1)] at hK
    simp only [GradedP2Module.castPiece_trans] at hK
    have hK0 : M.actPow l K (((p.1 * 2 : ℕ) + (K - p.1 : ℕ)) + (K - p.1 : ℕ))
        (M.actPow j (K - p.1) ((p.1 * 2 : ℕ) + (K - p.1 : ℕ))
          (M.actPow i (K - p.1) (p.1 * 2 : ℕ) p.2)) = 0 := by
      have hcomm : M.actPow l K (((p.1 * 2 : ℕ) + (K - p.1 : ℕ)) + (K - p.1 : ℕ))
          (M.actPow j (K - p.1) ((p.1 * 2 : ℕ) + (K - p.1 : ℕ))
            (M.actPow i (K - p.1) (p.1 * 2 : ℕ) p.2)) =
          M.castPiece (by push_cast; omega)
            (M.actPow l (K - p.1) ((((p.1 * 2 : ℕ) + p.1) + (K - p.1 : ℕ)) + (K - p.1 : ℕ))
              (M.actPow j (K - p.1) (((p.1 * 2 : ℕ) + p.1) + (K - p.1 : ℕ))
                (M.actPow i (K - p.1) ((p.1 * 2 : ℕ) + p.1)
                  (M.actPow l p.1 (p.1 * 2 : ℕ) p.2)))) := by
        rw [M.actPow_comm i l (K - p.1) p.1, GradedP2Module.castPiece_actPow,
          M.actPow_comm j l (K - p.1) p.1, GradedP2Module.castPiece_actPow,
          GradedP2Module.castPiece_actPow, M.actPow_congr l (show K = p.1 + (K - p.1) by omega),
          M.actPow_add l p.1 (K - p.1), GradedP2Module.castPiece_trans,
          GradedP2Module.castPiece_trans, GradedP2Module.castPiece_trans]
      rw [hcomm]
      have hK' := congrArg (M.castPiece (show ((K * 3 : ℕ) : ℤ) =
          ((((p.1 * 2 : ℕ) : ℤ) + (K - p.1 : ℕ)) + (K - p.1 : ℕ)) + K by push_cast; omega)) hK
      simpa only [GradedP2Module.castPiece_trans, map_zero] using hK'
    have hQK : (Q ^ K).IsHomogeneous (K * N) := by
      have := hQ.pow K; rwa [mul_comm] at this
    have hmulQ := congrArg (M.actHomog (K * N) (Q ^ K) _) hK0
    rw [map_zero, actHomog_actPow_comm M hQK l K] at hmulQ
    have hKpow : M.actPow i (K * (N + 1)) (((p.1 * 2 : ℕ) + (K - p.1 : ℕ)) + (K - p.1 : ℕ))
        (M.actPow j (K - p.1) ((p.1 * 2 : ℕ) + (K - p.1 : ℕ))
          (M.actPow i (K - p.1) (p.1 * 2 : ℕ) p.2)) = 0 := by
      have hp := hpow K (((p.1 * 2 : ℕ) + (K - p.1 : ℕ)) + (K - p.1 : ℕ))
        (M.actPow j (K - p.1) ((p.1 * 2 : ℕ) + (K - p.1 : ℕ))
          (M.actPow i (K - p.1) (p.1 * 2 : ℕ) p.2))
      have h0' := congrArg (M.castPiece (show
          (((((p.1 * 2 : ℕ) : ℤ) + (K - p.1 : ℕ)) + (K - p.1 : ℕ)) + K) + (K * N : ℕ) =
          (((((p.1 * 2 : ℕ) : ℤ) + (K - p.1 : ℕ)) + (K - p.1 : ℕ)) + (K * N : ℕ)) + K by
          push_cast; ring)) hmulQ
      simp only [GradedP2Module.castPiece_trans, GradedP2Module.castPiece_refl, map_zero] at h0'
      rw [h0'] at hp
      have hp' := congrArg (M.castPiece (show
          (((((p.1 * 2 : ℕ) : ℤ) + (K - p.1 : ℕ)) + (K - p.1 : ℕ)) + (K * N : ℕ)) + K =
          ((((p.1 * 2 : ℕ) : ℤ) + (K - p.1 : ℕ)) + (K - p.1 : ℕ)) + (K * (N + 1) : ℕ) by
          push_cast; ring)) hp
      simpa only [GradedP2Module.castPiece_trans, GradedP2Module.castPiece_refl, map_zero] using hp'
    change GradedLoc.mk (T := step2 M i j) p.1 p.2 = GradedLoc.mk (T := step2 M i j) 0 0
    rw [GradedLoc.mk_eq_iff]
    refine ⟨K + K * (N + 1), by omega, Nat.zero_le _, ?_⟩
    simp only [map_zero, shiftTo_apply, iterStep_step2, GradedP2Module.castPiece_trans]
    rw [M.actPow_congr i (show K + K * (N + 1) - p.1 = (K - p.1) + K * (N + 1) by omega),
      M.actPow_congr j (show K + K * (N + 1) - p.1 = (K - p.1) + K * (N + 1) by omega),
      M.actPow_add i, M.actPow_add j]
    simp only [GradedP2Module.castPiece_actPow, GradedP2Module.castPiece_trans]
    rw [M.actPow_comm j i (K - p.1) (K * (N + 1))]
    simp only [hKpow, map_zero]
  · intro b
    induction b using Quotient.ind with | _ q =>
    let r := q.1
    let R := r * (N + 2)
    have hrR : r ≤ R := by dsimp [R]; nlinarith
    have hreq : R - r = r * (N + 1) := Nat.sub_eq_of_eq_add (by dsimp [R]; ring)
    let num : M.piece (R * 2 : ℕ) :=
      M.castPiece (by dsimp [R]; ring)
        (M.actPow j (r * (N + 1)) ((r * 3 : ℕ) + (r * N : ℕ))
          (M.actHomog (r * N) (Q ^ r) (r * 3 : ℕ) q.2))
    refine ⟨GradedLoc.mk (T := step2 M i j) R num, ?_⟩
    change res23 M i j l hijl (GradedLoc.mk (T := step2 M i j) R num) =
      GradedLoc.mk (T := step3 M) r q.2
    rw [res23_mk, GradedLoc.mk_eq_iff]
    refine ⟨R, le_rfl, hrR, ?_⟩
    simp only [shiftTo_refl, shiftTo_apply, iterStep_step3, GradedP2Module.castPiece_trans]
    dsimp only [num]
    rw [GradedP2Module.castPiece_actPow, GradedP2Module.castPiece_trans, hperm (R - r),
      GradedP2Module.castPiece_trans]
    have hsplit_l : M.actPow l R (((r * 3 : ℕ) + (r * N : ℕ)) + (r * (N + 1) : ℕ))
        (M.actPow j (r * (N + 1)) ((r * 3 : ℕ) + (r * N : ℕ))
          (M.actHomog (r * N) (Q ^ r) (r * 3 : ℕ) q.2)) =
        M.castPiece (by rw [hreq]; dsimp [R]; ring)
          (M.actPow l (R - r) ((((r * 3 : ℕ) + (r * N : ℕ)) + r) + (r * (N + 1) : ℕ))
            (M.actPow j (r * (N + 1)) (((r * 3 : ℕ) + (r * N : ℕ)) + r)
              (M.actPow l r ((r * 3 : ℕ) + (r * N : ℕ))
                (M.actHomog (r * N) (Q ^ r) (r * 3 : ℕ) q.2)))) := by
      rw [M.actPow_congr l (show R = r + (R - r) by omega), M.actPow_add l,
        M.actPow_comm l j r (r * (N + 1)), GradedP2Module.castPiece_actPow,
        GradedP2Module.castPiece_trans, GradedP2Module.castPiece_trans]
    rw [hsplit_l, ← hpow r (r * 3 : ℕ) q.2, GradedP2Module.castPiece_actPow,
      GradedP2Module.castPiece_actPow, GradedP2Module.castPiece_trans,
      GradedP2Module.castPiece_trans]
    simp only [M.actPow_congr i hreq, M.actPow_congr j hreq, GradedP2Module.castPiece_actPow,
      GradedP2Module.castPiece_trans]

/-- The constant Čech complex `(V × V × V) → (V × V × V) → V` on a vector space `V`. -/
private def constComplex (V : Type) [AddCommGroup V] [Module ℂ V] : ThreeTermComplex where
  C0 := V × V × V
  C1 := V × V × V
  C2 := V
  d0 :=
    { toFun := fun s ↦ (s.2.1 - s.1, s.2.2 - s.1, s.2.2 - s.2.1),
      map_add' := fun a b ↦ Prod.ext
        (by change (a.2.1 + b.2.1) - (a.1 + b.1) = (a.2.1 - a.1) + (b.2.1 - b.1); abel)
        (Prod.ext
          (by change (a.2.2 + b.2.2) - (a.1 + b.1) = (a.2.2 - a.1) + (b.2.2 - b.1); abel)
          (by
            change (a.2.2 + b.2.2) - (a.2.1 + b.2.1) = (a.2.2 - a.2.1) + (b.2.2 - b.2.1)
            abel)),
      map_smul' := fun c a ↦ Prod.ext (by simp [smul_sub])
        (Prod.ext (by simp [smul_sub]) (by simp [smul_sub])) }
  d1 :=
    { toFun := fun t ↦ t.2.2 - t.2.1 + t.1,
      map_add' := fun a b ↦ by
        change (a.2.2 + b.2.2) - (a.2.1 + b.2.1) + (a.1 + b.1) =
          (a.2.2 - a.2.1 + a.1) + (b.2.2 - b.2.1 + b.1)
        abel,
      map_smul' := fun c a ↦ by simp [smul_sub, smul_add] }
  d1_comp_d0 := LinearMap.ext fun s ↦ by
    change (s.2.2 - s.2.1) - (s.2.2 - s.1) + (s.2.1 - s.1) = 0; abel

/-- If every coordinate `X_i` becomes invertible in `M` on every other coordinate chart `D(X_j)`,
and `(M_{X₂})_0` is finite-dimensional, then `C•(M)` has finite cohomology with
`H⁰ ≃ (M_{X₂})_0`, `H¹ = H² = 0`, and `χ(C•(M)) = dim_ℂ (M_{X₂})_0`. -/
theorem cechComplex_supported_Dxyz (M : GradedP2Module)
    (hinv : ∀ i j : Fin 3, ∃ (N : ℕ) (Q : MvPolynomial (Fin 3) ℂ), Q.IsHomogeneous N ∧
      ∀ (k : ℤ) (x : M.piece k),
        M.castPiece (by push_cast; omega) (M.actPow j (N + 1) k x) =
          M.act i (k + N) (M.actHomog N Q k x))
    (hfin : FiniteDimensional ℂ (GradedLoc M 1 (step1 M 2))) :
    (cechComplex M).IsFiniteCohomology ∧
      (cechComplex M).eulerChar = Module.finrank ℂ (GradedLoc M 1 (step1 M 2)) := by
  have hb12 : ∀ i j : Fin 3, Function.Bijective (res12 M i j) := fun i j ↦ by
    obtain ⟨N, Q, hQ, hrel⟩ := hinv j i
    exact res12_bijective_of_inv M i j hQ hrel
  have hb12' : ∀ i j : Fin 3, Function.Bijective (res12' M i j) := fun i j ↦ by
    obtain ⟨N, Q, hQ, hrel⟩ := hinv i j
    exact res12'_bijective_of_inv M i j hQ hrel
  have hb23 : ∀ (i j l : Fin 3) (hijl : ({i, j, l} : Finset (Fin 3)) = Finset.univ),
      Function.Bijective (res23 M i j l hijl) := fun i j l hijl ↦ by
    obtain ⟨N, Q, hQ, hrel⟩ := hinv l i
    exact res23_bijective_of_inv M i j l hijl hQ hrel (hb12 i j) (hb12 i l)
  let V := GradedLoc M 3 (step3 M)
  let e01 : GradedLoc M 2 (step2 M 0 1) ≃ₗ[ℂ] V :=
    LinearEquiv.ofBijective (res23 M 0 1 2 (by decide)) (hb23 0 1 2 (by decide))
  let e02 : GradedLoc M 2 (step2 M 0 2) ≃ₗ[ℂ] V :=
    LinearEquiv.ofBijective (res23 M 0 2 1 (by decide)) (hb23 0 2 1 (by decide))
  let e12 : GradedLoc M 2 (step2 M 1 2) ≃ₗ[ℂ] V :=
    LinearEquiv.ofBijective (res23 M 1 2 0 (by decide)) (hb23 1 2 0 (by decide))
  let e0 : GradedLoc M 1 (step1 M 0) ≃ₗ[ℂ] V :=
    (LinearEquiv.ofBijective (res12 M 0 1) (hb12 0 1)).trans e01
  let e1 : GradedLoc M 1 (step1 M 1) ≃ₗ[ℂ] V :=
    (LinearEquiv.ofBijective (res12' M 0 1) (hb12' 0 1)).trans e01
  let e2 : GradedLoc M 1 (step1 M 2) ≃ₗ[ℂ] V :=
    (LinearEquiv.ofBijective (res12' M 0 2) (hb12' 0 2)).trans e02
  have h0_eq : ∀ x : GradedLoc M 1 (step1 M 0), e02 (res12 M 0 2 x) = e0 x := fun x ↦ by
    induction x using Quotient.ind with | _ p =>
    change res23 M 0 2 1 (by decide) (res12 M 0 2 (GradedLoc.mk _ p.2)) =
      res23 M 0 1 2 (by decide) (res12 M 0 1 (GradedLoc.mk _ p.2))
    simp only [res12_mk, res23_mk, GradedP2Module.castPiece_actPow, GradedP2Module.castPiece_trans]
    congr 1; rw [M.actPow_comm 1 2 p.1 p.1, GradedP2Module.castPiece_trans]
  have h1_eq : ∀ x : GradedLoc M 1 (step1 M 1), e12 (res12 M 1 2 x) = e1 x := fun x ↦ by
    induction x using Quotient.ind with | _ p =>
    change res23 M 1 2 0 (by decide) (res12 M 1 2 (GradedLoc.mk _ p.2)) =
      res23 M 0 1 2 (by decide) (res12' M 0 1 (GradedLoc.mk _ p.2))
    simp only [res12_mk, res12'_mk, res23_mk, GradedP2Module.castPiece_actPow,
      GradedP2Module.castPiece_trans]
    congr 1; rw [M.actPow_comm 0 2 p.1 p.1, GradedP2Module.castPiece_trans]
  have h2_eq : ∀ x : GradedLoc M 1 (step1 M 2), e12 (res12' M 1 2 x) = e2 x := fun x ↦ by
    induction x using Quotient.ind with | _ p =>
    change res23 M 1 2 0 (by decide) (res12' M 1 2 (GradedLoc.mk _ p.2)) =
      res23 M 0 2 1 (by decide) (res12' M 0 2 (GradedLoc.mk _ p.2))
    simp only [res12'_mk, res23_mk, GradedP2Module.castPiece_actPow, GradedP2Module.castPiece_trans]
    congr 1; rw [M.actPow_comm 0 1 p.1 p.1, GradedP2Module.castPiece_trans]
  let iso : ThreeTermComplex.Iso (cechComplex M) (constComplex V) :=
    { e0 := e0.prodCongr (e1.prodCongr e2),
      e1 := e01.prodCongr (e02.prodCongr e12),
      e2 := LinearEquiv.refl ℂ V,
      comm0 := fun s ↦ by
        rw [cechComplex_d0_apply]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · change e01 (res12' M 0 1 s.2.1 - res12 M 0 1 s.1) = e1 s.2.1 - e0 s.1
          rw [map_sub]; rfl
        · change e02 (res12' M 0 2 s.2.2 - res12 M 0 2 s.1) = e2 s.2.2 - e0 s.1
          rw [map_sub, h0_eq]; rfl
        · change e12 (res12' M 1 2 s.2.2 - res12 M 1 2 s.2.1) = e2 s.2.2 - e1 s.2.1
          rw [map_sub, h1_eq, h2_eq],
      comm1 := fun t ↦ by
        rw [cechComplex_d1_apply]; rfl }
  let h0Equiv : (constComplex V).H0 ≃ₗ[ℂ] V :=
    { toFun := fun s ↦ s.val.1,
      invFun := fun v ↦ ⟨(v, v, v), by
        change (constComplex V).d0 (v, v, v) = 0
        exact Prod.ext (sub_self v) (Prod.ext (sub_self v) (sub_self v))⟩,
      map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl,
      left_inv := fun s ↦ Subtype.ext (by
        have hker := LinearMap.mem_ker.mp s.property
        have h1 : s.val.2.1 = s.val.1 := sub_eq_zero.mp (congrArg Prod.fst hker)
        have h2 : s.val.2.2 = s.val.1 := sub_eq_zero.mp (congrArg (fun p ↦ p.2.1) hker)
        exact Prod.ext rfl (Prod.ext h1.symm h2.symm)),
      right_inv := fun _ ↦ rfl }
  have h1Sub : Subsingleton (constComplex V).H1 := ⟨fun x y ↦ by
    suffices h0 : ∀ z : (constComplex V).H1, z = 0 from (h0 x).trans (h0 y).symm
    intro z; obtain ⟨⟨⟨a, b, c⟩, hker⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [Submodule.Quotient.mk_eq_zero]
    have hc : c - b + a = 0 := LinearMap.mem_ker.mp hker
    refine ⟨(0, a, b), ?_⟩
    change (a - 0, b - 0, b - a) = (a, b, c)
    exact Prod.ext (sub_zero a) (Prod.ext (sub_zero b)
      (eq_of_sub_eq_zero (by rw [show b - a - c = -(c - b + a) by abel, hc, neg_zero])))⟩
  have h2Sub : Subsingleton (constComplex V).H2 := ⟨fun x y ↦ by
    suffices h0 : ∀ z : (constComplex V).H2, z = 0 from (h0 x).trans (h0 y).symm
    intro z; obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨(v, 0, 0), by change 0 - 0 + v = v; abel⟩⟩
  have hVfin : FiniteDimensional ℂ V := e2.finiteDimensional
  have hfinSub : ∀ {W : Type} [AddCommGroup W] [Module ℂ W],
      Subsingleton W → FiniteDimensional ℂ W :=
    fun _ ↦ Module.Finite.of_surjective (0 : (Fin 0 → ℂ) →ₗ[ℂ] _)
      (fun x ↦ ⟨0, Subsingleton.elim _ _⟩)
  have hfrSub : ∀ {W : Type} [AddCommGroup W] [Module ℂ W],
      Subsingleton W → Module.finrank ℂ W = 0 :=
    fun _ ↦ Module.finrank_zero_of_subsingleton
  have hCfin : (constComplex V).IsFiniteCohomology :=
    ⟨h0Equiv.symm.finiteDimensional, hfinSub h1Sub, hfinSub h2Sub⟩
  refine ⟨iso.isFiniteCohomology_iff.mpr hCfin, ?_⟩
  rw [iso.eulerChar_eq, ThreeTermComplex.eulerChar_def, h0Equiv.finrank_eq,
    hfrSub h1Sub, hfrSub h2Sub, e2.finrank_eq]
  simp

end Projectivization

end

public section

namespace Projectivization

/-! ### Part 5: Graded Serre Duality injection `Dual ℂ H²(M) ↪ GradedP2Hom M S(-3)` -/

private lemma cechComplex_d1_tuple (M : GradedP2Module)
    (a : GradedLoc M 2 (step2 M 0 1)) (b : GradedLoc M 2 (step2 M 0 2))
    (c : GradedLoc M 2 (step2 M 1 2)) :
    (cechComplex M).d1 (a, b, c) =
      res23 M 1 2 0 (by decide) c - res23 M 0 2 1 (by decide) b +
        res23 M 0 1 2 (by decide) a :=
  cechComplex_d1_apply M (a, b, c)

private lemma res23_mem_range_d1 (M : GradedP2Module) (i j l : Fin 3)
    (hijl : ({i, j, l} : Finset (Fin 3)) = Finset.univ)
    (t : GradedLoc M 2 (step2 M i j)) :
    res23 M i j l hijl t ∈ LinearMap.range (cechComplex M).d1 := by
  have hpair : ∀ (a b c : Fin 3) (habc : ({a, b, c} : Finset (Fin 3)) = Finset.univ)
      (hba : ({b, a, c} : Finset (Fin 3)) = Finset.univ) (u : GradedLoc M 2 (step2 M a b)),
      ∃ v : GradedLoc M 2 (step2 M b a), res23 M b a c hba v = res23 M a b c habc u := by
    intro a b c habc hba u
    induction u using Quotient.ind with | _ p =>
    exact ⟨GradedLoc.mk (T := step2 M b a) p.1 p.2, rfl⟩
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    try (exfalso; revert hijl; decide)
  · exact ⟨(t, 0, 0), by rw [cechComplex_d1_tuple]; simp; rfl⟩
  · exact ⟨(0, -t, 0), by rw [cechComplex_d1_tuple]; simp; rfl⟩
  · obtain ⟨v, hv⟩ := hpair 1 0 2 (by decide) (by decide) t
    exact ⟨(v, 0, 0), by rw [cechComplex_d1_tuple]; simp [hv]; rfl⟩
  · exact ⟨(0, 0, t), by rw [cechComplex_d1_tuple]; simp; rfl⟩
  · obtain ⟨v, hv⟩ := hpair 2 0 1 (by decide) (by decide) t
    exact ⟨(0, -v, 0), by rw [cechComplex_d1_tuple]; simp [hv]; rfl⟩
  · obtain ⟨v, hv⟩ := hpair 2 1 0 (by decide) (by decide) t
    exact ⟨(0, 0, v), by rw [cechComplex_d1_tuple]; simp [hv]; rfl⟩

private noncomputable def evalH2 (M : GradedP2Module)
    (φ : Module.Dual ℂ (cechComplex M).H2) : GradedLoc M 3 (step3 M) →ₗ[ℂ] ℂ :=
  φ.comp (Submodule.mkQ (LinearMap.range (cechComplex M).d1))

private lemma evalH2_eq_zero_of_mem_range (M : GradedP2Module)
    (φ : Module.Dual ℂ (cechComplex M).H2) {a : GradedLoc M 3 (step3 M)}
    (ha : (a : (cechComplex M).C2) ∈ LinearMap.range (cechComplex M).d1) : evalH2 M φ a = 0 := by
  have h0 : Submodule.mkQ (LinearMap.range (cechComplex M).d1) a = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ha
  change φ (Submodule.mkQ (LinearMap.range (cechComplex M).d1) a) = 0
  rw [h0, map_zero]

private noncomputable def serreDualCoeff (M : GradedP2Module)
    (φ : Module.Dual ℂ (cechComplex M).H2) (k : ℤ) (hk : 3 ≤ k)
    (x : M.piece k) (ab : TriIndex (k - 3).toNat) : ℂ :=
  let m := (k - 3).toNat
  let N := m + 1
  let e := triExp m ab
  evalH2 M φ (GradedLoc.mk (T := step3 M) N
    (M.castPiece (by
      have hsum : e 0 + e 1 + e 2 = m := triExp_sum m ab
      have hm : (m : ℤ) = k - 3 := Int.toNat_of_nonneg (by omega)
      have h0 : e 0 ≤ m := by omega
      have h1 : e 1 ≤ m := by omega
      have h2 : e 2 ≤ m := by omega
      dsimp only [N]
      push_cast; omega)
      (M.actMonom (N - e 0 - 1) (N - e 1 - 1) (N - e 2 - 1) k x)))

private noncomputable def serreDualPiece (M : GradedP2Module)
    (φ : Module.Dual ℂ (cechComplex M).H2) (k : ℤ) :
    M.piece k →ₗ[ℂ] (twistedPoly (-3)).piece k :=
  if hk : 3 ≤ k then
    { toFun := fun x ↦
        let m := (k - 3).toNat
        let p := (homogPolyEquivFun m).symm (serreDualCoeff M φ k hk x)
        ⟨p.val, by rw [show k + (-3) = (m : ℤ) by omega]; exact p.property⟩,
      map_add' := fun x y ↦ Subtype.ext (by
        change ((homogPolyEquivFun _).symm (serreDualCoeff M φ k hk (x + y))).val =
          ((homogPolyEquivFun _).symm (serreDualCoeff M φ k hk x)).val +
          ((homogPolyEquivFun _).symm (serreDualCoeff M φ k hk y)).val
        rw [← Submodule.coe_add, ← map_add]
        congr 2; funext ab
        simp only [serreDualCoeff, Pi.add_apply, map_add]
        rw [← GradedLoc.mk_add_mk_same, map_add]),
      map_smul' := fun c x ↦ Subtype.ext (by
        change ((homogPolyEquivFun _).symm (serreDualCoeff M φ k hk (c • x))).val =
          c • ((homogPolyEquivFun _).symm (serreDualCoeff M φ k hk x)).val
        rw [← SetLike.val_smul, ← map_smul]
        congr 2; funext ab
        simp only [serreDualCoeff, Pi.smul_apply, map_smul]
        rw [← GradedLoc.smul_mk, map_smul]) }
  else 0

private lemma serreDualPiece_val (M : GradedP2Module)
    (φ : Module.Dual ℂ (cechComplex M).H2) (k : ℤ) (hk : 3 ≤ k) (x : M.piece k) :
    (serreDualPiece M φ k x).val =
      ((homogPolyEquivFun (k - 3).toNat).symm (serreDualCoeff M φ k hk x)).val := by
  unfold serreDualPiece; split_ifs; rfl

private lemma serreDualPiece_val_of_lt (M : GradedP2Module)
    (φ : Module.Dual ℂ (cechComplex M).H2) (k : ℤ) (hk : ¬ 3 ≤ k) (x : M.piece k) :
    (serreDualPiece M φ k x).val = 0 := by
  unfold serreDualPiece; split_ifs; rfl

private lemma act_eq_actMonom_0 (M : GradedP2Module) (k : ℤ) (x : M.piece k) :
    M.act 0 k x = M.castPiece (by omega) (M.actMonom 1 0 0 k x) := by
  rw [GradedP2Module.actMonom_apply, M.actPow_succ 0 0]
  simp only [GradedP2Module.actPow_zero, GradedP2Module.castPiece_act,
    GradedP2Module.castPiece_trans, GradedP2Module.castPiece_refl]

private lemma act_eq_actMonom_1 (M : GradedP2Module) (k : ℤ) (x : M.piece k) :
    M.act 1 k x = M.castPiece (by omega) (M.actMonom 0 1 0 k x) := by
  rw [GradedP2Module.actMonom_apply, M.actPow_succ 1 0]
  simp only [GradedP2Module.actPow_zero, GradedP2Module.castPiece_act,
    GradedP2Module.castPiece_trans, GradedP2Module.castPiece_refl]

private lemma act_eq_actMonom_2 (M : GradedP2Module) (k : ℤ) (x : M.piece k) :
    M.act 2 k x = M.castPiece (by omega) (M.actMonom 0 0 1 k x) := by
  rw [GradedP2Module.actMonom_apply, M.actPow_succ 2 0]
  simp only [GradedP2Module.actPow_zero, GradedP2Module.castPiece_act,
    GradedP2Module.castPiece_trans, GradedP2Module.castPiece_refl]

private lemma serreDualPiece_act (M : GradedP2Module)
    (φ : Module.Dual ℂ (cechComplex M).H2) (i : Fin 3) (k : ℤ) (x : M.piece k) :
    serreDualPiece M φ (k + 1) (M.act i k x) =
      (twistedPoly (-3)).act i k (serreDualPiece M φ k x) := by
  by_cases hk1 : 3 ≤ k + 1
  · by_cases hk : 3 ≤ k
    · apply Subtype.ext
      ext e
      rw [twistedPoly_act_val, serreDualPiece_val M φ (k + 1) hk1, serreDualPiece_val M φ k hk]
      set m := (k - 3).toNat
      set m' := (k + 1 - 3).toNat
      have hm' : m' = m + 1 := by omega
      by_cases hdeg : e 0 + e 1 + e 2 = m'
      · let ab' : TriIndex m' := ⟨(⟨e 0, by omega⟩, ⟨e 1, by omega⟩), by dsimp; omega⟩
        have hab' : triExp m' ab' = e := by
          ext t; fin_cases t
          · rfl
          · rfl
          · change m' - e 0 - e 1 = e 2; omega
        have hL : ((homogPolyEquivFun m').symm
            (serreDualCoeff M φ (k + 1) hk1 (M.act i k x))).val.coeff e =
            serreDualCoeff M φ (k + 1) hk1 (M.act i k x) ab' := by
          have := congr_fun ((homogPolyEquivFun m').apply_symm_apply
            (serreDualCoeff M φ (k + 1) hk1 (M.act i k x))) ab'
          rwa [homogPolyEquivFun_apply, hab'] at this
        rw [hL, MvPolynomial.coeff_X_mul']
        by_cases hei : i ∈ e.support
        · simp only [hei, ↓reduceIte]
          have hei_pos : 1 ≤ e i := by
            have := Finsupp.mem_support_iff.mp hei; omega
          let e₀ : Fin 3 →₀ ℕ := e - Finsupp.single i 1
          have he₀_sum : e₀ 0 + e₀ 1 + e₀ 2 = m := by
            fin_cases i <;> simp [e₀] at hei_pos ⊢ <;> omega
          let ab : TriIndex m := ⟨(⟨e₀ 0, by omega⟩, ⟨e₀ 1, by omega⟩), by dsimp; omega⟩
          have hab : triExp m ab = e₀ := by
            ext t; fin_cases t
            · rfl
            · rfl
            · change m - e₀ 0 - e₀ 1 = e₀ 2; omega
          have hR : ((homogPolyEquivFun m).symm (serreDualCoeff M φ k hk x)).val.coeff e₀ =
              serreDualCoeff M φ k hk x ab := by
            have := congr_fun ((homogPolyEquivFun m).apply_symm_apply
              (serreDualCoeff M φ k hk x)) ab
            rwa [homogPolyEquivFun_apply, hab] at this
          rw [hR]
          dsimp only [serreDualCoeff]
          congr 1
          rw [GradedLoc.mk_eq_iff]
          refine ⟨m' + 1, le_rfl, by omega, ?_⟩
          simp only [shiftTo_refl, shiftTo_apply, iterStep_step3,
            GradedP2Module.castPiece_actMonom, GradedP2Module.castPiece_trans]
          have hL_simp :
              M.castPiece (show _ = (((m' + 1) * 3 : ℕ) : ℤ) by
                have h0 := (triExp_sum _ ab'); have h1 : (triExp m' ab') 0 ≤ m' := by omega
                have h2 : (triExp m' ab') 1 ≤ m' := by omega
                have h3 : (triExp m' ab') 2 ≤ m' := by omega
                push_cast; omega)
                (M.actMonom (m' + 1 - (triExp m' ab') 0 - 1) (m' + 1 - (triExp m' ab') 1 - 1)
                  (m' + 1 - (triExp m' ab') 2 - 1) (k + 1) (M.act i k x)) =
              M.castPiece (show _ = (((m' + 1) * 3 : ℕ) : ℤ) by
                have h0 : e 0 ≤ m' := by omega
                have h1 : e 1 ≤ m' := by omega
                have h2 : e 2 ≤ m' := by omega
                push_cast; omega)
                (M.actMonom (m' + 1 - e 0 - 1) (m' + 1 - e 1 - 1) (m' + 1 - e 2 - 1) (k + 1)
                  (M.act i k x)) := by
            have h0 : m' + 1 - (triExp m' ab') 0 - 1 = m' + 1 - e 0 - 1 := by rw [hab']
            have h1 : m' + 1 - (triExp m' ab') 1 - 1 = m' + 1 - e 1 - 1 := by rw [hab']
            have h2 : m' + 1 - (triExp m' ab') 2 - 1 = m' + 1 - e 2 - 1 := by rw [hab']
            have hc : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ : ℕ}, a₁ = a₂ → b₁ = b₂ → c₁ = c₂ →
                ∀ (p₁ : k + 1 + ((a₁ + b₁ + c₁ : ℕ) : ℤ) = (((m' + 1) * 3 : ℕ) : ℤ))
                  (p₂ : k + 1 + ((a₂ + b₂ + c₂ : ℕ) : ℤ) = (((m' + 1) * 3 : ℕ) : ℤ)),
                M.castPiece p₁ (M.actMonom a₁ b₁ c₁ (k + 1) (M.act i k x)) =
                  M.castPiece p₂ (M.actMonom a₂ b₂ c₂ (k + 1) (M.act i k x)) := by
              intro _ _ _ _ _ _ ha hb hc _ _; subst ha; subst hb; subst hc; rfl
            exact hc h0 h1 h2 _ _
          have hR_merge :
              M.castPiece (show _ = (((m' + 1) * 3 : ℕ) : ℤ) by
                have h0 := (triExp_sum _ ab); have h1 : (triExp m ab) 0 ≤ m := by omega
                have h2 : (triExp m ab) 1 ≤ m := by omega
                have h3 : (triExp m ab) 2 ≤ m := by omega
                push_cast; omega)
                (M.actMonom (m' + 1 - (m + 1)) (m' + 1 - (m + 1)) (m' + 1 - (m + 1))
                  (k + ((m + 1 - (triExp m ab) 0 - 1) + (m + 1 - (triExp m ab) 1 - 1) +
                    (m + 1 - (triExp m ab) 2 - 1) : ℕ))
                  (M.actMonom (m + 1 - (triExp m ab) 0 - 1) (m + 1 - (triExp m ab) 1 - 1)
                    (m + 1 - (triExp m ab) 2 - 1) k x)) =
              M.castPiece (show _ = (((m' + 1) * 3 : ℕ) : ℤ) by
                have h0 : e₀ 0 ≤ m := by omega
                have h1 : e₀ 1 ≤ m := by omega
                have h2 : e₀ 2 ≤ m := by omega
                push_cast; omega)
                (M.actMonom ((m + 1 - e₀ 0 - 1) + (m' + 1 - (m + 1)))
                  ((m + 1 - e₀ 1 - 1) + (m' + 1 - (m + 1)))
                  ((m + 1 - e₀ 2 - 1) + (m' + 1 - (m + 1))) k x) := by
            have hstep : M.castPiece (show _ = (((m' + 1) * 3 : ℕ) : ℤ) by
                have h0 := (triExp_sum _ ab); have h1 : (triExp m ab) 0 ≤ m := by omega
                have h2 : (triExp m ab) 1 ≤ m := by omega
                have h3 : (triExp m ab) 2 ≤ m := by omega
                push_cast; omega)
                (M.actMonom ((m + 1 - (triExp m ab) 0 - 1) + (m' + 1 - (m + 1)))
                  ((m + 1 - (triExp m ab) 1 - 1) + (m' + 1 - (m + 1)))
                  ((m + 1 - (triExp m ab) 2 - 1) + (m' + 1 - (m + 1))) k x) =
                M.castPiece (show _ = (((m' + 1) * 3 : ℕ) : ℤ) by
                  have h0 := (triExp_sum _ ab); have h1 : (triExp m ab) 0 ≤ m := by omega
                  have h2 : (triExp m ab) 1 ≤ m := by omega
                  have h3 : (triExp m ab) 2 ≤ m := by omega
                  push_cast; omega)
                  (M.actMonom (m' + 1 - (m + 1)) (m' + 1 - (m + 1)) (m' + 1 - (m + 1))
                    (k + ((m + 1 - (triExp m ab) 0 - 1) + (m + 1 - (triExp m ab) 1 - 1) +
                      (m + 1 - (triExp m ab) 2 - 1) : ℕ))
                    (M.actMonom (m + 1 - (triExp m ab) 0 - 1) (m + 1 - (triExp m ab) 1 - 1)
                      (m + 1 - (triExp m ab) 2 - 1) k x)) := by
              rw [M.actMonom_add, GradedP2Module.castPiece_trans]
            rw [← hstep]
            have hc : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ : ℕ}, a₁ = a₂ → b₁ = b₂ → c₁ = c₂ →
                ∀ (p₁ : k + ((a₁ + b₁ + c₁ : ℕ) : ℤ) = (((m' + 1) * 3 : ℕ) : ℤ))
                  (p₂ : k + ((a₂ + b₂ + c₂ : ℕ) : ℤ) = (((m' + 1) * 3 : ℕ) : ℤ)),
                M.castPiece p₁ (M.actMonom a₁ b₁ c₁ k x) =
                  M.castPiece p₂ (M.actMonom a₂ b₂ c₂ k x) := by
              intro _ _ _ _ _ _ ha hb hc _ _; subst ha; subst hb; subst hc; rfl
            exact hc (by rw [hab]) (by rw [hab]) (by rw [hab]) _ _
          rw [hL_simp, hR_merge]
          have hcongr : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ : ℕ}, a₁ = a₂ → b₁ = b₂ → c₁ = c₂ →
              ∀ (h₁ : k + ((a₁ + b₁ + c₁ : ℕ) : ℤ) = (((m' + 1) * 3 : ℕ) : ℤ))
                (h₂ : k + ((a₂ + b₂ + c₂ : ℕ) : ℤ) = (((m' + 1) * 3 : ℕ) : ℤ)),
              M.castPiece h₁ (M.actMonom a₁ b₁ c₁ k x) =
                M.castPiece h₂ (M.actMonom a₂ b₂ c₂ k x) := by
            intro _ _ _ _ _ _ ha hb hc _ _; subst ha; subst hb; subst hc; rfl
          fin_cases i
          · change M.castPiece _ (M.actMonom _ _ _ (k + 1) (M.act 0 k x)) = _
            have hL_merge :
                M.castPiece (show _ = (((m' + 1) * 3 : ℕ) : ℤ) by
                  have h0 : e 0 ≤ m' := by omega
                  have h1 : e 1 ≤ m' := by omega
                  have h2 : e 2 ≤ m' := by omega
                  push_cast; omega)
                  (M.actMonom (m' + 1 - e 0 - 1) (m' + 1 - e 1 - 1) (m' + 1 - e 2 - 1) (k + 1)
                    (M.act 0 k x)) =
                M.castPiece (show _ = (((m' + 1) * 3 : ℕ) : ℤ) by
                  have h0 : e 0 ≤ m' := by omega
                  have h1 : e 1 ≤ m' := by omega
                  have h2 : e 2 ≤ m' := by omega
                  push_cast; omega)
                  (M.actMonom (1 + (m' + 1 - e 0 - 1)) (0 + (m' + 1 - e 1 - 1))
                    (0 + (m' + 1 - e 2 - 1)) k x) := by
              rw [act_eq_actMonom_0 M k x, GradedP2Module.castPiece_actMonom,
                GradedP2Module.castPiece_trans]
              symm; rw [M.actMonom_add, GradedP2Module.castPiece_trans]
            rw [hL_merge]
            change 1 ≤ e 0 at hei_pos
            have he0 : e₀ 0 = e 0 - 1 := by change e 0 - Finsupp.single (0 : Fin 3) 1 0 = _; simp
            have he1 : e₀ 1 = e 1 := by change e 1 - Finsupp.single (0 : Fin 3) 1 1 = _; simp
            have he2 : e₀ 2 = e 2 := by change e 2 - Finsupp.single (0 : Fin 3) 1 2 = _; simp
            exact hcongr (by omega) (by omega) (by omega) _ _
          · change M.castPiece _ (M.actMonom _ _ _ (k + 1) (M.act 1 k x)) = _
            have hL_merge :
                M.castPiece (show _ = (((m' + 1) * 3 : ℕ) : ℤ) by
                  have h0 : e 0 ≤ m' := by omega
                  have h1 : e 1 ≤ m' := by omega
                  have h2 : e 2 ≤ m' := by omega
                  push_cast; omega)
                  (M.actMonom (m' + 1 - e 0 - 1) (m' + 1 - e 1 - 1) (m' + 1 - e 2 - 1) (k + 1)
                    (M.act 1 k x)) =
                M.castPiece (show _ = (((m' + 1) * 3 : ℕ) : ℤ) by
                  have h0 : e 0 ≤ m' := by omega
                  have h1 : e 1 ≤ m' := by omega
                  have h2 : e 2 ≤ m' := by omega
                  push_cast; omega)
                  (M.actMonom (0 + (m' + 1 - e 0 - 1)) (1 + (m' + 1 - e 1 - 1))
                    (0 + (m' + 1 - e 2 - 1)) k x) := by
              rw [act_eq_actMonom_1 M k x, GradedP2Module.castPiece_actMonom,
                GradedP2Module.castPiece_trans]
              symm; rw [M.actMonom_add, GradedP2Module.castPiece_trans]
            rw [hL_merge]
            change 1 ≤ e 1 at hei_pos
            have he0 : e₀ 0 = e 0 := by change e 0 - Finsupp.single (1 : Fin 3) 1 0 = _; simp
            have he1 : e₀ 1 = e 1 - 1 := by change e 1 - Finsupp.single (1 : Fin 3) 1 1 = _; simp
            have he2 : e₀ 2 = e 2 := by change e 2 - Finsupp.single (1 : Fin 3) 1 2 = _; simp
            exact hcongr (by omega) (by omega) (by omega) _ _
          · change M.castPiece _ (M.actMonom _ _ _ (k + 1) (M.act 2 k x)) = _
            have hL_merge :
                M.castPiece (show _ = (((m' + 1) * 3 : ℕ) : ℤ) by
                  have h0 : e 0 ≤ m' := by omega
                  have h1 : e 1 ≤ m' := by omega
                  have h2 : e 2 ≤ m' := by omega
                  push_cast; omega)
                  (M.actMonom (m' + 1 - e 0 - 1) (m' + 1 - e 1 - 1) (m' + 1 - e 2 - 1) (k + 1)
                    (M.act 2 k x)) =
                M.castPiece (show _ = (((m' + 1) * 3 : ℕ) : ℤ) by
                  have h0 : e 0 ≤ m' := by omega
                  have h1 : e 1 ≤ m' := by omega
                  have h2 : e 2 ≤ m' := by omega
                  push_cast; omega)
                  (M.actMonom (0 + (m' + 1 - e 0 - 1)) (0 + (m' + 1 - e 1 - 1))
                    (1 + (m' + 1 - e 2 - 1)) k x) := by
              rw [act_eq_actMonom_2 M k x, GradedP2Module.castPiece_actMonom,
                GradedP2Module.castPiece_trans]
              symm; rw [M.actMonom_add, GradedP2Module.castPiece_trans]
            rw [hL_merge]
            change 1 ≤ e 2 at hei_pos
            have he0 : e₀ 0 = e 0 := by change e 0 - Finsupp.single (2 : Fin 3) 1 0 = _; simp
            have he1 : e₀ 1 = e 1 := by change e 1 - Finsupp.single (2 : Fin 3) 1 1 = _; simp
            have he2 : e₀ 2 = e 2 - 1 := by change e 2 - Finsupp.single (2 : Fin 3) 1 2 = _; simp
            exact hcongr (by omega) (by omega) (by omega) _ _
        · simp only [hei, ↓reduceIte]
          have hei0 : e i = 0 := by simpa [Finsupp.mem_support_iff] using hei
          dsimp only [serreDualCoeff]
          apply evalH2_eq_zero_of_mem_range
          have hkm' : (m' : ℤ) = k - 2 := by omega
          have hact_ei : ∀ (a b c : ℕ) (h1 : (if i = 0 then a else if i = 1 then b else c) = m')
              (hdeg' : k + 1 + (a + b + c : ℕ) = ((m' + 1) * 3 : ℕ)),
              (GradedLoc.mk (T := step3 M) (m' + 1)
                (M.castPiece hdeg' (M.actMonom a b c (k + 1) (M.act i k x))) :
                  (cechComplex M).C2) ∈ LinearMap.range (cechComplex M).d1 := by
            intro a b c h1 hdeg'
            have hcongr0 : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ : ℕ}, a₁ = a₂ → b₁ = b₂ → c₁ = c₂ →
                ∀ (h₁ : k + ((a₁ + b₁ + c₁ : ℕ) : ℤ) = (((m' + 1) * 3 : ℕ) : ℤ))
                  (h₂ : k + ((a₂ + b₂ + c₂ : ℕ) : ℤ) = (((m' + 1) * 3 : ℕ) : ℤ)),
                M.castPiece h₁ (M.actMonom a₁ b₁ c₁ k x) =
                  M.castPiece h₂ (M.actMonom a₂ b₂ c₂ k x) := by
              intro _ _ _ _ _ _ ha hb hc _ _; subst ha; subst hb; subst hc; rfl
            fin_cases i
            · replace h1 : a = m' := by simpa using h1
              have hmerge : M.castPiece hdeg' (M.actMonom a b c (k + 1) (M.act 0 k x)) =
                  M.castPiece (by push_cast; omega) (M.actMonom (1 + a) b c k x) := by
                rw [act_eq_actMonom_0 M k x, GradedP2Module.castPiece_actMonom]
                have hadd : M.castPiece (by push_cast; omega)
                    (M.actMonom (1 + a) (0 + b) (0 + c) k x) =
                    M.castPiece hdeg'
                      (M.castPiece (by push_cast; omega)
                        (M.actMonom a b c (k + ((1 + 0 + 0 : ℕ) : ℤ))
                          (M.actMonom 1 0 0 k x))) := by
                  rw [M.actMonom_add, GradedP2Module.castPiece_trans,
                    GradedP2Module.castPiece_trans]
                exact hadd.symm.trans (hcongr0 rfl (zero_add b) (zero_add c) _ _)
              let y : M.piece ((m' + 1) * 2 : ℕ) := M.castPiece (by push_cast; omega)
                (M.actPow 2 c (k + b) (M.actPow 1 b k x))
              have heq : GradedLoc.mk (T := step3 M) (m' + 1)
                  (M.castPiece (by push_cast; omega) (M.actMonom (1 + a) b c k x)) =
                  res23 M 1 2 0 (by decide) (GradedLoc.mk (T := step2 M 1 2) (m' + 1) y) := by
                rw [res23_mk]; congr 1
                rw [GradedP2Module.actMonom_apply, GradedP2Module.castPiece_trans]
                dsimp only [y]
                rw [GradedP2Module.castPiece_actPow, GradedP2Module.castPiece_trans,
                  M.actPow_congr 0 (show 1 + a = m' + 1 by omega), GradedP2Module.castPiece_actPow,
                  GradedP2Module.castPiece_actPow, GradedP2Module.castPiece_trans,
                  M.actPow_comm 1 0 b (m' + 1), GradedP2Module.castPiece_actPow,
                  M.actPow_comm 2 0 c (m' + 1), GradedP2Module.castPiece_trans,
                  GradedP2Module.castPiece_trans]
              change (GradedLoc.mk (T := step3 M) (m' + 1)
                (M.castPiece hdeg' (M.actMonom a b c (k + 1) (M.act 0 k x))) :
                  (cechComplex M).C2) ∈ LinearMap.range (cechComplex M).d1
              rw [hmerge, heq]; exact res23_mem_range_d1 M 1 2 0 (by decide) _
            · replace h1 : b = m' := by simpa using h1
              have hmerge : M.castPiece hdeg' (M.actMonom a b c (k + 1) (M.act 1 k x)) =
                  M.castPiece (by push_cast; omega) (M.actMonom a (1 + b) c k x) := by
                rw [act_eq_actMonom_1 M k x, GradedP2Module.castPiece_actMonom]
                have hadd : M.castPiece (by push_cast; omega)
                    (M.actMonom (0 + a) (1 + b) (0 + c) k x) =
                    M.castPiece hdeg'
                      (M.castPiece (by push_cast; omega)
                        (M.actMonom a b c (k + ((0 + 1 + 0 : ℕ) : ℤ))
                          (M.actMonom 0 1 0 k x))) := by
                  rw [M.actMonom_add, GradedP2Module.castPiece_trans,
                    GradedP2Module.castPiece_trans]
                exact hadd.symm.trans (hcongr0 (zero_add a) rfl (zero_add c) _ _)
              let y : M.piece ((m' + 1) * 2 : ℕ) := M.castPiece (by push_cast; omega)
                (M.actPow 2 c (k + a) (M.actPow 0 a k x))
              have heq : GradedLoc.mk (T := step3 M) (m' + 1)
                  (M.castPiece (by push_cast; omega) (M.actMonom a (1 + b) c k x)) =
                  res23 M 0 2 1 (by decide) (GradedLoc.mk (T := step2 M 0 2) (m' + 1) y) := by
                rw [res23_mk]; congr 1
                rw [GradedP2Module.actMonom_apply, GradedP2Module.castPiece_trans]
                dsimp only [y]
                rw [GradedP2Module.castPiece_actPow, GradedP2Module.castPiece_trans,
                  M.actPow_congr 1 (show 1 + b = m' + 1 by omega), GradedP2Module.castPiece_actPow,
                  GradedP2Module.castPiece_trans, M.actPow_comm 2 1 c (m' + 1),
                  GradedP2Module.castPiece_trans]
              change (GradedLoc.mk (T := step3 M) (m' + 1)
                (M.castPiece hdeg' (M.actMonom a b c (k + 1) (M.act 1 k x))) :
                  (cechComplex M).C2) ∈ LinearMap.range (cechComplex M).d1
              rw [hmerge, heq]; exact res23_mem_range_d1 M 0 2 1 (by decide) _
            · replace h1 : c = m' := by simpa using h1
              have hmerge : M.castPiece hdeg' (M.actMonom a b c (k + 1) (M.act 2 k x)) =
                  M.castPiece (by push_cast; omega) (M.actMonom a b (1 + c) k x) := by
                rw [act_eq_actMonom_2 M k x, GradedP2Module.castPiece_actMonom]
                have hadd : M.castPiece (by push_cast; omega)
                    (M.actMonom (0 + a) (0 + b) (1 + c) k x) =
                    M.castPiece hdeg'
                      (M.castPiece (by push_cast; omega)
                        (M.actMonom a b c (k + ((0 + 0 + 1 : ℕ) : ℤ))
                          (M.actMonom 0 0 1 k x))) := by
                  rw [M.actMonom_add, GradedP2Module.castPiece_trans,
                    GradedP2Module.castPiece_trans]
                exact hadd.symm.trans (hcongr0 (zero_add a) (zero_add b) rfl _ _)
              let y : M.piece ((m' + 1) * 2 : ℕ) := M.castPiece (by push_cast; omega)
                (M.actPow 1 b (k + a) (M.actPow 0 a k x))
              have heq : GradedLoc.mk (T := step3 M) (m' + 1)
                  (M.castPiece (by push_cast; omega) (M.actMonom a b (1 + c) k x)) =
                  res23 M 0 1 2 (by decide) (GradedLoc.mk (T := step2 M 0 1) (m' + 1) y) := by
                rw [res23_mk]; congr 1
                rw [GradedP2Module.actMonom_apply, GradedP2Module.castPiece_trans]
                dsimp only [y]
                rw [GradedP2Module.castPiece_actPow, GradedP2Module.castPiece_trans,
                  M.actPow_congr 2 (show 1 + c = m' + 1 by omega), GradedP2Module.castPiece_trans]
              change (GradedLoc.mk (T := step3 M) (m' + 1)
                (M.castPiece hdeg' (M.actMonom a b c (k + 1) (M.act 2 k x))) :
                  (cechComplex M).C2) ∈ LinearMap.range (cechComplex M).d1
              rw [hmerge, heq]; exact res23_mem_range_d1 M 0 1 2 (by decide) _
          exact hact_ei _ _ _ (by
            rw [hab']; fin_cases i
            · have h0 : e 0 = 0 := hei0; simp [m', h0]
            · have h1 : e 1 = 0 := hei0; simp [m', h1]
            · have h2 : e 2 = 0 := hei0; simp [m', h2]) _
      · have hL0 : ((homogPolyEquivFun m').symm
            (serreDualCoeff M φ (k + 1) hk1 (M.act i k x))).val.coeff e = 0 := by
          by_contra hne
          have := ((homogPolyEquivFun m').symm
            (serreDualCoeff M φ (k + 1) hk1 (M.act i k x))).property e
              (MvPolynomial.mem_support_iff.mpr hne)
          omega
        have hR0 : (MvPolynomial.X i * ((homogPolyEquivFun m).symm
            (serreDualCoeff M φ k hk x)).val).coeff e = 0 := by
          by_contra hne
          have hmem := mulX_mem_homogSubmodule i
            ((homogPolyEquivFun m).symm (serreDualCoeff M φ k hk x)).property
          have := hmem e (MvPolynomial.mem_support_iff.mpr hne)
          omega
        rw [hL0, hR0]
    · have hk2 : k = 2 := by omega
      subst hk2
      apply Subtype.ext; ext e
      rw [twistedPoly_act_val, serreDualPiece_val M φ (2 + 1) hk1,
        serreDualPiece_val_of_lt M φ 2 hk, mul_zero]
      change ((homogPolyEquivFun 0).symm (serreDualCoeff M φ 3 hk1 (M.act i 2 x))).val.coeff e = 0
      by_cases h0 : e 0 + e 1 + e 2 = 0
      · let ab0 : TriIndex 0 := ⟨(0, 0), by simp⟩
        have hab0 : triExp 0 ab0 = e := by
          ext t; fin_cases t
          · change (0 : ℕ) = e 0; omega
          · change (0 : ℕ) = e 1; omega
          · change (0 : ℕ) - 0 - 0 = e 2; omega
        have hL : ((homogPolyEquivFun 0).symm (serreDualCoeff M φ 3 hk1
            (M.act i 2 x))).val.coeff e =
            serreDualCoeff M φ 3 hk1 (M.act i 2 x) ab0 := by
          have := congr_fun ((homogPolyEquivFun 0).apply_symm_apply
            (serreDualCoeff M φ 3 hk1 (M.act i 2 x))) ab0
          rwa [homogPolyEquivFun_apply, hab0] at this
        rw [hL]
        dsimp only [serreDualCoeff]
        apply evalH2_eq_zero_of_mem_range
        have hact0 : ∀ (a b c : ℕ), a = 0 → b = 0 → c = 0 →
            ∀ (h₁ : (3 : ℤ) + ((a + b + c : ℕ) : ℤ) = ((1 * 3 : ℕ) : ℤ)),
            (GradedLoc.mk (T := step3 M) 1
              (M.castPiece h₁ (M.actMonom a b c 3 (M.act i 2 x))) : (cechComplex M).C2) ∈
              LinearMap.range (cechComplex M).d1 := by
          intro a b c ha hb hc h₁; subst ha; subst hb; subst hc
          have heq : M.castPiece h₁ (M.actMonom 0 0 0 3 (M.act i 2 x)) =
              M.castPiece (show ((1 * 2 : ℕ) : ℤ) + (1 : ℕ) = ((1 * 3 : ℕ) : ℤ) by norm_num)
                (M.actPow i 1 (1 * 2 : ℕ)
                  (M.castPiece (show (2 : ℤ) = (1 * 2 : ℕ) by norm_num) x)) := by
            rw [GradedP2Module.actMonom_apply, M.actPow_succ i 0]
            simp only [GradedP2Module.actPow_zero, GradedP2Module.castPiece_act,
              GradedP2Module.castPiece_trans]
          rw [heq]
          fin_cases i
          · have h := res23_mem_range_d1 M 1 2 0 (by decide)
              (GradedLoc.mk (T := step2 M 1 2) 1 (M.castPiece (by norm_num) x))
            rwa [res23_mk] at h
          · have h := res23_mem_range_d1 M 0 2 1 (by decide)
              (GradedLoc.mk (T := step2 M 0 2) 1 (M.castPiece (by norm_num) x))
            rwa [res23_mk] at h
          · have h := res23_mem_range_d1 M 0 1 2 (by decide)
              (GradedLoc.mk (T := step2 M 0 1) 1 (M.castPiece (by norm_num) x))
            rwa [res23_mk] at h
        exact hact0 _ _ _
          (by change 0 + 1 - (triExp 0 ab0) 0 - 1 = 0; rw [hab0]; omega)
          (by change 0 + 1 - (triExp 0 ab0) 1 - 1 = 0; rw [hab0]; omega)
          (by change 0 + 1 - (triExp 0 ab0) 2 - 1 = 0; rw [hab0]; omega) _
      · by_contra hne
        have := ((homogPolyEquivFun 0).symm
          (serreDualCoeff M φ 3 hk1 (M.act i 2 x))).property e
              (MvPolynomial.mem_support_iff.mpr hne)
        omega
  · have : Subsingleton ((twistedPoly (-3)).piece (k + 1)) :=
      subsingleton_homogPoly_of_neg (by omega)
    exact Subsingleton.elim _ _

/-- The canonical graded Serre duality map `Dual ℂ H²(C•(M)) →ₗ[ℂ] GradedP2Hom M S(-3)`. -/
noncomputable def serreDualMap (M : GradedP2Module) :
    Module.Dual ℂ (cechComplex M).H2 →ₗ[ℂ] GradedP2Hom M (twistedPoly (-3)) where
  toFun φ := ⟨serreDualPiece M φ, serreDualPiece_act M φ⟩
  map_add' φ ψ := GradedP2Hom.ext fun k x ↦ by
    by_cases hk : 3 ≤ k
    · apply Subtype.ext
      change (serreDualPiece M (φ + ψ) k x).val =
        (serreDualPiece M φ k x).val + (serreDualPiece M ψ k x).val
      rw [serreDualPiece_val M (φ + ψ) k hk, serreDualPiece_val M φ k hk,
        serreDualPiece_val M ψ k hk, ← Submodule.coe_add, ← map_add]
      congr 2
    · have : Subsingleton ((twistedPoly (-3)).piece k) := subsingleton_homogPoly_of_neg (by omega)
      exact Subsingleton.elim _ _
  map_smul' c φ := GradedP2Hom.ext fun k x ↦ by
    by_cases hk : 3 ≤ k
    · apply Subtype.ext
      change (serreDualPiece M (c • φ) k x).val = c • (serreDualPiece M φ k x).val
      rw [serreDualPiece_val M (c • φ) k hk, serreDualPiece_val M φ k hk,
        ← SetLike.val_smul, ← map_smul]
      congr 2
    · have : Subsingleton ((twistedPoly (-3)).piece k) := subsingleton_homogPoly_of_neg (by omega)
      exact Subsingleton.elim _ _

theorem serreDualMap_injective (M : GradedP2Module) :
    Function.Injective (serreDualMap M) := by
  rw [injective_iff_map_eq_zero]
  intro φ hφ
  ext a
  change evalH2 M φ a = 0
  induction a using Quotient.ind with | _ p =>
  rcases Nat.eq_zero_or_pos p.1 with hr0 | hrpos
  · cases p with | mk r x =>
    dsimp only at hr0; subst hr0
    apply evalH2_eq_zero_of_mem_range
    have heq : GradedLoc.mk (T := step3 M) 0 x =
        res23 M 0 1 2 (by decide) (GradedLoc.mk (T := step2 M 0 1) 0 x) := by
      rw [res23_mk]; congr 1
    change (GradedLoc.mk (T := step3 M) 0 x : (cechComplex M).C2) ∈
      LinearMap.range (cechComplex M).d1
    rw [heq]; exact res23_mem_range_d1 M 0 1 2 (by decide) _
  · cases p with | mk r x =>
    dsimp only at hrpos
    have hk : (3 : ℤ) ≤ (r * 3 : ℕ) := by omega
    have h0 := congrArg (fun f : GradedP2Hom M (twistedPoly (-3)) ↦
      (f.map (r * 3 : ℕ) x).val) hφ
    let m : ℕ := (((r * 3 : ℕ) : ℤ) - 3).toNat
    have hm : m = 3 * r - 3 := by omega
    let ab : TriIndex m := ⟨(⟨r - 1, by omega⟩, ⟨r - 1, by omega⟩), by dsimp; omega⟩
    have hc := congrArg (fun p : MvPolynomial (Fin 3) ℂ ↦ p.coeff (triExp m ab)) h0
    change ((serreDualPiece M φ (r * 3 : ℕ) x).val).coeff (triExp m ab) = 0 at hc
    rw [serreDualPiece_val M φ (r * 3 : ℕ) hk] at hc
    have hL : ((homogPolyEquivFun m).symm
        (serreDualCoeff M φ (r * 3 : ℕ) hk x)).val.coeff (triExp m ab) =
        serreDualCoeff M φ (r * 3 : ℕ) hk x ab := by
      have := congr_fun ((homogPolyEquivFun m).apply_symm_apply
        (serreDualCoeff M φ (r * 3 : ℕ) hk x)) ab
      rwa [homogPolyEquivFun_apply] at this
    rw [hL] at hc
    dsimp only [serreDualCoeff] at hc
    have hloc : GradedLoc.mk (T := step3 M) (m + 1)
        (M.castPiece (by
          have := triExp_sum m ab; push_cast; omega)
          (M.actMonom (m + 1 - triExp m ab 0 - 1) (m + 1 - triExp m ab 1 - 1)
            (m + 1 - triExp m ab 2 - 1) (r * 3 : ℕ) x)) =
        GradedLoc.mk (T := step3 M) r x := by
      rw [GradedLoc.mk_eq_iff]
      refine ⟨m + 1, le_rfl, by omega, ?_⟩
      simp only [shiftTo_refl, shiftTo_apply, iterStep_step3, GradedP2Module.castPiece_trans]
      have h0eq : m + 1 - triExp m ab 0 - 1 = m + 1 - r := by simp [ab]; omega
      have h1eq : m + 1 - triExp m ab 1 - 1 = m + 1 - r := by simp [ab]; omega
      have h2eq : m + 1 - triExp m ab 2 - 1 = m + 1 - r := by simp [ab]; omega
      have hcongr : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ : ℕ}, a₁ = a₂ → b₁ = b₂ → c₁ = c₂ →
          ∀ (h₁ : ((r * 3 : ℕ) : ℤ) + ((a₁ + b₁ + c₁ : ℕ) : ℤ) = (((m + 1) * 3 : ℕ) : ℤ))
            (h₂ : ((r * 3 : ℕ) : ℤ) + ((a₂ + b₂ + c₂ : ℕ) : ℤ) = (((m + 1) * 3 : ℕ) : ℤ)),
          M.castPiece h₁ (M.actMonom a₁ b₁ c₁ (r * 3 : ℕ) x) =
            M.castPiece h₂ (M.actMonom a₂ b₂ c₂ (r * 3 : ℕ) x) := by
        intro _ _ _ _ _ _ ha hb hc _ _; subst ha; subst hb; subst hc; rfl
      exact hcongr h0eq h1eq h2eq _ _
    rw [hloc] at hc
    exact hc

end Projectivization
