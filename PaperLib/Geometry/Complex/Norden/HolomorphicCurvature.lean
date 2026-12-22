module

public import PaperLib.Geometry.Complex.Norden.Curvature

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Indefinite Sectional Curvature and the Djelepov–Gribachev Theorem on Norden Manifolds

Develops indefinite sectional curvature `sectionalCurv` on almost complex manifolds with Norden
metric `(M, J, g)` and proves the complete Djelepov–Gribachev (1985) characterization of pointwise
constant holomorphic sectional curvature together with its dual-basis contraction trace formula
`4 n² H₀ = τ + τ**`.

## Main declarations

- `Manifold.NordenStructure.sectionalCurv`, `sectionalCurv_def`, `sectionalCurv_eq_div_pi1`,
  `sectionalCurv_linear_comb`: indefinite sectional curvature and `GL₂(ℝ)` basis invariance.
- `Manifold.NordenStructure.HasPointwiseConstHolomorphicSectionalCurv`,
  `hasPointwiseConstHolomorphicSectionalCurv_iff_forall_holomorphicPlane`: pointwise constant
  holomorphic sectional curvature and submodule invariance.
- `Manifold.NordenStructure.hasPointwiseConstHolomorphicSectionalCurv_iff_djelepovLHS`:
  Djelepov–Gribachev 12-term tensor characterization of pointwise constant holomorphic sectional
  curvature.
- `Manifold.NordenStructure.four_mul_halfDim_sq_mul_eq_scalarCurv_add_secondAssociatedScalarCurv`,
  `eq_scalarCurv_add_secondAssociatedScalarCurv_div`: scalar curvature trace formula
  `4 n² H₀ = τ + τ**`.

## References

* Marta Teofilova, *Lie groups as four-dimensional special complex manifolds with Norden
  metric*, arXiv:1104.5349 (2011) (source licensed under CC-PDDC).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Manifold.NordenStructure

/-! ### 3. Sectional Curvature and Djelepov–Gribachev Theorem -/

section PolarizationHelpers

private def fd {V : Type*} [AddCommGroup V] (f : V → ℝ) (u : V) : V → ℝ :=
  fun a ↦ f (a + u) - f a

private lemma fd_add {V : Type*} [AddCommGroup V] (f g : V → ℝ) (u a : V) :
    fd (fun x ↦ f x + g x) u a = fd f u a + fd g u a := by simp only [fd]; ring

private lemma fd_const {V : Type*} [AddCommGroup V] (c : ℝ) (u a : V) :
    fd (fun _ ↦ c) u a = 0 := sub_self c

private lemma fd_linear {V : Type*} [AddCommGroup V] [Module ℝ V] (L : V →ₗ[ℝ] ℝ) (u a : V) :
    fd (fun x ↦ L x) u a = L u := by simp [fd]

private lemma fd2_bilin {V : Type*} [AddCommGroup V] [Module ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (u v a : V) : fd (fd (fun x ↦ B x x) u) v a = B u v + B v u := by
  have h : fd (fun x ↦ B x x) u = fun x ↦ (B u + B.flip u) x + B u u := funext fun x ↦ by
    simp only [fd, map_add, LinearMap.add_apply, LinearMap.flip_apply]; ring
  rw [h, fd_add, fd_linear (B u + B.flip u), fd_const, add_zero]; simp

private lemma fd3_bilin {V : Type*} [AddCommGroup V] [Module ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (u v w a : V) : fd (fd (fd (fun x ↦ B x x) u) v) w a = 0 := by
  have h : fd (fd (fun x ↦ B x x) u) v = fun _ ↦ B u v + B v u := funext (fd2_bilin B u v)
  rw [h, fd_const]

private lemma fd3_trilin {V : Type*} [AddCommGroup V] [Module ℝ V]
    (C : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v w a : V) :
    fd (fd (fd (fun x ↦ C x x x) u) v) w a =
      C u v w + C u w v + C v u w + C v w u + C w u v + C w v u := by
  let B₀ : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun a b ↦ C u a b + C a u b + C a b u)
      (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
      (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
  let L₀ : V →ₗ[ℝ] ℝ :=
    { toFun := fun a ↦ C u u a + C u a u + C a u u
      map_add' := fun _ _ ↦ by simp; ring
      map_smul' := fun _ _ ↦ by simp; ring }
  have h1' : fd (fun x ↦ C x x x) u = fun x ↦ (B₀ x x + L₀ x) + C u u u := funext fun x ↦ by
    simp only [fd, map_add, LinearMap.add_apply, B₀, L₀, LinearMap.mk₂_apply, LinearMap.coe_mk,
      AddHom.coe_mk]; ring
  have h2 : fd (fd (fun x ↦ C x x x) u) v = fun x ↦ fd (fun y ↦ B₀ y y) v x + L₀ v :=
    funext fun x ↦ by rw [h1', fd_add, fd_add, fd_linear L₀ v x, fd_const, add_zero]
  rw [h2, fd_add, fd_const, add_zero, fd2_bilin B₀ v w a]
  simp only [B₀, LinearMap.mk₂_apply]; ring

private def permPolar {V : Type*} [AddCommGroup V] [Module ℝ V] (J : V →ₗ[ℝ] V)
    (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u v w z : V) : ℝ :=
  ∑ σ : Equiv.Perm (Fin 4),
    let x := ![u, v, w, z]
    T (x (σ 0)) (J (x (σ 1))) (J (x (σ 2))) (x (σ 3))

private lemma permPolar_expand {V : Type*} [AddCommGroup V] [Module ℝ V] (J : V →ₗ[ℝ] V)
    (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (h1 : ∀ a b c d, T a b c d = -T b a c d) (h2 : ∀ a b c d, T a b c d = -T a b d c)
    (hswap : ∀ a b c d, T a b c d = T c d a b) (u v w z : V) :
    permPolar J T u v w z =
      2 * (T u (J v) (J w) z + T u (J v) (J z) w + T u (J w) (J v) z +
           T u (J w) (J z) v + T u (J z) (J v) w + T u (J z) (J w) v +
           T v (J u) (J w) z + T v (J u) (J z) w + T v (J w) (J u) z +
           T v (J z) (J u) w + T w (J u) (J v) z + T w (J v) (J u) z) := by
  let x : Fin 4 → V := fun i ↦ match i with | 0 => u | 1 => v | 2 => w | 3 => z
  let f (σ : Equiv.Perm (Fin 4)) : ℝ := T (x (σ 0)) (J (x (σ 1))) (J (x (σ 2))) (x (σ 3))
  let p (i₀ : Fin 4) (i₁ : Fin 3) (i₂ : Fin 2) : Equiv.Perm (Fin 4) :=
    Equiv.Perm.decomposeFin'Symm i₀
      (Equiv.Perm.decomposeFin'Symm i₁ (Equiv.Perm.decomposeFin'Symm i₂ 1))
  have hdec : (∑ σ : Equiv.Perm (Fin 4), f σ) =
      ∑ i₀ : Fin 4, ∑ i₁ : Fin 3, ∑ i₂ : Fin 2, f (p i₀ i₁ i₂) := by
    rw [← Equiv.sum_comp Equiv.Perm.decomposeFin'.symm]; simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
    rw [← Equiv.sum_comp Equiv.Perm.decomposeFin'.symm]; simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [← Equiv.sum_comp Equiv.Perm.decomposeFin'.symm]; simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    change ∑ y : Equiv.Perm (Fin 1), _ = _
    rw [Finset.sum_eq_single 1]
    · simp [p]
    · intro b _ hb; exact False.elim (hb (Subsingleton.elim b 1))
    · intro h; exact False.elim (h (Finset.mem_univ 1))
  have hp_val (i₀ : Fin 4) (i₁ : Fin 3) (i₂ : Fin 2) :
      p i₀ i₁ i₂ 0 = i₀ ∧
        p i₀ i₁ i₂ 1 = i₀.succAbove i₁ ∧
        p i₀ i₁ i₂ 2 = i₀.succAbove (i₁.succAbove i₂) ∧
        p i₀ i₁ i₂ 3 = i₀.succAbove (i₁.succAbove (i₂.succAbove 0)) := by
    refine ⟨rfl, rfl, rfl, ?_⟩
    change i₀.succAbove (i₁.succAbove (i₂.succAbove ((1 : Equiv.Perm (Fin 1)) 0))) = _
    simp
  have hf (i₀ : Fin 4) (i₁ : Fin 3) (i₂ : Fin 2) :
      f (p i₀ i₁ i₂) =
        T (x i₀) (J (x (i₀.succAbove i₁)))
          (J (x (i₀.succAbove (i₁.succAbove i₂))))
          (x (i₀.succAbove (i₁.succAbove (i₂.succAbove 0)))) := by
    simp only [f, (hp_val i₀ i₁ i₂).1, (hp_val i₀ i₁ i₂).2.1, (hp_val i₀ i₁ i₂).2.2.1,
      (hp_val i₀ i₁ i₂).2.2.2]
  have hs0 : ∀ i : Fin 3, (0 : Fin 4).succAbove i = match i with | 0 => 1 | 1 => 2 | 2 => 3 :=
    fun i ↦ by fin_cases i <;> decide
  have hs1 : ∀ i : Fin 3, (1 : Fin 4).succAbove i = match i with | 0 => 0 | 1 => 2 | 2 => 3 :=
    fun i ↦ by fin_cases i <;> decide
  have hs2 : ∀ i : Fin 3, (2 : Fin 4).succAbove i = match i with | 0 => 0 | 1 => 1 | 2 => 3 :=
    fun i ↦ by fin_cases i <;> decide
  have hs3 : ∀ i : Fin 3, (3 : Fin 4).succAbove i = match i with | 0 => 0 | 1 => 1 | 2 => 2 :=
    fun i ↦ by fin_cases i <;> decide
  have ht0 : ∀ i : Fin 2, (0 : Fin 3).succAbove i = match i with | 0 => 1 | 1 => 2 :=
    fun i ↦ by fin_cases i <;> decide
  have ht1 : ∀ i : Fin 2, (1 : Fin 3).succAbove i = match i with | 0 => 0 | 1 => 2 :=
    fun i ↦ by fin_cases i <;> decide
  have ht2 : ∀ i : Fin 2, (2 : Fin 3).succAbove i = match i with | 0 => 0 | 1 => 1 :=
    fun i ↦ by fin_cases i <;> decide
  have hu0 : (0 : Fin 2).succAbove 0 = 1 := by decide
  have hu1 : (1 : Fin 2).succAbove 0 = 0 := by decide
  have hx0 : x 0 = u := rfl
  have hx1 : x 1 = v := rfl
  have hx2 : x 2 = w := rfl
  have hx3 : x 3 = z := rfl
  have hperm_eq : permPolar J T u v w z = ∑ σ : Equiv.Perm (Fin 4), f σ := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hx : (![u, v, w, z] : Fin 4 → V) = x := by ext i; fin_cases i <;> rfl
    simp only [f, hx]
  rw [hperm_eq, hdec]
  simp_rw [hf, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
    hs0, hs1, hs2, hs3, ht0, ht1, ht2, hu0, hu1, hx0, hx1, hx2, hx3]
  have hrev (a b c d : V) : T d (J c) (J b) a = T a (J b) (J c) d := by
    rw [hswap d (J c) (J b) a, h1 (J b) a d (J c), h2 a (J b) d (J c)]; ring
  rw [hrev u v w z, hrev u v z w, hrev u w v z, hrev u w z v, hrev u z v w, hrev u z w v,
    hrev v u w z, hrev v u z w, hrev v w u z, hrev v z u w, hrev w u v z, hrev w v u z]; ring

private lemma permPolar_eq_zero_of_self {V : Type*} [AddCommGroup V] [Module ℝ V]
    (J : V →ₗ[ℝ] V) (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (h1 : ∀ a b c d, T a b c d = -T b a c d) (h2 : ∀ a b c d, T a b c d = -T a b d c)
    (hswap : ∀ a b c d, T a b c d = T c d a b)
    (hself : ∀ a : V, T a (J a) (J a) a = 0) (u v w z : V) :
    permPolar J T u v w z = 0 := by
  let S : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun a b ↦
      LinearMap.mk₂ ℝ (fun c d ↦ T a (J b) (J c) d)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp))
      (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
      (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
  have hS_app (a b c d : V) : S a b c d = T a (J b) (J c) d := by rfl
  have hzero : fd (fd (fd (fd (fun x ↦ S x x x x) u) v) w) z 0 = 0 := by
    have h0 : (fun x : V ↦ S x x x x) = 0 := funext fun a ↦ by
      rw [hS_app]; exact hself a
    rw [h0]; simp [fd]
  let C₁ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ := S u
  let C₂ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ := S.flip u
  let C₃ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun a b ↦ S a b u)
      (fun _ _ _ ↦ by ext; simp)
      (fun _ _ _ ↦ by ext; simp [LinearMap.smul_apply])
      (fun _ _ _ ↦ by ext; simp)
      (fun _ _ _ ↦ by ext; simp [LinearMap.smul_apply])
  let C₄ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ
      (fun a b ↦
        ({ toFun := fun c ↦ S a b c u,
           map_add' := fun _ _ ↦ by simp,
           map_smul' := fun _ _ ↦ by simp } : V →ₗ[ℝ] ℝ))
      (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
      (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
  let B₀ : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ
      (fun a b ↦ S u u a b + S u a u b + S u a b u + S a u u b + S a u b u + S a b u u)
      (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
      (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
  let L₀ : V →ₗ[ℝ] ℝ :=
    { toFun := fun a ↦ S a u u u + S u a u u + S u u a u + S u u u a
      map_add' := fun _ _ ↦ by simp; ring
      map_smul' := fun _ _ ↦ by simp; ring }
  have hsplit : fd (fun x ↦ S x x x x) u = fun x ↦
      (((C₁ x x x + C₂ x x x) + C₃ x x x) + C₄ x x x) + (B₀ x x + (L₀ x + S u u u u)) :=
    funext fun x ↦ by
      simp only [fd, map_add, LinearMap.add_apply, C₁, C₂, C₃, C₄, B₀, L₀, LinearMap.flip_apply,
        LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk]; ring
  have hfd_s (g₁ g₂ : V → ℝ) (t : V) :
      fd (fun x ↦ g₁ x + g₂ x) t = fun x ↦ fd g₁ t x + fd g₂ t x := funext (fd_add g₁ g₂ t)
  have hstep : fd (fd (fd (fd (fun x ↦ S x x x x) u) v) w) z 0 =
      fd (fd (fd (fun x ↦ C₁ x x x) v) w) z 0 + fd (fd (fd (fun x ↦ C₂ x x x) v) w) z 0 +
        fd (fd (fd (fun x ↦ C₃ x x x) v) w) z 0 + fd (fd (fd (fun x ↦ C₄ x x x) v) w) z 0 := by
    have hL₀ : fd (fun x ↦ L₀ x + S u u u u) v = fun _ ↦ L₀ v := funext fun x ↦ by
      rw [fd_add, fd_linear, fd_const, add_zero]
    have hL₀w : fd (fd (fun x ↦ L₀ x + S u u u u) v) w = fun _ ↦ 0 := by
      rw [hL₀]; exact funext (fd_const (L₀ v) w)
    have hL₀' : fd (fd (fd (fun x ↦ L₀ x + S u u u u) v) w) z = fun _ ↦ 0 := by
      rw [hL₀w]; exact funext (fd_const 0 z)
    have hB₀ : fd (fd (fd (fun x ↦ B₀ x x) v) w) z = fun _ ↦ 0 := funext (fd3_bilin B₀ v w z)
    rw [hsplit, hfd_s, hfd_s, hfd_s, hfd_s, hfd_s, hfd_s, hfd_s, hfd_s, hfd_s, hfd_s, hfd_s, hfd_s,
      hfd_s, hfd_s, hfd_s, hB₀, hL₀']
    simp only [add_zero]
  rw [hstep, fd3_trilin, fd3_trilin, fd3_trilin, fd3_trilin] at hzero
  rw [permPolar_expand J T h1 h2 hswap u v w z]
  have hrev (a b c d : V) : T d (J c) (J b) a = T a (J b) (J c) d := by
    rw [hswap d (J c) (J b) a, h1 (J b) a d (J c), h2 a (J b) d (J c)]; ring
  simp only [C₁, C₂, C₃, C₄, LinearMap.flip_apply, LinearMap.mk₂_apply, LinearMap.coe_mk,
    AddHom.coe_mk] at hzero
  simp_rw [hS_app] at hzero
  rw [hrev u v w z, hrev u v z w, hrev u w v z, hrev u w z v, hrev u z v w, hrev u z w v,
    hrev v u w z, hrev v u z w, hrev v w u z, hrev v z u w, hrev w u v z, hrev w v u z] at hzero
  linarith

private lemma djelepov_eq_permPolar {V : Type*} [AddCommGroup V] [Module ℝ V]
    (J : V →ₗ[ℝ] V) (hJJ : ∀ a, J (J a) = -a)
    (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (h1 : ∀ a b c d, T a b c d = -T b a c d) (h2 : ∀ a b c d, T a b c d = -T a b d c)
    (hswap : ∀ a b c d, T a b c d = T c d a b)
    (h3 : ∀ a b c d, T a b c d + T b c a d + T c a b d = 0) (u v w z : V) :
    3 * (T u v w z + T u v (J w) (J z) + T (J u) (J v) w z + T (J u) (J v) (J w) (J z)) -
        T (J v) (J w) u z + T (J u) (J w) v z - T v w (J u) (J z) + T u w (J v) (J z) -
        T (J u) w v (J z) + T (J v) w u (J z) - T u (J w) (J v) z + T v (J w) (J u) z =
      (1 / 2 : ℝ) * permPolar J T u v w z - (1 / 2 : ℝ) * permPolar J T (J u) (J v) w z -
        permPolar J T (J u) v (J w) z := by
  have b1 : T u v w z + T v w u z + T w u v z = 0 := h3 u v w z
  have b2 : T u v (J w) (J z) + T v (J w) u (J z) + T (J w) u v (J z) = 0 := h3 u v (J w) (J z)
  have b3 : T (J u) (J v) w z + T (J v) w (J u) z + T w (J u) (J v) z = 0 := h3 (J u) (J v) w z
  have b4 : T (J u) (J v) (J w) (J z) + T (J v) (J w) (J u) (J z) +
      T (J w) (J u) (J v) (J z) = 0 := h3 (J u) (J v) (J w) (J z)
  have hs0 : permPolar J T u v w z - permPolar J T (J u) (J v) w z -
      2 * permPolar J T (J u) v (J w) z =
      2 * (3 * (T u v w z + T u v (J w) (J z) + T (J u) (J v) w z + T (J u) (J v) (J w) (J z)) -
        T (J v) (J w) u z + T (J u) (J w) v z - T v w (J u) (J z) + T u w (J v) (J z) -
        T (J u) w v (J z) + T (J v) w u (J z) - T u (J w) (J v) z + T v (J w) (J u) z) := by
    rw [permPolar_expand J T h1 h2 hswap u v w z,
      permPolar_expand J T h1 h2 hswap (J u) (J v) w z,
      permPolar_expand J T h1 h2 hswap (J u) v (J w) z]
    simp only [hJJ, map_neg, LinearMap.neg_apply]
    have r1 : T u w (J v) (J z) = -T w u (J v) (J z) := h1 u w (J v) (J z)
    have r2 : T u (J v) (J z) w = -T u (J v) w (J z) := h2 u (J v) (J z) w
    have r3 : T u (J w) (J v) z = -T (J w) u (J v) z := h1 u (J w) (J v) z
    have r4 : T u (J w) (J z) v = T (J w) u v (J z) := by rw [h1 u (J w), h2]; ring
    have r5 : T u (J z) (J v) w = T (J v) w u (J z) := hswap u (J z) (J v) w
    have r6 : T u (J z) (J w) v = -T v (J w) u (J z) := by rw [hswap u (J z), h1]
    have r7 : T v u w z = -T u v w z := h1 v u w z
    have r8 : T v u (J z) (J w) = T u v (J w) (J z) := by rw [h1 v u, h2]; ring
    have r9 : T v (J u) (J w) z = -T (J u) v (J w) z := h1 v (J u) (J w) z
    have r10 : T v (J u) (J z) w = T (J u) v w (J z) := by rw [h1 v (J u), h2]; ring
    have r11 : T v (J z) u (J w) = -T (J w) u v (J z) := by rw [hswap v (J z), h1]
    have r12 : T v (J z) (J u) w = -T w (J u) v (J z) := by rw [hswap v (J z), h1]
    have r13 : T w v u z = -T v w u z := h1 w v u z
    have r14 : T w (J v) (J u) z = -T (J v) w (J u) z := h1 w (J v) (J u) z
    have r15 : T (J u) v (J z) w = -T (J u) v w (J z) := h2 (J u) v (J z) w
    have r16 : T (J u) w v (J z) = -T w (J u) v (J z) := h1 (J u) w v (J z)
    have r17 : T (J u) w (J v) z = -T w (J u) (J v) z := h1 (J u) w (J v) z
    have r18 : T (J u) w (J z) v = T w (J u) v (J z) := by rw [h1 (J u) w, h2]; ring
    have r19 : T (J u) (J v) (J z) (J w) = -T (J u) (J v) (J w) (J z) :=
      h2 (J u) (J v) (J z) (J w)
    have r20 : T (J u) (J w) v z = -T (J w) (J u) v z := h1 (J u) (J w) v z
    have r21 : T (J u) (J w) (J z) (J v) = T (J w) (J u) (J v) (J z) := by
      rw [h1 (J u) (J w), h2]; ring
    have r22 : T (J u) (J z) v w = T v w (J u) (J z) := hswap (J u) (J z) v w
    have r23 : T (J u) (J z) w v = -T v w (J u) (J z) := by rw [hswap (J u) (J z), h1]
    have r24 : T (J u) (J z) (J v) (J w) = T (J v) (J w) (J u) (J z) :=
      hswap (J u) (J z) (J v) (J w)
    have r25 : T (J u) (J z) (J w) (J v) = -T (J v) (J w) (J u) (J z) := by
      rw [hswap (J u) (J z), h1]
    have r26 : T (J v) u (J w) z = -T u (J v) (J w) z := h1 (J v) u (J w) z
    have r27 : T (J v) u (J z) w = T u (J v) w (J z) := by rw [h1 (J v) u, h2]; ring
    have r28 : T (J v) (J z) u w = -T w u (J v) (J z) := by rw [hswap (J v) (J z), h1]
    have r29 : T (J w) (J v) u z = -T (J v) (J w) u z := h1 (J w) (J v) u z
    rw [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18,
      r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29]
    linear_combination -2 * b1 - 2 * b2 - 2 * b3 - 2 * b4
  linarith

end PolarizationHelpers

section SectionalAndDjelepov

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (S : NordenStructure I M)

/-- The **indefinite sectional curvature** `k(u, v) = R(u, v, v, u) / π₁(u, v, v, u)` of `S`
on `(u, v)`. -/
def sectionalCurv (x : M) (u v : TangentSpace I x) : ℝ :=
  S.metric.sectionalCurvature S.cov x u v

theorem sectionalCurv_def (x : M) (u v : TangentSpace I x) :
    S.sectionalCurv x u v = S.metric.sectionalCurvature S.cov x u v := by rfl

theorem sectionalCurv_eq_div_pi1 (x : M) (u v : TangentSpace I x) :
    S.sectionalCurv x u v = S.curv x u v v u / S.pi1 x u v v u := by
  rw [sectionalCurv_def, ContMDiffNondegenerateMetric.sectionalCurvature_def,
    S.pi1_apply_swap_mid, S.curv_apply]

theorem sectionalCurv_comm (x : M) (u v : TangentSpace I x) :
    S.sectionalCurv x u v = S.sectionalCurv x v u :=
  S.isMetricCompatible.sectionalCurvature_comm x u v

theorem sectionalCurv_smul_left (x : M) {c : ℝ} (hc : c ≠ 0) (u v : TangentSpace I x) :
    S.sectionalCurv x (c • u) v = S.sectionalCurv x u v :=
  S.metric.sectionalCurvature_smul_left S.cov x hc u v

theorem sectionalCurv_smul_right (x : M) {c : ℝ} (hc : c ≠ 0) (u v : TangentSpace I x) :
    S.sectionalCurv x u (c • v) = S.sectionalCurv x u v :=
  S.isMetricCompatible.sectionalCurvature_smul_right x hc u v

theorem sectionalCurv_add_smul_left (x : M) (c : ℝ) (u v : TangentSpace I x) :
    S.sectionalCurv x (u + c • v) v = S.sectionalCurv x u v :=
  S.isMetricCompatible.sectionalCurvature_add_smul_left x c u v

theorem sectionalCurv_add_smul_right (x : M) (c : ℝ) (u v : TangentSpace I x) :
    S.sectionalCurv x u (v + c • u) = S.sectionalCurv x u v :=
  S.isMetricCompatible.sectionalCurvature_add_smul_right x c u v

/-- Invariance of `sectionalCurv` under any invertible `2 × 2` linear change of basis. -/
theorem sectionalCurv_linear_comb (x : M) (u v : TangentSpace I x) {a b c d : ℝ}
    (hdet : a * d - b * c ≠ 0) :
    S.sectionalCurv x (a • u + b • v) (c • u + d • v) = S.sectionalCurv x u v := by
  rw [sectionalCurv_eq_div_pi1, sectionalCurv_eq_div_pi1, S.pi1_apply_swap_mid,
    S.pi1_apply_swap_mid, S.metric.planeDisc_linear_comb]
  have hnum : S.curv x (a • u + b • v) (c • u + d • v) (c • u + d • v) (a • u + b • v) =
      (a * d - b * c) ^ 2 * S.curv x u v v u := by
    have hvuuv : S.curv x v u u v = S.curv x u v v u := by
      rw [S.curv_antisymm_first x v u, S.curv_antisymm_last x u v u v]; ring
    have huvuv := S.curv_antisymm_last x u v u v
    have hvu := S.curv_antisymm_first x v u v u
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      S.curv_self_left, S.curv_self_right, hvuuv, huvuv, hvu]; ring
  rw [hnum, mul_div_mul_left _ _ (pow_ne_zero 2 hdet)]

/-- `(M, J, g)` has **pointwise constant holomorphic sectional curvature** `H₀` at `x` if every
non-degenerate holomorphic pair `(u, J_x u)` has sectional curvature `H₀`. -/
def HasPointwiseConstHolomorphicSectionalCurv (x : M) (H₀ : ℝ) : Prop :=
  ∀ u : TangentSpace I x,
    S.metric.IsNonDegeneratePlane x u (S.J x u) → S.sectionalCurv x u (S.J x u) = H₀

theorem hasPointwiseConstHolomorphicSectionalCurv_def (x : M) (H₀ : ℝ) :
    S.HasPointwiseConstHolomorphicSectionalCurv x H₀ ↔
      ∀ u : TangentSpace I x,
        S.metric.IsNonDegeneratePlane x u (S.J x u) → S.sectionalCurv x u (S.J x u) = H₀ :=
  Iff.rfl

@[simp, grind =] theorem hasPointwiseConstHolomorphicSectionalCurv_iff (x : M) (H₀ : ℝ) :
    S.HasPointwiseConstHolomorphicSectionalCurv x H₀ ↔
      ∀ u : TangentSpace I x,
        S.metric.IsNonDegeneratePlane x u (S.J x u) → S.sectionalCurv x u (S.J x u) = H₀ :=
  Iff.rfl

/-- Basis-invariance of pointwise constant holomorphic sectional curvature across arbitrary
spanning pairs `(u, v)` of any holomorphic `2`-plane `p`. -/
theorem hasPointwiseConstHolomorphicSectionalCurv_iff_forall_holomorphicPlane
    (x : M) (H₀ : ℝ) :
    S.HasPointwiseConstHolomorphicSectionalCurv x H₀ ↔
      ∀ (p : Submodule ℝ (TangentSpace I x)), S.IsHolomorphicPlane x p →
        ∀ u v : TangentSpace I x, u ∈ p → v ∈ p →
          S.metric.IsNonDegeneratePlane x u v → S.sectionalCurv x u v = H₀ := by
  constructor
  · intro h p hp u v hu hv hnd
    have hp' := (S.isHolomorphicPlane_iff x p).1 hp
    have hu0 : u ≠ 0 := by rintro rfl; simp at hnd
    have hsp := (S.isHolomorphicPlane_iff x _).1 (S.isHolomorphicPlane_span_self_J x hu0)
    have hsp_le : Submodule.span ℝ {u, S.J x u} ≤ p :=
      Submodule.span_le.2 (Set.pair_subset hu (hp'.2 u hu))
    have hsp_eq : Submodule.span ℝ {u, S.J x u} = p :=
      Submodule.eq_of_le_of_finrank_eq hsp_le (by rw [hsp.1, hp'.1])
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 (hsp_eq ▸ hv)
    have hdisc : S.metric.planeDisc x u (a • u + b • S.J x u) =
        b ^ 2 * S.metric.planeDisc x u (S.J x u) := by
      simpa using S.metric.planeDisc_linear_comb x u (S.J x u) 1 0 a b
    rw [ContMDiffNondegenerateMetric.isNonDegeneratePlane_iff, hdisc, mul_ne_zero_iff] at hnd
    have hb : b ≠ 0 := fun hb0 ↦ hnd.1 (by simp [hb0])
    have hlin := S.sectionalCurv_linear_comb x u (S.J x u) (a := 1) (b := 0) (c := a) (d := b)
      (by simpa using hb)
    simp only [one_smul, zero_smul, add_zero] at hlin
    rw [hlin]
    exact h u ((ContMDiffNondegenerateMetric.isNonDegeneratePlane_iff _ _ _ _).2 hnd.2)
  · intro h u hnd
    exact h (Submodule.span ℝ {u, S.J x u}) (S.isNonDegenerateHolomorphic_self_J x hnd) u
      (S.J x u) (Submodule.subset_span (Set.mem_insert u _))
      (Submodule.subset_span (Set.mem_insert_of_mem u rfl)) hnd

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma exists_metric_self_ne_zero (x : M) (hnt : Nontrivial (TangentSpace I x)) :
    ∃ v₀ : TangentSpace I x, S.metric x v₀ v₀ ≠ 0 := by
  by_contra h; push Not at h
  obtain ⟨w, hw⟩ := exists_ne (0 : TangentSpace I x)
  refine hw ((S.metric.nondegenerate x).1 w fun v ↦ ?_)
  have h1 := h (w + v); have h2 := h w; have h3 := h v
  change S.metric x (w + v) (w + v) = 0 at h1
  simp only [map_add, add_apply, S.metric.apply_comm x v w, h2, h3] at h1
  have hlin : 2 * S.metric x w v = 0 := by linarith
  exact (mul_eq_zero.mp hlin).resolve_left two_ne_zero

private lemma quad_curv_eq_zero_of_const_holomorphic (x : M) {H₀ : ℝ}
    (h : S.HasPointwiseConstHolomorphicSectionalCurv x H₀) (u : TangentSpace I x) :
    (S.curv x - H₀ • S.pi1 x) u (S.J x u) (S.J x u) u = 0 := by
  set T := S.curv x - H₀ • S.pi1 x
  have hU : ∀ w : TangentSpace I x,
      S.metric x w w ^ 2 + S.metric x w (S.J x w) ^ 2 ≠ 0 →
        T w (S.J x w) (S.J x w) w = 0 := fun w hw ↦ by
    have hsec := h w ((S.isNonDegeneratePlane_self_J_iff x w).2 hw)
    have hpi : S.pi1 x w (S.J x w) (S.J x w) w ≠ 0 := by rw [S.pi1_self_J]; exact neg_ne_zero.2 hw
    rw [S.sectionalCurv_eq_div_pi1, div_eq_iff hpi] at hsec
    simp only [T, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]; linarith
  by_cases hdim : Module.finrank ℝ (TangentSpace I x) = 0
  · have : Subsingleton (TangentSpace I x) := Module.finrank_zero_iff.1 hdim
    rw [Subsingleton.elim u 0]; simp
  · have : Nontrivial (TangentSpace I x) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (Nat.pos_of_ne_zero hdim)
    obtain ⟨v₀, hv₀⟩ := S.exists_metric_self_ne_zero x inferInstance
    let a₀ := S.metric x u u; let a₁ := 2 * S.metric x u v₀; let a₂ := S.metric x v₀ v₀
    let b₀ := S.metric x u (S.J x u); let b₁ := 2 * S.metric x u (S.J x v₀)
    let b₂ := S.metric x v₀ (S.J x v₀)
    let q : Polynomial ℝ := Polynomial.C (a₀ ^ 2 + b₀ ^ 2) +
      Polynomial.C (2 * a₀ * a₁ + 2 * b₀ * b₁) * Polynomial.X +
      Polynomial.C (2 * a₀ * a₂ + a₁ ^ 2 + 2 * b₀ * b₂ + b₁ ^ 2) * Polynomial.X ^ 2 +
      Polynomial.C (2 * a₁ * a₂ + 2 * b₁ * b₂) * Polynomial.X ^ 3 +
      Polynomial.C (a₂ ^ 2 + b₂ ^ 2) * Polynomial.X ^ 4
    have hq_eval (t : ℝ) : q.eval t =
        S.metric x (u + t • v₀) (u + t • v₀) ^ 2 +
          S.metric x (u + t • v₀) (S.J x (u + t • v₀)) ^ 2 := by
      have hvu : S.metric x v₀ (S.J x u) = S.metric x u (S.J x v₀) := by
        rw [S.metric.apply_comm x v₀ (S.J x u), S.metric_J_apply]
      simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_pow, map_add, map_smul, add_apply, smul_apply,
        smul_eq_mul, S.metric.apply_comm x v₀ u, hvu, a₀, a₁, a₂, b₀, b₁, b₂]; ring
    have hq_ne : q ≠ 0 := fun hq0 ↦ by
      have hc := congrArg (fun r : Polynomial ℝ ↦ r.coeff 4) hq0
      simp only [q, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_zero, Nat.reduceEqDiff, ite_false, zero_add] at hc
      have hX2 : (Polynomial.X ^ 2 : Polynomial ℝ).coeff 4 = 0 := by simp [Polynomial.coeff_X_pow]
      have hX3 : (Polynomial.X ^ 3 : Polynomial ℝ).coeff 4 = 0 := by simp [Polynomial.coeff_X_pow]
      have hX4 : (Polynomial.X ^ 4 : Polynomial ℝ).coeff 4 = 1 := by simp [Polynomial.coeff_X_pow]
      rw [hX2, hX3, hX4] at hc
      have : 0 < a₂ ^ 2 + b₂ ^ 2 := by positivity
      linarith
    let p : Polynomial ℝ :=
      Polynomial.C (T u (S.J x u) (S.J x u) u) +
        Polynomial.C (T v₀ (S.J x u) (S.J x u) u + T u (S.J x v₀) (S.J x u) u +
          T u (S.J x u) (S.J x v₀) u + T u (S.J x u) (S.J x u) v₀) * Polynomial.X +
        Polynomial.C (T v₀ (S.J x v₀) (S.J x u) u + T v₀ (S.J x u) (S.J x v₀) u +
          T v₀ (S.J x u) (S.J x u) v₀ + T u (S.J x v₀) (S.J x v₀) u +
          T u (S.J x v₀) (S.J x u) v₀ + T u (S.J x u) (S.J x v₀) v₀) * Polynomial.X ^ 2 +
        Polynomial.C (T u (S.J x v₀) (S.J x v₀) v₀ + T v₀ (S.J x u) (S.J x v₀) v₀ +
          T v₀ (S.J x v₀) (S.J x u) v₀ + T v₀ (S.J x v₀) (S.J x v₀) u) * Polynomial.X ^ 3 +
        Polynomial.C (T v₀ (S.J x v₀) (S.J x v₀) v₀) * Polynomial.X ^ 4
    have hp_eval (t : ℝ) : p.eval t =
        T (u + t • v₀) (S.J x (u + t • v₀)) (S.J x (u + t • v₀)) (u + t • v₀) := by
      simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_pow, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul]; ring
    have hp_zero : p = 0 := by
      by_contra hp_ne
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (p.roots.toFinset ∪ q.roots.toFinset)
      simp only [Finset.mem_union, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne,
        Polynomial.mem_roots hq_ne, not_or, Polynomial.IsRoot.def] at ht
      exact ht.1 (by rw [hp_eval]; exact hU (u + t • v₀) (by rw [← hq_eval]; exact ht.2))
    have h0 := congrArg (fun r : Polynomial ℝ ↦ r.eval 0) hp_zero
    rwa [hp_eval 0, Polynomial.eval_zero, zero_smul, add_zero] at h0

/-- **Theorem A (Djelepov–Gribachev 1985 characterization)**: `(M, J, g)` has pointwise constant
holomorphic sectional curvature `H₀` at `x` if and only if
`ℒ(R)(u, v, w, z) = 8 H₀ (π₁(u, v, w, z) + π₂(u, v, w, z))` for all `u, v, w, z ∈ T_x M`. -/
theorem hasPointwiseConstHolomorphicSectionalCurv_iff_djelepovLHS (x : M) (H₀ : ℝ) :
    S.HasPointwiseConstHolomorphicSectionalCurv x H₀ ↔
      ∀ u v w z : TangentSpace I x,
        S.djelepovLHS x (S.curv x) u v w z =
          8 * H₀ * (S.pi1 x u v w z + S.pi2 x u v w z) := by
  constructor
  · intro h u v w z
    let T := S.curv x - H₀ • S.pi1 x
    have h1 : ∀ a b c d, T a b c d = -T b a c d := fun a b c d ↦ by
      simp only [T, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [S.curv_antisymm_first x a b, S.pi1_antisymm_first x a b]; ring
    have h2 : ∀ a b c d, T a b c d = -T a b d c := fun a b c d ↦ by
      simp only [T, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [S.curv_antisymm_last x a b c d, S.pi1_antisymm_last x a b c d]; ring
    have hswap : ∀ a b c d, T a b c d = T c d a b := fun a b c d ↦ by
      simp only [T, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [S.curv_swap_pairs x a b c d, S.pi1_swap_pairs x a b c d]
    have h3 : ∀ a b c d, T a b c d + T b c a d + T c a b d = 0 := fun a b c d ↦ by
      simp only [T, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      linear_combination S.curv_cyclic_eq_zero x a b c d - H₀ * S.pi1_cyclic_eq_zero x a b c d
    have hP : ∀ a b c d, permPolar (S.J x).toLinearMap T a b c d = 0 := fun a b c d ↦
      permPolar_eq_zero_of_self (S.J x).toLinearMap T h1 h2 hswap
        (S.quad_curv_eq_zero_of_const_holomorphic x h) a b c d
    have hL : S.djelepovLHS x T u v w z = 0 := by
      have hid :=
        djelepov_eq_permPolar (S.J x).toLinearMap (S.J_apply_J x) T h1 h2 hswap h3 u v w z
      rw [S.djelepovLHS_def, show (S.J x : TangentSpace I x → TangentSpace I x) =
        (S.J x).toLinearMap from rfl, hid, hP, hP, hP]; ring
    have hsub := S.djelepovLHS_sub x (S.curv x) (H₀ • S.pi1 x) u v w z
    rw [S.djelepovLHS_smul, S.djelepovLHS_pi1] at hsub
    change S.djelepovLHS x T u v w z = _ at hsub; linarith
  · intro h u hnd
    have hev := h u (S.J x u) (S.J x u) u
    have hLHS : S.djelepovLHS x (S.curv x) u (S.J x u) (S.J x u) u =
        16 * S.curv x u (S.J x u) (S.J x u) u := by
      have h1 : S.curv x (S.J x u) u u (S.J x u) = S.curv x u (S.J x u) (S.J x u) u := by
        rw [S.curv_antisymm_first x (S.J x u) u, S.curv_antisymm_last x u (S.J x u) u]; ring
      have h2 := S.curv_antisymm_last x u (S.J x u) u (S.J x u)
      have h3 := S.curv_antisymm_first x (S.J x u) u (S.J x u) u
      simp only [djelepovLHS_def, S.J_apply_J, map_neg, LinearMap.neg_apply,
        S.curv_self_left, h1, h2, h3]; ring
    rw [hLHS, S.pi2_self_J] at hev
    have hpi : S.pi1 x u (S.J x u) (S.J x u) u ≠ 0 := by
      rw [S.pi1_apply_swap_mid]
      exact (ContMDiffNondegenerateMetric.isNonDegeneratePlane_iff _ _ _ _).1 hnd
    rw [S.sectionalCurv_eq_div_pi1, div_eq_iff hpi]; linarith

omit [T2Space M] in
private lemma sum_dualBasis_antisymm {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (B : LinearMap.BilinForm ℝ (TangentSpace I x))
    (hB : ∀ u v, B u v = -B v u) :
    ∑ i, B ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b i) (b i) = 0 := by
  have h1 :=
    (LinearMap.BilinForm.metricTrace_flip (S.metric.symm x) (S.metric.nondegenerate x) B).symm
  have hflip : B.flip = -B := by ext u v; exact hB v u
  rw [hflip, LinearMap.BilinForm.metricTrace_neg] at h1
  have htr : (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x) B = 0 := by linarith
  rwa [LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (S.metric.nondegenerate x) B b] at htr

omit [T2Space M] in
private lemma sum_dualBasis_antisymm_J {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (B : LinearMap.BilinForm ℝ (TangentSpace I x))
    (hB : ∀ u v, B u v = -B v u) :
    ∑ i, B (S.J x ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b i)) (b i) =
      0 := by
  let d := (S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b
  have h1 : ∑ i, B (S.J x (d i)) (b i) = ∑ i, B (d i) (S.J x (b i)) := by
    simpa only [TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
      J_apply] using (S.isNordenMetric x).sum_dualBasis_J_left_eq_right B b
  have h2 : ∑ i, B (d i) (S.J x (b i)) = ∑ i, B (b i) (S.J x (d i)) := by
    have hl := LinearMap.BilinForm.metricTrace_eq_sum_dualBasis (S.metric x).toBilinForm
      (S.metric.nondegenerate x) (B.compRight (S.J x).toLinearMap) b
    have hr := LinearMap.BilinForm.metricTrace_eq_sum_dualBasis_symm (S.metric.symm x)
      (S.metric.nondegenerate x) (B.compRight (S.J x).toLinearMap) b
    exact hl.symm.trans hr
  have h3 : ∑ i, B (b i) (S.J x (d i)) = -∑ i, B (S.J x (d i)) (b i) := by
    simp_rw [hB _ (S.J x (d _)), Finset.sum_neg_distrib]
  linarith

omit [T2Space M] in
private lemma sum_dualBasis_J_shift {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (B : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    ∑ i, B (S.J x ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b i)) (b i) =
      ∑ i, B ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b i) (S.J x (b i)) := by
  simpa only [TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    J_apply] using (S.isNordenMetric x).sum_dualBasis_J_left_eq_right B b

omit [T2Space M] in
private lemma sum_dualBasis_J_both_shift {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (B : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    ∑ i, B (S.J x ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b i))
        (S.J x (b i)) =
      -∑ i, B ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b i) (b i) := by
  simpa only [TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    J_apply] using (S.isNordenMetric x).sum_dualBasis_J_both B b

omit [T2Space M] in
private lemma sum_dualBasis_swap {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (B : LinearMap.BilinForm ℝ (TangentSpace I x)) :
    ∑ i, B (b i) ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b i) =
      ∑ i, B ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b i) (b i) := by
  rw [← LinearMap.BilinForm.metricTrace_eq_sum_dualBasis_symm (S.metric.symm x)
      (S.metric.nondegenerate x) B b,
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis (S.metric x).toBilinForm
      (S.metric.nondegenerate x) B b]


omit [T2Space M] in
private def curvSlice12 (x : M) (a d' : TangentSpace I x) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  (S.curv x a).compr₂ (LinearMap.applyₗ d')

omit [T2Space M] in
private def curvSlice14 (x : M) (b c : TangentSpace I x) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  (LinearMap.applyₗ c).comp ((S.curv x).flip b)

omit [T2Space M] in
private def curvSliceFirst (x : M) (c d' : TangentSpace I x) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  (S.curv x).compr₂ ((LinearMap.applyₗ d').comp (LinearMap.applyₗ c))

omit [FiniteDimensional ℝ E] [T2Space M] in
private lemma sum_dualBasis_metric_mul_bilin {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (B : LinearMap.BilinForm ℝ (TangentSpace I x))
    (u v : TangentSpace I x) :
    ∑ i, S.metric x ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b i) u *
      B v (b i) = B v u := by
  let d := (S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b
  have hrepr (i) : S.metric x (d i) u = b.repr u i := by
    have hdd := LinearMap.BilinForm.dualBasis_dualBasis
      (S.metric.nondegenerate x) (S.metric.symm x) b
    have hr := LinearMap.BilinForm.dualBasis_repr_apply (S.metric.nondegenerate x) d u i
    rw [hdd, (S.metric.symm x).eq u (d i)] at hr
    exact hr.symm
  rw [show (∑ i, S.metric x (d i) u * B v (b i)) = ∑ i, b.repr u i * B v (b i) from
    Finset.sum_congr rfl fun i _ ↦ by rw [hrepr]]
  conv_rhs => rw [← b.sum_repr u]
  simp only [map_sum, map_smul, smul_eq_mul]

private lemma sum_dualBasis_djelepovLHS_curv {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) :
    ∑ i, ∑ j, S.djelepovLHS x (S.curv x)
        ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b i)
        ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b j)
        (b j) (b i) =
      8 * (S.scalarCurv x + S.secondAssociatedScalarCurv x) := by
  let d := (S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b
  have t1 : ∑ i, ∑ j, S.curv x (d i) (d j) (b j) (b i) = S.scalarCurv x :=
    (S.scalarCurv_eq_double_sum_dualBasis x b).symm
  have t2 : ∑ i, ∑ j, S.curv x (d i) (d j) (S.J x (b j)) (S.J x (b i)) =
      S.secondAssociatedScalarCurv x := (S.secondAssociatedScalarCurv_eq_sum_dualBasis x b).symm
  have t3 : ∑ i, ∑ j, S.curv x (S.J x (d i)) (S.J x (d j)) (b j) (b i) =
      S.secondAssociatedScalarCurv x := by
    have hsj (i : ι) : ∑ j, S.curv x (S.J x (d i)) (S.J x (d j)) (b j) (b i) =
        ∑ j, S.curv x (S.J x (d i)) (d j) (S.J x (b j)) (b i) :=
      S.sum_dualBasis_J_shift x b (S.curvSlice12 x (S.J x (d i)) (b i))
    have hsi (j : ι) : ∑ i, S.curv x (S.J x (d i)) (d j) (S.J x (b j)) (b i) =
        ∑ i, S.curv x (d i) (d j) (S.J x (b j)) (S.J x (b i)) :=
      S.sum_dualBasis_J_shift x b (S.curvSlice14 x (d j) (S.J x (b j)))
    simp_rw [hsj]; rw [Finset.sum_comm]; simp_rw [hsi]; rw [Finset.sum_comm]; exact t2
  have t4 : ∑ i, ∑ j, S.curv x (S.J x (d i)) (S.J x (d j)) (S.J x (b j)) (S.J x (b i)) =
      S.scalarCurv x := by
    have hsj (i : ι) : ∑ j, S.curv x (S.J x (d i)) (S.J x (d j)) (S.J x (b j)) (S.J x (b i)) =
        -∑ j, S.curv x (S.J x (d i)) (d j) (b j) (S.J x (b i)) :=
      S.sum_dualBasis_J_both_shift x b (S.curvSlice12 x (S.J x (d i)) (S.J x (b i)))
    have hsi (j : ι) : ∑ i, S.curv x (S.J x (d i)) (d j) (b j) (S.J x (b i)) =
        -∑ i, S.curv x (d i) (d j) (b j) (b i) :=
      S.sum_dualBasis_J_both_shift x b (S.curvSlice14 x (d j) (b j))
    simp_rw [hsj, Finset.sum_neg_distrib]; rw [Finset.sum_comm]
    simp_rw [hsi, Finset.sum_neg_distrib, neg_neg]; rw [Finset.sum_comm]; exact t1
  have t5 : ∑ i, ∑ j, S.curv x (S.J x (d j)) (S.J x (b j)) (d i) (b i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      have hs1 := S.sum_dualBasis_J_both_shift x b (S.curvSliceFirst x (d i) (b i))
      have hs2 := S.sum_dualBasis_antisymm x b (S.curvSliceFirst x (d i) (b i))
        (fun u v ↦ S.curv_antisymm_first x u v (d i) (b i))
      exact hs1.trans (by rw [hs2, neg_zero])
  have t6 : ∑ i, ∑ j, S.curv x (S.J x (d i)) (S.J x (b j)) (d j) (b i) =
      S.secondAssociatedScalarCurv x := by
    have hsi (j : ι) : ∑ i, S.curv x (S.J x (d i)) (S.J x (b j)) (d j) (b i) =
        ∑ i, S.curv x (d i) (S.J x (b j)) (d j) (S.J x (b i)) :=
      S.sum_dualBasis_J_shift x b (S.curvSlice14 x (S.J x (b j)) (d j))
    rw [Finset.sum_comm]; simp_rw [hsi]; rw [Finset.sum_comm, ← t2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsw1 : ∑ j, S.curv x (d i) (S.J x (b j)) (d j) (S.J x (b i)) =
        ∑ j, S.curv x (d i) (S.J x (d j)) (b j) (S.J x (b i)) :=
      S.sum_dualBasis_swap x b ((S.curvSlice12 x (d i) (S.J x (b i))).compLeft
        (S.J x).toLinearMap)
    have hsh : ∑ j, S.curv x (d i) (S.J x (d j)) (b j) (S.J x (b i)) =
        ∑ j, S.curv x (d i) (d j) (S.J x (b j)) (S.J x (b i)) :=
      S.sum_dualBasis_J_shift x b (S.curvSlice12 x (d i) (S.J x (b i)))
    exact hsw1.trans hsh
  have t7 : ∑ i, ∑ j, S.curv x (d j) (b j) (S.J x (d i)) (S.J x (b i)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ S.sum_dualBasis_antisymm x b
      (S.curvSliceFirst x (S.J x (d i)) (S.J x (b i))) (fun u v ↦ S.curv_antisymm_first x u v _ _)
  have t8 : ∑ i, ∑ j, S.curv x (d i) (b j) (S.J x (d j)) (S.J x (b i)) =
      S.secondAssociatedScalarCurv x := by
    rw [← t2]
    exact Finset.sum_congr rfl fun i _ ↦ S.sum_dualBasis_swap x b
      ((S.curvSlice12 x (d i) (S.J x (b i))).compRight (S.J x).toLinearMap)
  have t9 : ∑ i, ∑ j, S.curv x (S.J x (d i)) (b j) (d j) (S.J x (b i)) = -S.scalarCurv x := by
    have hsi (j : ι) : ∑ i, S.curv x (S.J x (d i)) (b j) (d j) (S.J x (b i)) =
        -∑ i, S.curv x (d i) (b j) (d j) (b i) :=
      S.sum_dualBasis_J_both_shift x b (S.curvSlice14 x (b j) (d j))
    rw [Finset.sum_comm, ← t1, ← Finset.sum_neg_distrib]
    simp_rw [hsi, Finset.sum_neg_distrib]; rw [Finset.sum_comm]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦
      S.sum_dualBasis_swap x b (S.curvSlice12 x (d i) (b i)))
  have t10 : ∑ i, ∑ j, S.curv x (S.J x (d j)) (b j) (d i) (S.J x (b i)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ S.sum_dualBasis_antisymm_J x b
      (S.curvSliceFirst x (d i) (S.J x (b i))) (fun u v ↦ S.curv_antisymm_first x u v _ _)
  have t11 : ∑ i, ∑ j, S.curv x (d i) (S.J x (b j)) (S.J x (d j)) (b i) = -S.scalarCurv x := by
    rw [← t1, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (S.sum_dualBasis_swap x b
      (((S.curvSlice12 x (d i) (b i)).compLeft (S.J x).toLinearMap).compRight
        (S.J x).toLinearMap)).trans (S.sum_dualBasis_J_both_shift x b
      (S.curvSlice12 x (d i) (b i)))
  have t12 : ∑ i, ∑ j, S.curv x (b j) (S.J x (d j)) (S.J x (d i)) (b i) = 0 := by
    have hneg : ∀ i j, S.curv x (b j) (S.J x (d j)) (S.J x (d i)) (b i) =
        -S.curv x (S.J x (d j)) (b j) (S.J x (d i)) (b i) :=
      fun i j ↦ S.curv_antisymm_first x (b j) (S.J x (d j)) (S.J x (d i)) (b i)
    simp_rw [hneg, Finset.sum_neg_distrib]
    have hsz : ∑ i, ∑ j, S.curv x (S.J x (d j)) (b j) (S.J x (d i)) (b i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ S.sum_dualBasis_antisymm_J x b
        (S.curvSliceFirst x (S.J x (d i)) (b i)) (fun u v ↦ S.curv_antisymm_first x u v _ _)
    rw [hsz, neg_zero]
  have t12' : ∑ i, ∑ j, S.curv x (d i) (S.J x (b i)) (S.J x (d j)) (b j) = 0 := by
    have hswap12 : ∀ i j, S.curv x (d i) (S.J x (b i)) (S.J x (d j)) (b j) =
        S.curv x (S.J x (d j)) (b j) (d i) (S.J x (b i)) :=
      fun i j ↦ S.curv_swap_pairs x (d i) (S.J x (b i)) (S.J x (d j)) (b j)
    simp_rw [hswap12]; exact t10
  simp only [djelepovLHS_def, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  change 3 * (∑ i, ∑ j, S.curv x (d i) (d j) (b j) (b i) +
      ∑ i, ∑ j, S.curv x (d i) (d j) (S.J x (b j)) (S.J x (b i)) +
      ∑ i, ∑ j, S.curv x (S.J x (d i)) (S.J x (d j)) (b j) (b i) +
      ∑ i, ∑ j, S.curv x (S.J x (d i)) (S.J x (d j)) (S.J x (b j)) (S.J x (b i))) -
    ∑ i, ∑ j, S.curv x (S.J x (d j)) (S.J x (b j)) (d i) (b i) +
    ∑ i, ∑ j, S.curv x (S.J x (d i)) (S.J x (b j)) (d j) (b i) -
    ∑ i, ∑ j, S.curv x (d j) (b j) (S.J x (d i)) (S.J x (b i)) +
    ∑ i, ∑ j, S.curv x (d i) (b j) (S.J x (d j)) (S.J x (b i)) -
    ∑ i, ∑ j, S.curv x (S.J x (d i)) (b j) (d j) (S.J x (b i)) +
    ∑ i, ∑ j, S.curv x (S.J x (d j)) (b j) (d i) (S.J x (b i)) -
    ∑ i, ∑ j, S.curv x (d i) (S.J x (b j)) (S.J x (d j)) (b i) +
    ∑ i, ∑ j, S.curv x (d j) (S.J x (b j)) (S.J x (d i)) (b i) =
    8 * (S.scalarCurv x + S.secondAssociatedScalarCurv x)
  rw [Finset.sum_comm (f := fun i j ↦ S.curv x (d j) (S.J x (b j)) (S.J x (d i)) (b i)),
    t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12']; ring

omit [T2Space M] in
private lemma sum_dualBasis_pi1_add_pi2 {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) :
    ∑ i, ∑ j, (S.pi1 x ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b i)
        ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b j) (b j) (b i) +
      S.pi2 x ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b i)
        ((S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b j) (b j) (b i)) =
      4 * (S.halfDim : ℝ) ^ 2 := by
  let d := (S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b
  have hne : Nonempty M := ⟨x⟩
  have hcard : (Fintype.card ι : ℝ) = 2 * (S.halfDim : ℝ) := by
    rw [← Module.finrank_eq_card_basis b,
      show Module.finrank ℝ (TangentSpace I x) = 2 * S.halfDim from S.finrank_eq_two_mul_halfDim]
    push_cast; rfl
  have hd_self (k : ι) : S.metric x (d k) (b k) = 1 := by
    simpa only [ContinuousLinearMap.toBilinForm_apply, ↓reduceIte] using
      LinearMap.BilinForm.apply_dualBasis_left (S.metric.nondegenerate x) b k k
  have hpi1 : ∑ i, ∑ j, S.pi1 x (d i) (d j) (b j) (b i) =
      (2 * (S.halfDim : ℝ)) ^ 2 - 2 * (S.halfDim : ℝ) := by
    simp only [pi1_apply, Finset.sum_sub_distrib, hd_self, mul_one]
    have h2 : ∀ i j, S.metric x (d i) (b j) * S.metric x (d j) (b i) =
        if i = j then 1 else 0 := fun i j ↦ by
      have ha := LinearMap.BilinForm.apply_dualBasis_left (S.metric.nondegenerate x) b i j
      have hb := LinearMap.BilinForm.apply_dualBasis_left (S.metric.nondegenerate x) b j i
      change S.metric x (d i) (b j) = if j = i then 1 else 0 at ha
      change S.metric x (d j) (b i) = if i = j then 1 else 0 at hb
      rw [ha, hb]; split_ifs with h1' h2' h2'
      · simp
      · exact False.elim (h2' h1'.symm)
      · exact False.elim (h1' h2'.symm)
      · simp
    simp_rw [h2]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hcard]; ring
  have hpi2 : ∑ i, ∑ j, S.pi2 x (d i) (d j) (b j) (b i) = 2 * (S.halfDim : ℝ) := by
    simp only [pi2_apply, Finset.sum_sub_distrib]
    have htr : ∑ i, S.metric x (d i) (S.J x (b i)) = 0 := by
      have hm : (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
          ((S.metric x).toBilinForm.compRight (S.J x).toLinearMap) =
          ∑ i, S.metric x (d i) (S.J x (b i)) :=
        LinearMap.BilinForm.metricTrace_eq_sum_dualBasis (S.metric x).toBilinForm
          (S.metric.nondegenerate x) ((S.metric x).toBilinForm.compRight (S.J x).toLinearMap) b
      have hmc := LinearMap.BilinForm.metricTrace_compRight (S.metric.symm x)
        (S.metric.nondegenerate x) (S.J x).toLinearMap
      have htrJ := (S.toAlmostComplex.almostComplexStructureAt x).trace_J_eq_zero
      rw [TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap] at htrJ
      rw [← hm, hmc]; exact htrJ
    have hfirst :
        ∑ i, ∑ j, S.metric x (d j) (S.J x (b j)) * S.metric x (d i) (S.J x (b i)) = 0 := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum, htr, mul_zero]
    have hsecond : ∑ i, ∑ j, S.metric x (d i) (S.J x (b j)) * S.metric x (d j) (S.J x (b i)) =
        -(2 * (S.halfDim : ℝ)) := by
      rw [Finset.sum_comm]
      have hterm : ∀ j, ∑ i, S.metric x (d i) (S.J x (b j)) * S.metric x (d j) (S.J x (b i)) =
          -1 := fun j ↦ by
        have hmul := S.sum_dualBasis_metric_mul_bilin x b (S.metric x).toBilinForm
          (S.J x (b j)) (S.J x (d j))
        have hstep : ∀ i, S.metric x (d i) (S.J x (b j)) * S.metric x (d j) (S.J x (b i)) =
            S.metric x (d i) (S.J x (b j)) * (S.metric x).toBilinForm (S.J x (d j)) (b i) :=
          fun i ↦ by
            congr 1
            change S.metric x (d j) (S.J x (b i)) = S.metric x (S.J x (d j)) (b i)
            exact (S.metric_J_apply x (d j) (b i)).symm
        simp_rw [hstep]
        rw [hmul]
        change S.metric x (S.J x (d j)) (S.J x (b j)) = -1
        rw [S.metric_J_J, hd_self j]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_neg_one, hcard]
    rw [hfirst, hsecond]; ring
  have hsplit : ∑ i, ∑ j, (S.pi1 x (d i) (d j) (b j) (b i) + S.pi2 x (d i) (d j) (b j) (b i)) =
      (∑ i, ∑ j, S.pi1 x (d i) (d j) (b j) (b i)) +
        ∑ i, ∑ j, S.pi2 x (d i) (d j) (b j) (b i) := by
    simp only [Finset.sum_add_distrib]
  change ∑ i, ∑ j, (S.pi1 x (d i) (d j) (b j) (b i) + S.pi2 x (d i) (d j) (b j) (b i)) = _
  rw [hsplit, hpi1, hpi2]; ring

/-- **Djelepov–Gribachev trace formula**: whenever the Djelepov–Gribachev tensor identity holds at
`x` with parameter `H₀`, contracting twice against `g⁻¹` gives `4 n² H₀ = τ(x) + τ**(x)`. -/
theorem four_mul_halfDim_sq_mul_eq_scalarCurv_add_secondAssociatedScalarCurv_of_djelepov
    (x : M) {H₀ : ℝ}
    (h : ∀ u v w z : TangentSpace I x,
      S.djelepovLHS x (S.curv x) u v w z = 8 * H₀ * (S.pi1 x u v w z + S.pi2 x u v w z)) :
    4 * (S.halfDim : ℝ) ^ 2 * H₀ = S.scalarCurv x + S.secondAssociatedScalarCurv x := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (S.metric x).toBilinForm.dualBasis (S.metric.nondegenerate x) b
  have hsum : ∑ i, ∑ j, S.djelepovLHS x (S.curv x) (d i) (d j) (b j) (b i) =
      8 * H₀ * ∑ i, ∑ j, (S.pi1 x (d i) (d j) (b j) (b i) +
        S.pi2 x (d i) (d j) (b j) (b i)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ h (d i) (d j) (b j) (b i)
  rw [S.sum_dualBasis_djelepovLHS_curv x b, S.sum_dualBasis_pi1_add_pi2 x b] at hsum; linarith

/-- **Djelepov–Gribachev trace formula**: if `(M, J, g)` has pointwise constant holomorphic
sectional curvature `H₀` at `x`, then `4 n² H₀ = τ(x) + τ**(x)`. -/
theorem four_mul_halfDim_sq_mul_eq_scalarCurv_add_secondAssociatedScalarCurv
    (x : M) {H₀ : ℝ} (h : S.HasPointwiseConstHolomorphicSectionalCurv x H₀) :
    4 * (S.halfDim : ℝ) ^ 2 * H₀ = S.scalarCurv x + S.secondAssociatedScalarCurv x :=
  S.four_mul_halfDim_sq_mul_eq_scalarCurv_add_secondAssociatedScalarCurv_of_djelepov x
    ((S.hasPointwiseConstHolomorphicSectionalCurv_iff_djelepovLHS x H₀).1 h)

/-- In positive dimension `halfDim > 0`, pointwise constant holomorphic sectional curvature `H₀`
at `x` equals `(τ(x) + τ**(x)) / (4 n²)`. -/
theorem eq_scalarCurv_add_secondAssociatedScalarCurv_div (x : M) {H₀ : ℝ}
    (hn : 0 < S.halfDim) (h : S.HasPointwiseConstHolomorphicSectionalCurv x H₀) :
    H₀ = (S.scalarCurv x + S.secondAssociatedScalarCurv x) / (4 * (S.halfDim : ℝ) ^ 2) := by
  have hpos : 0 < 4 * (S.halfDim : ℝ) ^ 2 := by
    have : (0 : ℝ) < S.halfDim := Nat.cast_pos.mpr hn; positivity
  rw [eq_div_iff hpos.ne']
  linarith [S.four_mul_halfDim_sq_mul_eq_scalarCurv_add_secondAssociatedScalarCurv x h]

end SectionalAndDjelepov

end Manifold.NordenStructure

end
