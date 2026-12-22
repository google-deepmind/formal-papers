module

public import PaperLib.GroupTheory.Growth.Basic
public import PaperLib.GroupTheory.AsymptoticRigidity.LowerCentralRank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.GroupTheory.Nilpotent.Gruenberg
import PaperLib.GroupTheory.Nilpotent.ResidualFiniteness

/-!
# Symmetric 2-Step Lie Embedding for Torsion-Free Nilpotent Groups

This module constructs a discrete symmetric 2-step Lie embedding
$\Phi \colon G \hookrightarrow (\mathbb{R}^a \times \mathbb{R}^b, \ast)$ for every finitely
generated torsion-free nilpotent group $G$ of step at most $2$, where
$(x, z) \ast (x', z') = (x + x', z + z' + \tfrac{1}{2}\omega(x, x'))$ with $\omega$ skew-symmetric
bilinear and $a + 2b = D_{\mathrm{BG}}(G, 2)$.

## Main declarations

* `PaperLib.GroupTheory.Growth.TwoStepLaw`: skew-symmetric bilinear 2-step group law on
  $\mathbb{R}^a \times \mathbb{R}^b$.
* `PaperLib.GroupTheory.Growth.TwoStepEmbedding`: discrete symmetric 2-step embedding package for
  a group $G$, including discreteness (`TwoStepEmbedding.discrete`) and finite box intersections
  (`TwoStepEmbedding.finite_box`).
* `PaperLib.GroupTheory.Growth.exists_twoStepEmbedding`: every finitely generated torsion-free
  group $G$ with $\gamma_3(G) = 1$ admits a `TwoStepEmbedding G`.

## References

- M. Stoll, *On the asymptotics of the growth of 2-step nilpotent groups*,
  J. London Math. Soc. (2) 58(1) (1998), 38–48.
- A. I. Malcev, *On a class of homogeneous spaces*, Izv. Akad. Nauk SSSR Ser. Mat. 13 (1949),
  9–32.
-/

public section

open scoped BigOperators Pointwise commutatorElement

namespace PaperLib.GroupTheory.Growth

section TwoStepAlgebra

/-! ### Symmetric 2-Step Model and Discrete Embedding -/

/-- A 2-step skew-symmetric bilinear form `ω : ℝ^a × ℝ^a → ℝ^b` defines a group law on
`ℝ^a × ℝ^b` via `(x, z) * (x', z') = (x + x', z + z' + (1/2) • ω x x')`. -/
structure TwoStepLaw (a b : ℕ) where
  /-- The skew-symmetric bilinear commutator form $\omega \colon \mathbb{R}^a \times \mathbb{R}^a
  \to \mathbb{R}^b$. -/
  ω : (Fin a → ℝ) →ₗ[ℝ] (Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ)
  /-- Skew-symmetry $\omega(x, x) = 0$. -/
  skew : ∀ x, ω x x = 0

/-- Antisymmetry $\omega(y, x) = -\omega(x, y)$ of a 2-step law. -/
theorem TwoStepLaw.skew_symm {a b : ℕ} (L : TwoStepLaw a b) (x y : Fin a → ℝ) :
    L.ω y x = -L.ω x y := by
  have h := L.skew (x + y)
  simp only [map_add, LinearMap.add_apply, L.skew, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Symmetric 2-step group multiplication
$(x, z) \ast (x', z') = (x + x', z + z' + \tfrac{1}{2}\omega(x, x'))$. -/
@[expose] noncomputable def TwoStepLaw.mul {a b : ℕ} (L : TwoStepLaw a b)
    (p q : (Fin a → ℝ) × (Fin b → ℝ)) : (Fin a → ℝ) × (Fin b → ℝ) :=
  (p.1 + q.1, p.2 + q.2 + (1 / 2 : ℝ) • L.ω p.1 q.1)

/-- Definitional equation for `TwoStepLaw.mul`. -/
theorem TwoStepLaw.mul_def {a b : ℕ} (L : TwoStepLaw a b)
    (p q : (Fin a → ℝ) × (Fin b → ℝ)) :
    L.mul p q = (p.1 + q.1, p.2 + q.2 + (1 / 2 : ℝ) • L.ω p.1 q.1) := rfl

/-- Group inversion $(x, z)^{-1} = (-x, -z)$ in the symmetric 2-step model. -/
@[expose] def TwoStepLaw.inv {a b : ℕ} (_L : TwoStepLaw a b)
    (p : (Fin a → ℝ) × (Fin b → ℝ)) : (Fin a → ℝ) × (Fin b → ℝ) :=
  (-p.1, -p.2)

/-- Definitional equation for `TwoStepLaw.inv`. -/
theorem TwoStepLaw.inv_def {a b : ℕ} (L : TwoStepLaw a b)
    (p : (Fin a → ℝ) × (Fin b → ℝ)) :
    L.inv p = (-p.1, -p.2) := rfl

/-- Associativity of `TwoStepLaw.mul`. -/
theorem TwoStepLaw.mul_assoc {a b : ℕ} (L : TwoStepLaw a b)
    (p q r : (Fin a → ℝ) × (Fin b → ℝ)) :
    L.mul (L.mul p q) r = L.mul p (L.mul q r) := by
  apply Prod.ext
  · exact add_assoc p.1 q.1 r.1
  · simp only [TwoStepLaw.mul, map_add, LinearMap.add_apply, smul_add]
    abel

/-- Left identity `(0, 0)` for `TwoStepLaw.mul`. -/
@[simp] theorem TwoStepLaw.zero_mul {a b : ℕ} (L : TwoStepLaw a b)
    (p : (Fin a → ℝ) × (Fin b → ℝ)) : L.mul (0, 0) p = p := by
  ext i <;> simp [TwoStepLaw.mul]

/-- Right identity `(0, 0)` for `TwoStepLaw.mul`. -/
@[simp] theorem TwoStepLaw.mul_zero {a b : ℕ} (L : TwoStepLaw a b)
    (p : (Fin a → ℝ) × (Fin b → ℝ)) : L.mul p (0, 0) = p := by
  ext i <;> simp [TwoStepLaw.mul]

/-- Left inverse law for `TwoStepLaw.inv`. -/
@[simp] theorem TwoStepLaw.inv_mul {a b : ℕ} (L : TwoStepLaw a b)
    (p : (Fin a → ℝ) × (Fin b → ℝ)) : L.mul (L.inv p) p = (0, 0) := by
  apply Prod.ext
  · simp [TwoStepLaw.mul, TwoStepLaw.inv]
  · simp [TwoStepLaw.mul, TwoStepLaw.inv, map_neg, L.skew]

/-- Right inverse law for `TwoStepLaw.inv`. -/
@[simp] theorem TwoStepLaw.mul_inv {a b : ℕ} (L : TwoStepLaw a b)
    (p : (Fin a → ℝ) × (Fin b → ℝ)) : L.mul p (L.inv p) = (0, 0) := by
  apply Prod.ext
  · simp [TwoStepLaw.mul, TwoStepLaw.inv]
  · simp [TwoStepLaw.mul, TwoStepLaw.inv, map_neg, L.skew]

/-- Right multiplication by a central element `(0, z)` adds `z` to the second coordinate. -/
theorem TwoStepLaw.mul_central {a b : ℕ} (L : TwoStepLaw a b)
    (p : (Fin a → ℝ) × (Fin b → ℝ)) (z : Fin b → ℝ) :
    L.mul p (0, z) = (p.1, p.2 + z) := by
  ext i <;> simp [TwoStepLaw.mul]

/-- Left multiplication by a central element `(0, z)` adds `z` to the second coordinate. -/
theorem TwoStepLaw.central_mul {a b : ℕ} (L : TwoStepLaw a b)
    (z : Fin b → ℝ) (p : (Fin a → ℝ) × (Fin b → ℝ)) :
    L.mul (0, z) p = (p.1, z + p.2) := by
  ext i <;> simp [TwoStepLaw.mul]

/-- Commutator formula in the symmetric 2-step model: $[p, q] = (0, \omega(p_1, q_1))$. -/
theorem TwoStepLaw.comm_eq {a b : ℕ} (L : TwoStepLaw a b)
    (p q : (Fin a → ℝ) × (Fin b → ℝ)) :
    L.mul (L.mul (L.mul p q) (L.inv p)) (L.inv q) = (0, L.ω p.1 q.1) := by
  apply Prod.ext
  · ext i; simp [TwoStepLaw.mul, TwoStepLaw.inv]
  · ext j
    simp only [TwoStepLaw.mul, TwoStepLaw.inv, map_add, map_neg, LinearMap.add_apply,
      LinearMap.neg_apply, L.skew, L.skew_symm p.1 q.1, Pi.add_apply, Pi.neg_apply,
      Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    ring

/-- Product of a list of elements in the symmetric 2-step model. -/
@[expose] noncomputable def TwoStepLaw.listProd {a b : ℕ} (L : TwoStepLaw a b) :
    List ((Fin a → ℝ) × (Fin b → ℝ)) → (Fin a → ℝ) × (Fin b → ℝ)
  | [] => (0, 0)
  | p :: ps => L.mul p (L.listProd ps)

/-- Empty list product is `(0, 0)`. -/
@[simp] theorem TwoStepLaw.listProd_nil {a b : ℕ} (L : TwoStepLaw a b) :
    L.listProd [] = (0, 0) := rfl

/-- Cons formula for `TwoStepLaw.listProd`. -/
@[simp] theorem TwoStepLaw.listProd_cons {a b : ℕ} (L : TwoStepLaw a b)
    (p : (Fin a → ℝ) × (Fin b → ℝ)) (ps : List ((Fin a → ℝ) × (Fin b → ℝ))) :
    L.listProd (p :: ps) = L.mul p (L.listProd ps) := rfl

/-- List append multiplicativity for `TwoStepLaw.listProd`. -/
theorem TwoStepLaw.listProd_append {a b : ℕ} (L : TwoStepLaw a b)
    (l₁ l₂ : List ((Fin a → ℝ) × (Fin b → ℝ))) :
    L.listProd (l₁ ++ l₂) = L.mul (L.listProd l₁) (L.listProd l₂) := by
  induction l₁ with
  | nil => simp [TwoStepLaw.listProd, L.zero_mul]
  | cons p ps ih => simp [TwoStepLaw.listProd, ih, L.mul_assoc]

/-! #### Commutator identities in step-2 nilpotent groups -/

/-- In a step-$\le 2$ nilpotent group, every commutator lies in the center. -/
theorem commutator_mem_center_of_step2 {G : Type*} [Group G]
    (h2 : (⊤ : Subgroup G).lowerCentralSeries 2 = ⊥) (x y : G) :
    ⁅x, y⁆ ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff]
  intro g
  have hmem : ⁅⁅x, y⁆, g⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries 2 := by
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_succ,
      Subgroup.lowerCentralSeries_zero]
    exact Subgroup.commutator_mem_commutator
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))
      (Subgroup.mem_top g)
  rw [h2, Subgroup.mem_bot] at hmem
  exact (commutatorElement_eq_one_iff_commute.mp hmem).symm

/-- In a step-$\le 2$ nilpotent group, $xy = yx[x, y]$. -/
theorem mul_comm_factor_of_step2 {G : Type*} [Group G]
    (h2 : (⊤ : Subgroup G).lowerCentralSeries 2 = ⊥) (x y : G) :
    x * y = y * x * ⁅x, y⁆ := by
  have hc := Subgroup.mem_center_iff.mp (commutator_mem_center_of_step2 h2 x y) (y * x)
  rw [hc, commutatorElement_def]
  group

private lemma comm_mul_left_of_step2 {G : Type*} [Group G]
    (h2 : (⊤ : Subgroup G).lowerCentralSeries 2 = ⊥) (x₁ x₂ y : G) :
    ⁅x₁ * x₂, y⁆ = ⁅x₁, y⁆ * ⁅x₂, y⁆ := by
  have hc1 := Subgroup.mem_center_iff.mp (commutator_mem_center_of_step2 h2 x₁ y)
  have hc2 := Subgroup.mem_center_iff.mp (commutator_mem_center_of_step2 h2 x₂ y)
  have h1 : x₁ * (x₂ * y) = y * (x₁ * x₂) * (⁅x₁, y⁆ * ⁅x₂, y⁆) := by
    calc x₁ * (x₂ * y) = x₁ * (y * x₂ * ⁅x₂, y⁆) := by rw [mul_comm_factor_of_step2 h2 x₂ y]
      _ = (x₁ * y) * x₂ * ⁅x₂, y⁆ := by group
      _ = (y * x₁ * ⁅x₁, y⁆) * x₂ * ⁅x₂, y⁆ := by rw [mul_comm_factor_of_step2 h2 x₁ y]
      _ = y * x₁ * (⁅x₁, y⁆ * x₂) * ⁅x₂, y⁆ := by group
      _ = y * x₁ * (x₂ * ⁅x₁, y⁆) * ⁅x₂, y⁆ := by rw [← hc1 x₂]
      _ = y * (x₁ * x₂) * (⁅x₁, y⁆ * ⁅x₂, y⁆) := by group
  have h2' : (x₁ * x₂) * y = y * (x₁ * x₂) * ⁅x₁ * x₂, y⁆ :=
    mul_comm_factor_of_step2 h2 (x₁ * x₂) y
  rw [mul_assoc] at h2'
  exact mul_left_cancel (h2'.symm.trans h1)

private lemma comm_mul_right_of_step2 {G : Type*} [Group G]
    (h2 : (⊤ : Subgroup G).lowerCentralSeries 2 = ⊥) (x y₁ y₂ : G) :
    ⁅x, y₁ * y₂⁆ = ⁅x, y₁⁆ * ⁅x, y₂⁆ := by
  have hc1 := Subgroup.mem_center_iff.mp (commutator_mem_center_of_step2 h2 x y₁)
  have h1 : x * (y₁ * y₂) = (y₁ * y₂) * x * (⁅x, y₁⁆ * ⁅x, y₂⁆) := by
    calc x * (y₁ * y₂) = (x * y₁) * y₂ := by group
      _ = (y₁ * x * ⁅x, y₁⁆) * y₂ := by rw [mul_comm_factor_of_step2 h2 x y₁]
      _ = y₁ * x * (⁅x, y₁⁆ * y₂) := by group
      _ = y₁ * x * (y₂ * ⁅x, y₁⁆) := by rw [← hc1 y₂]
      _ = y₁ * (x * y₂) * ⁅x, y₁⁆ := by group
      _ = y₁ * (y₂ * x * ⁅x, y₂⁆) * ⁅x, y₁⁆ := by rw [mul_comm_factor_of_step2 h2 x y₂]
      _ = (y₁ * y₂) * x * (⁅x, y₂⁆ * ⁅x, y₁⁆) := by group
      _ = (y₁ * y₂) * x * (⁅x, y₁⁆ * ⁅x, y₂⁆) := by rw [← hc1 ⁅x, y₂⁆]
  have h2' : x * (y₁ * y₂) = (y₁ * y₂) * x * ⁅x, y₁ * y₂⁆ :=
    mul_comm_factor_of_step2 h2 x (y₁ * y₂)
  exact mul_left_cancel (h2'.symm.trans h1)

private lemma comm_zpow_left_of_step2 {G : Type*} [Group G]
    (h2 : (⊤ : Subgroup G).lowerCentralSeries 2 = ⊥) (x y : G) (m : ℤ) :
    ⁅x ^ m, y⁆ = ⁅x, y⁆ ^ m := by
  let f : G →* G :=
    { toFun := fun g ↦ ⁅g, y⁆
      map_one' := by simp [commutatorElement_def]
      map_mul' := fun a b ↦ comm_mul_left_of_step2 h2 a b y }
  exact map_zpow f x m

private lemma comm_zpow_right_of_step2 {G : Type*} [Group G]
    (h2 : (⊤ : Subgroup G).lowerCentralSeries 2 = ⊥) (x y : G) (n : ℤ) :
    ⁅x, y ^ n⁆ = ⁅x, y⁆ ^ n := by
  let f : G →* G :=
    { toFun := fun g ↦ ⁅x, g⁆
      map_one' := by simp [commutatorElement_def]
      map_mul' := fun a b ↦ comm_mul_right_of_step2 h2 x a b }
  exact map_zpow f y n

/-- In a step-$\le 2$ nilpotent group, $x^m y^n = y^n x^m [x, y]^{mn}$. -/
theorem zpow_mul_zpow_of_step2 {G : Type*} [Group G]
    (h2 : (⊤ : Subgroup G).lowerCentralSeries 2 = ⊥) (x y : G) (m n : ℤ) :
    x ^ m * y ^ n = y ^ n * x ^ m * ⁅x, y⁆ ^ (m * n) := by
  rw [mul_comm_factor_of_step2 h2 (x ^ m) (y ^ n), comm_zpow_left_of_step2 h2,
    comm_zpow_right_of_step2 h2, ← zpow_mul, mul_comm n m]

/-! #### Discrete embedding of torsion-free step-2 nilpotent groups -/

/-- A discrete symmetric 2-step Lie embedding of a group `G` into
$(\mathbb{R}^a \times \mathbb{R}^b, \ast)$ with $a + 2b = D_{\mathrm{BG}}(G, 2)$. -/
structure TwoStepEmbedding (G : Type*) [Group G] where
  /-- Abelianization rank $a = \mathrm{rk}_0(G/\gamma_2(G))$. -/
  a : ℕ
  /-- Second lower central rank $b = \mathrm{rk}_0(\gamma_2(G))$. -/
  b : ℕ
  /-- Skew-symmetric 2-step group law on $\mathbb{R}^a \times \mathbb{R}^b$. -/
  law : TwoStepLaw a b
  /-- The group embedding $\Phi \colon G \to \mathbb{R}^a \times \mathbb{R}^b$. -/
  Φ : G → (Fin a → ℝ) × (Fin b → ℝ)
  /-- $\Phi(1) = (0, 0)$. -/
  map_one : Φ 1 = (0, 0)
  /-- Multiplicativity of $\Phi$. -/
  map_mul : ∀ g h, Φ (g * h) = law.mul (Φ g) (Φ h)
  /-- Inversion equivariance of $\Phi$. -/
  map_inv : ∀ g, Φ g⁻¹ = law.inv (Φ g)
  /-- Integer first coordinates of $\Phi$. -/
  xInt : G → (Fin a → ℤ)
  /-- Integer asymmetric second coordinates before symmetrization. -/
  yInt : G → (Fin b → ℤ)
  /-- Asymmetric bilinear cocycle $B$ with $\omega(x, y) = B(x, y) - B(y, x)$. -/
  B : (Fin a → ℝ) →ₗ[ℝ] (Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ)
  /-- First coordinate equals `xInt`. -/
  hx : ∀ g i, (Φ g).1 i = (xInt g i : ℝ)
  /-- Second coordinate equals `yInt - (1/2) • B(x, x)`. -/
  hz : ∀ g, (Φ g).2 = (fun j ↦ (yInt g j : ℝ)) - (1 / 2 : ℝ) • B (Φ g).1 (Φ g).1
  /-- Injectivity of `(xInt, yInt)`. -/
  inj_xy : ∀ g h, xInt g = xInt h → yInt g = yInt h → g = h
  /-- Generating sets span $\mathbb{R}^a$ in the first coordinate. -/
  span_x : ∀ S : Finset G, Subgroup.closure (S : Set G) = ⊤ →
    Submodule.span ℝ (Set.range fun s : S ↦ (Φ s.val).1) = ⊤
  /-- Commutators of generating sets span $\mathbb{R}^b$ via $\omega$. -/
  span_comm : ∀ S : Finset G, Subgroup.closure (S : Set G) = ⊤ →
    Submodule.span ℝ (Set.range fun p : S × S ↦ law.ω (Φ p.1.val).1 (Φ p.2.val).1) = ⊤
  /-- Homogeneous dimension $a + 2b = D_{\mathrm{BG}}(G, 2)$. -/
  deg_eq : a + 2 * b = Group.bassGuivarchStepSum G 2

/-- Discreteness of `TwoStepEmbedding.Φ`: the only element mapping into
$(-\tfrac{1}{2}, \tfrac{1}{2})^a \times (-\tfrac{1}{2}, \tfrac{1}{2})^b$ is `1`. -/
theorem TwoStepEmbedding.discrete {G : Type*} [Group G] (E : TwoStepEmbedding G)
    {g : G} (hx : ∀ i, |(E.Φ g).1 i| < 1 / 2) (hz : ∀ j, |(E.Φ g).2 j| < 1 / 2) :
    g = 1 := by
  have hx0 : E.xInt g = 0 := by
    ext i
    have hi : |(E.xInt g i : ℝ)| < 1 / 2 := by rw [← E.hx g i]; exact hx i
    have hlt : -(1 : ℝ) < (E.xInt g i : ℝ) ∧ (E.xInt g i : ℝ) < 1 := by
      have := abs_lt.mp hi; constructor <;> linarith
    have hi1 : (-1 : ℤ) < E.xInt g i := by exact_mod_cast hlt.1
    have hi2 : E.xInt g i < (1 : ℤ) := by exact_mod_cast hlt.2
    simp only [Pi.zero_apply]
    omega
  have hΦ1 : (E.Φ g).1 = 0 := by ext i; rw [E.hx g i, hx0]; simp
  have hy0 : E.yInt g = 0 := by
    ext j
    have hj := hz j
    simp only [E.hz g, hΦ1, map_zero, smul_zero, sub_zero] at hj
    have hlt : -(1 : ℝ) < (E.yInt g j : ℝ) ∧ (E.yInt g j : ℝ) < 1 := by
      have := abs_lt.mp hj; constructor <;> linarith
    have hj1 : (-1 : ℤ) < E.yInt g j := by exact_mod_cast hlt.1
    have hj2 : E.yInt g j < (1 : ℤ) := by exact_mod_cast hlt.2
    simp only [Pi.zero_apply]
    omega
  have hx1 : E.xInt 1 = 0 := by
    ext i
    have : (E.xInt 1 i : ℝ) = 0 := by rw [← E.hx 1 i, E.map_one]; rfl
    exact_mod_cast this
  have hy1 : E.yInt 1 = 0 := by
    ext j
    have h1 : (E.Φ 1).2 j = 0 := by rw [E.map_one]; rfl
    have h1' : (E.Φ 1).1 = 0 := by rw [E.map_one]
    simp only [E.hz 1, h1', map_zero, smul_zero, sub_zero] at h1
    exact_mod_cast h1
  exact E.inj_xy g 1 (hx0.trans hx1.symm) (hy0.trans hy1.symm)

/-- Only finitely many group elements map into any bounded coordinate box. -/
theorem TwoStepEmbedding.finite_box {G : Type*} [Group G] (E : TwoStepEmbedding G)
    (R₁ R₂ : ℝ) :
    {g : G | (∀ i, |(E.Φ g).1 i| ≤ R₁) ∧ (∀ j, |(E.Φ g).2 j| ≤ R₂)}.Finite := by
  let M_B : ℝ := ∑ i : Fin E.a, ∑ k : Fin E.a, ∑ j : Fin E.b,
    |E.B (Pi.single i 1) (Pi.single k 1) j|
  let R₁' : ℝ := max 0 R₁
  let R₂' : ℝ := max 0 R₂
  let N₁ : ℕ := ⌈R₁'⌉₊
  let N₂ : ℕ := ⌈R₂' + (1 / 2 : ℝ) * (R₁' ^ 2 * M_B)⌉₊
  let box : Finset ((Fin E.a → ℤ) × (Fin E.b → ℤ)) :=
    (Fintype.piFinset fun _ : Fin E.a ↦ Finset.Icc (-(N₁ : ℤ)) (N₁ : ℤ)) ×ˢ
      (Fintype.piFinset fun _ : Fin E.b ↦ Finset.Icc (-(N₂ : ℤ)) (N₂ : ℤ))
  refine Set.Finite.of_finite_image (f := fun g ↦ (E.xInt g, E.yInt g)) ?_
    (fun g₁ _ g₂ _ h ↦ E.inj_xy g₁ g₂ (congrArg Prod.fst h) (congrArg Prod.snd h))
  refine (box.finite_toSet).subset ?_
  rintro _ ⟨g, ⟨hg1, hg2⟩, rfl⟩
  rw [Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
  have hB_bd : ∀ j : Fin E.b, |E.B (E.Φ g).1 (E.Φ g).1 j| ≤ R₁' ^ 2 * M_B := by
    intro j
    have hdecomp (x : Fin E.a → ℝ) : x = ∑ i : Fin E.a, x i • Pi.single i (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have hval : E.B (E.Φ g).1 (E.Φ g).1 j =
        ∑ i : Fin E.a, ∑ k : Fin E.a,
          (E.Φ g).1 i * (E.Φ g).1 k * E.B (Pi.single i 1) (Pi.single k 1) j := by
      have h1 : E.B (E.Φ g).1 (E.Φ g).1 =
          ∑ k : Fin E.a, (E.Φ g).1 k •
            ∑ i : Fin E.a, (E.Φ g).1 i • E.B (Pi.single i 1) (Pi.single k 1) := by
        conv_lhs => rw [hdecomp (E.Φ g).1]
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
      rw [h1]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hval]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hi : |(E.Φ g).1 i| ≤ R₁' := (hg1 i).trans (le_max_right 0 R₁)
    have hk : |(E.Φ g).1 k| ≤ R₁' := (hg1 k).trans (le_max_right 0 R₁)
    have hprod : |(E.Φ g).1 i * (E.Φ g).1 k| ≤ R₁' ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul hi hk (abs_nonneg _) (le_max_left 0 R₁)
    have hsingle : |E.B (Pi.single i 1) (Pi.single k 1) j| ≤
        ∑ j' : Fin E.b, |E.B (Pi.single i 1) (Pi.single k 1) j'| :=
      Finset.single_le_sum (f := fun j' ↦ |E.B (Pi.single i 1) (Pi.single k 1) j'|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    rw [abs_mul]
    exact mul_le_mul hprod hsingle (abs_nonneg _) (sq_nonneg R₁')
  refine ⟨fun i ↦ Finset.mem_Icc.mpr (abs_le.mp ?_), fun j ↦ Finset.mem_Icc.mpr (abs_le.mp ?_)⟩
  · have : |(E.xInt g i : ℝ)| ≤ (N₁ : ℝ) := by
      rw [← E.hx g i]
      exact (hg1 i).trans ((le_max_right 0 R₁).trans (Nat.le_ceil R₁'))
    exact_mod_cast this
  · have hy_eq : (E.yInt g j : ℝ) = (E.Φ g).2 j + (1 / 2 : ℝ) * E.B (E.Φ g).1 (E.Φ g).1 j := by
      have h := congrFun (E.hz g) j
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
      linarith
    have hy_bd : |(E.yInt g j : ℝ)| ≤ (N₂ : ℝ) := by
      rw [hy_eq]
      refine (abs_add_le _ _).trans ?_
      have h1 : |(E.Φ g).2 j| ≤ R₂' := (hg2 j).trans (le_max_right 0 R₂)
      have h2 : |(1 / 2 : ℝ) * E.B (E.Φ g).1 (E.Φ g).1 j| ≤ (1 / 2 : ℝ) * (R₁' ^ 2 * M_B) := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
        exact mul_le_mul_of_nonneg_left (hB_bd j) (by positivity)
      exact (add_le_add h1 h2).trans (Nat.le_ceil _)
    exact_mod_cast hy_bd

private lemma exists_freeAbelian_equiv {Q : Type*} [CommGroup Q] [Group.FG Q]
    [IsMulTorsionFree Q] :
    Nonempty (Q ≃* (Fin (Group.mulTorsionFreeRank Q) → Multiplicative ℤ)) := by
  obtain ⟨T, _, _, ⟨eQ⟩⟩ := Group.exists_mulEquiv_pi_int_prod_finite Q
  have hT1 (t : T) : t = 1 := by
    have hpow : (eQ.symm (1, t)) ^ Nat.card T = 1 := by
      rw [← map_pow, show ((1 : Fin (Group.mulTorsionFreeRank Q) → Multiplicative ℤ), t) ^
        Nat.card T = 1 from Prod.ext (one_pow _) pow_card_eq_one', map_one]
    exact congrArg Prod.snd (eQ.symm.injective <|
      (Group.isMulTorsionFree_iff_pow_eq_one.mp inferInstance
        (Nat.card T) Nat.card_pos _ hpow).trans (map_one eQ.symm).symm)
  exact ⟨eQ.trans
    { toFun := Prod.fst, invFun := fun f ↦ (f, 1)
      left_inv := fun ⟨_, t⟩ ↦ Prod.ext rfl (hT1 t).symm, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }⟩

private lemma list_prod_mul_zpow_of_step2 {G : Type*} [Group G]
    (h2 : (⊤ : Subgroup G).lowerCentralSeries 2 = ⊥)
    (l : List (G × ℤ)) (y : G) (n : ℤ) :
    (l.map fun p ↦ p.1 ^ p.2).prod * y ^ n =
      y ^ n * (l.map fun p ↦ p.1 ^ p.2).prod * (l.map fun p ↦ ⁅p.1, y⁆ ^ (p.2 * n)).prod := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons]
    have hc_zpow (k : ℤ) : ⁅p.1, y⁆ ^ k ∈ Subgroup.center G :=
      Subgroup.zpow_mem _ (commutator_mem_center_of_step2 h2 p.1 y) k
    have hcomm_ps : Commute (⁅p.1, y⁆ ^ (p.2 * n)) (ps.map fun q ↦ q.1 ^ q.2).prod :=
      (Subgroup.mem_center_iff.mp (hc_zpow (p.2 * n)) _).symm
    calc p.1 ^ p.2 * (ps.map fun q ↦ q.1 ^ q.2).prod * y ^ n
        = p.1 ^ p.2 * ((ps.map fun q ↦ q.1 ^ q.2).prod * y ^ n) := by group
      _ = p.1 ^ p.2 * (y ^ n * (ps.map fun q ↦ q.1 ^ q.2).prod *
            (ps.map fun q ↦ ⁅q.1, y⁆ ^ (q.2 * n)).prod) := by rw [ih]
      _ = (p.1 ^ p.2 * y ^ n) * (ps.map fun q ↦ q.1 ^ q.2).prod *
            (ps.map fun q ↦ ⁅q.1, y⁆ ^ (q.2 * n)).prod := by group
      _ = (y ^ n * p.1 ^ p.2 * ⁅p.1, y⁆ ^ (p.2 * n)) * (ps.map fun q ↦ q.1 ^ q.2).prod *
            (ps.map fun q ↦ ⁅q.1, y⁆ ^ (q.2 * n)).prod := by rw [zpow_mul_zpow_of_step2 h2]
      _ = y ^ n * p.1 ^ p.2 * (⁅p.1, y⁆ ^ (p.2 * n) * (ps.map fun q ↦ q.1 ^ q.2).prod) *
            (ps.map fun q ↦ ⁅q.1, y⁆ ^ (q.2 * n)).prod := by group
      _ = y ^ n * p.1 ^ p.2 * ((ps.map fun q ↦ q.1 ^ q.2).prod * ⁅p.1, y⁆ ^ (p.2 * n)) *
            (ps.map fun q ↦ ⁅q.1, y⁆ ^ (q.2 * n)).prod := by rw [hcomm_ps.eq]
      _ = y ^ n * (p.1 ^ p.2 * (ps.map fun q ↦ q.1 ^ q.2).prod) *
            (⁅p.1, y⁆ ^ (p.2 * n) * (ps.map fun q ↦ ⁅q.1, y⁆ ^ (q.2 * n)).prod) := by group

private lemma section_mul_of_step2 {G : Type*} [Group G]
    (h2 : (⊤ : Subgroup G).lowerCentralSeries 2 = ⊥) {a : ℕ} (u : Fin a → G)
    (l : List (Fin a)) (hl : l.Pairwise (· < ·)) (x x' : Fin a → ℤ) :
    (l.map fun i ↦ u i ^ x i).prod * (l.map fun i ↦ u i ^ x' i).prod =
      (l.map fun i ↦ u i ^ (x i + x' i)).prod *
        (l.flatMap fun j ↦ (l.filter fun i ↦ j < i).map
          fun i ↦ ⁅u i, u j⁆ ^ (x i * x' j)).prod := by
  induction l with
  | nil => simp
  | cons j js ih =>
    rw [List.pairwise_cons] at hl
    obtain ⟨hj_lt, hjs_pw⟩ := hl
    simp only [List.map_cons, List.prod_cons, List.flatMap_cons, List.prod_append]
    have hfilt_j : (j :: js).filter (fun i ↦ j < i) = js := by
      rw [List.filter_cons_of_neg (by simp)]
      exact List.filter_eq_self.mpr fun i hi ↦ decide_eq_true (hj_lt i hi)
    have hfilt_js : ∀ k ∈ js, (j :: js).filter (fun i ↦ k < i) = js.filter (fun i ↦ k < i) := by
      intro k hk
      have hnot : ¬ k < j := not_lt.mpr (hj_lt k hk).le
      rw [List.filter_cons_of_neg (by simp [hnot])]
    have hflat_eq : js.flatMap (fun k ↦ ((j :: js).filter fun i ↦ k < i).map
          fun i ↦ ⁅u i, u k⁆ ^ (x i * x' k)) =
        js.flatMap (fun k ↦ (js.filter fun i ↦ k < i).map fun i ↦ ⁅u i, u k⁆ ^ (x i * x' k)) :=
      List.flatMap_congr fun k hk ↦ by rw [hfilt_js k hk]
    rw [hfilt_j, hflat_eq]
    set P₁ := (js.map fun i ↦ u i ^ x i).prod
    set P₂ := (js.map fun i ↦ u i ^ x' i).prod
    set C₁ := (js.map fun i ↦ ⁅u i, u j⁆ ^ (x i * x' j)).prod
    have hC₁_center : C₁ ∈ Subgroup.center G :=
      Subgroup.list_prod_mem _ fun g hg ↦ by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
        exact Subgroup.zpow_mem _ (commutator_mem_center_of_step2 h2 (u i) (u j)) _
    have hpull : P₁ * u j ^ x' j = u j ^ x' j * P₁ * C₁ := by
      have h := list_prod_mul_zpow_of_step2 h2 (js.map fun i ↦ (u i, x i)) (u j) (x' j)
      simpa only [P₁, C₁, List.map_map, Function.comp_def] using h
    have hC₁_comm : Commute C₁ P₂ := (Subgroup.mem_center_iff.mp hC₁_center P₂).symm
    calc u j ^ x j * P₁ * (u j ^ x' j * P₂)
        = u j ^ x j * (P₁ * u j ^ x' j) * P₂ := by group
      _ = u j ^ x j * (u j ^ x' j * P₁ * C₁) * P₂ := by rw [hpull]
      _ = (u j ^ x j * u j ^ x' j) * P₁ * (C₁ * P₂) := by group
      _ = u j ^ (x j + x' j) * P₁ * (P₂ * C₁) := by rw [← zpow_add, hC₁_comm.eq]
      _ = u j ^ (x j + x' j) * (P₁ * P₂) * C₁ := by group
      _ = u j ^ (x j + x' j) * ((js.map fun i ↦ u i ^ (x i + x' i)).prod *
            (js.flatMap fun k ↦ (js.filter fun i ↦ k < i).map
              fun i ↦ ⁅u i, u k⁆ ^ (x i * x' k)).prod) * C₁ := by rw [ih hjs_pw]
      _ = u j ^ (x j + x' j) * (js.map fun i ↦ u i ^ (x i + x' i)).prod *
            (C₁ * (js.flatMap fun k ↦ (js.filter fun i ↦ k < i).map
              fun i ↦ ⁅u i, u k⁆ ^ (x i * x' k)).prod) := by
          have hC₁_comm_flat : Commute C₁ (js.flatMap fun k ↦ (js.filter fun i ↦ k < i).map
              fun i ↦ ⁅u i, u k⁆ ^ (x i * x' k)).prod :=
            (Subgroup.mem_center_iff.mp hC₁_center _).symm
          rw [mul_assoc, mul_assoc, ← hC₁_comm_flat.eq]; group

/-- Every finitely generated torsion-free nilpotent group of step at most $2$ admits a discrete
symmetric 2-step Lie embedding `TwoStepEmbedding G`. -/
theorem exists_twoStepEmbedding {G : Type*} [Group G] [Group.FG G] [IsMulTorsionFree G]
    (h2 : (⊤ : Subgroup G).lowerCentralSeries 2 = ⊥) :
    Nonempty (TwoStepEmbedding G) := by
  classical
  have hnil : Group.IsNilpotent G := Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨2, h2⟩
  let A : Subgroup G := (Group.lowerCentralSeriesOne G 2).isolator
  have hA_norm : A.Normal :=
    Subgroup.instNormalIsolatorOfIsLocallyNilpotent (Group.lowerCentralSeriesOne G 2)
  have hA_center : A ≤ Subgroup.center G := fun a ha ↦ by
    obtain ⟨m, hm, ham⟩ := Subgroup.mem_isolator_iff_exists_pow_mem.mp ha
    rw [Subgroup.mem_center_iff]
    intro g
    have hcomm_mem : ⁅a ^ m, g⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries 2 := by
      rw [Subgroup.lowerCentralSeries_succ]
      exact Subgroup.commutator_mem_commutator ham (Subgroup.mem_top g)
    rw [h2, Subgroup.mem_bot, ← zpow_natCast a m, comm_zpow_left_of_step2 h2 a g (m : ℤ),
      zpow_natCast] at hcomm_mem
    have h1 : ⁅a, g⁆ = 1 :=
      Group.isMulTorsionFree_iff_pow_eq_one.mp inferInstance m hm _ hcomm_mem
    exact (commutatorElement_eq_one_iff_commute.mp h1).symm
  have hfgA : Group.FG A := (Group.fg_iff_subgroup_fg A).mpr <|
    Subgroup.wellFoundedGT_iff_forall_fg.mp Subgroup.wellFoundedGT_of_fg_of_isNilpotent A
  let _ : CommGroup A :=
    { (inferInstance : Group A) with
      mul_comm := fun x y ↦ Subtype.ext (Subgroup.mem_center_iff.mp
          (hA_center x.property) y.val).symm }
  let Q := G ⧸ A
  have hfgQ : Group.FG Q := Group.fg_of_surjective (QuotientGroup.mk'_surjective A)
  let _ : CommGroup Q :=
    { (inferInstance : Group Q) with
      mul_comm := by
        rintro ⟨x⟩ ⟨y⟩
        apply QuotientGroup.eq.mpr
        have hcomm : ⁅y⁻¹, x⁻¹⁆ ∈ A :=
          (Group.lowerCentralSeriesOne G 2).le_isolator <| by
            rw [Group.lowerCentralSeriesOne_two_eq_commutator]
            exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
        simpa [commutatorElement_def, mul_assoc] using hcomm }
  have htfQ : IsMulTorsionFree Q :=
    QuotientGroup.isMulTorsionFree_iff_powSaturated.mpr
      (Group.lowerCentralSeriesOne G 2).powSaturated_isolator
  have htfA : IsMulTorsionFree A :=
    Group.isMulTorsionFree_iff_pow_eq_one.mpr fun m hm x hx ↦
      Subtype.ext (Group.isMulTorsionFree_iff_pow_eq_one.mp inferInstance m hm x.val
        (by simpa using congrArg Subtype.val hx))
  have hrkQ : Group.mulTorsionFreeRank Q = Group.lowerCentralFactorRank G 1 := by
    let _ : CommGroup (Group.LowerCentralFactor G 1) := Group.commGroupLowerCentralFactor G 1
    let φ : Group.LowerCentralFactor G 1 →* Q :=
      QuotientGroup.lift
        ((Group.lowerCentralSeriesOne G 2).subgroupOf (Group.lowerCentralSeriesOne G 1))
        { toFun := fun x ↦ QuotientGroup.mk x.val
          map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
        fun _ hx ↦
          (QuotientGroup.eq_one_iff _).mpr ((Group.lowerCentralSeriesOne G 2).le_isolator hx)
    have hfgL : Group.FG (Group.LowerCentralFactor G 1) := Group.fg_lowerCentralFactor G le_rfl
    obtain ⟨Tor, _, _, ⟨eL⟩⟩ :=
      Group.exists_mulEquiv_pi_int_prod_finite (Group.LowerCentralFactor G 1)
    let ι : (Fin (Group.lowerCentralFactorRank G 1) → Multiplicative ℤ) →* Q :=
      φ.comp (eL.symm.toMonoidHom.comp (MonoidHom.inl _ _))
    have hι_inj : Function.Injective ι := (injective_iff_map_eq_one ι).mpr fun f hf ↦ by
      obtain ⟨⟨x, hx⟩, hwx⟩ := QuotientGroup.mk_surjective (eL.symm (f, 1))
      have hmem : x ∈ A := (QuotientGroup.eq_one_iff x).mp <| by
        change φ (QuotientGroup.mk ⟨x, hx⟩) = 1; rw [hwx]; exact hf
      obtain ⟨m, hm, hxm⟩ := Subgroup.mem_isolator_iff_exists_pow_mem.mp hmem
      have hwpow : (eL.symm (f, 1)) ^ m = 1 := by
        rw [← hwx, ← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).mpr hxm
      ext i
      have hfi : (f i) ^ m = 1 := by
        have h1 := congrArg (fun p ↦ p.1 i) (congrArg eL hwpow)
        rw [map_pow, MulEquiv.apply_symm_apply, map_one] at h1
        exact h1
      exact (show m = 0 ∨ f i = 1 by
        simpa [toAdd_pow] using congrArg Multiplicative.toAdd hfi).resolve_left hm.ne'
    have hfin_coker : Finite (Q ⧸ ι.range) := by
      have : Group.FG (Q ⧸ ι.range) := Group.fg_of_surjective (QuotientGroup.mk'_surjective ι.range)
      refine (Group.finite_iff_mulTorsionFreeRank_eq_zero (Q ⧸ ι.range)).mpr <|
        AddCommGroup.torsionFreeRank_eq_zero_of_isAddTorsion fun x ↦ ?_
      obtain ⟨q, hq⟩ := QuotientGroup.mk_surjective (Additive.toMul x)
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      let w : Group.LowerCentralFactor G 1 :=
        QuotientGroup.mk ⟨g, by rw [Group.lowerCentralSeriesOne_one]; trivial⟩
      have hφw : (QuotientGroup.mk g : Q) = φ w := rfl
      refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr
        ⟨Nat.card Tor, Nat.card_pos, Additive.toMul.injective ?_⟩
      rw [toMul_nsmul, toMul_zero, ← hq, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff,
        hφw, ← map_pow]
      refine ⟨(eL w).1 ^ Nat.card Tor, ?_⟩
      change φ (eL.symm ((eL w).1 ^ Nat.card Tor, 1)) = φ (w ^ Nat.card Tor)
      congr 1; apply eL.injective; rw [MulEquiv.apply_symm_apply, map_pow]
      exact Prod.ext rfl pow_card_eq_one'.symm
    rw [← Group.mulTorsionFreeRank_eq_of_injective_of_finite_quotient ι hι_inj,
      Group.mulTorsionFreeRank_pi_multiplicative_int]
  have hrkA : Group.mulTorsionFreeRank A = Group.lowerCentralFactorRank G 2 := by
    let _ : CommGroup (Group.LowerCentralFactor G 2) := Group.commGroupLowerCentralFactor G 2
    have h3bot : Group.lowerCentralSeriesOne G 3 = ⊥ := h2
    let φ : Group.LowerCentralFactor G 2 →* A :=
      QuotientGroup.lift
        ((Group.lowerCentralSeriesOne G 3).subgroupOf (Group.lowerCentralSeriesOne G 2))
        { toFun := fun x ↦ ⟨x.val, (Group.lowerCentralSeriesOne G 2).le_isolator x.property⟩
          map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
        fun x hx ↦ Subtype.ext (Subgroup.mem_bot.mp (h3bot ▸ hx))
    have hφ_inj : Function.Injective φ := (injective_iff_map_eq_one φ).mpr fun q hq ↦ by
      obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientGroup.mk_surjective q
      have hx1 : x = 1 := congrArg Subtype.val hq
      exact (QuotientGroup.eq_one_iff _).mpr
        (Subgroup.mem_subgroupOf.mpr (show x ∈ _ by rw [hx1]; exact one_mem _))
    have hfin_coker : Finite (A ⧸ φ.range) := by
      have : Group.FG (A ⧸ φ.range) := Group.fg_of_surjective (QuotientGroup.mk'_surjective φ.range)
      refine (Group.finite_iff_mulTorsionFreeRank_eq_zero (A ⧸ φ.range)).mpr <|
        AddCommGroup.torsionFreeRank_eq_zero_of_isAddTorsion fun x ↦ ?_
      obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (Additive.toMul x)
      obtain ⟨m, hm, ham⟩ := Subgroup.mem_isolator_iff_exists_pow_mem.mp a.property
      refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hm, Additive.toMul.injective ?_⟩
      rw [toMul_nsmul, toMul_zero, ← ha, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact ⟨QuotientGroup.mk ⟨a.val ^ m, ham⟩, Subtype.ext rfl⟩
    rw [← Group.mulTorsionFreeRank_eq_of_injective_of_finite_quotient φ hφ_inj]
    rfl
  obtain ⟨eQ⟩ := exists_freeAbelian_equiv (Q := Q)
  obtain ⟨eA⟩ := exists_freeAbelian_equiv (Q := A)
  rw [hrkQ] at eQ
  rw [hrkA] at eA
  set a : ℕ := Group.lowerCentralFactorRank G 1
  set b : ℕ := Group.lowerCentralFactorRank G 2
  let u : Fin a → G := fun i ↦
    (QuotientGroup.mk_surjective (eQ.symm (Pi.mulSingle i (Multiplicative.ofAdd 1)))).choose
  have hu_spec : ∀ i : Fin a, QuotientGroup.mk (u i) =
      eQ.symm (Pi.mulSingle i (Multiplicative.ofAdd 1)) := fun i ↦
    (QuotientGroup.mk_surjective _).choose_spec
  let σ : (Fin a → ℤ) → G := fun x ↦ ((List.finRange a).map fun i ↦ u i ^ x i).prod
  have hσ_mk (x : Fin a → ℤ) :
      eQ (QuotientGroup.mk (σ x)) = fun i ↦ Multiplicative.ofAdd (x i) := by
    let π := QuotientGroup.mk' A
    have hq : QuotientGroup.mk (σ x) = ∏ i : Fin a, (QuotientGroup.mk (u i) : Q) ^ x i := by
      change π ((List.finRange a).map fun i ↦ u i ^ x i).prod = _
      rw [map_list_prod, List.map_map, ← Fin.prod_ofFn]
      have hlist : List.ofFn (fun i : Fin a ↦ (QuotientGroup.mk (u i) : Q) ^ x i) =
          List.map (π ∘ fun i : Fin a ↦ u i ^ x i) (List.finRange a) :=
        List.ext_getElem (by simp) fun i hi _ ↦ by simp [π]
      rw [← hlist]
    rw [hq, map_prod]
    ext i
    simp_rw [map_zpow, hu_spec, MulEquiv.apply_symm_apply]
    rw [Finset.prod_apply, Finset.prod_eq_single i]
    · simp [← ofAdd_zsmul]
    · intro k _ hki; simp [Pi.mulSingle_eq_of_ne hki.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  let xInt : G → (Fin a → ℤ) := fun g i ↦ (eQ (QuotientGroup.mk g) i).toAdd
  have hrem_mem (g : G) : (σ (xInt g))⁻¹ * g ∈ A := by
    apply (QuotientGroup.eq_one_iff _).mp
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, inv_mul_eq_one]
    apply eQ.injective
    rw [hσ_mk]
    ext i; simp [xInt]
  let yInt : G → (Fin b → ℤ) := fun g j ↦ (eA ⟨(σ (xInt g))⁻¹ * g, hrem_mem g⟩ j).toAdd
  have hx_mul (g h : G) : xInt (g * h) = xInt g + xInt h := by
    ext i; simp [xInt, QuotientGroup.mk_mul, map_mul]
  have hcomm_A (x y : G) : ⁅x, y⁆ ∈ A :=
    (Group.lowerCentralSeriesOne G 2).le_isolator <| by
      rw [Group.lowerCentralSeriesOne_two_eq_commutator]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
  let cInt (i k : Fin a) : Fin b → ℤ := fun j ↦ (eA ⟨⁅u i, u k⁆, hcomm_A (u i) (u k)⟩ j).toAdd
  let cReal (i k : Fin a) : Fin b → ℝ := fun j ↦ (cInt i k j : ℝ)
  let B : (Fin a → ℝ) →ₗ[ℝ] (Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ) :=
    LinearMap.mk₂ ℝ (fun x y j ↦ ∑ k : Fin a, ∑ i : Fin a,
        if k < i then x i * y k * cReal i k j else 0)
      (fun x₁ x₂ y ↦ by
        ext j; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> ring)
      (fun r x y ↦ by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> ring)
      (fun x y₁ y₂ ↦ by
        ext j; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> ring)
      (fun r x y ↦ by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> ring)
  let ω : (Fin a → ℝ) →ₗ[ℝ] (Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ) :=
    LinearMap.mk₂ ℝ (fun x y ↦ B x y - B y x)
      (fun x₁ x₂ y ↦ by simp only [map_add, LinearMap.add_apply]; abel)
      (fun r x y ↦ by simp only [map_smul, LinearMap.smul_apply, smul_sub])
      (fun x y₁ y₂ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
      (fun r x y ↦ by simp only [map_smul, LinearMap.smul_apply, smul_sub])
  let law : TwoStepLaw a b := ⟨ω, fun x ↦ sub_self (B x x)⟩
  let Φ : G → (Fin a → ℝ) × (Fin b → ℝ) := fun g ↦
    (fun i ↦ (xInt g i : ℝ),
      (fun j ↦ (yInt g j : ℝ)) -
        (1 / 2 : ℝ) • B (fun i ↦ (xInt g i : ℝ)) (fun i ↦ (xInt g i : ℝ)))
  have hy_mul (g h : G) (j : Fin b) :
      (yInt (g * h) j : ℝ) = (yInt g j : ℝ) + (yInt h j : ℝ) +
        B (fun i ↦ (xInt g i : ℝ)) (fun i ↦ (xInt h i : ℝ)) j := by
    let ag : A := ⟨(σ (xInt g))⁻¹ * g, hrem_mem g⟩
    let ah : A := ⟨(σ (xInt h))⁻¹ * h, hrem_mem h⟩
    have hpw : (List.finRange a).Pairwise (· < ·) :=
      List.pairwise_iff_getElem.mpr fun _ _ _ _ hlt ↦ by simpa [Fin.lt_def] using hlt
    have hσ_prod := section_mul_of_step2 h2 u (List.finRange a) hpw (xInt g) (xInt h)
    set commProd := ((List.finRange a).flatMap fun k ↦
      ((List.finRange a).filter fun i ↦ k < i).map fun i ↦
        ⁅u i, u k⁆ ^ (xInt g i * xInt h k)).prod
    have hcommProd_mem : commProd ∈ A := Subgroup.list_prod_mem _ fun z hz ↦ by
      obtain ⟨k, _, hz1⟩ := List.mem_flatMap.mp hz
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz1
      exact Subgroup.zpow_mem _ (hcomm_A (u i) (u k)) _
    have hgh_eq : (σ (xInt (g * h)))⁻¹ * (g * h) = ag.val * ah.val * commProd := by
      have hg_eq : g = σ (xInt g) * ag.val := (mul_inv_cancel_left (σ (xInt g)) g).symm
      have hh_eq : h = σ (xInt h) * ah.val := (mul_inv_cancel_left (σ (xInt h)) h).symm
      have hag_c : Commute ag.val (σ (xInt h)) :=
        (Subgroup.mem_center_iff.mp (hA_center ag.property) _).symm
      have hcomm_c : Commute commProd (ag.val * ah.val) :=
        (Subgroup.mem_center_iff.mp (hA_center hcommProd_mem) _).symm
      have hσ_sum : σ (xInt (g * h)) = σ (xInt g + xInt h) := by rw [hx_mul]
      have hprod : g * h = σ (xInt g + xInt h) * (ag.val * ah.val * commProd) := by
        calc g * h = (σ (xInt g) * ag.val) * (σ (xInt h) * ah.val) := by
              conv_lhs => rw [hg_eq, hh_eq]
          _ = σ (xInt g) * (ag.val * σ (xInt h)) * ah.val := by group
          _ = σ (xInt g) * (σ (xInt h) * ag.val) * ah.val := by rw [hag_c.eq]
          _ = (σ (xInt g) * σ (xInt h)) * (ag.val * ah.val) := by group
          _ = (σ (xInt g + xInt h) * commProd) * (ag.val * ah.val) := by
              rw [show σ (xInt g) * σ (xInt h) = σ (xInt g + xInt h) * commProd from hσ_prod]
          _ = σ (xInt g + xInt h) * (commProd * (ag.val * ah.val)) := by group
          _ = σ (xInt g + xInt h) * (ag.val * ah.val * commProd) := by rw [hcomm_c.eq]
      rw [hσ_sum, hprod, inv_mul_cancel_left]
    have heA_eq : (⟨(σ (xInt (g * h)))⁻¹ * (g * h), hrem_mem (g * h)⟩ : A) =
        ag * ah * ⟨commProd, hcommProd_mem⟩ := Subtype.ext hgh_eq
    have hy_add : yInt (g * h) j = yInt g j + yInt h j +
        (eA ⟨commProd, hcommProd_mem⟩ j).toAdd := by
      dsimp only [yInt]
      rw [heA_eq, map_mul, map_mul, Pi.mul_apply, Pi.mul_apply, toAdd_mul, toAdd_mul]
    have hcomm_eval : (eA ⟨commProd, hcommProd_mem⟩ j).toAdd =
        ∑ k : Fin a, ∑ i : Fin a, if k < i then xInt g i * xInt h k * cInt i k j else 0 := by
      have hlist_fA : ∀ (l : List A), (eA l.prod j).toAdd = (l.map fun z ↦ (eA z j).toAdd).sum := by
        intro l; induction l with
        | nil => simp
        | cons z zs ih => simp [map_mul, ih]
      let commList : List A := (List.finRange a).flatMap fun k ↦
        ((List.finRange a).filter fun i ↦ k < i).map fun i ↦
          ⟨⁅u i, u k⁆ ^ (xInt g i * xInt h k), Subgroup.zpow_mem _ (hcomm_A (u i) (u k)) _⟩
      have hcomm_sub : (⟨commProd, hcommProd_mem⟩ : A) = commList.prod := by
        apply Subtype.ext
        have hval (l : List A) : (l.prod : G) = (l.map Subtype.val).prod := by
          induction l <;> simp [*]
        rw [hval]
        simp only [commProd, commList, List.map_flatMap, List.map_map, Function.comp_def]
      rw [hcomm_sub, hlist_fA]
      have hsum_flatMap (l : List (Fin a)) (f : Fin a → List ℤ) :
          (l.flatMap f).sum = (l.map fun x ↦ (f x).sum).sum := by
        induction l <;> simp [*]
      have hmap_sum : (commList.map fun z ↦ (eA z j).toAdd).sum =
          ((List.finRange a).map fun k ↦
            (((List.finRange a).filter fun i ↦ k < i).map fun i ↦
              xInt g i * xInt h k * cInt i k j).sum).sum := by
        dsimp only [commList]
        rw [List.map_flatMap, hsum_flatMap]
        congr 1; refine List.map_congr_left fun k _ ↦ ?_
        congr 1; rw [List.map_map]
        refine List.map_congr_left fun i _ ↦ ?_
        have hzpow : (⟨⁅u i, u k⁆ ^ (xInt g i * xInt h k),
            Subgroup.zpow_mem _ (hcomm_A (u i) (u k)) _⟩ : A) =
            (⟨⁅u i, u k⁆, hcomm_A (u i) (u k)⟩ : A) ^ (xInt g i * xInt h k) :=
          Subtype.ext (by simp)
        dsimp only [Function.comp_def]
        rw [hzpow, map_zpow, Pi.pow_apply, toAdd_zpow, smul_eq_mul]
      rw [hmap_sum]
      have hfin_sum (f : Fin a → ℤ) : ((List.finRange a).map f).sum = ∑ i : Fin a, f i := by
        rw [← Fin.sum_ofFn]; congr 1; exact List.ext_getElem (by simp) fun i _ _ ↦ by simp
      rw [hfin_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hfilt_sum (p : Fin a → Bool) (f : Fin a → ℤ) :
          (((List.finRange a).filter p).map f).sum =
            ∑ i : Fin a, if p i then f i else 0 := by
        rw [← hfin_sum]
        have hgen (l : List (Fin a)) :
            ((l.filter p).map f).sum = (l.map fun i ↦ if p i then f i else 0).sum := by
          induction l with
          | nil => simp
          | cons i is ih =>
            by_cases hpi : p i = true <;> simp [hpi, ih]
        exact hgen (List.finRange a)
      simpa using hfilt_sum (fun i ↦ decide (k < i)) (fun i ↦ xInt g i * xInt h k * cInt i k j)
    rw [hy_add, hcomm_eval]
    simp only [B, LinearMap.mk₂_apply, cReal, Int.cast_add, Int.cast_sum, Int.cast_mul,
      apply_ite Int.cast, Int.cast_zero]
  have hΦ_one : Φ 1 = (0, 0) := by
    have hx1 : xInt 1 = 0 := by ext i; simp [xInt]
    have hy1 : yInt 1 = 0 := by
      ext j
      have hσ0 : σ 0 = 1 := by
        dsimp only [σ]; simp [List.map_const']
      have h1 : (⟨(σ (xInt 1))⁻¹ * 1, hrem_mem 1⟩ : A) = 1 := Subtype.ext (by simp [hx1, hσ0])
      dsimp only [yInt]; rw [h1]; simp
    apply Prod.ext
    · ext i; simp [Φ, hx1]
    · ext j; simp [Φ, hx1, hy1, B]
  have hΦ_mul (g h : G) : Φ (g * h) = law.mul (Φ g) (Φ h) := by
    apply Prod.ext
    · ext i; simp [Φ, TwoStepLaw.mul, hx_mul]
    · ext j
      have hx_add : (fun i ↦ (xInt (g * h) i : ℝ)) =
          (fun i ↦ (xInt g i : ℝ)) + (fun i ↦ (xInt h i : ℝ)) := by
        ext i; simp [hx_mul]
      simp only [Φ, TwoStepLaw.mul, law, ω, LinearMap.mk₂_apply, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, hy_mul g h j, hx_add, map_add, LinearMap.add_apply]
      ring
  have hΦ_inv (g : G) : Φ g⁻¹ = law.inv (Φ g) := by
    have h := hΦ_mul g⁻¹ g
    rw [inv_mul_cancel, hΦ_one] at h
    have hmul := congrArg (fun p ↦ law.mul p (law.inv (Φ g))) h.symm
    rw [law.mul_assoc, law.mul_inv, law.mul_zero, law.zero_mul] at hmul
    exact hmul
  have hinj_xy (g h : G) (hx : xInt g = xInt h) (hy : yInt g = yInt h) : g = h := by
    have hA_eq : (⟨(σ (xInt g))⁻¹ * g, hrem_mem g⟩ : A) = ⟨(σ (xInt h))⁻¹ * h, hrem_mem h⟩ :=
      eA.injective <| by
        ext j
        have := congrFun hy j
        exact Multiplicative.toAdd.injective this
    have hval := congrArg Subtype.val hA_eq
    dsimp only at hval
    rw [hx] at hval
    exact mul_left_cancel hval
  have hspan_x (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤) :
      Submodule.span ℝ (Set.range fun s : S ↦ (Φ s.val).1) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hbasis (i : Fin a) : Pi.single i (1 : ℝ) ∈
        Submodule.span ℝ (Set.range fun s : S ↦ (Φ s.val).1) := by
      have hu_mem : u i ∈ Subgroup.closure (S : Set G) := hS ▸ Subgroup.mem_top _
      have hgen_sub : ∀ g ∈ Subgroup.closure (S : Set G),
          (Φ g).1 ∈ Submodule.span ℝ (Set.range fun s : S ↦ (Φ s.val).1) := fun g hg ↦ by
        refine Subgroup.closure_induction (fun s hs ↦ Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩) ?_
          (fun x y _ _ hx hy ↦ ?_) (fun x _ hx ↦ ?_) hg
        · rw [hΦ_one]; exact Submodule.zero_mem _
        · rw [hΦ_mul]; exact Submodule.add_mem _ hx hy
        · rw [hΦ_inv]; exact Submodule.neg_mem _ hx
      have hui : (Φ (u i)).1 = Pi.single i 1 := by
        ext k
        simp only [Φ, xInt, hu_spec, MulEquiv.apply_symm_apply]
        by_cases hki : k = i
        · subst hki; simp
        · simp [Pi.mulSingle_eq_of_ne hki, Pi.single_eq_of_ne hki]
      rw [← hui]; exact hgen_sub (u i) hu_mem
    have hv_eq : v = ∑ i : Fin a, v i • Pi.single i (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv_eq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hbasis i)
  have hspan_comm (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤) :
      Submodule.span ℝ (Set.range fun p : S × S ↦ law.ω (Φ p.1.val).1 (Φ p.2.val).1) = ⊤ := by
    set W := Submodule.span ℝ (Set.range fun p : S × S ↦ law.ω (Φ p.1.val).1 (Φ p.2.val).1)
    have hΦ_comm (g h : G) : Φ ⁅g, h⁆ = (0, law.ω (Φ g).1 (Φ h).1) := by
      rw [commutatorElement_def, hΦ_mul, hΦ_mul, hΦ_mul, hΦ_inv, hΦ_inv, law.comm_eq]
    have hcomm_in_W (g h : G) : (Φ ⁅g, h⁆).2 ∈ W := by
      have hg : g ∈ Subgroup.closure (S : Set G) := hS ▸ Subgroup.mem_top _
      have hh : h ∈ Subgroup.closure (S : Set G) := hS ▸ Subgroup.mem_top _
      rw [hΦ_comm]
      have hleft : ∀ x ∈ Subgroup.closure (S : Set G), ∀ y ∈ Subgroup.closure (S : Set G),
          law.ω (Φ x).1 (Φ y).1 ∈ W := fun x hx ↦ by
        refine Subgroup.closure_induction
          (fun s hs y hy ↦ Subgroup.closure_induction
            (fun t ht ↦ Submodule.subset_span ⟨(⟨s, hs⟩, ⟨t, ht⟩), rfl⟩)
            (by rw [hΦ_one]; simp)
            (fun y₁ y₂ _ _ h₁ h₂ ↦ by
              rw [hΦ_mul]; simp only [TwoStepLaw.mul, map_add]; exact Submodule.add_mem _ h₁ h₂)
            (fun y₁ _ h₁ ↦ by
              rw [hΦ_inv]; simp only [TwoStepLaw.inv, map_neg]; exact Submodule.neg_mem _ h₁) hy)
          (fun y _ ↦ by rw [hΦ_one]; simp)
          (fun x₁ x₂ _ _ h₁ h₂ y hy ↦ by
            rw [hΦ_mul]; simp only [TwoStepLaw.mul, map_add, LinearMap.add_apply]
            exact Submodule.add_mem _ (h₁ y hy) (h₂ y hy))
          (fun x₁ _ h₁ y hy ↦ by
            rw [hΦ_inv]; simp only [TwoStepLaw.inv, map_neg, LinearMap.neg_apply]
            exact Submodule.neg_mem _ (h₁ y hy)) hx
      exact hleft g hg h hh
    have hmem_lcs2 (z : G) (hz : z ∈ Group.lowerCentralSeriesOne G 2) : (Φ z).2 ∈ W := by
      have hx0 (w : G) (hw : w ∈ A) : (Φ w).1 = 0 := by
        ext i; simp only [Φ, xInt, Pi.zero_apply, Int.cast_eq_zero]
        have h1 : (QuotientGroup.mk w : Q) = 1 := (QuotientGroup.eq_one_iff w).mpr hw
        simp [h1]
      rw [Group.lowerCentralSeriesOne_two_eq_commutator, commutator_def,
        Subgroup.commutator_def] at hz
      refine Subgroup.closure_induction (fun g hg ↦ ?_) (by rw [hΦ_one]; exact Submodule.zero_mem _)
        (fun x y hx hy hW₁ hW₂ ↦ ?_) (fun x _ hW₁ ↦ ?_) hz
      · obtain ⟨g₁, _, g₂, _, rfl⟩ := hg
        exact hcomm_in_W g₁ g₂
      · rw [hΦ_mul]; simp only [TwoStepLaw.mul]
        have hxA : x ∈ A := (Group.lowerCentralSeriesOne G 2).le_isolator <| by
          rw [Group.lowerCentralSeriesOne_two_eq_commutator, commutator_def,
            Subgroup.commutator_def]
          exact hx
        rw [hx0 x hxA, map_zero, LinearMap.zero_apply, smul_zero, add_zero]
        exact Submodule.add_mem _ hW₁ hW₂
      · rw [hΦ_inv]; exact Submodule.neg_mem _ hW₁
    have hmem_A (z : A) : (fun j ↦ ((eA z j).toAdd : ℝ)) ∈ W := by
      obtain ⟨m, hm, hzm⟩ := Subgroup.mem_isolator_iff_exists_pow_mem.mp z.property
      have hx0 (w : G) (hw : w ∈ A) : (Φ w).1 = 0 := by
        ext i; simp only [Φ, xInt, Pi.zero_apply, Int.cast_eq_zero]
        have h1 : (QuotientGroup.mk w : Q) = 1 := (QuotientGroup.eq_one_iff w).mpr hw
        simp [h1]
      have hΦA (w : A) : (Φ w.val).2 = fun j ↦ ((eA w j).toAdd : ℝ) := by
        have hw1 : (Φ w.val).1 = 0 := hx0 w.val w.property
        have hxInt0 : xInt w.val = 0 := by
          ext i
          have h0 : (xInt w.val i : ℝ) = 0 := congrFun hw1 i
          exact_mod_cast h0
        have hσ0 : σ 0 = 1 := by dsimp only [σ]; simp [List.map_const']
        have hsub : (⟨(σ (xInt w.val))⁻¹ * w.val, hrem_mem w.val⟩ : A) = w :=
          Subtype.ext (by simp [hxInt0, hσ0])
        ext j
        simp only [Φ, yInt, hsub]
        simp [hxInt0, B]
      have hpow_W : ((m : ℝ) • (fun j ↦ ((eA z j).toAdd : ℝ))) ∈ W := by
        have h1 := hmem_lcs2 (z.val ^ m) hzm
        have hpow_eq : (Φ (z.val ^ m)).2 = (m : ℝ) • (fun j ↦ ((eA z j).toAdd : ℝ)) := by
          have := hΦA (z ^ m)
          ext j
          have hsub : (z ^ m).val = z.val ^ m := rfl
          rw [← hsub, this]
          dsimp only [Pi.smul_apply, smul_eq_mul]
          rw [map_pow, Pi.pow_apply, toAdd_pow, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
        rwa [← hpow_eq]
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      have := Submodule.smul_mem W ((m : ℝ)⁻¹) hpow_W
      rwa [smul_smul, inv_mul_cancel₀ hm_ne, one_smul] at this
    rw [eq_top_iff]
    intro v _
    have hbasis (j : Fin b) : Pi.single j (1 : ℝ) ∈ W := by
      have hz := hmem_A (eA.symm (Pi.mulSingle j (Multiplicative.ofAdd 1)))
      have heq : (fun k ↦ ((eA (eA.symm (Pi.mulSingle j (Multiplicative.ofAdd 1))) k).toAdd : ℝ)) =
          Pi.single j 1 := by
        ext k
        rw [MulEquiv.apply_symm_apply]
        by_cases hkj : k = j
        · subst hkj; simp
        · simp [Pi.mulSingle_eq_of_ne hkj, Pi.single_eq_of_ne hkj]
      rwa [heq] at hz
    have hv_eq : v = ∑ j : Fin b, v j • Pi.single j (1 : ℝ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv_eq]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hbasis j)
  have hdeg_eq : a + 2 * b = Group.bassGuivarchStepSum G 2 := by
    rw [Group.bassGuivarchStepSum_def]
    have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    rw [hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    simp [a, b]
  exact ⟨⟨a, b, law, Φ, hΦ_one, hΦ_mul, hΦ_inv, xInt, yInt, B,
    fun _ _ ↦ rfl, fun _ ↦ rfl, hinj_xy, hspan_x, hspan_comm, hdeg_eq⟩⟩

end TwoStepAlgebra

end PaperLib.GroupTheory.Growth
