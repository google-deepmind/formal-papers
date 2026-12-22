module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.LevelThreeNormalForm

import Mathlib.Algebra.Field.ZMod

/-!
# The Hesse Cubic Pencil, Symmetric Addition, and Level-Three Equivalence

Algebraic and projective geometry of the **Hesse cubic pencil** $U^3 + V^3 + W^3 = 3\mu\,U V W$
over commutative rings and fields, its symmetric Cauchy--Sylvester--Smart addition and doubling
laws, its nine base-locus inflection points and singular triangle fibres, its associated
Weierstrass model $W_{\mathrm{Hesse}}(\mu)$, and its involutive M\"obius duality with
`WeierstrassCurve.levelThreeNormalForm`:

1. **Pencil & group law (`HesseCurve`, `WeierstrassCurve.hesseWeierstrass`)**: functorial
   parameter `HesseCurve R` (`map`, `baseChange`), `cubicForm`, `HomogEquation`, `AffineEquation`,
   flex triples `originTriple` and `flexTriple`, `swapCoords`, projective sum `hesseAdd` and double
   `hesseDbl`, and $W_{\mathrm{Hesse}}(\mu) : Y^2 + 3(\mu + 2)X Y + 9(\mu^2 + \mu + 1)Y = X^3$.
2. **Universal closure, base-locus flexes, and singular fibres**: polynomial closure of
   `HomogEquation` under scaling, `swapCoords`, `hesseAdd`, and `hesseDbl`; nine base-locus flexes
   injective in $\mathbb{P}^2(K)$ when $3 \ne 0$ and $\zeta^2 + \zeta + 1 = 0$ (characteristic-$3$
   collapse $\zeta = 1$, $\mathbb{F}_7$ witness); linear factorizations at $\mu^3 = 1$.
3. **Invariants, $\mathrm{GL}_3(R)$ equivalence, and level-three duality**: invariants $b_i, c_i,
   \Delta, j$, ellipticity $3, \mu^3 - 1 \in R^\times$ ($\mathbb{Q}$ witnesses), invertible matrix
   `toWeierstrassGL` and chart `Equiv` `affineChartEquiv`, and M\"obius involution `hesseDualParam`
   carrying $S(\mu - 1) \cdot W_{\mathrm{Hesse}}(\mu) = E_{\mathrm{lvl3}}(\nu(\mu))$.

## Main declarations

- `HesseCurve`: `map`, `baseChange`, `cubicForm`, `HomogEquation`, `AffineEquation`, `IsElliptic`,
  `originTriple`, `flexTriple`, `swapCoords`, `hesseAdd`, `hesseDbl`, `HomogEquation.hesseAdd`,
  `HomogEquation.hesseDbl`, `baseFlexVec`, `baseFlexPointClass`,
  `baseFlexPointClass_injective`, `baseFlexPoint`, `baseFlexPoint_injective`,
  `cubicForm_eq_mul_linear_factors`, `cubicForm_eq_mul_linear_factors_symm`, `toWeierstrassMatrix`,
  `fromWeierstrassMatrix`, `toWeierstrassGL`, `affineChartEquiv`
- `WeierstrassCurve`: `hesseWeierstrass`, `hesseWeierstrass_c₄`, `hesseWeierstrass_c₆`,
  `hesseWeierstrass_Δ`, `isElliptic_hesseWeierstrass_iff`, `hesseWeierstrass_j`,
  `hesseWeierstrass_j_eq_levelThreeNormalForm_j`, `hesseDualParam`,
  `hesseDualParam_cube_sub_one`, `hesseDualParam_hesseDualParam`,
  `variableChange_hesseWeierstrass_eq_levelThreeNormalForm`
-/

public section

/-! ### 1. The Hesse Cubic Pencil and Functorial Base Change -/

/-- A **Hesse cubic curve** over `R` with pencil parameter `μ : R`, cutting out the homogeneous
plane cubic $U^3 + V^3 + W^3 = 3\mu\,U V W$ in $\mathbb{P}^2$. -/
@[ext]
structure HesseCurve (R : Type*) where
  /-- The pencil parameter $\mu \in R$ of $U^3 + V^3 + W^3 = 3\mu\,U V W$. -/
  μ : R
  deriving DecidableEq

namespace HesseCurve

/-- Default Hesse cubic parameter over an inhabited type. -/
instance instInhabited {R : Type*} [Inhabited R] : Inhabited (HesseCurve R) := ⟨⟨default⟩⟩

section Map

variable {R S T : Type*} [Semiring R] [Semiring S] [Semiring T]

/-- Functorial base change of a Hesse curve along a ring homomorphism `f : R →+* S`. -/
def map (H : HesseCurve R) (f : R →+* S) : HesseCurve S := ⟨f H.μ⟩

/-- Definitional unfolding of `HesseCurve.map`. -/
theorem map_def (H : HesseCurve R) (f : R →+* S) : H.map f = ⟨f H.μ⟩ := by rfl

/-- The pencil parameter of `H.map f` is `f H.μ`. -/
@[simp, grind =] theorem map_μ (H : HesseCurve R) (f : R →+* S) : (H.map f).μ = f H.μ := by rfl

/-- Mapping a Hesse curve along `RingHom.id R` is the identity. -/
@[simp] theorem map_id (H : HesseCurve R) : H.map (RingHom.id R) = H := by rfl

/-- Functoriality of `HesseCurve.map` under composition of ring homomorphisms. -/
@[simp] theorem map_map (H : HesseCurve R) (f : R →+* S) (g : S →+* T) :
    (H.map f).map g = H.map (g.comp f) := by rfl

/-- `HesseCurve.map` along an injective ring homomorphism is injective. -/
theorem map_injective {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective fun H : HesseCurve R ↦ H.map f :=
  fun _ _ h ↦ HesseCurve.ext (hf (congr_arg μ h))

end Map

section BaseChange

variable {R : Type*} [CommSemiring R]

/-- Base change of a Hesse curve `H` over `R` to an `R`-algebra `S`. -/
def baseChange (H : HesseCurve R) (S : Type*) [Semiring S] [Algebra R S] : HesseCurve S :=
  H.map (algebraMap R S)

/-- Definitional unfolding of `HesseCurve.baseChange`. -/
theorem baseChange_def (H : HesseCurve R) (S : Type*) [Semiring S] [Algebra R S] :
    H.baseChange S = H.map (algebraMap R S) := by rfl

/-- The pencil parameter of `H.baseChange S` is `algebraMap R S H.μ`. -/
@[simp, grind =] theorem baseChange_μ (H : HesseCurve R) (S : Type*) [Semiring S] [Algebra R S] :
    (H.baseChange S).μ = algebraMap R S H.μ := by rfl

/-- Base-changing a Hesse curve to its own base ring is the identity. -/
@[simp] theorem baseChange_self (H : HesseCurve R) : H.baseChange R = H := by rfl

/-- Mapping `H.baseChange A` along an `R`-algebra homomorphism `g` yields `H.baseChange B`. -/
@[simp] theorem map_baseChange (H : HesseCurve R) {A B : Type*} [Semiring A] [Algebra R A]
    [Semiring B] [Algebra R B] (g : A →ₐ[R] B) :
    (H.baseChange A).map ↑g = H.baseChange B :=
  HesseCurve.ext (g.commutes H.μ)

end BaseChange

/-! ### 2. Homogeneous Cubic Form, Curve Equations, and Symmetric Group Operations -/

section SwapCoords

variable {R : Type*}

/-- Coordinate transposition $(U, V, W) \mapsto (V, U, W)$ representing projective negation with
respect to `originTriple`. -/
def swapCoords (P : R × R × R) : R × R × R := (P.2.1, P.1, P.2.2)

/-- Definitional unfolding of `HesseCurve.swapCoords`. -/
theorem swapCoords_def (P : R × R × R) : swapCoords P = (P.2.1, P.1, P.2.2) := by rfl

/-- The first coordinate of `swapCoords P` is `P.2.1`. -/
@[simp, grind =] theorem swapCoords_fst (P : R × R × R) : (swapCoords P).1 = P.2.1 := by rfl

/-- The second coordinate of `swapCoords P` is `P.1`. -/
@[simp, grind =] theorem swapCoords_snd_fst (P : R × R × R) : (swapCoords P).2.1 = P.1 := by rfl

/-- The third coordinate of `swapCoords P` is `P.2.2`. -/
@[simp, grind =] theorem swapCoords_snd_snd (P : R × R × R) : (swapCoords P).2.2 = P.2.2 := by rfl

/-- Applying `swapCoords` twice returns the original triple. -/
@[simp] theorem swapCoords_swapCoords (P : R × R × R) : swapCoords (swapCoords P) = P := by
  rcases P with ⟨U, V, W⟩; rfl

/-- `HesseCurve.swapCoords` is an involution on $R^3$. -/
theorem swapCoords_involutive : Function.Involutive (swapCoords (R := R)) := swapCoords_swapCoords

end SwapCoords

section CubicAndOperations

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The homogeneous Hesse cubic polynomial $F_\mu(U, V, W) = U^3 + V^3 + W^3 - 3\mu\,U V W$. -/
def cubicForm (H : HesseCurve R) (U V W : R) : R := U ^ 3 + V ^ 3 + W ^ 3 - 3 * H.μ * U * V * W

/-- Definitional unfolding of `HesseCurve.cubicForm`. -/
theorem cubicForm_def (H : HesseCurve R) (U V W : R) :
    H.cubicForm U V W = U ^ 3 + V ^ 3 + W ^ 3 - 3 * H.μ * U * V * W := by rfl

/-- `HesseCurve.cubicForm` vanishes at `(0, 0, 0)`. -/
@[simp, grind =] theorem cubicForm_zero (H : HesseCurve R) : H.cubicForm 0 0 0 = 0 := by
  simp [cubicForm]

/-- Homogeneity of degree $3$ of `HesseCurve.cubicForm`. -/
theorem cubicForm_smul (H : HesseCurve R) (c U V W : R) :
    H.cubicForm (c * U) (c * V) (c * W) = c ^ 3 * H.cubicForm U V W := by
  rw [cubicForm_def, cubicForm_def]; ring

/-- Negating all three coordinates negates `HesseCurve.cubicForm`. -/
@[simp] theorem cubicForm_neg (H : HesseCurve R) (U V W : R) :
    H.cubicForm (-U) (-V) (-W) = -H.cubicForm U V W := by
  rw [cubicForm_def, cubicForm_def]; ring

/-- Symmetry of `HesseCurve.cubicForm` under swapping the first two coordinates. -/
theorem cubicForm_swap_fst_snd (H : HesseCurve R) (U V W : R) :
    H.cubicForm V U W = H.cubicForm U V W := by rw [cubicForm_def, cubicForm_def]; ring

/-- Cyclic $A_3$-invariance of `HesseCurve.cubicForm`. -/
theorem cubicForm_rotate (H : HesseCurve R) (U V W : R) :
    H.cubicForm V W U = H.cubicForm U V W := by rw [cubicForm_def, cubicForm_def]; ring

/-- Ring homomorphisms commute with `HesseCurve.cubicForm`. -/
@[simp] theorem map_cubicForm (H : HesseCurve R) (f : R →+* S) (U V W : R) :
    f (H.cubicForm U V W) = (H.map f).cubicForm (f U) (f V) (f W) := by
  simp [cubicForm_def, map_ofNat]

/-- The **homogeneous Hesse cubic equation** $U^3 + V^3 + W^3 = 3\mu\,U V W$ on $R^3$. -/
def HomogEquation (H : HesseCurve R) (U V W : R) : Prop :=
  U ^ 3 + V ^ 3 + W ^ 3 = 3 * H.μ * U * V * W

/-- Definitional characterization of `HesseCurve.HomogEquation`. -/
@[simp, grind =] theorem homogEquation_iff (H : HesseCurve R) (U V W : R) :
    H.HomogEquation U V W ↔ U ^ 3 + V ^ 3 + W ^ 3 = 3 * H.μ * U * V * W := by rfl

/-- `H.HomogEquation U V W` holds if and only if `H.cubicForm U V W = 0`. -/
theorem homogEquation_iff_cubicForm_eq_zero (H : HesseCurve R) (U V W : R) :
    H.HomogEquation U V W ↔ H.cubicForm U V W = 0 := by
  rw [homogEquation_iff, cubicForm_def, sub_eq_zero]

/-- The **affine Hesse cubic equation** $u^3 + v^3 + 1 = 3\mu\,u v$ on the chart $W = 1$. -/
def AffineEquation (H : HesseCurve R) (u v : R) : Prop := u ^ 3 + v ^ 3 + 1 = 3 * H.μ * u * v

/-- Definitional characterization of `HesseCurve.AffineEquation`. -/
@[simp, grind =] theorem affineEquation_iff (H : HesseCurve R) (u v : R) :
    H.AffineEquation u v ↔ u ^ 3 + v ^ 3 + 1 = 3 * H.μ * u * v := by rfl

/-- Equivalence between the affine Hesse equation and the homogeneous Hesse equation at $W = 1$. -/
theorem affineEquation_iff_homogEquation_one (H : HesseCurve R) (u v : R) :
    H.AffineEquation u v ↔ H.HomogEquation u v 1 := by
  rw [affineEquation_iff, homogEquation_iff, one_pow, mul_one]

/-- Homomorphisms preserve solutions of the homogeneous Hesse equation. -/
theorem HomogEquation.map {H : HesseCurve R} {U V W : R} (h : H.HomogEquation U V W)
    (f : R →+* S) : (H.map f).HomogEquation (f U) (f V) (f W) := by
  rw [homogEquation_iff] at h ⊢; simpa [map_ofNat] using congr_arg f h

/-- Homomorphisms preserve solutions of the affine Hesse equation. -/
theorem AffineEquation.map {H : HesseCurve R} {u v : R} (h : H.AffineEquation u v)
    (f : R →+* S) : (H.map f).AffineEquation (f u) (f v) := by
  rw [affineEquation_iff] at h ⊢; simpa [map_ofNat] using congr_arg f h

/-- Ellipticity predicate for the Hesse cubic $U^3 + V^3 + W^3 = 3\mu\,U V W$ over `R`: both `3`
and $\mu^3 - 1$ are units in `R`. -/
protected def IsElliptic (H : HesseCurve R) : Prop := IsUnit (3 : R) ∧ IsUnit (H.μ ^ 3 - 1)

/-- Definitional characterization of `HesseCurve.IsElliptic`. -/
@[simp, grind =] theorem isElliptic_iff (H : HesseCurve R) :
    H.IsElliptic ↔ IsUnit (3 : R) ∧ IsUnit (H.μ ^ 3 - 1) := by rfl

/-- Base change preserves ellipticity of a Hesse cubic curve. -/
theorem IsElliptic.map {H : HesseCurve R} (h : H.IsElliptic) (f : R →+* S) :
    (H.map f).IsElliptic :=
  ⟨by simpa only [map_ofNat] using h.1.map f,
    by simpa only [map_sub, map_pow, map_one, map_μ] using h.2.map f⟩

/-- The distinguished **origin flex** $O = (1, -1, 0) \in R^3$ of the Hesse pencil. -/
def originTriple : R × R × R := (1, -1, 0)

/-- Definitional unfolding of `HesseCurve.originTriple`. -/
theorem originTriple_def : (originTriple : R × R × R) = (1, -1, 0) := by rfl

/-- The first coordinate of `originTriple` is `1`. -/
@[simp, grind =] theorem originTriple_fst : (originTriple : R × R × R).1 = 1 := by rfl

/-- The second coordinate of `originTriple` is `-1`. -/
@[simp, grind =] theorem originTriple_snd_fst : (originTriple : R × R × R).2.1 = -1 := by rfl

/-- The third coordinate of `originTriple` is `0`. -/
@[simp, grind =] theorem originTriple_snd_snd : (originTriple : R × R × R).2.2 = 0 := by rfl

/-- The distinguished **rational flex** $P_0 = (0, -1, 1) \in R^3$ of the Hesse pencil. -/
def flexTriple : R × R × R := (0, -1, 1)

/-- Definitional unfolding of `HesseCurve.flexTriple`. -/
theorem flexTriple_def : (flexTriple : R × R × R) = (0, -1, 1) := by rfl

/-- The first coordinate of `flexTriple` is `0`. -/
@[simp, grind =] theorem flexTriple_fst : (flexTriple : R × R × R).1 = 0 := by rfl

/-- The second coordinate of `flexTriple` is `-1`. -/
@[simp, grind =] theorem flexTriple_snd_fst : (flexTriple : R × R × R).2.1 = -1 := by rfl

/-- The third coordinate of `flexTriple` is `1`. -/
@[simp, grind =] theorem flexTriple_snd_snd : (flexTriple : R × R × R).2.2 = 1 := by rfl

/-- The **Cauchy--Sylvester--Smart projective sum** $P_1 \boxplus P_2$ on $R^3$:
$(V_1^2 U_2 W_2 - V_2^2 U_1 W_1,\; U_1^2 V_2 W_2 - U_2^2 V_1 W_1,\;
W_1^2 U_2 V_2 - W_2^2 U_1 V_1)$. -/
def hesseAdd (P₁ P₂ : R × R × R) : R × R × R :=
  (P₁.2.1 ^ 2 * P₂.1 * P₂.2.2 - P₂.2.1 ^ 2 * P₁.1 * P₁.2.2,
    P₁.1 ^ 2 * P₂.2.1 * P₂.2.2 - P₂.1 ^ 2 * P₁.2.1 * P₁.2.2,
    P₁.2.2 ^ 2 * P₂.1 * P₂.2.1 - P₂.2.2 ^ 2 * P₁.1 * P₁.2.1)

/-- Definitional unfolding of `HesseCurve.hesseAdd`. -/
theorem hesseAdd_def (P₁ P₂ : R × R × R) :
    hesseAdd P₁ P₂ =
      (P₁.2.1 ^ 2 * P₂.1 * P₂.2.2 - P₂.2.1 ^ 2 * P₁.1 * P₁.2.2,
        P₁.1 ^ 2 * P₂.2.1 * P₂.2.2 - P₂.1 ^ 2 * P₁.2.1 * P₁.2.2,
        P₁.2.2 ^ 2 * P₂.1 * P₂.2.1 - P₂.2.2 ^ 2 * P₁.1 * P₁.2.1) := by rfl

/-- First coordinate of the projective sum `hesseAdd P₁ P₂`. -/
@[simp, grind =] theorem hesseAdd_fst (P₁ P₂ : R × R × R) :
    (hesseAdd P₁ P₂).1 = P₁.2.1 ^ 2 * P₂.1 * P₂.2.2 - P₂.2.1 ^ 2 * P₁.1 * P₁.2.2 := by rfl

/-- Second coordinate of the projective sum `hesseAdd P₁ P₂`. -/
@[simp, grind =] theorem hesseAdd_snd_fst (P₁ P₂ : R × R × R) :
    (hesseAdd P₁ P₂).2.1 = P₁.1 ^ 2 * P₂.2.1 * P₂.2.2 - P₂.1 ^ 2 * P₁.2.1 * P₁.2.2 := by rfl

/-- Third coordinate of the projective sum `hesseAdd P₁ P₂`. -/
@[simp, grind =] theorem hesseAdd_snd_snd (P₁ P₂ : R × R × R) :
    (hesseAdd P₁ P₂).2.2 = P₁.2.2 ^ 2 * P₂.1 * P₂.2.1 - P₂.2.2 ^ 2 * P₁.1 * P₁.2.1 := by rfl

/-- Adding a triple to itself via `hesseAdd` produces `(0, 0, 0)`. -/
@[simp] theorem hesseAdd_self (P : R × R × R) : hesseAdd P P = (0, 0, 0) := by ext <;> simp

/-- Swapping the arguments of `hesseAdd` negates all three homogeneous coordinates. -/
theorem hesseAdd_comm_neg (P₁ P₂ : R × R × R) : hesseAdd P₂ P₁ = -hesseAdd P₁ P₂ := by ext <;> simp

/-- The **projective doubling map** $\mathrm{dbl}(P)$ on $R^3$:
$\bigl(V (U^3 - W^3),\; U (W^3 - V^3),\; W (V^3 - U^3)\bigr)$. -/
def hesseDbl (P : R × R × R) : R × R × R :=
  (P.2.1 * (P.1 ^ 3 - P.2.2 ^ 3), P.1 * (P.2.2 ^ 3 - P.2.1 ^ 3), P.2.2 * (P.2.1 ^ 3 - P.1 ^ 3))

/-- Definitional unfolding of `HesseCurve.hesseDbl`. -/
theorem hesseDbl_def (P : R × R × R) :
    hesseDbl P = (P.2.1 * (P.1 ^ 3 - P.2.2 ^ 3), P.1 * (P.2.2 ^ 3 - P.2.1 ^ 3),
      P.2.2 * (P.2.1 ^ 3 - P.1 ^ 3)) := by rfl

/-- First coordinate of the projective double `hesseDbl P`. -/
@[simp, grind =] theorem hesseDbl_fst (P : R × R × R) :
    (hesseDbl P).1 = P.2.1 * (P.1 ^ 3 - P.2.2 ^ 3) := by rfl

/-- Second coordinate of the projective double `hesseDbl P`. -/
@[simp, grind =] theorem hesseDbl_snd_fst (P : R × R × R) :
    (hesseDbl P).2.1 = P.1 * (P.2.2 ^ 3 - P.2.1 ^ 3) := by rfl

/-- Third coordinate of the projective double `hesseDbl P`. -/
@[simp, grind =] theorem hesseDbl_snd_snd (P : R × R × R) :
    (hesseDbl P).2.2 = P.2.2 * (P.2.1 ^ 3 - P.1 ^ 3) := by rfl

/-- Projective doubling `hesseDbl` is invariant under coordinate negation. -/
@[simp] theorem hesseDbl_neg (P : R × R × R) : hesseDbl (-P) = hesseDbl P := by
  ext <;> simp <;> ring

/-! ### 3. Universal Polynomial Closure, Base-Locus Flexes, and Singular Fibres -/

/-- `originTriple = (1, -1, 0)` lies on every member of the Hesse cubic pencil. -/
theorem homogEquation_originTriple (H : HesseCurve R) :
    H.HomogEquation (originTriple : R × R × R).1 (originTriple : R × R × R).2.1
      (originTriple : R × R × R).2.2 := by
  rw [homogEquation_iff]; simp only [originTriple_fst, originTriple_snd_fst, originTriple_snd_snd]
  ring

/-- `flexTriple = (0, -1, 1)` lies on every member of the Hesse cubic pencil. -/
theorem homogEquation_flexTriple (H : HesseCurve R) :
    H.HomogEquation (flexTriple : R × R × R).1 (flexTriple : R × R × R).2.1
      (flexTriple : R × R × R).2.2 := by
  rw [homogEquation_iff]; simp only [flexTriple_fst, flexTriple_snd_fst, flexTriple_snd_snd]; ring

/-- Homogeneous scaling $(U, V, W) \mapsto (c U, c V, c W)$ preserves `HesseCurve.HomogEquation`. -/
theorem HomogEquation.smul {H : HesseCurve R} {U V W : R} (h : H.HomogEquation U V W) (c : R) :
    H.HomogEquation (c * U) (c * V) (c * W) := by
  rw [homogEquation_iff_cubicForm_eq_zero] at h ⊢; rw [cubicForm_smul, h, mul_zero]

/-- Coordinate negation $(-U, -V, -W)$ preserves `HesseCurve.HomogEquation`. -/
theorem HomogEquation.neg {H : HesseCurve R} {U V W : R} (h : H.HomogEquation U V W) :
    H.HomogEquation (-U) (-V) (-W) := by simpa using h.smul (-1)

/-- Coordinate transposition `swapCoords` preserves `HesseCurve.HomogEquation`. -/
theorem HomogEquation.swapCoords {H : HesseCurve R} {P : R × R × R}
    (h : H.HomogEquation P.1 P.2.1 P.2.2) :
    H.HomogEquation (swapCoords P).1 (swapCoords P).2.1 (swapCoords P).2.2 := by
  rw [homogEquation_iff_cubicForm_eq_zero] at h ⊢
  rwa [swapCoords_fst, swapCoords_snd_fst, swapCoords_snd_snd, cubicForm_swap_fst_snd]

/-- **Universal polynomial closure of `hesseAdd`**: over any commutative ring `R`, if `P₁` and `P₂`
satisfy `H.HomogEquation`, then so does their Cauchy--Sylvester--Smart sum `hesseAdd P₁ P₂`. -/
theorem HomogEquation.hesseAdd {H : HesseCurve R} {P₁ P₂ : R × R × R}
    (h₁ : H.HomogEquation P₁.1 P₁.2.1 P₁.2.2) (h₂ : H.HomogEquation P₂.1 P₂.2.1 P₂.2.2) :
    H.HomogEquation (HesseCurve.hesseAdd P₁ P₂).1 (HesseCurve.hesseAdd P₁ P₂).2.1
      (HesseCurve.hesseAdd P₁ P₂).2.2 := by
  rw [homogEquation_iff] at h₁ h₂ ⊢; simp only [hesseAdd_fst, hesseAdd_snd_fst, hesseAdd_snd_snd]
  grobner

/-- **Universal polynomial closure of `hesseDbl`**: over any commutative ring `R`, if `P` satisfies
`H.HomogEquation`, then so does its projective double `hesseDbl P`. -/
theorem HomogEquation.hesseDbl {H : HesseCurve R} {P : R × R × R}
    (h : H.HomogEquation P.1 P.2.1 P.2.2) :
    H.HomogEquation (HesseCurve.hesseDbl P).1 (HesseCurve.hesseDbl P).2.1
      (HesseCurve.hesseDbl P).2.2 := by
  rw [homogEquation_iff] at h ⊢; simp only [hesseDbl_fst, hesseDbl_snd_fst, hesseDbl_snd_snd]
  grobner

/-- Adding `originTriple` on the left gives $O \boxplus (U, V, W) = (W U, W V, W^2)$. -/
@[simp] theorem hesseAdd_originTriple_left (P : R × R × R) :
    hesseAdd originTriple P = (P.2.2 * P.1, P.2.2 * P.2.1, P.2.2 ^ 2) := by ext <;> simp <;> ring

/-- Adding `originTriple` on the right gives $(U, V, W) \boxplus O = (-W U, -W V, -W^2)$. -/
@[simp] theorem hesseAdd_originTriple_right (P : R × R × R) :
    hesseAdd P originTriple = (-P.2.2 * P.1, -P.2.2 * P.2.1, -P.2.2 ^ 2) := by ext <;> simp <;> ring

/-- Projective double of `originTriple = (1, -1, 0)` equals $(-1, 1, 0) = -O$. -/
@[simp] theorem hesseDbl_originTriple : hesseDbl (originTriple : R × R × R) = (-1, 1, 0) := by
  ext <;> simp only [hesseDbl_fst, hesseDbl_snd_fst, hesseDbl_snd_snd, originTriple_fst,
    originTriple_snd_fst, originTriple_snd_snd] <;> ring

/-- Projective double of `flexTriple = (0, -1, 1)` equals $(1, 0, -1)$. -/
@[simp] theorem hesseDbl_flexTriple : hesseDbl (flexTriple : R × R × R) = (1, 0, -1) := by
  ext <;> simp only [hesseDbl_fst, hesseDbl_snd_fst, hesseDbl_snd_snd, flexTriple_fst,
    flexTriple_snd_fst, flexTriple_snd_snd] <;> ring

/-- Projective double of `flexTriple` agrees with $-\mathrm{swapCoords}(\mathrm{flexTriple})$. -/
theorem hesseDbl_flexTriple_eq_neg_swapCoords :
    hesseDbl (flexTriple : R × R × R) = -swapCoords flexTriple := by
  rw [hesseDbl_flexTriple]; ext <;> simp

private theorem pow_three_eq_one_of_sq_add_self_add_one_eq_zero {ζ : R} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ

/-- Whenever $\zeta^3 = 1$, $(1, -\zeta, 0)$ lies on `HesseCurve.mk μ` for all $\mu \in R$. -/
theorem homogEquation_one_neg_zero_of_pow_three_eq_one (μ : R) {ζ : R} (hζ : ζ ^ 3 = 1) :
    (HesseCurve.mk μ).HomogEquation 1 (-ζ) 0 := by rw [homogEquation_iff]; linear_combination -hζ

/-- Whenever $\zeta^3 = 1$, $(0, 1, -\zeta)$ lies on `HesseCurve.mk μ` for all $\mu \in R$. -/
theorem homogEquation_zero_one_neg_of_pow_three_eq_one (μ : R) {ζ : R} (hζ : ζ ^ 3 = 1) :
    (HesseCurve.mk μ).HomogEquation 0 1 (-ζ) := by rw [homogEquation_iff]; linear_combination -hζ

/-- Whenever $\zeta^3 = 1$, $(-\zeta, 0, 1)$ lies on `HesseCurve.mk μ` for all $\mu \in R$. -/
theorem homogEquation_neg_zero_one_of_pow_three_eq_one (μ : R) {ζ : R} (hζ : ζ ^ 3 = 1) :
    (HesseCurve.mk μ).HomogEquation (-ζ) 0 1 := by rw [homogEquation_iff]; linear_combination -hζ

/-- Over any commutative ring `R` with `(3 : R) ≠ 0`, a root $\zeta$ of $\zeta^2 + \zeta + 1 = 0$
has pairwise distinct powers $1 \ne \zeta$, $\zeta \ne \zeta^2$, and $1 \ne \zeta^2$. -/
theorem three_roots_pairwise_ne (h3 : (3 : R) ≠ 0) {ζ : R} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (1 : R) ≠ ζ ∧ ζ ≠ ζ ^ 2 ∧ (1 : R) ≠ ζ ^ 2 := by
  refine ⟨fun h ↦ h3 ?_, fun h ↦ h3 ?_, fun h ↦ h3 ?_⟩
  · linear_combination hζ + (ζ + 2) * h
  · have h2 : 2 * ζ + 1 = 0 := by linear_combination hζ + h
    linear_combination -(2 * ζ + 1) * h2 + 4 * hζ
  · linear_combination -(ζ - 2) * hζ - (ζ - 1) * h

/-- Auxiliary `(Fin 3 × Fin 3)`-indexed coordinate representatives of the nine base-locus flexes:
$(0, r) \mapsto (1, -\zeta^r, 0)$, $(1, r) \mapsto (0, 1, -\zeta^r)$, and
$(2, r) \mapsto (-\zeta^r, 0, 1)$. -/
def baseFlexVecPair (ζ : R) : Fin 3 × Fin 3 → (Fin 3 → R)
  | (0, r) => ![1, -(ζ ^ r.val), 0]
  | (1, r) => ![0, 1, -(ζ ^ r.val)]
  | (2, r) => ![-(ζ ^ r.val), 0, 1]

/-- The explicit `Fin 9`-indexed family of homogeneous coordinate vectors in `Fin 3 → R` for the
nine base-locus inflection points of the Hesse pencil, defined via `finProdFinEquiv.symm`. -/
def baseFlexVec (ζ : R) (i : Fin 9) : Fin 3 → R :=
  baseFlexVecPair ζ ((finProdFinEquiv (m := 3) (n := 3)).symm i)

/-- Definitional unfolding of `HesseCurve.baseFlexVec`. -/
theorem baseFlexVec_def (ζ : R) (i : Fin 9) :
    baseFlexVec ζ i = baseFlexVecPair ζ ((finProdFinEquiv (m := 3) (n := 3)).symm i) := by rfl

/-- Every vector in `baseFlexVecPair ζ` is nonzero over a nontrivial ring. -/
theorem baseFlexVecPair_ne_zero [Nontrivial R] (ζ : R) (p : Fin 3 × Fin 3) :
    baseFlexVecPair ζ p ≠ 0 := by
  rcases p with ⟨q, r⟩; fin_cases q <;> intro h
  · simpa [baseFlexVecPair] using congr_fun h 0
  · simpa [baseFlexVecPair] using congr_fun h 1
  · simpa [baseFlexVecPair] using congr_fun h 2

/-- Every vector in `baseFlexVec ζ` is nonzero over a nontrivial ring. -/
theorem baseFlexVec_ne_zero [Nontrivial R] (ζ : R) (i : Fin 9) : baseFlexVec ζ i ≠ 0 :=
  baseFlexVecPair_ne_zero ζ _

/-- Whenever $\zeta^3 = 1$, all nine vectors `baseFlexVec ζ i` (`i : Fin 9`) simultaneously satisfy
the homogeneous Hesse cubic equation for every parameter $\mu \in R$. -/
theorem homogEquation_baseFlexVec (μ : R) {ζ : R} (hζ : ζ ^ 3 = 1) (i : Fin 9) :
    (HesseCurve.mk μ).HomogEquation (baseFlexVec ζ i 0) (baseFlexVec ζ i 1)
      (baseFlexVec ζ i 2) := by
  rw [baseFlexVec_def]
  rcases (finProdFinEquiv (m := 3) (n := 3)).symm i with ⟨q, r⟩
  have hζr : (ζ ^ r.val) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
  fin_cases q
  · exact homogEquation_one_neg_zero_of_pow_three_eq_one μ hζr
  · exact homogEquation_zero_one_neg_of_pow_three_eq_one μ hζr
  · exact homogEquation_neg_zero_one_of_pow_three_eq_one μ hζr

private theorem pow_fin_three_inj (h3 : (3 : R) ≠ 0) {ζ : R} (hζ : ζ ^ 2 + ζ + 1 = 0)
    {r₁ r₂ : Fin 3} (hr : ζ ^ r₁.val = ζ ^ r₂.val) : r₁ = r₂ := by
  obtain ⟨h1ζ, hζ2, h1ζ2⟩ := three_roots_pairwise_ne h3 hζ
  fin_cases r₁ <;> fin_cases r₂ <;> simp_all

/-- **Singular triangle factorization $(1, \varepsilon, 1)$**: if $\zeta^2 + \zeta + 1 = 0$ and
$\varepsilon^3 = 1$, $U^3 + V^3 + W^3 - 3\varepsilon\,U V W =
(U + \varepsilon V + W)(U + \varepsilon\zeta V + \zeta^2 W)(U + \varepsilon\zeta^2 V + \zeta W)$. -/
theorem cubicForm_eq_mul_linear_factors {ζ ε : R} (hζ : ζ ^ 2 + ζ + 1 = 0) (hε : ε ^ 3 = 1)
    (U V W : R) :
    U ^ 3 + V ^ 3 + W ^ 3 - 3 * ε * U * V * W =
      (U + ε * V + W) * (U + ε * ζ * V + ζ ^ 2 * W) * (U + ε * ζ ^ 2 * V + ζ * W) := by grobner

/-- **Singular triangle factorization $(1, 1, \varepsilon)$**: if $\zeta^2 + \zeta + 1 = 0$ and
$\varepsilon^3 = 1$, $U^3 + V^3 + W^3 - 3\varepsilon\,U V W =
(U + V + \varepsilon W)(U + \zeta V + \varepsilon\zeta^2 W)(U + \zeta^2 V + \varepsilon\zeta W)$. -/
theorem cubicForm_eq_mul_linear_factors_right {ζ ε : R} (hζ : ζ ^ 2 + ζ + 1 = 0) (hε : ε ^ 3 = 1)
    (U V W : R) :
    U ^ 3 + V ^ 3 + W ^ 3 - 3 * ε * U * V * W =
      (U + V + ε * W) * (U + ζ * V + ε * ζ ^ 2 * W) * (U + ζ ^ 2 * V + ε * ζ * W) := by grobner

/-- **Singular triangle factorization ($(V, W)$-symmetric form)**: if $\zeta^2 + \zeta + 1 = 0$ and
$\varepsilon^3 = 1$, then $U^3 + V^3 + W^3 - 3\varepsilon\,U V W =
(U + \varepsilon^2 V + \varepsilon^2 W)(U + \varepsilon^2\zeta V + \varepsilon^2\zeta^2 W)
(U + \varepsilon^2\zeta^2 V + \varepsilon^2\zeta W)$. -/
theorem cubicForm_eq_mul_linear_factors_symm {ζ ε : R} (hζ : ζ ^ 2 + ζ + 1 = 0) (hε : ε ^ 3 = 1)
    (U V W : R) :
    U ^ 3 + V ^ 3 + W ^ 3 - 3 * ε * U * V * W =
      (U + ε ^ 2 * V + ε ^ 2 * W) * (U + ε ^ 2 * ζ * V + ε ^ 2 * ζ ^ 2 * W) *
        (U + ε ^ 2 * ζ ^ 2 * V + ε ^ 2 * ζ * W) := by grobner

/-- Linear factorization for $\varepsilon \in \{1, \zeta, \zeta^2\}$. -/
theorem cubicForm_eq_mul_linear_factors_of_mem {ζ ε : R} (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hε : ε = 1 ∨ ε = ζ ∨ ε = ζ ^ 2) (U V W : R) :
    U ^ 3 + V ^ 3 + W ^ 3 - 3 * ε * U * V * W =
      (U + ε * V + W) * (U + ε * ζ * V + ζ ^ 2 * W) * (U + ε * ζ ^ 2 * V + ζ * W) := by
  have hζ3 : ζ ^ 3 = 1 := pow_three_eq_one_of_sq_add_self_add_one_eq_zero hζ
  have hε3 : ε ^ 3 = 1 := by
    rcases hε with rfl | rfl | rfl
    · exact one_pow 3
    · exact hζ3
    · rw [← pow_mul, mul_comm, pow_mul, hζ3, one_pow]
  exact cubicForm_eq_mul_linear_factors hζ hε3 U V W

end CubicAndOperations

section ProjectiveFlexes

/-- Explicit `Fin 9`-indexed family of base-locus inflection points of the Hesse pencil in the
projective plane `WeierstrassCurve.Projective.PointClass R` ($(\mathrm{Fin}\,3 \to R) / R^\times$)
over any commutative ring `R`. -/
def baseFlexPointClass {R : Type*} [CommRing R] (ζ : R) (i : Fin 9) :
    WeierstrassCurve.Projective.PointClass R :=
  Quotient.mk _ (baseFlexVec ζ i)

/-- Definitional unfolding of `HesseCurve.baseFlexPointClass`. -/
theorem baseFlexPointClass_def {R : Type*} [CommRing R] (ζ : R) (i : Fin 9) :
    baseFlexPointClass ζ i = Quotient.mk _ (baseFlexVec ζ i) := by rfl

private theorem eq_of_units_smul_baseFlexVec {R : Type*} [CommRing R] [Nontrivial R]
    (h3 : (3 : R) ≠ 0) {ζ : R} (hζ : ζ ^ 2 + ζ + 1 = 0) {i j : Fin 9} {u : Rˣ}
    (hu : u • baseFlexVec ζ j = baseFlexVec ζ i) : i = j := by
  apply (finProdFinEquiv (m := 3) (n := 3)).symm.injective
  rcases hpi : (finProdFinEquiv (m := 3) (n := 3)).symm i with ⟨q₁, r₁⟩
  rcases hpj : (finProdFinEquiv (m := 3) (n := 3)).symm j with ⟨q₂, r₂⟩
  rw [baseFlexVec_def, baseFlexVec_def, hpi, hpj] at hu
  have h0 := congr_fun hu 0; have h1 := congr_fun hu 1; have h2 := congr_fun hu 2
  simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul] at h0 h1 h2
  fin_cases q₁ <;> fin_cases q₂
  · change (u : R) * 1 = 1 at h0; change (u : R) * -(ζ ^ r₂.val) = -(ζ ^ r₁.val) at h1
    rw [mul_one] at h0; rw [h0, one_mul, neg_inj] at h1
    exact Prod.ext rfl (pow_fin_three_inj h3 hζ h1.symm)
  · simp [baseFlexVecPair] at h0
  · simp [baseFlexVecPair] at h2
  · simp [baseFlexVecPair] at h0
  · change (u : R) * 1 = 1 at h1; change (u : R) * -(ζ ^ r₂.val) = -(ζ ^ r₁.val) at h2
    rw [mul_one] at h1; rw [h1, one_mul, neg_inj] at h2
    exact Prod.ext rfl (pow_fin_three_inj h3 hζ h2.symm)
  · simp [baseFlexVecPair] at h1
  · simp [baseFlexVecPair] at h2
  · simp [baseFlexVecPair] at h1
  · change (u : R) * -(ζ ^ r₂.val) = -(ζ ^ r₁.val) at h0; change (u : R) * 1 = 1 at h2
    rw [mul_one] at h2; rw [h2, one_mul, neg_inj] at h0
    exact Prod.ext rfl (pow_fin_three_inj h3 hζ h0.symm)

/-- **Distinctness of the nine base-locus inflection points in $\mathbb{P}^2(R)$ over commutative
rings and integral domains**: over any nontrivial commutative ring `R` (in particular over every
integral domain `R`) with `(3 : R) ≠ 0` and a root $\zeta \in R$ of $\zeta^2 + \zeta + 1 = 0$, the
nine projective point classes `baseFlexPointClass ζ i` (`i : Fin 9`) in
`WeierstrassCurve.Projective.PointClass R` are pairwise distinct. -/
theorem baseFlexPointClass_injective {R : Type*} [CommRing R] [Nontrivial R] (h3 : (3 : R) ≠ 0)
    {ζ : R} (hζ : ζ ^ 2 + ζ + 1 = 0) : Function.Injective (baseFlexPointClass ζ) := by
  intro i j h
  rcases Quotient.exact h with ⟨u, hu⟩
  exact eq_of_units_smul_baseFlexVec h3 hζ hu

/-- Specialization of `baseFlexPointClass_injective` to integral domains `R` with `(3 : R) ≠ 0`
and $\zeta^2 + \zeta + 1 = 0$. -/
theorem baseFlexPointClass_injective_of_isDomain {R : Type*} [CommRing R] [IsDomain R]
    (h3 : (3 : R) ≠ 0) {ζ : R} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    Function.Injective (baseFlexPointClass ζ) :=
  baseFlexPointClass_injective h3 hζ

/-- Explicit `Fin 9`-indexed family of base-locus inflection points of the Hesse pencil inside the
projective plane $\mathbb{P}^2(K) = \mathrm{Projectivization}\,K\,(\mathrm{Fin}\,3 \to K)$. -/
def baseFlexPoint {K : Type*} [Field K] (ζ : K) (i : Fin 9) : Projectivization K (Fin 3 → K) :=
  Projectivization.mk K (baseFlexVec ζ i) (baseFlexVec_ne_zero ζ i)

/-- Definitional unfolding of `HesseCurve.baseFlexPoint`. -/
theorem baseFlexPoint_def {K : Type*} [Field K] (ζ : K) (i : Fin 9) :
    baseFlexPoint ζ i = Projectivization.mk K (baseFlexVec ζ i) (baseFlexVec_ne_zero ζ i) := by rfl

/-- **Distinctness of the nine base-locus inflection points in $\mathbb{P}^2(K)$**: over any field
`K` with `(3 : K) ≠ 0` and a root $\zeta \in K$ of $\zeta^2 + \zeta + 1 = 0$, the nine projective
points `baseFlexPoint ζ i` (`i : Fin 9`) are pairwise distinct. -/
theorem baseFlexPoint_injective {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) {ζ : K}
    (hζ : ζ ^ 2 + ζ + 1 = 0) : Function.Injective (baseFlexPoint ζ) := by
  intro i j h
  rcases (Projectivization.mk_eq_mk_iff K _ _ _ _).mp h with ⟨u, hu⟩
  exact eq_of_units_smul_baseFlexVec h3 hζ hu

/-- **Sharpness in characteristic $3$**: over any domain `R` of characteristic `3`,
$\zeta^2 + \zeta + 1 = 0$ forces $\zeta = 1$. -/
theorem eq_one_of_sq_add_self_add_one_eq_zero_char_three {R : Type*} [CommRing R] [IsDomain R]
    [CharP R 3] {ζ : R} (hζ : ζ ^ 2 + ζ + 1 = 0) : ζ = 1 := by
  have hsq : (ζ - 1) ^ 2 = 0 := by linear_combination hζ - ζ * CharP.cast_eq_zero R 3
  exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hsq)

/-- Active `[Nontrivial]` field witness over $\mathbb{F}_7$: `(3 : ZMod 7) ≠ 0` and
`(2 : ZMod 7) ^ 2 + 2 + 1 = 0`, so the nine base-locus flex points exist and are pairwise distinct
in $\mathbb{P}^2(\mathbb{F}_7)$. -/
theorem exists_baseFlexPoint_injective_zmod_seven :
    ∃ (_ : Field (ZMod 7)) (ζ : ZMod 7), (3 : ZMod 7) ≠ 0 ∧ ζ ^ 2 + ζ + 1 = 0 ∧
      Function.Injective (@baseFlexPoint (ZMod 7) ‹_› ζ) := by
  have h3 : (3 : ZMod 7) ≠ 0 := by decide
  have hζ : (2 : ZMod 7) ^ 2 + 2 + 1 = 0 := by decide
  have hfact : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact ⟨ZMod.instField 7, 2, h3, hζ, baseFlexPoint_injective h3 hζ⟩

end ProjectiveFlexes

end HesseCurve

/-! ### 4. The Associated Hesse--Weierstrass Model, Invariants, and $j$-Invariant -/

namespace WeierstrassCurve

section CommRing

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The **Hesse--Weierstrass curve** $W_{\mathrm{Hesse}}(\mu)$ over `R`:
$Y^2 + 3(\mu + 2) X Y + 9(\mu^2 + \mu + 1) Y = X^3$,
with coefficients $(a_1, a_2, a_3, a_4, a_6) = (3(\mu + 2), 0, 9(\mu^2 + \mu + 1), 0, 0)$. -/
def hesseWeierstrass (μ : R) : WeierstrassCurve R where
  a₁ := 3 * (μ + 2)
  a₂ := 0
  a₃ := 9 * (μ ^ 2 + μ + 1)
  a₄ := 0
  a₆ := 0

/-- Definitional unfolding of `WeierstrassCurve.hesseWeierstrass`. -/
theorem hesseWeierstrass_def (μ : R) :
    hesseWeierstrass μ = ⟨3 * (μ + 2), 0, 9 * (μ ^ 2 + μ + 1), 0, 0⟩ := by rfl

/-- The coefficient `a₁` of `hesseWeierstrass μ` is `3 * (μ + 2)`. -/
@[simp, grind =] theorem hesseWeierstrass_a₁ (μ : R) :
    (hesseWeierstrass μ).a₁ = 3 * (μ + 2) := by rfl

/-- The coefficient `a₂` of `hesseWeierstrass μ` is `0`. -/
@[simp, grind =] theorem hesseWeierstrass_a₂ (μ : R) : (hesseWeierstrass μ).a₂ = 0 := by rfl

/-- The coefficient `a₃` of `hesseWeierstrass μ` is `9 * (μ ^ 2 + μ + 1)`. -/
@[simp, grind =] theorem hesseWeierstrass_a₃ (μ : R) :
    (hesseWeierstrass μ).a₃ = 9 * (μ ^ 2 + μ + 1) := by rfl

/-- The coefficient `a₄` of `hesseWeierstrass μ` is `0`. -/
@[simp, grind =] theorem hesseWeierstrass_a₄ (μ : R) : (hesseWeierstrass μ).a₄ = 0 := by rfl

/-- The coefficient `a₆` of `hesseWeierstrass μ` is `0`. -/
@[simp, grind =] theorem hesseWeierstrass_a₆ (μ : R) : (hesseWeierstrass μ).a₆ = 0 := by rfl

/-- The Tate invariant `b₂` of `hesseWeierstrass μ` is `9 * (μ + 2) ^ 2`. -/
@[simp, grind =] theorem hesseWeierstrass_b₂ (μ : R) :
    (hesseWeierstrass μ).b₂ = 9 * (μ + 2) ^ 2 := by
  simp only [b₂, hesseWeierstrass_a₁, hesseWeierstrass_a₂]; ring

/-- The Tate invariant `b₄` of `hesseWeierstrass μ` is `27 * (μ + 2) * (μ ^ 2 + μ + 1)`. -/
@[simp, grind =] theorem hesseWeierstrass_b₄ (μ : R) :
    (hesseWeierstrass μ).b₄ = 27 * (μ + 2) * (μ ^ 2 + μ + 1) := by
  simp only [b₄, hesseWeierstrass_a₁, hesseWeierstrass_a₃, hesseWeierstrass_a₄]; ring

/-- The Tate invariant `b₆` of `hesseWeierstrass μ` is `81 * (μ ^ 2 + μ + 1) ^ 2`. -/
@[simp, grind =] theorem hesseWeierstrass_b₆ (μ : R) :
    (hesseWeierstrass μ).b₆ = 81 * (μ ^ 2 + μ + 1) ^ 2 := by
  simp only [b₆, hesseWeierstrass_a₃, hesseWeierstrass_a₆]; ring

/-- The Tate invariant `b₈` of `hesseWeierstrass μ` is `0`. -/
@[simp, grind =] theorem hesseWeierstrass_b₈ (μ : R) : (hesseWeierstrass μ).b₈ = 0 := by simp [b₈]

/-- `hesseWeierstrass` commutes with ring homomorphisms. -/
@[simp] theorem map_hesseWeierstrass (μ : R) (f : R →+* S) :
    (hesseWeierstrass μ).map f = hesseWeierstrass (f μ) := by ext <;> simp [map_ofNat]

/-- `hesseWeierstrass` commutes with algebra base change. -/
@[simp] theorem baseChange_hesseWeierstrass (A : Type*) [CommRing A] [Algebra R A] (μ : R) :
    (hesseWeierstrass μ).baseChange A = hesseWeierstrass (algebraMap R A μ) :=
  map_hesseWeierstrass μ (algebraMap R A)

/-- Closed form $c_4(W_{\mathrm{Hesse}}(\mu)) = 81\mu(\mu^3 + 8)$. -/
@[simp, grind =] theorem hesseWeierstrass_c₄ (μ : R) :
    (hesseWeierstrass μ).c₄ = 81 * μ * (μ ^ 3 + 8) := by
  rw [c₄, hesseWeierstrass_b₂, hesseWeierstrass_b₄]; ring

/-- Closed form $c_6(W_{\mathrm{Hesse}}(\mu)) = -729(\mu^6 - 20\mu^3 - 8)$. -/
@[simp, grind =] theorem hesseWeierstrass_c₆ (μ : R) :
    (hesseWeierstrass μ).c₆ = -729 * (μ ^ 6 - 20 * μ ^ 3 - 8) := by
  rw [c₆, hesseWeierstrass_b₂, hesseWeierstrass_b₄, hesseWeierstrass_b₆]; ring

/-- Closed form $\Delta(W_{\mathrm{Hesse}}(\mu)) = 3^9(\mu^3 - 1)^3$. -/
@[simp, grind =] theorem hesseWeierstrass_Δ (μ : R) :
    (hesseWeierstrass μ).Δ = 3 ^ 9 * (μ ^ 3 - 1) ^ 3 := by
  rw [Δ, hesseWeierstrass_b₂, hesseWeierstrass_b₄, hesseWeierstrass_b₆, hesseWeierstrass_b₈]; ring

/-- **Ellipticity criterion for $W_{\mathrm{Hesse}}(\mu)$**: `hesseWeierstrass μ` is elliptic over
`R` iff both `3` and $\mu^3 - 1$ are units in `R`. -/
theorem isElliptic_hesseWeierstrass_iff (μ : R) :
    (hesseWeierstrass μ).IsElliptic ↔ IsUnit (3 : R) ∧ IsUnit (μ ^ 3 - 1) := by
  rw [isElliptic_iff, hesseWeierstrass_Δ, IsUnit.mul_iff,
    isUnit_pow_iff (by decide : (9 : ℕ) ≠ 0), isUnit_pow_iff three_ne_zero]

/-- `hesseWeierstrass μ` is elliptic iff `levelThreeNormalForm μ` is elliptic. -/
theorem isElliptic_hesseWeierstrass_iff_levelThreeNormalForm (μ : R) :
    (hesseWeierstrass μ).IsElliptic ↔ (levelThreeNormalForm μ).IsElliptic := by
  rw [isElliptic_hesseWeierstrass_iff, isElliptic_levelThreeNormalForm_iff]

/-- The origin `(0, 0)` lies on the affine Hesse--Weierstrass curve for every $\mu$. -/
theorem equation_hesseWeierstrass_zero (μ : R) : (hesseWeierstrass μ).toAffine.Equation 0 0 :=
  Affine.equation_zero.mpr (hesseWeierstrass_a₆ μ)

/-- **Coincidence of $j$-invariants over arbitrary commutative rings**: whenever
`hesseWeierstrass μ` and `levelThreeNormalForm μ` are elliptic over `R`, their $j$-invariants
coincide: $j(W_{\mathrm{Hesse}}(\mu)) = j(E_{\mathrm{lvl3}}(\mu))$. -/
theorem hesseWeierstrass_j_eq_levelThreeNormalForm_j (μ : R)
    [(hesseWeierstrass μ).IsElliptic] [(levelThreeNormalForm μ).IsElliptic] :
    (hesseWeierstrass μ).j = (levelThreeNormalForm μ).j := by
  refine (hesseWeierstrass μ).Δ'.isUnit.mul_left_cancel ?_
  have hΔ : ((hesseWeierstrass μ).Δ' : R) = 3 ^ 6 * ((levelThreeNormalForm μ).Δ' : R) := by
    rw [coe_Δ', coe_Δ', hesseWeierstrass_Δ, levelThreeNormalForm_Δ]; ring
  have hc₄ : (hesseWeierstrass μ).c₄ = 9 * (levelThreeNormalForm μ).c₄ := by
    rw [hesseWeierstrass_c₄, levelThreeNormalForm_c₄]; ring
  have h1 : ((hesseWeierstrass μ).Δ' : R) * (hesseWeierstrass μ).j =
      (hesseWeierstrass μ).c₄ ^ 3 := by rw [j, ← mul_assoc, Units.mul_inv, one_mul]
  have h2 : ((levelThreeNormalForm μ).Δ' : R) * (levelThreeNormalForm μ).j =
      (levelThreeNormalForm μ).c₄ ^ 3 := by rw [j, ← mul_assoc, Units.mul_inv, one_mul]
  rw [h1, hc₄, hΔ, mul_assoc, h2]
  ring

end CommRing

section Field

variable {F : Type*} [Field F]

/-- Over a field `F`, `hesseWeierstrass μ` is elliptic iff `3 ≠ 0` and `μ ^ 3 - 1 ≠ 0`. -/
theorem isElliptic_hesseWeierstrass_iff_ne_zero (μ : F) :
    (hesseWeierstrass μ).IsElliptic ↔ (3 : F) ≠ 0 ∧ μ ^ 3 - 1 ≠ 0 := by
  rw [isElliptic_hesseWeierstrass_iff, isUnit_iff_ne_zero, isUnit_iff_ne_zero]

/-- Closed rational formula for the $j$-invariant of $W_{\mathrm{Hesse}}(\mu)$ over a field `F`:
$j\bigl(W_{\mathrm{Hesse}}(\mu)\bigr) = 27\mu^3(\mu^3 + 8)^3 / (\mu^3 - 1)^3$. -/
theorem hesseWeierstrass_j (μ : F) [(hesseWeierstrass μ).IsElliptic] :
    (hesseWeierstrass μ).j = 27 * μ ^ 3 * (μ ^ 3 + 8) ^ 3 / (μ ^ 3 - 1) ^ 3 := by
  have : (levelThreeNormalForm μ).IsElliptic :=
    (isElliptic_hesseWeierstrass_iff_levelThreeNormalForm μ).mp inferInstance
  rw [hesseWeierstrass_j_eq_levelThreeNormalForm_j μ, levelThreeNormalForm_j μ]

end Field

end WeierstrassCurve

namespace HesseCurve

section EllipticityWitnesses

/-- `HesseCurve.IsElliptic` agrees with ellipticity of the associated Hesse--Weierstrass model. -/
theorem isElliptic_iff_hesseWeierstrass {R : Type*} [CommRing R] (H : HesseCurve R) :
    H.IsElliptic ↔ (WeierstrassCurve.hesseWeierstrass H.μ).IsElliptic :=
  (WeierstrassCurve.isElliptic_hesseWeierstrass_iff H.μ).symm

/-- Elliptic witness over $\mathbb{Q}$: the Fermat cubic ($\mu = 0$) is elliptic. -/
theorem isElliptic_mk_zero_rat : (HesseCurve.mk (0 : ℚ)).IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by norm_num), isUnit_iff_ne_zero.mpr (by norm_num)⟩

/-- Singular witness over $\mathbb{Q}$: the triangle cubic ($\mu = 1$) is not elliptic. -/
theorem not_isElliptic_mk_one_rat : ¬ (HesseCurve.mk (1 : ℚ)).IsElliptic := by
  rw [isElliptic_iff]; rintro ⟨-, h1⟩; norm_num at h1

/-- Both elliptic and non-elliptic Hesse curves exist over $\mathbb{Q}$. -/
theorem exists_isElliptic_and_exists_not_isElliptic_rat :
    (∃ H : HesseCurve ℚ, H.IsElliptic) ∧ (∃ H : HesseCurve ℚ, ¬ H.IsElliptic) :=
  ⟨⟨⟨0⟩, isElliptic_mk_zero_rat⟩, ⟨⟨1⟩, not_isElliptic_mk_one_rat⟩⟩

end EllipticityWitnesses

/-! ### 5. Linear $\mathrm{GL}_3(R)$ Transformation and Affine Chart Bijection -/

section LinearEquivalence

variable {R : Type*} [CommRing R]

/-- For a Hesse curve `H` with $H.\mu^3 - 1 \in R^\times$, the factor $H.\mu - 1$ is a unit. -/
theorem isUnit_μ_sub_one (H : HesseCurve R) (hμ : IsUnit (H.μ ^ 3 - 1)) : IsUnit (H.μ - 1) :=
  isUnit_of_mul_isUnit_left (y := H.μ ^ 2 + H.μ + 1) (by convert hμ using 1; ring)

/-- For a Hesse curve `H` with $H.\mu^3 - 1 \in R^\times$, $H.\mu^2 + H.\mu + 1$ is a unit. -/
theorem isUnit_μ_sq_add_μ_add_one (H : HesseCurve R) (hμ : IsUnit (H.μ ^ 3 - 1)) :
    IsUnit (H.μ ^ 2 + H.μ + 1) :=
  isUnit_of_mul_isUnit_right (x := H.μ - 1) (by convert hμ using 1; ring)

/-- **Universal cubic transformation identity**: setting $X_0 = U + V + W$, $Y_0 = \mu U + V + W$,
and $Z_0 = U + V + \mu W$, one has identically over any commutative ring `R`:
$(\mu - 1)^2\,(U^3 + V^3 + W^3 - 3\mu\,U V W) =
3 Y_0^2 Z_0 - 3(\mu + 2) X_0 Y_0 Z_0 + 3 Y_0 Z_0^2 + (\mu^2 + \mu + 1) X_0^3$. -/
theorem sub_one_sq_mul_cubicForm (μ U V W : R) :
    (μ - 1) ^ 2 * (U ^ 3 + V ^ 3 + W ^ 3 - 3 * μ * U * V * W) =
      3 * (μ * U + V + W) ^ 2 * (U + V + μ * W) -
        3 * (μ + 2) * (U + V + W) * (μ * U + V + W) * (U + V + μ * W) +
        3 * (μ * U + V + W) * (U + V + μ * W) ^ 2 + (μ ^ 2 + μ + 1) * (U + V + W) ^ 3 := by
  ring

/-- Scaled affine chart polynomial identity at $U + V + \mu W = 1$: setting
$X = -3(\mu^2 + \mu + 1)(U + V + W)$ and $Y = 9(\mu^2 + \mu + 1)(\mu U + V + W)$,
$27(\mu^3 - 1)^2\,(U^3 + V^3 + W^3 - 3\mu\,U V W) =
Y^2 + 3(\mu + 2) X Y + 9(\mu^2 + \mu + 1) Y - X^3$. -/
theorem affineChart_cubicForm_identity {μ U V W : R} (hZ : U + V + μ * W = 1) :
    27 * (μ ^ 3 - 1) ^ 2 * (U ^ 3 + V ^ 3 + W ^ 3 - 3 * μ * U * V * W) =
      (9 * (μ ^ 2 + μ + 1) * (μ * U + V + W)) ^ 2 +
        3 * (μ + 2) * (-3 * (μ ^ 2 + μ + 1) * (U + V + W)) *
          (9 * (μ ^ 2 + μ + 1) * (μ * U + V + W)) +
        9 * (μ ^ 2 + μ + 1) * (9 * (μ ^ 2 + μ + 1) * (μ * U + V + W)) -
        (-3 * (μ ^ 2 + μ + 1) * (U + V + W)) ^ 3 := by
  grobner

/-- The $3 \times 3$ linear transformation matrix carrying Hesse coordinates $(U, V, W)$ to
$(X_0, Y_0, Z_0) = (U + V + W,\; \mu U + V + W,\; U + V + \mu W)$. -/
def toWeierstrassMatrix (μ : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of ![![1, 1, 1], ![μ, 1, 1], ![1, 1, μ]]

/-- Definitional unfolding of `HesseCurve.toWeierstrassMatrix`. -/
theorem toWeierstrassMatrix_def (μ : R) :
    toWeierstrassMatrix μ = Matrix.of ![![1, 1, 1], ![μ, 1, 1], ![1, 1, μ]] := by rfl

/-- Matrix-vector evaluation of `toWeierstrassMatrix μ` on `![U, V, W]`. -/
@[simp] theorem mulVec_toWeierstrassMatrix (μ U V W : R) :
    (toWeierstrassMatrix μ).mulVec ![U, V, W] = ![U + V + W, μ * U + V + W, U + V + μ * W] := by
  ext i; fin_cases i <;> simp [toWeierstrassMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The determinant of `toWeierstrassMatrix μ` equals $-(\mu - 1)^2$. -/
@[simp, grind =] theorem det_toWeierstrassMatrix (μ : R) :
    (toWeierstrassMatrix μ).det = -(μ - 1) ^ 2 := by
  simp [toWeierstrassMatrix, Matrix.det_fin_three]; ring

/-- When $\mu^3 - 1 \in R^\times$, the determinant of `toWeierstrassMatrix μ` is a unit in `R`. -/
theorem isUnit_det_toWeierstrassMatrix {μ : R} (hμ : IsUnit (μ ^ 3 - 1)) :
    IsUnit (toWeierstrassMatrix μ).det := by
  rw [det_toWeierstrassMatrix]
  exact (((HesseCurve.mk μ).isUnit_μ_sub_one hμ).pow 2).neg

/-- Explicit inverse $3 \times 3$ matrix recovering $(U, V, W)$ from $(X_0, Y_0, Z_0)$ when
$\mu^3 - 1 \in R^\times$. -/
noncomputable def fromWeierstrassMatrix {μ : R} (hμ : IsUnit (μ ^ 3 - 1)) :
    Matrix (Fin 3) (Fin 3) R :=
  let v : R := ↑((HesseCurve.mk μ).isUnit_μ_sub_one hμ).unit⁻¹
  Matrix.of ![![-v, v, 0], ![1 + 2 * v, -v, -v], ![-v, 0, v]]

/-- Right-inverse matrix identity `toWeierstrassMatrix μ * fromWeierstrassMatrix hμ = 1`. -/
@[simp] theorem toWeierstrassMatrix_mul_fromWeierstrassMatrix {μ : R} (hμ : IsUnit (μ ^ 3 - 1)) :
    toWeierstrassMatrix μ * fromWeierstrassMatrix hμ = 1 := by
  have hv := ((HesseCurve.mk μ).isUnit_μ_sub_one hμ).mul_val_inv
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [toWeierstrassMatrix, fromWeierstrassMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;>
    grobner

/-- Left-inverse matrix identity `fromWeierstrassMatrix hμ * toWeierstrassMatrix μ = 1`. -/
@[simp] theorem fromWeierstrassMatrix_mul_toWeierstrassMatrix {μ : R} (hμ : IsUnit (μ ^ 3 - 1)) :
    fromWeierstrassMatrix hμ * toWeierstrassMatrix μ = 1 := by
  have hv := ((HesseCurve.mk μ).isUnit_μ_sub_one hμ).mul_val_inv
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [toWeierstrassMatrix, fromWeierstrassMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;>
    grobner

/-- Bundled element of $\mathrm{GL}_3(R)$ given by `toWeierstrassMatrix μ` and its explicit inverse
`fromWeierstrassMatrix hμ` when $\mu^3 - 1 \in R^\times$. -/
noncomputable def toWeierstrassGL {μ : R} (hμ : IsUnit (μ ^ 3 - 1)) :
    Matrix.GeneralLinearGroup (Fin 3) R where
  val := toWeierstrassMatrix μ
  inv := fromWeierstrassMatrix hμ
  val_inv := toWeierstrassMatrix_mul_fromWeierstrassMatrix hμ
  inv_val := fromWeierstrassMatrix_mul_toWeierstrassMatrix hμ

/-- The underlying matrix of `toWeierstrassGL hμ` is `toWeierstrassMatrix μ`. -/
@[simp] theorem coe_toWeierstrassGL {μ : R} (hμ : IsUnit (μ ^ 3 - 1)) :
    (toWeierstrassGL hμ : Matrix (Fin 3) (Fin 3) R) = toWeierstrassMatrix μ := by rfl

/-- The underlying matrix of `(toWeierstrassGL hμ)⁻¹` is `fromWeierstrassMatrix hμ`. -/
theorem coe_toWeierstrassGL_inv {μ : R} (hμ : IsUnit (μ ^ 3 - 1)) :
    (((toWeierstrassGL hμ)⁻¹ : Matrix.GeneralLinearGroup (Fin 3) R) :
      Matrix (Fin 3) (Fin 3) R) = fromWeierstrassMatrix hμ := by rfl

/-- Forward affine-chart coordinate map $(U, V, W) \mapsto (X, Y)$ from the Hesse chart
$U + V + \mu W = 1$ to `WeierstrassCurve.hesseWeierstrass μ`. -/
def affineChartToWeierstrassCoords (μ : R) (P : R × R × R) : R × R :=
  (-3 * (μ ^ 2 + μ + 1) * (P.1 + P.2.1 + P.2.2),
    9 * (μ ^ 2 + μ + 1) * (μ * P.1 + P.2.1 + P.2.2))

/-- First coordinate of `affineChartToWeierstrassCoords μ P`. -/
@[simp, grind =] theorem affineChartToWeierstrassCoords_fst (μ : R) (P : R × R × R) :
    (affineChartToWeierstrassCoords μ P).1 = -3 * (μ ^ 2 + μ + 1) * (P.1 + P.2.1 + P.2.2) := by rfl

/-- Second coordinate of `affineChartToWeierstrassCoords μ P`. -/
@[simp, grind =] theorem affineChartToWeierstrassCoords_snd (μ : R) (P : R × R × R) :
    (affineChartToWeierstrassCoords μ P).2 = 9 * (μ ^ 2 + μ + 1) * (μ * P.1 + P.2.1 + P.2.2) := by
  rfl

/-- Inverse affine-chart coordinate map $(X, Y) \mapsto (U, V, W)$ recovering the unique triple on
the Hesse chart $U + V + \mu W = 1$ when $3 \in R^\times$ and $\mu^3 - 1 \in R^\times$. -/
noncomputable def weierstrassCoordsToAffineChart {μ : R} (h3 : IsUnit (3 : R))
    (hμ : IsUnit (μ ^ 3 - 1)) (Q : R × R) : R × R × R :=
  let inv3 : R := ↑h3.unit⁻¹
  let invμ1 : R := ↑((HesseCurve.mk μ).isUnit_μ_sub_one hμ).unit⁻¹
  let invμ2 : R := ↑((HesseCurve.mk μ).isUnit_μ_sq_add_μ_add_one hμ).unit⁻¹
  let X₀ : R := -inv3 * invμ2 * Q.1
  let Y₀ : R := inv3 ^ 2 * invμ2 * Q.2
  let U : R := invμ1 * (Y₀ - X₀)
  let W : R := invμ1 * (1 - X₀)
  (U, X₀ - U - W, W)

private theorem affineChart_left_inv {μ : R} (h3 : IsUnit (3 : R)) (hμ : IsUnit (μ ^ 3 - 1))
    {P : R × R × R} (hZ : P.1 + P.2.1 + μ * P.2.2 = 1) :
    weierstrassCoordsToAffineChart h3 hμ (affineChartToWeierstrassCoords μ P) = P := by
  have hi3 := h3.mul_val_inv
  have hi1 := ((HesseCurve.mk μ).isUnit_μ_sub_one hμ).mul_val_inv
  have hi2 := ((HesseCurve.mk μ).isUnit_μ_sq_add_μ_add_one hμ).mul_val_inv
  rcases P with ⟨U, V, W⟩; dsimp only at hZ
  ext <;> simp only [weierstrassCoordsToAffineChart, affineChartToWeierstrassCoords_fst,
    affineChartToWeierstrassCoords_snd] <;> grobner

private theorem affineChart_right_inv {μ : R} (h3 : IsUnit (3 : R)) (hμ : IsUnit (μ ^ 3 - 1))
    (Q : R × R) :
    affineChartToWeierstrassCoords μ (weierstrassCoordsToAffineChart h3 hμ Q) = Q ∧
      (weierstrassCoordsToAffineChart h3 hμ Q).1 +
        (weierstrassCoordsToAffineChart h3 hμ Q).2.1 +
        μ * (weierstrassCoordsToAffineChart h3 hμ Q).2.2 = 1 := by
  have hi3 := h3.mul_val_inv
  have hi1 := ((HesseCurve.mk μ).isUnit_μ_sub_one hμ).mul_val_inv
  have hi2 := ((HesseCurve.mk μ).isUnit_μ_sq_add_μ_add_one hμ).mul_val_inv
  rcases Q with ⟨X, Y⟩
  refine ⟨by ext <;> simp only [affineChartToWeierstrassCoords,
    weierstrassCoordsToAffineChart] <;> grobner, ?_⟩
  simp only [weierstrassCoordsToAffineChart]; grobner

/-- **Bijection between the Hesse affine chart $U + V + \mu W = 1$ and $W_{\mathrm{Hesse}}(\mu)$**:
whenever $3 \in R^\times$ and $\mu^3 - 1 \in R^\times$, the affine rescaling
$X = -3(\mu^2 + \mu + 1)(U + V + W)$, $Y = 9(\mu^2 + \mu + 1)(\mu U + V + W)$ identifies solutions
of $(U^3 + V^3 + W^3 = 3\mu U V W,\; U + V + \mu W = 1)$ bijectively with affine points of
`WeierstrassCurve.hesseWeierstrass μ`. -/
noncomputable def affineChartEquiv {μ : R} (h3 : IsUnit (3 : R)) (hμ : IsUnit (μ ^ 3 - 1)) :
    {P : R × R × R // (HesseCurve.mk μ).HomogEquation P.1 P.2.1 P.2.2 ∧
        P.1 + P.2.1 + μ * P.2.2 = 1} ≃
      {Q : R × R // (WeierstrassCurve.hesseWeierstrass μ).toAffine.Equation Q.1 Q.2} where
  toFun P :=
    ⟨affineChartToWeierstrassCoords μ P.val, by
      rcases P with ⟨⟨U, V, W⟩, hH, hZ⟩
      rw [homogEquation_iff] at hH; rw [WeierstrassCurve.Affine.equation_iff]
      simp only [WeierstrassCurve.hesseWeierstrass_a₁, WeierstrassCurve.hesseWeierstrass_a₂,
        WeierstrassCurve.hesseWeierstrass_a₃, WeierstrassCurve.hesseWeierstrass_a₄,
        WeierstrassCurve.hesseWeierstrass_a₆, affineChartToWeierstrassCoords_fst,
        affineChartToWeierstrassCoords_snd]
      have hid := affineChart_cubicForm_identity hZ
      grobner⟩
  invFun Q :=
    ⟨weierstrassCoordsToAffineChart h3 hμ Q.val, by
      rcases Q with ⟨⟨X, Y⟩, hW⟩; dsimp only at hW ⊢
      set P := weierstrassCoordsToAffineChart h3 hμ (X, Y)
      obtain ⟨hXY, hZ⟩ := affineChart_right_inv h3 hμ (X, Y)
      refine ⟨?_, hZ⟩; rw [homogEquation_iff]; dsimp only
      have hunit : IsUnit (27 * (μ ^ 3 - 1) ^ 2 : R) := by
        rw [show (27 : R) = 3 ^ 3 by norm_num]; exact (h3.pow 3).mul (hμ.pow 2)
      refine hunit.mul_left_cancel ?_
      have hid := affineChart_cubicForm_identity hZ
      have hX : -3 * (μ ^ 2 + μ + 1) * (P.1 + P.2.1 + P.2.2) = X := congr_arg Prod.fst hXY
      have hY : 9 * (μ ^ 2 + μ + 1) * (μ * P.1 + P.2.1 + P.2.2) = Y := congr_arg Prod.snd hXY
      rw [hX, hY] at hid; rw [WeierstrassCurve.Affine.equation_iff] at hW
      simp only [WeierstrassCurve.hesseWeierstrass_a₁, WeierstrassCurve.hesseWeierstrass_a₂,
        WeierstrassCurve.hesseWeierstrass_a₃, WeierstrassCurve.hesseWeierstrass_a₄,
        WeierstrassCurve.hesseWeierstrass_a₆] at hW
      linear_combination hid + hW⟩
  left_inv P := Subtype.ext (affineChart_left_inv h3 hμ P.property.2)
  right_inv Q := Subtype.ext (affineChart_right_inv h3 hμ Q.val).1

/-- Coercing `affineChartEquiv h3 hμ P` to `R × R` gives `affineChartToWeierstrassCoords μ P.1`. -/
@[simp] theorem coe_affineChartEquiv_apply {μ : R} (h3 : IsUnit (3 : R)) (hμ : IsUnit (μ ^ 3 - 1))
    (P : {P : R × R × R // (HesseCurve.mk μ).HomogEquation P.1 P.2.1 P.2.2 ∧
      P.1 + P.2.1 + μ * P.2.2 = 1}) :
    ((affineChartEquiv h3 hμ P :
      {Q : R × R // (WeierstrassCurve.hesseWeierstrass μ).toAffine.Equation Q.1 Q.2}) : R × R) =
      affineChartToWeierstrassCoords μ P.val := by rfl

/-- Coercing `(affineChartEquiv h3 hμ).symm Q` gives `weierstrassCoordsToAffineChart h3 hμ Q.1`. -/
@[simp] theorem coe_affineChartEquiv_symm_apply {μ : R} (h3 : IsUnit (3 : R))
    (hμ : IsUnit (μ ^ 3 - 1))
    (Q : {Q : R × R // (WeierstrassCurve.hesseWeierstrass μ).toAffine.Equation Q.1 Q.2}) :
    ((affineChartEquiv h3 hμ).symm Q : R × R × R) =
      weierstrassCoordsToAffineChart h3 hμ Q.val := by rfl

end LinearEquivalence

/-- Active rational chart witness at $\mu = 2$: $(-1, 0, 1) \in \mathbb{Q}^3$ on $U + V + 2 W = 1$
maps via `affineChartEquiv` to $(0, -63)$ on $W_{\mathrm{Hesse}}(2)$. -/
theorem affineChartEquiv_mk_two_rat_witness :
    let h3 : IsUnit (3 : ℚ) := isUnit_iff_ne_zero.mpr (by norm_num)
    let hμ : IsUnit ((2 : ℚ) ^ 3 - 1) := isUnit_iff_ne_zero.mpr (by norm_num)
    (affineChartEquiv h3 hμ ⟨(-1, 0, 1), by rw [homogEquation_iff]; norm_num, by norm_num⟩ :
      ℚ × ℚ) = (0, -63) := by
  ext <;> norm_num [affineChartToWeierstrassCoords]

end HesseCurve

/-! ### 6. Involutive M\"obius Equivalence with the Level-Three Normal Form -/

namespace WeierstrassCurve

section MobiusDuality

variable {R : Type*} [CommRing R]

/-- The **M\"obius dual level-three parameter** $\nu(\mu) = (\mu + 2)(\mu - 1)^{-1} \in R$
associated to $\mu \in R$ with $\mu^3 - 1 \in R^\times$. -/
noncomputable def hesseDualParam {μ : R} (hμ : IsUnit (μ ^ 3 - 1)) : R :=
  (μ + 2) * ↑((HesseCurve.mk μ).isUnit_μ_sub_one hμ).unit⁻¹

/-- Definitional unfolding of `WeierstrassCurve.hesseDualParam`. -/
theorem hesseDualParam_def {μ : R} (hμ : IsUnit (μ ^ 3 - 1)) :
    hesseDualParam hμ = (μ + 2) * ↑((HesseCurve.mk μ).isUnit_μ_sub_one hμ).unit⁻¹ := by rfl

/-- Shifting `hesseDualParam hμ` by $1$ gives $\nu(\mu) - 1 = 3(\mu - 1)^{-1}$. -/
theorem hesseDualParam_sub_one {μ : R} (hμ : IsUnit (μ ^ 3 - 1)) :
    hesseDualParam hμ - 1 = 3 * ↑((HesseCurve.mk μ).isUnit_μ_sub_one hμ).unit⁻¹ := by
  have hu := ((HesseCurve.mk μ).isUnit_μ_sub_one hμ).mul_val_inv
  rw [hesseDualParam_def]; grobner

/-- Exact discriminant-factor identity: $\nu(\mu)^3 - 1 = 9(\mu^2 + \mu + 1)(\mu - 1)^{-3}$. -/
theorem hesseDualParam_cube_sub_one {μ : R} (hμ : IsUnit (μ ^ 3 - 1)) :
    hesseDualParam hμ ^ 3 - 1 = 9 * (μ ^ 2 + μ + 1) *
      (↑((HesseCurve.mk μ).isUnit_μ_sub_one hμ).unit⁻¹ : R) ^ 3 := by
  have hu := ((HesseCurve.mk μ).isUnit_μ_sub_one hμ).mul_val_inv
  rw [hesseDualParam_def]; grobner

/-- Whenever $3 \in R^\times$ and $\mu^3 - 1 \in R^\times$, the dual parameter satisfies
$\nu(\mu)^3 - 1 \in R^\times$. -/
theorem isUnit_hesseDualParam_cube_sub_one {μ : R} (h3 : IsUnit (3 : R))
    (hμ : IsUnit (μ ^ 3 - 1)) : IsUnit (hesseDualParam hμ ^ 3 - 1) := by
  rw [hesseDualParam_cube_sub_one, show (9 : R) = 3 ^ 2 by norm_num]
  exact ((h3.pow 2).mul ((HesseCurve.mk μ).isUnit_μ_sq_add_μ_add_one hμ)).mul
    ((((HesseCurve.mk μ).isUnit_μ_sub_one hμ).unit⁻¹.isUnit).pow 3)

/-- **Involution property of the M\"obius parameter**: $\nu(\nu(\mu)) = \mu$ for all $\mu \in R$
with $3 \in R^\times$ and $\mu^3 - 1 \in R^\times$. -/
@[simp] theorem hesseDualParam_hesseDualParam {μ : R} (h3 : IsUnit (3 : R))
    (hμ : IsUnit (μ ^ 3 - 1)) :
    hesseDualParam (isUnit_hesseDualParam_cube_sub_one h3 hμ) = μ := by
  set hν := isUnit_hesseDualParam_cube_sub_one h3 hμ
  have hν1 := (HesseCurve.mk (hesseDualParam hμ)).isUnit_μ_sub_one hν
  refine hν1.mul_right_cancel ?_
  have hu := ((HesseCurve.mk μ).isUnit_μ_sub_one hμ).mul_val_inv
  have hdu := hν1.mul_val_inv
  have hval := hesseDualParam_def hμ
  rw [hesseDualParam_def hν]; grobner

/-- Whenever $3 \in R^\times$ and $\mu^3 - 1 \in R^\times$, the target level-three normal form
`levelThreeNormalForm (hesseDualParam hμ)` is elliptic over `R`. -/
theorem isElliptic_levelThreeNormalForm_hesseDualParam {μ : R} (h3 : IsUnit (3 : R))
    (hμ : IsUnit (μ ^ 3 - 1)) : (levelThreeNormalForm (hesseDualParam hμ)).IsElliptic :=
  (isElliptic_levelThreeNormalForm_iff (hesseDualParam hμ)).mpr
    ⟨h3, isUnit_hesseDualParam_cube_sub_one h3 hμ⟩

/-- **Pure-scaling equivalence between `hesseWeierstrass` and `levelThreeNormalForm`**: whenever
$\mu^3 - 1 \in R^\times$, $S(\mu - 1) = (\mu - 1, 0, 0, 0)$ carries $W_{\mathrm{Hesse}}(\mu)$ onto
$E_{\mathrm{lvl3}}(\nu(\mu))$. -/
theorem variableChange_hesseWeierstrass_eq_levelThreeNormalForm {μ : R}
    (hμ : IsUnit (μ ^ 3 - 1)) :
    (⟨((HesseCurve.mk μ).isUnit_μ_sub_one hμ).unit, 0, 0, 0⟩ : VariableChange R) •
      hesseWeierstrass μ = levelThreeNormalForm (hesseDualParam hμ) := by
  ext
  · simp only [variableChange_a₁, hesseWeierstrass_a₁, levelThreeNormalForm_a₁,
      hesseDualParam_def]; ring
  · simp [variableChange_a₂]
  · rw [variableChange_a₃, hesseWeierstrass_a₃, hesseWeierstrass_a₁, levelThreeNormalForm_a₃,
      hesseDualParam_cube_sub_one]; ring
  · simp [variableChange_a₄]
  · simp [variableChange_a₆]

end MobiusDuality

end WeierstrassCurve

end
