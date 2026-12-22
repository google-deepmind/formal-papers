module

public import PaperLib.AlgebraicGeometry.SingularityTheory.HasseSchmidt
public import PaperLib.GroupTheory.ExteriorPower.Wedge2

/-!
# Truncated Logarithmic Functionals, Kontsevich's Logarithm, and Additive Dilogarithms

Over any commutative ring $R$, this module develops the low-degree logarithmic unit homomorphisms
$\ell_1, \ell_2$ and tangent rescaling endomorphisms on truncated polynomial algebras
$R_m = R[t]/(t^m)$ (`AdjoinRoot ((X : R[X]) ^ m)`), factorial-denominator inverses, dilogarithmic
units $R^\flat$, characteristic-zero and characteristic-$p$ additive dilogarithm generators,
Kontsevich's $1\frac{1}{2}$-logarithm $\pounds_1$, and the combined infinitesimal tangent regulator
over fields.

## Main declarations

- `PaperLib.AdjoinRoot.truncUnitZero`, `PaperLib.AdjoinRoot.truncEll1`,
  `PaperLib.AdjoinRoot.truncEll1Hom`, `PaperLib.AdjoinRoot.truncEll2`,
  `PaperLib.AdjoinRoot.truncEll2Hom`: zeroth-order unit projection and first/second logarithmic
  unit homomorphisms on $(R[t]/(t^m))^\times$.
- `PaperLib.AdjoinRoot.truncRescale`, `PaperLib.AdjoinRoot.truncFirstOrder`: tangent rescaling
  $R$-algebra endomorphism $t \mapsto \lambda t$ and first-order elements $s + c t$ in
  $R[t]/(t^m)$.
- `PaperLib.Ring.factorialInvNat`: canonical inverse $k^{-1} \in R$ for $1 \le k < p$ when
  $(p - 1)! \in R^\times$.
- `PaperLib.Ring.IsDilogUnit`, `PaperLib.Ring.BlochFlat`, `PaperLib.Ring.unitOfBlochFlat`,
  `PaperLib.Ring.oneSubUnitOfBlochFlat`, `PaperLib.Ring.BlochFlat.ofAddEqOne`,
  `PaperLib.Ring.BlochFlat.map`: dilogarithmic units $s(1 - s) \in R^\times$ and the Bloch
  generating subtype $R^\flat$ with functoriality.
- `PaperLib.Ring.ellPairing`, `PaperLib.Ring.ellWedgeHom`, `PaperLib.Ring.additiveDilogGen`: the
  logarithmic exterior pairing $\ell = \ell_2 \wedge \ell_1$, its universal lift
  $\Lambda^2 (R[t]/(t^3))^\times \to+ R$, and the characteristic-zero additive dilogarithm
  generator $\ell i_2$.
- `PaperLib.Ring.kontsevichLogPoly`, `PaperLib.Ring.kontsevichLog`,
  `PaperLib.Ring.charPAdditiveDilogGen`: Kontsevich's $1\frac{1}{2}$-logarithm $\pounds_1$ and
  the characteristic-$p$ additive dilogarithm generator $\ell i_2^{(p)}$.
- `PaperLib.Ring.dilogTangentMap`, `PaperLib.Ring.dilogTangentLinearEquiv`: the combined
  infinitesimal tangent regulator linear map and linear isomorphism on $k \times k$ over a field
  $k$.
- `PaperLib.Ring.fiveTermQuot1`, `PaperLib.Ring.fiveTermQuot2`, `PaperLib.Ring.fiveTermQuot3`,
  `PaperLib.Ring.fiveTermRel`, `PaperLib.Ring.PreBlochGroup`, `PaperLib.Ring.preBlochSym`,
  `PaperLib.Ring.PreBlochGroup.lift`, `PaperLib.Ring.PreBlochGroup.map`: the five-term
  quotients, weight-$2$ pre-Bloch group $B_2(R)$, universal property, and functoriality.
- `PaperLib.Ring.preBlochPreDiff`, `PaperLib.Ring.blochDiff`,
  `PaperLib.Ring.infinitesimalRegulator`: the natural Bloch differential
  $\delta : B_2(R) \to+ \Lambda^2 R^\times$, the infinitesimal regulator
  $B_2(R[t]/(t^3)) \to+ R$, and nontriviality over $\mathbb{Q}$.

## References

- S. Bloch and H. Esnault, *The additive dilogarithm*, Documenta Math. Extra Vol. (2003), 131–155,
  doi:10.4171/dms/3/4.
- P. Elbaz-Vincent and H. Gangl, *On Poly(ana)logs I*, Compositio Math. **130** (2002), 161–214,
  doi:10.1023/A:1013757217319.
- C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in Math.
  **145**, AMS, 2013, ISBN 978-0-8218-9132-2.
* Mee Seong Im, Clement Kam, Caden Pici, *Diagrammatics of information*, arXiv:2502.01983 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open Polynomial hiding algebraMap_eq
open AdjoinRoot

namespace PaperLib

namespace AdjoinRoot

section TruncatedLogarithms

variable {R : Type*} [CommRing R]

/-- Zeroth-order unit homomorphism $u_0 : (R[t]/(t^m))^\times \to R^\times$ induced by the
constant-term $R$-algebra augmentation $t_0$ for $m \ne 0$. -/
noncomputable def truncUnitZero (m : ℕ) [NeZero m] :
    (AdjoinRoot ((X : R[X]) ^ m))ˣ →* Rˣ :=
  Units.map (truncEvalZero (R := R) m).toRingHom.toMonoidHom

/-- Definitional unfolding of `PaperLib.AdjoinRoot.truncUnitZero`. -/
theorem truncUnitZero_def (m : ℕ) [NeZero m] :
    truncUnitZero (R := R) m = Units.map (truncEvalZero (R := R) m).toRingHom.toMonoidHom := by rfl

/-- Underlying value of `PaperLib.AdjoinRoot.truncUnitZero m u` in $R$ equals the constant
coefficient `truncCoeff m 0 u`. -/
@[simp, grind =] theorem coe_truncUnitZero (m : ℕ) [NeZero m]
    (u : (AdjoinRoot ((X : R[X]) ^ m))ˣ) :
    (truncUnitZero m u : R) = truncCoeff m 0 (u : AdjoinRoot ((X : R[X]) ^ m)) := by
  simp [truncUnitZero_def]

/-- An element of $R[t]/(t^m)$ ($m \ne 0$) is a unit if and only if its constant coefficient
$t_0(u)$ is a unit in $R$. -/
theorem isUnit_iff_truncCoeff_zero_of_neZero {m : ℕ} [NeZero m]
    {u : AdjoinRoot ((X : R[X]) ^ m)} :
    IsUnit u ↔ IsUnit (truncCoeff m 0 u) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  exact isUnit_iff_truncCoeff_zero

/-- First logarithmic functional $\ell_1(u) = t_1(u) u_0(u)^{-1}$ on $(R[t]/(t^m))^\times$
($m \ne 0$). -/
noncomputable def truncEll1 (m : ℕ) [NeZero m] (u : (AdjoinRoot ((X : R[X]) ^ m))ˣ) : R :=
  truncCoeff m 1 (u : AdjoinRoot ((X : R[X]) ^ m)) * (↑(truncUnitZero m u)⁻¹ : R)

/-- Definitional unfolding of `PaperLib.AdjoinRoot.truncEll1`. -/
theorem truncEll1_def (m : ℕ) [NeZero m] (u : (AdjoinRoot ((X : R[X]) ^ m))ˣ) :
    truncEll1 m u =
      truncCoeff m 1 (u : AdjoinRoot ((X : R[X]) ^ m)) * (↑(truncUnitZero m u)⁻¹ : R) := by rfl

/-- The first logarithmic functional $\ell_1$ vanishes at $1 \in (R[t]/(t^m))^\times$. -/
@[simp, grind =] theorem truncEll1_one (m : ℕ) [NeZero m] :
    truncEll1 m (1 : (AdjoinRoot ((X : R[X]) ^ m))ˣ) = 0 := by simp [truncEll1_def]

private lemma truncCoeff_one_mul_eq {m : ℕ} (hm : 1 < m) (x y : AdjoinRoot ((X : R[X]) ^ m)) :
    truncCoeff m 1 (x * y) =
      truncCoeff m 0 x * truncCoeff m 1 y + truncCoeff m 1 x * truncCoeff m 0 y := by
  have hant : (Finset.antidiagonal 1 : Finset (ℕ × ℕ)) = {(0, 1), (1, 0)} := by decide
  rw [truncCoeff_mul hm, hant, Finset.sum_insert (by decide), Finset.sum_singleton]

private lemma truncCoeff_two_mul_eq {m : ℕ} (hm : 2 < m) (x y : AdjoinRoot ((X : R[X]) ^ m)) :
    truncCoeff m 2 (x * y) =
      truncCoeff m 0 x * truncCoeff m 2 y + truncCoeff m 1 x * truncCoeff m 1 y +
        truncCoeff m 2 x * truncCoeff m 0 y := by
  have hant : (Finset.antidiagonal 2 : Finset (ℕ × ℕ)) = {(0, 2), (1, 1), (2, 0)} := by decide
  rw [truncCoeff_mul hm, hant, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, add_assoc]

/-- Additivity of the first logarithmic functional: for $m > 1$,
$\ell_1(u v) = \ell_1(u) + \ell_1(v)$. -/
theorem truncEll1_mul {m : ℕ} [NeZero m] (hm : 1 < m)
    (u v : (AdjoinRoot ((X : R[X]) ^ m))ˣ) :
    truncEll1 m (u * v) = truncEll1 m u + truncEll1 m v := by
  rw [truncEll1_def, truncEll1_def, truncEll1_def, Units.val_mul, truncCoeff_one_mul_eq hm,
    map_mul, mul_inv]
  have hu0 : truncCoeff m 0 (u : AdjoinRoot ((X : R[X]) ^ m)) *
      (↑(truncUnitZero m u)⁻¹ : R) = 1 := by
    rw [← coe_truncUnitZero]; exact (truncUnitZero m u).mul_inv
  have hv0 : truncCoeff m 0 (v : AdjoinRoot ((X : R[X]) ^ m)) *
      (↑(truncUnitZero m v)⁻¹ : R) = 1 := by
    rw [← coe_truncUnitZero]; exact (truncUnitZero m v).mul_inv
  rw [Units.val_mul]
  linear_combination
    truncCoeff m 1 (v : AdjoinRoot ((X : R[X]) ^ m)) * (↑(truncUnitZero m v)⁻¹ : R) * hu0 +
      truncCoeff m 1 (u : AdjoinRoot ((X : R[X]) ^ m)) * (↑(truncUnitZero m u)⁻¹ : R) * hv0

/-- Bundled additive homomorphism $\ell_1 : \mathrm{Additive}((R[t]/(t^m))^\times) \to+ R$
for $m > 1$. -/
noncomputable def truncEll1Hom {m : ℕ} [NeZero m] (hm : 1 < m) :
    Additive (AdjoinRoot ((X : R[X]) ^ m))ˣ →+ R where
  toFun u := truncEll1 m (Additive.toMul u)
  map_zero' := truncEll1_one m
  map_add' u v := truncEll1_mul hm (Additive.toMul u) (Additive.toMul v)

/-- Evaluation of `PaperLib.AdjoinRoot.truncEll1Hom` on `u`. -/
@[simp, grind =] theorem truncEll1Hom_apply {m : ℕ} [NeZero m] (hm : 1 < m)
    (u : Additive (AdjoinRoot ((X : R[X]) ^ m))ˣ) :
    truncEll1Hom hm u = truncEll1 m (Additive.toMul u) := by rfl

/-- Truncation invariance of $\ell_1$: for $2 \le m \le n$, $\ell_1$ commutes with the unit map
induced by `truncQuot`. -/
theorem truncEll1_truncQuot {m n : ℕ} [NeZero m] [NeZero n] (hm : 1 < m) (hmn : m ≤ n)
    (u : (AdjoinRoot ((X : R[X]) ^ n))ˣ) :
    truncEll1 m (Units.map (truncQuot (R := R) hmn).toRingHom.toMonoidHom u) =
      truncEll1 n u := by
  have hu0 : truncUnitZero m (Units.map (truncQuot (R := R) hmn).toRingHom.toMonoidHom u) =
      truncUnitZero n u := by
    ext; simp [truncCoeff_truncQuot_of_lt hmn (Nat.pos_of_ne_zero (NeZero.ne m))]
  rw [truncEll1_def, truncEll1_def, hu0]
  simp [truncCoeff_truncQuot_of_lt hmn hm]

/-- Second logarithmic functional
$\ell_2(u) = t_2(u) u_0(u)^{-1} - \frac{1}{2} t_1(u)^2 u_0(u)^{-2}$ on $(R[t]/(t^m))^\times$
for $m \ne 0$ and $2 \in R^\times$. -/
noncomputable def truncEll2 (m : ℕ) [NeZero m] (h2 : IsUnit (2 : R))
    (u : (AdjoinRoot ((X : R[X]) ^ m))ˣ) : R :=
  truncCoeff m 2 (u : AdjoinRoot ((X : R[X]) ^ m)) * (↑(truncUnitZero m u)⁻¹ : R) -
    (↑h2.unit⁻¹ : R) * (truncCoeff m 1 (u : AdjoinRoot ((X : R[X]) ^ m))) ^ 2 *
      (↑(truncUnitZero m u)⁻¹ : R) ^ 2

/-- Definitional unfolding of `PaperLib.AdjoinRoot.truncEll2`. -/
theorem truncEll2_def (m : ℕ) [NeZero m] (h2 : IsUnit (2 : R))
    (u : (AdjoinRoot ((X : R[X]) ^ m))ˣ) :
    truncEll2 m h2 u =
      truncCoeff m 2 (u : AdjoinRoot ((X : R[X]) ^ m)) * (↑(truncUnitZero m u)⁻¹ : R) -
        (↑h2.unit⁻¹ : R) * (truncCoeff m 1 (u : AdjoinRoot ((X : R[X]) ^ m))) ^ 2 *
          (↑(truncUnitZero m u)⁻¹ : R) ^ 2 := by rfl

/-- The second logarithmic functional $\ell_2$ vanishes at $1 \in (R[t]/(t^m))^\times$. -/
@[simp, grind =] theorem truncEll2_one (m : ℕ) [NeZero m] (h2 : IsUnit (2 : R)) :
    truncEll2 m h2 (1 : (AdjoinRoot ((X : R[X]) ^ m))ˣ) = 0 := by simp [truncEll2_def]

/-- Additivity of the second logarithmic functional: for $m > 2$ and $2 \in R^\times$,
$\ell_2(u v) = \ell_2(u) + \ell_2(v)$. -/
theorem truncEll2_mul {m : ℕ} [NeZero m] (hm : 2 < m) (h2 : IsUnit (2 : R))
    (u v : (AdjoinRoot ((X : R[X]) ^ m))ˣ) :
    truncEll2 m h2 (u * v) = truncEll2 m h2 u + truncEll2 m h2 v := by
  have hm1 : 1 < m := by omega
  have hsq : ∀ w : (AdjoinRoot ((X : R[X]) ^ m))ˣ,
      (↑h2.unit⁻¹ : R) * (truncCoeff m 1 (w : AdjoinRoot ((X : R[X]) ^ m))) ^ 2 *
          (↑(truncUnitZero m w)⁻¹ : R) ^ 2 =
        (↑h2.unit⁻¹ : R) * (truncEll1 m w) ^ 2 := fun w ↦ by rw [truncEll1_def]; ring
  rw [truncEll2_def, truncEll2_def, truncEll2_def, hsq (u * v), hsq u, hsq v,
    truncEll1_mul hm1 u v, Units.val_mul, truncCoeff_two_mul_eq hm, map_mul, mul_inv,
    Units.val_mul]
  have hu0 : truncCoeff m 0 (u : AdjoinRoot ((X : R[X]) ^ m)) *
      (↑(truncUnitZero m u)⁻¹ : R) = 1 := by
    rw [← coe_truncUnitZero]; exact (truncUnitZero m u).mul_inv
  have hv0 : truncCoeff m 0 (v : AdjoinRoot ((X : R[X]) ^ m)) *
      (↑(truncUnitZero m v)⁻¹ : R) = 1 := by
    rw [← coe_truncUnitZero]; exact (truncUnitZero m v).mul_inv
  have hhalf : (2 : R) * (↑h2.unit⁻¹ : R) = 1 := by
    have h := h2.unit.mul_inv; rwa [IsUnit.unit_spec] at h
  rw [truncEll1_def, truncEll1_def]
  linear_combination
    truncCoeff m 2 (v : AdjoinRoot ((X : R[X]) ^ m)) * (↑(truncUnitZero m v)⁻¹ : R) * hu0 +
      truncCoeff m 2 (u : AdjoinRoot ((X : R[X]) ^ m)) * (↑(truncUnitZero m u)⁻¹ : R) * hv0 -
      truncCoeff m 1 (u : AdjoinRoot ((X : R[X]) ^ m)) * (↑(truncUnitZero m u)⁻¹ : R) *
        truncCoeff m 1 (v : AdjoinRoot ((X : R[X]) ^ m)) * (↑(truncUnitZero m v)⁻¹ : R) * hhalf

/-- Bundled additive homomorphism $\ell_2 : \mathrm{Additive}((R[t]/(t^m))^\times) \to+ R$
for $m > 2$ and $2 \in R^\times$. -/
noncomputable def truncEll2Hom {m : ℕ} [NeZero m] (hm : 2 < m) (h2 : IsUnit (2 : R)) :
    Additive (AdjoinRoot ((X : R[X]) ^ m))ˣ →+ R where
  toFun u := truncEll2 m h2 (Additive.toMul u)
  map_zero' := truncEll2_one m h2
  map_add' u v := truncEll2_mul hm h2 (Additive.toMul u) (Additive.toMul v)

/-- Evaluation of `PaperLib.AdjoinRoot.truncEll2Hom` on `u`. -/
@[simp, grind =] theorem truncEll2Hom_apply {m : ℕ} [NeZero m] (hm : 2 < m) (h2 : IsUnit (2 : R))
    (u : Additive (AdjoinRoot ((X : R[X]) ^ m))ˣ) :
    truncEll2Hom hm h2 u = truncEll2 m h2 (Additive.toMul u) := by rfl

/-- Truncation invariance of $\ell_2$: for $3 \le m \le n$ and $2 \in R^\times$, $\ell_2$
commutes with the unit map induced by `truncQuot`. -/
theorem truncEll2_truncQuot {m n : ℕ} [NeZero m] [NeZero n] (hm : 2 < m) (hmn : m ≤ n)
    (h2 : IsUnit (2 : R)) (u : (AdjoinRoot ((X : R[X]) ^ n))ˣ) :
    truncEll2 m h2 (Units.map (truncQuot (R := R) hmn).toRingHom.toMonoidHom u) =
      truncEll2 n h2 u := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hm1 : 1 < m := by omega
  have hu0 : truncUnitZero m (Units.map (truncQuot (R := R) hmn).toRingHom.toMonoidHom u) =
      truncUnitZero n u := by ext; simp [truncCoeff_truncQuot_of_lt hmn hm0]
  rw [truncEll2_def, truncEll2_def, hu0]
  simp [truncCoeff_truncQuot_of_lt hmn hm1, truncCoeff_truncQuot_of_lt hmn hm]

/-- Tangent rescaling $R$-algebra endomorphism $\rho_\lambda : R[t]/(t^m) \toₐ[R] R[t]/(t^m)$
sending $t \mapsto \lambda t$. -/
noncomputable def truncRescale (m : ℕ) (lam : R) :
    AdjoinRoot ((X : R[X]) ^ m) →ₐ[R] AdjoinRoot ((X : R[X]) ^ m) :=
  liftAlgHom ((X : R[X]) ^ m) (Algebra.ofId R _)
    (algebraMap R _ lam * root ((X : R[X]) ^ m))
    (by rw [eval₂_X_pow, mul_pow, root_pow_eq_zero_of_le le_rfl, mul_zero])

/-- Definitional unfolding of `PaperLib.AdjoinRoot.truncRescale`. -/
theorem truncRescale_def (m : ℕ) (lam : R) :
    truncRescale m lam =
      liftAlgHom ((X : R[X]) ^ m) (Algebra.ofId R _)
        (algebraMap R _ lam * root ((X : R[X]) ^ m))
        (by rw [eval₂_X_pow, mul_pow, root_pow_eq_zero_of_le le_rfl, mul_zero]) := by rfl

/-- Tangent rescaling $\rho_\lambda$ maps the indeterminate $t$ to $\lambda t$. -/
@[simp, grind =] theorem truncRescale_root (m : ℕ) (lam : R) :
    truncRescale m lam (root ((X : R[X]) ^ m)) =
      algebraMap R _ lam * root ((X : R[X]) ^ m) := by simp [truncRescale_def]

/-- Tangent rescaling $\rho_\lambda$ fixes scalar elements $r \in R$. -/
@[simp, grind =] theorem truncRescale_of (m : ℕ) (lam r : R) :
    truncRescale m lam (of ((X : R[X]) ^ m) r) = of ((X : R[X]) ^ m) r := by
  rw [← algebraMap_eq, AlgHom.commutes]

/-- For every $i < m$, tangent rescaling multiplies the $i$-th coefficient in $R[t]/(t^m)$ by
$\lambda^i$. -/
@[simp, grind =] theorem truncCoeff_truncRescale {m i : ℕ} (hi : i < m) (lam : R)
    (z : AdjoinRoot ((X : R[X]) ^ m)) :
    truncCoeff m i (truncRescale m lam z) = lam ^ i * truncCoeff m i z := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  conv_lhs => rw [eq_sum_truncCoeff k z]
  rw [map_sum]
  have hterm : ∀ j : Fin (k + 1),
      truncRescale (k + 1) lam
          (algebraMap R _ (truncCoeff (k + 1) j z) * root ((X : R[X]) ^ (k + 1)) ^ (j : ℕ)) =
        algebraMap R _ (lam ^ (j : ℕ) * truncCoeff (k + 1) j z) *
          root ((X : R[X]) ^ (k + 1)) ^ (j : ℕ) := fun j ↦ by
    rw [map_mul, AlgHom.commutes, map_pow, truncRescale_root, mul_pow, map_mul, map_pow]; ring
  simp_rw [hterm]
  exact truncCoeff_sum_root_pow k (fun j ↦ lam ^ (j : ℕ) * truncCoeff (k + 1) j z) ⟨i, hi⟩

/-- First-order element $s + c t$ in the truncated polynomial algebra $R[t]/(t^m)$. -/
noncomputable def truncFirstOrder (m : ℕ) (s c : R) : AdjoinRoot ((X : R[X]) ^ m) :=
  of ((X : R[X]) ^ m) s + of ((X : R[X]) ^ m) c * root ((X : R[X]) ^ m)

/-- Definitional unfolding of `PaperLib.AdjoinRoot.truncFirstOrder`. -/
theorem truncFirstOrder_def (m : ℕ) (s c : R) :
    truncFirstOrder m s c =
      of ((X : R[X]) ^ m) s + of ((X : R[X]) ^ m) c * root ((X : R[X]) ^ m) := by rfl

/-- The constant coefficient of the first-order element $s + c t$ in $R[t]/(t^m)$ ($m \ne 0$)
is $s$. -/
@[simp, grind =] theorem truncCoeff_zero_truncFirstOrder (m : ℕ) [NeZero m] (s c : R) :
    truncCoeff m 0 (truncFirstOrder m s c) = s := by
  rw [truncFirstOrder_def, map_add, truncCoeff_of, ← mk_C, ← mk_X, ← map_mul, truncCoeff_mk]
  simp [Nat.pos_of_ne_zero (NeZero.ne m)]

/-- The degree-$1$ coefficient of the first-order element $s + c t$ in $R[t]/(t^m)$ ($m > 1$)
is $c$. -/
@[simp, grind =] theorem truncCoeff_one_truncFirstOrder {m : ℕ} (hm : 1 < m) (s c : R) :
    truncCoeff m 1 (truncFirstOrder m s c) = c := by
  rw [truncFirstOrder_def, map_add, truncCoeff_of, ← pow_one (root ((X : R[X]) ^ m)),
    truncCoeff_of_mul_root_pow hm]
  simp

end TruncatedLogarithms

end AdjoinRoot

namespace Ring

section FactorialInvAndDilogUnits

variable {R : Type*} [CommRing R]

/-- Canonical inverse $k^{-1} \in R$ for $1 \le k < p$ when $(p - 1)! \in R^\times$, defined via
$\bigl(\prod_{j \in \{1, \dots, p - 1\} \setminus \{k\}} j\bigr) \cdot ((p - 1)!)^{-1}$. -/
noncomputable def factorialInvNat {p : ℕ} (hfact : IsUnit (((p - 1).factorial : ℕ) : R))
    (k : ℕ) : R :=
  (((Finset.Ico 1 p).erase k).prod fun j ↦ (j : R)) * (↑hfact.unit⁻¹ : R)

/-- Definitional unfolding of `PaperLib.Ring.factorialInvNat`. -/
theorem factorialInvNat_def {p : ℕ} (hfact : IsUnit (((p - 1).factorial : ℕ) : R)) (k : ℕ) :
    factorialInvNat hfact k =
      (((Finset.Ico 1 p).erase k).prod fun j ↦ (j : R)) * (↑hfact.unit⁻¹ : R) := by rfl

/-- Left inverse identity $k \cdot k^{-1} = 1$ in $R$ for $1 \le k < p$ when
$(p - 1)! \in R^\times$. -/
theorem mul_factorialInvNat {p k : ℕ} (hfact : IsUnit (((p - 1).factorial : ℕ) : R))
    (hk1 : 1 ≤ k) (hkp : k < p) :
    (k : R) * factorialInvNat hfact k = 1 := by
  rw [factorialInvNat_def, ← mul_assoc,
    Finset.mul_prod_erase (Finset.Ico 1 p) (fun j ↦ (j : R)) (Finset.mem_Ico.mpr ⟨hk1, hkp⟩)]
  have hprod : (∏ j ∈ Finset.Ico 1 p, (j : R)) = (((p - 1).factorial : ℕ) : R) := by
    have hico : Finset.Ico 1 p = Finset.Ico 1 (p - 1 + 1) := by congr 1; omega
    rw [hico, ← Nat.cast_prod, Finset.prod_Ico_id_eq_factorial]
  have hinv : (((p - 1).factorial : ℕ) : R) * (↑hfact.unit⁻¹ : R) = 1 := by
    have h := hfact.unit.mul_inv; rwa [IsUnit.unit_spec] at h
  rw [hprod]; exact hinv

/-- Right inverse identity $k^{-1} \cdot k = 1$ in $R$ for $1 \le k < p$ when
$(p - 1)! \in R^\times$. -/
theorem factorialInvNat_mul {p k : ℕ} (hfact : IsUnit (((p - 1).factorial : ℕ) : R))
    (hk1 : 1 ≤ k) (hkp : k < p) :
    factorialInvNat hfact k * (k : R) = 1 := by
  rw [mul_comm, mul_factorialInvNat hfact hk1 hkp]

variable (R) in
/-- An element $s \in R$ is a dilogarithmic unit ($s \in R^\flat$) if $s(1 - s) \in R^\times$. -/
def IsDilogUnit (s : R) : Prop := IsUnit (s * (1 - s))

variable (R) in
/-- Definitional unfolding of `PaperLib.Ring.IsDilogUnit`. -/
theorem isDilogUnit_def (s : R) : IsDilogUnit R s = IsUnit (s * (1 - s)) := by rfl

/-- Equivalence characterization of `PaperLib.Ring.IsDilogUnit`. -/
@[simp, grind =] theorem isDilogUnit_iff {s : R} :
    IsDilogUnit R s ↔ IsUnit (s * (1 - s)) := Iff.rfl

/-- Every dilogarithmic unit $s \in R^\flat$ is a unit in $R$. -/
theorem IsDilogUnit.isUnit {s : R} (hs : IsDilogUnit R s) : IsUnit s :=
  isUnit_of_mul_isUnit_left hs

/-- For every dilogarithmic unit $s \in R^\flat$, $1 - s$ is a unit in $R$. -/
theorem IsDilogUnit.isUnit_one_sub {s : R} (hs : IsDilogUnit R s) : IsUnit (1 - s) :=
  isUnit_of_mul_isUnit_right hs

/-- An element $s \in R$ belongs to $R^\flat$ if and only if both $s \in R^\times$ and
$1 - s \in R^\times$. -/
theorem isDilogUnit_iff_isUnit_and_isUnit_one_sub {s : R} :
    IsDilogUnit R s ↔ IsUnit s ∧ IsUnit (1 - s) :=
  ⟨fun h ↦ ⟨h.isUnit, h.isUnit_one_sub⟩, fun ⟨h1, h2⟩ ↦ h1.mul h2⟩

/-- Symmetry of $R^\flat$ under $s \mapsto 1 - s$. -/
theorem IsDilogUnit.one_sub {s : R} (hs : IsDilogUnit R s) : IsDilogUnit R (1 - s) := by
  rw [isDilogUnit_iff, sub_sub_cancel, mul_comm]; exact hs

/-- Ring homomorphisms $f : R \to+* S$ map $R^\flat$ into $S^\flat$. -/
theorem IsDilogUnit.map {S : Type*} [CommRing S] (f : R →+* S) {s : R}
    (hs : IsDilogUnit R s) : IsDilogUnit S (f s) := by
  rw [isDilogUnit_iff] at hs ⊢
  have h := hs.map f; rwa [map_mul, map_sub, map_one] at h

/-- For $m \ne 0$, an element $x \in R[t]/(t^m)$ belongs to $(R[t]/(t^m))^\flat$ if and only if
its constant coefficient $t_0(x)$ belongs to $R^\flat$. -/
theorem isDilogUnit_adjoinRoot_X_pow_iff {m : ℕ} [NeZero m]
    {x : AdjoinRoot ((X : R[X]) ^ m)} :
    IsDilogUnit (AdjoinRoot ((X : R[X]) ^ m)) x ↔
      IsDilogUnit R (truncCoeff m 0 x) := by
  rw [isDilogUnit_iff_isUnit_and_isUnit_one_sub, isDilogUnit_iff_isUnit_and_isUnit_one_sub,
    AdjoinRoot.isUnit_iff_truncCoeff_zero_of_neZero,
    AdjoinRoot.isUnit_iff_truncCoeff_zero_of_neZero, map_sub, truncCoeff_one]
  simp [Nat.pos_of_ne_zero (NeZero.ne m)]

/-- For $s \in R^\flat$, $c \in R$, and $m \ne 0$, the first-order element $s + c t$ belongs to
$(R[t]/(t^m))^\flat$. -/
theorem IsDilogUnit.truncFirstOrder {m : ℕ} [NeZero m] {s : R} (hs : IsDilogUnit R s) (c : R) :
    IsDilogUnit (AdjoinRoot ((X : R[X]) ^ m)) (AdjoinRoot.truncFirstOrder m s c) := by
  rwa [isDilogUnit_adjoinRoot_X_pow_iff, AdjoinRoot.truncCoeff_zero_truncFirstOrder]

/-- In any nontrivial commutative ring $R$, $0 \notin R^\flat$. -/
theorem not_isDilogUnit_zero [Nontrivial R] : ¬ IsDilogUnit R (0 : R) := by
  rw [isDilogUnit_iff, zero_mul]; exact not_isUnit_zero

/-- In any nontrivial commutative ring $R$, $1 \notin R^\flat$. -/
theorem not_isDilogUnit_one [Nontrivial R] : ¬ IsDilogUnit R (1 : R) := by
  rw [isDilogUnit_iff, sub_self, mul_zero]; exact not_isUnit_zero

variable (R) in
/-- The Bloch generating subtype $R^\flat = \{x \in R \mid x(1 - x) \in R^\times\}$ of
dilogarithmic units of a commutative ring $R$. -/
abbrev BlochFlat : Type _ := {x : R // IsDilogUnit R x}

/-- Extract the unit $x \in R^\times$ from a dilogarithmic unit $x \in R^\flat$. -/
noncomputable def unitOfBlochFlat (x : BlochFlat R) : Rˣ := x.property.isUnit.unit

/-- Definitional unfolding of `PaperLib.Ring.unitOfBlochFlat`. -/
theorem unitOfBlochFlat_def (x : BlochFlat R) : unitOfBlochFlat x = x.property.isUnit.unit := by rfl

/-- Underlying value of `PaperLib.Ring.unitOfBlochFlat x` in $R$ is `x.1`. -/
@[simp, grind =] theorem coe_unitOfBlochFlat (x : BlochFlat R) :
    (unitOfBlochFlat x : R) = x.val := IsUnit.unit_spec x.property.isUnit

/-- Extract the complementary unit $1 - x \in R^\times$ from a dilogarithmic unit
$x \in R^\flat$. -/
noncomputable def oneSubUnitOfBlochFlat (x : BlochFlat R) : Rˣ := x.property.isUnit_one_sub.unit

/-- Definitional unfolding of `PaperLib.Ring.oneSubUnitOfBlochFlat`. -/
theorem oneSubUnitOfBlochFlat_def (x : BlochFlat R) :
    oneSubUnitOfBlochFlat x = x.property.isUnit_one_sub.unit := by rfl

/-- Underlying value of `PaperLib.Ring.oneSubUnitOfBlochFlat x` in $R$ is `1 - x.1`. -/
@[simp, grind =] theorem coe_oneSubUnitOfBlochFlat (x : BlochFlat R) :
    (oneSubUnitOfBlochFlat x : R) = 1 - x.val := IsUnit.unit_spec x.property.isUnit_one_sub

/-- For every $x \in R^\flat$, the extracted units $u(x)$ and $v(x) = 1 - x$ sum to $1$ in $R$. -/
theorem unitOfBlochFlat_add_oneSubUnitOfBlochFlat (x : BlochFlat R) :
    (unitOfBlochFlat x : R) + (oneSubUnitOfBlochFlat x : R) = 1 := by
  rw [coe_unitOfBlochFlat, coe_oneSubUnitOfBlochFlat, add_sub_cancel]

/-- Construct an element of $R^\flat$ from a pair of units $u, v \in R^\times$ satisfying
$u + v = 1$ in $R$. -/
def BlochFlat.ofAddEqOne (u v : Rˣ) (h : (u : R) + (v : R) = 1) : BlochFlat R :=
  ⟨(u : R), isDilogUnit_iff_isUnit_and_isUnit_one_sub.2 ⟨u.isUnit, by
    have hv : 1 - (u : R) = (v : R) := by linear_combination -h
    rw [hv]; exact v.isUnit⟩⟩

/-- Definitional unfolding of `PaperLib.Ring.BlochFlat.ofAddEqOne`. -/
theorem BlochFlat.ofAddEqOne_def (u v : Rˣ) (h : (u : R) + (v : R) = 1) :
    BlochFlat.ofAddEqOne u v h =
      ⟨(u : R), isDilogUnit_iff_isUnit_and_isUnit_one_sub.2 ⟨u.isUnit, by
        have hv : 1 - (u : R) = (v : R) := by linear_combination -h
        rw [hv]; exact v.isUnit⟩⟩ := by rfl

/-- Underlying ring element of `PaperLib.Ring.BlochFlat.ofAddEqOne u v h` is `(u : R)`. -/
@[simp, grind =] theorem BlochFlat.coe_ofAddEqOne (u v : Rˣ) (h : (u : R) + (v : R) = 1) :
    (BlochFlat.ofAddEqOne u v h : R) = (u : R) := by rfl

/-- Extracting the unit from `PaperLib.Ring.BlochFlat.ofAddEqOne u v h` recovers `u`. -/
@[simp, grind =] theorem unitOfBlochFlat_ofAddEqOne (u v : Rˣ) (h : (u : R) + (v : R) = 1) :
    unitOfBlochFlat (BlochFlat.ofAddEqOne u v h) = u := by
  ext; exact coe_unitOfBlochFlat _

/-- Extracting the complementary unit from `PaperLib.Ring.BlochFlat.ofAddEqOne u v h` recovers
`v`. -/
@[simp, grind =] theorem oneSubUnitOfBlochFlat_ofAddEqOne (u v : Rˣ) (h : (u : R) + (v : R) = 1) :
    oneSubUnitOfBlochFlat (BlochFlat.ofAddEqOne u v h) = v := by
  ext; rw [coe_oneSubUnitOfBlochFlat, BlochFlat.coe_ofAddEqOne]; linear_combination -h

/-- Pushforward of dilogarithmic units $R^\flat \to S^\flat$ along a ring homomorphism
$f : R \to+* S$. -/
def BlochFlat.map {S : Type*} [CommRing S] (f : R →+* S) (x : BlochFlat R) : BlochFlat S :=
  ⟨f x.val, x.property.map f⟩

/-- Definitional unfolding of `PaperLib.Ring.BlochFlat.map`. -/
theorem BlochFlat.map_def {S : Type*} [CommRing S] (f : R →+* S) (x : BlochFlat R) :
    BlochFlat.map f x = ⟨f x.val, x.property.map f⟩ := by rfl

/-- Underlying element of `PaperLib.Ring.BlochFlat.map f x` in $S$ is `f x.1`. -/
@[simp, grind =] theorem BlochFlat.coe_map {S : Type*} [CommRing S] (f : R →+* S)
    (x : BlochFlat R) : (BlochFlat.map f x : S) = f x.val := by rfl

/-- `PaperLib.Ring.unitOfBlochFlat` commutes with pushforward along a ring homomorphism
$f : R \to+* S$. -/
@[simp, grind =] theorem unitOfBlochFlat_map {S : Type*} [CommRing S] (f : R →+* S)
    (x : BlochFlat R) :
    unitOfBlochFlat (BlochFlat.map f x) = Units.map f.toMonoidHom (unitOfBlochFlat x) := by
  ext; simp

/-- `PaperLib.Ring.oneSubUnitOfBlochFlat` commutes with pushforward along a ring homomorphism
$f : R \to+* S$. -/
@[simp, grind =] theorem oneSubUnitOfBlochFlat_map {S : Type*} [CommRing S] (f : R →+* S)
    (x : BlochFlat R) :
    oneSubUnitOfBlochFlat (BlochFlat.map f x) =
      Units.map f.toMonoidHom (oneSubUnitOfBlochFlat x) := by ext; simp

/-- Pushforward of dilogarithmic units along the identity ring homomorphism is the identity. -/
@[simp, grind =] theorem BlochFlat.map_id (x : BlochFlat R) :
    BlochFlat.map (RingHom.id R) x = x := by rfl

/-- Pushforward of dilogarithmic units respects composition of ring homomorphisms. -/
@[simp, grind =] theorem BlochFlat.map_comp {S T : Type*} [CommRing S] [CommRing T]
    (g : S →+* T) (f : R →+* S) (x : BlochFlat R) :
    BlochFlat.map (g.comp f) x = BlochFlat.map g (BlochFlat.map f x) := by rfl

end FactorialInvAndDilogUnits

section AdditiveDilogarithm

variable {R : Type*} [CommRing R]

private lemma truncUnitZero_truncFirstOrder_isUnit {m : ℕ} [NeZero m] {s : R}
    (hs : IsDilogUnit R s) (c : R) :
    AdjoinRoot.truncUnitZero m (hs.truncFirstOrder (m := m) c).isUnit.unit = hs.isUnit.unit := by
  ext; simp

private lemma truncUnitZero_truncFirstOrder_isUnit_one_sub {m : ℕ} [NeZero m] {s : R}
    (hs : IsDilogUnit R s) (c : R) :
    AdjoinRoot.truncUnitZero m (hs.truncFirstOrder (m := m) c).isUnit_one_sub.unit =
      hs.isUnit_one_sub.unit := by
  ext; simp [Nat.pos_of_ne_zero (NeZero.ne m)]

/-- Logarithmic exterior pairing $\ell(u, v) = \ell_2(u)\ell_1(v) - \ell_2(v)\ell_1(u)$ on
$(R[t]/(t^3))^\times \times (R[t]/(t^3))^\times$ when $2 \in R^\times$. -/
noncomputable def ellPairing (h2 : IsUnit (2 : R))
    (u v : (AdjoinRoot ((X : R[X]) ^ 3))ˣ) : R :=
  AdjoinRoot.truncEll2 3 h2 u * AdjoinRoot.truncEll1 3 v -
    AdjoinRoot.truncEll2 3 h2 v * AdjoinRoot.truncEll1 3 u

/-- Definitional unfolding of `PaperLib.Ring.ellPairing`. -/
theorem ellPairing_def (h2 : IsUnit (2 : R)) (u v : (AdjoinRoot ((X : R[X]) ^ 3))ˣ) :
    ellPairing h2 u v =
      AdjoinRoot.truncEll2 3 h2 u * AdjoinRoot.truncEll1 3 v -
        AdjoinRoot.truncEll2 3 h2 v * AdjoinRoot.truncEll1 3 u := by rfl

/-- Left multiplicativity-to-additivity of $\ell = \ell_2 \wedge \ell_1$ on
$(R[t]/(t^3))^\times$. -/
theorem ellPairing_mul_left (h2 : IsUnit (2 : R))
    (u₁ u₂ v : (AdjoinRoot ((X : R[X]) ^ 3))ˣ) :
    ellPairing h2 (u₁ * u₂) v = ellPairing h2 u₁ v + ellPairing h2 u₂ v := by
  rw [ellPairing_def, ellPairing_def, ellPairing_def,
    AdjoinRoot.truncEll2_mul (by decide : 2 < 3) h2,
    AdjoinRoot.truncEll1_mul (by decide : 1 < 3)]
  ring

/-- Right multiplicativity-to-additivity of $\ell = \ell_2 \wedge \ell_1$ on
$(R[t]/(t^3))^\times$. -/
theorem ellPairing_mul_right (h2 : IsUnit (2 : R))
    (u v₁ v₂ : (AdjoinRoot ((X : R[X]) ^ 3))ˣ) :
    ellPairing h2 u (v₁ * v₂) = ellPairing h2 u v₁ + ellPairing h2 u v₂ := by
  rw [ellPairing_def, ellPairing_def, ellPairing_def,
    AdjoinRoot.truncEll2_mul (by decide : 2 < 3) h2,
    AdjoinRoot.truncEll1_mul (by decide : 1 < 3)]
  ring

/-- Alternating property of the logarithmic exterior pairing: $\ell(u, u) = 0$. -/
@[simp, grind =] theorem ellPairing_self (h2 : IsUnit (2 : R))
    (u : (AdjoinRoot ((X : R[X]) ^ 3))ˣ) : ellPairing h2 u u = 0 := sub_self _

/-- The logarithmic exterior pairing $\ell : (R[t]/(t^3))^\times \times (R[t]/(t^3))^\times \to R$
is alternating multiplicatively bilinear. -/
theorem isAlternatingMulBilinear_ellPairing (h2 : IsUnit (2 : R)) :
    IsAlternatingMulBilinear (ellPairing h2) :=
  ⟨ellPairing_mul_left h2, ellPairing_mul_right h2, ellPairing_self h2⟩

/-- Universal additive homomorphism $\bar{\ell} : \Lambda^2 (R[t]/(t^3))^\times \to+ R$ induced by
the alternating logarithmic pairing $\ell = \ell_2 \wedge \ell_1$. -/
noncomputable def ellWedgeHom (h2 : IsUnit (2 : R)) :
    UnitWedge2 (AdjoinRoot ((X : R[X]) ^ 3)) →+ R :=
  Wedge2.lift (ellPairing h2) (isAlternatingMulBilinear_ellPairing h2)

/-- Definitional unfolding of `PaperLib.Ring.ellWedgeHom`. -/
theorem ellWedgeHom_def (h2 : IsUnit (2 : R)) :
    ellWedgeHom h2 = Wedge2.lift (ellPairing h2) (isAlternatingMulBilinear_ellPairing h2) := by rfl

/-- Evaluation of `PaperLib.Ring.ellWedgeHom` on a pure wedge $u \wedge v$ yields
`PaperLib.Ring.ellPairing`. -/
@[simp, grind =] theorem ellWedgeHom_wedge2 (h2 : IsUnit (2 : R))
    (u v : (AdjoinRoot ((X : R[X]) ^ 3))ˣ) :
    ellWedgeHom h2 (wedge2 u v) = ellPairing h2 u v :=
  Wedge2.lift_wedge2 (ellPairing h2) (isAlternatingMulBilinear_ellPairing h2) u v

/-- Characteristic-zero additive dilogarithm generator
$\ell i_2(x) = -\frac{t_1(x)^3}{2 t_0(x)^2 (1 - t_0(x))^2}$ for $x \in (R[t]/(t^m))^\flat$
($m \ne 0$, $2 \in R^\times$). -/
noncomputable def additiveDilogGen {m : ℕ} [NeZero m] (h2 : IsUnit (2 : R))
    (x : AdjoinRoot ((X : R[X]) ^ m))
    (hx : IsDilogUnit (AdjoinRoot ((X : R[X]) ^ m)) x) : R :=
  -((↑h2.unit⁻¹ : R) * (truncCoeff m 1 x) ^ 3 *
    (↑(AdjoinRoot.truncUnitZero m hx.isUnit.unit)⁻¹ : R) ^ 2 *
    (↑(AdjoinRoot.truncUnitZero m hx.isUnit_one_sub.unit)⁻¹ : R) ^ 2)

/-- Definitional unfolding of `PaperLib.Ring.additiveDilogGen`. -/
theorem additiveDilogGen_def {m : ℕ} [NeZero m] (h2 : IsUnit (2 : R))
    (x : AdjoinRoot ((X : R[X]) ^ m))
    (hx : IsDilogUnit (AdjoinRoot ((X : R[X]) ^ m)) x) :
    additiveDilogGen h2 x hx =
      -((↑h2.unit⁻¹ : R) * (truncCoeff m 1 x) ^ 3 *
        (↑(AdjoinRoot.truncUnitZero m hx.isUnit.unit)⁻¹ : R) ^ 2 *
        (↑(AdjoinRoot.truncUnitZero m hx.isUnit_one_sub.unit)⁻¹ : R) ^ 2) := by rfl

/-- For every $x \in (R[t]/(t^3))^\flat$ with $2 \in R^\times$, evaluating the logarithmic
exterior pairing on $(1 - x, x)$ yields $\ell i_2(x)$ independently of $t_2(x)$. -/
theorem ellPairing_one_sub_self_eq_additiveDilogGen (h2 : IsUnit (2 : R))
    (x : AdjoinRoot ((X : R[X]) ^ 3))
    (hx : IsDilogUnit (AdjoinRoot ((X : R[X]) ^ 3)) x) :
    ellPairing h2 hx.isUnit_one_sub.unit hx.isUnit.unit = additiveDilogGen h2 x hx := by
  rw [ellPairing_def, additiveDilogGen_def]
  simp only [AdjoinRoot.truncEll2_def, AdjoinRoot.truncEll1_def]
  set us := AdjoinRoot.truncUnitZero 3 hx.isUnit.unit
  set u1s := AdjoinRoot.truncUnitZero 3 hx.isUnit_one_sub.unit
  have hus : (us : R) * (↑us⁻¹ : R) = 1 := us.mul_inv
  have hu1s : (u1s : R) * (↑u1s⁻¹ : R) = 1 := u1s.mul_inv
  have hsum : (us : R) + (u1s : R) = 1 := by
    simp only [us, u1s, AdjoinRoot.coe_truncUnitZero, IsUnit.unit_spec]
    rw [← map_add, add_sub_cancel, truncCoeff_one]; simp
  have hc1 : truncCoeff 3 1 (hx.isUnit_one_sub.unit : AdjoinRoot ((X : R[X]) ^ 3)) =
      -truncCoeff 3 1 x := by
    rw [IsUnit.unit_spec, map_sub, truncCoeff_one]; simp
  have hc2 : truncCoeff 3 2 (hx.isUnit_one_sub.unit : AdjoinRoot ((X : R[X]) ^ 3)) =
      -truncCoeff 3 2 x := by
    rw [IsUnit.unit_spec, map_sub, truncCoeff_one]; simp
  have hx1 : truncCoeff 3 1 (hx.isUnit.unit : AdjoinRoot ((X : R[X]) ^ 3)) =
      truncCoeff 3 1 x := by rw [IsUnit.unit_spec]
  have hx2 : truncCoeff 3 2 (hx.isUnit.unit : AdjoinRoot ((X : R[X]) ^ 3)) =
      truncCoeff 3 2 x := by rw [IsUnit.unit_spec]
  rw [hc1, hc2, hx1, hx2]
  set si : R := (↑us⁻¹ : R); set ti : R := (↑u1s⁻¹ : R)
  set a : R := truncCoeff 3 1 x; set h : R := ↑h2.unit⁻¹
  linear_combination
    -(h * a ^ 3 * si ^ 2 * ti ^ 2) * hsum + (h * a ^ 3 * si * ti ^ 2) * hus +
      (h * a ^ 3 * si ^ 2 * ti) * hu1s

/-- Evaluating the lifted logarithmic wedge homomorphism $\bar{\ell} : \Lambda^2 R_3^\times \to+ R$
on $(1 - x) \wedge x$ for $x \in (R[t]/(t^3))^\flat$ yields $\ell i_2(x)$. -/
theorem ellWedgeHom_one_sub_self_eq_additiveDilogGen (h2 : IsUnit (2 : R))
    (x : AdjoinRoot ((X : R[X]) ^ 3))
    (hx : IsDilogUnit (AdjoinRoot ((X : R[X]) ^ 3)) x) :
    ellWedgeHom h2 (wedge2 hx.isUnit_one_sub.unit hx.isUnit.unit) =
      additiveDilogGen h2 x hx := by
  rw [ellWedgeHom_wedge2, ellPairing_one_sub_self_eq_additiveDilogGen]

/-- Explicit evaluation of $\ell i_2(s + c t)$ in $R[t]/(t^m)$ for $m > 1$ and $s \in R^\flat$. -/
theorem additiveDilogGen_truncFirstOrder {m : ℕ} [NeZero m] (hm : 1 < m) (h2 : IsUnit (2 : R))
    {s : R} (hs : IsDilogUnit R s) (c : R) :
    additiveDilogGen h2 (AdjoinRoot.truncFirstOrder m s c) (hs.truncFirstOrder c) =
      -((↑h2.unit⁻¹ : R) * c ^ 3 * (↑hs.isUnit.unit⁻¹ : R) ^ 2 *
        (↑hs.isUnit_one_sub.unit⁻¹ : R) ^ 2) := by
  rw [additiveDilogGen_def, AdjoinRoot.truncCoeff_one_truncFirstOrder hm,
    truncUnitZero_truncFirstOrder_isUnit hs, truncUnitZero_truncFirstOrder_isUnit_one_sub hs]

/-- Truncation invariance of $\ell i_2$: for $2 \le m \le n$, $\ell i_2$ is preserved along
`AdjoinRoot.truncQuot`. -/
theorem additiveDilogGen_truncQuot {m n : ℕ} [NeZero m] [NeZero n] (hm : 1 < m) (hmn : m ≤ n)
    (h2 : IsUnit (2 : R)) (x : AdjoinRoot ((X : R[X]) ^ n))
    (hx : IsDilogUnit (AdjoinRoot ((X : R[X]) ^ n)) x) :
    additiveDilogGen h2 (truncQuot hmn x)
      (hx.map (truncQuot hmn).toRingHom) =
      additiveDilogGen h2 x hx := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hu0 : AdjoinRoot.truncUnitZero m
      (hx.map (truncQuot hmn).toRingHom).isUnit.unit =
      AdjoinRoot.truncUnitZero n hx.isUnit.unit := by
    ext; simp [truncCoeff_truncQuot_of_lt hmn hm0]
  have hu1 : AdjoinRoot.truncUnitZero m
      (hx.map (truncQuot hmn).toRingHom).isUnit_one_sub.unit =
      AdjoinRoot.truncUnitZero n hx.isUnit_one_sub.unit := by
    ext; simp [truncCoeff_truncQuot_of_lt hmn hm0, hm0, Nat.pos_of_ne_zero (NeZero.ne n)]
  rw [additiveDilogGen_def, additiveDilogGen_def, hu0, hu1,
    truncCoeff_truncQuot_of_lt hmn hm]

private lemma truncCoeff_eq_zero_of_le {m i : ℕ} (hi : m ≤ i) (z : AdjoinRoot ((X : R[X]) ^ m)) :
    truncCoeff m i z = 0 := by
  induction z using AdjoinRoot.induction_on with | ih p => simp [show ¬ i < m by omega]

private lemma truncRescale_truncUnitZero_isUnit {m : ℕ} [NeZero m] {lam : R}
    {x : AdjoinRoot ((X : R[X]) ^ m)} (hx : IsDilogUnit (AdjoinRoot ((X : R[X]) ^ m)) x) :
    AdjoinRoot.truncUnitZero m
      (hx.map (AdjoinRoot.truncRescale m lam).toRingHom).isUnit.unit =
      AdjoinRoot.truncUnitZero m hx.isUnit.unit := by
  ext; simp [AdjoinRoot.truncCoeff_truncRescale (Nat.pos_of_ne_zero (NeZero.ne m))]

private lemma truncRescale_truncUnitZero_isUnit_one_sub {m : ℕ} [NeZero m] {lam : R}
    {x : AdjoinRoot ((X : R[X]) ^ m)} (hx : IsDilogUnit (AdjoinRoot ((X : R[X]) ^ m)) x) :
    AdjoinRoot.truncUnitZero m
      (hx.map (AdjoinRoot.truncRescale m lam).toRingHom).isUnit_one_sub.unit =
      AdjoinRoot.truncUnitZero m hx.isUnit_one_sub.unit := by
  ext; simp [AdjoinRoot.truncCoeff_truncRescale (Nat.pos_of_ne_zero (NeZero.ne m))]

/-- Under tangent rescaling $\rho_\lambda : R[t]/(t^m) \to R[t]/(t^m)$ ($m \ne 0$), the
characteristic-zero additive dilogarithm generator $\ell i_2$ scales homogeneously of weight
$3$. -/
theorem additiveDilogGen_truncRescale {m : ℕ} [NeZero m] (h2 : IsUnit (2 : R)) (lam : R)
    (x : AdjoinRoot ((X : R[X]) ^ m))
    (hx : IsDilogUnit (AdjoinRoot ((X : R[X]) ^ m)) x) :
    additiveDilogGen h2 (AdjoinRoot.truncRescale m lam x)
      (hx.map (AdjoinRoot.truncRescale m lam).toRingHom) =
      lam ^ 3 * additiveDilogGen h2 x hx := by
  by_cases hm : 1 < m
  · rw [additiveDilogGen_def, additiveDilogGen_def, truncRescale_truncUnitZero_isUnit hx,
      truncRescale_truncUnitZero_isUnit_one_sub hx, AdjoinRoot.truncCoeff_truncRescale hm]
    ring
  · have hm1 : m ≤ 1 := not_lt.mp hm
    rw [additiveDilogGen_def, additiveDilogGen_def,
      truncCoeff_eq_zero_of_le hm1, truncCoeff_eq_zero_of_le hm1]
    ring

/-- Kontsevich's $1\frac{1}{2}$-logarithm polynomial
$\pounds_1(X) = \sum_{k=1}^{p-1} k^{-1} X^k \in R[X]$ when $(p - 1)! \in R^\times$ (vanishing for
$p \le 1$). -/
noncomputable def kontsevichLogPoly (p : ℕ) (hfact : IsUnit (((p - 1).factorial : ℕ) : R)) :
    R[X] :=
  ∑ k ∈ Finset.Ico 1 p, Polynomial.monomial k (factorialInvNat hfact k)

/-- Definitional unfolding of `PaperLib.Ring.kontsevichLogPoly`. -/
theorem kontsevichLogPoly_def (p : ℕ) (hfact : IsUnit (((p - 1).factorial : ℕ) : R)) :
    kontsevichLogPoly p hfact =
      ∑ k ∈ Finset.Ico 1 p, Polynomial.monomial k (factorialInvNat hfact k) := by rfl

/-- Kontsevich's $1\frac{1}{2}$-logarithm function $\pounds_1 : R \to R$, $x \mapsto \pounds_1(x)$,
when $(p - 1)! \in R^\times$. -/
noncomputable def kontsevichLog (p : ℕ) (hfact : IsUnit (((p - 1).factorial : ℕ) : R)) (x : R) :
    R := (kontsevichLogPoly p hfact).eval x

/-- Definitional unfolding of `PaperLib.Ring.kontsevichLog`. -/
theorem kontsevichLog_def (p : ℕ) (hfact : IsUnit (((p - 1).factorial : ℕ) : R)) (x : R) :
    kontsevichLog p hfact x = (kontsevichLogPoly p hfact).eval x := by rfl

/-- Coefficient of $X^i$ in Kontsevich's polynomial $\pounds_1(X)$: equals $i^{-1}$ for
$1 \le i < p$ and $0$ otherwise. -/
@[simp, grind =] theorem coeff_kontsevichLogPoly {p i : ℕ}
    (hfact : IsUnit (((p - 1).factorial : ℕ) : R)) :
    (kontsevichLogPoly p hfact).coeff i =
      if 1 ≤ i ∧ i < p then factorialInvNat hfact i else 0 := by
  simp [kontsevichLogPoly_def, Finsupp.single_apply]

/-- Kontsevich's $1\frac{1}{2}$-logarithm vanishes at $0 \in R$. -/
@[simp, grind =] theorem kontsevichLog_zero (p : ℕ)
    (hfact : IsUnit (((p - 1).factorial : ℕ) : R)) : kontsevichLog p hfact 0 = 0 := by
  rw [kontsevichLog_def, ← Polynomial.coeff_zero_eq_eval_zero, coeff_kontsevichLogPoly]; simp

/-- Coefficient formula for the formal derivative of Kontsevich's polynomial $\pounds_1(X)$. -/
theorem coeff_derivative_kontsevichLogPoly {p : ℕ}
    (hfact : IsUnit (((p - 1).factorial : ℕ) : R)) (i : ℕ) :
    (Polynomial.derivative (kontsevichLogPoly p hfact)).coeff i =
      if i + 1 < p then 1 else 0 := by
  rw [Polynomial.coeff_derivative, coeff_kontsevichLogPoly]
  by_cases hi : i + 1 < p
  · have hcond : 1 ≤ i + 1 ∧ i + 1 < p := ⟨by omega, hi⟩
    rw [ite_eq_left hcond, ite_eq_left hi, ← Nat.cast_add_one,
      factorialInvNat_mul hfact (by omega) hi]
  · have hcond : ¬ (1 ≤ i + 1 ∧ i + 1 < p) := by omega
    rw [ite_eq_right hcond, ite_eq_right hi, zero_mul]

/-- The formal derivative of Kontsevich's polynomial $\pounds_1(X)$ equals
$\sum_{j=0}^{p-2} X^j \in R[X]$. -/
theorem derivative_kontsevichLogPoly {p : ℕ} (hfact : IsUnit (((p - 1).factorial : ℕ) : R)) :
    Polynomial.derivative (kontsevichLogPoly p hfact) =
      ∑ j ∈ Finset.range (p - 1), Polynomial.X ^ j := by
  ext i
  rw [coeff_derivative_kontsevichLogPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  by_cases hi : i + 1 < p
  · rw [ite_eq_left hi, ite_eq_left (by omega)]
  · rw [ite_eq_right hi, ite_eq_right (by omega)]

/-- Formal derivative telescoping identity for Kontsevich's polynomial ($p \ge 1$):
$(1 - X)\pounds_1'(X) = 1 - X^{p-1}$ in $R[X]$. -/
theorem one_sub_X_mul_derivative_kontsevichLogPoly {p : ℕ} (hp : 1 ≤ p)
    (hfact : IsUnit (((p - 1).factorial : ℕ) : R)) :
    (1 - Polynomial.X) * Polynomial.derivative (kontsevichLogPoly p hfact) =
      1 - Polynomial.X ^ (p - 1) := by
  have hderiv : Polynomial.derivative (kontsevichLogPoly p hfact) =
      ∑ k ∈ Finset.Ico 1 p, Polynomial.X ^ (k - 1) := by
    ext i
    rw [coeff_derivative_kontsevichLogPoly, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_X_pow]
    by_cases hi : i + 1 < p
    · rw [ite_eq_left hi, Finset.sum_eq_single (i + 1)]
      · simp
      · intro k hk hne; rw [Finset.mem_Ico] at hk; exact ite_eq_right (by omega)
      · intro hmem; exact absurd (Finset.mem_Ico.mpr ⟨by omega, hi⟩) hmem
    · rw [ite_eq_right hi]
      refine (Finset.sum_eq_zero fun k hk ↦ ?_).symm
      rw [Finset.mem_Ico] at hk; exact ite_eq_right (by omega)
  rw [hderiv, Finset.mul_sum]
  have htel : ∀ m, 1 ≤ m →
      ∑ k ∈ Finset.Ico 1 m, (1 - (Polynomial.X : R[X])) * Polynomial.X ^ (k - 1) =
        1 - Polynomial.X ^ (m - 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [Finset.sum_Ico_succ_top hn, ih, Nat.add_sub_cancel]
      have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
      calc 1 - (Polynomial.X : R[X]) ^ (n - 1) + (1 - Polynomial.X) * Polynomial.X ^ (n - 1)
          = 1 - Polynomial.X ^ (n - 1) * Polynomial.X := by ring
        _ = 1 - Polynomial.X ^ (n - 1 + 1) := by rw [pow_succ]
        _ = 1 - Polynomial.X ^ n := by rw [hn1]
  exact htel p hp

/-- When $(p : R) = 0$ and $(p - 1)! \in R^\times$, the factorial inverses satisfy
$(p - k)^{-1} = -k^{-1}$ in $R$ for $1 \le k < p$. -/
theorem factorialInvNat_sub_of_char_eq_zero {p k : ℕ}
    (hfact : IsUnit (((p - 1).factorial : ℕ) : R)) (hp0 : (p : R) = 0)
    (hk1 : 1 ≤ k) (hkp : k < p) :
    factorialInvNat hfact (p - k) = -factorialInvNat hfact k := by
  have h1 := factorialInvNat_mul hfact (by omega : 1 ≤ p - k) (by omega : p - k < p)
  have h2 := mul_factorialInvNat hfact hk1 hkp
  have hcast : ((p - k : ℕ) : R) = -(k : R) := by rw [Nat.cast_sub (le_of_lt hkp), hp0, zero_sub]
  rw [hcast] at h1
  calc factorialInvNat hfact (p - k)
      = factorialInvNat hfact (p - k) * ((k : R) * factorialInvNat hfact k) := by rw [h2, mul_one]
    _ = -(factorialInvNat hfact (p - k) * -(k : R)) * factorialInvNat hfact k := by ring
    _ = -1 * factorialInvNat hfact k := by rw [h1]
    _ = -factorialInvNat hfact k := by ring

/-- Inversion symmetry for Kontsevich's $1\frac{1}{2}$-logarithm: when $(p : R) = 0$,
$u^p \pounds_1(u^{-1}) = -\pounds_1(u)$ for all $u \in R^\times$. -/
theorem pow_mul_kontsevichLog_inv {p : ℕ} (hfact : IsUnit (((p - 1).factorial : ℕ) : R))
    (hp0 : (p : R) = 0) (u : Rˣ) :
    (u : R) ^ p * kontsevichLog p hfact (↑u⁻¹ : R) = -kontsevichLog p hfact (u : R) := by
  rw [kontsevichLog_def, kontsevichLog_def, kontsevichLogPoly_def]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_nbij (fun k ↦ p - k) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
  · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_coe, Finset.mem_Ico] at hk₁ hk₂; dsimp only at h; omega
  · intro j hj; rw [Finset.mem_coe, Finset.mem_Ico] at hj
    exact ⟨p - j, Finset.mem_coe.2 (Finset.mem_Ico.2 ⟨by omega, by omega⟩), by dsimp only; omega⟩
  · intro k hk; rw [Finset.mem_Ico] at hk
    have hpow : (u : R) ^ p * (↑u⁻¹ : R) ^ k = (u : R) ^ (p - k) := by
      have hsplit : p = (p - k) + k := by omega
      conv_lhs => rw [hsplit, pow_add]
      rw [mul_assoc, ← mul_pow, u.mul_inv, one_pow, mul_one]
    rw [factorialInvNat_sub_of_char_eq_zero hfact hp0 hk.1 hk.2]
    calc (u : R) ^ p * (factorialInvNat hfact k * (↑u⁻¹ : R) ^ k)
        = factorialInvNat hfact k * ((u : R) ^ p * (↑u⁻¹ : R) ^ k) := by ring
      _ = factorialInvNat hfact k * (u : R) ^ (p - k) := by rw [hpow]
      _ = -(-factorialInvNat hfact k * (u : R) ^ (p - k)) := by ring

/-- When $(p : R) = 0$ and $2 \in R^\times$, Kontsevich's $1\frac{1}{2}$-logarithm satisfies
$\pounds_1(1) = 0$. -/
theorem kontsevichLog_one_eq_zero {p : ℕ} (hfact : IsUnit (((p - 1).factorial : ℕ) : R))
    (hp0 : (p : R) = 0) (h2 : IsUnit (2 : R)) :
    kontsevichLog p hfact 1 = 0 := by
  have hinv := pow_mul_kontsevichLog_inv hfact hp0 (1 : Rˣ)
  simp only [Units.val_one, inv_one, one_pow, one_mul] at hinv
  have h2inv : (↑h2.unit⁻¹ : R) * (2 : R) = 1 := by
    have h := h2.unit.inv_mul; rwa [IsUnit.unit_spec] at h
  linear_combination (↑h2.unit⁻¹ : R) * hinv - kontsevichLog p hfact 1 * h2inv

/-- Characteristic-$p$ additive dilogarithm generator
$\ell i_2^{(p)}(x) = \frac{t_1(x)^p}{t_0(x)^p (1 - t_0(x))^p} \pounds_1(t_0(x))$ for
$x \in (R[t]/(t^m))^\flat$ ($m \ne 0$, $(p - 1)! \in R^\times$). -/
noncomputable def charPAdditiveDilogGen {m : ℕ} [NeZero m] (p : ℕ)
    (hfact : IsUnit (((p - 1).factorial : ℕ) : R))
    (x : AdjoinRoot ((X : R[X]) ^ m))
    (hx : IsDilogUnit (AdjoinRoot ((X : R[X]) ^ m)) x) : R :=
  (truncCoeff m 1 x) ^ p *
    (↑(AdjoinRoot.truncUnitZero m hx.isUnit.unit)⁻¹ : R) ^ p *
    (↑(AdjoinRoot.truncUnitZero m hx.isUnit_one_sub.unit)⁻¹ : R) ^ p *
    kontsevichLog p hfact (truncCoeff m 0 x)

/-- Definitional unfolding of `PaperLib.Ring.charPAdditiveDilogGen`. -/
theorem charPAdditiveDilogGen_def {m : ℕ} [NeZero m] (p : ℕ)
    (hfact : IsUnit (((p - 1).factorial : ℕ) : R))
    (x : AdjoinRoot ((X : R[X]) ^ m))
    (hx : IsDilogUnit (AdjoinRoot ((X : R[X]) ^ m)) x) :
    charPAdditiveDilogGen p hfact x hx =
      (truncCoeff m 1 x) ^ p *
        (↑(AdjoinRoot.truncUnitZero m hx.isUnit.unit)⁻¹ : R) ^ p *
        (↑(AdjoinRoot.truncUnitZero m hx.isUnit_one_sub.unit)⁻¹ : R) ^ p *
        kontsevichLog p hfact (truncCoeff m 0 x) := by rfl

/-- Under tangent rescaling $\rho_\lambda : R[t]/(t^m) \to R[t]/(t^m)$ ($m \ne 0$), the
characteristic-$p$ additive dilogarithm generator $\ell i_2^{(p)}$ ($p \ge 1$) scales
homogeneously of weight $p$. -/
theorem charPAdditiveDilogGen_truncRescale {m p : ℕ} [NeZero m] (hp : 1 ≤ p)
    (hfact : IsUnit (((p - 1).factorial : ℕ) : R)) (lam : R)
    (x : AdjoinRoot ((X : R[X]) ^ m))
    (hx : IsDilogUnit (AdjoinRoot ((X : R[X]) ^ m)) x) :
    charPAdditiveDilogGen p hfact (AdjoinRoot.truncRescale m lam x)
      (hx.map (AdjoinRoot.truncRescale m lam).toRingHom) =
      lam ^ p * charPAdditiveDilogGen p hfact x hx := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  by_cases hm : 1 < m
  · rw [charPAdditiveDilogGen_def, charPAdditiveDilogGen_def,
      AdjoinRoot.truncCoeff_truncRescale hm0, pow_zero, one_mul,
      AdjoinRoot.truncCoeff_truncRescale hm, pow_one,
      truncRescale_truncUnitZero_isUnit hx, truncRescale_truncUnitZero_isUnit_one_sub hx, mul_pow]
    ring
  · have hm1 : m ≤ 1 := not_lt.mp hm
    rw [charPAdditiveDilogGen_def, charPAdditiveDilogGen_def,
      truncCoeff_eq_zero_of_le hm1, truncCoeff_eq_zero_of_le hm1, zero_pow (Nat.ne_of_gt hp)]
    ring

end AdditiveDilogarithm

section TangentRegulator

variable {k : Type*} [Field k]

/-- Over a field $k$ with $2 \in k^\times$, the characteristic-zero additive dilogarithm generator
$\ell i_2(s + t)$ at $s + t \in (k[t]/(t^2))^\flat$ is non-zero for every $s \in k^\flat$. -/
theorem additiveDilogGen_ne_zero (h2 : IsUnit (2 : k)) (s : k) (hs : IsDilogUnit k s) :
    additiveDilogGen h2 (AdjoinRoot.truncFirstOrder 2 s 1) (hs.truncFirstOrder 1) ≠ 0 := by
  rw [additiveDilogGen_def, AdjoinRoot.truncCoeff_one_truncFirstOrder (by decide : 1 < 2),
    one_pow, mul_one, neg_ne_zero]
  exact mul_ne_zero (mul_ne_zero (Units.ne_zero _) (pow_ne_zero 2 (Units.ne_zero _)))
    (pow_ne_zero 2 (Units.ne_zero _))

/-- Over a field $k$ with $(p - 1)! \in k^\times$, the characteristic-$p$ additive dilogarithm
generator $\ell i_2^{(p)}(s + t)$ at $s + t \in (k[t]/(t^2))^\flat$ is non-zero whenever
$s \in k^\flat$ and $\pounds_1(s) \ne 0$. -/
theorem charPAdditiveDilogGen_ne_zero (p : ℕ)
    (hfact : IsUnit (((p - 1).factorial : ℕ) : k)) (s : k) (hs : IsDilogUnit k s)
    (hk : kontsevichLog p hfact s ≠ 0) :
    charPAdditiveDilogGen p hfact (AdjoinRoot.truncFirstOrder 2 s 1)
      (hs.truncFirstOrder 1) ≠ 0 := by
  rw [charPAdditiveDilogGen_def, AdjoinRoot.truncCoeff_zero_truncFirstOrder,
    AdjoinRoot.truncCoeff_one_truncFirstOrder (by decide : 1 < 2), one_pow, one_mul]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero p (Units.ne_zero _))
    (pow_ne_zero p (Units.ne_zero _))) hk

/-- Combined tangent regulator $k$-linear map $\Theta_p(s) : k \times k \toₗ[k] k \times k$ scaling
the components by $\ell i_2(s + t)$ and $\ell i_2^{(p)}(s + t)$ at $s \in k^\flat$. -/
noncomputable def dilogTangentMap (p : ℕ) (h2 : IsUnit (2 : k))
    (hfact : IsUnit (((p - 1).factorial : ℕ) : k)) (s : k) (hs : IsDilogUnit k s) :
    (k × k) →ₗ[k] (k × k) where
  toFun v :=
    (additiveDilogGen h2 (AdjoinRoot.truncFirstOrder 2 s 1) (hs.truncFirstOrder 1) * v.1,
     charPAdditiveDilogGen p hfact (AdjoinRoot.truncFirstOrder 2 s 1) (hs.truncFirstOrder 1) * v.2)
  map_add' u v := by ext <;> simp [mul_add]
  map_smul' r v := by ext <;> simp [mul_left_comm]

/-- Pointwise evaluation of `PaperLib.Ring.dilogTangentMap`. -/
@[simp, grind =] theorem dilogTangentMap_apply (p : ℕ) (h2 : IsUnit (2 : k))
    (hfact : IsUnit (((p - 1).factorial : ℕ) : k)) (s : k) (hs : IsDilogUnit k s) (v : k × k) :
    dilogTangentMap p h2 hfact s hs v =
      (additiveDilogGen h2 (AdjoinRoot.truncFirstOrder 2 s 1) (hs.truncFirstOrder 1) * v.1,
       charPAdditiveDilogGen p hfact (AdjoinRoot.truncFirstOrder 2 s 1)
        (hs.truncFirstOrder 1) * v.2) := by rfl

/-- Evaluating the combined tangent regulator map $\Theta_p(s)$ on $(a^3, b^p)$ yields the pair of
first-order additive dilogarithms $(\ell i_2(s + a t), \ell i_2^{(p)}(s + b t))$ in
$k[t]/(t^2)$. -/
theorem dilogTangentMap_pow_apply (p : ℕ) (h2 : IsUnit (2 : k))
    (hfact : IsUnit (((p - 1).factorial : ℕ) : k)) (s : k) (hs : IsDilogUnit k s) (a b : k) :
    dilogTangentMap p h2 hfact s hs (a ^ 3, b ^ p) =
      (additiveDilogGen h2 (AdjoinRoot.truncFirstOrder 2 s a) (hs.truncFirstOrder a),
       charPAdditiveDilogGen p hfact (AdjoinRoot.truncFirstOrder 2 s b)
        (hs.truncFirstOrder b)) := by
  ext
  · rw [dilogTangentMap_apply, additiveDilogGen_def, additiveDilogGen_def,
      truncUnitZero_truncFirstOrder_isUnit hs, truncUnitZero_truncFirstOrder_isUnit_one_sub hs,
      truncUnitZero_truncFirstOrder_isUnit hs, truncUnitZero_truncFirstOrder_isUnit_one_sub hs,
      AdjoinRoot.truncCoeff_one_truncFirstOrder (by decide : 1 < 2),
      AdjoinRoot.truncCoeff_one_truncFirstOrder (by decide : 1 < 2)]
    ring
  · rw [dilogTangentMap_apply, charPAdditiveDilogGen_def, charPAdditiveDilogGen_def,
      truncUnitZero_truncFirstOrder_isUnit hs, truncUnitZero_truncFirstOrder_isUnit_one_sub hs,
      truncUnitZero_truncFirstOrder_isUnit hs, truncUnitZero_truncFirstOrder_isUnit_one_sub hs,
      AdjoinRoot.truncCoeff_zero_truncFirstOrder,
      AdjoinRoot.truncCoeff_one_truncFirstOrder (by decide : 1 < 2),
      AdjoinRoot.truncCoeff_zero_truncFirstOrder,
      AdjoinRoot.truncCoeff_one_truncFirstOrder (by decide : 1 < 2)]
    ring

/-- Combined tangent regulator $k$-linear isomorphism
$\widetilde{\Theta}_p(s) : k \times k \simeqₗ[k] k \times k$ when $s \in k^\flat$ and
$\pounds_1(s) \ne 0$. -/
noncomputable def dilogTangentLinearEquiv (p : ℕ) (h2 : IsUnit (2 : k))
    (hfact : IsUnit (((p - 1).factorial : ℕ) : k)) (s : k) (hs : IsDilogUnit k s)
    (hk : kontsevichLog p hfact s ≠ 0) : (k × k) ≃ₗ[k] (k × k) where
  toLinearMap := dilogTangentMap p h2 hfact s hs
  invFun w :=
    ((additiveDilogGen h2 (AdjoinRoot.truncFirstOrder 2 s 1) (hs.truncFirstOrder 1))⁻¹ * w.1,
     (charPAdditiveDilogGen p hfact (AdjoinRoot.truncFirstOrder 2 s 1)
      (hs.truncFirstOrder 1))⁻¹ * w.2)
  left_inv v := by
    have hc0 := additiveDilogGen_ne_zero h2 s hs
    have hc1 := charPAdditiveDilogGen_ne_zero p hfact s hs hk
    ext <;> dsimp [dilogTangentMap]
    · rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
    · rw [← mul_assoc, inv_mul_cancel₀ hc1, one_mul]
  right_inv w := by
    have hc0 := additiveDilogGen_ne_zero h2 s hs
    have hc1 := charPAdditiveDilogGen_ne_zero p hfact s hs hk
    ext <;> dsimp [dilogTangentMap]
    · rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
    · rw [← mul_assoc, mul_inv_cancel₀ hc1, one_mul]

/-- Forward evaluation of `PaperLib.Ring.dilogTangentLinearEquiv` agrees with
`PaperLib.Ring.dilogTangentMap`. -/
@[simp, grind =] theorem dilogTangentLinearEquiv_apply (p : ℕ) (h2 : IsUnit (2 : k))
    (hfact : IsUnit (((p - 1).factorial : ℕ) : k)) (s : k) (hs : IsDilogUnit k s)
    (hk : kontsevichLog p hfact s ≠ 0) (v : k × k) :
    dilogTangentLinearEquiv p h2 hfact s hs hk v = dilogTangentMap p h2 hfact s hs v := by rfl

/-- Underlying linear map of `PaperLib.Ring.dilogTangentLinearEquiv` is
`PaperLib.Ring.dilogTangentMap`. -/
@[simp, grind =] theorem toLinearMap_dilogTangentLinearEquiv (p : ℕ) (h2 : IsUnit (2 : k))
    (hfact : IsUnit (((p - 1).factorial : ℕ) : k)) (s : k) (hs : IsDilogUnit k s)
    (hk : kontsevichLog p hfact s ≠ 0) :
    (dilogTangentLinearEquiv p h2 hfact s hs hk).toLinearMap =
      dilogTangentMap p h2 hfact s hs := by rfl

/-- Inverse evaluation of `PaperLib.Ring.dilogTangentLinearEquiv`. -/
@[simp, grind =] theorem dilogTangentLinearEquiv_symm_apply (p : ℕ) (h2 : IsUnit (2 : k))
    (hfact : IsUnit (((p - 1).factorial : ℕ) : k)) (s : k) (hs : IsDilogUnit k s)
    (hk : kontsevichLog p hfact s ≠ 0) (w : k × k) :
    (dilogTangentLinearEquiv p h2 hfact s hs hk).symm w =
      ((additiveDilogGen h2 (AdjoinRoot.truncFirstOrder 2 s 1) (hs.truncFirstOrder 1))⁻¹ * w.1,
       (charPAdditiveDilogGen p hfact (AdjoinRoot.truncFirstOrder 2 s 1)
        (hs.truncFirstOrder 1))⁻¹ * w.2) := by rfl

end TangentRegulator

section DilogWitnesses

/-- Witness that not every rational number belongs to $\mathbb{Q}^\flat$. -/
theorem exists_not_isDilogUnit_rat : ∃ x : ℚ, ¬ IsDilogUnit ℚ x := ⟨0, not_isDilogUnit_zero⟩

/-- Over $\mathbb{Q}$, $1 / 2$ is a dilogarithmic unit. -/
theorem isDilogUnit_half_rat : IsDilogUnit ℚ (1 / 2 : ℚ) := by
  rw [isDilogUnit_iff]; exact isUnit_iff_ne_zero.2 (by norm_num)

/-- Witness that $\mathbb{Q}^\flat$ is nonempty. -/
theorem exists_isDilogUnit_rat : ∃ x : ℚ, IsDilogUnit ℚ x := ⟨1 / 2, isDilogUnit_half_rat⟩

/-- Over $\mathbb{Q}$, the characteristic-zero additive dilogarithm generator
$\ell i_2(1 / 2 + t)$ in $\mathbb{Q}[t]/(t^2)$ evaluates to $-8$. -/
theorem additiveDilogGen_half_one_rat :
    additiveDilogGen (isUnit_iff_ne_zero.2 (by norm_num : (2 : ℚ) ≠ 0))
      (AdjoinRoot.truncFirstOrder 2 (1 / 2 : ℚ) 1)
      (isDilogUnit_half_rat.truncFirstOrder 1) = -8 := by
  rw [additiveDilogGen_truncFirstOrder (by decide : 1 < 2) _ isDilogUnit_half_rat]
  set h2 := isUnit_iff_ne_zero.2 (by norm_num : (2 : ℚ) ≠ 0)
  have h2i : (↑h2.unit⁻¹ : ℚ) = 1 / 2 := by
    have hm := h2.unit.mul_inv; rw [IsUnit.unit_spec] at hm; linear_combination (1 / 2 : ℚ) * hm
  have hsi : (↑isDilogUnit_half_rat.isUnit.unit⁻¹ : ℚ) = 2 := by
    have hm := isDilogUnit_half_rat.isUnit.unit.mul_inv
    rw [IsUnit.unit_spec] at hm; linear_combination (2 : ℚ) * hm
  have h1si : (↑isDilogUnit_half_rat.isUnit_one_sub.unit⁻¹ : ℚ) = 2 := by
    have hm := isDilogUnit_half_rat.isUnit_one_sub.unit.mul_inv
    rw [IsUnit.unit_spec] at hm; linear_combination (2 : ℚ) * hm
  rw [h2i, hsi, h1si]; norm_num

/-- Over $\mathbb{Q}$, the characteristic-zero additive dilogarithm generator
$\ell i_2(1 / 2 + t)$ in $\mathbb{Q}[t]/(t^3)$ evaluates to $-8$. -/
theorem additiveDilogGen_half_one_rat_three :
    additiveDilogGen (isUnit_iff_ne_zero.2 (by norm_num : (2 : ℚ) ≠ 0))
      (AdjoinRoot.truncFirstOrder 3 (1 / 2 : ℚ) 1)
      (isDilogUnit_half_rat.truncFirstOrder 1) = -8 := by
  rw [additiveDilogGen_truncFirstOrder (by decide : 1 < 3) _ isDilogUnit_half_rat,
    ← additiveDilogGen_half_one_rat,
    additiveDilogGen_truncFirstOrder (by decide : 1 < 2) _ isDilogUnit_half_rat]

/-- In $\mathbb{Z}/5\mathbb{Z}$, $(5 - 1)! = 24$ is a unit. -/
theorem isUnit_factorial_four_zmod5 : IsUnit (((5 - 1).factorial : ℕ) : ZMod 5) :=
  ⟨⟨24, 24, by decide, by decide⟩, rfl⟩

/-- In $\mathbb{Z}/5\mathbb{Z}$, $2$ is a dilogarithmic unit. -/
theorem isDilogUnit_two_zmod5 : IsDilogUnit (ZMod 5) (2 : ZMod 5) :=
  ⟨⟨-2, 2, by decide, by decide⟩, by decide⟩

/-- In $\mathbb{Z}/5\mathbb{Z}$, Kontsevich's $1\frac{1}{2}$-logarithm $\pounds_1(2)$ evaluates to
$4$. -/
theorem kontsevichLog_two_zmod5 :
    kontsevichLog 5 isUnit_factorial_four_zmod5 (2 : ZMod 5) = 4 := by
  rw [kontsevichLog_def, kontsevichLogPoly_def]
  let hf := isUnit_factorial_four_zmod5
  have h1 : factorialInvNat hf 1 = 1 := by
    simpa using mul_factorialInvNat hf (by decide : 1 ≤ 1) (by decide : 1 < 5)
  have h2 : factorialInvNat hf 2 = 3 := by
    have hm := mul_factorialInvNat hf (by decide : 1 ≤ 2) (by decide : 2 < 5)
    have h32 : (3 : ZMod 5) * (2 : ℕ) = 1 := by decide
    linear_combination (3 : ZMod 5) * hm - factorialInvNat hf 2 * h32
  have h3 : factorialInvNat hf 3 = 2 := by
    have hm := mul_factorialInvNat hf (by decide : 1 ≤ 3) (by decide : 3 < 5)
    have h23 : (2 : ZMod 5) * (3 : ℕ) = 1 := by decide
    linear_combination (2 : ZMod 5) * hm - factorialInvNat hf 3 * h23
  have h4 : factorialInvNat hf 4 = 4 := by
    have hm := mul_factorialInvNat hf (by decide : 1 ≤ 4) (by decide : 4 < 5)
    have h44 : (4 : ZMod 5) * (4 : ℕ) = 1 := by decide
    linear_combination (4 : ZMod 5) * hm - factorialInvNat hf 4 * h44
  have hIco : (Finset.Ico 1 5 : Finset ℕ) = {1, 2, 3, 4} := by decide
  rw [Polynomial.eval_finsetSum, hIco]
  simp only [Polynomial.eval_monomial, Finset.sum_insert, Finset.mem_insert,
    Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff, not_false_eq_true, or_self,
    Finset.sum_singleton, h1, h2, h3, h4]
  decide

/-- In $\mathbb{Z}/5\mathbb{Z}$, the characteristic-$5$ additive dilogarithm generator
$\ell i_2^{(5)}(2 + t)$ in $(\mathbb{Z}/5\mathbb{Z})[t]/(t^2)$ evaluates to $3$. -/
theorem charPAdditiveDilogGen_two_one_zmod5 :
    charPAdditiveDilogGen 5 isUnit_factorial_four_zmod5
      (AdjoinRoot.truncFirstOrder 2 (2 : ZMod 5) 1)
      (isDilogUnit_two_zmod5.truncFirstOrder 1) = 3 := by
  rw [charPAdditiveDilogGen_def, AdjoinRoot.truncCoeff_zero_truncFirstOrder,
    AdjoinRoot.truncCoeff_one_truncFirstOrder (by decide : 1 < 2),
    truncUnitZero_truncFirstOrder_isUnit isDilogUnit_two_zmod5,
    truncUnitZero_truncFirstOrder_isUnit_one_sub isDilogUnit_two_zmod5,
    kontsevichLog_two_zmod5]
  have hs : (↑isDilogUnit_two_zmod5.isUnit.unit⁻¹ : ZMod 5) = 3 := by
    have hm := isDilogUnit_two_zmod5.isUnit.unit.mul_inv
    rw [IsUnit.unit_spec] at hm
    have h32 : (3 : ZMod 5) * 2 = 1 := by decide
    linear_combination (3 : ZMod 5) * hm - (↑isDilogUnit_two_zmod5.isUnit.unit⁻¹ : ZMod 5) * h32
  have h1s : (↑isDilogUnit_two_zmod5.isUnit_one_sub.unit⁻¹ : ZMod 5) = 4 := by
    have hm := isDilogUnit_two_zmod5.isUnit_one_sub.unit.mul_inv
    rw [IsUnit.unit_spec] at hm
    have h4 : (4 : ZMod 5) * (1 - 2) = 1 := by decide
    linear_combination (4 : ZMod 5) * hm -
      (↑isDilogUnit_two_zmod5.isUnit_one_sub.unit⁻¹ : ZMod 5) * h4
  rw [hs, h1s]; decide

end DilogWitnesses

section PreBlochGroup

variable {R : Type*} [CommRing R]

/-- First five-term quotient $y / x \in R^\flat$ for $x, y \in R^\flat$ with
$x - y \in R^\times$. -/
noncomputable def fiveTermQuot1 (x y : BlochFlat R) (hxy : IsUnit (x.val - y.val)) : BlochFlat R :=
  BlochFlat.ofAddEqOne (unitOfBlochFlat y * (unitOfBlochFlat x)⁻¹)
    (hxy.unit * (unitOfBlochFlat x)⁻¹) <| by
    simp only [Units.val_mul, coe_unitOfBlochFlat, IsUnit.unit_spec]
    have hx := (unitOfBlochFlat x).mul_inv
    rw [coe_unitOfBlochFlat] at hx
    linear_combination hx

/-- Second five-term quotient $((1 - x) y) / (x (1 - y)) \in R^\flat$ for $x, y \in R^\flat$ with
$x - y \in R^\times$. -/
noncomputable def fiveTermQuot2 (x y : BlochFlat R) (hxy : IsUnit (x.val - y.val)) : BlochFlat R :=
  BlochFlat.ofAddEqOne
    (oneSubUnitOfBlochFlat x * unitOfBlochFlat y *
      (unitOfBlochFlat x * oneSubUnitOfBlochFlat y)⁻¹)
    (hxy.unit * (unitOfBlochFlat x * oneSubUnitOfBlochFlat y)⁻¹) <| by
    simp only [Units.val_mul, coe_unitOfBlochFlat, coe_oneSubUnitOfBlochFlat, IsUnit.unit_spec]
    have hxd := (unitOfBlochFlat x * oneSubUnitOfBlochFlat y).mul_inv
    simp only [Units.val_mul, coe_unitOfBlochFlat, coe_oneSubUnitOfBlochFlat] at hxd
    linear_combination hxd

/-- Third five-term quotient $(1 - x) / (1 - y) \in R^\flat$ for $x, y \in R^\flat$ with
$x - y \in R^\times$. -/
noncomputable def fiveTermQuot3 (x y : BlochFlat R) (hxy : IsUnit (x.val - y.val)) : BlochFlat R :=
  BlochFlat.ofAddEqOne (oneSubUnitOfBlochFlat x * (oneSubUnitOfBlochFlat y)⁻¹)
    (hxy.unit * (oneSubUnitOfBlochFlat y)⁻¹) <| by
    simp only [Units.val_mul, coe_oneSubUnitOfBlochFlat, IsUnit.unit_spec]
    have hy := (oneSubUnitOfBlochFlat y).mul_inv
    rw [coe_oneSubUnitOfBlochFlat] at hy
    linear_combination hy

/-- Underlying element of `PaperLib.Ring.fiveTermQuot1 x y hxy` in $R$ is $y x^{-1}$. -/
@[simp, grind =] theorem coe_fiveTermQuot1 (x y : BlochFlat R) (hxy : IsUnit (x.val - y.val)) :
    (fiveTermQuot1 x y hxy : R) = y.val * (↑(unitOfBlochFlat x)⁻¹ : R) := by
  simp [fiveTermQuot1]

/-- Underlying element of `PaperLib.Ring.fiveTermQuot2 x y hxy` in $R$ is
$(1 - x) y (x^{-1} (1 - y)^{-1})$. -/
@[simp, grind =] theorem coe_fiveTermQuot2 (x y : BlochFlat R) (hxy : IsUnit (x.val - y.val)) :
    (fiveTermQuot2 x y hxy : R) =
      (1 - x.val) * y.val *
        ((↑(unitOfBlochFlat x)⁻¹ : R) * (↑(oneSubUnitOfBlochFlat y)⁻¹ : R)) := by
  simp [fiveTermQuot2, mul_comm]

/-- Underlying element of `PaperLib.Ring.fiveTermQuot3 x y hxy` in $R$ is
$(1 - x)(1 - y)^{-1}$. -/
@[simp, grind =] theorem coe_fiveTermQuot3 (x y : BlochFlat R) (hxy : IsUnit (x.val - y.val)) :
    (fiveTermQuot3 x y hxy : R) = (1 - x.val) * (↑(oneSubUnitOfBlochFlat y)⁻¹ : R) := by
  simp [fiveTermQuot3]

/-- Relation connecting `PaperLib.Ring.fiveTermQuot2` to $(1 - x^{-1}) / (1 - y^{-1})$:
$q_2(x, y) (1 - y^{-1}) = 1 - x^{-1}$ in $R$. -/
theorem fiveTermQuot2_eq_one_sub_inv (x y : BlochFlat R) (hxy : IsUnit (x.val - y.val)) :
    (fiveTermQuot2 x y hxy : R) * (1 - (↑(unitOfBlochFlat y)⁻¹ : R)) =
      1 - (↑(unitOfBlochFlat x)⁻¹ : R) := by
  rw [coe_fiveTermQuot2]
  have hx := (unitOfBlochFlat x).mul_inv
  have hy := (unitOfBlochFlat y).mul_inv
  have h1y := (oneSubUnitOfBlochFlat y).mul_inv
  rw [coe_unitOfBlochFlat] at hx hy
  rw [coe_oneSubUnitOfBlochFlat] at h1y
  linear_combination
    hx - (1 - x.val) * (↑(unitOfBlochFlat x)⁻¹ : R) * (↑(oneSubUnitOfBlochFlat y)⁻¹ : R) * hy -
      (1 - x.val) * (↑(unitOfBlochFlat x)⁻¹ : R) * h1y

/-- Extracted unit of `PaperLib.Ring.fiveTermQuot1 x y hxy` is $y x^{-1}$. -/
@[simp, grind =] theorem unitOfBlochFlat_fiveTermQuot1 (x y : BlochFlat R)
    (hxy : IsUnit (x.val - y.val)) :
    unitOfBlochFlat (fiveTermQuot1 x y hxy) = unitOfBlochFlat y * (unitOfBlochFlat x)⁻¹ :=
  unitOfBlochFlat_ofAddEqOne _ _ _

/-- Extracted complementary unit of `PaperLib.Ring.fiveTermQuot1 x y hxy` is $(x - y) x^{-1}$. -/
@[simp, grind =] theorem oneSubUnitOfBlochFlat_fiveTermQuot1 (x y : BlochFlat R)
    (hxy : IsUnit (x.val - y.val)) :
    oneSubUnitOfBlochFlat (fiveTermQuot1 x y hxy) = hxy.unit * (unitOfBlochFlat x)⁻¹ :=
  oneSubUnitOfBlochFlat_ofAddEqOne _ _ _

/-- Extracted unit of `PaperLib.Ring.fiveTermQuot2 x y hxy` is
$(1 - x) y (x (1 - y))^{-1}$. -/
theorem unitOfBlochFlat_fiveTermQuot2 (x y : BlochFlat R) (hxy : IsUnit (x.val - y.val)) :
    unitOfBlochFlat (fiveTermQuot2 x y hxy) =
      oneSubUnitOfBlochFlat x * unitOfBlochFlat y *
        (unitOfBlochFlat x * oneSubUnitOfBlochFlat y)⁻¹ :=
  unitOfBlochFlat_ofAddEqOne _ _ _

/-- Extracted complementary unit of `PaperLib.Ring.fiveTermQuot2 x y hxy` is
$(x - y) (x (1 - y))^{-1}$. -/
theorem oneSubUnitOfBlochFlat_fiveTermQuot2 (x y : BlochFlat R) (hxy : IsUnit (x.val - y.val)) :
    oneSubUnitOfBlochFlat (fiveTermQuot2 x y hxy) =
      hxy.unit * (unitOfBlochFlat x * oneSubUnitOfBlochFlat y)⁻¹ :=
  oneSubUnitOfBlochFlat_ofAddEqOne _ _ _

/-- Extracted unit of `PaperLib.Ring.fiveTermQuot3 x y hxy` is $(1 - x)(1 - y)^{-1}$. -/
@[simp, grind =] theorem unitOfBlochFlat_fiveTermQuot3 (x y : BlochFlat R)
    (hxy : IsUnit (x.val - y.val)) :
    unitOfBlochFlat (fiveTermQuot3 x y hxy) =
      oneSubUnitOfBlochFlat x * (oneSubUnitOfBlochFlat y)⁻¹ :=
  unitOfBlochFlat_ofAddEqOne _ _ _

/-- Extracted complementary unit of `PaperLib.Ring.fiveTermQuot3 x y hxy` is
$(x - y)(1 - y)^{-1}$. -/
@[simp, grind =] theorem oneSubUnitOfBlochFlat_fiveTermQuot3 (x y : BlochFlat R)
    (hxy : IsUnit (x.val - y.val)) :
    oneSubUnitOfBlochFlat (fiveTermQuot3 x y hxy) = hxy.unit * (oneSubUnitOfBlochFlat y)⁻¹ :=
  oneSubUnitOfBlochFlat_ofAddEqOne _ _ _

/-- Five-term Abel–Spence relation element
$[x] - [y] + [y / x] - [((1 - x) y) / (x (1 - y))] + [(1 - x) / (1 - y)]$ in
$\mathbb{Z}[R^\flat]$. -/
noncomputable def fiveTermRel (x y : BlochFlat R) (hxy : IsUnit (x.val - y.val)) :
    FreeAddCommGroup (BlochFlat R) :=
  FreeAddCommGroup.of x - FreeAddCommGroup.of y + FreeAddCommGroup.of (fiveTermQuot1 x y hxy) -
    FreeAddCommGroup.of (fiveTermQuot2 x y hxy) + FreeAddCommGroup.of (fiveTermQuot3 x y hxy)

variable (R) in
/-- Subgroup of $\mathbb{Z}[R^\flat]$ generated by all five-term relations $r(x, y)$ with
$x, y \in R^\flat$ and $x - y \in R^\times$. -/
def preBlochRelSubgroup : AddSubgroup (FreeAddCommGroup (BlochFlat R)) :=
  AddSubgroup.closure
    { z | ∃ (x y : BlochFlat R) (hxy : IsUnit (x.val - y.val)), z = fiveTermRel x y hxy }

variable (R) in
/-- Weight-$2$ pre-Bloch group $B_2(R) = \mathbb{Z}[R^\flat] / \langle r(x, y) \rangle$ of a
commutative ring $R$. -/
def PreBlochGroup : Type _ :=
  FreeAddCommGroup (BlochFlat R) ⧸ preBlochRelSubgroup R
deriving AddCommGroup

/-- Canonical generator $[x] \in B_2(R)$ associated to a dilogarithmic unit $x \in R^\flat$. -/
def preBlochSym (x : BlochFlat R) : PreBlochGroup R :=
  QuotientAddGroup.mk (FreeAddCommGroup.of x)

/-- Five-term relation in the pre-Bloch group $B_2(R)$:
$[x] - [y] + [y / x] - [((1 - x) y) / (x (1 - y))] + [(1 - x) / (1 - y)] = 0$. -/
theorem preBlochSym_fiveTerm (x y : BlochFlat R) (hxy : IsUnit (x.val - y.val)) :
    preBlochSym x - preBlochSym y + preBlochSym (fiveTermQuot1 x y hxy) -
      preBlochSym (fiveTermQuot2 x y hxy) + preBlochSym (fiveTermQuot3 x y hxy) = 0 := by
  change QuotientAddGroup.mk (fiveTermRel x y hxy) = (0 : PreBlochGroup R)
  exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨x, y, hxy, rfl⟩)

/-- Universal additive homomorphism $B_2(R) \to+ M$ induced by a map $\varphi : R^\flat \to M$
annihilating every five-term relation. -/
def PreBlochGroup.lift {M : Type*} [AddCommGroup M] (φ : BlochFlat R → M)
    (hφ : ∀ (x y : BlochFlat R) (hxy : IsUnit (x.val - y.val)),
      φ x - φ y + φ (fiveTermQuot1 x y hxy) - φ (fiveTermQuot2 x y hxy) +
        φ (fiveTermQuot3 x y hxy) = 0) :
    PreBlochGroup R →+ M :=
  QuotientAddGroup.lift (preBlochRelSubgroup R) (FreeAddCommGroup.lift φ)
    ((AddSubgroup.closure_le _).2 (by
      rintro _ ⟨x, y, hxy, rfl⟩
      simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, fiveTermRel, map_add, map_sub,
        FreeAddCommGroup.lift_apply_of]
      exact hφ x y hxy))

/-- Evaluating `PaperLib.Ring.PreBlochGroup.lift φ hφ` on a generator $[x]$ yields `φ x`. -/
@[simp, grind =] theorem PreBlochGroup.lift_sym {M : Type*} [AddCommGroup M] (φ : BlochFlat R → M)
    (hφ : ∀ (x y : BlochFlat R) (hxy : IsUnit (x.val - y.val)),
      φ x - φ y + φ (fiveTermQuot1 x y hxy) - φ (fiveTermQuot2 x y hxy) +
        φ (fiveTermQuot3 x y hxy) = 0)
    (x : BlochFlat R) :
    PreBlochGroup.lift φ hφ (preBlochSym x) = φ x :=
  FreeAddCommGroup.lift_apply_of φ x

/-- Two additive homomorphisms out of $B_2(R)$ agree if and only if they agree on all generators
$[x]$ ($x \in R^\flat$). -/
@[ext] theorem PreBlochGroup.hom_ext {M : Type*} [AddCommGroup M] {f g : PreBlochGroup R →+ M}
    (h : ∀ x : BlochFlat R, f (preBlochSym x) = g (preBlochSym x)) : f = g := by
  apply QuotientAddGroup.addMonoidHom_ext
  ext x
  exact h x

/-- Uniqueness of the universal lift out of $B_2(R)$. -/
theorem PreBlochGroup.lift_unique {M : Type*} [AddCommGroup M] {φ : BlochFlat R → M}
    (hφ : ∀ (x y : BlochFlat R) (hxy : IsUnit (x.val - y.val)),
      φ x - φ y + φ (fiveTermQuot1 x y hxy) - φ (fiveTermQuot2 x y hxy) +
        φ (fiveTermQuot3 x y hxy) = 0)
    {f : PreBlochGroup R →+ M} (hf : ∀ x : BlochFlat R, f (preBlochSym x) = φ x) :
    f = PreBlochGroup.lift φ hφ := by
  ext x; rw [hf, PreBlochGroup.lift_sym]

variable (R) in
/-- Pre-differential $\tilde{\delta} : \mathbb{Z}[R^\flat] \to+ \Lambda^2 R^\times$ sending
$[x] \mapsto (1 - x) \wedge x$. -/
noncomputable def preBlochPreDiff : FreeAddCommGroup (BlochFlat R) →+ UnitWedge2 R :=
  FreeAddCommGroup.lift fun x : BlochFlat R ↦ wedge2 (oneSubUnitOfBlochFlat x) (unitOfBlochFlat x)

/-- The Bloch pre-differential $\tilde{\delta}$ vanishes on every five-term relation $r(x, y)$ in
$\mathbb{Z}[R^\flat]$. -/
theorem preBlochPreDiff_fiveTermRel (x y : BlochFlat R) (hxy : IsUnit (x.val - y.val)) :
    preBlochPreDiff R (fiveTermRel x y hxy) = 0 := by
  simp only [preBlochPreDiff, fiveTermRel, map_add, map_sub, FreeAddCommGroup.lift_apply_of,
    unitOfBlochFlat_fiveTermQuot1, oneSubUnitOfBlochFlat_fiveTermQuot1,
    unitOfBlochFlat_fiveTermQuot2, oneSubUnitOfBlochFlat_fiveTermQuot2,
    unitOfBlochFlat_fiveTermQuot3, oneSubUnitOfBlochFlat_fiveTermQuot3]
  set a := unitOfBlochFlat x
  set b := oneSubUnitOfBlochFlat x
  set c := unitOfBlochFlat y
  set d := oneSubUnitOfBlochFlat y
  set e := hxy.unit
  have h1 : wedge2 (e * a⁻¹) (c * a⁻¹) = wedge2 e c - wedge2 e a - wedge2 a c := by
    simp only [wedge2_mul_left, wedge2_mul_right, wedge2_inv_left, wedge2_inv_right,
      wedge2_self]
    abel
  have h2 : wedge2 (e * (a * d)⁻¹) (b * c * (a * d)⁻¹) =
      wedge2 e b + wedge2 e c - wedge2 e a - wedge2 e d -
        wedge2 a b - wedge2 a c - wedge2 d b - wedge2 d c := by
    simp only [wedge2_mul_left, wedge2_mul_right, wedge2_inv_left, wedge2_inv_right,
      wedge2_self]
    rw [wedge2_swap d a]
    abel
  have h3 : wedge2 (e * d⁻¹) (b * d⁻¹) = wedge2 e b - wedge2 e d - wedge2 d b := by
    simp only [wedge2_mul_left, wedge2_mul_right, wedge2_inv_left, wedge2_inv_right,
      wedge2_self]
    abel
  rw [h1, h2, h3, wedge2_swap b a]
  abel

variable (R) in
/-- The Bloch differential $\delta : B_2(R) \to+ \Lambda^2 R^\times$ descending from
$[x] \mapsto (1 - x) \wedge x$. -/
noncomputable def blochDiff : PreBlochGroup R →+ UnitWedge2 R :=
  PreBlochGroup.lift (fun x : BlochFlat R ↦ wedge2 (oneSubUnitOfBlochFlat x) (unitOfBlochFlat x))
    fun x y hxy ↦ by
      simpa [preBlochPreDiff, fiveTermRel, FreeAddCommGroup.lift_apply_of] using
        preBlochPreDiff_fiveTermRel x y hxy

/-- Evaluation of the Bloch differential on a generator $[x] \in B_2(R)$ yields
$(1 - x) \wedge x \in \Lambda^2 R^\times$. -/
@[simp, grind =] theorem blochDiff_preBlochSym (x : BlochFlat R) :
    blochDiff R (preBlochSym x) = wedge2 (oneSubUnitOfBlochFlat x) (unitOfBlochFlat x) :=
  PreBlochGroup.lift_sym _ _ x

/-- Ring homomorphisms preserve the first five-term quotient. -/
theorem BlochFlat.map_fiveTermQuot1 {S : Type*} [CommRing S] (f : R →+* S)
    (x y : BlochFlat R) (hxy : IsUnit (x.val - y.val)) :
    BlochFlat.map f (fiveTermQuot1 x y hxy) =
      fiveTermQuot1 (BlochFlat.map f x) (BlochFlat.map f y)
        (by simpa [map_sub] using hxy.map f) := by
  ext
  simp [map_mul, ← map_inv]

/-- Ring homomorphisms preserve the second five-term quotient. -/
theorem BlochFlat.map_fiveTermQuot2 {S : Type*} [CommRing S] (f : R →+* S)
    (x y : BlochFlat R) (hxy : IsUnit (x.val - y.val)) :
    BlochFlat.map f (fiveTermQuot2 x y hxy) =
      fiveTermQuot2 (BlochFlat.map f x) (BlochFlat.map f y)
        (by simpa [map_sub] using hxy.map f) := by
  ext
  simp [map_mul, map_sub, ← map_inv]

/-- Ring homomorphisms preserve the third five-term quotient. -/
theorem BlochFlat.map_fiveTermQuot3 {S : Type*} [CommRing S] (f : R →+* S)
    (x y : BlochFlat R) (hxy : IsUnit (x.val - y.val)) :
    BlochFlat.map f (fiveTermQuot3 x y hxy) =
      fiveTermQuot3 (BlochFlat.map f x) (BlochFlat.map f y)
        (by simpa [map_sub] using hxy.map f) := by
  ext
  simp [map_mul, map_sub, ← map_inv]

/-- Functorial pushforward $B_2(f) : B_2(R) \to+ B_2(S)$ along a ring homomorphism
$f : R \to+* S$. -/
def PreBlochGroup.map {S : Type*} [CommRing S] (f : R →+* S) :
    PreBlochGroup R →+ PreBlochGroup S :=
  PreBlochGroup.lift (fun x ↦ preBlochSym (BlochFlat.map f x)) fun x y hxy ↦ by
    rw [BlochFlat.map_fiveTermQuot1, BlochFlat.map_fiveTermQuot2, BlochFlat.map_fiveTermQuot3]
    exact preBlochSym_fiveTerm (BlochFlat.map f x) (BlochFlat.map f y)
      (by simpa [map_sub] using hxy.map f)

/-- Pushforward of a pre-Bloch generator $[x]$ along $f : R \to+* S$ is $[f(x)]$. -/
@[simp, grind =] theorem PreBlochGroup.map_preBlochSym {S : Type*} [CommRing S] (f : R →+* S)
    (x : BlochFlat R) :
    PreBlochGroup.map f (preBlochSym x) = preBlochSym (BlochFlat.map f x) :=
  PreBlochGroup.lift_sym _ _ x

/-- Functoriality of $B_2$ on the identity ring homomorphism. -/
@[simp, grind =] theorem PreBlochGroup.map_id :
    PreBlochGroup.map (RingHom.id R) = AddMonoidHom.id (PreBlochGroup R) := by
  ext x; simp

/-- Functoriality of $B_2$ on compositions of ring homomorphisms. -/
@[simp, grind =] theorem PreBlochGroup.map_comp {S T : Type*} [CommRing S] [CommRing T]
    (g : S →+* T) (f : R →+* S) :
    PreBlochGroup.map (g.comp f) = (PreBlochGroup.map g).comp (PreBlochGroup.map f) := by
  ext x; simp

/-- Naturality of the Bloch differential $\delta : B_2(-) \to+ \Lambda^2 (-)^\times$ with respect
to ring homomorphisms $f : R \to+* S$. -/
theorem blochDiff_comp_map {S : Type*} [CommRing S] (f : R →+* S) :
    (blochDiff S).comp (PreBlochGroup.map f) = (mapWedge2 f).comp (blochDiff R) := by
  ext x; simp [mapWedge2_wedge2]

variable (R) in
/-- Infinitesimal regulator homomorphism $\bar{\ell} \circ \delta : B_2(R[t]/(t^3)) \to+ R$
when $2 \in R^\times$. -/
noncomputable def infinitesimalRegulator (h2 : IsUnit (2 : R)) :
    PreBlochGroup (AdjoinRoot ((X : R[X]) ^ 3)) →+ R :=
  (ellWedgeHom h2).comp (blochDiff _)

/-- Evaluating the infinitesimal regulator on a generator $[x] \in B_2(R[t]/(t^3))$ yields the
characteristic-zero additive dilogarithm $\ell i_2(x)$. -/
@[simp, grind =] theorem infinitesimalRegulator_preBlochSym (h2 : IsUnit (2 : R))
    (x : BlochFlat (AdjoinRoot ((X : R[X]) ^ 3))) :
    infinitesimalRegulator R h2 (preBlochSym x) = additiveDilogGen h2 x.val x.property := by
  simp only [infinitesimalRegulator, AddMonoidHom.comp_apply, blochDiff_preBlochSym,
    unitOfBlochFlat_def, oneSubUnitOfBlochFlat_def]
  exact ellWedgeHom_one_sub_self_eq_additiveDilogGen h2 x.val x.property

/-- Over $\mathbb{Q}$, the infinitesimal regulator on $[1 / 2 + t] \in B_2(\mathbb{Q}[t]/(t^3))$
evaluates to $-8$. -/
theorem infinitesimalRegulator_half_one_rat :
    infinitesimalRegulator ℚ (isUnit_iff_ne_zero.2 (by norm_num : (2 : ℚ) ≠ 0))
      (preBlochSym ⟨AdjoinRoot.truncFirstOrder 3 (1 / 2 : ℚ) 1,
        isDilogUnit_half_rat.truncFirstOrder 1⟩) = -8 := by
  rw [infinitesimalRegulator_preBlochSym]
  exact additiveDilogGen_half_one_rat_three

/-- Over $\mathbb{Q}$, the Bloch differential of $[1 / 2 + t] \in B_2(\mathbb{Q}[t]/(t^3))$ is
non-zero in $\Lambda^2 (\mathbb{Q}[t]/(t^3))^\times$. -/
theorem blochDiff_half_one_rat_ne_zero :
    blochDiff (AdjoinRoot ((X : ℚ[X]) ^ 3))
      (preBlochSym ⟨AdjoinRoot.truncFirstOrder 3 (1 / 2 : ℚ) 1,
        isDilogUnit_half_rat.truncFirstOrder 1⟩) ≠ 0 := by
  intro h0
  have hval := infinitesimalRegulator_half_one_rat
  rw [infinitesimalRegulator, AddMonoidHom.comp_apply, h0, map_zero] at hval
  norm_num at hval

/-- Over $\mathbb{Q}$, the pre-Bloch generator $[1 / 2 + t]$ is non-zero in
$B_2(\mathbb{Q}[t]/(t^3))$. -/
theorem preBlochSym_half_one_rat_ne_zero :
    preBlochSym ⟨AdjoinRoot.truncFirstOrder 3 (1 / 2 : ℚ) 1,
      isDilogUnit_half_rat.truncFirstOrder 1⟩ ≠ 0 := by
  intro h0
  apply blochDiff_half_one_rat_ne_zero
  rw [h0, map_zero]

/-- The weight-$2$ pre-Bloch group $B_2(\mathbb{Q}[t]/(t^3))$ is nontrivial. -/
theorem nontrivial_preBlochGroup_rat_trunc3 :
    Nontrivial (PreBlochGroup (AdjoinRoot ((X : ℚ[X]) ^ 3))) :=
  ⟨⟨_, 0, preBlochSym_half_one_rat_ne_zero⟩⟩

end PreBlochGroup

end Ring

end PaperLib
