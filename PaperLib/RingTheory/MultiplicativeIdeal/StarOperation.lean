module

public import Mathlib.RingTheory.FractionalIdeal.Inverse

import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.RingTheory.FractionalIdeal.Basic

/-!
# Star Operations, Divisorial Closure, and Star-Invertibility on Fractional Ideals

Let $R$ be an integral domain with fraction field $K$. This module develops duals, divisorial ($v$-)
closure, bundled Krull–Gilmer star operations, finitary companions and the $t$-operation, and
star-invertibility on `FractionalIdeal R⁰ K`, together with divisoriality of coprime two-generated
ideals over unique factorization domains and concrete $\mathbb{Z}[X]$ separation witnesses:

1. **Duals, divisorial ($v$-) closure, and divisorial ideals**: nonvanishing of $I^{-1}$ for
   $I \ne 0$, inflation $I \le (I^{-1})^{-1}$, monotonicity of $I \mapsto (I^{-1})^{-1}$,
   stabilization $((I^{-1})^{-1})^{-1} = I^{-1}$, principal-scaling inversion
   $((x) I)^{-1} = (x^{-1}) I^{-1}$, `FractionalIdeal.vClosure`, the principal-overideal
   intersection formula for $I_v$, and `FractionalIdeal.IsDivisorial`.
2. **Bundled star operations, star calculus, and finitary ($t$-) closure**:
   `FractionalIdeal.StarOperation R K` extending `ClosureOperator (FractionalIdeal R⁰ K)`, its
   bounded order between `FractionalIdeal.dStarOperation` ($\bot$) and
   `FractionalIdeal.vStarOperation` ($\top$), multiplicative/additive/colon/dual star identities,
   the finitary companion `FractionalIdeal.StarOperation.finitary`, finitariness over Noetherian
   domains, and `FractionalIdeal.tStarOperation` with `FractionalIdeal.IsTClosed`.
3. **Star-invertibility, UFD coprime closure, and $\mathbb{Z}[X]$ witnesses**:
   `FractionalIdeal.StarOperation.IsStarInvertible`, finite-generation descent for finitary star
   operations, triviality of $(a, b)^{-1}$ for relatively prime elements in a UFD, and $(2, X)$ in
   $\mathbb{Z}[X]$ separating $\bot = d$ from $t$ and invertibility from $t$-invertibility.

## Main declarations

- `FractionalIdeal.vClosure`, `FractionalIdeal.IsDivisorial`,
  `FractionalIdeal.mem_vClosure_iff_forall_le_spanSingleton`: divisorial closure and ideals.
- `FractionalIdeal.StarOperation`, `FractionalIdeal.dStarOperation`,
  `FractionalIdeal.vStarOperation`, `FractionalIdeal.StarOperation.finitary`,
  `FractionalIdeal.StarOperation.IsFinitary`, `FractionalIdeal.tStarOperation`,
  `FractionalIdeal.IsTClosed`: bundled star operations, finitary companions, and the $t$-operation.
- `FractionalIdeal.StarOperation.IsStarInvertible`, `FractionalIdeal.coeIdeal_span_pair_inv_eq_one`,
  `FractionalIdeal.intPolyTwoXIdeal`, `FractionalIdeal.intPolyTwoX`,
  `FractionalIdeal.instNontrivialStarOperationIntPoly`: star-invertibility, UFD coprime closure,
  and $\mathbb{Z}[X]$ separation witnesses.
-/

public section

open scoped nonZeroDivisors Pointwise

namespace FractionalIdeal

section VClosure

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- The dual $I^{-1} = (R :_K I)$ of any nonzero fractional ideal $I$ is nonzero. -/
theorem inv_ne_zero {I : FractionalIdeal R⁰ K} (hI : I ≠ 0) : I⁻¹ ≠ 0 := by
  have hden : algebraMap R K (I.den : R) ∈ I⁻¹ := den_mem_inv hI
  intro h0
  rw [h0, mem_zero_iff] at hden
  exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors I.den.property hden

/-- The dual $I^{-1}$ of a fractional ideal $I$ equals $0$ if and only if $I = 0$. -/
@[simp, grind =] theorem inv_eq_zero_iff {I : FractionalIdeal R⁰ K} : I⁻¹ = 0 ↔ I = 0 :=
  ⟨fun h ↦ by_contra fun hI ↦ inv_ne_zero hI h, fun h ↦ by rw [h, inv_zero' K]⟩

private lemma zero_div_eq_zero (I : FractionalIdeal R⁰ K) : 0 / I = 0 := by
  by_cases hI : I = 0
  · rw [hI, div_zero]
  · refine le_zero_iff.mp fun x hx ↦ ?_
    obtain ⟨a, ha0, haI⟩ := exists_ne_zero_mem_isInteger hI
    have hmul : x * algebraMap R K a ∈ (0 : FractionalIdeal R⁰ K) :=
      (mem_div_iff_of_ne_zero hI).mp hx _ haI
    rw [mem_zero_iff, mul_eq_zero] at hmul
    have haK : algebraMap R K a ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_iff_ne_zero.mpr ha0)
    exact (mem_zero_iff R⁰).mpr (hmul.resolve_right haK)

private lemma div_div_eq_div_mul (I J L : FractionalIdeal R⁰ K) : (I / J) / L = I / (J * L) := by
  by_cases hJ : J = 0
  · rw [hJ, div_zero, zero_mul, div_zero, zero_div_eq_zero]
  by_cases hL : L = 0
  · rw [hL, div_zero, mul_zero, div_zero]
  have hJL : J * L ≠ 0 := mul_ne_zero hJ hL
  refine le_antisymm ?_ ?_
  · rw [le_div_iff_mul_le hJL, mul_comm J L, ← mul_assoc, ← le_div_iff_mul_le hJ,
      ← le_div_iff_mul_le hL]
  · rw [le_div_iff_mul_le hL, le_div_iff_mul_le hJ, mul_assoc, mul_comm L J,
      ← le_div_iff_mul_le hJL]

/-- Every fractional ideal $I$ is contained in its double dual $(I^{-1})^{-1}$. -/
theorem le_inv_inv (I : FractionalIdeal R⁰ K) : I ≤ (I⁻¹)⁻¹ := by
  by_cases hI : I = 0
  · rw [hI]; exact zero_le _
  · intro x hx
    rw [mem_inv_iff (inv_ne_zero hI)]
    exact fun y hy ↦ mul_comm x y ▸ (mem_inv_iff hI).mp hy x hx

/-- Double dualization $I \mapsto (I^{-1})^{-1}$ is monotone on fractional ideals. -/
theorem inv_inv_mono : Monotone (fun I : FractionalIdeal R⁰ K ↦ (I⁻¹)⁻¹) := by
  intro I J hIJ
  change (I⁻¹)⁻¹ ≤ (J⁻¹)⁻¹
  by_cases hI : I = 0
  · rw [hI, inv_zero' K, inv_zero' K]; exact zero_le _
  · have hJ : J ≠ 0 := fun h0 ↦ hI (le_zero_iff.mp (h0 ▸ hIJ))
    exact inv_anti_mono (inv_ne_zero hJ) (inv_anti_mono hI hIJ)

/-- Triple dualization stabilizes at the single dual: $((I^{-1})^{-1})^{-1} = I^{-1}$. -/
@[simp, grind =] theorem inv_inv_inv (I : FractionalIdeal R⁰ K) : ((I⁻¹)⁻¹)⁻¹ = I⁻¹ := by
  by_cases hI : I = 0
  · rw [hI, inv_zero' K, inv_zero' K, inv_zero' K]
  · exact le_antisymm
      (inv_anti_mono hI (le_inv_inv I)) (le_inv_inv I⁻¹)

/-- Dualization distributes over principal scaling: $((x) I)^{-1} = (x^{-1}) I^{-1}$. -/
theorem spanSingleton_mul_inv_distrib (x : K) (I : FractionalIdeal R⁰ K) :
    (spanSingleton R⁰ x * I)⁻¹ = spanSingleton R⁰ x⁻¹ * I⁻¹ := by
  rw [inv_eq, mul_comm, ← div_div_eq_div_mul, ← inv_eq, div_spanSingleton]

variable (R K) in
/-- The divisorial ($v$-) closure operator on `FractionalIdeal R⁰ K`, sending $I$ to
$I_v = (I^{-1})^{-1}$. -/
@[expose] noncomputable def vClosure : ClosureOperator (FractionalIdeal R⁰ K) :=
  ClosureOperator.mk' (fun I ↦ (I⁻¹)⁻¹) inv_inv_mono le_inv_inv fun I ↦ by rw [inv_inv_inv]

variable (R K) in
/-- Function-level unfolding of `FractionalIdeal.vClosure` as $I \mapsto (I^{-1})^{-1}$. -/
theorem vClosure_def :
    (vClosure R K : FractionalIdeal R⁰ K → FractionalIdeal R⁰ K) = fun I ↦ (I⁻¹)⁻¹ := by rfl

/-- Applying `FractionalIdeal.vClosure` evaluates to the double dual $(I^{-1})^{-1}$. -/
@[simp, grind =] theorem vClosure_apply (I : FractionalIdeal R⁰ K) : vClosure R K I = (I⁻¹)⁻¹ := by
  rfl

/-- The $v$-closure of the zero fractional ideal is $0$. -/
@[grind =] theorem vClosure_zero : vClosure R K 0 = 0 := by
  rw [vClosure_apply, inv_zero' K, inv_zero' K]

/-- The $v$-closure of the unit fractional ideal $1$ is $1$. -/
@[grind =] theorem vClosure_one : vClosure R K 1 = 1 := by simp

/-- Every principal fractional ideal $(x)$ is fixed by $v$-closure. -/
@[grind =] theorem vClosure_spanSingleton (x : K) :
    vClosure R K (spanSingleton R⁰ x) = spanSingleton R⁰ x := by simp [spanSingleton_inv]

/-- Principal scaling commutes with $v$-closure: $((x) I)_v = (x) I_v$. -/
theorem vClosure_spanSingleton_mul (x : K) (I : FractionalIdeal R⁰ K) :
    vClosure R K (spanSingleton R⁰ x * I) = spanSingleton R⁰ x * vClosure R K I := by
  rw [vClosure_apply, spanSingleton_mul_inv_distrib, spanSingleton_mul_inv_distrib, inv_inv,
    vClosure_apply]

/-- Every dual fractional ideal $I^{-1}$ is fixed by $v$-closure. -/
@[grind =] theorem vClosure_inv (I : FractionalIdeal R⁰ K) : vClosure R K I⁻¹ = I⁻¹ := by simp

/-- Dualizing the $v$-closure of $I$ recovers $I^{-1}$. -/
@[grind =] theorem inv_vClosure (I : FractionalIdeal R⁰ K) : (vClosure R K I)⁻¹ = I⁻¹ := by simp

/-- **Principal-overideal intersection formula**: for $I \ne 0$, an element $x \in K$ belongs to
$I_v = (I^{-1})^{-1}$ if and only if $x$ belongs to every principal overideal $(c) \ge I$. -/
theorem mem_vClosure_iff_forall_le_spanSingleton {I : FractionalIdeal R⁰ K} (hI : I ≠ 0) {x : K} :
    x ∈ vClosure R K I ↔ ∀ c : K, I ≤ spanSingleton R⁰ c → x ∈ spanSingleton R⁰ c := by
  rw [vClosure_apply, mem_inv_iff (inv_ne_zero hI)]
  constructor
  · intro hx c hc
    have hc0 : c ≠ 0 := by rintro rfl; rw [map_zero, le_zero_iff] at hc; exact hI hc
    have hcinv : c⁻¹ ∈ I⁻¹ := by
      rw [mem_inv_iff hI]; intro z hz
      obtain ⟨r, rfl⟩ := (mem_spanSingleton R⁰).mp (hc hz)
      rw [Algebra.smul_def, mul_left_comm, inv_mul_cancel₀ hc0, mul_one]; exact coe_mem_one R⁰ r
    obtain ⟨r, hr⟩ := (mem_one_iff R⁰).mp (hx c⁻¹ hcinv)
    exact (mem_spanSingleton R⁰).mpr
      ⟨r, by rw [Algebra.smul_def, hr, mul_assoc, inv_mul_cancel₀ hc0, mul_one]⟩
  · intro hx y hy
    by_cases hy0 : y = 0
    · rw [hy0, mul_zero]; exact zero_mem _
    · have hle : I ≤ spanSingleton R⁰ y⁻¹ := fun z hz ↦ by
        obtain ⟨r, hr⟩ := (mem_one_iff R⁰).mp ((mem_inv_iff hI).mp hy z hz)
        exact (mem_spanSingleton R⁰).mpr
          ⟨r, by rw [Algebra.smul_def, hr, mul_comm y z, mul_assoc, mul_inv_cancel₀ hy0, mul_one]⟩
      obtain ⟨r, hr⟩ := (mem_spanSingleton R⁰).mp (hx y⁻¹ hle)
      rw [← hr, Algebra.smul_def, mul_assoc, inv_mul_cancel₀ hy0, mul_one]; exact coe_mem_one R⁰ r

/-- A fractional ideal $I$ is *divisorial* (or $v$-closed) if $(I^{-1})^{-1} = I$. -/
def IsDivisorial (I : FractionalIdeal R⁰ K) : Prop := (I⁻¹)⁻¹ = I

/-- Unfolding characterization of `FractionalIdeal.IsDivisorial`. -/
theorem isDivisorial_def (I : FractionalIdeal R⁰ K) : IsDivisorial I ↔ (I⁻¹)⁻¹ = I := Iff.rfl

/-- Simp characterization of `FractionalIdeal.IsDivisorial` as $(I^{-1})^{-1} = I$. -/
@[simp, grind =] theorem isDivisorial_iff {I : FractionalIdeal R⁰ K} :
    IsDivisorial I ↔ (I⁻¹)⁻¹ = I := Iff.rfl

/-- Characterization of `FractionalIdeal.IsDivisorial` via `vClosure R K I = I`. -/
theorem isDivisorial_iff_vClosure_eq {I : FractionalIdeal R⁰ K} :
    IsDivisorial I ↔ vClosure R K I = I := by simp [isDivisorial_iff]

/-- The zero fractional ideal is divisorial. -/
theorem isDivisorial_zero : IsDivisorial (0 : FractionalIdeal R⁰ K) := by
  rw [isDivisorial_iff, inv_zero' K, inv_zero' K]

/-- The unit fractional ideal $1$ is divisorial. -/
theorem isDivisorial_one : IsDivisorial (1 : FractionalIdeal R⁰ K) := by simp

/-- Every dual fractional ideal $I^{-1}$ is divisorial. -/
theorem isDivisorial_inv (I : FractionalIdeal R⁰ K) : IsDivisorial I⁻¹ := by simp

private lemma inv_inv_mul_le (I J : FractionalIdeal R⁰ K) : (I⁻¹)⁻¹ * J ≤ ((I * J)⁻¹)⁻¹ := by
  by_cases hI : I = 0
  · rw [hI, inv_zero' K, inv_zero' K, zero_mul]; exact zero_le _
  by_cases hJ : J = 0
  · rw [hJ, mul_zero]; exact zero_le _
  have hIJ : I * J ≠ 0 := mul_ne_zero hI hJ
  rw [mul_le]; intro a ha b hb; rw [mem_inv_iff (inv_ne_zero hIJ)]; intro y hy
  have hby : b * y ∈ I⁻¹ := by
    rw [mem_inv_iff hI]; intro x hx
    have hxy := (mem_inv_iff hIJ).mp hy (x * b) (mul_mem_mul hx hb)
    rwa [show b * y * x = y * (x * b) by ring]
  exact mul_assoc a b y ▸ (mem_inv_iff (inv_ne_zero hI)).mp ha (b * y) hby

/-- If $I$ is divisorial and $J \ne 0$, then the ideal quotient $I / J$ is divisorial. -/
theorem isDivisorial_div {I J : FractionalIdeal R⁰ K} (hI : IsDivisorial I) (hJ : J ≠ 0) :
    IsDivisorial (I / J) := by
  rw [isDivisorial_iff] at hI ⊢
  refine le_antisymm ?_ (le_inv_inv (I / J))
  rw [le_div_iff_mul_le hJ]
  exact (inv_inv_mul_le (I / J) J).trans
    ((inv_inv_mono ((le_div_iff_mul_le hJ).mp le_rfl)).trans_eq hI)

/-- Every principal fractional ideal $(x)$ is divisorial. -/
theorem isDivisorial_spanSingleton (x : K) : IsDivisorial (spanSingleton R⁰ x) := by
  simp [spanSingleton_inv]

/-- Every invertible fractional ideal (`IsUnit I`) is divisorial. -/
theorem _root_.IsUnit.isDivisorial {I : FractionalIdeal R⁰ K} (hI : IsUnit I) : IsDivisorial I := by
  rw [isDivisorial_iff]
  refine (right_inverse_eq K I⁻¹ I ?_).symm
  rw [mul_comm]; exact (mul_inv_cancel_iff_isUnit K).mpr hI

/-- The intersection of two divisorial fractional ideals is divisorial. -/
theorem IsDivisorial.inf {I J : FractionalIdeal R⁰ K} (hI : IsDivisorial I)
    (hJ : IsDivisorial J) : IsDivisorial (I ⊓ J) := by
  rw [isDivisorial_iff] at hI hJ ⊢
  exact le_antisymm
    (le_inf ((inv_inv_mono inf_le_left).trans_eq hI) ((inv_inv_mono inf_le_right).trans_eq hJ))
    (le_inv_inv (I ⊓ J))

end VClosure

/-! ### Bundled star operations and the star calculus -/

/-- A bundled Krull–Gilmer *star operation* on `FractionalIdeal R⁰ K` is a closure operator fixing
$1 = R$ and commuting with principal fractional-ideal scaling $(x) I$. -/
structure StarOperation (R K : Type*) [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] extends ClosureOperator (FractionalIdeal R⁰ K) where
  /-- The base ring $1 = R$ is star-closed. -/
  map_one' : toClosureOperator 1 = 1
  /-- Star closure commutes with multiplication by principal fractional ideals $(x)$. -/
  map_spanSingleton_mul' : ∀ (x : K) (I : FractionalIdeal R⁰ K),
    toClosureOperator (spanSingleton R⁰ x * I) = spanSingleton R⁰ x * toClosureOperator I

namespace StarOperation

section Calculus

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- Function coercion from a star operation to a self-map on `FractionalIdeal R⁰ K`. -/
@[macro_inline] instance instFunLike :
    FunLike (StarOperation R K) (FractionalIdeal R⁰ K) (FractionalIdeal R⁰ K) where
  coe s := s.toClosureOperator
  coe_injective := by rintro ⟨c₁, _, _⟩ ⟨c₂, _, _⟩ h; congr; exact DFunLike.coe_injective h

/-- Order-preserving map class instance for `FractionalIdeal.StarOperation`. -/
instance instOrderHomClass :
    OrderHomClass (StarOperation R K) (FractionalIdeal R⁰ K) (FractionalIdeal R⁰ K) where
  map_rel s _ _ h := s.toClosureOperator.monotone h

/-- Coercing the underlying closure operator of a star operation `s` to a function agrees with
coercing `s` directly. -/
@[simp, grind =] theorem coe_toClosureOperator (s : StarOperation R K) :
    (s.toClosureOperator : FractionalIdeal R⁰ K → FractionalIdeal R⁰ K) = s := by rfl

/-- Two star operations on `FractionalIdeal R⁰ K` are equal if they agree on every fractional
ideal. -/
@[ext] theorem ext {s₁ s₂ : StarOperation R K} (h : ∀ I, s₁ I = s₂ I) : s₁ = s₂ :=
  DFunLike.ext s₁ s₂ h

/-- Every star operation is inflationary: `I ≤ s I`. -/
theorem le_self (s : StarOperation R K) (I : FractionalIdeal R⁰ K) : I ≤ s I :=
  s.toClosureOperator.le_closure I

/-- Every star operation is monotone on `FractionalIdeal R⁰ K`. -/
theorem mono (s : StarOperation R K) : Monotone s := s.toClosureOperator.monotone

/-- Every star operation is idempotent: `s (s I) = s I`. -/
@[simp, grind =] theorem idempotent (s : StarOperation R K) (I : FractionalIdeal R⁰ K) :
    s (s I) = s I := s.toClosureOperator.idempotent I

/-- Every star operation fixes the unit fractional ideal `1`. -/
@[simp, grind =] theorem map_one (s : StarOperation R K) : s 1 = 1 := s.map_one'

/-- Star closure commutes with principal fractional-ideal scaling `(x) * I`. -/
theorem map_spanSingleton_mul (s : StarOperation R K) (x : K) (I : FractionalIdeal R⁰ K) :
    s (spanSingleton R⁰ x * I) = spanSingleton R⁰ x * s I := s.map_spanSingleton_mul' x I

/-- Every star operation maps the zero fractional ideal `0` to `0`. -/
@[simp, grind =] theorem map_zero (s : StarOperation R K) : s 0 = 0 := by
  have h := s.map_spanSingleton_mul 0 1; rwa [_root_.map_zero, zero_mul, zero_mul] at h

/-- Every star operation fixes every principal fractional ideal `spanSingleton R⁰ x`. -/
@[simp, grind =] theorem map_spanSingleton (s : StarOperation R K) (x : K) :
    s (spanSingleton R⁰ x) = spanSingleton R⁰ x := by
  rw [← mul_one (spanSingleton R⁰ x), s.map_spanSingleton_mul, s.map_one, mul_one]

/-- The star closure `s I` vanishes if and only if `I = 0`. -/
@[simp, grind =] theorem map_eq_zero_iff (s : StarOperation R K) {I : FractionalIdeal R⁰ K} :
    s I = 0 ↔ I = 0 :=
  ⟨fun h ↦ le_zero_iff.mp (h ▸ s.le_self I), fun h ↦ by rw [h, s.map_zero]⟩

/-- Pointwise partial order on star operations: `s₁ ≤ s₂` iff `∀ I, s₁ I ≤ s₂ I`. -/
instance instPartialOrder : PartialOrder (StarOperation R K) :=
  PartialOrder.lift (⇑·) DFunLike.coe_injective

/-- Definitional characterization of the pointwise order on `StarOperation R K`. -/
theorem le_def {s₁ s₂ : StarOperation R K} : s₁ ≤ s₂ ↔ ∀ I, s₁ I ≤ s₂ I := Iff.rfl

variable (s : StarOperation R K)

/-- Left star-absorption for fractional ideal multiplication: `s (s I * J) = s (I * J)`. -/
theorem map_mul_left (I J : FractionalIdeal R⁰ K) : s (s I * J) = s (I * J) := by
  refine le_antisymm ?_ (s.mono (by gcongr; exact s.le_self I))
  rw [← s.idempotent (I * J)]
  refine s.mono (mul_le.mpr fun a ha b hb ↦ ?_)
  have hb_le : spanSingleton R⁰ b * s I ≤ s (I * J) := by
    rw [← s.map_spanSingleton_mul b I]
    have hmul : spanSingleton R⁰ b * I ≤ J * I := by gcongr; exact spanSingleton_le_iff_mem.mpr hb
    exact s.mono (hmul.trans_eq (mul_comm J I))
  rw [mul_comm a b]; exact hb_le (mul_mem_mul (mem_spanSingleton_self R⁰ b) ha)

/-- Right star-absorption for fractional ideal multiplication: `s (I * s J) = s (I * J)`. -/
theorem map_mul_right (I J : FractionalIdeal R⁰ K) :
    s (I * s J) = s (I * J) := by rw [mul_comm, s.map_mul_left, mul_comm]

/-- Two-sided star-absorption for fractional ideal multiplication: `s (s I * s J) = s (I * J)`. -/
theorem map_mul (I J : FractionalIdeal R⁰ K) :
    s (s I * s J) = s (I * J) := by rw [s.map_mul_left, s.map_mul_right]

/-- Left star-absorption for fractional ideal suprema: `s (s I ⊔ J) = s (I ⊔ J)`. -/
theorem map_sup_left (I J : FractionalIdeal R⁰ K) :
    s (s I ⊔ J) = s (I ⊔ J) := s.toClosureOperator.closure_sup_closure_left I J

/-- Right star-absorption for fractional ideal suprema: `s (I ⊔ s J) = s (I ⊔ J)`. -/
theorem map_sup_right (I J : FractionalIdeal R⁰ K) :
    s (I ⊔ s J) = s (I ⊔ J) := s.toClosureOperator.closure_sup_closure_right I J

/-- Two-sided star-absorption for fractional ideal suprema: `s (s I ⊔ s J) = s (I ⊔ J)`. -/
theorem map_sup (I J : FractionalIdeal R⁰ K) :
    s (s I ⊔ s J) = s (I ⊔ J) := s.toClosureOperator.closure_sup_closure I J

/-- Left star-absorption for fractional ideal addition: `s (s I + J) = s (I + J)`. -/
theorem map_add_left (I J : FractionalIdeal R⁰ K) : s (s I + J) = s (I + J) := s.map_sup_left I J

/-- Right star-absorption for fractional ideal addition: `s (I + s J) = s (I + J)`. -/
theorem map_add_right (I J : FractionalIdeal R⁰ K) : s (I + s J) = s (I + J) := s.map_sup_right I J

/-- Two-sided star-absorption for fractional ideal addition: `s (s I + s J) = s (I + J)`. -/
theorem map_add (I J : FractionalIdeal R⁰ K) : s (s I + s J) = s (I + J) := s.map_sup I J

/-- Star closure of a binary intersection is contained in the intersection of star closures. -/
theorem map_inf_le (I J : FractionalIdeal R⁰ K) :
    s (I ⊓ J) ≤ s I ⊓ s J := s.toClosureOperator.closure_inf_le I J

/-- The intersection of two star-closed fractional ideals is star-closed. -/
theorem isClosed_inf {I J : FractionalIdeal R⁰ K} (hI : s I = I)
    (hJ : s J = J) : s (I ⊓ J) = I ⊓ J :=
  le_antisymm ((s.map_inf_le I J).trans_eq (by rw [hI, hJ])) (s.le_self (I ⊓ J))

/-- Right star-absorption in fractional ideal quotients: `s I / s J = s I / J`. -/
@[simp, grind =] theorem div_map_right (I J : FractionalIdeal R⁰ K) : s I / s J = s I / J := by
  by_cases hJ : J = 0
  · rw [hJ, s.map_zero, div_zero]
  · have hsJ : s J ≠ 0 := mt s.map_eq_zero_iff.mp hJ
    refine le_antisymm ?_ ?_
    · rw [le_div_iff_mul_le hJ]
      exact (by gcongr; exact s.le_self J : s I / s J * J ≤ s I / s J * s J).trans
        ((le_div_iff_mul_le hsJ).mp le_rfl)
    · rw [le_div_iff_mul_le hsJ]
      calc
        s I / J * s J ≤ s (s I / J * s J) := s.le_self _
        _ = s (s I / J * J) := s.map_mul_right (s I / J) J
        _ ≤ s (s I) := s.mono ((le_div_iff_mul_le hJ).mp le_rfl)
        _ = s I := s.idempotent I

/-- Star closure sub-commutes with fractional ideal quotients: `s (I / J) ≤ s I / J`. -/
theorem map_div_le (I J : FractionalIdeal R⁰ K) : s (I / J) ≤ s I / J := by
  by_cases hJ : J = 0
  · rw [hJ, div_zero, div_zero, s.map_zero]
  · rw [le_div_iff_mul_le hJ]
    calc
      s (I / J) * J ≤ s (s (I / J) * J) := s.le_self _
      _ = s ((I / J) * J) := s.map_mul_left (I / J) J
      _ ≤ s I := s.mono ((le_div_iff_mul_le hJ).mp le_rfl)

/-- Star closure of a fractional ideal quotient satisfies `s (I / J) ≤ s I / s J`. -/
theorem map_div_le_map_div (I J : FractionalIdeal R⁰ K) : s (I / J) ≤ s I / s J := by
  rw [s.div_map_right]; exact s.map_div_le I J

/-- Any fractional ideal quotient `I / J` with star-closed numerator `s I = I` is star-closed. -/
theorem isClosed_div {I : FractionalIdeal R⁰ K} (hI : s I = I) (J : FractionalIdeal R⁰ K) :
    s (I / J) = I / J :=
  le_antisymm ((s.map_div_le I J).trans_eq (by rw [hI])) (s.le_self (I / J))

/-- Every dual fractional ideal $I^{-1}$ is closed under every star operation `s`. -/
@[simp, grind =] theorem isClosed_inv (I : FractionalIdeal R⁰ K) : s I⁻¹ = I⁻¹ := by
  rw [inv_eq]; exact s.isClosed_div s.map_one I

/-- Every star operation is bounded above by the divisorial closure: `s I ≤ (I⁻¹)⁻¹`. -/
theorem le_vClosure (I : FractionalIdeal R⁰ K) : s I ≤ (I⁻¹)⁻¹ :=
  (s.mono (le_inv_inv I)).trans_eq (s.isClosed_inv I⁻¹)

/-- Dualizing the star closure `s I` recovers `I⁻¹`. -/
@[simp, grind =] theorem inv_map (I : FractionalIdeal R⁰ K) : (s I)⁻¹ = I⁻¹ := by
  by_cases hI : I = 0
  · rw [hI, s.map_zero]
  · have hsI : s I ≠ 0 := mt s.map_eq_zero_iff.mp hI
    refine le_antisymm (inv_anti_mono hI (s.le_self I)) ?_
    simpa only [inv_inv_inv] using inv_anti_mono hsI (s.le_vClosure I)

/-- Taking double duals absorbs any star operation: `((s I)⁻¹)⁻¹ = (I⁻¹)⁻¹`. -/
@[grind =] theorem vClosure_map (I : FractionalIdeal R⁰ K) :
    ((s I)⁻¹)⁻¹ = (I⁻¹)⁻¹ := by rw [s.inv_map]

/-- Every invertible fractional ideal (`IsUnit I`) is closed under every star operation. -/
theorem isClosed_of_isUnit {I : FractionalIdeal R⁰ K} (hI : IsUnit I) : s I = I :=
  le_antisymm ((s.le_vClosure I).trans_eq hI.isDivisorial) (s.le_self I)

end Calculus

end StarOperation

section LatticeEndpoints

variable (R K : Type*) [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- The trivial ($d$-) star operation sending every fractional ideal $I$ to itself. -/
@[expose] def dStarOperation : StarOperation R K where
  toClosureOperator := ClosureOperator.id (FractionalIdeal R⁰ K)
  map_one' := rfl
  map_spanSingleton_mul' _ _ := rfl

/-- Definitional characterization of `dStarOperation R K` as the identity map. -/
theorem dStarOperation_def :
    (dStarOperation R K : FractionalIdeal R⁰ K → FractionalIdeal R⁰ K) = id := by rfl

/-- Applying `dStarOperation R K` to a fractional ideal `I` returns `I`. -/
@[simp, grind =] theorem dStarOperation_apply (I : FractionalIdeal R⁰ K) :
    dStarOperation R K I = I := by rfl

/-- The divisorial ($v$-) star operation sending every fractional ideal $I$ to $(I^{-1})^{-1}$. -/
@[expose] noncomputable def vStarOperation : StarOperation R K where
  toClosureOperator := vClosure R K
  map_one' := vClosure_one
  map_spanSingleton_mul' := vClosure_spanSingleton_mul

/-- Definitional characterization of `vStarOperation R K` as the double-dual map `I ↦ (I⁻¹)⁻¹`. -/
theorem vStarOperation_def :
    (vStarOperation R K : FractionalIdeal R⁰ K → FractionalIdeal R⁰ K) = fun I ↦ (I⁻¹)⁻¹ := by rfl

/-- Applying `vStarOperation R K` to a fractional ideal `I` yields `(I⁻¹)⁻¹`. -/
@[simp, grind =] theorem vStarOperation_apply (I : FractionalIdeal R⁰ K) :
    vStarOperation R K I = (I⁻¹)⁻¹ := by rfl

end LatticeEndpoints

namespace StarOperation

section Finitary

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- The trivial star operation `dStarOperation` is the bottom element $\bot$. -/
instance instOrderBot : OrderBot (StarOperation R K) where
  bot := dStarOperation R K
  bot_le s I := s.le_self I

/-- The bottom star operation `⊥` is definitionally `dStarOperation R K`. -/
theorem bot_eq_dStarOperation : (⊥ : StarOperation R K) = dStarOperation R K := by rfl

/-- Applying the bottom star operation `⊥` to a fractional ideal `I` returns `I`. -/
@[simp, grind =] theorem bot_apply (I : FractionalIdeal R⁰ K) : (⊥ : StarOperation R K) I = I := by
  rfl

/-- The divisorial star operation `vStarOperation` is the top element $\top$. -/
noncomputable instance instOrderTop : OrderTop (StarOperation R K) where
  top := vStarOperation R K
  le_top s I := s.le_vClosure I

/-- The top star operation `⊤` is definitionally `vStarOperation R K`. -/
theorem top_eq_vStarOperation : (⊤ : StarOperation R K) = vStarOperation R K := by rfl

/-- Applying the top star operation `⊤` to a fractional ideal `I` yields `(I⁻¹)⁻¹`. -/
@[simp, grind =] theorem top_apply (I : FractionalIdeal R⁰ K) :
    (⊤ : StarOperation R K) I = (I⁻¹)⁻¹ := by rfl

/-- Default star operation on `FractionalIdeal R⁰ K`, given by $\bot = d$. -/
instance instInhabited : Inhabited (StarOperation R K) where default := ⊥

private noncomputable def finitarySubmodule (s : StarOperation R K) (I : FractionalIdeal R⁰ K) :
    Submodule R K :=
  ⨆ J : {J : FractionalIdeal R⁰ K // J ≤ I ∧ (J : Submodule R K).FG}, (s J.val : Submodule R K)

private lemma finitarySubmodule_le (s : StarOperation R K) (I : FractionalIdeal R⁰ K) :
    finitarySubmodule s I ≤ (s I : Submodule R K) := iSup_le fun J ↦ s.mono J.property.1

private lemma mem_finitarySubmodule_iff {s : StarOperation R K} {I : FractionalIdeal R⁰ K} {x : K} :
    x ∈ finitarySubmodule s I ↔
      ∃ J : FractionalIdeal R⁰ K, J ≤ I ∧ (J : Submodule R K).FG ∧ x ∈ s J := by
  have : Nonempty {J : FractionalIdeal R⁰ K // J ≤ I ∧ (J : Submodule R K).FG} :=
    ⟨⟨0, zero_le I, by rw [coeToSubmodule_zero]; exact Submodule.fg_bot⟩⟩
  have hdir : Directed (· ≤ ·)
      (fun J : {J : FractionalIdeal R⁰ K // J ≤ I ∧ (J : Submodule R K).FG} ↦
        (s J.val : Submodule R K)) := by
    rintro ⟨J₁, hJ₁I, hFG₁⟩ ⟨J₂, hJ₂I, hFG₂⟩
    exact ⟨⟨J₁ ⊔ J₂, sup_le hJ₁I hJ₂I, by rw [coeToSubmodule_sup]; exact hFG₁.sup hFG₂⟩,
      s.mono le_sup_left, s.mono le_sup_right⟩
  rw [finitarySubmodule, Submodule.mem_iSup_of_directed _ hdir]
  exact ⟨fun ⟨J, hx⟩ ↦ ⟨J.val, J.property.1, J.property.2, hx⟩, fun ⟨J, hJI, hFG, hx⟩ ↦ ⟨⟨J, hJI,
    hFG⟩, hx⟩⟩

omit [IsDomain R] [IsFractionRing R K] in
private lemma fg_finset_sup {α : Type*} (T : Finset α) (f : α → FractionalIdeal R⁰ K)
    (hf : ∀ a ∈ T, ((f a : FractionalIdeal R⁰ K) : Submodule R K).FG) :
    (((T.sup f : FractionalIdeal R⁰ K) : Submodule R K)).FG := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [Finset.sup_empty, bot_eq_zero, coeToSubmodule_zero]; exact Submodule.fg_bot
  | insert a T _ ih =>
    rw [Finset.sup_insert, coeToSubmodule_sup]
    exact (hf a (Finset.mem_insert_self a T)).sup
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private noncomputable def finitaryRaw (s : StarOperation R K) (I : FractionalIdeal R⁰ K) :
    FractionalIdeal R⁰ K := ⟨finitarySubmodule s I, isFractional_of_le (finitarySubmodule_le s I)⟩

private lemma le_finitaryRaw (s : StarOperation R K) (I : FractionalIdeal R⁰ K) :
    I ≤ finitaryRaw s I := fun x hx ↦
  mem_finitarySubmodule_iff.mpr ⟨spanSingleton R⁰ x, spanSingleton_le_iff_mem.mpr hx,
    by rw [coeToSubmodule_spanSingleton]; exact Submodule.fg_span_singleton x,
    s.le_self _ (mem_spanSingleton_self R⁰ x)⟩

private lemma spanSingleton_mul_finitaryRaw_le (s : StarOperation R K) (c : K)
    (I : FractionalIdeal R⁰ K) :
    spanSingleton R⁰ c * finitaryRaw s I ≤ finitaryRaw s (spanSingleton R⁰ c * I) := by
  rw [spanSingleton_mul_le_iff]; intro z hz
  obtain ⟨J, hJI, hJFG, hzJ⟩ := mem_finitarySubmodule_iff.mp hz
  refine mem_finitarySubmodule_iff.mpr ⟨spanSingleton R⁰ c * J, by gcongr, ?_, ?_⟩
  · rw [coeToSubmodule_mul,
    coeToSubmodule_spanSingleton]; exact (Submodule.fg_span_singleton c).mul hJFG
  · rw [s.map_spanSingleton_mul]; exact mem_singleton_mul.mpr ⟨z, hzJ, rfl⟩

/-- The *finitary companion* $s_f$ of a star operation $s$, sending $I$ to the supremum of $s(J)$
over all finitely generated fractional subideals $J \le I$. -/
noncomputable def finitary (s : StarOperation R K) : StarOperation R K where
  toClosureOperator := ClosureOperator.mk' (finitaryRaw s)
    (fun _ _ hI _ hx ↦ let ⟨J, hJI₁, hFG, hxJ⟩ := mem_finitarySubmodule_iff.mp hx
      mem_finitarySubmodule_iff.mpr ⟨J, hJI₁.trans hI, hFG, hxJ⟩)
    (le_finitaryRaw s)
    (fun I x hx ↦ by
      obtain ⟨J, hJM, ⟨T, hT⟩, hxJ⟩ := mem_finitarySubmodule_iff.mp hx
      have hmem : ∀ t : T, ∃ L : FractionalIdeal R⁰ K,
          L ≤ I ∧ (L : Submodule R K).FG ∧ (t : K) ∈ s L := fun t ↦
        mem_finitarySubmodule_iff.mp
          (hJM (by rw [← mem_coeToSubmodule, ← hT]; exact Submodule.subset_span t.property))
      choose L hLI hLFG htL using hmem
      let L₀ : FractionalIdeal R⁰ K := T.attach.sup L
      have hJL₀ : J ≤ s L₀ := by
        rw [← coeToSubmodule_le_coeToSubmodule, ← hT, Submodule.span_le]
        exact fun y hy ↦ s.mono (Finset.le_sup (f := L) (Finset.mem_attach T ⟨y, hy⟩)) (htL ⟨y, hy⟩)
      exact mem_finitarySubmodule_iff.mpr ⟨L₀, Finset.sup_le fun t _ ↦ hLI t,
        fg_finset_sup T.attach L fun t _ ↦ hLFG t, s.idempotent L₀ ▸ s.mono hJL₀ hxJ⟩)
  map_one' :=
    le_antisymm ((finitarySubmodule_le s 1).trans_eq (by rw [s.map_one])) (le_finitaryRaw s 1)
  map_spanSingleton_mul' c I := by
    by_cases hc : c = 0
    · simp only [hc, _root_.map_zero, zero_mul]
      exact le_antisymm ((finitarySubmodule_le s 0).trans_eq (by rw [s.map_zero])) (zero_le _)
    · refine le_antisymm ?_ (spanSingleton_mul_finitaryRaw_le s c I)
      have hinv := spanSingleton_mul_finitaryRaw_le s c⁻¹ (spanSingleton R⁰ c * I)
      have hcancel : spanSingleton R⁰ c⁻¹ * (spanSingleton R⁰ c * I) = I := by
        rw [← mul_assoc, ← _root_.map_mul, inv_mul_cancel₀ hc, _root_.map_one, one_mul]
      rw [hcancel] at hinv
      calc
        finitaryRaw s (spanSingleton R⁰ c * I) =
            spanSingleton R⁰ c * (spanSingleton R⁰ c⁻¹ *
              finitaryRaw s (spanSingleton R⁰ c * I)) := by
          rw [← mul_assoc, ← _root_.map_mul, mul_inv_cancel₀ hc, _root_.map_one, one_mul]
        _ ≤ spanSingleton R⁰ c * finitaryRaw s I := by gcongr

/-- The underlying `R`-submodule of `s.finitary I` is the supremum of `(s J : Submodule R K)` over
all finitely generated fractional subideals `J ≤ I`. -/
theorem coe_finitary_apply (s : StarOperation R K) (I : FractionalIdeal R⁰ K) :
    (s.finitary I : Submodule R K) =
      ⨆ J : {J : FractionalIdeal R⁰ K // J ≤ I ∧ (J : Submodule R K).FG},
        (s J.val : Submodule R K) := by rfl

/-- An element $x \in K$ belongs to `s.finitary I` if and only if $x \in s J$ for some finitely
generated fractional subideal $J \le I$. -/
theorem mem_finitary_iff {s : StarOperation R K} {I : FractionalIdeal R⁰ K} {x : K} :
    x ∈ s.finitary I ↔ ∃ J : FractionalIdeal R⁰ K, J ≤ I ∧ (J : Submodule R K).FG ∧ x ∈ s J :=
  mem_finitarySubmodule_iff

/-- The finitary companion `s.finitary` is bounded above by `s`. -/
theorem finitary_le (s : StarOperation R K) : s.finitary ≤ s := fun I ↦ finitarySubmodule_le s I

/-- On any finitely generated fractional ideal `I`, `s.finitary I` agrees with `s I`. -/
theorem finitary_apply_of_fg (s : StarOperation R K) {I : FractionalIdeal R⁰ K}
    (hI : (I : Submodule R K).FG) : s.finitary I = s I :=
  le_antisymm (s.finitary_le I) fun _ hx ↦ mem_finitary_iff.mpr ⟨I, le_rfl, hI, hx⟩

/-- Forming the finitary companion is idempotent: `s.finitary.finitary = s.finitary`. -/
@[simp, grind =] theorem finitary_finitary (s : StarOperation R K) :
    s.finitary.finitary = s.finitary := by
  ext I x
  refine ⟨fun hx ↦ s.finitary.finitary_le I hx, fun hx ↦ ?_⟩
  obtain ⟨J, hJI, hJFG, hxJ⟩ := mem_finitary_iff.mp hx
  exact mem_finitary_iff.mpr ⟨J, hJI, hJFG, by rwa [s.finitary_apply_of_fg hJFG]⟩

/-- The finitary-companion operator `s ↦ s.finitary` is monotone. -/
theorem finitary_mono : Monotone (finitary (R := R) (K := K)) := fun _ _ hs _ _ hx ↦
  let ⟨J, hJI, hJFG, hxJ⟩ := mem_finitary_iff.mp hx
  mem_finitary_iff.mpr ⟨J, hJI, hJFG, hs J hxJ⟩

/-- A star operation `s` is *finitary* (or *of finite type*) if `s.finitary = s`. -/
def IsFinitary (s : StarOperation R K) : Prop := s.finitary = s

/-- Definitional unfolding of `StarOperation.IsFinitary`. -/
theorem isFinitary_def (s : StarOperation R K) : s.IsFinitary ↔ s.finitary = s := Iff.rfl

/-- Simp characterization of `StarOperation.IsFinitary`: `s.IsFinitary ↔ s.finitary = s`. -/
@[simp, grind =] theorem isFinitary_iff {s : StarOperation R K} :
    s.IsFinitary ↔ s.finitary = s := Iff.rfl

/-- Every finitary companion `s.finitary` is finitary. -/
theorem isFinitary_finitary (s : StarOperation R K) : s.finitary.IsFinitary := by simp

/-- The trivial star operation $\bot = d$ is finitary. -/
theorem isFinitary_bot : (⊥ : StarOperation R K).IsFinitary := by
  rw [isFinitary_iff]; ext I : 1
  exact le_antisymm
    ((⊥ : StarOperation R K).finitary_le I) ((⊥ : StarOperation R K).finitary.le_self I)

/-- Over a Noetherian integral domain $R$, every star operation on `FractionalIdeal R⁰ K` is
finitary. -/
theorem isFinitary_of_isNoetherianRing [IsNoetherianRing R] (s : StarOperation R K) :
    s.IsFinitary := by
  rw [isFinitary_iff]; ext I : 1; exact s.finitary_apply_of_fg (fg_of_isNoetherianRing le_rfl I)

end Finitary

end StarOperation

section TOperation

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

variable (R K) in
/-- The *$t$-operation* on `FractionalIdeal R⁰ K` is the finitary companion $v_f$ of
`vStarOperation R K`. -/
noncomputable def tStarOperation : StarOperation R K := (vStarOperation R K).finitary

variable (R K) in
/-- Definitional unfolding of `FractionalIdeal.tStarOperation`. -/
theorem tStarOperation_def : tStarOperation R K = (vStarOperation R K).finitary := by rfl

/-- The $t$-operation `tStarOperation R K` is finitary. -/
theorem isFinitary_tStarOperation : (tStarOperation R K).IsFinitary :=
  (vStarOperation R K).isFinitary_finitary

/-- A fractional ideal $I$ is *$t$-closed* (`IsTClosed I`) if `tStarOperation R K I = I`. -/
def IsTClosed (I : FractionalIdeal R⁰ K) : Prop := tStarOperation R K I = I

/-- Definitional unfolding of `FractionalIdeal.IsTClosed`. -/
theorem isTClosed_def (I : FractionalIdeal R⁰ K) : IsTClosed I ↔ tStarOperation R K I = I := Iff.rfl

/-- Simp characterization of `FractionalIdeal.IsTClosed`:
`IsTClosed I ↔ tStarOperation R K I = I`. -/
@[simp, grind =] theorem isTClosed_iff {I : FractionalIdeal R⁰ K} :
    IsTClosed I ↔ tStarOperation R K I = I := Iff.rfl

/-- Every divisorial fractional ideal is $t$-closed. -/
theorem IsDivisorial.isTClosed {I : FractionalIdeal R⁰ K} (hI : IsDivisorial I) : IsTClosed I := by
  rw [isTClosed_iff, tStarOperation_def]
  exact le_antisymm
    (((vStarOperation R K).finitary_le I).trans_eq hI) ((vStarOperation R K).finitary.le_self I)

/-- Over a Noetherian integral domain $R$, the $t$-operation coincides with the $v$-operation. -/
theorem tStarOperation_eq_vStarOperation [IsNoetherianRing R] :
    tStarOperation R K = vStarOperation R K := by
  rw [tStarOperation_def]; exact (vStarOperation R K).isFinitary_of_isNoetherianRing

end TOperation

/-! ### Star-invertibility, UFD coprime divisorial closure, and $\mathbb{Z}[X]$ witnesses -/

namespace StarOperation

section StarInvertible

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- A fractional ideal $I$ is *star-invertible* with respect to $s$ if $s(I I^{-1}) = 1$. -/
def IsStarInvertible (s : StarOperation R K) (I : FractionalIdeal R⁰ K) : Prop := s (I * I⁻¹) = 1

/-- Unfolding characterization of `StarOperation.IsStarInvertible`. -/
theorem isStarInvertible_def (s : StarOperation R K) (I : FractionalIdeal R⁰ K) :
    s.IsStarInvertible I ↔ s (I * I⁻¹) = 1 := Iff.rfl

/-- Simp characterization of `StarOperation.IsStarInvertible` as `s (I * I⁻¹) = 1`. -/
@[simp, grind =] theorem isStarInvertible_iff {s : StarOperation R K} {I : FractionalIdeal R⁰ K} :
    s.IsStarInvertible I ↔ s (I * I⁻¹) = 1 := Iff.rfl

/-- Every star-invertible fractional ideal is nonzero. -/
theorem IsStarInvertible.ne_zero {s : StarOperation R K} {I : FractionalIdeal R⁰ K}
    (h : s.IsStarInvertible I) : I ≠ 0 := by
  rintro rfl; rw [isStarInvertible_iff, zero_mul, s.map_zero] at h; exact zero_ne_one h

/-- A fractional ideal $I$ is $s$-invertible iff $\exists J,\; s(I J) = 1$. -/
theorem isStarInvertible_iff_exists {s : StarOperation R K} {I : FractionalIdeal R⁰ K} :
    s.IsStarInvertible I ↔ ∃ J : FractionalIdeal R⁰ K, s (I * J) = 1 := by
  refine ⟨fun h ↦ ⟨I⁻¹, h⟩, ?_⟩
  rintro ⟨J, hJ⟩
  have hI : I ≠ 0 := by rintro rfl; rw [zero_mul, s.map_zero] at hJ; exact zero_ne_one hJ
  have hJ_le : J ≤ I⁻¹ := by
    rw [inv_eq, le_div_iff_mul_le hI, mul_comm]; exact hJ ▸ s.le_self (I * J)
  rw [isStarInvertible_iff]
  exact le_antisymm (s.map_one ▸ s.mono mul_one_div_le_one) (hJ ▸ s.mono (by gcongr))

/-- If $I$ is $s$-invertible, then its dual $I^{-1}$ is $s$-invertible. -/
theorem IsStarInvertible.inv {s : StarOperation R K} {I : FractionalIdeal R⁰ K}
    (h : s.IsStarInvertible I) : s.IsStarInvertible I⁻¹ :=
  isStarInvertible_iff_exists.mpr ⟨I, by rw [mul_comm]; exact h⟩

/-- The product of two $s$-invertible fractional ideals is $s$-invertible. -/
theorem IsStarInvertible.mul {s : StarOperation R K} {I J : FractionalIdeal R⁰ K}
    (hI : s.IsStarInvertible I) (hJ : s.IsStarInvertible J) :
    s.IsStarInvertible (I * J) := by
  refine isStarInvertible_iff_exists.mpr ⟨I⁻¹ * J⁻¹, ?_⟩
  rw [mul_mul_mul_comm, ← s.map_mul, isStarInvertible_iff.mp hI, isStarInvertible_iff.mp hJ,
    mul_one, s.map_one]

/-- Star-invertibility transfers upward along `s₁ ≤ s₂`. -/
theorem IsStarInvertible.mono {s₁ s₂ : StarOperation R K} (h : s₁ ≤ s₂)
    {I : FractionalIdeal R⁰ K} (hI : s₁.IsStarInvertible I) : s₂.IsStarInvertible I := by
  rw [isStarInvertible_iff] at hI ⊢
  exact le_antisymm (s₂.map_one ▸ s₂.mono mul_one_div_le_one) (hI ▸ h (I * I⁻¹))

/-- A fractional ideal $I$ is $\bot$-invertible if and only if $I$ is a unit. -/
@[grind =] theorem isStarInvertible_bot_iff {I : FractionalIdeal R⁰ K} :
    (⊥ : StarOperation R K).IsStarInvertible I ↔ IsUnit I := by
  rw [isStarInvertible_iff, bot_apply, mul_inv_cancel_iff_isUnit]

/-- A fractional ideal $I$ is $\top$-invertible if and only if $(I I^{-1})^{-1} = 1$. -/
theorem isStarInvertible_top_iff {I : FractionalIdeal R⁰ K} :
    (⊤ : StarOperation R K).IsStarInvertible I ↔ (I * I⁻¹)⁻¹ = 1 := by
  rw [isStarInvertible_iff, top_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, inv_one]⟩
  have hinv := congrArg Inv.inv h; rwa [inv_inv_inv, inv_one] at hinv

/-- **Finite-generation reduction for finitary star-invertibility**: if `s` is finitary and `I` is
`s`-invertible, there exist finitely generated `J₁ ≤ I` and `J₂ ≤ I⁻¹` with `s (J₁ * J₂) = 1` and
`s I = s J₁`. -/
theorem IsStarInvertible.exists_fg_le {s : StarOperation R K} (hs : s.IsFinitary)
    {I : FractionalIdeal R⁰ K} (hI : s.IsStarInvertible I) :
    ∃ J₁ J₂ : FractionalIdeal R⁰ K,
      J₁ ≤ I ∧ J₂ ≤ I⁻¹ ∧ (J₁ : Submodule R K).FG ∧ (J₂ : Submodule R K).FG ∧
        s (J₁ * J₂) = 1 ∧ s I = s J₁ := by
  classical
  have h1 : (1 : K) ∈ s.finitary (I * I⁻¹) := by
    rw [isFinitary_iff.mp hs, isStarInvertible_iff.mp hI]; exact one_mem_one R⁰
  obtain ⟨L, hLI, ⟨S, hS⟩, h1L⟩ := mem_finitary_iff.mp h1
  have hdecomp : ∀ x : S, ∃ T T' : Finset K,
      (T : Set K) ⊆ (I : Set K) ∧ (T' : Set K) ⊆ ((I⁻¹ : FractionalIdeal R⁰ K) : Set K) ∧
        (x : K) ∈ Submodule.span R ((T : Set K) * (T' : Set K)) :=
    fun x ↦ mem_span_mul_finite_of_mem_mul
      (hLI (by rw [← mem_coeToSubmodule, ← hS]; exact Submodule.subset_span x.property))
  choose T₁ T₂ hT₁ hT₂ hxT using hdecomp
  let U₁ : Finset K := S.attach.biUnion T₁
  let U₂ : Finset K := S.attach.biUnion T₂
  let J₁ : FractionalIdeal R⁰ K := spanFinset R U₁ id
  let J₂ : FractionalIdeal R⁰ K := spanFinset R U₂ id
  have hspan_le {T : S → Finset K} {A : FractionalIdeal R⁰ K}
      (hT : ∀ x, (T x : Set K) ⊆ (A : Set K)) : spanFinset R (S.attach.biUnion T) id ≤ A := by
    rw [← coeToSubmodule_le_coeToSubmodule, coeToSubmodule_spanFinset, Set.image_id,
      Submodule.span_le]; intro y hy
    obtain ⟨x, -, hyx⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hy); exact hT x hyx
  have hJ₁_le : J₁ ≤ I := hspan_le hT₁
  have hJ₂_le : J₂ ≤ I⁻¹ := hspan_le hT₂
  have hLJ : L ≤ J₁ * J₂ := by
    rw [← coeToSubmodule_le_coeToSubmodule, ← hS, coeToSubmodule_mul, coeToSubmodule_spanFinset,
      coeToSubmodule_spanFinset, Set.image_id, Set.image_id,
      Submodule.span_mul_span, Submodule.span_le]
    intro y hy
    have hsub : ((T₁ ⟨y, hy⟩ : Set K) * (T₂ ⟨y, hy⟩ : Set K) : Set K) ⊆
        ((U₁ : Set K) * (U₂ : Set K) : Set K) :=
      Set.mul_subset_mul
        (fun _ ha ↦ Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨_, Finset.mem_attach S _, ha⟩))
        (fun _ hb ↦ Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨_, Finset.mem_attach S _, hb⟩))
    exact Submodule.span_mono hsub (hxT ⟨y, hy⟩)
  have hsJ_eq_one : s (J₁ * J₂) = 1 :=
    le_antisymm
      (s.map_one ▸ s.mono ((by gcongr : J₁ * J₂ ≤ I * I⁻¹).trans mul_one_div_le_one))
      (one_le.mpr (s.mono hLJ h1L))
  have hsI_eq : s I = s J₁ := by
    refine le_antisymm ?_ (s.mono hJ₁_le)
    have hIJ₂ : I * J₂ ≤ 1 := (by gcongr : I * J₂ ≤ I * I⁻¹).trans mul_one_div_le_one
    calc
      s I = s (I * s (J₁ * J₂)) := by rw [hsJ_eq_one, mul_one]
      _ = s (I * (J₁ * J₂)) := s.map_mul_right I (J₁ * J₂)
      _ = s (J₁ * (I * J₂)) := by rw [mul_left_comm]
      _ ≤ s (J₁ * 1) := s.mono (by gcongr)
      _ = s J₁ := by rw [mul_one]
  exact ⟨J₁, J₂, hJ₁_le, hJ₂_le, ⟨U₁, by rw [coeToSubmodule_spanFinset, Set.image_id]⟩,
    ⟨U₂, by rw [coeToSubmodule_spanFinset, Set.image_id]⟩, hsJ_eq_one, hsI_eq⟩

end StarInvertible

end StarOperation

section UFDCoprime

variable {R K : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Field K]
  [Algebra R K] [IsFractionRing R K]

/-- Over a unique factorization domain $R$, if $a, b \in R$ satisfy $a \ne 0$ and `IsRelPrime a b`,
then $((a, b))^{-1} = 1$ in `FractionalIdeal R⁰ K`. -/
theorem coeIdeal_span_pair_inv_eq_one {a b : R} (ha : a ≠ 0) (hab : IsRelPrime a b) :
    ((Ideal.span {a, b} : Ideal R) : FractionalIdeal R⁰ K)⁻¹ = 1 := by
  let I : FractionalIdeal R⁰ K := (Ideal.span {a, b} : Ideal R)
  have hI_ne : I ≠ 0 := by
    rw [coeIdeal_ne_zero, ne_eq, Ideal.span_eq_bot]; push Not; exact ⟨a, by simp, ha⟩
  refine le_antisymm ?_ ?_
  · intro x hx
    obtain ⟨n, ⟨d, hd_mem, hx_eq⟩⟩ := IsFractionRing.div_surjective R x
    have hd : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd_mem
    obtain ⟨n', d', c, hrel, hn', hd'⟩ := UniqueFactorizationMonoid.exists_reduced_factors' n d hd
    have hc : c ≠ 0 := left_ne_zero_of_mul (hd' ▸ hd)
    have hd'_ne : d' ≠ 0 := right_ne_zero_of_mul (hd' ▸ hd)
    have hcK : algebraMap R K c ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_iff_ne_zero.mpr hc)
    have hd'K : algebraMap R K d' ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_iff_ne_zero.mpr hd'_ne)
    have hx_eq' : x = algebraMap R K n' / algebraMap R K d' := by
      rw [← hx_eq, ← hn', ← hd', map_mul, map_mul, mul_div_mul_left _ _ hcK]
    have hdvd : ∀ r : R, r ∈ Ideal.span {a, b} → d' ∣ r := fun r hr ↦ by
      obtain ⟨q, hq⟩ :=
        (mem_one_iff R⁰).mp ((mem_inv_iff hI_ne).mp hx _ (mem_coeIdeal_of_mem R⁰ hr))
      have hmap : algebraMap R K (d' * q) = algebraMap R K (n' * r) := by
        rw [map_mul, map_mul, hq, hx_eq', ← mul_assoc, mul_div_cancel₀ _ hd'K]
      exact hrel.symm.dvd_of_dvd_mul_left ⟨q, (IsFractionRing.injective R K hmap).symm⟩
    obtain ⟨u, rfl⟩ := hab (hdvd a (Ideal.subset_span (by simp)))
      (hdvd b (Ideal.subset_span (by simp)))
    have huK : algebraMap R K (u : R) * algebraMap R K (↑u⁻¹ : R) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hx_int : x = algebraMap R K (n' * ↑u⁻¹) := by
      rw [hx_eq', map_mul, div_eq_iff hd'K, mul_assoc, mul_comm (algebraMap R K ↑u⁻¹), huK, mul_one]
    exact hx_int ▸ coe_mem_one R⁰ _
  · rw [one_le, mem_inv_iff hI_ne]; exact fun y hy ↦ (one_mul y).symm ▸ coeIdeal_le_one hy

/-- Over a unique factorization domain $R$, the divisorial closure of $(a, b)$ equals $1$ when
$a \ne 0$ and `IsRelPrime a b`. -/
theorem vClosure_coeIdeal_span_pair_eq_one {a b : R} (ha : a ≠ 0) (hab : IsRelPrime a b) :
    vClosure R K (Ideal.span {a, b} : Ideal R) = 1 := by
  rw [vClosure_apply, coeIdeal_span_pair_inv_eq_one ha hab, inv_one]

/-- Over a unique factorization domain $R$, the $t$-closure of $(a, b)$ equals $1$ when $a \ne 0$
and `IsRelPrime a b`. -/
theorem tStarOperation_coeIdeal_span_pair_eq_one {a b : R} (ha : a ≠ 0) (hab : IsRelPrime a b) :
    tStarOperation R K (Ideal.span {a, b} : Ideal R) = 1 := by
  have hfg : (((Ideal.span {a, b} : Ideal R) : FractionalIdeal R⁰ K) : Submodule R K).FG := by
    classical rw [coeIdeal_fg R⁰ (IsFractionRing.injective R K)]; exact ⟨{a, b}, by simp⟩
  rw [tStarOperation_def, StarOperation.finitary_apply_of_fg _ hfg, vStarOperation_apply,
    coeIdeal_span_pair_inv_eq_one ha hab, inv_one]

/-- Over a UFD $R$, $(a, b)$ is $t$-invertible when $a \ne 0$ and `IsRelPrime a b`. -/
theorem isStarInvertible_tStarOperation_coeIdeal_span_pair {a b : R} (ha : a ≠ 0)
    (hab : IsRelPrime a b) :
    (tStarOperation R K).IsStarInvertible (Ideal.span {a, b} : Ideal R) := by
  rw [StarOperation.isStarInvertible_iff, coeIdeal_span_pair_inv_eq_one ha hab, mul_one,
    tStarOperation_coeIdeal_span_pair_eq_one ha hab]

/-- Over a UFD $R$, $(a, b)$ is $v$-invertible when $a \ne 0$ and `IsRelPrime a b`. -/
theorem isStarInvertible_vStarOperation_coeIdeal_span_pair {a b : R} (ha : a ≠ 0)
    (hab : IsRelPrime a b) :
    (vStarOperation R K).IsStarInvertible (Ideal.span {a, b} : Ideal R) :=
  (isStarInvertible_tStarOperation_coeIdeal_span_pair ha hab).mono le_top

end UFDCoprime

section IntPolyWitness

/-- The maximal two-generated ideal $(2, X)$ in $\mathbb{Z}[X]$. -/
noncomputable def intPolyTwoXIdeal : Ideal (Polynomial ℤ) := Ideal.span {2, Polynomial.X}

/-- Definitional unfolding of `FractionalIdeal.intPolyTwoXIdeal`. -/
theorem intPolyTwoXIdeal_def : intPolyTwoXIdeal = Ideal.span {2, Polynomial.X} := by rfl

/-- The fractional ideal of $(2, X) \subset \mathbb{Z}[X]$ in `FractionRing (Polynomial ℤ)`. -/
noncomputable def intPolyTwoX : FractionalIdeal (Polynomial ℤ)⁰ (FractionRing (Polynomial ℤ)) :=
  (intPolyTwoXIdeal : FractionalIdeal (Polynomial ℤ)⁰ (FractionRing (Polynomial ℤ)))

/-- Definitional unfolding of `FractionalIdeal.intPolyTwoX`. -/
theorem intPolyTwoX_def : intPolyTwoX =
      (intPolyTwoXIdeal : FractionalIdeal (Polynomial ℤ)⁰ (FractionRing (Polynomial ℤ))) := by rfl

/-- The ideal $(2, X)$ in $\mathbb{Z}[X]$ is proper (`intPolyTwoXIdeal ≠ ⊤`). -/
theorem intPolyTwoXIdeal_ne_top : intPolyTwoXIdeal ≠ ⊤ := by
  intro h
  have h1 : (1 : Polynomial ℤ) ∈ Ideal.span {(2 : Polynomial ℤ), Polynomial.X} := by
    rw [← intPolyTwoXIdeal_def, h]; exact Submodule.mem_top
  obtain ⟨p, q, hpq⟩ := Ideal.mem_span_pair.mp h1
  have heval := congrArg (Polynomial.eval 0) hpq
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
    mul_zero, add_zero, Polynomial.eval_one] at heval
  omega

/-- The fractional ideal `intPolyTwoX` is distinct from $1$. -/
theorem intPolyTwoX_ne_one : intPolyTwoX ≠ 1 := by
  rw [intPolyTwoX_def, ne_eq, coeIdeal_eq_one, Ideal.one_eq_top]; exact intPolyTwoXIdeal_ne_top

private lemma two_ne_zero_intPoly : (2 : Polynomial ℤ) ≠ 0 := fun h ↦ by
  have heval := congrArg (Polynomial.eval 0) h; norm_num at heval

private lemma isRelPrime_two_X_intPoly : IsRelPrime (2 : Polynomial ℤ) Polynomial.X := by
  intro d hd2 hdX
  have hdeg : d.natDegree = 0 := by
    have hle := Polynomial.natDegree_le_of_dvd hd2 two_ne_zero_intPoly
    have hdeg2 : (2 : Polynomial ℤ).natDegree = 0 := by simp
    omega
  have hdC : d = Polynomial.C (d.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  obtain ⟨q, hXq⟩ := hdX
  have hcoeff : d.coeff 0 * q.coeff 1 = 1 := by
    have hc := congrArg (fun p : Polynomial ℤ ↦ p.coeff 1) (hdC ▸ hXq)
    simpa [Polynomial.coeff_C_mul] using hc.symm
  exact hdC ▸ (IsUnit.of_mul_eq_one (q.coeff 1) hcoeff).map Polynomial.C

/-- In `FractionRing (Polynomial ℤ)`, the dual of $(2, X)$ equals $1$. -/
theorem intPolyTwoX_inv : intPolyTwoX⁻¹ = 1 := by
  rw [intPolyTwoX_def, intPolyTwoXIdeal_def]
  exact coeIdeal_span_pair_inv_eq_one two_ne_zero_intPoly isRelPrime_two_X_intPoly

/-- In `FractionRing (Polynomial ℤ)`, the divisorial closure of $(2, X)$ equals $1$. -/
theorem vClosure_intPolyTwoX :
    vClosure (Polynomial ℤ) (FractionRing (Polynomial ℤ)) intPolyTwoX = 1 := by
  rw [intPolyTwoX_def, intPolyTwoXIdeal_def]
  exact vClosure_coeIdeal_span_pair_eq_one two_ne_zero_intPoly isRelPrime_two_X_intPoly

/-- In `FractionRing (Polynomial ℤ)`, the $t$-closure of $(2, X)$ equals $1$. -/
theorem tStarOperation_intPolyTwoX :
    tStarOperation (Polynomial ℤ) (FractionRing (Polynomial ℤ)) intPolyTwoX = 1 := by
  rw [intPolyTwoX_def, intPolyTwoXIdeal_def]
  exact tStarOperation_coeIdeal_span_pair_eq_one two_ne_zero_intPoly isRelPrime_two_X_intPoly

/-- Negative divisoriality witness: $(2, X) \subset \mathbb{Z}[X]$ is not divisorial. -/
theorem not_isDivisorial_intPolyTwoX : ¬ IsDivisorial intPolyTwoX := by
  rw [isDivisorial_iff_vClosure_eq, vClosure_intPolyTwoX]; exact intPolyTwoX_ne_one.symm

/-- Negative $t$-closedness witness: $(2, X) \subset \mathbb{Z}[X]$ is not $t$-closed. -/
theorem not_isTClosed_intPolyTwoX : ¬ IsTClosed intPolyTwoX := by
  rw [isTClosed_iff, tStarOperation_intPolyTwoX]; exact intPolyTwoX_ne_one.symm

/-- Negative invertibility witness: $(2, X) \subset \mathbb{Z}[X]$ is not invertible. -/
theorem not_isUnit_intPolyTwoX : ¬ IsUnit intPolyTwoX := fun h ↦ by
  have hmul : intPolyTwoX * intPolyTwoX⁻¹ = 1 := (mul_inv_cancel_iff_isUnit _).mpr h
  rw [intPolyTwoX_inv, mul_one] at hmul; exact intPolyTwoX_ne_one hmul

/-- Negative $\bot$-invertibility witness: $(2, X) \subset \mathbb{Z}[X]$ is not
$\bot$-invertible. -/
theorem not_isStarInvertible_bot_intPolyTwoX :
    ¬ (⊥ : StarOperation (Polynomial ℤ) (FractionRing (Polynomial ℤ))).IsStarInvertible
      intPolyTwoX := by
  rw [StarOperation.isStarInvertible_bot_iff]; exact not_isUnit_intPolyTwoX

/-- Positive $t$-invertibility witness: $(2, X) \subset \mathbb{Z}[X]$ is $t$-invertible. -/
theorem isStarInvertible_tStarOperation_intPolyTwoX :
    (tStarOperation (Polynomial ℤ) (FractionRing (Polynomial ℤ))).IsStarInvertible intPolyTwoX := by
  rw [intPolyTwoX_def, intPolyTwoXIdeal_def]
  exact isStarInvertible_tStarOperation_coeIdeal_span_pair
    two_ne_zero_intPoly isRelPrime_two_X_intPoly

/-- Positive $v$-invertibility witness: $(2, X) \subset \mathbb{Z}[X]$ is $v$-invertible. -/
theorem isStarInvertible_vStarOperation_intPolyTwoX :
    (vStarOperation (Polynomial ℤ) (FractionRing (Polynomial ℤ))).IsStarInvertible intPolyTwoX := by
  rw [intPolyTwoX_def, intPolyTwoXIdeal_def]
  exact isStarInvertible_vStarOperation_coeIdeal_span_pair
    two_ne_zero_intPoly isRelPrime_two_X_intPoly

/-- Strict separation of star operations over $\mathbb{Z}[X]$: $\bot < t$. -/
theorem bot_lt_tStarOperation_intPolyTwoX :
    (⊥ : StarOperation (Polynomial ℤ) (FractionRing (Polynomial ℤ))) <
      tStarOperation (Polynomial ℤ) (FractionRing (Polynomial ℤ)) :=
  bot_le.lt_of_ne fun h ↦ intPolyTwoX_ne_one <| by
    simpa only [StarOperation.bot_apply, tStarOperation_intPolyTwoX] using
      DFunLike.congr_fun h intPolyTwoX

/-- Concrete nontriviality witness for `StarOperation` over $\mathbb{Z}[X]$. -/
instance instNontrivialStarOperationIntPoly :
    Nontrivial (StarOperation (Polynomial ℤ) (FractionRing (Polynomial ℤ))) :=
  ⟨⟨⊥, tStarOperation (Polynomial ℤ) (FractionRing (Polynomial ℤ)),
    bot_lt_tStarOperation_intPolyTwoX.ne⟩⟩

end IntPolyWitness

end FractionalIdeal
