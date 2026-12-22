module

public import PaperLib.RingTheory.RotaBaxter.Factorization
public import TauCeti.RingTheory.LaurentSeries.CoefficientDuality

/-!
# Polar–Holomorphic Decomposition, Weight $-1$ Rota–Baxter Operators, and Residue Duality

Additive, multiplicative, Rota–Baxter, and residue-duality structure of formal Laurent series at
integer exponent cutoffs $a \in \mathbb{Z}$ and at the origin $a = 0$:

1. **Cutoff projections**: $\pi_{< a}$ (`polarCutoffProj`) and $\pi_{\ge a}$ (`tailCutoffProj`) are
   orthogonal complementary $R$-linear idempotents splitting $V((X)) = P_a(V) \oplus U_a(V)$, with
   finite support in $[\mathrm{ord}(f), a)$.
2. **Mittag-Leffler quotients**: `toPowerSeriesLinearMap`, `polarToPolyLinearMap`, and
   `polyToPolarLinearMap` yield $R((X)) / U_0(R) \simeq_R R((X))_- \simeq_R R[Y]$ and
   $R((X)) \simeq_R R[Y] \times R\llbracket X \rrbracket$.
3. **Weight $-1$ Rota–Baxter and Yang–Baxter structure**: $R((X))_- \cdot R((X))_- \subseteq
   P_{-1}(R) \subseteq R((X))_-$, $U_0(R) \simeq_{\text{$R$-alg}} R\llbracket X \rrbracket$,
   `polarProj` and `integralProj` are weight-$-1$ Rota–Baxter operators, and `polarYangBaxter`
   satisfies involutive modified Yang–Baxter identities.
4. **Lagrangian residue duality**: $(R((X))_-)^\perp = R((X))_-$, $(U_0(R))^\perp = U_0(R)$, and
   $R\llbracket X \rrbracket \simeq_R \mathrm{Hom}_R(R((X))_-, R) \simeq_R \mathrm{Hom}_R(R[Y], R)$.

## Main declarations

- `polarCutoffProj`, `tailCutoffProj`, `polarCutoffSubmodule`, `polarProj`, `integralProj`,
  `polarSubmodule`
- `toPowerSeriesLinearMap`, `polarToPolyLinearMap`, `polyToPolarLinearMap`,
  `polarSubmoduleLinearEquivPoly`, `quotientLatticeZeroLinearEquivPolar`,
  `quotientLatticeZeroLinearEquivPoly`, `decompLinearEquiv`
- `polarNonUnitalSubsemiring`, `polarNonUnitalSubalgebra`, `polarNonUnitalSubring`,
  `latticeZeroSubalgebra`, `latticeZeroAlgEquivPowerSeries`
- `isRotaBaxterOperator_polarProj`, `polarRotaBaxterOperator`, `isRotaBaxterOperator_integralProj`,
  `integralRotaBaxterOperator`, `polarYangBaxter`, `isModifiedYangBaxter_polarYangBaxter`
- `residueForm_orthogonal_polarSubmodule`, `residueForm_orthogonal_lattice_zero`,
  `powerSeriesEquivDualPolar`, `powerSeriesEquivDualPoly`
-/

@[expose] public section

open HahnSeries
open scoped LaurentSeries PowerSeries Polynomial
namespace LaurentSeries

section CutoffSemiring
variable (R : Type*) {V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
/-- Lower truncation projection $\pi_{< a} : V((X)) \to_R V((X))$ retaining exponents $n < a$. -/
noncomputable def polarCutoffProj (a : ℤ) : HahnSeries ℤ V →ₗ[R] HahnSeries ℤ V :=
  HahnSeries.truncLTLinearMap R a

/-- Definitional unfolding of `polarCutoffProj` as `HahnSeries.truncLTLinearMap`. -/
lemma polarCutoffProj_def (a : ℤ) :
    polarCutoffProj R (V := V) a = HahnSeries.truncLTLinearMap R a := rfl

/-- Upper tail projection $\pi_{\ge a} : V((X)) \to_R V((X))$ retaining exponents $n \ge a$. -/
noncomputable def tailCutoffProj (a : ℤ) : HahnSeries ℤ V →ₗ[R] HahnSeries ℤ V where
  toFun f :=
    { coeff n := if a ≤ n then f.coeff n else 0
      isPWO_support' := Set.IsPWO.mono f.isPWO_support fun n hn ↦ by
        simp only [Function.mem_support, ne_eq] at hn ⊢
        split_ifs at hn <;> [exact hn; exact (hn rfl).elim] }
  map_add' f g := by
    ext n
    change (if a ≤ n then (f + g).coeff n else 0) =
      (if a ≤ n then f.coeff n else 0) + (if a ≤ n then g.coeff n else 0)
    rw [coeff_add]; split_ifs <;> simp only [add_zero]
  map_smul' r f := by
    ext n
    change (if a ≤ n then (r • f).coeff n else 0) = r • (if a ≤ n then f.coeff n else 0)
    rw [coeff_smul]; split_ifs <;> simp only [smul_zero]

/-- Definitional coefficient function of `tailCutoffProj`. -/
lemma tailCutoffProj_def (a : ℤ) (f : HahnSeries ℤ V) :
    (tailCutoffProj R a f).coeff = fun n ↦ if a ≤ n then f.coeff n else 0 := rfl

variable (V) in
/-- The $a$-cutoff polar submodule $P_a(V) = \{f \mid \forall n \ge a,\; [X^n] f = 0\}$. -/
def polarCutoffSubmodule (a : ℤ) : Submodule R (HahnSeries ℤ V) where
  carrier := {f | ∀ n ≥ a, f.coeff n = 0}
  add_mem' hf hg n hn := by rw [coeff_add, hf n hn, hg n hn, add_zero]
  zero_mem' _ _ := coeff_zero
  smul_mem' r f hf n hn := by rw [coeff_smul, hf n hn, smul_zero]

variable (V) in
/-- Underlying set of the $a$-cutoff polar submodule $P_a(V)$. -/
lemma polarCutoffSubmodule_def (a : ℤ) :
    (polarCutoffSubmodule R V a : Set (HahnSeries ℤ V)) = {f | ∀ n ≥ a, f.coeff n = 0} := rfl

/-- The polar (principal-part) projection $\pi_- := \pi_{< 0}$. -/
noncomputable def polarProj : HahnSeries ℤ V →ₗ[R] HahnSeries ℤ V := polarCutoffProj R 0

/-- Definitional unfolding of `polarProj` as `polarCutoffProj R 0`. -/
lemma polarProj_def : polarProj R (V := V) = polarCutoffProj R 0 := rfl

/-- The integral (holomorphic) projection $\pi_+ := \pi_{\ge 0}$. -/
noncomputable def integralProj : HahnSeries ℤ V →ₗ[R] HahnSeries ℤ V := tailCutoffProj R 0

/-- Definitional unfolding of `integralProj` as `tailCutoffProj R 0`. -/
lemma integralProj_def : integralProj R (V := V) = tailCutoffProj R 0 := rfl

variable (V) in
/-- The polar submodule $V((X))_- := P_0(V)$. -/
def polarSubmodule : Submodule R (HahnSeries ℤ V) := polarCutoffSubmodule R V 0

variable (V) in
/-- Definitional unfolding of `polarSubmodule` as `polarCutoffSubmodule R V 0`. -/
lemma polarSubmodule_def : polarSubmodule R V = polarCutoffSubmodule R V 0 := rfl
variable {R}
/-- Coefficient formula for the lower truncation projection $\pi_{< a}$. -/
@[simp, grind =] theorem coeff_polarCutoffProj (a : ℤ) (f : HahnSeries ℤ V) (n : ℤ) :
    (polarCutoffProj R a f).coeff n = if n < a then f.coeff n else 0 := rfl

/-- Below cutoff $a$, $\pi_{< a}(f)$ retains the coefficient $[X^n] f$. -/
theorem coeff_polarCutoffProj_of_lt {a n : ℤ} (h : n < a) (f : HahnSeries ℤ V) :
    (polarCutoffProj R a f).coeff n = f.coeff n := by rw [coeff_polarCutoffProj, ite_eq_left h]

/-- At or above cutoff $a$, $[X^n](\pi_{< a}(f)) = 0$. -/
theorem coeff_polarCutoffProj_of_le {a n : ℤ} (h : a ≤ n) (f : HahnSeries ℤ V) :
    (polarCutoffProj R a f).coeff n = 0 := ite_eq_right (not_lt.mpr h)

/-- Action of the lower truncation projection $\pi_{< a}$ on a single monomial $v X^n$. -/
@[simp, grind =] theorem polarCutoffProj_single (a n : ℤ) (v : V) :
    polarCutoffProj R a (single n v) = if n < a then single n v else 0 := by
  ext m; rw [coeff_polarCutoffProj]; split_ifs <;>
    [rfl; exact coeff_single_of_ne (by omega); exact (coeff_single_of_ne (by omega)).symm;
      exact coeff_zero.symm]

/-- Coefficient formula for the upper tail projection $\pi_{\ge a}$. -/
@[simp, grind =] theorem coeff_tailCutoffProj (a : ℤ) (f : HahnSeries ℤ V) (n : ℤ) :
    (tailCutoffProj R a f).coeff n = if a ≤ n then f.coeff n else 0 := rfl

/-- At or above cutoff $a$, $\pi_{\ge a}(f)$ retains the coefficient $[X^n] f$. -/
theorem coeff_tailCutoffProj_of_le {a n : ℤ} (h : a ≤ n) (f : HahnSeries ℤ V) :
    (tailCutoffProj R a f).coeff n = f.coeff n := by rw [coeff_tailCutoffProj, ite_eq_left h]

/-- Strictly below cutoff $a$, $[X^n](\pi_{\ge a}(f)) = 0$. -/
theorem coeff_tailCutoffProj_of_lt {a n : ℤ} (h : n < a) (f : HahnSeries ℤ V) :
    (tailCutoffProj R a f).coeff n = 0 := by rw [coeff_tailCutoffProj, ite_eq_right (not_le.mpr h)]

/-- Action of the upper tail projection $\pi_{\ge a}$ on a single monomial $v X^n$. -/
@[simp, grind =] theorem tailCutoffProj_single (a n : ℤ) (v : V) :
    tailCutoffProj R a (single n v) = if a ≤ n then single n v else 0 := by
  ext m; rw [coeff_tailCutoffProj]; split_ifs <;>
    [rfl; exact coeff_single_of_ne (by omega); exact (coeff_single_of_ne (by omega)).symm;
      exact coeff_zero.symm]

/-- Membership in $P_a(V)$ holds iff all coefficients at exponents $n \ge a$ vanish. -/
@[grind =] theorem mem_polarCutoffSubmodule_iff {a : ℤ} {f : HahnSeries ℤ V} :
    f ∈ polarCutoffSubmodule R V a ↔ ∀ n ≥ a, f.coeff n = 0 := Iff.rfl

/-- Every series in $P_a(V)$ has zero coefficients at all exponents $n \ge a$. -/
theorem coeff_eq_zero_of_mem_polarCutoffSubmodule {a n : ℤ} {f : HahnSeries ℤ V}
    (hf : f ∈ polarCutoffSubmodule R V a) (hn : a ≤ n) : f.coeff n = 0 := hf n hn

/-- A monomial $v X^n$ with $n < a$ lies in the $a$-cutoff polar submodule $P_a(V)$. -/
theorem single_mem_polarCutoffSubmodule {a n : ℤ} (h : n < a) (v : V) :
    single n v ∈ polarCutoffSubmodule R V a := fun _ hm ↦ coeff_single_of_ne (by omega)

/-- A monomial $v X^n$ lies in $P_a(V)$ iff $v = 0$ or $n < a$. -/
@[simp, grind =] theorem single_mem_polarCutoffSubmodule_iff {a n : ℤ} {v : V} :
    single n v ∈ polarCutoffSubmodule R V a ↔ v = 0 ∨ n < a := by
  refine ⟨fun h ↦ or_iff_not_imp_right.mpr fun hn ↦ ?_, ?_⟩
  · simpa only [coeff_single_same] using h n (not_lt.mp hn)
  · rintro (rfl | h)
    · rw [single_eq_zero]; exact Submodule.zero_mem _
    · exact single_mem_polarCutoffSubmodule h v

/-- The polar submodules $P_a(V)$ increase monotonically with the cutoff $a \in \mathbb{Z}$. -/
theorem polarCutoffSubmodule_mono : Monotone (polarCutoffSubmodule R V) :=
  fun _ _ hab _ hf n hn ↦ hf n (hab.trans hn)

/-- Coefficient formula for the polar projection $\pi_-$. -/
@[simp, grind =] theorem coeff_polarProj (f : HahnSeries ℤ V) (n : ℤ) :
    (polarProj R f).coeff n = if n < 0 then f.coeff n else 0 := rfl

/-- Action of the polar projection $\pi_-$ on a single monomial $v X^n$. -/
@[simp, grind =] theorem polarProj_single (n : ℤ) (v : V) :
    polarProj R (single n v) = if n < 0 then single n v else 0 := polarCutoffProj_single 0 n v

/-- Coefficient formula for the integral projection $\pi_+$. -/
@[simp, grind =] theorem coeff_integralProj (f : HahnSeries ℤ V) (n : ℤ) :
    (integralProj R f).coeff n = if 0 ≤ n then f.coeff n else 0 := rfl

/-- Action of the integral projection $\pi_+$ on a single monomial $v X^n$. -/
@[simp, grind =] theorem integralProj_single (n : ℤ) (v : V) :
    integralProj R (single n v) = if 0 ≤ n then single n v else 0 := tailCutoffProj_single 0 n v

/-- Membership in $V((X))_-$ holds iff all coefficients at exponents $n \ge 0$ vanish. -/
@[grind =] theorem mem_polarSubmodule_iff {f : HahnSeries ℤ V} :
    f ∈ polarSubmodule R V ↔ ∀ n ≥ 0, f.coeff n = 0 := Iff.rfl

/-- A strictly negative-exponent monomial $v X^n$ ($n < 0$) lies in $V((X))_-$. -/
theorem single_mem_polarSubmodule {n : ℤ} (h : n < 0) (v : V) :
    single n v ∈ polarSubmodule R V := single_mem_polarCutoffSubmodule h v

/-- A monomial $v X^n$ lies in $V((X))_-$ iff $v = 0$ or $n < 0$. -/
@[simp, grind =] theorem single_mem_polarSubmodule_iff {n : ℤ} {v : V} :
    single n v ∈ polarSubmodule R V ↔ v = 0 ∨ n < 0 := single_mem_polarCutoffSubmodule_iff

end CutoffSemiring

section ScalarMaps
variable (R : Type*) [Semiring R]
/-- Power-series extraction map $\rho_+ : R((X)) \to_R R\llbracket X \rrbracket$ sending $f$ to
$\sum_{k=0}^\infty ([X^k] f) X^k$. -/
noncomputable def toPowerSeriesLinearMap : R⸨X⸩ →ₗ[R] R⟦X⟧ where
  toFun f := PowerSeries.mk fun k : ℕ ↦ f.coeff (k : ℤ)
  map_add' f g := by ext k; simp only [PowerSeries.coeff_mk, coeff_add, map_add]
  map_smul' r f := by
    ext k; simp only [PowerSeries.coeff_mk, coeff_smul, RingHom.id_apply, PowerSeries.coeff_smul]

/-- Definitional formula for `toPowerSeriesLinearMap` via `PowerSeries.mk`. -/
lemma toPowerSeriesLinearMap_def (f : R⸨X⸩) :
    toPowerSeriesLinearMap R f = PowerSeries.mk fun k : ℕ ↦ f.coeff (k : ℤ) := rfl

private lemma sum_range_monomial_neg_succ_coeff (f : R⸨X⸩) (k : ℕ) :
    (∑ m ∈ Finset.range (-f.order).toNat,
        Polynomial.monomial m (f.coeff (-(m : ℤ) - 1))).coeff k = f.coeff (-(k : ℤ) - 1) := by
  rw [← Polynomial.lcoeff_apply, map_sum]; simp only [Polynomial.lcoeff_apply]
  by_cases hk : k < (-f.order).toNat
  · rw [Finset.sum_eq_single k (fun b _ hb ↦ Polynomial.coeff_monomial_of_ne _ (Ne.symm hb))
      (fun hk' ↦ absurd (Finset.mem_range.mpr hk) hk'), Polynomial.coeff_monomial_same]
  · rw [Finset.sum_eq_zero fun b hb ↦ Polynomial.coeff_monomial_of_ne _ ?_]
    · exact (coeff_eq_zero_of_lt_order (by omega)).symm
    · rw [Finset.mem_range] at hb; omega

/-- Principal-part polynomial extraction map $\rho_- : R((X)) \to_R R[X]$ sending $f$ to
$\sum_{k \ge 0} ([X^{-(k+1)}] f) X^k$. -/
noncomputable def polarToPolyLinearMap : R⸨X⸩ →ₗ[R] R[X] where
  toFun f := ∑ m ∈ Finset.range (-f.order).toNat,
    Polynomial.monomial m (f.coeff (-(m : ℤ) - 1))
  map_add' f g := by
    ext k; rw [Polynomial.coeff_add, sum_range_monomial_neg_succ_coeff R (f + g),
      sum_range_monomial_neg_succ_coeff R f, sum_range_monomial_neg_succ_coeff R g, coeff_add]
  map_smul' r f := by
    ext k; rw [AddMonoidAlgebra.coeff_smul_apply, sum_range_monomial_neg_succ_coeff R (r • f),
      sum_range_monomial_neg_succ_coeff R f, coeff_smul, RingHom.id_apply]

/-- Definitional finite-sum formula for `polarToPolyLinearMap`. -/
lemma polarToPolyLinearMap_def (f : R⸨X⸩) :
    polarToPolyLinearMap R f = ∑ m ∈ Finset.range (-f.order).toNat,
      Polynomial.monomial m (f.coeff (-(m : ℤ) - 1)) := rfl

/-- Polar polynomial embedding $\iota_- : R[X] \to_R R((X))$ sending $\sum_{k \ge 0} c_k X^k$ to
$\sum_{k \ge 0} c_k X^{-(k+1)}$. -/
noncomputable def polyToPolarLinearMap : R[X] →ₗ[R] R⸨X⸩ :=
  Polynomial.lsum fun k : ℕ ↦ single.linearMap (R := R) (-(k : ℤ) - 1)

/-- Definitional unfolding of `polyToPolarLinearMap` via `Polynomial.lsum`. -/
lemma polyToPolarLinearMap_def :
    polyToPolarLinearMap R =
      Polynomial.lsum fun k : ℕ ↦ single.linearMap (R := R) (-(k : ℤ) - 1) := rfl
variable {R}
/-- The $k$-th coefficient of $\rho_+(f)$ is $[X^k] f$. -/
@[simp, grind =] theorem coeff_toPowerSeriesLinearMap (f : R⸨X⸩) (k : ℕ) :
    PowerSeries.coeff k (toPowerSeriesLinearMap R f) = f.coeff (k : ℤ) := by
  rw [toPowerSeriesLinearMap_def, PowerSeries.coeff_mk]

/-- Action of $\rho_+$ on a single monomial $r X^n$. -/
@[simp, grind =] theorem toPowerSeriesLinearMap_single (n : ℤ) (r : R) :
    toPowerSeriesLinearMap R (single n r) =
      if 0 ≤ n then PowerSeries.monomial n.toNat r else 0 := by
  ext k; rw [coeff_toPowerSeriesLinearMap, coeff_single]; split_ifs with h1
  · subst h1; rw [PowerSeries.coeff_monomial, ite_eq_left (by omega)]
  · omega
  · exact (PowerSeries.coeff_monomial k n.toNat r ▸ ite_eq_right (by omega)).symm
  · exact (map_zero (PowerSeries.coeff k)).symm

/-- The $k$-th coefficient of $\rho_-(f)$ is $[X^{-(k+1)}] f$. -/
@[simp, grind =] theorem coeff_polarToPolyLinearMap (f : R⸨X⸩) (k : ℕ) :
    (polarToPolyLinearMap R f).coeff k = f.coeff (-(k : ℤ) - 1) :=
  sum_range_monomial_neg_succ_coeff R f k

/-- Action of $\rho_-$ on a single monomial $r X^n$. -/
@[simp, grind =] theorem polarToPolyLinearMap_single (n : ℤ) (r : R) :
    polarToPolyLinearMap R (single n r) =
      if n < 0 then Polynomial.monomial (-n - 1).toNat r else 0 := by
  ext k; rw [coeff_polarToPolyLinearMap, coeff_single]; split_ifs with h1
  · subst h1; rw [show (-(-(k : ℤ) - 1) - 1).toNat = k by omega, Polynomial.coeff_monomial_same]
  · omega
  · symm; exact Polynomial.coeff_monomial_of_ne r (by omega)
  · exact (Polynomial.coeff_zero k).symm

/-- Action of $\iota_-$ on a polynomial monomial $r X^k$. -/
@[simp, grind =] theorem polyToPolarLinearMap_monomial (k : ℕ) (r : R) :
    polyToPolarLinearMap R (Polynomial.monomial k r) = single (-(k : ℤ) - 1) r := by
  rw [polyToPolarLinearMap_def, Polynomial.lsum_apply, Polynomial.sum_monomial_index] <;>
    [rfl; exact map_zero _]

/-- Action of $\iota_-$ on a constant polynomial `Polynomial.C r`. -/
@[simp, grind =] theorem polyToPolarLinearMap_C (r : R) :
    polyToPolarLinearMap R (Polynomial.C r) = single (-1) r := by
  simp only [← Polynomial.monomial_zero_left, polyToPolarLinearMap_monomial, Nat.cast_zero,
    neg_zero, zero_sub]

/-- Action of $\iota_-$ on $X^k$, giving $X^{-(k+1)}$. -/
@[simp, grind =] theorem polyToPolarLinearMap_X_pow (k : ℕ) :
    polyToPolarLinearMap R (Polynomial.X ^ k) = single (-(k : ℤ) - 1) (1 : R) := by
  rw [← Polynomial.monomial_one_right_eq_X_pow, polyToPolarLinearMap_monomial]

/-- Action of $\iota_-$ on the polynomial indeterminate $X$, giving $X^{-2}$. -/
@[simp, grind =] theorem polyToPolarLinearMap_X :
    polyToPolarLinearMap R Polynomial.X = single (-2) (1 : R) := by
  rw [← pow_one Polynomial.X, polyToPolarLinearMap_X_pow]; congr 1

/-- Coefficient formula for the polar polynomial embedding $\iota_-(p)$. -/
@[simp, grind =] theorem coeff_polyToPolarLinearMap (p : R[X]) (n : ℤ) :
    (polyToPolarLinearMap R p).coeff n = if n < 0 then p.coeff (-n - 1).toNat else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, coeff_add, hp, hq]; split_ifs <;> simp only [Polynomial.coeff_add, add_zero]
  | monomial k r =>
    rw [polyToPolarLinearMap_monomial, coeff_single]
    by_cases hn : n = -(k : ℤ) - 1
    · subst hn; rw [ite_eq_left rfl, ite_eq_left (by omega),
        show (-(-(k : ℤ) - 1) - 1).toNat = k by omega, Polynomial.coeff_monomial_same]
    · rw [ite_eq_right hn]; split_ifs
      · symm; exact Polynomial.coeff_monomial_of_ne r (by omega)
      · rfl

/-- Every image of `polyToPolarLinearMap` belongs to the polar submodule `polarSubmodule R R`. -/
theorem polyToPolarLinearMap_mem_polarSubmodule (p : R[X]) :
    polyToPolarLinearMap R p ∈ polarSubmodule R R := fun n hn ↦ by
  rw [coeff_polyToPolarLinearMap, ite_eq_right (not_lt.mpr hn)]

/-- Left inverse identity $\rho_-(\iota_-(p)) = p$ for every polynomial $p \in R[X]$. -/
@[simp, grind =] theorem polarToPolyLinearMap_polyToPolarLinearMap (p : R[X]) :
    polarToPolyLinearMap R (polyToPolarLinearMap R p) = p := by
  ext k; rw [coeff_polarToPolyLinearMap, coeff_polyToPolarLinearMap, ite_eq_left (by omega),
    show (-(-(k : ℤ) - 1) - 1).toNat = k by omega]

/-- Composing $\iota_- \circ \rho_-$ recovers the polar projection $\pi_-$. -/
@[simp, grind =] theorem polyToPolarLinearMap_polarToPolyLinearMap (f : R⸨X⸩) :
    polyToPolarLinearMap R (polarToPolyLinearMap R f) = polarProj R f := by
  ext n; rw [coeff_polyToPolarLinearMap, coeff_polarProj]; split_ifs
  · rw [coeff_polarToPolyLinearMap, show -((-n - 1).toNat : ℤ) - 1 = n by omega]
  · rfl

/-- On $R((X))_-$, $\iota_- \circ \rho_-$ acts as the identity. -/
theorem polyToPolarLinearMap_polarToPolyLinearMap_of_mem {f : R⸨X⸩}
    (hf : f ∈ polarSubmodule R R) :
    polyToPolarLinearMap R (polarToPolyLinearMap R f) = f := by
  rw [polyToPolarLinearMap_polarToPolyLinearMap]; ext n; rw [coeff_polarProj]
  split_ifs with hn <;> [rfl; exact (hf n (not_lt.mp hn)).symm]

end ScalarMaps

section DirectSumSemiring

variable (R : Type*) {V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
/-- Pointwise additive decomposition $f = \pi_{< a}(f) + \pi_{\ge a}(f)$ at any cutoff $a$. -/
theorem polarCutoffProj_add_tailCutoffProj_apply (a : ℤ) (f : HahnSeries ℤ V) :
    polarCutoffProj R a f + tailCutoffProj R a f = f := by
  ext n; rw [coeff_add, coeff_polarCutoffProj, coeff_tailCutoffProj]
  rcases lt_or_ge n a with h | h
  · rw [ite_eq_left h, ite_eq_right (not_le.mpr h), add_zero]
  · rw [ite_eq_right (not_lt.mpr h), ite_eq_left h, zero_add]

/-- Operator identity $\pi_{< a} + \pi_{\ge a} = \mathrm{id}_{V((X))}$. -/
theorem polarCutoffProj_add_tailCutoffProj (a : ℤ) :
    polarCutoffProj R (V := V) a + tailCutoffProj R (V := V) a = LinearMap.id :=
  LinearMap.ext (polarCutoffProj_add_tailCutoffProj_apply R a)

/-- Pointwise idempotence $\pi_{< a}(\pi_{< a}(f)) = \pi_{< a}(f)$. -/
@[simp, grind =] theorem polarCutoffProj_polarCutoffProj (a : ℤ) (f : HahnSeries ℤ V) :
    polarCutoffProj R a (polarCutoffProj R a f) = polarCutoffProj R a f := by
  ext n; rw [coeff_polarCutoffProj, coeff_polarCutoffProj]; split_ifs <;> rfl

/-- The lower truncation projection $\pi_{< a}$ is idempotent under composition. -/
@[simp, grind =] theorem polarCutoffProj_comp_self (a : ℤ) :
    polarCutoffProj R (V := V) a ∘ₗ polarCutoffProj R (V := V) a = polarCutoffProj R a :=
  LinearMap.ext (polarCutoffProj_polarCutoffProj R a)

/-- $\pi_{< a}$ is an idempotent element of $\mathrm{End}_R(V((X)))$. -/
theorem isIdempotentElem_polarCutoffProj (a : ℤ) :
    IsIdempotentElem (polarCutoffProj R (V := V) a) := polarCutoffProj_comp_self R a

/-- Pointwise idempotence $\pi_{\ge a}(\pi_{\ge a}(f)) = \pi_{\ge a}(f)$. -/
@[simp, grind =] theorem tailCutoffProj_tailCutoffProj (a : ℤ) (f : HahnSeries ℤ V) :
    tailCutoffProj R a (tailCutoffProj R a f) = tailCutoffProj R a f := by
  ext n; rw [coeff_tailCutoffProj, coeff_tailCutoffProj]; split_ifs <;> rfl

/-- The upper tail projection $\pi_{\ge a}$ is idempotent under composition. -/
@[simp, grind =] theorem tailCutoffProj_comp_self (a : ℤ) :
    tailCutoffProj R (V := V) a ∘ₗ tailCutoffProj R (V := V) a = tailCutoffProj R a :=
  LinearMap.ext (tailCutoffProj_tailCutoffProj R a)

/-- $\pi_{\ge a}$ is an idempotent element of $\mathrm{End}_R(V((X)))$. -/
theorem isIdempotentElem_tailCutoffProj (a : ℤ) :
    IsIdempotentElem (tailCutoffProj R (V := V) a) := tailCutoffProj_comp_self R a

/-- Pointwise orthogonality $\pi_{< a}(\pi_{\ge a}(f)) = 0$. -/
@[simp, grind =] theorem polarCutoffProj_tailCutoffProj (a : ℤ) (f : HahnSeries ℤ V) :
    polarCutoffProj R a (tailCutoffProj R a f) = 0 := by
  ext n; rw [coeff_polarCutoffProj, coeff_tailCutoffProj, coeff_zero]
  split_ifs <;> first | omega | rfl

/-- Orthogonality $\pi_{< a} \circ \pi_{\ge a} = 0$. -/
@[simp, grind =] theorem polarCutoffProj_comp_tailCutoffProj (a : ℤ) :
    polarCutoffProj R (V := V) a ∘ₗ tailCutoffProj R (V := V) a = 0 :=
  LinearMap.ext (polarCutoffProj_tailCutoffProj R a)

/-- Pointwise orthogonality $\pi_{\ge a}(\pi_{< a}(f)) = 0$. -/
@[simp, grind =] theorem tailCutoffProj_polarCutoffProj (a : ℤ) (f : HahnSeries ℤ V) :
    tailCutoffProj R a (polarCutoffProj R a f) = 0 := by
  ext n; rw [coeff_tailCutoffProj, coeff_polarCutoffProj, coeff_zero]
  split_ifs <;> first | omega | rfl

/-- Orthogonality $\pi_{\ge a} \circ \pi_{< a} = 0$. -/
@[simp, grind =] theorem tailCutoffProj_comp_polarCutoffProj (a : ℤ) :
    tailCutoffProj R (V := V) a ∘ₗ polarCutoffProj R (V := V) a = 0 :=
  LinearMap.ext (tailCutoffProj_polarCutoffProj R a)

/-- The lower truncation $\pi_{< a}(f)$ belongs to $P_a(V)$. -/
theorem polarCutoffProj_mem_polarCutoffSubmodule (a : ℤ) (f : HahnSeries ℤ V) :
    polarCutoffProj R a f ∈ polarCutoffSubmodule R V a :=
  fun _ hn ↦ coeff_polarCutoffProj_of_le hn f

/-- $\pi_{< a}$ fixes every element of $P_a(V)$. -/
theorem polarCutoffProj_eq_self_of_mem {a : ℤ} {f : HahnSeries ℤ V}
    (hf : f ∈ polarCutoffSubmodule R V a) : polarCutoffProj R a f = f := by
  ext n; rw [coeff_polarCutoffProj]; split_ifs with hn <;> [rfl; exact (hf n (not_lt.mp hn)).symm]

/-- The upper tail $\pi_{\ge a}(f)$ belongs to the shifted lattice $U_a(V)$. -/
theorem tailCutoffProj_mem_lattice (a : ℤ) (f : HahnSeries ℤ V) :
    tailCutoffProj R a f ∈ TauCeti.LaurentSeries.lattice R V a :=
  TauCeti.LaurentSeries.mem_lattice_iff.mpr fun _ hn ↦ coeff_tailCutoffProj_of_lt hn f

/-- $\pi_{\ge a}$ fixes every element of the shifted lattice $U_a(V)$. -/
theorem tailCutoffProj_eq_self_of_mem {a : ℤ} {f : HahnSeries ℤ V}
    (hf : f ∈ TauCeti.LaurentSeries.lattice R V a) : tailCutoffProj R a f = f := by
  ext n; rw [coeff_tailCutoffProj]; split_ifs with hn
  · rfl
  · exact (TauCeti.LaurentSeries.coeff_eq_zero_of_mem_lattice hf (not_le.mp hn)).symm

/-- The image of $\pi_{< a}$ is the $a$-cutoff polar submodule $P_a(V)$. -/
@[simp, grind =] theorem range_polarCutoffProj (a : ℤ) :
    LinearMap.range (polarCutoffProj R (V := V) a) = polarCutoffSubmodule R V a := by
  ext f; exact ⟨fun ⟨g, hg⟩ ↦ hg ▸ polarCutoffProj_mem_polarCutoffSubmodule R a g,
    fun hf ↦ ⟨f, polarCutoffProj_eq_self_of_mem R hf⟩⟩

/-- The kernel of $\pi_{\ge a}$ is the $a$-cutoff polar submodule $P_a(V)$. -/
@[simp, grind =] theorem ker_tailCutoffProj (a : ℤ) :
    LinearMap.ker (tailCutoffProj R (V := V) a) = polarCutoffSubmodule R V a := by
  ext f; rw [LinearMap.mem_ker, mem_polarCutoffSubmodule_iff]
  refine ⟨fun h n hn ↦ ?_, fun h ↦ ?_⟩
  · have hn' := congrArg (fun s : HahnSeries ℤ V ↦ s.coeff n) h
    rwa [coeff_tailCutoffProj, ite_eq_left hn, coeff_zero] at hn'
  · ext n; rw [coeff_tailCutoffProj, coeff_zero]; split_ifs with hn <;> [exact h n hn; rfl]

/-- The image of $\pi_{\ge a}$ is the shifted Tate lattice $U_a(V)$. -/
@[simp, grind =] theorem range_tailCutoffProj (a : ℤ) :
    LinearMap.range (tailCutoffProj R (V := V) a) = TauCeti.LaurentSeries.lattice R V a := by
  ext f; exact ⟨fun ⟨g, hg⟩ ↦ hg ▸ tailCutoffProj_mem_lattice R a g,
    fun hf ↦ ⟨f, tailCutoffProj_eq_self_of_mem R hf⟩⟩

/-- The kernel of $\pi_{< a}$ is the shifted Tate lattice $U_a(V)$. -/
@[simp, grind =] theorem ker_polarCutoffProj (a : ℤ) :
    LinearMap.ker (polarCutoffProj R (V := V) a) = TauCeti.LaurentSeries.lattice R V a := by
  ext f; rw [LinearMap.mem_ker, TauCeti.LaurentSeries.mem_lattice_iff]
  refine ⟨fun h n hn ↦ ?_, fun h ↦ ?_⟩
  · have hn' := congrArg (fun s : HahnSeries ℤ V ↦ s.coeff n) h
    rwa [coeff_polarCutoffProj, ite_eq_left hn, coeff_zero] at hn'
  · ext n; rw [coeff_polarCutoffProj, coeff_zero]; split_ifs with hn <;> [exact h n hn; rfl]

/-- Internal direct-sum splitting $V((X)) = P_a(V) \oplus U_a(V)$. -/
theorem isCompl_polarCutoffSubmodule_lattice (a : ℤ) :
    IsCompl (polarCutoffSubmodule R V a) (TauCeti.LaurentSeries.lattice R V a) := by
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]; rintro f ⟨hfP, hfU⟩; rw [Submodule.mem_bot]; ext n
    rcases lt_or_ge n a with hn | hn
    · exact TauCeti.LaurentSeries.coeff_eq_zero_of_mem_lattice hfU hn
    · exact hfP n hn
  · rw [eq_top_iff]; intro f _; rw [← polarCutoffProj_add_tailCutoffProj_apply R a f]
    exact Submodule.add_mem_sup (polarCutoffProj_mem_polarCutoffSubmodule R a f)
      (tailCutoffProj_mem_lattice R a f)

/-- Specialization at $a = 0$: $\pi_- + \pi_+ = \mathrm{id}_{V((X))}$. -/
theorem polarProj_add_integralProj : polarProj R (V := V) + integralProj R (V := V) = .id :=
  polarCutoffProj_add_tailCutoffProj R 0

/-- Pointwise additive decomposition $f = \pi_-(f) + \pi_+(f)$ at $a = 0$. -/
theorem polarProj_add_integralProj_apply (f : HahnSeries ℤ V) :
    polarProj R f + integralProj R f = f := polarCutoffProj_add_tailCutoffProj_apply R 0 f

/-- Three-way additive decomposition $f = \pi_-(f) + ([X^0] f) X^0 + \pi_{\ge 1}(f)$ separating
negative, constant, and strictly positive exponents. -/
theorem polarProj_add_single_zero_add_tailCutoffProj_one (f : HahnSeries ℤ V) :
    polarProj R f + single 0 (f.coeff 0) + tailCutoffProj R 1 f = f := by
  ext n
  rw [coeff_add, coeff_add, coeff_polarProj, coeff_single, coeff_tailCutoffProj]
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · rw [ite_eq_left hn, ite_eq_right (ne_of_lt hn), ite_eq_right (by omega), add_zero, add_zero]
  · rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl, ite_eq_right (by omega), zero_add, add_zero]
  · rw [ite_eq_right (not_lt.mpr hn.le), ite_eq_right (ne_of_gt hn), ite_eq_left (by omega),
      add_zero, zero_add]

/-- Pointwise idempotence $\pi_-(\pi_-(f)) = \pi_-(f)$. -/
@[simp, grind =] theorem polarProj_polarProj (f : HahnSeries ℤ V) :
    polarProj R (polarProj R f) = polarProj R f := polarCutoffProj_polarCutoffProj R 0 f

/-- Composition idempotence $\pi_- \circ \pi_- = \pi_-$. -/
@[simp, grind =] theorem polarProj_comp_self :
    polarProj R (V := V) ∘ₗ polarProj R (V := V) = polarProj R := polarCutoffProj_comp_self R 0

/-- The polar projection $\pi_-$ is an idempotent element of $\mathrm{End}_R(V((X)))$. -/
theorem isIdempotentElem_polarProj : IsIdempotentElem (polarProj R (V := V)) :=
  isIdempotentElem_polarCutoffProj R 0

/-- Pointwise idempotence $\pi_+(\pi_+(f)) = \pi_+(f)$. -/
@[simp, grind =] theorem integralProj_integralProj (f : HahnSeries ℤ V) :
    integralProj R (integralProj R f) = integralProj R f := tailCutoffProj_tailCutoffProj R 0 f

/-- Composition idempotence $\pi_+ \circ \pi_+ = \pi_+$. -/
@[simp, grind =] theorem integralProj_comp_self :
    integralProj R (V := V) ∘ₗ integralProj R (V := V) = integralProj R :=
  tailCutoffProj_comp_self R 0

/-- The integral projection $\pi_+$ is an idempotent element of $\mathrm{End}_R(V((X)))$. -/
theorem isIdempotentElem_integralProj : IsIdempotentElem (integralProj R (V := V)) :=
  isIdempotentElem_tailCutoffProj R 0

/-- Pointwise orthogonality $\pi_-(\pi_+(f)) = 0$. -/
@[simp, grind =] theorem polarProj_integralProj (f : HahnSeries ℤ V) :
    polarProj R (integralProj R f) = 0 := polarCutoffProj_tailCutoffProj R 0 f

/-- Composition orthogonality $\pi_- \circ \pi_+ = 0$. -/
@[simp, grind =] theorem polarProj_comp_integralProj :
    polarProj R (V := V) ∘ₗ integralProj R (V := V) = 0 :=
  polarCutoffProj_comp_tailCutoffProj R 0

/-- Pointwise orthogonality $\pi_+(\pi_-(f)) = 0$. -/
@[simp, grind =] theorem integralProj_polarProj (f : HahnSeries ℤ V) :
    integralProj R (polarProj R f) = 0 := tailCutoffProj_polarCutoffProj R 0 f

/-- Composition orthogonality $\pi_+ \circ \pi_- = 0$. -/
@[simp, grind =] theorem integralProj_comp_polarProj :
    integralProj R (V := V) ∘ₗ polarProj R (V := V) = 0 :=
  tailCutoffProj_comp_polarCutoffProj R 0

/-- The image of $\pi_-$ is the polar submodule $V((X))_-$. -/
@[simp, grind =] theorem range_polarProj :
    LinearMap.range (polarProj R (V := V)) = polarSubmodule R V := range_polarCutoffProj R 0

/-- The kernel of $\pi_+$ is the polar submodule $V((X))_-$. -/
@[simp, grind =] theorem ker_integralProj :
    LinearMap.ker (integralProj R (V := V)) = polarSubmodule R V := ker_tailCutoffProj R 0

/-- The image of $\pi_+$ is the integral lattice $U_0(V)$. -/
@[simp, grind =] theorem range_integralProj :
    LinearMap.range (integralProj R (V := V)) = TauCeti.LaurentSeries.lattice R V 0 :=
  range_tailCutoffProj R 0

/-- The kernel of $\pi_-$ is the integral lattice $U_0(V)$. -/
@[simp, grind =] theorem ker_polarProj :
    LinearMap.ker (polarProj R (V := V)) = TauCeti.LaurentSeries.lattice R V 0 :=
  ker_polarCutoffProj R 0

/-- Internal direct-sum splitting $V((X)) = V((X))_- \oplus U_0(V)$ at $a = 0$. -/
theorem isCompl_polarSubmodule_lattice_zero :
    IsCompl (polarSubmodule R V) (TauCeti.LaurentSeries.lattice R V 0) :=
  isCompl_polarCutoffSubmodule_lattice R 0
variable {R}
/-- Every series $f \in P_a(V)$ has support contained in $[\mathrm{ord}_{\mathbb{Z}}(f), a) \cap
\mathbb{Z}$. -/
theorem support_subset_Ico_of_mem_polarCutoffSubmodule {a : ℤ} {f : HahnSeries ℤ V}
    (hf : f ∈ polarCutoffSubmodule R V a) : f.support ⊆ (Finset.Ico f.order a : Set ℤ) := by
  intro n hn; rw [Finset.mem_coe, Finset.mem_Ico]
  refine ⟨order_le_of_coeff_ne_zero hn, ?_⟩; by_contra hna; exact hn (hf n (not_lt.mp hna))

/-- Every series $f \in P_a(V)$ has finite support. -/
theorem support_finite_of_mem_polarCutoffSubmodule {a : ℤ} {f : HahnSeries ℤ V}
    (hf : f ∈ polarCutoffSubmodule R V a) : f.support.Finite :=
  (Finset.finite_toSet (Finset.Ico f.order a)).subset
    (support_subset_Ico_of_mem_polarCutoffSubmodule hf)

/-- Every series $f \in P_a(V)$ equals the finite monomial sum
$\sum_{m \in [\mathrm{ord}_{\mathbb{Z}}(f), a)} ([X^m] f) X^m$. -/
theorem eq_sum_Ico_of_mem_polarCutoffSubmodule {a : ℤ} {f : HahnSeries ℤ V}
    (hf : f ∈ polarCutoffSubmodule R V a) :
    f = ∑ m ∈ Finset.Ico f.order a, single m (f.coeff m) := by
  ext n; rw [coeff_sum]
  by_cases hn : n ∈ Finset.Ico f.order a
  · rw [Finset.sum_eq_single n (fun m _ hm ↦ coeff_single_of_ne (Ne.symm hm))
      (fun hn' ↦ absurd hn hn'), coeff_single_same]
  · rw [Finset.sum_eq_zero]
    · rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hn
      exact hn.elim coeff_eq_zero_of_lt_order (hf n)
    · intro m hm; exact coeff_single_of_ne fun hnm ↦ hn (hnm ▸ hm)

end DirectSumSemiring

section ScalarSplittingAndQuotients

variable (R : Type*) [Semiring R]
/-- Extracting the power-series part of an embedded power series recovers $g$:
$\rho_+(\iota_+(g)) = g$. -/
@[simp, grind =] theorem toPowerSeriesLinearMap_coe (g : R⟦X⟧) :
    toPowerSeriesLinearMap R (g : R⸨X⸩) = g := by
  ext k; rw [coeff_toPowerSeriesLinearMap, coeff_coe_powerSeries]

/-- Coercing the extracted power series back into $R((X))$ recovers $\iota_+(\rho_+(f)) =
\pi_+(f)$. -/
@[simp, grind =] theorem coe_toPowerSeriesLinearMap_eq_integralProj (f : R⸨X⸩) :
    ((toPowerSeriesLinearMap R f : R⟦X⟧) : R⸨X⸩) = integralProj R f := by
  ext n; rw [PowerSeries.coeff_coe, coeff_integralProj]
  rcases lt_or_ge n 0 with hn | hn
  · rw [ite_eq_left hn, ite_eq_right (not_le.mpr hn)]
  · rw [ite_eq_right (not_lt.mpr hn), ite_eq_left hn, coeff_toPowerSeriesLinearMap,
      Int.natCast_natAbs, abs_of_nonneg hn]

/-- The polar projection $\pi_-$ annihilates every coerced formal power series. -/
@[simp, grind =]
theorem polarProj_coe_powerSeries (g : R⟦X⟧) : polarProj R (g : R⸨X⸩) = 0 := by
  ext n; rw [coeff_polarProj, coeff_zero]
  split_ifs with hn <;> [rw [PowerSeries.coeff_coe, ite_eq_left hn]; rfl]

/-- The integral projection $\pi_+$ fixes every coerced formal power series. -/
@[simp, grind =] theorem integralProj_coe_powerSeries (g : R⟦X⟧) :
    integralProj R (g : R⸨X⸩) = (g : R⸨X⸩) := by
  rw [← coe_toPowerSeriesLinearMap_eq_integralProj, toPowerSeriesLinearMap_coe]

/-- The principal-part polynomial extraction map $\rho_-$ vanishes on coerced power series. -/
@[simp, grind =] theorem polarToPolyLinearMap_coe_powerSeries (g : R⟦X⟧) :
    polarToPolyLinearMap R (g : R⸨X⸩) = 0 := by
  ext k; rw [coeff_polarToPolyLinearMap, PowerSeries.coeff_coe, ite_eq_left (by omega),
    Polynomial.coeff_zero]

/-- Canonical $R$-linear isomorphism $R((X))_- \simeq_R R[X]$ between the polar submodule and
polynomials. -/
noncomputable def polarSubmoduleLinearEquivPoly : polarSubmodule R R ≃ₗ[R] R[X] where
  toFun f := polarToPolyLinearMap R f.val
  invFun p := ⟨polyToPolarLinearMap R p, polyToPolarLinearMap_mem_polarSubmodule p⟩
  left_inv f := Subtype.ext (polyToPolarLinearMap_polarToPolyLinearMap_of_mem f.property)
  right_inv p := polarToPolyLinearMap_polyToPolarLinearMap p
  map_add' f g := map_add (polarToPolyLinearMap R) f.val g.val
  map_smul' r f := map_smul (polarToPolyLinearMap R) r f.val

/-- Underlying linear map of `polarSubmoduleLinearEquivPoly`. -/
lemma polarSubmoduleLinearEquivPoly_def :
    (polarSubmoduleLinearEquivPoly R).toLinearMap =
      (polarToPolyLinearMap R).comp (polarSubmodule R R).subtype := rfl

/-- Forward evaluation of `polarSubmoduleLinearEquivPoly`. -/
@[simp, grind =] theorem polarSubmoduleLinearEquivPoly_apply (f : polarSubmodule R R) :
    polarSubmoduleLinearEquivPoly R f = polarToPolyLinearMap R f.val := rfl

/-- Coercion to $R((X))$ of the inverse of `polarSubmoduleLinearEquivPoly`. -/
@[simp, grind =] theorem coe_polarSubmoduleLinearEquivPoly_symm_apply (p : R[X]) :
    ((polarSubmoduleLinearEquivPoly R).symm p : R⸨X⸩) = polyToPolarLinearMap R p := rfl

/-- Canonical $R$-linear decomposition $R((X)) \simeq_R R[X] \times R\llbracket X \rrbracket$
sending $f$ to $(\rho_-(f), \rho_+(f))$. -/
noncomputable def decompLinearEquiv : R⸨X⸩ ≃ₗ[R] R[X] × R⟦X⟧ where
  toFun f := (polarToPolyLinearMap R f, toPowerSeriesLinearMap R f)
  invFun pg := polyToPolarLinearMap R pg.1 + (pg.2 : R⸨X⸩)
  left_inv f := by
    dsimp only
    rw [polyToPolarLinearMap_polarToPolyLinearMap, coe_toPowerSeriesLinearMap_eq_integralProj,
      polarProj_add_integralProj_apply]
  right_inv := fun ⟨p, g⟩ ↦ Prod.ext
    (by dsimp only; rw [map_add, polarToPolyLinearMap_polyToPolarLinearMap,
          polarToPolyLinearMap_coe_powerSeries, add_zero])
    (by dsimp only; rw [map_add, toPowerSeriesLinearMap_coe]
        suffices toPowerSeriesLinearMap R (polyToPolarLinearMap R p) = 0 by rw [this, zero_add]
        ext k; rw [coeff_toPowerSeriesLinearMap, coeff_polyToPolarLinearMap,
          ite_eq_right (by omega), map_zero])
  map_add' f g := Prod.ext (map_add _ f g) (map_add _ f g)
  map_smul' r f := Prod.ext (map_smul _ r f) (map_smul _ r f)

/-- Underlying linear map of `decompLinearEquiv` as the product of $\rho_-$ and $\rho_+$. -/
lemma decompLinearEquiv_def :
    (decompLinearEquiv R).toLinearMap =
      (polarToPolyLinearMap R).prod (toPowerSeriesLinearMap R) := rfl

/-- Forward evaluation of `decompLinearEquiv`. -/
@[simp, grind =] theorem decompLinearEquiv_apply (f : R⸨X⸩) :
    decompLinearEquiv R f = (polarToPolyLinearMap R f, toPowerSeriesLinearMap R f) := rfl

/-- Inverse evaluation of `decompLinearEquiv`. -/
@[simp, grind =] theorem decompLinearEquiv_symm_apply (pg : R[X] × R⟦X⟧) :
    (decompLinearEquiv R).symm pg = polyToPolarLinearMap R pg.1 + (pg.2 : R⸨X⸩) := rfl

end ScalarSplittingAndQuotients

section MittagLefflerQuotients

variable (R : Type*) [Ring R]
/-- Mittag-Leffler quotient isomorphism $R((X)) / U_0(R) \simeq_R R((X))_-$ identifying cosets
modulo power series with principal parts. -/
noncomputable def quotientLatticeZeroLinearEquivPolar :
    (R⸨X⸩ ⧸ TauCeti.LaurentSeries.lattice R R 0) ≃ₗ[R] polarSubmodule R R :=
  (TauCeti.LaurentSeries.lattice R R 0).quotientEquivOfIsCompl (polarSubmodule R R)
    (isCompl_polarSubmodule_lattice_zero R).symm

/-- Forward evaluation of `quotientLatticeZeroLinearEquivPolar` on a coset $[f]$ yields
$\pi_-(f)$. -/
@[simp, grind =] theorem coe_quotientLatticeZeroLinearEquivPolar_mk (f : R⸨X⸩) :
    ((quotientLatticeZeroLinearEquivPolar R
      (Submodule.Quotient.mk f)) : R⸨X⸩) = polarProj R f := by
  have hp : polarProj R f ∈ polarSubmodule R R := polarCutoffProj_mem_polarCutoffSubmodule R 0 f
  have hi : integralProj R f ∈ TauCeti.LaurentSeries.lattice R R 0 :=
    tailCutoffProj_mem_lattice R 0 f
  rw [quotientLatticeZeroLinearEquivPolar, Submodule.quotientEquivOfIsCompl_apply_mk,
    Submodule.coe_projectionOnto_apply]
  conv_lhs => rw [← polarProj_add_integralProj_apply R f]
  rw [map_add, Submodule.projection_apply_of_mem_left _ hp,
    Submodule.projection_apply_of_mem_right _ hi, add_zero]

/-- Inverse evaluation of `quotientLatticeZeroLinearEquivPolar` sends $f \in R((X))_-$ to its
coset $[f]$. -/
@[simp, grind =] theorem quotientLatticeZeroLinearEquivPolar_symm_apply (f : polarSubmodule R R) :
    (quotientLatticeZeroLinearEquivPolar R).symm f = Submodule.Quotient.mk f.val := rfl

/-- Mittag-Leffler quotient isomorphism $R((X)) / U_0(R) \simeq_R R[X]$. -/
noncomputable def quotientLatticeZeroLinearEquivPoly :
    (R⸨X⸩ ⧸ TauCeti.LaurentSeries.lattice R R 0) ≃ₗ[R] R[X] :=
  (quotientLatticeZeroLinearEquivPolar R).trans (polarSubmoduleLinearEquivPoly R)

/-- Definitional factorization of `quotientLatticeZeroLinearEquivPoly`. -/
lemma quotientLatticeZeroLinearEquivPoly_def :
    quotientLatticeZeroLinearEquivPoly R =
      (quotientLatticeZeroLinearEquivPolar R).trans (polarSubmoduleLinearEquivPoly R) := rfl

/-- Forward evaluation of `quotientLatticeZeroLinearEquivPoly` on a coset $[f]$ yields
$\rho_-(f)$. -/
@[simp, grind =] theorem quotientLatticeZeroLinearEquivPoly_mk (f : R⸨X⸩) :
    quotientLatticeZeroLinearEquivPoly R (Submodule.Quotient.mk f) = polarToPolyLinearMap R f := by
  ext k; rw [quotientLatticeZeroLinearEquivPoly_def, LinearEquiv.trans_apply,
    polarSubmoduleLinearEquivPoly_apply, coe_quotientLatticeZeroLinearEquivPolar_mk,
    coeff_polarToPolyLinearMap, coeff_polarProj, ite_eq_left (by omega), coeff_polarToPolyLinearMap]

/-- Inverse evaluation of `quotientLatticeZeroLinearEquivPoly` sends $p \in R[X]$ to
$[\iota_-(p)]$. -/
@[simp, grind =] theorem quotientLatticeZeroLinearEquivPoly_symm_apply (p : R[X]) :
    (quotientLatticeZeroLinearEquivPoly R).symm p =
      Submodule.Quotient.mk (polyToPolarLinearMap R p) := rfl

end MittagLefflerQuotients

section PolarMultiplicativeSemiring

variable {R : Type*} [Semiring R]
/-- Sharp pole-order shift: $f, g \in R((X))_- \implies f g \in P_{-1}(R)$. -/
theorem mul_mem_polarCutoffSubmodule_neg_one {f g : R⸨X⸩}
    (hf : f ∈ polarSubmodule R R) (hg : g ∈ polarSubmodule R R) :
    f * g ∈ polarCutoffSubmodule R R (-1) := by
  intro n hn; by_contra hne
  obtain ⟨i, hi, j, hj, hij⟩ := Set.mem_add.mp (HahnSeries.support_mul_subset hne)
  have hi0 : i < 0 := by by_contra hi'; exact hi (hf i (not_lt.mp hi'))
  have hj0 : j < 0 := by by_contra hj'; exact hj (hg j (not_lt.mp hj'))
  omega

/-- The polar submodule $R((X))_-$ is closed under multiplication. -/
theorem mul_mem_polarSubmodule {f g : R⸨X⸩}
    (hf : f ∈ polarSubmodule R R) (hg : g ∈ polarSubmodule R R) :
    f * g ∈ polarSubmodule R R :=
  polarCutoffSubmodule_mono (by omega : (-1 : ℤ) ≤ 0)
    (mul_mem_polarCutoffSubmodule_neg_one hf hg)

variable (R) in
/-- The polar part $R((X))_-$ as a `NonUnitalSubsemiring`. -/
def polarNonUnitalSubsemiring : NonUnitalSubsemiring R⸨X⸩ where
  toAddSubmonoid := (polarSubmodule R R).toAddSubmonoid
  mul_mem' hf hg := mul_mem_polarSubmodule hf hg

variable (R) in
/-- Underlying additive submonoid of `polarNonUnitalSubsemiring`. -/
lemma polarNonUnitalSubsemiring_def :
    (polarNonUnitalSubsemiring R).toAddSubmonoid = (polarSubmodule R R).toAddSubmonoid := rfl

/-- Membership in `polarNonUnitalSubsemiring` holds iff all coefficients at $n \ge 0$ vanish. -/
@[simp, grind =] theorem mem_polarNonUnitalSubsemiring_iff {f : R⸨X⸩} :
    f ∈ polarNonUnitalSubsemiring R ↔ ∀ n ≥ 0, f.coeff n = 0 := Iff.rfl

/-- Over any nontrivial semiring $R$, $R((X))_-$ has no left multiplicative identity element. -/
theorem not_exists_mul_one_mem_polarSubmodule [Nontrivial R] :
    ¬ ∃ e ∈ polarSubmodule R R, ∀ f ∈ polarSubmodule R R, e * f = f := by
  rintro ⟨e, he, hmul⟩
  have hx := single_mem_polarSubmodule (R := R) (by omega : (-1 : ℤ) < 0) (1 : R)
  have heq := congrArg (fun s : R⸨X⸩ ↦ s.coeff (-1)) (hmul _ hx)
  have hzero : (e * single (-1 : ℤ) (1 : R)).coeff (-1) = 0 :=
    coeff_eq_zero_of_mem_polarCutoffSubmodule (mul_mem_polarCutoffSubmodule_neg_one he hx) le_rfl
  rw [hzero, coeff_single_same] at heq; exact one_ne_zero heq.symm

end PolarMultiplicativeSemiring

section PolarSubalgebraAndSubring

/-- Over a commutative semiring $R$, $R((X))_-$ forms a `NonUnitalSubalgebra` of $R((X))$. -/
def polarNonUnitalSubalgebra (R : Type*) [CommSemiring R] : NonUnitalSubalgebra R R⸨X⸩ where
  toNonUnitalSubsemiring := polarNonUnitalSubsemiring R
  smul_mem' r _ hf := (polarSubmodule R R).smul_mem r hf

/-- Underlying non-unital subsemiring of `polarNonUnitalSubalgebra`. -/
lemma polarNonUnitalSubalgebra_def (R : Type*) [CommSemiring R] :
    (polarNonUnitalSubalgebra R).toNonUnitalSubsemiring = polarNonUnitalSubsemiring R := rfl

/-- Membership in `polarNonUnitalSubalgebra` holds iff all coefficients at $n \ge 0$ vanish. -/
@[simp, grind =]
theorem mem_polarNonUnitalSubalgebra_iff {R : Type*} [CommSemiring R] {f : R⸨X⸩} :
    f ∈ polarNonUnitalSubalgebra R ↔ ∀ n ≥ 0, f.coeff n = 0 := Iff.rfl

/-- Underlying submodule of `polarNonUnitalSubalgebra` is `polarSubmodule R R`. -/
@[simp, grind =] theorem polarNonUnitalSubalgebra_toSubmodule (R : Type*) [CommSemiring R] :
    (polarNonUnitalSubalgebra R).toSubmodule = polarSubmodule R R := rfl

/-- Over a ring $R$, $R((X))_-$ forms a `NonUnitalSubring` of $R((X))$. -/
def polarNonUnitalSubring (R : Type*) [Ring R] : NonUnitalSubring R⸨X⸩ where
  toNonUnitalSubsemiring := polarNonUnitalSubsemiring R
  neg_mem' hf := (polarSubmodule R R).neg_mem hf

/-- Underlying non-unital subsemiring of `polarNonUnitalSubring`. -/
lemma polarNonUnitalSubring_def (R : Type*) [Ring R] :
    (polarNonUnitalSubring R).toNonUnitalSubsemiring = polarNonUnitalSubsemiring R := rfl

/-- Membership in `polarNonUnitalSubring` holds iff all coefficients at $n \ge 0$ vanish. -/
@[simp, grind =] theorem mem_polarNonUnitalSubring_iff {R : Type*} [Ring R] {f : R⸨X⸩} :
    f ∈ polarNonUnitalSubring R ↔ ∀ n ≥ 0, f.coeff n = 0 := Iff.rfl

end PolarSubalgebraAndSubring

section HolomorphicSubalgebra

variable (R : Type*) [CommSemiring R]
/-- The integral lattice $U_0(R)$ packaged as a unital $R$-subalgebra of $R((X))$. -/
noncomputable def latticeZeroSubalgebra : Subalgebra R R⸨X⸩ where
  carrier := (TauCeti.LaurentSeries.lattice R R 0 : Set R⸨X⸩)
  add_mem' {f g} hf hg := (TauCeti.LaurentSeries.lattice R R 0).add_mem hf hg
  mul_mem' {f g} hf hg := by
    have hmul := TauCeti.LaurentSeries.mul_mem_lattice (a := 0) (b := 0) hf hg
    rwa [add_zero] at hmul
  algebraMap_mem' r := by
    rw [SetLike.mem_coe, TauCeti.LaurentSeries.mem_lattice_iff]; intro n hn
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_apply, coeff_single_of_ne (by omega)]
variable {R}
/-- Membership in `latticeZeroSubalgebra R` coincides with membership in $U_0(R)$. -/
@[simp, grind =] theorem mem_latticeZeroSubalgebra_iff {f : R⸨X⸩} :
    f ∈ latticeZeroSubalgebra R ↔ f ∈ TauCeti.LaurentSeries.lattice R R 0 := Iff.rfl

/-- Underlying set of `latticeZeroSubalgebra R` is the integral lattice $U_0(R)$. -/
@[simp, grind =] theorem coe_latticeZeroSubalgebra :
    (latticeZeroSubalgebra R : Set R⸨X⸩) =
      (TauCeti.LaurentSeries.lattice R R 0 : Set R⸨X⸩) := rfl

/-- Every coerced formal power series lies in $U_0(R)$ (`latticeZeroSubalgebra R`). -/
theorem coe_powerSeries_mem_latticeZeroSubalgebra (p : R⟦X⟧) :
    (p : R⸨X⸩) ∈ latticeZeroSubalgebra R :=
  TauCeti.LaurentSeries.coe_powerSeries_mem_lattice_zero p

variable (R) in
/-- Unital $R$-algebra isomorphism $U_0(R) \simeq_{\text{$R$-alg}} R\llbracket X \rrbracket$. -/
noncomputable def latticeZeroAlgEquivPowerSeries : latticeZeroSubalgebra R ≃ₐ[R] R⟦X⟧ where
  toFun f := toPowerSeriesLinearMap R f.val
  invFun p := ⟨(p : R⸨X⸩), coe_powerSeries_mem_latticeZeroSubalgebra p⟩
  left_inv f := Subtype.ext <| by
    dsimp only; rw [coe_toPowerSeriesLinearMap_eq_integralProj, integralProj_def]
    exact tailCutoffProj_eq_self_of_mem R f.property
  right_inv p := toPowerSeriesLinearMap_coe R p
  map_mul' f g := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := R)
    rw [PowerSeries.coe_mul, coe_toPowerSeriesLinearMap_eq_integralProj,
      coe_toPowerSeriesLinearMap_eq_integralProj, coe_toPowerSeriesLinearMap_eq_integralProj,
      integralProj_def, tailCutoffProj_eq_self_of_mem R (f * g).property,
      tailCutoffProj_eq_self_of_mem R f.property, tailCutoffProj_eq_self_of_mem R g.property]; rfl
  map_add' f g := map_add (toPowerSeriesLinearMap R) f.val g.val
  map_smul' r f := by
    have hmul : toPowerSeriesLinearMap R
        ((algebraMap R (latticeZeroSubalgebra R) r * f).val) =
        toPowerSeriesLinearMap R (algebraMap R (latticeZeroSubalgebra R) r).val *
          toPowerSeriesLinearMap R f.val := by
      apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := R)
      rw [PowerSeries.coe_mul, coe_toPowerSeriesLinearMap_eq_integralProj,
        coe_toPowerSeriesLinearMap_eq_integralProj, coe_toPowerSeriesLinearMap_eq_integralProj,
        integralProj_def,
        tailCutoffProj_eq_self_of_mem R (algebraMap R (latticeZeroSubalgebra R) r * f).property,
        tailCutoffProj_eq_self_of_mem R (algebraMap R (latticeZeroSubalgebra R) r).property,
        tailCutoffProj_eq_self_of_mem R f.property]
      rfl
    have hcomm : toPowerSeriesLinearMap R (algebraMap R (latticeZeroSubalgebra R) r).val =
        algebraMap R R⟦X⟧ r := by
      ext k; simp only [coeff_toPowerSeriesLinearMap, Subalgebra.coe_algebraMap,
        HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C,
        HahnSeries.C_apply, coeff_single, Nat.cast_eq_zero, PowerSeries.coeff_C]
    rw [Algebra.smul_def, Algebra.smul_def, hmul, hcomm]

/-- Forward evaluation of `latticeZeroAlgEquivPowerSeries`. -/
@[simp, grind =] theorem latticeZeroAlgEquivPowerSeries_apply (f : latticeZeroSubalgebra R) :
    latticeZeroAlgEquivPowerSeries R f = toPowerSeriesLinearMap R f.val := rfl

/-- Coercion to $R((X))$ of the inverse of `latticeZeroAlgEquivPowerSeries`. -/
@[simp, grind =] theorem coe_latticeZeroAlgEquivPowerSeries_symm_apply (p : R⟦X⟧) :
    ((latticeZeroAlgEquivPowerSeries R).symm p : R⸨X⸩) = (p : R⸨X⸩) := rfl

end HolomorphicSubalgebra

section RotaBaxterAndYangBaxter

variable (R : Type*) [CommRing R]
/-- The polar projection $\pi_-$ is a Rota–Baxter operator of weight $-1$. -/
theorem isRotaBaxterOperator_polarProj :
    IsRotaBaxterOperator (-1 : R) (polarProj R (V := R)) := by
  rw [isRotaBaxterOperator_iff]; intro f g
  have hdiff : polarProj R f * g + f * polarProj R g + (-1 : R) • (f * g) =
      polarProj R f * polarProj R g - (f - polarProj R f) * (g - polarProj R g) := by
    rw [neg_one_smul]; ring
  rw [hdiff, map_sub]
  have h1 : polarProj R (polarProj R f * polarProj R g) = polarProj R f * polarProj R g :=
    polarCutoffProj_eq_self_of_mem R (mul_mem_polarSubmodule
      (polarCutoffProj_mem_polarCutoffSubmodule R 0 f)
      (polarCutoffProj_mem_polarCutoffSubmodule R 0 g))
  have h2 : polarProj R ((f - polarProj R f) * (g - polarProj R g)) = 0 := by
    have hsub : ∀ h : R⸨X⸩, h - polarProj R h = integralProj R h := fun h ↦
      sub_eq_of_eq_add' (polarProj_add_integralProj_apply R h).symm
    rw [hsub f, hsub g]
    have hmem : integralProj R f * integralProj R g ∈ LinearMap.ker (polarProj R (V := R)) := by
      rw [ker_polarProj R]
      have hmul := TauCeti.LaurentSeries.mul_mem_lattice (a := 0) (b := 0)
        (tailCutoffProj_mem_lattice R 0 f) (tailCutoffProj_mem_lattice R 0 g)
      rwa [add_zero] at hmul
    exact LinearMap.mem_ker.mp hmem
  rw [h1, h2, sub_zero]

/-- Bundled Rota–Baxter operator of weight $-1$ given by $\pi_-$ on $R((X))$. -/
noncomputable def polarRotaBaxterOperator : RotaBaxterOperator (-1 : R) R⸨X⸩ :=
  RotaBaxterOperator.ofIsRotaBaxterOperator (polarProj R) (isRotaBaxterOperator_polarProj R)

/-- Evaluation of `polarRotaBaxterOperator` agrees with `polarProj`. -/
@[simp, grind =] theorem polarRotaBaxterOperator_apply (f : R⸨X⸩) :
    polarRotaBaxterOperator R f = polarProj R f := rfl

/-- Underlying linear map of `polarRotaBaxterOperator` is `polarProj`. -/
@[simp, grind =] theorem toLinearMap_polarRotaBaxterOperator :
    (polarRotaBaxterOperator R).toLinearMap = polarProj R := rfl

/-- At weight $-1$, the Rota–Baxter conjugate of $\pi_-$ is $\pi_+$. -/
@[simp, grind =] theorem conj_polarProj :
    RotaBaxter.conj (-1 : R) (polarProj R (V := R)) = integralProj R := by
  ext f n; rw [RotaBaxter.conj_neg_one_apply, coeff_sub, coeff_polarProj, coeff_integralProj]
  rcases lt_or_ge n 0 with hn | hn
  · rw [ite_eq_left hn, ite_eq_right (not_le.mpr hn), sub_self]
  · rw [ite_eq_right (not_lt.mpr hn), ite_eq_left hn, sub_zero]

/-- The integral projection $\pi_+$ is a Rota–Baxter operator of weight $-1$. -/
theorem isRotaBaxterOperator_integralProj :
    IsRotaBaxterOperator (-1 : R) (integralProj R (V := R)) := by
  rw [← conj_polarProj R]; exact (isRotaBaxterOperator_polarProj R).conj

/-- Bundled Rota–Baxter operator of weight $-1$ given by $\pi_+$ on $R((X))$. -/
noncomputable def integralRotaBaxterOperator : RotaBaxterOperator (-1 : R) R⸨X⸩ :=
  RotaBaxterOperator.ofIsRotaBaxterOperator (integralProj R) (isRotaBaxterOperator_integralProj R)

/-- Evaluation of `integralRotaBaxterOperator` agrees with `integralProj`. -/
@[simp, grind =] theorem integralRotaBaxterOperator_apply (f : R⸨X⸩) :
    integralRotaBaxterOperator R f = integralProj R f := rfl

/-- Underlying linear map of `integralRotaBaxterOperator` is `integralProj`. -/
@[simp, grind =] theorem toLinearMap_integralRotaBaxterOperator :
    (integralRotaBaxterOperator R).toLinearMap = integralProj R := rfl

/-- Explicit Rota–Baxter identity $\pi_-(f)\,\pi_-(g) = \pi_-(\pi_-(f)\,g + f\,\pi_-(g)) -
\pi_-(f g)$. -/
theorem polarProj_mul_polarProj (f g : R⸨X⸩) :
    polarProj R f * polarProj R g =
      polarProj R (polarProj R f * g + f * polarProj R g) - polarProj R (f * g) := by
  have h := (isRotaBaxterOperator_polarProj R) f g
  rwa [neg_one_smul, ← sub_eq_add_neg, map_sub] at h

/-- Explicit Rota–Baxter identity $\pi_+(f)\,\pi_+(g) = \pi_+(\pi_+(f)\,g + f\,\pi_+(g)) -
\pi_+(f g)$. -/
theorem integralProj_mul_integralProj (f g : R⸨X⸩) :
    integralProj R f * integralProj R g =
      integralProj R (integralProj R f * g + f * integralProj R g) - integralProj R (f * g) := by
  have h := (isRotaBaxterOperator_integralProj R) f g
  rwa [neg_one_smul, ← sub_eq_add_neg, map_sub] at h

/-- The shifted polar–holomorphic involution $R_{\mathrm{YB}} := \pi_+ - \pi_-$. -/
noncomputable def polarYangBaxter : R⸨X⸩ →ₗ[R] R⸨X⸩ := integralProj R - polarProj R

/-- Definitional unfolding of `polarYangBaxter` as $\pi_+ - \pi_-$. -/
lemma polarYangBaxter_def :
    polarYangBaxter R = integralProj R (V := R) - polarProj R (V := R) := rfl

/-- Pointwise evaluation of `polarYangBaxter`: $R_{\mathrm{YB}}(f) = \pi_+(f) - \pi_-(f)$. -/
@[grind =] theorem polarYangBaxter_apply (f : R⸨X⸩) :
    polarYangBaxter R f = integralProj R f - polarProj R f := rfl

/-- Coefficient formula for `polarYangBaxter`: sign $+1$ for $n \ge 0$ and $-1$ for $n < 0$. -/
@[simp, grind =] theorem coeff_polarYangBaxter (f : R⸨X⸩) (n : ℤ) :
    (polarYangBaxter R f).coeff n = if 0 ≤ n then f.coeff n else -f.coeff n := by
  rw [polarYangBaxter_apply, coeff_sub, coeff_integralProj, coeff_polarProj]
  rcases lt_or_ge n 0 with hn | hn
  · rw [ite_eq_right (not_le.mpr hn), ite_eq_left hn, zero_sub, ite_eq_right (not_le.mpr hn)]
  · rw [ite_eq_left hn, ite_eq_right (not_lt.mpr hn), sub_zero, ite_eq_left hn]

/-- `polarYangBaxter` agrees with Semenov-Tian-Shansky's affine Yang–Baxter shift $2 \pi_+ -
\mathrm{id}$ of $\pi_+$ at weight $-1$. -/
theorem polarYangBaxter_eq_yangBaxterShift :
    polarYangBaxter R = RotaBaxter.yangBaxterShift (-1 : R) (integralProj R (V := R)) := by
  ext f n
  rw [coeff_polarYangBaxter, RotaBaxter.yangBaxterShift_apply, coeff_add, coeff_smul, coeff_smul,
    coeff_integralProj, smul_eq_mul, smul_eq_mul]
  rcases lt_or_ge n 0 with hn | hn
  · simp only [not_le.mpr hn, ↓reduceIte]; ring
  · simp only [hn, ↓reduceIte]; ring

/-- Pointwise involutivity $R_{\mathrm{YB}}(R_{\mathrm{YB}}(f)) = f$. -/
@[simp, grind =] theorem polarYangBaxter_polarYangBaxter (f : R⸨X⸩) :
    polarYangBaxter R (polarYangBaxter R f) = f := by
  ext n; rw [coeff_polarYangBaxter, coeff_polarYangBaxter]; split_ifs <;> simp only [neg_neg]

/-- Involutivity $R_{\mathrm{YB}} \circ R_{\mathrm{YB}} = \mathrm{id}_{R((X))}$. -/
@[simp, grind =] theorem polarYangBaxter_comp_self :
    polarYangBaxter R ∘ₗ polarYangBaxter R = LinearMap.id :=
  LinearMap.ext (polarYangBaxter_polarYangBaxter R)

/-- `polarYangBaxter` satisfies the modified associative Yang–Baxter equation of weight $-1$. -/
theorem isModifiedYangBaxter_neg_one_polarYangBaxter :
    IsModifiedYangBaxter (-1 : R) (polarYangBaxter R) := by
  rw [polarYangBaxter_eq_yangBaxterShift R]
  exact (isRotaBaxterOperator_integralProj R).isModifiedYangBaxter_yangBaxterShift

/-- `polarYangBaxter` satisfies the modified associative Yang–Baxter equation of weight $1$. -/
theorem isModifiedYangBaxter_polarYangBaxter :
    IsModifiedYangBaxter (1 : R) (polarYangBaxter R) := by
  rw [isModifiedYangBaxter_iff]; intro f g
  simpa only [neg_mul_neg] using (isModifiedYangBaxter_neg_one_polarYangBaxter R).map_mul_map f g

/-- Explicit modified associative Yang–Baxter identity:
$R_{\mathrm{YB}}(f)\,R_{\mathrm{YB}}(g) + f g =
R_{\mathrm{YB}}(R_{\mathrm{YB}}(f)\,g + f\,R_{\mathrm{YB}}(g))$. -/
theorem polarYangBaxter_mul_add_mul (f g : R⸨X⸩) :
    polarYangBaxter R f * polarYangBaxter R g + f * g =
      polarYangBaxter R (polarYangBaxter R f * g + f * polarYangBaxter R g) := by
  have h := (isModifiedYangBaxter_polarYangBaxter R).map_mul_map f g
  rw [one_mul, one_smul] at h; exact eq_sub_iff_add_eq.mp h

end RotaBaxterAndYangBaxter

section ResidueDuality

variable (R : Type*) [CommSemiring R]
/-- Isotropy of $R((X))_-$ for `TauCeti.LaurentSeries.residueForm`. -/
theorem residueForm_eq_zero_of_mem_polarSubmodule {f g : R⸨X⸩}
    (hf : f ∈ polarSubmodule R R) (hg : g ∈ polarSubmodule R R) :
    TauCeti.LaurentSeries.residueForm R f g = 0 := by
  rw [TauCeti.LaurentSeries.residueForm_apply]
  exact coeff_eq_zero_of_mem_polarCutoffSubmodule
    (mul_mem_polarCutoffSubmodule_neg_one hf hg) le_rfl

/-- Isotropy of $U_0(R)$ for `TauCeti.LaurentSeries.residueForm`. -/
theorem residueForm_eq_zero_of_mem_lattice_zero {f g : R⸨X⸩}
    (hf : f ∈ TauCeti.LaurentSeries.lattice R R 0)
    (hg : g ∈ TauCeti.LaurentSeries.lattice R R 0) :
    TauCeti.LaurentSeries.residueForm R f g = 0 :=
  TauCeti.LaurentSeries.residueForm_eq_zero_of_mem_lattice hf hg (by omega)

/-- Maximal Lagrangian self-orthogonality $(R((X))_-)^\perp = R((X))_-$ under
`TauCeti.LaurentSeries.residueForm`. -/
@[simp, grind =] theorem residueForm_orthogonal_polarSubmodule :
    (TauCeti.LaurentSeries.residueForm R).orthogonal (polarSubmodule R R) =
      polarSubmodule R R := by
  ext h; rw [LinearMap.BilinForm.mem_orthogonal_iff]
  refine ⟨fun hh n hn ↦ ?_, fun hh f hf ↦ residueForm_eq_zero_of_mem_polarSubmodule R hf hh⟩
  have h0 := hh (single (-1 - n) 1) (single_mem_polarSubmodule (by omega) 1)
  rwa [TauCeti.LaurentSeries.residueForm_single_left, sub_sub_cancel, one_mul] at h0

/-- Maximal Lagrangian self-orthogonality $(U_0(R))^\perp = U_0(R)$ under
`TauCeti.LaurentSeries.residueForm`. -/
@[simp, grind =] theorem residueForm_orthogonal_lattice_zero :
    (TauCeti.LaurentSeries.residueForm R).orthogonal (TauCeti.LaurentSeries.lattice R R 0) =
      TauCeti.LaurentSeries.lattice R R 0 := by
  simpa only [neg_zero] using TauCeti.LaurentSeries.residueForm_orthogonal_lattice (R := R) 0

/-- Canonical $R$-linear isomorphism $\Delta_{\mathrm{res}} : R\llbracket X \rrbracket \simeq_R
\mathrm{Hom}_R(R((X))_-, R)$ induced by restricting `TauCeti.LaurentSeries.residueForm`, with
inverse $\ell \mapsto \sum_{k=0}^\infty \ell(X^{-(k+1)}) X^k$. -/
noncomputable def powerSeriesEquivDualPolar :
    R⟦X⟧ ≃ₗ[R] Module.Dual R (polarSubmodule R R) where
  toFun g := ((TauCeti.LaurentSeries.residueForm R).flip (g : R⸨X⸩)).comp
    (polarSubmodule R R).subtype
  invFun ℓ := PowerSeries.mk fun k : ℕ ↦
    ℓ ⟨single (-(k : ℤ) - 1) 1, single_mem_polarSubmodule (by omega) 1⟩
  left_inv g := PowerSeries.ext fun k ↦ by
    dsimp only; rw [PowerSeries.coeff_mk]
    change TauCeti.LaurentSeries.residueForm R (single (-(k : ℤ) - 1) 1) (g : R⸨X⸩) = _
    rw [TauCeti.LaurentSeries.residueForm_single_left, one_mul,
      show -1 - (-(k : ℤ) - 1) = (k : ℤ) by omega, coeff_coe_powerSeries]
  right_inv ℓ := LinearMap.ext fun f ↦ by
    set gℓ : R⟦X⟧ := PowerSeries.mk fun k : ℕ ↦
      ℓ ⟨single (-(k : ℤ) - 1) 1, single_mem_polarSubmodule (by omega) 1⟩
    change TauCeti.LaurentSeries.residueForm R f.val (gℓ : R⸨X⸩) = ℓ f
    have hsub : f = ∑ m ∈ (Finset.Ico f.val.order 0).attach,
        f.val.coeff m.val • ⟨single m.val (1 : R),
          single_mem_polarSubmodule (Finset.mem_Ico.mp m.property).2 1⟩ := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      conv_lhs =>
        rw [eq_sum_Ico_of_mem_polarCutoffSubmodule f.property,
          ← Finset.sum_attach (Finset.Ico f.val.order 0) (fun m ↦ single m (f.val.coeff m))]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Submodule.coe_smul_of_tower, ← single_zero_mul_eq_smul, single_mul_single, zero_add,
        mul_one]
    have hf_eq : f.val = ∑ m ∈ (Finset.Ico f.val.order 0).attach,
        f.val.coeff m.val • single m.val (1 : R) := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using congrArg Subtype.val hsub
    conv_lhs => rw [hf_eq]
    conv_rhs => rw [hsub]
    rw [LinearMap.map_sum₂, map_sum]; refine Finset.sum_congr rfl fun ⟨m, hm⟩ _ ↦ ?_
    have hm0 : m < 0 := (Finset.mem_Ico.mp hm).2
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) - 1 := ⟨(-m - 1).toNat, by omega⟩
    rw [LinearMap.map_smul₂, map_smul, TauCeti.LaurentSeries.residueForm_single_left, one_mul,
      show -1 - (-(k : ℤ) - 1) = (k : ℤ) by omega, coeff_coe_powerSeries, PowerSeries.coeff_mk,
      smul_eq_mul]
  map_add' g₁ g₂ := LinearMap.ext fun f ↦ by
    change TauCeti.LaurentSeries.residueForm R f.val ((g₁ + g₂ : R⟦X⟧) : R⸨X⸩) =
      TauCeti.LaurentSeries.residueForm R f.val (g₁ : R⸨X⸩) +
        TauCeti.LaurentSeries.residueForm R f.val (g₂ : R⸨X⸩)
    rw [PowerSeries.coe_add, map_add]
  map_smul' r g := LinearMap.ext fun f ↦ by
    change TauCeti.LaurentSeries.residueForm R f.val ((r • g : R⟦X⟧) : R⸨X⸩) =
      r • TauCeti.LaurentSeries.residueForm R f.val (g : R⸨X⸩)
    rw [PowerSeries.coe_smul]; exact map_smul (TauCeti.LaurentSeries.residueForm R f.val) r _

/-- Forward evaluation of `powerSeriesEquivDualPolar` via `TauCeti.LaurentSeries.residueForm`. -/
@[simp, grind =] theorem powerSeriesEquivDualPolar_apply (g : R⟦X⟧) (f : polarSubmodule R R) :
    powerSeriesEquivDualPolar R g f = TauCeti.LaurentSeries.residueForm R f.val (g : R⸨X⸩) := rfl

/-- Coefficient formula for the inverse of `powerSeriesEquivDualPolar`. -/
@[simp, grind =]
theorem coeff_powerSeriesEquivDualPolar_symm (ℓ : Module.Dual R (polarSubmodule R R)) (k : ℕ) :
    PowerSeries.coeff k ((powerSeriesEquivDualPolar R).symm ℓ) =
      ℓ ⟨single (-(k : ℤ) - 1) 1, single_mem_polarSubmodule (by omega) 1⟩ := by
  have hk := LinearMap.congr_fun ((powerSeriesEquivDualPolar R).apply_symm_apply ℓ)
    ⟨single (-(k : ℤ) - 1) 1, single_mem_polarSubmodule (by omega) 1⟩
  rwa [powerSeriesEquivDualPolar_apply, TauCeti.LaurentSeries.residueForm_single_left, one_mul,
    show -1 - (-(k : ℤ) - 1) = (k : ℤ) by omega, coeff_coe_powerSeries] at hk

/-- Canonical $R$-linear isomorphism $R\llbracket X \rrbracket \simeq_R \mathrm{Hom}_R(R[X], R)$ via
formal residue pairing along $\iota_- : R[X] \xrightarrow{\sim} R((X))_-$. -/
noncomputable def powerSeriesEquivDualPoly : R⟦X⟧ ≃ₗ[R] Module.Dual R R[X] :=
  (powerSeriesEquivDualPolar R).trans (polarSubmoduleLinearEquivPoly R).symm.dualMap

/-- Definitional factorization of `powerSeriesEquivDualPoly`. -/
lemma powerSeriesEquivDualPoly_def :
    powerSeriesEquivDualPoly R =
      (powerSeriesEquivDualPolar R).trans (polarSubmoduleLinearEquivPoly R).symm.dualMap := rfl

/-- Forward evaluation of `powerSeriesEquivDualPoly` via `TauCeti.LaurentSeries.residueForm`. -/
@[simp, grind =] theorem powerSeriesEquivDualPoly_apply (g : R⟦X⟧) (p : R[X]) :
    powerSeriesEquivDualPoly R g p =
      TauCeti.LaurentSeries.residueForm R (polyToPolarLinearMap R p) (g : R⸨X⸩) := rfl

/-- Coefficient formula for the inverse of `powerSeriesEquivDualPoly`: the $k$-th coefficient is
$\ell(X^k)$. -/
@[simp, grind =]
theorem coeff_powerSeriesEquivDualPoly_symm (ℓ : Module.Dual R R[X]) (k : ℕ) :
    PowerSeries.coeff k ((powerSeriesEquivDualPoly R).symm ℓ) = ℓ (Polynomial.X ^ k) := by
  rw [powerSeriesEquivDualPoly_def, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    coeff_powerSeriesEquivDualPolar_symm, LinearEquiv.dualMap_symm, LinearEquiv.symm_symm,
    LinearEquiv.dualMap_apply, polarSubmoduleLinearEquivPoly_apply, polarToPolyLinearMap_single,
    ite_eq_left (by omega), show (-(-(k : ℤ) - 1) - 1).toNat = k by omega,
    Polynomial.monomial_one_right_eq_X_pow]

end ResidueDuality

section IntegerWitnesses

/-- Over $\mathbb{Z}$, the polar projection $\pi_-$ is nonzero (witnessed on $X^{-1}$). -/
theorem polarProj_ne_zero_int : polarProj ℤ (V := ℤ) ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : ℤ⸨X⸩ ↦ f.coeff (-1))
    (LinearMap.congr_fun h (single (-1 : ℤ) (1 : ℤ)))
  simp only [polarProj_single, Int.reduceNeg, Left.neg_neg_iff, zero_lt_one, ite_true,
    coeff_single_same, LinearMap.zero_apply, coeff_zero, one_ne_zero] at h1

/-- Over $\mathbb{Z}$, $\pi_-$ is distinct from $\mathrm{id}$ (witnessed on $1 = X^0$). -/
theorem polarProj_ne_id_int : polarProj ℤ (V := ℤ) ≠ LinearMap.id := by
  intro h
  have h1 := congrArg (fun f : ℤ⸨X⸩ ↦ f.coeff 0) (LinearMap.congr_fun h (single 0 1))
  simp only [polarProj_single, lt_self_iff_false, ite_false, coeff_zero, LinearMap.id_apply,
    coeff_single_same, zero_ne_one] at h1

/-- Over $\mathbb{Z}$, $\pi_-$ is non-multiplicative ($\pi_-(X^{-2} \cdot X) = X^{-1} \neq 0$). -/
theorem not_map_mul_polarProj_int :
    ¬ ∀ f g : ℤ⸨X⸩, polarProj ℤ (f * g) = polarProj ℤ f * polarProj ℤ g := by
  intro hmul
  have h := congrArg (fun s : ℤ⸨X⸩ ↦ s.coeff (-1))
    (hmul (single (-2 : ℤ) (1 : ℤ)) (single (1 : ℤ) (1 : ℤ)))
  have hprod : (single (-2 : ℤ) (1 : ℤ) : ℤ⸨X⸩) * single (1 : ℤ) (1 : ℤ) =
      single (-1 : ℤ) (1 : ℤ) := by
    rw [single_mul_single, show (-2 : ℤ) + 1 = -1 by omega, one_mul]
  have hp1 : polarProj ℤ (single (-1 : ℤ) (1 : ℤ)) = single (-1 : ℤ) (1 : ℤ) := by
    rw [polarProj_single, ite_eq_left (by omega)]
  have hp2 : polarProj ℤ (single (1 : ℤ) (1 : ℤ)) = 0 := by
    rw [polarProj_single, ite_eq_right (by omega)]
  rw [hprod, hp1, hp2, mul_zero, coeff_single_same, coeff_zero] at h; exact one_ne_zero h

/-- Over $\mathbb{Z}$, $R_{\mathrm{YB}} = \pi_+ - \pi_-$ is distinct from $\mathrm{id}$. -/
theorem polarYangBaxter_ne_id_int : polarYangBaxter ℤ ≠ LinearMap.id := by
  intro h
  have h1 := congrArg (fun f : ℤ⸨X⸩ ↦ f.coeff (-1))
    (LinearMap.congr_fun h (single (-1 : ℤ) (1 : ℤ)))
  rw [coeff_polarYangBaxter, ite_eq_right (by omega), LinearMap.id_apply, coeff_single_same] at h1
  omega

/-- Over $\mathbb{Z}$, $\Delta_{\mathrm{res}}(X)(X^{-2}) = 1$, so $\Delta_{\mathrm{res}}(X) \neq 0$.
-/
theorem powerSeriesEquivDualPolar_X_ne_zero_int :
    powerSeriesEquivDualPolar ℤ (PowerSeries.X : ℤ⟦X⟧) ≠ 0 := by
  intro h
  have h1 := LinearMap.congr_fun h ⟨single (-2) 1, single_mem_polarSubmodule (by omega) 1⟩
  rw [powerSeriesEquivDualPolar_apply, PowerSeries.coe_X,
    TauCeti.LaurentSeries.residueForm_single_left, show (-1 : ℤ) - -2 = 1 by omega,
    coeff_single_same, one_mul, LinearMap.zero_apply] at h1
  exact one_ne_zero h1

end IntegerWitnesses

end LaurentSeries
