/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
public import PaperLib.NumberTheory.Padics.FermionicIntegral
public import Mathlib.NumberTheory.Padics.Complex

/-!
# Unweighted Fermionic $p$-adic Integral, Distribution Law, Witt--Euler Moments, and Fubini

For an odd prime $p \ne 2$, an ultrametric normed field extension $K / \mathbb{Q}_p$, and a
complete ultrametric normed $K$-vector space $E$, this module specializes Kim's fermionic $p$-adic
$q$-integral (`PadicInt.fermionicQIntegral`) and bounded measure (`PadicInt.fermionicQMeasure`) to
the unweighted case $q = 1$, covering both $\mathbb{Q}_p$ and $\mathbb{C}_p$:
$I_{-1}(f) = \int_{\mathbb{Z}_p} f(x)\,\mathrm{d}\mu_{-1}(x) =
\lim_{N \to \infty} \sum_{x=0}^{p^N - 1} (-1)^x f(x)$.
We establish translation, parity-shift, reflection, semilinear-pushforward, and ultrametric termwise
`tsum` integration laws, together with:
1. the **odd distribution relation** for every odd $d \in \mathbb{N}$ (including $p \mid d$) and
   sharp counterexamples for even $d$ (in particular $d = 2$);
2. the **Witt--Euler moment formulas** equating $\int_{\mathbb{Z}_p} (x + y)^n\,\mathrm{d}\mu_{-1}$
   with $E_n(x)$, $\int_{\mathbb{Z}_p} y^n\,\mathrm{d}\mu_{-1}$ with $E_n(0)$, and
   $\int_{\mathbb{Z}_p} (1 + 2y)^n\,\mathrm{d}\mu_{-1}$ with the Euler number $E_n$;
3. the **two-variable Fubini theorem** on $\mathbb{Z}_p \times \mathbb{Z}_p$ and the **iterated
   fermionic $p$-adic integral** $I_{-1}^r : C(\mathbb{Z}_p^r, E) \to E$ of norm $\le 1$, with
   product factorization.

## Main declarations

* `PadicInt.fermionicSum`, `PadicInt.fermionicIntegral`, `PadicInt.fermionicMeasure`: unweighted
  alternating finite sums, bounded linear functional $I_{-1} : C(\mathbb{Z}_p, E) \to E$, and
  abstract measure $\mu_{-1} \in \mathscr{D}(\mathbb{Z}_p, K)$.
* `PadicInt.fermionicIntegral_shift_add`, `PadicInt.fermionicIntegral_add_natCast`,
  `PadicInt.fermionicIntegral_add_odd`, `PadicInt.fermionicIntegral_add_even`,
  `PadicInt.fermionicIntegral_neg_one_sub`, `PadicInt.fermionicIntegral_neg`: shift, odd/even
  translation, and reflection identities.
* `ContinuousLinearMap.map_fermionicIntegral`, `PadicInt.algebraMap_fermionicIntegral`:
  commutation with continuous semilinear maps and field extensions $\mathbb{Q}_p \hookrightarrow K$.
* `PadicInt.fermionicIntegral_tsum`, `PadicInt.fermionicIntegral_tsum_of_tendsto_norm_zero`,
  `PadicInt.fermionicIntegral_tsum_apply`: termwise `tsum` integration in $C(\mathbb{Z}_p, E)$.
* `PadicInt.tendsto_fermionicSum_mul_odd`, `PadicInt.fermionicIntegral_distribution_odd`,
  `PadicInt.not_fermionicIntegral_distribution_even`,
  `PadicInt.not_fermionicIntegral_distribution_two`: odd distribution law and even counterexamples.
* `PadicInt.fermionicIntegral_add_pow`, `PadicInt.fermionicIntegral_pow`,
  `PadicInt.fermionicIntegral_one_add_two_mul_pow`: Witt--Euler moment formulas over $K$.
* `PadicInt.fermionicIntegral_swap`, `PadicInt.iteratedFermionicIntegral`,
  `PadicInt.iteratedFermionicIntegral_prod`: Fubini theorem, multivariate integral, and product
  factorization.
-/

@[expose] public section

open Filter Topology
open scoped AbstractMeasure

namespace PadicInt

/-! ### 1. Unweighted alternating finite sums and the fermionic $p$-adic integral -/

section FermionicSum

private lemma sum_range_neg_one_pow_even {R : Type*} [Ring R] {d : ℕ} (hd : Even d) :
    ∑ q ∈ Finset.range d, (-1 : R) ^ q = 0 := by
  rcases hd with ⟨k, rfl⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (k + 1) + (k + 1) = (k + k) + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, (show Even (k + k) from ⟨k, rfl⟩).neg_one_pow,
      (show Odd (k + k + 1) from ⟨k, by omega⟩).neg_one_pow]; abel

private lemma sum_range_neg_one_pow_odd {R : Type*} [Ring R] {d : ℕ} (hd : Odd d) :
    ∑ q ∈ Finset.range d, (-1 : R) ^ q = 1 := by
  rcases hd with ⟨k, rfl⟩
  rw [Finset.sum_range_succ, sum_range_neg_one_pow_even ⟨k, by omega⟩, zero_add]
  exact (show Even (2 * k) from ⟨k, by omega⟩).neg_one_pow

private lemma sum_range_mul_split {G : Type*} [AddCommMonoid G] (g : ℕ → G) (m n : ℕ) :
    ∑ x ∈ Finset.range (m * n), g x =
      ∑ r ∈ Finset.range m, ∑ q ∈ Finset.range n, g (r + m * q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [Finset.sum_range_succ, add_comm (m * n) r]

/-- Unweighted alternating finite fermionic sum at level `N`:
`∑ x ∈ Finset.range (p ^ N), (-1 : K) ^ x • f (x : ℤ_[p])`. -/
noncomputable def fermionicSum (p : ℕ) [Fact p.Prime] (K : Type*) [Ring K] {E : Type*}
    [AddCommMonoid E] [Module K E] (f : ℤ_[p] → E) (N : ℕ) : E :=
  ∑ x ∈ Finset.range (p ^ N), (-1 : K) ^ x • f (x : ℤ_[p])

/-- Definitional unfolding of `PadicInt.fermionicSum`. -/
theorem fermionicSum_def (p : ℕ) [Fact p.Prime] (K : Type*) [Ring K] {E : Type*}
    [AddCommMonoid E] [Module K E] (f : ℤ_[p] → E) (N : ℕ) :
    fermionicSum p K f N = ∑ x ∈ Finset.range (p ^ N), (-1 : K) ^ x • f (x : ℤ_[p]) := rfl

section RingAPI
variable {p : ℕ} [hp : Fact p.Prime] (K : Type*) [Ring K] {E : Type*} [AddCommMonoid E]
  [Module K E]

/-- Level-0 fermionic sum evaluates `f` at `0`. -/
@[simp, grind =] theorem fermionicSum_zero (f : ℤ_[p] → E) : fermionicSum p K f 0 = f 0 := by
  simp [fermionicSum_def]

/-- Additivity of `PadicInt.fermionicSum` in the integrand `f`. -/
@[simp] theorem fermionicSum_add (f g : ℤ_[p] → E) (N : ℕ) :
    fermionicSum p K (f + g) N = fermionicSum p K f N + fermionicSum p K g N := by
  simp [fermionicSum_def, smul_add, Finset.sum_add_distrib]

/-- For an odd prime `p`, `fermionicSum` of a constant function `fun _ ↦ c` equals `c`. -/
@[simp] theorem fermionicSum_const (hp2 : p ≠ 2) (c : E) (N : ℕ) :
    fermionicSum p K (fun _ ↦ c) N = c := by
  rw [fermionicSum_def, ← Finset.sum_smul,
    sum_range_neg_one_pow_odd (hp.out.odd_of_ne_two hp2).pow, one_smul]

end RingAPI

/-- Scalar homogeneity of `PadicInt.fermionicSum` over a commutative ring `K`. -/
@[simp] theorem fermionicSum_smul {p : ℕ} [Fact p.Prime] {K : Type*} [CommRing K] {E : Type*}
    [AddCommMonoid E] [Module K E] (c : K) (f : ℤ_[p] → E) (N : ℕ) :
    fermionicSum p K (fun x ↦ c • f x) N = c • fermionicSum p K f N := by
  simp only [fermionicSum_def, Finset.smul_sum, smul_comm c]

/-- Specialization of `PadicInt.fermionicQSum` at `q = 1` agrees with `PadicInt.fermionicSum` over
any normed field extension `K / ℚ_[p]`. -/
@[simp, grind =] theorem fermionicQSum_one {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
    (f : C(ℤ_[p], E)) (N : ℕ) :
    fermionicQSum p (1 : K) f N = fermionicSum p K f N := by
  have h2 : (1 + 1 : K) ≠ 0 := by
    rw [one_add_one_eq_two, ← map_ofNat (algebraMap ℚ_[p] K) 2]
    exact (map_ne_zero _).mpr two_ne_zero
  rw [fermionicQSum_def, fermionicSum_def, one_pow, div_self h2, one_smul]

end FermionicSum

section FermionicIntegralDef

/-- **Unweighted Kim fermionic $p$-adic integral** on `C(ℤ_[p], E)` for odd prime `p ≠ 2`,
specialized from `PadicInt.fermionicQIntegral` at `q = 1`. -/
noncomputable def fermionicIntegral (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace K E] [IsUltrametricDist E] [CompleteSpace E] :
    C(ℤ_[p], E) →L[K] E := fermionicQIntegral p hp2 (1 : K) (by simp)

/-- Bundled `AbstractMeasure` representation `D(ℤ_[p], K)` of the unweighted fermionic $p$-adic
integral, specialized from `PadicInt.fermionicQMeasure` at `q = 1`. -/
noncomputable def fermionicMeasure (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] :
    D(ℤ_[p], K) := fermionicQMeasure p hp2 (1 : K) (by simp)

end FermionicIntegralDef

section FermionicIntegralAPI
variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
  [IsUltrametricDist E] [CompleteSpace E]

/-- Definitional unfolding of `PadicInt.fermionicIntegral` as `fermionicQIntegral` at `q = 1`. -/
theorem fermionicIntegral_def (hp2 : p ≠ 2) :
    fermionicIntegral p hp2 (K := K) (E := E) = fermionicQIntegral p hp2 (1 : K) (by simp) := rfl

/-- Definitional unfolding of `PadicInt.fermionicMeasure` as `fermionicQMeasure` at `q = 1`. -/
theorem fermionicMeasure_def (hp2 : p ≠ 2) [CompleteSpace K] :
    fermionicMeasure p hp2 (K := K) = fermionicQMeasure p hp2 (1 : K) (by simp) := rfl

/-- Evaluating `PadicInt.fermionicMeasure` on `f` agrees with `PadicInt.fermionicIntegral`. -/
@[simp, grind =] theorem fermionicMeasure_apply (hp2 : p ≠ 2) [CompleteSpace K] (f : C(ℤ_[p], K)) :
    fermionicMeasure p hp2 f = fermionicIntegral p hp2 (K := K) f :=
  fermionicQMeasure_apply hp2 (by simp) f

/-- Norm bound `‖fermionicMeasure p hp2 f‖ ≤ ‖f‖`. -/
theorem norm_fermionicMeasure_apply_le (hp2 : p ≠ 2) [CompleteSpace K] (f : C(ℤ_[p], K)) :
    ‖fermionicMeasure p hp2 f‖ ≤ ‖f‖ := norm_fermionicQMeasure_apply_le hp2 (by simp) f

/-- The unweighted alternating finite sums converge to `PadicInt.fermionicIntegral p hp2 f`. -/
theorem tendsto_fermionicSum (hp2 : p ≠ 2) (f : C(ℤ_[p], E)) :
    Tendsto (fun N ↦ ∑ x ∈ Finset.range (p ^ N), (-1 : K) ^ x • f (x : ℤ_[p]))
      atTop (𝓝 (fermionicIntegral p hp2 (K := K) f)) := by
  simpa only [fermionicIntegral_def, fermionicQSum_one, fermionicSum_def] using
    tendsto_fermionicQSum hp2 (q := (1 : K)) (by simp) f

/-- The unweighted fermionic $p$-adic integral maps constants to themselves. -/
@[simp, grind =] theorem fermionicIntegral_const (hp2 : p ≠ 2) (c : E) :
    fermionicIntegral p hp2 (K := K) (ContinuousMap.const ℤ_[p] c) = c :=
  fermionicQIntegral_const hp2 (q := (1 : K)) (by simp) c

/-- Norm bound `‖fermionicIntegral p hp2 f‖ ≤ ‖f‖`. -/
theorem norm_fermionicIntegral_le (hp2 : p ≠ 2) (f : C(ℤ_[p], E)) :
    ‖fermionicIntegral p hp2 (K := K) f‖ ≤ ‖f‖ :=
  norm_fermionicQIntegral_le hp2 (q := (1 : K)) (by simp) f

/-- **Difference equation**: `I_{-1}(f(· + 1)) + I_{-1}(f) = (2 : K) • f 0`. -/
theorem fermionicIntegral_shift_add (hp2 : p ≠ 2) (f : C(ℤ_[p], E)) :
    fermionicIntegral p hp2 (K := K) (f.comp ⟨fun x ↦ x + 1, by fun_prop⟩) +
      fermionicIntegral p hp2 (K := K) f = (2 : K) • f 0 := by
  simpa only [fermionicIntegral_def, one_smul, one_add_one_eq_two] using
    fermionicQIntegral_shift_eq hp2 (q := (1 : K)) (by simp) f

/-- Iterated $m$-step shift relation for the unweighted fermionic $p$-adic integral. -/
theorem fermionicIntegral_add_natCast (hp2 : p ≠ 2) (f : C(ℤ_[p], E)) (m : ℕ) :
    (-1 : K) ^ m •
        fermionicIntegral p hp2 (K := K) (f.comp ⟨fun x ↦ x + (m : ℤ_[p]), by fun_prop⟩) +
      (2 : K) • ∑ l ∈ Finset.range m, (-1 : K) ^ l • f (l : ℤ_[p]) =
      fermionicIntegral p hp2 (K := K) f := by
  simpa only [fermionicIntegral_def, one_add_one_eq_two] using
    fermionicQIntegral_add_natCast hp2 (q := (1 : K)) (by simp) f m

/-- Odd-shift relation: for odd `m`,
`I_{-1}(f(· + m)) + I_{-1}(f) = (2 : K) • ∑ l ∈ Finset.range m, (-1 : K) ^ l • f l`. -/
theorem fermionicIntegral_add_odd (hp2 : p ≠ 2) (f : C(ℤ_[p], E)) {m : ℕ} (hm : Odd m) :
    fermionicIntegral p hp2 (K := K) (f.comp ⟨fun x ↦ x + (m : ℤ_[p]), by fun_prop⟩) +
      fermionicIntegral p hp2 (K := K) f =
      (2 : K) • ∑ l ∈ Finset.range m, (-1 : K) ^ l • f (l : ℤ_[p]) := by
  have h := fermionicIntegral_add_natCast hp2 (K := K) f m
  rw [hm.neg_one_pow, neg_smul, one_smul] at h; exact eq_of_sub_eq_zero (by rw [← h]; abel)

/-- Even-shift relation: for even `m`,
`I_{-1}(f(· + m)) - I_{-1}(f) = -((2 : K) • ∑ l ∈ Finset.range m, (-1 : K) ^ l • f l)`. -/
theorem fermionicIntegral_add_even (hp2 : p ≠ 2) (f : C(ℤ_[p], E)) {m : ℕ} (hm : Even m) :
    fermionicIntegral p hp2 (K := K) (f.comp ⟨fun x ↦ x + (m : ℤ_[p]), by fun_prop⟩) -
      fermionicIntegral p hp2 (K := K) f =
      -((2 : K) • ∑ l ∈ Finset.range m, (-1 : K) ^ l • f (l : ℤ_[p])) := by
  have h := fermionicIntegral_add_natCast hp2 (K := K) f m
  rw [hm.neg_one_pow, one_smul] at h; exact eq_of_sub_eq_zero (by rw [← h]; abel)

/-- Reflection invariance: `I_{-1}(f(-1 - ·)) = I_{-1}(f)`. -/
theorem fermionicIntegral_neg_one_sub (hp2 : p ≠ 2) (f : C(ℤ_[p], E)) :
    fermionicIntegral p hp2 (K := K) (f.comp ⟨fun x ↦ -1 - x, by fun_prop⟩) =
      fermionicIntegral p hp2 (K := K) f := by
  simpa only [inv_one, ← fermionicIntegral_def] using
    (fermionicQIntegral_inv hp2 (q := (1 : K)) (by simp) f).symm

/-- Negation-shift symmetry: `I_{-1}(f(-·)) = I_{-1}(f(· + 1))`. -/
theorem fermionicIntegral_neg (hp2 : p ≠ 2) (f : C(ℤ_[p], E)) :
    fermionicIntegral p hp2 (K := K) (f.comp ⟨fun x ↦ -x, by fun_prop⟩) =
      fermionicIntegral p hp2 (K := K) (f.comp ⟨fun x ↦ x + 1, by fun_prop⟩) := by
  have h := fermionicIntegral_neg_one_sub hp2 (K := K) (f.comp ⟨fun x ↦ x + 1, by fun_prop⟩)
  rwa [show (f.comp ⟨fun x ↦ x + 1, by fun_prop⟩).comp ⟨fun x ↦ -1 - x, by fun_prop⟩ =
      f.comp ⟨fun x ↦ -x, by fun_prop⟩ by ext x; simp [show -1 - x + 1 = -x by ring]] at h

/-- Termwise integration of any summable family in `C(ℤ_[p], E)`. -/
theorem fermionicIntegral_tsum (hp2 : p ≠ 2) {ι : Type*} {f : ι → C(ℤ_[p], E)} (hf : Summable f) :
    fermionicIntegral p hp2 (K := K) (∑' i, f i) = ∑' i, fermionicIntegral p hp2 (K := K) (f i) :=
  (fermionicIntegral p hp2 (K := K)).map_tsum hf

/-- Termwise integration of `f : ℕ → C(ℤ_[p], E)` with `‖f n‖ → 0` (ultrametric criterion): `f`
and `I_{-1} ∘ f` are summable, `x ↦ ∑' n, f n x` is continuous, and
`I_{-1}(x ↦ ∑' n, f n x) = ∑' n, I_{-1}(f n)`. -/
theorem fermionicIntegral_tsum_of_tendsto_norm_zero (hp2 : p ≠ 2) {f : ℕ → C(ℤ_[p], E)}
    (hf : Tendsto (fun n ↦ ‖f n‖) atTop (𝓝 0)) :
    Summable f ∧ Summable (fun n ↦ fermionicIntegral p hp2 (K := K) (f n)) ∧
      ∃ hc : Continuous (fun x : ℤ_[p] ↦ ∑' n, f n x),
        fermionicIntegral p hp2 (K := K) ⟨fun x ↦ ∑' n, f n x, hc⟩ =
          ∑' n, fermionicIntegral p hp2 (K := K) (f n) := by
  have hsum : Summable f := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| by
    rwa [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero]
  have hpt : ∀ x : ℤ_[p], (∑' n, f n) x = ∑' n, f n x :=
    fun x ↦ (ContinuousMap.evalCLM K x).map_tsum hsum
  have hc : Continuous (fun x : ℤ_[p] ↦ ∑' n, f n x) :=
    (funext fun x ↦ (hpt x).symm) ▸ (∑' n, f n).continuous
  refine ⟨hsum, ((fermionicIntegral p hp2 (K := K)).hasSum hsum.hasSum).summable, hc, ?_⟩
  rw [show (⟨fun x ↦ ∑' n, f n x, hc⟩ : C(ℤ_[p], E)) = ∑' n, f n from
    ContinuousMap.ext fun x ↦ (hpt x).symm, fermionicIntegral_tsum hp2 hsum]

/-- Direct rewrite form of termwise `tsum` integration when `‖f n‖ → 0` and continuity of
`x ↦ ∑' n, f n x` is supplied. -/
theorem fermionicIntegral_tsum_apply (hp2 : p ≠ 2) {f : ℕ → C(ℤ_[p], E)}
    (hf : Tendsto (fun n ↦ ‖f n‖) atTop (𝓝 0)) (hc : Continuous fun x : ℤ_[p] ↦ ∑' n, f n x) :
    fermionicIntegral p hp2 (K := K) ⟨fun x ↦ ∑' n, f n x, hc⟩ =
      ∑' n, fermionicIntegral p hp2 (K := K) (f n) :=
  (fermionicIntegral_tsum_of_tendsto_norm_zero hp2 (K := K) hf).2.2.choose_spec

end FermionicIntegralAPI

end PadicInt

/-- Any continuous semilinear map `L : E →SL[σ] F` commutes with `PadicInt.fermionicIntegral`. -/
theorem ContinuousLinearMap.map_fermionicIntegral
    {p : ℕ} [Fact p.Prime] {K K' : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    [NormedField K'] [IsUltrametricDist K'] [NormedAlgebra ℚ_[p] K'] {σ : K →+* K'}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace K E] [IsUltrametricDist E] [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace K' F] [IsUltrametricDist F] [CompleteSpace F]
    (L : E →SL[σ] F) (hp2 : p ≠ 2) (f : C(ℤ_[p], E)) :
    L (PadicInt.fermionicIntegral p hp2 (K := K) f) =
      PadicInt.fermionicIntegral p hp2 (K := K') ⟨fun x ↦ L (f x), L.continuous.comp f.continuous⟩
    := by
  refine tendsto_nhds_unique (((L.continuous.tendsto _).comp
      (PadicInt.tendsto_fermionicSum hp2 (K := K) f)).congr fun N ↦ ?_)
    (PadicInt.tendsto_fermionicSum hp2 (K := K') ⟨fun x ↦ L (f x), L.continuous.comp f.continuous⟩)
  simp only [Function.comp_apply, map_sum, map_smulₛₗ, map_pow, map_neg, map_one,
    ContinuousMap.coe_mk]

namespace PadicInt

/-- Base-change compatibility: `algebraMap ℚ_[p] K` commutes with `PadicInt.fermionicIntegral`. -/
theorem algebraMap_fermionicIntegral {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    (f : C(ℤ_[p], ℚ_[p])) :
    algebraMap ℚ_[p] K (fermionicIntegral p hp2 (K := ℚ_[p]) f) =
      fermionicIntegral p hp2 (K := K)
        ⟨fun x ↦ algebraMap ℚ_[p] K (f x), (continuous_algebraMap ℚ_[p] K).comp f.continuous⟩ :=
  let L : ℚ_[p] →SL[algebraMap ℚ_[p] K] K :=
    { toFun := algebraMap ℚ_[p] K, map_add' := map_add _,
      map_smul' := fun _ _ ↦ by simp only [smul_eq_mul, map_mul],
      cont := continuous_algebraMap ℚ_[p] K }
  L.map_fermionicIntegral hp2 f

/-! ### 2. Odd distribution relation and even-modulus sharpness counterexamples -/

section OddDistribution
variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
  [IsUltrametricDist E] [CompleteSpace E]

/-- For every odd natural number `d` (including `p ∣ d`), the alternating partial sums over
`Finset.range (d * p ^ N)` converge to `PadicInt.fermionicIntegral p hp2 f`. -/
theorem tendsto_fermionicSum_mul_odd (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d) (f : C(ℤ_[p], E)) :
    Tendsto (fun N ↦ ∑ x ∈ Finset.range (d * p ^ N), (-1 : K) ^ x • f (x : ℤ_[p]))
      atTop (𝓝 (fermionicIntegral p hp2 (K := K) f)) := by
  have hdiff : Tendsto (fun N ↦
      (∑ x ∈ Finset.range (d * p ^ N), (-1 : K) ^ x • f (x : ℤ_[p])) -
        (∑ r ∈ Finset.range (p ^ N), (-1 : K) ^ r • f (r : ℤ_[p]))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδpos, hδf⟩ := f.uniform_continuity (ε / 2) (half_pos hε)
    obtain ⟨N₀, hN₀⟩ := PadicInt.exists_pow_neg_lt p hδpos
    refine ⟨N₀, fun N hN ↦ ?_⟩; set M := p ^ N
    have hoddM : Odd M := (hp.out.odd_of_ne_two hp2).pow
    have hsplit : ∑ x ∈ Finset.range (d * M), (-1 : K) ^ x • f (x : ℤ_[p]) =
        ∑ r ∈ Finset.range M, ∑ q ∈ Finset.range d,
          (-1 : K) ^ (r + M * q) • f ((r + M * q : ℕ) : ℤ_[p]) := by
      rw [mul_comm d M, sum_range_mul_split _ M d]
    have hbase : ∑ r ∈ Finset.range M, (-1 : K) ^ r • f (r : ℤ_[p]) =
        ∑ r ∈ Finset.range M, ∑ q ∈ Finset.range d,
          (-1 : K) ^ (r + M * q) • f (r : ℤ_[p]) :=
      Finset.sum_congr rfl fun r _ ↦ by
        rw [show (-1 : K) ^ r • f (r : ℤ_[p]) =
            (∑ q ∈ Finset.range d, (-1 : K) ^ q) • ((-1 : K) ^ r • f (r : ℤ_[p])) by
          rw [sum_range_neg_one_pow_odd hd, one_smul], Finset.sum_smul]
        exact Finset.sum_congr rfl fun q _ ↦ by
          rw [pow_add, pow_mul, hoddM.neg_one_pow, smul_smul, mul_comm ((-1 : K) ^ q)]
    rw [dist_zero_right, hsplit, hbase, ← Finset.sum_sub_distrib]
    refine (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (half_pos hε).le fun r _ ↦ ?_
      ).trans_lt (half_lt_self hε)
    rw [← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (half_pos hε).le fun q _ ↦ ?_
    rw [← smul_sub, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul, ← dist_eq_norm]
    refine (hδf ?_).le
    rw [dist_eq_norm, show ((r + M * q : ℕ) : ℤ_[p]) - (r : ℤ_[p]) =
        (p : ℤ_[p]) ^ N * (q : ℤ_[p]) by push_cast [M]; ring, norm_mul, PadicInt.norm_p_pow]
    have hle : (p : ℝ) ^ (-(N : ℤ)) ≤ (p : ℝ) ^ (-(N₀ : ℤ)) :=
      zpow_le_zpow_right₀ ((mod_cast hp.out.one_lt : (1 : ℝ) < p).le) (by omega)
    exact ((mul_le_of_le_one_right (zpow_nonneg (by positivity) _)
      (PadicInt.norm_le_one _)).trans hle).trans_lt hN₀
  simpa only [zero_add, sub_add_cancel] using hdiff.add (tendsto_fermionicSum hp2 (K := K) f)

/-- **Odd distribution relation**: for every odd `d : ℕ` (including `p ∣ d`) and `f : C(ℤ_[p], E)`,
`I_{-1}(f) = ∑ a ∈ Finset.range d, (-1 : K) ^ a • I_{-1}(f(a + d * ·))`. -/
theorem fermionicIntegral_distribution_odd (hp2 : p ≠ 2) {d : ℕ} (hd : Odd d) (f : C(ℤ_[p], E)) :
    fermionicIntegral p hp2 (K := K) f =
      ∑ a ∈ Finset.range d, (-1 : K) ^ a •
        fermionicIntegral p hp2 (K := K)
          (f.comp ⟨fun x ↦ (a : ℤ_[p]) + (d : ℤ_[p]) * x, by fun_prop⟩) := by
  let fa : ℕ → C(ℤ_[p], E) := fun a ↦ f.comp ⟨fun x ↦ (a : ℤ_[p]) + (d : ℤ_[p]) * x, by fun_prop⟩
  have hterm : ∀ N : ℕ, ∑ x ∈ Finset.range (d * p ^ N), (-1 : K) ^ x • f (x : ℤ_[p]) =
      ∑ a ∈ Finset.range d, (-1 : K) ^ a •
        ∑ j ∈ Finset.range (p ^ N), (-1 : K) ^ j • fa a (j : ℤ_[p]) := fun N ↦ by
    rw [sum_range_mul_split _ d (p ^ N)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [fa, ContinuousMap.comp_apply, ContinuousMap.coe_mk, Nat.cast_add, Nat.cast_mul]
      rw [pow_add, pow_mul, hd.neg_one_pow, smul_smul]
  exact tendsto_nhds_unique (tendsto_fermionicSum_mul_odd hp2 hd f)
    ((tendsto_finsetSum (Finset.range d) fun a _ ↦
      (tendsto_fermionicSum hp2 (K := K) (fa a)).const_smul ((-1 : K) ^ a)).congr fun N ↦
        (hterm N).symm)

/-- Sharpness counterexample for even `d`: on the constant `1 : C(ℤ_[p], K)`, the LHS of the
distribution relation equals `1` while the RHS vanishes (`0 ≠ 1`). -/
theorem not_fermionicIntegral_distribution_even (hp2 : p ≠ 2) [CompleteSpace K] {d : ℕ}
    (hd : Even d) :
    fermionicIntegral p hp2 (K := K) (ContinuousMap.const ℤ_[p] (1 : K)) ≠
      ∑ a ∈ Finset.range d, (-1 : K) ^ a • fermionicIntegral p hp2 (K := K)
        ((ContinuousMap.const ℤ_[p] (1 : K)).comp
          ⟨fun x ↦ (a : ℤ_[p]) + (d : ℤ_[p]) * x, by fun_prop⟩) := by
  have hcomp : ∀ a : ℕ, (ContinuousMap.const ℤ_[p] (1 : K)).comp
      ⟨fun x ↦ (a : ℤ_[p]) + (d : ℤ_[p]) * x, by fun_prop⟩ = ContinuousMap.const ℤ_[p] (1 : K) :=
    fun _ ↦ by ext; rfl
  simp only [hcomp, fermionicIntegral_const, smul_eq_mul, mul_one, sum_range_neg_one_pow_even hd]
  exact one_ne_zero

/-- Sharpness counterexample at `d = 2`: the distribution formula fails on the constant `1`
(`LHS = 1 ≠ 0 = 1 - 1 = RHS`). -/
theorem not_fermionicIntegral_distribution_two (hp2 : p ≠ 2) [CompleteSpace K] :
    fermionicIntegral p hp2 (K := K) (ContinuousMap.const ℤ_[p] (1 : K)) ≠
      ∑ a ∈ Finset.range 2, (-1 : K) ^ a • fermionicIntegral p hp2 (K := K)
        ((ContinuousMap.const ℤ_[p] (1 : K)).comp
          ⟨fun x ↦ (a : ℤ_[p]) + (2 : ℤ_[p]) * x, by fun_prop⟩) :=
  not_fermionicIntegral_distribution_even hp2 (d := 2) ⟨1, rfl⟩

end OddDistribution

/-! ### 3. Witt--Euler moment formulas -/

section WittEulerMoments
variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

private noncomputable def addPowCont (x : K) (n : ℕ) : C(ℤ_[p], K) :=
  ⟨fun y : ℤ_[p] ↦ (x + algebraMap ℚ_[p] K (y : ℚ_[p])) ^ n,
    (continuous_const.add
      ((continuous_algebraMap ℚ_[p] K).comp isEmbedding_coe_ringHom.continuous)).pow n⟩

/-- **Witt--Euler polynomial moment formula**: for any odd prime `p`, complete ultrametric normed
field extension `K / ℚ_[p]` (with `[Algebra ℚ K]`, covering `ℚ_[p]` and `ℂ_[p]`), `x : K`, and
`n : ℕ`, `∫_{ℤ_p} (x + y)^n dμ_{-1}(y) = E_n(x)`. -/
theorem fermionicIntegral_add_pow (hp2 : p ≠ 2) [Algebra ℚ K] (x : K) (n : ℕ) :
    fermionicIntegral p hp2 (K := K)
        ⟨fun y : ℤ_[p] ↦ (x + algebraMap ℚ_[p] K (y : ℚ_[p])) ^ n,
          (continuous_const.add ((continuous_algebraMap ℚ_[p] K).comp
            isEmbedding_coe_ringHom.continuous)).pow n⟩ =
      Polynomial.aeval x (Polynomial.euler n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hshift := fermionicIntegral_shift_add hp2 (K := K) (addPowCont (p := p) x n)
    have hbinom : (addPowCont (p := p) x n).comp ⟨fun y ↦ y + 1, by fun_prop⟩ =
        addPowCont (p := p) x n + ∑ k ∈ Finset.range n, (n.choose k : K) • addPowCont (p := p) x k
      := ContinuousMap.ext fun y ↦ by
        simp only [ContinuousMap.comp_apply, add_apply, FunLike.coe_sum,
          Finset.sum_apply, smul_apply, smul_eq_mul]
        change (x + algebraMap ℚ_[p] K ((y + 1 : ℤ_[p]) : ℚ_[p])) ^ n =
          (x + algebraMap ℚ_[p] K (y : ℚ_[p])) ^ n +
            ∑ k ∈ Finset.range n, (n.choose k : K) * (x + algebraMap ℚ_[p] K (y : ℚ_[p])) ^ k
        rw [PadicInt.coe_add, PadicInt.coe_one, map_add, map_one,
          show x + (algebraMap ℚ_[p] K (y : ℚ_[p]) + 1) =
            (x + algebraMap ℚ_[p] K (y : ℚ_[p])) + 1 by ring,
          add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero,
          mul_one, mul_one, add_comm]
        exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by rw [one_pow, mul_one, mul_comm])
    have h0 : addPowCont (p := p) x n 0 = x ^ n := by
      change (x + algebraMap ℚ_[p] K ((0 : ℤ_[p]) : ℚ_[p])) ^ n = x ^ n; simp
    rw [hbinom, map_add, map_sum, h0] at hshift; simp only [map_smul, smul_eq_mul] at hshift
    have heuler := Polynomial.aeval_euler_add_one_add n x
    have happell := Polynomial.aeval_euler_add n x (1 : K)
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul,
      Nat.sub_self, pow_zero, mul_one] at happell
    simp only [one_pow, mul_one] at happell; rw [happell] at heuler
    have hsum_eq : ∑ k ∈ Finset.range n, (n.choose k : K) * fermionicIntegral p hp2 (K := K)
          (addPowCont (p := p) x k) =
        ∑ k ∈ Finset.range n, (n.choose k : K) * Polynomial.aeval x (Polynomial.euler k) :=
      Finset.sum_congr rfl fun k hk ↦ congrArg _ (ih k (Finset.mem_range.mp hk))
    have h2 : (2 : K) ≠ 0 := by
      rw [← map_ofNat (algebraMap ℚ_[p] K) 2]; exact (map_ne_zero _).mpr two_ne_zero
    change fermionicIntegral p hp2 (K := K) (addPowCont (p := p) x n) =
      Polynomial.aeval x (Polynomial.euler n)
    refine mul_left_cancel₀ h2 ?_; linear_combination hshift - heuler - hsum_eq

/-- **Witt--Euler moment formula at `x = 0`**:
`∫_{ℤ_p} y^n dμ_{-1}(y) = algebraMap ℚ K ((Polynomial.euler n).eval 0)`. -/
theorem fermionicIntegral_pow (hp2 : p ≠ 2) [Algebra ℚ K] (n : ℕ) :
    fermionicIntegral p hp2 (K := K)
        ⟨fun y : ℤ_[p] ↦ (algebraMap ℚ_[p] K (y : ℚ_[p])) ^ n,
          ((continuous_algebraMap ℚ_[p] K).comp isEmbedding_coe_ringHom.continuous).pow n⟩ =
      algebraMap ℚ K ((Polynomial.euler n).eval 0) := by
  refine Eq.trans (congrArg (fermionicIntegral p hp2 (K := K)) (ContinuousMap.ext fun y ↦ ?_))
    ((fermionicIntegral_add_pow hp2 (K := K) (0 : K) n).trans ?_)
  · change (algebraMap ℚ_[p] K (y : ℚ_[p])) ^ n = (0 + algebraMap ℚ_[p] K (y : ℚ_[p])) ^ n
    rw [zero_add]
  · rw [← map_zero (algebraMap ℚ K), Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]

/-- **Euler number moment formula**:
`∫_{ℤ_p} (1 + 2 y)^n dμ_{-1}(y) = algebraMap ℚ K (eulerNumber n)`. -/
theorem fermionicIntegral_one_add_two_mul_pow (hp2 : p ≠ 2) [Algebra ℚ K] (n : ℕ) :
    fermionicIntegral p hp2 (K := K)
        ⟨fun y : ℤ_[p] ↦ (1 + 2 * algebraMap ℚ_[p] K (y : ℚ_[p])) ^ n,
          (continuous_const.add (continuous_const.mul ((continuous_algebraMap ℚ_[p] K).comp
            isEmbedding_coe_ringHom.continuous))).pow n⟩ =
      algebraMap ℚ K (eulerNumber n) := by
  have hhalf : (2 : K) * algebraMap ℚ K (1 / 2 : ℚ) = 1 := by
    rw [← map_ofNat (algebraMap ℚ K) 2, ← map_mul]; norm_num
  have hfn : fermionicIntegral p hp2 (K := K)
      ⟨fun y : ℤ_[p] ↦ (1 + 2 * algebraMap ℚ_[p] K (y : ℚ_[p])) ^ n,
        (continuous_const.add (continuous_const.mul ((continuous_algebraMap ℚ_[p] K).comp
          isEmbedding_coe_ringHom.continuous))).pow n⟩ =
      fermionicIntegral p hp2 (K := K) (((2 : K) ^ n) •
        addPowCont (p := p) (algebraMap ℚ K (1 / 2 : ℚ)) n) :=
    congrArg _ <| ContinuousMap.ext fun y ↦ by
      change (1 + 2 * algebraMap ℚ_[p] K (y : ℚ_[p])) ^ n =
        (2 : K) ^ n * (algebraMap ℚ K (1 / 2 : ℚ) + algebraMap ℚ_[p] K (y : ℚ_[p])) ^ n
      rw [← mul_pow, mul_add, hhalf]
  rw [hfn, map_smul, show fermionicIntegral p hp2 (K := K) (addPowCont _ n) =
      Polynomial.aeval (algebraMap ℚ K (1 / 2 : ℚ)) (Polynomial.euler n) from
      fermionicIntegral_add_pow hp2 _ n,
    smul_eq_mul, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, eulerNumber_def,
    map_mul, map_pow, map_ofNat]

end WittEulerMoments

/-! ### 4. Fubini theorem and iterated (multivariate) fermionic $p$-adic integral -/

section FubiniDef

private lemma continuous_cons_pair {p : ℕ} [Fact p.Prime] (r : ℕ) :
    Continuous (fun z : ℤ_[p] × (Fin r → ℤ_[p]) ↦ Fin.cons (α := fun _ ↦ ℤ_[p]) z.1 z.2) :=
  continuous_pi fun i ↦ Fin.cases continuous_fst (fun j ↦ (continuous_apply j).comp continuous_snd)
    i

private lemma continuous_cons_fixed {p : ℕ} [Fact p.Prime] (r : ℕ) (x : ℤ_[p]) :
    Continuous (fun xs : Fin r → ℤ_[p] ↦ Fin.cons (α := fun _ ↦ ℤ_[p]) x xs) :=
  (continuous_cons_pair r).comp (continuous_const.prodMk continuous_id)

/-- **Iterated (multivariate) fermionic $p$-adic integral** on `C(Fin r → ℤ_[p], E)`, constructed
recursively as a continuous $K$-linear functional of norm `≤ 1`. -/
noncomputable def iteratedFermionicIntegral (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace K E] [IsUltrametricDist E] [CompleteSpace E]
    (r : ℕ) : C(Fin r → ℤ_[p], E) →L[K] E :=
  (Nat.rec (motive := fun n ↦ { L : C(Fin n → ℤ_[p], E) →L[K] E // ∀ f, ‖L f‖ ≤ ‖f‖ })
    ⟨LinearMap.mkContinuous
      { toFun := fun f ↦ f Fin.elim0
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 fun f ↦ by simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using
        f.norm_coe_le_norm Fin.elim0,
      fun f ↦ f.norm_coe_le_norm Fin.elim0⟩
    (fun r ih ↦
      let consMap : C(ℤ_[p] × (Fin r → ℤ_[p]), Fin (r + 1) → ℤ_[p]) :=
        ⟨fun z ↦ Fin.cons (α := fun _ ↦ ℤ_[p]) z.1 z.2, continuous_pi fun i ↦
          Fin.cases continuous_fst (fun j ↦ (continuous_apply j).comp continuous_snd) i⟩
      let slice : C(Fin (r + 1) → ℤ_[p], E) → C(ℤ_[p], C(Fin r → ℤ_[p], E)) :=
        fun f ↦ (f.comp consMap).curry
      let hbd : ∀ f : C(Fin (r + 1) → ℤ_[p], E), ‖fermionicIntegral p hp2 (K := K)
            ⟨fun x ↦ ih.val (slice f x), ih.val.continuous.comp (slice f).continuous⟩‖ ≤ ‖f‖ :=
        fun f ↦ (norm_fermionicIntegral_le hp2 _).trans <|
          (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x ↦ (ih.property _).trans <|
            (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun xs ↦
              f.norm_coe_le_norm (Fin.cons (α := fun _ ↦ ℤ_[p]) x xs)
      ⟨LinearMap.mkContinuous
        { toFun := fun f ↦ fermionicIntegral p hp2 (K := K)
            ⟨fun x ↦ ih.val (slice f x), ih.val.continuous.comp (slice f).continuous⟩
          map_add' := fun f g ↦ by
            rw [← map_add]; exact congrArg _ <| ContinuousMap.ext fun x ↦ by
              change ih.val (slice (f + g) x) = ih.val (slice f x) + ih.val (slice g x)
              rw [show slice (f + g) x = slice f x + slice g x by ext xs; rfl, map_add]
          map_smul' := fun c f ↦ by
            dsimp only [RingHom.id_apply]; rw [← map_smul]
            exact congrArg _ <| ContinuousMap.ext fun x ↦ by
              change ih.val (slice (c • f) x) = c • ih.val (slice f x)
              rw [show slice (c • f) x = c • slice f x by ext xs; rfl, map_smul] }
        1 fun f ↦ by simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using hbd f,
        hbd⟩) r).val

end FubiniDef

section IteratedFermionicIntegralAPI
variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
  [IsUltrametricDist E] [CompleteSpace E]

/-- **Two-variable Fubini theorem**: for any `f : C(ℤ_[p] × ℤ_[p], E)`, the two iterated
fermionic $p$-adic integrals agree. -/
theorem fermionicIntegral_swap (hp2 : p ≠ 2) (f : C(ℤ_[p] × ℤ_[p], E)) :
    fermionicIntegral p hp2 (K := K)
        ⟨fun x ↦ fermionicIntegral p hp2 (K := K) (f.curry x),
          (fermionicIntegral p hp2 (K := K)).continuous.comp f.curry.continuous⟩ =
      fermionicIntegral p hp2 (K := K)
        ⟨fun y ↦ fermionicIntegral p hp2 (K := K)
            ⟨fun x ↦ f (x, y), f.continuous.comp (continuous_id.prodMk continuous_const)⟩,
          (fermionicIntegral p hp2 (K := K)).continuous.comp
            (f.comp ⟨Prod.swap, continuous_swap⟩).curry.continuous⟩ := by
  let g : C(ℤ_[p], C(ℤ_[p], E)) := f.curry
  rw [← (fermionicIntegral p hp2 (K := K) (E := E)).map_fermionicIntegral hp2 g]
  exact congrArg _ <| ContinuousMap.ext fun y ↦ (ContinuousMap.evalCLM K y).map_fermionicIntegral
    hp2 g

/-- Base case `r = 0`: `iteratedFermionicIntegral` evaluates at `Fin.elim0`. -/
@[simp, grind =] theorem iteratedFermionicIntegral_zero (hp2 : p ≠ 2) (f : C(Fin 0 → ℤ_[p], E)) :
    iteratedFermionicIntegral p hp2 (K := K) 0 f = f Fin.elim0 := rfl

/-- Recursive step: `iteratedFermionicIntegral` at `r + 1` integrates out the first coordinate
after applying `iteratedFermionicIntegral` at `r` to each `Fin.cons x` slice. -/
theorem iteratedFermionicIntegral_succ (hp2 : p ≠ 2) (r : ℕ) (f : C(Fin (r + 1) → ℤ_[p], E)) :
    iteratedFermionicIntegral p hp2 (K := K) (r + 1) f =
      fermionicIntegral p hp2 (K := K)
        ⟨fun x ↦ iteratedFermionicIntegral p hp2 (K := K) r
            (f.comp ⟨fun xs ↦ Fin.cons (α := fun _ ↦ ℤ_[p]) x xs,
              continuous_pi fun i ↦ Fin.cases continuous_const (fun j ↦ continuous_apply j) i⟩),
          (iteratedFermionicIntegral p hp2 (K := K) r).continuous.comp
            (f.comp ⟨fun z : ℤ_[p] × (Fin r → ℤ_[p]) ↦ Fin.cons (α := fun _ ↦ ℤ_[p]) z.1 z.2,
              continuous_pi fun i ↦ Fin.cases continuous_fst
                (fun j ↦ (continuous_apply j).comp continuous_snd) i⟩).curry.continuous⟩ := rfl

/-- One-variable case `r = 1`: `iteratedFermionicIntegral` reduces to `fermionicIntegral`. -/
@[simp, grind =] theorem iteratedFermionicIntegral_one (hp2 : p ≠ 2) (f : C(Fin 1 → ℤ_[p], E)) :
    iteratedFermionicIntegral p hp2 (K := K) 1 f =
      fermionicIntegral p hp2 (K := K) (f.comp ⟨fun x _ ↦ x, by fun_prop⟩) := by
  rw [iteratedFermionicIntegral_succ]; congr 1; ext x
  simp only [ContinuousMap.coe_mk, iteratedFermionicIntegral_zero, ContinuousMap.comp_apply]
  congr 1; ext i; rw [Fin.eq_zero i]; rfl

/-- Norm bound `‖iteratedFermionicIntegral p hp2 r f‖ ≤ ‖f‖` for every `r : ℕ`. -/
theorem norm_iteratedFermionicIntegral_le (hp2 : p ≠ 2) :
    ∀ (r : ℕ) (f : C(Fin r → ℤ_[p], E)), ‖iteratedFermionicIntegral p hp2 (K := K) r f‖ ≤ ‖f‖
  | 0, f => f.norm_coe_le_norm Fin.elim0
  | r + 1, f => by
    rw [iteratedFermionicIntegral_succ]
    refine (norm_fermionicIntegral_le hp2 _).trans <|
      (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x ↦
        (norm_iteratedFermionicIntegral_le hp2 r _).trans <|
          (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun xs ↦
            f.norm_coe_le_norm (Fin.cons (α := fun _ ↦ ℤ_[p]) x xs)

/-- On constant functions, `iteratedFermionicIntegral p hp2 r` returns the constant. -/
@[simp, grind =] theorem iteratedFermionicIntegral_const (hp2 : p ≠ 2) (c : E) :
    ∀ (r : ℕ), iteratedFermionicIntegral p hp2 (K := K) r (ContinuousMap.const _ c) = c
  | 0 => rfl
  | r + 1 => by
    rw [iteratedFermionicIntegral_succ]
    refine Eq.trans (congrArg _ <| ContinuousMap.ext fun x ↦ ?_) (fermionicIntegral_const hp2 c)
    change iteratedFermionicIntegral p hp2 (K := K) r _ = c
    rw [show (ContinuousMap.const (Fin (r + 1) → ℤ_[p]) c).comp
        ⟨fun xs ↦ Fin.cons (α := fun _ ↦ ℤ_[p]) x xs, continuous_cons_fixed r x⟩ =
        ContinuousMap.const (Fin r → ℤ_[p]) c by ext; rfl,
      iteratedFermionicIntegral_const hp2 c r]

/-- **Product factorization (multivariate Fubini)**: for `g : Fin r → C(ℤ_[p], K)`, the iterated
fermionic integral of `xs ↦ ∏ j, g j (xs j)` equals `∏ j, I_{-1}(g j)`. -/
theorem iteratedFermionicIntegral_prod (hp2 : p ≠ 2) [CompleteSpace K] :
    ∀ (r : ℕ) (g : Fin r → C(ℤ_[p], K)),
      iteratedFermionicIntegral p hp2 (K := K) r
          ⟨fun xs ↦ ∏ j : Fin r, g j (xs j),
            continuous_finsetProd _ fun j _ ↦ (g j).continuous.comp (continuous_apply j)⟩ =
        ∏ j : Fin r, fermionicIntegral p hp2 (K := K) (g j)
  | 0, _ => by simp
  | r + 1, g => by
    rw [iteratedFermionicIntegral_succ, Fin.prod_univ_succ]
    set tail : K := ∏ j : Fin r, fermionicIntegral p hp2 (K := K) (g j.succ)
    rw [mul_comm (fermionicIntegral p hp2 (K := K) (g 0)) tail, ← smul_eq_mul, ← map_smul]
    refine congrArg _ <| ContinuousMap.ext fun x ↦ ?_
    change iteratedFermionicIntegral p hp2 (K := K) r _ = tail * g 0 x
    have hslice : (⟨fun xs ↦ ∏ j : Fin (r + 1), g j (xs j),
          continuous_finsetProd _ fun j _ ↦ (g j).continuous.comp (continuous_apply j)⟩ :
          C(Fin (r + 1) → ℤ_[p], K)).comp
        ⟨fun xs ↦ Fin.cons (α := fun _ ↦ ℤ_[p]) x xs, continuous_cons_fixed r x⟩ =
        (g 0 x) • ⟨fun xs ↦ ∏ j : Fin r, g j.succ (xs j), continuous_finsetProd _ fun j _ ↦
          (g j.succ).continuous.comp (continuous_apply j)⟩ :=
      ContinuousMap.ext fun xs ↦ by
        simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, smul_apply,
          smul_eq_mul, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [hslice, map_smul, smul_eq_mul, iteratedFermionicIntegral_prod hp2 r (fun j ↦ g j.succ),
      mul_comm]

end IteratedFermionicIntegralAPI

section OpNorm
variable {p : ℕ} [Fact p.Prime] {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
  [IsUltrametricDist E] [CompleteSpace E]

/-- Operator norm bound `‖fermionicIntegral p hp2‖ ≤ 1`. -/
theorem opNorm_fermionicIntegral_le (hp2 : p ≠ 2) :
    ‖fermionicIntegral p hp2 (K := K) (E := E)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa only [one_mul] using norm_fermionicIntegral_le hp2 (K := K) f

/-- Operator norm bound `‖iteratedFermionicIntegral p hp2 r‖ ≤ 1` for every `r : ℕ`. -/
theorem opNorm_iteratedFermionicIntegral_le (hp2 : p ≠ 2) (r : ℕ) :
    ‖iteratedFermionicIntegral p hp2 (K := K) (E := E) r‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa only [one_mul] using norm_iteratedFermionicIntegral_le hp2 (K := K) r f

end OpNorm

/-! ### 5. Nontrivial $3$-adic witnesses on `ℚ_[3]` and `ℂ_[3]` -/

section Witnesses

/-- Positive `ℚ_[3]` witness: `∫_{ℤ_3} y dμ_{-1}(y) = -1 / 2` (and in particular `≠ 0`). -/
theorem fermionicIntegral_id_padic_three :
    let id3 : C(ℤ_[3], ℚ_[3]) := ⟨fun y ↦ (y : ℚ_[3]), isEmbedding_coe_ringHom.continuous⟩
    fermionicIntegral 3 (by decide) (K := ℚ_[3]) id3 = -1 / 2 ∧
      fermionicIntegral 3 (by decide) (K := ℚ_[3]) id3 ≠ 0 := by
  have h1 : fermionicIntegral 3 (by decide) (K := ℚ_[3])
      ⟨fun y ↦ (y : ℚ_[3]), isEmbedding_coe_ringHom.continuous⟩ = (-1 / 2 : ℚ_[3]) := by
    refine Eq.trans (congrArg _ <| ContinuousMap.ext fun y ↦ ?_)
      ((fermionicIntegral_pow (p := 3) (by decide) (K := ℚ_[3]) 1).trans ?_)
    · change (y : ℚ_[3]) = (algebraMap ℚ_[3] ℚ_[3] (y : ℚ_[3])) ^ 1; simp
    · rw [Polynomial.euler_one]
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub, map_neg,
        map_div₀, map_one, map_ofNat]; ring
  exact ⟨h1, by rw [h1]; norm_num⟩

/-- Positive `ℚ_[3]` cubic moment witness: `∫_{ℤ_3} y^3 dμ_{-1}(y) = 1 / 4`. -/
theorem fermionicIntegral_cube_padic_three :
    fermionicIntegral 3 (by decide) (K := ℚ_[3])
        ⟨fun y : ℤ_[3] ↦ (y : ℚ_[3]) ^ 3, isEmbedding_coe_ringHom.continuous.pow 3⟩ = 1 / 4 := by
  refine Eq.trans (congrArg _ <| ContinuousMap.ext fun y ↦ ?_)
    ((fermionicIntegral_pow (p := 3) (by decide) (K := ℚ_[3]) 3).trans ?_)
  · change (y : ℚ_[3]) ^ 3 = (algebraMap ℚ_[3] ℚ_[3] (y : ℚ_[3])) ^ 3; simp
  · rw [Polynomial.euler_three]; simp

/-- Positive `ℚ_[3]` bivariate product witness: `∫∫ y₀ * y₁ = 1 / 4`. -/
theorem iteratedFermionicIntegral_prod_padic_three :
    iteratedFermionicIntegral 3 (by decide) (K := ℚ_[3]) 2
        ⟨fun xs ↦ (xs 0 : ℚ_[3]) * (xs 1 : ℚ_[3]),
          (isEmbedding_coe_ringHom.continuous.comp (continuous_apply 0)).mul
            (isEmbedding_coe_ringHom.continuous.comp (continuous_apply 1))⟩ = 1 / 4 := by
  let g : Fin 2 → C(ℤ_[3], ℚ_[3]) :=
    fun _ ↦ ⟨fun y ↦ (y : ℚ_[3]), isEmbedding_coe_ringHom.continuous⟩
  refine Eq.trans (congrArg _ <| ContinuousMap.ext fun xs ↦ ?_)
    ((iteratedFermionicIntegral_prod (p := 3) (by decide) (K := ℚ_[3]) 2 g).trans ?_)
  · change (xs 0 : ℚ_[3]) * (xs 1 : ℚ_[3]) = ∏ j : Fin 2, g j (xs j); rw [Fin.prod_univ_two]; rfl
  · rw [Fin.prod_univ_two]; simp only [g, fermionicIntegral_id_padic_three.1]; norm_num

/-- Positive `ℚ_[3]` distribution witness at `d = 3` (where `p ∣ d`!):
`I_{-1}(y) = ∑ a < 3, (-1)^a • I_{-1}(a + 3 y) = -1 / 2`. -/
theorem fermionicIntegral_distribution_three_padic_three :
    ∑ a ∈ Finset.range 3, (-1 : ℚ_[3]) ^ a • fermionicIntegral 3 (by decide) (K := ℚ_[3])
        ((⟨fun y : ℤ_[3] ↦ (y : ℚ_[3]), isEmbedding_coe_ringHom.continuous⟩ : C(ℤ_[3], ℚ_[3])).comp
          ⟨fun x ↦ (a : ℤ_[3]) + ((3 : ℕ) : ℤ_[3]) * x, by fun_prop⟩) = -1 / 2 := by
  rw [← fermionicIntegral_distribution_odd (p := 3) (by decide) (K := ℚ_[3]) (d := 3) (by decide)
    ⟨fun y : ℤ_[3] ↦ (y : ℚ_[3]), isEmbedding_coe_ringHom.continuous⟩,
    fermionicIntegral_id_padic_three.1]

/-- Positive `ℂ_[3]` witness via `algebraMap_fermionicIntegral`: `∫_{ℤ_3} y dμ_{-1}(y) = -1 / 2`
in `ℂ_[3]`, exercising base change and the general ultrametric field interface on `ℂ_[p]`. -/
theorem fermionicIntegral_id_padicComplex_three :
    fermionicIntegral 3 (by decide) (K := ℂ_[3])
        ⟨fun y : ℤ_[3] ↦ algebraMap ℚ_[3] ℂ_[3] (y : ℚ_[3]),
          (continuous_algebraMap ℚ_[3] ℂ_[3]).comp isEmbedding_coe_ringHom.continuous⟩ =
      -1 / 2 := by
  have h := algebraMap_fermionicIntegral (p := 3) (by decide) (K := ℂ_[3])
    ⟨fun y : ℤ_[3] ↦ (y : ℚ_[3]), isEmbedding_coe_ringHom.continuous⟩
  rw [fermionicIntegral_id_padic_three.1] at h
  refine Eq.trans (congrArg _ <| ContinuousMap.ext fun _ ↦ rfl) h.symm |>.trans ?_
  simp only [map_neg, map_div₀, map_one, map_ofNat]

/-- Positive `ℂ_[3]` quadratic Witt--Euler witness:
`∫_{ℤ_3} (x + y)^2 dμ_{-1}(y) = x^2 - x` for every `x : ℂ_[3]`. -/
theorem fermionicIntegral_add_sq_padicComplex_three (x : ℂ_[3]) :
    fermionicIntegral 3 (by decide) (K := ℂ_[3])
        ⟨fun y : ℤ_[3] ↦ (x + algebraMap ℚ_[3] ℂ_[3] (y : ℚ_[3])) ^ 2,
          (continuous_const.add ((continuous_algebraMap ℚ_[3] ℂ_[3]).comp
            isEmbedding_coe_ringHom.continuous)).pow 2⟩ = x ^ 2 - x := by
  rw [fermionicIntegral_add_pow (p := 3) (by decide) (K := ℂ_[3]) x 2, Polynomial.euler_two]; simp

/-- Negative `ℚ_[3]` witness (sharpness of oddness): at `d = 2` on the constant `1`,
the LHS equals `1` while the RHS equals `0 ≠ 1`. -/
theorem not_fermionicIntegral_distribution_two_padic_three :
    let c1 : C(ℤ_[3], ℚ_[3]) := ContinuousMap.const ℤ_[3] (1 : ℚ_[3])
    fermionicIntegral 3 (by decide) (K := ℚ_[3]) c1 = 1 ∧
      (∑ a ∈ Finset.range 2, (-1 : ℚ_[3]) ^ a • fermionicIntegral 3 (by decide) (K := ℚ_[3])
        (c1.comp ⟨fun x ↦ (a : ℤ_[3]) + (2 : ℤ_[3]) * x, by fun_prop⟩)) = 0 ∧
      fermionicIntegral 3 (by decide) (K := ℚ_[3]) c1 ≠
        ∑ a ∈ Finset.range 2, (-1 : ℚ_[3]) ^ a • fermionicIntegral 3 (by decide) (K := ℚ_[3])
          (c1.comp ⟨fun x ↦ (a : ℤ_[3]) + (2 : ℤ_[3]) * x, by fun_prop⟩) :=
  ⟨fermionicIntegral_const (by decide) 1, by simp [Finset.sum_range_succ],
    not_fermionicIntegral_distribution_two (p := 3) (by decide) (K := ℚ_[3])⟩

end Witnesses

end PadicInt
