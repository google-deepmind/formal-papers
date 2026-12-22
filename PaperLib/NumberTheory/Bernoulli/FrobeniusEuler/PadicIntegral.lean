module

public import PaperLib.NumberTheory.Bernoulli.FrobeniusEuler.Basic
public import PaperLib.NumberTheory.Padics.DegenerateExp
public import PaperLib.NumberTheory.Padics.FermionicIntegral

/-!
# Bivariate Fermionic $p$-adic $q$-Integrals and Witt–Shiratani–Yamamoto Moments

Under standard Lean axioms, for an odd prime $p \neq 2$, an ultrametric normed field extension
$K / \mathbb{Q}_p$, and a parameter $q \in K$ in the open unit ball $\lVert q - 1 \rVert < 1$,
Kim's fermionic $p$-adic $q$-integral $I_{-q} : C(\mathbb{Z}_p, E) \to E$
(`PadicInt.fermionicQIntegral`) integrates continuous functions on $\mathbb{Z}_p$ against the
bounded measure $\mu_{-q}$ of norm at most $1$.

This module develops the multivariate, exponential, and Frobenius–Euler moment calculus of
`PadicInt.fermionicQIntegral`:
* commutation of `PadicInt.fermionicQIntegral` with continuous semilinear and $K$-linear maps
  (`PaperLib.ContinuousLinearMap.map_fermionicQIntegralₛₗ`,
  `PaperLib.ContinuousLinearMap.map_fermionicQIntegral`), base-change invariance along
  $\mathbb{Q}_p \hookrightarrow K$, termwise series integration
  (`PaperLib.PadicInt.hasSum_fermionicQIntegral`, `PaperLib.PadicInt.fermionicQIntegral_tsum`,
  `PaperLib.PadicInt.fermionicQIntegral_tsum_of_tendsto_norm_zero`), and the bivariate fermionic
  $p$-adic $q$-integral `PaperLib.PadicInt.doubleFermionicQIntegral` together with its two-variable
  Fubini theorem (`PaperLib.PadicInt.doubleFermionicQIntegral_swap`) and product factorization
  (`PaperLib.PadicInt.doubleFermionicQIntegral_mul`);
* the continuous linear-argument $p$-adic exponential `PaperLib.PadicInt.padicExpLinear` sending
  $x \in \mathbb{Z}_p$ to $\exp(x c)$ inside the sharp convergence disc
  $\lVert c \rVert < r_p = p^{-1 / (p - 1)}$ (`Padic.expRadius`), its uniform Taylor series in
  $C(\mathbb{Z}_p, K)$ (`PaperLib.PadicInt.hasSum_padicExpLinear`), unit-ball nonvanishing of
  denominators, and closed-form Kim exponential and twisted-exponential evaluations
  (`PaperLib.PadicInt.fermionicQIntegral_padicQPow_mul_padicExpLinear`,
  `PaperLib.PadicInt.fermionicQIntegral_padicExpLinear`,
  `PaperLib.PadicInt.fermionicQIntegral_padicExpLinear_eq_div_sub_neg_inv`);
* the Witt–Shiratani–Yamamoto moment identities equating
  $\int_{\mathbb{Z}_p} x^n\,\mathrm{d}\mu_{-q}$ with $H_n(-q^{-1})$
  (`PaperLib.PadicInt.fermionicQIntegral_pow`) and
  $\int_{\mathbb{Z}_p} (x + y)^n\,\mathrm{d}\mu_{-q}(x)$ with $H_n(-q^{-1}, y)$
  (`PaperLib.PadicInt.fermionicQIntegral_add_pow`), ultrametric integrality bounds
  $\lVert H_n(-q^{-1}) \rVert \le 1$ and
  $\lVert H_n(-q^{-1}, y) \rVert \le \max(1, \lVert y \rVert)^n$, the convergent $p$-adic
  exponential generating series
  (`PaperLib.PadicInt.hasSum_frobeniusEuler_neg_inv_div_factorial`,
  `PaperLib.PadicInt.hasSum_eval_frobeniusEuler_neg_inv_div_factorial`), and concrete $3$-adic
  benchmark evaluations on $\mathbb{Q}_3$.

## Main definitions

- `PaperLib.PadicInt.doubleFermionicQIntegral`: bivariate fermionic $p$-adic $q$-integral on
  $C(\mathbb{Z}_p \times \mathbb{Z}_p, E)$ as a continuous $K$-linear functional of norm $\le 1$
- `PaperLib.PadicInt.padicExpLinear`: continuous $p$-adic exponential $x \mapsto \exp(x c)$
  in $C(\mathbb{Z}_p, K)$ for $\lVert c \rVert < r_p$

## Main results

- `PaperLib.ContinuousLinearMap.map_fermionicQIntegral`,
  `PaperLib.PadicInt.hasSum_fermionicQIntegral`, `PaperLib.PadicInt.fermionicQIntegral_tsum`:
  commutation of `PadicInt.fermionicQIntegral` with continuous linear maps and convergent series in
  $C(\mathbb{Z}_p, E)$
- `PaperLib.PadicInt.doubleFermionicQIntegral_swap`,
  `PaperLib.PadicInt.doubleFermionicQIntegral_mul`: two-variable Fubini theorem and tensor-product
  factorization
- `PaperLib.PadicInt.hasSum_padicExpLinear`: uniform Taylor expansion of
  `PaperLib.PadicInt.padicExpLinear` for $\lVert c \rVert < r_p$
- `PaperLib.PadicInt.fermionicQIntegral_padicQPow_mul_padicExpLinear`,
  `PaperLib.PadicInt.fermionicQIntegral_padicExpLinear`,
  `PaperLib.PadicInt.fermionicQIntegral_padicExpLinear_eq_div_sub_neg_inv`: closed-form Kim
  integrals of $u^x \exp(x c)$ and $\exp(x c)$
- `PaperLib.PadicInt.fermionicQIntegral_pow`, `PaperLib.PadicInt.fermionicQIntegral_add_pow`,
  `PaperLib.PadicInt.norm_frobeniusEuler_neg_inv_le_one`: Witt–Shiratani–Yamamoto moment formulas
  and ultrametric integrality of Frobenius–Euler numbers at $-q^{-1}$
- `PaperLib.PadicInt.hasSum_frobeniusEuler_neg_inv_div_factorial`,
  `PaperLib.PadicInt.hasSum_eval_frobeniusEuler_neg_inv_div_factorial`: convergent $p$-adic
  exponential generating series for $H_n(-q^{-1})$ and $H_n(-q^{-1}, y)$

## References

- T. Kim, *Symmetry of power sum polynomials and multivariate fermionic $p$-adic invariant integral
  on $\mathbb{Z}_p$*, Russian J. Math. Phys. 16 (2009), no. 1, 93–96,
  doi:10.1134/s1061920809010063.
- T. Kim, *Some identities on the $q$-Euler polynomials of higher order and $q$-Stirling numbers by
  the fermionic $p$-adic integral on $\mathbb{Z}_p$*, Russian J. Math. Phys. 16 (2009), no. 4,
  484–491, doi:10.1134/s1061920809040037.
- T. Kim, *An identity of the symmetry for the Frobenius-Euler polynomials associated with the
  Fermionic $p$-adic invariant $q$-integrals on $\mathbb{Z}_p$*, Rocky Mountain J. Math. 41 (2011),
  no. 1, 239–247, doi:10.1216/rmj-2011-41-1-239.
- N. Koblitz, *$p$-adic Numbers, $p$-adic Analysis, and Zeta-Functions*, Springer US, 1977,
  ISBN 9781468400496, doi:10.1007/978-1-4684-0047-2.
- A. M. Robert, *A Course in $p$-adic Analysis*, Springer New York, 2000, ISBN 9781441931504,
  doi:10.1007/978-1-4757-3254-2.
- K. Shiratani, *Kummer's congruence for generalized Bernoulli numbers and its application*,
  Mem. Fac. Sci. Kyushu Univ. Ser. A 26 (1972), no. 1, 119–138, doi:10.2206/kyushumfs.26.119.
- K. Shiratani and S. Yamamoto, *On a $p$-adic interpolation function for the Euler numbers and its
  derivatives*, Mem. Fac. Sci. Kyushu Univ. Ser. A 39 (1985), no. 1, 113–125,
  doi:10.2206/kyushumfs.39.113.
- H. Tsumura, *On a $p$-adic interpolation of the generalized Euler numbers and its applications*,
  Tokyo J. Math. 10 (1987), no. 2, 281–293, doi:10.3836/tjm/1270134514.
-/

public section

open Filter Topology

namespace PaperLib

/-! ### 1. Linear pushforward, `tsum`, and bivariate fermionic $p$-adic $q$-integral -/

/-- Continuity of the canonical `ℚ_[p]`-algebra map `ℤ_[p] →+* K` composed with a continuous map,
registered for `fun_prop`. -/
@[fun_prop]
theorem PadicInt.continuous_padicIntAlgebraMap_comp {α : Type*} [TopologicalSpace α] {p : ℕ}
    [Fact p.Prime] {K : Type*} [SeminormedRing K] [NormedAlgebra ℚ_[p] K] {g : α → ℤ_[p]}
    (hg : Continuous g) :
    Continuous fun x ↦ TauCeti.padicIntAlgebraMap p K (g x) :=
  (TauCeti.continuous_padicIntAlgebraMap (continuous_algebraMap ℚ_[p] K)).comp hg

/-- Any continuous semilinear map `L : E →SL[σ] F` between complete ultrametric normed spaces
commutes with `PadicInt.fermionicQIntegral` whenever `σ` maps `q` into the open unit ball around
`1`. -/
theorem ContinuousLinearMap.map_fermionicQIntegralₛₗ
    {p : ℕ} [Fact p.Prime] {K K' : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    [NormedField K'] [IsUltrametricDist K'] [NormedAlgebra ℚ_[p] K'] {σ : K →+* K'}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace K E] [IsUltrametricDist E] [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace K' F] [IsUltrametricDist F] [CompleteSpace F]
    (L : E →SL[σ] F) (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (hq' : ‖σ q - 1‖ < 1)
    (f : C(ℤ_[p], E)) :
    L (_root_.PadicInt.fermionicQIntegral p hp2 q hq f) =
      _root_.PadicInt.fermionicQIntegral p hp2 (σ q) hq'
        ⟨fun x ↦ L (f x), L.continuous.comp f.continuous⟩ := by
  refine tendsto_nhds_unique (((L.continuous.tendsto _).comp
      (_root_.PadicInt.tendsto_fermionicQSum hp2 hq f)).congr fun N ↦ ?_)
    (_root_.PadicInt.tendsto_fermionicQSum hp2 hq'
      ⟨fun x ↦ L (f x), L.continuous.comp f.continuous⟩)
  simp only [Function.comp_apply, _root_.PadicInt.fermionicQSum_def, map_smulₛₗ, map_div₀, map_add,
    map_one, map_pow, map_sum, map_neg, ContinuousMap.coe_mk]

/-- Any continuous $K$-linear map `L : E →L[K] F` between complete ultrametric normed $K$-spaces
commutes with `PadicInt.fermionicQIntegral`. -/
theorem ContinuousLinearMap.map_fermionicQIntegral
    {p : ℕ} [Fact p.Prime] {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace K E] [IsUltrametricDist E] [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace K F] [IsUltrametricDist F] [CompleteSpace F]
    (L : E →L[K] F) (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (f : C(ℤ_[p], E)) :
    L (_root_.PadicInt.fermionicQIntegral p hp2 q hq f) =
      _root_.PadicInt.fermionicQIntegral p hp2 q hq
        ⟨fun x ↦ L (f x), L.continuous.comp f.continuous⟩ :=
  ContinuousLinearMap.map_fermionicQIntegralₛₗ L hp2 hq hq f

namespace PadicInt

open _root_.PadicInt

/-- Base-change compatibility: `algebraMap ℚ_[p] K` commutes with `PadicInt.fermionicQIntegral`. -/
theorem algebraMap_fermionicQIntegral {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]
    {q : ℚ_[p]} (hq : ‖q - 1‖ < 1) {hqK : ‖algebraMap ℚ_[p] K q - 1‖ < 1}
    (f : C(ℤ_[p], ℚ_[p])) :
    algebraMap ℚ_[p] K (fermionicQIntegral p hp2 q hq f) =
      fermionicQIntegral p hp2 (algebraMap ℚ_[p] K q) hqK
        ⟨fun x ↦ algebraMap ℚ_[p] K (f x), (continuous_algebraMap ℚ_[p] K).comp f.continuous⟩ :=
  let L : ℚ_[p] →SL[algebraMap ℚ_[p] K] K :=
    { toFun := algebraMap ℚ_[p] K, map_add' := map_add _,
      map_smul' := fun _ _ ↦ by simp only [smul_eq_mul, map_mul],
      cont := continuous_algebraMap ℚ_[p] K }
  ContinuousLinearMap.map_fermionicQIntegralₛₗ L hp2 hq hqK f

section SeriesIntegration
variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
  [IsUltrametricDist E] [CompleteSpace E]

/-- `PadicInt.fermionicQIntegral` preserves convergent `HasSum` series in `C(ℤ_[p], E)`. -/
theorem hasSum_fermionicQIntegral (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) {ι : Type*}
    {g : ι → C(ℤ_[p], E)} {f : C(ℤ_[p], E)} (hg : HasSum g f) :
    HasSum (fun i ↦ fermionicQIntegral p hp2 q hq (g i))
      (fermionicQIntegral p hp2 q hq f) :=
  (fermionicQIntegral p hp2 q hq).hasSum hg

/-- Termwise Kim fermionic $p$-adic $q$-integration of any summable family in `C(ℤ_[p], E)`. -/
theorem fermionicQIntegral_tsum (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) {ι : Type*}
    {g : ι → C(ℤ_[p], E)} (hg : Summable g) :
    fermionicQIntegral p hp2 q hq (∑' i, g i) =
      ∑' i, fermionicQIntegral p hp2 q hq (g i) :=
  (fermionicQIntegral p hp2 q hq).map_tsum hg

/-- Ultrametric termwise integration criterion: if `g : ℕ → C(ℤ_[p], E)` satisfies `‖g n‖ → 0`,
then `g` and `I_{-q} ∘ g` are summable, `x ↦ ∑' n, g n x` is continuous, and
`I_{-q}(x ↦ ∑' n, g n x) = ∑' n, I_{-q}(g n)`. -/
theorem fermionicQIntegral_tsum_of_tendsto_norm_zero (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1)
    {g : ℕ → C(ℤ_[p], E)} (hg : Tendsto (fun n ↦ ‖g n‖) atTop (𝓝 0)) :
    Summable g ∧ Summable (fun n ↦ fermionicQIntegral p hp2 q hq (g n)) ∧
      ∃ hc : Continuous (fun x : ℤ_[p] ↦ ∑' n, g n x),
        fermionicQIntegral p hp2 q hq ⟨fun x ↦ ∑' n, g n x, hc⟩ =
          ∑' n, fermionicQIntegral p hp2 q hq (g n) := by
  have hsum : Summable g := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| by
    rwa [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero]
  have hpt : ∀ x : ℤ_[p], (∑' n, g n) x = ∑' n, g n x :=
    fun x ↦ (ContinuousMap.evalCLM K x).map_tsum hsum
  have hc : Continuous (fun x : ℤ_[p] ↦ ∑' n, g n x) :=
    (funext fun x ↦ (hpt x).symm) ▸ (∑' n, g n).continuous
  refine ⟨hsum, (hasSum_fermionicQIntegral hp2 hq hsum.hasSum).summable, hc, ?_⟩
  rw [show (⟨fun x ↦ ∑' n, g n x, hc⟩ : C(ℤ_[p], E)) = ∑' n, g n from
    ContinuousMap.ext fun x ↦ (hpt x).symm, fermionicQIntegral_tsum hp2 hq hsum]

end SeriesIntegration

/-- **Bivariate (double) Kim fermionic $p$-adic $q$-integral** on `C(ℤ_[p] × ℤ_[p], E)`,
integrating first in `x₁` against $\mu_{-q_1}$ and then in `x₂` against $\mu_{-q_2}$, bundled as a
continuous $K$-linear functional of norm at most `1`. -/
@[expose]
noncomputable def doubleFermionicQIntegral (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] (q₁ : K) (hq₁ : ‖q₁ - 1‖ < 1)
    (q₂ : K) (hq₂ : ‖q₂ - 1‖ < 1) {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
    [IsUltrametricDist E] [CompleteSpace E] : C(ℤ_[p] × ℤ_[p], E) →L[K] E :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        fermionicQIntegral p hp2 q₂ hq₂
          ⟨fun x₂ ↦ fermionicQIntegral p hp2 q₁ hq₁
              ⟨fun x₁ ↦ f (x₁, x₂), f.continuous.comp (continuous_id.prodMk continuous_const)⟩,
            (fermionicQIntegral p hp2 q₁ hq₁).continuous.comp
              ((f.comp ⟨Prod.swap, continuous_swap⟩).curry.continuous.congr fun _ ↦
                ContinuousMap.ext fun _ ↦ by simp)⟩
      map_add' := fun f g ↦ by
        rw [← map_add (fermionicQIntegral p hp2 q₂ hq₂)]
        refine congrArg (fermionicQIntegral p hp2 q₂ hq₂) (ContinuousMap.ext fun x₂ ↦ ?_)
        simp only [ContinuousMap.coe_mk, add_apply]
        rw [← map_add (fermionicQIntegral p hp2 q₁ hq₁)]
        exact congrArg (fermionicQIntegral p hp2 q₁ hq₁) (ContinuousMap.ext fun _ ↦ rfl)
      map_smul' := fun c f ↦ by
        dsimp only [_root_.RingHom.id_apply]
        rw [← map_smul (fermionicQIntegral p hp2 q₂ hq₂)]
        refine congrArg (fermionicQIntegral p hp2 q₂ hq₂) (ContinuousMap.ext fun x₂ ↦ ?_)
        simp only [ContinuousMap.coe_mk, smul_apply]
        rw [← map_smul (fermionicQIntegral p hp2 q₁ hq₁)]
        exact congrArg (fermionicQIntegral p hp2 q₁ hq₁) (ContinuousMap.ext fun _ ↦ rfl) }
    1 fun f ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      exact (norm_fermionicQIntegral_le hp2 hq₂ _).trans <|
        (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x₂ ↦
          (norm_fermionicQIntegral_le hp2 hq₁ _).trans <|
            (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x₁ ↦ f.norm_coe_le_norm (x₁, x₂)

section DoubleFermionicQIntegralAPI
variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
  [IsUltrametricDist E] [CompleteSpace E]

/-- Function-level unfolding of `PaperLib.PadicInt.doubleFermionicQIntegral`. -/
theorem doubleFermionicQIntegral_def (hp2 : p ≠ 2) {q₁ : K} (hq₁ : ‖q₁ - 1‖ < 1) {q₂ : K}
    (hq₂ : ‖q₂ - 1‖ < 1) :
    (doubleFermionicQIntegral p hp2 q₁ hq₁ q₂ hq₂ : C(ℤ_[p] × ℤ_[p], E) → E) =
      fun f ↦
        fermionicQIntegral p hp2 q₂ hq₂
          ⟨fun x₂ ↦ fermionicQIntegral p hp2 q₁ hq₁
              ⟨fun x₁ ↦ f (x₁, x₂), f.continuous.comp (continuous_id.prodMk continuous_const)⟩,
            (fermionicQIntegral p hp2 q₁ hq₁).continuous.comp
              ((f.comp ⟨Prod.swap, continuous_swap⟩).curry.continuous.congr fun _ ↦
                ContinuousMap.ext fun _ ↦ by simp)⟩ := rfl

/-- Evaluating `PaperLib.PadicInt.doubleFermionicQIntegral` on `f : C(ℤ_[p] × ℤ_[p], E)`
integrates first in `x₁` against $\mu_{-q_1}$ and then in `x₂` against $\mu_{-q_2}$. -/
@[grind =]
theorem doubleFermionicQIntegral_apply (hp2 : p ≠ 2) {q₁ : K} (hq₁ : ‖q₁ - 1‖ < 1) {q₂ : K}
    (hq₂ : ‖q₂ - 1‖ < 1) (f : C(ℤ_[p] × ℤ_[p], E)) :
    doubleFermionicQIntegral p hp2 q₁ hq₁ q₂ hq₂ f =
      fermionicQIntegral p hp2 q₂ hq₂
        ⟨fun x₂ ↦ fermionicQIntegral p hp2 q₁ hq₁
            ⟨fun x₁ ↦ f (x₁, x₂), f.continuous.comp (continuous_id.prodMk continuous_const)⟩,
          (fermionicQIntegral p hp2 q₁ hq₁).continuous.comp
            ((f.comp ⟨Prod.swap, continuous_swap⟩).curry.continuous.congr fun _ ↦
              ContinuousMap.ext fun _ ↦ by simp)⟩ := rfl

/-- On constant functions, `PaperLib.PadicInt.doubleFermionicQIntegral` evaluates to the
constant. -/
@[simp, grind =]
theorem doubleFermionicQIntegral_const (hp2 : p ≠ 2) {q₁ : K} (hq₁ : ‖q₁ - 1‖ < 1) {q₂ : K}
    (hq₂ : ‖q₂ - 1‖ < 1) (c : E) :
    doubleFermionicQIntegral p hp2 q₁ hq₁ q₂ hq₂ (ContinuousMap.const (ℤ_[p] × ℤ_[p]) c) = c := by
  rw [doubleFermionicQIntegral_apply]
  refine Eq.trans (congrArg _ <| ContinuousMap.ext fun _ ↦ ?_)
    (fermionicQIntegral_const hp2 hq₂ c)
  exact fermionicQIntegral_const hp2 hq₁ c

/-- Contractive norm bound `‖doubleFermionicQIntegral p hp2 q₁ hq₁ q₂ hq₂ f‖ ≤ ‖f‖`. -/
theorem norm_doubleFermionicQIntegral_le (hp2 : p ≠ 2) {q₁ : K} (hq₁ : ‖q₁ - 1‖ < 1) {q₂ : K}
    (hq₂ : ‖q₂ - 1‖ < 1) (f : C(ℤ_[p] × ℤ_[p], E)) :
    ‖doubleFermionicQIntegral p hp2 q₁ hq₁ q₂ hq₂ f‖ ≤ ‖f‖ := by
  rw [doubleFermionicQIntegral_apply]
  exact (norm_fermionicQIntegral_le hp2 hq₂ _).trans <|
    (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x₂ ↦
      (norm_fermionicQIntegral_le hp2 hq₁ _).trans <|
        (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x₁ ↦ f.norm_coe_le_norm (x₁, x₂)

/-- **Two-variable Fubini theorem** for Kim's fermionic $p$-adic $q$-integral: swapping the
coordinates `(x₁, x₂)` and parameters `(q₁, q₂)` leaves
`PaperLib.PadicInt.doubleFermionicQIntegral` invariant. -/
theorem doubleFermionicQIntegral_swap (hp2 : p ≠ 2) {q₁ : K} (hq₁ : ‖q₁ - 1‖ < 1) {q₂ : K}
    (hq₂ : ‖q₂ - 1‖ < 1) (f : C(ℤ_[p] × ℤ_[p], E)) :
    doubleFermionicQIntegral p hp2 q₁ hq₁ q₂ hq₂ f =
      doubleFermionicQIntegral p hp2 q₂ hq₂ q₁ hq₁
        (f.comp ⟨Prod.swap, continuous_swap⟩) := by
  let g : C(ℤ_[p], C(ℤ_[p], E)) := f.curry
  have hrhs : doubleFermionicQIntegral p hp2 q₂ hq₂ q₁ hq₁
        (f.comp ⟨Prod.swap, continuous_swap⟩) =
      fermionicQIntegral p hp2 q₁ hq₁
        ⟨fun x₁ ↦ fermionicQIntegral p hp2 q₂ hq₂ (g x₁),
          (fermionicQIntegral p hp2 q₂ hq₂).continuous.comp g.continuous⟩ := by
    rw [doubleFermionicQIntegral_apply]
    exact congrArg (fermionicQIntegral p hp2 q₁ hq₁) <| ContinuousMap.ext fun x₁ ↦
      congrArg (fermionicQIntegral p hp2 q₂ hq₂) <| ContinuousMap.ext fun x₂ ↦ by simp [g]
  rw [hrhs, ← PaperLib.ContinuousLinearMap.map_fermionicQIntegral
      (fermionicQIntegral p hp2 q₂ hq₂ (E := E)) hp2 hq₁ g, doubleFermionicQIntegral_apply]
  exact congrArg (fermionicQIntegral p hp2 q₂ hq₂) <| ContinuousMap.ext fun x₂ ↦
    ((PaperLib.ContinuousLinearMap.map_fermionicQIntegral (ContinuousMap.evalCLM K x₂)
        hp2 hq₁ g).trans <|
      congrArg (fermionicQIntegral p hp2 q₁ hq₁) <| ContinuousMap.ext fun x₁ ↦ by simp [g]).symm

/-- Iterated curried representation of `PaperLib.PadicInt.doubleFermionicQIntegral` integrating
first in `x₂` against $\mu_{-q_2}$ and then in `x₁` against $\mu_{-q_1}$. -/
theorem doubleFermionicQIntegral_eq_curry (hp2 : p ≠ 2) {q₁ : K} (hq₁ : ‖q₁ - 1‖ < 1) {q₂ : K}
    (hq₂ : ‖q₂ - 1‖ < 1) (f : C(ℤ_[p] × ℤ_[p], E)) :
    doubleFermionicQIntegral p hp2 q₁ hq₁ q₂ hq₂ f =
      fermionicQIntegral p hp2 q₁ hq₁
        ⟨fun x₁ ↦ fermionicQIntegral p hp2 q₂ hq₂ (f.curry x₁),
          (fermionicQIntegral p hp2 q₂ hq₂).continuous.comp f.curry.continuous⟩ := by
  rw [doubleFermionicQIntegral_swap hp2 hq₁ hq₂ f, doubleFermionicQIntegral_apply]
  exact congrArg (fermionicQIntegral p hp2 q₁ hq₁) <| ContinuousMap.ext fun x₁ ↦
    congrArg (fermionicQIntegral p hp2 q₂ hq₂) <| ContinuousMap.ext fun x₂ ↦ by simp

end DoubleFermionicQIntegralAPI

/-- Operator norm bound `‖doubleFermionicQIntegral p hp2 q₁ hq₁ q₂ hq₂‖ ≤ 1` over any nontrivially
normed ultrametric extension `K / ℚ_[p]`. -/
theorem opNorm_doubleFermionicQIntegral_le {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NontriviallyNormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] {q₁ : K}
    (hq₁ : ‖q₁ - 1‖ < 1) {q₂ : K} (hq₂ : ‖q₂ - 1‖ < 1) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace K E] [IsUltrametricDist E] [CompleteSpace E] :
    ‖doubleFermionicQIntegral p hp2 q₁ hq₁ q₂ hq₂ (E := E)‖ ≤ 1 :=
  _root_.ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    simpa only [one_mul] using norm_doubleFermionicQIntegral_le hp2 hq₁ hq₂ f

/-- **Product factorization** for `PaperLib.PadicInt.doubleFermionicQIntegral`: on a factorized
integrand `(x₁, x₂) ↦ f₁ x₁ * f₂ x₂`, the bivariate integral factors as
`I_{-q₁}(f₁) * I_{-q₂}(f₂)`. -/
theorem doubleFermionicQIntegral_mul {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {K : Type*}
    [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {q₁ : K}
    (hq₁ : ‖q₁ - 1‖ < 1) {q₂ : K} (hq₂ : ‖q₂ - 1‖ < 1) (f₁ f₂ : C(ℤ_[p], K)) :
    doubleFermionicQIntegral p hp2 q₁ hq₁ q₂ hq₂
        ⟨fun z ↦ f₁ z.1 * f₂ z.2, by fun_prop⟩ =
      fermionicQIntegral p hp2 q₁ hq₁ f₁ * fermionicQIntegral p hp2 q₂ hq₂ f₂ := by
  rw [doubleFermionicQIntegral_apply, ← smul_eq_mul, ← map_smul]
  refine congrArg (fermionicQIntegral p hp2 q₂ hq₂) <| ContinuousMap.ext fun x₂ ↦ ?_
  change fermionicQIntegral p hp2 q₁ hq₁ ⟨fun x₁ ↦ f₁ x₁ * f₂ x₂, _⟩ =
    fermionicQIntegral p hp2 q₁ hq₁ f₁ * f₂ x₂
  rw [show (⟨fun x₁ ↦ f₁ x₁ * f₂ x₂, by fun_prop⟩ : C(ℤ_[p], K)) = (f₂ x₂) • f₁ from
      ContinuousMap.ext fun x₁ ↦ mul_comm (f₁ x₁) (f₂ x₂),
    map_smul, smul_eq_mul, mul_comm]

/-! ### 2. Continuous $p$-adic exponential integrands and closed-form Kim integrals -/

/-- Continuous linear-argument $p$-adic exponential $x \mapsto \exp(x c)$ in `C(ℤ_[p], K)` for
`‖c‖ < Padic.expRadius p`. -/
@[expose] noncomputable def padicExpLinear (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] (c : K)
    (hc : ‖c‖ < Padic.expRadius p) : C(ℤ_[p], K) :=
  ⟨fun x ↦ Padic.exp (TauCeti.padicIntAlgebraMap p K x * c),
    ((Padic.contDiffOne_exp_add (p := p) (x := (0 : K)) (t := c)
      (by simpa [norm_zero] using hc)).continuous).congr fun _ ↦ by simp⟩

section UnitBallNonvanishing
variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K]

/-- For an odd prime `p ≠ 2` and `‖q - 1‖ < 1`, the Frobenius–Euler parameter `-q⁻¹` satisfies
`-q⁻¹ ≠ 1`. -/
theorem neg_inv_ne_one (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) : -q⁻¹ ≠ 1 := by
  have hq0 : q ≠ 0 := ne_zero_of_norm_sub_one_lt_one hq
  have hq1 : 1 + q ≠ 0 := by simpa only [zpow_one] using one_add_zpow_ne_zero hp2 hq 1
  intro h; apply hq1
  have hmul := congrArg (q * ·) h
  rw [mul_neg, mul_inv_cancel₀ hq0, mul_one] at hmul
  linear_combination -hmul

end UnitBallNonvanishing

section ExpRadiusHelpers
variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K]

private lemma norm_padicIntAlgebraMap_mul_lt {c : K} {r : ℝ} (hc : ‖c‖ < r) (x : ℤ_[p]) :
    ‖TauCeti.padicIntAlgebraMap p K x * c‖ < r := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg c)
    (TauCeti.norm_padicIntAlgebraMap_le_one norm_one.le x)).trans_lt hc

private lemma norm_pow_div_factorial_le_div_expRadius (z : K) (n : ℕ) :
    ‖z ^ n / (n.factorial : K)‖ ≤ (‖z‖ / Padic.expRadius p) ^ n := by
  have hr : Padic.expRadius p ≠ 0 := (Padic.expRadius_pos (p := p)).ne'
  rw [norm_div, norm_pow, div_eq_mul_inv, div_pow, ← norm_inv,
    show ‖z‖ ^ n * ‖((n.factorial : K)⁻¹)‖ =
        (‖z‖ ^ n / Padic.expRadius p ^ n) *
          (‖((n.factorial : K)⁻¹)‖ * Padic.expRadius p ^ n) by field_simp [hr]]
  exact mul_le_of_le_one_right
    (div_nonneg (by positivity) (pow_nonneg Padic.expRadius_pos.le n))
    (Padic.norm_inv_natCast_factorial_mul_expRadius_pow_le_one (p := p) (K := K) n)

variable [CompleteSpace K]

/-- Summability of the uniform Taylor series of `PaperLib.PadicInt.padicExpLinear` in
`C(ℤ_[p], K)`. -/
theorem summable_padicExpLinear_term (c : K) (hc : ‖c‖ < Padic.expRadius p) :
    Summable fun n : ℕ ↦
      (c ^ n / (n.factorial : K)) •
        (⟨fun x : ℤ_[p] ↦ TauCeti.padicIntAlgebraMap p K x ^ n, by fun_prop⟩ : C(ℤ_[p], K)) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ ↦ (‖c‖ / Padic.expRadius p) ^ n)
    (summable_geometric_of_lt_one (div_nonneg (norm_nonneg c) Padic.expRadius_pos.le)
      ((div_lt_one Padic.expRadius_pos).mpr hc)) fun n ↦ ?_
  rw [norm_smul]
  have hpow : ‖(⟨fun x : ℤ_[p] ↦ TauCeti.padicIntAlgebraMap p K x ^ n, by fun_prop⟩ :
      C(ℤ_[p], K))‖ ≤ 1 :=
    (ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ by
      rw [ContinuousMap.coe_mk, norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (TauCeti.norm_padicIntAlgebraMap_le_one norm_one.le x)
  exact (mul_le_of_le_one_right (norm_nonneg _) hpow).trans
    (norm_pow_div_factorial_le_div_expRadius c n)

end ExpRadiusHelpers

section PadicExpLinearAPI
variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- Definitional unfolding of `PaperLib.PadicInt.padicExpLinear`. -/
theorem padicExpLinear_def (c : K) (hc : ‖c‖ < Padic.expRadius p) :
    padicExpLinear p c hc =
      ⟨fun x ↦ Padic.exp (TauCeti.padicIntAlgebraMap p K x * c),
        (padicExpLinear p c hc).continuous⟩ := rfl

/-- Pointwise evaluation of `PaperLib.PadicInt.padicExpLinear`. -/
@[grind =]
theorem padicExpLinear_apply (c : K) (hc : ‖c‖ < Padic.expRadius p) (x : ℤ_[p]) :
    padicExpLinear p c hc x = Padic.exp (TauCeti.padicIntAlgebraMap p K x * c) := rfl

/-- At parameter `c = 0`, `PaperLib.PadicInt.padicExpLinear` is the constant continuous
function `1`. -/
@[simp, grind =]
theorem padicExpLinear_zero_left {hc : ‖(0 : K)‖ < Padic.expRadius p} :
    padicExpLinear p (0 : K) hc = 1 := by ext x; simp [padicExpLinear_apply]

/-- Evaluating `PaperLib.PadicInt.padicExpLinear` at `0 : ℤ_[p]` gives `1`. -/
@[simp, grind =]
theorem padicExpLinear_zero_right (c : K) (hc : ‖c‖ < Padic.expRadius p) :
    padicExpLinear p c hc 0 = 1 := by simp [padicExpLinear_apply]

/-- Evaluating `PaperLib.PadicInt.padicExpLinear` at `1 : ℤ_[p]` gives `Padic.exp c`. -/
@[simp, grind =]
theorem padicExpLinear_one_right (c : K) (hc : ‖c‖ < Padic.expRadius p) :
    padicExpLinear p c hc 1 = Padic.exp c := by simp [padicExpLinear_apply]

/-- Additive-to-multiplicative law in the parameter `c : K` for
`PaperLib.PadicInt.padicExpLinear`. -/
theorem padicExpLinear_add_left {c₁ c₂ : K} (hc₁ : ‖c₁‖ < Padic.expRadius p)
    (hc₂ : ‖c₂‖ < Padic.expRadius p) {hc₁₂ : ‖c₁ + c₂‖ < Padic.expRadius p} :
    padicExpLinear p (c₁ + c₂) hc₁₂ = padicExpLinear p c₁ hc₁ * padicExpLinear p c₂ hc₂ := by
  ext x
  simp only [padicExpLinear_apply, mul_apply, mul_add]
  exact Padic.exp_add (norm_padicIntAlgebraMap_mul_lt hc₁ x)
    (norm_padicIntAlgebraMap_mul_lt hc₂ x)

/-- Additive-to-multiplicative law in the variable `x : ℤ_[p]` for
`PaperLib.PadicInt.padicExpLinear`. -/
theorem padicExpLinear_add_right (c : K) (hc : ‖c‖ < Padic.expRadius p) (x₁ x₂ : ℤ_[p]) :
    padicExpLinear p c hc (x₁ + x₂) =
      padicExpLinear p c hc x₁ * padicExpLinear p c hc x₂ := by
  simp only [padicExpLinear_apply]
  rw [map_add, add_mul]
  exact Padic.exp_add (norm_padicIntAlgebraMap_mul_lt hc x₁)
    (norm_padicIntAlgebraMap_mul_lt hc x₂)

/-- Specialization of `PaperLib.PadicInt.padicExpLinear` at `n : ℕ` equals `Padic.exp c ^ n`. -/
theorem padicExpLinear_natCast (c : K) (hc : ‖c‖ < Padic.expRadius p) (n : ℕ) :
    padicExpLinear p c hc (n : ℤ_[p]) = Padic.exp c ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, padicExpLinear_add_right, ih, padicExpLinear_one_right, pow_succ]

/-- Every value of `PaperLib.PadicInt.padicExpLinear` on `ℤ_[p]` has norm `1`. -/
theorem norm_padicExpLinear_apply_eq_one (c : K) (hc : ‖c‖ < Padic.expRadius p) (x : ℤ_[p]) :
    ‖padicExpLinear p c hc x‖ = 1 :=
  Padic.norm_exp_eq_one (norm_padicIntAlgebraMap_mul_lt hc x)

/-- Uniform Taylor series expansion of `PaperLib.PadicInt.padicExpLinear` in `C(ℤ_[p], K)`. -/
theorem hasSum_padicExpLinear (c : K) (hc : ‖c‖ < Padic.expRadius p) :
    HasSum
      (fun n : ℕ ↦
        (c ^ n / (n.factorial : K)) •
          (⟨fun x : ℤ_[p] ↦ TauCeti.padicIntAlgebraMap p K x ^ n, by fun_prop⟩ : C(ℤ_[p], K)))
      (padicExpLinear p c hc) := by
  have hsum := (summable_padicExpLinear_term (p := p) c hc).hasSum
  suffices h : ∑' n : ℕ,
      (c ^ n / (n.factorial : K)) •
        (⟨fun x : ℤ_[p] ↦ TauCeti.padicIntAlgebraMap p K x ^ n, by fun_prop⟩ : C(ℤ_[p], K)) =
      padicExpLinear p c hc from h ▸ hsum
  ext x
  have hev : HasSum (fun n : ℕ ↦ (n.factorial : K)⁻¹ * (TauCeti.padicIntAlgebraMap p K x * c) ^ n)
      _ := ((ContinuousMap.evalCLM K x).hasSum hsum).congr_fun fun n ↦ by
    simp only [ContinuousMap.evalCLM_apply, smul_apply, ContinuousMap.coe_mk,
      smul_eq_mul, div_eq_mul_inv]
    rw [mul_pow]; ring
  exact hev.unique (Padic.hasSum_exp (norm_padicIntAlgebraMap_mul_lt hc x))

/-- `tsum` form of the uniform Taylor series of `PaperLib.PadicInt.padicExpLinear` in
`C(ℤ_[p], K)`. -/
theorem tsum_padicExpLinear (c : K) (hc : ‖c‖ < Padic.expRadius p) :
    (∑' n : ℕ,
      (c ^ n / (n.factorial : K)) •
        (⟨fun x : ℤ_[p] ↦ TauCeti.padicIntAlgebraMap p K x ^ n, by fun_prop⟩ : C(ℤ_[p], K))) =
      padicExpLinear p c hc :=
  (hasSum_padicExpLinear c hc).tsum_eq

/-- Whenever `‖c‖ < Padic.expRadius p`, `Padic.exp c` lies in the open unit ball around `1`. -/
theorem norm_exp_sub_one_lt_one {c : K} (hc : ‖c‖ < Padic.expRadius p) :
    ‖Padic.exp c - 1‖ < 1 :=
  (Padic.norm_exp_sub_one_eq hc).trans_lt (hc.trans Padic.expRadius_lt_one)

/-- For odd `p ≠ 2`, `‖q - 1‖ < 1`, and `‖c‖ < Padic.expRadius p`, `q * Padic.exp c + 1 ≠ 0`. -/
theorem q_mul_exp_add_one_ne_zero (hp2 : p ≠ 2) {q c : K} (hq : ‖q - 1‖ < 1)
    (hc : ‖c‖ < Padic.expRadius p) : q * Padic.exp c + 1 ≠ 0 := by
  rw [add_comm]
  simpa only [zpow_one] using
    one_add_zpow_ne_zero hp2 (norm_mul_sub_one_lt_one hq (norm_exp_sub_one_lt_one hc)) 1

/-- For odd `p ≠ 2`, `‖q - 1‖ < 1`, `‖u - 1‖ < 1`, and `‖c‖ < Padic.expRadius p`,
`q * u * Padic.exp c + 1 ≠ 0`. -/
theorem q_mul_mul_exp_add_one_ne_zero (hp2 : p ≠ 2) {q u c : K} (hq : ‖q - 1‖ < 1)
    (hu : ‖u - 1‖ < 1) (hc : ‖c‖ < Padic.expRadius p) :
    q * u * Padic.exp c + 1 ≠ 0 := by
  rw [add_comm]
  simpa only [zpow_one] using one_add_zpow_ne_zero hp2
    (norm_mul_sub_one_lt_one (norm_mul_sub_one_lt_one hq hu) (norm_exp_sub_one_lt_one hc)) 1

/-- For odd `p ≠ 2`, `‖q - 1‖ < 1`, and `‖c‖ < Padic.expRadius p`,
`Padic.exp c - (-q)⁻¹ ≠ 0`. -/
theorem exp_sub_neg_inv_ne_zero (hp2 : p ≠ 2) {q c : K} (hq : ‖q - 1‖ < 1)
    (hc : ‖c‖ < Padic.expRadius p) : Padic.exp c - (-q)⁻¹ ≠ 0 := by
  have hq0 : q ≠ 0 := ne_zero_of_norm_sub_one_lt_one hq
  intro h; rw [inv_neg, sub_neg_eq_add] at h
  refine q_mul_exp_add_one_ne_zero hp2 hq hc ?_
  have hmul := congrArg (q * ·) h
  rw [mul_add, mul_inv_cancel₀ hq0, mul_zero] at hmul
  exact hmul

/-- **Closed-form Kim integral of a twisted exponential**: for odd `p ≠ 2`, `‖q - 1‖ < 1`,
`‖u - 1‖ < 1`, and `‖c‖ < Padic.expRadius p`,
`∫_{ℤ_p} u^x exp(x c) dμ_{-q}(x) = (1 + q) / (q u exp(c) + 1)`. -/
theorem fermionicQIntegral_padicQPow_mul_padicExpLinear (hp2 : p ≠ 2) {q u c : K}
    (hq : ‖q - 1‖ < 1) (hu : ‖u - 1‖ < 1) (hc : ‖c‖ < Padic.expRadius p) :
    fermionicQIntegral p hp2 q hq (padicQPow p u hu * padicExpLinear p c hc) =
      (1 + q) / (q * u * Padic.exp c + 1) := by
  set f : C(ℤ_[p], K) := padicQPow p u hu * padicExpLinear p c hc
  have hshift := fermionicQIntegral_shift_eq hp2 hq f
  have hcomp : f.comp ⟨fun x ↦ x + 1, by fun_prop⟩ = (u * Padic.exp c) • f := by
    ext x
    simp only [f, ContinuousMap.comp_apply, ContinuousMap.coe_mk, mul_apply,
      smul_apply, smul_eq_mul, padicQPow_add, padicQPow_one_right,
      padicExpLinear_add_right, padicExpLinear_one_right]
    ring
  have hf0 : f 0 = 1 := by simp [f]
  rw [hcomp, map_smul, hf0] at hshift
  simp only [smul_eq_mul, mul_one] at hshift
  refine eq_div_of_mul_eq (q_mul_mul_exp_add_one_ne_zero hp2 hq hu hc) ?_
  linear_combination hshift

/-- **Closed-form Kim exponential integral**: for odd `p ≠ 2`, `‖q - 1‖ < 1`, and
`‖c‖ < Padic.expRadius p`, `∫_{ℤ_p} exp(x c) dμ_{-q}(x) = (1 + q) / (q exp(c) + 1)`. -/
theorem fermionicQIntegral_padicExpLinear (hp2 : p ≠ 2) {q c : K} (hq : ‖q - 1‖ < 1)
    (hc : ‖c‖ < Padic.expRadius p) :
    fermionicQIntegral p hp2 q hq (padicExpLinear p c hc) =
      (1 + q) / (q * Padic.exp c + 1) := by
  have h1 : padicQPow p (1 : K) (by simp) * padicExpLinear p c hc = padicExpLinear p c hc := by
    ext x; simp
  simpa only [h1, mul_one] using
    fermionicQIntegral_padicQPow_mul_padicExpLinear hp2 hq (u := (1 : K)) (by simp) hc

/-- Frobenius–Euler kernel form of the Kim exponential integral: for odd `p ≠ 2`, `‖q - 1‖ < 1`,
and `‖c‖ < Padic.expRadius p`,
`∫_{ℤ_p} exp(x c) dμ_{-q}(x) = (1 - (-q)⁻¹) / (exp(c) - (-q)⁻¹)`. -/
theorem fermionicQIntegral_padicExpLinear_eq_div_sub_neg_inv (hp2 : p ≠ 2) {q c : K}
    (hq : ‖q - 1‖ < 1) (hc : ‖c‖ < Padic.expRadius p) :
    fermionicQIntegral p hp2 q hq (padicExpLinear p c hc) =
      (1 - (-q)⁻¹) / (Padic.exp c - (-q)⁻¹) := by
  have hq0 : q ≠ 0 := ne_zero_of_norm_sub_one_lt_one hq
  rw [fermionicQIntegral_padicExpLinear hp2 hq hc,
    div_eq_div_iff (q_mul_exp_add_one_ne_zero hp2 hq hc) (exp_sub_neg_inv_ne_zero hp2 hq hc),
    inv_neg]
  field_simp [hq0]; ring

end PadicExpLinearAPI

/-! ### 3. Witt–Shiratani–Yamamoto moments and convergent $p$-adic generating series -/

section UltrametricIntegrality
variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K]

/-- **Ultrametric integrality of Frobenius–Euler numbers**: for odd `p ≠ 2` and `‖q - 1‖ < 1` in
any ultrametric normed field extension `K / ℚ_[p]`, `‖H_n(-q⁻¹)‖ ≤ 1` for every `n : ℕ`. -/
theorem norm_frobeniusEuler_neg_inv_le_one (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (n : ℕ) :
    ‖PaperLib.frobeniusEuler (-q⁻¹) n‖ ≤ 1 := by
  have hq0 : q ≠ 0 := ne_zero_of_norm_sub_one_lt_one hq
  have hnorm_sub : ‖-q⁻¹ - 1‖ = 1 := by
    rw [show -q⁻¹ - 1 = -q⁻¹ * (1 + q) by field_simp [hq0]; ring,
      norm_mul, norm_neg, norm_inv, norm_eq_one_of_norm_sub_one_lt_one hq,
      show ‖1 + q‖ = 1 by simpa only [zpow_one] using norm_one_add_zpow_eq_one hp2 hq 1,
      inv_one, one_mul]
  refine Nat.strong_induction_on n fun n ih ↦ ?_
  cases n with
  | zero => simp
  | succ m =>
    rw [PaperLib.frobeniusEuler_succ, norm_mul, norm_inv, hnorm_sub, inv_one, one_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k hk ↦ ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one K _)).trans
      (ih k (Finset.mem_range.mp hk))

/-- **Ultrametric bound on Frobenius–Euler polynomial values**: for odd `p ≠ 2`, `‖q - 1‖ < 1`,
`y : K`, and `n : ℕ`, `‖H_n(-q⁻¹, y)‖ ≤ max 1 ‖y‖ ^ n`. -/
theorem norm_eval_frobeniusEuler_neg_inv_le (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (y : K)
    (n : ℕ) :
    ‖(PaperLib.Polynomial.frobeniusEuler (-q⁻¹) n).eval y‖ ≤ max 1 ‖y‖ ^ n := by
  rw [PaperLib.Polynomial.eval_frobeniusEuler]
  have hM0 : 0 ≤ max 1 ‖y‖ := le_max_of_le_left zero_le_one
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hM0 n) fun l _ ↦ ?_
  rw [norm_mul, norm_mul, norm_pow]
  have h1 : ‖(n.choose l : K)‖ * ‖PaperLib.frobeniusEuler (-q⁻¹) l‖ ≤ 1 :=
    (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one K _)).trans
      (norm_frobeniusEuler_neg_inv_le_one hp2 hq l)
  have h2 : ‖y‖ ^ (n - l) ≤ max 1 ‖y‖ ^ n :=
    (pow_le_pow_left₀ (norm_nonneg y) (le_max_right 1 ‖y‖) (n - l)).trans
      (pow_le_pow_right₀ (le_max_left 1 ‖y‖) (Nat.sub_le n l))
  exact (mul_le_mul h1 h2 (by positivity) zero_le_one).trans_eq (one_mul _)

/-- Norm-summability (absolute convergence) of the $p$-adic Frobenius–Euler polynomial generating
series whenever `‖t‖ < Padic.expRadius p` and `‖y * t‖ < Padic.expRadius p`. -/
theorem summable_norm_eval_frobeniusEuler_neg_inv_div_factorial (hp2 : p ≠ 2) {q y t : K}
    (hq : ‖q - 1‖ < 1) (ht : ‖t‖ < Padic.expRadius p) (hyt : ‖y * t‖ < Padic.expRadius p) :
    Summable fun n : ℕ ↦
      ‖(PaperLib.Polynomial.frobeniusEuler (-q⁻¹) n).eval y * t ^ n / (n.factorial : K)‖ := by
  have hmax : max 1 ‖y‖ * ‖t‖ < Padic.expRadius p := by
    rw [max_mul_of_nonneg _ _ (norm_nonneg t), one_mul, ← norm_mul]; exact max_lt ht hyt
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_geometric_of_lt_one
      (div_nonneg (mul_nonneg (le_max_of_le_left zero_le_one) (norm_nonneg t))
        Padic.expRadius_pos.le)
      ((div_lt_one Padic.expRadius_pos).mpr hmax))
  rw [mul_div_assoc, norm_mul]
  exact (mul_le_mul (norm_eval_frobeniusEuler_neg_inv_le hp2 hq y n)
    (norm_pow_div_factorial_le_div_expRadius t n) (norm_nonneg _)
    (pow_nonneg (le_max_of_le_left zero_le_one) n)).trans_eq (by rw [← mul_pow]; congr 1; ring)

end UltrametricIntegrality

section WittMomentsAndGeneratingSeries
variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- **Witt–Shiratani–Yamamoto monomial moment formula**: for odd `p ≠ 2`, `‖q - 1‖ < 1`, and
`n : ℕ`, `∫_{ℤ_p} x^n dμ_{-q}(x) = H_n(-q⁻¹)`. -/
theorem fermionicQIntegral_pow (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (n : ℕ) :
    fermionicQIntegral p hp2 q hq
        ⟨fun x : ℤ_[p] ↦ TauCeti.padicIntAlgebraMap p K x ^ n, by fun_prop⟩ =
      PaperLib.frobeniusEuler (-q⁻¹) n := by
  have hq0 : q ≠ 0 := ne_zero_of_norm_sub_one_lt_one hq
  have hq1 : 1 + q ≠ 0 := by simpa only [zpow_one] using one_add_zpow_ne_zero hp2 hq 1
  let P : ℕ → C(ℤ_[p], K) :=
    fun m ↦ ⟨fun x : ℤ_[p] ↦ TauCeti.padicIntAlgebraMap p K x ^ m, by fun_prop⟩
  change fermionicQIntegral p hp2 q hq (P n) = PaperLib.frobeniusEuler (-q⁻¹) n
  refine Nat.strong_induction_on n fun n ih ↦ ?_
  cases n with
  | zero =>
    rw [PaperLib.frobeniusEuler_zero,
      show P 0 = ContinuousMap.const ℤ_[p] (1 : K) by ext x; simp [P],
      fermionicQIntegral_const]
  | succ m =>
    have hshift := fermionicQIntegral_shift_eq hp2 hq (P (m + 1))
    have hbinom : (P (m + 1)).comp ⟨fun x ↦ x + 1, by fun_prop⟩ =
        P (m + 1) + ∑ k ∈ Finset.range (m + 1), ((m + 1).choose k : K) • P k := by
      ext x
      simp only [P, ContinuousMap.comp_apply, ContinuousMap.coe_mk, add_apply,
        FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
      rw [map_add, map_one, add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one,
        Nat.sub_self, pow_zero, mul_one, mul_one, add_comm]
      exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by rw [one_pow, mul_one, mul_comm])
    have h0 : P (m + 1) 0 = 0 := by simp [P]
    rw [hbinom, map_add, map_sum, h0] at hshift
    simp only [map_smul, smul_eq_mul, mul_zero] at hshift
    have hsum_ih : ∑ k ∈ Finset.range (m + 1),
          ((m + 1).choose k : K) * fermionicQIntegral p hp2 q hq (P k) =
        ∑ k ∈ Finset.range (m + 1), ((m + 1).choose k : K) * PaperLib.frobeniusEuler (-q⁻¹) k :=
      Finset.sum_congr rfl fun k hk ↦ congrArg _ (ih k (Finset.mem_range.mp hk))
    have hrec : (1 + q) * (-q⁻¹ - 1)⁻¹ = -q := by
      have hsub : -q⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr (neg_inv_ne_one hp2 hq)
      refine mul_right_cancel₀ hsub ?_
      rw [mul_assoc, inv_mul_cancel₀ hsub, mul_one]; field_simp [hq0]; ring
    refine mul_left_cancel₀ hq1 ?_
    rw [PaperLib.frobeniusEuler_succ, ← mul_assoc, hrec, ← hsum_ih]
    linear_combination hshift

/-- **Witt–Shiratani–Yamamoto polynomial moment formula**: for odd `p ≠ 2`, `‖q - 1‖ < 1`,
`y : K`, and `n : ℕ`, `∫_{ℤ_p} (x + y)^n dμ_{-q}(x) = H_n(-q⁻¹, y)`. -/
theorem fermionicQIntegral_add_pow (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (y : K)
    (n : ℕ) :
    fermionicQIntegral p hp2 q hq
        ⟨fun x : ℤ_[p] ↦ (TauCeti.padicIntAlgebraMap p K x + y) ^ n, by fun_prop⟩ =
      (PaperLib.Polynomial.frobeniusEuler (-q⁻¹) n).eval y := by
  have hexp : (⟨fun x : ℤ_[p] ↦ (TauCeti.padicIntAlgebraMap p K x + y) ^ n, by fun_prop⟩ :
        C(ℤ_[p], K)) =
      ∑ l ∈ Finset.range (n + 1),
        ((n.choose l : K) * y ^ (n - l)) •
          ⟨fun x : ℤ_[p] ↦ TauCeti.padicIntAlgebraMap p K x ^ l, by fun_prop⟩ := by
    ext x
    simp only [ContinuousMap.coe_mk, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, smul_eq_mul, add_pow]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hexp, map_sum, PaperLib.Polynomial.eval_frobeniusEuler]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, smul_eq_mul, fermionicQIntegral_pow hp2 hq l]; ring

/-- Commuted polynomial moment formula: for odd `p ≠ 2`, `‖q - 1‖ < 1`, `y : K`, and `n : ℕ`,
`∫_{ℤ_p} (y + x)^n dμ_{-q}(x) = H_n(-q⁻¹, y)`. -/
theorem fermionicQIntegral_const_add_pow (hp2 : p ≠ 2) {q : K} (hq : ‖q - 1‖ < 1) (y : K)
    (n : ℕ) :
    fermionicQIntegral p hp2 q hq
        ⟨fun x : ℤ_[p] ↦ (y + TauCeti.padicIntAlgebraMap p K x) ^ n, by fun_prop⟩ =
      (PaperLib.Polynomial.frobeniusEuler (-q⁻¹) n).eval y := by
  rw [show (⟨fun x : ℤ_[p] ↦ (y + TauCeti.padicIntAlgebraMap p K x) ^ n, by fun_prop⟩ :
        C(ℤ_[p], K)) =
      ⟨fun x : ℤ_[p] ↦ (TauCeti.padicIntAlgebraMap p K x + y) ^ n, by fun_prop⟩ from
      ContinuousMap.ext fun x ↦ by dsimp only [ContinuousMap.coe_mk]; rw [add_comm],
    fermionicQIntegral_add_pow hp2 hq y n]

/-- **Convergent $p$-adic exponential generating series of Frobenius–Euler numbers**: for odd
`p ≠ 2`, `‖q - 1‖ < 1`, and `‖t‖ < Padic.expRadius p`,
`∑_{n=0}^∞ H_n(-q⁻¹) t^n / n! = (1 - (-q)⁻¹) / (exp(t) - (-q)⁻¹)`. -/
theorem hasSum_frobeniusEuler_neg_inv_div_factorial (hp2 : p ≠ 2) {q t : K}
    (hq : ‖q - 1‖ < 1) (ht : ‖t‖ < Padic.expRadius p) :
    HasSum (fun n : ℕ ↦ PaperLib.frobeniusEuler (-q⁻¹) n * t ^ n / (n.factorial : K))
      ((1 - (-q)⁻¹) / (Padic.exp t - (-q)⁻¹)) := by
  have h : HasSum (fun n : ℕ ↦ PaperLib.frobeniusEuler (-q⁻¹) n * t ^ n / (n.factorial : K))
      (fermionicQIntegral p hp2 q hq (padicExpLinear p t ht)) :=
    (hasSum_fermionicQIntegral hp2 hq (hasSum_padicExpLinear (p := p) t ht)).congr_fun fun n ↦ by
      rw [map_smul, smul_eq_mul, fermionicQIntegral_pow hp2 hq n]; ring
  rwa [fermionicQIntegral_padicExpLinear_eq_div_sub_neg_inv hp2 hq ht] at h

/-- `tsum` evaluation of the $p$-adic exponential generating series of Frobenius–Euler numbers
inside `Padic.expRadius p`. -/
theorem tsum_frobeniusEuler_neg_inv_div_factorial (hp2 : p ≠ 2) {q t : K}
    (hq : ‖q - 1‖ < 1) (ht : ‖t‖ < Padic.expRadius p) :
    (∑' n : ℕ, PaperLib.frobeniusEuler (-q⁻¹) n * t ^ n / (n.factorial : K)) =
      (1 - (-q)⁻¹) / (Padic.exp t - (-q)⁻¹) :=
  (hasSum_frobeniusEuler_neg_inv_div_factorial hp2 hq ht).tsum_eq

/-- **Convergent $p$-adic exponential generating series of Frobenius–Euler polynomials**: for odd
`p ≠ 2`, `‖q - 1‖ < 1`, `‖t‖ < Padic.expRadius p`, and `‖y * t‖ < Padic.expRadius p`,
`∑_{n=0}^∞ H_n(-q⁻¹, y) t^n / n! = ((1 - (-q)⁻¹) / (exp(t) - (-q)⁻¹)) * exp(y t)`. -/
theorem hasSum_eval_frobeniusEuler_neg_inv_div_factorial (hp2 : p ≠ 2) {q y t : K}
    (hq : ‖q - 1‖ < 1) (ht : ‖t‖ < Padic.expRadius p) (hyt : ‖y * t‖ < Padic.expRadius p) :
    HasSum
      (fun n : ℕ ↦
        (PaperLib.Polynomial.frobeniusEuler (-q⁻¹) n).eval y * t ^ n / (n.factorial : K))
      ((1 - (-q)⁻¹) / (Padic.exp t - (-q)⁻¹) * Padic.exp (y * t)) := by
  let fn : ℕ → C(ℤ_[p], K) := fun n ↦
    (t ^ n / (n.factorial : K)) •
      ⟨fun x : ℤ_[p] ↦ (TauCeti.padicIntAlgebraMap p K x + y) ^ n, by fun_prop⟩
  have hmax : max 1 ‖y‖ * ‖t‖ < Padic.expRadius p := by
    rw [max_mul_of_nonneg _ _ (norm_nonneg t), one_mul, ← norm_mul]; exact max_lt ht hyt
  have hfn_sum : Summable fn := by
    refine Summable.of_norm_bounded
      (g := fun n : ℕ ↦ (max 1 ‖y‖ * ‖t‖ / Padic.expRadius p) ^ n)
      (summable_geometric_of_lt_one
        (div_nonneg (mul_nonneg (le_max_of_le_left zero_le_one) (norm_nonneg t))
          Padic.expRadius_pos.le)
        ((div_lt_one Padic.expRadius_pos).mpr hmax)) fun n ↦ ?_
    rw [norm_smul]
    have hpow : ‖(⟨fun x : ℤ_[p] ↦ (TauCeti.padicIntAlgebraMap p K x + y) ^ n, by fun_prop⟩ :
        C(ℤ_[p], K))‖ ≤ max 1 ‖y‖ ^ n :=
      (ContinuousMap.norm_le _ (pow_nonneg (le_max_of_le_left zero_le_one) n)).mpr fun x ↦ by
        rw [ContinuousMap.coe_mk, norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((IsUltrametricDist.norm_add_le_max _ _).trans
            (max_le_max (TauCeti.norm_padicIntAlgebraMap_le_one norm_one.le x) le_rfl)) n
    exact ((mul_le_mul (norm_pow_div_factorial_le_div_expRadius t n) hpow (norm_nonneg _)
      (pow_nonneg (div_nonneg (norm_nonneg t) Padic.expRadius_pos.le) n))).trans_eq
      (by rw [← mul_pow]; congr 1; ring)
  have hfn_hasSum : HasSum fn (Padic.exp (y * t) • padicExpLinear p t ht) := by
    suffices h : ∑' n : ℕ, fn n = Padic.exp (y * t) • padicExpLinear p t ht from
      h ▸ hfn_sum.hasSum
    ext x
    have hxt : ‖(TauCeti.padicIntAlgebraMap p K x + y) * t‖ < Padic.expRadius p := by
      rw [add_mul]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
        (max_lt (norm_padicIntAlgebraMap_mul_lt ht x) hyt)
    have hev : HasSum
        (fun n : ℕ ↦ (n.factorial : K)⁻¹ * ((TauCeti.padicIntAlgebraMap p K x + y) * t) ^ n) _ :=
      ((ContinuousMap.evalCLM K x).hasSum hfn_sum.hasSum).congr_fun fun n ↦ by
        simp only [fn, ContinuousMap.evalCLM_apply, smul_apply, ContinuousMap.coe_mk,
          smul_eq_mul, div_eq_mul_inv]
        rw [mul_pow]; ring
    rw [← ContinuousMap.evalCLM_apply (R := K), hev.unique (Padic.hasSum_exp hxt), add_mul,
      Padic.exp_add (norm_padicIntAlgebraMap_mul_lt ht x) hyt]
    simp [padicExpLinear_apply, mul_comm]
  have hint : HasSum
      (fun n : ℕ ↦
        (PaperLib.Polynomial.frobeniusEuler (-q⁻¹) n).eval y * t ^ n / (n.factorial : K))
      (fermionicQIntegral p hp2 q hq (Padic.exp (y * t) • padicExpLinear p t ht)) :=
    (hasSum_fermionicQIntegral hp2 hq hfn_hasSum).congr_fun fun n ↦ by
      dsimp only [fn]; rw [map_smul, smul_eq_mul, fermionicQIntegral_add_pow hp2 hq y n]; ring
  rwa [map_smul, smul_eq_mul, fermionicQIntegral_padicExpLinear_eq_div_sub_neg_inv hp2 hq ht,
    mul_comm] at hint

/-- Combined-radius form of
`PaperLib.PadicInt.hasSum_eval_frobeniusEuler_neg_inv_div_factorial` under
`max 1 ‖y‖ * ‖t‖ < Padic.expRadius p`. -/
theorem hasSum_eval_frobeniusEuler_neg_inv_div_factorial_of_max_lt (hp2 : p ≠ 2) {q y t : K}
    (hq : ‖q - 1‖ < 1) (h : max 1 ‖y‖ * ‖t‖ < Padic.expRadius p) :
    HasSum
      (fun n : ℕ ↦
        (PaperLib.Polynomial.frobeniusEuler (-q⁻¹) n).eval y * t ^ n / (n.factorial : K))
      ((1 - (-q)⁻¹) / (Padic.exp t - (-q)⁻¹) * Padic.exp (y * t)) := by
  rw [max_mul_of_nonneg _ _ (norm_nonneg t), one_mul, ← norm_mul, max_lt_iff] at h
  exact hasSum_eval_frobeniusEuler_neg_inv_div_factorial hp2 hq h.1 h.2

/-- Unit-ball specialization of
`PaperLib.PadicInt.hasSum_eval_frobeniusEuler_neg_inv_div_factorial` for `‖y‖ ≤ 1` and
`‖t‖ < Padic.expRadius p`. -/
theorem hasSum_eval_frobeniusEuler_neg_inv_div_factorial_of_norm_le_one (hp2 : p ≠ 2) {q y t : K}
    (hq : ‖q - 1‖ < 1) (hy : ‖y‖ ≤ 1) (ht : ‖t‖ < Padic.expRadius p) :
    HasSum
      (fun n : ℕ ↦
        (PaperLib.Polynomial.frobeniusEuler (-q⁻¹) n).eval y * t ^ n / (n.factorial : K))
      ((1 - (-q)⁻¹) / (Padic.exp t - (-q)⁻¹) * Padic.exp (y * t)) :=
  hasSum_eval_frobeniusEuler_neg_inv_div_factorial hp2 hq ht <| by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg t) hy).trans_lt ht

/-- `tsum` evaluation of the $p$-adic exponential generating series of Frobenius–Euler polynomials
when `‖t‖ < Padic.expRadius p` and `‖y * t‖ < Padic.expRadius p`. -/
theorem tsum_eval_frobeniusEuler_neg_inv_div_factorial (hp2 : p ≠ 2) {q y t : K}
    (hq : ‖q - 1‖ < 1) (ht : ‖t‖ < Padic.expRadius p) (hyt : ‖y * t‖ < Padic.expRadius p) :
    (∑' n : ℕ,
        (PaperLib.Polynomial.frobeniusEuler (-q⁻¹) n).eval y * t ^ n / (n.factorial : K)) =
      (1 - (-q)⁻¹) / (Padic.exp t - (-q)⁻¹) * Padic.exp (y * t) :=
  (hasSum_eval_frobeniusEuler_neg_inv_div_factorial hp2 hq ht hyt).tsum_eq

end WittMomentsAndGeneratingSeries

/-! ### 4. Concrete $3$-adic benchmark witnesses on `ℚ_[3]` -/

section Witnesses

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private lemma norm_four_sub_one_padic_three : ‖(4 : ℚ_[3]) - 1‖ < 1 := by
  rw [show (4 : ℚ_[3]) - 1 = ((3 : ℕ) : ℚ_[3]) by norm_num, Padic.norm_p]; norm_num

/-- Concrete `ℚ_[3]` first-moment benchmark at `q = 4`:
`∫_{ℤ_3} x dμ_{-4}(x) = H_1(-1/4) = -4 / 5`. -/
theorem fermionicQIntegral_id_three_four :
    ∃ hq : ‖(4 : ℚ_[3]) - 1‖ < 1,
      fermionicQIntegral 3 (by decide) (4 : ℚ_[3]) hq
          ⟨fun x : ℤ_[3] ↦ TauCeti.padicIntAlgebraMap 3 ℚ_[3] x, by fun_prop⟩ = -4 / 5 := by
  refine ⟨norm_four_sub_one_padic_three, ?_⟩
  have h1 := fermionicQIntegral_pow (p := 3) (by decide) norm_four_sub_one_padic_three 1
  simp only [pow_one, PaperLib.frobeniusEuler_one_right] at h1
  exact h1.trans (by norm_num)

/-- Concrete `ℚ_[3]` second-moment benchmark at `q = 4`:
`∫_{ℤ_3} x^2 dμ_{-4}(x) = H_2(-1/4) = 12 / 25`. -/
theorem fermionicQIntegral_sq_three_four :
    ∃ hq : ‖(4 : ℚ_[3]) - 1‖ < 1,
      fermionicQIntegral 3 (by decide) (4 : ℚ_[3]) hq
          ⟨fun x : ℤ_[3] ↦ TauCeti.padicIntAlgebraMap 3 ℚ_[3] x ^ 2, by fun_prop⟩ = 12 / 25 := by
  refine ⟨norm_four_sub_one_padic_three, ?_⟩
  have h2 := fermionicQIntegral_pow (p := 3) (by decide) norm_four_sub_one_padic_three 2
  rw [PaperLib.frobeniusEuler_two_right (neg_inv_ne_one (p := 3) (by decide)
    norm_four_sub_one_padic_three)] at h2
  exact h2.trans (by norm_num)

/-- Concrete `ℚ_[3]` bivariate product benchmark at `q₁ = q₂ = 4`:
`∫∫_{ℤ_3 × ℤ_3} x₁ x₂ dμ_{-4}(x₁) dμ_{-4}(x₂) = 16 / 25`. -/
theorem doubleFermionicQIntegral_mul_id_three_four :
    ∃ hq : ‖(4 : ℚ_[3]) - 1‖ < 1,
      doubleFermionicQIntegral 3 (by decide) (4 : ℚ_[3]) hq (4 : ℚ_[3]) hq
          ⟨fun z : ℤ_[3] × ℤ_[3] ↦
            TauCeti.padicIntAlgebraMap 3 ℚ_[3] z.1 *
              TauCeti.padicIntAlgebraMap 3 ℚ_[3] z.2, by fun_prop⟩ = 16 / 25 := by
  obtain ⟨hq, hid⟩ := fermionicQIntegral_id_three_four
  refine ⟨hq, ?_⟩
  have hmul := doubleFermionicQIntegral_mul (p := 3) (by decide) hq hq
    ⟨fun x : ℤ_[3] ↦ TauCeti.padicIntAlgebraMap 3 ℚ_[3] x, by fun_prop⟩
    ⟨fun x : ℤ_[3] ↦ TauCeti.padicIntAlgebraMap 3 ℚ_[3] x, by fun_prop⟩
  rw [hid] at hmul
  exact hmul.trans (by norm_num)

/-- Concrete `ℚ_[3]` generating-series benchmark at `q = 4` and `t = 3` (inside
`Padic.expRadius 3`). -/
theorem hasSum_frobeniusEuler_three_four_three :
    ‖(3 : ℚ_[3])‖ < Padic.expRadius 3 ∧
      HasSum (fun n : ℕ ↦ PaperLib.frobeniusEuler (-(4 : ℚ_[3])⁻¹) n * (3 : ℚ_[3]) ^ n /
          (n.factorial : ℚ_[3]))
        ((1 - (-(4 : ℚ_[3]))⁻¹) / (Padic.exp (3 : ℚ_[3]) - (-(4 : ℚ_[3]))⁻¹)) := by
  have ht : ‖(3 : ℚ_[3])‖ < Padic.expRadius 3 := by
    rw [show ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ by simpa using Padic.norm_p (p := 3)]
    exact Padic.inv_lt_expRadius (by decide)
  exact ⟨ht, hasSum_frobeniusEuler_neg_inv_div_factorial (p := 3) (by decide)
    norm_four_sub_one_padic_three ht⟩

end Witnesses

end PadicInt

end PaperLib
