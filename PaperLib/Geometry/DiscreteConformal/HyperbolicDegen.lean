module

public import PaperLib.AlgebraicTopology.FundamentalGroup.HypographComplement
public import PaperLib.Geometry.DiscreteConformal.HyperbolicJacobian

import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Hyperbolic Discrete Conformal Degeneration Regions and Admissible Space Topology

Unified coordinate diffeomorphism $f \in \mathbb{R}^3 \leftrightarrow
\{u \mid \mathrm{HyperParamValid}\, \varepsilon\, u\}$ and geometric-topological decomposition of
the hyperbolic single-triangle admissible space $\Omega^H_{ijk}(\eta)$ and its real-analytically
bounded degenerate regions $V_q$ across all vertex weights $\varepsilon \in \{0, 1\}^3$.

## Main declarations

- `DiscreteConformal.hyperUOfF`, `DiscreteConformal.hyperFOfU`,
  `DiscreteConformal.analyticOnNhd_hyperUOfF`, `DiscreteConformal.analyticOnNhd_hyperFOfU`,
  `DiscreteConformal.hyperUOfFHomeomorph`: real-analytic strictly monotone mutual inverses
  identifying $f \in \mathbb{R}$ with $\{u \mid \varepsilon = 1 \to u < 0\}$ and induced product
  homeomorphism `(Fin 3 → ℝ) ≃ₜ {u : Fin 3 → ℝ | HyperParamValid ε u}`.
- `DiscreteConformal.hyperDegenCoeff`, `DiscreteConformal.hyperDegenIdx`,
  `DiscreteConformal.hyperDegenRegion`, `DiscreteConformal.hyperDegenRegionF`,
  `DiscreteConformal.hyperDegenThreshF`, `DiscreteConformal.hyperDegenThreshU`,
  `DiscreteConformal.analyticOnNhd_hyperDegenThreshF`,
  `DiscreteConformal.analyticOnNhd_hyperDegenThreshU`: degeneracy coefficients, active index set,
  degenerate regions, and real-analytic threshold hypersurfaces.
- `DiscreteConformal.hyperDegenRegion_eq_empty_of_nonpos`,
  `DiscreteConformal.hyperDegenRegionF_eq_empty_of_nonpos`,
  `DiscreteConformal.hyperDegenRegion_nonempty_iff`,
  `DiscreteConformal.hyperDegenRegionF_nonempty_iff`,
  `DiscreteConformal.hyperDegenRegion_pairwise_disjoint`,
  `DiscreteConformal.hyperDegenRegionF_pairwise_disjoint`,
  `DiscreteConformal.hyperParamValid_diff_hyperTriAdmissible`,
  `DiscreteConformal.compl_hyperTriAdmissibleF_eq_iUnion`,
  `DiscreteConformal.isOpen_hyperTriAdmissibleF`,
  `DiscreteConformal.hyperTriAdmissibleF_eq_hypographComplement`,
  `DiscreteConformal.isHyperTriAdmissible_nonempty`,
  `DiscreteConformal.isHyperTriAdmissibleF_nonempty`,
  `DiscreteConformal.isPathConnected_hyperTriAdmissible`,
  `DiscreteConformal.isPathConnected_hyperTriAdmissibleF`,
  `DiscreteConformal.isSimplyConnected_hyperTriAdmissibleF`,
  `DiscreteConformal.simplyConnectedSpace_hyperTriAdmissibleF`,
  `DiscreteConformal.isSimplyConnected_hyperTriAdmissible`,
  `DiscreteConformal.simplyConnectedSpace_hyperTriAdmissible`: emptiness when $A_q \le 0$,
  disjointness, openness, complement decomposition, nonemptiness, path-connectedness, and simple
  connectedness in both unified $f$-coordinates and $u$-coordinates.
-/

@[expose] public section

open Set Filter
open scoped ContDiff Topology

namespace DiscreteConformal

/-! ### Unified diffeomorphism `f ∈ ℝ ↔ {u | ε = 1 → u < 0}` -/

/-- Unified hyperbolic conformal-factor coordinate `u` in terms of `f ∈ ℝ` and vertex weight
`ε ∈ {0, 1}`: `f` if `ε = 0`, and
$\frac{1}{2}\log\frac{\sqrt{1 + e^{2f}} - 1}{\sqrt{1 + e^{2f}} + 1}$ otherwise. -/
noncomputable def hyperUOfF (ε f : ℝ) : ℝ :=
  if ε = 0 then f else (1 / 2) *
    Real.log ((Real.sqrt (1 + Real.exp (2 * f)) - 1) / (Real.sqrt (1 + Real.exp (2 * f)) + 1))

/-- Inverse unified coordinate `f = log (hyperVertexSinh ε u)` for `u` satisfying
`ε = 1 → u < 0`. -/
noncomputable def hyperFOfU (ε u : ℝ) : ℝ := Real.log (hyperVertexSinh ε u)

lemma hyperUOfF_def (ε f : ℝ) :
    hyperUOfF ε f = if ε = 0 then f else (1 / 2) *
      Real.log ((Real.sqrt (1 + Real.exp (2 * f)) - 1) / (Real.sqrt (1 + Real.exp (2 * f)) + 1)) :=
  rfl

lemma hyperFOfU_def (ε u : ℝ) : hyperFOfU ε u = Real.log (hyperVertexSinh ε u) := rfl

@[simp, grind =] lemma hyperUOfF_zero (f : ℝ) : hyperUOfF 0 f = f := by simp [hyperUOfF_def]

@[simp, grind =] lemma hyperFOfU_zero (u : ℝ) : hyperFOfU 0 u = u := by
  simp [hyperFOfU_def, hyperVertexSinh_zero]

lemma hyperUOfF_one (f : ℝ) :
    hyperUOfF 1 f = (1 / 2) * Real.log ((Real.sqrt (1 + Real.exp (2 * f)) - 1) /
      (Real.sqrt (1 + Real.exp (2 * f)) + 1)) := by simp [hyperUOfF_def]

private lemma one_lt_sqrt_one_add_exp_two (f : ℝ) : 1 < Real.sqrt (1 + Real.exp (2 * f)) :=
  (Real.lt_sqrt zero_le_one).mpr (by linarith [Real.exp_pos (2 * f)])

private lemma exp_two_hyperUOfF_one {ε f : ℝ} (hε : ε ≠ 0) :
    Real.exp (2 * hyperUOfF ε f) =
      (Real.sqrt (1 + Real.exp (2 * f)) - 1) / (Real.sqrt (1 + Real.exp (2 * f)) + 1) := by
  have h1 := one_lt_sqrt_one_add_exp_two f
  simp only [hyperUOfF_def, hε, ↓reduceIte, show 2 * ((1 / 2 : ℝ) * _) = _ by ring]
  exact Real.exp_log (div_pos (by linarith) (by linarith))

private lemma exp_hyperUOfF_one {ε f : ℝ} (hε : ε ≠ 0) :
    Real.exp (hyperUOfF ε f) = Real.exp f / (Real.sqrt (1 + Real.exp (2 * f)) + 1) := by
  have h1 := one_lt_sqrt_one_add_exp_two f
  refine (sq_eq_sq₀ (Real.exp_pos _).le (by positivity)).mp ?_
  rw [← Real.exp_natCast_mul, Nat.cast_ofNat, exp_two_hyperUOfF_one hε]
  have hsqrt_sq := Real.sq_sqrt (by positivity : 0 ≤ 1 + Real.exp (2 * f))
  have hexp2 : Real.exp (2 * f) = Real.exp f ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have hd : Real.sqrt (1 + Real.exp (2 * f)) + 1 ≠ 0 := by linarith
  field_simp; linarith

/-- For `ε = 1`, `hyperUOfF 1 f < 0` for every `f : ℝ`. -/
lemma hyperUOfF_neg_of_one (f : ℝ) : hyperUOfF 1 f < 0 := by
  rw [hyperUOfF_one]; have h1 := one_lt_sqrt_one_add_exp_two f
  linarith [Real.log_neg (div_pos (a := Real.sqrt (1 + Real.exp (2 * f)) - 1)
      (b := Real.sqrt (1 + Real.exp (2 * f)) + 1) (by linarith) (by linarith))
    ((div_lt_one (by linarith)).mpr (by linarith))]

/-- Vector `fun a ↦ hyperUOfF (ε a) (f a)` always satisfies `HyperParamValid ε`. -/
lemma hyperParamValid_hyperUOfF (ε f : Fin 3 → ℝ) :
    HyperParamValid ε (fun a ↦ hyperUOfF (ε a) (f a)) := by
  intro i hi; dsimp only; rw [hi]; exact hyperUOfF_neg_of_one (f i)

/-- Under `ε = 0 ∨ ε = 1`, `hyperVertexCosh ε (hyperUOfF ε f) = √(1 + ε e^{2f})`. -/
@[simp, grind =] lemma hyperVertexCosh_hyperUOfF {ε : ℝ} (hε : ε = 0 ∨ ε = 1) (f : ℝ) :
    hyperVertexCosh ε (hyperUOfF ε f) = Real.sqrt (1 + ε * Real.exp (2 * f)) := by
  rcases hε with rfl | rfl <;> [simp; skip]
  rw [hyperVertexCosh_one, exp_two_hyperUOfF_one one_ne_zero, one_mul]
  have hd : Real.sqrt (1 + Real.exp (2 * f)) + 1 ≠ 0 := by linarith [one_lt_sqrt_one_add_exp_two f]
  field_simp; ring

/-- Under `ε = 0 ∨ ε = 1`, `hyperVertexSinh ε (hyperUOfF ε f) = e^f`. -/
@[simp, grind =] lemma hyperVertexSinh_hyperUOfF {ε : ℝ} (hε : ε = 0 ∨ ε = 1) (f : ℝ) :
    hyperVertexSinh ε (hyperUOfF ε f) = Real.exp f := by
  rcases hε with rfl | rfl <;> [simp; skip]
  rw [hyperVertexSinh_one, exp_hyperUOfF_one one_ne_zero, exp_two_hyperUOfF_one one_ne_zero]
  have hd : Real.sqrt (1 + Real.exp (2 * f)) + 1 ≠ 0 := by linarith [one_lt_sqrt_one_add_exp_two f]
  field_simp; ring

/-- Hyperbolic edge cosine in unified `f ∈ ℝ³` coordinates. -/
lemma hyperCoshEdgeLen_hyperUOfF {ε : Fin 3 → ℝ} (hε : ∀ a, ε a = 0 ∨ ε a = 1)
    (η f : Fin 3 → ℝ) (k : Fin 3) :
    hyperCoshEdgeLen ε η (fun a ↦ hyperUOfF (ε a) (f a)) k =
      Real.sqrt (1 + ε (triNext k) * Real.exp (2 * f (triNext k))) *
          Real.sqrt (1 + ε (triPrev k) * Real.exp (2 * f (triPrev k))) +
        η k * Real.exp (f (triNext k)) * Real.exp (f (triPrev k)) := by
  rw [hyperCoshEdgeLen_def, hyperVertexCosh_hyperUOfF (hε _), hyperVertexCosh_hyperUOfF (hε _),
    hyperVertexSinh_hyperUOfF (hε _), hyperVertexSinh_hyperUOfF (hε _)]

@[simp, grind =] lemma hyperFOfU_hyperUOfF {ε : ℝ} (hε : ε = 0 ∨ ε = 1) (f : ℝ) :
    hyperFOfU ε (hyperUOfF ε f) = f := by
  rw [hyperFOfU_def, hyperVertexSinh_hyperUOfF hε, Real.log_exp]

@[simp, grind =] lemma hyperUOfF_hyperFOfU {ε u : ℝ} (hε : ε = 0 ∨ ε = 1) (hu : ε = 1 → u < 0) :
    hyperUOfF ε (hyperFOfU ε u) = u := by
  rcases hε with rfl | rfl <;> [simp; skip]
  have hd := one_sub_mul_exp_two_pos (Or.inr rfl) hu
  have hS := hyperVertexSinh_pos (Or.inr rfl) hu; have hC := hyperVertexCosh_pos (Or.inr rfl) hu
  have hsq : Real.sqrt (1 + Real.exp (2 * hyperFOfU 1 u)) = hyperVertexCosh 1 u := by
    rw [two_mul, Real.exp_add, hyperFOfU_def, Real.exp_log hS, ← sq,
      show 1 + hyperVertexSinh 1 u ^ 2 = hyperVertexCosh 1 u ^ 2 by
        linarith [hyperVertexCosh_sq_sub_mul_sinh_sq (Or.inr rfl) hd.ne'], Real.sqrt_sq hC.le]
  have hrat : (hyperVertexCosh 1 u - 1) / (hyperVertexCosh 1 u + 1) = Real.exp (2 * u) := by
    rw [hyperVertexCosh_one]; rw [one_mul] at hd; field_simp; ring
  rw [hyperUOfF_one, hsq, hrat, Real.log_exp]; ring

/-- Derivative of `hyperUOfF ε` at `f : ℝ`: `(√(1 + ε e^{2f}))⁻¹`. -/
lemma hasDerivAt_hyperUOfF {ε : ℝ} (hε : ε = 0 ∨ ε = 1) (f : ℝ) :
    HasDerivAt (hyperUOfF ε) (1 / Real.sqrt (1 + ε * Real.exp (2 * f))) f := by
  rcases hε with rfl | rfl
  · rw [funext hyperUOfF_zero]; simpa using hasDerivAt_id' f
  · have hpos : 0 < 1 + Real.exp (2 * f) := by positivity
    have h1 := one_lt_sqrt_one_add_exp_two f
    have hinner : HasDerivAt (fun x ↦ 1 + Real.exp (2 * x)) (2 * Real.exp (2 * f)) f := by
      simpa using (hasDerivAt_const f (1 : ℝ)).fun_add
        (((hasDerivAt_id' f).const_mul 2).exp.congr_deriv (by ring))
    have hC : HasDerivAt (fun x ↦ Real.sqrt (1 + Real.exp (2 * x)))
        (Real.exp (2 * f) / Real.sqrt (1 + Real.exp (2 * f))) f :=
      ((Real.hasDerivAt_sqrt hpos.ne').comp f hinner).congr_deriv (by field_simp)
    have hnum := (((hC.sub_const 1).fun_div (hC.add_const 1) (by linarith)).log
      (div_pos (by linarith) (by linarith)).ne').const_mul (1 / 2 : ℝ)
    refine (hnum.congr_of_eventuallyEq (Eventually.of_forall hyperUOfF_one)).congr_deriv ?_
    have hsq := Real.sq_sqrt hpos.le
    have hne1 : Real.sqrt (1 + Real.exp (2 * f)) - 1 ≠ 0 := by linarith
    have hne2 : Real.sqrt (1 + Real.exp (2 * f)) + 1 ≠ 0 := by linarith
    have hne3 : Real.sqrt (1 + Real.exp (2 * f)) ≠ 0 := by linarith
    rw [one_mul]; field_simp; nlinarith [hsq]

/-- Derivative of `hyperFOfU ε` at `u` (when `ε = 1 → u < 0`): `hyperVertexCosh ε u`. -/
lemma hasDerivAt_hyperFOfU {ε u : ℝ} (hε : ε = 0 ∨ ε = 1) (hu : ε = 1 → u < 0) :
    HasDerivAt (hyperFOfU ε) (hyperVertexCosh ε u) u := by
  have hd := one_sub_mul_exp_two_pos hε hu; have hS := hyperVertexSinh_pos hε hu
  exact ((hasDerivAt_hyperVertexSinh hd.ne').log hS.ne').congr_deriv (by field_simp)

/-- `hyperUOfF ε` is strictly monotone on `ℝ` for `ε = 0 ∨ ε = 1`. -/
theorem strictMono_hyperUOfF {ε : ℝ} (hε : ε = 0 ∨ ε = 1) : StrictMono (hyperUOfF ε) :=
  strictMono_of_deriv_pos fun f ↦ by
    rw [(hasDerivAt_hyperUOfF hε f).deriv]
    exact div_pos zero_lt_one (Real.sqrt_pos.mpr (by rcases hε with rfl | rfl <;> positivity))

/-- `hyperFOfU ε` is strictly monotone on `{u | ε = 1 → u < 0}` for `ε = 0 ∨ ε = 1`. -/
theorem strictMonoOn_hyperFOfU {ε : ℝ} (hε : ε = 0 ∨ ε = 1) :
    StrictMonoOn (hyperFOfU ε) {u | ε = 1 → u < 0} := by
  rcases hε with rfl | rfl
  · rw [funext hyperFOfU_zero, show {u : ℝ | (0 : ℝ) = 1 → u < 0} = univ by ext; simp]
    exact strictMono_id.strictMonoOn univ
  · rw [show {u : ℝ | (1 : ℝ) = 1 → u < 0} = Iio 0 by ext; simp]
    refine strictMonoOn_of_deriv_pos (convex_Iio 0)
      (fun u hu ↦ (hasDerivAt_hyperFOfU (Or.inr rfl) fun _ ↦ hu).continuousAt.continuousWithinAt)
      fun u hu ↦ ?_
    have hu' : (1 : ℝ) = 1 → u < 0 := fun _ ↦ interior_subset hu
    rw [(hasDerivAt_hyperFOfU (Or.inr rfl) hu').deriv]; exact hyperVertexCosh_pos (Or.inr rfl) hu'

/-- `hyperUOfF ε` is real-analytic (`AnalyticOnNhd ℝ`) on `ℝ`. -/
theorem analyticOnNhd_hyperUOfF (ε : ℝ) : AnalyticOnNhd ℝ (hyperUOfF ε) Set.univ := by
  refine ContDiff.analyticOnNhd ?_
  by_cases hε : ε = 0
  · subst hε; rw [funext hyperUOfF_zero]; exact contDiff_id
  · rw [show hyperUOfF ε = fun f ↦ (1 / 2 : ℝ) * Real.log
        ((Real.sqrt (1 + Real.exp (2 * f)) - 1) / (Real.sqrt (1 + Real.exp (2 * f)) + 1)) from
      funext fun f ↦ by simp [hyperUOfF_def, hε]]
    have hsqrt : ContDiff ℝ ω (fun f : ℝ ↦ Real.sqrt (1 + Real.exp (2 * f))) :=
      (contDiff_const.add (contDiff_const.mul contDiff_id).exp).sqrt fun _ ↦ by positivity
    exact contDiff_const.mul (((hsqrt.sub contDiff_const).div (hsqrt.add contDiff_const) fun f ↦ by
      linarith [one_lt_sqrt_one_add_exp_two f]).log fun f ↦ by
        have := one_lt_sqrt_one_add_exp_two f; exact (div_pos (by linarith) (by linarith)).ne')

/-- `hyperUOfF ε` is $C^\infty$ on `ℝ`. -/
theorem contDiff_hyperUOfF (ε : ℝ) : ContDiff ℝ ∞ (hyperUOfF ε) :=
  (analyticOnNhd_hyperUOfF ε).contDiff

/-- `hyperFOfU ε` is real-analytic (`AnalyticOnNhd ℝ`) on `{u | ε = 1 → u < 0}` for
`ε = 0 ∨ ε = 1`. -/
theorem analyticOnNhd_hyperFOfU {ε : ℝ} (hε : ε = 0 ∨ ε = 1) :
    AnalyticOnNhd ℝ (hyperFOfU ε) {u | ε = 1 → u < 0} := fun u hu ↦
  ((((contDiffAt_const.mul (contDiffAt_id (x := u)).exp).div
    (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_const.mul contDiffAt_id).exp))
    (one_sub_mul_exp_two_pos hε hu).ne').log (hyperVertexSinh_pos hε hu).ne') :
      ContDiffAt ℝ ω (hyperFOfU ε) u).analyticAt

/-- `hyperFOfU ε` is $C^\infty$ on `{u | ε = 1 → u < 0}` for `ε = 0 ∨ ε = 1`. -/
theorem contDiffOn_hyperFOfU {ε : ℝ} (hε : ε = 0 ∨ ε = 1) :
    ContDiffOn ℝ ∞ (hyperFOfU ε) {u | ε = 1 → u < 0} := fun u hu ↦
  (analyticOnNhd_hyperFOfU hε u hu).contDiffAt.contDiffWithinAt

/-- As `f → +∞`, `hyperUOfF 1 f → 0`. -/
theorem tendsto_hyperUOfF_one_atTop : Tendsto (hyperUOfF 1) atTop (𝓝 0) := by
  have htop : Tendsto (fun f : ℝ ↦ Real.sqrt (1 + Real.exp (2 * f)) + 1) atTop atTop :=
    Filter.tendsto_atTop_add_const_right _ 1 <| Real.tendsto_sqrt_atTop.comp <|
      Filter.tendsto_atTop_add_const_left _ 1 <|
        Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop zero_lt_two)
  have hrat : Tendsto (fun f : ℝ ↦ (Real.sqrt (1 + Real.exp (2 * f)) - 1) /
      (Real.sqrt (1 + Real.exp (2 * f)) + 1)) atTop (𝓝 1) := by
    refine Filter.Tendsto.congr (f₁ := fun f ↦ 1 - 2 / (Real.sqrt (1 + Real.exp (2 * f)) + 1))
      (fun f ↦ ?_) (by simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop htop))
    have hd : Real.sqrt (1 + Real.exp (2 * f)) + 1 ≠ 0 := by
      linarith [one_lt_sqrt_one_add_exp_two f]
    field_simp; ring
  exact (((Real.continuousAt_log one_ne_zero).tendsto.comp hrat).const_mul (1 / 2 : ℝ) |>.congr
    fun f ↦ (hyperUOfF_one f).symm).trans (by simp)

/-- As `u → 0⁻`, `hyperFOfU 1 u → +∞`. -/
theorem tendsto_hyperFOfU_one_nhdsWithin_zero : Tendsto (hyperFOfU 1) (𝓝[<] 0) atTop := by
  rw [Filter.tendsto_atTop]; intro b
  filter_upwards [Ioo_mem_nhdsLT (hyperUOfF_neg_of_one b)] with u hu
  have hlt := strictMonoOn_hyperFOfU (ε := 1) (Or.inr rfl)
    (fun _ ↦ hyperUOfF_neg_of_one b) (fun _ ↦ hu.2) hu.1
  rw [hyperFOfU_hyperUOfF (Or.inr rfl)] at hlt; exact hlt.le

/-! ### Degeneracy coefficients and degenerate regions -/

/-- Degeneracy coefficient
$A_q = \eta_q^2 - \varepsilon_{\mathrm{next}(q)}\varepsilon_{\mathrm{prev}(q)}$ for `q : Fin 3`. -/
def hyperDegenCoeff (ε η : Fin 3 → ℝ) (q : Fin 3) : ℝ :=
  η q ^ 2 - ε (triNext q) * ε (triPrev q)

lemma hyperDegenCoeff_def (ε η : Fin 3 → ℝ) (q : Fin 3) :
    hyperDegenCoeff ε η q = η q ^ 2 - ε (triNext q) * ε (triPrev q) := rfl

@[simp, grind =] lemma hyperDegenCoeff_perm (σ : Equiv.Perm (Fin 3)) (ε η : Fin 3 → ℝ) (q : Fin 3) :
    hyperDegenCoeff (ε ∘ σ) (η ∘ σ) q = hyperDegenCoeff ε η (σ q) := by
  simp only [hyperDegenCoeff_def, Function.comp_apply]
  rcases unordered_triNext_triPrev_perm σ q with ⟨hn, hp⟩ | ⟨hn, hp⟩ <;> [rw [hn, hp];
    (rw [hn, hp]; ring)]

/-- Index set $\Lambda = \{q \in \mathrm{Fin}\, 3 \mid A_q > 0\}$ of active degenerate regions. -/
noncomputable def hyperDegenIdx (ε η : Fin 3 → ℝ) : Finset (Fin 3) :=
  Finset.univ.filter fun q ↦ 0 < hyperDegenCoeff ε η q

lemma hyperDegenIdx_def (ε η : Fin 3 → ℝ) :
    hyperDegenIdx ε η = Finset.univ.filter fun q ↦ 0 < hyperDegenCoeff ε η q := rfl

@[simp, grind =] lemma mem_hyperDegenIdx {ε η : Fin 3 → ℝ} {q : Fin 3} :
    q ∈ hyperDegenIdx ε η ↔ 0 < hyperDegenCoeff ε η q := by simp [hyperDegenIdx]

/-- Degenerate region $V_q$ in `u`-coordinates: `HyperParamValid ε u` together with
$l_{\mathrm{next}(q)}(u) + l_{\mathrm{prev}(q)}(u) \le l_q(u)$. -/
def hyperDegenRegion (ε η : Fin 3 → ℝ) (q : Fin 3) : Set (Fin 3 → ℝ) :=
  {u | HyperParamValid ε u ∧
    hyperEdgeLen ε η u (triNext q) + hyperEdgeLen ε η u (triPrev q) ≤ hyperEdgeLen ε η u q}

/-- Degenerate region $V_q$ in unified `f ∈ ℝ³` coordinates. -/
def hyperDegenRegionF (ε η : Fin 3 → ℝ) (q : Fin 3) : Set (Fin 3 → ℝ) :=
  {f | hyperEdgeLen ε η (fun a ↦ hyperUOfF (ε a) (f a)) (triNext q) +
      hyperEdgeLen ε η (fun a ↦ hyperUOfF (ε a) (f a)) (triPrev q) ≤
    hyperEdgeLen ε η (fun a ↦ hyperUOfF (ε a) (f a)) q}

lemma hyperDegenRegion_def (ε η : Fin 3 → ℝ) (q : Fin 3) :
    hyperDegenRegion ε η q = {u | HyperParamValid ε u ∧
      hyperEdgeLen ε η u (triNext q) + hyperEdgeLen ε η u (triPrev q) ≤ hyperEdgeLen ε η u q} := rfl

lemma hyperDegenRegionF_def (ε η : Fin 3 → ℝ) (q : Fin 3) :
    hyperDegenRegionF ε η q =
      {f | hyperEdgeLen ε η (fun a ↦ hyperUOfF (ε a) (f a)) (triNext q) +
          hyperEdgeLen ε η (fun a ↦ hyperUOfF (ε a) (f a)) (triPrev q) ≤
        hyperEdgeLen ε η (fun a ↦ hyperUOfF (ε a) (f a)) q} := rfl

@[simp, grind =] lemma mem_hyperDegenRegion_iff {ε η u : Fin 3 → ℝ} {q : Fin 3} :
    u ∈ hyperDegenRegion ε η q ↔ HyperParamValid ε u ∧
      hyperEdgeLen ε η u (triNext q) + hyperEdgeLen ε η u (triPrev q) ≤ hyperEdgeLen ε η u q :=
  Iff.rfl

@[simp, grind =] lemma mem_hyperDegenRegionF_iff {ε η f : Fin 3 → ℝ} {q : Fin 3} :
    f ∈ hyperDegenRegionF ε η q ↔
      hyperEdgeLen ε η (fun a ↦ hyperUOfF (ε a) (f a)) (triNext q) +
        hyperEdgeLen ε η (fun a ↦ hyperUOfF (ε a) (f a)) (triPrev q) ≤
      hyperEdgeLen ε η (fun a ↦ hyperUOfF (ε a) (f a)) q := Iff.rfl

lemma hyperDegenRegionF_iff_hyperUOfF_mem {ε η f : Fin 3 → ℝ} {q : Fin 3} :
    f ∈ hyperDegenRegionF ε η q ↔ (fun a ↦ hyperUOfF (ε a) (f a)) ∈ hyperDegenRegion ε η q :=
  ⟨fun h ↦ ⟨hyperParamValid_hyperUOfF ε f, h⟩, fun h ↦ h.2⟩

@[grind =] lemma hyperDegenRegion_perm_iff (σ : Equiv.Perm (Fin 3)) (ε η u : Fin 3 → ℝ)
    (q : Fin 3) :
    u ∘ σ ∈ hyperDegenRegion (ε ∘ σ) (η ∘ σ) q ↔ u ∈ hyperDegenRegion ε η (σ q) := by
  simp only [mem_hyperDegenRegion_iff, hyperParamValid_perm, hyperEdgeLen_perm]
  rcases unordered_triNext_triPrev_perm σ q with ⟨hn, hp⟩ | ⟨hn, hp⟩ <;> [rw [hn, hp];
    rw [hn, hp, add_comm]]

@[grind =] lemma hyperDegenRegionF_perm_iff (σ : Equiv.Perm (Fin 3)) (ε η f : Fin 3 → ℝ)
    (q : Fin 3) :
    f ∘ σ ∈ hyperDegenRegionF (ε ∘ σ) (η ∘ σ) q ↔ f ∈ hyperDegenRegionF ε η (σ q) := by
  rw [hyperDegenRegionF_iff_hyperUOfF_mem, hyperDegenRegionF_iff_hyperUOfF_mem]
  exact hyperDegenRegion_perm_iff σ ε η (fun a ↦ hyperUOfF (ε a) (f a)) q

/-! ### Edge-sum derivative positivity -/

private lemma hyperTriStructCond_neg_eta_signs {ε η : Fin 3 → ℝ}
    (h : HyperTriStructCond ε η) (hn : η 0 < 0) :
    ε 1 = 1 ∧ ε 2 = 1 ∧ -1 < η 0 ∧ 0 ≤ η 1 ∧ 0 ≤ η 2 := by
  have he0 := (h.2 0).2.2.1; simp only [triNext_zero, triPrev_zero] at he0
  have h1 : ε 1 = 1 := (h.1 1).resolve_left fun hz ↦ by rw [hz, zero_mul, zero_add] at he0; linarith
  have h2 : ε 2 = 1 := (h.1 2).resolve_left fun hz ↦ by rw [hz, mul_zero, zero_add] at he0; linarith
  have hgt : -1 < η 0 := by rw [h1, h2] at he0; linarith
  have hf1 := (h.2 1).2.2.2; have hf2 := (h.2 2).2.2.2
  simp only [triNext_one, triPrev_one, triNext_two, triPrev_two, h1, h2, one_mul] at hf1 hf2
  rcases h.1 0 with h0 | h0
  · have he1 := (h.2 1).2.2.1; have he2 := (h.2 2).2.2.1
    simp only [triNext_one, triPrev_one, triNext_two, triPrev_two, h0, zero_mul, mul_zero,
      zero_add] at he1 he2; exact ⟨h1, h2, hgt, he1.le, he2.le⟩
  · have h1sub : 0 < 1 - η 0 ^ 2 := by nlinarith
    exact ⟨h1, h2, hgt,
      (mul_nonneg_iff_of_pos_left h1sub).mp (by nlinarith [mul_nonneg (neg_nonneg.mpr hn.le) hf2]),
      (mul_nonneg_iff_of_pos_left h1sub).mp (by nlinarith [mul_nonneg (neg_nonneg.mpr hn.le) hf1])⟩

private lemma edge_deriv_sq_id {εi ηk Ci Cj Si Sj : ℝ}
    (hi : Ci ^ 2 - εi * Si ^ 2 = 1) (hj : Cj ^ 2 - Sj ^ 2 = 1) :
    (Sj * Ci + ηk * Cj * Si) ^ 2 + (εi - ηk ^ 2) * Si ^ 2 =
      (Ci * Cj + ηk * Si * Sj) ^ 2 - 1 := by
  linear_combination -hi + (-Ci ^ 2 + ηk ^ 2 * Si ^ 2) * hj

private lemma neg_edge_deriv_ratio_lt {η0 C1 C2 S1 S2 : ℝ} (hη0 : -1 < η0) (hη0_neg : η0 < 0)
    (h1 : C1 ^ 2 - S1 ^ 2 = 1) (h2 : C2 ^ 2 - S2 ^ 2 = 1)
    (hC1 : 1 ≤ C1) (hC2 : 1 ≤ C2) (hS1 : 0 < S1) (hS2 : 0 < S2) :
    -(S2 * C1 + η0 * C2 * S1) / Real.sqrt ((C1 * C2 + η0 * S1 * S2) ^ 2 - 1) < -η0 := by
  set c0 := C1 * C2 + η0 * S1 * S2; set s0 := Real.sqrt (c0 ^ 2 - 1)
  have hsq_id := edge_deriv_sq_id (εi := 1) (ηk := η0) (Ci := C1) (Cj := C2) (Si := S1) (Sj := S2)
    (by rw [one_mul]; exact h1) h2
  have h1sub : 0 < 1 - η0 ^ 2 := by nlinarith
  have hs0_sq : 0 < c0 ^ 2 - 1 := by
    linarith [sq_nonneg (S2 * C1 + η0 * C2 * S1), show 0 < (1 - η0 ^ 2) * S1 ^ 2 by positivity]
  have hs0_pos : 0 < s0 := Real.sqrt_pos.mpr hs0_sq
  rw [div_lt_iff₀ hs0_pos]
  by_cases hsign : 0 ≤ S2 * C1 + η0 * C2 * S1
  · linarith [mul_pos (neg_pos.mpr hη0_neg) hs0_pos]
  · push Not at hsign
    have h1' : (-η0) * (C2 - 1) < S2 := by
      have : C2 - 1 < S2 := by nlinarith
      linarith [mul_lt_mul_of_pos_right (show -η0 < 1 by linarith) (show 0 < C2 - 1 by nlinarith)]
    have hlt_S1 : -(S2 * C1 + η0 * C2 * S1) < (-η0) * S1 := by
      have hSC1 : S1 ≤ C1 := by nlinarith [sq_nonneg (C1 - S1)]
      linarith [mul_lt_mul h1' hSC1 hS1 (by positivity)]
    have hsq_s0 : (S2 * C1 + η0 * C2 * S1) ^ 2 < (-η0 * s0) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hs0_sq.le, ← hsq_id]
      have hsq_lt : (S2 * C1 + η0 * C2 * S1) ^ 2 < η0 ^ 2 * S1 ^ 2 := by
        have := mul_self_lt_mul_self (by linarith) hlt_S1; nlinarith
      linarith [mul_lt_mul_of_pos_left hsq_lt h1sub]
    nlinarith [sq_nonneg (-(S2 * C1 + η0 * C2 * S1) - (-η0) * s0),
      mul_pos (neg_pos.mpr hη0_neg) hs0_pos]

private lemma pos_edge_deriv_ratio_gt {ε0 η1 bd C0 C2 S0 S2 : ℝ}
    (hε0 : ε0 = 0 ∨ ε0 = 1) (hη1_nn : 0 ≤ η1) (h02 : 0 < ε0 + η1)
    (hbd_lt_one : bd < 1) (hbd_lt_η1 : ε0 = 1 → bd < η1)
    (h0 : C0 ^ 2 - ε0 * S0 ^ 2 = 1) (h2 : C2 ^ 2 - S2 ^ 2 = 1)
    (hC0 : 1 ≤ C0) (hC2 : 1 ≤ C2) (hS0 : 0 < S0) (hS2 : 0 < S2) :
    bd < (S2 * C0 + η1 * C2 * S0) / Real.sqrt ((C0 * C2 + η1 * S0 * S2) ^ 2 - 1) := by
  set c1 := C0 * C2 + η1 * S0 * S2; set s1 := Real.sqrt (c1 ^ 2 - 1)
  have hsq_id := edge_deriv_sq_id (εi := ε0) (ηk := η1) h0 h2
  have hnum_pos : 0 < S2 * C0 + η1 * C2 * S0 := by positivity
  have hs1_sq : 0 < c1 ^ 2 - 1 := by
    have hc1_gt : 1 < c1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hC0) (sub_nonneg.mpr hC2),
        mul_nonneg hη1_nn (mul_pos hS0 hS2).le]
    nlinarith
  have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr hs1_sq
  rw [lt_div_iff₀ hs1_pos]
  rcases hε0 with rfl | rfl
  · have hsq : s1 ^ 2 < (S2 * C0 + η1 * C2 * S0) ^ 2 := by
      rw [Real.sq_sqrt hs1_sq.le, ← hsq_id]; have : 0 < η1 := by linarith
      linarith [show 0 < η1 ^ 2 * S0 ^ 2 by positivity]
    have : s1 < S2 * C0 + η1 * C2 * S0 := by nlinarith [sq_nonneg (S2 * C0 + η1 * C2 * S0 - s1)]
    nlinarith [mul_lt_mul_of_pos_right hbd_lt_one hs1_pos]
  · have hlt_η1 := hbd_lt_η1 rfl
    by_cases hle : 1 ≤ η1
    · have hsq : s1 ^ 2 ≤ (S2 * C0 + η1 * C2 * S0) ^ 2 := by
        rw [Real.sq_sqrt hs1_sq.le, ← hsq_id]
        linarith [mul_nonpos_of_nonpos_of_nonneg (show 1 - η1 ^ 2 ≤ 0 by nlinarith) (sq_nonneg S0)]
      have : s1 ≤ S2 * C0 + η1 * C2 * S0 := by nlinarith [sq_nonneg (S2 * C0 + η1 * C2 * S0 - s1)]
      nlinarith [mul_lt_mul_of_pos_right hbd_lt_one hs1_pos]
    · push Not at hle
      have hgt_S0 : η1 * S0 < S2 * C0 + η1 * C2 * S0 := by
        nlinarith [mul_pos hS2 (show 0 < C0 by linarith)]
      have hsq_gt : η1 ^ 2 * s1 ^ 2 < (S2 * C0 + η1 * C2 * S0) ^ 2 := by
        rw [Real.sq_sqrt hs1_sq.le, ← hsq_id]
        have hdiff : 0 < (S2 * C0 + η1 * C2 * S0) ^ 2 - η1 ^ 2 * S0 ^ 2 := by
          nlinarith [mul_self_lt_mul_self (by positivity) hgt_S0]
        nlinarith [mul_pos (show 0 < 1 - η1 ^ 2 by nlinarith) hdiff]
      have : η1 * s1 < S2 * C0 + η1 * C2 * S0 := by
        nlinarith [sq_nonneg (S2 * C0 + η1 * C2 * S0 - η1 * s1), mul_nonneg hη1_nn hs1_pos.le]
      linarith [mul_lt_mul_of_pos_right hlt_η1 hs1_pos]

private lemma deriv_sum_edgeLen_two_pos {ε η u : Fin 3 → ℝ}
    (h : HyperTriStructCond ε η) (hu : HyperParamValid ε u)
    (hcond : 0 < hyperDegenCoeff ε η 2 ∨
      (0 ≤ η 0 ∧ 0 ≤ η 1) ∨ (η 0 < 0 ∧ 1 < η 1) ∨ (η 1 < 0 ∧ 1 < η 0)) :
    let C := fun a ↦ hyperVertexCosh (ε a) (u a); let S := fun a ↦ hyperVertexSinh (ε a) (u a)
    let c := hyperCoshEdgeLen ε η u
    0 < (ε 2 * S 2 * C 1 + η 0 * C 2 * S 1) / Real.sqrt (c 0 ^ 2 - 1) +
        (ε 2 * S 2 * C 0 + η 1 * C 2 * S 0) / Real.sqrt (c 1 ^ 2 - 1) := by
  have hneg0 : ∀ {ε' η' u' : Fin 3 → ℝ}, HyperTriStructCond ε' η' → HyperParamValid ε' u' →
      η' 0 < 0 → (0 < hyperDegenCoeff ε' η' 2 ∨ (0 ≤ η' 0 ∧ 0 ≤ η' 1) ∨
        (η' 0 < 0 ∧ 1 < η' 1) ∨ (η' 1 < 0 ∧ 1 < η' 0)) →
      let C := fun a ↦ hyperVertexCosh (ε' a) (u' a); let S := fun a ↦ hyperVertexSinh (ε' a) (u' a)
      0 < (ε' 2 * S 2 * C 1 + η' 0 * C 2 * S 1) / Real.sqrt (hyperCoshEdgeLen ε' η' u' 0 ^ 2 - 1) +
          (ε' 2 * S 2 * C 0 + η' 1 * C 2 * S 0) /
            Real.sqrt (hyperCoshEdgeLen ε' η' u' 1 ^ 2 - 1) := by
    intro ε' η' u' h' hu' hn0 hc' C' S'
    obtain ⟨hε1, hε2, hη0_gt, hη1_nn, _⟩ := hyperTriStructCond_neg_eta_signs h' hn0
    have hbd : ε' 0 = 1 → -η' 0 < η' 1 := fun hε0 ↦ by
      rcases hc' with hA | ⟨h0, _⟩ | ⟨_, hgt1⟩ | ⟨hn1, _⟩
      · rw [hyperDegenCoeff_def, triNext_two, triPrev_two, hε0, hε1, one_mul] at hA
        have hf1 := (h'.2 1).2.2.2; simp only [triNext_one, triPrev_one, hε1, one_mul] at hf1
        have hη2_gt1 : 1 < η' 2 := by by_contra! hle2; nlinarith
        by_contra! h1; nlinarith [mul_lt_mul_of_pos_left hη2_gt1 (neg_pos.mpr hn0)]
      · linarith
      · linarith
      · linarith
    have hC := fun a ↦ one_le_hyperVertexCosh (h'.1 a) (hu' a)
    have hS := fun a ↦ hyperVertexSinh_pos (h'.1 a) (hu' a)
    have hsq := fun a ↦ hyperVertexCosh_sq_sub_mul_sinh_sq (h'.1 a)
      (one_sub_mul_exp_two_pos (h'.1 a) (hu' a)).ne'
    rw [hε2, one_mul,
      show hyperCoshEdgeLen ε' η' u' 0 = C' 1 * C' 2 + η' 0 * S' 1 * S' 2 from rfl,
      show hyperCoshEdgeLen ε' η' u' 1 = C' 0 * C' 2 + η' 1 * S' 0 * S' 2 by
        simp only [hyperCoshEdgeLen_def, C', S', triNext_one, triPrev_one]; ring]
    have hlt := neg_edge_deriv_ratio_lt hη0_gt hn0 (by simpa [C', S', hε1] using hsq 1)
      (by simpa [C', S', hε2] using hsq 2) (hC 1) (hC 2) (hS 1) (hS 2)
    rw [neg_div] at hlt
    have he1' := (h'.2 1).2.2.1; simp only [triNext_one, triPrev_one, hε2, one_mul] at he1'
    linarith [pos_edge_deriv_ratio_gt (h'.1 0) hη1_nn he1' (by linarith) hbd (hsq 0)
      (by simpa [C', S', hε2] using hsq 2) (hC 0) (hC 2) (hS 0) (hS 2)]
  intro C S c; by_cases hn0 : η 0 < 0
  · exact hneg0 h hu hn0 hcond
  · push Not at hn0; by_cases hn1 : η 1 < 0
    · let σ := Equiv.swap (0 : Fin 3) 1
      have hres := hneg0 ((hyperTriStructCond_perm σ).mpr h) ((hyperParamValid_perm σ).mpr hu)
        (by simpa [σ] using hn1) (by
          rcases hcond with hA | ⟨h0, h1⟩ | h01 | h10
          · left; simpa [hyperDegenCoeff_perm, show σ 2 = 2 by decide] using hA
          · exact Or.inr (Or.inl ⟨by simpa [σ] using h1, by simpa [σ] using h0⟩)
          · exact Or.inr (Or.inr (Or.inr (by simpa [σ] using h01)))
          · exact Or.inr (Or.inr (Or.inl (by simpa [σ] using h10))))
      dsimp only at hres; simp only [Function.comp_apply, hyperCoshEdgeLen_perm,
        show σ 0 = 1 by decide, show σ 1 = 0 by decide, show σ 2 = 2 by decide] at hres; linarith
    · push Not at hn1
      have hC := fun a ↦ hyperVertexCosh_pos (h.1 a) (hu a)
      have hS := fun a ↦ hyperVertexSinh_pos (h.1 a) (hu a)
      have hpos : ∀ b e : Fin 3, (b = 1 ∧ e = 0) ∨ (b = 0 ∧ e = 1) →
          0 < ε 2 * S 2 * C b + η e * C 2 * S b := fun b e hbe ↦ by
        have hηe_nn : 0 ≤ η e := by rcases hbe with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
        rcases h.1 2 with h2 | h2
        · have he : 0 < η e := by
            rcases hbe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simpa [triNext_zero, triPrev_zero, h2] using (h.2 0).2.2.1
            · simpa [triNext_one, triPrev_one, h2] using (h.2 1).2.2.1
          rw [h2, zero_mul, zero_mul, zero_add]; exact mul_pos (mul_pos he (hC 2)) (hS b)
        · rw [h2, one_mul]
          linarith [mul_pos (hS 2) (hC b), mul_nonneg (mul_nonneg hηe_nn (hC 2).le) (hS b).le]
      exact add_pos (div_pos (hpos 1 0 (Or.inl ⟨rfl, rfl⟩))
          (Real.sqrt_pos.mpr (by nlinarith [h.one_lt_hyperCoshEdgeLen hu 0])))
        (div_pos (hpos 0 1 (Or.inr ⟨rfl, rfl⟩))
          (Real.sqrt_pos.mpr (by nlinarith [h.one_lt_hyperCoshEdgeLen hu 1])))

private noncomputable def triPermToTwo (q : Fin 3) : Equiv.Perm (Fin 3) :=
  match q with
  | 0 => Equiv.swap 0 2 * Equiv.swap 0 1 | 1 => Equiv.swap 0 1 * Equiv.swap 0 2 | 2 => 1

private lemma triPermToTwo_apply_two (q : Fin 3) : triPermToTwo q 2 = q := by
  fin_cases q <;> decide

private lemma coshEdge_mul_cosh_sub_eq {ε η u : Fin 3 → ℝ}
    (hε : ∀ a, ε a = 0 ∨ ε a = 1) (hu : HyperParamValid ε u) {q r : Fin 3} (hqr : q ≠ r) :
    let m := triOther q r
    hyperCoshEdgeLen ε η u m * hyperVertexCosh (ε q) (u q) - hyperVertexCosh (ε r) (u r) =
      hyperVertexSinh (ε q) (u q) *
        (ε q * hyperVertexSinh (ε q) (u q) * hyperVertexCosh (ε r) (u r) +
          η m * hyperVertexCosh (ε q) (u q) * hyperVertexSinh (ε r) (u r)) := by
  intro m; rw [show m = triOther q r from rfl, hyperCoshEdgeLen_eq_of_other hqr]
  linear_combination hyperVertexCosh (ε r) (u r) *
    hyperVertexCosh_sq_sub_mul_sinh_sq (hε q) (one_sub_mul_exp_two_pos (hε q) (hu q)).ne'

private lemma hyperEdgeLen_deriv_sum_pos_aux {ε η u : Fin 3 → ℝ}
    (h : HyperTriStructCond ε η) (hu : HyperParamValid ε u) (q : Fin 3)
    (hcond : 0 < hyperDegenCoeff ε η q ∨
      (q = 2 ∧ ((0 ≤ η 0 ∧ 0 ≤ η 1) ∨ (η 0 < 0 ∧ 1 < η 1) ∨ (η 1 < 0 ∧ 1 < η 0)))) :
    let j := triNext q; let k := triPrev q
    let c := hyperCoshEdgeLen ε η u; let C := fun a ↦ hyperVertexCosh (ε a) (u a)
    0 < (c j * C q - C k) / Real.sqrt (c j ^ 2 - 1) +
        (c k * C q - C j) / Real.sqrt (c k ^ 2 - 1) := by
  intro j k c C
  have hid_j := coshEdge_mul_cosh_sub_eq (η := η) h.1 hu (triPrev_ne_self q).symm
  have hid_k := coshEdge_mul_cosh_sub_eq (η := η) h.1 hu (triNext_ne_self q).symm
  dsimp only at hid_j hid_k
  rw [show triOther q k = j by fin_cases q <;> decide] at hid_j
  rw [show triOther q j = k by fin_cases q <;> decide] at hid_k
  let σ := triPermToTwo q; have hσ2 : σ 2 = q := triPermToTwo_apply_two q
  have hpos := deriv_sum_edgeLen_two_pos ((hyperTriStructCond_perm σ).mpr h)
    ((hyperParamValid_perm σ).mpr hu) (by
      rcases hcond with hA | ⟨rfl, h01⟩
      · left; simpa [hyperDegenCoeff_perm, hσ2] using hA
      · right; simpa [σ, triPermToTwo] using h01)
  dsimp only at hpos; simp only [Function.comp_apply, hyperCoshEdgeLen_perm, hσ2] at hpos
  have hpair : (σ 0 = j ∧ σ 1 = k) ∨ (σ 0 = k ∧ σ 1 = j) := by
    dsimp only [j, k]; fin_cases q <;> decide
  have hsum_pos : 0 < (ε q * hyperVertexSinh (ε q) (u q) * hyperVertexCosh (ε k) (u k) +
        η j * hyperVertexCosh (ε q) (u q) * hyperVertexSinh (ε k) (u k)) / Real.sqrt (c j ^ 2 - 1) +
      (ε q * hyperVertexSinh (ε q) (u q) * hyperVertexCosh (ε j) (u j) +
        η k * hyperVertexCosh (ε q) (u q) * hyperVertexSinh (ε j) (u j)) /
        Real.sqrt (c k ^ 2 - 1) := by
    rcases hpair with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] at hpos <;> linarith
  change 0 < (hyperCoshEdgeLen ε η u j * hyperVertexCosh (ε q) (u q) -
        hyperVertexCosh (ε k) (u k)) / Real.sqrt (c j ^ 2 - 1) +
      (hyperCoshEdgeLen ε η u k * hyperVertexCosh (ε q) (u q) -
        hyperVertexCosh (ε j) (u j)) / Real.sqrt (c k ^ 2 - 1)
  rw [hid_j, hid_k]; convert mul_pos (hyperVertexSinh_pos (h.1 q) (hu q)) hsum_pos using 1; ring

/-- Under `HyperTriStructCond ε η`, `HyperParamValid ε u`, and `0 < hyperDegenCoeff ε η q`, the
$u_q$-derivative $\frac{\partial}{\partial u_q}(l_{\mathrm{next}(q)} + l_{\mathrm{prev}(q)})$ is
strictly positive. -/
theorem hyperEdgeLen_deriv_sum_pos_of_degen {ε η u : Fin 3 → ℝ}
    (h : HyperTriStructCond ε η) (hu : HyperParamValid ε u) {q : Fin 3}
    (hq : 0 < hyperDegenCoeff ε η q) :
    let j := triNext q; let k := triPrev q
    let c := hyperCoshEdgeLen ε η u; let C := fun a ↦ hyperVertexCosh (ε a) (u a)
    0 < (c j * C q - C k) / Real.sqrt (c j ^ 2 - 1) +
        (c k * C q - C j) / Real.sqrt (c k ^ 2 - 1) :=
  hyperEdgeLen_deriv_sum_pos_aux h hu q (Or.inl hq)

/-! ### Gap function, emptiness for `A_q ≤ 0`, disjointness, and complement decomposition -/

private def triVec (q : Fin 3) (x y t : ℝ) : Fin 3 → ℝ :=
  fun a ↦ if a = q then t else if a = triNext q then x else y

@[simp] private lemma triVec_self (q : Fin 3) (x y t : ℝ) : triVec q x y t q = t := by simp [triVec]

@[simp] private lemma triVec_triNext (q : Fin 3) (x y t : ℝ) :
    triVec q x y t (triNext q) = x := by simp [triVec, triNext_ne_self]

@[simp] private lemma triVec_triPrev (q : Fin 3) (x y t : ℝ) :
    triVec q x y t (triPrev q) = y := by simp [triVec, triPrev_ne_self, (triNext_ne_triPrev q).symm]

private lemma triVec_eq_self (q : Fin 3) (f : Fin 3 → ℝ) :
    triVec q (f (triNext q)) (f (triPrev q)) (f q) = f := by
  ext a; fin_cases q <;> fin_cases a <;> rfl

/-- Gap function $l_{\mathrm{next}(q)} + l_{\mathrm{prev}(q)} - l_q$ in unified $f$-coordinates
with `f (triNext q) = p.1`, `f (triPrev q) = p.2`, and `f q = t`. -/
noncomputable def hyperDegenGapF (ε η : Fin 3 → ℝ) (q : Fin 3) (p : ℝ × ℝ) (t : ℝ) : ℝ :=
  let u := fun a ↦ hyperUOfF (ε a) (if a = q then t else if a = triNext q then p.1 else p.2)
  hyperEdgeLen ε η u (triNext q) + hyperEdgeLen ε η u (triPrev q) - hyperEdgeLen ε η u q

lemma hyperDegenGapF_def (ε η : Fin 3 → ℝ) (q : Fin 3) (p : ℝ × ℝ) (t : ℝ) :
    hyperDegenGapF ε η q p t =
      let u := fun a ↦ hyperUOfF (ε a) (if a = q then t else if a = triNext q then p.1 else p.2)
      hyperEdgeLen ε η u (triNext q) + hyperEdgeLen ε η u (triPrev q) - hyperEdgeLen ε η u q := rfl

private lemma hyperDegenGapF_eq_triVec (ε η : Fin 3 → ℝ) (q : Fin 3) (p : ℝ × ℝ) (t : ℝ) :
    hyperDegenGapF ε η q p t =
      hyperEdgeLen ε η (fun a ↦ hyperUOfF (ε a) (triVec q p.1 p.2 t a)) (triNext q) +
        hyperEdgeLen ε η (fun a ↦ hyperUOfF (ε a) (triVec q p.1 p.2 t a)) (triPrev q) -
        hyperEdgeLen ε η (fun a ↦ hyperUOfF (ε a) (triVec q p.1 p.2 t a)) q := rfl

private lemma hyperDegenGapF_deriv_aux {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η)
    (q : Fin 3) (hcond : 0 < hyperDegenCoeff ε η q ∨
      (q = 2 ∧ ((0 ≤ η 0 ∧ 0 ≤ η 1) ∨ (η 0 < 0 ∧ 1 < η 1) ∨ (η 1 < 0 ∧ 1 < η 0))))
    (p : ℝ × ℝ) (t : ℝ) : ∃ d > 0, HasDerivAt (hyperDegenGapF ε η q p) d t := by
  set u := fun a ↦ hyperUOfF (ε a) (triVec q p.1 p.2 t a)
  have hu : HyperParamValid ε u := hyperParamValid_hyperUOfF ε _
  have huq : u q = hyperUOfF (ε q) t := by simp [u]
  have hu_deriv : HasDerivAt (hyperUOfF (ε q)) (1 / hyperVertexCosh (ε q) (u q)) t := by
    rw [huq, hyperVertexCosh_hyperUOfF (h.1 q)]; exact hasDerivAt_hyperUOfF (h.1 q) t
  have hdu : 1 - ε q * Real.exp (2 * hyperUOfF (ε q) t) ≠ 0 :=
    huq ▸ (one_sub_mul_exp_two_pos (h.1 q) (hu q)).ne'
  have hedge : ∀ r : Fin 3, q ≠ r → HasDerivAt
      (fun s ↦ hyperEdgeLen ε η (fun a ↦ hyperUOfF (ε a) (triVec q p.1 p.2 s a)) (triOther q r))
      ((1 / hyperVertexCosh (ε q) (u q)) *
        ((hyperCoshEdgeLen ε η u (triOther q r) * hyperVertexCosh (ε q) (u q) -
          hyperVertexCosh (ε r) (u r)) /
            Real.sqrt (hyperCoshEdgeLen ε η u (triOther q r) ^ 2 - 1))) t := fun r hqr ↦ by
    have hc := (((hasDerivAt_hyperVertexCosh (h.1 q) hdu).comp t hu_deriv).mul_const
      (hyperVertexCosh (ε r) (u r))).fun_add
        ((((hasDerivAt_hyperVertexSinh hdu).comp t hu_deriv).const_mul
          (η (triOther q r))).mul_const (hyperVertexSinh (ε r) (u r)))
    have hc' : HasDerivAt (fun s ↦ hyperCoshEdgeLen ε η
        (fun a ↦ hyperUOfF (ε a) (triVec q p.1 p.2 s a)) (triOther q r)) _ t :=
      hc.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        simp [Function.comp_apply, hyperCoshEdgeLen_eq_of_other hqr, u, triVec, hqr.symm])
    have hc_val : hyperVertexCosh (ε q) (hyperUOfF (ε q) t) * hyperVertexCosh (ε r) (u r) +
        η (triOther q r) * hyperVertexSinh (ε q) (hyperUOfF (ε q) t) * hyperVertexSinh (ε r) (u r) =
        hyperCoshEdgeLen ε η u (triOther q r) := by
      rw [hyperCoshEdgeLen_eq_of_other hqr, huq]
    have harc := (Real.hasDerivAt_arcosh (hc_val.symm ▸
      h.one_lt_hyperCoshEdgeLen hu (triOther q r))).comp t hc'
    change HasDerivAt (fun s ↦ hyperEdgeLen ε η _ _) _ t at harc
    refine harc.congr_deriv ?_
    rw [← huq, show hyperCoshEdgeLen ε η (fun a ↦ hyperUOfF (ε a) (triVec q p.1 p.2 t a))
        (triOther q r) = hyperCoshEdgeLen ε η u (triOther q r) from rfl,
      coshEdge_mul_cosh_sub_eq (η := η) h.1 hu hqr]; ring
  have hn := hedge (triPrev q) (triPrev_ne_self q).symm
  have hp := hedge (triNext q) (triNext_ne_self q).symm
  rw [show triOther q (triPrev q) = triNext q by fin_cases q <;> decide] at hn
  rw [show triOther q (triNext q) = triPrev q by fin_cases q <;> decide] at hp
  have hconst : ∀ s, hyperEdgeLen ε η (fun a ↦ hyperUOfF (ε a) (triVec q p.1 p.2 s a)) q =
      hyperEdgeLen ε η u q := fun s ↦ by
    simp only [hyperEdgeLen_def, hyperCoshEdgeLen_def, u, triVec_triNext, triVec_triPrev]
  refine ⟨_, ?_, ((hn.fun_add hp).sub_const (hyperEdgeLen ε η u q)).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by rw [hyperDegenGapF_eq_triVec, hconst s])⟩
  convert mul_pos (div_pos zero_lt_one (hyperVertexCosh_pos (h.1 q) (hu q)))
    (hyperEdgeLen_deriv_sum_pos_aux h hu q hcond) using 1; ring

private lemma sqrt_vertexCosh_sq_sub_one {ε : Fin 3 → ℝ} (hε : ∀ a, ε a = 0 ∨ ε a = 1)
    (a : Fin 3) (x : ℝ) :
    Real.sqrt (Real.sqrt (1 + ε a * Real.exp (2 * x)) ^ 2 - 1) = ε a * Real.exp x := by
  rcases hε a with ha | ha <;> [simp [ha];
    (simp only [ha, one_mul]; rw [Real.sq_sqrt (by positivity), two_mul, Real.exp_add, ← sq,
      add_sub_cancel_left, Real.sqrt_sq (Real.exp_pos _).le])]

private lemma one_le_sqrt_eps_exp {ε : Fin 3 → ℝ} (hε : ∀ a, ε a = 0 ∨ ε a = 1)
    (a : Fin 3) (x : ℝ) : 1 ≤ Real.sqrt (1 + ε a * Real.exp (2 * x)) :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right
    (by rcases hε a with ha | ha <;> [simp [ha]; positivity]))

private lemma tendsto_hyperDegenGapF_atBot {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η)
    (q : Fin 3) (p : ℝ × ℝ) :
    let Cj := Real.sqrt (1 + ε (triNext q) * Real.exp (2 * p.1))
    let Ck := Real.sqrt (1 + ε (triPrev q) * Real.exp (2 * p.2))
    Tendsto (hyperDegenGapF ε η q p) atBot
      (𝓝 (Real.arcosh Ck + Real.arcosh Cj -
        Real.arcosh (Cj * Ck + η q * Real.exp p.1 * Real.exp p.2))) := by
  intro Cj Ck
  have hsqrt : Tendsto (fun t : ℝ ↦ Real.sqrt (1 + ε q * Real.exp (2 * t))) atBot (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ)) |>.add (tendsto_const_nhds.mul
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot zero_lt_two)))).sqrt
  have hedge_bot : ∀ r : Fin 3, q ≠ r →
      Tendsto (fun t ↦ hyperEdgeLen ε η (fun a ↦ hyperUOfF (ε a) (triVec q p.1 p.2 t a))
        (triOther q r)) atBot
        (𝓝 (Real.arcosh (Real.sqrt (1 + ε r * Real.exp (2 * triVec q p.1 p.2 0 r))))) := by
    intro r hqr; set Cr := Real.sqrt (1 + ε r * Real.exp (2 * triVec q p.1 p.2 0 r))
    have hc_bot : Tendsto (fun t ↦ hyperCoshEdgeLen ε η
        (fun a ↦ hyperUOfF (ε a) (triVec q p.1 p.2 t a)) (triOther q r)) atBot (𝓝 Cr) := by
      rw [show (fun t ↦ hyperCoshEdgeLen ε η (fun a ↦ hyperUOfF (ε a) (triVec q p.1 p.2 t a))
          (triOther q r)) = fun t ↦ Real.sqrt (1 + ε q * Real.exp (2 * t)) * Cr +
            η (triOther q r) * Real.exp t * Real.exp (triVec q p.1 p.2 0 r) from funext fun t ↦ by
        rw [hyperCoshEdgeLen_eq_of_other hqr, hyperVertexCosh_hyperUOfF (h.1 q),
          hyperVertexSinh_hyperUOfF (h.1 q), hyperVertexCosh_hyperUOfF (h.1 r),
          hyperVertexSinh_hyperUOfF (h.1 r), triVec_self]
        rw [show triVec q p.1 p.2 t r = triVec q p.1 p.2 0 r by simp [triVec, hqr.symm]]]
      simpa using (hsqrt.mul tendsto_const_nhds).add
        ((tendsto_const_nhds.mul Real.tendsto_exp_atBot).mul tendsto_const_nhds)
    exact (Real.continuousOn_arcosh Cr (one_le_sqrt_eps_exp h.1 r _)).tendsto.comp <|
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hc_bot <|
        Eventually.of_forall fun _ ↦
          (h.one_lt_hyperCoshEdgeLen (hyperParamValid_hyperUOfF ε _) _).le
  have hlj := hedge_bot (triPrev q) (triPrev_ne_self q).symm
  have hlk := hedge_bot (triNext q) (triNext_ne_self q).symm
  rw [show triOther q (triPrev q) = triNext q by fin_cases q <;> decide, triVec_triPrev] at hlj
  rw [show triOther q (triNext q) = triPrev q by fin_cases q <;> decide, triVec_triNext] at hlk
  rw [show hyperDegenGapF ε η q p = fun t ↦
      hyperEdgeLen ε η (fun a ↦ hyperUOfF (ε a) (triVec q p.1 p.2 t a)) (triNext q) +
      hyperEdgeLen ε η (fun a ↦ hyperUOfF (ε a) (triVec q p.1 p.2 t a)) (triPrev q) -
      Real.arcosh (Cj * Ck + η q * Real.exp p.1 * Real.exp p.2) from funext fun t ↦ by
    rw [hyperDegenGapF_eq_triVec, hyperEdgeLen_def (k := q), hyperCoshEdgeLen_hyperUOfF h.1]
    simp [Cj, Ck]]
  exact (hlj.add hlk).sub tendsto_const_nhds

private lemma cosh_add_arcosh_eq {c0 c1 : ℝ} (hc0 : 1 ≤ c0) (hc1 : 1 ≤ c1) :
    Real.cosh (Real.arcosh c0 + Real.arcosh c1) =
      c0 * c1 + Real.sqrt (c0 ^ 2 - 1) * Real.sqrt (c1 ^ 2 - 1) := by
  rw [Real.cosh_add, Real.cosh_arcosh hc0, Real.cosh_arcosh hc1,
    Real.sinh_arcosh hc0, Real.sinh_arcosh hc1]

private lemma arcosh_add_lt_arcosh {c0 c1 c2 : ℝ} (hc0 : 1 ≤ c0) (hc1 : 1 ≤ c1) (hc2 : 1 ≤ c2)
    (h : c0 * c1 + Real.sqrt (c0 ^ 2 - 1) * Real.sqrt (c1 ^ 2 - 1) < c2) :
    Real.arcosh c0 + Real.arcosh c1 < Real.arcosh c2 := by
  rw [← abs_of_nonneg (Real.arcosh_nonneg hc2),
    ← abs_of_nonneg (add_nonneg (Real.arcosh_nonneg hc0) (Real.arcosh_nonneg hc1)),
    ← Real.cosh_lt_cosh, Real.cosh_arcosh hc2, cosh_add_arcosh_eq hc0 hc1]; exact h

private lemma not_mem_hyperDegenRegion_two {ε η u : Fin 3 → ℝ}
    (h : HyperTriStructCond ε η) (hq : hyperDegenCoeff ε η 2 ≤ 0)
    (hu_mem : u ∈ hyperDegenRegion ε η 2) : False := by
  rcases hu_mem with ⟨hu, hle⟩; simp only [triNext_two, triPrev_two] at hle
  rw [hyperDegenCoeff_def, triNext_two, triPrev_two] at hq
  have he2 := (h.2 2).2.2.1; simp only [triNext_two, triPrev_two] at he2
  have hε01 : ε 0 = 1 ∧ ε 1 = 1 := by
    rcases h.1 0 with h0 | h0 <;> rcases h.1 1 with h1 | h1 <;>
      simp [h0, h1] at hq he2 ⊢ <;> nlinarith
  have hη2_bounds : -1 < η 2 ∧ η 2 ≤ 1 := by
    rw [hε01.1, hε01.2, one_mul] at hq he2; exact ⟨by linarith, by nlinarith⟩
  by_cases hTh : ε 2 = 1 ∧ η 0 ≤ 1 ∧ η 1 ≤ 1
  · have hε_all : ε = fun _ ↦ 1 := by
      ext a; fin_cases a <;> [exact hε01.1; exact hε01.2; exact hTh.1]
    have hη_all : ∀ k, -1 < η k ∧ η k ≤ 1 := fun k ↦ by
      have hek := (h.2 k).2.2.1
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, triNext_zero,
        triPrev_zero, triNext_one, triPrev_one, triNext_two, triPrev_two, hε01.1, hε01.2,
        hTh.1, one_mul] at hek ⊢
      · exact ⟨by linarith, hTh.2.1⟩
      · exact ⟨by linarith, hTh.2.2⟩
      · exact hη2_bounds
    have hadm := isHyperTriAdmissible_of_thurston hη_all (hε_all ▸ h)
      (fun a ↦ hu a (by rw [hε_all]))
    have htri := hadm.2.2 2; simp only [triNext_two, triPrev_two, ← hε_all] at htri; linarith
  · have hcond : 0 < hyperDegenCoeff ε η 2 ∨
        (2 = (2 : Fin 3) ∧ ((0 ≤ η 0 ∧ 0 ≤ η 1) ∨ (η 0 < 0 ∧ 1 < η 1) ∨ (η 1 < 0 ∧ 1 < η 0))) := by
      right; refine ⟨rfl, ?_⟩; by_cases hnn : 0 ≤ η 0 ∧ 0 ≤ η 1
      · exact Or.inl hnn
      · by_cases hn0 : η 0 < 0
        · exact Or.inr (Or.inl ⟨hn0, by
            by_contra! h1
            exact hTh ⟨(hyperTriStructCond_neg_eta_signs h hn0).2.1, by linarith, h1⟩⟩)
        · have hn1 : η 1 < 0 := by by_contra! h1; exact hnn ⟨by linarith, h1⟩
          let τ := Equiv.swap (0 : Fin 3) 1
          have hε2 : ε 2 = 1 := by
            simpa [τ, show τ 2 = 2 by decide] using
              (hyperTriStructCond_neg_eta_signs ((hyperTriStructCond_perm τ).mpr h)
                (by simpa [τ] using hn1)).2.1
          exact Or.inr (Or.inr ⟨hn1, by by_contra! h0; exact hTh ⟨hε2, h0, by linarith⟩⟩)
    set f := fun a ↦ hyperFOfU (ε a) (u a)
    have hu_eq : (fun a ↦ hyperUOfF (ε a) (f a)) = u :=
      funext fun a ↦ hyperUOfF_hyperFOfU (h.1 a) (hu a)
    have hmono : StrictMono (hyperDegenGapF ε η 2 (f 0, f 1)) :=
      strictMono_of_deriv_pos fun t ↦ by
        obtain ⟨d, hd_pos, hd⟩ := hyperDegenGapF_deriv_aux h 2 hcond (f 0, f 1) t; rwa [hd.deriv]
    have hlim := tendsto_hyperDegenGapF_atBot h 2 (f 0, f 1)
    dsimp only [triNext_two, triPrev_two] at hlim
    have hC0 := one_le_sqrt_eps_exp h.1 0 (f 0); have hC1 := one_le_sqrt_eps_exp h.1 1 (f 1)
    have hc2_gt := by
      have := h.one_lt_hyperCoshEdgeLen hu 2
      rwa [← hu_eq, hyperCoshEdgeLen_hyperUOfF h.1, triNext_two, triPrev_two] at this
    have hcosh_le : Real.cosh (Real.arcosh (Real.sqrt (1 + ε 0 * Real.exp (2 * f 0)) *
          Real.sqrt (1 + ε 1 * Real.exp (2 * f 1)) + η 2 * Real.exp (f 0) * Real.exp (f 1))) ≤
        Real.cosh (Real.arcosh (Real.sqrt (1 + ε 1 * Real.exp (2 * f 1))) +
          Real.arcosh (Real.sqrt (1 + ε 0 * Real.exp (2 * f 0)))) := by
      rw [Real.cosh_arcosh hc2_gt.le, cosh_add_arcosh_eq hC1 hC0,
        sqrt_vertexCosh_sq_sub_one h.1 1 (f 1), sqrt_vertexCosh_sq_sub_one h.1 0 (f 0),
        hε01.1, hε01.2, one_mul, one_mul]
      nlinarith [mul_nonneg (sub_nonneg.mpr hη2_bounds.2)
        (mul_pos (Real.exp_pos (f 0)) (Real.exp_pos (f 1))).le]
    have habs := Real.cosh_le_cosh.mp hcosh_le
    rw [abs_of_nonneg (Real.arcosh_nonneg hc2_gt.le),
      abs_of_nonneg (add_nonneg (Real.arcosh_nonneg hC1) (Real.arcosh_nonneg hC0))] at habs
    have hgf2 : hyperDegenGapF ε η 2 (f 0, f 1) (f 2) ≤ 0 := by
      rw [hyperDegenGapF_eq_triVec, show triVec 2 (f 0) (f 1) (f 2) = f from triVec_eq_self 2 f,
        hu_eq]
      simp only [triNext_two, triPrev_two, sub_nonpos]; exact hle
    have hle_gm1 := le_of_tendsto_of_tendsto hlim tendsto_const_nhds
      (Filter.eventually_atBot.mpr ⟨f 2 - 1, fun t ht ↦ hmono.monotone ht⟩)
    linarith [hmono (show f 2 - 1 < f 2 by linarith)]

/-- Under `HyperTriStructCond ε η`, if `hyperDegenCoeff ε η q ≤ 0`, then
`hyperDegenRegion ε η q = ∅`. -/
theorem hyperDegenRegion_eq_empty_of_nonpos {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η)
    {q : Fin 3} (hq : hyperDegenCoeff ε η q ≤ 0) : hyperDegenRegion ε η q = ∅ := by
  ext u; simp only [mem_empty_iff_false, iff_false]; intro hu
  let σ := triPermToTwo q; have hσ2 : σ 2 = q := triPermToTwo_apply_two q
  exact not_mem_hyperDegenRegion_two ((hyperTriStructCond_perm σ).mpr h)
    (by simpa [hyperDegenCoeff_perm, hσ2] using hq)
    ((hyperDegenRegion_perm_iff σ ε η u 2).mpr (hσ2.symm ▸ hu))

/-- Under `HyperTriStructCond ε η`, the degenerate regions `hyperDegenRegion ε η q` are
pairwise disjoint. -/
theorem hyperDegenRegion_pairwise_disjoint {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η) :
    Pairwise fun p q ↦ Disjoint (hyperDegenRegion ε η p) (hyperDegenRegion ε η q) := by
  intro p q hpq; rw [Set.disjoint_left]; intro u hu_p hu_q
  have hp := hu_p.2; have hq := hu_q.2
  have hlen_pos : 0 < hyperEdgeLen ε η u (triOther p q) :=
    Real.arcosh_pos (h.one_lt_hyperCoshEdgeLen hu_p.1 (triOther p q))
  have hsum : (hyperEdgeLen ε η u (triNext p) + hyperEdgeLen ε η u (triPrev p)) +
      (hyperEdgeLen ε η u (triNext q) + hyperEdgeLen ε η u (triPrev q)) =
      hyperEdgeLen ε η u p + hyperEdgeLen ε η u q + 2 * hyperEdgeLen ε η u (triOther p q) := by
    revert hpq; generalize hyperEdgeLen ε η u = l
    fin_cases p <;> fin_cases q <;> intro hpq <;> (try exact absurd rfl hpq) <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, triNext_zero, triPrev_zero,
        triNext_one, triPrev_one, triNext_two, triPrev_two,
        show triOther 0 1 = 2 from rfl, show triOther 0 2 = 1 from rfl,
        show triOther 1 0 = 2 from rfl, show triOther 1 2 = 0 from rfl,
        show triOther 2 0 = 1 from rfl, show triOther 2 1 = 0 from rfl] <;> ring
  linarith

/-- Under `HyperTriStructCond ε η`, `{u | HyperParamValid ε u} \ {u | IsHyperTriAdmissible ε η u}`
equals the disjoint union `⋃ q ∈ hyperDegenIdx ε η, hyperDegenRegion ε η q`. -/
theorem hyperParamValid_diff_hyperTriAdmissible {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η) :
    {u | HyperParamValid ε u} \ {u | IsHyperTriAdmissible ε η u} =
      ⋃ q ∈ hyperDegenIdx ε η, hyperDegenRegion ε η q := by
  ext u; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mem_iUnion, mem_hyperDegenIdx, exists_prop]
  constructor
  · rintro ⟨hu, hnot⟩; rw [isHyperTriAdmissible_iff] at hnot; push Not at hnot
    obtain ⟨q, hq⟩ := hnot hu (fun k ↦ h.one_lt_hyperCoshEdgeLen hu k)
    refine ⟨q, ?_, hu, hq⟩; by_contra! hnonpos
    exact Set.eq_empty_iff_forall_notMem.mp
      (hyperDegenRegion_eq_empty_of_nonpos h hnonpos) u ⟨hu, hq⟩
  · rintro ⟨q, _, hu, hq⟩; exact ⟨hu, fun hadm ↦ by linarith [hadm.2.2 q]⟩

/-- `hyperDegenRegionF ε η q` is closed in `Fin 3 → ℝ` under `HyperTriStructCond ε η`. -/
theorem isClosed_hyperDegenRegionF {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η) (q : Fin 3) :
    IsClosed (hyperDegenRegionF ε η q) := by
  have hcont_l : ∀ k, Continuous (fun f : Fin 3 → ℝ ↦
      hyperEdgeLen ε η (fun a ↦ hyperUOfF (ε a) (f a)) k) := fun k ↦
    Real.continuousOn_arcosh.comp_continuous (by simp_rw [hyperCoshEdgeLen_hyperUOfF h.1]; fun_prop)
      fun f ↦ (h.one_lt_hyperCoshEdgeLen (hyperParamValid_hyperUOfF ε f) k).le
  exact isClosed_le ((hcont_l (triNext q)).add (hcont_l (triPrev q))) (hcont_l q)

/-- Continuity of `u ↦ hyperVertexCosh (ε a) (u a)` on `{u | HyperParamValid ε u}` when
`ε a = 0 ∨ ε a = 1`. -/
lemma continuousOn_hyperVertexCosh {ε : Fin 3 → ℝ} {a : Fin 3} (hε : ε a = 0 ∨ ε a = 1) :
    ContinuousOn (fun u : Fin 3 → ℝ ↦ hyperVertexCosh (ε a) (u a)) {u | HyperParamValid ε u} :=
  fun u hu ↦ (ContinuousAt.comp (x := u) (g := hyperVertexCosh (ε a)) (f := fun v : Fin 3 → ℝ ↦ v a)
    (hasDerivAt_hyperVertexCosh hε (one_sub_mul_exp_two_pos hε (hu a)).ne').continuousAt
    (continuous_apply a).continuousAt).continuousWithinAt

/-- Continuity of `u ↦ hyperVertexSinh (ε a) (u a)` on `{u | HyperParamValid ε u}` when
`ε a = 0 ∨ ε a = 1`. -/
lemma continuousOn_hyperVertexSinh {ε : Fin 3 → ℝ} {a : Fin 3} (hε : ε a = 0 ∨ ε a = 1) :
    ContinuousOn (fun u : Fin 3 → ℝ ↦ hyperVertexSinh (ε a) (u a)) {u | HyperParamValid ε u} :=
  fun u hu ↦ (ContinuousAt.comp (x := u) (g := hyperVertexSinh (ε a)) (f := fun v : Fin 3 → ℝ ↦ v a)
    (hasDerivAt_hyperVertexSinh (one_sub_mul_exp_two_pos hε (hu a)).ne').continuousAt
    (continuous_apply a).continuousAt).continuousWithinAt

/-- Continuity of `u ↦ hyperCoshEdgeLen ε η u k` on `{u | HyperParamValid ε u}` under
`∀ a, ε a = 0 ∨ ε a = 1`. -/
lemma continuousOn_hyperCoshEdgeLen {ε : Fin 3 → ℝ} (hε : ∀ a, ε a = 0 ∨ ε a = 1)
    (η : Fin 3 → ℝ) (k : Fin 3) :
    ContinuousOn (fun u ↦ hyperCoshEdgeLen ε η u k) {u | HyperParamValid ε u} :=
  ((continuousOn_hyperVertexCosh (hε _)).mul (continuousOn_hyperVertexCosh (hε _))).add
    ((continuousOn_const.mul (continuousOn_hyperVertexSinh (hε _))).mul
      (continuousOn_hyperVertexSinh (hε _)))

/-- Continuity of `u ↦ hyperEdgeLen ε η u k` on `{u | HyperParamValid ε u}` under
`HyperTriStructCond ε η`. -/
lemma continuousOn_hyperEdgeLen {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η) (k : Fin 3) :
    ContinuousOn (fun u ↦ hyperEdgeLen ε η u k) {u | HyperParamValid ε u} :=
  Real.continuousOn_arcosh.comp (continuousOn_hyperCoshEdgeLen h.1 η k) fun _ hu ↦
    (h.one_lt_hyperCoshEdgeLen hu k).le

/-- `hyperDegenRegion ε η q` is closed relative to `{u | HyperParamValid ε u}` under
`HyperTriStructCond ε η`. -/
theorem isClosed_within_hyperParamValid_hyperDegenRegion {ε η : Fin 3 → ℝ}
    (h : HyperTriStructCond ε η) (q : Fin 3) :
    IsClosed ((Subtype.val : {u : Fin 3 → ℝ | HyperParamValid ε u} → Fin 3 → ℝ) ⁻¹'
      hyperDegenRegion ε η q) := by
  have hcont_l : ∀ k, Continuous (fun u : {v : Fin 3 → ℝ | HyperParamValid ε v} ↦
      hyperEdgeLen ε η u.val k) :=
    fun k ↦ (continuousOn_hyperEdgeLen h k).comp_continuous continuous_subtypeVal fun u ↦ u.property
  rw [show (Subtype.val : {u : Fin 3 → ℝ | HyperParamValid ε u} → Fin 3 → ℝ) ⁻¹'
      hyperDegenRegion ε η q = {u : {v : Fin 3 → ℝ | HyperParamValid ε v} |
        hyperEdgeLen ε η u.val (triNext q) + hyperEdgeLen ε η u.val (triPrev q) ≤
          hyperEdgeLen ε η u.val q} by ext ⟨u, hu⟩; exact ⟨fun hm ↦ hm.2, fun hm ↦ ⟨hu, hm⟩⟩]
  exact isClosed_le ((hcont_l (triNext q)).add (hcont_l (triPrev q))) (hcont_l q)

/-! ### Implicit-function threshold hypersurfaces -/

private lemma hyperDegenGapF_contDiff {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η) (q : Fin 3) :
    ContDiff ℝ ω (fun z : (ℝ × ℝ) × ℝ ↦ hyperDegenGapF ε η q z.1 z.2) := by
  have hcoord : ∀ a, ContDiff ℝ ω
      (fun z : (ℝ × ℝ) × ℝ ↦ if a = q then z.2 else if a = triNext q then z.1.1 else z.1.2) :=
    fun a ↦ by split_ifs <;> fun_prop
  have hc_cd : ∀ k, ContDiff ℝ ω (fun z : (ℝ × ℝ) × ℝ ↦
      hyperCoshEdgeLen ε η (fun a ↦ hyperUOfF (ε a)
        (if a = q then z.2 else if a = triNext q then z.1.1 else z.1.2)) k) := fun k ↦ by
    rw [show (fun z : (ℝ × ℝ) × ℝ ↦ hyperCoshEdgeLen ε η (fun a ↦ hyperUOfF (ε a)
        (if a = q then z.2 else if a = triNext q then z.1.1 else z.1.2)) k) = _ from
      funext fun z ↦ hyperCoshEdgeLen_hyperUOfF h.1 η _ k]
    have hsq : ∀ a, ContDiff ℝ ω (fun z : (ℝ × ℝ) × ℝ ↦ Real.sqrt (1 + ε a * Real.exp (2 *
        (if a = q then z.2 else if a = triNext q then z.1.1 else z.1.2)))) := fun a ↦
      (contDiff_const.add (contDiff_const.mul (contDiff_const.mul (hcoord a)).exp)).sqrt
        fun _ ↦ by rcases h.1 a with ha | ha <;> positivity
    exact ((hsq _).mul (hsq _)).add ((contDiff_const.mul (hcoord _).exp).mul (hcoord _).exp)
  have hl_cd : ∀ k, ContDiff ℝ ω (fun z : (ℝ × ℝ) × ℝ ↦ hyperEdgeLen ε η (fun a ↦
      hyperUOfF (ε a) (if a = q then z.2 else if a = triNext q then z.1.1 else z.1.2)) k) :=
    fun k ↦ contDiff_iff_contDiffAt.mpr fun z ↦
      (Real.contDiffAt_arcosh (h.one_lt_hyperCoshEdgeLen
        (hyperParamValid_hyperUOfF ε _) k)).comp z (hc_cd k).contDiffAt
  exact ((hl_cd (triNext q)).add (hl_cd (triPrev q))).sub (hl_cd q)

private lemma hyperDegenGapF_mono {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η)
    {q : Fin 3} (hq : 0 < hyperDegenCoeff ε η q) (p : ℝ × ℝ) :
    StrictMono (hyperDegenGapF ε η q p) :=
  strictMono_of_deriv_pos fun t ↦ by
    obtain ⟨d, hd_pos, hd⟩ := hyperDegenGapF_deriv_aux h q (Or.inl hq) p t; rwa [hd.deriv]

private lemma hyperDegenGapF_exists_neg {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η)
    {q : Fin 3} (hq : 0 < hyperDegenCoeff ε η q) (p : ℝ × ℝ) :
    ∃ t0 : ℝ, hyperDegenGapF ε η q p t0 < 0 := by
  have hcq_gt : 1 < Real.sqrt (1 + ε (triNext q) * Real.exp (2 * p.1)) *
      Real.sqrt (1 + ε (triPrev q) * Real.exp (2 * p.2)) + η q * Real.exp p.1 * Real.exp p.2 := by
    have := h.one_lt_hyperCoshEdgeLen (hyperParamValid_hyperUOfF ε (triVec q p.1 p.2 0)) q
    rwa [hyperCoshEdgeLen_hyperUOfF h.1, triVec_triNext, triVec_triPrev] at this
  have hbot_neg : Real.arcosh (Real.sqrt (1 + ε (triPrev q) * Real.exp (2 * p.2))) +
      Real.arcosh (Real.sqrt (1 + ε (triNext q) * Real.exp (2 * p.1))) -
      Real.arcosh (Real.sqrt (1 + ε (triNext q) * Real.exp (2 * p.1)) *
        Real.sqrt (1 + ε (triPrev q) * Real.exp (2 * p.2)) +
        η q * Real.exp p.1 * Real.exp p.2) < 0 := by
    refine sub_neg.mpr (arcosh_add_lt_arcosh (one_le_sqrt_eps_exp h.1 _ p.2)
      (one_le_sqrt_eps_exp h.1 _ p.1) hcq_gt.le ?_)
    rw [sqrt_vertexCosh_sq_sub_one h.1 (triPrev q) p.2,
      sqrt_vertexCosh_sq_sub_one h.1 (triNext q) p.1]
    rw [hyperDegenCoeff_def] at hq; have heq := (h.2 q).2.2.1
    rcases h.1 (triNext q) with hj | hj <;> rcases h.1 (triPrev q) with hk | hk <;>
      simp only [hj, hk, one_mul, zero_mul, mul_zero, zero_add] at hq heq ⊢
    · linarith [mul_pos (mul_pos heq (Real.exp_pos p.1)) (Real.exp_pos p.2)]
    · linarith [mul_pos (mul_pos heq (Real.exp_pos p.1)) (Real.exp_pos p.2)]
    · linarith [mul_pos (mul_pos heq (Real.exp_pos p.1)) (Real.exp_pos p.2)]
    · nlinarith [show 1 < η q by nlinarith, mul_pos (Real.exp_pos p.1) (Real.exp_pos p.2)]
  exact ((tendsto_hyperDegenGapF_atBot h q p).eventually (Iio_mem_nhds hbot_neg)).exists

private lemma hyperDegenGapF_exists_pos {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η)
    (q : Fin 3) (p : ℝ × ℝ) : ∃ t1 : ℝ, 0 < hyperDegenGapF ε η q p t1 := by
  set j := triNext q; set k := triPrev q
  set Ck := Real.sqrt (1 + ε k * Real.exp (2 * p.2)); set Sk := Real.exp p.2
  have hej := (h.2 j).2.2.1
  have hother : triNext j = k ∧ triPrev j = q ∨ triNext j = q ∧ triPrev j = k := by
    fin_cases q <;> decide
  have hce : ∀ t : ℝ, hyperCoshEdgeLen ε η (fun a ↦ hyperUOfF (ε a) (triVec q p.1 p.2 t a)) j =
      Ck * Real.sqrt (1 + ε q * Real.exp (2 * t)) + η j * Sk * Real.exp t := fun t ↦ by
    rw [hyperCoshEdgeLen_hyperUOfF h.1]
    rcases hother with ⟨hn, hp⟩ | ⟨hn, hp⟩ <;> [simp [j, k, Ck, Sk, hn, hp];
      (simp [j, k, Ck, Sk, hn, hp]; ring)]
  obtain ⟨α, hα_pos, hα_le⟩ : ∃ α > 0, ∀ t : ℝ, α * Real.exp t ≤
      hyperCoshEdgeLen ε η (fun a ↦ hyperUOfF (ε a) (triVec q p.1 p.2 t a)) j := by
    by_cases hηj : 0 < η j
    · refine ⟨η j * Sk, by positivity, fun t ↦ ?_⟩; rw [hce t]
      nlinarith [Real.sqrt_nonneg (1 + ε q * Real.exp (2 * t)),
        Real.sqrt_nonneg (1 + ε k * Real.exp (2 * p.2))]
    · push Not at hηj
      have hεqk : ε q = 1 ∧ ε k = 1 := by
        rcases hother with ⟨hn, hp⟩ | ⟨hn, hp⟩ <;> rw [hn, hp] at hej <;>
          rcases h.1 q with hq' | hq' <;> rcases h.1 k with hk | hk <;>
            simp [hq', hk] at hej <;> try linarith
        all_goals exact ⟨hq', hk⟩
      have hηj_gt : -1 < η j := by
        rcases hother with ⟨hn, hp⟩ | ⟨hn, hp⟩ <;> simp [hn, hp, hεqk.1, hεqk.2] at hej <;> linarith
      have hCk_gt : Sk < Ck := by
        have h1 : Sk ^ 2 < Ck ^ 2 := by
          simp only [Ck, Sk, hεqk.2, one_mul]
          rw [Real.sq_sqrt (by positivity), two_mul, Real.exp_add, sq]; linarith
        nlinarith [sq_nonneg (Ck - Sk), Real.exp_pos p.2,
          Real.sqrt_nonneg (1 + ε k * Real.exp (2 * p.2))]
      refine ⟨Ck + η j * Sk, by nlinarith [Real.exp_pos p.2], fun t ↦ ?_⟩; rw [hce t]
      have hCq_gt : Real.exp t ≤ Real.sqrt (1 + ε q * Real.exp (2 * t)) := by
        rw [hεqk.1, one_mul, ← Real.sqrt_sq (Real.exp_pos t).le]
        exact Real.sqrt_le_sqrt (by rw [two_mul, Real.exp_add, sq]; linarith)
      linarith [mul_le_mul_of_nonneg_left hCq_gt (le_trans (Real.exp_pos p.2).le hCk_gt.le)]
  set C0 := hyperCoshEdgeLen ε η (fun a ↦ hyperUOfF (ε a) (triVec q p.1 p.2 0 a)) q
  set t1 := Real.log ((C0 + 1) / α); refine ⟨t1, ?_⟩
  have hC0_gt : 1 < C0 := h.one_lt_hyperCoshEdgeLen (hyperParamValid_hyperUOfF ε _) q
  have hexp_t1 : α * Real.exp t1 = C0 + 1 := by
    rw [Real.exp_log (div_pos (by linarith) hα_pos)]; field_simp
  have hj_one := h.one_lt_hyperCoshEdgeLen (hyperParamValid_hyperUOfF ε (triVec q p.1 p.2 t1)) j
  have hj_gt : Real.arcosh C0 <
      hyperEdgeLen ε η (fun a ↦ hyperUOfF (ε a) (triVec q p.1 p.2 t1 a)) (triNext q) := by
    change Real.arcosh C0 < hyperEdgeLen ε η _ j
    rw [hyperEdgeLen_def, Real.arcosh_lt_arcosh (by linarith) (by linarith)]; linarith [hα_le t1]
  have hk_nn : 0 ≤ hyperEdgeLen ε η
      (fun a ↦ hyperUOfF (ε a) (triVec q p.1 p.2 t1 a)) (triPrev q) :=
    Real.arcosh_nonneg (h.one_lt_hyperCoshEdgeLen
      (hyperParamValid_hyperUOfF ε (triVec q p.1 p.2 t1)) (triPrev q)).le
  have hcq_t : hyperEdgeLen ε η (fun a ↦ hyperUOfF (ε a) (triVec q p.1 p.2 t1 a)) q =
      Real.arcosh C0 := by
    simp only [C0, hyperEdgeLen_def, hyperCoshEdgeLen_def, triVec_triNext, triVec_triPrev]
  rw [hyperDegenGapF_eq_triVec]; linarith

private lemma existsUnique_hyperDegenGapF_eq_zero {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η)
    {q : Fin 3} (hq : 0 < hyperDegenCoeff ε η q) (p : ℝ × ℝ) :
    ∃! t : ℝ, hyperDegenGapF ε η q p t = 0 := by
  have hmono := hyperDegenGapF_mono h hq p
  have hcont : Continuous (hyperDegenGapF ε η q p) :=
    Continuous.comp (g := fun z : (ℝ × ℝ) × ℝ ↦ hyperDegenGapF ε η q z.1 z.2)
      (f := fun t : ℝ ↦ (p, t)) (hyperDegenGapF_contDiff h q).continuous
      (Continuous.prodMk continuous_const continuous_id)
  obtain ⟨t0, ht0⟩ := hyperDegenGapF_exists_neg h hq p
  obtain ⟨t1, ht1⟩ := hyperDegenGapF_exists_pos h q p
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (hmono.le_iff_le.mp (by linarith)) hcont.continuousOn
    (⟨ht0.le, ht1.le⟩ : (0 : ℝ) ∈ Icc _ _)
  exact ⟨t, ht, fun s hs ↦ hmono.injective (hs.trans ht.symm)⟩

/-- Unique threshold function $\psi_q(f_{\mathrm{next}(q)}, f_{\mathrm{prev}(q)})$ in unified
$f$-coordinates separating the degenerate region $V_q$ when `0 < hyperDegenCoeff ε η q`. -/
noncomputable def hyperDegenThreshF (ε η : Fin 3 → ℝ) (q : Fin 3) (x y : ℝ) : ℝ :=
  Classical.epsilon fun t ↦ hyperDegenGapF ε η q (x, y) t = 0

/-- Threshold function $\varphi_q(u_{\mathrm{next}(q)}, u_{\mathrm{prev}(q)})$ in
$u$-coordinates separating $V_q$ when `0 < hyperDegenCoeff ε η q`. -/
noncomputable def hyperDegenThreshU (ε η : Fin 3 → ℝ) (q : Fin 3) (uNext uPrev : ℝ) : ℝ :=
  hyperUOfF (ε q) (hyperDegenThreshF ε η q
    (hyperFOfU (ε (triNext q)) uNext) (hyperFOfU (ε (triPrev q)) uPrev))

lemma hyperDegenThreshF_def (ε η : Fin 3 → ℝ) (q : Fin 3) (x y : ℝ) :
    hyperDegenThreshF ε η q x y = Classical.epsilon fun t ↦ hyperDegenGapF ε η q (x, y) t = 0 := rfl

lemma hyperDegenThreshU_def (ε η : Fin 3 → ℝ) (q : Fin 3) (uNext uPrev : ℝ) :
    hyperDegenThreshU ε η q uNext uPrev =
      hyperUOfF (ε q) (hyperDegenThreshF ε η q
        (hyperFOfU (ε (triNext q)) uNext) (hyperFOfU (ε (triPrev q)) uPrev)) := rfl

lemma hyperDegenGapF_threshF {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η)
    {q : Fin 3} (hq : 0 < hyperDegenCoeff ε η q) (x y : ℝ) :
    hyperDegenGapF ε η q (x, y) (hyperDegenThreshF ε η q x y) = 0 :=
  Classical.epsilon_spec (existsUnique_hyperDegenGapF_eq_zero h hq (x, y)).exists

/-- In unified $f$-coordinates, under `HyperTriStructCond ε η` and `0 < hyperDegenCoeff ε η q`,
`f ∈ hyperDegenRegionF ε η q` holds if and only if
`f q ≤ hyperDegenThreshF ε η q (f (triNext q)) (f (triPrev q))`. -/
theorem mem_hyperDegenRegionF_iff_thresh {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η)
    {q : Fin 3} (hq : 0 < hyperDegenCoeff ε η q) (f : Fin 3 → ℝ) :
    f ∈ hyperDegenRegionF ε η q ↔
      f q ≤ hyperDegenThreshF ε η q (f (triNext q)) (f (triPrev q)) := by
  have hmono := hyperDegenGapF_mono h hq (f (triNext q), f (triPrev q))
  have hzero := hyperDegenGapF_threshF h hq (f (triNext q)) (f (triPrev q))
  have hgap : hyperDegenGapF ε η q (f (triNext q), f (triPrev q)) (f q) ≤ 0 ↔
      f ∈ hyperDegenRegionF ε η q := by
    rw [hyperDegenGapF_eq_triVec]
    simp only [triVec_eq_self q f, sub_nonpos, mem_hyperDegenRegionF_iff]
  rw [← hgap, ← hzero, hmono.le_iff_le]

/-- Under `HyperTriStructCond ε η` and `0 < hyperDegenCoeff ε η q`,
`u ∈ hyperDegenRegion ε η q` holds if and only if `HyperParamValid ε u` and
`u q ≤ hyperDegenThreshU ε η q (u (triNext q)) (u (triPrev q))`. -/
theorem mem_hyperDegenRegion_iff_thresh {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η)
    {q : Fin 3} (hq : 0 < hyperDegenCoeff ε η q) (u : Fin 3 → ℝ) :
    u ∈ hyperDegenRegion ε η q ↔ HyperParamValid ε u ∧
      u q ≤ hyperDegenThreshU ε η q (u (triNext q)) (u (triPrev q)) := by
  by_cases hu : HyperParamValid ε u
  · set f := fun a ↦ hyperFOfU (ε a) (u a)
    have hu_eq : (fun a ↦ hyperUOfF (ε a) (f a)) = u :=
      funext fun a ↦ hyperUOfF_hyperFOfU (h.1 a) (hu a)
    rw [show (u ∈ hyperDegenRegion ε η q) ↔ f ∈ hyperDegenRegionF ε η q by
      rw [hyperDegenRegionF_iff_hyperUOfF_mem, hu_eq], mem_hyperDegenRegionF_iff_thresh h hq f]
    simp only [hu, true_and, hyperDegenThreshU, f]
    conv_rhs => rw [← hyperUOfF_hyperFOfU (h.1 q) (hu q)]
    exact (strictMono_hyperUOfF (h.1 q)).le_iff_le.symm
  · exact ⟨fun hm ↦ (hu hm.1).elim, fun hm ↦ (hu hm.1).elim⟩

/-- Under `HyperTriStructCond ε η` and `0 < hyperDegenCoeff ε η q`, equality
$l_{\mathrm{next}(q)}(u) + l_{\mathrm{prev}(q)}(u) = l_q(u)$ for valid `u` holds iff
`u q = hyperDegenThreshU ε η q (u (triNext q)) (u (triPrev q))`. -/
theorem hyperEdgeLen_add_eq_iff_thresh {ε η u : Fin 3 → ℝ} (h : HyperTriStructCond ε η)
    (hu : HyperParamValid ε u) {q : Fin 3} (hq : 0 < hyperDegenCoeff ε η q) :
    hyperEdgeLen ε η u (triNext q) + hyperEdgeLen ε η u (triPrev q) = hyperEdgeLen ε η u q ↔
      u q = hyperDegenThreshU ε η q (u (triNext q)) (u (triPrev q)) := by
  set f := fun a ↦ hyperFOfU (ε a) (u a)
  have hu_eq : (fun a ↦ hyperUOfF (ε a) (f a)) = u :=
    funext fun a ↦ hyperUOfF_hyperFOfU (h.1 a) (hu a)
  have hmono := hyperDegenGapF_mono h hq (f (triNext q), f (triPrev q))
  have hzero := hyperDegenGapF_threshF h hq (f (triNext q)) (f (triPrev q))
  have hgap : hyperDegenGapF ε η q (f (triNext q), f (triPrev q)) (f q) = 0 ↔
      hyperEdgeLen ε η u (triNext q) + hyperEdgeLen ε η u (triPrev q) = hyperEdgeLen ε η u q := by
    rw [hyperDegenGapF_eq_triVec]; simp only [triVec_eq_self q f, hu_eq, sub_eq_zero]
  rw [← hgap, ← hzero, hmono.injective.eq_iff, hyperDegenThreshU_def]
  conv_rhs => rw [← hyperUOfF_hyperFOfU (h.1 q) (hu q)]
  exact (strictMono_hyperUOfF (h.1 q)).injective.eq_iff.symm

/-- Under `HyperTriStructCond ε η` and `0 < hyperDegenCoeff ε η q`, the threshold function
`hyperDegenThreshF ε η q` is real-analytic (`AnalyticOnNhd ℝ`) on `ℝ × ℝ`. -/
theorem analyticOnNhd_hyperDegenThreshF {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η)
    {q : Fin 3} (hq : 0 < hyperDegenCoeff ε η q) :
    AnalyticOnNhd ℝ (fun p : ℝ × ℝ ↦ hyperDegenThreshF ε η q p.1 p.2) Set.univ := by
  refine ContDiff.analyticOnNhd (contDiff_iff_contDiffAt.mpr fun p0 ↦ ?_)
  set t0 := hyperDegenThreshF ε η q p0.1 p0.2
  have hcd : ContDiffAt ℝ ω (fun z : (ℝ × ℝ) × ℝ ↦ hyperDegenGapF ε η q z.1 z.2) (p0, t0) :=
    (hyperDegenGapF_contDiff h q).contDiffAt
  obtain ⟨d, hd_pos, hd_gap⟩ := hyperDegenGapF_deriv_aux h q (Or.inl hq) p0 t0
  have hinv : (fderiv ℝ (fun z : (ℝ × ℝ) × ℝ ↦ hyperDegenGapF ε η q z.1 z.2) (p0, t0) ∘L
      ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
    have hL : (fderiv ℝ (fun z : (ℝ × ℝ) × ℝ ↦ hyperDegenGapF ε η q z.1 z.2) (p0, t0) ∘L
        ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ) = d • ContinuousLinearMap.id ℝ ℝ := by
      have hfd := (hcd.differentiableAt (by simp)).hasFDerivAt
      have hcomp := (hfd.comp t0 ((hasFDerivAt_const p0 t0).prodMk (hasFDerivAt_id t0))).hasDerivAt
      have hval : (fderiv ℝ (fun z : (ℝ × ℝ) × ℝ ↦ hyperDegenGapF ε η q z.1 z.2) (p0, t0))
          (0, (1 : ℝ)) = d := by simpa using (hd_gap.unique hcomp).symm
      ext; simp [hval]
    rw [hL]
    refine ContinuousLinearMap.IsInvertible.of_inverse
      (g := d⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_ <;> (ext; simp [hd_pos.ne'])
  refine (hcd.contDiffAt_implicitFunction (by simp) hinv).congr_of_eventuallyEq ?_
  filter_upwards [hcd.eventually_apply_implicitFunction (by simp) hinv] with p hp
  rw [hyperDegenGapF_threshF h hq p0.1 p0.2] at hp
  exact (existsUnique_hyperDegenGapF_eq_zero h hq p).unique (hyperDegenGapF_threshF h hq p.1 p.2) hp

/-- Under `HyperTriStructCond ε η` and `0 < hyperDegenCoeff ε η q`, the threshold function
`hyperDegenThreshF ε η q` is $C^\infty$ on `ℝ × ℝ`. -/
theorem contDiff_hyperDegenThreshF {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η)
    {q : Fin 3} (hq : 0 < hyperDegenCoeff ε η q) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ hyperDegenThreshF ε η q p.1 p.2) :=
  (analyticOnNhd_hyperDegenThreshF h hq).contDiff

/-- Under `HyperTriStructCond ε η` and `0 < hyperDegenCoeff ε η q`, the threshold function
`hyperDegenThreshU ε η q` is real-analytic (`AnalyticOnNhd ℝ`) on
`{x | ε (triNext q) = 1 → x < 0} ×ˢ {y | ε (triPrev q) = 1 → y < 0}`. -/
theorem analyticOnNhd_hyperDegenThreshU {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η)
    {q : Fin 3} (hq : 0 < hyperDegenCoeff ε η q) :
    AnalyticOnNhd ℝ (fun p : ℝ × ℝ ↦ hyperDegenThreshU ε η q p.1 p.2)
      ({x | ε (triNext q) = 1 → x < 0} ×ˢ {y | ε (triPrev q) = 1 → y < 0}) := by
  intro p hp
  have hf1 : ContDiffAt ℝ ω (hyperFOfU (ε (triNext q))) p.1 :=
    (analyticOnNhd_hyperFOfU (h.1 (triNext q)) p.1 hp.1).contDiffAt
  have hf2 : ContDiffAt ℝ ω (hyperFOfU (ε (triPrev q))) p.2 :=
    (analyticOnNhd_hyperFOfU (h.1 (triPrev q)) p.2 hp.2).contDiffAt
  let qpt : ℝ × ℝ := (hyperFOfU (ε (triNext q)) p.1, hyperFOfU (ε (triPrev q)) p.2)
  have hF : ContDiffAt ℝ ω (fun r : ℝ × ℝ ↦ hyperDegenThreshF ε η q r.1 r.2) qpt :=
    ((analyticOnNhd_hyperDegenThreshF h hq).contDiff (n := ω)).contDiffAt
  have hU : ContDiffAt ℝ ω (hyperUOfF (ε q)) (hyperDegenThreshF ε η q qpt.1 qpt.2) :=
    ((analyticOnNhd_hyperUOfF (ε q)).contDiff (n := ω)).contDiffAt
  exact (hU.comp p (hF.comp p ((hf1.comp p contDiffAt_fst).prodMk
    (hf2.comp p contDiffAt_snd)))).analyticAt

/-- Under `HyperTriStructCond ε η` and `0 < hyperDegenCoeff ε η q`, the threshold function
`hyperDegenThreshU ε η q` is $C^\infty$ on `{x | ε (triNext q) = 1 → x < 0} ×ˢ
{y | ε (triPrev q) = 1 → y < 0}`. -/
theorem contDiffOn_hyperDegenThreshU {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η)
    {q : Fin 3} (hq : 0 < hyperDegenCoeff ε η q) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ hyperDegenThreshU ε η q p.1 p.2)
      ({x | ε (triNext q) = 1 → x < 0} ×ˢ {y | ε (triPrev q) = 1 → y < 0}) :=
  fun p hp ↦ (analyticOnNhd_hyperDegenThreshU h hq p hp).contDiffAt.contDiffWithinAt

/-- Whenever `ε q = 1`, `hyperDegenThreshU ε η q x y < 0`. -/
lemma hyperDegenThreshU_neg_of_one {ε η : Fin 3 → ℝ} {q : Fin 3} (hεq : ε q = 1) (x y : ℝ) :
    hyperDegenThreshU ε η q x y < 0 := by
  rw [hyperDegenThreshU_def, hεq]; exact hyperUOfF_neg_of_one _

/-- Under `HyperTriStructCond ε η`, the $f$-coordinate degenerate regions `hyperDegenRegionF ε η q`
are pairwise disjoint. -/
theorem hyperDegenRegionF_pairwise_disjoint {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η) :
    Pairwise fun p q ↦ Disjoint (hyperDegenRegionF ε η p) (hyperDegenRegionF ε η q) :=
  fun _ _ hpq ↦ Set.disjoint_left.mpr fun _ hfp hfq ↦
    Set.disjoint_left.mp (hyperDegenRegion_pairwise_disjoint h hpq)
      (hyperDegenRegionF_iff_hyperUOfF_mem.mp hfp) (hyperDegenRegionF_iff_hyperUOfF_mem.mp hfq)

/-- Under `HyperTriStructCond ε η`, if `hyperDegenCoeff ε η q ≤ 0`, then
`hyperDegenRegionF ε η q = ∅`. -/
theorem hyperDegenRegionF_eq_empty_of_nonpos {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η)
    {q : Fin 3} (hq : hyperDegenCoeff ε η q ≤ 0) : hyperDegenRegionF ε η q = ∅ := by
  ext f; simp only [mem_empty_iff_false, iff_false]
  exact fun hf ↦ Set.eq_empty_iff_forall_notMem.mp
    (hyperDegenRegion_eq_empty_of_nonpos h hq) _ (hyperDegenRegionF_iff_hyperUOfF_mem.mp hf)

/-! ### Nonemptiness and path-connectedness of `{u | IsHyperTriAdmissible ε η u}` -/

/-- Under `HyperTriStructCond ε η`, if `0 < hyperDegenCoeff ε η q`, then
`hyperDegenRegionF ε η q` is nonempty. -/
theorem hyperDegenRegionF_nonempty_of_pos {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η)
    {q : Fin 3} (hq : 0 < hyperDegenCoeff ε η q) : (hyperDegenRegionF ε η q).Nonempty := by
  set f := triVec q 0 0 (hyperDegenThreshF ε η q 0 0)
  exact ⟨f, (mem_hyperDegenRegionF_iff_thresh h hq f).mpr (by simp [f])⟩

/-- Under `HyperTriStructCond ε η`, `hyperDegenRegionF ε η q` is nonempty iff
`0 < hyperDegenCoeff ε η q`. -/
theorem hyperDegenRegionF_nonempty_iff {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η)
    (q : Fin 3) : (hyperDegenRegionF ε η q).Nonempty ↔ 0 < hyperDegenCoeff ε η q :=
  ⟨fun hne ↦ not_le.mp fun hle ↦ by
      rw [hyperDegenRegionF_eq_empty_of_nonpos h hle] at hne; exact Set.not_nonempty_empty hne,
    hyperDegenRegionF_nonempty_of_pos h⟩

/-- Under `HyperTriStructCond ε η`, if `0 < hyperDegenCoeff ε η q`, then
`hyperDegenRegion ε η q` is nonempty. -/
theorem hyperDegenRegion_nonempty_of_pos {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η)
    {q : Fin 3} (hq : 0 < hyperDegenCoeff ε η q) : (hyperDegenRegion ε η q).Nonempty :=
  let ⟨_, hf⟩ := hyperDegenRegionF_nonempty_of_pos h hq
  ⟨_, hyperDegenRegionF_iff_hyperUOfF_mem.mp hf⟩

/-- Under `HyperTriStructCond ε η`, `hyperDegenRegion ε η q` is nonempty iff
`0 < hyperDegenCoeff ε η q`. -/
theorem hyperDegenRegion_nonempty_iff {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η)
    (q : Fin 3) : (hyperDegenRegion ε η q).Nonempty ↔ 0 < hyperDegenCoeff ε η q :=
  ⟨fun hne ↦ not_le.mp fun hle ↦ by
      rw [hyperDegenRegion_eq_empty_of_nonpos h hle] at hne; exact Set.not_nonempty_empty hne,
    hyperDegenRegion_nonempty_of_pos h⟩

private lemma mem_hyperTriAdmissible_hyperUOfF_iff {ε η f : Fin 3 → ℝ}
    (h : HyperTriStructCond ε η) :
    IsHyperTriAdmissible ε η (fun a ↦ hyperUOfF (ε a) (f a)) ↔
      ∀ q : Fin 3, f ∉ hyperDegenRegionF ε η q := by
  constructor
  · intro hf q hq; have h1 := hf.2.2 q; rw [mem_hyperDegenRegionF_iff] at hq; linarith
  · intro hf; by_contra hnot
    have hm : (fun a ↦ hyperUOfF (ε a) (f a)) ∈
        {u | HyperParamValid ε u} \ {u | IsHyperTriAdmissible ε η u} :=
      ⟨hyperParamValid_hyperUOfF ε f, hnot⟩
    rw [hyperParamValid_diff_hyperTriAdmissible h] at hm
    simp only [mem_iUnion, exists_prop] at hm; obtain ⟨q, _, hq⟩ := hm
    exact hf q (hyperDegenRegionF_iff_hyperUOfF_mem.mpr hq)

/-- Under `HyperTriStructCond ε η`, the complement of the $f$-coordinate admissible space equals
the disjoint union `⋃ q ∈ hyperDegenIdx ε η, hyperDegenRegionF ε η q`. -/
theorem compl_hyperTriAdmissibleF_eq_iUnion {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η) :
    {f : Fin 3 → ℝ | IsHyperTriAdmissible ε η (fun a ↦ hyperUOfF (ε a) (f a))}ᶜ =
      ⋃ q ∈ hyperDegenIdx ε η, hyperDegenRegionF ε η q := by
  ext f; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, mem_hyperTriAdmissible_hyperUOfF_iff h,
    not_forall, not_not, mem_iUnion, mem_hyperDegenIdx, exists_prop]
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨q, not_le.mp fun hle ↦ ?_, hq⟩, fun ⟨q, _, hq⟩ ↦ ⟨q, hq⟩⟩
  exact Set.eq_empty_iff_forall_notMem.mp (hyperDegenRegionF_eq_empty_of_nonpos h hle) f hq

/-- Under binary vertex weights `∀ a, ε a = 0 ∨ ε a = 1`, the $f$-coordinate admissible space is
open in `Fin 3 → ℝ`. -/
theorem isOpen_hyperTriAdmissibleF {ε : Fin 3 → ℝ} (hε : ∀ a, ε a = 0 ∨ ε a = 1)
    (η : Fin 3 → ℝ) :
    IsOpen {f : Fin 3 → ℝ | IsHyperTriAdmissible ε η (fun a ↦ hyperUOfF (ε a) (f a))} :=
  (isOpen_hyperTriAdmissible hε η).preimage
    (continuous_pi fun a ↦ (contDiff_hyperUOfF (ε a)).continuous.comp (continuous_apply a))

/-- Product homeomorphism `(Fin 3 → ℝ) ≃ₜ {u : Fin 3 → ℝ | HyperParamValid ε u}` induced by the
coordinate diffeomorphisms `hyperUOfF (ε a)` and `hyperFOfU (ε a)`. -/
noncomputable def hyperUOfFHomeomorph {ε : Fin 3 → ℝ} (hε : ∀ a, ε a = 0 ∨ ε a = 1) :
    (Fin 3 → ℝ) ≃ₜ {u : Fin 3 → ℝ | HyperParamValid ε u} where
  toFun f := ⟨fun a ↦ hyperUOfF (ε a) (f a), hyperParamValid_hyperUOfF ε f⟩
  invFun u a := hyperFOfU (ε a) (u.val a)
  left_inv f := funext fun a ↦ hyperFOfU_hyperUOfF (hε a) (f a)
  right_inv u := Subtype.ext <| funext fun a ↦ hyperUOfF_hyperFOfU (hε a) (u.property a)
  continuous_toFun := Continuous.subtype_mk
    (continuous_pi fun a ↦ (contDiff_hyperUOfF (ε a)).continuous.comp (continuous_apply a)) _
  continuous_invFun := continuous_pi fun a ↦
    (contDiffOn_hyperFOfU (hε a)).continuousOn.comp_continuous
      ((continuous_apply a).comp continuous_subtypeVal) fun u ↦ u.property a

@[simp]
lemma hyperUOfFHomeomorph_apply {ε : Fin 3 → ℝ} (hε : ∀ a, ε a = 0 ∨ ε a = 1)
    (f : Fin 3 → ℝ) (a : Fin 3) :
    ((hyperUOfFHomeomorph hε f : {u : Fin 3 → ℝ | HyperParamValid ε u}) : Fin 3 → ℝ) a =
      hyperUOfF (ε a) (f a) := rfl

@[simp]
lemma hyperUOfFHomeomorph_symm_apply {ε : Fin 3 → ℝ} (hε : ∀ a, ε a = 0 ∨ ε a = 1)
    (u : {u : Fin 3 → ℝ | HyperParamValid ε u}) (a : Fin 3) :
    (hyperUOfFHomeomorph hε).symm u a = hyperFOfU (ε a) (u.val a) := rfl

/-- Under `HyperTriStructCond ε η`, the $f$-coordinate admissible domain equals the hypograph
complement `TauCeti.hypographComplement (hyperDegenIdx ε η) ...`. -/
theorem hyperTriAdmissibleF_eq_hypographComplement {ε η : Fin 3 → ℝ}
    (h : HyperTriStructCond ε η) :
    {f : Fin 3 → ℝ | IsHyperTriAdmissible ε η (fun a ↦ hyperUOfF (ε a) (f a))} =
      TauCeti.hypographComplement (hyperDegenIdx ε η)
        (fun q f ↦ hyperDegenThreshF ε η q (f (triNext q)) (f (triPrev q))) := by
  ext f
  simp only [Set.mem_ofPred_eq, mem_hyperTriAdmissible_hyperUOfF_iff h,
    TauCeti.mem_hypographComplement, mem_hyperDegenIdx]
  constructor
  · intro hf q hq
    exact not_le.mp fun hle ↦ hf q ((mem_hyperDegenRegionF_iff_thresh h hq f).mpr hle)
  · intro hf q hmem
    by_cases hq : 0 < hyperDegenCoeff ε η q
    · exact not_lt_of_ge ((mem_hyperDegenRegionF_iff_thresh h hq f).mp hmem) (hf q hq)
    · exact Set.eq_empty_iff_forall_notMem.mp
        (hyperDegenRegionF_eq_empty_of_nonpos h (not_lt.mp hq)) f hmem

/-- Under `HyperTriStructCond ε η`, the unified $f$-coordinate admissible space
`{f : Fin 3 → ℝ | IsHyperTriAdmissible ε η (fun a ↦ hyperUOfF (ε a) (f a))}` is simply connected. -/
theorem isSimplyConnected_hyperTriAdmissibleF {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η) :
    IsSimplyConnected
      {f : Fin 3 → ℝ | IsHyperTriAdmissible ε η (fun a ↦ hyperUOfF (ε a) (f a))} := by
  let ψ : Fin 3 → (Fin 3 → ℝ) → ℝ :=
    fun q f ↦ hyperDegenThreshF ε η q (f (triNext q)) (f (triPrev q))
  have hregion : ∀ q ∈ hyperDegenIdx ε η,
      TauCeti.coordHypograph ψ q = hyperDegenRegionF ε η q := by
    intro q hq
    ext f
    exact (mem_hyperDegenRegionF_iff_thresh h (mem_hyperDegenIdx.mp hq) f).symm
  rw [hyperTriAdmissibleF_eq_hypographComplement h]
  refine TauCeti.isSimplyConnected_hypographComplement
    (fun q hq ↦ ?_) (fun q _ f s ↦ ?_) (fun p hp q hq hpq ↦ ?_)
  · exact Continuous.comp (g := fun r : ℝ × ℝ ↦ hyperDegenThreshF ε η q r.1 r.2)
      (f := fun f : Fin 3 → ℝ ↦ (f (triNext q), f (triPrev q)))
      (contDiff_hyperDegenThreshF h (mem_hyperDegenIdx.mp hq)).continuous
      (Continuous.prodMk (continuous_apply (triNext q)) (continuous_apply (triPrev q)))
  · simp [Function.update_of_ne (triNext_ne_self q), Function.update_of_ne (triPrev_ne_self q)]
  · rw [hregion p hp, hregion q hq]
    exact hyperDegenRegionF_pairwise_disjoint h hpq

/-- Under `HyperTriStructCond ε η`, the $f$-coordinate admissible space is nonempty. -/
theorem isHyperTriAdmissibleF_nonempty {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η) :
    {f : Fin 3 → ℝ | IsHyperTriAdmissible ε η (fun a ↦ hyperUOfF (ε a) (f a))}.Nonempty :=
  (isSimplyConnected_hyperTriAdmissibleF h).nonempty

/-- Under `HyperTriStructCond ε η`, the $f$-coordinate admissible space is path-connected. -/
theorem isPathConnected_hyperTriAdmissibleF {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η) :
    IsPathConnected {f : Fin 3 → ℝ | IsHyperTriAdmissible ε η (fun a ↦ hyperUOfF (ε a) (f a))} :=
  (isSimplyConnected_hyperTriAdmissibleF h).isPathConnected

/-- Under `HyperTriStructCond ε η`, the unified $f$-coordinate admissible subtype is a
`SimplyConnectedSpace`. -/
theorem simplyConnectedSpace_hyperTriAdmissibleF {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η) :
    SimplyConnectedSpace
      {f : Fin 3 → ℝ // IsHyperTriAdmissible ε η (fun a ↦ hyperUOfF (ε a) (f a))} :=
  (isSimplyConnected_hyperTriAdmissibleF h).simplyConnectedSpace

/-- Under `HyperTriStructCond ε η`, the hyperbolic admissible space
`{u : Fin 3 → ℝ | IsHyperTriAdmissible ε η u}` is simply connected. -/
theorem isSimplyConnected_hyperTriAdmissible {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η) :
    IsSimplyConnected {u : Fin 3 → ℝ | IsHyperTriAdmissible ε η u} := by
  let ΩF : Set (Fin 3 → ℝ) :=
    {f : Fin 3 → ℝ | IsHyperTriAdmissible ε η (fun a ↦ hyperUOfF (ε a) (f a))}
  let Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := Subtype.val ∘ hyperUOfFHomeomorph h.1
  have hemb : Topology.IsEmbedding Φ :=
    Topology.IsEmbedding.subtypeVal.comp (hyperUOfFHomeomorph h.1).isEmbedding
  have himg : Φ '' ΩF = {u : Fin 3 → ℝ | IsHyperTriAdmissible ε η u} := by
    ext u
    refine ⟨fun ⟨f, hf, hEq⟩ ↦ hEq ▸ hf, fun hu ↦ ?_⟩
    have heq : Φ (fun a ↦ hyperFOfU (ε a) (u a)) = u :=
      funext fun a ↦ hyperUOfF_hyperFOfU (h.1 a) (hu.1 a)
    exact ⟨fun a ↦ hyperFOfU (ε a) (u a), by change IsHyperTriAdmissible ε η (Φ _); rwa [heq], heq⟩
  rw [← himg]
  exact hemb.isSimplyConnected_image.mpr (isSimplyConnected_hyperTriAdmissibleF h)

/-- Under `HyperTriStructCond ε η`, the admissible space `{u | IsHyperTriAdmissible ε η u}`
is nonempty. -/
theorem isHyperTriAdmissible_nonempty {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η) :
    {u | IsHyperTriAdmissible ε η u}.Nonempty :=
  (isSimplyConnected_hyperTriAdmissible h).nonempty

/-- Under `HyperTriStructCond ε η`, the hyperbolic admissible space
`{u | IsHyperTriAdmissible ε η u}` is path-connected. -/
theorem isPathConnected_hyperTriAdmissible {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η) :
    IsPathConnected {u | IsHyperTriAdmissible ε η u} :=
  (isSimplyConnected_hyperTriAdmissible h).isPathConnected

/-- Under `HyperTriStructCond ε η`, `{u : Fin 3 → ℝ // IsHyperTriAdmissible ε η u}` is a
`SimplyConnectedSpace`. -/
theorem simplyConnectedSpace_hyperTriAdmissible {ε η : Fin 3 → ℝ} (h : HyperTriStructCond ε η) :
    SimplyConnectedSpace {u : Fin 3 → ℝ // IsHyperTriAdmissible ε η u} :=
  (isSimplyConnected_hyperTriAdmissible h).simplyConnectedSpace

/-! ### Non-vacuity and sharpness witnesses -/

/-- Positive witness: in the vertex-scaling configuration ($\varepsilon \equiv 0$, $\eta \equiv 1$),
every vertex has $A_q = 1 > 0$ and nonempty `hyperDegenRegion (fun _ ↦ 0) (fun _ ↦ 1) q`. -/
lemma hyperDegenRegion_vertexScaling_nonempty (q : Fin 3) :
    (hyperDegenRegion (fun _ ↦ 0) (fun _ ↦ 1) q).Nonempty :=
  hyperDegenRegion_nonempty_of_pos hyperTriStructCond_equilateral_zero
    (by simp [hyperDegenCoeff_def])

/-- Negative witness: in the tangential circle-packing configuration ($\varepsilon \equiv 1$,
$\eta \equiv 1$), $A_q = 0 \le 0$ and every degenerate region is empty. -/
lemma hyperDegenRegion_tangential_eq_empty (q : Fin 3) :
    hyperDegenRegion (fun _ ↦ 1) (fun _ ↦ 1) q = ∅ :=
  hyperDegenRegion_eq_empty_of_nonpos ⟨fun _ ↦ Or.inr rfl, fun _ ↦ by norm_num⟩
    (by simp [hyperDegenCoeff_def])

end DiscreteConformal
