module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Convex.Midpoint.Basic
import TauCeti.Analysis.Convex.Midpoint.Continuity

/-!
# Symmetric Contraction Semigroups and One-Sided Dini Differential Comparisons

standard Lean axioms Hilbert-space calculus for strongly continuous symmetric contraction
semigroups and
elementary one-sided left-Dini ODE comparison theorems used throughout the Chen–Kumagai heat-kernel
proof:

* `ProbabilityTheory.convexOn_Ici_of_continuousOn_midpoint`: midpoint convexity plus continuity on
  $[0, \infty)$ implies convexity.
* `ProbabilityTheory.SymmetricContractionSemigroup`: strongly continuous symmetric contraction
  semigroups on a real Hilbert space, with spectral-free two-sided differentiability of
  $t \mapsto \langle u, T_t u \rangle$ and polarized trajectories $t \mapsto \langle v, T_t u
  \rangle$, plus lower semicontinuity of the associated Dirichlet form.
* `ProbabilityTheory.le_of_continuousOn_of_left_slope_lt`,
  `ProbabilityTheory.dini_gronwall_le`, `ProbabilityTheory.dini_antitone_le`,
  `ProbabilityTheory.dini_power_decay_le`, `ProbabilityTheory.dini_twoRegime_power_decay_le`,
  `ProbabilityTheory.dini_riccati_lower`: one-sided left-Dini comparison inequalities for Grönwall
  exponential growth, Carlen–Kusuoka–Stroock single- and two-regime ultracontractive power decay,
  and Nash's Riccati differential inequality.
-/

public section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Midpoint Convexity on $[0, \infty)$ -/

section MidpointConvexity

/-- A function that is continuous and midpoint-convex on $[0, \infty)$ is convex on $[0, \infty)$.
Specialization of `TauCeti.convexOn_of_midpoint`. -/
theorem convexOn_Ici_of_continuousOn_midpoint {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Ici 0))
    (hmid : ∀ x ≥ (0 : ℝ), ∀ y ≥ (0 : ℝ), f ((x + y) / 2) ≤ (f x + f y) / 2) :
    ConvexOn ℝ (Ici 0) f :=
  TauCeti.convexOn_of_midpoint (convex_Ici 0) hcont.upperSemicontinuousOn fun x hx y hy ↦ by
    simpa [midpoint_eq_smul_add, invOf_eq_inv, div_eq_inv_mul] using hmid x hx y hy

end MidpointConvexity

/-! ### 2. Abstract Symmetric Contraction Semigroups and Spectral-Free Differentiability -/

section SymmetricContractionSemigroup

/-- A strongly continuous symmetric contraction semigroup $(T_t)_{t \ge 0}$ on a real Hilbert space
$H$. -/
structure SymmetricContractionSemigroup (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] where
  /-- The bounded linear operator $T_t$ at time $t \in \mathbb{R}$. -/
  op : ℝ → H →L[ℝ] H
  /-- Semigroup identity at $t = 0$. -/
  op_zero : op 0 = ContinuousLinearMap.id ℝ H
  /-- Semigroup law $T_{s+t} = T_s \circ T_t$ for $s, t \ge 0$. -/
  op_add : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → op (s + t) = (op s).comp (op t)
  /-- Contraction bound $\|T_t\| \le 1$ for $t \ge 0$. -/
  opNorm_le_one : ∀ {t : ℝ}, 0 ≤ t → ‖op t‖ ≤ 1
  /-- Symmetry $\langle T_t u, v \rangle = \langle u, T_t v \rangle$ for $t \ge 0$. -/
  symm : ∀ {t : ℝ}, 0 ≤ t → ∀ u v : H, ⟪op t u, v⟫ = ⟪u, op t v⟫
  /-- Strong right-continuity at $0$: $T_t u \to u$ as $t \to 0^+$. -/
  tendsto_zero : ∀ u : H, Tendsto (fun t ↦ op t u) (nhdsWithin 0 (Ici 0)) (nhds u)

namespace SymmetricContractionSemigroup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable (T : SymmetricContractionSemigroup H)

/-- Pointwise evaluation at $t = 0$. -/
@[simp] lemma op_zero_apply (u : H) : T.op 0 u = u := by simp [T.op_zero]

/-- Pointwise semigroup composition $T_{s+t} u = T_s (T_t u)$ for $s, t \ge 0$. -/
lemma op_add_apply {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (u : H) :
    T.op (s + t) u = T.op s (T.op t u) := by
  rw [T.op_add hs ht, ContinuousLinearMap.comp_apply]

/-- Contraction bound $\|T_t u\| \le \|u\|$ for $t \ge 0$. -/
lemma norm_op_le {t : ℝ} (ht : 0 ≤ t) (u : H) : ‖T.op t u‖ ≤ ‖u‖ :=
  ((T.op t).le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg u) (T.opNorm_le_one ht))

/-- Strong continuity of the orbit $t \mapsto T_t u$ on $[0, \infty)$. -/
theorem continuousOn_orbit (u : H) : ContinuousOn (fun t ↦ T.op t u) (Ici 0) := by
  intro t ht
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (T.tendsto_zero u) ε hε
  refine ⟨δ, hδ_pos, fun s hs hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist
  rcases le_total t s with hts | hst
  · have hdiff_nn : 0 ≤ s - t := sub_nonneg.mpr hts
    have hdiff_lt : dist (s - t) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hdiff_nn]
      exact (le_abs_self _).trans_lt hdist
    have hrew : T.op s u - T.op t u = T.op t (T.op (s - t) u - u) := by
      rw [map_sub, ← T.op_add_apply ht hdiff_nn, add_sub_cancel]
    rw [dist_eq_norm, hrew]
    exact (T.norm_op_le ht _).trans_lt (by simpa [dist_eq_norm] using hδ hdiff_nn hdiff_lt)
  · have hdiff_nn : 0 ≤ t - s := sub_nonneg.mpr hst
    have hdiff_lt : dist (t - s) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hdiff_nn]
      rw [← abs_neg, neg_sub] at hdist
      exact (le_abs_self _).trans_lt hdist
    have hrew : T.op s u - T.op t u = -(T.op s (T.op (t - s) u - u)) := by
      rw [map_sub, ← T.op_add_apply hs hdiff_nn, add_sub_cancel, neg_sub]
    rw [dist_eq_norm, hrew, norm_neg]
    exact (T.norm_op_le hs _).trans_lt (by simpa [dist_eq_norm] using hδ hdiff_nn hdiff_lt)

/-- Energy autocorrelation identity $\langle u, T_t u \rangle = \|T_{t/2} u\|^2$ for $t \ge 0$. -/
lemma inner_self_eq_norm_sq {t : ℝ} (ht : 0 ≤ t) (u : H) :
    ⟪u, T.op t u⟫ = ‖T.op (t / 2) u‖ ^ 2 := by
  have ht2 : 0 ≤ t / 2 := div_nonneg ht zero_le_two
  calc ⟪u, T.op t u⟫ = ⟪u, T.op (t / 2 + t / 2) u⟫ := by rw [add_halves]
    _ = ⟪u, T.op (t / 2) (T.op (t / 2) u)⟫ := by rw [T.op_add_apply ht2 ht2]
    _ = ⟪T.op (t / 2) u, T.op (t / 2) u⟫ := by rw [← T.symm ht2]
    _ = ‖T.op (t / 2) u‖ ^ 2 := real_inner_self_eq_norm_sq _

/-- Exact midpoint-convexity identity for $t \mapsto \langle u, T_t u \rangle$:
$\langle u, T_a u \rangle + \langle u, T_b u \rangle - 2\langle u, T_{(a+b)/2} u \rangle =
\|T_{a/2} u - T_{b/2} u\|^2$. -/
lemma inner_self_midpoint_identity {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (u : H) :
    ⟪u, T.op a u⟫ + ⟪u, T.op b u⟫ - 2 * ⟪u, T.op ((a + b) / 2) u⟫ =
      ‖T.op (a / 2) u - T.op (b / 2) u‖ ^ 2 := by
  have ha2 : 0 ≤ a / 2 := div_nonneg ha zero_le_two
  have hb2 : 0 ≤ b / 2 := div_nonneg hb zero_le_two
  rw [norm_sub_sq_real, ← T.inner_self_eq_norm_sq ha, ← T.inner_self_eq_norm_sq hb,
    T.symm ha2, ← T.op_add_apply ha2 hb2, show a / 2 + b / 2 = (a + b) / 2 by ring]
  ring

/-- Continuity of $t \mapsto \langle u, T_t u \rangle$ on $[0, \infty)$. -/
lemma continuousOn_inner_self (u : H) : ContinuousOn (fun t ↦ ⟪u, T.op t u⟫) (Ici 0) :=
  continuousOn_const.inner (T.continuousOn_orbit u)

/-- Convexity of $t \mapsto \langle u, T_t u \rangle$ on $[0, \infty)$. -/
theorem convexOn_inner_self (u : H) : ConvexOn ℝ (Ici 0) (fun t ↦ ⟪u, T.op t u⟫) :=
  TauCeti.convexOn_of_midpoint (convex_Ici 0)
    (T.continuousOn_inner_self u).upperSemicontinuousOn fun a ha b hb ↦ by
      have h := T.inner_self_midpoint_identity ha hb u
      rw [midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv, ← div_eq_inv_mul]
      linarith [sq_nonneg ‖T.op (a / 2) u - T.op (b / 2) u‖]

/-- Antitonicity of $t \mapsto \langle u, T_t u \rangle$ on $[0, \infty)$. -/
theorem antitoneOn_inner_self (u : H) : AntitoneOn (fun t ↦ ⟪u, T.op t u⟫) (Ici 0) := by
  intro s hs t ht hst
  dsimp only
  rw [T.inner_self_eq_norm_sq hs, T.inner_self_eq_norm_sq ht]
  have hdiff : 0 ≤ (t - s) / 2 := div_nonneg (sub_nonneg.mpr hst) zero_le_two
  have hrew : T.op (t / 2) u = T.op ((t - s) / 2) (T.op (s / 2) u) := by
    rw [← T.op_add_apply hdiff (div_nonneg hs zero_le_two),
      show (t - s) / 2 + s / 2 = t / 2 by ring]
  rw [hrew]
  exact pow_le_pow_left₀ (norm_nonneg _) (T.norm_op_le hdiff _) 2

/-- Semigroup form difference quotient $t^{-1} \langle u, u - T_t u \rangle$. -/
@[expose] noncomputable def formQuotient (t : ℝ) (u : H) : ℝ := t⁻¹ * ⟪u, u - T.op t u⟫

/-- Definitional equation for `SymmetricContractionSemigroup.formQuotient`. -/
lemma formQuotient_def (t : ℝ) (u : H) : T.formQuotient t u = t⁻¹ * ⟪u, u - T.op t u⟫ := rfl

/-- Nonnegativity of `formQuotient` for $t > 0$. -/
lemma formQuotient_nonneg {t : ℝ} (ht : 0 < t) (u : H) : 0 ≤ T.formQuotient t u := by
  rw [formQuotient, inner_sub_right]
  have hle : ⟪u, T.op t u⟫ ≤ ⟪u, u⟫ := by
    simpa [T.op_zero_apply] using T.antitoneOn_inner_self u le_rfl ht.le ht.le
  exact mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr hle)

/-- Antitonicity of $t \mapsto t^{-1} \langle u, u - T_t u \rangle$ on $(0, \infty)$: the form
quotient increases monotonically as $t \downarrow 0$. -/
theorem antitoneOn_formQuotient (u : H) : AntitoneOn (fun t ↦ T.formQuotient t u) (Ioi 0) := by
  intro s hs t ht hst
  dsimp only
  have hs0 : (0 : ℝ) < s := hs
  have ht0 : (0 : ℝ) < t := ht
  have hconv := T.convexOn_inner_self u
  have hsl := hconv.secant_mono (a := (0 : ℝ)) (x := s) (y := t)
    (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs0.le) (mem_Ici.mpr ht0.le) hs0.ne' ht0.ne' hst
  simp only [sub_zero, T.op_zero_apply] at hsl
  have hs_eq : T.formQuotient s u = -(⟪u, T.op s u⟫ - ⟪u, u⟫) / s := by
    rw [formQuotient, inner_sub_right, div_eq_inv_mul]; ring
  have ht_eq : T.formQuotient t u = -(⟪u, T.op t u⟫ - ⟪u, u⟫) / t := by
    rw [formQuotient, inner_sub_right, div_eq_inv_mul]; ring
  rw [hs_eq, ht_eq, neg_div, neg_div]
  exact neg_le_neg hsl

/-- Parallelogram law for `formQuotient`. -/
lemma formQuotient_parallelogram (t : ℝ) (u v : H) :
    T.formQuotient t (u + v) + T.formQuotient t (u - v) =
      2 * T.formQuotient t u + 2 * T.formQuotient t v := by
  simp only [formQuotient, map_add, map_sub]
  have hadd : (u + v) - (T.op t u + T.op t v) = (u - T.op t u) + (v - T.op t v) := by abel
  have hsub : (u - v) - (T.op t u - T.op t v) = (u - T.op t u) - (v - T.op t v) := by abel
  rw [hadd, hsub]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
  ring

/-- Scalar homogeneity of `formQuotient`. -/
lemma formQuotient_smul (t : ℝ) (c : ℝ) (u : H) :
    T.formQuotient t (c • u) = c ^ 2 * T.formQuotient t u := by
  simp only [formQuotient, map_smul, ← smul_sub, inner_smul_left, inner_smul_right,
    conj_trivial]
  ring

/-- Energy domain $\mathcal{D}(\mathcal{E}_T) = \{u \in H : \sup_{t > 0} t^{-1} \langle u, u -
T_t u \rangle < \infty\}$. -/
@[expose] def formDomain : Set H := {u | BddAbove ((fun t ↦ T.formQuotient t u) '' Ioi 0)}

/-- Quadratic semigroup Dirichlet form $\mathcal{E}_T(u) = \sup_{t > 0} t^{-1} \langle u, u -
T_t u \rangle$. -/
@[expose] noncomputable def form (u : H) : ℝ := sSup ((fun t ↦ T.formQuotient t u) '' Ioi 0)

/-- Definitional equation for `SymmetricContractionSemigroup.form`. -/
lemma form_def (u : H) : T.form u = sSup ((fun t ↦ T.formQuotient t u) '' Ioi 0) := rfl

/-- Nonnegativity of `form`. -/
lemma form_nonneg (u : H) : 0 ≤ T.form u :=
  Real.sSup_nonneg fun _ ⟨_, ht, hEq⟩ ↦ hEq ▸ T.formQuotient_nonneg ht u

/-- For $u \in \mathcal{D}(\mathcal{E}_T)$ and $t > 0$, `formQuotient t u ≤ form u`. -/
lemma formQuotient_le_form {u : H} (hu : u ∈ T.formDomain) {t : ℝ} (ht : 0 < t) :
    T.formQuotient t u ≤ T.form u :=
  le_csSup hu ⟨t, ht, rfl⟩

/-- Monotone convergence $t^{-1}\langle u, u - T_t u\rangle \to \mathcal{E}_T(u)$ as $t \downarrow
0$ on the form domain. -/
theorem tendsto_formQuotient {u : H} (hu : u ∈ T.formDomain) :
    Tendsto (fun t ↦ T.formQuotient t u) (nhdsWithin 0 (Ioi 0)) (nhds (T.form u)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hne : ((fun t ↦ T.formQuotient t u) '' Ioi 0).Nonempty := ⟨_, ⟨1, zero_lt_one, rfl⟩⟩
  obtain ⟨y, ⟨t₀, ht₀, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (T.form u) hε)
  refine ⟨t₀, ht₀, fun t ht hdist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos ht] at hdist
  have hle : T.formQuotient t u ≤ T.form u := T.formQuotient_le_form hu ht
  have hge : T.formQuotient t₀ u ≤ T.formQuotient t u :=
    T.antitoneOn_formQuotient u ht ht₀ hdist.le
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)]
  linarith

/-- If the form difference quotient converges as $t \downarrow 0$ to $L$, then $u$ lies in the
form domain and $\mathcal{E}_T(u) = L$. -/
theorem mem_formDomain_and_form_eq_of_tendsto {u : H} {L : ℝ}
    (hlim : Tendsto (fun t ↦ T.formQuotient t u) (nhdsWithin 0 (Ioi 0)) (nhds L)) :
    u ∈ T.formDomain ∧ T.form u = L := by
  have hle : ∀ t > 0, T.formQuotient t u ≤ L := by
    intro t ht
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT ht] with s hs
    exact T.antitoneOn_formQuotient u hs.1 ht hs.2.le
  have hbdd : u ∈ T.formDomain := ⟨L, fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ hle t ht⟩
  exact ⟨hbdd, tendsto_nhds_unique (T.tendsto_formQuotient hbdd) hlim⟩

/-- Lower semicontinuity of `form` in $H$: if $u_n \to u$ in $H$ and $\mathcal{E}_T(u_n) \le M$
with $u_n \in \mathcal{D}(\mathcal{E}_T)$, then $u \in \mathcal{D}(\mathcal{E}_T)$ and
$\mathcal{E}_T(u) \le M$. -/
theorem form_le_of_tendsto {u : H} {u_seq : ℕ → H} {M : ℝ}
    (hlim : Tendsto u_seq atTop (nhds u))
    (hdom : ∀ n, u_seq n ∈ T.formDomain) (hle : ∀ n, T.form (u_seq n) ≤ M) :
    u ∈ T.formDomain ∧ T.form u ≤ M := by
  have hq : ∀ t > 0, T.formQuotient t u ≤ M := by
    intro t ht
    have hcont : Tendsto (fun n ↦ T.formQuotient t (u_seq n)) atTop (nhds (T.formQuotient t u)) :=
      ((hlim.inner (hlim.sub (((T.op t).continuous.tendsto u).comp hlim))).const_mul t⁻¹)
    exact le_of_tendsto hcont (Eventually.of_forall fun n ↦
      (T.formQuotient_le_form (hdom n) ht).trans (hle n))
  have hbdd : u ∈ T.formDomain := ⟨M, fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ hq t ht⟩
  exact ⟨hbdd, csSup_le ⟨_, ⟨1, zero_lt_one, rfl⟩⟩ fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ hq t ht⟩

/-- Closure of `formDomain` under addition. -/
lemma add_mem_formDomain {u v : H} (hu : u ∈ T.formDomain) (hv : v ∈ T.formDomain) :
    u + v ∈ T.formDomain := by
  refine ⟨2 * T.form u + 2 * T.form v, fun _ ⟨t, ht, hEq⟩ ↦ ?_⟩
  rw [← hEq]
  have hpar := T.formQuotient_parallelogram t u v
  have hnn := T.formQuotient_nonneg ht (u - v)
  linarith [T.formQuotient_le_form hu ht, T.formQuotient_le_form hv ht]

/-- Closure of `formDomain` under scalar multiplication. -/
lemma smul_mem_formDomain {u : H} (hu : u ∈ T.formDomain) (c : ℝ) : c • u ∈ T.formDomain := by
  refine ⟨c ^ 2 * T.form u, fun _ ⟨t, ht, hEq⟩ ↦ ?_⟩
  rw [← hEq]
  dsimp only
  rw [T.formQuotient_smul]
  exact mul_le_mul_of_nonneg_left (T.formQuotient_le_form hu ht) (sq_nonneg c)

/-- Closure of `formDomain` under negation. -/
lemma neg_mem_formDomain {u : H} (hu : u ∈ T.formDomain) : -u ∈ T.formDomain := by
  simpa using T.smul_mem_formDomain hu (-1)

/-- Closure of `formDomain` under subtraction. -/
lemma sub_mem_formDomain {u v : H} (hu : u ∈ T.formDomain) (hv : v ∈ T.formDomain) :
    u - v ∈ T.formDomain := by
  rw [sub_eq_add_neg]; exact T.add_mem_formDomain hu (T.neg_mem_formDomain hv)

/-- Polarized bilinear Dirichlet form $\mathcal{E}_T(u, v) = \frac{1}{4}(\mathcal{E}_T(u + v) -
\mathcal{E}_T(u - v))$. -/
@[expose] noncomputable def bilinearForm (u v : H) : ℝ :=
  (1 / 4 : ℝ) * (T.form (u + v) - T.form (u - v))

/-- Definitional equation for `SymmetricContractionSemigroup.bilinearForm`. -/
lemma bilinearForm_def (u v : H) :
    T.bilinearForm u v = (1 / 4 : ℝ) * (T.form (u + v) - T.form (u - v)) := rfl

/-- Polarized convergence $t^{-1} \langle u, v - T_t v \rangle \to \mathcal{E}_T(u, v)$ as
$t \downarrow 0$ for $u, v \in \mathcal{D}(\mathcal{E}_T)$. -/
theorem tendsto_bilinearFormQuotient {u v : H} (hu : u ∈ T.formDomain) (hv : v ∈ T.formDomain) :
    Tendsto (fun t ↦ t⁻¹ * ⟪u, v - T.op t v⟫) (nhdsWithin 0 (Ioi 0))
      (nhds (T.bilinearForm u v)) := by
  have hpt : ∀ t > 0, t⁻¹ * ⟪u, v - T.op t v⟫ =
      (1 / 4 : ℝ) * (T.formQuotient t (u + v) - T.formQuotient t (u - v)) := by
    intro t ht
    simp only [formQuotient, map_add, map_sub]
    have hadd : (u + v) - (T.op t u + T.op t v) = (u - T.op t u) + (v - T.op t v) := by abel
    have hsub : (u - v) - (T.op t u - T.op t v) = (u - T.op t u) - (v - T.op t v) := by abel
    have hsym' : ⟪v, T.op t u⟫ = ⟪u, T.op t v⟫ := by
      rw [← T.symm ht.le, real_inner_comm]
    rw [hadd, hsub]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
    rw [real_inner_comm v u, hsym']
    ring
  have hlim := ((T.tendsto_formQuotient (T.add_mem_formDomain hu hv)).sub
    (T.tendsto_formQuotient (T.sub_mem_formDomain hu hv))).const_mul (1 / 4 : ℝ)
  exact hlim.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (hpt t ht).symm)

private lemma tendsto_right_scale_slope {f : ℝ → ℝ} {L x c : ℝ} (hc : 0 < c)
    (hf : HasDerivWithinAt f L (Ioi x) x) :
    Tendsto (fun h : ℝ ↦ (f (x + c * h) - f x) / (c * h)) (nhdsWithin 0 (Ioi 0)) (nhds L) := by
  have h1 := hasDerivWithinAt_iff_tendsto_slope.mp hf
  have hmap : Tendsto (fun h : ℝ ↦ x + c * h) (nhdsWithin 0 (Ioi 0))
      (nhdsWithin x (Ioi x \ {x})) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun h : ℝ ↦ x + c * h) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      have hh0 : 0 < h := hh
      have hgt : x < x + c * h := by nlinarith
      exact ⟨hgt, ne_of_gt hgt⟩
  refine (h1.comp hmap).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h _
  simp only [Function.comp_apply, slope_def_field, add_sub_cancel_left]

private lemma tendsto_left_scale_slope {f : ℝ → ℝ} {L x c : ℝ} (hc : 0 < c)
    (hf : HasDerivWithinAt f L (Iio x) x) :
    Tendsto (fun h : ℝ ↦ (f x - f (x - c * h)) / (c * h)) (nhdsWithin 0 (Ioi 0)) (nhds L) := by
  have h1 := hasDerivWithinAt_iff_tendsto_slope.mp hf
  have hmap : Tendsto (fun h : ℝ ↦ x - c * h) (nhdsWithin 0 (Ioi 0))
      (nhdsWithin x (Iio x \ {x})) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun h : ℝ ↦ x - c * h) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      have hh0 : 0 < h := hh
      have hlt : x - c * h < x := by nlinarith
      exact ⟨hlt, ne_of_lt hlt⟩
  refine (h1.comp hmap).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  simp only [Function.comp_apply, slope_def_field, sub_sub_cancel_left]
  rw [div_neg, ← neg_div, neg_sub]

/-- Spectral-free two-sided differentiability of $r \mapsto \langle u, T_r u \rangle$ at every
positive time $2 s > 0$: $T_s u \in \mathcal{D}(\mathcal{E}_T)$ and
$\frac{d}{dr}\big|_{r = 2 s} \langle u, T_r u \rangle = -\mathcal{E}_T(T_s u)$. -/
theorem hasDerivAt_inner_self (u : H) {s : ℝ} (hs : 0 < s) :
    T.op s u ∈ T.formDomain ∧
      HasDerivAt (fun r ↦ ⟪u, T.op r u⟫) (-T.form (T.op s u)) (2 * s) := by
  let ψ : ℝ → ℝ := fun r ↦ ⟪u, T.op r u⟫
  have hconv : ConvexOn ℝ (Ici 0) ψ := T.convexOn_inner_self u
  have h2s_int : 2 * s ∈ interior (Ici (0 : ℝ)) := by
    rw [interior_Ici]; exact mul_pos two_pos hs
  have hs_int : s ∈ interior (Ici (0 : ℝ)) := by
    rw [interior_Ici]; exact hs
  let R2 := derivWithin ψ (Ioi (2 * s)) (2 * s)
  let L2 := derivWithin ψ (Iio (2 * s)) (2 * s)
  let R1 := derivWithin ψ (Ioi s) s
  have hR2 : HasDerivWithinAt ψ R2 (Ioi (2 * s)) (2 * s) :=
    hconv.hasDerivWithinAt_rightDeriv_of_mem_interior h2s_int
  have hL2 : HasDerivWithinAt ψ L2 (Iio (2 * s)) (2 * s) :=
    hconv.hasDerivWithinAt_leftDeriv_of_mem_interior h2s_int
  have hR1 : HasDerivWithinAt ψ R1 (Ioi s) s :=
    hconv.hasDerivWithinAt_rightDeriv_of_mem_interior hs_int
  have hL2_le_R2 : L2 ≤ R2 := hconv.leftDeriv_le_rightDeriv_of_mem_interior h2s_int
  have hR2_le_L2 : R2 ≤ L2 := by
    have hdiff_le : ∀ h ∈ Ioo (0 : ℝ) (s / 2),
        (ψ (2 * s + 2 * h) - ψ (2 * s)) / (2 * h) - (ψ (2 * s) - ψ (2 * s - 2 * h)) / (2 * h) ≤
          2 * ((ψ (s + 4 * h) - ψ s) / (4 * h)) - 2 * ((ψ (s + 2 * h) - ψ s) / (2 * h)) := by
      intro h hh
      have hh0 : 0 < h := hh.1
      have hsm : 0 ≤ s / 2 - h := by linarith [hh.2]
      have hs2 : 0 ≤ s / 2 := div_nonneg hs.le zero_le_two
      have h2h : 0 ≤ 2 * h := by linarith
      have hlhs : ψ (2 * s + 2 * h) - 2 * ψ (2 * s) + ψ (2 * s - 2 * h) =
          ‖T.op (s / 2 - h) (T.op (2 * h) (T.op (s / 2) u) - T.op (s / 2) u)‖ ^ 2 := by
        have hmid := T.inner_self_midpoint_identity
          (a := 2 * s + 2 * h) (b := 2 * s - 2 * h) (by linarith) (by linarith) u
        rw [show (2 * s + 2 * h + (2 * s - 2 * h)) / 2 = 2 * s by ring] at hmid
        have hvec : T.op ((2 * s + 2 * h) / 2) u - T.op ((2 * s - 2 * h) / 2) u =
            T.op (s / 2 - h) (T.op (2 * h) (T.op (s / 2) u) - T.op (s / 2) u) := by
          rw [map_sub, ← T.op_add_apply hsm h2h, ← T.op_add_apply (by linarith) hs2,
            ← T.op_add_apply hsm hs2,
            show s / 2 - h + 2 * h + s / 2 = (2 * s + 2 * h) / 2 by ring,
            show s / 2 - h + s / 2 = (2 * s - 2 * h) / 2 by ring]
        rw [hvec] at hmid; dsimp only [ψ]; linarith
      have hrhs : ψ (s + 4 * h) - 2 * ψ (s + 2 * h) + ψ s =
          ‖T.op (2 * h) (T.op (s / 2) u) - T.op (s / 2) u‖ ^ 2 := by
        have hmid := T.inner_self_midpoint_identity
          (a := s + 4 * h) (b := s) (by linarith) hs.le u
        rw [show (s + 4 * h + s) / 2 = s + 2 * h by ring] at hmid
        have hvec : T.op ((s + 4 * h) / 2) u = T.op (2 * h) (T.op (s / 2) u) := by
          rw [← T.op_add_apply h2h hs2, show 2 * h + s / 2 = (s + 4 * h) / 2 by ring]
        rw [hvec] at hmid; dsimp only [ψ]; linarith
      have hcontr : ψ (2 * s + 2 * h) - 2 * ψ (2 * s) + ψ (2 * s - 2 * h) ≤
          ψ (s + 4 * h) - 2 * ψ (s + 2 * h) + ψ s := by
        rw [hlhs, hrhs]
        exact pow_le_pow_left₀ (norm_nonneg _) (T.norm_op_le hsm _) 2
      have hdiv := div_le_div_of_nonneg_right hcontr (by positivity : (0 : ℝ) ≤ 2 * h)
      have hne : h ≠ 0 := hh0.ne'
      calc (ψ (2 * s + 2 * h) - ψ (2 * s)) / (2 * h) - (ψ (2 * s) - ψ (2 * s - 2 * h)) / (2 * h)
          = (ψ (2 * s + 2 * h) - 2 * ψ (2 * s) + ψ (2 * s - 2 * h)) / (2 * h) := by
            field_simp [hne]; ring
        _ ≤ (ψ (s + 4 * h) - 2 * ψ (s + 2 * h) + ψ s) / (2 * h) := hdiv
        _ = 2 * ((ψ (s + 4 * h) - ψ s) / (4 * h)) - 2 * ((ψ (s + 2 * h) - ψ s) / (2 * h)) := by
            field_simp [hne]; ring
    have ht_R2 := tendsto_right_scale_slope two_pos hR2
    have ht_L2 := tendsto_left_scale_slope two_pos hL2
    have ht_R1_4 := tendsto_right_scale_slope (by norm_num : (0 : ℝ) < 4) hR1
    have ht_R1_2 := tendsto_right_scale_slope two_pos hR1
    have hlim_le := le_of_tendsto_of_tendsto (ht_R2.sub ht_L2)
      ((ht_R1_4.const_mul 2).sub (ht_R1_2.const_mul 2))
      (by filter_upwards [Ioo_mem_nhdsGT (half_pos hs)] with h hh; exact hdiff_le h hh)
    linarith
  have hRL : R2 = L2 := le_antisymm hR2_le_L2 hL2_le_R2
  have hderiv : HasDerivAt ψ R2 (2 * s) := by
    have hcomb := (hRL ▸ hL2).union hR2
    have huni : Iio (2 * s) ∪ Ioi (2 * s) = Set.univ \ {2 * s} := by
      ext r
      simp only [mem_union, mem_Iio, mem_Ioi, Set.mem_sdiff, mem_univ, mem_singleton_iff, true_and]
      exact ne_iff_lt_or_gt.symm
    rw [huni] at hcomb
    exact hasDerivWithinAt_univ.mp (hasDerivWithinAt_sdiff_singleton.mp hcomb)
  have hquot_lim : Tendsto (fun t ↦ T.formQuotient t (T.op s u))
      (nhdsWithin 0 (Ioi 0)) (nhds (-R2)) := by
    have h1 := (tendsto_right_scale_slope zero_lt_one hR2).neg
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    simp only [one_mul, formQuotient, inner_sub_right, ψ]
    have h1eq : ⟪T.op s u, T.op s u⟫ = ⟪u, T.op (2 * s) u⟫ := by
      rw [T.symm hs.le, ← T.op_add_apply hs.le hs.le, two_mul]
    have h2eq : ⟪T.op s u, T.op t (T.op s u)⟫ = ⟪u, T.op (2 * s + t) u⟫ := by
      rw [T.symm hs.le, ← T.op_add_apply ht0.le hs.le,
        ← T.op_add_apply hs.le (add_nonneg ht0.le hs.le),
        show s + (t + s) = 2 * s + t by ring]
    rw [h1eq, h2eq, div_eq_inv_mul]; ring
  obtain ⟨hdom, hform_eq⟩ := T.mem_formDomain_and_form_eq_of_tendsto hquot_lim
  exact ⟨hdom, by rw [hform_eq, neg_neg]; exact hderiv⟩

/-- Polarized two-sided differentiability: for any $u \in H$, any
$v \in \mathcal{D}(\mathcal{E}_T)$, and any $s > 0$,
$\frac{d}{dr}\big|_{r = s} \langle v, T_r u \rangle = -\mathcal{E}_T(v, T_s u)$. -/
theorem hasDerivAt_inner (u : H) {v : H} (hv : v ∈ T.formDomain) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r ↦ ⟪v, T.op r u⟫) (-T.bilinearForm v (T.op s u)) s := by
  have hs2 : 0 < s / 2 := half_pos hs
  have hplus := (T.hasDerivAt_inner_self (v + u) hs2).2
  have hminus := (T.hasDerivAt_inner_self (v - u) hs2).2
  rw [mul_div_cancel₀ s two_ne_zero] at hplus hminus
  have hcomb := (hplus.sub hminus).const_mul (1 / 4 : ℝ)
  have heq : (fun r ↦ ⟪v, T.op r u⟫) =ᶠ[nhds s]
      (fun r ↦ (1 / 4 : ℝ) * (⟪v + u, T.op r (v + u)⟫ - ⟪v - u, T.op r (v - u)⟫)) := by
    filter_upwards [Ioi_mem_nhds hs] with r hr
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
    have hsym : ⟪u, T.op r v⟫ = ⟪v, T.op r u⟫ := by
      rw [← T.symm hr.le, real_inner_comm]
    rw [hsym]; ring
  obtain ⟨D, hD⟩ : ∃ D, HasDerivAt (fun r ↦ ⟪v, T.op r u⟫) D s :=
    ⟨_, hcomb.congr_of_eventuallyEq heq⟩
  have hD_lim : Tendsto (fun t : ℝ ↦ (⟪v, T.op (s + t) u⟫ - ⟪v, T.op s u⟫) / t)
      (nhdsWithin 0 (Ioi 0)) (nhds D) := by
    simpa only [one_mul] using
      tendsto_right_scale_slope zero_lt_one (hD.hasDerivWithinAt (s := Ioi s))
  have hform_lim : Tendsto (fun t : ℝ ↦ (⟪v, T.op (s + t) u⟫ - ⟪v, T.op s u⟫) / t)
      (nhdsWithin 0 (Ioi 0)) (nhds (-T.bilinearForm v (T.op s u))) := by
    have hTs_dom : T.op s u ∈ T.formDomain := (T.hasDerivAt_inner_self u hs).1
    refine (T.tendsto_bilinearFormQuotient hv hTs_dom).neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    rw [add_comm s t, T.op_add_apply ht0.le hs.le, inner_sub_right, div_eq_inv_mul]; ring
  rw [← tendsto_nhds_unique hD_lim hform_lim]
  exact hD

end SymmetricContractionSemigroup

end SymmetricContractionSemigroup

/-! ### 3. One-Sided Left-Dini Differential Comparison Inequalities -/

section DiniComparisons

/-- Auxiliary left difference-quotient convergence from `HasDerivAt`. -/
lemma tendsto_left_slope_of_hasDerivAt {g : ℝ → ℝ} {L t : ℝ} (hg : HasDerivAt g L t) :
    Tendsto (fun h : ℝ ↦ (g t - g (t - h)) / h) (nhdsWithin 0 (Ioi 0)) (nhds L) := by
  have h1 := hasDerivWithinAt_iff_tendsto_slope.mp (hg.hasDerivWithinAt (s := Iio t))
  have hmap : Tendsto (fun h : ℝ ↦ t - h) (nhdsWithin 0 (Ioi 0))
      (nhdsWithin t (Iio t \ {t})) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun h : ℝ ↦ t - h) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      have hh0 : 0 < h := hh
      have hlt : t - h < t := by linarith
      exact ⟨hlt, ne_of_lt hlt⟩
  refine (h1.comp hmap).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  simp only [Function.comp_apply, slope_def_field]
  have hne : h ≠ 0 := hh.ne'
  field_simp [hne]; ring

/-- Master one-sided left-Dini comparison principle: if $\varphi$ is continuous on $[a, b]$,
$\varphi(a) \le c$, and at every $t \in (a, b]$ with $c < \varphi(t)$ there is a backward step
$h \in (0, t - a]$ with $\varphi(t) < \varphi(t - h)$, then $\varphi(b) \le c$. -/
theorem le_of_continuousOn_of_left_slope_lt {a b c : ℝ} {φ : ℝ → ℝ} (hab : a ≤ b)
    (hfa : φ a ≤ c) (hcont : ContinuousOn φ (Icc a b))
    (hslope : ∀ t ∈ Ioc a b, c < φ t → ∃ h ∈ Ioc 0 (t - a), φ t < φ (t - h)) :
    φ b ≤ c := by
  by_contra hlt
  push Not at hlt
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hcont
  have hmax_b : φ b ≤ φ t₀ := ht₀_max ⟨hab, le_rfl⟩
  have hlt₀ : c < φ t₀ := hlt.trans_le hmax_b
  have hta : t₀ ≠ a := fun heq ↦ by rw [heq] at hlt₀; linarith
  have ht₀_Ioc : t₀ ∈ Ioc a b := ⟨lt_of_le_of_ne ht₀_mem.1 hta.symm, ht₀_mem.2⟩
  obtain ⟨h, hh, hgt⟩ := hslope t₀ ht₀_Ioc hlt₀
  have hmem : t₀ - h ∈ Icc a b := ⟨by linarith [hh.2], by linarith [hh.1, ht₀_mem.2]⟩
  have hle : φ (t₀ - h) ≤ φ t₀ := ht₀_max hmem
  linarith

/-- Left-Dini Grönwall inequality: if $f$ is continuous on $[a, b]$ and satisfies
$\limsup_{h \downarrow 0} h^{-1}(f(t) - f(t - h)) \le C f(t)$ at every $t \in (a, b]$,
then $f(b) \le e^{C (b - a)} f(a)$. -/
theorem dini_gronwall_le {a b C : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b))
    (hdini : ∀ t ∈ Ioc a b, ∀ ε > 0,
      ∀ᶠ h in nhdsWithin 0 (Ioi 0), (f t - f (t - h)) / h < C * f t + ε) :
    f b ≤ Real.exp (C * (b - a)) * f a := by
  have hstep : ∀ δ > 0, Real.exp (-C * (b - a)) * f b - δ * (b - a) ≤ f a := by
    intro δ hδ
    let e : ℝ → ℝ := fun r ↦ Real.exp (-C * (r - a))
    let φ : ℝ → ℝ := fun t ↦ e t * f t - δ * (t - a)
    have hφ_cont : ContinuousOn φ (Icc a b) :=
      ((Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.mul
        hcont).sub (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
    have hφ_le : φ b ≤ φ a := by
      refine le_of_continuousOn_of_left_slope_lt hab le_rfl hφ_cont fun t ht _ ↦ ?_
      have he_pos : 0 < e t := Real.exp_pos _
      have he_deriv : HasDerivAt e (-C * e t) t := by
        have h1 : HasDerivAt (fun r : ℝ ↦ -C * (r - a)) (-C) t := by
          simpa using ((hasDerivAt_id t).sub_const a).const_mul (-C)
        simpa [e, mul_comm] using h1.exp
      have he_slope := tendsto_left_slope_of_hasDerivAt he_deriv
      have hf_left : Tendsto (fun h : ℝ ↦ f (t - h)) (nhdsWithin 0 (Ioi 0)) (nhds (f t)) := by
        have hmap : Tendsto (fun h : ℝ ↦ t - h) (nhdsWithin 0 (Ioi 0))
            (nhdsWithin t (Icc a b)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have hcont_sub : Continuous (fun h : ℝ ↦ t - h) := by fun_prop
            simpa using (hcont_sub.tendsto 0).mono_left nhdsWithin_le_nhds
          · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht.1)] with h hh
            exact ⟨by linarith [hh.2], by linarith [hh.1, ht.2]⟩
        exact (hcont t ⟨ht.1.le, ht.2⟩).tendsto.comp hmap
      have hev1 : ∀ᶠ h in nhdsWithin 0 (Ioi 0),
          ((e t - e (t - h)) / h) * f (t - h) < -C * e t * f t + δ / 2 :=
        (he_slope.mul hf_left).eventually (gt_mem_nhds (by linarith))
      have hev2 := hdini t ht (δ / (2 * e t)) (by positivity)
      have hev3 : ∀ᶠ h in nhdsWithin 0 (Ioi 0), h ∈ Ioc 0 (t - a) :=
        Ioc_mem_nhdsGT (sub_pos.mpr ht.1)
      have hev : ∀ᶠ h in nhdsWithin 0 (Ioi 0),
          h ∈ Ioc 0 (t - a) ∧ φ t < φ (t - h) := by
        filter_upwards [hev1, hev2, hev3] with h h1 h2 h3
        refine ⟨h3, ?_⟩
        have hh_pos : 0 < h := h3.1
        have hmul : e t * ((f t - f (t - h)) / h) < e t * (C * f t + δ / (2 * e t)) :=
          mul_lt_mul_of_pos_left h2 he_pos
        have hrhs : e t * (C * f t + δ / (2 * e t)) = C * e t * f t + δ / 2 := by
          field_simp [he_pos.ne']
        have hsum : e t * ((f t - f (t - h)) / h) + ((e t - e (t - h)) / h) * f (t - h) < δ := by
          linarith
        have hident : (φ t - φ (t - h)) / h =
            e t * ((f t - f (t - h)) / h) + ((e t - e (t - h)) / h) * f (t - h) - δ := by
          dsimp only [φ]; field_simp [hh_pos.ne']; ring
        have hneg : (φ t - φ (t - h)) / h < 0 := by linarith
        have := mul_neg_of_neg_of_pos hneg hh_pos
        rw [div_mul_cancel₀ _ hh_pos.ne'] at this
        linarith
      exact hev.exists
    simpa [φ, e] using hφ_le
  have hmain : Real.exp (-C * (b - a)) * f b ≤ f a := by
    by_contra hlt; push Not at hlt
    rcases eq_or_lt_of_le hab with rfl | hab_lt
    · simp at hlt
    · let δ := (Real.exp (-C * (b - a)) * f b - f a) / (2 * (b - a))
      have hδ : 0 < δ := div_pos (sub_pos.mpr hlt) (by linarith)
      have hle := hstep δ hδ
      have hba : b - a ≠ 0 := (sub_pos.mpr hab_lt).ne'
      have hmul : δ * (b - a) = (Real.exp (-C * (b - a)) * f b - f a) / 2 := by
        dsimp only [δ]; field_simp [hba]
      linarith
  have hpos : 0 < Real.exp (C * (b - a)) := Real.exp_pos _
  have := mul_le_mul_of_nonneg_left hmain hpos.le
  rwa [← mul_assoc, ← Real.exp_add, show C * (b - a) + -C * (b - a) = 0 by ring,
    Real.exp_zero, one_mul] at this

/-- Left-Dini antitonicity: if $f$ is continuous on $[a, b]$ and has nonpositive upper left Dini
derivative at every $t \in (a, b]$, then $f(b) \le f(a)$. -/
theorem dini_antitone_le {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b))
    (hdini : ∀ t ∈ Ioc a b, ∀ ε > 0,
      ∀ᶠ h in nhdsWithin 0 (Ioi 0), (f t - f (t - h)) / h < ε) :
    f b ≤ f a := by
  simpa using dini_gronwall_le (C := 0) hab hcont (by simpa using hdini)

/-- Left-Dini single-regime ultracontractive power decay: if $f \ge 0$ is continuous on $[a, b]$
($a < b$) and satisfies $\limsup_{h \downarrow 0} h^{-1}(f(t) - f(t - h)) \le -A f(t)^{1 + \theta}$
($A > 0$, $\theta > 0$) whenever $f(t) > 0$, then $f(b) \le (A \theta (b - a))^{-1/\theta}$. -/
theorem dini_power_decay_le {a b A θ : ℝ} {f : ℝ → ℝ} (hab : a < b) (hA : 0 < A) (hθ : 0 < θ)
    (hcont : ContinuousOn f (Icc a b))
    (hdini : ∀ t ∈ Ioc a b, 0 < f t → ∀ ε > 0,
      ∀ᶠ h in nhdsWithin 0 (Ioi 0), (f t - f (t - h)) / h < -A * (f t) ^ (1 + θ) + ε) :
    f b ≤ (A * θ * (b - a)) ^ (-1 / θ) := by
  have hstep : ∀ A' ∈ Ioo (0 : ℝ) A, f b ≤ (A' * θ * (b - a)) ^ (-1 / θ) := by
    intro A' hA'
    have hA'0 : 0 < A' := hA'.1
    have hA'lt : A' < A := hA'.2
    let δ : ℝ := (max (f a) 0 + 1) ^ (-θ)
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
    let y : ℝ → ℝ := fun t ↦ (A' * θ * (t - a) + δ) ^ (-1 / θ)
    have hbase_pos : ∀ t ∈ Icc a b, 0 < A' * θ * (t - a) + δ := fun t ht ↦ by
      have : 0 ≤ A' * θ * (t - a) := mul_nonneg (mul_nonneg hA'0.le hθ.le) (sub_nonneg.mpr ht.1)
      linarith
    have hy_pos : ∀ t ∈ Icc a b, 0 < y t := fun t ht ↦ Real.rpow_pos_of_pos (hbase_pos t ht) _
    have hfa_lt_ya : f a < y a := by
      have hya : y a = max (f a) 0 + 1 := by
        dsimp only [y, δ]
        rw [sub_self, mul_zero, zero_add, ← Real.rpow_mul (by positivity)]
        have hexp : -θ * (-1 / θ) = 1 := by field_simp [hθ.ne']
        rw [hexp, Real.rpow_one]
      rw [hya]; linarith [le_max_left (f a) 0]
    have hy_cont : ContinuousOn y (Icc a b) := by
      refine ContinuousOn.rpow_const ?_ fun t ht ↦ Or.inl (hbase_pos t ht).ne'
      fun_prop
    let φ : ℝ → ℝ := fun t ↦ f t - y t
    have hφ_cont : ContinuousOn φ (Icc a b) := hcont.sub hy_cont
    have hφ_le : φ b ≤ 0 := by
      refine le_of_continuousOn_of_left_slope_lt hab.le (by dsimp only [φ]; linarith) hφ_cont
        fun t ht hgt ↦ ?_
      have ht_Icc : t ∈ Icc a b := ⟨ht.1.le, ht.2⟩
      have hft_gt_yt : y t < f t := by dsimp only [φ] at hgt; linarith
      have hft_pos : 0 < f t := (hy_pos t ht_Icc).trans hft_gt_yt
      have hy_deriv : HasDerivAt y (-A' * (y t) ^ (1 + θ)) t := by
        have hlin : HasDerivAt (fun r : ℝ ↦ A' * θ * (r - a) + δ) (A' * θ) t := by
          simpa using (((hasDerivAt_id t).sub_const a).const_mul (A' * θ)).add_const δ
        have hrpow := hlin.rpow_const (p := -1 / θ) (Or.inl (hbase_pos t ht_Icc).ne')
        convert hrpow using 1
        have hpow_eq : (y t) ^ (1 + θ) = (A' * θ * (t - a) + δ) ^ (-1 / θ - 1) := by
          dsimp only [y]
          rw [← Real.rpow_mul (hbase_pos t ht_Icc).le]
          congr 1; field_simp [hθ.ne']; ring
        rw [hpow_eq]; field_simp [hθ.ne']
      have hy_slope := tendsto_left_slope_of_hasDerivAt hy_deriv
      have hpow_le : (y t) ^ (1 + θ) ≤ (f t) ^ (1 + θ) :=
        Real.rpow_le_rpow (hy_pos t ht_Icc).le hft_gt_yt.le (by linarith)
      have hgap : 0 < (-A' * (y t) ^ (1 + θ)) - (-A * (f t) ^ (1 + θ)) := by
        have h1 : A' * (y t) ^ (1 + θ) < A * (y t) ^ (1 + θ) :=
          mul_lt_mul_of_pos_right hA'lt (Real.rpow_pos_of_pos (hy_pos t ht_Icc) _)
        have h2 : A * (y t) ^ (1 + θ) ≤ A * (f t) ^ (1 + θ) :=
          mul_le_mul_of_nonneg_left hpow_le hA.le
        linarith
      let ε := ((-A' * (y t) ^ (1 + θ)) - (-A * (f t) ^ (1 + θ))) / 3
      have hε : 0 < ε := by positivity
      have hev1 := hdini t ht hft_pos ε hε
      have hev2 : ∀ᶠ h in nhdsWithin 0 (Ioi 0),
          -A' * (y t) ^ (1 + θ) - ε < (y t - y (t - h)) / h :=
        hy_slope.eventually (lt_mem_nhds (by linarith))
      have hev3 : ∀ᶠ h in nhdsWithin 0 (Ioi 0), h ∈ Ioc 0 (t - a) :=
        Ioc_mem_nhdsGT (sub_pos.mpr ht.1)
      have hev : ∀ᶠ h in nhdsWithin 0 (Ioi 0), h ∈ Ioc 0 (t - a) ∧ φ t < φ (t - h) := by
        filter_upwards [hev1, hev2, hev3] with h h1 h2 h3
        refine ⟨h3, ?_⟩
        have hlt_q : (f t - f (t - h)) / h < (y t - y (t - h)) / h := by
          have : -A * (f t) ^ (1 + θ) + ε < -A' * (y t) ^ (1 + θ) - ε := by
            dsimp only [ε]; linarith
          linarith
        have hlt_m := mul_lt_mul_of_pos_right hlt_q h3.1
        rw [div_mul_cancel₀ _ h3.1.ne', div_mul_cancel₀ _ h3.1.ne'] at hlt_m
        dsimp only [φ]; linarith
      exact hev.exists
    have hfb_le_yb : f b ≤ y b := by dsimp only [φ] at hφ_le; linarith
    refine hfb_le_yb.trans ?_
    exact Real.rpow_le_rpow_of_nonpos (mul_pos (mul_pos hA'0 hθ) (sub_pos.mpr hab))
      (le_add_of_nonneg_right hδ_pos.le) (div_nonpos_of_nonpos_of_nonneg (by norm_num) hθ.le)
  have hlim : Tendsto (fun A' : ℝ ↦ (A' * θ * (b - a)) ^ (-1 / θ))
      (nhdsWithin A (Iio A)) (nhds ((A * θ * (b - a)) ^ (-1 / θ))) := by
    have hcontA : ContinuousAt (fun A' : ℝ ↦ (A' * θ * (b - a)) ^ (-1 / θ)) A := by
      refine ContinuousAt.rpow_const (by fun_prop) (Or.inl ?_)
      exact (mul_pos (mul_pos hA hθ) (sub_pos.mpr hab)).ne'
    exact hcontA.tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (by
    filter_upwards [Ioo_mem_nhdsLT hA] with A' hA'; exact hstep A' hA')

/-- Left-Dini two-regime ultracontractive power decay: if $f$ is continuous on $[a, b]$ ($a < b$)
and satisfies $\limsup_{h \downarrow 0} h^{-1}(f(t) - f(t - h)) \le
-A \min(f(t)^{1 + \theta_1}, f(t)^{1 + \theta_2})$ ($A > 0$, $0 < \theta_1 \le \theta_2$) whenever
$f(t) > 0$, and $\limsup \le 0$ everywhere on $(a, b]$, then
$f(b) \le \max((A \theta_1 (b - a) / 2)^{-1/\theta_1}, (A \theta_2 (b - a) / 2)^{-1/\theta_2})$. -/
theorem dini_twoRegime_power_decay_le {a b A θ₁ θ₂ : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hA : 0 < A) (hθ₁ : 0 < θ₁) (hθ₁₂ : θ₁ ≤ θ₂)
    (hcont : ContinuousOn f (Icc a b))
    (hdini_nonpos : ∀ t ∈ Ioc a b, ∀ ε > 0,
      ∀ᶠ h in nhdsWithin 0 (Ioi 0), (f t - f (t - h)) / h < ε)
    (hdini : ∀ t ∈ Ioc a b, 0 < f t → ∀ ε > 0,
      ∀ᶠ h in nhdsWithin 0 (Ioi 0),
        (f t - f (t - h)) / h < -A * min ((f t) ^ (1 + θ₁)) ((f t) ^ (1 + θ₂)) + ε) :
    f b ≤ max ((A * θ₁ * ((b - a) / 2)) ^ (-1 / θ₁)) ((A * θ₂ * ((b - a) / 2)) ^ (-1 / θ₂)) := by
  have hθ₂ : 0 < θ₂ := hθ₁.trans_le hθ₁₂
  let m := (a + b) / 2
  have ham : a < m := by dsimp only [m]; linarith
  have hmb : m < b := by dsimp only [m]; linarith
  have hanti : ∀ {u v : ℝ}, a ≤ u → u ≤ v → v ≤ b → f v ≤ f u := fun {u v} hau huv hvb ↦
    dini_antitone_le huv (hcont.mono fun t ht ↦ ⟨hau.trans ht.1, ht.2.trans hvb⟩)
      fun t ht ε hε ↦ hdini_nonpos t ⟨hau.trans_lt ht.1, ht.2.trans hvb⟩ ε hε
  rcases le_or_gt (f m) 1 with hm_le | hm_gt
  · refine le_trans ?_ (le_max_right _ _)
    have hsub : b - m = (b - a) / 2 := by dsimp only [m]; ring
    rw [← hsub]
    refine dini_power_decay_le hmb hA hθ₂
      (hcont.mono fun t ht ↦ ⟨ham.le.trans ht.1, ht.2⟩) fun t ht hft ε hε ↦ ?_
    have hft_le1 : f t ≤ 1 := (hanti ham.le ht.1.le ht.2).trans hm_le
    have hmin_eq : min ((f t) ^ (1 + θ₁)) ((f t) ^ (1 + θ₂)) = (f t) ^ (1 + θ₂) :=
      min_eq_right (Real.rpow_le_rpow_of_exponent_ge hft hft_le1 (by linarith))
    simpa only [hmin_eq] using hdini t ⟨ham.trans ht.1, ht.2⟩ hft ε hε
  · refine (hanti ham.le hmb.le le_rfl).trans (le_trans ?_ (le_max_left _ _))
    have hsub : m - a = (b - a) / 2 := by dsimp only [m]; ring
    rw [← hsub]
    refine dini_power_decay_le ham hA hθ₁
      (hcont.mono fun t ht ↦ ⟨ht.1, ht.2.trans hmb.le⟩) fun t ht hft ε hε ↦ ?_
    have hft_ge1 : 1 ≤ f t := hm_gt.le.trans (hanti ht.1.le ht.2 hmb.le)
    have hmin_eq : min ((f t) ^ (1 + θ₁)) ((f t) ^ (1 + θ₂)) = (f t) ^ (1 + θ₁) :=
      min_eq_left (Real.rpow_le_rpow_of_exponent_le hft_ge1 (by linarith))
    simpa only [hmin_eq] using hdini t ⟨ht.1, ht.2.trans hmb.le⟩ hft ε hε

/-- Left-Dini Riccati lower comparison (used in Nash's $G$-bound): if $H$ is continuous on $[a, b]$
($a < b$) and satisfies $\liminf_{h \downarrow 0} h^{-1}(H(t) - H(t - h)) \ge A H(t)^2 - B$
($A > 0$, $B \ge 0$) at every $t \in (a, b]$ with $H(t) < 0$, then
$H(b) \ge -(\sqrt{B / A} + (A (b - a))^{-1})$. -/
theorem dini_riccati_lower {a b A B : ℝ} {H : ℝ → ℝ} (hab : a < b) (hA : 0 < A) (hB : 0 ≤ B)
    (hcont : ContinuousOn H (Icc a b))
    (hdini : ∀ t ∈ Ioc a b, H t < 0 → ∀ ε > 0,
      ∀ᶠ h in nhdsWithin 0 (Ioi 0), A * (H t) ^ 2 - B - ε < (H t - H (t - h)) / h) :
    -(Real.sqrt (B / A) + (A * (b - a))⁻¹) ≤ H b := by
  let M : ℝ := Real.sqrt (B / A)
  have hM_nn : 0 ≤ M := Real.sqrt_nonneg _
  have hM_sq : A * M ^ 2 = B := by
    rw [Real.sq_sqrt (div_nonneg hB hA.le), mul_div_cancel₀ _ hA.ne']
  have hstep : ∀ A' ∈ Ioo (0 : ℝ) A, -(M + (A' * (b - a))⁻¹) ≤ H b := by
    intro A' hA'
    have hA'0 : 0 < A' := hA'.1
    have hA'lt : A' < A := hA'.2
    let δ : ℝ := (max (-H a - M) 0 + 1)⁻¹
    have hδ_pos : 0 < δ := inv_pos.mpr (by positivity)
    let y : ℝ → ℝ := fun t ↦ -M - (A' * (t - a) + δ)⁻¹
    have hbase_pos : ∀ t ∈ Icc a b, 0 < A' * (t - a) + δ := fun t ht ↦ by
      have : 0 ≤ A' * (t - a) := mul_nonneg hA'0.le (sub_nonneg.mpr ht.1)
      linarith
    have hya_lt : y a < H a := by
      dsimp only [y, δ]
      rw [sub_self, mul_zero, zero_add, inv_inv]
      linarith [le_max_left (-H a - M) 0]
    have hy_cont : ContinuousOn y (Icc a b) := by
      refine continuousOn_const.sub ?_
      exact ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ (hbase_pos t ht).ne'
    let φ : ℝ → ℝ := fun t ↦ y t - H t
    have hφ_cont : ContinuousOn φ (Icc a b) := hy_cont.sub hcont
    have hφ_le : φ b ≤ 0 := by
      refine le_of_continuousOn_of_left_slope_lt hab.le (by dsimp only [φ]; linarith) hφ_cont
        fun t ht hgt ↦ ?_
      have ht_Icc : t ∈ Icc a b := ⟨ht.1.le, ht.2⟩
      have hHt_lt_yt : H t < y t := by dsimp only [φ] at hgt; linarith
      have hyt_lt : y t < -M := by
        dsimp only [y]; linarith [inv_pos.mpr (hbase_pos t ht_Icc)]
      have hHt_neg : H t < 0 := by linarith
      have hy_deriv : HasDerivAt y (A' * (y t + M) ^ 2) t := by
        have hlin : HasDerivAt (fun r : ℝ ↦ A' * (r - a) + δ) A' t := by
          simpa using (((hasDerivAt_id t).sub_const a).const_mul A').add_const δ
        have hinv := hlin.inv (hbase_pos t ht_Icc).ne'
        have hsub := (hasDerivAt_const t (-M)).sub hinv
        convert hsub using 1
        dsimp only [y]
        have hne : A' * (t - a) + δ ≠ 0 := (hbase_pos t ht_Icc).ne'
        field_simp [hne]; ring
      have hy_slope := tendsto_left_slope_of_hasDerivAt hy_deriv
      have hquad : A * (H t + M) ^ 2 ≤ A * (H t) ^ 2 - B := by
        rw [← hM_sq]
        have hdiff : (H t) ^ 2 - M ^ 2 - (H t + M) ^ 2 = -2 * M * (H t + M) := by ring
        have hnn : 0 ≤ -2 * M * (H t + M) := by nlinarith
        nlinarith
      have hsq_lt : (y t + M) ^ 2 < (H t + M) ^ 2 := by nlinarith
      have hgap : 0 < (A * (H t) ^ 2 - B) - A' * (y t + M) ^ 2 := by
        have h1 : A' * (y t + M) ^ 2 < A * (y t + M) ^ 2 :=
          mul_lt_mul_of_pos_right hA'lt (sq_pos_of_neg (by linarith))
        have h2 : A * (y t + M) ^ 2 < A * (H t + M) ^ 2 :=
          mul_lt_mul_of_pos_left hsq_lt hA
        linarith
      let ε := ((A * (H t) ^ 2 - B) - A' * (y t + M) ^ 2) / 3
      have hε : 0 < ε := by positivity
      have hev1 := hdini t ht hHt_neg ε hε
      have hev2 : ∀ᶠ h in nhdsWithin 0 (Ioi 0),
          (y t - y (t - h)) / h < A' * (y t + M) ^ 2 + ε :=
        hy_slope.eventually (gt_mem_nhds (by linarith))
      have hev3 : ∀ᶠ h in nhdsWithin 0 (Ioi 0), h ∈ Ioc 0 (t - a) :=
        Ioc_mem_nhdsGT (sub_pos.mpr ht.1)
      have hev : ∀ᶠ h in nhdsWithin 0 (Ioi 0), h ∈ Ioc 0 (t - a) ∧ φ t < φ (t - h) := by
        filter_upwards [hev1, hev2, hev3] with h h1 h2 h3
        refine ⟨h3, ?_⟩
        have hlt_q : (y t - y (t - h)) / h < (H t - H (t - h)) / h := by
          have : A' * (y t + M) ^ 2 + ε < A * (H t) ^ 2 - B - ε := by
            dsimp only [ε]; linarith
          linarith
        have hlt_m := mul_lt_mul_of_pos_right hlt_q h3.1
        rw [div_mul_cancel₀ _ h3.1.ne', div_mul_cancel₀ _ h3.1.ne'] at hlt_m
        dsimp only [φ]; linarith
      exact hev.exists
    have hyb_le : y b ≤ H b := by dsimp only [φ] at hφ_le; linarith
    have hinv_le : (A' * (b - a) + δ)⁻¹ ≤ (A' * (b - a))⁻¹ :=
      inv_anti₀ (mul_pos hA'0 (sub_pos.mpr hab)) (le_add_of_nonneg_right hδ_pos.le)
    dsimp only [y] at hyb_le; linarith
  have hlim : Tendsto (fun A' : ℝ ↦ -(M + (A' * (b - a))⁻¹))
      (nhdsWithin A (Iio A)) (nhds (-(M + (A * (b - a))⁻¹))) := by
    have hcontA : ContinuousAt (fun A' : ℝ ↦ -(M + (A' * (b - a))⁻¹)) A := by
      refine ContinuousAt.neg (continuousAt_const.add ?_)
      exact ContinuousAt.inv₀ (by fun_prop) (mul_pos hA (sub_pos.mpr hab)).ne'
    exact hcontA.tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hlim (by
    filter_upwards [Ioo_mem_nhdsLT hA] with A' hA'; exact hstep A' hA')

end DiniComparisons

end ProbabilityTheory
