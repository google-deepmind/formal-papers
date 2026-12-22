/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.WeightedGraph.FormalOperator
public import PaperLib.Combinatorics.WeightedGraph.Metric

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Criticality Theory, Agmon Ground States, Null-Sequences, and Null-Criticality

This module develops the Keller–Pinchover–Pogorzelski criticality theory for formal Schrödinger
operators $H_{b, q} = L_b + q$ on general locally summable weighted graphs $(X, b)$:
nonnegativity, subcriticality, criticality, Agmon ground states, null-sequences, ground state
transform invariance, bounded product approximation, and null-criticality.

## Main declarations

- **Core predicates and basic characterizations**: `WeightedGraph.IsNonnegForm`,
  `WeightedGraph.IsSubcriticalForm`, `WeightedGraph.IsCriticalForm`, `WeightedGraph.IsNullSeq`,
  `WeightedGraph.IsGroundState`, `WeightedGraph.IsNullCriticalForm`,
  `WeightedGraph.IsPosCriticalForm`, `WeightedGraph.isNonnegForm_iff_sub_pot`,
  `WeightedGraph.isSubcriticalForm_iff_exists_single_pos`,
  `WeightedGraph.isCriticalForm_iff_forall_point_inf`.
- **Ground state transform invariance**: `WeightedGraph.isNonnegForm_gst_iff`,
  `WeightedGraph.isSubcriticalForm_gst_iff`, `WeightedGraph.isCriticalForm_gst_iff`,
  `WeightedGraph.isGroundState_gst_iff`, `WeightedGraph.isNullCriticalForm_gst_iff`,
  `WeightedGraph.gstPotential_sub`, `WeightedGraph.isCriticalForm_sub_gst_iff`,
  `WeightedGraph.isNullCriticalForm_sub_gst_iff`.
- **Null-sequences, harmonicity, and uniqueness**: `WeightedGraph.isCriticalForm_of_exists_nullSeq`,
  `WeightedGraph.isHarmonic_and_unique_of_nullSeq`.
- **Criticality, null-sequences, and existence of Agmon ground states**:
  `WeightedGraph.exists_nullSeq_of_isCriticalForm_of_isGroundState`,
  `WeightedGraph.schrodingerForm_pos_of_ne_zero`,
  `WeightedGraph.exists_isGroundState_of_isCriticalForm`,
  `WeightedGraph.isNullCriticalForm_iff_exists`.
- **Bounded product approximation**: `WeightedGraph.limsup_schrodingerForm_mul_le`,
  `WeightedGraph.tendsto_extSchrodingerForm_mul_of_nullSeq`.
- **Null-criticality characterization**:
  `WeightedGraph.isNullCriticalForm_of_extSchrodingerForm_eq_top`,
  `WeightedGraph.isNullCriticalForm_iff_not_exists_bdd_approx`.
- **Nontrivial witnesses on $\mathbb{N}$**: `WeightedGraph.pathWeight`,
  `WeightedGraph.isGraphWeight_pathWeight`, `WeightedGraph.isCriticalForm_pathWeight_zero`,
  `WeightedGraph.isSubcriticalForm_pathWeight_single`.

## References

- M. Keller, Y. Pinchover, and F. Pogorzelski, *Optimal Hardy inequalities for Schrödinger
  operators on graphs*, Comm. Math. Phys. 358 (2018), 767–790.
- M. Keller, D. Lenz, and R. K. Wojciechowski, *Graphs and Discrete Dirichlet Spaces*,
  Grundlehren der mathematischen Wissenschaften 358, Springer, 2021.
-/

@[expose] public section

open scoped ENNReal

namespace WeightedGraph

/-! ### Internal Helpers -/

private lemma summable_of_tsum_ofReal_ne_top_aux {ι : Type*} {f : ι → ℝ} (hf0 : ∀ i, 0 ≤ f i)
    (hne : ∑' i : ι, ENNReal.ofReal (f i) ≠ ⊤) : Summable f :=
  summable_of_sum_le (c := (∑' i : ι, ENNReal.ofReal (f i)).toReal) hf0 fun s ↦
    (ENNReal.ofReal_le_iff_le_toReal hne).mp <| by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hf0 i]; exact sum_le_tsum s

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {a : ι → ℕ → ℝ} {l : ι → ℝ}
    (h : ∀ i ∈ s, Filter.Tendsto (a i) Filter.atTop (nhds (l i))) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ s, a i n) Filter.atTop (nhds (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma schrodingerForm_zero_pot_nonneg {X : Type*} {b : X → X → ℝ} (hb : IsGraphWeight b)
    (φ : X →₀ ℝ) : 0 ≤ schrodingerForm b 0 φ := by
  rw [schrodingerForm_eq]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  exact mul_nonneg (by norm_num) (tsum_nonneg fun p ↦ mul_nonneg (hb.nonneg p.1 p.2) (sq_nonneg _))

private lemma tsum_ofReal_mul_sq_scale_top {X : Type*} {w ψ u : X → ℝ} {c : ℝ} (hc : 0 < c)
    (hcu : ∀ x, u x = c * ψ x) (htop : ∑' x : X, ENNReal.ofReal (w x * (ψ x) ^ 2) = ⊤) :
    ∑' x : X, ENNReal.ofReal (w x * (u x) ^ 2) = ⊤ := by
  have hscale : ∑' x : X, ENNReal.ofReal (w x * (u x) ^ 2) =
      ENNReal.ofReal (c ^ 2) * ∑' x : X, ENNReal.ofReal (w x * (ψ x) ^ 2) := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun x ↦ by rw [hcu x, ← ENNReal.ofReal_mul (sq_nonneg c)]; congr 1; ring
  rw [hscale, htop, ENNReal.mul_top]
  intro h0; rw [ENNReal.ofReal_eq_zero] at h0; linarith [sq_pos_of_pos hc]

private lemma quad_linear_vanish {a c : ℝ} (ha : 0 ≤ a)
    (hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * a + 2 * t * c) : c = 0 := by
  by_contra hne
  have hden : 0 < a + 1 := by linarith
  have hdisc := hquad (-c / (a + 1))
  have hcalc : (-c / (a + 1)) ^ 2 * a + 2 * (-c / (a + 1)) * c =
      -(c ^ 2 * (a + 2)) / (a + 1) ^ 2 := by field_simp [hden.ne']; ring
  have hneg : -(c ^ 2 * (a + 2)) / (a + 1) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos (sq_pos_of_ne_zero hne) (by linarith)))
      (sq_pos_of_pos hden)
  linarith

private lemma finsupp_abs_apply_aux {X : Type*} (φ : X →₀ ℝ) (x : X) : (|φ| : X → ℝ) x = |φ x| := by
  change (φ ⊔ -φ) x = |φ x|
  rw [Finsupp.sup_apply, neg_apply, abs_eq_max_neg]

/-! ### Core Predicates and Elementary Characterizations -/

section CorePredicates

variable {X : Type*} {b : X → X → ℝ} {q : X → ℝ}

/-- A quadratic Schrödinger form $h_{b, q}$ is nonnegative on $C_c(X)$ if
$h_{b, q}(\varphi) \ge 0$ for every finitely supported $\varphi : X \to_0 \mathbb{R}$. -/
def IsNonnegForm (b : X → X → ℝ) (q : X → ℝ) : Prop :=
  ∀ φ : X →₀ ℝ, 0 ≤ schrodingerForm b q φ

lemma isNonnegForm_def (b : X → X → ℝ) (q : X → ℝ) :
    IsNonnegForm b q = ∀ φ : X →₀ ℝ, 0 ≤ schrodingerForm b q φ := rfl

@[simp, grind =] lemma isNonnegForm_iff (b : X → X → ℝ) (q : X → ℝ) :
    IsNonnegForm b q ↔ ∀ φ : X →₀ ℝ, 0 ≤ schrodingerForm b q φ := Iff.rfl

/-- A quadratic Schrödinger form $h_{b, q}$ is subcritical if it is nonnegative and admits a
nontrivial nonnegative Hardy weight $w \ge 0$ ($w \not\equiv 0$) satisfying
$\sum_x w(x) \varphi(x)^2 \le h_{b, q}(\varphi)$ for all $\varphi \in C_c(X)$. -/
def IsSubcriticalForm (b : X → X → ℝ) (q : X → ℝ) : Prop :=
  IsNonnegForm b q ∧ ∃ w : X → ℝ, (∀ x, 0 ≤ w x) ∧ (∃ x, 0 < w x) ∧
    ∀ φ : X →₀ ℝ, ∑ x ∈ φ.support, w x * (φ x) ^ 2 ≤ schrodingerForm b q φ

lemma isSubcriticalForm_def (b : X → X → ℝ) (q : X → ℝ) :
    IsSubcriticalForm b q = (IsNonnegForm b q ∧ ∃ w : X → ℝ, (∀ x, 0 ≤ w x) ∧ (∃ x, 0 < w x) ∧
      ∀ φ : X →₀ ℝ, ∑ x ∈ φ.support, w x * (φ x) ^ 2 ≤ schrodingerForm b q φ) := rfl

lemma isSubcriticalForm_iff (b : X → X → ℝ) (q : X → ℝ) :
    IsSubcriticalForm b q ↔ IsNonnegForm b q ∧ ∃ w : X → ℝ, (∀ x, 0 ≤ w x) ∧ (∃ x, 0 < w x) ∧
      ∀ φ : X →₀ ℝ, ∑ x ∈ φ.support, w x * (φ x) ^ 2 ≤ schrodingerForm b q φ := Iff.rfl

/-- A quadratic Schrödinger form $h_{b, q}$ is critical if it is nonnegative and not subcritical.
-/
def IsCriticalForm (b : X → X → ℝ) (q : X → ℝ) : Prop :=
  IsNonnegForm b q ∧ ¬ IsSubcriticalForm b q

lemma isCriticalForm_def (b : X → X → ℝ) (q : X → ℝ) :
    IsCriticalForm b q = (IsNonnegForm b q ∧ ¬ IsSubcriticalForm b q) := rfl

lemma isCriticalForm_iff (b : X → X → ℝ) (q : X → ℝ) :
    IsCriticalForm b q ↔ IsNonnegForm b q ∧ ¬ IsSubcriticalForm b q := Iff.rfl

/-- A sequence $(e_n)$ in $C_c(X)$ is a null-sequence for $(b, q)$ with respect to
$v : X \to \mathbb{R}$ if $0 \le e_n \le v$, $e_n \to v$ pointwise, and $h_{b, q}(e_n) \to 0$. -/
def IsNullSeq (b : X → X → ℝ) (q : X → ℝ) (v : X → ℝ) (e : ℕ → X →₀ ℝ) : Prop :=
  (∀ n x, 0 ≤ e n x) ∧ (∀ n x, e n x ≤ v x) ∧
    (∀ x, Filter.Tendsto (fun n ↦ e n x) Filter.atTop (nhds (v x))) ∧
    Filter.Tendsto (fun n ↦ schrodingerForm b q (e n)) Filter.atTop (nhds 0)

lemma isNullSeq_def (b : X → X → ℝ) (q : X → ℝ) (v : X → ℝ) (e : ℕ → X →₀ ℝ) :
    IsNullSeq b q v e = ((∀ n x, 0 ≤ e n x) ∧ (∀ n x, e n x ≤ v x) ∧
      (∀ x, Filter.Tendsto (fun n ↦ e n x) Filter.atTop (nhds (v x))) ∧
      Filter.Tendsto (fun n ↦ schrodingerForm b q (e n)) Filter.atTop (nhds 0)) := rfl

@[simp, grind =] lemma isNullSeq_iff (b : X → X → ℝ) (q : X → ℝ) (v : X → ℝ) (e : ℕ → X →₀ ℝ) :
    IsNullSeq b q v e ↔ (∀ n x, 0 ≤ e n x) ∧ (∀ n x, e n x ≤ v x) ∧
      (∀ x, Filter.Tendsto (fun n ↦ e n x) Filter.atTop (nhds (v x))) ∧
      Filter.Tendsto (fun n ↦ schrodingerForm b q (e n)) Filter.atTop (nhds 0) := Iff.rfl

/-- A function $v : X \to \mathbb{R}$ is an (Agmon) ground state for $(b, q)$ if $v \in F(X)$,
$v > 0$ everywhere, and $H_{b, q} v = 0$ everywhere. -/
def IsGroundState (b : X → X → ℝ) (q : X → ℝ) (v : X → ℝ) : Prop :=
  InFormalDomain b v ∧ (∀ x, 0 < v x) ∧ (∀ x, formalSchrodinger b q v x = 0)

lemma isGroundState_def (b : X → X → ℝ) (q : X → ℝ) (v : X → ℝ) :
    IsGroundState b q v =
      (InFormalDomain b v ∧ (∀ x, 0 < v x) ∧ (∀ x, formalSchrodinger b q v x = 0)) := rfl

@[simp, grind =] lemma isGroundState_iff (b : X → X → ℝ) (q : X → ℝ) (v : X → ℝ) :
    IsGroundState b q v ↔
      InFormalDomain b v ∧ (∀ x, 0 < v x) ∧ (∀ x, formalSchrodinger b q v x = 0) := Iff.rfl

/-- A form $h_{b, q}$ is null-critical with respect to a weight $w : X \to \mathbb{R}$ if it is
critical and every ground state $\psi$ satisfies $\sum_x (w(x) \psi(x)^2)_+ = \infty$. -/
def IsNullCriticalForm (b : X → X → ℝ) (q : X → ℝ) (w : X → ℝ) : Prop :=
  IsCriticalForm b q ∧ ∀ ψ : X → ℝ, IsGroundState b q ψ →
    ∑' x : X, ENNReal.ofReal (w x * (ψ x) ^ 2) = ⊤

lemma isNullCriticalForm_def (b : X → X → ℝ) (q : X → ℝ) (w : X → ℝ) :
    IsNullCriticalForm b q w = (IsCriticalForm b q ∧ ∀ ψ : X → ℝ, IsGroundState b q ψ →
      ∑' x : X, ENNReal.ofReal (w x * (ψ x) ^ 2) = ⊤) := rfl

lemma isNullCriticalForm_iff (b : X → X → ℝ) (q : X → ℝ) (w : X → ℝ) :
    IsNullCriticalForm b q w ↔ IsCriticalForm b q ∧ ∀ ψ : X → ℝ, IsGroundState b q ψ →
      ∑' x : X, ENNReal.ofReal (w x * (ψ x) ^ 2) = ⊤ := Iff.rfl

/-- A form $h_{b, q}$ is positive-critical with respect to a weight $w : X \to \mathbb{R}$ if it is
critical and every ground state $\psi$ satisfies $\sum_x (w(x) \psi(x)^2)_+ < \infty$. -/
def IsPosCriticalForm (b : X → X → ℝ) (q : X → ℝ) (w : X → ℝ) : Prop :=
  IsCriticalForm b q ∧ ∀ ψ : X → ℝ, IsGroundState b q ψ →
    ∑' x : X, ENNReal.ofReal (w x * (ψ x) ^ 2) ≠ ⊤

lemma isPosCriticalForm_def (b : X → X → ℝ) (q : X → ℝ) (w : X → ℝ) :
    IsPosCriticalForm b q w = (IsCriticalForm b q ∧ ∀ ψ : X → ℝ, IsGroundState b q ψ →
      ∑' x : X, ENNReal.ofReal (w x * (ψ x) ^ 2) ≠ ⊤) := rfl

lemma isPosCriticalForm_iff (b : X → X → ℝ) (q : X → ℝ) (w : X → ℝ) :
    IsPosCriticalForm b q w ↔ IsCriticalForm b q ∧ ∀ ψ : X → ℝ, IsGroundState b q ψ →
      ∑' x : X, ENNReal.ofReal (w x * (ψ x) ^ 2) ≠ ⊤ := Iff.rfl

lemma IsGroundState.inFormalDomain {v : X → ℝ} (hv : IsGroundState b q v) : InFormalDomain b v :=
  hv.1

lemma IsGroundState.pos {v : X → ℝ} (hv : IsGroundState b q v) (x : X) : 0 < v x := hv.2.1 x

lemma IsGroundState.harmonic {v : X → ℝ} (hv : IsGroundState b q v) (x : X) :
    formalSchrodinger b q v x = 0 := hv.2.2 x

lemma IsGroundState.isNonnegForm (hb : IsGraphWeight b) {v : X → ℝ} (hv : IsGroundState b q v) :
    IsNonnegForm b q := fun φ ↦
  schrodingerForm_nonneg_of_superharmonic hb ⟨v, hv.1, hv.2.1, fun x ↦ (hv.2.2 x).ge⟩ φ

lemma IsGroundState.smul {v : X → ℝ} (hv : IsGroundState b q v) {c : ℝ} (hc : 0 < c) :
    IsGroundState b q (c • v) :=
  ⟨inFormalDomain_smul c hv.1, fun x ↦ mul_pos hc (hv.2.1 x), fun x ↦ by
    rw [formalSchrodinger_smul, hv.2.2 x, mul_zero]⟩

/-- Nonnegativity of $h_{b, q - w}$ is equivalent to the Hardy inequality
$\sum_x w(x) \varphi(x)^2 \le h_{b, q}(\varphi)$ on $C_c(X)$. -/
theorem isNonnegForm_iff_sub_pot (b : X → X → ℝ) (q w : X → ℝ) :
    IsNonnegForm b (q - w) ↔
      ∀ φ : X →₀ ℝ, ∑ x ∈ φ.support, w x * (φ x) ^ 2 ≤ schrodingerForm b q φ := by
  simp only [isNonnegForm_iff, schrodingerForm_sub_pot, sub_nonneg]

/-- Subcriticality is equivalent to nonnegativity together with a positive point-evaluation lower
bound $c \varphi(o)^2 \le h_{b, q}(\varphi)$ at some vertex $o \in X$. -/
theorem isSubcriticalForm_iff_exists_single_pos (b : X → X → ℝ) (q : X → ℝ) :
    IsSubcriticalForm b q ↔
      IsNonnegForm b q ∧ ∃ o : X, ∃ c > 0, ∀ φ : X →₀ ℝ, c * (φ o) ^ 2 ≤ schrodingerForm b q φ := by
  classical
  constructor
  · rintro ⟨hnn, w, hw0, ⟨o, ho⟩, hle⟩
    refine ⟨hnn, o, w o, ho, fun φ ↦ ?_⟩
    by_cases hmem : o ∈ φ.support
    · exact (Finset.single_le_sum (fun x _ ↦ mul_nonneg (hw0 x) (sq_nonneg _)) hmem).trans (hle φ)
    · rw [Finsupp.notMem_support_iff.mp hmem, sq, mul_zero, mul_zero]; exact hnn φ
  · rintro ⟨hnn, o, c, hc, hle⟩
    let w : X → ℝ := fun x ↦ if x = o then c else 0
    refine ⟨hnn, w, fun x ↦ by dsimp only [w]; split_ifs <;> linarith, ⟨o, by simp [w, hc]⟩,
      fun φ ↦ ?_⟩
    by_cases hmem : o ∈ φ.support
    · have hsum : ∑ x ∈ φ.support, w x * (φ x) ^ 2 = c * (φ o) ^ 2 := by
        rw [Finset.sum_eq_single o]
        · simp [w]
        · intro x _ hxo; simp [w, hxo]
        · intro h; exact absurd hmem h
      rw [hsum]; exact hle φ
    · rw [Finset.sum_eq_zero fun x hx ↦ by simp [w, show x ≠ o from fun h ↦ hmem (h ▸ hx)]]
      exact hnn φ

/-- Criticality is equivalent to nonnegativity together with vanishing of the point-evaluation
infimum: for every $o \in X$ and $\varepsilon > 0$ there exists $\varphi \in C_c(X)$ with
$h_{b, q}(\varphi) < \varepsilon \varphi(o)^2$. -/
theorem isCriticalForm_iff_forall_point_inf (b : X → X → ℝ) (q : X → ℝ) :
    IsCriticalForm b q ↔
      IsNonnegForm b q ∧ ∀ o : X, ∀ ε > 0, ∃ φ : X →₀ ℝ,
        schrodingerForm b q φ < ε * (φ o) ^ 2 := by
  rw [isCriticalForm_iff, isSubcriticalForm_iff_exists_single_pos]
  constructor
  · rintro ⟨hnn, hnot⟩
    refine ⟨hnn, fun o ε hε ↦ ?_⟩
    by_contra hall; push Not at hall; exact hnot ⟨hnn, o, ε, hε, hall⟩
  · rintro ⟨hnn, hinf⟩
    refine ⟨hnn, fun ⟨_, o, c, hc, hle⟩ ↦ ?_⟩
    obtain ⟨φ, hφ⟩ := hinf o c hc; linarith [hle φ]

end CorePredicates

/-! ### Ground State Transform Invariance -/

section GroundStateTransformInvariance

variable {X : Type*} {b : X → X → ℝ} {q : X → ℝ}

/-- Ground state transform of a subtracted potential: $(q - w)_v(x) = q_v(x) - v(x)^2 w(x)$. -/
theorem gstPotential_sub (b : X → X → ℝ) (q w v : X → ℝ) (x : X) :
    gstPotential b (q - w) v x = gstPotential b q v x - (v x) ^ 2 * w x := by
  rw [gstPotential_def, gstPotential_def, formalSchrodinger_def, formalSchrodinger_def,
    Pi.sub_apply]; ring

private lemma schrodingerForm_gst_eq (hb : IsGraphWeight b) {v : X → ℝ}
    (hv : InFormalDomain b v) (hv_pos : ∀ x, 0 < v x) (φ : X →₀ ℝ) :
    schrodingerForm (gstWeight b v) (gstPotential b q v) φ =
      schrodingerForm b q (finsuppMul v φ) := by
  rw [schrodingerForm_def, schrodingerForm_def,
    ground_state_transform_conjugated hb hv hv_pos φ φ]

/-- Nonnegativity of $h_{b, q}$ is invariant under the ground state transform by any positive
$v \in F(X)$. -/
theorem isNonnegForm_gst_iff (hb : IsGraphWeight b) {v : X → ℝ}
    (hv : InFormalDomain b v) (hv_pos : ∀ x, 0 < v x) :
    IsNonnegForm (gstWeight b v) (gstPotential b q v) ↔ IsNonnegForm b q := by
  have hne : ∀ x, v x ≠ 0 := fun x ↦ (hv_pos x).ne'
  refine ⟨fun h φ ↦ ?_, fun h φ ↦ by rw [schrodingerForm_gst_eq hb hv hv_pos]; exact h _⟩
  have := h (finsuppDiv φ v)
  rwa [schrodingerForm_gst_eq hb hv hv_pos, finsuppMul_finsuppDiv hne] at this

/-- Subcriticality of $h_{b, q}$ is invariant under the ground state transform by any positive
$v \in F(X)$. -/
theorem isSubcriticalForm_gst_iff (hb : IsGraphWeight b) {v : X → ℝ}
    (hv : InFormalDomain b v) (hv_pos : ∀ x, 0 < v x) :
    IsSubcriticalForm (gstWeight b v) (gstPotential b q v) ↔ IsSubcriticalForm b q := by
  have hne : ∀ x, v x ≠ 0 := fun x ↦ (hv_pos x).ne'
  rw [isSubcriticalForm_iff_exists_single_pos, isSubcriticalForm_iff_exists_single_pos,
    isNonnegForm_gst_iff hb hv hv_pos]
  refine and_congr_right fun _ ↦ ⟨fun ⟨o, c, hc, hle⟩ ↦ ?_, fun ⟨o, c, hc, hle⟩ ↦ ?_⟩
  · refine ⟨o, c / (v o) ^ 2, div_pos hc (sq_pos_of_pos (hv_pos o)), fun φ ↦ ?_⟩
    have h := hle (finsuppDiv φ v)
    rw [schrodingerForm_gst_eq hb hv hv_pos, finsuppMul_finsuppDiv hne, finsuppDiv_apply] at h
    convert h using 1; have ho := hne o; field_simp [ho]
  · refine ⟨o, c * (v o) ^ 2, mul_pos hc (sq_pos_of_pos (hv_pos o)), fun φ ↦ ?_⟩
    have h := hle (finsuppMul v φ)
    rw [← schrodingerForm_gst_eq hb hv hv_pos, finsuppMul_apply] at h
    convert h using 1; ring

/-- Criticality of $h_{b, q}$ is invariant under the ground state transform by any positive
$v \in F(X)$. -/
theorem isCriticalForm_gst_iff (hb : IsGraphWeight b) {v : X → ℝ}
    (hv : InFormalDomain b v) (hv_pos : ∀ x, 0 < v x) :
    IsCriticalForm (gstWeight b v) (gstPotential b q v) ↔ IsCriticalForm b q := by
  rw [isCriticalForm_iff, isCriticalForm_iff, isNonnegForm_gst_iff hb hv hv_pos,
    isSubcriticalForm_gst_iff hb hv hv_pos]

/-- Ground states correspond bijectively via $\psi \mapsto \psi / v$ under the ground state
transform by any positive $v \in F(X)$. -/
theorem isGroundState_gst_iff (hb : IsGraphWeight b) {v : X → ℝ}
    (hv : InFormalDomain b v) (hv_pos : ∀ x, 0 < v x) (ψ : X → ℝ) :
    IsGroundState (gstWeight b v) (gstPotential b q v) (fun x ↦ ψ x / v x) ↔
      IsGroundState b q ψ := by
  rw [isGroundState_iff, isGroundState_iff, inFormalDomain_div_gstWeight_iff hv_pos]
  refine and_congr_right fun hψ ↦ and_congr
    (forall_congr' fun x ↦ div_pos_iff_of_pos_right (hv_pos x)) (forall_congr' fun x ↦ ?_)
  rw [formalSchrodinger_gstWeight hb hv hv_pos hψ x, mul_eq_zero]; simp [(hv_pos x).ne']

/-- Null-criticality with respect to $w$ is invariant under the ground state transform, with
transformed weight $x \mapsto v(x)^2 w(x)$. -/
theorem isNullCriticalForm_gst_iff (hb : IsGraphWeight b) {v : X → ℝ}
    (hv : InFormalDomain b v) (hv_pos : ∀ x, 0 < v x) (w : X → ℝ) :
    IsNullCriticalForm (gstWeight b v) (gstPotential b q v) (fun x ↦ (v x) ^ 2 * w x) ↔
      IsNullCriticalForm b q w := by
  have hne : ∀ x, v x ≠ 0 := fun x ↦ (hv_pos x).ne'
  rw [isNullCriticalForm_iff, isNullCriticalForm_iff, isCriticalForm_gst_iff hb hv hv_pos]
  refine and_congr_right fun _ ↦ ⟨fun h ψ hψ ↦ ?_, fun h φ hφ ↦ ?_⟩
  · refine Eq.trans (tsum_congr fun x ↦ congrArg ENNReal.ofReal ?_)
      (h (fun x ↦ ψ x / v x) ((isGroundState_gst_iff hb hv hv_pos ψ).mpr hψ))
    have hx := hne x; field_simp [hx]
  · have hψ : IsGroundState b q (fun x ↦ v x * φ x) := by
      rw [← isGroundState_gst_iff hb hv hv_pos]
      convert hφ using 1; ext x; exact mul_div_cancel_left₀ _ (hne x)
    exact Eq.trans (tsum_congr fun x ↦ congrArg ENNReal.ofReal (by ring)) (h _ hψ)

/-- Criticality of $h_{b, q - w}$ transfers via the ground state transform by a positive
$H_{b, q}$-harmonic function $v$ to criticality of $h_{b_v, -v^2 w}$. -/
theorem isCriticalForm_sub_gst_iff (hb : IsGraphWeight b) {v : X → ℝ}
    (hv : IsGroundState b q v) (w : X → ℝ) :
    IsCriticalForm (gstWeight b v) (fun x ↦ -((v x) ^ 2 * w x)) ↔ IsCriticalForm b (q - w) := by
  have hpot : gstPotential b (q - w) v = fun x ↦ -((v x) ^ 2 * w x) := funext fun x ↦ by
    rw [gstPotential_sub, gstPotential_def, hv.harmonic x, mul_zero, zero_sub]
  rw [← hpot]; exact isCriticalForm_gst_iff (q := q - w) hb hv.inFormalDomain hv.pos

/-- Null-criticality of $h_{b, q - w}$ with respect to $w$ transfers via the ground state transform
by a positive $H_{b, q}$-harmonic function $v$ to null-criticality of $h_{b_v, -v^2 w}$ with respect
to $v^2 w$. -/
theorem isNullCriticalForm_sub_gst_iff (hb : IsGraphWeight b) {v : X → ℝ}
    (hv : IsGroundState b q v) (w : X → ℝ) :
    IsNullCriticalForm (gstWeight b v) (fun x ↦ -((v x) ^ 2 * w x)) (fun x ↦ (v x) ^ 2 * w x) ↔
      IsNullCriticalForm b (q - w) w := by
  have hpot : gstPotential b (q - w) v = fun x ↦ -((v x) ^ 2 * w x) := funext fun x ↦ by
    rw [gstPotential_sub, gstPotential_def, hv.harmonic x, mul_zero, zero_sub]
  rw [← hpot]; exact isNullCriticalForm_gst_iff (q := q - w) hb hv.inFormalDomain hv.pos w

end GroundStateTransformInvariance

/-! ### Null-Sequences Imply Criticality, Harmonicity, and Uniqueness -/

section NullSeqForward

variable {X : Type*} {b : X → X → ℝ} {q : X → ℝ}

/-- Existence of a null-sequence for a positive function $v$ implies criticality of a nonnegative
form $h_{b, q}$. -/
theorem isCriticalForm_of_exists_nullSeq (hnn : IsNonnegForm b q) {v : X → ℝ}
    (hv_pos : ∀ x, 0 < v x) {e : ℕ → X →₀ ℝ} (he : IsNullSeq b q v e) :
    IsCriticalForm b q := by
  rw [isCriticalForm_iff, isSubcriticalForm_iff_exists_single_pos]
  refine ⟨hnn, fun ⟨_, o, c, hc, hle⟩ ↦ ?_⟩
  have hle_lim : c * (v o) ^ 2 ≤ 0 := le_of_tendsto_of_tendsto (((he.2.2.1 o).pow 2).const_mul c)
    he.2.2.2 (Filter.Eventually.of_forall fun n ↦ hle (e n))
  linarith [mul_pos hc (sq_pos_of_pos (hv_pos o))]

/-- If a connected locally summable weighted graph admits a sequence $e_n \in C_c(X)$ converging
pointwise to a positive superharmonic function $v \in F(X)$ with $h_{b, q}(e_n) \to 0$, then $v$ is
an Agmon ground state ($H_{b, q} v = 0$) and every positive superharmonic function $u \in F(X)$ is
a positive scalar multiple of $v$. -/
theorem isHarmonic_and_unique_of_nullSeq (hb : IsGraphWeight b)
    (hconn : (supportGraph b hb).Connected) {v : X → ℝ} (hv : InFormalDomain b v)
    (hv_pos : ∀ x, 0 < v x) (hv_sup : ∀ x, 0 ≤ formalSchrodinger b q v x)
    {e : ℕ → X →₀ ℝ} (he_conv : ∀ x, Filter.Tendsto (fun n ↦ e n x) Filter.atTop (nhds (v x)))
    (he_zero : Filter.Tendsto (fun n ↦ schrodingerForm b q (e n)) Filter.atTop (nhds 0)) :
    IsGroundState b q v ∧ ∀ u : X → ℝ, InFormalDomain b u → (∀ x, 0 < u x) →
      (∀ x, 0 ≤ formalSchrodinger b q u x) → ∃ c > 0, ∀ x, u x = c * v x := by
  have hconst_of_sup : ∀ u : X → ℝ, InFormalDomain b u → (∀ x, 0 < u x) →
      (∀ x, 0 ≤ formalSchrodinger b q u x) →
      (∀ x y, (supportGraph b hb).Adj x y → v x / u x = v y / u y) ∧
        ∀ x, formalSchrodinger b q u x = 0 := fun u hu hu_pos hu_sup ↦ by
    have hu_ne : ∀ x, u x ≠ 0 := fun x ↦ (hu_pos x).ne'
    have hb_u := isGraphWeight_gstWeight hb hu fun x ↦ (hu_pos x).le
    have hqu_nn : ∀ x, 0 ≤ gstPotential b q u x := fun x ↦ mul_nonneg (hu_pos x).le (hu_sup x)
    have hfatou := extSchrodingerForm_le_liminf (b := gstWeight b u) (q := gstPotential b q u)
      (f := fun n ↦ (finsuppDiv (e n) u : X → ℝ)) (g := fun x ↦ v x / u x)
      fun x ↦ by simpa only [finsuppDiv_apply] using (he_conv x).div_const (u x)
    have hform_eq : ∀ n, extSchrodingerForm (gstWeight b u) (gstPotential b q u)
        (finsuppDiv (e n) u) = ENNReal.ofReal (schrodingerForm b q (e n)) := fun n ↦ by
      rw [extSchrodingerForm_coe_finsupp hb_u hqu_nn, schrodingerForm_gst_eq hb hu hu_pos,
        finsuppMul_finsuppDiv hu_ne]
    have hlim0 : Filter.Tendsto (fun n ↦ extSchrodingerForm (gstWeight b u) (gstPotential b q u)
        (finsuppDiv (e n) u)) Filter.atTop (nhds 0) := by
      simp_rw [hform_eq]; rw [← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp he_zero
    rw [hlim0.liminf_eq] at hfatou
    have hext0 := le_antisymm hfatou bot_le
    rw [extSchrodingerForm_def, add_eq_zero, mul_eq_zero] at hext0
    have hedge0 := hext0.1.resolve_left (by norm_num)
    have hpot0 := hext0.2
    rw [tsum_eq_zero_iff] at hedge0 hpot0
    refine ⟨fun x y hadj ↦ ?_, fun x ↦ ?_⟩
    · have hxy := hedge0 (x, y); rw [ENNReal.ofReal_eq_zero] at hxy
      have hpos_w : 0 < gstWeight b u x y := by
        rw [gstWeight_def]
        exact mul_pos (mul_pos ((supportGraph_adj b hb x y).mp hadj) (hu_pos x)) (hu_pos y)
      have hsq0 : (v x / u x - v y / u y) ^ 2 = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right hxy hpos_w) (sq_nonneg _)
      linarith [sq_eq_zero_iff.mp hsq0]
    · have hx := hpot0 x; rw [ENNReal.ofReal_eq_zero] at hx
      have hq_eq : gstPotential b q u x = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_left hx (sq_pos_of_pos (div_pos (hv_pos x) (hu_pos x))))
          (hqu_nn x)
      rw [gstPotential_def, mul_eq_zero] at hq_eq
      exact hq_eq.resolve_left (hu_ne x)
  refine ⟨⟨hv, hv_pos, (hconst_of_sup v hv hv_pos hv_sup).2⟩, fun u hu hu_pos hu_sup ↦ ?_⟩
  have hadj_eq := (hconst_of_sup u hu hu_pos hu_sup).1
  obtain ⟨o⟩ := hconn.nonempty
  refine ⟨u o / v o, div_pos (hu_pos o) (hv_pos o), fun x ↦ ?_⟩
  obtain ⟨p⟩ := hconn o x
  have hwalk : ∀ {a c : X}, (supportGraph b hb).Walk a c → v a / u a = v c / u c := by
    intro a c qwalk; induction qwalk with
    | nil => rfl
    | cons hadj _ ih => exact (hadj_eq _ _ hadj).trans ih
  have hrat := hwalk p
  have huo := (hu_pos o).ne'; have hvo := (hv_pos o).ne'; have hux := (hu_pos x).ne'
  have hcross : v o * u x = v x * u o := by
    have := congrArg (fun t ↦ t * (u o * u x)) hrat; field_simp [huo, hux] at this; linarith
  field_simp [hvo]; linarith

end NullSeqForward

/-! ### Criticality, Null-Sequences, and Existence of Agmon Ground States -/

section CriticalityConverse

variable {X : Type*} {b : X → X → ℝ} {q : X → ℝ}

/-- On a connected locally summable weighted graph, a critical form admitting a ground state $v$
admits a null-sequence $(e_n)$ with $0 \le e_n \le v$, $e_n \to v$, and $h_{b, q}(e_n) \to 0$. -/
theorem exists_nullSeq_of_isCriticalForm_of_isGroundState (hb : IsGraphWeight b)
    (hconn : (supportGraph b hb).Connected) (hcrit : IsCriticalForm b q)
    {v : X → ℝ} (hv : IsGroundState b q v) :
    ∃ e : ℕ → X →₀ ℝ, IsNullSeq b q v e := by
  have hb_v := isGraphWeight_gstWeight hb hv.inFormalDomain fun x ↦ (hv.pos x).le
  have hpot0 : gstPotential b q v = 0 := funext fun x ↦ by
    rw [gstPotential_def, hv.harmonic x, mul_zero]; rfl
  have hcrit_v : IsCriticalForm (gstWeight b v) 0 := by
    rw [← hpot0]; exact (isCriticalForm_gst_iff hb hv.inFormalDomain hv.pos).mpr hcrit
  obtain ⟨o⟩ := hconn.nonempty
  have hchoose : ∀ n : ℕ, ∃ f : X →₀ ℝ, (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ 1) ∧ f o = 1 ∧
      schrodingerForm (gstWeight b v) 0 f < 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨φ, hφ⟩ := ((isCriticalForm_iff_forall_point_inf _ _).mp hcrit_v).2 o _ hε
    have hnn_φ := hcrit_v.1 φ
    have hφo_sq : 0 < (φ o) ^ 2 := by
      by_contra hle; push Not at hle
      have h0 : (φ o) ^ 2 = 0 := le_antisymm hle (sq_nonneg _); rw [h0, mul_zero] at hφ; linarith
    have hφo_ne : φ o ≠ 0 := fun h ↦ by simp [h] at hφo_sq
    let g : X →₀ ℝ := (|φ o|⁻¹) • |φ|
    let f : X →₀ ℝ := g.mapRange (fun t ↦ min t 1) (min_eq_left zero_le_one)
    have hf_apply : ∀ x, f x = min (|φ x| / |φ o|) 1 := fun x ↦ by
      change min (|φ o|⁻¹ * (|φ| : X → ℝ) x) 1 = _
      rw [finsupp_abs_apply_aux, div_eq_inv_mul]
    refine ⟨f, fun x ↦ by rw [hf_apply]; exact le_min (by positivity) zero_le_one,
      fun x ↦ by rw [hf_apply]; exact min_le_right _ _,
      by rw [hf_apply, div_self (abs_ne_zero.mpr hφo_ne), min_self], ?_⟩
    have h1 := schrodingerForm_min_const_le hb_v g zero_le_one
    have h2 : schrodingerForm (gstWeight b v) 0 g ≤
        (|φ o|⁻¹) ^ 2 * schrodingerForm (gstWeight b v) 0 φ := by
      dsimp only [g]; rw [schrodingerForm_smul]
      exact mul_le_mul_of_nonneg_left (schrodingerForm_abs_le hb_v 0 φ) (sq_nonneg _)
    have h3 : (|φ o|⁻¹) ^ 2 * schrodingerForm (gstWeight b v) 0 φ < 1 / ((n : ℝ) + 1) := by
      rw [inv_pow, sq_abs]
      have := mul_lt_mul_of_pos_left hφ (inv_pos.mpr hφo_sq)
      have hcancel : ((φ o) ^ 2)⁻¹ * (1 / ((n : ℝ) + 1) * (φ o) ^ 2) = 1 / ((n : ℝ) + 1) := by
        field_simp [hφo_ne]
      linarith
    linarith
  choose f hf0 hf1 hfo hfbdd using hchoose
  have hf_zero : Filter.Tendsto (fun n ↦ schrodingerForm (gstWeight b v) 0 (f n))
      Filter.atTop (nhds 0) :=
    squeeze_zero (fun n ↦ hcrit_v.1 (f n)) (fun n ↦ (hfbdd n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hedge_diff : ∀ x y, (supportGraph b hb).Adj x y →
      Filter.Tendsto (fun n ↦ f n x - f n y) Filter.atTop (nhds 0) := fun x y hadj ↦ by
    have hpos_w : 0 < gstWeight b v x y := by
      rw [gstWeight_def]
      exact mul_pos (mul_pos ((supportGraph_adj b hb x y).mp hadj) (hv.pos x)) (hv.pos y)
    have hsq_le : ∀ n, (f n x - f n y) ^ 2 ≤
        (2 / gstWeight b v x y) * schrodingerForm (gstWeight b v) 0 (f n) := fun n ↦ by
      have hs : Summable (fun p : X × X ↦ gstWeight b v p.1 p.2 * (f n p.1 - f n p.2) ^ 2) :=
        (summable_prod_edge_diff hb_v (inFormalDomain_finsupp _ (f n)) (f n)).congr fun _ ↦ by ring
      have hterm := hs.le_tsum (x, y) fun p _ ↦ mul_nonneg (hb_v.nonneg p.1 p.2) (sq_nonneg _)
      have hform : schrodingerForm (gstWeight b v) 0 (f n) =
          (1 / 2) * ∑' p : X × X, gstWeight b v p.1 p.2 * (f n p.1 - f n p.2) ^ 2 := by
        rw [schrodingerForm_eq]; simp
      rw [hform, div_mul_eq_mul_div, le_div_iff₀' hpos_w]; linarith
    have hsq_zero : Filter.Tendsto (fun n ↦ (f n x - f n y) ^ 2) Filter.atTop (nhds 0) :=
      squeeze_zero (fun n ↦ sq_nonneg _) hsq_le
        (by simpa using hf_zero.const_mul (2 / gstWeight b v x y))
    have hsqrt : Filter.Tendsto (fun n ↦ Real.sqrt ((f n x - f n y) ^ 2))
        Filter.atTop (nhds (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq_zero
    have habs : Filter.Tendsto (fun n ↦ |f n x - f n y|) Filter.atTop (nhds 0) := by
      simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hsqrt
    exact (tendsto_zero_iff_abs_tendsto_zero (fun n ↦ f n x - f n y)).mpr habs
  have hf_conv : ∀ x, Filter.Tendsto (fun n ↦ f n x) Filter.atTop (nhds 1) := fun x ↦ by
    obtain ⟨p⟩ := hconn o x
    have hwalk : ∀ {a c : X}, (supportGraph b hb).Walk a c →
        Filter.Tendsto (fun n ↦ f n a) Filter.atTop (nhds 1) →
        Filter.Tendsto (fun n ↦ f n c) Filter.atTop (nhds 1) := by
      intro a c qwalk ha; induction qwalk with
      | nil => exact ha
      | cons hadj _ ih => exact ih (by simpa using ha.sub (hedge_diff _ _ hadj))
    exact hwalk p (by simp_rw [hfo]; exact tendsto_const_nhds)
  refine ⟨fun n ↦ finsuppMul v (f n), fun n x ↦ mul_nonneg (hv.pos x).le (hf0 n x),
    fun n x ↦ by rw [finsuppMul_apply]; nlinarith [hv.pos x, hf1 n x],
    fun x ↦ by simpa only [finsuppMul_apply, mul_one] using (hf_conv x).const_mul (v x), ?_⟩
  simp_rw [show ∀ n, schrodingerForm b q (finsuppMul v (f n)) =
    schrodingerForm (gstWeight b v) 0 (f n) from fun n ↦ by
      rw [← hpot0, ← schrodingerForm_gst_eq hb hv.inFormalDomain hv.pos]]
  exact hf_zero

/-- On an infinite connected locally summable weighted graph, a nonnegative Schrödinger form
$h_{b, q}$ is strictly positive on every nonzero finitely supported function $\varphi$. -/
theorem schrodingerForm_pos_of_ne_zero [Infinite X] (hb : IsGraphWeight b)
    (hconn : (supportGraph b hb).Connected) (hnn : IsNonnegForm b q)
    {φ : X →₀ ℝ} (hφ : φ ≠ 0) :
    0 < schrodingerForm b q φ := by
  refine lt_of_le_of_ne (hnn φ) fun h0 ↦ ?_
  have habs_zero : schrodingerForm b q |φ| = 0 :=
    le_antisymm (by linarith [schrodingerForm_abs_le hb q φ]) (hnn |φ|)
  have hbilin0 : ∀ ψ : X →₀ ℝ, schrodingerBilin b q |φ| ψ = 0 := fun ψ ↦
    quad_linear_vanish (hnn ψ) fun t ↦ by
      have h := hnn (|φ| + t • ψ)
      rw [schrodingerForm_add hb, habs_zero, schrodingerBilin_smul_right, schrodingerForm_smul] at h
      linarith
  have hharm : ∀ x, formalSchrodinger b q (⇑(|φ| : X →₀ ℝ)) x = 0 := fun x ↦ by
    have h := green_formula_finsupp (q := q) hb (Finsupp.single x 1) |φ|
    rw [schrodingerBilin_symm, hbilin0, Finsupp.support_single x one_ne_zero] at h
    simpa only [Finset.sum_singleton, Finsupp.single_eq_same, one_mul] using h
  have hpos_ex : ∃ x₀, 0 < (|φ| : X → ℝ) x₀ := by
    obtain ⟨x₀, hx₀⟩ : ∃ x₀, φ x₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hφ (Finsupp.ext hall)
    exact ⟨x₀, by rw [finsupp_abs_apply_aux]; exact abs_pos.mpr hx₀⟩
  have hall_pos : ∀ x, 0 < (|φ| : X → ℝ) x :=
    pos_of_superharmonic_of_connected hb hconn (inFormalDomain_finsupp b |φ|)
      (fun x ↦ by rw [finsupp_abs_apply_aux]; exact abs_nonneg _) hpos_ex (fun x ↦ (hharm x).ge)
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (|φ|).support
  exact absurd (Finsupp.notMem_support_iff.mp hy : (|φ| : X → ℝ) y = 0) (hall_pos y).ne'

private noncomputable def finsuppOfFinsetFun (K : Finset X) (f : K → ℝ) : X →₀ ℝ := by
  classical
  exact Finsupp.onFinset K (fun x ↦ if h : x ∈ K then f ⟨x, h⟩ else 0) fun x hx ↦ by
    by_contra hnot; exact hx (by simp [hnot])

private lemma finsuppOfFinsetFun_apply_mem (K : Finset X) (f : K → ℝ) {x : X} (hx : x ∈ K) :
    finsuppOfFinsetFun K f x = f ⟨x, hx⟩ := by classical simp [finsuppOfFinsetFun, hx]

private lemma finsuppOfFinsetFun_apply_notMem (K : Finset X) (f : K → ℝ) {x : X} (hx : x ∉ K) :
    finsuppOfFinsetFun K f x = 0 := by classical simp [finsuppOfFinsetFun, hx]

private lemma finsuppOfFinsetFun_support_subset (K : Finset X) (f : K → ℝ) :
    (finsuppOfFinsetFun K f).support ⊆ K := fun x hx ↦ by
  by_contra hnot
  exact Finsupp.mem_support_iff.mp hx (finsuppOfFinsetFun_apply_notMem K f hnot)

private lemma finsupp_sum_apply {ι : Type*} (s : Finset ι) (g : ι → X →₀ ℝ) (y : X) :
    (∑ i ∈ s, g i) y = ∑ i ∈ s, g i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, add_apply, ih, Finset.sum_insert hi]

private lemma finsuppOfFinsetFun_eq_sum (K : Finset X) (f : K → ℝ) :
    finsuppOfFinsetFun K f = ∑ x : K, f x • Finsupp.single x.val (1 : ℝ) := by
  classical
  ext y; rw [finsupp_sum_apply]
  by_cases hy : y ∈ K
  · rw [finsuppOfFinsetFun_apply_mem K f hy, Finset.sum_eq_single ⟨y, hy⟩]
    · simp
    · intro x _ hxy
      have hne : x.val ≠ y := fun h ↦ hxy (Subtype.ext h)
      rw [smul_apply, Finsupp.single_eq_of_ne' hne, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [finsuppOfFinsetFun_apply_notMem K f hy]
    refine (Finset.sum_eq_zero fun x _ ↦ ?_).symm
    have hne : x.val ≠ y := fun h ↦ hy (h ▸ x.property)
    rw [smul_apply, Finsupp.single_eq_of_ne' hne, smul_zero]

private lemma schrodingerForm_finsuppOfFinsetFun_eq (hb : IsGraphWeight b) (q : X → ℝ)
    (K : Finset X) (f : K → ℝ) :
    schrodingerForm b q (finsuppOfFinsetFun K f) =
      ∑ x : K, ∑ y : K, f x * f y *
        schrodingerBilin b q (Finsupp.single x.val 1) (Finsupp.single y.val 1) := by
  classical
  have hlin_l : ∀ (s : Finset K) (g : K → X →₀ ℝ) (ψ : X →₀ ℝ),
      schrodingerBilin b q (∑ x ∈ s, g x) ψ = ∑ x ∈ s, schrodingerBilin b q (g x) ψ := by
    intro s g ψ; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, schrodingerBilin_add_left hb, ih, Finset.sum_insert ha]
  have hlin_r : ∀ (s : Finset K) (φ : X →₀ ℝ) (g : K → X →₀ ℝ),
      schrodingerBilin b q φ (∑ y ∈ s, g y) = ∑ y ∈ s, schrodingerBilin b q φ (g y) := by
    intro s φ g; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, schrodingerBilin_add_right hb, ih, Finset.sum_insert ha]
  rw [schrodingerForm_def, finsuppOfFinsetFun_eq_sum, hlin_l]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [hlin_r]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [schrodingerBilin_smul_left, schrodingerBilin_smul_right]; ring

private lemma exists_minimizer_on_finset [Infinite X] (hb : IsGraphWeight b)
    (hconn : (supportGraph b hb).Connected) (hnn : IsNonnegForm b q)
    (K : Finset X) {o : X} (ho : o ∈ K) :
    ∃ u : X →₀ ℝ, u.support ⊆ K ∧ (∀ x, 0 ≤ u x) ∧ u o = 1 ∧
      (∀ φ : X →₀ ℝ, φ.support ⊆ K → φ o = 1 →
        schrodingerForm b q u ≤ schrodingerForm b q φ) ∧
      (∀ x ∈ K, x ≠ o → formalSchrodinger b q u x = 0) ∧
      formalSchrodinger b q u o = schrodingerForm b q u := by
  classical
  let F : (K → ℝ) → ℝ := fun f ↦ schrodingerForm b q (finsuppOfFinsetFun K f)
  have hF_cont : Continuous F := by
    change Continuous (fun f : K → ℝ ↦ schrodingerForm b q (finsuppOfFinsetFun K f))
    simp_rw [schrodingerForm_finsuppOfFinsetFun_eq hb q K]
    exact continuous_finset_sum_real _ fun x _ ↦ continuous_finset_sum_real _ fun y _ ↦
      ((continuous_apply x).mul (continuous_apply y)).mul continuous_const
  have hF_pos : ∀ f : K → ℝ, f ≠ 0 → 0 < F f := fun f hf ↦
    schrodingerForm_pos_of_ne_zero hb hconn hnn fun h0 ↦ hf <| funext fun x ↦ by
      have := DFunLike.congr_fun h0 x.val; simpa [finsuppOfFinsetFun_apply_mem K f x.property]
          using this
  have hF_hom : ∀ (c : ℝ) (f : K → ℝ), F (c • f) = c ^ 2 * F f := fun c f ↦ by
    have hsmul : finsuppOfFinsetFun K (c • f) = c • finsuppOfFinsetFun K f := by
      ext x; by_cases hx : x ∈ K <;>
        simp [finsuppOfFinsetFun_apply_mem, finsuppOfFinsetFun_apply_notMem, hx]
    dsimp only [F]; rw [hsmul, schrodingerForm_smul]
  let e0 : K → ℝ := fun x ↦ if x.val = o then 1 else 0
  have he0_o : e0 ⟨o, ho⟩ = 1 := by simp [e0]
  have hnorm_e0 : ‖e0‖ = 1 := le_antisymm
    ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x ↦ by dsimp only [e0]; split_ifs <;> norm_num)
    (calc (1 : ℝ) = ‖e0 ⟨o, ho⟩‖ := by simp [e0]
      _ ≤ ‖e0‖ := norm_le_pi_norm e0 ⟨o, ho⟩)
  obtain ⟨f_min, hf_min_mem, hf_min_le⟩ :=
    (isCompact_sphere (0 : K → ℝ) 1).exists_isMinOn
      ⟨e0, by rw [Metric.mem_sphere, dist_zero_right, hnorm_e0]⟩ hF_cont.continuousOn
  have hδ_pos : 0 < F f_min := hF_pos f_min fun h0 ↦ by
    rw [Metric.mem_sphere, h0, dist_self] at hf_min_mem; norm_num at hf_min_mem
  let δ := F f_min
  have hcoerc : ∀ f : K → ℝ, δ * ‖f‖ ^ 2 ≤ F f := fun f ↦ by
    by_cases hf : f = 0
    · subst hf
      have h0 : finsuppOfFinsetFun K (0 : K → ℝ) = 0 := by
        ext x; by_cases hx : x ∈ K
        · simp [finsuppOfFinsetFun_apply_mem K _ hx]
        · simp [finsuppOfFinsetFun_apply_notMem K _ hx]
      simp [F, h0]
    · have hnp : 0 < ‖f‖ := norm_pos_iff.mpr hf
      have hle : δ ≤ F (‖f‖⁻¹ • f) := hf_min_le <| by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hnp), inv_mul_cancel₀ hnp.ne']
      rw [hF_hom, inv_pow] at hle
      have := mul_le_mul_of_nonneg_left hle (sq_nonneg ‖f‖)
      have hcancel : ‖f‖ ^ 2 * ((‖f‖ ^ 2)⁻¹ * F f) = F f := by field_simp [hnp.ne']
      linarith
  let M := F e0
  let R := Real.sqrt (M / δ) + 1
  have hR_pos : 0 < R := by positivity
  have he0_ball : e0 ∈ Metric.closedBall (0 : K → ℝ) R := by
    rw [Metric.mem_closedBall, dist_zero_right, hnorm_e0]; linarith [Real.sqrt_nonneg (M / δ)]
  let C : Set (K → ℝ) := {f | f ⟨o, ho⟩ = 1} ∩ Metric.closedBall 0 R
  have hC_compact : IsCompact C := (isCompact_closedBall (0 : K → ℝ) R).inter_left
    (isClosed_eq (continuous_apply (⟨o, ho⟩ : K)) continuous_const)
  have hC_ne : C.Nonempty := ⟨e0, he0_o, he0_ball⟩
  obtain ⟨f0, hf0_mem, hf0_le⟩ := hC_compact.exists_isMinOn hC_ne hF_cont.continuousOn
  have hf0_global : ∀ f : K → ℝ, f ⟨o, ho⟩ = 1 → F f0 ≤ F f := fun f hfo ↦ by
    by_cases hball : ‖f‖ ≤ R
    · exact hf0_le (show f ∈ C from ⟨hfo, by rwa [Metric.mem_closedBall, dist_zero_right]⟩)
    · push Not at hball
      have h1 : F f0 ≤ M := hf0_le (show e0 ∈ C from ⟨he0_o, he0_ball⟩)
      have hR2 : M / δ ≤ R ^ 2 := by
        have hsq : Real.sqrt (M / δ) ^ 2 = M / δ := Real.sq_sqrt (div_nonneg (hnn _) hδ_pos.le)
        nlinarith [Real.sqrt_nonneg (M / δ)]
      have h2 : M ≤ δ * ‖f‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_left (hR2.trans (by nlinarith : R ^ 2 ≤ ‖f‖ ^ 2)) hδ_pos.le
        rwa [mul_div_cancel₀ _ hδ_pos.ne'] at this
      exact h1.trans (h2.trans (hcoerc f))
  let u : X →₀ ℝ := |finsuppOfFinsetFun K f0|
  have hu_apply : ∀ x, u x = |finsuppOfFinsetFun K f0 x| := fun x ↦ finsupp_abs_apply_aux _ x
  have hu_supp : u.support ⊆ K := fun x hx ↦
    finsuppOfFinsetFun_support_subset K f0 (Finsupp.mem_support_iff.mpr (by
      have := Finsupp.mem_support_iff.mp hx; rwa [hu_apply, abs_ne_zero] at this))
  have hu_o : u o = 1 := by
    rw [hu_apply, finsuppOfFinsetFun_apply_mem K f0 ho, hf0_mem.1, abs_one]
  have hu_min : ∀ φ : X →₀ ℝ, φ.support ⊆ K → φ o = 1 →
      schrodingerForm b q u ≤ schrodingerForm b q φ := fun φ hφ_supp hφ_o ↦ by
    have hφ_eq : φ = finsuppOfFinsetFun K (fun x ↦ φ x.val) := by
      ext x; by_cases hx : x ∈ K
      · rw [finsuppOfFinsetFun_apply_mem K _ hx]
      · rw [finsuppOfFinsetFun_apply_notMem K _ hx]
        by_contra hne; exact hx (hφ_supp (Finsupp.mem_support_iff.mpr hne))
    have h2 : F f0 ≤ schrodingerForm b q φ := by
      have := hf0_global (fun x ↦ φ x.val) hφ_o; dsimp only [F] at this; rwa [← hφ_eq] at this
    exact (schrodingerForm_abs_le hb q _).trans h2
  have hu_harm : ∀ x ∈ K, x ≠ o → formalSchrodinger b q u x = 0 := fun x hx hxo ↦ by
    have hbilin0 : schrodingerBilin b q u (Finsupp.single x 1) = 0 :=
      quad_linear_vanish (hnn _) fun t ↦ by
        have hsupp_t : (u + t • Finsupp.single x (1 : ℝ)).support ⊆ K := fun y hy ↦ by
          rcases Finset.mem_union.mp (Finsupp.support_add hy) with hyu | hyt
          · exact hu_supp hyu
          · have hyx : y = x := by
              by_contra hne'
              exact Finsupp.mem_support_iff.mp hyt (by
                rw [smul_apply, Finsupp.single_eq_of_ne hne', smul_zero])
            exact hyx ▸ hx
        have hle := hu_min (u + t • Finsupp.single x 1) hsupp_t (by
          rw [add_apply, hu_o, smul_apply, Finsupp.single_eq_of_ne hxo.symm,
            smul_zero, add_zero])
        rw [schrodingerForm_add hb, schrodingerBilin_smul_right, schrodingerForm_smul] at hle
        linarith
    have hgreen := green_formula_finsupp (q := q) hb (Finsupp.single x 1) u
    rw [schrodingerBilin_symm, hbilin0, Finsupp.support_single x one_ne_zero] at hgreen
    simpa only [Finset.sum_singleton, Finsupp.single_eq_same, one_mul] using hgreen
  have hu_o_eq : formalSchrodinger b q u o = schrodingerForm b q u := by
    have hgreen := green_formula_finsupp (q := q) hb u u
    rw [← schrodingerForm_def] at hgreen
    rw [← hgreen, Finset.sum_eq_single o]
    · rw [hu_o, one_mul]
    · intro x hxu hxo; rw [hu_harm x (hu_supp hxu) hxo, mul_zero]
    · intro hnot
      exact absurd (Finsupp.mem_support_iff.mpr (by rw [hu_o]; exact one_ne_zero)) hnot
  exact ⟨u, hu_supp, fun x ↦ by rw [hu_apply]; exact abs_nonneg _, hu_o, hu_min,
    hu_harm, hu_o_eq⟩

private lemma exists_exhaustion [Countable X] (o : X) :
    ∃ K : ℕ → Finset X, (∀ n, o ∈ K n) ∧ (∀ n, K n ⊆ K (n + 1)) ∧ ∀ x, ∃ n, x ∈ K n := by
  classical
  have : Nonempty X := ⟨o⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat X
  let K : ℕ → Finset X := fun n ↦ insert o ((Finset.range (n + 1)).image f)
  refine ⟨K, fun n ↦ Finset.mem_insert_self o _, fun n x hx ↦ ?_, fun x ↦ ?_⟩
  · rcases Finset.mem_insert.mp hx with hxo | hx'
    · rw [hxo]; exact Finset.mem_insert_self o _
    · rcases Finset.mem_image.mp hx' with ⟨k, hk, rfl⟩
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨k, Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega), rfl⟩)
  · obtain ⟨k, rfl⟩ := hf x
    exact ⟨k, Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), rfl⟩)⟩

private lemma exists_pointwise_subseq [Countable X] {u : ℕ → X → ℝ} {C : X → ℝ}
    (h0 : ∀ n x, 0 ≤ u n x) (hC : ∀ n x, u n x ≤ C x) :
    ∃ (φ : ℕ → ℕ) (v : X → ℝ), StrictMono φ ∧
      ∀ x, Filter.Tendsto (fun k ↦ u (φ k) x) Filter.atTop (nhds (v x)) := by
  let S : Set (X → ℝ) := Set.pi Set.univ (fun x ↦ Set.Icc (0 : ℝ) (C x))
  have hS_seq : IsSeqCompact S := (isCompact_univ_pi fun x ↦ isCompact_Icc).isSeqCompact
  obtain ⟨v, _, φ, hφ_mono, hφ_tend⟩ := hS_seq fun n x _ ↦ ⟨h0 n x, hC n x⟩
  exact ⟨φ, v, hφ_mono, fun x ↦ (tendsto_pi_nhds.mp hφ_tend) x⟩

/-- **Existence of an Agmon ground state for critical forms**: on a countable infinite connected
locally summable weighted graph, every critical Schrödinger form $h_{b, q}$ admits a ground state
$v \in F(X)$ ($v > 0$, $H_{b, q} v = 0$). -/
theorem exists_isGroundState_of_isCriticalForm [Countable X] [Infinite X]
    (hb : IsGraphWeight b) (hconn : (supportGraph b hb).Connected)
    (hcrit : IsCriticalForm b q) :
    ∃ v : X → ℝ, IsGroundState b q v := by
  classical
  obtain ⟨o⟩ := hconn.nonempty
  obtain ⟨K, hKo, hKmono, hKcov⟩ := exists_exhaustion o
  have hKmono_le : ∀ {m n}, m ≤ n → K m ⊆ K n := fun hmn ↦ by
    induction hmn with
    | refl => exact Finset.Subset.rfl
    | step _ ih => exact ih.trans (hKmono _)
  choose u hu_supp hu_nn hu_o hu_min hu_harm hu_o_eq using
    fun n ↦ exists_minimizer_on_finset hb hconn hcrit.1 (K n) (hKo n)
  have hu_form_zero : Filter.Tendsto (fun n ↦ schrodingerForm b q (u n)) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨φ, hφ⟩ := ((isCriticalForm_iff_forall_point_inf b q).mp hcrit).2 o ε hε
    have hnn_φ := hcrit.1 φ
    have hφo_sq : 0 < (φ o) ^ 2 := by
      by_contra hle; push Not at hle
      have h0 : (φ o) ^ 2 = 0 := le_antisymm hle (sq_nonneg _); rw [h0, mul_zero] at hφ; linarith
    have hφo_ne : φ o ≠ 0 := fun h ↦ by simp [h] at hφo_sq
    let ψ : X →₀ ℝ := (φ o)⁻¹ • φ
    have hψ_o : ψ o = 1 := by simp [ψ, inv_mul_cancel₀ hφo_ne]
    have hψ_form : schrodingerForm b q ψ < ε := by
      dsimp only [ψ]; rw [schrodingerForm_smul, inv_pow]
      have := mul_lt_mul_of_pos_left hφ (inv_pos.mpr hφo_sq)
      have hcancel : ((φ o) ^ 2)⁻¹ * (ε * (φ o) ^ 2) = ε := by field_simp [hφo_ne]
      linarith
    choose idx hidx using fun x : ψ.support ↦ hKcov x.val
    let N := (Finset.univ : Finset ψ.support).sup idx
    have hN : ψ.support ⊆ K N := fun x hx ↦
      hKmono_le (Finset.le_sup (f := idx) (Finset.mem_univ ⟨x, hx⟩)) (hidx ⟨x, hx⟩)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hcrit.1 (u n))]
    exact (hu_min n ψ (hN.trans (hKmono_le hn)) hψ_o).trans_lt hψ_form
  have hsuper_in : ∀ n x, x ∈ K n → 0 ≤ formalSchrodinger b q (u n) x := fun n x hx ↦ by
    by_cases hxo : x = o
    · rw [hxo, hu_o_eq n]; exact hcrit.1 (u n)
    · rw [hu_harm n x hx hxo]
  have hbound_along_walk : ∀ {a c : X}, (supportGraph b hb).Walk a c →
      ∃ N : ℕ, ∃ C : ℝ, ∀ n ≥ N, u n c ≤ C * u n a + C := by
    intro a c p; induction p with
    | nil => exact ⟨0, 1, fun n _ ↦ by linarith [hu_nn n a]⟩
    | @cons y z c hadj _ ih =>
      obtain ⟨N_rest, C_rest, hrest⟩ := ih; obtain ⟨N_y, hNy⟩ := hKcov y
      have hbyz : 0 < b y z := (supportGraph_adj b hb y z).mp hadj
      let α : ℝ := (weightedDegree b y + |q y| + 1) / b y z
      have hstep : ∀ n ≥ N_y, u n z ≤ α * u n y := fun n hn ↦ by
        have hterm := (summable_edge_mul hb (inFormalDomain_finsupp b (u n)) y).le_tsum z
          fun w _ ↦ mul_nonneg (hb.nonneg y w) (hu_nn n w)
        have hsch : formalSchrodinger b q (u n) y =
            (weightedDegree b y + q y) * u n y - ∑' w, b y w * u n w := by
          rw [formalSchrodinger_def, formalLaplacian_eq_deg_mul_sub hb
            (inFormalDomain_finsupp b (u n)) y]; ring
        have hqle : q y * u n y ≤ |q y| * u n y :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (hu_nn n y)
        have hmul_le : b y z * u n z ≤ (weightedDegree b y + |q y| + 1) * u n y := by
          nlinarith [hu_nn n y, hterm, hsch, hsuper_in n y (hKmono_le hn hNy)]
        simpa only [α, div_mul_eq_mul_div] using (le_div_iff₀' hbyz).mpr hmul_le
      have hC_nn : 0 ≤ max C_rest 1 := by positivity
      refine ⟨max N_rest N_y, max (max C_rest 1 * α) (max C_rest 1), fun n hn ↦ ?_⟩
      have hr := hrest n (le_trans (le_max_left _ _) hn)
      have h2 := hstep n (le_trans (le_max_right _ _) hn)
      have h1 : u n c ≤ max C_rest 1 * u n z + max C_rest 1 := by
        nlinarith [hu_nn n z, le_max_left C_rest 1]
      nlinarith [hu_nn n y, hC_nn, le_max_left (max C_rest 1 * α) (max C_rest 1),
        le_max_right (max C_rest 1 * α) (max C_rest 1)]
  have hpoint_bdd : ∀ x : X, ∃ C : ℝ, ∀ n : ℕ, u n x ≤ C := fun x ↦ by
    obtain ⟨p⟩ := hconn o x; obtain ⟨N, C0, hC0⟩ := hbound_along_walk p
    by_cases hN : N = 0
    · refine ⟨2 * C0, fun n ↦ ?_⟩
      have := hC0 n (by omega); rw [hu_o n] at this; linarith
    · let S : Finset ℝ := (Finset.range N).image (fun n ↦ u n x)
      have hS_ne : S.Nonempty := (Finset.nonempty_range_iff.mpr hN).image _
      refine ⟨max (2 * C0) (S.max' hS_ne), fun n ↦ ?_⟩
      by_cases hn : N ≤ n
      · have := hC0 n hn; rw [hu_o n] at this; exact le_trans (by linarith) (le_max_left _ _)
      · push Not at hn
        exact le_trans (Finset.le_max' S (u n x)
          (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩)) (le_max_right _ _)
  choose C hC using hpoint_bdd
  obtain ⟨φ, v, hφ_mono, hv_conv⟩ :=
    exists_pointwise_subseq (u := fun n x ↦ u n x) hu_nn (fun n x ↦ hC x n)
  have hv_nn : ∀ x, 0 ≤ v x := fun x ↦
    ge_of_tendsto (hv_conv x) (Filter.Eventually.of_forall fun k ↦ hu_nn (φ k) x)
  have hv_o : v o = 1 :=
    tendsto_nhds_unique (hv_conv o) (by simp_rw [hu_o]; exact tendsto_const_nhds)
  have hfin_bound : ∀ x : X, ∀ s : Finset X,
      ∑ y ∈ s, b x y * v y ≤ (weightedDegree b x + q x) * v x := fun x s ↦ by
    obtain ⟨Nx, hNx⟩ := hKcov x
    refine le_of_tendsto_of_tendsto
      (tendsto_finset_sum_real s fun y _ ↦ (hv_conv y).const_mul (b x y))
      ((hv_conv x).const_mul (weightedDegree b x + q x))
      (Filter.eventually_atTop.mpr ⟨Nx, fun k hk ↦ ?_⟩)
    have hH_nn := hsuper_in (φ k) x (hKmono_le (le_trans hk (hφ_mono.id_le k)) hNx)
    have hsch : formalSchrodinger b q (u (φ k)) x =
        (weightedDegree b x + q x) * u (φ k) x - ∑' y, b x y * u (φ k) y := by
      rw [formalSchrodinger_def, formalLaplacian_eq_deg_mul_sub hb
        (inFormalDomain_finsupp b (u (φ k))) x]; ring
    have hsum_le := (summable_edge_mul hb (inFormalDomain_finsupp b (u (φ k))) x).sum_le_tsum s
      fun y _ ↦ mul_nonneg (hb.nonneg x y) (hu_nn (φ k) y)
    linarith
  have hv_dom : InFormalDomain b v := fun x ↦
    (summable_of_sum_le (fun y ↦ mul_nonneg (hb.nonneg x y) (hv_nn y)) (hfin_bound x)).congr
      fun y ↦ by rw [abs_of_nonneg (hv_nn y)]
  have hv_sup : ∀ x, 0 ≤ formalSchrodinger b q v x := fun x ↦ by
    have hle := (summable_edge_mul hb hv_dom x).tsum_le_of_sum_le (hfin_bound x)
    rw [formalSchrodinger_def, formalLaplacian_eq_deg_mul_sub hb hv_dom x]; linarith
  have hv_pos := pos_of_superharmonic_of_connected hb hconn hv_dom hv_nn
    ⟨o, by rw [hv_o]; norm_num⟩ hv_sup
  exact ⟨v, (isHarmonic_and_unique_of_nullSeq hb hconn hv_dom hv_pos hv_sup hv_conv
    (hu_form_zero.comp hφ_mono.tendsto_atTop)).1⟩

/-- For a critical form $h_{b, q}$ on a countable infinite connected locally summable weighted
graph, null-criticality with respect to $w$ is equivalent to the existence of a ground state $\psi$
with $\sum_x (w(x) \psi(x)^2)_+ = \infty$ (since the ground state is unique up to positive scalar
multiples). -/
theorem isNullCriticalForm_iff_exists [Countable X] [Infinite X] (hb : IsGraphWeight b)
    (hconn : (supportGraph b hb).Connected) (hcrit : IsCriticalForm b q) (w : X → ℝ) :
    IsNullCriticalForm b q w ↔
      ∃ ψ : X → ℝ, IsGroundState b q ψ ∧
        ∑' x : X, ENNReal.ofReal (w x * (ψ x) ^ 2) = ⊤ := by
  refine ⟨fun hnc ↦ ?_, fun ⟨ψ, hψ, htop⟩ ↦ ⟨hcrit, fun u hu ↦ ?_⟩⟩
  · obtain ⟨v, hv⟩ := exists_isGroundState_of_isCriticalForm hb hconn hcrit
    exact ⟨v, hv, hnc.2 v hv⟩
  · obtain ⟨e, he⟩ := exists_nullSeq_of_isCriticalForm_of_isGroundState hb hconn hcrit hψ
    have huniq := (isHarmonic_and_unique_of_nullSeq hb hconn hψ.inFormalDomain hψ.pos
      (fun x ↦ (hψ.harmonic x).ge) he.2.2.1 he.2.2.2).2
    obtain ⟨c, hc, hcu⟩ := huniq u hu.inFormalDomain hu.pos (fun x ↦ (hu.harmonic x).ge)
    exact tsum_ofReal_mul_sq_scale_top hc hcu htop

end CriticalityConverse

/-! ### Bounded Product Approximation -/

section BoundedProductApprox

variable {X : Type*} {b : X → X → ℝ}

private lemma sqrt_finset_sum_sq_add_le {ι : Type*} (s : Finset ι) {w u v : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    Real.sqrt (∑ i ∈ s, w i * (u i + v i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, w i * (u i) ^ 2) + Real.sqrt (∑ i ∈ s, w i * (v i) ^ 2) := by
  have hU_nn : 0 ≤ ∑ i ∈ s, w i * (u i) ^ 2 :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (sq_nonneg _)
  have hV_nn : 0 ≤ ∑ i ∈ s, w i * (v i) ^ 2 :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (sq_nonneg _)
  have hcs : (∑ i ∈ s, w i * u i * v i) ^ 2 ≤
      (∑ i ∈ s, w i * (u i) ^ 2) * (∑ i ∈ s, w i * (v i) ^ 2) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ Real.sqrt (w i) * u i)
      (fun i ↦ Real.sqrt (w i) * v i)
    have hlhs : ∑ i ∈ s, (Real.sqrt (w i) * u i) * (Real.sqrt (w i) * v i) =
        ∑ i ∈ s, w i * u i * v i := Finset.sum_congr rfl fun i hi ↦ by
      calc (Real.sqrt (w i) * u i) * (Real.sqrt (w i) * v i)
          = (Real.sqrt (w i) * Real.sqrt (w i)) * u i * v i := by ring
        _ = w i * u i * v i := by rw [Real.mul_self_sqrt (hw i hi)]
    have hrhs1 : ∑ i ∈ s, (Real.sqrt (w i) * u i) ^ 2 = ∑ i ∈ s, w i * (u i) ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by rw [mul_pow, Real.sq_sqrt (hw i hi)]
    have hrhs2 : ∑ i ∈ s, (Real.sqrt (w i) * v i) ^ 2 = ∑ i ∈ s, w i * (v i) ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by rw [mul_pow, Real.sq_sqrt (hw i hi)]
    rwa [hlhs, hrhs1, hrhs2] at h1
  have hcross : ∑ i ∈ s, w i * u i * v i ≤
      Real.sqrt (∑ i ∈ s, w i * (u i) ^ 2) * Real.sqrt (∑ i ∈ s, w i * (v i) ^ 2) := by
    rw [← Real.sqrt_mul hU_nn]; exact Real.le_sqrt_of_sq_le hcs
  have hexpand : ∑ i ∈ s, w i * (u i + v i) ^ 2 =
      (∑ i ∈ s, w i * (u i) ^ 2) + 2 * (∑ i ∈ s, w i * u i * v i) +
        (∑ i ∈ s, w i * (v i) ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by
    rw [hexpand, add_sq, Real.sq_sqrt hU_nn, Real.sq_sqrt hV_nn]; linarith⟩

/-- Upper energy bound for pointwise products `f * e` with bounded `f` and `0 ≤ e ≤ 1`:
$\sqrt{h_{b, 0}(f e)} \le \sqrt{h_{b, 0}^{\mathrm{ext}}(f)} + M \sqrt{h_{b, 0}(e)}$. -/
theorem limsup_schrodingerForm_mul_le (hb : IsGraphWeight b) {f : X → ℝ} {M : ℝ}
    (hM0 : 0 ≤ M) (hf_bdd : ∀ x, |f x| ≤ M)
    (hf_fin : extSchrodingerForm b 0 f ≠ ⊤) {e : X →₀ ℝ}
    (he0 : ∀ x, 0 ≤ e x) (he1 : ∀ x, e x ≤ 1) :
    Real.sqrt (schrodingerForm b 0 (finsuppMul f e)) ≤
      Real.sqrt (extSchrodingerForm b 0 f).toReal + M * Real.sqrt (schrodingerForm b 0 e) := by
  have hf_sum_ne_top : ∑' p : X × X, ENNReal.ofReal (b p.1 p.2 * (f p.1 - f p.2) ^ 2) ≠ ⊤ := by
    intro htop; apply hf_fin
    rw [extSchrodingerForm_def, htop, ENNReal.mul_top (by norm_num), top_add]
  have hf_summ : Summable (fun p : X × X ↦ b p.1 p.2 * (f p.1 - f p.2) ^ 2) :=
    summable_of_tsum_ofReal_ne_top_aux
      (fun p : X × X ↦ mul_nonneg (hb.nonneg p.1 p.2) (sq_nonneg _)) hf_sum_ne_top
  have htsum_eq : ∑' p : X × X, ENNReal.ofReal (b p.1 p.2 * (f p.1 - f p.2) ^ 2) =
      ENNReal.ofReal (∑' p : X × X, b p.1 p.2 * (f p.1 - f p.2) ^ 2) :=
    (ENNReal.ofReal_tsum_of_nonneg (fun p : X × X ↦ mul_nonneg (hb.nonneg p.1 p.2) (sq_nonneg _))
      hf_summ).symm
  have hf_toReal : (extSchrodingerForm b 0 f).toReal =
      (1 / 2) * ∑' p : X × X, b p.1 p.2 * (f p.1 - f p.2) ^ 2 := by
    rw [extSchrodingerForm_def]
    simp only [Pi.zero_apply, zero_mul, ENNReal.ofReal_zero, tsum_zero, add_zero]
    have hnn_tsum : 0 ≤ ∑' p : X × X, b p.1 p.2 * (f p.1 - f p.2) ^ 2 :=
      tsum_nonneg fun p : X × X ↦ mul_nonneg (hb.nonneg p.1 p.2) (sq_nonneg _)
    rw [ENNReal.toReal_mul, htsum_eq, ENNReal.toReal_ofReal hnn_tsum]
    congr 1; norm_num [ENNReal.toReal_div]
  have hfe_summ : Summable (fun p : X × X ↦
      b p.1 p.2 * (finsuppMul f e p.1 - finsuppMul f e p.2) ^ 2) :=
    (summable_prod_edge_diff hb (inFormalDomain_finsupp b _) _).congr fun _ ↦ by ring
  have he_summ : Summable (fun p : X × X ↦ b p.1 p.2 * (e p.1 - e p.2) ^ 2) :=
    (summable_prod_edge_diff hb (inFormalDomain_finsupp b e) e).congr fun _ ↦ by ring
  let R : ℝ := Real.sqrt (extSchrodingerForm b 0 f).toReal + M * Real.sqrt (schrodingerForm b 0 e)
  have hpart : ∀ s : Finset (X × X),
      (1 / 2) * ∑ p ∈ s, b p.1 p.2 * (finsuppMul f e p.1 - finsuppMul f e p.2) ^ 2 ≤ R ^ 2 := by
    intro s
    have hsplit : ∑ p ∈ s, ((1 / 2) * b p.1 p.2) *
        (finsuppMul f e p.1 - finsuppMul f e p.2) ^ 2 =
        ∑ p ∈ s, ((1 / 2) * b p.1 p.2) *
          (e p.1 * (f p.1 - f p.2) + f p.2 * (e p.1 - e p.2)) ^ 2 :=
      Finset.sum_congr rfl fun p _ ↦ by rw [finsuppMul_apply, finsuppMul_apply]; ring
    have h1 : ∑ p ∈ s, ((1 / 2) * b p.1 p.2) * (e p.1 * (f p.1 - f p.2)) ^ 2 ≤
        (extSchrodingerForm b 0 f).toReal := by
      rw [hf_toReal]
      calc ∑ p ∈ s, ((1 / 2) * b p.1 p.2) * (e p.1 * (f p.1 - f p.2)) ^ 2
          ≤ ∑ p ∈ s, (1 / 2) * (b p.1 p.2 * (f p.1 - f p.2) ^ 2) :=
            Finset.sum_le_sum fun p _ ↦ by
              have he2 : (e p.1) ^ 2 ≤ 1 := by nlinarith [he0 p.1, he1 p.1]
              have hc : 0 ≤ (1 / 2) * b p.1 p.2 * (f p.1 - f p.2) ^ 2 :=
                mul_nonneg (mul_nonneg (by norm_num) (hb.nonneg p.1 p.2)) (sq_nonneg _)
              nlinarith
        _ = (1 / 2) * ∑ p ∈ s, b p.1 p.2 * (f p.1 - f p.2) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / 2) * ∑' p : X × X, b p.1 p.2 * (f p.1 - f p.2) ^ 2 := by
            gcongr
            exact hf_summ.sum_le_tsum s fun p _ ↦ mul_nonneg (hb.nonneg p.1 p.2) (sq_nonneg _)
    have h2 : ∑ p ∈ s, ((1 / 2) * b p.1 p.2) * (f p.2 * (e p.1 - e p.2)) ^ 2 ≤
        M ^ 2 * schrodingerForm b 0 e := by
      rw [schrodingerForm_eq]
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      calc ∑ p ∈ s, ((1 / 2) * b p.1 p.2) * (f p.2 * (e p.1 - e p.2)) ^ 2
          ≤ ∑ p ∈ s, (M ^ 2 * (1 / 2)) * (b p.1 p.2 * (e p.1 - e p.2) ^ 2) :=
            Finset.sum_le_sum fun p _ ↦ by
              have hf2 : (f p.2) ^ 2 ≤ M ^ 2 := by
                rw [← sq_abs (f p.2)]
                exact sq_le_sq' (by linarith [abs_nonneg (f p.2), hf_bdd p.2]) (hf_bdd p.2)
              have hc : 0 ≤ (1 / 2) * b p.1 p.2 * (e p.1 - e p.2) ^ 2 :=
                mul_nonneg (mul_nonneg (by norm_num) (hb.nonneg p.1 p.2)) (sq_nonneg _)
              nlinarith
        _ = M ^ 2 * ((1 / 2) * ∑ p ∈ s, b p.1 p.2 * (e p.1 - e p.2) ^ 2) := by
            rw [← Finset.mul_sum]; ring
        _ ≤ M ^ 2 * ((1 / 2) * ∑' p : X × X, b p.1 p.2 * (e p.1 - e p.2) ^ 2) := by
            gcongr
            exact he_summ.sum_le_tsum s fun p _ ↦ mul_nonneg (hb.nonneg p.1 p.2) (sq_nonneg _)
    have hsqrt_le : Real.sqrt (∑ p ∈ s, ((1 / 2) * b p.1 p.2) *
        (finsuppMul f e p.1 - finsuppMul f e p.2) ^ 2) ≤ R := by
      rw [hsplit]
      calc Real.sqrt (∑ p ∈ s, ((1 / 2) * b p.1 p.2) *
              (e p.1 * (f p.1 - f p.2) + f p.2 * (e p.1 - e p.2)) ^ 2)
          ≤ Real.sqrt (∑ p ∈ s, ((1 / 2) * b p.1 p.2) * (e p.1 * (f p.1 - f p.2)) ^ 2) +
              Real.sqrt (∑ p ∈ s, ((1 / 2) * b p.1 p.2) * (f p.2 * (e p.1 - e p.2)) ^ 2) :=
            sqrt_finset_sum_sq_add_le s fun p _ ↦ mul_nonneg (by norm_num) (hb.nonneg p.1 p.2)
        _ ≤ Real.sqrt (extSchrodingerForm b 0 f).toReal +
              Real.sqrt (M ^ 2 * schrodingerForm b 0 e) :=
            add_le_add (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2)
        _ = R := by rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM0]
    rw [show (1 / 2) * ∑ p ∈ s, b p.1 p.2 * (finsuppMul f e p.1 - finsuppMul f e p.2) ^ 2 =
        ∑ p ∈ s, ((1 / 2) * b p.1 p.2) * (finsuppMul f e p.1 - finsuppMul f e p.2) ^ 2 from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    have hnn_s : 0 ≤ ∑ p ∈ s, ((1 / 2) * b p.1 p.2) *
        (finsuppMul f e p.1 - finsuppMul f e p.2) ^ 2 :=
      Finset.sum_nonneg fun p _ ↦ mul_nonneg (mul_nonneg (by norm_num) (hb.nonneg p.1 p.2))
        (sq_nonneg _)
    have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg (∑ p ∈ s, ((1 / 2) * b p.1 p.2) *
      (finsuppMul f e p.1 - finsuppMul f e p.2) ^ 2)]) hsqrt_le
    rwa [Real.sq_sqrt hnn_s] at hsq
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [schrodingerForm_eq]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  rw [← tsum_mul_left]
  exact (hfe_summ.mul_left (1 / 2)).tsum_le_of_sum_le fun s ↦ by
    simpa only [Finset.mul_sum] using hpart s

/-- **Bounded product approximation**: if $(e_n)$ is a null-sequence for $(b, 0)$ with respect to
the constant function $1$ and $f : X \to \mathbb{R}$ is uniformly bounded, then
$h_{b, 0}(f e_n) \to h_{b, 0}^{\mathrm{ext}}(f)$ in $[0, \infty]$. -/
theorem tendsto_extSchrodingerForm_mul_of_nullSeq (hb : IsGraphWeight b)
    {e : ℕ → X →₀ ℝ} (he : IsNullSeq b 0 (fun _ ↦ 1) e) {f : X → ℝ}
    (hf_bdd : ∃ M : ℝ, ∀ x, |f x| ≤ M) :
    Filter.Tendsto (fun n ↦ ENNReal.ofReal (schrodingerForm b 0 (finsuppMul f (e n))))
      Filter.atTop (nhds (extSchrodingerForm b 0 f)) := by
  have hfatou : extSchrodingerForm b 0 f ≤
      Filter.liminf (fun n ↦ ENNReal.ofReal (schrodingerForm b 0 (finsuppMul f (e n))))
        Filter.atTop := by
    have h := extSchrodingerForm_le_liminf (b := b) (q := 0)
      (f := fun n ↦ (finsuppMul f (e n) : X → ℝ)) (g := f)
      fun x ↦ by simpa only [finsuppMul_apply, mul_one] using (he.2.2.1 x).const_mul (f x)
    have heq : (fun n ↦ extSchrodingerForm b 0 (finsuppMul f (e n))) =
        fun n ↦ ENNReal.ofReal (schrodingerForm b 0 (finsuppMul f (e n))) := funext fun n ↦
      extSchrodingerForm_coe_finsupp hb (fun _ ↦ le_rfl) (finsuppMul f (e n))
    rwa [heq] at h
  by_cases htop : extSchrodingerForm b 0 f = ⊤
  · rw [htop] at hfatou ⊢; exact tendsto_of_le_liminf_of_limsup_le hfatou le_top
  · obtain ⟨M0, hM0⟩ := hf_bdd
    let M : ℝ := max M0 0
    have hupper : ∀ n, ENNReal.ofReal (schrodingerForm b 0 (finsuppMul f (e n))) ≤
        ENNReal.ofReal ((Real.sqrt (extSchrodingerForm b 0 f).toReal +
          M * Real.sqrt (schrodingerForm b 0 (e n))) ^ 2) := fun n ↦ by
      apply ENNReal.ofReal_le_ofReal
      have hle := limsup_schrodingerForm_mul_le hb (le_max_right M0 0)
        (fun x ↦ (hM0 x).trans (le_max_left _ _)) htop (he.1 n) (he.2.1 n)
      have hsq := sq_le_sq'
        (by linarith [Real.sqrt_nonneg (schrodingerForm b 0 (finsuppMul f (e n)))]) hle
      rwa [Real.sq_sqrt (schrodingerForm_zero_pot_nonneg hb _)] at hsq
    have hlim_rhs : Filter.Tendsto
        (fun n ↦ ENNReal.ofReal ((Real.sqrt (extSchrodingerForm b 0 f).toReal +
          M * Real.sqrt (schrodingerForm b 0 (e n))) ^ 2))
        Filter.atTop (nhds (extSchrodingerForm b 0 f)) := by
      have hsqrt_e : Filter.Tendsto (fun n ↦ Real.sqrt (schrodingerForm b 0 (e n)))
          Filter.atTop (nhds 0) := by
        have h : Filter.Tendsto (fun n ↦ Real.sqrt (schrodingerForm b 0 (e n)))
            Filter.atTop (nhds (Real.sqrt 0)) :=
          Real.continuous_sqrt.continuousAt.tendsto.comp he.2.2.2
        rwa [Real.sqrt_zero] at h
      have hconst : Filter.Tendsto (fun _ : ℕ ↦ Real.sqrt (extSchrodingerForm b 0 f).toReal)
          Filter.atTop (nhds (Real.sqrt (extSchrodingerForm b 0 f).toReal)) := tendsto_const_nhds
      have hreal : Filter.Tendsto
          (fun n ↦ (Real.sqrt (extSchrodingerForm b 0 f).toReal +
            M * Real.sqrt (schrodingerForm b 0 (e n))) ^ 2)
          Filter.atTop (nhds (extSchrodingerForm b 0 f).toReal) := by
        simpa [Real.sq_sqrt ENNReal.toReal_nonneg] using (hconst.add (hsqrt_e.const_mul M)).pow 2
      have henn : Filter.Tendsto
          (fun n ↦ ENNReal.ofReal ((Real.sqrt (extSchrodingerForm b 0 f).toReal +
            M * Real.sqrt (schrodingerForm b 0 (e n))) ^ 2))
          Filter.atTop (nhds (ENNReal.ofReal (extSchrodingerForm b 0 f).toReal)) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
      rwa [ENNReal.ofReal_toReal htop] at henn
    refine tendsto_of_le_liminf_of_limsup_le hfatou ?_
    rw [← hlim_rhs.limsup_eq]
    exact Filter.limsup_le_limsup (Filter.Eventually.of_forall hupper)

end BoundedProductApprox

/-! ### Null-Criticality Characterization -/

section NullCriticalityChar

variable {X : Type*} {b : X → X → ℝ} {q w : X → ℝ}

/-- **Null-criticality from infinite extended energy**: if $q \ge 0$, $w \ge 0$, $h_{b, q - w}$ is
critical with ground state $\psi$, and $h_{b, q}^{\mathrm{ext}}(\psi) = \infty$, then
$h_{b, q - w}$ is null-critical with respect to $w$. -/
theorem isNullCriticalForm_of_extSchrodingerForm_eq_top (hb : IsGraphWeight b)
    (hconn : (supportGraph b hb).Connected) (hq : ∀ x, 0 ≤ q x) (hw : ∀ x, 0 ≤ w x)
    (hcrit : IsCriticalForm b (q - w)) {ψ : X → ℝ} (hgs : IsGroundState b (q - w) ψ)
    (htop : extSchrodingerForm b q ψ = ⊤) :
    IsNullCriticalForm b (q - w) w := by
  obtain ⟨e, he⟩ := exists_nullSeq_of_isCriticalForm_of_isGroundState hb hconn hcrit hgs
  have huniq := (isHarmonic_and_unique_of_nullSeq hb hconn hgs.inFormalDomain hgs.pos
    (fun x ↦ (hgs.harmonic x).ge) he.2.2.1 he.2.2.2).2
  have hψ_top : ∑' x : X, ENNReal.ofReal (w x * (ψ x) ^ 2) = ⊤ := by
    have hfatou := extSchrodingerForm_le_liminf (b := b) (q := q) he.2.2.1
    rw [htop] at hfatou
    have hbound : ∀ n, extSchrodingerForm b q (e n) ≤
        ENNReal.ofReal (schrodingerForm b (q - w) (e n)) +
          ∑' x : X, ENNReal.ofReal (w x * (ψ x) ^ 2) := fun n ↦ by
      rw [extSchrodingerForm_coe_finsupp hb hq]
      have hsplit : schrodingerForm b q (e n) =
          schrodingerForm b (q - w) (e n) + ∑ x ∈ (e n).support, w x * (e n x) ^ 2 := by
        linarith [schrodingerForm_sub_pot b q w (e n)]
      rw [hsplit, ENNReal.ofReal_add (hcrit.1 (e n))
        (Finset.sum_nonneg fun x _ ↦ mul_nonneg (hw x) (sq_nonneg _))]
      gcongr
      rw [ENNReal.ofReal_sum_of_nonneg fun x _ ↦ mul_nonneg (hw x) (sq_nonneg _)]
      exact (Finset.sum_le_sum fun x _ ↦ ENNReal.ofReal_le_ofReal <|
        mul_le_mul_of_nonneg_left
          (sq_le_sq' (by linarith [he.1 n x, he.2.1 n x]) (he.2.1 n x)) (hw x)).trans
        (sum_le_tsum _)
    have hlim_rhs : Filter.Tendsto
        (fun n ↦ ENNReal.ofReal (schrodingerForm b (q - w) (e n)) +
          ∑' x : X, ENNReal.ofReal (w x * (ψ x) ^ 2))
        Filter.atTop (nhds (0 + ∑' x : X, ENNReal.ofReal (w x * (ψ x) ^ 2))) :=
      Filter.Tendsto.add (by
        rw [← ENNReal.ofReal_zero]
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp he.2.2.2) tendsto_const_nhds
    have hle_top : ⊤ ≤ 0 + ∑' x : X, ENNReal.ofReal (w x * (ψ x) ^ 2) := by
      rw [← hlim_rhs.liminf_eq]
      exact hfatou.trans (Filter.liminf_le_liminf (Filter.Eventually.of_forall hbound))
    rw [zero_add] at hle_top; exact top_le_iff.mp hle_top
  refine ⟨hcrit, fun u hu ↦ ?_⟩
  obtain ⟨c, hc, hcu⟩ := huniq u hu.inFormalDomain hu.pos (fun x ↦ (hu.harmonic x).ge)
  exact tsum_ofReal_mul_sq_scale_top hc hcu hψ_top

/-- **Characterization of null-criticality via bounded $h_{b, q}$-approximations**: for $w \ge 0$
and a critical form $h_{b, q - w}$ with ground state $\psi$, null-criticality of $h_{b, q - w}$
with respect to $w$ holds if and only if there is no sequence $\varphi_n \in C_c(X)$ converging
pointwise to $\psi$ with uniformly bounded energies $h_{b, q}(\varphi_n) \le M$. -/
theorem isNullCriticalForm_iff_not_exists_bdd_approx (hb : IsGraphWeight b)
    (hconn : (supportGraph b hb).Connected) (hw : ∀ x, 0 ≤ w x)
    (hcrit : IsCriticalForm b (q - w)) {ψ : X → ℝ} (hgs : IsGroundState b (q - w) ψ) :
    IsNullCriticalForm b (q - w) w ↔
      ¬ ∃ φ : ℕ → X →₀ ℝ, (∀ x, Filter.Tendsto (fun n ↦ φ n x) Filter.atTop (nhds (ψ x))) ∧
        ∃ M : ℝ, ∀ n, schrodingerForm b q (φ n) ≤ M := by
  obtain ⟨e, he⟩ := exists_nullSeq_of_isCriticalForm_of_isGroundState hb hconn hcrit hgs
  have huniq := (isHarmonic_and_unique_of_nullSeq hb hconn hgs.inFormalDomain hgs.pos
    (fun x ↦ (hgs.harmonic x).ge) he.2.2.1 he.2.2.2).2
  constructor
  · rintro hnc ⟨φ, hφ_conv, M, hφ_bdd⟩
    have hle_M : ∑' x : X, ENNReal.ofReal (w x * (ψ x) ^ 2) ≤ ENNReal.ofReal M := by
      rw [tsum_eq_iSup_sum]
      refine iSup_le fun s ↦ ?_
      have hconv_s := tendsto_finset_sum_real s fun x _ ↦ ((hφ_conv x).pow 2).const_mul (w x)
      have hle_n : ∀ n, ∑ x ∈ s, w x * (φ n x) ^ 2 ≤ M := fun n ↦ by
        have h1 : ∑ x ∈ s, w x * (φ n x) ^ 2 ≤ ∑ x ∈ (φ n).support, w x * (φ n x) ^ 2 := by
          classical
          have hsub := Finset.sum_le_sum_of_subset_of_nonneg (s := s) (t := s ∪ (φ n).support)
            (f := fun x ↦ w x * (φ n x) ^ 2) Finset.subset_union_left
            fun x _ _ ↦ mul_nonneg (hw x) (sq_nonneg _)
          have heq : ∑ x ∈ s ∪ (φ n).support, w x * (φ n x) ^ 2 =
              ∑ x ∈ (φ n).support, w x * (φ n x) ^ 2 :=
            (Finset.sum_subset Finset.subset_union_right fun x _ hx ↦ by
              rw [Finsupp.notMem_support_iff.mp hx, sq, mul_zero, mul_zero]).symm
          linarith
        have h2 : ∑ x ∈ (φ n).support, w x * (φ n x) ^ 2 ≤ schrodingerForm b q (φ n) := by
          linarith [schrodingerForm_sub_pot b q w (φ n), hcrit.1 (φ n)]
        exact h1.trans (h2.trans (hφ_bdd n))
      rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ mul_nonneg (hw x) (sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (le_of_tendsto hconv_s (Filter.Eventually.of_forall hle_n))
    rw [hnc.2 ψ hgs] at hle_M
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hle_M)
  · intro hnot; by_contra hnot_nc
    have hψ_fin : ∑' x : X, ENNReal.ofReal (w x * (ψ x) ^ 2) ≠ ⊤ := fun hψ_top ↦ hnot_nc <| by
      refine ⟨hcrit, fun u hu ↦ ?_⟩
      obtain ⟨c, hc, hcu⟩ := huniq u hu.inFormalDomain hu.pos (fun x ↦ (hu.harmonic x).ge)
      exact tsum_ofReal_mul_sq_scale_top hc hcu hψ_top
    have hsumm_w := summable_of_tsum_ofReal_ne_top_aux
      (fun x ↦ mul_nonneg (hw x) (sq_nonneg _)) hψ_fin
    obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ n, schrodingerForm b (q - w) (e n) ≤ B := by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp he.2.2.2 1 one_pos
      by_cases hN0 : N = 0
      · refine ⟨1, fun n ↦ ?_⟩
        have h := hN n (by omega); rw [Real.dist_eq, sub_zero] at h; linarith [(abs_le.mp h.le).2]
      · let S : Finset ℝ := (Finset.range N).image (fun n ↦ schrodingerForm b (q - w) (e n))
        have hS_ne : S.Nonempty := (Finset.nonempty_range_iff.mpr hN0).image _
        refine ⟨max 1 (S.max' hS_ne), fun n ↦ ?_⟩
        by_cases hn : N ≤ n
        · have h := hN n hn; rw [Real.dist_eq, sub_zero] at h
          exact le_trans (by linarith [(abs_le.mp h.le).2]) (le_max_left _ _)
        · push Not at hn
          exact le_trans (Finset.le_max' S _
            (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩)) (le_max_right _ _)
    refine hnot ⟨e, he.2.2.1, B + ∑' x : X, w x * (ψ x) ^ 2, fun n ↦ ?_⟩
    have hsplit : schrodingerForm b q (e n) =
        schrodingerForm b (q - w) (e n) + ∑ x ∈ (e n).support, w x * (e n x) ^ 2 := by
      linarith [schrodingerForm_sub_pot b q w (e n)]
    have hsum_le : ∑ x ∈ (e n).support, w x * (e n x) ^ 2 ≤ ∑' x : X, w x * (ψ x) ^ 2 :=
      (Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
        (sq_le_sq' (by linarith [he.1 n x, he.2.1 n x]) (he.2.1 n x)) (hw x)).trans
        (hsumm_w.sum_le_tsum _ fun x _ ↦ mul_nonneg (hw x) (sq_nonneg _))
    linarith [hB n]

end NullCriticalityChar

/-! ### Nontrivial Witnesses on the Half-Line Graph -/

section Witnesses

/-- The nearest-neighbor unit edge weight on the half-line graph $\mathbb{N}$, equal to
`simpleGraphWeight SimpleGraph.natRayGraph`. -/
noncomputable def pathWeight : ℕ → ℕ → ℝ := simpleGraphWeight SimpleGraph.natRayGraph

lemma pathWeight_eq_simpleGraphWeight :
    pathWeight = simpleGraphWeight SimpleGraph.natRayGraph := rfl

lemma pathWeight_def (m n : ℕ) :
    pathWeight m n = if m + 1 = n ∨ n + 1 = m then 1 else 0 := by
  change simpleGraphWeight SimpleGraph.natRayGraph m n = _
  by_cases h : m + 1 = n ∨ n + 1 = m
  · rw [simpleGraphWeight_of_adj ((SimpleGraph.natRayGraph_adj m n).mpr h), ite_eq_left h]
  · rw [simpleGraphWeight_of_not_adj (by rwa [SimpleGraph.natRayGraph_adj]), ite_eq_right h]

/-- The half-line path weight on $\mathbb{N}$ is a locally summable graph weight. -/
theorem isGraphWeight_pathWeight : IsGraphWeight pathWeight :=
  isGraphWeight_simpleGraphWeight SimpleGraph.natRayGraph

/-- The pure Laplacian form $h_{\mathrm{pathWeight}, 0}$ on the half-line $\mathbb{N}$ is critical,
witnessed by the explicit linear ramp null-sequence $e_n(k) = \max(1 - k / (n + 1), 0)$ with
energy $h(e_n) = 1 / (n + 1) \to 0$. -/
theorem isCriticalForm_pathWeight_zero : IsCriticalForm pathWeight 0 := by
  have hb := isGraphWeight_pathWeight
  let ramp : ℕ → ℕ → ℝ := fun n k ↦ max (1 - (k : ℝ) / ((n : ℝ) + 1)) 0
  have hramp0 : ∀ n k, n + 1 ≤ k → ramp n k = 0 := fun n k hge ↦ max_eq_right <| by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hle : ((n : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast hge
    linarith [(one_le_div hpos).mpr hle]
  let e : ℕ → ℕ →₀ ℝ := fun n ↦
    Finsupp.onFinset (Finset.range (n + 1)) (ramp n) fun k hk ↦ Finset.mem_range.mpr <| by
      by_contra hge; push Not at hge; exact hk (hramp0 n k hge)
  have he_form : ∀ n, schrodingerForm pathWeight 0 (e n) = 1 / ((n : ℝ) + 1) := fun n ↦ by
    rw [schrodingerForm_eq]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have htsum_eq : ∑' p : ℕ × ℕ, pathWeight p.1 p.2 * (e n p.1 - e n p.2) ^ 2 =
        ∑ p ∈ (Finset.range (n + 1)).image (fun k ↦ (k, k + 1)) ∪
          (Finset.range (n + 1)).image (fun k ↦ (k + 1, k)),
          pathWeight p.1 p.2 * (e n p.1 - e n p.2) ^ 2 := by
      refine tsum_eq_sum fun p hp ↦ ?_
      by_cases hadj : p.1 + 1 = p.2 ∨ p.2 + 1 = p.1
      · rcases hadj with h1 | h2
        · have hge : n + 1 ≤ p.1 := by
            by_contra hlt; push Not at hlt
            exact hp (Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨p.1, Finset.mem_range.mpr hlt, Prod.ext rfl h1⟩))
          change pathWeight p.1 p.2 * (ramp n p.1 - ramp n p.2) ^ 2 = 0
          rw [hramp0 n p.1 hge, hramp0 n p.2 (by omega)]; ring
        · have hge : n + 1 ≤ p.2 := by
            by_contra hlt; push Not at hlt
            exact hp (Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨p.2, Finset.mem_range.mpr hlt, Prod.ext h2 rfl⟩))
          change pathWeight p.1 p.2 * (ramp n p.1 - ramp n p.2) ^ 2 = 0
          rw [hramp0 n p.1 (by omega), hramp0 n p.2 hge]; ring
      · rw [pathWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h hadj, zero_mul]
    rw [htsum_eq]
    have hdisj : Disjoint ((Finset.range (n + 1)).image (fun k ↦ (k, k + 1)))
        ((Finset.range (n + 1)).image (fun k ↦ (k + 1, k))) := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨k1, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨k2, _, heq⟩
      simp only [Prod.mk.injEq] at heq; omega
    rw [Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h ↦ (Prod.mk.inj h).1),
      Finset.sum_image (fun a _ b _ h ↦ (Prod.mk.inj h).2)]
    have hstep_val : ∀ k ∈ Finset.range (n + 1),
        (e n k - e n (k + 1)) ^ 2 = (1 / ((n : ℝ) + 1)) ^ 2 := fun k hk ↦ by
      have hk_lt : k < n + 1 := Finset.mem_range.mp hk
      have hk1 : e n k = 1 - (k : ℝ) / ((n : ℝ) + 1) := by
        change ramp n k = _; dsimp only [ramp]; refine max_eq_left ?_
        have hle : (k : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hk_lt.le
        linarith [(div_le_one hpos).mpr hle]
      have hk2 : e n (k + 1) = 1 - ((k : ℝ) + 1) / ((n : ℝ) + 1) := by
        change ramp n (k + 1) = _; dsimp only [ramp]; push_cast; refine max_eq_left ?_
        have hle : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : k + 1 ≤ n + 1)
        linarith [(div_le_one hpos).mpr hle]
      rw [hk1, hk2]
      have hdiff : (1 - (k : ℝ) / ((n : ℝ) + 1)) - (1 - ((k : ℝ) + 1) / ((n : ℝ) + 1)) =
          1 / ((n : ℝ) + 1) := by field_simp [hpos.ne']; ring
      rw [hdiff]
    have hsum1 : ∑ k ∈ Finset.range (n + 1),
        pathWeight k (k + 1) * (e n k - e n (k + 1)) ^ 2 = 1 / ((n : ℝ) + 1) := by
      have hcongr : ∑ k ∈ Finset.range (n + 1),
          pathWeight k (k + 1) * (e n k - e n (k + 1)) ^ 2 =
          ∑ _k ∈ Finset.range (n + 1), (1 / ((n : ℝ) + 1)) ^ 2 :=
        Finset.sum_congr rfl fun k hk ↦ by
          rw [pathWeight_def, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h, one_mul,
            hstep_val k hk]
      rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; field_simp [hpos.ne']
    have hsum2 : ∑ k ∈ Finset.range (n + 1),
        pathWeight (k + 1) k * (e n (k + 1) - e n k) ^ 2 = 1 / ((n : ℝ) + 1) := by
      have hcongr : ∑ k ∈ Finset.range (n + 1),
          pathWeight (k + 1) k * (e n (k + 1) - e n k) ^ 2 =
          ∑ k ∈ Finset.range (n + 1), pathWeight k (k + 1) * (e n k - e n (k + 1)) ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hb.symm (k + 1) k]; ring
      rw [hcongr, hsum1]
    rw [hsum1, hsum2]; ring
  have he_null : IsNullSeq pathWeight 0 (fun _ ↦ 1) e := by
    refine ⟨fun n k ↦ le_max_right _ _, fun n k ↦ ?_, fun k ↦ ?_, ?_⟩
    · change ramp n k ≤ 1; dsimp only [ramp]
      exact max_le (by linarith [div_nonneg (Nat.cast_nonneg k) (by positivity : (0 : ℝ) ≤ n + 1)])
        zero_le_one
    · have hdiv' : Filter.Tendsto (fun n : ℕ ↦ (k : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
        (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (k : ℝ) :
          Filter.Tendsto (fun n : ℕ ↦ (k : ℝ) * (1 / ((n : ℝ) + 1))) Filter.atTop (nhds 0)).congr
          fun n ↦ by ring
      have hlim : Filter.Tendsto (fun n : ℕ ↦ 1 - (k : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 1) :=
        by simpa using tendsto_const_nhds.sub hdiv'
      have h0 : Filter.Tendsto (fun _ : ℕ ↦ (0 : ℝ)) Filter.atTop (nhds 0) := tendsto_const_nhds
      simpa only [e, Finsupp.onFinset_apply, ramp, max_eq_left zero_le_one] using hlim.max h0
    · simp_rw [he_form]; exact tendsto_one_div_add_atTop_nhds_zero_nat
  exact isCriticalForm_of_exists_nullSeq (fun φ ↦ schrodingerForm_zero_pot_nonneg hb φ)
    (fun _ ↦ one_pos) he_null

/-- Adding a positive single-site potential `Pi.single 0 1` to the half-line Laplacian makes the
quadratic form subcritical (and therefore not critical). -/
theorem isSubcriticalForm_pathWeight_single :
    IsSubcriticalForm pathWeight (Pi.single (M := fun _ : ℕ ↦ ℝ) 0 (1 : ℝ)) := by
  have hb := isGraphWeight_pathWeight
  let q0 : ℕ → ℝ := Pi.single (M := fun _ : ℕ ↦ ℝ) 0 (1 : ℝ)
  have hpot_nn : ∀ k : ℕ, 0 ≤ q0 k := fun k ↦ by
    by_cases hk : k = 0
    · subst hk; simp [q0]
    · simp [q0, Pi.single_eq_of_ne hk]
  have hsplit : ∀ φ : ℕ →₀ ℝ, schrodingerForm pathWeight q0 φ =
      schrodingerForm pathWeight 0 φ + ∑ k ∈ φ.support, q0 k * (φ k) ^ 2 := fun φ ↦ by
    simpa using schrodingerForm_add_pot pathWeight 0 q0 φ
  refine ⟨fun φ ↦ ?_, q0, hpot_nn, ⟨0, by simp [q0]⟩, fun φ ↦ ?_⟩
  · linarith [schrodingerForm_zero_pot_nonneg hb φ, hsplit φ,
      Finset.sum_nonneg fun k (_ : k ∈ φ.support) ↦ mul_nonneg (hpot_nn k) (sq_nonneg (φ k))]
  · linarith [schrodingerForm_zero_pot_nonneg hb φ, hsplit φ]

end Witnesses

end WeightedGraph
