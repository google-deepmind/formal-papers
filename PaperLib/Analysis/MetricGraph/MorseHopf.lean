module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Extended Variational Morse Index and One-Dimensional $W^{2,\infty}$ ODE Hopf Positivity

This module develops two domain-general analytical pillars underlying spectral and nonlinear
variational theory on metric graphs and one-dimensional elliptic operators:

1. **Extended variational Morse index (`Submodule.IsNegDefOn`, `Submodule.enatMorseIndex`)**:
   for any real vector space $V$ and functional $Q : V \to \mathbb{R}$, we define
   $Q$-negative-definite subspaces $Y \le V$ (`Submodule.IsNegDefOn Q Y`, requiring $Q(y) < 0$ for
   all $y \in Y \setminus \{0\}$) and the $\mathbb{N}_\infty$-valued variational Morse index
   `Submodule.enatMorseIndex Q`. We prove equality with the supremum over finite-dimensional
   $Q$-negative-definite subspaces (`Submodule.enatMorseIndex_eq_iSup_finrank`), exact index-zero
   and positive-index criteria, subspace monotonicity and linear-equivalence invariance, norm-dense
   subspace invariance for continuous positively $2$-homogeneous functionals on seminormed spaces
   (`Submodule.enatMorseIndex_comp_subtype_eq_of_dense`), the codimension-one hyperplane bound
   (`Submodule.enatMorseIndex_le_ker_add_one`), the exact index-one criterion
   (`Submodule.enatMorseIndex_eq_one_of_neg_and_nonneg_on_ker`), and concrete witnesses on
   `EuclideanSpace ℝ (Fin 2)` realizing indices $0$, $1$, and $2$.
2. **One-dimensional $W^{2,\infty}$ ODE strong minimum principle and boundary Hopf lemma
   (`MeasureTheory.IsStrongSecondOrderODEOn`,
   `MeasureTheory.IsStrongSecondOrderODEOn.eq_zero_on_Icc_or_pos_Ioo_and_hopf`)**:
   for $a < b$ and $w \in C([a, b])$ with Lipschitz derivative $w'$ satisfying $w(t) - w(s) =
   \int_s^t w'(\tau)\,d\tau$ and $w'(t) - w'(s) = -\int_s^t g(\tau)\,d\tau$ for $g \in
   L^\infty(a, b)$, if $w \ge 0$ on $[a, b]$ and $g + c w \ge 0$ almost everywhere on $(a, b)$ for
   some $c \in L^\infty(a, b)$, then either $w$ vanishes identically on $[a, b]$ or $w > 0$ on
   $(a, b)$ with strict outward boundary derivatives $w(a) = 0 \implies w'(a) > 0$ and
   $w(b) = 0 \implies -w'(b) > 0$.

## Main declarations

- `Submodule.IsNegDefOn`, `Submodule.enatMorseIndex`,
  `Submodule.enatMorseIndex_eq_iSup_finrank`: $Q$-negative-definite subspaces, extended
  $\mathbb{N}_\infty$ variational Morse index, and finite-dimensional supremum formula.
- `Submodule.enatMorseIndex_eq_zero_iff`,
  `Submodule.enatMorseIndex_eq_zero_of_nonneg`,
  `Submodule.one_le_enatMorseIndex_of_neg`,
  `Submodule.enatMorseIndex_comp_subtype_le`, `Submodule.enatMorseIndex_comp_linearEquiv`,
  `Submodule.enatMorseIndex_comp_subtype_eq_of_dense`,
  `Submodule.enatMorseIndex_le_ker_add_one`,
  `Submodule.enatMorseIndex_eq_one_of_neg_and_nonneg_on_ker`: variational Morse index calculus.
- `MeasureTheory.IsStrongSecondOrderODEOn`,
  `MeasureTheory.IsStrongSecondOrderODEOn.hasDerivWithinAt_Icc`,
  `MeasureTheory.IsStrongSecondOrderODEOn.hasDerivAt_Ioo`,
  `MeasureTheory.IsStrongSecondOrderODEOn.derivWithin_Icc`,
  `MeasureTheory.IsStrongSecondOrderODEOn.eq_zero_on_Icc_or_pos_Ioo_and_hopf`: strong
  $W^{2,\infty}$ second-order ODE solutions, endpoint/interior differentiability, strong minimum
  principle, and boundary Hopf lemma.
- `Submodule.exists_euclideanSpace_fin_two_enatMorseIndex_zero_one_two`,
  `MeasureTheory.exists_isStrongSecondOrderODEOn_and_not_on_unit_interval`: non-vacuity and
  separation witnesses for `Submodule.IsNegDefOn`, `Submodule.enatMorseIndex`, and
  `MeasureTheory.IsStrongSecondOrderODEOn`.
-/

@[expose] public section

namespace Submodule

/-! ### Extended variational Morse index -/

section AddCommMonoid

variable {V : Type*} [AddCommMonoid V] [Module ℝ V]

/-- Predicate asserting that a functional $Q : V \to \mathbb{R}$ is strictly negative on every
nonzero vector in a linear subspace $Y \le V$. -/
def IsNegDefOn (Q : V → ℝ) (Y : Submodule ℝ V) : Prop :=
  ∀ y ∈ Y, y ≠ 0 → Q y < 0

/-- Definitional equality expanding `Submodule.IsNegDefOn Q Y` into strict negativity of $Q$ on
nonzero vectors of $Y$. -/
theorem isNegDefOn_def (Q : V → ℝ) (Y : Submodule ℝ V) :
    Y.IsNegDefOn Q = (∀ y ∈ Y, y ≠ 0 → Q y < 0) := rfl

/-- Characterization of `Submodule.IsNegDefOn Q Y`: $Y$ is $Q$-negative-definite if and only if
$Q(y) < 0$ for every nonzero $y \in Y$. -/
@[grind =]
theorem isNegDefOn_iff {Q : V → ℝ} {Y : Submodule ℝ V} :
    Y.IsNegDefOn Q ↔ ∀ y ∈ Y, y ≠ 0 → Q y < 0 := Iff.rfl

/-- The zero submodule is vacuously $Q$-negative-definite for every $Q : V \to \mathbb{R}$. -/
theorem isNegDefOn_bot (Q : V → ℝ) : (⊥ : Submodule ℝ V).IsNegDefOn Q :=
  fun _ hy hne ↦ False.elim (hne ((Submodule.mem_bot ℝ).mp hy))

/-- Anti-monotonicity of `Submodule.IsNegDefOn` with respect to submodule inclusion. -/
theorem IsNegDefOn.mono {Q : V → ℝ} {Y₁ Y₂ : Submodule ℝ V} (h : Y₁ ≤ Y₂)
    (hY₂ : Y₂.IsNegDefOn Q) : Y₁.IsNegDefOn Q :=
  fun y hy ↦ hY₂ y (h hy)

end AddCommMonoid

section AddCommGroup

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Extended $\mathbb{N}_\infty$-valued variational Morse index
$\mathrm{Ind}_{\mathbb{N}_\infty}(Q) = \sup\{\dim_{\mathbb{R}} Y \mid Y \le V \text{ is }
Q\text{-negative-definite}\}$ of a functional $Q : V \to \mathbb{R}$. -/
noncomputable def enatMorseIndex (Q : V → ℝ) : ℕ∞ :=
  ⨆ (Y : Submodule ℝ V) (_ : Y.IsNegDefOn Q), (Module.rank ℝ Y).toENat

/-- Definitional equality expanding `Submodule.enatMorseIndex Q` as the supremum of
`(Module.rank ℝ Y).toENat` over all $Q$-negative-definite subspaces $Y \le V$. -/
theorem enatMorseIndex_def (Q : V → ℝ) :
    enatMorseIndex Q = ⨆ (Y : Submodule ℝ V) (_ : Y.IsNegDefOn Q), (Module.rank ℝ Y).toENat := rfl

/-- Finite-dimensional supremum characterization of `Submodule.enatMorseIndex`: restricting the
supremum to finite-dimensional $Q$-negative-definite subspaces preserves the exact
$\mathbb{N}_\infty$ value even when $V$ contains infinite-dimensional $Q$-negative-definite
subspaces. -/
theorem enatMorseIndex_eq_iSup_finrank (Q : V → ℝ) :
    enatMorseIndex Q =
      ⨆ (Y : Submodule ℝ V) (_ : FiniteDimensional ℝ Y) (_ : Y.IsNegDefOn Q),
        (Module.finrank ℝ Y : ℕ∞) := by
  apply le_antisymm
  · refine iSup₂_le fun Y hY ↦ ?_
    rcases lt_or_ge (Module.rank ℝ Y) Cardinal.aleph0 with hfin | hinf
    · have hfd : FiniteDimensional ℝ Y := Module.rank_lt_aleph0_iff.mp hfin
      have hrank_eq : (Module.rank ℝ Y).toENat = (Module.finrank ℝ Y : ℕ∞) := by
        rw [← Module.finrank_eq_rank ℝ Y, Cardinal.toENat_nat]
      rw [hrank_eq]
      exact le_iSup₂_of_le Y hfd (le_iSup_of_le hY le_rfl)
    · rw [Cardinal.toENat_eq_top.mpr hinf, top_le_iff, ENat.eq_top_iff_forall_gt]
      intro n
      have hn_le : ((n + 1 : ℕ) : Cardinal) ≤ Module.rank ℝ Y :=
        Cardinal.natCast_lt_aleph0.le.trans hinf
      obtain ⟨f, hf_li⟩ := exists_linearIndependent_of_le_rank hn_le
      let Z_sub : Submodule ℝ Y := Submodule.span ℝ (Set.range f)
      let Z : Submodule ℝ V := Z_sub.map Y.subtype
      have hZsub_fd : FiniteDimensional ℝ Z_sub :=
        FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
      have hZ_fd : FiniteDimensional ℝ Z := Module.Finite.map Z_sub Y.subtype
      have hZ_neg : Z.IsNegDefOn Q := hY.mono (by rintro _ ⟨y, _, rfl⟩; exact y.property)
      have hZ_rank : Module.finrank ℝ Z = n + 1 := by
        rw [Submodule.finrank_map_subtype_eq]
        simpa using finrank_span_eq_card hf_li
      have hle : ((n + 1 : ℕ) : ℕ∞) ≤
          ⨆ (W : Submodule ℝ V) (_ : FiniteDimensional ℝ W) (_ : W.IsNegDefOn Q),
            (Module.finrank ℝ W : ℕ∞) := by
        rw [← hZ_rank]
        exact le_iSup₂_of_le Z hZ_fd (le_iSup_of_le hZ_neg le_rfl)
      exact (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self n)).trans_le hle
  · refine iSup₂_le fun Y _ ↦ iSup_le fun hY ↦ ?_
    have hrank_eq : (Module.finrank ℝ Y : ℕ∞) = (Module.rank ℝ Y).toENat := by
      rw [← Module.finrank_eq_rank ℝ Y, Cardinal.toENat_nat]
    rw [hrank_eq]
    exact le_iSup₂_of_le Y hY le_rfl

/-- Every finite-dimensional $Q$-negative-definite subspace bounds `enatMorseIndex Q` below by its
`Module.finrank`. -/
theorem finrank_le_enatMorseIndex_of_isNegDefOn {Q : V → ℝ} {Y : Submodule ℝ V}
    [FiniteDimensional ℝ Y] (hY : Y.IsNegDefOn Q) :
    (Module.finrank ℝ Y : ℕ∞) ≤ enatMorseIndex Q := by
  rw [enatMorseIndex_eq_iSup_finrank]
  exact le_iSup₂_of_le Y inferInstance (le_iSup_of_le hY le_rfl)

/-- Upper-bound criterion for `enatMorseIndex Q` in terms of finite-dimensional
$Q$-negative-definite subspaces. -/
theorem enatMorseIndex_le_iff {Q : V → ℝ} {m : ℕ∞} :
    enatMorseIndex Q ≤ m ↔
      ∀ (Y : Submodule ℝ V) [FiniteDimensional ℝ Y], Y.IsNegDefOn Q →
        (Module.finrank ℝ Y : ℕ∞) ≤ m := by
  rw [enatMorseIndex_eq_iSup_finrank]
  simp only [iSup_le_iff]

/-- General zero-index characterization for arbitrary functionals $Q : V \to \mathbb{R}$:
`enatMorseIndex Q = 0` holds if and only if no nonzero vector spans a $Q$-negative-definite line. -/
theorem enatMorseIndex_eq_zero_iff_forall_span_not_neg {Q : V → ℝ} :
    enatMorseIndex Q = 0 ↔ ∀ v : V, v ≠ 0 → ∃ r : ℝ, r ≠ 0 ∧ 0 ≤ Q (r • v) := by
  rw [← nonpos_iff_eq_zero, enatMorseIndex_le_iff]
  constructor
  · intro h v hv
    by_contra! hneg
    let Y : Submodule ℝ V := Submodule.span ℝ ({v} : Set V)
    have hY_neg : Y.IsNegDefOn Q := by
      rw [isNegDefOn_iff]
      intro y hy hy_ne
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
      exact hneg r fun hr0 ↦ hy_ne (by simp [hr0])
    have h0 := h Y hY_neg
    rw [finrank_span_singleton hv] at h0
    exact absurd h0 (by simp)
  · intro h Y _ hY
    have hbot : Y = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro y hy
      by_contra hy_ne
      obtain ⟨r, hr_ne, hQ_nn⟩ := h y hy_ne
      have hQ_lt := hY (r • y) (Y.smul_mem r hy) (smul_ne_zero hr_ne hy_ne)
      linarith
    subst hbot
    simp

/-- Nonnegativity $0 \le Q(v)$ for all $v \neq 0$ implies `enatMorseIndex Q = 0` for any
functional $Q : V \to \mathbb{R}$. -/
theorem enatMorseIndex_eq_zero_of_nonneg {Q : V → ℝ} (h : ∀ v : V, v ≠ 0 → 0 ≤ Q v) :
    enatMorseIndex Q = 0 :=
  enatMorseIndex_eq_zero_iff_forall_span_not_neg.mpr fun v hv ↦
    ⟨1, one_ne_zero, by simpa using h v hv⟩

/-- For any functional $Q : V \to \mathbb{R}$ satisfying $Q(r \cdot v) = r^2 Q(v)$ for all nonzero
scalars $r \neq 0$, `enatMorseIndex Q = 0` holds if and only if $0 \le Q(v)$ for all $v \neq 0$. -/
theorem enatMorseIndex_eq_zero_iff {Q : V → ℝ}
    (h2hom : ∀ (r : ℝ), r ≠ 0 → ∀ v : V, Q (r • v) = r ^ 2 * Q v) :
    enatMorseIndex Q = 0 ↔ ∀ v : V, v ≠ 0 → 0 ≤ Q v := by
  rw [enatMorseIndex_eq_zero_iff_forall_span_not_neg]
  refine forall₂_congr fun v _ ↦ ⟨fun ⟨r, hr, hQ⟩ ↦ ?_, fun hv ↦ ⟨1, one_ne_zero, by simpa⟩⟩
  rw [h2hom r hr v] at hQ
  exact nonneg_of_mul_nonneg_right hQ (sq_pos_of_ne_zero hr)

/-- If $u \neq 0$ satisfies $Q(u) < 0$ and $Q(r \cdot u) = r^2 Q(u)$ for $r \neq 0$, then
$1 \le \mathrm{Ind}_{\mathbb{N}_\infty}(Q)$. -/
theorem one_le_enatMorseIndex_of_neg {Q : V → ℝ} {u : V}
    (h2hom : ∀ (r : ℝ), r ≠ 0 → Q (r • u) = r ^ 2 * Q u)
    (hu : u ≠ 0) (hQu : Q u < 0) :
    1 ≤ enatMorseIndex Q := by
  let Y : Submodule ℝ V := Submodule.span ℝ ({u} : Set V)
  have hY_neg : Y.IsNegDefOn Q := by
    rw [isNegDefOn_iff]
    intro y hy hy_ne
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
    have hr : r ≠ 0 := fun hr0 ↦ hy_ne (by simp [hr0])
    rw [h2hom r hr]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hr) hQu
  have hle := finrank_le_enatMorseIndex_of_isNegDefOn hY_neg
  rwa [finrank_span_singleton hu, Nat.cast_one] at hle

/-- Subspace monotonicity of `Submodule.enatMorseIndex`: restricting $Q$ to any linear subspace
$W \le V$ does not increase the variational Morse index. -/
theorem enatMorseIndex_comp_subtype_le (Q : V → ℝ) (W : Submodule ℝ V) :
    enatMorseIndex (Q ∘ W.subtype) ≤ enatMorseIndex Q := by
  refine iSup₂_le fun Y hY ↦ ?_
  let YW : Submodule ℝ V := Y.map W.subtype
  have hYW_neg : YW.IsNegDefOn Q := by
    rw [isNegDefOn_iff]
    rintro _ ⟨y, hy, rfl⟩ hy_ne
    exact hY y hy fun h0 ↦ hy_ne (by simp [h0])
  have hrank : Module.rank ℝ YW = Module.rank ℝ Y :=
    (Submodule.equivMapOfInjective W.subtype Subtype.val_injective Y).symm.rank_eq
  rw [← hrank]
  exact le_iSup₂_of_le YW hYW_neg le_rfl

private theorem enatMorseIndex_comp_linearEquiv_le {A B : Type*}
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    (R : B → ℝ) (f : A ≃ₗ[ℝ] B) :
    enatMorseIndex (R ∘ f) ≤ enatMorseIndex R := by
  rw [enatMorseIndex_le_iff]
  intro Y _ hY
  let Y' : Submodule ℝ B := Y.map f.toLinearMap
  have hY'_fd : FiniteDimensional ℝ Y' := Module.Finite.map Y f.toLinearMap
  have hY'_neg : Y'.IsNegDefOn R := by
    rw [isNegDefOn_iff]
    rintro _ ⟨y, hy, rfl⟩ hy_ne
    exact hY y hy fun h0 ↦ hy_ne (by simp [h0])
  have hrank : Module.finrank ℝ Y' = Module.finrank ℝ Y :=
    (Submodule.equivMapOfInjective f.toLinearMap f.injective Y).symm.finrank_eq
  rw [← hrank]
  exact finrank_le_enatMorseIndex_of_isNegDefOn hY'_neg

/-- Invariance of `Submodule.enatMorseIndex` under linear equivalences $e : W_{\mathrm{sp}}
\simeq_{\mathbb{R}} V$. -/
@[simp, grind =]
theorem enatMorseIndex_comp_linearEquiv {W_sp : Type*} [AddCommGroup W_sp] [Module ℝ W_sp]
    (Q : V → ℝ) (e : W_sp ≃ₗ[ℝ] V) :
    enatMorseIndex (Q ∘ e) = enatMorseIndex Q := by
  refine le_antisymm (enatMorseIndex_comp_linearEquiv_le Q e) ?_
  have heq : (Q ∘ e) ∘ e.symm = Q := funext fun v ↦ congrArg Q (e.apply_symm_apply v)
  simpa [heq] using enatMorseIndex_comp_linearEquiv_le (Q ∘ e) e.symm

/-- Codimension-one hyperplane bound for `Submodule.enatMorseIndex`: for any real linear functional
$\Lambda : V \to_{\mathbb{R}} \mathbb{R}$,
$\mathrm{Ind}_{\mathbb{N}_\infty}(Q) \le
\mathrm{Ind}_{\mathbb{N}_\infty}(Q|_{\ker \Lambda}) + 1$. -/
theorem enatMorseIndex_le_ker_add_one (Q : V → ℝ) (Λ : V →ₗ[ℝ] ℝ) :
    enatMorseIndex Q ≤ enatMorseIndex (Q ∘ (LinearMap.ker Λ).subtype) + 1 := by
  rw [enatMorseIndex_le_iff]
  intro Y _ hY
  let f : Y →ₗ[ℝ] ℝ := Λ.comp Y.subtype
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hrange_le : Module.finrank ℝ (LinearMap.range f) ≤ 1 := by
    simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range f)
  let g : LinearMap.ker f →ₗ[ℝ] LinearMap.ker Λ :=
    { toFun := fun y ↦ ⟨(y.val : V), y.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hg_inj : Function.Injective g := fun x y hxy ↦ by
    have hval : (x.val : V) = (y.val : V) := congrArg (fun z : LinearMap.ker Λ ↦ (z : V)) hxy
    exact Subtype.ext (Subtype.ext hval)
  let K_sub : Submodule ℝ (LinearMap.ker Λ) := LinearMap.range g
  have hK_fd : FiniteDimensional ℝ K_sub := LinearMap.finiteDimensional_range g
  have hK_rank : Module.finrank ℝ K_sub = Module.finrank ℝ (LinearMap.ker f) :=
    (LinearEquiv.ofInjective g hg_inj).symm.finrank_eq
  have hK_neg : K_sub.IsNegDefOn (Q ∘ (LinearMap.ker Λ).subtype) := by
    rw [isNegDefOn_iff]
    rintro _ ⟨y, rfl⟩ hy_ne
    have hyV_ne : (y.val : V) ≠ 0 := fun h0 ↦ hy_ne (Subtype.ext h0)
    exact hY (y.val : V) y.val.property hyV_ne
  have hle_ker : (Module.finrank ℝ (LinearMap.ker f) : ℕ∞) ≤
      enatMorseIndex (Q ∘ (LinearMap.ker Λ).subtype) := by
    rw [← hK_rank]
    exact finrank_le_enatMorseIndex_of_isNegDefOn hK_neg
  have hle_add : Module.finrank ℝ Y ≤ Module.finrank ℝ (LinearMap.ker f) + 1 := by omega
  calc (Module.finrank ℝ Y : ℕ∞)
      ≤ ((Module.finrank ℝ (LinearMap.ker f) + 1 : ℕ) : ℕ∞) :=
        ENat.natCast_le_natCast.mpr hle_add
    _ = (Module.finrank ℝ (LinearMap.ker f) : ℕ∞) + 1 := by push_cast; rfl
    _ ≤ enatMorseIndex (Q ∘ (LinearMap.ker Λ).subtype) + 1 := add_le_add_left hle_ker 1

/-- Exact Morse-index-one criterion: if $Q(r \cdot u) = r^2 Q(u)$ for $r \neq 0$, $u \neq 0$
satisfies $Q(u) < 0$, and $0 \le Q(\psi)$ for every nonzero $\psi \in \ker \Lambda$ of a linear
functional $\Lambda : V \to_{\mathbb{R}} \mathbb{R}$, then `enatMorseIndex Q = 1`. -/
theorem enatMorseIndex_eq_one_of_neg_and_nonneg_on_ker {Q : V → ℝ} {u : V}
    (h2hom : ∀ (r : ℝ), r ≠ 0 → Q (r • u) = r ^ 2 * Q u)
    (hu : u ≠ 0) (hQu : Q u < 0)
    (Λ : V →ₗ[ℝ] ℝ) (hker : ∀ ψ ∈ LinearMap.ker Λ, ψ ≠ 0 → 0 ≤ Q ψ) :
    enatMorseIndex Q = 1 := by
  have hge : 1 ≤ enatMorseIndex Q := one_le_enatMorseIndex_of_neg h2hom hu hQu
  have hker0 : enatMorseIndex (Q ∘ (LinearMap.ker Λ).subtype) = 0 :=
    enatMorseIndex_eq_zero_of_nonneg fun ψ hψ ↦
      hker ψ.val ψ.property (fun h0 ↦ hψ (Subtype.ext h0))
  have hle := enatMorseIndex_le_ker_add_one Q Λ
  rw [hker0, zero_add] at hle
  exact le_antisymm hle hge

end AddCommGroup

section NormedSpace

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- Norm-dense subspace invariance of `Submodule.enatMorseIndex`: if $Q : V \to \mathbb{R}$ is
continuous on a seminormed real vector space $V$ and positively $2$-homogeneous
($Q(t \cdot v) = t^2 Q(v)$ for $t > 0$), and $W \le V$ is norm-dense, then
$\mathrm{Ind}_{\mathbb{N}_\infty}(Q|_W) = \mathrm{Ind}_{\mathbb{N}_\infty}(Q)$. -/
theorem enatMorseIndex_comp_subtype_eq_of_dense {Q : V → ℝ} (hQ_cont : Continuous Q)
    (h2hom : ∀ (t : ℝ), 0 < t → ∀ v : V, Q (t • v) = t ^ 2 * Q v)
    {W : Submodule ℝ V} (hW : Dense (W : Set V)) :
    enatMorseIndex (Q ∘ W.subtype) = enatMorseIndex Q := by
  apply le_antisymm (enatMorseIndex_comp_subtype_le Q W)
  rw [enatMorseIndex_le_iff]
  intro Y _ hY
  set k := Module.finrank ℝ Y with hk_def
  rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
  · rw [hk0]; exact bot_le
  · have : NeZero k := ⟨hk_pos.ne'⟩
    let b : Module.Basis (Fin k) ℝ Y := (Module.finBasis ℝ Y).reindex (finCongr hk_def.symm)
    let bV : Fin k → V := fun i ↦ (b i : V)
    let F : (Fin k → ℝ) × (Fin k → V) → V := fun p ↦ ∑ i : Fin k, p.1 i • p.2 i
    have hF_cont : Continuous F := by fun_prop
    have hQF_cont : Continuous (Q ∘ F) := hQ_cont.comp hF_cont
    let S : Set (Fin k → ℝ) := Metric.sphere 0 1
    have hS_comp : IsCompact S := isCompact_sphere 0 1
    have hsub : S ×ˢ ({bV} : Set (Fin k → V)) ⊆ (Q ∘ F) ⁻¹' Set.Iio 0 := by
      rintro ⟨a, z⟩ ⟨ha, hz⟩
      rw [Set.mem_singleton_iff] at hz
      subst hz
      change Q (∑ i : Fin k, a i • (b i : V)) < 0
      have hmem : (∑ i : Fin k, a i • (b i : V)) = (b.equivFun.symm a : V) := by
        simp [Module.Basis.equivFun_symm_apply]
      rw [hmem]
      refine hY _ (b.equivFun.symm a).property fun h0 ↦ ?_
      have h0' : b.equivFun.symm a = 0 := Subtype.ext h0
      have ha0 : a = 0 := b.equivFun.symm.injective (h0'.trans (map_zero _).symm)
      simp [S, ha0] at ha
    obtain ⟨U_S, U_Z, _, hUZ_open, hS_U, hbV_UZ, hprod⟩ :=
      generalized_tube_lemma hS_comp isCompact_singleton (isOpen_Iio.preimage hQF_cont) hsub
    rw [Set.singleton_subset_iff] at hbV_UZ
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hUZ_open bV hbV_UZ
    have hw_ex : ∀ i : Fin k, ∃ w : W, ‖(w : V) - bV i‖ < δ := fun i ↦ by
      obtain ⟨v, hvW, hv_dist⟩ := Metric.mem_closure_iff.mp (hW (bV i)) δ hδ_pos
      refine ⟨⟨v, hvW⟩, ?_⟩
      simpa [dist_eq_norm, norm_sub_rev] using hv_dist
    choose w hw_dist using hw_ex
    let wV : Fin k → V := fun i ↦ (w i : V)
    have hwV_mem : wV ∈ U_Z := by
      apply hball
      rw [Metric.mem_ball, dist_pi_lt_iff hδ_pos]
      intro i
      simpa [dist_eq_norm] using hw_dist i
    have hQ_sphere : ∀ a ∈ S, Q (∑ i : Fin k, a i • (w i : V)) < 0 := fun a ha ↦
      hprod (Set.mk_mem_prod (hS_U ha) hwV_mem)
    let Ψ : (Fin k → ℝ) →ₗ[ℝ] W := Fintype.linearCombination ℝ w
    have hΨ_coe : ∀ a : Fin k → ℝ, W.subtype (Ψ a) = ∑ i : Fin k, a i • (w i : V) := fun a ↦ by
      simp [Ψ, Fintype.linearCombination_apply]
    have hQ0 : Q 0 = 0 := by
      have h1 := h2hom (1 / 2) (by positivity) 0
      rw [smul_zero] at h1
      linarith
    have hΨ_neg : ∀ a : Fin k → ℝ, a ≠ 0 → Q (W.subtype (Ψ a)) < 0 := fun a ha ↦ by
      have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
      have hmem : (‖a‖⁻¹ • a) ∈ S := by simp [S, norm_smul, inv_mul_cancel₀ ha_pos.ne']
      have hscale : W.subtype (Ψ a) = ‖a‖ • W.subtype (Ψ (‖a‖⁻¹ • a)) := by
        rw [← map_smul, ← map_smul, smul_smul, mul_inv_cancel₀ ha_pos.ne', one_smul]
      rw [hscale, h2hom ‖a‖ ha_pos, hΨ_coe]
      exact mul_neg_of_pos_of_neg (sq_pos_of_pos ha_pos) (hQ_sphere _ hmem)
    have hΨ_inj : Function.Injective Ψ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro a ha
      by_contra ha_ne
      have hneg := hΨ_neg a ha_ne
      rw [LinearMap.mem_ker.mp ha, map_zero, hQ0] at hneg
      exact lt_irrefl 0 hneg
    let Z_W : Submodule ℝ W := LinearMap.range Ψ
    have hZW_fd : FiniteDimensional ℝ Z_W := LinearMap.finiteDimensional_range Ψ
    have hZW_rank : Module.finrank ℝ Z_W = k := by
      rw [← (LinearEquiv.ofInjective Ψ hΨ_inj).finrank_eq, Module.finrank_fin_fun ℝ]
    have hZW_neg : Z_W.IsNegDefOn (Q ∘ W.subtype) := by
      rw [isNegDefOn_iff]
      rintro _ ⟨a, rfl⟩ hw_ne
      exact hΨ_neg a fun ha0 ↦ hw_ne (by simp [ha0])
    rw [← hZW_rank]
    exact finrank_le_enatMorseIndex_of_isNegDefOn hZW_neg

end NormedSpace

/-! ### Non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section EuclideanWitnesses

/-- Non-vacuity and separation witnesses on the `[Nontrivial]` carrier `EuclideanSpace ℝ (Fin 2)`
exhibiting both `IsNegDefOn` and `¬ IsNegDefOn`, together with quadratic forms whose
`enatMorseIndex` equals `0`, `1`, and `2`. -/
theorem exists_euclideanSpace_fin_two_enatMorseIndex_zero_one_two :
    let Q₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 ^ 2 + x 1 ^ 2
    let Q₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ - x 0 ^ 2 + x 1 ^ 2
    let Q₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ - x 0 ^ 2 - x 1 ^ 2
    (∃ Y : Submodule ℝ (EuclideanSpace ℝ (Fin 2)), Y ≠ ⊥ ∧ Y.IsNegDefOn Q₁) ∧
    (∃ Y : Submodule ℝ (EuclideanSpace ℝ (Fin 2)), ¬ Y.IsNegDefOn Q₁) ∧
    enatMorseIndex Q₀ = 0 ∧
    enatMorseIndex Q₁ = 1 ∧
    enatMorseIndex Q₂ = 2 := by
  intro Q₀ Q₁ Q₂
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀_0 : e₀ 0 = 1 := by simp [e₀]
  have he₀_1 : e₀ 1 = 0 := by simp [e₀]
  have he₁_0 : e₁ 0 = 0 := by simp [e₁]
  have he₁_1 : e₁ 1 = 1 := by simp [e₁]
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by have h0 := he₀_0; rw [h] at h0; simp at h0
  have he₁_ne : e₁ ≠ 0 := fun h ↦ by have h1 := he₁_1; rw [h] at h1; simp at h1
  have hQ₁_e₀ : Q₁ e₀ = -1 := by dsimp [Q₁]; rw [he₀_0, he₀_1]; norm_num
  have hQ₁_e₁ : Q₁ e₁ = 1 := by dsimp [Q₁]; rw [he₁_0, he₁_1]; norm_num
  have h2hom₁ : ∀ (r : ℝ), r ≠ 0 → ∀ v : EuclideanSpace ℝ (Fin 2), Q₁ (r • v) = r ^ 2 * Q₁ v := by
    intro r _ v
    change -((r • v) 0) ^ 2 + ((r • v) 1) ^ 2 = r ^ 2 * (- (v 0) ^ 2 + (v 1) ^ 2)
    have h0 : (r • v) 0 = r * v 0 := rfl
    have h1 : (r • v) 1 = r * v 1 := rfl
    rw [h0, h1]; ring
  have hpos_wit : ∃ Y : Submodule ℝ (EuclideanSpace ℝ (Fin 2)), Y ≠ ⊥ ∧ Y.IsNegDefOn Q₁ := by
    refine ⟨Submodule.span ℝ ({e₀} : Set (EuclideanSpace ℝ (Fin 2))), ?_, ?_⟩
    · intro hbot
      have hmem : e₀ ∈ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) :=
        hbot ▸ Submodule.mem_span_singleton_self e₀
      exact he₀_ne ((Submodule.mem_bot ℝ).mp hmem)
    · rw [isNegDefOn_iff]
      intro y hy hy_ne
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
      have hr : r ≠ 0 := fun hr0 ↦ hy_ne (by simp [hr0])
      rw [h2hom₁ r hr e₀, hQ₁_e₀]
      linarith [sq_pos_of_ne_zero hr]
  have hneg_wit : ∃ Y : Submodule ℝ (EuclideanSpace ℝ (Fin 2)), ¬ Y.IsNegDefOn Q₁ :=
    ⟨⊤, fun htop ↦ by linarith [htop e₁ Submodule.mem_top he₁_ne]⟩
  have hind₀ : enatMorseIndex Q₀ = 0 :=
    enatMorseIndex_eq_zero_of_nonneg fun v _ ↦ by dsimp [Q₀]; positivity
  let Λ₀ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hind₁ : enatMorseIndex Q₁ = 1 := by
    refine enatMorseIndex_eq_one_of_neg_and_nonneg_on_ker (fun r hr ↦ h2hom₁ r hr e₀)
      he₀_ne (by linarith) Λ₀ ?_
    intro ψ hψ _
    have hψ0 : ψ 0 = 0 := hψ
    dsimp [Q₁]; rw [hψ0]; positivity
  have hind₂ : enatMorseIndex Q₂ = 2 := by
    apply le_antisymm
    · rw [enatMorseIndex_le_iff]
      intro Y _ _
      have hle : Module.finrank ℝ Y ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) :=
        Submodule.finrank_le Y
      rw [finrank_euclideanSpace_fin] at hle
      exact_mod_cast hle
    · have htop_neg : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))).IsNegDefOn Q₂ := by
        rw [isNegDefOn_iff]
        intro y _ hy_ne
        have hsq_pos : 0 < y 0 ^ 2 + y 1 ^ 2 := by
          by_contra! hle
          have hy0 : y 0 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
          have hy1 : y 1 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
          apply hy_ne
          ext i; fin_cases i <;> simp [hy0, hy1]
        dsimp [Q₂]; linarith
      have hle := finrank_le_enatMorseIndex_of_isNegDefOn htop_neg
      rwa [finrank_top, finrank_euclideanSpace_fin, Nat.cast_ofNat] at hle
  exact ⟨hpos_wit, hneg_wit, hind₀, hind₁, hind₂⟩

end EuclideanWitnesses

end Submodule

namespace MeasureTheory

open Set Filter
open scoped Topology NNReal ENNReal

/-! ### One-dimensional $W^{2,\infty}$ ODE strong minimum principle and boundary Hopf lemma -/

/-- Predicate asserting that $w : \mathbb{R} \to \mathbb{R}$ is a strong $W^{2,\infty}$ solution of
$-w'' = g$ on $[a, b]$ ($a < b$) with Lipschitz first derivative $w'$ and essentially bounded
source $g \in L^\infty(a, b)$. -/
def IsStrongSecondOrderODEOn (w w' g : ℝ → ℝ) (a b : ℝ) : Prop :=
  a < b ∧ ContinuousOn w (Icc a b) ∧ (∃ K : ℝ≥0, LipschitzOnWith K w' (Icc a b)) ∧
    MemLp g ⊤ (volume.restrict (Ioo a b)) ∧
    (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → w t - w s = ∫ τ in s..t, w' τ) ∧
    (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → w' t - w' s = - ∫ τ in s..t, g τ)

/-- Definitional equality expanding `MeasureTheory.IsStrongSecondOrderODEOn w w' g a b` into
$a < b$, continuity of $w$, Lipschitz regularity of $w'$, $g \in L^\infty(a, b)$, and both
fundamental-theorem integral identities on $[a, b]$. -/
theorem isStrongSecondOrderODEOn_def (w w' g : ℝ → ℝ) (a b : ℝ) :
    IsStrongSecondOrderODEOn w w' g a b =
      (a < b ∧ ContinuousOn w (Icc a b) ∧ (∃ K : ℝ≥0, LipschitzOnWith K w' (Icc a b)) ∧
        MemLp g ⊤ (volume.restrict (Ioo a b)) ∧
        (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → w t - w s = ∫ τ in s..t, w' τ) ∧
        (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → w' t - w' s = - ∫ τ in s..t, g τ)) := rfl

/-- Equivalence characterization of `MeasureTheory.IsStrongSecondOrderODEOn w w' g a b` in terms of
$a < b$, continuity of $w$, Lipschitz regularity of $w'$, $g \in L^\infty(a, b)$, and both
fundamental-theorem integral identities on $[a, b]$. -/
@[grind =]
theorem isStrongSecondOrderODEOn_iff {w w' g : ℝ → ℝ} {a b : ℝ} :
    IsStrongSecondOrderODEOn w w' g a b ↔
      a < b ∧ ContinuousOn w (Icc a b) ∧ (∃ K : ℝ≥0, LipschitzOnWith K w' (Icc a b)) ∧
        MemLp g ⊤ (volume.restrict (Ioo a b)) ∧
        (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → w t - w s = ∫ τ in s..t, w' τ) ∧
        (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → w' t - w' s = - ∫ τ in s..t, g τ) := Iff.rfl

/-- Every `IsStrongSecondOrderODEOn w w' g a b` solution has derivative `w' t` within `Set.Icc a b`
at every point $t \in [a, b]$ (including one-sided derivatives at $a$ and $b$). -/
theorem IsStrongSecondOrderODEOn.hasDerivWithinAt_Icc
    {w w' g : ℝ → ℝ} {a b : ℝ} (h : IsStrongSecondOrderODEOn w w' g a b) :
    ∀ t ∈ Icc a b, HasDerivWithinAt w (w' t) (Icc a b) t := by
  rcases h with ⟨hab, _, ⟨_, hw'_lip⟩, _, hw_ftc, _⟩
  have hw'_cont : ContinuousOn w' (Icc a b) := hw'_lip.continuousOn
  intro t ht
  let _ : Fact (t ∈ Icc a b) := ⟨ht⟩
  have h_eq : (fun x ↦ w a + ∫ τ in a..x, w' τ) =ᶠ[𝓝[Icc a b] t] w := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    linarith [hw_ftc a ⟨le_rfl, hab.le⟩ x hx hx.1]
  have hint : IntervalIntegrable w' volume a t :=
    (hw'_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hd_int : HasDerivWithinAt (fun x ↦ ∫ τ in a..x, w' τ) (w' t) (Icc a b) t :=
    intervalIntegral.integral_hasDerivWithinAt_right hint
      (hw'_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      (hw'_cont t ht)
  exact (hd_int.const_add (w a)).congr_of_eventuallyEq_of_mem h_eq.symm ht

/-- Every `IsStrongSecondOrderODEOn w w' g a b` solution has two-sided derivative `w' t` at every
interior point $t \in (a, b)$. -/
theorem IsStrongSecondOrderODEOn.hasDerivAt_Ioo
    {w w' g : ℝ → ℝ} {a b : ℝ} (h : IsStrongSecondOrderODEOn w w' g a b) :
    ∀ t ∈ Ioo a b, HasDerivAt w (w' t) t :=
  fun t ht ↦ (h.hasDerivWithinAt_Icc t (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

/-- Within-interval derivative evaluation `derivWithin w (Icc a b) t = w' t` for any
`IsStrongSecondOrderODEOn` solution on $[a, b]$. -/
theorem IsStrongSecondOrderODEOn.derivWithin_Icc
    {w w' g : ℝ → ℝ} {a b : ℝ} (h : IsStrongSecondOrderODEOn w w' g a b)
    {t : ℝ} (ht : t ∈ Icc a b) :
    derivWithin w (Icc a b) t = w' t :=
  (h.hasDerivWithinAt_Icc t ht).derivWithin (uniqueDiffOn_Icc h.1 t ht)

private lemma measurePreserving_reflect_Ioo (a b : ℝ) :
    MeasurePreserving (fun t ↦ a + b - t) (volume.restrict (Ioo a b))
      (volume.restrict (Ioo a b)) := by
  have h_inv_Ioo : (fun t ↦ a + b - t) ⁻¹' Ioo a b = Ioo a b := by
    ext t; simp only [mem_preimage, mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  simpa only [h_inv_Ioo] using
    ((volume : Measure ℝ).measurePreserving_sub_left (a + b)).restrict_preimage
      (s := Ioo a b) measurableSet_Ioo

private lemma isStrongSecondOrderODEOn_reflect
    {w w' g : ℝ → ℝ} {a b : ℝ} (h : IsStrongSecondOrderODEOn w w' g a b) :
    IsStrongSecondOrderODEOn (fun t ↦ w (a + b - t)) (fun t ↦ -w' (a + b - t))
      (fun t ↦ g (a + b - t)) a b := by
  rcases h with ⟨hab, hw_cont, ⟨K, hw'_lip⟩, hg_mem, hw_ftc, hw'_ftc⟩
  have hmap_Icc : MapsTo (fun t ↦ a + b - t) (Icc a b) (Icc a b) :=
    fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨hab, hw_cont.comp (by fun_prop) hmap_Icc,
    ⟨K, fun x hx y hy ↦ ?_⟩, hg_mem.comp_measurePreserving (measurePreserving_reflect_Ioo a b),
    ?_, ?_⟩
  · rw [edist_dist, edist_dist, dist_neg_neg]
    have hxy : dist (a + b - x) (a + b - y) = dist x y := by
      rw [Real.dist_eq, Real.dist_eq, show (a + b - x) - (a + b - y) = -(x - y) by ring, abs_neg]
    rw [← hxy, ← edist_dist, ← edist_dist]
    exact hw'_lip (hmap_Icc hx) (hmap_Icc hy)
  · intro s hs t ht hst
    have h1 := hw_ftc (a + b - t) (hmap_Icc ht) (a + b - s) (hmap_Icc hs) (by linarith)
    have hint := intervalIntegral.integral_comp_sub_left (fun τ ↦ w' τ) (a + b) (a := s) (b := t)
    rw [intervalIntegral.integral_neg, hint]
    linarith
  · intro s hs t ht hst
    have h1 := hw'_ftc (a + b - t) (hmap_Icc ht) (a + b - s) (hmap_Icc hs) (by linarith)
    have hint := intervalIntegral.integral_comp_sub_left (fun τ ↦ g τ) (a + b) (a := s) (b := t)
    rw [hint]
    linarith

private lemma deriv_sub_le_integral_mul_of_ode
    {w w' g : ℝ → ℝ} {a b M : ℝ} (h : IsStrongSecondOrderODEOn w w' g a b)
    (hae_bound : ∀ᵐ t ∂(volume.restrict (Ioo a b)), -g t ≤ M * w t)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    w' t - w' s ≤ ∫ τ in Ioc s t, M * w τ := by
  have hg_int_Ioo : IntegrableOn g (Ioo a b) volume := by
    let _ : Fact (volume (Ioo a b) < ⊤) := ⟨measure_Ioo_lt_top⟩
    exact h.2.2.2.1.integrable le_top
  have hftc := h.2.2.2.2.2 s hs t ht hst
  rw [intervalIntegral.integral_of_le hst, ← integral_neg] at hftc
  have hsub_set : Ioc s t \ {b} ⊆ Ioo a b := fun x ⟨⟨hxs, hxt⟩, hxb⟩ ↦
    ⟨lt_of_le_of_lt hs.1 hxs, lt_of_le_of_ne (hxt.trans ht.2) hxb⟩
  have hae_eq : (Ioc s t : Set ℝ) =ᵐ[volume] Ioc s t \ {b} :=
    (sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (measure_singleton b))).symm
  have hint_neg_g : IntegrableOn (fun τ ↦ -g τ) (Ioc s t) volume :=
    (hg_int_Ioo.neg.mono_set hsub_set).congr_set_ae hae_eq
  have hint_Mw : IntegrableOn (fun τ ↦ M * w τ) (Ioc s t) volume :=
    (((h.2.1.mono (Icc_subset_Icc hs.1 ht.2)).const_mul M).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  have hae_Ioc : ∀ᵐ τ ∂(volume.restrict (Ioc s t)), -g τ ≤ M * w τ :=
    (Measure.restrict_congr_set hae_eq).symm ▸
      ae_restrict_of_ae_restrict_of_subset hsub_set hae_bound
  rw [hftc]
  exact integral_mono_ae hint_neg_g hint_Mw hae_Ioc

private lemma eq_zero_right_of_ode
    {w w' g : ℝ → ℝ} {a b M : ℝ} (h : IsStrongSecondOrderODEOn w w' g a b)
    (hw_nn : ∀ t ∈ Icc a b, 0 ≤ w t) (hM_nn : 0 ≤ M)
    (hae_bound : ∀ᵐ t ∂(volume.restrict (Ioo a b)), -g t ≤ M * w t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ico a b) (hw₀ : w t₀ = 0) (hw'₀ : w' t₀ ≤ 0)
    {t : ℝ} (ht : t ∈ Icc t₀ b) : w t = 0 := by
  obtain ⟨_, hw'_lip⟩ := h.2.2.1
  have hw'_cont : ContinuousOn w' (Icc a b) := hw'_lip.continuousOn
  set δ := 1 / Real.sqrt (2 * M + 4)
  have h2M4_pos : 0 < 2 * M + 4 := by positivity
  have hδ_pos : 0 < δ := by positivity
  have hMδ2 : M * δ ^ 2 ≤ 1 / 2 := by
    have hsq : δ ^ 2 = 1 / (2 * M + 4) := by
      dsimp [δ]; rw [div_pow, one_pow, Real.sq_sqrt h2M4_pos.le]
    rw [hsq, mul_one_div, div_le_div_iff₀ h2M4_pos zero_lt_two]
    linarith
  have hstep : ∀ s ∈ Ico a b, w s = 0 → w' s ≤ 0 →
      ∀ x ∈ Icc s (min b (s + δ)), w x = 0 ∧ w' x = 0 := by
    intro s hs hws hw's
    let r := min b (s + δ)
    have hsr_lt : s < r := lt_min hs.2 (by linarith)
    have hs_Icc : s ∈ Icc a b := Ico_subset_Icc_self hs
    have hr_Icc : r ∈ Icc a b := ⟨hs.1.trans hsr_lt.le, min_le_left _ _⟩
    obtain ⟨t_m, ht_m, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨s, le_rfl, hsr_lt.le⟩
      (h.2.1.mono (Icc_subset_Icc hs.1 hr_Icc.2))
    set A := w t_m
    have htm_Icc : t_m ∈ Icc a b := ⟨hs.1.trans ht_m.1, ht_m.2.trans hr_Icc.2⟩
    have hA_nn : 0 ≤ A := hw_nn t_m htm_Icc
    have hw'_le : ∀ u ∈ Icc s r, w' u ≤ M * δ * A := fun u hu ↦ by
      have hu_Icc : u ∈ Icc a b := ⟨hs.1.trans hu.1, hu.2.trans hr_Icc.2⟩
      have h1 := deriv_sub_le_integral_mul_of_ode h hae_bound hs_Icc hu_Icc hu.1
      have hint_Mw : IntegrableOn (fun τ ↦ M * w τ) (Ioc s u) volume :=
        (((h.2.1.mono (Icc_subset_Icc hs.1 hu_Icc.2)).const_mul M).integrableOn_Icc).mono_set
          Ioc_subset_Icc_self
      have h2 := setIntegral_mono_on hint_Mw (integrableOn_const measure_Ioc_lt_top.ne)
        measurableSet_Ioc fun τ hτ ↦ mul_le_mul_of_nonneg_left
          (hmax ⟨hτ.1.le, hτ.2.trans hu.2⟩) hM_nn
      rw [setIntegral_const, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hu.1), smul_eq_mul] at h2
      have hus : u - s ≤ δ := by linarith [hu.2, min_le_right b (s + δ)]
      have h4 : (u - s) * (M * A) ≤ M * δ * A :=
        (mul_le_mul_of_nonneg_right hus (mul_nonneg hM_nn hA_nn)).trans_eq (by ring)
      linarith
    have hA_le : A ≤ M * δ ^ 2 * A := by
      have hftc := h.2.2.2.2.1 s hs_Icc t_m htm_Icc ht_m.1
      rw [hws, sub_zero, intervalIntegral.integral_of_le ht_m.1] at hftc
      have hint_w' : IntegrableOn w' (Ioc s t_m) volume :=
        ((hw'_cont.mono (Icc_subset_Icc hs.1 htm_Icc.2)).integrableOn_Icc).mono_set
          Ioc_subset_Icc_self
      have hle := setIntegral_mono_on hint_w' (integrableOn_const measure_Ioc_lt_top.ne)
        measurableSet_Ioc fun τ hτ ↦ hw'_le τ ⟨hτ.1.le, hτ.2.trans ht_m.2⟩
      rw [setIntegral_const, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr ht_m.1), smul_eq_mul] at hle
      have htms : t_m - s ≤ δ := by linarith [ht_m.2, min_le_right b (s + δ)]
      have hmul : (t_m - s) * (M * δ * A) ≤ M * δ ^ 2 * A :=
        (mul_le_mul_of_nonneg_right htms (by positivity)).trans_eq (by ring)
      dsimp [A]; linarith
    have hA0 : A = 0 := by nlinarith [mul_le_mul_of_nonneg_right hMδ2 hA_nn]
    have hw0_on : ∀ x ∈ Icc s r, w x = 0 := fun x hx ↦
      le_antisymm ((hmax hx).trans_eq hA0) (hw_nn x ⟨hs.1.trans hx.1, hx.2.trans hr_Icc.2⟩)
    intro x hx
    refine ⟨hw0_on x hx, ?_⟩
    have hd_w := (h.hasDerivWithinAt_Icc x ⟨hs.1.trans hx.1, hx.2.trans hr_Icc.2⟩).mono
      (Icc_subset_Icc hs.1 hr_Icc.2)
    have hd_0 := (hasDerivWithinAt_const x (Icc s r) 0).congr hw0_on (hw0_on x hx)
    rw [← hd_w.derivWithin (uniqueDiffOn_Icc hsr_lt x hx),
      hd_0.derivWithin (uniqueDiffOn_Icc hsr_lt x hx)]
  have hind : ∀ n : ℕ, ∀ x ∈ Icc t₀ (min b (t₀ + n * δ)), w x = 0 ∧ w' x = 0 := by
    intro n
    induction n with
    | zero =>
      intro x hx
      rw [Nat.cast_zero, zero_mul, add_zero, min_eq_right ht₀.2.le] at hx
      rw [le_antisymm hx.2 hx.1]
      exact hstep t₀ ht₀ hw₀ hw'₀ t₀ ⟨le_rfl, le_min ht₀.2.le (by linarith)⟩
    | succ k ih =>
      intro x hx
      let rk := min b (t₀ + k * δ)
      by_cases hxrk : x ≤ rk
      · exact ih x ⟨hx.1, hxrk⟩
      · push Not at hxrk
        have hrk_lt_b : rk < b := lt_of_lt_of_le hxrk (hx.2.trans (min_le_left _ _))
        have htk_lt_b : t₀ + k * δ < b := by
          by_contra! hge; exact hrk_lt_b.ne (min_eq_left hge)
        have hrk_eq : rk = t₀ + k * δ := min_eq_right htk_lt_b.le
        have hrk_mem : rk ∈ Icc t₀ rk :=
          ⟨le_min ht₀.2.le (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hδ_pos.le]),
            le_rfl⟩
        obtain ⟨hwrk, hw'rk⟩ := ih rk hrk_mem
        refine hstep rk ⟨ht₀.1.trans hrk_mem.1, hrk_lt_b⟩ hwrk hw'rk.le x ⟨hxrk.le, hx.2.trans ?_⟩
        rw [show t₀ + ↑(k + 1) * δ = rk + δ by rw [hrk_eq]; push_cast; ring]
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - t₀) / δ)
  have hmin_b : min b (t₀ + n * δ) = b :=
    min_eq_left (by linarith [(div_lt_iff₀ hδ_pos).mp hn])
  rw [← hmin_b] at ht
  exact (hind n t ht).1

private lemma hopf_left_of_ode
    {w w' g : ℝ → ℝ} {a b M : ℝ} (h : IsStrongSecondOrderODEOn w w' g a b)
    (hM_nn : 0 ≤ M) (hae_bound : ∀ᵐ t ∂(volume.restrict (Ioo a b)), -g t ≤ M * w t)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo a b) (hwt₁ : 0 < w t₁) (hwa : w a = 0) :
    0 < w' a := by
  set α := Real.sqrt (M + 1)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by positivity)
  have hα_sq : α ^ 2 = M + 1 := Real.sq_sqrt (by positivity)
  have hexp_pos : 0 < Real.exp (α * (t₁ - a)) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hα_pos (sub_pos.mpr ht₁.1)))
  set ε := w t₁ / (Real.exp (α * (t₁ - a)) - 1)
  have hε_pos : 0 < ε := div_pos hwt₁ hexp_pos
  let z : ℝ → ℝ := fun t ↦ ε * (Real.exp (α * (t - a)) - 1)
  let u : ℝ → ℝ := fun t ↦ z t - w t
  let u' : ℝ → ℝ := fun t ↦ ε * α * Real.exp (α * (t - a)) - w' t
  have hu_a : u a = 0 := by simp [u, z, hwa]
  have hu_t₁ : u t₁ = 0 := by dsimp [u, z, ε]; rw [div_mul_cancel₀ (w t₁) hexp_pos.ne', sub_self]
  have hu_cont : ContinuousOn u (Icc a t₁) :=
    (by fun_prop : Continuous z).continuousOn.sub (h.2.1.mono (Icc_subset_Icc_right ht₁.2.le))
  have hdz_all : ∀ t : ℝ, HasDerivAt z (ε * α * Real.exp (α * (t - a))) t := fun t ↦ by
    have h1 : HasDerivAt (fun x ↦ α * (x - a)) α t := by
      simpa using ((hasDerivAt_id t).sub_const a).const_mul α
    exact ((((Real.hasDerivAt_exp _).comp t h1).sub_const 1).const_mul ε).congr_deriv (by ring)
  have hu_deriv : ∀ t ∈ Ioo a t₁, HasDerivAt u (u' t) t := fun t ht ↦
    (hdz_all t).sub (h.hasDerivAt_Ioo t ⟨ht.1, ht.2.trans ht₁.2⟩)
  obtain ⟨t_m, ht_m, hmax_u⟩ := isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, ht₁.1.le⟩ hu_cont
  have hut_m_le0 : u t_m ≤ 0 := by
    by_contra! hpos_u
    have htm_Ioo : t_m ∈ Ioo a t₁ :=
      ⟨lt_of_le_of_ne ht_m.1 (fun heq ↦ by rw [← heq, hu_a] at hpos_u; exact lt_irrefl 0 hpos_u),
       lt_of_le_of_ne ht_m.2 (fun heq ↦ by rw [heq, hu_t₁] at hpos_u; exact lt_irrefl 0 hpos_u)⟩
    have hu'_tm : u' t_m = 0 :=
      (hmax_u.isLocalMax (Icc_mem_nhds htm_Ioo.1 htm_Ioo.2)).hasDerivAt_eq_zero
        (hu_deriv t_m htm_Ioo)
    have hu_cont_at : ContinuousAt u t_m :=
      (hu_cont t_m ht_m).continuousAt (Icc_mem_nhds htm_Ioo.1 htm_Ioo.2)
    obtain ⟨η, hη_pos, hball_u⟩ :=
      Metric.eventually_nhds_iff.mp (hu_cont_at.tendsto (Ioi_mem_nhds hpos_u))
    let r := min t₁ (t_m + η / 2)
    have htm_lt_r : t_m < r := lt_min htm_Ioo.2 (by linarith)
    have hr_le_t₁ : r ≤ t₁ := min_le_left _ _
    have hu_pos_on : ∀ τ ∈ Icc t_m r, 0 < u τ := fun τ hτ ↦ by
      apply hball_u
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hτ.1)]
      linarith [hτ.2, min_le_right t₁ (t_m + η / 2)]
    have hu'_pos_on : ∀ τ ∈ Ioc t_m r, 0 < u' τ := fun τ hτ ↦ by
      have hτ_Icc : τ ∈ Icc a b :=
        ⟨htm_Ioo.1.le.trans hτ.1.le, (hτ.2.trans hr_le_t₁).trans ht₁.2.le⟩
      have htm_Icc : t_m ∈ Icc a b := ⟨htm_Ioo.1.le, htm_Ioo.2.le.trans ht₁.2.le⟩
      have hw'_diff := deriv_sub_le_integral_mul_of_ode h hae_bound htm_Icc hτ_Icc hτ.1.le
      let z' : ℝ → ℝ := fun s ↦ ε * α * Real.exp (α * (s - a))
      have hz''_cont : Continuous fun s ↦ ε * α ^ 2 * Real.exp (α * (s - a)) := by fun_prop
      have hz'_ftc : z' τ - z' t_m = ∫ s in Ioc t_m τ, ε * α ^ 2 * Real.exp (α * (s - a)) := by
        rw [← intervalIntegral.integral_of_le hτ.1.le]
        symm
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := z') (fun s _ ↦ ?_)
          (hz''_cont.intervalIntegrable t_m τ)
        have h1 : HasDerivAt (fun x ↦ α * (x - a)) α s := by
          simpa using ((hasDerivAt_id s).sub_const a).const_mul α
        exact (((Real.hasDerivAt_exp _).comp s h1).const_mul (ε * α)).congr_deriv (by ring)
      have hsub_mτ : Icc t_m τ ⊆ Icc a b := Icc_subset_Icc htm_Icc.1 hτ_Icc.2
      have hint_Mw : IntegrableOn (fun s ↦ M * w s) (Ioc t_m τ) volume :=
        (((h.2.1.mono hsub_mτ).const_mul M).integrableOn_Icc).mono_set Ioc_subset_Icc_self
      have hint_const : IntegrableOn (fun _ : ℝ ↦ ε) (Ioc t_m τ) volume :=
        integrableOn_const measure_Ioc_lt_top.ne
      have hmono : ∫ s in Ioc t_m τ, (M * w s + ε) ≤
          ∫ s in Ioc t_m τ, ε * α ^ 2 * Real.exp (α * (s - a)) := by
        refine setIntegral_mono_on (hint_Mw.add hint_const) hz''_cont.integrableOn_Ioc
          measurableSet_Ioc fun s hs ↦ ?_
        have hus_pos : w s < z s := sub_pos.mp (hu_pos_on s ⟨hs.1.le, hs.2.trans hτ.2⟩)
        have hexp_ge1 : 1 ≤ Real.exp (α * (s - a)) :=
          Real.one_le_exp (mul_nonneg hα_pos.le (by linarith [htm_Ioo.1, hs.1]))
        have hMws : M * w s ≤ M * z s := mul_le_mul_of_nonneg_left hus_pos.le hM_nn
        dsimp only [z] at hMws; rw [hα_sq]; nlinarith
      have hadd_eq : (∫ s in Ioc t_m τ, (M * w s + ε)) =
          (∫ s in Ioc t_m τ, M * w s) + (τ - t_m) * ε := by
        rw [integral_add hint_Mw hint_const, setIntegral_const, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hτ.1.le), smul_eq_mul]
      have hpos_meas : 0 < (τ - t_m) * ε := mul_pos (sub_pos.mpr hτ.1) hε_pos
      have hu'_diff : u' τ - u' t_m = (z' τ - z' t_m) - (w' τ - w' t_m) := by
        dsimp [u', z']; ring
      linarith
    obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope u u' htm_lt_r
      (hu_cont.mono (Icc_subset_Icc ht_m.1 hr_le_t₁))
      (fun x hx ↦ hu_deriv x ⟨htm_Ioo.1.trans hx.1, hx.2.trans_le hr_le_t₁⟩)
    have hslope_le : (u r - u t_m) / (r - t_m) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hmax_u ⟨ht_m.1.trans htm_lt_r.le, hr_le_t₁⟩)) (sub_pos.mpr htm_lt_r).le
    linarith [hu'_pos_on ξ ⟨hξ.1, hξ.2.le⟩]
  have hu_le0 : ∀ t ∈ Icc a t₁, u t ≤ 0 := fun t ht ↦ (hmax_u ht).trans hut_m_le0
  have hdu_a : HasDerivWithinAt u (u' a) (Ioo a t₁) a :=
    ((hdz_all a).hasDerivWithinAt.sub
      ((h.hasDerivWithinAt_Icc a ⟨le_rfl, h.1.le⟩).mono
        (Icc_subset_Icc_right ht₁.2.le))).mono Ioo_subset_Icc_self
  have hu'a_le0 : u' a ≤ 0 := by
    let xseq : ℕ → ℝ := fun n ↦ a + (t₁ - a) / ((n : ℝ) + 2)
    have hx_mem : ∀ n : ℕ, xseq n ∈ Ioo a t₁ \ {a} := fun n ↦ by
      have hpos : 0 < (t₁ - a) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr ht₁.1) (by positivity)
      have hlt : (t₁ - a) / ((n : ℝ) + 2) < t₁ - a :=
        div_lt_self (sub_pos.mpr ht₁.1) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact ⟨⟨by dsimp [xseq]; linarith, by dsimp [xseq]; linarith⟩,
        fun heq ↦ by rw [mem_singleton_iff] at heq; dsimp [xseq] at heq; linarith⟩
    have hx_lim : Tendsto xseq atTop (𝓝[Ioo a t₁ \ {a}] a) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall hx_mem)
      have h0 : Tendsto (fun n : ℕ ↦ (t₁ - a) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.add h0
    refine le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.mp hdu_a).comp hx_lim)
      (Eventually.of_forall fun n ↦ ?_)
    rcases hx_mem n with ⟨⟨h1, h2⟩, _⟩
    dsimp only [Function.comp_apply]
    rw [slope_def_field, hu_a, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (hu_le0 _ ⟨h1.le, h2.le⟩) (sub_pos.mpr h1).le
  have hu'a_eq : u' a = ε * α - w' a := by dsimp [u']; simp
  linarith [mul_pos hε_pos hα_pos]

/-- **One-Dimensional $W^{2,\infty}$ ODE Strong Minimum Principle and Boundary Hopf Lemma**:
if `IsStrongSecondOrderODEOn w w' g a b` holds on $[a, b]$ ($a < b$), $w(t) \ge 0$ on $[a, b]$,
and $0 \le g(t) + c(t) w(t)$ almost everywhere on $(a, b)$ (i.e. $-w'' + c w \ge 0$ a.e.) for some
$c \in L^\infty(a, b)$, then either $w(t) = 0$ for all $t \in [a, b]$, or $w(t) > 0$ for all
$t \in (a, b)$ with $w(a) = 0 \implies w'(a) > 0$ and $w(b) = 0 \implies -w'(b) > 0$. -/
theorem IsStrongSecondOrderODEOn.eq_zero_on_Icc_or_pos_Ioo_and_hopf
    {w w' g : ℝ → ℝ} {a b : ℝ} (h : IsStrongSecondOrderODEOn w w' g a b)
    (hw_nn : ∀ t ∈ Icc a b, 0 ≤ w t)
    {c : ℝ → ℝ} (hc : MemLp c ⊤ (volume.restrict (Ioo a b)))
    (hsub : ∀ᵐ t ∂(volume.restrict (Ioo a b)), 0 ≤ g t + c t * w t) :
    (∀ t ∈ Icc a b, w t = 0) ∨
      ((∀ t ∈ Ioo a b, 0 < w t) ∧ (w a = 0 → 0 < w' a) ∧ (w b = 0 → 0 < - w' b)) := by
  set M := ‖hc.toLp c‖
  have hM_nn : 0 ≤ M := norm_nonneg _
  have hae_bound : ∀ᵐ t ∂(volume.restrict (Ioo a b)), -g t ≤ M * w t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_le_eLpNormEssSup (f := c), hsub]
      with t ht hct hgt
    rw [← eLpNorm_exponent_top hc.aestronglyMeasurable, ← MeasureTheory.Lp.eNorm_toLp hc,
      eNorm_le_iff_norm_le, Real.norm_eq_abs] at hct
    have hwt : 0 ≤ w t := hw_nn t (Ioo_subset_Icc_self ht)
    have h1 : c t ≤ M := (le_abs_self (c t)).trans hct
    have hgt' : -g t ≤ c t * w t := by linarith
    exact hgt'.trans (mul_le_mul_of_nonneg_right h1 hwt)
  have href := isStrongSecondOrderODEOn_reflect h
  have hw_nn_ref : ∀ t ∈ Icc a b, 0 ≤ w (a + b - t) :=
    fun t ht ↦ hw_nn (a + b - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hae_ref : ∀ᵐ t ∂(volume.restrict (Ioo a b)), -g (a + b - t) ≤ M * w (a + b - t) :=
    (measurePreserving_reflect_Ioo a b).quasiMeasurePreserving.ae hae_bound
  by_cases hex_int_zero : ∃ t₀ ∈ Ioo a b, w t₀ = 0
  · refine Or.inl ?_
    obtain ⟨t₀, ht₀, hw₀⟩ := hex_int_zero
    have hmin_t₀ : IsLocalMin w t₀ := by
      filter_upwards [Ioo_mem_nhds ht₀.1 ht₀.2] with t ht
      rw [hw₀]
      exact hw_nn t (Ioo_subset_Icc_self ht)
    have hw'₀ : w' t₀ = 0 := hmin_t₀.hasDerivAt_eq_zero (h.hasDerivAt_Ioo t₀ ht₀)
    intro t ht
    rcases le_total t₀ t with hle | hge
    · exact eq_zero_right_of_ode h hw_nn hM_nn hae_bound ⟨ht₀.1.le, ht₀.2⟩ hw₀ hw'₀.le ⟨hle, ht.2⟩
    · have ht₀_ref : a + b - t₀ ∈ Ico a b := ⟨by linarith [ht₀.2], by linarith [ht₀.1]⟩
      have hw₀_ref : w (a + b - (a + b - t₀)) = 0 := by ring_nf; exact hw₀
      have hw'₀_ref : -w' (a + b - (a + b - t₀)) ≤ 0 := by
        rw [show a + b - (a + b - t₀) = t₀ by ring, hw'₀]; norm_num
      have hres := eq_zero_right_of_ode href hw_nn_ref hM_nn hae_ref ht₀_ref hw₀_ref hw'₀_ref
        (t := a + b - t) ⟨by linarith [hge], by linarith [ht.1]⟩
      rwa [show a + b - (a + b - t) = t by ring] at hres
  · push Not at hex_int_zero
    have hpos_Ioo : ∀ t ∈ Ioo a b, 0 < w t := fun t ht ↦
      lt_of_le_of_ne (hw_nn t (Ioo_subset_Icc_self ht)) (hex_int_zero t ht).symm
    let mid := (a + b) / 2
    have hmid : mid ∈ Ioo a b := ⟨by dsimp [mid]; linarith [h.1], by dsimp [mid]; linarith [h.1]⟩
    refine Or.inr ⟨hpos_Ioo, hopf_left_of_ode h hM_nn hae_bound hmid (hpos_Ioo mid hmid),
      fun hwb ↦ ?_⟩
    have hmid_ref : a + b - mid ∈ Ioo a b :=
      ⟨by dsimp [mid]; linarith [h.1], by dsimp [mid]; linarith [h.1]⟩
    have hpos_ref : 0 < w (a + b - (a + b - mid)) := by
      rw [show a + b - (a + b - mid) = mid by ring]; exact hpos_Ioo mid hmid
    have hwa_ref : w (a + b - a) = 0 := by ring_nf; exact hwb
    have hh := hopf_left_of_ode href hM_nn hae_ref hmid_ref hpos_ref hwa_ref
    rwa [show a + b - a = b by ring] at hh

/-! ### Non-vacuity witnesses for `IsStrongSecondOrderODEOn` on `[0, 1]` -/

section ODEWitnesses

/-- Non-vacuity and separation witnesses on $[0, 1] \subseteq \mathbb{R}$:
1. $w(t) = t (1 - t)$ with $w'(t) = 1 - 2t$ and $g(t) = 2$ satisfies
   `IsStrongSecondOrderODEOn w w' g 0 1` with $w > 0$ on $(0, 1)$, $w'(0) = 1 > 0$, and
   $-w'(1) = 1 > 0$;
2. $w(t) = t^2$ with $w'(t) = 0$ and $g(t) = 0$ fails `IsStrongSecondOrderODEOn w w' g 0 1`. -/
theorem exists_isStrongSecondOrderODEOn_and_not_on_unit_interval :
    (∃ w w' g : ℝ → ℝ,
      IsStrongSecondOrderODEOn w w' g 0 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, 0 < w t) ∧
      w 0 = 0 ∧ 0 < w' 0 ∧ w 1 = 0 ∧ 0 < -w' 1) ∧
    (∃ w w' g : ℝ → ℝ, ¬ IsStrongSecondOrderODEOn w w' g 0 1) := by
  refine ⟨⟨fun t ↦ t * (1 - t), fun t ↦ 1 - 2 * t, fun _ ↦ 2, ?_, ?_, ?_, by norm_num,
    by norm_num, by norm_num, by norm_num⟩,
    ⟨fun t ↦ t ^ 2, fun _ ↦ 0, fun _ ↦ 0, ?_⟩⟩
  · refine ⟨zero_lt_one, by fun_prop, ⟨2, fun x _ y _ ↦ ?_⟩, memLp_top_const 2,
      fun s _ t _ _ ↦ ?_, fun s _ t _ _ ↦ ?_⟩
    · rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
        show (1 - 2 * x) - (1 - 2 * y) = -2 * (x - y) by ring, abs_mul,
        show |(-2 : ℝ)| = (2 : ℝ≥0) by norm_num, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_coe_nnreal]
    · symm
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ x * (1 - x))
        (fun x _ ↦ ?_) ((by fun_prop : Continuous fun x : ℝ ↦ 1 - 2 * x).intervalIntegrable s t)
      have hd : HasDerivAt (fun z : ℝ ↦ z * (1 - z)) (1 * (1 - x) + x * (0 - 1)) x :=
        (hasDerivAt_id x).mul ((hasDerivAt_const x 1).sub (hasDerivAt_id x))
      exact hd.congr_deriv (by ring)
    · rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  · exact fun t ht ↦ mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  · exact fun t ht ↦ mul_pos ht.1 (sub_pos.mpr ht.2)
  · intro hbad
    simpa using hbad.2.2.2.2.1 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩ zero_le_one

end ODEWitnesses

end MeasureTheory
