module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import TauCeti.Analysis.CompletelyMonotone.Basic

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Hermite Interpolation and Rolle Lower Bounds for Completely Monotone Potentials

Develops finite-node polynomial Hermite interpolation on $\mathbb{R}$ and iterated Rolle
remainder estimates for potentials $f$ completely monotone on $(0, 4]$ via the reflected
function $g(t) = f(2 - 2t)$ on $[-1, 1)$ under standard Lean axioms:

1. **Existence and uniqueness of Hermite interpolants on finite node sets**:
   `Quadrature.exists_hermiteInterp_finset` and `Quadrature.eq_of_hermiteInterp_finset`
   establish existence and uniqueness of the degree $\le 2|S| - 1$ polynomial matching
   prescribed values and derivatives on a nonempty finite set $S \subset \mathbb{R}$.
2. **Rolle lower bounds under complete monotonicity on $(0, 4]$**:
   For $S \subset [-1, 1)$ nonempty and $p$ interpolating $g(t) = f(2 - 2t)$ and its
   within-derivative on $[-1, 1)$ at $S$, `Quadrature.hermiteInterp_le_of_completelyMonotoneOn`
   proves $p(u) \le f(2 - 2u)$ on $[-1, 1)$, `Quadrature.hermiteInterp_lt_of_strict` proves
   strict inequality on $[-1, 1) \setminus S$ under strict complete monotonicity on $(0, 4)$, and
   `Quadrature.hermiteInterp_eval_one_lt_of_strict` proves the endpoint strict bound
   $p(1) < f(0)$ when $f$ is continuous on $[0, 4]$.

## Main declarations

* `Quadrature.exists_hermiteInterp_finset`, `Quadrature.eq_of_hermiteInterp_finset`
* `Quadrature.hermiteInterp_le_of_completelyMonotoneOn`,
  `Quadrature.hermiteInterp_lt_of_strict`,
  `Quadrature.hermiteInterp_eval_one_lt_of_strict`

## References

* Sergiy Borodachov, *Min-Max Polarization for Certain Classes of Sharp Configurations on the
  Sphere*, arXiv:2203.13756 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset Filter Polynomial Set TauCeti
open scoped Topology

attribute [local instance 10] Classical.propDecidable

namespace Quadrature

/-! ### 1. Existence and Uniqueness of Hermite Interpolants -/

private def hermiteSquareNodalPoly (S : Finset ℝ) : ℝ[X] :=
  ∏ s ∈ S, (X - C s) ^ 2

private lemma monic_hermiteSquareNodalPoly (S : Finset ℝ) :
    (hermiteSquareNodalPoly S).Monic :=
  monic_prod_of_monic _ _ fun s _ ↦ (monic_X_sub_C s).pow 2

private lemma natDegree_hermiteSquareNodalPoly (S : Finset ℝ) :
    (hermiteSquareNodalPoly S).natDegree = 2 * S.card := by
  rw [hermiteSquareNodalPoly, natDegree_prod_of_monic _ _ fun s _ ↦ (monic_X_sub_C s).pow 2]
  have hdeg : ∀ s ∈ S, ((X - C s) ^ 2).natDegree = 2 := fun s _ ↦ by
    rw [(monic_X_sub_C s).natDegree_pow, natDegree_X_sub_C]
  rw [Finset.sum_congr rfl hdeg]
  simp [mul_comm]

private lemma X_sub_C_sq_dvd_of_eval_eq_zero {p : ℝ[X]} {a : ℝ}
    (hp0 : p.eval a = 0) (hpd0 : (derivative p).eval a = 0) :
    (X - C a) ^ 2 ∣ p := by
  obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr hp0
  have hd : (derivative ((X - C a) * q)).eval a = 0 := hpd0
  rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
    eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at hd
  obtain ⟨r, rfl⟩ := dvd_iff_isRoot.mpr hd
  exact ⟨r, by ring⟩

private lemma isCoprime_X_sub_C_of_ne {a b : ℝ} (hab : a ≠ b) :
    IsCoprime (X - C a) (X - C b) := by
  have hsub : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  refine ⟨C ((b - a)⁻¹), -C ((b - a)⁻¹), ?_⟩
  calc
    C ((b - a)⁻¹) * (X - C a) + -C ((b - a)⁻¹) * (X - C b)
      = C ((b - a)⁻¹ * (b - a)) := by
        rw [map_mul, map_sub]
        ring
    _ = 1 := by rw [inv_mul_cancel₀ hsub, map_one]

private lemma hermiteSquareNodalPoly_dvd_of_eval_zero {S : Finset ℝ} {p : ℝ[X]}
    (hp0 : ∀ t ∈ S, p.eval t = 0) (hpd0 : ∀ t ∈ S, (derivative p).eval t = 0) :
    hermiteSquareNodalPoly S ∣ p := by
  rw [hermiteSquareNodalPoly]
  refine Finset.prod_dvd_of_coprime ?_ fun t ht ↦
    X_sub_C_sq_dvd_of_eval_eq_zero (hp0 t ht) (hpd0 t ht)
  intro a _ b _ hab
  exact (isCoprime_X_sub_C_of_ne hab).pow

/-- **Existence of Hermite Interpolants on Finite Node Sets**: for any nonempty finite set
$S \subset \mathbb{R}$ and arbitrary value and derivative assignments $v, dv : \mathbb{R} \to
\mathbb{R}$, there exists $p \in \mathbb{R}[X]$ with $\deg p \le 2|S| - 1$ matching $v$ and $dv$
on $S$. -/
theorem exists_hermiteInterp_finset {S : Finset ℝ} (hS : S.Nonempty) (v dv : ℝ → ℝ) :
    ∃ p : ℝ[X], p.natDegree ≤ 2 * S.card - 1 ∧
      (∀ t ∈ S, p.eval t = v t) ∧ (∀ t ∈ S, (derivative p).eval t = dv t) := by
  let N := 2 * S.card
  let Cod := (S → ℝ) × (S → ℝ)
  let Φ : degreeLT ℝ N →ₗ[ℝ] Cod :=
    { toFun := fun p ↦
        (fun t ↦ p.val.eval t.val, fun t ↦ (derivative p.val).eval t.val)
      map_add' := fun p q ↦ Prod.ext (funext fun t ↦ by simp; rfl)
        (funext fun t ↦ by simp; rfl)
      map_smul' := fun c p ↦ Prod.ext
        (funext fun t ↦ by
          simp only [Submodule.coe_smul_of_tower, Polynomial.smul_eq_C_mul, eval_mul, eval_C]
          rfl)
        (funext fun t ↦ by
          simp only [Submodule.coe_smul_of_tower, Polynomial.smul_eq_C_mul, derivative_C_mul,
            eval_mul, eval_C]
          rfl) }
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨p, hp⟩ h0
    have hv0 : ∀ t ∈ S, p.eval t = 0 := fun t ht ↦
      congrFun (congrArg Prod.fst h0) ⟨t, ht⟩
    have hdv0 : ∀ t ∈ S, (derivative p).eval t = 0 := fun t ht ↦
      congrFun (congrArg Prod.snd h0) ⟨t, ht⟩
    have hdvd := hermiteSquareNodalPoly_dvd_of_eval_zero hv0 hdv0
    by_cases hp0 : p = 0
    · exact Subtype.ext hp0
    · exfalso
      have hdeg := natDegree_le_of_dvd hdvd hp0
      rw [natDegree_hermiteSquareNodalPoly] at hdeg
      rw [mem_degreeLT, degree_eq_natDegree hp0] at hp
      have hp_lt : p.natDegree < N := Nat.cast_lt.mp hp
      dsimp [N] at hp_lt
      omega
  have : FiniteDimensional ℝ (degreeLT ℝ N) := Module.Finite.equiv (degreeLTEquiv ℝ N).symm
  have hfinrank : Module.finrank ℝ (degreeLT ℝ N) = Module.finrank ℝ Cod := by
    rw [LinearEquiv.finrank_eq (degreeLTEquiv ℝ N)]
    dsimp [Cod, N]
    rw [Module.finrank_prod]
    simp
    omega
  have hsurj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mp hinj
  obtain ⟨⟨p, hp⟩, hp_eq⟩ := hsurj (fun t ↦ v t.val, fun t ↦ dv t.val)
  have hcard_pos : 1 ≤ S.card := hS.card_pos
  refine ⟨p, ?_, fun t ht ↦ congrFun (congrArg Prod.fst hp_eq) ⟨t, ht⟩,
    fun t ht ↦ congrFun (congrArg Prod.snd hp_eq) ⟨t, ht⟩⟩
  by_cases hp0 : p = 0
  · simp [hp0]
  · rw [mem_degreeLT, degree_eq_natDegree hp0] at hp
    have hp_lt : p.natDegree < N := Nat.cast_lt.mp hp
    dsimp [N] at hp_lt
    omega

/-- **Uniqueness of Hermite Interpolants on Finite Node Sets**: any two polynomials of degree
$\le 2|S| - 1$ agreeing in value and derivative on a nonempty finite set $S$ are equal. -/
theorem eq_of_hermiteInterp_finset {S : Finset ℝ} (hS : S.Nonempty) {p q : ℝ[X]}
    (hp_deg : p.natDegree ≤ 2 * S.card - 1) (hq_deg : q.natDegree ≤ 2 * S.card - 1)
    (h_val : ∀ t ∈ S, p.eval t = q.eval t)
    (h_deriv : ∀ t ∈ S, (derivative p).eval t = (derivative q).eval t) :
    p = q := by
  have hdvd : hermiteSquareNodalPoly S ∣ p - q :=
    hermiteSquareNodalPoly_dvd_of_eval_zero
      (fun t ht ↦ by simp [h_val t ht])
      (fun t ht ↦ by simp [h_deriv t ht])
  by_contra hne
  have hsub_ne : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hdeg_le := natDegree_le_of_dvd hdvd hsub_ne
  rw [natDegree_hermiteSquareNodalPoly] at hdeg_le
  have hsub_deg : (p - q).natDegree ≤ 2 * S.card - 1 :=
    (natDegree_sub_le p q).trans (max_le hp_deg hq_deg)
  have hcard_pos : 1 ≤ S.card := hS.card_pos
  omega

/-! ### 2. Iterated Rolle Remainder and Lower Bounds on $[-1, 1]$ -/

private lemma pairwise_lt_sort (S : Finset ℝ) : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hnd : (S.sort (· ≤ ·)).Nodup := Finset.sort_nodup S (· ≤ ·)
  suffices ∀ l : List ℝ, l.Pairwise (· ≤ ·) → l.Nodup → l.Pairwise (· < ·) from this _ hle hnd
  intro l
  induction l with
  | nil => intros; exact List.Pairwise.nil
  | cons a l ih =>
    intro h1 h2
    rw [List.pairwise_cons] at h1
    rw [List.nodup_cons] at h2
    rw [List.pairwise_cons]
    exact ⟨fun b hb ↦ lt_of_le_of_ne (h1.1 b hb) (fun hab ↦ h2.1 (hab ▸ hb)), ih h1.2 h2.2⟩

private lemma rolle_chain_list {τ : ℝ → ℝ} {a b : ℝ} (hcont : ContinuousOn τ (Icc a b)) :
    ∀ (z₀ : ℝ) (zs : List ℝ), (z₀ :: zs).Pairwise (· < ·) →
      (∀ z ∈ z₀ :: zs, z ∈ Icc a b ∧ τ z = 0) →
      ∃ l' : List ℝ, l'.length = zs.length ∧ l'.Pairwise (· < ·) ∧
        ∀ w ∈ l', z₀ < w ∧ w ∈ Ioo a b ∧ deriv τ w = 0 ∧ ∀ z ∈ z₀ :: zs, w ≠ z
  | _, [], _, _ => ⟨[], rfl, List.Pairwise.nil, by simp⟩
  | z₀, z₁ :: zs, hpair, hmem => by
    have hz01 : z₀ < z₁ := (List.pairwise_cons.mp hpair).1 z₁ List.mem_cons_self
    have htail : (z₁ :: zs).Pairwise (· < ·) := (List.pairwise_cons.mp hpair).2
    obtain ⟨hz0_Icc, hz0_0⟩ := hmem z₀ List.mem_cons_self
    obtain ⟨hz1_Icc, hz1_0⟩ := hmem z₁ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hsub : Icc z₀ z₁ ⊆ Icc a b := Icc_subset_Icc hz0_Icc.1 hz1_Icc.2
    obtain ⟨w₀, hw₀_Ioo, hw₀_0⟩ :=
      exists_deriv_eq_zero hz01 (hcont.mono hsub) (hz0_0.trans hz1_0.symm)
    obtain ⟨l', hlen', hpair', hmem'⟩ :=
      rolle_chain_list hcont z₁ zs htail (fun z hz ↦ hmem z (List.mem_cons_of_mem _ hz))
    refine ⟨w₀ :: l', by simp [hlen'], ?_, ?_⟩
    · rw [List.pairwise_cons]
      refine ⟨fun w hw ↦ hw₀_Ioo.2.trans (hmem' w hw).1, hpair'⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw_tail
      · refine ⟨hw₀_Ioo.1,
          ⟨lt_of_le_of_lt hz0_Icc.1 hw₀_Ioo.1, lt_of_lt_of_le hw₀_Ioo.2 hz1_Icc.2⟩,
          hw₀_0, fun z hz ↦ ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hw₀_Ioo.1.ne'
        · rcases List.mem_cons.mp hz' with rfl | hz''
          · exact hw₀_Ioo.2.ne
          · have hz1_lt : z₁ < z := (List.pairwise_cons.mp htail).1 z hz''
            exact (hw₀_Ioo.2.trans hz1_lt).ne
      · obtain ⟨hz1_w, hw_Ioo, hw_0, hw_disj⟩ := hmem' w hw_tail
        refine ⟨hz01.trans hz1_w, hw_Ioo, hw_0, fun z hz ↦ ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact (hz01.trans hz1_w).ne'
        · exact hw_disj z hz'

private lemma rolle_step_finset {τ : ℝ → ℝ} {a b : ℝ} (hcont : ContinuousOn τ (Icc a b))
    {S : Finset ℝ} (hS_ne : 1 ≤ S.card) (hS_sub : (S : Set ℝ) ⊆ Icc a b)
    (hS_zero : ∀ z ∈ S, τ z = 0) :
    ∃ S' : Finset ℝ, S'.card + 1 = S.card ∧ (S' : Set ℝ) ⊆ Ioo a b ∧
      (∀ w ∈ S', deriv τ w = 0) ∧ Disjoint S' S := by
  let l := S.sort (· ≤ ·)
  have hl_strict : l.Pairwise (· < ·) := pairwise_lt_sort S
  have hl_len : l.length = S.card := Finset.length_sort (· ≤ ·)
  cases hl_eq : l with
  | nil => rw [hl_eq] at hl_len; simp at hl_len; omega
  | cons z₀ zs =>
    rw [hl_eq] at hl_strict hl_len
    have hmem : ∀ z ∈ z₀ :: zs, z ∈ Icc a b ∧ τ z = 0 := fun z hz ↦ by
      have hzS : z ∈ S := (Finset.mem_sort (· ≤ ·)).mp (show z ∈ l by rw [hl_eq]; exact hz)
      exact ⟨hS_sub hzS, hS_zero z hzS⟩
    obtain ⟨l', hlen', hpair', hmem'⟩ := rolle_chain_list hcont z₀ zs hl_strict hmem
    have hl'_nodup : l'.Nodup := hpair'.imp fun h ↦ h.ne
    refine ⟨l'.toFinset, ?_,
      fun w hw ↦ (hmem' w (List.mem_toFinset.mp hw)).2.1,
      fun w hw ↦ (hmem' w (List.mem_toFinset.mp hw)).2.2.1, ?_⟩
    · rw [List.toFinset_card_of_nodup hl'_nodup, hlen']
      simpa using hl_len
    · rw [Finset.disjoint_left]
      intro w hw hwS
      have hw_list : w ∈ z₀ :: zs := by
        rw [← hl_eq]
        exact (Finset.mem_sort (· ≤ ·)).mpr hwS
      exact (hmem' w (List.mem_toFinset.mp hw)).2.2.2 w hw_list rfl

private lemma rolle_iterate_Ioo {τ : ℝ → ℝ} {a b : ℝ} :
    ∀ (r k : ℕ) {S : Finset ℝ},
      k + 1 ≤ S.card →
      ContDiffOn ℝ ((r + k : ℕ) : WithTop ℕ∞) τ (Ioo a b) →
      (S : Set ℝ) ⊆ Ioo a b →
      (∀ z ∈ S, iteratedDeriv r τ z = 0) →
      ∃ S' : Finset ℝ, S'.card + k = S.card ∧ (S' : Set ℝ) ⊆ Ioo a b ∧
        ∀ w ∈ S', iteratedDeriv (r + k) τ w = 0
  | _, 0, S, _, _, hS_sub, hS_zero => ⟨S, by simp, hS_sub, by simpa using hS_zero⟩
  | r, k + 1, S, hcard_ge, hcd, hS_sub, hS_zero => by
    have hcd_r : ContDiffOn ℝ r τ (Ioo a b) :=
      hcd.of_le (by exact_mod_cast Nat.le_add_right r (k + 1))
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let c := S.min' hne
    let d := S.max' hne
    have hsub_Icc : Icc c d ⊆ Ioo a b :=
      Icc_subset_Ioo (hS_sub (S.min'_mem hne)).1 (hS_sub (S.max'_mem hne)).2
    have hcont_within : ContinuousOn (iteratedDerivWithin r τ (Ioo a b)) (Icc c d) :=
      (ContDiffOn.continuousOn_iteratedDerivWithin hcd_r
        (WithTop.coe_le_coe.mpr le_rfl) isOpen_Ioo.uniqueDiffOn).mono hsub_Icc
    have hcont_r : ContinuousOn (iteratedDeriv r τ) (Icc c d) :=
      hcont_within.congr fun z hz ↦ (iteratedDerivWithin_of_isOpen isOpen_Ioo (hsub_Icc hz)).symm
    have hS_Icc : (S : Set ℝ) ⊆ Icc c d := fun z hz ↦ ⟨S.min'_le z hz, S.le_max' z hz⟩
    obtain ⟨S₁, hcard₁, hS₁_sub, hS₁_zero, _⟩ :=
      rolle_step_finset hcont_r (by omega) hS_Icc hS_zero
    have hS₁_Ioo : (S₁ : Set ℝ) ⊆ Ioo a b := hS₁_sub.trans (Ioo_subset_Icc_self.trans hsub_Icc)
    have hS₁_zero' : ∀ w ∈ S₁, iteratedDeriv (r + 1) τ w = 0 := fun w hw ↦ by
      rw [iteratedDeriv_succ]; exact hS₁_zero w hw
    have hcd_rk : ContDiffOn ℝ (((r + 1) + k : ℕ) : WithTop ℕ∞) τ (Ioo a b) := by
      have heq : ((r + 1) + k : ℕ) = r + (k + 1) := by omega
      rwa [heq]
    obtain ⟨S', hcard', hS'_sub, hS'_zero⟩ :=
      rolle_iterate_Ioo (r + 1) k (by omega) hcd_rk hS₁_Ioo hS₁_zero'
    refine ⟨S', by omega, hS'_sub, fun w hw ↦ ?_⟩
    rw [show r + (k + 1) = (r + 1) + k by omega]
    exact hS'_zero w hw

private lemma exists_zero_iteratedDeriv_of_double_nodes_Ico {τ : ℝ → ℝ} {K : ℕ}
    (hK : 2 ≤ K) (hτ_cd : ContDiffOn ℝ K τ (Ico (-1 : ℝ) 1))
    {T S : Finset ℝ} (hT_sub : (T : Set ℝ) ⊆ Ico (-1 : ℝ) 1) (hS_sub : S ⊆ T)
    (hT_zero : ∀ z ∈ T, τ z = 0)
    (hS_deriv : ∀ t ∈ S, derivWithin τ (Ico (-1 : ℝ) 1) t = 0)
    (hcard : K + 1 ≤ T.card + S.card) :
    ∃ ξ ∈ Ioo (-1 : ℝ) 1, iteratedDeriv K τ ξ = 0 := by
  have hT_ne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hS_emp : S = ∅ := Finset.subset_empty.mp (h ▸ hS_sub)
    simp [h, hS_emp] at hcard
  let a := T.min' hT_ne
  let b := T.max' hT_ne
  have ha_mem : a ∈ Ico (-1 : ℝ) 1 := hT_sub (T.min'_mem hT_ne)
  have hb_mem : b ∈ Ico (-1 : ℝ) 1 := hT_sub (T.max'_mem hT_ne)
  have hab_Ico : Icc a b ⊆ Ico (-1 : ℝ) 1 := fun z hz ↦
    ⟨ha_mem.1.trans hz.1, lt_of_le_of_lt hz.2 hb_mem.2⟩
  have hT_Icc : (T : Set ℝ) ⊆ Icc a b := fun z hz ↦ ⟨T.min'_le z hz, T.le_max' z hz⟩
  have hτ_cont : ContinuousOn τ (Icc a b) := hτ_cd.continuousOn.mono hab_Ico
  obtain ⟨W, hW_card, hW_Ioo, hW_zero, hW_disj⟩ :=
    rolle_step_finset hτ_cont hT_ne.card_pos hT_Icc hT_zero
  have hW_S_disj : Disjoint W S := hW_disj.mono_right hS_sub
  let τ₁ : ℝ → ℝ := derivWithin τ (Ico (-1 : ℝ) 1)
  let S₁ : Finset ℝ := W ∪ S
  have hS₁_card : S₁.card = W.card + S.card := Finset.card_union_of_disjoint hW_S_disj
  have hS₁_Ico : (S₁ : Set ℝ) ⊆ Ico (-1 : ℝ) 1 := fun z hz ↦ by
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hz) with hzW | hzS
    · exact hab_Ico (Ioo_subset_Icc_self (hW_Ioo hzW))
    · exact hT_sub (hS_sub hzS)
  have hS₁_zero : ∀ z ∈ S₁, τ₁ z = 0 := by
    intro z hz
    rcases Finset.mem_union.mp hz with hzW | hzS
    · dsimp [τ₁]
      have hz_Ioo : z ∈ Ioo (-1 : ℝ) 1 := by
        have hIoo_sub : Ioo a b ⊆ Ioo (-1 : ℝ) 1 :=
          Ioo_subset_Ioo ha_mem.1 hb_mem.2.le
        exact hIoo_sub (hW_Ioo hzW)
      rw [derivWithin_of_mem_nhds (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hz_Ioo)
        Ioo_subset_Ico_self)]
      exact hW_zero z hzW
    · exact hS_deriv z hzS
  have hS₁_ne : S₁.Nonempty := Finset.card_pos.mp (by omega)
  let c := S₁.min' hS₁_ne
  let d := S₁.max' hS₁_ne
  have hcd_Ico : Icc c d ⊆ Ico (-1 : ℝ) 1 := fun z hz ↦
    ⟨(hS₁_Ico (S₁.min'_mem hS₁_ne)).1.trans hz.1,
      lt_of_le_of_lt hz.2 (hS₁_Ico (S₁.max'_mem hS₁_ne)).2⟩
  have hτ_cd1 : ContDiffOn ℝ 1 τ (Ico (-1 : ℝ) 1) :=
    hτ_cd.of_le (by exact_mod_cast (by omega : 1 ≤ K))
  have hτ₁_cont : ContinuousOn τ₁ (Icc c d) := by
    have hcont_within := (ContDiffOn.continuousOn_iteratedDerivWithin hτ_cd1
      (WithTop.coe_le_coe.mpr le_rfl) (uniqueDiffOn_Ico (-1) 1)).mono hcd_Ico
    exact hcont_within.congr fun z _ ↦ by simp [τ₁, iteratedDerivWithin_one]
  have hS₁_Icc : (S₁ : Set ℝ) ⊆ Icc c d := fun z hz ↦ ⟨S₁.min'_le z hz, S₁.le_max' z hz⟩
  obtain ⟨S₂, hS₂_card, hS₂_Ioo_cd, hS₂_zero, _⟩ :=
    rolle_step_finset hτ₁_cont (by omega) hS₁_Icc hS₁_zero
  have hcd_Ioo : Ioo c d ⊆ Ioo (-1 : ℝ) 1 :=
    Ioo_subset_Ioo (hS₁_Ico (S₁.min'_mem hS₁_ne)).1 (hS₁_Ico (S₁.max'_mem hS₁_ne)).2.le
  have hS₂_Ioo : (S₂ : Set ℝ) ⊆ Ioo (-1 : ℝ) 1 := hS₂_Ioo_cd.trans hcd_Ioo
  have hS₂_zero' : ∀ w ∈ S₂, iteratedDeriv 2 τ w = 0 := by
    intro w hw
    have hw_Ioo : w ∈ Ioo (-1 : ℝ) 1 := hS₂_Ioo hw
    have hev : τ₁ =ᶠ[𝓝 w] deriv τ := by
      filter_upwards [isOpen_Ioo.mem_nhds hw_Ioo] with u hu
      dsimp [τ₁]
      exact derivWithin_of_mem_nhds
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hu) Ioo_subset_Ico_self)
    have hderiv_w := hS₂_zero w hw
    rw [iteratedDeriv_eq_iterate]
    simpa [hev.deriv_eq] using hderiv_w
  have hτ_cd_Ioo : ContDiffOn ℝ ((2 + (K - 2) : ℕ) : WithTop ℕ∞) τ (Ioo (-1 : ℝ) 1) := by
    have hcast : 2 + (K - 2) = K := by omega
    rw [hcast]
    exact hτ_cd.mono Ioo_subset_Ico_self
  have hS₂_ge : (K - 2) + 1 ≤ S₂.card := by omega
  obtain ⟨SK, hSK_card, hSK_Ioo, hSK_zero⟩ :=
    rolle_iterate_Ioo 2 (K - 2) hS₂_ge hτ_cd_Ioo hS₂_Ioo hS₂_zero'
  have hSK_ne : SK.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨ξ, hξ⟩ := hSK_ne
  refine ⟨ξ, hSK_Ioo hξ, ?_⟩
  rw [show K = 2 + (K - 2) by omega]
  exact hSK_zero ξ hξ

private lemma contDiffOn_chordal_transform {f : ℝ → ℝ}
    (hf : TauCeti.CompletelyMonotoneOn f (Set.Ioc 0 4)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ f (2 - 2 * u)) (Set.Ico (-1 : ℝ) 1) := by
  have hmaps : MapsTo (fun u : ℝ ↦ 2 - 2 * u) (Set.Ico (-1 : ℝ) 1) (Set.Ioc (0 : ℝ) 4) :=
    fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have haff : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ 2 - 2 * u) :=
    contDiff_const.sub (contDiff_const.mul contDiff_id)
  exact hf.contDiffOn.comp haff.contDiffOn hmaps

private lemma iteratedDeriv_chordal_transform {f : ℝ → ℝ}
    (hf : TauCeti.CompletelyMonotoneOn f (Set.Ioc 0 4)) :
    ∀ (n : ℕ) {u : ℝ}, u ∈ Set.Ioo (-1 : ℝ) 1 →
      iteratedDeriv n (fun t : ℝ ↦ f (2 - 2 * t)) u =
        (-2 : ℝ) ^ n * iteratedDeriv n f (2 - 2 * u)
  | 0, u, _ => by simp
  | n + 1, u, hu => by
    have hev : iteratedDeriv n (fun t : ℝ ↦ f (2 - 2 * t)) =ᶠ[𝓝 u]
        fun t : ℝ ↦ (-2 : ℝ) ^ n * iteratedDeriv n f (2 - 2 * t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with t ht
      exact iteratedDeriv_chordal_transform hf n ht
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have h2u : 2 - 2 * u ∈ Set.Ioo (0 : ℝ) 4 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hf_oo : ContDiffOn ℝ (⊤ : ℕ∞) f (Set.Ioo (0 : ℝ) 4) :=
      hf.contDiffOn.mono Ioo_subset_Ioc_self
    have hdiff_within :
        DifferentiableWithinAt ℝ (iteratedDerivWithin n f (Set.Ioo (0 : ℝ) 4))
          (Set.Ioo (0 : ℝ) 4) (2 - 2 * u) :=
      (hf_oo.differentiableOn_iteratedDerivWithin
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n))
        isOpen_Ioo.uniqueDiffOn) (2 - 2 * u) h2u
    have hdiff_f : DifferentiableAt ℝ (iteratedDeriv n f) (2 - 2 * u) :=
      (hdiff_within.congr
        (fun v hv ↦ (iteratedDerivWithin_of_isOpen isOpen_Ioo hv).symm)
        (iteratedDerivWithin_of_isOpen isOpen_Ioo h2u).symm).differentiableAt
          (isOpen_Ioo.mem_nhds h2u)
    have haff : HasDerivAt (fun t : ℝ ↦ 2 - 2 * t) (-2) u := by
      simpa using ((hasDerivAt_id u).const_mul (2 : ℝ)).const_sub (2 : ℝ)
    have hcomp := (hdiff_f.hasDerivAt.comp u haff).const_mul ((-2 : ℝ) ^ n)
    have hderiv_eq : deriv (fun t : ℝ ↦ (-2 : ℝ) ^ n * iteratedDeriv n f (2 - 2 * t)) u =
        (-2 : ℝ) ^ n * (deriv (iteratedDeriv n f) (2 - 2 * u) * -2) := hcomp.deriv
    rw [hderiv_eq, ← iteratedDeriv_succ, pow_succ]
    ring

private lemma iteratedDeriv_chordal_nonneg {f : ℝ → ℝ}
    (hf : TauCeti.CompletelyMonotoneOn f (Set.Ioc 0 4)) (n : ℕ) {u : ℝ}
    (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    0 ≤ iteratedDeriv n (fun t : ℝ ↦ f (2 - 2 * t)) u := by
  rw [iteratedDeriv_chordal_transform hf n hu]
  have h2u : 2 - 2 * u ∈ Set.Ioo (0 : ℝ) 4 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hsign := hf.neg_one_pow_mul_iteratedDerivWithin_nonneg (uniqueDiffOn_Ioc 0 4) n
    (Ioo_subset_Ioc_self h2u)
  have heq : iteratedDerivWithin n f (Set.Ioc (0 : ℝ) 4) (2 - 2 * u) =
      iteratedDeriv n f (2 - 2 * u) := by
    have hcd : ContDiffAt ℝ n f (2 - 2 * u) :=
      ((hf.contDiffOn.mono Ioo_subset_Ioc_self).contDiffAt
        (isOpen_Ioo.mem_nhds h2u)).of_le (by simp)
    exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioc 0 4) hcd (Ioo_subset_Ioc_self h2u)
  rw [heq] at hsign
  have hmul : (-2 : ℝ) ^ n * iteratedDeriv n f (2 - 2 * u) =
      (2 : ℝ) ^ n * ((-1 : ℝ) ^ n * iteratedDeriv n f (2 - 2 * u)) := by
    rw [show (-2 : ℝ) = 2 * (-1 : ℝ) by ring, mul_pow]
    ring
  rw [hmul]
  exact mul_nonneg (by positivity) hsign

private lemma iteratedDeriv_chordal_pos {f : ℝ → ℝ}
    (hf : TauCeti.CompletelyMonotoneOn f (Set.Ioc 0 4))
    (hf_strict : ∀ n : ℕ, ∀ r ∈ Set.Ioo (0 : ℝ) 4, 0 < (-1) ^ n * iteratedDeriv n f r)
    (n : ℕ) {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < iteratedDeriv n (fun t : ℝ ↦ f (2 - 2 * t)) u := by
  rw [iteratedDeriv_chordal_transform hf n hu]
  have h2u : 2 - 2 * u ∈ Set.Ioo (0 : ℝ) 4 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hmul : (-2 : ℝ) ^ n * iteratedDeriv n f (2 - 2 * u) =
      (2 : ℝ) ^ n * ((-1 : ℝ) ^ n * iteratedDeriv n f (2 - 2 * u)) := by
    rw [show (-2 : ℝ) = 2 * (-1 : ℝ) by ring, mul_pow]
    ring
  rw [hmul]
  exact mul_pos (by positivity) (hf_strict n (2 - 2 * u) h2u)

private lemma poly_contDiff (p : ℝ[X]) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun x : ℝ ↦ p.eval x) := by
  have h : (fun x : ℝ ↦ p.eval x) = fun x : ℝ ↦ p.aeval x := by
    ext x; simp [Polynomial.aeval_def]
  rw [h]
  exact Polynomial.contDiff_aeval (𝕜 := ℝ) p n

private lemma iteratedDeriv_poly_eval (p : ℝ[X]) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun u : ℝ ↦ p.eval u) x = (derivative^[k] p).eval x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have heq : iteratedDeriv k (fun u : ℝ ↦ p.eval u) = fun u ↦ (derivative^[k] p).eval u :=
      funext ih
    rw [heq, Polynomial.deriv]

private lemma iteratedDeriv_hermiteSquareNodalPoly_top (S : Finset ℝ) (x : ℝ) :
    iteratedDeriv (2 * S.card) (fun t : ℝ ↦ (hermiteSquareNodalPoly S).eval t) x =
      ((2 * S.card).factorial : ℝ) := by
  rw [iteratedDeriv_poly_eval]
  let W := hermiteSquareNodalPoly S
  set D := derivative^[2 * S.card] W
  have hW_deg : W.natDegree = 2 * S.card := natDegree_hermiteSquareNodalPoly S
  have hD_deg : D.natDegree = 0 := by
    have hle : D.natDegree ≤ 0 := (natDegree_iterate_derivative W (2 * S.card)).trans (by omega)
    exact Nat.eq_zero_of_le_zero hle
  rw [eq_C_of_natDegree_eq_zero hD_deg, eval_C]
  dsimp [D]
  rw [coeff_iterate_derivative, zero_add, ← hW_deg, coeff_natDegree,
    (monic_hermiteSquareNodalPoly S).leadingCoeff, nsmul_eq_mul, mul_one,
    hW_deg, Nat.descFactorial_self]

private lemma iteratedDeriv_poly_eq_zero_of_natDegree_lt {p : ℝ[X]} {k : ℕ}
    (hk : p.natDegree < k) (x : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ p.eval t) x = 0 := by
  rw [iteratedDeriv_poly_eval]
  have h0 : derivative^[k] p = 0 := iterate_derivative_eq_zero hk
  simp [h0]

private lemma hermiteInterp_remainder_at {S : Finset ℝ} (hS : S.Nonempty)
    (hS_sub : (S : Set ℝ) ⊆ Set.Ico (-1 : ℝ) 1) {f : ℝ → ℝ}
    (hf : TauCeti.CompletelyMonotoneOn f (Set.Ioc 0 4)) {p : ℝ[X]}
    (hp_deg : p.natDegree ≤ 2 * S.card - 1)
    (hp_val : ∀ t ∈ S, p.eval t = f (2 - 2 * t))
    (hp_deriv : ∀ t ∈ S,
      (Polynomial.derivative p).eval t =
        derivWithin (fun u ↦ f (2 - 2 * u)) (Set.Ico (-1) 1) t)
    {u : ℝ} (hu : u ∈ Set.Ico (-1 : ℝ) 1) (hu_not : u ∉ S) :
    ∃ ξ ∈ Ioo (-1 : ℝ) 1,
      f (2 - 2 * u) - p.eval u =
        (hermiteSquareNodalPoly S).eval u *
          (iteratedDeriv (2 * S.card) (fun t ↦ f (2 - 2 * t)) ξ /
            ((2 * S.card).factorial : ℝ)) := by
  let W := hermiteSquareNodalPoly S
  have hW_pos : 0 < W.eval u := by
    dsimp [W, hermiteSquareNodalPoly]
    rw [eval_prod]
    exact Finset.prod_pos fun s hs ↦ by
      simp only [eval_pow, eval_sub, eval_X, eval_C]
      exact sq_pos_of_ne_zero (sub_ne_zero.mpr (fun h ↦ hu_not (h ▸ hs)))
  let g : ℝ → ℝ := fun t ↦ f (2 - 2 * t)
  let b := (g u - p.eval u) / W.eval u
  let h : ℝ[X] := p + C b * W
  let τ : ℝ → ℝ := fun t ↦ g t - h.eval t
  have hg_cd : ContDiffOn ℝ (⊤ : ℕ∞) g (Set.Ico (-1 : ℝ) 1) := contDiffOn_chordal_transform hf
  have hτ_cd : ContDiffOn ℝ ((2 * S.card : ℕ) : WithTop ℕ∞) τ (Set.Ico (-1 : ℝ) 1) :=
    (hg_cd.of_le (WithTop.coe_le_coe.mpr le_top)).sub (poly_contDiff h _).contDiffOn
  have hT_sub : ((insert u S : Finset ℝ) : Set ℝ) ⊆ Ico (-1 : ℝ) 1 := by
    intro t ht
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp ht) with rfl | htS
    · exact hu
    · exact hS_sub htS
  have hW_zero : ∀ t ∈ S, W.eval t = 0 := fun t ht ↦ by
    dsimp [W, hermiteSquareNodalPoly]
    rw [eval_prod]
    exact Finset.prod_eq_zero ht (by simp)
  have hdW_zero : ∀ t ∈ S, (derivative W).eval t = 0 := fun t ht ↦ by
    have hdvd : (X - C t) ^ 2 ∣ W :=
      Finset.dvd_prod_of_mem _ ht
    obtain ⟨r, hr⟩ := hdvd
    rw [hr, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C]
    simp
  have hT_zero : ∀ t ∈ insert u S, τ t = 0 := fun t ht ↦ by
    dsimp [τ, h]
    rcases Finset.mem_insert.mp ht with rfl | htS
    · simp only [eval_add, eval_mul, eval_C]
      rw [div_mul_cancel₀ _ hW_pos.ne']
      ring
    · simp only [eval_add, eval_mul, eval_C, hp_val t htS, hW_zero t htS, mul_zero, add_zero]
      dsimp [g]
      exact sub_self _
  have hS_deriv : ∀ t ∈ S, derivWithin τ (Ico (-1 : ℝ) 1) t = 0 := fun t ht ↦ by
    have ht_Ico : t ∈ Ico (-1 : ℝ) 1 := hS_sub ht
    have hdiff_g : DifferentiableWithinAt ℝ g (Ico (-1 : ℝ) 1) t :=
      (hg_cd.differentiableOn (by simp)) t ht_Ico
    have hdiff_h : DifferentiableWithinAt ℝ (fun z ↦ h.eval z) (Ico (-1 : ℝ) 1) t :=
      h.differentiableAt.differentiableWithinAt
    dsimp [τ]
    have hsub : derivWithin (fun z ↦ g z - h.eval z) (Ico (-1 : ℝ) 1) t =
        derivWithin g (Ico (-1 : ℝ) 1) t -
          derivWithin (fun z ↦ h.eval z) (Ico (-1 : ℝ) 1) t :=
      derivWithin_sub hdiff_g hdiff_h
    have hdh : derivWithin (fun z ↦ h.eval z) (Ico (-1 : ℝ) 1) t = (derivative h).eval t :=
      (h.hasDerivAt t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ico (-1) 1 t ht_Ico)
    rw [hsub, hdh]
    dsimp [h]
    rw [derivative_add, derivative_C_mul, eval_add, eval_mul, eval_C, hp_deriv t ht,
      hdW_zero t ht, mul_zero, add_zero]
    dsimp [g]
    exact sub_self _
  have hcard : 2 * S.card + 1 ≤ (insert u S).card + S.card := by
    rw [Finset.card_insert_of_notMem hu_not]
    omega
  have hK : 2 ≤ 2 * S.card := by have := hS.card_pos; omega
  obtain ⟨ξ, hξ_Ioo, hξ_zero⟩ :=
    exists_zero_iteratedDeriv_of_double_nodes_Ico hK hτ_cd hT_sub
      (Finset.subset_insert u S) hT_zero hS_deriv hcard
  have hτ_fn : τ = g - fun t ↦ h.eval t := rfl
  have hcd_g : ContDiffAt ℝ ((2 * S.card : ℕ) : WithTop ℕ∞) g ξ :=
    (hg_cd.contDiffAt (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hξ_Ioo)
      Ioo_subset_Ico_self)).of_le (WithTop.coe_le_coe.mpr le_top)
  rw [hτ_fn, iteratedDeriv_sub hcd_g (poly_contDiff h _).contDiffAt] at hξ_zero
  have hh_deriv : iteratedDeriv (2 * S.card) (fun t ↦ h.eval t) ξ =
      b * ((2 * S.card).factorial : ℝ) := by
    have hh_fn : (fun t : ℝ ↦ h.eval t) = fun t : ℝ ↦ p.eval t + b • W.eval t := by
      ext t; simp [h]
    rw [hh_fn, iteratedDeriv_fun_add (poly_contDiff p _).contDiffAt
        ((poly_contDiff W _).contDiffAt.const_smul b),
      iteratedDeriv_fun_const_smul_field,
      iteratedDeriv_poly_eq_zero_of_natDegree_lt (by have := hS.card_pos; omega),
      zero_add, iteratedDeriv_hermiteSquareNodalPoly_top, smul_eq_mul]
  have hb_eq : b = iteratedDeriv (2 * S.card) g ξ / ((2 * S.card).factorial : ℝ) := by
    have hfact_ne : ((2 * S.card).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hmul : b * ((2 * S.card).factorial : ℝ) = iteratedDeriv (2 * S.card) g ξ := by
      linarith
    exact eq_div_of_mul_eq hfact_ne hmul
  refine ⟨ξ, hξ_Ioo, ?_⟩
  rw [← hb_eq]
  dsimp [b, g, W]
  rw [mul_div_cancel₀ _ hW_pos.ne']

/-- **Hermite Interpolation Lower Bound for Completely Monotone Potentials**: if $S \subset
[-1, 1)$ is nonempty, $f$ is completely monotone on $(0, 4]$, and $p \in \mathbb{R}[X]$ is the
Hermite interpolant of $g(u) = f(2 - 2u)$ on $S$, then $p(u) \le f(2 - 2u)$ for all
$u \in [-1, 1)$. -/
theorem hermiteInterp_le_of_completelyMonotoneOn {S : Finset ℝ} (hS : S.Nonempty)
    (hS_sub : (S : Set ℝ) ⊆ Set.Ico (-1 : ℝ) 1) {f : ℝ → ℝ}
    (hf : TauCeti.CompletelyMonotoneOn f (Set.Ioc 0 4)) {p : ℝ[X]}
    (hp_deg : p.natDegree ≤ 2 * S.card - 1)
    (hp_val : ∀ t ∈ S, p.eval t = f (2 - 2 * t))
    (hp_deriv : ∀ t ∈ S,
      (Polynomial.derivative p).eval t =
        derivWithin (fun u ↦ f (2 - 2 * u)) (Set.Ico (-1) 1) t)
    {u : ℝ} (hu : u ∈ Set.Ico (-1 : ℝ) 1) :
    p.eval u ≤ f (2 - 2 * u) := by
  by_cases huS : u ∈ S
  · exact (hp_val u huS).le
  · obtain ⟨ξ, hξ, hrem⟩ :=
      hermiteInterp_remainder_at hS hS_sub hf hp_deg hp_val hp_deriv hu huS
    have hW_nn : 0 ≤ (hermiteSquareNodalPoly S).eval u := by
      rw [hermiteSquareNodalPoly, eval_prod]
      exact Finset.prod_nonneg fun s _ ↦ by simp [sq_nonneg]
    have hd_nn : 0 ≤ iteratedDeriv (2 * S.card) (fun t ↦ f (2 - 2 * t)) ξ /
        ((2 * S.card).factorial : ℝ) :=
      div_nonneg (iteratedDeriv_chordal_nonneg hf (2 * S.card) hξ) (by positivity)
    linarith [mul_nonneg hW_nn hd_nn]

/-- **Strict Hermite Interpolation Lower Bound on $[-1, 1) \setminus S$**: when in addition
$(-1)^n f^{(n)}(r) > 0$ on $(0, 4)$ for all $n \ge 0$, one has $p(u) < f(2 - 2u)$ strictly for
all $u \in [-1, 1) \setminus S$. -/
theorem hermiteInterp_lt_of_strict {S : Finset ℝ} (hS : S.Nonempty)
    (hS_sub : (S : Set ℝ) ⊆ Set.Ico (-1 : ℝ) 1) {f : ℝ → ℝ}
    (hf : TauCeti.CompletelyMonotoneOn f (Set.Ioc 0 4))
    (hf_strict : ∀ n : ℕ, ∀ r ∈ Set.Ioo (0 : ℝ) 4, 0 < (-1) ^ n * iteratedDeriv n f r)
    {p : ℝ[X]} (hp_deg : p.natDegree ≤ 2 * S.card - 1)
    (hp_val : ∀ t ∈ S, p.eval t = f (2 - 2 * t))
    (hp_deriv : ∀ t ∈ S,
      (Polynomial.derivative p).eval t =
        derivWithin (fun u ↦ f (2 - 2 * u)) (Set.Ico (-1) 1) t)
    {u : ℝ} (hu : u ∈ Set.Ico (-1 : ℝ) 1) (hu_not : u ∉ S) :
    p.eval u < f (2 - 2 * u) := by
  obtain ⟨ξ, hξ, hrem⟩ :=
    hermiteInterp_remainder_at hS hS_sub hf hp_deg hp_val hp_deriv hu hu_not
  have hW_pos : 0 < (hermiteSquareNodalPoly S).eval u := by
    rw [hermiteSquareNodalPoly, eval_prod]
    exact Finset.prod_pos fun s hs ↦ by
      simp only [eval_pow, eval_sub, eval_X, eval_C]
      exact sq_pos_of_ne_zero (sub_ne_zero.mpr (fun h ↦ hu_not (h ▸ hs)))
  have hd_pos : 0 < iteratedDeriv (2 * S.card) (fun t ↦ f (2 - 2 * t)) ξ /
      ((2 * S.card).factorial : ℝ) :=
    div_pos (iteratedDeriv_chordal_pos hf hf_strict (2 * S.card) hξ) (by positivity)
  linarith [mul_pos hW_pos hd_pos]

/-- **Strict Endpoint Lower Bound $p(1) < f(0)$**: if $f$ is continuous on $[0, 4]$, completely
monotone on $(0, 4]$, and satisfies $(-1)^n f^{(n)}(r) > 0$ on $(0, 4)$ for all $n \ge 0$, then the
Hermite interpolant $p$ of $t \mapsto f(2 - 2t)$ at $S \subset [-1, 1)$ satisfies $p(1) < f(0)$. -/
theorem hermiteInterp_eval_one_lt_of_strict {S : Finset ℝ} (hS : S.Nonempty)
    (hS_sub : (S : Set ℝ) ⊆ Set.Ico (-1 : ℝ) 1) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc 0 4))
    (hf : TauCeti.CompletelyMonotoneOn f (Set.Ioc 0 4))
    (hf_strict : ∀ n : ℕ, ∀ r ∈ Set.Ioo (0 : ℝ) 4, 0 < (-1) ^ n * iteratedDeriv n f r)
    {p : ℝ[X]} (hp_deg : p.natDegree ≤ 2 * S.card - 1)
    (hp_val : ∀ t ∈ S, p.eval t = f (2 - 2 * t))
    (hp_deriv : ∀ t ∈ S,
      (Polynomial.derivative p).eval t =
        derivWithin (fun u ↦ f (2 - 2 * u)) (Set.Ico (-1) 1) t) :
    p.eval 1 < f 0 := by
  let M := S.max' hS
  have hM_mem : M ∈ Set.Ico (-1 : ℝ) 1 := hS_sub (S.max'_mem hS)
  let s₀ : ℝ := (M + 1) / 2
  have hs₀_gt : M < s₀ := by dsimp [s₀]; linarith [hM_mem.2]
  have hs₀_lt : s₀ < 1 := by dsimp [s₀]; linarith [hM_mem.2]
  have hs₀_Ico : s₀ ∈ Set.Ico (-1 : ℝ) 1 := ⟨by linarith [hM_mem.1, hs₀_gt], hs₀_lt⟩
  have hs₀_not : s₀ ∉ S := fun h ↦ not_lt_of_ge (S.le_max' s₀ h) hs₀_gt
  let W := hermiteSquareNodalPoly S
  have hW_pos : ∀ x : ℝ, s₀ ≤ x → 0 < W.eval x := fun x hx ↦ by
    dsimp [W, hermiteSquareNodalPoly]
    rw [eval_prod]
    exact Finset.prod_pos fun s hs ↦ by
      simp only [eval_pow, eval_sub, eval_X, eval_C]
      have hle : s ≤ M := S.le_max' s hs
      exact sq_pos_of_ne_zero (by linarith)
  let g : ℝ → ℝ := fun t ↦ f (2 - 2 * t)
  have hs₀_gap : p.eval s₀ < g s₀ :=
    hermiteInterp_lt_of_strict hS hS_sub hf hf_strict hp_deg hp_val hp_deriv hs₀_Ico hs₀_not
  let c : ℝ := (g s₀ - p.eval s₀) / W.eval s₀
  have hc_pos : 0 < c := div_pos (sub_pos.mpr hs₀_gap) (hW_pos s₀ le_rfl)
  let h₁ : ℝ[X] := p + C c * W
  have hh₁_deg : h₁.natDegree ≤ 2 * S.card :=
    (natDegree_add_le _ _).trans (max_le (by omega)
      ((natDegree_C_mul_le _ _).trans (natDegree_hermiteSquareNodalPoly S).le))
  have hh₁_s₀ : h₁.eval s₀ = g s₀ := by
    dsimp [h₁, c]
    simp only [eval_add, eval_mul, eval_C]
    rw [div_mul_cancel₀ _ (hW_pos s₀ le_rfl).ne']
    ring
  have hh₁_val : ∀ t ∈ S, h₁.eval t = g t := fun t ht ↦ by
    dsimp [h₁, W, hermiteSquareNodalPoly]
    simp only [eval_add, eval_mul, eval_C, hp_val t ht, eval_prod]
    rw [Finset.prod_eq_zero ht (by simp), mul_zero, add_zero]
  have hh₁_deriv : ∀ t ∈ S, (derivative h₁).eval t = derivWithin g (Ico (-1) 1) t :=
    fun t ht ↦ by
      dsimp [h₁, W, hermiteSquareNodalPoly]
      have hdvd : (X - C t) ^ 2 ∣ ∏ s ∈ S, (X - C s) ^ 2 := Finset.dvd_prod_of_mem _ ht
      obtain ⟨r, hr⟩ := hdvd
      rw [derivative_add, derivative_C_mul, eval_add, eval_mul, eval_C, hp_deriv t ht, hr,
        derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C]
      simp [g]
  have hg_above : ∀ x ∈ Ioo s₀ 1, h₁.eval x < g x := by
    intro x hx
    have hx_Ico : x ∈ Ico (-1 : ℝ) 1 := ⟨le_trans hs₀_Ico.1 hx.1.le, hx.2⟩
    have hx_not_S : x ∉ S := fun h ↦ not_lt_of_ge (S.le_max' x h) (hs₀_gt.trans hx.1)
    have hprod_pos : 0 < (x - s₀) * W.eval x := mul_pos (sub_pos.mpr hx.1) (hW_pos x hx.1.le)
    let P_ext : ℝ[X] := (X - C s₀) * W
    have hP_ext_monic : P_ext.Monic := (monic_X_sub_C s₀).mul (monic_hermiteSquareNodalPoly S)
    have hP_ext_deg : P_ext.natDegree = 2 * S.card + 1 := by
      rw [Monic.natDegree_mul (monic_X_sub_C s₀) (monic_hermiteSquareNodalPoly S),
        natDegree_X_sub_C, natDegree_hermiteSquareNodalPoly]
      ring
    have hP_ext_eval : ∀ t : ℝ, P_ext.eval t = (t - s₀) * W.eval t := fun t ↦ by simp [P_ext]
    let d : ℝ := (g x - h₁.eval x) / P_ext.eval x
    let h₂ : ℝ[X] := h₁ + C d * P_ext
    let τ : ℝ → ℝ := fun t ↦ g t - h₂.eval t
    have hg_cd : ContDiffOn ℝ (⊤ : ℕ∞) g (Ico (-1 : ℝ) 1) := contDiffOn_chordal_transform hf
    have hτ_cd : ContDiffOn ℝ ((2 * S.card + 1 : ℕ) : WithTop ℕ∞) τ (Ico (-1 : ℝ) 1) :=
      (hg_cd.of_le (WithTop.coe_le_coe.mpr le_top)).sub (poly_contDiff h₂ _).contDiffOn
    let T : Finset ℝ := insert x (insert s₀ S)
    have hT_sub : (T : Set ℝ) ⊆ Ico (-1 : ℝ) 1 := by
      intro t ht
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp ht) with rfl | ht'
      · exact hx_Ico
      · rcases Finset.mem_insert.mp ht' with rfl | htS
        · exact hs₀_Ico
        · exact hS_sub htS
    have hT_zero : ∀ t ∈ T, τ t = 0 := fun t ht ↦ by
      dsimp [τ, h₂]
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · simp only [eval_add, eval_mul, eval_C]
        rw [div_mul_cancel₀ _ (by rw [hP_ext_eval]; exact hprod_pos.ne')]
        ring
      · rcases Finset.mem_insert.mp ht' with rfl | htS
        · simp [hh₁_s₀, hP_ext_eval]
        · have hWt : W.eval t = 0 := by
            dsimp [W, hermiteSquareNodalPoly]
            rw [eval_prod]
            exact Finset.prod_eq_zero htS (by simp)
          simp [hh₁_val t htS, hP_ext_eval, hWt]
    have hS_deriv : ∀ t ∈ S, derivWithin τ (Ico (-1 : ℝ) 1) t = 0 := fun t ht ↦ by
      have ht_Ico : t ∈ Ico (-1 : ℝ) 1 := hS_sub ht
      have hdiff_g : DifferentiableWithinAt ℝ g (Ico (-1 : ℝ) 1) t :=
        (hg_cd.differentiableOn (by simp)) t ht_Ico
      have hdiff_h₂ : DifferentiableWithinAt ℝ (fun z ↦ h₂.eval z) (Ico (-1 : ℝ) 1) t :=
        h₂.differentiableAt.differentiableWithinAt
      have hsub : derivWithin (fun z ↦ g z - h₂.eval z) (Ico (-1 : ℝ) 1) t =
          derivWithin g (Ico (-1 : ℝ) 1) t -
            derivWithin (fun z ↦ h₂.eval z) (Ico (-1 : ℝ) 1) t :=
        derivWithin_sub hdiff_g hdiff_h₂
      have hdh₂ : derivWithin (fun z ↦ h₂.eval z) (Ico (-1 : ℝ) 1) t = (derivative h₂).eval t :=
        (h₂.hasDerivAt t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ico (-1) 1 t ht_Ico)
      dsimp [τ]
      rw [hsub, hdh₂]
      dsimp [h₂, P_ext, W, hermiteSquareNodalPoly]
      have hdvd : (X - C t) ^ 2 ∣ ∏ s ∈ S, (X - C s) ^ 2 := Finset.dvd_prod_of_mem _ ht
      obtain ⟨r, hr⟩ := hdvd
      rw [derivative_add, derivative_C_mul, eval_add, eval_mul, eval_C, hh₁_deriv t ht,
        hr, derivative_mul, derivative_mul, derivative_pow, derivative_sub, derivative_X,
        derivative_C]
      simp
    have hx_not_ins : x ∉ insert s₀ S := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hx.1.ne', hx_not_S⟩
    have hcard : (2 * S.card + 1) + 1 ≤ T.card + S.card := by
      have hs₀_not' : s₀ ∉ S := hs₀_not
      have hTc : T.card = S.card + 2 := by
        dsimp [T]
        rw [Finset.card_insert_of_notMem hx_not_ins, Finset.card_insert_of_notMem hs₀_not']
      omega
    obtain ⟨η, hη_Ioo, hη_zero⟩ :=
      exists_zero_iteratedDeriv_of_double_nodes_Ico (K := 2 * S.card + 1)
        (by have := hS.card_pos; omega)
        hτ_cd hT_sub
        (Finset.Subset.trans (Finset.subset_insert s₀ S) (Finset.subset_insert x _))
        hT_zero hS_deriv hcard
    have hτ_fn : τ = g - fun t ↦ h₂.eval t := rfl
    have hcd_g : ContDiffAt ℝ ((2 * S.card + 1 : ℕ) : WithTop ℕ∞) g η :=
      (hg_cd.contDiffAt (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hη_Ioo)
        Ioo_subset_Ico_self)).of_le (WithTop.coe_le_coe.mpr le_top)
    rw [hτ_fn, iteratedDeriv_sub hcd_g (poly_contDiff h₂ _).contDiffAt] at hη_zero
    have hP_top : iteratedDeriv (2 * S.card + 1) (fun t ↦ P_ext.eval t) η =
        ((2 * S.card + 1).factorial : ℝ) := by
      rw [iteratedDeriv_poly_eval]
      set D := derivative^[2 * S.card + 1] P_ext
      have hD_deg : D.natDegree = 0 := Nat.eq_zero_of_le_zero
        ((natDegree_iterate_derivative P_ext (2 * S.card + 1)).trans (by omega))
      rw [eq_C_of_natDegree_eq_zero hD_deg, eval_C]
      change ((derivative^[2 * S.card + 1] P_ext).coeff 0) = ((2 * S.card + 1).factorial : ℝ)
      rw [coeff_iterate_derivative, zero_add, ← hP_ext_deg, coeff_natDegree,
        hP_ext_monic.leadingCoeff, nsmul_eq_mul, mul_one, hP_ext_deg, Nat.descFactorial_self]
    have hh₂_deriv : iteratedDeriv (2 * S.card + 1) (fun t ↦ h₂.eval t) η =
        d * ((2 * S.card + 1).factorial : ℝ) := by
      have hh₂_fn : (fun t : ℝ ↦ h₂.eval t) = fun t : ℝ ↦ h₁.eval t + d • P_ext.eval t := by
        ext t; simp [h₂]
      rw [hh₂_fn, iteratedDeriv_fun_add (poly_contDiff h₁ _).contDiffAt
          ((poly_contDiff P_ext _).contDiffAt.const_smul d),
        iteratedDeriv_fun_const_smul_field,
        iteratedDeriv_poly_eq_zero_of_natDegree_lt (by omega),
        zero_add, hP_top, smul_eq_mul]
    have hd_pos : 0 < d := by
      have hmul : d * ((2 * S.card + 1).factorial : ℝ) =
          iteratedDeriv (2 * S.card + 1) g η := by linarith
      have hpos_g := iteratedDeriv_chordal_pos hf hf_strict (2 * S.card + 1) hη_Ioo
      rw [← hmul] at hpos_g
      exact pos_of_mul_pos_left hpos_g (by positivity)
    have hgap : g x - h₁.eval x = d * P_ext.eval x := by
      dsimp [d]; rw [div_mul_cancel₀ _ (by rw [hP_ext_eval]; exact hprod_pos.ne')]
    rw [hP_ext_eval] at hgap
    linarith [mul_pos hd_pos hprod_pos]
  have hg_cont : ContinuousOn g (Icc (-1 : ℝ) 1) := by
    have hmaps : MapsTo (fun t : ℝ ↦ 2 - 2 * t) (Icc (-1 : ℝ) 1) (Icc (0 : ℝ) 4) := fun t ht ↦
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact hf_cont.comp
      (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn hmaps
  have hlim_g : Tendsto g (𝓝[<] (1 : ℝ)) (𝓝 (g 1)) := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT hs₀_lt]
    exact (hg_cont 1 (right_mem_Icc.mpr (by norm_num))).mono_left
      (nhdsWithin_mono 1
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by linarith [hs₀_Ico.1]) le_rfl)))
  have hlim_h : Tendsto (fun x : ℝ ↦ h₁.eval x) (𝓝[<] (1 : ℝ)) (𝓝 (h₁.eval 1)) :=
    (poly_contDiff h₁ 0).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hle_ev : ∀ᶠ x in 𝓝[<] (1 : ℝ), h₁.eval x ≤ g x :=
    Filter.eventually_of_mem (Ioo_mem_nhdsLT hs₀_lt) fun x hx ↦ (hg_above x hx).le
  have hle_one : h₁.eval 1 ≤ g 1 := le_of_tendsto_of_tendsto hlim_h hlim_g hle_ev
  have hW_one : 0 < W.eval 1 := hW_pos 1 hs₀_lt.le
  have hh₁_one : h₁.eval 1 = p.eval 1 + c * W.eval 1 := by simp [h₁]
  have hg1 : g 1 = f 0 := by dsimp [g]; norm_num
  rw [hh₁_one, hg1] at hle_one
  linarith [mul_pos hc_pos hW_one]

end Quadrature

end
