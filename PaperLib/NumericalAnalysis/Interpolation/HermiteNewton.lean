module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Basic.Real.Basic
public import TauCeti.Analysis.CompletelyMonotone.Basic

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Two-Pass Newton Nodal Basis and Rolle Divided Differences for Hermite Interpolation

Constructs the two-pass Newton nodal basis on $m$ strictly increasing real nodes $t_0 < \dots <
t_{m-1}$ in $[-1, 1)$ and proves the iterated Rolle divided-difference representation for Hermite
interpolants of reflected completely monotone potentials $g(u) = f(2 - 2u)$ under standard Lean
axioms:

1. **Two-pass Newton nodal basis (`PaperLib.NumericalAnalysis.twoPassNodalBasis`)**:
   Orders the $2m$ Hermite interpolation nodes in two passes $(t_0, \dots, t_{m-1}, t_0, \dots,
   t_{m-1})$, yielding monic degree-$r$ polynomials $B_r$ with $B_r = \prod_{i < r} (X - t_i)$ for
   $r \le m$, $B_{m+q} = B_m B_q$, divisibility $B_a \mid B_b$ ($a \le b$), and triangular Newton
   basis expansions (`exists_eq_sum_twoPassNodalBasis`).
2. **Iterated Rolle divided-difference formula (`twoPassHermite_coeff_eq_iteratedDeriv`)**:
   When $m \ge 2$ and $p = \sum_{j=0}^{2m-1} d_j B_j$ matches $g(u) = f(2 - 2u)$ and its
   within-derivative on $[-1, 1)$ at $\{t_0, \dots, t_{m-1}\}$, every Newton coefficient $d_r$ for
   $1 \le r \le 2m - 1$ equals $(-2)^r f^{(r)}(2 - 2\xi_r) / r!$ at an interior point $\xi_r \in
   (-1, 1)$.

## Main definitions

* `PaperLib.NumericalAnalysis.twoPassNodalBasis`: monic degree-$r$ Newton nodal polynomial cycling
  through `m` nodes in two passes.

## Main results

* `PaperLib.NumericalAnalysis.monic_twoPassNodalBasis`,
  `PaperLib.NumericalAnalysis.natDegree_twoPassNodalBasis`,
  `PaperLib.NumericalAnalysis.twoPassNodalBasis_of_le`,
  `PaperLib.NumericalAnalysis.twoPassNodalBasis_add_nodes`,
  `PaperLib.NumericalAnalysis.twoPassNodalBasis_dvd_of_le`,
  `PaperLib.NumericalAnalysis.exists_eq_sum_twoPassNodalBasis`
* `PaperLib.NumericalAnalysis.twoPassHermite_coeff_eq_iteratedDeriv`,
  `PaperLib.NumericalAnalysis.twoPassHermite_coeff_nonneg`,
  `PaperLib.NumericalAnalysis.twoPassHermite_coeff_pos`,
  `PaperLib.NumericalAnalysis.exists_strictMono_fin_of_card_eq`,
  `PaperLib.NumericalAnalysis.derivWithin_chordal_nonneg`,
  `PaperLib.NumericalAnalysis.deriv_props_strict_completelyMonotoneOn_Ioc`

## References

* P. J. Davis, *Interpolation and Approximation*, Blaisdell Publishing Co., New York, 1963,
  Sections 2.7 and 3.5.
* H. Cohn and A. Kumar, *Universally optimal distribution of points on spheres*, J. Amer. Math.
  Soc. **20** (2007), no. 1, 99–148, Sections 3 and 5.
* Sergiy Borodachov, *Min-Max Polarization for Certain Classes of Sharp Configurations on the
  Sphere*, arXiv:2203.13756 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset Filter Polynomial Set TauCeti
open scoped Topology

attribute [local instance 10] Classical.propDecidable

namespace PaperLib.NumericalAnalysis

/-! ### 1. Two-Pass Newton Nodal Polynomial Basis -/

/-- The degree-$r$ monic two-pass Newton basis polynomial $\prod_{j=0}^{r-1} (X - t_{j \bmod m})$
associated with $m \ge 1$ nodes $t : \mathrm{Fin}\,m \to \mathbb{R}$. -/
def twoPassNodalBasis {m : ℕ} (hm : 1 ≤ m) (t : Fin m → ℝ) (r : ℕ) : ℝ[X] :=
  ∏ j ∈ Finset.range r, (Polynomial.X - Polynomial.C (t ⟨j % m, Nat.mod_lt j hm⟩))

/-- At degree $0$, the two-pass Newton basis polynomial is $1$. -/
@[simp]
theorem twoPassNodalBasis_zero {m : ℕ} (hm : 1 ≤ m) (t : Fin m → ℝ) :
    twoPassNodalBasis hm t 0 = 1 := by
  simp [twoPassNodalBasis]

/-- Every two-pass Newton basis polynomial is monic. -/
theorem monic_twoPassNodalBasis {m : ℕ} (hm : 1 ≤ m) (t : Fin m → ℝ) (r : ℕ) :
    (twoPassNodalBasis hm t r).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _

/-- The degree of `twoPassNodalBasis hm t r` is $r$. -/
@[simp]
theorem natDegree_twoPassNodalBasis {m : ℕ} (hm : 1 ≤ m) (t : Fin m → ℝ) (r : ℕ) :
    (twoPassNodalBasis hm t r).natDegree = r := by
  rw [twoPassNodalBasis,
    Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
  simp

/-- In the first pass ($r \le m$), `twoPassNodalBasis` is the partial nodal product
$\prod_{i < r} (X - t_i)$. -/
theorem twoPassNodalBasis_of_le {m : ℕ} (hm : 1 ≤ m) (t : Fin m → ℝ) {r : ℕ} (hr : r ≤ m) :
    twoPassNodalBasis hm t r =
      ∏ i : Fin r, (Polynomial.X - Polynomial.C (t (Fin.castLE hr i))) := by
  rw [twoPassNodalBasis, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hmod : i.val % m = i.val := Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt hr)
  congr 3; ext; exact hmod

/-- Shifting the index by $m$ multiplies by the full nodal polynomial $B_m$. -/
theorem twoPassNodalBasis_add_nodes {m : ℕ} (hm : 1 ≤ m) (t : Fin m → ℝ) (q : ℕ) :
    twoPassNodalBasis hm t (m + q) = twoPassNodalBasis hm t m * twoPassNodalBasis hm t q := by
  rw [twoPassNodalBasis, Finset.prod_range_add]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  congr 3; ext; exact Nat.add_mod_left m j

/-- Monotonicity of divisibility in the two-pass Newton basis: $B_a \mid B_b$ whenever $a \le b$. -/
theorem twoPassNodalBasis_dvd_of_le {m : ℕ} (hm : 1 ≤ m) (t : Fin m → ℝ) {a b : ℕ}
    (hab : a ≤ b) : twoPassNodalBasis hm t a ∣ twoPassNodalBasis hm t b := by
  rw [twoPassNodalBasis, twoPassNodalBasis, ← Finset.prod_range_mul_prod_Ico _ hab]
  exact dvd_mul_right _ _

/-- Every real polynomial of degree $\le K$ expands in the two-pass Newton basis $B_0, \dots, B_K$.
-/
theorem exists_eq_sum_twoPassNodalBasis {m : ℕ} (hm : 1 ≤ m) (t : Fin m → ℝ) :
    ∀ (K : ℕ) {p : ℝ[X]}, p.natDegree ≤ K →
      ∃ d : ℕ → ℝ, p = ∑ r ∈ Finset.range (K + 1), Polynomial.C (d r) * twoPassNodalBasis hm t r
  | 0, p, hp => ⟨fun _ ↦ p.coeff 0, by
      conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)]
      simp⟩
  | K + 1, p, hp => by
    let α := p.coeff (K + 1)
    let p' := p - Polynomial.C α * twoPassNodalBasis hm t (K + 1)
    have hp'_deg : p'.natDegree ≤ K := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      by_cases hjk : j = K + 1
      · subst hjk
        have htop : (twoPassNodalBasis hm t (K + 1)).coeff (K + 1) = 1 := by
          rw [← (monic_twoPassNodalBasis hm t (K + 1)).leadingCoeff, Polynomial.leadingCoeff,
            natDegree_twoPassNodalBasis]
        rw [htop, mul_one]; dsimp [α]; exact sub_self _
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < j),
          Polynomial.coeff_eq_zero_of_natDegree_lt
            (by rw [natDegree_twoPassNodalBasis]; omega), mul_zero, sub_zero]
    obtain ⟨d, hd⟩ := exists_eq_sum_twoPassNodalBasis hm t K hp'_deg
    refine ⟨fun r ↦ if r = K + 1 then α else d r, ?_⟩
    rw [Finset.sum_range_succ]
    simp only [↓reduceIte]
    have hlow : ∑ r ∈ Finset.range (K + 1),
        Polynomial.C (if r = K + 1 then α else d r) * twoPassNodalBasis hm t r = p' := by
      conv_rhs => rw [hd]
      exact Finset.sum_congr rfl fun r hr ↦ by
        simp [show r ≠ K + 1 by have := Finset.mem_range.mp hr; omega]
    rw [hlow]; dsimp [p']; ring

/-! ### 2. Iterated Rolle Theorem for Confluent Nodes on $[-1, 1)$ -/

private lemma pairwise_lt_sort (S : Finset ℝ) : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hnd : (S.sort (· ≤ ·)).Nodup := Finset.sort_nodup S (· ≤ ·)
  suffices ∀ l : List ℝ, l.Pairwise (· ≤ ·) → l.Nodup → l.Pairwise (· < ·) from this _ hle hnd
  intro l
  induction l with
  | nil => intros; exact List.Pairwise.nil
  | cons a l ih =>
    intro h1 h2
    rw [List.pairwise_cons] at h1 ⊢
    rw [List.nodup_cons] at h2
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
    obtain ⟨w₀, hw₀_Ioo, hw₀_0⟩ :=
      exists_deriv_eq_zero hz01 (hcont.mono (Icc_subset_Icc hz0_Icc.1 hz1_Icc.2))
        (hz0_0.trans hz1_0.symm)
    obtain ⟨l', hlen', hpair', hmem'⟩ :=
      rolle_chain_list hcont z₁ zs htail (fun z hz ↦ hmem z (List.mem_cons_of_mem _ hz))
    refine ⟨w₀ :: l', by simp [hlen'],
      List.pairwise_cons.mpr ⟨fun w hw ↦ hw₀_Ioo.2.trans (hmem' w hw).1, hpair'⟩, fun w hw ↦ ?_⟩
    rcases List.mem_cons.mp hw with rfl | hw_tail
    · refine ⟨hw₀_Ioo.1, ⟨lt_of_le_of_lt hz0_Icc.1 hw₀_Ioo.1, lt_of_lt_of_le hw₀_Ioo.2 hz1_Icc.2⟩,
        hw₀_0, fun z hz ↦ ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hw₀_Ioo.1.ne'
      · rcases List.mem_cons.mp hz' with rfl | hz''
        · exact hw₀_Ioo.2.ne
        · exact (hw₀_Ioo.2.trans ((List.pairwise_cons.mp htail).1 z hz'')).ne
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
    refine ⟨l'.toFinset, ?_,
      fun w hw ↦ (hmem' w (List.mem_toFinset.mp hw)).2.1,
      fun w hw ↦ (hmem' w (List.mem_toFinset.mp hw)).2.2.1, ?_⟩
    · rw [List.toFinset_card_of_nodup (hpair'.imp fun h ↦ h.ne), hlen']
      simpa using hl_len
    · rw [Finset.disjoint_left]
      intro w hw hwS
      exact (hmem' w (List.mem_toFinset.mp hw)).2.2.2 w
        (by rw [← hl_eq]; exact (Finset.mem_sort (· ≤ ·)).mpr hwS) rfl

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
    have hcont_r : ContinuousOn (iteratedDeriv r τ) (Icc c d) :=
      ((ContDiffOn.continuousOn_iteratedDerivWithin hcd_r
        (WithTop.coe_le_coe.mpr le_rfl) isOpen_Ioo.uniqueDiffOn).mono hsub_Icc).congr
        fun z hz ↦ (iteratedDerivWithin_of_isOpen isOpen_Ioo (hsub_Icc hz)).symm
    obtain ⟨S₁, hcard₁, hS₁_sub, hS₁_zero, _⟩ :=
      rolle_step_finset hcont_r (by omega) (fun z hz ↦ ⟨S.min'_le z hz, S.le_max' z hz⟩)
        hS_zero
    have hS₁_Ioo : (S₁ : Set ℝ) ⊆ Ioo a b := hS₁_sub.trans (Ioo_subset_Icc_self.trans hsub_Icc)
    have hcd_rk : ContDiffOn ℝ (((r + 1) + k : ℕ) : WithTop ℕ∞) τ (Ioo a b) := by
      rwa [show ((r + 1) + k : ℕ) = r + (k + 1) by omega]
    obtain ⟨S', hcard', hS'_sub, hS'_zero⟩ :=
      rolle_iterate_Ioo (r + 1) k (by omega) hcd_rk hS₁_Ioo
        (fun w hw ↦ by rw [iteratedDeriv_succ]; exact hS₁_zero w hw)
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
  obtain ⟨W, hW_card, hW_Ioo, hW_zero, hW_disj⟩ :=
    rolle_step_finset (hτ_cd.continuousOn.mono hab_Ico) hT_ne.card_pos
      (fun z hz ↦ ⟨T.min'_le z hz, T.le_max' z hz⟩) hT_zero
  let τ₁ : ℝ → ℝ := derivWithin τ (Ico (-1 : ℝ) 1)
  let S₁ : Finset ℝ := W ∪ S
  have hS₁_card : S₁.card = W.card + S.card :=
    Finset.card_union_of_disjoint (hW_disj.mono_right hS_sub)
  have hS₁_Ico : (S₁ : Set ℝ) ⊆ Ico (-1 : ℝ) 1 := fun z hz ↦ by
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hz) with hzW | hzS
    · exact hab_Ico (Ioo_subset_Icc_self (hW_Ioo hzW))
    · exact hT_sub (hS_sub hzS)
  have hS₁_zero : ∀ z ∈ S₁, τ₁ z = 0 := fun z hz ↦ by
    rcases Finset.mem_union.mp hz with hzW | hzS
    · dsimp [τ₁]
      have hz_Ioo : z ∈ Ioo (-1 : ℝ) 1 :=
        Ioo_subset_Ioo ha_mem.1 hb_mem.2.le (hW_Ioo hzW)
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
  have hτ₁_cont : ContinuousOn τ₁ (Icc c d) :=
    ((ContDiffOn.continuousOn_iteratedDerivWithin hτ_cd1
      (WithTop.coe_le_coe.mpr le_rfl) (uniqueDiffOn_Ico (-1) 1)).mono hcd_Ico).congr
      fun z _ ↦ by simp [τ₁, iteratedDerivWithin_one]
  obtain ⟨S₂, hS₂_card, hS₂_Ioo_cd, hS₂_zero, _⟩ :=
    rolle_step_finset hτ₁_cont (by omega) (fun z hz ↦ ⟨S₁.min'_le z hz, S₁.le_max' z hz⟩)
      hS₁_zero
  have hS₂_Ioo : (S₂ : Set ℝ) ⊆ Ioo (-1 : ℝ) 1 :=
    hS₂_Ioo_cd.trans
      (Ioo_subset_Ioo (hS₁_Ico (S₁.min'_mem hS₁_ne)).1 (hS₁_Ico (S₁.max'_mem hS₁_ne)).2.le)
  have hS₂_zero' : ∀ w ∈ S₂, iteratedDeriv 2 τ w = 0 := fun w hw ↦ by
    have hev : τ₁ =ᶠ[𝓝 w] deriv τ := by
      filter_upwards [isOpen_Ioo.mem_nhds (hS₂_Ioo hw)] with u hu
      exact derivWithin_of_mem_nhds
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hu) Ioo_subset_Ico_self)
    rw [iteratedDeriv_eq_iterate]
    simpa [hev.deriv_eq] using hS₂_zero w hw
  have hτ_cd_Ioo : ContDiffOn ℝ ((2 + (K - 2) : ℕ) : WithTop ℕ∞) τ (Ioo (-1 : ℝ) 1) := by
    rw [show 2 + (K - 2) = K by omega]
    exact hτ_cd.mono Ioo_subset_Ico_self
  obtain ⟨SK, hSK_card, hSK_Ioo, hSK_zero⟩ :=
    rolle_iterate_Ioo 2 (K - 2) (by omega) hτ_cd_Ioo hS₂_Ioo hS₂_zero'
  obtain ⟨ξ, hξ⟩ := Finset.card_pos.mp (by omega : 0 < SK.card)
  refine ⟨ξ, hSK_Ioo hξ, ?_⟩
  rw [show K = 2 + (K - 2) by omega]
  exact hSK_zero ξ hξ

private lemma iteratedDeriv_chordal_transform {f : ℝ → ℝ}
    (hf : TauCeti.CompletelyMonotoneOn f (Set.Ioc 0 4)) :
    ∀ (n : ℕ) {u : ℝ}, u ∈ Set.Ioo (-1 : ℝ) 1 →
      iteratedDeriv n (fun t : ℝ ↦ f (2 - 2 * t)) u =
        (-2 : ℝ) ^ n * iteratedDeriv n f (2 - 2 * u)
  | 0, _, _ => by simp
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

private lemma poly_contDiff (p : ℝ[X]) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun x : ℝ ↦ p.eval x) := by
  have h : (fun x : ℝ ↦ p.eval x) = fun x : ℝ ↦ p.aeval x := by
    ext x; simp [Polynomial.aeval_def]
  rw [h]
  exact Polynomial.contDiff_aeval (𝕜 := ℝ) p n

private lemma iteratedDeriv_poly_top {p : ℝ[X]} {r : ℕ} (hp : p.natDegree ≤ r) (x : ℝ) :
    iteratedDeriv r (fun u ↦ p.eval u) x = p.coeff r * (r.factorial : ℝ) := by
  have hiter : ∀ k : ℕ, ∀ u : ℝ,
      iteratedDeriv k (fun z ↦ p.eval z) u = (Polynomial.derivative^[k] p).eval u := by
    intro k
    induction k with
    | zero => intro u; simp
    | succ k ih =>
      intro u
      rw [iteratedDeriv_succ, funext ih, Function.iterate_succ_apply', Polynomial.deriv]
  rw [hiter r x]
  set D := Polynomial.derivative^[r] p
  have hD_deg : D.natDegree = 0 :=
    Nat.eq_zero_of_le_zero ((Polynomial.natDegree_iterate_derivative p r).trans (by omega))
  rw [Polynomial.eq_C_of_natDegree_eq_zero hD_deg, Polynomial.eval_C]
  dsimp [D]
  rw [Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul,
    mul_comm]

/-- **Two-Pass Newton Divided-Difference Rolle Formula**: for $m \ge 2$, strictly increasing nodes
$t_0 < \dots < t_{m-1}$ in $[-1, 1)$, a completely monotone potential $f$ on $(0, 4]$, and a
polynomial $p = \sum_{j=0}^{2m-1} d_j B_j$ matching $g(u) = f(2 - 2u)$ and its within-derivative on
$[-1, 1)$ at every node $t_i$, each Newton coefficient $d_r$ ($1 \le r \le 2m - 1$) satisfies
$d_r = (-2)^r f^{(r)}(2 - 2\xi) / r!$ for some interior point $\xi \in (-1, 1)$. -/
theorem twoPassHermite_coeff_eq_iteratedDeriv {m : ℕ} (hm : 1 ≤ m) (hm2 : 2 ≤ m)
    {t : Fin m → ℝ} (ht_mono : StrictMono t) (ht_ico : ∀ i : Fin m, t i ∈ Set.Ico (-1 : ℝ) 1)
    {f : ℝ → ℝ} (hf : TauCeti.CompletelyMonotoneOn f (Set.Ioc 0 4))
    {p : ℝ[X]} {d : ℕ → ℝ}
    (hp_sum : p = ∑ j ∈ Finset.range (2 * m), Polynomial.C (d j) * twoPassNodalBasis hm t j)
    (hp_val : ∀ i : Fin m, p.eval (t i) = f (2 - 2 * t i))
    (hp_deriv : ∀ i : Fin m,
      (Polynomial.derivative p).eval (t i) =
        derivWithin (fun u ↦ f (2 - 2 * u)) (Set.Ico (-1) 1) (t i))
    {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * m - 1) :
    ∃ ξ ∈ Set.Ioo (-1 : ℝ) 1,
      d r = ((-2 : ℝ) ^ r * iteratedDeriv r f (2 - 2 * ξ)) / (r.factorial : ℝ) := by
  let g : ℝ → ℝ := fun u ↦ f (2 - 2 * u)
  have hg_cd : ContDiffOn ℝ (⊤ : ℕ∞) g (Set.Ico (-1 : ℝ) 1) := by
    have hmaps : MapsTo (fun u : ℝ ↦ 2 - 2 * u) (Set.Ico (-1 : ℝ) 1) (Set.Ioc (0 : ℝ) 4) :=
      fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
    exact hf.contDiffOn.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)).contDiffOn hmaps
  let p_low : ℝ[X] := ∑ j ∈ Finset.range (r + 1), Polynomial.C (d j) * twoPassNodalBasis hm t j
  have hp_low_deg : p_low.natDegree ≤ r := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
    have hj_le : j ≤ r := by have := Finset.mem_range.mp hj; omega
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      (by rw [natDegree_twoPassNodalBasis]; exact hj_le)
  have hp_low_coeff : p_low.coeff r = d r := by
    dsimp [p_low]
    rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_range_succ, Polynomial.lcoeff_apply,
      Polynomial.coeff_C_mul]
    have hlow : ∑ j ∈ Finset.range r,
        (Polynomial.lcoeff ℝ r) (Polynomial.C (d j) * twoPassNodalBasis hm t j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Polynomial.lcoeff_apply]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt
          ((Polynomial.natDegree_C_mul_le _ _).trans_lt
            (by rw [natDegree_twoPassNodalBasis]; exact Finset.mem_range.mp hj))
    have htop : (twoPassNodalBasis hm t r).coeff r = 1 := by
      rw [← (monic_twoPassNodalBasis hm t r).leadingCoeff, Polynomial.leadingCoeff,
        natDegree_twoPassNodalBasis]
    rw [hlow, zero_add, htop, mul_one]
  have hdvd_diff : twoPassNodalBasis hm t (r + 1) ∣ (p - p_low) := by
    have hsplit : p = p_low + ∑ j ∈ Finset.Ico (r + 1) (2 * m),
        Polynomial.C (d j) * twoPassNodalBasis hm t j := by
      rw [hp_sum, ← Finset.sum_range_add_sum_Ico _ (by omega : r + 1 ≤ 2 * m)]
    have hsub : p - p_low = ∑ j ∈ Finset.Ico (r + 1) (2 * m),
        Polynomial.C (d j) * twoPassNodalBasis hm t j := by
      rw [hsplit, add_sub_cancel_left]
    rw [hsub]
    refine Finset.dvd_sum fun j hj ↦ dvd_mul_of_dvd_right ?_ _
    exact twoPassNodalBasis_dvd_of_le hm t (Finset.mem_Ico.mp hj).1
  by_cases hr_one : r = 1
  · -- Step 1: Mean-value slope at `r = 1` using `m ≥ 2` distinct nodes `t_0 < t_1`.
    subst hr_one
    let i₀ : Fin m := ⟨0, by omega⟩
    let i₁ : Fin m := ⟨1, by omega⟩
    have hlt01 : t i₀ < t i₁ := ht_mono (show i₀ < i₁ by change 0 < 1; omega)
    have hB2 : twoPassNodalBasis hm t 2 =
        (Polynomial.X - Polynomial.C (t i₀)) * (Polynomial.X - Polynomial.C (t i₁)) := by
      rw [twoPassNodalBasis_of_le hm t hm2, Fin.prod_univ_two]; rfl
    obtain ⟨W, hW⟩ := hdvd_diff
    rw [hB2] at hW
    have hev0 : p_low.eval (t i₀) = g (t i₀) := by
      have h := congrArg (Polynomial.eval (t i₀)) hW
      simp at h
      linarith [hp_val i₀]
    have hev1 : p_low.eval (t i₁) = g (t i₁) := by
      have h := congrArg (Polynomial.eval (t i₁)) hW
      simp at h
      linarith [hp_val i₁]
    have hp_low_exp : p_low = Polynomial.C (d 0) +
        Polynomial.C (d 1) * (Polynomial.X - Polynomial.C (t i₀)) := by
      dsimp [p_low]
      rw [Finset.sum_range_succ, Finset.sum_range_one, twoPassNodalBasis_zero,
        twoPassNodalBasis_of_le hm t hm, Fin.prod_univ_one]
      have hi₀_eq : Fin.castLE hm (0 : Fin 1) = i₀ := rfl
      simp [hi₀_eq]
    have hd1_slope : d 1 = (g (t i₁) - g (t i₀)) / (t i₁ - t i₀) := by
      rw [hp_low_exp] at hev0 hev1
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
        Polynomial.eval_X, sub_self, mul_zero, add_zero] at hev0 hev1
      exact (eq_div_iff (sub_pos.mpr hlt01).ne').mpr (by linarith)
    have hsub_Icc : Set.Icc (t i₀) (t i₁) ⊆ Set.Ico (-1 : ℝ) 1 := fun z hz ↦
      ⟨(ht_ico i₀).1.trans hz.1, lt_of_le_of_lt hz.2 (ht_ico i₁).2⟩
    have hsub_Ioo : Set.Ioo (t i₀) (t i₁) ⊆ Set.Ioo (-1 : ℝ) 1 := fun z hz ↦
      ⟨lt_of_le_of_lt (ht_ico i₀).1 hz.1, lt_trans hz.2 (ht_ico i₁).2⟩
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope g hlt01 (hg_cd.continuousOn.mono hsub_Icc)
      ((hg_cd.mono (hsub_Ioo.trans Ioo_subset_Ico_self)).differentiableOn (by simp))
    have hξ_Ioo : ξ ∈ Set.Ioo (-1 : ℝ) 1 := hsub_Ioo hξ
    refine ⟨ξ, hξ_Ioo, ?_⟩
    have hg1 := iteratedDeriv_chordal_transform hf 1 hξ_Ioo
    rw [iteratedDeriv_one] at hg1
    rw [Nat.factorial_one, Nat.cast_one, div_one, ← hg1, hslope, hd1_slope]
  · -- Step 2: Higher degrees `2 ≤ r ≤ 2m - 1` via iterated Rolle on simple/double nodes.
    have hr_ge2 : 2 ≤ r := by omega
    let τ : ℝ → ℝ := fun u ↦ g u - p_low.eval u
    have hτ_cd : ContDiffOn ℝ ((r : ℕ) : WithTop ℕ∞) τ (Set.Ico (-1 : ℝ) 1) :=
      (hg_cd.of_le (WithTop.coe_le_coe.mpr le_top)).sub (poly_contDiff p_low _).contDiffOn
    have hξ_ex : ∃ ξ ∈ Set.Ioo (-1 : ℝ) 1, iteratedDeriv r τ ξ = 0 := by
      by_cases hrm : r < m
      · let hle : r + 1 ≤ m := by omega
        let T : Finset ℝ := (Finset.univ : Finset (Fin (r + 1))).image
          fun i ↦ t (Fin.castLE hle i)
        have hT_card : T.card = r + 1 := by
          dsimp [T]
          rw [Finset.card_image_of_injective _ (f := fun i ↦ t (Fin.castLE hle i))
            (fun i₁ i₂ h12 ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) (ht_mono.injective h12))),
            Finset.card_fin]
        have hT_sub : (T : Set ℝ) ⊆ Set.Ico (-1 : ℝ) 1 := fun z hz ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
          exact ht_ico _
        have hT_zero : ∀ z ∈ T, τ z = 0 := fun z hz ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨W, hW⟩ := hdvd_diff
          rw [twoPassNodalBasis_of_le hm t hle] at hW
          have hev := congrArg (Polynomial.eval (t (Fin.castLE hle i))) hW
          rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_prod,
            Finset.prod_eq_zero (Finset.mem_univ i) (by simp), zero_mul] at hev
          dsimp [τ, g]
          linarith [hp_val (Fin.castLE hle i)]
        exact exists_zero_iteratedDeriv_of_double_nodes_Ico hr_ge2 hτ_cd hT_sub
          (Finset.empty_subset T) hT_zero (by simp) (by simp [hT_card])
      · let q := r - m
        let hqle : q + 1 ≤ m := by omega
        let T : Finset ℝ := Finset.univ.image t
        let S' : Finset ℝ := (Finset.univ : Finset (Fin (q + 1))).image
          fun i ↦ t (Fin.castLE hqle i)
        have hT_card : T.card = m := by
          dsimp [T]
          rw [Finset.card_image_of_injective _ ht_mono.injective, Finset.card_fin]
        have hS'_card : S'.card = q + 1 := by
          dsimp [S']
          rw [Finset.card_image_of_injective _ (f := fun i ↦ t (Fin.castLE hqle i))
            (fun i₁ i₂ h12 ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) (ht_mono.injective h12))),
            Finset.card_fin]
        have hT_sub : (T : Set ℝ) ⊆ Set.Ico (-1 : ℝ) 1 := fun z hz ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
          exact ht_ico i
        have hS'_sub : S' ⊆ T := fun z hz ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
          exact Finset.mem_image_of_mem t (Finset.mem_univ (Fin.castLE hqle i))
        have hB_split : twoPassNodalBasis hm t (r + 1) =
            twoPassNodalBasis hm t m * twoPassNodalBasis hm t (q + 1) := by
          rw [show r + 1 = m + (q + 1) by omega, twoPassNodalBasis_add_nodes]
        have hT_zero : ∀ z ∈ T, τ z = 0 := fun z hz ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨W, hW⟩ := hdvd_diff
          rw [hB_split, twoPassNodalBasis_of_le hm t le_rfl] at hW
          have hev := congrArg (Polynomial.eval (t i)) hW
          rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_prod,
            Finset.prod_eq_zero (Finset.mem_univ i) (by simp), zero_mul, zero_mul] at hev
          dsimp [τ, g]
          linarith [hp_val i]
        have hS'_deriv : ∀ z ∈ S', derivWithin τ (Set.Ico (-1 : ℝ) 1) z = 0 := fun z hz ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
          set idx : Fin m := Fin.castLE hqle i
          have hd1 : (Polynomial.X - Polynomial.C (t idx)) ∣ twoPassNodalBasis hm t m := by
            rw [twoPassNodalBasis_of_le hm t le_rfl]
            exact Finset.dvd_prod_of_mem _ (Finset.mem_univ idx)
          have hd2 : (Polynomial.X - Polynomial.C (t idx)) ∣ twoPassNodalBasis hm t (q + 1) := by
            rw [twoPassNodalBasis_of_le hm t hqle]
            exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
          have hsq_dvd : (Polynomial.X - Polynomial.C (t idx)) ^ 2 ∣ (p - p_low) := by
            rw [sq]
            exact (mul_dvd_mul hd1 hd2).trans (hB_split ▸ hdvd_diff)
          obtain ⟨W, hW⟩ := hsq_dvd
          have hd_zero : (Polynomial.derivative (p - p_low)).eval (t idx) = 0 := by
            rw [hW, Polynomial.derivative_mul, Polynomial.derivative_pow,
              Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C]
            simp
          rw [Polynomial.derivative_sub, Polynomial.eval_sub] at hd_zero
          have hdiff_g : DifferentiableWithinAt ℝ g (Set.Ico (-1 : ℝ) 1) (t idx) :=
            (hg_cd.differentiableOn (by simp)) (t idx) (ht_ico idx)
          have hdiff_p : DifferentiableWithinAt ℝ (fun u ↦ p_low.eval u)
              (Set.Ico (-1 : ℝ) 1) (t idx) :=
            p_low.differentiableAt.differentiableWithinAt
          have hsub : derivWithin (fun z ↦ g z - p_low.eval z) (Set.Ico (-1 : ℝ) 1) (t idx) =
              derivWithin g (Set.Ico (-1 : ℝ) 1) (t idx) -
                derivWithin (fun z ↦ p_low.eval z) (Set.Ico (-1 : ℝ) 1) (t idx) :=
            derivWithin_sub hdiff_g hdiff_p
          dsimp [τ]
          rw [hsub,
            (p_low.hasDerivAt (t idx)).hasDerivWithinAt.derivWithin
              (uniqueDiffOn_Ico (-1) 1 (t idx) (ht_ico idx)),
            ← sub_eq_zero.mp hd_zero, hp_deriv idx]
          exact sub_self _
        exact exists_zero_iteratedDeriv_of_double_nodes_Ico hr_ge2 hτ_cd hT_sub hS'_sub
          hT_zero hS'_deriv (by rw [hT_card, hS'_card]; omega)
    obtain ⟨ξ, hξ_Ioo, hξ_zero⟩ := hξ_ex
    have hcd_g : ContDiffAt ℝ ((r : ℕ) : WithTop ℕ∞) g ξ :=
      (hg_cd.contDiffAt (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hξ_Ioo)
        Ioo_subset_Ico_self)).of_le (WithTop.coe_le_coe.mpr le_top)
    have hτ_fn : τ = g - fun u ↦ p_low.eval u := rfl
    rw [hτ_fn, iteratedDeriv_sub hcd_g (poly_contDiff p_low _).contDiffAt,
      iteratedDeriv_poly_top hp_low_deg ξ, hp_low_coeff] at hξ_zero
    have hfact_ne : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
    refine ⟨ξ, hξ_Ioo, ?_⟩
    rw [← iteratedDeriv_chordal_transform hf r hξ_Ioo]
    exact eq_div_of_mul_eq hfact_ne (by linarith)

/-- Strictly increasing enumeration `Fin m → ℝ` of any finite real set of cardinality `m`. -/
theorem exists_strictMono_fin_of_card_eq {S : Finset ℝ} {m : ℕ} (hcard : S.card = m) :
    ∃ t : Fin m → ℝ, StrictMono t ∧ ∀ i : Fin m, t i ∈ S := by
  let l := S.sort (· ≤ ·)
  have hl_len : l.length = m := (Finset.length_sort (· ≤ ·)).trans hcard
  have hl_pw : l.Pairwise (· < ·) := pairwise_lt_sort S
  let t : Fin m → ℝ := fun i ↦ l.get ⟨i.val, hl_len.symm ▸ i.isLt⟩
  refine ⟨t, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · exact List.pairwise_iff_get.mp hl_pw ⟨i.val, hl_len.symm ▸ i.isLt⟩
      ⟨j.val, hl_len.symm ▸ j.isLt⟩ hij
  · exact (Finset.mem_sort (· ≤ ·)).mp (List.get_mem l ⟨i.val, hl_len.symm ▸ i.isLt⟩)

/-- For $f$ completely monotone on $(0, 4]$, the within-derivative of $u \mapsto f(2 - 2u)$ on
$[-1, 1)$ is nonnegative at every point of $[-1, 1)$. -/
theorem derivWithin_chordal_nonneg {f : ℝ → ℝ}
    (hf : TauCeti.CompletelyMonotoneOn f (Set.Ioc 0 4)) {t : ℝ}
    (ht : t ∈ Set.Ico (-1 : ℝ) 1) :
    0 ≤ derivWithin (fun u ↦ f (2 - 2 * u)) (Set.Ico (-1 : ℝ) 1) t := by
  let g : ℝ → ℝ := fun u ↦ f (2 - 2 * u)
  have hmaps : MapsTo (fun u : ℝ ↦ 2 - 2 * u) (Set.Ico (-1 : ℝ) 1) (Set.Ioc (0 : ℝ) 4) :=
    fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have haff : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ 2 - 2 * u) :=
    contDiff_const.sub (contDiff_const.mul contDiff_id)
  have hcd : ContDiffOn ℝ (⊤ : ℕ∞) g (Set.Ico (-1 : ℝ) 1) :=
    hf.contDiffOn.comp haff.contDiffOn hmaps
  have hnonneg_oo : ∀ u ∈ Ioo (-1 : ℝ) 1, 0 ≤ derivWithin g (Set.Ico (-1 : ℝ) 1) u := by
    intro u hu
    have hu_ico : u ∈ Set.Ico (-1 : ℝ) 1 := Ioo_subset_Ico_self hu
    have h2u : 2 - 2 * u ∈ Set.Ioo (0 : ℝ) 4 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hf_oo : ContDiffOn ℝ (⊤ : ℕ∞) f (Set.Ioo (0 : ℝ) 4) :=
      hf.contDiffOn.mono Ioo_subset_Ioc_self
    have hdiff_f : DifferentiableAt ℝ f (2 - 2 * u) :=
      (hf_oo.differentiableOn (by simp)
        (2 - 2 * u) h2u).differentiableAt (isOpen_Ioo.mem_nhds h2u)
    have haff_u : HasDerivAt (fun z : ℝ ↦ 2 - 2 * z) (-2) u := by
      simpa using ((hasDerivAt_id u).const_mul (2 : ℝ)).const_sub (2 : ℝ)
    have hdg : HasDerivAt g (deriv f (2 - 2 * u) * -2) u :=
      hdiff_f.hasDerivAt.comp u haff_u
    have hdw : derivWithin g (Set.Ico (-1 : ℝ) 1) u = deriv f (2 - 2 * u) * -2 :=
      hdg.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ico (-1) 1 u hu_ico)
    have hsign := hf.neg_one_pow_mul_iteratedDerivWithin_nonneg (uniqueDiffOn_Ioc 0 4) 1
      (Ioo_subset_Ioc_self h2u)
    have heq : iteratedDerivWithin 1 f (Set.Ioc (0 : ℝ) 4) (2 - 2 * u) = deriv f (2 - 2 * u) := by
      rw [iteratedDerivWithin_one]
      exact hdiff_f.hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Ioc 0 4 (2 - 2 * u) (Ioo_subset_Ioc_self h2u))
    rw [heq, pow_one] at hsign
    rw [hdw]
    linarith
  by_cases ht_gt : -1 < t
  · exact hnonneg_oo t ⟨ht_gt, ht.2⟩
  · have htm1 : t = -1 := le_antisymm (not_lt.mp ht_gt) ht.1
    subst htm1
    have hcont : ContinuousOn (iteratedDerivWithin 1 g (Set.Ico (-1 : ℝ) 1))
        (Set.Ico (-1 : ℝ) 1) :=
      ContDiffOn.continuousOn_iteratedDerivWithin hcd (WithTop.coe_le_coe.mpr le_top)
        (uniqueDiffOn_Ico (-1) 1)
    have hcont' : ContinuousOn (derivWithin g (Set.Ico (-1 : ℝ) 1)) (Set.Ico (-1 : ℝ) 1) :=
      hcont.congr fun z _ ↦ by simp [iteratedDerivWithin_one]
    have hlim : Tendsto (derivWithin g (Set.Ico (-1 : ℝ) 1)) (𝓝[>] (-1 : ℝ))
        (𝓝 (derivWithin g (Set.Ico (-1 : ℝ) 1) (-1))) := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT (by norm_num : (-1 : ℝ) < 1)]
      exact (hcont' (-1) (left_mem_Ico.mpr (by norm_num))).mono_left
        (nhdsWithin_mono (-1) Ioo_subset_Ico_self)
    exact ge_of_tendsto hlim
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 1)) hnonneg_oo)

/-- Strict monotonicity, strict antitonicity, and strict supporting tangent inequality for
strictly completely monotone potentials on $(0, 4]$. -/
theorem deriv_props_strict_completelyMonotoneOn_Ioc {f : ℝ → ℝ}
    (hf : TauCeti.CompletelyMonotoneOn f (Set.Ioc 0 4))
    (hf_strict : ∀ n : ℕ, ∀ r ∈ Set.Ioo (0 : ℝ) 4, 0 < (-1) ^ n * iteratedDeriv n f r) :
    (∀ r ∈ Set.Ioo (0 : ℝ) 4, deriv f r < 0) ∧
      StrictAntiOn f (Set.Ioc (0 : ℝ) 4) ∧
      (∀ r₁ ∈ Set.Ioo (0 : ℝ) 4, ∀ r ∈ Set.Ioc (0 : ℝ) 4, r ≠ r₁ →
        f r₁ + deriv f r₁ * (r - r₁) < f r) := by
  have hf_open : ContDiffOn ℝ (⊤ : ℕ∞) f (Set.Ioo (0 : ℝ) 4) :=
    hf.contDiffOn.mono Ioo_subset_Ioc_self
  have hd1_neg : ∀ r ∈ Set.Ioo (0 : ℝ) 4, deriv f r < 0 := fun r hr ↦ by
    have h := hf_strict 1 r hr
    rw [pow_one, iteratedDeriv_one] at h
    linarith
  have hd2_pos : ∀ r ∈ Set.Ioo (0 : ℝ) 4, 0 < deriv (deriv f) r := fun r hr ↦ by
    have h := hf_strict 2 r hr
    rw [iteratedDeriv_eq_iterate] at h
    simpa using h
  have hderiv_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (deriv f) (Set.Ioo (0 : ℝ) 4) :=
    hf_open.deriv_of_isOpen isOpen_Ioo (by simp)
  have hsmono_deriv : StrictMonoOn (deriv f) (Set.Ioo (0 : ℝ) 4) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo 0 4) hderiv_smooth.continuousOn ?_
    rw [interior_Ioo]
    exact hd2_pos
  have hsanti_f : StrictAntiOn f (Set.Ioc (0 : ℝ) 4) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 4) hf.contDiffOn.continuousOn ?_
    rw [interior_Ioc]
    exact hd1_neg
  refine ⟨hd1_neg, hsanti_f, fun r₁ hr₁ r hr hne ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub_Icc : Set.Icc r r₁ ⊆ Set.Ioc (0 : ℝ) 4 := fun z hz ↦
      ⟨lt_of_lt_of_le hr.1 hz.1, hz.2.trans hr₁.2.le⟩
    have hsub_Ioo : Set.Ioo r r₁ ⊆ Set.Ioo (0 : ℝ) 4 := fun z hz ↦
      ⟨lt_trans hr.1 hz.1, lt_trans hz.2 hr₁.2⟩
    obtain ⟨ξ, hξ, hslope⟩ :=
      exists_deriv_eq_slope f hlt (hf.contDiffOn.continuousOn.mono hsub_Icc)
        ((hf_open.mono hsub_Ioo).differentiableOn (by simp))
    have hd_lt : deriv f ξ < deriv f r₁ := hsmono_deriv (hsub_Ioo hξ) hr₁ hξ.2
    have heq := (eq_div_iff (sub_pos.mpr hlt).ne').mp hslope
    nlinarith [sub_pos.mpr hlt]
  · have hsub_Icc : Set.Icc r₁ r ⊆ Set.Ioc (0 : ℝ) 4 := fun z hz ↦
      ⟨lt_of_lt_of_le hr₁.1 hz.1, hz.2.trans hr.2⟩
    have hsub_Ioo : Set.Ioo r₁ r ⊆ Set.Ioo (0 : ℝ) 4 := fun z hz ↦
      ⟨lt_trans hr₁.1 hz.1, lt_of_lt_of_le hz.2 hr.2⟩
    obtain ⟨ξ, hξ, hslope⟩ :=
      exists_deriv_eq_slope f hgt (hf.contDiffOn.continuousOn.mono hsub_Icc)
        ((hf_open.mono hsub_Ioo).differentiableOn (by simp))
    have hd_lt : deriv f r₁ < deriv f ξ := hsmono_deriv hr₁ (hsub_Ioo hξ) hξ.1
    have heq := (eq_div_iff (sub_pos.mpr hgt).ne').mp hslope
    nlinarith [sub_pos.mpr hgt]

/-- Nonnegativity of two-pass Hermite Newton coefficients $d_r$ ($1 \le r \le 2m - 1$) for
completely monotone potentials on $(0, 4]$. -/
theorem twoPassHermite_coeff_nonneg {m : ℕ} (hm : 1 ≤ m) (hm2 : 2 ≤ m)
    {t : Fin m → ℝ} (ht_mono : StrictMono t) (ht_ico : ∀ i : Fin m, t i ∈ Set.Ico (-1 : ℝ) 1)
    {f : ℝ → ℝ} (hf : TauCeti.CompletelyMonotoneOn f (Set.Ioc 0 4))
    {p : ℝ[X]} {d : ℕ → ℝ}
    (hp_sum : p = ∑ j ∈ Finset.range (2 * m), Polynomial.C (d j) * twoPassNodalBasis hm t j)
    (hp_val : ∀ i : Fin m, p.eval (t i) = f (2 - 2 * t i))
    (hp_deriv : ∀ i : Fin m,
      (Polynomial.derivative p).eval (t i) =
        derivWithin (fun u ↦ f (2 - 2 * u)) (Set.Ico (-1) 1) (t i))
    {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * m - 1) :
    0 ≤ d r := by
  obtain ⟨ξ, hξ_Ioo, hd_eq⟩ := twoPassHermite_coeff_eq_iteratedDeriv hm hm2 ht_mono ht_ico hf
    hp_sum hp_val hp_deriv hr1 hr2
  have h2ξ : 2 - 2 * ξ ∈ Set.Ioo (0 : ℝ) 4 := ⟨by linarith [hξ_Ioo.2], by linarith [hξ_Ioo.1]⟩
  have hsign := hf.neg_one_pow_mul_iteratedDerivWithin_nonneg (uniqueDiffOn_Ioc 0 4) r
    (Ioo_subset_Ioc_self h2ξ)
  have hcd : ContDiffAt ℝ r f (2 - 2 * ξ) :=
    ((hf.contDiffOn.mono Ioo_subset_Ioc_self).contDiffAt (isOpen_Ioo.mem_nhds h2ξ)).of_le (by simp)
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioc 0 4) hcd
    (Ioo_subset_Ioc_self h2ξ)] at hsign
  have hnum_nn : 0 ≤ (-2 : ℝ) ^ r * iteratedDeriv r f (2 - 2 * ξ) := by
    rw [show (-2 : ℝ) ^ r * iteratedDeriv r f (2 - 2 * ξ) =
        (2 : ℝ) ^ r * ((-1 : ℝ) ^ r * iteratedDeriv r f (2 - 2 * ξ)) by
      rw [show (-2 : ℝ) = 2 * (-1 : ℝ) by ring, mul_pow]; ring]
    exact mul_nonneg (by positivity) hsign
  rw [hd_eq]
  exact div_nonneg hnum_nn (by positivity)

/-- Strict positivity of two-pass Hermite Newton coefficients $d_r$ ($1 \le r \le 2m - 1$) when
$m \ge 2$ and $(-1)^n f^{(n)} > 0$ on $(0, 4)$. -/
theorem twoPassHermite_coeff_pos {m : ℕ} (hm : 1 ≤ m) (hm2 : 2 ≤ m)
    {t : Fin m → ℝ} (ht_mono : StrictMono t) (ht_ico : ∀ i : Fin m, t i ∈ Set.Ico (-1 : ℝ) 1)
    {f : ℝ → ℝ} (hf : TauCeti.CompletelyMonotoneOn f (Set.Ioc 0 4))
    (hf_strict : ∀ n : ℕ, ∀ r ∈ Set.Ioo (0 : ℝ) 4, 0 < (-1) ^ n * iteratedDeriv n f r)
    {p : ℝ[X]} {d : ℕ → ℝ}
    (hp_sum : p = ∑ j ∈ Finset.range (2 * m), Polynomial.C (d j) * twoPassNodalBasis hm t j)
    (hp_val : ∀ i : Fin m, p.eval (t i) = f (2 - 2 * t i))
    (hp_deriv : ∀ i : Fin m,
      (Polynomial.derivative p).eval (t i) =
        derivWithin (fun u ↦ f (2 - 2 * u)) (Set.Ico (-1) 1) (t i))
    {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * m - 1) :
    0 < d r := by
  obtain ⟨ξ, hξ_Ioo, hd_eq⟩ := twoPassHermite_coeff_eq_iteratedDeriv hm hm2 ht_mono ht_ico hf
    hp_sum hp_val hp_deriv hr1 hr2
  have h2ξ : 2 - 2 * ξ ∈ Set.Ioo (0 : ℝ) 4 := ⟨by linarith [hξ_Ioo.2], by linarith [hξ_Ioo.1]⟩
  have hnum_pos : 0 < (-2 : ℝ) ^ r * iteratedDeriv r f (2 - 2 * ξ) := by
    rw [show (-2 : ℝ) ^ r * iteratedDeriv r f (2 - 2 * ξ) =
        (2 : ℝ) ^ r * ((-1 : ℝ) ^ r * iteratedDeriv r f (2 - 2 * ξ)) by
      rw [show (-2 : ℝ) = 2 * (-1 : ℝ) by ring, mul_pow]; ring]
    exact mul_pos (by positivity) (hf_strict r (2 - 2 * ξ) h2ξ)
  rw [hd_eq]
  exact div_pos hnum_pos (by positivity)

end PaperLib.NumericalAnalysis

end
