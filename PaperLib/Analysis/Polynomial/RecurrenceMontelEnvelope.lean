module

public import PaperLib.Analysis.Polynomial.RecurrenceDominance
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic

/-!
# Montel Envelope for Zero-Free Disks of Polynomial Recurrences

For an order-$k$ polynomial recurrence sequence $P_n \in \mathbb{C}[X]$ defined by
`Polynomial.linearRecurrenceSeq f init`, this module proves three auxiliary results underlying the
global Beraha--Kahane--Weiss theorem:

* `PaperLib.Polynomial.exists_splitting_linearRecurrenceCharPoly`: over $\mathbb{C}$, the
  characteristic polynomial $\chi_f(w)$ factors linearly into $k$ root factors
  $\prod_{j=0}^{k-1} (X - C(\lambda_j))$.
* `PaperLib.Polynomial.exists_montel_root_limit_of_zero_free`: on any open disk $B(x, r)$ where a
  subsequence $\{P_{\psi(m)}\}$ is zero-free ($\psi(m) \ge 1$), extracting holomorphic $\psi(m)$-th
  roots $G_m$ yields a uniformly bounded holomorphic family on $B(x, r)$ and, by Montel's
  theorem, a locally uniformly convergent subsequence converging to a holomorphic limit function
  $g$ on $B(x, r)$.
* `PaperLib.Polynomial.norm_eq_sup_charRoot_of_zero_free`: under the global Beraha--Kahane--Weiss
  hypotheses ($k \ge 2$, minimality, and non-proportionality), around any point $w_0 \in B(x, r)$
  where $\chi_f(w_0)$ is separable, there exist analytic characteristic root branches
  $\mu_0, \dots, \mu_{k-1}$ on a small disk $B(w_0, \delta) \subseteq B(x, r)$ such that
  $|g(w)| = \max_{j < k} |\mu_j(w)|$ for every $w \in B(w_0, \delta)$.

All results are proved under standard Lean axioms.

## References

- S. Beraha, J. Kahane, and N. J. Weiss, *Limits of zeroes of recursively defined polynomials*,
  Proc. Natl. Acad. Sci. USA **72** (1975), no. 11, 4209, DOI `10.1073/pnas.72.11.4209`.
- S. Beraha, J. Kahane, and N. J. Weiss, *Limits of zeroes of recursively defined families of
  polynomials*, in *Studies in Foundations and Combinatorics*, Adv. Math. Suppl. Stud., Vol. 1,
  Academic Press, 1978, pp. 213–232.
- B. Simon and V. Totik, *Limits of zeros of orthogonal polynomials on the circle*, Math. Nachr.
  **278** (2005), no. 12–13, 1615–1620, DOI `10.1002/mana.200410326`.
- T. Sheil-Small, *Complex Polynomials*, Cambridge University Press, 2002,
  ISBN `9780521400688`, DOI `10.1017/cbo9780511543074`.
- B. Ya. Levin, *Lectures on Entire Functions*, Translations of Mathematical Monographs, Vol. 150,
  American Mathematical Society, 1996, DOI `10.1090/mmono/150`.
* Marilena Jianu, Leonard Daus, Vlad-Florin Dragoi, Valeriu Beiu, *Consecutive k-out-of-n:F
  Systems Have Unbounded Roots*, arXiv:2208.14173 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Polynomial

open _root_.Polynomial Filter Metric Set
open scoped Polynomial Topology

/-- Over $\mathbb{C}$, the degree-$k$ monic characteristic polynomial `linearRecurrenceCharPoly f w`
admits a linear factorization $\prod_{j=0}^{k-1} (X - C(\lambda_j))$. -/
theorem exists_splitting_linearRecurrenceCharPoly {k : ℕ} (f : Fin k → ℂ[X]) (w : ℂ) :
    ∃ lam : Fin k → ℂ, linearRecurrenceCharPoly f w = ∏ j : Fin k, (X - C (lam j)) := by
  classical
  have hsplit : (linearRecurrenceCharPoly f w).Splits := IsAlgClosed.splits _
  have hcard : (linearRecurrenceCharPoly f w).roots.card = k := by
    rw [← hsplit.natDegree_eq_card_roots, natDegree_linearRecurrenceCharPoly]
  let l : List ℂ := (linearRecurrenceCharPoly f w).roots.toList
  have hl_len : l.length = k := by simp [l, hcard]
  let lam : Fin k → ℂ := fun j ↦ l.get (j.cast hl_len.symm)
  have hmap_lam : Finset.univ.val.map lam = (linearRecurrenceCharPoly f w).roots := by
    have hofFn : List.ofFn lam = l := by
      refine List.ext_getElem (by simp [hl_len]) fun i hi _ ↦ ?_
      simp [lam]
    have hl_coe : (l : Multiset ℂ) = (linearRecurrenceCharPoly f w).roots :=
      Multiset.coe_toList _
    rw [← hl_coe]
    simpa [Fin.univ_def, List.ofFn_eq_map] using congrArg Multiset.ofList hofFn
  refine ⟨lam, ?_⟩
  have heq := hsplit.eq_prod_roots_of_monic (monic_linearRecurrenceCharPoly f w)
  rw [← hmap_lam, Multiset.map_map] at heq
  simpa [Finset.prod_eq_multiset_prod, Function.comp_def] using heq

private lemma exists_distinct_roots_of_separable_me {k : ℕ} (f : Fin k → ℂ[X]) (w : ℂ)
    (hsep : (linearRecurrenceCharPoly f w).Separable) :
    ∃ lam : Fin k → ℂ, Function.Injective lam ∧
      linearRecurrenceCharPoly f w = ∏ j : Fin k, (X - C (lam j)) := by
  classical
  have hsplit : (linearRecurrenceCharPoly f w).Splits := IsAlgClosed.splits _
  have hcard : (linearRecurrenceCharPoly f w).roots.card = k := by
    rw [← hsplit.natDegree_eq_card_roots, natDegree_linearRecurrenceCharPoly]
  let l : List ℂ := (linearRecurrenceCharPoly f w).roots.toList
  have hl_len : l.length = k := by simp [l, hcard]
  let lam : Fin k → ℂ := fun j ↦ l.get (j.cast hl_len.symm)
  have hnodup : l.Nodup := Multiset.coe_nodup.mp (by simpa [l] using nodup_roots hsep)
  have hinj : Function.Injective lam := fun a b hab ↦ by
    have hget := hnodup.get_inj_iff.mp hab
    exact Fin.ext (by simpa using congrArg Fin.val hget)
  have hmap_lam : Finset.univ.val.map lam = (linearRecurrenceCharPoly f w).roots := by
    have hofFn : List.ofFn lam = l := by
      refine List.ext_getElem (by simp [hl_len]) fun i hi _ ↦ ?_
      simp [lam]
    have hl_coe : (l : Multiset ℂ) = (linearRecurrenceCharPoly f w).roots :=
      Multiset.coe_toList _
    rw [← hl_coe]
    simpa [Fin.univ_def, List.ofFn_eq_map] using congrArg Multiset.ofList hofFn
  refine ⟨lam, hinj, ?_⟩
  have heq := hsplit.eq_prod_roots_of_monic (monic_linearRecurrenceCharPoly f w)
  rw [← hmap_lam, Multiset.map_map] at heq
  simpa [Finset.prod_eq_multiset_prod, Function.comp_def] using heq

private lemma infinite_ball_complex_me (x : ℂ) {r : ℝ} (hr : 0 < r) : (ball x r).Infinite := by
  let ι : ℕ → ℂ := fun n ↦ x + ((r / ((n : ℝ) + 2) : ℝ) : ℂ)
  have hinj : Function.Injective ι := fun m n hmn ↦ by
    have h2 : r / ((m : ℝ) + 2) = r / ((n : ℝ) + 2) :=
      _root_.Complex.ofReal_injective (add_left_cancel hmn)
    have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hdiv : ((n : ℝ) + 2) = ((m : ℝ) + 2) :=
      mul_left_cancel₀ hr.ne' <| by
        calc r * ((n : ℝ) + 2) = r / ((m : ℝ) + 2) * ((m : ℝ) + 2) * ((n : ℝ) + 2) := by
              rw [div_mul_cancel₀ _ hm2.ne']
          _ = r / ((n : ℝ) + 2) * ((n : ℝ) + 2) * ((m : ℝ) + 2) := by
              rw [h2]; ring
          _ = r * ((m : ℝ) + 2) := by rw [div_mul_cancel₀ _ hn2.ne']
    exact_mod_cast add_right_cancel hdiv.symm
  have hmem : range ι ⊆ ball x r := by
    rintro _ ⟨n, rfl⟩
    have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hpos : 0 < r / ((n : ℝ) + 2) := by positivity
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, _root_.Complex.norm_real,
      Real.norm_of_nonneg hpos.le]
    exact div_lt_self hr hn2
  exact (infinite_range_of_injective hinj).mono hmem

private lemma continuousOn_sum_norm_poly_me {ι : Type*} (s : Finset ι) (g : ι → ℂ[X])
    (U : Set ℂ) : ContinuousOn (fun w ↦ ∑ i ∈ s, ‖(g i).eval w‖) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    rw [show (fun w ↦ ∑ i ∈ insert a s, ‖(g i).eval w‖) =
        fun w ↦ ‖(g a).eval w‖ + ∑ i ∈ s, ‖(g i).eval w‖ from
      _root_.funext fun _ ↦ Finset.sum_insert ha]
    exact (g a).continuous_aeval.norm.continuousOn.add ih

private lemma linearRecurrenceSeq_eval_bound_closedBall_me {k : ℕ}
    (f init : Fin k → ℂ[X]) (x : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ C₀ R_b : ℝ, 1 ≤ C₀ ∧ 1 ≤ R_b ∧
      ∀ n : ℕ, ∀ w ∈ closedBall x r, ‖(linearRecurrenceSeq f init n).eval w‖ ≤ C₀ * R_b ^ n := by
  obtain ⟨w₁, -, hw₁_max⟩ := (isCompact_closedBall x r).exists_isMaxOn
    (nonempty_closedBall.mpr hr.le) (f := fun w ↦ ∑ j : Fin k, ‖(init j).eval w‖)
    (continuousOn_sum_norm_poly_me Finset.univ init (closedBall x r))
  obtain ⟨w₂, -, hw₂_max⟩ := (isCompact_closedBall x r).exists_isMaxOn
    (nonempty_closedBall.mpr hr.le) (f := fun w ↦ ∑ j : Fin k, ‖(f j).eval w‖)
    (continuousOn_sum_norm_poly_me Finset.univ f (closedBall x r))
  let C₀ : ℝ := 1 + ∑ j : Fin k, ‖(init j).eval w₁‖
  let R_b : ℝ := 1 + ∑ j : Fin k, ‖(f j).eval w₂‖
  have hC₀_ge : 1 ≤ C₀ := by
    have : 0 ≤ ∑ j : Fin k, ‖(init j).eval w₁‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp [C₀]; linarith
  have hRb_ge : 1 ≤ R_b := by
    have : 0 ≤ ∑ j : Fin k, ‖(f j).eval w₂‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp [R_b]; linarith
  refine ⟨C₀, R_b, hC₀_ge, hRb_ge, fun n ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hw
    by_cases hnk : n < k
    · rw [linearRecurrenceSeq_of_lt f init hnk]
      have h1 : ‖(init ⟨n, hnk⟩).eval w‖ ≤ ∑ j : Fin k, ‖(init j).eval w‖ :=
        Finset.single_le_sum (f := fun j ↦ ‖(init j).eval w‖) (fun _ _ ↦ norm_nonneg _)
          (Finset.mem_univ _)
      have h2 := (hw₁_max hw).out
      have hle_C₀ : ‖(init ⟨n, hnk⟩).eval w‖ ≤ C₀ := by dsimp [C₀]; linarith
      calc ‖(init ⟨n, hnk⟩).eval w‖ ≤ C₀ := hle_C₀
        _ = C₀ * 1 := (mul_one C₀).symm
        _ ≤ C₀ * R_b ^ n := mul_le_mul_of_nonneg_left (one_le_pow₀ hRb_ge) (by linarith)
    · have hle : k ≤ n := le_of_not_gt hnk
      rcases eq_or_ne n 0 with rfl | hn0
      · have h0 : (linearRecurrenceSeq f init 0).eval w = 0 := by
          rw [linearRecurrenceSeq_of_le f init hle, eval_finsetSum]
          exact Finset.sum_eq_zero fun j _ ↦ absurd j.isLt (by omega)
        rw [h0, norm_zero, pow_zero, mul_one]
        linarith
      · rw [linearRecurrenceSeq_of_le f init hle, eval_finsetSum]
        have hC₀_nn : 0 ≤ C₀ := by linarith
        have hRb_nn : 0 ≤ R_b := by linarith
        have hsum_f : ∑ j : Fin k, ‖(f j).eval w‖ ≤ R_b := by
          have h2 := (hw₂_max hw).out; dsimp [R_b]; linarith
        calc ‖∑ j : Fin k, (f j * linearRecurrenceSeq f init (n - 1 - (j : ℕ))).eval w‖
            ≤ ∑ j : Fin k, ‖(f j).eval w‖ *
                ‖(linearRecurrenceSeq f init (n - 1 - (j : ℕ))).eval w‖ := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
              rw [eval_mul, norm_mul]
          _ ≤ ∑ j : Fin k, ‖(f j).eval w‖ * (C₀ * R_b ^ (n - 1 - (j : ℕ))) :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
                (ih (n - 1 - (j : ℕ)) (by have := j.isLt; omega) w hw) (norm_nonneg _)
          _ ≤ ∑ j : Fin k, ‖(f j).eval w‖ * (C₀ * R_b ^ (n - 1)) :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hRb_ge (by omega)) hC₀_nn)
                (norm_nonneg _)
          _ = (∑ j : Fin k, ‖(f j).eval w‖) * (C₀ * R_b ^ (n - 1)) := (Finset.sum_mul _ _ _).symm
          _ ≤ R_b * (C₀ * R_b ^ (n - 1)) :=
              mul_le_mul_of_nonneg_right hsum_f (mul_nonneg hC₀_nn (pow_nonneg hRb_nn _))
          _ = C₀ * R_b ^ n := by
              have hn_eq : (n - 1) + 1 = n := by omega
              calc R_b * (C₀ * R_b ^ (n - 1)) = C₀ * (R_b ^ (n - 1) * R_b) := by ring
                _ = C₀ * R_b ^ ((n - 1) + 1) := by rw [← pow_succ]
                _ = C₀ * R_b ^ n := by rw [hn_eq]

/-- On an open disk $B(x, r)$ where $\{P_{\psi(m)}\}$ is zero-free ($\psi(m) \ge 1$), extracting
holomorphic $\psi(m)$-th roots $G_m$ yields a uniformly bounded holomorphic family on $B(x, r)$
and, by Montel's theorem, a locally uniformly convergent subsequence $G_{\varphi(m)} \to g$. -/
theorem exists_montel_root_limit_of_zero_free {k : ℕ}
    (f init : Fin k → ℂ[X]) (x : ℂ) {r : ℝ} (hr : 0 < r)
    {ψ : ℕ → ℕ} (hψ_ge : ∀ m, 1 ≤ ψ m)
    (hzero_free : ∀ m, ∀ w ∈ ball x r, (linearRecurrenceSeq f init (ψ m)).eval w ≠ 0) :
    ∃ (G : ℕ → ℂ → ℂ) (φ : ℕ → ℕ) (g : ℂ → ℂ),
      (∀ m, DifferentiableOn ℂ (G m) (ball x r)) ∧
      (∀ m, EqOn (fun w ↦ G m w ^ ψ m)
        (fun w ↦ (linearRecurrenceSeq f init (ψ m)).eval w) (ball x r)) ∧
      StrictMono φ ∧ DifferentiableOn ℂ g (ball x r) ∧
      TendstoLocallyUniformlyOn (fun m ↦ G (φ m)) g atTop (ball x r) := by
  let U : Set ℂ := ball x r
  have hsc : IsSimplyConnected U := by
    have : ContractibleSpace U := (convex_ball x r).contractibleSpace ⟨x, mem_ball_self hr⟩
    exact SimplyConnectedSpace.ofContractible _
  have hroot_exists : ∀ m : ℕ, ∃ gm : ℂ → ℂ, DifferentiableOn ℂ gm U ∧
      EqOn (fun w ↦ gm w ^ ψ m) (fun w ↦ (linearRecurrenceSeq f init (ψ m)).eval w) U :=
    fun m ↦ by
      have hfm_ne : (0 : ℂ) ∉ (fun w ↦ (linearRecurrenceSeq f init (ψ m)).eval w) '' U := by
        rintro ⟨w, hw, hw0⟩
        exact hzero_free m w hw hw0
      have hψm_ne : ψ m ≠ 0 := by have := hψ_ge m; omega
      exact TauCeti.exists_differentiableOn_pow_eq hsc isOpen_ball
        (linearRecurrenceSeq f init (ψ m)).differentiable.differentiableOn hfm_ne hψm_ne
  choose G hG_diff hG_pow using hroot_exists
  obtain ⟨C₀, R_b, hC₀_ge, hRb_ge, hbound⟩ :=
    linearRecurrenceSeq_eval_bound_closedBall_me f init x hr
  let B : ℝ := C₀ * R_b
  have hB_nn : 0 ≤ B := by positivity
  have hG_bound : ∀ m : ℕ, ∀ w ∈ U, ‖G m w‖ ≤ B := fun m w hw ↦ by
    have hw_cl : w ∈ closedBall x r := ball_subset_closedBall hw
    have hpow_le : ‖G m w‖ ^ ψ m ≤ B ^ ψ m := by
      have hGmw : G m w ^ ψ m = (linearRecurrenceSeq f init (ψ m)).eval w := hG_pow m hw
      rw [← norm_pow, hGmw]
      calc ‖(linearRecurrenceSeq f init (ψ m)).eval w‖ ≤ C₀ * R_b ^ ψ m := hbound (ψ m) w hw_cl
        _ ≤ C₀ ^ ψ m * R_b ^ ψ m :=
            mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ hC₀_ge (hψ_ge m))
              (pow_nonneg (by linarith) _)
        _ = B ^ ψ m := by rw [← mul_pow]
    exact le_of_pow_le_pow_left₀ (by have := hψ_ge m; omega) hB_nn hpow_le
  obtain ⟨φ, g, hφ_mono, hg_diff, hg_conv⟩ := TauCeti.montel isOpen_ball hG_diff
    (TauCeti.isLocallyBoundedOn_of_forall_norm_le hG_bound)
  exact ⟨G, φ, g, hG_diff, hG_pow, hφ_mono, hg_diff, hg_conv⟩

private lemma continuousOn_fun_sup'_me {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {g : ι → ℂ → ℝ} {U : Set ℂ} (hg : ∀ i ∈ s, ContinuousOn (g i) U) :
    ContinuousOn (fun w ↦ s.sup' hs fun i ↦ g i w) U := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hg a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
    rw [show (fun w ↦ (t.cons a hat).sup' (Finset.cons_nonempty hat) fun i ↦ g i w) =
        fun w ↦ max (g a w) (t.sup' hne fun i ↦ g i w) from
      _root_.funext fun _ ↦ Finset.sup'_cons hne _]
    exact (hg a (Finset.mem_cons_self a t)).sup (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))

private def LocalMeetsBallsInME (U V : Set ℂ) : Prop :=
  IsOpen V ∧ ∀ c : ℂ, ∀ δ : ℝ, 0 < δ → ball c δ ⊆ U → (ball c δ ∩ V).Nonempty

private lemma localMeetsBallsInME_univ (U : Set ℂ) : LocalMeetsBallsInME U Set.univ :=
  ⟨isOpen_univ, fun c _ hδ _ ↦ ⟨c, mem_ball_self hδ, trivial⟩⟩

private lemma LocalMeetsBallsInME.inter {U V₁ V₂ : Set ℂ} (h₁ : LocalMeetsBallsInME U V₁)
    (h₂ : LocalMeetsBallsInME U V₂) : LocalMeetsBallsInME U (V₁ ∩ V₂) := by
  refine ⟨h₁.1.inter h₂.1, fun c δ hδ hsub ↦ ?_⟩
  obtain ⟨y, hyball, hy₁⟩ := h₁.2 c δ hδ hsub
  obtain ⟨δ', hδ', hsub'⟩ := isOpen_iff.mp (isOpen_ball.inter h₁.1) y ⟨hyball, hy₁⟩
  obtain ⟨w, hwball, hw₂⟩ := h₂.2 y δ' hδ' fun t ht ↦ hsub (hsub' ht).1
  exact ⟨w, (hsub' hwball).1, (hsub' hwball).2, hw₂⟩

private lemma localMeetsBallsInME_biInter {ι : Type*} (s : Finset ι) {U : Set ℂ} {V : ι → Set ℂ}
    (h : ∀ i ∈ s, LocalMeetsBallsInME U (V i)) : LocalMeetsBallsInME U (⋂ i ∈ s, V i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using localMeetsBallsInME_univ U
  | insert a s ha ih =>
    rw [Finset.set_biInter_insert]
    exact (h a (Finset.mem_insert_self a s)).inter
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma eqOn_of_localMeetsBallsInME {U V : Set ℂ} (hU : IsOpen U)
    (hV : LocalMeetsBallsInME U V) {f₁ f₂ : ℂ → ℝ} (hf₁ : ContinuousOn f₁ U)
    (hf₂ : ContinuousOn f₂ U) (heq : ∀ w ∈ U ∩ V, f₁ w = f₂ w) : ∀ w ∈ U, f₁ w = f₂ w := by
  intro w hw; by_contra hne
  let ε : ℝ := dist (f₁ w) (f₂ w) / 2
  have hε : 0 < ε := half_pos (dist_pos.mpr hne)
  have hc₁ : ContinuousAt f₁ w := hf₁.continuousAt (hU.mem_nhds hw)
  have hc₂ : ContinuousAt f₂ w := hf₂.continuousAt (hU.mem_nhds hw)
  have hev : ∀ᶠ y in 𝓝 w, y ∈ U ∧ dist (f₁ y) (f₁ w) < ε ∧ dist (f₂ y) (f₂ w) < ε :=
    Eventually.and (hU.mem_nhds hw)
      ((tendsto_nhds.mp hc₁ ε hε).and (tendsto_nhds.mp hc₂ ε hε))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨y, hyball, hyV⟩ := hV.2 w δ hδ fun t ht ↦ (hball (mem_ball.mp ht)).1
  obtain ⟨hyU, hd₁, hd₂⟩ := hball (mem_ball.mp hyball)
  have htri : dist (f₁ w) (f₂ w) ≤ dist (f₁ y) (f₁ w) + dist (f₂ y) (f₂ w) := by
    rw [dist_comm (f₁ y) (f₁ w), ← heq y ⟨hyU, hyV⟩]
    exact dist_triangle (f₁ w) (f₁ y) (f₂ w)
  dsimp [ε] at hd₁ hd₂; linarith

private lemma localMeetsBallsInME_analytic_ne_zero {x : ℂ} {R : ℝ} {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball x R)) (hne : ∃ w₀ ∈ ball x R, f w₀ ≠ 0) :
    LocalMeetsBallsInME (ball x R) {w ∈ ball x R | f w ≠ 0} := by
  have hopen : IsOpen {w ∈ ball x R | f w ≠ 0} := by
    rw [isOpen_iff]; rintro w ⟨hwR, hfw⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      (Eventually.and (isOpen_ball.mem_nhds hwR) ((hf w hwR).continuousAt.eventually_ne hfw))
    exact ⟨δ, hδ, fun y hy ↦ hball (mem_ball.mp hy)⟩
  refine ⟨hopen, fun c δ hδ hsub ↦ ?_⟩
  by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
  have hcR : c ∈ ball x R := hsub (mem_ball_self hδ)
  have hev0 : f =ᶠ[𝓝 c] 0 :=
    Eventually.mp (ball_mem_nhds c hδ) (Eventually.of_forall fun w hw ↦
      by_contra fun hfw ↦ by
        have hmem : w ∈ ball c δ ∩ {w ∈ ball x R | f w ≠ 0} := ⟨hw, hsub hw, hfw⟩
        rwa [hemp] at hmem)
  rcases hne with ⟨w₀, hw₀R, hfw₀⟩
  exact hfw₀ (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball x R).isPreconnected hcR hev0 hw₀R)

private lemma localMeetsBallsInME_analytic_norm_ne {x : ℂ} {R : ℝ} {p q : ℂ → ℂ}
    (hp : AnalyticOnNhd ℂ p (ball x R)) (hq : AnalyticOnNhd ℂ q (ball x R))
    (hq_ne : ∃ w₀ ∈ ball x R, q w₀ ≠ 0)
    (hnondeg : ∀ ω : ℂ, ‖ω‖ = 1 → ¬ EqOn p (fun w ↦ ω * q w) (ball x R)) :
    LocalMeetsBallsInME (ball x R) {w ∈ ball x R | ‖p w‖ ≠ ‖q w‖} := by
  have hopen : IsOpen {w ∈ ball x R | ‖p w‖ ≠ ‖q w‖} := by
    rw [isOpen_iff]; rintro w ⟨hwR, hne⟩
    have hev : ∀ᶠ y in 𝓝 w, y ∈ ball x R ∧ ‖p y‖ ≠ ‖q y‖ :=
      (Eventually.and (isOpen_ball.mem_nhds hwR)
        (((hp w hwR).continuousAt.norm.sub (hq w hwR).continuousAt.norm).eventually_ne
          (sub_ne_zero.mpr hne))).mono fun y hy ↦ ⟨hy.1, sub_ne_zero.mp hy.2⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    exact ⟨δ, hδ, fun y hy ↦ hball (mem_ball.mp hy)⟩
  refine ⟨hopen, fun c δ hδ hsub ↦ ?_⟩
  have hq_meets := localMeetsBallsInME_analytic_ne_zero hq hq_ne
  obtain ⟨c', hc'ball, hc'R, hc'q⟩ := hq_meets.2 c δ hδ hsub
  obtain ⟨δ', hδ', hsub'⟩ := isOpen_iff.mp (isOpen_ball.inter hq_meets.1) c' ⟨hc'ball, hc'R, hc'q⟩
  by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
  have heq_norm : ∀ w ∈ ball c' δ', ‖p w‖ = ‖q w‖ := fun w hw ↦ by_contra fun h ↦ by
    have hmem : w ∈ ball c δ ∩ {w ∈ ball x R | ‖p w‖ ≠ ‖q w‖} :=
      ⟨(hsub' hw).1, (hsub' hw).2.1, h⟩
    rwa [hemp] at hmem
  let F : ℂ → ℂ := fun w ↦ p w / q w
  have hF_diff : DifferentiableOn ℂ F (ball c' δ') :=
    (hp.differentiableOn.mono fun w hw ↦ (hsub' hw).2.1).div
      (hq.differentiableOn.mono fun w hw ↦ (hsub' hw).2.1) fun w hw ↦ (hsub' hw).2.2
  have hF_norm : ∀ w ∈ ball c' δ', ‖F w‖ = 1 := fun w hw ↦ by
    simp [F, heq_norm w hw, norm_ne_zero_iff.mpr (hsub' hw).2.2]
  have hc'_mem : c' ∈ ball c' δ' := mem_ball_self hδ'
  have hF_max : IsMaxOn (norm ∘ F) (ball c' δ') c' := fun w hw ↦ by
    simp [Function.comp_apply, hF_norm w hw, hF_norm c' hc'_mem]
  have hF_const : EqOn F (Function.const ℂ (F c')) (ball c' δ') :=
    _root_.Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball c' δ').isPreconnected
      isOpen_ball hF_diff hc'_mem hF_max
  have hev_eq : p =ᶠ[𝓝 c'] fun w ↦ F c' * q w :=
    Eventually.mp (ball_mem_nhds c' hδ') (Eventually.of_forall fun w hw ↦ by
      have hFw : p w / q w = F c' := hF_const hw
      rw [← div_mul_cancel₀ (p w) (hsub' hw).2.2, hFw])
  exact hnondeg (F c') (hF_norm c' hc'_mem)
    (hp.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const.mul hq)
      (convex_ball x R).isPreconnected hc'R hev_eq)

private lemma local_norm_limit_eq_of_unique_dominant_me {k : ℕ} (α lam : Fin k → ℂ → ℂ) (w : ℂ)
    {ν : ℕ → ℕ} (hν : Tendsto ν atTop atTop) {u : ℕ → ℂ} {L_lim : ℝ}
    (hu : Tendsto (fun m ↦ ‖u m‖) atTop (𝓝 L_lim))
    (hpow : ∀ m, u m ^ ν m = ∑ l : Fin k, α l w * (lam l w) ^ ν m)
    {jstar : Fin k} (hα_ne : α jstar w ≠ 0) (hlam_pos : 0 < ‖lam jstar w‖)
    (hdom : ∀ l : Fin k, l ≠ jstar → ‖lam l w‖ < ‖lam jstar w‖) :
    L_lim = ‖lam jstar w‖ := by
  classical
  let L : ℝ := ‖lam jstar w‖
  have hL_pos : 0 < L := hlam_pos
  have hL_lim_nonneg : 0 ≤ L_lim := ge_of_tendsto' hu fun m ↦ norm_nonneg _
  rcases lt_trichotomy L_lim L with hlt | heq | hgt
  · exfalso
    let μ : ℝ := (L_lim + L) / 2
    have hμ_gt : L_lim < μ := by dsimp [μ]; linarith
    have hμ_lt : μ < L := by dsimp [μ]; linarith
    have hμ_nonneg : 0 ≤ μ := by dsimp [μ]; linarith
    have hu_le : ∀ᶠ m in atTop, ‖u m‖ ≤ μ :=
      (hu.eventually (gt_mem_nhds hμ_gt)).mono fun _ hm ↦ hm.le
    have htail_zero : Tendsto
        (fun n : ℕ ↦ ∑ l ∈ Finset.univ.erase jstar, ‖α l w‖ * (‖lam l w‖ / L) ^ n)
        atTop (𝓝 0) := by
      rw [← Finset.sum_const_zero (s := Finset.univ.erase jstar)]
      exact tendsto_finsetSum (Finset.univ.erase jstar) fun l hl ↦ by
        have hratio_lt : ‖lam l w‖ / L < 1 :=
          (div_lt_one hL_pos).mpr (hdom l (Finset.ne_of_mem_erase hl))
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (div_nonneg (norm_nonneg _) hL_pos.le) hratio_lt).const_mul ‖α l w‖
    let a : ℝ := ‖α jstar w‖
    have ha_pos : 0 < a := norm_pos_iff.mpr hα_ne
    have htail_small := (htail_zero.comp hν).eventually (gt_mem_nhds (half_pos ha_pos))
    have hμL_small := ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hμ_nonneg hL_pos.le)
      ((div_lt_one hL_pos).mpr hμ_lt)).comp hν).eventually (gt_mem_nhds (half_pos ha_pos))
    obtain ⟨m, hm₁, hm₂, hm₃⟩ := (hu_le.and (htail_small.and hμL_small)).exists
    have hsplit : u m ^ ν m = α jstar w * (lam jstar w) ^ ν m +
        ∑ l ∈ Finset.univ.erase jstar, α l w * (lam l w) ^ ν m := by
      rw [hpow m, ← Finset.add_sum_erase _ _ (Finset.mem_univ jstar)]
    have hLpow_pos : 0 < L ^ ν m := pow_pos hL_pos (ν m)
    dsimp only [Function.comp_apply] at hm₂ hm₃
    have hrem_lt : ‖∑ l ∈ Finset.univ.erase jstar, α l w * (lam l w) ^ ν m‖ <
        (a / 2) * L ^ ν m := by
      refine ((norm_sum_le _ _).trans ?_).trans_lt (mul_lt_mul_of_pos_right hm₂ hLpow_pos)
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun l _ ↦ le_of_eq ?_
      rw [norm_mul, norm_pow, div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hL_pos.ne')]
    have hlow : (a / 2) * L ^ ν m ≤ ‖u m ^ ν m‖ := by
      have htri := norm_sub_norm_le (α jstar w * (lam jstar w) ^ ν m)
        (-∑ l ∈ Finset.univ.erase jstar, α l w * (lam l w) ^ ν m)
      rw [sub_neg_eq_add, ← hsplit, norm_neg, norm_mul, norm_pow] at htri
      dsimp [a, L]; linarith
    have hle : a / 2 ≤ (μ / L) ^ ν m := by
      rw [div_pow, le_div_iff₀ hLpow_pos]
      exact hlow.trans ((norm_pow _ _).le.trans (pow_le_pow_left₀ (norm_nonneg _) hm₁ (ν m)))
    dsimp [a, L] at hm₃ hle; linarith
  · exact heq
  · exfalso
    let μ : ℝ := (L + L_lim) / 2
    have hμ_gt : L < μ := by dsimp [μ]; linarith
    have hμ_lt : μ < L_lim := by dsimp [μ]; linarith
    have hμ_pos : 0 < μ := by dsimp [μ]; linarith
    have hu_ge := (hu.eventually (lt_mem_nhds hμ_lt)).mono fun _ hm ↦ hm.le
    let A : ℝ := 1 + ∑ l : Fin k, ‖α l w‖
    have hLμ_zero : Tendsto (fun m ↦ A * (L / μ) ^ ν m) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hL_pos.le hμ_pos.le)
        ((div_lt_one hμ_pos).mpr hμ_gt)).comp hν).const_mul A
    obtain ⟨m, hm₁, hm₂⟩ := (hu_ge.and (hLμ_zero.eventually (gt_mem_nhds zero_lt_one))).exists
    have hμpow_pos : 0 < μ ^ ν m := pow_pos hμ_pos (ν m)
    have hlow : μ ^ ν m ≤ ‖u m ^ ν m‖ := by
      rw [norm_pow]; exact pow_le_pow_left₀ hμ_pos.le hm₁ (ν m)
    have hupp : ‖u m ^ ν m‖ ≤ A * L ^ ν m := by
      rw [hpow m]
      refine (norm_sum_le _ _).trans
        ((Finset.sum_le_sum (g := fun l ↦ ‖α l w‖ * L ^ ν m) fun l _ ↦ ?_).trans ?_)
      · rw [norm_mul, norm_pow]
        have hle_L : ‖lam l w‖ ≤ L := if hlj : l = jstar then hlj ▸ le_rfl else (hdom l hlj).le
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle_L _) (norm_nonneg _)
      · rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) (pow_nonneg hL_pos.le _)
    have hge : 1 ≤ A * (L / μ) ^ ν m := by
      rw [div_pow, mul_div_assoc', le_div_iff₀ hμpow_pos, one_mul]; exact hlow.trans hupp
    have hm₂' : A * (L / μ) ^ ν m < 1 := hm₂; linarith

/-- **Montel envelope identity on separable disks.** Under the global Beraha--Kahane--Weiss
hypotheses ($k \ge 2$, minimality, and non-proportionality), if $G_{\varphi(m)} \to g$ locally
uniformly on $B(x, r)$ where $G_m^{\psi(m)} = P_{\psi(m)}$ for strictly increasing $\psi$,
$\varphi$, then around any point $w_0 \in B(x, r)$ where $\chi_f(w_0)$ is separable, there exist
analytic characteristic root branches $\mu_0, \dots, \mu_{k-1}$ on a subdisk $B(w_0, \delta)
\subseteq B(x, r)$ such that $\|g(w)\| = \max_{j < k} \|\mu_j(w)\|$ for all $w \in B(w_0, \delta)$.
-/
theorem norm_eq_sup_charRoot_of_zero_free {k : ℕ} (hk : 2 ≤ k) (f init : Fin k → ℂ[X])
    (hmin : ∀ m < k, ∀ q : Fin (m + 1) → ℂ[X], (∃ j, q j ≠ 0) → ∀ N : ℕ, ∃ n ≥ N,
      ∑ j : Fin (m + 1), q j * linearRecurrenceSeq f init (n + m - (j : ℕ)) ≠ 0)
    (hnondeg : ∀ ω : ℂ, ‖ω‖ = 1 → ω ≠ 1 → ∃ᶠ z in Filter.cofinite,
      (linearRecurrenceCharPoly f z).Separable ∧
        ∀ μ : ℂ, μ ≠ 0 → (linearRecurrenceCharPoly f z).IsRoot μ →
          ¬ (linearRecurrenceCharPoly f z).IsRoot (ω * μ))
    {x : ℂ} {r : ℝ} {ψ φ : ℕ → ℕ} {G : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hψ_mono : StrictMono ψ) (hφ_mono : StrictMono φ)
    (hG_pow : ∀ m, EqOn (fun w ↦ G m w ^ ψ m)
      (fun w ↦ (linearRecurrenceSeq f init (ψ m)).eval w) (ball x r))
    (hg_diff : DifferentiableOn ℂ g (ball x r))
    (hg_conv : TendstoLocallyUniformlyOn (fun m ↦ G (φ m)) g atTop (ball x r))
    {w₀ : ℂ} (hw₀ : w₀ ∈ ball x r) (hw₀_sep : (linearRecurrenceCharPoly f w₀).Separable) :
    ∃ (δ : ℝ) (μ : Fin k → ℂ → ℂ), 0 < δ ∧ ball w₀ δ ⊆ ball x r ∧
      (∀ j, AnalyticOnNhd ℂ (μ j) (ball w₀ δ)) ∧
      (∀ w ∈ ball w₀ δ, ∀ j, (linearRecurrenceCharPoly f w).IsRoot (μ j w)) ∧
      (∀ w ∈ ball w₀ δ, linearRecurrenceCharPoly f w = ∏ j : Fin k, (X - C (μ j w))) ∧
      (∀ w ∈ ball w₀ δ, ‖g w‖ =
        Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun j ↦ ‖μ j w‖) := by
  classical
  obtain ⟨μ₀, hμ₀_inj, hμ₀_prod⟩ := exists_distinct_roots_of_separable_me f w₀ hw₀_sep
  have hμ₀_root : ∀ j : Fin k, (linearRecurrenceCharPoly f w₀).IsRoot (μ₀ j) := fun j ↦ by
    rw [IsRoot.def, hμ₀_prod, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  have hμ₀_der : ∀ j : Fin k, (linearRecurrenceCharPoly f w₀).derivative.eval (μ₀ j) ≠ 0 :=
    fun j ↦ by
      rw [← eval_divByMonic_X_sub_C_self (linearRecurrenceCharPoly f w₀) (μ₀ j)]
      have hdiv : (linearRecurrenceCharPoly f w₀) /ₘ (X - C (μ₀ j)) =
          ∏ i ∈ Finset.univ.erase j, (X - C (μ₀ i)) := by
        have hprod : (∏ i : Fin k, (X - C (μ₀ i))) =
            (X - C (μ₀ j)) * ∏ i ∈ Finset.univ.erase j, (X - C (μ₀ i)) :=
          (Finset.mul_prod_erase Finset.univ (fun i ↦ X - C (μ₀ i)) (Finset.mem_univ j)).symm
        rw [hμ₀_prod, hprod]
        exact mul_divByMonic_cancel_left _ (monic_X_sub_C (μ₀ j))
      rw [hdiv, eval_prod, Finset.prod_ne_zero_iff]
      intro i hi
      rw [eval_sub, eval_X, eval_C, sub_ne_zero]
      exact hμ₀_inj.ne (Finset.ne_of_mem_erase hi).symm
  choose μ hμ_an_ev hμ_val hμ_root_ev hμ_der_ev using
    fun j : Fin k ↦ exists_analytic_isRoot_of_deriv_ne_zero f w₀ (μ₀ j) (hμ₀_root j) (hμ₀_der j)
  have hev_all : ∀ᶠ w in 𝓝 w₀,
      w ∈ ball x r ∧
      (∀ j : Fin k, AnalyticAt ℂ (μ j) w) ∧
      (∀ j : Fin k, (linearRecurrenceCharPoly f w).IsRoot (μ j w)) ∧
      (∀ j : Fin k, (linearRecurrenceCharPoly f w).derivative.eval (μ j w) ≠ 0) ∧
      (∀ i j : Fin k, i ≠ j → μ i w ≠ μ j w) := by
    refine Eventually.and (isOpen_ball.mem_nhds hw₀)
      ((eventually_all.mpr hμ_an_ev).and ((eventually_all.mpr hμ_root_ev).and
        ((eventually_all.mpr hμ_der_ev).and
          (eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_))))
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ hne ↦ False.elim (hne hij)
    · have hci : ContinuousAt (μ i) w₀ := (hμ_an_ev i).self_of_nhds.continuousAt
      have hcj : ContinuousAt (μ j) w₀ := (hμ_an_ev j).self_of_nhds.continuousAt
      have hne : μ i w₀ ≠ μ j w₀ := by rw [hμ_val i, hμ_val j]; exact hμ₀_inj.ne hij
      exact ((hci.sub hcj).eventually_ne (sub_ne_zero.mpr hne)).mono fun _ hw _ ↦
        sub_ne_zero.mp hw
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev_all
  let U : Set ℂ := ball w₀ δ
  have hUR : U ⊆ ball x r := fun w hw ↦ (hball (mem_ball.mp hw)).1
  have hμ_an : ∀ j : Fin k, AnalyticOnNhd ℂ (μ j) U := fun j w hw ↦
    (hball (mem_ball.mp hw)).2.1 j
  have hμ_root : ∀ w ∈ U, ∀ j : Fin k, (linearRecurrenceCharPoly f w).IsRoot (μ j w) :=
    fun w hw j ↦ (hball (mem_ball.mp hw)).2.2.1 j
  have hμ_der : ∀ w ∈ U, ∀ j : Fin k,
      (linearRecurrenceCharPoly f w).derivative.eval (μ j w) ≠ 0 :=
    fun w hw j ↦ (hball (mem_ball.mp hw)).2.2.2.1 j
  have hμ_inj : ∀ w ∈ U, Function.Injective (fun j ↦ μ j w) := by
    intro w hw i j hij; by_contra hne; exact (hball (mem_ball.mp hw)).2.2.2.2 i j hne hij
  have hprod : ∀ w ∈ U, linearRecurrenceCharPoly f w = ∏ j : Fin k, (X - C (μ j w)) :=
    fun w hw ↦ by
      have hdvd : (∏ j : Fin k, (X - C (μ j w))) ∣ linearRecurrenceCharPoly f w :=
        Finset.prod_dvd_of_coprime
          (fun i _ j _ hij ↦ _root_.Polynomial.pairwise_coprime_X_sub_C Function.injective_id
            ((hμ_inj w hw).ne hij))
          (fun j _ ↦ _root_.Polynomial.dvd_iff_isRoot.mpr (hμ_root w hw j))
      have hdeg : (linearRecurrenceCharPoly f w).natDegree ≤
          (∏ j : Fin k, (X - C (μ j w))).natDegree := by
        rw [natDegree_linearRecurrenceCharPoly,
          _root_.Polynomial.natDegree_finsetProd_X_sub_C_eq_card,
          Finset.card_univ, Fintype.card_fin]
      exact _root_.Polynomial.eq_of_monic_of_dvd_of_natDegree_le
        (_root_.Polynomial.monic_prod_X_sub_C (fun j ↦ μ j w) Finset.univ)
        (monic_linearRecurrenceCharPoly f w) hdvd hdeg
  let α : Fin k → ℂ → ℂ := fun j w ↦ linearRecurrenceDominantCoeff f init w (μ j w)
  have hα_an : ∀ j : Fin k, AnalyticOnNhd ℂ (α j) U := fun j ↦
    analyticOnNhd_linearRecurrenceDominantCoeff f init (hμ_an j) (fun w hw ↦ hμ_der w hw j)
  have heval : ∀ n : ℕ, ∀ w ∈ U,
      (linearRecurrenceSeq f init n).eval w = ∑ j : Fin k, α j w * (μ j w) ^ n := fun n w hw ↦ by
    obtain ⟨α₀, hα₀_init, -⟩ :=
      existsUnique_binetCoeff_linearRecurrenceSeq init w (fun j ↦ μ j w) (hμ_inj w hw)
    have hα_eq : ∀ j : Fin k, α j w = α₀ j := fun j ↦
      linearRecurrenceDominantCoeff_eq_binetCoeff (by omega) f init w α₀ (fun l ↦ μ l w)
        (hprod w hw) (hμ_inj w hw) hα₀_init j
    have hev0 := linearRecurrenceSeq_eval_eq_sum_of_isRoot f init w α₀ (fun j ↦ μ j w)
      (hμ_root w hw) hα₀_init n
    rw [hev0]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hα_eq j]
  have hcof := cofinite_separable_linearRecurrenceCharPoly (by omega : 1 ≤ k) f ⟨w₀, hw₀_sep⟩
  have hbad_fin : {w : ℂ | ¬ (linearRecurrenceCharPoly f w).Separable}.Finite :=
    Filter.eventually_cofinite.mp hcof
  have hα_ne : ∀ j : Fin k, ∃ w ∈ U, α j w ≠ 0 := fun j ↦ by
    by_contra hzero
    push Not at hzero
    let S : Set ℂ := U \ {w : ℂ | ¬ (linearRecurrenceCharPoly f w).Separable}
    have hS_inf : S.Infinite := (infinite_ball_complex_me w₀ hδ).sdiff hbad_fin
    refine not_infinite_binetCoeff_zero_of_minimal (by omega : 1 ≤ k) f init hmin hS_inf ?_
    intro w hw
    have hw_sep : (linearRecurrenceCharPoly f w).Separable := by simpa using hw.2
    exact ⟨hw_sep, IsAlgClosed.splits _, μ j w, hμ_root w hw.1 j, hzero w hw.1⟩
  have hlast_ne : f ⟨k - 1, by omega⟩ ≠ 0 :=
    last_coeff_ne_zero_of_minimal (by omega : 1 ≤ k) f init hmin
  have hμ_ne : ∀ j : Fin k, ∃ w ∈ U, μ j w ≠ 0 := fun j ↦ by
    by_contra hzero
    push Not at hzero
    have hroot_sub : U ⊆ ((f ⟨k - 1, by omega⟩).roots.toFinset : Set ℂ) := fun w hw ↦ by
      have h0 : (linearRecurrenceCharPoly f w).IsRoot 0 := by
        rw [← hzero w hw]; exact hμ_root w hw j
      have hev0 : (f ⟨k - 1, by omega⟩).eval w = 0 := by
        have hc := IsRoot.def.mp h0
        rw [← coeff_zero_eq_eval_zero, coeff_linearRecurrenceCharPoly_of_lt (by omega : 0 < k) f w]
          at hc
        have hidx : (⟨k - 1 - 0, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := by ext; simp
        rw [hidx] at hc
        exact neg_eq_zero.mp hc
      exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((mem_roots hlast_ne).mpr hev0))
    exact (infinite_ball_complex_me w₀ hδ)
      ((f ⟨k - 1, by omega⟩).roots.toFinset.finite_toSet.subset hroot_sub)
  have hμ_nondeg : ∀ i j : Fin k, i ≠ j → ∀ ω : ℂ, ‖ω‖ = 1 →
      ¬ EqOn (μ i) (fun w ↦ ω * μ j w) U := by
    intro i j hij ω hω heq
    by_cases hω1 : ω = 1
    · subst hω1
      have h1 : μ i w₀ = μ j w₀ := by simpa [one_mul] using heq (mem_ball_self hδ)
      rw [hμ_val i, hμ_val j] at h1
      exact hij (hμ₀_inj h1)
    · have hω0 : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω]; exact one_ne_zero)
      refine not_infinite_common_root_mul_of_nondeg (by omega : 1 ≤ k) f hlast_ne ω hω0
        ((hnondeg ω hω hω1).mono fun z hz ↦ hz.2) (infinite_ball_complex_me w₀ hδ) fun w hw ↦ ?_
      refine ⟨μ j w, hμ_root w hw j, ?_⟩
      have heqw : μ i w = ω * μ j w := heq hw
      rw [← heqw]
      exact hμ_root w hw i
  let allPairs : Finset (Fin k × Fin k) := (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.1 ≠ p.2
  let D : Set ℂ :=
    (⋂ l ∈ (Finset.univ : Finset (Fin k)), {w ∈ U | α l w ≠ 0}) ∩
      ⋂ p ∈ allPairs, {w ∈ U | ‖μ p.1 w‖ ≠ ‖μ p.2 w‖}
  have hD_meets : LocalMeetsBallsInME U D :=
    (localMeetsBallsInME_biInter Finset.univ fun l _ ↦
      localMeetsBallsInME_analytic_ne_zero (hα_an l) (hα_ne l)).inter
      (localMeetsBallsInME_biInter allPairs fun p hp ↦
        localMeetsBallsInME_analytic_norm_ne (hμ_an p.1) (hμ_an p.2) (hμ_ne p.2)
          (hμ_nondeg p.1 p.2 (Finset.mem_filter.mp hp).2))
  let huniv : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let Φ : ℂ → ℝ := fun w ↦ Finset.univ.sup' huniv fun l ↦ ‖μ l w‖
  have hg_eq_on_D : ∀ w ∈ U ∩ D, ‖g w‖ = Φ w := by
    intro w ⟨hwU, hwD_α, hwD_pair⟩
    obtain ⟨jstar, -, hjstar_max⟩ := Finset.exists_max_image Finset.univ
      (fun l : Fin k ↦ ‖μ l w‖) huniv
    have hΦw : Φ w = ‖μ jstar w‖ :=
      le_antisymm ((Finset.sup'_le_iff huniv _).mpr fun l hl ↦ hjstar_max l hl)
        (Finset.le_sup' (fun l ↦ ‖μ l w‖) (Finset.mem_univ jstar))
    rw [hΦw]
    have hdom_w : ∀ l : Fin k, l ≠ jstar → ‖μ l w‖ < ‖μ jstar w‖ := fun l hlj ↦ by
      have hp_mem : (l, jstar) ∈ allPairs := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hlj⟩
      exact lt_of_le_of_ne (hjstar_max l (Finset.mem_univ l))
        (((mem_iInter₂.mp hwD_pair) (l, jstar) hp_mem).2)
    have hlam_pos : 0 < ‖μ jstar w‖ := by
      have hex_ne : ∃ l : Fin k, l ≠ jstar := by
        by_cases hj0 : (jstar : ℕ) = 0
        · exact ⟨⟨1, by omega⟩, fun h ↦ absurd (congrArg Fin.val h) (by simp [hj0])⟩
        · exact ⟨⟨0, by omega⟩, fun h ↦ hj0 (congrArg Fin.val h).symm⟩
      obtain ⟨l, hlj⟩ := hex_ne
      exact lt_of_le_of_lt (norm_nonneg _) (hdom_w l hlj)
    have hpow_w : ∀ m, G (φ m) w ^ ψ (φ m) =
        ∑ l : Fin k, α l w * (μ l w) ^ ψ (φ m) := fun m ↦ by
      have hGm : G (φ m) w ^ ψ (φ m) = (linearRecurrenceSeq f init (ψ (φ m))).eval w :=
        hG_pow (φ m) (hUR hwU)
      rw [hGm, heval (ψ (φ m)) w hwU]
    exact local_norm_limit_eq_of_unique_dominant_me α μ w (hψ_mono.comp hφ_mono).tendsto_atTop
      (hg_conv.tendsto_at (hUR hwU)).norm hpow_w
      (((mem_iInter₂.mp hwD_α) jstar (Finset.mem_univ _)).2) hlam_pos hdom_w
  have hg_eq_Φ : ∀ w ∈ U, ‖g w‖ = Φ w :=
    eqOn_of_localMeetsBallsInME isOpen_ball hD_meets (hg_diff.continuousOn.norm.mono hUR)
      (continuousOn_fun_sup'_me huniv fun l _ ↦ (hμ_an l).continuousOn.norm) hg_eq_on_D
  exact ⟨δ, μ, hδ, hUR, hμ_an, hμ_root, hprod, hg_eq_Φ⟩

end PaperLib.Polynomial
