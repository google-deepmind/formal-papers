module

public import Mathlib.Data.Set.Card
public import PaperLib.AlgebraicGeometry.ProjectiveSpace.MultihomogeneousBezout

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact
import PaperLib.AlgebraicGeometry.ProjectiveSpace.HolomorphicLocalDegree
import PaperLib.AlgebraicGeometry.ProjectiveSpace.MultihomogeneousStartSystem
import PaperLib.AlgebraicGeometry.ProjectiveSpace.RegularMultihomogeneousSystems

/-!
# The Multihomogeneous Bézout Theorem for Isolated Complex Zeros

This module proves the **Multihomogeneous Bézout Theorem** for isolated complex zeros of square
polynomial systems on products of affine spaces unconditionally under standard Lean axioms,
together with its multidegree upper-bound, variable-equivalence, finiteness, and `Set.ncard`
corollaries.

Given a square system `F : ι → MvPolynomial (Σ l : κ, Fin (r l)) ℂ` with
`Fintype.card ι = ∑ l : κ, r l`, we homogenize `F` in the standard zeroth affine chart, choose a
nearby regular multihomogeneous system `G` via `dense_regularMultiHomogSystems`, and apply local
holomorphic degree persistence (`exists_zero_in_ball_of_isIsolatedZero_of_norm_sub_lt`) on pairwise
disjoint balls isolating a finite set `S` of isolated zeros of `F`. This injects `S` into
`multiProjZeroSet G`, whose exact cardinality is `multihomogBezoutBound r d` by
`ncard_multiProjZeroSet_eq_multihomogBezoutBound_of_mem_regular`.

## Main results

* `PaperLib.AlgebraicGeometry.multihomogeneous_bezout_card_isolatedZeros_le`: any finite set `S`
  of isolated complex zeros of a square polynomial system has cardinality at most
  `multihomogBezoutBound r (fun j l ↦ groupDegree l (F j))`.
* `PaperLib.AlgebraicGeometry.multihomogeneous_bezout_card_le_of_isMultidegreeBounded`,
  `PaperLib.AlgebraicGeometry.multihomogeneous_bezout_card_le_of_equiv`,
  `PaperLib.AlgebraicGeometry.finite_isolatedZeros_of_card_eq`,
  `PaperLib.AlgebraicGeometry.ncard_isolatedZeros_le_of_isMultidegreeBounded`: multidegree upper
  bound, variable-equivalence, finiteness, and `Set.ncard` corollaries.

## References

* A. Morgan and A. Sommese, *"A homotopy for solving general polynomial systems that respects
  m-homogeneous structures"*, Applied Mathematics and Computation **24**(2) (1987), 101–113,
  `doi:10.1016/0096-3003(87)90062-2`.
* W. Fulton, *Intersection Theory*, 2nd ed., Ergebnisse der Mathematik und ihrer Grenzgebiete (3)
  **2**, Springer-Verlag, Berlin, 1998, Example 8.4.2 and Theorem 12.3, ISBN `978-3-540-62046-4`.
* A. J. Sommese and C. W. Wampler, *The Numerical Solution of Systems of Polynomials Arising in
  Engineering and Science*, World Scientific, Hackensack, NJ, 2005, Chapter 8, Theorem 8.4.1,
  ISBN `978-981-256-184-8`.
* Karthik Sheshadri, *A short proof of a quadratic lower bound on the border determinantal
  complexity of $x_1^n+\cdots+x_n^n$ over $\mathbb{C}$: A simple human exposition*,
  arXiv:2606.11090 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace AlgebraicGeometry

open MvPolynomial
open scoped Topology ContDiff

private lemma real_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private def chartMonomial {K : ℕ} {r w : Fin K → ℕ} (idx : MultiProjChart r)
    (e : MultiHomogExp r w) (x : (Σ l : Fin K, Fin (r l)) → ℂ) : ℂ :=
  ∏ l : Fin K, ∏ v : Fin (r l + 1), (chartLift idx x l v) ^ (e.exp l v : ℕ)

/-! ### 3. Homogenization, persistence of isolated zeros, and the Multihomogeneous Bézout Theorem -/

section MainTheorem

private noncomputable def dehomogExp {K : ℕ} {r w : Fin K → ℕ} (e : MultiHomogExp r w) :
    (Σ l : Fin K, Fin (r l)) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun ⟨l, v⟩ ↦ (e.exp l v.succ : ℕ)

private lemma dehomogExp_injective {K : ℕ} {r w : Fin K → ℕ} :
    Function.Injective (dehomogExp (r := r) (w := w)) := by
  intro e₁ e₂ heq
  ext l i
  refine Fin.cases ?_ (fun v ↦ ?_) i
  · have hsum₁ := e₁.sum_eq l
    have hsum₂ := e₂.sum_eq l
    rw [Fin.sum_univ_succ] at hsum₁ hsum₂
    have htail :
        (∑ v : Fin (r l), (e₁.exp l v.succ : ℕ)) = ∑ v : Fin (r l), (e₂.exp l v.succ : ℕ) := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hv := DFunLike.congr_fun heq ⟨l, v⟩
      simpa [dehomogExp] using hv
    omega
  · have hv := DFunLike.congr_fun heq ⟨l, v⟩
    simpa [dehomogExp] using hv

private noncomputable def homogenizePoly {K : ℕ} {r : Fin K → ℕ} (w : Fin K → ℕ)
    (p : MvPolynomial (Σ l : Fin K, Fin (r l)) ℂ) : MultiHomogExp r w → ℂ :=
  fun e ↦ p.coeff (dehomogExp e)

private noncomputable def homogenizeSystem {K R : ℕ} {r : Fin K → ℕ}
    (F : Fin R → MvPolynomial (Σ l : Fin K, Fin (r l)) ℂ) :
    MultiHomogSystem r (fun j l ↦ groupDegree l (F j)) :=
  fun j ↦ homogenizePoly (fun l ↦ groupDegree l (F j)) (F j)

private lemma chartEval_homogenizeSystem {K R : ℕ} {r : Fin K → ℕ}
    (F : Fin R → MvPolynomial (Σ l : Fin K, Fin (r l)) ℂ)
    (x : (Σ l : Fin K, Fin (r l)) → ℂ) (j : Fin R) :
    chartEval (homogenizeSystem F) (fun _ ↦ 0) x j = MvPolynomial.eval x (F j) := by
  classical
  set p := F j
  set w : Fin K → ℕ := fun l ↦ groupDegree l p
  have hmon : ∀ e : MultiHomogExp r w,
      chartMonomial (fun _ ↦ 0) e x =
        ∏ u : Σ l : Fin K, Fin (r l), (x u) ^ (dehomogExp e u) := fun e ↦ by
    unfold chartMonomial
    have h1 :
        (∏ l : Fin K, ∏ i : Fin (r l + 1), (chartLift (fun _ ↦ 0) x l i) ^ (e.exp l i : ℕ)) =
          ∏ l : Fin K, ∏ v : Fin (r l), (x ⟨l, v⟩) ^ (e.exp l v.succ : ℕ) := by
      refine Finset.prod_congr rfl fun l _ ↦ ?_
      rw [Fin.prod_univ_succ, chartLift_apply_same, one_pow, one_mul]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      have hsucc : (0 : Fin (r l + 1)).succAbove v = v.succ := rfl
      rw [← hsucc, chartLift_apply_succAbove]
    rw [h1, ← Fintype.prod_sigma (f := fun u : Σ l : Fin K, Fin (r l) ↦
      (x u) ^ (e.exp u.1 u.2.succ : ℕ))]
    refine Finset.prod_congr rfl fun ⟨l, v⟩ _ ↦ ?_
    simp [dehomogExp]
  have hsup_sub : p.support ⊆ Finset.univ.image (dehomogExp (r := r) (w := w)) := by
    intro s hs
    have hle : ∀ l : Fin K, (∑ v : Fin (r l), s ⟨l, v⟩) ≤ w l :=
      fun l ↦ le_groupDegree_of_mem_support hs l
    have hle_each : ∀ l : Fin K, ∀ v : Fin (r l), s ⟨l, v⟩ ≤ w l := fun l v ↦
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)).trans (hle l)
    let e : MultiHomogExp r w :=
      { exp := fun l i ↦
          Fin.cases ⟨w l - ∑ v : Fin (r l), s ⟨l, v⟩, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
            (fun v ↦ ⟨s ⟨l, v⟩, Nat.lt_succ_of_le (hle_each l v)⟩) i
        sum_eq := fun l ↦ by
          rw [Fin.sum_univ_succ]
          have := hle l
          dsimp
          omega }
    refine Finset.mem_image.mpr ⟨e, Finset.mem_univ e, ?_⟩
    ext ⟨l, v⟩
    simp [dehomogExp, e]
  rw [chartEval_eq, evalMultiHomog_eq, evalMultiHomogPoly_eq_sum]
  change ∑ e : MultiHomogExp r w, p.coeff (dehomogExp e) * chartMonomial (fun _ ↦ 0) e x =
    MvPolynomial.eval x p
  simp_rw [hmon]
  rw [MvPolynomial.eval_eq']
  rw [← Finset.sum_image (f := fun s ↦ p.coeff s * ∏ u : Σ l : Fin K, Fin (r l), (x u) ^ (s u))
    (fun e₁ _ e₂ _ h ↦ dehomogExp_injective h)]
  symm
  refine Finset.sum_subset hsup_sub fun s _ hs_not ↦ ?_
  rw [MvPolynomial.notMem_support_iff.mp hs_not, zero_mul]

private lemma multihomogeneous_bezout_card_isolatedZeros_le_fin {K R : ℕ} (r : Fin K → ℕ)
    (F : Fin R → MvPolynomial (Σ l : Fin K, Fin (r l)) ℂ)
    (hcard : R = ∑ l : Fin K, r l)
    (S : Finset ((Σ l : Fin K, Fin (r l)) → ℂ))
    (hS : ∀ z ∈ S, IsIsolatedZero F z) :
    S.card ≤ multihomogBezoutBound r (fun j l ↦ groupDegree l (F j)) := by
  classical
  -- Handle `R = 0` directly (unique point in `Empty → ℂ` and Bézout bound `1`).
  by_cases hR0 : R = 0
  · subst hR0
    have hr0 : ∀ l : Fin K, r l = 0 := fun l ↦ by
      have hle : r l ≤ ∑ l' : Fin K, r l' :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)
      omega
    have : IsEmpty (Σ l : Fin K, Fin (r l)) :=
      ⟨fun ⟨l, v⟩ ↦ by have := v.isLt; have := hr0 l; omega⟩
    have : Subsingleton ((Σ l : Fin K, Fin (r l)) → ℂ) := inferInstance
    have hScard : S.card ≤ 1 := Finset.card_le_one.mpr fun a _ b _ ↦ Subsingleton.elim a b
    have hbez : multihomogBezoutBound r (fun j l ↦ groupDegree l (F j)) = 1 := by
      rw [multihomogBezoutBound_eq_coeff_chowPoly, multihomogChowPoly_eq_prod]
      have htarget : multihomogTargetExp r = 0 := by
        ext l
        simp [hr0 l]
      rw [htarget]
      simp
    omega
  have hR_pos : 0 < R := Nat.pos_of_ne_zero hR0
  -- Choose `ε > 0` isolating every `a ∈ S` in pairwise disjoint closed balls.
  have hiso_ball : ∀ a ∈ S, ∃ r₀ > 0, ∀ x ∈ Metric.closedBall a r₀,
      (∀ j, eval x (F j) = 0) → x = a := fun a ha ↦ by
    obtain ⟨_, U, hU, huniq⟩ := isIsolatedZero_iff.mp (hS a ha)
    rw [Metric.mem_nhds_iff] at hU
    obtain ⟨r₀, hr₀, hr₀_sub⟩ := hU
    exact ⟨r₀ / 2, half_pos hr₀, fun x hx h0 ↦
      huniq x (hr₀_sub (Metric.closedBall_subset_ball (half_lt_self hr₀) hx)) h0⟩
  have hε_ex : ∃ ε > 0,
      (∀ a ∈ S, ∀ x ∈ Metric.closedBall a ε, (∀ j, eval x (F j) = 0) → x = a) ∧
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (Metric.ball a ε) (Metric.ball b ε)) := by
    by_cases hSne : S.Nonempty
    · choose ra hra_pos hra_uniq using fun a : S ↦ hiso_ball a.val a.property
      let ε₁ : ℝ := S.attach.inf' (Finset.attach_nonempty_iff.mpr hSne) ra
      have hε₁_pos : 0 < ε₁ := (Finset.lt_inf'_iff _).mpr fun a _ ↦ hra_pos a
      let P : Finset (((Σ l : Fin K, Fin (r l)) → ℂ) × ((Σ l : Fin K, Fin (r l)) → ℂ)) :=
        (S ×ˢ S).filter fun ab ↦ ab.1 ≠ ab.2
      have hε₂_ex : ∃ ε₂ > 0, ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ε₂ ≤ dist a b / 2 := by
        by_cases hPne : P.Nonempty
        · let ε₂ : ℝ := P.inf' hPne (fun ab ↦ dist ab.1 ab.2 / 2)
          have hε₂_pos : 0 < ε₂ := (Finset.lt_inf'_iff _).mpr fun ab hab ↦
            half_pos (dist_pos.mpr (Finset.mem_filter.mp hab).2)
          refine ⟨ε₂, hε₂_pos, fun a ha b hb hab ↦ ?_⟩
          have habP : (a, b) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩
          exact Finset.inf'_le (fun p ↦ dist p.1 p.2 / 2) habP
        · refine ⟨1, zero_lt_one, fun a ha b hb hab ↦ ?_⟩
          have habP : (a, b) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩
          exact (hPne ⟨(a, b), habP⟩).elim
      obtain ⟨ε₂, hε₂_pos, hε₂_le⟩ := hε₂_ex
      refine ⟨min ε₁ ε₂, lt_min hε₁_pos hε₂_pos, ?_, ?_⟩
      · intro a ha x hx h0
        have hle : min ε₁ ε₂ ≤ ra ⟨a, ha⟩ :=
          (min_le_left _ _).trans (Finset.inf'_le ra (Finset.mem_attach _ ⟨a, ha⟩))
        exact hra_uniq ⟨a, ha⟩ x (Metric.closedBall_subset_closedBall hle hx) h0
      · intro a ha b hb hab
        rw [Set.disjoint_left]
        intro x hxa hxb
        have h1 : dist a b ≤ dist a x + dist x b := dist_triangle a x b
        have h2 : dist a x < min ε₁ ε₂ := by rw [dist_comm]; exact Metric.mem_ball.mp hxa
        have h3 : dist x b < min ε₁ ε₂ := Metric.mem_ball.mp hxb
        have h4 : min ε₁ ε₂ ≤ dist a b / 2 := (min_le_right _ _).trans (hε₂_le a ha b hb hab)
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      subst hSne
      exact ⟨1, zero_lt_one, fun _ ha ↦ (Finset.notMem_empty _ ha).elim,
        fun _ ha ↦ (Finset.notMem_empty _ ha).elim⟩
  obtain ⟨ε, hε_pos, hε_uniq, hε_disj⟩ := hε_ex
  -- Transport along `eVar : (Σ l, Fin (r l)) ≃ Fin R` to invoke `HolomorphicLocalDegree`.
  let eVar : (Σ l : Fin K, Fin (r l)) ≃ Fin R :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_sigma]; simp [hcard])
  let eIso : ((Σ l : Fin K, Fin (r l)) → ℂ) ≃ₗᵢ[ℂ] (Fin R → ℂ) :=
    { toFun := fun x i ↦ x (eVar.symm i)
      invFun := fun y u ↦ y (eVar u)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun x ↦ funext fun u ↦ by simp
      right_inv := fun y ↦ funext fun i ↦ by simp
      norm_map' := fun x ↦ by
        simp only [Pi.norm_def]
        congr 1
        apply le_antisymm
        · refine Finset.sup_le fun i _ ↦ ?_
          exact Finset.le_sup (f := fun u ↦ ‖x u‖₊) (Finset.mem_univ (eVar.symm i))
        · refine Finset.sup_le fun u _ ↦ ?_
          have h := Finset.le_sup (f := fun i ↦ ‖x (eVar.symm i)‖₊) (Finset.mem_univ (eVar u))
          simpa using h }
  have heIso_apply : ∀ x i, eIso x i = x (eVar.symm i) := fun _ _ ↦ rfl
  let F' : Fin R → MvPolynomial (Fin R) ℂ := fun j ↦ MvPolynomial.rename eVar (F j)
  have heval_F' : ∀ x j, eval (eIso x) (F' j) = eval x (F j) := fun x j ↦ by
    have hcomp : eIso x ∘ eVar = x := funext fun u ↦ by simp [eIso]
    rw [MvPolynomial.eval_rename, hcomp]
  have hpers_each : ∀ a ∈ S, ∃ δ > 0, ∀ g : ((Σ l : Fin K, Fin (r l)) → ℂ) → (Fin R → ℂ),
      ContDiff ℝ ∞ g →
      (∀ x ∈ Metric.closedBall a ε, ‖g x - fun j ↦ eval x (F j)‖ < δ) →
      ∃ x ∈ Metric.ball a ε, g x = 0 := fun a ha ↦ by
    have ha' : IsIsolatedZero F' (eIso a) := by
      have heq : eIso a = a ∘ eVar.symm := funext (heIso_apply a)
      rw [heq]
      exact (hS a ha).of_equiv eVar (Equiv.refl (Fin R))
    have huniq' : ∀ y ∈ Metric.closedBall (eIso a) ε, (∀ j, eval y (F' j) = 0) → y = eIso a := by
      intro y hy h0
      have hx_cl : eIso.symm y ∈ Metric.closedBall a ε := by
        rw [Metric.mem_closedBall] at hy ⊢
        simpa using (eIso.symm.isometry.dist_eq y (eIso a)).trans_le hy
      have hx0 : ∀ j, eval (eIso.symm y) (F j) = 0 := fun j ↦ by
        rw [← heval_F', LinearIsometryEquiv.apply_symm_apply]
        exact h0 j
      have hxeq := hε_uniq a ha (eIso.symm y) hx_cl hx0
      simpa using congrArg eIso hxeq
    obtain ⟨δ, hδ, hpers⟩ :=
      exists_zero_in_ball_of_isIsolatedZero_of_norm_sub_lt F' ha' hε_pos huniq'
    refine ⟨δ, hδ, fun g hg hclose ↦ ?_⟩
    let g' : (Fin R → ℂ) → (Fin R → ℂ) := fun y ↦ g (eIso.symm y)
    have heIso_sm : ContDiff ℝ ∞ (fun y : Fin R → ℂ ↦ eIso.symm y) :=
      contDiff_pi.mpr fun u ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin R ↦ ℂ)
        (eVar u)).contDiff
    have hg'_sm : ContDiff ℝ ∞ g' := hg.comp heIso_sm
    have hg'_close : ∀ y ∈ Metric.closedBall (eIso a) ε, ‖g' y - fun j ↦ eval y (F' j)‖ < δ := by
      intro y hy
      have hx_cl : eIso.symm y ∈ Metric.closedBall a ε := by
        rw [Metric.mem_closedBall] at hy ⊢
        simpa using (eIso.symm.isometry.dist_eq y (eIso a)).trans_le hy
      have hev : (fun j ↦ eval y (F' j)) = fun j ↦ eval (eIso.symm y) (F j) := funext fun j ↦ by
        rw [← heval_F', LinearIsometryEquiv.apply_symm_apply]
      rw [hev]
      exact hclose (eIso.symm y) hx_cl
    obtain ⟨y, hy_ball, hy0⟩ := hpers g' hg'_sm hg'_close
    refine ⟨eIso.symm y, ?_, hy0⟩
    rw [Metric.mem_ball] at hy_ball ⊢
    simpa using (eIso.symm.isometry.dist_eq y (eIso a)).trans_lt hy_ball
  -- Take a uniform `δ > 0` across all `a ∈ S`.
  have hδ_ex : ∃ δ > 0, ∀ a ∈ S, ∀ g : ((Σ l : Fin K, Fin (r l)) → ℂ) → (Fin R → ℂ),
      ContDiff ℝ ∞ g →
      (∀ x ∈ Metric.closedBall a ε, ‖g x - fun j ↦ eval x (F j)‖ < δ) →
      ∃ x ∈ Metric.ball a ε, g x = 0 := by
    by_cases hSne : S.Nonempty
    · choose δa hδa_pos hδa_pers using fun a : S ↦ hpers_each a.val a.property
      let δ : ℝ := S.attach.inf' (Finset.attach_nonempty_iff.mpr hSne) δa
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun a _ ↦ hδa_pos a
      refine ⟨δ, hδ_pos, fun a ha g hg hclose ↦ ?_⟩
      have hle : δ ≤ δa ⟨a, ha⟩ := Finset.inf'_le δa (Finset.mem_attach _ ⟨a, ha⟩)
      exact hδa_pers ⟨a, ha⟩ g hg fun x hx ↦ (hclose x hx).trans_le hle
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      subst hSne
      exact ⟨1, zero_lt_one, fun _ ha ↦ (Finset.notMem_empty _ ha).elim⟩
  obtain ⟨δ, hδ_pos, hδ_pers⟩ := hδ_ex
  -- Uniformly bound `‖chartEval G 0 x - chartEval (homogenizeSystem F) 0 x‖` on `Kset`.
  set d : Fin R → Fin K → ℕ := fun j l ↦ groupDegree l (F j)
  set Fhom : MultiHomogSystem r d := homogenizeSystem F
  let Kset : Set ((Σ l : Fin K, Fin (r l)) → ℂ) := ⋃ a ∈ S, Metric.closedBall a ε
  have hKset_comp : IsCompact Kset :=
    S.finite_toSet.isCompact_biUnion fun a _ ↦ isCompact_closedBall a ε
  have hM_ex : ∃ M : ℝ, 1 ≤ M ∧ ∀ x ∈ Kset, ‖x‖ ≤ M := by
    by_cases hKne : Kset.Nonempty
    · obtain ⟨M, hM⟩ := hKset_comp.exists_bound_of_continuousOn continuous_id.continuousOn
      exact ⟨max 1 M, le_max_left _ _, fun x hx ↦ (hM x hx).trans (le_max_right _ _)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      exact ⟨1, le_rfl, fun x hx ↦ (hKne ▸ hx).elim⟩
  obtain ⟨M, hM1, hM_le⟩ := hM_ex
  let Dtot : ℕ := Finset.univ.sup fun j : Fin R ↦ ∑ l : Fin K, d j l
  let Ccard : ℕ := Finset.univ.sup fun j : Fin R ↦ Fintype.card (MultiHomogExp r (d j))
  let Ctot : ℝ := 1 + (Ccard : ℝ) * M ^ Dtot
  have hCtot_pos : 0 < Ctot := by positivity
  -- Pick a regular system `G` within `δ / Ctot` of `Fhom`.
  obtain ⟨G, hG_reg, hG_ball⟩ :=
    (dense_regularMultiHomogSystems r d).exists_mem_open Metric.isOpen_ball
      ⟨Fhom, Metric.mem_ball_self (div_pos hδ_pos hCtot_pos)⟩
  have hG_close : ∀ a ∈ S, ∀ x ∈ Metric.closedBall a ε,
      ‖chartEval G (fun _ ↦ 0) x - fun j ↦ eval x (F j)‖ < δ := by
    intro a ha x hx
    have hxK : x ∈ Kset := Set.mem_biUnion ha hx
    rw [pi_norm_lt_iff hδ_pos]
    intro j
    have hdiff : chartEval G (fun _ ↦ 0) x j - eval x (F j) =
        ∑ e : MultiHomogExp r (d j), (G j e - Fhom j e) * chartMonomial (fun _ ↦ 0) e x := by
      rw [← chartEval_homogenizeSystem F x j, chartEval_eq, chartEval_eq, evalMultiHomog_eq,
        evalMultiHomog_eq, evalMultiHomogPoly_eq_sum, evalMultiHomogPoly_eq_sum]
      unfold chartMonomial
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ by ring
    rw [Pi.sub_apply, hdiff]
    have hmon_le : ∀ e : MultiHomogExp r (d j), ‖chartMonomial (fun _ ↦ 0) e x‖ ≤ M ^ Dtot := by
      intro e
      unfold chartMonomial
      rw [norm_prod]
      have hle_group : ∀ l : Fin K,
          ‖∏ i : Fin (r l + 1), (chartLift (fun _ ↦ 0) x l i) ^ (e.exp l i : ℕ)‖ ≤ M ^ d j l := by
        intro l
        rw [norm_prod]
        calc
          ∏ i : Fin (r l + 1), ‖(chartLift (fun _ ↦ 0) x l i) ^ (e.exp l i : ℕ)‖
              ≤ ∏ i : Fin (r l + 1), M ^ (e.exp l i : ℕ) := by
                refine real_prod_le_prod Finset.univ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
                rw [norm_pow]
                refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
                refine Fin.cases ?_ (fun v ↦ ?_) i
                · simp [hM1]
                · have hsucc : (0 : Fin (r l + 1)).succAbove v = v.succ := rfl
                  rw [← hsucc, chartLift_apply_succAbove]
                  exact (norm_le_pi_norm x ⟨l, v⟩).trans (hM_le x hxK)
          _ = M ^ (∑ i : Fin (r l + 1), (e.exp l i : ℕ)) := by rw [Finset.prod_pow_eq_pow_sum]
          _ = M ^ d j l := by rw [e.sum_eq l]
      calc
        ∏ l : Fin K, ‖∏ i : Fin (r l + 1), (chartLift (fun _ ↦ 0) x l i) ^ (e.exp l i : ℕ)‖
            ≤ ∏ l : Fin K, M ^ d j l :=
          real_prod_le_prod Finset.univ (fun _ _ ↦ norm_nonneg _) fun l _ ↦ hle_group l
        _ = M ^ (∑ l : Fin K, d j l) := by rw [Finset.prod_pow_eq_pow_sum]
        _ ≤ M ^ Dtot := pow_le_pow_right₀ hM1
            (Finset.le_sup (f := fun j' : Fin R ↦ ∑ l : Fin K, d j' l) (Finset.mem_univ j))
    have hsum_le : ‖∑ e : MultiHomogExp r (d j),
        (G j e - Fhom j e) * chartMonomial (fun _ ↦ 0) e x‖ ≤
        (Fintype.card (MultiHomogExp r (d j)) : ℝ) * M ^ Dtot * ‖G - Fhom‖ := by
      calc
        ‖∑ e : MultiHomogExp r (d j), (G j e - Fhom j e) * chartMonomial (fun _ ↦ 0) e x‖
            ≤ ∑ e : MultiHomogExp r (d j), ‖(G j e - Fhom j e) * chartMonomial (fun _ ↦ 0) e x‖ :=
              norm_sum_le _ _
        _ ≤ ∑ _e : MultiHomogExp r (d j), ‖G - Fhom‖ * M ^ Dtot := by
            refine Finset.sum_le_sum fun e _ ↦ ?_
            rw [norm_mul]
            have hcoeff : ‖G j e - Fhom j e‖ ≤ ‖G - Fhom‖ :=
              (norm_le_pi_norm (G j - Fhom j) e).trans (norm_le_pi_norm (G - Fhom) j)
            exact mul_le_mul hcoeff (hmon_le e) (norm_nonneg _) (norm_nonneg _)
        _ = (Fintype.card (MultiHomogExp r (d j)) : ℝ) * M ^ Dtot * ‖G - Fhom‖ := by
            simp [mul_assoc, mul_comm]
    have hlt_G : ‖G - Fhom‖ < δ / Ctot := by
      simpa [Metric.mem_ball, dist_eq_norm] using hG_ball
    have hcoeff_lt : (Fintype.card (MultiHomogExp r (d j)) : ℝ) * M ^ Dtot < Ctot := by
      have hcle : (Fintype.card (MultiHomogExp r (d j)) : ℝ) ≤ (Ccard : ℝ) := by
        exact_mod_cast Finset.le_sup
          (f := fun j' : Fin R ↦ Fintype.card (MultiHomogExp r (d j'))) (Finset.mem_univ j)
      have hmul : (Fintype.card (MultiHomogExp r (d j)) : ℝ) * M ^ Dtot ≤ (Ccard : ℝ) * M ^ Dtot :=
        mul_le_mul_of_nonneg_right hcle (by positivity)
      dsimp only [Ctot]
      linarith
    calc
      ‖∑ e : MultiHomogExp r (d j), (G j e - Fhom j e) * chartMonomial (fun _ ↦ 0) e x‖
          ≤ (Fintype.card (MultiHomogExp r (d j)) : ℝ) * M ^ Dtot * ‖G - Fhom‖ := hsum_le
      _ ≤ (Fintype.card (MultiHomogExp r (d j)) : ℝ) * M ^ Dtot * (δ / Ctot) :=
          mul_le_mul_of_nonneg_left hlt_G.le (by positivity)
      _ < Ctot * (δ / Ctot) := mul_lt_mul_of_pos_right hcoeff_lt (div_pos hδ_pos hCtot_pos)
      _ = δ := mul_div_cancel₀ δ hCtot_pos.ne'
  -- Each `a ∈ S` gives a zero `xG a ∈ Metric.ball a ε` of `chartEval G 0`.
  have hzero_each : ∀ a : S, ∃ x ∈ Metric.ball a.val ε, chartEval G (fun _ ↦ 0) x = 0 := fun a ↦
    hδ_pers a.val a.property (chartEval G (fun _ ↦ 0))
      ((contDiff_chartEval G (fun _ ↦ 0)).restrict_scalars ℝ) (hG_close a.val a.property)
  choose xG hxG_ball hxG_zero using hzero_each
  let φ : S → MultiProj r := fun a ↦ chartPoint (fun _ ↦ 0) (xG a)
  have hφ_mem : ∀ a : S, φ a ∈ multiProjZeroSet G := fun a ↦
    (mem_multiProjZeroSet_iff G _).mpr
      ((isMultiProjZero_chartPoint_iff G (fun _ ↦ 0) (xG a)).mpr (hxG_zero a))
  have hφ_inj : Function.Injective φ := by
    intro a₁ a₂ heq
    have hx_eq : xG a₁ = xG a₂ := chartPoint_injective (fun _ ↦ 0) heq
    by_contra hne
    have hdisj := hε_disj a₁.val a₁.property a₂.val a₂.property (fun h ↦ hne (Subtype.ext h))
    exact Set.disjoint_left.mp hdisj (hxG_ball a₁) (hx_eq ▸ hxG_ball a₂)
  obtain ⟨hG_fin, hG_card⟩ :=
    ncard_multiProjZeroSet_eq_multihomogBezoutBound_of_mem_regular hcard hG_reg
  calc
    S.card = Fintype.card S := (Fintype.card_coe S).symm
    _ = (Set.range φ).ncard := by
        rw [Set.ncard_range_of_injective hφ_inj, Nat.card_eq_fintype_card]
    _ ≤ (multiProjZeroSet G).ncard :=
        Set.ncard_le_ncard (Set.range_subset_iff.mpr hφ_mem) hG_fin
    _ = multihomogBezoutBound r d := hG_card

private lemma multihomogBezoutBound_reindex_group {κ₁ κ₂ ι : Type*} [Fintype κ₁] [Fintype κ₂]
    [Fintype ι] (r : κ₂ → ℕ) (d : ι → κ₂ → ℕ) (e : κ₁ ≃ κ₂) :
    multihomogBezoutBound (fun l₁ ↦ r (e l₁)) (fun j l₁ ↦ d j (e l₁)) =
      multihomogBezoutBound r d := by
  classical
  rw [multihomogBezoutBound_eq_coeff_chowPoly, multihomogBezoutBound_eq_coeff_chowPoly,
    multihomogChowPoly_eq_prod, multihomogChowPoly_eq_prod]
  have hren :
      MvPolynomial.rename e (∏ j : ι, ∑ l₁ : κ₁, C (d j (e l₁)) * X l₁) =
        ∏ j : ι, ∑ l₂ : κ₂, C (d j l₂) * X l₂ := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [map_sum]
    simp only [map_mul, rename_C, rename_X]
    exact Equiv.sum_comp e fun l₂ ↦ C (d j l₂) * X l₂
  have hmap : Finsupp.mapDomain e (multihomogTargetExp (fun l₁ ↦ r (e l₁))) =
      multihomogTargetExp r := by
    ext l₂
    rw [Finsupp.mapDomain_equiv_apply]
    simp
  rw [← hren, ← hmap, MvPolynomial.coeff_rename_mapDomain _ e.injective]

private lemma sigma_fin_ext' {α : Type*} {n : α → ℕ} {a b : Σ l : α, Fin (n l)}
    (h1 : a.1 = b.1) (h2 : (a.2 : ℕ) = (b.2 : ℕ)) : a = b := by
  rcases a with ⟨l₁, v₁⟩
  rcases b with ⟨l₂, v₂⟩
  dsimp at h1 h2
  subst h1
  congr 1
  exact Fin.ext h2

universe u

/-- **Multihomogeneous Bézout Theorem for Isolated Complex Zeros**: for any square system of
`r_total = ∑ l : κ, r l` complex polynomials `F : ι → MvPolynomial (Σ l : κ, Fin (r l)) ℂ` in
variable groups of sizes `r : κ → ℕ`, the cardinality of any finite set `S` of isolated complex
zeros of `F` in the Euclidean topology (even when `F` also admits positive-dimensional solution
components) is at most the multihomogeneous Bézout coefficient
`[∏ l, Y_l^{r_l}] ∏ j, (∑ l, deg_l(F_j) Y_l)`. -/
theorem multihomogeneous_bezout_card_isolatedZeros_le
    {κ ι : Type u} [Fintype κ] [Fintype ι] (r : κ → ℕ)
    (F : ι → MvPolynomial (Σ l : κ, Fin (r l)) ℂ)
    (hcard : Fintype.card ι = ∑ l : κ, r l)
    (S : Finset ((Σ l : κ, Fin (r l)) → ℂ))
    (hS : ∀ z ∈ S, IsIsolatedZero F z) :
    S.card ≤ multihomogBezoutBound r (fun j l ↦ groupDegree l (F j)) := by
  classical
  let eκ : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let r' : Fin (Fintype.card κ) → ℕ := fun l ↦ r (eκ.symm l)
  let eσ : (Σ l : κ, Fin (r l)) ≃ (Σ l' : Fin (Fintype.card κ), Fin (r' l')) :=
    { toFun := fun ⟨l, v⟩ ↦ ⟨eκ l, Fin.cast (by simp [r']) v⟩
      invFun := fun ⟨l', v'⟩ ↦ ⟨eκ.symm l', v'⟩
      left_inv := fun ⟨l, v⟩ ↦ sigma_fin_ext' (eκ.symm_apply_apply l) (by simp)
      right_inv := fun ⟨l', v'⟩ ↦ sigma_fin_ext' (eκ.apply_symm_apply l') (by simp) }
  let F' : Fin (Fintype.card ι) → MvPolynomial (Σ l' : Fin (Fintype.card κ), Fin (r' l')) ℂ :=
    fun j' ↦ MvPolynomial.rename eσ (F (eι.symm j'))
  let emb : ((Σ l : κ, Fin (r l)) → ℂ) ↪
      ((Σ l' : Fin (Fintype.card κ), Fin (r' l')) → ℂ) :=
    (Equiv.piCongrLeft' (fun _ ↦ ℂ) eσ).toEmbedding
  have hS' : ∀ w ∈ S.map emb, IsIsolatedZero F' w := by
    intro w hw
    rcases Finset.mem_map.mp hw with ⟨z, hzS, rfl⟩
    have hemb : emb z = z ∘ eσ.symm := by
      ext u
      simp [emb, Equiv.piCongrLeft']
    rw [hemb]
    exact (hS z hzS).of_equiv eσ eι
  have hcard' : Fintype.card ι = ∑ l' : Fin (Fintype.card κ), r' l' := by
    rw [hcard, ← Equiv.sum_comp eκ.symm r]
  have hdeg_le : ∀ j' l', groupDegree l' (F' j') ≤ groupDegree (eκ.symm l') (F (eι.symm j')) := by
    intro j' l'
    rw [groupDegree_le_iff]
    intro s' hs'
    have hs'_mem : s' ∈ (F (eι.symm j')).support.image (Finsupp.mapDomain eσ) := by
      have hsup : (MvPolynomial.rename eσ (F (eι.symm j'))).support ⊆
          (F (eι.symm j')).support.image (Finsupp.mapDomain eσ) := by
        intro t ht
        have hnz : (MvPolynomial.rename eσ (F (eι.symm j'))).coeff t ≠ 0 :=
          MvPolynomial.mem_support_iff.mp ht
        have ht_eq : t = Finsupp.mapDomain eσ (Finsupp.mapDomain eσ.symm t) := by
          rw [← Finsupp.mapDomain_comp, eσ.self_comp_symm, Finsupp.mapDomain_id]
        rw [ht_eq, MvPolynomial.coeff_rename_mapDomain _ eσ.injective] at hnz
        exact Finset.mem_image.mpr ⟨Finsupp.mapDomain eσ.symm t,
          MvPolynomial.mem_support_iff.mpr hnz, ht_eq.symm⟩
      exact hsup hs'
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hs'_mem
    have hsum_eq : (∑ v' : Fin (r' l'), (Finsupp.mapDomain eσ s) ⟨l', v'⟩) =
        ∑ v : Fin (r (eκ.symm l')), s ⟨eκ.symm l', v⟩ := by
      refine Finset.sum_congr rfl fun v' _ ↦ ?_
      rw [Finsupp.mapDomain_equiv_apply]
      rfl
    rw [hsum_eq]
    exact le_groupDegree_of_mem_support hs (eκ.symm l')
  calc
    S.card = (S.map emb).card := (Finset.card_map emb).symm
    _ ≤ multihomogBezoutBound r' (fun j' l' ↦ groupDegree l' (F' j')) :=
        multihomogeneous_bezout_card_isolatedZeros_le_fin r' F' hcard' (S.map emb) hS'
    _ ≤ multihomogBezoutBound r' (fun j' l' ↦ groupDegree (eκ.symm l') (F (eι.symm j'))) :=
        multihomogBezoutBound_mono r' hdeg_le
    _ = multihomogBezoutBound r (fun j' l ↦ groupDegree l (F (eι.symm j'))) :=
        multihomogBezoutBound_reindex_group r (fun j' l ↦ groupDegree l (F (eι.symm j'))) eκ.symm
    _ = multihomogBezoutBound r (fun j l ↦ groupDegree l (F j)) :=
        multihomogBezoutBound_reindex_eqn r (fun j l ↦ groupDegree l (F j)) eι.symm

/-- **Multihomogeneous Bézout Bound under Multidegree Upper Bounds**: if a square system
`F : ι → MvPolynomial (Σ l : κ, Fin (r l)) ℂ` satisfies `IsMultidegreeBounded (d j) (F j)` for
each equation `j : ι`, then any finite set `S` of isolated complex zeros has cardinality at most
`multihomogBezoutBound r d`. -/
theorem multihomogeneous_bezout_card_le_of_isMultidegreeBounded
    {κ ι : Type u} [Fintype κ] [Fintype ι] (r : κ → ℕ)
    (F : ι → MvPolynomial (Σ l : κ, Fin (r l)) ℂ)
    (d : ι → κ → ℕ)
    (hcard : Fintype.card ι = ∑ l : κ, r l)
    (hdeg : ∀ j : ι, IsMultidegreeBounded (d j) (F j))
    (S : Finset ((Σ l : κ, Fin (r l)) → ℂ))
    (hS : ∀ z ∈ S, IsIsolatedZero F z) :
    S.card ≤ multihomogBezoutBound r d :=
  (multihomogeneous_bezout_card_isolatedZeros_le r F hcard S hS).trans
    (multihomogBezoutBound_mono r fun j l ↦ (isMultidegreeBounded_iff.mp (hdeg j)) l)

/-- **Multihomogeneous Bézout Bound across Variable Equivalence**: for any variable index type `σ`
equipped with an equivalence `eσ : σ ≃ Σ l : κ, Fin (r l)`, if `F : ι → MvPolynomial σ ℂ` is a
square system whose renamed polynomials `MvPolynomial.rename eσ (F j)` are multidegree-bounded by
`d j`, then any finite set `S : Finset (σ → ℂ)` of isolated complex zeros of `F` satisfies
`S.card ≤ multihomogBezoutBound r d`. -/
theorem multihomogeneous_bezout_card_le_of_equiv
    {σ κ ι : Type u} [Fintype κ] [Fintype ι] (r : κ → ℕ)
    (eσ : σ ≃ Σ l : κ, Fin (r l))
    (F : ι → MvPolynomial σ ℂ)
    (d : ι → κ → ℕ)
    (hcard : Fintype.card ι = ∑ l : κ, r l)
    (hdeg : ∀ j : ι, IsMultidegreeBounded (d j) (MvPolynomial.rename eσ (F j)))
    (S : Finset (σ → ℂ))
    (hS : ∀ z ∈ S, IsIsolatedZero F z) :
    S.card ≤ multihomogBezoutBound r d := by
  classical
  let emb : (σ → ℂ) ↪ ((Σ l : κ, Fin (r l)) → ℂ) :=
    (Equiv.piCongrLeft' (fun _ ↦ ℂ) eσ).toEmbedding
  have hmap : ∀ w ∈ S.map emb, IsIsolatedZero (fun j ↦ MvPolynomial.rename eσ (F j)) w := by
    intro w hw
    rcases Finset.mem_map.mp hw with ⟨z, hzS, rfl⟩
    have hemb : emb z = z ∘ eσ.symm := by
      ext u
      simp [emb, Equiv.piCongrLeft']
    rw [hemb]
    exact (hS z hzS).of_equiv eσ (Equiv.refl ι)
  rw [← Finset.card_map emb]
  exact multihomogeneous_bezout_card_le_of_isMultidegreeBounded r
    (fun j ↦ MvPolynomial.rename eσ (F j)) d hcard hdeg (S.map emb) hmap

/-- The set of all isolated complex zeros of any square polynomial system
`F : ι → MvPolynomial (Σ l : κ, Fin (r l)) ℂ` is finite. -/
theorem finite_isolatedZeros_of_card_eq
    {κ ι : Type u} [Fintype κ] [Fintype ι] (r : κ → ℕ)
    (F : ι → MvPolynomial (Σ l : κ, Fin (r l)) ℂ)
    (hcard : Fintype.card ι = ∑ l : κ, r l) :
    {z : (Σ l : κ, Fin (r l)) → ℂ | IsIsolatedZero F z}.Finite := by
  by_contra hinf
  have hinf' : {z : (Σ l : κ, Fin (r l)) → ℂ | IsIsolatedZero F z}.Infinite := hinf
  obtain ⟨S, hS_sub, hS_card⟩ :=
    hinf'.exists_subset_card_eq
      (multihomogBezoutBound r (fun j l ↦ groupDegree l (F j)) + 1)
  have hle :=
    multihomogeneous_bezout_card_isolatedZeros_le r F hcard S fun z hz ↦ hS_sub hz
  omega

/-- Global `Set.ncard` form of the multihomogeneous Bézout bound on the full set of isolated
complex zeros of a square multidegree-bounded system. -/
theorem ncard_isolatedZeros_le_of_isMultidegreeBounded
    {κ ι : Type u} [Fintype κ] [Fintype ι] (r : κ → ℕ)
    (F : ι → MvPolynomial (Σ l : κ, Fin (r l)) ℂ)
    (d : ι → κ → ℕ)
    (hcard : Fintype.card ι = ∑ l : κ, r l)
    (hdeg : ∀ j : ι, IsMultidegreeBounded (d j) (F j)) :
    {z : (Σ l : κ, Fin (r l)) → ℂ | IsIsolatedZero F z}.ncard ≤ multihomogBezoutBound r d := by
  have hfin := finite_isolatedZeros_of_card_eq r F hcard
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact multihomogeneous_bezout_card_le_of_isMultidegreeBounded r F d hcard hdeg hfin.toFinset
    fun z hz ↦ (hfin.mem_toFinset.mp hz)

end MainTheorem

end AlgebraicGeometry

end PaperLib
