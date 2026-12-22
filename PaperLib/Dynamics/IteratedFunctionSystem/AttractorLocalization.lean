/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson

/-!
# Closed-Ball Localization of Hutchinson–Barnsley Attractors

This module establishes closed-ball localization coverings for the unique compact attractor of a
finite hyperbolic iterated function system (IFS) $w : \mathrm{Fin}\,(m + 2) \to X \to X$ on a
nonempty complete metric space $(X, d)$, following Anghelina and Miculescu (*Chaos, Solitons &
Fractals* **173** (2023), 113674, Theorem 3.1 and Remark 3.2):

1. **Fixed-point diameter and localization radii**: `Dynamics.fixedPointMaxDist` measuring
   $M := \max_{i, j} d(\gamma_i, \gamma_j)$ among branch fixed points $\gamma_i$,
   `Dynamics.localizationBallRadius` defining
   $$r_i := \begin{cases}
     M s_i \dfrac{1 + s_{m+1}}{1 - s_m s_{m+1}}, & i < m + 1, \\
     M s_{m+1} \dfrac{1 + s_m}{1 - s_m s_{m+1}}, & i = m + 1,
   \end{cases}$$
   and the finite closed-ball union `Dynamics.localizationCovering`.
2. **Closed-ball attractor localization**: `Dynamics.attractor_subset_localizationCovering`
   proving $\mathcal{A}_w \subseteq \bigcup_{i=0}^{m+1} B[\gamma_i, r_i]$ when
   $0 \le s_0 \le \dots \le s_{m+1} < 1$, together with the permutation-reordered version
   `Dynamics.attractor_subset_localizationCovering_perm` and the uniform-radius corollary
   `Dynamics.attractor_subset_iUnion_closedBall_uniform`.
3. **Hausdorff convergence of shrinking localization coverings**:
   `Dynamics.hausdorffDist_localizationCovering_le` and
   `Dynamics.tendsto_hausdorffDist_localizationCovering_attractor` showing that for a bounded set
   $A$ covered by localization coverings with centers in $A$ and contraction parameters bounded by
   $r_k \to 0$, the localization coverings converge to $A$ in Hausdorff distance.
4. **Explicit examples on $\mathbb{R}$**: `Dynamics.localizationCovering_halfContractionIFS` and
   `Dynamics.not_attractor_subset_localizationCovering_shifted`.

## Main definitions

* `Dynamics.fixedPointMaxDist`: pairwise maximum distance $M = \max_{i, j} d(\gamma_i, \gamma_j)$
  among branch fixed points.
* `Dynamics.localizationBallRadius`: branch localization radius $r_i$ determined by $s$ and $M$.
* `Dynamics.localizationCovering`: finite union $\bigcup_{i=0}^{m+1} B[\gamma_i, r_i]$ of
  closed balls centered at the branch fixed points.

## Main results

* `Dynamics.isClosed_localizationCovering`, `Dynamics.nonempty_localizationCovering`,
  `Dynamics.localizationBallRadius_nonneg`, `Dynamics.localizationBallRadius_le_uniform`:
  basic topological and radius bounds for `Dynamics.localizationCovering`.
* `Dynamics.attractor_subset_localizationCovering`,
  `Dynamics.attractor_subset_localizationCovering_perm`,
  `Dynamics.attractor_subset_iUnion_closedBall_uniform`: closed-ball localization of
  Hutchinson–Barnsley attractors and its permutation and uniform-radius variants.
* `Dynamics.hausdorffDist_localizationCovering_le`,
  `Dynamics.tendsto_hausdorffDist_localizationCovering_attractor`: Hausdorff distance bound and
  convergence of shrinking localization coverings.
* `Dynamics.localizationCovering_halfContractionIFS`,
  `Dynamics.not_attractor_subset_localizationCovering_shifted`: explicit example and
  counterexample on $\mathbb{R}$.

## References

* A. Anghelina and R. Miculescu, *Chaos, Solitons & Fractals* **173** (2023), 113674,
  Theorem 3.1 and Remark 3.2.
* J. E. Hutchinson, *Fractals and Self Similarity*, Indiana University Mathematics Journal
  **30** (1981), no. 5, 713–747, Section 3, doi:10.1512/iumj.1981.30.30055.
* M. F. Barnsley, *Fractals Everywhere*, 2nd ed., Academic Press, 1993, Chapters III–IV,
  ISBN 978-0-12-079061-6.
* Bogdan Anghelina, Radu Miculescu, María Antonia Navascués, *On the range of fractal
  interpolation functions*, arXiv:2311.09515 (2023) (source licensed under CC BY 4.0).

## Tags

iterated function system, attractor, localization, closed ball, Hausdorff distance
-/

public section

namespace Dynamics

section LocalizationDefinitions

open Set Metric
open scoped NNReal

variable {X : Type*} [PseudoMetricSpace X] {m : ℕ}

/-- Maximum pairwise distance $M := \max_{i, j \in \mathrm{Fin}\,(m + 2)} d(\gamma_i, \gamma_j)$
among the branch fixed points $\gamma : \mathrm{Fin}\,(m + 2) \to X$. -/
@[expose]
noncomputable def fixedPointMaxDist (γ : Fin (m + 2) → X) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : Fin (m + 2) × Fin (m + 2) ↦ dist (γ p.1) (γ p.2)

/-- Definitional equality for `Dynamics.fixedPointMaxDist`. -/
lemma fixedPointMaxDist_def (γ : Fin (m + 2) → X) :
    fixedPointMaxDist γ =
      Finset.univ.sup' Finset.univ_nonempty
        fun p : Fin (m + 2) × Fin (m + 2) ↦ dist (γ p.1) (γ p.2) :=
  rfl

/-- Every pairwise distance $d(\gamma_i, \gamma_j)$ is bounded above by
`Dynamics.fixedPointMaxDist γ`. -/
lemma dist_le_fixedPointMaxDist (γ : Fin (m + 2) → X) (i j : Fin (m + 2)) :
    dist (γ i) (γ j) ≤ fixedPointMaxDist γ :=
  Finset.le_sup' (fun p : Fin (m + 2) × Fin (m + 2) ↦ dist (γ p.1) (γ p.2))
    (Finset.mem_univ (i, j))

/-- Nonnegativity of `Dynamics.fixedPointMaxDist γ`. -/
lemma fixedPointMaxDist_nonneg (γ : Fin (m + 2) → X) : 0 ≤ fixedPointMaxDist γ :=
  dist_nonneg.trans (dist_le_fixedPointMaxDist γ 0 0)

/-- Localization ball radius $r_i$ for the $i$-th branch ($i \in \mathrm{Fin}\,(m + 2)$) with
sorted Lipschitz bounds $s_0 \le \dots \le s_{m+1} < 1$ and fixed-point diameter $M$:
$r_i = M s_i \frac{1 + s_{m+1}}{1 - s_m s_{m+1}}$ for $i < m + 1$, and
$r_{m+1} = M s_{m+1} \frac{1 + s_m}{1 - s_m s_{m+1}}$. -/
@[expose]
noncomputable def localizationBallRadius (s : Fin (m + 2) → ℝ) (M : ℝ) (i : Fin (m + 2)) : ℝ :=
  if i = Fin.last (m + 1) then
    M * s (Fin.last (m + 1)) * (1 + s (Fin.last m).castSucc) /
      (1 - s (Fin.last m).castSucc * s (Fin.last (m + 1)))
  else
    M * s i * (1 + s (Fin.last (m + 1))) /
      (1 - s (Fin.last m).castSucc * s (Fin.last (m + 1)))

/-- Definitional equality for `Dynamics.localizationBallRadius`. -/
lemma localizationBallRadius_def (s : Fin (m + 2) → ℝ) (M : ℝ) (i : Fin (m + 2)) :
    localizationBallRadius s M i =
      if i = Fin.last (m + 1) then
        M * s (Fin.last (m + 1)) * (1 + s (Fin.last m).castSucc) /
          (1 - s (Fin.last m).castSucc * s (Fin.last (m + 1)))
      else
        M * s i * (1 + s (Fin.last (m + 1))) /
          (1 - s (Fin.last m).castSucc * s (Fin.last (m + 1))) :=
  rfl

/-- Evaluation of `Dynamics.localizationBallRadius` at the top index `Fin.last (m + 1)`. -/
@[simp, grind =]
lemma localizationBallRadius_last (s : Fin (m + 2) → ℝ) (M : ℝ) :
    localizationBallRadius s M (Fin.last (m + 1)) =
      M * s (Fin.last (m + 1)) * (1 + s (Fin.last m).castSucc) /
        (1 - s (Fin.last m).castSucc * s (Fin.last (m + 1))) := by
  simp only [localizationBallRadius_def, ↓reduceIte]

/-- Evaluation of `Dynamics.localizationBallRadius` at an index `i.castSucc` ($i < m + 1$). -/
@[simp, grind =]
lemma localizationBallRadius_castSucc (s : Fin (m + 2) → ℝ) (M : ℝ) (i : Fin (m + 1)) :
    localizationBallRadius s M i.castSucc =
      M * s i.castSucc * (1 + s (Fin.last (m + 1))) /
        (1 - s (Fin.last m).castSucc * s (Fin.last (m + 1))) := by
  have hne : i.castSucc ≠ Fin.last (m + 1) := (Fin.castSucc_lt_last i).ne
  simp only [localizationBallRadius_def, hne, ↓reduceIte]

private lemma localization_denom_pos {s : Fin (m + 2) → ℝ} (hs_nonneg : ∀ i, 0 ≤ s i)
    (hs_lt : ∀ i, s i < 1) :
    0 < 1 - s (Fin.last m).castSucc * s (Fin.last (m + 1)) := by
  have h1 : s (Fin.last m).castSucc * s (Fin.last (m + 1)) < 1 * 1 :=
    mul_lt_mul'' (hs_lt _) (hs_lt _) (hs_nonneg _) (hs_nonneg _)
  linarith

/-- Nonnegativity of `Dynamics.localizationBallRadius` when $M \ge 0$ and $0 \le s_i < 1$. -/
lemma localizationBallRadius_nonneg {s : Fin (m + 2) → ℝ} (hs_nonneg : ∀ i, 0 ≤ s i)
    (hs_lt : ∀ i, s i < 1) {M : ℝ} (hM : 0 ≤ M) (i : Fin (m + 2)) :
    0 ≤ localizationBallRadius s M i := by
  have hden : 0 < 1 - s (Fin.last m).castSucc * s (Fin.last (m + 1)) :=
    localization_denom_pos hs_nonneg hs_lt
  rw [localizationBallRadius_def]
  split_ifs
  · exact div_nonneg
      (mul_nonneg (mul_nonneg hM (hs_nonneg _)) (by linarith [hs_nonneg (Fin.last m).castSucc]))
      hden.le
  · exact div_nonneg
      (mul_nonneg (mul_nonneg hM (hs_nonneg i)) (by linarith [hs_nonneg (Fin.last (m + 1))]))
      hden.le

/-- Every localization ball radius is bounded above by the top uniform radius
$M s_{m+1} \frac{1 + s_m}{1 - s_m s_{m+1}}$ when $M \ge 0$ and
$0 \le s_0 \le \dots \le s_{m+1} < 1$. -/
lemma localizationBallRadius_le_uniform {s : Fin (m + 2) → ℝ} (hs_nonneg : ∀ i, 0 ≤ s i)
    (hs_lt : ∀ i, s i < 1) (hs_mono : Monotone s) {M : ℝ} (hM : 0 ≤ M) (i : Fin (m + 2)) :
    localizationBallRadius s M i ≤
      M * s (Fin.last (m + 1)) * (1 + s (Fin.last m).castSucc) /
        (1 - s (Fin.last m).castSucc * s (Fin.last (m + 1))) := by
  have hden : 0 < 1 - s (Fin.last m).castSucc * s (Fin.last (m + 1)) :=
    localization_denom_pos hs_nonneg hs_lt
  rw [localizationBallRadius_def]
  split_ifs with hi
  · exact le_rfl
  · refine div_le_div_of_nonneg_right ?_ hden.le
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
    have hj_le : s j.castSucc ≤ s (Fin.last m).castSucc :=
      hs_mono (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j))
    have hsm_le : s (Fin.last m).castSucc ≤ s (Fin.last (m + 1)) :=
      hs_mono (Fin.le_last _)
    have h1 : s j.castSucc * (1 + s (Fin.last (m + 1))) ≤
        s (Fin.last (m + 1)) * (1 + s (Fin.last m).castSucc) := by
      nlinarith [hs_nonneg j.castSucc, hs_nonneg (Fin.last m).castSucc]
    calc M * s j.castSucc * (1 + s (Fin.last (m + 1)))
        = M * (s j.castSucc * (1 + s (Fin.last (m + 1)))) := by ring
      _ ≤ M * (s (Fin.last (m + 1)) * (1 + s (Fin.last m).castSucc)) :=
          mul_le_mul_of_nonneg_left h1 hM
      _ = M * s (Fin.last (m + 1)) * (1 + s (Fin.last m).castSucc) := by ring

/-- Closed-ball localization covering
$\bigcup_{i \in \mathrm{Fin}\,(m + 2)} B[\gamma_i, r_i]$ of a finite hyperbolic IFS with fixed
points $\gamma$ and sorted Lipschitz bounds $s$. -/
@[expose]
noncomputable def localizationCovering (γ : Fin (m + 2) → X) (s : Fin (m + 2) → ℝ) : Set X :=
  ⋃ i : Fin (m + 2), closedBall (γ i) (localizationBallRadius s (fixedPointMaxDist γ) i)

/-- Definitional equality for `Dynamics.localizationCovering`. -/
lemma localizationCovering_def (γ : Fin (m + 2) → X) (s : Fin (m + 2) → ℝ) :
    localizationCovering γ s =
      ⋃ i : Fin (m + 2), closedBall (γ i) (localizationBallRadius s (fixedPointMaxDist γ) i) :=
  rfl

/-- Membership characterization for `Dynamics.localizationCovering`. -/
lemma mem_localizationCovering_iff {γ : Fin (m + 2) → X} {s : Fin (m + 2) → ℝ} {x : X} :
    x ∈ localizationCovering γ s ↔
      ∃ i : Fin (m + 2), dist x (γ i) ≤ localizationBallRadius s (fixedPointMaxDist γ) i := by
  simp only [localizationCovering_def, mem_iUnion, mem_closedBall]

/-- Each branch closed ball $B[\gamma_i, r_i]$ is contained in
`Dynamics.localizationCovering γ s`. -/
lemma closedBall_subset_localizationCovering (γ : Fin (m + 2) → X) (s : Fin (m + 2) → ℝ)
    (i : Fin (m + 2)) :
    closedBall (γ i) (localizationBallRadius s (fixedPointMaxDist γ) i) ⊆
      localizationCovering γ s :=
  subset_iUnion (fun j ↦ closedBall (γ j) (localizationBallRadius s (fixedPointMaxDist γ) j)) i

/-- `Dynamics.localizationCovering γ s` is closed in $X$. -/
theorem isClosed_localizationCovering (γ : Fin (m + 2) → X) (s : Fin (m + 2) → ℝ) :
    IsClosed (localizationCovering γ s) :=
  isClosed_iUnion_of_finite fun _ ↦ isClosed_closedBall

/-- `Dynamics.localizationCovering γ s` is nonempty when $0 \le s_i < 1$. -/
theorem nonempty_localizationCovering (γ : Fin (m + 2) → X) {s : Fin (m + 2) → ℝ}
    (hs_nonneg : ∀ i, 0 ≤ s i) (hs_lt : ∀ i, s i < 1) :
    (localizationCovering γ s).Nonempty :=
  ⟨γ 0, closedBall_subset_localizationCovering γ s 0
    (mem_closedBall_self (localizationBallRadius_nonneg hs_nonneg hs_lt
      (fixedPointMaxDist_nonneg γ) 0))⟩

end LocalizationDefinitions

section AttractorLocalizationTheorem

open Set Metric
open scoped NNReal

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] {m : ℕ}

private lemma localization_step_bound {s : Fin (m + 2) → ℝ} (hs_nonneg : ∀ i, 0 ≤ s i)
    (hs_lt : ∀ i, s i < 1) (hs_mono : Monotone s) {M : ℝ} (hM : 0 ≤ M)
    {i j : Fin (m + 2)} (hij : ¬(i = Fin.last (m + 1) ∧ j = Fin.last (m + 1))) :
    s i * (localizationBallRadius s M j + M) ≤ localizationBallRadius s M i := by
  have hden : 0 < 1 - s (Fin.last m).castSucc * s (Fin.last (m + 1)) :=
    localization_denom_pos hs_nonneg hs_lt
  set sLast := s (Fin.last (m + 1))
  set sPrev := s (Fin.last m).castSucc
  have hprev_le_last : sPrev ≤ sLast := hs_mono (Fin.le_last _)
  have hrad_add_M : localizationBallRadius s M j + M ≤
      if j = Fin.last (m + 1) then
        M * (1 + sLast) / (1 - sPrev * sLast)
      else
        M * (1 + sPrev) / (1 - sPrev * sLast) := by
    rw [localizationBallRadius_def]
    split_ifs with hj
    · have hId : M * sLast * (1 + sPrev) / (1 - sPrev * sLast) + M =
          M * (1 + sLast) / (1 - sPrev * sLast) := by
        rw [div_add' _ _ _ hden.ne']
        congr 1
        ring
      exact hId.le
    · obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
      have hk_le : s k.castSucc ≤ sPrev :=
        hs_mono (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last k))
      have hnum : M * s k.castSucc * (1 + sLast) ≤ M * sPrev * (1 + sLast) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_le hM)
          (by linarith [hs_nonneg (Fin.last (m + 1))])
      have hdiv_le : M * s k.castSucc * (1 + sLast) / (1 - sPrev * sLast) ≤
          M * sPrev * (1 + sLast) / (1 - sPrev * sLast) :=
        div_le_div_of_nonneg_right hnum hden.le
      calc M * s k.castSucc * (1 + sLast) / (1 - sPrev * sLast) + M
          ≤ M * sPrev * (1 + sLast) / (1 - sPrev * sLast) + M := by linarith
        _ = M * (1 + sPrev) / (1 - sPrev * sLast) := by
            rw [div_add' _ _ _ hden.ne']
            congr 1
            ring
  have hbound_le : (if j = Fin.last (m + 1) then
        M * (1 + sLast) / (1 - sPrev * sLast)
      else
        M * (1 + sPrev) / (1 - sPrev * sLast)) ≤
      if i = Fin.last (m + 1) then
        M * (1 + sPrev) / (1 - sPrev * sLast)
      else
        M * (1 + sLast) / (1 - sPrev * sLast) := by
    split_ifs with hj hi hi
    · exact False.elim (hij ⟨hi, hj⟩)
    · exact le_rfl
    · exact le_rfl
    · refine div_le_div_of_nonneg_right ?_ hden.le
      nlinarith
  have hmul : s i * (localizationBallRadius s M j + M) ≤
      s i * (if i = Fin.last (m + 1) then
        M * (1 + sPrev) / (1 - sPrev * sLast)
      else
        M * (1 + sLast) / (1 - sPrev * sLast)) :=
    mul_le_mul_of_nonneg_left (hrad_add_M.trans hbound_le) (hs_nonneg i)
  refine hmul.trans_eq ?_
  rw [localizationBallRadius_def]
  dsimp only [sLast, sPrev]
  split_ifs with hi
  · rw [hi]; ring
  · ring

/-- **Closed-ball localization of Hutchinson–Barnsley attractors** (Anghelina & Miculescu,
*Chaos, Solitons & Fractals* 173 (2023), Theorem 3.1): for a finite hyperbolic IFS
$w : \mathrm{Fin}\,(m + 2) \to X \to X$ on a nonempty complete metric space $X$ with branch fixed
points $\gamma_i$ and sorted contraction bounds $0 \le s_0 \le \dots \le s_{m+1} < 1$, the
attractor `hw.attractor` is contained in `Dynamics.localizationCovering γ s`. -/
theorem attractor_subset_localizationCovering {w : Fin (m + 2) → X → X}
    (hw : IsHyperbolicIFS w) {γ : Fin (m + 2) → X} (hfix : ∀ i, w i (γ i) = γ i)
    {s : Fin (m + 2) → ℝ} (hs_nonneg : ∀ i, 0 ≤ s i) (hs_lt : ∀ i, s i < 1)
    (hs_mono : Monotone s) (hlip : ∀ i x y, dist (w i x) (w i y) ≤ s i * dist x y) :
    (hw.attractor : Set X) ⊆ localizationCovering γ s := by
  refine attractor_subset_of_mapsTo hw (isClosed_localizationCovering γ s)
    (nonempty_localizationCovering γ hs_nonneg hs_lt) fun i x hx ↦ ?_
  rw [mem_localizationCovering_iff] at hx ⊢
  obtain ⟨j, hxj⟩ := hx
  refine ⟨i, ?_⟩
  by_cases hij : i = Fin.last (m + 1) ∧ j = Fin.last (m + 1)
  · rcases hij with ⟨rfl, rfl⟩
    calc dist (w (Fin.last (m + 1)) x) (γ (Fin.last (m + 1)))
        = dist (w (Fin.last (m + 1)) x) (w (Fin.last (m + 1)) (γ (Fin.last (m + 1)))) := by
          rw [hfix]
      _ ≤ s (Fin.last (m + 1)) * dist x (γ (Fin.last (m + 1))) := hlip _ _ _
      _ ≤ 1 * localizationBallRadius s (fixedPointMaxDist γ) (Fin.last (m + 1)) :=
          mul_le_mul (hs_lt _).le hxj dist_nonneg zero_le_one
      _ = localizationBallRadius s (fixedPointMaxDist γ) (Fin.last (m + 1)) := one_mul _
  · have hstep : dist (w i x) (γ i) ≤ s i * (dist x (γ j) + dist (γ j) (γ i)) := by
      calc dist (w i x) (γ i)
          = dist (w i x) (w i (γ i)) := by rw [hfix i]
        _ ≤ s i * dist x (γ i) := hlip i x (γ i)
        _ ≤ s i * (dist x (γ j) + dist (γ j) (γ i)) :=
            mul_le_mul_of_nonneg_left (dist_triangle x (γ j) (γ i)) (hs_nonneg i)
    have hsum : dist x (γ j) + dist (γ j) (γ i) ≤
        localizationBallRadius s (fixedPointMaxDist γ) j + fixedPointMaxDist γ :=
      add_le_add hxj (dist_le_fixedPointMaxDist γ j i)
    exact hstep.trans <|
      (mul_le_mul_of_nonneg_left hsum (hs_nonneg i)).trans
        (localization_step_bound hs_nonneg hs_lt hs_mono (fixedPointMaxDist_nonneg γ) hij)

/-- Permutation-reordered closed-ball localization of Hutchinson–Barnsley attractors: given any
sorting equivalence $\sigma : \mathrm{Fin}\,(m + 2) \simeq \mathrm{Fin}\,(m + 2)$ ordering
$s_{\sigma(0)} \le \dots \le s_{\sigma(m+1)}$, the attractor `hw.attractor` is contained in
`Dynamics.localizationCovering (γ ∘ σ) (s ∘ σ)`. -/
theorem attractor_subset_localizationCovering_perm {w : Fin (m + 2) → X → X}
    (hw : IsHyperbolicIFS w) {γ : Fin (m + 2) → X} (hfix : ∀ i, w i (γ i) = γ i)
    {s : Fin (m + 2) → ℝ} (hs_nonneg : ∀ i, 0 ≤ s i) (hs_lt : ∀ i, s i < 1)
    (hlip : ∀ i x y, dist (w i x) (w i y) ≤ s i * dist x y)
    (σ : Fin (m + 2) ≃ Fin (m + 2)) (hσ_mono : Monotone (s ∘ σ)) :
    (hw.attractor : Set X) ⊆ localizationCovering (γ ∘ σ) (s ∘ σ) := by
  have hw_perm : IsHyperbolicIFS (w ∘ σ) := by
    obtain ⟨r, hr⟩ := hw
    exact ⟨r, hr.lt_one, fun i ↦ hr.lipschitzWith (σ i)⟩
  have hattr : (hw_perm.attractor : Set X) = (hw.attractor : Set X) := by
    refine congr_arg SetLike.coe (eq_attractor_of_iUnion_image_eq hw ?_)
    have hperm_union : (⋃ i : Fin (m + 2), (w ∘ σ) i '' (hw_perm.attractor : Set X)) =
        (⋃ j : Fin (m + 2), w j '' (hw_perm.attractor : Set X)) := by
      ext z
      simp only [mem_iUnion, Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by simpa using hj⟩⟩
    exact hperm_union.symm.trans (iUnion_image_attractor hw_perm)
  rw [← hattr]
  exact attractor_subset_localizationCovering hw_perm (fun i ↦ hfix (σ i))
    (fun i ↦ hs_nonneg (σ i)) (fun i ↦ hs_lt (σ i)) hσ_mono
    (fun i x y ↦ hlip (σ i) x y)

/-- Uniform-radius closed-ball localization corollary: every point of `hw.attractor` lies within
distance $M s_{m+1} \frac{1 + s_m}{1 - s_m s_{m+1}}$ of at least one branch fixed point
$\gamma_i$. -/
theorem attractor_subset_iUnion_closedBall_uniform {w : Fin (m + 2) → X → X}
    (hw : IsHyperbolicIFS w) {γ : Fin (m + 2) → X} (hfix : ∀ i, w i (γ i) = γ i)
    {s : Fin (m + 2) → ℝ} (hs_nonneg : ∀ i, 0 ≤ s i) (hs_lt : ∀ i, s i < 1)
    (hs_mono : Monotone s) (hlip : ∀ i x y, dist (w i x) (w i y) ≤ s i * dist x y) :
    (hw.attractor : Set X) ⊆
      ⋃ i : Fin (m + 2),
        closedBall (γ i)
          (fixedPointMaxDist γ * s (Fin.last (m + 1)) * (1 + s (Fin.last m).castSucc) /
            (1 - s (Fin.last m).castSucc * s (Fin.last (m + 1)))) := by
  refine (attractor_subset_localizationCovering hw hfix hs_nonneg hs_lt hs_mono hlip).trans ?_
  refine iUnion_mono fun i ↦ closedBall_subset_closedBall ?_
  exact localizationBallRadius_le_uniform hs_nonneg hs_lt hs_mono (fixedPointMaxDist_nonneg γ) i

end AttractorLocalizationTheorem

section HausdorffConvergence

open Set Filter Metric
open scoped NNReal Topology

variable {X : Type*} [MetricSpace X]

/-- Hausdorff distance bound between a localization covering `Dynamics.localizationCovering γ s`
whose branch fixed points lie in a set $A \subseteq \mathcal{C}$ and the set $A$ itself:
$d_{\mathrm{H}}(\mathcal{C}, A) \le M s_{m+1} \frac{1 + s_m}{1 - s_m s_{m+1}}$. -/
theorem hausdorffDist_localizationCovering_le {m : ℕ} {A : Set X} {γ : Fin (m + 2) → X}
    (hγA : ∀ i, γ i ∈ A) {s : Fin (m + 2) → ℝ} (hs_nonneg : ∀ i, 0 ≤ s i)
    (hs_lt : ∀ i, s i < 1) (hs_mono : Monotone s) (hA_sub : A ⊆ localizationCovering γ s) :
    hausdorffDist (localizationCovering γ s) A ≤
      fixedPointMaxDist γ * s (Fin.last (m + 1)) * (1 + s (Fin.last m).castSucc) /
        (1 - s (Fin.last m).castSucc * s (Fin.last (m + 1))) := by
  set R := fixedPointMaxDist γ * s (Fin.last (m + 1)) * (1 + s (Fin.last m).castSucc) /
    (1 - s (Fin.last m).castSucc * s (Fin.last (m + 1)))
  have hR_nonneg : 0 ≤ R :=
    (localizationBallRadius_nonneg hs_nonneg hs_lt (fixedPointMaxDist_nonneg γ)
      (Fin.last (m + 1))).trans_eq (localizationBallRadius_last s (fixedPointMaxDist γ))
  have hed : hausdorffEDist (localizationCovering γ s) A ≤ ENNReal.ofReal R := by
    refine hausdorffEDist_le_of_mem_edist ?_ ?_
    · intro x hx
      rw [mem_localizationCovering_iff] at hx
      obtain ⟨i, hxi⟩ := hx
      refine ⟨γ i, hγA i, ?_⟩
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal
        (hxi.trans (localizationBallRadius_le_uniform hs_nonneg hs_lt hs_mono
          (fixedPointMaxDist_nonneg γ) i))
    · intro x hx
      exact ⟨x, hA_sub hx, by simp⟩
  rw [hausdorffDist]
  exact ENNReal.toReal_le_of_le_ofReal hR_nonneg hed

/-- **Hausdorff convergence of shrinking localization coverings**: given a bounded set $A$ and
sequences of center tuples $\gamma^{(k)} : \mathrm{Fin}\,(N_k + 2) \to X$ in $A$ and monotone
contraction parameters $0 \le s^{(k)}_0 \le \dots \le s^{(k)}_{N_k+1} \le r_k < 1$ with
$r_k \to 0$ such that $A \subseteq \mathcal{C}_k$ for each $k$, the localization coverings
$\mathcal{C}_k = \mathrm{localizationCovering}\,\gamma^{(k)}\,s^{(k)}$ converge to $A$ in
Hausdorff distance. -/
theorem tendsto_hausdorffDist_localizationCovering_attractor {N : ℕ → ℕ} {A : Set X}
    (hA_bdd : Bornology.IsBounded A) {γ : ∀ k, Fin (N k + 2) → X}
    (hγA : ∀ k i, γ k i ∈ A) {s : ∀ k, Fin (N k + 2) → ℝ}
    (hs_nonneg : ∀ k i, 0 ≤ s k i) (hs_mono : ∀ k, Monotone (s k))
    (hA_sub : ∀ k, A ⊆ localizationCovering (γ k) (s k)) {r : ℕ → ℝ}
    (hr_nonneg : ∀ k, 0 ≤ r k) (hr_lt : ∀ k, r k < 1)
    (hs_le_r : ∀ k i, s k i ≤ r k) (hr_tendsto : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun k ↦ hausdorffDist (localizationCovering (γ k) (s k)) A) atTop (𝓝 0) := by
  have hs_lt : ∀ k i, s k i < 1 := fun k i ↦ (hs_le_r k i).trans_lt (hr_lt k)
  have hM_le_diam : ∀ k, fixedPointMaxDist (γ k) ≤ diam A := by
    intro k
    rw [fixedPointMaxDist_def, Finset.sup'_le_iff]
    rintro ⟨i, j⟩ _
    exact dist_le_diam_of_mem hA_bdd (hγA k i) (hγA k j)
  have hbound : ∀ k,
      hausdorffDist (localizationCovering (γ k) (s k)) A ≤
        diam A * (2 * r k / (1 - r k)) := by
    intro k
    have h1 := hausdorffDist_localizationCovering_le (hγA k) (hs_nonneg k) (hs_lt k)
      (hs_mono k) (hA_sub k)
    set sLast := s k (Fin.last (N k + 1))
    set sPrev := s k (Fin.last (N k)).castSucc
    have hsLast_le : sLast ≤ r k := hs_le_r k _
    have hsPrev_le : sPrev ≤ r k := hs_le_r k _
    have hden_r : 0 < 1 - r k := sub_pos.mpr (hr_lt k)
    have hden_s : 0 < 1 - sPrev * sLast :=
      localization_denom_pos (hs_nonneg k) (hs_lt k)
    have hden_le : 1 - r k ≤ 1 - sPrev * sLast := by
      have : sPrev * sLast ≤ r k * 1 :=
        mul_le_mul hsPrev_le ((hs_lt k _).le) (hs_nonneg k _) (hr_nonneg k)
      linarith
    have hfrac : sLast * (1 + sPrev) / (1 - sPrev * sLast) ≤ 2 * r k / (1 - r k) := by
      have hnum : sLast * (1 + sPrev) ≤ 2 * r k := by
        nlinarith [hs_nonneg k (Fin.last (N k + 1)), hs_nonneg k (Fin.last (N k)).castSucc,
          hr_lt k]
      calc sLast * (1 + sPrev) / (1 - sPrev * sLast)
          ≤ (2 * r k) / (1 - sPrev * sLast) := div_le_div_of_nonneg_right hnum hden_s.le
        _ ≤ (2 * r k) / (1 - r k) :=
            div_le_div_of_nonneg_left (by linarith [hr_nonneg k]) hden_r hden_le
    have hdiam_nonneg : 0 ≤ diam A := diam_nonneg
    have hpos_rhs : 0 ≤ sLast * (1 + sPrev) / (1 - sPrev * sLast) :=
      div_nonneg (mul_nonneg (hs_nonneg k _) (by linarith [hs_nonneg k (Fin.last (N k)).castSucc]))
        hden_s.le
    calc hausdorffDist (localizationCovering (γ k) (s k)) A
        ≤ fixedPointMaxDist (γ k) * (sLast * (1 + sPrev) / (1 - sPrev * sLast)) := by
          convert h1 using 1; ring
      _ ≤ diam A * (sLast * (1 + sPrev) / (1 - sPrev * sLast)) :=
          mul_le_mul_of_nonneg_right (hM_le_diam k) hpos_rhs
      _ ≤ diam A * (2 * r k / (1 - r k)) :=
          mul_le_mul_of_nonneg_left hfrac hdiam_nonneg
  have hlim_rhs : Tendsto (fun k ↦ diam A * (2 * r k / (1 - r k))) atTop (𝓝 0) := by
    have hnum : Tendsto (fun k ↦ 2 * r k) atTop (𝓝 (2 * 0)) := hr_tendsto.const_mul 2
    have hden : Tendsto (fun k ↦ 1 - r k) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hr_tendsto
    have hdiv : Tendsto (fun k ↦ 2 * r k / (1 - r k)) atTop (𝓝 ((2 * 0) / (1 - 0))) :=
      hnum.div hden (by norm_num)
    simpa using hdiv.const_mul (diam A)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
    (fun _ ↦ hausdorffDist_nonneg) hbound

end HausdorffConvergence

section Examples

open Set Filter Metric
open scoped NNReal Topology

/-- Explicit example on $\mathbb{R}$: for `Dynamics.halfContractionIFS` ($w_0(x) = \frac{1}{2}x$,
$w_1(x) = \frac{1}{2}x + 1$ with fixed points $0$ and $2$ and Lipschitz constants $1/2$),
`Dynamics.localizationCovering` equals $[-2, 4]$ and contains the attractor $[0, 2]$. -/
theorem localizationCovering_halfContractionIFS :
    localizationCovering (![(0 : ℝ), 2]) (![(1 / 2 : ℝ), 1 / 2]) = Icc (-2) 4 ∧
      (isHyperbolicIFS_halfContractionIFS.attractor : Set ℝ) ⊆
        localizationCovering (![(0 : ℝ), 2]) (![(1 / 2 : ℝ), 1 / 2]) := by
  have hM : fixedPointMaxDist (![(0 : ℝ), 2]) = 2 := by
    rw [fixedPointMaxDist_def]
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      rintro ⟨i, j⟩ _
      fin_cases i <;> fin_cases j <;> simp [Real.dist_eq]
    · calc (2 : ℝ) = dist ((![(0 : ℝ), 2]) 0) ((![(0 : ℝ), 2]) 1) := by norm_num [Real.dist_eq]
        _ ≤ Finset.univ.sup' Finset.univ_nonempty
              fun p : Fin 2 × Fin 2 ↦ dist ((![(0 : ℝ), 2]) p.1) ((![(0 : ℝ), 2]) p.2) :=
            Finset.le_sup'
              (fun p : Fin 2 × Fin 2 ↦ dist ((![(0 : ℝ), 2]) p.1) ((![(0 : ℝ), 2]) p.2))
              (Finset.mem_univ ((0 : Fin 2), (1 : Fin 2)))
  have hr0 : localizationBallRadius (![(1 / 2 : ℝ), 1 / 2]) 2 0 = 2 := by
    have h := localizationBallRadius_castSucc (![(1 / 2 : ℝ), 1 / 2]) 2 0
    norm_num [Fin.last] at h
    exact h
  have hr1 : localizationBallRadius (![(1 / 2 : ℝ), 1 / 2]) 2 1 = 2 := by
    have h := localizationBallRadius_last (![(1 / 2 : ℝ), 1 / 2]) 2
    norm_num [Fin.last] at h
    exact h
  have hcov : localizationCovering (![(0 : ℝ), 2]) (![(1 / 2 : ℝ), 1 / 2]) = Icc (-2) 4 := by
    ext x
    rw [mem_localizationCovering_iff, hM, Fin.exists_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      hr0, hr1, Real.dist_eq, abs_le, mem_Icc]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
    · rintro ⟨h1, h2⟩
      by_cases hx : x ≤ 1
      · left; constructor <;> linarith
      · right; constructor <;> linarith
  refine ⟨hcov, ?_⟩
  refine attractor_subset_localizationCovering isHyperbolicIFS_halfContractionIFS
    (fun i ↦ by fin_cases i <;> norm_num [halfContractionIFS_apply])
    (fun i ↦ by fin_cases i <;> norm_num)
    (fun i ↦ by fin_cases i <;> norm_num)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    (fun i x y ↦ ?_)
  rw [(isContractingSimilarity_halfContractionIFS i).dist_eq x y]
  fin_cases i <;> norm_num

/-- Counterexample on $\mathbb{R}$: shifting the centers away from the true fixed points breaks
the attractor inclusion `attractor ⊆ localizationCovering`. -/
theorem not_attractor_subset_localizationCovering_shifted :
    ¬ ((isHyperbolicIFS_halfContractionIFS.attractor : Set ℝ) ⊆
        localizationCovering (![(10 : ℝ), 10]) (![(1 / 2 : ℝ), 1 / 2])) := by
  intro hsub
  have h0_mem : (0 : ℝ) ∈ (isHyperbolicIFS_halfContractionIFS.attractor : Set ℝ) := by
    have hfix0 : halfContractionIFS 0 0 = 0 := by norm_num [halfContractionIFS_apply]
    obtain ⟨x₀, hx₀⟩ := isHyperbolicIFS_halfContractionIFS.attractor.nonempty
    have hiter : ∀ n : ℕ, (halfContractionIFS 0)^[n] x₀ ∈
        (isHyperbolicIFS_halfContractionIFS.attractor : Set ℝ) := by
      intro n
      induction n with
      | zero => exact hx₀
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact image_attractor_subset isHyperbolicIFS_halfContractionIFS 0 (mem_image_of_mem _ ih)
    have hc := (isContractingSimilarity_halfContractionIFS 0).contractingWith
    have hfp : hc.fixedPoint (halfContractionIFS 0) = 0 :=
      (hc.fixedPoint_unique hfix0).symm
    have htend : Tendsto (fun n ↦ (halfContractionIFS 0)^[n] x₀) atTop (𝓝 0) :=
      hfp ▸ hc.tendsto_iterate_fixedPoint x₀
    exact isHyperbolicIFS_halfContractionIFS.attractor.isCompact.isClosed.mem_of_tendsto htend
      (Eventually.of_forall hiter)
  have h0_cov := hsub h0_mem
  rw [mem_localizationCovering_iff] at h0_cov
  have hM : fixedPointMaxDist (![(10 : ℝ), 10]) = 0 := by
    rw [fixedPointMaxDist_def]
    refine le_antisymm ?_ (fixedPointMaxDist_nonneg _)
    rw [Finset.sup'_le_iff]
    rintro ⟨i, j⟩ _
    fin_cases i <;> fin_cases j <;> simp
  rcases h0_cov with ⟨i, hi⟩
  rw [hM] at hi
  fin_cases i
  · have hr := localizationBallRadius_castSucc (![(1 / 2 : ℝ), 1 / 2]) 0 0
    simp only [zero_mul, zero_div] at hr
    change dist (0 : ℝ) 10 ≤
      localizationBallRadius (![(1 / 2 : ℝ), 1 / 2]) 0 (Fin.castSucc 0) at hi
    rw [hr, Real.dist_eq] at hi
    norm_num at hi
  · have hr := localizationBallRadius_last (![(1 / 2 : ℝ), 1 / 2]) 0
    simp only [zero_mul, zero_div] at hr
    change dist (0 : ℝ) 10 ≤
      localizationBallRadius (![(1 / 2 : ℝ), 1 / 2]) 0 (Fin.last 1) at hi
    rw [hr, Real.dist_eq] at hi
    norm_num at hi

end Examples

end Dynamics
