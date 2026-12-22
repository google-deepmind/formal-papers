module

public import PaperLib.Topology.MetricSpace.QuasiMetric.Plasticity

/-!
# Strong Plasticity of Pseudometric and Metric Spaces

This module develops strong plasticity (`Metric.IsStronglyPlastic`) for pseudometric and metric
spaces, establishing its equivalence with every non-contractive self-map being an `Isometry`
(`Metric.isStronglyPlastic_iff_isometry`), the implication to metric plasticity
(`Metric.IsStronglyPlastic.isPlastic`), invariance under isometric equivalences
(`IsometryEquiv.isStronglyPlastic_iff`), the Naimpally--Piotrowski--Wingler (2006) forward-orbit
theorem that every non-contractive self-map of a totally bounded pseudometric space preserves all
distances (`Metric.dist_eq_of_noncontractive_of_totallyBounded`,
`Metric.isometry_of_noncontractive_of_totallyBounded`,
`Metric.IsStronglyPlastic.of_totallyBounded`), and concrete positive and negative witnesses on
subsingleton, compact, and finite spaces, closed bounded real intervals `Set.Icc a b`, and
$\mathbb{R}$.

## Main declarations

- `Metric.IsStronglyPlastic`, `Metric.isStronglyPlastic_def`, `Metric.isStronglyPlastic_iff`,
  `Metric.isStronglyPlastic_iff_isometry`: strong plasticity of pseudometric spaces and its
  characterization via `Isometry`.
- `Metric.IsStronglyPlastic.isPlastic`, `IsometryEquiv.isStronglyPlastic_iff`,
  `Metric.isStronglyPlastic_of_subsingleton`: implication to `Metric.IsPlastic`, invariance under
  `IsometryEquiv`, and subsingleton spaces.
- `Metric.dist_eq_of_noncontractive_of_totallyBounded`,
  `Metric.isometry_of_noncontractive_of_totallyBounded`,
  `Metric.IsStronglyPlastic.of_totallyBounded`, `Metric.IsStronglyPlastic.of_compactSpace`,
  `Metric.isStronglyPlastic_of_finite`: Naimpally--Piotrowski--Wingler total boundedness criterion
  and strong plasticity of compact and finite spaces.
- `Metric.isStronglyPlastic_Icc`, `Metric.not_isStronglyPlastic_real`: strong plasticity of closed
  bounded real intervals `Set.Icc a b` and failure of strong plasticity on $\mathbb{R}$.

## References

* Maksym Levchenko, Olesia Zavarzina, *On the plasticity of the unit spheres of $\ell_1$,
  $\ell_{\infty}$, $c$, and Hilbert spaces*, arXiv:2605.06622 (2026) (source licensed under CC
  BY 4.0).
-/

public section

open Metric

namespace PaperLib.Metric

/-! ### Definition and Elementary Properties of Strong Plasticity -/

section BasicProperties

/-- A pseudometric space $X$ is *strongly plastic* if every non-contractive self-map
$F : X \to X$ (meaning $\mathrm{dist}(x, y) \le \mathrm{dist}(F(x), F(y))$ for all $x, y \in X$)
preserves all distances. -/
@[expose]
def IsStronglyPlastic (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ F : X → X, (∀ x y, dist x y ≤ dist (F x) (F y)) → ∀ x y, dist (F x) (F y) = dist x y

lemma isStronglyPlastic_def (X : Type*) [PseudoMetricSpace X] :
    IsStronglyPlastic X =
      (∀ F : X → X, (∀ x y, dist x y ≤ dist (F x) (F y)) →
        ∀ x y, dist (F x) (F y) = dist x y) := rfl

@[grind =]
lemma isStronglyPlastic_iff {X : Type*} [PseudoMetricSpace X] :
    IsStronglyPlastic X ↔
      ∀ F : X → X, (∀ x y, dist x y ≤ dist (F x) (F y)) →
        ∀ x y, dist (F x) (F y) = dist x y := Iff.rfl

/-- A pseudometric space $X$ is strongly plastic if and only if every non-contractive self-map
$F : X \to X$ is an `Isometry`. -/
theorem isStronglyPlastic_iff_isometry {X : Type*} [PseudoMetricSpace X] :
    IsStronglyPlastic X ↔ ∀ F : X → X, (∀ x y, dist x y ≤ dist (F x) (F y)) → Isometry F :=
  ⟨fun h F hnc ↦ Isometry.of_dist_eq (h F hnc), fun h F hnc x y ↦ (h F hnc).dist_eq x y⟩

/-- Every strongly plastic pseudometric space is plastic. -/
theorem IsStronglyPlastic.isPlastic {X : Type*} [PseudoMetricSpace X]
    (hX : IsStronglyPlastic X) : IsPlastic X := by
  rw [isPlastic_iff]
  intro F hF hne x y
  let e : X ≃ X := Equiv.ofBijective F hF
  have hnc : ∀ u v : X, dist u v ≤ dist (e.symm u) (e.symm v) := fun u v ↦ by
    simpa only [e, Equiv.ofBijective_apply_symm_apply] using hne (e.symm u) (e.symm v)
  have heq := hX e.symm hnc (F x) (F y)
  have hx : e.symm (F x) = x := by
    simpa only [e, Equiv.ofBijective_apply] using e.symm_apply_apply x
  have hy : e.symm (F y) = y := by
    simpa only [e, Equiv.ofBijective_apply] using e.symm_apply_apply y
  rw [hx, hy] at heq
  exact heq.symm

private lemma isStronglyPlastic_of_isometryEquiv {A B : Type*} [PseudoMetricSpace A]
    [PseudoMetricSpace B] (φ : A ≃ᵢ B) (hA : IsStronglyPlastic A) : IsStronglyPlastic B := by
  intro G hnc u v
  have hF : ∀ x y, dist (φ.symm (G (φ x))) (φ.symm (G (φ y))) = dist x y :=
    hA (φ.symm ∘ G ∘ φ) fun x y ↦ by
      simpa only [Function.comp_apply, φ.symm.dist_eq, φ.dist_eq] using hnc (φ x) (φ y)
  have heq := hF (φ.symm u) (φ.symm v)
  simpa only [φ.symm.dist_eq, φ.apply_symm_apply] using heq

end BasicProperties

end PaperLib.Metric

namespace PaperLib.IsometryEquiv

/-- Strong plasticity is invariant under isometric equivalences `IsometryEquiv`. -/
theorem isStronglyPlastic_iff {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) :
    PaperLib.Metric.IsStronglyPlastic X ↔ PaperLib.Metric.IsStronglyPlastic Y :=
  ⟨PaperLib.Metric.isStronglyPlastic_of_isometryEquiv e,
    PaperLib.Metric.isStronglyPlastic_of_isometryEquiv e.symm⟩

end PaperLib.IsometryEquiv

namespace PaperLib.Metric

section BasicProperties

/-- Every subsingleton pseudometric space is strongly plastic. -/
theorem isStronglyPlastic_of_subsingleton (X : Type*) [PseudoMetricSpace X] [Subsingleton X] :
    IsStronglyPlastic X := fun _ _ x y ↦ by
  rw [Subsingleton.elim x y, dist_self, dist_self]

end BasicProperties

/-! ### Total Boundedness Criterion and Concrete Witnesses -/

section TotallyBoundedStrongPlasticity

private lemma dist_le_iterate {X : Type*} [PseudoMetricSpace X] {F : X → X}
    (hnc : ∀ x y, dist x y ≤ dist (F x) (F y)) :
    ∀ n : ℕ, ∀ x y : X, dist x y ≤ dist (F^[n] x) (F^[n] y)
  | 0, _, _ => le_rfl
  | n + 1, x, y => by
    simpa only [Function.iterate_succ_apply'] using
      (dist_le_iterate hnc n x y).trans (hnc (F^[n] x) (F^[n] y))

/-- **Naimpally--Piotrowski--Wingler (2006)**: every non-contractive self-map of a totally bounded
pseudometric space preserves all distances. -/
theorem dist_eq_of_noncontractive_of_totallyBounded {X : Type*} [PseudoMetricSpace X]
    (htb : TotallyBounded (Set.univ : Set X)) {F : X → X}
    (hnc : ∀ x y, dist x y ≤ dist (F x) (F y)) (x y : X) : dist (F x) (F y) = dist x y := by
  refine le_antisymm ?_ (hnc x y)
  by_contra! hlt
  set ε : ℝ := dist (F x) (F y) - dist x y
  have hε : 0 < ε := sub_pos.mpr hlt
  let xseq : ℕ → X := fun n ↦ F^[n] x
  let yseq : ℕ → X := fun n ↦ F^[n] y
  have hsep : ∀ m n : ℕ, m < n → ε / 2 ≤ dist (xseq m, yseq m) (xseq n, yseq n) := by
    intro m n hmn
    let d : ℕ := n - m
    have hd_eq : d = (d - 1) + 1 := by omega
    have hn_eq : n = m + d := by omega
    have hxd : xseq d = F^[d - 1] (F x) := by
      dsimp only [xseq]
      conv_lhs => rw [hd_eq, Function.iterate_succ_apply]
    have hyd : yseq d = F^[d - 1] (F y) := by
      dsimp only [yseq]
      conv_lhs => rw [hd_eq, Function.iterate_succ_apply]
    have hFd : dist (F x) (F y) ≤ dist (xseq d) (yseq d) := by
      rw [hxd, hyd]
      exact dist_le_iterate hnc (d - 1) (F x) (F y)
    have htri : dist (xseq d) (yseq d) ≤ dist x (xseq d) + dist x y + dist y (yseq d) := by
      rw [dist_comm x (xseq d)]
      exact dist_triangle4 (xseq d) x y (yseq d)
    have hxn : xseq n = F^[m] (xseq d) := by
      dsimp only [xseq]
      rw [hn_eq, Function.iterate_add_apply]
    have hyn : yseq n = F^[m] (yseq d) := by
      dsimp only [yseq]
      rw [hn_eq, Function.iterate_add_apply]
    have hdx : dist x (xseq d) ≤ dist (xseq m) (xseq n) := by
      rw [hxn]
      exact dist_le_iterate hnc m x (xseq d)
    have hdy : dist y (yseq d) ≤ dist (yseq m) (yseq n) := by
      rw [hyn]
      exact dist_le_iterate hnc m y (yseq d)
    have hsum : ε ≤ dist (xseq m) (xseq n) + dist (yseq m) (yseq n) := by linarith
    rw [Prod.dist_eq]
    linarith [hsum, le_max_left (dist (xseq m) (xseq n)) (dist (yseq m) (yseq n)),
      le_max_right (dist (xseq m) (xseq n)) (dist (yseq m) (yseq n))]
  obtain ⟨s, hsfin, hscov⟩ := Metric.totallyBounded_iff.mp htb (ε / 4) (div_pos hε (by norm_num))
  have hmem : ∀ z : X, ∃ a ∈ s, z ∈ Metric.ball a (ε / 4) := fun z ↦ by
    simpa only [Set.mem_iUnion, exists_prop] using hscov (Set.mem_univ z)
  let c : ℕ → ↥s × ↥s := fun n ↦
    (⟨Classical.choose (hmem (xseq n)), (Classical.choose_spec (hmem (xseq n))).1⟩,
     ⟨Classical.choose (hmem (yseq n)), (Classical.choose_spec (hmem (yseq n))).1⟩)
  have hcx : ∀ n : ℕ, dist (xseq n) (c n).1.val < ε / 4 := fun n ↦
    (Classical.choose_spec (hmem (xseq n))).2
  have hcy : ∀ n : ℕ, dist (yseq n) (c n).2.val < ε / 4 := fun n ↦
    (Classical.choose_spec (hmem (yseq n))).2
  have : Finite ↥s := hsfin
  obtain ⟨m, n, hne_mn, hcmn⟩ := Finite.exists_ne_map_eq_of_infinite c
  have hcm1 : (c m).1 = (c n).1 := congrArg Prod.fst hcmn
  have hcm2 : (c m).2 = (c n).2 := congrArg Prod.snd hcmn
  have hclose_x : dist (xseq m) (xseq n) < ε / 2 := by
    have h1 : dist (xseq m) (c n).1.val < ε / 4 := by rw [← hcm1]; exact hcx m
    have h2 : dist (c n).1.val (xseq n) < ε / 4 := by rw [dist_comm]; exact hcx n
    linarith [dist_triangle (xseq m) (c n).1.val (xseq n)]
  have hclose_y : dist (yseq m) (yseq n) < ε / 2 := by
    have h1 : dist (yseq m) (c n).2.val < ε / 4 := by rw [← hcm2]; exact hcy m
    have h2 : dist (c n).2.val (yseq n) < ε / 4 := by rw [dist_comm]; exact hcy n
    linarith [dist_triangle (yseq m) (c n).2.val (yseq n)]
  have hclose : dist (xseq m, yseq m) (xseq n, yseq n) < ε / 2 := by
    rw [Prod.dist_eq]
    exact max_lt hclose_x hclose_y
  rcases lt_or_gt_of_ne hne_mn with hlt_mn | hgt_mn
  · linarith [hsep m n hlt_mn]
  · rw [dist_comm] at hclose
    linarith [hsep n m hgt_mn]

/-- Every non-contractive self-map of a totally bounded pseudometric space is an `Isometry`. -/
theorem isometry_of_noncontractive_of_totallyBounded {X : Type*} [PseudoMetricSpace X]
    (htb : TotallyBounded (Set.univ : Set X)) {F : X → X}
    (hnc : ∀ x y, dist x y ≤ dist (F x) (F y)) : Isometry F :=
  Isometry.of_dist_eq (dist_eq_of_noncontractive_of_totallyBounded htb hnc)

/-- Every totally bounded pseudometric space is strongly plastic. -/
theorem IsStronglyPlastic.of_totallyBounded {X : Type*} [PseudoMetricSpace X]
    (htb : TotallyBounded (Set.univ : Set X)) : IsStronglyPlastic X :=
  fun _ hnc ↦ dist_eq_of_noncontractive_of_totallyBounded htb hnc

/-- Every compact pseudometric space is strongly plastic. -/
theorem IsStronglyPlastic.of_compactSpace (X : Type*) [PseudoMetricSpace X] [CompactSpace X] :
    IsStronglyPlastic X :=
  IsStronglyPlastic.of_totallyBounded isCompact_univ.totallyBounded

/-- Every finite pseudometric space is strongly plastic. -/
theorem isStronglyPlastic_of_finite (X : Type*) [PseudoMetricSpace X] [Finite X] :
    IsStronglyPlastic X :=
  IsStronglyPlastic.of_totallyBounded Set.finite_univ.totallyBounded

/-- Every closed bounded real interval `Set.Icc a b` is strongly plastic. -/
theorem isStronglyPlastic_Icc {a b : ℝ} : IsStronglyPlastic (Set.Icc a b) := by
  have : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact IsStronglyPlastic.of_compactSpace (Set.Icc a b)

/-- The real line $\mathbb{R}$ is not strongly plastic. -/
theorem not_isStronglyPlastic_real : ¬ IsStronglyPlastic ℝ := by
  intro h
  let F : ℝ → ℝ := fun x ↦ 2 * x
  have hnc : ∀ x y : ℝ, dist x y ≤ dist (F x) (F y) := fun x y ↦ by
    dsimp only [F]
    rw [Real.dist_eq, Real.dist_eq, show 2 * x - 2 * y = 2 * (x - y) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_nonneg (x - y)]
  have heq := h F hnc 0 1
  norm_num [F, Real.dist_eq] at heq

end TotallyBoundedStrongPlasticity

end PaperLib.Metric
