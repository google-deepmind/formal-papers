module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Tychonoff–Brouwer Fixed Point Theorem for Coordinate Boxes

This module develops closed coordinate boxes `FixedPoint.coordBox` in arbitrary real product
spaces `ι → ℝ` and proves the Tychonoff–Brouwer fixed point theorem for continuous self-maps of
compact coordinate boxes by finite-dimensional Brouwer approximation and compactness.

## Main declarations

- `FixedPoint.coordBox`, `FixedPoint.coordBox_def`, `FixedPoint.mem_coordBox_iff`,
  `FixedPoint.isClosed_coordBox`, `FixedPoint.isCompact_coordBox`, `FixedPoint.convex_coordBox`,
  `FixedPoint.coordBox_nonempty_iff`, `FixedPoint.coordBox_nonempty`: coordinate boxes in `ι → ℝ`
  and their topological, convexity, and nonemptiness API.
- `FixedPoint.exists_finset_fixedPt_coordBox`: simultaneous finite-coordinate fixed point inside a
  coordinate box via finite-dimensional Brouwer fixed point
  (`TauCeti.brouwerFixedPoint_compactConvex`).
- `FixedPoint.exists_fixedPt_coordBox`, `FixedPoint.exists_fixedPt_pi_Icc`: Tychonoff–Brouwer
  fixed point theorems for continuous self-maps of nonempty compact coordinate boxes `coordBox a b`
  and uniform cubes `[m, M]^ι`.
- `FixedPoint.exists_fixedPt_coordBox_shift_witness`,
  `FixedPoint.not_exists_fixedPt_coordBox_without_mapsTo`,
  `FixedPoint.not_exists_fixedPt_coordBox_without_continuousOn`,
  `FixedPoint.not_exists_fixedPt_pi_Ici_shift`: non-vacuity witness on `ℕ → ℝ` and sharpness
  counterexamples for self-mapping, continuity, and boundedness hypotheses.

## References

* Florent Renac, *Maximum principle preserving time implicit DGSEM for nonlinear scalar
  conservation laws*, arXiv:2406.14317 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace FixedPoint

section CoordBox

variable {ι : Type*}

/-- The closed coordinate box $\prod_{i \in \iota} [a_i, b_i]$ inside the product space
`ι → ℝ`. -/
def coordBox (a b : ι → ℝ) : Set (ι → ℝ) :=
  Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)

/-- Definitional unfolding of `FixedPoint.coordBox`. -/
theorem coordBox_def (a b : ι → ℝ) :
    coordBox a b = Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i) := by
  rfl

/-- Membership in `FixedPoint.coordBox a b` holds if and only if each coordinate $x_i$ lies in
$[a_i, b_i]$. -/
@[simp, grind =]
theorem mem_coordBox_iff {a b x : ι → ℝ} :
    x ∈ coordBox a b ↔ ∀ i, x i ∈ Set.Icc (a i) (b i) := by
  rw [coordBox_def, Set.mem_univ_pi]

/-- Coordinatewise inequality characterization of membership in `FixedPoint.coordBox a b`. -/
theorem mem_coordBox_iff_le {a b x : ι → ℝ} :
    x ∈ coordBox a b ↔ ∀ i, a i ≤ x i ∧ x i ≤ b i := by
  rw [mem_coordBox_iff]
  simp only [Set.mem_Icc]

/-- Every coordinate box `FixedPoint.coordBox a b` is closed in the product topology on
`ι → ℝ`. -/
theorem isClosed_coordBox (a b : ι → ℝ) : IsClosed (coordBox a b) := by
  rw [coordBox_def]
  exact isClosed_set_pi fun _ _ ↦ isClosed_Icc

/-- Every coordinate box `FixedPoint.coordBox a b` is compact in the product topology on `ι → ℝ`
by Tychonoff's theorem (`isCompact_univ_pi`). -/
theorem isCompact_coordBox (a b : ι → ℝ) : IsCompact (coordBox a b) := by
  rw [coordBox_def]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Every coordinate box `FixedPoint.coordBox a b` is convex in `ι → ℝ`. -/
theorem convex_coordBox (a b : ι → ℝ) : Convex ℝ (coordBox a b) := by
  rw [coordBox_def]
  exact convex_pi fun _ _ ↦ convex_Icc _ _

/-- A coordinate box `FixedPoint.coordBox a b` is nonempty if and only if $a_i \le b_i$ for every
coordinate $i \in \iota$. -/
@[simp, grind =]
theorem coordBox_nonempty_iff {a b : ι → ℝ} :
    (coordBox a b).Nonempty ↔ ∀ i, a i ≤ b i := by
  refine ⟨fun ⟨x, hx⟩ i ↦ ?_, fun hab ↦ ⟨a, mem_coordBox_iff.mpr fun i ↦ ?_⟩⟩
  · have hxi := (mem_coordBox_iff.mp hx) i
    exact hxi.1.trans hxi.2
  · exact Set.left_mem_Icc.mpr (hab i)

/-- If $a_i \le b_i$ for all $i \in \iota$, then `FixedPoint.coordBox a b` is nonempty. -/
theorem coordBox_nonempty {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i) : (coordBox a b).Nonempty :=
  coordBox_nonempty_iff.mpr hab

/-- Coordinate boxes are monotone under enlarging the coordinate bounds. -/
theorem coordBox_mono {a a' b b' : ι → ℝ} (ha : ∀ i, a' i ≤ a i) (hb : ∀ i, b i ≤ b' i) :
    coordBox a b ⊆ coordBox a' b' := by
  intro x hx
  rw [mem_coordBox_iff_le] at hx ⊢
  intro i
  exact ⟨(ha i).trans (hx i).1, (hx i).2.trans (hb i)⟩

/-- A coordinate box with constant bounds $m$ and $M$ equals the uniform product cube
`Set.pi Set.univ (fun _ ↦ Set.Icc m M)`. -/
theorem coordBox_const (m M : ℝ) :
    coordBox (fun _ : ι ↦ m) (fun _ : ι ↦ M) = Set.pi Set.univ fun _ ↦ Set.Icc m M :=
  coordBox_def _ _

end CoordBox

section FixedPointTheorems

/-- Finite-coordinate fixed point approximation on a coordinate box: for any finite set of
coordinates $S \subseteq \iota$, a continuous self-map $f$ of a nonempty coordinate box
`FixedPoint.coordBox a b` admits a point $x \in \mathrm{coordBox}\; a\; b$ satisfying
$f(x)_i = x_i$ for all $i \in S$. -/
theorem exists_finset_fixedPt_coordBox {ι : Type*} {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i)
    (S : Finset ι) {f : (ι → ℝ) → (ι → ℝ)} (hf_cont : ContinuousOn f (coordBox a b))
    (hf_maps : Set.MapsTo f (coordBox a b) (coordBox a b)) :
    ∃ x ∈ coordBox a b, ∀ i ∈ S, f x i = x i := by
  classical
  let aS : ↥S → ℝ := fun i ↦ a i.val
  let bS : ↥S → ℝ := fun i ↦ b i.val
  let BS : Set (↥S → ℝ) := coordBox aS bS
  let extS : (↥S → ℝ) → (ι → ℝ) := fun y i ↦ if h : i ∈ S then y ⟨i, h⟩ else a i
  have hext_cont : Continuous extS := by
    refine continuous_pi fun i ↦ ?_
    by_cases hi : i ∈ S
    · have hfun : (fun y : ↥S → ℝ ↦ extS y i) = fun y ↦ y ⟨i, hi⟩ :=
        funext fun y ↦ by simp [extS, hi]
      rw [hfun]
      exact continuous_apply (⟨i, hi⟩ : ↥S)
    · have hfun : (fun y : ↥S → ℝ ↦ extS y i) = fun _ ↦ a i :=
        funext fun y ↦ by simp [extS, hi]
      rw [hfun]
      exact continuous_const
  have hext_maps : Set.MapsTo extS BS (coordBox a b) := by
    intro y hy
    rw [mem_coordBox_iff] at hy ⊢
    intro i
    by_cases hi : i ∈ S
    · simpa [extS, hi] using hy ⟨i, hi⟩
    · simpa [extS, hi] using Set.left_mem_Icc.mpr (hab i)
  let TS : (↥S → ℝ) → (↥S → ℝ) := fun y i ↦ f (extS y) i.val
  have hTS_cont : ContinuousOn TS BS :=
    continuousOn_pi.mpr fun i ↦
      (continuous_apply i.val).comp_continuousOn (hf_cont.comp hext_cont.continuousOn hext_maps)
  have hTS_maps : Set.MapsTo TS BS BS := by
    intro y hy
    rw [mem_coordBox_iff]
    intro i
    have hfx : f (extS y) ∈ coordBox a b := hf_maps (hext_maps hy)
    exact (mem_coordBox_iff.mp hfx) i.val
  have hBS_comp : IsCompact BS := isCompact_coordBox aS bS
  have hBS_conv : Convex ℝ BS := convex_coordBox aS bS
  have hBS_ne : BS.Nonempty := coordBox_nonempty fun i ↦ hab i.val
  let g : C(BS, BS) := ⟨hTS_maps.restrict TS BS BS, hTS_cont.mapsToRestrict hTS_maps⟩
  obtain ⟨y, hy_fix⟩ := TauCeti.brouwerFixedPoint_compactConvex hBS_comp hBS_conv hBS_ne g
  refine ⟨extS y.val, hext_maps y.property, fun i hi ↦ ?_⟩
  have hyi := congrArg (fun z : BS ↦ z.val ⟨i, hi⟩) hy_fix
  simpa [g, TS, extS, hi] using hyi

/-- **Tychonoff–Brouwer fixed point theorem for coordinate boxes**: every continuous self-map of
a nonempty compact coordinate box `FixedPoint.coordBox a b` in `ι → ℝ` admits a fixed point
$x \in \mathrm{coordBox}\; a\; b$. -/
theorem exists_fixedPt_coordBox {ι : Type*} {a b : ι → ℝ} (hab : ∀ i, a i ≤ b i)
    {f : (ι → ℝ) → (ι → ℝ)} (hf_cont : ContinuousOn f (coordBox a b))
    (hf_maps : Set.MapsTo f (coordBox a b) (coordBox a b)) :
    ∃ x ∈ coordBox a b, Function.IsFixedPt f x := by
  let t : ι → Set (ι → ℝ) := fun i ↦ coordBox a b ∩ (fun x ↦ f x i - x i) ⁻¹' {0}
  have ht_closed : ∀ i, IsClosed (t i) := by
    intro i
    have hcont_diff : ContinuousOn (fun x ↦ f x i - x i) (coordBox a b) :=
      ((continuous_apply i).comp_continuousOn hf_cont).sub (continuous_apply i).continuousOn
    exact hcont_diff.preimage_isClosed_of_isClosed (isClosed_coordBox a b) isClosed_singleton
  have hnot_disj : ¬ Disjoint (coordBox a b) (⋂ i, t i) := by
    intro hdisj
    obtain ⟨S, hS_disj⟩ :=
      (isCompact_coordBox a b).elim_finite_subfamily_closed t ht_closed hdisj
    obtain ⟨x, hx_box, hx_fix⟩ := exists_finset_fixedPt_coordBox hab S hf_cont hf_maps
    have hx_mem : x ∈ ⋂ i ∈ S, t i := by
      refine Set.mem_iInter₂.mpr fun i hi ↦ ⟨hx_box, ?_⟩
      simp [sub_eq_zero.mpr (hx_fix i hi)]
    exact Set.disjoint_left.mp hS_disj hx_box hx_mem
  rw [Set.not_disjoint_iff] at hnot_disj
  obtain ⟨x, hx_box, hx_mem⟩ := hnot_disj
  refine ⟨x, hx_box, funext fun i ↦ ?_⟩
  have hxi := (Set.mem_iInter.mp hx_mem) i
  exact sub_eq_zero.mp (by simpa [t] using hxi.2)

/-- **Tychonoff–Brouwer fixed point theorem for uniform cubes**: every continuous self-map of
`Set.pi Set.univ (fun _ : ι ↦ Set.Icc m M)` with $m \le M$ admits a fixed point in the cube. -/
theorem exists_fixedPt_pi_Icc {ι : Type*} {m M : ℝ} (hmM : m ≤ M) {f : (ι → ℝ) → (ι → ℝ)}
    (hf_cont : ContinuousOn f (Set.pi Set.univ fun _ ↦ Set.Icc m M))
    (hf_maps : Set.MapsTo f (Set.pi Set.univ fun _ ↦ Set.Icc m M)
      (Set.pi Set.univ fun _ ↦ Set.Icc m M)) :
    ∃ x ∈ Set.pi Set.univ fun _ ↦ Set.Icc m M, Function.IsFixedPt f x := by
  rw [← coordBox_const] at hf_cont hf_maps ⊢
  exact exists_fixedPt_coordBox (fun _ ↦ hmM) hf_cont hf_maps

end FixedPointTheorems

section Witnesses

/-- Non-vacuity witness on the infinite product `ℕ → ℝ`: the inhomogeneous shift-contraction map
$f(x)_n = (x_{n+1} + 1/(n+2))/2$ maps $[0, 1]^{\mathbb{N}}$ continuously into itself and admits a
fixed point in `FixedPoint.coordBox (fun _ ↦ 0) (fun _ ↦ 1)`. -/
theorem exists_fixedPt_coordBox_shift_witness :
    ∃ x ∈ coordBox (fun _ : ℕ ↦ (0 : ℝ)) (fun _ ↦ 1),
      Function.IsFixedPt (fun (x : ℕ → ℝ) n ↦ (x (n + 1) + 1 / ((n : ℝ) + 2)) / 2) x := by
  let a : ℕ → ℝ := fun _ ↦ 0
  let b : ℕ → ℝ := fun _ ↦ 1
  let f : (ℕ → ℝ) → (ℕ → ℝ) := fun x n ↦ (x (n + 1) + 1 / ((n : ℝ) + 2)) / 2
  have hab : ∀ n : ℕ, a n ≤ b n := fun _ ↦ zero_le_one
  have hf_cont : ContinuousOn f (coordBox a b) := by
    refine Continuous.continuousOn (continuous_pi fun n ↦ ?_)
    exact (((continuous_apply (n + 1)).add continuous_const).div_const 2)
  have hf_maps : Set.MapsTo f (coordBox a b) (coordBox a b) := by
    intro x hx
    rw [mem_coordBox_iff_le] at hx ⊢
    intro n
    have hxn := hx (n + 1)
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hinv_le : 1 / ((n : ℝ) + 2) ≤ 1 := by
      rw [div_le_one hn_pos]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    dsimp only [a, b, f] at hxn ⊢
    constructor
    · have : 0 ≤ x (n + 1) + 1 / ((n : ℝ) + 2) := add_nonneg hxn.1 (by positivity)
      linarith
    · linarith [hxn.2, hinv_le]
  exact exists_fixedPt_coordBox hab hf_cont hf_maps

/-- Sharpness witness for self-mapping: translation $x \mapsto (n \mapsto x_n + 1)$ is continuous on
the nonempty compact coordinate box $[0, 1]^{\mathbb{N}}$, yet has no fixed point because it fails
to map the box into itself. -/
theorem not_exists_fixedPt_coordBox_without_mapsTo :
    ContinuousOn (fun (x : ℕ → ℝ) n ↦ x n + 1) (coordBox (fun _ ↦ 0) (fun _ ↦ 1)) ∧
      ¬ ∃ x ∈ coordBox (fun _ : ℕ ↦ (0 : ℝ)) (fun _ ↦ 1),
        Function.IsFixedPt (fun (x : ℕ → ℝ) n ↦ x n + 1) x := by
  refine ⟨Continuous.continuousOn
    (continuous_pi fun n ↦ (continuous_apply n).add continuous_const), ?_⟩
  rintro ⟨x, _, hx_fix⟩
  have h0 : x 0 + 1 = x 0 := congrFun hx_fix 0
  linarith

/-- Sharpness witness for continuity: the discontinuous threshold map sending $x$ to the constant
sequence $1$ if $x_0 < 1/2$ and $0$ otherwise maps $[0, 1]^{\mathbb{N}}$ into itself, yet has no
fixed point in the box. -/
theorem not_exists_fixedPt_coordBox_without_continuousOn :
    Set.MapsTo (fun (x : ℕ → ℝ) (_ : ℕ) ↦ if x 0 < 1 / 2 then (1 : ℝ) else 0)
        (coordBox (fun _ ↦ 0) (fun _ ↦ 1)) (coordBox (fun _ ↦ 0) (fun _ ↦ 1)) ∧
      ¬ ∃ x ∈ coordBox (fun _ : ℕ ↦ (0 : ℝ)) (fun _ ↦ 1),
        Function.IsFixedPt (fun (x : ℕ → ℝ) (_ : ℕ) ↦ if x 0 < 1 / 2 then (1 : ℝ) else 0) x := by
  classical
  refine ⟨fun x _ ↦ mem_coordBox_iff_le.mpr fun _ ↦ ?_, ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · rintro ⟨x, _, hx_fix⟩
    have h0 : (if x 0 < 1 / 2 then (1 : ℝ) else 0) = x 0 := congrFun hx_fix 0
    split_ifs at h0 with hlt
    · linarith
    · linarith

/-- Sharpness witness for compactness: on the unbounded closed convex product
$[0, \infty)^{\mathbb{N}}$, the continuous translation $x \mapsto (n \mapsto x_n + 1)$ maps the
set into itself without a fixed point. -/
theorem not_exists_fixedPt_pi_Ici_shift :
    ContinuousOn (fun (x : ℕ → ℝ) n ↦ x n + 1) (Set.pi Set.univ fun _ ↦ Set.Ici (0 : ℝ)) ∧
      Set.MapsTo (fun (x : ℕ → ℝ) n ↦ x n + 1) (Set.pi Set.univ fun _ ↦ Set.Ici (0 : ℝ))
        (Set.pi Set.univ fun _ ↦ Set.Ici (0 : ℝ)) ∧
      ¬ ∃ x ∈ Set.pi Set.univ fun _ ↦ Set.Ici (0 : ℝ),
        Function.IsFixedPt (fun (x : ℕ → ℝ) n ↦ x n + 1) x := by
  refine ⟨Continuous.continuousOn
    (continuous_pi fun n ↦ (continuous_apply n).add continuous_const),
    fun x hx i _ ↦ ?_, ?_⟩
  · have hxi : 0 ≤ x i := hx i (Set.mem_univ i)
    change 0 ≤ x i + 1
    linarith
  · rintro ⟨x, _, hx_fix⟩
    have h0 : x 0 + 1 = x 0 := congrFun hx_fix 0
    linarith

end Witnesses

end FixedPoint
