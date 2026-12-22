module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.DiscreteSubset
import TauCeti.Analysis.Analytic.IsolatedCriticalPoints

/-!
# Piecewise Strictly Monotone Functions on Compact Intervals
(`PaperLib.Topology.Path.MountainClimbing.PiecewiseMono`)

This module defines piecewise strictly monotone real functions on nondegenerate compact intervals
`[a, b]`, develops their constructor, symmetry, concatenation, and restriction API, and proves
that nonconstant real-analytic functions on preconnected neighborhoods are piecewise strictly
monotone on any compact subinterval.

## Main declarations

- `MountainClimbing.IsPiecewiseStrictMonoOn`, `MountainClimbing.isPiecewiseStrictMonoOn_def`,
  `MountainClimbing.isPiecewiseStrictMonoOn_iff`: continuous real functions on `[a, b]` (`a < b`)
  admitting a strictly increasing finite partition on each subinterval of which `f` is strictly
  monotone or strictly antitone.
- `StrictMonoOn.isPiecewiseStrictMonoOn`, `StrictAntiOn.isPiecewiseStrictMonoOn`,
  `MountainClimbing.IsPiecewiseStrictMonoOn.lt`, `MountainClimbing.IsPiecewiseStrictMonoOn.le`,
  `MountainClimbing.IsPiecewiseStrictMonoOn.continuousOn`,
  `MountainClimbing.IsPiecewiseStrictMonoOn.congr`,
  `MountainClimbing.IsPiecewiseStrictMonoOn.neg`,
  `MountainClimbing.IsPiecewiseStrictMonoOn.comp_const_sub`,
  `MountainClimbing.IsPiecewiseStrictMonoOn.comp_add_sub`,
  `MountainClimbing.IsPiecewiseStrictMonoOn.trans`,
  `MountainClimbing.IsPiecewiseStrictMonoOn.mono_Icc`.
- `AnalyticOnNhd.finite_setOf_deriv_eq_zero`,
  `MountainClimbing.isPiecewiseStrictMonoOn_of_analyticOnNhd`: finiteness of critical points on
  compact subsets for nonconstant analytic maps on preconnected domains and the resulting piecewise
  strict monotonicity of nonconstant real-analytic functions.

## References

* Julián López-Gómez, Eduardo Muñoz-Hernández, Fabio Zanolin, *Global multiplicity results in a
  Moore–Nehari type problem with a spectral parameter*, arXiv:2505.00431 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace MountainClimbing

/-- A function `f : ℝ → ℝ` is *piecewise strictly monotone* on `[a, b]` if `a < b`, `f` is
continuous on `[a, b]`, and there exists a strictly increasing finite partition
`a = t 0 < t 1 < ⋯ < t n = b` (`0 < n`) on each closed subinterval of which `f` is either strictly
monotone or strictly antitone. -/
def IsPiecewiseStrictMonoOn (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  a < b ∧ ContinuousOn f (Icc a b) ∧ ∃ n : ℕ, 0 < n ∧ ∃ t : Fin (n + 1) → ℝ,
    t 0 = a ∧ t (Fin.last n) = b ∧ StrictMono t ∧
    ∀ i : Fin n, StrictMonoOn f (Icc (t i.castSucc) (t i.succ)) ∨
      StrictAntiOn f (Icc (t i.castSucc) (t i.succ))

theorem isPiecewiseStrictMonoOn_def (f : ℝ → ℝ) (a b : ℝ) :
    IsPiecewiseStrictMonoOn f a b =
      (a < b ∧ ContinuousOn f (Icc a b) ∧ ∃ n : ℕ, 0 < n ∧ ∃ t : Fin (n + 1) → ℝ,
        t 0 = a ∧ t (Fin.last n) = b ∧ StrictMono t ∧
        ∀ i : Fin n, StrictMonoOn f (Icc (t i.castSucc) (t i.succ)) ∨
          StrictAntiOn f (Icc (t i.castSucc) (t i.succ))) :=
  rfl

@[simp, grind =]
theorem isPiecewiseStrictMonoOn_iff {f : ℝ → ℝ} {a b : ℝ} :
    IsPiecewiseStrictMonoOn f a b ↔
      a < b ∧ ContinuousOn f (Icc a b) ∧ ∃ n : ℕ, 0 < n ∧ ∃ t : Fin (n + 1) → ℝ,
        t 0 = a ∧ t (Fin.last n) = b ∧ StrictMono t ∧
        ∀ i : Fin n, StrictMonoOn f (Icc (t i.castSucc) (t i.succ)) ∨
          StrictAntiOn f (Icc (t i.castSucc) (t i.succ)) :=
  Iff.rfl

/-- Any point in `[t 0, t (Fin.last n)]` lies in some closed partition subinterval
`[t i.castSucc, t i.succ]` of a strictly increasing partition `t : Fin (n + 1) → ℝ` (`0 < n`). -/
theorem IsPiecewiseStrictMonoOn.exists_subinterval_mem_Icc {n : ℕ} (hn : 0 < n)
    {t : Fin (n + 1) → ℝ} (ht : StrictMono t) {x : ℝ} (hx0 : t 0 ≤ x)
    (hxn : x ≤ t (Fin.last n)) :
    ∃ i : Fin n, x ∈ Icc (t i.castSucc) (t i.succ) := by
  induction n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ m ih =>
    rcases m with _ | m
    · exact ⟨0, hx0, hxn⟩
    · by_cases hle : x ≤ t (Fin.last (m + 1)).castSucc
      · obtain ⟨i, hi⟩ := ih (Nat.succ_pos m)
          (ht.comp fun j k hjk ↦ Fin.castSucc_lt_castSucc_iff.mpr hjk) hx0 hle
        exact ⟨i.castSucc, hi.1, by simpa [Fin.castSucc_succ] using hi.2⟩
      · push Not at hle
        exact ⟨Fin.last (m + 1), hle.le, hxn⟩

/-- Any subinterval `[x, y] ⊆ [a, b]` (`x < y`) whose open interior `(x, y)` contains no partition
nodes of `t` is contained in a single partition subinterval `[t i.castSucc, t i.succ]`. -/
theorem IsPiecewiseStrictMonoOn.Icc_subset_piece_of_no_interior {a b : ℝ} {n : ℕ} (hn : 0 < n)
    {t : Fin (n + 1) → ℝ} (ht0 : t 0 = a) (htn : t (Fin.last n) = b) (ht : StrictMono t)
    {x y : ℝ} (hax : a ≤ x) (hxy : x < y) (hyb : y ≤ b)
    (hno : ∀ j : Fin (n + 1), t j ∉ Ioo x y) :
    ∃ i : Fin n, Icc x y ⊆ Icc (t i.castSucc) (t i.succ) := by
  have hm0 : t 0 ≤ (x + y) / 2 := by linarith [ht0]
  have hmn : (x + y) / 2 ≤ t (Fin.last n) := by linarith [htn]
  obtain ⟨i, hi1, hi2⟩ :=
    IsPiecewiseStrictMonoOn.exists_subinterval_mem_Icc hn ht hm0 hmn
  refine ⟨i, Icc_subset_Icc ?_ ?_⟩
  · by_contra hlt
    push Not at hlt
    exact hno i.castSucc ⟨hlt, by linarith⟩
  · by_contra hlt
    push Not at hlt
    exact hno i.succ ⟨by linarith, hlt⟩

private lemma isPiecewiseStrictMonoOn_of_finset {f : ℝ → ℝ} {c d : ℝ} (hcd : c < d)
    (hcont : ContinuousOn f (Icc c d)) (P : Finset ℝ) (hc : c ∈ P) (hd : d ∈ P)
    (hPsub : (P : Set ℝ) ⊆ Icc c d)
    (hpiece : ∀ x ∈ P, ∀ y ∈ P, x < y → (∀ z ∈ P, z ∉ Ioo x y) →
      StrictMonoOn f (Icc x y) ∨ StrictAntiOn f (Icc x y)) :
    IsPiecewiseStrictMonoOn f c d := by
  have hcard : 2 ≤ P.card := by
    have hpair : ({c, d} : Finset ℝ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hc
      · exact Finset.mem_singleton.mp hx ▸ hd
    have htwo : ({c, d} : Finset ℝ).card = 2 := Finset.card_pair hcd.ne
    exact htwo ▸ Finset.card_le_card hpair
  set n := P.card - 1
  have hn_pos : 0 < n := by omega
  have hcard_eq : P.card = n + 1 := by omega
  let e := P.orderEmbOfFin hcard_eq
  have hne : P.Nonempty := ⟨c, hc⟩
  have he0 : e 0 = c := by
    have h0 : e ⟨0, Nat.succ_pos n⟩ = P.min' hne :=
      Finset.orderEmbOfFin_zero hcard_eq (Nat.succ_pos n)
    refine h0.trans (le_antisymm (Finset.min'_le P c hc) ?_)
    exact Finset.le_min' P hne c fun x hx ↦ (hPsub hx).1
  have helast : e (Fin.last n) = d := by
    have hlast := Finset.orderEmbOfFin_last hcard_eq (Nat.succ_pos n)
    have hidx : (⟨n + 1 - 1, Nat.sub_lt (Nat.succ_pos n) (Nat.succ_pos 0)⟩ : Fin (n + 1)) =
        Fin.last n := by ext; simp
    rw [hidx] at hlast
    refine hlast.trans (le_antisymm ?_ (Finset.le_max' P d hd))
    exact Finset.max'_le P hne d fun x hx ↦ (hPsub hx).2
  refine ⟨hcd, hcont, n, hn_pos, e, he0, helast, e.strictMono, fun i ↦ ?_⟩
  refine hpiece (e i.castSucc) (Finset.orderEmbOfFin_mem P hcard_eq i.castSucc)
    (e i.succ) (Finset.orderEmbOfFin_mem P hcard_eq i.succ)
    (e.strictMono (Fin.castSucc_lt_succ)) fun z hz hmem ↦ ?_
  have hrange : z ∈ Set.range e := by
    rw [Finset.range_orderEmbOfFin P hcard_eq]
    exact hz
  rcases hrange with ⟨j, rfl⟩
  have hj1 : (i.castSucc : ℕ) < (j : ℕ) := e.strictMono.lt_iff_lt.mp hmem.1
  have hj2 : (j : ℕ) < (i.succ : ℕ) := e.strictMono.lt_iff_lt.mp hmem.2
  change (i : ℕ) < (j : ℕ) at hj1
  change (j : ℕ) < (i : ℕ) + 1 at hj2
  omega

end MountainClimbing

/-- A continuous strictly monotone function on `[a, b]` (`a < b`) is piecewise strictly monotone on
`[a, b]`. -/
theorem StrictMonoOn.isPiecewiseStrictMonoOn {f : ℝ → ℝ} {a b : ℝ}
    (hf : StrictMonoOn f (Icc a b)) (hab : a < b) (hcont : ContinuousOn f (Icc a b)) :
    MountainClimbing.IsPiecewiseStrictMonoOn f a b := by
  open MountainClimbing in
  classical
  refine isPiecewiseStrictMonoOn_of_finset hab hcont {a, b} (by simp) (by simp) ?_ ?_
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact left_mem_Icc.mpr hab.le
    · rw [Finset.mem_singleton.mp hx]
      exact right_mem_Icc.mpr hab.le
  · intro x hx y hy _ _
    have hxa : a ≤ x := by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact le_rfl
      · rw [Finset.mem_singleton.mp hx]; exact hab.le
    have hyb : y ≤ b := by
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hab.le
      · rw [Finset.mem_singleton.mp hy]
    exact Or.inl (hf.mono (Icc_subset_Icc hxa hyb))

/-- A continuous strictly antitone function on `[a, b]` (`a < b`) is piecewise strictly monotone on
`[a, b]`. -/
theorem StrictAntiOn.isPiecewiseStrictMonoOn {f : ℝ → ℝ} {a b : ℝ}
    (hf : StrictAntiOn f (Icc a b)) (hab : a < b) (hcont : ContinuousOn f (Icc a b)) :
    MountainClimbing.IsPiecewiseStrictMonoOn f a b := by
  open MountainClimbing in
  classical
  refine isPiecewiseStrictMonoOn_of_finset hab hcont {a, b} (by simp) (by simp) ?_ ?_
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact left_mem_Icc.mpr hab.le
    · rw [Finset.mem_singleton.mp hx]
      exact right_mem_Icc.mpr hab.le
  · intro x hx y hy _ _
    have hxa : a ≤ x := by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact le_rfl
      · rw [Finset.mem_singleton.mp hx]; exact hab.le
    have hyb : y ≤ b := by
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hab.le
      · rw [Finset.mem_singleton.mp hy]
    exact Or.inr (hf.mono (Icc_subset_Icc hxa hyb))

namespace MountainClimbing

namespace IsPiecewiseStrictMonoOn

/-- If `IsPiecewiseStrictMonoOn f a b`, then `a < b`. -/
theorem lt {f : ℝ → ℝ} {a b : ℝ} (hf : IsPiecewiseStrictMonoOn f a b) : a < b :=
  hf.1

/-- If `IsPiecewiseStrictMonoOn f a b`, then `a ≤ b`. -/
theorem le {f : ℝ → ℝ} {a b : ℝ} (hf : IsPiecewiseStrictMonoOn f a b) : a ≤ b :=
  hf.1.le

/-- If `IsPiecewiseStrictMonoOn f a b`, then `f` is continuous on `[a, b]`. -/
theorem continuousOn {f : ℝ → ℝ} {a b : ℝ} (hf : IsPiecewiseStrictMonoOn f a b) :
    ContinuousOn f (Icc a b) :=
  hf.2.1

/-- `MountainClimbing.IsPiecewiseStrictMonoOn` depends only on the values of `f` on `[a, b]`. -/
theorem congr {f g : ℝ → ℝ} {a b : ℝ} (hf : IsPiecewiseStrictMonoOn f a b)
    (hfg : EqOn f g (Icc a b)) : IsPiecewiseStrictMonoOn g a b := by
  rcases hf with ⟨hab, hcont, n, hn, t, ht0, htn, ht, hpiece⟩
  refine ⟨hab, hcont.congr hfg.symm, n, hn, t, ht0, htn, ht, fun i ↦ ?_⟩
  have hsub : Icc (t i.castSucc) (t i.succ) ⊆ Icc a b := by
    refine Icc_subset_Icc ?_ ?_
    · rw [← ht0]; exact ht.monotone (Fin.zero_le _)
    · rw [← htn]; exact ht.monotone (Fin.le_last _)
  exact (hpiece i).imp
    (fun hm x hx y hy hxy ↦ hfg (hsub hx) ▸ hfg (hsub hy) ▸ hm hx hy hxy)
    (fun ha x hx y hy hxy ↦ hfg (hsub hx) ▸ hfg (hsub hy) ▸ ha hx hy hxy)

/-- Negating `f` preserves `MountainClimbing.IsPiecewiseStrictMonoOn`. -/
theorem neg {f : ℝ → ℝ} {a b : ℝ} (hf : IsPiecewiseStrictMonoOn f a b) :
    IsPiecewiseStrictMonoOn (fun x ↦ -f x) a b := by
  rcases hf with ⟨hab, hcont, n, hn, t, ht0, htn, ht, hpiece⟩
  refine ⟨hab, hcont.neg, n, hn, t, ht0, htn, ht, fun i ↦ ?_⟩
  rcases hpiece i with hm | ha
  · exact Or.inr hm.neg
  · exact Or.inl ha.neg

/-- Reflecting the domain by `x ↦ c - x` maps `IsPiecewiseStrictMonoOn f a b` to
`IsPiecewiseStrictMonoOn (fun x ↦ f (c - x)) (c - b) (c - a)`. -/
theorem comp_const_sub {f : ℝ → ℝ} {a b : ℝ} (hf : IsPiecewiseStrictMonoOn f a b) (c : ℝ) :
    IsPiecewiseStrictMonoOn (fun x ↦ f (c - x)) (c - b) (c - a) := by
  rcases hf with ⟨hab, hcont, n, hn, t, ht0, htn, ht, hpiece⟩
  have hlt : c - b < c - a := by linarith
  have hcont' : ContinuousOn (fun x ↦ f (c - x)) (Icc (c - b) (c - a)) :=
    hcont.comp (continuousOn_const.sub continuousOn_id) fun x hx ↦
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
  refine ⟨hlt, hcont', n, hn, fun j ↦ c - t j.rev, ?_, ?_, ?_, fun i ↦ ?_⟩
  · simp [htn]
  · simp [ht0]
  · intro j k hjk
    have hrev : k.rev < j.rev := Fin.rev_lt_rev.mpr hjk
    linarith [ht hrev]
  · dsimp only
    rw [Fin.rev_castSucc i, Fin.rev_succ i]
    rcases hpiece i.rev with hm | ha
    · refine Or.inr fun x hx y hy hxy ↦ hm ⟨by linarith [hy.2], by linarith [hy.1]⟩
        ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)
    · refine Or.inl fun x hx y hy hxy ↦ ha ⟨by linarith [hy.2], by linarith [hy.1]⟩
        ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)

/-- Reflecting `[a, b]` across its midpoint via `x ↦ a + b - x` preserves
`MountainClimbing.IsPiecewiseStrictMonoOn`. -/
theorem comp_add_sub {f : ℝ → ℝ} {a b : ℝ} (hf : IsPiecewiseStrictMonoOn f a b) :
    IsPiecewiseStrictMonoOn (fun x ↦ f (a + b - x)) a b := by
  have h := hf.comp_const_sub (a + b)
  rwa [add_sub_cancel_right, add_sub_cancel_left] at h

/-- Concatenating piecewise strictly monotone functions on `[a, b]` and `[b, c]` yields a piecewise
strictly monotone function on `[a, c]`. -/
theorem trans {f : ℝ → ℝ} {a b c : ℝ} (hf₁ : IsPiecewiseStrictMonoOn f a b)
    (hf₂ : IsPiecewiseStrictMonoOn f b c) : IsPiecewiseStrictMonoOn f a c := by
  classical
  have hac : a < c := hf₁.lt.trans hf₂.lt
  have hcont : ContinuousOn f (Icc a c) := by
    rw [← Icc_union_Icc_eq_Icc hf₁.le hf₂.le]
    exact hf₁.continuousOn.union_of_isClosed hf₂.continuousOn isClosed_Icc isClosed_Icc
  rcases hf₁ with ⟨hab, _, n₁, hn₁, t₁, ht₁0, ht₁n, ht₁, hpiece₁⟩
  rcases hf₂ with ⟨hbc, _, n₂, hn₂, t₂, ht₂0, ht₂n, ht₂, hpiece₂⟩
  let P : Finset ℝ := Finset.univ.image t₁ ∪ Finset.univ.image t₂
  have haP : a ∈ P :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, ht₁0⟩)
  have hcP : c ∈ P :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨Fin.last n₂, Finset.mem_univ _, ht₂n⟩)
  have hbP : b ∈ P :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Fin.last n₁, Finset.mem_univ _, ht₁n⟩)
  refine isPiecewiseStrictMonoOn_of_finset hac hcont P haP hcP ?_ ?_
  · intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · rcases Finset.mem_image.mp hx1 with ⟨j, -, rfl⟩
      exact ⟨ht₁0 ▸ ht₁.monotone (Fin.zero_le j),
        (ht₁n ▸ ht₁.monotone (Fin.le_last j)).trans hbc.le⟩
    · rcases Finset.mem_image.mp hx2 with ⟨j, -, rfl⟩
      exact ⟨hab.le.trans (ht₂0 ▸ ht₂.monotone (Fin.zero_le j)),
        ht₂n ▸ ht₂.monotone (Fin.le_last j)⟩
  · intro x hx y hy hxy hno
    have hx_bounds : a ≤ x ∧ x ≤ c := by
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · rcases Finset.mem_image.mp hx1 with ⟨j, -, rfl⟩
        exact ⟨ht₁0 ▸ ht₁.monotone (Fin.zero_le j),
          (ht₁n ▸ ht₁.monotone (Fin.le_last j)).trans hbc.le⟩
      · rcases Finset.mem_image.mp hx2 with ⟨j, -, rfl⟩
        exact ⟨hab.le.trans (ht₂0 ▸ ht₂.monotone (Fin.zero_le j)),
          ht₂n ▸ ht₂.monotone (Fin.le_last j)⟩
    have hy_bounds : a ≤ y ∧ y ≤ c := by
      rcases Finset.mem_union.mp hy with hy1 | hy2
      · rcases Finset.mem_image.mp hy1 with ⟨j, -, rfl⟩
        exact ⟨ht₁0 ▸ ht₁.monotone (Fin.zero_le j),
          (ht₁n ▸ ht₁.monotone (Fin.le_last j)).trans hbc.le⟩
      · rcases Finset.mem_image.mp hy2 with ⟨j, -, rfl⟩
        exact ⟨hab.le.trans (ht₂0 ▸ ht₂.monotone (Fin.zero_le j)),
          ht₂n ▸ ht₂.monotone (Fin.le_last j)⟩
    have hnot_between : ¬ (x < b ∧ b < y) := hno b hbP
    by_cases hyb : y ≤ b
    · obtain ⟨i, hi⟩ := Icc_subset_piece_of_no_interior hn₁ ht₁0 ht₁n ht₁ hx_bounds.1 hxy hyb
        fun j ↦ hno (t₁ j) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      exact (hpiece₁ i).imp (fun hm ↦ hm.mono hi) (fun ha ↦ ha.mono hi)
    · push Not at hyb
      have hbx : b ≤ x := by by_contra hxb; push Not at hxb; exact hnot_between ⟨hxb, hyb⟩
      obtain ⟨i, hi⟩ := Icc_subset_piece_of_no_interior hn₂ ht₂0 ht₂n ht₂ hbx hxy hy_bounds.2
        fun j ↦ hno (t₂ j)
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      exact (hpiece₂ i).imp (fun hm ↦ hm.mono hi) (fun ha ↦ ha.mono hi)

/-- Restricting a piecewise strictly monotone function on `[a, b]` to any nondegenerate subinterval
`[c, d] ⊆ [a, b]` (`a ≤ c`, `c < d`, `d ≤ b`) yields a piecewise strictly monotone function on
`[c, d]`. -/
theorem mono_Icc {f : ℝ → ℝ} {a b c d : ℝ} (hf : IsPiecewiseStrictMonoOn f a b)
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) : IsPiecewiseStrictMonoOn f c d := by
  classical
  rcases hf with ⟨_, hcont, n, hn, t, ht0, htn, ht, hpiece⟩
  let P : Finset ℝ := {c, d} ∪ (Finset.univ.image t).filter (fun x ↦ c ≤ x ∧ x ≤ d)
  have hcP : c ∈ P := Finset.mem_union_left _ (by simp)
  have hdP : d ∈ P := Finset.mem_union_left _ (by simp)
  have hPsub : (P : Set ℝ) ⊆ Icc c d := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · rcases Finset.mem_insert.mp hx1 with rfl | hx1
      · exact left_mem_Icc.mpr hcd.le
      · rw [Finset.mem_singleton.mp hx1]; exact right_mem_Icc.mpr hcd.le
    · exact (Finset.mem_filter.mp hx2).2
  refine isPiecewiseStrictMonoOn_of_finset hcd (hcont.mono (Icc_subset_Icc hac hdb))
    P hcP hdP hPsub fun x hx y hy hxy hno ↦ ?_
  have hx' := hPsub hx
  have hy' := hPsub hy
  obtain ⟨i, hi⟩ := Icc_subset_piece_of_no_interior hn ht0 htn ht
    (hac.trans hx'.1) hxy (hy'.2.trans hdb) fun j hj ↦
      hno (t j) (Finset.mem_union_right _ <| Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
          hx'.1.trans hj.1.le, hj.2.le.trans hy'.2⟩) hj
  exact (hpiece i).imp (fun hm ↦ hm.mono hi) (fun ha ↦ ha.mono hi)

end IsPiecewiseStrictMonoOn

end MountainClimbing

/-- If `f : 𝕜 → F` is analytic on a preconnected set `U` and not constant on `U`, then its critical
set `{z ∈ K | deriv f z = 0}` on any compact subset `K ⊆ U` is finite. -/
theorem AnalyticOnNhd.finite_setOf_deriv_eq_zero {𝕜 : Type*} [RCLike 𝕜] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] {f : 𝕜 → F} {U K : Set 𝕜}
    (hf : AnalyticOnNhd 𝕜 f U) (hU : IsPreconnected U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hnc : ¬ ∃ c, EqOn f (fun _ : 𝕜 ↦ c) U) : {z ∈ K | deriv f z = 0}.Finite := by
  have hcod : {w : 𝕜 | deriv f w ≠ 0} ∈ codiscreteWithin K := by
    rw [mem_codiscreteWithin]
    intro z hz
    rw [disjoint_principal_right, compl_sdiff]
    filter_upwards [hf.eventually_deriv_ne_zero_of_not_eqOn_const hU hnc (hKU hz)] with w hw
    exact Or.inl hw
  refine (hK.finite_sdiff_of_mem_codiscreteWithin hcod).subset fun z hz ↦ ?_
  exact ⟨hz.1, not_not.mpr hz.2⟩

namespace MountainClimbing

/-- **Analytic Bridge to Piecewise Strict Monotonicity**: if `f : ℝ → ℝ` is real-analytic on a
preconnected neighborhood `U` containing `[a, b]` (`a < b`) and `f` is not constant on `U`, then
`f` is piecewise strictly monotone on `[a, b]`. -/
theorem isPiecewiseStrictMonoOn_of_analyticOnNhd {f : ℝ → ℝ} {U : Set ℝ} {a b : ℝ}
    (hf : AnalyticOnNhd ℝ f U) (hU : IsPreconnected U) (hsub : Icc a b ⊆ U) (hab : a < b)
    (hnc : ¬ ∃ c, EqOn f (fun _ : ℝ ↦ c) U) : IsPiecewiseStrictMonoOn f a b := by
  classical
  have hfin : {x ∈ Icc a b | deriv f x = 0}.Finite :=
    hf.finite_setOf_deriv_eq_zero hU isCompact_Icc hsub hnc
  have hcont : ContinuousOn f (Icc a b) := hf.continuousOn.mono hsub
  let P : Finset ℝ := insert a (insert b hfin.toFinset)
  have haP : a ∈ P := Finset.mem_insert_self _ _
  have hbP : b ∈ P := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hPsub : (P : Set ℝ) ⊆ Icc a b := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact left_mem_Icc.mpr hab.le
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact right_mem_Icc.mpr hab.le
      · exact ((Set.Finite.mem_toFinset hfin).mp hx).1
  refine isPiecewiseStrictMonoOn_of_finset hab hcont P haP hbP hPsub fun x hx y hy hxy hno ↦ ?_
  have hxy_sub : Icc x y ⊆ Icc a b := Icc_subset_Icc (hPsub hx).1 (hPsub hy).2
  have hinj : InjOn f (Icc x y) := by
    intro u hu v hv huv
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · obtain ⟨ξ, hξ, hderiv⟩ := exists_deriv_eq_zero hlt
        (hcont.mono (Icc_subset_Icc (hxy_sub hu).1 (hxy_sub hv).2)) huv
      have hξ_mem : ξ ∈ Ioo x y := ⟨hu.1.trans_lt hξ.1, hξ.2.trans_le hv.2⟩
      have hξ_crit : ξ ∈ {z ∈ Icc a b | deriv f z = 0} :=
        ⟨hxy_sub ⟨hξ_mem.1.le, hξ_mem.2.le⟩, hderiv⟩
      have hξ_P : ξ ∈ P := Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset hfin).mpr hξ_crit))
      exact absurd hξ_mem (hno ξ hξ_P)
    · rfl
    · obtain ⟨ξ, hξ, hderiv⟩ := exists_deriv_eq_zero hgt
        (hcont.mono (Icc_subset_Icc (hxy_sub hv).1 (hxy_sub hu).2)) huv.symm
      have hξ_mem : ξ ∈ Ioo x y := ⟨hv.1.trans_lt hξ.1, hξ.2.trans_le hu.2⟩
      have hξ_crit : ξ ∈ {z ∈ Icc a b | deriv f z = 0} :=
        ⟨hxy_sub ⟨hξ_mem.1.le, hξ_mem.2.le⟩, hderiv⟩
      have hξ_P : ξ ∈ P := Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset hfin).mpr hξ_crit))
      exact absurd hξ_mem (hno ξ hξ_P)
  exact (hcont.mono hxy_sub).strictMonoOn_of_injOn_Icc' hxy.le hinj

end MountainClimbing

end
