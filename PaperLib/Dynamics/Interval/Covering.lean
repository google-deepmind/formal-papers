module

public import PaperLib.Dynamics.IntervalMap.IntervalCover

import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Interval Covering Relations, Exact Subinterval Pullbacks, and Itinerary Forcing

This module develops one-dimensional topological covering relations, exact subinterval pullbacks,
fixed-point duality, and symbolic itinerary forcing on preorders and densely ordered conditionally
complete linear orders equipped with the order topology:

1. **Set and closed-interval covering relations**: `Dynamics.CoversInterval` ($J \subseteq f(I)$) on
   arbitrary types and `Dynamics.IntervalCovers` ($[a, b] \xrightarrow{f} [c, d]$) on preorders,
   functoriality under inclusion, composition, iteration, and semiconjugacy, and intermediate-value
   endpoint criteria via `Set.uIcc`.
2. **Block--Coppel exact subinterval pullback**: `Dynamics.IntervalCovers.exists_exact_subinterval`
   refines any continuous covering $[a, b] \xrightarrow{f} [c, d]$ to a compact subinterval
   $[a', b'] \subseteq [a, b]$ with $f([a', b']) = [c, d]$ and exact endpoint matching.
3. **One-dimensional fixed-point duality**: compactness and nonemptiness of
   $\mathrm{Fix}(f) \cap [a, b]$ for continuous self-maps of $[a, b]$, extremal fixed points
   `Dynamics.minFixedPtIcc` and `Dynamics.maxFixedPtIcc` with strict sign separation on
   $[a, x_{\min})$ and $(x_{\max}, b]$, and fixed-point existence under self-covering
   $[a, b] \xrightarrow{f} [a, b]$.
4. **Finite covering chains, periodic cycles, and infinite itineraries**: exact subinterval
   pullbacks along finite covering chains (`Dynamics.exists_subinterval_of_chain_intervalCovers`),
   periodic-orbit forcing along closed covering cycles
   (`Dynamics.exists_periodic_orbit_of_cycle_intervalCovers`), and infinite itinerary realization
   via Cantor's compact intersection property
   (`Dynamics.exists_infinite_itinerary_of_intervalCovers`).
5. **Concrete sharpness and non-vacuity witnesses**: expanding versus contracting linear maps on
   $[0, 1] \subseteq \mathbb{R}$, the step self-map `Dynamics.discontinuousStepWitness` with empty
   fixed-point set on $[0, 1]$, and `[Nontrivial]` positive and negative witnesses.

## Main declarations

- `Dynamics.IntervalCovers`, `Dynamics.IntervalCovers.coversInterval`,
  `Dynamics.intervalCovers_iff_coversInterval`: closed-interval covering relation bridging
  `Dynamics.CoversInterval`.
- `Dynamics.coversInterval_of_image_eq`, `Dynamics.CoversInterval.iterate_add`,
  `Dynamics.IntervalCovers.mono`,
  `Dynamics.IntervalCovers.comp`, `Dynamics.IntervalCovers.iterate_add`: functoriality properties.
- `Dynamics.intervalCovers_of_subset_uIcc`, `Dynamics.intervalCovers_of_le_of_le`,
  `Dynamics.intervalCovers_of_ge_of_ge`: intermediate-value endpoint criteria for interval covering.
- `Dynamics.IntervalCovers.exists_exact_subinterval`: Block--Coppel exact subinterval pullback.
- `Dynamics.nonempty_fixedPoints_inter_Icc_of_mapsTo`, `Dynamics.isCompact_fixedPoints_inter_Icc`,
  `Dynamics.minFixedPtIcc`, `Dynamics.maxFixedPtIcc`, `Dynamics.isLeast_minFixedPtIcc`,
  `Dynamics.isGreatest_maxFixedPtIcc`, `Dynamics.lt_apply_of_mem_Ico_minFixedPtIcc`,
  `Dynamics.apply_lt_of_mem_Ioc_maxFixedPtIcc`, `Dynamics.exists_least_greatest_fixedPt_Icc`,
  `Dynamics.IntervalCovers.nonempty_fixedPoints_inter_Icc`,
  `Dynamics.IntervalCovers.exists_isFixedPt_mem_Icc`: one-dimensional fixed-point duality.
- `Dynamics.exists_subinterval_of_chain_intervalCovers`,
  `Dynamics.exists_periodic_orbit_of_cycle_intervalCovers`,
  `Dynamics.exists_infinite_itinerary_of_intervalCovers`: finite chain pullback, periodic-cycle
  forcing, and infinite itinerary realization.
- `Dynamics.intervalCovers_mul_two_zero_one`, `Dynamics.not_intervalCovers_div_two_zero_one`,
  `Dynamics.discontinuousStepWitness`,
  `Dynamics.fixedPoints_discontinuousStepWitness_inter_Icc_eq_empty`,
  `Dynamics.exists_coversInterval_real`, `Dynamics.exists_not_coversInterval_real`,
  `Dynamics.exists_intervalCovers_real`, `Dynamics.exists_not_intervalCovers_real`: concrete
  sharpness and `[Nontrivial]` witnesses on $\mathbb{R}$.

## References

* José M. Amigó, Angel Giménez, Oscar Martínez-Bonastre, José Valero, *Internet congestion
  control: from stochastic to dynamical models*, arXiv:2001.08482 (2020) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open Set Function

section SetCovers

variable {X : Type*}

/-- Any strictly $f$-invariant subset $I$ ($f(I) = I$) $f$-covers itself. -/
theorem coversInterval_of_image_eq {f : X → X} {I : Set X} (h : f '' I = I) :
    CoversInterval f I I := by
  rw [coversInterval_def, h]

/-- Addition of iterates in `Dynamics.CoversInterval`: if $I$ $f^{[m]}$-covers $J$ and $J$
$f^{[n]}$-covers $K$, then $I$ $f^{[m + n]}$-covers $K$. -/
theorem CoversInterval.iterate_add {f : X → X} {I J K : Set X} {m n : ℕ}
    (hm : CoversInterval (f^[m]) I J) (hn : CoversInterval (f^[n]) J K) :
    CoversInterval (f^[m + n]) I K := by
  rw [Nat.add_comm, Function.iterate_add]
  exact hm.comp hn

end SetCovers

section IntervalCovers

variable {α : Type*} [Preorder α]

/-- The closed interval $[a, b]$ $f$-covers $[c, d]$ in a preordered type $\alpha$, written
$[a, b] \xrightarrow{f} [c, d]$, if $a \le b$, $c \le d$, and $[c, d] \subseteq f([a, b])$. -/
def IntervalCovers (f : α → α) (a b c d : α) : Prop :=
  a ≤ b ∧ c ≤ d ∧ Icc c d ⊆ f '' Icc a b

/-- Definitional unfolding of `Dynamics.IntervalCovers`. -/
lemma intervalCovers_def (f : α → α) (a b c d : α) :
    IntervalCovers f a b c d = (a ≤ b ∧ c ≤ d ∧ Icc c d ⊆ f '' Icc a b) :=
  rfl

/-- Simp characterization of `Dynamics.IntervalCovers`. -/
@[simp, grind =]
lemma intervalCovers_iff {f : α → α} {a b c d : α} :
    IntervalCovers f a b c d ↔ a ≤ b ∧ c ≤ d ∧ Icc c d ⊆ f '' Icc a b :=
  Iff.rfl

/-- Source nonemptiness inequality $a \le b$ extracted from `Dynamics.IntervalCovers`. -/
theorem IntervalCovers.le_left {f : α → α} {a b c d : α} (h : IntervalCovers f a b c d) : a ≤ b :=
  h.1

/-- Target nonemptiness inequality $c \le d$ extracted from `Dynamics.IntervalCovers`. -/
theorem IntervalCovers.le_right {f : α → α} {a b c d : α} (h : IntervalCovers f a b c d) : c ≤ d :=
  h.2.1

/-- Image inclusion $[c, d] \subseteq f([a, b])$ extracted from `Dynamics.IntervalCovers`. -/
theorem IntervalCovers.subset_image {f : α → α} {a b c d : α} (h : IntervalCovers f a b c d) :
    Icc c d ⊆ f '' Icc a b :=
  h.2.2

/-- Projection from `Dynamics.IntervalCovers` to `Dynamics.CoversInterval` on closed intervals. -/
theorem IntervalCovers.coversInterval {f : α → α} {a b c d : α} (h : IntervalCovers f a b c d) :
    CoversInterval f (Icc a b) (Icc c d) :=
  h.2.2

/-- Equivalence between `Dynamics.IntervalCovers` and `Dynamics.CoversInterval` together with
endpoint ordering $a \le b$ and $c \le d$. -/
theorem intervalCovers_iff_coversInterval {f : α → α} {a b c d : α} :
    IntervalCovers f a b c d ↔ a ≤ b ∧ c ≤ d ∧ CoversInterval f (Icc a b) (Icc c d) :=
  Iff.rfl

/-- If $a \le b$ and $f([a, b]) = [a, b]$, then $[a, b]$ $f$-covers itself. -/
theorem intervalCovers_of_image_eq {f : α → α} {a b : α} (hab : a ≤ b)
    (h : f '' Icc a b = Icc a b) : IntervalCovers f a b a b :=
  ⟨hab, hab, coversInterval_of_image_eq h⟩

/-- Enlarging the source interval $[a, b]$ to $[a', b']$ preserves `Dynamics.IntervalCovers`. -/
theorem IntervalCovers.mono_left {f : α → α} {a b c d a' b' : α}
    (ha : a' ≤ a) (hb : b ≤ b') (h : IntervalCovers f a b c d) : IntervalCovers f a' b' c d :=
  ⟨ha.trans (h.le_left.trans hb), h.le_right,
    h.coversInterval.mono (Icc_subset_Icc ha hb) Subset.rfl⟩

/-- Shrinking the target interval $[c, d]$ to a valid subinterval $[c', d']$ ($c' \le d'$)
preserves `Dynamics.IntervalCovers`. -/
theorem IntervalCovers.mono_right {f : α → α} {a b c d c' d' : α}
    (hc : c ≤ c') (hd : d' ≤ d) (hcd' : c' ≤ d') (h : IntervalCovers f a b c d) :
    IntervalCovers f a b c' d' :=
  ⟨h.le_left, hcd', h.coversInterval.mono Subset.rfl (Icc_subset_Icc hc hd)⟩

/-- Monotonicity of `Dynamics.IntervalCovers` under enlarging the source interval $[a, b]$ to
$[a', b']$ and shrinking the target interval $[c, d]$ to $[c', d']$ with $c' \le d'$. -/
theorem IntervalCovers.mono {f : α → α} {a b c d a' b' c' d' : α}
    (ha : a' ≤ a) (hb : b ≤ b') (hc : c ≤ c') (hd : d' ≤ d) (hcd' : c' ≤ d')
    (h : IntervalCovers f a b c d) : IntervalCovers f a' b' c' d' :=
  ⟨ha.trans (h.le_left.trans hb), hcd',
    h.coversInterval.mono (Icc_subset_Icc ha hb) (Icc_subset_Icc hc hd)⟩

/-- Composition of closed-interval covering relations: if $[a, b] \xrightarrow{f} [c, d]$ and
$[c, d] \xrightarrow{g} [e, p]$, then $[a, b] \xrightarrow{g \circ f} [e, p]$. -/
theorem IntervalCovers.comp {f g : α → α} {a b c d e p : α} (hf : IntervalCovers f a b c d)
    (hg : IntervalCovers g c d e p) : IntervalCovers (g ∘ f) a b e p :=
  ⟨hf.le_left, hg.le_right, hf.coversInterval.comp hg.coversInterval⟩

/-- Addition of iterates in `Dynamics.IntervalCovers`: if $[a, b] \xrightarrow{f^{[m]}} [c, d]$
and $[c, d] \xrightarrow{f^{[n]}} [e, p]$, then $[a, b] \xrightarrow{f^{[m + n]}} [e, p]$. -/
theorem IntervalCovers.iterate_add {f : α → α} {a b c d e p : α} {m n : ℕ}
    (hm : IntervalCovers (f^[m]) a b c d) (hn : IntervalCovers (f^[n]) c d e p) :
    IntervalCovers (f^[m + n]) a b e p :=
  ⟨hm.le_left, hn.le_right, hm.coversInterval.iterate_add hn.coversInterval⟩

end IntervalCovers

section EndpointCriteriaAndPullback

variable {α : Type*} [ConditionallyCompleteLinearOrder α] [DenselyOrdered α]
  [TopologicalSpace α] [OrderTopology α]

/-- Unordered-endpoint intermediate-value criterion for `Dynamics.IntervalCovers`: if $f$ is
continuous on $[a, b]$ ($a \le b$) and $[c, d]$ ($c \le d$) is contained in the unordered interval
`Set.uIcc (f a) (f b)`, then $[a, b] \xrightarrow{f} [c, d]$. -/
theorem intervalCovers_of_subset_uIcc {f : α → α} {a b c d : α} (hab : a ≤ b) (hcd : c ≤ d)
    (hf : ContinuousOn f (Icc a b)) (hsub : Icc c d ⊆ uIcc (f a) (f b)) :
    IntervalCovers f a b c d := by
  have hu : uIcc a b = Icc a b := uIcc_of_le hab
  refine ⟨hab, hcd, hsub.trans ?_⟩
  rw [← hu] at hf ⊢
  exact intermediate_value_uIcc hf

/-- Orientation-preserving endpoint criterion for `Dynamics.IntervalCovers`: if $a \le b$,
$c \le d$, $f$ is continuous on $[a, b]$, $f(a) \le c$, and $d \le f(b)$, then
$[a, b] \xrightarrow{f} [c, d]$. -/
theorem intervalCovers_of_le_of_le {f : α → α} {a b c d : α} (hab : a ≤ b) (hcd : c ≤ d)
    (hf : ContinuousOn f (Icc a b)) (hfa : f a ≤ c) (hfb : d ≤ f b) :
    IntervalCovers f a b c d :=
  ⟨hab, hcd, (Icc_subset_Icc hfa hfb).trans (intermediate_value_Icc hab hf)⟩

/-- Orientation-reversing endpoint criterion for `Dynamics.IntervalCovers`: if $a \le b$,
$c \le d$, $f$ is continuous on $[a, b]$, $f(b) \le c$, and $d \le f(a)$, then
$[a, b] \xrightarrow{f} [c, d]$. -/
theorem intervalCovers_of_ge_of_ge {f : α → α} {a b c d : α} (hab : a ≤ b) (hcd : c ≤ d)
    (hf : ContinuousOn f (Icc a b)) (hfb : f b ≤ c) (hfa : d ≤ f a) :
    IntervalCovers f a b c d :=
  ⟨hab, hcd, (Icc_subset_Icc hfb hfa).trans (intermediate_value_Icc' hab hf)⟩

/-- Given $p \le q$ and $f$ continuous on $[p, q]$ with $f(p) \ne f(q)$, there exist
$p \le a' < b' \le q$ such that $f(a') = f(p)$, $f(b') = f(q)$, and
$f([a', b']) = \mathrm{uIcc}(f(p), f(q))$. -/
private lemma exists_exact_subinterval_uIcc_of_ne {f : α → α} {p q : α} (hpq : p ≤ q)
    (hf : ContinuousOn f (Icc p q)) (hne : f p ≠ f q) :
    ∃ a' b' : α, p ≤ a' ∧ a' < b' ∧ b' ≤ q ∧
      f a' = f p ∧ f b' = f q ∧ f '' Icc a' b' = uIcc (f p) (f q) := by
  let A : Set α := Icc p q ∩ f ⁻¹' {f p}
  have hAcl : IsClosed A := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hAne : A.Nonempty := ⟨p, left_mem_Icc.mpr hpq, rfl⟩
  have hAbdd : BddAbove A := bddAbove_Icc.mono inter_subset_left
  let a' : α := sSup A
  have ha'mem : a' ∈ A := hAcl.csSup_mem hAne hAbdd
  have hpa' : p ≤ a' := ha'mem.1.1
  have ha'q : a' ≤ q := ha'mem.1.2
  have hfa' : f a' = f p := ha'mem.2
  have ha'not : ∀ x ∈ Ioc a' q, f x ≠ f p := fun x hx hfx ↦
    hx.1.not_ge (le_csSup hAbdd ⟨⟨hpa'.trans hx.1.le, hx.2⟩, hfx⟩)
  let B : Set α := Icc a' q ∩ f ⁻¹' {f q}
  have hf_a'q : ContinuousOn f (Icc a' q) := hf.mono (Icc_subset_Icc_left hpa')
  have hBcl : IsClosed B := hf_a'q.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hBne : B.Nonempty := ⟨q, right_mem_Icc.mpr ha'q, rfl⟩
  have hBbdd : BddBelow B := bddBelow_Icc.mono inter_subset_left
  let b' : α := sInf B
  have hb'mem : b' ∈ B := hBcl.csInf_mem hBne hBbdd
  have ha'b' : a' ≤ b' := hb'mem.1.1
  have hb'q : b' ≤ q := hb'mem.1.2
  have hfb' : f b' = f q := hb'mem.2
  have hb'not : ∀ x ∈ Ico a' b', f x ≠ f q := fun x hx hfx ↦
    hx.2.not_ge (csInf_le hBbdd ⟨⟨hx.1, hx.2.le.trans hb'q⟩, hfx⟩)
  have ha'ltb' : a' < b' := ha'b'.lt_of_ne fun hEq ↦ hne (hfa'.symm.trans (hEq ▸ hfb'))
  have hf_sub : ContinuousOn f (Icc a' b') := hf_a'q.mono (Icc_subset_Icc_right hb'q)
  refine ⟨a', b', hpa', ha'ltb', hb'q, hfa', hfb', Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    by_contra hxnot
    have hxa' : a' < x := hx.1.lt_of_ne fun hEq ↦ hxnot (hEq ▸ hfa' ▸ left_mem_uIcc)
    have hxb' : x < b' := hx.2.lt_of_ne fun hEq ↦ hxnot (hEq ▸ hfb' ▸ right_mem_uIcc)
    rcases lt_or_gt_of_ne hne with hpq_lt | hqp_lt
    · rw [uIcc_of_le hpq_lt.le, mem_Icc, not_and_or, not_le, not_le] at hxnot
      rcases hxnot with hlt_p | hgt_q
      · have hmem : f p ∈ f '' Icc x b' :=
          intermediate_value_Icc hxb'.le (hf_sub.mono (Icc_subset_Icc_left hx.1))
            ⟨hlt_p.le, hfb' ▸ hpq_lt.le⟩
        obtain ⟨w, hw, hfw⟩ := hmem
        exact ha'not w ⟨hxa'.trans_le hw.1, hw.2.trans hb'q⟩ hfw
      · have hmem : f q ∈ f '' Icc a' x :=
          intermediate_value_Icc hxa'.le (hf_sub.mono (Icc_subset_Icc_right hx.2))
            ⟨hfa' ▸ hpq_lt.le, hgt_q.le⟩
        obtain ⟨w, hw, hfw⟩ := hmem
        exact hb'not w ⟨hw.1, hw.2.trans_lt hxb'⟩ hfw
    · rw [uIcc_of_ge hqp_lt.le, mem_Icc, not_and_or, not_le, not_le] at hxnot
      rcases hxnot with hlt_q | hgt_p
      · have hmem : f q ∈ f '' Icc a' x :=
          intermediate_value_Icc' hxa'.le (hf_sub.mono (Icc_subset_Icc_right hx.2))
            ⟨hlt_q.le, hfa' ▸ hqp_lt.le⟩
        obtain ⟨w, hw, hfw⟩ := hmem
        exact hb'not w ⟨hw.1, hw.2.trans_lt hxb'⟩ hfw
      · have hmem : f p ∈ f '' Icc x b' :=
          intermediate_value_Icc' hxb'.le (hf_sub.mono (Icc_subset_Icc_left hx.1))
            ⟨hfb' ▸ hqp_lt.le, hgt_p.le⟩
        obtain ⟨w, hw, hfw⟩ := hmem
        exact ha'not w ⟨hxa'.trans_le hw.1, hw.2.trans hb'q⟩ hfw
  · rw [← hfa', ← hfb', ← uIcc_of_le ha'b']
    exact intermediate_value_uIcc ((uIcc_of_le ha'b').symm ▸ hf_sub)

/-- **Block--Coppel exact subinterval pullback theorem**: if $f : \alpha \to \alpha$ is continuous
on $[a, b]$ and $[a, b] \xrightarrow{f} [c, d]$, then there exist $a', b' \in \alpha$ with
$a \le a' \le b' \le b$ ($a' < b'$ whenever $c < d$) such that $f([a', b']) = [c, d]$ and either
$(f(a'), f(b')) = (c, d)$ or $(f(a'), f(b')) = (d, c)$. -/
theorem IntervalCovers.exists_exact_subinterval {f : α → α} {a b c d : α}
    (hf : ContinuousOn f (Icc a b)) (hcov : IntervalCovers f a b c d) :
    ∃ a' b' : α, a ≤ a' ∧ a' ≤ b' ∧ b' ≤ b ∧ (c < d → a' < b') ∧
      f '' Icc a' b' = Icc c d ∧
      ((f a' = c ∧ f b' = d) ∨ (f a' = d ∧ f b' = c)) := by
  rcases hcov.le_right.eq_or_lt with rfl | hcd
  · obtain ⟨p, hp, hfp⟩ := hcov.subset_image (left_mem_Icc.mpr le_rfl)
    refine ⟨p, p, hp.1, le_rfl, hp.2, fun hlt ↦ (lt_irrefl c hlt).elim, ?_,
      Or.inl ⟨hfp, hfp⟩⟩
    rw [Icc_self, image_singleton, hfp, Icc_self]
  · obtain ⟨p, hp, hfp⟩ := hcov.subset_image (left_mem_Icc.mpr hcd.le)
    obtain ⟨q, hq, hfq⟩ := hcov.subset_image (right_mem_Icc.mpr hcd.le)
    have hpq_ne : p ≠ q := fun hEq ↦ hcd.ne (hfp.symm.trans (hEq ▸ hfq))
    rcases lt_or_gt_of_ne hpq_ne with hpq | hqp
    · obtain ⟨a', b', hpa', ha'b', hb'q, hfa', hfb', himg⟩ :=
        exists_exact_subinterval_uIcc_of_ne hpq.le (hf.mono (Icc_subset_Icc hp.1 hq.2))
          (hfp.symm ▸ hfq.symm ▸ hcd.ne)
      rw [hfp, hfq, uIcc_of_le hcd.le] at himg
      exact ⟨a', b', hp.1.trans hpa', ha'b'.le, hb'q.trans hq.2, fun _ ↦ ha'b', himg,
        Or.inl ⟨hfa'.trans hfp, hfb'.trans hfq⟩⟩
    · obtain ⟨a', b', hqa', ha'b', hb'p, hfa', hfb', himg⟩ :=
        exists_exact_subinterval_uIcc_of_ne hqp.le (hf.mono (Icc_subset_Icc hq.1 hp.2))
          (hfq.symm ▸ hfp.symm ▸ hcd.ne')
      rw [hfq, hfp, uIcc_comm, uIcc_of_le hcd.le] at himg
      exact ⟨a', b', hq.1.trans hqa', ha'b'.le, hb'p.trans hp.2, fun _ ↦ ha'b', himg,
        Or.inr ⟨hfa'.trans hfq, hfb'.trans hfp⟩⟩

end EndpointCriteriaAndPullback

section ExtremalFixedPointDefs

/-- The infimum $\inf(\mathrm{Fix}(f) \cap [a, b])$ of the fixed points of $f : \alpha \to \alpha$
in the closed interval $[a, b]$. When $a \le b$ and $f$ continuously maps $[a, b]$ into itself on a
densely ordered conditionally complete linear order, this is the least fixed point of $f$ in
$[a, b]$. -/
noncomputable def minFixedPtIcc {α : Type*} [Preorder α] [InfSet α]
    (f : α → α) (a b : α) : α :=
  sInf (fixedPoints f ∩ Icc a b)

/-- Definitional unfolding of `Dynamics.minFixedPtIcc`. -/
lemma minFixedPtIcc_def {α : Type*} [Preorder α] [InfSet α] (f : α → α) (a b : α) :
    minFixedPtIcc f a b = sInf (fixedPoints f ∩ Icc a b) :=
  rfl

/-- The supremum $\sup(\mathrm{Fix}(f) \cap [a, b])$ of the fixed points of $f : \alpha \to \alpha$
in the closed interval $[a, b]$. When $a \le b$ and $f$ continuously maps $[a, b]$ into itself on a
densely ordered conditionally complete linear order, this is the greatest fixed point of $f$ in
$[a, b]$. -/
noncomputable def maxFixedPtIcc {α : Type*} [Preorder α] [SupSet α]
    (f : α → α) (a b : α) : α :=
  sSup (fixedPoints f ∩ Icc a b)

/-- Definitional unfolding of `Dynamics.maxFixedPtIcc`. -/
lemma maxFixedPtIcc_def {α : Type*} [Preorder α] [SupSet α] (f : α → α) (a b : α) :
    maxFixedPtIcc f a b = sSup (fixedPoints f ∩ Icc a b) :=
  rfl

end ExtremalFixedPointDefs

section FixedPointCompactness

variable {α : Type*} [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α]

/-- If $f : \alpha \to \alpha$ is continuous on $[a, b]$, then the restricted fixed-point locus
$\mathrm{Fix}(f) \cap [a, b]$ is closed. -/
theorem isClosed_fixedPoints_inter_Icc {f : α → α} {a b : α} (hf : ContinuousOn f (Icc a b)) :
    IsClosed (fixedPoints f ∩ Icc a b) := by
  have hEq : fixedPoints f ∩ Icc a b = Icc a b ∩ (fun x ↦ (f x, x)) ⁻¹' diagonal α := by
    ext x
    simp [mem_fixedPoints, IsFixedPt, and_comm]
  rw [hEq]
  exact (hf.prodMk continuousOn_id).preimage_isClosed_of_isClosed isClosed_Icc isClosed_diagonal

/-- If $f : \alpha \to \alpha$ is continuous on $[a, b]$, then the restricted fixed-point locus
$\mathrm{Fix}(f) \cap [a, b]$ is compact. -/
theorem isCompact_fixedPoints_inter_Icc {f : α → α} {a b : α} (hf : ContinuousOn f (Icc a b)) :
    IsCompact (fixedPoints f ∩ Icc a b) :=
  isCompact_Icc.of_isClosed_subset (isClosed_fixedPoints_inter_Icc hf) inter_subset_right

end FixedPointCompactness

section FixedPointDuality

variable {α : Type*} [ConditionallyCompleteLinearOrder α] [DenselyOrdered α]
  [TopologicalSpace α] [OrderTopology α]

/-- If $a \le b$ and $f : \alpha \to \alpha$ is continuous on $[a, b]$ and maps $[a, b]$ into
itself, then $\mathrm{Fix}(f) \cap [a, b]$ is nonempty. -/
theorem nonempty_fixedPoints_inter_Icc_of_mapsTo {f : α → α} {a b : α} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hmaps : MapsTo f (Icc a b) (Icc a b)) :
    (fixedPoints f ∩ Icc a b).Nonempty := by
  obtain ⟨x, hx, hfx⟩ := exists_mem_Icc_isFixedPt_of_mapsTo hf hab hmaps
  exact ⟨x, hfx, hx⟩

/-- Direct-image variant of `Dynamics.nonempty_fixedPoints_inter_Icc_of_mapsTo`: if $a \le b$,
$f$ is continuous on $[a, b]$, and $f([a, b]) \subseteq [a, b]$, then $\mathrm{Fix}(f) \cap [a, b]$
is nonempty. -/
theorem nonempty_fixedPoints_inter_Icc_of_image_subset {f : α → α} {a b : α} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hsub : f '' Icc a b ⊆ Icc a b) :
    (fixedPoints f ∩ Icc a b).Nonempty :=
  nonempty_fixedPoints_inter_Icc_of_mapsTo hab hf (mapsTo_iff_image_subset.mpr hsub)

/-- For a continuous self-map of $[a, b]$ ($a \le b$), `Dynamics.minFixedPtIcc` is the least
element of $\mathrm{Fix}(f) \cap [a, b]$. -/
theorem isLeast_minFixedPtIcc {f : α → α} {a b : α} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hmaps : MapsTo f (Icc a b) (Icc a b)) :
    IsLeast (fixedPoints f ∩ Icc a b) (minFixedPtIcc f a b) := by
  have hne := nonempty_fixedPoints_inter_Icc_of_mapsTo hab hf hmaps
  have hbdd : BddBelow (fixedPoints f ∩ Icc a b) := bddBelow_Icc.mono inter_subset_right
  exact ⟨(isClosed_fixedPoints_inter_Icc hf).csInf_mem hne hbdd, fun _ hx ↦ csInf_le hbdd hx⟩

/-- For a continuous self-map of $[a, b]$ ($a \le b$), `Dynamics.minFixedPtIcc` is a fixed point
of $f$. -/
theorem isFixedPt_minFixedPtIcc {f : α → α} {a b : α} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hmaps : MapsTo f (Icc a b) (Icc a b)) :
    IsFixedPt f (minFixedPtIcc f a b) :=
  (isLeast_minFixedPtIcc hab hf hmaps).1.1

/-- For a continuous self-map of $[a, b]$ ($a \le b$), `Dynamics.minFixedPtIcc` belongs to
$[a, b]$. -/
theorem minFixedPtIcc_mem_Icc {f : α → α} {a b : α} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hmaps : MapsTo f (Icc a b) (Icc a b)) :
    minFixedPtIcc f a b ∈ Icc a b :=
  (isLeast_minFixedPtIcc hab hf hmaps).1.2

/-- Any fixed point of $f$ in $[a, b]$ lies at or above `Dynamics.minFixedPtIcc`. -/
theorem minFixedPtIcc_le_of_isFixedPt {f : α → α} {a b x : α} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hmaps : MapsTo f (Icc a b) (Icc a b))
    (hx : x ∈ Icc a b) (hfx : IsFixedPt f x) : minFixedPtIcc f a b ≤ x :=
  (isLeast_minFixedPtIcc hab hf hmaps).2 ⟨hfx, hx⟩

/-- For a continuous self-map of $[a, b]$ ($a \le b$), `Dynamics.maxFixedPtIcc` is the greatest
element of $\mathrm{Fix}(f) \cap [a, b]$. -/
theorem isGreatest_maxFixedPtIcc {f : α → α} {a b : α} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hmaps : MapsTo f (Icc a b) (Icc a b)) :
    IsGreatest (fixedPoints f ∩ Icc a b) (maxFixedPtIcc f a b) := by
  have hne := nonempty_fixedPoints_inter_Icc_of_mapsTo hab hf hmaps
  have hbdd : BddAbove (fixedPoints f ∩ Icc a b) := bddAbove_Icc.mono inter_subset_right
  exact ⟨(isClosed_fixedPoints_inter_Icc hf).csSup_mem hne hbdd, fun _ hx ↦ le_csSup hbdd hx⟩

/-- For a continuous self-map of $[a, b]$ ($a \le b$), `Dynamics.maxFixedPtIcc` is a fixed point
of $f$. -/
theorem isFixedPt_maxFixedPtIcc {f : α → α} {a b : α} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hmaps : MapsTo f (Icc a b) (Icc a b)) :
    IsFixedPt f (maxFixedPtIcc f a b) :=
  (isGreatest_maxFixedPtIcc hab hf hmaps).1.1

/-- For a continuous self-map of $[a, b]$ ($a \le b$), `Dynamics.maxFixedPtIcc` belongs to
$[a, b]$. -/
theorem maxFixedPtIcc_mem_Icc {f : α → α} {a b : α} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hmaps : MapsTo f (Icc a b) (Icc a b)) :
    maxFixedPtIcc f a b ∈ Icc a b :=
  (isGreatest_maxFixedPtIcc hab hf hmaps).1.2

/-- Any fixed point of $f$ in $[a, b]$ lies at or below `Dynamics.maxFixedPtIcc`. -/
theorem le_maxFixedPtIcc_of_isFixedPt {f : α → α} {a b x : α} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hmaps : MapsTo f (Icc a b) (Icc a b))
    (hx : x ∈ Icc a b) (hfx : IsFixedPt f x) : x ≤ maxFixedPtIcc f a b :=
  (isGreatest_maxFixedPtIcc hab hf hmaps).2 ⟨hfx, hx⟩

/-- For a continuous self-map of $[a, b]$ ($a \le b$), the least fixed point in $[a, b]$ is at
most the greatest fixed point in $[a, b]$. -/
theorem minFixedPtIcc_le_maxFixedPtIcc {f : α → α} {a b : α} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hmaps : MapsTo f (Icc a b) (Icc a b)) :
    minFixedPtIcc f a b ≤ maxFixedPtIcc f a b :=
  minFixedPtIcc_le_of_isFixedPt hab hf hmaps (maxFixedPtIcc_mem_Icc hab hf hmaps)
    (isFixedPt_maxFixedPtIcc hab hf hmaps)

/-- Below the least fixed point `Dynamics.minFixedPtIcc` in $[a, b]$, a continuous self-map $f$
satisfies $x < f(x)$ on $[a, x_{\min})$. -/
theorem lt_apply_of_mem_Ico_minFixedPtIcc {f : α → α} {a b x : α} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hmaps : MapsTo f (Icc a b) (Icc a b))
    (hx : x ∈ Ico a (minFixedPtIcc f a b)) : x < f x := by
  have hmin := isLeast_minFixedPtIcc hab hf hmaps
  have hxb : x ≤ b := hx.2.le.trans hmin.1.2.2
  by_contra! hfx
  have ha : a ≤ f a := (hmaps (left_mem_Icc.mpr hab)).1
  obtain ⟨c, hc, hcf⟩ :=
    exists_mem_Icc_isFixedPt (hf.mono (Icc_subset_Icc_right hxb)) hx.1 ha hfx
  exact hx.2.not_ge ((hmin.2 ⟨hcf, hc.1, hc.2.trans hxb⟩).trans hc.2)

/-- Above the greatest fixed point `Dynamics.maxFixedPtIcc` in $[a, b]$, a continuous self-map $f$
satisfies $f(x) < x$ on $(x_{\max}, b]$. -/
theorem apply_lt_of_mem_Ioc_maxFixedPtIcc {f : α → α} {a b x : α} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hmaps : MapsTo f (Icc a b) (Icc a b))
    (hx : x ∈ Ioc (maxFixedPtIcc f a b) b) : f x < x := by
  have hmax := isGreatest_maxFixedPtIcc hab hf hmaps
  have hax : a ≤ x := hmax.1.2.1.trans hx.1.le
  by_contra! hfx
  have hb : f b ≤ b := (hmaps (right_mem_Icc.mpr hab)).2
  obtain ⟨c, hc, hcf⟩ :=
    exists_mem_Icc_isFixedPt (hf.mono (Icc_subset_Icc_left hax)) hx.2 hfx hb
  exact hx.1.not_ge (hc.1.trans (hmax.2 ⟨hcf, hax.trans hc.1, hc.2⟩))

/-- Every continuous self-map of $[a, b]$ ($a \le b$) admits least and greatest fixed points
$x_{\min}, x_{\max} \in [a, b]$ with $x < f(x)$ on $[a, x_{\min})$ and $f(x) < x$ on
$(x_{\max}, b]$. -/
theorem exists_least_greatest_fixedPt_Icc {f : α → α} {a b : α} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hmaps : MapsTo f (Icc a b) (Icc a b)) :
    ∃ xmin xmax : α,
      IsLeast (fixedPoints f ∩ Icc a b) xmin ∧
      IsGreatest (fixedPoints f ∩ Icc a b) xmax ∧
      (∀ x ∈ Ico a xmin, x < f x) ∧
      (∀ x ∈ Ioc xmax b, f x < x) :=
  ⟨minFixedPtIcc f a b, maxFixedPtIcc f a b, isLeast_minFixedPtIcc hab hf hmaps,
    isGreatest_maxFixedPtIcc hab hf hmaps,
    fun _ hx ↦ lt_apply_of_mem_Ico_minFixedPtIcc hab hf hmaps hx,
    fun _ hx ↦ apply_lt_of_mem_Ioc_maxFixedPtIcc hab hf hmaps hx⟩

/-- Dual fixed-point forcing for self-covering intervals: if $f$ is continuous on $[a, b]$ and
$[a, b] \xrightarrow{f} [a, b]$, then $f$ admits a fixed point in $[a, b]$. -/
theorem IntervalCovers.exists_isFixedPt_mem_Icc {f : α → α} {a b : α}
    (hf : ContinuousOn f (Icc a b)) (hcov : IntervalCovers f a b a b) :
    ∃ x ∈ Icc a b, IsFixedPt f x :=
  exists_mem_Icc_isFixedPt_of_surjOn hf hcov.le_left hcov.subset_image

/-- If $f$ is continuous on $[a, b]$ and $[a, b] \xrightarrow{f} [a, b]$, then
$\mathrm{Fix}(f) \cap [a, b]$ is nonempty. -/
theorem IntervalCovers.nonempty_fixedPoints_inter_Icc {f : α → α} {a b : α}
    (hf : ContinuousOn f (Icc a b)) (hcov : IntervalCovers f a b a b) :
    (fixedPoints f ∩ Icc a b).Nonempty := by
  obtain ⟨x, hx, hfx⟩ := hcov.exists_isFixedPt_mem_Icc hf
  exact ⟨x, hfx, hx⟩

end FixedPointDuality

section ItineraryForcing

variable {α : Type*} [ConditionallyCompleteLinearOrder α] [DenselyOrdered α]
  [TopologicalSpace α] [OrderTopology α]

/-- **Finite covering-chain pullback theorem**: along a finite chain of closed intervals
$[a_0, b_0] \xrightarrow{f} [a_1, b_1] \xrightarrow{f} \dots \xrightarrow{f} [a_n, b_n]$ on which
$f$ is continuous at each step $0 \le k < n$, there exists a compact subinterval
$[u, v] \subseteq [a_0, b_0]$ ($u < v$ whenever $a_n < b_n$) such that
$f^{[k]}([u, v]) \subseteq [a_k, b_k]$ for all $0 \le k \le n$ and
$f^{[n]}([u, v]) = [a_n, b_n]$. -/
theorem exists_subinterval_of_chain_intervalCovers {f : α → α} {n : ℕ} {a b : ℕ → α}
    (hab₀ : a 0 ≤ b 0) (hcont : ∀ k < n, ContinuousOn f (Icc (a k) (b k)))
    (hcov : ∀ k < n, IntervalCovers f (a k) (b k) (a (k + 1)) (b (k + 1))) :
    ∃ u v : α, a 0 ≤ u ∧ u ≤ v ∧ v ≤ b 0 ∧ (a n < b n → u < v) ∧
      (∀ k ≤ n, f^[k] '' Icc u v ⊆ Icc (a k) (b k)) ∧
      f^[n] '' Icc u v = Icc (a n) (b n) := by
  induction n generalizing a b with
  | zero =>
    refine ⟨a 0, b 0, le_rfl, hab₀, le_rfl, id, ?_, image_id _⟩
    intro k hk
    rcases Nat.le_zero.mp hk with rfl
    simp
  | succ n ih =>
    have h0 : 0 < n + 1 := Nat.zero_lt_succ n
    have hab₁ : a 1 ≤ b 1 := (hcov 0 h0).le_right
    obtain ⟨u₁, v₁, hu₁, hu₁v₁, hv₁, hlt₁, hsub₁, heq₁⟩ :=
      ih (a := fun k ↦ a (k + 1)) (b := fun k ↦ b (k + 1)) hab₁
        (fun k hk ↦ hcont (k + 1) (Nat.add_lt_add_right hk 1))
        (fun k hk ↦ hcov (k + 1) (Nat.add_lt_add_right hk 1))
    have hcov₀ : IntervalCovers f (a 0) (b 0) u₁ v₁ :=
      (hcov 0 h0).mono_right hu₁ hv₁ hu₁v₁
    obtain ⟨u, v, hu, huv, hv, hlt₀, heq₀, _⟩ :=
      hcov₀.exists_exact_subinterval (hcont 0 h0)
    refine ⟨u, v, hu, huv, hv, fun hlt ↦ hlt₀ (hlt₁ hlt), ?_, ?_⟩
    · intro k hk
      rcases k with _ | k
      · simpa only [Function.iterate_zero, image_id] using Icc_subset_Icc hu hv
      · rw [Function.iterate_succ, image_comp, heq₀]
        exact hsub₁ k (Nat.le_of_succ_le_succ hk)
    · rw [Function.iterate_succ, image_comp, heq₀, heq₁]

/-- **Periodic covering-cycle theorem**: if $n \ge 1$ and
$[a_0, b_0] \xrightarrow{f} [a_1, b_1] \xrightarrow{f} \dots \xrightarrow{f} [a_n, b_n]$ with
$(a_n, b_n) = (a_0, b_0)$ and $f$ continuous on $[a_k, b_k]$ for each $0 \le k < n$, then there
exists an $n$-periodic point $x \in [a_0, b_0]$ ($f^{[n]}(x) = x$) satisfying
$f^{[k]}(x) \in [a_k, b_k]$ for every $0 \le k < n$. -/
theorem exists_periodic_orbit_of_cycle_intervalCovers {f : α → α} {n : ℕ} {a b : ℕ → α}
    (hn : 1 ≤ n) (hcont : ∀ k < n, ContinuousOn f (Icc (a k) (b k)))
    (hcov : ∀ k < n, IntervalCovers f (a k) (b k) (a (k + 1)) (b (k + 1)))
    (ha : a n = a 0) (hb : b n = b 0) :
    ∃ x ∈ Icc (a 0) (b 0), IsPeriodicPt f n x ∧ ∀ k < n, f^[k] x ∈ Icc (a k) (b k) := by
  have hab₀ : a 0 ≤ b 0 := (hcov 0 hn).le_left
  obtain ⟨u, v, hu, huv, hv, _, hsub, heq⟩ :=
    exists_subinterval_of_chain_intervalCovers hab₀ hcont hcov
  have hiter_cont : ∀ k ≤ n, ContinuousOn (f^[k]) (Icc u v) := by
    intro k hk
    induction k with
    | zero => exact continuousOn_id
    | succ k ihk =>
      have hk_lt : k < n := Nat.lt_of_succ_le hk
      rw [Function.iterate_succ']
      exact (hcont k hk_lt).comp (ihk hk_lt.le) (mapsTo_iff_image_subset.mpr (hsub k hk_lt.le))
  have hcov_n : IntervalCovers (f^[n]) u v u v := by
    refine ⟨huv, huv, (Icc_subset_Icc hu hv).trans ?_⟩
    rw [← ha, ← hb, ← heq]
  obtain ⟨x, hx, hfx⟩ := hcov_n.exists_isFixedPt_mem_Icc (hiter_cont n le_rfl)
  exact ⟨x, Icc_subset_Icc hu hv hx, hfx,
    fun k hk ↦ hsub k hk.le (mem_image_of_mem _ hx)⟩

/-- **Infinite itinerary forcing theorem**: given an infinite covering sequence
$[a_0, b_0] \xrightarrow{f} [a_1, b_1] \xrightarrow{f} [a_2, b_2] \xrightarrow{f} \dots$ such
that $f$ is continuous on $[a_k, b_k]$ for every $k \in \mathbb{N}$, there exists a point
$x \in [a_0, b_0]$ whose forward orbit realizes the entire itinerary: $f^{[k]}(x) \in [a_k, b_k]$
for all $k \in \mathbb{N}$. -/
theorem exists_infinite_itinerary_of_intervalCovers {f : α → α} {a b : ℕ → α}
    (hcont : ∀ k : ℕ, ContinuousOn f (Icc (a k) (b k)))
    (hcov : ∀ k : ℕ, IntervalCovers f (a k) (b k) (a (k + 1)) (b (k + 1))) :
    ∃ x ∈ Icc (a 0) (b 0), ∀ k : ℕ, f^[k] x ∈ Icc (a k) (b k) := by
  let E : ℕ → Set α :=
    fun n ↦ {x ∈ Icc (a 0) (b 0) | ∀ k ≤ n, f^[k] x ∈ Icc (a k) (b k)}
  have hE0 : E 0 = Icc (a 0) (b 0) := by
    ext x
    simp [E]
  have hanti : ∀ n : ℕ, E (n + 1) ⊆ E n :=
    fun _ _ hx ↦ ⟨hx.1, fun k hk ↦ hx.2 k (Nat.le_succ_of_le hk)⟩
  have hne : ∀ n : ℕ, (E n).Nonempty := by
    intro n
    obtain ⟨u, v, hu, huv, hv, _, hsub, _⟩ :=
      exists_subinterval_of_chain_intervalCovers (n := n) (hcov 0).le_left
        (fun k _ ↦ hcont k) (fun k _ ↦ hcov k)
    have hu_mem : u ∈ Icc u v := left_mem_Icc.mpr huv
    exact ⟨u, Icc_subset_Icc hu hv hu_mem, fun k hk ↦ hsub k hk (mem_image_of_mem _ hu_mem)⟩
  have hcl_cont : ∀ n : ℕ, IsClosed (E n) ∧ ContinuousOn (f^[n]) (E n) := by
    intro n
    induction n with
    | zero =>
      rw [hE0]
      exact ⟨isClosed_Icc, continuousOn_id⟩
    | succ n ih =>
      have hfn1 : ContinuousOn (f^[n + 1]) (E n) := by
        rw [Function.iterate_succ']
        exact (hcont n).comp ih.2 fun x hx ↦ hx.2 n le_rfl
      have hEn1 : E (n + 1) = E n ∩ (f^[n + 1]) ⁻¹' Icc (a (n + 1)) (b (n + 1)) := by
        ext x
        simp only [E, mem_ofPred_eq, mem_inter_iff, mem_preimage, Nat.le_succ_iff]
        grind
      rw [hEn1]
      exact ⟨hfn1.preimage_isClosed_of_isClosed ih.1 isClosed_Icc, hfn1.mono inter_subset_left⟩
  obtain ⟨x, hx⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed E hanti hne
      (hE0 ▸ isCompact_Icc) fun n ↦ (hcl_cont n).1
  rw [mem_iInter] at hx
  exact ⟨x, (hx 0).1, fun k ↦ (hx k).2 k le_rfl⟩

end ItineraryForcing

section ConcreteWitnesses

/-- On $\mathbb{R}$, the expanding map $x \mapsto 2x$ satisfies $[0, 1] \xrightarrow{f} [0, 1]$. -/
theorem intervalCovers_mul_two_zero_one :
    IntervalCovers (fun x : ℝ ↦ 2 * x) 0 1 0 1 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rintro y ⟨hy0, hy1⟩
  exact ⟨y / 2, ⟨by linarith, by linarith⟩, by ring⟩

/-- On $\mathbb{R}$, the expanding map $x \mapsto 2x$ satisfies $[0, 1] \xrightarrow{f} [0, 2]$. -/
theorem intervalCovers_mul_two_zero_two :
    IntervalCovers (fun x : ℝ ↦ 2 * x) 0 1 0 2 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rintro y ⟨hy0, hy2⟩
  exact ⟨y / 2, ⟨by linarith, by linarith⟩, by ring⟩

/-- On $\mathbb{R}$, the contraction $x \mapsto x / 2$ maps $[0, 1]$ into $[0, 1]$. -/
theorem mapsTo_div_two_zero_one :
    MapsTo (fun x : ℝ ↦ x / 2) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
  rintro x ⟨hx0, hx1⟩
  exact ⟨by linarith, by linarith⟩

/-- On $\mathbb{R}$, the contraction $x \mapsto x / 2$ does not $[0, 1]$-cover $[0, 1]$. -/
theorem not_intervalCovers_div_two_zero_one :
    ¬ IntervalCovers (fun x : ℝ ↦ x / 2) 0 1 0 1 := by
  intro hcov
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨x, ⟨_, hx1⟩, hxEq⟩ := hcov.subset_image h1
  linarith

/-- Discontinuous step map $h : \mathbb{R} \to \mathbb{R}$ sending $x \le 1 / 2$ to $1$ and
$x > 1 / 2$ to $0$, witnessing the necessity of continuity in one-dimensional fixed-point theorems
on $[0, 1]$. -/
noncomputable def discontinuousStepWitness : ℝ → ℝ :=
  fun x ↦ if x ≤ 1 / 2 then 1 else 0

/-- Definitional unfolding of `Dynamics.discontinuousStepWitness`. -/
lemma discontinuousStepWitness_def :
    discontinuousStepWitness = fun x : ℝ ↦ if x ≤ 1 / 2 then 1 else 0 :=
  rfl

/-- Pointwise formula for `Dynamics.discontinuousStepWitness`. -/
lemma discontinuousStepWitness_apply (x : ℝ) :
    discontinuousStepWitness x = if x ≤ 1 / 2 then 1 else 0 :=
  rfl

/-- Evaluation of `Dynamics.discontinuousStepWitness` on $(-\infty, 1 / 2]$. -/
@[grind =]
lemma discontinuousStepWitness_of_le {x : ℝ} (hx : x ≤ 1 / 2) :
    discontinuousStepWitness x = 1 :=
  ite_eq_left_iff.mpr fun h ↦ (h hx).elim

/-- Evaluation of `Dynamics.discontinuousStepWitness` on $(1 / 2, \infty)$. -/
@[grind =]
lemma discontinuousStepWitness_of_gt {x : ℝ} (hx : 1 / 2 < x) :
    discontinuousStepWitness x = 0 :=
  ite_eq_right_iff.mpr fun h ↦ (hx.not_ge h).elim

/-- Evaluation of `Dynamics.discontinuousStepWitness` at $0$. -/
@[simp, grind =]
lemma discontinuousStepWitness_zero : discontinuousStepWitness 0 = 1 :=
  discontinuousStepWitness_of_le (by norm_num)

/-- Evaluation of `Dynamics.discontinuousStepWitness` at $1$. -/
@[simp, grind =]
lemma discontinuousStepWitness_one : discontinuousStepWitness 1 = 0 :=
  discontinuousStepWitness_of_gt (by norm_num)

/-- The step map `Dynamics.discontinuousStepWitness` maps $[0, 1]$ into $[0, 1]$. -/
theorem mapsTo_discontinuousStepWitness_Icc :
    MapsTo discontinuousStepWitness (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
  intro x _
  rcases le_or_gt x (1 / 2) with hx | hx
  · rw [discontinuousStepWitness_of_le hx]
    norm_num
  · rw [discontinuousStepWitness_of_gt hx]
    norm_num

/-- The image of $[0, 1]$ under `Dynamics.discontinuousStepWitness` is contained in $[0, 1]$. -/
theorem image_discontinuousStepWitness_Icc_subset :
    discontinuousStepWitness '' Icc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 :=
  mapsTo_iff_image_subset.mp mapsTo_discontinuousStepWitness_Icc

/-- Despite mapping $[0, 1]$ into $[0, 1]$, `Dynamics.discontinuousStepWitness` has no fixed
points in $[0, 1]$. -/
theorem fixedPoints_discontinuousStepWitness_inter_Icc_eq_empty :
    fixedPoints discontinuousStepWitness ∩ Icc (0 : ℝ) 1 = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr ?_
  rintro x ⟨hfx, _⟩
  change discontinuousStepWitness x = x at hfx
  rcases le_or_gt x (1 / 2) with hx | hx
  · rw [discontinuousStepWitness_of_le hx] at hfx
    linarith
  · rw [discontinuousStepWitness_of_gt hx] at hfx
    linarith

/-- Consequently, `Dynamics.discontinuousStepWitness` is not continuous on $[0, 1]$. -/
theorem not_continuousOn_discontinuousStepWitness_Icc :
    ¬ ContinuousOn discontinuousStepWitness (Icc (0 : ℝ) 1) := by
  intro hf
  have hne :=
    nonempty_fixedPoints_inter_Icc_of_mapsTo (by norm_num : (0 : ℝ) ≤ 1) hf
      mapsTo_discontinuousStepWitness_Icc
  rw [fixedPoints_discontinuousStepWitness_inter_Icc_eq_empty] at hne
  exact not_nonempty_empty hne

/-- Non-degenerate `[Nontrivial]` positive witness for `Dynamics.CoversInterval` on
$\mathbb{R}$. -/
theorem exists_coversInterval_real :
    ∃ (f : ℝ → ℝ) (I J : Set ℝ), I.Nontrivial ∧ J.Nontrivial ∧ CoversInterval f I J :=
  ⟨fun x ↦ 2 * x, Icc 0 1, Icc 0 2,
    ⟨0, by norm_num, 1, by norm_num, by norm_num⟩,
    ⟨0, by norm_num, 2, by norm_num, by norm_num⟩,
    intervalCovers_mul_two_zero_two.coversInterval⟩

/-- Non-degenerate `[Nontrivial]` negative witness for `Dynamics.CoversInterval` on
$\mathbb{R}$. -/
theorem exists_not_coversInterval_real :
    ∃ (f : ℝ → ℝ) (I J : Set ℝ),
      I.Nontrivial ∧ J.Nontrivial ∧ ¬ CoversInterval f I J := by
  refine ⟨fun x ↦ x / 2, Icc 0 1, Icc 0 1,
    ⟨0, by norm_num, 1, by norm_num, by norm_num⟩,
    ⟨0, by norm_num, 1, by norm_num, by norm_num⟩, ?_⟩
  intro hcov
  exact not_intervalCovers_div_two_zero_one ⟨by norm_num, by norm_num, hcov⟩

/-- Non-degenerate `[Nontrivial]` positive witness for `Dynamics.IntervalCovers` on
$\mathbb{R}$. -/
theorem exists_intervalCovers_real :
    ∃ (f : ℝ → ℝ) (a b c d : ℝ), a < b ∧ c < d ∧ IntervalCovers f a b c d :=
  ⟨fun x ↦ 2 * x, 0, 1, 0, 2, by norm_num, by norm_num, intervalCovers_mul_two_zero_two⟩

/-- Non-degenerate `[Nontrivial]` negative witness for `Dynamics.IntervalCovers` on
$\mathbb{R}$. -/
theorem exists_not_intervalCovers_real :
    ∃ (f : ℝ → ℝ) (a b c d : ℝ), a < b ∧ c < d ∧ ¬ IntervalCovers f a b c d :=
  ⟨fun x ↦ x / 2, 0, 1, 0, 1, by norm_num, by norm_num, not_intervalCovers_div_two_zero_one⟩

end ConcreteWitnesses

end Dynamics
