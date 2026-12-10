/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import PaperLib.Dynamics.Minimal.StrictlyAI
public import Mathlib.Topology.ExtremallyDisconnected
import Mathlib.Algebra.Group.Shrink
import Mathlib.Topology.Algebra.Semigroup
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Order.Compact

/-!
# Relative equicontinuity in a minimal left ideal

The common domain is a minimal left ideal of the ultrafilter semigroup. A point of
the ideal acts by a continuous right translation. We make no continuity assumption
on left translations.

For a factor relation `E`, consider the graphs of right translations by elements
fixing the distinguished point in that factor. On these graphs one can move either
end of a pair. Intersecting closures of invariant diagonal neighborhoods, restricted
to the graphs, gives `Near`. The relation `Cut` also allows the second coordinate to
move inside a fiber of the observation `F`. If the graphs cover the observed fibers
after taking limits, this is a closed equivalence relation.

* `FiberRelation.strict` uses Baire category on a minimal right orbit to rule out
  a stationary refinement in the presence of a distinguishing family of open tests.
* `FiberRelation.separate` supplies invariant neighborhoods of the relative diagonal.
* `isometric_of_control` constructs a continuous invariant fiber metric.
* `exists_model` realizes the required ideal over a given distal point.

## References

* R. Ellis, *The Veech structure theorem*, Trans. Amer. Math. Soc. 186 (1973), 203–218.
* J. de Vries, *Elements of Topological Dynamics*, Kluwer, 1993, Chapter VI.
-/

public section

open Set Function TopologicalSpace MulAction
open scoped Topology Pointwise

noncomputable section

universe u v

namespace PaperLib.Veech

/-- The properties of a minimal left ideal used in the pair argument. -/
class MinimalIdeal (M : Type u) [Semigroup M] [TopologicalSpace M] where
  /-- The distinguished idempotent, a right identity on the ideal. -/
  base : M
  right (p : M) : p * base = p
  solve (p : M) : ∃ t : M, t * p = base
  cont (p : M) : Continuous (· * p)
  close {A : Set (M × M)}
    (ha : ∀ a b, (a, b) ∈ A → ∃ h, a * h = b ∧ ∀ t, (t, t * h) ∈ A) :
    ∀ t a b, (a, b) ∈ closure A → (t * a, t * b) ∈ closure A

open MinimalIdeal

variable {M : Type u} [TopologicalSpace M] [Semigroup M]
  [MinimalIdeal M]

@[simp] theorem mul_base (p : M) : p * base = p := MinimalIdeal.right p

private theorem cancel_right {a b p : M} (h : a * p = b * p) : a = b := by
  obtain ⟨t, ht⟩ := MinimalIdeal.solve p
  obtain ⟨s, hs⟩ := MinimalIdeal.solve t
  have hs' : s = base * p := by
    calc
      _ = s * (t * p) := by rw [ht, mul_base]
      _ = _ := by rw [← mul_assoc, hs]
  have he (z : M) : z * p * t = z := by
    rw [show z * p = z * s by rw [hs', ← mul_assoc, mul_base], mul_assoc, hs, mul_base]
  exact (he a).symm.trans ((congrArg (· * t) h).trans (he b))

theorem undo {t p : M} (ht : t * p = base) (a : M) : a * p * t = a := by
  apply cancel_right (p := p)
  rw [mul_assoc (a * p), ht, mul_base]

/-- A closed equivalence relation stable under all left translations. -/
structure FiberRelation (M : Type u) [TopologicalSpace M] [Semigroup M] extends Setoid M where
  closed : IsClosed {z : M × M | r z.1 z.2}
  left : ∀ t, ∀ ⦃a b⦄, r a b → r (t * a) (t * b)

namespace FiberRelation

variable (E : FiberRelation M) {a b c h : M}

omit [MinimalIdeal M] in
private theorem refl (a : M) : E.r a a := E.iseqv.refl a
omit [MinimalIdeal M] in
private theorem symm (hab : E.r a b) : E.r b a := E.iseqv.symm hab
omit [MinimalIdeal M] in
private theorem trans (hab : E.r a b) (hbc : E.r b c) : E.r a c := E.iseqv.trans hab hbc

/-- Stabilizer of the distinguished class. -/
@[expose] def stab (h : M) : Prop := E.r base h

theorem stab.mul (hh : E.stab h) (p : M) : E.r p (p * h) := by
  simpa using E.left p hh

theorem stab.of_mul (hh : E.r a b) (ht : c * a = base) : E.stab (c * b) := by
  unfold FiberRelation.stab
  rw [← ht]
  exact E.left c hh

private theorem stab.inv (hh : E.stab h) (ht : c * h = base) : E.stab c := by
  have e := E.left c hh
  rw [mul_base, ht] at e
  exact E.symm e

/-- Pairs lying on one of the right translation graphs. -/
@[expose] def graphs : Set (M × M) := {z | ∃ h, E.stab h ∧ z.1 * h = z.2}

theorem graph {p : M} (hh : E.stab h) : (p, p * h) ∈ E.graphs := ⟨h, hh, rfl⟩

private theorem diag (p : M) : (p, p) ∈ E.graphs := ⟨base, E.refl _, mul_base p⟩

private theorem graphs_rel (hz : (a, b) ∈ E.graphs) : E.r a b := by
  obtain ⟨h, hh, he⟩ := hz
  rw [← show a * h = b from he]
  exact stab.mul E hh a

private theorem graphs_symm (hz : (a, b) ∈ E.graphs) : (b, a) ∈ E.graphs := by
  obtain ⟨h, hh, he⟩ := hz
  obtain ⟨t, ht⟩ := MinimalIdeal.solve h
  exact ⟨t, stab.inv E hh ht, by change b * t = a; rw [← show a * h = b from he, undo ht]⟩

private theorem graphs_trans (hab : (a, b) ∈ E.graphs) (hbc : (b, c) ∈ E.graphs) :
    (a, c) ∈ E.graphs := by
  obtain ⟨h, hh, e⟩ := hab
  obtain ⟨k, hk, f⟩ := hbc
  exact ⟨h * k, E.trans hh (stab.mul E hk h), by
    change a * _ = c
    rw [← mul_assoc, show a * h = b from e]
    exact f⟩

/-- Simultaneous left multiplication preserves a closed invariant set. -/
@[expose] def Stable (C : Set (M × M)) : Prop :=
  ∀ t a b : M, (a, b) ∈ C → (t * a, t * b) ∈ C

/-- The regionally proximal relation, using only the translation graphs. -/
def Near (a b : M) : Prop :=
  ∀ U : Set (M × M), IsOpen U → Stable Uᶜ → (∀ t, (t, t) ∈ U) →
    (a, b) ∈ closure (E.graphs ∩ U)

theorem near_refl (a : M) : E.Near a a :=
  fun _ _ _ hu ↦ subset_closure ⟨E.diag a, hu a⟩

private theorem near_closed : IsClosed {z : M × M | E.Near z.1 z.2} := by
  apply isClosed_of_closure_subset
  intro p hp U ho hs hd
  exact closure_minimal (s := {z : M × M | E.Near z.1 z.2})
    (t := closure (E.graphs ∩ U)) (fun _ h ↦ h U ho hs hd) isClosed_closure hp

private theorem near_graphs (hab : E.Near a b) : (a, b) ∈ closure E.graphs := by
  simpa using hab univ isOpen_univ (by intro _ _ _ h; exact h.elim) (fun _ ↦ mem_univ _)

private theorem near_rel (hab : E.Near a b) : E.r a b :=
  closure_minimal (fun _ hz ↦ E.graphs_rel hz) E.closed (E.near_graphs hab)

private theorem near_symm (hab : E.Near a b) : E.Near b a := by
  intro U ho hs hd
  have h := hab _ (ho.preimage continuous_swap) (fun t x y h ↦ hs t y x h) hd
  exact (show MapsTo Prod.swap (E.graphs ∩ Prod.swap ⁻¹' U) (E.graphs ∩ U) from
    fun z hz ↦ ⟨E.graphs_symm hz.1, hz.2⟩).closure continuous_swap h

private theorem near_right (hab : E.Near a b) (hh : E.stab h) : E.Near (a * h) (b * h) := by
  intro U ho hs hd
  let f : M × M → M × M := fun z ↦ (z.1 * h, z.2 * h)
  have hf : Continuous f :=
    ((MinimalIdeal.cont h).comp continuous_fst).prodMk ((MinimalIdeal.cont h).comp continuous_snd)
  have hst : Stable (f ⁻¹' U)ᶜ := by
    intro t x y hxy
    change (t * x * h, t * y * h) ∈ Uᶜ
    rw [mul_assoc, mul_assoc]
    exact hs t _ _ hxy
  refine MapsTo.closure (f := f) ?_ hf (hab _ (ho.preimage hf) hst fun t ↦ hd _)
  exact fun z hz ↦ ⟨E.graphs_trans (E.graphs_symm (E.graph hh))
    (E.graphs_trans hz.1 (E.graph hh)), hz.2⟩

private theorem stable_closure {U : Set (M × M)} (hs : Stable Uᶜ) :
    Stable (closure (E.graphs ∩ U)) := by
  apply MinimalIdeal.close
  rintro p q ⟨⟨h, hh, he⟩, hu⟩
  change p * h = q at he
  subst q
  refine ⟨h, rfl, fun t ↦ ⟨E.graph hh, ?_⟩⟩
  obtain ⟨s, hst⟩ := MinimalIdeal.solve t
  by_contra hn
  have hk := hs (p * s) t (t * h) hn
  rw [← mul_assoc (p * s), mul_assoc p s t, hst, mul_base] at hk
  exact hk hu

private theorem near_left (hab : E.Near a b) (p : M) : E.Near (p * a) (p * b) :=
  fun _ ho hs hd ↦ E.stable_closure hs p a b (hab _ ho hs hd)

private theorem step_near (hab : E.Near a b) (hd : (a, c) ∈ E.graphs)
    {U : Set (M × M)} (ho : IsOpen U) (hs : Stable Uᶜ) (hu : (c, a) ∈ U) :
    (c, b) ∈ closure (E.graphs ∩ U) := by
  obtain ⟨k, hk, he⟩ := hd
  change a * k = c at he
  subst c
  let f : M × M → M × M := fun z ↦ (z.1 * k, z.2)
  have hf : Continuous f := ((MinimalIdeal.cont k).comp continuous_fst).prodMk continuous_snd
  have hst : Stable (f ⁻¹' U)ᶜ := by
    intro t x y hxy
    change (t * x * k, t * y) ∈ Uᶜ
    rw [mul_assoc]
    exact hs t _ _ hxy
  have hdiag : ∀ t, (t, t) ∈ f ⁻¹' U := by
    intro t
    by_contra ht
    obtain ⟨s, hs'⟩ := MinimalIdeal.solve t
    have h' := hst (a * s) t t ht
    rw [mul_assoc, hs', mul_base] at h'
    exact h' hu
  refine MapsTo.closure (f := f) ?_ hf (hab _ (ho.preimage hf) hst hdiag)
  exact fun _ hz ↦ ⟨E.graphs_trans (E.graphs_symm (E.graph hk)) hz.1, hz.2⟩

private theorem near_shift (hh : E.Near base h) (hab : E.Near a b) : E.Near a (b * h) := by
  intro U ho hs hd
  let f : M × M → M × M := fun z ↦ (z.1, z.2 * h)
  have hf : Continuous f := continuous_fst.prodMk ((MinimalIdeal.cont h).comp continuous_snd)
  change (a, b) ∈ f ⁻¹' closure (E.graphs ∩ U)
  refine closure_minimal ?_ (isClosed_closure.preimage hf) (hab U ho hs hd)
  rintro ⟨x, y⟩ ⟨hg, hu⟩
  have hn := E.near_left hh y
  rw [mul_base] at hn
  exact E.step_near hn (E.graphs_symm hg) ho hs hu

private theorem near_trans (hab : E.Near a b) (hbc : E.Near b c)
    (hb : base * b = b) (hc : base * c = c) : E.Near a c := by
  obtain ⟨t, ht⟩ := MinimalIdeal.solve b
  have hn := E.near_left hbc t
  rw [ht] at hn
  have he : b * t = base := by simpa only [hb] using undo ht (base : M)
  simpa only [← mul_assoc, he, hc] using E.near_shift hn hab

/-- A closed invariant barrier around pairs which are not near. -/
private theorem barrier (U : Set (M × M)) (ho : IsOpen U) (hs : Stable Uᶜ)
    (hd : ∀ t, (t, t) ∈ U) (hn : E.Near (base * a) (base * b))
    (hV : (a, b) ∈ closure (E.graphs ∩ (closure (E.graphs ∩ U))ᶜ)) : False := by
  let V := (closure (E.graphs ∩ U))ᶜ
  have st : Stable Vᶜ := by simpa [V] using E.stable_closure hs
  have hp := E.stable_closure st base a b hV
  obtain ⟨s, ht⟩ := MinimalIdeal.solve (base * b)
  have hn' := E.near_left (E.near_symm hn) s
  rw [ht] at hn'
  let k := s * (base * a)
  let f : M × M → M × M := fun z ↦ (z.1, z.2 * k)
  have hf : Continuous f := continuous_fst.prodMk ((MinimalIdeal.cont k).comp continuous_snd)
  have hnot : (base * a, base * b) ∈ f ⁻¹' Uᶜ := by
    refine closure_minimal ?_ (ho.isClosed_compl.preimage hf) hp
    rintro ⟨x, y⟩ ⟨hxy, hv⟩ hy
    have hn'' : E.Near (y * k) y := by
      have he := E.near_left hn' y
      rw [mul_base] at he
      exact E.near_symm he
    exact hv (E.step_near hn'' (E.graphs_trans
      (E.graphs_symm (E.graph (show E.stab k from E.near_rel hn'))) (E.graphs_symm hxy)) ho hs hy)
  have he : base * b * s = base := by
    simpa only [← mul_assoc, mul_base] using undo ht (base : M)
  change (base * a, base * b * (s * (base * a))) ∈ Uᶜ at hnot
  rw [← mul_assoc (base * b), he, ← mul_assoc, mul_base] at hnot
  exact hnot (hd _)

private theorem near_of_project (hg : (a, b) ∈ closure E.graphs)
    (hn : E.Near (base * a) (base * b)) : E.Near a b := by
  intro U ho hs hd
  by_contra h
  apply E.barrier U ho hs hd hn
  apply mem_closure_iff.mpr
  intro O hO hm
  obtain ⟨z, ⟨hz, hv⟩, hzg⟩ :=
    mem_closure_iff.mp hg _ (hO.inter isClosed_closure.isOpen_compl) ⟨hm, h⟩
  exact ⟨z, hz, hzg, hv⟩

/-- Translate two reduced points to one another while fixing their images. -/
private theorem align (F : FiberRelation M) (hab : E.r a b) (hf : F.r a b)
    (ha : base * a = a) (hb : base * b = b) :
    ∃ k, E.stab k ∧ F.stab k ∧ a * k = b := by
  obtain ⟨s, hs⟩ := MinimalIdeal.solve a
  refine ⟨s * b, stab.of_mul E hab hs, stab.of_mul F hf hs, ?_⟩
  rw [← mul_assoc, show a * s = base by simpa only [ha] using undo hs (base : M), hb]

variable (F : FiberRelation M)

/-- Every fiber is covered by limits of the right translation graphs after projection. -/
@[expose] def Covered : Prop :=
  ∀ ⦃a b⦄, E.r a b → ∃ r, (a, r) ∈ closure E.graphs ∧ F.r r b

/-- Identify near pairs modulo the fibers of the observation. -/
@[expose] def Cut (a b : M) : Prop := E.r a b ∧ ∃ r, E.Near a r ∧ F.r r b

private theorem closure_graphs_rel (h : (a, b) ∈ closure E.graphs) : E.r a b :=
  closure_minimal (fun _ hz ↦ E.graphs_rel hz) E.closed h

theorem reduced (p : M) : base * (base * p) = base * p := by rw [← mul_assoc, mul_base]

private theorem map_graphs {k : M} (hk : E.stab k) {p q : M} (h : (p, q) ∈ closure E.graphs) :
    (p, q * k) ∈ closure E.graphs := by
  let f : M × M → M × M := fun z ↦ (z.1, z.2 * k)
  exact MapsTo.closure (f := f) (fun _ h' ↦ E.graphs_trans h' (E.graph hk))
    (continuous_fst.prodMk ((MinimalIdeal.cont k).comp continuous_snd)) h

theorem cut_iff (cov : E.Covered F) (hab : E.r a b) :
    E.Cut F a b ↔ ∃ k, E.stab k ∧ F.stab k ∧ E.Near (base * a) (base * b * k) := by
  constructor
  · rintro ⟨-, r, hn, hf⟩
    obtain ⟨k, hk, hf', he⟩ := E.align F (E.left base (E.trans (E.symm hab) (E.near_rel hn)))
      (F.left base (F.symm hf)) (reduced b) (reduced r)
    exact ⟨k, hk, hf', he.symm ▸ E.near_left hn base⟩
  · rintro ⟨k, hk, hf, hn⟩
    obtain ⟨r, hr, hrb⟩ := cov hab
    obtain ⟨s, hs, hfs, he⟩ := E.align F
      (E.left base (E.trans (E.symm (E.closure_graphs_rel hr)) hab))
      (F.left base hrb) (reduced r) (reduced b)
    refine ⟨hab, r * s * k, E.near_of_project ?_ ?_,
      F.trans (F.symm (stab.mul F hf _)) (F.trans (F.symm (stab.mul F hfs _)) hrb)⟩
    · exact E.map_graphs hk (E.map_graphs hs hr)
    · rwa [← mul_assoc, ← mul_assoc, he]

theorem cut_symm (cov : E.Covered F) (hab : E.Cut F a b) : E.Cut F b a := by
  obtain ⟨k, hk, hf, hn⟩ := (E.cut_iff F cov hab.1).mp hab
  obtain ⟨l, hl⟩ := MinimalIdeal.solve k
  refine (E.cut_iff F cov (E.symm hab.1)).mpr ⟨l, stab.inv E hk hl, stab.inv F hf hl, ?_⟩
  simpa only [undo hl] using E.near_right (E.near_symm hn) (stab.inv E hk hl)

theorem cut_trans (cov : E.Covered F) (hab : E.Cut F a b) (hbc : E.Cut F b c) :
    E.Cut F a c := by
  obtain ⟨k, hk, hf, hn⟩ := (E.cut_iff F cov hab.1).mp hab
  obtain ⟨l, hl, hf', hn'⟩ := (E.cut_iff F cov hbc.1).mp hbc
  refine (E.cut_iff F cov (E.trans hab.1 hbc.1)).mpr
    ⟨l * k, E.trans hl (stab.mul E hk l), F.trans hf' (stab.mul F hf l), ?_⟩
  rw [← mul_assoc]
  apply E.near_trans hn (E.near_right hn' hk) <;> simp only [← mul_assoc, mul_base]

variable [CompactSpace M] [T2Space M]

theorem cut_closed : IsClosed {z : M × M | E.Cut F z.1 z.2} := by
  let A := {z : (M × M) × M | E.Near z.1.1 z.2 ∧ F.r z.2 z.1.2}
  have hc : IsClosed A :=
    (E.near_closed.preimage (continuous_fst.fst.prodMk continuous_snd)).inter
      (F.closed.preimage (continuous_snd.prodMk continuous_fst.snd))
  convert E.closed.inter (hc.isCompact.image continuous_fst).isClosed using 1
  ext ⟨p, q⟩
  exact and_congr_right fun _ ↦ ⟨fun ⟨r, hr⟩ ↦ ⟨((p, q), r), hr, rfl⟩, by
    rintro ⟨⟨z, r⟩, h, hz⟩
    change z = (p, q) at hz
    exact ⟨r, hz ▸ h⟩⟩

/-- Relative refinement under the graph covering hypothesis. -/
@[expose] def refine (cov : E.Covered F) : FiberRelation M where
  r := E.Cut F
  iseqv := ⟨fun p ↦ ⟨E.refl p, p, E.near_refl p, F.refl p⟩, E.cut_symm F cov, E.cut_trans F cov⟩
  closed := E.cut_closed F
  left t _ _ h := by
    obtain ⟨he, r, hn, hf⟩ := h
    exact ⟨E.left t he, t * r, E.near_left hn t, F.left t hf⟩

/-- A compact minimal set for the right stabilizer action. -/
private theorem exists_minimal_right :
    ∃ C : Set M, C.Nonempty ∧ IsClosed C ∧ C ⊆ {p | E.stab p} ∧
      (∀ c ∈ C, ∀ k, E.stab k → c * k ∈ C) ∧
      ∀ U : Set M, IsOpen U → (C ∩ U).Nonempty → ∀ c ∈ C, ∃ k, E.stab k ∧ c * k ∈ U := by
  let H := {p : M | E.stab p}
  let : SMul H M := ⟨fun k p ↦ p * k.val⟩
  have hH : IsClosed H := E.closed.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨C, hsub, hmin⟩ :=
    exists_isMinimalSet_of_isCompact (M := H) (show H.Nonempty from ⟨base, E.refl _⟩)
      hH.isCompact (by rintro k _ ⟨p, hp, rfl⟩; exact E.trans hp (stab.mul E k.property p))
  obtain ⟨hne, hc, hi, hm⟩ := isMinimalSet_iff.mp hmin
  have hc' : ∀ c ∈ C, ∀ k, E.stab k → c * k ∈ C :=
    fun c h k hk ↦ hi ⟨k, hk⟩ ⟨c, h, rfl⟩
  refine ⟨C, hne, hc, hsub, hc', ?_⟩
  rintro U ho ⟨p, hp, hu⟩ c h
  let A := {x : M | ∃ k, E.stab k ∧ c * k = x}
  have he : closure A = C := by
    refine hm (closure_minimal ?_ hc) ⟨c, subset_closure ⟨base, E.refl _, mul_base c⟩⟩
      isClosed_closure ?_
    · rintro _ ⟨k, hk, rfl⟩
      exact hc' c h k hk
    · rintro k _ ⟨q, hq, rfl⟩
      have hs : MapsTo (· * k.val) A A := by
        rintro _ ⟨t, ht, rfl⟩
        exact ⟨t * k.val, E.trans ht (stab.mul E k.property t), (mul_assoc _ _ _).symm⟩
      exact hs.closure (MinimalIdeal.cont _) hq
  obtain ⟨_, hv, k, hk, rfl⟩ := mem_closure_iff.mp (he.symm ▸ hp : p ∈ closure A) U ho hu
  exact ⟨k, hk, hv⟩

omit [CompactSpace M] [T2Space M] in
private theorem dense_test (cov : E.Covered F)
    (hall : ∀ a b, E.r a b → E.Cut F a b) {U : Set (M × M)}
    (ho : IsOpen U) (hs : Stable Uᶜ) (hd : ∀ t, (t, t) ∈ U)
    (hr : ∀ p q k, (p, q) ∈ U → F.stab k → (p, q * k) ∈ U) :
    E.graphs ⊆ closure (E.graphs ∩ U) := by
  rintro ⟨p, q⟩ h
  obtain ⟨k, hk, hf, hn⟩ := (E.cut_iff F cov (E.graphs_rel h)).mp (hall _ _ (E.graphs_rel h))
  obtain ⟨t, ht⟩ := MinimalIdeal.solve k
  let f : M × M → M × M := fun z ↦ (z.1, z.2 * t)
  have hm : MapsTo f (E.graphs ∩ U) (E.graphs ∩ U) :=
    fun z hz ↦ ⟨E.graphs_trans hz.1 (E.graph (stab.inv E hk ht)),
      hr _ _ _ hz.2 (stab.inv F hf ht)⟩
  have hcl := hm.closure (continuous_fst.prodMk ((MinimalIdeal.cont t).comp continuous_snd))
    (hn _ ho hs hd)
  change (base * p, base * q * k * t) ∈ closure (E.graphs ∩ U) at hcl
  rw [undo ht] at hcl
  obtain ⟨l, _, hl⟩ := h
  change p * l = q at hl
  obtain ⟨w, hw⟩ := MinimalIdeal.solve p
  have hh := E.stable_closure hs (p * w) _ _ hcl
  simp only [← mul_assoc, mul_base, ← hl, mul_assoc p w p, hw] at hh
  rwa [hl] at hh

omit [CompactSpace M] [T2Space M] in
private theorem finite_hits {H : Set M} (hH : ∀ k ∈ H, E.stab k)
    {U : Set (M × M)} (ho : IsOpen U) (hd : E.graphs ⊆ closure (E.graphs ∩ U))
    {s : Finset H} : ∃ p q, (p, q) ∈ E.graphs ∧ ∀ k ∈ s, (p, q * k.val) ∈ U := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨base, base, E.diag _, by simp⟩
  | @insert k s _ ih =>
    obtain ⟨p, q, hg, hu⟩ := ih
    obtain ⟨t, ht⟩ := MinimalIdeal.solve k.val
    let O := ⋂ j ∈ s, {z : M × M | (z.1, z.2 * t * j.val) ∈ U}
    have hO : IsOpen O := isOpen_biInter_finset fun j _ ↦ ho.preimage
      (continuous_fst.prodMk (((MinimalIdeal.cont _).comp (MinimalIdeal.cont t)).comp
        continuous_snd))
    have hk := hH k.val k.property
    obtain ⟨⟨a, b⟩, hm, h', hU⟩ := mem_closure_iff.mp
      (hd (E.graphs_trans hg (E.graph hk))) O hO
      (mem_iInter₂.mpr fun j hj ↦ by
        change (p, q * k.val * t * j.val) ∈ U
        rw [undo ht]
        exact hu j hj)
    refine ⟨a, b * t, E.graphs_trans h' (E.graph (stab.inv E hk ht)), ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · rw [mul_assoc, ht, mul_base]
      exact hU
    · exact mem_iInter₂.mp hm j hj'

/-- Baire category on a minimal right orbit rules out a stationary cut. -/
theorem strict (cov : E.Covered F) (U : ℕ → Set (M × M))
    (ho : ∀ n, IsOpen (U n)) (hs : ∀ n, Stable (U n)ᶜ)
    (hd : ∀ n t, (t, t) ∈ U n)
    (hr : ∀ n p q k, (p, q) ∈ U n → F.stab k → (p, q * k) ∈ U n)
    (hsep : ∀ p, (∀ n, (base, p) ∈ U n) → F.stab p)
    (hall : ∀ a b, E.r a b → E.Cut F a b) : ∀ p, E.stab p → F.stab (base * p) := by
  obtain ⟨C, hne, hc, hsub, hi, hm⟩ := E.exists_minimal_right
  let H := {k : M | E.stab k}
  let : CompactSpace C := isCompact_iff_compactSpace.mp hc.isCompact
  let V (n : ℕ) := {c : C | (base, c.val) ∈ U n}
  have hopen (n) : IsOpen (V n) := (ho n).preimage (continuous_const.prodMk continuous_subtype_val)
  have hden (n) : Dense (V n) := by
    apply dense_iff_inter_open.mpr
    rintro O hO ⟨c, hm'⟩
    obtain ⟨W, hw, rfl⟩ := isOpen_induced_iff.mp hO
    let A (k : H) : Set M := (· * k.val) ⁻¹' W
    have hcover : C ⊆ ⋃ k : H, A k := by
      intro x hx
      obtain ⟨k, hk, h⟩ := hm W hw ⟨c, c.property, hm'⟩ x hx
      exact mem_iUnion.mpr ⟨⟨k, hk⟩, h⟩
    obtain ⟨s, hcov⟩ := hc.isCompact.elim_finite_subcover A
      (fun k ↦ hw.preimage (MinimalIdeal.cont k.val)) hcover
    obtain ⟨p, q, hg, ht⟩ := E.finite_hits (s := s) (fun _ h ↦ h) (ho n)
      (E.dense_test F cov hall (ho n) (hs n) (hd n) (hr n))
    obtain ⟨l, hl, he⟩ := hg
    change p * l = q at he
    obtain ⟨t, ht'⟩ := MinimalIdeal.solve c.val
    have hct := hi _ (hi _ c.property _ (stab.inv E (hsub c.property) ht')) l hl
    obtain ⟨k, hk, hmem⟩ := mem_iUnion₂.mp (hcov hct)
    refine ⟨⟨_, hi _ hct k.val k.property⟩, hmem, ?_⟩
    by_contra hn
    have hbad := hs n p _ _ hn
    change (p * base, p * (c.val * t * l * k.val)) ∈ (U n)ᶜ at hbad
    rw [mul_base, ← mul_assoc, ← mul_assoc, ← mul_assoc, undo ht', he] at hbad
    exact hbad (ht k hk)
  obtain ⟨c, hcC⟩ := hne
  have he : ∀ w ∈ C, F.stab w := by
    intro w hw
    have hh : Dense {z : C | F.stab z.val} :=
      (dense_iInter_of_isOpen hopen hden).mono fun z hz ↦ hsep z.val (fun n ↦ mem_iInter.mp hz n)
    have hcl : IsClosed {z : C | F.stab z.val} :=
      F.closed.preimage (continuous_const.prodMk continuous_subtype_val)
    exact (hcl.closure_eq ▸ hh (⟨w, hw⟩ : C) : (⟨w, hw⟩ : C) ∈ {z : C | F.stab z.val})
  intro p hp
  have h1 := he c hcC
  have h2 := he _ (hi c hcC p hp)
  obtain ⟨t, ht⟩ := MinimalIdeal.solve c
  have h3 := F.left t (F.trans (F.symm h1) h2)
  rw [← mul_assoc, ht] at h3
  exact h3

end FiberRelation

end PaperLib.Veech

/-! ### Invariant neighborhoods of the relative diagonal -/

namespace PaperLib.Veech

open MinimalIdeal

/-- Invariance of a relation under simultaneous translations. -/
@[expose] def Invariant (G : Type*) {M : Type*} [SMul G M] (C : Set (M × M)) : Prop :=
  ∀ g : G, ∀ p q : M, (p, q) ∈ C → (g • p, g • q) ∈ C

/-- Compatibility of the ideal with the group action by translations. -/
class IdealAction (G M : Type*) [Group G] [TopologicalSpace M] [Semigroup M] [MulAction G M] where
  smul_mul (g : G) (p q : M) : (g • p) * q = g • (p * q)
  stable {C : Set (M × M)} : IsClosed C → Invariant G C → FiberRelation.Stable C

variable {G : Type v} [Group G] {M : Type u} [TopologicalSpace M] [Semigroup M] [MinimalIdeal M]
  [MulAction G M] [ContinuousConstSMul G M] [IdealAction G M]
namespace FiberRelation

variable (E F : FiberRelation M) {p q : M}

omit [ContinuousConstSMul G M] in
private theorem graph_smul (g : G) (h : (p, q) ∈ E.graphs) : (g • p, g • q) ∈ E.graphs := by
  obtain ⟨k, hk, he⟩ := h
  exact ⟨k, hk, by
    change g • p * k = g • q
    rw [IdealAction.smul_mul, show p * k = q from he]⟩

private theorem inv_closure (G : Type v) [Group G] [MulAction G M] [ContinuousConstSMul G M]
    [IdealAction G M] {U : Set (M × M)} (hs : Stable Uᶜ) :
    Invariant G (closure (E.graphs ∩ U)) := by
  intro g p q h
  refine MapsTo.closure (f := fun z : M × M ↦ (g • z.1, g • z.2)) ?_
    ((continuous_fst.const_smul g).prodMk (continuous_snd.const_smul g)) h
  rintro ⟨a, b⟩ ⟨hg, hu⟩
  refine ⟨E.graph_smul g hg, ?_⟩
  obtain ⟨k, _, he⟩ := hg
  change a * k = b at he
  subst b
  obtain ⟨t, ht⟩ := MinimalIdeal.solve (g • a)
  by_contra hn
  have hn' := hs (a * t) (g • a) (g • (a * k)) hn
  rw [← IdealAction.smul_mul, ← mul_assoc (a * t), mul_assoc a t, ht, mul_base] at hn'
  exact hn' hu

private theorem near_smul (g : G) (h : E.Near p q) : E.Near (g • p) (g • q) :=
  fun _ ho hs hd ↦ E.inv_closure G hs g _ _ (h _ ho hs hd)

/-- Invariance of a factor relation under a group action. -/
@[expose] def Equivariant (G : Type*) [SMul G M] : Prop :=
  ∀ g : G, ∀ ⦃a b⦄, E.r a b → E.r (g • a) (g • b)

variable [CompactSpace M] [T2Space M] in
theorem cut_smul (cov : E.Covered F) (he : E.Equivariant G) (hf : F.Equivariant G) :
    (E.refine F cov).Equivariant G := by
  rintro g p q ⟨h, r, hn, hr⟩
  exact ⟨he g h, g • r, E.near_smul g hn, hf g hr⟩

private theorem avoid (G : Type v) [Group G] [MulAction G M] [ContinuousConstSMul G M]
    [IdealAction G M]
    {K : Set (M × M)} (hc : IsCompact K) (hg : K ⊆ closure E.graphs)
    (hn : ∀ z ∈ K, ¬ E.Near z.1 z.2) :
    ∃ B, K ⊆ B ∧ IsClosed B ∧ Invariant G B ∧ ∀ z ∈ B, ¬ E.Near z.1 z.2 := by
  refine hc.induction_on ⟨∅, Subset.rfl, isClosed_empty, fun _ _ _ h ↦ h.elim,
    fun _ h ↦ h.elim⟩ ?_ ?_ ?_
  · rintro s t hst ⟨B, hb, hB⟩
    exact ⟨B, hst.trans hb, hB⟩
  · rintro s t ⟨A, ha, ca, ia, na⟩ ⟨B, hb, cb, ib, nb⟩
    refine ⟨A ∪ B, union_subset_union ha hb, ca.union cb, ?_, ?_⟩
    · exact fun g p q h ↦ h.imp (ia g p q) (ib g p q)
    · exact fun z h ↦ h.elim (na z) (nb z)
  · intro x hx
    have hnx := hn x hx
    unfold Near at hnx
    simp only [not_forall] at hnx
    obtain ⟨U, ho, hs, hd, hm⟩ := hnx
    let V := (closure (E.graphs ∩ U))ᶜ
    have hV : IsOpen V := isClosed_closure.isOpen_compl
    have hst : Stable Vᶜ := by simpa [V] using E.stable_closure hs
    refine ⟨K ∩ V, inter_mem_nhdsWithin _ (hV.mem_nhds hm),
      closure (E.graphs ∩ V), ?_, isClosed_closure, E.inv_closure G hst, ?_⟩
    · rintro z ⟨hz, hv⟩
      apply mem_closure_iff.mpr
      intro W hw hzw
      obtain ⟨y, ⟨hwy, hvy⟩, hy⟩ := mem_closure_iff.mp (hg hz) _ (hw.inter hV) ⟨hzw, hv⟩
      exact ⟨y, hwy, hy, hvy⟩
    · exact fun _ h hn' ↦ E.barrier U ho hs hd (E.near_left hn' base) h

variable [CompactSpace M] [T2Space M]

/-- In the relative product, the cut has a basis of invariant neighborhoods. -/
theorem separate (cov : E.Covered F) (he : E.Equivariant G) (hf : F.Equivariant G)
    {K : Set (M × M)} (hc : IsClosed K) (hk : ∀ z ∈ K, ¬ E.Cut F z.1 z.2) :
    ∃ L, IsClosed L ∧ Invariant G L ∧ (∀ z ∈ L, ¬ E.Cut F z.1 z.2) ∧
      ∀ p q, E.r p q → (p, q) ∈ K → (p, q) ∈ L := by
  let A := {z : (M × M) × M | z.1 ∈ closure E.graphs ∧ F.r z.1.2 z.2 ∧
    E.r z.1.1 z.2 ∧ (z.1.1, z.2) ∈ K}
  have ca : IsClosed A :=
    (isClosed_closure.preimage continuous_fst).inter
      ((F.closed.preimage (continuous_fst.snd.prodMk continuous_snd)).inter
        ((E.closed.inter hc).preimage (continuous_fst.fst.prodMk continuous_snd)))
  obtain ⟨B, hb, cb, ib, nb⟩ := E.avoid G (ca.isCompact.image continuous_fst)
    (by rintro _ ⟨z, h, rfl⟩; exact h.1) (by
      rintro _ ⟨⟨⟨p, r⟩, q⟩, ⟨_, h, h', h''⟩, rfl⟩ hn
      exact hk (p, q) h'' ⟨h', r, hn, h⟩)
  let C := {z : (M × M) × M | E.r z.1.1 z.1.2 ∧ (z.1.1, z.2) ∈ closure E.graphs ∧
    F.r z.2 z.1.2 ∧ ∀ k, E.stab k → F.stab k → (z.1.1, z.2 * k) ∈ B}
  have cc : IsClosed C := by
    unfold C
    simp only [ofPred_and]
    refine (E.closed.preimage continuous_fst).inter
      ((isClosed_closure.preimage (continuous_fst.fst.prodMk continuous_snd)).inter
        ((F.closed.preimage (continuous_snd.prodMk continuous_fst.snd)).inter ?_))
    apply isClosed_of_closure_subset
    intro z hz k he' hf'
    let D := {w : (M × M) × M | ∀ j, E.stab j → F.stab j → (w.1.1, w.2 * j) ∈ B}
    let f : (M × M) × M → M × M := fun w ↦ (w.1.1, w.2 * k)
    have hcf : Continuous f :=
      continuous_fst.fst.prodMk ((MinimalIdeal.cont k).comp continuous_snd)
    exact closure_minimal (s := D) (t := f ⁻¹' B) (fun _ h ↦ h _ he' hf')
      (cb.preimage hcf) hz
  refine ⟨Prod.fst '' C, (cc.isCompact.image continuous_fst).isClosed, ?_, ?_, ?_⟩
  · rintro g _ _ ⟨⟨⟨p, q⟩, r⟩, ⟨h, h', h'', hB⟩, hEq⟩
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨rfl, rfl⟩ := hEq
    refine ⟨((g • p, g • q), g • r), ⟨he g h, ?_, hf g h'', ?_⟩, rfl⟩
    · exact MapsTo.closure (f := fun z : M × M ↦ (g • z.1, g • z.2))
        (fun _ h ↦ E.graph_smul g h)
        ((continuous_fst.const_smul g).prodMk (continuous_snd.const_smul g)) h'
    · intro k h₁ h₂
      change (g • p, (g • r) * k) ∈ B
      rw [IdealAction.smul_mul]
      exact ib g _ _ (hB k h₁ h₂)
  · rintro _ ⟨⟨⟨p, q⟩, r⟩, ⟨h, h', h'', hB⟩, rfl⟩ ⟨_, t, ht, ht'⟩
    obtain ⟨k, hk, hfk, hEq⟩ := E.align F
      (E.left base (E.trans (E.symm (E.closure_graphs_rel h')) (E.near_rel ht)))
      (F.left base (F.trans h'' (F.symm ht'))) (reduced r) (reduced t)
    apply nb (p, r * k) (hB k hk hfk)
    apply E.near_of_project (E.map_graphs hk h')
    change E.Near (base * p) (base * (r * k))
    rw [← mul_assoc, hEq]
    exact E.near_left ht _
  · intro p q h hK
    obtain ⟨r, hr, hr'⟩ := cov h
    refine ⟨((p, q), r), ⟨h, hr, hr', ?_⟩, rfl⟩
    intro k hk hfk
    exact hb ⟨((p, r * k), q), ⟨E.map_graphs hk hr,
      F.trans (F.symm (stab.mul F hfk r)) hr', h, hK⟩, rfl⟩

end FiberRelation

end PaperLib.Veech

/-! ### Continuity of the supremum metric on the fiber relation -/

namespace PaperLib.Veech

open Filter

variable {Z : Type u} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]

omit [T2Space Z] in
private theorem small_projection {D : Set (Z × Z)} (hc : IsClosed D)
    (h : ∀ z ∈ D, ∃ V ∈ 𝓝[D] z, ∃ W : Set Z, V ⊆ Prod.fst ⁻¹' W ∧ IsClosed W ∧
      Dense Wᶜ) : ∃ W : Set Z, D ⊆ Prod.fst ⁻¹' W ∧ IsClosed W ∧ Dense Wᶜ := by
  refine hc.isCompact.induction_on ⟨∅, empty_subset _, isClosed_empty, by simp⟩ ?_ ?_ h
  · rintro s t hst ⟨W, hs, hw⟩
    exact ⟨W, hst.trans hs, hw⟩
  · rintro s t ⟨U, hu, cu, du⟩ ⟨V, hv, cv, dv⟩
    exact ⟨U ∪ V, union_subset_union hu hv, cu.union cv,
      by rw [compl_union]; exact du.inter_of_isOpen_left dv cu.isOpen_compl⟩

private theorem no_jump {G : Type v} [Group G] [MulAction G Z] [MulAction.IsMinimal G Z]
    [ContinuousConstSMul G Z] {A B : Set (Z × Z)} (ha : IsClosed A)
    (ia : Invariant G A) (ib : Invariant G B)
    (small : ∀ y : Z, ∃ V ∈ 𝓝 y, IsClosed V ∧
      ∀ p q r : Z, q ∈ V → r ∈ V → (p, q) ∈ A → (p, r) ∈ B → False) :
    ∀ z ∈ A, z ∉ closure B := by
  let D := A ∩ closure B
  have hc : IsClosed D := ha.inter isClosed_closure
  have hp : ∃ W : Set Z, D ⊆ Prod.fst ⁻¹' W ∧ IsClosed W ∧ Dense Wᶜ := by
    apply small_projection hc
    rintro ⟨x, y⟩ _
    obtain ⟨V, hv, _, hs⟩ := small y
    obtain ⟨T, hT, cT, st⟩ := exists_mem_nhds_isClosed_subset (mem_interior_iff_mem_nhds.mpr hv |>
      isOpen_interior.mem_nhds)
    let K := D ∩ Prod.snd ⁻¹' T
    let W := Prod.fst '' K
    have ck : IsClosed K := hc.inter (cT.preimage continuous_snd)
    refine ⟨K, inter_mem_nhdsWithin D (continuous_snd.continuousAt.preimage_mem_nhds hT),
      W, fun z hz ↦ ⟨z, hz, rfl⟩, (ck.isCompact.image continuous_fst).isClosed, ?_⟩
    rw [← interior_eq_empty_iff_dense_compl]
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨⟨a, b⟩, ⟨⟨ha', hb⟩, ht⟩, he⟩ := interior_subset hp
    change a = p at he
    subst a
    obtain ⟨⟨p', r⟩, ⟨hp', hr⟩, hbr⟩ := mem_closure_iff.mp hb
      _ (isOpen_interior.prod isOpen_interior) (show (p, b) ∈ interior W ×ˢ interior V from
        ⟨hp, st ht⟩)
    obtain ⟨⟨a, q⟩, ⟨⟨ha'', _⟩, ht'⟩, he'⟩ := interior_subset hp'
    change a = p' at he'
    subst a
    exact hs p' q r (interior_subset (st ht')) (interior_subset hr) ha'' hbr
  rintro ⟨p, q⟩ hA hB
  obtain ⟨W, hw, cw, dw⟩ := hp
  have hsub : orbit G p ⊆ W := by
    rintro _ ⟨g, rfl⟩
    apply hw (a := (g • p, g • q))
    exact ⟨ia g _ _ hA, MapsTo.closure (f := fun z : Z × Z ↦ (g • z.1, g • z.2))
      (fun _ h ↦ ib g _ _ h)
      ((continuous_fst.const_smul g).prodMk (continuous_snd.const_smul g)) hB⟩
  have : Nonempty Z := ⟨p⟩
  obtain ⟨z, hz⟩ := dw.nonempty
  exact hz (closure_minimal hsub cw (dense_orbit G p z))

/-- A metrizable minimal extension with invariant control at the relative diagonal is
isometric. The supremum of translated distances is continuous even across fibers. -/
theorem isometric_of_control {G : Type v} [Group G] [MulAction G Z] [MulAction.IsMinimal G Z]
    [ContinuousConstSMul G Z] [MetrizableSpace Z]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MulAction G Y] {π : Z → Y}
    (hπ : IsFactorMap G π)
    (control : ∀ K : Set (Z × Z), IsClosed K → (∀ z, (z, z) ∉ K) →
      ∃ L, IsClosed L ∧ Invariant G L ∧ (∀ z, (z, z) ∉ L) ∧
        ∀ p q, π p = π q → (p, q) ∈ K → (p, q) ∈ L) :
    IsIsometricFactor G π := by
  let : MetricSpace Z := metrizableSpaceMetric Z
  obtain ⟨C, hc⟩ := isCompact_univ.bddAbove_image
    (show Continuous (fun z : Z × Z ↦ dist z.1 z.2) from continuous_dist).continuousOn
  let d (p q : Z) := ⨆ g : G, dist (g • p) (g • q)
  have bdd (p q : Z) : BddAbove (range fun g : G ↦ dist (g • p) (g • q)) :=
    ⟨C, by rintro _ ⟨g, rfl⟩; exact hc ⟨(g • p, g • q), mem_univ _, rfl⟩⟩
  have le (g : G) (p q : Z) : dist (g • p) (g • q) ≤ d p q := le_ciSup (bdd p q) g
  have low (p q : Z) : dist p q ≤ d p q := by simpa using le 1 p q
  have inv (g : G) (p q : Z) : d (g • p) (g • q) = d p q :=
    le_antisymm (ciSup_le fun h ↦ by rw [← mul_smul, ← mul_smul]; exact le _ _ _)
      (ciSup_le fun h ↦ by simpa [mul_smul] using le (h * g⁻¹) (g • p) (g • q))
  have tri (p q r : Z) : d p r ≤ d p q + d q r :=
    ciSup_le fun g ↦ (dist_triangle _ (g • q) _).trans (add_le_add (le g _ _) (le g _ _))
  let R := {z : Z × Z | π z.1 = π z.2}
  have cr : IsClosed R :=
    isClosed_eq (hπ.continuous.comp continuous_fst) (hπ.continuous.comp continuous_snd)
  have ir : Invariant G R := by
    intro g p q h
    change π (g • p) = π (g • q)
    rw [hπ.map_smul, hπ.map_smul, show π p = π q from h]
  refine isIsometricFactor_iff.mpr ⟨hπ, fun z ↦ d z.val.1 z.val.2, ?_,
    fun z ↦ dist_nonneg.trans (low _ _), fun x ↦ by simp [d],
    fun z h ↦ dist_le_zero.mp ((low _ _).trans_eq h), fun z ↦ by
      dsimp only [d]
      simp_rw [dist_comm _ ( _ • z.val.1)], fun p q r _ _ ↦ tri p q r,
    fun g p q _ _ ↦ inv g p q⟩
  change Continuous (fun z : R ↦ d z.val.1 z.val.2)
  refine continuous_iff_continuousAt.mpr fun z ↦ tendsto_order.mpr ⟨?_, ?_⟩
  · intro s hs
    obtain ⟨g, hg⟩ := (lt_ciSup_iff (bdd z.val.1 z.val.2)).mp hs
    have hcont : Continuous (fun t : R ↦ dist (g • t.val.1) (g • t.val.2)) :=
      (continuous_subtype_val.fst.const_smul g).dist (continuous_subtype_val.snd.const_smul g)
    have hlt : ∀ᶠ t : R in 𝓝 z, s < dist (g • t.val.1) (g • t.val.2) :=
      (isOpen_lt continuous_const hcont).mem_nhds hg
    exact hlt.mono fun t ht ↦ ht.trans_le (le g _ _)
  · intro s hs
    change d z.val.1 z.val.2 < s at hs
    obtain ⟨r, hr, hrs⟩ := exists_between hs
    obtain ⟨t, ht, hts⟩ := exists_between hrs
    let A := R ∩ {w : Z × Z | d w.1 w.2 ≤ r}
    let B := R ∩ {w : Z × Z | t < d w.1 w.2}
    have ca : IsClosed A := by
      refine cr.inter ?_
      apply isClosed_of_closure_subset
      intro w hw
      change d w.1 w.2 ≤ r
      refine ciSup_le fun g ↦ ?_
      have hc' : Continuous (fun z : Z × Z ↦ dist (g • z.1) (g • z.2)) :=
        (continuous_fst.const_smul g).dist (continuous_snd.const_smul g)
      exact closure_minimal (s := {w : Z × Z | d w.1 w.2 ≤ r})
        (fun x h ↦ (le g x.1 x.2).trans h) (isClosed_le hc' continuous_const) hw
    have ia : Invariant G A := fun g p q h ↦ ⟨ir g _ _ h.1, (inv g p q).le.trans h.2⟩
    have ib : Invariant G B := fun g p q h ↦ ⟨ir g _ _ h.1, h.2.trans_eq (inv g p q).symm⟩
    have hn : z.val ∉ closure B := by
      apply no_jump ca ia ib _ z.val ⟨z.property, hr.le⟩
      intro y
      let K := {w : Z × Z | t - r ≤ dist w.1 w.2}
      obtain ⟨L, cl, il, nl, sub⟩ := control K (isClosed_le continuous_const continuous_dist)
        (fun x h ↦ by
          change t - r ≤ dist x x at h
          rw [dist_self] at h
          exact (not_le_of_gt (sub_pos.mpr ht)) h)
      obtain ⟨P, Q, op, oq, yp, yq, hPQ⟩ := isOpen_prod_iff.mp cl.isOpen_compl y y (nl y)
      obtain ⟨V, hv, cv, hv'⟩ := exists_mem_nhds_isClosed_subset
        ((op.inter oq).mem_nhds ⟨yp, yq⟩)
      refine ⟨V, hv, cv, ?_⟩
      intro p q w hq hw ha hb
      have hqw : π q = π w := (show π p = π q from ha.1).symm.trans hb.1
      have hbound : d q w ≤ t - r := by
        apply ciSup_le
        intro g
        by_contra! hg
        have hin := sub (g • q) (g • w) (by rw [hπ.map_smul, hπ.map_smul, hqw]) hg.le
        exact hPQ ⟨(hv' hq).1, (hv' hw).2⟩ (by simpa using il g⁻¹ _ _ hin)
      have hh : d p q ≤ r := ha.2
      have hl : t < d p w := hb.2
      linarith [tri p q w]
    have hm : ∀ᶠ w : R in 𝓝 z, w.val ∉ closure B :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds
        (isClosed_closure.isOpen_compl.mem_nhds hn)
    exact hm.mono fun w hw ↦ lt_of_le_of_lt
      (not_lt.mp fun h ↦ hw (subset_closure ⟨w.property, h⟩)) hts

end PaperLib.Veech

/-! ### A minimal left ideal as a retract of the space of ultrafilters -/

namespace PaperLib.Veech

open Filter MinimalIdeal

private theorem open_closure_ultra {H : Type*} {V : Set (Ultrafilter H)}
    (ho : IsOpen V) : IsOpen (closure V) := by
  let A := (pure : H → Ultrafilter H) ⁻¹' V
  have hv : closure V = {p | A ∈ p} := by
    apply Subset.antisymm
    · apply closure_minimal _ (ultrafilter_isClosed_basic A)
      intro p hp
      exact Ultrafilter.tendsto_pure_self p (ho.mem_nhds hp)
    · intro p hp
      apply mem_closure_iff.mpr
      intro O hO hn
      have hm : (pure : H → Ultrafilter H) ⁻¹' O ∈ (p : Filter H) :=
        Ultrafilter.tendsto_pure_self p (hO.mem_nhds hn)
      obtain ⟨a, ha, ha'⟩ := Filter.nonempty_of_mem (inter_mem hm hp)
      exact ⟨pure a, ha, ha'⟩
  rw [hv]
  exact ultrafilter_isOpen_basic A

attribute [local instance] Ultrafilter.semigroup

private theorem pure_mul {H : Type*} [Group H] (g h : H) :
    (pure g : Ultrafilter H) * pure h = pure (g * h) := by
  exact Ultrafilter.coe_inj.mp (Filter.ext' fun _ ↦ Iff.rfl)

private theorem cont_pure_mul {H : Type*} [Group H] (h : H) :
    Continuous (fun p : Ultrafilter H ↦ pure h * p) :=
  ultrafilterBasis_is_basis.continuous_iff.mpr <| Set.forall_mem_range.mpr fun s ↦
    ultrafilter_isOpen_basic {x | h * x ∈ s}

private theorem pure_one_mul {H : Type*} [Group H] (p : Ultrafilter H) :
    pure (1 : H) * p = p := by
  refine denseRange_pure.induction_on (p := fun q ↦ pure (1 : H) * q = q) p
    (isClosed_eq (cont_pure_mul _) continuous_id) ?_
  intro a
  rw [pure_mul, one_mul]

/-- Realize a compact minimal action with a distal point on a minimal left ideal of
the ultrafilters of a small copy of the acting group. -/
theorem exists_model {G : Type v} [Group G] [Countable G]
    {X : Type u} [UniformSpace X] [CompactSpace X] [T2Space X] [MulAction G X]
    [ContinuousConstSMul G X] [MulAction.IsMinimal G X] {x : X} (hx : IsDistalPt G x) :
    ∃ (M : Type u) (_ : TopologicalSpace M) (_ : Semigroup M) (_ : MinimalIdeal M)
      (_ : CompactSpace M) (_ : T2Space M) (_ : ExtremallyDisconnected M)
      (_ : MulAction G M) (_ : ContinuousConstSMul G M) (_ : MulAction.IsMinimal G M)
      (_ : IdealAction G M) (f : M → X), IsFactorMap G f ∧ f base = x := by
  classical
  let : Small.{u} G := Countable.toSmall _
  let H := Shrink.{u} G
  let e : G ≃* H := (Shrink.mulEquiv.{u,v} (α := G)).symm
  have hd : DenseRange (fun g : G ↦ (pure (e g) : Ultrafilter H)) := by
    intro p
    exact closure_mono (show range (pure : H → Ultrafilter H) ⊆
        range (fun g : G ↦ (pure (e g) : Ultrafilter H)) by
      rintro _ ⟨h, rfl⟩
      exact ⟨e.symm h, by dsimp; rw [e.apply_symm_apply]⟩) (denseRange_pure p)
  let a : MulAction G (Ultrafilter H) :=
    { smul := fun g p ↦ pure (e g) * p
      one_smul := fun p ↦ by change pure (e 1) * p = p; rw [map_one, pure_one_mul]
      mul_smul := fun g h p ↦ by
        change pure (e (g * h)) * p = pure (e g) * (pure (e h) * p)
        rw [map_mul, ← pure_mul, mul_assoc] }
  have ca : ContinuousConstSMul G (Ultrafilter H) := ⟨fun g ↦ cont_pure_mul (e g)⟩
  obtain ⟨S, hs⟩ := exists_isMinimalSet_univ G (Ultrafilter H)
  obtain ⟨hne, hc, hi, _⟩ := isMinimalSet_iff.mp hs
  have hl (p : Ultrafilter H) {q : Ultrafilter H} (hq : q ∈ S) : p * q ∈ S :=
    hd.induction_on (p := fun t ↦ t * q ∈ S) p
      (hc.preimage (Ultrafilter.continuous_mul_left q)) fun g ↦ hi g ⟨q, hq, rfl⟩
  obtain ⟨u, hu, he⟩ := exists_idempotent_in_compact_subsemigroup
    Ultrafilter.continuous_mul_left S hne hc.isCompact fun p _ _ hq ↦ hl p hq
  let : CompactSpace S := isCompact_iff_compactSpace.mp hc.isCompact
  let prod (p : Ultrafilter H) (q : S) : S := ⟨p * q.val, hl p q.property⟩
  have cp (q : S) : Continuous (fun p ↦ prod p q) :=
    (Ultrafilter.continuous_mul_left q.val).subtype_mk _
  let sm : Semigroup S :=
    { mul := fun p q ↦ prod p.val q
      mul_assoc := fun p q r ↦ Subtype.ext (mul_assoc p.val q.val r.val) }
  let act : MulAction G S :=
    { smul := fun g p ↦ ⟨g • p.val, hi g ⟨_, p.property, rfl⟩⟩
      one_smul := fun p ↦ Subtype.ext (one_smul G p.val)
      mul_smul := fun g h p ↦ Subtype.ext (mul_smul g h p.val) }
  have cs : ContinuousConstSMul G S :=
    ⟨fun g ↦ ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩
  have hmin : MulAction.IsMinimal G S := by
    constructor
    intro p y
    apply mem_closure_iff.mpr
    intro W hw hwy
    obtain ⟨O, ho, rfl⟩ := isOpen_induced_iff.mp hw
    have hy : y.val ∈ closure (orbit G p.val) := (hs.closure_orbit_eq p.property).symm ▸ y.property
    obtain ⟨_, hh, g, rfl⟩ := mem_closure_iff.mp hy O ho hwy
    exact ⟨g • p, hh, g, rfl⟩
  let b : S := ⟨u, hu⟩
  have hmul (g : G) (p q : S) : g • p * q = g • (p * q) :=
    Subtype.ext (mul_assoc (pure (e g) : Ultrafilter H) p.val q.val)
  have cont (q : S) : Continuous (fun p ↦ p * q) := (cp q).comp continuous_subtype_val
  have hright (p : S) : p * b = p := by
    refine closure_minimal (s := orbit G b) (t := {q | q * b = q}) ?_
      (isClosed_eq (cont b) continuous_id) (dense_orbit G b p)
    rintro _ ⟨g, rfl⟩
    change g • b * b = g • b
    rw [hmul, show b * b = b from Subtype.ext he]
  have hsolve (p : S) : ∃ t, t * p = b := by
    have hcl : IsClosed (range fun t : S ↦ t * p) := isCompact_range (cont p) |>.isClosed
    have hmem : b ∈ closure (orbit G (b * p)) := dense_orbit G _ _
    exact closure_minimal (by rintro _ ⟨g, rfl⟩; exact ⟨g • b, hmul g b p⟩) hcl hmem
  have stable {C : Set (S × S)} (hc' : IsClosed C) (hi' : Invariant G C) :
      FiberRelation.Stable C := by
    intro t p q hpq
    exact hd.induction_on (p := fun r ↦ (prod r p, prod r q) ∈ C) t.val
      (hc'.preimage ((cp p).prodMk (cp q))) fun g ↦ hi' g _ _ hpq
  let fr : MinimalIdeal S :=
    { base := b, right := hright, solve := hsolve, cont := cont
      close := by
        intro A ha
        apply stable isClosed_closure
        intro g p q h
        apply MapsTo.closure (f := fun z : S × S ↦ (g • z.1, g • z.2)) ?_
          ((continuous_fst.const_smul g).prodMk (continuous_snd.const_smul g)) h
        rintro ⟨x, y⟩ hxy
        obtain ⟨k, rfl, hk⟩ := ha x y hxy
        change (g • x, g • (x * k)) ∈ A
        rw [← hmul]
        exact hk (g • x) }
  have ed : ExtremallyDisconnected S := by
    constructor
    intro V hv
    have hV : V = Subtype.val ⁻¹' (prod · b) ⁻¹' V :=
      Set.ext fun p ↦ (congrArg (· ∈ V) (hright p)).symm.to_iff
    have hEq : closure V = Subtype.val ⁻¹' closure ((prod · b) ⁻¹' V) := by
      refine le_antisymm (closure_minimal ?_ (isClosed_closure.preimage
        continuous_subtype_val)) ?_
      · exact hV.subset.trans (preimage_mono subset_closure)
      · intro p hp
        have h' := (mapsTo_preimage (prod · b) V).closure (cp b) hp
        change p * b ∈ closure V at h'
        rwa [hright] at h'
    rw [hEq]
    exact (open_closure_ultra (hv.preimage (cp b))).preimage continuous_subtype_val
  let f₀ : Ultrafilter H → X := Ultrafilter.extend (fun h ↦ e.symm h • x)
  have cf : Continuous f₀ := continuous_ultrafilter_extend _
  have fp (g : G) : f₀ (pure (e g)) = g • x := by
    simp only [f₀, ultrafilter_extend_pure, MulEquiv.symm_apply_apply]
  have fe (g : G) (p : Ultrafilter H) : f₀ (g • p) = g • f₀ p := by
    refine hd.induction_on (p := fun t ↦ f₀ (g • t) = g • f₀ t) p
      (isClosed_eq (cf.comp (continuous_const_smul g)) (cf.const_smul g)) ?_
    intro h
    change f₀ (pure (e g) * pure (e h)) = _
    rw [pure_mul, ← map_mul, fp, fp, mul_smul]
  have fx : f₀ u = x := by
    apply Eq.symm
    apply isDistalPt_iff.mp hx
    refine proximal_iff_exists_mem_closure_orbit_diagonal.mpr ⟨f₀ u, ?_⟩
    have h := hd.induction_on
      (p := fun p ↦ (f₀ p, f₀ (p * u)) ∈ closure (orbit G (x, f₀ u))) u
      (isClosed_closure.preimage (cf.prodMk (cf.comp (Ultrafilter.continuous_mul_left u))))
      (fun g ↦ subset_closure ⟨g, Prod.ext (fp g).symm (fe g u).symm⟩)
    rwa [he] at h
  refine ⟨S, inferInstance, sm, fr, inferInstance, inferInstance, ed, act, cs,
    hmin, ⟨hmul, @stable⟩, fun p ↦ f₀ p.val, isFactorMap_iff.mpr
      ⟨cf.comp continuous_subtype_val, ?_, fun g p ↦ fe g p.val⟩, fx⟩
  intro y
  have hc' : IsClosed (range fun p : S ↦ f₀ p.val) :=
    (isCompact_range (cf.comp continuous_subtype_val)).isClosed
  exact closure_minimal (s := orbit G (f₀ u)) (by
    rintro _ ⟨g, rfl⟩
    exact ⟨g • b, fe g u⟩) hc' (dense_orbit G _ y)

end PaperLib.Veech
