module

public import PaperLib.Algebra.Order.OrderedGroup
public import PaperLib.Dynamics.TopologicalAnosovRigidity.Rigidity.Descent
public import Mathlib.LinearAlgebra.FreeModule.PID
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Torus
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.TopHomology
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.GroupHomology

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.IntermediateValue

/-!
# Deck Group Rank, Free Line Actions, and Finite Generation of Manifold Fundamental Groups

This module provides (under standard Lean axioms) algebraic and topological scaffolding for Stages
4–5 of the
Franks–Newhouse–Hiraide codimension-one global-product cover theorem:

1. **Universe lowering for compact metric spaces**: every compact metric space `M : Type u` is
   `Small.{0} M`, and `AdmitsCodimensionOneGlobalProductCover` transports along homeomorphisms
   across universes.
2. **Free actions on the real line**: any group `G` acting freely by homeomorphisms on `ℝ`
   automatically acts by orientation-preserving homeomorphisms and carries an Archimedean bi-order,
   hence is abelian and torsion-free via Hölder's theorem (`IsArchimedeanGroup.mul_comm`). If `G`
   is moreover finitely generated, `G ≃* Multiplicative (Fin r → ℤ)` for some `r : ℕ`.
3. **Finite generation of `π₁` of closed topological manifolds**: every compact connected metric
   topological `n`-manifold `M` has finitely generated fundamental group
   `Group.FG (FundamentalGroup M x₀)`.
4. **Cohomological rank pinning**: if a compact connected topological `n`-manifold `M : Type`
   admits a contractible universal covering map `P : X → M` with
   `deck P ≃* Multiplicative (Fin r → ℤ)`, then `r = n` (proved using `ZMod 2` local homology,
   avoiding orientability assumptions).
-/

@[expose] public section

namespace Dynamics

open CategoryTheory Metric Set Topology

/-! ### 1. Universe lowering for compact metric spaces -/

section UniverseLowering

universe u

/-- Every separable metric space is `Small.{0}` via the injective distance-sequence embedding into
`ℕ → ℝ`. -/
theorem small_zero_of_separableSpace {M : Type u} [MetricSpace M]
    [TopologicalSpace.SeparableSpace M] : Small.{0} M := by
  rcases isEmpty_or_nonempty M with hE | hne
  · exact small_of_injective (f := fun x : M ↦ (IsEmpty.elim hE x : Empty))
      (fun x ↦ IsEmpty.elim hE x)
  · obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq M
    refine small_of_injective (f := fun x : M ↦ fun k : ℕ ↦ dist x (d k)) ?_
    intro x y hxy
    have h0 : dist x y = 0 := by
      refine le_antisymm ?_ dist_nonneg
      by_contra hlt
      push Not at hlt
      have hne_ball : (Metric.ball x (dist x y / 2) ∩ Set.range d).Nonempty :=
        hd.inter_open_nonempty _ Metric.isOpen_ball (Metric.nonempty_ball.mpr (half_pos hlt))
      obtain ⟨_, hbx, k, rfl⟩ := hne_ball
      have h1 : dist (d k) x < dist x y / 2 := Metric.mem_ball.mp hbx
      have h2 : dist y (d k) = dist x (d k) := (congrFun hxy k).symm
      have htri : dist x y ≤ dist x (d k) + dist (d k) y := dist_triangle x (d k) y
      rw [dist_comm (d k) y, h2, dist_comm x (d k)] at htri
      linarith
    exact dist_eq_zero.mp h0

/-- Transport of `HasGlobalProductSplit` along a metric isometry `e : X ≃ᵢ Y`. -/
theorem HasGlobalProductSplit.of_isometryEquiv {X : Type*} {Y : Type*}
    [MetricSpace X] [MetricSpace Y] {r u : ℕ} {f : X ≃ₜ X} {g : Y ≃ₜ Y}
    (e : X ≃ᵢ Y) (hconj : ∀ x : X, e (f x) = g (e x))
    (hf : HasGlobalProductSplit r u f) : HasGlobalProductSplit r u g := by
  have he_zpow : ∀ (m : ℤ) (x : X), e ((f ^ m) x) = (g ^ m) (e x) := by
    have hsymm : ∀ x : X, e (f.symm x) = g.symm (e x) := fun x ↦ by
      apply g.injective; rw [g.apply_symm_apply, ← hconj, f.apply_symm_apply]
    have hnat : ∀ (k : ℕ) (x : X), e ((f ^ (k : ℤ)) x) = (g ^ (k : ℤ)) (e x) := by
      intro k
      induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        rw [Nat.cast_add, Nat.cast_one, add_comm, zpow_add, zpow_add,
          Homeomorph.mul_apply, Homeomorph.mul_apply, zpow_one, zpow_one, hconj, ih]
    have hneg : ∀ (k : ℕ) (x : X), e ((f ^ (-(k : ℤ))) x) = (g ^ (-(k : ℤ))) (e x) := by
      intro k
      induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        rw [Nat.cast_add, Nat.cast_one, neg_add, add_comm, zpow_add, zpow_add,
          Homeomorph.mul_apply, Homeomorph.mul_apply, zpow_neg_one, zpow_neg_one]
        change e (f.symm ((f ^ (-(k : ℤ))) x)) = g.symm ((g ^ (-(k : ℤ))) (e x))
        rw [hsymm, ih]
    intro m x
    cases m with
    | ofNat k => exact hnat k x
    | negSucc k => exact hneg (k + 1) x
  have hstable : ∀ x y : X, e y ∈ stableSet g (e x) ↔ y ∈ stableSet f x := fun x y ↦ by
    simp only [mem_stableSet_iff, ← he_zpow, e.dist_eq]
  have hunstable : ∀ x y : X,
      e y ∈ unstableSet g (e x) ↔ y ∈ unstableSet f x := fun x y ↦ by
    simp only [mem_unstableSet_iff, ← he_zpow, e.dist_eq]
  have hlocS : ∀ ε x y, e y ∈ localStableSet g ε (e x) ↔ y ∈ localStableSet f ε x :=
    fun ε x y ↦ by simp only [mem_localStableSet_iff, ← he_zpow, e.dist_eq]
  have hlocU : ∀ ε x y, e y ∈ localUnstableSet g ε (e x) ↔ y ∈ localUnstableSet f ε x :=
    fun ε x y ↦ by simp only [mem_localUnstableSet_iff, ← he_zpow, e.dist_eq]
  obtain ⟨huniq, hcont, ε, hε, r₀, hr₀, hcharts, hcon⟩ := hf
  have huniq_g : ∀ x y : Y, ∃! z : Y, z ∈ stableSet g x ∩ unstableSet g y := by
    intro x y
    obtain ⟨z, ⟨hzs, hzu⟩, hzuniq⟩ := huniq (e.symm x) (e.symm y)
    refine ⟨e z, ⟨?_, ?_⟩, fun w ⟨hws, hwu⟩ ↦ ?_⟩
    · simpa only [e.apply_symm_apply] using (hstable (e.symm x) z).mpr hzs
    · simpa only [e.apply_symm_apply] using (hunstable (e.symm y) z).mpr hzu
    · have hw' : e.symm w = z := hzuniq (e.symm w)
        ⟨(hstable (e.symm x) (e.symm w)).mp (by simpa only [e.apply_symm_apply] using hws),
         (hunstable (e.symm y) (e.symm w)).mp (by simpa only [e.apply_symm_apply] using hwu)⟩
      simpa only [e.apply_symm_apply] using congrArg e hw'
  have hbr_eq : ∀ p : Y × Y,
      globalBracket g p.1 p.2 = e (globalBracket f (e.symm p.1) (e.symm p.2)) := by
    intro ⟨x, y⟩
    obtain ⟨z, hz, hzuniq⟩ := huniq (e.symm x) (e.symm y)
    have h1 : globalBracket f (e.symm x) (e.symm y) = z :=
      hzuniq _ (globalBracket_mem_of_nonempty ⟨z, hz⟩)
    have h2 : e z ∈ stableSet g x ∩ unstableSet g y :=
      ⟨by simpa only [e.apply_symm_apply] using (hstable _ _).mpr hz.1,
       by simpa only [e.apply_symm_apply] using (hunstable _ _).mpr hz.2⟩
    have h3 : globalBracket g x y = e z := by
      obtain ⟨w, _, hwuniq⟩ := huniq_g x y
      exact (hwuniq _ (globalBracket_mem_of_nonempty ⟨e z, h2⟩)).trans (hwuniq _ h2).symm
    rw [h3, h1]
  refine hasGlobalProductSplit_iff.mpr ⟨huniq_g, ?_, ε, hε, r₀, hr₀, ?_, ?_⟩
  · have hfn : (fun p : Y × Y ↦ globalBracket g p.1 p.2) =
        e ∘ (fun p : X × X ↦ globalBracket f p.1 p.2) ∘
          (fun p : Y × Y ↦ (e.symm p.1, e.symm p.2)) := funext hbr_eq
    have hec : Continuous (e : X → Y) := e.isometry.continuous
    have hesc : Continuous (e.symm : Y → X) := e.symm.isometry.continuous
    rw [hfn]
    exact hec.comp (hcont.comp
      ((hesc.comp continuous_fst).prodMk (hesc.comp continuous_snd)))
  · intro y
    obtain ⟨h, hh, hh0, hball⟩ := hcharts (e.symm y)
    refine ⟨e ∘ h, ⟨e.toHomeomorph.isOpenEmbedding.comp hh.1, fun a b ↦ ?_⟩,
      by simp [hh0], ?_⟩
    · constructor
      · ext z
        simp only [Set.mem_image, Function.comp_apply, Set.mem_inter_iff, Set.mem_range]
        constructor
        · rintro ⟨⟨a', b'⟩, ⟨_, hb'⟩, rfl⟩
          have hbb : b' = b := hb'
          have hm : h (a', b') ∈ localStableSet f ε (h (a, b)) ∩ Set.range h := by
            rw [← (hh.2 a b).1]; exact ⟨(a', b'), ⟨trivial, hbb⟩, rfl⟩
          exact ⟨(hlocS ε (h (a, b)) (h (a', b'))).mpr hm.1, ⟨(a', b'), rfl⟩⟩
        · rintro ⟨hzs, ⟨⟨a', b'⟩, rfl⟩⟩
          have hm : h (a', b') ∈ localStableSet f ε (h (a, b)) ∩ Set.range h :=
            ⟨(hlocS ε (h (a, b)) (h (a', b'))).mp hzs, ⟨(a', b'), rfl⟩⟩
          rw [← (hh.2 a b).1] at hm
          obtain ⟨⟨a'', b''⟩, ⟨_, hb''⟩, heq⟩ := hm
          exact ⟨(a'', b''), ⟨trivial, hb''⟩, congrArg e heq⟩
      · ext z
        simp only [Set.mem_image, Function.comp_apply, Set.mem_inter_iff, Set.mem_range]
        constructor
        · rintro ⟨⟨a', b'⟩, ⟨ha', _⟩, rfl⟩
          have haa : a' = a := ha'
          have hm : h (a', b') ∈ localUnstableSet f ε (h (a, b)) ∩ Set.range h := by
            rw [← (hh.2 a b).2]; exact ⟨(a', b'), ⟨haa, trivial⟩, rfl⟩
          exact ⟨(hlocU ε (h (a, b)) (h (a', b'))).mpr hm.1, ⟨(a', b'), rfl⟩⟩
        · rintro ⟨hzu, ⟨⟨a', b'⟩, rfl⟩⟩
          have hm : h (a', b') ∈ localUnstableSet f ε (h (a, b)) ∩ Set.range h :=
            ⟨(hlocU ε (h (a, b)) (h (a', b'))).mp hzu, ⟨(a', b'), rfl⟩⟩
          rw [← (hh.2 a b).2] at hm
          obtain ⟨⟨a'', b''⟩, ⟨ha'', _⟩, heq⟩ := hm
          exact ⟨(a'', b''), ⟨ha'', trivial⟩, congrArg e heq⟩
    · intro z hz
      have hz' : e.symm z ∈ Metric.ball (e.symm y) r₀ := by
        simpa only [Metric.mem_ball, e.symm.dist_eq] using hz
      obtain ⟨p, hp⟩ := hball hz'
      exact ⟨p, by simp [hp]⟩
  · intro η hη
    obtain ⟨N, hN⟩ := hcon η hη
    refine ⟨N, fun m hm y ↦ ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩⟩
    · have hw' : e.symm w ∈ localStableSet f ε (e.symm y) :=
        (hlocS ε _ _).mp (by simpa only [e.apply_symm_apply] using hw)
      have hdist := (hN m hm (e.symm y)).1 (e.symm w) hw'
      rw [← e.dist_eq, he_zpow, he_zpow, e.apply_symm_apply, e.apply_symm_apply] at hdist
      exact hdist
    · have hw' : e.symm w ∈ localUnstableSet f ε (e.symm y) :=
        (hlocU ε _ _).mp (by simpa only [e.apply_symm_apply] using hw)
      have hdist := (hN m hm (e.symm y)).2 (e.symm w) hw'
      rw [← e.dist_eq, he_zpow, he_zpow, e.apply_symm_apply, e.apply_symm_apply] at hdist
      exact hdist

/-- Transport of `AdmitsCodimensionOneGlobalProductCover` along a homeomorphism between spaces in
possibly different universes (lifting the covering space from `Type v` to `Type max u v` or from
`Type 0` to `Type u`). -/
theorem AdmitsCodimensionOneGlobalProductCover.ulift_of_homeomorph {n : ℕ}
    {M₀ : Type} {M : Type u} [TopologicalSpace M₀] [TopologicalSpace M]
    {f₀ : M₀ ≃ₜ M₀} {f : M ≃ₜ M} (e : M₀ ≃ₜ M)
    (hconj : ∀ x : M₀, e (f₀ x) = f (e x))
    (hcov : AdmitsCodimensionOneGlobalProductCover n f₀) :
    AdmitsCodimensionOneGlobalProductCover n f := by
  obtain ⟨r, hr, hcodim, X₀, mX₀, hneX₀, P₀, ft₀, hP₀, hsemi₀, hglob₀,
    ⟨hdeck₀⟩⟩ := hcov
  let : MetricSpace X₀ := mX₀
  have : Nonempty X₀ := hneX₀
  let X : Type u := ULift.{u} X₀
  let eX : X₀ ≃ᵢ X :=
    { toFun := ULift.up
      invFun := ULift.down
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      isometry_toFun := isometry_iff_dist_eq.mpr fun _ _ ↦ rfl }
  let P : X → M := fun x ↦ e (P₀ x.down)
  let ft : X ≃ₜ X := eX.toHomeomorph.symm.trans (ft₀.trans eX.toHomeomorph)
  have hP : IsCoveringMap P :=
    (hP₀.homeomorph_comp e).comp_homeomorph eX.toHomeomorph.symm
  have hsemi : Function.Semiconj P ft f := fun x ↦ by
    change e (P₀ (ft₀ x.down)) = f (e (P₀ x.down))
    rw [hsemi₀ x.down, hconj]
  have hglob : HasGlobalProductSplit r (n - r) ft :=
    hglob₀.of_isometryEquiv eX (fun _ ↦ rfl)
  have hdeck_iso : deck P ≃* deck P₀ :=
    { toFun := fun g ↦
        ⟨eX.toHomeomorph.trans (g.val.trans eX.toHomeomorph.symm), by
          ext x
          have hg := congrFun (deck.comp_eq g) (ULift.up x)
          exact e.injective hg⟩
      invFun := fun g ↦
        ⟨eX.toHomeomorph.symm.trans (g.val.trans eX.toHomeomorph), by
          ext x
          change e (P₀ (g.val x.down)) = e (P₀ x.down)
          exact congrArg e (congrFun (deck.comp_eq g) x.down)⟩
      left_inv := fun g ↦ by ext x; rfl
      right_inv := fun g ↦ by ext x; rfl
      map_mul' := fun g₁ g₂ ↦ by ext x; rfl }
  exact ⟨r, hr, hcodim, X, inferInstance, ⟨ULift.up hneX₀.some⟩, P, ft, hP, hsemi, hglob,
    ⟨hdeck_iso.trans hdeck₀⟩⟩

end UniverseLowering

/-! ### 2. Free homeomorphism actions on `ℝ` and Hölder's theorem -/

section FreeLineAction

/-- Every continuous injective function `f : ℝ → ℝ` is either strictly increasing or strictly
decreasing. -/
theorem strictMono_or_strictAnti_of_continuous_injective {f : ℝ → ℝ}
    (hf : Continuous f) (hinj : Function.Injective f) : StrictMono f ∨ StrictAnti f := by
  have hmid : ∀ {a b c : ℝ}, a < b → b < c →
      (f a < f b ∧ f b < f c) ∨ (f c < f b ∧ f b < f a) := by
    intro a b c hab hbc
    rcases lt_or_gt_of_ne (hinj.ne hab.ne) with h1 | h1
    · rcases lt_or_gt_of_ne (hinj.ne hbc.ne) with h2 | h2
      · exact Or.inl ⟨h1, h2⟩
      · exfalso
        rcases lt_or_gt_of_ne (hinj.ne (hab.trans hbc).ne) with h3 | h3
        · obtain ⟨t, ht, hft⟩ :=
            intermediate_value_Icc hab.le hf.continuousOn ⟨h3.le, h2.le⟩
          have htne : t ≠ c := ne_of_lt (ht.2.trans_lt hbc)
          exact htne (hinj hft)
        · obtain ⟨t, ht, hft⟩ :=
            intermediate_value_Icc' hbc.le hf.continuousOn ⟨h3.le, h1.le⟩
          have htne : t ≠ a := ne_of_gt (hab.trans_le ht.1)
          exact htne (hinj hft)
    · rcases lt_or_gt_of_ne (hinj.ne hbc.ne) with h2 | h2
      · exfalso
        rcases lt_or_gt_of_ne (hinj.ne (hab.trans hbc).ne) with h3 | h3
        · obtain ⟨t, ht, hft⟩ :=
            intermediate_value_Icc hbc.le hf.continuousOn ⟨h1.le, h3.le⟩
          have htne : t ≠ a := ne_of_gt (hab.trans_le ht.1)
          exact htne (hinj hft)
        · obtain ⟨t, ht, hft⟩ :=
            intermediate_value_Icc' hab.le hf.continuousOn ⟨h2.le, h3.le⟩
          have htne : t ≠ c := ne_of_lt (ht.2.trans_lt hbc)
          exact htne (hinj hft)
      · exact Or.inr ⟨h2, h1⟩
  rcases lt_or_gt_of_ne (hinj.ne (zero_ne_one (α := ℝ))) with h01 | h01
  · left
    intro x y hxy
    by_contra hge
    have hgt : f y < f x := lt_of_le_of_ne (le_of_not_gt hge) (hinj.ne hxy.ne')
    let L : ℝ := min 0 x - 1
    let R : ℝ := max 1 y + 1
    have hL0 : L < 0 := by dsimp only [L]; linarith [min_le_left (0 : ℝ) x]
    have h1R : 1 < R := by dsimp only [R]; linarith [le_max_left (1 : ℝ) y]
    have hLx : L < x := by dsimp only [L]; linarith [min_le_right (0 : ℝ) x]
    have hyR : y < R := by dsimp only [R]; linarith [le_max_right (1 : ℝ) y]
    have hLR1 : f L < f R := by
      rcases hmid hL0 zero_lt_one with ⟨h1, _⟩ | ⟨h1, _⟩
      · rcases hmid zero_lt_one h1R with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h1.trans (h01.trans h2)
        · linarith
      · linarith
    have hLR2 : f R < f L := by
      rcases hmid hLx hxy with ⟨_, h1⟩ | ⟨_, h1⟩
      · linarith
      · rcases hmid hxy hyR with ⟨_, h2⟩ | ⟨h2, _⟩
        · linarith
        · exact h2.trans (hgt.trans h1)
    linarith
  · right
    intro x y hxy
    by_contra hle
    have hlt : f x < f y := lt_of_le_of_ne (le_of_not_gt hle) (hinj.ne hxy.ne)
    let L : ℝ := min 0 x - 1
    let R : ℝ := max 1 y + 1
    have hL0 : L < 0 := by dsimp only [L]; linarith [min_le_left (0 : ℝ) x]
    have h1R : 1 < R := by dsimp only [R]; linarith [le_max_left (1 : ℝ) y]
    have hLx : L < x := by dsimp only [L]; linarith [min_le_right (0 : ℝ) x]
    have hyR : y < R := by dsimp only [R]; linarith [le_max_right (1 : ℝ) y]
    have hLR1 : f R < f L := by
      rcases hmid hL0 zero_lt_one with ⟨_, h1⟩ | ⟨_, h1⟩
      · linarith
      · rcases hmid zero_lt_one h1R with ⟨_, h2⟩ | ⟨h2, _⟩
        · linarith
        · exact h2.trans (h01.trans h1)
    have hLR2 : f L < f R := by
      rcases hmid hLx hxy with ⟨h1, _⟩ | ⟨_, h1⟩
      · rcases hmid hxy hyR with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact h1.trans (hlt.trans h2)
        · linarith
      · linarith
    linarith

/-- Every homeomorphism `h : ℝ ≃ₜ ℝ` without fixed points is strictly increasing. -/
theorem strictMono_of_no_fixedPt_real (h : ℝ ≃ₜ ℝ) (hfree : ∀ t : ℝ, h t ≠ t) :
    StrictMono h := by
  rcases strictMono_or_strictAnti_of_continuous_injective h.continuous h.injective with
    hmono | hanti
  · exact hmono
  · exfalso
    let g : ℝ → ℝ := fun t ↦ h t - t
    have hg : Continuous g := h.continuous.sub continuous_id
    rcases lt_trichotomy (h 0) 0 with hlt | heq | hgt
    · have hg0 : g 0 < 0 := by dsimp only [g]; linarith
      have hg1 : 0 < g (h 0) := by
        have : h 0 < h (h 0) := hanti hlt
        dsimp only [g]; linarith
      obtain ⟨t, -, ht⟩ := intermediate_value_Icc' hlt.le hg.continuousOn ⟨hg0.le, hg1.le⟩
      exact hfree t (sub_eq_zero.mp ht)
    · exact hfree 0 heq
    · have hg0 : 0 < g 0 := by dsimp only [g]; linarith
      have hg1 : g (h 0) < 0 := by
        have : h (h 0) < h 0 := hanti hgt
        dsimp only [g]; linarith
      obtain ⟨t, -, ht⟩ := intermediate_value_Icc' hgt.le hg.continuousOn ⟨hg1.le, hg0.le⟩
      exact hfree t (sub_eq_zero.mp ht)

/-- If a group `G` acts freely by homeomorphisms on `ℝ` (via `φ : G →* (ℝ ≃ₜ ℝ)` with
`∀ g ≠ 1, ∀ t, φ g t ≠ t`), then `G` is abelian and torsion-free; if `G` is finitely
generated, then `G ≃* Multiplicative (Fin r → ℤ)` for some `r : ℕ`. -/
theorem exists_mulEquiv_multiplicative_pi_int_of_free_line_action
    {G : Type*} [Group G] [Group.FG G] (φ : G →* (ℝ ≃ₜ ℝ))
    (hfree : ∀ g : G, g ≠ 1 → ∀ t : ℝ, φ g t ≠ t) :
    ∃ r : ℕ, Nonempty (G ≃* Multiplicative (Fin r → ℤ)) := by
  have hmono : ∀ g : G, StrictMono (φ g) := fun g ↦ by
    by_cases hg : g = 1
    · subst hg
      intro a b hab
      simpa only [map_one, Homeomorph.one_apply] using hab
    · exact strictMono_of_no_fixedPt_real (φ g) (hfree g hg)
  have heval_lt : ∀ g h : G, ∀ x y : ℝ, φ g x < φ h x → φ g y < φ h y := by
    intro g h x y hxy
    by_contra hge
    push Not at hge
    have hgh : g ≠ h := fun heq ↦ (heq ▸ hxy).false
    have hne : h⁻¹ * g ≠ 1 := fun h1 ↦ hgh (inv_mul_eq_one.mp h1).symm
    let d : ℝ → ℝ := fun t ↦ φ (h⁻¹ * g) t - t
    have hd : Continuous d := (φ (h⁻¹ * g)).continuous.sub continuous_id
    have hdx : d x < 0 := by
      dsimp only [d]; rw [map_mul, Homeomorph.mul_apply, map_inv]
      have h1 : φ h ((φ h).symm (φ g x)) < φ h x := by
        rwa [Homeomorph.apply_symm_apply]
      have hlt : (φ h)⁻¹ (φ g x) < x := (hmono h).lt_iff_lt.mp h1
      linarith
    have hdy : 0 ≤ d y := by
      dsimp only [d]; rw [map_mul, Homeomorph.mul_apply, map_inv]
      have h1 : φ h y ≤ φ h ((φ h).symm (φ g y)) := by
        rwa [Homeomorph.apply_symm_apply]
      have hle' : y ≤ (φ h)⁻¹ (φ g y) := (hmono h).le_iff_le.mp h1
      linarith
    rcases le_total x y with hle | hle
    · obtain ⟨t, -, ht⟩ := intermediate_value_Icc hle hd.continuousOn ⟨hdx.le, hdy⟩
      exact hfree (h⁻¹ * g) hne t (sub_eq_zero.mp ht)
    · obtain ⟨t, -, ht⟩ := intermediate_value_Icc' hle hd.continuousOn ⟨hdx.le, hdy⟩
      exact hfree (h⁻¹ * g) hne t (sub_eq_zero.mp ht)
  have heval_inj : Function.Injective (fun g : G ↦ φ g 0) := by
    intro g h hgh
    by_contra hne
    have h1 : h⁻¹ * g ≠ 1 := fun h0 ↦ hne (inv_mul_eq_one.mp h0).symm
    refine hfree (h⁻¹ * g) h1 0 ?_
    rw [map_mul, Homeomorph.mul_apply, map_inv]
    change (φ h).symm (φ g 0) = 0
    rw [show φ g 0 = φ h 0 from hgh]
    exact (φ h).symm_apply_apply 0
  let loG : LinearOrder G := LinearOrder.lift' (fun g : G ↦ φ g 0) heval_inj
  have hml : @MulLeftMono G _ loG.toLE := by
    refine ⟨fun a b c hbc ↦ ?_⟩
    change φ (a * b) 0 ≤ φ (a * c) 0
    rw [map_mul, map_mul, Homeomorph.mul_apply, Homeomorph.mul_apply]
    exact (hmono a).monotone hbc
  have hmr : @MulRightMono G _ loG.toLE := by
    refine ⟨fun a b c hbc ↦ ?_⟩
    change φ (b * a) 0 ≤ φ (c * a) 0
    rw [map_mul, map_mul, Homeomorph.mul_apply, Homeomorph.mul_apply]
    rcases lt_or_eq_of_le (show φ b 0 ≤ φ c 0 from hbc) with hlt | heq
    · exact (heval_lt b c 0 (φ a 0) hlt).le
    · rw [heval_inj heq]
  have harch : @IsArchimedeanGroup G _ loG.toPreorder := by
    let : LinearOrder G := loG
    refine isArchimedeanGroup_iff.mpr fun g h hh ↦ ?_
    by_contra hnot
    push Not at hnot
    have hbdd : BddAbove (Set.range fun n : ℕ ↦ φ (h ^ n) 0) :=
      ⟨φ g 0, by rintro _ ⟨n, rfl⟩; exact (hnot n).le⟩
    have h1 : (0 : ℝ) < φ h 0 := by
      have hh' : φ 1 0 < φ h 0 := hh
      rwa [map_one, Homeomorph.one_apply] at hh'
    have hinc : StrictMono (fun n : ℕ ↦ φ (h ^ n) 0) := strictMono_nat_of_lt_succ fun n ↦ by
      have hlt : φ (h ^ n * 1) 0 < φ (h ^ n * h) 0 := by
        rw [map_mul, map_mul, Homeomorph.mul_apply, Homeomorph.mul_apply, map_one,
          Homeomorph.one_apply]
        exact hmono (h ^ n) h1
      simpa only [mul_one, pow_succ] using hlt
    let s : ℝ := ⨆ n : ℕ, φ (h ^ n) 0
    have htend : Filter.Tendsto (fun n : ℕ ↦ φ (h ^ n) 0) Filter.atTop (𝓝 s) :=
      tendsto_atTop_ciSup hinc.monotone hbdd
    have htend_shift : Filter.Tendsto (fun n : ℕ ↦ φ (h ^ (n + 1)) 0) Filter.atTop (𝓝 s) :=
      htend.comp (Filter.tendsto_add_atTop_nat 1)
    have htend_h : Filter.Tendsto (fun n : ℕ ↦ φ (h ^ (n + 1)) 0)
        Filter.atTop (𝓝 (φ h s)) := by
      have heq : (fun n : ℕ ↦ φ (h ^ (n + 1)) 0) = fun n : ℕ ↦ φ h (φ (h ^ n) 0) := by
        ext n; rw [pow_succ', map_mul, Homeomorph.mul_apply]
      rw [heq]
      exact (φ h).continuous.continuousAt.tendsto.comp htend
    have hfix : φ h s = s := tendsto_nhds_unique htend_h htend_shift
    exact hfree h (ne_of_gt hh) s hfix
  have hmul_comm : ∀ a b : G, a * b = b * a := by
    let : LinearOrder G := loG
    let : MulLeftMono G := hml
    let : MulRightMono G := hmr
    let : IsArchimedeanGroup G := harch
    exact IsArchimedeanGroup.mul_comm
  let commG : CommGroup G := { (inferInstance : Group G) with mul_comm := hmul_comm }
  let : CommGroup G := commG
  have htf : Module.IsTorsionFree ℤ (Additive G) := by
    refine Module.isTorsionFree_iff_smul_eq_zero.mpr fun k x hkx ↦ ?_
    by_contra hne
    push Not at hne
    obtain ⟨hk, hx⟩ := hne
    have hpow : (Additive.toMul x) ^ k = (1 : G) := by
      have h1 := congrArg Additive.toMul hkx
      simpa only [toMul_zsmul, toMul_zero] using h1
    have hxne : Additive.toMul x ≠ (1 : G) := fun h1 ↦ hx (by simpa using h1)
    have hpos_pow : ∀ (a : G) (m : ℕ), 0 < m → 0 < φ a 0 → 0 < φ (a ^ m) 0 := by
      intro a m hm ha
      induction m with
      | zero => omega
      | succ n ih =>
        rw [pow_succ, map_mul, Homeomorph.mul_apply]
        rcases eq_or_ne n 0 with rfl | hn0
        · simpa using ha
        · exact (ih (Nat.pos_of_ne_zero hn0)).trans (hmono (a ^ n) ha)
    have hne_one_pow : ∀ (a : G) (m : ℕ), 0 < m → a ≠ 1 → a ^ m ≠ 1 := by
      intro a m hm ha h1
      rcases lt_or_gt_of_ne (show φ a 0 ≠ 0 from fun h0 ↦ hfree a ha 0 h0) with hlt | hgt
      · have ha_inv : 0 < φ a⁻¹ 0 := by
          have : φ a 0 < φ a (φ a⁻¹ 0) := by
            rw [← Homeomorph.mul_apply, ← map_mul, mul_inv_cancel,
              map_one, Homeomorph.one_apply]
            exact hlt
          exact (hmono a).lt_iff_lt.mp this
        have hpos := hpos_pow a⁻¹ m hm ha_inv
        rw [inv_pow, h1, inv_one, map_one, Homeomorph.one_apply] at hpos
        exact lt_irrefl 0 hpos
      · have hpos := hpos_pow a m hm hgt
        rw [h1, map_one, Homeomorph.one_apply] at hpos
        exact lt_irrefl 0 hpos
    cases k with
    | ofNat m =>
      have hm0 : m ≠ 0 := fun hm ↦ hk (by subst hm; rfl)
      exact hne_one_pow (Additive.toMul x) m (Nat.pos_of_ne_zero hm0) hxne
        (by simpa using hpow)
    | negSucc m =>
      have h1 : ((Additive.toMul x)⁻¹) ^ (m + 1) = 1 := by
        simpa [zpow_negSucc, inv_pow] using hpow
      exact hne_one_pow (Additive.toMul x)⁻¹ (m + 1) (Nat.succ_pos m) (inv_ne_one.mpr hxne) h1
  have hfin_mod : Module.Finite ℤ (Additive G) := by
    rw [Module.finite_def]
    obtain ⟨S₀, hS₀, hS₀fin⟩ := Group.fg_iff.mp ‹Group.FG G›
    let S : Finset G := hS₀fin.toFinset
    have hS : Subgroup.closure (S : Set G) = ⊤ := by
      simpa only [S, Set.Finite.coe_toFinset] using hS₀
    refine ⟨S.image Additive.ofMul, ?_⟩
    rw [eq_top_iff]
    intro x _
    have hx : Additive.toMul x ∈ Subgroup.closure (S : Set G) := by rw [hS]; trivial
    let Sspan : Submodule ℤ (Additive G) :=
      Submodule.span ℤ ((S.image Additive.ofMul : Finset (Additive G)) : Set (Additive G))
    let K : Subgroup G :=
      { carrier := {g : G | Additive.ofMul g ∈ Sspan}
        mul_mem' := fun {a b} ha hb ↦ by
          change Additive.ofMul (a * b) ∈ Sspan
          rw [ofMul_mul]; exact Sspan.add_mem ha hb
        one_mem' := by
          change Additive.ofMul (1 : G) ∈ Sspan
          rw [ofMul_one]; exact Sspan.zero_mem
        inv_mem' := fun {a} ha ↦ by
          change Additive.ofMul a⁻¹ ∈ Sspan
          rw [ofMul_inv]; exact Sspan.neg_mem ha }
    have hle : Subgroup.closure (S : Set G) ≤ K :=
      (Subgroup.closure_le K).mpr fun g hg ↦ by
        change Additive.ofMul g ∈ Sspan
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hg))
    exact hle hx
  obtain ⟨r, b⟩ : Σ r : ℕ, Module.Basis (Fin r) ℤ (Additive G) :=
    Module.basisOfFiniteTypeTorsionFree'
  let eAdd : Additive G ≃+ (Fin r → ℤ) := b.equivFun.toAddEquiv
  let eMul : G ≃* Multiplicative (Fin r → ℤ) :=
    { toFun := fun g ↦ Multiplicative.ofAdd (eAdd (Additive.ofMul g))
      invFun := fun f ↦ Additive.toMul (eAdd.symm (Multiplicative.toAdd f))
      left_inv := fun g ↦ by simp
      right_inv := fun f ↦ by simp
      map_mul' := fun g₁ g₂ ↦ by
        change Multiplicative.ofAdd (eAdd (Additive.ofMul g₁ + Additive.ofMul g₂)) = _
        rw [map_add]; rfl }
  exact ⟨r, ⟨eMul⟩⟩

end FreeLineAction

/-! ### 3. Finite generation of `π₁` of compact connected metric manifolds -/

section FundamentalGroupFG

private lemma path_reparam_homotopic {X : Type*} [TopologicalSpace X] {a b : X}
    (p q : Path a b) (f : unitInterval → unitInterval) (hf : Continuous f)
    (hf0 : f 0 = 0) (hf1 : f 1 = 1) (hcomp : ∀ s : unitInterval, p (f s) = q s) :
    Path.Homotopic p q := by
  let H : ContinuousMap.HomotopyRel p.toContinuousMap q.toContinuousMap {0, 1} :=
    { toFun := fun x ↦ p ⟨(1 - (x.1 : ℝ)) * (x.2 : ℝ) + (x.1 : ℝ) * (f x.2 : ℝ),
        add_nonneg (mul_nonneg (sub_nonneg.mpr x.1.property.2) x.2.property.1)
          (mul_nonneg x.1.property.1 (f x.2).property.1),
        by nlinarith [x.1.property.1, x.1.property.2, x.2.property.2, (f x.2).property.2]⟩
      continuous_toFun := p.continuous.comp <| Continuous.subtype_mk
        (((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul
          (continuous_subtypeVal.comp continuous_snd)).add
          ((continuous_subtypeVal.comp continuous_fst).mul
            (continuous_subtypeVal.comp (hf.comp continuous_snd)))) _
      map_zero_left := fun s ↦ by
        dsimp
        congr 1; exact Subtype.ext (by simp)
      map_one_left := fun s ↦ by
        dsimp
        rw [← hcomp s]
        congr 1; exact Subtype.ext (by simp)
      prop' := fun t s hs ↦ by
        rcases hs with rfl | rfl
        · dsimp; congr 1; exact Subtype.ext (by simp [hf0])
        · dsimp; congr 1; exact Subtype.ext (by simp [hf1]) }
  exact ⟨H⟩

private lemma fundamentalGroup_prefix_step {X : Type*} [TopologicalSpace X]
    {x₀ a₁ a₂ c₁ c₂ : X}
    (p₁ : Path x₀ a₁) (p₂ : Path x₀ a₂) (s : Path a₁ a₂)
    (q₁ : Path a₁ c₁) (q₂ : Path a₂ c₂) (e : Path c₁ c₂)
    (b₁ : Path x₀ c₁) (b₂ : Path x₀ c₂)
    (hp : Path.Homotopic p₂ (p₁.trans s))
    (hs : Path.Homotopic s ((q₁.trans e).trans q₂.symm)) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p₂.trans (q₂.trans b₂.symm))) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((b₁.trans e).trans b₂.symm)) *
        FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (p₁.trans (q₁.trans b₁.symm))) := by
  rw [FundamentalGroup.mul_def]
  congr 1
  change Path.Homotopic.Quotient.mk _ =
    (Path.Homotopic.Quotient.mk _).trans (Path.Homotopic.Quotient.mk _)
  have hps : Path.Homotopic.Quotient.mk p₂ =
      (Path.Homotopic.Quotient.mk p₁).trans (Path.Homotopic.Quotient.mk s) := by
    rw [← Path.Homotopic.Quotient.mk_trans]; exact Quotient.sound hp
  have hsg : Path.Homotopic.Quotient.mk s =
      ((Path.Homotopic.Quotient.mk q₁).trans (Path.Homotopic.Quotient.mk e)).trans
        (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk q₂)) := by
    rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.mk_trans]
    exact Quotient.sound hs
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  rw [hps, hsg]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  congr 1; congr 1
  rw [← Path.Homotopic.Quotient.trans_assoc
      (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk b₁)),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  rw [← Path.Homotopic.Quotient.trans_assoc
      (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk q₂)),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

private lemma path_quotient_cancel_right {X : Type*} [TopologicalSpace X] {x₀ c0 a c : X}
    (ha : a = x₀) (hc : c = c0) (p₀ : Path x₀ x₀) (q₀ : Path x₀ c0)
    (p : Path x₀ a) (q : Path a c) (b : Path x₀ c)
    (hp : p = p₀.cast rfl ha) (hq : q = q₀.cast ha hc) (hb : b = q₀.cast rfl hc) :
    Path.Homotopic.Quotient.mk (p.trans (q.trans b.symm)) =
      Path.Homotopic.Quotient.mk p₀ := by
  subst ha hc hp hq hb
  have hp_eq : p₀.cast rfl rfl = p₀ := by ext s; rfl
  have hq_eq : q₀.cast rfl rfl = q₀ := by ext s; rfl
  rw [hp_eq, hq_eq]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]

/-- Every compact connected metric topological `n`-manifold `M` has finitely generated fundamental
group `FundamentalGroup M x₀`. -/
theorem group_fg_fundamentalGroup_of_compactManifold {n : ℕ} {M : Type*} [MetricSpace M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (x₀ : M) :
    Group.FG (FundamentalGroup M x₀) := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) M
  have : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  -- Every point has a contractible (hence simply connected) open neighborhood from its chart.
  have hsc_nbhd : ∀ x : M, ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ SimplyConnectedSpace W := by
    intro x
    let e := chartAt (EuclideanSpace ℝ (Fin n)) x
    have hx : x ∈ e.source := mem_chart_source _ x
    obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.mp e.open_target (e x) (e.map_source hx)
    let W : Set M := e.source ∩ e ⁻¹' Metric.ball (e x) ρ
    have hW_open : IsOpen W :=
      e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
    have hW_mem : x ∈ W := ⟨hx, Metric.mem_ball_self hρ⟩
    have hW_homeo : W ≃ₜ Metric.ball (e x) ρ :=
      { toFun := fun y ↦ ⟨e y.val, y.property.2⟩
        invFun := fun z ↦ ⟨e.symm z.val, e.map_target (hρsub z.property), by
          simp only [Set.mem_preimage, e.right_inv (hρsub z.property)]; exact z.property⟩
        left_inv := fun y ↦ Subtype.ext (e.left_inv y.property.1)
        right_inv := fun z ↦ Subtype.ext (e.right_inv (hρsub z.property))
        continuous_toFun := Continuous.subtype_mk
          ((e.continuousOn.comp_continuous continuous_subtypeVal fun y ↦ y.property.1)) _
        continuous_invFun := Continuous.subtype_mk
          (e.continuousOn_symm.comp_continuous continuous_subtypeVal fun z ↦ hρsub z.property) _ }
    have hconv : Convex ℝ (Metric.ball (e x) ρ) := convex_ball (e x) ρ
    have _ : ContractibleSpace (Metric.ball (e x) ρ) :=
      hconv.contractibleSpace (Metric.nonempty_ball.mpr hρ)
    have _ : SimplyConnectedSpace (Metric.ball (e x) ρ) := inferInstance
    have hsc_W : SimplyConnectedSpace W := hW_homeo.toHomotopyEquiv.simplyConnectedSpace
    exact ⟨W, hW_open, hW_mem, hsc_W⟩
  choose W hW_open hW_mem hW_sc using hsc_nbhd
  -- Uniform Lebesgue number `3 * r` so every ball `B(x, 3 * r)` lies inside some `W y`.
  obtain ⟨R, hR_pos, hR_leb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hW_open
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hW_mem x⟩)
  let r : ℝ := R / 4
  have hr_pos : 0 < r := by positivity
  -- Cover `M` by finitely many path-connected open neighborhoods `V i` of diameter `< r / 2`.
  have hpc_ball : ∀ x : M, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ IsPathConnected V ∧
      V ⊆ Metric.ball x (r / 2) := by
    intro x
    refine ⟨pathComponentIn (Metric.ball x (r / 2)) x,
      Metric.isOpen_ball.pathComponentIn x,
      mem_pathComponentIn_self (Metric.mem_ball_self (half_pos hr_pos)),
      isPathConnected_pathComponentIn (Metric.mem_ball_self (half_pos hr_pos)),
      pathComponentIn_subset⟩
  choose V hV_open hV_mem hV_pc hV_sub using hpc_ball
  obtain ⟨F, hF_cov⟩ := isCompact_univ.elim_finite_subcover V hV_open
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hV_mem x⟩)
  -- For every `c : M`, pick a simply connected open set `W' c` containing `B(c, 3 * r)`.
  have hW'_exists : ∀ c : M, ∃ y : M, Metric.ball c (3 * r) ⊆ W y := fun c ↦ by
    obtain ⟨y, hy⟩ := hR_leb c (Set.mem_univ c)
    exact ⟨y, (Metric.ball_subset_ball (by dsimp only [r]; linarith)).trans hy⟩
  choose wIdx hwSub using hW'_exists
  -- Choose a base cover center `c0 ∈ F` with `x₀ ∈ V c0` and a path `q0` inside `V c0`.
  have hc0_exists : ∃ c, c ∈ F ∧ x₀ ∈ V c := by
    obtain ⟨c, hcF, hcx⟩ := Set.mem_iUnion₂.mp (hF_cov (Set.mem_univ x₀))
    exact ⟨c, hcF, hcx⟩
  let c0 : M := hc0_exists.choose
  have hc0_mem : c0 ∈ F := hc0_exists.choose_spec.1
  have hc0_V : x₀ ∈ V c0 := hc0_exists.choose_spec.2
  have hq0_exists : ∃ q : Path x₀ c0, ∀ t, q t ∈ V c0 :=
    (hV_pc c0).joinedIn _ hc0_V _ (hV_mem c0)
  let q0 : Path x₀ c0 := hq0_exists.choose
  have hq0_mem : ∀ t, q0 t ∈ V c0 := hq0_exists.choose_spec
  -- Path from `x₀` to each center `c`, choosing `q0` at `c0`.
  classical
  let baseP : ∀ c : M, Path x₀ c := fun c ↦
    if h : c = c0 then q0.cast rfl h else PathConnectedSpace.somePath x₀ c
  have hbaseP_c0 : baseP c0 = q0 := by
    simp [baseP]
  -- Pairs `(a, b)` with `dist a b < 2 * r` lie inside simply connected `W (wIdx a)`.
  have hpair_joined : ∀ a b : M, dist a b < 2 * r →
      ∃ e : Path a b, ∀ t, e t ∈ W (wIdx a) := by
    intro a b hab
    have haW : a ∈ W (wIdx a) := hwSub a (Metric.mem_ball_self (by positivity))
    have hbW : b ∈ W (wIdx a) := hwSub a (Metric.mem_ball.mpr (by rw [dist_comm]; linarith))
    have hpcW : PathConnectedSpace (W (wIdx a)) :=
      (simply_connected_iff_paths_homotopic.mp (hW_sc (wIdx a))).1
    let p := PathConnectedSpace.somePath (⟨a, haW⟩ : W (wIdx a)) ⟨b, hbW⟩
    exact ⟨p.map continuous_subtypeVal, fun t ↦ (p t).property⟩
  -- Define a canonical path `edge a b` inside `W (wIdx a)` when `dist a b < 2 * r`.
  let edge : ∀ a b : M, dist a b < 2 * r → Path a b :=
    fun a b h ↦ (hpair_joined a b h).choose
  have hedge_mem : ∀ (a b : M) (h : dist a b < 2 * r) (t : unitInterval),
      edge a b h t ∈ W (wIdx a) :=
    fun a b h ↦ (hpair_joined a b h).choose_spec
  -- Finite generating set: loops `[baseP a * edge a b * (baseP b)⁻¹]`.
  let genPairs : Finset (M × M) := (F ×ˢ F).filter (fun p ↦ dist p.1 p.2 < 2 * r)
  let genFn : M × M → FundamentalGroup M x₀ := fun p ↦
    if h : dist p.1 p.2 < 2 * r then
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (((baseP p.1).trans (edge p.1 p.2 h)).trans (baseP p.2).symm))
    else 1
  refine Group.fg_iff.mpr ⟨genPairs.image genFn, ?_, Set.toFinite _⟩
  rw [eq_top_iff]
  intro g _
  -- Represent `g` by a loop `γ : Path x₀ x₀`.
  obtain ⟨γ, rfl⟩ : ∃ γ : Path x₀ x₀,
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g := by
    obtain ⟨γ, hγ⟩ := Quotient.exists_rep (FundamentalGroup.toPath g)
    refine ⟨γ, ?_⟩
    change FundamentalGroup.fromPath ⟦γ⟧ = g
    rw [hγ]
  -- Two paths `p₁, p₂` from `u` to `v` inside `W y` are homotopic rel endpoints.
  have hhom_in_W : ∀ {y u v : M} (p₁ p₂ : Path u v),
      (∀ t, p₁ t ∈ W y) → (∀ t, p₂ t ∈ W y) → Path.Homotopic p₁ p₂ := by
    intro y u v p₁ p₂ hp₁ hp₂
    let q₁ : Path (⟨u, p₁.source ▸ hp₁ 0⟩ : W y) ⟨v, p₁.target ▸ hp₁ 1⟩ :=
      { toFun := fun t ↦ ⟨p₁ t, hp₁ t⟩
        continuous_toFun := p₁.continuous.subtype_mk hp₁
        source' := Subtype.ext p₁.source
        target' := Subtype.ext p₁.target }
    let q₂ : Path (⟨u, p₁.source ▸ hp₁ 0⟩ : W y) ⟨v, p₁.target ▸ hp₁ 1⟩ :=
      { toFun := fun t ↦ ⟨p₂ t, hp₂ t⟩
        continuous_toFun := p₂.continuous.subtype_mk hp₂
        source' := Subtype.ext p₂.source
        target' := Subtype.ext p₂.target }
    have hsub := (simply_connected_iff_paths_homotopic.mp (hW_sc y)).2
      (⟨u, p₁.source ▸ hp₁ 0⟩ : W y) ⟨v, p₁.target ▸ hp₁ 1⟩
    have hq : Path.Homotopic q₁ q₂ :=
      Quotient.exact (@Subsingleton.elim _ hsub ⟦q₁⟧ ⟦q₂⟧)
    let inc : C(W y, M) := ⟨Subtype.val, continuous_subtypeVal⟩
    have hm1 : q₁.map inc.continuous = p₁ := by ext t; rfl
    have hm2 : q₂.map inc.continuous = p₂ := by ext t; rfl
    have hmap := hq.map inc
    rwa [hm1, hm2] at hmap
  -- Pick `N ≥ 1` so each `1/N` step of `γ` has diameter `< r / 2`.
  have huc := isCompact_univ.uniformContinuousOn_of_continuous γ.continuous.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (r / 2) (half_pos hr_pos)
  obtain ⟨N, hN_pos, hN_lt⟩ : ∃ N : ℕ, 0 < N ∧ (1 : ℝ) / N < δ := by
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ_pos
    exact ⟨m + 1, Nat.succ_pos m, by simpa using hm⟩
  -- Grid points `t k = k / N ∈ I` for `k = 0, ..., N`.
  let tPt : Fin (N + 1) → unitInterval := fun k ↦
    ⟨(k.val : ℝ) / N, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ k.isLt) (Nat.cast_nonneg _)⟩
  -- For each grid index `k`, pick `c k ∈ F` with `γ (tPt k) ∈ V (c k)`, using `c0` at `0, N`.
  have hc_exists : ∀ k : Fin (N + 1), ∃ c, c ∈ F ∧ γ (tPt k) ∈ V c := fun k ↦ by
    obtain ⟨c, hcF, hcx⟩ := Set.mem_iUnion₂.mp (hF_cov (Set.mem_univ (γ (tPt k))))
    exact ⟨c, hcF, hcx⟩
  let c : Fin (N + 1) → M := fun k ↦
    if k.val = 0 ∨ k.val = N then c0 else (hc_exists k).choose
  have hc_eq0 : ∀ k : Fin (N + 1), k.val = 0 → c k = c0 := fun k hk ↦ by
    dsimp only [c]; split_ifs with h
    · rfl
    · exact absurd (.inl hk) h
  have hc_eqN : ∀ k : Fin (N + 1), k.val = N → c k = c0 := fun k hk ↦ by
    dsimp only [c]; split_ifs with h
    · rfl
    · exact absurd (.inr hk) h
  have hc_mem : ∀ k : Fin (N + 1), c k ∈ F := fun k ↦ by
    dsimp only [c]; split_ifs
    · exact hc0_mem
    · exact (hc_exists k).choose_spec.1
  have hc_V : ∀ k : Fin (N + 1), γ (tPt k) ∈ V (c k) := fun k ↦ by
    dsimp only [c]; split_ifs with hk
    · rcases hk with hk0 | hkN
      · have h0 : tPt k = 0 := Subtype.ext (by simp [tPt, hk0])
        simpa only [h0, γ.source] using hc0_V
      · have h1 : tPt k = 1 := Subtype.ext (by
          simp only [tPt, hkN, Set.Icc.coe_one]
          exact div_self (Nat.cast_ne_zero.mpr hN_pos.ne'))
        simpa only [h1, γ.target] using hc0_V
    · exact (hc_exists k).choose_spec.2
  -- For each `k`, choose a path `q k : Path (γ (tPt k)) (c k)` inside `V (c k)`.
  have hq_exists : ∀ k : Fin (N + 1), ∃ q : Path (γ (tPt k)) (c k), ∀ t, q t ∈ V (c k) :=
    fun k ↦ by
      obtain ⟨q, hq⟩ := (hV_pc (c k)).joinedIn _ (hc_V k) _ (hV_mem (c k))
      exact ⟨q, hq⟩
  let q : ∀ k : Fin (N + 1), Path (γ (tPt k)) (c k) := fun k ↦
    if hk0 : k.val = 0 then
      q0.cast (by rw [show tPt k = 0 from Subtype.ext (by simp [tPt, hk0])]; exact γ.source)
        (hc_eq0 k hk0)
    else if hkN : k.val = N then
      q0.cast (by
        have h1 : tPt k = 1 := Subtype.ext (by
          simp only [tPt, hkN, Set.Icc.coe_one]
          exact div_self (Nat.cast_ne_zero.mpr hN_pos.ne'))
        rw [h1]; exact γ.target)
        (hc_eqN k hkN)
    else (hq_exists k).choose
  have hq_mem : ∀ (k : Fin (N + 1)) (t : unitInterval), q k t ∈ V (c k) := fun k t ↦ by
    dsimp only [q]
    split_ifs with hk0 hkN
    · simp only [Path.cast_coe]; rw [hc_eq0 k hk0]; exact hq0_mem t
    · simp only [Path.cast_coe]; rw [hc_eqN k hkN]; exact hq0_mem t
    · exact (hq_exists k).choose_spec t
  -- Subpath of `γ` on `[k/N, (k+1)/N]`.
  let seg (k : Fin N) : Path (γ (tPt k.castSucc)) (γ (tPt k.succ)) :=
    { toFun := fun s ↦ γ ⟨((k.val : ℝ) + (s : ℝ)) / N,
        div_nonneg (add_nonneg (Nat.cast_nonneg _) s.property.1) (Nat.cast_nonneg _),
        div_le_one_of_le₀ (by
          have hk : (k.val : ℝ) + 1 ≤ N := by exact_mod_cast k.isLt
          linarith [s.property.2]) (Nat.cast_nonneg _)⟩
      continuous_toFun := γ.continuous.comp (Continuous.subtype_mk
        ((continuous_const.add continuous_subtypeVal).div_const _) _)
      source' := by congr 1; exact Subtype.ext (by simp [tPt])
      target' := by congr 1; exact Subtype.ext (by simp [tPt, Fin.succ]) }
  -- Key step bound: `dist (c k.castSucc) (c k.succ) < 2 * r`, and `seg k` is homotopic to
  -- `q k * edge * (q (k+1))⁻¹`.
  have hstep_dist : ∀ k : Fin N, dist (c k.castSucc) (c k.succ) < 2 * r := by
    intro k
    have h1 : dist (γ (tPt k.castSucc)) (c k.castSucc) < r / 2 :=
      Metric.mem_ball.mp (hV_sub _ (hc_V k.castSucc))
    have h2 : dist (γ (tPt k.succ)) (c k.succ) < r / 2 :=
      Metric.mem_ball.mp (hV_sub _ (hc_V k.succ))
    have h12 : dist (γ (tPt k.castSucc)) (γ (tPt k.succ)) < r / 2 := by
      apply hδ (tPt k.castSucc) (Set.mem_univ _) (tPt k.succ) (Set.mem_univ _)
      rw [Subtype.dist_eq, Real.dist_eq]
      have hsub : ((k.val : ℝ) / N) - (((k.val : ℝ) + 1) / N) = -(1 / N) := by ring
      change |(k.val : ℝ) / N - ((k.val + 1 : ℕ) : ℝ) / N| < δ
      rw [Nat.cast_add, Nat.cast_one, hsub, abs_neg, abs_of_pos (by positivity)]
      exact hN_lt
    calc dist (c k.castSucc) (c k.succ)
        ≤ dist (c k.castSucc) (γ (tPt k.castSucc)) +
            dist (γ (tPt k.castSucc)) (γ (tPt k.succ)) +
            dist (γ (tPt k.succ)) (c k.succ) := dist_triangle4 _ _ _ _
      _ < r / 2 + r / 2 + r / 2 := by rw [dist_comm (c k.castSucc)]; linarith
      _ < 2 * r := by linarith
  have hseg_hom : ∀ k : Fin N,
      Path.Homotopic (seg k)
        (((q k.castSucc).trans (edge (c k.castSucc) (c k.succ) (hstep_dist k))).trans
          (q k.succ).symm) := by
    intro k
    refine hhom_in_W (y := wIdx (c k.castSucc)) _ _ ?_ ?_
    · intro s
      refine hwSub (c k.castSucc) (Metric.mem_ball.mpr ?_)
      have h1 : dist (γ (tPt k.castSucc)) (c k.castSucc) < r / 2 :=
        Metric.mem_ball.mp (hV_sub _ (hc_V k.castSucc))
      have h2 : dist (seg k s) (γ (tPt k.castSucc)) < r / 2 := by
        apply hδ _ (Set.mem_univ _) (tPt k.castSucc) (Set.mem_univ _)
        rw [Subtype.dist_eq, Real.dist_eq]
        have hsub : ((k.val : ℝ) + (s : ℝ)) / N - (k.val : ℝ) / N = (s : ℝ) / N := by ring
        change |((k.val : ℝ) + (s : ℝ)) / N - (k.val : ℝ) / N| < δ
        rw [hsub, abs_of_nonneg (div_nonneg s.property.1 (Nat.cast_nonneg _))]
        exact (div_le_div_of_nonneg_right s.property.2 (Nat.cast_nonneg _)).trans_lt hN_lt
      calc dist (seg k s) (c k.castSucc)
          ≤ dist (seg k s) (γ (tPt k.castSucc)) + dist (γ (tPt k.castSucc)) (c k.castSucc) :=
            dist_triangle _ _ _
        _ < 3 * r := by linarith
    · intro s
      have hq1_W : ∀ t, q k.castSucc t ∈ W (wIdx (c k.castSucc)) := fun t ↦
        hwSub _ (Metric.mem_ball.mpr
          ((Metric.mem_ball.mp (hV_sub _ (hq_mem k.castSucc t))).trans (by linarith)))
      have hq2_W : ∀ t, (q k.succ).symm t ∈ W (wIdx (c k.castSucc)) := fun t ↦ by
        refine hwSub _ (Metric.mem_ball.mpr ?_)
        have ht : dist ((q k.succ).symm t) (c k.succ) < r / 2 :=
          Metric.mem_ball.mp (hV_sub _ (hq_mem k.succ (unitInterval.symm t)))
        calc dist ((q k.succ).symm t) (c k.castSucc)
            ≤ dist ((q k.succ).symm t) (c k.succ) + dist (c k.succ) (c k.castSucc) :=
              dist_triangle _ _ _
          _ < 3 * r := by rw [dist_comm (c k.succ)]; linarith [hstep_dist k]
      have htrans_mem : ∀ {u v w : M} (p₁ : Path u v) (p₂ : Path v w)
          (h₁ : ∀ t, p₁ t ∈ W (wIdx (c k.castSucc)))
          (h₂ : ∀ t, p₂ t ∈ W (wIdx (c k.castSucc))) (t : unitInterval),
          (p₁.trans p₂) t ∈ W (wIdx (c k.castSucc)) := fun p₁ p₂ h₁ h₂ t ↦ by
        rw [Path.trans_apply]; split_ifs
        · exact h₁ _
        · exact h₂ _
      exact htrans_mem _ _ (htrans_mem _ _ hq1_W (hedge_mem _ _ (hstep_dist k))) hq2_W s
  -- Prefix path `γ` on `[0, m / N]` for `m ≤ N`.
  let pref (m : Fin (N + 1)) : Path x₀ (γ (tPt m)) :=
    { toFun := fun s ↦ γ ⟨(m.val : ℝ) * (s : ℝ) / N,
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) s.property.1) (Nat.cast_nonneg _),
        div_le_one_of_le₀ (by
          have hm : (m.val : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ m.isLt
          have : (m.val : ℝ) * (s : ℝ) ≤ (m.val : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left s.property.2 (Nat.cast_nonneg _)
          linarith) (Nat.cast_nonneg _)⟩
      continuous_toFun := γ.continuous.comp (Continuous.subtype_mk
        ((continuous_const.mul continuous_subtypeVal).div_const _) _)
      source' := (congrArg γ (Subtype.ext (by simp))).trans γ.source
      target' := by
        congr 1; exact Subtype.ext (by simp [tPt]) }
  -- Track `[pref m * q m * (baseP (c m))⁻¹] ∈ H`.
  let H : Subgroup (FundamentalGroup M x₀) := Subgroup.closure (genPairs.image genFn : Set _)
  let prefixLoop (m : Fin (N + 1)) : FundamentalGroup M x₀ :=
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((pref m).trans ((q m).trans (baseP (c m)).symm)))
  have hpref_mem : ∀ m : Fin (N + 1), prefixLoop m ∈ H := by
    intro ⟨m, hm⟩
    induction m with
    | zero =>
      have h1 : prefixLoop ⟨0, hm⟩ = 1 := by
        change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk _) =
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl x₀))
        congr 1
        have ht0 : γ (tPt ⟨0, hm⟩) = x₀ := by
          rw [show tPt ⟨0, hm⟩ = 0 from Subtype.ext (by simp [tPt])]
          exact γ.source
        have hc0_eq : c ⟨0, hm⟩ = c0 := hc_eq0 ⟨0, hm⟩ rfl
        have hpref0 : pref ⟨0, hm⟩ = (Path.refl x₀).cast rfl ht0 := by
          ext s; simp only [pref, Path.cast_coe, Path.refl_apply, Path.coe_mk_mk]
          exact (congrArg γ (Subtype.ext (by simp))).trans γ.source
        have hq0_eq : q ⟨0, hm⟩ = q0.cast ht0 hc0_eq := by
          simp only [q, ↓reduceDIte]
        have hb0_eq : baseP (c ⟨0, hm⟩) = q0.cast rfl hc0_eq := by
          simp only [baseP, hc0_eq, ↓reduceDIte]
        exact path_quotient_cancel_right ht0 hc0_eq (Path.refl x₀) q0 _ _ _
          hpref0 hq0_eq hb0_eq
      rw [h1]; exact H.one_mem
    | succ k ih =>
      have hk_lt : k < N := Nat.lt_of_succ_lt_succ hm
      let kFin : Fin N := ⟨k, hk_lt⟩
      have hih : prefixLoop kFin.castSucc ∈ H := ih (Nat.lt_of_succ_lt hm)
      have hgen : genFn (c kFin.castSucc, c kFin.succ) ∈ H :=
        Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨(c kFin.castSucc, c kFin.succ),
            Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨hc_mem _, hc_mem _⟩, hstep_dist kFin⟩,
            rfl⟩))
      have hpref_succ :
          Path.Homotopic (pref kFin.succ) ((pref kFin.castSucc).trans (seg kFin)) := by
        let f_val : unitInterval → ℝ := fun s ↦
          if (s : ℝ) ≤ 1 / 2 then (2 * (s : ℝ)) * (k : ℝ) / ((k : ℝ) + 1)
          else ((k : ℝ) + (2 * (s : ℝ) - 1)) / ((k : ℝ) + 1)
        have hf_mem : ∀ s : unitInterval, f_val s ∈ unitInterval := fun s ↦ by
          dsimp only [f_val]; split_ifs with hs
          · exact ⟨div_nonneg (mul_nonneg (mul_nonneg (by norm_num) s.property.1)
              (Nat.cast_nonneg k))
              (by positivity),
              div_le_one_of_le₀ (by
                have h2s : 2 * (s : ℝ) ≤ 1 := by linarith
                nlinarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)⟩
          · exact ⟨div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity),
              div_le_one_of_le₀ (by linarith [s.property.2]) (by positivity)⟩
        let f_reparam : unitInterval → unitInterval := fun s ↦ ⟨f_val s, hf_mem s⟩
        have hf_cont : Continuous f_reparam := by
          refine Continuous.subtype_mk (Continuous.if_le
            (((continuous_const.mul continuous_subtypeVal).mul continuous_const).div_const _)
            ((continuous_const.add
              ((continuous_const.mul continuous_subtypeVal).sub continuous_const)).div_const _)
            continuous_subtypeVal continuous_const ?_) _
          intro s hs; dsimp; rw [hs]; ring
        have hcomp : ∀ s : unitInterval, pref kFin.succ (f_reparam s) =
            ((pref kFin.castSucc).trans (seg kFin)) s := by
          intro s
          rw [Path.trans_apply]
          dsimp only [f_reparam, f_val]
          split_ifs with hs
          · simp only [pref, Path.coe_mk_mk]
            congr 1; ext; dsimp [kFin]
            field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]
            push_cast; ring
          · simp only [pref, seg, Path.coe_mk_mk]
            congr 1; ext; dsimp [kFin]
            field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]
            push_cast; ring
        have hf0 : f_reparam 0 = 0 := Subtype.ext (by simp [f_reparam, f_val])
        have hf1 : f_reparam 1 = 1 := Subtype.ext (by
          have hnot : ¬ (1 : ℝ) ≤ 1 / 2 := by norm_num
          simp only [f_reparam, f_val, Set.Icc.coe_one, hnot, ↓reduceIte]
          field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]
          ring)
        exact path_reparam_homotopic _ _ f_reparam hf_cont hf0 hf1 hcomp
      have hmul : prefixLoop ⟨k + 1, hm⟩ =
          genFn (c kFin.castSucc, c kFin.succ) * prefixLoop kFin.castSucc := by
        simp only [genFn, hstep_dist kFin, ↓reduceDIte]
        exact fundamentalGroup_prefix_step (pref kFin.castSucc) (pref ⟨k + 1, hm⟩)
          (seg kFin) (q kFin.castSucc) (q ⟨k + 1, hm⟩) (edge _ _ (hstep_dist kFin))
          (baseP (c kFin.castSucc)) (baseP (c ⟨k + 1, hm⟩)) hpref_succ (hseg_hom kFin)
      rw [hmul]
      exact H.mul_mem hgen hih
  -- At `m = N`, `pref N = γ`, `q N = q0`, `c N = c0`, and `baseP c0 = q0`.
  have hN_eq : prefixLoop ⟨N, Nat.lt_succ_self N⟩ =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) := by
    change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk _) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
    congr 1
    have htN : γ (tPt ⟨N, Nat.lt_succ_self N⟩) = x₀ := by
      have h1 : tPt ⟨N, Nat.lt_succ_self N⟩ = 1 := Subtype.ext (by
        simp only [tPt, Set.Icc.coe_one]
        exact div_self (Nat.cast_ne_zero.mpr hN_pos.ne'))
      rw [h1]
      exact γ.target
    have hcN_eq : c ⟨N, Nat.lt_succ_self N⟩ = c0 := hc_eqN ⟨N, Nat.lt_succ_self N⟩ rfl
    have hprefN : pref ⟨N, Nat.lt_succ_self N⟩ = γ.cast rfl htN := by
      ext s; simp only [pref, Path.cast_coe, Path.coe_mk_mk]
      congr 1; ext
      exact mul_div_cancel_left₀ (s : ℝ) (Nat.cast_ne_zero.mpr hN_pos.ne')
    have hqN_eq : q ⟨N, Nat.lt_succ_self N⟩ = q0.cast htN hcN_eq := by
      have hne : (⟨N, Nat.lt_succ_self N⟩ : Fin (N + 1)).val ≠ 0 := hN_pos.ne'
      simp only [q, hne, ↓reduceDIte]
    have hbN_eq : baseP (c ⟨N, Nat.lt_succ_self N⟩) = q0.cast rfl hcN_eq := by
      simp only [baseP, hcN_eq, ↓reduceDIte]
    exact path_quotient_cancel_right htN hcN_eq γ q0 _ _ _ hprefN hqN_eq hbN_eq
  rw [← hN_eq]
  exact hpref_mem ⟨N, Nat.lt_succ_self N⟩

end FundamentalGroupFG

/-! ### 4. Cohomological rank pinning via `ZMod 2` local homology -/

section CohomologicalRankPin

/-- Canonical multiplicative isomorphism
`Multiplicative (Fin r → ℤ) ≃* (Fin r → Multiplicative ℤ)`. -/
def multiplicativePiIntMulEquivPiMultiplicativeInt (r : ℕ) :
    Multiplicative (Fin r → ℤ) ≃* (Fin r → Multiplicative ℤ) where
  toFun g i := Multiplicative.ofAdd (Multiplicative.toAdd g i)
  invFun f := Multiplicative.ofAdd (fun i ↦ Multiplicative.toAdd (f i))
  left_inv g := rfl
  right_inv f := rfl
  map_mul' g₁ g₂ := by ext i; rfl

/-- If a compact connected topological `n`-manifold `M : Type` (`1 ≤ n`) admits a contractible
universal covering map `P : X → M` whose deck transformation group is isomorphic to
`Multiplicative (Fin r → ℤ)`, then `r = n`.

The proof avoids any orientability hypothesis by comparing `ZMod 2` singular homology of `M` with
group homology of `ℤ^r`:
- Every automorphism of `localHomology (ZMod 2) {x₀} n ≅ ZMod 2` fixes the unique nonzero
  element `1`, so `H_n(M; ZMod 2)` is nontrivial
  (`TauCeti.mem_range_localHomologySystemCone_π_app_iff`),
  ruling out `r < n` via `TauCeti.isZero_groupHomology_pi_multiplicative_int`.
- For `n < r`, `H_r(M; ZMod 2)` vanishes by `TauCeti.isZero_singularHomology_of_compactSpace`,
  contradicting `finrank H_r(ℤ^r; ZMod 2) = 1`. -/
theorem rank_eq_dim_of_contractible_universalCover {n r : ℕ} (hn : 1 ≤ n)
    {M X : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [TopologicalSpace X] [ContractibleSpace X]
    {P : X → M} (hP : TopologicalSpace.IsUniversalCoveringMap P)
    (he : Nonempty (deck P ≃* Multiplicative (Fin r → ℤ))) :
    r = n := by
  obtain ⟨e_raw⟩ := he
  let e : deck P ≃* (Fin r → Multiplicative ℤ) :=
    e_raw.trans (multiplicativePiIntMulEquivPiMultiplicativeInt r)
  let N : ModuleCat.{0} (ZMod 2) := ModuleCat.of (ZMod 2) (ZMod 2)
  let E := EuclideanSpace ℝ (Fin n)
  have hdim : Module.finrank ℝ E = n := finrank_euclideanSpace_fin
  -- Isomorphism `H_k(M; ZMod 2) ≅ H_k(Fin r → Multiplicative ℤ; ZMod 2)` for every `k : ℕ`.
  have hH_iso : ∀ k : ℕ,
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) k).obj N).obj
        (TopCat.of M)) ≅
      groupHomology (Rep.trivial (ZMod 2) (Fin r → Multiplicative ℤ) (ZMod 2)) k := by
    intro k
    have hq : IsQuotientCoveringMap (TopCat.ofHom ⟨P, hP.1.continuous⟩) (deck P) :=
      hP.isQuotientCoveringMap
    let iso1 : ((TauCeti.singularChains (ZMod 2)).obj (TopCat.of M)).homology k ≅
        groupHomology (Rep.trivial (ZMod 2) (deck P) (ZMod 2)) k :=
      hq.singularHomologyIsoGroupHomology (ZMod 2) k
    let iso2 : groupHomology (Rep.trivial (ZMod 2) (deck P) (ZMod 2)) k ≅
        groupHomology (Rep.trivial (ZMod 2) (Fin r → Multiplicative ℤ) (ZMod 2)) k :=
      groupHomology.mapIso e (LinearEquiv.refl (ZMod 2) (ZMod 2)) (fun _ ↦ rfl) k
    exact iso1 ≪≫ iso2
  -- Show `H_n(M; ZMod 2)` is NOT zero via `ZMod 2` local homology.
  have hHn_not_zero : ¬ Limits.IsZero
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj N).obj
        (TopCat.of M)) := by
    intro hzero
    obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    let isoLoc : TauCeti.localHomology N ({x₀} : Set M) (m + 1) ≅ N :=
      TauCeti.singularHomologyComplSingletonIsoOfFinrankEq N
        (chartAt E x₀) (mem_chart_source E x₀) hdim
    let z₀ : (TauCeti.localHomology N ({x₀} : Set M) (m + 1) : ModuleCat.{0} (ZMod 2)) :=
      isoLoc.inv (1 : ZMod 2)
    have hz₀_ne : z₀ ≠ 0 := by
      intro h0
      have h1 : (1 : ZMod 2) = 0 := by
        have := congrArg isoLoc.hom h0
        simp [z₀] at this
      exact one_ne_zero h1
    -- Every loop transport fixes `z₀`, since `1` is the unique nonzero element of `ZMod 2`.
    have hz₀_inv : ∀ g : FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk x₀,
        TauCeti.localHomologyTransport N M E (m + 1) g z₀ = z₀ := by
      intro g
      set w : ZMod 2 := isoLoc.hom (TauCeti.localHomologyTransport N M E (m + 1) g z₀)
      have hw_ne : w ≠ 0 := by
        intro hw0
        have htr0 : TauCeti.localHomologyTransport N M E (m + 1) g z₀ = 0 := by
          have := congrArg isoLoc.inv hw0
          simpa [w] using this
        have hback := congrArg (TauCeti.localHomologyTransport N M E (m + 1) (inv g)) htr0
        rw [← ConcreteCategory.comp_apply, ← TauCeti.localHomologyTransport_comp,
          IsIso.hom_inv_id, TauCeti.localHomologyTransport_id, ConcreteCategory.id_apply,
          map_zero] at hback
        exact hz₀_ne hback
      have hw1 : w = (1 : ZMod 2) := by
        generalize hw : w = z at hw_ne ⊢
        fin_cases z
        · exact absurd rfl hw_ne
        · rfl
      have := congrArg isoLoc.inv hw1
      simpa [w, z₀] using this
    obtain ⟨γ, hγ⟩ := (TauCeti.mem_range_localHomologySystemCone_π_app_iff N hdim
      (FundamentalGroupoid.mk x₀) z₀).mpr hz₀_inv
    -- Yet `localHomology N univ (m + 1) ≅ H_{m+1}(M; ZMod 2)` is zero, forcing `z₀ = 0`.
    have : IsEmpty (TopPair.ofSubset ((Set.univ : Set M)ᶜ : Set (TopCat.of M))).snd := by
      simp only [Set.compl_univ]
      exact inferInstanceAs (IsEmpty (∅ : Set M))
    let eπ := asIso ((TopPair.ofSubset
      ((Set.univ : Set M)ᶜ : Set (TopCat.of M))).singularHomologyπ N (m + 1))
    have hloc_zero : Limits.IsZero (TauCeti.localHomology N (Set.univ : Set M) (m + 1)) :=
      hzero.of_iso eπ.symm
    have hγ0 : γ = 0 := (ModuleCat.subsingleton_of_isZero hloc_zero).elim γ 0
    rw [hγ0, map_zero] at hγ
    exact hz₀_ne hγ.symm
  -- Compare `r` and `n` by trichotomy.
  rcases lt_trichotomy r n with hlt | heq | hgt
  · exfalso
    have hz : Limits.IsZero
        (groupHomology (Rep.trivial (ZMod 2) (Fin r → Multiplicative ℤ) (ZMod 2)) n) :=
      TauCeti.isZero_groupHomology_pi_multiplicative_int (ZMod 2)
        (by simpa using hlt : Nat.card (Fin r) < n)
    exact hHn_not_zero (hz.of_iso (hH_iso n))
  · exact heq
  · exfalso
    have hzM : Limits.IsZero
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) r).obj N).obj
          (TopCat.of M)) :=
      TauCeti.isZero_singularHomology_of_compactSpace N hdim hgt
    have hzG : Limits.IsZero
        (groupHomology (Rep.trivial (ZMod 2) (Fin r → Multiplicative ℤ) (ZMod 2)) r) :=
      hzM.of_iso (hH_iso r).symm
    have hsub : Subsingleton
        (groupHomology (Rep.trivial (ZMod 2) (Fin r → Multiplicative ℤ) (ZMod 2)) r) :=
      ModuleCat.subsingleton_of_isZero hzG
    have hfr0 : Module.finrank (ZMod 2)
        (groupHomology (Rep.trivial (ZMod 2) (Fin r → Multiplicative ℤ) (ZMod 2)) r) = 0 :=
      Module.finrank_zero_of_subsingleton
    have hfr1 : Module.finrank (ZMod 2)
        (groupHomology (Rep.trivial (ZMod 2) (Fin r → Multiplicative ℤ) (ZMod 2)) r) = 1 := by
      rw [TauCeti.finrank_groupHomology_pi_multiplicative_int (ZMod 2) (Fin r) r]
      simp
    omega

end CohomologicalRankPin

end Dynamics
