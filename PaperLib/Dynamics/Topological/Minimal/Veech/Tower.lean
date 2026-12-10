/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import PaperLib.Dynamics.Topological.Minimal.Veech.Relative
import PaperLib.Dynamics.Minimal.Equicontinuous.FactorQuotient
import PaperLib.Topology.Metrizable.ClosedGluing
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# The almost-isometric tower for a point-distal flow

Record each stage by a metrizable factor of a fixed minimal left ideal. On a residual
subset of the ideal its projection is constant on the fibers of the original observation.
Countable joins preserve this condition.

An opening step records clopen lifts of interiors of images of basic open sets. This gives
an almost one-to-one extension. The next step can then take the relative equicontinuous
factor. We track the image of the distinguished fiber in the original space. Each strict
decrease uses a different basic open set. Two consecutive stationary steps therefore
occur below the first uncountable ordinal. At that point the tower maps onto the
original flow. The residual condition gives a singleton fiber of this last map.

## References

* W. A. Veech, *Point-distal flows*, Amer. J. Math. 92 (1970), 205–242.
* R. Ellis, *The Veech structure theorem*, Trans. Amer. Math. Soc. 186 (1973), 203–218.
* J. de Vries, *Elements of Topological Dynamics*, Kluwer, 1993, Chapter VI.
-/

open Set Function TopologicalSpace MulAction
open scoped Topology Pointwise

noncomputable section

universe u v

open PaperLib.Veech.MinimalIdeal

/-! ### Metrizable factors of a common domain -/

namespace PaperLib.Veech

open Filter

structure Stage (G : Type v) [Group G] {M X : Type u} [TopologicalSpace M] [MulAction G M]
    (f : M → X) where
  Space : Type u
  [uni : UniformSpace Space]
  [cpt : CompactSpace Space]
  [met : MetrizableSpace Space]
  [act : MulAction G Space]
  [cont : ContinuousConstSMul G Space]
  [minimal : MulAction.IsMinimal G Space]
  π : M → Space
  fac : IsFactorMap G π
  res : ∀ᶠ p in residual M, ∀ q, f p = f q → π p = π q

attribute [instance] Stage.uni Stage.cpt Stage.met Stage.act Stage.cont Stage.minimal

namespace Stage

variable {G : Type v} [Group G] {M : Type u} [TopologicalSpace M] [MulAction G M]
  {X : Type u} {f : M → X}

instance : Preorder (Stage G f) where
  le A B := ∀ ⦃p q⦄, B.π p = B.π q → A.π p = A.π q
  le_refl _ := fun _ _ h ↦ h
  le_trans _ _ _ h k := fun _ _ e ↦ h (k e)

variable {A B C : Stage G f}

def proj (_h : A ≤ B) (b : B.Space) : A.Space := A.π (surjInv B.fac.surjective b)

@[simp] theorem proj_π (h : A ≤ B) (p : M) : proj h (B.π p) = A.π p :=
  h (surjInv_eq B.fac.surjective _)

theorem proj_comp (h : A ≤ B) (k : B ≤ C) (c : C.Space) :
    proj h (proj k c) = proj (h.trans k) c := by
  obtain ⟨p, rfl⟩ := C.fac.surjective c
  simp only [proj_π]

theorem proj_refl (x : A.Space) : proj (le_refl A) x = x := by
  obtain ⟨p, rfl⟩ := A.fac.surjective x
  exact proj_π _ _

variable [CompactSpace M]

theorem proj_fac (h : A ≤ B) : IsFactorMap G (proj h) := by
  refine isFactorMap_iff.mpr ⟨B.fac.isQuotientMap.continuous_iff.mpr ?_, ?_, ?_⟩
  · rw [show proj h ∘ B.π = A.π from funext (proj_π h)]
    exact A.fac.continuous
  · intro a
    obtain ⟨p, rfl⟩ := A.fac.surjective a
    exact ⟨B.π p, proj_π h p⟩
  · intro g b
    obtain ⟨p, rfl⟩ := B.fac.surjective b
    rw [← B.fac.map_smul, proj_π, proj_π, A.fac.map_smul]

variable [T2Space M] [ContinuousConstSMul G M] [MulAction.IsMinimal G M]

/-- Realize a closed invariant relation as a stage when a metrizable observation separates
its equivalence classes. -/
theorem realize (G : Type v) [Group G] [MulAction G M] [ContinuousConstSMul G M]
    [MulAction.IsMinimal G M] (f : M → X)
    (r : M → M → Prop) (hr : Equivalence r) (hc : IsClosed {z : M × M | r z.1 z.2})
    (hi : ∀ g : G, ∀ ⦃p q⦄, r p q → r (g • p) (g • q))
    (ha : ∀ᶠ p in residual M, ∀ q, f p = f q → r p q)
    {Y : Type*} [TopologicalSpace Y] [MetrizableSpace Y]
    (c : M → Y) (cc : Continuous c) (h : ∀ p q, c p = c q → r p q) :
    ∃ B : Stage G f, ∀ p q, B.π p = B.π q ↔ r p q := by
  let s : Setoid M := ⟨r, hr⟩
  have : T2Space (Quotient s) := s.t2Space_quotient_of_isClosed hc
  let a := MulAction.quotientAction (s := s) hi
  have ca : ContinuousConstSMul G (Quotient s) := MulAction.continuousConstSMul_quotient hi
  have ma : MulAction.IsMinimal G (Quotient s) := MulAction.isMinimal_quotient hi
  have : CompactSpace (range c) := isCompact_iff_compactSpace.mp (isCompact_range cc)
  let e := rangeFactorization c
  have hs : Surjective e := rangeFactorization_surjective
  let d : range c → Quotient s := fun y ↦ Quotient.mk s (surjInv hs y)
  have hd (p : M) : d (e p) = Quotient.mk s p :=
    Quotient.sound (h _ _ (congrArg Subtype.val (surjInv_eq hs (e p))))
  have cd : Continuous d := by
    have hq := Topology.IsQuotientMap.of_surjective_continuous hs cc.rangeFactorization
    apply hq.continuous_iff.mpr
    rw [show d ∘ e = Quotient.mk s from funext hd]
    exact continuous_quotient_mk'
  have mt := cd.isProperMap.metrizableSpace_of_metrizableSpace (by
    intro z
    obtain ⟨p, rfl⟩ := Quotient.mk_surjective z
    exact ⟨_, hd p⟩)
  let uni : UniformSpace (Quotient s) := uniformSpaceOfCompactR1
  have he (g : G) (p : M) : Quotient.mk s (g • p) = g • Quotient.mk s p :=
    (MulAction.quotientAction_smul_mk hi g p).symm
  have hf : IsFactorMap G (Quotient.mk s) :=
    isFactorMap_iff.mpr ⟨continuous_quotient_mk', Quotient.mk_surjective, he⟩
  exact ⟨⟨Quotient s, Quotient.mk s, hf,
    ha.mono fun p hp q hq ↦ Quotient.sound (hp q hq)⟩,
    fun p q ↦ (show Quotient.mk s p = Quotient.mk s q ↔ s.r p q from Quotient.eq)⟩

theorem from_code (G : Type v) [Group G] [MulAction G M] [ContinuousConstSMul G M]
    [MulAction.IsMinimal G M] (f : M → X)
    {Y : Type*} [TopologicalSpace Y] [MetrizableSpace Y]
    (c : M → Y) (cc : Continuous c)
    (hi : ∀ (g : G) (p q : M), c p = c q → c (g • p) = c (g • q))
    (ha : ∀ᶠ p in residual M, ∀ q, f p = f q → c p = c q) :
    ∃ B : Stage G f, ∀ p q, B.π p = B.π q ↔ c p = c q :=
  realize G f (fun p q ↦ c p = c q) (Setoid.ker c).iseqv
    (isClosed_eq (cc.comp continuous_fst) (cc.comp continuous_snd))
    (fun g p q ↦ hi g p q) ha c cc (fun _ _ h ↦ h)

theorem join {ι : Type*} [Countable ι] (a : ι → Stage G f) :
    ∃ B : Stage G f, ∀ p q, B.π p = B.π q ↔ ∀ i, (a i).π p = (a i).π q := by
  let c (p : M) := fun i ↦ (a i).π p
  have m : MetrizableSpace (∀ i, (a i).Space) :=
    metrizableSpace_of_t3_secondCountable _
  have cc : Continuous c := continuous_pi fun i ↦ (a i).fac.continuous
  have hi (g : G) (p q : M) (h : c p = c q) : c (g • p) = c (g • q) := by
    funext i
    exact ((a i).fac.map_smul g p).trans
      ((congrArg (g • ·) (congrFun h i)).trans ((a i).fac.map_smul g q).symm)
  have ha := eventually_countable_forall.mpr fun i ↦ (a i).res
  obtain ⟨B, hb⟩ := from_code G f c cc hi
    (ha.mono fun p h q hq ↦ funext fun i ↦ h i q hq)
  exact ⟨B, fun p q ↦ (hb p q).trans funext_iff⟩

end Stage

end PaperLib.Veech

/-! ### Opening the fibers -/

namespace PaperLib.Veech

open Filter

variable {G : Type v} [Group G] {M : Type u} [TopologicalSpace M] [Semigroup M] [MinimalIdeal M]
  [MulAction G M] [ContinuousConstSMul G M] [IdealAction G M]

def kernel {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MulAction G Y]
    {g : M → Y} (hg : IsFactorMap G g) : FiberRelation M where
  toSetoid := Setoid.ker g
  closed := isClosed_eq (hg.continuous.comp continuous_fst) (hg.continuous.comp continuous_snd)
  left := by
    have hc : IsClosed {z : M × M | g z.1 = g z.2} :=
      isClosed_eq (hg.continuous.comp continuous_fst) (hg.continuous.comp continuous_snd)
    have hi : Invariant G {z : M × M | g z.1 = g z.2} := by
      intro t p q h
      change g (t • p) = g (t • q)
      rw [hg.map_smul, hg.map_smul, show g p = g q from h]
    exact fun t _ _ h ↦ IdealAction.stable hc hi t _ _ h

namespace Stage

variable [CompactSpace M] [T2Space M] [MulAction.IsMinimal G M]
  {X : Type u} [UniformSpace X] [CompactSpace X] [MetrizableSpace X]
  [MulAction G X] [ContinuousConstSMul G X] {f : M → X}

omit [CompactSpace M] [T2Space M] [MulAction.IsMinimal G M]
  [MinimalIdeal M] [ContinuousConstSMul G M] [MetrizableSpace X] in
theorem collapse (hf : IsFactorMap G f) {a b : M} (ha : IsDistalPt G (f a))
    (t : M) (h : f (t * a) = f (t * b)) : f a = f b := by
  let D := closure (orbit G (f a, f b))
  let C := {z : M × M | (f z.1, f z.2) ∈ D}
  have hc : IsClosed C := isClosed_closure.preimage
    ((hf.continuous.comp continuous_fst).prodMk (hf.continuous.comp continuous_snd))
  have hi : Invariant G C := by
    intro g p q hp
    change (f (g • p), f (g • q)) ∈ D
    rw [hf.map_smul, hf.map_smul]
    refine MapsTo.closure (f := fun z : X × X ↦ (g • z.1, g • z.2)) ?_
      ((continuous_fst.const_smul g).prodMk (continuous_snd.const_smul g)) hp
    rintro _ ⟨k, rfl⟩
    exact ⟨g * k, mul_smul g k (f a, f b)⟩
  have hm := IdealAction.stable hc hi t a b (subset_closure (mem_orbit_self _))
  change (f (t * a), f (t * b)) ∈ D at hm
  rw [h] at hm
  exact isDistalPt_iff.mp ha _ (proximal_iff_exists_mem_closure_orbit_diagonal.mpr ⟨_, hm⟩)

omit [Semigroup M] [MinimalIdeal M] [IdealAction G M] [UniformSpace X] [CompactSpace X]
  [MetrizableSpace X] [MulAction G X] [ContinuousConstSMul G X] in
private theorem image_open (A : Stage G f) {O : Set M} (ho : IsOpen O) (hne : O.Nonempty) :
    (interior (A.π '' O)).Nonempty := by
  obtain ⟨K, hk, _, h⟩ := A.fac.interior_image_nonempty ho hne
  exact h.mono (interior_mono (image_mono hk))

omit [Semigroup M] [MinimalIdeal M] [IdealAction G M] [UniformSpace X] [CompactSpace X]
  [MetrizableSpace X] [MulAction G X] [ContinuousConstSMul G X] in
private theorem test_generic (A : Stage G f) {W : Set A.Space} (ho : IsOpen W) (g : G) :
    ∀ᶠ p in residual M, ∀ q, A.π p = A.π q →
      (g • p ∈ closure (A.π ⁻¹' W) ↔ g • q ∈ closure (A.π ⁻¹' W)) := by
  let U := (fun y : A.Space ↦ g • y) ⁻¹' (W ∪ (closure W)ᶜ)
  have hu : IsOpen U :=
    (ho.union isClosed_closure.isOpen_compl).preimage (continuous_const_smul g)
  have hd : Dense U := by
    have hd' : Dense (W ∪ (closure W)ᶜ) := by
      intro p
      by_cases h : p ∈ closure W
      · exact closure_mono subset_union_left h
      · exact subset_closure (Or.inr h)
    apply dense_iff_inter_open.mpr
    intro O hO hne
    obtain ⟨_, ⟨p, hp, rfl⟩, hu⟩ := dense_iff_inter_open.mp hd' _
      ((Homeomorph.smul g).isOpenMap O hO) (hne.image _)
    exact ⟨p, hp, hu⟩
  refine eventually_residual.mpr ⟨A.π ⁻¹' U, (hu.preimage A.fac.continuous).isGδ,
    A.fac.dense_preimage hd, ?_⟩
  intro p hp q he
  have ep : A.π (g • p) = A.π (g • q) := by rw [A.fac.map_smul, A.fac.map_smul, he]
  change g • (A.π p) ∈ W ∪ (closure W)ᶜ at hp
  rw [← A.fac.map_smul] at hp
  rcases hp with hp | hp
  · exact iff_of_true (subset_closure hp) (subset_closure (ep ▸ hp : A.π (g • q) ∈ W))
  · have hsub : closure (A.π ⁻¹' W) ⊆ A.π ⁻¹' closure W :=
      closure_minimal (preimage_mono subset_closure) (isClosed_closure.preimage A.fac.continuous)
    exact iff_of_false (fun h ↦ hp (hsub h))
      (fun h ↦ hp (ep.symm ▸ (show A.π (g • q) ∈ closure W from hsub h)))

omit [Semigroup M] [MinimalIdeal M] [IdealAction G M] [UniformSpace X] [CompactSpace X]
  [MetrizableSpace X] [MulAction G X] [ContinuousConstSMul G X] in
private theorem test_contains (A : Stage G f) {O : Set M} (ho : IsOpen O) :
    O ⊆ closure (A.π ⁻¹' interior (A.π '' O)) := by
  intro p hp
  apply mem_closure_iff.mpr
  intro V hv h
  obtain ⟨y, hy⟩ := image_open A (hv.inter ho) ⟨p, h, hp⟩
  obtain ⟨q, hq, rfl⟩ := interior_subset hy
  exact ⟨q, hq.1, interior_mono (image_mono inter_subset_right) hy⟩

omit [Semigroup M] [MinimalIdeal M] [IdealAction G M] [UniformSpace X] [CompactSpace X]
  [MetrizableSpace X] [MulAction G X] [ContinuousConstSMul G X] in
private theorem test_hit (A : Stage G f) {O V : Set M} (ho : IsOpen O) (hv : IsOpen V)
    {p : M} (hp : p ∈ V) (hs : p ∈ closure (A.π ⁻¹' interior (A.π '' O))) (b : M) :
    ∃ (q : M) (g : G), q ∈ V ∧ g • b ∈ O ∧ A.π q = A.π (g • b) := by
  obtain ⟨r, hr, hr'⟩ := mem_closure_iff.mp hs V hv hp
  have hi := image_open A (hv.inter (isOpen_interior.preimage A.fac.continuous)) ⟨r, hr, hr'⟩
  obtain ⟨y, hy⟩ := hi
  obtain ⟨q, ⟨_, hq⟩, rfl⟩ := interior_subset hy
  obtain ⟨t, ht, he⟩ := interior_subset (show A.π q ∈ interior (A.π '' O) from hq)
  obtain ⟨_, ⟨g, rfl⟩, hg, hg'⟩ := (dense_orbit G b).exists_mem_open
    (ho.inter (isOpen_interior.preimage A.fac.continuous)) ⟨t, ht, he.symm ▸ hy⟩
  obtain ⟨v, ⟨hv', _⟩, hvq⟩ := interior_subset hg'
  exact ⟨v, g, hv', hg, hvq⟩

omit [Semigroup M] [MinimalIdeal M] [IdealAction G M] [UniformSpace X] [CompactSpace X]
  [MetrizableSpace X] [MulAction G X] [ContinuousConstSMul G X]
  [ContinuousConstSMul G M] [MulAction.IsMinimal G M] in
theorem almost_step {A B : Stage G f} (h : A ≤ B) (hne : Nonempty M)
    (ha : ∀ᶠ p in residual M, ∀ q, A.π p = A.π q → B.π p = B.π q) :
    IsAlmostOneToOneFactor G (proj h) := by
  obtain ⟨p, hp⟩ := (dense_of_mem_residual ha).nonempty
  refine isAlmostOneToOneFactor_iff.mpr ⟨proj_fac h, A.π p, B.π p, proj_π h p, ?_⟩
  intro z hz
  obtain ⟨q, rfl⟩ := B.fac.surjective z
  rw [proj_π] at hz
  exact (hp q hz.symm).symm

variable [Countable G] [ExtremallyDisconnected M]

theorem opening [MulAction.IsMinimal G X] (hf : IsFactorMap G f)
    (hx : IsDistalPt G (f base)) (A : Stage G f) :
    ∃ (B : Stage G f) (h : A ≤ B), IsAlmostOneToOneFactor G (proj h) ∧
      (kernel B.fac).Covered (kernel hf) := by
  classical
  obtain ⟨b, hb, _, hbase⟩ := exists_countable_basis X
  have : Countable b := hb.to_subtype
  let W (i : b) := interior (A.π '' (f ⁻¹' i.val))
  let C (i : b) := closure (A.π ⁻¹' W i)
  have co (i) : IsOpen (C i) :=
    ExtremallyDisconnected.open_closure _ (isOpen_interior.preimage A.fac.continuous)
  let test (i : b) (p : M) := if p ∈ C i then (1 : ℝ) else 0
  have ct (i) : Continuous (test i) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    by_cases hp : p ∈ C i
    · exact continuousAt_const.congr (show (fun _ : M ↦ (1 : ℝ)) =ᶠ[𝓝 p] test i from
        ((co i).eventually_mem hp).mono fun q hq ↦ (ite_eq_left hq).symm)
    · exact continuousAt_const.congr (show (fun _ : M ↦ (0 : ℝ)) =ᶠ[𝓝 p] test i from
        (isClosed_closure.isOpen_compl.eventually_mem hp).mono fun q hq ↦ (ite_eq_right hq).symm)
  let c (p : M) := (A.π p, fun j : G × b ↦ test j.2 (j.1 • p))
  have cc : Continuous c := A.fac.continuous.prodMk
    (continuous_pi fun j ↦ (ct j.2).comp (continuous_const_smul j.1))
  have hi (g : G) (p q : M) (he : c p = c q) : c (g • p) = c (g • q) := by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
    refine Prod.ext (by change A.π _ = A.π _; rw [A.fac.map_smul, A.fac.map_smul, h₁]) ?_
    funext j
    simpa only [c, mul_smul] using congrFun h₂ (j.1 * g, j.2)
  have ha : ∀ᶠ p in residual M, ∀ q, A.π p = A.π q → c p = c q := by
    have hh := eventually_countable_forall.mpr fun j : G × b ↦
      test_generic A (W := W j.2) isOpen_interior j.1
    filter_upwards [hh] with p hp q he
    refine Prod.ext he (funext fun j ↦ ?_)
    exact if_congr (hp j q he) rfl rfl
  obtain ⟨B, he⟩ := from_code G f c cc hi
    ((A.res.and ha).mono fun p h q hq ↦ h.2 q (h.1 q hq))
  have hle : A ≤ B := fun p q h ↦ congrArg Prod.fst ((he p q).mp h)
  have hgen : ∀ᶠ p in residual M, ∀ q, A.π p = A.π q → B.π p = B.π q :=
    ha.mono fun p hp q h ↦ (he p q).mpr (hp q h)
  have : Nonempty M := ⟨base⟩
  refine ⟨B, hle, almost_step hle ‹_› hgen, ?_⟩
  intro p q h
  let D := (kernel B.fac).graphs
  let l := fun z : M × M ↦ (z.1, f z.2)
  have cl : Continuous l := continuous_fst.prodMk (hf.continuous.comp continuous_snd)
  have hm : (p, f q) ∈ closure (l '' D) := by
    apply mem_closure_iff.mpr
    intro U hu hu'
    obtain ⟨V, O, hv, ho, hp, hq, hsub⟩ := isOpen_prod_iff.mp hu p (f q) hu'
    obtain ⟨I, hi', hqi, hiO⟩ := hbase.exists_subset_of_mem_open hq ho
    let i : b := ⟨I, hi'⟩
    have oi : IsOpen (f ⁻¹' i.val) := (hbase.isOpen hi').preimage hf.continuous
    have hq' : q ∈ C i := test_contains A oi hqi
    have ht : test i p = test i q := by
      simpa only [c, one_smul] using congrFun (congrArg Prod.snd ((he p q).mp h)) (1, i)
    have hp' : p ∈ C i := by
      by_contra hn
      simp [test, hn, hq'] at ht
    obtain ⟨v, g, hv', hg, hvq⟩ := test_hit A oi hv hp hp' base
    obtain ⟨t, ht⟩ := MinimalIdeal.solve v
    let k := t * (g • (base : M))
    have hk : (kernel A.fac).stab k := FiberRelation.stab.of_mul _ hvq ht
    obtain ⟨w, hw⟩ := (dense_of_mem_residual hgen).nonempty
    obtain ⟨s, hs⟩ := MinimalIdeal.solve w
    have hk' := (kernel B.fac).left s (hw _ (FiberRelation.stab.mul _ hk w))
    change B.π (s * w) = B.π (s * (w * k)) at hk'
    rw [← mul_assoc, hs] at hk'
    have hdist : IsDistalPt G (f (g • (base : M))) := by
      rw [hf.map_smul]
      exact isOrbitDistalPt_iff_isDistalPt.mp (hx.isOrbitDistalPt.smul g)
    have hfk : f (g • (base : M)) = f (v * (base * k)) := by
      refine collapse hf hdist (base * t) ?_
      rw [← mul_assoc v, mul_base, ← mul_assoc (base * t), mul_assoc base t v, ht, mul_base]
      exact congrArg f (mul_assoc base t _)
    exact ⟨_, hsub ⟨hv', hiO (hfk ▸ hg : f (v * (base * k)) ∈ I)⟩,
      (v, v * (base * k)), (kernel B.fac).graph hk', rfl⟩
  have hs := ((isClosed_closure (s := D)).isCompact.image cl).isClosed
  obtain ⟨⟨a, r⟩, hr, hr'⟩ := closure_minimal (image_mono (f := l) (subset_closure (s := D))) hs hm
  obtain ⟨rfl, he'⟩ := Prod.mk.inj hr'
  exact ⟨r, hr, he'⟩

end Stage

end PaperLib.Veech

/-! ### The isometric step and the stationary case -/

namespace PaperLib.Veech

open Filter
namespace Stage
variable {G : Type v} [Group G] [Countable G] {M : Type u} [TopologicalSpace M]
  [CompactSpace M] [T2Space M] [Semigroup M] [MinimalIdeal M] [ExtremallyDisconnected M]
  [MulAction G M] [ContinuousConstSMul G M] [MulAction.IsMinimal G M] [IdealAction G M]
  {X : Type u} [UniformSpace X] [CompactSpace X] [MetrizableSpace X]
  [MulAction G X] [ContinuousConstSMul G X] {f : M → X}

omit [Countable G] [ExtremallyDisconnected M] [MulAction.IsMinimal G M]
  [ContinuousConstSMul G M] [CompactSpace M] [T2Space M] [MinimalIdeal M] in
theorem kernel_equivariant {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MulAction G Y]
    {g : M → Y} (hg : IsFactorMap G g) : (kernel hg).Equivariant G := by
  intro t p q h
  change g (t • p) = g (t • q)
  rw [hg.map_smul, hg.map_smul, show g p = g q from h]

omit [Countable G] [ExtremallyDisconnected M] [ContinuousConstSMul G X] [CompactSpace X] in
theorem isometric_step (hf : IsFactorMap G f) (A : Stage G f)
    (cov : (kernel A.fac).Covered (kernel hf)) :
    ∃ (B : Stage G f) (h : A ≤ B), IsIsometricFactor G (proj h) ∧
      ∀ p q, B.π p = B.π q ↔ (kernel A.fac).Cut (kernel hf) p q := by
  let E := kernel A.fac
  let F := kernel hf
  let T := E.refine F cov
  have ht : T.Equivariant G :=
    E.cut_smul F cov (kernel_equivariant A.fac) (kernel_equivariant hf)
  obtain ⟨B, hb⟩ := realize G f T.r T.iseqv T.closed ht (A.res.mono fun p hp q h ↦
      ⟨hp q h, p, E.near_refl _, h⟩) (fun p ↦ (A.π p, f p))
      (A.fac.continuous.prodMk hf.continuous) (fun p q h ↦
        ⟨(Prod.mk.inj h).1, p, E.near_refl _, (Prod.mk.inj h).2⟩)
  have hle : A ≤ B := fun _ _ h ↦ ((hb _ _).mp h).1
  refine ⟨B, hle, isometric_of_control (proj_fac hle) ?_, hb⟩
  intro K hc hd
  let b : M × M → B.Space × B.Space := fun z ↦ (B.π z.1, B.π z.2)
  have cb : Continuous b :=
    (B.fac.continuous.comp continuous_fst).prodMk (B.fac.continuous.comp continuous_snd)
  obtain ⟨L, cl, il, nl, sl⟩ := E.separate F cov (kernel_equivariant A.fac)
    (kernel_equivariant hf) (hc.preimage cb) (by
      rintro ⟨p, q⟩ h hn
      exact hd _ (by
        change (B.π p, B.π q) ∈ K at h
        rwa [(hb p q).mpr hn] at h))
  refine ⟨b '' L, (cl.isCompact.image cb).isClosed, ?_, ?_, ?_⟩
  · rintro g _ _ ⟨⟨p, q⟩, h, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨(g • p, g • q), il g p q h, Prod.ext (B.fac.map_smul g p) (B.fac.map_smul g q)⟩
  · rintro z ⟨⟨p, q⟩, h, he⟩
    obtain ⟨hp, hq⟩ := Prod.mk.inj he
    exact nl _ h ((hb p q).mp (hp.trans hq.symm))
  · intro x y h hk
    obtain ⟨p, rfl⟩ := B.fac.surjective x
    obtain ⟨q, rfl⟩ := B.fac.surjective y
    rw [proj_π, proj_π] at h
    exact ⟨(p, q), sl p q h hk, rfl⟩

omit [Countable G] [ExtremallyDisconnected M] [MulAction.IsMinimal G M]
  [ContinuousConstSMul G M] in
theorem fixed_of_stationary (hf : IsFactorMap G f) (hx : IsDistalPt G (f base))
    (A : Stage G f) (cov : (kernel A.fac).Covered (kernel hf))
    (hall : ∀ p q, A.π p = A.π q → (kernel A.fac).Cut (kernel hf) p q) :
    ∀ p q, A.π p = A.π q → f p = f q := by
  let E := kernel A.fac
  let F := kernel hf
  let ms : MetricSpace X := metrizableSpaceMetric X
  let d : X → X → ℝ := @dist X ms.toDist
  have dc : Continuous (fun z : X × X ↦ d z.1 z.2) := @continuous_dist X ms.toPseudoMetricSpace
  let U (n : ℕ) := {z : M × M | ∃ g : G, d (g • f z.1) (g • f z.2) < 1 / (n + 1 : ℝ)}
  have ho (n) : IsOpen (U n) := by
    unfold U
    simp only [Set.ofPred_exists]
    exact isOpen_iUnion fun g ↦ isOpen_lt (dc.comp
      (((hf.continuous.comp continuous_fst).const_smul g).prodMk
        ((hf.continuous.comp continuous_snd).const_smul g))) continuous_const
  have hs (n) : FiberRelation.Stable (U n)ᶜ := by
    apply IdealAction.stable (G := G) (ho n).isClosed_compl
    rintro g p q h ⟨k, hk⟩
    refine h ⟨k * g, ?_⟩
    simpa only [hf.map_smul, mul_smul] using hk
  have hd (n) (p : M) : (p, p) ∈ U n := by
    refine ⟨1, ?_⟩
    rw [show d ((1 : G) • f p : X) ((1 : G) • f p) = 0 from @dist_self X ms.toPseudoMetricSpace _]
    positivity
  have hr (n) (p q k : M) (h : (p, q) ∈ U n) (hk : F.stab k) : (p, q * k) ∈ U n := by
    obtain ⟨g, hg⟩ := h
    have he : f q = f (q * k) := FiberRelation.stab.mul F hk q
    exact ⟨g, by change d (g • f p) (g • f (q * k)) < _; rwa [← he]⟩
  have hsep (p : M) (hp : ∀ n, (base, p) ∈ U n) : F.stab p := by
    apply isDistalPt_iff.mp hx
    refine proximal_iff.mpr fun V hV ↦ ?_
    have hid : @UniformContinuous X X ms.toUniformSpace ‹UniformSpace X› id :=
      @CompactSpace.uniformContinuous_of_continuous X X ms.toUniformSpace ‹UniformSpace X›
        ‹CompactSpace X› id continuous_id
    obtain ⟨ε, hε, hε'⟩ := (@Metric.mem_uniformity_dist X ms.toPseudoMetricSpace _).mp (hid hV)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨g, hg⟩ := hp n
    exact ⟨g, hε' (hg.trans hn)⟩
  have hfix (p : M) (hp : E.stab p) : F.stab p := by
    have he : f base = f (base * p) := E.strict F cov U ho hs hd hr hsep hall p hp
    have hrel : f (base * base) = f (base * p) := by rw [mul_base]; exact he
    exact collapse hf hx base hrel
  intro p q hpq
  obtain ⟨r, hr, he⟩ := cov hpq
  have hsub : E.graphs ⊆ {z : M × M | F.r z.1 z.2} := by
    rintro ⟨a, b⟩ ⟨k, hk, ht⟩
    change a * k = b at ht
    subst b
    exact FiberRelation.stab.mul F (hfix k hk) a
  exact F.trans (closure_minimal hsub F.closed hr) he

/-- The part of the distinguished fiber still visible in the original space. -/
def traceSet (A : Stage G f) : Set X := f '' {p | A.π base = A.π p}

omit [Countable G] [ExtremallyDisconnected M] [ContinuousConstSMul G X]
  [MulAction.IsMinimal G M] [ContinuousConstSMul G M] [CompactSpace X] in
theorem equal_after_base (hf : IsFactorMap G f) (B : Stage G f) {p q : M} (h : f p = f q) :
    B.π (base * p) = B.π (base * q) := by
  have : Nonempty M := ⟨base⟩
  obtain ⟨w, hw⟩ := (dense_of_mem_residual B.res).nonempty
  obtain ⟨t, ht⟩ := MinimalIdeal.solve p
  obtain ⟨s, hs⟩ := MinimalIdeal.solve (w * t)
  have h' : f (w * t * p) = f (w * t * q) := (kernel hf).left _ h
  rw [mul_assoc, ht, mul_base] at h'
  have h'' : B.π (w * t * p) = B.π (w * t * q) := by
    rw [mul_assoc, ht, mul_base]
    exact hw _ h'
  have he : B.π (s * (w * t * p)) = B.π (s * (w * t * q)) := (kernel B.fac).left s h''
  rwa [← mul_assoc s (w * t) p, ← mul_assoc s (w * t) q, hs] at he

omit [Countable G] [ExtremallyDisconnected M] [MulAction.IsMinimal G M]
  [ContinuousConstSMul G M] in
theorem stationary (hf : IsFactorMap G f) (hx : IsDistalPt G (f base))
    (A B : Stage G f) (cov : (kernel A.fac).Covered (kernel hf))
    (hb : ∀ p q, B.π p = B.π q ↔ (kernel A.fac).Cut (kernel hf) p q)
    (hs : A.traceSet ⊆ B.traceSet) : ∀ p q, A.π p = A.π q → f p = f q := by
  let E := kernel A.fac
  let F := kernel hf
  apply fixed_of_stationary hf hx A cov
  intro p q h
  obtain ⟨t, ht⟩ := MinimalIdeal.solve p
  have he : A.π base = A.π (t * q) := FiberRelation.stab.of_mul E h ht
  obtain ⟨r, hr, hr'⟩ := hs ⟨_, he, rfl⟩
  have hEq : B.π base = B.π (base * (t * q)) := by
    rw [← equal_after_base hf B hr']
    have hh : B.π (base * base) = B.π (base * r) := (kernel B.fac).left base hr
    rwa [mul_base] at hh
  have hmul : B.π (base * p * base) = B.π (base * p * (base * (t * q))) :=
    (kernel B.fac).left _ hEq
  rw [mul_base, ← mul_assoc, mul_base, ← mul_assoc, undo ht] at hmul
  have hcut := (hb _ _).mp hmul
  have hn := (E.cut_iff F cov hcut.1).mp hcut
  apply (E.cut_iff F cov h).mpr
  simpa only [FiberRelation.reduced] using hn

def Reached (A : Stage G f) : Prop := ∀ p q, A.π p = A.π q → f p = f q

def Step {A B : Stage G f} (h : A ≤ B) : Prop :=
  IsAlmostOneToOneFactor G (proj h) ∨ IsIsometricFactor G (proj h)

theorem advance [MulAction.IsMinimal G X] (hf : IsFactorMap G f)
    (hx : IsDistalPt G (f base)) (A : Stage G f) :
    ∃ (B : Stage G f) (h : A ≤ B), Step h ∧
      ((kernel A.fac).Covered (kernel hf) → A.traceSet ⊆ B.traceSet → A.Reached) ∧
      (¬ (kernel A.fac).Covered (kernel hf) → (kernel B.fac).Covered (kernel hf)) := by
  by_cases hc : (kernel A.fac).Covered (kernel hf)
  · obtain ⟨B, h, hi, hb⟩ := isometric_step hf A hc
    exact ⟨B, h, Or.inr hi, fun _ ↦ stationary hf hx A B hc hb, fun hn ↦ (hn hc).elim⟩
  · obtain ⟨B, h, ha, hb⟩ := opening hf hx A
    exact ⟨B, h, Or.inl ha, fun h' ↦ (hc h').elim, fun _ ↦ hb⟩

end Stage

end PaperLib.Veech

/-! ### Countable termination -/

namespace PaperLib.Veech

open Order Cardinal

private theorem countable_below {i : Ordinal.{0}} (hi : i < Ordinal.omega 1) :
    Countable (Iio i) := by
  rw [← mk_le_aleph0_iff, Ordinal.cardinalMk_Iio, ← lift_aleph0.{1,0}, lift_le]
  exact lt_aleph_one_iff.mp (lt_omega_iff_card_lt.mp hi)

private theorem stationary_pair {X : Type u} [TopologicalSpace X] [SecondCountableTopology X]
    (T : Ordinal.{0} → Set X) (closed : ∀ i, IsClosed (T i))
    (dec : ∀ i j, i ≤ j → j < Ordinal.omega 1 → T j ⊆ T i) :
    ∃ i, i < Ordinal.omega 1 ∧ T i ⊆ T (succ i) ∧ T (succ i) ⊆ T (succ (succ i)) := by
  classical
  obtain ⟨b, hb, _, basis⟩ := exists_countable_basis X
  let J := {i : Ordinal.{0} | i < Ordinal.omega 1 ∧ ¬ T i ⊆ T (succ i)}
  have hit (i : J) : ∃ V ∈ b, (V ∩ T i).Nonempty ∧ V ⊆ (T (succ i.val))ᶜ := by
    obtain ⟨x, hx, hn⟩ := not_subset.mp i.property.2
    obtain ⟨V, hv, h, sub⟩ := basis.exists_subset_of_mem_open hn
      (closed (succ i.val)).isOpen_compl
    exact ⟨V, hv, ⟨x, h, hx⟩, sub⟩
  choose U hu hs using hit
  have hneq (i j : J) (h : i.val < j.val) : U i ≠ U j := by
    intro he
    obtain ⟨x, hx, ht⟩ := (hs j).1
    exact (hs i).2 (he.symm ▸ hx) (dec _ _ (succ_le_of_lt h) j.property.1 ht)
  have hinj : Injective U := by
    intro i j he
    exact Subtype.ext (le_antisymm (le_of_not_gt fun h ↦ hneq _ _ h he.symm)
      (le_of_not_gt fun h ↦ hneq _ _ h he))
  have hj : J.Countable := by
    rw [← countable_coe_iff, ← countable_univ_iff]
    exact (hb.preimage hinj).mono fun i _ ↦ hu i
  have hunc : ¬ (Iio (Ordinal.omega.{0} 1)).Countable := by
    rw [← countable_coe_iff, ← mk_le_aleph0_iff, Ordinal.cardinalMk_Iio, Ordinal.card_omega,
      ← lift_aleph0.{1,0}, lift_le]
    exact not_le_of_gt aleph0_lt_aleph_one
  obtain ⟨i, hi, hn⟩ := not_subset.mp (show ¬ Iio (Ordinal.omega 1) ⊆ J ∪ succ ⁻¹' J from
    fun h ↦ hunc ((hj.union (hj.preimage succ_injective)).mono h))
  exact ⟨i, hi, Classical.byContradiction fun h ↦ hn (Or.inl ⟨hi, h⟩),
    Classical.byContradiction fun h ↦ hn (Or.inr ⟨(isSuccLimit_omega 1).succ_lt hi, h⟩)⟩

namespace Stage

variable {G : Type v} [Group G] {M : Type u} [TopologicalSpace M] [MulAction G M]
  {X : Type u} {f : M → X}

structure Chain (G : Type v) [Group G] {M X : Type u} [TopologicalSpace M] [MulAction G M]
    (f : M → X) where
  height : Ordinal.{0}
  stage : Ordinal.{0} → Stage G f
  mono : ∀ ⦃i j⦄, i ≤ j → j ≤ height → stage i ≤ stage j
  start : ∀ p q, (stage 0).π p = (stage 0).π q
  step : ∀ i, ∀ h : i < height, Step (mono (le_succ i) (succ_le_of_lt h))
  limit : ∀ i, i ≤ height → IsSuccLimit i → ∀ p q,
    (∀ j < i, (stage j).π p = (stage j).π q) → (stage i).π p = (stage i).π q
  done : (stage height).Reached

variable [CompactSpace M] [T2Space M] [ContinuousConstSMul G M] [MulAction.IsMinimal G M]
  [Semigroup M] [MinimalIdeal M] [IdealAction G M] [ExtremallyDisconnected M] [Countable G]
  [UniformSpace X] [CompactSpace X] [MetrizableSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [MulAction.IsMinimal G X]

theorem chain (hf : IsFactorMap G f) (hx : IsDistalPt G (f base)) :
    Nonempty (Chain G f) := by
  classical
  obtain ⟨Z, hz⟩ := from_code G f (fun _ ↦ (0 : ℝ)) continuous_const
    (fun _ _ _ _ ↦ rfl) (Filter.Eventually.of_forall fun _ _ _ ↦ rfl)
  choose N hn hstep using advance hf hx
  let lim (i : Ordinal.{0}) (_h : IsSuccLimit i) (a : ∀ j < i, Stage G f) :=
    if h : i < Ordinal.omega 1 then
      let _ := countable_below h
      (join (fun j : Iio i ↦ a j.val j.property)).choose
    else Z
  let A (i : Ordinal.{0}) := Ordinal.limitRecOn (motive := fun _ ↦ Stage G f) i Z
    (fun _ ↦ N) lim
  have hs (i) : A (succ i) = N (A i) := Ordinal.limitRecOn_add_one i _ _ _
  have hl (i) (hi : i < Ordinal.omega 1) (h : IsSuccLimit i) (p q : M) :
      (A i).π p = (A i).π q ↔ ∀ j < i, (A j).π p = (A j).π q := by
    have he : A i = lim i h (fun j _ ↦ A j) := Ordinal.limitRecOn_limit i _ _ _ h
    have : Countable (Iio i) := countable_below hi
    have hj : A i = (join (fun j : Iio i ↦ A j.val)).choose := by
      rw [he]
      unfold lim
      rw [dite_eq_left hi]
    rw [hj]
    exact ((join (fun j : Iio i ↦ A j.val)).choose_spec p q).trans
        ⟨fun hh j hj ↦ hh ⟨j, hj⟩, fun hh j ↦ hh j j.property⟩
  have hmono (j : Ordinal.{0}) : j < Ordinal.omega 1 → ∀ i ≤ j, A i ≤ A j := by
    induction j using Ordinal.limitRecOn with
    | zero =>
      intro _ i hi
      rw [le_antisymm hi zero_le]
    | add_one j ih =>
      intro hj i hi
      rcases hi.eq_or_lt with he | ht
      · rw [he]
      · have hlt : succ j < Ordinal.omega 1 := hj
        have hle := ih ((lt_succ j).trans hlt) i (le_of_lt_succ ht)
        change A i ≤ A (succ j)
        rw [hs]
        exact hle.trans (hn _)
    | limit j h _ =>
      intro hj i hi
      rcases hi.eq_or_lt with he | ht
      · rw [he]
      exact fun p q he ↦ (hl j hj h p q).mp he i ht
  have cl (i : Ordinal.{0}) : IsClosed (A i).traceSet :=
    ((isClosed_eq continuous_const (A i).fac.continuous).isCompact.image hf.continuous).isClosed
  obtain ⟨i, hi, h₁, h₂⟩ := stationary_pair (fun i ↦ (A i).traceSet) cl (by
    intro i j hij hj
    exact image_mono fun p h ↦ hmono j hj i hij h)
  have reach (j : Ordinal.{0}) (hc : (kernel (A j).fac).Covered (kernel hf))
      (he : (A j).traceSet ⊆ (A (succ j)).traceSet) : (A j).Reached := by
    rw [hs] at he
    exact (hstep (A j)).2.1 hc he
  have stop : ∃ k, k < Ordinal.omega 1 ∧ (A k).Reached := by
    by_cases hc : (kernel (A i).fac).Covered (kernel hf)
    · exact ⟨i, hi, reach i hc h₁⟩
    · refine ⟨succ i, (isSuccLimit_omega 1).succ_lt hi, reach _ ?_ h₂⟩
      rw [hs]
      exact (hstep (A i)).2.2 hc
  obtain ⟨k, hk, hd⟩ := stop
  have hz' : A 0 = Z := Ordinal.limitRecOn_zero _ _ _
  refine ⟨⟨k, A, fun i j hij hj ↦ hmono _ (hj.trans_lt hk) _ hij, ?_, ?_,
    fun j hj h p q ↦ (hl j (hj.trans_lt hk) h p q).mpr, hd⟩⟩
  · rw [hz']
    exact fun p q ↦ (hz p q).mpr rfl
  · intro j hj
    have step (B : Stage G f) (h : A j ≤ B) (e : B = N (A j)) : Step h := by
      subst B
      exact (hstep (A j)).1
    exact step _ _ (hs j)

end Stage

end PaperLib.Veech

/-! ### The inverse limit and the final map -/

namespace PaperLib.Veech

open Order
namespace Stage
variable {G : Type v} [Group G] {M : Type u} [TopologicalSpace M] [MulAction G M]
  {X : Type u} {f : M → X}
variable [CompactSpace M] [T2Space M] [Nonempty M]

omit [T2Space M] in
theorem tower (C : Chain G f) : IsStrictlyAI G (C.stage C.height).Space := by
  refine isStrictlyAI_iff.mpr ⟨{
    α := C.height
    space := fun i ↦ (C.stage i.val).Space
    instUniform := fun _ ↦ inferInstance
    instCompact := fun _ ↦ inferInstance
    instMetrizable := fun _ ↦ inferInstance
    instAction := fun _ ↦ inferInstance
    instContSMul := fun _ ↦ inferInstance
    instMinimal := fun _ ↦ inferInstance
    proj := fun _ j hij ↦ proj (C.mono hij j.property)
    isFactorMap_proj := fun _ _ _ ↦ proj_fac _
    proj_refl := fun _ ↦ proj_refl
    proj_comp := fun _ _ _ _ _ ↦ proj_comp _ _
    step := C.step
    limit_bijective := ?_
    nonempty_zero := ⟨(C.stage 0).π (Classical.arbitrary M)⟩
    subsingleton_zero := ?_
    topHomeomorph := Homeomorph.refl _
    topHomeomorph_smul := fun _ _ ↦ rfl
  }⟩
  · intro i hi hl
    constructor
    · intro a b he
      obtain ⟨p, rfl⟩ := (C.stage i).fac.surjective a
      obtain ⟨q, rfl⟩ := (C.stage i).fac.surjective b
      apply C.limit i hi hl
      intro j hj
      have eq := congrFun (congrArg Subtype.val he) (⟨j, hj⟩ : Iio i)
      exact (proj_π (C.mono hj.le hi) p).symm.trans (eq.trans (proj_π (C.mono hj.le hi) q))
    · intro z
      have : Nonempty (Iio i) := ⟨⟨0, hl.bot_lt⟩⟩
      let S (j : Iio i) := {p : M | (C.stage j.val).π p = z.val j}
      have closed (j) : IsClosed (S j) :=
        isClosed_eq (C.stage j.val).fac.continuous continuous_const
      have ne (j) : (S j).Nonempty := (C.stage j.val).fac.surjective _
      have rev {j k : Iio i} (h : j ≤ k) : S k ⊆ S j := by
        intro p hp
        have h' := C.mono (i := j.val) (j := k.val) h (k.property.le.trans hi)
        exact (proj_π h' p).symm.trans ((congrArg (proj h') hp).trans (z.property h))
      obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
        (fun j k ↦ ⟨max j k, rev (le_max_left _ _), rev (le_max_right _ _)⟩)
        ne (fun j ↦ (closed j).isCompact) closed
      refine ⟨(C.stage i).π p, Subtype.ext (funext fun j ↦ ?_)⟩
      exact (proj_π (C.mono j.property.le hi) p).trans (mem_iInter.mp hp j)
  · constructor
    intro a b
    obtain ⟨p, rfl⟩ := (C.stage 0).fac.surjective a
    obtain ⟨q, rfl⟩ := (C.stage 0).fac.surjective b
    exact C.start p q

theorem descend [TopologicalSpace X] [MulAction G X] (hf : IsFactorMap G f)
    (A : Stage G f) (h : A.Reached) : ∃ π : A.Space → X, IsAlmostOneToOneFactor G π := by
  let π (z : A.Space) := f (surjInv A.fac.surjective z)
  have he (p) : π (A.π p) = f p := h _ _ (surjInv_eq A.fac.surjective _)
  obtain ⟨p, hp⟩ := (dense_of_mem_residual A.res).nonempty
  refine ⟨π, isAlmostOneToOneFactor_iff.mpr ⟨isFactorMap_iff.mpr ⟨?_, ?_, ?_⟩,
    f p, A.π p, he p, ?_⟩⟩
  · rw [A.fac.isQuotientMap.continuous_iff, show π ∘ A.π = f from funext he]
    exact hf.continuous
  · intro x
    obtain ⟨q, rfl⟩ := hf.surjective x
    exact ⟨A.π q, he q⟩
  · intro g z
    obtain ⟨q, rfl⟩ := A.fac.surjective z
    rw [← A.fac.map_smul, he, he, hf.map_smul]
  · intro z hz
    obtain ⟨q, rfl⟩ := A.fac.surjective z
    rw [he] at hz
    exact (hp q hz.symm).symm

end Stage

end PaperLib.Veech

namespace PaperLib.Veech

/-- Construct the tower on a minimal left ideal mapping onto a point-distal flow. -/
public theorem exists_extension_of_ideal
    {G : Type*} [Group G] [Countable G] {M : Type u} [TopologicalSpace M]
    [CompactSpace M] [T2Space M] [Semigroup M] [MinimalIdeal M] [ExtremallyDisconnected M]
    [MulAction G M] [ContinuousConstSMul G M] [MulAction.IsMinimal G M] [IdealAction G M]
    {X : Type u} [UniformSpace X] [CompactSpace X] [MetrizableSpace X]
    [MulAction G X] [ContinuousConstSMul G X] [MulAction.IsMinimal G X]
    {f : M → X} (hf : IsFactorMap G f) (hx : IsDistalPt G (f base)) :
    ∃ (Y : Type u) (_ : UniformSpace Y) (_ : CompactSpace Y)
      (_ : MetrizableSpace Y) (_ : MulAction G Y) (_ : ContinuousConstSMul G Y),
      MulAction.IsMinimal G Y ∧ IsStrictlyAI G Y ∧ ∃ π : Y → X, IsAlmostOneToOneFactor G π := by
  have : Nonempty M := ⟨base⟩
  obtain ⟨C⟩ := Stage.chain hf hx
  exact ⟨(C.stage C.height).Space, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, Stage.tower C, Stage.descend hf _ C.done⟩

end PaperLib.Veech
