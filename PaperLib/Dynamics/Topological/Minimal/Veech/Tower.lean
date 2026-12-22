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

## Main results

* `PaperLib.Veech.exists_isStrictlyAI_almostOneToOneFactor_of_minimalIdeal` gives a
  strictly AI almost one-to-one extension of a metrizable factor of the ideal when the
  distinguished idempotent maps to a distal point.

## References

* W. A. Veech, *Point-distal flows*, Amer. J. Math. 92 (1970), 205–242.
  The original structure theorem assumes a residual set of distal points.
  Theorem 6.1 gives the nontrivial equicontinuous factor. DOI 10.2307/2373504.
* R. Ellis, *The Veech structure theorem*, Trans. Amer. Math. Soc. 186 (1973), 203–218.
  See Proposition 1.3 on open point-distal extensions. DOI 10.1090/S0002-9947-1973-0350712-1.
* J. de Vries, *Elements of Topological Dynamics*, Kluwer Academic Publishers (1993),
  Chapter VI, Remark 4.17(2) on strictly AI extensions, (4.25) on countable termination,
  Theorem 4.26 and Remark 4.29 on the metrizable structure theorem.
  DOI 10.1007/978-94-015-8171-4.
-/

open Set Function TopologicalSpace MulAction
open scoped Topology Pointwise

noncomputable section

universe u v w

/-! ### Metrizable factors of a common domain -/

namespace PaperLib.Veech

open Filter

structure Stage (G : Type v) [Group G] {M : Type u} {X : Type w} [TopologicalSpace M]
    [MulAction G M] (f : M → X) where
  space : Type u
  [uni : UniformSpace space]
  [cpt : CompactSpace space]
  [met : MetrizableSpace space]
  [act : MulAction G space]
  [cont : ContinuousConstSMul G space]
  [minimal : MulAction.IsMinimal G space]
  π : M → space
  fac : IsFactorMap G π
  res : ∀ᶠ p in residual M, ∀ q, f p = f q → π p = π q

attribute [instance] Stage.uni Stage.cpt Stage.met Stage.act Stage.cont Stage.minimal

namespace Stage

variable {G : Type v} [Group G] {M : Type u} [TopologicalSpace M] [MulAction G M]
  {X : Type w} {f : M → X}

instance : Preorder (Stage G f) where
  le A B := ∀ ⦃p q⦄, B.π p = B.π q → A.π p = A.π q
  le_refl _ := fun _ _ h ↦ h
  le_trans _ _ _ h k := fun _ _ e ↦ h (k e)

variable {A B C : Stage G f}

def proj (_h : A ≤ B) (b : B.space) : A.space := A.π (surjInv B.fac.surjective b)

@[simp] theorem proj_π (h : A ≤ B) (p : M) : proj h (B.π p) = A.π p :=
  h (surjInv_eq B.fac.surjective _)

theorem proj_comp (h : A ≤ B) (k : B ≤ C) (c : C.space) :
    proj h (proj k c) = proj (h.trans k) c := by
  obtain ⟨p, rfl⟩ := C.fac.surjective c
  simp only [proj_π]

theorem proj_refl (x : A.space) : proj (le_refl A) x = x := by
  obtain ⟨p, rfl⟩ := A.fac.surjective x
  exact proj_π _ _

variable [CompactSpace M]

theorem isFactorMap_proj (h : A ≤ B) : IsFactorMap G (proj h) := by
  refine isFactorMap_iff.mpr ⟨B.fac.isQuotientMap.continuous_iff.mpr ?_, ?_, ?_⟩
  · have hp : proj h ∘ B.π = A.π := funext (proj_π h)
    rw [hp]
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
theorem exists_stage_of_closed_relation (G : Type v) [Group G] [MulAction G M]
    [ContinuousConstSMul G M] [MulAction.IsMinimal G M] (f : M → X)
    (r : M → M → Prop) (hr : Equivalence r) (hc : IsClosed {z : M × M | r z.fst z.snd})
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
    have hp : d ∘ e = Quotient.mk s := funext hd
    rw [hp]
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
    fun p q ↦ (Quotient.eq : Quotient.mk s p = Quotient.mk s q ↔ s.r p q)⟩

theorem exists_stage_of_continuous (G : Type v) [Group G] [MulAction G M] [ContinuousConstSMul G M]
    [MulAction.IsMinimal G M] (f : M → X)
    {Y : Type*} [TopologicalSpace Y] [MetrizableSpace Y]
    (c : M → Y) (cc : Continuous c)
    (hi : ∀ (g : G) (p q : M), c p = c q → c (g • p) = c (g • q))
    (ha : ∀ᶠ p in residual M, ∀ q, f p = f q → c p = c q) :
    ∃ B : Stage G f, ∀ p q, B.π p = B.π q ↔ c p = c q :=
  exists_stage_of_closed_relation G f (fun p q ↦ c p = c q) (Setoid.ker c).iseqv
    (isClosed_eq (cc.comp continuous_fst) (cc.comp continuous_snd))
    (fun g p q ↦ hi g p q) ha c cc (fun _ _ h ↦ h)

theorem exists_stage_of_countable_family {ι : Type*} [Countable ι] (a : ι → Stage G f) :
    ∃ B : Stage G f, ∀ p q, B.π p = B.π q ↔ ∀ i, (a i).π p = (a i).π q := by
  let c (p : M) := fun i ↦ (a i).π p
  have m : MetrizableSpace (∀ i, (a i).space) :=
    metrizableSpace_of_t3_secondCountable _
  have cc : Continuous c := continuous_pi fun i ↦ (a i).fac.continuous
  have hi (g : G) (p q : M) (h : c p = c q) : c (g • p) = c (g • q) := by
    funext i
    exact ((a i).fac.map_smul g p).trans
      ((congrArg (g • ·) (congrFun h i)).trans ((a i).fac.map_smul g q).symm)
  have ha := eventually_countable_forall.mpr fun i ↦ (a i).res
  obtain ⟨B, hb⟩ := exists_stage_of_continuous G f c cc hi
    (ha.mono fun p h q hq ↦ funext fun i ↦ h i q hq)
  exact ⟨B, fun p q ↦ (hb p q).trans funext_iff⟩

end Stage

end PaperLib.Veech

/-! ### Opening the fibers -/

namespace PaperLib.Veech

open Filter

section Kernel

variable {G : Type v} {M : Type u} [TopologicalSpace M] [SMul G M]
  {Y : Type*} [TopologicalSpace Y] [SMul G Y] {g : M → Y}

private theorem invariant_ker (hg : IsFactorMap G g) :
    Invariant G {z : M × M | g z.fst = g z.snd} := by
  rw [invariant_iff]
  intro t p q h
  simp only [Set.mem_ofPred_eq] at h ⊢
  rw [hg.map_smul, hg.map_smul, h]

variable [Mul M] [IdealAction G M] [T2Space Y]

def kernel (hg : IsFactorMap G g) : FiberRelation M :=
  let hc : IsClosed {z : M × M | g z.fst = g z.snd} :=
    isClosed_eq (hg.continuous.comp continuous_fst) (hg.continuous.comp continuous_snd)
  { toSetoid := Setoid.ker g
    isClosed := hc
    mul_left := fun t _ _ h ↦
      stable_iff.mp (IdealAction.stable_of_isClosed_invariant hc (invariant_ker hg)) t _ _ h }

@[simp] theorem kernel_r_iff (hg : IsFactorMap G g) {p q : M} :
    (kernel hg).r p q ↔ g p = g q := Iff.rfl

theorem kernel_equivariant (hg : IsFactorMap G g) : (kernel hg).Equivariant G := by
  rw [(kernel hg).equivariant_iff G]
  intro t p q h
  exact invariant_iff.mp (invariant_ker hg) t p q h

end Kernel

namespace Stage

section Distal

variable {G : Type v} [Group G] {M : Type u} [TopologicalSpace M] [Mul M] [MulAction G M]
  [IdealAction G M] {X : Type w} [UniformSpace X] [CompactSpace X]
  [MulAction G X] [ContinuousConstSMul G X] {f : M → X}

theorem eq_of_mul_eq_of_isDistalPt (hf : IsFactorMap G f) {a b : M} (ha : IsDistalPt G (f a))
    (t : M) (h : f (t * a) = f (t * b)) : f a = f b := by
  let D := closure (orbit G (f a, f b))
  let C := {z : M × M | (f z.fst, f z.snd) ∈ D}
  have hc : IsClosed C := isClosed_closure.preimage
    ((hf.continuous.comp continuous_fst).prodMk (hf.continuous.comp continuous_snd))
  have hd : Invariant G D := by
    apply Invariant.closure
    rw [invariant_iff]
    rintro g p q ⟨k, he⟩
    exact ⟨g * k, (mul_smul g k (f a, f b)).trans (congrArg (g • ·) he)⟩
  have hi : Invariant G C := by
    rw [invariant_iff]
    intro g p q hp
    simp only [C, mem_ofPred_eq, hf.map_smul]
    exact invariant_iff.mp hd g (f p) (f q) hp
  have hm := stable_iff.mp (IdealAction.stable_of_isClosed_invariant hc hi) t a b
    (subset_closure (mem_orbit_self _))
  simp only [C, mem_ofPred_eq] at hm
  rw [h] at hm
  exact isDistalPt_iff.mp ha _ (proximal_iff_exists_mem_closure_orbit_diagonal.mpr ⟨_, hm⟩)

end Distal

variable {G : Type v} [Group G] {M : Type u} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  [MulAction G M] [ContinuousConstSMul G M] [MulAction.IsMinimal G M] {X : Type w} {f : M → X}

private theorem nonempty_interior_image (A : Stage G f) {O : Set M} (ho : IsOpen O)
    (hne : O.Nonempty) : (interior (A.π '' O)).Nonempty := by
  obtain ⟨K, hk, _, h⟩ := A.fac.interior_image_nonempty ho hne
  exact h.mono (interior_mono (image_mono hk))

private theorem eventually_mem_closure_preimage_iff (A : Stage G f) {W : Set A.space}
    (ho : IsOpen W) (g : G) : ∀ᶠ p in residual M, ∀ q, A.π p = A.π q →
      (g • p ∈ closure (A.π ⁻¹' W) ↔ g • q ∈ closure (A.π ⁻¹' W)) := by
  let U := (fun y : A.space ↦ g • y) ⁻¹' (W ∪ (closure W)ᶜ)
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
  simp only [U, mem_preimage] at hp
  rw [← A.fac.map_smul] at hp
  rcases hp with hp | hp
  · exact iff_of_true (subset_closure hp) (subset_closure (ep ▸ hp : A.π (g • q) ∈ W))
  · have hsub : closure (A.π ⁻¹' W) ⊆ A.π ⁻¹' closure W :=
      closure_minimal (preimage_mono subset_closure) (isClosed_closure.preimage A.fac.continuous)
    exact iff_of_false (fun h ↦ hp (hsub h))
      (fun h ↦ hp (ep.symm ▸ (hsub h : A.π (g • q) ∈ closure W)))

private theorem subset_closure_preimage_interior_image (A : Stage G f) {O : Set M} (ho : IsOpen O) :
    O ⊆ closure (A.π ⁻¹' interior (A.π '' O)) := by
  intro p hp
  apply mem_closure_iff.mpr
  intro V hv h
  obtain ⟨y, hy⟩ := nonempty_interior_image A (hv.inter ho) ⟨p, h, hp⟩
  obtain ⟨q, hq, rfl⟩ := interior_subset hy
  exact ⟨q, hq.left, interior_mono (image_mono inter_subset_right) hy⟩

private theorem exists_smul_mem_of_mem_closure (A : Stage G f) {O V : Set M} (ho : IsOpen O)
    (hv : IsOpen V) {p : M} (hp : p ∈ V) (hs : p ∈ closure (A.π ⁻¹' interior (A.π '' O))) (b : M) :
    ∃ (q : M) (g : G), q ∈ V ∧ g • b ∈ O ∧ A.π q = A.π (g • b) := by
  obtain ⟨r, hr, hr'⟩ := mem_closure_iff.mp hs V hv hp
  have hi := nonempty_interior_image A
    (hv.inter (isOpen_interior.preimage A.fac.continuous)) ⟨r, hr, hr'⟩
  obtain ⟨y, hy⟩ := hi
  obtain ⟨q, ⟨_, hq⟩, rfl⟩ := interior_subset hy
  obtain ⟨t, ht, he⟩ := interior_subset (hq : A.π q ∈ interior (A.π '' O))
  obtain ⟨_, ⟨g, rfl⟩, hg, hg'⟩ := (dense_orbit G b).exists_mem_open
    (ho.inter (isOpen_interior.preimage A.fac.continuous)) ⟨t, ht, he.symm ▸ hy⟩
  obtain ⟨v, ⟨hv', _⟩, hvq⟩ := interior_subset hg'
  exact ⟨v, g, hv', hg, hvq⟩

omit [ContinuousConstSMul G M] [MulAction.IsMinimal G M] in
theorem isAlmostOneToOneFactor_proj_of_eventually {A B : Stage G f} (h : A ≤ B) (hne : Nonempty M)
    (ha : ∀ᶠ p in residual M, ∀ q, A.π p = A.π q → B.π p = B.π q) :
    IsAlmostOneToOneFactor G (proj h) := by
  obtain ⟨p, hp⟩ := (dense_of_mem_residual ha).nonempty
  refine isAlmostOneToOneFactor_iff.mpr ⟨isFactorMap_proj h, A.π p, B.π p, proj_π h p, ?_⟩
  intro z hz
  obtain ⟨q, rfl⟩ := B.fac.surjective z
  rw [proj_π] at hz
  exact (hp q hz.symm).symm

variable [Countable G] [ExtremallyDisconnected M]

private theorem exists_stage_of_open_family (A : Stage G f) {ι : Type*} [Countable ι]
    (W : ι → Set A.space) (ho : ∀ i, IsOpen (W i)) :
    ∃ B : Stage G f, A ≤ B ∧
      (∀ᶠ p in residual M, ∀ q, A.π p = A.π q → B.π p = B.π q) ∧
      ∀ p q, B.π p = B.π q → ∀ i, q ∈ closure (A.π ⁻¹' W i) → p ∈ closure (A.π ⁻¹' W i) := by
  classical
  let C (i : ι) := closure (A.π ⁻¹' W i)
  have co (i) : IsOpen (C i) :=
    ExtremallyDisconnected.open_closure _ ((ho i).preimage A.fac.continuous)
  let test (i : ι) (p : M) := if p ∈ C i then (1 : ℝ) else 0
  have ct (i) : Continuous (test i) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    by_cases hp : p ∈ C i
    · have h : (fun _ : M ↦ (1 : ℝ)) =ᶠ[𝓝 p] test i :=
        ((co i).eventually_mem hp).mono fun q hq ↦ (ite_eq_left hq).symm
      exact continuousAt_const.congr h
    · have h : (fun _ : M ↦ (0 : ℝ)) =ᶠ[𝓝 p] test i :=
        (isClosed_closure.isOpen_compl.eventually_mem hp).mono fun q hq ↦ (ite_eq_right hq).symm
      exact continuousAt_const.congr h
  let c (p : M) := (A.π p, fun j : G × ι ↦ test j.snd (j.fst • p))
  have cc : Continuous c := A.fac.continuous.prodMk
    (continuous_pi fun j ↦ (ct j.snd).comp (continuous_const_smul j.fst))
  have hi (g : G) (p q : M) (he : c p = c q) : c (g • p) = c (g • q) := by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
    have hπ : A.π (g • p) = A.π (g • q) := by rw [A.fac.map_smul, A.fac.map_smul, h₁]
    refine Prod.ext hπ ?_
    funext j
    simpa only [c, mul_smul] using congrFun h₂ (j.fst * g, j.snd)
  have ha : ∀ᶠ p in residual M, ∀ q, A.π p = A.π q → c p = c q := by
    have hh := eventually_countable_forall.mpr fun j : G × ι ↦
      eventually_mem_closure_preimage_iff A (W := W j.snd) (ho j.snd) j.fst
    filter_upwards [hh] with p hp q he
    refine Prod.ext he (funext fun j ↦ ?_)
    exact if_congr (hp j q he) rfl rfl
  obtain ⟨B, he⟩ := exists_stage_of_continuous G f c cc hi
    ((A.res.and ha).mono fun p h q hq ↦ h.right q (h.left q hq))
  have hle : A ≤ B := fun p q h ↦ congrArg Prod.fst ((he p q).mp h)
  have hgen : ∀ᶠ p in residual M, ∀ q, A.π p = A.π q → B.π p = B.π q :=
    ha.mono fun p hp q h ↦ (he p q).mpr (hp q h)
  refine ⟨B, hle, hgen, ?_⟩
  intro p q h i hq
  have ht : test i p = test i q := by
    simpa only [c, one_smul] using congrFun (congrArg Prod.snd ((he p q).mp h)) (1, i)
  have hq' : q ∈ C i := hq
  by_contra hn
  have hp' : p ∉ C i := hn
  simp [test, hp', hq'] at ht

variable [Semigroup M] {base : M} [MinimalIdeal base] [IdealAction G M]
  [UniformSpace X] [CompactSpace X] [MetrizableSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [MulAction.IsMinimal G X]

theorem exists_isAlmostOneToOneFactor_covered (hf : IsFactorMap G f)
    (hx : IsDistalPt G (f base)) (A : Stage G f) :
    ∃ (B : Stage G f) (h : A ≤ B), IsAlmostOneToOneFactor G (proj h) ∧
      (kernel B.fac).Covered (kernel hf) base := by
  classical
  obtain ⟨b, hb, _, hbase⟩ := exists_countable_basis X
  have : Countable b := hb.to_subtype
  let W (i : b) := interior (A.π '' (f ⁻¹' i.val))
  obtain ⟨B, hle, hgen, hmem⟩ := exists_stage_of_open_family A W (fun _ ↦ isOpen_interior)
  have : Nonempty M := ⟨base⟩
  refine ⟨B, hle, isAlmostOneToOneFactor_proj_of_eventually hle ‹_› hgen,
    ((kernel B.fac).covered_iff (kernel hf)).mpr ?_⟩
  intro p q h
  let D := (kernel B.fac).graphs base
  let l := fun z : M × M ↦ (z.fst, f z.snd)
  have cl : Continuous l := continuous_fst.prodMk (hf.continuous.comp continuous_snd)
  have hm : (p, f q) ∈ closure (l '' D) := by
    apply mem_closure_iff.mpr
    intro U hu hu'
    obtain ⟨V, O, hv, ho, hp, hq, hsub⟩ := isOpen_prod_iff.mp hu p (f q) hu'
    obtain ⟨I, hi', hqi, hiO⟩ := hbase.exists_subset_of_mem_open hq ho
    let i : b := ⟨I, hi'⟩
    have oi : IsOpen (f ⁻¹' i.val) := (hbase.isOpen hi').preimage hf.continuous
    have hp' := hmem p q h i (subset_closure_preimage_interior_image A oi hqi)
    obtain ⟨v, g, hv', hg, hvq⟩ := exists_smul_mem_of_mem_closure A oi hv hp hp' base
    obtain ⟨t, ht⟩ := MinimalIdeal.exists_mul_eq_base (base := base) v
    let k := t * (g • (base : M))
    have hk : (kernel A.fac).Stab base k := FiberRelation.stab_mul_of_rel _ hvq ht
    obtain ⟨w, hw⟩ := (dense_of_mem_residual hgen).nonempty
    obtain ⟨s, hs⟩ := MinimalIdeal.exists_mul_eq_base (base := base) w
    have hk' := (kernel B.fac).mul_left s (hw _ (FiberRelation.rel_mul_of_stab _ hk w))
    rw [kernel_r_iff, ← mul_assoc, hs] at hk'
    have hdist : IsDistalPt G (f (g • (base : M))) := by
      rw [hf.map_smul]
      exact isOrbitDistalPt_iff_isDistalPt.mp (hx.isOrbitDistalPt.smul g)
    have hfk : f (g • (base : M)) = f (v * (base * k)) := by
      refine eq_of_mul_eq_of_isDistalPt hf hdist (base * t) ?_
      rw [← mul_assoc v, mul_base (base := base), ← mul_assoc (base * t),
        mul_assoc base t v, ht, mul_base (base := base)]
      exact congrArg f (mul_assoc base t _)
    have hstab : (kernel B.fac).Stab base (base * k) := (kernel B.fac).stab_iff.mpr hk'
    exact ⟨_, hsub ⟨hv', hiO (hfk ▸ hg : f (v * (base * k)) ∈ I)⟩,
      (v, v * (base * k)), (kernel B.fac).pair_mul_mem_graphs hstab, rfl⟩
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
  [CompactSpace M] [T2Space M] [Semigroup M] {base : M} [MinimalIdeal base]
  [ExtremallyDisconnected M] [MulAction G M] [ContinuousConstSMul G M]
  [MulAction.IsMinimal G M] [IdealAction G M]
  {X : Type w} [UniformSpace X] [CompactSpace X] [MetrizableSpace X]
  [MulAction G X] [ContinuousConstSMul G X] {f : M → X}

omit [Countable G] [ExtremallyDisconnected M] [ContinuousConstSMul G X] [CompactSpace X] in
theorem exists_isIsometricFactor_proj_of_covered (hf : IsFactorMap G f) (A : Stage G f)
    (cov : (kernel A.fac).Covered (kernel hf) base) :
    ∃ (B : Stage G f) (h : A ≤ B), IsIsometricFactor G (proj h) ∧
      ∀ p q, B.π p = B.π q ↔ (kernel A.fac).Cut (kernel hf) base p q := by
  let E := kernel A.fac
  let F := kernel hf
  let T := E.refine G F cov
  have ht : T.Equivariant G :=
    E.equivariant_refine F cov (kernel_equivariant A.fac) (kernel_equivariant hf)
  have hcut (p q : M) (ha : A.π p = A.π q) (hg : f p = f q) : T.r p q :=
    (E.refine_r_iff G F cov).mpr
      ((E.cut_def F).mpr ⟨ha, p, E.near_refl (base := base) p, hg⟩)
  obtain ⟨B, hB⟩ := exists_stage_of_closed_relation G f T.r T.iseqv T.isClosed
    ((T.equivariant_iff G).mp ht)
    (A.res.mono fun p hp q h ↦ hcut p q (hp q h) h) (fun p ↦ (A.π p, f p))
    (A.fac.continuous.prodMk hf.continuous) (fun p q h ↦
      hcut p q (Prod.mk.inj h).left (Prod.mk.inj h).right)
  have hb (p q) := (hB p q).trans (E.refine_r_iff G F cov)
  have hle : A ≤ B := fun _ _ h ↦ ((E.cut_def F).mp ((hb _ _).mp h)).left
  refine ⟨B, hle, isIsometricFactor_of_invariant_separation (isFactorMap_proj hle) ?_, hb⟩
  intro K hc hd
  let b : M × M → B.space × B.space := fun z ↦ (B.π z.fst, B.π z.snd)
  have cb : Continuous b :=
    (B.fac.continuous.comp continuous_fst).prodMk (B.fac.continuous.comp continuous_snd)
  obtain ⟨L, cl, il, nl, sl⟩ := E.exists_isClosed_invariant_disjoint_cut F cov
    (kernel_equivariant A.fac) (kernel_equivariant hf) (hc.preimage cb) (by
      rintro ⟨p, q⟩ h hn
      exact hd _ (by
        simp only [mem_preimage, b] at h
        rwa [(hb p q).mpr hn] at h))
  refine ⟨b '' L, (cl.isCompact.image cb).isClosed, ?_, ?_, ?_⟩
  · rw [invariant_iff]
    rintro g _ _ ⟨⟨p, q⟩, h, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨(g • p, g • q), invariant_iff.mp il g p q h,
      Prod.ext (B.fac.map_smul g p) (B.fac.map_smul g q)⟩
  · rintro z ⟨⟨p, q⟩, h, he⟩
    obtain ⟨hp, hq⟩ := Prod.mk.inj he
    exact nl _ h ((hb p q).mp (hp.trans hq.symm))
  · intro x y h hk
    obtain ⟨p, rfl⟩ := B.fac.surjective x
    obtain ⟨q, rfl⟩ := B.fac.surjective y
    rw [proj_π, proj_π] at h
    exact ⟨(p, q), sl p q h hk, rfl⟩

omit [Countable G] [ExtremallyDisconnected M] [MulAction.IsMinimal G M] in
theorem eq_of_cut_of_isDistalPt (hf : IsFactorMap G f) (hx : IsDistalPt G (f base))
    (A : Stage G f) (cov : (kernel A.fac).Covered (kernel hf) base)
    (hall : ∀ p q, A.π p = A.π q → (kernel A.fac).Cut (kernel hf) base p q) :
    ∀ p q, A.π p = A.π q → f p = f q := by
  let E := kernel A.fac
  let F := kernel hf
  -- The shrinking distance tests detect proximality for the original observation.
  let ms : MetricSpace X := metrizableSpaceMetric X
  let d : X → X → ℝ := @dist X ms.toDist
  have dc : Continuous (fun z : X × X ↦ d z.fst z.snd) := @continuous_dist X ms.toPseudoMetricSpace
  let U (n : ℕ) := {z : M × M | ∃ g : G, d (g • f z.fst) (g • f z.snd) < 1 / (n + 1 : ℝ)}
  have ho (n) : IsOpen (U n) := by
    unfold U
    simp only [Set.ofPred_exists]
    exact isOpen_iUnion fun g ↦ isOpen_lt (dc.comp
      (((hf.continuous.comp continuous_fst).const_smul g).prodMk
        ((hf.continuous.comp continuous_snd).const_smul g))) continuous_const
  have hs (n) : Stable (U n)ᶜ := by
    apply IdealAction.stable_of_isClosed_invariant (G := G) (ho n).isClosed_compl
    rw [invariant_iff]
    rintro g p q h ⟨k, hk⟩
    refine h ⟨k * g, ?_⟩
    simpa only [hf.map_smul, mul_smul] using hk
  have hd (n) (p : M) : (p, p) ∈ U n := by
    refine ⟨1, ?_⟩
    have hzero : d ((1 : G) • f p : X) ((1 : G) • f p) = 0 :=
      @dist_self X ms.toPseudoMetricSpace _
    rw [hzero]
    positivity
  have hr (n) (p q k : M) (h : (p, q) ∈ U n) (hk : F.Stab base k) : (p, q * k) ∈ U n := by
    obtain ⟨g, hg⟩ := h
    have he : f q = f (q * k) := FiberRelation.rel_mul_of_stab F hk q
    have h' : d (g • f p) (g • f (q * k)) < 1 / (n + 1 : ℝ) := by
      rw [← he]
      exact hg
    exact ⟨g, h'⟩
  have hsep (p : M) (hp : ∀ n, (base, p) ∈ U n) : F.Stab base p := by
    rw [F.stab_iff, kernel_r_iff]
    apply isDistalPt_iff.mp hx
    refine proximal_iff.mpr fun V hV ↦ ?_
    have hid : @UniformContinuous X X ms.toUniformSpace ‹UniformSpace X› id :=
      @CompactSpace.uniformContinuous_of_continuous X X ms.toUniformSpace ‹UniformSpace X›
        ‹CompactSpace X› id continuous_id
    obtain ⟨ε, hε, hε'⟩ := (@Metric.mem_uniformity_dist X ms.toPseudoMetricSpace _).mp (hid hV)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨g, hg⟩ := hp n
    exact ⟨g, hε' (hg.trans hn)⟩
  -- Distality transfers the stabilizer inclusion back from the base translate.
  have hfix (p : M) (hp : E.Stab base p) : F.Stab base p := by
    have he : f base = f (base * p) := F.stab_iff.mp
      (E.stab_base_mul_of_forall_cut (G := G) F cov U ho hs hd hr hsep hall p hp)
    have hrel : f (base * base) = f (base * p) := by
      rw [mul_base (base := base)]
      exact he
    exact F.stab_iff.mpr (eq_of_mul_eq_of_isDistalPt hf hx base hrel)
  intro p q hpq
  obtain ⟨r, hr, he⟩ := (E.covered_iff F).mp cov hpq
  have hsub : E.graphs base ⊆ {z : M × M | F.r z.fst z.snd} := by
    rintro ⟨a, b⟩ h
    obtain ⟨k, hk, rfl⟩ := E.mem_graphs.mp h
    exact FiberRelation.rel_mul_of_stab F (hfix k hk) a
  exact F.trans (closure_minimal hsub F.isClosed hr) he

/-- The part of the distinguished fiber still visible in the original space. -/
def traceSet (A : Stage G f) (base : M) : Set X := f '' {p | A.π base = A.π p}

omit [Countable G] [ExtremallyDisconnected M] [ContinuousConstSMul G X]
  [MulAction.IsMinimal G M] [ContinuousConstSMul G M] [CompactSpace X] in
theorem proj_base_mul_eq_of_eq (hf : IsFactorMap G f) (B : Stage G f) {p q : M} (h : f p = f q) :
    B.π (base * p) = B.π (base * q) := by
  have : Nonempty M := ⟨base⟩
  obtain ⟨w, hw⟩ := (dense_of_mem_residual B.res).nonempty
  obtain ⟨t, ht⟩ := MinimalIdeal.exists_mul_eq_base (base := base) p
  obtain ⟨s, hs⟩ := MinimalIdeal.exists_mul_eq_base (base := base) (w * t)
  have h' : f (w * t * p) = f (w * t * q) := (kernel hf).mul_left _ h
  rw [mul_assoc, ht, mul_base (base := base)] at h'
  have h'' : B.π (w * t * p) = B.π (w * t * q) := by
    rw [mul_assoc, ht, mul_base (base := base)]
    exact hw _ h'
  have he : B.π (s * (w * t * p)) = B.π (s * (w * t * q)) := (kernel B.fac).mul_left s h''
  rwa [← mul_assoc s (w * t) p, ← mul_assoc s (w * t) q, hs] at he

omit [Countable G] [ExtremallyDisconnected M] [MulAction.IsMinimal G M] in
theorem eq_of_traceSet_subset (hf : IsFactorMap G f) (hx : IsDistalPt G (f base))
    (A B : Stage G f) (cov : (kernel A.fac).Covered (kernel hf) base)
    (hb : ∀ p q, B.π p = B.π q ↔ (kernel A.fac).Cut (kernel hf) base p q)
    (hs : A.traceSet base ⊆ B.traceSet base) : ∀ p q, A.π p = A.π q → f p = f q := by
  let E := kernel A.fac
  let F := kernel hf
  apply eq_of_cut_of_isDistalPt hf hx A cov
  intro p q h
  obtain ⟨t, ht⟩ := MinimalIdeal.exists_mul_eq_base (base := base) p
  have he : A.π base = A.π (t * q) := E.stab_iff.mp (E.stab_mul_of_rel h ht)
  obtain ⟨r, hr, hr'⟩ := hs ⟨_, he, rfl⟩
  have hEq : B.π base = B.π (base * (t * q)) := by
    rw [← proj_base_mul_eq_of_eq (base := base) hf B hr']
    have hh : B.π (base * base) = B.π (base * r) := (kernel B.fac).mul_left base hr
    rwa [mul_base (base := base)] at hh
  have hmul : B.π (base * p * base) = B.π (base * p * (base * (t * q))) :=
    (kernel B.fac).mul_left _ hEq
  rw [mul_base (base := base), ← mul_assoc, mul_base (base := base),
    ← mul_assoc, mul_mul_of_mul_eq_base ht] at hmul
  have hcut := (hb _ _).mp hmul
  have hn := (E.cut_iff (G := G) F cov ((E.cut_def F).mp hcut).left).mp hcut
  apply (E.cut_iff (G := G) F cov h).mpr
  simpa only [base_mul_base_mul base] using hn

def Reached (A : Stage G f) : Prop := ∀ p q, A.π p = A.π q → f p = f q

def Step {A B : Stage G f} (h : A ≤ B) : Prop :=
  IsAlmostOneToOneFactor G (proj h) ∨ IsIsometricFactor G (proj h)

theorem exists_step [MulAction.IsMinimal G X] (hf : IsFactorMap G f)
    (hx : IsDistalPt G (f base)) (A : Stage G f) :
    ∃ (B : Stage G f) (h : A ≤ B), Step h ∧
      ((kernel A.fac).Covered (kernel hf) base → A.traceSet base ⊆ B.traceSet base → A.Reached) ∧
      (¬ (kernel A.fac).Covered (kernel hf) base → (kernel B.fac).Covered (kernel hf) base) := by
  by_cases hc : (kernel A.fac).Covered (kernel hf) base
  · obtain ⟨B, h, hi, hb⟩ := exists_isIsometricFactor_proj_of_covered hf A hc
    exact ⟨B, h, Or.inr hi, fun _ ↦ eq_of_traceSet_subset hf hx A B hc hb, fun hn ↦ (hn hc).elim⟩
  · obtain ⟨B, h, ha, hb⟩ := exists_isAlmostOneToOneFactor_covered hf hx A
    exact ⟨B, h, Or.inl ha, fun h' ↦ (hc h').elim, fun _ ↦ hb⟩

end Stage

end PaperLib.Veech

/-! ### Countable termination -/

namespace PaperLib.Veech

open Order Cardinal

private theorem countable_Iio_of_lt_omega_one {i : Ordinal.{0}} (hi : i < Ordinal.omega 1) :
    Countable (Iio i) := by
  rw [← mk_le_aleph0_iff, Ordinal.cardinalMk_Iio, ← lift_aleph0.{1,0}, lift_le]
  exact lt_aleph_one_iff.mp (lt_omega_iff_card_lt.mp hi)

private theorem exists_consecutive_stationary {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] (T : Ordinal.{0} → Set X) (closed : ∀ i, IsClosed (T i))
    (dec : ∀ i j, i ≤ j → j < Ordinal.omega 1 → T j ⊆ T i) :
    ∃ i, i < Ordinal.omega 1 ∧ T i ⊆ T (succ i) ∧ T (succ i) ⊆ T (succ (succ i)) := by
  classical
  obtain ⟨b, hb, _, basis⟩ := exists_countable_basis X
  let J := {i : Ordinal.{0} | i < Ordinal.omega 1 ∧ ¬ T i ⊆ T (succ i)}
  have hit (i : J) : ∃ V ∈ b, (V ∩ T i).Nonempty ∧ V ⊆ (T (succ i.val))ᶜ := by
    obtain ⟨x, hx, hn⟩ := not_subset.mp i.property.right
    obtain ⟨V, hv, h, sub⟩ := basis.exists_subset_of_mem_open hn
      (closed (succ i.val)).isOpen_compl
    exact ⟨V, hv, ⟨x, h, hx⟩, sub⟩
  choose U hu hs using hit
  have hneq (i j : J) (h : i.val < j.val) : U i ≠ U j := by
    intro he
    obtain ⟨x, hx, ht⟩ := (hs j).left
    exact (hs i).right (he.symm ▸ hx) (dec _ _ (succ_le_of_lt h) j.property.left ht)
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
  have ho : ¬ Iio (Ordinal.omega 1) ⊆ J ∪ succ ⁻¹' J :=
    fun h ↦ hunc ((hj.union (hj.preimage succ_injective)).mono h)
  obtain ⟨i, hi, hn⟩ := not_subset.mp ho
  exact ⟨i, hi, Classical.byContradiction fun h ↦ hn (Or.inl ⟨hi, h⟩),
    Classical.byContradiction fun h ↦ hn (Or.inr ⟨(isSuccLimit_omega 1).succ_lt hi, h⟩)⟩

namespace Stage

variable {G : Type v} [Group G] {M : Type u} [TopologicalSpace M] [MulAction G M]
  {X : Type w} {f : M → X}

structure Chain (G : Type v) [Group G] {M : Type u} {X : Type w} [TopologicalSpace M]
    [MulAction G M] (f : M → X) where
  height : Ordinal.{0}
  stage : Ordinal.{0} → Stage G f
  mono : ∀ ⦃i j⦄, i ≤ j → j ≤ height → stage i ≤ stage j
  start : ∀ p q, (stage 0).π p = (stage 0).π q
  step : ∀ i, ∀ h : i < height, Step (mono (le_succ i) (succ_le_of_lt h))
  limit : ∀ i, i ≤ height → IsSuccLimit i → ∀ p q,
    (∀ j < i, (stage j).π p = (stage j).π q) → (stage i).π p = (stage i).π q
  done : (stage height).Reached

private theorem le_stage_of_le (A : Ordinal.{0} → Stage G f) (N : Stage G f → Stage G f)
    (hn : ∀ B, B ≤ N B) (hs : ∀ i, A (succ i) = N (A i))
    (hl : ∀ i, i < Ordinal.omega 1 → IsSuccLimit i → ∀ p q,
      (A i).π p = (A i).π q ↔ ∀ j < i, (A j).π p = (A j).π q)
    (j : Ordinal.{0}) : j < Ordinal.omega 1 → ∀ i ≤ j, A i ≤ A j := by
  induction j using Ordinal.limitRecOn with
  | zero =>
    intro _ i hi
    rw [le_antisymm hi zero_le]
  | add_one j ih =>
    intro hj i hi
    rcases hi.eq_or_lt with he | ht
    · rw [he]
    · rw [← Order.succ_eq_add_one] at hj ht ⊢
      have hle := ih ((lt_succ j).trans hj) i (le_of_lt_succ ht)
      rw [hs]
      exact hle.trans (hn _)
  | limit j h _ =>
    intro hj i hi
    rcases hi.eq_or_lt with he | ht
    · rw [he]
    exact fun p q he ↦ (hl j hj h p q).mp he i ht

variable [CompactSpace M] [T2Space M] [ContinuousConstSMul G M] [MulAction.IsMinimal G M] in
private theorem exists_stages_of_successor (Z : Stage G f) (N : Stage G f → Stage G f) :
    ∃ A : Ordinal.{0} → Stage G f, A 0 = Z ∧ (∀ i, A (succ i) = N (A i)) ∧
      ∀ i, i < Ordinal.omega 1 → IsSuccLimit i → ∀ p q,
        (A i).π p = (A i).π q ↔ ∀ j < i, (A j).π p = (A j).π q := by
  classical
  let lim (i : Ordinal.{0}) (_h : IsSuccLimit i) (a : ∀ j < i, Stage G f) :=
    if h : i < Ordinal.omega 1 then
      let _ := countable_Iio_of_lt_omega_one h
      (exists_stage_of_countable_family (fun j : Iio i ↦ a j.val j.property)).choose
    else Z
  let A (i : Ordinal.{0}) := Ordinal.limitRecOn (motive := fun _ ↦ Stage G f) i Z
    (fun _ ↦ N) lim
  have hs (i) : A (succ i) = N (A i) := by
    rw [Order.succ_eq_add_one]
    exact Ordinal.limitRecOn_add_one i _ _ _
  have hl (i) (hi : i < Ordinal.omega 1) (h : IsSuccLimit i) (p q : M) :
      (A i).π p = (A i).π q ↔ ∀ j < i, (A j).π p = (A j).π q := by
    have he : A i = lim i h (fun j _ ↦ A j) := Ordinal.limitRecOn_limit i _ _ _ h
    have : Countable (Iio i) := countable_Iio_of_lt_omega_one hi
    have hj : A i = (exists_stage_of_countable_family (fun j : Iio i ↦ A j.val)).choose := by
      rw [he]
      unfold lim
      rw [dite_eq_left hi]
    rw [hj]
    exact ((exists_stage_of_countable_family (fun j : Iio i ↦ A j.val)).choose_spec p q).trans
        ⟨fun hh j hj ↦ hh ⟨j, hj⟩, fun hh j ↦ hh j j.property⟩
  exact ⟨A, Ordinal.limitRecOn_zero _ _ _, hs, hl⟩

variable [CompactSpace M] [T2Space M] [ContinuousConstSMul G M] [MulAction.IsMinimal G M]
  [Semigroup M] {base : M} [MinimalIdeal base] [IdealAction G M] [ExtremallyDisconnected M]
  [Countable G] [UniformSpace X] [CompactSpace X] [MetrizableSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [MulAction.IsMinimal G X]

theorem nonempty_chain (hf : IsFactorMap G f) (hx : IsDistalPt G (f base)) :
    Nonempty (Chain G f) := by
  classical
  obtain ⟨Z, hz⟩ := exists_stage_of_continuous G f (fun _ ↦ (0 : ℝ)) continuous_const
    (fun _ _ _ _ ↦ rfl) (Filter.Eventually.of_forall fun _ _ _ ↦ rfl)
  choose N hn hstep using exists_step hf hx
  obtain ⟨A, hz', hs, hl⟩ := exists_stages_of_successor Z N
  have hmono := le_stage_of_le A N hn hs hl
  have cl (i : Ordinal.{0}) : IsClosed ((A i).traceSet base) :=
    ((isClosed_eq continuous_const (A i).fac.continuous).isCompact.image hf.continuous).isClosed
  obtain ⟨i, hi, h₁, h₂⟩ := exists_consecutive_stationary (fun i ↦ (A i).traceSet base) cl (by
    intro i j hij hj
    exact image_mono fun p h ↦ hmono j hj i hij h)
  have reach (j : Ordinal.{0}) (hc : (kernel (A j).fac).Covered (kernel hf) base)
      (he : (A j).traceSet base ⊆ (A (succ j)).traceSet base) : (A j).Reached := by
    rw [hs] at he
    obtain ⟨_, hreach, _⟩ := hstep (A j)
    exact hreach hc he
  have stop : ∃ k, k < Ordinal.omega 1 ∧ (A k).Reached := by
    by_cases hc : (kernel (A i).fac).Covered (kernel hf) base
    · exact ⟨i, hi, reach i hc h₁⟩
    · refine ⟨succ i, (isSuccLimit_omega 1).succ_lt hi, reach _ ?_ h₂⟩
      rw [hs]
      obtain ⟨_, _, hcov⟩ := hstep (A i)
      exact hcov hc
  obtain ⟨k, hk, hd⟩ := stop
  refine ⟨⟨k, A, fun i j hij hj ↦ hmono _ (hj.trans_lt hk) _ hij, ?_, ?_,
    fun j hj h p q ↦ (hl j (hj.trans_lt hk) h p q).mpr, hd⟩⟩
  · rw [hz']
    exact fun p q ↦ (hz p q).mpr rfl
  · intro j hj
    have step (B : Stage G f) (h : A j ≤ B) (e : B = N (A j)) : Step h := by
      subst B
      exact (hstep (A j)).left
    exact step _ _ (hs j)

end Stage

end PaperLib.Veech

/-! ### The inverse limit and the final map -/

namespace PaperLib.Veech

open Order
namespace Stage
variable {G : Type v} [Group G] {M : Type u} [TopologicalSpace M] [MulAction G M]
  {X : Type w} {f : M → X}
variable [CompactSpace M] [T2Space M] [Nonempty M]

omit [T2Space M] in
theorem isStrictlyAI_of_chain (C : Chain G f) : IsStrictlyAI G (C.stage C.height).space := by
  refine isStrictlyAI_iff.mpr ⟨{
    α := C.height
    space := fun i ↦ (C.stage i.val).space
    instUniform := fun _ ↦ inferInstance
    instCompact := fun _ ↦ inferInstance
    instMetrizable := fun _ ↦ inferInstance
    instAction := fun _ ↦ inferInstance
    instContSMul := fun _ ↦ inferInstance
    instMinimal := fun _ ↦ inferInstance
    proj := fun _ j hij ↦ proj (C.mono hij j.property)
    isFactorMap_proj := fun _ _ _ ↦ isFactorMap_proj _
    proj_refl := fun _ ↦ proj_refl
    proj_comp := fun _ _ _ _ _ ↦ proj_comp _ _
    step := C.step
    limit_bijective := ?_
    nonempty_zero := ⟨(C.stage 0).π (Classical.arbitrary M)⟩
    subsingleton_zero := ?_
    topHomeomorph := Homeomorph.refl _
    topHomeomorph_smul := fun _ _ ↦ rfl
  }⟩
  · -- Recover a common lift of a compatible family from nested compact fibers.
    intro i hi hl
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

theorem exists_isAlmostOneToOneFactor_of_reached [TopologicalSpace X] [MulAction G X]
    (hf : IsFactorMap G f) (A : Stage G f) (h : A.Reached) :
    ∃ π : A.space → X, IsAlmostOneToOneFactor G π := by
  let π (z : A.space) := f (surjInv A.fac.surjective z)
  have he (p) : π (A.π p) = f p := h _ _ (surjInv_eq A.fac.surjective _)
  obtain ⟨p, hp⟩ := (dense_of_mem_residual A.res).nonempty
  refine ⟨π, isAlmostOneToOneFactor_iff.mpr ⟨isFactorMap_iff.mpr ⟨?_, ?_, ?_⟩,
    f p, A.π p, he p, ?_⟩⟩
  · have hπ : π ∘ A.π = f := funext he
    rw [A.fac.isQuotientMap.continuous_iff, hπ]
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

/-- Let a countable group act minimally and continuously by translations on a compact
Hausdorff extremally disconnected minimal left ideal `M`. If a factor map to a metrizable
uniform space `X` sends the distinguished idempotent to a distal point, then `X` admits
a compact metrizable minimal strictly AI almost one-to-one extension. The extension
lies in the universe of `M`, independently of the universe of `X`. -/
public theorem exists_isStrictlyAI_almostOneToOneFactor_of_minimalIdeal
    {G : Type*} [Group G] [Countable G] {M : Type u} [TopologicalSpace M]
    [CompactSpace M] [T2Space M] [Semigroup M] {base : M} [MinimalIdeal base]
    [ExtremallyDisconnected M] [MulAction G M] [ContinuousConstSMul G M]
    [MulAction.IsMinimal G M] [IdealAction G M]
    {X : Type w} [UniformSpace X] [MetrizableSpace X] [MulAction G X]
    {f : M → X} (hf : IsFactorMap G f) (hx : IsDistalPt G (f base)) :
    ∃ (Y : Type u) (_ : UniformSpace Y) (_ : CompactSpace Y)
      (_ : MetrizableSpace Y) (_ : MulAction G Y) (_ : ContinuousConstSMul G Y),
      MulAction.IsMinimal G Y ∧ IsStrictlyAI G Y ∧ ∃ π : Y → X, IsAlmostOneToOneFactor G π := by
  have : Nonempty M := ⟨base⟩
  have : CompactSpace X := by
    rw [← isCompact_univ_iff, ← hf.surjective.range_eq]
    exact isCompact_range hf.continuous
  have : ContinuousConstSMul G X := by
    constructor
    intro g
    apply hf.isQuotientMap.continuous_iff.mpr
    have h : (fun x ↦ g • x) ∘ f = f ∘ (fun p ↦ g • p) :=
      funext fun p ↦ (hf.map_smul g p).symm
    rw [h]
    exact hf.continuous.comp (continuous_const_smul g)
  have : MulAction.IsMinimal G X := hf.isMinimal
  obtain ⟨C⟩ := Stage.nonempty_chain hf hx
  exact ⟨(C.stage C.height).space, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, Stage.isStrictlyAI_of_chain C,
    Stage.exists_isAlmostOneToOneFactor_of_reached hf _ C.done⟩

end PaperLib.Veech
