module

public import PaperLib.Dynamics.Circle.HomeomorphLift
public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import TauCeti.Geometry.Manifold.PLGroupoid.Inverse

import PaperLib.Topology.PL.Interval

/-!
# Piecewise-Affine Circle Homeomorphism Group and Circle PL Structure

This module equips `AddCircle p` ($p > 0$) with its canonical piecewise-linear manifold structure
over `TauCeti.PLGroupoid 𝓘(ℝ)`, characterizes PL circle maps via piecewise-linear lifts, proves
automatic PL regularity of inverses of PL circle homeomorphisms, defines the rigid circle rotation
homeomorphism `Dynamics.circleRotHomeo`, and constructs the subgroup
`Dynamics.paffPosCircleSubgroup` of orientation-preserving piecewise-affine circle homeomorphisms
inside `UnitAddCircle ≃ₜ UnitAddCircle`.

## Main declarations

- `AddCircle.instHasGroupoidPLGroupoid`: canonical `HasGroupoid (AddCircle p)` instance over
  `TauCeti.PLGroupoid 𝓘(ℝ)` induced by local lift charts.
- `AddCircle.isPLMap_coe`, `AddCircle.isPLMap_iff_isPLOn_univ_of_lift`,
  `AddCircle.isPLMap_symm_of_homeomorph`: PL regularity of the universal covering projection, lift
  characterization of PL maps between circles, and automatic PL inverse regularity.
- `Dynamics.circleRotHomeo`, `Dynamics.circleRotHomeo_def`, `Dynamics.circleRotHomeo_apply`,
  `Dynamics.circleRotHomeo_symm_apply`, `Dynamics.circleRotHomeo_zero`,
  `Dynamics.circleRotHomeo_add`, `Dynamics.circleRotHomeo_neg`, `Dynamics.circleRotHomeo_nsmul`,
  `Dynamics.circleRotHomeo_zsmul`, `Dynamics.circleRotHomeo_injective`,
  `Dynamics.coe_circleRotHomeo_coe`, `Dynamics.hasDegPosOneLift_circleRotHomeo`,
  `Dynamics.isPLMap_circleRotHomeo`: rigid rotation homeomorphisms of `UnitAddCircle`, their
  algebraic group-homomorphism laws, and their PL regularity.
- `Dynamics.paffPosCircleSubgroup`, `Dynamics.paffPosCircleSubgroup_def`,
  `Dynamics.mem_paffPosCircleSubgroup_iff`,
  `Dynamics.isPLOn_univ_of_add_one_of_isPiecewiseAffineOn_Icc`,
  `Dynamics.mem_paffPosCircleSubgroup_iff_exists_lift_isPiecewiseAffineOn_Icc`: the subgroup
  $\mathrm{PAff}_+(\mathbb{S}^1)$ of orientation-preserving piecewise-affine circle homeomorphisms
  and its characterization via $[0, 1]$-piecewise-affine degree-$+1$ lifts.
- `Dynamics.circleRotHomeo_mem_paffPosCircleSubgroup`,
  `Dynamics.piecewiseLinearCircleHomeomorph_mem_paffPosCircleSubgroup`,
  `Dynamics.neg_notMem_paffPosCircleSubgroup`, `Dynamics.exists_nonrot_mem_paffPosCircleSubgroup`:
  membership of rigid rotations and piecewise-linear node interpolations, together with nontrivial
  separation witnesses.

## References

* Juliusz Banecki, Tomasz Szarek, *Distortion in the group of circle homeomorphisms*,
  arXiv:2104.11973 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

open Set Filter Topology
open scoped Manifold

namespace AddCircle

section PLStructure

variable (p : ℝ) [hp : Fact (0 < p)]

private lemma eventuallyEq_add_zsmul_of_coe_eventuallyEq {g h : ℝ → ℝ} {t : ℝ}
    (hg : ContinuousAt g t) (hh : ContinuousAt h t)
    (hcoe : ∀ᶠ u in 𝓝 t, (g u : AddCircle p) = (h u : AddCircle p)) :
    ∃ k : ℤ, g =ᶠ[𝓝 t] fun u ↦ h u + k • p := by
  have ht : (g t : AddCircle p) = (h t : AddCircle p) := hcoe.self_of_nhds
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp ht.symm)
  have hkt : g t - h t = k • p := by linarith
  refine ⟨k, ?_⟩
  have hnear : ∀ᶠ u in 𝓝 t, |(g u - h u) - k • p| < p := by
    have hsub : ContinuousAt (fun u ↦ g u - h u) t := hg.sub hh
    filter_upwards [hsub.eventually (Metric.ball_mem_nhds (g t - h t) hp.out)] with u hu
    rwa [Real.dist_eq, hkt] at hu
  filter_upwards [hcoe, hnear] with u hu hlt
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hu.symm)
  have hum : g u - h u = m • p := by linarith
  have hmk : |((m - k : ℤ) : ℝ)| < 1 := by
    rw [hum, ← sub_smul, zsmul_eq_mul, abs_mul, abs_of_pos hp.out] at hlt
    exact (mul_lt_iff_lt_one_left hp.out).mp hlt
  have hmk_int : |m - k| < 1 := by exact_mod_cast hmk
  rw [sub_eq_zero.mp (Int.abs_lt_one_iff.mp hmk_int)] at hum
  linarith

private lemma isPLMapAt_congr_of_eventuallyEq {E H E' H' M M' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M']
    {f g : M → M'} {x : M} (hfg : f =ᶠ[𝓝 x] g) (hf : TauCeti.IsPLMapAt I I' f x) :
    TauCeti.IsPLMapAt I I' g x := by
  rw [TauCeti.isPLMapAt_iff] at hf ⊢
  have hgfx : g x = f x := hfg.eq_of_nhds.symm
  refine ⟨hf.1.congr_of_eventuallyEq hfg.symm, ?_⟩
  rw [hgfx]
  set c := chartAt H x
  set d := chartAt H' (f x)
  have hcomp_cont : ContinuousAt (c.symm ∘ I.symm) (I (c x)) :=
    (c.continuousAt_symm (mem_chart_target H x)).comp_of_eq I.continuous_symm.continuousAt
      (I.left_inv (c x))
  have hcomp_eq : (c.symm ∘ I.symm) (I (c x)) = x := by
    rw [Function.comp_apply, I.left_inv, c.left_inv (mem_chart_source H x)]
  have hev_nhds : (I' ∘ d ∘ g ∘ c.symm ∘ I.symm) =ᶠ[𝓝 (I (c x))]
      (I' ∘ d ∘ f ∘ c.symm ∘ I.symm) := by
    have htend : Tendsto (c.symm ∘ I.symm) (𝓝 (I (c x))) (𝓝 x) := by
      simpa only [hcomp_eq] using hcomp_cont.tendsto
    have hpre : ∀ᶠ z in 𝓝 (I (c x)), f ((c.symm ∘ I.symm) z) = g ((c.symm ∘ I.symm) z) :=
      hfg.comp_tendsto htend
    filter_upwards [hpre] with z hz
    have hz' : f (c.symm (I.symm z)) = g (c.symm (I.symm z)) := hz
    simp only [Function.comp_apply]
    rw [hz']
  obtain ⟨U, hU_mem, hU_eq⟩ := eventuallyEq_iff_exists_mem.mp hev_nhds
  obtain ⟨V, hVU, hV_open, hxV⟩ := mem_nhds_iff.mp hU_mem
  rw [← TauCeti.isPLWithinAt_inter (u := V) (hV_open.mem_nhds hxV)]
  refine (hf.2.mono inter_subset_left).congr (fun z hz ↦ ?_) ?_
  · exact hU_eq (hVU hz.2)
  · exact hU_eq (hVU hxV)

private lemma chartTransition_isPLOn {c c' : OpenPartialHomeomorph (AddCircle p) ℝ}
    (hc : c ∈ atlas ℝ (AddCircle p)) (hc' : c' ∈ atlas ℝ (AddCircle p)) :
    TauCeti.IsPLOn (c' ∘ c.symm) (c.symm.trans c').source := by
  refine TauCeti.isPLOn_of_locally fun x hx ↦ ?_
  have hxc : x ∈ c.target := hx.1
  have hyc : c.symm x ∈ c.source := c.map_target hxc
  have hyc' : c.symm x ∈ c'.source := hx.2
  obtain ⟨k, hk⟩ := exists_eventuallyEq_add_zsmul
    (fun _ hz ↦ coe_apply_of_mem_atlas hc hz) (fun _ hz ↦ coe_apply_of_mem_atlas hc' hz)
    hyc hyc'
  have hcomp : (c' ∘ c.symm) =ᶠ[𝓝 x] fun u ↦ u + k • p := by
    filter_upwards [hk.comp_tendsto (c.continuousAt_symm hxc),
      c.open_target.mem_nhds hxc] with u h1 h2
    simp only [Function.comp_apply] at h1 ⊢
    rw [h1, c.right_inv h2]
  obtain ⟨U, hU_mem, hU_eq⟩ := eventuallyEq_iff_exists_mem.mp hcomp
  obtain ⟨V, hVU, hV_open, hxV⟩ := mem_nhds_iff.mp hU_mem
  refine ⟨V, hV_open, hxV, ?_⟩
  let A : ℝ →ᴬ[ℝ] ℝ := ContinuousAffineMap.id ℝ ℝ + ContinuousAffineMap.const ℝ ℝ (k • p)
  refine (TauCeti.isPLOn_continuousAffineMap A _).congr fun u hu ↦ ?_
  simpa only [A, ContinuousAffineMap.add_apply, ContinuousAffineMap.coe_id, id_eq,
    ContinuousAffineMap.coe_const, Function.const_apply] using hU_eq (hVU hu.2)

/-- Canonical piecewise-linear manifold structure on `AddCircle p` ($p > 0$), whose charts are the
standard local real lifts and whose transition maps are locally integer translations. -/
noncomputable instance instHasGroupoidPLGroupoid :
    HasGroupoid (AddCircle p) (TauCeti.PLGroupoid 𝓘(ℝ)) where
  compatible {c c'} hc hc' := by
    rw [TauCeti.mem_PLGroupoid_iff]
    constructor
    · simpa only [mfld_simps] using chartTransition_isPLOn p hc hc'
    · simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.symm_symm, mfld_simps] using chartTransition_isPLOn p hc' hc

/-- The quotient projection `ℝ → AddCircle p` ($p > 0$) is a piecewise-linear map. -/
theorem isPLMap_coe : TauCeti.IsPLMap 𝓘(ℝ) 𝓘(ℝ) ((↑) : ℝ → AddCircle p) := by
  rw [TauCeti.isPLMap_iff_forall_isPLMapAt]
  intro t
  rw [TauCeti.isPLMapAt_iff]
  have hcont : ContinuousAt ((↑) : ℝ → AddCircle p) t := (contMDiff_coe p 0).continuous.continuousAt
  refine ⟨hcont, ?_⟩
  set c := chartAt ℝ (t : AddCircle p)
  have hcoe : ∀ᶠ u : ℝ in 𝓝 t, ((c (u : AddCircle p) : ℝ) : AddCircle p) = (u : AddCircle p) := by
    filter_upwards [hcont.preimage_mem_nhds (c.open_source.mem_nhds (mem_chart_source ℝ _))] with
      u hu
    exact coe_apply_of_mem_atlas (chart_mem_atlas ℝ _) hu
  obtain ⟨k, hk⟩ := eventuallyEq_add_zsmul_of_coe_eventuallyEq p
    ((c.continuousAt (mem_chart_source ℝ _)).comp hcont) continuousAt_id hcoe
  let A : ℝ →ᴬ[ℝ] ℝ := ContinuousAffineMap.id ℝ ℝ + ContinuousAffineMap.const ℝ ℝ (k • p)
  obtain ⟨U, hU, hU_eq⟩ := eventuallyEq_iff_exists_mem.mp hk
  rw [TauCeti.isPLWithinAt_iff]
  refine ⟨U, mem_of_mem_nhds hU, ?_, (TauCeti.isPiecewiseAffineOn_continuousAffineMap A U).congr ?_⟩
  · simpa only [mfld_simps] using nhdsWithin_le_nhds hU
  · intro u hu
    simpa only [A, Function.comp_apply, ContinuousAffineMap.add_apply, ContinuousAffineMap.coe_id,
      id_eq, ContinuousAffineMap.coe_const, Function.const_apply, mfld_simps] using hU_eq hu

variable {p} in
/-- A continuous circle map `φ : AddCircle p → AddCircle q` lifting a continuous map `F : ℝ → ℝ`
is piecewise linear on the circle if and only if `F` is piecewise linear on `ℝ`. -/
theorem isPLMap_iff_isPLOn_univ_of_lift {q : ℝ} [Fact (0 < q)]
    {φ : AddCircle p → AddCircle q} {F : ℝ → ℝ}
    (hFc : Continuous F) (hφ : ∀ u : ℝ, φ (u : AddCircle p) = (F u : AddCircle q)) :
    TauCeti.IsPLMap 𝓘(ℝ) 𝓘(ℝ) φ ↔ TauCeti.IsPLOn F Set.univ := by
  constructor
  · intro hφ_pl
    rw [← TauCeti.isPLMap_iff_isPLOn_univ, TauCeti.isPLMap_iff_forall_isPLMapAt]
    intro t
    set d := chartAt ℝ (F t : AddCircle q)
    have hcont_coe : ContinuousAt ((↑) : ℝ → AddCircle p) t :=
      (contMDiff_coe p 0).continuous.continuousAt
    have hsrc : φ (t : AddCircle p) ∈ d.source := by
      rw [hφ t]; exact mem_chart_source ℝ (F t : AddCircle q)
    have hd_cont : ContinuousAt (d ∘ φ ∘ ((↑) : ℝ → AddCircle p)) t :=
      (d.continuousAt hsrc).comp_of_eq
        ((hφ_pl.continuous.continuousAt (x := (t : AddCircle p))).comp hcont_coe) rfl
    have hcoe_ev : ∀ᶠ u : ℝ in 𝓝 t,
        (F u : AddCircle q) = ((d (φ (u : AddCircle p)) : ℝ) : AddCircle q) := by
      have hpre : (φ ∘ ((↑) : ℝ → AddCircle p)) ⁻¹' d.source ∈ 𝓝 t :=
        ((hφ_pl.continuous.continuousAt (x := (t : AddCircle p))).comp hcont_coe).preimage_mem_nhds
          (d.open_source.mem_nhds hsrc)
      filter_upwards [hpre] with u hu
      rw [← hφ u]
      exact (coe_apply_of_mem_atlas (chart_mem_atlas ℝ (F t : AddCircle q)) hu).symm
    obtain ⟨k, hk⟩ := eventuallyEq_add_zsmul_of_coe_eventuallyEq q hFc.continuousAt hd_cont hcoe_ev
    have hcoe_pl : TauCeti.IsPLMapAt 𝓘(ℝ) 𝓘(ℝ) ((↑) : ℝ → AddCircle p) t :=
      (isPLMap_coe p).isPLMapAt t
    have hφ_at : TauCeti.IsPLMapAt 𝓘(ℝ) 𝓘(ℝ) φ (t : AddCircle p) :=
      hφ_pl.isPLMapAt (t : AddCircle p)
    have hd_pl : TauCeti.IsPLMapAt 𝓘(ℝ) 𝓘(ℝ) d (φ (t : AddCircle p)) :=
      TauCeti.isPLMapAt_of_mem_maximalAtlas
        ((TauCeti.PLGroupoid 𝓘(ℝ)).subset_maximalAtlas (chart_mem_atlas ℝ (F t : AddCircle q)))
        hsrc
    let T : ℝ →ᴬ[ℝ] ℝ := ContinuousAffineMap.id ℝ ℝ + ContinuousAffineMap.const ℝ ℝ (k • q)
    have hT_pl : TauCeti.IsPLMapAt 𝓘(ℝ) 𝓘(ℝ) T (d (φ (t : AddCircle p))) :=
      (TauCeti.isPLMap_iff_isPLOn_univ.mpr
        (TauCeti.isPLOn_continuousAffineMap T Set.univ)).isPLMapAt _
    have hcomp : TauCeti.IsPLMapAt 𝓘(ℝ) 𝓘(ℝ) (T ∘ d ∘ φ ∘ ((↑) : ℝ → AddCircle p)) t :=
      ((hT_pl.comp hd_pl).comp hφ_at).comp hcoe_pl
    exact isPLMapAt_congr_of_eventuallyEq hk.symm hcomp
  · intro hF_pl
    rw [TauCeti.isPLMap_iff_forall_isPLMapAt]
    intro x
    set c := chartAt ℝ x
    have hc_pl : TauCeti.IsPLMapAt 𝓘(ℝ) 𝓘(ℝ) c x :=
      TauCeti.isPLMapAt_of_mem_maximalAtlas
        ((TauCeti.PLGroupoid 𝓘(ℝ)).subset_maximalAtlas (chart_mem_atlas ℝ x))
        (mem_chart_source ℝ x)
    have hF_map : TauCeti.IsPLMapAt 𝓘(ℝ) 𝓘(ℝ) F (c x) :=
      (TauCeti.isPLMap_iff_isPLOn_univ.mpr hF_pl).isPLMapAt (c x)
    have hcoe_pl : TauCeti.IsPLMapAt 𝓘(ℝ) 𝓘(ℝ) ((↑) : ℝ → AddCircle q) (F (c x)) :=
      (isPLMap_coe q).isPLMapAt (F (c x))
    have hcomp : TauCeti.IsPLMapAt 𝓘(ℝ) 𝓘(ℝ) (((↑) : ℝ → AddCircle q) ∘ F ∘ c) x :=
      (hcoe_pl.comp hF_map).comp hc_pl
    have hev : (((↑) : ℝ → AddCircle q) ∘ F ∘ c) =ᶠ[𝓝 x] φ := by
      filter_upwards [c.open_source.mem_nhds (mem_chart_source ℝ x)] with z hz
      rw [Function.comp_apply, Function.comp_apply, ← hφ (c z)]
      exact congrArg φ (coe_apply_of_mem_atlas (chart_mem_atlas ℝ x) hz)
    exact isPLMapAt_congr_of_eventuallyEq hev hcomp

variable {p} in
/-- Automatic piecewise-linear regularity of the inverse of a PL homeomorphism between circles
`AddCircle p` and `AddCircle q`. -/
theorem isPLMap_symm_of_homeomorph {q : ℝ} [Fact (0 < q)] {φ : AddCircle p ≃ₜ AddCircle q}
    (hφ : TauCeti.IsPLMap 𝓘(ℝ) 𝓘(ℝ) φ) :
    TauCeti.IsPLMap 𝓘(ℝ) 𝓘(ℝ) φ.symm :=
  TauCeti.IsPLMap.symm (ModelWithCorners.isConvexPolyhedron_range 𝓘(ℝ)) hφ

end PLStructure

end AddCircle

namespace Dynamics

section RigidRotations

/-- Rigid circle rotation homeomorphism $x \mapsto x + \alpha$ on `UnitAddCircle`. -/
def circleRotHomeo (α : UnitAddCircle) : UnitAddCircle ≃ₜ UnitAddCircle :=
  Homeomorph.addRight α

/-- Definitional equality for `Dynamics.circleRotHomeo`. -/
lemma circleRotHomeo_def (α : UnitAddCircle) :
    circleRotHomeo α = Homeomorph.addRight α := rfl

/-- Pointwise evaluation of `Dynamics.circleRotHomeo`. -/
@[simp, grind =] lemma circleRotHomeo_apply (α x : UnitAddCircle) :
    circleRotHomeo α x = x + α := rfl

/-- Pointwise evaluation of the inverse of `Dynamics.circleRotHomeo`. -/
@[simp, grind =] lemma circleRotHomeo_symm_apply (α x : UnitAddCircle) :
    (circleRotHomeo α).symm x = x + -α := rfl

/-- Zero rotation equals the identity homeomorphism `1`. -/
@[simp] theorem circleRotHomeo_zero : circleRotHomeo 0 = 1 := by
  ext x; simp

/-- Composition law `circleRotHomeo (α + β) = circleRotHomeo α * circleRotHomeo β`. -/
theorem circleRotHomeo_add (α β : UnitAddCircle) :
    circleRotHomeo (α + β) = circleRotHomeo α * circleRotHomeo β := by
  ext x; simp [add_comm α β, add_assoc]

/-- Negating the rotation angle inverts `circleRotHomeo α`. -/
theorem circleRotHomeo_neg (α : UnitAddCircle) :
    circleRotHomeo (-α) = (circleRotHomeo α)⁻¹ := by
  ext x; simp

/-- Natural-number scalar multiples of the rotation angle correspond to powers of
`circleRotHomeo α`. -/
theorem circleRotHomeo_nsmul (n : ℕ) (α : UnitAddCircle) :
    circleRotHomeo (n • α) = circleRotHomeo α ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [add_nsmul, one_nsmul, circleRotHomeo_add, ih, pow_succ]

/-- Integer scalar multiples of the rotation angle correspond to integer powers of
`circleRotHomeo α`. -/
theorem circleRotHomeo_zsmul (k : ℤ) (α : UnitAddCircle) :
    circleRotHomeo (k • α) = circleRotHomeo α ^ k := by
  cases k with
  | ofNat n => simpa using circleRotHomeo_nsmul n α
  | negSucc n =>
    rw [Int.negSucc_eq, neg_smul, circleRotHomeo_neg, zpow_neg]
    have hpow : circleRotHomeo α ^ ((n : ℤ) + 1) = circleRotHomeo α ^ (n + 1 : ℕ) := by
      norm_cast
    have hcast : ((n : ℤ) + 1) • α = (n + 1 : ℕ) • α := by
      norm_cast
    rw [hpow, hcast, circleRotHomeo_nsmul]

/-- The rotation embedding `α ↦ circleRotHomeo α` is injective on `UnitAddCircle`. -/
theorem circleRotHomeo_injective : Function.Injective circleRotHomeo := by
  intro α β h
  have h0 := congr_arg (fun f : UnitAddCircle ≃ₜ UnitAddCircle ↦ f 0) h
  simpa only [circleRotHomeo_apply, zero_add] using h0

/-- Coercion bridge between `circleRotHomeo (a : UnitAddCircle)` and `Dynamics.circleRotation a`. -/
theorem coe_circleRotHomeo_coe (a : ℝ) :
    (circleRotHomeo (a : UnitAddCircle) : UnitAddCircle → UnitAddCircle) = circleRotation a := by
  ext z
  induction z using QuotientAddGroup.induction_on with | H x =>
  rw [circleRotHomeo_apply, circleRotation_coe, AddCircle.coe_add, add_comm]

/-- Every rigid rotation `circleRotHomeo α` admits a degree-$+1$ homeomorphic lift. -/
theorem hasDegPosOneLift_circleRotHomeo (α : UnitAddCircle) :
    HasDegPosOneLift (circleRotHomeo α) := by
  induction α using QuotientAddGroup.induction_on with | H a =>
  refine ⟨Homeomorph.addRight a, ⟨(Homeomorph.addRight a).continuous, fun u ↦ ?_⟩,
    fun _ _ h ↦ add_lt_add_left h a, fun u ↦ ?_⟩
  · change ((u + a : ℝ) : UnitAddCircle) = (u : UnitAddCircle) + (a : UnitAddCircle)
    exact AddCircle.coe_add (1 : ℝ) u a
  · change (u + 1) + a = (u + a) + 1; ring

/-- Every rigid rotation `circleRotHomeo α` is piecewise linear on `UnitAddCircle`. -/
theorem isPLMap_circleRotHomeo (α : UnitAddCircle) :
    TauCeti.IsPLMap 𝓘(ℝ) 𝓘(ℝ) (circleRotHomeo α) := by
  induction α using QuotientAddGroup.induction_on with | H a =>
  let A : ℝ →ᴬ[ℝ] ℝ := ContinuousAffineMap.id ℝ ℝ + ContinuousAffineMap.const ℝ ℝ a
  refine (AddCircle.isPLMap_iff_isPLOn_univ_of_lift (p := (1 : ℝ)) (q := (1 : ℝ)) (F := A)
    A.continuous (fun u ↦ ?_)).mpr (TauCeti.isPLOn_continuousAffineMap A Set.univ)
  change (u : UnitAddCircle) + (a : UnitAddCircle) = ((u + a : ℝ) : UnitAddCircle)
  exact (AddCircle.coe_add (1 : ℝ) u a).symm

end RigidRotations

section PAffPosGroup

/-- The subgroup $\mathrm{PAff}_+(\mathbb{S}^1)$ of orientation-preserving piecewise-affine
homeomorphisms of `UnitAddCircle`. -/
def paffPosCircleSubgroup : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle) where
  carrier := {φ | HasDegPosOneLift φ ∧ TauCeti.IsPLMap 𝓘(ℝ) 𝓘(ℝ) φ}
  one_mem' :=
    ⟨hasDegPosOneLift_refl,
      show TauCeti.IsPLMap 𝓘(ℝ) 𝓘(ℝ) (id : UnitAddCircle → UnitAddCircle) from TauCeti.isPLMap_id⟩
  mul_mem' {φ ψ} hφ hψ := by
    refine ⟨hasDegPosOneLift_trans hψ.1 hφ.1, ?_⟩
    change TauCeti.IsPLMap 𝓘(ℝ) 𝓘(ℝ) (⇑φ ∘ ⇑ψ)
    exact hφ.2.comp hψ.2
  inv_mem' {φ} hφ :=
    ⟨hasDegPosOneLift_symm hφ.1, AddCircle.isPLMap_symm_of_homeomorph hφ.2⟩

/-- Definitional equality for `Dynamics.paffPosCircleSubgroup`. -/
lemma paffPosCircleSubgroup_def :
    (paffPosCircleSubgroup : Set (UnitAddCircle ≃ₜ UnitAddCircle)) =
      {φ | HasDegPosOneLift φ ∧ TauCeti.IsPLMap 𝓘(ℝ) 𝓘(ℝ) φ} := rfl

/-- Membership characterization for `Dynamics.paffPosCircleSubgroup`. -/
@[simp, grind =] lemma mem_paffPosCircleSubgroup_iff {φ : UnitAddCircle ≃ₜ UnitAddCircle} :
    φ ∈ paffPosCircleSubgroup ↔ HasDegPosOneLift φ ∧ TauCeti.IsPLMap 𝓘(ℝ) 𝓘(ℝ) φ := Iff.rfl

/-- Any map $F : \mathbb{R} \to \mathbb{R}$ satisfying $F(u + 1) = F(u) + 1$ everywhere that is
piecewise affine on some unit interval $[a, a + 1]$ is globally piecewise linear on $\mathbb{R}$. -/
theorem isPLOn_univ_of_add_one_of_isPiecewiseAffineOn_Icc {F : ℝ → ℝ} {a : ℝ}
    (hper : ∀ u : ℝ, F (u + 1) = F u + 1)
    (hPA : TauCeti.IsPiecewiseAffineOn F (Set.Icc a (a + 1))) :
    TauCeti.IsPLOn F Set.univ := by
  obtain ⟨m, C, A, hC, hcov, heq⟩ := TauCeti.isPiecewiseAffineOn_iff.mp hPA
  let T : ℤ → (ℝ →ᴬ[ℝ] ℝ) := fun k ↦
    ContinuousAffineMap.id ℝ ℝ - ContinuousAffineMap.const ℝ ℝ (k : ℝ)
  let D : Fin m × ℤ → Set ℝ := fun p ↦ (T p.2) ⁻¹' (Set.Icc a (a + 1) ∩ C p.1)
  let B : Fin m × ℤ → (ℝ →ᴬ[ℝ] ℝ) := fun p ↦
    (A p.1).comp (T p.2) + ContinuousAffineMap.const ℝ ℝ (p.2 : ℝ)
  have hD_poly : ∀ p : Fin m × ℤ, TauCeti.IsConvexPolyhedron (D p) := fun p ↦
    ((TauCeti.isConvexPolyhedron_Icc a (a + 1)).inter (hC p.1)).preimage (T p.2)
  have hD_cov : Set.univ ⊆ ⋃ p : Fin m × ℤ, D p := by
    intro u _
    let k : ℤ := ⌊u - a⌋
    let t : ℝ := a + Int.fract (u - a)
    have ht_Icc : t ∈ Set.Icc a (a + 1) :=
      ⟨by linarith [Int.fract_nonneg (u - a)], by linarith [Int.fract_lt_one (u - a)]⟩
    obtain ⟨i, hiC⟩ := Set.mem_iUnion.mp (hcov ht_Icc)
    have hTk : T k u = t := by
      simp only [T, t, k, ContinuousAffineMap.sub_apply, ContinuousAffineMap.coe_id, id_eq,
        ContinuousAffineMap.coe_const, Function.const_apply]
      linarith [Int.fract_add_floor (u - a)]
    refine Set.mem_iUnion.mpr ⟨(i, k), ?_⟩
    change T k u ∈ Set.Icc a (a + 1) ∩ C i
    rw [hTk]
    exact ⟨ht_Icc, hiC⟩
  have hD_eq : ∀ p : Fin m × ℤ, Set.EqOn F (B p) (Set.univ ∩ D p) := by
    rintro ⟨i, k⟩ u ⟨_, hu⟩
    have hu_mem : T k u ∈ Set.Icc a (a + 1) ∩ C i := hu
    have hTu : T k u = u - (k : ℝ) := by
      simp [T]
    have hF_shift : F (T k u + k) = F (T k u) + k := by
      simpa using AddCircle.lift_add_int_mul (T := (1 : ℝ)) hper (T k u) k
    have hF_u : F u = F (T k u + k) := by rw [hTu, sub_add_cancel]
    rw [hF_u, hF_shift, heq i hu_mem]
    simp [B]
  refine TauCeti.isPLOn_of_locallyFinite (C := D) (A := B) (fun x _ ↦ ?_) hD_poly hD_cov hD_eq
  refine ⟨Set.Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
  refine ((Set.finite_univ (α := Fin m)).prod (Set.finite_Icc ⌊x - a - 2⌋ ⌈x - a + 1⌉)).subset ?_
  rintro ⟨i, k⟩ ⟨u, huD, huU⟩
  refine ⟨Set.mem_univ i, ?_⟩
  have hu_Icc : u - (k : ℝ) ∈ Set.Icc a (a + 1) := by
    simpa [D, T] using huD.1
  have hlo : (⌊x - a - 2⌋ : ℝ) < (k : ℝ) := by
    linarith [Int.floor_le (x - a - 2), hu_Icc.2, huU.1]
  have hhi : (k : ℝ) < (⌈x - a + 1⌉ : ℝ) := by
    linarith [Int.le_ceil (x - a + 1), hu_Icc.1, huU.2]
  exact ⟨le_of_lt (by exact_mod_cast hlo), le_of_lt (by exact_mod_cast hhi)⟩

/-- A circle homeomorphism $\varphi : \mathbb{S}^1 \simeq_t \mathbb{S}^1$ belongs to
$\mathrm{PAff}_+(\mathbb{S}^1)$ if and only if it admits a strictly increasing degree-$+1$
homeomorphic lift $F : \mathbb{R} \simeq_t \mathbb{R}$ that is piecewise affine on $[0, 1]$. -/
theorem mem_paffPosCircleSubgroup_iff_exists_lift_isPiecewiseAffineOn_Icc
    {φ : UnitAddCircle ≃ₜ UnitAddCircle} :
    φ ∈ paffPosCircleSubgroup ↔
      ∃ F : ℝ ≃ₜ ℝ, IsCircleMapLift F φ ∧ StrictMono F ∧
        (∀ u : ℝ, F (u + 1) = F u + 1) ∧ TauCeti.IsPiecewiseAffineOn F (Set.Icc 0 1) := by
  rw [mem_paffPosCircleSubgroup_iff]
  constructor
  · rintro ⟨⟨F, hL, hsm, hper⟩, hpl⟩
    have hF_pl : TauCeti.IsPLOn F Set.univ :=
      (AddCircle.isPLMap_iff_isPLOn_univ_of_lift F.continuous
        (fun u ↦ (hL.semiconj u).symm)).mp hpl
    exact ⟨F, hL, hsm, hper,
      TauCeti.isPLOn_Icc_iff_isPiecewiseAffineOn.mp (hF_pl.mono (Set.subset_univ _))⟩
  · rintro ⟨F, hL, hsm, hper, hPA⟩
    refine ⟨⟨F, hL, hsm, hper⟩, ?_⟩
    have hPA0 : TauCeti.IsPiecewiseAffineOn F (Set.Icc (0 : ℝ) (0 + 1)) := by
      simpa only [zero_add] using hPA
    exact (AddCircle.isPLMap_iff_isPLOn_univ_of_lift F.continuous
      (fun u ↦ (hL.semiconj u).symm)).mpr
      (isPLOn_univ_of_add_one_of_isPiecewiseAffineOn_Icc (a := 0) hper hPA0)

/-- Every rigid rotation `circleRotHomeo α` belongs to `paffPosCircleSubgroup`. -/
theorem circleRotHomeo_mem_paffPosCircleSubgroup (α : UnitAddCircle) :
    circleRotHomeo α ∈ paffPosCircleSubgroup :=
  mem_paffPosCircleSubgroup_iff.mpr ⟨hasDegPosOneLift_circleRotHomeo α, isPLMap_circleRotHomeo α⟩

/-- Every orientation-preserving piecewise-linear circle homeomorphism
`Dynamics.piecewiseLinearCircleHomeomorph` belongs to `paffPosCircleSubgroup`. -/
theorem piecewiseLinearCircleHomeomorph_mem_paffPosCircleSubgroup {n : ℕ} [NeZero n]
    (x y : Fin n → ℝ) (hx : StrictMono x)
    (hx_span : x ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ < x ⟨0, NeZero.pos n⟩ + 1)
    (hy : StrictMono y)
    (hy_span : y ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ < y ⟨0, NeZero.pos n⟩ + 1) :
    piecewiseLinearCircleHomeomorph x y hx hx_span hy hy_span ∈ paffPosCircleSubgroup := by
  rw [mem_paffPosCircleSubgroup_iff]
  refine ⟨hasDegPosOneLift_piecewiseLinearCircleHomeomorph hx hx_span hy hy_span, ?_⟩
  refine (AddCircle.isPLMap_iff_isPLOn_univ_of_lift (continuous_plCircleLift y hx hx_span)
    (piecewiseLinearCircleHomeomorph_coe x y hx hx_span hy hy_span)).mpr ?_
  refine isPLOn_univ_of_add_one_of_isPiecewiseAffineOn_Icc (plCircleLift_add_one x y)
    (a := x ⟨0, NeZero.pos n⟩) ?_
  let slope : Fin n → ℝ := fun k ↦
    (extCircleNodes y k.succ - extCircleNodes y k.castSucc) /
      (extCircleNodes x k.succ - extCircleNodes x k.castSucc)
  let A : Fin n → (ℝ →ᴬ[ℝ] ℝ) := fun k ↦
    slope k • ContinuousAffineMap.id ℝ ℝ +
      ContinuousAffineMap.const ℝ ℝ (extCircleNodes y k.castSucc -
        slope k * extCircleNodes x k.castSucc)
  refine TauCeti.isPiecewiseAffineOn_of_finite
    (C := fun k : Fin n ↦ Set.Icc (extCircleNodes x k.castSucc) (extCircleNodes x k.succ))
    (A := A) (fun k ↦ TauCeti.isConvexPolyhedron_Icc _ _)
    (fun w hw ↦ Set.mem_iUnion.mpr (exists_subinterval_of_mem_Icc hw)) fun k w hw ↦ ?_
  rw [plCircleLift_eq_plCircleBase_of_mem_Icc y hx hx_span hw.1,
    plCircleBase_eq_affine_of_mem_Icc y hx hx_span k hw.2]
  simp only [A, slope, ContinuousAffineMap.add_apply, ContinuousAffineMap.smul_apply,
    ContinuousAffineMap.coe_id, id_eq, smul_eq_mul, ContinuousAffineMap.coe_const,
    Function.const_apply]
  field_simp [(extCircleNodes_step_pos hx hx_span k).ne']
  ring

/-- Negative witness: reflection `Homeomorph.neg UnitAddCircle` is not in
`paffPosCircleSubgroup`. -/
theorem neg_notMem_paffPosCircleSubgroup :
    Homeomorph.neg UnitAddCircle ∉ paffPosCircleSubgroup :=
  fun h ↦ not_hasDegPosOneLift_neg (mem_paffPosCircleSubgroup_iff.mp h).1

/-- Non-rotation positive witness: `paffPosCircleSubgroup` contains a genuine piecewise-linear
homeomorphism distinct from every rigid rotation `circleRotHomeo α`. -/
theorem exists_nonrot_mem_paffPosCircleSubgroup :
    ∃ φ ∈ paffPosCircleSubgroup, ∀ α : UnitAddCircle, φ ≠ circleRotHomeo α := by
  let x : Fin 2 → ℝ := ![0, 1 / 2]
  let y : Fin 2 → ℝ := ![0, 1 / 4]
  have hx : StrictMono x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢
  have hx_span : x ⟨2 - 1, by decide⟩ < x ⟨0, by decide⟩ + 1 := by
    change x 1 < x 0 + 1
    norm_num [x]
  have hy : StrictMono y := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [y] at hij ⊢
  have hy_span : y ⟨2 - 1, by decide⟩ < y ⟨0, by decide⟩ + 1 := by
    change y 1 < y 0 + 1
    norm_num [y]
  let φ := piecewiseLinearCircleHomeomorph x y hx hx_span hy hy_span
  refine ⟨φ, piecewiseLinearCircleHomeomorph_mem_paffPosCircleSubgroup x y hx hx_span hy hy_span,
    fun α hEq ↦ ?_⟩
  have h0 : φ (0 : UnitAddCircle) = 0 := by
    simpa [φ, x, y] using piecewiseLinearCircleHomeomorph_node hx hx_span hy hy_span 0
  have hα : α = 0 := by
    have := congr_arg (fun f : UnitAddCircle ≃ₜ UnitAddCircle ↦ f 0) hEq
    simpa [h0, circleRotHomeo_apply] using this.symm
  have hhalf : φ ((1 / 2 : ℝ) : UnitAddCircle) = ((1 / 4 : ℝ) : UnitAddCircle) := by
    simpa [φ, x, y] using piecewiseLinearCircleHomeomorph_node hx hx_span hy hy_span 1
  have hrot : circleRotHomeo α ((1 / 2 : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := by
    simp [hα]
  have hdiff : ((1 / 4 : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := by
    rw [← hhalf, hEq, hrot]
  obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (1 / 4) (1 / 2)).mp hdiff
  have hk1 : (-1 : ℤ) < k := by exact_mod_cast (by linarith : (-1 : ℝ) < (k : ℝ))
  have hk2 : k < (0 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < (0 : ℝ))
  omega

end PAffPosGroup

end Dynamics
