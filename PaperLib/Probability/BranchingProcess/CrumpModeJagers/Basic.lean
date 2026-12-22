module

public import PaperLib.Probability.PointProcess.HawkesCluster.Tree

import TauCeti.Probability.Independence.InfinitePi

/-!
# Crump–Mode–Jagers Branching Law, Birth Point Measure, and Explosion

Develops the general Crump–Mode–Jagers (CMJ) branching process on Ulam–Harris trees `List ℕ`
driven by an arbitrary reproduction point-process law `Pξ : Measure (Measure ℝ≥0)` on the
nonnegative half-line `ℝ≥0`, extending the Ulam–Harris birth-time and first-generation subtree
framework of `PaperLib.Probability.PointProcess.HawkesCluster.Tree`.

We construct the general Ulam–Harris subtree shift `cmjSubtree`, establish suffix monotonicity and
strict-suffix locality of `clusterBirthTime`, define the infinite-product CMJ law `cmjLaw` with
subtree self-similarity, first-generation mutual independence, and genealogically incomparable
subtree independence, and build the half-line birth point measure `cmjPointMeasure`, ordered
chronological birth times `cmjBirthTimeOrd`, explosion time `cmjExplosionTime`, explosion event
`cmjExplosionEvent`, deterministic explosion characterizations, and concrete explosive and
non-explosive benchmark laws.

## Main declarations

- `PaperLib.ProbabilityTheory.cmjSubtree`, `PaperLib.ProbabilityTheory.clusterBirthTime_append`,
  `PaperLib.ProbabilityTheory.clusterBirthTime_le_of_suffix`,
  `PaperLib.ProbabilityTheory.clusterBirthTime_congr_of_strict_suffix`
- `PaperLib.ProbabilityTheory.cmjLaw`, `PaperLib.ProbabilityTheory.hawkesClusterLaw_eq_cmjLaw`,
  `PaperLib.ProbabilityTheory.measurePreserving_cmjSubtree`,
  `PaperLib.ProbabilityTheory.measurePreserving_clusterSubtree_cmjLaw`,
  `PaperLib.ProbabilityTheory.iIndepFun_clusterSubtree_cmjLaw`,
  `PaperLib.ProbabilityTheory.indepFun_root_clusterSubtree_cmjLaw`,
  `PaperLib.ProbabilityTheory.indepFun_root_single_clusterSubtree_cmjLaw`,
  `PaperLib.ProbabilityTheory.map_root_prod_clusterSubtree_cmjLaw`,
  `PaperLib.ProbabilityTheory.indepFun_cmjSubtree_of_not_suffix`
- `PaperLib.ProbabilityTheory.cmjPointMeasure`,
  `PaperLib.ProbabilityTheory.root_Iic_le_cmjPointMeasure_Iic`,
  `PaperLib.ProbabilityTheory.cmjPointMeasure_Iic_eq_top_of_root_Iic_eq_top`,
  `PaperLib.ProbabilityTheory.map_coe_cmjPointMeasure_eq_clusterMeasure`
- `PaperLib.ProbabilityTheory.cmjBirthTimeOrd`, `PaperLib.ProbabilityTheory.cmjExplosionTime`,
  `PaperLib.ProbabilityTheory.cmjExplosionEvent`,
  `PaperLib.ProbabilityTheory.cmjPointMeasure_Iic_eq_top_iff_infinite`,
  `PaperLib.ProbabilityTheory.cmjExplosionTime_lt_top_iff_exists_Iic_eq_top`,
  `PaperLib.ProbabilityTheory.cmjExplosionTime_lt_top_iff_exists_infinite_birthTime_le`,
  `PaperLib.ProbabilityTheory.cmjExplosionTime_le_add_cmjSubtree`,
  `PaperLib.ProbabilityTheory.cmjExplosionTime_lt_top_iff_root_or_clusterSubtree`
- `PaperLib.ProbabilityTheory.IsExplosiveCMJ`, `PaperLib.ProbabilityTheory.IsNonExplosiveCMJ`,
  `PaperLib.ProbabilityTheory.isNonExplosiveCMJ_dirac_zero`,
  `PaperLib.ProbabilityTheory.isExplosiveCMJ_dirac_two_smul_dirac_zero`

## References

* Oleksii Galganov, Andrii Ilienko, *Explosion and non-explosion in pure birth
  Crump--Mode--Jagers branching processes*, arXiv:2601.06850 (2026) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. General Ulam–Harris Subtree Shift and Suffix Locality of Birth Times -/

/-- Subtree shift `cmjSubtree v ω : List ℕ → Measure ℝ≥0` rooted at the Ulam–Harris node
`v : List ℕ`, mapping `u ↦ ω (u ++ v)`. -/
def cmjSubtree (v : List ℕ) (ω : List ℕ → Measure ℝ≥0) : List ℕ → Measure ℝ≥0 :=
  fun u ↦ ω (u ++ v)

/-- Definitional unfolding of `cmjSubtree`. -/
theorem cmjSubtree_def (v : List ℕ) (ω : List ℕ → Measure ℝ≥0) :
    cmjSubtree v ω = fun u ↦ ω (u ++ v) := (rfl)

@[simp, grind =] theorem cmjSubtree_apply (v : List ℕ) (ω : List ℕ → Measure ℝ≥0) (u : List ℕ) :
    cmjSubtree v ω u = ω (u ++ v) := (rfl)

@[simp, grind =] theorem cmjSubtree_nil (ω : List ℕ → Measure ℝ≥0) :
    cmjSubtree [] ω = ω := by
  ext u; simp

@[simp, grind =] theorem cmjSubtree_append (v w : List ℕ) (ω : List ℕ → Measure ℝ≥0) :
    cmjSubtree v (cmjSubtree w ω) = cmjSubtree (v ++ w) ω := by
  ext u; simp [List.append_assoc]

/-- Specializing `cmjSubtree` to a first-generation child `[i]` recovers `clusterSubtree i`. -/
theorem cmjSubtree_singleton (i : ℕ) (ω : List ℕ → Measure ℝ≥0) :
    cmjSubtree [i] ω = clusterSubtree i ω := by
  ext u; simp

/-- Measurability of the subtree shift `cmjSubtree v` with respect to the product σ-algebra. -/
@[fun_prop] theorem measurable_cmjSubtree (v : List ℕ) :
    Measurable (cmjSubtree v) :=
  measurable_pi_iff.mpr fun u ↦ measurable_pi_apply (u ++ v)

/-- Birth-time shift identity along the subtree rooted at `v`:
`clusterBirthTime ω (u ++ v) = clusterBirthTime ω v + clusterBirthTime (cmjSubtree v ω) u`. -/
theorem clusterBirthTime_append (ω : List ℕ → Measure ℝ≥0) (v u : List ℕ) :
    clusterBirthTime ω (u ++ v) =
      clusterBirthTime ω v + clusterBirthTime (cmjSubtree v ω) u := by
  induction u with
  | nil => simp
  | cons i u ih =>
    simp only [List.cons_append, clusterBirthTime_cons, ih, cmjSubtree_apply, add_assoc]

/-- Birth times are nondecreasing along Ulam–Harris suffixes (genealogical descendants): if
`v <:+ w`, then `clusterBirthTime ω v ≤ clusterBirthTime ω w`. -/
theorem clusterBirthTime_le_of_suffix (ω : List ℕ → Measure ℝ≥0) {v w : List ℕ} (h : v <:+ w) :
    clusterBirthTime ω v ≤ clusterBirthTime ω w := by
  obtain ⟨u, rfl⟩ := h
  rw [clusterBirthTime_append]
  exact le_self_add

/-- Strict-suffix locality of `clusterBirthTime`: the birth time of `v` depends only on the
reproduction point measures `ω p` at strict suffixes `p <:+ v`, `p ≠ v` (the strict ancestors of
`v`). -/
theorem clusterBirthTime_congr_of_strict_suffix {ω₁ ω₂ : List ℕ → Measure ℝ≥0} {v : List ℕ}
    (h : ∀ p : List ℕ, p <:+ v → p ≠ v → ω₁ p = ω₂ p) :
    clusterBirthTime ω₁ v = clusterBirthTime ω₂ v := by
  induction v with
  | nil => simp
  | cons i u ih =>
    have hu_suf : u <:+ i :: u := ⟨[i], rfl⟩
    have hu_ne : u ≠ i :: u := by
      intro heq
      have hlen := congrArg List.length heq
      simp at hlen
    have ih_eq : clusterBirthTime ω₁ u = clusterBirthTime ω₂ u := by
      refine ih fun p hp hpne ↦ h p (hp.trans hu_suf) ?_
      rintro rfl
      have hlen := hp.length_le
      simp at hlen
    simp only [clusterBirthTime_cons, ih_eq, h u hu_suf hu_ne]

/-! ### 2. Crump–Mode–Jagers Branching Law and Subtree Independence -/

/-- Infinite-product Crump–Mode–Jagers branching law on `List ℕ → Measure ℝ≥0`, assigning i.i.d.
reproduction point measures with law `Pξ` to every Ulam–Harris node. -/
def cmjLaw (Pξ : Measure (Measure ℝ≥0)) : Measure (List ℕ → Measure ℝ≥0) :=
  Measure.infinitePi fun _ : List ℕ ↦ Pξ

/-- Definitional unfolding of `cmjLaw`. -/
theorem cmjLaw_def (Pξ : Measure (Measure ℝ≥0)) :
    cmjLaw Pξ = Measure.infinitePi fun _ : List ℕ ↦ Pξ := (rfl)

/-- `cmjLaw Pξ` is a probability measure whenever the reproduction law `Pξ` is a probability
measure. -/
instance instIsProbabilityMeasureCmjLaw (Pξ : Measure (Measure ℝ≥0)) [IsProbabilityMeasure Pξ] :
    IsProbabilityMeasure (cmjLaw Pξ) := by
  rw [cmjLaw_def]; infer_instance

/-- The Hawkes–Oakes cluster law with kernel `φ` coincides with the Crump–Mode–Jagers branching law
driven by `(offspringIntensity φ).poissonLaw`. -/
theorem hawkesClusterLaw_eq_cmjLaw (φ : ℝ → ℝ) :
    hawkesClusterLaw φ = cmjLaw (offspringIntensity φ).poissonLaw := by
  rw [hawkesClusterLaw_def, cmjLaw_def]

/-- For every Ulam–Harris node `v : List ℕ`, the subtree shift `cmjSubtree v` preserves
`cmjLaw Pξ`. -/
theorem measurePreserving_cmjSubtree (Pξ : Measure (Measure ℝ≥0)) [IsProbabilityMeasure Pξ]
    (v : List ℕ) :
    MeasurePreserving (cmjSubtree v) (cmjLaw Pξ) (cmjLaw Pξ) := by
  refine ⟨measurable_cmjSubtree v, ?_⟩
  rw [cmjLaw_def]
  exact Measure.map_infinitePi_infinitePi_of_inj
    (f := fun u : List ℕ ↦ u ++ v) (fun _ _ h ↦ List.append_inj_left' h rfl)

/-- Each first-generation subtree projection `clusterSubtree i` preserves `cmjLaw Pξ`. -/
theorem measurePreserving_clusterSubtree_cmjLaw (Pξ : Measure (Measure ℝ≥0))
    [IsProbabilityMeasure Pξ] (i : ℕ) :
    MeasurePreserving (clusterSubtree i) (cmjLaw Pξ) (cmjLaw Pξ) := by
  have heq : clusterSubtree i = cmjSubtree [i] :=
    funext fun ω ↦ (cmjSubtree_singleton i ω).symm
  rw [heq]
  exact measurePreserving_cmjSubtree Pξ [i]

/-- Under `cmjLaw Pξ`, the first-generation subtrees `(clusterSubtree i)_{i : ℕ}` are mutually
independent. -/
theorem iIndepFun_clusterSubtree_cmjLaw (Pξ : Measure (Measure ℝ≥0))
    [IsProbabilityMeasure Pξ] :
    iIndepFun clusterSubtree (cmjLaw Pξ) := by
  have hinj : Function.Injective (fun p : ℕ × List ℕ ↦ p.2 ++ [p.1]) := by
    rintro ⟨i₁, u₁⟩ ⟨i₂, u₂⟩ h
    obtain ⟨hu, hi⟩ := List.append_inj' h rfl
    exact Prod.ext (List.singleton_inj.mp hi) hu
  have hmap : (cmjLaw Pξ).map (fun ω (i : ℕ) (u : List ℕ) ↦ ω (u ++ [i])) =
      Measure.infinitePi (fun _ : ℕ ↦ cmjLaw Pξ) := by
    have h1 := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : List ℕ ↦ Pξ) hinj
    have hcurry := Measure.infinitePi_map_curry (μ := fun (_ : ℕ) (_ : List ℕ) ↦ Pξ)
    rw [cmjLaw_def]
    have hcomp : (fun ω (i : ℕ) (u : List ℕ) ↦ ω (u ++ [i])) =
        (MeasurableEquiv.curry ℕ (List ℕ) (Measure ℝ≥0)) ∘
          (fun (ω : List ℕ → Measure ℝ≥0) (p : ℕ × List ℕ) ↦ ω (p.2 ++ [p.1])) := rfl
    rw [hcomp, ← Measure.map_map (MeasurableEquiv.curry _ _ _).measurable (by fun_prop), h1,
      hcurry]
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i ↦ measurable_clusterSubtree i)]
  simp_rw [(measurePreserving_clusterSubtree_cmjLaw Pξ _).map_eq]
  have hfun : (fun (ω : List ℕ → Measure ℝ≥0) (i : ℕ) ↦ clusterSubtree i ω) =
      fun ω i u ↦ ω (u ++ [i]) := by
    ext ω i u; simp
  rw [hfun, hmap]

/-- Under `cmjLaw Pξ`, the root reproduction point measure `ω ↦ ω []` is independent of the entire
sequence of first-generation subtrees `ω ↦ (fun i : ℕ ↦ clusterSubtree i ω)`. -/
theorem indepFun_root_clusterSubtree_cmjLaw (Pξ : Measure (Measure ℝ≥0))
    [IsProbabilityMeasure Pξ] :
    IndepFun (fun ω : List ℕ → Measure ℝ≥0 ↦ ω [])
      (fun ω (i : ℕ) ↦ clusterSubtree i ω) (cmjLaw Pξ) := by
  let S : Set (List ℕ) := {[]}
  let T : Set (List ℕ) := {w | ∃ i u, w = u ++ [i]}
  have hST : Disjoint S T := by
    rw [Set.disjoint_left]
    rintro _ rfl ⟨i, u, h⟩
    cases u <;> simp at h
  have hind := indepFun_domRestrict_infinitePi (fun _ : List ℕ ↦ Pξ) hST
  let φ : (S → Measure ℝ≥0) → Measure ℝ≥0 := fun x ↦ x ⟨[], rfl⟩
  let ψ : (T → Measure ℝ≥0) → ℕ → List ℕ → Measure ℝ≥0 :=
    fun y i u ↦ y ⟨u ++ [i], ⟨i, u, rfl⟩⟩
  have h1 : Measurable φ := measurable_pi_apply _
  have h2 : Measurable ψ :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun u ↦ measurable_pi_apply _
  have hcomp2 :
      ψ ∘ T.domRestrict = fun (ω : List ℕ → Measure ℝ≥0) (i : ℕ) ↦ clusterSubtree i ω := by
    ext ω i u; simp [ψ]
  rw [cmjLaw_def, ← hcomp2]
  exact hind.comp h1 h2

/-- Under `cmjLaw Pξ`, the root reproduction point measure `ω ↦ ω []` is independent of the `i`-th
subtree `clusterSubtree i` for each `i : ℕ`. -/
theorem indepFun_root_single_clusterSubtree_cmjLaw (Pξ : Measure (Measure ℝ≥0))
    [IsProbabilityMeasure Pξ] (i : ℕ) :
    IndepFun (fun ω : List ℕ → Measure ℝ≥0 ↦ ω []) (clusterSubtree i) (cmjLaw Pξ) :=
  (indepFun_root_clusterSubtree_cmjLaw Pξ).comp measurable_id (measurable_pi_apply i)

/-- Under `cmjLaw Pξ`, the joint law of `(ω [], fun i ↦ clusterSubtree i ω)` is the product measure
`Pξ.prod (Measure.infinitePi fun _ ↦ cmjLaw Pξ)`. -/
theorem map_root_prod_clusterSubtree_cmjLaw (Pξ : Measure (Measure ℝ≥0))
    [IsProbabilityMeasure Pξ] :
    (cmjLaw Pξ).map (fun ω ↦ (ω [], fun i : ℕ ↦ clusterSubtree i ω)) =
      Pξ.prod (Measure.infinitePi fun _ : ℕ ↦ cmjLaw Pξ) := by
  have hm1 : Measurable fun ω : List ℕ → Measure ℝ≥0 ↦ ω [] := measurable_pi_apply []
  have hm2 : Measurable fun (ω : List ℕ → Measure ℝ≥0) (i : ℕ) ↦ clusterSubtree i ω :=
    measurable_pi_iff.mpr measurable_clusterSubtree
  rw [(indepFun_root_clusterSubtree_cmjLaw Pξ).map_prod_eq_prod_map_map
    hm1.aemeasurable hm2.aemeasurable]
  congr 1
  · rw [cmjLaw_def, Measure.infinitePi_map_eval]
  · rw [(iIndepFun_iff_map_fun_eq_infinitePi_map measurable_clusterSubtree).mp
      (iIndepFun_clusterSubtree_cmjLaw Pξ)]
    simp_rw [(measurePreserving_clusterSubtree_cmjLaw Pξ _).map_eq]

private lemma suffix_or_suffix_of_append_eq {q v u w : List ℕ} (h : q ++ v = u ++ w) :
    v <:+ w ∨ w <:+ v := by
  rcases le_total v.length w.length with hvw | hwv
  · left
    let k := w.length - v.length
    refine ⟨w.take k, ?_⟩
    have hw : w.take k ++ w.drop k = w := List.take_append_drop k w
    have heq : q ++ v = (u ++ w.take k) ++ w.drop k := by
      rw [List.append_assoc, hw, h]
    have hlen : v.length = (w.drop k).length := by
      simp only [List.length_drop, k]
      omega
    rw [List.append_inj_right' heq hlen, hw]
  · right
    let k := v.length - w.length
    refine ⟨v.take k, ?_⟩
    have hv : v.take k ++ v.drop k = v := List.take_append_drop k v
    have heq : (q ++ v.take k) ++ v.drop k = u ++ w := by
      rw [List.append_assoc, hv, h]
    have hlen : (v.drop k).length = w.length := by
      simp only [List.length_drop, k]
      omega
    rw [← List.append_inj_right' heq hlen, hv]

/-- For genealogically incomparable Ulam–Harris nodes `v, w : List ℕ` (neither `v <:+ w` nor
`w <:+ v`), the subtree `cmjSubtree v` is independent under `cmjLaw Pξ` of the triple
`(clusterBirthTime · v, clusterBirthTime · w, cmjSubtree w)`. -/
theorem indepFun_cmjSubtree_of_not_suffix (Pξ : Measure (Measure ℝ≥0))
    [IsProbabilityMeasure Pξ] {v w : List ℕ} (hvw : ¬ v <:+ w) (hwv : ¬ w <:+ v) :
    IndepFun (cmjSubtree v)
      (fun ω ↦ (clusterBirthTime ω v, clusterBirthTime ω w, cmjSubtree w ω))
      (cmjLaw Pξ) := by
  classical
  let S : Set (List ℕ) := {z : List ℕ | v <:+ z}
  let T : Set (List ℕ) := Sᶜ
  have hind := indepFun_domRestrict_infinitePi (fun _ : List ℕ ↦ Pξ)
    (disjoint_compl_right (a := S))
  let φ : (S → Measure ℝ≥0) → List ℕ → Measure ℝ≥0 :=
    fun x u ↦ x ⟨u ++ v, ⟨u, rfl⟩⟩
  have hφ : Measurable φ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  let extT : (T → Measure ℝ≥0) → List ℕ → Measure ℝ≥0 :=
    fun y z ↦ if hz : z ∈ T then y ⟨z, hz⟩ else 0
  have hextT : Measurable extT := by
    refine measurable_pi_iff.mpr fun z ↦ ?_
    change Measurable fun y : T → Measure ℝ≥0 ↦ if hz : z ∈ T then y ⟨z, hz⟩ else 0
    by_cases hz : z ∈ T
    · simp only [hz, ↓reduceDIte]
      exact measurable_pi_apply (⟨z, hz⟩ : T)
    · simp only [hz, ↓reduceDIte]
      exact measurable_const
  let ψ : (T → Measure ℝ≥0) → ℝ≥0∞ × ℝ≥0∞ × (List ℕ → Measure ℝ≥0) :=
    fun y ↦ (clusterBirthTime (extT y) v, clusterBirthTime (extT y) w, cmjSubtree w (extT y))
  have hψ : Measurable ψ := by fun_prop
  have hcomp1 : φ ∘ S.domRestrict = cmjSubtree v := rfl
  have hcomp2 : ψ ∘ T.domRestrict =
      fun ω ↦ (clusterBirthTime ω v, clusterBirthTime ω w, cmjSubtree w ω) := by
    ext ω : 1
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · refine clusterBirthTime_congr_of_strict_suffix fun p hp hpne ↦ ?_
      have hpT : p ∈ T := by
        intro hvp
        obtain ⟨q, hqp⟩ := hp
        have hlen1 := congrArg List.length hqp
        have hlen2 := hvp.length_le
        simp only [List.length_append] at hlen1
        have hq : q = [] := List.eq_nil_of_length_eq_zero (by omega)
        exact hpne (by simpa [hq] using hqp)
      simp [extT, hpT]
    · refine clusterBirthTime_congr_of_strict_suffix fun p hp _ ↦ ?_
      have hpT : p ∈ T := fun hvp ↦ hvw (hvp.trans hp)
      simp [extT, hpT]
    · funext u
      have huT : u ++ w ∈ T := by
        rintro ⟨q, hq⟩
        exact (suffix_or_suffix_of_append_eq hq).elim hvw hwv
      dsimp only [ψ, extT, cmjSubtree_apply, Function.comp_apply]
      simp [huT]
  rw [cmjLaw_def, ← hcomp1, ← hcomp2]
  exact hind.comp hφ hψ

/-! ### 3. Half-Line Birth Point Measure, Ordered Birth Times, and Explosion -/

/-- Point measure on `ℝ≥0` recording all finite birth times in the Ulam–Harris tree `ω`. -/
def cmjPointMeasure (ω : List ℕ → Measure ℝ≥0) : Measure ℝ≥0 :=
  Measure.sum fun u : List ℕ ↦
    if clusterBirthTime ω u ≠ ∞ then Measure.dirac (clusterBirthTime ω u).toNNReal else 0

/-- Definitional unfolding of `cmjPointMeasure`. -/
theorem cmjPointMeasure_def (ω : List ℕ → Measure ℝ≥0) :
    cmjPointMeasure ω = Measure.sum fun u : List ℕ ↦
      if clusterBirthTime ω u ≠ ∞ then Measure.dirac (clusterBirthTime ω u).toNNReal else 0 :=
  (rfl)

@[simp, grind =] theorem cmjPointMeasure_apply (ω : List ℕ → Measure ℝ≥0) {s : Set ℝ≥0}
    (hs : MeasurableSet s) :
    cmjPointMeasure ω s = ∑' u : List ℕ,
      if clusterBirthTime ω u ≠ ∞ then s.indicator 1 (clusterBirthTime ω u).toNNReal else 0 := by
  rw [cmjPointMeasure_def, Measure.sum_apply _ hs]
  refine tsum_congr fun u ↦ ?_
  by_cases hu : clusterBirthTime ω u ≠ ∞
  · simp [hu, Measure.dirac_apply' _ hs]
  · simp [hu]

/-- Count of finite-birth-time nodes in `[0, t]` under `cmjPointMeasure ω`. -/
@[grind =] theorem cmjPointMeasure_Iic (ω : List ℕ → Measure ℝ≥0) (t : ℝ≥0) :
    cmjPointMeasure ω (Iic t) =
      ∑' u : List ℕ, if clusterBirthTime ω u ≤ (t : ℝ≥0∞) then 1 else 0 := by
  rw [cmjPointMeasure_apply ω measurableSet_Iic]
  refine tsum_congr fun u ↦ ?_
  by_cases hu : clusterBirthTime ω u ≤ (t : ℝ≥0∞)
  · have hfin : clusterBirthTime ω u ≠ ∞ := (hu.trans_lt ENNReal.coe_lt_top).ne
    have hmem : (clusterBirthTime ω u).toNNReal ∈ Iic t := by
      rw [mem_Iic, ← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfin]
      exact hu
    simp [hu, hfin, Set.indicator_of_mem hmem]
  · by_cases hfin : clusterBirthTime ω u ≠ ∞
    · have hnot : (clusterBirthTime ω u).toNNReal ∉ Iic t := by
        rw [mem_Iic, ← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfin]
        exact hu
      simp [hu, hfin, Set.indicator_of_notMem hnot]
    · simp [hu, hfin]

/-- Giry measurability of `ω ↦ cmjPointMeasure ω`. -/
@[fun_prop] theorem measurable_cmjPointMeasure :
    Measurable cmjPointMeasure := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp_rw [cmjPointMeasure_apply _ hs]
  refine Measurable.tsum fun u ↦ Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_singleton ∞).compl.preimage (measurable_clusterBirthTime u)
  · exact (measurable_const.indicator hs).comp
      (ENNReal.measurable_toNNReal.comp (measurable_clusterBirthTime u))

/-- Since the immigrant root `[]` is born at `0 ≤ t`, `1 ≤ cmjPointMeasure ω (Iic t)` for every
`t : ℝ≥0`. -/
theorem one_le_cmjPointMeasure_Iic (ω : List ℕ → Measure ℝ≥0) (t : ℝ≥0) :
    1 ≤ cmjPointMeasure ω (Iic t) := by
  rw [cmjPointMeasure_Iic]
  calc (1 : ℝ≥0∞)
      = if clusterBirthTime ω [] ≤ (t : ℝ≥0∞) then 1 else 0 := by simp
    _ ≤ ∑' u : List ℕ, if clusterBirthTime ω u ≤ (t : ℝ≥0∞) then 1 else 0 :=
      le_tsum (fun u : List ℕ ↦ if clusterBirthTime ω u ≤ (t : ℝ≥0∞) then (1 : ℝ≥0∞) else 0) []

private lemma eq_top_of_forall_nat_le_cmj {x : ℝ≥0∞} (h : ∀ n : ℕ, (n : ℝ≥0∞) ≤ x) : x = ∞ := by
  by_contra hne
  have hlt : x < ((⌊x.toNNReal⌋₊ + 1 : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal hne]
    exact_mod_cast Nat.lt_floor_add_one x.toNNReal
  exact (hlt.trans_le (h (⌊x.toNNReal⌋₊ + 1))).false

private lemma nat_add_one_le_cmjPointMeasure_Iic_of_le_root {ω : List ℕ → Measure ℝ≥0} {t : ℝ≥0}
    {n : ℕ} (hn : (n : ℝ≥0∞) ≤ ω [] (Iic t)) :
    (n + 1 : ℝ≥0∞) ≤ cmjPointMeasure ω (Iic t) := by
  let emb : ℕ ↪ List ℕ := ⟨fun i ↦ [i], fun _ _ h ↦ List.singleton_inj.mp h⟩
  let s : Finset (List ℕ) := insert [] ((Finset.range n).map emb)
  have hnotMem : [] ∉ (Finset.range n).map emb := by simp [emb]
  have hcard : s.card = n + 1 := by
    rw [Finset.card_insert_of_notMem hnotMem, Finset.card_map, Finset.card_range, add_comm]
  have hmem : ∀ u ∈ s, clusterBirthTime ω u ≤ (t : ℝ≥0∞) := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · simp
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hu'
      have hi_lt : i < n := Finset.mem_range.mp hi
      have hle : (i + 1 : ℝ≥0∞) ≤ ω [] (Iic t) :=
        (show (i + 1 : ℝ≥0∞) ≤ n by exact_mod_cast hi_lt).trans hn
      have hbt : clusterBirthTime ω (emb i) = (ω []).occurrenceTime i := by
        change clusterBirthTime ω [i] = (ω []).occurrenceTime i
        simp
      rw [hbt]
      exact (ω []).occurrenceTime_le_of_le hle
  rw [cmjPointMeasure_Iic]
  calc (n + 1 : ℝ≥0∞)
      = ∑ _u ∈ s, (1 : ℝ≥0∞) := by simp [hcard]
    _ = ∑ u ∈ s, if clusterBirthTime ω u ≤ (t : ℝ≥0∞) then (1 : ℝ≥0∞) else 0 :=
        Finset.sum_congr rfl fun u hu ↦ by simp [hmem u hu]
    _ ≤ ∑' u : List ℕ, if clusterBirthTime ω u ≤ (t : ℝ≥0∞) then (1 : ℝ≥0∞) else 0 :=
        sum_le_tsum s

/-- For every tree configuration `ω` and horizon `t : ℝ≥0`, the root cumulative count
`ω [] (Iic t)` is bounded above by `cmjPointMeasure ω (Iic t)`. -/
theorem root_Iic_le_cmjPointMeasure_Iic (ω : List ℕ → Measure ℝ≥0) (t : ℝ≥0) :
    ω [] (Iic t) ≤ cmjPointMeasure ω (Iic t) := by
  by_cases htop : ω [] (Iic t) = ∞
  · have hall : ∀ n : ℕ, (n : ℝ≥0∞) ≤ cmjPointMeasure ω (Iic t) := fun n ↦
      le_self_add.trans (nat_add_one_le_cmjPointMeasure_Iic_of_le_root (htop ▸ le_top))
    rw [eq_top_of_forall_nat_le_cmj hall]
    exact le_top
  · let n := ⌊(ω [] (Iic t)).toNNReal⌋₊
    have hn_le : (n : ℝ≥0∞) ≤ ω [] (Iic t) := by
      rw [← ENNReal.coe_toNNReal htop]
      exact_mod_cast Nat.floor_le (by positivity)
    have hlt : ω [] (Iic t) ≤ (n + 1 : ℝ≥0∞) := by
      rw [← ENNReal.coe_toNNReal htop]
      exact_mod_cast (Nat.lt_floor_add_one (ω [] (Iic t)).toNNReal).le
    exact hlt.trans (nat_add_one_le_cmjPointMeasure_Iic_of_le_root hn_le)

/-- If the root reproduction measure already assigns infinite mass to `Iic t`, then so does
`cmjPointMeasure ω`. -/
theorem cmjPointMeasure_Iic_eq_top_of_root_Iic_eq_top {ω : List ℕ → Measure ℝ≥0} {t : ℝ≥0}
    (h : ω [] (Iic t) = ∞) :
    cmjPointMeasure ω (Iic t) = ∞ :=
  top_unique (h ▸ root_Iic_le_cmjPointMeasure_Iic ω t)

/-- Pushing `cmjPointMeasure ω` forward along the inclusion `ℝ≥0 → ℝ` recovers `clusterMeasure ω`.
-/
theorem map_coe_cmjPointMeasure_eq_clusterMeasure (ω : List ℕ → Measure ℝ≥0) :
    (cmjPointMeasure ω).map (fun x : ℝ≥0 ↦ (x : ℝ)) = clusterMeasure ω := by
  ext s hs
  rw [Measure.map_apply NNReal.continuous_coe.measurable hs,
    cmjPointMeasure_apply ω (hs.preimage NNReal.continuous_coe.measurable),
    clusterMeasure_apply ω hs]
  refine tsum_congr fun u ↦ ?_
  split_ifs with hu
  · by_cases hmem : (clusterBirthTime ω u).toReal ∈ s
    · have hmem' : (clusterBirthTime ω u).toNNReal ∈ (fun x : ℝ≥0 ↦ (x : ℝ)) ⁻¹' s := hmem
      rw [Set.indicator_of_mem hmem', Set.indicator_of_mem hmem]
      rfl
    · have hmem' : (clusterBirthTime ω u).toNNReal ∉ (fun x : ℝ≥0 ↦ (x : ℝ)) ⁻¹' s := hmem
      rw [Set.indicator_of_notMem hmem', Set.indicator_of_notMem hmem]
  · rfl

/-- The `n`-th chronological birth time `cmjBirthTimeOrd ω n ∈ ℝ≥0∞` of the CMJ tree `ω`
(`0`-indexed, retaining multiplicities), defined as `(cmjPointMeasure ω).occurrenceTime n`. -/
def cmjBirthTimeOrd (ω : List ℕ → Measure ℝ≥0) (n : ℕ) : ℝ≥0∞ :=
  (cmjPointMeasure ω).occurrenceTime n

/-- Definitional unfolding of `cmjBirthTimeOrd`. -/
theorem cmjBirthTimeOrd_def (ω : List ℕ → Measure ℝ≥0) (n : ℕ) :
    cmjBirthTimeOrd ω n = (cmjPointMeasure ω).occurrenceTime n := (rfl)

@[simp, grind =] theorem cmjBirthTimeOrd_zero (ω : List ℕ → Measure ℝ≥0) :
    cmjBirthTimeOrd ω 0 = 0 := by
  rw [cmjBirthTimeOrd_def, ← nonpos_iff_eq_zero]
  simpa using (cmjPointMeasure ω).occurrenceTime_le_of_le
    (t := 0) (by simpa using one_le_cmjPointMeasure_Iic ω 0)

/-- Chronological birth times are nondecreasing in `n`. -/
theorem monotone_cmjBirthTimeOrd (ω : List ℕ → Measure ℝ≥0) :
    Monotone (cmjBirthTimeOrd ω) :=
  (cmjPointMeasure ω).monotone_occurrenceTime

/-- For each `n : ℕ`, the `n`-th chronological birth time `ω ↦ cmjBirthTimeOrd ω n` is measurable.
-/
@[fun_prop] theorem measurable_cmjBirthTimeOrd (n : ℕ) :
    Measurable fun ω : List ℕ → Measure ℝ≥0 ↦ cmjBirthTimeOrd ω n :=
  (Measure.measurable_occurrenceTime n).comp measurable_cmjPointMeasure

/-- Along `n → ∞`, `cmjBirthTimeOrd ω n` converges monotonically to `⨆ n, cmjBirthTimeOrd ω n`. -/
theorem tendsto_cmjBirthTimeOrd_atTop (ω : List ℕ → Measure ℝ≥0) :
    Tendsto (cmjBirthTimeOrd ω) atTop (𝓝 (⨆ n, cmjBirthTimeOrd ω n)) :=
  tendsto_atTop_iSup (monotone_cmjBirthTimeOrd ω)

/-- Explosion time `cmjExplosionTime ω := ⨆ n, cmjBirthTimeOrd ω n ∈ ℝ≥0∞` of the CMJ tree `ω`. -/
def cmjExplosionTime (ω : List ℕ → Measure ℝ≥0) : ℝ≥0∞ :=
  ⨆ n : ℕ, cmjBirthTimeOrd ω n

/-- Definitional unfolding of `cmjExplosionTime`. -/
theorem cmjExplosionTime_def (ω : List ℕ → Measure ℝ≥0) :
    cmjExplosionTime ω = ⨆ n : ℕ, cmjBirthTimeOrd ω n := (rfl)

/-- Measurability of `cmjExplosionTime`. -/
@[fun_prop] theorem measurable_cmjExplosionTime :
    Measurable cmjExplosionTime :=
  Measurable.iSup measurable_cmjBirthTimeOrd

/-- Along `n → ∞`, `cmjBirthTimeOrd ω n` converges to `cmjExplosionTime ω`. -/
theorem tendsto_cmjBirthTimeOrd_cmjExplosionTime (ω : List ℕ → Measure ℝ≥0) :
    Tendsto (cmjBirthTimeOrd ω) atTop (𝓝 (cmjExplosionTime ω)) :=
  tendsto_cmjBirthTimeOrd_atTop ω

/-- The explosion event `{ω | cmjExplosionTime ω < ∞}` on which infinitely many individuals are
born in finite time. -/
def cmjExplosionEvent : Set (List ℕ → Measure ℝ≥0) :=
  {ω | cmjExplosionTime ω < ∞}

/-- Definitional unfolding of `cmjExplosionEvent`. -/
theorem cmjExplosionEvent_def :
    cmjExplosionEvent = {ω | cmjExplosionTime ω < ∞} := (rfl)

@[simp, grind =] theorem mem_cmjExplosionEvent_iff (ω : List ℕ → Measure ℝ≥0) :
    ω ∈ cmjExplosionEvent ↔ cmjExplosionTime ω < ∞ := Iff.rfl

/-- Measurability of `cmjExplosionEvent`. -/
theorem measurableSet_cmjExplosionEvent :
    MeasurableSet cmjExplosionEvent :=
  measurableSet_lt measurable_cmjExplosionTime measurable_const

/-! ### 4. Deterministic Explosion Characterizations and Subtree Bounds -/

/-- `cmjPointMeasure ω (Iic t)` is finite if and only if only finitely many Ulam–Harris nodes `u`
satisfy `clusterBirthTime ω u ≤ t`. -/
theorem cmjPointMeasure_Iic_lt_top_iff_finite (ω : List ℕ → Measure ℝ≥0) (t : ℝ≥0) :
    cmjPointMeasure ω (Iic t) < ∞ ↔
      {u : List ℕ | clusterBirthTime ω u ≤ (t : ℝ≥0∞)}.Finite := by
  let A : Set (List ℕ) := {u : List ℕ | clusterBirthTime ω u ≤ (t : ℝ≥0∞)}
  constructor
  · intro hlt
    by_contra hinf
    have hinf' : A.Infinite := hinf
    have htop : cmjPointMeasure ω (Iic t) = ∞ := by
      refine eq_top_of_forall_nat_le_cmj fun n ↦ ?_
      obtain ⟨s, hsA, hcard⟩ := hinf'.exists_subset_card_eq n
      rw [cmjPointMeasure_Iic]
      calc (n : ℝ≥0∞)
          = ∑ _u ∈ s, (1 : ℝ≥0∞) := by simp [hcard]
        _ = ∑ u ∈ s, if clusterBirthTime ω u ≤ (t : ℝ≥0∞) then (1 : ℝ≥0∞) else 0 :=
            Finset.sum_congr rfl fun u hu ↦ by
              have huA : clusterBirthTime ω u ≤ (t : ℝ≥0∞) := hsA hu
              simp [huA]
        _ ≤ ∑' u : List ℕ, if clusterBirthTime ω u ≤ (t : ℝ≥0∞) then (1 : ℝ≥0∞) else 0 :=
            sum_le_tsum s
    exact hlt.ne htop
  · intro hfin
    rw [cmjPointMeasure_Iic, tsum_eq_sum (s := hfin.toFinset)]
    · exact ENNReal.sum_lt_top.mpr fun u _ ↦ by split_ifs <;> simp
    · intro u hu
      have hnot : ¬ clusterBirthTime ω u ≤ (t : ℝ≥0∞) := by
        simpa [A] using hu
      simp [hnot]

/-- `cmjPointMeasure ω (Iic t) = ∞` if and only if infinitely many Ulam–Harris nodes `u` satisfy
`clusterBirthTime ω u ≤ t`. -/
theorem cmjPointMeasure_Iic_eq_top_iff_infinite (ω : List ℕ → Measure ℝ≥0) (t : ℝ≥0) :
    cmjPointMeasure ω (Iic t) = ∞ ↔
      {u : List ℕ | clusterBirthTime ω u ≤ (t : ℝ≥0∞)}.Infinite := by
  rw [← not_lt_top_iff, cmjPointMeasure_Iic_lt_top_iff_finite]
  rfl

/-- Explosion occurs (`cmjExplosionTime ω < ∞`) if and only if `cmjPointMeasure ω (Iic t) = ∞` for
some finite horizon `t : ℝ≥0`. -/
theorem cmjExplosionTime_lt_top_iff_exists_Iic_eq_top (ω : List ℕ → Measure ℝ≥0) :
    cmjExplosionTime ω < ∞ ↔ ∃ t : ℝ≥0, cmjPointMeasure ω (Iic t) = ∞ := by
  constructor
  · intro hlt
    let t : ℝ≥0 := (cmjExplosionTime ω).toNNReal + 1
    refine ⟨t, eq_top_of_forall_nat_le_cmj fun n ↦ ?_⟩
    have hn : cmjBirthTimeOrd ω n < (t : ℝ≥0∞) := by
      refine (le_iSup (cmjBirthTimeOrd ω) n).trans_lt ?_
      rw [← cmjExplosionTime_def, ← ENNReal.coe_toNNReal hlt.ne]
      exact_mod_cast lt_add_one (cmjExplosionTime ω).toNNReal
    obtain ⟨s, hst, hs⟩ := ((cmjPointMeasure ω).occurrenceTime_lt_iff n (t : ℝ≥0∞)).mp hn
    have hle : s ≤ t := by exact_mod_cast hst.le
    exact (le_self_add.trans hs).trans (measure_mono (Iic_subset_Iic.mpr hle))
  · rintro ⟨t, ht⟩
    refine (iSup_le fun n ↦ ?_).trans_lt (ENNReal.coe_lt_top (r := t))
    exact (cmjPointMeasure ω).occurrenceTime_le_of_le (ht ▸ le_top)

/-- Explosion occurs (`cmjExplosionTime ω < ∞`) if and only if some finite horizon `t : ℝ≥0`
contains infinitely many Ulam–Harris nodes `u` with `clusterBirthTime ω u ≤ t`. -/
theorem cmjExplosionTime_lt_top_iff_exists_infinite_birthTime_le (ω : List ℕ → Measure ℝ≥0) :
    cmjExplosionTime ω < ∞ ↔
      ∃ t : ℝ≥0, {u : List ℕ | clusterBirthTime ω u ≤ (t : ℝ≥0∞)}.Infinite := by
  simp_rw [cmjExplosionTime_lt_top_iff_exists_Iic_eq_top, cmjPointMeasure_Iic_eq_top_iff_infinite]

/-- Non-explosion (`cmjExplosionTime ω = ∞`) holds if and only if `cmjPointMeasure ω (Iic t) < ∞`
for every `t : ℝ≥0`. -/
theorem cmjExplosionTime_eq_top_iff_forall_Iic_lt_top (ω : List ℕ → Measure ℝ≥0) :
    cmjExplosionTime ω = ∞ ↔ ∀ t : ℝ≥0, cmjPointMeasure ω (Iic t) < ∞ := by
  rw [← not_lt_top_iff, cmjExplosionTime_lt_top_iff_exists_Iic_eq_top]
  push Not
  simp [lt_top_iff_ne_top]

/-- Non-explosion (`cmjExplosionTime ω = ∞`) holds if and only if every finite horizon `t : ℝ≥0`
contains only finitely many nodes `u` with `clusterBirthTime ω u ≤ t`. -/
theorem cmjExplosionTime_eq_top_iff_forall_finite_birthTime_le (ω : List ℕ → Measure ℝ≥0) :
    cmjExplosionTime ω = ∞ ↔
      ∀ t : ℝ≥0, {u : List ℕ | clusterBirthTime ω u ≤ (t : ℝ≥0∞)}.Finite := by
  simp_rw [cmjExplosionTime_eq_top_iff_forall_Iic_lt_top, cmjPointMeasure_Iic_lt_top_iff_finite]

/-- Whenever `clusterBirthTime ω v ≤ t₁`, every birth in the subtree `cmjSubtree v ω` within
relative horizon `t₂` occurs in the full tree `ω` by time `t₁ + t₂`. -/
theorem cmjPointMeasure_cmjSubtree_Iic_le (ω : List ℕ → Measure ℝ≥0) (v : List ℕ) {t₁ : ℝ≥0}
    (hv : clusterBirthTime ω v ≤ (t₁ : ℝ≥0∞)) (t₂ : ℝ≥0) :
    cmjPointMeasure (cmjSubtree v ω) (Iic t₂) ≤ cmjPointMeasure ω (Iic (t₁ + t₂)) := by
  rw [cmjPointMeasure_Iic, cmjPointMeasure_Iic]
  have hinj : Function.Injective (fun u : List ℕ ↦ u ++ v) :=
    fun _ _ h ↦ List.append_inj_left' h rfl
  refine (tsum_le_tsum fun u ↦ ?_).trans
    (tsum_comp_le_tsum_of_injective hinj
      (fun w : List ℕ ↦ if clusterBirthTime ω w ≤ ((t₁ + t₂ : ℝ≥0) : ℝ≥0∞) then (1 : ℝ≥0∞) else 0))
  by_cases hu : clusterBirthTime (cmjSubtree v ω) u ≤ (t₂ : ℝ≥0∞)
  · have hsum : clusterBirthTime ω (u ++ v) ≤ (t₁ : ℝ≥0∞) + (t₂ : ℝ≥0∞) := by
      rw [clusterBirthTime_append]
      exact add_le_add hv hu
    simp [hu, hsum]
  · simp [hu]

/-- For every Ulam–Harris node `v` and index `n : ℕ`, the `n`-th chronological birth time of `ω` is
at most `clusterBirthTime ω v` plus the `n`-th chronological birth time of `cmjSubtree v ω`. -/
theorem cmjBirthTimeOrd_le_add_cmjSubtree (ω : List ℕ → Measure ℝ≥0) (v : List ℕ) (n : ℕ) :
    cmjBirthTimeOrd ω n ≤ clusterBirthTime ω v + cmjBirthTimeOrd (cmjSubtree v ω) n := by
  by_cases htop : clusterBirthTime ω v + cmjBirthTimeOrd (cmjSubtree v ω) n = ∞
  · rw [htop]; exact le_top
  · obtain ⟨hv, hsub⟩ : clusterBirthTime ω v ≠ ∞ ∧ cmjBirthTimeOrd (cmjSubtree v ω) n ≠ ∞ := by
      simpa [ENNReal.add_eq_top] using htop
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    let tv : ℝ≥0 := (clusterBirthTime ω v).toNNReal
    let ts : ℝ≥0 := (cmjBirthTimeOrd (cmjSubtree v ω) n).toNNReal + ε
    have hlt : cmjBirthTimeOrd (cmjSubtree v ω) n < (ts : ℝ≥0∞) := by
      rw [← ENNReal.coe_toNNReal hsub]
      exact_mod_cast lt_add_of_pos_right _ hε
    obtain ⟨r, hrt, hr⟩ :=
      ((cmjPointMeasure (cmjSubtree v ω)).occurrenceTime_lt_iff n (ts : ℝ≥0∞)).mp hlt
    have hr_le : r ≤ ts := by exact_mod_cast hrt.le
    have hmass : (n + 1 : ℝ≥0∞) ≤ cmjPointMeasure ω (Iic (tv + ts)) :=
      (hr.trans (measure_mono (Iic_subset_Iic.mpr hr_le))).trans
        (cmjPointMeasure_cmjSubtree_Iic_le ω v (by simp [tv, ENNReal.coe_toNNReal hv]) ts)
    calc cmjBirthTimeOrd ω n
        ≤ ((tv + ts : ℝ≥0) : ℝ≥0∞) := (cmjPointMeasure ω).occurrenceTime_le_of_le hmass
      _ = clusterBirthTime ω v + cmjBirthTimeOrd (cmjSubtree v ω) n + (ε : ℝ≥0∞) := by
        simp [tv, ts, ENNReal.coe_add, ENNReal.coe_toNNReal hv, ENNReal.coe_toNNReal hsub,
          add_assoc]

/-- Subtree explosion time bound: for every node `v : List ℕ`,
`cmjExplosionTime ω ≤ clusterBirthTime ω v + cmjExplosionTime (cmjSubtree v ω)`. -/
theorem cmjExplosionTime_le_add_cmjSubtree (ω : List ℕ → Measure ℝ≥0) (v : List ℕ) :
    cmjExplosionTime ω ≤ clusterBirthTime ω v + cmjExplosionTime (cmjSubtree v ω) :=
  iSup_le fun n ↦ (cmjBirthTimeOrd_le_add_cmjSubtree ω v n).trans
    (add_le_add le_rfl (le_iSup (cmjBirthTimeOrd (cmjSubtree v ω)) n))

/-- If a node `v` is born in finite time and its subtree `cmjSubtree v ω` explodes, then the full
tree `ω` explodes. -/
theorem mem_cmjExplosionEvent_of_cmjSubtree {ω : List ℕ → Measure ℝ≥0} {v : List ℕ}
    (hv : clusterBirthTime ω v < ∞) (hsub : cmjSubtree v ω ∈ cmjExplosionEvent) :
    ω ∈ cmjExplosionEvent := by
  rw [mem_cmjExplosionEvent_iff] at hsub ⊢
  exact (cmjExplosionTime_le_add_cmjSubtree ω v).trans_lt (ENNReal.add_lt_top.mpr ⟨hv, hsub⟩)

private lemma tsum_list_eq_nil_add_cmj (f : List ℕ → ℝ≥0∞) :
    (∑' w : List ℕ, f w) = f [] + ∑' i : ℕ, ∑' u : List ℕ, f (u ++ [i]) := by
  have h1 := (CompleteLattice.summable.tsum_add_tsum_compl (s := ({[]} : Set (List ℕ)))
    (f := f) CompleteLattice.summable).symm
  rw [h1]
  congr 1
  · rw [tsum_singleton]
  · let e : (ℕ × List ℕ) ≃ ↑(({[]} : Set (List ℕ))ᶜ) :=
      { toFun := fun ⟨i, u⟩ ↦ ⟨u ++ [i], by simp⟩
        invFun := fun ⟨w, hw⟩ ↦ match h : w.reverse with
          | [] => absurd (List.reverse_eq_nil_iff.mp h) (by simpa using hw)
          | i :: v => (i, v.reverse)
        left_inv := fun ⟨i, u⟩ ↦ by
          dsimp only; split
          · rename_i heq; simp at heq
          · rename_i j v heq
            simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
              List.singleton_append, List.cons.injEq] at heq
            rcases heq with ⟨rfl, hv⟩
            simp [← hv]
        right_inv := fun ⟨w, hw⟩ ↦ by
          apply Subtype.ext; dsimp only; split
          · rename_i heq; exact absurd (List.reverse_eq_nil_iff.mp heq) (by simpa using hw)
          · rename_i i v heq
            have hr := congrArg List.reverse heq
            simpa using hr.symm }
    rw [← e.tsum_eq]
    simpa [e] using tsum_prod (f := fun (i : ℕ) (u : List ℕ) ↦ f (u ++ [i]))

/-- One-step branching characterization of explosion: `cmjExplosionTime ω < ∞` if and only if
either the root reproduction measure `ω []` explodes on some finite interval `Iic t` or some child
`i : ℕ` born in finite time has an exploding subtree `clusterSubtree i ω`. -/
theorem cmjExplosionTime_lt_top_iff_root_or_clusterSubtree (ω : List ℕ → Measure ℝ≥0) :
    cmjExplosionTime ω < ∞ ↔
      (∃ t : ℝ≥0, ω [] (Iic t) = ∞) ∨
        ∃ i : ℕ, (ω []).occurrenceTime i < ∞ ∧ cmjExplosionTime (clusterSubtree i ω) < ∞ := by
  constructor
  · intro hexp
    by_cases hroot : ∃ t : ℝ≥0, ω [] (Iic t) = ∞
    · exact Or.inl hroot
    · right
      push Not at hroot
      obtain ⟨t, ht⟩ := (cmjExplosionTime_lt_top_iff_exists_Iic_eq_top ω).mp hexp
      rw [cmjPointMeasure_Iic, tsum_list_eq_nil_add_cmj] at ht
      let K := ⌊(ω [] (Iic t)).toNNReal⌋₊
      let g : ℕ → ℝ≥0∞ := fun i ↦
        ∑' u : List ℕ, if clusterBirthTime ω (u ++ [i]) ≤ (t : ℝ≥0∞) then 1 else 0
      have hg_zero : ∀ i ∉ Finset.range K, g i = 0 := by
        intro i hi
        have hge : K ≤ i := le_of_not_gt (mt Finset.mem_range.mpr hi)
        have hnot_le : ¬ (ω []).occurrenceTime i ≤ (t : ℝ≥0∞) := by
          rw [(ω []).occurrenceTime_le_iff_of_measure_Iic_ne_top i t
            ⟨t + 1, lt_add_one t, hroot (t + 1)⟩]
          rw [← ENNReal.coe_toNNReal (hroot t)]
          have hlt : (ω [] (Iic t)).toNNReal < (i + 1 : ℝ≥0) :=
            (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast Nat.add_le_add_right hge 1)
          exact not_le_of_gt (by exact_mod_cast hlt)
        rw [tsum_eq_zero_iff]
        intro u
        have hle_i : (ω []).occurrenceTime i ≤ clusterBirthTime ω (u ++ [i]) := by
          rw [clusterBirthTime_append_singleton]
          exact le_self_add
        have hnot_u : ¬ clusterBirthTime ω (u ++ [i]) ≤ (t : ℝ≥0∞) :=
          fun hu ↦ hnot_le (hle_i.trans hu)
        simp [hnot_u]
      have htsum : ∑' i : ℕ, g i = ∑ i ∈ Finset.range K, g i := tsum_eq_sum hg_zero
      have hsum_top : ∑ i ∈ Finset.range K, g i = ∞ := by
        rw [← htsum]
        have h1 : (if clusterBirthTime ω [] ≤ (t : ℝ≥0∞) then (1 : ℝ≥0∞) else 0) + ∑' i, g i = ∞ :=
          ht
        simpa [ENNReal.add_eq_top] using h1
      obtain ⟨i, _, hi_top⟩ := ENNReal.sum_eq_top.mp hsum_top
      have hi_fin : (ω []).occurrenceTime i < ∞ := by
        by_contra hinf
        have htop_i : (ω []).occurrenceTime i = ∞ := top_unique (not_lt.mp hinf)
        have hzero : g i = 0 := by
          rw [tsum_eq_zero_iff]
          intro u
          simp [clusterBirthTime_append_singleton, htop_i]
        exact ENNReal.zero_ne_top (hzero ▸ hi_top)
      refine ⟨i, hi_fin, (cmjExplosionTime_lt_top_iff_exists_Iic_eq_top _).mpr ⟨t, ?_⟩⟩
      refine top_unique (hi_top ▸ ?_)
      rw [cmjPointMeasure_Iic]
      refine tsum_le_tsum fun u ↦ ?_
      by_cases hu : clusterBirthTime ω (u ++ [i]) ≤ (t : ℝ≥0∞)
      · have hle_u : clusterBirthTime (clusterSubtree i ω) u ≤ clusterBirthTime ω (u ++ [i]) := by
          rw [clusterBirthTime_append_singleton]
          exact le_add_self
        have hu' : clusterBirthTime (clusterSubtree i ω) u ≤ (t : ℝ≥0∞) := hle_u.trans hu
        simp [hu, hu']
      · simp [hu]
  · rintro (⟨t, ht⟩ | ⟨i, hi, hsub⟩)
    · exact (cmjExplosionTime_lt_top_iff_exists_Iic_eq_top ω).mpr
        ⟨t, cmjPointMeasure_Iic_eq_top_of_root_Iic_eq_top ht⟩
    · have hv : clusterBirthTime ω [i] < ∞ := by simpa using hi
      have hsub' : cmjSubtree [i] ω ∈ cmjExplosionEvent := by
        rwa [cmjSubtree_singleton, mem_cmjExplosionEvent_iff]
      exact (mem_cmjExplosionEvent_iff ω).mp (mem_cmjExplosionEvent_of_cmjSubtree hv hsub')

/-! ### 5. Explosive and Non-Explosive CMJ Laws and standard Lean axioms Benchmarks -/

/-- A reproduction point-process law `Pξ` generates an explosive Crump–Mode–Jagers process when
`cmjLaw Pξ` assigns measure `1` to `cmjExplosionEvent`. -/
def IsExplosiveCMJ (Pξ : Measure (Measure ℝ≥0)) : Prop :=
  cmjLaw Pξ cmjExplosionEvent = 1

/-- Definitional unfolding of `IsExplosiveCMJ`. -/
theorem isExplosiveCMJ_def (Pξ : Measure (Measure ℝ≥0)) :
    IsExplosiveCMJ Pξ = (cmjLaw Pξ cmjExplosionEvent = 1) := (rfl)

/-- A reproduction point-process law `Pξ` generates a non-explosive Crump–Mode–Jagers process when
`cmjLaw Pξ` assigns measure `0` to `cmjExplosionEvent`. -/
def IsNonExplosiveCMJ (Pξ : Measure (Measure ℝ≥0)) : Prop :=
  cmjLaw Pξ cmjExplosionEvent = 0

/-- Definitional unfolding of `IsNonExplosiveCMJ`. -/
theorem isNonExplosiveCMJ_def (Pξ : Measure (Measure ℝ≥0)) :
    IsNonExplosiveCMJ Pξ = (cmjLaw Pξ cmjExplosionEvent = 0) := (rfl)

@[simp, grind =] theorem isExplosiveCMJ_iff (Pξ : Measure (Measure ℝ≥0)) :
    IsExplosiveCMJ Pξ ↔ cmjLaw Pξ cmjExplosionEvent = 1 := Iff.rfl

@[simp, grind =] theorem isNonExplosiveCMJ_iff (Pξ : Measure (Measure ℝ≥0)) :
    IsNonExplosiveCMJ Pξ ↔ cmjLaw Pξ cmjExplosionEvent = 0 := Iff.rfl

/-- For a probability reproduction law `Pξ`, `IsExplosiveCMJ Pξ` holds if and only if
`cmjExplosionTime ω < ∞` almost surely under `cmjLaw Pξ`. -/
theorem isExplosiveCMJ_iff_ae (Pξ : Measure (Measure ℝ≥0)) [IsProbabilityMeasure Pξ] :
    IsExplosiveCMJ Pξ ↔ ∀ᵐ ω ∂cmjLaw Pξ, cmjExplosionTime ω < ∞ := by
  rw [isExplosiveCMJ_iff, ← prob_compl_eq_zero_iff measurableSet_cmjExplosionEvent, ae_iff]
  rfl

/-- `IsNonExplosiveCMJ Pξ` holds if and only if `cmjExplosionTime ω = ∞` almost surely under
`cmjLaw Pξ`. -/
theorem isNonExplosiveCMJ_iff_ae (Pξ : Measure (Measure ℝ≥0)) :
    IsNonExplosiveCMJ Pξ ↔ ∀ᵐ ω ∂cmjLaw Pξ, cmjExplosionTime ω = ∞ := by
  rw [isNonExplosiveCMJ_iff, ae_iff]
  have heq : {ω : List ℕ → Measure ℝ≥0 | ¬ cmjExplosionTime ω = ∞} = cmjExplosionEvent := by
    ext ω
    simp [lt_top_iff_ne_top]
  rw [heq]

/-- A non-explosive CMJ law is not explosive. -/
theorem not_isExplosiveCMJ_of_isNonExplosiveCMJ {Pξ : Measure (Measure ℝ≥0)}
    (h : IsNonExplosiveCMJ Pξ) : ¬ IsExplosiveCMJ Pξ := by
  rw [isNonExplosiveCMJ_iff] at h
  rw [isExplosiveCMJ_iff, h]
  exact zero_ne_one

private lemma ae_clusterBirthTime_cmjLaw_dirac (ν₀ : Measure ℝ≥0) :
    ∀ᵐ ω ∂cmjLaw (Measure.dirac ν₀),
      ∀ w : List ℕ, clusterBirthTime ω w = clusterBirthTime (fun _ ↦ ν₀) w := by
  have hall : ∀ᵐ ω ∂cmjLaw (Measure.dirac ν₀),
      ∀ (u : List ℕ) (i : ℕ), (ω u).occurrenceTime i = ν₀.occurrenceTime i := by
    rw [ae_all_iff]
    intro u
    rw [ae_all_iff]
    intro i
    have hmap : (cmjLaw (Measure.dirac ν₀)).map (fun ω ↦ ω u) = Measure.dirac ν₀ := by
      rw [cmjLaw_def, Measure.infinitePi_map_eval]
    rw [ae_iff]
    have hset : {ω : List ℕ → Measure ℝ≥0 | ¬ (ω u).occurrenceTime i = ν₀.occurrenceTime i} =
        (fun ω ↦ ω u) ⁻¹' {μ : Measure ℝ≥0 | μ.occurrenceTime i ≠ ν₀.occurrenceTime i} := rfl
    have hm_sub : MeasurableSet {μ : Measure ℝ≥0 | μ.occurrenceTime i ≠ ν₀.occurrenceTime i} :=
      (measurableSet_singleton (ν₀.occurrenceTime i)).compl.preimage
        (Measure.measurable_occurrenceTime i)
    rw [hset, ← Measure.map_apply (measurable_pi_apply u) hm_sub, hmap,
      Measure.dirac_apply' _ hm_sub]
    simp
  filter_upwards [hall] with ω hω w
  induction w with
  | nil => simp
  | cons i u ih => simp [ih, hω u i]

/-- The sterile reproduction law `Measure.dirac 0` (zero offspring almost surely) generates a
non-explosive CMJ process. -/
theorem isNonExplosiveCMJ_dirac_zero : IsNonExplosiveCMJ (Measure.dirac 0) := by
  rw [isNonExplosiveCMJ_iff_ae]
  filter_upwards [ae_clusterBirthTime_cmjLaw_dirac 0] with ω hω
  rw [cmjExplosionTime_eq_top_iff_forall_finite_birthTime_le]
  intro t
  refine (Set.finite_singleton ([] : List ℕ)).subset fun w hw ↦ ?_
  rw [mem_ofPred_eq, hω w] at hw
  cases w with
  | nil => rfl
  | cons i u =>
    simp only [clusterBirthTime_cons, Measure.occurrenceTime_zero_measure, add_top,
      top_le_iff] at hw
    exact absurd hw ENNReal.coe_ne_top

/-- The instantaneous binary-fission reproduction law `Measure.dirac ((2 : ℕ) • Measure.dirac 0)`
generates an explosive CMJ process (infinitely many births already at time `0`). -/
theorem isExplosiveCMJ_dirac_two_smul_dirac_zero :
    IsExplosiveCMJ (Measure.dirac ((2 : ℕ) • Measure.dirac 0)) := by
  let ν₀ : Measure ℝ≥0 := (2 : ℕ) • Measure.dirac 0
  rw [isExplosiveCMJ_iff_ae]
  filter_upwards [ae_clusterBirthTime_cmjLaw_dirac ν₀] with ω hω
  rw [cmjExplosionTime_lt_top_iff_exists_infinite_birthTime_le]
  refine ⟨0, ?_⟩
  have hrep : ∀ n : ℕ, clusterBirthTime (fun _ ↦ ν₀) (List.replicate n 0) = 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      simp [List.replicate_succ, ih, ν₀, Measure.occurrenceTime_nsmul_dirac]
  have hinj : Function.Injective (fun n : ℕ ↦ List.replicate n 0) := by
    intro m n h
    simpa using congrArg List.length h
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨n, rfl⟩
  simp [hω, hrep n]

end PaperLib.ProbabilityTheory
