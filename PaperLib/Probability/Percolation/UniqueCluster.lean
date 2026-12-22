module

public import PaperLib.Combinatorics.Grid.IntLattice
public import PaperLib.Probability.Percolation.GraphPercolation
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Probability.ConditionalProbability

import PaperLib.Probability.Percolation.PhaseDichotomy
import PaperLib.Probability.Percolation.PlanarPeierls
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Order.PiLex

/-!
# Translation Ergodicity and Burton–Keane Uniqueness of the Infinite Open Cluster

Lattice translation ergodicity for homogeneous Bernoulli bond percolation on $\mathbb{Z}^d$
(`SimpleGraph.intLatticeGraph d`), the Burton–Keane uniqueness theorem for the infinite open
cluster in every dimension $d \ge 2$, the deterministic $\ell_1$-nearest point in the unique
infinite cluster, and the conditioned measure given that the origin lies in the infinite cluster.
-/

@[expose] public section

namespace SimpleGraph

open Combinatorics.Grid MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory symmDiff

/-! ### Bond configuration carrier and lattice translation ergodicity -/

section LatticeShiftAndErgodicity

/-- Canonical bond configuration space `G.edgeSet → Bool` on a simple graph $G$. -/
abbrev BondConfig {V : Type*} (G : SimpleGraph V) : Type _ := G.edgeSet → Bool

/-- Lattice translation bijection on `(intLatticeGraph d).edgeSet` induced by $y \mapsto y + x$. -/
def intLatticeTranslateEdge (d : ℕ) (x : Fin d → ℤ) :
    (intLatticeGraph d).edgeSet ≃ (intLatticeGraph d).edgeSet :=
  (intLatticeTranslateIso x).mapEdgeSet

/-- Definitional unfolding of `intLatticeTranslateEdge`. -/
theorem intLatticeTranslateEdge_def (d : ℕ) (x : Fin d → ℤ) :
    intLatticeTranslateEdge d x = (intLatticeTranslateIso x).mapEdgeSet := rfl

/-- Evaluating `intLatticeTranslateEdge` on an edge `{u, v}` yields `{u + x, v + x}`. -/
@[simp, grind =]
theorem intLatticeTranslateEdge_val (d : ℕ) (x : Fin d → ℤ) (e : (intLatticeGraph d).edgeSet) :
    (intLatticeTranslateEdge d x e : Sym2 (Fin d → ℤ)) = Sym2.map (· + x) e.val := rfl

/-- Translating edges by $0$ is the identity bijection. -/
@[simp, grind =]
theorem intLatticeTranslateEdge_zero (d : ℕ) (e : (intLatticeGraph d).edgeSet) :
    intLatticeTranslateEdge d 0 e = e := Subtype.ext <| by simp [intLatticeTranslateEdge_val]

/-- Translating edges by $x + y$ composes translations by $x$ and $y$. -/
@[simp, grind =]
theorem intLatticeTranslateEdge_add (d : ℕ) (x y : Fin d → ℤ) (e : (intLatticeGraph d).edgeSet) :
    intLatticeTranslateEdge d (x + y) e =
      intLatticeTranslateEdge d y (intLatticeTranslateEdge d x e) :=
  Subtype.ext <| by
    simp only [intLatticeTranslateEdge_val, Sym2.map_map]
    exact Sym2.map_congr rfl fun v _ ↦ by simp [add_assoc]

/-- Inverse of `intLatticeTranslateEdge d x` is translation by $-x$. -/
@[simp, grind =]
theorem intLatticeTranslateEdge_symm (d : ℕ) (x : Fin d → ℤ) (e : (intLatticeGraph d).edgeSet) :
    (intLatticeTranslateEdge d x).symm e = intLatticeTranslateEdge d (-x) e :=
  Subtype.ext <| Sym2.map_congr rfl fun v _ ↦ sub_eq_add_neg v x

/-- Lattice translation shift action on bond configurations of `intLatticeGraph d`, sending
$\omega$ to $e \mapsto \omega(e + x)$. -/
def intLatticeBondShift (d : ℕ) (x : Fin d → ℤ) (ω : (intLatticeGraph d).BondConfig) :
    (intLatticeGraph d).BondConfig := fun e ↦ ω (intLatticeTranslateEdge d x e)

/-- Definitional unfolding of `intLatticeBondShift`. -/
theorem intLatticeBondShift_def (d : ℕ) (x : Fin d → ℤ) (ω : (intLatticeGraph d).BondConfig) :
    intLatticeBondShift d x ω = fun e ↦ ω (intLatticeTranslateEdge d x e) := rfl

/-- Pointwise edge evaluation of `intLatticeBondShift`. -/
@[simp, grind =]
theorem intLatticeBondShift_apply (d : ℕ) (x : Fin d → ℤ) (ω : (intLatticeGraph d).BondConfig)
    (e : (intLatticeGraph d).edgeSet) :
    intLatticeBondShift d x ω e = ω (intLatticeTranslateEdge d x e) := rfl

/-- Shifting bond configurations by $0$ is the identity map. -/
@[simp, grind =]
theorem intLatticeBondShift_zero (d : ℕ) (ω : (intLatticeGraph d).BondConfig) :
    intLatticeBondShift d 0 ω = ω := by ext e; simp

/-- Shifting bond configurations is additive in the shift vector. -/
@[simp, grind =]
theorem intLatticeBondShift_add (d : ℕ) (x y : Fin d → ℤ) (ω : (intLatticeGraph d).BondConfig) :
    intLatticeBondShift d (x + y) ω = intLatticeBondShift d x (intLatticeBondShift d y ω) := by
  ext e; simp

/-- Iterating `intLatticeBondShift d x` $n$ times shifts by $n \cdot x$. -/
theorem intLatticeBondShift_iterate (d : ℕ) (x : Fin d → ℤ) (n : ℕ)
    (ω : (intLatticeGraph d).BondConfig) :
    (intLatticeBondShift d x)^[n] ω = intLatticeBondShift d (n • x) ω := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, ← intLatticeBondShift_add, succ_nsmul']

/-- Lattice translation shift `intLatticeBondShift d x` is measurable. -/
theorem intLatticeBondShift_measurable (d : ℕ) (x : Fin d → ℤ) :
    Measurable (intLatticeBondShift d x) :=
  Measurable.of_eval fun e ↦ measurable_pi_apply (intLatticeTranslateEdge d x e)

/-- Lattice translation shift preserves `(intLatticeGraph d).bondMeasure p`. -/
theorem measurePreserving_intLatticeBondShift (d : ℕ) (x : Fin d → ℤ) (p : unitInterval) :
    MeasurePreserving (intLatticeBondShift d x)
      ((intLatticeGraph d).bondMeasure p) ((intLatticeGraph d).bondMeasure p) :=
  ⟨intLatticeBondShift_measurable d x,
    bondMeasure_def .. ▸ map_precomp_bernoulliHomMeasure (intLatticeTranslateEdge d x).injective p⟩

private def finiteCylinderRing (ι : Type*) : Set (Set (ι → Bool)) :=
  {A | ∃ (F : Finset ι) (B : Set (↥(F : Set ι) → Bool)), A = (F : Set ι).domRestrict ⁻¹' B}

private lemma isSetRing_finiteCylinderRing (ι : Type*) : IsSetRing (finiteCylinderRing ι) := by
  classical
  refine ⟨⟨∅, ∅, by ext; simp⟩, ?_, ?_⟩ <;> rintro _ _ ⟨F₁, B₁, rfl⟩ ⟨F₂, B₂, rfl⟩
  · exact ⟨F₁ ∪ F₂, {η |
      (fun e : ↥(F₁ : Set ι) ↦ η ⟨e.val, Finset.mem_union_left F₂ e.property⟩) ∈ B₁ ∨
      (fun e : ↥(F₂ : Set ι) ↦ η ⟨e.val, Finset.mem_union_right F₁ e.property⟩) ∈ B₂}, rfl⟩
  · exact ⟨F₁ ∪ F₂, {η |
      (fun e : ↥(F₁ : Set ι) ↦ η ⟨e.val, Finset.mem_union_left F₂ e.property⟩) ∈ B₁ ∧
      (fun e : ↥(F₂ : Set ι) ↦ η ⟨e.val, Finset.mem_union_right F₁ e.property⟩) ∉ B₂}, rfl⟩

private lemma measurableSpace_pi_eq_generateFrom_finiteCylinderRing (ι : Type*) :
    (MeasurableSpace.pi : MeasurableSpace (ι → Bool)) =
      MeasurableSpace.generateFrom (finiteCylinderRing ι) :=
  le_antisymm (iSup_le fun i _ ⟨B, _, hB⟩ ↦ hB ▸
      MeasurableSpace.measurableSet_generateFrom ⟨{i}, {η | η ⟨i, by simp⟩ ∈ B}, rfl⟩)
    (MeasurableSpace.generateFrom_le fun _ ⟨F, B, h⟩ ↦ h ▸
      (Measurable.of_eval fun e : ↥(F : Set ι) ↦ measurable_pi_apply e.val)
        (Set.to_countable B).measurableSet)

private lemma exists_disjoint_translateEdge_finset {d : ℕ} {x : Fin d → ℤ} (hx : x ≠ 0)
    (F : Finset (intLatticeGraph d).edgeSet) :
    ∃ n : ℕ, Disjoint (F : Set (intLatticeGraph d).edgeSet)
      ((intLatticeTranslateEdge d (n • x)) '' (F : Set (intLatticeGraph d).edgeSet)) := by
  obtain ⟨i, hi⟩ : ∃ i : Fin d, x i ≠ 0 := by by_contra! h; exact hx (funext h)
  let M : ℕ := F.sup fun e ↦ e.val.toFinset.sup fun u ↦ (u i).natAbs
  have hle : ∀ f ∈ F, ∀ u ∈ f.val, |u i| ≤ (M : ℤ) := fun f hf u hu ↦ by
    have h1 : (u i).natAbs ≤ M :=
      (Finset.le_sup (f := fun v : Fin d → ℤ ↦ (v i).natAbs) (Sym2.mem_toFinset.mpr hu)).trans
        (Finset.le_sup (f := fun g : (intLatticeGraph d).edgeSet ↦
          g.val.toFinset.sup fun v ↦ (v i).natAbs) hf)
    simpa [Int.natCast_natAbs] using (Int.ofNat_le.mpr h1)
  refine ⟨2 * M + 1, Set.disjoint_left.mpr fun e heF ⟨e', he'F, hEq⟩ ↦ ?_⟩
  obtain ⟨u, hu⟩ : ∃ u, u ∈ e'.val := Sym2.ind (fun a _ ↦ ⟨a, Sym2.mem_mk_left a _⟩) e'.val
  have huM := abs_le.mp (hle e' he'F u hu)
  have hshM := abs_le.mp <| by
    simpa [Pi.add_apply, nsmul_eq_mul] using
      hle e heF (u + (2 * M + 1) • x) (hEq ▸ Sym2.mem_map.mpr ⟨u, hu, rfl⟩)
  rcases lt_or_gt_of_ne hi with h | h <;> nlinarith

private lemma bondMeasure_inter_shift_eq_mul_of_mem_finiteCylinderRing {d : ℕ} {x : Fin d → ℤ}
    (hx : x ≠ 0) (p : unitInterval) {C : Set (intLatticeGraph d).BondConfig}
    (hC : C ∈ finiteCylinderRing (intLatticeGraph d).edgeSet) :
    ∃ n : ℕ, (intLatticeGraph d).bondMeasure p (C ∩ ((intLatticeBondShift d x)^[n]) ⁻¹' C) =
      (intLatticeGraph d).bondMeasure p C * (intLatticeGraph d).bondMeasure p C := by
  obtain ⟨F, B, rfl⟩ := hC; obtain ⟨n, hdisj⟩ := exists_disjoint_translateEdge_finset hx F
  let S : Set (intLatticeGraph d).edgeSet := F
  let T : Set (intLatticeGraph d).edgeSet := intLatticeTranslateEdge d (n • x) '' S
  let g : (T → Bool) → (S → Bool) :=
    fun η e ↦ η ⟨intLatticeTranslateEdge d (n • x) e.val, ⟨e.val, e.property, rfl⟩⟩
  have hpre : ((intLatticeBondShift d x)^[n]) ⁻¹' (S.domRestrict ⁻¹' B) =
      T.domRestrict ⁻¹' (g ⁻¹' B) := by ext ω; simp [intLatticeBondShift_iterate]; rfl
  have _ : Finite T := ((Finset.finite_toSet F).image _).to_subtype
  refine ⟨n, ?_⟩
  rw [hpre, bondMeasure_def, bernoulliHomMeasure_def,
    (indepFun_domRestrict_bernoulliProdMeasure (fun _ ↦ p) hdisj).measure_inter_preimage_eq_mul
      B (g ⁻¹' B) (Set.to_countable B).measurableSet (Set.to_countable _).measurableSet]
  congr 1; rw [← bernoulliHomMeasure_def, ← bondMeasure_def, ← hpre]
  exact ((measurePreserving_intLatticeBondShift d x p).iterate n).measure_preimage
    ((Measurable.of_eval fun e : S ↦ measurable_pi_apply e.val)
      (Set.to_countable B).measurableSet).nullMeasurableSet

/-- **Ergodicity of nonzero lattice shifts** on `(intLatticeGraph d).BondConfig`. -/
theorem ergodic_intLatticeBondShift {d : ℕ} {x : Fin d → ℤ} (hx : x ≠ 0) (p : unitInterval) :
    Ergodic (intLatticeBondShift d x) ((intLatticeGraph d).bondMeasure p) := by
  let μ := (intLatticeGraph d).bondMeasure p; let T := intLatticeBondShift d x
  have hmp : MeasurePreserving T μ μ := measurePreserving_intLatticeBondShift d x p
  refine Ergodic.of_preimage_eq hmp fun A hA hinv ↦ ?_
  have hdiff : ∀ X Y : Set (intLatticeGraph d).BondConfig, |μ.real X - μ.real Y| ≤ μ.real (X ∆ Y) :=
    fun X Y ↦ abs_sub_le_iff.mpr
      ⟨by linarith [measureReal_mono (μ := μ) (show X ⊆ Y ∪ (X ∆ Y) from fun ω h ↦ by
            by_cases hY : ω ∈ Y <;> simp_all), measureReal_union_le (μ := μ) Y (X ∆ Y)],
       by linarith [measureReal_mono (μ := μ) (show Y ⊆ X ∪ (X ∆ Y) from fun ω h ↦ by
            by_cases hX : ω ∈ X <;> simp_all), measureReal_union_le (μ := μ) X (X ∆ Y)]⟩
  have hprob_eq : μ.real A = μ.real A * μ.real A := by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨C, hC_ring, hC_dist⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := μ)
      (isSetRing_finiteCylinderRing (intLatticeGraph d).edgeSet)
      ⟨{Set.univ}, Set.countable_singleton _,
        Set.singleton_subset_iff.mpr ⟨∅, Set.univ, by ext; simp⟩, by simp⟩
      (measurableSpace_pi_eq_generateFrom_finiteCylinderRing _) hA
      (ENNReal.ofReal_pos.mpr (by linarith : 0 < ε / 4))
    obtain ⟨n, hmix⟩ := bondMeasure_inter_shift_eq_mul_of_mem_finiteCylinderRing hx p hC_ring
    have hinv_n : (T^[n]) ⁻¹' A = A := by
      clear hmix; induction n with
      | zero => rfl | succ _ ih => rw [Function.iterate_succ, Set.preimage_comp, ih, hinv]
    have hmC : MeasurableSet C := (measurableSpace_pi_eq_generateFrom_finiteCylinderRing _).symm ▸
      MeasurableSpace.measurableSet_generateFrom hC_ring
    have hsym_n : μ (((T^[n]) ⁻¹' C) ∆ A) = μ (C ∆ A) := by
      rw [show ((T^[n]) ⁻¹' C) ∆ A = (T^[n]) ⁻¹' (C ∆ A) by
        ext ω; simp only [Set.mem_symmDiff, Set.mem_preimage]
        have : (T^[n]) ω ∈ A ↔ ω ∈ A := by change ω ∈ (T^[n]) ⁻¹' A ↔ ω ∈ A; rw [hinv_n]
        tauto]
      exact (hmp.iterate n).measure_preimage (hmC.symmDiff hA).nullMeasurableSet
    have hC_real : μ.real (C ∆ A) < ε / 4 :=
      (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hC_dist).trans_eq
        (ENNReal.toReal_ofReal (by linarith))
    have hinter_abs : |μ.real A - μ.real C * μ.real C| ≤ 2 * μ.real (C ∆ A) := by
      rw [show μ.real C * μ.real C = μ.real (C ∩ (T^[n]) ⁻¹' C) by
        change _ = (μ _).toReal; rw [hmix, ENNReal.toReal_mul]; rfl]
      refine (hdiff _ _).trans <| (measureReal_mono (show (A ∆ (C ∩ (T^[n]) ⁻¹' C)) ⊆
        (C ∆ A) ∪ (((T^[n]) ⁻¹' C) ∆ A) from fun ω hω ↦ by
          simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_union] at hω ⊢; tauto)).trans <|
        (measureReal_union_le _ _).trans ?_
      rw [measureReal_def (s := ((T^[n]) ⁻¹' C) ∆ A), hsym_n, ← measureReal_def]; linarith
    have hsq : |μ.real C * μ.real C - μ.real A * μ.real A| ≤ 2 * |μ.real A - μ.real C| := by
      have hle2 : |μ.real C + μ.real A| ≤ 2 := by
        rw [abs_of_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg)]
        linarith [show μ.real C ≤ 1 by simp, show μ.real A ≤ 1 by simp]
      rw [show μ.real C * μ.real C - μ.real A * μ.real A =
          (μ.real C - μ.real A) * (μ.real C + μ.real A) by ring, abs_mul, abs_sub_comm]
      nlinarith [abs_nonneg (μ.real A - μ.real C)]
    rw [Real.dist_eq]
    have hAC : |μ.real A - μ.real C| ≤ μ.real (C ∆ A) := abs_sub_comm (μ.real C) _ ▸ hdiff C A
    linarith [abs_sub_le (μ.real A) (μ.real C * μ.real C) (μ.real A * μ.real A)]
  rw [Filter.eventuallyEmptyOrUniv_iff']
  rcases mul_eq_zero.mp (by linarith : μ.real A * (1 - μ.real A) = 0) with h0 | h1
  · left; rw [ae_eq_empty]
    exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top _ _)
  · right; rw [ae_eq_univ, prob_compl_eq_zero_iff hA]
    exact (ENNReal.toReal_eq_one_iff (μ A)).mp (by rw [measureReal_def] at h1; linarith)

/-- **Shift-invariance zero–one law** (`ℝ≥0∞`-valued) under nonzero lattice shifts. -/
theorem bondMeasure_eq_zero_or_one_of_intLatticeBondShift_invariant {d : ℕ} {x : Fin d → ℤ}
    (hx : x ≠ 0) (p : unitInterval) {A : Set (intLatticeGraph d).BondConfig}
    (hA : MeasurableSet A) (hinv : intLatticeBondShift d x ⁻¹' A = A) :
    (intLatticeGraph d).bondMeasure p A = 0 ∨ (intLatticeGraph d).bondMeasure p A = 1 :=
  (ergodic_intLatticeBondShift hx p).prob_eq_zero_or_one hA.nullMeasurableSet
    (Filter.EventuallyEqSet.of_eq hinv)

/-- **Almost-sure constancy of shift-invariant real observables** under nonzero lattice shifts. -/
theorem ae_eq_const_real_of_intLatticeBondShift_invariant {d : ℕ} {x : Fin d → ℤ} (hx : x ≠ 0)
    (p : unitInterval) {f : (intLatticeGraph d).BondConfig → ℝ} (hf : Measurable f)
    (hinv : f ∘ intLatticeBondShift d x = f) :
    ∃ c : ℝ, f =ᵐ[(intLatticeGraph d).bondMeasure p] Function.const _ c :=
  (ergodic_intLatticeBondShift hx p).ae_eq_const_of_ae_eq_comp hf hinv

/-- **Almost-sure constancy of shift-invariant `ℕ∞`-valued observables** under nonzero shifts. -/
theorem ae_eq_const_enat_of_intLatticeBondShift_invariant {d : ℕ} {x : Fin d → ℤ} (hx : x ≠ 0)
    (p : unitInterval) {f : (intLatticeGraph d).BondConfig → ℕ∞} (hf : Measurable f)
    (hinv : f ∘ intLatticeBondShift d x = f) :
    ∃ c : ℕ∞, f =ᵐ[(intLatticeGraph d).bondMeasure p] Function.const _ c := by
  by_contra! hall
  have h0 : (intLatticeGraph d).bondMeasure p (⋃ c : ℕ∞, f ⁻¹' {c}) = 0 :=
    measure_iUnion_null fun c ↦
      (bondMeasure_eq_zero_or_one_of_intLatticeBondShift_invariant hx p (hf trivial) (by
        ext ω; exact (congrArg (· = c) (congrFun hinv ω)).to_iff)).resolve_right fun h1 ↦
        hall c <| by
          filter_upwards [compl_mem_ae_iff.mpr ((prob_compl_eq_zero_iff (hf trivial)).mpr h1)]
            with ω hω; simpa using hω
  rw [show (⋃ c : ℕ∞, f ⁻¹' {c}) = Set.univ by ext; simp] at h0; simp at h0

end LatticeShiftAndErgodicity

/-! ### Burton–Keane uniqueness of the infinite open bond cluster -/

section UniqueClusterDefinitions

variable {V : Type*} (G : SimpleGraph V)

/-- Predicate asserting that `G.bondOpenGraph ω` has a unique infinite connected component. -/
def HasUniqueInfBondCluster (ω : G.BondConfig) : Prop :=
  (∃ v : V, (G.bondCluster ω v).Infinite) ∧
    ∀ u v : V, (G.bondCluster ω u).Infinite → (G.bondCluster ω v).Infinite →
      (G.bondOpenGraph ω).Reachable u v

/-- Definitional unfolding of `HasUniqueInfBondCluster`. -/
theorem HasUniqueInfBondCluster_def (ω : G.BondConfig) :
    G.HasUniqueInfBondCluster ω ↔ (∃ v : V, (G.bondCluster ω v).Infinite) ∧
      ∀ u v : V, (G.bondCluster ω u).Infinite → (G.bondCluster ω v).Infinite →
        (G.bondOpenGraph ω).Reachable u v := Iff.rfl

/-- Event that `G.bondOpenGraph ω` has a unique infinite open bond cluster. -/
def uniqueInfBondClusterEvent : Set G.BondConfig := {ω | G.HasUniqueInfBondCluster ω}

/-- Definitional unfolding of `uniqueInfBondClusterEvent`. -/
theorem uniqueInfBondClusterEvent_def :
    G.uniqueInfBondClusterEvent = {ω | G.HasUniqueInfBondCluster ω} := rfl

/-- Membership characterization of `G.uniqueInfBondClusterEvent`. -/
@[simp, grind =]
theorem mem_uniqueInfBondClusterEvent (ω : G.BondConfig) :
    ω ∈ G.uniqueInfBondClusterEvent ↔ G.HasUniqueInfBondCluster ω := Iff.rfl

/-- Vertex set of all vertices lying in an infinite open bond cluster of `ω`. -/
def uniqueInfBondCluster (ω : G.BondConfig) : Set V := {v | (G.bondCluster ω v).Infinite}

/-- Definitional unfolding of `uniqueInfBondCluster`. -/
theorem uniqueInfBondCluster_def (ω : G.BondConfig) :
    G.uniqueInfBondCluster ω = {v | (G.bondCluster ω v).Infinite} := rfl

/-- Membership characterization of `G.uniqueInfBondCluster ω`. -/
@[simp, grind =]
theorem mem_uniqueInfBondCluster (ω : G.BondConfig) (v : V) :
    v ∈ G.uniqueInfBondCluster ω ↔ (G.bondCluster ω v).Infinite := Iff.rfl

/-- On `HasUniqueInfBondCluster ω`, membership in `uniqueInfBondCluster ω` is equivalent to open
reachability from any vertex $v$ in `uniqueInfBondCluster ω`. -/
theorem mem_uniqueInfBondCluster_iff_reachable {ω : G.BondConfig}
    (huniq : G.HasUniqueInfBondCluster ω) {v : V} (hv : v ∈ G.uniqueInfBondCluster ω) (u : V) :
    u ∈ G.uniqueInfBondCluster ω ↔ (G.bondOpenGraph ω).Reachable v u :=
  ⟨fun hu ↦ huniq.2 v u hv hu, fun hvu ↦ hv.mono fun _ hw ↦ hvu.symm.trans hw⟩

/-- Over any countable vertex set $V$, `G.uniqueInfBondClusterEvent` is measurable. -/
theorem measurableSet_uniqueInfBondClusterEvent [Countable V] :
    MeasurableSet G.uniqueInfBondClusterEvent := by
  rw [show G.uniqueInfBondClusterEvent = G.bondGlobalInfEvent ∩ ⋂ (u : V) (v : V),
      ((G.bondInfClusterEvent u)ᶜ ∪ (G.bondInfClusterEvent v)ᶜ ∪ G.bondConnEvent u v) by
    ext ω; simp only [mem_uniqueInfBondClusterEvent, HasUniqueInfBondCluster_def, Set.mem_inter_iff,
      mem_bondGlobalInfEvent, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff,
      mem_bondInfClusterEvent, mem_bondConnEvent]
    exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ by tauto]
  exact G.measurableSet_bondGlobalInfEvent.inter (MeasurableSet.iInter fun u ↦
    MeasurableSet.iInter fun v ↦ ((G.measurableSet_bondInfClusterEvent u).compl.union
      (G.measurableSet_bondInfClusterEvent v).compl).union (G.measurableSet_bondConnEvent u v))

end UniqueClusterDefinitions

section BurtonKeaneHelpers

private abbrev LatG (d : ℕ) := intLatticeGraph d

private abbrev LatE (d : ℕ) := (intLatticeGraph d).edgeSet

private abbrev LatΩ (d : ℕ) := (intLatticeGraph d).BondConfig

private abbrev openG {d : ℕ} (ω : LatΩ d) := (intLatticeGraph d).bondOpenGraph ω

private abbrev clG {d : ℕ} (ω : LatΩ d) := (intLatticeGraph d).bondCluster ω

private abbrev ballL (d L : ℕ) := intLInfBall (0 : Fin d → ℤ) L

private abbrev sphL (d L : ℕ) := intLInfSphere (0 : Fin d → ℤ) L

private lemma bondOpenGraph_shift_adj {d : ℕ} (x : Fin d → ℤ) (ω : LatΩ d) (u v : Fin d → ℤ) :
    (openG (intLatticeBondShift d x ω)).Adj u v ↔ (openG ω).Adj (u + x) (v + x) := by
  simp only [bondOpenGraph_adj, intLatticeBondShift_apply]
  refine ⟨fun ⟨h, hω⟩ ↦ ?_, fun ⟨h, hω⟩ ↦ ?_⟩
  · have h' := (intLatticeTranslateIso x).map_rel_iff.mpr h
    exact ⟨h', (show intLatticeTranslateEdge d x ⟨s(u, v), (LatG d).mem_edgeSet.mpr h⟩ =
      ⟨s(u + x, v + x), (LatG d).mem_edgeSet.mpr h'⟩ from Subtype.ext <| by simp) ▸ hω⟩
  · have h' := (intLatticeTranslateIso x).map_rel_iff.mp h
    exact ⟨h', (show ⟨s(u + x, v + x), (LatG d).mem_edgeSet.mpr h⟩ =
      intLatticeTranslateEdge d x ⟨s(u, v), (LatG d).mem_edgeSet.mpr h'⟩ from
        Subtype.ext <| by simp) ▸ hω⟩

private lemma bondOpenGraph_shift_reachable {d : ℕ} (x : Fin d → ℤ) (ω : LatΩ d) (u v : Fin d → ℤ) :
    (openG (intLatticeBondShift d x ω)).Reachable u v ↔ (openG ω).Reachable (u + x) (v + x) :=
  ⟨fun ⟨w⟩ ↦ ⟨w.map ⟨(· + x), fun h ↦ (bondOpenGraph_shift_adj x ω _ _).mp h⟩⟩,
   fun ⟨w⟩ ↦ ⟨w.map ⟨(· - x), fun h ↦ (bondOpenGraph_shift_adj x ω _ _).mpr (by simpa using h)⟩
     |>.copy (by simp) (by simp)⟩⟩

private lemma bondCluster_shift_infinite {d : ℕ} (x : Fin d → ℤ) (ω : LatΩ d) (v : Fin d → ℤ) :
    (clG (intLatticeBondShift d x ω) v).Infinite ↔ (clG ω (v + x)).Infinite := by
  rw [show clG (intLatticeBondShift d x ω) v = Equiv.addRight x ⁻¹' clG ω (v + x) from
    Set.ext fun u ↦ bondOpenGraph_shift_reachable x ω v u]
  exact ⟨fun h ↦ (h.image (Equiv.addRight x).injective.injOn).mono (Set.image_preimage_subset _ _),
    fun h ↦ h.preimage fun y _ ↦ ⟨y - x, by simp⟩⟩

private noncomputable def incidentEdgeFinset {d : ℕ} (B : Finset (Fin d → ℤ)) :
    Finset (LatE d) := by
  classical
  exact (B.biUnion fun x ↦ (intLatticeNeighbors x).image (s(x, ·))).subtype (· ∈ (LatG d).edgeSet)

private lemma mem_incidentEdgeFinset {d : ℕ} {B : Finset (Fin d → ℤ)} {e : LatE d} :
    e ∈ incidentEdgeFinset B ↔ ∃ x ∈ B, x ∈ e.val := by
  classical
  simp only [incidentEdgeFinset, Finset.mem_subtype, Finset.mem_biUnion, Finset.mem_image,
    mem_intLatticeNeighbors]
  refine ⟨fun ⟨x, hxB, y, _, hy⟩ ↦ ⟨x, hxB, hy ▸ Sym2.mem_mk_left x y⟩, fun ⟨x, hxB, hxe⟩ ↦ ?_⟩
  rcases e with ⟨e, he⟩; dsimp only at hxe ⊢
  refine Sym2.ind (fun a b hxe' he' ↦ ?_) e hxe he
  rcases Sym2.mem_iff.mp hxe' with rfl | rfl
  · exact ⟨x, hxB, b, (LatG d).mem_edgeSet.mp he', rfl⟩
  · exact ⟨x, hxB, a, ((LatG d).mem_edgeSet.mp he').symm, Sym2.eq_swap⟩

private lemma bondMeasure_pos_of_finset_override {d : ℕ} {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (F : Finset (LatE d)) (η : ↥(F : Set (LatE d)) → Bool)
    {A B : Set (LatΩ d)} (hB : MeasurableSet B) (hA_pos : 0 < (LatG d).bondMeasure p A)
    (hmap : ∀ ω ∈ A,
      (splitSetMeasurableEquiv (F : Set _)).symm (η, (F : Set _)ᶜ.domRestrict ω) ∈ B) :
    0 < (LatG d).bondMeasure p B := by
  let S : Set (LatE d) := F; let eqv := splitSetMeasurableEquiv S
  let μ₁ := bernoulliProdMeasure (fun _ : S ↦ p)
  let μ₂ := bernoulliProdMeasure (fun _ : (Sᶜ : Set (LatE d)) ↦ p)
  have hmp : MeasurePreserving eqv ((LatG d).bondMeasure p) (μ₁.prod μ₂) :=
    measurePreserving_splitSetMeasurableEquiv (fun _ ↦ p) S
  let U : Set ((Sᶜ : Set (LatE d)) → Bool) := {ζ | eqv.symm (η, ζ) ∈ B}
  have hmU : MeasurableSet U :=
    hB.preimage (eqv.symm.measurable.comp (measurable_const.prodMk measurable_id))
  have hU_pos : 0 < μ₂ U := hA_pos.trans_le <|
    (measure_mono (show A ⊆ eqv ⁻¹' (Set.univ ×ˢ U) from fun ω hω ↦ ⟨trivial, hmap ω hω⟩)).trans_eq
      <| by rw [hmp.measure_preimage (MeasurableSet.univ.prod hmU).nullMeasurableSet,
        Measure.prod_prod, measure_univ, one_mul]
  have hη_pos : 0 < μ₁ {η} := by
    rw [bernoulliProdMeasure_singleton, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro e _; cases η e <;> simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, ENNReal.coe_eq_zero]
      <;> intro h0
    · linarith [show 1 - (p : ℝ) = 0 by
        simpa [unitInterval.coe_symm_eq] using congrArg NNReal.toReal h0]
    · linarith [show (p : ℝ) = 0 by simpa using congrArg NNReal.toReal h0]
  exact (ENNReal.mul_pos hη_pos.ne' hU_pos.ne').trans_le <| (Measure.prod_prod _ _).symm.trans_le <|
    (measure_mono (by rintro ⟨ξ, ζ⟩ ⟨hξ, hζ⟩; obtain rfl := Set.mem_singleton_iff.mp hξ; exact hζ :
      ({η} : Set (S → Bool)) ×ˢ U ⊆ eqv.symm ⁻¹' B)).trans_eq
      (hmp.symm.measure_preimage hB.nullMeasurableSet)

private noncomputable def numInfBondClusters (d : ℕ) (ω : LatΩ d) : ℕ∞ :=
  {C : (openG ω).ConnectedComponent | C.supp.Infinite}.encard

private lemma numInfBondClusters_ge_iff {d : ℕ} (ω : LatΩ d) (k : ℕ) :
    (k : ℕ∞) ≤ numInfBondClusters d ω ↔ ∃ f : Fin k → Fin d → ℤ,
      (∀ i, (clG ω (f i)).Infinite) ∧ Pairwise fun i j ↦ ¬(openG ω).Reachable (f i) (f j) := by
  classical
  have hsupp : ∀ v, ((openG ω).connectedComponentMk v).supp = clG ω v := fun v ↦ Set.ext fun _ ↦ by
    simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, mem_bondCluster]
    exact ⟨.symm, .symm⟩
  refine ⟨fun hk ↦ ?_, fun ⟨f, hinf, hpair⟩ ↦ ?_⟩
  · obtain ⟨t, htS, hcard⟩ := Set.exists_subset_encard_eq hk
    have htfin := Set.finite_of_encard_eq_coe hcard
    have hcard' : htfin.toFinset.card = k := by
      have h := Set.encard_coe_eq_coe_finsetCard htfin.toFinset
      rw [Set.Finite.coe_toFinset, hcard] at h; exact_mod_cast h.symm
    let e : Fin k ≃ htfin.toFinset := (Fintype.equivFinOfCardEq (by simp [hcard'])).symm
    have hex : ∀ i : Fin k, ∃ v : Fin d → ℤ, (openG ω).connectedComponentMk v = (e i).val :=
      fun i ↦ Quot.exists_rep (e i).val
    choose f hf using hex
    exact ⟨f, fun i ↦ by rw [← hsupp, hf i]; exact htS (htfin.mem_toFinset.mp (e i).property),
      fun i j hij hr ↦ hij <| e.injective <| Subtype.ext <| by
        rw [← hf i, ← hf j, ConnectedComponent.eq]; exact hr⟩
  · let g : Fin k → (openG ω).ConnectedComponent := fun i ↦ (openG ω).connectedComponentMk (f i)
    have hginj : Function.Injective g := fun _ _ hij ↦
      by_contra fun hne ↦ hpair hne (ConnectedComponent.eq.mp hij)
    rw [show (k : ℕ∞) = (Finset.univ.image g : Set (openG ω).ConnectedComponent).encard by
      rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hginj,
        Finset.card_fin]]
    exact Set.encard_le_encard fun _ hc ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc)
      change ((openG ω).connectedComponentMk (f i)).supp.Infinite; rw [hsupp]; exact hinf i

private lemma measurableSet_numInfBondClusters_ge (d k : ℕ) :
    MeasurableSet {ω | (k : ℕ∞) ≤ numInfBondClusters d ω} := by
  rw [show {ω | (k : ℕ∞) ≤ numInfBondClusters d ω} = ⋃ f : Fin k → Fin d → ℤ,
      (⋂ i, (LatG d).bondInfClusterEvent (f i)) ∩
      (⋂ (i) (j) (_ : i ≠ j), ((LatG d).bondConnEvent (f i) (f j))ᶜ) by
    ext ω; simp only [Set.mem_ofPred_eq, numInfBondClusters_ge_iff, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_iInter, mem_bondInfClusterEvent, Set.mem_compl_iff,
      mem_bondConnEvent, Pairwise]]
  exact .iUnion fun f ↦
    (MeasurableSet.iInter fun i ↦ (LatG d).measurableSet_bondInfClusterEvent _).inter
      (.iInter fun i ↦ .iInter fun j ↦ .iInter fun _ ↦
        ((LatG d).measurableSet_bondConnEvent _ _).compl)

private lemma measurable_numInfBondClusters (d : ℕ) : Measurable (numInfBondClusters d) :=
  measurable_to_countable' fun n ↦ n.recTopCoe (by
    rw [show numInfBondClusters d ⁻¹' {⊤} = ⋂ k : ℕ, {ω | (k : ℕ∞) ≤ numInfBondClusters d ω} by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun h k ↦ h ▸ le_top, fun h ↦ by
        cases hn : numInfBondClusters d ω with
        | top => rfl | coe m => have hle := h (m + 1); rw [hn] at hle; norm_cast at hle; omega⟩]
    exact .iInter (measurableSet_numInfBondClusters_ge d)) (fun k ↦ by
    rw [show numInfBondClusters d ⁻¹' {(k : ℕ∞)} = {ω | (k : ℕ∞) ≤ numInfBondClusters d ω} \
        {ω | ((k + 1 : ℕ) : ℕ∞) ≤ numInfBondClusters d ω} by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
      cases numInfBondClusters d ω with
      | top => simp | coe m => simp only [Nat.cast_inj, Nat.cast_le]; omega]
    exact (measurableSet_numInfBondClusters_ge d k).diff
      (measurableSet_numInfBondClusters_ge d (k + 1)))

private lemma numInfBondClusters_shift (d : ℕ) (x : Fin d → ℤ) :
    numInfBondClusters d ∘ intLatticeBondShift d x = numInfBondClusters d := by
  have hle : ∀ {a b : ℕ∞}, (∀ k : ℕ, (k : ℕ∞) ≤ a → (k : ℕ∞) ≤ b) → a ≤ b := fun {a b} h ↦ by
    cases a with
    | top => cases b with
      | top => exact le_rfl | coe m => have := h (m + 1) le_top; norm_cast at this; omega
    | coe m => exact h m le_rfl
  ext ω; refine le_antisymm (hle fun k hk ↦ ?_) (hle fun k hk ↦ ?_)
  · obtain ⟨f, hi, hp⟩ := (numInfBondClusters_ge_iff _ k).mp hk
    exact (numInfBondClusters_ge_iff ω k).mpr ⟨fun i ↦ f i + x,
      fun i ↦ (bondCluster_shift_infinite x ω (f i)).mp (hi i),
      fun i j hij hr ↦ hp hij ((bondOpenGraph_shift_reachable x ω _ _).mpr hr)⟩
  · obtain ⟨f, hi, hp⟩ := (numInfBondClusters_ge_iff ω k).mp hk
    exact (numInfBondClusters_ge_iff _ k).mpr ⟨fun i ↦ f i - x,
      fun i ↦ (bondCluster_shift_infinite x ω (f i - x)).mpr (by simpa using hi i),
      fun i j hij hr ↦ hp hij (by simpa using (bondOpenGraph_shift_reachable x ω _ _).mp hr)⟩

private lemma exists_ball_hits_k_clusters {d : ℕ} {p : unitInterval} {k : ℕ}
    (hpos : 0 < (LatG d).bondMeasure p {ω | (k : ℕ∞) ≤ numInfBondClusters d ω}) :
    ∃ L : ℕ, 0 < (LatG d).bondMeasure p {ω | ∃ f : Fin k → Fin d → ℤ,
      (∀ i, f i ∈ ballL d L) ∧ (∀ i, (clG ω (f i)).Infinite) ∧
      Pairwise fun i j ↦ ¬(openG ω).Reachable (f i) (f j)} := by
  by_contra! hall
  exact hpos.ne' <| measure_mono_null (fun ω hω ↦ by
    obtain ⟨f, hinf, hpair⟩ := (numInfBondClusters_ge_iff ω k).mp hω
    exact Set.mem_iUnion.mpr ⟨Finset.univ.sup fun i ↦ intLInfNorm (f i), f, fun i ↦
      mem_intLInfBall.mpr <| intLInfDist_zero_left (f i) ▸
        Finset.le_sup (f := fun j ↦ intLInfNorm (f j)) (Finset.mem_univ i), hinf, hpair⟩)
    (measure_iUnion_null fun L ↦ le_antisymm (hall L) bot_le)

private lemma exists_walk_in_intLInfBall {d L : ℕ} {u v : Fin d → ℤ}
    (hu : u ∈ ballL d L) (hv : v ∈ ballL d L) :
    ∃ w : (LatG d).Walk u v, ∀ z ∈ w.support, z ∈ ballL d L := by
  obtain ⟨n, hn⟩ : ∃ n, intL1Dist u v = n := ⟨_, rfl⟩
  induction n generalizing u with
  | zero =>
    obtain rfl : u = v := intL1Dist_eq_zero_iff.mp hn
    exact ⟨.nil, fun _ hz ↦ by simpa [List.mem_singleton.mp hz] using hu⟩
  | succ n ih =>
    obtain ⟨i, hi⟩ : ∃ i : Fin d, u i ≠ v i := by
      by_contra! h; rw [funext h, intL1Dist_self] at hn; exact Nat.zero_ne_add_one n hn
    let step : ℤ := if u i < v i then 1 else -1; let u' := u + intAxisPoint d i step
    have hadj : (LatG d).Adj u u' := intLatticeGraph_adj_iff_exists_unique_coord.mpr
      ⟨i, fun j hj ↦ by simp [u', hj], by
        simp only [u', Pi.add_apply, intAxisPoint_apply, ↓reduceIte, step, ← Int.natCast_natAbs]
        split_ifs <;> omega⟩
    have hu'B : u' ∈ ballL d L := by
      rw [mem_intLInfBall, intLInfDist_zero_left, intLInfNorm_le_iff] at hu hv ⊢
      intro j; by_cases hji : j = i
      · subst hji; have := hu j; have := hv j
        simp only [u', Pi.add_apply, intAxisPoint_apply, ↓reduceIte, step]; split_ifs <;> omega
      · simpa [u', hji] using hu j
    have hdist : intL1Dist u' v = n := by
      have hcast : (intL1Dist u' v : ℤ) = (intL1Dist u v : ℤ) - 1 := by
        rw [natCast_intL1Dist, natCast_intL1Dist,
          ← Finset.add_sum_erase Finset.univ (fun j ↦ |u' j - v j|) (Finset.mem_univ i),
          ← Finset.add_sum_erase Finset.univ (fun j ↦ |u j - v j|) (Finset.mem_univ i),
          show ∑ j ∈ Finset.univ.erase i, |u' j - v j| = ∑ j ∈ Finset.univ.erase i, |u j - v j| from
            Finset.sum_congr rfl fun j hj ↦ by simp [u', Finset.ne_of_mem_erase hj],
          show u' i = u i + step by simp [u']]
        simp only [step, ← Int.natCast_natAbs]; split_ifs <;> omega
      omega
    obtain ⟨p, hp⟩ := ih hu'B hdist
    exact ⟨.cons hadj p, fun z hz ↦ (List.mem_cons.mp hz).elim (· ▸ hu) (hp z)⟩

private lemma exists_inf_cluster_of_agree_compl {d : ℕ} {ω₁ ω₂ : LatΩ d} {F : Finset (LatE d)}
    (hagree : ∀ e ∉ (F : Set (LatE d)), ω₁ e = ω₂ e) {v : Fin d → ℤ} (hv : (clG ω₂ v).Infinite) :
    ∃ u : Fin d → ℤ, (clG ω₁ u).Infinite ∧ (openG ω₂).Reachable v u := by
  let S : Set (LatE d) := F
  let E := {x : Fin d → ℤ | ∃ e ∈ S, x ∈ e.val ∧ (openG ω₂).Reachable v x}
  have hwalk : ∀ {z}, (openG ω₂).Walk z v → z ∈ clG ω₁ v ∪ ⋃ x ∈ E, clG ω₁ x := by
    intro z w; clear hv; induction w with
    | nil => exact Or.inl (Reachable.refl _)
    | @cons a b _ hadj rest ih =>
      have heG := (LatG d).mem_edgeSet.mpr hadj.1
      by_cases he : (⟨s(a, b), heG⟩ : LatE d) ∈ S
      · exact Or.inr <| Set.mem_biUnion ⟨⟨s(a, b), heG⟩, he, Sym2.mem_mk_left a b,
          (Walk.cons hadj rest).reverse.reachable⟩ (Reachable.refl a)
      · have hs : (openG ω₁).Adj b a :=
          ⟨hadj.1.symm, by simpa only [Sym2.eq_swap, hagree _ he] using hadj.2⟩
        rcases ih with h | h
        · exact Or.inl (h.trans hs.reachable)
        · obtain ⟨x, hx, hbx⟩ := Set.mem_iUnion₂.mp h
          exact Or.inr (Set.mem_biUnion hx (hbx.trans hs.reachable))
  by_contra! hall
  have hEfin : E.Finite := ((Finset.finite_toSet F).biUnion fun e _ ↦
    Finset.finite_toSet e.val.toFinset).subset fun _ ⟨_, he, hxe, _⟩ ↦
      Set.mem_biUnion he (Sym2.mem_toFinset.mpr hxe)
  exact hv (((Set.not_infinite.mp fun h ↦ hall v h (Reachable.refl v)).union
    (hEfin.biUnion fun x hx ↦ Set.not_infinite.mp fun h ↦ hall x h hx.choose_spec.2.2)).subset
    fun _ ⟨w⟩ ↦ hwalk w.reverse)

private lemma not_numInfBondClusters_eq_finite_ge_two {d : ℕ} {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {k : ℕ} (hk : 2 ≤ k)
    (hae : numInfBondClusters d =ᵐ[(LatG d).bondMeasure p] Function.const _ (k : ℕ∞)) : False := by
  let μ := (LatG d).bondMeasure p
  have hcompl0 : μ {ω | ¬(numInfBondClusters d ω = (k : ℕ∞))} = 0 := ae_iff.mp hae
  have hge_pos : 0 < μ {ω | (k : ℕ∞) ≤ numInfBondClusters d ω} := by
    have h1 : μ {ω | (k : ℕ∞) ≤ numInfBondClusters d ω} = 1 :=
      (prob_compl_eq_zero_iff (measurableSet_numInfBondClusters_ge d k)).mp <|
        measure_mono_null (show _ ⊆ {ω | ¬(numInfBondClusters d ω = (k : ℕ∞))} from
          fun ω hω heq ↦ hω (show (k : ℕ∞) ≤ numInfBondClusters d ω by rw [heq])) hcompl0
    rw [h1]; exact zero_lt_one
  obtain ⟨L, hLpos⟩ := exists_ball_hits_k_clusters (d := d) (p := p) (k := k) hge_pos
  let E_L := incidentEdgeFinset (ballL d L)
  let A : Set (LatΩ d) := {ω | ∃ f : Fin k → Fin d → ℤ, (∀ i, f i ∈ ballL d L) ∧
      (∀ i, (clG ω (f i)).Infinite) ∧ Pairwise fun i j ↦ ¬(openG ω).Reachable (f i) (f j)} ∩
    {ω | numInfBondClusters d ω = (k : ℕ∞)}
  have hA_pos : 0 < μ A := by
    by_contra hA0
    exact hLpos.ne' <| measure_mono_null (t := A ∪ {ω | ¬(numInfBondClusters d ω = (k : ℕ∞))})
      (fun ω hω ↦ by by_cases h : numInfBondClusters d ω = k <;>
        [exact Or.inl ⟨hω, h⟩; exact Or.inr h]) <|
      le_antisymm ((measure_union_le A _).trans <| by
        rw [le_antisymm (not_lt.mp hA0) bot_le, hcompl0, add_zero]) bot_le
  let B : Set (LatΩ d) := {ω | numInfBondClusters d ω < (k : ℕ∞)}
  have hB_pos : 0 < μ B := by
    refine bondMeasure_pos_of_finset_override hp0 hp1 E_L (fun _ ↦ true)
      ((show B = {ω | (k : ℕ∞) ≤ numInfBondClusters d ω}ᶜ by ext; simp [B]).symm ▸
        (measurableSet_numInfBondClusters_ge d k).compl) hA_pos ?_
    intro ω ⟨⟨f, hfB, hinf, hpair⟩, hnum⟩
    let S : Set (LatE d) := E_L
    let ω' := (splitSetMeasurableEquiv S).symm (fun _ ↦ true, (Sᶜ : Set _).domRestrict ω)
    have hle : ω ≤ ω' := fun e ↦ by
      by_cases he : e ∈ S <;> simp [ω', splitSetMeasurableEquiv_symm_apply_of_mem,
        splitSetMeasurableEquiv_symm_apply_of_notMem, he]
    have hagree : ∀ e ∉ S, ω e = ω' e := fun e he ↦ by
      simp [ω', splitSetMeasurableEquiv_symm_apply_of_notMem _ _ he]
    have hopen_ball : ∀ x y, x ∈ ballL d L → y ∈ ballL d L → (openG ω').Reachable x y :=
      fun x y hx hy ↦ by
        obtain ⟨w, hw⟩ := exists_walk_in_intLInfBall hx hy
        refine ⟨w.transfer _ fun e he ↦ (LatG d).bondOpenGraph_edgeSet ω' ▸
          ⟨w.edges_subset_edgeSet he, splitSetMeasurableEquiv_symm_apply_of_mem _ _ ?_⟩⟩
        rw [Finset.mem_coe, mem_incidentEdgeFinset]
        obtain ⟨a, hae, haw⟩ : ∃ a, a ∈ e ∧ a ∈ w.support := Sym2.ind (fun u v huv ↦
          ⟨u, Sym2.mem_mk_left u v, w.fst_mem_support_of_mem_edges huv⟩) e he
        exact ⟨a, hw a haw, hae⟩
    change numInfBondClusters d ω' < (k : ℕ∞); rw [← not_le]; intro hge
    obtain ⟨g, hginf, hgpair⟩ := (numInfBondClusters_ge_iff ω' k).mp hge
    choose u hu_inf hu_reach using fun i ↦ exists_inf_cluster_of_agree_compl hagree (hginf i)
    have hmap_f : ∀ i : Fin k, ∃ j : Fin k, (openG ω).Reachable (u i) (f j) := fun i ↦
      by_contra fun h ↦ by
        push Not at h
        have hge' : ((k + 1 : ℕ) : ℕ∞) ≤ numInfBondClusters d ω :=
          (numInfBondClusters_ge_iff ω (k + 1)).mpr ⟨Fin.snoc f (u i),
            fun r ↦ Fin.lastCases (by simpa using hu_inf i) (fun j ↦ by simpa using hinf j) r,
            fun r s ↦ Fin.lastCases
              (Fin.lastCases (fun hrs _ ↦ hrs rfl) (fun s' _ hr ↦ h s' (by simpa using hr)) s)
              (fun r' ↦ Fin.lastCases (fun _ hr ↦ h r' (by simpa using hr.symm))
                (fun s' hrs hr ↦ hpair (fun he ↦ hrs (congrArg Fin.castSucc he))
                  (by simpa using hr)) s) r⟩
        rw [hnum] at hge'; norm_cast at hge'; omega
    obtain ⟨j₀, hj₀⟩ := hmap_f ⟨0, by omega⟩; obtain ⟨j₁, hj₁⟩ := hmap_f ⟨1, by omega⟩
    exact hgpair (fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)) <| (hu_reach ⟨0, by omega⟩).trans <|
      (Reachable.mono ((LatG d).bondOpenGraph_mono hle) hj₀).trans <|
      (hopen_ball (f j₀) (f j₁) (hfB j₀) (hfB j₁)).trans <|
      (Reachable.mono ((LatG d).bondOpenGraph_mono hle) hj₁).symm.trans
        (hu_reach ⟨1, by omega⟩).symm
  exact hB_pos.ne' (measure_mono_null
    (show B ⊆ {ω | ¬(numInfBondClusters d ω = (k : ℕ∞))} from fun _ hω ↦ ne_of_lt hω) hcompl0)

private def closeVertex {d : ℕ} (ω : LatΩ d) (x : Fin d → ℤ) : LatΩ d :=
  fun e ↦ if x ∈ e.val then false else ω e

private lemma closeVertex_adj {d : ℕ} (ω : LatΩ d) (x u v : Fin d → ℤ) :
    (openG (closeVertex ω x)).Adj u v ↔ (openG ω).Adj u v ∧ u ≠ x ∧ v ≠ x := by
  simp only [bondOpenGraph_adj, closeVertex]
  refine ⟨fun ⟨h, hω⟩ ↦ ?_, fun ⟨⟨h, hω⟩, hu, hv⟩ ↦
    ⟨h, by simp [show x ∉ s(u, v) from fun hm ↦ by rcases Sym2.mem_iff.mp hm with rfl | rfl <;>
      contradiction, hω]⟩⟩
  by_cases hx : x ∈ s(u, v)
  · simp [hx] at hω
  · simp only [hx, ↓reduceIte] at hω
    exact ⟨⟨h, hω⟩, fun hu ↦ hx (hu ▸ Sym2.mem_mk_left _ _),
      fun hv ↦ hx (hv ▸ Sym2.mem_mk_right _ _)⟩

private def IsTrifurcation {d : ℕ} (ω : LatΩ d) (x : Fin d → ℤ) : Prop :=
  ∃ w : Fin 3 → Fin d → ℤ, (∀ i, (openG ω).Adj x (w i)) ∧
    (∀ i, (clG (closeVertex ω x) (w i)).Infinite) ∧
    Pairwise fun i j ↦ ¬(openG (closeVertex ω x)).Reachable (w i) (w j)

private lemma isTrifurcation_shift {d : ℕ} (x y : Fin d → ℤ) (ω : LatΩ d) :
    IsTrifurcation (intLatticeBondShift d y ω) x ↔ IsTrifurcation ω (x + y) := by
  have hcl : ∀ z, closeVertex (intLatticeBondShift d y ω) z =
      intLatticeBondShift d y (closeVertex ω (z + y)) := fun z ↦ funext fun e ↦ by
    simp only [closeVertex, intLatticeBondShift_apply, intLatticeTranslateEdge_val]
    have hmem : z ∈ e.val ↔ z + y ∈ Sym2.map (· + y) e.val :=
      ⟨fun h ↦ Sym2.mem_map.mpr ⟨z, h, rfl⟩, fun h ↦ by
        obtain ⟨u, hu, heq⟩ := Sym2.mem_map.mp h; exact add_right_cancel heq ▸ hu⟩
    by_cases hz : z ∈ e.val <;> simp [hz, hmem.mp, mt hmem.mpr]
  refine ⟨fun ⟨w, ha, hi, hp⟩ ↦ ⟨fun i ↦ w i + y,
      fun i ↦ (bondOpenGraph_shift_adj y ω x (w i)).mp (ha i),
      fun i ↦ (bondCluster_shift_infinite y _ _).mp (hcl x ▸ hi i),
      fun i j hij hr ↦ hp hij (hcl x ▸ (bondOpenGraph_shift_reachable y _ _ _).mpr hr)⟩,
    fun ⟨w, ha, hi, hp⟩ ↦ ⟨fun i ↦ w i - y,
      fun i ↦ (bondOpenGraph_shift_adj y ω x (w i - y)).mpr (by simpa using ha i),
      fun i ↦ hcl x ▸ (bondCluster_shift_infinite y _ _).mpr (by simpa using hi i),
      fun i j hij hr ↦ hp hij <| by
        simpa using (bondOpenGraph_shift_reachable y _ (w i - y) (w j - y)).mp (hcl x ▸ hr)⟩⟩

private lemma measurableSet_isTrifurcation (d : ℕ) (x : Fin d → ℤ) :
    MeasurableSet {ω : LatΩ d | IsTrifurcation ω x} := by
  have hcm : Measurable (fun ω : LatΩ d ↦ closeVertex ω x) := Measurable.of_eval fun e ↦ by
    by_cases hx : x ∈ e.val
    · simp [closeVertex, hx]
    · simpa [closeVertex, hx] using measurable_pi_apply e
  rw [show {ω : LatΩ d | IsTrifurcation ω x} = ⋃ w : Fin 3 → Fin d → ℤ,
      (⋂ i, {ω | (openG ω).Adj x (w i)}) ∩
      (⋂ i, (fun ω ↦ closeVertex ω x) ⁻¹' (LatG d).bondInfClusterEvent (w i)) ∩
      (⋂ (i) (j) (_ : i ≠ j),
        ((fun ω ↦ closeVertex ω x) ⁻¹' (LatG d).bondConnEvent (w i) (w j))ᶜ) by
    ext ω; simp only [Set.mem_ofPred_eq, IsTrifurcation, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_preimage, mem_bondInfClusterEvent, Set.mem_compl_iff,
      mem_bondConnEvent, Pairwise]; tauto]
  refine .iUnion fun w ↦ ((MeasurableSet.iInter fun i ↦ ?_).inter
    (.iInter fun i ↦ hcm ((LatG d).measurableSet_bondInfClusterEvent _))).inter
    (.iInter fun i ↦ .iInter fun j ↦ .iInter fun _ ↦
      (hcm ((LatG d).measurableSet_bondConnEvent _ _)).compl)
  by_cases hadj : (LatG d).Adj x (w i)
  · simp only [bondOpenGraph_adj, hadj, exists_true_left]
    exact (measurableSet_singleton true).preimage (measurable_pi_apply _)
  · exact (Set.eq_empty_of_forall_notMem fun _ h ↦ hadj h.1 :
      {ω : LatΩ d | (openG ω).Adj x (w i)} = ∅) ▸ .empty

private lemma walk_reachable_closeVertex_of_notMem {d : ℕ} {ω : LatΩ d} {t x y : Fin d → ℤ}
    (p : (openG ω).Walk x y) (hp : t ∉ p.support) : (openG (closeVertex ω t)).Reachable x y := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons a b _ hadj rest ih =>
    exact ((closeVertex_adj ω t a b).mpr ⟨hadj, fun h ↦ hp (h ▸ List.mem_cons_self),
      fun h ↦ hp (List.mem_cons_of_mem a (h ▸ Walk.start_mem_support rest))⟩).reachable.trans
      (ih fun h ↦ hp (List.mem_cons_of_mem a h))

private lemma path_takeUntil_dropUntil_inter {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v z : V} {p : G.Walk u v} (hp : p.IsPath) (hz : z ∈ p.support) {x : V}
    (hx1 : x ∈ (p.takeUntil z hz).support) (hx2 : x ∈ (p.dropUntil z hz).support) : x = z := by
  by_contra hxz; let p₁ := p.takeUntil z hz; let q := p.dropUntil z hz
  have hlast : p₁.support = p₁.support.dropLast ++ [z] := by
    have h := List.dropLast_append_getLast (Walk.support_ne_nil p₁)
    rw [Walk.getLast_support] at h; exact h.symm
  have hhead : q.support = z :: q.support.tail := by cases q <;> simp
  have hsupp : p.support = p₁.support.dropLast ++ q.support := by
    calc p.support = (p₁.append q).support := congrArg Walk.support (p.take_spec hz).symm
      _ = p₁.support ++ q.support.tail := Walk.support_append p₁ q
      _ = (p₁.support.dropLast ++ [z]) ++ q.support.tail := by rw [← hlast]
      _ = p₁.support.dropLast ++ q.support := by
          rw [List.append_assoc, List.singleton_append, ← hhead]
  have hnodup := hp.support_nodup; rw [hsupp, List.nodup_append] at hnodup
  exact hnodup.2.2 x ((List.mem_append.mp (hlast ▸ hx1)).resolve_right
    (by simpa using hxz)) x hx2 rfl

private lemma exists_trifurcation_boundary_partition {d : ℕ} (ω : LatΩ d) (L : ℕ) {t : Fin d → ℤ}
    (htB : t ∈ ballL d L) (ht : IsTrifurcation ω t) :
    ∃ P : Fin 3 → Finset (Fin d → ℤ), (∀ i, (P i).Nonempty) ∧ (∀ i, P i ⊆ sphL d (L + 1)) ∧
      (∀ i b, b ∈ P i → (openG ω).Reachable t b) ∧
      (∀ i j, i ≠ j → ∀ a ∈ P i, ∀ b ∈ P j, ¬(openG (closeVertex ω t)).Reachable a b) ∧
      (∀ b ∈ sphL d (L + 1), (openG ω).Reachable t b → ∃ i, b ∈ P i) := by
  classical
  let H := openG ω; let H' := openG (closeVertex ω t); let B := sphL d (L + 1)
  have hcl_le : H' ≤ H := fun _ _ h ↦ ((closeVertex_adj ω t _ _).mp h).1
  obtain ⟨w, hadj, hinf, hpair⟩ := ht
  have hhit : ∀ i : Fin 3, ∃ b ∈ B, H'.Reachable (w i) b := fun i ↦ by
    obtain ⟨z, ⟨p⟩, hz⟩ : ∃ z ∈ clG (closeVertex ω t) (w i), z ∉ ballL d L := by
      by_contra! h; exact hinf i ((Finset.finite_toSet (ballL d L)).subset h)
    by_cases hwB : w i ∈ ballL d L
    · obtain ⟨_, b, _, _, hb, _, _, hbS⟩ :=
        exists_mem_intLInfSphere_adj_of_walk (p.mapLe ((LatG d).bondOpenGraph_le _)) hwB hz
      exact ⟨b, hbS, ⟨p.takeUntil b (by simpa [Walk.support_mapLe_eq_support] using hb)⟩⟩
    · have hle := (intLInfDist_le_add_one_of_adj 0 (hadj i).1.symm).trans
        (Nat.add_le_add_right (mem_intLInfBall.mp htB) 1)
      have hgt : L < intLInfDist 0 (w i) := not_le.mp (by simpa [mem_intLInfBall] using hwB)
      exact ⟨w i, mem_intLInfSphere.mpr (by omega), Reachable.refl _⟩
  let Q₀ := B.filter (H'.Reachable (w 0)); let Q₁ := B.filter (H'.Reachable (w 1))
  let Q₂ := B.filter fun b ↦ H.Reachable t b ∧ ¬H'.Reachable (w 0) b ∧ ¬H'.Reachable (w 1) b
  refine ⟨![Q₀, Q₁, Q₂], fun i ↦ ?_, fun i ↦ by fin_cases i <;> exact Finset.filter_subset _ _,
    fun i b hb ↦ by
      fin_cases i
      · exact (hadj 0).reachable.trans (Reachable.mono hcl_le (Finset.mem_filter.mp hb).2)
      · exact (hadj 1).reachable.trans (Reachable.mono hcl_le (Finset.mem_filter.mp hb).2)
      · exact (Finset.mem_filter.mp hb).2.1,
    fun i j hij a ha b hb hr ↦ by
      fin_cases i <;> fin_cases j <;> first
        | exact hij rfl
        | exact hpair (by decide)
            ((Finset.mem_filter.mp ha).2.trans (hr.trans (Finset.mem_filter.mp hb).2.symm))
        | exact (Finset.mem_filter.mp hb).2.2.1 ((Finset.mem_filter.mp ha).2.trans hr)
        | exact (Finset.mem_filter.mp hb).2.2.2 ((Finset.mem_filter.mp ha).2.trans hr)
        | exact (Finset.mem_filter.mp ha).2.2.1 ((Finset.mem_filter.mp hb).2.trans hr.symm)
        | exact (Finset.mem_filter.mp ha).2.2.2 ((Finset.mem_filter.mp hb).2.trans hr.symm),
    fun b hbB htb ↦ by
      by_cases h0 : H'.Reachable (w 0) b
      · exact ⟨0, Finset.mem_filter.mpr ⟨hbB, h0⟩⟩
      · by_cases h1 : H'.Reachable (w 1) b
        · exact ⟨1, Finset.mem_filter.mpr ⟨hbB, h1⟩⟩
        · exact ⟨2, Finset.mem_filter.mpr ⟨hbB, htb, h0, h1⟩⟩⟩
  obtain ⟨b, hbB, hrb⟩ := hhit i
  fin_cases i <;> try exact ⟨b, Finset.mem_filter.mpr ⟨hbB, hrb⟩⟩
  exact ⟨b, Finset.mem_filter.mpr ⟨hbB, (hadj 2).reachable.trans (Reachable.mono hcl_le hrb),
    fun h0 ↦ hpair (by decide : (0 : Fin 3) ≠ 2) (h0.trans hrb.symm),
    fun h1 ↦ hpair (by decide : (1 : Fin 3) ≠ 2) (h1.trans hrb.symm)⟩⟩

private lemma laminar_three_partition_card_le {α β : Type*} {B : Finset β}
    {P : α → Fin 3 → Finset β} {S : Finset α}
    (hPne : ∀ t ∈ S, ∀ i, (P t i).Nonempty) (hPsub : ∀ t ∈ S, ∀ i, P t i ⊆ B)
    (hPdisj : ∀ t ∈ S, ∀ {i j : Fin 3}, i ≠ j → Disjoint (P t i) (P t j))
    (hpair : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ → (∀ i j, Disjoint (P t₁ i) (P t₂ j)) ∨
      ((∀ i, ∀ b ∈ P t₁ i, ∃ j, b ∈ P t₂ j) ∧ ∃ d₁ d₂, ∀ j ≠ d₁, P t₁ j ⊆ P t₂ d₂)) :
    S.card ≤ B.card := by
  classical
  have hfin3 : ∀ o : Fin 3, ∃ a b : Fin 3,
      a ≠ o ∧ b ≠ o ∧ a ≠ b ∧ ∀ j : Fin 3, j = o ∨ j = a ∨ j = b := fun o ↦ by
    fin_cases o <;> [exact ⟨1, 2, by decide, by decide, by decide, fun j ↦ by fin_cases j <;> simp⟩;
      exact ⟨0, 2, by decide, by decide, by decide, fun j ↦ by fin_cases j <;> simp⟩;
      exact ⟨0, 1, by decide, by decide, by decide, fun j ↦ by fin_cases j <;> simp⟩]
  induction hcard : S.card generalizing B P S with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    let M (t : α) (d : Fin 3) : Finset β := (Finset.univ.erase d).biUnion (P t)
    obtain ⟨⟨t₁, d₁⟩, hmem, hmin⟩ := Finset.exists_min_image (S ×ˢ (Finset.univ : Finset (Fin 3)))
      (fun p ↦ (M p.1 p.2).card)
      ((Finset.card_pos.mp (by omega : 0 < S.card)).product Finset.univ_nonempty)
    have ht₁ : t₁ ∈ S := (Finset.mem_product.mp hmem).1
    obtain ⟨a₁, b₁, ha₁, hb₁, hab₁, hcov₁⟩ := hfin3 d₁
    have hM₁_card : (M t₁ d₁).card = (P t₁ a₁).card + (P t₁ b₁).card := by
      rw [show M t₁ d₁ = P t₁ a₁ ∪ P t₁ b₁ by
        ext x; simp only [M, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_union]
        exact ⟨fun ⟨j, hj, hx⟩ ↦ (hcov₁ j).elim (fun h ↦ (hj h).elim)
          (·.elim (· ▸ Or.inl hx) (· ▸ Or.inr hx)), fun h ↦ h.elim (⟨a₁, ha₁, ·⟩) (⟨b₁, hb₁, ·⟩)⟩,
        Finset.card_union_of_disjoint (hPdisj t₁ ht₁ hab₁)]
    let D := P t₁ b₁
    have hne' : ∀ t₂ ∈ S.erase t₁, ∀ j : Fin 3, (P t₂ j \ D).Nonempty := fun t₂ ht₂ j ↦ by
      have ht₂ne := Finset.ne_of_mem_erase ht₂; have ht₂S := Finset.mem_of_mem_erase ht₂
      rcases hpair t₂ ht₂S t₁ ht₁ ht₂ne with hdisj | ⟨_, d₂, d₁', hd⟩
      · obtain ⟨x, hx⟩ := hPne t₂ ht₂S j
        exact ⟨x, Finset.mem_sdiff.mpr ⟨hx, Finset.disjoint_left.mp (hdisj j b₁) hx⟩⟩
      · have hle_m : (M t₂ d₂).card ≤ (P t₁ d₁').card := Finset.card_le_card <|
          Finset.biUnion_subset.mpr fun k hk ↦ hd k (Finset.ne_of_mem_erase hk)
        have hmin' : (M t₁ d₁).card ≤ (M t₂ d₂).card :=
          hmin (t₂, d₂) (Finset.mem_product.mpr ⟨ht₂S, Finset.mem_univ _⟩)
        have ha := (hPne t₁ ht₁ a₁).card_pos; have hb := (hPne t₁ ht₁ b₁).card_pos
        have hd₁_eq : d₁' = d₁ := by rcases hcov₁ d₁' with rfl | rfl | rfl <;> [rfl; omega; omega]
        subst hd₁_eq; by_cases hjd₂ : j = d₂
        · subst hjd₂; obtain ⟨x, hx⟩ := hPne t₁ ht₁ a₁
          obtain ⟨a₂, _, ha₂, _, _, _⟩ := hfin3 j; obtain ⟨y, hy⟩ := hPne t₂ ht₂S a₂
          obtain ⟨k, hxk⟩ := (hpair t₁ ht₁ t₂ ht₂S ht₂ne.symm).elim
            (fun hdisj ↦ (Finset.disjoint_left.mp (hdisj d₁' a₂) (hd a₂ ha₂ hy) hy).elim)
            (fun h ↦ h.1 a₁) x hx
          have hkd₂ : k = j := by_contra fun hne' ↦
            Finset.disjoint_left.mp (hPdisj t₁ ht₁ ha₁) hx (hd k hne' hxk)
          exact ⟨x, Finset.mem_sdiff.mpr
            ⟨hkd₂ ▸ hxk, Finset.disjoint_left.mp (hPdisj t₁ ht₁ hab₁) hx⟩⟩
        · obtain ⟨x, hx⟩ := hPne t₂ ht₂S j
          exact ⟨x, Finset.mem_sdiff.mpr
            ⟨hx, Finset.disjoint_right.mp (hPdisj t₁ ht₁ hb₁) (hd j hjd₂ hx)⟩⟩
    have hih : n ≤ (B \ D).card := ih (P := fun t j ↦ P t j \ D) hne'
      (fun t ht i ↦
        Finset.sdiff_subset_sdiff (hPsub t (Finset.mem_of_mem_erase ht) i) Finset.Subset.rfl)
      (fun t ht _ _ hij ↦ (hPdisj t (Finset.mem_of_mem_erase ht) hij).mono
        Finset.sdiff_subset Finset.sdiff_subset)
      (fun t₂ ht₂ t₃ ht₃ hne' ↦ (hpair t₂ (Finset.mem_of_mem_erase ht₂) t₃
        (Finset.mem_of_mem_erase ht₃) hne').elim
        (fun h ↦ Or.inl fun i j ↦ (h i j).mono Finset.sdiff_subset Finset.sdiff_subset)
        (fun ⟨hc, d₂, d₃, hd⟩ ↦ Or.inr ⟨fun i b hb ↦
          let ⟨j, hbj⟩ := hc i b (Finset.mem_sdiff.mp hb).1
          ⟨j, Finset.mem_sdiff.mpr ⟨hbj, (Finset.mem_sdiff.mp hb).2⟩⟩,
          d₂, d₃, fun j hj ↦ Finset.sdiff_subset_sdiff (hd j hj) Finset.Subset.rfl⟩))
      (by rw [Finset.card_erase_of_mem ht₁, hcard]; rfl)
    have hB' : (B \ D).card + D.card = B.card :=
      Finset.card_sdiff_add_card_eq_card (hPsub t₁ ht₁ b₁)
    have hDpos : 0 < D.card := (hPne t₁ ht₁ b₁).card_pos; omega

private lemma card_trifurcations_le_boundary {d : ℕ} (ω : LatΩ d) (L : ℕ) (T : Finset (Fin d → ℤ))
    (hTB : ∀ t ∈ T, t ∈ ballL d L) (hT : ∀ t ∈ T, IsTrifurcation ω t) :
    T.card ≤ (sphL d (L + 1)).card := by
  classical
  let H := openG ω; let B := sphL d (L + 1)
  have hcl_le : ∀ t, openG (closeVertex ω t) ≤ H := fun t _ _ h ↦ ((closeVertex_adj ω t _ _).mp h).1
  choose P hPne hPsub hPreach hPsep hPcov using fun t : {x // x ∈ T} ↦
    exists_trifurcation_boundary_partition ω L (hTB t.val t.property) (hT t.val t.property)
  rw [show T.card = (Finset.univ : Finset {x // x ∈ T}).card by simp]
  refine laminar_three_partition_card_le (P := P) (fun t _ ↦ hPne t) (fun t _ ↦ hPsub t)
    (fun t _ _ _ hij ↦ Finset.disjoint_left.mpr fun b hi hj ↦
      hPsep t _ _ hij b hi b hj (Reachable.refl b)) (fun t₁ _ t₂ _ hne ↦ ?_)
  by_cases hr12 : H.Reachable t₁.val t₂.val
  · right
    refine ⟨fun i b hb ↦ hPcov t₂ b (hPsub t₁ i hb) (hr12.symm.trans (hPreach t₁ i b hb)), ?_⟩
    let H₂ := openG (closeVertex ω t₂.val); let H₁ := openG (closeVertex ω t₁.val)
    have hreach2 : ∀ b, H₂.Reachable t₁.val b → H.Reachable t₂.val b :=
      fun b hr ↦ hr12.symm.trans (Reachable.mono (hcl_le t₂.val) hr)
    obtain ⟨d₂, hd₂⟩ : ∃ d₂ : Fin 3, ∀ b ∈ B, H₂.Reachable t₁.val b → b ∈ P t₂ d₂ := by
      by_cases hex : ∃ d₂ : Fin 3, ∃ a ∈ P t₂ d₂, H₂.Reachable t₁.val a
      · obtain ⟨d₂, a, ha, hra⟩ := hex; refine ⟨d₂, fun b hbB hrb ↦ ?_⟩
        obtain ⟨j, hbj⟩ := hPcov t₂ b hbB (hreach2 b hrb)
        by_cases hjd : j = d₂
        · exact hjd ▸ hbj
        · exact (hPsep t₂ d₂ j (Ne.symm hjd) a ha b hbj (hra.symm.trans hrb)).elim
      · push Not at hex
        exact ⟨0, fun b hbB hrb ↦
          let ⟨j, hbj⟩ := hPcov t₂ b hbB (hreach2 b hrb); (hex j b hbj hrb).elim⟩
    have hpiece : ∀ j, (∃ b ∈ P t₁ j, ¬H₂.Reachable t₁.val b) →
        ∃ a ∈ P t₁ j, H₁.Reachable t₂.val a :=
      fun j ⟨b, hbj, hnr⟩ ↦ by
        obtain ⟨p⟩ := hPreach t₁ j b hbj
        have ht₂ : t₂.val ∈ p.bypass.support := by_contra fun ht ↦
          hnr (walk_reachable_closeVertex_of_notMem p.bypass ht)
        exact ⟨b, hbj, walk_reachable_closeVertex_of_notMem (p.bypass.dropUntil t₂.val ht₂)
          fun h ↦ hne (Subtype.ext <| path_takeUntil_dropUntil_inter p.bypass_isPath ht₂
            (Walk.start_mem_support _) h)⟩
    obtain ⟨d₁, hd₁⟩ : ∃ d₁ : Fin 3, ∀ j, j ≠ d₁ → ∀ b ∈ P t₁ j, H₂.Reachable t₁.val b := by
      by_cases hex : ∃ d₁, ∃ b ∈ P t₁ d₁, ¬H₂.Reachable t₁.val b
      · obtain ⟨d₁, hbad⟩ := hex; obtain ⟨a₀, ha₀, hr₀⟩ := hpiece d₁ hbad
        refine ⟨d₁, fun j hj b hbj ↦ by_contra fun hnr ↦ ?_⟩
        obtain ⟨aj, haj, hrj⟩ := hpiece j ⟨b, hbj, hnr⟩
        exact hPsep t₁ d₁ j (Ne.symm hj) a₀ ha₀ aj haj (hr₀.symm.trans hrj)
      · push Not at hex; exact ⟨0, fun j _ b hbj ↦ hex j b hbj⟩
    exact ⟨d₁, d₂, fun j hj b hbj ↦ hd₂ b (hPsub t₁ j hbj) (hd₁ j hj b hbj)⟩
  · exact Or.inl fun i j ↦ Finset.disjoint_left.mpr fun x hxi hxj ↦
      hr12 ((hPreach t₁ i x hxi).trans (hPreach t₂ j x hxj).symm)

private lemma bondMeasure_trifurcation_zero_eq_zero {d : ℕ} (p : unitInterval) :
    ((LatG d).bondMeasure p) {ω | IsTrifurcation ω 0} = 0 := by
  let μ := (LatG d).bondMeasure p; let q : ℝ := μ.real {ω | IsTrifurcation ω 0}
  have hcardB : ∀ L : ℕ, (ballL d L).card = (2 * L + 1) ^ d := fun L ↦ by
    rw [ballL, intLInfBall_def, Fintype.card_piFinset]
    simp only [Pi.zero_apply, zero_sub, zero_add, Int.card_Icc, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]; congr 1; omega
  have hshift_eq : ∀ x, μ {ω | IsTrifurcation ω x} = μ {ω | IsTrifurcation ω 0} := fun x ↦ by
    have hpre : intLatticeBondShift d x ⁻¹' {ω | IsTrifurcation ω 0} = {ω | IsTrifurcation ω x} :=
      Set.ext fun ω ↦ by simp [isTrifurcation_shift]
    rw [← hpre, (measurePreserving_intLatticeBondShift d x p).measure_preimage
      (measurableSet_isTrifurcation d 0).nullMeasurableSet]
  have hbound : ∀ L : ℕ, 1 + q ≤ (1 + 2 / (2 * (L : ℝ) + 1)) ^ d := fun L ↦ by
    let B := ballL d L
    let ind (x : Fin d → ℤ) : LatΩ d → ℝ≥0∞ := ({ω | IsTrifurcation ω x}).indicator 1
    have hmeas : ∀ x ∈ B, Measurable (ind x) := fun x _ ↦
      measurable_const.indicator (measurableSet_isTrifurcation d x)
    have hsum : ∑ x ∈ B, ∫⁻ ω, ind x ω ∂μ = ((2 * L + 1) ^ d : ℕ) * μ {ω | IsTrifurcation ω 0} := by
      rw [Finset.sum_congr rfl fun x _ ↦
            (lintegral_indicator_one (measurableSet_isTrifurcation d x)).trans (hshift_eq x),
          Finset.sum_const, nsmul_eq_mul, hcardB]
    have hlint : ((2 * L + 1) ^ d : ℕ) * μ {ω | IsTrifurcation ω 0} ≤
        ((sphL d (L + 1)).card : ℝ≥0∞) := by
      rw [← hsum, ← lintegral_finsetSum B hmeas]
      calc ∫⁻ ω, ∑ x ∈ B, ind x ω ∂μ ≤ ∫⁻ _ω, ((sphL d (L + 1)).card : ℝ≥0∞) ∂μ := by
            refine lintegral_mono fun ω ↦ ?_; classical
            let T := B.filter fun x ↦ IsTrifurcation ω x
            rw [show ∑ x ∈ B, ind x ω = (T.card : ℝ≥0∞) by
              rw [Finset.card_filter, Nat.cast_sum]
              exact Finset.sum_congr rfl fun x _ ↦ by
                by_cases hx : IsTrifurcation ω x <;> simp [ind, hx]]
            exact_mod_cast card_trifurcations_le_boundary ω L T
              (fun t ht ↦ (Finset.mem_filter.mp ht).1) (fun t ht ↦ (Finset.mem_filter.mp ht).2)
        _ = _ := by simp
    have hsphere : (sphL d (L + 1)).card ≤ (2 * L + 3) ^ d - (2 * L + 1) ^ d := by
      classical
      calc (sphL d (L + 1)).card ≤ (ballL d (L + 1) \ ballL d L).card :=
            Finset.card_le_card fun x hx ↦ by
              rw [mem_intLInfSphere] at hx
              rw [Finset.mem_sdiff, mem_intLInfBall, mem_intLInfBall]; omega
        _ = (ballL d (L + 1)).card - (ballL d L).card :=
            Finset.card_sdiff_of_subset fun x hx ↦ by rw [mem_intLInfBall] at hx ⊢; omega
        _ = (2 * L + 3) ^ d - (2 * L + 1) ^ d := by rw [hcardB, hcardB]; rfl
    have hreal := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hlint
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at hreal
    have hle_sub : ((2 * L + 1 : ℕ) ^ d : ℝ) * q ≤ ((2 * L + 3) ^ d - (2 * L + 1) ^ d : ℕ) :=
      (show ((2 * L + 1 : ℕ) ^ d : ℝ) * q ≤ _ by simpa [q, measureReal_def] using hreal).trans
        (by exact_mod_cast hsphere)
    rw [Nat.cast_sub (Nat.pow_le_pow_left (by omega) d)] at hle_sub; push_cast at hle_sub
    have hpos : (0 : ℝ) < (2 * (L : ℝ) + 1) ^ d := by positivity
    have hne : (2 * (L : ℝ) + 1) ≠ 0 := by positivity
    calc 1 + q ≤ (2 * (L : ℝ) + 3) ^ d / (2 * (L : ℝ) + 1) ^ d :=
          (le_div_iff₀ hpos).mpr (by linarith)
      _ = ((2 * (L : ℝ) + 3) / (2 * (L : ℝ) + 1)) ^ d := (div_pow _ _ _).symm
      _ = (1 + 2 / (2 * (L : ℝ) + 1)) ^ d := by congr 1; field_simp; ring
  have htend : Filter.Tendsto (fun L : ℕ ↦ (1 + 2 / (2 * (L : ℝ) + 1)) ^ d) Filter.atTop
      (nhds ((1 + 0) ^ d)) := (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
    (Filter.tendsto_atTop_add_const_right _ 1
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))))).pow d
  have hle1 : 1 + q ≤ 1 := by
    simpa only [add_zero, one_pow] using ge_of_tendsto htend (Filter.Eventually.of_forall hbound)
  have htr : (μ {ω | IsTrifurcation ω 0}).toReal = 0 := by
    simpa [q, measureReal_def] using le_antisymm (by linarith) measureReal_nonneg
  exact (ENNReal.toReal_eq_zero_iff _).mp htr |>.resolve_right (measure_ne_top _ _)

private lemma exists_three_exit_edges {d L : ℕ} {ω : LatΩ d} {f : Fin 3 → Fin d → ℤ}
    (hfB : ∀ i, f i ∈ ballL d L) (hinf : ∀ i, (clG ω (f i)).Infinite)
    (hpair : Pairwise fun i j ↦ ¬(openG ω).Reachable (f i) (f j)) :
    let B := ballL d L; let S : Set (LatE d) := incidentEdgeFinset B
    let ω₀ := (splitSetMeasurableEquiv S).symm (fun _ ↦ false, (Sᶜ : Set _).domRestrict ω)
    ∃ v u : Fin 3 → Fin d → ℤ, (∀ i, v i ∈ B) ∧ (∀ i, u i ∉ B) ∧ (∀ i, (LatG d).Adj (v i) (u i)) ∧
      (∀ i, (clG ω₀ (u i)).Infinite) ∧ Pairwise fun i j ↦ ¬(openG ω₀).Reachable (u i) (u j) := by
  intro B S ω₀
  have hle₀ : ω₀ ≤ ω := fun e ↦ by
    by_cases he : e ∈ S <;> simp [ω₀, splitSetMeasurableEquiv_symm_apply_of_mem,
      splitSetMeasurableEquiv_symm_apply_of_notMem, he]
  have hagree₀ : ∀ e ∉ S, ω₀ e = ω e := fun e he ↦ by
    simp [ω₀, splitSetMeasurableEquiv_symm_apply_of_notMem _ _ he]
  have hlast : ∀ {a b}, (openG ω).Walk a b → a ∉ B → b ∈ B → ∃ v u, v ∈ B ∧ u ∉ B ∧
      (LatG d).Adj v u ∧ (openG ω₀).Reachable a u ∧ (openG ω).Reachable b u := by
    intro a b q; induction q with
    | nil => intro ha hb; exact (ha hb).elim
    | @cons x z _ hadj rest ih =>
      intro ha hb; by_cases hzB : z ∈ B
      · exact ⟨z, x, hzB, ha, hadj.1.symm, Reachable.refl x,
          (Walk.cons hadj rest).reverse.reachable⟩
      · obtain ⟨v, u, hvB, huB, hvu, hrz, hrf⟩ := ih hzB hb
        have henotS : (⟨s(x, z), (LatG d).mem_edgeSet.mpr hadj.1⟩ : LatE d) ∉ S := fun h ↦ by
          obtain ⟨_, hcB, hcxz⟩ := mem_incidentEdgeFinset.mp (Finset.mem_coe.mp h)
          rcases Sym2.mem_iff.mp hcxz with rfl | rfl <;> contradiction
        exact ⟨v, u, hvB, huB, hvu,
          (show (openG ω₀).Adj x z from ⟨hadj.1, hagree₀ _ henotS ▸ hadj.2⟩).reachable.trans hrz,
          hrf⟩
  have hex : ∀ i : Fin 3, ∃ v u, v ∈ B ∧ u ∉ B ∧ (LatG d).Adj v u ∧
      (clG ω₀ u).Infinite ∧ (openG ω).Reachable (f i) u := fun i ↦ by
    obtain ⟨y, hyinf, ⟨p⟩⟩ := exists_inf_cluster_of_agree_compl hagree₀ (hinf i)
    have hy_notB : y ∉ B := fun hyB ↦ hyinf <| (Set.finite_singleton y).subset fun _ ⟨w⟩ ↦ by
      cases w with
      | nil => exact Set.mem_singleton y
      | @cons _ b _ hadj _ =>
        have heS : (⟨s(y, b), (LatG d).mem_edgeSet.mpr hadj.1⟩ : LatE d) ∈ S :=
          Finset.mem_coe.mpr (mem_incidentEdgeFinset.mpr ⟨y, hyB, Sym2.mem_mk_left y b⟩)
        exact (Bool.false_ne_true
          ((splitSetMeasurableEquiv_symm_apply_of_mem S _ heS).symm.trans hadj.2)).elim
    obtain ⟨v, u, hvB, huB, hvu, hyu, hfu⟩ := hlast p.reverse hy_notB (hfB i)
    exact ⟨v, u, hvB, huB, hvu, hyinf.mono fun _ hz ↦ hyu.symm.trans hz, hfu⟩
  choose v u hvB huB hvu huinf hfu using hex
  exact ⟨v, u, hvB, huB, hvu, huinf, fun i j hij hr ↦ hpair hij <| (hfu i).trans <|
    (Reachable.mono ((LatG d).bondOpenGraph_mono hle₀) hr).trans (hfu j).symm⟩

private lemma exists_three_branch_tree {d L : ℕ} {v u : Fin 3 → Fin d → ℤ}
    (hvB : ∀ i, v i ∈ ballL d L) (huB : ∀ i, u i ∉ ballL d L)
    (hvu : ∀ i, (LatG d).Adj (v i) (u i)) :
    let B := ballL d L
    ∃ (z : Fin d → ℤ) (br : ∀ i : Fin 3, (LatG d).Walk z (u i)),
      z ∈ B ∧ (∀ i, (br i).IsPath) ∧ (∀ i, ∀ x ∈ (br i).support.dropLast, x ∈ B) ∧
      (∀ i x, x ∈ (br i).support → x ∈ B ∨ x = u i) ∧
      (∀ {i j : Fin 3}, i ≠ j → ∀ x ∈ (br i).support, x ∈ (br j).support →
        x ≠ u i → x ≠ u j → x = z) := by
  classical
  intro B; obtain ⟨w01, hw01⟩ := exists_walk_in_intLInfBall (hvB 0) (hvB 1); let P := w01.bypass
  have hP_B : ∀ x ∈ P.support, x ∈ B := fun x hx ↦ hw01 x (w01.support_bypass_subset_support hx)
  have hhit : ∀ {a b} (q : (LatG d).Walk a b), b ∈ P.support → (∀ x ∈ q.support, x ∈ B) →
      ∃ (z : Fin d → ℤ) (q' : (LatG d).Walk a z), z ∈ P.support ∧ q'.IsPath ∧
        (∀ x ∈ q'.support, x ∈ B) ∧ (∀ x ∈ q'.support, x ∈ P.support → x = z) := by
    intro a b q; induction q with
    | @nil u => exact fun hb hqB ↦ ⟨u, .nil, hb, .nil, hqB, fun _ hx _ ↦ List.mem_singleton.mp hx⟩
    | @cons x y _ hadj rest ih =>
      intro hb hqB; by_cases hxP : x ∈ P.support
      · exact ⟨x, .nil, hxP, .nil, fun c hc ↦ hqB c (by simp [List.mem_singleton.mp hc]),
          fun _ hc _ ↦ List.mem_singleton.mp hc⟩
      · obtain ⟨z, q', hzP, hqp, hq'B, hqo⟩ := ih hb fun c hc ↦ hqB c (List.mem_cons_of_mem x hc)
        by_cases hxq' : x ∈ q'.support
        · have hsub := Walk.support_dropUntil_subset_support q' hxq'
          exact ⟨z, q'.dropUntil x hxq', hzP, hqp.dropUntil hxq', fun c hc ↦ hq'B c (hsub hc),
            fun c hc hcP ↦ hqo c (hsub hc) hcP⟩
        · exact ⟨z, .cons hadj q', hzP, (Walk.cons_isPath_iff hadj q').mpr ⟨hqp, hxq'⟩,
            fun c hc ↦ (List.mem_cons.mp hc).elim (· ▸ hqB x (Walk.start_mem_support _)) (hq'B c),
            fun c hc hcP ↦ (List.mem_cons.mp hc).elim (fun h ↦ (hxP (h ▸ hcP)).elim) (hqo c · hcP)⟩
  obtain ⟨w20, hw20⟩ := exists_walk_in_intLInfBall (hvB 2) (hvB 0)
  obtain ⟨z, Q, hzP, hQ_path, hQ_B, hQ_only⟩ := hhit w20 P.start_mem_support hw20
  let arm : ∀ i : Fin 3, (LatG d).Walk z (v i)
    | ⟨0, _⟩ => (P.takeUntil z hzP).reverse | ⟨1, _⟩ => P.dropUntil z hzP | ⟨2, _⟩ => Q.reverse
  have harm_path : ∀ i, (arm i).IsPath := fun i ↦ by
    fin_cases i <;> [exact (w01.bypass_isPath.takeUntil hzP).reverse;
      exact w01.bypass_isPath.dropUntil hzP; exact hQ_path.reverse]
  have harm_B : ∀ i x, x ∈ (arm i).support → x ∈ B := fun i x hx ↦ by
    fin_cases i
    · exact hP_B x (P.support_takeUntil_subset_support hzP (by simpa [arm] using hx))
    · exact hP_B x (P.support_dropUntil_subset_support hzP hx)
    · exact hQ_B x (by simpa [arm] using hx)
  let br (i : Fin 3) : (LatG d).Walk z (u i) := (arm i).concat (hvu i)
  refine ⟨z, br, hP_B z hzP, fun i ↦ (harm_path i).concat (fun h ↦ huB i (harm_B i _ h)) _,
    fun i x hx ↦ harm_B i x (by simpa [br, Walk.support_concat, List.dropLast_concat] using hx),
    fun i x hx ↦ ((by simpa [br, Walk.support_concat] using hx :
      x ∈ (arm i).support ∨ x = u i)).imp (harm_B i x) id, fun {i j} hij x hi hj hxi hxj ↦ ?_⟩
  have hi' : x ∈ (arm i).support :=
    (by simpa [br, Walk.support_concat] using hi : x ∈ (arm i).support ∨ x = u i).resolve_right hxi
  have hj' : x ∈ (arm j).support :=
    (by simpa [br, Walk.support_concat] using hj : x ∈ (arm j).support ∨ x = u j).resolve_right hxj
  fin_cases i <;> fin_cases j <;> simp only [arm, Walk.support_reverse, List.mem_reverse] at hi' hj'
    <;> first
      | exact (hij rfl).elim
      | exact path_takeUntil_dropUntil_inter w01.bypass_isPath hzP hi' hj'
      | exact path_takeUntil_dropUntil_inter w01.bypass_isPath hzP hj' hi'
      | exact hQ_only x hj' (P.support_takeUntil_subset_support hzP hi')
      | exact hQ_only x hj' (P.support_dropUntil_subset_support hzP hi')
      | exact hQ_only x hi' (P.support_takeUntil_subset_support hzP hj')
      | exact hQ_only x hi' (P.support_dropUntil_subset_support hzP hj')

private lemma exists_trifurcation_override_of_three_clusters {d L : ℕ} {ω : LatΩ d}
    {f : Fin 3 → Fin d → ℤ} (hfB : ∀ i, f i ∈ ballL d L) (hinf : ∀ i, (clG ω (f i)).Infinite)
    (hpair : Pairwise fun i j ↦ ¬(openG ω).Reachable (f i) (f j)) :
    let S : Set (LatE d) := incidentEdgeFinset (ballL d L)
    ∃ (η : ↥S → Bool) (z : Fin d → ℤ), z ∈ ballL d L ∧
      IsTrifurcation ((splitSetMeasurableEquiv S).symm (η, (Sᶜ : Set _).domRestrict ω)) z := by
  classical
  intro S; let B := ballL d L
  let ω₀ := (splitSetMeasurableEquiv S).symm (fun _ ↦ false, (Sᶜ : Set _).domRestrict ω)
  obtain ⟨v, u, hvB, huB, hvu, huinf, hu_pair⟩ := exists_three_exit_edges hfB hinf hpair
  have hu_inj : Function.Injective u := fun _ _ hij ↦
    by_contra fun hne ↦ hu_pair hne (hij ▸ Reachable.refl _)
  have hnotB_ω₀ : ∀ {a b}, (openG ω₀).Reachable a b → a ∉ B → b ∉ B := by
    rintro a b ⟨w⟩; induction w with
    | nil => exact id
    | @cons x y _ hadj _ ih =>
      intro _; refine ih fun hy ↦ ?_
      have heS : (⟨s(x, y), (LatG d).mem_edgeSet.mpr hadj.1⟩ : LatE d) ∈ S :=
        Finset.mem_coe.mpr (mem_incidentEdgeFinset.mpr ⟨y, hy, Sym2.mem_mk_right x y⟩)
      exact Bool.false_ne_true
        ((splitSetMeasurableEquiv_symm_apply_of_mem S _ heS).symm.trans hadj.2)
  obtain ⟨z, br, hzB, hbr_path, hdl, hbr_supp, hbr_inter⟩ := exists_three_branch_tree hvB huB hvu
  let η : ↥S → Bool := fun e ↦ decide (∃ i : Fin 3, e.val.val ∈ (br i).edges)
  let ω' := (splitSetMeasurableEquiv S).symm (η, (Sᶜ : Set _).domRestrict ω)
  refine ⟨η, z, hzB, ?_⟩
  have hdecomp : ∀ i : Fin 3, ∃ (wi : Fin d → ℤ) (hadj : (LatG d).Adj z wi)
      (tail : (LatG d).Walk wi (u i)), br i = Walk.cons hadj tail := fun i ↦ by
    cases h : br i with
    | nil => exact (huB i hzB).elim | cons hadj tail => exact ⟨_, hadj, tail, rfl⟩
  choose w hadj tail hbr_eq using hdecomp
  have hedgeS : ∀ {a b} (w : (LatG d).Walk a b), (∀ x ∈ w.support.dropLast, x ∈ B) →
      ∀ {e} (he : e ∈ w.edges), (⟨e, w.edges_subset_edgeSet he⟩ : LatE d) ∈ S := by
    intro a b w hdl' e he; rw [Finset.mem_coe, mem_incidentEdgeFinset]; induction w with
    | nil => simp at he
    | @cons x y _ _ rest ih =>
      have hdl'' : ∀ c ∈ x :: rest.support.dropLast, c ∈ B := fun c hc ↦
        hdl' c (by rwa [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil rest)])
      rcases List.mem_cons.mp he with rfl | hrest
      · exact ⟨x, hdl'' x List.mem_cons_self, Sym2.mem_mk_left x y⟩
      · exact ih (fun c hc ↦ hdl'' c (List.mem_cons_of_mem x hc)) hrest
  have hopen : ∀ i, ∀ e ∈ (br i).edges, e ∈ (openG ω').edgeSet := by
    intro i e he; have heG := (br i).edges_subset_edgeSet he; have heS := hedgeS (br i) (hdl i) he
    refine (LatG d).bondOpenGraph_edgeSet ω' ▸ ⟨heG, ?_⟩
    rw [show ω' ⟨e, heG⟩ = η ⟨⟨e, heG⟩, heS⟩ from splitSetMeasurableEquiv_symm_apply_of_mem _ _ heS]
    exact decide_eq_true ⟨i, he⟩
  have hle_cl : ω₀ ≤ closeVertex ω' z := fun e ↦ by
    by_cases he : e ∈ S
    · simp [ω₀, splitSetMeasurableEquiv_symm_apply_of_mem _ _ he]
    · have hzn : z ∉ e.val := fun hz ↦
        he (Finset.mem_coe.mpr (mem_incidentEdgeFinset.mpr ⟨z, hzB, hz⟩))
      simp [closeVertex, hzn, ω₀, ω', splitSetMeasurableEquiv_symm_apply_of_notMem _ _ he]
  have htail_open : ∀ i, (openG (closeVertex ω' z)).Reachable (w i) (u i) := fun i ↦ by
    have hzn := ((Walk.cons_isPath_iff (hadj i) (tail i)).mp (hbr_eq i ▸ hbr_path i)).2
    refine ⟨(tail i).transfer _ fun e he ↦ ?_⟩
    have he' := (LatG d).bondOpenGraph_edgeSet ω' ▸ hopen i e (hbr_eq i ▸ List.mem_cons_of_mem _ he)
    obtain ⟨a, b, rfl, ha, hb⟩ : ∃ a b, e = s(a, b) ∧ a ∈ (tail i).support ∧ b ∈ (tail i).support :=
      Sym2.ind (fun a b h ↦ ⟨a, b, rfl, (tail i).fst_mem_support_of_mem_edges h,
        (tail i).snd_mem_support_of_mem_edges h⟩) e he
    exact (mem_edgeSet ..).mpr <| (closeVertex_adj ω' z a b).mpr
      ⟨⟨(LatG d).mem_edgeSet.mp he'.1, he'.2⟩, fun h ↦ hzn (h ▸ ha), fun h ↦ hzn (h ▸ hb)⟩
  let C (i : Fin 3) : Set (Fin d → ℤ) :=
    {x | x ∈ (tail i).support} ∪ {x | (openG ω₀).Reachable (u i) x}
  have htail_sub : ∀ i x, x ∈ (tail i).support → x ≠ z ∧ (x ∈ B ∨ x = u i) := fun i x hx ↦
    ⟨fun h ↦ ((Walk.cons_isPath_iff (hadj i) (tail i)).mp (hbr_eq i ▸ hbr_path i)).2 (h ▸ hx),
      hbr_supp i x (hbr_eq i ▸ List.mem_cons_of_mem z hx)⟩
  have hC_disj : Pairwise fun i j : Fin 3 ↦ Disjoint (C i) (C j) := fun i j hij ↦
    Set.disjoint_left.mpr fun x hxi hxj ↦ by
      rcases hxi with hti | hri <;> rcases hxj with htj | hrj
      · obtain ⟨hxz, hi | hiu⟩ := htail_sub i x hti <;> obtain ⟨_, hj | hju⟩ := htail_sub j x htj
        · exact hxz (hbr_inter hij x (hbr_eq i ▸ List.mem_cons_of_mem z hti)
            (hbr_eq j ▸ List.mem_cons_of_mem z htj) (fun h ↦ huB i (h ▸ hi))
            (fun h ↦ huB j (h ▸ hj)))
        · exact huB j (hju ▸ hi)
        · exact huB i (hiu ▸ hj)
        · exact hij (hu_inj (hiu.symm.trans hju))
      · exact ((htail_sub i x hti).2).elim (hnotB_ω₀ hrj (huB j))
          (fun h ↦ hu_pair hij (h ▸ hrj.symm))
      · exact ((htail_sub j x htj).2).elim (hnotB_ω₀ hri (huB i)) (fun h ↦ hu_pair hij (h ▸ hri))
      · exact hu_pair hij (hri.trans hrj.symm)
  have hC_reach : ∀ (i : Fin 3) {a b},
      (openG (closeVertex ω' z)).Reachable a b → a ∈ C i → b ∈ C i := by
    intro i a b ⟨wp⟩; induction wp with
    | nil => exact id
    | @cons a b _ hadj' _ ih =>
      intro ha; refine ih ?_
      obtain ⟨⟨hab, hop⟩, haz, hbz⟩ := (closeVertex_adj ω' z a b).mp hadj'
      have heG := (LatG d).mem_edgeSet.mpr hab
      by_cases heS : (⟨s(a, b), heG⟩ : LatE d) ∈ S
      · obtain ⟨k, hk⟩ := of_decide_eq_true <|
          (splitSetMeasurableEquiv_symm_apply_of_mem S _ heS).symm.trans hop
        rw [hbr_eq k] at hk; rcases List.mem_cons.mp hk with heq | hm'
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> contradiction
        · have hki : k = i := by_contra fun hne ↦ Set.disjoint_left.mp (hC_disj hne)
            (Or.inl ((tail k).fst_mem_support_of_mem_edges hm')) ha
          exact Or.inl (hki ▸ (tail k).snd_mem_support_of_mem_edges hm')
      · have ha_notB : a ∉ B := fun haB ↦
          heS (Finset.mem_coe.mpr (mem_incidentEdgeFinset.mpr ⟨a, haB, Sym2.mem_mk_left a b⟩))
        have hstep₀ : (openG ω₀).Adj a b := ⟨hab, by
          rw [show ω₀ ⟨s(a, b), heG⟩ = ω ⟨s(a, b), heG⟩ from
                splitSetMeasurableEquiv_symm_apply_of_notMem S _ heS,
              ← show ω' ⟨s(a, b), heG⟩ = ω ⟨s(a, b), heG⟩ from
                splitSetMeasurableEquiv_symm_apply_of_notMem S _ heS]
          exact hop⟩
        exact Or.inr <| (ha.elim (fun hta ↦ ((htail_sub i a hta).2).elim (fun h ↦ (ha_notB h).elim)
          (· ▸ Reachable.refl _)) id).trans hstep₀.reachable
  refine ⟨w, fun i ↦ (openG ω').mem_edgeSet.mp (hopen i s(z, w i) (hbr_eq i ▸ List.mem_cons_self)),
    fun i ↦ ((huinf i).mono ((LatG d).bondCluster_mono (u i) hle_cl)).mono
      fun _ hx ↦ (htail_open i).trans hx,
    fun i j hij hr ↦ Set.disjoint_left.mp (hC_disj hij)
      (hC_reach i hr (Or.inl (Walk.start_mem_support _))) (Or.inl (Walk.start_mem_support _))⟩

private lemma not_numInfBondClusters_eq_top {d : ℕ} {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hae : numInfBondClusters d =ᵐ[(LatG d).bondMeasure p] Function.const _ (⊤ : ℕ∞)) : False := by
  classical
  let μ := (LatG d).bondMeasure p
  have hge3 : 0 < μ {ω | ((3 : ℕ) : ℕ∞) ≤ numInfBondClusters d ω} := by
    have h1 : μ {ω | ((3 : ℕ) : ℕ∞) ≤ numInfBondClusters d ω} = 1 :=
      (prob_compl_eq_zero_iff (measurableSet_numInfBondClusters_ge d 3)).mp <|
        measure_mono_null (show _ ⊆ {ω | ¬(numInfBondClusters d ω = ⊤)} from
          fun ω hω heq ↦ hω (show ((3 : ℕ) : ℕ∞) ≤ numInfBondClusters d ω by
            rw [heq]; exact le_top)) (ae_iff.mp hae)
    rw [h1]; exact zero_lt_one
  obtain ⟨L, hLpos⟩ := exists_ball_hits_k_clusters (d := d) (p := p) (k := 3) hge3
  let B := ballL d L; let E_L := incidentEdgeFinset B; let S : Set (LatE d) := E_L
  let A : Set (LatΩ d) := {ω | ∃ f : Fin 3 → Fin d → ℤ, (∀ i, f i ∈ B) ∧
    (∀ i, (clG ω (f i)).Infinite) ∧ Pairwise fun i j ↦ ¬(openG ω).Reachable (f i) (f j)}
  let F_pair (η : ↥S → Bool) (z : Fin d → ℤ) : Set (LatΩ d) :=
    {ω ∈ A | IsTrifurcation ((splitSetMeasurableEquiv S).symm (η, (Sᶜ : Set _).domRestrict ω)) z}
  obtain ⟨η, z, _, hFpos⟩ : ∃ (η : ↥S → Bool) (z : Fin d → ℤ), z ∈ B ∧ 0 < μ (F_pair η z) := by
    by_contra! hall
    refine hLpos.ne' <| measure_mono_null (s := A)
      (t := ⋃ (η : ↥S → Bool) (z : Fin d → ℤ), if z ∈ B then F_pair η z else ∅)
      (fun ω ⟨f, hfB, hinf, hpair⟩ ↦ by
        obtain ⟨η, z, hzB, htrif⟩ := exists_trifurcation_override_of_three_clusters hfB hinf hpair
        exact Set.mem_iUnion.mpr ⟨η, Set.mem_iUnion.mpr ⟨z, by
          rw [ite_eq_left hzB]; exact ⟨⟨f, hfB, hinf, hpair⟩, htrif⟩⟩⟩)
      (measure_iUnion_null fun η ↦ measure_iUnion_null fun z ↦ by
        split_ifs with hz <;> [exact le_antisymm (hall η z hz) bot_le; exact measure_empty])
  have htrif_pos := bondMeasure_pos_of_finset_override hp0 hp1 E_L η
    (measurableSet_isTrifurcation d z) hFpos fun _ hω ↦ hω.2
  have hpre : intLatticeBondShift d z ⁻¹' {ω | IsTrifurcation ω 0} = {ω | IsTrifurcation ω z} :=
    Set.ext fun ω ↦ by simp [isTrifurcation_shift]
  exact htrif_pos.ne' <| by
    rw [← hpre, (measurePreserving_intLatticeBondShift d z p).measure_preimage
      (measurableSet_isTrifurcation d 0).nullMeasurableSet]
    exact bondMeasure_trifurcation_zero_eq_zero p

end BurtonKeaneHelpers

section BurtonKeaneMain

/-- At $p = 0$, the unique infinite open cluster event has probability $0$ on
`intLatticeGraph d`. -/
@[simp]
theorem bondMeasure_zero_uniqueInfBondClusterEvent (d : ℕ) :
    (intLatticeGraph d).bondMeasure 0 (intLatticeGraph d).uniqueInfBondClusterEvent = 0 := by
  rw [bondMeasure_def, bernoulliHomMeasure_zero,
    Measure.dirac_apply' _ (intLatticeGraph d).measurableSet_uniqueInfBondClusterEvent]
  have hnot : (fun _ : (intLatticeGraph d).edgeSet ↦ false) ∉
      (intLatticeGraph d).uniqueInfBondClusterEvent := fun ⟨⟨v, hv⟩, _⟩ ↦
    hv ((Set.finite_singleton v).subset fun _ hu ↦ by
      rw [mem_bondCluster, bondOpenGraph_false, reachable_bot] at hu; exact hu.symm)
  simp [hnot]

/-- At $p = 1$ and $d \ge 1$, the unique infinite open cluster event has probability $1$. -/
theorem bondMeasure_one_uniqueInfBondClusterEvent {d : ℕ} (hd : 1 ≤ d) :
    (intLatticeGraph d).bondMeasure 1 (intLatticeGraph d).uniqueInfBondClusterEvent = 1 := by
  rw [bondMeasure_def, bernoulliHomMeasure_one,
    Measure.dirac_apply' _ (intLatticeGraph d).measurableSet_uniqueInfBondClusterEvent]
  have hmem : (fun _ : (intLatticeGraph d).edgeSet ↦ true) ∈
      (intLatticeGraph d).uniqueInfBondClusterEvent :=
    ⟨⟨0, by
      rw [bondCluster_def, bondOpenGraph_true]
      exact (Set.infinite_univ_iff.mpr <| Infinite.of_injective
        (fun n : ℕ ↦ intAxisPoint d ⟨0, by omega⟩ (n : ℤ)) fun m n h ↦ by
          exact_mod_cast (by simpa only [intAxisPoint_apply_self] using congrFun h ⟨0, by omega⟩ :
            (m : ℤ) = (n : ℤ))).mono fun u _ ↦ connected_intLatticeGraph d 0 u⟩,
     fun u v _ _ ↦ by rw [bondOpenGraph_true]; exact connected_intLatticeGraph d u v⟩
  simp [hmem]

/-- **Burton–Keane Uniqueness Theorem**: for every dimension $d \ge 2$ and every supercritical
parameter $p \in [0, 1]$ with $0 < \theta_{\mathbb{Z}^d}^{\mathrm{bond}}(p, 0)$, there exists
almost surely a unique infinite open bond cluster on `intLatticeGraph d`. -/
theorem bondMeasure_uniqueInfBondClusterEvent_eq_one {d : ℕ} (hd : 2 ≤ d) {p : unitInterval}
    (hθ : 0 < (intLatticeGraph d).bondTheta p 0) :
    (intLatticeGraph d).bondMeasure p (intLatticeGraph d).uniqueInfBondClusterEvent = 1 := by
  let e₀ : Fin d → ℤ := intAxisPoint d ⟨0, by omega⟩ 1
  have he₀ : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congrFun h ⟨0, by omega⟩
  have hp0 : 0 < (p : ℝ) := by
    by_contra hp; have : p = 0 := Subtype.ext (le_antisymm (not_lt.mp hp) p.property.1); subst this
    simp at hθ
  by_cases hp1 : (p : ℝ) = 1
  · exact (Subtype.ext hp1 : p = 1) ▸ bondMeasure_one_uniqueInfBondClusterEvent (by omega)
  obtain ⟨c, hc⟩ := ae_eq_const_enat_of_intLatticeBondShift_invariant he₀ p
    (measurable_numInfBondClusters d) (numInfBondClusters_shift d e₀)
  have hc1 : c = 1 := by
    cases c with
    | top => exact (not_numInfBondClusters_eq_top hp0 (lt_of_le_of_ne p.property.2 hp1) hc).elim
    | coe k => match k with
      | 0 =>
        have hglob0 : (LatG d).bondMeasure p (LatG d).bondGlobalInfEvent = 0 :=
          measure_mono_null (show (LatG d).bondGlobalInfEvent ⊆
            {ω | ¬(numInfBondClusters d ω = (0 : ℕ∞))} from fun ω ⟨v, hv⟩ h0 ↦
              (by decide : ¬(((1 : ℕ) : ℕ∞) ≤ 0)) <| h0 ▸ (numInfBondClusters_ge_iff ω 1).mpr
                ⟨fun _ ↦ v, fun _ ↦ hv, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩)
            (ae_iff.mp hc)
        have hθ_le : (LatG d).bondTheta p 0 ≤
            ((LatG d).bondMeasure p).real (LatG d).bondGlobalInfEvent :=
          measureReal_mono fun _ hω ↦ ⟨0, hω⟩
        rw [measureReal_def, hglob0, ENNReal.toReal_zero] at hθ_le; linarith
      | 1 => rfl
      | m + 2 => exact (not_numInfBondClusters_eq_finite_ge_two hp0
          (lt_of_le_of_ne p.property.2 hp1) (by omega) hc).elim
  subst hc1
  rw [← prob_compl_eq_zero_iff (intLatticeGraph d).measurableSet_uniqueInfBondClusterEvent]
  refine measure_mono_null (show (intLatticeGraph d).uniqueInfBondClusterEventᶜ ⊆
      {ω | ¬(numInfBondClusters d ω = 1)} from fun ω hω h1 ↦ hω ?_) (ae_iff.mp hc)
  obtain ⟨f, hinf, _⟩ := (numInfBondClusters_ge_iff ω 1).mp (h1 ▸ le_rfl)
  refine ⟨⟨f 0, hinf 0⟩, fun u v hu hv ↦ by_contra fun hnr ↦ ?_⟩
  have h2 : ((2 : ℕ) : ℕ∞) ≤ numInfBondClusters d ω := (numInfBondClusters_ge_iff ω 2).mpr
    ⟨![u, v], fun i ↦ by fin_cases i <;> assumption, fun i j hij hr ↦ by
      fin_cases i <;> fin_cases j <;> first | exact hij rfl | exact hnr hr | exact hnr hr.symm⟩
  rw [h1] at h2; exact (by decide : ¬(((2 : ℕ) : ℕ∞) ≤ 1)) h2

end BurtonKeaneMain

/-! ### Closest point in the unique infinite cluster and conditioned origin measure -/

section ClosestPointAndCondOriginMeasure

/-- Deterministic closest point in the unique infinite open cluster of `ω` to $x \in \mathbb{Z}^d$,
minimizing `intL1Dist x y` with lexicographic tie-breaking (defaulting to $x$ if empty). -/
noncomputable def closestInfClusterPoint (d : ℕ) (ω : (intLatticeGraph d).BondConfig)
    (x : Fin d → ℤ) : Fin d → ℤ := by
  classical
  exact if h : ∃ y, y ∈ (intLatticeGraph d).uniqueInfBondCluster ω then
    let hex : ∃ k : ℕ, ∃ y ∈ intL1Ball x k, y ∈ (intLatticeGraph d).uniqueInfBondCluster ω :=
      let ⟨y, hy⟩ := h; ⟨intL1Dist x y, y, mem_intL1Ball.mpr le_rfl, hy⟩
    let cand := (intL1Ball x (Nat.find hex)).filter (· ∈ (intLatticeGraph d).uniqueInfBondCluster ω)
    have hne : cand.Nonempty :=
      let ⟨y, hyB, hyC⟩ := Nat.find_spec hex; ⟨y, Finset.mem_filter.mpr ⟨hyB, hyC⟩⟩
    ofLex ((cand.image toLex).min' (hne.image toLex))
  else x

private lemma closestInfClusterPoint_spec_aux {d : ℕ} {ω : (intLatticeGraph d).BondConfig}
    (x : Fin d → ℤ) (h : ∃ y, y ∈ (intLatticeGraph d).uniqueInfBondCluster ω) :
    closestInfClusterPoint d ω x ∈ (intLatticeGraph d).uniqueInfBondCluster ω ∧
    (∀ y ∈ (intLatticeGraph d).uniqueInfBondCluster ω,
      intL1Dist x (closestInfClusterPoint d ω x) ≤ intL1Dist x y) ∧
    (∀ y ∈ (intLatticeGraph d).uniqueInfBondCluster ω,
      intL1Dist x y = intL1Dist x (closestInfClusterPoint d ω x) →
      toLex (closestInfClusterPoint d ω x) ≤ toLex y) := by
  classical
  have hex : ∃ k : ℕ, ∃ y ∈ intL1Ball x k, y ∈ (intLatticeGraph d).uniqueInfBondCluster ω :=
    let ⟨y, hy⟩ := h; ⟨intL1Dist x y, y, mem_intL1Ball.mpr le_rfl, hy⟩
  let r := Nat.find hex
  let cand := (intL1Ball x r).filter (· ∈ (intLatticeGraph d).uniqueInfBondCluster ω)
  have hne : cand.Nonempty :=
    let ⟨y, hyB, hyC⟩ := Nat.find_spec hex; ⟨y, Finset.mem_filter.mpr ⟨hyB, hyC⟩⟩
  obtain ⟨z, hz, hz_eq⟩ :=
    Finset.mem_image.mp (Finset.min'_mem (cand.image toLex) (hne.image toLex))
  have hval : closestInfClusterPoint d ω x = z := by
    rw [show closestInfClusterPoint d ω x = ofLex ((cand.image toLex).min' (hne.image toLex)) by
      simp only [closestInfClusterPoint, dite_eq_left h]; rfl, ← hz_eq]; rfl
  rw [hval]
  have hmin_r : ∀ y ∈ (intLatticeGraph d).uniqueInfBondCluster ω, r ≤ intL1Dist x y :=
    fun y hy ↦ Nat.find_min' hex ⟨y, mem_intL1Ball.mpr le_rfl, hy⟩
  have hz_dist : intL1Dist x z = r := le_antisymm
    (mem_intL1Ball.mp (Finset.mem_filter.mp hz).1) (hmin_r z (Finset.mem_filter.mp hz).2)
  refine ⟨(Finset.mem_filter.mp hz).2, fun y hy ↦ hz_dist.symm ▸ hmin_r y hy, fun y hy hdist ↦ ?_⟩
  simpa only [hz_eq] using Finset.min'_le (cand.image toLex) (toLex y)
    (Finset.mem_image_of_mem toLex
      (Finset.mem_filter.mpr ⟨mem_intL1Ball.mpr (hdist.trans hz_dist).le, hy⟩))

/-- On `uniqueInfBondClusterEvent`, `closestInfClusterPoint d ω x` lies in
`uniqueInfBondCluster`. -/
theorem closestInfClusterPoint_mem {d : ℕ} {ω : (intLatticeGraph d).BondConfig}
    (h : ω ∈ (intLatticeGraph d).uniqueInfBondClusterEvent) (x : Fin d → ℤ) :
    closestInfClusterPoint d ω x ∈ (intLatticeGraph d).uniqueInfBondCluster ω :=
  (closestInfClusterPoint_spec_aux x h.1).1

/-- Whenever $x$ lies in `uniqueInfBondCluster`, `closestInfClusterPoint d ω x = x`. -/
theorem closestInfClusterPoint_eq_self {d : ℕ} {ω : (intLatticeGraph d).BondConfig}
    {x : Fin d → ℤ} (hx : x ∈ (intLatticeGraph d).uniqueInfBondCluster ω) :
    closestInfClusterPoint d ω x = x := by
  have hle := (closestInfClusterPoint_spec_aux x ⟨x, hx⟩).2.1 x hx
  rw [intL1Dist_self, Nat.le_zero, intL1Dist_eq_zero_iff] at hle; exact hle.symm

/-- `closestInfClusterPoint d ω x` minimizes $\ell_1$ distance to $x$ over
`uniqueInfBondCluster`. -/
theorem closestInfClusterPoint_dist_le {d : ℕ} {ω : (intLatticeGraph d).BondConfig}
    {x y : Fin d → ℤ} (hy : y ∈ (intLatticeGraph d).uniqueInfBondCluster ω) :
    intL1Dist x (closestInfClusterPoint d ω x) ≤ intL1Dist x y :=
  (closestInfClusterPoint_spec_aux x ⟨y, hy⟩).2.1 y hy

/-- For every fixed $x \in \mathbb{Z}^d$, `fun ω ↦ closestInfClusterPoint d ω x` is measurable. -/
theorem measurable_closestInfClusterPoint (d : ℕ) (x : Fin d → ℤ) :
    Measurable (fun ω : (intLatticeGraph d).BondConfig ↦ closestInfClusterPoint d ω x) := by
  refine measurable_to_countable' fun y ↦ ?_
  rw [show (fun ω ↦ closestInfClusterPoint d ω x) ⁻¹' {y} =
      ({ω | y ∈ (intLatticeGraph d).uniqueInfBondCluster ω} ∩
        ⋂ (z : Fin d → ℤ) (_ : intL1Dist x z < intL1Dist x y ∨
            (intL1Dist x z = intL1Dist x y ∧ toLex z < toLex y)),
          {ω | z ∉ (intLatticeGraph d).uniqueInfBondCluster ω}) ∪
      (if y = x then (intLatticeGraph d).bondGlobalInfEventᶜ else ∅) by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_ofPred_eq]
    by_cases hglob : ∃ v, v ∈ (intLatticeGraph d).uniqueInfBondCluster ω
    · have hr : ω ∉ (if y = x then (intLatticeGraph d).bondGlobalInfEventᶜ else ∅) := by
        split_ifs <;> [exact not_not.mpr hglob; exact Set.notMem_empty ω]
      simp only [hr, or_false]
      obtain ⟨hmem, hdist, hlex⟩ := closestInfClusterPoint_spec_aux x hglob
      refine ⟨fun heq ↦ heq ▸ ⟨hmem, fun z hz hzC ↦ hz.elim
        (not_lt_of_ge (hdist z hzC)) (fun ⟨hd, hl⟩ ↦ not_lt_of_ge (hlex z hzC hd) hl)⟩,
        fun ⟨hyC, hall⟩ ↦ by_contra fun hne ↦ ?_⟩
      rcases lt_or_eq_of_le (hdist y hyC) with hlt | hd
      · exact hall _ (Or.inl hlt) hmem
      · rcases lt_trichotomy (toLex (closestInfClusterPoint d ω x)) (toLex y) with hlt | hl | hgt
        · exact hall _ (Or.inr ⟨hd, hlt⟩) hmem
        · exact hne (congrArg ofLex hl)
        · exact not_lt_of_ge (hlex y hyC hd.symm) hgt
    · rw [show closestInfClusterPoint d ω x = x by
        simp [closestInfClusterPoint, dite_eq_right hglob]]
      have hy0 : y ∉ (intLatticeGraph d).uniqueInfBondCluster ω := fun hy ↦ hglob ⟨y, hy⟩
      simp only [hy0, false_and, false_or]
      by_cases hyx : y = x
      · subst hyx; simpa [mem_bondGlobalInfEvent] using hglob
      · simp [hyx, Ne.symm hyx]]
  refine (((intLatticeGraph d).measurableSet_bondInfClusterEvent y).inter
    (.iInter fun z ↦ .iInter fun _ ↦
      ((intLatticeGraph d).measurableSet_bondInfClusterEvent z).compl)).union ?_
  split_ifs <;> [exact (intLatticeGraph d).measurableSet_bondGlobalInfEvent.compl; exact .empty]

/-- Bond percolation measure conditioned on the origin belonging to an infinite open cluster. -/
noncomputable def condOriginBondMeasure (d : ℕ) (p : unitInterval) :
    Measure (intLatticeGraph d).BondConfig :=
  ((intLatticeGraph d).bondMeasure p)[|(intLatticeGraph d).bondInfClusterEvent 0]

/-- Definitional unfolding of `condOriginBondMeasure`. -/
theorem condOriginBondMeasure_def (d : ℕ) (p : unitInterval) :
    condOriginBondMeasure d p =
      ((intLatticeGraph d).bondMeasure p)[|(intLatticeGraph d).bondInfClusterEvent 0] := rfl

/-- When $\theta_{\mathbb{Z}^d}^{\mathrm{bond}}(p, 0) > 0$, `condOriginBondMeasure d p` is a
probability measure. -/
theorem isProbabilityMeasure_condOriginBondMeasure {d : ℕ} {p : unitInterval}
    (hθ : 0 < (intLatticeGraph d).bondTheta p 0) :
    IsProbabilityMeasure (condOriginBondMeasure d p) :=
  cond_isProbabilityMeasure fun h0 ↦ by
    rw [bondTheta_def, measureReal_def, h0, ENNReal.toReal_zero] at hθ; exact lt_irrefl 0 hθ

/-- Any property holding a.s. under `bondMeasure` holds a.s. under `condOriginBondMeasure`. -/
theorem ae_condOriginBondMeasure_of_ae_bondMeasure {d : ℕ} {p : unitInterval}
    {P : (intLatticeGraph d).BondConfig → Prop}
    (hP : ∀ᵐ ω ∂(intLatticeGraph d).bondMeasure p, P ω) :
    ∀ᵐ ω ∂condOriginBondMeasure d p, P ω := cond_absolutelyContinuous.ae_le hP

/-- For $d \ge 2$ and $\theta_{\mathbb{Z}^d}^{\mathrm{bond}}(p, 0) > 0$, the unique infinite
cluster event has probability $1$ under `condOriginBondMeasure d p`. -/
theorem condOriginBondMeasure_uniqueInfBondClusterEvent_eq_one {d : ℕ} (hd : 2 ≤ d)
    {p : unitInterval} (hθ : 0 < (intLatticeGraph d).bondTheta p 0) :
    condOriginBondMeasure d p (intLatticeGraph d).uniqueInfBondClusterEvent = 1 := by
  have _ := isProbabilityMeasure_condOriginBondMeasure hθ
  rw [← prob_compl_eq_zero_iff (intLatticeGraph d).measurableSet_uniqueInfBondClusterEvent]
  exact cond_absolutelyContinuous
    ((prob_compl_eq_zero_iff (intLatticeGraph d).measurableSet_uniqueInfBondClusterEvent).mpr
      (bondMeasure_uniqueInfBondClusterEvent_eq_one hd hθ))

end ClosestPointAndCondOriginMeasure

/-! ### Non-vacuity witness -/

section NonVacuityWitnesses

/-- Non-vacuity witness for Burton–Keane uniqueness at $d = 2$ and $p = 7 / 8 \in (0, 1)$, paired
with the subcritical boundary witness at $p = 0$. -/
theorem exists_nontrivial_uniqueInfBondCluster_witness :
    ∃ p : unitInterval, 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧
      0 < (intLatticeGraph 2).bondTheta p 0 ∧
      (intLatticeGraph 2).bondMeasure p (intLatticeGraph 2).uniqueInfBondClusterEvent = 1 ∧
      (intLatticeGraph 2).bondMeasure 0 (intLatticeGraph 2).uniqueInfBondClusterEvent = 0 := by
  let p : unitInterval := ⟨7 / 8, by norm_num, by norm_num⟩
  have hθ := bondTheta_intLatticeGraph_two_pos_of_seven_eighths_le (p := p) le_rfl 0
  exact ⟨p, by norm_num [p], by norm_num [p], hθ,
    bondMeasure_uniqueInfBondClusterEvent_eq_one le_rfl hθ,
    bondMeasure_zero_uniqueInfBondClusterEvent 2⟩

end NonVacuityWitnesses

end SimpleGraph
