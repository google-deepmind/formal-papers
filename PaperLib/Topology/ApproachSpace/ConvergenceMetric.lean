module

public import PaperLib.Topology.ApproachSpace.ConvergenceApproach
public import PaperLib.Topology.ApproachSpace.Quantale
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Metric Approach Spaces and Hierarchy Separation Witnesses

This module constructs the canonical exponential weight `expNegEDist : ENNReal → unitInterval`
($d \mapsto e^{-d}$), proves its order-reversing and quantale-homomorphism properties, defines the
approach space structure `Topology.ConvergenceApproachSpace.ofPseudoEMetricSpace` on any extended
pseudometric space, computes its subset adherence via `Metric.infEDist`, proves `IsApproachSpace`,
and exhibits explicit separation witnesses separating `ConvergenceApproachSpace`,
`IsPseudoApproachSpace`, `IsPreApproachSpace`, and `IsApproachSpace`.

## Main declarations

- `Topology.ConvergenceApproachSpace.expNegEDist`,
  `Topology.ConvergenceApproachSpace.expNegEDist_def`,
  `Topology.ConvergenceApproachSpace.expNegEDist_zero`,
  `Topology.ConvergenceApproachSpace.expNegEDist_top`,
  `Topology.ConvergenceApproachSpace.expNegEDist_anti`,
  `Topology.ConvergenceApproachSpace.expNegEDist_add`,
  `Topology.ConvergenceApproachSpace.expNegEDist_sInf`,
  `Topology.ConvergenceApproachSpace.expNegEDist_sSup`,
  `Topology.ConvergenceApproachSpace.expNegEDist_eq_one_iff`: exponential quantale map from
  `ENNReal` to `unitInterval`.
- `Topology.ConvergenceApproachSpace.ofPseudoEMetricSpace`,
  `Topology.ConvergenceApproachSpace.ofPseudoEMetricSpace_limit`,
  `Topology.ConvergenceApproachSpace.isPreApproachSpace_ofPseudoEMetricSpace`,
  `Topology.ConvergenceApproachSpace.adhSet_ofPseudoEMetricSpace`,
  `Topology.ConvergenceApproachSpace.isApproachSpace_ofPseudoEMetricSpace`: canonical approach space
  associated to any `PseudoEMetricSpace X`.
- `Topology.ConvergenceApproachSpace.twoRayCapInt`,
  `Topology.ConvergenceApproachSpace.exists_not_isPseudoApproachSpace`,
  `Topology.ConvergenceApproachSpace.finiteZeroCapNat`,
  `Topology.ConvergenceApproachSpace.exists_isPseudoApproachSpace_not_isPreApproachSpace`,
  `Topology.ConvergenceApproachSpace.halfStepVal`,
  `Topology.ConvergenceApproachSpace.halfStepPreApFin3`,
  `Topology.ConvergenceApproachSpace.exists_isPreApproachSpace_not_isApproachSpace`: separation
  witnesses on `ℤ`, `ℕ`, and `Fin 3`.

## References

* Frédéric Mynard, *On (pre)-approach spaces within convergence approach spaces*,
  arXiv:2506.10951 (2025) (source licensed under CC BY 4.0).
-/

public section

universe u

namespace Topology.ConvergenceApproachSpace

section ExponentialWeight

/-- Exponential weight `d ↦ exp(-d)` mapping `[0, ∞]` to `[0, 1]` with `⊤ ↦ 0`. -/
@[expose]
noncomputable def expNegEDist (d : ENNReal) : unitInterval :=
  ⟨if d = ⊤ then 0 else Real.exp (-d.toReal), by
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)⟩⟩

/-- Definitional unfolding of `expNegEDist`. -/
lemma expNegEDist_def (d : ENNReal) :
    (expNegEDist d : ℝ) = if d = ⊤ then 0 else Real.exp (-d.toReal) := rfl

@[simp, grind =]
lemma expNegEDist_zero : expNegEDist 0 = 1 := by
  ext; simp [expNegEDist_def]

@[simp, grind =]
lemma expNegEDist_top : expNegEDist ⊤ = 0 := by
  ext; simp [expNegEDist_def]

/-- `expNegEDist` is antitone from `ENNReal` to `unitInterval`. -/
lemma expNegEDist_anti {a b : ENNReal} (hab : a ≤ b) :
    expNegEDist b ≤ expNegEDist a := by
  rw [← Subtype.coe_le_coe, expNegEDist_def, expNegEDist_def]
  split_ifs with hb ha ha
  · exact le_rfl
  · exact (Real.exp_pos _).le
  · exfalso; exact hb (top_unique (ha ▸ hab))
  · exact Real.exp_le_exp.mpr (neg_le_neg (ENNReal.toReal_mono hb hab))

/-- `expNegEDist` sends addition on `ENNReal` to multiplication on `unitInterval`. -/
lemma expNegEDist_add (a b : ENNReal) :
    expNegEDist (a + b) = expNegEDist a * expNegEDist b := by
  ext
  rw [Set.Icc.coe_mul, expNegEDist_def, expNegEDist_def, expNegEDist_def]
  by_cases ha : a = ⊤
  · subst ha; simp
  · by_cases hb : b = ⊤
    · subst hb; simp
    · have hab : a + b ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ha, hb⟩
      simp only [ha, hb, hab, ↓reduceIte, ENNReal.toReal_add ha hb, neg_add, Real.exp_add]

/-- `expNegEDist` converts infima in `ENNReal` to suprema in `unitInterval`. -/
lemma expNegEDist_sInf (S : Set ENNReal) :
    expNegEDist (sInf S) = ⨆ d ∈ S, expNegEDist d := by
  apply le_antisymm
  · by_cases htop : sInf S = ⊤
    · rw [htop, expNegEDist_top]; exact bot_le
    · rw [← Subtype.coe_le_coe, expNegEDist_def, ite_eq_right htop]
      rw [← not_lt]
      intro hlt
      let v : ℝ := (⨆ d ∈ S, expNegEDist d : unitInterval)
      have hv1 : v < 1 :=
        lt_of_lt_of_le hlt (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg))
      have hvlt : v < Real.exp (-(sInf S).toReal) := hlt
      rcases le_or_gt v 0 with hv0 | hvpos
      · obtain ⟨d₀, hd₀S, hd₀top⟩ : ∃ d₀ ∈ S, d₀ ≠ ⊤ := by
          by_contra hnone
          push Not at hnone
          have : sInf S = ⊤ := eq_top_iff.mpr (le_sInf fun d hd ↦ le_of_eq (hnone d hd).symm)
          exact htop this
        have hpos : (0 : ℝ) < (expNegEDist d₀ : ℝ) := by
          rw [expNegEDist_def, ite_eq_right hd₀top]; exact Real.exp_pos _
        have hle : (expNegEDist d₀ : ℝ) ≤ v :=
          Subtype.coe_le_coe.mpr (le_iSup₂ (f := fun d _ ↦ expNegEDist d) d₀ hd₀S)
        linarith
      · have hlog : Real.log v < -(sInf S).toReal := by
          rw [← Real.exp_lt_exp, Real.exp_log hvpos]
          exact hvlt
        let r : ENNReal := ENNReal.ofReal (-Real.log v)
        have hrneg : 0 ≤ -Real.log v := neg_nonneg.mpr (Real.log_nonpos hvpos.le (le_of_lt hv1))
        have hlt_sInf : sInf S < r := by
          have hr_toReal : r.toReal = -Real.log v := ENNReal.toReal_ofReal hrneg
          have h1 : (sInf S).toReal < r.toReal := by linarith
          exact (ENNReal.toReal_lt_toReal htop ENNReal.ofReal_ne_top).mp h1
        obtain ⟨d, hdS, hdr⟩ := sInf_lt_iff.mp hlt_sInf
        have hdtop : d ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hdr le_top)
        have hd_toReal : d.toReal < -Real.log v := by
          have h := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hdr
          rwa [ENNReal.toReal_ofReal hrneg] at h
        have hv_lt_exp : v < Real.exp (-d.toReal) := by
          calc
            v = Real.exp (Real.log v) := (Real.exp_log hvpos).symm
            _ < Real.exp (-d.toReal) := Real.exp_lt_exp.mpr (by linarith)
        have hle : Real.exp (-d.toReal) ≤ v := by
          have h := Subtype.coe_le_coe.mpr
            (le_iSup₂ (f := fun r _ ↦ expNegEDist r) d hdS)
          simpa [expNegEDist_def, hdtop] using h
        exact absurd (hv_lt_exp.trans_le hle) (lt_irrefl _)
  · exact iSup₂_le fun d hd ↦ expNegEDist_anti (sInf_le hd)

/-- `expNegEDist` converts nonempty suprema in `ENNReal` to infima in `unitInterval`. -/
lemma expNegEDist_sSup (S : Set ENNReal) (_ : S.Nonempty) :
    expNegEDist (sSup S) = ⨅ d ∈ S, expNegEDist d := by
  apply le_antisymm
  · exact le_iInf₂ fun d hd ↦ expNegEDist_anti (le_sSup hd)
  · by_cases htop : sSup S = ⊤
    · rw [htop, expNegEDist_top]
      rw [← Subtype.coe_le_coe]
      change ((⨅ d ∈ S, expNegEDist d : unitInterval) : ℝ) ≤ 0
      by_contra hpos
      rw [not_le] at hpos
      let v : ℝ := ((⨅ d ∈ S, expNegEDist d : unitInterval) : ℝ)
      have hvpos : 0 < v := hpos
      let B : ℝ := -Real.log v + 1
      have hbd : ∀ d ∈ S, d ≤ ENNReal.ofReal B := by
        intro d hd
        have hdle : v ≤ (expNegEDist d : ℝ) := Subtype.coe_le_coe.mpr (iInf₂_le d hd)
        have hdtop : d ≠ ⊤ := by
          intro hdt
          rw [hdt, expNegEDist_top] at hdle
          exact absurd hdle (not_le_of_gt hvpos)
        rw [expNegEDist_def, ite_eq_right hdtop] at hdle
        have hlog : Real.log v ≤ -d.toReal := by
          rw [← Real.exp_le_exp, Real.exp_log hvpos]; exact hdle
        have htr : d.toReal ≤ B := by linarith
        exact (ENNReal.le_ofReal_iff_toReal_le hdtop
          (by linarith [Real.log_nonpos hvpos.le (unitInterval.le_one _)])).mpr htr
      have hsup : sSup S ≤ ENNReal.ofReal B := sSup_le hbd
      rw [htop] at hsup
      exact absurd hsup (not_le_of_gt ENNReal.ofReal_lt_top)
    · rw [← Subtype.coe_le_coe, expNegEDist_def, ite_eq_right htop]
      by_contra hlt
      rw [not_le] at hlt
      let v : ℝ := ((⨅ d ∈ S, expNegEDist d : unitInterval) : ℝ)
      have hvpos : 0 < v := lt_of_lt_of_le (Real.exp_pos _) hlt.le
      have hv1 : v ≤ 1 := unitInterval.le_one _
      have hrneg : 0 ≤ -Real.log v := neg_nonneg.mpr (Real.log_nonpos hvpos.le hv1)
      have hlt_sSup : ENNReal.ofReal (-Real.log v) < sSup S := by
        have hlog : -(sSup S).toReal < Real.log v := by
          rw [← Real.exp_lt_exp, Real.exp_log hvpos]; exact hlt
        have htr : -Real.log v < (sSup S).toReal := by linarith
        exact (ENNReal.ofReal_lt_iff_lt_toReal hrneg htop).mpr htr
      obtain ⟨d, hdS, hrd⟩ := lt_sSup_iff.mp hlt_sSup
      have hdtop : d ≠ ⊤ := fun h ↦ htop (top_unique (h ▸ le_sSup hdS))
      have hdle : v ≤ (expNegEDist d : ℝ) := Subtype.coe_le_coe.mpr (iInf₂_le d hdS)
      rw [expNegEDist_def, ite_eq_right hdtop] at hdle
      have htr : d.toReal ≤ -Real.log v := by
        have hlog : Real.log v ≤ -d.toReal := by
          rw [← Real.exp_le_exp, Real.exp_log hvpos]; exact hdle
        linarith
      have hle : d ≤ ENNReal.ofReal (-Real.log v) :=
        (ENNReal.le_ofReal_iff_toReal_le hdtop hrneg).mpr htr
      exact absurd (hrd.trans_le hle) (lt_irrefl _)

/-- `expNegEDist d = 1` iff `d = 0`. -/
@[simp, grind =]
lemma expNegEDist_eq_one_iff (d : ENNReal) : expNegEDist d = 1 ↔ d = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ expNegEDist_zero⟩
  have hr : (expNegEDist d : ℝ) = 1 := congrArg Subtype.val h
  rw [expNegEDist_def] at hr
  split_ifs at hr with hd
  · norm_num at hr
  · rw [Real.exp_eq_one_iff, neg_eq_zero] at hr
    exact (ENNReal.toReal_eq_zero_iff d).mp hr |>.resolve_right hd

end ExponentialWeight

section PseudoEMetricApproachSpace

/-- Approach space structure induced by an extended pseudometric `PseudoEMetricSpace X`:
`limit F x = unitLiminf F (fun y ↦ expNegEDist (edist y x))`. -/
@[expose, instance_reducible]
noncomputable def ofPseudoEMetricSpace (X : Type u) [PseudoEMetricSpace X] :
    ConvergenceApproachSpace X where
  limit F x := Filter.unitLiminf F (fun y ↦ expNegEDist (edist y x))
  pure_limit x := by
    rw [Filter.unitLiminf_pure, edist_self, expNegEDist_zero]
  antitone_limit _ _ hFG x := Filter.unitLiminf_mono_filter hFG _

/-- Evaluation formula for `ofPseudoEMetricSpace`. -/
lemma ofPseudoEMetricSpace_limit (X : Type u) [PseudoEMetricSpace X] (F : Filter X) (x : X) :
    @limit X (ofPseudoEMetricSpace X) F x =
      Filter.unitLiminf F (fun y ↦ expNegEDist (edist y x)) := rfl

/-- Any extended pseudometric approach space `ofPseudoEMetricSpace X` is a pre-approach space. -/
lemma isPreApproachSpace_ofPseudoEMetricSpace (X : Type u) [PseudoEMetricSpace X] :
    @IsPreApproachSpace X (ofPseudoEMetricSpace X) := by
  let _ := ofPseudoEMetricSpace X
  refine ⟨fun {D} _ x ↦ ?_⟩
  change Filter.unitLiminf (sSup D) (fun y ↦ expNegEDist (edist y x)) =
    ⨅ F ∈ D, Filter.unitLiminf F (fun y ↦ expNegEDist (edist y x))
  apply le_antisymm
  · refine le_iInf₂ (f := fun F (_ : F ∈ D) ↦
      Filter.unitLiminf F (fun y ↦ expNegEDist (edist y x))) fun F hF ↦ ?_
    exact Filter.unitLiminf_mono_filter (le_sSup hF) _
  · rw [← not_lt]
    intro hlt
    obtain ⟨r, hr1, hr2⟩ := exists_between (Subtype.coe_lt_coe.mpr hlt)
    let rI : unitInterval := ⟨r, (unitInterval.nonneg _).trans hr1.le,
      hr2.le.trans (unitInterval.le_one _)⟩
    have hchoose : ∀ F ∈ D, ∃ s ∈ F, rI < ⨅ y ∈ s, expNegEDist (edist y x) := fun F hF ↦
      lt_biSup_iff.mp (lt_of_lt_of_le (Subtype.coe_lt_coe.mp hr2)
        (iInf₂_le (f := fun G (_ : G ∈ D) ↦
          Filter.unitLiminf G (fun y ↦ expNegEDist (edist y x))) F hF))
    choose s hsF hsr using hchoose
    let S : Set X := ⋃ F, ⋃ (hF : F ∈ D), s F hF
    have hS_sup : S ∈ sSup D := Filter.mem_sSup.mpr fun F hF ↦
      Filter.mem_of_superset (hsF F hF) (Set.subset_iUnion₂ (s := fun F hF ↦ s F hF) F hF)
    have hrS : rI ≤ ⨅ y ∈ S, expNegEDist (edist y x) := le_iInf₂ fun y hyS ↦ by
      rcases Set.mem_iUnion₂.mp hyS with ⟨F, hF, hy⟩
      exact (hsr F hF).le.trans (iInf₂_le y hy)
    have hle : rI ≤ Filter.unitLiminf (sSup D) (fun y ↦ expNegEDist (edist y x)) :=
      hrS.trans (le_iSup₂ (f := fun t _ ↦ ⨅ y ∈ t, expNegEDist (edist y x)) S hS_sup)
    exact not_lt_of_ge (Subtype.coe_le_coe.mpr hle) hr1

/-- Subset adherence in `ofPseudoEMetricSpace X` equals `expNegEDist (Metric.infEDist x A)`. -/
theorem adhSet_ofPseudoEMetricSpace (X : Type u) [PseudoEMetricSpace X] (A : Set X) (x : X) :
    @adhSet X (ofPseudoEMetricSpace X) A x = expNegEDist (Metric.infEDist x A) := by
  let _ := ofPseudoEMetricSpace X
  apply le_antisymm
  · rw [adhSet_eq_iSup_ultrafilter]
    refine iSup₂_le fun U hUA ↦ ?_
    change Filter.unitLiminf (U : Filter X) (fun y ↦ expNegEDist (edist y x)) ≤
      expNegEDist (Metric.infEDist x A)
    rw [Filter.unitLiminf_def]
    refine iSup₂_le fun s hs ↦ ?_
    obtain ⟨y, hyU, hyA⟩ := U.neBot.nonempty_of_mem (U.inter_mem hs hUA)
    refine (iInf₂_le y hyU).trans ?_
    rw [edist_comm]
    exact expNegEDist_anti (Metric.infEDist_le_edist_of_mem hyA)
  · have hEq : Metric.infEDist x A = sInf ((fun y ↦ edist x y) '' A) := by
      rw [Metric.infEDist]
      apply le_antisymm
      · refine le_sInf ?_; rintro _ ⟨y, hyA, rfl⟩; exact iInf₂_le y hyA
      · exact le_iInf₂ fun y hyA ↦ sInf_le ⟨y, hyA, rfl⟩
    rw [hEq, expNegEDist_sInf]
    refine iSup₂_le ?_
    rintro _ ⟨y, hyA, rfl⟩
    dsimp only
    rw [edist_comm x y]
    have h1 : expNegEDist (edist y x) = @limit X (ofPseudoEMetricSpace X) (pure y) x := by
      rw [ofPseudoEMetricSpace_limit, Filter.unitLiminf_pure]
    rw [h1, adhSet_eq_iSup_ultrafilter]
    exact le_iSup₂ (f := fun (U : Ultrafilter X) (_ : A ∈ U) ↦
      @limit X (ofPseudoEMetricSpace X) (U : Filter X) x)
      (pure y : Ultrafilter X) (Ultrafilter.mem_pure.mpr hyA)

/-- Every extended pseudometric space `ofPseudoEMetricSpace X` is an approach space. -/
theorem isApproachSpace_ofPseudoEMetricSpace (X : Type u) [PseudoEMetricSpace X] :
    @IsApproachSpace X (ofPseudoEMetricSpace X) := by
  let _ := ofPseudoEMetricSpace X
  refine { toIsPreApproachSpace := isPreApproachSpace_ofPseudoEMetricSpace X, diagonal := ?_ }
  intro A x ε
  rw [adhSet_ofPseudoEMetricSpace, adhSet_ofPseudoEMetricSpace]
  let B : Set X := @adhLevel X (ofPseudoEMetricSpace X) A ε
  have hEq : Metric.infEDist x B = sInf ((fun y ↦ edist x y) '' B) := by
    rw [Metric.infEDist]
    apply le_antisymm
    · refine le_sInf ?_; rintro _ ⟨y, hyB, rfl⟩; exact iInf₂_le y hyB
    · exact le_iInf₂ fun y hyB ↦ sInf_le ⟨y, hyB, rfl⟩
  have hSup : expNegEDist (sInf ((fun y ↦ edist x y) '' B)) =
      sSup (expNegEDist '' ((fun y ↦ edist x y) '' B)) := by
    rw [expNegEDist_sInf]
    apply le_antisymm
    · exact iSup₂_le fun d hd ↦ le_sSup ⟨d, hd, rfl⟩
    · exact sSup_le fun _ ⟨d, hd, h⟩ ↦ h ▸ le_iSup₂ (f := fun r _ ↦ expNegEDist r) d hd
  rw [hEq, hSup, unitInterval.sSup_mul]
  refine iSup₂_le ?_
  rintro _ ⟨_, ⟨y, hyB, rfl⟩, rfl⟩
  have hy_adh : ε ≤ @adhSet X (ofPseudoEMetricSpace X) A y := hyB
  rw [adhSet_ofPseudoEMetricSpace] at hy_adh
  have htri : Metric.infEDist x A ≤ edist x y + Metric.infEDist y A :=
    Metric.infEDist_le_edist_add_infEDist
  calc
    expNegEDist (edist x y) * ε
      ≤ expNegEDist (edist x y) * expNegEDist (Metric.infEDist y A) :=
        mul_le_mul_right hy_adh _
    _ = expNegEDist (edist x y + Metric.infEDist y A) := (expNegEDist_add _ _).symm
    _ ≤ expNegEDist (Metric.infEDist x A) := expNegEDist_anti htri

end PseudoEMetricApproachSpace

section HierarchySeparationWitnesses

/-- Concrete `ConvergenceApproachSpace` structure on `ℤ` that fails finite depth (hence is not a
pseudo-approach space): a filter converges to `x` at degree `1` iff `F ≤ pure x`, or `x = 0` and
`F ≤ pure 1` or `F ≤ pure 2`. -/
@[expose, instance_reducible]
noncomputable def twoRayCapInt : ConvergenceApproachSpace ℤ where
  limit F x := by
    classical
    exact if F ≤ pure x ∨ (x = 0 ∧ (F ≤ pure 1 ∨ F ≤ pure 2)) then 1 else 0
  pure_limit x := by
    classical
    exact ite_eq_left (Or.inl le_rfl)
  antitone_limit F G hFG x := by
    classical
    dsimp only
    by_cases hG : G ≤ pure x ∨ (x = 0 ∧ (G ≤ pure 1 ∨ G ≤ pure 2))
    · have hF : F ≤ pure x ∨ (x = 0 ∧ (F ≤ pure 1 ∨ F ≤ pure 2)) := by
        rcases hG with hGx | ⟨hx0, hG1 | hG2⟩
        · exact Or.inl (hFG.trans hGx)
        · exact Or.inr ⟨hx0, Or.inl (hFG.trans hG1)⟩
        · exact Or.inr ⟨hx0, Or.inr (hFG.trans hG2)⟩
      rw [ite_eq_left hG, ite_eq_left hF]
    · rw [ite_eq_right hG]; exact bot_le

/-- Separation witness: `twoRayCapInt` on `ℤ` fails `IsPseudoApproachSpace`. -/
theorem exists_not_isPseudoApproachSpace :
    ∃ (X : Type) (inst : ConvergenceApproachSpace X), ¬ @IsPseudoApproachSpace X inst := by
  refine ⟨ℤ, twoRayCapInt, fun hps ↦ ?_⟩
  have hfin : @IsFiniteDepth ℤ twoRayCapInt :=
    @instIsFiniteDepthOfIsPseudoApproachSpace ℤ twoRayCapInt hps
  have h1 : @limit ℤ twoRayCapInt (pure 1) 0 = 1 := by
    classical
    exact ite_eq_left (Or.inr ⟨rfl, Or.inl le_rfl⟩)
  have h2 : @limit ℤ twoRayCapInt (pure 2) 0 = 1 := by
    classical
    exact ite_eq_left (Or.inr ⟨rfl, Or.inr le_rfl⟩)
  have h12 : @limit ℤ twoRayCapInt (pure 1 ⊔ pure 2) 0 = 0 := by
    classical
    refine ite_eq_right ?_
    rintro (h0 | ⟨_, h1' | h2'⟩)
    · have hm : ({0} : Set ℤ) ∈ (pure 1 ⊔ pure 2 : Filter ℤ) := h0 (Filter.mem_pure.mpr rfl)
      have hm1 : (1 : ℤ) ∈ ({0} : Set ℤ) := Filter.mem_pure.mp (Filter.mem_sup.mp hm).1
      exact absurd hm1 (by decide)
    · have hm : ({1} : Set ℤ) ∈ (pure 1 ⊔ pure 2 : Filter ℤ) := h1' (Filter.mem_pure.mpr rfl)
      have hm2 : (2 : ℤ) ∈ ({1} : Set ℤ) := Filter.mem_pure.mp (Filter.mem_sup.mp hm).2
      exact absurd hm2 (by decide)
    · have hm : ({2} : Set ℤ) ∈ (pure 1 ⊔ pure 2 : Filter ℤ) := h2' (Filter.mem_pure.mpr rfl)
      have hm1 : (1 : ℤ) ∈ ({2} : Set ℤ) := Filter.mem_pure.mp (Filter.mem_sup.mp hm).1
      exact absurd hm1 (by decide)
  have hsup := @IsFiniteDepth.limit_sup ℤ twoRayCapInt _ (pure 1) (pure 2) 0
  rw [h1, h2, h12, inf_idem] at hsup
  exact zero_ne_one hsup

/-- Pseudo-approach structure on `ℕ` failing the pre-approach axiom:
`limit F x = 1` iff `F ≤ pure x`, or `x = 0` and `F` contains a finite subset of `ℕ`. -/
@[expose, instance_reducible]
noncomputable def finiteZeroCapNat : ConvergenceApproachSpace ℕ where
  limit F x := by
    classical
    exact if F ≤ pure x ∨ (x = 0 ∧ ∃ s ∈ F, s.Finite) then 1 else 0
  pure_limit x := by
    classical
    exact ite_eq_left (Or.inl le_rfl)
  antitone_limit F G hFG x := by
    classical
    dsimp only
    by_cases hG : G ≤ pure x ∨ (x = 0 ∧ ∃ s ∈ G, s.Finite)
    · have hF : F ≤ pure x ∨ (x = 0 ∧ ∃ s ∈ F, s.Finite) := by
        rcases hG with hGx | ⟨hx0, s, hsG, hsfin⟩
        · exact Or.inl (hFG.trans hGx)
        · exact Or.inr ⟨hx0, s, hFG hsG, hsfin⟩
      rw [ite_eq_left hG, ite_eq_left hF]
    · rw [ite_eq_right hG]; exact bot_le

/-- Separation witness: `finiteZeroCapNat` on `ℕ` satisfies `IsPseudoApproachSpace` yet fails
`IsPreApproachSpace`. -/
theorem exists_isPseudoApproachSpace_not_isPreApproachSpace :
    ∃ (X : Type) (inst : ConvergenceApproachSpace X),
      @IsPseudoApproachSpace X inst ∧ ¬ @IsPreApproachSpace X inst := by
  refine ⟨ℕ, finiteZeroCapNat, @IsPseudoApproachSpace.mk ℕ finiteZeroCapNat fun F x ↦ ?_,
    fun hpre ↦ ?_⟩
  · apply le_antisymm
    · classical
      by_cases hF : F ≤ pure x ∨ (x = 0 ∧ ∃ s ∈ F, s.Finite)
      · exact le_iInf₂ (f := fun (U : Ultrafilter ℕ) (_ : (U : Filter ℕ) ≤ F) ↦
          @limit ℕ finiteZeroCapNat (U : Filter ℕ) x) fun U hUF ↦
          @limit_anti ℕ finiteZeroCapNat _ _ hUF x
      · have hl : @limit ℕ finiteZeroCapNat F x = 0 := ite_eq_right hF
        rw [hl]
        exact bot_le
    · classical
      by_cases hF : F ≤ pure x ∨ (x = 0 ∧ ∃ s ∈ F, s.Finite)
      · have hl : @limit ℕ finiteZeroCapNat F x = 1 := ite_eq_left hF
        rw [hl]
        exact le_top
      · have hl : @limit ℕ finiteZeroCapNat F x = 0 := ite_eq_right hF
        rw [hl]
        have hnot_pure : ¬ F ≤ pure x := fun hp ↦ hF (Or.inl hp)
        have hne_compl : (F ⊓ Filter.principal ({x}ᶜ)).NeBot := by
          rw [Filter.inf_principal_neBot_iff]
          intro s hsF
          by_contra hempty
          rw [Set.not_nonempty_iff_eq_empty] at hempty
          have hsub : s ⊆ {x} := by
            intro y hy
            by_contra hyx
            exact Set.eq_empty_iff_forall_notMem.mp hempty y ⟨hy, hyx⟩
          have hx_mem : ({x} : Set ℕ) ∈ F := Filter.mem_of_superset hsF hsub
          exact hnot_pure (Filter.le_pure_iff.mpr hx_mem)
        by_cases hx0 : x = 0
        · have hno_fin : ∀ s ∈ F, ¬ s.Finite := fun s hs hsfin ↦
            hF (Or.inr ⟨hx0, s, hs, hsfin⟩)
          have hne_cof : (F ⊓ Filter.cofinite).NeBot := by
            rw [Filter.inf_neBot_iff]
            intro s hsF t htcof
            by_contra hempty
            rw [Set.not_nonempty_iff_eq_empty] at hempty
            have hs_sub : s ⊆ tᶜ :=
              Set.disjoint_iff_inter_eq_empty.mpr hempty |>.subset_compl_right
            exact hno_fin s hsF ((Filter.mem_cofinite.mp htcof).subset hs_sub)
          let U : Ultrafilter ℕ := Ultrafilter.of (F ⊓ Filter.cofinite)
          have hUF : (U : Filter ℕ) ≤ F := (Ultrafilter.of_le _).trans inf_le_left
          have hUcof : (U : Filter ℕ) ≤ Filter.cofinite :=
            (Ultrafilter.of_le _).trans inf_le_right
          have hU0 : @limit ℕ finiteZeroCapNat (U : Filter ℕ) x = 0 := by
            refine ite_eq_right ?_
            rintro (hUpure | ⟨_, s, hsU, hsfin⟩)
            · have hs_cof : ({x}ᶜ : Set ℕ) ∈ (U : Filter ℕ) :=
                hUcof (Filter.mem_cofinite.mpr (by rw [compl_compl]; exact Set.finite_singleton x))
              have hx_singleton : ({x} : Set ℕ) ∈ (U : Filter ℕ) :=
                hUpure (Filter.mem_pure.mpr rfl)
              have hempty : (∅ : Set ℕ) ∈ (U : Filter ℕ) := by
                have := Filter.inter_mem hx_singleton hs_cof
                rwa [Set.inter_compl_self] at this
              exact U.neBot.ne (Filter.empty_mem_iff_bot.mp hempty)
            · have hs_compl : sᶜ ∈ (U : Filter ℕ) :=
                hUcof (Filter.mem_cofinite.mpr (by rwa [compl_compl]))
              have hempty : (∅ : Set ℕ) ∈ (U : Filter ℕ) := by
                have := Filter.inter_mem hsU hs_compl
                rwa [Set.inter_compl_self] at this
              exact U.neBot.ne (Filter.empty_mem_iff_bot.mp hempty)
          refine (iInf₂_le (f := fun (W : Ultrafilter ℕ) (_ : (W : Filter ℕ) ≤ F) ↦
            @limit ℕ finiteZeroCapNat (W : Filter ℕ) x) U hUF).trans ?_
          rw [hU0]
        · let U : Ultrafilter ℕ := Ultrafilter.of (F ⊓ Filter.principal ({x}ᶜ))
          have hUF : (U : Filter ℕ) ≤ F := (Ultrafilter.of_le _).trans inf_le_left
          have hUcompl : ({x}ᶜ : Set ℕ) ∈ (U : Filter ℕ) :=
            (Ultrafilter.of_le _) (Filter.mem_inf_of_right (Filter.mem_principal_self _))
          have hU0 : @limit ℕ finiteZeroCapNat (U : Filter ℕ) x = 0 := by
            refine ite_eq_right ?_
            rintro (hUpure | ⟨hx0', _⟩)
            · have hx_singleton : ({x} : Set ℕ) ∈ (U : Filter ℕ) :=
                hUpure (Filter.mem_pure.mpr rfl)
              have hempty : (∅ : Set ℕ) ∈ (U : Filter ℕ) := by
                have := Filter.inter_mem hx_singleton hUcompl
                rwa [Set.inter_compl_self] at this
              exact U.neBot.ne (Filter.empty_mem_iff_bot.mp hempty)
            · exact hx0 hx0'
          refine (iInf₂_le (f := fun (W : Ultrafilter ℕ) (_ : (W : Filter ℕ) ≤ F) ↦
            @limit ℕ finiteZeroCapNat (W : Filter ℕ) x) U hUF).trans ?_
          rw [hU0]
  · classical
    let D : Set (Filter ℕ) := Set.range pure
    have hDne : D.Nonempty := ⟨pure 0, 0, rfl⟩
    have hsSup : sSup D = (⊤ : Filter ℕ) := by
      ext s
      rw [Filter.mem_sSup, Filter.mem_top]
      exact ⟨fun h ↦ Set.eq_univ_of_forall fun n ↦ Filter.mem_pure.mp (h (pure n) ⟨n, rfl⟩),
        fun hs _ _ ↦ hs.symm ▸ Filter.univ_mem⟩
    have htop0 : @limit ℕ finiteZeroCapNat (⊤ : Filter ℕ) 0 = 0 := by
      refine ite_eq_right ?_
      rintro (htop_pure | ⟨_, s, hs_top, hs_fin⟩)
      · have h0 : ({0} : Set ℕ) ∈ (⊤ : Filter ℕ) := htop_pure (Filter.mem_pure.mpr rfl)
        rw [Filter.mem_top] at h0
        have h1 : (1 : ℕ) ∈ ({0} : Set ℕ) := h0.symm ▸ Set.mem_univ 1
        exact absurd h1 (by decide)
      · rw [Filter.mem_top] at hs_top
        rw [hs_top] at hs_fin
        exact Set.infinite_univ hs_fin
    have hpure1 : ∀ F ∈ D, @limit ℕ finiteZeroCapNat F 0 = 1 := by
      rintro _ ⟨n, rfl⟩
      refine ite_eq_left (Or.inr ⟨rfl, {n}, Filter.mem_pure.mpr rfl, Set.finite_singleton n⟩)
    have hEq := @IsPreApproachSpace.limit_sSup ℕ finiteZeroCapNat hpre D hDne 0
    rw [hsSup, htop0] at hEq
    have hiInf1 : (⨅ F ∈ D, @limit ℕ finiteZeroCapNat F 0) = 1 := by
      apply top_unique
      exact le_iInf₂ fun F hFD ↦ (hpure1 F hFD).ge
    rw [hiInf1] at hEq
    exact zero_ne_one hEq

/-- Value helper for `halfStepPreApFin3`. -/
@[expose]
noncomputable def halfStepVal (x : Fin 3) (W : Ultrafilter (Fin 3)) : unitInterval := by
  classical
  exact if W = pure x then 1
    else if (x = 1 ∧ W = pure 0) ∨ (x = 2 ∧ W = pure 1) then ⟨1 / 2, by norm_num, by norm_num⟩
    else 0

/-- Pre-approach structure on `Fin 3` failing the approach diagonal axiom:
`limit F x = 1` when `F ≤ pure x`, and `0` except at `0` approaching `1` or `1` approaching `2`
at degree `1/2`, with `0` failing transitivity to `2`. -/
@[expose, instance_reducible]
noncomputable def halfStepPreApFin3 : ConvergenceApproachSpace (Fin 3) where
  limit F x := ⨅ (W : Ultrafilter (Fin 3)), ⨅ (_ : (W : Filter (Fin 3)) ≤ F), halfStepVal x W
  pure_limit x := by
    apply top_unique
    refine le_iInf₂ fun (U : Ultrafilter (Fin 3)) (hU : (U : Filter (Fin 3)) ≤ pure x) ↦ ?_
    have hEq : U = pure x := Ultrafilter.coe_le_coe.mp hU
    subst hEq
    change 1 ≤ halfStepVal x (pure x)
    classical
    simp [halfStepVal]
  antitone_limit F G hFG x :=
    le_iInf₂ (f := fun (U : Ultrafilter (Fin 3)) (_ : (U : Filter (Fin 3)) ≤ F) ↦
      halfStepVal x U) fun U hUF ↦
      iInf₂_le (f := fun (U : Ultrafilter (Fin 3)) (_ : (U : Filter (Fin 3)) ≤ G) ↦
        halfStepVal x U) U (hUF.trans hFG)

private lemma halfStepPreApFin3_limit_pure (a x : Fin 3) :
    @limit (Fin 3) halfStepPreApFin3 (pure a) x = halfStepVal x (pure a) := by
  have hdef : @limit (Fin 3) halfStepPreApFin3 (pure a) x =
      ⨅ (W : Ultrafilter (Fin 3)), ⨅ (_ : (W : Filter (Fin 3)) ≤ pure a), halfStepVal x W := rfl
  rw [hdef]
  apply le_antisymm
  · exact iInf₂_le (f := fun (W : Ultrafilter (Fin 3)) (_ : (W : Filter (Fin 3)) ≤ pure a) ↦
      halfStepVal x W) (pure a) le_rfl
  · refine le_iInf₂ (f := fun (W : Ultrafilter (Fin 3)) (_ : (W : Filter (Fin 3)) ≤ pure a) ↦
      halfStepVal x W) fun W hW ↦ ?_
    have hEq : W = pure a := Ultrafilter.coe_le_coe.mp hW
    subst hEq; exact le_rfl

/-- Separation witness: `halfStepPreApFin3` on `Fin 3` satisfies `IsPreApproachSpace` yet fails
`IsApproachSpace`. -/
theorem exists_isPreApproachSpace_not_isApproachSpace :
    ∃ (X : Type) (inst : ConvergenceApproachSpace X),
      @IsPreApproachSpace X inst ∧ ¬ @IsApproachSpace X inst := by
  refine ⟨Fin 3, halfStepPreApFin3, ?_, fun hap ↦ ?_⟩
  · refine @IsPreApproachSpace.mk (Fin 3) halfStepPreApFin3 fun {D} _ x ↦ ?_
    have hl : @limit (Fin 3) halfStepPreApFin3 (sSup D) x =
        ⨅ (U : Ultrafilter (Fin 3)), ⨅ (_ : (U : Filter (Fin 3)) ≤ sSup D),
          halfStepVal x U := rfl
    have hr : ∀ F : Filter (Fin 3), @limit (Fin 3) halfStepPreApFin3 F x =
        ⨅ (U : Ultrafilter (Fin 3)), ⨅ (_ : (U : Filter (Fin 3)) ≤ F), halfStepVal x U :=
      fun _ ↦ rfl
    rw [hl]
    simp_rw [hr]
    apply le_antisymm
    · refine le_iInf₂ fun F hF ↦ le_iInf₂ (f := fun (U : Ultrafilter (Fin 3))
        (_ : (U : Filter (Fin 3)) ≤ F) ↦ halfStepVal x U) fun U hUF ↦
        iInf₂_le (f := fun (U : Ultrafilter (Fin 3)) (_ : (U : Filter (Fin 3)) ≤ sSup D) ↦
          halfStepVal x U) U (hUF.trans (le_sSup hF))
    · refine le_iInf₂ (f := fun (U : Ultrafilter (Fin 3)) (_ : (U : Filter (Fin 3)) ≤ sSup D) ↦
        halfStepVal x U) fun U hUD ↦ ?_
      have hfin : (Set.univ : Set (Fin 3)).Finite := Set.finite_univ
      obtain ⟨y, -, hy⟩ := U.eq_pure_of_finite_mem hfin Filter.univ_mem
      have hUeq : (U : Filter (Fin 3)) = pure y := by rw [hy]; rfl
      have hexF : ∃ F ∈ D, (U : Filter (Fin 3)) ≤ F := by
        by_contra hnone
        push Not at hnone
        have hmem : ∀ F ∈ D, ({y}ᶜ : Set (Fin 3)) ∈ F := fun F hF ↦ by
          by_contra hny
          refine hnone F hF (hUeq ▸ fun s hs ↦ ?_)
          by_contra hy_nots
          exact hny (Filter.mem_of_superset hs (fun z hz hzy ↦ hy_nots (hzy ▸ hz)))
        have hmem_U : ({y}ᶜ : Set (Fin 3)) ∈ (U : Filter (Fin 3)) :=
          hUD (Filter.mem_sSup.mpr hmem)
        rw [hUeq, Filter.mem_pure] at hmem_U
        exact hmem_U rfl
      obtain ⟨F, hFD, hUF⟩ := hexF
      exact (iInf₂_le (f := fun F (_ : F ∈ D) ↦ ⨅ (W : Ultrafilter (Fin 3)),
        ⨅ (_ : (W : Filter (Fin 3)) ≤ F), halfStepVal x W) F hFD).trans
        (iInf₂_le (f := fun (W : Ultrafilter (Fin 3)) (_ : (W : Filter (Fin 3)) ≤ F) ↦
          halfStepVal x W) U hUF)
  · let _ := halfStepPreApFin3
    let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    have h01 : (pure 0 : Ultrafilter (Fin 3)) ≠ pure 1 := fun h ↦ by
      have : (0 : Fin 3) = 1 := Ultrafilter.pure_injective h; omega
    have h02 : (pure 0 : Ultrafilter (Fin 3)) ≠ pure 2 := fun h ↦ by
      have : (0 : Fin 3) = 2 := Ultrafilter.pure_injective h; omega
    have h12 : (pure 1 : Ultrafilter (Fin 3)) ≠ pure 2 := fun h ↦ by
      have : (1 : Fin 3) = 2 := Ultrafilter.pure_injective h; omega
    have h0_adh : @adhSet (Fin 3) halfStepPreApFin3 {0} 1 = half := by
      rw [adhSet_eq_iSup_ultrafilter]
      apply le_antisymm
      · refine iSup₂_le fun U hU0 ↦ ?_
        have hEq : U = pure 0 := Ultrafilter.coe_le_coe.mp (Filter.le_pure_iff.mpr hU0)
        subst hEq
        change @limit (Fin 3) halfStepPreApFin3 (pure 0) 1 ≤ half
        rw [halfStepPreApFin3_limit_pure]
        classical
        simp [halfStepVal, h01, half]
      · refine le_trans ?_ (le_iSup₂ (f := fun (U : Ultrafilter (Fin 3)) (_ : {0} ∈ U) ↦
          @limit (Fin 3) halfStepPreApFin3 (U : Filter (Fin 3)) 1) (pure 0 : Ultrafilter (Fin 3))
          (Ultrafilter.mem_pure.mpr rfl))
        change half ≤ @limit (Fin 3) halfStepPreApFin3 (pure 0) 1
        rw [halfStepPreApFin3_limit_pure]
        classical
        simp [halfStepVal, h01, half]
    have h1_mem : (1 : Fin 3) ∈ @adhLevel (Fin 3) halfStepPreApFin3 {0} half := by
      change half ≤ @adhSet (Fin 3) halfStepPreApFin3 {0} 1
      rw [h0_adh]
    have h2_adh_level : half ≤
        @adhSet (Fin 3) halfStepPreApFin3 (@adhLevel (Fin 3) halfStepPreApFin3 {0} half) 2 := by
      rw [adhSet_eq_iSup_ultrafilter]
      refine le_trans ?_ (le_iSup₂ (f := fun (U : Ultrafilter (Fin 3))
          (_ : @adhLevel (Fin 3) halfStepPreApFin3 {0} half ∈ U) ↦
          @limit (Fin 3) halfStepPreApFin3 (U : Filter (Fin 3)) 2) (pure 1 : Ultrafilter (Fin 3))
          (Ultrafilter.mem_pure.mpr h1_mem))
      change half ≤ @limit (Fin 3) halfStepPreApFin3 (pure 1) 2
      rw [halfStepPreApFin3_limit_pure]
      classical
      simp [halfStepVal, h12, half]
    have h2_adh_0 : @adhSet (Fin 3) halfStepPreApFin3 {0} 2 = 0 := by
      rw [adhSet_eq_iSup_ultrafilter]
      apply le_antisymm _ bot_le
      refine iSup₂_le fun U hU0 ↦ ?_
      have hEq : U = pure 0 := Ultrafilter.coe_le_coe.mp (Filter.le_pure_iff.mpr hU0)
      subst hEq
      change @limit (Fin 3) halfStepPreApFin3 (pure 0) 2 ≤ 0
      rw [halfStepPreApFin3_limit_pure]
      classical
      have hnot : ¬ ((2 : Fin 3) = 1 ∧ (pure 0 : Ultrafilter (Fin 3)) = pure 0 ∨
          (2 : Fin 3) = 2 ∧ (pure 0 : Ultrafilter (Fin 3)) = pure 1) := by
        rintro (⟨h21, _⟩ | ⟨_, h01'⟩)
        · exact absurd h21 (by decide)
        · exact absurd h01' h01
      change halfStepVal 2 (pure 0) ≤ 0
      rw [halfStepVal, ite_eq_right h02, ite_eq_right hnot]
    have hdiag := @IsApproachSpace.diagonal (Fin 3) halfStepPreApFin3 hap {0} 2 half
    rw [h2_adh_0] at hdiag
    have hpos := (mul_le_mul_left h2_adh_level half).trans hdiag
    rw [← Subtype.coe_le_coe, Set.Icc.coe_mul] at hpos
    norm_num [half] at hpos

end HierarchySeparationWitnesses

end Topology.ConvergenceApproachSpace
