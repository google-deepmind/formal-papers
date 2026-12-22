module

public import PaperLib.AlgebraicTopology.SimplicialComplex.GradientFlow
public import Mathlib.Algebra.Homology.Homotopy

/-!
# Discrete Morse Chain Complex and Homotopy Equivalence

Forman's discrete Morse chain complex and strong deformation retraction onto the ordered simplicial
chain complex over an arbitrary associative unital ring `R`:

1. **Discrete Morse chains, projection, inclusion, homotopy, and boundary**:
   `MorseChain`, `morseChainProjectionLinear`, `morseChainHomotopyLinear`,
   `morseBoundaryLinear`, and `morseChainInclusionLinear`, together with component evaluations and
   the algebraic deformation-retract identities (`morseChainProjectionLinear_comp_boundary`,
   `morseBoundaryLinear_comp_morseBoundaryLinear`,
   `morseChainProjectionLinear_comp_inclusionLinear`,
   `morseChainInclusionLinear_comp_projectionLinear_zero`,
   `morseChainInclusionLinear_comp_projectionLinear_succ`,
   `boundary_comp_morseChainInclusionLinear`).
2. **Chain complex, homotopy equivalence, empty-field isomorphism, and witnesses**:
   `discreteMorseChainComplex`, `morseChainProjection`, `morseChainInclusion`,
   `discreteMorseChainComplexHomotopyEquiv`, `discreteMorseChainComplexBotIso`, and non-vacuity
   witnesses on `Fin 2` and `Fin 3` (`exists_discreteMorseChainComplex_fin_two`,
   `morseBoundaryCoeff_singleton_fin_three`).

## Main declarations

- `AbstractSimplicialComplex.MorseChain`,
  `AbstractSimplicialComplex.morseChainProjectionLinear`,
  `AbstractSimplicialComplex.morseChainHomotopyLinear`,
  `AbstractSimplicialComplex.morseBoundaryLinear`,
  `AbstractSimplicialComplex.morseBoundaryLinear_comp_morseBoundaryLinear`,
  `AbstractSimplicialComplex.morseChainInclusionLinear`,
  `AbstractSimplicialComplex.discreteMorseChainComplex`,
  `AbstractSimplicialComplex.morseChainProjection`,
  `AbstractSimplicialComplex.morseChainInclusion`,
  `AbstractSimplicialComplex.discreteMorseChainComplexHomotopyEquiv`,
  `AbstractSimplicialComplex.discreteMorseChainComplexBotIso`.
- `AbstractSimplicialComplex.exists_discreteMorseChainComplex_fin_two`,
  `AbstractSimplicialComplex.morseBoundaryCoeff_singleton_fin_three`.

## References

* Chong Zheng, *Connecting Discrete Morse Functions via Birth-Death Transitions*,
  arXiv:2508.15736 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open CategoryTheory

universe u v

namespace AbstractSimplicialComplex

/-! ### 1. Partner helpers and discrete Morse chain operators -/

section MorseComplex

variable {ι : Type u}

private noncomputable def upperPartner (K : AbstractSimplicialComplex ι)
    (V : K.DiscreteGradientField) (q : ℕ) (α : K.RealizationCell q) :
    Option (K.RealizationCell (q + 1)) := by
  classical
  exact if h : ∃ u ∈ V.pairs, u.lower = α.val then
    let u := Classical.choose h
    some ⟨u.upper, by rw [u.card_eq, (Classical.choose_spec h).2, α.property]⟩
  else none

private lemma upperPartner_eq_some_iff {K : AbstractSimplicialComplex ι}
    {V : K.DiscreteGradientField} {q : ℕ} {α : K.RealizationCell q}
    {β : K.RealizationCell (q + 1)} :
    upperPartner K V q α = some β ↔ ∃ u ∈ V.pairs, u.lower = α.val ∧ u.upper = β.val := by
  classical
  unfold upperPartner
  split_ifs with h
  · constructor
    · intro hs
      have hspec := Classical.choose_spec h
      refine ⟨Classical.choose h, hspec.1, hspec.2, ?_⟩
      have hval := congrArg (fun x ↦ x.val.val) (Option.some.inj hs)
      simpa using hval
    · rintro ⟨u, hu, hlow, hup⟩
      have hspec := Classical.choose_spec h
      have hu_eq : Classical.choose h = u :=
        V.isMatching.eq_of_lower_eq hspec.1 hu (hspec.2.trans hlow.symm)
      have hval : (Classical.choose h).upper = β.val :=
        (congrArg PrimitiveVectorField.upper hu_eq).trans hup
      exact congrArg Option.some (RealizationCell.ext (congrArg Subtype.val hval))
  · constructor
    · intro hs; cases hs
    · rintro ⟨u, hu, hlow, _⟩; exact (h ⟨u, hu, hlow⟩).elim

private lemma upperPartner_eq_none_iff {K : AbstractSimplicialComplex ι}
    {V : K.DiscreteGradientField} {q : ℕ} {α : K.RealizationCell q} :
    upperPartner K V q α = none ↔ ∀ u ∈ V.pairs, u.lower ≠ α.val := by
  classical
  unfold upperPartner
  split_ifs with h
  · constructor
    · intro hn; cases hn
    · intro hall; obtain ⟨u, hu, hlow⟩ := h; exact (hall u hu hlow).elim
  · exact ⟨fun _ u hu hlow ↦ h ⟨u, hu, hlow⟩, fun _ ↦ rfl⟩

private noncomputable def lowerPartner (K : AbstractSimplicialComplex ι)
    (V : K.DiscreteGradientField) (q : ℕ) (β : K.RealizationCell (q + 1)) :
    Option (K.RealizationCell q) := by
  classical
  exact if h : ∃ u ∈ V.pairs, u.upper = β.val then
    let u := Classical.choose h
    some ⟨u.lower, by
      have h1 := u.card_eq
      have h2 : u.upper.val.card = β.val.val.card :=
        congrArg (fun x : TauCeti.SetLike.Face K ↦ x.val.card) (Classical.choose_spec h).2
      rw [h2, β.property] at h1
      omega⟩
  else none

private lemma lowerPartner_eq_some_iff {K : AbstractSimplicialComplex ι}
    {V : K.DiscreteGradientField} {q : ℕ} {β : K.RealizationCell (q + 1)}
    {α : K.RealizationCell q} :
    lowerPartner K V q β = some α ↔ ∃ u ∈ V.pairs, u.lower = α.val ∧ u.upper = β.val := by
  classical
  unfold lowerPartner
  split_ifs with h
  · constructor
    · intro hs
      have hspec := Classical.choose_spec h
      refine ⟨Classical.choose h, hspec.1, ?_, hspec.2⟩
      have hval := congrArg (fun x ↦ x.val.val) (Option.some.inj hs)
      simpa using hval
    · rintro ⟨u, hu, hlow, hup⟩
      have hspec := Classical.choose_spec h
      have hu_eq : Classical.choose h = u :=
        V.isMatching.eq_of_upper_eq hspec.1 hu (hspec.2.trans hup.symm)
      have hval : (Classical.choose h).lower = α.val :=
        (congrArg PrimitiveVectorField.lower hu_eq).trans hlow
      exact congrArg Option.some (RealizationCell.ext (congrArg Subtype.val hval))
  · constructor
    · intro hs; cases hs
    · rintro ⟨u, hu, _, hup⟩; exact (h ⟨u, hu, hup⟩).elim

private lemma lowerPartner_eq_none_iff {K : AbstractSimplicialComplex ι}
    {V : K.DiscreteGradientField} {q : ℕ} {β : K.RealizationCell (q + 1)} :
    lowerPartner K V q β = none ↔ ∀ u ∈ V.pairs, u.upper ≠ β.val := by
  classical
  unfold lowerPartner
  split_ifs with h
  · constructor
    · intro hn; cases hn
    · intro hall; obtain ⟨u, hu, hup⟩ := h; exact (hall u hu hup).elim
  · exact ⟨fun _ u hu hup ↦ h ⟨u, hu, hup⟩, fun _ ↦ rfl⟩

private lemma upperPartner_eq_none_of_lowerPartner_some {K : AbstractSimplicialComplex ι}
    {V : K.DiscreteGradientField} {q : ℕ} {β : K.RealizationCell (q + 1)}
    {α : K.RealizationCell q} (h : lowerPartner K V q β = some α) :
    upperPartner K V (q + 1) β = none := by
  rw [upperPartner_eq_none_iff]
  obtain ⟨u, hu, -, hup⟩ := lowerPartner_eq_some_iff.mp h
  intro u' hu' hlow'
  exact V.isMatching.lower_ne_upper hu' hu (hlow'.trans hup.symm)

private lemma isCriticalFace_zero_iff {K : AbstractSimplicialComplex ι}
    {V : K.DiscreteGradientField} {α : K.RealizationCell 0} :
    K.IsCriticalFace V α.val ↔ upperPartner K V 0 α = none := by
  rw [K.isCriticalFace_iff, upperPartner_eq_none_iff]
  constructor
  · intro h u hu; exact (h u hu).1.symm
  · intro h u hu
    refine ⟨(h u hu).symm, fun hup ↦ ?_⟩
    have hne : u.lower.val.Nonempty := (K.isRelLowerSet_faces u.lower.property).1
    have hpos : 0 < u.lower.val.card := Finset.card_pos.mpr hne
    have hcard := u.card_eq
    have ha := α.property
    have hup' : α.val.val.card = u.upper.val.card :=
      congrArg (fun x : TauCeti.SetLike.Face K ↦ x.val.card) hup
    rw [hup', hcard] at ha
    omega

private lemma isCriticalFace_succ_iff {K : AbstractSimplicialComplex ι}
    {V : K.DiscreteGradientField} {q : ℕ} {σ : K.RealizationCell (q + 1)} :
    K.IsCriticalFace V σ.val ↔
      upperPartner K V (q + 1) σ = none ∧ lowerPartner K V q σ = none := by
  rw [K.isCriticalFace_iff, upperPartner_eq_none_iff, lowerPartner_eq_none_iff]
  exact ⟨fun h ↦ ⟨fun u hu ↦ (h u hu).1.symm, fun u hu ↦ (h u hu).2.symm⟩,
    fun h u hu ↦ ⟨(h.1 u hu).symm, (h.2 u hu).symm⟩⟩

/-- The `q`-th discrete Morse chain group `C_q^V(K; R)`, generated over `R` by the
`q`-dimensional critical cells `K.CriticalCell V q`. -/
abbrev MorseChain (K : AbstractSimplicialComplex ι) (R : Type v) [Semiring R]
    (V : K.DiscreteGradientField) (q : ℕ) : Type (max u v) :=
  K.CriticalCell V q →₀ R

private def critProj (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    (V : K.DiscreteGradientField) (q : ℕ) :
    TauCeti.OrderedSimplicialChain K R q →ₗ[R] K.MorseChain R V q where
  toFun x := x.comapDomain Subtype.val Subtype.coe_injective.injOn
  map_add' x y := by ext α; simp
  map_smul' r x := by ext α; simp

private def critIncl (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    (V : K.DiscreteGradientField) (q : ℕ) :
    K.MorseChain R V q →ₗ[R] TauCeti.OrderedSimplicialChain K R q where
  toFun y := y.mapDomain Subtype.val
  map_add' _ _ := Finsupp.mapDomain_add
  map_smul' _ _ := Finsupp.mapDomain_smul _ _

@[simp]
private lemma critProj_apply (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    (V : K.DiscreteGradientField) (q : ℕ) (x : TauCeti.OrderedSimplicialChain K R q)
    (α : K.CriticalCell V q) : (critProj K R V q x) α = x α.val :=
  rfl

@[simp]
private lemma critIncl_single (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    (V : K.DiscreteGradientField) (q : ℕ) (α : K.CriticalCell V q) (r : R) :
    critIncl K R V q (Finsupp.single α r) = Finsupp.single α.val r :=
  Finsupp.mapDomain_single

private lemma critProj_comp_critIncl (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    (V : K.DiscreteGradientField) (q : ℕ) :
    (critProj K R V q).comp (critIncl K R V q) = LinearMap.id := by
  ext y α
  simp [critProj, critIncl]

private lemma critProj_single_of_crit (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    (V : K.DiscreteGradientField) {q : ℕ} {γ : K.RealizationCell q}
    (hcrit : K.IsCriticalFace V γ.val) :
    critProj K R V q (Finsupp.single γ 1) = Finsupp.single ⟨γ, hcrit⟩ 1 := by
  classical
  ext α
  rw [critProj_apply, Finsupp.single_apply, Finsupp.single_apply]
  by_cases h : α.val = γ
  · rw [ite_eq_left h, ite_eq_left (Subtype.ext h)]
  · rw [ite_eq_right h, ite_eq_right fun heq ↦ h (congrArg Subtype.val heq)]

private lemma critProj_single_of_not_crit (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    (V : K.DiscreteGradientField) {q : ℕ} {γ : K.RealizationCell q}
    (hncrit : ¬ K.IsCriticalFace V γ.val) :
    critProj K R V q (Finsupp.single γ 1) = 0 := by
  ext α
  simp only [critProj_apply, zero_apply]
  exact Finsupp.single_eq_of_ne fun h ↦ hncrit (h ▸ α.property)

private def nonLowerIndicator (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    (V : K.DiscreteGradientField) (q : ℕ) :
    TauCeti.OrderedSimplicialChain K R q →ₗ[R] TauCeti.OrderedSimplicialChain K R q where
  toFun x := by
    classical
    exact x.filter (fun γ ↦ upperPartner K V q γ = none)
  map_add' x y := by classical ext γ; simp
  map_smul' r x := by classical ext γ; simp

private lemma nonLowerIndicator_single_apply (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    (V : K.DiscreteGradientField) (q : ℕ) (x : TauCeti.OrderedSimplicialChain K R q)
    (γ : K.RealizationCell q) :
    (nonLowerIndicator K R V q x) γ =
      by
        classical
        exact if upperPartner K V q γ = none then x γ else 0 := by
  classical
  rfl

private def upperIndicator (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    (V : K.DiscreteGradientField) :
    (q : ℕ) → TauCeti.OrderedSimplicialChain K R q →ₗ[R] TauCeti.OrderedSimplicialChain K R q
  | 0 => 0
  | m + 1 =>
    { toFun := fun x ↦ by
        classical
        exact x.filter (fun σ ↦ (lowerPartner K V m σ).isSome)
      map_add' := fun x y ↦ by classical ext σ; simp
      map_smul' := fun r x ↦ by classical ext σ; simp }

private lemma upperIndicator_zero (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    (V : K.DiscreteGradientField) : upperIndicator K R V 0 = 0 :=
  rfl

private lemma upperIndicator_succ_apply (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    (V : K.DiscreteGradientField) (m : ℕ) (x : TauCeti.OrderedSimplicialChain K R (m + 1))
    (σ : K.RealizationCell (m + 1)) :
    (upperIndicator K R V (m + 1) x) σ =
      by
        classical
        exact if (lowerPartner K V m σ).isSome then x σ else 0 := by
  classical
  rfl

private lemma nonLowerIndicator_eq_crit_add_upper (K : AbstractSimplicialComplex ι)
    (R : Type v) [Ring R] (V : K.DiscreteGradientField) (q : ℕ) :
    nonLowerIndicator K R V q =
      (critIncl K R V q).comp (critProj K R V q) + upperIndicator K R V q := by
  classical
  refine Finsupp.lhom_ext' fun γ ↦ LinearMap.ext_ring ?_
  ext δ
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.add_apply,
    add_apply, nonLowerIndicator_single_apply]
  cases q with
  | zero =>
    rw [upperIndicator_zero, LinearMap.zero_apply, zero_apply, add_zero]
    by_cases hδγ : γ = δ
    · subst hδγ
      by_cases hup : upperPartner K V 0 γ = none
      · have hcrit : K.IsCriticalFace V γ.val := isCriticalFace_zero_iff.mpr hup
        rw [ite_eq_left hup, Finsupp.single_eq_same, critProj_single_of_crit K R V hcrit,
          critIncl_single, Finsupp.single_eq_same]
      · have hncrit : ¬ K.IsCriticalFace V γ.val := fun hc ↦ hup (isCriticalFace_zero_iff.mp hc)
        rw [ite_eq_right hup, critProj_single_of_not_crit K R V hncrit, map_zero,
          zero_apply]
    · rw [Finsupp.single_eq_of_ne (Ne.symm hδγ), ite_self]
      by_cases hγ : K.IsCriticalFace V γ.val
      · rw [critProj_single_of_crit K R V hγ, critIncl_single,
          Finsupp.single_eq_of_ne (Ne.symm hδγ)]
      · rw [critProj_single_of_not_crit K R V hγ, map_zero, zero_apply]
  | succ m =>
    rw [upperIndicator_succ_apply]
    by_cases hδγ : γ = δ
    · subst hδγ
      by_cases hup : upperPartner K V (m + 1) γ = none
      · rw [ite_eq_left hup, Finsupp.single_eq_same]
        cases hlow : lowerPartner K V m γ with
        | none =>
          have hcrit : K.IsCriticalFace V γ.val := isCriticalFace_succ_iff.mpr ⟨hup, hlow⟩
          rw [critProj_single_of_crit K R V hcrit, critIncl_single, Finsupp.single_eq_same,
            ite_eq_right (by simp), add_zero]
        | some α₀ =>
          have hncrit : ¬ K.IsCriticalFace V γ.val := by
            intro hc; have := (isCriticalFace_succ_iff.mp hc).2; rw [hlow] at this; cases this
          rw [critProj_single_of_not_crit K R V hncrit, map_zero, zero_apply, zero_add,
            ite_eq_left Option.isSome_some]
      · rw [ite_eq_right hup]
        have hlow_none : lowerPartner K V m γ = none := by
          by_contra hne
          cases hlow : lowerPartner K V m γ with
          | none => exact hne hlow
          | some _ => exact hup (upperPartner_eq_none_of_lowerPartner_some hlow)
        have hncrit : ¬ K.IsCriticalFace V γ.val := fun hc ↦
          hup (isCriticalFace_succ_iff.mp hc).1
        rw [critProj_single_of_not_crit K R V hncrit, map_zero, zero_apply, hlow_none,
          ite_eq_right (by simp), add_zero]
    · rw [Finsupp.single_eq_of_ne (Ne.symm hδγ), ite_self, ite_self, add_zero]
      by_cases hγ : K.IsCriticalFace V γ.val
      · rw [critProj_single_of_crit K R V hγ, critIncl_single,
          Finsupp.single_eq_of_ne (Ne.symm hδγ)]
      · rw [critProj_single_of_not_crit K R V hγ, map_zero, zero_apply]

variable [LinearOrder ι]

private lemma commute_incidenceSign (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    {q : ℕ} (σ : K.RealizationCell (q + 1)) (α : K.RealizationCell q) (r : R) :
    r * K.incidenceSign R σ α = K.incidenceSign R σ α * r := by
  by_cases h : α.val.val ⊆ σ.val.val
  · obtain ⟨j, rfl⟩ := (σ.exists_face_eq_iff_subset α).mpr h
    rw [K.incidenceSign_apply_face R σ j]
    rcases Nat.even_or_odd (j : ℕ) with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [hm, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one, one_mul]
    · rw [hm, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, mul_neg_one, neg_one_mul]
  · rw [K.incidenceSign_eq_zero_of_not_subset R σ α h, mul_zero, zero_mul]

private lemma boundary_comp_gradientLift_eq (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    (V : K.DiscreteGradientField) (q : ℕ) :
    (TauCeti.OrderedSimplicialChain.boundary R q).comp (K.gradientLift R V q) =
      nonLowerIndicator K R V q - (LinearMap.id - K.downUpStep R V q) := by
  refine Finsupp.lhom_ext' fun γ ↦ LinearMap.ext_ring ?_
  ext δ
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.sub_apply,
    sub_apply, nonLowerIndicator_single_apply, LinearMap.id_apply]
  cases hup : upperPartner K V q γ with
  | none =>
    have hnot := upperPartner_eq_none_iff.mp hup
    rw [gradientLift_single_of_not_lower K R V hnot, map_zero, zero_apply,
      downUpStep_single_of_not_lower K R V hnot, zero_apply, sub_zero]
    by_cases hδγ : δ = γ
    · subst hδγ
      rw [ite_eq_left hup, sub_self]
    · rw [Finsupp.single_eq_of_ne hδγ, ite_self, sub_zero]
  | some β =>
    have hpair := upperPartner_eq_some_iff.mp hup
    rw [gradientLift_single_of_pair K R V hpair, map_smul,
      TauCeti.OrderedSimplicialChain.boundary_single_one, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, ← incidenceSign_def, downUpStep_single_apply_of_pair K R V hpair]
    by_cases hδγ : δ = γ
    · subst hδγ
      obtain ⟨u, _, hlow, hup'⟩ := hpair
      have hsub : δ.val.val ⊆ β.val.val := by
        rw [← congrArg Subtype.val hlow, ← congrArg Subtype.val hup']
        exact u.subset
      rw [ite_eq_right (by simp [hup]), zero_sub, Finsupp.single_eq_same, ite_eq_left rfl,
        sub_zero, neg_mul, K.incidenceSign_mul_self R hsub]
    · rw [Finsupp.single_eq_of_ne hδγ, ite_self, zero_sub, ite_eq_right hδγ, zero_sub,
        neg_neg, neg_mul]

/-- The linear gradient-flow projection
`P_q = critProj ∘ₗ downUpFlow : C_q(K; R) →ₗ[R] C_q^V(K; R)`. -/
def morseChainProjectionLinear (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (R : Type v) [Ring R] (V : K.DiscreteGradientField) (q : ℕ) :
    TauCeti.OrderedSimplicialChain K R q →ₗ[R] K.MorseChain R V q :=
  (critProj K R V q).comp (K.downUpFlow R V q)

/-- Component evaluation of `morseChainProjectionLinear` on a chain `x` at a critical cell `α`. -/
@[simp]
theorem morseChainProjectionLinear_apply (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] (V : K.DiscreteGradientField)
    {q : ℕ} (x : TauCeti.OrderedSimplicialChain K R q) (α : K.CriticalCell V q) :
    (K.morseChainProjectionLinear R V q x) α = (K.downUpFlow R V q x) α.val := by
  rfl

/-- Component evaluation of `morseChainProjectionLinear` on a basis cell `γ` at a critical cell
`α`. -/
theorem morseChainProjectionLinear_single_apply (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] (V : K.DiscreteGradientField)
    {q : ℕ} (γ : K.RealizationCell q) (α : K.CriticalCell V q) :
    (K.morseChainProjectionLinear R V q (Finsupp.single γ 1)) α = K.downUpCoeff R V γ α.val := by
  rw [morseChainProjectionLinear_apply, downUpCoeff_def]

/-- The linear chain homotopy map
`H_q = gradientLift_q ∘ₗ downUpFlow_q : C_q(K; R) →ₗ[R] C_{q+1}(K; R)`. -/
def morseChainHomotopyLinear (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (R : Type v) [Ring R] (V : K.DiscreteGradientField) (q : ℕ) :
    TauCeti.OrderedSimplicialChain K R q →ₗ[R] TauCeti.OrderedSimplicialChain K R (q + 1) :=
  (K.gradientLift R V q).comp (K.downUpFlow R V q)

/-- Definitional unfolding of `morseChainHomotopyLinear`. -/
theorem morseChainHomotopyLinear_def (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] (V : K.DiscreteGradientField)
    (q : ℕ) :
    K.morseChainHomotopyLinear R V q = (K.gradientLift R V q).comp (K.downUpFlow R V q) := by
  rfl

/-- Vanishing of `morseChainHomotopyLinear x` at any `(q + 1)`-cell `σ` with no lower partner in
`V`. -/
theorem morseChainHomotopyLinear_apply_eq_zero_of_not_upper (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] (V : K.DiscreteGradientField)
    {q : ℕ} (x : TauCeti.OrderedSimplicialChain K R q) {σ : K.RealizationCell (q + 1)}
    (hnot : ∀ u ∈ V.pairs, u.upper ≠ σ.val) :
    (K.morseChainHomotopyLinear R V q x) σ = 0 := by
  classical
  let _ := Fintype.ofFinite (K.RealizationCell q)
  let y := K.downUpFlow R V q x
  have hy : y = ∑ α : K.RealizationCell q, y α • Finsupp.single α 1 := by
    conv_lhs => rw [← Finsupp.univ_sum_single y]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [morseChainHomotopyLinear_def, LinearMap.coe_comp, Function.comp_apply]
  change (K.gradientLift R V q y) σ = 0
  rw [hy, map_sum, sum_apply]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, gradientLift_single_apply,
    ite_eq_right (fun ⟨u, hu, _, hup⟩ ↦ hnot u hu hup), mul_zero]

/-- Component evaluation of `morseChainHomotopyLinear x` at a paired upper cell `σ` with
`(γ, σ) ∈ V.pairs`. -/
theorem morseChainHomotopyLinear_apply_of_pair (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] (V : K.DiscreteGradientField)
    {q : ℕ} (x : TauCeti.OrderedSimplicialChain K R q) {γ : K.RealizationCell q}
    {σ : K.RealizationCell (q + 1)}
    (hpair : ∃ u ∈ V.pairs, u.lower = γ.val ∧ u.upper = σ.val) :
    (K.morseChainHomotopyLinear R V q x) σ =
      - K.incidenceSign R σ γ * (K.downUpFlow R V q x) γ := by
  classical
  let _ := Fintype.ofFinite (K.RealizationCell q)
  let y := K.downUpFlow R V q x
  have hy : y = ∑ α : K.RealizationCell q, y α • Finsupp.single α 1 := by
    conv_lhs => rw [← Finsupp.univ_sum_single y]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [morseChainHomotopyLinear_def, LinearMap.coe_comp, Function.comp_apply]
  change (K.gradientLift R V q y) σ = - K.incidenceSign R σ γ * y γ
  conv_lhs => rw [hy]
  rw [map_sum, sum_apply, Finset.sum_eq_single γ]
  · rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, gradientLift_single_apply,
      ite_eq_left hpair, mul_neg, neg_mul, commute_incidenceSign]
  · intro α _ hne
    rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, gradientLift_single_apply,
      ite_eq_right ?_, mul_zero]
    rintro ⟨u, hu, hl, hup⟩
    obtain ⟨u₀, hu₀, hl₀, hup₀⟩ := hpair
    have heq := V.isMatching.eq_of_upper_eq hu hu₀ (hup.trans hup₀.symm)
    exact hne (RealizationCell.ext (by
      rw [← congrArg Subtype.val hl, ← congrArg Subtype.val hl₀, heq]))
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- The discrete Morse boundary linear map `∂_q^V : C_{q + 1}^V(K; R) →ₗ[R] C_q^V(K; R)`. -/
def morseBoundaryLinear (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (R : Type v) [Ring R] (V : K.DiscreteGradientField) (q : ℕ) :
    K.MorseChain R V (q + 1) →ₗ[R] K.MorseChain R V q :=
  (K.morseChainProjectionLinear R V q).comp
    ((TauCeti.OrderedSimplicialChain.boundary R q).comp (critIncl K R V (q + 1)))

/-- Component evaluation of `morseBoundaryLinear` on a single critical cell `σ` at `α`. -/
@[simp]
theorem morseBoundaryLinear_single_apply (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] (V : K.DiscreteGradientField)
    {q : ℕ} (σ : K.CriticalCell V (q + 1)) (α : K.CriticalCell V q) :
    (K.morseBoundaryLinear R V q (Finsupp.single σ 1)) α =
      K.morseBoundaryCoeff R V q σ.val α.val := by
  rw [morseBoundaryLinear, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_comp,
    Function.comp_apply, critIncl_single, TauCeti.OrderedSimplicialChain.boundary_single_one,
    morseChainProjectionLinear_apply, morseBoundaryCoeff_def]

/-- Basis expansion of `morseBoundaryLinear` on a single critical `(q + 1)`-cell `σ`. -/
theorem morseBoundaryLinear_single_eq_sum (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] (V : K.DiscreteGradientField)
    {q : ℕ} (σ : K.CriticalCell V (q + 1)) :
    K.morseBoundaryLinear R V q (Finsupp.single σ 1) =
      by
        classical
        let _ := Fintype.ofFinite (K.CriticalCell V q)
        exact ∑ α : K.CriticalCell V q,
          K.morseBoundaryCoeff R V q σ.val α.val • Finsupp.single α 1 := by
  classical
  let _ := Fintype.ofFinite (K.CriticalCell V q)
  ext α
  rw [morseBoundaryLinear_single_apply, sum_apply]
  simp [Finsupp.single_apply]

/-- The linear inclusion map `I_q : C_q^V(K; R) →ₗ[R] C_q(K; R)` into the ordered simplicial chain
complex, given by `critIncl` in degree `0` and `critIncl + H_{q-1} ∘ ∂_{q-1} ∘ critIncl` in
positive degrees. -/
def morseChainInclusionLinear (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (R : Type v) [Ring R] (V : K.DiscreteGradientField) :
    (q : ℕ) → K.MorseChain R V q →ₗ[R] TauCeti.OrderedSimplicialChain K R q
  | 0 => critIncl K R V 0
  | q + 1 =>
      critIncl K R V (q + 1) +
        (K.morseChainHomotopyLinear R V q).comp
          ((TauCeti.OrderedSimplicialChain.boundary R q).comp (critIncl K R V (q + 1)))

/-- Evaluation of `morseChainInclusionLinear` in degree `0` on a single critical cell. -/
@[simp]
theorem morseChainInclusionLinear_zero_single (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] (V : K.DiscreteGradientField)
    (α : K.CriticalCell V 0) (r : R) :
    K.morseChainInclusionLinear R V 0 (Finsupp.single α r) = Finsupp.single α.val r :=
  critIncl_single K R V 0 α r

/-- Component evaluation of `morseChainInclusionLinear` in degree `0`. -/
theorem morseChainInclusionLinear_zero_single_apply (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] (V : K.DiscreteGradientField)
    (α : K.CriticalCell V 0) (γ : K.RealizationCell 0) :
    (K.morseChainInclusionLinear R V 0 (Finsupp.single α 1)) γ =
      by
        classical
        exact if α.val = γ then 1 else 0 := by
  classical
  rw [morseChainInclusionLinear_zero_single, Finsupp.single_apply]
  by_cases h : α.val = γ
  · rw [ite_eq_left h.symm, ite_eq_left h]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

/-- Evaluation of `morseChainInclusionLinear` in degree `q + 1` on a single critical cell. -/
theorem morseChainInclusionLinear_succ_single (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] (V : K.DiscreteGradientField)
    (q : ℕ) (σ : K.CriticalCell V (q + 1)) :
    K.morseChainInclusionLinear R V (q + 1) (Finsupp.single σ 1) =
      Finsupp.single σ.val 1 +
        K.morseChainHomotopyLinear R V q (TauCeti.OrderedSimplicialChain.boundaryCell R σ.val) := by
  rw [morseChainInclusionLinear, LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.coe_comp, Function.comp_apply, critIncl_single,
    TauCeti.OrderedSimplicialChain.boundary_single_one]

/-- Component evaluation of `morseChainInclusionLinear` in degree `q + 1` at a cell `τ` with no
lower partner in `V`. -/
theorem morseChainInclusionLinear_succ_single_apply_of_not_upper
    (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R]
    (V : K.DiscreteGradientField) {q : ℕ} (σ : K.CriticalCell V (q + 1))
    {τ : K.RealizationCell (q + 1)} (hnot : ∀ u ∈ V.pairs, u.upper ≠ τ.val) :
    (K.morseChainInclusionLinear R V (q + 1) (Finsupp.single σ 1)) τ =
      by
        classical
        exact if σ.val = τ then 1 else 0 := by
  classical
  rw [morseChainInclusionLinear_succ_single, add_apply, Finsupp.single_apply,
    K.morseChainHomotopyLinear_apply_eq_zero_of_not_upper R V _ hnot, add_zero]
  by_cases h : σ.val = τ
  · rw [ite_eq_left h.symm, ite_eq_left h]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

/-- Component evaluation of `morseChainInclusionLinear` in degree `q + 1` at a paired upper cell
`τ` with `(γ, τ) ∈ V.pairs`. -/
theorem morseChainInclusionLinear_succ_single_apply_of_pair (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] (V : K.DiscreteGradientField)
    {q : ℕ} (σ : K.CriticalCell V (q + 1)) {γ : K.RealizationCell q}
    {τ : K.RealizationCell (q + 1)}
    (hpair : ∃ u ∈ V.pairs, u.lower = γ.val ∧ u.upper = τ.val) :
    (K.morseChainInclusionLinear R V (q + 1) (Finsupp.single σ 1)) τ =
      (by
        classical
        exact if σ.val = τ then 1 else 0) -
        K.incidenceSign R τ γ * K.morseBoundaryCoeff R V q σ.val γ := by
  classical
  rw [morseChainInclusionLinear_succ_single, add_apply, Finsupp.single_apply,
    K.morseChainHomotopyLinear_apply_of_pair R V _ hpair, ← morseBoundaryCoeff_def, neg_mul,
    sub_eq_add_neg]
  by_cases h : σ.val = τ
  · rw [ite_eq_left h.symm, ite_eq_left h]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

/-! ### 2. Strong deformation retraction and chain-complex homotopy equivalence -/

private lemma id_add_boundary_comp_homotopy (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] (V : K.DiscreteGradientField)
    (q : ℕ) :
    LinearMap.id +
      (TauCeti.OrderedSimplicialChain.boundary R q).comp (K.morseChainHomotopyLinear R V q) =
      (nonLowerIndicator K R V q).comp (K.downUpFlow R V q) := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.coe_comp, Function.comp_apply,
    morseChainHomotopyLinear_def]
  rw [← LinearMap.comp_apply (TauCeti.OrderedSimplicialChain.boundary R q),
    boundary_comp_gradientLift_eq, LinearMap.sub_apply,
    ← LinearMap.comp_apply (LinearMap.id - K.downUpStep R V q) (K.downUpFlow R V q),
    downUpFlow_id_sub_step, LinearMap.id_apply, add_sub_cancel]

private lemma morseChainProjectionLinear_comp_boundary_comp_gradientLift
    (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R]
    (V : K.DiscreteGradientField) (q : ℕ) :
    (K.morseChainProjectionLinear R V q).comp
      ((TauCeti.OrderedSimplicialChain.boundary R q).comp (K.gradientLift R V q)) = 0 := by
  refine Finsupp.lhom_ext' fun γ ↦ LinearMap.ext_ring ?_
  ext α
  unfold morseChainProjectionLinear
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply,
    zero_apply, critProj_apply]
  rw [← LinearMap.comp_apply (TauCeti.OrderedSimplicialChain.boundary R q),
    boundary_comp_gradientLift_eq, LinearMap.sub_apply, map_sub,
    ← LinearMap.comp_apply (K.downUpFlow R V q) (LinearMap.id - K.downUpStep R V q),
    id_sub_step_comp_downUpFlow, LinearMap.id_apply, sub_apply]
  by_cases hup : upperPartner K V q γ = none
  · have hnot := upperPartner_eq_none_iff.mp hup
    have hnl : nonLowerIndicator K R V q (Finsupp.single γ (1 : R)) = Finsupp.single γ 1 := by
      ext δ
      rw [nonLowerIndicator_single_apply]
      by_cases hδγ : δ = γ
      · subst hδγ; rw [ite_eq_left hup]
      · rw [Finsupp.single_eq_of_ne hδγ, ite_self]
    rw [hnl, K.downUpFlow_single_eq_self_of_not_lower R V hnot, sub_self]
  · have hnl : nonLowerIndicator K R V q (Finsupp.single γ (1 : R)) = 0 := by
      ext δ
      rw [nonLowerIndicator_single_apply, zero_apply]
      by_cases hδγ : δ = γ
      · subst hδγ; rw [ite_eq_right hup]
      · rw [Finsupp.single_eq_of_ne hδγ, ite_self]
    rw [hnl, map_zero, zero_apply, zero_sub, neg_eq_zero]
    refine Finsupp.single_eq_of_ne fun h ↦ ?_
    have hcrit := α.property
    rw [h] at hcrit
    cases q with
    | zero => exact hup (isCriticalFace_zero_iff.mp hcrit)
    | succ m => exact hup (isCriticalFace_succ_iff.mp hcrit).1

private lemma morseChainProjectionLinear_comp_boundary_comp_upperIndicator
    (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R]
    (V : K.DiscreteGradientField) (q : ℕ) :
    (K.morseChainProjectionLinear R V q).comp
      ((TauCeti.OrderedSimplicialChain.boundary R q).comp (upperIndicator K R V (q + 1))) = 0 := by
  refine Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
  cases hlow : lowerPartner K V q σ with
  | none =>
    have hzero : upperIndicator K R V (q + 1) (Finsupp.single σ 1) = 0 := by
      ext τ
      rw [upperIndicator_succ_apply, zero_apply]
      by_cases hτσ : σ = τ
      · subst hτσ; simp [hlow]
      · rw [Finsupp.single_eq_of_ne (Ne.symm hτσ), ite_self]
    rw [hzero, map_zero, map_zero]
  | some γ =>
    obtain ⟨u, hu, hl, hup⟩ := lowerPartner_eq_some_iff.mp hlow
    have hind : upperIndicator K R V (q + 1) (Finsupp.single σ 1) = Finsupp.single σ 1 := by
      ext τ
      rw [upperIndicator_succ_apply]
      by_cases hτσ : σ = τ
      · subst hτσ; rw [hlow, Option.isSome_some, ite_eq_left rfl]
      · rw [Finsupp.single_eq_of_ne (Ne.symm hτσ), ite_self]
    have hsub : γ.val.val ⊆ σ.val.val := by
      rw [← congrArg Subtype.val hl, ← congrArg Subtype.val hup]
      exact u.subset
    have hgl : Finsupp.single σ 1 =
        (- K.incidenceSign R σ γ) • K.gradientLift R V q (Finsupp.single γ 1) := by
      rw [gradientLift_single_of_pair K R V ⟨u, hu, hl, hup⟩, smul_smul, neg_mul_neg,
        K.incidenceSign_mul_self R hsub, one_smul]
    rw [hind, hgl, map_smul, map_smul]
    have hz := LinearMap.congr_fun
      (morseChainProjectionLinear_comp_boundary_comp_gradientLift K R V q) (Finsupp.single γ 1)
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply] at hz
    rw [hz, smul_zero]

/-- **Chain-map property of the gradient-flow projection**:
`P_q ∘ₗ ∂_q = ∂_q^V ∘ₗ P_{q + 1}`. -/
theorem morseChainProjectionLinear_comp_boundary (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] (V : K.DiscreteGradientField)
    (q : ℕ) :
    (K.morseChainProjectionLinear R V q).comp (TauCeti.OrderedSimplicialChain.boundary R q) =
      (K.morseBoundaryLinear R V q).comp (K.morseChainProjectionLinear R V (q + 1)) := by
  have hid : LinearMap.id =
      (nonLowerIndicator K R V (q + 1)).comp (K.downUpFlow R V (q + 1)) -
        (TauCeti.OrderedSimplicialChain.boundary R (q + 1)).comp
          (K.morseChainHomotopyLinear R V (q + 1)) := by
    rw [← id_add_boundary_comp_homotopy, add_sub_cancel_right]
  have hbb :
      (K.morseChainProjectionLinear R V q).comp
        ((TauCeti.OrderedSimplicialChain.boundary R q).comp
          ((TauCeti.OrderedSimplicialChain.boundary R (q + 1)).comp
            (K.morseChainHomotopyLinear R V (q + 1)))) = 0 := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply]
    rw [← LinearMap.comp_apply (TauCeti.OrderedSimplicialChain.boundary R q),
      TauCeti.OrderedSimplicialChain.boundary_boundary R q, LinearMap.zero_apply, map_zero]
  have hU :
      (K.morseChainProjectionLinear R V q).comp
        ((TauCeti.OrderedSimplicialChain.boundary R q).comp
          ((upperIndicator K R V (q + 1)).comp (K.downUpFlow R V (q + 1)))) = 0 := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply]
    rw [← LinearMap.comp_apply (TauCeti.OrderedSimplicialChain.boundary R q),
      ← LinearMap.comp_apply (K.morseChainProjectionLinear R V q),
      morseChainProjectionLinear_comp_boundary_comp_upperIndicator, LinearMap.zero_apply]
  calc
    (K.morseChainProjectionLinear R V q).comp (TauCeti.OrderedSimplicialChain.boundary R q)
        = (K.morseChainProjectionLinear R V q).comp
            ((TauCeti.OrderedSimplicialChain.boundary R q).comp LinearMap.id) := by
          rw [LinearMap.comp_id]
    _ = (K.morseChainProjectionLinear R V q).comp
          ((TauCeti.OrderedSimplicialChain.boundary R q).comp
            ((nonLowerIndicator K R V (q + 1)).comp (K.downUpFlow R V (q + 1)))) -
          (K.morseChainProjectionLinear R V q).comp
            ((TauCeti.OrderedSimplicialChain.boundary R q).comp
              ((TauCeti.OrderedSimplicialChain.boundary R (q + 1)).comp
                (K.morseChainHomotopyLinear R V (q + 1)))) := by
          rw [hid, LinearMap.comp_sub, LinearMap.comp_sub]
    _ = (K.morseChainProjectionLinear R V q).comp
          ((TauCeti.OrderedSimplicialChain.boundary R q).comp
            ((nonLowerIndicator K R V (q + 1)).comp (K.downUpFlow R V (q + 1)))) := by
          rw [hbb, sub_zero]
    _ = (K.morseChainProjectionLinear R V q).comp
          ((TauCeti.OrderedSimplicialChain.boundary R q).comp
            (((critIncl K R V (q + 1)).comp (critProj K R V (q + 1))).comp
              (K.downUpFlow R V (q + 1)))) := by
          rw [nonLowerIndicator_eq_crit_add_upper, LinearMap.add_comp, LinearMap.comp_add,
            LinearMap.comp_add, hU, add_zero]
    _ = (K.morseBoundaryLinear R V q).comp (K.morseChainProjectionLinear R V (q + 1)) := by
          unfold morseBoundaryLinear morseChainProjectionLinear
          simp only [LinearMap.comp_assoc]

private lemma morseChainProjectionLinear_comp_critIncl (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] (V : K.DiscreteGradientField)
    (q : ℕ) :
    (K.morseChainProjectionLinear R V q).comp (critIncl K R V q) = LinearMap.id := by
  refine Finsupp.lhom_ext' fun α ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.id_apply]
  unfold morseChainProjectionLinear
  rw [LinearMap.coe_comp, Function.comp_apply, critIncl_single,
    K.downUpFlow_single_eq_self_of_not_lower R V fun u hu hlow ↦
      ((K.isCriticalFace_iff.mp α.property) u hu).1 hlow.symm,
    ← critIncl_single K R V q α 1, ← LinearMap.comp_apply (critProj K R V q),
    critProj_comp_critIncl, LinearMap.id_apply]

/-- **Fundamental chain-complex relation `∂_q^V ∘ ∂_{q + 1}^V = 0`**. -/
theorem morseBoundaryLinear_comp_morseBoundaryLinear (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] (V : K.DiscreteGradientField)
    (q : ℕ) :
    (K.morseBoundaryLinear R V q).comp (K.morseBoundaryLinear R V (q + 1)) = 0 := by
  refine LinearMap.ext fun y ↦ ?_
  have hy : y = K.morseChainProjectionLinear R V (q + 2) (critIncl K R V (q + 2) y) :=
    (LinearMap.congr_fun (morseChainProjectionLinear_comp_critIncl K R V (q + 2)) y).symm
  rw [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply]
  conv_lhs => rw [hy]
  rw [← LinearMap.comp_apply (K.morseBoundaryLinear R V (q + 1)),
    ← morseChainProjectionLinear_comp_boundary, LinearMap.comp_apply,
    ← LinearMap.comp_apply (K.morseBoundaryLinear R V q),
    ← morseChainProjectionLinear_comp_boundary, LinearMap.comp_apply,
    ← LinearMap.comp_apply (TauCeti.OrderedSimplicialChain.boundary R q),
    TauCeti.OrderedSimplicialChain.boundary_boundary R q, LinearMap.zero_apply, map_zero]

private lemma morseChainProjectionLinear_comp_homotopyLinear (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] (V : K.DiscreteGradientField)
    (q : ℕ) :
    (K.morseChainProjectionLinear R V (q + 1)).comp (K.morseChainHomotopyLinear R V q) = 0 := by
  refine Finsupp.lhom_ext' fun α ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
  unfold morseChainHomotopyLinear morseChainProjectionLinear
  let y := K.downUpFlow R V q (Finsupp.single α 1)
  change critProj K R V (q + 1) (K.downUpFlow R V (q + 1) (K.gradientLift R V q y)) = 0
  let _ := Fintype.ofFinite (K.RealizationCell q)
  have hy : y = ∑ γ : K.RealizationCell q, y γ • Finsupp.single γ 1 := by
    conv_lhs => rw [← Finsupp.univ_sum_single y]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  conv_lhs => rw [hy]
  simp_rw [map_sum, map_smul]
  refine Finset.sum_eq_zero fun γ _ ↦ ?_
  cases hup : upperPartner K V q γ with
  | none =>
    rw [gradientLift_single_of_not_lower K R V (upperPartner_eq_none_iff.mp hup), map_zero,
      map_zero, smul_zero]
  | some β =>
    have hp := upperPartner_eq_some_iff.mp hup
    have hlow : lowerPartner K V q β = some γ := lowerPartner_eq_some_iff.mpr hp
    have hnot : ∀ u ∈ V.pairs, u.lower ≠ β.val :=
      upperPartner_eq_none_iff.mp (upperPartner_eq_none_of_lowerPartner_some hlow)
    rw [gradientLift_single_of_pair K R V hp, map_smul,
      K.downUpFlow_single_eq_self_of_not_lower R V hnot, map_smul]
    have hncrit : ¬ K.IsCriticalFace V β.val := fun hc ↦ by
      obtain ⟨u, hu, _, hup'⟩ := hp
      exact ((K.isCriticalFace_iff.mp hc) u hu).2 hup'.symm
    rw [critProj_single_of_not_crit K R V hncrit, smul_zero, smul_zero]

/-- **Projection-inclusion left inverse**: `P_q ∘ₗ I_q = id` in every degree `q`. -/
theorem morseChainProjectionLinear_comp_inclusionLinear (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] (V : K.DiscreteGradientField)
    (q : ℕ) :
    (K.morseChainProjectionLinear R V q).comp
      (K.morseChainInclusionLinear R V q) = LinearMap.id := by
  cases q with
  | zero => exact morseChainProjectionLinear_comp_critIncl K R V 0
  | succ m =>
    rw [morseChainInclusionLinear, LinearMap.comp_add,
      morseChainProjectionLinear_comp_critIncl, ← LinearMap.comp_assoc,
      morseChainProjectionLinear_comp_homotopyLinear, LinearMap.zero_comp, add_zero]

private lemma homotopyLinear_comp_boundary_comp_upperIndicator (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] (V : K.DiscreteGradientField)
    (q : ℕ) :
    (K.morseChainHomotopyLinear R V q).comp
      ((TauCeti.OrderedSimplicialChain.boundary R q).comp (upperIndicator K R V (q + 1))) =
      - upperIndicator K R V (q + 1) := by
  refine Finsupp.lhom_ext' fun σ ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply, LinearMap.neg_apply]
  cases hlow : lowerPartner K V q σ with
  | none =>
    have hzero : upperIndicator K R V (q + 1) (Finsupp.single σ 1) = 0 := by
      ext τ
      rw [upperIndicator_succ_apply, zero_apply]
      by_cases hτσ : σ = τ
      · subst hτσ; simp [hlow]
      · rw [Finsupp.single_eq_of_ne (Ne.symm hτσ), ite_self]
    rw [hzero, map_zero, map_zero, neg_zero]
  | some γ =>
    obtain ⟨u, hu, hl, hup⟩ := lowerPartner_eq_some_iff.mp hlow
    have hind : upperIndicator K R V (q + 1) (Finsupp.single σ 1) = Finsupp.single σ 1 := by
      ext τ
      rw [upperIndicator_succ_apply]
      by_cases hτσ : σ = τ
      · subst hτσ; rw [hlow, Option.isSome_some, ite_eq_left rfl]
      · rw [Finsupp.single_eq_of_ne (Ne.symm hτσ), ite_self]
    have hsub : γ.val.val ⊆ σ.val.val := by
      rw [← congrArg Subtype.val hl, ← congrArg Subtype.val hup]
      exact u.subset
    let d_sub :
        TauCeti.OrderedSimplicialChain K R q →ₗ[R] TauCeti.OrderedSimplicialChain K R q :=
      LinearMap.id - K.downUpStep R V q
    have hbd : TauCeti.OrderedSimplicialChain.boundary R q (Finsupp.single σ 1) =
        K.incidenceSign R σ γ • d_sub (Finsupp.single γ 1) := by
      ext δ
      rw [TauCeti.OrderedSimplicialChain.boundary_single_one, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, LinearMap.sub_apply, LinearMap.id_apply, sub_apply,
        downUpStep_single_apply_of_pair K R V ⟨u, hu, hl, hup⟩, ← incidenceSign_def]
      by_cases hδγ : δ = γ
      · subst hδγ
        rw [Finsupp.single_eq_same, ite_eq_left rfl, sub_zero, mul_one]
      · rw [Finsupp.single_eq_of_ne hδγ, ite_eq_right hδγ, zero_sub, neg_mul, neg_neg,
          ← mul_assoc, K.incidenceSign_mul_self R hsub, one_mul]
    rw [hind, hbd, morseChainHomotopyLinear_def, LinearMap.coe_comp, Function.comp_apply,
      map_smul, ← LinearMap.comp_apply (K.downUpFlow R V q) d_sub, id_sub_step_comp_downUpFlow,
      LinearMap.id_apply, map_smul, gradientLift_single_of_pair K R V ⟨u, hu, hl, hup⟩,
      smul_smul, mul_neg, K.incidenceSign_mul_self R hsub, ← neg_one_smul R]
    simp

/-- Degree-`0` homotopy relation `I_0 ∘ₗ P_0 = id + ∂_0 ∘ₗ H_0`. -/
theorem morseChainInclusionLinear_comp_projectionLinear_zero (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] (V : K.DiscreteGradientField) :
    (K.morseChainInclusionLinear R V 0).comp (K.morseChainProjectionLinear R V 0) =
      LinearMap.id +
        (TauCeti.OrderedSimplicialChain.boundary R 0).comp (K.morseChainHomotopyLinear R V 0) := by
  rw [id_add_boundary_comp_homotopy, nonLowerIndicator_eq_crit_add_upper, upperIndicator_zero,
    add_zero, morseChainInclusionLinear]
  unfold morseChainProjectionLinear
  exact (LinearMap.comp_assoc _ _ _).symm

/-- Positive-degree homotopy relation
`I_{q+1} ∘ₗ P_{q+1} = id + ∂_{q+1} ∘ₗ H_{q+1} + H_q ∘ₗ ∂_q`. -/
theorem morseChainInclusionLinear_comp_projectionLinear_succ (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] (V : K.DiscreteGradientField)
    (q : ℕ) :
    (K.morseChainInclusionLinear R V (q + 1)).comp (K.morseChainProjectionLinear R V (q + 1)) =
      LinearMap.id +
        (TauCeti.OrderedSimplicialChain.boundary R (q + 1)).comp
          (K.morseChainHomotopyLinear R V (q + 1)) +
        (K.morseChainHomotopyLinear R V q).comp (TauCeti.OrderedSimplicialChain.boundary R q) := by
  have hbase := id_add_boundary_comp_homotopy K R V (q + 1)
  have hbb :
      (K.morseChainHomotopyLinear R V q).comp
        ((TauCeti.OrderedSimplicialChain.boundary R q).comp
          ((TauCeti.OrderedSimplicialChain.boundary R (q + 1)).comp
            (K.morseChainHomotopyLinear R V (q + 1)))) = 0 := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply]
    rw [← LinearMap.comp_apply (TauCeti.OrderedSimplicialChain.boundary R q),
      TauCeti.OrderedSimplicialChain.boundary_boundary R q, LinearMap.zero_apply, map_zero]
  have hU :
      (K.morseChainHomotopyLinear R V q).comp
        ((TauCeti.OrderedSimplicialChain.boundary R q).comp
          ((upperIndicator K R V (q + 1)).comp (K.downUpFlow R V (q + 1)))) =
        -((upperIndicator K R V (q + 1)).comp (K.downUpFlow R V (q + 1))) := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.neg_apply]
    rw [← LinearMap.comp_apply (TauCeti.OrderedSimplicialChain.boundary R q),
      ← LinearMap.comp_apply (K.morseChainHomotopyLinear R V q),
      homotopyLinear_comp_boundary_comp_upperIndicator, LinearMap.neg_apply]
  have h1 : (K.morseChainHomotopyLinear R V q).comp (TauCeti.OrderedSimplicialChain.boundary R q) =
      (K.morseChainHomotopyLinear R V q).comp
        ((TauCeti.OrderedSimplicialChain.boundary R q).comp
          (((critIncl K R V (q + 1)).comp (critProj K R V (q + 1))).comp
            (K.downUpFlow R V (q + 1)))) -
        (upperIndicator K R V (q + 1)).comp (K.downUpFlow R V (q + 1)) := by
    calc
      (K.morseChainHomotopyLinear R V q).comp (TauCeti.OrderedSimplicialChain.boundary R q)
          = (K.morseChainHomotopyLinear R V q).comp
              ((TauCeti.OrderedSimplicialChain.boundary R q).comp LinearMap.id) := by
            rw [LinearMap.comp_id]
      _ = (K.morseChainHomotopyLinear R V q).comp
            ((TauCeti.OrderedSimplicialChain.boundary R q).comp
              (LinearMap.id +
                (TauCeti.OrderedSimplicialChain.boundary R (q + 1)).comp
                  (K.morseChainHomotopyLinear R V (q + 1)))) := by
            rw [LinearMap.comp_add, LinearMap.comp_add, hbb, add_zero]
      _ = (K.morseChainHomotopyLinear R V q).comp
            ((TauCeti.OrderedSimplicialChain.boundary R q).comp
              ((nonLowerIndicator K R V (q + 1)).comp (K.downUpFlow R V (q + 1)))) := by
            rw [hbase]
      _ = _ := by
            rw [nonLowerIndicator_eq_crit_add_upper, LinearMap.add_comp, LinearMap.comp_add,
              LinearMap.comp_add, hU, sub_eq_add_neg]
  rw [hbase, nonLowerIndicator_eq_crit_add_upper, LinearMap.add_comp]
  have hsum :
      ((critIncl K R V (q + 1)).comp (critProj K R V (q + 1))).comp (K.downUpFlow R V (q + 1)) +
        (upperIndicator K R V (q + 1)).comp (K.downUpFlow R V (q + 1)) +
        (K.morseChainHomotopyLinear R V q).comp (TauCeti.OrderedSimplicialChain.boundary R q) =
      (K.morseChainInclusionLinear R V (q + 1)).comp
        (K.morseChainProjectionLinear R V (q + 1)) := by
    rw [h1]
    unfold morseChainInclusionLinear morseChainProjectionLinear
    simp only [LinearMap.add_comp, LinearMap.comp_assoc]
    abel
  exact hsum.symm

/-- **Chain-map property of the inclusion**:
`∂_q ∘ₗ I_{q + 1} = I_q ∘ₗ ∂_q^V`. -/
theorem boundary_comp_morseChainInclusionLinear (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] (V : K.DiscreteGradientField)
    (q : ℕ) :
    (TauCeti.OrderedSimplicialChain.boundary R q).comp
      (K.morseChainInclusionLinear R V (q + 1)) =
      (K.morseChainInclusionLinear R V q).comp (K.morseBoundaryLinear R V q) := by
  cases q with
  | zero =>
    calc
      (TauCeti.OrderedSimplicialChain.boundary R 0).comp (K.morseChainInclusionLinear R V 1)
          = (LinearMap.id +
              (TauCeti.OrderedSimplicialChain.boundary R 0).comp
                (K.morseChainHomotopyLinear R V 0)).comp
              ((TauCeti.OrderedSimplicialChain.boundary R 0).comp (critIncl K R V 1)) := by
            rw [morseChainInclusionLinear, LinearMap.comp_add, LinearMap.add_comp,
              LinearMap.id_comp, LinearMap.comp_assoc]
      _ = ((K.morseChainInclusionLinear R V 0).comp (K.morseChainProjectionLinear R V 0)).comp
            ((TauCeti.OrderedSimplicialChain.boundary R 0).comp (critIncl K R V 1)) := by
            rw [morseChainInclusionLinear_comp_projectionLinear_zero]
      _ = (K.morseChainInclusionLinear R V 0).comp (K.morseBoundaryLinear R V 0) := by
            simp only [morseBoundaryLinear, LinearMap.comp_assoc]
  | succ m =>
    have hbb :
        ((K.morseChainHomotopyLinear R V m).comp (TauCeti.OrderedSimplicialChain.boundary R m)).comp
          ((TauCeti.OrderedSimplicialChain.boundary R (m + 1)).comp (critIncl K R V (m + 2))) =
          0 := by
      refine LinearMap.ext fun x ↦ ?_
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply]
      rw [← LinearMap.comp_apply (TauCeti.OrderedSimplicialChain.boundary R m),
        TauCeti.OrderedSimplicialChain.boundary_boundary R m, LinearMap.zero_apply, map_zero]
    calc
      (TauCeti.OrderedSimplicialChain.boundary R (m + 1)).comp
          (K.morseChainInclusionLinear R V (m + 2))
          = (LinearMap.id +
              (TauCeti.OrderedSimplicialChain.boundary R (m + 1)).comp
                (K.morseChainHomotopyLinear R V (m + 1)) +
              (K.morseChainHomotopyLinear R V m).comp
                (TauCeti.OrderedSimplicialChain.boundary R m)).comp
              ((TauCeti.OrderedSimplicialChain.boundary R (m + 1)).comp
                (critIncl K R V (m + 2))) := by
            rw [morseChainInclusionLinear, LinearMap.comp_add, LinearMap.add_comp,
              LinearMap.add_comp, LinearMap.id_comp, hbb, add_zero, LinearMap.comp_assoc]
      _ = ((K.morseChainInclusionLinear R V (m + 1)).comp
            (K.morseChainProjectionLinear R V (m + 1))).comp
            ((TauCeti.OrderedSimplicialChain.boundary R (m + 1)).comp
              (critIncl K R V (m + 2))) := by
            rw [morseChainInclusionLinear_comp_projectionLinear_succ]
      _ = (K.morseChainInclusionLinear R V (m + 1)).comp (K.morseBoundaryLinear R V (m + 1)) := by
            simp only [morseBoundaryLinear, LinearMap.comp_assoc]

/-- **Forman's discrete Morse chain complex** `C_*^V(K; R)` in `ChainComplex (ModuleCat R) ℕ`. -/
@[expose]
def discreteMorseChainComplex (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (R : Type v) [Ring R] (V : K.DiscreteGradientField) :
    ChainComplex (ModuleCat.{max u v} R) ℕ :=
  ChainComplex.of (fun q ↦ ModuleCat.of R (K.MorseChain R V q))
    (fun q ↦ ModuleCat.ofHom (K.morseBoundaryLinear R V q)) fun q ↦ by
      rw [← ModuleCat.ofHom_comp, K.morseBoundaryLinear_comp_morseBoundaryLinear R V q]
      rfl

/-- Degree-`q` object of `K.discreteMorseChainComplex R V`. -/
@[simp]
theorem discreteMorseChainComplex_X (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] (V : K.DiscreteGradientField)
    (q : ℕ) :
    (K.discreteMorseChainComplex R V).X q = ModuleCat.of R (K.MorseChain R V q) :=
  rfl

/-- Differential `(q + 1) → q` of `K.discreteMorseChainComplex R V`. -/
@[simp]
theorem discreteMorseChainComplex_d (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] (V : K.DiscreteGradientField)
    (q : ℕ) :
    (K.discreteMorseChainComplex R V).d (q + 1) q =
      eqToHom (K.discreteMorseChainComplex_X R V (q + 1)) ≫
        ModuleCat.ofHom (K.morseBoundaryLinear R V q) ≫
          eqToHom (K.discreteMorseChainComplex_X R V q).symm := by
  simp only [discreteMorseChainComplex, ChainComplex.of_d]
  rfl

/-- Chain-complex morphism `P : C_*(K; R) ⟶ C_*^V(K; R)` induced by the gradient flow. -/
@[expose]
def morseChainProjection (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (R : Type v) [Ring R] (V : K.DiscreteGradientField) :
    TauCeti.orderedSimplicialChainComplex K R ⟶ K.discreteMorseChainComplex R V :=
  ChainComplex.ofHom
    (fun q ↦ eqToHom (TauCeti.orderedSimplicialChainComplex_X R q) ≫
      ModuleCat.ofHom (K.morseChainProjectionLinear R V q) ≫
        eqToHom (K.discreteMorseChainComplex_X R V q).symm)
    fun q ↦ by
      simp only [discreteMorseChainComplex_d, TauCeti.orderedSimplicialChainComplex_d,
        Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc (ModuleCat.ofHom _), ← Category.assoc (ModuleCat.ofHom _),
        ← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp,
        K.morseChainProjectionLinear_comp_boundary R V q]

/-- Degree-`q` component of `K.morseChainProjection R V`. -/
@[simp]
theorem morseChainProjection_f (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (R : Type v) [Ring R] (V : K.DiscreteGradientField) (q : ℕ) :
    (K.morseChainProjection R V).f q =
      eqToHom (TauCeti.orderedSimplicialChainComplex_X R q) ≫
        ModuleCat.ofHom (K.morseChainProjectionLinear R V q) ≫
          eqToHom (K.discreteMorseChainComplex_X R V q).symm :=
  rfl

/-- Chain-complex morphism `I : C_*^V(K; R) ⟶ C_*(K; R)`. -/
@[expose]
def morseChainInclusion (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (R : Type v) [Ring R] (V : K.DiscreteGradientField) :
    K.discreteMorseChainComplex R V ⟶ TauCeti.orderedSimplicialChainComplex K R :=
  ChainComplex.ofHom
    (fun q ↦ eqToHom (K.discreteMorseChainComplex_X R V q) ≫
      ModuleCat.ofHom (K.morseChainInclusionLinear R V q) ≫
        eqToHom (TauCeti.orderedSimplicialChainComplex_X R q).symm)
    fun q ↦ by
      simp only [TauCeti.orderedSimplicialChainComplex_d, discreteMorseChainComplex_d,
        Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc (ModuleCat.ofHom _), ← Category.assoc (ModuleCat.ofHom _),
        ← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp,
        K.boundary_comp_morseChainInclusionLinear R V q]

/-- Degree-`q` component of `K.morseChainInclusion R V`. -/
@[simp]
theorem morseChainInclusion_f (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (R : Type v) [Ring R] (V : K.DiscreteGradientField) (q : ℕ) :
    (K.morseChainInclusion R V).f q =
      eqToHom (K.discreteMorseChainComplex_X R V q) ≫
        ModuleCat.ofHom (K.morseChainInclusionLinear R V q) ≫
          eqToHom (TauCeti.orderedSimplicialChainComplex_X R q).symm :=
  rfl

/-- **Forman's chain homotopy equivalence**: `K.discreteMorseChainComplex R V` is chain homotopy
equivalent to `TauCeti.orderedSimplicialChainComplex K R` over any ring `R`. -/
def discreteMorseChainComplexHomotopyEquiv (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] (V : K.DiscreteGradientField) :
    HomotopyEquiv (K.discreteMorseChainComplex R V)
      (TauCeti.orderedSimplicialChainComplex K R) where
  hom := K.morseChainInclusion R V
  inv := K.morseChainProjection R V
  homotopyHomInvId := Homotopy.ofEq <| by
    ext q : 2
    simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, morseChainInclusion_f,
      morseChainProjection_f, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (ModuleCat.ofHom _), ← ModuleCat.ofHom_comp,
      K.morseChainProjectionLinear_comp_inclusionLinear R V q, ModuleCat.ofHom_id,
      Category.id_comp, eqToHom_trans, eqToHom_refl]
  homotopyInvHomId :=
    { hom := fun i j ↦
        if hij : i + 1 = j then
          eqToHom (TauCeti.orderedSimplicialChainComplex_X R i) ≫
            ModuleCat.ofHom (K.morseChainHomotopyLinear R V i) ≫
              eqToHom ((TauCeti.orderedSimplicialChainComplex_X R (i + 1)).symm.trans
                (congrArg _ hij))
        else 0
      zero := fun i j hij ↦ by
        rw [ComplexShape.down_Rel] at hij
        exact dite_eq_right hij
      comm := fun i ↦ by
        cases i with
        | zero =>
          rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, zero_add]
          simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, morseChainProjection_f,
            morseChainInclusion_f, TauCeti.orderedSimplicialChainComplex_d, dite_true,
            Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          rw [← Category.assoc (ModuleCat.ofHom (K.morseChainProjectionLinear R V 0)),
            ← Category.assoc (ModuleCat.ofHom (K.morseChainHomotopyLinear R V 0)),
            ← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp,
            K.morseChainInclusionLinear_comp_projectionLinear_zero R V,
            ModuleCat.ofHom_add, ModuleCat.ofHom_id]
          simp only [Preadditive.add_comp, Preadditive.comp_add, Category.id_comp, eqToHom_trans,
            eqToHom_refl]
          abel
        | succ m =>
          rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex]
          simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, morseChainProjection_f,
            morseChainInclusion_f, TauCeti.orderedSimplicialChainComplex_d, dite_true,
            Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          rw [← Category.assoc (ModuleCat.ofHom (K.morseChainProjectionLinear R V (m + 1))),
            ← Category.assoc (ModuleCat.ofHom (TauCeti.OrderedSimplicialChain.boundary R m)),
            ← Category.assoc (ModuleCat.ofHom (K.morseChainHomotopyLinear R V (m + 1))),
            ← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp,
            K.morseChainInclusionLinear_comp_projectionLinear_succ R V m, ModuleCat.ofHom_add,
            ModuleCat.ofHom_add, ModuleCat.ofHom_id]
          simp only [Preadditive.add_comp, Preadditive.comp_add, Category.id_comp, eqToHom_trans,
            eqToHom_refl]
          abel }

/-- **Empty-field isomorphism**: when `V = ⊥`, `K.discreteMorseChainComplex R ⊥` is canonically
isomorphic to `TauCeti.orderedSimplicialChainComplex K R`. -/
def discreteMorseChainComplexBotIso (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (R : Type v) [Ring R] :
    K.discreteMorseChainComplex R ⊥ ≅ TauCeti.orderedSimplicialChainComplex K R :=
  HomologicalComplex.Hom.isoOfComponents
    (fun q ↦
      { hom := eqToHom (K.discreteMorseChainComplex_X R ⊥ q) ≫
          ModuleCat.ofHom (critIncl K R ⊥ q) ≫
            eqToHom (TauCeti.orderedSimplicialChainComplex_X R q).symm
        inv := eqToHom (TauCeti.orderedSimplicialChainComplex_X R q) ≫
          ModuleCat.ofHom (critProj K R ⊥ q) ≫
            eqToHom (K.discreteMorseChainComplex_X R ⊥ q).symm
        hom_inv_id := by
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          rw [← Category.assoc (ModuleCat.ofHom _), ← ModuleCat.ofHom_comp,
            critProj_comp_critIncl K R ⊥ q, ModuleCat.ofHom_id, Category.id_comp,
            eqToHom_trans, eqToHom_refl]
        inv_hom_id := by
          have hcp : (critIncl K R ⊥ q).comp (critProj K R ⊥ q) = LinearMap.id := by
            refine Finsupp.lhom_ext' fun α ↦ LinearMap.ext_ring ?_
            simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
              LinearMap.id_apply, critProj_single_of_crit K R ⊥ (K.isCriticalFace_bot α.val),
              critIncl_single]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          rw [← Category.assoc (ModuleCat.ofHom _), ← ModuleCat.ofHom_comp, hcp,
            ModuleCat.ofHom_id, Category.id_comp, eqToHom_trans, eqToHom_refl] })
    (fun i j hij ↦ by
      rw [ComplexShape.down_Rel] at hij
      subst hij
      have hbot : K.downUpFlow R ⊥ j = LinearMap.id := by
        refine Finsupp.lhom_ext' fun α ↦ LinearMap.ext_ring ?_
        simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
          LinearMap.id_apply]
        exact K.downUpFlow_single_eq_self_of_not_lower R ⊥ fun u hu ↦ by
          rw [K.bot_pairs] at hu; exact (Set.notMem_empty _ hu).elim
      have hcp : (critIncl K R ⊥ j).comp (critProj K R ⊥ j) = LinearMap.id := by
        refine Finsupp.lhom_ext' fun α ↦ LinearMap.ext_ring ?_
        simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
          LinearMap.id_apply, critProj_single_of_crit K R ⊥ (K.isCriticalFace_bot α.val),
          critIncl_single]
      have hcomm : (critIncl K R ⊥ j).comp (K.morseBoundaryLinear R ⊥ j) =
          (TauCeti.OrderedSimplicialChain.boundary R j).comp (critIncl K R ⊥ (j + 1)) := by
        unfold morseBoundaryLinear morseChainProjectionLinear
        rw [hbot, LinearMap.comp_id, ← LinearMap.comp_assoc, hcp, LinearMap.id_comp]
      simp only [discreteMorseChainComplex_d, TauCeti.orderedSimplicialChainComplex_d,
        Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc (ModuleCat.ofHom (K.morseBoundaryLinear R ⊥ j)),
        ← Category.assoc (ModuleCat.ofHom (critIncl K R ⊥ (j + 1))),
        ← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp, hcomm])

end MorseComplex

/-! ### 3. Non-vacuity witnesses on Fin 2 and Fin 3 -/

section Witnesses

/-- **Witness on `Fin 2`**: pairing `{0}` with `{0, 1}` on the `1`-simplex yields a non-empty
gradient field whose unique critical cell is `{1}` in degree `0`, with trivial differential and a
chain homotopy equivalence to the ordered simplicial chain complex over any ring `R`. -/
theorem exists_discreteMorseChainComplex_fin_two (R : Type v) [Ring R] :
    ∃ V : (⊤ : AbstractSimplicialComplex (Fin 2)).DiscreteGradientField,
      V ≠ ⊥ ∧
      (∀ α : (⊤ : AbstractSimplicialComplex (Fin 2)).CriticalCell V 0, α.val.val.val = {1}) ∧
      IsEmpty ((⊤ : AbstractSimplicialComplex (Fin 2)).CriticalCell V 1) ∧
      Nonempty (HomotopyEquiv
        ((⊤ : AbstractSimplicialComplex (Fin 2)).discreteMorseChainComplex R V)
        (TauCeti.orderedSimplicialChainComplex (⊤ : AbstractSimplicialComplex (Fin 2)) R)) := by
  let K : AbstractSimplicialComplex (Fin 2) := ⊤
  let v₀ : TauCeti.SetLike.Face K := ⟨{0}, K.singleton_mem 0⟩
  let e₀₁ : TauCeti.SetLike.Face K := ⟨{0, 1}, Finset.insert_nonempty _ _⟩
  let p : K.PrimitiveVectorField := ⟨v₀, e₀₁, by decide, by decide⟩
  let V : K.DiscreteGradientField := DiscreteGradientField.singleton p
  refine ⟨V, ?_, fun α ↦ ?_, ⟨fun σ ↦ ?_⟩, ⟨K.discreteMorseChainComplexHomotopyEquiv R V⟩⟩
  · intro hbot
    have hp : p ∈ V.pairs := by
      rw [DiscreteGradientField.singleton_pairs]
      exact Set.mem_singleton p
    rw [hbot, bot_pairs] at hp
    exact Set.notMem_empty p hp
  · have hp := (K.isCriticalFace_iff.mp α.property) p (by
      rw [DiscreteGradientField.singleton_pairs]; exact Set.mem_singleton p)
    have hne : α.val.val.val.Nonempty := (K.isRelLowerSet_faces α.val.val.property).1
    have hcard := α.val.property
    by_cases h0 : (0 : Fin 2) ∈ α.val.val.val <;> by_cases h1 : (1 : Fin 2) ∈ α.val.val.val
    · have heq : α.val.val.val = ({0, 1} : Finset (Fin 2)) := by
        ext x; fin_cases x <;> simp [h0, h1]
      rw [heq] at hcard; exact absurd hcard (by decide)
    · exact absurd
        (Subtype.ext (by change α.val.val.val = {0}; ext x; fin_cases x <;> simp [h0, h1])) hp.1
    · ext x; fin_cases x <;> simp [h0, h1]
    · obtain ⟨x, hx⟩ := hne; fin_cases x <;> contradiction
  · have hp := (K.isCriticalFace_iff.mp σ.property) p (by
      rw [DiscreteGradientField.singleton_pairs]; exact Set.mem_singleton p)
    have hcard := σ.val.property
    by_cases h0 : (0 : Fin 2) ∈ σ.val.val.val <;> by_cases h1 : (1 : Fin 2) ∈ σ.val.val.val
    · exact hp.2
        (Subtype.ext (by change σ.val.val.val = {0, 1}; ext x; fin_cases x <;> simp [h0, h1]))
    · have heq : σ.val.val.val = ({0} : Finset (Fin 2)) := by
        ext x; fin_cases x <;> simp [h0, h1]
      rw [heq] at hcard; exact absurd hcard (by decide)
    · have heq : σ.val.val.val = ({1} : Finset (Fin 2)) := by
        ext x; fin_cases x <;> simp [h0, h1]
      rw [heq] at hcard; exact absurd hcard (by decide)
    · have hne : σ.val.val.val.Nonempty := (K.isRelLowerSet_faces σ.val.val.property).1
      obtain ⟨x, hx⟩ := hne; fin_cases x <;> contradiction

/-- **Witness on `Fin 3`**: pairing `{0}` with `{0, 1}` on the `2`-simplex yields a gradient
flow sliding the boundary of `{0, 2}` onto `{1}` with discrete Morse incidence `-1`. -/
theorem morseBoundaryCoeff_singleton_fin_three (R : Type v) [Ring R] :
    let K : AbstractSimplicialComplex (Fin 3) := ⊤
    let v₀ : TauCeti.SetLike.Face K := ⟨{0}, K.singleton_mem 0⟩
    let e₀₁ : TauCeti.SetLike.Face K := ⟨{0, 1}, Finset.insert_nonempty _ _⟩
    let p : K.PrimitiveVectorField := ⟨v₀, e₀₁, by decide, by decide⟩
    let V : K.DiscreteGradientField := DiscreteGradientField.singleton p
    let e₀₂ : K.RealizationCell 1 := ⟨⟨{0, 2}, Finset.insert_nonempty _ _⟩, by decide⟩
    let v₁ : K.RealizationCell 0 := ⟨⟨{1}, K.singleton_mem 1⟩, by decide⟩
    K.morseBoundaryCoeff R V 0 e₀₂ v₁ = (-1 : R) := by
  intro K v₀ e₀₁ p V e₀₂ v₁
  let c₀ : K.RealizationCell 0 := RealizationCell.vertex K 0
  let c₁ : K.RealizationCell 0 := RealizationCell.vertex K 1
  let c₂ : K.RealizationCell 0 := RealizationCell.vertex K 2
  have hc₀_val : c₀.val = v₀ := Subtype.ext (RealizationCell.vertex_val K 0)
  have hc₁_eq : c₁ = v₁ := RealizationCell.ext (RealizationCell.vertex_val K 1)
  let c₀₁ : K.RealizationCell 1 := c₀.cone 1 (by
    intro w hw; rw [RealizationCell.vertex_val, Finset.mem_singleton] at hw; subst hw; decide)
    (Finset.insert_nonempty _ _)
  have hc₀₁_val : c₀₁.val = e₀₁ := by
    apply Subtype.ext
    rw [RealizationCell.cone_val, RealizationCell.vertex_val]
    decide
  have he₀₂_cone : e₀₂ = c₀.cone 2 (by
    intro w hw; rw [RealizationCell.vertex_val, Finset.mem_singleton] at hw; subst hw; decide)
    (Finset.insert_nonempty _ _) := by
    apply RealizationCell.ext
    rw [RealizationCell.cone_val, RealizationCell.vertex_val]
    decide
  have hpair : ∃ u ∈ V.pairs, u.lower = c₀.val ∧ u.upper = c₀₁.val :=
    ⟨p, by rw [DiscreteGradientField.singleton_pairs]; exact Set.mem_singleton p,
      hc₀_val.symm, hc₀₁_val.symm⟩
  have hnot_c₂ : ∀ u ∈ V.pairs, u.lower ≠ c₂.val := fun u hu h ↦ by
    rw [DiscreteGradientField.singleton_pairs, Set.mem_singleton_iff] at hu
    subst hu
    have hval : ({0} : Finset (Fin 3)) = {2} := by
      calc ({0} : Finset (Fin 3)) = p.lower.val := rfl
        _ = c₂.val.val := congrArg Subtype.val h
        _ = {2} := RealizationCell.vertex_val K 2
    exact absurd hval (by decide)
  have hnot_v₁ : ∀ u ∈ V.pairs, u.lower ≠ v₁.val := fun u hu h ↦ by
    rw [DiscreteGradientField.singleton_pairs, Set.mem_singleton_iff] at hu
    subst hu
    have hval : ({0} : Finset (Fin 3)) = {1} := by
      calc ({0} : Finset (Fin 3)) = p.lower.val := rfl
        _ = v₁.val.val := congrArg Subtype.val h
    exact absurd hval (by decide)
  have hface₀₁₀ : c₀₁.face ⟨1, by decide⟩ = c₀ :=
    RealizationCell.face_cone_last c₀ 1 _ _
  have hface₀₁₁ : c₀₁.face ⟨0, by decide⟩ = v₁ := by
    rw [← hc₁_eq]; exact RealizationCell.face_cone_zero c₀ 1 _ _
  have hface₀₂₀ : e₀₂.face ⟨1, by decide⟩ = c₀ := by
    rw [he₀₂_cone]; exact RealizationCell.face_cone_last c₀ 2 _ _
  have hface₀₂₁ : e₀₂.face ⟨0, by decide⟩ = c₂ := by
    rw [he₀₂_cone]; exact RealizationCell.face_cone_zero c₀ 2 _ _
  have hne_c₀_c₂ : c₀ ≠ c₂ := fun h ↦ by
    have hv := congrArg (fun x : K.RealizationCell 0 ↦ x.val.val) h
    rw [RealizationCell.vertex_val, RealizationCell.vertex_val] at hv
    exact absurd hv (by decide)
  have hne_c₀_v₁ : c₀ ≠ v₁ := fun h ↦ by
    have hv := congrArg (fun x : K.RealizationCell 0 ↦ x.val.val) h
    rw [RealizationCell.vertex_val] at hv
    exact absurd hv (by decide)
  have hne_c₂_v₁ : c₂ ≠ v₁ := fun h ↦ by
    have hv := congrArg (fun x : K.RealizationCell 0 ↦ x.val.val) h
    rw [RealizationCell.vertex_val] at hv
    exact absurd hv (by decide)
  have hb_eq : TauCeti.OrderedSimplicialChain.boundaryCell R e₀₂ =
      Finsupp.single c₂ 1 - Finsupp.single c₀ 1 := by
    ext α
    rw [sub_apply, ← incidenceSign_def]
    by_cases hα₀ : α = c₀
    · subst hα₀
      rw [← hface₀₂₀, incidenceSign_apply_face, hface₀₂₀, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hne_c₀_c₂]
      simp
    · by_cases hα₂ : α = c₂
      · subst hα₂
        rw [← hface₀₂₁, incidenceSign_apply_face, hface₀₂₁, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne hne_c₀_c₂.symm]
        simp
      · have hnot_sub : ¬ α.val.val ⊆ e₀₂.val.val := by
          intro hsub
          obtain ⟨j, rfl⟩ := (e₀₂.exists_face_eq_iff_subset α).mpr hsub
          fin_cases j
          · exact hα₂ hface₀₂₁
          · exact hα₀ hface₀₂₀
        rw [K.incidenceSign_eq_zero_of_not_subset R e₀₂ α hnot_sub, Finsupp.single_eq_of_ne hα₂,
          Finsupp.single_eq_of_ne hα₀, sub_zero]
  have hstep₀ : K.downUpStep R V 0 (Finsupp.single c₀ 1) v₁ = (1 : R) := by
    rw [downUpStep_single_apply_of_pair K R V hpair, ite_eq_right hne_c₀_v₁.symm,
      ← hface₀₁₀, ← hface₀₁₁, incidenceSign_apply_face, incidenceSign_apply_face]
    simp
  rw [morseBoundaryCoeff_def, downUpFlow_eq_id_add_comp_step, LinearMap.add_apply,
    add_apply, LinearMap.id_apply, hb_eq, sub_apply,
    Finsupp.single_eq_of_ne hne_c₂_v₁.symm, Finsupp.single_eq_of_ne hne_c₀_v₁.symm,
    sub_zero, zero_add, LinearMap.coe_comp, Function.comp_apply, map_sub,
    downUpStep_single_of_not_lower K R V hnot_c₂, zero_sub, map_neg]
  have hstep₀_supp : K.downUpStep R V 0 (Finsupp.single c₀ 1) = Finsupp.single v₁ 1 := by
    ext α
    by_cases hαv : α = v₁
    · subst hαv; rw [hstep₀, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne hαv, downUpStep_single_apply_of_pair K R V hpair]
      by_cases hα₀ : α = c₀
      · subst hα₀; rw [ite_eq_left rfl]
      · rw [ite_eq_right hα₀]
        have hnsub : ¬ α.val.val ⊆ c₀₁.val.val := by
          intro hsub
          obtain ⟨j, rfl⟩ := (c₀₁.exists_face_eq_iff_subset α).mpr hsub
          fin_cases j
          · exact hαv hface₀₁₁
          · exact hα₀ hface₀₁₀
        rw [K.incidenceSign_eq_zero_of_not_subset R c₀₁ α hnsub, mul_zero]
  rw [hstep₀_supp, K.downUpFlow_single_eq_self_of_not_lower R V hnot_v₁, neg_apply,
    Finsupp.single_eq_same]

end Witnesses

end AbstractSimplicialComplex
