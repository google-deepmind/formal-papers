module

public import PaperLib.AlgebraicTopology.SimplicialComplex.DiscreteMorseCancellation
public import PaperLib.AlgebraicTopology.SimplicialComplex.EulerPoincare

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Tactic.FinCases

/-!
# Discrete Morse Inequalities, Euler–Poincaré Morse Identity, and Optimality Criteria

This module establishes the homological discrete Morse inequalities and Euler–Poincaré Morse
identity on finite abstract simplicial complexes over an arbitrary division ring `𝔽 : Type v`
under standard Lean axioms:

1. **Partition of `p`-simplices**: `upSimplices`, `downSimplices`, the matching bijection
   `card_upSimplices_eq_card_downSimplices`, `card_downSimplices_zero`, and the exact partition
   `faceCount_eq_criticalCount_add_up_add_down`.
2. **Euler–Poincaré Morse identity**:
   `DiscreteVectorField.eulerChar_eq_altSum_criticalCount`.
3. **Forman's Weak Morse Inequalities**:
   `DiscreteVectorField.IsGradientVectorField.bettiNumber_le_criticalCount`, proved via
   triangular bijectivity of the matching boundary block on gradient height rankings.
4. **Optimality criterion**:
   `DiscreteVectorField.IsGradientVectorField.isOptimal_of_eq_bettiNumber`.
5. **Non-vacuity and sharpness witnesses on `Fin 3`**:
   - optimal gradient vector field on `(⊤ : AbstractSimplicialComplex (Fin 3))` (`c_0 = 1`,
     `c_1 = c_2 = 0`), strictly beating `DiscreteVectorField.empty`;
   - optimal two-pair gradient vector field on `standardSuccSimplexBoundary 1` (`c_0 = 1`,
     `c_1 = 1 = β_1`) and non-optimality of `empty`;
   - cyclic three-pair discrete vector field on `standardSuccSimplexBoundary 1` with
     `c_1 = 0 < 1 = β_1`, demonstrating sharpness of the acyclicity hypothesis.

## References

* Anupam Mondal, Sajal Mukherjee, Kuldeep Saha, *Corrigendum to "Topology of matching complexes
  of complete graphs via discrete Morse theory'' [arXiv:2305.02973, Discrete Math. Theor.
  Comput. Sci. 26:3#13 (2024)]*, arXiv:2505.01477 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset

universe u v

namespace AbstractSimplicialComplex

namespace DiscreteVectorField

/-! ### 1. Partition of `p`-simplices and the Euler–Poincaré Morse identity -/

section PartitionAndEuler

variable {ι : Type u} [Finite ι] {K : AbstractSimplicialComplex ι}

/-- The finite set of `p`-simplices of `K` matched upward by `V`. -/
noncomputable def upSimplices (V : DiscreteVectorField K) (p : ℕ) : Finset (Finset ι) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  exact Finset.univ.filter fun σ ↦ σ.card = p + 1 ∧ ∃ β, V.up σ = some β

/-- Membership characterization for `DiscreteVectorField.upSimplices`. -/
@[simp, grind =]
theorem mem_upSimplices_iff {V : DiscreteVectorField K} {p : ℕ} {σ : Finset ι} :
    σ ∈ V.upSimplices p ↔ σ.card = p + 1 ∧ ∃ β, V.up σ = some β := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  simp [upSimplices]

/-- The finite set of `p`-simplices of `K` matched downward by `V`. -/
noncomputable def downSimplices (V : DiscreteVectorField K) (p : ℕ) : Finset (Finset ι) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  exact Finset.univ.filter fun σ ↦ σ.card = p + 1 ∧ ∃ α, V.down σ = some α

/-- Membership characterization for `DiscreteVectorField.downSimplices`. -/
@[simp, grind =]
theorem mem_downSimplices_iff {V : DiscreteVectorField K} {p : ℕ} {σ : Finset ι} :
    σ ∈ V.downSimplices p ↔ σ.card = p + 1 ∧ ∃ α, V.down σ = some α := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  simp [downSimplices]

/-- No `0`-simplex is matched downward in a discrete vector field. -/
@[simp, grind =]
theorem card_downSimplices_zero (V : DiscreteVectorField K) :
    (V.downSimplices 0).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro σ hσ
  obtain ⟨hcard, α, hdown⟩ := mem_downSimplices_iff.mp hσ
  obtain ⟨hαK, _, hface⟩ := V.down_mem hdown
  have hαpos : 1 ≤ α.card := Finset.card_pos.mpr (K.isRelLowerSet_faces hαK).1
  have := hface.2; omega

/-- Upward matching establishes a bijection between `V.upSimplices p` and
`V.downSimplices (p + 1)`. -/
theorem card_upSimplices_eq_card_downSimplices (V : DiscreteVectorField K) (p : ℕ) :
    (V.upSimplices p).card = (V.downSimplices (p + 1)).card := by
  classical
  refine Finset.card_bij (fun α _ ↦ (V.up α).getD α) ?_ ?_ ?_
  · intro α hα
    obtain ⟨hcard, β, hup⟩ := mem_upSimplices_iff.mp hα
    obtain ⟨_, _, hface⟩ := V.up_mem hup
    rw [hup]; dsimp only [Option.getD_some]
    exact mem_downSimplices_iff.mpr ⟨by have := hface.2; omega, α, V.down_of_up hup⟩
  · intro α₁ hα₁ α₂ hα₂ heq
    obtain ⟨_, β₁, hup₁⟩ := mem_upSimplices_iff.mp hα₁
    obtain ⟨_, β₂, hup₂⟩ := mem_upSimplices_iff.mp hα₂
    rw [hup₁, hup₂] at heq; dsimp only [Option.getD_some] at heq
    subst heq; exact V.up_injective hup₁ hup₂
  · intro β hβ
    obtain ⟨hcard, α, hdown⟩ := mem_downSimplices_iff.mp hβ
    have hup : V.up α = some β := V.up_of_down hdown
    obtain ⟨_, _, hface⟩ := V.up_mem hup
    refine ⟨α, mem_upSimplices_iff.mpr ⟨by have := hface.2; omega, β, hup⟩, ?_⟩
    rw [hup]; rfl

/-- Exact partition of `p`-simplices of `K` into critical, upward-matched, and downward-matched
simplices. -/
theorem faceCount_eq_criticalCount_add_up_add_down (V : DiscreteVectorField K) (p : ℕ) :
    K.faceCount p =
      V.criticalCount p + (V.upSimplices p).card + (V.downSimplices p).card := by
  classical
  have hKfin : K.faces.Finite := Set.toFinite _
  have hd_cu : Disjoint (V.criticalSimplices p) (V.upSimplices p) := by
    rw [Finset.disjoint_left]; intro σ hc hu
    obtain ⟨_, _, hup_none, _⟩ := mem_criticalSimplices_iff.mp hc
    obtain ⟨_, β, hup_some⟩ := mem_upSimplices_iff.mp hu
    rw [hup_none] at hup_some; cases hup_some
  have hd_cud : Disjoint (V.criticalSimplices p ∪ V.upSimplices p) (V.downSimplices p) := by
    rw [Finset.disjoint_left]; intro σ hcu hd
    obtain ⟨_, α, hdown_some⟩ := mem_downSimplices_iff.mp hd
    rcases Finset.mem_union.mp hcu with hc | hu
    · obtain ⟨_, _, _, hdown_none⟩ := mem_criticalSimplices_iff.mp hc
      rw [hdown_none] at hdown_some; cases hdown_some
    · obtain ⟨_, β, hup_some⟩ := mem_upSimplices_iff.mp hu
      rw [V.up_none_of_down_some hdown_some] at hup_some; cases hup_some
  have hEq : hKfin.toFinset.filter (fun σ ↦ σ.card = p + 1) =
      (V.criticalSimplices p ∪ V.upSimplices p) ∪ V.downSimplices p := by
    ext σ
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_union,
      mem_criticalSimplices_iff, mem_upSimplices_iff, mem_downSimplices_iff, isCritical_iff]
    constructor
    · rintro ⟨hσK, hcard⟩
      cases hu : V.up σ with
      | some β => exact Or.inl (Or.inr ⟨hcard, β, rfl⟩)
      | none =>
        cases hd : V.down σ with
        | some α => exact Or.inr ⟨hcard, α, rfl⟩
        | none => exact Or.inl (Or.inl ⟨hcard, hσK, rfl, rfl⟩)
    · rintro ((⟨hcard, hσK, _, _⟩ | ⟨hcard, β, hup⟩) | ⟨hcard, α, hdown⟩)
      · exact ⟨hσK, hcard⟩
      · exact ⟨(V.up_mem hup).1, hcard⟩
      · exact ⟨(V.down_mem hdown).2.1, hcard⟩
  rw [K.faceCount_eq_card_filter hKfin p, hEq, Finset.card_union_of_disjoint hd_cud,
    Finset.card_union_of_disjoint hd_cu, criticalCount_def]

/-- **Discrete Morse Euler–Poincaré identity**: for any discrete vector field `V` on `K` (not
necessarily acyclic) and upper cardinality bound `d`, the Euler characteristic of `K` equals the
alternating sum of critical simplex counts `c_n(V)`. -/
theorem eulerChar_eq_altSum_criticalCount (V : DiscreteVectorField K) {d : ℕ}
    (hd : ∀ σ ∈ K, σ.card ≤ d) :
    K.eulerChar = ∑ n ∈ Finset.range d, (-1 : ℤ) ^ n * (V.criticalCount n : ℤ) := by
  have hKfin : K.faces.Finite := Set.toFinite _
  rw [K.eulerChar_eq_sum_faceCount hKfin hd]
  have haux : ∀ m : ℕ,
      ∑ n ∈ Finset.range m, (-1 : ℤ) ^ n * (K.faceCount n : ℤ) =
        ∑ n ∈ Finset.range m, (-1 : ℤ) ^ n * (V.criticalCount n : ℤ) +
          (-1 : ℤ) ^ (m - 1) * ((V.upSimplices (m - 1)).card : ℤ) * (if m = 0 then 0 else 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have hpart : (K.faceCount k : ℤ) =
          (V.criticalCount k : ℤ) + ((V.upSimplices k).card : ℤ) +
            ((V.downSimplices k).card : ℤ) := by
        exact_mod_cast V.faceCount_eq_criticalCount_add_up_add_down k
      rw [hpart]
      cases k with
      | zero => simp [card_downSimplices_zero]
      | succ j =>
        have hbij : ((V.downSimplices (j + 1)).card : ℤ) = ((V.upSimplices j).card : ℤ) := by
          exact_mod_cast (V.card_upSimplices_eq_card_downSimplices j).symm
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, mul_one, hbij, pow_succ]
        ring
  have hres := haux d
  cases d with
  | zero => simp
  | succ m =>
    have hup_m : (V.upSimplices m).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro σ hσ
      obtain ⟨hcard, β, hup⟩ := mem_upSimplices_iff.mp hσ
      have hβle := hd β (V.up_mem hup).2.1
      have hβc := (V.up_mem hup).2.2.2; omega
    simpa [hup_m] using hres

end PartitionAndEuler

/-! ### 2. Weak Morse inequalities and optimality criterion -/

section WeakMorse

variable {ι : Type u} {K : AbstractSimplicialComplex ι}

private abbrev upCellSet (V : DiscreteVectorField K) (p : ℕ) : Set (RealizationCell K p) :=
  { c | ∃ β, V.up c.val.val = some β }

private abbrev downCellSet (V : DiscreteVectorField K) (p : ℕ) : Set (RealizationCell K p) :=
  { c | ∃ α, V.down c.val.val = some α }

private abbrev critCellSet (V : DiscreteVectorField K) (p : ℕ) : Set (RealizationCell K p) :=
  { c | V.IsCritical c.val.val }

/-- General triangular surjectivity criterion on `Finsupp`: if an endomorphism `T` of `α →₀ 𝔽`
has nonzero diagonal entries and strictly lowers a height function `h : α → ℕ` on off-diagonal
support terms, then `T` is surjective. -/
private lemma triangular_surjective {α : Type u} {𝔽 : Type v} [DivisionRing 𝔽]
    (T : (α →₀ 𝔽) →ₗ[𝔽] (α →₀ 𝔽)) (h : α → ℕ)
    (hdiag : ∀ a : α, T (Finsupp.single a 1) a ≠ 0)
    (hoff : ∀ a b : α, b ≠ a → T (Finsupp.single a 1) b ≠ 0 → h b < h a) :
    Function.Surjective T := by
  have hsingle : ∀ (n : ℕ) (a : α), h a < n →
      ∃ x : α →₀ 𝔽, T x = Finsupp.single a 1 := by
    intro n
    induction n with
    | zero => intro a ha; omega
    | succ m ih =>
      intro a ha
      set d : 𝔽 := T (Finsupp.single a 1) a
      have hd : d ≠ 0 := hdiag a
      let err : α →₀ 𝔽 := T (Finsupp.single a d⁻¹) - Finsupp.single a 1
      have hscale : T (Finsupp.single a d⁻¹) = d⁻¹ • T (Finsupp.single a 1) := by
        rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
      have herr_lt : ∀ b ∈ err.support, h b < m := by
        intro b hb
        have hne0 : err b ≠ 0 := Finsupp.mem_support_iff.mp hb
        by_cases hba : b = a
        · subst hba
          have hzero : err b = 0 := by
            simp only [err, sub_apply, hscale, smul_apply, smul_eq_mul,
              Finsupp.single_eq_same, d, inv_mul_cancel₀ hd, sub_self]
          exact (hne0 hzero).elim
        · have hTb : T (Finsupp.single a 1) b ≠ 0 := by
            intro hz
            have hzero : err b = 0 := by
              simp only [err, sub_apply, hscale, smul_apply, smul_eq_mul,
                hz, mul_zero, Finsupp.single_eq_of_ne hba, sub_self]
            exact hne0 hzero
          have hlt := hoff a b hba hTb; omega
      have herr_in_range : err ∈ LinearMap.range T := by
        rw [← Finsupp.sum_single err]
        refine Submodule.sum_mem _ fun b hb ↦ ?_
        obtain ⟨xb, hxb⟩ := ih b (herr_lt b hb)
        exact ⟨err b • xb, by rw [map_smul, hxb, Finsupp.smul_single, smul_eq_mul, mul_one]⟩
      obtain ⟨y, hy⟩ := herr_in_range
      refine ⟨Finsupp.single a d⁻¹ - y, ?_⟩
      rw [map_sub, hy]; simp [err]
  intro y
  rw [← Finsupp.sum_single y]
  refine Submodule.sum_mem (LinearMap.range T) fun a _ ↦ ?_
  obtain ⟨xa, hxa⟩ := hsingle (h a + 1) a (Nat.lt_succ_self _)
  exact ⟨y a • xa, by rw [map_smul, hxa, Finsupp.smul_single, smul_eq_mul, mul_one]⟩

private noncomputable def upToDownEquiv (V : DiscreteVectorField K) (p : ℕ) :
    upCellSet V p ≃ downCellSet V (p + 1) where
  toFun a :=
    let β := Classical.choose a.property
    have hup : V.up a.val.val.val = some β := Classical.choose_spec a.property
    have hmem := V.up_mem hup
    ⟨⟨⟨β, hmem.2.1⟩, by change β.card = (p + 1) + 1; have := hmem.2.2.2; have :=
        a.val.property; omega⟩,
      a.val.val.val, V.down_of_up hup⟩
  invFun b :=
    let α := Classical.choose b.property
    have hdown : V.down b.val.val.val = some α := Classical.choose_spec b.property
    have hmem := V.down_mem hdown
    ⟨⟨⟨α, hmem.1⟩, by change α.card = p + 1; have := hmem.2.2.2; have := b.val.property; omega⟩,
      b.val.val.val, V.up_of_down hdown⟩
  left_inv a := by
    apply Subtype.ext; apply RealizationCell.ext; dsimp only
    have hup : V.up a.val.val.val = some (Classical.choose a.property) :=
        Classical.choose_spec a.property
    have hdown := Classical.choose_spec (⟨a.val.val.val, V.down_of_up hup⟩ : ∃ α, V.down _ = some α)
    exact Option.some.inj (hdown.symm.trans (V.down_of_up hup))
  right_inv b := by
    apply Subtype.ext; apply RealizationCell.ext; dsimp only
    have hdown : V.down b.val.val.val = some (Classical.choose b.property) :=
        Classical.choose_spec b.property
    have hup := Classical.choose_spec (⟨b.val.val.val, V.up_of_down hdown⟩ : ∃ β, V.up _ = some β)
    exact Option.some.inj (hup.symm.trans (V.up_of_down hdown))

private lemma upToDownEquiv_up (V : DiscreteVectorField K) (p : ℕ) (a : upCellSet V p) :
    V.up a.val.val.val = some (upToDownEquiv V p a).val.val.val :=
  Classical.choose_spec a.property

private noncomputable def matchBoundary [LinearOrder ι] (V : DiscreteVectorField K) (𝔽 : Type v)
    [DivisionRing 𝔽] (p : ℕ) : (downCellSet V (p + 1) →₀ 𝔽) →ₗ[𝔽] (upCellSet V p →₀ 𝔽) :=
  (Finsupp.lsubtypeDomain (upCellSet V p)).comp
    ((TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 p).comp
      (Finsupp.lmapDomain 𝔽 𝔽 (Subtype.val : downCellSet V (p + 1) → RealizationCell K (p + 1))))

private lemma matchBoundary_bijective [Finite ι] [LinearOrder ι] {V : DiscreteVectorField K}
    (hV : V.IsGradientVectorField) (𝔽 : Type v) [DivisionRing 𝔽] (p : ℕ) :
    Function.Bijective (matchBoundary V 𝔽 p) := by
  classical
  have hKfin : K.faces.Finite := Set.toFinite _
  have : Finite (RealizationCell K p) := K.finite_realizationCell_of_finite hKfin
  have : Fintype (upCellSet V p) := Fintype.ofFinite _
  obtain ⟨h, hh⟩ := hV.exists_height
  let e := upToDownEquiv V p
  let eLin : (upCellSet V p →₀ 𝔽) ≃ₗ[𝔽] (downCellSet V (p + 1) →₀ 𝔽) :=
    Finsupp.domLCongr e
  let T : (upCellSet V p →₀ 𝔽) →ₗ[𝔽] (upCellSet V p →₀ 𝔽) :=
    (matchBoundary V 𝔽 p).comp eLin.toLinearMap
  have hT_apply : ∀ a b : upCellSet V p,
      T (Finsupp.single a 1) b =
        TauCeti.OrderedSimplicialChain.boundaryCell 𝔽 (e a).val b.val := by
    intro a b
    dsimp only [T, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, eLin, matchBoundary]
    rw [Finsupp.domLCongr_single, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      TauCeti.OrderedSimplicialChain.boundary_single_one, Finsupp.lsubtypeDomain_apply,
      Finsupp.subtypeDomain_apply]
  have hsurjT : Function.Surjective T := by
    refine triangular_surjective T (fun a : upCellSet V p ↦ h a.val.val.val) ?_ ?_
    · intro a
      rw [hT_apply a a, TauCeti.OrderedSimplicialChain.boundaryCell_apply_ne_zero_iff]
      exact (V.up_mem (upToDownEquiv_up V p a)).2.2.1.1
    · intro a b hba hne
      rw [hT_apply a b, TauCeti.OrderedSimplicialChain.boundaryCell_apply_ne_zero_iff] at hne
      have hup := upToDownEquiv_up V p a
      have hcard_b : b.val.val.val.card = p + 1 := b.val.property
      have hcard_ea : (e a).val.val.val.card = p + 2 := (e a).val.property
      have hne_set : b.val.val.val ≠ a.val.val.val :=
          fun heq ↦ hba (Subtype.ext (RealizationCell.ext heq))
      have hssub : b.val.val.val ⊂ (e a).val.val.val :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hne, fun heq ↦ by rw [heq] at hcard_b; omega⟩
      exact hh ⟨(e a).val.val.val, hup, ⟨hssub, by omega⟩, hne_set⟩
  have hbijT : Function.Bijective T :=
    ⟨LinearMap.injective_iff_surjective.mpr hsurjT, hsurjT⟩
  have hcomp : matchBoundary V 𝔽 p = T.comp eLin.symm.toLinearMap := by ext x; simp [T]
  rw [hcomp]
  exact hbijT.comp eLin.symm.bijective

private lemma card_critCell_eq_criticalCount [Finite ι] (V : DiscreteVectorField K) (p : ℕ) :
    Nat.card (critCellSet V p) = V.criticalCount p := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hKfin : K.faces.Finite := Set.toFinite _
  have : Finite (RealizationCell K p) := K.finite_realizationCell_of_finite hKfin
  have : Fintype (critCellSet V p) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, criticalCount_def, ← Fintype.card_coe]
  refine Fintype.card_of_bijective (f := fun c : critCellSet V p ↦
    (⟨c.val.val.val, mem_criticalSimplices_iff.mpr ⟨c.val.property, c.property⟩⟩ :
        ↥(V.criticalSimplices p))) ?_
  refine ⟨fun c₁ c₂ h ↦ Subtype.ext (RealizationCell.ext
      (congrArg (Subtype.val : ↥(V.criticalSimplices p) → Finset ι) h)),
    fun ⟨σ, hσ⟩ ↦ ?_⟩
  obtain ⟨hcard, hcrit⟩ := mem_criticalSimplices_iff.mp hσ
  exact ⟨⟨⟨⟨σ, hcrit.1⟩, hcard⟩, hcrit⟩, rfl⟩

/-- **Forman's Weak Morse Inequalities**: for any gradient vector field `V` on an abstract
simplicial complex `K` over a finite linearly ordered vertex type and any division ring `𝔽`, the
`p`-th Betti number `β_p(K; 𝔽)` is bounded above by the critical count `c_p(V)`. -/
theorem IsGradientVectorField.bettiNumber_le_criticalCount [Finite ι] [LinearOrder ι]
    {V : DiscreteVectorField K} (hV : V.IsGradientVectorField) (𝔽 : Type v) [DivisionRing 𝔽]
    (p : ℕ) :
    K.bettiNumber 𝔽 p ≤ V.criticalCount p := by
  classical
  have hKfin : K.faces.Finite := Set.toFinite _
  have : Finite (RealizationCell K p) := K.finite_realizationCell_of_finite hKfin
  have : Fintype (RealizationCell K p) := Fintype.ofFinite _
  have : Fintype (critCellSet V p) := Fintype.ofFinite _
  let Z := LinearMap.ker (K.orderedOutBoundary 𝔽 p)
  let B := (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 p)).comap Z.subtype
  let Z0 : Submodule 𝔽 Z :=
    { carrier := { z : Z | ∀ a : upCellSet V p, z.val a.val = 0 }
      zero_mem' := fun _ ↦ rfl
      add_mem' := fun hx hy a ↦ by simp [hx a, hy a]
      smul_mem' := fun r _ hx a ↦ by simp [hx a] }
  let qMap : Z0 →ₗ[𝔽] K.SimplicialHomology 𝔽 p := (Submodule.mkQ B).comp Z0.subtype
  have hqMap_surj : Function.Surjective qMap := by
    intro y
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective B y
    let projUp : TauCeti.OrderedSimplicialChain K 𝔽 p →ₗ[𝔽] (upCellSet V p →₀ 𝔽) :=
      Finsupp.lsubtypeDomain (upCellSet V p)
    obtain ⟨w, hw⟩ := (matchBoundary_bijective hV 𝔽 p).2 (projUp z.val)
    let wChain : TauCeti.OrderedSimplicialChain K 𝔽 (p + 1) :=
      Finsupp.lmapDomain 𝔽 𝔽 (Subtype.val : downCellSet V (p + 1) → RealizationCell K (p + 1)) w
    let bChain : TauCeti.OrderedSimplicialChain K 𝔽 p :=
      TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 p wChain
    have hb_memZ : bChain ∈ Z :=
      K.boundary_le_ker_orderedOutBoundary 𝔽 p ⟨wChain, rfl⟩
    let z' : Z := ⟨z.val - bChain, Z.sub_mem z.property hb_memZ⟩
    have hz'_mem : z' ∈ Z0 := by
      intro a
      have hw' : projUp bChain = projUp z.val := hw
      have hval := congrArg (fun f : upCellSet V p →₀ 𝔽 ↦ f a) hw'
      simp only [projUp, Finsupp.lsubtypeDomain_apply, Finsupp.subtypeDomain_apply] at hval
      change z.val a.val - bChain a.val = 0
      rw [← hval, sub_self]
    refine ⟨⟨z', hz'_mem⟩, ?_⟩
    change Submodule.Quotient.mk z' = Submodule.Quotient.mk z
    rw [Submodule.Quotient.eq]
    have hdiff : z' - z = -⟨bChain, hb_memZ⟩ := by apply Subtype.ext; simp [z']
    rw [hdiff]
    exact B.neg_mem ⟨wChain, rfl⟩
  let resCrit : Z0 →ₗ[𝔽] (critCellSet V p →₀ 𝔽) :=
    (Finsupp.lsubtypeDomain (critCellSet V p)).comp (Z.subtype.comp Z0.subtype)
  have hresCrit_inj : Function.Injective resCrit := by
    rw [injective_iff_map_eq_zero]
    intro ⟨⟨x, hxZ⟩, hx0⟩ hcrit0
    apply Subtype.ext; apply Subtype.ext
    change x = 0
    have hx_up : ∀ c : RealizationCell K p, (∃ β, V.up c.val.val = some β) → x c = 0 :=
      fun c hc ↦ hx0 ⟨c, hc⟩
    have hx_crit : ∀ c : RealizationCell K p, V.IsCritical c.val.val → x c = 0 := fun c hc ↦ by
      have hval := congrArg (fun f : critCellSet V p →₀ 𝔽 ↦ f ⟨c, hc⟩) hcrit0
      simpa [resCrit, Finsupp.lsubtypeDomain_apply, Finsupp.subtypeDomain_apply] using hval
    have hx_supp_down : ∀ c : RealizationCell K p, x c ≠ 0 → ∃ α, V.down c.val.val = some α := by
      intro c hxc
      cases hd : V.down c.val.val with
      | some α => exact ⟨α, rfl⟩
      | none =>
        cases hu : V.up c.val.val with
        | some β => exact (hxc (hx_up c ⟨β, hu⟩)).elim
        | none => exact (hxc (hx_crit c ⟨c.val.property, hu, hd⟩)).elim
    cases p with
    | zero =>
      ext c; by_contra hxc
      obtain ⟨α, hdown⟩ := hx_supp_down c hxc
      obtain ⟨hαK, _, hface⟩ := V.down_mem hdown
      have hαpos : 1 ≤ α.card := Finset.card_pos.mpr (K.isRelLowerSet_faces hαK).1
      have hccard := c.property; have := hface.2; omega
    | succ m =>
      let xDown : downCellSet V (m + 1) →₀ 𝔽 :=
        Finsupp.lsubtypeDomain (R := 𝔽) (downCellSet V (m + 1)) x
      have hx_eq :
          Finsupp.lmapDomain 𝔽 𝔽
            (Subtype.val : downCellSet V (m + 1) → RealizationCell K (m + 1)) xDown = x := by
        ext c
        rw [Finsupp.lmapDomain_apply]
        by_cases hc : c ∈ downCellSet V (m + 1)
        · have h1 := Finsupp.mapDomain_apply_of_injective
            (Subtype.val_injective : Function.Injective
              (Subtype.val : downCellSet V (m + 1) → RealizationCell K (m + 1))) xDown ⟨c, hc⟩
          simpa [xDown, Finsupp.lsubtypeDomain_apply, Finsupp.subtypeDomain_apply] using h1
        · have hx0c : x c = 0 := by by_contra hne; exact hc (hx_supp_down c hne)
          rw [hx0c, Finsupp.mapDomain_of_notMem_range]
          rintro ⟨⟨c', hc'⟩, rfl⟩; exact hc hc'
      have hbd0 : TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 m x = 0 := by
        have hmem := LinearMap.mem_ker.mp hxZ
        rw [K.orderedOutBoundary_succ 𝔽 m] at hmem; exact hmem
      have hmatch0 : matchBoundary V 𝔽 m xDown = 0 := by
        dsimp only [matchBoundary, LinearMap.comp_apply]
        rw [hx_eq, hbd0, map_zero]
      have hxDown0 : xDown = 0 :=
        (injective_iff_map_eq_zero _).mp (matchBoundary_bijective hV 𝔽 m).1 xDown hmatch0
      rw [← hx_eq, hxDown0, map_zero]
  have h1 : K.bettiNumber 𝔽 p ≤ Module.finrank 𝔽 Z0 := by
    rw [K.bettiNumber_def 𝔽 p]
    have hrange : LinearMap.range qMap = ⊤ := LinearMap.range_eq_top.mpr hqMap_surj
    have hfr := LinearMap.finrank_range_le qMap
    rw [hrange, finrank_top] at hfr
    exact hfr
  have h2 : Module.finrank 𝔽 Z0 ≤ Module.finrank 𝔽 (critCellSet V p →₀ 𝔽) :=
    LinearMap.finrank_le_finrank_of_injective hresCrit_inj
  have h3 : Module.finrank 𝔽 (critCellSet V p →₀ 𝔽) = V.criticalCount p := by
    rw [Module.finrank_finsupp_self, ← Nat.card_eq_fintype_card, card_critCell_eq_criticalCount]
  exact h1.trans (h2.trans h3.le)

/-- **Homological optimality criterion**: if a gradient vector field `V` matches the Betti numbers
of `K` over some division ring `𝔽` in every dimension, then `V` is optimal on `K`. -/
theorem IsGradientVectorField.isOptimal_of_eq_bettiNumber [Finite ι] [LinearOrder ι]
    {V : DiscreteVectorField K} (hV : V.IsGradientVectorField) (𝔽 : Type v) [DivisionRing 𝔽]
    (hEq : ∀ p, V.criticalCount p = K.bettiNumber 𝔽 p) : V.IsOptimal :=
  (DiscreteVectorField.isOptimal_def V).mpr
    ⟨hV, fun _ hW p ↦ (hEq p).trans_le (hW.bettiNumber_le_criticalCount 𝔽 p)⟩

end WeakMorse

end DiscreteVectorField

/-! ### 3. Non-vacuity and sharpness witnesses on `Fin 3` -/

section Witnesses

private lemma card_fin3_le_three (K : AbstractSimplicialComplex (Fin 3)) :
    ∀ σ ∈ K, σ.card ≤ 3 := fun σ _ ↦ by
  simpa [Finset.card_fin] using Finset.card_le_univ σ

private lemma fin3_card_one_cases {σ : Finset (Fin 3)} (hc : σ.card = 1) :
    σ = {0} ∨ σ = {1} ∨ σ = {2} := by
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc; fin_cases v <;> simp

private lemma fin3_card_two_cases {σ : Finset (Fin 3)} (hc : σ.card = 2) :
    σ = {0, 1} ∨ σ = {0, 2} ∨ σ = {1, 2} := by
  have hcompl : (Finset.univ \ σ).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, hc]
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcompl
  have hσ_eq : σ = Finset.univ.erase v := by
    ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨fun hx hxv ↦ ?_, fun hxv ↦ by
      by_contra hnot
      have hm : x ∈ Finset.univ \ σ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnot⟩
      rw [hv, Finset.mem_singleton] at hm; exact hxv hm⟩
    subst hxv
    exact (Finset.mem_sdiff.mp (hv ▸ Finset.mem_singleton_self x)).2 hx
  subst hσ_eq
  fin_cases v
  · exact Or.inr (Or.inr (by decide))
  · exact Or.inr (Or.inl (by decide))
  · exact Or.inl (by decide)

private lemma fin3_card_three_eq {σ : Finset (Fin 3)} (hc : σ.card = 3) :
    σ = {0, 1, 2} :=
  Finset.eq_of_subset_of_card_le (fun x _ ↦ by fin_cases x <;> decide) (by rw [hc]; decide)

/-- Optimal gradient vector field on the filled triangle `⊤ : AbstractSimplicialComplex (Fin 3)`:
`{1} ↗ {0, 1}`, `{2} ↗ {0, 2}`, and `{1, 2} ↗ {0, 1, 2}`, leaving only `{0}` critical. -/
private def optTopFin3 : DiscreteVectorField (⊤ : AbstractSimplicialComplex (Fin 3)) where
  up σ :=
    if σ = {1} then some {0, 1}
    else if σ = {2} then some {0, 2}
    else if σ = {1, 2} then some {0, 1, 2}
    else none
  down σ :=
    if σ = {0, 1} then some {1}
    else if σ = {0, 2} then some {2}
    else if σ = {0, 1, 2} then some {1, 2}
    else none
  up_mem := by
    intro α β h
    split_ifs at h with h1 h2 h3 <;> cases h
    · subst h1; exact ⟨TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by decide),
        TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by decide), by decide, by decide⟩
    · subst h2; exact ⟨TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by decide),
        TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by decide), by decide, by decide⟩
    · subst h3; exact ⟨TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by decide),
        TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by decide), by decide, by decide⟩
  up_iff_down := by
    intro α β; constructor <;> intro h <;> split_ifs at h with h1 h2 h3 <;> cases h
    · subst h1; decide
    · subst h2; decide
    · subst h3; decide
    · subst h1; decide
    · subst h2; decide
    · subst h3; decide
  up_none_of_down_some := by
    intro σ α h; split_ifs at h with h1 h2 h3 <;> cases h
    · subst h1; decide
    · subst h2; decide
    · subst h3; decide
  up_eq_none_of_notMem := by
    intro σ hσ; split_ifs with h1 h2 h3
    · exact (hσ (h1 ▸ TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by decide))).elim
    · exact (hσ (h2 ▸ TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by decide))).elim
    · exact (hσ (h3 ▸ TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by decide))).elim
    · rfl
  down_eq_none_of_notMem := by
    intro σ hσ; split_ifs with h1 h2 h3
    · exact (hσ (h1 ▸ TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by decide))).elim
    · exact (hσ (h2 ▸ TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by decide))).elim
    · exact (hσ (h3 ▸ TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by decide))).elim
    · rfl

private lemma optTopFin3_isGradient : optTopFin3.IsGradientVectorField := by
  refine DiscreteVectorField.IsGradientVectorField.of_height
    (fun σ : Finset (Fin 3) ↦ if (0 : Fin 3) ∈ σ then 0 else 1) ?_
  rintro α α' ⟨β, hup, hface, hne⟩
  dsimp only [optTopFin3] at hup
  split_ifs at hup with h1 h2 h3 <;> cases hup
  · subst h1
    have hcard : α'.card = 1 := by
      have h2' : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
      have := hface.2; omega
    rcases fin3_card_one_cases hcard with rfl | rfl | rfl
    · decide
    · exact (hne rfl).elim
    · exact absurd hface.1.1 (by decide)
  · subst h2
    have hcard : α'.card = 1 := by
      have h2' : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
      have := hface.2; omega
    rcases fin3_card_one_cases hcard with rfl | rfl | rfl
    · decide
    · exact absurd hface.1.1 (by decide)
    · exact (hne rfl).elim
  · subst h3
    have hcard : α'.card = 2 := by
      have h3' : ({0, 1, 2} : Finset (Fin 3)).card = 3 := by decide
      have := hface.2; omega
    rcases fin3_card_two_cases hcard with rfl | rfl | rfl
    · decide
    · decide
    · exact (hne rfl).elim

private lemma optTopFin3_isCritical_iff (σ : Finset (Fin 3)) :
    optTopFin3.IsCritical σ ↔ σ = {0} := by
  constructor
  · rintro ⟨hmem, hup, hdown⟩
    have hne : σ.Nonempty := TauCeti.AbstractSimplicialComplex.mem_top_iff.mp hmem
    have h1 : 1 ≤ σ.card := Finset.card_pos.mpr hne
    have h3 : σ.card ≤ 3 := card_fin3_le_three ⊤ σ hmem
    dsimp only [optTopFin3] at hup hdown
    rcases (show σ.card = 1 ∨ σ.card = 2 ∨ σ.card = 3 by omega) with hc1 | hc2 | hc3
    · rcases fin3_card_one_cases hc1 with rfl | rfl | rfl
      · rfl
      · exact absurd hup (by decide)
      · exact absurd hup (by decide)
    · rcases fin3_card_two_cases hc2 with rfl | rfl | rfl
      · exact absurd hdown (by decide)
      · exact absurd hdown (by decide)
      · exact absurd hup (by decide)
    · rw [fin3_card_three_eq hc3] at hdown; exact absurd hdown (by decide)
  · rintro rfl
    exact ⟨TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by decide), by decide, by decide⟩

/-- Non-vacuity witness on the filled triangle `⊤ : AbstractSimplicialComplex (Fin 3)`: there
exists an optimal gradient vector field with `c_0 = 1` and `c_p = 0` for all `p ≥ 1`. -/
theorem exists_optimal_gradient_top_fin_three :
    ∃ V : DiscreteVectorField (⊤ : AbstractSimplicialComplex (Fin 3)),
      V.IsOptimal ∧ V.criticalCount 0 = 1 ∧ ∀ p, 1 ≤ p → V.criticalCount p = 0 := by
  have hc0 : optTopFin3.criticalCount 0 = 1 := by
    have hset : optTopFin3.criticalSimplices 0 = {{0}} := by
      ext σ
      simp only [DiscreteVectorField.mem_criticalSimplices_iff, optTopFin3_isCritical_iff,
        Finset.mem_singleton]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by subst h; rfl, h⟩⟩
    rw [DiscreteVectorField.criticalCount_def, hset]; decide
  have hc_pos : ∀ p, 1 ≤ p → optTopFin3.criticalCount p = 0 := by
    intro p hp
    have hset : optTopFin3.criticalSimplices p = ∅ := by
      ext σ; simp only [DiscreteVectorField.mem_criticalSimplices_iff, optTopFin3_isCritical_iff,
        Finset.notMem_empty, iff_false]
      rintro ⟨hc, rfl⟩; simp at hc; omega
    rw [DiscreteVectorField.criticalCount_def, hset]; rfl
  have hβ2 : (⊤ : AbstractSimplicialComplex (Fin 3)).bettiNumber ℚ 2 = 0 := by
    have hchi : (⊤ : AbstractSimplicialComplex (Fin 3)).eulerChar = 1 := by
      have h := optTopFin3.eulerChar_eq_altSum_criticalCount (card_fin3_le_three ⊤)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hc0,
        hc_pos 1 (by omega), hc_pos 2 (by omega)] at h
      simpa using h
    have hep := (⊤ : AbstractSimplicialComplex (Fin 3)).eulerChar_eq_sum_bettiNumber ℚ
      (card_fin3_le_three ⊤)
    rw [hchi, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      bettiNumber_top_fin_three_zero ℚ, bettiNumber_top_fin_three_one ℚ] at hep
    omega
  have heq : ∀ p, optTopFin3.criticalCount p =
      (⊤ : AbstractSimplicialComplex (Fin 3)).bettiNumber ℚ p := by
    intro p
    match p with
    | 0 => rw [hc0, bettiNumber_top_fin_three_zero ℚ]
    | 1 => rw [hc_pos 1 (by omega), bettiNumber_top_fin_three_one ℚ]
    | 2 => rw [hc_pos 2 (by omega), hβ2]
    | n + 3 =>
      rw [hc_pos (n + 3) (by omega),
        bettiNumber_eq_zero_of_bound ℚ (card_fin3_le_three ⊤) (by omega)]
  exact ⟨optTopFin3, optTopFin3_isGradient.isOptimal_of_eq_bettiNumber ℚ heq, hc0, hc_pos⟩

/-- The empty discrete vector field on `(⊤ : AbstractSimplicialComplex (Fin 3))` is not optimal. -/
theorem not_isOptimal_empty_top_fin_three :
    ¬ (DiscreteVectorField.empty (⊤ : AbstractSimplicialComplex (Fin 3))).IsOptimal := by
  set E := DiscreteVectorField.empty (⊤ : AbstractSimplicialComplex (Fin 3))
  intro hopt
  obtain ⟨V, hVopt, hc0, _⟩ := exists_optimal_gradient_top_fin_three
  have hle := (DiscreteVectorField.isOptimal_def E).mp hopt |>.2 V
    ((DiscreteVectorField.isOptimal_def V).mp hVopt).1 0
  have he0 : E.criticalCount 0 = 3 := by
    have hset : E.criticalSimplices 0 = {{0}, {1}, {2}} := by
      ext σ; simp only [E, DiscreteVectorField.mem_criticalSimplices_iff,
        DiscreteVectorField.isCritical_empty_iff, TauCeti.AbstractSimplicialComplex.mem_top_iff]
      refine ⟨fun ⟨hc, _⟩ ↦ ?_, fun hm ↦ ?_⟩
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc; fin_cases v <;> simp
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl <;> decide
    rw [DiscreteVectorField.criticalCount_def, hset]; decide
  omega

/-- Optimal two-pair gradient vector field on the hollow triangle `standardSuccSimplexBoundary 1`:
`{1} ↗ {0, 1}` and `{2} ↗ {0, 2}`, leaving `{0}` and `{1, 2}` critical. -/
private def optBoundaryOne : DiscreteVectorField (standardSuccSimplexBoundary 1) where
  up σ :=
    if σ = {1} then some {0, 1}
    else if σ = {2} then some {0, 2}
    else none
  down σ :=
    if σ = {0, 1} then some {1}
    else if σ = {0, 2} then some {2}
    else none
  up_mem := by
    intro α β h
    split_ifs at h with h1 h2 <;> cases h
    · subst h1; exact ⟨mem_standardSuccSimplexBoundary_iff.mpr ⟨by decide, by decide⟩,
        mem_standardSuccSimplexBoundary_iff.mpr ⟨by decide, by decide⟩, by decide, by decide⟩
    · subst h2; exact ⟨mem_standardSuccSimplexBoundary_iff.mpr ⟨by decide, by decide⟩,
        mem_standardSuccSimplexBoundary_iff.mpr ⟨by decide, by decide⟩, by decide, by decide⟩
  up_iff_down := by
    intro α β; constructor <;> intro h <;> split_ifs at h with h1 h2 <;> cases h
    · subst h1; decide
    · subst h2; decide
    · subst h1; decide
    · subst h2; decide
  up_none_of_down_some := by
    intro σ α h; split_ifs at h with h1 h2 <;> cases h
    · subst h1; decide
    · subst h2; decide
  up_eq_none_of_notMem := by
    intro σ hσ; split_ifs with h1 h2
    · exact (hσ (h1 ▸ mem_standardSuccSimplexBoundary_iff.mpr ⟨by decide, by decide⟩)).elim
    · exact (hσ (h2 ▸ mem_standardSuccSimplexBoundary_iff.mpr ⟨by decide, by decide⟩)).elim
    · rfl
  down_eq_none_of_notMem := by
    intro σ hσ; split_ifs with h1 h2
    · exact (hσ (h1 ▸ mem_standardSuccSimplexBoundary_iff.mpr ⟨by decide, by decide⟩)).elim
    · exact (hσ (h2 ▸ mem_standardSuccSimplexBoundary_iff.mpr ⟨by decide, by decide⟩)).elim
    · rfl

private lemma optBoundaryOne_isGradient : optBoundaryOne.IsGradientVectorField := by
  refine DiscreteVectorField.IsGradientVectorField.of_height
    (fun σ : Finset (Fin 3) ↦ if (0 : Fin 3) ∈ σ then 0 else 1) ?_
  rintro α α' ⟨β, hup, hface, hne⟩
  dsimp only [optBoundaryOne] at hup
  split_ifs at hup with h1 h2 <;> cases hup
  · subst h1
    have hcard : α'.card = 1 := by
      have h2' : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
      have := hface.2; omega
    rcases fin3_card_one_cases hcard with rfl | rfl | rfl
    · decide
    · exact (hne rfl).elim
    · exact absurd hface.1.1 (by decide)
  · subst h2
    have hcard : α'.card = 1 := by
      have h2' : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
      have := hface.2; omega
    rcases fin3_card_one_cases hcard with rfl | rfl | rfl
    · decide
    · exact absurd hface.1.1 (by decide)
    · exact (hne rfl).elim

private lemma optBoundaryOne_isCritical_iff (σ : Finset (Fin 3)) :
    optBoundaryOne.IsCritical σ ↔ σ = {0} ∨ σ = {1, 2} := by
  constructor
  · rintro ⟨hmem, hup, hdown⟩
    obtain ⟨hne, hssub⟩ := mem_standardSuccSimplexBoundary_iff.mp hmem
    have hcard_lt : σ.card < 3 := by simpa [Finset.card_fin] using Finset.card_lt_card hssub
    have hcard_pos : 1 ≤ σ.card := Finset.card_pos.mpr hne
    dsimp only [optBoundaryOne] at hup hdown
    rcases (show σ.card = 1 ∨ σ.card = 2 by omega) with hc1 | hc2
    · rcases fin3_card_one_cases hc1 with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hup (by decide)
      · exact absurd hup (by decide)
    · rcases fin3_card_two_cases hc2 with rfl | rfl | rfl
      · exact absurd hdown (by decide)
      · exact absurd hdown (by decide)
      · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨mem_standardSuccSimplexBoundary_iff.mpr ⟨by decide, by decide⟩, by decide, by decide⟩
    · exact ⟨mem_standardSuccSimplexBoundary_iff.mpr ⟨by decide, by decide⟩, by decide, by decide⟩

/-- Optimal gradient vector field on the hollow triangle `standardSuccSimplexBoundary 1` achieving
`c_0 = 1`, `c_1 = 1`, and `c_p = 0` for `p ≥ 2`. -/
theorem exists_optimal_gradient_standardSuccSimplexBoundary_one :
    ∃ V : DiscreteVectorField (standardSuccSimplexBoundary 1),
      V.IsOptimal ∧ V.criticalCount 0 = 1 ∧ V.criticalCount 1 = 1 ∧
        ∀ p, 2 ≤ p → V.criticalCount p = 0 := by
  have hc0 : optBoundaryOne.criticalCount 0 = 1 := by
    have hset : optBoundaryOne.criticalSimplices 0 = {{0}} := by
      ext σ; simp only [DiscreteVectorField.mem_criticalSimplices_iff,
        optBoundaryOne_isCritical_iff, Finset.mem_singleton]
      exact ⟨fun ⟨hc, h⟩ ↦ h.elim id fun h12 ↦ by subst h12; simp at hc,
        fun h ↦ by subst h; exact ⟨by decide, Or.inl rfl⟩⟩
    rw [DiscreteVectorField.criticalCount_def, hset]; decide
  have hc1 : optBoundaryOne.criticalCount 1 = 1 := by
    have hset : optBoundaryOne.criticalSimplices 1 = {{1, 2}} := by
      ext σ; simp only [DiscreteVectorField.mem_criticalSimplices_iff,
        optBoundaryOne_isCritical_iff, Finset.mem_singleton]
      exact ⟨fun ⟨hc, h⟩ ↦ h.elim (fun h0 ↦ by subst h0; simp at hc) id,
        fun h ↦ by subst h; exact ⟨by decide, Or.inr rfl⟩⟩
    rw [DiscreteVectorField.criticalCount_def, hset]; decide
  have hc_ge2 : ∀ p, 2 ≤ p → optBoundaryOne.criticalCount p = 0 := by
    intro p hp
    have hset : optBoundaryOne.criticalSimplices p = ∅ := by
      ext σ; simp only [DiscreteVectorField.mem_criticalSimplices_iff,
        optBoundaryOne_isCritical_iff, Finset.notMem_empty, iff_false]
      rintro ⟨hc, rfl | rfl⟩ <;> (simp at hc; omega)
    rw [DiscreteVectorField.criticalCount_def, hset]; rfl
  have hbd : ∀ σ ∈ standardSuccSimplexBoundary 1, σ.card ≤ 2 := fun σ hσ ↦ by
    have hlt := Finset.card_lt_card (mem_standardSuccSimplexBoundary_iff.mp hσ).2
    rw [Finset.card_fin] at hlt; omega
  have heq : ∀ p, optBoundaryOne.criticalCount p =
      (standardSuccSimplexBoundary 1).bettiNumber ℚ p := by
    intro p
    match p with
    | 0 => rw [hc0, bettiNumber_standardSuccSimplexBoundary_one_zero ℚ]
    | 1 => rw [hc1, bettiNumber_standardSuccSimplexBoundary_one_one ℚ]
    | n + 2 =>
      rw [hc_ge2 (n + 2) (by omega), bettiNumber_eq_zero_of_bound ℚ hbd (by omega)]
  exact ⟨optBoundaryOne, optBoundaryOne_isGradient.isOptimal_of_eq_bettiNumber ℚ heq,
    hc0, hc1, hc_ge2⟩

/-- The empty discrete vector field on `standardSuccSimplexBoundary 1` is not optimal. -/
theorem not_isOptimal_empty_standardSuccSimplexBoundary_one :
    ¬ (DiscreteVectorField.empty (standardSuccSimplexBoundary 1)).IsOptimal := by
  intro hopt
  obtain ⟨V, hVopt, hc0, _, _⟩ := exists_optimal_gradient_standardSuccSimplexBoundary_one
  have hle := (DiscreteVectorField.isOptimal_def _).mp hopt |>.2 V
    ((DiscreteVectorField.isOptimal_def _).mp hVopt).1 0
  have he0 : (DiscreteVectorField.empty (standardSuccSimplexBoundary 1)).criticalCount 0 = 3 := by
    have hset : (DiscreteVectorField.empty (standardSuccSimplexBoundary 1)).criticalSimplices 0 =
        {{0}, {1}, {2}} := by
      ext σ; simp only [DiscreteVectorField.mem_criticalSimplices_iff,
        DiscreteVectorField.isCritical_empty_iff]
      refine ⟨fun ⟨hc, _⟩ ↦ ?_, fun hm ↦ ?_⟩
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc; fin_cases v <;> simp
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl <;>
          exact ⟨by decide, mem_standardSuccSimplexBoundary_iff.mpr ⟨by decide, by decide⟩⟩
    rw [DiscreteVectorField.criticalCount_def, hset]; decide
  omega

/-- Cyclic three-pair discrete vector field on `standardSuccSimplexBoundary 1`:
`{0} ↗ {0, 1}`, `{1} ↗ {1, 2}`, `{2} ↗ {0, 2}`, leaving zero critical simplices. -/
private def cyclicBoundaryOne : DiscreteVectorField (standardSuccSimplexBoundary 1) where
  up σ :=
    if σ = {0} then some {0, 1}
    else if σ = {1} then some {1, 2}
    else if σ = {2} then some {0, 2}
    else none
  down σ :=
    if σ = {0, 1} then some {0}
    else if σ = {1, 2} then some {1}
    else if σ = {0, 2} then some {2}
    else none
  up_mem := by
    intro α β h
    split_ifs at h with h1 h2 h3 <;> cases h
    · subst h1; exact ⟨mem_standardSuccSimplexBoundary_iff.mpr ⟨by decide, by decide⟩,
        mem_standardSuccSimplexBoundary_iff.mpr ⟨by decide, by decide⟩, by decide, by decide⟩
    · subst h2; exact ⟨mem_standardSuccSimplexBoundary_iff.mpr ⟨by decide, by decide⟩,
        mem_standardSuccSimplexBoundary_iff.mpr ⟨by decide, by decide⟩, by decide, by decide⟩
    · subst h3; exact ⟨mem_standardSuccSimplexBoundary_iff.mpr ⟨by decide, by decide⟩,
        mem_standardSuccSimplexBoundary_iff.mpr ⟨by decide, by decide⟩, by decide, by decide⟩
  up_iff_down := by
    intro α β; constructor <;> intro h <;> split_ifs at h with h1 h2 h3 <;> cases h
    · subst h1; decide
    · subst h2; decide
    · subst h3; decide
    · subst h1; decide
    · subst h2; decide
    · subst h3; decide
  up_none_of_down_some := by
    intro σ α h; split_ifs at h with h1 h2 h3 <;> cases h
    · subst h1; decide
    · subst h2; decide
    · subst h3; decide
  up_eq_none_of_notMem := by
    intro σ hσ; split_ifs with h1 h2 h3
    · exact (hσ (h1 ▸ mem_standardSuccSimplexBoundary_iff.mpr ⟨by decide, by decide⟩)).elim
    · exact (hσ (h2 ▸ mem_standardSuccSimplexBoundary_iff.mpr ⟨by decide, by decide⟩)).elim
    · exact (hσ (h3 ▸ mem_standardSuccSimplexBoundary_iff.mpr ⟨by decide, by decide⟩)).elim
    · rfl
  down_eq_none_of_notMem := by
    intro σ hσ; split_ifs with h1 h2 h3
    · exact (hσ (h1 ▸ mem_standardSuccSimplexBoundary_iff.mpr ⟨by decide, by decide⟩)).elim
    · exact (hσ (h2 ▸ mem_standardSuccSimplexBoundary_iff.mpr ⟨by decide, by decide⟩)).elim
    · exact (hσ (h3 ▸ mem_standardSuccSimplexBoundary_iff.mpr ⟨by decide, by decide⟩)).elim
    · rfl

/-- Sharpness witness for acyclicity in the weak Morse inequalities: the cyclic discrete vector
field on `standardSuccSimplexBoundary 1` has `c_1 = 0 < 1 = β_1(∂Δ²; 𝔽)` over every division ring
`𝔽`, so `IsGradientVectorField` cannot be dropped from `bettiNumber_le_criticalCount`. -/
theorem exists_cyclic_dvf_criticalCount_lt_bettiNumber (𝔽 : Type v) [DivisionRing 𝔽] :
    ∃ V : DiscreteVectorField (standardSuccSimplexBoundary 1),
      ¬ V.IsGradientVectorField ∧
        V.criticalCount 1 < (standardSuccSimplexBoundary 1).bettiNumber 𝔽 1 := by
  have hc1 : cyclicBoundaryOne.criticalCount 1 = 0 := by
    have hset : cyclicBoundaryOne.criticalSimplices 1 = ∅ := by
      ext σ; simp only [DiscreteVectorField.mem_criticalSimplices_iff, Finset.notMem_empty,
        iff_false]
      rintro ⟨hc, _, _, hdown⟩
      dsimp only [cyclicBoundaryOne] at hdown
      rcases fin3_card_two_cases hc with rfl | rfl | rfl
      · exact absurd hdown (by decide)
      · exact absurd hdown (by decide)
      · exact absurd hdown (by decide)
    rw [DiscreteVectorField.criticalCount_def, hset]; rfl
  have hlt : cyclicBoundaryOne.criticalCount 1 <
      (standardSuccSimplexBoundary 1).bettiNumber 𝔽 1 := by
    rw [hc1, bettiNumber_standardSuccSimplexBoundary_one_one 𝔽]; omega
  refine ⟨cyclicBoundaryOne, fun hgrad ↦ ?_, hlt⟩
  have hle := hgrad.bettiNumber_le_criticalCount 𝔽 1
  omega

end Witnesses

end AbstractSimplicialComplex
