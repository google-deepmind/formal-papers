module

public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.UnitInterval
public import PaperLib.Topology.CWComplex.SliceCoveringHomotopy

import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.PartitionOfUnity
import PaperLib.Geometry.Manifold.CompactLieSlice.OrbitManifold
import PaperLib.Geometry.Manifold.CompactLieSlice.OrbitTypeFiniteness
import PaperLib.Topology.Algebra.OrbitSpaceCompact.Separation

/-!
# Palais's Equivariant Covering Homotopy Theorem for Smooth Compact Lie Group Actions

This module establishes Palais's equivariant covering homotopy theorem (with stationarity) for
smooth actions of compact finite-dimensional real Lie groups on compact boundaryless smooth
manifolds, together with its stabilizer-preserving section lifting corollary, unconditionally under
standard Lean axioms.

## Main results

* `PaperLib.Topology.exists_equivariant_covering_homotopy`: Palais's global stationary equivariant
  covering homotopy theorem for compact smooth `G`-manifolds, proved by strong induction on
  `dim M` using local slice-tube lifting from
  `PaperLib.Topology.CWComplex.SliceCoveringHomotopy` and a countable partition of unity
  on the paracompact orbit space `X / G`.
* `PaperLib.Topology.exists_section_covering_homotopy`: stabilizer-preserving section covering
  homotopy corollary obtained by pullback along an initial section `s₀ : Z → M`.

## References

* R. S. Palais, *The Classification of $G$-Spaces*, Memoirs of the American Mathematical Society
  **36**, AMS, 1960.
* G. E. Bredon, *Introduction to Compact Transformation Groups*, Pure and Applied Mathematics
  **46**, Academic Press, 1972 (Ch. II, §7).
* T. tom Dieck, *Transformation Groups*, De Gruyter Studies in Mathematics **8**, Walter de
  Gruyter, 1987.
* Aleksandar Miladinović, *$G\operatorname{-CGWH}$ spaces and their (homotopy) colimits*,
  arXiv:2508.19037 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Function Module Set Topology
open scoped ContDiff InnerProductSpace Manifold Pointwise

namespace PaperLib.Topology

universe u v w

/-! ### 1. Unit-interval interpolation, subspace orbit quotients, and lift-extension step -/

section Helpers

private def interpI (a b s : unitInterval) : unitInterval :=
  ⟨(1 - (s : ℝ)) * (a : ℝ) + (s : ℝ) * (b : ℝ), by
    have ⟨_, _⟩ := a.property; have ⟨_, _⟩ := b.property; have ⟨_, _⟩ :=
        s.property; constructor <;> nlinarith⟩

private theorem continuous_interpI :
    Continuous (fun p : (unitInterval × unitInterval) × unitInterval ↦
      interpI p.1.1 p.1.2 p.2) :=
  Continuous.subtype_mk (by
    have h1 : Continuous fun p : (unitInterval × unitInterval) × unitInterval ↦ (p.1.1 : ℝ) :=
      continuous_subtypeVal.comp (continuous_fst.comp continuous_fst)
    have h2 : Continuous fun p : (unitInterval × unitInterval) × unitInterval ↦ (p.1.2 : ℝ) :=
      continuous_subtypeVal.comp (continuous_snd.comp continuous_fst)
    have h3 : Continuous fun p : (unitInterval × unitInterval) × unitInterval ↦ (p.2 : ℝ) :=
      continuous_subtypeVal.comp continuous_snd
    exact ((continuous_const.sub h3).mul h1).add (h3.mul h2)) _

private theorem interpI_zero (a b : unitInterval) : interpI a b 0 = a := by ext; simp [interpI]

private theorem interpI_self (a s : unitInterval) : interpI a a s = a := by
  ext; simp only [interpI]; ring

private theorem interpI_le_of_le {a b s : unitInterval} {c : ℝ}
    (ha : (a : ℝ) ≤ c) (hb : (b : ℝ) ≤ c) : (interpI a b s : ℝ) ≤ c := by
  have ⟨_, _⟩ := s.property; change (1 - (s : ℝ)) * (a : ℝ) + (s : ℝ) * (b : ℝ) ≤ c; nlinarith

private theorem le_interpI_of_le {a b s : unitInterval} {c : ℝ}
    (ha : c ≤ (a : ℝ)) (hb : c ≤ (b : ℝ)) : c ≤ (interpI a b s : ℝ) := by
  have ⟨_, _⟩ := s.property; change c ≤ (1 - (s : ℝ)) * (a : ℝ) + (s : ℝ) * (b : ℝ); nlinarith

private def fracI (a b m : unitInterval) (hab : a < b) (ham : a ≤ m) (hmb : m ≤ b) :
    unitInterval :=
  ⟨((m : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ)), by
    have hpos : (0 : ℝ) < (b : ℝ) - (a : ℝ) := sub_pos.mpr (show (a : ℝ) < (b : ℝ) from hab)
    exact ⟨div_nonneg (sub_nonneg.mpr (show (a : ℝ) ≤ (m : ℝ) from ham)) hpos.le,
      (div_le_one hpos).mpr (sub_le_sub_right (show (m : ℝ) ≤ (b : ℝ) from hmb) _)⟩⟩

private theorem interpI_fracI {a b m : unitInterval} (hab : a < b) (ham : a ≤ m) (hmb : m ≤ b) :
    interpI a b (fracI a b m hab ham hmb) = m := by
  ext
  have hne : (b : ℝ) - (a : ℝ) ≠ 0 := (sub_pos.mpr (show (a : ℝ) < (b : ℝ) from hab)).ne'
  change (1 - ((m : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ))) * (a : ℝ) +
    (((m : ℝ) - (a : ℝ)) / ((b : ℝ) - (a : ℝ))) * (b : ℝ) = (m : ℝ)
  field_simp [hne]; ring

@[instance_reducible]
private def preimageMulAction {G : Type u} {X : Type w} [Group G] [MulAction G X]
    (S : Set (MulAction.orbitRel.Quotient G X)) :
    MulAction G {x : X // Quotient.mk (MulAction.orbitRel G X) x ∈ S} where
  smul g x := ⟨g • x.val, by
    rw [show Quotient.mk (MulAction.orbitRel G X) (g • x.val) =
      Quotient.mk (MulAction.orbitRel G X) x.val from Quotient.sound ⟨g, rfl⟩]; exact x.property⟩
  one_smul x := Subtype.ext (one_smul G x.val)
  mul_smul g₁ g₂ x := Subtype.ext (mul_smul g₁ g₂ x.val)

private theorem preimageContinuousSMul {G : Type u} {X : Type w} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    (S : Set (MulAction.orbitRel.Quotient G X)) :
    let _ := preimageMulAction S
    ContinuousSMul G {x : X // Quotient.mk (MulAction.orbitRel G X) x ∈ S} := by
  let _ := preimageMulAction S
  exact ⟨Continuous.subtype_mk (continuous_fst.smul (continuous_subtypeVal.comp continuous_snd)) _⟩

private def orbitRelQuotient_preimage_homeomorph {G : Type u} {X : Type w} [Group G]
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (S : Set (MulAction.orbitRel.Quotient G X)) :
    let _ := preimageMulAction S
    MulAction.orbitRel.Quotient G {x : X // Quotient.mk (MulAction.orbitRel G X) x ∈ S} ≃ₜ S := by
  let _ := preimageMulAction S
  let XS := {x : X // Quotient.mk (MulAction.orbitRel G X) x ∈ S}
  let _ : ContinuousConstSMul G XS :=
    ⟨fun g ↦ Continuous.subtype_mk ((continuous_const_smul g).comp continuous_subtypeVal) _⟩
  let toFun : MulAction.orbitRel.Quotient G XS → S :=
    Quotient.lift (fun x ↦ ⟨Quotient.mk
        (MulAction.orbitRel G X) x.val, x.property⟩) fun _ _ ⟨g, hg⟩ ↦
      Subtype.ext (Quotient.sound ⟨g, congrArg Subtype.val hg⟩)
  have hcont : Continuous toFun :=
    continuous_quot_lift _ (Continuous.subtype_mk
      (continuous_quotient_mk'.comp continuous_subtypeVal) _)
  have hbij : Function.Bijective toFun :=
    ⟨fun q₁ q₂ hq ↦ by
      obtain ⟨x₁, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨x₂, rfl⟩ := Quotient.exists_rep q₂
      obtain ⟨g, hg⟩ := Quotient.exact (congrArg Subtype.val hq)
      exact Quotient.sound ⟨g, Subtype.ext hg⟩,
    fun ⟨q, hq⟩ ↦ by obtain ⟨x, rfl⟩ := Quotient.exists_rep q; exact ⟨Quotient.mk _ ⟨x, hq⟩, rfl⟩⟩
  have hopen : IsOpenMap toFun := fun O hO ↦ by
    obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp (hO.preimage continuous_quotient_mk')
    have himg : IsOpen (Quotient.mk (MulAction.orbitRel G X) '' U) :=
      MulAction.isOpenQuotientMap_quotientMk.isOpenMap U hU_open
    have hset : toFun '' O = Subtype.val ⁻¹' (Quotient.mk (MulAction.orbitRel G X) '' U) := by
      ext ⟨q, hq⟩; simp only [mem_image, mem_preimage]
      refine ⟨?_, ?_⟩
      · rintro ⟨q', hq'O, hqq'⟩; obtain ⟨x, rfl⟩ := Quotient.exists_rep q'
        have hxU : x.val ∈ U := by
          have h1 : x ∈ Quotient.mk' (s := MulAction.orbitRel G XS) ⁻¹' O := hq'O
          rwa [← hU_eq] at h1
        exact ⟨x.val, hxU, congrArg Subtype.val hqq'⟩
      · rintro ⟨x, hxU, rfl⟩
        have hxO : Quotient.mk (MulAction.orbitRel G XS) (⟨x, hq⟩ : XS) ∈ O := by
          have h1 : (⟨x, hq⟩ : XS) ∈ Subtype.val ⁻¹' U := hxU; rwa [hU_eq] at h1
        exact ⟨Quotient.mk _ ⟨x, hq⟩, hxO, rfl⟩
    exact hset ▸ himg.preimage continuous_subtypeVal
  exact (Equiv.ofBijective toFun hbij).toHomeomorphOfIsInducing
    (Topology.isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
      ⟨hcont, hbij.1, hopen⟩).isInducing

/-- Single-step extension of a time-clamped `G`-equivariant lift from `a` to `b` using a
stationary lift `H` over a closed subset `S ⊆ X / G` containing `{q | a q < b q}`. -/
private theorem extend_lift_step
    {G : Type u} [Group G]
    {M : Type v} [TopologicalSpace M] [MulAction G M]
    {X : Type w} [TopologicalSpace X] [MulAction G X]
    (F : MulAction.orbitRel.Quotient G X × unitInterval → MulAction.orbitRel.Quotient G M)
    (a b : MulAction.orbitRel.Quotient G X → unitInterval)
    (ha_cont : Continuous a) (hb_cont : Continuous b) (hab : ∀ q, a q ≤ b q)
    (S : Set (MulAction.orbitRel.Quotient G X)) (hS_closed : IsClosed S)
    (hS_cov : ∀ q, a q < b q → q ∈ S)
    (L : X × unitInterval → M) (hL_cont : Continuous L)
    (hL_eq : ∀ (g : G) (x : X) (t : unitInterval), L (g • x, t) = g • L (x, t))
    (hL_clamp : ∀ x t, L (x, t) = L (x, min t (a (Quotient.mk (MulAction.orbitRel G X) x))))
    (hL_lift : ∀ x t, Quotient.mk (MulAction.orbitRel G M) (L (x, t)) =
      F (Quotient.mk (MulAction.orbitRel G X) x,
        min t (a (Quotient.mk (MulAction.orbitRel G X) x))))
    (H : {x : X // Quotient.mk (MulAction.orbitRel G X) x ∈ S} × unitInterval → M)
    (hH_cont : Continuous H)
    (hH_eq : ∀ (g : G) (x : {x : X // Quotient.mk (MulAction.orbitRel G X) x ∈ S})
      (s : unitInterval), let _ := preimageMulAction S; H (g • x, s) = g • H (x, s))
    (hH_zero : ∀ x, H (x, 0) = L (x.val, 1))
    (hH_lift : ∀ x s, Quotient.mk (MulAction.orbitRel G M) (H (x, s)) =
      F (Quotient.mk (MulAction.orbitRel G X) x.val,
        interpI (a (Quotient.mk (MulAction.orbitRel G X) x.val))
          (b (Quotient.mk (MulAction.orbitRel G X) x.val)) s))
    (hH_stat : ∀ x,
      (∀ s : unitInterval, F (Quotient.mk (MulAction.orbitRel G X) x.val,
          interpI (a (Quotient.mk (MulAction.orbitRel G X) x.val))
            (b (Quotient.mk (MulAction.orbitRel G X) x.val)) s) =
        F (Quotient.mk (MulAction.orbitRel G X) x.val,
          a (Quotient.mk (MulAction.orbitRel G X) x.val))) →
      ∀ s : unitInterval, H (x, s) = L (x.val, 1)) :
    ∃ L' : X × unitInterval → M,
      Continuous L' ∧
      (∀ (g : G) (x : X) (t : unitInterval), L' (g • x, t) = g • L' (x, t)) ∧
      (∀ x t, L' (x, t) = L' (x, min t (b (Quotient.mk (MulAction.orbitRel G X) x)))) ∧
      (∀ x t, Quotient.mk (MulAction.orbitRel G M) (L' (x, t)) =
        F (Quotient.mk (MulAction.orbitRel G X) x,
          min t (b (Quotient.mk (MulAction.orbitRel G X) x)))) ∧
      (∀ x t, t ≤ a (Quotient.mk (MulAction.orbitRel G X) x) ∨
        a (Quotient.mk (MulAction.orbitRel G X) x) = b (Quotient.mk (MulAction.orbitRel G X) x) →
        L' (x, t) = L (x, t)) ∧
      (∀ x, (∀ t : unitInterval, F (Quotient.mk (MulAction.orbitRel G X) x, t) =
          F (Quotient.mk (MulAction.orbitRel G X) x, 0)) →
        (∀ t : unitInterval, L (x, t) = L (x, 0)) →
        ∀ t : unitInterval, L' (x, t) = L (x, 0)) := by
  classical
  let πX : X → MulAction.orbitRel.Quotient G X := Quotient.mk (MulAction.orbitRel G X)
  let L' : X × unitInterval → M := fun p ↦
    if h : a (πX p.1) < b (πX p.1) ∧ a (πX p.1) < p.2 then
      H (⟨p.1, hS_cov _ h.1⟩, fracI (a (πX p.1)) (b (πX p.1)) (min p.2 (b (πX p.1))) h.1
        (le_min h.2.le h.1.le) (min_le_right _ _))
    else L p
  have hL'_eq_L : ∀ x t, t ≤ a (πX x) ∨ a (πX x) = b (πX x) → L' (x, t) = L (x, t) := fun x t h ↦ by
    dsimp only [L']; rw [dite_eq_right]
    rintro ⟨h1, h2⟩; rcases h with ht | heq
    · exact not_lt_of_ge ht h2
    · exact h1.ne heq
  have hL_one_eq : ∀ x, L (x, 1) = L (x, a (πX x)) := fun x ↦ by
    rw [hL_clamp x 1, min_eq_right (show a (πX x) ≤ 1 from (a (πX x)).property.2)]
  have hL'_cont : Continuous L' := by
    rw [continuous_iff_continuousAt]; rintro ⟨x₀, t₀⟩
    by_cases hS0 : πX x₀ ∉ S
    · have hopen : IsOpen ((fun p : X × unitInterval ↦ πX p.1) ⁻¹' Sᶜ) :=
        hS_closed.isOpen_compl.preimage (continuous_quotient_mk'.comp continuous_fst)
      refine (hL_cont.continuousAt).congr (Filter.EventuallyEq.symm ?_)
      filter_upwards [hopen.mem_nhds hS0] with ⟨x, t⟩ hx
      exact hL'_eq_L x t (Or.inr (le_antisymm (hab _) (not_lt.mp fun hlt ↦ hx (hS_cov _ hlt))))
    · push Not at hS0
      by_cases hab0 : a (πX x₀) < b (πX x₀)
      · let U_lt : Set (X × unitInterval) := {p | a (πX p.1) < b (πX p.1)}
        have hU_open : IsOpen U_lt :=
          isOpen_lt (ha_cont.comp (continuous_quotient_mk'.comp continuous_fst))
            (hb_cont.comp (continuous_quotient_mk'.comp continuous_fst))
        let sFun : U_lt → unitInterval := fun p ↦
          fracI (a (πX p.val.1)) (b (πX p.val.1))
            (max (a (πX p.val.1)) (min p.val.2 (b (πX p.val.1)))) p.property
            (le_max_left _ _) (max_le p.property.le (min_le_right _ _))
        have hsFun_cont : Continuous sFun := Continuous.subtype_mk (by
          have hval : Continuous (Subtype.val : U_lt → X × unitInterval) := continuous_subtypeVal
          have ha_c := continuous_subtypeVal.comp (ha_cont.comp
            (continuous_quotient_mk'.comp (continuous_fst.comp hval)))
          have hb_c := continuous_subtypeVal.comp (hb_cont.comp
            (continuous_quotient_mk'.comp (continuous_fst.comp hval)))
          have ht_c := continuous_subtypeVal.comp (continuous_snd.comp hval)
          exact ((ha_c.max (ht_c.min hb_c)).sub ha_c).div (hb_c.sub ha_c) fun p ↦
            (sub_pos.mpr (show (a (πX p.val.1) : ℝ) < (b (πX p.val.1) : ℝ) from p.property)).ne') _
        let ψ : U_lt → M := fun p ↦ H (⟨p.val.1, hS_cov _ p.property⟩, sFun p)
        have hψ_cont : Continuous ψ := hH_cont.comp
          ((Continuous.subtype_mk (continuous_fst.comp continuous_subtypeVal) _).prodMk hsFun_cont)
        have hcont_U : Continuous (U_lt.domRestrict L') := by
          let C₁ : Set U_lt := {p | p.val.2 ≤ a (πX p.val.1)}
          let C₂ : Set U_lt := {p | a (πX p.val.1) ≤ p.val.2}
          have ha_U : Continuous fun p : U_lt ↦ a (πX p.val.1) :=
            ha_cont.comp (continuous_quotient_mk'.comp (continuous_fst.comp continuous_subtypeVal))
          have h1 : ContinuousOn (U_lt.domRestrict L') C₁ :=
            (hL_cont.comp continuous_subtypeVal).continuousOn.congr fun p hp ↦
              hL'_eq_L p.val.1 p.val.2 (Or.inl hp)
          have h2 : ContinuousOn (U_lt.domRestrict L') C₂ :=
            hψ_cont.continuousOn.congr fun p hp ↦ by
              rcases lt_or_eq_of_le (show a (πX p.val.1) ≤ p.val.2 from hp) with hlt | heq
              · dsimp only [Set.domRestrict, L', ψ, sFun]; rw [dite_eq_left ⟨p.property,
                hlt⟩]; congr 2; ext
                simp only [fracI]; rw [max_eq_right (le_min hlt.le p.property.le)]
              · change L' p.val = ψ p; rw [hL'_eq_L p.val.1 p.val.2 (Or.inl heq.ge)]
                have hs0 : sFun p = 0 := by
                  ext
                  have hlt_ab : a (πX p.val.1) < b (πX p.val.1) := p.property
                  have hmax : max (a (πX p.val.1)) (min p.val.2 (b (πX p.val.1))) =
                      a (πX p.val.1) := by
                    rw [← heq, min_eq_left hlt_ab.le, max_self]
                  change ((max (a (πX p.val.1)) (min p.val.2 (b (πX p.val.1))) : unitInterval) -
                    (a (πX p.val.1) : ℝ)) / ((b (πX p.val.1) : ℝ) - (a (πX p.val.1) : ℝ)) = 0
                  rw [hmax, sub_self, zero_div]
                dsimp only [ψ]; rw [hs0, hH_zero, hL_one_eq, heq]
          have hunion : C₁ ∪ C₂ = univ := by
            ext p; exact iff_of_true (le_total p.val.2 (a (πX p.val.1))) trivial
          rw [← continuousOn_univ, ← hunion]
          exact h1.union_of_isClosed h2
            (isClosed_le (continuous_snd.comp continuous_subtypeVal) ha_U)
            (isClosed_le ha_U (continuous_snd.comp continuous_subtypeVal))
        exact (continuousOn_iff_continuous_domRestrict.mpr hcont_U).continuousAt
          (hU_open.mem_nhds hab0)
      · have hab_eq : a (πX x₀) = b (πX x₀) := le_antisymm (hab _) (not_lt.mp hab0)
        by_cases ht0 : t₀ < a (πX x₀)
        · have hopen : IsOpen {p : X × unitInterval | p.2 < a (πX p.1)} :=
            isOpen_lt continuous_snd (ha_cont.comp (continuous_quotient_mk'.comp continuous_fst))
          refine (hL_cont.continuousAt).congr (Filter.EventuallyEq.symm ?_)
          filter_upwards [hopen.mem_nhds ht0] with ⟨x, t⟩ hlt
          exact hL'_eq_L x t (Or.inl hlt.le)
        · push Not at ht0; rw [ContinuousAt, tendsto_nhds]; intro O hO_open hO_mem
          have hL_val : L (x₀, t₀) = L (x₀, 1) := by
            rw [hL_clamp x₀ t₀, min_eq_right ht0, ← hL_one_eq]
          have hL'_val : L' (x₀, t₀) = L (x₀, 1) := by
            rw [hL'_eq_L x₀ t₀ (Or.inr hab_eq), hL_val]
          rw [hL'_val] at hO_mem
          have hstat : ∀ s : unitInterval, H (⟨x₀, hS0⟩, s) = L (x₀, 1) :=
            hH_stat ⟨x₀, hS0⟩ fun s ↦ by rw [← hab_eq, interpI_self]
          have hsub_tube : ({(⟨x₀, hS0⟩ : {x // πX x ∈ S})} ×ˢ (univ : Set unitInterval)) ⊆
              H ⁻¹' O := by
            rintro ⟨y, s⟩ ⟨hy, _⟩; dsimp only at hy
            rw [mem_singleton_iff.mp hy, mem_preimage, hstat s]; exact hO_mem
          obtain ⟨N_S, V_I, hN_S_open, _, hx₀_N_S, hV_I, hN_S_sub⟩ :=
            generalized_tube_lemma isCompact_singleton isCompact_univ
              (hO_open.preimage hH_cont) hsub_tube
          obtain ⟨N, hN_open, hN_eq⟩ := isOpen_induced_iff.mp hN_S_open
          have hx₀_N : x₀ ∈ N := by
            have h1 : (⟨x₀, hS0⟩ : {x // πX x ∈ S}) ∈ N_S := hx₀_N_S (mem_singleton _)
            rwa [← hN_eq] at h1
          have hW_open : IsOpen ((N ×ˢ (univ : Set unitInterval)) ∩ L ⁻¹' O) :=
            (hN_open.prod isOpen_univ).inter (hO_open.preimage hL_cont)
          filter_upwards [hW_open.mem_nhds ⟨⟨hx₀_N, mem_univ _⟩,
            show L (x₀, t₀) ∈ O by rw [hL_val]; exact hO_mem⟩] with ⟨x, t⟩ ⟨⟨hxN, _⟩, hLx⟩
          change (if h : a (πX x) < b (πX x) ∧ a (πX x) < t then _ else L (x, t)) ∈ O
          split_ifs with h
          · have hx_NS : (⟨x, hS_cov _ h.1⟩ : {y // πX y ∈ S}) ∈ N_S := by
              have h1 : (⟨x, hS_cov _ h.1⟩ : {y // πX y ∈ S}) ∈ Subtype.val ⁻¹' N := hxN
              rwa [hN_eq] at h1
            exact hN_S_sub ⟨hx_NS, hV_I (mem_univ _)⟩
          · exact hLx
  refine ⟨L', hL'_cont, ?_, ?_, ?_, hL'_eq_L, ?_⟩
  · intro g x t
    have hπ : πX (g • x) = πX x := Quotient.sound ⟨g, rfl⟩
    dsimp only [L']; split_ifs with h1 h2 h2
    · let _ := preimageMulAction S
      have harg : (⟨g • x, hS_cov _ h1.1⟩ : {y // πX y ∈ S}) = g • ⟨x, hS_cov _ h2.1⟩ := rfl
      have hfrac : fracI (a (πX (g • x))) (b (πX (g • x))) (min t (b (πX (g • x)))) h1.1
          (le_min h1.2.le h1.1.le) (min_le_right _ _) =
          fracI (a (πX x)) (b (πX x)) (min t (b (πX x))) h2.1
            (le_min h2.2.le h2.1.le) (min_le_right _ _) := by ext; simp [fracI, hπ]
      rw [harg, hfrac, hH_eq]
    · exact (h2 (hπ ▸ h1)).elim
    · exact (h1 (hπ.symm ▸ h2)).elim
    · exact hL_eq g x t
  · intro x t; dsimp only [L']
    by_cases h1 : a (πX x) < b (πX x) ∧ a (πX x) < t
    · have h2 : a (πX x) < b (πX x) ∧ a (πX x) < min t (b (πX x)) := ⟨h1.1, lt_min h1.2 h1.1⟩
      rw [dite_eq_left h1, dite_eq_left h2]; congr 2; ext
      simp only [fracI, πX, min_assoc, min_self]
    · have h2 : ¬ (a (πX x) < b (πX x) ∧ a (πX x) < min t (b (πX x))) := fun hm ↦
        h1 ⟨hm.1, lt_of_lt_of_le hm.2 (min_le_left _ _)⟩
      rw [dite_eq_right h1, dite_eq_right h2, hL_clamp x t, hL_clamp x (min t (b (πX x)))]
      congr 2; rw [min_assoc, min_eq_right (hab (πX x))]
  · intro x t; dsimp only [L']; split_ifs with h
    · rw [hH_lift, interpI_fracI]
    · rw [hL_lift]; congr 1
      by_cases hlt : a (πX x) < b (πX x)
      · have hta : t ≤ a (πX x) := not_lt.mp fun hgt ↦ h ⟨hlt, hgt⟩
        rw [min_eq_left hta, min_eq_left (hta.trans hlt.le)]
      · rw [le_antisymm (hab _) (not_lt.mp hlt)]
  · intro x hF_const hL_const t; dsimp only [L']; split_ifs with h
    · rw [hH_stat ⟨x, hS_cov _ h.1⟩
        (fun s ↦ by dsimp only; rw [hF_const (interpI _ _ s), hF_const (a _)]) _, hL_const 1]
    · exact hL_const t

end Helpers

/-! ### 2. Palais's global equivariant covering homotopy theorem -/

section GlobalCoveringHomotopy

/-- **Palais's equivariant covering homotopy theorem with stationarity**
(`thm:ech-global-covering-homotopy`). Let `G` be a compact finite-dimensional smooth real Lie
group acting smoothly on a compact Hausdorff boundaryless finite-dimensional smooth manifold `M`,
and let `X` be a second-countable metrizable `G`-space. Any continuous orbit-type-preserving
homotopy `F : (X / G) × unitInterval → M / G` starting at `π_M ∘ f₀` lifts to a continuous
`G`-equivariant homotopy `Ftilde : X × unitInterval → M` starting at `f₀` that is stationary on
every orbit whose path in `M / G` is constant. -/
theorem exists_equivariant_covering_homotopy
    {G : Type u} [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G]
    {d n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {M : Type v} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [MulAction G M] [ContMDiffSMul (𝓡 d) (𝓡 n) ∞ G M]
    {X : Type w} [TopologicalSpace X] [SecondCountableTopology X]
    [TopologicalSpace.MetrizableSpace X] [MulAction G X] [ContinuousSMul G X]
    (f₀ : X → M) (hf₀_cont : Continuous f₀)
    (hf₀_eq : ∀ (g : G) (x : X), f₀ (g • x) = g • f₀ x)
    (F : MulAction.orbitRel.Quotient G X × unitInterval → MulAction.orbitRel.Quotient G M)
    (hF_cont : Continuous F)
    (hF_zero : ∀ x : X,
      F (Quotient.mk (MulAction.orbitRel G X) x, 0) =
        Quotient.mk (MulAction.orbitRel G M) (f₀ x))
    (hF_orbit : ∀ (q : MulAction.orbitRel.Quotient G X) (t : unitInterval),
      HasSameOrbitType G (F (q, t)) (F (q, 0))) :
    ∃ Ftilde : X × unitInterval → M,
      Continuous Ftilde ∧
      (∀ (g : G) (x : X) (t : unitInterval), Ftilde (g • x, t) = g • Ftilde (x, t)) ∧
      (∀ x : X, Ftilde (x, 0) = f₀ x) ∧
      (∀ (x : X) (t : unitInterval),
        Quotient.mk (MulAction.orbitRel G M) (Ftilde (x, t)) =
          F (Quotient.mk (MulAction.orbitRel G X) x, t)) ∧
      (∀ x : X,
        (∀ t : unitInterval,
          F (Quotient.mk (MulAction.orbitRel G X) x, t) =
            F (Quotient.mk (MulAction.orbitRel G X) x, 0)) →
        ∀ t : unitInterval, Ftilde (x, t) = f₀ x) := by
  classical
  revert G d M X
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ _ _ d _ _ M _ _ _ _ _ _ _ X _ _ _ _ _ f₀ hf₀_cont hf₀_eq F hF_cont hF_zero hF_orbit
    have _ : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := 𝓡 d) (I' := 𝓡 n) ∞
    cases n with
    | zero =>
      have _ : DiscreteTopology M := by
        rw [discreteTopology_iff_isOpen_singleton]; intro x
        have heq : ({x} : Set M) = (chartAt (EuclideanSpace ℝ (Fin 0)) x).source := by
          ext y; exact ⟨fun h ↦ h ▸ mem_chart_source _ _, fun hy ↦
            (chartAt (EuclideanSpace ℝ (Fin 0)) x).injOn hy (mem_chart_source _ x)
              (Subsingleton.elim _ _)⟩
        exact heq ▸ (chartAt (EuclideanSpace ℝ (Fin 0)) x).open_source
      have _ : DiscreteTopology (MulAction.orbitRel.Quotient G M) := by
        rw [discreteTopology_iff_isOpen_singleton]; intro q
        obtain ⟨x, rfl⟩ := Quotient.exists_rep q
        simpa using MulAction.isOpenQuotientMap_quotientMk.isOpenMap {x} (isOpen_discrete _)
      refine ⟨fun p ↦ f₀ p.1, hf₀_cont.comp continuous_fst, fun g x _ ↦ hf₀_eq g x,
        fun _ ↦ rfl, fun x t ↦ ?_, fun _ _ _ ↦ rfl⟩
      rw [← hF_zero x]
      have hclopen : IsClopen
          ((fun r : unitInterval ↦ F (Quotient.mk (MulAction.orbitRel G X) x, r)) ⁻¹'
            {F (Quotient.mk (MulAction.orbitRel G X) x, 0)}) :=
        (isClopen_discrete _).preimage (hF_cont.comp (continuous_const.prodMk continuous_id))
      have huniv := (isClopen_iff.mp hclopen).resolve_left (Set.Nonempty.ne_empty ⟨0, rfl⟩)
      have ht : t ∈ (fun r : unitInterval ↦ F (Quotient.mk (MulAction.orbitRel G X) x, r)) ⁻¹'
          {F (Quotient.mk (MulAction.orbitRel G X) x, 0)} := by
        rw [huniv]; exact mem_univ t
      exact ht.symm
    | succ n' =>
      by_cases hX_empty : IsEmpty X
      · exact ⟨fun p ↦ isEmptyElim p.1, continuous_of_discreteTopology,
          fun _ x _ ↦ isEmptyElim x, fun x ↦ isEmptyElim x, fun x _ ↦ isEmptyElim x,
          fun x _ _ ↦ isEmptyElim x⟩
      have _ : Nonempty X := not_isEmpty_iff.mp hX_empty
      let B := MulAction.orbitRel.Quotient G X
      let πX : X → B := Quotient.mk (MulAction.orbitRel G X)
      let πM : M → MulAction.orbitRel.Quotient G M := Quotient.mk (MulAction.orbitRel G M)
      have _ : Nonempty B := ⟨πX (Classical.arbitrary X)⟩
      have _ : SecondCountableTopology M :=
        PaperLib.Manifold.secondCountableTopology_of_compact_chartedSpace_euclidean (n := n' + 1)
      have _ : SecondCountableTopology B := _root_.Manifold.secondCountableTopology_orbitRelQuotient
      have _ : ParacompactSpace X := by
        let _ := TopologicalSpace.metrizableSpaceMetric X; infer_instance
      have _ : NormalSpace X := by let _ := TopologicalSpace.metrizableSpaceMetric X; infer_instance
      have _ : ParacompactSpace B := MulAction.paracompactSpace_orbitRelQuotient
      have _ : NormalSpace B := MulAction.normalSpace_orbitRelQuotient
      obtain ⟨g_met, hinv⟩ :=
        _root_.Manifold.exists_invariant_contMDiffRiemannianMetric (𝓡 d) (𝓡 (n' + 1)) G M
      let _ : Bundle.RiemannianBundle (fun y : M ↦ TangentSpace (𝓡 (n' + 1)) y) :=
        ⟨g_met.toRiemannianMetric⟩
      let _ : IsContMDiffRiemannianBundle (𝓡 (n' + 1)) ∞ (EuclideanSpace ℝ (Fin (n' + 1)))
          (fun y : M ↦ TangentSpace (𝓡 (n' + 1)) y) := Bundle.instIsContMDiffRiemannianBundle g_met
      have hslice_all := fun m : M ↦
        _root_.Manifold.exists_riemannian_slice_ball (𝓡 d) (𝓡 (n' + 1)) G hinv m
      choose εm hεm hnormDom_m hopen_m hexp_m htube_m using hslice_all
      let Vm : M → Set M := fun m ↦
        Set.range (_root_.Manifold.sweptExpSliceMap (𝓡 d) (𝓡 (n' + 1)) G m (εm m))
      let Om : M → Set (MulAction.orbitRel.Quotient G M) := fun m ↦ πM '' Vm m
      have hOm_open : ∀ m : M, IsOpen (Om m) := fun m ↦
        MulAction.isOpenQuotientMap_quotientMk.isOpenMap _ (by
          dsimp only [Vm]; rw [← Set.image_univ]; exact hopen_m m univ isOpen_univ)
      have hm_in_Om : ∀ m : M, πM m ∈ Om m := fun m ↦
        ⟨m, ⟨(1, ⟨0, Metric.mem_ball_self (hεm m)⟩), by
          simp [_root_.Manifold.sweptExpSliceMap_apply]⟩, rfl⟩
      -- Step 1: Local time-grid open cover `{U_b}_{b ∈ B}` of `B`
      have hlocal_grid : ∀ b : B, ∃ (U : Set B) (N : ℕ) (ms : Fin N → M),
          IsOpen U ∧ b ∈ U ∧ 1 ≤ N ∧
          ∀ (b' : B), b' ∈ U → ∀ (j : Fin N) (t : unitInterval),
            ((j : ℕ) : ℝ) / (N : ℝ) ≤ (t : ℝ) →
            (t : ℝ) ≤ (((j : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ) → F (b', t) ∈ Om (ms j) := by
        intro b
        have hpt : ∀ t : unitInterval, ∃ (U_t : Set B) (J_t : Set unitInterval) (m_t : M),
            IsOpen U_t ∧ IsOpen J_t ∧ b ∈ U_t ∧ t ∈ J_t ∧ U_t ×ˢ J_t ⊆ F ⁻¹' Om m_t := fun t ↦ by
          obtain ⟨m_t, hm_t⟩ := Quotient.exists_rep (F (b, t))
          obtain ⟨U_t, J_t, h1, h2, h3, h4, h5⟩ := isOpen_prod_iff.mp
            ((hOm_open m_t).preimage hF_cont) b t (by rw [mem_preimage, ← hm_t]; exact hm_in_Om m_t)
          exact ⟨U_t, J_t, m_t, h1, h2, h3, h4, h5⟩
        choose Ut Jt mt hUt_open hJt_open hbUt htJt hsub_t using hpt
        obtain ⟨Tfin, hTfin⟩ := isCompact_univ.elim_finite_subcover Jt hJt_open
          fun t _ ↦ mem_iUnion.mpr ⟨t, htJt t⟩
        let U : Set B := ⋂ t ∈ Tfin, Ut t
        have hU_open : IsOpen U := Tfin.finite_toSet.isOpen_biInter fun t _ ↦ hUt_open t
        obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set unitInterval))
          isCompact_univ (c := fun t : Tfin ↦ Jt t.val) (fun t ↦ hJt_open t.val) (fun s _ ↦ by
            rcases mem_iUnion₂.mp (hTfin (mem_univ s)) with ⟨t, ht, hst⟩
            exact mem_iUnion.mpr ⟨⟨t, ht⟩, hst⟩)
        obtain ⟨N', hN'⟩ := exists_nat_one_div_lt hδ_pos
        let N := N' + 1
        have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
        have hchoose_j : ∀ j : Fin N, ∃ t_j : Tfin, ∀ s : unitInterval,
            ((j : ℕ) : ℝ) / (N : ℝ) ≤ (s : ℝ) →
            (s : ℝ) ≤ (((j : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ) → s ∈ Jt t_j.val := fun j ↦ by
          let s_j : unitInterval := ⟨((j : ℕ) : ℝ) / (N : ℝ),
            by positivity, (div_le_one hN_pos).mpr (Nat.cast_le.mpr (le_of_lt j.isLt))⟩
          obtain ⟨t_j, ht_j⟩ := hleb s_j (mem_univ s_j)
          refine ⟨t_j, fun s hs1 hs2 ↦ ht_j ?_⟩
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs1)]
          have hdiff : (((j : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ) - ((j : ℕ) : ℝ) / (N : ℝ) =
              1 / (N : ℝ) := by push_cast; ring
          have hinv_lt : (1 : ℝ) / (N : ℝ) < δ := by simpa [N] using hN'
          linarith
        choose tj htj using hchoose_j
        exact ⟨U, N, fun j ↦ mt (tj j).val, hU_open, mem_iInter₂.mpr fun t _ ↦ hbUt t,
          Nat.succ_le_succ (Nat.zero_le _), fun b' hb' j t ht1 ht2 ↦
            hsub_t (tj j).val ⟨mem_iInter₂.mp hb' (tj j).val (tj j).property, htj j t ht1 ht2⟩⟩
      choose Ub Nb msb hUb_open hbUb hNb_ge hUb_cov using hlocal_grid
      -- Step 2: Countable open subcover indexed by `ℕ` and subordinate partition of unity
      obtain ⟨T, hT_count, hT_cov⟩ := TopologicalSpace.isOpen_iUnion_countable Ub hUb_open
      have hT_nonempty : T.Nonempty := by
        by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
        have hmem : Classical.arbitrary B ∈ ⋃ b : B, Ub b :=
          mem_iUnion.mpr ⟨_, hbUb (Classical.arbitrary B)⟩
        rw [← hT_cov, h] at hmem; simp at hmem
      obtain ⟨seq, hseq⟩ := hT_count.exists_eq_range hT_nonempty
      let Wcov : ℕ → Set B := fun k ↦ Ub (seq k)
      have hWcov_univ : (univ : Set B) ⊆ ⋃ k : ℕ, Wcov k := fun b _ ↦ by
        rcases mem_iUnion₂.mp (hT_cov.symm ▸ mem_iUnion.mpr ⟨b, hbUb b⟩) with ⟨b', hb'T, hbb'⟩
        rw [hseq] at hb'T; obtain ⟨k, rfl⟩ := hb'T; exact mem_iUnion.mpr ⟨k, hbb'⟩
      obtain ⟨ρ_pu, hρ_sub⟩ := PartitionOfUnity.exists_isSubordinate (ι := ℕ) isClosed_univ
        Wcov (fun k ↦ hUb_open (seq k)) hWcov_univ
      have hsum_le_one : ∀ (k : ℕ) (b : B), ∑ i ∈ Finset.range k, ρ_pu i b ≤ 1 := fun k b ↦ by
        have hfin : (Function.support fun i ↦ ρ_pu i b).Finite :=
          (ρ_pu.locallyFinite.point_finite b).subset fun _ hi ↦ hi
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_union_right (s₁ := hfin.toFinset) (s₂ := Finset.range k))
          fun i _ _ ↦ ρ_pu.nonneg i b
        have h2 : ∑ i ∈ hfin.toFinset ∪ Finset.range k, ρ_pu i b = ∑ᶠ i, ρ_pu i b :=
          (finsum_eq_sum_of_support_subset _ fun i hi ↦
            Finset.mem_coe.mpr (Finset.mem_union_left _ (hfin.mem_toFinset.mpr hi))).symm
        rwa [h2, ρ_pu.sum_eq_one (mem_univ b)] at h1
      let μ : ℕ → B → unitInterval := fun k b ↦
        ⟨∑ i ∈ Finset.range k, ρ_pu i b,
          Finset.sum_nonneg fun i _ ↦ ρ_pu.nonneg i b, hsum_le_one k b⟩
      have hμ_cont : ∀ k, Continuous (μ k) := fun k ↦ Continuous.subtype_mk (by
        induction k with
        | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact continuous_const
        | succ k ihk =>
          rw [show (fun b : B ↦ ∑ i ∈ Finset.range (k + 1), ρ_pu i b) =
            fun b ↦ (∑ i ∈ Finset.range k, ρ_pu i b) + ρ_pu k b from
            funext fun b ↦ Finset.sum_range_succ _ k]
          exact ihk.add (ρ_pu k).continuous) _
      have hμ_mono : ∀ k b, μ k b ≤ μ (k + 1) b := fun k b ↦ by
        change ∑ i ∈ Finset.range k, ρ_pu i b ≤ ∑ i ∈ Finset.range (k + 1), ρ_pu i b
        rw [Finset.sum_range_succ]; linarith [ρ_pu.nonneg k b]
      have hμ_zero : ∀ b, μ 0 b = 0 := fun b ↦ by ext; simp [μ]
      -- Step 3: Advance from `μ k` to `μ (k + 1)` across `Nb (seq k)` slice-tube substeps
      have hstep_k : ∀ (k : ℕ) (L : X × unitInterval → M),
          Continuous L → (∀ (g : G) (x : X) (t : unitInterval), L (g • x, t) = g • L (x, t)) →
          (∀ x, L (x, 0) = f₀ x) → (∀ x t, L (x, t) = L (x, min t (μ k (πX x)))) →
          (∀ x t, πM (L (x, t)) = F (πX x, min t (μ k (πX x)))) →
          (∀ x, (∀ t : unitInterval, F (πX x, t) = F (πX x, 0)) →
            ∀ t : unitInterval, L (x, t) = f₀ x) →
          ∃ L' : X × unitInterval → M,
            Continuous L' ∧ (∀ (g : G) (x : X) (t : unitInterval), L' (g • x, t) = g • L' (x, t)) ∧
            (∀ x, L' (x, 0) = f₀ x) ∧ (∀ x t, L' (x, t) = L' (x, min t (μ (k + 1) (πX x)))) ∧
            (∀ x t, πM (L' (x, t)) = F (πX x, min t (μ (k + 1) (πX x)))) ∧
            (∀ x t, ρ_pu k (πX x) = 0 → L' (x, t) = L (x, t)) ∧
            (∀ x, (∀ t : unitInterval, F (πX x, t) = F (πX x, 0)) →
              ∀ t : unitInterval, L' (x, t) = f₀ x) := by
        intro k L hL_cont hL_eq hL_zero hL_clamp hL_lift hL_stat
        let N := Nb (seq k)
        have hN_ge : 1 ≤ N := hNb_ge (seq k)
        have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
        let gridPt : ℕ → unitInterval := fun j ↦
          ⟨min ((j : ℝ) / (N : ℝ)) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩
        let τ : ℕ → B → unitInterval := fun j b ↦ max (μ k b) (min (μ (k + 1) b) (gridPt j))
        have hτ_cont : ∀ j, Continuous (τ j) := fun j ↦
          (hμ_cont k).max ((hμ_cont (k + 1)).min continuous_const)
        have hτ_zero : ∀ b, τ 0 b = μ k b := fun b ↦ by
          ext; dsimp only [τ, gridPt]; simp
        have hτ_N : ∀ b, τ N b = μ (k + 1) b := fun b ↦ by
          ext; dsimp only [τ, gridPt]
          change max (μ k b : ℝ) (min (μ (k + 1) b : ℝ) (min ((N : ℝ) / (N : ℝ)) 1)) = _
          rw [div_self hN_pos.ne', min_self, min_eq_left (μ (k + 1) b).property.2,
            max_eq_right (show (μ k b : ℝ) ≤ (μ (k + 1) b : ℝ) from hμ_mono k b)]
        have hτ_mono : ∀ j b, τ j b ≤ τ (j + 1) b := fun j b ↦
          max_le_max le_rfl (min_le_min le_rfl (min_le_min
            (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ j)) hN_pos.le) le_rfl))
        have hτ_const_of_zero : ∀ j b, ρ_pu k b = 0 → τ j b = μ k b := fun j b h0 ↦ by
          have heq : μ (k + 1) b = μ k b := by
            ext; change ∑ i ∈ Finset.range (k + 1), ρ_pu i b = ∑ i ∈ Finset.range k, ρ_pu i b
            rw [Finset.sum_range_succ, h0, add_zero]
          dsimp only [τ]; rw [heq, max_eq_left (min_le_left _ _)]
        have hinner : ∀ j ≤ N, ∃ Lj : X × unitInterval → M,
            Continuous Lj ∧ (∀ (g : G) (x : X) (t : unitInterval), Lj (g • x, t) = g • Lj (x, t)) ∧
            (∀ x, Lj (x, 0) = f₀ x) ∧ (∀ x t, Lj (x, t) = Lj (x, min t (τ j (πX x)))) ∧
            (∀ x t, πM (Lj (x, t)) = F (πX x, min t (τ j (πX x)))) ∧
            (∀ x t, ρ_pu k (πX x) = 0 → Lj (x, t) = L (x, t)) ∧
            (∀ x, (∀ t : unitInterval, F (πX x, t) = F (πX x, 0)) →
              ∀ t : unitInterval, Lj (x, t) = f₀ x) := by
          intro j; induction j with
          | zero =>
            intro _
            exact ⟨L, hL_cont, hL_eq, hL_zero, fun x t ↦ by rw [hτ_zero]; exact hL_clamp x t,
              fun x t ↦ by rw [hτ_zero]; exact hL_lift x t, fun _ _ _ ↦ rfl, hL_stat⟩
          | succ j ihj =>
            intro hj_le
            have hj_lt : j < N := Nat.lt_of_succ_le hj_le
            obtain ⟨Lj, hLj_cont, hLj_eq, hLj_zero, hLj_clamp, hLj_lift, hLj_same, hLj_stat⟩ :=
              ihj (Nat.le_of_lt hj_lt)
            let Sj : Set B := tsupport (ρ_pu k) ∩
              {b : B | (μ k b : ℝ) ≤ (((j + 1 : ℕ) : ℝ) / (N : ℝ)) ∧
                ((j : ℝ) / (N : ℝ)) ≤ (μ (k + 1) b : ℝ)}
            have hSj_closed : IsClosed Sj := (isClosed_tsupport _).inter
              ((isClosed_le (continuous_subtypeVal.comp (hμ_cont k)) continuous_const).inter
                (isClosed_le continuous_const (continuous_subtypeVal.comp (hμ_cont (k + 1)))))
            have hj1 : ((j : ℝ) / (N : ℝ)) ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr hj_lt.le)
            have hj2 : (((j + 1 : ℕ) : ℝ) / (N : ℝ)) ≤ 1 :=
              (div_le_one hN_pos).mpr (Nat.cast_le.mpr hj_le)
            have hstep_j : (j : ℝ) / (N : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / (N : ℝ) :=
              div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ j)) hN_pos.le
            have hSj_cov : ∀ b, τ j b < τ (j + 1) b → b ∈ Sj := fun b hlt ↦ by
              have hρ_ne : ρ_pu k b ≠ 0 := fun h0 ↦ by
                rw [hτ_const_of_zero j b h0, hτ_const_of_zero (j + 1) b h0] at hlt
                exact lt_irrefl _ hlt
              have h1 : (μ k b : ℝ) ≤ (((j + 1 : ℕ) : ℝ) / (N : ℝ)) := by
                by_contra hc; push Not at hc
                have h1' : τ j b = μ k b := Subtype.ext (by
                  change max (μ k b : ℝ) (min (μ (k + 1) b : ℝ) (min ((j : ℝ) / (N : ℝ)) 1)) = _
                  exact max_eq_left (le_trans (min_le_right _ _)
                    (le_trans (min_le_left _ _) (le_trans hstep_j hc.le))))
                have h2' : τ (j + 1) b = μ k b := Subtype.ext (by
                  change max (μ k b : ℝ)
                    (min (μ (k + 1) b : ℝ) (min (((j + 1 : ℕ) : ℝ) / (N : ℝ)) 1)) = _
                  exact max_eq_left (le_trans (min_le_right _ _)
                    (le_trans (min_le_left _ _) hc.le)))
                rw [h1', h2'] at hlt; exact lt_irrefl _ hlt
              have h2 : ((j : ℝ) / (N : ℝ)) ≤ (μ (k + 1) b : ℝ) := by
                by_contra hc; push Not at hc
                have hm1 : μ (k + 1) b ≤ gridPt j := by
                  change (μ (k + 1) b : ℝ) ≤ min _ _; rw [min_eq_left hj1]; exact hc.le
                have hm2 : μ (k + 1) b ≤ gridPt (j + 1) := by
                  change (μ (k + 1) b : ℝ) ≤ min _ _
                  rw [min_eq_left hj2]; exact le_trans hc.le hstep_j
                have h1' : τ j b = μ (k + 1) b := by
                  dsimp only [τ]; rw [min_eq_left hm1, max_eq_right (hμ_mono k b)]
                have h2' : τ (j + 1) b = μ (k + 1) b := by
                  dsimp only [τ]; rw [min_eq_left hm2, max_eq_right (hμ_mono k b)]
                rw [h1', h2'] at hlt; exact lt_irrefl _ hlt
              exact ⟨subset_tsupport _ hρ_ne, h1, h2⟩
            have hSj_in_slice : ∀ b ∈ Sj, ∀ s : unitInterval,
                F (b, interpI (τ j b) (τ (j + 1) b) s) ∈ Om (msb (seq k) ⟨j, hj_lt⟩) := by
              rintro b ⟨hb_supp, hμk_le, hj_le_μ⟩ s
              have hτj_ge : (j : ℝ) / (N : ℝ) ≤ (τ j b : ℝ) := by
                change _ ≤ max _ (min _ (min _ _)); rw [min_eq_left hj1]
                exact le_trans (le_min hj_le_μ le_rfl) (le_max_right _ _)
              have hτj_le : (τ j b : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / (N : ℝ) := by
                change max _ (min _ (min _ _)) ≤ _; rw [min_eq_left hj1]
                exact max_le hμk_le (le_trans (min_le_right _ _) hstep_j)
              have hτj1_le : (τ (j + 1) b : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / (N : ℝ) := by
                change max _ (min _ (min _ _)) ≤ _; rw [min_eq_left hj2]
                exact max_le hμk_le (min_le_right _ _)
              exact hUb_cov (seq k) b (hρ_sub k hb_supp) ⟨j, hj_lt⟩ _
                (le_interpI_of_le hτj_ge (le_trans hτj_ge (hτ_mono j b)))
                (interpI_le_of_le hτj_le hτj1_le)
            let XS := {x : X // πX x ∈ Sj}
            let _ := preimageMulAction Sj; have _ := preimageContinuousSMul Sj
            have _ : SecondCountableTopology XS :=
              (Topology.IsInducing.mk rfl :
                Topology.IsInducing (Subtype.val : XS → X)).secondCountableTopology
            let eXS := orbitRelQuotient_preimage_homeomorph Sj
            let m0 := msb (seq k) ⟨j, hj_lt⟩
            let g₀ : XS → M := fun x ↦ Lj (x.val, 1)
            have hg₀_range : ∀ x : XS, g₀ x ∈ Vm m0 := fun x ↦ by
              have hmk : πM (g₀ x) ∈ Om m0 := by
                rw [show πM (g₀ x) = F (πX x.val, τ j (πX x.val)) by
                  dsimp only [g₀]
                  rw [hLj_lift, min_eq_right (show τ j (πX x.val) ≤
                      1 from (τ j (πX x.val)).property.2)],
                  ← interpI_zero (τ j (πX x.val)) (τ (j + 1) (πX x.val))]
                exact hSj_in_slice (πX x.val) x.property 0
              rcases hmk with ⟨_, ⟨⟨g₁, v₁⟩, rfl⟩, hy⟩
              obtain ⟨g₂, hg₂⟩ := Quotient.exact hy
              refine ⟨(g₂⁻¹ * g₁, v₁), ?_⟩
              rw [_root_.Manifold.sweptExpSliceMap_apply, mul_smul]
              have hsm : g₂ • g₀ x = _root_.Manifold.sweptExpSliceMap (𝓡 d) (𝓡 (n' + 1)) G m0
                  (εm m0) (g₁, v₁) := hg₂
              rw [_root_.Manifold.sweptExpSliceMap_apply] at hsm; rw [← hsm, inv_smul_smul]
            let Hhom : MulAction.orbitRel.Quotient G XS × unitInterval →
                MulAction.orbitRel.Quotient G M :=
              fun p ↦ F ((eXS p.1).val, interpI (τ j (eXS p.1).val) (τ (j + 1) (eXS p.1).val) p.2)
            have hHhom_cont : Continuous Hhom :=
              have hbase : Continuous fun p : MulAction.orbitRel.Quotient G XS × unitInterval ↦
                  (eXS p.1).val :=
                continuous_subtypeVal.comp (eXS.continuous.comp continuous_fst)
              hF_cont.comp (hbase.prodMk (continuous_interpI.comp
                ((((hτ_cont j).comp hbase).prodMk ((hτ_cont (j + 1)).comp hbase)).prodMk
                  continuous_snd)))
            have heXS_mk : ∀ x : XS, (eXS (Quotient.mk (MulAction.orbitRel G XS) x)).val =
                πX x.val :=
              fun _ ↦ rfl
            obtain ⟨Hj, hHj_cont, hHj_eq, hHj_zero, hHj_lift, _, hHj_stat⟩ :=
              exists_equivariant_covering_homotopy_sliceTube hinv m0 (hεm m0) (hnormDom_m m0)
                (hopen_m m0) (hexp_m m0) (htube_m m0)
                (fun m hm H _ _ _ _ dH _ _ N _ _ _ _ _ _ _ Y _ _ _ _ _ g₀ hg₀ hg₀_eq Hh hHh hHh0
                  hHho ↦ ih m hm (G := H) (d := dH) (M := N) (X := Y) g₀ hg₀ hg₀_eq Hh hHh hHh0
                    hHho)
                g₀ (hLj_cont.comp (continuous_subtypeVal.prodMk continuous_const))
                (fun g x ↦ hLj_eq g x.val 1) hg₀_range Hhom hHhom_cont
                (fun x ↦ by
                  dsimp only [Hhom, g₀]
                  rw [heXS_mk, interpI_zero]
                  change F (πX x.val, τ j (πX x.val)) = πM (Lj (x.val, 1))
                  rw [hLj_lift, min_eq_right (show τ j (πX x.val) ≤
                      1 from (τ j (πX x.val)).property.2)])
                (fun q s ↦ hasSameOrbitType_trans (hF_orbit (eXS q).val _)
                  (hasSameOrbitType_symm (hF_orbit (eXS q).val _)))
                (fun q s ↦ hSj_in_slice (eXS q).val (eXS q).property s)
            obtain ⟨Lj', hLj'_cont, hLj'_eq, hLj'_clamp, hLj'_lift, hLj'_same_step, hLj'_stat⟩ :=
              extend_lift_step F (τ j) (τ (j + 1)) (hτ_cont j) (hτ_cont (j + 1)) (hτ_mono j)
                Sj hSj_closed hSj_cov Lj hLj_cont hLj_eq hLj_clamp hLj_lift
                Hj hHj_cont hHj_eq hHj_zero hHj_lift (fun x hconst s ↦
                  hHj_stat x (fun r ↦ by
                    change F ((eXS (Quotient.mk (MulAction.orbitRel G XS) x)).val,
                        interpI (τ j (eXS (Quotient.mk (MulAction.orbitRel G XS) x)).val)
                          (τ (j + 1) (eXS (Quotient.mk (MulAction.orbitRel G XS) x)).val) r) =
                      F ((eXS (Quotient.mk (MulAction.orbitRel G XS) x)).val,
                        interpI (τ j (eXS (Quotient.mk (MulAction.orbitRel G XS) x)).val)
                          (τ (j + 1) (eXS (Quotient.mk (MulAction.orbitRel G XS) x)).val) 0)
                    rw [heXS_mk, interpI_zero]
                    exact hconst r) s)
            exact ⟨Lj', hLj'_cont, hLj'_eq,
              fun x ↦ by
                rw [hLj'_same_step x 0 (Or.inl (show (0 : unitInterval) ≤ τ j (πX x) from
                  (τ j (πX x)).property.1)), hLj_zero],
              hLj'_clamp, hLj'_lift,
              fun x t h0 ↦ by
                rw [hLj'_same_step x t (Or.inr (by
                  rw [hτ_const_of_zero j (πX x) h0, hτ_const_of_zero (j + 1) (πX x) h0])),
                  hLj_same x t h0],
              fun x hconst t ↦ by
                rw [hLj'_stat x hconst (fun s ↦ by rw [hLj_stat x hconst s, hLj_zero]) t, hLj_zero]⟩
        obtain ⟨LN, hLN_cont, hLN_eq, hLN_zero, hLN_clamp, hLN_lift, hLN_same, hLN_stat⟩ :=
          hinner N le_rfl
        exact ⟨LN, hLN_cont, hLN_eq, hLN_zero, fun x t ↦ by rw [← hτ_N (πX x)]; exact hLN_clamp x t,
          fun x t ↦ by rw [← hτ_N (πX x)]; exact hLN_lift x t, hLN_same, hLN_stat⟩
      -- Step 4: Recursively build `Fseq k` and stabilize locally via `locallyFinite_tsupport`
      let State (k : ℕ) :=
        { L : X × unitInterval → M //
          Continuous L ∧ (∀ (g : G) (x : X) (t : unitInterval), L (g • x, t) = g • L (x, t)) ∧
          (∀ x, L (x, 0) = f₀ x) ∧ (∀ x t, L (x, t) = L (x, min t (μ k (πX x)))) ∧
          (∀ x t, πM (L (x, t)) = F (πX x, min t (μ k (πX x)))) ∧
          (∀ x, (∀ t : unitInterval, F (πX x, t) = F (πX x, 0)) →
            ∀ t : unitInterval, L (x, t) = f₀ x) }
      let Fseq : ∀ k : ℕ, State k := Nat.rec
        ⟨fun p ↦ f₀ p.1, hf₀_cont.comp continuous_fst, fun g x _ ↦ hf₀_eq g x, fun _ ↦ rfl,
          fun _ _ ↦ rfl,
          fun x t ↦ by
            rw [hμ_zero, min_eq_right (show (0 : unitInterval) ≤ t from t.property.1), hF_zero],
          fun _ _ _ ↦ rfl⟩
        fun k st ↦
          let h := hstep_k k st.val st.property.1 st.property.2.1 st.property.2.2.1
              st.property.2.2.2.1 st.property.2.2.2.2.1
            st.property.2.2.2.2.2
          ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1, h.choose_spec.2.2.1,
            h.choose_spec.2.2.2.1, h.choose_spec.2.2.2.2.1, h.choose_spec.2.2.2.2.2.2⟩
      have hFseq_same : ∀ k x t, ρ_pu k (πX x) = 0 →
          (Fseq (k + 1)).val (x, t) = (Fseq k).val (x, t) := fun k x t h0 ↦
        (hstep_k k (Fseq k).val (Fseq k).property.1 (Fseq k).property.2.1 (Fseq k).property.2.2.1
          (Fseq k).property.2.2.2.1 (Fseq k).property.2.2.2.2.1
              (Fseq k).property.2.2.2.2.2).choose_spec.2.2.2.2.2.1
          x t h0
      have hloc_stab : ∀ b : B, ∃ (O : Set B) (K : ℕ),
          IsOpen O ∧ b ∈ O ∧ ∀ b' ∈ O, ∀ k ≥ K, ρ_pu k b' = 0 := fun b ↦ by
        obtain ⟨O, hO_nhd, hfin⟩ := ρ_pu.locallyFinite_tsupport b
        obtain ⟨O', hO'_sub, hO'_open, hbO'⟩ := mem_nhds_iff.mp hO_nhd
        have hfin' : {k : ℕ | (tsupport (ρ_pu k) ∩ O').Nonempty}.Finite :=
          hfin.subset fun _ hk ↦ hk.mono (inter_subset_inter_right _ hO'_sub)
        refine ⟨O', (hfin'.toFinset.sup id) + 1, hO'_open, hbO', fun b' hb' k hk ↦ ?_⟩
        by_contra hne
        have hle : k ≤ hfin'.toFinset.sup id := Finset.le_sup (f := id)
          (hfin'.mem_toFinset.mpr ⟨b', subset_tsupport _ hne, hb'⟩)
        omega
      choose Ob Kb hOb_open hbOb hKb_zero using hloc_stab
      have hμ_eq_one : ∀ (b : B) (k : ℕ), (∀ j ≥ k, ρ_pu j b = 0) → μ k b = 1 := fun b k hzero ↦ by
        ext; change ∑ i ∈ Finset.range k, ρ_pu i b = 1; rw [← ρ_pu.sum_eq_one (mem_univ b)]
        exact (finsum_eq_sum_of_support_subset _ fun i hi ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr
          (by by_contra hge; push Not at hge; exact hi (hzero i hge)))).symm
      have hFseq_stab : ∀ (x : X) (t : unitInterval) (K k : ℕ),
          (∀ j ≥ K, ρ_pu j (πX x) = 0) → K ≤ k → (Fseq k).val (x, t) = (Fseq K).val (x, t) :=
        fun x t K k hzero hKk ↦ by
          induction k, hKk using Nat.le_induction with
          | base => rfl
          | succ m hKm ihm => rw [hFseq_same m x t (hzero m hKm), ihm]
      let Ftilde : X × unitInterval → M := fun p ↦ (Fseq (Kb (πX p.1))).val p
      have hFtilde_eq_Fseq : ∀ (b : B) (x : X) (t : unitInterval), πX x ∈ Ob b →
          Ftilde (x, t) = (Fseq (Kb b)).val (x, t) := fun b x t hx ↦ by
        dsimp only [Ftilde]
        rcases le_total (Kb (πX x)) (Kb b) with hle | hle
        · exact (hFseq_stab x t _ _ (hKb_zero (πX x) (πX x) (hbOb (πX x))) hle).symm
        · exact hFseq_stab x t _ _ (hKb_zero b (πX x) hx) hle
      refine ⟨Ftilde, ?_, ?_, fun x ↦ (Fseq (Kb (πX x))).property.2.2.1 x, ?_,
        fun x hconst t ↦ (Fseq (Kb (πX x))).property.2.2.2.2.2 x hconst t⟩
      · rw [continuous_iff_continuousAt]; rintro ⟨x₀, t₀⟩
        have hopen : IsOpen ((fun p : X × unitInterval ↦ πX p.1) ⁻¹' Ob (πX x₀)) :=
          (hOb_open (πX x₀)).preimage (continuous_quotient_mk'.comp continuous_fst)
        refine ((Fseq (Kb (πX x₀))).property.1.continuousAt).congr (Filter.EventuallyEq.symm ?_)
        filter_upwards [hopen.mem_nhds (hbOb (πX x₀))] with ⟨x, t⟩ hx
        exact hFtilde_eq_Fseq (πX x₀) x t hx
      · intro g x t
        have hπ : πX (g • x) = πX x := Quotient.sound ⟨g, rfl⟩
        dsimp only [Ftilde]; rw [hπ]; exact (Fseq (Kb (πX x))).property.2.1 g x t
      · intro x t
        change πM ((Fseq (Kb (πX x))).val (x, t)) = F (πX x, t)
        rw [(Fseq (Kb (πX x))).property.2.2.2.2.1 x t,
          hμ_eq_one (πX x) (Kb (πX x)) (hKb_zero (πX x) (πX x) (hbOb (πX x))),
          min_eq_left (show t ≤ 1 from t.property.2)]

end GlobalCoveringHomotopy

/-! ### 3. Stabilizer-preserving section covering homotopy corollary -/

section SectionCoveringHomotopy

/-- **Stabilizer-preserving section covering homotopy** (`cor:ech-section-covering-homotopy`).
Any continuous orbit-type-preserving homotopy `F : Z × unitInterval → M / G` starting at `π_M ∘ s₀`
for a continuous map `s₀ : Z → M` lifts to a continuous homotopy `stilde : Z × unitInterval → M`
starting at `s₀` whose stabilizers `MulAction.stabilizer G (stilde (z, t))` coincide identically
with `MulAction.stabilizer G (s₀ z)`. -/
theorem exists_section_covering_homotopy
    {G : Type u} [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G]
    {d n : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {M : Type v} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [MulAction G M] [ContMDiffSMul (𝓡 d) (𝓡 n) ∞ G M]
    {Z : Type w} [TopologicalSpace Z] [SecondCountableTopology Z]
    [TopologicalSpace.MetrizableSpace Z]
    (s₀ : Z → M) (hs₀_cont : Continuous s₀)
    (F : Z × unitInterval → MulAction.orbitRel.Quotient G M) (hF_cont : Continuous F)
    (hF_zero : ∀ z : Z, F (z, 0) = Quotient.mk (MulAction.orbitRel G M) (s₀ z))
    (hF_orbit : ∀ (z : Z) (t : unitInterval), HasSameOrbitType G (F (z, t)) (F (z, 0))) :
    ∃ stilde : Z × unitInterval → M,
      Continuous stilde ∧
      (∀ z : Z, stilde (z, 0) = s₀ z) ∧
      (∀ (z : Z) (t : unitInterval),
        Quotient.mk (MulAction.orbitRel G M) (stilde (z, t)) = F (z, t)) ∧
      (∀ (z : Z) (t : unitInterval),
        MulAction.stabilizer G (stilde (z, t)) = MulAction.stabilizer G (s₀ z)) := by
  classical
  have _ : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := 𝓡 d) (I' := 𝓡 n) ∞
  have _ : SecondCountableTopology M :=
    PaperLib.Manifold.secondCountableTopology_of_compact_chartedSpace_euclidean (n := n)
  have _ : TopologicalSpace.MetrizableSpace M :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable M
  let πM : M → MulAction.orbitRel.Quotient G M := Quotient.mk (MulAction.orbitRel G M)
  let X := { p : Z × M // πM p.2 = πM (s₀ p.1) }
  have _ : SecondCountableTopology X :=
    (Topology.IsInducing.mk rfl :
      Topology.IsInducing (Subtype.val : X → Z × M)).secondCountableTopology
  let actX : MulAction G X :=
    { smul := fun g x ↦ ⟨(x.val.1, g • x.val.2), by
        rw [show πM (g • x.val.2) = πM x.val.2 from Quotient.sound ⟨g, rfl⟩, x.property]⟩
      one_smul := fun x ↦ Subtype.ext (Prod.ext rfl (one_smul G x.val.2))
      mul_smul := fun g₁ g₂ x ↦ Subtype.ext (Prod.ext rfl (mul_smul g₁ g₂ x.val.2)) }
  let _ := actX
  have _ : ContinuousSMul G X :=
    ⟨Continuous.subtype_mk
      ((continuous_fst.comp (continuous_subtypeVal.comp continuous_snd)).prodMk
        (continuous_fst.smul (continuous_snd.comp (continuous_subtypeVal.comp continuous_snd)))) _⟩
  let projZ : MulAction.orbitRel.Quotient G X → Z :=
    Quotient.lift (fun x : X ↦ x.val.1) fun _ _ ⟨_, hg⟩ ↦ (congrArg (fun a : X ↦ a.val.1) hg).symm
  let F' : MulAction.orbitRel.Quotient G X × unitInterval → MulAction.orbitRel.Quotient G M :=
    fun p ↦ F (projZ p.1, p.2)
  obtain ⟨Ftilde, hFtilde_cont, hFtilde_eq, hFtilde_zero, hFtilde_lift, _⟩ :=
    exists_equivariant_covering_homotopy (d := d) (n := n) (fun x : X ↦ x.val.2)
      (continuous_snd.comp continuous_subtypeVal) (fun _ _ ↦ rfl) F'
      (hF_cont.comp (((continuous_quot_lift _
        (continuous_fst.comp continuous_subtypeVal)).comp continuous_fst).prodMk continuous_snd))
      (fun x ↦ by change F (x.val.1, 0) = πM x.val.2; rw [hF_zero, x.property])
      (fun q t ↦ hF_orbit (projZ q) t)
  let ιZ : Z → X := fun z ↦ ⟨(z, s₀ z), rfl⟩
  have hιZ_cont : Continuous ιZ := Continuous.subtype_mk (continuous_id.prodMk hs₀_cont) _
  let stilde : Z × unitInterval → M := fun p ↦ Ftilde (ιZ p.1, p.2)
  refine ⟨stilde, hFtilde_cont.comp ((hιZ_cont.comp continuous_fst).prodMk continuous_snd),
    fun z ↦ hFtilde_zero (ιZ z), fun z t ↦ hFtilde_lift (ιZ z) t, fun z t ↦ ?_⟩
  have hle : MulAction.stabilizer G (s₀ z) ≤ MulAction.stabilizer G (stilde (z, t)) :=
    fun g hg ↦ by
      change g • Ftilde (ιZ z, t) = Ftilde (ιZ z, t)
      rw [← hFtilde_eq, show g • ιZ z = ιZ z from Subtype.ext (Prod.ext rfl hg)]
  obtain ⟨g, hg⟩ := (hasSameOrbitType_mk_iff (stilde (z, t)) (s₀ z)).mp (by
    rw [hFtilde_lift (ιZ z) t, ← hF_zero z]; exact hF_orbit z t)
  have hconj_le : MulAut.conj g • MulAction.stabilizer G (s₀ z) ≤
      MulAction.stabilizer G (s₀ z) := by
    conv_rhs => rw [← hg]
    rintro _ ⟨a, ha, rfl⟩; exact ⟨a, hle ha, rfl⟩
  have hstab_closed : IsClosed ((MulAction.stabilizer G (s₀ z) : Subgroup G) : Set G) := by
    rw [show ((MulAction.stabilizer G (s₀ z) : Subgroup G) : Set G) =
      (fun a : G ↦ a • s₀ z) ⁻¹' {s₀ z} by ext a; exact MulAction.mem_stabilizer_iff]
    exact isClosed_singleton.preimage (continuous_id.smul continuous_const)
  have hsame : MulAut.conj g • MulAction.stabilizer G (stilde (z, t)) =
      MulAut.conj g • MulAction.stabilizer G (s₀ z) :=
    hg.trans (PaperLib.Manifold.eq_of_conj_le_closed_subgroup_of_lieGroup (d := d)
      hstab_closed hconj_le).symm
  simpa [← mul_smul, ← map_mul] using congrArg (fun H : Subgroup G ↦ MulAut.conj g⁻¹ • H) hsame

end SectionCoveringHomotopy

end PaperLib.Topology
