/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.ProjectiveSpectrum.ZeroDimPoints
public import PaperLib.NumberTheory.DiophantineApproximation.ProjHilbertVeronese.Basic
public import Mathlib.Algebra.Module.SpanRank
public import Mathlib.RingTheory.Ideal.Height

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Expand
import TauCeti.RingTheory.MvPolynomial.Homogeneous.LinearForm
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PDeriv
import TauCeti.RingTheory.MvPolynomial.Homogeneous.ProjectiveNullstellensatz
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Saturation

/-!
# Almost Complete Intersections, Projective Vanishing Ideals, and Independent Conditions

Algebraic and projective foundations for finite point configurations in
$\mathbb{P}^n_K = \mathbb{P}_K(K^{n+1})$, homogeneous vanishing ideals in
$K[X_0, \dots, X_n]$, and degree-$d$ interpolation conditions:

1. **Almost complete intersection ideals (`PaperLib.Ideal.IsAlmostCompleteIntersection`)**:
   finitely generated proper ideals $I \subsetneq R$ whose minimal generator number satisfies
   $(\mathrm{spanFinrank}(I) : \mathbb{N}_\infty) = \mathrm{ht}(I) + 1$, with non-examples
   `⊤`, `⊥` and `RingEquiv` invariance.
2. **Homogeneous degree-$d$ pieces and equigenerated ideals
   (`PaperLib.MvPolynomial.idealHomogPiece`)**:
   finite-dimensionality and $\dim_K [I]_{d_0} \le \mu(I)$ when $[I]_b = 0$ for all $b < d_0$,
   and $\mu(I) = \dim_K [I]_{d_0}$ for ideals generated in a single degree $d_0$.
3. **Krull height and generator count of point and finite point-set ideals**:
   linear-form presentation, $K$-linear independence, Krull height $n$, and $\mu = n$ for
   `MvPolynomial.homogEvalIdeal v` ($v \neq 0$), height $n$ for finite nonempty intersections,
   and $\mathbb{Q}[X_0, X_1, X_2]$ witnesses `PaperLib.MvPolynomial.coordPointIdealRat` vs.
   $(X_1, X_2)$.
4. **Projective vanishing ideals, rational Zariski topology, and independent conditions**:
   `PaperLib.Projectivization.vanishingIdeal`, `PaperLib.Projectivization.IsZariskiClosed`,
   `PaperLib.Projectivization.IsZariskiOpen`, Galois connection with
   `Projectivization.idealZeroLocus`, irreducibility over infinite fields, rank-nullity, and
   `PaperLib.Projectivization.ImposesIndependentConditions`.

## Main definitions

* `PaperLib.Ideal.IsAlmostCompleteIntersection`: finitely generated proper ideals with
  `(Submodule.spanFinrank I : ℕ∞) = I.height + 1`.
* `PaperLib.MvPolynomial.idealHomogPiece`: the degree-`d` homogeneous piece `[I]_d` of an ideal.
* `PaperLib.MvPolynomial.coordPointIdealRat`: the ideal `(X_0 X_1, X_0 X_2, X_1 X_2)` in
  `ℚ[X_0, X_1, X_2]`.
* `PaperLib.Projectivization.vanishingIdeal`: the homogeneous vanishing ideal `I(Z)` of
  `Z : Set (ℙ K (κ → K))`.
* `PaperLib.Projectivization.IsZariskiClosed`, `PaperLib.Projectivization.IsZariskiOpen`:
  rational Zariski-closed and Zariski-open subsets of `ℙ K (κ → K)`.
* `PaperLib.Projectivization.ImposesIndependentConditions`: finite sets `Z` with
  `MvPolynomial.hilbertFun K n (vanishingIdeal Z) d = Z.ncard`.

## Main results

* `PaperLib.Ideal.isAlmostCompleteIntersection_iff`,
  `PaperLib.Ideal.isAlmostCompleteIntersection_iff_spanRank_toENat`,
  `PaperLib.Ideal.not_isAlmostCompleteIntersection_top`,
  `PaperLib.Ideal.not_isAlmostCompleteIntersection_bot`,
  `PaperLib.RingEquiv.isAlmostCompleteIntersection_map_iff`
* `PaperLib.MvPolynomial.moduleFinite_idealHomogPiece_of_forall_lt_eq_bot`,
  `PaperLib.MvPolynomial.finrank_idealHomogPiece_le_spanFinrank`,
  `PaperLib.MvPolynomial.isHomogeneous_span_range_of_isHomogeneous`,
  `PaperLib.MvPolynomial.idealHomogPiece_span_range_eq_bot_of_lt`,
  `PaperLib.MvPolynomial.idealHomogPiece_span_range_eq_span`,
  `PaperLib.MvPolynomial.spanFinrank_span_range_eq_finrank_idealHomogPiece`,
  `PaperLib.MvPolynomial.fg_and_spanFinrank_span_range_of_isHomogeneous`,
  `PaperLib.MvPolynomial.finrank_idealHomogPiece_span_range_of_linearIndependent`,
  `PaperLib.MvPolynomial.spanFinrank_span_range_of_isHomogeneous_of_linearIndependent`
* `PaperLib.MvPolynomial.homogEvalIdeal_eq_span_sub`,
  `PaperLib.MvPolynomial.linearIndependent_homogEvalIdeal_gen`,
  `PaperLib.MvPolynomial.height_homogEvalIdeal`,
  `PaperLib.MvPolynomial.spanFinrank_homogEvalIdeal`,
  `PaperLib.MvPolynomial.iInf_homogEvalIdeal_ne_top`,
  `PaperLib.MvPolynomial.isRadical_iInf_homogEvalIdeal`,
  `PaperLib.MvPolynomial.isHomogeneous_iInf_homogEvalIdeal`,
  `PaperLib.MvPolynomial.height_iInf_homogEvalIdeal`,
  `PaperLib.MvPolynomial.isAlmostCompleteIntersection_iff_spanFinrank_eq_of_height_eq`,
  `PaperLib.MvPolynomial.isAlmostCompleteIntersection_iff_spanFinrank_eq_of_radical_eq_iInf`,
  `PaperLib.MvPolynomial.isAlmostCompleteIntersection_coordPointIdealRat`,
  `PaperLib.MvPolynomial.not_isAlmostCompleteIntersection_span_X1_X2_rat`,
  `PaperLib.MvPolynomial.exists_ne_zero_eval_ne_zero`,
  `PaperLib.MvPolynomial.hilbertFun_add_finrank_idealHomogPiece`
* `PaperLib.Projectivization.le_vanishingIdeal_iff`,
  `PaperLib.Projectivization.height_vanishingIdeal`,
  `PaperLib.Projectivization.IsZariskiOpen.inter_nonempty`,
  `PaperLib.Projectivization.imposesIndependentConditions_iff_finrank_idealHomogPiece`,
  `PaperLib.Projectivization.hilbertFun_vanishingIdeal_le_ncard`,
  `PaperLib.Projectivization.imposesIndependentConditions_of_ncard_le_succ`

## References

* D. Eisenbud, *Commutative Algebra*, Springer, 1995 (DOI: `10.1007/978-1-4612-5350-1`).
* W. Bruns and J. Herzog, *Cohen-Macaulay Rings*, Cambridge University Press, 1998
  (DOI: `10.1017/cbo9780511608681`).
* D. Cook, B. Harbourne, J. Migliore, and U. Nagel, *Line arrangements and configurations of
  points with an unexpected geometric property*, Compositio Mathematica, 2018
  (DOI: `10.1112/s0010437x18007376`).
* B. Harbourne, J. Migliore, U. Nagel, and Z. Teitler, *Unexpected Hypersurfaces and Where to
  Find Them*, Michigan Mathematical Journal, 2020 (DOI: `10.1307/mmj/1593741748`).
* Jakub Kabat, Beata Strycharz-Szemberg, *Diminished Fermat-type arrangements and unexpected
  curves*, arXiv:2003.02596 (2020) (source licensed under CC BY 4.0).
-/

public section

open scoped LinearAlgebra.Projectivization

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. Almost complete intersection ideals -/

namespace PaperLib.Ideal

variable {R : Type*} [CommRing R]

/-- An ideal `I` of a commutative ring `R` is an **almost complete intersection** if `I` is
finitely generated, proper (`I ≠ ⊤`), and `(Submodule.spanFinrank I : ℕ∞) = I.height + 1`. -/
def IsAlmostCompleteIntersection (I : _root_.Ideal R) : Prop :=
  I.FG ∧ I ≠ ⊤ ∧ (Submodule.spanFinrank I : ℕ∞) = I.height + 1

/-- Definitional equation for `PaperLib.Ideal.IsAlmostCompleteIntersection`. -/
theorem isAlmostCompleteIntersection_def (I : _root_.Ideal R) :
    IsAlmostCompleteIntersection I =
      (I.FG ∧ I ≠ ⊤ ∧ (Submodule.spanFinrank I : ℕ∞) = I.height + 1) := by rfl

@[grind =]
theorem isAlmostCompleteIntersection_iff {I : _root_.Ideal R} :
    IsAlmostCompleteIntersection I ↔
      I.FG ∧ I ≠ ⊤ ∧ (Submodule.spanFinrank I : ℕ∞) = I.height + 1 := by rfl

/-- An almost complete intersection ideal is finitely generated. -/
theorem IsAlmostCompleteIntersection.fg {I : _root_.Ideal R}
    (h : IsAlmostCompleteIntersection I) : I.FG := h.1

/-- An almost complete intersection ideal is proper (`I ≠ ⊤`). -/
theorem IsAlmostCompleteIntersection.ne_top {I : _root_.Ideal R}
    (h : IsAlmostCompleteIntersection I) : I ≠ ⊤ := h.2.1

/-- For an almost complete intersection `I`, `(Submodule.spanFinrank I : ℕ∞) = I.height + 1`. -/
theorem IsAlmostCompleteIntersection.spanFinrank_coe_eq {I : _root_.Ideal R}
    (h : IsAlmostCompleteIntersection I) :
    (Submodule.spanFinrank I : ℕ∞) = I.height + 1 := h.2.2

/-- An almost complete intersection ideal has finite Krull height (`I.height < ⊤`). -/
theorem IsAlmostCompleteIntersection.height_lt_top {I : _root_.Ideal R}
    (h : IsAlmostCompleteIntersection I) : I.height < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro htop
  have hcoe := h.spanFinrank_coe_eq
  rw [htop, top_add] at hcoe
  exact ENat.natCast_ne_top _ hcoe

/-- Characterization of `PaperLib.Ideal.IsAlmostCompleteIntersection` via
`Submodule.spanRank.toENat`. -/
theorem isAlmostCompleteIntersection_iff_spanRank_toENat {I : _root_.Ideal R} :
    IsAlmostCompleteIntersection I ↔
      I.FG ∧ I ≠ ⊤ ∧ I.spanRank.toENat = I.height + 1 := by
  rw [isAlmostCompleteIntersection_iff]
  refine and_congr_right fun hfg ↦ and_congr_right fun _ ↦ ?_
  rw [Submodule.FG.spanRank_eq_spanFinrank hfg, Cardinal.toENat_nat]

/-- The unit ideal `⊤` is never an almost complete intersection. -/
theorem not_isAlmostCompleteIntersection_top :
    ¬ IsAlmostCompleteIntersection (⊤ : _root_.Ideal R) :=
  fun h ↦ h.ne_top rfl

/-- The zero ideal `⊥` is never an almost complete intersection. -/
theorem not_isAlmostCompleteIntersection_bot :
    ¬ IsAlmostCompleteIntersection (⊥ : _root_.Ideal R) := by
  intro h
  have hcoe := h.spanFinrank_coe_eq
  rw [Submodule.spanFinrank_bot, Nat.cast_zero] at hcoe
  cases hht : (⊥ : _root_.Ideal R).height <;> rw [hht] at hcoe <;> norm_cast at hcoe

end PaperLib.Ideal

namespace PaperLib.RingEquiv

open PaperLib.Ideal

private lemma isAlmostCompleteIntersection_map {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {I : _root_.Ideal R} (h : IsAlmostCompleteIntersection I) :
    IsAlmostCompleteIntersection (I.map (e : R →+* S)) := by
  refine ⟨h.fg.map (e : R →+* S), fun htop ↦ h.ne_top ?_, ?_⟩
  · have h1 : (1 : S) ∈ I.map (e : R →+* S) := htop ▸ Submodule.mem_top
    obtain ⟨x, hxI, hx1⟩ := (_root_.Ideal.mem_map_iff_of_surjective _ e.surjective).mp h1
    have hx_eq : x = 1 := e.injective (hx1.trans (map_one e).symm)
    exact _root_.Ideal.eq_top_of_isUnit_mem I (hx_eq ▸ hxI) isUnit_one
  · rw [_root_.Ideal.spanFinrank_map_eq_of_ringEquiv, _root_.RingEquiv.height_map,
      h.spanFinrank_coe_eq]

/-- Ring isomorphisms preserve `PaperLib.Ideal.IsAlmostCompleteIntersection`. -/
theorem isAlmostCompleteIntersection_map_iff {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {I : _root_.Ideal R} :
    IsAlmostCompleteIntersection (I.map (e : R →+* S)) ↔ IsAlmostCompleteIntersection I := by
  refine ⟨fun h ↦ ?_, isAlmostCompleteIntersection_map e⟩
  have hsymm := isAlmostCompleteIntersection_map e.symm h
  have hmap : (I.map (e : R →+* S)).map (e.symm : S →+* R) = I := by
    rw [_root_.Ideal.map_map, show ((e.symm : S →+* R).comp (e : R →+* S)) = RingHom.id R from
      RingHom.ext fun x ↦ e.symm_apply_apply x, _root_.Ideal.map_id]
  rwa [hmap] at hsymm

end PaperLib.RingEquiv

/-! ### 2. Homogeneous pieces, equigenerated ideals, and Krull height of point ideals -/

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial
open PaperLib.Ideal

section IdealHomogPiece

variable {K : Type*} [Field K] {κ : Type*}

/-- The degree-`d` homogeneous piece `[I]_d` of an ideal `I ⊆ K[X_i : i ∈ κ]`, realized as a
`K`-linear submodule of `homogeneousSubmodule κ K d`. -/
noncomputable def idealHomogPiece (I : Ideal (MvPolynomial κ K)) (d : ℕ) :
    Submodule K (homogeneousSubmodule κ K d) :=
  (I.restrictScalars K).comap (homogeneousSubmodule κ K d).subtype

/-- Definitional equation for `PaperLib.MvPolynomial.idealHomogPiece`. -/
theorem idealHomogPiece_def (I : Ideal (MvPolynomial κ K)) (d : ℕ) :
    idealHomogPiece I d =
      (I.restrictScalars K).comap (homogeneousSubmodule κ K d).subtype := by rfl

@[simp, grind =]
theorem mem_idealHomogPiece_iff {I : Ideal (MvPolynomial κ K)} {d : ℕ}
    {x : homogeneousSubmodule κ K d} :
    x ∈ idealHomogPiece I d ↔ (x : MvPolynomial κ K) ∈ I := by rfl

@[simp, grind =]
theorem idealHomogPiece_bot (d : ℕ) :
    idealHomogPiece (⊥ : Ideal (MvPolynomial κ K)) d = ⊥ := by ext; simp

@[simp, grind =]
theorem idealHomogPiece_top (d : ℕ) :
    idealHomogPiece (⊤ : Ideal (MvPolynomial κ K)) d = ⊤ := by ext; simp

@[simp, grind =]
theorem idealHomogPiece_inf (I J : Ideal (MvPolynomial κ K)) (d : ℕ) :
    idealHomogPiece (I ⊓ J) d = idealHomogPiece I d ⊓ idealHomogPiece J d := by ext; simp

/-- Inclusion of ideals induces inclusion of their degree-`d` homogeneous pieces. -/
theorem idealHomogPiece_mono {I J : Ideal (MvPolynomial κ K)} (hIJ : I ≤ J) (d : ℕ) :
    idealHomogPiece I d ≤ idealHomogPiece J d := fun _ hx ↦ hIJ hx

/-- `[I]_d = ⊥` if and only if every degree-`d` homogeneous polynomial in `I` is zero. -/
theorem idealHomogPiece_eq_bot_iff {I : Ideal (MvPolynomial κ K)} {d : ℕ} :
    idealHomogPiece I d = ⊥ ↔ ∀ F ∈ I, F.IsHomogeneous d → F = 0 := by
  rw [Submodule.eq_bot_iff]
  refine ⟨fun h F hF hd ↦ congrArg Subtype.val (h ⟨F, hd⟩ hF),
    fun h x hx ↦ Subtype.ext (h x.val hx x.property)⟩

private lemma idealHomogPiece_span_eq {S : Set (MvPolynomial κ K)} {d₀ : ℕ}
    (hI : (Ideal.span S).IsHomogeneous (homogeneousSubmodule κ K))
    (hzero : ∀ b < d₀, idealHomogPiece (Ideal.span S) b = ⊥) :
    idealHomogPiece (Ideal.span S) d₀ =
      Submodule.span K ((fun p ↦ (⟨homogeneousComponent d₀ p,
        (mem_homogeneousSubmodule d₀ _).mpr (homogeneousComponent_isHomogeneous d₀ p)⟩ :
          homogeneousSubmodule κ K d₀)) '' S) := by
  let proj : MvPolynomial κ K → homogeneousSubmodule κ K d₀ :=
    fun p ↦ ⟨homogeneousComponent d₀ p,
      (mem_homogeneousSubmodule d₀ _).mpr (homogeneousComponent_isHomogeneous d₀ p)⟩
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro ⟨F, hFd₀⟩ hFI
    rw [mem_idealHomogPiece_iff] at hFI
    have hvanish : ∀ p ∈ Ideal.span S, ∀ b < d₀, homogeneousComponent b p = 0 := fun p hp b hb ↦
      idealHomogPiece_eq_bot_iff.mp (hzero b hb) (homogeneousComponent b p)
        (homogeneousComponent_mem_of_mem hI hp b) (homogeneousComponent_isHomogeneous b p)
    have hmem : ∀ p ∈ Ideal.span S, proj p ∈ Submodule.span K (proj '' S) := by
      intro p hp
      induction hp using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
      | zero => convert Submodule.zero_mem (Submodule.span K (proj '' S)); ext1; simp [proj]
      | add x y _ _ ihx ihy => convert Submodule.add_mem _ ihx ihy using 1; ext1; simp [proj]
      | smul q x hx ihx =>
        have hmul_comp : homogeneousComponent d₀ (q • x) =
            constantCoeff q • homogeneousComponent d₀ x := by
          rw [smul_eq_mul, homogeneousComponent_mul, Finset.sum_eq_single (0, d₀)]
          · simp [homogeneousComponent_zero, constantCoeff_eq, Algebra.smul_def, algebraMap_eq]
          · rintro ⟨a, b⟩ hab hne
            rw [Finset.mem_antidiagonal] at hab
            have hb : b < d₀ := by
              have : a ≠ 0 ∨ b ≠ d₀ := by
                by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
              omega
            rw [hvanish x hx b hb, mul_zero]
          · intro h; exact (h (Finset.mem_antidiagonal.mpr (zero_add d₀))).elim
        convert Submodule.smul_mem _ (constantCoeff q) ihx using 1
        ext1; exact hmul_comp
    have hF := hmem F hFI
    have heq : (⟨F, hFd₀⟩ : homogeneousSubmodule κ K d₀) = proj F := by
      ext1; exact (homogeneousComponent_eq_self hFd₀).symm
    rwa [heq]
  · rintro _ ⟨p, hpS, rfl⟩
    exact mem_idealHomogPiece_iff.mpr
      (homogeneousComponent_mem_of_mem hI (Ideal.subset_span hpS) d₀)

/-- If `I ⊆ K[X_i : i ∈ κ]` is a finitely generated homogeneous ideal whose homogeneous pieces
vanish in all degrees `b < d₀`, then `[I]_{d₀}` is finite-dimensional over `K`. -/
theorem moduleFinite_idealHomogPiece_of_forall_lt_eq_bot {I : Ideal (MvPolynomial κ K)} {d₀ : ℕ}
    (hfg : I.FG) (hI : I.IsHomogeneous (homogeneousSubmodule κ K))
    (hzero : ∀ b < d₀, idealHomogPiece I b = ⊥) :
    Module.Finite K (idealHomogPiece I d₀) := by
  obtain ⟨s, _, hs_span⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank hfg
  have hs_ideal : Ideal.span (s : Set (MvPolynomial κ K)) = I := hs_span
  rw [← hs_ideal] at hI hzero ⊢
  rw [Module.Finite.iff_fg, idealHomogPiece_span_eq hI hzero]
  exact Submodule.fg_span (s.finite_toSet.image _)

/-- If `I ⊆ K[X_i : i ∈ κ]` is a finitely generated homogeneous ideal with `[I]_b = 0` for all
`b < d₀`, then `dim_K [I]_{d₀} ≤ Submodule.spanFinrank I`. -/
theorem finrank_idealHomogPiece_le_spanFinrank {I : Ideal (MvPolynomial κ K)} {d₀ : ℕ}
    (hfg : I.FG) (hI : I.IsHomogeneous (homogeneousSubmodule κ K))
    (hzero : ∀ b < d₀, idealHomogPiece I b = ⊥) :
    Module.finrank K (idealHomogPiece I d₀) ≤ Submodule.spanFinrank I := by
  obtain ⟨s, hs_card, hs_span⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank hfg
  have hs_ideal : Ideal.span (s : Set (MvPolynomial κ K)) = I := hs_span
  rw [← hs_card, ← hs_ideal]
  rw [← hs_ideal] at hI hzero
  rw [idealHomogPiece_span_eq hI hzero, Set.image_eq_range, ← Fintype.card_coe]
  exact finrank_range_le_card _

/-- An ideal generated by a family of degree-`d₀` homogeneous polynomials is homogeneous. -/
theorem isHomogeneous_span_range_of_isHomogeneous {T : Type*} {d₀ : ℕ}
    {g : T → MvPolynomial κ K} (hg : ∀ t, (g t).IsHomogeneous d₀) :
    (Ideal.span (Set.range g)).IsHomogeneous (homogeneousSubmodule κ K) :=
  Ideal.homogeneous_span _ _ (by rintro _ ⟨t, rfl⟩; exact ⟨d₀, hg t⟩)

/-- If `g : T → MvPolynomial κ K` consists of degree-`d₀` homogeneous polynomials, then every
homogeneous piece of `Ideal.span (Set.range g)` in degree `b < d₀` vanishes. -/
theorem idealHomogPiece_span_range_eq_bot_of_lt {T : Type*} {d₀ b : ℕ}
    {g : T → MvPolynomial κ K} (hg : ∀ t, (g t).IsHomogeneous d₀) (hb : b < d₀) :
    idealHomogPiece (Ideal.span (Set.range g)) b = ⊥ := by
  rw [idealHomogPiece_eq_bot_iff]
  suffices ∀ F ∈ Ideal.span (Set.range g), ∀ c < d₀, homogeneousComponent c F = 0 from
    fun F hF hFb ↦ by rw [← homogeneousComponent_eq_self hFb]; exact this F hF b hb
  intro F hF
  induction hF using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨t, rfl⟩
    intro c hc
    rw [homogeneousComponent_of_mem (hg t)]
    simp [hc.ne]
  | zero => intro c _; simp
  | add x y _ _ ihx ihy => intro c hc; simp [ihx c hc, ihy c hc]
  | smul q x _ ihx =>
    intro c hc
    rw [smul_eq_mul, homogeneousComponent_mul]
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    rw [Finset.mem_antidiagonal] at hij
    rw [ihx ij.2 (by omega), mul_zero]

/-- If `g : T → MvPolynomial κ K` consists of degree-`d₀` homogeneous polynomials, then the
degree-`d₀` piece of `Ideal.span (Set.range g)` equals the `K`-linear span of `g`. -/
theorem idealHomogPiece_span_range_eq_span {T : Type*} {d₀ : ℕ}
    {g : T → MvPolynomial κ K} (hg : ∀ t, (g t).IsHomogeneous d₀) :
    idealHomogPiece (Ideal.span (Set.range g)) d₀ =
      Submodule.span K (Set.range fun t ↦ (⟨g t, hg t⟩ : homogeneousSubmodule κ K d₀)) := by
  rw [idealHomogPiece_span_eq (isHomogeneous_span_range_of_isHomogeneous hg)
    (fun _ hb ↦ idealHomogPiece_span_range_eq_bot_of_lt hg hb)]
  congr 1; ext x
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
  exact exists_congr fun t ↦ by simp [Subtype.ext_iff, homogeneousComponent_eq_self (hg t)]

/-- For a finite family `g : T → MvPolynomial κ K` of degree-`d₀` homogeneous polynomials, the
minimal generator number of `Ideal.span (Set.range g)` equals the `K`-dimension of its degree-`d₀`
piece. -/
theorem spanFinrank_span_range_eq_finrank_idealHomogPiece {T : Type*} [Finite T] {d₀ : ℕ}
    {g : T → MvPolynomial κ K} (hg : ∀ t, (g t).IsHomogeneous d₀) :
    Submodule.spanFinrank (Ideal.span (Set.range g)) =
      Module.finrank K (idealHomogPiece (Ideal.span (Set.range g)) d₀) := by
  classical
  have hfg : (Ideal.span (Set.range g)).FG := Submodule.fg_span (Set.finite_range g)
  have hI := isHomogeneous_span_range_of_isHomogeneous hg
  have hzero : ∀ b < d₀, idealHomogPiece (Ideal.span (Set.range g)) b = ⊥ :=
    fun _ hb ↦ idealHomogPiece_span_range_eq_bot_of_lt hg hb
  have : Module.Finite K (idealHomogPiece (Ideal.span (Set.range g)) d₀) :=
    moduleFinite_idealHomogPiece_of_forall_lt_eq_bot hfg hI hzero
  have : Module.Free K (idealHomogPiece (Ideal.span (Set.range g)) d₀) :=
    Module.Free.of_divisionRing K ↥(idealHomogPiece (Ideal.span (Set.range g)) d₀)
  refine le_antisymm ?_ (finrank_idealHomogPiece_le_spanFinrank hfg hI hzero)
  let r := Module.finrank K (idealHomogPiece (Ideal.span (Set.range g)) d₀)
  let b := Module.finBasis K (idealHomogPiece (Ideal.span (Set.range g)) d₀)
  let e : Fin r → MvPolynomial κ K := fun j ↦ (b j).val.val
  let L : idealHomogPiece (Ideal.span (Set.range g)) d₀ →ₗ[K] MvPolynomial κ K :=
    (homogeneousSubmodule κ K d₀).subtype.comp
      (idealHomogPiece (Ideal.span (Set.range g)) d₀).subtype
  have hspan_eq : Ideal.span (Set.range g) = Ideal.span (Set.range e) := by
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ ⟨t, rfl⟩
      let x : idealHomogPiece (Ideal.span (Set.range g)) d₀ :=
        ⟨⟨g t, hg t⟩, Ideal.subset_span ⟨t, rfl⟩⟩
      have hc := congrArg L (b.sum_repr x).symm
      rw [map_sum] at hc
      have hval : g t = ∑ j : Fin r, C (b.repr x j) * e j := by
        simpa [L, e, Algebra.smul_def, algebraMap_eq] using hc
      rw [hval]
      exact Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
    · rintro _ ⟨j, rfl⟩
      exact (b j).property
  conv_lhs => rw [hspan_eq]
  refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range e)).trans ?_
  calc (Set.range e).ncard = (e '' Set.univ).ncard := by rw [Set.image_univ]
    _ ≤ (Set.univ : Set (Fin r)).ncard := Set.ncard_image_le Set.finite_univ
    _ = r := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Finiteness and generator-count identity for an ideal generated by a finite family of
degree-`d₀` homogeneous polynomials. -/
theorem fg_and_spanFinrank_span_range_of_isHomogeneous {T : Type*} [Finite T] {d₀ : ℕ}
    {g : T → MvPolynomial κ K} (hg : ∀ t, (g t).IsHomogeneous d₀) :
    (Ideal.span (Set.range g)).FG ∧
      Submodule.spanFinrank (Ideal.span (Set.range g)) =
        Module.finrank K (idealHomogPiece (Ideal.span (Set.range g)) d₀) :=
  ⟨Submodule.fg_span (Set.finite_range g), spanFinrank_span_range_eq_finrank_idealHomogPiece hg⟩

/-- For a `K`-linearly independent finite family `g : T → MvPolynomial κ K` of degree-`d₀`
homogeneous polynomials, `dim_K [Ideal.span (Set.range g)]_{d₀} = Fintype.card T`. -/
theorem finrank_idealHomogPiece_span_range_of_linearIndependent {T : Type*} [Fintype T] {d₀ : ℕ}
    {g : T → MvPolynomial κ K} (hg : ∀ t, (g t).IsHomogeneous d₀) (hli : LinearIndependent K g) :
    Module.finrank K (idealHomogPiece (Ideal.span (Set.range g)) d₀) = Fintype.card T := by
  let g' : T → homogeneousSubmodule κ K d₀ := fun t ↦ ⟨g t, hg t⟩
  have hli' : LinearIndependent K g' :=
    LinearIndependent.of_comp (homogeneousSubmodule κ K d₀).subtype hli
  rw [idealHomogPiece_span_range_eq_span hg, finrank_span_eq_card hli']

/-- For a `K`-linearly independent finite family `g : T → MvPolynomial κ K` of degree-`d₀`
homogeneous polynomials, `Submodule.spanFinrank (Ideal.span (Set.range g)) = Fintype.card T`. -/
theorem spanFinrank_span_range_of_isHomogeneous_of_linearIndependent {T : Type*} [Fintype T]
    {d₀ : ℕ} {g : T → MvPolynomial κ K} (hg : ∀ t, (g t).IsHomogeneous d₀)
    (hli : LinearIndependent K g) :
    Submodule.spanFinrank (Ideal.span (Set.range g)) = Fintype.card T := by
  rw [spanFinrank_span_range_eq_finrank_idealHomogPiece hg,
    finrank_idealHomogPiece_span_range_of_linearIndependent hg hli]

end IdealHomogPiece

/-! ### 3. Krull height of homogeneous point-evaluation and finite point-set ideals -/

section HeightHomogEvalIdeal

variable {K : Type*} [Field K] {n : ℕ}

private noncomputable def pointShiftAlgEquiv (v : Fin (n + 1) → K) (i₀ : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) K ≃ₐ[K] MvPolynomial (Fin (n + 1)) K :=
  AlgEquiv.ofAlgHom
    (aeval fun j ↦ if j = i₀ then X i₀ else X j + C (v j / v i₀) * X i₀)
    (aeval fun j ↦ if j = i₀ then X i₀ else X j - C (v j / v i₀) * X i₀)
    (algHom_ext fun j ↦ by
      by_cases hj : j = i₀
      · subst hj; simp
      · simp [hj])
    (algHom_ext fun j ↦ by
      by_cases hj : j = i₀
      · subst hj; simp
      · simp [hj])

private lemma homogeneousComponent_pointShiftAlgEquiv (v : Fin (n + 1) → K) (i₀ : Fin (n + 1))
    (d : ℕ) (F : MvPolynomial (Fin (n + 1)) K) :
    homogeneousComponent d (pointShiftAlgEquiv v i₀ F) =
      pointShiftAlgEquiv v i₀ (homogeneousComponent d F) := by
  have hpres : ∀ m (p : MvPolynomial (Fin (n + 1)) K), p.IsHomogeneous m →
      (pointShiftAlgEquiv v i₀ p).IsHomogeneous m := fun m p hp ↦ by
    have ha := hp.eval₂ (C : K →+* MvPolynomial (Fin (n + 1)) K)
      (fun j ↦ if j = i₀ then X i₀ else X j + C (v j / v i₀) * X i₀)
      (fun r ↦ isHomogeneous_C _ r) fun j : Fin (n + 1) ↦ by
      split_ifs
      · exact isHomogeneous_X K i₀
      · exact (isHomogeneous_X K j).add ((isHomogeneous_X K i₀).C_mul _)
    rw [one_mul, ← algebraMap_eq, ← aeval_def] at ha
    exact ha
  conv_lhs => rw [← sum_homogeneousComponent F]
  rw [map_sum, map_sum, Finset.sum_eq_single d]
  · exact homogeneousComponent_eq_self (hpres d _ (homogeneousComponent_isHomogeneous d F))
  · intro m _ hmd
    rw [homogeneousComponent_of_mem (hpres m _ (homogeneousComponent_isHomogeneous m F))]
    simp [hmd.symm]
  · intro hd
    have h0 : homogeneousComponent d F = 0 :=
      homogeneousComponent_eq_zero d F
        (Nat.lt_of_succ_le (not_lt.mp (Finset.mem_range.not.mp hd)))
    simp [h0]

private lemma eval_single_pointShiftAlgEquiv {v : Fin (n + 1) → K} {i₀ : Fin (n + 1)}
    (hv : v i₀ ≠ 0) (F : MvPolynomial (Fin (n + 1)) K) :
    eval (Pi.single i₀ (v i₀)) (pointShiftAlgEquiv v i₀ F) = eval v F := by
  have hcomp : (aeval (Pi.single i₀ (v i₀))).comp (pointShiftAlgEquiv v i₀).toAlgHom = aeval v := by
    apply algHom_ext; intro j
    by_cases hj : j = i₀
    · subst hj; simp [pointShiftAlgEquiv]
    · simp [pointShiftAlgEquiv, hj, div_mul_cancel₀ _ hv]
  simpa using AlgHom.congr_fun hcomp F

private lemma exists_ne_coeff_ne_zero_of_mem_homogEvalIdeal_single {m : ℕ} {i₀ : Fin m}
    {F : MvPolynomial (Fin m) K} {s : Fin m →₀ ℕ} (hs : s ∈ F.support)
    (hF : F ∈ homogEvalIdeal (Pi.single i₀ (1 : K))) :
    ∃ j ≠ i₀, s j ≠ 0 := by
  by_contra hall; push Not at hall
  have hs_eq : s = Finsupp.single i₀ (s i₀) := by
    ext j
    by_cases hj : j = i₀
    · subst hj; simp
    · simp [hall j hj, Finsupp.single_eq_of_ne hj]
  have hval := (homogeneousComponent_isHomogeneous (s i₀) F).coeff_single_eq_eval i₀
  rw [(mem_homogEvalIdeal_iff _).mp hF (s i₀), coeff_homogeneousComponent, ← hs_eq] at hval
  have hdeg : s.degree = s i₀ := by conv_lhs => rw [hs_eq]; exact Finsupp.degree_single i₀ (s i₀)
  simp only [hdeg, ↓reduceIte] at hval
  exact (mem_support_iff.mp hs) hval

private lemma homogEvalIdeal_single_one_eq_span (i₀ : Fin (n + 1)) :
    (homogEvalIdeal (Pi.single i₀ (1 : K))).toIdeal =
      Ideal.span {p : MvPolynomial (Fin (n + 1)) K | ∃ j ≠ i₀, p = X j} := by
  refine le_antisymm (fun F hF ↦ ?_) (Ideal.span_le.mpr ?_)
  · rw [F.as_sum]
    refine Ideal.sum_mem _ fun s hs ↦ ?_
    obtain ⟨j, hj_ne, hjs⟩ := exists_ne_coeff_ne_zero_of_mem_homogEvalIdeal_single hs hF
    have hsplit : (s - Finsupp.single j 1) + Finsupp.single j 1 = s := by
      ext k; simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      have : 1 ≤ s j := Nat.pos_of_ne_zero hjs
      split_ifs with hk <;> subst_vars <;> omega
    have hmon : monomial s (F.coeff s) = monomial (s - Finsupp.single j 1) (F.coeff s) * X j := by
      rw [X, monomial_mul_monomial, mul_one, hsplit]
    rw [hmon]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, hj_ne, rfl⟩)
  · rintro _ ⟨j, hj_ne, rfl⟩
    exact (mem_homogEvalIdeal_iff_of_isHomogeneous _ (isHomogeneous_X K j)).mpr
      (by simp [Pi.single_eq_of_ne hj_ne])

private lemma comap_pointShiftAlgEquiv_homogEvalIdeal {v : Fin (n + 1) → K} {i₀ : Fin (n + 1)}
    (hv : v i₀ ≠ 0) :
    ((homogEvalIdeal (Pi.single i₀ (1 : K))).toIdeal).comap (pointShiftAlgEquiv v i₀).toRingEquiv =
      (homogEvalIdeal v).toIdeal := by
  have hsmul : homogEvalIdeal (Pi.single i₀ (1 : K)) = homogEvalIdeal (Pi.single i₀ (v i₀)) := by
    have hp : Pi.single i₀ (v i₀) = v i₀ • Pi.single i₀ (1 : K) := by
      ext j; by_cases hj : j = i₀ <;> [subst hj; skip] <;> simp [*]
    rw [hp, homogEvalIdeal_smul _ hv]
  ext F
  simp only [Ideal.mem_comap, HomogeneousIdeal.mem_iff]
  rw [hsmul, mem_homogEvalIdeal_iff, mem_homogEvalIdeal_iff]
  exact forall_congr' fun d ↦ by
    change eval (Pi.single i₀ (v i₀)) (homogeneousComponent d (pointShiftAlgEquiv v i₀ F)) = 0 ↔ _
    rw [homogeneousComponent_pointShiftAlgEquiv, eval_single_pointShiftAlgEquiv hv]

/-- Explicit `n`-generator linear-form presentation of `homogEvalIdeal v` at any coordinate `i₀`
with `v i₀ ≠ 0`:
`(homogEvalIdeal v).toIdeal = Ideal.span {X j - C (v j / v i₀) * X i₀ | j ≠ i₀}`. -/
theorem homogEvalIdeal_eq_span_sub {v : Fin (n + 1) → K} {i₀ : Fin (n + 1)} (hv : v i₀ ≠ 0) :
    (homogEvalIdeal v).toIdeal =
      Ideal.span {X j - C (v j / v i₀) * X i₀ | j ≠ i₀} := by
  rw [← comap_pointShiftAlgEquiv_homogEvalIdeal hv,
    ← Ideal.map_symm (pointShiftAlgEquiv v i₀).toRingEquiv,
    homogEvalIdeal_single_one_eq_span, Ideal.map_span]
  congr 1; ext p
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨j, hj_ne, rfl⟩, rfl⟩
    refine ⟨j, hj_ne, ?_⟩
    change X j - C (v j / v i₀) * X i₀ = (pointShiftAlgEquiv v i₀).symm (X j)
    simp [pointShiftAlgEquiv, hj_ne]
  · rintro ⟨j, hj_ne, rfl⟩
    refine ⟨X j, ⟨j, hj_ne, rfl⟩, ?_⟩
    change (pointShiftAlgEquiv v i₀).symm (X j) = X j - C (v j / v i₀) * X i₀
    simp [pointShiftAlgEquiv, hj_ne]

/-- For any vector `v : Fin (n + 1) → K` and index `i₀ : Fin (n + 1)`, the `n` homogeneous linear
forms `X j - C (v j / v i₀) * X i₀` (`j ≠ i₀`) are `K`-linearly independent. -/
theorem linearIndependent_homogEvalIdeal_gen (v : Fin (n + 1) → K) (i₀ : Fin (n + 1)) :
    LinearIndependent K
      (fun j : {j : Fin (n + 1) // j ≠ i₀} ↦ X j.val - C (v j.val / v i₀) * X i₀) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have hcoeff := congrArg (fun p : MvPolynomial (Fin (n +
      1)) K ↦ p.coeff (Finsupp.single k.val 1)) hc
  simp only [coeff_sum] at hcoeff
  rw [show (0 : MvPolynomial (Fin (n + 1)) K).coeff (Finsupp.single k.val 1) = 0 from rfl,
    Finset.sum_eq_single k] at hcoeff
  · simpa [k.property] using hcoeff
  · intro j _ hjk
    have hkj : k.val ≠ j.val := Subtype.coe_ne_coe.mpr hjk.symm
    simp [hkj, k.property]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

private lemma height_span_X_lt_last :
    (Ideal.span {p : MvPolynomial (Fin (n + 1)) K | ∃ j ≠ Fin.last n, p = X j}).height = n := by
  classical
  let q : ℕ → Ideal (MvPolynomial (Fin (n + 1)) K) :=
    fun r ↦ Ideal.span {p : MvPolynomial (Fin (n + 1)) K | ∃ j : Fin (n + 1), j.val < r ∧ p = X j}
  have hqn : q n = Ideal.span {p : MvPolynomial (Fin (n + 1)) K | ∃ j ≠ Fin.last n, p = X j} := by
    dsimp only [q]; congr 1; ext p
    change (∃ j : Fin (n + 1), j.val < n ∧ p = X j) ↔ ∃ j ≠ Fin.last n, p = X j
    exact exists_congr fun j ↦ ⟨fun ⟨hj, hp⟩ ↦ ⟨Fin.ne_of_lt hj, hp⟩,
      fun ⟨hj, hp⟩ ↦ ⟨lt_of_le_of_ne (Fin.le_last j) (Fin.val_ne_of_ne hj), hp⟩⟩
  rw [← hqn]
  let π : ℕ → MvPolynomial (Fin (n + 1)) K →ₐ[K] MvPolynomial (Fin (n + 1)) K :=
    fun r ↦ aeval fun j ↦ if j.val < r then 0 else X j
  have hker : ∀ r, q r = RingHom.ker (π r).toRingHom := fun r ↦ by
    refine le_antisymm (Ideal.span_le.mpr ?_) (fun F hF ↦ ?_)
    · rintro _ ⟨j, hj, rfl⟩
      change π r (X j) = 0; simp [π, hj]
    · have hsub : ∀ G : MvPolynomial (Fin (n + 1)) K, G - π r G ∈ q r := fun G ↦ by
        induction G using _root_.MvPolynomial.induction_on with
        | C c => simp [π]
        | add p₁ p₂ h₁ h₂ => rw [map_add, add_sub_add_comm]; exact add_mem h₁ h₂
        | mul_X p j hp =>
          rw [map_mul]
          by_cases hj : j.val < r
          · have hπj : π r (X j) = 0 := by simp [π, hj]
            rw [hπj, mul_zero, sub_zero]
            exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, hj, rfl⟩)
          · have hπj : π r (X j) = X j := by simp [π, hj]
            rw [hπj, ← sub_mul]; exact Ideal.mul_mem_right _ _ hp
      have h0 : π r F = 0 := hF
      simpa [h0] using hsub F
  have hprime : ∀ r, (q r).IsPrime := fun r ↦ by rw [hker r]; exact RingHom.ker_isPrime _
  have hchain : ∀ r ≤ n, (r : ℕ∞) ≤ (q r).height := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      have hlt : q r < q (r + 1) := by
        refine lt_of_le_of_ne (Ideal.span_mono fun p ⟨j, hj, hp⟩ ↦ ⟨j, by omega, hp⟩) fun heq ↦ ?_
        let jr : Fin (n + 1) := ⟨r, by omega⟩
        have hmem : (X jr : MvPolynomial (Fin (n + 1)) K) ∈ q (r + 1) :=
          Ideal.subset_span ⟨jr, lt_add_one r, rfl⟩
        rw [← heq, hker r, RingHom.mem_ker] at hmem
        change π r (X jr) = 0 at hmem
        simp [π, jr] at hmem
      have := hprime r
      have := hprime (r + 1)
      have hstep := Ideal.height_add_one_le_of_lt_of_isPrime hlt
      have hih : (r : ℕ∞) ≤ (q r).height := ih (by omega)
      calc ((r + 1 : ℕ) : ℕ∞) = (r : ℕ∞) + 1 := by push_cast; rfl
        _ ≤ (q r).height + 1 := by gcongr
        _ ≤ (q (r + 1)).height := hstep
  refine le_antisymm ?_ (hchain n le_rfl)
  let s : Finset (MvPolynomial (Fin (n + 1)) K) := (Finset.univ.erase (Fin.last n)).image X
  have hs_eq : Ideal.span (s : Set (MvPolynomial (Fin (n + 1)) K)) = q n := by
    rw [hqn]; congr 1; ext p; simp [s, eq_comm]
  have hs_ne : Ideal.span (s : Set (MvPolynomial (Fin (n + 1)) K)) ≠ ⊤ := by
    rw [hs_eq]; exact (hprime n).ne_top
  have hle := Ideal.height_span_le_card_of_span_ne_top hs_ne
  rw [hs_eq] at hle
  refine hle.trans (Nat.cast_le.mpr ?_)
  calc s.card ≤ (Finset.univ.erase (Fin.last n)).card := Finset.card_image_le
    _ = n := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega

/-- For every nonzero vector `v : Fin (n + 1) → K`, `(homogEvalIdeal v).toIdeal` has Krull height
`n` in `MvPolynomial (Fin (n + 1)) K`. -/
theorem height_homogEvalIdeal {v : Fin (n + 1) → K} (hv : v ≠ 0) :
    ((homogEvalIdeal v).toIdeal).height = n := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  rw [← comap_pointShiftAlgEquiv_homogEvalIdeal hi₀,
    _root_.RingEquiv.height_comap (pointShiftAlgEquiv v i₀).toRingEquiv,
    homogEvalIdeal_single_one_eq_span]
  let σ : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap i₀ (Fin.last n)
  let e := (renameEquiv K σ).toRingEquiv
  rw [← e.height_map, Ideal.map_span]
  have himg : (⇑(e : MvPolynomial (Fin (n + 1)) K →+* MvPolynomial (Fin (n + 1)) K)) ''
      {p : MvPolynomial (Fin (n + 1)) K | ∃ j ≠ i₀, p = X j} =
      {p : MvPolynomial (Fin (n + 1)) K | ∃ j ≠ Fin.last n, p = X j} := by
    ext p; simp only [Set.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      exact ⟨σ j, by simpa [σ, Equiv.swap_apply_eq_iff] using hj, by simp [e, renameEquiv_apply]⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨X (σ.symm j), ⟨σ.symm j, by simpa [σ, Equiv.symm_swap, Equiv.swap_apply_eq_iff]
        using hj, rfl⟩, by simp [e, renameEquiv_apply]⟩
  rw [himg, height_span_X_lt_last]

/-- For every nonzero vector `v : Fin (n + 1) → K`,
`Submodule.spanFinrank (homogEvalIdeal v).toIdeal = n`. -/
theorem spanFinrank_homogEvalIdeal {v : Fin (n + 1) → K} (hv : v ≠ 0) :
    Submodule.spanFinrank (homogEvalIdeal v).toIdeal = n := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  let g : {j : Fin (n + 1) // j ≠ i₀} → MvPolynomial (Fin (n + 1)) K :=
    fun j ↦ X j.val - C (v j.val / v i₀) * X i₀
  have hset : {X j - C (v j / v i₀) * X i₀ | j ≠ i₀} = Set.range g := by ext p; simp [g]
  have hg : ∀ j : {j : Fin (n + 1) // j ≠ i₀}, (g j).IsHomogeneous 1 := fun j ↦
    (isHomogeneous_X K j.val).sub ((isHomogeneous_X K i₀).C_mul _)
  rw [homogEvalIdeal_eq_span_sub hi₀, hset,
    spanFinrank_span_range_of_isHomogeneous_of_linearIndependent hg
      (linearIndependent_homogEvalIdeal_gen v i₀),
    Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  omega

/-- The intersection of any nonempty family of homogeneous point-evaluation ideals is proper. -/
theorem iInf_homogEvalIdeal_ne_top {σ : Type*} {ι : Type*} [Nonempty ι] (v : ι → σ → K) :
    (⨅ k : ι, (homogEvalIdeal (v k)).toIdeal) ≠ ⊤ := by
  obtain ⟨k₀⟩ := ‹Nonempty ι›
  exact fun htop ↦ (isPrime_homogEvalIdeal (v k₀)).ne_top
    (top_unique (htop ▸ iInf_le (fun k ↦ (homogEvalIdeal (v k)).toIdeal) k₀))

/-- Any intersection of homogeneous point-evaluation ideals is a radical ideal. -/
theorem isRadical_iInf_homogEvalIdeal {σ : Type*} {ι : Type*} (v : ι → σ → K) :
    (⨅ k : ι, (homogEvalIdeal (v k)).toIdeal).IsRadical := by
  intro x ⟨m, hm⟩
  rw [Ideal.mem_iInf] at hm ⊢
  exact fun k ↦ (isPrime_homogEvalIdeal (v k)).isRadical ⟨m, hm k⟩

/-- Any intersection of homogeneous point-evaluation ideals is homogeneous. -/
theorem isHomogeneous_iInf_homogEvalIdeal {σ : Type*} {ι : Type*} (v : ι → σ → K) :
    (⨅ k : ι, (homogEvalIdeal (v k)).toIdeal).IsHomogeneous (homogeneousSubmodule σ K) :=
  Ideal.IsHomogeneous.iInf fun k ↦ (homogEvalIdeal (v k)).isHomogeneous

private lemma exists_le_of_finset_prod_le_prime {R : Type*} [CommRing R] {p : Ideal R}
    (hp : p.IsPrime) {α : Type*} (s : Finset α) (I : α → Ideal R)
    (h : ∏ k ∈ s, I k ≤ p) : ∃ k ∈ s, I k ≤ p := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty, Ideal.one_eq_top, top_le_iff] at h
    exact (hp.ne_top h).elim
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.mul_le.mp h with ha_le | hs_le
    · exact ⟨a, Finset.mem_insert_self a s, ha_le⟩
    · obtain ⟨k, hks, hkp⟩ := ih hs_le
      exact ⟨k, Finset.mem_insert_of_mem hks, hkp⟩

/-- For every finite nonempty family of nonzero vectors `v : ι → Fin (n + 1) → K`, the
intersection `⨅ k, (homogEvalIdeal (v k)).toIdeal` has Krull height `n`. -/
theorem height_iInf_homogEvalIdeal {ι : Type*} [Finite ι] [Nonempty ι]
    {v : ι → Fin (n + 1) → K} (hv : ∀ k, v k ≠ 0) :
    (⨅ k : ι, (homogEvalIdeal (v k)).toIdeal).height = n := by
  cases nonempty_fintype ι
  obtain ⟨k₀⟩ := ‹Nonempty ι›
  refine le_antisymm ?_ ?_
  · calc (⨅ k : ι, (homogEvalIdeal (v k)).toIdeal).height
        ≤ ((homogEvalIdeal (v k₀)).toIdeal).height :=
          Ideal.height_mono (iInf_le (fun k ↦ (homogEvalIdeal (v k)).toIdeal) k₀)
      _ = n := height_homogEvalIdeal (hv k₀)
  · rw [Ideal.height_eq_inf_minimalPrimes]
    refine le_iInf₂ fun p hp ↦ ?_
    have hprod : ∏ k ∈ Finset.univ, (homogEvalIdeal (v k)).toIdeal ≤ p :=
      Ideal.prod_le_inf.trans ((Finset.inf_univ_eq_iInf _).trans_le hp.le)
    obtain ⟨k, _, hkp⟩ := exists_le_of_finset_prod_le_prime hp.isPrime Finset.univ _ hprod
    calc (n : ℕ∞) = ((homogEvalIdeal (v k)).toIdeal).height := (height_homogEvalIdeal (hv k)).symm
      _ ≤ p.height := Ideal.height_mono hkp

/-- A finitely generated proper ideal `I ⊆ K[X_0, ..., X_n]` of Krull height `n` is an almost
complete intersection if and only if `Submodule.spanFinrank I = n + 1`. -/
theorem isAlmostCompleteIntersection_iff_spanFinrank_eq_of_height_eq
    {I : Ideal (MvPolynomial (Fin (n + 1)) K)} (hfg : I.FG) (hne : I ≠ ⊤)
    (hht : I.height = n) :
    IsAlmostCompleteIntersection I ↔ Submodule.spanFinrank I = n + 1 := by
  rw [isAlmostCompleteIntersection_iff, hht]
  exact ⟨fun ⟨_, _, h⟩ ↦ by exact_mod_cast h, fun h ↦ ⟨hfg, hne, by exact_mod_cast h⟩⟩

/-- If `I ⊆ K[X_0, ..., X_n]` is finitely generated and its radical equals the intersection of
`homogEvalIdeal (v k)` for a finite nonempty family of nonzero vectors `v k`, then `I` is an
almost complete intersection if and only if `Submodule.spanFinrank I = n + 1`. -/
theorem isAlmostCompleteIntersection_iff_spanFinrank_eq_of_radical_eq_iInf
    {ι : Type*} [Finite ι] [Nonempty ι] {v : ι → Fin (n + 1) → K} (hv : ∀ k, v k ≠ 0)
    {I : Ideal (MvPolynomial (Fin (n + 1)) K)} (hfg : I.FG)
    (hrad : I.radical = ⨅ k : ι, (homogEvalIdeal (v k)).toIdeal) :
    IsAlmostCompleteIntersection I ↔ Submodule.spanFinrank I = n + 1 := by
  have hne : I ≠ ⊤ := by
    rintro rfl; rw [Ideal.radical_top] at hrad; exact iInf_homogEvalIdeal_ne_top v hrad.symm
  have hht_rad : I.height = I.radical.height := by
    refine le_antisymm (Ideal.height_mono Ideal.le_radical) ?_
    rw [I.height_eq_inf_minimalPrimes]
    exact le_iInf₂ fun p hp ↦ Ideal.height_mono (hp.isPrime.isRadical.radical_le_iff.mpr hp.le)
  have hht : I.height = n := by rw [hht_rad, hrad, height_iInf_homogEvalIdeal hv]
  exact isAlmostCompleteIntersection_iff_spanFinrank_eq_of_height_eq hfg hne hht

end HeightHomogEvalIdeal

/-! ### 4. Concrete witnesses in `ℚ[X_0, X_1, X_2]` -/

section ConcreteWitnesses

/-- The coordinate-point monomial ideal `(X_0 X_1, X_0 X_2, X_1 X_2)` in `ℚ[X_0, X_1, X_2]`. -/
noncomputable def coordPointIdealRat : Ideal (MvPolynomial (Fin 3) ℚ) :=
  Ideal.span {X 0 * X 1, X 0 * X 2, X 1 * X 2}

/-- Definitional equation for `PaperLib.MvPolynomial.coordPointIdealRat`. -/
theorem coordPointIdealRat_def :
    coordPointIdealRat =
      Ideal.span ({X 0 * X 1, X 0 * X 2, X 1 * X 2} : Set (MvPolynomial (Fin 3) ℚ)) := by rfl

/-- `coordPointIdealRat` equals the intersection of `homogEvalIdeal` at `(1, 0, 0)`, `(0, 1, 0)`,
and `(0, 0, 1)` in `ℚ[X_0, X_1, X_2]`. -/
theorem coordPointIdealRat_eq_inf_homogEvalIdeal :
    coordPointIdealRat =
      (homogEvalIdeal ![(1 : ℚ), 0, 0]).toIdeal ⊓
        (homogEvalIdeal ![(0 : ℚ), 1, 0]).toIdeal ⊓
        (homogEvalIdeal ![(0 : ℚ), 0, 1]).toIdeal := by
  refine le_antisymm ?_ (fun F hF ↦ ?_)
  · rw [coordPointIdealRat_def, Ideal.span_le]
    intro p hp
    have hmem_pt : ∀ v : Fin 3 → ℚ, v 0 * v 1 = 0 → v 0 * v 2 = 0 → v 1 * v 2 = 0 →
        p ∈ (homogEvalIdeal v).toIdeal := fun v h01 h02 h12 ↦ by
      rcases hp with rfl | rfl | rfl
      · exact (mem_homogEvalIdeal_iff_of_isHomogeneous v
          ((isHomogeneous_X ℚ 0).mul (isHomogeneous_X ℚ 1))).mpr (by simp [h01])
      · exact (mem_homogEvalIdeal_iff_of_isHomogeneous v
          ((isHomogeneous_X ℚ 0).mul (isHomogeneous_X ℚ 2))).mpr (by simp [h02])
      · exact (mem_homogEvalIdeal_iff_of_isHomogeneous v
          ((isHomogeneous_X ℚ 1).mul (isHomogeneous_X ℚ 2))).mpr (by simp [h12])
    exact ⟨⟨hmem_pt _ (by simp) (by simp) (by simp),
      hmem_pt _ (by simp) (by simp) (by simp)⟩,
      hmem_pt _ (by simp) (by simp) (by simp)⟩
  · rcases hF with ⟨⟨hF0, hF1⟩, hF2⟩
    have hv0 : (![(1 : ℚ), 0, 0] : Fin 3 → ℚ) = Pi.single 0 1 := by ext j; fin_cases j <;> simp
    have hv1 : (![(0 : ℚ), 1, 0] : Fin 3 → ℚ) = Pi.single 1 1 := by ext j; fin_cases j <;> simp
    have hv2 : (![(0 : ℚ), 0, 1] : Fin 3 → ℚ) = Pi.single 2 1 := by ext j; fin_cases j <;> simp
    rw [hv0] at hF0; rw [hv1] at hF1; rw [hv2] at hF2
    rw [F.as_sum, coordPointIdealRat_def]
    refine Ideal.sum_mem _ fun s hs ↦ ?_
    obtain ⟨j0, hj0_ne, hj0⟩ := exists_ne_coeff_ne_zero_of_mem_homogEvalIdeal_single hs hF0
    obtain ⟨j1, hj1_ne, hj1⟩ := exists_ne_coeff_ne_zero_of_mem_homogEvalIdeal_single hs hF1
    obtain ⟨j2, hj2_ne, hj2⟩ := exists_ne_coeff_ne_zero_of_mem_homogEvalIdeal_single hs hF2
    have h0 : s 1 ≠ 0 ∨ s 2 ≠ 0 := by fin_cases j0 <;> simp_all
    have h1 : s 0 ≠ 0 ∨ s 2 ≠ 0 := by fin_cases j1 <;> simp_all
    have h2 : s 0 ≠ 0 ∨ s 1 ≠ 0 := by fin_cases j2 <;> simp_all
    have hfactor : ∀ (a b : Fin 3), a ≠ b → 1 ≤ s a → 1 ≤ s b →
        monomial s (F.coeff s) =
          monomial (s - (Finsupp.single a 1 + Finsupp.single b 1)) (F.coeff s) * (X a * X b) := by
      intro a b hab ha hb
      have hs_eq : (s - (Finsupp.single a 1 + Finsupp.single b 1)) +
          (Finsupp.single a 1 + Finsupp.single b 1) = s := by
        ext k; simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs <;> subst_vars <;> omega
      rw [X, X, monomial_mul_monomial, monomial_mul_monomial, mul_one, mul_one, hs_eq]
    have hcases : (1 ≤ s 0 ∧ 1 ≤ s 1) ∨ (1 ≤ s 0 ∧ 1 ≤ s 2) ∨ (1 ≤ s 1 ∧ 1 ≤ s 2) := by omega
    rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [hfactor 0 1 (by decide) ha hb]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · rw [hfactor 0 2 (by decide) ha hb]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · rw [hfactor 1 2 (by decide) ha hb]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))

/-- The coordinate-point ideal `coordPointIdealRat` in `ℚ[X_0, X_1, X_2]` has Krull height `2`. -/
theorem height_coordPointIdealRat : coordPointIdealRat.height = 2 := by
  let v : Fin 3 → Fin 3 → ℚ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
  have heq : coordPointIdealRat = ⨅ k : Fin 3, (homogEvalIdeal (v k)).toIdeal := by
    rw [coordPointIdealRat_eq_inf_homogEvalIdeal]
    refine le_antisymm (le_iInf fun k ↦ ?_)
      (le_inf (le_inf (iInf_le _ 0) (iInf_le _ 1)) (iInf_le _ 2))
    fin_cases k
    · exact inf_le_of_left_le inf_le_left
    · exact inf_le_of_left_le inf_le_right
    · exact inf_le_right
  have hv : ∀ k : Fin 3, v k ≠ 0 := by
    intro k; fin_cases k <;> intro h0
    · exact one_ne_zero (congrFun h0 0)
    · exact one_ne_zero (congrFun h0 1)
    · exact one_ne_zero (congrFun h0 2)
  rw [heq]; exact height_iInf_homogEvalIdeal hv

/-- The minimal generator number `Submodule.spanFinrank coordPointIdealRat` equals `3`. -/
theorem spanFinrank_coordPointIdealRat : Submodule.spanFinrank coordPointIdealRat = 3 := by
  let g : Fin 3 → MvPolynomial (Fin 3) ℚ := ![X 0 * X 1, X 0 * X 2, X 1 * X 2]
  have hrange : Set.range g = {X 0 * X 1, X 0 * X 2, X 1 * X 2} := by
    ext p; refine ⟨?_, ?_⟩
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [g]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hg : ∀ t : Fin 3, (g t).IsHomogeneous 2 := by
    intro t; fin_cases t
    · exact (isHomogeneous_X ℚ 0).mul (isHomogeneous_X ℚ 1)
    · exact (isHomogeneous_X ℚ 0).mul (isHomogeneous_X ℚ 2)
    · exact (isHomogeneous_X ℚ 1).mul (isHomogeneous_X ℚ 2)
  have hli : LinearIndependent ℚ g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k; fin_cases k
    · simpa [g, Fin.sum_univ_three] using congrArg (eval ![(1 : ℚ), 1, 0]) hc
    · simpa [g, Fin.sum_univ_three] using congrArg (eval ![(1 : ℚ), 0, 1]) hc
    · simpa [g, Fin.sum_univ_three] using congrArg (eval ![(0 : ℚ), 1, 1]) hc
  rw [coordPointIdealRat_def, ← hrange]
  simpa using spanFinrank_span_range_of_isHomogeneous_of_linearIndependent hg hli

/-- Over `ℚ`, `coordPointIdealRat = (X_0 X_1, X_0 X_2, X_1 X_2)` is an almost complete
intersection. -/
theorem isAlmostCompleteIntersection_coordPointIdealRat :
    IsAlmostCompleteIntersection coordPointIdealRat := by
  refine ⟨IsNoetherian.noetherian _, fun htop ↦ ?_, ?_⟩
  · have h := height_coordPointIdealRat; simp [htop] at h
  · rw [spanFinrank_coordPointIdealRat, height_coordPointIdealRat]; rfl

/-- In `ℚ[X_0, X_1, X_2]`, `(X_1, X_2)` equals `(homogEvalIdeal ![1, 0, 0]).toIdeal`. -/
theorem span_X1_X2_rat_eq_homogEvalIdeal :
    Ideal.span ({X 1, X 2} : Set (MvPolynomial (Fin 3) ℚ)) =
      (homogEvalIdeal ![(1 : ℚ), 0, 0]).toIdeal := by
  have hv0 : (![(1 : ℚ), 0, 0] : Fin 3 → ℚ) 0 ≠ 0 := by simp
  rw [homogEvalIdeal_eq_span_sub hv0]
  congr 1; ext p
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro (rfl | rfl)
    · exact ⟨1, by decide, by simp⟩
    · exact ⟨2, by decide, by simp⟩
  · rintro ⟨j, hj, rfl⟩
    fin_cases j
    · exact (hj rfl).elim
    · left; simp
    · right; simp

/-- In `ℚ[X_0, X_1, X_2]`, the point ideal `(X_1, X_2)` has Krull height `2`. -/
theorem height_span_X1_X2_rat :
    (Ideal.span ({X 1, X 2} : Set (MvPolynomial (Fin 3) ℚ))).height = 2 := by
  rw [span_X1_X2_rat_eq_homogEvalIdeal]
  exact height_homogEvalIdeal (fun h0 ↦ one_ne_zero (congrFun h0 0))

/-- In `ℚ[X_0, X_1, X_2]`, the point ideal `(X_1, X_2)` has minimal generator number `2`. -/
theorem spanFinrank_span_X1_X2_rat :
    Submodule.spanFinrank (Ideal.span ({X 1, X 2} : Set (MvPolynomial (Fin 3) ℚ))) = 2 := by
  rw [span_X1_X2_rat_eq_homogEvalIdeal]
  exact spanFinrank_homogEvalIdeal (fun h0 ↦ one_ne_zero (congrFun h0 0))

/-- In `ℚ[X_0, X_1, X_2]`, `(X_1, X_2)` is not an almost complete intersection. -/
theorem not_isAlmostCompleteIntersection_span_X1_X2_rat :
    ¬ IsAlmostCompleteIntersection (Ideal.span ({X 1, X 2} : Set (MvPolynomial (Fin 3) ℚ))) := by
  rw [isAlmostCompleteIntersection_iff, spanFinrank_span_X1_X2_rat, height_span_X1_X2_rat]
  rintro ⟨_, _, h⟩; norm_cast at h

end ConcreteWitnesses

/-! ### 5. Nonvanishing away from `0` over infinite fields and degree-`d` rank-nullity -/

section InfiniteNonvanishingAndRankNullity

/-- Over an infinite field `K` on a nonempty variable set `κ`, every nonzero polynomial
`F : MvPolynomial κ K` fails to vanish at some nonzero coordinate vector `v : κ → K`. -/
theorem exists_ne_zero_eval_ne_zero {K : Type*} [Field K] [Infinite K]
    {κ : Type*} [Nonempty κ] {F : MvPolynomial κ K} (hF : F ≠ 0) :
    ∃ v : κ → K, v ≠ 0 ∧ eval v F ≠ 0 := by
  classical
  have hex : ∃ v : κ → K, eval v F ≠ 0 := by
    by_contra hall; push Not at hall
    exact hF (_root_.MvPolynomial.funext fun v ↦ by simp [hall v])
  obtain ⟨v, hv⟩ := hex
  by_cases hv0 : v ≠ 0
  · exact ⟨v, hv0, hv⟩
  · push Not at hv0; subst hv0
    obtain ⟨i₀⟩ := ‹Nonempty κ›
    let φ : MvPolynomial κ K →ₐ[K] Polynomial K :=
      aeval fun i ↦ if i = i₀ then Polynomial.X else 0
    have heval : ∀ t : K, Polynomial.eval t (φ F) = eval (Pi.single i₀ t) F := fun t ↦ by
      have hcomp : (Polynomial.aeval t).comp φ = aeval (Pi.single i₀ t) := by
        apply algHom_ext; intro i
        by_cases hi : i = i₀
        · subst hi; simp [φ]
        · simp [φ, hi]
      simpa using AlgHom.congr_fun hcomp F
    have hφ0 : Polynomial.eval 0 (φ F) ≠ 0 := by rw [heval 0]; simpa using hv
    have hφ_ne : φ F ≠ 0 := fun h0 ↦ hφ0 (by simp [h0])
    have hex_t : ∃ t : K, t ≠ 0 ∧ Polynomial.eval t (φ F) ≠ 0 := by
      by_contra hall; push Not at hall
      have hXP : Polynomial.X * φ F = 0 := by
        refine Polynomial.eq_zero_of_infinite_isRoot (Polynomial.X * φ F)
          (Set.infinite_univ.mono fun t _ ↦ ?_)
        change (Polynomial.X * φ F).IsRoot t
        rw [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_X]
        by_cases ht : t = 0 <;> simp [ht, hall]
      exact mul_ne_zero Polynomial.X_ne_zero hφ_ne hXP
    obtain ⟨t, ht0, htP⟩ := hex_t
    refine ⟨Pi.single i₀ t, fun h0 ↦ ht0 (by simpa using congrFun h0 i₀), ?_⟩
    rwa [← heval t]

/-- `hilbertFun K n I d` equals the `K`-dimension of
`homogeneousSubmodule (Fin (n + 1)) K d ⧸ idealHomogPiece I d`. -/
theorem hilbertFun_eq_finrank_quotient_idealHomogPiece {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin (n + 1)) K)) (d : ℕ) :
    hilbertFun K n I d =
      Module.finrank K (homogeneousSubmodule (Fin (n + 1)) K d ⧸ idealHomogPiece I d) := by rfl

/-- **Exact degree-`d` rank-nullity on `K[X_0, ..., X_n]_d`**: for every ideal
`I ⊆ K[X_0, ..., X_n]` and degree `d`,
`hilbertFun K n I d + Module.finrank K (idealHomogPiece I d) = (n + d).choose n`. -/
theorem hilbertFun_add_finrank_idealHomogPiece {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin (n + 1)) K)) (d : ℕ) :
    hilbertFun K n I d + Module.finrank K (idealHomogPiece I d) = (n + d).choose n := by
  rw [hilbertFun_eq_finrank_quotient_idealHomogPiece,
    Submodule.finrank_quotient_add_finrank (idealHomogPiece I d),
    TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin, Nat.multichoose_eq]
  have hsub : n + 1 + d - 1 = n + d := by omega
  rw [hsub, Nat.choose_symm_add]

end InfiniteNonvanishingAndRankNullity

end PaperLib.MvPolynomial

/-! ### 6. Projective vanishing ideals, rational Zariski topology, and independent conditions -/

namespace PaperLib.Projectivization

open _root_.Projectivization
open PaperLib

section VanishingAndZariski

variable {K : Type*} [Field K] {κ : Type*}

/-- Representative-independence of `MvPolynomial.homogEvalIdeal` on `mk K v hv`. -/
@[simp]
theorem homogEvalIdeal_mk_rep (v : κ → K) (hv : v ≠ 0) :
    _root_.MvPolynomial.homogEvalIdeal (mk K v hv).rep = _root_.MvPolynomial.homogEvalIdeal v := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep K v hv
  rw [← ha, Units.smul_def, _root_.MvPolynomial.homogEvalIdeal_smul v a.ne_zero]

/-- The homogeneous vanishing ideal `I(Z) ⊆ K[X_i : i ∈ κ]` of a subset `Z ⊆ ℙ K (κ → K)`. -/
noncomputable def vanishingIdeal (Z : Set (ℙ K (κ → K))) : Ideal (MvPolynomial κ K) :=
  ⨅ p : Z, (_root_.MvPolynomial.homogEvalIdeal p.val.rep).toIdeal

/-- Definitional equation for `PaperLib.Projectivization.vanishingIdeal`. -/
theorem vanishingIdeal_def (Z : Set (ℙ K (κ → K))) :
    vanishingIdeal Z = ⨅ p : Z, (_root_.MvPolynomial.homogEvalIdeal p.val.rep).toIdeal := by rfl

/-- `vanishingIdeal Z` is homogeneous for every subset `Z`. -/
theorem isHomogeneous_vanishingIdeal (Z : Set (ℙ K (κ → K))) :
    (vanishingIdeal Z).IsHomogeneous (_root_.MvPolynomial.homogeneousSubmodule κ K) :=
  MvPolynomial.isHomogeneous_iInf_homogEvalIdeal _

/-- `vanishingIdeal Z` is radical for every subset `Z`. -/
theorem isRadical_vanishingIdeal (Z : Set (ℙ K (κ → K))) :
    (vanishingIdeal Z).IsRadical :=
  MvPolynomial.isRadical_iInf_homogEvalIdeal _

@[grind =]
theorem mem_vanishingIdeal_iff {Z : Set (ℙ K (κ → K))} {F : MvPolynomial κ K} :
    F ∈ vanishingIdeal Z ↔
      ∀ p ∈ Z, ∀ d,
        _root_.MvPolynomial.eval p.rep (_root_.MvPolynomial.homogeneousComponent d F) = 0 := by
  simp only [vanishingIdeal_def, _root_.Ideal.mem_iInf, Subtype.forall, HomogeneousIdeal.mem_iff,
    _root_.MvPolynomial.mem_homogEvalIdeal_iff]

/-- A homogeneous polynomial `F` lies in `vanishingIdeal Z` iff `F` vanishes at `p.rep` on `Z`. -/
theorem mem_vanishingIdeal_iff_of_isHomogeneous {Z : Set (ℙ K (κ → K))}
    {F : MvPolynomial κ K} {d : ℕ} (hF : F.IsHomogeneous d) :
    F ∈ vanishingIdeal Z ↔ ∀ p ∈ Z, _root_.MvPolynomial.eval p.rep F = 0 := by
  simp only [vanishingIdeal_def, _root_.Ideal.mem_iInf, Subtype.forall, HomogeneousIdeal.mem_iff,
    _root_.MvPolynomial.mem_homogEvalIdeal_iff_of_isHomogeneous _ hF]

/-- Representative-independent characterization of `F ∈ vanishingIdeal Z` for homogeneous `F`. -/
theorem mem_vanishingIdeal_iff_forall_mk_of_isHomogeneous {Z : Set (ℙ K (κ → K))}
    {F : MvPolynomial κ K} {d : ℕ} (hF : F.IsHomogeneous d) :
    F ∈ vanishingIdeal Z ↔
      ∀ (v : κ → K) (hv : v ≠ 0), mk K v hv ∈ Z → _root_.MvPolynomial.eval v F = 0 := by
  rw [mem_vanishingIdeal_iff_of_isHomogeneous hF]
  refine ⟨fun h v hv hvZ ↦ ?_, fun h p hp ↦ h p.rep p.rep_ne_zero (by simpa using hp)⟩
  have hrep := h (mk K v hv) hvZ
  rwa [← _root_.MvPolynomial.mem_homogEvalIdeal_iff_of_isHomogeneous _ hF, homogEvalIdeal_mk_rep,
    _root_.MvPolynomial.mem_homogEvalIdeal_iff_of_isHomogeneous _ hF] at hrep

/-- A subset `C ⊆ ℙ K (κ → K)` is **Zariski-closed** if `C = idealZeroLocus J` for a homogeneous
ideal `J`. -/
def IsZariskiClosed (C : Set (ℙ K (κ → K))) : Prop :=
  ∃ J : Ideal (MvPolynomial κ K),
    J.IsHomogeneous (_root_.MvPolynomial.homogeneousSubmodule κ K) ∧ C = idealZeroLocus J

/-- Definitional equation for `PaperLib.Projectivization.IsZariskiClosed`. -/
theorem isZariskiClosed_def (C : Set (ℙ K (κ → K))) :
    IsZariskiClosed C =
      (∃ J : Ideal (MvPolynomial κ K),
        J.IsHomogeneous (_root_.MvPolynomial.homogeneousSubmodule κ K) ∧ C = idealZeroLocus J) :=
  by rfl

theorem isZariskiClosed_iff {C : Set (ℙ K (κ → K))} :
    IsZariskiClosed C ↔
      ∃ J : Ideal (MvPolynomial κ K),
        J.IsHomogeneous (_root_.MvPolynomial.homogeneousSubmodule κ K) ∧ C = idealZeroLocus J :=
  by rfl

/-- A subset `U ⊆ ℙ K (κ → K)` is **Zariski-open** if `Uᶜ` is Zariski-closed. -/
def IsZariskiOpen (U : Set (ℙ K (κ → K))) : Prop :=
  IsZariskiClosed Uᶜ

/-- Definitional equation for `PaperLib.Projectivization.IsZariskiOpen`. -/
theorem isZariskiOpen_def (U : Set (ℙ K (κ → K))) :
    IsZariskiOpen U = IsZariskiClosed Uᶜ := by rfl

/-- Characterization of Zariski-open subsets as complements `(idealZeroLocus J)ᶜ` of homogeneous
ideals `J`. -/
theorem isZariskiOpen_iff_exists_idealZeroLocus_compl {U : Set (ℙ K (κ → K))} :
    IsZariskiOpen U ↔
      ∃ J : Ideal (MvPolynomial κ K),
        J.IsHomogeneous (MvPolynomial.homogeneousSubmodule κ K) ∧ U = (idealZeroLocus J)ᶜ := by
  rw [isZariskiOpen_def, isZariskiClosed_iff]
  exact exists_congr fun J ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ by rw [← compl_compl U, h], fun h ↦ by rw [h, compl_compl]⟩

/-- **Projective Galois connection**: for homogeneous `J`,
`J ≤ vanishingIdeal Z ↔ Z ⊆ idealZeroLocus J`. -/
theorem le_vanishingIdeal_iff {J : Ideal (MvPolynomial κ K)}
    (hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule κ K))
    {Z : Set (ℙ K (κ → K))} :
    J ≤ vanishingIdeal Z ↔ Z ⊆ idealZeroLocus J := by
  refine ⟨fun hJZ p hp ↦ ?_, fun hZV F hF ↦ ?_⟩
  · rw [mem_idealZeroLocus_iff_eval_rep hJ]
    intro F hF
    rw [← MvPolynomial.sum_homogeneousComponent F, map_sum]
    exact Finset.sum_eq_zero fun d _ ↦ (mem_vanishingIdeal_iff.mp (hJZ hF)) p hp d
  · rw [mem_vanishingIdeal_iff]
    exact fun p hp d ↦ (mem_idealZeroLocus_iff_eval_rep hJ p).mp (hZV hp) _
      (MvPolynomial.homogeneousComponent_mem_of_mem hJ hF d)

@[simp]
theorem vanishingIdeal_empty : vanishingIdeal (∅ : Set (ℙ K (κ → K))) = ⊤ := by
  simp [vanishingIdeal_def]

/-- Inclusion of projective point sets reverses `vanishingIdeal`. -/
theorem vanishingIdeal_anti {Z₁ Z₂ : Set (ℙ K (κ → K))} (h : Z₁ ⊆ Z₂) :
    vanishingIdeal Z₂ ≤ vanishingIdeal Z₁ := by
  intro F hF; rw [mem_vanishingIdeal_iff] at hF ⊢; exact fun p hp ↦ hF p (h hp)

/-- `vanishingIdeal (Z₁ ∪ Z₂) = vanishingIdeal Z₁ ⊓ vanishingIdeal Z₂`. -/
theorem vanishingIdeal_union (Z₁ Z₂ : Set (ℙ K (κ → K))) :
    vanishingIdeal (Z₁ ∪ Z₂) = vanishingIdeal Z₁ ⊓ vanishingIdeal Z₂ := by
  ext F; simp only [mem_vanishingIdeal_iff, Set.mem_union, Ideal.mem_inf]
  exact ⟨fun h ↦ ⟨fun p hp ↦ h p (Or.inl hp), fun p hp ↦ h p (Or.inr hp)⟩,
    fun ⟨h₁, h₂⟩ p hp ↦ hp.elim (h₁ p) (h₂ p)⟩

@[simp]
theorem vanishingIdeal_singleton (P : ℙ K (κ → K)) :
    vanishingIdeal ({P} : Set (ℙ K (κ → K))) =
      (MvPolynomial.homogEvalIdeal P.rep).toIdeal := by ext F; simp [mem_vanishingIdeal_iff]

/-- The vanishing ideal of `{mk K v hv}` equals `(MvPolynomial.homogEvalIdeal v).toIdeal`. -/
theorem vanishingIdeal_singleton_mk (v : κ → K) (hv : v ≠ 0) :
    vanishingIdeal ({mk K v hv} : Set (ℙ K (κ → K))) =
      (MvPolynomial.homogEvalIdeal v).toIdeal := by
  rw [vanishingIdeal_singleton, homogEvalIdeal_mk_rep]

/-- Every subset `Z ⊆ ℙ K (κ → K)` satisfies `Z ⊆ idealZeroLocus (vanishingIdeal Z)`. -/
theorem subset_idealZeroLocus_vanishingIdeal (Z : Set (ℙ K (κ → K))) :
    Z ⊆ idealZeroLocus (vanishingIdeal Z) :=
  (le_vanishingIdeal_iff (isHomogeneous_vanishingIdeal Z)).mp le_rfl

/-- For every homogeneous ideal `J`,
`idealZeroLocus (vanishingIdeal (idealZeroLocus J)) = idealZeroLocus J`. -/
theorem idealZeroLocus_vanishingIdeal_idealZeroLocus {J : Ideal (MvPolynomial κ K)}
    (hJ : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule κ K)) :
    idealZeroLocus (vanishingIdeal (idealZeroLocus J)) = idealZeroLocus J :=
  Set.Subset.antisymm
    (idealZeroLocus_anti ((le_vanishingIdeal_iff hJ).mpr Set.Subset.rfl))
    (subset_idealZeroLocus_vanishingIdeal _)

@[simp]
theorem isZariskiClosed_empty : IsZariskiClosed (∅ : Set (ℙ K (κ → K))) :=
  ⟨⊤, Ideal.IsHomogeneous.top _, idealZeroLocus_top.symm⟩

@[simp]
theorem isZariskiClosed_univ : IsZariskiClosed (Set.univ : Set (ℙ K (κ → K))) :=
  ⟨⊥, Ideal.IsHomogeneous.bot _, idealZeroLocus_bot.symm⟩

@[simp]
theorem isZariskiOpen_empty : IsZariskiOpen (∅ : Set (ℙ K (κ → K))) := by
  rw [isZariskiOpen_def, Set.compl_empty]; exact isZariskiClosed_univ

@[simp]
theorem isZariskiOpen_univ : IsZariskiOpen (Set.univ : Set (ℙ K (κ → K))) := by
  rw [isZariskiOpen_def, Set.compl_univ]; exact isZariskiClosed_empty

private def submoduleEvalZeroIdeal (p : ℙ K (κ → K)) : Ideal (MvPolynomial κ K) where
  carrier := {F | ∀ v ∈ p.submodule, MvPolynomial.eval v F = 0}
  add_mem' ha hb v hv := by simp [ha v hv, hb v hv]
  zero_mem' _ _ := by simp
  smul_mem' _ _ hF v hv := by simp [smul_eq_mul, hF v hv]

/-- `idealZeroLocus (⨆ i, J i) = ⋂ i, idealZeroLocus (J i)`. -/
theorem idealZeroLocus_iSup {ι : Sort*} (J : ι → Ideal (MvPolynomial κ K)) :
    idealZeroLocus (⨆ i, J i) = ⋂ i, idealZeroLocus (J i) := by
  ext p; simp only [mem_idealZeroLocus_iff, Set.mem_iInter]
  exact (@iSup_le_iff (Ideal (MvPolynomial κ K)) _ _ J (submoduleEvalZeroIdeal p)).trans
    (forall_congr' fun _ ↦ Iff.rfl)

/-- `idealZeroLocus (J₁ ⊔ J₂) = idealZeroLocus J₁ ∩ idealZeroLocus J₂`. -/
theorem idealZeroLocus_sup (J₁ J₂ : Ideal (MvPolynomial κ K)) :
    idealZeroLocus (J₁ ⊔ J₂) = idealZeroLocus J₁ ∩ idealZeroLocus J₂ := by
  ext p; simp only [mem_idealZeroLocus_iff, Set.mem_inter_iff]
  exact @sup_le_iff (Ideal (MvPolynomial κ K)) _ J₁ J₂ (submoduleEvalZeroIdeal p)

/-- For homogeneous ideals `J₁, J₂`,
`idealZeroLocus (J₁ * J₂) = idealZeroLocus J₁ ∪ idealZeroLocus J₂`. -/
theorem idealZeroLocus_mul {J₁ J₂ : Ideal (MvPolynomial κ K)}
    (hJ₁ : J₁.IsHomogeneous (MvPolynomial.homogeneousSubmodule κ K))
    (hJ₂ : J₂.IsHomogeneous (MvPolynomial.homogeneousSubmodule κ K)) :
    idealZeroLocus (J₁ * J₂) = idealZeroLocus J₁ ∪ idealZeroLocus J₂ := by
  refine Set.Subset.antisymm (fun p hp ↦ ?_)
    (Set.union_subset (idealZeroLocus_anti Ideal.mul_le_left)
      (idealZeroLocus_anti Ideal.mul_le_right))
  by_contra hnot
  rw [Set.mem_union, not_or, mem_idealZeroLocus_iff_eval_rep hJ₁,
    mem_idealZeroLocus_iff_eval_rep hJ₂] at hnot
  rcases hnot with ⟨h₁, h₂⟩; push Not at h₁ h₂
  obtain ⟨F₁, hF₁, hv₁⟩ := h₁; obtain ⟨F₂, hF₂, hv₂⟩ := h₂
  have hmul := (mem_idealZeroLocus_iff_eval_rep (hJ₁.mul hJ₂) p).mp hp
    (F₁ * F₂) (Ideal.mul_mem_mul hF₁ hF₂)
  rw [map_mul] at hmul
  exact mul_ne_zero hv₁ hv₂ hmul

/-- For homogeneous ideals `J₁, J₂`,
`idealZeroLocus (J₁ ⊓ J₂) = idealZeroLocus J₁ ∪ idealZeroLocus J₂`. -/
theorem idealZeroLocus_inf {J₁ J₂ : Ideal (MvPolynomial κ K)}
    (hJ₁ : J₁.IsHomogeneous (MvPolynomial.homogeneousSubmodule κ K))
    (hJ₂ : J₂.IsHomogeneous (MvPolynomial.homogeneousSubmodule κ K)) :
    idealZeroLocus (J₁ ⊓ J₂) = idealZeroLocus J₁ ∪ idealZeroLocus J₂ :=
  Set.Subset.antisymm
    ((idealZeroLocus_anti Ideal.mul_le_inf).trans_eq (idealZeroLocus_mul hJ₁ hJ₂))
    (Set.union_subset (idealZeroLocus_anti inf_le_left) (idealZeroLocus_anti inf_le_right))

/-- Binary unions of Zariski-closed subsets are Zariski-closed. -/
theorem IsZariskiClosed.union {C₁ C₂ : Set (ℙ K (κ → K))}
    (h₁ : IsZariskiClosed C₁) (h₂ : IsZariskiClosed C₂) :
    IsZariskiClosed (C₁ ∪ C₂) := by
  rcases h₁ with ⟨J₁, hJ₁, rfl⟩; rcases h₂ with ⟨J₂, hJ₂, rfl⟩
  exact ⟨J₁ ⊓ J₂, hJ₁.inf hJ₂, (idealZeroLocus_inf hJ₁ hJ₂).symm⟩

/-- Arbitrary indexed intersections of Zariski-closed subsets are Zariski-closed. -/
theorem isZariskiClosed_iInter {ι : Sort*} {C : ι → Set (ℙ K (κ → K))}
    (hC : ∀ i, IsZariskiClosed (C i)) :
    IsZariskiClosed (⋂ i, C i) := by
  choose J hJ hCJ using hC
  exact ⟨⨆ i, J i, Ideal.IsHomogeneous.iSup hJ, by simp_rw [hCJ, ← idealZeroLocus_iSup]⟩

/-- Binary intersections of Zariski-open subsets are Zariski-open. -/
theorem IsZariskiOpen.inter {U₁ U₂ : Set (ℙ K (κ → K))}
    (h₁ : IsZariskiOpen U₁) (h₂ : IsZariskiOpen U₂) :
    IsZariskiOpen (U₁ ∩ U₂) := by
  rw [isZariskiOpen_def, Set.compl_inter]; exact IsZariskiClosed.union h₁ h₂

/-- Arbitrary indexed unions of Zariski-open subsets are Zariski-open. -/
theorem isZariskiOpen_iUnion {ι : Sort*} {U : ι → Set (ℙ K (κ → K))}
    (hU : ∀ i, IsZariskiOpen (U i)) :
    IsZariskiOpen (⋃ i, U i) := by
  rw [isZariskiOpen_def, Set.compl_iUnion]; exact isZariskiClosed_iInter hU

/-- Arbitrary set unions `⋃₀ S` of Zariski-open subsets are Zariski-open. -/
theorem isZariskiOpen_sUnion {S : Set (Set (ℙ K (κ → K)))}
    (hS : ∀ U ∈ S, IsZariskiOpen U) :
    IsZariskiOpen (⋃₀ S) := by
  rw [Set.sUnion_eq_iUnion]; exact isZariskiOpen_iUnion fun U ↦ hS U.val U.property

/-- For homogeneous `F`, `(idealZeroLocus (Ideal.span {F}))ᶜ` is Zariski-open. -/
theorem isZariskiOpen_compl_idealZeroLocus_span_singleton {F : MvPolynomial κ K} {d : ℕ}
    (hF : F.IsHomogeneous d) :
    IsZariskiOpen (idealZeroLocus (Ideal.span {F}))ᶜ := by
  rw [isZariskiOpen_def, compl_compl]
  exact ⟨Ideal.span {F}, Ideal.isHomogeneous_span_singleton _ ⟨d, hF⟩, rfl⟩

/-- Membership of `mk K v hv` in `(idealZeroLocus (Ideal.span {F}))ᶜ` for homogeneous `F`. -/
theorem mem_compl_idealZeroLocus_span_singleton_mk_iff {F : MvPolynomial κ K} {d : ℕ}
    (hF : F.IsHomogeneous d) {v : κ → K} (hv : v ≠ 0) :
    mk K v hv ∈ (idealZeroLocus (Ideal.span {F}))ᶜ ↔ MvPolynomial.eval v F ≠ 0 := by
  rw [Set.mem_compl_iff,
    mem_idealZeroLocus_mk_iff (Ideal.isHomogeneous_span_singleton _ ⟨d, hF⟩) hv]
  refine not_congr ⟨fun h ↦ h F (Ideal.mem_span_singleton_self F), fun hF0 G hG ↦ ?_⟩
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hG
  simp [hF0]

/-- Membership of `p` in `(idealZeroLocus (Ideal.span {F}))ᶜ` for homogeneous `F`. -/
theorem mem_compl_idealZeroLocus_span_singleton_iff {F : MvPolynomial κ K} {d : ℕ}
    (hF : F.IsHomogeneous d) (p : ℙ K (κ → K)) :
    p ∈ (idealZeroLocus (Ideal.span {F}))ᶜ ↔ MvPolynomial.eval p.rep F ≠ 0 := by
  conv_lhs => rw [← p.mk_rep]
  exact mem_compl_idealZeroLocus_span_singleton_mk_iff hF p.rep_ne_zero

private lemma exists_homogeneousComponent_ne_zero {G : MvPolynomial κ K} (hG0 : G ≠ 0) :
    ∃ d, MvPolynomial.homogeneousComponent d G ≠ 0 := by
  by_contra hall; push Not at hall
  exact hG0 (by rw [← MvPolynomial.sum_homogeneousComponent G]; simp [hall])

end VanishingAndZariski

/-! ### 7. Irreducibility over infinite fields and projective rank-nullity -/

section Irreducibility

variable {K : Type*} [Field K] [Infinite K] {κ : Type*} [Nonempty κ]

/-- Over an infinite field `K` with nonempty index set `κ`, `vanishingIdeal Set.univ = ⊥`. -/
@[simp]
theorem vanishingIdeal_univ : vanishingIdeal (Set.univ : Set (ℙ K (κ → K))) = ⊥ := by
  rw [eq_bot_iff]; intro G hG; rw [Submodule.mem_bot]
  by_contra hG0
  obtain ⟨d, hd⟩ := exists_homogeneousComponent_ne_zero hG0
  obtain ⟨v, hv, heval⟩ := MvPolynomial.exists_ne_zero_eval_ne_zero hd
  have hmem := MvPolynomial.homogeneousComponent_mem_of_mem
    (isHomogeneous_vanishingIdeal Set.univ) hG d
  exact heval ((mem_vanishingIdeal_iff_forall_mk_of_isHomogeneous
    (MvPolynomial.homogeneousComponent_isHomogeneous d G)).mp hmem v hv (Set.mem_univ _))

/-- Over an infinite field `K` with nonempty index set `κ`, `(idealZeroLocus (Ideal.span {F}))ᶜ`
is nonempty for every nonzero homogeneous polynomial `F`. -/
theorem nonempty_compl_idealZeroLocus_span_singleton {F : MvPolynomial κ K} {d : ℕ}
    (hF : F.IsHomogeneous d) (hne : F ≠ 0) :
    ((idealZeroLocus (Ideal.span {F}))ᶜ : Set (ℙ K (κ → K))).Nonempty := by
  obtain ⟨v, hv, heval⟩ := MvPolynomial.exists_ne_zero_eval_ne_zero hne
  exact ⟨mk K v hv, (mem_compl_idealZeroLocus_span_singleton_mk_iff hF hv).mpr heval⟩

/-- **Irreducibility of `ℙ K (κ → K)` in the rational Zariski topology over an infinite field**:
any two nonempty Zariski-open subsets `U₁, U₂ ⊆ ℙ K (κ → K)` have nonempty intersection. -/
theorem IsZariskiOpen.inter_nonempty {U₁ U₂ : Set (ℙ K (κ → K))}
    (hU₁ : IsZariskiOpen U₁) (hU₂ : IsZariskiOpen U₂)
    (hne₁ : U₁.Nonempty) (hne₂ : U₂.Nonempty) :
    (U₁ ∩ U₂).Nonempty := by
  obtain ⟨J₁, hJ₁, rfl⟩ := isZariskiOpen_iff_exists_idealZeroLocus_compl.mp hU₁
  obtain ⟨J₂, hJ₂, rfl⟩ := isZariskiOpen_iff_exists_idealZeroLocus_compl.mp hU₂
  have hex_hom : ∀ (J : Ideal (MvPolynomial κ K)),
      J.IsHomogeneous (MvPolynomial.homogeneousSubmodule κ K) →
      ((idealZeroLocus J)ᶜ : Set (ℙ K (κ → K))).Nonempty →
      ∃ (d : ℕ) (F : MvPolynomial κ K), F ∈ J ∧ F.IsHomogeneous d ∧ F ≠ 0 := by
    intro J hJ hne
    have hJ_ne : J ≠ ⊥ := fun hbot ↦ by
      rw [hbot, idealZeroLocus_bot, Set.compl_univ] at hne
      exact Set.not_nonempty_empty hne
    obtain ⟨G, hGJ, hG0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ_ne
    obtain ⟨d, hd⟩ := exists_homogeneousComponent_ne_zero hG0
    exact ⟨d, MvPolynomial.homogeneousComponent d G,
      MvPolynomial.homogeneousComponent_mem_of_mem hJ hGJ d,
      MvPolynomial.homogeneousComponent_isHomogeneous d G, hd⟩
  obtain ⟨d₁, F₁, hF₁J, hF₁_hom, hF₁_ne⟩ := hex_hom J₁ hJ₁ hne₁
  obtain ⟨d₂, F₂, hF₂J, hF₂_hom, hF₂_ne⟩ := hex_hom J₂ hJ₂ hne₂
  obtain ⟨p, hp⟩ := nonempty_compl_idealZeroLocus_span_singleton
    (hF₁_hom.mul hF₂_hom) (mul_ne_zero hF₁_ne hF₂_ne)
  refine ⟨p, ?_⟩
  rw [← Set.compl_union, ← idealZeroLocus_mul hJ₁ hJ₂, Set.mem_compl_iff]
  exact fun hp_mul ↦ hp (idealZeroLocus_anti
    ((Ideal.span_singleton_le_iff_mem (J₁ * J₂)).mpr (Ideal.mul_mem_mul hF₁J hF₂J)) hp_mul)

end Irreducibility

section IndependentConditions

variable {K : Type*} [Field K] {n : ℕ}

/-- For every finite nonempty `Z ⊆ ℙ K (Fin (n + 1) → K)`, `(vanishingIdeal Z).height = n`. -/
theorem height_vanishingIdeal {Z : Set (ℙ K (Fin (n + 1) → K))}
    (hfin : Z.Finite) (hne : Z.Nonempty) :
    (vanishingIdeal Z).height = n := by
  have : Finite Z := hfin.to_subtype
  have : Nonempty Z := hne.to_subtype
  exact MvPolynomial.height_iInf_homogEvalIdeal fun p : Z ↦ p.val.rep_ne_zero

/-- A subset `Z ⊆ ℙ K (Fin (n + 1) → K)` **imposes independent conditions** on forms of degree
`d` if `Z` is finite and `MvPolynomial.hilbertFun K n (vanishingIdeal Z) d = Z.ncard`. -/
def ImposesIndependentConditions (Z : Set (ℙ K (Fin (n + 1) → K))) (d : ℕ) : Prop :=
  Z.Finite ∧ _root_.MvPolynomial.hilbertFun K n (vanishingIdeal Z) d = Z.ncard

/-- Definitional equation for `PaperLib.Projectivization.ImposesIndependentConditions`. -/
theorem imposesIndependentConditions_def (Z : Set (ℙ K (Fin (n + 1) → K))) (d : ℕ) :
    ImposesIndependentConditions Z d =
      (Z.Finite ∧ _root_.MvPolynomial.hilbertFun K n (vanishingIdeal Z) d = Z.ncard) := by rfl

theorem imposesIndependentConditions_iff {Z : Set (ℙ K (Fin (n + 1) → K))} {d : ℕ} :
    ImposesIndependentConditions Z d ↔
      Z.Finite ∧ _root_.MvPolynomial.hilbertFun K n (vanishingIdeal Z) d = Z.ncard := by rfl

/-- If `Z` imposes independent conditions in degree `d`, then `Z` is finite. -/
theorem ImposesIndependentConditions.finite {Z : Set (ℙ K (Fin (n + 1) → K))} {d : ℕ}
    (h : ImposesIndependentConditions Z d) : Z.Finite := h.1

/-- If `Z` imposes independent conditions in degree `d`, then
`MvPolynomial.hilbertFun K n (vanishingIdeal Z) d = Z.ncard`. -/
theorem ImposesIndependentConditions.hilbertFun_eq {Z : Set (ℙ K (Fin (n + 1) → K))} {d : ℕ}
    (h : ImposesIndependentConditions Z d) :
    _root_.MvPolynomial.hilbertFun K n (vanishingIdeal Z) d = Z.ncard := h.2

/-- **Rank-nullity characterization of independent conditions**: `Z` imposes independent
conditions in degree `d` iff `Z` is finite and, in `ℤ`,
`Module.finrank K (idealHomogPiece (vanishingIdeal Z) d) = (n + d).choose n - Z.ncard`. -/
theorem imposesIndependentConditions_iff_finrank_idealHomogPiece
    (Z : Set (ℙ K (Fin (n + 1) → K))) (d : ℕ) :
    ImposesIndependentConditions Z d ↔
      Z.Finite ∧
        (Module.finrank K (MvPolynomial.idealHomogPiece (vanishingIdeal Z) d) : ℤ) =
          ((n + d).choose n : ℤ) - (Z.ncard : ℤ) := by
  rw [imposesIndependentConditions_iff]
  have hsum := MvPolynomial.hilbertFun_add_finrank_idealHomogPiece (vanishingIdeal Z) d
  exact and_congr_right fun _ ↦ by omega

private lemma exists_fin_rep_vanishingIdeal {Z : Set (ℙ K (Fin (n + 1) → K))} (hZ : Z.Finite) :
    ∃ v : Fin Z.ncard → Fin (n + 1) → K,
      (∀ i, v i ≠ 0) ∧
      (∀ i j, i ≠ j → ¬ ∃ c : K, v i = c • v j) ∧
      vanishingIdeal Z =
        ⨅ i : Fin Z.ncard, (_root_.MvPolynomial.homogEvalIdeal (v i)).toIdeal := by
  let : Fintype Z := hZ.fintype
  have hcard : Fintype.card Z = Z.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  let e : Fin Z.ncard ≃ Z := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i ↦ (e i).val.rep, fun i ↦ (e i).val.rep_ne_zero, fun i j hij ⟨c, hc⟩ ↦ ?_, ?_⟩
  · have hmk : mk K (e i).val.rep (e i).val.rep_ne_zero =
      mk K (e j).val.rep (e j).val.rep_ne_zero :=
      (mk_eq_mk_iff' K _ _ _ _).mpr ⟨c, hc.symm⟩
    rw [mk_rep, mk_rep] at hmk
    exact hij (e.injective (Subtype.ext hmk))
  · rw [vanishingIdeal_def]
    exact (e.iInf_congr fun _ ↦ rfl).symm

/-- For every finite subset `Z ⊆ ℙ K (Fin (n + 1) → K)` and degree `d`,
`MvPolynomial.hilbertFun K n (vanishingIdeal Z) d ≤ Z.ncard`. -/
theorem hilbertFun_vanishingIdeal_le_ncard {Z : Set (ℙ K (Fin (n + 1) → K))}
    (hZ : Z.Finite) (d : ℕ) :
    _root_.MvPolynomial.hilbertFun K n (vanishingIdeal Z) d ≤ Z.ncard := by
  obtain ⟨v, _, _, hvan⟩ := exists_fin_rep_vanishingIdeal hZ
  rw [hvan]; exact _root_.MvPolynomial.hilbertFun_iInf_homogEvalIdeal_le v d

/-- **Projective Lagrange interpolation on `ℙ K (Fin (n + 1) → K)`**: every finite subset `Z`
with `Z.ncard ≤ d + 1` imposes independent conditions on forms of degree `d`. -/
theorem imposesIndependentConditions_of_ncard_le_succ {Z : Set (ℙ K (Fin (n + 1) → K))}
    (hZ : Z.Finite) {d : ℕ} (hd : Z.ncard ≤ d + 1) :
    ImposesIndependentConditions Z d := by
  obtain ⟨v, hv, hsep, hvan⟩ := exists_fin_rep_vanishingIdeal hZ
  refine ⟨hZ, ?_⟩
  rw [hvan]; exact _root_.MvPolynomial.hilbertFun_iInf_homogEvalIdeal_eq_of_ge hv hsep hd

end IndependentConditions

end PaperLib.Projectivization
