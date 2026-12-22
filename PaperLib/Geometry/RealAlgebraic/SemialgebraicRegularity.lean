module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.Analysis.Complex.Euclidean.Space
public import TauCeti.Geometry.RealAlgebraic.Nash.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Function

import PaperLib.Geometry.RealAlgebraic.OneDim
import Mathlib.Algebra.Star.Module
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.FieldTheory.IsRealClosed.Real
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Nash.Implicit
import TauCeti.Geometry.RealAlgebraic.Nash.OfSemialgebraic
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Topology
import TauCeti.Topology.Algebra.MvPolynomial.Nonvanishing

/-!
# Semialgebraic Sections, PSD Matrix Square Roots, and Generic Analyticity

This module develops three reusable real-algebraic-geometry pillars on the canonical `TauCeti`
semialgebraic and Nash carriers:

1. **Semialgebraic selection (sections) over real closed fields with projection closure**:
   every semialgebraic relation $S \subseteq R^{\sigma \sqcup \tau}$ with $\tau$ finite admits a
   semialgebraic section $f \colon R^\sigma \to R^\tau$ defined on the first-coordinate projection
   $\pi_1(S)$ (`RealAlgebraic.exists_section_isSemialgebraicOn`). Consequently, every
   semialgebraic map (and in particular every $R$-linear map) on a semialgebraic domain with finite
   source coordinates admits a semialgebraic right inverse on its image
   (`RealAlgebraic.exists_rightInverse_isSemialgebraicOn`).
2. **Semialgebraicity of the positive semidefinite complex Hermitian matrix square root**:
   in real-and-imaginary matrix coordinates (`RealAlgebraic.complexMatToReal`), the cone of
   $d \times d$ complex positive semidefinite Hermitian matrices is semialgebraic
   (`RealAlgebraic.isSemialgebraic_posSemidef_complex`), and its unique positive semidefinite square
   root map $A \mapsto \sqrt{A}$ (`CFC.sqrt`) is semialgebraic on that cone
   (`RealAlgebraic.isSemialgebraicOn_psdSqrt_complex`), with coordinate-free versions in any real
   linear basis of self-adjoint matrices (`RealAlgebraic.isSemialgebraic_posSemidef_selfAdjoint`,
   `RealAlgebraic.isSemialgebraicOn_psdSqrt_selfAdjoint`).
3. **Generic real-analyticity and smoothness of semialgebraic functions on $\mathbb{R}^n$**:
   every scalar semialgebraic function on a domain containing a nonempty open set $U \subseteq
   \mathbb{R}^n$ restricts to a Nash, real-analytic, $C^\omega$ function on a nonempty open subset
   $V \subseteq U$ (`RealAlgebraic.exists_open_subset_analyticOnNhd_of_isSemialgebraicOn`),
   extending by finite induction to finite families
   (`RealAlgebraic.exists_open_nonempty_forall_analyticOnNhd`) and to finite-dimensional subspaces
   of semialgebraic functions
   (`RealAlgebraic.exists_open_subset_analyticOnNhd_of_submodule_finite`).

## Main declarations

- `RealAlgebraic.isSemialgebraicMap_linearMap`: every linear map between finite coordinate spaces is
  semialgebraic.
- `RealAlgebraic.exists_section_isSemialgebraicOn`,
  `RealAlgebraic.exists_rightInverse_isSemialgebraicOn`,
  `RealAlgebraic.exists_rightInverse_linearMap_isSemialgebraicOn`: semialgebraic
  sections and right inverses.
- `RealAlgebraic.complexMatToReal`, `RealAlgebraic.isSemialgebraic_posSemidef_complex`,
  `RealAlgebraic.isSemialgebraicOn_psdSqrt_complex`,
  `RealAlgebraic.isSemialgebraic_posSemidef_selfAdjoint`,
  `RealAlgebraic.isSemialgebraicOn_psdSqrt_selfAdjoint`: semialgebraicity of the PSD cone and
  square root.
- `RealAlgebraic.exists_open_subset_analyticOnNhd_of_isSemialgebraicOn`,
  `RealAlgebraic.exists_open_subset_analyticOnNhd`,
  `RealAlgebraic.exists_open_nonempty_forall_analyticOnNhd_of_isSemialgebraicOn`,
  `RealAlgebraic.exists_open_nonempty_forall_analyticOnNhd`,
  `RealAlgebraic.exists_open_subset_analyticOnNhd_of_span_finite`,
  `RealAlgebraic.exists_open_subset_analyticOnNhd_of_submodule_finite`: generic Nash and
  real-analytic regularity for single functions, finite families, and finite-dimensional subspaces.
- `RealAlgebraic.exists_semialgebraic_section_parabola_witness`,
  `RealAlgebraic.psdSqrt_complex_two_witness`,
  `RealAlgebraic.exists_open_subset_analyticOnNhd_abs_witness`: concrete nontrivial witnesses.

## References

* Markus Dannemüller, Tim Netzer, *Lifts of Operator Systems*, arXiv:2508.15348 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Function Matrix MvPolynomial Polynomial Set TauCeti Topology
open scoped ComplexOrder MatrixOrder

namespace RealAlgebraic

/-! ### Linear maps between finite coordinate spaces -/

section LinearMapSemialgebraic

/-- Every `R`-linear map between finite coordinate spaces is a polynomial map, hence
semialgebraic. -/
theorem isSemialgebraicMap_linearMap {R σ τ : Type*} [CommRing R] [LinearOrder R]
    [Finite σ] [Finite τ] (L : (τ → R) →ₗ[R] (σ → R)) :
    IsSemialgebraicMap L := by
  classical
  cases nonempty_fintype τ
  let p : σ → MvPolynomial τ R := fun i ↦
    ∑ j : τ, MvPolynomial.C (L (Pi.single j 1) i) * MvPolynomial.X j
  have hL : (fun x : τ → R ↦ fun i ↦ MvPolynomial.eval x (p i)) = L := by
    funext x i
    have hx : x = ∑ j : τ, x j • Pi.single j (1 : R) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx]
    simp [p, map_sum, map_smul, Finset.sum_apply, mul_comm]
  rw [← hL]
  exact isSemialgebraicMap_eval p

end LinearMapSemialgebraic

/-! ### Semialgebraic Selection / Section Theorem -/

section SemialgebraicSelection

private lemma exists_Ioo_subset_of_isGLB {M : Type*} [LinearOrder M]
    [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] {s : Set M}
    (hs : s.IsFiniteUnionOfPointsAndIntervals) (hne : s.Nonempty) {a : M}
    (ha : IsGLB s a) (hanot : a ∉ s) :
    ∃ d : M, a < d ∧ Set.Ioo a d ⊆ s := by
  classical
  rcases hs with ⟨P, ℐ, hP, hℐ, hI, rfl⟩
  by_contra hno
  push Not at hno
  have hI_lb : ∀ I ∈ ℐ, I.Nonempty → ∃ c : M, a < c ∧ c ∈ lowerBounds I := by
    intro I hImem hIne
    have hIsub : I ⊆ P ∪ ⋃₀ ℐ :=
      subset_union_of_subset_right (subset_sUnion_of_mem hImem) P
    rcases hI I hImem with rfl | rfl | ⟨b, rfl⟩ | ⟨c, rfl⟩ | ⟨c, d, rfl⟩
    · exact False.elim (not_nonempty_empty hIne)
    · obtain ⟨z, hz⟩ := exists_lt a
      exact False.elim (hz.not_ge (ha.1 (hIsub (mem_univ z))))
    · obtain ⟨u, hu⟩ := hIne
      obtain ⟨z, hz⟩ := exists_lt (min a u)
      exact False.elim ((hz.trans_le (min_le_left a u)).not_ge
        (ha.1 (hIsub ((hz.trans_le (min_le_right a u)).trans hu))))
    · have hac : a ≤ c := by
        by_contra hca
        obtain ⟨z, hcz, hza⟩ := exists_between (lt_of_not_ge hca)
        exact hza.not_ge (ha.1 (hIsub hcz))
      rcases eq_or_lt_of_le hac with rfl | hlt
      · obtain ⟨d, hd⟩ := exists_gt a
        obtain ⟨t, ht, htnot⟩ := Set.not_subset.mp (hno d hd)
        exact False.elim (htnot (hIsub ht.1))
      · exact ⟨c, hlt, fun _ hx ↦ hx.le⟩
    · obtain ⟨u, hcu, hud⟩ := hIne
      have hcd : c < d := hcu.trans hud
      have hac : a ≤ c := by
        by_contra hca
        obtain ⟨z, hcz, hzm⟩ := exists_between (lt_min (lt_of_not_ge hca) hcd)
        exact (hzm.trans_le (min_le_left a d)).not_ge
          (ha.1 (hIsub ⟨hcz, hzm.trans_le (min_le_right a d)⟩))
      rcases eq_or_lt_of_le hac with rfl | hlt
      · obtain ⟨t, ht, htnot⟩ := Set.not_subset.mp (hno d hcd)
        exact False.elim (htnot (hIsub ht))
      · exact ⟨c, hlt, fun _ hx ↦ hx.1.le⟩
  let ℐne : Finset (Set M) := hℐ.toFinset.filter fun I ↦ I.Nonempty
  let cOf : ∀ I, I ∈ ℐne → M := fun I hI_in ↦
    Exists.choose (hI_lb I (hℐ.mem_toFinset.mp (Finset.mem_filter.mp hI_in).1)
      (Finset.mem_filter.mp hI_in).2)
  let F : Finset M := hP.toFinset ∪ ℐne.attach.image fun x ↦ cOf x.val x.property
  have hF_ne : F.Nonempty := by
    rcases hne with ⟨x, hxP | ⟨I, hImem, hxI⟩⟩
    · exact ⟨x, Finset.mem_union_left _ (hP.mem_toFinset.mpr hxP)⟩
    · have hI_in : I ∈ ℐne := Finset.mem_filter.mpr ⟨hℐ.mem_toFinset.mpr hImem, ⟨x, hxI⟩⟩
      exact ⟨cOf I hI_in, Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_attach ℐne ⟨I, hI_in⟩))⟩
  let m : M := F.min' hF_ne
  have ham : a < m := (Finset.lt_min'_iff F hF_ne).mpr fun y hy ↦ by
    rcases Finset.mem_union.mp hy with hyP | hyI
    · have hy_mem : y ∈ P ∪ ⋃₀ ℐ := Or.inl (hP.mem_toFinset.mp hyP)
      exact lt_of_le_of_ne (ha.1 hy_mem) fun h ↦ hanot (h ▸ hy_mem)
    · rcases Finset.mem_image.mp hyI with ⟨⟨I, hI_in⟩, -, rfl⟩
      exact (Exists.choose_spec (hI_lb I
        (hℐ.mem_toFinset.mp (Finset.mem_filter.mp hI_in).1)
        (Finset.mem_filter.mp hI_in).2)).1
  have hmlb : m ∈ lowerBounds (P ∪ ⋃₀ ℐ) := by
    rintro x (hxP | ⟨I, hImem, hxI⟩)
    · exact Finset.min'_le F x (Finset.mem_union_left _ (hP.mem_toFinset.mpr hxP))
    · have hI_in : I ∈ ℐne := Finset.mem_filter.mpr ⟨hℐ.mem_toFinset.mpr hImem, ⟨x, hxI⟩⟩
      exact (Finset.min'_le F (cOf I hI_in) (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_attach ℐne ⟨I, hI_in⟩)))).trans
        ((Exists.choose_spec (hI_lb I hImem ⟨x, hxI⟩)).2 hxI)
  exact ham.not_ge (ha.2 hmlb)

private lemma isSemialgebraic_setOf_isGLB {R σ : Type*} [CommRing R] [LinearOrder R]
    [IsOrderedAddMonoid R] [HasSemialgebraicProjections R]
    {T : Set (σ ⊕ Unit → R)} (hT : IsSemialgebraic T) :
    IsSemialgebraic {w : σ ⊕ Unit → R |
      IsGLB {t : R | Sum.elim (w ∘ Sum.inl) (fun _ : Unit ↦ t) ∈ T} (w (.inr ()))} := by
  let LB : Set (σ ⊕ Unit → R) :=
    {w | ∀ t : R, Sum.elim (w ∘ Sum.inl) (fun _ : Unit ↦ t) ∈ T → w (.inr ()) ≤ t}
  have hLB : IsSemialgebraic LB := by
    let Q₁ : Set ((σ ⊕ Unit) ⊕ Unit → R) :=
      ((fun z : (σ ⊕ Unit) ⊕ Unit → R ↦
          z ∘ Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) ⁻¹' T)ᶜ ∪
        {z | MvPolynomial.eval z (MvPolynomial.X (.inl (.inr ()))) ≤
          MvPolynomial.eval z (MvPolynomial.X (.inr ()))}
    have hQ₁ : IsSemialgebraic Q₁ :=
      (hT.preimage_comp _).compl.union (isSemialgebraic_eval_le _ _)
    convert hQ₁.setOf_forall_sumElim using 1
    ext w
    simp only [LB, Q₁, mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage,
      MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr, ← imp_iff_not_or]
    refine ⟨fun hw t ht ↦ hw (t ()) ?_, fun hw t ht ↦ hw (fun _ ↦ t) ?_⟩
    · convert ht using 1; ext (i | ⟨⟩) <;> rfl
    · convert ht using 1; ext (i | ⟨⟩) <;> rfl
  let Q₂ : Set ((σ ⊕ Unit) ⊕ Unit → R) :=
    ((fun z : (σ ⊕ Unit) ⊕ Unit → R ↦
        z ∘ Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) ⁻¹' LB)ᶜ ∪
      {z | MvPolynomial.eval z (MvPolynomial.X (.inr ())) ≤
        MvPolynomial.eval z (MvPolynomial.X (.inl (.inr ())))}
  have hQ₂ : IsSemialgebraic Q₂ :=
    (hLB.preimage_comp _).compl.union (isSemialgebraic_eval_le _ _)
  convert hLB.inter hQ₂.setOf_forall_sumElim using 1
  ext w
  simp only [IsGLB, IsGreatest, lowerBounds, upperBounds, LB, Q₂, mem_ofPred_eq, mem_inter_iff,
    mem_union, mem_compl_iff, mem_preimage, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr,
    ← imp_iff_not_or]
  refine and_congr Iff.rfl ⟨fun h c hc ↦ ?_, fun h c hc ↦ ?_⟩
  · have hc' : c () ∈ lowerBounds {t : R | Sum.elim (w ∘ Sum.inl) (fun _ : Unit ↦ t) ∈ T} := by
      intro t ht
      have := hc t
      have hcomp : Sum.elim w c ∘ Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr ∘ Sum.inl = w ∘ Sum.inl :=
        rfl
      rw [Function.comp_assoc, hcomp] at this
      exact this ht
    exact h hc'
  · refine h (fun _ ↦ c) fun t ht ↦ ?_
    have hcomp : Sum.elim w (fun _ : Unit ↦ c) ∘
        Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr ∘ Sum.inl = w ∘ Sum.inl := rfl
    rw [Function.comp_assoc, hcomp] at ht
    exact hc ht

private lemma isSemialgebraic_fiber_fin_one {R σ : Type*} [CommRing R] [LinearOrder R]
    {T : Set (σ ⊕ Unit → R)} (hT : IsSemialgebraic T) (x : σ → R) :
    IsSemialgebraic {y : Fin 1 → R | Sum.elim x (fun _ : Unit ↦ y 0) ∈ T} := by
  let p : σ ⊕ Unit → MvPolynomial (Fin 1) R :=
    Sum.elim (fun i ↦ MvPolynomial.C (x i)) (fun _ ↦ MvPolynomial.X 0)
  convert hT.preimage_eval p using 1
  ext y
  simp only [mem_ofPred_eq, mem_preimage]
  congr! 1
  ext (i | ⟨⟩) <;> simp [p]

private lemma exists_glb_isSemialgebraicOn {R σ : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] [HasSemialgebraicProjections R]
    {T : Set (σ ⊕ Unit → R)} (hT : IsSemialgebraic T) {D : Set (σ → R)}
    (hD : IsSemialgebraic D)
    (hne : ∀ x ∈ D, {t : R | Sum.elim x (fun _ : Unit ↦ t) ∈ T}.Nonempty)
    (hbdd : ∀ x ∈ D, BddBelow {t : R | Sum.elim x (fun _ : Unit ↦ t) ∈ T}) :
    ∃ α : (σ → R) → (Unit → R), IsSemialgebraicOn α D ∧
      ∀ x ∈ D, IsGLB {t : R | Sum.elim x (fun _ : Unit ↦ t) ∈ T} (α x ()) := by
  classical
  let G : Set (σ ⊕ Unit → R) :=
    {w | IsGLB {t : R | Sum.elim (w ∘ Sum.inl) (fun _ : Unit ↦ t) ∈ T} (w (.inr ()))}
  have hG : IsSemialgebraic G := isSemialgebraic_setOf_isGLB hT
  have hex : ∀ x ∈ D, ∃ a : R, IsGLB {t : R | Sum.elim x (fun _ : Unit ↦ t) ∈ T} a :=
    fun x hx ↦ exists_isGLB_of_isSemialgebraic (isSemialgebraic_fiber_fin_one hT x)
      (hne x hx) (hbdd x hx)
  let α : (σ → R) → (Unit → R) := fun x _ ↦ if hx : x ∈ D then Exists.choose (hex x hx) else 0
  have hα_glb : ∀ x ∈ D, IsGLB {t : R | Sum.elim x (fun _ : Unit ↦ t) ∈ T} (α x ()) :=
    fun x hx ↦ by simpa [α, hx] using Exists.choose_spec (hex x hx)
  refine ⟨α, isSemialgebraicOn_def.mpr ⟨hD, ?_⟩, hα_glb⟩
  convert (hD.preimage_comp Sum.inl).inter hG using 1
  ext z
  rw [mem_preimage_sumArrowEquivProdArrow_graphOn, mem_inter_iff, mem_preimage]
  refine and_congr_right fun hz ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · change IsGLB {t : R | Sum.elim (z ∘ Sum.inl) (fun _ : Unit ↦ t) ∈ T} (z (.inr ()))
    rw [show z (.inr ()) = α (z ∘ Sum.inl) () from (congrFun h ()).symm]
    exact hα_glb _ hz
  · ext ⟨⟩
    exact (hα_glb _ hz).unique h

private lemma isSemialgebraic_inter_preimage_sumElim_unit {R σ : Type*}
    [CommRing R] [LinearOrder R] [HasSemialgebraicProjections R]
    {f₀ : (σ → R) → (Unit → R)} {s : Set (σ → R)} {t : Set (σ ⊕ Unit → R)}
    (hf₀ : IsSemialgebraicOn f₀ s) (ht : IsSemialgebraic t) :
    IsSemialgebraic (s ∩ {x | Sum.elim x (f₀ x) ∈ t}) := by
  convert (hf₀.graph.inter ht).setOf_exists_sumElim using 1
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage_sumArrowEquivProdArrow_graphOn]
  exact ⟨fun ⟨hx, hxt⟩ ↦ ⟨f₀ x, ⟨hx, rfl⟩, hxt⟩,
    fun ⟨u, ⟨hx, hu⟩, hut⟩ ↦ ⟨hx, hu ▸ hut⟩⟩

private lemma isSemialgebraicOn_comp_sumElim_unit {R σ α : Type*} [CommRing R] [LinearOrder R]
    [HasSemialgebraicProjections R] {f₀ : (σ → R) → (Unit → R)} {g : (σ ⊕ Unit → R) → (α → R)}
    {s : Set (σ → R)} {t : Set (σ ⊕ Unit → R)}
    (hf₀ : IsSemialgebraicOn f₀ s) (hg : IsSemialgebraicOn g t)
    (hmaps : ∀ x ∈ s, Sum.elim x (f₀ x) ∈ t) :
    IsSemialgebraicOn (fun x ↦ g (Sum.elim x (f₀ x))) s := by
  refine isSemialgebraicOn_def.mpr ⟨hf₀.isSemialgebraic, ?_⟩
  let M : Set ((σ ⊕ α) ⊕ Unit → R) :=
    ((fun z : (σ ⊕ α) ⊕ Unit → R ↦ z ∘ Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) ⁻¹'
      (Equiv.sumArrowEquivProdArrow σ Unit R ⁻¹' s.graphOn f₀)) ∩
      ((fun z : (σ ⊕ α) ⊕ Unit → R ↦
        z ∘ Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (Sum.inl ∘ Sum.inr)) ⁻¹'
      (Equiv.sumArrowEquivProdArrow (σ ⊕ Unit) α R ⁻¹' t.graphOn g))
  have hM : IsSemialgebraic M := (hf₀.graph.preimage_comp _).inter (hg.graph.preimage_comp _)
  convert hM.setOf_exists_sumElim using 1
  ext z
  rw [mem_preimage_sumArrowEquivProdArrow_graphOn]
  simp only [M, mem_ofPred_eq, mem_inter_iff]
  constructor
  · rintro ⟨hz, hgz⟩
    refine ⟨f₀ (z ∘ Sum.inl), ?_, ?_⟩
    · rw [mem_preimage, mem_preimage_sumArrowEquivProdArrow_graphOn]
      exact ⟨hz, rfl⟩
    · rw [mem_preimage, mem_preimage_sumArrowEquivProdArrow_graphOn]
      have h1 : Sum.elim z (f₀ (z ∘ Sum.inl)) ∘
          Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (Sum.inl ∘ Sum.inr) ∘ Sum.inl =
          Sum.elim (z ∘ Sum.inl) (f₀ (z ∘ Sum.inl)) := by ext (i | ⟨⟩) <;> rfl
      rw [Function.comp_assoc, h1]
      exact ⟨hmaps _ hz, hgz⟩
  · rintro ⟨u, hu1, hu2⟩
    rw [mem_preimage, mem_preimage_sumArrowEquivProdArrow_graphOn] at hu1 hu2
    have h1 : Sum.elim z u ∘
        Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (Sum.inl ∘ Sum.inr) ∘ Sum.inl =
        Sum.elim (z ∘ Sum.inl) u := by ext (i | ⟨⟩) <;> rfl
    have h2 : Sum.elim z u ∘
        Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (Sum.inl ∘ Sum.inr) ∘ Sum.inr =
        z ∘ Sum.inr := rfl
    rw [Function.comp_assoc, h1, Function.comp_assoc, h2] at hu2
    have hu1_eq : f₀ (z ∘ Sum.inl) = u := hu1.2
    exact ⟨hu1.1, by rw [hu1_eq]; exact hu2.2⟩

private lemma exists_section_unit_pos {R σ : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] [HasSemialgebraicProjections R]
    {S : Set (σ ⊕ Unit → R)} (hS : IsSemialgebraic S) :
    ∃ f : (σ → R) → (Unit → R),
      IsSemialgebraicOn f {x : σ → R | ∃ t : R, 0 < t ∧ Sum.elim x (fun _ : Unit ↦ t) ∈ S} ∧
      ∀ x, (∃ t : R, 0 < t ∧ Sum.elim x (fun _ : Unit ↦ t) ∈ S) → Sum.elim x (f x) ∈ S := by
  classical
  let T₁ : Set (σ ⊕ Unit → R) := S ∩ {z | 0 < MvPolynomial.eval z (MvPolynomial.X (.inr ()))}
  have hT₁ : IsSemialgebraic T₁ := hS.inter (isSemialgebraic_eval_pos _)
  let D : Set (σ → R) := {x | ∃ t : R, 0 < t ∧ Sum.elim x (fun _ : Unit ↦ t) ∈ S}
  have hD : IsSemialgebraic D := by
    convert hT₁.setOf_exists_sumElim using 1
    ext x
    simp only [D, T₁, mem_ofPred_eq, mem_inter_iff, MvPolynomial.eval_X, Sum.elim_inr]
    exact ⟨fun ⟨t, ht0, htS⟩ ↦ ⟨fun _ ↦ t, htS, ht0⟩,
      fun ⟨t, htS, ht0⟩ ↦ ⟨t (), ht0, by convert htS using 1⟩⟩
  obtain ⟨α, hα_semi, hα_glb⟩ := exists_glb_isSemialgebraicOn hT₁ hD
    (fun _ ⟨t, ht0, htS⟩ ↦ ⟨t, htS, by simpa using ht0⟩)
    (fun _ _ ↦ ⟨0, fun u hu ↦ (show (0 : R) < u by simpa [T₁] using hu.2).le⟩)
  let D₁ : Set (σ → R) := D ∩ {x | Sum.elim x (α x) ∈ S}
  have hD₁ : IsSemialgebraic D₁ := isSemialgebraic_inter_preimage_sumElim_unit hα_semi hS
  let U_ray : Set (σ ⊕ Unit → R) :=
    {w | ∀ u : Unit → R, w (.inr ()) < u () → Sum.elim (w ∘ Sum.inl) u ∈ S}
  have hU_ray : IsSemialgebraic U_ray := by
    let Q : Set ((σ ⊕ Unit) ⊕ Unit → R) :=
      {z | MvPolynomial.eval z (MvPolynomial.X (.inl (.inr ()))) <
        MvPolynomial.eval z (MvPolynomial.X (.inr ()))}ᶜ ∪
        (fun z : (σ ⊕ Unit) ⊕ Unit → R ↦
          z ∘ Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) ⁻¹' S
    have hQ : IsSemialgebraic Q := (isSemialgebraic_eval_lt _ _).compl.union (hS.preimage_comp _)
    convert hQ.setOf_forall_sumElim using 1
    ext w
    simp only [U_ray, Q, mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage,
      MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr, ← imp_iff_not_or]
    exact forall_congr' fun _ ↦ imp_congr_right fun _ ↦
      iff_of_eq (congrArg (· ∈ S) (by ext (i | ⟨⟩) <;> rfl))
  let D₂' : Set (σ → R) := D ∩ {x | Sum.elim x (α x) ∈ U_ray}
  have hD₂' : IsSemialgebraic D₂' := isSemialgebraic_inter_preimage_sumElim_unit hα_semi hU_ray
  let D₃ : Set (σ → R) := (D \ D₁) \ D₂'
  have hD₃ : IsSemialgebraic D₃ := (hD.sdiff hD₁).sdiff hD₂'
  let T₂ : Set ((σ ⊕ Unit) ⊕ Unit → R) :=
    {z | MvPolynomial.eval z (MvPolynomial.X (.inl (.inr ()))) <
        MvPolynomial.eval z (MvPolynomial.X (.inr ()))} ∩
      ((fun z : (σ ⊕ Unit) ⊕ Unit → R ↦
        z ∘ Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) ⁻¹' S)ᶜ
  have hT₂ : IsSemialgebraic T₂ :=
    (isSemialgebraic_eval_lt _ _).inter (hS.preimage_comp _).compl
  let E₃ : Set (σ ⊕ Unit → R) := {w | ∃ u : Unit → R, Sum.elim w u ∈ T₂}
  have hE₃ : IsSemialgebraic E₃ := hT₂.setOf_exists_sumElim
  obtain ⟨β₀, hβ₀_semi, hβ₀_glb⟩ := exists_glb_isSemialgebraicOn hT₂ hE₃
    (fun _ ⟨u, hu⟩ ↦ ⟨u (), by convert hu using 1⟩)
    (fun w _ ↦ ⟨w (.inr ()), fun _ hu ↦ (by simpa [T₂] using hu.1 : w (.inr ()) < _).le⟩)
  have hmaps₃ : ∀ x ∈ D₃, Sum.elim x (α x) ∈ E₃ := by
    rintro x ⟨⟨hxD, -⟩, hxD₂⟩
    have hnot : ¬ Sum.elim x (α x) ∈ U_ray := fun h ↦ hxD₂ ⟨hxD, h⟩
    simp only [U_ray, mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_inr] at hnot
    push Not at hnot
    obtain ⟨u, hαu, huS⟩ := hnot
    refine ⟨u, by simpa [T₂] using hαu, ?_⟩
    simp only [mem_compl_iff, mem_preimage]
    intro h
    apply huS
    convert h using 1
    ext (i | ⟨⟩) <;> rfl
  let β : (σ → R) → (Unit → R) := fun x ↦ β₀ (Sum.elim x (α x))
  have hβ_semi : IsSemialgebraicOn β D₃ :=
    isSemialgebraicOn_comp_sumElim_unit (hα_semi.mono hD₃ fun _ hx ↦ hx.1.1) hβ₀_semi hmaps₃
  let f₂ : (σ → R) → (Unit → R) := α + fun _ _ ↦ 1
  have hf₂_semi : IsSemialgebraicOn f₂ ((D \ D₁) ∩ D₂') :=
    (hα_semi.mono ((hD.sdiff hD₁).inter hD₂') fun _ hx ↦ hx.1.1).add
      (isSemialgebraicOn_const (fun _ : Unit ↦ (1 : R)) ((hD.sdiff hD₁).inter hD₂'))
  let f₃ : (σ → R) → (Unit → R) := fun x _ ↦ (α x () + β x ()) * (2 : R)⁻¹
  have hf₃_semi : IsSemialgebraicOn f₃ D₃ := by
    convert ((hα_semi.mono hD₃ fun _ hx ↦ hx.1.1).add hβ_semi).eval_comp
      (fun _ : Unit ↦ MvPolynomial.X () * MvPolynomial.C (2 : R)⁻¹) using 1
    funext x ⟨⟩; simp [f₃]
  let f : (σ → R) → (Unit → R) := fun x ↦
    if x ∈ D₁ then α x else if x ∈ D₂' then f₂ x else f₃ x
  have hf_semi : IsSemialgebraicOn f D :=
    (hα_semi.mono (hD.inter hD₁) fun _ hx ↦ hx.1).glue
      (hf₂_semi.glue hf₃_semi (fun x hx ↦ by simp [f, hx.1.2, hx.2])
        (fun x hx ↦ by simp [f, hx.1.2, hx.2]))
      (fun x hx ↦ by simp [f, hx.2]) (fun _ _ ↦ rfl)
  refine ⟨f, hf_semi, fun x hxD ↦ ?_⟩
  by_cases hx1 : x ∈ D₁
  · exact (show f x = α x by simp [f, hx1]) ▸ hx1.2
  · by_cases hx2 : x ∈ D₂'
    · have hmem := hx2.2 (fun _ ↦ α x () + 1) (lt_add_one (α x ()))
      rw [show f x = f₂ x by simp [f, hx1, hx2]]
      convert hmem using 1; ext (i | ⟨⟩) <;> rfl
    · have hx3 : x ∈ D₃ := ⟨⟨hxD, hx1⟩, hx2⟩
      have hα_not : α x () ∉ {t : R | Sum.elim x (fun _ : Unit ↦ t) ∈ T₁} :=
        fun h ↦ hx1 ⟨hxD, by convert h.1 using 1⟩
      have hT₁_ne : {t : R | Sum.elim x (fun _ : Unit ↦ t) ∈ T₁}.Nonempty := by
        obtain ⟨t₀, ht₀0, ht₀S⟩ := hxD; exact ⟨t₀, ht₀S, by simpa using ht₀0⟩
      obtain ⟨d, hαd, hdsub⟩ := exists_Ioo_subset_of_isGLB
        (isSemialgebraic_setOf_apply_zero_mem_iff.mp (isSemialgebraic_fiber_fin_one hT₁ x))
        hT₁_ne (hα_glb x hxD) hα_not
      have hd_lb : d ∈ lowerBounds
          {t : R | Sum.elim (Sum.elim x (α x)) (fun _ : Unit ↦ t) ∈ T₂} := fun w hw ↦ by
        by_contra hwd
        have hw_in := hdsub ⟨by simpa [T₂] using hw.1, lt_of_not_ge hwd⟩
        apply hw.2
        rw [mem_preimage]
        convert hw_in.1 using 1; ext (i | ⟨⟩) <;> rfl
      have hαβ : α x () < β x () := hαd.trans_le ((hβ₀_glb _ (hmaps₃ x hx3)).2 hd_lb)
      let m : R := (α x () + β x ()) * (2 : R)⁻¹
      have hαm : α x () < m := by rw [lt_mul_inv_iff₀ zero_lt_two]; linarith
      have hmβ : m < β x () := by rw [mul_inv_lt_iff₀ zero_lt_two]; linarith
      have hmS : Sum.elim x (fun _ : Unit ↦ m) ∈ S := by
        by_contra hmnot
        have hmT₂ : m ∈ {t : R | Sum.elim (Sum.elim x (α x)) (fun _ : Unit ↦ t) ∈ T₂} :=
          ⟨by simpa [T₂] using hαm, fun h ↦ hmnot (by
            rw [mem_preimage] at h; convert h using 1; ext (i | ⟨⟩) <;> rfl)⟩
        exact hmβ.not_ge ((hβ₀_glb _ (hmaps₃ x hx3)).1 hmT₂)
      exact (show f x = f₃ x by simp [f, hx1, hx2]) ▸ hmS

private lemma exists_section_unit {R σ : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsRealClosed R] [HasSemialgebraicProjections R]
    {S : Set (σ ⊕ Unit → R)} (hS : IsSemialgebraic S) :
    ∃ f : (σ → R) → (Unit → R),
      IsSemialgebraicOn f ((fun z : σ ⊕ Unit → R ↦ z ∘ Sum.inl) '' S) ∧
      ∀ x ∈ (fun z : σ ⊕ Unit → R ↦ z ∘ Sum.inl) '' S, Sum.elim x (f x) ∈ S := by
  classical
  let dom : Set (σ → R) := (fun z : σ ⊕ Unit → R ↦ z ∘ Sum.inl) '' S
  have hdom : IsSemialgebraic dom := hS.image_comp_inl
  let D₀ : Set (σ → R) := {x | Sum.elim x (fun _ : Unit ↦ (0 : R)) ∈ S}
  have hD₀ : IsSemialgebraic D₀ := by
    convert hS.preimage_eval (Sum.elim MvPolynomial.X (fun _ : Unit ↦ (0 : MvPolynomial σ R)))
      using 1
    ext x; simp only [D₀, mem_ofPred_eq, mem_preimage]; congr! 1; ext (i | ⟨⟩) <;> simp
  obtain ⟨fpos, hfpos_semi, hfpos_mem⟩ := exists_section_unit_pos hS
  let Dpos : Set (σ → R) := {x | ∃ t : R, 0 < t ∧ Sum.elim x (fun _ : Unit ↦ t) ∈ S}
  have hDpos : IsSemialgebraic Dpos := hfpos_semi.isSemialgebraic
  let Sneg : Set (σ ⊕ Unit → R) :=
    (fun z : σ ⊕ Unit → R ↦ Sum.elim (z ∘ Sum.inl) (fun _ : Unit ↦ -z (.inr ()))) ⁻¹' S
  have hSneg : IsSemialgebraic Sneg := by
    convert hS.preimage_eval (Sum.elim (fun i ↦ MvPolynomial.X (Sum.inl i))
      (fun _ ↦ -MvPolynomial.X (Sum.inr ()))) using 1
    ext z; simp only [Sneg, mem_preimage]; congr! 1; ext (i | ⟨⟩) <;> simp
  obtain ⟨fneg', hfneg'_semi, hfneg'_mem⟩ := exists_section_unit_pos hSneg
  let Dneg : Set (σ → R) := {x | ∃ t : R, 0 < t ∧ Sum.elim x (fun _ : Unit ↦ t) ∈ Sneg}
  have hsub_neg : (dom \ D₀) \ Dpos ⊆ Dneg := by
    rintro x ⟨⟨⟨z, hzS, rfl⟩, hx0⟩, hxpos⟩
    have hz_ne : z (.inr ()) ≠ 0 := fun h0 ↦ hx0 (show Sum.elim (z ∘ Sum.inl) (fun _ ↦ 0) ∈ S by
      convert hzS using 1
      ext (i | ⟨⟩)
      · rfl
      · exact h0.symm)
    rcases lt_or_gt_of_ne hz_ne with hlt | hgt
    · refine ⟨-z (.inr ()), neg_pos.mpr hlt, ?_⟩
      simp only [Sneg, mem_preimage, Sum.elim_comp_inl, Sum.elim_inr, neg_neg]
      convert hzS using 1; ext (i | ⟨⟩) <;> rfl
    · exact False.elim (hxpos ⟨z (.inr ()), hgt, by convert hzS using 1; ext (i | ⟨⟩) <;> rfl⟩)
  let f : (σ → R) → (Unit → R) := fun x ↦
    if x ∈ D₀ then (fun _ ↦ 0) else if x ∈ Dpos then fpos x else -fneg' x
  have hf_semi : IsSemialgebraicOn f dom :=
    (isSemialgebraicOn_const (fun _ : Unit ↦ (0 : R)) (hdom.inter hD₀)).glue
      ((hfpos_semi.mono ((hdom.sdiff hD₀).inter hDpos) fun _ hx ↦ hx.2).glue
        (hfneg'_semi.neg.mono ((hdom.sdiff hD₀).sdiff hDpos) hsub_neg)
        (fun x hx ↦ by simp [f, hx.1.2, hx.2])
        (fun x hx ↦ by simp [f, hx.1.2, hx.2]))
      (fun x hx ↦ by simp [f, hx.2]) (fun _ _ ↦ rfl)
  refine ⟨f, hf_semi, fun x hxdom ↦ ?_⟩
  by_cases hx0 : x ∈ D₀
  · exact (show f x = fun _ ↦ 0 by simp [f, hx0]) ▸ hx0
  · by_cases hxpos : x ∈ Dpos
    · exact (show f x = fpos x by simp [f, hx0, hxpos]) ▸ hfpos_mem x hxpos
    · have hmem := hfneg'_mem x (hsub_neg ⟨⟨hxdom, hx0⟩, hxpos⟩)
      simp only [Sneg, mem_preimage, Sum.elim_comp_inl, Sum.elim_inr] at hmem
      rw [show f x = -fneg' x by simp [f, hx0, hxpos]]
      convert hmem using 1

/-- **Semialgebraic Selection (Section) Theorem.** Over any real closed ordered field `R` with
semialgebraic projection closure (in particular `R = ℝ`), every semialgebraic relation
`S ⊆ (σ ⊕ τ → R)` with `τ` finite admits a semialgebraic section `f : (σ → R) → (τ → R)` on its
first-coordinate projection `(fun z ↦ z ∘ Sum.inl) '' S`. -/
theorem exists_section_isSemialgebraicOn
    {R σ τ : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    [HasSemialgebraicProjections R] [Finite τ]
    {S : Set (σ ⊕ τ → R)} (hS : IsSemialgebraic S) :
    ∃ f : (σ → R) → (τ → R),
      IsSemialgebraicOn f ((fun z : σ ⊕ τ → R ↦ z ∘ Sum.inl) '' S) ∧
      ∀ x ∈ (fun z : σ ⊕ τ → R ↦ z ∘ Sum.inl) '' S, Sum.elim x (f x) ∈ S := by
  revert σ
  refine Finite.induction_empty_option
    (P := fun τ ↦ ∀ {σ : Type _} {S : Set (σ ⊕ τ → R)}, IsSemialgebraic S →
      ∃ f : (σ → R) → (τ → R),
        IsSemialgebraicOn f ((fun z : σ ⊕ τ → R ↦ z ∘ Sum.inl) '' S) ∧
        ∀ x ∈ (fun z : σ ⊕ τ → R ↦ z ∘ Sum.inl) '' S, Sum.elim x (f x) ∈ S)
    (fun {α β} e ih {σ} {S} hS ↦ ?_) (fun {σ} {S} hS ↦ ?_)
    (fun {α} _ ih {σ} {S} hS ↦ ?_) τ
  · let S' : Set (σ ⊕ α → R) := (fun z ↦ z ∘ Equiv.sumCongr (Equiv.refl σ) e.symm) ⁻¹' S
    have hdom_eq : (fun z : σ ⊕ α → R ↦ z ∘ Sum.inl) '' S' =
        (fun z : σ ⊕ β → R ↦ z ∘ Sum.inl) '' S := by
      ext x
      simp only [S', mem_image, mem_preimage]
      refine ⟨fun ⟨z, hz, hx⟩ ↦ ⟨z ∘ Equiv.sumCongr (Equiv.refl σ) e.symm, hz, hx⟩,
        fun ⟨z, hz, hx⟩ ↦ ⟨z ∘ Equiv.sumCongr (Equiv.refl σ) e, ?_, hx⟩⟩
      convert hz using 1; ext (i | b) <;> simp
    obtain ⟨f, hf_semi, hf_mem⟩ := ih (hS.preimage_comp _)
    refine ⟨fun x ↦ f x ∘ e.symm, hdom_eq ▸ (isSemialgebraicOn_comp_equiv_iff e.symm).mpr hf_semi,
      fun x hx ↦ ?_⟩
    have h := hf_mem x (hdom_eq.symm ▸ hx)
    simp only [mem_preimage] at h
    convert h using 1; ext (i | b) <;> rfl
  · let dom : Set (σ → R) := (fun z : σ ⊕ PEmpty → R ↦ z ∘ Sum.inl) '' S
    have hdom : IsSemialgebraic dom := hS.image_comp_inl
    refine ⟨fun _ a ↦ a.elim, isSemialgebraicOn_def.mpr ⟨hdom, ?_⟩, fun x ⟨z, hzS, hzx⟩ ↦ ?_⟩
    · convert hdom.preimage_comp (Sum.inl : σ → σ ⊕ PEmpty) using 1
      ext z
      rw [mem_preimage_sumArrowEquivProdArrow_graphOn, mem_preimage]
      exact and_iff_left (funext fun a ↦ a.elim)
    · subst hzx
      convert hzS using 1
      ext (i | a)
      · rfl
      · exact a.elim
  · let e : (σ ⊕ Unit) ⊕ α ≃ σ ⊕ Option α :=
      { toFun := Sum.elim (Sum.elim Sum.inl fun _ ↦ Sum.inr none) (Sum.inr ∘ some)
        invFun := Sum.elim (Sum.inl ∘ Sum.inl) fun o ↦ Option.elim o (Sum.inl (Sum.inr ())) Sum.inr
        left_inv := by rintro ((i | ⟨⟩) | a) <;> rfl
        right_inv := by rintro (i | (_ | a)) <;> rfl }
    let S₁ : Set ((σ ⊕ Unit) ⊕ α → R) := (fun z ↦ z ∘ e.symm) ⁻¹' S
    let S₀ : Set (σ ⊕ Unit → R) := (fun w : (σ ⊕ Unit) ⊕ α → R ↦ w ∘ Sum.inl) '' S₁
    let dom : Set (σ → R) := (fun z : σ ⊕ Option α → R ↦ z ∘ Sum.inl) '' S
    have hdom_eq : (fun w : σ ⊕ Unit → R ↦ w ∘ Sum.inl) '' S₀ = dom := by
      ext x
      simp only [dom, S₀, S₁, mem_image, mem_preimage]
      refine ⟨fun ⟨_, ⟨z, hzS, rfl⟩, hx⟩ ↦ ⟨z ∘ e.symm, hzS, hx⟩,
        fun ⟨z, hzS, hx⟩ ↦ ⟨(z ∘ e) ∘ Sum.inl, ⟨z ∘ e, ?_, rfl⟩, hx⟩⟩
      convert hzS using 1; ext (i | (_ | a)) <;> rfl
    have hS₁ : IsSemialgebraic S₁ := hS.preimage_comp _
    obtain ⟨f₀, hf₀_semi, hf₀_mem⟩ := exists_section_unit hS₁.image_comp_inl
    obtain ⟨g, hg_semi, hg_mem⟩ := ih hS₁
    let h : (σ → R) → (α → R) := fun x ↦ g (Sum.elim x (f₀ x))
    have hh_semi : IsSemialgebraicOn h dom :=
      hdom_eq ▸ isSemialgebraicOn_comp_sumElim_unit hf₀_semi hg_semi hf₀_mem
    let k : Option α ≃ Unit ⊕ α :=
      { toFun := fun o ↦ Option.elim o (Sum.inl ()) Sum.inr
        invFun := Sum.elim (fun _ ↦ none) some
        left_inv := by rintro (_ | a) <;> rfl
        right_inv := by rintro (⟨⟩ | a) <;> rfl }
    refine ⟨fun x ↦ Sum.elim (f₀ x) (h x) ∘ k,
      (isSemialgebraicOn_comp_equiv_iff k).mpr ((hdom_eq ▸ hf₀_semi).sumElim hh_semi),
      fun x hx ↦ ?_⟩
    have hmem := hg_mem (Sum.elim x (f₀ x)) (hf₀_mem x (hdom_eq.symm ▸ hx))
    change Sum.elim (Sum.elim x (f₀ x)) (g (Sum.elim x (f₀ x))) ∘ e.symm ∈ S at hmem
    convert hmem using 1; ext (i | (_ | a)) <;> rfl

/-- **Semialgebraic Right Inverse (Surjective Section) Corollary.** Let `R` be a real closed
ordered field with semialgebraic projection closure (in particular `R = ℝ`), and let
`g : (τ → R) → (σ → R)` be semialgebraic on `s` with `τ` finite. Then there exists a
semialgebraic right inverse `ι : (σ → R) → (τ → R)` on `g '' s` satisfying
`∀ y ∈ g '' s, ι y ∈ s ∧ g (ι y) = y`. -/
theorem exists_rightInverse_isSemialgebraicOn
    {R σ τ : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    [HasSemialgebraicProjections R] [Finite τ]
    {g : (τ → R) → (σ → R)} {s : Set (τ → R)} (hg : IsSemialgebraicOn g s) :
    ∃ ι : (σ → R) → (τ → R),
      IsSemialgebraicOn ι (g '' s) ∧ ∀ y ∈ g '' s, ι y ∈ s ∧ g (ι y) = y := by
  let S : Set (σ ⊕ τ → R) :=
    (fun z : σ ⊕ τ → R ↦ z ∘ Equiv.sumComm τ σ) ⁻¹'
      (Equiv.sumArrowEquivProdArrow τ σ R ⁻¹' s.graphOn g)
  have hS_mem (z : σ ⊕ τ → R) : z ∈ S ↔ z ∘ Sum.inr ∈ s ∧ g (z ∘ Sum.inr) = z ∘ Sum.inl := by
    change z ∘ Equiv.sumComm τ σ ∈ Equiv.sumArrowEquivProdArrow τ σ R ⁻¹' s.graphOn g ↔ _
    rw [mem_preimage_sumArrowEquivProdArrow_graphOn]
    rfl
  have hS : IsSemialgebraic S := hg.graph.preimage_comp _
  have hdom : (fun z : σ ⊕ τ → R ↦ z ∘ Sum.inl) '' S = g '' s := by
    ext y
    simp only [mem_image, hS_mem]
    exact ⟨fun ⟨z, ⟨hzs, hgz⟩, hzy⟩ ↦ ⟨z ∘ Sum.inr, hzs, hgz.trans hzy⟩,
      fun ⟨x, hxs, hgx⟩ ↦ ⟨Sum.elim y x, ⟨hxs, hgx⟩, rfl⟩⟩
  obtain ⟨ι, hι_semi, hι_mem⟩ := exists_section_isSemialgebraicOn hS
  rw [hdom] at hι_semi hι_mem
  exact ⟨ι, hι_semi, fun y hy ↦ (hS_mem (Sum.elim y (ι y))).mp (hι_mem y hy)⟩

/-- Every `R`-linear map `L : (τ → R) →ₗ[R] (σ → R)` between finite coordinate spaces over a real
closed ordered field with projection closure admits a semialgebraic right inverse on `L '' s` for
any semialgebraic subset `s ⊆ (τ → R)`. -/
theorem exists_rightInverse_linearMap_isSemialgebraicOn
    {R σ τ : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    [HasSemialgebraicProjections R] [Finite σ] [Finite τ]
    (L : (τ → R) →ₗ[R] (σ → R)) {s : Set (τ → R)} (hs : IsSemialgebraic s) :
    ∃ ι : (σ → R) → (τ → R),
      IsSemialgebraicOn ι (L '' s) ∧ ∀ y ∈ L '' s, ι y ∈ s ∧ L (ι y) = y :=
  exists_rightInverse_isSemialgebraicOn ((isSemialgebraicMap_linearMap L).isSemialgebraicOn hs)

end SemialgebraicSelection

/-! ### Semialgebraicity of the Positive Semidefinite Hermitian Matrix Square Root -/

section PosSemidefSqrt

private lemma linearEquiv_image_eq_preimage_symm {R M N : Type*} [Semiring R]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    (e : M ≃ₗ[R] N) (s : Set M) : e '' s = e.symm ⁻¹' s := by
  ext y
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx,
    fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩

/-- Real-and-imaginary coordinate identification
`Matrix (Fin d) (Fin d) ℂ ≃ₗ[ℝ] (Fin d × Fin d ⊕ Fin d × Fin d → ℝ)`, sending `A` to
`Sum.elim (fun p ↦ (A p.1 p.2).re) (fun p ↦ (A p.1 p.2).im)` via `TauCeti.complexToRealPi`. -/
noncomputable def complexMatToReal (d : ℕ) :
    Matrix (Fin d) (Fin d) ℂ ≃ₗ[ℝ] (Fin d × Fin d ⊕ Fin d × Fin d → ℝ) where
  toFun A := complexToRealPi (Fin d × Fin d) fun p ↦ A p.1 p.2
  invFun a := Matrix.of fun i j ↦ (complexToRealPi (Fin d × Fin d)).symm a (i, j)
  left_inv A := by ext i j; simp
  right_inv a := by ext (p | p) <;> simp
  map_add' A B := by ext (p | p) <;> simp
  map_smul' r A := by ext (p | p) <;> simp

/-- Definitional formula for `RealAlgebraic.complexMatToReal` via `TauCeti.complexToRealPi`. -/
theorem complexMatToReal_def (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    complexMatToReal d A = complexToRealPi (Fin d × Fin d) fun p ↦ A p.1 p.2 := by
  rfl

/-- Applying `RealAlgebraic.complexMatToReal` reads off the real and imaginary parts of entries. -/
@[simp, grind =]
theorem complexMatToReal_apply (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ)
    (k : Fin d × Fin d ⊕ Fin d × Fin d) :
    complexMatToReal d A k = Sum.elim (fun p ↦ (A p.1 p.2).re) (fun p ↦ (A p.1 p.2).im) k := by
  exact complexToRealPi_apply (Fin d × Fin d) (fun p ↦ A p.1 p.2) k

/-- Applying `(RealAlgebraic.complexMatToReal d).symm` recombines real and imaginary blocks. -/
@[simp, grind =]
theorem complexMatToReal_symm_apply (d : ℕ) (a : Fin d × Fin d ⊕ Fin d × Fin d → ℝ)
    (i j : Fin d) :
    (complexMatToReal d).symm a i j =
      (a (.inl (i, j)) : ℂ) + (a (.inr (i, j)) : ℂ) * Complex.I := by
  exact complexToRealPi_symm_apply (Fin d × Fin d) a (i, j)

/-- The cone of `d × d` complex positive semidefinite Hermitian matrices, read in real-and-imaginary
entry coordinates via `RealAlgebraic.complexMatToReal d`, is semialgebraic. -/
theorem isSemialgebraic_posSemidef_complex (d : ℕ) :
    IsSemialgebraic (complexMatToReal d '' {A : Matrix (Fin d) (Fin d) ℂ | A.PosSemidef}) := by
  let κ := Fin d × Fin d ⊕ Fin d × Fin d
  let aRe (i j : Fin d) : MvPolynomial (κ ⊕ (Fin d ⊕ Fin d)) ℝ :=
    MvPolynomial.X (.inl (.inl (i, j)))
  let aIm (i j : Fin d) : MvPolynomial (κ ⊕ (Fin d ⊕ Fin d)) ℝ :=
    MvPolynomial.X (.inl (.inr (i, j)))
  let vRe (i : Fin d) : MvPolynomial (κ ⊕ (Fin d ⊕ Fin d)) ℝ :=
    MvPolynomial.X (.inr (.inl i))
  let vIm (i : Fin d) : MvPolynomial (κ ⊕ (Fin d ⊕ Fin d)) ℝ :=
    MvPolynomial.X (.inr (.inr i))
  let qRe : MvPolynomial (κ ⊕ (Fin d ⊕ Fin d)) ℝ :=
    ∑ i : Fin d, ∑ j : Fin d,
      ((vRe i * aRe i j + vIm i * aIm i j) * vRe j -
        (vRe i * aIm i j - vIm i * aRe i j) * vIm j)
  let qIm : MvPolynomial (κ ⊕ (Fin d ⊕ Fin d)) ℝ :=
    ∑ i : Fin d, ∑ j : Fin d,
      ((vRe i * aRe i j + vIm i * aIm i j) * vIm j +
        (vRe i * aIm i j - vIm i * aRe i j) * vRe j)
  have hqReIm (a : κ → ℝ) (w : Fin d ⊕ Fin d → ℝ) :
      MvPolynomial.eval (Sum.elim a w) qRe =
        (star ((complexToRealPi (Fin d)).symm w) ⬝ᵥ
          ((complexMatToReal d).symm a).mulVec ((complexToRealPi (Fin d)).symm w)).re ∧
      MvPolynomial.eval (Sum.elim a w) qIm =
        (star ((complexToRealPi (Fin d)).symm w) ⬝ᵥ
          ((complexMatToReal d).symm a).mulVec ((complexToRealPi (Fin d)).symm w)).im := by
    simp only [qRe, qIm, aRe, aIm, vRe, vIm, dotProduct, mulVec, Finset.mul_sum, map_sum, map_sub,
      map_mul, map_add, MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr, Complex.re_sum,
      Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Pi.star_apply,
      RCLike.star_def, Complex.conj_re, Complex.conj_im, complexMatToReal_symm_apply,
      complexToRealPi_symm_apply]
    exact ⟨Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring,
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring⟩
  let hermSet : Set (κ → ℝ) :=
    ⋂ p : Fin d × Fin d,
      {a | MvPolynomial.eval a (MvPolynomial.X (.inl p.swap)) =
          MvPolynomial.eval a (MvPolynomial.X (.inl p))} ∩
        {a | MvPolynomial.eval a (MvPolynomial.X (.inr p.swap)) =
          MvPolynomial.eval a (-MvPolynomial.X (.inr p))}
  have hherm : IsSemialgebraic hermSet :=
    IsSemialgebraic.iInter fun _ ↦
      (isSemialgebraic_eval_eq _ _).inter (isSemialgebraic_eval_eq _ _)
  let formSet : Set (κ → ℝ) :=
    {a | ∀ w : Fin d ⊕ Fin d → ℝ,
      Sum.elim a w ∈ ({z | 0 ≤ MvPolynomial.eval z qRe} ∩ {z | MvPolynomial.eval z qIm = 0})}
  have hform : IsSemialgebraic formSet :=
    ((isSemialgebraic_eval_nonneg qRe).inter
      (isSemialgebraic_eval_eq_zero qIm)).setOf_forall_sumElim
  convert hherm.inter hform using 1
  ext a
  rw [linearEquiv_image_eq_preimage_symm]
  simp only [mem_preimage, mem_ofPred_eq, Matrix.posSemidef_iff_dotProduct_mulVec, mem_inter_iff,
    hermSet, formSet, mem_iInter, MvPolynomial.eval_X, map_neg]
  refine and_congr ?_ ?_
  · simp only [Matrix.IsHermitian, ← Matrix.ext_iff, Matrix.conjTranspose_apply, RCLike.star_def,
      Complex.ext_iff, Complex.conj_re, Complex.conj_im, complexMatToReal_symm_apply,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, mul_one,
      zero_add, Prod.forall, Prod.swap_prod_mk]
    refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
    change (a (.inl (j, i)) = a (.inl (i, j)) ∧ -a (.inr (j, i)) = a (.inr (i, j))) ↔
      (a (.inl (j, i)) = a (.inl (i, j)) ∧ a (.inr (j, i)) = -a (.inr (i, j)))
    exact and_congr Iff.rfl ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · constructor
    · intro h w
      have hw := Complex.nonneg_iff.mp (h ((complexToRealPi (Fin d)).symm w))
      rw [(hqReIm a w).1, (hqReIm a w).2]
      exact ⟨hw.1, hw.2.symm⟩
    · intro h v
      have hv := h (complexToRealPi (Fin d) v)
      rw [(hqReIm a _).1, (hqReIm a _).2, ContinuousLinearEquiv.symm_apply_apply] at hv
      exact Complex.nonneg_iff.mpr ⟨hv.1, hv.2.symm⟩

/-- **Semialgebraicity of the PSD Hermitian matrix square root.** On the positive semidefinite cone
in real-and-imaginary coordinates (`RealAlgebraic.complexMatToReal d`), the unique positive
semidefinite square root map `A ↦ CFC.sqrt A` is semialgebraic. -/
theorem isSemialgebraicOn_psdSqrt_complex (d : ℕ) :
    IsSemialgebraicOn
      (fun a ↦ complexMatToReal d (CFC.sqrt ((complexMatToReal d).symm a)))
      (complexMatToReal d '' {A : Matrix (Fin d) (Fin d) ℂ | A.PosSemidef}) := by
  let κ := Fin d × Fin d ⊕ Fin d × Fin d
  let P : Set (κ → ℝ) := complexMatToReal d '' {A : Matrix (Fin d) (Fin d) ℂ | A.PosSemidef}
  have hP : IsSemialgebraic P := isSemialgebraic_posSemidef_complex d
  refine isSemialgebraicOn_def.mpr ⟨hP, ?_⟩
  let aRe (i j : Fin d) : MvPolynomial (κ ⊕ κ) ℝ := MvPolynomial.X (.inl (.inl (i, j)))
  let aIm (i j : Fin d) : MvPolynomial (κ ⊕ κ) ℝ := MvPolynomial.X (.inl (.inr (i, j)))
  let qRe (i j : Fin d) : MvPolynomial (κ ⊕ κ) ℝ := MvPolynomial.X (.inr (.inl (i, j)))
  let qIm (i j : Fin d) : MvPolynomial (κ ⊕ κ) ℝ := MvPolynomial.X (.inr (.inr (i, j)))
  let sqSet : Set (κ ⊕ κ → ℝ) :=
    ⋂ p : Fin d × Fin d,
      {z | MvPolynomial.eval z
          (∑ k : Fin d, (qRe p.1 k * qRe k p.2 - qIm p.1 k * qIm k p.2)) =
          MvPolynomial.eval z (aRe p.1 p.2)} ∩
        {z | MvPolynomial.eval z
          (∑ k : Fin d, (qRe p.1 k * qIm k p.2 + qIm p.1 k * qRe k p.2)) =
          MvPolynomial.eval z (aIm p.1 p.2)}
  have hsq : IsSemialgebraic sqSet :=
    IsSemialgebraic.iInter fun _ ↦
      (isSemialgebraic_eval_eq _ _).inter (isSemialgebraic_eval_eq _ _)
  convert (hP.preimage_comp Sum.inl).inter ((hP.preimage_comp Sum.inr).inter hsq) using 1
  ext z
  rw [mem_preimage_sumArrowEquivProdArrow_graphOn]
  simp only [P, linearEquiv_image_eq_preimage_symm, mem_inter_iff, mem_preimage, mem_ofPred_eq]
  refine and_congr_right fun hA ↦ ?_
  set A : Matrix (Fin d) (Fin d) ℂ := (complexMatToReal d).symm (z ∘ Sum.inl)
  set Q : Matrix (Fin d) (Fin d) ℂ := (complexMatToReal d).symm (z ∘ Sum.inr)
  have hsq_iff : z ∈ sqSet ↔ Q * Q = A := by
    simp only [sqSet, aRe, aIm, qRe, qIm, mem_iInter, mem_inter_iff, map_sum, map_sub, map_add,
      map_mul, MvPolynomial.eval_X, ← Matrix.ext_iff, Matrix.mul_apply, Complex.ext_iff,
      Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im, Prod.forall]
    refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
    change (∑ k : Fin d, (z (.inr (.inl (i, k))) * z (.inr (.inl (k, j))) -
        z (.inr (.inr (i, k))) * z (.inr (.inr (k, j)))) = z (.inl (.inl (i, j))) ∧
      ∑ k : Fin d, (z (.inr (.inl (i, k))) * z (.inr (.inr (k, j))) +
        z (.inr (.inr (i, k))) * z (.inr (.inl (k, j)))) = z (.inl (.inr (i, j)))) ↔ _
    simp [A, Q]
  rw [hsq_iff]
  change complexMatToReal d (CFC.sqrt A) = z ∘ Sum.inr ↔ Q.PosSemidef ∧ Q * Q = A
  rw [← LinearEquiv.eq_symm_apply]
  change CFC.sqrt A = Q ↔ Q.PosSemidef ∧ Q * Q = A
  exact ⟨fun h ↦ ⟨h ▸ (CFC.sqrt_nonneg A).posSemidef, CFC.mul_self_eq h hA.nonneg⟩,
    fun ⟨hQ, hQQ⟩ ↦ (CFC.sqrt_eq_iff A Q hA.nonneg hQ.nonneg).mpr hQQ⟩

/-- In any real linear coordinate identification `e : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) ≃ₗ[ℝ]
(ι → ℝ)` with `ι` finite, the positive semidefinite cone is semialgebraic. -/
theorem isSemialgebraic_posSemidef_selfAdjoint {d : ℕ} {ι : Type*} [Finite ι]
    (e : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) ≃ₗ[ℝ] (ι → ℝ)) :
    IsSemialgebraic (e '' {A : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) | A.val.PosSemidef}) := by
  let incl : (ι → ℝ) →ₗ[ℝ] (Fin d × Fin d ⊕ Fin d × Fin d → ℝ) :=
    (complexMatToReal d).toLinearMap.comp
      ((selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℂ)).subtype.comp e.symm.toLinearMap)
  have heq : e '' {A : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) | A.val.PosSemidef} =
      incl ⁻¹' (complexMatToReal d '' {A : Matrix (Fin d) (Fin d) ℂ | A.PosSemidef}) := by
    ext x
    rw [linearEquiv_image_eq_preimage_symm e,
      linearEquiv_image_eq_preimage_symm (complexMatToReal d)]
    simp only [incl, mem_preimage, mem_ofPred_eq, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply]
    rfl
  rw [heq]
  exact (isSemialgebraicMap_linearMap incl).isSemialgebraic_preimage
    (isSemialgebraic_posSemidef_complex d)

/-- In any real linear coordinate identification `e : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) ≃ₗ[ℝ]
(ι → ℝ)` with `ι` finite, the positive semidefinite square root map `A ↦ √A` is semialgebraic on
the positive semidefinite cone. -/
theorem isSemialgebraicOn_psdSqrt_selfAdjoint {d : ℕ} {ι : Type*} [Finite ι]
    (e : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) ≃ₗ[ℝ] (ι → ℝ)) :
    IsSemialgebraicOn
      (fun x ↦ e ⟨CFC.sqrt (e.symm x).val,
        selfAdjoint.mem_iff.mpr
          (Matrix.isHermitian_iff_isSelfAdjoint.mp
            (CFC.sqrt_nonneg (e.symm x).val).posSemidef.isHermitian)⟩)
      (e '' {A : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) | A.val.PosSemidef}) := by
  let incl : (ι → ℝ) →ₗ[ℝ] (Fin d × Fin d ⊕ Fin d × Fin d → ℝ) :=
    (complexMatToReal d).toLinearMap.comp
      ((selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℂ)).subtype.comp e.symm.toLinearMap)
  let proj : (Fin d × Fin d ⊕ Fin d × Fin d → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    e.toLinearMap.comp
      ((selfAdjointPart ℝ (A := Matrix (Fin d) (Fin d) ℂ)).comp
        (complexMatToReal d).symm.toLinearMap)
  have hP_sa : IsSemialgebraic
      (e '' {A : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) | A.val.PosSemidef}) :=
    isSemialgebraic_posSemidef_selfAdjoint e
  have hmaps : MapsTo incl
      (e '' {A : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) | A.val.PosSemidef})
      (complexMatToReal d '' {A : Matrix (Fin d) (Fin d) ℂ | A.PosSemidef}) := by
    rintro _ ⟨A, hA, rfl⟩
    refine ⟨A.val, hA, ?_⟩
    simp only [incl, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    congr 1
    exact congrArg Subtype.val (e.symm_apply_apply A).symm
  have hcomp : IsSemialgebraicOn
      (proj ∘ (fun a ↦ complexMatToReal d (CFC.sqrt ((complexMatToReal d).symm a))) ∘ incl)
      (e '' {A : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) | A.val.PosSemidef}) :=
    ((isSemialgebraicMap_linearMap proj).isSemialgebraicOn isSemialgebraic_univ).comp
      ((isSemialgebraicOn_psdSqrt_complex d).comp
        ((isSemialgebraicMap_linearMap incl).isSemialgebraicOn hP_sa) hmaps)
      (mapsTo_univ _ _)
  refine hcomp.congr fun x _ ↦ ?_
  have hsa : IsSelfAdjoint (CFC.sqrt (e.symm x).val) :=
    Matrix.isHermitian_iff_isSelfAdjoint.mp (CFC.sqrt_nonneg (e.symm x).val).posSemidef.isHermitian
  have hpart : selfAdjointPart ℝ (CFC.sqrt (e.symm x).val) =
      ⟨CFC.sqrt (e.symm x).val, selfAdjoint.mem_iff.mpr hsa⟩ := by
    have h := LinearMap.congr_fun
      (selfAdjointPart_comp_subtype_selfAdjoint (R := ℝ) (A := Matrix (Fin d) (Fin d) ℂ))
      ⟨CFC.sqrt (e.symm x).val, selfAdjoint.mem_iff.mpr hsa⟩
    exact h
  simp only [Function.comp_apply, proj, incl, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply]
  exact congrArg e hpart

end PosSemidefSqrt

/-! ### Generic Real-Analyticity and Smoothness of Semialgebraic Functions on `ℝ^n` -/

section GenericAnalyticity

private noncomputable def polyToMv {n : ℕ} (P : (MvPolynomial (Fin n) ℝ)[X]) :
    MvPolynomial (Fin n ⊕ Unit) ℝ :=
  P.eval₂ (MvPolynomial.rename (Sum.inl : Fin n → Fin n ⊕ Unit)).toRingHom
    (MvPolynomial.X (Sum.inr ()))

private lemma eval_polyToMv {n : ℕ} (P : (MvPolynomial (Fin n) ℝ)[X])
    (z : Fin n ⊕ Unit → ℝ) :
    MvPolynomial.eval z (polyToMv P) =
      (P.map (MvPolynomial.eval (z ∘ Sum.inl))).eval (z (Sum.inr ())) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [polyToMv, Polynomial.eval₂_add, map_add, Polynomial.map_add,
      Polynomial.eval_add] at ihp ihq ⊢
    rw [ihp, ihq]
  | monomial k a =>
    simp [polyToMv, MvPolynomial.eval_rename]

private lemma deriv_eval_polyToMv {n : ℕ} (P : (MvPolynomial (Fin n) ℝ)[X])
    (x : Fin n → ℝ) (y : ℝ) :
    deriv (fun t ↦ MvPolynomial.eval (Sum.elim x (fun _ : Unit ↦ t)) (polyToMv P)) y =
      (P.derivative.map (MvPolynomial.eval x)).eval y := by
  have hfun : (fun t ↦ MvPolynomial.eval (Sum.elim x (fun _ : Unit ↦ t)) (polyToMv P)) =
      fun t ↦ (P.map (MvPolynomial.eval x)).eval t := by
    ext t; rw [eval_polyToMv]; simp
  rw [hfun, Polynomial.deriv, Polynomial.derivative_map]

private lemma exists_open_poly_deriv_ne_zero {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {s U : Set (Fin n → ℝ)} (hf : IsSemialgebraicOn (fun x (_ : Unit) ↦ f x) s)
    (hUs : U ⊆ s) (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    ∃ (B₁ : Set (Fin n → ℝ)) (P : (MvPolynomial (Fin n) ℝ)[X]),
      IsOpen B₁ ∧ B₁.Nonempty ∧ IsSemialgebraic B₁ ∧ B₁ ⊆ U ∧
      (∀ x ∈ B₁, (P.map (MvPolynomial.eval x)).eval (f x) = 0) ∧
      (∀ x ∈ B₁, (P.derivative.map (MvPolynomial.eval x)).eval (f x) ≠ 0) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hU_ne
  obtain ⟨r, hr, hBU⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀
  let B : Set (Fin n → ℝ) := Metric.ball x₀ r
  have hfB : IsSemialgebraicOn (fun x (_ : Unit) ↦ f x) B :=
    hf.mono (isSemialgebraic_ball x₀ r) (hBU.trans hUs)
  let degPred : ℕ → Prop := fun d ↦
    ∃ W : Set (Fin n → ℝ), W ⊆ B ∧ IsOpen W ∧ W.Nonempty ∧
      ∃ P : (MvPolynomial (Fin n) ℝ)[X], P ≠ 0 ∧ P.natDegree = d ∧
        ∀ x ∈ W, (P.map (MvPolynomial.eval x)).eval (f x) = 0
  have hdeg_ex : ∃ d, degPred d := by
    obtain ⟨P, hP0, hPrel⟩ := hfB.exists_ne_zero_polynomial_relation
    exact ⟨P.natDegree, B, Subset.rfl, Metric.isOpen_ball, ⟨x₀, Metric.mem_ball_self hr⟩,
      P, hP0, rfl, hPrel⟩
  obtain ⟨W₀, hW₀B, hW₀_open, hW₀_ne, P, hP0, hPdeg, hPrel⟩ := Nat.find_spec hdeg_ex
  have hd_pos : 0 < P.natDegree := by
    by_contra h0
    have hP_eq : P = Polynomial.C (P.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos h0)
    have hc0_ne : P.coeff 0 ≠ 0 := fun hc0 ↦ hP0 (by rw [hP_eq, hc0, map_zero])
    obtain ⟨x, hxW, hx_ne⟩ :=
      ((P.coeff 0).dense_setOf_eval_ne_zero hc0_ne).inter_open_nonempty W₀ hW₀_open hW₀_ne
    have hval := hPrel x hxW
    rw [hP_eq, Polynomial.map_C, Polynomial.eval_C] at hval
    exact hx_ne hval
  have hP'0 : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr hd_pos.ne'
  have hP'deg : P.derivative.natDegree < Nat.find hdeg_ex :=
    hPdeg ▸ Polynomial.natDegree_derivative_lt hd_pos.ne'
  obtain ⟨x₁, hx₁⟩ := hW₀_ne
  obtain ⟨r₁, hr₁, hB₀W₀⟩ := Metric.isOpen_iff.mp hW₀_open x₁ hx₁
  let B₀ : Set (Fin n → ℝ) := Metric.ball x₁ r₁
  have hB₀_semi : IsSemialgebraic B₀ := isSemialgebraic_ball x₁ r₁
  have hfB₀ : IsSemialgebraicOn (fun x (_ : Unit) ↦ f x) B₀ :=
    hfB.mono hB₀_semi (hB₀W₀.trans hW₀B)
  let Z : Set (Fin n → ℝ) := {x ∈ B₀ | (P.derivative.map (MvPolynomial.eval x)).eval (f x) = 0}
  have hZ_semi : IsSemialgebraic Z := by
    have hpair : IsSemialgebraicOn (fun x : Fin n → ℝ ↦ Sum.elim x (fun _ : Unit ↦ f x)) B₀ :=
      (isSemialgebraicMap_id.isSemialgebraicOn hB₀_semi).sumElim hfB₀
    convert (hpair.eval_comp (fun _ : Unit ↦ polyToMv P.derivative)).isSemialgebraic_inter_setOf_eq
      (isSemialgebraicOn_const (fun _ : Unit ↦ (0 : ℝ)) hB₀_semi) using 1
    ext x
    simp only [Z, mem_ofPred_eq, mem_inter_iff, _root_.funext_iff, Unique.forall_iff]
    rw [eval_polyToMv]; simp
  have hZ_nwd : IsNowhereDense Z := hZ_semi.isNowhereDense_iff.mpr <| by
    by_contra hne
    exact Nat.find_min hdeg_ex hP'deg
      ⟨_root_.interior Z, interior_subset.trans (fun _ hx ↦ hW₀B (hB₀W₀ hx.1)),
        isOpen_interior, Set.ne_empty_iff_nonempty.mp hne, P.derivative, hP'0, rfl,
        fun _ hx ↦ (interior_subset hx).2⟩
  let B₁ : Set (Fin n → ℝ) := B₀ \ _root_.closure Z
  have hB₁_ne : B₁.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hne
    have hsub : B₀ ⊆ _root_.interior (_root_.closure Z) := by
      have hB₀_open : IsOpen B₀ := Metric.isOpen_ball
      simpa only [hB₀_open.interior_eq] using interior_mono hne
    rw [hZ_nwd] at hsub
    exact Set.Nonempty.ne_empty ⟨x₁, Metric.mem_ball_self hr₁⟩ (subset_empty_iff.mp hsub)
  refine ⟨B₁, P, Metric.isOpen_ball.sdiff isClosed_closure, hB₁_ne, hB₀_semi.sdiff hZ_semi.closure,
    sdiff_subset.trans (hB₀W₀.trans (hW₀B.trans hBU)),
    fun x hx ↦ hPrel x (hB₀W₀ hx.1), fun x hx h0 ↦ hx.2 (subset_closure ⟨hx.1, h0⟩)⟩

/-- **Generic real-analyticity of a semialgebraic function.** If `f : (Fin n → ℝ) → ℝ` is
semialgebraic on `s` and `U ⊆ s` is nonempty and open, then there exists a nonempty open subset
`V ⊆ U` on which `f` is pointwise Nash, real-analytic (`AnalyticOnNhd ℝ f V`), and `C^ω`
(`ContDiffOn ℝ ⊤ f V`). -/
theorem exists_open_subset_analyticOnNhd_of_isSemialgebraicOn {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} {s U : Set (Fin n → ℝ)}
    (hf : IsSemialgebraicOn (fun x (_ : Unit) ↦ f x) s)
    (hUs : U ⊆ s) (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    ∃ V : Set (Fin n → ℝ), IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
      (∀ x ∈ V, IsNashAt f x) ∧ AnalyticOnNhd ℝ f V ∧ ContDiffOn ℝ ⊤ f V := by
  classical
  obtain ⟨B₁, P, hB₁_open, hB₁_ne, hB₁_semi, hB₁_U, hPrel, hP'ne⟩ :=
    exists_open_poly_deriv_ne_zero hf hUs hU_open hU_ne
  have hfB₁ : IsSemialgebraicOn (fun x (_ : Unit) ↦ f x) B₁ := hf.mono hB₁_semi (hB₁_U.trans hUs)
  let G : Set (Fin (n + 1) → ℝ) := {y | Fin.tail y ∈ B₁ ∧ f (Fin.tail y) = y 0}
  have hG : IsSemialgebraic G := by
    convert hfB₁.graph.preimage_comp
      (Sum.elim Fin.succ (fun _ : Unit ↦ (0 : Fin (n + 1)))) using 1
    ext y
    rw [mem_preimage, mem_preimage_sumArrowEquivProdArrow_scalar_graphOn]
    rfl
  obtain ⟨𝒞, h𝒞, hG_cells⟩ := hG.exists_isCAD_subset_or_disjoint
  let ℰ : Set (Set (Fin (n + 1) → ℝ)) := {E ∈ 𝒞 | E ⊆ G}
  have hℰ_fin : ℰ.Finite := h𝒞.finite.subset (sep_subset _ _)
  have hB₁_eq : B₁ = ⋃ E ∈ ℰ, Fin.tail '' E := by
    refine Subset.antisymm (fun x hxB₁ ↦ ?_) (iUnion₂_subset fun E hE _ ⟨y, hyE, hyt⟩ ↦
      hyt ▸ (hE.2 hyE).1)
    have hyG : (Fin.cons (f x) x : Fin (n + 1) → ℝ) ∈ G := ⟨by simpa using hxB₁, by simp⟩
    rw [← h𝒞.sUnion_sep_subset hG_cells] at hyG
    obtain ⟨E, hE, hyE⟩ := hyG
    exact mem_iUnion₂.mpr ⟨E, hE, Fin.cons (f x) x, hyE, Fin.tail_cons _ _⟩
  have hex_cell : ∃ E ∈ ℰ, (_root_.interior (Fin.tail '' E)).Nonempty := by
    by_contra hall
    push Not at hall
    have := hℰ_fin.to_subtype
    have hB₁_nwd : IsNowhereDense B₁ := by
      rw [hB₁_eq, biUnion_eq_iUnion]
      exact IsNowhereDense.iUnion fun E ↦
        (h𝒞.image_tail.isSemialgebraic (mem_image_of_mem _ E.property.1)).isNowhereDense_iff.mpr
          (hall E.val E.property)
    have hsub : B₁ ⊆ _root_.interior (_root_.closure B₁) := by
      simpa only [hB₁_open.interior_eq] using
        interior_mono (subset_closure : B₁ ⊆ _root_.closure B₁)
    rw [hB₁_nwd] at hsub
    exact hB₁_ne.ne_empty (subset_empty_iff.mp hsub)
  obtain ⟨E, hE, hV_ne⟩ := hex_cell
  let V : Set (Fin n → ℝ) := _root_.interior (Fin.tail '' E)
  have hV_open : IsOpen V := isOpen_interior
  have hV_B₁ : V ⊆ B₁ := interior_subset.trans fun _ ⟨y, hyE, hyt⟩ ↦ hyt ▸ (hE.2 hyE).1
  obtain ⟨g, hg_cont, hgE⟩ := h𝒞.exists_continuous_cons_mem hE.1
  have hf_cont : ContinuousOn f V := by
    have hf_on : ContinuousOn f (Fin.tail '' E) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine hg_cont.congr fun x ↦ ?_
      have hxG := hE.2 (hgE x)
      simpa [G] using hxG.2.symm
    exact hf_on.mono interior_subset
  have hNash : ∀ x ∈ V, IsNashAt f x := fun x hxV ↦ by
    let F : (Fin n ⊕ Unit → ℝ) → ℝ := fun z ↦ MvPolynomial.eval z (polyToMv P)
    have hroot : ∀ᶠ y in 𝓝 x, F (Sum.elim y (fun _ : Unit ↦ f y)) = 0 := by
      filter_upwards [hV_open.mem_nhds hxV] with y hyV
      dsimp [F]; rw [eval_polyToMv]; simpa using hPrel y (hV_B₁ hyV)
    have hderiv : deriv (fun t ↦ F (Sum.elim x (fun _ : Unit ↦ t))) (f x) ≠ 0 := by
      dsimp [F]; rw [deriv_eval_polyToMv]; exact hP'ne x (hV_B₁ hxV)
    exact ((polyToMv P).isNashAt_eval (x := Sum.elim x (fun _ ↦ f x))).implicit
      (hf_cont.continuousAt (hV_open.mem_nhds hxV)) hroot hderiv
  have hAnalytic : AnalyticOnNhd ℝ f V := fun x hx ↦ (hNash x hx).analyticAt
  exact ⟨V, hV_open, hV_ne, hV_B₁.trans hB₁_U, hNash, hAnalytic,
    hAnalytic.contDiffOn hV_open.uniqueDiffOn⟩

/-- **Generic real-analyticity of a global semialgebraic function.** For every global scalar
semialgebraic function `f : (Fin n → ℝ) → ℝ` and every nonempty open `U ⊆ (Fin n → ℝ)`, there
exists a nonempty open `V ⊆ U` on which `f` is pointwise Nash, real-analytic, and `C^ω`. -/
theorem exists_open_subset_analyticOnNhd {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} (hf : IsSemialgebraicMap (fun x (_ : Unit) ↦ f x))
    {U : Set (Fin n → ℝ)} (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    ∃ V : Set (Fin n → ℝ), IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
      (∀ x ∈ V, IsNashAt f x) ∧ AnalyticOnNhd ℝ f V ∧ ContDiffOn ℝ ⊤ f V :=
  exists_open_subset_analyticOnNhd_of_isSemialgebraicOn (isSemialgebraicOn_univ.mpr hf)
    (subset_univ U) hU_open hU_ne

/-- **Generic simultaneous real-analyticity for a finite family on a common domain.** Given a
finite family `f : ι → (Fin n → ℝ) → ℝ` of scalar functions semialgebraic on `s` and a nonempty
open `U ⊆ s`, there exists a nonempty open `V ⊆ U` on which every `f i` is pointwise Nash,
real-analytic, and `C^ω`. -/
theorem exists_open_nonempty_forall_analyticOnNhd_of_isSemialgebraicOn
    {n : ℕ} {ι : Type*} [Finite ι]
    {f : ι → (Fin n → ℝ) → ℝ} {s U : Set (Fin n → ℝ)}
    (hf : ∀ i, IsSemialgebraicOn (fun x (_ : Unit) ↦ f i x) s)
    (hUs : U ⊆ s) (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    ∃ V : Set (Fin n → ℝ), IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
      ∀ i, (∀ x ∈ V, IsNashAt (f i) x) ∧ AnalyticOnNhd ℝ (f i) V ∧ ContDiffOn ℝ ⊤ (f i) V := by
  classical
  cases nonempty_fintype ι
  suffices ∀ t : Finset ι,
      ∃ V : Set (Fin n → ℝ), IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
        ∀ i ∈ t, (∀ x ∈ V, IsNashAt (f i) x) ∧ AnalyticOnNhd ℝ (f i) V ∧
          ContDiffOn ℝ ⊤ (f i) V by
    obtain ⟨V, hV_open, hV_ne, hVU, hreg⟩ := this Finset.univ
    exact ⟨V, hV_open, hV_ne, hVU, fun i ↦ hreg i (Finset.mem_univ i)⟩
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨U, hU_open, hU_ne, Subset.rfl, fun _ hi ↦ (Finset.notMem_empty _ hi).elim⟩
  | @insert a t _ ih =>
    obtain ⟨V₁, hV₁_open, hV₁_ne, hV₁U, hreg₁⟩ := ih
    obtain ⟨V, hV_open, hV_ne, hVV₁, haN, haA, haC⟩ :=
      exists_open_subset_analyticOnNhd_of_isSemialgebraicOn (hf a) (hV₁U.trans hUs) hV₁_open hV₁_ne
    refine ⟨V, hV_open, hV_ne, hVV₁.trans hV₁U, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hit
    · exact ⟨haN, haA, haC⟩
    · obtain ⟨hiN, hiA, hiC⟩ := hreg₁ i hit
      exact ⟨fun x hx ↦ hiN x (hVV₁ hx), hiA.mono hVV₁, hiC.mono hVV₁⟩

/-- **Generic simultaneous real-analyticity for a finite family.** For any finite family
`f : ι → (Fin n → ℝ) → ℝ` of global semialgebraic functions and any nonempty open
`U ⊆ (Fin n → ℝ)`, there exists a nonempty open `V ⊆ U` on which every `f i` is pointwise Nash,
real-analytic, and `C^ω`. -/
theorem exists_open_nonempty_forall_analyticOnNhd {n : ℕ} {ι : Type*} [Finite ι]
    {f : ι → (Fin n → ℝ) → ℝ} {U : Set (Fin n → ℝ)}
    (hf : ∀ i, IsSemialgebraicMap (fun x (_ : Unit) ↦ f i x))
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    ∃ V : Set (Fin n → ℝ), IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
      ∀ i, (∀ x ∈ V, IsNashAt (f i) x) ∧ AnalyticOnNhd ℝ (f i) V ∧ ContDiffOn ℝ ⊤ (f i) V :=
  exists_open_nonempty_forall_analyticOnNhd_of_isSemialgebraicOn
    (fun i ↦ isSemialgebraicOn_univ.mpr (hf i)) (subset_univ U) hU_open hU_ne

/-- **Generic real-analyticity on the linear span of finitely many semialgebraic functions.**
Given a finite set `S` of global semialgebraic scalar functions on `Fin n → ℝ` and a nonempty open
`U`, there exists a nonempty open `V ⊆ U` on which every `g ∈ Submodule.span ℝ S` is pointwise
Nash, real-analytic, and `C^ω`. -/
theorem exists_open_subset_analyticOnNhd_of_span_finite {n : ℕ}
    {S : Set ((Fin n → ℝ) → ℝ)} (hS_fin : S.Finite)
    (hS_semi : ∀ g ∈ S, IsSemialgebraicMap (fun x (_ : Unit) ↦ g x))
    {U : Set (Fin n → ℝ)} (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    ∃ V : Set (Fin n → ℝ), IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
      ∀ g ∈ Submodule.span ℝ S,
        (∀ x ∈ V, IsNashAt g x) ∧ AnalyticOnNhd ℝ g V ∧ ContDiffOn ℝ ⊤ g V := by
  have := hS_fin.to_subtype
  obtain ⟨V, hV_open, hV_ne, hVU, hreg⟩ :=
    exists_open_nonempty_forall_analyticOnNhd (f := fun g : S ↦ g.val)
      (fun g ↦ hS_semi g.val g.property) hU_open hU_ne
  refine ⟨V, hV_open, hV_ne, hVU, fun g hg ↦ ?_⟩
  have hNash : ∀ x ∈ V, IsNashAt g x :=
    Submodule.span_induction (fun b hb ↦ (hreg ⟨b, hb⟩).1)
      (fun x _ ↦ isNashAt_const 0)
      (fun _ _ _ _ hf₁ hf₂ x hx ↦ (hf₁ x hx).add (hf₂ x hx))
      (fun c _ _ hf₁ x hx ↦ (isNashAt_const c).mul (hf₁ x hx)) hg
  have hAnalytic : AnalyticOnNhd ℝ g V := fun x hx ↦ (hNash x hx).analyticAt
  exact ⟨hNash, hAnalytic, hAnalytic.contDiffOn hV_open.uniqueDiffOn⟩

/-- **Generic real-analyticity on a finite-dimensional subspace of semialgebraic functions.**
If `W : Submodule ℝ ((Fin n → ℝ) → ℝ)` is finite-dimensional and consists of semialgebraic
functions, then for every nonempty open `U ⊆ (Fin n → ℝ)` there exists a nonempty open `V ⊆ U` on
which every `g ∈ W` is pointwise Nash, real-analytic, and `C^ω`. -/
theorem exists_open_subset_analyticOnNhd_of_submodule_finite {n : ℕ}
    (W : Submodule ℝ ((Fin n → ℝ) → ℝ)) [Module.Finite ℝ W]
    (hW_semi : ∀ g ∈ W, IsSemialgebraicMap (fun x (_ : Unit) ↦ g x))
    {U : Set (Fin n → ℝ)} (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    ∃ V : Set (Fin n → ℝ), IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧
      ∀ g ∈ W, (∀ x ∈ V, IsNashAt g x) ∧ AnalyticOnNhd ℝ g V ∧ ContDiffOn ℝ ⊤ g V := by
  obtain ⟨S, hS⟩ := Module.Finite.iff_fg.mp ‹Module.Finite ℝ W›
  rw [← hS]
  exact exists_open_subset_analyticOnNhd_of_span_finite S.finite_toSet
    (fun g hg ↦ hW_semi g (hS ▸ Submodule.subset_span hg)) hU_open hU_ne

end GenericAnalyticity

/-! ### Nontrivial Witnesses -/

section Witnesses

/-- **Parabola section witness.** The parabola `{(x, y) | y ^ 2 = x}` in `Fin 1 ⊕ Fin 1 → ℝ` is
semialgebraic, projects onto the nonnegative ray `{x | 0 ≤ x 0}`, and admits a semialgebraic
section over `{x | 0 ≤ x 0}` by `RealAlgebraic.exists_section_isSemialgebraicOn`. -/
theorem exists_semialgebraic_section_parabola_witness :
    let S : Set (Fin 1 ⊕ Fin 1 → ℝ) := {z | z (.inr 0) ^ 2 = z (.inl 0)}
    IsSemialgebraic S ∧
      (fun z : Fin 1 ⊕ Fin 1 → ℝ ↦ z ∘ Sum.inl) '' S = {x : Fin 1 → ℝ | 0 ≤ x 0} ∧
      ∃ f : (Fin 1 → ℝ) → (Fin 1 → ℝ),
        IsSemialgebraicOn f {x : Fin 1 → ℝ | 0 ≤ x 0} ∧
        ∀ x : Fin 1 → ℝ, 0 ≤ x 0 → (f x 0) ^ 2 = x 0 := by
  let S : Set (Fin 1 ⊕ Fin 1 → ℝ) := {z | z (.inr 0) ^ 2 = z (.inl 0)}
  have hS : IsSemialgebraic S := by
    convert isSemialgebraic_eval_eq (MvPolynomial.X (.inr 0) ^ 2)
      (MvPolynomial.X (.inl 0) : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ) using 1
    ext z; simp [S]
  have hdom : (fun z : Fin 1 ⊕ Fin 1 → ℝ ↦ z ∘ Sum.inl) '' S = {x : Fin 1 → ℝ | 0 ≤ x 0} := by
    ext x
    simp only [S, mem_image, mem_ofPred_eq]
    refine ⟨fun ⟨z, hz, hzx⟩ ↦ ?_, fun hx ↦ ⟨Sum.elim x (fun _ ↦ Real.sqrt (x 0)), ?_, rfl⟩⟩
    · rw [← hzx]
      change 0 ≤ z (.inl 0)
      rw [← hz]
      exact sq_nonneg (z (.inr 0))
    · simpa using Real.sq_sqrt hx
  obtain ⟨f, hf_semi, hf_mem⟩ := exists_section_isSemialgebraicOn hS
  rw [hdom] at hf_semi hf_mem
  exact ⟨hS, hdom, f, hf_semi, fun x hx ↦ hf_mem x hx⟩

/-- **PSD square root witness at `d = 2`.** The non-diagonal complex Hermitian matrix
`A = [[5, 4i], [-4i, 5]]` is positive semidefinite with unique positive semidefinite square root
`Q = [[2, i], [-i, 2]]`, witnessing non-vacuity of
`RealAlgebraic.isSemialgebraic_posSemidef_complex` and
`RealAlgebraic.isSemialgebraicOn_psdSqrt_complex` at `d = 2`. -/
theorem psdSqrt_complex_two_witness :
    ∃ A Q : Matrix (Fin 2) (Fin 2) ℂ,
      A.PosSemidef ∧ Q.PosSemidef ∧ Q 0 1 = Complex.I ∧ Q * Q = A ∧ CFC.sqrt A = Q ∧
      complexMatToReal 2 A ∈
        complexMatToReal 2 '' {M : Matrix (Fin 2) (Fin 2) ℂ | M.PosSemidef} ∧
      IsSemialgebraicOn
        (fun a ↦ complexMatToReal 2 (CFC.sqrt ((complexMatToReal 2).symm a)))
        (complexMatToReal 2 '' {M : Matrix (Fin 2) (Fin 2) ℂ | M.PosSemidef}) := by
  let Q : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    if i = j then (2 : ℂ) else if i = 0 then Complex.I else -Complex.I
  let A : Matrix (Fin 2) (Fin 2) ℂ := Q * Q
  have hQ_herm : Q.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q]
  have hQ_psd : Q.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hQ_herm fun v ↦ ?_
    have hform : star v ⬝ᵥ Q.mulVec v =
        star (v 0 + Complex.I * v 1) * (v 0 + Complex.I * v 1) +
          star (v 0) * v 0 + star (v 1) * v 1 := by
      simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, Q, Matrix.of_apply,
        ↓reduceIte, zero_ne_one, one_ne_zero, star_add, star_mul', RCLike.star_def, Complex.conj_I]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hform]
    exact add_nonneg (add_nonneg (star_mul_self_nonneg _) (star_mul_self_nonneg _))
      (star_mul_self_nonneg _)
  have hA_psd : A.PosSemidef := by
    have hA_eq : A = Qᴴ * Q := by rw [hQ_herm.eq]
    rw [hA_eq]
    exact Matrix.posSemidef_conjTranspose_mul_self Q
  have hsqrt : CFC.sqrt A = Q := CFC.sqrt_unique rfl hQ_psd.nonneg
  exact ⟨A, Q, hA_psd, hQ_psd, by simp [Q], rfl, hsqrt,
    ⟨A, hA_psd, rfl⟩, isSemialgebraicOn_psdSqrt_complex 2⟩

/-- **Generic analyticity witness on `x ↦ |x 0|`.** The map `x ↦ |x 0|` on `Fin 1 → ℝ` is globally
semialgebraic and fails to be analytic at the origin `0`, yet admits a nonempty open subset
`V ⊆ Metric.ball 0 1` on which it is pointwise Nash, real-analytic, and `C^ω`. -/
theorem exists_open_subset_analyticOnNhd_abs_witness :
    IsSemialgebraicMap (fun (x : Fin 1 → ℝ) (_ : Unit) ↦ |x 0|) ∧
      ¬ AnalyticAt ℝ (fun x : Fin 1 → ℝ ↦ |x 0|) 0 ∧
      ∃ V : Set (Fin 1 → ℝ), IsOpen V ∧ V.Nonempty ∧ V ⊆ Metric.ball (0 : Fin 1 → ℝ) 1 ∧
        (∀ x ∈ V, IsNashAt (fun y : Fin 1 → ℝ ↦ |y 0|) x) ∧
        AnalyticOnNhd ℝ (fun y : Fin 1 → ℝ ↦ |y 0|) V ∧
        ContDiffOn ℝ ⊤ (fun y : Fin 1 → ℝ ↦ |y 0|) V := by
  have habs : IsSemialgebraicMap (fun (x : Fin 1 → ℝ) (_ : Unit) ↦ |x 0|) := by
    rw [← isSemialgebraicOn_univ]
    exact (isSemialgebraicOn_comp_equiv_iff
      ({ toFun := fun _ ↦ (0 : Fin 1), invFun := fun _ ↦ (),
         left_inv := fun _ ↦ rfl, right_inv := fun i ↦ (Fin.eq_zero i).symm } : Unit ≃ Fin 1)).mpr
      (isSemialgebraicOn_univ.mpr isSemialgebraicMap_abs_real)
  have hnot_ana : ¬ AnalyticAt ℝ (fun x : Fin 1 → ℝ ↦ |x 0|) 0 := by
    intro h
    let emb : ℝ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    have h1 : AnalyticAt ℝ (abs : ℝ → ℝ) 0 := h.comp_of_eq (emb.analyticAt 0) (by ext i; simp [emb])
    exact not_differentiableAt_abs_zero h1.differentiableAt
  exact ⟨habs, hnot_ana, exists_open_subset_analyticOnNhd habs Metric.isOpen_ball
    ⟨0, Metric.mem_ball_self zero_lt_one⟩⟩

end Witnesses

end RealAlgebraic
