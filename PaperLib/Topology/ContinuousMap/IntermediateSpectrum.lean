module

public import PaperLib.RingTheory.Ideal.ZZeroIdeal
public import PaperLib.Topology.Compactification.Poset
public import PaperLib.Topology.ContinuousMap.IntermediateRing

import PaperLib.Topology.Compactification.Realcompact

/-!
# Maximal Spectrum and Stone--Čech Compactification of Real Intermediate Rings

This module develops the structure space (maximal spectrum) $\mathrm{Max}(A)$ of an arbitrary real
intermediate ring $A \in \Sigma(X)$ ($C^*(X) \le A \le C(X, \mathbb{R})$):

1. **Gelfand ring property and Hausdorffness of $\mathrm{Max}(A)$**: every intermediate ring
   $A \in \Sigma(X)$ and the full ring $C(X, \mathbb{R})$ are Gelfand rings (`Ring.IsGelfandRing`),
   so `MaximalSpectrum A` and `MaximalSpectrum C(X, ℝ)` are compact Hausdorff spaces.
2. **Gillman--Jerison fixed-ideal theorem on compact spaces**: every proper ideal of
   $C(Y, \mathbb{R})$ on a compact space $Y$ is fixed, every maximal ideal of $C(Y, \mathbb{R})$ is
   the kernel of point evaluation at a (unique, when $Y$ is Hausdorff) point of $Y$, and every
   prime ideal of $C(Y, \mathbb{R})$ on a compact Hausdorff space $Y$ vanishes at a unique point of
   $Y$.
3. **The compactification $(\eta_A, \mathrm{Max}(A))$**: the fixed-maximal-ideal map
   $\eta_A \colon X \to \mathrm{Max}(A)$, $x \mapsto M_x^A$, is continuous with dense range for
   every topological space $X$, is an inducing map for completely regular $X$, and is a Hausdorff
   compactification (`TopologicalSpace.IsHausdorffCompactification`) for Tychonoff
   ($T_{3\frac{1}{2}}$) spaces $X$.
4. **Universal extension property and equivalence with $\beta X$**: every continuous map
   $f \colon X \to Y$ into a compact Hausdorff space $Y$ extends uniquely to a continuous map
   $\mathrm{Max}(A) \to Y$ along $\eta_A$ (Redlin--Watson / Plank); consequently $\mathrm{Max}(A)$
   is canonically homeomorphic to `StoneCech X` via
   `ContinuousMap.maximalSpectrumHomeomorphStoneCech`, and the bundled compactification
   `ContinuousMap.maximalSpectrumCompactification A` is equivalent to
   `TopologicalSpace.HausdorffCompactification.stoneCech X`.

## Main declarations

- `ContinuousMap.IsIntermediateRing.instIsGelfandRing`,
  `ContinuousMap.instIsGelfandRingReal`,
  `ContinuousMap.IsIntermediateRing.instT2SpaceMaximalSpectrum`,
  `ContinuousMap.instT2SpaceMaximalSpectrumReal`: Gelfand ring and Hausdorff maximal spectrum
  instances for $A \in \Sigma(X)$ and $C(X, \mathbb{R})$.
- `ContinuousMap.isFixedIdeal_of_compactSpace`,
  `ContinuousMap.exists_eq_ker_eval_of_isMaximal_of_compactSpace`,
  `ContinuousMap.existsUnique_eq_ker_eval_of_isMaximal_of_compactSpace`,
  `ContinuousMap.existsUnique_forall_apply_eq_zero_of_isPrime_of_compactSpace`: Gillman--Jerison
  fixed-ideal theorem and prime-ideal vanishing uniqueness on compact (Hausdorff) spaces.
- `ContinuousMap.fixedMaximalMap`, `ContinuousMap.continuous_fixedMaximalMap`,
  `ContinuousMap.denseRange_fixedMaximalMap`, `ContinuousMap.isInducing_fixedMaximalMap`,
  `ContinuousMap.injective_fixedMaximalMap`, `ContinuousMap.isEmbedding_fixedMaximalMap`,
  `ContinuousMap.isHausdorffCompactification_fixedMaximalMap`,
  `ContinuousMap.maximalSpectrumCompactification`: the compactification $(\eta_A, \mathrm{Max}(A))$.
- `ContinuousMap.IsIntermediateRing.compRingHom`,
  `ContinuousMap.IsIntermediateRing.extendMaximalSpectrum`,
  `ContinuousMap.IsIntermediateRing.existsUnique_continuous_comp_fixedMaximalMap_eq`: universal
  extension property of $(\eta_A, \mathrm{Max}(A))$ for compact Hausdorff targets.
- `ContinuousMap.maximalSpectrumHomeomorphStoneCech`,
  `ContinuousMap.apply_maximalSpectrumHomeomorphStoneCech_eq_zero`,
  `ContinuousMap.boundedSubring_stoneCech_apply_eq_zero_of_mem`,
  `ContinuousMap.mem_asIdeal_boundedSubring_iff_stoneCech_apply_eq_zero`,
  `ContinuousMap.maximalSpectrumCompactificationEquivStoneCech`,
  `ContinuousMap.mk_maximalSpectrumCompactification_eq_top`,
  `ContinuousMap.maximalSpectrumHomeomorph`: equivalence with `StoneCech X` and Stone--Čech
  evaluation bridge.
- `ContinuousMap.maximalSpectrum_boundedSubring_real_nontrivial`,
  `ContinuousMap.exists_notMem_range_fixedMaximalMap_boundedSubring_real`,
  `ContinuousMap.maximalSpectrum_boundedSubring_fin_two_nontrivial`,
  `ContinuousMap.surjective_fixedMaximalMap_fin_two`: `[Nontrivial]` witnesses on $\mathbb{R}$ and
  `Fin 2`.

## References

* Amrita Acharyya, Sudip Kumar Acharyya, Sagarmoy Bag, Joshua Sack, *Intermediate rings of
  complex-valued continuous functions*, arXiv:2001.09659 (2020) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped BoundedContinuousFunction

namespace ContinuousMap

universe u v

/-! ### 1. Gelfand ring property and Hausdorff maximal spectrum of intermediate rings -/

section GelfandProperty

variable {X : Type*} [TopologicalSpace X]

/-- Every intermediate ring $A \in \Sigma(X)$ is a Gelfand ring: each prime ideal of $A$ is
contained in a unique maximal ideal of $A$. -/
instance IsIntermediateRing.instIsGelfandRing (A : Subring C(X, ℝ)) [IsIntermediateRing A] :
    Ring.IsGelfandRing A where
  unique_maximal_of_isPrime := by
    intro P M₁ M₂ hP hM₁ hM₂ hPM₁ hPM₂
    by_contra hne
    have : M₁.IsMaximal := hM₁
    have : M₂.IsMaximal := hM₂
    have hcop : IsCoprime M₁ M₂ := Ideal.isCoprime_of_isMaximal hne
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hcop.sup_eq.symm ▸ Submodule.mem_top :
      (1 : A) ∈ M₁ ⊔ M₂)
    let u : A := (|a| - |b|) ⊔ 0
    let v : A := (|b| - |a|) ⊔ 0
    have huv : u * v = 0 := by
      ext x
      change max (|a.val x| - |b.val x|) 0 * max (|b.val x| - |a.val x|) 0 = 0
      rcases le_total |a.val x| |b.val x| with h | h
      · have : |a.val x| - |b.val x| ≤ 0 := sub_nonpos.mpr h
        simp [max_eq_right this]
      · have : |b.val x| - |a.val x| ≤ 0 := sub_nonpos.mpr h
        simp [max_eq_right this]
    have hmem : u ∈ P ∨ v ∈ P := hP.mem_or_mem (huv ▸ P.zero_mem)
    rcases hmem with huP | hvP
    · have huM₂ : u ∈ M₂ := hPM₂ huP
      have hM₂_ac : M₂.IsAbsolutelyConvex := IsIntermediateRing.isAbsolutelyConvex_of_isMaximal hM₂
      have hsum : u + |b| ∈ M₂ := M₂.add_mem huM₂ (hM₂_ac.abs_mem hb)
      have ha_le : |a| ≤ |u + (|b|)| := fun x ↦ by
        change |a.val x| ≤ |max (|a.val x| - |b.val x|) 0 + (|b.val x|)|
        have hpos : 0 ≤ max (|a.val x| - |b.val x|) 0 + |b.val x| :=
          add_nonneg (le_max_right _ _) (abs_nonneg _)
        rw [abs_of_nonneg hpos]
        linarith [le_max_left (|a.val x| - |b.val x|) 0]
      have haM₂ : a ∈ M₂ := hM₂_ac ha_le hsum
      have h1M₂ : (1 : A) ∈ M₂ := hab ▸ M₂.add_mem haM₂ hb
      exact hM₂.ne_top (Ideal.eq_top_of_isUnit_mem M₂ h1M₂ isUnit_one)
    · have hvM₁ : v ∈ M₁ := hPM₁ hvP
      have hM₁_ac : M₁.IsAbsolutelyConvex := IsIntermediateRing.isAbsolutelyConvex_of_isMaximal hM₁
      have hsum : v + |a| ∈ M₁ := M₁.add_mem hvM₁ (hM₁_ac.abs_mem ha)
      have hb_le : |b| ≤ |v + (|a|)| := fun x ↦ by
        change |b.val x| ≤ |max (|b.val x| - |a.val x|) 0 + (|a.val x|)|
        have hpos : 0 ≤ max (|b.val x| - |a.val x|) 0 + |a.val x| :=
          add_nonneg (le_max_right _ _) (abs_nonneg _)
        rw [abs_of_nonneg hpos]
        linarith [le_max_left (|b.val x| - |a.val x|) 0]
      have hbM₁ : b ∈ M₁ := hM₁_ac hb_le hsum
      have h1M₁ : (1 : A) ∈ M₁ := hab ▸ M₁.add_mem ha hbM₁
      exact hM₁.ne_top (Ideal.eq_top_of_isUnit_mem M₁ h1M₁ isUnit_one)

variable (X) in
/-- For every topological space $X$, the full ring $C(X, \mathbb{R})$ is a Gelfand ring. -/
instance instIsGelfandRingReal : Ring.IsGelfandRing C(X, ℝ) :=
  (RingEquiv.isGelfandRing_iff (Subring.topEquiv (R := C(X, ℝ)))).mp inferInstance

/-- The maximal spectrum `MaximalSpectrum A` of every intermediate ring $A \in \Sigma(X)$ is
Hausdorff (`T2Space`). -/
instance IsIntermediateRing.instT2SpaceMaximalSpectrum (A : Subring C(X, ℝ))
    [IsIntermediateRing A] : T2Space (MaximalSpectrum A) :=
  MaximalSpectrum.t2Space_of_isGelfandRing A

variable (X) in
/-- The maximal spectrum `MaximalSpectrum C(X, ℝ)` is Hausdorff (`T2Space`). -/
instance instT2SpaceMaximalSpectrumReal : T2Space (MaximalSpectrum C(X, ℝ)) :=
  MaximalSpectrum.t2Space_of_isGelfandRing C(X, ℝ)

end GelfandProperty

/-! ### 2. Gillman--Jerison fixed-ideal theorem on compact spaces -/

section CompactFixedIdeals

variable {Y : Type*} [TopologicalSpace Y]

/-- For every point $y \in Y$, the kernel of point evaluation $\mathrm{ev}_y \colon C(Y, \mathbb{R})
\to \mathbb{R}$ is a maximal ideal of $C(Y, \mathbb{R})$. -/
theorem isMaximal_ker_eval (y : Y) :
    (RingHom.ker ((ContinuousMap.evalAlgHom ℝ ℝ y).toRingHom)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun r ↦ ⟨ContinuousMap.const Y r, rfl⟩

/-- **Gillman--Jerison fixed-ideal theorem**: on a compact space $Y$, every proper ideal $I$ of
$C(Y, \mathbb{R})$ has a common zero in $Y$. -/
theorem isFixedIdeal_of_compactSpace [CompactSpace Y] {I : Ideal C(Y, ℝ)} (hI : I ≠ ⊤) :
    (⋂ g ∈ I, g.zeroSet).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hdisj : Disjoint (Set.univ : Set Y) (⋂ g : I, g.val.zeroSet) := by
    rw [Set.disjoint_iff_inter_eq_empty, Set.univ_inter, ← hne]
    ext y
    simp
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subfamily_closed (fun g : I ↦ g.val.zeroSet)
    (fun g ↦ g.val.isClosed_zeroSet) hdisj
  let h : C(Y, ℝ) := ∑ g ∈ s, g.val * g.val
  have hh_mem : h ∈ I := I.sum_mem fun g _ ↦ I.mul_mem_left g.val g.property
  have hh_pos : ∀ y : Y, 0 < h y := fun y ↦ by
    have hy_not : y ∉ ⋂ g ∈ s, g.val.zeroSet := fun hy ↦ Set.disjoint_left.mp hs (Set.mem_univ y) hy
    rw [Set.mem_iInter₂] at hy_not
    push Not at hy_not
    obtain ⟨g, hgs, hgy⟩ := hy_not
    have hg_pos : 0 < g.val y * g.val y := mul_self_pos.mpr hgy
    have hsum_apply : h y = ∑ f ∈ s, f.val y * f.val y := by
      simp [h, sum_apply, mul_apply]
    rw [hsum_apply]
    exact lt_of_lt_of_le hg_pos (Finset.single_le_sum (fun f _ ↦ mul_self_nonneg (f.val y)) hgs)
  let hInv : C(Y, ℝ) := ⟨fun y ↦ (h y)⁻¹, h.continuous.inv₀ fun y ↦ (hh_pos y).ne'⟩
  have hmul : hInv * h = 1 := by
    ext y
    exact inv_mul_cancel₀ (hh_pos y).ne'
  have h1 : (1 : C(Y, ℝ)) ∈ I := hmul ▸ I.mul_mem_left hInv hh_mem
  exact hI (Ideal.eq_top_of_isUnit_mem I h1 isUnit_one)

/-- On a compact space $Y$, every maximal ideal of $C(Y, \mathbb{R})$ is the kernel of evaluation
at some point $y \in Y$. -/
theorem exists_eq_ker_eval_of_isMaximal_of_compactSpace [CompactSpace Y] (M : Ideal C(Y, ℝ))
    [hM : M.IsMaximal] :
    ∃ y : Y, M = RingHom.ker ((ContinuousMap.evalAlgHom ℝ ℝ y).toRingHom) := by
  obtain ⟨y, hy⟩ := isFixedIdeal_of_compactSpace hM.ne_top
  refine ⟨y, hM.eq_of_le (isMaximal_ker_eval y).ne_top fun g hg ↦ ?_⟩
  exact Set.mem_iInter₂.mp hy g hg

private lemma eq_of_ker_eval_eq_of_compact_t2 [CompactSpace Y] [T2Space Y] {y₁ y₂ : Y}
    (heq : RingHom.ker ((ContinuousMap.evalAlgHom ℝ ℝ y₁).toRingHom) =
      RingHom.ker ((ContinuousMap.evalAlgHom ℝ ℝ y₂).toRingHom)) : y₁ = y₂ := by
  by_contra hne
  have : NormalSpace Y := NormalSpace.of_compactSpace_r1Space
  obtain ⟨g, hg0, hg1, _⟩ := exists_continuous_zero_one_of_isClosed isClosed_singleton
    isClosed_singleton (Set.disjoint_singleton.mpr hne)
  have hg_mem₁ : g ∈ RingHom.ker ((ContinuousMap.evalAlgHom ℝ ℝ y₁).toRingHom) :=
    hg0 (Set.mem_singleton y₁)
  have hg_mem₂ : g ∈ RingHom.ker ((ContinuousMap.evalAlgHom ℝ ℝ y₂).toRingHom) := heq ▸ hg_mem₁
  have h1 : g y₂ = 1 := hg1 (Set.mem_singleton y₂)
  have h0 : g y₂ = 0 := hg_mem₂
  exact one_ne_zero (h1.symm.trans h0)

/-- On a compact Hausdorff space $Y$, every maximal ideal of $C(Y, \mathbb{R})$ is the kernel of
evaluation at a unique point $y \in Y$. -/
theorem existsUnique_eq_ker_eval_of_isMaximal_of_compactSpace [CompactSpace Y] [T2Space Y]
    (M : Ideal C(Y, ℝ)) [M.IsMaximal] :
    ∃! y : Y, M = RingHom.ker ((ContinuousMap.evalAlgHom ℝ ℝ y).toRingHom) := by
  obtain ⟨y, hy⟩ := exists_eq_ker_eval_of_isMaximal_of_compactSpace M
  exact ⟨y, hy, fun y' hy' ↦ eq_of_ker_eval_eq_of_compact_t2 (hy'.symm.trans hy)⟩

/-- On a compact Hausdorff space $Y$, every prime ideal $Q$ of $C(Y, \mathbb{R})$ vanishes at a
unique point $y \in Y$. -/
theorem existsUnique_forall_apply_eq_zero_of_isPrime_of_compactSpace [CompactSpace Y] [T2Space Y]
    {Q : Ideal C(Y, ℝ)} (hQ : Q.IsPrime) : ∃! y : Y, ∀ g ∈ Q, g y = 0 := by
  obtain ⟨y, hy⟩ := isFixedIdeal_of_compactSpace hQ.ne_top
  refine ⟨y, fun g hg ↦ Set.mem_iInter₂.mp hy g hg, fun y' hy' ↦ ?_⟩
  have hle₁ : Q ≤ RingHom.ker ((ContinuousMap.evalAlgHom ℝ ℝ y').toRingHom) := fun g hg ↦ hy' g hg
  have hle₂ : Q ≤ RingHom.ker ((ContinuousMap.evalAlgHom ℝ ℝ y).toRingHom) :=
    fun g hg ↦ Set.mem_iInter₂.mp hy g hg
  have heq : RingHom.ker ((ContinuousMap.evalAlgHom ℝ ℝ y').toRingHom) =
      RingHom.ker ((ContinuousMap.evalAlgHom ℝ ℝ y).toRingHom) :=
    Ring.IsGelfandRing.unique_maximal_of_isPrime hQ (isMaximal_ker_eval y') (isMaximal_ker_eval y)
      hle₁ hle₂
  exact eq_of_ker_eval_eq_of_compact_t2 heq

end CompactFixedIdeals

/-! ### 3. The fixed-maximal-ideal map and compactification $(\eta_A, \mathrm{Max}(A))$ -/

section FixedMaximalMap

variable {X : Type u} [TopologicalSpace X] (A : Subring C(X, ℝ)) [IsIntermediateRing A]

/-- The canonical map $\eta_A \colon X \to \mathrm{Max}(A)$ sending $x \in X$ to the fixed maximal
ideal $M_x^A = \{f \in A \mid f(x) = 0\}$. -/
def fixedMaximalMap : X → MaximalSpectrum A :=
  fun x ↦ ⟨fixedMaximalIdeal A x, isMaximal_fixedMaximalIdeal A x⟩

/-- Definitional unfolding of `ContinuousMap.fixedMaximalMap`. -/
lemma fixedMaximalMap_def (x : X) :
    fixedMaximalMap A x = ⟨fixedMaximalIdeal A x, isMaximal_fixedMaximalIdeal A x⟩ :=
  rfl

/-- The underlying ideal of `fixedMaximalMap A x` is `fixedMaximalIdeal A x`. -/
@[simp, grind =]
theorem fixedMaximalMap_asIdeal (x : X) :
    (fixedMaximalMap A x).asIdeal = fixedMaximalIdeal A x :=
  rfl

/-- Preimage of a basic open `MaximalSpectrum.basicOpen f` under `fixedMaximalMap A` is the
cozero set $\{x \in X \mid f(x) \neq 0\}$. -/
@[simp]
theorem preimage_fixedMaximalMap_basicOpen (f : A) :
    fixedMaximalMap A ⁻¹' (MaximalSpectrum.basicOpen f : Set (MaximalSpectrum A)) =
      {x : X | f.val x ≠ 0} := by
  ext x
  simp [MaximalSpectrum.mem_basicOpen, fixedMaximalMap_asIdeal, mem_fixedMaximalIdeal_iff]

/-- Preimage of a principal closed set `MaximalSpectrum.zeroLocus {f}` under `fixedMaximalMap A`
is the zero set $Z(f)$. -/
@[simp]
theorem preimage_fixedMaximalMap_zeroLocus_singleton (f : A) :
    fixedMaximalMap A ⁻¹' MaximalSpectrum.zeroLocus {f} = f.val.zeroSet := by
  ext x
  simp [MaximalSpectrum.mem_zeroLocus, fixedMaximalMap_asIdeal, mem_fixedMaximalIdeal_iff]

/-- The fixed-maximal-ideal map $\eta_A \colon X \to \mathrm{Max}(A)$ is continuous. -/
@[continuity, fun_prop]
theorem continuous_fixedMaximalMap : Continuous (fixedMaximalMap A) := by
  rw [MaximalSpectrum.isTopologicalBasis_basic_opens.continuous_iff]
  rintro _ ⟨f, rfl⟩
  rw [preimage_fixedMaximalMap_basicOpen]
  exact isOpen_ne.preimage f.val.continuous

/-- The vanishing ideal of `Set.range (fixedMaximalMap A)` is `⊥`. -/
theorem vanishingIdeal_range_fixedMaximalMap :
    MaximalSpectrum.vanishingIdeal (Set.range (fixedMaximalMap A)) = ⊥ := by
  ext f
  simp only [MaximalSpectrum.mem_vanishingIdeal, Set.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff, fixedMaximalMap_asIdeal, mem_fixedMaximalIdeal_iff, Ideal.mem_bot,
    Subtype.ext_iff, Subring.coe_zero, ContinuousMap.ext_iff, zero_apply]

/-- The range of `fixedMaximalMap A` is dense in `MaximalSpectrum A`. -/
theorem denseRange_fixedMaximalMap : DenseRange (fixedMaximalMap A) := by
  rw [denseRange_iff_closure_range, ← MaximalSpectrum.zeroLocus_vanishingIdeal_eq_closure,
    vanishingIdeal_range_fixedMaximalMap]
  exact Set.eq_univ_of_forall fun m ↦ by simp [MaximalSpectrum.mem_zeroLocus]

/-- On a completely regular space $X$, `fixedMaximalMap A` is topologically inducing. -/
theorem isInducing_fixedMaximalMap [CompletelyRegularSpace X] :
    IsInducing (fixedMaximalMap A) := by
  rw [isInducing_iff_nhds]
  intro x
  refine le_antisymm (continuous_fixedMaximalMap A).continuousAt.tendsto.le_comap
    (le_nhds_iff.mpr fun U hxU hUo ↦ ?_)
  obtain ⟨f, hf_bdd, hfx, _, hf_zero⟩ := exists_mem_eq_one_cozeroSet_subset hUo hxU
  let fA : A := ⟨f, IsIntermediateRing.boundedSubring_le hf_bdd⟩
  refine mem_comap.mpr ⟨(MaximalSpectrum.basicOpen fA : Set (MaximalSpectrum A)),
    (MaximalSpectrum.basicOpen fA).isOpen.mem_nhds ?_, fun y hy ↦ ?_⟩
  · rw [SetLike.mem_coe, MaximalSpectrum.mem_basicOpen, fixedMaximalMap_asIdeal,
      mem_fixedMaximalIdeal_iff]
    change f x ≠ 0
    rw [hfx]
    exact one_ne_zero
  · rw [preimage_fixedMaximalMap_basicOpen] at hy
    by_contra hyU
    exact hy (hf_zero y hyU)

/-- On a Tychonoff ($T_{3\frac{1}{2}}$) space $X$, `fixedMaximalMap A` is injective. -/
theorem injective_fixedMaximalMap [T35Space X] : Function.Injective (fixedMaximalMap A) :=
  (isInducing_fixedMaximalMap A).injective

/-- On a Tychonoff ($T_{3\frac{1}{2}}$) space $X$, `fixedMaximalMap A` is a topological
embedding. -/
theorem isEmbedding_fixedMaximalMap [T35Space X] : IsEmbedding (fixedMaximalMap A) :=
  (isInducing_fixedMaximalMap A).isEmbedding

/-- On a Tychonoff ($T_{3\frac{1}{2}}$) space $X$, `fixedMaximalMap A` is a dense topological
embedding. -/
theorem isDenseEmbedding_fixedMaximalMap [T35Space X] : IsDenseEmbedding (fixedMaximalMap A) :=
  { isEmbedding_fixedMaximalMap A with dense := denseRange_fixedMaximalMap A }

/-- On a Tychonoff ($T_{3\frac{1}{2}}$) space $X$, $(\eta_A, \mathrm{Max}(A))$ is a Hausdorff
compactification of $X$. -/
theorem isHausdorffCompactification_fixedMaximalMap [T35Space X] :
    TopologicalSpace.IsHausdorffCompactification (fixedMaximalMap A) :=
  ⟨inferInstance, inferInstance, isDenseEmbedding_fixedMaximalMap A⟩

/-- The structure-space compactification $(\eta_A, \mathrm{Max}(A))$ of a Tychonoff space $X$
packaged as a bundled `TopologicalSpace.HausdorffCompactification X`. -/
def maximalSpectrumCompactification [T35Space X] : TopologicalSpace.HausdorffCompactification X :=
  TopologicalSpace.HausdorffCompactification.ofIsHausdorffCompactification
    (isHausdorffCompactification_fixedMaximalMap A)

/-- Definitional unfolding of `ContinuousMap.maximalSpectrumCompactification`. -/
lemma maximalSpectrumCompactification_def [T35Space X] :
    maximalSpectrumCompactification A =
      TopologicalSpace.HausdorffCompactification.ofIsHausdorffCompactification
        (isHausdorffCompactification_fixedMaximalMap A) :=
  rfl

/-- The canonical embedding of `maximalSpectrumCompactification A` is `fixedMaximalMap A`. -/
@[simp]
theorem emb_maximalSpectrumCompactification [T35Space X] :
    (maximalSpectrumCompactification A).emb = fixedMaximalMap A :=
  rfl

end FixedMaximalMap

/-! ### 4. Universal extension property and topological equivalence with `StoneCech X` -/

section UniversalExtension

namespace IsIntermediateRing

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  (A : Subring C(X, ℝ)) [IsIntermediateRing A]

/-- Pullback ring homomorphism $C(Y, \mathbb{R}) \to A$, $g \mapsto g \circ f$, for a continuous
map $f \colon X \to Y$ into a compact space $Y$. Because $Y$ is compact, every $g \circ f$ is
bounded and hence lies in $C^*(X) \le A$. -/
def compRingHom [CompactSpace Y] (f : C(X, Y)) : C(Y, ℝ) →+* A where
  toFun g :=
    ⟨g.comp f, mem_of_isBounded_range <|
      (isCompact_univ.image g.continuous).isBounded.subset fun _ ⟨x, hx⟩ ↦
        ⟨f x, Set.mem_univ _, hx⟩⟩
  map_one' := Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)
  map_mul' _ _ := Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)
  map_zero' := Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)
  map_add' _ _ := Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)

/-- Definitional unfolding of `ContinuousMap.IsIntermediateRing.compRingHom`. -/
lemma compRingHom_def [CompactSpace Y] (f : C(X, Y)) (g : C(Y, ℝ)) :
    compRingHom A f g =
      ⟨g.comp f, mem_of_isBounded_range <|
        (isCompact_univ.image g.continuous).isBounded.subset fun _ ⟨x, hx⟩ ↦
          ⟨f x, Set.mem_univ _, hx⟩⟩ :=
  rfl

/-- Coercion to $C(X, \mathbb{R})$ of `compRingHom A f g`. -/
@[simp, grind =]
theorem coe_compRingHom_apply [CompactSpace Y] (f : C(X, Y)) (g : C(Y, ℝ)) :
    (compRingHom A f g : C(X, ℝ)) = g.comp f :=
  rfl

section CompactHausdorffTarget

variable [CompactSpace Y] [T2Space Y]

/-- The canonical continuous extension $f^{\beta_A} \colon \mathrm{Max}(A) \to Y$ of a continuous
map $f \colon X \to Y$ into a compact Hausdorff space $Y$, sending each $M \in \mathrm{Max}(A)$ to
the unique common zero of the prime pullback ideal
$\{g \in C(Y, \mathbb{R}) \mid g \circ f \in M\}$. -/
noncomputable def extendMaximalSpectrum (f : C(X, Y)) : C(MaximalSpectrum A, Y) where
  toFun M :=
    (existsUnique_forall_apply_eq_zero_of_isPrime_of_compactSpace
      (M.isMaximal.isPrime.comap (compRingHom A f))).choose
  continuous_toFun := by
    have : NormalSpace Y := NormalSpace.of_compactSpace_r1Space
    let extFun : MaximalSpectrum A → Y := fun M ↦
      (existsUnique_forall_apply_eq_zero_of_isPrime_of_compactSpace
        (M.isMaximal.isPrime.comap (compRingHom A f))).choose
    have hext_spec : ∀ (M : MaximalSpectrum A) (g : C(Y, ℝ)),
        compRingHom A f g ∈ M.asIdeal → g (extFun M) = 0 := fun M g hg ↦
      (existsUnique_forall_apply_eq_zero_of_isPrime_of_compactSpace
        (M.isMaximal.isPrime.comap (compRingHom A f))).choose_spec.1 g hg
    change Continuous extFun
    rw [continuous_iff_continuousAt]
    intro M
    rw [ContinuousAt, tendsto_nhds]
    intro W hWo hyW
    obtain ⟨Z₂, hZ₂_mem, hZ₂_nhds, hZ₂_sub⟩ :=
      TopologicalSpace.exists_zeroSet_mem_nhds_subset_of_isOpen hWo hyW
    obtain ⟨g₂, rfl⟩ := TopologicalSpace.mem_zeroSets_iff.mp hZ₂_mem
    obtain ⟨V, hV_sub, hVo, hyV⟩ := mem_nhds_iff.mp hZ₂_nhds
    obtain ⟨U₁, hU₁_mem, hyU₁, hU₁_sub⟩ :=
      TopologicalSpace.exists_cozeroSet_mem_subset_of_isOpen hVo hyV
    obtain ⟨g₁, rfl⟩ := TopologicalSpace.mem_cozeroSets_iff.mp hU₁_mem
    have hmul : g₁ * g₂ = 0 := by
      ext z
      change g₁ z * g₂ z = 0
      by_cases h1 : g₁ z = 0
      · simp [h1]
      · have hz : z ∈ g₂.zeroSet := hV_sub (hU₁_sub h1)
        have h2 : g₂ z = 0 := hz
        simp [h2]
    have hM_mem :
        M ∈ (MaximalSpectrum.basicOpen (compRingHom A f g₁) : Set (MaximalSpectrum A)) :=
      SetLike.mem_coe.mpr <|
        (MaximalSpectrum.mem_basicOpen _ _).mpr fun hg₁M ↦ hyU₁ (hext_spec M g₁ hg₁M)
    refine Filter.mem_of_superset
      ((MaximalSpectrum.basicOpen (compRingHom A f g₁)).isOpen.mem_nhds hM_mem) fun N hN ↦ ?_
    have hprod : compRingHom A f g₁ * compRingHom A f g₂ ∈ N.asIdeal := by
      rw [← map_mul, hmul, map_zero]
      exact N.asIdeal.zero_mem
    have hg₂N : compRingHom A f g₂ ∈ N.asIdeal :=
      (N.isMaximal.isPrime.mem_or_mem hprod).resolve_left
        ((MaximalSpectrum.mem_basicOpen _ _).mp (SetLike.mem_coe.mp hN))
    exact hZ₂_sub (hext_spec N g₂ hg₂N)

/-- For any $g \in C(Y, \mathbb{R})$ with $g \circ f \in M$, the extension
`extendMaximalSpectrum A f M` is a zero of $g$. -/
theorem extendMaximalSpectrum_apply_eq_zero (f : C(X, Y)) (M : MaximalSpectrum A) {g : C(Y, ℝ)}
    (hg : compRingHom A f g ∈ M.asIdeal) : g (extendMaximalSpectrum A f M) = 0 :=
  (existsUnique_forall_apply_eq_zero_of_isPrime_of_compactSpace
    (M.isMaximal.isPrime.comap (compRingHom A f))).choose_spec.1 g hg

/-- Uniqueness characterization of `extendMaximalSpectrum A f M`: it is the unique point $y \in Y$
at which every $g \in C(Y, \mathbb{R})$ with $g \circ f \in M$ vanishes. -/
theorem eq_extendMaximalSpectrum_of_forall_apply_eq_zero (f : C(X, Y)) (M : MaximalSpectrum A)
    {y : Y} (hy : ∀ g : C(Y, ℝ), compRingHom A f g ∈ M.asIdeal → g y = 0) :
    y = extendMaximalSpectrum A f M :=
  (existsUnique_forall_apply_eq_zero_of_isPrime_of_compactSpace
    (M.isMaximal.isPrime.comap (compRingHom A f))).choose_spec.2 y hy

/-- `extendMaximalSpectrum A f` extends $f$ along `fixedMaximalMap A`. -/
@[simp, grind =]
theorem extendMaximalSpectrum_fixedMaximalMap (f : C(X, Y)) (x : X) :
    extendMaximalSpectrum A f (fixedMaximalMap A x) = f x :=
  (eq_extendMaximalSpectrum_of_forall_apply_eq_zero A f (fixedMaximalMap A x) fun _ hg ↦ hg).symm

/-- **Universal extension property of $(\eta_A, \mathrm{Max}(A))$**: for every intermediate ring
$A \in \Sigma(X)$, every compact Hausdorff space $Y$, and every continuous map $f \colon X \to Y$,
there exists a unique continuous map $F \colon \mathrm{Max}(A) \to Y$ satisfying
$F(\eta_A(x)) = f(x)$ for all $x \in X$. -/
theorem existsUnique_continuous_comp_fixedMaximalMap_eq (f : C(X, Y)) :
    ∃! F : C(MaximalSpectrum A, Y), ∀ x : X, F (fixedMaximalMap A x) = f x := by
  refine ⟨extendMaximalSpectrum A f, extendMaximalSpectrum_fixedMaximalMap A f, fun F hF ↦ ?_⟩
  refine DFunLike.coe_injective <|
    F.continuous.ext_on (denseRange_fixedMaximalMap A) (extendMaximalSpectrum A f).continuous ?_
  rintro _ ⟨x, rfl⟩
  exact (hF x).trans (extendMaximalSpectrum_fixedMaximalMap A f x).symm

end CompactHausdorffTarget

end IsIntermediateRing

end UniversalExtension

section StoneCechEquivalence

variable {X : Type u} [TopologicalSpace X] (A : Subring C(X, ℝ)) [IsIntermediateRing A]

/-- Canonical homeomorphism $\mathrm{Max}(A) \simeq_{\mathrm{t}} \beta X$ between the maximal
spectrum of an intermediate ring $A \in \Sigma(X)$ and `StoneCech X`, commuting with
`fixedMaximalMap A` and `stoneCechUnit`. -/
noncomputable def maximalSpectrumHomeomorphStoneCech : MaximalSpectrum A ≃ₜ StoneCech X where
  toFun := IsIntermediateRing.extendMaximalSpectrum A ⟨stoneCechUnit, continuous_stoneCechUnit⟩
  invFun := stoneCechExtend (continuous_fixedMaximalMap A)
  left_inv M := by
    let F : MaximalSpectrum A → StoneCech X :=
      IsIntermediateRing.extendMaximalSpectrum A ⟨stoneCechUnit, continuous_stoneCechUnit⟩
    let G : StoneCech X → MaximalSpectrum A := stoneCechExtend (continuous_fixedMaximalMap A)
    have hGF : G ∘ F = id :=
      ((continuous_stoneCechExtend (continuous_fixedMaximalMap A)).comp
        (IsIntermediateRing.extendMaximalSpectrum A
          ⟨stoneCechUnit, continuous_stoneCechUnit⟩).continuous).ext_on
        (denseRange_fixedMaximalMap A) continuous_id <| by
          rintro _ ⟨x, rfl⟩
          change G (F (fixedMaximalMap A x)) = fixedMaximalMap A x
          rw [show F (fixedMaximalMap A x) = stoneCechUnit x from
            IsIntermediateRing.extendMaximalSpectrum_fixedMaximalMap A
              ⟨stoneCechUnit, continuous_stoneCechUnit⟩ x]
          exact stoneCechExtend_stoneCechUnit (continuous_fixedMaximalMap A) x
    exact congrFun hGF M
  right_inv z := by
    let F : MaximalSpectrum A → StoneCech X :=
      IsIntermediateRing.extendMaximalSpectrum A ⟨stoneCechUnit, continuous_stoneCechUnit⟩
    let G : StoneCech X → MaximalSpectrum A := stoneCechExtend (continuous_fixedMaximalMap A)
    have hFG : F ∘ G = id :=
      stoneCech_hom_ext ((IsIntermediateRing.extendMaximalSpectrum A
        ⟨stoneCechUnit, continuous_stoneCechUnit⟩).continuous.comp
        (continuous_stoneCechExtend (continuous_fixedMaximalMap A))) continuous_id <|
          funext fun x ↦ by
            change F (G (stoneCechUnit x)) = stoneCechUnit x
            rw [show G (stoneCechUnit x) = fixedMaximalMap A x from
              stoneCechExtend_stoneCechUnit (continuous_fixedMaximalMap A) x]
            exact IsIntermediateRing.extendMaximalSpectrum_fixedMaximalMap A
              ⟨stoneCechUnit, continuous_stoneCechUnit⟩ x
    exact congrFun hFG z
  continuous_toFun :=
    (IsIntermediateRing.extendMaximalSpectrum A
      ⟨stoneCechUnit, continuous_stoneCechUnit⟩).continuous
  continuous_invFun := continuous_stoneCechExtend (continuous_fixedMaximalMap A)

/-- Definitional unfolding of `ContinuousMap.maximalSpectrumHomeomorphStoneCech`. -/
lemma maximalSpectrumHomeomorphStoneCech_def (M : MaximalSpectrum A) :
    maximalSpectrumHomeomorphStoneCech A M =
      IsIntermediateRing.extendMaximalSpectrum A ⟨stoneCechUnit, continuous_stoneCechUnit⟩ M :=
  rfl

/-- `maximalSpectrumHomeomorphStoneCech A` sends `fixedMaximalMap A x` to `stoneCechUnit x`. -/
@[simp, grind =]
theorem maximalSpectrumHomeomorphStoneCech_fixedMaximalMap (x : X) :
    maximalSpectrumHomeomorphStoneCech A (fixedMaximalMap A x) = stoneCechUnit x :=
  IsIntermediateRing.extendMaximalSpectrum_fixedMaximalMap A
    ⟨stoneCechUnit, continuous_stoneCechUnit⟩ x

/-- The inverse of `maximalSpectrumHomeomorphStoneCech A` is `stoneCechExtend` of
`fixedMaximalMap A`. -/
theorem maximalSpectrumHomeomorphStoneCech_symm_apply (z : StoneCech X) :
    (maximalSpectrumHomeomorphStoneCech A).symm z =
      stoneCechExtend (continuous_fixedMaximalMap A) z :=
  rfl

/-- The inverse of `maximalSpectrumHomeomorphStoneCech A` sends `stoneCechUnit x` to
`fixedMaximalMap A x`. -/
@[simp, grind =]
theorem maximalSpectrumHomeomorphStoneCech_symm_stoneCechUnit (x : X) :
    (maximalSpectrumHomeomorphStoneCech A).symm (stoneCechUnit x) = fixedMaximalMap A x :=
  stoneCechExtend_stoneCechUnit (continuous_fixedMaximalMap A) x

/-- **Stone--Čech evaluation bridge**: if $g \in C(\beta X, \mathbb{R})$ restricts along
`stoneCechUnit` to an element $f \in M$ of a maximal ideal $M \in \mathrm{Max}(A)$, then $g$
vanishes at `maximalSpectrumHomeomorphStoneCech A M`. -/
theorem apply_maximalSpectrumHomeomorphStoneCech_eq_zero {g : C(StoneCech X, ℝ)} {f : A}
    {M : MaximalSpectrum A} (hfg : ∀ x : X, f.val x = g (stoneCechUnit x)) (hfM : f ∈ M.asIdeal) :
    g (maximalSpectrumHomeomorphStoneCech A M) = 0 := by
  have heq : IsIntermediateRing.compRingHom A ⟨stoneCechUnit, continuous_stoneCechUnit⟩ g = f :=
    Subtype.ext (ContinuousMap.ext fun x ↦ (hfg x).symm)
  exact IsIntermediateRing.extendMaximalSpectrum_apply_eq_zero A
    ⟨stoneCechUnit, continuous_stoneCechUnit⟩ M (heq.symm ▸ hfM)

/-- Specialization of `apply_maximalSpectrumHomeomorphStoneCech_eq_zero` to bounded continuous
functions $f \in C^*(X)$ viewed in $A \in \Sigma(X)$ and their Stone--Čech extensions
`BoundedContinuousFunction.stoneCechContinuousMapRingEquiv X (boundedSubringRingEquiv X f)`. -/
theorem boundedSubring_stoneCech_apply_eq_zero_of_mem
    {f : boundedSubring X} {M : MaximalSpectrum A}
    (hfM : (⟨f.val, IsIntermediateRing.boundedSubring_le f.property⟩ : A) ∈ M.asIdeal) :
    BoundedContinuousFunction.stoneCechContinuousMapRingEquiv X (boundedSubringRingEquiv X f)
      (maximalSpectrumHomeomorphStoneCech A M) = 0 :=
  apply_maximalSpectrumHomeomorphStoneCech_eq_zero A (fun x ↦ by simp) hfM

/-- For the bounded subring $C^*(X)$, a function $f \in C^*(X)$ belongs to a maximal ideal
$M \in \mathrm{Max}(C^*(X))$ if and only if its Stone--Čech extension vanishes at
`maximalSpectrumHomeomorphStoneCech (boundedSubring X) M`. -/
theorem mem_asIdeal_boundedSubring_iff_stoneCech_apply_eq_zero {f : boundedSubring X}
    {M : MaximalSpectrum (boundedSubring X)} :
    f ∈ M.asIdeal ↔
      BoundedContinuousFunction.stoneCechContinuousMapRingEquiv X (boundedSubringRingEquiv X f)
        (maximalSpectrumHomeomorphStoneCech (boundedSubring X) M) = 0 := by
  refine ⟨fun hfM ↦
    boundedSubring_stoneCech_apply_eq_zero_of_mem (boundedSubring X) hfM, fun hzero ↦ ?_⟩
  let e : boundedSubring X ≃+* C(StoneCech X, ℝ) :=
    (boundedSubringRingEquiv X).trans (BoundedContinuousFunction.stoneCechContinuousMapRingEquiv X)
  let p : StoneCech X := maximalSpectrumHomeomorphStoneCech (boundedSubring X) M
  let N : Ideal (boundedSubring X) :=
    (RingHom.ker ((ContinuousMap.evalAlgHom ℝ ℝ p).toRingHom)).comap e.toRingHom
  have hMN : M.asIdeal ≤ N := fun g hg ↦
    boundedSubring_stoneCech_apply_eq_zero_of_mem (boundedSubring X) hg
  have hN_ne : N ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : boundedSubring X) ∈ N := htop ▸ Submodule.mem_top
    simp [N, Ideal.mem_comap] at h1
  have heq : M.asIdeal = N := M.isMaximal.eq_of_le hN_ne hMN
  rw [heq]
  exact hzero

/-- Bundled compactification equivalence between `maximalSpectrumCompactification A` and
`TopologicalSpace.HausdorffCompactification.stoneCech X` on any Tychonoff space $X$. -/
noncomputable def maximalSpectrumCompactificationEquivStoneCech [T35Space X] :
    (maximalSpectrumCompactification A).Equiv
      (TopologicalSpace.HausdorffCompactification.stoneCech X) :=
  ⟨maximalSpectrumHomeomorphStoneCech A, maximalSpectrumHomeomorphStoneCech_fixedMaximalMap A⟩

/-- Evaluation of `maximalSpectrumCompactificationEquivStoneCech A`. -/
@[simp, grind =]
theorem maximalSpectrumCompactificationEquivStoneCech_apply [T35Space X]
    (M : MaximalSpectrum A) :
    maximalSpectrumCompactificationEquivStoneCech A M =
      maximalSpectrumHomeomorphStoneCech A M :=
  rfl

/-- In the compactification poset `CompactificationClass X` of a Tychonoff space $X$, the class of
`maximalSpectrumCompactification A` equals `⊤` (the Stone--Čech class). -/
theorem mk_maximalSpectrumCompactification_eq_top [T35Space X] :
    TopologicalSpace.CompactificationClass.mk (maximalSpectrumCompactification A) = ⊤ :=
  TopologicalSpace.CompactificationClass.eq_top_iff_nonempty_equiv_stoneCech.mpr
    ⟨maximalSpectrumCompactificationEquivStoneCech A⟩

/-- Canonical homeomorphism $\mathrm{Max}(A) \simeq_{\mathrm{t}} \mathrm{Max}(B)$ between the
maximal spectra of any two intermediate rings $A, B \in \Sigma(X)$, intertwining $\eta_A$ and
$\eta_B$. -/
noncomputable def maximalSpectrumHomeomorph (B : Subring C(X, ℝ)) [IsIntermediateRing B] :
    MaximalSpectrum A ≃ₜ MaximalSpectrum B :=
  (maximalSpectrumHomeomorphStoneCech A).trans (maximalSpectrumHomeomorphStoneCech B).symm

/-- Definitional unfolding of `ContinuousMap.maximalSpectrumHomeomorph`. -/
lemma maximalSpectrumHomeomorph_def (B : Subring C(X, ℝ)) [IsIntermediateRing B]
    (M : MaximalSpectrum A) :
    maximalSpectrumHomeomorph A B M =
      (maximalSpectrumHomeomorphStoneCech B).symm (maximalSpectrumHomeomorphStoneCech A M) :=
  rfl

/-- `maximalSpectrumHomeomorph A B` sends `fixedMaximalMap A x` to `fixedMaximalMap B x`. -/
@[simp, grind =]
theorem maximalSpectrumHomeomorph_fixedMaximalMap (B : Subring C(X, ℝ)) [IsIntermediateRing B]
    (x : X) :
    maximalSpectrumHomeomorph A B (fixedMaximalMap A x) = fixedMaximalMap B x := by
  simp [maximalSpectrumHomeomorph_def]

end StoneCechEquivalence

/-! ### 5. Domain-authentic `[Nontrivial]` witnesses on $\mathbb{R}$ and `Fin 2` -/

section Witnesses

/-- Positive `[Nontrivial]` witness on $\mathbb{R}$: `MaximalSpectrum (boundedSubring ℝ)` is
nontrivial (its fixed maximal ideals at $0$ and $1$ are distinct). -/
theorem maximalSpectrum_boundedSubring_real_nontrivial :
    Nontrivial (MaximalSpectrum (boundedSubring ℝ)) :=
  ⟨⟨fixedMaximalMap (boundedSubring ℝ) 0, fixedMaximalMap (boundedSubring ℝ) 1,
    fun h ↦ zero_ne_one (injective_fixedMaximalMap (boundedSubring ℝ) h)⟩⟩

/-- Free-maximal-ideal witness on $\mathbb{R}$: `fixedMaximalMap (boundedSubring ℝ)` is not
surjective, so $C^*(\mathbb{R})$ possesses a free (non-fixed) maximal ideal. -/
theorem exists_notMem_range_fixedMaximalMap_boundedSubring_real :
    ∃ M : MaximalSpectrum (boundedSubring ℝ),
      M ∉ Set.range (fixedMaximalMap (boundedSubring ℝ)) := by
  by_contra h
  push Not at h
  have hsurj : Function.Surjective (fixedMaximalMap (boundedSubring ℝ)) := h
  let e : ℝ ≃ₜ MaximalSpectrum (boundedSubring ℝ) :=
    ((isEmbedding_fixedMaximalMap (boundedSubring ℝ)).toHomeomorph.trans
      (Homeomorph.setCongr (Set.range_eq_univ.mpr hsurj))).trans (Homeomorph.Set.univ _)
  have : CompactSpace ℝ := e.symm.compactSpace
  exact Real.not_isPseudocompact TopologicalSpace.IsPseudocompact.of_compactSpace

/-- Positive `[Nontrivial]` witness on `Fin 2`: `MaximalSpectrum (boundedSubring (Fin 2))` is
nontrivial. -/
theorem maximalSpectrum_boundedSubring_fin_two_nontrivial :
    Nontrivial (MaximalSpectrum (boundedSubring (Fin 2))) :=
  ⟨⟨fixedMaximalMap (boundedSubring (Fin 2)) 0, fixedMaximalMap (boundedSubring (Fin 2)) 1,
    fun h ↦ Fin.zero_ne_one (injective_fixedMaximalMap (boundedSubring (Fin 2)) h)⟩⟩

/-- Compact-space surjectivity witness on `Fin 2`: every maximal ideal of $C^*(\mathrm{Fin}\ 2)$
is fixed. -/
theorem surjective_fixedMaximalMap_fin_two :
    Function.Surjective (fixedMaximalMap (boundedSubring (Fin 2))) :=
  Set.range_eq_univ.mp
    (isHausdorffCompactification_fixedMaximalMap
      (boundedSubring (Fin 2))).range_eq_univ_of_compactSpace

end Witnesses

end ContinuousMap
