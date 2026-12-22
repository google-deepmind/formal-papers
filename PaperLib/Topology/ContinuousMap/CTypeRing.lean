module

public import PaperLib.Topology.ContinuousMap.IntermediateRing

import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Topology.ContinuousMap.Units

/-!
# $C$-Type Intermediate Rings of Continuous Real-Valued Functions

This module develops the general theory of $C$-type real intermediate rings $A \in \Sigma(X)$
lying between $C^*(X)$ and $C(X, \mathbb{R})$:

1. **Stone one-point real extensions and the space $\upsilon_A X$ (`ContinuousMap.stoneRealExt`,
   `ContinuousMap.upsilonA`, `ContinuousMap.upsilonARestrictHom`)**: the canonical continuous
   extension $f^* \colon \beta X \to \mathbb{R} \cup \{\infty\}$ of every $f \in C(X, \mathbb{R})$,
   the intermediate subspace $\upsilon_A X = \{p \in \beta X \mid \forall f \in A,\; f^*(p) \neq
   \infty\}$, the injective restriction homomorphism $A \to C(\upsilon_A X, \mathbb{R})$, and the
   complete classification of real ring homomorphisms $A \to \mathbb{R}$ as point evaluations at
   unique points of $\upsilon_A X$.
2. **$C$-type intermediate rings and the De--Acharyya theorem (`ContinuousMap.IsCType`,
   `ContinuousMap.IsIntermediateRing.isCType_iff_upsilonA`)**: an intermediate ring
   $A \in \Sigma(X)$ is isomorphic to $C(Y, \mathbb{R})$ for some Tychonoff space $Y$ (indeed for
   any topological space $Y$ in any universe) if and only if the canonical restriction homomorphism
   $A \to C(\upsilon_A X, \mathbb{R})$ is surjective, and equivalently if and only if
   $A \cong C(\upsilon_A X, \mathbb{R})$.
3. **Domínguez--Gómez--Mulero theorem (`ContinuousMap.boundedAddIdeal`,
   `ContinuousMap.isCType_boundedAddIdeal`)**: for every ideal $I$ of $C(X, \mathbb{R})$, the
   intermediate ring $C^*(X) + I$ is $C$-type.
4. **Acharyya--Bag--Bhunia--Rooj characterization**: for a completely regular space $X$, every
   $C$-type intermediate ring in $\Sigma(X)$ has the form $C^*(X) + I$ for some ideal $I$ of
   $C(X, \mathbb{R})$ if and only if $X$ is pseudocompact, accompanied by concrete witnesses on
   $\mathbb{R}$.

## Main declarations

- `ContinuousMap.stoneRealExt`, `ContinuousMap.upsilonA`, `ContinuousMap.upsilonARestrictHom`,
  `ContinuousMap.IsIntermediateRing.existsUnique_upsilonA_of_ringHom`: Stone one-point extensions,
  the subspace $\upsilon_A X \subseteq \beta X$, and classification of real characters of
  $A \in \Sigma(X)$.
- `ContinuousMap.IsCType`,
  `ContinuousMap.IsIntermediateRing.surjective_upsilonARestrictHom_of_ringEquiv`,
  `ContinuousMap.IsIntermediateRing.upsilonARingEquivOfSurjective`,
  `ContinuousMap.IsIntermediateRing.isCType_iff_surjective_upsilonARestrictHom`,
  `ContinuousMap.IsIntermediateRing.isCType_iff_upsilonA`: $C$-type rings and the De--Acharyya
  characterization.
- `ContinuousMap.boundedAddIdeal`, `ContinuousMap.instIsIntermediateRingBoundedAddIdeal`,
  `ContinuousMap.isCType_boundedAddIdeal`: the intermediate ring $C^*(X) + I$ and the
  Domínguez--Gómez--Mulero theorem.
- `ContinuousMap.exists_isCType_not_eq_boundedAddIdeal_of_not_isPseudocompact`,
  `ContinuousMap.isPseudocompact_iff_forall_isCType_eq_boundedAddIdeal`,
  `ContinuousMap.isCType_boundedSubring_real`, `ContinuousMap.not_isCType_bot_real`,
  `ContinuousMap.exists_isCType_not_eq_boundedAddIdeal_real`: the Acharyya--Bag--Bhunia--Rooj
  theorem and concrete witnesses on $\mathbb{R}$.

## References

* Amrita Acharyya, Sudip Kumar Acharyya, Sagarmoy Bag, Joshua Sack, *Intermediate rings of
  complex-valued continuous functions*, arXiv:2001.09659 (2020) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped BoundedContinuousFunction OnePoint

universe u v

namespace ContinuousMap

/-! ### 1. Stone one-point extensions `stoneRealExt`, $\upsilon_A X$, and real characters -/

section StoneRealExt

variable {X : Type*} [TopologicalSpace X]

/-- The canonical continuous extension $f^* \colon \beta X \to \mathbb{R} \cup \{\infty\}$ of
$f \in C(X, \mathbb{R})$ to the Stone--Čech compactification with values in `OnePoint ℝ`. -/
noncomputable def stoneRealExt (f : C(X, ℝ)) : C(StoneCech X, OnePoint ℝ) :=
  ⟨stoneCechExtend (OnePoint.continuous_coe.comp f.continuous), continuous_stoneCechExtend _⟩

/-- Definitional unfolding of `ContinuousMap.stoneRealExt`. -/
lemma stoneRealExt_def (f : C(X, ℝ)) :
    stoneRealExt f =
      ⟨stoneCechExtend (OnePoint.continuous_coe.comp f.continuous), continuous_stoneCechExtend _⟩ :=
  rfl

/-- Evaluating `stoneRealExt f` on `stoneCechUnit x` recovers `(f x : OnePoint ℝ)`. -/
@[simp, grind =] theorem stoneRealExt_stoneCechUnit (f : C(X, ℝ)) (x : X) :
    stoneRealExt f (stoneCechUnit x) = (f x : OnePoint ℝ) :=
  stoneCechExtend_stoneCechUnit (OnePoint.continuous_coe.comp f.continuous) x

/-- The Stone one-point extension of a constant real function is constantly that real value. -/
@[simp] theorem stoneRealExt_const (c : ℝ) (p : StoneCech X) :
    stoneRealExt (ContinuousMap.const X c) p = (c : OnePoint ℝ) :=
  congrFun (stoneCech_hom_ext (stoneRealExt _).continuous continuous_const <|
    funext fun x ↦ by simp [stoneRealExt_stoneCechUnit]) p

private lemma coe_elim_of_ne_infty {z : OnePoint ℝ} (hz : z ≠ ∞) :
    ((z.elim 0 id : ℝ) : OnePoint ℝ) = z := by
  cases z using OnePoint.rec with
  | infty => exact False.elim (hz rfl)
  | coe _ => rfl

private lemma neBot_comap_stoneCechUnit (p : StoneCech X) :
    NeBot (comap (stoneCechUnit (α := X)) (𝓝 p)) :=
  comap_neBot fun t ht ↦ by
    obtain ⟨_, ⟨hq, ⟨x, rfl⟩⟩⟩ := mem_closure_iff_nhds.mp (denseRange_stoneCechUnit p) t ht
    exact ⟨x, hq⟩

private lemma tendsto_stoneRealExt_comap (f : C(X, ℝ)) (p : StoneCech X) :
    Tendsto (fun x : X ↦ (f x : OnePoint ℝ)) (comap stoneCechUnit (𝓝 p))
      (𝓝 (stoneRealExt f p)) := by
  have h := (stoneRealExt f).continuous.continuousAt (x := p) |>.tendsto.comp
    (tendsto_comap (f := stoneCechUnit))
  simpa [Function.comp_def, stoneRealExt_stoneCechUnit] using h

private lemma stoneRealExt_eq_coe_iff_tendsto (f : C(X, ℝ)) (p : StoneCech X) (a : ℝ) :
    stoneRealExt f p = (a : OnePoint ℝ) ↔ Tendsto f (comap stoneCechUnit (𝓝 p)) (𝓝 a) := by
  have : NeBot (comap (stoneCechUnit (α := X)) (𝓝 p)) := neBot_comap_stoneCechUnit p
  refine ⟨fun h ↦ ?_, fun h ↦ tendsto_nhds_unique (tendsto_stoneRealExt_comap f p)
      ((OnePoint.continuous_coe.continuousAt (x := a)).tendsto.comp h)⟩
  have ht := tendsto_stoneRealExt_comap f p; rw [h] at ht
  exact OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.mpr ht

private lemma stoneRealExt_eq_infty_iff_eventually (f : C(X, ℝ)) (p : StoneCech X) :
    stoneRealExt f p = ∞ ↔ ∀ M : ℝ, ∀ᶠ x in comap stoneCechUnit (𝓝 p), M < |f x| := by
  have : NeBot (comap (stoneCechUnit (α := X)) (𝓝 p)) := neBot_comap_stoneCechUnit p
  refine ⟨fun h M ↦ ?_, fun h ↦ ?_⟩
  · have hUo : IsOpen (((↑) '' Metric.closedBall (0 : ℝ) (max M 0))ᶜ : Set (OnePoint ℝ)) :=
      OnePoint.isOpen_compl_image_coe.mpr ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩
    have hmem : (((↑) '' Metric.closedBall (0 : ℝ) (max M 0))ᶜ : Set (OnePoint ℝ)) ∈
        𝓝 (stoneRealExt f p) :=
      hUo.mem_nhds (by rw [h]; exact OnePoint.infty_notMem_image_coe)
    filter_upwards [(tendsto_stoneRealExt_comap f p) hmem] with x hx
    have hnot : f x ∉ Metric.closedBall (0 : ℝ) (max M 0) := fun hb ↦ hx ⟨f x, hb, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hnot
    exact (le_max_left M 0).trans_lt hnot
  · by_contra hne
    obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.mp hne
    have hten := (stoneRealExt_eq_coe_iff_tendsto f p a).mp ha.symm
    have hball : ∀ᶠ x in comap stoneCechUnit (𝓝 p), |f x - a| < 1 := by
      filter_upwards [hten (Metric.ball_mem_nhds a zero_lt_one)] with x hx
      simpa [Metric.mem_ball, Real.dist_eq] using hx
    obtain ⟨x, hx1, hx2⟩ := (hball.and (h (|a| + 1))).exists
    have htri : |f x| ≤ |f x - a| + |a| := by
      simpa [sub_add_cancel] using abs_add_le (f x - a) a
    linarith

private lemma stoneRealExt_ne_infty_of_mem_boundedSubring {f : C(X, ℝ)} (hf : f ∈ boundedSubring X)
    (p : StoneCech X) : stoneRealExt f p ≠ ∞ := by
  let g := BoundedContinuousFunction.stoneCechContinuousMapRingEquiv X
    (boundedSubringRingEquiv X ⟨f, hf⟩)
  have heq := congrFun (stoneCech_hom_ext (stoneRealExt f).continuous
    (OnePoint.continuous_coe.comp g.continuous) <|
    funext fun x ↦ by simp [g, stoneRealExt_stoneCechUnit]) p
  rw [heq]; exact OnePoint.coe_ne_infty _

private lemma stoneRealExt_add_of_eq_coe {f g : C(X, ℝ)} {p : StoneCech X} {a b : ℝ}
    (hf : stoneRealExt f p = (a : OnePoint ℝ)) (hg : stoneRealExt g p = (b : OnePoint ℝ)) :
    stoneRealExt (f + g) p = ((a + b : ℝ) : OnePoint ℝ) :=
  (stoneRealExt_eq_coe_iff_tendsto (f + g) p (a + b)).mpr <|
    ((stoneRealExt_eq_coe_iff_tendsto f p a).mp hf).add
      ((stoneRealExt_eq_coe_iff_tendsto g p b).mp hg)

private lemma eventually_abs_ge_of_stoneRealExt_ne_zero {f : C(X, ℝ)} {p : StoneCech X}
    (h : stoneRealExt f p ≠ ((0 : ℝ) : OnePoint ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in comap stoneCechUnit (𝓝 p), c ≤ |f x| := by
  by_cases hinf : stoneRealExt f p = ∞
  · refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards [(stoneRealExt_eq_infty_iff_eventually f p).mp hinf 1] with _ hx; exact hx.le
  · obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.mp hinf
    have hc : 0 < |a| / 2 := half_pos (abs_pos.mpr fun h0 ↦ h (by rw [← ha, h0]))
    refine ⟨|a| / 2, hc, ?_⟩
    filter_upwards [((stoneRealExt_eq_coe_iff_tendsto f p a).mp ha.symm)
      (Metric.ball_mem_nhds a hc)] with x hx
    have hdist : |f x - a| < |a| / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
    have htri : |a| ≤ |a - f x| + |f x| := by
      simpa [sub_add_cancel] using abs_add_le (a - f x) (f x)
    rw [abs_sub_comm] at htri; linarith

private lemma stoneRealExt_eq_zero_of_mul_ne_infty {g h : C(X, ℝ)} {p : StoneCech X}
    (hg : stoneRealExt g p = ∞) (hgh : stoneRealExt (g * h) p ≠ ∞) :
    stoneRealExt h p = ((0 : ℝ) : OnePoint ℝ) := by
  by_contra hh0
  obtain ⟨c, hc, hch⟩ := eventually_abs_ge_of_stoneRealExt_ne_zero hh0
  apply hgh; rw [stoneRealExt_eq_infty_iff_eventually]; intro M
  filter_upwards [(stoneRealExt_eq_infty_iff_eventually g p).mp hg (max M 0 / c), hch]
    with x hxg hxh
  rw [mul_apply, abs_mul]
  exact (le_max_left M 0).trans_lt (((div_lt_iff₀ hc).mp hxg).trans_le
    (mul_le_mul_of_nonneg_left hxh (abs_nonneg _)))

/-- The intermediate subspace $\upsilon_A X := \{p \in \beta X \mid \forall f \in A,\;
f^*(p) \neq \infty\}$ associated to a subring $A \le C(X, \mathbb{R})$. -/
def upsilonA (A : Subring C(X, ℝ)) : Set (StoneCech X) :=
  {p : StoneCech X | ∀ f ∈ A, stoneRealExt f p ≠ ∞}

/-- Definitional unfolding of `ContinuousMap.upsilonA`. -/
lemma upsilonA_def (A : Subring C(X, ℝ)) :
    upsilonA A = {p : StoneCech X | ∀ f ∈ A, stoneRealExt f p ≠ ∞} := rfl

/-- Membership characterization for `ContinuousMap.upsilonA`. -/
@[simp, grind =] theorem mem_upsilonA_iff {A : Subring C(X, ℝ)} {p : StoneCech X} :
    p ∈ upsilonA A ↔ ∀ f ∈ A, stoneRealExt f p ≠ ∞ := Iff.rfl

/-- Every point `stoneCechUnit x` lies in `upsilonA A`. -/
theorem stoneCechUnit_mem_upsilonA (A : Subring C(X, ℝ)) (x : X) :
    stoneCechUnit x ∈ upsilonA A := fun f _ ↦ by
  rw [stoneRealExt_stoneCechUnit]; exact OnePoint.coe_ne_infty _

/-- The image of `stoneCechUnit` is contained in `upsilonA A`. -/
theorem range_stoneCechUnit_subset_upsilonA (A : Subring C(X, ℝ)) :
    Set.range (stoneCechUnit (α := X)) ⊆ upsilonA A := by
  rintro _ ⟨x, rfl⟩; exact stoneCechUnit_mem_upsilonA A x

/-- The canonical map $X \to \upsilon_A X$ induced by `stoneCechUnit` has dense range. -/
theorem denseRange_stoneCechUnitToUpsilonA (A : Subring C(X, ℝ)) :
    DenseRange (fun x : X ↦ (⟨stoneCechUnit x, stoneCechUnit_mem_upsilonA A x⟩ : upsilonA A)) :=
  fun p ↦ by
    rw [mem_closure_iff]; intro U hUo hpU
    obtain ⟨W, hWo, rfl⟩ := isOpen_induced_iff.mp hUo
    obtain ⟨_, ⟨hqW, ⟨x, rfl⟩⟩⟩ := mem_closure_iff.mp (denseRange_stoneCechUnit p.val) W hWo hpU
    exact ⟨⟨stoneCechUnit x, stoneCechUnit_mem_upsilonA A x⟩, hqW, ⟨x, rfl⟩⟩

private lemma continuous_elim_stoneRealExt_of_subset {S : Set (StoneCech X)} {f : C(X, ℝ)}
    (hf : ∀ p ∈ S, stoneRealExt f p ≠ ∞) :
    Continuous (fun p : S ↦ (stoneRealExt f p.val).elim (0 : ℝ) id) := by
  rw [OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff]
  have hfun : ((↑) : ℝ → OnePoint ℝ) ∘ (fun p : S ↦ (stoneRealExt f p.val).elim (0 : ℝ) id) =
      fun p : S ↦ stoneRealExt f p.val := funext fun p ↦ coe_elim_of_ne_infty (hf p.val p.property)
  rw [hfun]; exact (stoneRealExt f).continuous.comp continuous_subtypeVal

/-- The canonical ring homomorphism $A \to C(\upsilon_A X, \mathbb{R})$ restricting each
$f \in A$ via its Stone extension $f^*$ to $\upsilon_A X$. -/
noncomputable def upsilonARestrictHom (A : Subring C(X, ℝ)) : A →+* C(upsilonA A, ℝ) :=
  let hcont (f : A) : Continuous (fun p : upsilonA A ↦ (stoneRealExt f.val p.val).elim
      (0 : ℝ) id) := by
    rw [OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff]
    have hfun : ((↑) : ℝ →
        OnePoint ℝ) ∘ (fun p : upsilonA A ↦ (stoneRealExt f.val p.val).elim 0 id) =
        fun p : upsilonA A ↦ stoneRealExt f.val p.val := funext fun p ↦ by
      cases h : stoneRealExt f.val p.val using OnePoint.rec with
      | infty => exact False.elim (p.property f.val f.property h)
      | coe r => simp [h]
    rw [hfun]; exact (stoneRealExt f.val).continuous.comp continuous_subtypeVal
  { toFun := fun f ↦ ⟨fun p ↦ (stoneRealExt f.val p.val).elim 0 id, hcont f⟩
    map_one' := DFunLike.coe_injective <| (denseRange_stoneCechUnitToUpsilonA A).equalizer
      (hcont 1) continuous_const <| funext fun x ↦ by simp [stoneRealExt_stoneCechUnit]
    map_mul' := fun f g ↦ DFunLike.coe_injective <| (denseRange_stoneCechUnitToUpsilonA A).equalizer
      (hcont (f * g)) ((hcont f).mul (hcont g)) <|
      funext fun x ↦ by simp [stoneRealExt_stoneCechUnit]
    map_zero' := DFunLike.coe_injective <| (denseRange_stoneCechUnitToUpsilonA A).equalizer
      (hcont 0) continuous_const <| funext fun x ↦ by simp [stoneRealExt_stoneCechUnit]
    map_add' := fun f g ↦ DFunLike.coe_injective <| (denseRange_stoneCechUnitToUpsilonA A).equalizer
      (hcont (f + g)) ((hcont f).add (hcont g)) <|
      funext fun x ↦ by simp [stoneRealExt_stoneCechUnit] }

/-- Definitional unfolding of `ContinuousMap.upsilonARestrictHom`. -/
lemma upsilonARestrictHom_def (A : Subring C(X, ℝ)) (f : A) (p : upsilonA A) :
    upsilonARestrictHom A f p = (stoneRealExt f.val p.val).elim 0 id := rfl

/-- Evaluating `upsilonARestrictHom A f` at `stoneCechUnit x` recovers `f x`. -/
@[simp, grind =] theorem upsilonARestrictHom_apply_stoneCechUnit (A : Subring C(X, ℝ)) (f : A)
    (x : X) :
    upsilonARestrictHom A f ⟨stoneCechUnit x, stoneCechUnit_mem_upsilonA A x⟩ = f.val x := by
  change (stoneRealExt f.val (stoneCechUnit x)).elim 0 id = f.val x
  rw [stoneRealExt_stoneCechUnit]; rfl

/-- Coercing `upsilonARestrictHom A f p` into `OnePoint ℝ` recovers `stoneRealExt f p`. -/
theorem coe_upsilonARestrictHom_apply (A : Subring C(X, ℝ)) (f : A) (p : upsilonA A) :
    ((upsilonARestrictHom A f p : ℝ) : OnePoint ℝ) = stoneRealExt f.val p.val :=
  coe_elim_of_ne_infty (p.property f.val f.property)

/-- The canonical homomorphism `upsilonARestrictHom A : A →+* C(upsilonA A, ℝ)` is injective. -/
theorem upsilonARestrictHom_injective (A : Subring C(X, ℝ)) :
    Function.Injective (upsilonARestrictHom A) := fun _ _ hfg ↦ by
  ext x; simpa using DFunLike.congr_fun hfg ⟨stoneCechUnit x, stoneCechUnit_mem_upsilonA A x⟩

variable (X) in
private noncomputable def boundedStoneCechEquiv : boundedSubring X ≃+* C(StoneCech X, ℝ) :=
  (boundedSubringRingEquiv X).trans (BoundedContinuousFunction.stoneCechContinuousMapRingEquiv X)

private lemma upsilonARestrictHom_boundedStoneCechEquiv_symm {A : Subring C(X, ℝ)}
    [hA : IsIntermediateRing A] (g : C(StoneCech X, ℝ)) (p : upsilonA A) :
    upsilonARestrictHom A
      (Subring.inclusion hA.boundedSubring_le ((boundedStoneCechEquiv X).symm g)) p = g p.val :=
  congrFun ((denseRange_stoneCechUnitToUpsilonA A).equalizer (upsilonARestrictHom A _).continuous
    (g.continuous.comp continuous_subtypeVal) <| funext fun _ ↦ by simp [boundedStoneCechEquiv]) p

private lemma ringHom_real_const {R : Type*} [Ring R] (c : ℝ → R) (h1 : c 1 = 1) (h0 : c 0 = 0)
    (hmul : ∀ a b, c (a * b) = c a * c b) (hadd : ∀ a b, c (a + b) = c a + c b)
    (χ : R →+* ℝ) (r : ℝ) : χ (c r) = r :=
  Real.ringHom_apply
    ({ toFun := fun a ↦ χ (c a), map_one' := by rw [h1, map_one],
       map_mul' := fun a b ↦ by rw [hmul, map_mul], map_zero' := by rw [h0, map_zero],
       map_add' := fun a b ↦ by rw [hadd, map_add] } : ℝ →+* ℝ) r

private lemma exists_eval_of_ringHom_compact {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (χ : C(K, ℝ) →+* ℝ) : ∃ p : K, ∀ g : C(K, ℝ), χ g = g p := by
  have hconst : ∀ r : ℝ, χ (ContinuousMap.const K r) = r :=
    ringHom_real_const (ContinuousMap.const K) rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) χ
  have hinter : (⋂ g : RingHom.ker χ, g.val.zeroSet).Nonempty := by
    by_contra hempty
    have hdisj : Disjoint (Set.univ : Set K) (⋂ g : RingHom.ker χ, g.val.zeroSet) :=
      Set.disjoint_iff_inter_eq_empty.mpr <| by
        rw [Set.univ_inter]; exact Set.not_nonempty_iff_eq_empty.mp hempty
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subfamily_closed
      (fun g : RingHom.ker χ ↦ g.val.zeroSet) (fun g ↦ g.val.isClosed_zeroSet) hdisj
    let s : C(K, ℝ) := ∑ g ∈ F, g.val ^ 2
    have hs_ker : χ s = 0 := by
      simp only [s, map_sum, map_pow]
      exact Finset.sum_eq_zero fun g _ ↦ by rw [g.property, zero_pow two_ne_zero]
    have hs_pos : ∀ q : K, 0 < s q := fun q ↦ by
      have hnot : q ∉ ⋂ g ∈ F, g.val.zeroSet := fun hq ↦ Set.disjoint_left.mp hF (Set.mem_univ q) hq
      rw [Set.mem_iInter₂] at hnot; push Not at hnot
      obtain ⟨g, hgF, hgq⟩ := hnot
      rw [show s q = ∑ k ∈ F, (k.val q) ^ 2 by simp [s]]
      exact Finset.sum_pos' (fun k _ ↦ sq_nonneg _) ⟨g, hgF, sq_pos_of_ne_zero hgq⟩
    obtain ⟨u, hu⟩ := (ContinuousMap.isUnit_iff_forall_ne_zero s).mpr fun q ↦ (hs_pos q).ne'
    exact one_ne_zero <| by
      calc (1 : ℝ) = χ (↑u * ↑u⁻¹) := by rw [Units.mul_inv, map_one]
        _ = χ s * χ ↑u⁻¹ := by rw [map_mul, hu]
        _ = 0 := by rw [hs_ker, zero_mul]
  obtain ⟨p, hp⟩ := hinter
  refine ⟨p, fun g ↦ ?_⟩
  have hsub : g - ContinuousMap.const K (χ g) ∈ RingHom.ker χ := by
    rw [RingHom.mem_ker, map_sub, hconst (χ g), sub_self]
  exact (sub_eq_zero.mp (Set.mem_iInter.mp hp ⟨_, hsub⟩)).symm

/-- **Real character classification for intermediate rings**: every ring homomorphism
$\chi \colon A \to \mathbb{R}$ from an intermediate ring $A \in \Sigma(X)$ is given by evaluation
at a unique point $p \in \upsilon_A X$, i.e., $\chi(f) = f^*(p)$ for all $f \in A$. -/
theorem IsIntermediateRing.existsUnique_upsilonA_of_ringHom {A : Subring C(X, ℝ)}
    [hA : IsIntermediateRing A] (χ : A →+* ℝ) :
    ∃! p : upsilonA A, ∀ f : A, χ f = upsilonARestrictHom A f p := by
  have : NormalSpace (StoneCech X) := NormalSpace.of_compactSpace_r1Space
  let ι : ContinuousMap.boundedSubring X →+* A := Subring.inclusion hA.boundedSubring_le
  let eβ := boundedStoneCechEquiv X
  let χβ : C(StoneCech X, ℝ) →+* ℝ := (χ.comp ι).comp eβ.symm.toRingHom
  obtain ⟨p, hp⟩ := exists_eval_of_ringHom_compact χβ
  have hconst : ∀ r : ℝ, χ ⟨ContinuousMap.const X r, hA.const_mem r⟩ = r :=
    ringHom_real_const (fun c ↦ ⟨ContinuousMap.const X c, hA.const_mem c⟩)
      rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) χ
  have hval : ∀ f : A, stoneRealExt f.val p = (χ f : OnePoint ℝ) := fun f ↦ by
    let r : ℝ := χ f
    let m : A := f - ⟨ContinuousMap.const X r, hA.const_mem r⟩
    have hχm : χ m = 0 := by simp only [m, map_sub, hconst r, r, sub_self]
    have hm0 : stoneRealExt m.val p = ((0 : ℝ) : OnePoint ℝ) := by
      by_contra hne0
      obtain ⟨c, hc, hcm⟩ := eventually_abs_ge_of_stoneRealExt_ne_zero hne0
      obtain ⟨t, ht_nhds, ht_sub⟩ := Filter.mem_comap.mp hcm
      obtain ⟨W, hWt, hWo, hpW⟩ := mem_nhds_iff.mp ht_nhds
      obtain ⟨φ₀, hφ₀c, hφ₀p, hφ₀W⟩ :=
        CompletelyRegularSpace.completely_regular_isOpen p W hWo hpW
      let φ : C(StoneCech X, ℝ) := ⟨fun q ↦ (φ₀ q : ℝ), continuous_subtypeVal.comp hφ₀c⟩
      let φA : A := ι (eβ.symm φ)
      have hχφ : χ φA = 0 := by
        have h1 : χ φA = χβ φ := rfl
        rw [h1, hp φ]; simpa [φ] using congrArg Subtype.val hφ₀p
      let w : A := m ^ 2 + φA ^ 2
      have hχw : χ w = 0 := by simp [w, hχm, hχφ]
      let δ : ℝ := min (c ^ 2) 1
      have hδ : 0 < δ := lt_min (sq_pos_of_pos hc) zero_lt_one
      have hw_ge : ∀ x : X, δ ≤ w.val x := fun x ↦ by
        change δ ≤ (m.val x) ^ 2 + (φA.val x) ^ 2
        by_cases hxW : stoneCechUnit x ∈ W
        · have hsq : c ^ 2 ≤ (m.val x) ^ 2 :=
            sq_le_sq.mpr (by rw [abs_of_pos hc]; exact ht_sub (hWt hxW))
          exact (min_le_left _ _).trans (hsq.trans (le_add_of_nonneg_right (sq_nonneg _)))
        · have hφ1 : φA.val x = 1 := congrArg Subtype.val (hφ₀W hxW)
          rw [hφ1, one_pow]
          exact (min_le_right _ _).trans (le_add_of_nonneg_left (sq_nonneg _))
      let wInvC : C(X, ℝ) :=
        ⟨fun x ↦ (w.val x)⁻¹, w.val.continuous.inv₀ fun x ↦ (hδ.trans_le (hw_ge x)).ne'⟩
      have hwInv_mem : wInvC ∈ A := hA.boundedSubring_le (mem_boundedSubring_iff.mpr ⟨δ⁻¹,
        fun x ↦ by
          rw [ContinuousMap.coe_mk, abs_of_pos (inv_pos.mpr (hδ.trans_le (hw_ge x)))]
          exact inv_anti₀ hδ (hw_ge x)⟩)
      have hmul1 : (⟨wInvC, hwInv_mem⟩ : A) * w = 1 := by
        ext x; simp [wInvC, inv_mul_cancel₀ (hδ.trans_le (hw_ge x)).ne']
      exact one_ne_zero <| by
        calc (1 : ℝ) = χ 1 := χ.map_one.symm
          _ = χ (⟨wInvC, hwInv_mem⟩ * w) := by rw [hmul1]
          _ = χ ⟨wInvC, hwInv_mem⟩ * χ w := χ.map_mul _ _
          _ = 0 := by rw [hχw, mul_zero]
    rw [show f.val = m.val + ContinuousMap.const X r by ext x; simp [m]]
    simpa [zero_add] using stoneRealExt_add_of_eq_coe hm0 (stoneRealExt_const r p)
  have hp_mem : p ∈ upsilonA A := fun f hf ↦ by
    rw [hval ⟨f, hf⟩]; exact OnePoint.coe_ne_infty _
  refine ⟨⟨p, hp_mem⟩, fun f ↦ ?_, fun q hq ↦ ?_⟩
  · change χ f = (stoneRealExt f.val p).elim 0 id; rw [hval f]; rfl
  · by_contra hne
    obtain ⟨φ₀, hφ₀c, hφ₀q, hφ₀p⟩ := CompletelyRegularSpace.completely_regular
      q.val {p} isClosed_singleton (fun h ↦ hne (Subtype.ext h))
    let φ : C(StoneCech X, ℝ) := ⟨fun z ↦ (φ₀ z : ℝ), continuous_subtypeVal.comp hφ₀c⟩
    let fA : A := ι (eβ.symm φ)
    have h1 : χ fA = φ q.val := by
      rw [hq fA]; exact upsilonARestrictHom_boundedStoneCechEquiv_symm φ q
    exact zero_ne_one <| by
      calc (0 : ℝ) = φ q.val := (congrArg Subtype.val hφ₀q).symm
        _ = χ fA := h1.symm
        _ = φ p := hp φ
        _ = 1 := congrArg Subtype.val (hφ₀p (Set.mem_singleton p))

end StoneRealExt

/-! ### 2. $C$-type intermediate rings and the De--Acharyya theorem -/

section CTypeAndDeAcharyya

variable {X : Type u} [TopologicalSpace X]

/-- A subring $A \le C(X, \mathbb{R})$ is of *$C$-type* if it is isomorphic as a ring to
$C(Y, \mathbb{R})$ for some Tychonoff ($T_{3\frac{1}{2}}$) space $Y$ in the same universe as $X$. -/
def IsCType (A : Subring C(X, ℝ)) : Prop :=
  ∃ (Y : Type u) (_ : TopologicalSpace Y), T35Space Y ∧ Nonempty (A ≃+* C(Y, ℝ))

/-- Definitional unfolding of `ContinuousMap.IsCType`. -/
lemma isCType_def (A : Subring C(X, ℝ)) :
    IsCType A =
      ∃ (Y : Type u) (_ : TopologicalSpace Y), T35Space Y ∧ Nonempty (A ≃+* C(Y, ℝ)) := rfl

/-- Equivalence characterization of `ContinuousMap.IsCType`. -/
@[grind =] theorem isCType_iff {A : Subring C(X, ℝ)} :
    IsCType A ↔ ∃ (Y : Type u) (_ : TopologicalSpace Y), T35Space Y ∧ Nonempty (A ≃+* C(Y, ℝ)) :=
  Iff.rfl

/-- For any Tychonoff space $X$, the full ring $C(X, \mathbb{R})$ (`⊤`) is $C$-type. -/
theorem IsCType.top [T35Space X] : IsCType (⊤ : Subring C(X, ℝ)) :=
  ⟨X, ‹_›, ‹_›, ⟨Subring.topEquiv⟩⟩

/-- For every topological space $X$, the bounded subring $C^*(X)$ is $C$-type
(via $C^*(X) \cong C(\beta X, \mathbb{R})$). -/
theorem IsCType.boundedSubring : IsCType (boundedSubring X) := by
  have : NormalSpace (StoneCech X) := NormalSpace.of_compactSpace_r1Space
  exact ⟨StoneCech X, inferInstance, inferInstance, ⟨boundedStoneCechEquiv X⟩⟩

/-- Concrete positive witness on $\mathbb{R}$: $C^*(\mathbb{R})$ is $C$-type. -/
theorem isCType_boundedSubring_real : IsCType (boundedSubring ℝ) := IsCType.boundedSubring

/-- Negative witness on $\mathbb{R}$: the prime subring $\bot \le C(\mathbb{R}, \mathbb{R})$ is
not $C$-type because $2$ is a unit in every $C(Y, \mathbb{R})$ but not in $\bot$. -/
theorem not_isCType_bot_real : ¬ IsCType (⊥ : Subring C(ℝ, ℝ)) := by
  rintro ⟨Y, _, _, ⟨e⟩⟩
  have h2Y : IsUnit (2 : C(Y, ℝ)) := isUnit_iff_exists_inv.mpr ⟨ContinuousMap.const Y (1 / 2), by
    rw [show (2 : C(Y, ℝ)) = 1 + 1 by norm_num]; ext; simp; norm_num⟩
  have hunit : IsUnit (2 : (⊥ : Subring C(ℝ, ℝ))) := by
    have h2 : e.symm (2 : C(Y, ℝ)) = 2 := by
      rw [show (2 : C(Y, ℝ)) = 1 + 1 by norm_num, map_add, map_one]; norm_num
    rw [← h2]; exact h2Y.map e.symm.toRingHom
  obtain ⟨u, hu⟩ := hunit
  obtain ⟨n, hn⟩ := Subring.mem_bot.mp (u⁻¹ : (⊥ : Subring C(ℝ, ℝ))ˣ).val.property
  have h0 : (2 : ℝ) * (n : ℝ) = 1 := by
    have h := congrArg (fun k : (⊥ : Subring C(ℝ, ℝ)) ↦ k.val 0) u.mul_inv
    have h2b : ((2 : (⊥ : Subring C(ℝ, ℝ))) : C(ℝ, ℝ)) 0 = 2 := by
      rw [show (2 : (⊥ : Subring C(ℝ, ℝ))) = 1 + 1 by norm_num]; simp; norm_num
    simpa [hu, h2b, ← hn] using h
  have h2 : (2 * n : ℤ) = 1 := by exact_mod_cast h0
  omega

namespace IsIntermediateRing

/-- **De--Acharyya surjectivity theorem**: if an intermediate ring $A \in \Sigma(X)$ admits a ring
isomorphism $A \simeq+* C(Y, \mathbb{R})$ to *any* topological space $Y$ (in any universe), then
the canonical restriction homomorphism `upsilonARestrictHom A : A →+* C(upsilonA A, ℝ)` is
surjective. -/
theorem surjective_upsilonARestrictHom_of_ringEquiv {Y : Type v} [TopologicalSpace Y]
    {A : Subring C(X, ℝ)} [hA : IsIntermediateRing A] (e : A ≃+* C(Y, ℝ)) :
    Function.Surjective (upsilonARestrictHom A) := by
  have : NormalSpace (StoneCech X) := NormalSpace.of_compactSpace_r1Space
  let ι : ContinuousMap.boundedSubring X →+* A := Subring.inclusion hA.boundedSubring_le
  let eβ := boundedStoneCechEquiv X
  have hex : ∀ y : Y, ∃! p : upsilonA A, ∀ f : A, (e f) y = upsilonARestrictHom A f p := fun y ↦
    existsUnique_upsilonA_of_ringHom (((ContinuousMap.evalAlgHom ℝ ℝ y).toRingHom).comp e.toRingHom)
  let τ : Y → upsilonA A := fun y ↦ (hex y).choose
  have hτ : ∀ (y : Y) (f : A), (e f) y = upsilonARestrictHom A f (τ y) :=
    fun y ↦ (hex y).choose_spec.1
  have hτ_cont : Continuous τ := by
    refine continuous_induced_rng.mpr (continuous_def.mpr fun U hUo ↦
      isOpen_iff_mem_nhds.mpr fun y hy ↦ ?_)
    obtain ⟨φ₀, hφ₀c, hφ₀y, hφ₀U⟩ :=
      CompletelyRegularSpace.completely_regular_isOpen (τ y).val U hUo hy
    let φ : C(StoneCech X, ℝ) := ⟨fun q ↦ (φ₀ q : ℝ), continuous_subtypeVal.comp hφ₀c⟩
    let fA : A := ι (eβ.symm φ)
    have hcomp : ∀ z : Y, φ (τ z).val = (e fA) z := fun z ↦ by
      rw [hτ z fA]; exact (upsilonARestrictHom_boundedStoneCechEquiv_symm φ (τ z)).symm
    have hmem : y ∈ (e fA) ⁻¹' Set.Iio (1 : ℝ) := by
      change (e fA) y < 1; rw [← hcomp y]; change (φ₀ (τ y).val : ℝ) < 1; rw [hφ₀y]; norm_num
    refine Filter.mem_of_superset ((isOpen_Iio.preimage (e fA).continuous).mem_nhds hmem)
      fun z hz ↦ ?_
    by_contra hzU
    have hlt : (e fA) z < 1 := hz
    rw [← hcomp z, show φ (τ z).val = 1 from congrArg Subtype.val (hφ₀U hzU)] at hlt
    exact lt_irrefl (1 : ℝ) hlt
  have hτ_dense : DenseRange τ := fun p ↦ by
    by_contra hp
    have hp_val : p.val ∉ closure (Subtype.val '' Set.range τ) := fun hcl ↦
      hp (by rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]; exact hcl)
    obtain ⟨φ₀, hφ₀c, hφ₀p, hφ₀cl⟩ := CompletelyRegularSpace.completely_regular p.val
      (closure (Subtype.val '' Set.range τ)) isClosed_closure hp_val
    let φ : C(StoneCech X, ℝ) :=
      ⟨fun q ↦ 1 - (φ₀ q : ℝ), continuous_const.sub (continuous_subtypeVal.comp hφ₀c)⟩
    let fA : A := ι (eβ.symm φ)
    have hef0 : e fA = 0 := by
      ext y
      rw [hτ y fA, show upsilonARestrictHom A fA (τ y) = φ (τ y).val from
        upsilonARestrictHom_boundedStoneCechEquiv_symm (A := A) φ (τ y)]
      have h1 : (φ₀ (τ y).val : ℝ) = 1 :=
        congrArg Subtype.val (hφ₀cl (subset_closure ⟨τ y, ⟨y, rfl⟩, rfl⟩))
      simp [φ, h1]
    have hfA0 : fA = 0 := e.injective (hef0.trans e.map_zero.symm)
    have hφ0 : φ = 0 := by
      have hb0 : eβ.symm φ = 0 := Subtype.ext (congrArg (Subtype.val : A → C(X, ℝ)) hfA0)
      simpa using congrArg eβ hb0
    exact one_ne_zero ((by simp [φ, hφ₀p] : φ p.val = 1).symm.trans
      (congrArg (fun k : C(StoneCech X, ℝ) ↦ k p.val) hφ0))
  intro g
  let f : A := e.symm (g.comp ⟨τ, hτ_cont⟩)
  refine ⟨f, DFunLike.coe_injective <| hτ_dense.equalizer
    (upsilonARestrictHom A f).continuous g.continuous <| funext fun y ↦ ?_⟩
  change upsilonARestrictHom A f (τ y) = g (τ y)
  rw [← hτ y f]; simp [f]

/-- Canonical ring isomorphism $A \simeq+* C(\upsilon_A X, \mathbb{R})$ constructed from
surjectivity of `upsilonARestrictHom A`. -/
noncomputable def upsilonARingEquivOfSurjective {A : Subring C(X, ℝ)}
    (hs : Function.Surjective (upsilonARestrictHom A)) : A ≃+* C(upsilonA A, ℝ) :=
  RingEquiv.ofBijective (upsilonARestrictHom A) ⟨upsilonARestrictHom_injective A, hs⟩

/-- Pointwise evaluation of `upsilonARingEquivOfSurjective`. -/
@[simp] theorem upsilonARingEquivOfSurjective_apply {A : Subring C(X, ℝ)}
    (hs : Function.Surjective (upsilonARestrictHom A)) (f : A) :
    upsilonARingEquivOfSurjective hs f = upsilonARestrictHom A f := rfl

/-- **De--Acharyya theorem (surjectivity form)**: an intermediate ring $A \in \Sigma(X)$ is
$C$-type if and only if the canonical restriction homomorphism
$A \to C(\upsilon_A X, \mathbb{R})$ is surjective. -/
theorem isCType_iff_surjective_upsilonARestrictHom {A : Subring C(X, ℝ)} [IsIntermediateRing A] :
    IsCType A ↔ Function.Surjective (upsilonARestrictHom A) := by
  refine ⟨fun ⟨_, _, _, ⟨e⟩⟩ ↦ surjective_upsilonARestrictHom_of_ringEquiv e, fun hs ↦ ?_⟩
  have : NormalSpace (StoneCech X) := NormalSpace.of_compactSpace_r1Space
  exact ⟨upsilonA A, inferInstance, IsEmbedding.subtypeVal.t35Space,
    ⟨upsilonARingEquivOfSurjective hs⟩⟩

/-- **De--Acharyya (2006) theorem**: an intermediate ring $A \in \Sigma(X)$ is $C$-type if and
only if $A \cong C(\upsilon_A X, \mathbb{R})$. -/
theorem isCType_iff_upsilonA {A : Subring C(X, ℝ)} [IsIntermediateRing A] :
    IsCType A ↔ Nonempty (A ≃+* C(upsilonA A, ℝ)) := by
  rw [isCType_iff_surjective_upsilonARestrictHom]
  exact ⟨fun hs ↦ ⟨upsilonARingEquivOfSurjective hs⟩,
    fun ⟨e⟩ ↦ surjective_upsilonARestrictHom_of_ringEquiv e⟩

end IsIntermediateRing

end CTypeAndDeAcharyya

/-! ### 3. Domínguez--Gómez--Mulero theorem: $C^*(X) + I$ is $C$-type -/

section BoundedAddIdeal

variable {X : Type*} [TopologicalSpace X]

/-- The intermediate ring $C^*(X) + I := \{b + j \mid b \in C^*(X),\; j \in I\}$ associated to an
ideal $I$ of $C(X, \mathbb{R})$. -/
def boundedAddIdeal (I : Ideal C(X, ℝ)) : Subring C(X, ℝ) where
  carrier := {f : C(X, ℝ) | ∃ b ∈ boundedSubring X, ∃ j ∈ I, f = b + j}
  zero_mem' := ⟨0, (boundedSubring X).zero_mem, 0, I.zero_mem, by simp⟩
  one_mem' := ⟨1, (boundedSubring X).one_mem, 0, I.zero_mem, by simp⟩
  add_mem' := by
    rintro _ _ ⟨b₁, hb₁, j₁, hj₁, rfl⟩ ⟨b₂, hb₂, j₂, hj₂, rfl⟩
    exact ⟨b₁ + b₂, (boundedSubring X).add_mem hb₁ hb₂, j₁ + j₂, I.add_mem hj₁ hj₂, by ring⟩
  neg_mem' := by
    rintro _ ⟨b, hb, j, hj, rfl⟩
    exact ⟨-b, (boundedSubring X).neg_mem hb, -j, I.neg_mem hj, by ring⟩
  mul_mem' := by
    rintro _ _ ⟨b₁, hb₁, j₁, hj₁, rfl⟩ ⟨b₂, hb₂, j₂, hj₂, rfl⟩
    refine ⟨b₁ * b₂, (boundedSubring X).mul_mem hb₁ hb₂, b₁ * j₂ + j₁ * b₂ + j₁ * j₂, ?_, by ring⟩
    exact I.add_mem (I.add_mem (I.mul_mem_left b₁ hj₂) (I.mul_mem_right b₂ hj₁))
      (I.mul_mem_left j₁ hj₂)

/-- Definitional unfolding of `ContinuousMap.boundedAddIdeal`. -/
lemma boundedAddIdeal_def (I : Ideal C(X, ℝ)) :
    (boundedAddIdeal I : Set C(X, ℝ)) =
      {f : C(X, ℝ) | ∃ b ∈ boundedSubring X, ∃ j ∈ I, f = b + j} := rfl

/-- Membership characterization for `ContinuousMap.boundedAddIdeal`. -/
@[simp, grind =] theorem mem_boundedAddIdeal_iff {I : Ideal C(X, ℝ)} {f : C(X, ℝ)} :
    f ∈ boundedAddIdeal I ↔ ∃ b ∈ boundedSubring X, ∃ j ∈ I, f = b + j := Iff.rfl

/-- For every ideal $I$ of $C(X, \mathbb{R})$, $C^*(X) + I$ is an intermediate ring. -/
instance instIsIntermediateRingBoundedAddIdeal (I : Ideal C(X, ℝ)) :
    IsIntermediateRing (boundedAddIdeal I) :=
  ⟨fun b hb ↦ ⟨b, hb, 0, I.zero_mem, by simp⟩⟩

/-- For the zero ideal $\bot$, $C^*(X) + \bot = C^*(X)$. -/
@[simp] theorem boundedAddIdeal_bot : boundedAddIdeal (⊥ : Ideal C(X, ℝ)) = boundedSubring X := by
  ext f; simp

/-- For the improper ideal $\top$, $C^*(X) + \top = C(X, \mathbb{R})$. -/
@[simp] theorem boundedAddIdeal_top : boundedAddIdeal (⊤ : Ideal C(X, ℝ)) = ⊤ := by
  ext f
  simp only [mem_boundedAddIdeal_iff, Submodule.mem_top, true_and, Subring.mem_top, iff_true]
  exact ⟨0, (boundedSubring X).zero_mem, f, by simp⟩

end BoundedAddIdeal

section DominguezGomezMulero

variable {X : Type u} [TopologicalSpace X]

/-- **Domínguez--Gómez--Mulero (1997) theorem**: for every topological space $X$ and every ideal
$I$ of $C(X, \mathbb{R})$, the intermediate ring $C^*(X) + I$ is $C$-type. -/
theorem isCType_boundedAddIdeal (I : Ideal C(X, ℝ)) : IsCType (boundedAddIdeal I) := by
  classical
  rw [IsIntermediateRing.isCType_iff_surjective_upsilonARestrictHom]
  intro g
  let A := boundedAddIdeal I
  let f : C(X, ℝ) := g.comp ⟨fun x ↦ ⟨stoneCechUnit x, stoneCechUnit_mem_upsilonA A x⟩,
    continuous_stoneCechUnit.subtype_mk _⟩
  have hf_on_ups : ∀ p : upsilonA A, stoneRealExt f p.val = (g p : OnePoint ℝ) :=
    congrFun ((denseRange_stoneCechUnitToUpsilonA A).equalizer
      ((stoneRealExt f).continuous.comp continuous_subtypeVal)
      (OnePoint.continuous_coe.comp g.continuous) <|
      funext fun x ↦ by simp [f, stoneRealExt_stoneCechUnit])
  let U : I → Set (StoneCech X) := fun j ↦
    (stoneRealExt (j.val ^ 2)) ⁻¹' ((↑) '' Set.Icc (-1 : ℝ) 1)ᶜ
  have hK_cov : (stoneRealExt f) ⁻¹' {∞} ⊆ ⋃ j : I, U j := fun p hpK ↦ by
    have hp_not : p ∉ upsilonA A := fun hpA ↦
      OnePoint.coe_ne_infty (g ⟨p, hpA⟩) ((hf_on_ups ⟨p, hpA⟩).symm.trans hpK)
    rw [mem_upsilonA_iff] at hp_not; push Not at hp_not
    obtain ⟨a, haA, ha_inf⟩ := hp_not
    obtain ⟨b, hb, j, hjI, rfl⟩ := mem_boundedAddIdeal_iff.mp haA
    have hj_inf : stoneRealExt j p = ∞ := by
      by_contra hj_fin
      obtain ⟨rb, hrb⟩ :=
        OnePoint.ne_infty_iff_exists.mp (stoneRealExt_ne_infty_of_mem_boundedSubring hb p)
      obtain ⟨rj, hrj⟩ := OnePoint.ne_infty_iff_exists.mp hj_fin
      exact OnePoint.coe_ne_infty (rb + rj)
        ((stoneRealExt_add_of_eq_coe hrb.symm hrj.symm).symm.trans ha_inf)
    have hj2_inf : stoneRealExt (j ^ 2) p = ∞ := by
      rw [stoneRealExt_eq_infty_iff_eventually]; intro M
      filter_upwards [(stoneRealExt_eq_infty_iff_eventually j p).mp hj_inf (max M 1)] with x hx
      rw [pow_apply, abs_pow]; nlinarith [le_max_left M 1, le_max_right M 1]
    refine Set.mem_iUnion.mpr ⟨⟨j, hjI⟩, ?_⟩
    change stoneRealExt (j ^ 2) p ∉ ((↑) '' Set.Icc (-1 : ℝ) 1 : Set (OnePoint ℝ))
    rw [hj2_inf]; exact OnePoint.infty_notMem_image_coe
  obtain ⟨F, hKF⟩ :=
    (OnePoint.isClosed_infty.preimage (stoneRealExt f).continuous).isCompact.elim_finite_subcover U
      (fun j ↦ (OnePoint.isOpen_compl_image_coe.mpr ⟨isClosed_Icc, isCompact_Icc⟩).preimage
        (stoneRealExt (j.val ^ 2)).continuous) hK_cov
  let s : C(X, ℝ) := ∑ j ∈ F, j.val ^ 2
  have hsI : s ∈ I := I.sum_mem fun j _ ↦ by simpa [sq] using I.mul_mem_left j.val j.property
  have hs_nonneg : ∀ x : X, 0 ≤ s x := fun x ↦ by
    rw [show s x =
        ∑ j ∈ F, (j.val x) ^ 2 by simp [s]]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let L : Set (StoneCech X) := (stoneRealExt s) ⁻¹' ((↑) '' Set.Icc (0 : ℝ) 1)
  have hL_fin : ∀ p ∈ L, stoneRealExt f p ≠ ∞ := fun p hpL hpK ↦ by
    obtain ⟨j, hjF, hpU⟩ := Set.mem_iUnion₂.mp (hKF hpK)
    obtain ⟨r, hr_icc, hr_eq⟩ := hpL
    have : NeBot (comap (stoneCechUnit (α := X)) (𝓝 p)) := neBot_comap_stoneCechUnit p
    have hs_ten := (stoneRealExt_eq_coe_iff_tendsto s p r).mp hr_eq.symm
    have hle_s : ∀ x : X, (j.val ^ 2) x ≤ s x := fun x ↦ by
      rw [show s x = ∑ k ∈ F, (k.val x) ^ 2 by simp [s]]
      exact Finset.single_le_sum (f := fun k : I ↦ (k.val x) ^ 2) (fun _ _ ↦ sq_nonneg _) hjF
    have hj2_ne_inf : stoneRealExt (j.val ^ 2) p ≠ ∞ := fun hinf ↦ by
      have hgt := (stoneRealExt_eq_infty_iff_eventually (j.val ^ 2) p).mp hinf (r + 1)
      obtain ⟨x, hx1, hx2⟩ := (hgt.and (hs_ten (Iio_mem_nhds (lt_add_one r)))).exists
      rw [abs_of_nonneg (sq_nonneg _)] at hx1; linarith [hle_s x, Set.mem_Iio.mp hx2]
    obtain ⟨t, ht_eq⟩ := OnePoint.ne_infty_iff_exists.mp hj2_ne_inf
    have ht_ten : Tendsto (⇑(j.val ^ 2)) (comap stoneCechUnit (𝓝 p)) (𝓝 t) :=
      (stoneRealExt_eq_coe_iff_tendsto (j.val ^ 2) p t).mp ht_eq.symm
    have ht0 : 0 ≤ t := ge_of_tendsto ht_ten (Eventually.of_forall fun _ ↦ sq_nonneg _)
    exact hpU ⟨t, ⟨by linarith, (le_of_tendsto_of_tendsto' ht_ten hs_ten hle_s).trans hr_icc.2⟩,
      ht_eq⟩
  have hL_bdd : Bornology.IsBounded
      (Set.range (fun p : L ↦ (stoneRealExt f p.val).elim (0 : ℝ) id)) := by
    have : CompactSpace L := isCompact_iff_compactSpace.mp
      ((OnePoint.isClosed_image_coe.mpr ⟨isClosed_Icc, isCompact_Icc⟩).preimage
        (stoneRealExt s).continuous).isCompact
    exact (isCompact_range (continuous_elim_stoneRealExt_of_subset hL_fin)).isBounded
  obtain ⟨M₀, hM₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hL_bdd
  let M : ℝ := max M₀ 0
  have hf_le_M : ∀ x : X, s x ≤ 1 → |f x| ≤ M := fun x hsx ↦ by
    have hxL : stoneCechUnit x ∈ L :=
      ⟨s x, ⟨hs_nonneg x, hsx⟩, (stoneRealExt_stoneCechUnit s x).symm⟩
    have hmem := Metric.mem_closedBall.mp (hM₀ ⟨⟨stoneCechUnit x, hxL⟩, rfl⟩)
    dsimp only at hmem; rw [dist_zero_right, Real.norm_eq_abs, stoneRealExt_stoneCechUnit] at hmem
    exact hmem.trans (le_max_left M₀ 0)
  let b : C(X, ℝ) :=
    ⟨fun x ↦ max (-M) (min M (f x)), continuous_const.max (continuous_const.min f.continuous)⟩
  have hb_bdd : b ∈ boundedSubring X := mem_boundedSubring_iff.mpr ⟨M, fun _ ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith [le_max_right M₀ 0]) (min_le_left _ _)⟩⟩
  have hfb_eq : ∀ x : X, s x ≤ 1 → f x = b x := fun x hsx ↦ by
    obtain ⟨h1, h2⟩ := abs_le.mp (hf_le_M x hsx); simp [b, min_eq_right h2, max_eq_right h1]
  let kFun : X → ℝ := fun x ↦ if s x ≤ 1 / 2 then 0 else (f x - b x) / s x
  have hk_cont : Continuous kFun := continuous_iff_continuousAt.mpr fun x₀ ↦ by
    by_cases hs₀ : s x₀ < 1
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(isOpen_lt s.continuous continuous_const).mem_nhds hs₀] with x hx
      have h0 : f x - b x = 0 := sub_eq_zero.mpr (hfb_eq x hx.le)
      dsimp only [kFun]; split_ifs <;> simp [h0]
    · push Not at hs₀
      refine ((f.continuous.sub b.continuous).continuousAt.div
        s.continuous.continuousAt (by linarith)).congr ?_
      filter_upwards [(isOpen_lt continuous_const s.continuous).mem_nhds
        (by linarith : (1 / 2 : ℝ) < s x₀)] with x hx
      exact (ite_eq_right_iff.mpr fun h ↦ False.elim (not_le.mpr hx h)).symm
  let k : C(X, ℝ) := ⟨kFun, hk_cont⟩
  have hf_eq : f = b + k * s := by
    ext x
    simp only [add_apply, mul_apply, k, ContinuousMap.coe_mk, kFun]
    split_ifs with hsx
    · rw [zero_mul, add_zero]; exact hfb_eq x (by linarith)
    · rw [div_mul_cancel₀ _ (by linarith [not_le.mp hsx]), add_sub_cancel]
  have hfA : f ∈ A := mem_boundedAddIdeal_iff.mpr ⟨b, hb_bdd, k * s, I.mul_mem_left k hsI, hf_eq⟩
  refine ⟨⟨f, hfA⟩, DFunLike.coe_injective <| (denseRange_stoneCechUnitToUpsilonA A).equalizer
    (upsilonARestrictHom A ⟨f, hfA⟩).continuous g.continuous <| funext fun x ↦ by simp [f]⟩

end DominguezGomezMulero

/-! ### 4. Acharyya--Bag--Bhunia--Rooj characterization via pseudocompactness -/

section ABBR

private lemma exists_clusterPt_seq {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (s : ℕ → Z) : ∃ p : Z, ∀ U ∈ 𝓝 p, ∀ N : ℕ, ∃ m ≥ N, s m ∈ U := by
  let K : ℕ → Set Z := fun N ↦ closure (s '' Set.Ici N)
  have hinter : (⋂ N : ℕ, K N).Nonempty := by
    by_contra hempty
    have hdisj : Disjoint (Set.univ : Set Z) (⋂ N : ℕ, K N) :=
      Set.disjoint_iff_inter_eq_empty.mpr <| by
        rw [Set.univ_inter]; exact Set.not_nonempty_iff_eq_empty.mp hempty
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subfamily_closed K (fun _ ↦ isClosed_closure) hdisj
    exact Set.disjoint_left.mp hF (Set.mem_univ _) <| Set.mem_iInter₂.mpr fun N hNF ↦
      subset_closure ⟨F.sup id, Finset.le_sup (f := id) hNF, rfl⟩
  obtain ⟨p, hp⟩ := hinter
  refine ⟨p, fun U hU N ↦ ?_⟩
  obtain ⟨_, ⟨hqU, ⟨m, hmN, rfl⟩⟩⟩ := mem_closure_iff_nhds.mp (Set.mem_iInter.mp hp N) U hU
  exact ⟨m, hmN, hqU⟩

private lemma stoneRealExt_eq_coe_of_clusterPt {X : Type*} [TopologicalSpace X] {f : C(X, ℝ)}
    {s : ℕ → StoneCech X} {p : StoneCech X} {a : ℝ}
    (hp : ∀ U ∈ 𝓝 p, ∀ N : ℕ, ∃ m ≥ N, s m ∈ U)
    (hconst : ∀ m : ℕ, stoneRealExt f (s m) = (a : OnePoint ℝ)) :
    stoneRealExt f p = (a : OnePoint ℝ) := by
  by_contra hne
  obtain ⟨m, -, hm⟩ := hp _ ((isClosed_singleton.isOpen_compl.preimage
    (stoneRealExt f).continuous).mem_nhds hne) 0
  exact hm (hconst m)

private lemma stoneRealExt_eq_infty_of_clusterPt {X : Type*} [TopologicalSpace X] {f : C(X, ℝ)}
    {s : ℕ → StoneCech X} {p : StoneCech X}
    (hp : ∀ U ∈ 𝓝 p, ∀ N : ℕ, ∃ m ≥ N, s m ∈ U)
    (hval : ∀ m : ℕ, stoneRealExt f (s m) = OnePoint.some ((m : ℝ) + 1)) :
    stoneRealExt f p = ∞ := by
  by_contra hne
  obtain ⟨a, ha⟩ := OnePoint.ne_infty_iff_exists.mp hne
  have hnhds : (stoneRealExt f) ⁻¹' ((↑) '' Metric.ball a 1) ∈ 𝓝 p :=
    ((OnePoint.isOpen_image_coe.mpr Metric.isOpen_ball).preimage
      (stoneRealExt f).continuous).mem_nhds ⟨a, Metric.mem_ball_self zero_lt_one, ha⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (|a| + 1)
  obtain ⟨m, hmN, r, hr_ball, hr_eq⟩ := hp _ hnhds N
  rw [show r = (m : ℝ) + 1 from OnePoint.coe_injective (hr_eq.trans (hval m)),
    Metric.mem_ball, Real.dist_eq] at hr_ball
  have hmN' : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hmN
  linarith [le_abs_self a, abs_lt.mp hr_ball]

private noncomputable def subringFiniteOn {X : Type u} [TopologicalSpace X]
    (Y : Set (StoneCech X)) : Subring C(X, ℝ) where
  carrier := {f : C(X, ℝ) | ∀ p ∈ Y, stoneRealExt f p ≠ ∞}
  zero_mem' := fun p _ ↦ stoneRealExt_ne_infty_of_mem_boundedSubring (boundedSubring X).zero_mem p
  one_mem' := fun p _ ↦ stoneRealExt_ne_infty_of_mem_boundedSubring (boundedSubring X).one_mem p
  add_mem' := fun hf₁ hf₂ p hpY ↦ by
    obtain ⟨_, h₁⟩ := OnePoint.ne_infty_iff_exists.mp (hf₁ p hpY)
    obtain ⟨_, h₂⟩ := OnePoint.ne_infty_iff_exists.mp (hf₂ p hpY)
    rw [stoneRealExt_add_of_eq_coe h₁.symm h₂.symm]; exact OnePoint.coe_ne_infty _
  neg_mem' := fun {f₁} hf₁ p hpY ↦ by
    obtain ⟨a₁, h₁⟩ := OnePoint.ne_infty_iff_exists.mp (hf₁ p hpY)
    rw [(stoneRealExt_eq_coe_iff_tendsto (-f₁) p (-a₁)).mpr
      ((stoneRealExt_eq_coe_iff_tendsto f₁ p a₁).mp h₁.symm).neg]
    exact OnePoint.coe_ne_infty _
  mul_mem' := fun {f₁ f₂} hf₁ hf₂ p hpY ↦ by
    obtain ⟨a₁, h₁⟩ := OnePoint.ne_infty_iff_exists.mp (hf₁ p hpY)
    obtain ⟨a₂, h₂⟩ := OnePoint.ne_infty_iff_exists.mp (hf₂ p hpY)
    rw [(stoneRealExt_eq_coe_iff_tendsto (f₁ * f₂) p (a₁ * a₂)).mpr <|
      ((stoneRealExt_eq_coe_iff_tendsto f₁ p a₁).mp h₁.symm).mul
        ((stoneRealExt_eq_coe_iff_tendsto f₂ p a₂).mp h₂.symm)]
    exact OnePoint.coe_ne_infty _

private lemma isCType_subringFiniteOn {X : Type u} [TopologicalSpace X] {Y : Set (StoneCech X)} :
    IsCType (subringFiniteOn Y) := by
  let A := subringFiniteOn Y
  have : IsIntermediateRing A := ⟨fun _ hb p _ ↦ stoneRealExt_ne_infty_of_mem_boundedSubring hb p⟩
  rw [IsIntermediateRing.isCType_iff_surjective_upsilonARestrictHom]
  intro ψ
  let f : C(X, ℝ) := ψ.comp
    ⟨fun x ↦ ⟨stoneCechUnit x, stoneCechUnit_mem_upsilonA A x⟩,
      continuous_stoneCechUnit.subtype_mk _⟩
  have heq : (fun p : upsilonA A ↦ stoneRealExt f p.val) =
      fun p : upsilonA A ↦ (ψ p : OnePoint ℝ) :=
    (denseRange_stoneCechUnitToUpsilonA A).equalizer
      ((stoneRealExt f).continuous.comp continuous_subtypeVal)
      (OnePoint.continuous_coe.comp ψ.continuous) <|
      funext fun x ↦ by simp [f, stoneRealExt_stoneCechUnit]
  have hfA : f ∈ A := fun p hpY ↦ by
    rw [congrFun heq ⟨p, fun _ hhA ↦ hhA p hpY⟩]; exact OnePoint.coe_ne_infty _
  refine ⟨⟨f, hfA⟩, DFunLike.coe_injective <| (denseRange_stoneCechUnitToUpsilonA A).equalizer
    (upsilonARestrictHom A ⟨f, hfA⟩).continuous ψ.continuous <| funext fun x ↦ by simp [f]⟩

private lemma exists_bump_pair_of_not_isPseudocompact {X : Type u} [TopologicalSpace X]
    [CompletelyRegularSpace X] (hnp : ¬ TopologicalSpace.IsPseudocompact X) :
    ∃ (xSeq : ℕ → X) (u g : C(X, ℝ)),
      (∀ n m : ℕ, u (xSeq (Nat.pair n m)) = (n : ℝ) + 1) ∧
      (∀ n m : ℕ, g (xSeq (Nat.pair n m)) = (m : ℝ) + 1) := by
  classical
  have hraw : ∃ f : C(X, ℝ), ¬ Bornology.IsBounded (Set.range f) := by
    by_contra hall; push Not at hall; exact hnp (TopologicalSpace.isPseudocompact_iff.mpr hall)
  obtain ⟨f_raw, hf_raw⟩ := hraw
  let f₀ : C(X, ℝ) := ⟨fun x ↦ |f_raw x|, f_raw.continuous.abs⟩
  have hf₀_unb : ∀ M : ℝ, ∃ x : X, M < f₀ x := fun M ↦ by
    by_contra hle; push Not at hle
    exact hf_raw (mem_boundedSubring_iff_isBounded_range.mp (mem_boundedSubring_iff.mpr ⟨M, hle⟩))
  let xSeq : ℕ → X := Nat.rec (Classical.choose (hf₀_unb 0)) fun _ prev ↦
    Classical.choose (hf₀_unb (f₀ prev + 2))
  have hx_step : ∀ k : ℕ, f₀ (xSeq k) + 2 < f₀ (xSeq (k + 1)) := fun k ↦
    Classical.choose_spec (hf₀_unb (f₀ (xSeq k) + 2))
  have hx_gap : ∀ {k l : ℕ}, k < l → f₀ (xSeq k) + 2 ≤ f₀ (xSeq l) := fun {k l} hkl ↦ by
    induction hkl with
    | refl => exact (hx_step k).le
    | @step m _ ih => linarith [hx_step m]
  have hx_sep : ∀ {k l : ℕ}, k ≠ l → 2 ≤ |f₀ (xSeq k) - f₀ (xSeq l)| := fun {k l} hne ↦ by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [abs_sub_comm, abs_of_nonneg (by linarith [hx_gap hlt])]; linarith [hx_gap hlt]
    · rw [abs_of_nonneg (by linarith [hx_gap hgt])]; linarith [hx_gap hgt]
  let W : ℕ → Set X := fun k ↦ {y : X | |f₀ y - f₀ (xSeq k)| < 1 / 2}
  have hW_open : ∀ k : ℕ, IsOpen (W k) := fun k ↦
    isOpen_lt (f₀.continuous.sub continuous_const).abs continuous_const
  have hxW : ∀ k : ℕ, xSeq k ∈ W k := fun k ↦ by
    change |f₀ (xSeq k) - f₀ (xSeq k)| < 1 / 2; rw [sub_self, abs_zero]; norm_num
  have hnbhd : ∀ (y₀ : X) {k l : ℕ} {z₁ z₂ : X},
      |f₀ z₁ - f₀ y₀| < 1 / 2 → z₁ ∈ W k → |f₀ z₂ - f₀ y₀| < 1 / 2 → z₂ ∈ W l → k = l := by
    intro y₀ k l z₁ z₂ hz₁ hk₁ hz₂ hl₂
    by_contra hne
    have h1 := abs_sub_le (f₀ (xSeq k)) (f₀ z₁) (f₀ (xSeq l))
    have h2 := abs_sub_le (f₀ z₁) (f₀ y₀) (f₀ (xSeq l))
    have h3 := abs_sub_le (f₀ y₀) (f₀ z₂) (f₀ (xSeq l))
    rw [abs_sub_comm (f₀ (xSeq k)) (f₀ z₁)] at h1; rw [abs_sub_comm (f₀ y₀) (f₀ z₂)] at h3
    have hk1 : |f₀ z₁ - f₀ (xSeq k)| < 1 / 2 := hk₁
    have hl2 : |f₀ z₂ - f₀ (xSeq l)| < 1 / 2 := hl₂
    linarith [hx_sep hne]
  choose φ _ hφ_one _ hφ_zero using fun k ↦
    exists_mem_eq_one_cozeroSet_subset (hW_open k) (hxW k)
  let mkBumpSum (c : ℕ → ℝ) : C(X, ℝ) :=
    ⟨fun y ↦ ∑' k : ℕ, c k * φ k y, continuous_iff_continuousAt.mpr fun y₀ ↦ by
      let V : Set X := {y : X | |f₀ y - f₀ y₀| < 1 / 2}
      have hVo : IsOpen V := isOpen_lt (f₀.continuous.sub continuous_const).abs continuous_const
      have hy₀V : y₀ ∈ V := by
        change |f₀ y₀ - f₀ y₀| < 1 / 2; rw [sub_self, abs_zero]; norm_num
      by_cases hhit : ∃ k : ℕ, (V ∩ W k).Nonempty
      · obtain ⟨k, z, hzV, hzWk⟩ := hhit
        have hck : ContinuousAt (fun y ↦ c k * φ k y) y₀ :=
          ((continuous_const (y := c k)).mul (φ k).continuous).continuousAt
        refine hck.congr ?_
        filter_upwards [hVo.mem_nhds hy₀V] with y hyV
        symm; refine tsum_eq_single k fun l hlk ↦ ?_
        rw [hφ_zero l y (fun hyWl ↦ hlk (hnbhd y₀ hyV hyWl hzV hzWk)), mul_zero]
      · push Not at hhit
        refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [hVo.mem_nhds hy₀V] with y hyV
        have hzero : ∀ l : ℕ, c l * φ l y = 0 := fun l ↦ by
          simp [hφ_zero l y fun hyWl ↦ Set.not_nonempty_iff_eq_empty.mpr (hhit l) ⟨y, hyV, hyWl⟩]
        simp [hzero]⟩
  have hmk_at : ∀ (c : ℕ → ℝ) (k : ℕ), mkBumpSum c (xSeq k) = c k := fun c k ↦ by
    change (∑' l : ℕ, c l * φ l (xSeq k)) = c k
    rw [tsum_eq_single k]; · rw [hφ_one k, mul_one]
    · intro l hlk
      have hx0 : |f₀ (xSeq k) - f₀ (xSeq k)| < 1 / 2 := by rw [sub_self, abs_zero]; norm_num
      rw [hφ_zero l (xSeq k) (fun hxWl ↦ hlk (hnbhd (xSeq k) hx0 hxWl hx0 (hxW k))), mul_zero]
  exact ⟨xSeq, mkBumpSum (fun k ↦ ((Nat.unpair k).1 : ℝ) + 1),
    mkBumpSum (fun k ↦ ((Nat.unpair k).2 : ℝ) + 1),
    fun n m ↦ by simp [hmk_at], fun n m ↦ by simp [hmk_at]⟩

/-- **Acharyya--Bag--Bhunia--Rooj (2019) construction**: on any non-pseudocompact completely
regular space $X$, there exists a $C$-type intermediate ring $A \in \Sigma(X)$ that is not of the
form $C^*(X) + I$ for any ideal $I$ of $C(X, \mathbb{R})$. -/
theorem exists_isCType_not_eq_boundedAddIdeal_of_not_isPseudocompact {X : Type u}
    [TopologicalSpace X] [CompletelyRegularSpace X]
    (hnp : ¬ TopologicalSpace.IsPseudocompact X) :
    ∃ A : Subring C(X, ℝ), IsIntermediateRing A ∧ IsCType A ∧
      ∀ I : Ideal C(X, ℝ), A ≠ boundedAddIdeal I := by
  obtain ⟨xSeq, u, g, hu_at, hg_at⟩ := exists_bump_pair_of_not_isPseudocompact hnp
  let Y : Set (StoneCech X) := {p : StoneCech X | stoneRealExt u p ≠ ∞}
  let A : Subring C(X, ℝ) := subringFiniteOn Y
  have hA_int : IsIntermediateRing A :=
    ⟨fun _ hb p _ ↦ stoneRealExt_ne_infty_of_mem_boundedSubring hb p⟩
  refine ⟨A, hA_int, isCType_subringFiniteOn, fun I hAI ↦ ?_⟩
  have huA : u ∈ A := fun _ hpY ↦ hpY
  rw [hAI] at huA
  obtain ⟨b, hb, h, hhI, hu_eq⟩ := mem_boundedAddIdeal_iff.mp huA
  choose pSeq hpSeq using fun n : ℕ ↦
    exists_clusterPt_seq (fun m : ℕ ↦ stoneCechUnit (xSeq (Nat.pair n m)))
  have hu_p : ∀ n : ℕ, stoneRealExt u (pSeq n) = OnePoint.some ((n : ℝ) + 1) := fun n ↦
    stoneRealExt_eq_coe_of_clusterPt (hpSeq n) fun m ↦ by rw [stoneRealExt_stoneCechUnit, hu_at n m]
  have hg_p : ∀ n : ℕ, stoneRealExt g (pSeq n) = ∞ := fun n ↦
    stoneRealExt_eq_infty_of_clusterPt (hpSeq n) fun m ↦ by
      rw [stoneRealExt_stoneCechUnit, hg_at n m]
  have hh_p : ∀ n : ℕ, stoneRealExt h (pSeq n) = ((0 : ℝ) : OnePoint ℝ) := fun n ↦ by
    have hghA : g * h ∈ A := by
      rw [hAI]
      exact mem_boundedAddIdeal_iff.mpr
        ⟨0, (boundedSubring X).zero_mem, g * h, I.mul_mem_left g hhI, by simp⟩
    have hpY : pSeq n ∈ Y := by
      change stoneRealExt u (pSeq n) ≠ ∞; rw [hu_p n]; exact OnePoint.coe_ne_infty _
    exact stoneRealExt_eq_zero_of_mul_ne_infty (hg_p n) (hghA (pSeq n) hpY)
  obtain ⟨q, hq⟩ := exists_clusterPt_seq pSeq
  have hh_q : stoneRealExt h q = ((0 : ℝ) : OnePoint ℝ) := stoneRealExt_eq_coe_of_clusterPt hq hh_p
  have hu_q : stoneRealExt u q = ∞ := stoneRealExt_eq_infty_of_clusterPt hq hu_p
  obtain ⟨rb, hrb⟩ :=
    OnePoint.ne_infty_iff_exists.mp (stoneRealExt_ne_infty_of_mem_boundedSubring hb q)
  have hu_fin : stoneRealExt u q = ((rb + 0 : ℝ) : OnePoint ℝ) := by
    rw [hu_eq]; exact stoneRealExt_add_of_eq_coe hrb.symm hh_q
  exact OnePoint.coe_ne_infty (rb + 0) (hu_fin.symm.trans hu_q)

/-- **Acharyya--Bag--Bhunia--Rooj (2019) theorem**: for a completely regular space $X$, $X$ is
pseudocompact if and only if every $C$-type intermediate ring $A \in \Sigma(X)$ has the form
$C^*(X) + I$ for some ideal $I$ of $C(X, \mathbb{R})$. -/
theorem isPseudocompact_iff_forall_isCType_eq_boundedAddIdeal {X : Type u} [TopologicalSpace X]
    [CompletelyRegularSpace X] :
    TopologicalSpace.IsPseudocompact X ↔
      ∀ A : Subring C(X, ℝ), IsIntermediateRing A → IsCType A →
        ∃ I : Ideal C(X, ℝ), A = boundedAddIdeal I := by
  refine ⟨fun hp A hA _ ↦ ?_, fun hall ↦ ?_⟩
  · have htop : A = ⊤ := eq_top_iff.mpr <|
      (boundedSubring_eq_top_iff_isPseudocompact.mpr hp) ▸ hA.boundedSubring_le
    exact ⟨⊤, htop.trans boundedAddIdeal_top.symm⟩
  · by_contra hnp
    obtain ⟨A, hA_int, hA_ctype, hA_ne⟩ :=
      exists_isCType_not_eq_boundedAddIdeal_of_not_isPseudocompact hnp
    obtain ⟨I, hAI⟩ := hall A hA_int hA_ctype
    exact hA_ne I hAI

/-- Concrete witness on $\mathbb{R}$: there exists a $C$-type intermediate ring in
$\Sigma(\mathbb{R})$ not of the form $C^*(\mathbb{R}) + I$ for any ideal $I$ of
$C(\mathbb{R}, \mathbb{R})$. -/
theorem exists_isCType_not_eq_boundedAddIdeal_real :
    ∃ A : Subring C(ℝ, ℝ), IsIntermediateRing A ∧ IsCType A ∧
      ∀ I : Ideal C(ℝ, ℝ), A ≠ boundedAddIdeal I :=
  exists_isCType_not_eq_boundedAddIdeal_of_not_isPseudocompact Real.not_isPseudocompact

end ABBR

end ContinuousMap
