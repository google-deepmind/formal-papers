module

public import PaperLib.InformationTheory.Entropy.PolymatroidCone.Basic
public import PaperLib.InformationTheory.MutualInformation.SubmodularInformation.Basic

import PaperLib.InformationTheory.Entropy.Conditional
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# The Almost Entropic Region, Conditional Independence Gluing, and the Copy Lemma

Polymatroid properties of submodular mutual and conditional mutual information, the four-variable
Ingleton expression (`ingletonExpr`), set-function symmetry predicates (`IsSetSymmetricOn`,
`IsSetSymmetric`), the entropic region $\Gamma^*_I$ and almost entropic region
$\overline{\Gamma}^*_I$ built over `PaperLib.InformationTheory.IsEntropicRank`, coordinate-tuple
pullbacks (`pullbackProfile`), the convex-cone structure of $\overline{\Gamma}^*_I$, conditional
independence gluing of almost entropic profiles, and the Zhang–Yeung / Dougherty–Freiling–Zeger
Copy Lemma.

## Main definitions

- `PaperLib.InformationTheory.ingletonExpr`: the four-variable Ingleton expression.
- `PaperLib.InformationTheory.IsSetSymmetricOn`, `PaperLib.InformationTheory.IsSetSymmetric`:
  relative and global set-function symmetry predicates.
- `PaperLib.InformationTheory.entropicRegion`, `PaperLib.InformationTheory.almostEntropicRegion`,
  `PaperLib.InformationTheory.IsAlmostEntropic`: the entropic and almost entropic regions
  $\Gamma^*_I$ and $\overline{\Gamma}^*_I$.
- `PaperLib.InformationTheory.pullbackProfile`: coordinate-tuple pullback of set functions.

## Main results

- `PaperLib.InformationTheory.submodCondMutualInfo_eq_condRank_sub`,
  `PaperLib.InformationTheory.IsPolymatroidRank.submodCondMutualInfo_nonneg`,
  `PaperLib.InformationTheory.IsPolymatroidRank.submodMutualInfo_nonneg`,
  `PaperLib.InformationTheory.IsPolymatroidRank.submodMutualInfo_eq`,
  `PaperLib.InformationTheory.IsPolymatroidRank.submodCondMutualInfo_mono_left`,
  `PaperLib.InformationTheory.IsPolymatroidRank.submodCondMutualInfo_mono_right`.
- `PaperLib.InformationTheory.isSetSymmetric_iff_isSetSymmetricOn_univ`.
- `PaperLib.InformationTheory.isEntropicRank_iff_exists_pi_fintype`,
  `PaperLib.InformationTheory.IsEntropicRank.isAlmostEntropic`,
  `PaperLib.InformationTheory.IsAlmostEntropic.isPolymatroidRank`.
- `PaperLib.InformationTheory.IsPolymatroidRank.pullbackProfile`,
  `PaperLib.InformationTheory.IsEntropicRank.pullbackProfile`,
  `PaperLib.InformationTheory.IsAlmostEntropic.pullbackProfile`.
- `PaperLib.InformationTheory.IsEntropicRank.add`,
  `PaperLib.InformationTheory.IsEntropicRank.nsmul`,
  `PaperLib.InformationTheory.IsAlmostEntropic.zero`,
  `PaperLib.InformationTheory.IsAlmostEntropic.add`,
  `PaperLib.InformationTheory.IsAlmostEntropic.sum`,
  `PaperLib.InformationTheory.IsAlmostEntropic.smul`,
  `PaperLib.InformationTheory.IsAlmostEntropic.average`,
  `PaperLib.InformationTheory.IsAlmostEntropic.symmetrize`.
- `PaperLib.InformationTheory.exists_isAlmostEntropic_condIndep`,
  `PaperLib.InformationTheory.exists_isAlmostEntropic_copy`.

## References

- R. W. Yeung, *A framework for linear information inequalities*,
  IEEE Trans. Inform. Theory 43 (1997), 1924–1934, DOI: `10.1109/18.641556`.
- Z. Zhang and R. W. Yeung, *On characterization of entropy function via information inequalities*,
  IEEE Trans. Inform. Theory 44 (1998), 1440–1452, DOI: `10.1109/18.681320`.
- F. Matúš, *Infinitely many information inequalities*,
  Proc. IEEE Int. Symp. Inform. Theory (ISIT 2007), 41–44, DOI: `10.1109/isit.2007.4557201`.
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006,
  DOI: `10.1002/047174882x`.
- I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*,
  2nd ed., Cambridge University Press, 2011, ISBN: `9780521196819`.
* Laszlo Csirmaz, *Revisiting the Stability of the Ingleton Inequality: A Tropicalization-Free
  Approach*, arXiv:2607.16773 (2026) (source licensed under CC BY 4.0).
-/

namespace PaperLib.InformationTheory

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set _root_.InformationTheory PaperLib.InformationTheory

/-! ### Polymatroid information monotonicity, Ingleton expression, and set-function symmetry -/

section PolymatroidInfoAndSymmetry

variable {I : Type*} [DecidableEq I]

/-- Submodular conditional mutual information equals the drop in conditional rank:
`submodCondMutualInfo f A B C = condRank f A C - condRank f A (B ∪ C)`. -/
theorem submodCondMutualInfo_eq_condRank_sub (f : Finset I → ℝ) (A B C : Finset I) :
    submodCondMutualInfo f A B C = condRank f A C - condRank f A (B ∪ C) := by
  rw [submodCondMutualInfo_eq, condRank_def, condRank_def, ← Finset.union_assoc]
  ring

/-- For a polymatroid rank function `f`, submodular conditional mutual information is nonnegative
(strong subadditivity). -/
theorem IsPolymatroidRank.submodCondMutualInfo_nonneg {f : Finset I → ℝ}
    (hf : IsPolymatroidRank f) (A B C : Finset I) :
    0 ≤ submodCondMutualInfo f A B C := by
  rw [submodCondMutualInfo_eq_condRank_sub, sub_nonneg]
  exact IsPolymatroidRank.condRank_mono_right hf A Finset.subset_union_right

/-- For a polymatroid rank function `f`, submodular mutual information is nonnegative. -/
theorem IsPolymatroidRank.submodMutualInfo_nonneg {f : Finset I → ℝ}
    (hf : IsPolymatroidRank f) (A B : Finset I) :
    0 ≤ submodMutualInfo f A B := by
  rw [submodMutualInfo_def]
  exact IsPolymatroidRank.submodCondMutualInfo_nonneg hf A B ∅

/-- For a polymatroid rank function `f`, `submodMutualInfo f A B = f A + f B - f (A ∪ B)`. -/
theorem IsPolymatroidRank.submodMutualInfo_eq {f : Finset I → ℝ}
    (hf : IsPolymatroidRank f) (A B : Finset I) :
    submodMutualInfo f A B = f A + f B - f (A ∪ B) :=
  submodMutualInfo_eq_of_map_empty hf.map_empty A B

/-- For a polymatroid rank function `f`, submodular conditional mutual information is monotone in
its first argument `A`. -/
theorem IsPolymatroidRank.submodCondMutualInfo_mono_left {f : Finset I → ℝ}
    (hf : IsPolymatroidRank f) {A₁ A₂ : Finset I} (hA : A₁ ⊆ A₂) (B C : Finset I) :
    submodCondMutualInfo f A₁ B C ≤ submodCondMutualInfo f A₂ B C := by
  rw [submodCondMutualInfo_comm f A₁ B C, submodCondMutualInfo_comm f A₂ B C,
    submodCondMutualInfo_eq_condRank_sub, submodCondMutualInfo_eq_condRank_sub]
  linarith [IsPolymatroidRank.condRank_mono_right hf B
    (Finset.union_subset_union_left (t := C) hA)]

/-- For a polymatroid rank function `f`, submodular conditional mutual information is monotone in
its second argument `B`. -/
theorem IsPolymatroidRank.submodCondMutualInfo_mono_right {f : Finset I → ℝ}
    (hf : IsPolymatroidRank f) (A : Finset I) {B₁ B₂ : Finset I} (hB : B₁ ⊆ B₂) (C : Finset I) :
    submodCondMutualInfo f A B₁ C ≤ submodCondMutualInfo f A B₂ C := by
  rw [submodCondMutualInfo_eq_condRank_sub, submodCondMutualInfo_eq_condRank_sub]
  linarith [IsPolymatroidRank.condRank_mono_right hf A
    (Finset.union_subset_union_left (t := C) hB)]

/-- The four-variable Ingleton expression
$\mathsf{ing}_f(x, y, a, b) = -\mathbf{I}_f(\{x\}, \{y\}) + \mathbf{I}_f(\{x\}, \{y\} \mid \{a\})
+ \mathbf{I}_f(\{x\}, \{y\} \mid \{b\}) + \mathbf{I}_f(\{a\}, \{b\})$. -/
def ingletonExpr (f : Finset I → ℝ) (x y a b : I) : ℝ :=
  -submodMutualInfo f {x} {y} + submodCondMutualInfo f {x} {y} {a} +
    submodCondMutualInfo f {x} {y} {b} + submodMutualInfo f {a} {b}

/-- Definitional unfolding of `ingletonExpr`. -/
lemma ingletonExpr_def (f : Finset I → ℝ) (x y a b : I) :
    ingletonExpr f x y a b =
      -submodMutualInfo f {x} {y} + submodCondMutualInfo f {x} {y} {a} +
        submodCondMutualInfo f {x} {y} {b} + submodMutualInfo f {a} {b} := by rfl

/-- The Ingleton expression is symmetric in its first two arguments `x` and `y`. -/
theorem ingletonExpr_comm_left (f : Finset I → ℝ) (x y a b : I) :
    ingletonExpr f y x a b = ingletonExpr f x y a b := by
  rw [ingletonExpr_def, ingletonExpr_def, submodMutualInfo_comm f {y} {x},
    submodCondMutualInfo_comm f {y} {x} {a}, submodCondMutualInfo_comm f {y} {x} {b}]

/-- The Ingleton expression is symmetric in its last two arguments `a` and `b`. -/
theorem ingletonExpr_comm_right (f : Finset I → ℝ) (x y a b : I) :
    ingletonExpr f x y b a = ingletonExpr f x y a b := by
  rw [ingletonExpr_def, ingletonExpr_def, submodMutualInfo_comm f {b} {a}]
  ring

/-- Elements `a, b : I` are symmetric with respect to `X : Finset I` and `f : Finset I → ℝ`
(written $a X \equiv^f b X$) if $f(\{a\} \cup J) = f(\{b\} \cup J)$ for all
$J \subseteq X \setminus \{a, b\}$. -/
def IsSetSymmetricOn (f : Finset I → ℝ) (X : Finset I) (a b : I) : Prop :=
  ∀ J ⊆ X \ {a, b}, f (insert a J) = f (insert b J)

/-- Definitional unfolding of `IsSetSymmetricOn`. -/
lemma isSetSymmetricOn_def (f : Finset I → ℝ) (X : Finset I) (a b : I) :
    IsSetSymmetricOn f X a b = (∀ J ⊆ X \ {a, b}, f (insert a J) = f (insert b J)) := by rfl

/-- Equivalence characterization of `IsSetSymmetricOn`. -/
@[grind =] lemma isSetSymmetricOn_iff {f : Finset I → ℝ} {X : Finset I} {a b : I} :
    IsSetSymmetricOn f X a b ↔ ∀ J ⊆ X \ {a, b}, f (insert a J) = f (insert b J) := by rfl

/-- Symmetry of `IsSetSymmetricOn` in `a` and `b`. -/
theorem IsSetSymmetricOn.symm {f : Finset I → ℝ} {X : Finset I} {a b : I}
    (h : IsSetSymmetricOn f X a b) : IsSetSymmetricOn f X b a := by
  intro J hJ
  rw [Finset.pair_comm] at hJ
  exact (h J hJ).symm

/-- Monotonicity of `IsSetSymmetricOn` under shrinking the reference set `X`. -/
theorem IsSetSymmetricOn.mono {f : Finset I → ℝ} {X Y : Finset I} (hXY : X ⊆ Y) {a b : I}
    (h : IsSetSymmetricOn f Y a b) : IsSetSymmetricOn f X a b := by
  intro J hJ
  exact h J (hJ.trans (Finset.sdiff_subset_sdiff hXY Finset.Subset.rfl))

/-- Global $f$-symmetry of elements `a, b : I`: swapping `a` and `b` leaves `f` invariant on all
finite subsets `A : Finset I`. -/
def IsSetSymmetric (f : Finset I → ℝ) (a b : I) : Prop :=
  ∀ A : Finset I, f (A.image (Equiv.swap a b)) = f A

/-- Definitional unfolding of `IsSetSymmetric`. -/
lemma isSetSymmetric_def (f : Finset I → ℝ) (a b : I) :
    IsSetSymmetric f a b = (∀ A : Finset I, f (A.image (Equiv.swap a b)) = f A) := by rfl

/-- Equivalence characterization of `IsSetSymmetric`. -/
@[grind =] lemma isSetSymmetric_iff {f : Finset I → ℝ} {a b : I} :
    IsSetSymmetric f a b ↔ ∀ A : Finset I, f (A.image (Equiv.swap a b)) = f A := by rfl

/-- Symmetry of `IsSetSymmetric` in `a` and `b`. -/
theorem IsSetSymmetric.symm {f : Finset I → ℝ} {a b : I} (h : IsSetSymmetric f a b) :
    IsSetSymmetric f b a := by
  intro A
  rw [Equiv.swap_comm]
  exact h A

private lemma image_swap_of_notMem {a b : I} {J : Finset I} (ha : a ∉ J) (hb : b ∉ J) :
    J.image (Equiv.swap a b) = J := by
  ext x
  simp only [Finset.mem_image]
  refine ⟨?_, fun hx ↦ ⟨x, hx, Equiv.swap_apply_of_ne_of_ne
    (fun h ↦ ha (h ▸ hx)) (fun h ↦ hb (h ▸ hx))⟩⟩
  rintro ⟨y, hy, rfl⟩
  rwa [Equiv.swap_apply_of_ne_of_ne (fun h : y = a ↦ ha (h ▸ hy)) (fun h : y = b ↦ hb (h ▸ hy))]

private lemma image_swap_insert_of_notMem {a b : I} {J : Finset I} (ha : a ∉ J) (hb : b ∉ J) :
    (insert a J).image (Equiv.swap a b) = insert b J := by
  rw [Finset.image_insert, Equiv.swap_apply_left, image_swap_of_notMem ha hb]

/-- Global $f$-symmetry implies `IsSetSymmetricOn f X a b` for every `X : Finset I`. -/
theorem IsSetSymmetric.isSetSymmetricOn {f : Finset I → ℝ} {a b : I}
    (h : IsSetSymmetric f a b) (X : Finset I) : IsSetSymmetricOn f X a b := by
  intro J hJ
  have ha : a ∉ J := fun haJ ↦ by have := hJ haJ; simp at this
  have hb : b ∉ J := fun hbJ ↦ by have := hJ hbJ; simp at this
  rw [← image_swap_insert_of_notMem ha hb, h (insert a J)]

/-- On a finite index type `I`, `IsSetSymmetric f a b` is equivalent to
`IsSetSymmetricOn f Finset.univ a b`. -/
theorem isSetSymmetric_iff_isSetSymmetricOn_univ [Fintype I] {f : Finset I → ℝ} {a b : I} :
    IsSetSymmetric f a b ↔ IsSetSymmetricOn f Finset.univ a b := by
  refine ⟨fun h ↦ h.isSetSymmetricOn Finset.univ, fun h A ↦ ?_⟩
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ A
  · have himg : A.image (Equiv.swap a b) = A := by
      ext x
      simp only [Finset.mem_image]
      refine ⟨?_, fun hx ↦ ⟨Equiv.swap a b x, ?_, Equiv.swap_apply_self a b x⟩⟩
      · rintro ⟨y, hy, rfl⟩
        by_cases hya : y = a
        · subst hya; simpa using hb
        · by_cases hyb : y = b
          · subst hyb; simpa using ha
          · rwa [Equiv.swap_apply_of_ne_of_ne hya hyb]
      · by_cases hxa : x = a
        · subst hxa; simpa using hb
        · by_cases hxb : x = b
          · subst hxb; simpa using ha
          · rwa [Equiv.swap_apply_of_ne_of_ne hxa hxb]
    rw [himg]
  · let J := A.erase a
    have haJ : a ∉ J := Finset.notMem_erase a A
    have hbJ : b ∉ J := fun hmem ↦ hb (Finset.mem_of_mem_erase hmem)
    have hJsub : J ⊆ Finset.univ \ {a, b} := fun x hx ↦ by
      simp [show x ≠ a from fun h ↦ haJ (h ▸ hx), show x ≠ b from fun h ↦ hbJ (h ▸ hx)]
    rw [← Finset.insert_erase ha, image_swap_insert_of_notMem haJ hbJ, (h J hJsub).symm]
  · let J := A.erase b
    have haJ : a ∉ J := fun hmem ↦ ha (Finset.mem_of_mem_erase hmem)
    have hbJ : b ∉ J := Finset.notMem_erase b A
    have hJsub : J ⊆ Finset.univ \ {a, b} := fun x hx ↦ by
      simp [show x ≠ a from fun h ↦ haJ (h ▸ hx), show x ≠ b from fun h ↦ hbJ (h ▸ hx)]
    have himg : (insert b J).image (Equiv.swap a b) = insert a J := by
      rw [Equiv.swap_comm]
      exact image_swap_insert_of_notMem hbJ haJ
    rw [← Finset.insert_erase hb, himg, h J hJsub]
  · rw [image_swap_of_notMem ha hb]

end PolymatroidInfoAndSymmetry

/-! ### The almost entropic region, coordinate pullbacks, and convex cone structure -/

section AlmostEntropicRegion

variable {I J K : Type*}

/-- On a finite index type `I`, a set function `f : Finset I → ℝ` is an entropic rank function if
and only if there exist finite alphabets `(X i)_{i ∈ I}` and a joint probability mass function
`p : PMF (∀ i : I, X i)` such that `f S = pmfShannonEntropyReal (p.map S.restrict)` for every
`S : Finset I`. -/
theorem isEntropicRank_iff_exists_pi_fintype [Finite I] [DecidableEq I] {f : Finset I → ℝ} :
    IsEntropicRank f ↔
      ∃ (X : I → Type) (_ : ∀ i, Fintype (X i)) (p : PMF (∀ i : I, X i)),
        ∀ S : Finset I, f S = pmfShannonEntropyReal (p.map S.restrict) := by
  constructor
  · intro hf
    obtain ⟨n, _, p, hp⟩ := isEntropicRank_iff.mp hf
    refine ⟨fun _ ↦ Fin n, fun _ ↦ inferInstance, p, fun S ↦ ?_⟩
    have hS_meas : Measurable (S.restrict : (I → Fin n) → (∀ _ : S, Fin n)) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
    rw [hp S, subsetEntropyReal_eq_shannonEntropyReal, PMF.toMeasure_map S.restrict p hS_meas,
      shannonEntropyReal_toMeasure]
  · rintro ⟨X, hFin, p, hp⟩
    let _ : ∀ i, Fintype (X i) := hFin
    let _ : Fintype I := Fintype.ofFinite I
    let n : ℕ := Finset.univ.sup (fun i : I ↦ Fintype.card (X i)) + 1
    have hn : 0 < n := Nat.succ_pos _
    have hcard_le : ∀ i : I, Fintype.card (X i) ≤ n := fun i ↦
      Nat.le_succ_of_le (Finset.le_sup (f := fun j : I ↦ Fintype.card (X j)) (Finset.mem_univ i))
    let ι : ∀ i : I, X i → Fin n := fun i x ↦ Fin.castLE (hcard_le i) (Fintype.equivFin (X i) x)
    have hι_inj : ∀ i : I, Function.Injective (ι i) := fun i ↦
      (Fin.castLE_injective (hcard_le i)).comp (Fintype.equivFin (X i)).injective
    let Φ : (∀ i : I, X i) → (I → Fin n) := fun x i ↦ ι i (x i)
    refine isEntropicRank_iff.mpr ⟨n, hn, p.map Φ, fun S ↦ ?_⟩
    have hS_meas : Measurable (S.restrict : (I → Fin n) → (∀ _ : S, Fin n)) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
    rw [hp S, subsetEntropyReal_eq_shannonEntropyReal,
      PMF.toMeasure_map S.restrict (p.map Φ) hS_meas, shannonEntropyReal_toMeasure]
    let ΦS : (∀ i : ↥S, X i.val) → (∀ _ : ↥S, Fin n) := fun z i ↦ ι i.val (z i)
    have hΦS_inj : Function.Injective ΦS := fun z₁ z₂ hz ↦ by
      ext i
      exact hι_inj i.val (congrFun hz i)
    have hmap : (p.map Φ).map S.restrict = (p.map S.restrict).map ΦS := by
      rw [PMF.map_comp, PMF.map_comp]; rfl
    rw [hmap, pmfShannonEntropyReal_map_of_injective _ hΦS_inj]

/-- The *entropic region* $\Gamma^*_I = \{f : \mathrm{Finset}\,I \to \mathbb{R} \mid
\mathrm{IsEntropicRank}\,f\}$. -/
def entropicRegion (I : Type*) : Set (Finset I → ℝ) := {f | IsEntropicRank f}

/-- Definitional unfolding of `entropicRegion`. -/
lemma entropicRegion_def (I : Type*) : entropicRegion I = {f | IsEntropicRank f} := by rfl

/-- Membership characterization for `entropicRegion`. -/
@[simp, grind =] lemma mem_entropicRegion_iff {f : Finset I → ℝ} :
    f ∈ entropicRegion I ↔ IsEntropicRank f := by rfl

/-- The *almost entropic region* $\overline{\Gamma}^*_I = \mathrm{closure}(\Gamma^*_I)$. -/
def almostEntropicRegion (I : Type*) : Set (Finset I → ℝ) := closure (entropicRegion I)

/-- Definitional unfolding of `almostEntropicRegion`. -/
lemma almostEntropicRegion_def (I : Type*) :
    almostEntropicRegion I = closure (entropicRegion I) := by rfl

/-- A set function `f : Finset I → ℝ` is *almost entropic* if `f ∈ almostEntropicRegion I`. -/
def IsAlmostEntropic (f : Finset I → ℝ) : Prop := f ∈ almostEntropicRegion I

/-- Definitional unfolding of `IsAlmostEntropic`. -/
lemma isAlmostEntropic_def (f : Finset I → ℝ) :
    IsAlmostEntropic f = (f ∈ almostEntropicRegion I) := by rfl

/-- Equivalence characterization of `IsAlmostEntropic`. -/
@[simp, grind =] lemma isAlmostEntropic_iff {f : Finset I → ℝ} :
    IsAlmostEntropic f ↔ f ∈ closure (entropicRegion I) := by rfl

/-- Every entropic rank function is almost entropic. -/
theorem IsEntropicRank.isAlmostEntropic {f : Finset I → ℝ} (hf : IsEntropicRank f) :
    IsAlmostEntropic f := by
  exact subset_closure hf

/-- The almost entropic region is topologically closed. -/
theorem isClosed_almostEntropicRegion (I : Type*) :
    IsClosed (almostEntropicRegion I) := by
  exact isClosed_closure

/-- The cone of polymatroid rank functions `{f : Finset I → ℝ | IsPolymatroidRank f}` is closed in
the product topology. -/
theorem isClosed_setOf_isPolymatroidRank [DecidableEq I] :
    IsClosed {f : Finset I → ℝ | IsPolymatroidRank f} := by
  have heq : {f : Finset I → ℝ | IsPolymatroidRank f} =
      {f | f ∅ = 0} ∩
        (⋂ (S : Finset I) (T : Finset I) (_ : S ⊆ T), {f : Finset I → ℝ | f S ≤ f T}) ∩
        (⋂ (S : Finset I) (T : Finset I),
          {f : Finset I → ℝ | f (S ∪ T) + f (S ∩ T) ≤ f S + f T}) := by
    ext f
    simp only [Set.mem_ofPred_eq, isPolymatroidRank_iff, Monotone, Set.mem_inter_iff,
      Set.mem_iInter]
    tauto
  rw [heq]
  refine ((isClosed_eq (continuous_apply ∅) continuous_const).inter ?_).inter ?_
  · exact isClosed_iInter fun S ↦ isClosed_iInter fun T ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_apply S) (continuous_apply T)
  · exact isClosed_iInter fun S ↦ isClosed_iInter fun T ↦
      isClosed_le ((continuous_apply (S ∪ T)).add (continuous_apply (S ∩ T)))
        ((continuous_apply S).add (continuous_apply T))

/-- Every almost entropic profile is a polymatroid rank function
($\overline{\Gamma}^*_I \subseteq \Gamma_I$). -/
theorem IsAlmostEntropic.isPolymatroidRank [DecidableEq I] {f : Finset I → ℝ}
    (hf : IsAlmostEntropic f) : IsPolymatroidRank f := by
  exact isClosed_setOf_isPolymatroidRank.closure_subset_iff.mpr
    (fun _ hg ↦ IsEntropicRank.isPolymatroidRank hg) hf

/-- Pullback of a set function `f : Finset I → ℝ` along a coordinate-tuple assignment
`φ : J → Finset I`, given by `(pullbackProfile φ f) S = f (S.biUnion φ)`. -/
def pullbackProfile [DecidableEq I] (φ : J → Finset I) (f : Finset I → ℝ) :
    Finset J → ℝ := fun S ↦ f (S.biUnion φ)

/-- Definitional unfolding of `pullbackProfile`. -/
lemma pullbackProfile_def [DecidableEq I] (φ : J → Finset I) (f : Finset I → ℝ) :
    pullbackProfile φ f = fun S ↦ f (S.biUnion φ) := by rfl

/-- Evaluation of `pullbackProfile φ f` on `S : Finset J`. -/
@[simp, grind =] lemma pullbackProfile_apply [DecidableEq I] (φ : J → Finset I)
    (f : Finset I → ℝ) (S : Finset J) : pullbackProfile φ f S = f (S.biUnion φ) := by rfl

/-- Composition of `pullbackProfile` along `ψ : K → Finset J` and `φ : J → Finset I`. -/
theorem pullbackProfile_comp [DecidableEq I] [DecidableEq J]
    (ψ : K → Finset J) (φ : J → Finset I) (f : Finset I → ℝ) :
    pullbackProfile ψ (pullbackProfile φ f) =
      pullbackProfile (fun k ↦ (ψ k).biUnion φ) f := by
  ext S
  simp [pullbackProfile_apply, Finset.biUnion_biUnion]

/-- Pulling back a polymatroid rank function along `φ : J → Finset I` yields a polymatroid rank
function on `J`. -/
theorem IsPolymatroidRank.pullbackProfile [DecidableEq I] [DecidableEq J] (φ : J → Finset I)
    {f : Finset I → ℝ} (hf : IsPolymatroidRank f) :
    IsPolymatroidRank (PaperLib.InformationTheory.pullbackProfile φ f) := by
  refine ⟨by simp [hf.map_empty], fun S T hST ↦ ?_, fun S T ↦ ?_⟩
  · exact hf.mono (Finset.biUnion_subset_biUnion_of_subset_left φ hST)
  · simp only [pullbackProfile_apply]
    rw [Finset.union_biUnion]
    have hinter : (S ∩ T).biUnion φ ⊆ S.biUnion φ ∩ T.biUnion φ :=
      Finset.subset_inter (Finset.biUnion_subset_biUnion_of_subset_left φ Finset.inter_subset_left)
        (Finset.biUnion_subset_biUnion_of_subset_left φ Finset.inter_subset_right)
    linarith [hf.submodular (S.biUnion φ) (T.biUnion φ), hf.mono hinter]

/-- Pulling back an entropic rank function along `φ : J → Finset I` onto a finite index type `J`
(grouping coordinates into tuples $\xi'_j = (\xi_i)_{i \in \varphi(j)}$) yields an entropic rank
function on `J`. -/
theorem IsEntropicRank.pullbackProfile [DecidableEq I] [Finite J] (φ : J → Finset I)
    {f : Finset I → ℝ} (hf : IsEntropicRank f) :
    IsEntropicRank (PaperLib.InformationTheory.pullbackProfile φ f) := by
  classical
  obtain ⟨n, _, p, hp⟩ := isEntropicRank_iff.mp hf
  rw [isEntropicRank_iff_exists_pi_fintype]
  let Y : J → Type := fun j ↦ Fin (Fintype.card (∀ _ : ↥(φ j), Fin n))
  let e : ∀ j : J, (∀ _ : ↥(φ j), Fin n) ≃ Y j := fun j ↦ Fintype.equivFin _
  let Ψ : (I → Fin n) → (∀ j : J, Y j) := fun x j ↦ e j (fun i : ↥(φ j) ↦ x i.val)
  refine ⟨Y, fun _ ↦ inferInstance, p.map Ψ, fun S ↦ ?_⟩
  have hSB_meas :
      Measurable ((S.biUnion φ).restrict : (I → Fin n) → (∀ _ : ↥(S.biUnion φ), Fin n)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  rw [pullbackProfile_apply, hp (S.biUnion φ), subsetEntropyReal_eq_shannonEntropyReal,
    PMF.toMeasure_map (S.biUnion φ).restrict p hSB_meas, shannonEntropyReal_toMeasure]
  let ι : (∀ _ : ↥(S.biUnion φ), Fin n) → (∀ j : ↥S, Y j.val) :=
    fun z j ↦ e j.val (fun i : ↥(φ j.val) ↦ z ⟨i.val, Finset.mem_biUnion.mpr ⟨j.val, j.property,
        i.property⟩⟩)
  have hι_inj : Function.Injective ι := fun z₁ z₂ hz ↦ by
    funext ⟨k, hk⟩
    obtain ⟨j, hjS, hkj⟩ := Finset.mem_biUnion.mp hk
    exact congrFun ((e j).injective (congrFun hz ⟨j, hjS⟩)) ⟨k, hkj⟩
  have hmap : (p.map Ψ).map S.restrict = (p.map (S.biUnion φ).restrict).map ι := by
    rw [PMF.map_comp, PMF.map_comp]; rfl
  rw [hmap, pmfShannonEntropyReal_map_of_injective _ hι_inj]

/-- `pullbackProfile φ` is continuous in the product topology. -/
theorem continuous_pullbackProfile [DecidableEq I] (φ : J → Finset I) :
    Continuous (pullbackProfile φ) := by
  exact continuous_pi fun S ↦ continuous_apply (S.biUnion φ)

/-- Pulling back an almost entropic profile along `φ : J → Finset I` yields an almost entropic
profile on `J`. -/
theorem IsAlmostEntropic.pullbackProfile [DecidableEq I] (φ : J → Finset I)
    {f : Finset I → ℝ} (hf : IsAlmostEntropic f) :
    IsAlmostEntropic (PaperLib.InformationTheory.pullbackProfile φ f) := by
  classical
  let trunc : Finset J → (Finset I → ℝ) → (Finset J → ℝ) :=
    fun J₀ g S ↦ PaperLib.InformationTheory.pullbackProfile
      (fun j : ↥J₀ ↦ φ j.val) g (S.subtype (· ∈ J₀))
  have htrunc_cont : ∀ J₀ : Finset J, Continuous (trunc J₀) := fun J₀ ↦
    continuous_pi fun S ↦ continuous_apply ((S.subtype (· ∈ J₀)).biUnion fun j : ↥J₀ ↦ φ j.val)
  have htrunc_aent : ∀ J₀ : Finset J, IsAlmostEntropic (trunc J₀ f) := fun J₀ ↦ by
    have hsub : trunc J₀ '' closure (entropicRegion I) ⊆ closure (entropicRegion J) :=
      (image_closure_subset_closure_image (htrunc_cont J₀)).trans
        (closure_minimal
          (by
            rintro _ ⟨g, hg, rfl⟩
            exact (((mem_entropicRegion_iff.mp hg).pullbackProfile
              (fun j : ↥J₀ ↦ φ j.val)).extend_const).isAlmostEntropic)
          isClosed_closure)
    exact hsub ⟨f, hf, rfl⟩
  have hlim : Filter.Tendsto (fun J₀ : Finset J ↦ trunc J₀ f) Filter.atTop
      (nhds (PaperLib.InformationTheory.pullbackProfile φ f)) := by
    rw [tendsto_pi_nhds]
    intro S
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨S, fun J₀ hSJ₀ ↦ ?_⟩)
    dsimp only [trunc]
    rw [pullbackProfile_apply, pullbackProfile_apply]
    congr 1
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_subtype]
    exact ⟨fun ⟨j, hjS, hi⟩ ↦ ⟨⟨j, hSJ₀ hjS⟩, hjS, hi⟩, fun ⟨⟨j, _⟩, hjS, hi⟩ ↦ ⟨j, hjS, hi⟩⟩
  exact isClosed_closure.mem_of_tendsto hlim (Filter.Eventually.of_forall htrunc_aent)

private lemma bind_map_prod_apply {α β : Type*} (q₁ : PMF α) (q₂ : PMF β) (a₀ : α) (b₀ : β) :
    (q₁.bind fun a ↦ q₂.map fun b ↦ (a, b)) (a₀, b₀) = q₁ a₀ * q₂ b₀ := by
  classical
  rw [PMF.bind_apply, tsum_eq_single a₀]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single b₀]
    · simp
    · intro b hb; simp [hb.symm]
  · intro a ha
    have h0 : (q₂.map fun b ↦ (a, b)) (a₀, b₀) = 0 := by
      rw [PMF.apply_eq_zero_iff, PMF.support_map]
      rintro ⟨b, _, heq⟩
      exact ha (Prod.mk.inj heq).1
    rw [h0, mul_zero]

private lemma pmfShannonEntropyReal_bind_map_prod {α β : Type*} [Fintype α] [Fintype β]
    (q₁ : PMF α) (q₂ : PMF β) :
    pmfShannonEntropyReal (q₁.bind fun a ↦ q₂.map fun b ↦ (a, b)) =
      pmfShannonEntropyReal q₁ + pmfShannonEntropyReal q₂ := by
  rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type]
  have hterm : ∀ (a : α) (b : β),
      Real.negMulLog (((q₁.bind fun a' ↦ q₂.map fun b' ↦ (a', b')) (a, b)).toReal) =
        (q₂ b).toReal * Real.negMulLog (q₁ a).toReal +
          (q₁ a).toReal * Real.negMulLog (q₂ b).toReal := fun a b ↦ by
    rw [bind_map_prod_apply, ENNReal.toReal_mul, Real.negMulLog_mul]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    q₂.sum_toReal_eq_one, one_mul, q₁.sum_toReal_eq_one, one_mul, ← pmfShannonEntropyReal_def]

/-- The pointwise sum of two entropic rank functions is an entropic rank function (realized by
the independent product of the underlying distributions). -/
theorem IsEntropicRank.add {f₁ f₂ : Finset I → ℝ}
    (hf₁ : IsEntropicRank f₁) (hf₂ : IsEntropicRank f₂) :
    IsEntropicRank (f₁ + f₂) := by
  classical
  obtain ⟨n₁, hn₁, p₁, hp₁⟩ := isEntropicRank_iff.mp hf₁
  obtain ⟨n₂, hn₂, p₂, hp₂⟩ := isEntropicRank_iff.mp hf₂
  let p : PMF (I → Fin (n₁ * n₂)) :=
    p₁.bind fun x₁ ↦ p₂.map fun x₂ i ↦ finProdFinEquiv (x₁ i, x₂ i)
  refine isEntropicRank_iff.mpr ⟨n₁ * n₂, Nat.mul_pos hn₁ hn₂, p, fun S ↦ ?_⟩
  have hm₁ : Measurable (S.restrict : (I → Fin n₁) → (∀ _ : S, Fin n₁)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  have hm₂ : Measurable (S.restrict : (I → Fin n₂) → (∀ _ : S, Fin n₂)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  have hm : Measurable (S.restrict : (I → Fin (n₁ * n₂)) → (∀ _ : S, Fin (n₁ * n₂))) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  rw [Pi.add_apply, hp₁ S, hp₂ S,
    subsetEntropyReal_eq_shannonEntropyReal, PMF.toMeasure_map S.restrict p₁ hm₁,
    shannonEntropyReal_toMeasure,
    subsetEntropyReal_eq_shannonEntropyReal, PMF.toMeasure_map S.restrict p₂ hm₂,
    shannonEntropyReal_toMeasure,
    subsetEntropyReal_eq_shannonEntropyReal, PMF.toMeasure_map S.restrict p hm,
    shannonEntropyReal_toMeasure]
  let eS : (∀ _ : ↥S, Fin (n₁ * n₂)) ≃ (∀ _ : ↥S, Fin n₁) × (∀ _ : ↥S, Fin n₂) :=
    { toFun := fun z ↦ (fun i ↦ (finProdFinEquiv.symm (z i)).1,
        fun i ↦ (finProdFinEquiv.symm (z i)).2)
      invFun := fun z i ↦ finProdFinEquiv (z.1 i, z.2 i)
      left_inv := fun z ↦ by
        funext i
        exact finProdFinEquiv.apply_symm_apply (z i)
      right_inv := fun z ↦ by
        ext1
        · funext i; exact congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (z.1 i, z.2 i))
        · funext i; exact congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (z.1 i, z.2 i)) }
  have hmap : (p.map S.restrict).map eS =
      (p₁.map S.restrict).bind fun a ↦ (p₂.map S.restrict).map fun b ↦ (a, b) := by
    dsimp only [p]
    rw [PMF.map_comp, PMF.map_bind, PMF.bind_map]
    refine congrArg (p₁.bind ·) (funext fun x₁ ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [PMF.map_comp, PMF.map_comp]
    refine congrArg (p₂.map ·) (funext fun x₂ ↦ ?_)
    ext1
    · funext i
      exact congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (x₁ i.val, x₂ i.val))
    · funext i
      exact congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (x₁ i.val, x₂ i.val))
  rw [← pmfShannonEntropyReal_map_of_injective (p.map S.restrict) eS.injective, hmap,
    pmfShannonEntropyReal_bind_map_prod]

/-- Every natural-number scalar multiple `n • f` of an entropic rank function `f` is an entropic
rank function. -/
theorem IsEntropicRank.nsmul {f : Finset I → ℝ}
    (hf : IsEntropicRank f) (n : ℕ) : IsEntropicRank (n • f) := by
  induction n with
  | zero => rw [zero_smul]; exact IsEntropicRank.zero
  | succ m ih => rw [succ_nsmul]; exact ih.add hf

/-- The identically zero profile on `Finset I` is almost entropic. -/
theorem IsAlmostEntropic.zero : IsAlmostEntropic (0 : Finset I → ℝ) := by
  exact IsEntropicRank.zero.isAlmostEntropic

/-- The pointwise sum of two almost entropic profiles is almost entropic. -/
theorem IsAlmostEntropic.add {f₁ f₂ : Finset I → ℝ}
    (hf₁ : IsAlmostEntropic f₁) (hf₂ : IsAlmostEntropic f₂) :
    IsAlmostEntropic (f₁ + f₂) := by
  have hprod : (f₁, f₂) ∈ closure (entropicRegion I ×ˢ entropicRegion I) := by
    rw [closure_prod_eq]; exact ⟨hf₁, hf₂⟩
  have hsub : (fun p : (Finset I → ℝ) × (Finset I → ℝ) ↦ p.1 + p.2) ''
      closure (entropicRegion I ×ˢ entropicRegion I) ⊆ closure (entropicRegion I) :=
    (image_closure_subset_closure_image continuous_add).trans
      (closure_minimal
        (by
          rintro _ ⟨⟨g₁, g₂⟩, ⟨hg₁, hg₂⟩, rfl⟩
          exact ((mem_entropicRegion_iff.mp hg₁).add
            (mem_entropicRegion_iff.mp hg₂)).isAlmostEntropic)
        isClosed_closure)
  exact hsub ⟨(f₁, f₂), hprod, rfl⟩

/-- Finite pointwise sums of almost entropic profiles are almost entropic. -/
theorem IsAlmostEntropic.sum {α : Type*} (s : Finset α) (F : α → Finset I → ℝ)
    (hF : ∀ a ∈ s, IsAlmostEntropic (F a)) :
    IsAlmostEntropic (fun A ↦ ∑ a ∈ s, F a A) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact IsAlmostEntropic.zero
  | @insert a s ha ih =>
    have h1 := hF a (Finset.mem_insert_self a s)
    have h2 := ih fun b hb ↦ hF b (Finset.mem_insert_of_mem hb)
    convert h1.add h2 using 1
    ext A
    simp [Finset.sum_insert ha]

private lemma pmf_map_mix {α β : Type*} {a b : ℝ≥0} (hab : a + b = 1) (p q : PMF α) (h : α → β) :
    (p.mix hab q).map h = (p.map h).mix hab (q.map h) := by
  ext y
  rw [PMF.map_apply, PMF.mix_apply, PMF.map_apply, PMF.map_apply, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_left, ← tsum_add]
  exact tsum_congr fun x ↦ by by_cases hy : y = h x <;> simp [hy]

private lemma isAlmostEntropic_smul_of_isEntropicRank {c : ℝ} (hc : 0 ≤ c)
    {f : Finset I → ℝ} (hf : IsEntropicRank f) : IsAlmostEntropic (c • f) := by
  classical
  let m : ℕ → ℕ := fun k ↦ ⌊c⌋₊ + k + 1
  have hm_gt : ∀ k : ℕ, c < (m k : ℝ) := fun k ↦ by
    dsimp only [m]; push_cast; linarith [Nat.lt_floor_add_one c]
  have hm_pos : ∀ k : ℕ, 0 < (m k : ℝ) := fun k ↦ hc.trans_lt (hm_gt k)
  let a : ℕ → ℝ≥0 := fun k ↦ ⟨c / (m k : ℝ), div_nonneg hc (hm_pos k).le⟩
  let b : ℕ → ℝ≥0 := fun k ↦
    ⟨1 - c / (m k : ℝ), sub_nonneg.mpr (div_le_one_of_le₀ (hm_gt k).le (hm_pos k).le)⟩
  have hab : ∀ k : ℕ, a k + b k = 1 := fun k ↦ by
    ext; change c / (m k : ℝ) + (1 - c / (m k : ℝ)) = 1; ring
  have hex : ∀ k : ℕ, ∃ g : Finset I → ℝ, IsEntropicRank g ∧
      ∀ S : Finset I, c * f S ≤ g S ∧ g S ≤ c * f S + Real.binEntropy (c / (m k : ℝ)) := by
    intro k
    obtain ⟨n, hn, p, hp⟩ := isEntropicRank_iff.mp (hf.nsmul (m k))
    let x₀ : I → Fin n := fun _ ↦ ⟨0, hn⟩
    let q : PMF (I → Fin n) := p.mix (hab k) (PMF.pure x₀)
    refine ⟨subsetEntropyReal q.toMeasure, isEntropicRank_iff.mpr ⟨n, hn, q, fun _ ↦ rfl⟩,
      fun S ↦ ?_⟩
    have hmS : Measurable (S.restrict : (I → Fin n) → (∀ _ : S, Fin n)) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
    rw [subsetEntropyReal_eq_shannonEntropyReal, PMF.toMeasure_map S.restrict q hmS,
      shannonEntropyReal_toMeasure]
    have hq_map : q.map S.restrict = (p.map S.restrict).mix (hab k) (PMF.pure (S.restrict x₀)) := by
      dsimp only [q]; rw [pmf_map_mix, PMF.pure_map]
    have h1 := add_mul_pmfShannonEntropyReal_le_mix (hab k) (p.map S.restrict)
      (PMF.pure (S.restrict x₀))
    have h2 := pmfShannonEntropyReal_mix_le_add_binEntropy (hab k) (p.map S.restrict)
      (PMF.pure (S.restrict x₀))
    have hp_pmf : (m k • f) S = pmfShannonEntropyReal (p.map S.restrict) := by
      rw [hp S, subsetEntropyReal_eq_shannonEntropyReal, PMF.toMeasure_map S.restrict p hmS,
        shannonEntropyReal_toMeasure]
    rw [← hq_map, ← hp_pmf, pmfShannonEntropyReal_pure, mul_zero, add_zero] at h1 h2
    have ham : (a k : ℝ) * ((m k • f) S) = c * f S := by
      rw [Pi.smul_apply, nsmul_eq_mul]
      change (c / (m k : ℝ)) * ((m k : ℝ) * f S) = c * f S
      rw [← mul_assoc, div_mul_cancel₀ c (hm_pos k).ne']
    rw [ham] at h1 h2
    exact ⟨h1, h2⟩
  choose g hg_ent hg_bounds using hex
  have hdiv_tendsto : Filter.Tendsto (fun k : ℕ ↦ c / (m k : ℝ)) Filter.atTop (nhds 0) := by
    have hm_tendsto : Filter.Tendsto (fun k : ℕ ↦ (m k : ℝ)) Filter.atTop Filter.atTop := by
      refine (Filter.tendsto_atTop_add_const_right Filter.atTop ((⌊c⌋₊ : ℝ) + 1)
        tendsto_natCast_atTop_atTop).congr fun k ↦ ?_
      dsimp only [m]; push_cast; ring
    exact tendsto_const_nhds.div_atTop hm_tendsto
  have hcont_bin : Continuous Real.binEntropy := by fun_prop
  have hbin_tendsto :
      Filter.Tendsto (fun k : ℕ ↦ Real.binEntropy (c / (m k : ℝ))) Filter.atTop (nhds 0) := by
    have h := (hcont_bin.tendsto 0).comp hdiv_tendsto
    rwa [Real.binEntropy_zero] at h
  have hg_tendsto : Filter.Tendsto g Filter.atTop (nhds (c • f)) := by
    rw [tendsto_pi_nhds]
    intro S
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add hbin_tendsto)
      (fun k ↦ (hg_bounds k S).1) (fun k ↦ (hg_bounds k S).2)
  exact mem_closure_of_tendsto hg_tendsto (Filter.Eventually.of_forall hg_ent)

/-- Every nonnegative real scalar multiple `c • f` (`0 ≤ c`) of an almost entropic profile `f` is
almost entropic ($\overline{\Gamma}^*_I$ is a convex cone). -/
theorem IsAlmostEntropic.smul {c : ℝ} (hc : 0 ≤ c) {f : Finset I → ℝ}
    (hf : IsAlmostEntropic f) : IsAlmostEntropic (c • f) := by
  have hsub : (fun g : Finset I → ℝ ↦ c • g) '' closure (entropicRegion I) ⊆
      closure (entropicRegion I) :=
    (image_closure_subset_closure_image (continuous_const_smul c)).trans
      (closure_minimal
        (by
          rintro _ ⟨g, hg, rfl⟩
          exact isAlmostEntropic_smul_of_isEntropicRank hc (mem_entropicRegion_iff.mp hg))
        isClosed_closure)
  exact hsub ⟨f, hf, rfl⟩

/-- The midpoint average `(f + g) / 2` of two almost entropic profiles `f` and `g` is almost
entropic. -/
theorem IsAlmostEntropic.average {f g : Finset I → ℝ}
    (hf : IsAlmostEntropic f) (hg : IsAlmostEntropic g) :
    IsAlmostEntropic (fun S ↦ (f S + g S) / 2) := by
  convert (hf.add hg).smul (c := (2⁻¹ : ℝ)) (by norm_num) using 1
  ext S
  simp [Pi.smul_apply, div_eq_inv_mul]

/-- Symmetrizing an almost entropic profile `f` by averaging it with its transposition pullback
`fun S ↦ f (S.image (Equiv.swap u v))` yields an almost entropic profile. -/
theorem IsAlmostEntropic.symmetrize [DecidableEq I] {f : Finset I → ℝ}
    (hf : IsAlmostEntropic f) (u v : I) :
    IsAlmostEntropic (fun S ↦ (f S + f (S.image (Equiv.swap u v))) / 2) := by
  have hswap : (fun S : Finset I ↦ f (S.image (Equiv.swap u v))) =
      PaperLib.InformationTheory.pullbackProfile (fun i ↦ {Equiv.swap u v i}) f := by
    ext S; rw [pullbackProfile_apply]; congr 1; ext x; simp [eq_comm]
  exact hf.average (hswap ▸ hf.pullbackProfile _)

end AlmostEntropicRegion

/-! ### Conditional independence gluing and the Copy Lemma -/

section CondIndepAndCopy

private lemma pmf_map_injective {α β : Type*} {ι : α → β} (hι : Function.Injective ι) :
    Function.Injective (fun p : PMF α ↦ p.map ι) := by
  classical
  intro p₁ p₂ hp
  ext a
  have hval : ∀ p : PMF α, p.map ι (ι a) = p a := fun p ↦ by
    rw [PMF.map_apply, tsum_eq_single a]
    · simp
    · intro a' ha'; simp [hι.ne ha'.symm]
  rw [← hval p₁, ← hval p₂]
  exact congrFun (congrArg DFunLike.coe hp) (ι a)

private lemma pmf_map_apply_fintype {α β : Type*} [Fintype α] [DecidableEq β]
    (p : PMF α) (f : α → β) (y : β) :
    p.map f y = ∑ x : α, if f x = y then p x else 0 := by
  rw [PMF.map_apply, tsum_fintype]
  exact Finset.sum_congr rfl fun x _ ↦ by
    by_cases h : f x = y <;> [simp [h]; simp [h, Ne.symm h]]

private lemma pmf_map_apply_toReal {α β : Type*} [Fintype α] [DecidableEq β]
    (p : PMF α) (f : α → β) (y : β) :
    (p.map f y).toReal = ∑ x : α, if f x = y then (p x).toReal else 0 := by
  rw [pmf_map_apply_fintype,
    ENNReal.toReal_sum fun x _ ↦ by split_ifs <;> [exact p.apply_ne_top x; simp]]
  exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp

private lemma pmfShannonEntropyReal_map_eq_sum {α β : Type*} [Fintype α] [Fintype β]
    (p : PMF α) (f : α → β) :
    pmfShannonEntropyReal (p.map f) =
      ∑ x : α, -(p x).toReal * Real.log (p.map f (f x)).toReal := by
  classical
  rw [pmfShannonEntropyReal_def]
  have hterm : ∀ y : β, Real.negMulLog (p.map f y).toReal =
      ∑ x : α, if f x = y then -(p x).toReal * Real.log (p.map f (f x)).toReal else 0 := fun y ↦ by
    set L : ℝ := Real.log (p.map f y).toReal
    calc
      Real.negMulLog (p.map f y).toReal = -(p.map f y).toReal * L := rfl
      _ = -(∑ x : α, if f x = y then (p x).toReal else 0) * L := by rw [pmf_map_apply_toReal p f y]
      _ = ∑ x : α, -(if f x = y then (p x).toReal else 0) * L := by
            rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun x _ ↦ by ring
      _ = ∑ x : α, if f x = y then -(p x).toReal * Real.log (p.map f (f x)).toReal else 0 :=
            Finset.sum_congr rfl fun x _ ↦ by by_cases h : f x = y <;> simp [h, L]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single (f x)] <;> [simp; (intro y _ hy; simp [Ne.symm hy]); simp]

private lemma exists_pmf_condIndep_triple {TX TM TY : Type*} [Fintype TX] [Fintype TM] [Fintype TY]
    (r : PMF (TX × TM × TY)) :
    ∃ q : PMF (TX × TM × TY),
      q.map (fun z ↦ (z.1, z.2.1)) = r.map (fun z ↦ (z.1, z.2.1)) ∧
      q.map (fun z ↦ (z.2.1, z.2.2)) = r.map (fun z ↦ (z.2.1, z.2.2)) ∧
      pmfShannonEntropyReal q =
        pmfShannonEntropyReal (r.map fun z ↦ (z.1, z.2.1)) +
          pmfShannonEntropyReal (r.map fun z ↦ (z.2.1, z.2.2)) -
          pmfShannonEntropyReal (r.map fun z ↦ z.2.1) := by
  classical
  let fXM : TX × TM × TY → TX × TM := fun z ↦ (z.1, z.2.1)
  let fMY : TX × TM × TY → TM × TY := fun z ↦ (z.2.1, z.2.2)
  let fM : TX × TM × TY → TM := fun z ↦ z.2.1
  let pXM : PMF (TX × TM) := r.map fXM
  let pMY : PMF (TM × TY) := r.map fMY
  let pM : PMF TM := r.map fM
  have hpXM_sum : ∀ (x : TX) (m : TM), pXM (x, m) = ∑ y : TY, r (x, m, y) := fun x m ↦ by
    dsimp only [pXM]
    rw [pmf_map_apply_fintype, Fintype.sum_prod_type, Finset.sum_eq_single x]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single m] <;>
        [simp [fXM]; (intro m' _ hm'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [fXM, hm']); simp]
    · intro x' _ hx'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [fXM, hx']
    · simp
  have hpMY_sum : ∀ (m : TM) (y : TY), pMY (m, y) = ∑ x : TX, r (x, m, y) := fun m y ↦ by
    dsimp only [pMY]
    rw [pmf_map_apply_fintype, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single (m, y)] <;> simp +contextual [fMY]
  have hpM_sum : ∀ m : TM, pM m = ∑ x : TX, ∑ y : TY, r (x, m, y) := fun m ↦ by
    dsimp only [pM]
    rw [pmf_map_apply_fintype, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single m] <;>
      [simp [fM]; (intro m' _ hm'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [fM, hm']); simp]
  have hpM_eq_sum_x : ∀ m : TM, ∑ x : TX, pXM (x, m) = pM m := fun m ↦ by
    rw [hpM_sum]; exact Finset.sum_congr rfl fun x _ ↦ hpXM_sum x m
  have hpM_eq_sum_y : ∀ m : TM, ∑ y : TY, pMY (m, y) = pM m := fun m ↦ by
    rw [hpM_sum, Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ ↦ hpMY_sum m y
  let w : TX × TM × TY → ℝ≥0∞ := fun z ↦ pXM (z.1, z.2.1) * pMY (z.2.1, z.2.2) * (pM z.2.1)⁻¹
  have hw_sum_y : ∀ (x : TX) (m : TM), ∑ y : TY, w (x, m, y) = pXM (x, m) := fun x m ↦ by
    dsimp only [w]
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hpM_eq_sum_y m]
    by_cases hm0 : pM m = 0
    · have hle : pXM (x, m) ≤ ∑ x' : TX, pXM (x', m) :=
        Finset.single_le_sum (f := fun x' ↦ pXM (x', m)) (fun _ _ ↦ zero_le) (Finset.mem_univ x)
      simp [le_antisymm (hle.trans_eq ((hpM_eq_sum_x m).trans hm0)) zero_le]
    · rw [ENNReal.mul_inv_cancel hm0 (pM.apply_ne_top m), mul_one]
  have hw_sum_x : ∀ (m : TM) (y : TY), ∑ x : TX, w (x, m, y) = pMY (m, y) := fun m y ↦ by
    dsimp only [w]
    rw [← Finset.sum_mul, ← Finset.sum_mul, hpM_eq_sum_x m]
    by_cases hm0 : pM m = 0
    · have hle : pMY (m, y) ≤ ∑ y' : TY, pMY (m, y') :=
        Finset.single_le_sum (f := fun y' ↦ pMY (m, y')) (fun _ _ ↦ zero_le) (Finset.mem_univ y)
      simp [hm0, le_antisymm (hle.trans_eq ((hpM_eq_sum_y m).trans hm0)) zero_le]
    · rw [mul_right_comm, ENNReal.mul_inv_cancel hm0 (pM.apply_ne_top m), one_mul]
  have hw_total : ∑ z : TX × TM × TY, w z = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, hw_sum_y, ← Fintype.sum_prod_type]
    exact pXM.tsum_coe.symm ▸ (tsum_fintype pXM).symm
  let q : PMF (TX × TM × TY) := PMF.ofFintype w hw_total
  have hq_apply : ∀ z : TX × TM × TY, q z = w z := fun _ ↦ rfl
  have hqXM : q.map fXM = pXM := by
    ext ⟨x, m⟩
    rw [pmf_map_apply_fintype, Fintype.sum_prod_type, Finset.sum_eq_single x]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single m]
      · simp only [fXM, ↓reduceIte, hq_apply]; exact hw_sum_y x m
      · intro m' _ hm'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [fXM, hm']
      · simp
    · intro x' _ hx'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [fXM, hx']
    · simp
  have hqMY : q.map fMY = pMY := by
    ext ⟨m, y⟩
    rw [pmf_map_apply_fintype, Fintype.sum_prod_type]
    have h1 : ∀ x : TX, (∑ u : TM × TY, if fMY (x, u) = (m, y) then q (x, u) else 0) =
        w (x, m, y) := fun x ↦ by
      rw [Finset.sum_eq_single (m, y)] <;> simp +contextual [fMY, hq_apply]
    simp_rw [h1]
    exact hw_sum_x m y
  have hqM : q.map fM = pM := by
    change q.map (Prod.snd ∘ fXM) = pM
    rw [← PMF.map_comp, hqXM]
    dsimp only [pXM, pM]
    rw [PMF.map_comp]; rfl
  refine ⟨q, hqXM, hqMY, ?_⟩
  change pmfShannonEntropyReal q =
    pmfShannonEntropyReal pXM + pmfShannonEntropyReal pMY - pmfShannonEntropyReal pM
  rw [← hqXM, ← hqMY, ← hqM, pmfShannonEntropyReal_def, pmfShannonEntropyReal_map_eq_sum q fXM,
    pmfShannonEntropyReal_map_eq_sum q fMY, pmfShannonEntropyReal_map_eq_sum q fM,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ⟨x, m, y⟩ _ ↦ ?_
  rw [hqXM, hqMY, hqM]
  dsimp only [fXM, fMY, fM]
  by_cases hqz : (q (x, m, y)).toReal = 0
  · simp [hqz]
  · have hq_val : (q (x, m, y)).toReal =
        (pXM (x, m)).toReal * (pMY (m, y)).toReal * ((pM m).toReal)⁻¹ := by
      rw [hq_apply]; dsimp only [w]; rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
    have h1 : (pXM (x, m)).toReal ≠ 0 := fun h0 ↦ hqz (by rw [hq_val, h0]; ring)
    have h2 : (pMY (m, y)).toReal ≠ 0 := fun h0 ↦ hqz (by rw [hq_val, h0]; ring)
    have h3 : (pM m).toReal ≠ 0 := fun h0 ↦ hqz (by rw [hq_val, h0, inv_zero]; ring)
    rw [Real.negMulLog, hq_val, Real.log_mul (mul_ne_zero h1 h2) (inv_ne_zero h3),
      Real.log_mul h1 h2, Real.log_inv]
    ring

private def partitionThreeEquiv {I : Type*} [Fintype I] [DecidableEq I] {A : I → Type*}
    {X M Y : Finset I} (hXM : Disjoint X M) (hXY : Disjoint X Y) (hMY : Disjoint M Y)
    (hcov : X ∪ M ∪ Y = Finset.univ) :
    (∀ i : I, A i) ≃ (∀ i : ↥X, A i.val) × (∀ i : ↥M, A i.val) × (∀ i : ↥Y, A i.val) where
  toFun z := (X.restrict z, M.restrict z, Y.restrict z)
  invFun w i :=
    if hX : i ∈ X then w.1 ⟨i, hX⟩
    else if hM : i ∈ M then w.2.1 ⟨i, hM⟩
    else w.2.2 ⟨i, by
      have hi : i ∈ X ∪ M ∪ Y := hcov.symm ▸ Finset.mem_univ i
      simp only [Finset.mem_union, hX, hM, false_or] at hi; exact hi⟩
  left_inv z := by ext i; by_cases hX : i ∈ X <;> by_cases hM : i ∈ M <;> simp [hX, hM]
  right_inv := fun ⟨wx, wm, wy⟩ ↦ by
    ext1
    · ext ⟨i, hi⟩; simp [hi]
    · ext1
      · ext ⟨i, hi⟩; simp [Finset.disjoint_right.mp hXM hi, hi]
      · ext ⟨i, hi⟩; simp [Finset.disjoint_right.mp hXY hi, Finset.disjoint_right.mp hMY hi]

private lemma unionRestrictPair_injective {I : Type*} [DecidableEq I] {A : I → Type*}
    (U V : Finset I) :
    Function.Injective (fun z : ∀ i : ↥(U ∪ V), A i.val ↦
      (Finset.restrict₂ (π := A) Finset.subset_union_left z,
       Finset.restrict₂ (π := A) Finset.subset_union_right z)) := by
  intro z₁ z₂ hz
  ext ⟨i, hi⟩
  rcases Finset.mem_union.mp hi with hiU | hiV
  · exact congrFun (Prod.mk.inj hz).1 ⟨i, hiU⟩
  · exact congrFun (Prod.mk.inj hz).2 ⟨i, hiV⟩

private lemma exists_isEntropicRank_condIndep {I : Type*} [Fintype I] [DecidableEq I]
    {X M Y : Finset I} (hXM : Disjoint X M) (hXY : Disjoint X Y) (hMY : Disjoint M Y)
    (hcov : X ∪ M ∪ Y = Finset.univ) {f : Finset I → ℝ} (hf : IsEntropicRank f) :
    ∃ g : Finset I → ℝ,
      IsEntropicRank g ∧ (∀ A ⊆ X ∪ M, g A = f A) ∧ (∀ A ⊆ M ∪ Y, g A = f A) ∧
      submodCondMutualInfo g X Y M = 0 := by
  rw [isEntropicRank_iff_exists_pi_fintype] at hf
  rcases hf with ⟨A, hFin, p, hp⟩
  let _ : ∀ i, Fintype (A i) := hFin
  let e := partitionThreeEquiv (A := A) hXM hXY hMY hcov
  let r := p.map e
  obtain ⟨q, hqXM, hqMY, hq_ent⟩ := exists_pmf_condIndep_triple r
  let p' : PMF (∀ i : I, A i) := q.map e.symm
  let g : Finset I → ℝ := fun S ↦ pmfShannonEntropyReal (p'.map S.restrict)
  let ιXM : (∀ i : ↥(X ∪ M), A i.val) → (∀ i : ↥X, A i.val) × (∀ i : ↥M, A i.val) :=
    fun z ↦ (Finset.restrict₂ (π := A) Finset.subset_union_left z,
             Finset.restrict₂ (π := A) Finset.subset_union_right z)
  let ιMY : (∀ i : ↥(M ∪ Y), A i.val) → (∀ i : ↥M, A i.val) × (∀ i : ↥Y, A i.val) :=
    fun z ↦ (Finset.restrict₂ (π := A) Finset.subset_union_left z,
             Finset.restrict₂ (π := A) Finset.subset_union_right z)
  have hcompXM : ιXM ∘ (X ∪ M).restrict = (fun z ↦ (z.1, z.2.1)) ∘ e := rfl
  have hcompMY : ιMY ∘ (M ∪ Y).restrict = (fun z ↦ (z.2.1, z.2.2)) ∘ e := rfl
  have hcompM : M.restrict = (fun z ↦ z.2.1) ∘ e := rfl
  have hp'_XM : p'.map (X ∪ M).restrict = p.map (X ∪ M).restrict := by
    apply pmf_map_injective (unionRestrictPair_injective X M)
    dsimp only [p', r] at hqXM ⊢
    rw [PMF.map_comp, PMF.map_comp, hcompXM, Function.comp_assoc, e.self_comp_symm,
      Function.comp_id, hqXM, PMF.map_comp, PMF.map_comp]; rfl
  have hp'_MY : p'.map (M ∪ Y).restrict = p.map (M ∪ Y).restrict := by
    apply pmf_map_injective (unionRestrictPair_injective M Y)
    dsimp only [p', r] at hqMY ⊢
    rw [PMF.map_comp, PMF.map_comp, hcompMY, Function.comp_assoc, e.self_comp_symm,
      Function.comp_id, hqMY, PMF.map_comp, PMF.map_comp]; rfl
  have hgXM : ∀ S ⊆ X ∪ M, g S = f S := fun S hS ↦ by
    have hres : (S.restrict : (∀ i : I, A i) → (∀ i : ↥S, A i.val)) =
        Finset.restrict₂ (π := A) hS ∘ (X ∪ M).restrict := rfl
    dsimp only [g]
    rw [hp S, hres, ← PMF.map_comp, ← PMF.map_comp, hp'_XM]
  have hgMY : ∀ S ⊆ M ∪ Y, g S = f S := fun S hS ↦ by
    have hres : (S.restrict : (∀ i : I, A i) → (∀ i : ↥S, A i.val)) =
        Finset.restrict₂ (π := A) hS ∘ (M ∪ Y).restrict := rfl
    dsimp only [g]
    rw [hp S, hres, ← PMF.map_comp, ← PMF.map_comp, hp'_MY]
  have hg_ent : IsEntropicRank g :=
    isEntropicRank_iff_exists_pi_fintype.mpr ⟨A, hFin, p', fun _ ↦ rfl⟩
  refine ⟨g, hg_ent, hgXM, hgMY, ?_⟩
  have hfXM_ent : f (X ∪ M) = pmfShannonEntropyReal (r.map fun z ↦ (z.1, z.2.1)) := by
    rw [hp (X ∪ M), ← pmfShannonEntropyReal_map_of_injective _ (unionRestrictPair_injective X M),
      PMF.map_comp, hcompXM, ← PMF.map_comp]
  have hfMY_ent : f (M ∪ Y) = pmfShannonEntropyReal (r.map fun z ↦ (z.2.1, z.2.2)) := by
    rw [hp (M ∪ Y), ← pmfShannonEntropyReal_map_of_injective _ (unionRestrictPair_injective M Y),
      PMF.map_comp, hcompMY, ← PMF.map_comp]
  have hfM_ent : f M = pmfShannonEntropyReal (r.map fun z ↦ z.2.1) := by
    rw [hp M, hcompM, ← PMF.map_comp]
  have hgUniv_ent : g (X ∪ Y ∪ M) = pmfShannonEntropyReal q := by
    have huniv : X ∪ Y ∪ M = Finset.univ := by
      rw [← hcov]; ext i; simp only [Finset.mem_union]; tauto
    rw [huniv]
    dsimp only [g, p']
    let ιUniv : (∀ i : ↥(Finset.univ : Finset I), A i.val) → (∀ i : I, A i) :=
      fun z i ↦ z ⟨i, Finset.mem_univ i⟩
    have hιUniv_inj : Function.Injective ιUniv := fun z₁ z₂ hz ↦ by
      ext ⟨i, _⟩; exact congrFun hz i
    have hmap : ((q.map e.symm).map (Finset.univ : Finset I).restrict).map ιUniv =
        q.map e.symm := by rw [PMF.map_comp]; exact PMF.map_id _
    rw [← pmfShannonEntropyReal_map_of_injective _ hιUniv_inj, hmap,
      pmfShannonEntropyReal_map_of_injective _ e.symm.injective]
  rw [submodCondMutualInfo_eq, hgXM (X ∪ M) Finset.Subset.rfl, Finset.union_comm Y M,
    hgMY (M ∪ Y) Finset.Subset.rfl, hgXM M Finset.subset_union_right, hgUniv_ent, hq_ent,
    hfXM_ent, hfMY_ent, hfM_ent]
  ring

/-- **Conditional Independence Gluing of Almost Entropic Profiles**
(Yeung 2002; Matúš 2007):
for any partition `X ∪ M ∪ Y = Finset.univ` of a finite index type `I` into pairwise disjoint sets
`X, M, Y` and any almost entropic profile `f : Finset I → ℝ`, there exists an almost entropic
profile `g : Finset I → ℝ` that agrees with `f` on all subsets of `X ∪ M` and on all subsets of
`M ∪ Y`, and makes `X` and `Y` conditionally independent given `M`
(`submodCondMutualInfo g X Y M = 0`). -/
theorem exists_isAlmostEntropic_condIndep {I : Type*} [Fintype I] [DecidableEq I]
    {X M Y : Finset I} (hXM : Disjoint X M) (hXY : Disjoint X Y) (hMY : Disjoint M Y)
    (hcov : X ∪ M ∪ Y = Finset.univ) {f : Finset I → ℝ} (hf : IsAlmostEntropic f) :
    ∃ g : Finset I → ℝ,
      IsAlmostEntropic g ∧
      (∀ A ⊆ X ∪ M, g A = f A) ∧
      (∀ A ⊆ M ∪ Y, g A = f A) ∧
      submodCondMutualInfo g X Y M = 0 := by
  obtain ⟨fSeq, hfSeq_ent, hfSeq_lim⟩ := mem_closure_iff_seq_limit.mp hf
  have hsum_lim : Filter.Tendsto (fun n ↦ fSeq n (X ∪ M) + fSeq n (M ∪ Y)) Filter.atTop
      (nhds (f (X ∪ M) + f (M ∪ Y))) :=
    ((continuous_apply (X ∪ M)).tendsto f |>.comp hfSeq_lim).add
      ((continuous_apply (M ∪ Y)).tendsto f |>.comp hfSeq_lim)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsum_lim 1 zero_lt_one
  let fSeq' : ℕ → Finset I → ℝ := fun k ↦ fSeq (k + N)
  have hfSeq'_lim : Filter.Tendsto fSeq' Filter.atTop (nhds f) :=
    hfSeq_lim.comp (Filter.tendsto_add_atTop_nat N)
  have hex : ∀ k : ℕ, ∃ g : Finset I → ℝ,
      IsEntropicRank g ∧ (∀ A ⊆ X ∪ M, g A = fSeq' k A) ∧
      (∀ A ⊆ M ∪ Y, g A = fSeq' k A) ∧ submodCondMutualInfo g X Y M = 0 :=
    fun k ↦ exists_isEntropicRank_condIndep hXM hXY hMY hcov (hfSeq_ent (k + N))
  choose gSeq hgSeq_ent hgSeq_XM hgSeq_MY hgSeq_cmi using hex
  let B : ℝ := f (X ∪ M) + f (M ∪ Y) + 1
  let K : Set (Finset I → ℝ) := Set.pi Set.univ fun _ : Finset I ↦ Set.Icc 0 B
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hgSeq_mem : ∀ k : ℕ, gSeq k ∈ K := fun k S _ ↦ by
    have hpoly := (hgSeq_ent k).isPolymatroidRank
    refine ⟨hpoly.nonneg S, ?_⟩
    have huniv : X ∪ Y ∪ M = Finset.univ := by
      rw [← hcov]; ext i; simp only [Finset.mem_union]; tauto
    have hle_univ : gSeq k S ≤ gSeq k (X ∪ Y ∪ M) := huniv ▸ hpoly.mono (Finset.subset_univ S)
    have hcmi := hgSeq_cmi k
    rw [submodCondMutualInfo_eq, hgSeq_XM k (X ∪ M) Finset.Subset.rfl, Finset.union_comm Y M,
      hgSeq_MY k (M ∪ Y) Finset.Subset.rfl, hgSeq_XM k M Finset.subset_union_right] at hcmi
    have hM_nn : 0 ≤ fSeq' k M := (mem_entropicRegion_iff.mp (hfSeq_ent (k + N))).nonneg M
    have hdist := (Real.dist_eq _ _ ▸ (hN (k + N) (Nat.le_add_left N k)).le)
    have hupper : fSeq' k (X ∪ M) + fSeq' k (M ∪ Y) ≤ B := by
      dsimp only [fSeq', B]; linarith [(abs_le.mp hdist).2]
    linarith
  obtain ⟨g, _, φ, hφ_mono, hφ_lim⟩ := hK_compact.tendsto_subseq hgSeq_mem
  have hg_aent : IsAlmostEntropic g :=
    mem_closure_of_tendsto hφ_lim (Filter.Eventually.of_forall fun k ↦ hgSeq_ent (φ k))
  have hfφ_lim : Filter.Tendsto (fSeq' ∘ φ) Filter.atTop (nhds f) :=
    hfSeq'_lim.comp hφ_mono.tendsto_atTop
  refine ⟨g, hg_aent, fun A hA ↦ ?_, fun A hA ↦ ?_, ?_⟩
  · exact tendsto_nhds_unique ((continuous_apply A).tendsto g |>.comp hφ_lim)
      (((continuous_apply A).tendsto f |>.comp hfφ_lim).congr fun k ↦ (hgSeq_XM (φ k) A hA).symm)
  · exact tendsto_nhds_unique ((continuous_apply A).tendsto g |>.comp hφ_lim)
      (((continuous_apply A).tendsto f |>.comp hfφ_lim).congr fun k ↦ (hgSeq_MY (φ k) A hA).symm)
  · have hcont : Continuous (fun h : Finset I → ℝ ↦ submodCondMutualInfo h X Y M) := by
      simp_rw [submodCondMutualInfo_eq]; fun_prop
    exact tendsto_nhds_unique ((hcont.tendsto g).comp hφ_lim)
      (tendsto_const_nhds.congr fun k ↦ (hgSeq_cmi (φ k)).symm)

/-- **The Copy Lemma** (Zhang–Yeung 1998; Dougherty–Freiling–Zeger 2011):
given disjoint subsets `X, T : Finset I` of a finite index type `I` with `a ∉ X` and
`insert a (X ∪ T) = Finset.univ`, and an almost entropic profile `f : Finset I → ℝ`, there exists
an almost entropic extension `g : Finset (Option I) → ℝ` (where `none` is the fresh copy variable
and `some` embeds `I`) such that:
1. `g (A.image Option.some) = f A` for all `A : Finset I`,
2. `some a` and `none` are symmetric over `X`:
   `IsSetSymmetricOn g (insert none (insert (some a) (X.image Option.some))) (some a) none`,
3. `none` and `insert (some a) (T.image Option.some)` are conditionally independent given
   `X.image Option.some`:
   `submodCondMutualInfo g {none} (insert (some a) (T.image Option.some))
     (X.image Option.some) = 0`. -/
theorem exists_isAlmostEntropic_copy {I : Type*} [Fintype I] [DecidableEq I]
    (a : I) {X T : Finset I} (haX : a ∉ X) (hXT : Disjoint X T)
    (hcov : insert a (X ∪ T) = Finset.univ) {f : Finset I → ℝ} (hf : IsAlmostEntropic f) :
    ∃ g : Finset (Option I) → ℝ,
      IsAlmostEntropic g ∧
      (∀ A : Finset I, g (A.image Option.some) = f A) ∧
      IsSetSymmetricOn g (insert none (insert (some a) (X.image Option.some))) (some a) none ∧
      submodCondMutualInfo g {none} (insert (some a) (T.image Option.some))
        (X.image Option.some) = 0 := by
  let φ : Option I → Finset I := fun o ↦ Option.casesOn o {a} fun i ↦ {i}
  let f₀ : Finset (Option I) → ℝ := pullbackProfile φ f
  have hf₀_aent : IsAlmostEntropic f₀ := hf.pullbackProfile φ
  have hbiUnion_some : ∀ A : Finset I, (A.image Option.some).biUnion φ = A := fun A ↦ by
    ext i; simp [φ]
  have hf₀_some : ∀ A : Finset I, f₀ (A.image Option.some) = f A := fun A ↦ by
    dsimp only [f₀]; rw [pullbackProfile_apply, hbiUnion_some]
  have hf₀_none : ∀ A : Finset I, f₀ (insert none (A.image Option.some)) = f (insert a A) :=
    fun A ↦ by
      dsimp only [f₀]; rw [pullbackProfile_apply, Finset.biUnion_insert, hbiUnion_some]; simp [φ]
  let X' : Finset (Option I) := {none}
  let M' : Finset (Option I) := X.image Option.some
  let Y' : Finset (Option I) := (insert a T).image Option.some
  have hY'_eq : Y' = insert (some a) (T.image Option.some) := Finset.image_insert _ _ _
  have hX'M' : Disjoint X' M' := by simp [X', M']
  have hX'Y' : Disjoint X' Y' := by simp [X', Y']
  have hM'Y' : Disjoint M' Y' := by
    rw [Finset.disjoint_image (Option.some_injective I)]
    exact Finset.disjoint_insert_right.mpr ⟨haX, hXT⟩
  have hcov' : X' ∪ M' ∪ Y' = Finset.univ := by
    ext o
    cases o with
    | none => simp [X']
    | some i =>
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, X', M', Y', Finset.mem_singleton,
        reduceCtorEq, false_or, Finset.mem_image, Option.some.injEq, exists_eq_right]
      have hi : i ∈ insert a (X ∪ T) := hcov.symm ▸ Finset.mem_univ i
      rcases Finset.mem_insert.mp hi with hia | hiXT
      · right; rw [hia]; exact Finset.mem_insert_self a T
      · exact (Finset.mem_union.mp hiXT).elim Or.inl
          (fun hiT ↦ Or.inr (Finset.mem_insert_of_mem hiT))
  obtain ⟨g, hg_aent, hg_XM, hg_MY, hg_cmi⟩ :=
    exists_isAlmostEntropic_condIndep hX'M' hX'Y' hM'Y' hcov' hf₀_aent
  have hg_some : ∀ A : Finset I, g (A.image Option.some) = f A := fun A ↦ by
    have hsub : A.image Option.some ⊆ M' ∪ Y' := by
      intro o ho
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ho
      have hi : i ∈ X ∪ insert a T := by
        have : i ∈ insert a (X ∪ T) := hcov.symm ▸ Finset.mem_univ i
        rcases Finset.mem_insert.mp this with hia | h1
        · rw [hia]; exact Finset.mem_union_right X (Finset.mem_insert_self a T)
        · exact (Finset.mem_union.mp h1).elim (Finset.mem_union_left _)
            (fun hT ↦ Finset.mem_union_right X (Finset.mem_insert_of_mem hT))
      rw [← Finset.image_union]
      exact Finset.mem_image_of_mem Option.some hi
    rw [hg_MY _ hsub, hf₀_some]
  have hg_none_X : ∀ J ⊆ X, g (insert none (J.image Option.some)) = f (insert a J) :=
    fun J hJ ↦ by
      have hsub : insert none (J.image Option.some) ⊆ X' ∪ M' := fun o ho ↦
        (Finset.mem_insert.mp ho).elim
          (fun h ↦ h ▸ Finset.mem_union_left M' (Finset.mem_singleton_self none))
          (fun hoJ ↦ Finset.mem_union_right X' (Finset.image_subset_image hJ hoJ))
      rw [hg_XM _ hsub, hf₀_none]
  refine ⟨g, hg_aent, hg_some, ?_, hY'_eq ▸ hg_cmi⟩
  intro B hB
  have hB_sub : B ⊆ X.image Option.some := fun o ho ↦ by
    have ho' := hB ho
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at ho'
    tauto
  let J : Finset I := Finset.univ.filter fun i ↦ some i ∈ B
  have hJX : J ⊆ X := fun i hi ↦ by simpa using hB_sub (Finset.mem_filter.mp hi).2
  have hJ_img : J.image Option.some = B := by
    ext o
    cases o with
    | none =>
      simp only [Finset.mem_image, reduceCtorEq, and_false, exists_false, false_iff]
      intro hnone
      have := hB hnone
      simp at this
    | some i => simp [J]
  rw [← hJ_img, ← Finset.image_insert, hg_some (insert a J), hg_none_X J hJX]

end CondIndepAndCopy

end

end

end PaperLib.InformationTheory
