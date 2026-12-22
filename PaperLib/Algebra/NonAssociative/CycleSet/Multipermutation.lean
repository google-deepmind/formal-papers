module

public import PaperLib.Algebra.NonAssociative.CycleSet.Basic

/-!
# Multipermutation Cycle Sets, Iterated Retractions, and Retraction Levels

This module develops the Etingof--Schedler--Soloviev and Gateva-Ivanova--Van den Bergh iterated
retraction theory and multipermutation hierarchy for Rump cycle sets (`YangBaxter.CycleSet`). We
formalize irretractable and retractable cycle sets (`PaperLib.YangBaxter.CycleSet.IsIrretractable`,
`PaperLib.YangBaxter.CycleSet.IsRetractable`), unconditional congruence and retraction isomorphism
for irretractable cycle sets
(`PaperLib.YangBaxter.CycleSet.IsIrretractable.isCongruence_retractSetoid`,
`PaperLib.YangBaxter.CycleSet.IsIrretractable.retEquiv`), permutation cycle set characterizations
of singleton retractions (`PaperLib.YangBaxter.CycleSet.natCard_ret_eq_one_iff_isPermutation`),
functoriality and universal quotient isomorphisms for the retraction operator $\mathrm{Ret}(X)$
(`PaperLib.YangBaxter.CycleSet.retMapEquiv`, `PaperLib.YangBaxter.CycleSet.retEquivOfSurjective`),
the iterated retraction tower $\mathrm{Ret}^r(X)$ on finite cycle sets
(`PaperLib.YangBaxter.CycleSet.IteratedRet`) with its cardinality equality criterion
(`PaperLib.YangBaxter.CycleSet.natCard_iteratedRet_succ_eq_iff_isIrretractable`),
exact multipermutation levels and their cardinality and level-$1$ characterizations
(`PaperLib.YangBaxter.CycleSet.IsMultipermutationOfLevel`,
`PaperLib.YangBaxter.CycleSet.isMultipermutationOfLevel_iff_natCard`,
`PaperLib.YangBaxter.CycleSet.isMultipermutationOfLevel_one_iff_isPermutation`,
`PaperLib.YangBaxter.CycleSet.IsMultipermutation`,
`PaperLib.YangBaxter.CycleSet.multipermLevel`), and explicit benchmark and separation witnesses
including Rump's four-element transpose cycle set
(`PaperLib.YangBaxter.CycleSet.isIrretractable_rumpTransposeFour`,
`PaperLib.YangBaxter.CycleSet.natCard_iteratedRet_rumpTransposeFour`,
`PaperLib.YangBaxter.CycleSet.not_isMultipermutationOfLevel_rumpTransposeFour`) and a dihedral
four-element irretractable model (`PaperLib.YangBaxter.CycleSet.irretractableFour`).

## Main declarations

- `PaperLib.YangBaxter.CycleSet.IsIrretractable`, `PaperLib.YangBaxter.CycleSet.IsRetractable`,
  `PaperLib.YangBaxter.CycleSet.IsTranspose.isIrretractable`,
  `PaperLib.YangBaxter.CycleSetEquiv.sigma_eq_iff`,
  `PaperLib.YangBaxter.CycleSetEquiv.isIrretractable_iff`,
  `PaperLib.YangBaxter.CycleSetEquiv.isRetractable_iff`,
  `PaperLib.YangBaxter.CycleSet.IsIrretractable.isCongruence_retractSetoid`,
  `PaperLib.YangBaxter.CycleSet.bijective_retHom_iff`,
  `PaperLib.YangBaxter.CycleSet.IsIrretractable.retEquiv`,
  `PaperLib.YangBaxter.CycleSet.subsingleton_ret_iff`,
  `PaperLib.YangBaxter.CycleSet.subsingleton_ret_iff_isPermutation`,
  `PaperLib.YangBaxter.CycleSet.natCard_ret_eq_one_iff`,
  `PaperLib.YangBaxter.CycleSet.natCard_ret_eq_one_iff_isPermutation`: irretractability,
  retractability, unconditional retraction isomorphism, and permutation characterization of
  singleton retractions.
- `PaperLib.YangBaxter.CycleSet.retMapEquiv`, `PaperLib.YangBaxter.CycleSet.retEquivOfSurjective`:
  functorial action of cycle set equivalences on retractions and first-isomorphism equivalence for
  morphisms with kernel $\sim_\sigma$.
- `PaperLib.YangBaxter.CycleSet.IteratedRet`,
  `PaperLib.YangBaxter.CycleSet.instCycleSetIteratedRet`,
  `PaperLib.YangBaxter.CycleSet.instFiniteIteratedRet`,
  `PaperLib.YangBaxter.CycleSet.instIsNondegenerateIteratedRet`,
  `PaperLib.YangBaxter.CycleSet.iteratedRetZeroEquiv`,
  `PaperLib.YangBaxter.CycleSet.iteratedRetStepEquiv`,
  `PaperLib.YangBaxter.CycleSet.iteratedRetOneEquiv`,
  `PaperLib.YangBaxter.CycleSet.iteratedRetSuccEquiv`,
  `PaperLib.YangBaxter.CycleSet.iteratedRetMapEquiv`,
  `PaperLib.YangBaxter.CycleSet.natCard_iteratedRet_congr`,
  `PaperLib.YangBaxter.CycleSet.natCard_iteratedRet_antitone`,
  `PaperLib.YangBaxter.CycleSet.natCard_ret_eq_iff_isIrretractable`,
  `PaperLib.YangBaxter.CycleSet.natCard_iteratedRet_succ_eq_iff_isIrretractable`,
  `PaperLib.YangBaxter.CycleSet.IsIrretractable.iteratedRetEquiv`: iterated retraction tower on
  finite cycle sets, non-degeneracy inheritance, shift and functoriality isomorphisms, cardinality
  invariance, monotonicity, and irretractability equality criterion.
- `PaperLib.YangBaxter.CycleSet.IsMultipermutationOfLevel`,
  `PaperLib.YangBaxter.CycleSet.isMultipermutationOfLevel_iff`,
  `PaperLib.YangBaxter.CycleSet.isMultipermutationOfLevel_iff_natCard`,
  `PaperLib.YangBaxter.CycleSet.IsMultipermutationOfLevel.unique`,
  `PaperLib.YangBaxter.CycleSet.isMultipermutationOfLevel_one_iff`,
  `PaperLib.YangBaxter.CycleSet.isMultipermutationOfLevel_one_iff_isPermutation`,
  `PaperLib.YangBaxter.CycleSet.isMultipermutationOfLevel_succ_iff`,
  `PaperLib.YangBaxter.CycleSet.IsMultipermutation`,
  `PaperLib.YangBaxter.CycleSet.multipermLevel`: multipermutation cycle sets, exact
  multipermutation level characterizations, uniqueness, and step reduction.
- `PaperLib.YangBaxter.CycleSet.isMultipermutationOfLevel_trivial`,
  `PaperLib.YangBaxter.CycleSet.isMultipermutationOfLevel_zmod`,
  `PaperLib.YangBaxter.CycleSet.isMultipermutationOfLevel_rumpFour`,
  `PaperLib.YangBaxter.CycleSet.isIrretractable_rumpTransposeFour`,
  `PaperLib.YangBaxter.CycleSet.natCard_iteratedRet_rumpTransposeFour`,
  `PaperLib.YangBaxter.CycleSet.not_isMultipermutation_rumpTransposeFour`,
  `PaperLib.YangBaxter.CycleSet.not_isMultipermutationOfLevel_rumpTransposeFour`,
  `PaperLib.YangBaxter.CycleSet.irretractableFour`,
  `PaperLib.YangBaxter.CycleSet.exists_nontrivial_isMultipermutationOfLevel_one`,
  `PaperLib.YangBaxter.CycleSet.exists_nontrivial_isMultipermutationOfLevel_two`,
  `PaperLib.YangBaxter.CycleSet.exists_nontrivial_isIrretractable`: explicit level-$1$, level-$2$,
  and irretractable benchmarks and separation witnesses.

## References

- P. Etingof, T. Schedler, and A. Soloviev, *Set-theoretical solutions to the quantum
  Yang--Baxter equation*, Duke Mathematical Journal 100 (1999), no. 2, 169--209,
  doi:10.1215/s0012-7094-99-10007-x.
- P. Etingof, A. Soloviev, and R. Guralnick, *Indecomposable set-theoretical solutions to the
  quantum Yang--Baxter equation on a set with a prime number of elements*, Journal of Algebra
  242 (2001), no. 2, 709--719, doi:10.1006/jabr.2001.8842.
- W. Rump, *A decomposition theorem for square-free unitary solutions of the quantum Yang--Baxter
  equation*, Advances in Mathematics 193 (2005), 40--55 (online 2004),
  doi:10.1016/j.aim.2004.03.019.
- C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer-Verlag, New York,
  1995, ISBN 0-387-94370-6, doi:10.1007/978-1-4612-0783-2.
* Arpan Kanrar, Saikat Panja, *Cycle matrices: A combinatorial approach to the set-theoretic
  solutions of the Quantum Yang-Baxter Equation*, arXiv:2303.09398 (2023) (source licensed under
  CC BY 4.0).
-/

public section

namespace PaperLib

namespace YangBaxter

open _root_.YangBaxter

namespace CycleSet

open _root_.YangBaxter.CycleSet

/-! ### Section 1: Irretractable and Retractable Cycle Sets -/

section IrretractableAndRetractable

variable {X Y : Type*} [CycleSet X] [CycleSet Y]

variable (X) in
/-- A cycle set $X$ is irretractable if the left multiplication assignment
$\sigma : X \to \mathrm{Sym}(X)$, $x \mapsto \sigma_x$, is injective. -/
@[expose] def IsIrretractable : Prop := Function.Injective (sigma : X → Equiv.Perm X)

/-- Definitional equality for `PaperLib.YangBaxter.CycleSet.IsIrretractable`. -/
lemma isIrretractable_def :
    IsIrretractable X = Function.Injective (sigma : X → Equiv.Perm X) := rfl

@[simp, grind =] lemma isIrretractable_iff :
    IsIrretractable X ↔ Function.Injective (sigma : X → Equiv.Perm X) := Iff.rfl

variable (X) in
/-- A cycle set $X$ is retractable if it is not irretractable, i.e., two distinct elements induce
the same left multiplication permutation $\sigma_x = \sigma_y$. -/
@[expose] def IsRetractable : Prop := ¬ IsIrretractable X

/-- Definitional equality for `PaperLib.YangBaxter.CycleSet.IsRetractable`. -/
lemma isRetractable_def : IsRetractable X = ¬ IsIrretractable X := rfl

@[simp, grind =] lemma isRetractable_iff :
    IsRetractable X ↔ ¬ IsIrretractable X := Iff.rfl

/-- Existential characterization of retractability: there exist $x \neq y$ in $X$ with
$\sigma_x = \sigma_y$. -/
theorem isRetractable_iff_exists_ne :
    IsRetractable X ↔ ∃ x y : X, x ≠ y ∧ sigma x = sigma y := by
  rw [isRetractable_iff, isIrretractable_iff, Function.Injective]
  push Not
  exact ⟨fun ⟨x, y, hσ, hne⟩ ↦ ⟨x, y, hne, hσ⟩, fun ⟨x, y, hne, hσ⟩ ↦ ⟨x, y, hσ, hne⟩⟩

/-- Every retractable cycle set has at least two distinct elements. -/
theorem IsRetractable.nontrivial (h : IsRetractable X) : Nontrivial X := by
  obtain ⟨x, y, hne, _⟩ := isRetractable_iff_exists_ne.mp h
  exact ⟨⟨x, y, hne⟩⟩

/-- Every subsingleton cycle set is irretractable. -/
theorem IsIrretractable.of_subsingleton [Subsingleton X] : IsIrretractable X :=
  fun _ _ _ ↦ Subsingleton.elim _ _

/-- Every transpose cycle set is irretractable. -/
theorem IsTranspose.isIrretractable [IsTranspose X] : IsIrretractable X :=
  IsTranspose.injective_sigma

/-- No subsingleton cycle set is retractable. -/
theorem not_isRetractable_of_subsingleton [Subsingleton X] : ¬ IsRetractable X :=
  fun h ↦ h IsIrretractable.of_subsingleton

end IrretractableAndRetractable

end CycleSet

namespace CycleSetEquiv

section IrretractableInvariance

variable {X Y : Type*} [CycleSet X] [CycleSet Y]

/-- Cycle set equivalences preserve equality of left multiplications:
$\sigma_{e(x_1)} = \sigma_{e(x_2)} \iff \sigma_{x_1} = \sigma_{x_2}$. -/
@[simp, grind =] theorem sigma_eq_iff (e : CycleSetEquiv X Y) (x₁ x₂ : X) :
    _root_.YangBaxter.CycleSet.sigma (e x₁) = _root_.YangBaxter.CycleSet.sigma (e x₂) ↔
      _root_.YangBaxter.CycleSet.sigma x₁ = _root_.YangBaxter.CycleSet.sigma x₂ := by
  refine ⟨fun h ↦ Equiv.ext fun z ↦ EquivLike.injective e ?_,
    fun h ↦ Equiv.ext fun y ↦ ?_⟩
  · rw [e.map_sigma, e.map_sigma, h]
  · obtain ⟨z, rfl⟩ := EquivLike.surjective e y
    rw [← e.map_sigma, ← e.map_sigma, h]

/-- Irretractability is invariant under cycle set equivalences. -/
theorem isIrretractable_iff (e : CycleSetEquiv X Y) :
    CycleSet.IsIrretractable X ↔ CycleSet.IsIrretractable Y := by
  rw [CycleSet.isIrretractable_iff, CycleSet.isIrretractable_iff]
  refine ⟨fun hX y₁ y₂ hy ↦ ?_, fun hY x₁ x₂ hx ↦ ?_⟩
  · rw [← e.apply_symm_apply y₁, ← e.apply_symm_apply y₂, sigma_eq_iff e] at hy
    exact EquivLike.injective e.symm (hX hy)
  · exact EquivLike.injective e (hY ((sigma_eq_iff e x₁ x₂).mpr hx))

/-- Retractability is invariant under cycle set equivalences. -/
theorem isRetractable_iff (e : CycleSetEquiv X Y) :
    CycleSet.IsRetractable X ↔ CycleSet.IsRetractable Y := by
  rw [CycleSet.isRetractable_def, CycleSet.isRetractable_def, isIrretractable_iff e]

end IrretractableInvariance

end CycleSetEquiv

namespace CycleSet

open _root_.YangBaxter.CycleSet

section IrretractableRetProperties

variable {X : Type*} [CycleSet X]

/-- The retraction equivalence relation $\sim_\sigma$ is $\bot$ if and only if $X$ is
irretractable. -/
theorem retractSetoid_eq_bot_iff : retractSetoid X = ⊥ ↔ IsIrretractable X := by
  rw [isIrretractable_iff]
  refine ⟨fun h x y hxy ↦ ?_, fun h ↦ Setoid.ext fun x y ↦ ?_⟩
  · have hrel : retractSetoid X x y := hxy
    rwa [h, Setoid.bot_def] at hrel
  · rw [retractSetoid_rel, Setoid.bot_def]
    exact ⟨fun hxy ↦ h hxy, fun hxy ↦ hxy ▸ rfl⟩

/-- Whenever $X$ is irretractable, the retraction equivalence relation $\sim_\sigma = \bot$ is
unconditionally a congruence on $X$ without finiteness or non-degeneracy hypotheses. -/
theorem IsIrretractable.isCongruence_retractSetoid (h : IsIrretractable X) :
    IsCongruence X (retractSetoid X) := by
  rw [retractSetoid_eq_bot_iff.mpr h]
  infer_instance

/-- The retraction equivalence relation $\sim_\sigma$ is $\top$ if and only if all left
multiplications on $X$ coincide. -/
theorem retractSetoid_eq_top_iff :
    retractSetoid X = ⊤ ↔ ∀ x y : X, sigma x = sigma y := by
  refine ⟨fun h x y ↦ ?_, fun h ↦ Setoid.ext fun x y ↦ ?_⟩
  · rw [← retractSetoid_rel, h]
    exact _root_.trivial
  · rw [retractSetoid_rel]
    exact ⟨fun _ ↦ _root_.trivial, fun _ ↦ h x y⟩

/-- Nonemptiness of $X$ passes to the retraction quotient $\mathrm{Ret}(X)$. -/
instance instNonemptyRet [Nonempty X] : Nonempty (Ret X) :=
  ‹Nonempty X›.map retMk

/-- The retraction carrier $\mathrm{Ret}(X)$ is nonempty if and only if $X$ is nonempty. -/
@[grind =] theorem nonempty_ret_iff : Nonempty (Ret X) ↔ Nonempty X :=
  ⟨fun ⟨q⟩ ↦ Quotient.inductionOn q fun x ↦ ⟨x⟩, fun h ↦ h.map retMk⟩

/-- The retraction carrier $\mathrm{Ret}(X)$ is a subsingleton if and only if all left
multiplications $\sigma_x$ on $X$ coincide. -/
theorem subsingleton_ret_iff : Subsingleton (Ret X) ↔ ∀ x y : X, sigma x = sigma y :=
  ⟨fun h x y ↦ retMk_eq_iff.mp (h.elim (retMk x) (retMk y)),
    fun h ↦ ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun x y ↦ retMk_eq_iff.mpr (h x y)⟩⟩

/-- The retraction carrier $\mathrm{Ret}(X)$ is a subsingleton if and only if $X$ is a permutation
cycle set. -/
theorem subsingleton_ret_iff_isPermutation : Subsingleton (Ret X) ↔ IsPermutation X :=
  subsingleton_ret_iff.trans isPermutation_iff_forall_sigma_eq.symm

/-- The retraction carrier $\mathrm{Ret}(X)$ is nontrivial if and only if there exist elements
$x, y \in X$ with $\sigma_x \neq \sigma_y$. -/
theorem nontrivial_ret_iff : Nontrivial (Ret X) ↔ ∃ x y : X, sigma x ≠ sigma y := by
  rw [← not_subsingleton_iff_nontrivial, subsingleton_ret_iff]
  push Not
  rfl

/-- For a nonempty cycle set $X$, the retraction carrier $\mathrm{Ret}(X)$ has cardinality $1$ if
and only if all left multiplications $\sigma_x$ on $X$ coincide. -/
theorem natCard_ret_eq_one_iff [Nonempty X] :
    Nat.card (Ret X) = 1 ↔ ∀ x y : X, sigma x = sigma y := by
  rw [Nat.card_eq_one_iff_exists, ← subsingleton_ret_iff]
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨fun a b ↦ (hq a).trans (hq b).symm⟩, fun h ↦ ?_⟩
  obtain ⟨q⟩ := instNonemptyRet (X := X)
  exact ⟨q, fun a ↦ h.elim a q⟩

/-- For a nonempty cycle set $X$, $|\mathrm{Ret}(X)| = 1$ if and only if $X$ is a permutation
cycle set. -/
theorem natCard_ret_eq_one_iff_isPermutation [Nonempty X] :
    Nat.card (Ret X) = 1 ↔ IsPermutation X :=
  natCard_ret_eq_one_iff.trans isPermutation_iff_forall_sigma_eq.symm

end IrretractableRetProperties

section RetBijective

variable {X : Type*} [CycleSet X] [IsCongruence X (retractSetoid X)]

/-- The canonical retraction homomorphism $\pi_{\mathrm{ret}} : X \to \mathrm{Ret}(X)$ is bijective
if and only if $X$ is irretractable. -/
theorem bijective_retHom_iff : Function.Bijective (retHom X) ↔ IsIrretractable X := by
  rw [Function.Bijective, isIrretractable_iff]
  refine ⟨fun ⟨hinj, _⟩ x y hxy ↦ hinj ?_, fun hinj ↦ ⟨fun x y hxy ↦ ?_, isEpimorphism_retHom⟩⟩
  · rw [retHom_apply, retHom_apply, retMk_eq_iff]
    exact hxy
  · rw [retHom_apply, retHom_apply, retMk_eq_iff] at hxy
    exact hinj hxy

end RetBijective

section IrretractableRetEquiv

variable {X : Type*} [CycleSet X]

/-- Any irretractable cycle set $X$ (of arbitrary cardinality and without auxiliary congruence
hypotheses) is canonically isomorphic as a cycle set to its retraction $\mathrm{Ret}(X)$ via the
projection $\pi_{\mathrm{ret}} : x \mapsto [x]$. -/
@[expose] noncomputable def IsIrretractable.retEquiv (h : IsIrretractable X) :
    @CycleSetEquiv X (Ret X) _ (@instCycleSetRet X _ h.isCongruence_retractSetoid) :=
  let _ : IsCongruence X (retractSetoid X) := h.isCongruence_retractSetoid
  { toEquiv := Equiv.ofBijective (retHom X) (bijective_retHom_iff.mpr h)
    map_sigma' := (retHom X).map_sigma }

/-- Definitional equality for `PaperLib.YangBaxter.CycleSet.IsIrretractable.retEquiv`. -/
lemma IsIrretractable.retEquiv_def (h : IsIrretractable X) :
    (@_root_.YangBaxter.CycleSetEquiv.toEquiv X (Ret X) _
      (@instCycleSetRet X _ h.isCongruence_retractSetoid) h.retEquiv) =
      let _ : IsCongruence X (retractSetoid X) := h.isCongruence_retractSetoid
      Equiv.ofBijective (retHom X) (bijective_retHom_iff.mpr h) := rfl

@[simp, grind =] lemma IsIrretractable.retEquiv_apply (h : IsIrretractable X) (x : X) :
    h.retEquiv x = retMk x := rfl

@[simp, grind =] lemma IsIrretractable.retEquiv_symm_retMk (h : IsIrretractable X) (x : X) :
    (@_root_.YangBaxter.CycleSetEquiv.symm X (Ret X) _
      (@instCycleSetRet X _ h.isCongruence_retractSetoid) h.retEquiv) (retMk x) = x :=
  let _ : IsCongruence X (retractSetoid X) := h.isCongruence_retractSetoid
  h.retEquiv.symm_apply_apply x

end IrretractableRetEquiv

/-! ### Section 2: Functoriality of Retraction and Iterated Retraction Tower -/

section RetFunctoriality

variable {X Y Z Q : Type*} [CycleSet X] [CycleSet Y] [CycleSet Z] [CycleSet Q]
  [IsCongruence X (retractSetoid X)] [IsCongruence Y (retractSetoid Y)]
  [IsCongruence Z (retractSetoid Z)]

/-- Functorial cycle set isomorphism $\mathrm{Ret}(X) \simeq \mathrm{Ret}(Y)$ induced by a cycle
set isomorphism $e : X \simeq Y$. -/
@[expose] def retMapEquiv (e : CycleSetEquiv X Y) : CycleSetEquiv (Ret X) (Ret Y) where
  toFun := Quotient.lift (fun x : X ↦ retMk (e x)) fun x₁ x₂ h ↦
    retMk_eq_iff.mpr ((CycleSetEquiv.sigma_eq_iff e x₁ x₂).mpr h)
  invFun := Quotient.lift (fun y : Y ↦ retMk (e.symm y)) fun y₁ y₂ h ↦
    retMk_eq_iff.mpr ((CycleSetEquiv.sigma_eq_iff e.symm y₁ y₂).mpr h)
  left_inv q := Quotient.inductionOn q fun x ↦ by
    change retMk (e.symm (e x)) = retMk x
    rw [e.symm_apply_apply]
  right_inv q := Quotient.inductionOn q fun y ↦ by
    change retMk (e (e.symm y)) = retMk y
    rw [e.apply_symm_apply]
  map_sigma' q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun x₁ x₂ ↦
    congr_arg retMk (e.map_sigma x₁ x₂)

/-- Definitional equality for `PaperLib.YangBaxter.CycleSet.retMapEquiv`. -/
lemma retMapEquiv_def (e : CycleSetEquiv X Y) :
    (retMapEquiv e : Ret X → Ret Y) =
      Quotient.lift (fun x : X ↦ retMk (e x)) (fun x₁ x₂ h ↦
        retMk_eq_iff.mpr ((CycleSetEquiv.sigma_eq_iff e x₁ x₂).mpr h)) := rfl

@[simp, grind =] lemma retMapEquiv_retMk (e : CycleSetEquiv X Y) (x : X) :
    retMapEquiv e (retMk x) = retMk (e x) := rfl

@[simp, grind =] lemma retMapEquiv_symm (e : CycleSetEquiv X Y) :
    (retMapEquiv e).symm = retMapEquiv e.symm :=
  _root_.YangBaxter.CycleSetEquiv.ext fun q ↦ Quotient.inductionOn q fun _ ↦ rfl

@[simp, grind =] lemma retMapEquiv_refl :
    retMapEquiv (_root_.YangBaxter.CycleSetEquiv.refl X) =
      _root_.YangBaxter.CycleSetEquiv.refl (Ret X) :=
  _root_.YangBaxter.CycleSetEquiv.ext fun q ↦ Quotient.inductionOn q fun _ ↦ rfl

/-- Functoriality of `PaperLib.YangBaxter.CycleSet.retMapEquiv` with respect to transitive
composition. -/
theorem retMapEquiv_trans (e₁ : CycleSetEquiv X Y) (e₂ : CycleSetEquiv Y Z) :
    retMapEquiv (e₁.trans e₂) = (retMapEquiv e₁).trans (retMapEquiv e₂) :=
  _root_.YangBaxter.CycleSetEquiv.ext fun q ↦ Quotient.inductionOn q fun _ ↦ rfl

/-- Universal quotient isomorphism $\mathrm{Ret}(X) \simeq Q$ induced by a surjective cycle set
homomorphism $f : X \to Q$ whose kernel coincides with $\sim_\sigma$. -/
@[expose] noncomputable def retEquivOfSurjective (f : CycleSetHom X Q) (hf : Function.Surjective f)
    (hker : ∀ x y : X, f x = f y ↔ sigma x = sigma y) :
    CycleSetEquiv (Ret X) Q where
  toEquiv := Equiv.ofBijective
    (Quotient.lift f fun x y h ↦ (hker x y).mpr h)
    ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun x y hxy ↦ retMk_eq_iff.mpr ((hker x y).mp hxy),
      fun q ↦ (hf q).elim fun x hx ↦ ⟨retMk x, hx⟩⟩
  map_sigma' q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun x y ↦ f.map_sigma x y

/-- Definitional equality for `PaperLib.YangBaxter.CycleSet.retEquivOfSurjective`. -/
lemma retEquivOfSurjective_def (f : CycleSetHom X Q) (hf : Function.Surjective f)
    (hker : ∀ x y : X, f x = f y ↔ sigma x = sigma y) :
    (retEquivOfSurjective f hf hker : Ret X → Q) =
      Quotient.lift f (fun x y h ↦ (hker x y).mpr h) := rfl

@[simp, grind =] lemma retEquivOfSurjective_retMk (f : CycleSetHom X Q)
    (hf : Function.Surjective f) (hker : ∀ x y : X, f x = f y ↔ sigma x = sigma y) (x : X) :
    retEquivOfSurjective f hf hker (retMk x) = f x := rfl

@[simp, grind =] lemma retEquivOfSurjective_symm_apply (f : CycleSetHom X Q)
    (hf : Function.Surjective f) (hker : ∀ x y : X, f x = f y ↔ sigma x = sigma y) (x : X) :
    (retEquivOfSurjective f hf hker).symm (f x) = retMk x :=
  (retEquivOfSurjective f hf hker).symm_apply_apply (retMk x)

end RetFunctoriality

section IteratedRetTower

universe u

/-- A bundled finite cycle set $(X, \sigma)$ in universe `u`, supporting iterated application of
the retraction operator $P \mapsto \mathrm{Ret}(P)$. -/
structure FiniteCycleSet : Type (u + 1) where
  /-- Underlying carrier type of the finite cycle set. -/
  carrier : Type u
  /-- Cycle set structure on `carrier`. -/
  instCycleSet : CycleSet carrier
  /-- Finiteness of `carrier`. -/
  instFinite : Finite carrier

/-- Package a finite cycle set $X$ as a `PaperLib.YangBaxter.CycleSet.FiniteCycleSet`. -/
@[expose] def FiniteCycleSet.of (X : Type u) [CycleSet X] [Finite X] : FiniteCycleSet.{u} :=
  ⟨X, inferInstance, inferInstance⟩

@[simp, grind =] lemma FiniteCycleSet.of_carrier (X : Type u) [CycleSet X] [Finite X] :
    (FiniteCycleSet.of X).carrier = X := rfl

/-- One-step retraction endomap $P \mapsto \mathrm{Ret}(P)$ on bundled finite cycle sets. -/
@[expose] def FiniteCycleSet.retStep (P : FiniteCycleSet.{u}) : FiniteCycleSet.{u} :=
  let _ : CycleSet P.carrier := P.instCycleSet
  let _ : Finite P.carrier := P.instFinite
  ⟨Ret P.carrier, inferInstance, inferInstance⟩

/-- Iterated retraction endomap $P \mapsto \mathrm{Ret}^r(P)$ on bundled finite cycle sets. -/
@[expose] def FiniteCycleSet.iteratedRet : ℕ → FiniteCycleSet.{u} → FiniteCycleSet.{u}
  | 0, P => P
  | r + 1, P => (FiniteCycleSet.iteratedRet r P).retStep

/-- The $r$-th iterated retraction $\mathrm{Ret}^r(X)$ of a finite cycle set $X$, defined
inductively by $\mathrm{Ret}^0(X) = X$ and
$\mathrm{Ret}^{r+1}(X) = \mathrm{Ret}(\mathrm{Ret}^r(X))$. -/
@[expose] def IteratedRet (r : ℕ) (X : Type u) [CycleSet X] [Finite X] : Type u :=
  (FiniteCycleSet.iteratedRet r (FiniteCycleSet.of X)).carrier

/-- Canonical cycle set structure on the $r$-th iterated retraction $\mathrm{Ret}^r(X)$ of a
finite cycle set $X$. -/
instance instCycleSetIteratedRet (r : ℕ) (X : Type u) [CycleSet X] [Finite X] :
    CycleSet (IteratedRet r X) :=
  (FiniteCycleSet.iteratedRet r (FiniteCycleSet.of X)).instCycleSet

/-- Finiteness of the $r$-th iterated retraction $\mathrm{Ret}^r(X)$ of a finite cycle set $X$. -/
instance instFiniteIteratedRet (r : ℕ) (X : Type u) [CycleSet X] [Finite X] :
    Finite (IteratedRet r X) :=
  (FiniteCycleSet.iteratedRet r (FiniteCycleSet.of X)).instFinite

/-- Canonical cycle set isomorphism $\mathrm{Ret}^0(X) \simeq X$. -/
@[expose] def iteratedRetZeroEquiv (X : Type u) [CycleSet X] [Finite X] :
    CycleSetEquiv (IteratedRet 0 X) X where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_sigma' _ _ := rfl

/-- Canonical step cycle set isomorphism
$\mathrm{Ret}^{r+1}(X) \simeq \mathrm{Ret}(\mathrm{Ret}^r(X))$. -/
@[expose] def iteratedRetStepEquiv (r : ℕ) (X : Type u) [CycleSet X] [Finite X] :
    CycleSetEquiv (IteratedRet (r + 1) X) (Ret (IteratedRet r X)) where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_sigma' _ _ := rfl

private lemma iteratedRetZeroEquiv_trans_symm {X Y : Type*} [CycleSet X] [Finite X]
    [CycleSet Y] [Finite Y] (e : CycleSetEquiv X Y) :
    (((iteratedRetZeroEquiv X).trans e).trans (iteratedRetZeroEquiv Y).symm).symm =
      ((iteratedRetZeroEquiv Y).trans e.symm).trans (iteratedRetZeroEquiv X).symm :=
  _root_.YangBaxter.CycleSetEquiv.ext fun _ ↦ rfl

private lemma iteratedRetZeroEquiv_trans_refl (X : Type u) [CycleSet X] [Finite X] :
    ((iteratedRetZeroEquiv X).trans (_root_.YangBaxter.CycleSetEquiv.refl X)).trans
      (iteratedRetZeroEquiv X).symm = _root_.YangBaxter.CycleSetEquiv.refl (IteratedRet 0 X) :=
  _root_.YangBaxter.CycleSetEquiv.ext fun _ ↦ rfl

private lemma iteratedRetStepEquiv_trans_refl (r : ℕ) (X : Type u) [CycleSet X] [Finite X] :
    ((iteratedRetStepEquiv r X).trans
      (_root_.YangBaxter.CycleSetEquiv.refl (Ret (IteratedRet r X)))).trans
        (iteratedRetStepEquiv r X).symm =
      _root_.YangBaxter.CycleSetEquiv.refl (IteratedRet (r + 1) X) :=
  _root_.YangBaxter.CycleSetEquiv.ext fun _ ↦ rfl

attribute [local irreducible] IteratedRet

private lemma cycleSetEquiv_trans_symm {A B C : Type*} [CycleSet A] [CycleSet B] [CycleSet C]
    (e₁ : CycleSetEquiv A B) (e₂ : CycleSetEquiv B C) :
    (e₁.trans e₂).symm = e₂.symm.trans e₁.symm :=
  _root_.YangBaxter.CycleSetEquiv.ext fun _ ↦ rfl

private lemma cycleSetEquiv_trans_assoc {A B C D : Type*} [CycleSet A] [CycleSet B]
    [CycleSet C] [CycleSet D] (e₁ : CycleSetEquiv A B) (e₂ : CycleSetEquiv B C)
    (e₃ : CycleSetEquiv C D) :
    (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) :=
  _root_.YangBaxter.CycleSetEquiv.ext fun _ ↦ rfl

/-- Non-degeneracy is preserved by all iterated retractions $\mathrm{Ret}^r(X)$ of a finite
non-degenerate cycle set $X$. -/
instance instIsNondegenerateIteratedRet (r : ℕ) (X : Type u) [CycleSet X] [Finite X]
    [IsNondegenerate X] : IsNondegenerate (IteratedRet r X) := by
  induction r with
  | zero => exact (iteratedRetZeroEquiv X).isNondegenerate_iff.mpr inferInstance
  | succ r ih =>
    have hret : IsNondegenerate (Ret (IteratedRet r X)) :=
      @instIsNondegenerateRet (IteratedRet r X) _ _ ih
    exact (iteratedRetStepEquiv r X).isNondegenerate_iff.mpr hret

/-- Canonical cycle set isomorphism $\mathrm{Ret}^1(X) \simeq \mathrm{Ret}(X)$. -/
@[expose] def iteratedRetOneEquiv (X : Type u) [CycleSet X] [Finite X] :
    CycleSetEquiv (IteratedRet 1 X) (Ret X) :=
  (iteratedRetStepEquiv 0 X).trans (retMapEquiv (iteratedRetZeroEquiv X))

/-- Definitional equality for `PaperLib.YangBaxter.CycleSet.iteratedRetOneEquiv`. -/
lemma iteratedRetOneEquiv_def (X : Type u) [CycleSet X] [Finite X] :
    iteratedRetOneEquiv X =
      (iteratedRetStepEquiv 0 X).trans (retMapEquiv (iteratedRetZeroEquiv X)) := rfl

/-- Tower shift isomorphism $\mathrm{Ret}^{r+1}(X) \simeq \mathrm{Ret}^r(\mathrm{Ret}(X))$ for
every $r \in \mathbb{N}$ and finite cycle set $X$. -/
@[expose] def iteratedRetSuccEquiv :
    ∀ (r : ℕ) (X : Type u) [CycleSet X] [Finite X],
      CycleSetEquiv (IteratedRet (r + 1) X) (IteratedRet r (Ret X))
  | 0, X, _, _ => (iteratedRetOneEquiv X).trans (iteratedRetZeroEquiv (Ret X)).symm
  | r + 1, X, _, _ =>
    ((iteratedRetStepEquiv (r + 1) X).trans (retMapEquiv (iteratedRetSuccEquiv r X))).trans
      (iteratedRetStepEquiv r (Ret X)).symm

@[simp, grind =] lemma iteratedRetSuccEquiv_zero (X : Type u) [CycleSet X] [Finite X] :
    iteratedRetSuccEquiv 0 X =
      (iteratedRetOneEquiv X).trans (iteratedRetZeroEquiv (Ret X)).symm := rfl

@[simp, grind =] lemma iteratedRetSuccEquiv_succ (r : ℕ) (X : Type u) [CycleSet X] [Finite X] :
    iteratedRetSuccEquiv (r + 1) X =
      ((iteratedRetStepEquiv (r + 1) X).trans (retMapEquiv (iteratedRetSuccEquiv r X))).trans
        (iteratedRetStepEquiv r (Ret X)).symm := rfl

/-- Functorial cycle set isomorphism $\mathrm{Ret}^r(X) \simeq \mathrm{Ret}^r(Y)$ induced by a
cycle set isomorphism $e : X \simeq Y$ of finite cycle sets. -/
@[expose] def iteratedRetMapEquiv :
    ∀ (r : ℕ) {X Y : Type*} [CycleSet X] [Finite X] [CycleSet Y] [Finite Y],
      CycleSetEquiv X Y → CycleSetEquiv (IteratedRet r X) (IteratedRet r Y)
  | 0, X, Y, _, _, _, _, e =>
    ((iteratedRetZeroEquiv X).trans e).trans (iteratedRetZeroEquiv Y).symm
  | r + 1, X, Y, _, _, _, _, e =>
    ((iteratedRetStepEquiv r X).trans (retMapEquiv (iteratedRetMapEquiv r e))).trans
      (iteratedRetStepEquiv r Y).symm

@[simp, grind =] lemma iteratedRetMapEquiv_zero {X Y : Type*} [CycleSet X] [Finite X]
    [CycleSet Y] [Finite Y] (e : CycleSetEquiv X Y) :
    iteratedRetMapEquiv 0 e =
      ((iteratedRetZeroEquiv X).trans e).trans (iteratedRetZeroEquiv Y).symm := rfl

@[simp, grind =] lemma iteratedRetMapEquiv_succ (r : ℕ) {X Y : Type*} [CycleSet X] [Finite X]
    [CycleSet Y] [Finite Y] (e : CycleSetEquiv X Y) :
    iteratedRetMapEquiv (r + 1) e =
      ((iteratedRetStepEquiv r X).trans (retMapEquiv (iteratedRetMapEquiv r e))).trans
        (iteratedRetStepEquiv r Y).symm := rfl

@[simp, grind =] lemma iteratedRetMapEquiv_refl (r : ℕ) (X : Type u) [CycleSet X] [Finite X] :
    iteratedRetMapEquiv r (_root_.YangBaxter.CycleSetEquiv.refl X) =
      _root_.YangBaxter.CycleSetEquiv.refl (IteratedRet r X) := by
  induction r with
  | zero => exact iteratedRetZeroEquiv_trans_refl X
  | succ r ih =>
    rw [iteratedRetMapEquiv_succ, ih, retMapEquiv_refl]
    exact iteratedRetStepEquiv_trans_refl r X

@[simp, grind =] lemma iteratedRetMapEquiv_symm (r : ℕ) {X Y : Type*} [CycleSet X] [Finite X]
    [CycleSet Y] [Finite Y] (e : CycleSetEquiv X Y) :
    (iteratedRetMapEquiv r e).symm = iteratedRetMapEquiv r e.symm := by
  induction r with
  | zero => exact iteratedRetZeroEquiv_trans_symm e
  | succ r ih =>
    rw [iteratedRetMapEquiv_succ, iteratedRetMapEquiv_succ, cycleSetEquiv_trans_symm,
      cycleSetEquiv_trans_symm, _root_.YangBaxter.CycleSetEquiv.symm_symm, retMapEquiv_symm, ih,
      cycleSetEquiv_trans_assoc]

/-- Nonemptiness is preserved across all iterated retractions $\mathrm{Ret}^r(X)$. -/
instance instNonemptyIteratedRet (r : ℕ) (X : Type u) [CycleSet X] [Finite X] [Nonempty X] :
    Nonempty (IteratedRet r X) := by
  induction r with
  | zero => exact (iteratedRetZeroEquiv X).toEquiv.nonempty_congr.mpr ‹Nonempty X›
  | succ r ih =>
    have hne : Nonempty (Ret (IteratedRet r X)) := @instNonemptyRet _ _ ih
    exact (iteratedRetStepEquiv r X).toEquiv.nonempty_congr.mpr hne

/-- For any finite cycle set $X$ and $r \in \mathbb{N}$, $\mathrm{Ret}^r(X)$ is nonempty if and
only if $X$ is nonempty. -/
@[grind =] theorem nonempty_iteratedRet_iff (r : ℕ) (X : Type u) [CycleSet X] [Finite X] :
    Nonempty (IteratedRet r X) ↔ Nonempty X := by
  induction r with
  | zero => exact (iteratedRetZeroEquiv X).toEquiv.nonempty_congr
  | succ r ih =>
    exact (iteratedRetStepEquiv r X).toEquiv.nonempty_congr.trans (nonempty_ret_iff.trans ih)

/-- Isomorphic finite cycle sets have equal iterated retraction cardinalities at every depth
$r \in \mathbb{N}$: $|\mathrm{Ret}^r(X)| = |\mathrm{Ret}^r(Y)|$. -/
theorem natCard_iteratedRet_congr (r : ℕ) {X Y : Type*} [CycleSet X] [Finite X]
    [CycleSet Y] [Finite Y] (e : CycleSetEquiv X Y) :
    Nat.card (IteratedRet r X) = Nat.card (IteratedRet r Y) :=
  Nat.card_congr (iteratedRetMapEquiv r e).toEquiv

/-- For any finite cycle set $X$, $|\mathrm{Ret}(X)| \le |X|$. -/
theorem natCard_ret_le (X : Type*) [CycleSet X] [Finite X] :
    Nat.card (Ret X) ≤ Nat.card X := by
  cases nonempty_fintype X
  cases nonempty_fintype (Ret X)
  simpa only [Nat.card_eq_fintype_card] using
    Fintype.card_le_of_surjective retMk Quotient.mk_surjective

/-- For any finite cycle set $X$, the sequence $r \mapsto |\mathrm{Ret}^r(X)|$ is antitone. -/
theorem natCard_iteratedRet_antitone (X : Type*) [CycleSet X] [Finite X] :
    Antitone (fun r ↦ Nat.card (IteratedRet r X)) :=
  antitone_nat_of_succ_le fun r ↦ by
    rw [Nat.card_congr (iteratedRetStepEquiv r X).toEquiv]
    exact natCard_ret_le (IteratedRet r X)

/-- For a finite cycle set $X$, $|\mathrm{Ret}(X)| = |X|$ if and only if $X$ is irretractable. -/
theorem natCard_ret_eq_iff_isIrretractable {X : Type*} [CycleSet X] [Finite X] :
    Nat.card (Ret X) = Nat.card X ↔ IsIrretractable X := by
  refine ⟨fun hcard ↦ ?_, fun h ↦ (Nat.card_congr h.retEquiv.toEquiv).symm⟩
  cases nonempty_fintype X
  cases nonempty_fintype (Ret X)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcard
  have hbij : Function.Bijective (retHom X) :=
    (Fintype.bijective_iff_surjective_and_card (retHom X)).mpr
      ⟨isEpimorphism_retHom, hcard.symm⟩
  exact bijective_retHom_iff.mp hbij

/-- For any finite cycle set $X$ and $r \in \mathbb{N}$,
$|\mathrm{Ret}^{r+1}(X)| = |\mathrm{Ret}^r(X)|$ if and only if $\mathrm{Ret}^r(X)$ is
irretractable. -/
theorem natCard_iteratedRet_succ_eq_iff_isIrretractable {X : Type*} [CycleSet X] [Finite X]
    (r : ℕ) :
    Nat.card (IteratedRet (r + 1) X) = Nat.card (IteratedRet r X) ↔
      IsIrretractable (IteratedRet r X) := by
  rw [Nat.card_congr (iteratedRetStepEquiv r X).toEquiv]
  exact natCard_ret_eq_iff_isIrretractable

/-- If $\mathrm{Ret}^r(X)$ is a subsingleton, then $\mathrm{Ret}^s(X)$ is a subsingleton for all
$s \ge r$. -/
theorem subsingleton_iteratedRet_mono {X : Type*} [CycleSet X] [Finite X] {r s : ℕ}
    (hrs : r ≤ s) [Subsingleton (IteratedRet r X)] : Subsingleton (IteratedRet s X) := by
  induction hrs with
  | refl => infer_instance
  | @step m _ ih =>
    have hret : Subsingleton (Ret (IteratedRet m X)) :=
      subsingleton_ret_iff.mpr fun x y ↦ congr_arg sigma (ih.elim x y)
    exact (iteratedRetStepEquiv m X).toEquiv.subsingleton_congr.mpr hret

/-- An irretractable finite cycle set $X$ is canonically isomorphic as a cycle set to every
iterated retraction $\mathrm{Ret}^r(X)$. -/
@[expose] noncomputable def IsIrretractable.iteratedRetEquiv {X : Type*} [CycleSet X] [Finite X]
    (h : IsIrretractable X) : (r : ℕ) → CycleSetEquiv X (IteratedRet r X)
  | 0 => (iteratedRetZeroEquiv X).symm
  | r + 1 =>
    let e := h.iteratedRetEquiv r
    let hr : IsIrretractable (IteratedRet r X) := (CycleSetEquiv.isIrretractable_iff e).mp h
    (e.trans hr.retEquiv).trans (iteratedRetStepEquiv r X).symm

/-- Every iterated retraction of an irretractable finite cycle set is irretractable. -/
theorem IsIrretractable.iteratedRet {X : Type*} [CycleSet X] [Finite X]
    (h : IsIrretractable X) (r : ℕ) : IsIrretractable (IteratedRet r X) :=
  (CycleSetEquiv.isIrretractable_iff (h.iteratedRetEquiv r)).mp h

end IteratedRetTower

/-! ### Section 3: Multipermutation Cycle Sets and Exact Multipermutation Level -/

section MultipermutationLevel

variable {X Y : Type*} [CycleSet X] [Finite X] [CycleSet Y] [Finite Y]

variable (X) in
/-- A finite cycle set $X$ is a multipermutation cycle set of exact level $r$ if $X$ is
retractable and $r$ is the least positive integer with $|\mathrm{Ret}^r(X)| = 1$. -/
@[expose] def IsMultipermutationOfLevel (r : ℕ) : Prop :=
  IsRetractable X ∧ IsLeast {n : ℕ | 0 < n ∧ Nat.card (IteratedRet n X) = 1} r

variable (X) in
/-- Definitional equality for `PaperLib.YangBaxter.CycleSet.IsMultipermutationOfLevel`. -/
lemma isMultipermutationOfLevel_def (r : ℕ) :
    IsMultipermutationOfLevel X r =
      (IsRetractable X ∧ IsLeast {n : ℕ | 0 < n ∧ Nat.card (IteratedRet n X) = 1} r) := rfl

private lemma natCard_eq_one_of_nonempty_subsingleton {α : Type*} [Nonempty α] [Subsingleton α] :
    Nat.card α = 1 := by
  obtain ⟨a⟩ := ‹Nonempty α›
  exact Nat.card_eq_one_iff_exists.mpr ⟨a, fun b ↦ Subsingleton.elim b a⟩

/-- Exact tower characterization of `PaperLib.YangBaxter.CycleSet.IsMultipermutationOfLevel`: $X$
has multipermutation level $r$ if and only if $r > 0$, $X$ is nonempty, $\mathrm{Ret}^r(X)$ is a
subsingleton, and $\mathrm{Ret}^k(X)$ is nontrivial for every $0 \le k < r$. -/
theorem isMultipermutationOfLevel_iff {r : ℕ} :
    IsMultipermutationOfLevel X r ↔
      0 < r ∧ Nonempty X ∧ Subsingleton (IteratedRet r X) ∧
        ∀ k < r, Nontrivial (IteratedRet k X) := by
  refine ⟨fun ⟨hret, ⟨hr0, hcard⟩, hmin⟩ ↦ ?_, fun ⟨hr0, hne, hsub, hnt⟩ ↦ ?_⟩
  · have hnt0 : Nontrivial X := hret.nontrivial
    have hne : Nonempty X := hnt0.to_nonempty
    obtain ⟨q, hq⟩ := Nat.card_eq_one_iff_exists.mp hcard
    have hsub : Subsingleton (IteratedRet r X) := ⟨fun a b ↦ (hq a).trans (hq b).symm⟩
    refine ⟨hr0, hne, hsub, fun k hk ↦ ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact (iteratedRetZeroEquiv X).toEquiv.nontrivial_congr.mpr hnt0
    · by_contra hnotnt
      rw [not_nontrivial_iff_subsingleton] at hnotnt
      have hnek : Nonempty (IteratedRet k X) := inferInstance
      have hcardk : Nat.card (IteratedRet k X) = 1 :=
        @natCard_eq_one_of_nonempty_subsingleton _ hnek hnotnt
      exact Nat.not_le_of_gt hk (hmin ⟨hk0, hcardk⟩)
  · have hnt0 : Nontrivial X :=
      (iteratedRetZeroEquiv X).toEquiv.nontrivial_congr.mp (hnt 0 hr0)
    have hret : IsRetractable X := fun hirr ↦ by
      have hntr : Nontrivial (IteratedRet r X) :=
        (hirr.iteratedRetEquiv r).toEquiv.nontrivial_congr.mp hnt0
      exact not_subsingleton_iff_nontrivial.mpr hntr hsub
    have hner : Nonempty (IteratedRet r X) := inferInstance
    have hcard : Nat.card (IteratedRet r X) = 1 :=
      @natCard_eq_one_of_nonempty_subsingleton _ hner hsub
    refine ⟨hret, ⟨hr0, hcard⟩, fun n ⟨_, hcardn⟩ ↦ ?_⟩
    by_contra! hnr
    have hntn : Nontrivial (IteratedRet n X) := hnt n hnr
    have hgt : 1 < Nat.card (IteratedRet n X) := Finite.one_lt_card
    omega

/-- Cardinality characterization of exact multipermutation level: for $r \ge 1$, a finite cycle set
$X$ has multipermutation level $r$ if and only if $|X| \ge 2$, $|\mathrm{Ret}^r(X)| = 1$, and
$|\mathrm{Ret}^k(X)| > 1$ for every $1 \le k < r$. -/
theorem isMultipermutationOfLevel_iff_natCard {r : ℕ} (hr : 1 ≤ r) :
    IsMultipermutationOfLevel X r ↔
      2 ≤ Nat.card X ∧ Nat.card (IteratedRet r X) = 1 ∧
        ∀ k : ℕ, 1 ≤ k → k < r → 1 < Nat.card (IteratedRet k X) := by
  rw [isMultipermutationOfLevel_iff]
  refine ⟨fun ⟨_, _, hsub, hnt⟩ ↦ ?_, fun ⟨hcardX, hcardr, hgt⟩ ↦ ?_⟩
  · have hntX : Nontrivial X :=
      (iteratedRetZeroEquiv X).toEquiv.nontrivial_congr.mp (hnt 0 hr)
    have hcardX : 1 < Nat.card X := Finite.one_lt_card_iff_nontrivial.mpr hntX
    have hner : Nonempty (IteratedRet r X) :=
      @instNonemptyIteratedRet r X _ _ hntX.to_nonempty
    exact ⟨hcardX, @natCard_eq_one_of_nonempty_subsingleton _ hner hsub,
      fun k _ hkr ↦ Finite.one_lt_card_iff_nontrivial.mpr (hnt k hkr)⟩
  · have hntX : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp hcardX
    obtain ⟨q, hq⟩ := Nat.card_eq_one_iff_exists.mp hcardr
    refine ⟨hr, hntX.to_nonempty, ⟨fun a b ↦ (hq a).trans (hq b).symm⟩, fun k hkr ↦ ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact (iteratedRetZeroEquiv X).toEquiv.nontrivial_congr.mpr hntX
    · exact Finite.one_lt_card_iff_nontrivial.mp (hgt k hk0 hkr)

/-- Uniqueness of the exact multipermutation level of a finite cycle set. -/
theorem IsMultipermutationOfLevel.unique {r₁ r₂ : ℕ}
    (h₁ : IsMultipermutationOfLevel X r₁) (h₂ : IsMultipermutationOfLevel X r₂) :
    r₁ = r₂ :=
  h₁.2.unique h₂.2

/-- If $X$ has multipermutation level $r$, then $0 < r$. -/
theorem IsMultipermutationOfLevel.pos {r : ℕ} (h : IsMultipermutationOfLevel X r) : 0 < r :=
  h.2.1.1

/-- If $X$ has multipermutation level $r$, then $X$ is nontrivial. -/
theorem IsMultipermutationOfLevel.nontrivial {r : ℕ} (h : IsMultipermutationOfLevel X r) :
    Nontrivial X :=
  h.1.nontrivial

/-- A finite cycle set $X$ has multipermutation level $1$ if and only if $X$ is nontrivial and all
left multiplications $\sigma_x$ coincide. -/
theorem isMultipermutationOfLevel_one_iff :
    IsMultipermutationOfLevel X 1 ↔ Nontrivial X ∧ ∀ x y : X, sigma x = sigma y := by
  rw [isMultipermutationOfLevel_iff]
  refine ⟨fun ⟨_, _, hsub1, hnt⟩ ↦ ?_, fun ⟨hntX, hall⟩ ↦ ?_⟩
  · have hntX : Nontrivial X :=
      (iteratedRetZeroEquiv X).toEquiv.nontrivial_congr.mp (hnt 0 Nat.zero_lt_one)
    have hsubRet : Subsingleton (Ret X) :=
      (iteratedRetOneEquiv X).toEquiv.subsingleton_congr.mp hsub1
    exact ⟨hntX, subsingleton_ret_iff.mp hsubRet⟩
  · have hsubRet : Subsingleton (Ret X) := subsingleton_ret_iff.mpr hall
    refine ⟨Nat.zero_lt_one, hntX.to_nonempty,
      (iteratedRetOneEquiv X).toEquiv.subsingleton_congr.mpr hsubRet, fun k hk ↦ ?_⟩
    obtain rfl : k = 0 := by omega
    exact (iteratedRetZeroEquiv X).toEquiv.nontrivial_congr.mpr hntX

/-- A finite cycle set $X$ has exact multipermutation level $1$ if and only if $X$ is nontrivial
and $X$ is a permutation cycle set. -/
theorem isMultipermutationOfLevel_one_iff_isPermutation :
    IsMultipermutationOfLevel X 1 ↔ Nontrivial X ∧ IsPermutation X := by
  rw [isMultipermutationOfLevel_one_iff, isPermutation_iff_forall_sigma_eq]

/-- Step characterization of multipermutation level: for $r \ge 1$, a finite cycle set $X$ has
multi-permutation level $r + 1$ if and only if $\mathrm{Ret}(X)$ has multipermutation level
$r$. -/
theorem isMultipermutationOfLevel_succ_iff {r : ℕ} (hr : 1 ≤ r) :
    IsMultipermutationOfLevel X (r + 1) ↔ IsMultipermutationOfLevel (Ret X) r := by
  rw [isMultipermutationOfLevel_iff, isMultipermutationOfLevel_iff]
  refine ⟨fun ⟨_, hne, hsub, hnt⟩ ↦ ?_, fun ⟨hr0, hneRet, hsubRet, hntRet⟩ ↦ ?_⟩
  · refine ⟨by omega, nonempty_ret_iff.mpr hne,
      (iteratedRetSuccEquiv r X).toEquiv.subsingleton_congr.mp hsub, fun j hj ↦ ?_⟩
    exact (iteratedRetSuccEquiv j X).toEquiv.nontrivial_congr.mp (hnt (j + 1) (by omega))
  · have hne : Nonempty X := nonempty_ret_iff.mp hneRet
    have hntRet0 : Nontrivial (Ret X) :=
      (iteratedRetZeroEquiv (Ret X)).toEquiv.nontrivial_congr.mp (hntRet 0 hr0)
    have hntX : Nontrivial X := by
      rw [← not_subsingleton_iff_nontrivial] at hntRet0 ⊢
      exact fun hsubX ↦ hntRet0
        (subsingleton_ret_iff.mpr fun x y ↦ congr_arg sigma (hsubX.elim x y))
    refine ⟨Nat.succ_pos r, hne,
      (iteratedRetSuccEquiv r X).toEquiv.subsingleton_congr.mpr hsubRet, fun k hk ↦ ?_⟩
    rcases k with _ | j
    · exact (iteratedRetZeroEquiv X).toEquiv.nontrivial_congr.mpr hntX
    · exact (iteratedRetSuccEquiv j X).toEquiv.nontrivial_congr.mpr (hntRet j (by omega))

/-- Isomorphism invariance of exact multipermutation level. -/
theorem isMultipermutationOfLevel_congr (e : CycleSetEquiv X Y) (r : ℕ) :
    IsMultipermutationOfLevel X r ↔ IsMultipermutationOfLevel Y r := by
  have hset : {n : ℕ | 0 < n ∧ Nat.card (IteratedRet n X) = 1} =
      {n : ℕ | 0 < n ∧ Nat.card (IteratedRet n Y) = 1} := by
    ext n
    simp only [Set.mem_ofPred_eq, Nat.card_congr (iteratedRetMapEquiv n e).toEquiv]
  rw [isMultipermutationOfLevel_def, isMultipermutationOfLevel_def,
    CycleSetEquiv.isRetractable_iff e, hset]

variable (X) in
/-- A finite cycle set $X$ is a multipermutation cycle set if some iterated retraction
$\mathrm{Ret}^n(X)$ is a subsingleton ($|\mathrm{Ret}^n(X)| \le 1$). -/
@[expose] def IsMultipermutation : Prop :=
  ∃ n : ℕ, Subsingleton (IteratedRet n X)

variable (X) in
/-- Definitional equality for `PaperLib.YangBaxter.CycleSet.IsMultipermutation`. -/
lemma isMultipermutation_def :
    IsMultipermutation X = ∃ n : ℕ, Subsingleton (IteratedRet n X) := rfl

@[grind =] lemma isMultipermutation_iff :
    IsMultipermutation X ↔ ∃ n : ℕ, Subsingleton (IteratedRet n X) := Iff.rfl

/-- Every subsingleton finite cycle set is a multipermutation cycle set (trivial at $n = 0$). -/
theorem IsMultipermutation.of_subsingleton [Subsingleton X] : IsMultipermutation X :=
  ⟨0, (iteratedRetZeroEquiv X).toEquiv.subsingleton_congr.mpr inferInstance⟩

/-- Every finite cycle set of exact multipermutation level $r$ is a multipermutation cycle set. -/
theorem IsMultipermutationOfLevel.isMultipermutation {r : ℕ}
    (h : IsMultipermutationOfLevel X r) : IsMultipermutation X :=
  ⟨r, (isMultipermutationOfLevel_iff.mp h).2.2.1⟩

/-- Isomorphism invariance of `PaperLib.YangBaxter.CycleSet.IsMultipermutation`. -/
theorem isMultipermutation_congr (e : CycleSetEquiv X Y) :
    IsMultipermutation X ↔ IsMultipermutation Y :=
  exists_congr fun n ↦ (iteratedRetMapEquiv n e).toEquiv.subsingleton_congr

/-- A finite cycle set $X$ is a multipermutation cycle set if and only if its retraction
$\mathrm{Ret}(X)$ is a multipermutation cycle set. -/
theorem isMultipermutation_ret_iff : IsMultipermutation (Ret X) ↔ IsMultipermutation X := by
  refine ⟨fun ⟨n, hsub⟩ ↦ ⟨n + 1, (iteratedRetSuccEquiv n X).toEquiv.subsingleton_congr.mpr hsub⟩,
    fun ⟨n, hsub⟩ ↦ ⟨n, ?_⟩⟩
  have hsub1 : Subsingleton (IteratedRet (n + 1) X) :=
    @subsingleton_iteratedRet_mono X _ _ n (n + 1) (Nat.le_succ n) hsub
  exact (iteratedRetSuccEquiv n X).toEquiv.subsingleton_congr.mp hsub1

/-- No nontrivial irretractable finite cycle set is a multipermutation cycle set. -/
theorem IsIrretractable.not_isMultipermutation [Nontrivial X] (h : IsIrretractable X) :
    ¬ IsMultipermutation X := by
  rintro ⟨n, hsub⟩
  have hsubX : Subsingleton X := (h.iteratedRetEquiv n).toEquiv.subsingleton_congr.mpr hsub
  exact not_subsingleton X hsubX

variable (X) in
/-- The multipermutation level $\mathrm{mpl}(X) \in \mathbb{N}$ of a finite cycle set $X$, defined
as $\inf \{n \in \mathbb{N} \mid 0 < n \wedge |\mathrm{Ret}^n(X)| = 1\}$ (taking value $0$ when the
set is empty). -/
@[expose] noncomputable def multipermLevel : ℕ :=
  sInf {n : ℕ | 0 < n ∧ Nat.card (IteratedRet n X) = 1}

variable (X) in
/-- Definitional equality for `PaperLib.YangBaxter.CycleSet.multipermLevel`. -/
lemma multipermLevel_def :
    multipermLevel X = sInf {n : ℕ | 0 < n ∧ Nat.card (IteratedRet n X) = 1} := rfl

/-- If $X$ has exact multipermutation level $r$, then `multipermLevel X = r`. -/
theorem IsMultipermutationOfLevel.multipermLevel_eq {r : ℕ}
    (h : IsMultipermutationOfLevel X r) : multipermLevel X = r :=
  le_antisymm (Nat.sInf_le h.2.1) (le_csInf ⟨r, h.2.1⟩ h.2.2)

/-- Isomorphism invariance of `PaperLib.YangBaxter.CycleSet.multipermLevel`. -/
theorem multipermLevel_congr (e : CycleSetEquiv X Y) :
    multipermLevel X = multipermLevel Y := by
  simp only [multipermLevel_def, Nat.card_congr (iteratedRetMapEquiv _ e).toEquiv]

/-- Every nontrivial multipermutation finite cycle set has exact multipermutation level
`multipermLevel X`. -/
theorem IsMultipermutation.isMultipermutationOfLevel_multipermLevel [Nontrivial X]
    (h : IsMultipermutation X) : IsMultipermutationOfLevel X (multipermLevel X) := by
  obtain ⟨n, hsub⟩ := h
  have hret : IsRetractable X := fun hirr ↦ hirr.not_isMultipermutation ⟨n, hsub⟩
  have hsub1 : Subsingleton (IteratedRet (n + 1) X) :=
    @subsingleton_iteratedRet_mono X _ _ n (n + 1) (Nat.le_succ n) hsub
  have hne1 : Nonempty (IteratedRet (n + 1) X) :=
    @instNonemptyIteratedRet (n + 1) X _ _ ‹Nontrivial X›.to_nonempty
  have hmem : n + 1 ∈ {m : ℕ | 0 < m ∧ Nat.card (IteratedRet m X) = 1} :=
    ⟨Nat.succ_pos n, @natCard_eq_one_of_nonempty_subsingleton _ hne1 hsub1⟩
  exact ⟨hret, Nat.sInf_mem ⟨n + 1, hmem⟩, fun m hm ↦ Nat.sInf_le hm⟩

/-- A nontrivial finite cycle set is a multipermutation cycle set if and only if it has an exact
multipermutation level $r \ge 1$. -/
theorem isMultipermutation_iff_exists_level [Nontrivial X] :
    IsMultipermutation X ↔ ∃ r : ℕ, IsMultipermutationOfLevel X r :=
  ⟨fun h ↦ ⟨multipermLevel X, h.isMultipermutationOfLevel_multipermLevel⟩,
    fun ⟨_, hr⟩ ↦ hr.isMultipermutation⟩

/-- An arbitrary finite cycle set is a multipermutation cycle set if and only if it is a
subsingleton or has an exact multipermutation level $r \ge 1$. -/
theorem isMultipermutation_iff_subsingleton_or_exists_level :
    IsMultipermutation X ↔ Subsingleton X ∨ ∃ r : ℕ, IsMultipermutationOfLevel X r := by
  by_cases hsub : Subsingleton X
  · exact ⟨fun _ ↦ Or.inl hsub, fun _ ↦ IsMultipermutation.of_subsingleton⟩
  · have hnt : Nontrivial X := not_subsingleton_iff_nontrivial.mp hsub
    rw [isMultipermutation_iff_exists_level]
    exact ⟨Or.inr, fun h ↦ h.elim (fun hs ↦ absurd hs hsub) id⟩

end MultipermutationLevel

/-! ### Section 4: Concrete Benchmarks and Separation Witnesses -/

section BenchmarksAndWitnesses

/-- The trivial cycle set on any finite nontrivial type $Y$ has exact multipermutation level $1$. -/
theorem isMultipermutationOfLevel_trivial {Y : Type*} [Finite Y] [Nontrivial Y] :
    @IsMultipermutationOfLevel Y (trivial Y) _ 1 := by
  let _ : CycleSet Y := trivial Y
  exact isMultipermutationOfLevel_one_iff.mpr
    ⟨‹Nontrivial Y›, fun x y ↦ Equiv.ext fun z ↦ by simp only [trivial_sigma_apply]⟩

/-- For every integer $n \ge 2$, the cyclic shift cycle set on $\mathbb{Z}/n\mathbb{Z}$ has exact
multipermutation level $1$. -/
theorem isMultipermutationOfLevel_zmod {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    @IsMultipermutationOfLevel (ZMod n) (zmod n) _ 1 := by
  let _ : CycleSet (ZMod n) := zmod n
  have hnt : Nontrivial (ZMod n) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [Nat.card_eq_fintype_card, ZMod.card]; omega)
  exact isMultipermutationOfLevel_one_iff.mpr
    ⟨hnt, fun x y ↦ Equiv.ext fun z ↦ by simp only [zmod_sigma_apply]⟩

/-- Rump's $4$-element cycle set `YangBaxter.CycleSet.rumpFour` on $\{0, 1, 2, 3\}$ has exact
multipermutation level $2$. -/
theorem isMultipermutationOfLevel_rumpFour :
    @IsMultipermutationOfLevel (Fin 4) rumpFour _ 2 := by
  let _ : CycleSet (Fin 4) := rumpFour
  let _ : CycleSet (ZMod 2) := zmod 2
  rw [isMultipermutationOfLevel_succ_iff le_rfl,
    isMultipermutationOfLevel_congr retRumpFourEquivZModTwo 1]
  exact isMultipermutationOfLevel_zmod le_rfl

/-- Rump's four-element transpose cycle set `PaperLib.YangBaxter.CycleSet.rumpTransposeFour` is
irretractable. -/
theorem isIrretractable_rumpTransposeFour :
    @IsIrretractable (Fin 4) rumpTransposeFour :=
  @IsTranspose.injective_sigma (Fin 4) rumpTransposeFour isTranspose_rumpTransposeFour

/-- Every iterated retraction $\mathrm{Ret}^r(X)$ of
`PaperLib.YangBaxter.CycleSet.rumpTransposeFour` has cardinality $4$. -/
theorem natCard_iteratedRet_rumpTransposeFour (r : ℕ) :
    Nat.card (@IteratedRet r (Fin 4) rumpTransposeFour inferInstance) = 4 := by
  let _ : CycleSet (Fin 4) := rumpTransposeFour
  rw [← Nat.card_congr (isIrretractable_rumpTransposeFour.iteratedRetEquiv r).toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Rump's four-element transpose cycle set `PaperLib.YangBaxter.CycleSet.rumpTransposeFour` is not
a multipermutation cycle set. -/
theorem not_isMultipermutation_rumpTransposeFour :
    ¬ @IsMultipermutation (Fin 4) rumpTransposeFour inferInstance := by
  let _ : CycleSet (Fin 4) := rumpTransposeFour
  exact isIrretractable_rumpTransposeFour.not_isMultipermutation

/-- Rump's four-element transpose cycle set `PaperLib.YangBaxter.CycleSet.rumpTransposeFour` does
not have exact multipermutation level $r$ for any $r \in \mathbb{N}$. -/
theorem not_isMultipermutationOfLevel_rumpTransposeFour (r : ℕ) :
    ¬ @IsMultipermutationOfLevel (Fin 4) rumpTransposeFour inferInstance r := by
  let _ : CycleSet (Fin 4) := rumpTransposeFour
  exact fun h ↦ not_isMultipermutation_rumpTransposeFour h.isMultipermutation

/-- Explicit $4 \times 4$ Cayley multiplication matrix on `Fin 4` (built via `Matrix.of`) for the
dihedral $4$-element irretractable non-degenerate cycle set, with rows $(2\;3)$, $(0\;2\;1\;3)$,
$(0\;1)$, and $(0\;3\;1\;2)$. -/
@[expose] def irretractableFourTable : Matrix (Fin 4) (Fin 4) (Fin 4) :=
  Matrix.of ![![0, 1, 3, 2], ![2, 3, 1, 0], ![1, 0, 2, 3], ![3, 2, 0, 1]]

/-- Definitional equality for `PaperLib.YangBaxter.CycleSet.irretractableFourTable`. -/
lemma irretractableFourTable_def :
    irretractableFourTable =
      Matrix.of ![![0, 1, 3, 2], ![2, 3, 1, 0], ![1, 0, 2, 3], ![3, 2, 0, 1]] := rfl

/-- Left multiplication permutations $\sigma_x \in \mathrm{Sym}(\mathrm{Fin}\,4)$ of the
$4$-element irretractable cycle set, with explicit inverse row $\sigma_x^{-1} = \sigma_{-x}$. -/
@[expose] def irretractableFourSigma (x : Fin 4) : Equiv.Perm (Fin 4) where
  toFun := irretractableFourTable x
  invFun := irretractableFourTable (-x)
  left_inv := (by decide : ∀ a b : Fin 4,
    irretractableFourTable (-a) (irretractableFourTable a b) = b) x
  right_inv := (by decide : ∀ a b : Fin 4,
    irretractableFourTable a (irretractableFourTable (-a) b) = b) x

/-- Definitional equality for `PaperLib.YangBaxter.CycleSet.irretractableFourSigma`. -/
lemma irretractableFourSigma_def (x : Fin 4) :
    (irretractableFourSigma x : Fin 4 → Fin 4) = irretractableFourTable x := rfl

@[simp, grind =] lemma irretractableFourSigma_apply (x y : Fin 4) :
    irretractableFourSigma x y = irretractableFourTable x y := rfl

@[simp, grind =] lemma irretractableFourSigma_symm_apply (x y : Fin 4) :
    (irretractableFourSigma x).symm y = irretractableFourTable (-x) y := rfl

/-- Explicit $4$-element finite non-degenerate irretractable cycle set structure on `Fin 4`. -/
@[expose, instance_reducible] def irretractableFour : CycleSet (Fin 4) where
  sigma := irretractableFourSigma
  cycle_eq := by decide

@[simp, grind =] lemma irretractableFour_sigma_eq (x : Fin 4) :
    @sigma (Fin 4) irretractableFour x = irretractableFourSigma x := rfl

/-- `PaperLib.YangBaxter.CycleSet.irretractableFour` is non-degenerate. -/
theorem isNondegenerate_irretractableFour :
    @IsNondegenerate (Fin 4) irretractableFour := by
  let _ : CycleSet (Fin 4) := irretractableFour
  exact isNondegenerate_iff_injective.mpr (by decide)

/-- `PaperLib.YangBaxter.CycleSet.irretractableFour` is irretractable. -/
theorem isIrretractable_irretractableFour :
    @IsIrretractable (Fin 4) irretractableFour := by
  let _ : CycleSet (Fin 4) := irretractableFour
  refine fun x y hxy ↦ ?_
  have h0 : irretractableFourSigma x 0 = irretractableFourSigma y 0 :=
    Equiv.congr_fun hxy 0
  exact (by decide : Function.Injective fun a : Fin 4 ↦ irretractableFourSigma a 0) h0

/-- `PaperLib.YangBaxter.CycleSet.irretractableFour` is not a multipermutation cycle set. -/
theorem not_isMultipermutation_irretractableFour :
    ¬ @IsMultipermutation (Fin 4) irretractableFour _ := by
  let _ : CycleSet (Fin 4) := irretractableFour
  exact isIrretractable_irretractableFour.not_isMultipermutation

/-- Positive witness of a nontrivial finite non-degenerate cycle set of exact multipermutation
level $1$. -/
theorem exists_nontrivial_isMultipermutationOfLevel_one :
    ∃ (Y : Type) (inst : CycleSet Y) (hfin : Finite Y),
      Nontrivial Y ∧ @IsNondegenerate Y inst ∧ @IsMultipermutationOfLevel Y inst hfin 1 :=
  ⟨ZMod 2, zmod 2, inferInstance, inferInstance, isNondegenerate_zmod 2,
    isMultipermutationOfLevel_zmod le_rfl⟩

/-- Negative witness of a nontrivial finite non-degenerate cycle set not of multipermutation
level $1$. -/
theorem exists_nontrivial_not_isMultipermutationOfLevel_one :
    ∃ (Y : Type) (inst : CycleSet Y) (hfin : Finite Y),
      Nontrivial Y ∧ @IsNondegenerate Y inst ∧ ¬ @IsMultipermutationOfLevel Y inst hfin 1 :=
  ⟨Fin 4, rumpFour, inferInstance, inferInstance, isNondegenerate_rumpFour, fun h1 ↦
    absurd (@IsMultipermutationOfLevel.unique (Fin 4) rumpFour _ 1 2 h1
      isMultipermutationOfLevel_rumpFour) (by decide)⟩

/-- Positive witness of a nontrivial finite non-degenerate cycle set of exact multipermutation
level $2$. -/
theorem exists_nontrivial_isMultipermutationOfLevel_two :
    ∃ (Y : Type) (inst : CycleSet Y) (hfin : Finite Y),
      Nontrivial Y ∧ @IsNondegenerate Y inst ∧ @IsMultipermutationOfLevel Y inst hfin 2 :=
  ⟨Fin 4, rumpFour, inferInstance, inferInstance, isNondegenerate_rumpFour,
    isMultipermutationOfLevel_rumpFour⟩

/-- Negative witness of a nontrivial finite non-degenerate cycle set not of multipermutation
level $2$. -/
theorem exists_nontrivial_not_isMultipermutationOfLevel_two :
    ∃ (Y : Type) (inst : CycleSet Y) (hfin : Finite Y),
      Nontrivial Y ∧ @IsNondegenerate Y inst ∧ ¬ @IsMultipermutationOfLevel Y inst hfin 2 :=
  ⟨ZMod 2, zmod 2, inferInstance, inferInstance, isNondegenerate_zmod 2, fun h2 ↦
    absurd (@IsMultipermutationOfLevel.unique (ZMod 2) (zmod 2) _ 2 1 h2
      (isMultipermutationOfLevel_zmod le_rfl)) (by decide)⟩

/-- Positive witness of a nontrivial finite non-degenerate irretractable cycle set (constructed
via `Matrix.of` on `Fin 4`). -/
theorem exists_nontrivial_isIrretractable :
    ∃ (Y : Type) (inst : CycleSet Y),
      Finite Y ∧ Nontrivial Y ∧ @IsNondegenerate Y inst ∧ @IsIrretractable Y inst :=
  ⟨Fin 4, irretractableFour, inferInstance, inferInstance,
    isNondegenerate_irretractableFour, isIrretractable_irretractableFour⟩

/-- Negative witness of a nontrivial finite non-degenerate cycle set failing
`PaperLib.YangBaxter.CycleSet.IsIrretractable` (i.e., retractable). -/
theorem exists_nontrivial_not_isIrretractable :
    ∃ (Y : Type) (inst : CycleSet Y),
      Finite Y ∧ Nontrivial Y ∧ @IsNondegenerate Y inst ∧ ¬ @IsIrretractable Y inst :=
  ⟨ZMod 2, zmod 2, inferInstance, inferInstance, isNondegenerate_zmod 2,
    (isMultipermutationOfLevel_zmod (n := 2) le_rfl).1⟩

/-- Negative witness of a nontrivial finite non-degenerate cycle set failing
`PaperLib.YangBaxter.CycleSet.IsMultipermutation`. -/
theorem exists_nontrivial_not_isMultipermutation :
    ∃ (Y : Type) (inst : CycleSet Y) (hfin : Finite Y),
      Nontrivial Y ∧ @IsNondegenerate Y inst ∧ ¬ @IsMultipermutation Y inst hfin :=
  ⟨Fin 4, irretractableFour, inferInstance, inferInstance,
    isNondegenerate_irretractableFour, not_isMultipermutation_irretractableFour⟩

end BenchmarksAndWitnesses

end CycleSet

end YangBaxter

end PaperLib
