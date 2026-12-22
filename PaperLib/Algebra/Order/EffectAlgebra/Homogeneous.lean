module
public import PaperLib.Logic.NonClassical.MVAlgebra
public import PaperLib.Algebra.Order.EffectAlgebra.Basic
public import PaperLib.Order.Lattice.OrthomodularPoset.Basic
public import Mathlib.Topology.UnitInterval

import Mathlib.Tactic.TFAE

/-!
# Homogeneous Effect Algebras, Atomic Test Spaces, and Canonical Bridges
An effect algebra $E$ is *homogeneous* (Jen\v{c}a, 2003) if every element $u$ satisfying
$u \le u_1 \oplus u_2 \le u'$ splits as $u = v_1 \oplus v_2$ with $v_1 \le u_1$ and $v_2 \le u_2$.
Homogeneity weakens the Riesz decomposition property to intervals bounded above by $u'$, yet on
finite effect algebras it completely governs the combinatorics of atomic decompositions and sharp
elements.

This module develops:
- `PaperLib.EffectAlgebra.IsHomogeneous`: homogeneous effect algebras, partial-addition
  characterizations, and automatic homogeneity of sharp effect algebras
  (`PaperLib.EffectAlgebra.IsHomogeneous.of_isSharp`).
- `PaperLib.EffectAlgebra.atomicFinsupp`, `PaperLib.EffectAlgebra.atomicEval`,
  `PaperLib.EffectAlgebra.atomicSum`, `PaperLib.EffectAlgebra.IsAtomicTest`,
  `PaperLib.EffectAlgebra.IsAtomicEvent`: the atomic test space $\mathcal{T}_{\mathrm{at}}(E)$
  and atomic events on a finite effect algebra, together with the atomic representation theorem
  (`PaperLib.EffectAlgebra.exists_isAtomicEvent_atomicSum_eq`).
- `PaperLib.EffectAlgebra.isHomogeneous_tfae` and individual equivalences: Jen\v{c}a's five-way
  characterization of finite homogeneous effect algebras, plus the sharp-element criterion
  `PaperLib.EffectAlgebra.isSharp_atomicSum_iff` ($\bigoplus w \in E_S \iff
  \forall a \in \mathrm{supp}(w),\, w(a) = \mathrm{i}(a)$).
- Canonical effect algebra bridges: `PaperLib.BooleanAlgebra.toEffectAlgebra`,
  `PaperLib.OrthomodularPoset.toEffectAlgebra`, `PaperLib.ComplOrthomodularLattice.toEffectAlgebra`,
  `PaperLib.MVAlgebra.toEffectAlgebra` (with Riesz decomposition and homogeneity), and
  `PaperLib.unitInterval.toEffectAlgebra` (matching the MV-algebra structure on $[0, 1]$ and having
  sharp elements $\{0, 1\}$), together with concrete homogeneous and non-homogeneous finite
  witnesses.

## Main declarations

- `PaperLib.EffectAlgebra.IsHomogeneous`, `PaperLib.EffectAlgebra.isHomogeneous_iff`,
  `PaperLib.EffectAlgebra.isHomogeneous_iff_padd`, `PaperLib.EffectAlgebra.IsHomogeneous.of_isSharp`
- `PaperLib.EffectAlgebra.atomicFinsupp`, `PaperLib.EffectAlgebra.atomicEval`,
  `PaperLib.EffectAlgebra.atomicSum`, `PaperLib.EffectAlgebra.IsAtomicTest`,
  `PaperLib.EffectAlgebra.IsAtomicEvent`,
  `PaperLib.EffectAlgebra.exists_isAtomicEvent_atomicSum_eq`,
  `PaperLib.EffectAlgebra.isAtomicEvent_iff_support_atoms_and_isSome`
- `PaperLib.EffectAlgebra.isHomogeneous_tfae`,
  `PaperLib.EffectAlgebra.isHomogeneous_iff_le_of_atomicSum_le`,
  `PaperLib.EffectAlgebra.isHomogeneous_iff_mem_support_of_atom_le`,
  `PaperLib.EffectAlgebra.isHomogeneous_iff_atomicTest_eq_of_mem_support`,
  `PaperLib.EffectAlgebra.isHomogeneous_iff_atomicTest_eq_natIsotropicIndex`,
  `PaperLib.EffectAlgebra.isSharp_atomicSum_iff`, `PaperLib.EffectAlgebra.padd_assoc_of`,
  `PaperLib.EffectAlgebra.ofPartialOrder`, `PaperLib.EffectAlgebra.exists_finite_not_isHomogeneous`
- `PaperLib.BooleanAlgebra.toEffectAlgebra`,
  `PaperLib.BooleanAlgebra.isHomogeneous_toEffectAlgebra`,
  `PaperLib.OrthomodularPoset.toEffectAlgebra`,
  `PaperLib.OrthomodularPoset.isSharp_toEffectAlgebra`,
  `PaperLib.OrthomodularPoset.isHomogeneous_toEffectAlgebra`,
  `PaperLib.ComplOrthomodularLattice.toEffectAlgebra`, `PaperLib.MVAlgebra.toEffectAlgebra`,
  `PaperLib.MVAlgebra.riesz_decomposition_toEffectAlgebra`,
  `PaperLib.MVAlgebra.isHomogeneous_toEffectAlgebra`, `PaperLib.unitInterval.toEffectAlgebra`,
  `PaperLib.unitInterval.toEffectAlgebra_eq_mvAlgebra`,
  `PaperLib.unitInterval.isHomogeneous_toEffectAlgebra`,
  `PaperLib.unitInterval.isSharp_toEffectAlgebra_iff`
## References
* Grzegorz Binczak, Joanna Kaleta, Andrzej Zembrzuski, *Joins and meets in effect
  algebras*, arXiv:2107.14141 (2021) (CC BY 4.0). -/

public section

namespace PaperLib

namespace EffectAlgebra

/-! ### Homogeneous Effect Algebras -/

/-- An effect algebra `E` is *homogeneous* (`IsHomogeneous E`) if whenever `u₁ ⊥ u₂` and
`u ≤ u₁ ⊕ u₂ ≤ u'`, there exist orthogonal `v₁ ≤ u₁` and `v₂ ≤ u₂` with `v₁ ⊕ v₂ = u`. -/
class IsHomogeneous (E : Type*) [EffectAlgebra E] : Prop where
  /-- Homogeneous splitting for elements bounded by `u₁ ⊕ u₂ ≤ u'`. -/
  exists_oadd_eq :
    ∀ ⦃u u₁ u₂ : E⦄, Orthogonal u₁ u₂ → u ≤ oadd u₁ u₂ → oadd u₁ u₂ ≤ orthCompl u →
      ∃ v₁ v₂ : E, Orthogonal v₁ v₂ ∧ oadd v₁ v₂ = u ∧ v₁ ≤ u₁ ∧ v₂ ≤ u₂

section HomogeneousBasic

variable {E : Type*} [EffectAlgebra E]

/-- Characterization of `IsHomogeneous E` via `Orthogonal` and `oadd`. -/
theorem isHomogeneous_iff :
    IsHomogeneous E ↔
      ∀ ⦃u u₁ u₂ : E⦄, Orthogonal u₁ u₂ → u ≤ oadd u₁ u₂ → oadd u₁ u₂ ≤ orthCompl u →
        ∃ v₁ v₂ : E, Orthogonal v₁ v₂ ∧ oadd v₁ v₂ = u ∧ v₁ ≤ u₁ ∧ v₂ ≤ u₂ :=
  ⟨fun h ↦ h.exists_oadd_eq, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsHomogeneous E` directly in terms of `padd`. -/
theorem isHomogeneous_iff_padd :
    IsHomogeneous E ↔
      ∀ ⦃u u₁ u₂ s : E⦄, padd u₁ u₂ = some s → u ≤ s → s ≤ orthCompl u →
        ∃ v₁ v₂ : E, padd v₁ v₂ = some u ∧ v₁ ≤ u₁ ∧ v₂ ≤ u₂ := by
  rw [isHomogeneous_iff]; constructor
  · intro h u u₁ u₂ s hs hus hsu; have heq : oadd u₁ u₂ = s := oadd_eq_of_padd_eq_some hs
    obtain ⟨v₁, v₂, hv12, hsum, hv1, hv2⟩ :=
      h (orthogonal_of_padd_eq_some hs) (heq ▸ hus) (heq ▸ hsu)
    exact ⟨v₁, v₂, hsum ▸ padd_eq_some_oadd hv12, hv1, hv2⟩
  · intro h u u₁ u₂ h12 hus hsu
    obtain ⟨v₁, v₂, hv, hv1, hv2⟩ := h (padd_eq_some_oadd h12) hus hsu
    exact ⟨v₁, v₂, orthogonal_of_padd_eq_some hv, oadd_eq_of_padd_eq_some hv, hv1, hv2⟩

/-- Splitting lemma for a homogeneous effect algebra in `padd` form. -/
theorem IsHomogeneous.exists_padd_eq [h : IsHomogeneous E] {u u₁ u₂ s : E}
    (hs : padd u₁ u₂ = some s) (hus : u ≤ s) (hsu : s ≤ orthCompl u) :
    ∃ v₁ v₂ : E, padd v₁ v₂ = some u ∧ v₁ ≤ u₁ ∧ v₂ ≤ u₂ := isHomogeneous_iff_padd.mp h hs hus hsu

/-- Every effect algebra in which all elements are sharp is homogeneous. -/
theorem IsHomogeneous.of_isSharp (h : ∀ x : E, IsSharp x) : IsHomogeneous E := by
  refine ⟨fun u u₁ u₂ _ hus hsu ↦ ?_⟩
  have hu : u = 0 := isSharp_iff.mp (h u) u le_rfl (hus.trans hsu); subst hu
  exact ⟨0, 0, orthogonal_zero_left 0, oadd_zero_left 0, zero_le u₁, zero_le u₂⟩

/-- Every subsingleton effect algebra (`0 = 1`) is homogeneous. -/
instance instIsHomogeneousOfSubsingleton [Subsingleton E] : IsHomogeneous E :=
  IsHomogeneous.of_isSharp fun _ ↦ isSharp_iff.mpr fun z _ _ ↦ Subsingleton.elim z 0

end HomogeneousBasic

/-! ### Atomic Test Spaces and Atomic Events on Finite Effect Algebras -/

section AtomicTestSpace

variable {E : Type*} [EffectAlgebra E]

/-- Every effect atom `a` is nonzero. -/
theorem IsEffectAtom.ne_zero {a : E} (ha : IsEffectAtom a) : a ≠ 0 := (isEffectAtom_iff.mp ha).1

private noncomputable def atomicSingle (a : {x : E // x ≠ 0}) (n : ℕ) :
    {x : E // x ≠ 0} → ℕ := by
  classical
  exact fun x ↦ if x = a then n else 0

private lemma atomicSingle_apply_self (a : {x : E // x ≠ 0}) (n : ℕ) :
    atomicSingle a n a = n := by
  classical
  dsimp [atomicSingle]; split_ifs with h <;> [rfl; exact absurd rfl h]

private lemma atomicSingle_apply_of_ne {a x : {y : E // y ≠ 0}} (n : ℕ) (hxa : x ≠ a) :
    atomicSingle a n x = 0 := by
  classical
  dsimp [atomicSingle]; split_ifs with h <;> [exact absurd h hxa; rfl]

private lemma atomicSingle_le_iff {a : {x : E // x ≠ 0}} {n : ℕ} {f : {x : E // x ≠ 0} → ℕ} :
    atomicSingle a n ≤ f ↔ n ≤ f a := by
  refine ⟨fun h ↦ by simpa [atomicSingle_apply_self] using h a, fun h x ↦ ?_⟩
  by_cases hxa : x = a
  · subst hxa; simpa [atomicSingle_apply_self] using h
  · simp [atomicSingle_apply_of_ne n hxa]

private lemma single_one_add_sub_eq {f : {x : E // x ≠ 0} → ℕ}
    {b : {x : E // x ≠ 0}} (hb : f b ≠ 0) : atomicSingle b 1 + (f - atomicSingle b 1) = f := by
  ext x; by_cases hxb : x = b
  · subst hxb; simp only [Pi.add_apply, Pi.sub_apply, atomicSingle_apply_self]
    exact Nat.add_sub_of_le (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hb))
  · simp [Pi.add_apply, Pi.sub_apply, atomicSingle_apply_of_ne 1 hxb]

variable [Finite E]

/-- Embed a multiplicity function `f : {x : E // x ≠ 0} → ℕ` on nonzero elements as a finitely
supported multiplicity function `E →₀ ℕ` taking value `0` at `0`. -/
@[expose] noncomputable def atomicFinsupp (f : {x : E // x ≠ 0} → ℕ) : E →₀ ℕ := by
  classical
  have : Fintype E := Fintype.ofFinite E
  exact Finsupp.onFinset (Finset.univ : Finset E)
    (fun x ↦ if hx : x = 0 then 0 else f ⟨x, hx⟩) fun _ _ ↦ Finset.mem_univ _

/-- Definitional unfolding of `EffectAlgebra.atomicFinsupp`. -/
lemma atomicFinsupp_def (f : {x : E // x ≠ 0} → ℕ) :
    atomicFinsupp f = by
      classical
      have : Fintype E := Fintype.ofFinite E
      exact Finsupp.onFinset (Finset.univ : Finset E)
        (fun x ↦ if hx : x = 0 then 0 else f ⟨x, hx⟩) fun _ _ ↦ Finset.mem_univ _ := rfl

@[simp, grind =]
lemma atomicFinsupp_apply_ne_zero (f : {x : E // x ≠ 0} → ℕ) {x : E} (hx : x ≠ 0) :
    atomicFinsupp f x = f ⟨x, hx⟩ := by
  classical
  change (if hx' : x = 0 then 0 else f ⟨x, hx'⟩) = f ⟨x, hx⟩
  split_ifs with h <;> [exact absurd h hx; rfl]

@[simp, grind =]
lemma atomicFinsupp_apply_zero (f : {x : E // x ≠ 0} → ℕ) : atomicFinsupp f 0 = 0 := by
  classical
  change (if hx : (0 : E) = 0 then 0 else f ⟨0, hx⟩) = 0
  split_ifs with h <;> [rfl; exact absurd rfl h]

@[simp, grind =]
lemma atomicFinsupp_zero :
    atomicFinsupp (0 : {x : E // x ≠ 0} → ℕ) = 0 := by ext x; by_cases hx : x = 0 <;> simp [hx]

@[simp, grind =]
lemma atomicFinsupp_add (f g : {x : E // x ≠ 0} → ℕ) :
    atomicFinsupp (f + g) = atomicFinsupp f + atomicFinsupp g := by
  ext x; by_cases hx : x = 0 <;> simp [hx]

private lemma atomicFinsupp_single (a : {x : E // x ≠ 0}) (n : ℕ) :
    atomicFinsupp (atomicSingle a n) = Finsupp.single a.val n := by
  classical
  ext x; by_cases hx : x = 0
  · subst hx; rw [atomicFinsupp_apply_zero, Finsupp.single_apply, ite_eq_right a.property.symm]
  · rw [atomicFinsupp_apply_ne_zero _ hx, Finsupp.single_apply]
    by_cases hxa : x = a.val
    · have hsub : (⟨x, hx⟩ : {y : E // y ≠ 0}) = a := Subtype.ext hxa
      subst hsub; rw [atomicSingle_apply_self, ite_eq_left rfl]
    · have hsub : (⟨x, hx⟩ : {y : E // y ≠ 0}) ≠ a := fun h ↦ hxa (congrArg Subtype.val h)
      rw [atomicSingle_apply_of_ne n hsub, ite_eq_right hxa]

/-- Partial orthogonal sum `atomicEval f : Option E` of a multiplicity function
`f : {x : E // x ≠ 0} → ℕ`, computed via `finsuppOrthSum`. -/
@[expose] noncomputable def atomicEval (f : {x : E // x ≠ 0} → ℕ) : Option E :=
  finsuppOrthSum (atomicFinsupp f)

/-- Definitional unfolding of `EffectAlgebra.atomicEval`. -/
lemma atomicEval_def (f : {x : E // x ≠ 0} → ℕ) :
    atomicEval f = finsuppOrthSum (atomicFinsupp f) := rfl

@[simp, grind =]
lemma atomicEval_zero : atomicEval (0 : {x : E // x ≠ 0} → ℕ) = some 0 := by
  rw [atomicEval_def, atomicFinsupp_zero, finsuppOrthSum_zero]

/-- Additivity of `atomicEval` under pointwise addition of multiplicity functions. -/
theorem atomicEval_add (f g : {x : E // x ≠ 0} → ℕ) :
    atomicEval (f + g) = optPadd (atomicEval f) (atomicEval g) := by
  rw [atomicEval_def, atomicFinsupp_add, finsuppOrthSum_add, ← atomicEval_def, ← atomicEval_def]

private lemma atomicEval_single (a : {x : E // x ≠ 0}) (n : ℕ) :
    atomicEval (atomicSingle a n) = paddNSMul n a.val := by
  rw [atomicEval_def, atomicFinsupp_single, finsuppOrthSum_single]

private lemma atomicEval_single_one (a : {x : E // x ≠ 0}) :
    atomicEval (atomicSingle a 1) = some a.val := by rw [atomicEval_single, paddNSMul_one]

/-- `atomicEval f = some 0` if and only if `f = 0`. -/
theorem atomicEval_eq_some_zero_iff {f : {x : E // x ≠ 0} → ℕ} :
    atomicEval f = some 0 ↔ f = 0 := by
  rw [atomicEval_def, finsuppOrthSum_eq_some_zero_iff]
  refine ⟨fun h ↦ ?_, fun h x hx ↦ by subst h; simp at hx⟩
  ext ⟨x, hx⟩; by_contra hfx
  exact hx (h x (Finsupp.mem_support_iff.mpr (by rw [atomicFinsupp_apply_ne_zero f hx]; exact hfx)))

/-- Totalized orthogonal sum `atomicSum f : E` (guarded by `IsAtomicEvent f` or
`(atomicEval f).isSome`). -/
@[expose] noncomputable def atomicSum (f : {x : E // x ≠ 0} → ℕ) : E := (atomicEval f).getD 0

/-- Definitional unfolding of `EffectAlgebra.atomicSum`. -/
lemma atomicSum_def (f : {x : E // x ≠ 0} → ℕ) : atomicSum f = (atomicEval f).getD 0 := rfl

/-- When `h : (atomicEval f).isSome`, `atomicEval f = some (atomicSum f)`. -/
@[simp, grind =]
lemma atomicEval_eq_some_atomicSum {f : {x : E // x ≠ 0} → ℕ} (h : (atomicEval f).isSome) :
    atomicEval f = some (atomicSum f) := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp h; rw [atomicSum_def, hs]; rfl

/-- If `atomicEval f = some s`, then `atomicSum f = s`. -/
lemma atomicSum_eq_of_atomicEval_eq_some {f : {x : E // x ≠ 0} → ℕ} {s : E}
    (h : atomicEval f = some s) : atomicSum f = s := by rw [atomicSum_def, h]; rfl

@[simp, grind =]
lemma atomicSum_zero :
    atomicSum (0 : {x : E // x ≠ 0} → ℕ) = 0 := by rw [atomicSum_def, atomicEval_zero]; rfl

private lemma atomicSum_single_one (a : {x : E // x ≠ 0}) : atomicSum (atomicSingle a 1) = a.val :=
  atomicSum_eq_of_atomicEval_eq_some (atomicEval_single_one a)

/-- If `(atomicEval g).isSome` and `f ≤ g`, then `(atomicEval f).isSome`. -/
theorem isSome_atomicEval_of_le {f g : {x : E // x ≠ 0} → ℕ} (hg : (atomicEval g).isSome)
    (hfg : f ≤ g) : (atomicEval f).isSome := by
  have hsum : f + (g - f) = g := by ext x; exact Nat.add_sub_of_le (hfg x)
  rw [← hsum, atomicEval_add] at hg
  cases hf : atomicEval f with | none => rw [hf, optPadd_none_left] at hg; cases hg | some _ => rfl

/-- If `(atomicEval (f + g)).isSome`, then `atomicSum f` and `atomicSum g` are orthogonal and
`atomicSum (f + g) = oadd (atomicSum f) (atomicSum g)`. -/
theorem atomicSum_add_eq_oadd {f g : {x : E // x ≠ 0} → ℕ} (hfg : (atomicEval (f + g)).isSome) :
    Orthogonal (atomicSum f) (atomicSum g) ∧
      atomicSum (f + g) = oadd (atomicSum f) (atomicSum g) := by
  have hf := isSome_atomicEval_of_le hfg fun _ ↦ Nat.le_add_right _ _
  have hg := isSome_atomicEval_of_le hfg fun _ ↦ Nat.le_add_left _ _
  have heq : atomicEval (f + g) = padd (atomicSum f) (atomicSum g) := by
    rw [atomicEval_add, atomicEval_eq_some_atomicSum hf, atomicEval_eq_some_atomicSum hg,
      optPadd_some]
  rw [atomicEval_eq_some_atomicSum hfg] at heq
  exact ⟨orthogonal_of_padd_eq_some heq.symm, (oadd_eq_of_padd_eq_some heq.symm).symm⟩

/-- Monotonicity of `atomicSum` whenever the larger multiplicity is summable. -/
theorem atomicSum_le_of_le {f g : {x : E // x ≠ 0} → ℕ} (hg : (atomicEval g).isSome)
    (hfg : f ≤ g) : atomicSum f ≤ atomicSum g := by
  have hsum : f + (g - f) = g := by ext x; exact Nat.add_sub_of_le (hfg x)
  rw [← hsum] at hg ⊢; obtain ⟨horth, heq⟩ := atomicSum_add_eq_oadd hg
  rw [heq]; exact le_oadd_left horth

/-- An *atomic test* on a finite effect algebra `E` is a function `t : {x : E // x ≠ 0} → ℕ`
supported on `IsEffectAtom` whose orthogonal sum exists and equals `1`. -/
@[expose] def IsAtomicTest (t : {x : E // x ≠ 0} → ℕ) : Prop :=
  (∀ x : {y : E // y ≠ 0}, t x ≠ 0 → IsEffectAtom x.val) ∧ atomicEval t = some (1 : E)

/-- Definitional unfolding of `EffectAlgebra.IsAtomicTest`. -/
lemma isAtomicTest_def (t : {x : E // x ≠ 0} → ℕ) :
    IsAtomicTest t =
      ((∀ x : {y : E // y ≠ 0}, t x ≠ 0 → IsEffectAtom x.val) ∧ atomicEval t = some (1 : E)) := rfl

/-- Support characterization of `EffectAlgebra.IsAtomicTest`. -/
theorem isAtomicTest_iff {t : {x : E // x ≠ 0} → ℕ} :
    IsAtomicTest t ↔ Function.support t ⊆ {x : {y : E // y ≠ 0} | IsEffectAtom x.val} ∧
      atomicEval t = some (1 : E) := Iff.rfl

/-- An *atomic event* on a finite effect algebra `E` is a function `f : {x : E // x ≠ 0} → ℕ`
pointwise dominated by some atomic test `t`. -/
@[expose] def IsAtomicEvent (f : {x : E // x ≠ 0} → ℕ) : Prop :=
  ∃ t : {x : E // x ≠ 0} → ℕ, IsAtomicTest t ∧ f ≤ t

/-- Definitional unfolding of `EffectAlgebra.IsAtomicEvent`. -/
lemma isAtomicEvent_def (f : {x : E // x ≠ 0} → ℕ) :
    IsAtomicEvent f = ∃ t : {x : E // x ≠ 0} → ℕ, IsAtomicTest t ∧ f ≤ t := rfl

/-- Characterization of `EffectAlgebra.IsAtomicEvent`. -/
theorem isAtomicEvent_iff {f : {x : E // x ≠ 0} → ℕ} :
    IsAtomicEvent f ↔ ∃ t : {x : E // x ≠ 0} → ℕ, IsAtomicTest t ∧ f ≤ t := Iff.rfl

/-- Every atomic test is an atomic event. -/
theorem IsAtomicTest.isAtomicEvent {t : {x : E // x ≠ 0} → ℕ}
    (ht : IsAtomicTest t) : IsAtomicEvent t := ⟨t, ht, le_rfl⟩

/-- Every atomic test has `atomicSum t = 1`. -/
theorem IsAtomicTest.atomicSum_eq_one {t : {x : E // x ≠ 0} → ℕ}
    (ht : IsAtomicTest t) : atomicSum t = 1 := atomicSum_eq_of_atomicEval_eq_some ht.2

/-- Every element in the support of an atomic event is an atom. -/
theorem IsAtomicEvent.isEffectAtom {f : {x : E // x ≠ 0} → ℕ} (hf : IsAtomicEvent f)
    {x : {y : E // y ≠ 0}} (hx : f x ≠ 0) : IsEffectAtom x.val := by
  obtain ⟨t, ht, hft⟩ := hf; exact ht.1 x fun h ↦ hx (Nat.le_zero.mp (h ▸ hft x))

/-- Every atomic event has a defined `atomicEval`. -/
theorem IsAtomicEvent.isSome_atomicEval {f : {x : E // x ≠ 0} → ℕ} (hf : IsAtomicEvent f) :
    (atomicEval f).isSome := by
  obtain ⟨t, ht, hft⟩ := hf; exact isSome_atomicEval_of_le (by rw [ht.2]; rfl) hft

/-- Downward closure of atomic events under pointwise order. -/
theorem IsAtomicEvent.of_le {f g : {x : E // x ≠ 0} → ℕ} (hg : IsAtomicEvent g)
    (hfg : f ≤ g) : IsAtomicEvent f := by obtain ⟨t, ht, hgt⟩ := hg; exact ⟨t, ht, hfg.trans hgt⟩

/-- Monotonicity of `atomicSum` on atomic events. -/
theorem IsAtomicEvent.atomicSum_le_of_le {f g : {x : E // x ≠ 0} → ℕ} (hg : IsAtomicEvent g)
    (hfg : f ≤ g) : atomicSum f ≤ atomicSum g :=
  EffectAlgebra.atomicSum_le_of_le hg.isSome_atomicEval hfg

private lemma IsAtomicEvent.le_atomicSum_of_ne_zero {f : {x : E // x ≠ 0} → ℕ}
    (hf : IsAtomicEvent f) {a : {x : E // x ≠ 0}} (ha : f a ≠ 0) : a.val ≤ atomicSum f := by
  simpa [atomicSum_single_one] using hf.atomicSum_le_of_le
    (atomicSingle_le_iff.mpr (Nat.succ_le_of_lt (Nat.pos_of_ne_zero ha)))

private lemma exists_atoms_atomicEval_eq (x : E) :
    ∃ f : {y : E // y ≠ 0} → ℕ,
      (∀ y : {z : E // z ≠ 0}, f y ≠ 0 → IsEffectAtom y.val) ∧ atomicEval f = some x := by
  classical
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; exact ⟨0, fun _ h ↦ absurd rfl h, atomicEval_zero⟩
    · obtain ⟨a, ha_atom, hax⟩ := isEffectAtomic_of_finite x hx
      have ha0 : a ≠ 0 := ha_atom.ne_zero; obtain ⟨y, hy⟩ := exists_padd_of_le hax
      have hy_le : y ≤ x := le_of_padd_eq_some (by rw [padd_comm]; exact hy)
      have hy_ne : y ≠ x := fun hyx ↦
        ha0 (eq_of_padd_eq_left (by rw [padd_comm]; exact hyx ▸ hy) (padd_zero x))
      obtain ⟨f₀, hf₀_atoms, hf₀_eval⟩ := ih y (lt_of_le_of_ne hy_le hy_ne)
      refine ⟨atomicSingle ⟨a, ha0⟩ 1 + f₀, fun z hz ↦ ?_, ?_⟩
      · by_cases hza : z = ⟨a, ha0⟩
        · subst hza; exact ha_atom
        · exact hf₀_atoms z (by simpa [Pi.add_apply, atomicSingle_apply_of_ne 1 hza] using hz)
      · rw [atomicEval_add, atomicEval_single_one, hf₀_eval, optPadd_some, hy]

/-- Every element `x` of a finite effect algebra is the orthogonal sum `atomicSum f` of some
atomic event `f`. -/
theorem exists_isAtomicEvent_atomicSum_eq (x : E) :
    ∃ f : {y : E // y ≠ 0} → ℕ, IsAtomicEvent f ∧ atomicSum f = x := by
  obtain ⟨f, hf_atoms, hf_eval⟩ := exists_atoms_atomicEval_eq x
  obtain ⟨r, hr_atoms, hr_eval⟩ := exists_atoms_atomicEval_eq (orthCompl x)
  refine ⟨f, ⟨f + r, ⟨fun z hz ↦ ?_, ?_⟩, fun _ ↦ Nat.le_add_right _ _⟩,
    atomicSum_eq_of_atomicEval_eq_some hf_eval⟩
  · by_cases hfz : f z = 0
    · exact hr_atoms z (by simpa [Pi.add_apply, hfz] using hz)
    · exact hf_atoms z hfz
  · rw [atomicEval_add, hf_eval, hr_eval, optPadd_some, padd_orthCompl]

/-- Characterization of atomic events as atom-supported functions with defined `atomicEval`. -/
theorem isAtomicEvent_iff_support_atoms_and_isSome {f : {x : E // x ≠ 0} → ℕ} :
    IsAtomicEvent f ↔
      Function.support f ⊆ {x : {y : E // y ≠ 0} | IsEffectAtom x.val} ∧ (atomicEval f).isSome := by
  refine ⟨fun hf ↦ ⟨fun _ hx ↦ hf.isEffectAtom hx, hf.isSome_atomicEval⟩, ?_⟩
  rintro ⟨hsupp, his⟩; obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp his
  obtain ⟨r, hr_atoms, hr_eval⟩ := exists_atoms_atomicEval_eq (orthCompl s)
  refine ⟨f + r, ⟨fun z hz ↦ ?_, ?_⟩, fun _ ↦ Nat.le_add_right _ _⟩
  · by_cases hfz : f z = 0
    · exact hr_atoms z (by simpa [Pi.add_apply, hfz] using hz)
    · exact hsupp hfz
  · rw [atomicEval_add, hs, hr_eval, optPadd_some, padd_orthCompl]

/-- Addition of two atomic events with orthogonal sums yields an atomic event. -/
theorem IsAtomicEvent.add_of_orthogonal {f g : {x : E // x ≠ 0} → ℕ}
    (hf : IsAtomicEvent f) (hg : IsAtomicEvent g)
    (horth : Orthogonal (atomicSum f) (atomicSum g)) :
    IsAtomicEvent (f + g) ∧ atomicSum (f + g) = oadd (atomicSum f) (atomicSum g) := by
  have heval : atomicEval (f + g) = some (oadd (atomicSum f) (atomicSum g)) := by
    rw [atomicEval_add, atomicEval_eq_some_atomicSum hf.isSome_atomicEval,
      atomicEval_eq_some_atomicSum hg.isSome_atomicEval, optPadd_some, padd_eq_some_oadd horth]
  refine ⟨isAtomicEvent_iff_support_atoms_and_isSome.mpr ⟨fun z hz ↦ ?_, by rw [heval]; rfl⟩,
    atomicSum_eq_of_atomicEval_eq_some heval⟩
  by_cases hfz : f z = 0
  · exact hg.isEffectAtom (by simpa [Pi.add_apply, hfz] using hz)
  · exact hf.isEffectAtom hfz

end AtomicTestSpace

/-! ### Jenča's Characterization of Finite Homogeneous Effect Algebras -/

section JencaTheorem

variable {E : Type*} [EffectAlgebra E] [Finite E]

private noncomputable def atomicWeight (f : {x : E // x ≠ 0} → ℕ) : ℕ :=
  (atomicFinsupp f).sum fun _ n ↦ n

private lemma atomicWeight_eq_zero_iff {f : {x : E // x ≠ 0} → ℕ} :
    atomicWeight f = 0 ↔ f = 0 := by
  dsimp [atomicWeight, Finsupp.sum]; rw [Finset.sum_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h x hx ↦ by subst h; simp at hx⟩
  ext ⟨x, hx⟩; by_contra hfx
  have h0 := h x (Finsupp.mem_support_iff.mpr (by rw [atomicFinsupp_apply_ne_zero f hx]; exact hfx))
  rw [atomicFinsupp_apply_ne_zero f hx] at h0; exact hfx h0

private lemma exists_pos_of_atomicWeight_pos {f : {x : E // x ≠ 0} → ℕ}
    (h : 0 < atomicWeight f) : ∃ b : {x : E // x ≠ 0}, f b ≠ 0 := by
  by_contra hnone; push Not at hnone
  rw [atomicWeight_eq_zero_iff.mpr (funext hnone)] at h; exact lt_irrefl 0 h

private lemma atomicWeight_sub_single_one_lt {f : {x : E // x ≠ 0} → ℕ}
    {b : {x : E // x ≠ 0}} (hb : f b ≠ 0) :
    atomicWeight (f - atomicSingle b 1) < atomicWeight f := by
  have hadd : atomicWeight (atomicSingle b 1 + (f - atomicSingle b 1)) =
      atomicWeight (atomicSingle b 1) + atomicWeight (f - atomicSingle b 1) := by
    dsimp [atomicWeight]; rw [atomicFinsupp_add]
    exact Finsupp.sum_add_index' (fun _ ↦ rfl) fun _ _ _ ↦ rfl
  have h1 : atomicWeight (atomicSingle b 1) = 1 := by
    dsimp [atomicWeight]; rw [atomicFinsupp_single]; exact Finsupp.sum_single_index rfl
  rw [single_one_add_sub_eq hb, h1] at hadd; omega

private lemma atomicEvent_compl_of_le_test {f t : {x : E // x ≠ 0} → ℕ}
    (hf : IsAtomicEvent f) (ht : IsAtomicTest t) (hft : f ≤ t) :
    IsAtomicEvent (t - f) ∧ padd (atomicSum f) (atomicSum (t - f)) = some (1 : E) ∧
      atomicSum (t - f) = orthCompl (atomicSum f) ∧ f + (t - f) = t := by
  have htr : f + (t - f) = t := by ext y; exact Nat.add_sub_of_le (hft y)
  have hr : IsAtomicEvent (t - f) := ht.isAtomicEvent.of_le fun _ ↦ Nat.sub_le _ _
  have hpadd : padd (atomicSum f) (atomicSum (t - f)) = some (1 : E) := by
    have hev := atomicEval_add f (t - f)
    rw [htr, ht.2, atomicEval_eq_some_atomicSum hf.isSome_atomicEval,
      atomicEval_eq_some_atomicSum hr.isSome_atomicEval, optPadd_some] at hev
    exact hev.symm
  exact ⟨hr, hpadd, eq_orthCompl_of_padd_eq_one hpadd, htr⟩

private lemma jenca_a_to_c (h : IsHomogeneous E) :
    ∀ ⦃a : E⦄ (ha : IsEffectAtom a) ⦃f : {x : E // x ≠ 0} → ℕ⦄,
      IsAtomicEvent f → a ≤ atomicSum f → atomicSum f ≤ orthCompl a →
        ⟨a, ha.ne_zero⟩ ∈ Function.support f := by
  intro a ha f hf ha_le hf_le
  suffices key : ∀ n : ℕ, ∀ f : {x : E // x ≠ 0} → ℕ, atomicWeight f = n →
      IsAtomicEvent f → a ≤ atomicSum f → atomicSum f ≤ orthCompl a →
        ⟨a, ha.ne_zero⟩ ∈ Function.support f from key (atomicWeight f) f rfl hf ha_le hf_le
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro f hwn hf ha_le hf_le
    by_cases h0 : atomicWeight f = 0
    · have hf0 := atomicWeight_eq_zero_iff.mp h0; subst hf0
      rw [atomicSum_zero, le_zero_iff] at ha_le; exact absurd ha_le ha.ne_zero
    · obtain ⟨b, hb⟩ := exists_pos_of_atomicWeight_pos (Nat.pos_of_ne_zero h0)
      let f₀ := f - atomicSingle b 1
      have hdecomp : atomicSingle b 1 + f₀ = f := single_one_add_sub_eq hb
      have hf₀ : IsAtomicEvent f₀ := hf.of_le fun _ ↦ Nat.sub_le _ _
      obtain ⟨horth, hsum_eq⟩ :=
        atomicSum_add_eq_oadd (by rw [hdecomp]; exact hf.isSome_atomicEval)
      rw [hdecomp, atomicSum_single_one] at hsum_eq; rw [atomicSum_single_one] at horth
      obtain ⟨v₁, v₂, hv12, hv_sum, hv1_le, hv2_le⟩ :=
        h.exists_oadd_eq horth (hsum_eq ▸ ha_le) (hsum_eq ▸ hf_le)
      rcases (isEffectAtom_iff.mp ha).2 v₁ (hv_sum ▸ le_oadd_left hv12) with hv1_zero | hv1_eq
      · have hv2_eq : v₂ = a := by simpa [hv1_zero] using hv_sum
        have hsupp := ih (atomicWeight f₀) (hwn ▸ atomicWeight_sub_single_one_lt hb)
          f₀ rfl hf₀ (hv2_eq ▸ hv2_le) ((le_oadd_right horth).trans (hsum_eq ▸ hf_le))
        exact fun hfa ↦ hsupp (Nat.eq_zero_of_le_zero (hfa ▸ Nat.sub_le _ _))
      · rcases (isEffectAtom_iff.mp (hf.isEffectAtom hb)).2 a (hv1_eq ▸ hv1_le) with ha0 | ha_eq
        · exact absurd ha0 ha.ne_zero
        · have hsub : (⟨a, ha.ne_zero⟩ : {x : E // x ≠ 0}) = b := Subtype.ext ha_eq
          rw [Function.mem_support, hsub]; exact hb

private lemma jenca_c_to_b
    (hc : ∀ ⦃a : E⦄ (ha : IsEffectAtom a) ⦃f : {x : E // x ≠ 0} → ℕ⦄,
      IsAtomicEvent f → a ≤ atomicSum f → atomicSum f ≤ orthCompl a →
        ⟨a, ha.ne_zero⟩ ∈ Function.support f) :
    ∀ ⦃u f : {x : E // x ≠ 0} → ℕ⦄, IsAtomicEvent u → IsAtomicEvent f →
      atomicSum u ≤ atomicSum f → atomicSum f ≤ orthCompl (atomicSum u) → u ≤ f := by
  suffices key : ∀ n : ℕ, ∀ ⦃u f : {x : E // x ≠ 0} → ℕ⦄, atomicWeight u = n → IsAtomicEvent u →
      IsAtomicEvent f → atomicSum u ≤ atomicSum f → atomicSum f ≤ orthCompl (atomicSum u) → u ≤ f
    from fun u f hu hf huf hfu ↦ key (atomicWeight u) rfl hu hf huf hfu
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u f hun hu hf huf hfu
    by_cases h0 : atomicWeight u = 0
    · have hu0 := atomicWeight_eq_zero_iff.mp h0; subst hu0; intro _; exact Nat.zero_le _
    · obtain ⟨a, ha⟩ := exists_pos_of_atomicWeight_pos (Nat.pos_of_ne_zero h0)
      let u₀ := u - atomicSingle a 1
      have hu_decomp : atomicSingle a 1 + u₀ = u := single_one_add_sub_eq ha
      have hu₀ : IsAtomicEvent u₀ := hu.of_le fun _ ↦ Nat.sub_le _ _
      obtain ⟨hu_orth, hu_eq⟩ :=
        atomicSum_add_eq_oadd (by rw [hu_decomp]; exact hu.isSome_atomicEval)
      rw [hu_decomp, atomicSum_single_one] at hu_eq; rw [atomicSum_single_one] at hu_orth
      have ha_le_u : a.val ≤ atomicSum u := hu_eq ▸ le_oadd_left hu_orth
      have hfa : f a ≠ 0 := by
        simpa [Function.mem_support] using
          hc (hu.isEffectAtom ha) hf (ha_le_u.trans huf) (hfu.trans (orthCompl_anti ha_le_u))
      let f₀ := f - atomicSingle a 1
      have hf_decomp : atomicSingle a 1 + f₀ = f := single_one_add_sub_eq hfa
      have hf₀ : IsAtomicEvent f₀ := hf.of_le fun _ ↦ Nat.sub_le _ _
      obtain ⟨hf_orth, hf_eq⟩ :=
        atomicSum_add_eq_oadd (by rw [hf_decomp]; exact hf.isSome_atomicEval)
      rw [hf_decomp, atomicSum_single_one] at hf_eq; rw [atomicSum_single_one] at hf_orth
      have hu₀_le_f₀ : atomicSum u₀ ≤ atomicSum f₀ := by
        have hle : oadd (atomicSum u₀) a.val ≤ oadd (atomicSum f₀) a.val := by
          rw [oadd_comm _ a.val, oadd_comm _ a.val, ← hu_eq, ← hf_eq]; exact huf
        exact le_of_oadd_le_oadd hu_orth.symm hf_orth.symm hle
      have hf₀_le_u₀c : atomicSum f₀ ≤ orthCompl (atomicSum u₀) :=
        ((hf_eq ▸ le_oadd_right hf_orth).trans hfu).trans
          (orthCompl_anti (hu_eq ▸ le_oadd_right hu_orth))
      have hu₀_le := ih (atomicWeight u₀) (hun ▸ atomicWeight_sub_single_one_lt ha)
        rfl hu₀ hf₀ hu₀_le_f₀ hf₀_le_u₀c
      rw [← hu_decomp, ← hf_decomp]; intro x; exact Nat.add_le_add_left (hu₀_le x) _

private lemma jenca_b_to_a
    (hb : ∀ ⦃u f : {x : E // x ≠ 0} → ℕ⦄, IsAtomicEvent u → IsAtomicEvent f →
      atomicSum u ≤ atomicSum f → atomicSum f ≤ orthCompl (atomicSum u) → u ≤ f) :
    IsHomogeneous E := by
  refine ⟨fun u u₁ u₂ h12 hus hsu ↦ ?_⟩
  obtain ⟨fu, hfu, hfu_eq⟩ := exists_isAtomicEvent_atomicSum_eq u
  obtain ⟨f1, hf1, hf1_eq⟩ := exists_isAtomicEvent_atomicSum_eq u₁
  obtain ⟨f2, hf2, hf2_eq⟩ := exists_isAtomicEvent_atomicSum_eq u₂
  obtain ⟨hf12, hf12_eq⟩ := hf1.add_of_orthogonal hf2 (by rwa [hf1_eq, hf2_eq])
  have hsum12 : atomicSum (f1 + f2) = oadd u₁ u₂ := by rw [hf12_eq, hf1_eq, hf2_eq]
  have hle_uf := hb hfu hf12 (by rwa [hfu_eq, hsum12]) (by rwa [hfu_eq, hsum12])
  let g1 : {x : E // x ≠ 0} → ℕ := fun x ↦ min (fu x) (f1 x)
  let g2 : {x : E // x ≠ 0} → ℕ := fun x ↦ fu x - g1 x
  have hg2_le : g2 ≤ f2 := fun x ↦ by
    dsimp [g1, g2]; have hx : fu x ≤ f1 x + f2 x := hle_uf x
    rcases le_total (fu x) (f1 x) with h | h <;>
      [rw [min_eq_left h, Nat.sub_self]; rw [min_eq_right h]] <;> omega
  have hg_sum : g1 + g2 = fu := by ext x; exact Nat.add_sub_of_le (min_le_left _ _)
  obtain ⟨horth, heq⟩ := atomicSum_add_eq_oadd (by rw [hg_sum]; exact hfu.isSome_atomicEval)
  rw [hg_sum, hfu_eq] at heq
  exact ⟨atomicSum g1, atomicSum g2, horth, heq.symm,
    hf1_eq ▸ hf1.atomicSum_le_of_le fun _ ↦ min_le_right _ _,
    hf2_eq ▸ hf2.atomicSum_le_of_le hg2_le⟩

private lemma jenca_c_to_d
    (hc : ∀ ⦃a : E⦄ (ha : IsEffectAtom a) ⦃f : {x : E // x ≠ 0} → ℕ⦄,
      IsAtomicEvent f → a ≤ atomicSum f → atomicSum f ≤ orthCompl a →
        ⟨a, ha.ne_zero⟩ ∈ Function.support f) :
    ∀ ⦃f g : {x : E // x ≠ 0} → ℕ⦄, IsAtomicTest f → IsAtomicTest g →
      ∀ x ∈ Function.support f ∩ Function.support g, f x = g x := by
  have hlt : ∀ ⦃f g : {x : E // x ≠ 0} → ℕ⦄, IsAtomicTest f → IsAtomicTest g →
      ∀ x : {y : E // y ≠ 0}, f x ≠ 0 → g x ≠ 0 → ¬ f x < g x := by
    intro f g hf hg x hfx _hgx hfg; let s₀ := atomicSingle x (f x)
    have hs₀ : IsAtomicEvent s₀ := hf.isAtomicEvent.of_le (atomicSingle_le_iff.mpr le_rfl)
    obtain ⟨hf₀, _, hf₀_eq, _⟩ :=
      atomicEvent_compl_of_le_test hs₀ hf (atomicSingle_le_iff.mpr le_rfl)
    obtain ⟨hg₀, _, hg₀_eq, _⟩ :=
      atomicEvent_compl_of_le_test hs₀ hg (atomicSingle_le_iff.mpr hfg.le)
    have hx_le_s₀ : x.val ≤ atomicSum s₀ := by
      have h1 : atomicSingle x 1 ≤ s₀ := atomicSingle_le_iff.mpr (by
        dsimp [s₀]; rw [atomicSingle_apply_self]; exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero hfx))
      simpa [atomicSum_single_one] using hs₀.atomicSum_le_of_le h1
    have hx_le_g₀ : x.val ≤ atomicSum (g - s₀) := by
      have h1 : atomicSingle x 1 ≤ g - s₀ := atomicSingle_le_iff.mpr (by
        simp only [Pi.sub_apply, s₀, atomicSingle_apply_self]; omega)
      simpa [atomicSum_single_one] using hg₀.atomicSum_le_of_le h1
    exact hc (hf.1 x hfx) hf₀ (by rwa [hf₀_eq, ← hg₀_eq]) (hf₀_eq ▸ orthCompl_anti hx_le_s₀)
      (by simp [s₀, atomicSingle_apply_self])
  intro f g hf hg x ⟨hfx, hgx⟩
  rcases Nat.lt_trichotomy (f x) (g x) with h | h | h
  · exact absurd h (hlt hf hg x hfx hgx)
  · exact h
  · exact absurd h (hlt hg hf x hgx hfx)

private lemma jenca_d_to_e
    (hd : ∀ ⦃f g : {x : E // x ≠ 0} → ℕ⦄, IsAtomicTest f → IsAtomicTest g →
      ∀ x ∈ Function.support f ∩ Function.support g, f x = g x) :
    ∀ ⦃a : E⦄ (ha : IsEffectAtom a) ⦃f : {x : E // x ≠ 0} → ℕ⦄,
      IsAtomicTest f → ⟨a, ha.ne_zero⟩ ∈ Function.support f →
        f ⟨a, ha.ne_zero⟩ = natIsotropicIndex a := by
  intro a ha f hf hfa
  let x : {y : E // y ≠ 0} := ⟨a, ha.ne_zero⟩; let m : ℕ := natIsotropicIndex a
  have hm_ev : IsAtomicEvent (atomicSingle x m) := by
    refine isAtomicEvent_iff_support_atoms_and_isSome.mpr ⟨fun y hy ↦ ?_, ?_⟩
    · by_cases hyx : y = x
      · subst hyx; exact ha
      · exact absurd (atomicSingle_apply_of_ne m hyx) hy
    · simpa [atomicEval_single] using paddNSMul_natIsotropicIndex_isSome ha.ne_zero
  obtain ⟨g, hg, hle⟩ := hm_ev
  have hm_le_g : m ≤ g x := by simpa [atomicSingle_apply_self] using hle x
  have hgx_ne : g x ≠ 0 := Nat.ne_of_gt (Nat.le_trans (one_le_natIsotropicIndex ha.ne_zero) hm_le_g)
  have hg_le_m : g x ≤ m := by
    have hgx_isSome : (paddNSMul (g x) a).isSome := by
      have hsing : atomicSingle x (g x) ≤ g := (atomicSingle_le_iff (a := x) (n := g x)).mpr le_rfl
      simpa [atomicEval_single] using isSome_atomicEval_of_le (by rw [hg.2]; rfl) hsing
    exact ENat.natCast_le_natCast.mp
      ((coe_natIsotropicIndex ha.ne_zero).symm ▸ coe_le_isotropicIndex hgx_isSome)
  exact (hd hf hg x ⟨hfa, hgx_ne⟩).trans (le_antisymm hg_le_m hm_le_g)

private lemma jenca_e_to_c
    (he : ∀ ⦃a : E⦄ (ha : IsEffectAtom a) ⦃f : {x : E // x ≠ 0} → ℕ⦄,
      IsAtomicTest f → ⟨a, ha.ne_zero⟩ ∈ Function.support f →
        f ⟨a, ha.ne_zero⟩ = natIsotropicIndex a) :
    ∀ ⦃a : E⦄ (ha : IsEffectAtom a) ⦃f : {x : E // x ≠ 0} → ℕ⦄,
      IsAtomicEvent f → a ≤ atomicSum f → atomicSum f ≤ orthCompl a →
        ⟨a, ha.ne_zero⟩ ∈ Function.support f := by
  intro a ha f hf ha_le hf_le; by_contra hnot
  have hf_isSome := hf.isSome_atomicEval
  have hf_atom := fun {y : {z : E // z ≠ 0}} (hy : f y ≠ 0) ↦ hf.isEffectAtom hy
  let x : {y : E // y ≠ 0} := ⟨a, ha.ne_zero⟩
  obtain ⟨d, hd⟩ := exists_padd_of_le ha_le
  obtain ⟨f₀, hf₀, hf₀_eq⟩ := exists_isAtomicEvent_atomicSum_eq d
  obtain ⟨t, ht, hft⟩ := hf
  obtain ⟨_, hfr_padd, hr_eq, _⟩ := atomicEvent_compl_of_le_test ⟨t, ht, hft⟩ ht hft
  obtain ⟨e, he_padd⟩ := exists_padd_of_le (by
    rw [hr_eq]; simpa [orthCompl_orthCompl] using orthCompl_anti hf_le : a ≤ atomicSum (t - f))
  obtain ⟨fe, hfe, hfe_eq⟩ := exists_isAtomicEvent_atomicSum_eq e
  let t₃ := f + (atomicSingle x 1 + fe)
  have h2_eval : atomicEval (atomicSingle x 1 + fe) = some (atomicSum (t - f)) := by
    rw [atomicEval_add, atomicEval_single_one,
      atomicEval_eq_some_atomicSum hfe.isSome_atomicEval, optPadd_some, hfe_eq, he_padd]
  have ht₃ : IsAtomicTest t₃ := ⟨fun y hy ↦ by
    by_cases hfy : f y = 0
    · by_cases hyx : y = x
      · subst hyx; exact ha
      · exact hfe.isEffectAtom (by
          simpa [t₃, Pi.add_apply, hfy, atomicSingle_apply_of_ne 1 hyx] using hy)
    · exact hf_atom hfy,
    by rw [atomicEval_add, atomicEval_eq_some_atomicSum hf_isSome, h2_eval, optPadd_some, hfr_padd]⟩
  let t₄ := (atomicSingle x 1 + f₀) + (atomicSingle x 1 + fe)
  have ht₄ : IsAtomicTest t₄ := ⟨fun y hy ↦ by
    by_cases hyx : y = x
    · subst hyx; exact ha
    · have hy0 : atomicSingle x 1 y = 0 := atomicSingle_apply_of_ne 1 hyx
      by_cases hf₀y : f₀ y = 0
      · exact hfe.isEffectAtom (by simpa [t₄, Pi.add_apply, hy0, hf₀y] using hy)
      · exact hf₀.isEffectAtom hf₀y,
    by
      have h1 : atomicEval (atomicSingle x 1 + f₀) = some (atomicSum f) := by
        rw [atomicEval_add, atomicEval_single_one,
          atomicEval_eq_some_atomicSum hf₀.isSome_atomicEval, optPadd_some, hf₀_eq, hd]
      rw [atomicEval_add, h1, h2_eval, optPadd_some, hfr_padd]⟩
  have hfx0 : f x = 0 := by by_contra h; exact hnot (Function.mem_support.mpr h)
  have h3_eq : t₃ x = natIsotropicIndex a := he ha ht₃ (by
    change x ∈ Function.support t₃; rw [Function.mem_support]; dsimp only [t₃]
    simp only [Pi.add_apply, atomicSingle_apply_self, hfx0]; omega)
  have h4_eq : t₄ x = natIsotropicIndex a := he ha ht₄ (by
    change x ∈ Function.support t₄; rw [Function.mem_support]; dsimp only [t₄]
    simp only [Pi.add_apply, atomicSingle_apply_self]; omega)
  have hlt : t₃ x < t₄ x := by
    dsimp only [t₃, t₄]; simp only [Pi.add_apply, atomicSingle_apply_self, hfx0]; omega
  omega

end JencaTheorem

section JencaPublic

/-- **Jenča's Theorem** for finite effect algebras: five equivalent characterizations of
homogeneity in terms of atomic events, atomic tests, supports, and isotropic indices. -/
theorem isHomogeneous_tfae (E : Type*) [EffectAlgebra E] [Finite E] :
    List.TFAE
      [IsHomogeneous E,
       ∀ ⦃u f : {x : E // x ≠ 0} → ℕ⦄, IsAtomicEvent u → IsAtomicEvent f →
         atomicSum u ≤ atomicSum f → atomicSum f ≤ orthCompl (atomicSum u) → u ≤ f,
       ∀ ⦃a : E⦄ (ha : IsEffectAtom a) ⦃f : {x : E // x ≠ 0} → ℕ⦄, IsAtomicEvent f →
         a ≤ atomicSum f → atomicSum f ≤ orthCompl a → ⟨a, ha.ne_zero⟩ ∈ Function.support f,
       ∀ ⦃f g : {x : E // x ≠ 0} → ℕ⦄, IsAtomicTest f → IsAtomicTest g →
         ∀ x ∈ Function.support f ∩ Function.support g, f x = g x,
       ∀ ⦃a : E⦄ (ha : IsEffectAtom a) ⦃f : {x : E // x ≠ 0} → ℕ⦄, IsAtomicTest f →
         ⟨a, ha.ne_zero⟩ ∈ Function.support f → f ⟨a, ha.ne_zero⟩ = natIsotropicIndex a] := by
  tfae_have 1 → 3 := jenca_a_to_c; tfae_have 3 → 2 := jenca_c_to_b
  tfae_have 2 → 1 := jenca_b_to_a; tfae_have 3 → 4 := jenca_c_to_d
  tfae_have 4 → 5 := jenca_d_to_e; tfae_have 5 → 3 := jenca_e_to_c
  tfae_finish

variable {E : Type*} [EffectAlgebra E] [Finite E]

/-- A finite effect algebra is homogeneous if and only if every pair of atomic events with
`atomicSum u ≤ atomicSum f ≤ (atomicSum u)'` satisfies `u ≤ f`. -/
theorem isHomogeneous_iff_le_of_atomicSum_le :
    IsHomogeneous E ↔ ∀ ⦃u f : {x : E // x ≠ 0} → ℕ⦄, IsAtomicEvent u → IsAtomicEvent f →
      atomicSum u ≤ atomicSum f → atomicSum f ≤ orthCompl (atomicSum u) → u ≤ f :=
  (isHomogeneous_tfae E).out 1 2

/-- A finite effect algebra is homogeneous if and only if `a ≤ atomicSum f ≤ a'` forces `a` into
the support of `f` for every atom `a` and atomic event `f`. -/
theorem isHomogeneous_iff_mem_support_of_atom_le :
    IsHomogeneous E ↔ ∀ ⦃a : E⦄ (ha : IsEffectAtom a) ⦃f : {x : E // x ≠ 0} → ℕ⦄,
      IsAtomicEvent f → a ≤ atomicSum f → atomicSum f ≤ orthCompl a →
        ⟨a, ha.ne_zero⟩ ∈ Function.support f :=
  (isHomogeneous_tfae E).out 1 3

/-- A finite effect algebra is homogeneous if and only if any two atomic tests agree on the
intersection of their supports. -/
theorem isHomogeneous_iff_atomicTest_eq_of_mem_support :
    IsHomogeneous E ↔ ∀ ⦃f g : {x : E // x ≠ 0} → ℕ⦄, IsAtomicTest f → IsAtomicTest g →
      ∀ x ∈ Function.support f ∩ Function.support g, f x = g x :=
  (isHomogeneous_tfae E).out 1 4

/-- A finite effect algebra is homogeneous if and only if every atomic test attains the isotropic
index `natIsotropicIndex a` at every atom `a` in its support. -/
theorem isHomogeneous_iff_atomicTest_eq_natIsotropicIndex :
    IsHomogeneous E ↔ ∀ ⦃a : E⦄ (ha : IsEffectAtom a) ⦃f : {x : E // x ≠ 0} → ℕ⦄,
      IsAtomicTest f → ⟨a, ha.ne_zero⟩ ∈ Function.support f →
        f ⟨a, ha.ne_zero⟩ = natIsotropicIndex a :=
  (isHomogeneous_tfae E).out 1 5

/-- Characterization of sharp elements in a finite homogeneous effect algebra: an atomic event `w`
sums to a sharp element if and only if `w` attains `natIsotropicIndex a` at every `a` in its
support. -/
theorem isSharp_atomicSum_iff [hHom : IsHomogeneous E] {w : {x : E // x ≠ 0} → ℕ}
    (hw : IsAtomicEvent w) :
    IsSharp (atomicSum w) ↔
      ∀ (a : E) (ha : a ≠ 0), w ⟨a, ha⟩ ≠ 0 → w ⟨a, ha⟩ = natIsotropicIndex a := by
  obtain ⟨t, ht, hwt⟩ := hw; let hw' : IsAtomicEvent w := ⟨t, ht, hwt⟩
  obtain ⟨hr, _, hr_eq, htr⟩ := atomicEvent_compl_of_le_test hw' ht hwt
  have he := isHomogeneous_iff_atomicTest_eq_natIsotropicIndex.mp hHom
  constructor
  · intro hsharp a ha hwa; have ha_atom : IsEffectAtom a := hw'.isEffectAtom hwa
    have hra0 : (t - w) ⟨a, ha⟩ = 0 := by
      by_contra hra
      exact ha (isSharp_iff.mp hsharp a (hw'.le_atomicSum_of_ne_zero hwa)
        (hr_eq ▸ hr.le_atomicSum_of_ne_zero hra))
    have hta : t ⟨a, ha⟩ = w ⟨a, ha⟩ := by
      simpa [Pi.add_apply, hra0] using (congrFun htr ⟨a, ha⟩).symm
    simpa [hta] using he ha_atom ht (by rw [Function.mem_support, hta]; exact hwa)
  · intro hall; by_contra hnot
    obtain ⟨z, hzw, hzwc, hz0⟩ : ∃ z : E, z ≤ atomicSum w ∧ z ≤ orthCompl (atomicSum w) ∧ z ≠ 0 :=
      by rw [isSharp_iff] at hnot; push Not at hnot; exact hnot
    obtain ⟨a, ha_atom, haz⟩ := isEffectAtomic_of_finite z hz0
    have ha_le_w : a ≤ atomicSum w := haz.trans hzw
    have ha_le_wc : a ≤ orthCompl (atomicSum w) := haz.trans hzwc
    have hw_le_ac : atomicSum w ≤ orthCompl a := by
      have := orthCompl_anti ha_le_wc; rwa [orthCompl_orthCompl] at this
    have hc := isHomogeneous_iff_mem_support_of_atom_le.mp hHom
    have hwa_eq := hall a ha_atom.ne_zero
      (Function.mem_support.mp (hc ha_atom ⟨t, ht, hwt⟩ ha_le_w hw_le_ac))
    have hr_supp := hc ha_atom hr (hr_eq ▸ ha_le_wc) (hr_eq ▸ orthCompl_anti ha_le_w)
    have hsum : t ⟨a, ha_atom.ne_zero⟩ = w ⟨a, ha_atom.ne_zero⟩ + (t - w) ⟨a, ha_atom.ne_zero⟩ :=
      by simpa [Pi.add_apply] using (congrFun htr ⟨a, ha_atom.ne_zero⟩).symm
    have hra_pos : 0 < (t - w) ⟨a, ha_atom.ne_zero⟩ :=
      Nat.pos_of_ne_zero (Function.mem_support.mp hr_supp)
    have hta_eq := he ha_atom ht (by rw [Function.mem_support]; omega); omega

end JencaPublic

private lemma option_eq_iff_some {α : Type*} {x y : Option α} :
    x = y ↔ ∀ s : α, x = some s ↔ y = some s := by cases x <;> cases y <;> simp

/-- Associativity of partial addition deduced from commutativity and the one-step witness
condition. -/
theorem padd_assoc_of {E : Type*} (padd : E → E → Option E)
    (hcomm : ∀ p q : E, padd p q = padd q p)
    (hassoc1 : ∀ {p q r qr s : E}, padd q r = some qr → padd p qr = some s →
      ∃ pq, padd p q = some pq ∧ padd pq r = some s) :
    ∀ p q r : E, (padd q r).bind (padd p) = (padd p q).bind fun s ↦ padd s r := by
  intro p q r; cases hqr : padd q r with
  | none => cases hpq : padd p q with
    | none => rfl
    | some pq => cases hpqr : padd pq r with
      | none => simp [hpqr]
      | some _ =>
        exfalso; obtain ⟨_, hrq', _⟩ := hassoc1 (hcomm p q ▸ hpq) (hcomm pq r ▸ hpqr)
        rw [hcomm r q, hqr] at hrq'; cases hrq'
  | some qr => cases hpqr : padd p qr with
    | none => cases hpq : padd p q with
      | none => simp [hpqr]
      | some pq => cases hpq_r : padd pq r with
        | none => simp [hpqr, hpq_r]
        | some _ =>
          exfalso; obtain ⟨_, hrq', hrqp⟩ := hassoc1 (hcomm p q ▸ hpq) (hcomm pq r ▸ hpq_r)
          rw [hcomm r q, hqr] at hrq'; cases hrq' with
          | refl => rw [hcomm qr p, hpqr] at hrqp; cases hrqp
    | some _ => obtain ⟨pq, hpq, hpqr'⟩ := hassoc1 hqr hpqr; simp [hpq, hpqr', hpqr]

/-- Helper constructing an `EffectAlgebra` on a pre-existing `PartialOrder` from commutativity,
the one-step associativity witness condition, unique orthosupplements, zero-unit property, and the
partial-sum order characterization. -/
abbrev ofPartialOrder {E : Type*} [PartialOrder E] (zero one : E) (padd : E → E → Option E)
    (hcomm : ∀ p q : E, padd p q = padd q p)
    (hassoc1 : ∀ {p q r qr s : E}, padd q r = some qr → padd p qr = some s →
      ∃ pq, padd p q = some pq ∧ padd pq r = some s)
    (hsupp : ∀ p : E, ∃! q : E, padd p q = some one)
    (hzu : ∀ {p : E}, (padd one p).isSome → p = zero)
    (hle : ∀ {p q : E}, p ≤ q ↔ ∃ r : E, padd p r = some q) :
    EffectAlgebra E where
  toPartialOrder := inferInstance; toZero := ⟨zero⟩; toOne := ⟨one⟩
  padd := padd; padd_comm := hcomm
  padd_assoc := padd_assoc_of padd hcomm hassoc1; existsUnique_padd_eq_one := hsupp
  eq_zero_of_padd_one := hzu; le_iff_exists_padd := hle

end EffectAlgebra

/-! ### Canonical Effect Algebra Bridges -/

namespace BooleanAlgebra

section Bridge

/-- Every Boolean algebra forms an effect algebra with `0 = ⊥`, `1 = ⊤`, and partial sum
`padd a b := if Disjoint a b then some (a ⊔ b) else none`. Kept as a `def` rather than a global
instance to avoid typeclass diamonds with lattice/orthomodular structures. -/
@[expose, instance_reducible]
noncomputable def toEffectAlgebra (B : Type*) [_root_.BooleanAlgebra B] : EffectAlgebra B :=
  EffectAlgebra.ofPartialOrder (⊥ : B) (⊤ : B)
    (fun a b ↦ @ite (Option B) (Disjoint a b) (Classical.propDecidable _) (some (a ⊔ b)) none)
    (fun a b ↦ by
      classical
      by_cases h : Disjoint a b
      · simp only [h, h.symm, ↓reduceIte, sup_comm]
      · have h' : ¬ Disjoint b a := fun hb ↦ h hb.symm; simp only [h, h', ↓reduceIte])
    (fun {p q r qr s} hqr hpqr ↦ by
      classical
      split_ifs at hqr with hqr_d; obtain rfl := Option.some.inj hqr
      split_ifs at hpqr with hp_d; obtain rfl := Option.some.inj hpqr
      rw [disjoint_sup_right] at hp_d
      have hd : Disjoint (p ⊔ q) r := disjoint_sup_left.mpr ⟨hp_d.2, hqr_d⟩
      exact ⟨p ⊔ q, by simp only [hp_d.1, ↓reduceIte], by simp only [hd, ↓reduceIte, sup_assoc]⟩)
    (fun p ↦ by
      classical
      refine ⟨pᶜ, by simp only [disjoint_compl_right, ↓reduceIte, sup_compl_eq_top], fun q hq ↦ ?_⟩
      dsimp only at hq; split_ifs at hq with hpq
      exact (IsCompl.of_eq hpq.eq_bot (Option.some.inj hq)).symm.eq_compl)
    (fun {p} hp ↦ by
      classical
      split_ifs at hp with h <;> [exact top_disjoint.mp h; cases hp])
    (fun {p q} ↦ by
      classical
      refine ⟨fun hpq ↦ ⟨q ⊓ pᶜ, ?_⟩, fun ⟨r, hr⟩ ↦ ?_⟩
      · have hdisj : Disjoint p (q ⊓ pᶜ) := disjoint_iff.mpr
          (le_bot_iff.mp ((inf_le_inf_left p inf_le_right).trans inf_compl_eq_bot.le))
        simp only [hdisj, ↓reduceIte, sup_inf_left, sup_compl_eq_top, inf_top_eq,
          sup_eq_right.mpr hpq]
      · split_ifs at hr with _; exact (Option.some.inj hr) ▸ le_sup_left)

/-- Characterization of partial addition in `BooleanAlgebra.toEffectAlgebra`. -/
theorem padd_toEffectAlgebra_eq_some_iff {B : Type*} [_root_.BooleanAlgebra B] {a b s : B} :
    @EffectAlgebra.padd B (toEffectAlgebra B) a b = some s ↔ Disjoint a b ∧ a ⊔ b = s := by
  classical
  change (if Disjoint a b then some (a ⊔ b) else none) = some s ↔ Disjoint a b ∧ a ⊔ b = s
  split_ifs with h <;> [exact ⟨fun hs ↦ ⟨h, Option.some.inj hs⟩, fun ⟨_, hs⟩ ↦ congrArg some hs⟩;
    exact ⟨fun hs ↦ (by cases hs), fun ⟨h', _⟩ ↦ absurd h' h⟩]

/-- Orthogonality in `BooleanAlgebra.toEffectAlgebra` coincides with `Disjoint`. -/
theorem orthogonal_toEffectAlgebra_iff {B : Type*} [_root_.BooleanAlgebra B] {a b : B} :
    @EffectAlgebra.Orthogonal B (toEffectAlgebra B) a b ↔ Disjoint a b := by
  rw [@EffectAlgebra.orthogonal_iff_exists B (toEffectAlgebra B)]
  simp only [padd_toEffectAlgebra_eq_some_iff]
  exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨a ⊔ b, h, rfl⟩⟩

/-- Every element of `BooleanAlgebra.toEffectAlgebra` is sharp. -/
theorem isSharp_toEffectAlgebra {B : Type*} [_root_.BooleanAlgebra B] (a : B) :
    @EffectAlgebra.IsSharp B (toEffectAlgebra B) a := by
  rw [@EffectAlgebra.isSharp_iff B (toEffectAlgebra B)]; intro z hza hzac
  have hcomp : @EffectAlgebra.orthCompl B (toEffectAlgebra B) a = aᶜ := by
    refine (@EffectAlgebra.eq_orthCompl_of_padd_eq_one B (toEffectAlgebra B) a aᶜ ?_).symm
    change @EffectAlgebra.padd B (toEffectAlgebra B) a aᶜ = some (⊤ : B)
    rw [padd_toEffectAlgebra_eq_some_iff]; exact ⟨disjoint_compl_right, sup_compl_eq_top⟩
  rw [hcomp] at hzac; change z ≤ a at hza; change z ≤ aᶜ at hzac; change z = ⊥
  exact le_bot_iff.mp ((le_inf hza hzac).trans inf_compl_eq_bot.le)

/-- Every Boolean algebra forms a homogeneous effect algebra. -/
theorem isHomogeneous_toEffectAlgebra (B : Type*) [_root_.BooleanAlgebra B] :
    @EffectAlgebra.IsHomogeneous B (toEffectAlgebra B) :=
  @EffectAlgebra.IsHomogeneous.of_isSharp B (toEffectAlgebra B) isSharp_toEffectAlgebra

end Bridge

end BooleanAlgebra

namespace OrthomodularPoset

section Bridge

private lemma isLUB_choose {P : Type*} [PaperLib.OrthomodularPoset P] {x y : P} (h : x ≤ yᶜ) :
    IsLUB {x, y} (PaperLib.OrthomodularPoset.exists_sup_of_le_compl h).choose :=
  (PaperLib.OrthomodularPoset.exists_sup_of_le_compl h).choose_spec

/-- Every orthomodular poset forms an effect algebra with `0 = ⊥`, `1 = ⊤`, and partial addition
given by the orthogonal join restricted to `Orthoposet.Orthogonal` pairs. Kept as a `def` rather
than a global instance to avoid typeclass diamonds. -/
@[expose, instance_reducible]
noncomputable def toEffectAlgebra (P : Type*) [PaperLib.OrthomodularPoset P] : EffectAlgebra P :=
  EffectAlgebra.ofPartialOrder (⊥ : P) (⊤ : P)
    (fun a b ↦ @dite (Option P) (a ≤ bᶜ) (Classical.propDecidable _)
      (fun h ↦ some (PaperLib.OrthomodularPoset.exists_sup_of_le_compl h).choose) (fun _ ↦ none))
    (fun a b ↦ by
      classical
      by_cases h : a ≤ bᶜ
      · have h' : b ≤ aᶜ := Orthoposet.le_compl_iff_le_compl.mp h; simp only [h, h', ↓reduceDIte]
        exact congrArg some ((isLUB_choose h).unique
          (by simpa only [Set.pair_comm] using isLUB_choose h'))
      · have h' : ¬ b ≤ aᶜ := fun hb ↦ h (Orthoposet.le_compl_iff_le_compl.mp hb)
        simp only [h, h', ↓reduceDIte])
    (fun {p q r qr s} hqr hpqr ↦ by
      classical
      split_ifs at hqr with hqr_o; obtain rfl := Option.some.inj hqr
      split_ifs at hpqr with hp_o; obtain rfl := Option.some.inj hpqr
      have hq_le := (isLUB_choose hqr_o).1 (Set.mem_insert q {r})
      have hr_le := (isLUB_choose hqr_o).1 (Set.mem_insert_of_mem q rfl)
      have hpq_o : p ≤ qᶜ := hp_o.trans (Orthoposet.compl_anti hq_le)
      let pq := (PaperLib.OrthomodularPoset.exists_sup_of_le_compl hpq_o).choose
      have hpqr_o : pq ≤ rᶜ := (isLUB_choose hpq_o).2 fun z hz ↦ by
        rcases Set.mem_insert_iff.mp hz with hzp | hzr <;>
          [exact hzp ▸ hp_o.trans (Orthoposet.compl_anti hr_le);
           exact (Set.mem_singleton_iff.mp hzr).symm ▸ hqr_o]
      refine ⟨pq, by simp only [hpq_o, ↓reduceDIte]; rfl, ?_⟩
      simp only [hpqr_o, ↓reduceDIte]; congr 1; refine le_antisymm ?_ ?_
      · refine (isLUB_choose hpqr_o).2 fun z hz ↦ ?_
        rcases Set.mem_insert_iff.mp hz with hzp | hzr
        · refine hzp ▸ (isLUB_choose hpq_o).2 fun w hw ↦ ?_
          rcases Set.mem_insert_iff.mp hw with hwp | hwq <;>
            [exact hwp ▸ (isLUB_choose hp_o).1 (Set.mem_insert p _);
             exact (Set.mem_singleton_iff.mp hwq).symm ▸
               hq_le.trans ((isLUB_choose hp_o).1 (Set.mem_insert_of_mem p rfl))]
        · exact (Set.mem_singleton_iff.mp hzr).symm ▸
            hr_le.trans ((isLUB_choose hp_o).1 (Set.mem_insert_of_mem p rfl))
      · refine (isLUB_choose hp_o).2 fun z hz ↦ ?_
        rcases Set.mem_insert_iff.mp hz with hzp | hzr
        · exact hzp ▸ ((isLUB_choose hpq_o).1 (Set.mem_insert p {q})).trans
            ((isLUB_choose hpqr_o).1 (Set.mem_insert pq {r}))
        · refine (Set.mem_singleton_iff.mp hzr).symm ▸ (isLUB_choose hqr_o).2 fun w hw ↦ ?_
          rcases Set.mem_insert_iff.mp hw with hwq | hwr <;>
            [exact hwq ▸ ((isLUB_choose hpq_o).1 (Set.mem_insert_of_mem p rfl)).trans
               ((isLUB_choose hpqr_o).1 (Set.mem_insert pq {r}));
             exact (Set.mem_singleton_iff.mp hwr).symm ▸
               (isLUB_choose hpqr_o).1 (Set.mem_insert_of_mem pq rfl)])
    (fun p ↦ by
      classical
      have hp : p ≤ pᶜᶜ := by rw [Orthoposet.compl_compl]
      refine ⟨pᶜ, ?_, fun q hq ↦ ?_⟩
      · simp only [hp, ↓reduceDIte]
        exact congrArg some ((isLUB_choose hp).unique (Orthoposet.isLUB_compl p))
      · dsimp only at hq; split_ifs at hq with hpq
        have hlub_top : IsLUB {p, q} (⊤ : P) := Option.some.inj hq ▸ isLUB_choose hpq
        obtain ⟨z, hz_glb, hz_lub⟩ :=
          PaperLib.OrthomodularPoset.orthomodular (Orthoposet.le_compl_iff_le_compl.mp hpq)
        have hglb_bot : IsGLB {pᶜ, qᶜ} (⊥ : P) := by
          have := (Orthoposet.isGLB_compl_pair_iff (x := p) (y := q) (z := ⊤)).mpr hlub_top
          rwa [Orthoposet.compl_top] at this
        rw [hz_glb.unique hglb_bot] at hz_lub
        have hq_lub : IsLUB {q, (⊥ : P)} q := ⟨fun w hw ↦ by
          rcases Set.mem_insert_iff.mp hw with h1 | h2 <;>
            [exact h1.le; exact (Set.mem_singleton_iff.mp h2).symm ▸ bot_le],
          fun _ hb ↦ hb (Set.mem_insert q {⊥})⟩
        exact hq_lub.unique hz_lub)
    (fun {p} hp ↦ by
      classical
      split_ifs at hp with h <;> [rwa [top_le_iff, Orthoposet.compl_eq_top] at h; cases hp])
    (fun {p q} ↦ by
      classical
      refine ⟨fun hpq ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
      · obtain ⟨r, hr_glb, hr_lub⟩ := PaperLib.OrthomodularPoset.orthomodular hpq
        have hpr : p ≤ rᶜ :=
          Orthoposet.le_compl_iff_le_compl.mp (hr_glb.1 (Set.mem_insert_of_mem q rfl))
        exact ⟨r, by
          simp only [hpr, ↓reduceDIte]; exact congrArg some ((isLUB_choose hpr).unique hr_lub)⟩
      · split_ifs at hr with hpr
        exact (Option.some.inj hr) ▸ (isLUB_choose hpr).1 (Set.mem_insert p {r}))

/-- Characterization of partial addition in `OrthomodularPoset.toEffectAlgebra`. -/
theorem padd_toEffectAlgebra_eq_some_iff {P : Type*} [PaperLib.OrthomodularPoset P] {a b s : P} :
    @EffectAlgebra.padd P (toEffectAlgebra P) a b = some s ↔
      Orthoposet.Orthogonal a b ∧ IsLUB {a, b} s := by
  classical
  change (if h : a ≤ bᶜ then some (PaperLib.OrthomodularPoset.exists_sup_of_le_compl h).choose
    else none) = some s ↔ Orthoposet.Orthogonal a b ∧ IsLUB {a, b} s
  rw [Orthoposet.orthogonal_iff]
  split_ifs with h <;> [exact ⟨fun hs ↦ ⟨h, Option.some.inj hs ▸ isLUB_choose h⟩,
      fun ⟨_, hs⟩ ↦ congrArg some ((isLUB_choose h).unique hs)⟩;
    exact ⟨fun hs ↦ (by cases hs), fun ⟨h', _⟩ ↦ absurd h' h⟩]

/-- Orthogonality in `OrthomodularPoset.toEffectAlgebra` coincides with `Orthoposet.Orthogonal`. -/
theorem orthogonal_toEffectAlgebra_iff {P : Type*} [PaperLib.OrthomodularPoset P] {a b : P} :
    @EffectAlgebra.Orthogonal P (toEffectAlgebra P) a b ↔ Orthoposet.Orthogonal a b := by
  rw [@EffectAlgebra.orthogonal_iff_exists P (toEffectAlgebra P)]
  simp only [padd_toEffectAlgebra_eq_some_iff]
  exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨_, h, isLUB_choose ((Orthoposet.orthogonal_iff a b).mp h)⟩⟩

/-- Orthosupplementation in `OrthomodularPoset.toEffectAlgebra` coincides with `Compl.compl`. -/
theorem orthCompl_toEffectAlgebra {P : Type*} [PaperLib.OrthomodularPoset P] (a : P) :
    @EffectAlgebra.orthCompl P (toEffectAlgebra P) a = aᶜ := by
  refine (@EffectAlgebra.eq_orthCompl_of_padd_eq_one P (toEffectAlgebra P) a aᶜ ?_).symm
  change @EffectAlgebra.padd P (toEffectAlgebra P) a aᶜ = some (⊤ : P)
  rw [padd_toEffectAlgebra_eq_some_iff]
  exact ⟨by rw [Orthoposet.orthogonal_iff, Orthoposet.compl_compl], Orthoposet.isLUB_compl a⟩

/-- Every element of `OrthomodularPoset.toEffectAlgebra` is sharp. -/
theorem isSharp_toEffectAlgebra {P : Type*} [PaperLib.OrthomodularPoset P] (a : P) :
    @EffectAlgebra.IsSharp P (toEffectAlgebra P) a := by
  rw [@EffectAlgebra.isSharp_iff P (toEffectAlgebra P)]; intro z hza hzac
  rw [orthCompl_toEffectAlgebra] at hzac; change z ≤ a at hza; change z ≤ aᶜ at hzac; change z = ⊥
  exact le_bot_iff.mp ((Orthoposet.isGLB_compl a).2 fun w hw ↦ by
    rcases Set.mem_insert_iff.mp hw with h1 | h2 <;>
      [exact h1 ▸ hza; exact (Set.mem_singleton_iff.mp h2).symm ▸ hzac])

/-- Every orthomodular poset forms a homogeneous effect algebra. -/
theorem isHomogeneous_toEffectAlgebra (P : Type*) [PaperLib.OrthomodularPoset P] :
    @EffectAlgebra.IsHomogeneous P (toEffectAlgebra P) :=
  @EffectAlgebra.IsHomogeneous.of_isSharp P (toEffectAlgebra P) isSharp_toEffectAlgebra

end Bridge

end OrthomodularPoset

namespace ComplOrthomodularLattice

/-- Every orthomodular lattice forms an effect algebra with `0 = ⊥`, `1 = ⊤`, and partial addition
`padd a b := if a ≤ bᶜ then some (a ⊔ b) else none`. Kept as a `def` rather than a global
instance to avoid typeclass diamonds. -/
@[expose, instance_reducible]
noncomputable def toEffectAlgebra (L : Type*) [_root_.ComplOrthomodularLattice L] :
    EffectAlgebra L :=
  EffectAlgebra.ofPartialOrder (⊥ : L) (⊤ : L)
    (fun a b ↦ @ite (Option L) (a ≤ bᶜ) (Classical.propDecidable _) (some (a ⊔ b)) none)
    (fun a b ↦ by
      classical
      by_cases h : a ≤ bᶜ
      · simp only [h, Ortholattice.le_compl_iff_le_compl.mp h, ↓reduceIte, sup_comm]
      · have h' : ¬ b ≤ aᶜ := fun hb ↦ h (Ortholattice.le_compl_iff_le_compl.mp hb)
        simp only [h, h', ↓reduceIte])
    (fun {p q r qr s} hqr hpqr ↦ by
      classical
      split_ifs at hqr with hqr_o; obtain rfl := Option.some.inj hqr
      split_ifs at hpqr with hp_o; obtain rfl := Option.some.inj hpqr
      have hpq_o : p ≤ qᶜ := hp_o.trans (Ortholattice.compl_anti le_sup_left)
      have hpqr_o : p ⊔ q ≤ rᶜ := sup_le (hp_o.trans (Ortholattice.compl_anti le_sup_right)) hqr_o
      exact ⟨p ⊔ q, by simp only [hpq_o, ↓reduceIte], by simp only [hpqr_o, ↓reduceIte, sup_assoc]⟩)
    (fun p ↦ by
      classical
      have hpp : p ≤ pᶜᶜ := by rw [Ortholattice.compl_compl]
      refine ⟨pᶜ, by simp only [hpp, ↓reduceIte, Ortholattice.sup_compl_eq_top], fun q hq ↦ ?_⟩
      dsimp only at hq; split_ifs at hq with hpq
      have hinf : pᶜ ⊓ qᶜ = ⊥ := by
        rw [← Ortholattice.compl_sup, Option.some.inj hq, Ortholattice.compl_top]
      simpa [hinf] using
        (_root_.ComplOrthomodularLattice.orthomodular
          (Ortholattice.le_compl_iff_le_compl.mp hpq)).symm)
    (fun {p} hp ↦ by
      classical
      split_ifs at hp with h <;> [exact Ortholattice.compl_eq_top.mp (top_le_iff.mp h); cases hp])
    (fun {p q} ↦ by
      classical
      refine ⟨fun hpq ↦ ⟨q ⊓ pᶜ, ?_⟩, fun ⟨r, hr⟩ ↦ ?_⟩
      · have hle : p ≤ (q ⊓ pᶜ)ᶜ := by
          rw [Ortholattice.compl_inf, Ortholattice.compl_compl]; exact le_sup_right
        simp only [hle, ↓reduceIte]
        exact congrArg some (_root_.ComplOrthomodularLattice.orthomodular hpq).symm
      · split_ifs at hr with _; exact (Option.some.inj hr) ▸ le_sup_left)

/-- `ComplOrthomodularLattice.toEffectAlgebra L` coincides with
`OrthomodularPoset.toEffectAlgebra L`. -/
theorem toEffectAlgebra_eq_orthomodularPoset (L : Type*) [_root_.ComplOrthomodularLattice L] :
    toEffectAlgebra L = OrthomodularPoset.toEffectAlgebra L := by
  refine EffectAlgebra.ext_inst rfl rfl fun x y ↦ ?_
  classical
  rw [EffectAlgebra.option_eq_iff_some]; intro s
  change (if x ≤ yᶜ then some (x ⊔ y) else none) = some s ↔ _
  rw [OrthomodularPoset.padd_toEffectAlgebra_eq_some_iff, Orthoposet.orthogonal_iff]
  split_ifs with h <;> [exact ⟨fun hs ↦ ⟨h, (Option.some.inj hs).symm ▸ isLUB_pair⟩,
      fun ⟨_, hs⟩ ↦ congrArg some (isLUB_pair.unique hs)⟩;
    exact ⟨fun hs ↦ (by cases hs), fun ⟨h', _⟩ ↦ absurd h' h⟩]

end ComplOrthomodularLattice

namespace BooleanAlgebra

/-- On any Boolean algebra, `BooleanAlgebra.toEffectAlgebra` coincides with
`ComplOrthomodularLattice.toEffectAlgebra`. -/
theorem toEffectAlgebra_eq_complOrthomodularLattice (B : Type*) [_root_.BooleanAlgebra B] :
    toEffectAlgebra B = ComplOrthomodularLattice.toEffectAlgebra B := by
  refine EffectAlgebra.ext_inst rfl rfl fun x y ↦ ?_
  classical
  change (if Disjoint x y then some (x ⊔ y) else none) = if x ≤ yᶜ then some (x ⊔ y) else none
  have h : Disjoint x y ↔ x ≤ yᶜ := by
    simpa only [compl_compl] using (disjoint_compl_right_iff (x := x) (y := yᶜ))
  simp only [h]

end BooleanAlgebra

namespace MVAlgebra

section Bridge

open _root_.MVAlgebra

private lemma mvMul_eq_zero_iff_mvLe_mvNeg {A : Type*} [_root_.MVAlgebra A] {x y : A} :
    mvMul x y = mvZero ↔ mvLe x (mvNeg y) := by
  rw [mvMul_def, mvLe_def]
  exact ⟨fun h ↦ by have h1 := congrArg mvNeg h; rwa [mvNeg_neg, ← mvOne_def] at h1,
    fun h ↦ by rw [h, ← mvNeg_one]⟩

private lemma mvAdd_mvSub_eq_mvSup {A : Type*} [_root_.MVAlgebra A] (c q : A) :
    mvAdd (mvSub c q) q = mvSup c q := by rw [mvSub_def, mvMul_def, mvNeg_neg, mvSup_def]

private lemma mvNeg_mvAdd_eq_mvSub {A : Type*} [_root_.MVAlgebra A] (q r : A) :
    mvNeg (mvAdd q r) = mvSub (mvNeg r) q := by
  rw [mvSub_def, mvMul_def, mvNeg_neg, mvNeg_neg, mvAdd_comm r q]

private lemma mvMul_le_right {A : Type*} [_root_.MVAlgebra A] (x y : A) : mvLe (mvMul x y) y := by
  simpa only [one_mvMul] using mvMul_mono (mvLe_one x) (mvLe_refl y)

private lemma mvLe_mvAdd_left {A : Type*} [_root_.MVAlgebra A] (x y : A) : mvLe x (mvAdd x y) := by
  rw [mvLe_def, ← mvAdd_assoc, mvNeg_mvAdd_self, mvOne_mvAdd]

private lemma mvLe_mvSub_iff_mvLe_mvAdd {A : Type*} [_root_.MVAlgebra A] {u u₁ u₂ : A} :
    mvLe (mvSub u u₁) u₂ ↔ mvLe u (mvAdd u₁ u₂) := by
  rw [← mvNeg_mvLe_mvNeg_iff, mvSub_def, mvMul_def, mvNeg_neg, mvNeg_neg,
    mvLe_def, mvNeg_neg, mvAdd_comm u₂ _, mvAdd_assoc, mvAdd_comm u₁ u₂, mvAdd_comm (mvNeg u) _,
    mvLe_def, mvAdd_comm (mvAdd u₂ u₁) (mvNeg u)]

private lemma mvSub_mvInf_self_left {A : Type*} [_root_.MVAlgebra A] (u u₁ : A) :
    mvSub u (mvInf u u₁) = mvSub u u₁ := by
  rw [mvSub_def, mvInf_def, mvNeg_neg, mvMul_mvSup, ← mvSub_def, ← mvSub_def, mvSub_self,
    mvSup_eq_right_of_mvLe (zero_mvLe _)]

/-- Every Chang MV-algebra forms an effect algebra with `0 = mvZero`, `1 = mvOne`, `≤ = mvLe`,
and partial addition `padd x y := if mvMul x y = mvZero then some (mvAdd x y) else none`. Kept as a
`def` rather than a global instance to avoid typeclass diamonds. -/
@[expose, instance_reducible]
noncomputable def toEffectAlgebra (A : Type*) [_root_.MVAlgebra A] : EffectAlgebra A :=
  let _ : PartialOrder A :=
    { le := mvLe, le_refl := mvLe_refl, le_trans := fun _ _ _ ↦ mvLe_trans,
      le_antisymm := fun _ _ ↦ mvLe_antisymm }
  EffectAlgebra.ofPartialOrder (mvZero : A) (mvOne : A)
    (fun x y ↦ @ite (Option A) (mvMul x y = mvZero) (Classical.propDecidable _) (some (mvAdd x y))
      none)
    (fun x y ↦ by rw [mvMul_comm, mvAdd_comm])
    (fun {p q r qr s} hqr hpqr ↦ by
      classical
      split_ifs at hqr with hqr_z; obtain rfl := Option.some.inj hqr
      split_ifs at hpqr with hp_z; obtain rfl := Option.some.inj hpqr
      have hpq_z : mvMul p q = mvZero := mvMul_eq_zero_iff_mvLe_mvNeg.mpr
        (mvLe_trans (mvMul_eq_zero_iff_mvLe_mvNeg.mp hp_z)
          (mvNeg_mvLe_mvNeg_iff.mpr (mvLe_mvAdd_left q r)))
      have hpqr_z : mvMul (mvAdd p q) r = mvZero := by
        have hqnr : mvLe q (mvNeg r) := mvMul_eq_zero_iff_mvLe_mvNeg.mp hqr_z
        have hp_sub : mvLe p (mvSub (mvNeg r) q) := by
          rw [← mvNeg_mvAdd_eq_mvSub]; exact mvMul_eq_zero_iff_mvLe_mvNeg.mp hp_z
        have hle := mvAdd_mono hp_sub (mvLe_refl q)
        rw [mvAdd_mvSub_eq_mvSup, mvSup_comm, mvSup_eq_right_of_mvLe hqnr] at hle
        exact mvMul_eq_zero_iff_mvLe_mvNeg.mpr hle
      exact ⟨mvAdd p q, by simp only [hpq_z, ↓reduceIte],
        by simp only [hpqr_z, ↓reduceIte, mvAdd_assoc]⟩)
    (fun p ↦ by
      classical
      have hmul : mvMul p (mvNeg p) = mvZero := by
        rw [mvMul_def, mvNeg_neg, mvNeg_mvAdd_self, mvNeg_one]
      refine ⟨mvNeg p, by simp only [hmul, ↓reduceIte, mvAdd_mvNeg_self], fun q hq ↦ ?_⟩
      dsimp only at hq; split_ifs at hq with hmul
      exact mvLe_antisymm (mvMul_eq_zero_iff_mvLe_mvNeg.mp (by rw [mvMul_comm]; exact hmul))
        (by rw [mvLe_def, mvNeg_neg]; exact Option.some.inj hq))
    (fun {p} hp ↦ by
      classical
      split_ifs at hp with h <;> [exact (one_mvMul p).symm.trans h; cases hp])
    (fun {p q} ↦ by
      classical
      refine ⟨fun hpq ↦ ⟨mvSub q p, ?_⟩, fun ⟨r, hr⟩ ↦ ?_⟩
      · have hmul : mvMul p (mvSub q p) = mvZero := by
          refine mvMul_eq_zero_iff_mvLe_mvNeg.mpr ?_; rw [← mvNeg_mvLe_mvNeg_iff, mvNeg_neg]
          simpa [mvSub_def, mvMul_comm] using mvMul_le_right q (mvNeg p)
        have hadd : mvAdd p (mvSub q p) = q := by
          rw [mvAdd_comm, mvAdd_mvSub_eq_mvSup, mvSup_comm]; exact mvSup_eq_right_of_mvLe hpq
        simp only [hmul, ↓reduceIte, hadd]
      · split_ifs at hr with _; exact (Option.some.inj hr) ▸ mvLe_mvAdd_left p r)

/-- Characterization of partial addition in `MVAlgebra.toEffectAlgebra`. -/
theorem padd_toEffectAlgebra_eq_some_iff {A : Type*} [_root_.MVAlgebra A] {x y s : A} :
    @EffectAlgebra.padd A (toEffectAlgebra A) x y = some s ↔
      mvMul x y = mvZero ∧ mvAdd x y = s := by
  classical
  change (if mvMul x y = mvZero then some (mvAdd x y) else none) = some s ↔
    mvMul x y = mvZero ∧ mvAdd x y = s
  split_ifs with h <;> [exact ⟨fun hs ↦ ⟨h, Option.some.inj hs⟩, fun ⟨_, hs⟩ ↦ congrArg some hs⟩;
    exact ⟨fun hs ↦ (by cases hs), fun ⟨h', _⟩ ↦ absurd h' h⟩]

/-- Orthogonality in `MVAlgebra.toEffectAlgebra` coincides with `mvMul x y = mvZero`. -/
theorem orthogonal_toEffectAlgebra_iff {A : Type*} [_root_.MVAlgebra A] {x y : A} :
    @EffectAlgebra.Orthogonal A (toEffectAlgebra A) x y ↔ mvMul x y = mvZero := by
  rw [@EffectAlgebra.orthogonal_iff_exists A (toEffectAlgebra A)]
  simp only [padd_toEffectAlgebra_eq_some_iff]
  exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨mvAdd x y, h, rfl⟩⟩

/-- Orthosupplementation in `MVAlgebra.toEffectAlgebra` coincides with `mvNeg`. -/
theorem orthCompl_toEffectAlgebra {A : Type*} [_root_.MVAlgebra A] (x : A) :
    @EffectAlgebra.orthCompl A (toEffectAlgebra A) x = mvNeg x := by
  refine (@EffectAlgebra.eq_orthCompl_of_padd_eq_one A (toEffectAlgebra A) x (mvNeg x) ?_).symm
  change @EffectAlgebra.padd A (toEffectAlgebra A) x (mvNeg x) = some (mvOne : A)
  rw [padd_toEffectAlgebra_eq_some_iff]
  exact ⟨by rw [mvMul_def, mvNeg_neg, mvNeg_mvAdd_self, mvNeg_one], mvAdd_mvNeg_self x⟩

/-- Every MV-algebra satisfies the Riesz decomposition property in `MVAlgebra.toEffectAlgebra`. -/
theorem riesz_decomposition_toEffectAlgebra {A : Type*} [_root_.MVAlgebra A] {u u₁ u₂ : A}
    (hu : mvLe u (mvAdd u₁ u₂)) :
    ∃ v₁ v₂ : A, @EffectAlgebra.padd A (toEffectAlgebra A) v₁ v₂ = some u ∧
      mvLe v₁ u₁ ∧ mvLe v₂ u₂ := by
  let v₁ : A := mvInf u u₁; let v₂ : A := mvSub u v₁
  have hv2_le : mvLe v₂ u₂ := by
    dsimp [v₂, v₁]; rw [mvSub_mvInf_self_left]; exact mvLe_mvSub_iff_mvLe_mvAdd.mpr hu
  have hmul : mvMul v₁ v₂ = mvZero := by
    refine mvMul_eq_zero_iff_mvLe_mvNeg.mpr ?_; rw [← mvNeg_mvLe_mvNeg_iff, mvNeg_neg]
    simpa [v₂, mvSub_def, mvMul_comm] using mvMul_le_right u (mvNeg v₁)
  have hadd : mvAdd v₁ v₂ = u := by
    dsimp [v₂]; rw [mvAdd_comm, mvAdd_mvSub_eq_mvSup, mvSup_comm]
    exact mvSup_eq_right_of_mvLe (mvInf_le_left u u₁)
  exact ⟨v₁, v₂, padd_toEffectAlgebra_eq_some_iff.mpr ⟨hmul, hadd⟩, mvInf_le_right u u₁, hv2_le⟩

/-- Every Chang MV-algebra forms a homogeneous effect algebra. -/
theorem isHomogeneous_toEffectAlgebra (A : Type*) [_root_.MVAlgebra A] :
    @EffectAlgebra.IsHomogeneous A (toEffectAlgebra A) := by
  rw [@EffectAlgebra.isHomogeneous_iff_padd A (toEffectAlgebra A)]
  intro u u₁ u₂ s hs hus _; obtain ⟨_, hadd⟩ := padd_toEffectAlgebra_eq_some_iff.mp hs; subst hadd
  change mvLe u (mvAdd u₁ u₂) at hus; exact riesz_decomposition_toEffectAlgebra hus

end Bridge

end MVAlgebra

namespace unitInterval

section Bridge

open _root_.unitInterval

/-- The real unit interval `[0, 1]` forms an effect algebra with `0`, `1`, usual order `≤`, and
partial addition `padd x y := if x.1 + y.1 ≤ 1 then some ⟨x.1 + y.1, ...⟩ else none`. Kept as a
`def` rather than a global instance to avoid diamonds with `MVAlgebra.toEffectAlgebra`. -/
@[expose, instance_reducible]
noncomputable def toEffectAlgebra : EffectAlgebra _root_.unitInterval where
  toPartialOrder := Subtype.partialOrder _; toZero := inferInstance; toOne := inferInstance
  padd x y := @dite (Option _root_.unitInterval) ((x : ℝ) + y ≤ 1) (Classical.propDecidable _)
    (fun h ↦ some ⟨(x : ℝ) + y, add_nonneg x.property.1 y.property.1, h⟩) (fun _ ↦ none)
  padd_comm x y := by
    classical
    by_cases h : (x : ℝ) + y ≤ 1
    · have h' : (y : ℝ) + x ≤ 1 := by linarith
      simp only [h, h', ↓reduceDIte]; exact congrArg some (Subtype.ext (add_comm (x : ℝ) y))
    · have h' : ¬ (y : ℝ) + x ≤ 1 := fun hy ↦ h (by linarith); simp only [h, h', ↓reduceDIte]
  padd_assoc := EffectAlgebra.padd_assoc_of
    (fun x y ↦ @dite (Option _root_.unitInterval) ((x : ℝ) + y ≤ 1) (Classical.propDecidable _)
      (fun h ↦ some ⟨(x : ℝ) + y, add_nonneg x.property.1 y.property.1, h⟩) (fun _ ↦ none))
    (fun x y ↦ by
      classical
      by_cases h : (x : ℝ) + y ≤ 1
      · have h' : (y : ℝ) + x ≤ 1 := by linarith
        simp only [h, h', ↓reduceDIte]; exact congrArg some (Subtype.ext (add_comm (x : ℝ) y))
      · have h' : ¬ (y : ℝ) + x ≤ 1 := fun hy ↦ h (by linarith); simp only [h, h', ↓reduceDIte])
    fun {p q r qr s} hqr hpqr ↦ by
      classical
      by_cases hqr_le : (q : ℝ) + r ≤ 1
      · simp only [hqr_le, ↓reduceDIte] at hqr; obtain rfl := Option.some.inj hqr
        by_cases hp_le : (p : ℝ) + ((q : ℝ) + r) ≤ 1
        · simp only [hp_le, ↓reduceDIte] at hpqr; obtain rfl := Option.some.inj hpqr
          have hpq_le : (p : ℝ) + q ≤ 1 := by linarith [r.property.1]
          have hpqr_le : (p : ℝ) + q + r ≤ 1 := by linarith
          refine ⟨⟨(p : ℝ) + q, add_nonneg p.property.1 q.property.1, hpq_le⟩,
            by simp only [hpq_le, ↓reduceDIte], ?_⟩
          simp only [hpqr_le, ↓reduceDIte]
          exact congrArg some (Subtype.ext (add_assoc (p : ℝ) q r))
        · simp only [hp_le, ↓reduceDIte] at hpqr; cases hpqr
      · simp only [hqr_le, ↓reduceDIte] at hqr; cases hqr
  existsUnique_padd_eq_one p := by
    classical
    refine ⟨σ p, ?_, fun q hq ↦ ?_⟩
    · have hp : (p : ℝ) + (σ p : ℝ) ≤ 1 := by simp only [coe_symm_eq]; linarith
      simp only [hp, ↓reduceDIte]; exact congrArg some (Subtype.ext (by simp))
    · dsimp only at hq; by_cases hpq : (p : ℝ) + q ≤ 1
      · simp only [hpq, ↓reduceDIte] at hq
        have h1 : (p : ℝ) + q = 1 := congrArg Subtype.val (Option.some.inj hq)
        exact Subtype.ext (by simp only [coe_symm_eq]; linarith)
      · simp only [hpq, ↓reduceDIte] at hq; cases hq
  eq_zero_of_padd_one {p} hp := by
    classical
    by_cases h : ((1 : _root_.unitInterval) : ℝ) + p ≤ 1
    · have hp0 := p.property.1; have h1 : ((1 : _root_.unitInterval) : ℝ) = 1 := rfl
      exact Subtype.ext (by change (p : ℝ) = 0; linarith)
    · simp only [h, ↓reduceDIte] at hp; cases hp
  le_iff_exists_padd {p q} := by
    classical
    refine ⟨fun hpq ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
    · have hpq' : (p : ℝ) ≤ q := hpq
      let r : _root_.unitInterval :=
        ⟨(q : ℝ) - p, sub_nonneg.mpr hpq', (sub_le_self _ p.property.1).trans q.property.2⟩
      have hle : (p : ℝ) + r ≤ 1 := by dsimp [r]; linarith [q.property.2]
      exact ⟨r, by
        simp only [hle, ↓reduceDIte]; exact congrArg some (Subtype.ext (by dsimp [r]; linarith))⟩
    · by_cases hpr : (p : ℝ) + r ≤ 1
      · simp only [hpr, ↓reduceDIte] at hr
        have hq : (p : ℝ) + r = q := congrArg Subtype.val (Option.some.inj hr)
        exact Subtype.coe_le_coe.mp (by linarith [r.property.1])
      · simp only [hpr, ↓reduceDIte] at hr; cases hr

/-- Characterization of partial addition in `unitInterval.toEffectAlgebra`. -/
theorem padd_toEffectAlgebra_eq_some_iff {x y s : _root_.unitInterval} :
    @EffectAlgebra.padd _root_.unitInterval toEffectAlgebra x y = some s ↔
      (x : ℝ) + y ≤ 1 ∧ (x : ℝ) + y = s := by
  classical
  change (if h : (x : ℝ) + y ≤ 1 then
    some ⟨(x : ℝ) + y, add_nonneg x.property.1 y.property.1, h⟩ else none) = some s ↔
      (x : ℝ) + y ≤ 1 ∧ (x : ℝ) + y = s
  split_ifs with h <;> [exact ⟨fun hs ↦ ⟨h, congrArg Subtype.val (Option.some.inj hs)⟩,
      fun ⟨_, hs⟩ ↦ congrArg some (Subtype.ext hs)⟩;
    exact ⟨fun hs ↦ (by cases hs), fun ⟨h', _⟩ ↦ absurd h' h⟩]

/-- Orthosupplementation in `unitInterval.toEffectAlgebra` coincides with `unitInterval.symm`. -/
theorem orthCompl_toEffectAlgebra (x : _root_.unitInterval) :
    @EffectAlgebra.orthCompl _root_.unitInterval toEffectAlgebra x = σ x := by
  refine (@EffectAlgebra.eq_orthCompl_of_padd_eq_one _root_.unitInterval toEffectAlgebra x
    (σ x) ?_).symm
  rw [padd_toEffectAlgebra_eq_some_iff]
  exact ⟨by simp only [coe_symm_eq]; linarith,
    by simp only [coe_symm_eq]; exact add_sub_cancel (x : ℝ) 1⟩

/-- `unitInterval.toEffectAlgebra` coincides with `MVAlgebra.toEffectAlgebra` applied to
`Set.Icc (0 : ℝ) 1`. -/
theorem toEffectAlgebra_eq_mvAlgebra :
    toEffectAlgebra = @MVAlgebra.toEffectAlgebra _root_.unitInterval
      (@_root_.MVAlgebra.instMVAlgebraIcc ℝ _ _ _ 1 ⟨zero_le_one⟩) := by
  let instMV : _root_.MVAlgebra _root_.unitInterval :=
    @_root_.MVAlgebra.instMVAlgebraIcc ℝ _ _ _ 1 ⟨zero_le_one⟩
  refine EffectAlgebra.ext_inst (Subtype.ext ?_) (Subtype.ext ?_) fun x y ↦ ?_
  · change ((0 : _root_.unitInterval) : ℝ) =
      ((@_root_.MVAlgebra.mvZero _root_.unitInterval instMV : _root_.unitInterval) : ℝ)
    rw [coe_mvZero_icc]; rfl
  · change ((1 : _root_.unitInterval) : ℝ) =
      ((@_root_.MVAlgebra.mvOne _root_.unitInterval instMV : _root_.unitInterval) : ℝ)
    rw [coe_mvOne_icc, Set.Icc.coe_one]
  · rw [EffectAlgebra.option_eq_iff_some]; intro s
    rw [padd_toEffectAlgebra_eq_some_iff,
      @MVAlgebra.padd_toEffectAlgebra_eq_some_iff _root_.unitInterval instMV]
    have hmul : @_root_.MVAlgebra.mvMul _root_.unitInterval instMV x y =
        @_root_.MVAlgebra.mvZero _root_.unitInterval instMV ↔ (x : ℝ) + y ≤ 1 := by
      rw [Subtype.ext_iff, coe_mvMul_icc, coe_mvZero_icc, sup_eq_right, sub_nonpos]
    constructor
    · rintro ⟨hle, heq⟩; refine ⟨hmul.mpr hle, Subtype.ext ?_⟩
      rw [coe_mvAdd_icc, inf_eq_left.mpr hle, heq]
    · rintro ⟨hm, rfl⟩; have hle := hmul.mp hm
      exact ⟨hle, by rw [coe_mvAdd_icc, inf_eq_left.mpr hle]⟩

/-- The unit interval `[0, 1]` forms a homogeneous effect algebra. -/
theorem isHomogeneous_toEffectAlgebra :
    @EffectAlgebra.IsHomogeneous _root_.unitInterval toEffectAlgebra := by
  rw [toEffectAlgebra_eq_mvAlgebra]
  exact MVAlgebra.isHomogeneous_toEffectAlgebra _root_.unitInterval

/-- The sharp elements of the unit interval effect algebra are precisely `{0, 1}`. -/
theorem isSharp_toEffectAlgebra_iff {x : _root_.unitInterval} :
    @EffectAlgebra.IsSharp _root_.unitInterval toEffectAlgebra x ↔ x = 0 ∨ x = 1 := by
  rw [@EffectAlgebra.isSharp_iff _root_.unitInterval toEffectAlgebra]; constructor
  · intro h; by_contra h01; push Not at h01
    have hx0 : 0 < (x : ℝ) := lt_of_le_of_ne x.property.1 (Subtype.coe_ne_coe.mpr h01.1).symm
    have hx1 : (x : ℝ) < 1 := lt_of_le_of_ne x.property.2 (Subtype.coe_ne_coe.mpr h01.2)
    let z : _root_.unitInterval := ⟨min (x : ℝ) (1 - x),
      le_min x.property.1 (sub_nonneg.mpr x.property.2), (min_le_left _ _).trans x.property.2⟩
    have hz_le_xc : z ≤ @EffectAlgebra.orthCompl _root_.unitInterval toEffectAlgebra x := by
      rw [orthCompl_toEffectAlgebra]; exact Subtype.coe_le_coe.mp (min_le_right _ _)
    have hz0 := h z (Subtype.coe_le_coe.mp (min_le_left _ _)) hz_le_xc
    have hz_pos : 0 < (z : ℝ) := lt_min hx0 (sub_pos.mpr hx1)
    have h0 : (z : ℝ) = 0 := congrArg Subtype.val hz0; linarith
  · rintro (rfl | rfl)
    · exact (@EffectAlgebra.isSharp_iff _root_.unitInterval toEffectAlgebra 0).mp
        (@EffectAlgebra.isSharp_zero _root_.unitInterval toEffectAlgebra)
    · exact (@EffectAlgebra.isSharp_iff _root_.unitInterval toEffectAlgebra 1).mp
        (@EffectAlgebra.isSharp_one _root_.unitInterval toEffectAlgebra)

/-- `1 / 2` is not sharp in the unit interval effect algebra. -/
theorem not_isSharp_half_toEffectAlgebra :
    ¬ @EffectAlgebra.IsSharp _root_.unitInterval toEffectAlgebra
        ⟨1 / 2, by norm_num, by norm_num⟩ := by
  rw [isSharp_toEffectAlgebra_iff]; rintro (h | h) <;>
    [have : (1 / 2 : ℝ) = 0 := congrArg Subtype.val h;
     have : (1 / 2 : ℝ) = 1 := congrArg Subtype.val h] <;> norm_num at this

end Bridge

end unitInterval

/-! ### Non-Vacuity and Separation Witnesses -/

namespace EffectAlgebra

section Witnesses

/-- `Bool` carries a canonical finite homogeneous effect algebra structure in which every element is
sharp. -/
theorem bool_toEffectAlgebra_isHomogeneous_and_isSharp :
    let _ : EffectAlgebra Bool := BooleanAlgebra.toEffectAlgebra Bool
    IsHomogeneous Bool ∧ ∀ x : Bool, IsSharp x :=
  ⟨BooleanAlgebra.isHomogeneous_toEffectAlgebra Bool, BooleanAlgebra.isSharp_toEffectAlgebra⟩

section IntIccWitness

open scoped _root_.MVAlgebra

/-- The three-element MV-algebra `Set.Icc (0 : ℤ) 2` forms a finite homogeneous effect algebra with
a non-sharp element. -/
theorem exists_finite_isHomogeneous_not_isSharp :
    ∃ (E : Type) (_ : EffectAlgebra E) (_ : Finite E), IsHomogeneous E ∧ ∃ x : E, ¬ IsSharp x := by
  refine ⟨Set.Icc (0 : ℤ) 2, MVAlgebra.toEffectAlgebra (Set.Icc (0 : ℤ) 2), inferInstance,
    MVAlgebra.isHomogeneous_toEffectAlgebra _, ⟨1, by decide, by decide⟩, ?_⟩
  intro hsharp
  have h1c : @orthCompl (Set.Icc (0 : ℤ) 2) (MVAlgebra.toEffectAlgebra _)
      ⟨1, by decide, by decide⟩ = ⟨1, by decide, by decide⟩ := by
    rw [MVAlgebra.orthCompl_toEffectAlgebra]; ext; rw [coe_mvNeg_icc]; decide
  have hle : @LE.le (Set.Icc (0 : ℤ) 2) (MVAlgebra.toEffectAlgebra _).toPartialOrder.toLE
      ⟨1, by decide, by decide⟩ ⟨1, by decide, by decide⟩ := _root_.MVAlgebra.mvLe_refl _
  have hz := (@isSharp_iff (Set.Icc (0 : ℤ) 2) (MVAlgebra.toEffectAlgebra _)
    ⟨1, by decide, by decide⟩).mp hsharp ⟨1, by decide, by decide⟩ hle (by rw [h1c]; exact hle)
  have h0 : @OfNat.ofNat (Set.Icc (0 : ℤ) 2) 0
      (@Zero.toOfNat0 (Set.Icc (0 : ℤ) 2) (MVAlgebra.toEffectAlgebra _).toZero) =
      _root_.MVAlgebra.mvZero := rfl
  rw [h0] at hz; have h10 : (1 : ℤ) = (_root_.MVAlgebra.mvZero : Set.Icc (0 : ℤ) 2).val :=
    congrArg Subtype.val hz
  rw [coe_mvZero_icc] at h10; omega

end IntIccWitness

private inductive SixEffect : Type | zero | a | b | c | d | one deriving DecidableEq

private def sixEquivFin6 : SixEffect ≃ Fin 6 where
  toFun | .zero => 0 | .a => 1 | .b => 2 | .c => 3 | .d => 4 | .one => 5
  invFun | 0 => .zero | 1 => .a | 2 => .b | 3 => .c | 4 => .d | 5 => .one
  left_inv x := by cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

private def sixPadd : SixEffect → SixEffect → Option SixEffect
  | .zero, x => some x | x, .zero => some x
  | .a, .a => some .c | .b, .b => some .c | .a, .b => some .d | .b, .a => some .d
  | .a, .c => some .one | .c, .a => some .one | .b, .d => some .one | .d, .b => some .one
  | _, _ => none

private instance : Zero SixEffect := ⟨.zero⟩

private instance : One SixEffect := ⟨.one⟩

@[instance_reducible]
private def sixEffectAlgebra : EffectAlgebra SixEffect :=
  EffectAlgebra.ofPadd sixPadd (fun p q ↦ by cases p <;> cases q <;> rfl)
    (fun {p q r qr s} hqr hpqr ↦ by
      cases q <;> cases r <;> cases hqr <;> cases p <;> cases hpqr <;>
        first | exact ⟨.zero, rfl, rfl⟩ | exact ⟨.a, rfl, rfl⟩ | exact ⟨.b, rfl, rfl⟩ |
          exact ⟨.c, rfl, rfl⟩ | exact ⟨.d, rfl, rfl⟩ | exact ⟨.one, rfl, rfl⟩)
    (fun p ↦ by
      cases p <;> [exact ⟨.one, rfl, fun q hq ↦ by cases q <;> first | rfl | cases hq⟩;
        exact ⟨.c, rfl, fun q hq ↦ by cases q <;> first | rfl | cases hq⟩;
        exact ⟨.d, rfl, fun q hq ↦ by cases q <;> first | rfl | cases hq⟩;
        exact ⟨.a, rfl, fun q hq ↦ by cases q <;> first | rfl | cases hq⟩;
        exact ⟨.b, rfl, fun q hq ↦ by cases q <;> first | rfl | cases hq⟩;
        exact ⟨.zero, rfl, fun q hq ↦ by cases q <;> first | rfl | cases hq⟩])
    (fun {p} hp ↦ by cases p <;> first | rfl | cases hp)

/-- Existence of a six-element finite effect algebra that is not homogeneous (constructed from the
atomic tests `3 · 1_a` and `1_a + 2 · 1_b` with `2a = 2b`). -/
theorem exists_finite_not_isHomogeneous :
    ∃ (E : Type) (_ : EffectAlgebra E) (_ : Finite E), ¬ IsHomogeneous E := by
  let _ : EffectAlgebra SixEffect := sixEffectAlgebra
  refine ⟨SixEffect, sixEffectAlgebra, Finite.of_equiv (Fin 6) sixEquivFin6.symm, ?_⟩
  intro hhom
  have ha_le_c : SixEffect.a ≤ SixEffect.c :=
    le_of_padd_eq_some (rfl : padd SixEffect.a SixEffect.a = some SixEffect.c)
  have hc_eq : orthCompl SixEffect.a = SixEffect.c :=
    (eq_orthCompl_of_padd_eq_one (rfl : padd SixEffect.a SixEffect.c = some 1)).symm
  obtain ⟨v₁, v₂, hv_sum, hv1_le, hv2_le⟩ := hhom.exists_padd_eq
    (rfl : padd SixEffect.b SixEffect.b = some SixEffect.c) ha_le_c (by rw [hc_eq])
  have hle_b : ∀ v : SixEffect, v ≤ SixEffect.b → v = .zero ∨ v = .b := by
    intro v hv; obtain ⟨r, hr⟩ := exists_padd_of_le hv; change sixPadd v r = some SixEffect.b at hr
    cases v <;> cases r <;> first | exact Or.inl rfl | exact Or.inr rfl | cases hr
  rcases hle_b v₁ hv1_le with rfl | rfl <;> rcases hle_b v₂ hv2_le with rfl | rfl <;>
    cases hv_sum

end Witnesses

end EffectAlgebra

end PaperLib
