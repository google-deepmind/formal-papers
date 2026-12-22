/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Irreducible.Defs
public import Mathlib.Data.Finsupp.Basic

import Mathlib.Algebra.Group.Irreducible.Lemmas
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Data.Finsupp.Order

/-!
# Automorphisms of Free Commutative Monoids and Direct Products of $\mathbb{N}$

This module characterizes additive units, indecomposable elements, and additively irreducible
elements of finitely supported monoids $\iota \to_0 M$ and direct products $\iota \to M$. For
$\mathbb{N}$-valued spaces, it proves that the indecomposable (`AddIrreducible`) elements of the
free commutative monoid $\iota \to_0 \mathbb{N}$ and of the direct product $\iota \to \mathbb{N}$
coincide with the standard generators $\{\mathrm{single}\,i\,1 \mid i \in \iota\}$ and standard
basis vectors $\{\mathrm{Pi.single}\,i\,1 \mid i \in \iota\}$, respectively.

It establishes the canonical bijection
$((\iota \to_0 \mathbb{N}) \simeq_+ (\kappa \to_0 \mathbb{N})) \simeq (\iota \simeq \kappa)$
and group isomorphism $\mathrm{Aut}(\iota \to_0 \mathbb{N}) \simeq \mathrm{Perm}(\iota)$ for
arbitrary index types $\iota$ and $\kappa$, develops coordinate reindexing `PaperLib.Pi.domCongr`,
derives the finite-index counterparts
$((\iota \to \mathbb{N}) \simeq_+ (\kappa \to \mathbb{N})) \simeq (\iota \simeq \kappa)$ and
$\mathrm{Aut}(\iota \to \mathbb{N}) \simeq \mathrm{Perm}(\iota)$ (specializing to
$\mathrm{Aut}(\mathbb{N}^r) \simeq \mathfrak{S}_r$ at $\iota = \mathrm{Fin}\,r$), and proves
compatibility across `Finsupp.addEquivFunOnFinite`. All results are proved unconditionally under
standard Lean axioms.

## Main definitions

* `PaperLib.Finsupp.IsIndecomposable`, `PaperLib.Pi.IsIndecomposable`: predicate for nonzero
  elements admitting no nontrivial decomposition $a + b = x$.
* `PaperLib.Finsupp.indexFun`, `PaperLib.Finsupp.indexEquiv`: induced index map and bijection
  $\iota \simeq \kappa$ associated to an additive equivalence
  $(\iota \to_0 \mathbb{N}) \simeq_+ (\kappa \to_0 \mathbb{N})$.
* `PaperLib.Finsupp.addEquivEquiv`, `PaperLib.Finsupp.addAutMulEquivPerm`: canonical equivalence
  $((\iota \to_0 \mathbb{N}) \simeq_+ (\kappa \to_0 \mathbb{N})) \simeq (\iota \simeq \kappa)$
  and group isomorphism $\mathrm{Aut}(\iota \to_0 \mathbb{N}) \simeq \mathrm{Perm}(\iota)$.
* `PaperLib.Pi.domCongr`: domain reindexing additive equivalence
  $(\iota \to M) \simeq_+ (\kappa \to M)$ induced by a bijection $\sigma : \iota \simeq \kappa$.
* `PaperLib.Pi.indexFun`, `PaperLib.Pi.indexEquiv`: induced index map and bijection
  $\iota \simeq \kappa$ associated to an additive equivalence
  $(\iota \to \mathbb{N}) \simeq_+ (\kappa \to \mathbb{N})$.
* `PaperLib.Pi.addEquivEquiv`, `PaperLib.Pi.addAutEquivFinsupp`,
  `PaperLib.Pi.addAutMulEquivPerm`, `PaperLib.Pi.finNatAddEquivEquiv`,
  `PaperLib.Pi.addAutFinNatMulEquivPerm`: canonical equivalence
  $((\iota \to \mathbb{N}) \simeq_+ (\kappa \to \mathbb{N})) \simeq (\iota \simeq \kappa)$,
  conjugation isomorphism
  $\mathrm{Aut}(\iota \to \mathbb{N}) \simeq \mathrm{Aut}(\iota \to_0 \mathbb{N})$, group
  isomorphism $\mathrm{Aut}(\iota \to \mathbb{N}) \simeq \mathrm{Perm}(\iota)$ for finite
  $\iota$, and finite-rank specializations to $\mathrm{Fin}\,r \to \mathbb{N}$.

## Main results

* `PaperLib.Finsupp.isAddUnit_iff`, `PaperLib.Finsupp.subsingleton_addUnits`,
  `PaperLib.Finsupp.instSubsingletonAddUnits`: coordinatewise characterization of additive units
  in $\iota \to_0 M$ and triviality of additive units when $M$ has trivial additive units.
* `PaperLib.Finsupp.isIndecomposable_iff_addIrreducible`,
  `PaperLib.Finsupp.isIndecomposable_iff_mem_range_single_one`,
  `PaperLib.Finsupp.addIrreducible_iff_mem_range_single_one`: characterization of indecomposable and
  additively irreducible elements of $\iota \to_0 \mathbb{N}$ as standard generators.
* `PaperLib.Finsupp.domCongr_single`, `PaperLib.Finsupp.addMonoidHom_ext_single_one`,
  `PaperLib.Finsupp.domCongr_indexEquiv`, `PaperLib.Finsupp.indexEquiv_domCongr`:
  characterization of additive equivalences and automorphisms of $\iota \to_0 \mathbb{N}$.
* `PaperLib.Pi.sum_nsmul_single_one`, `PaperLib.Pi.addMonoidHom_ext_single_one`: standard basis
  decomposition and homomorphism extensionality on $\iota \to \mathbb{N}$ for finite $\iota$.
* `PaperLib.Pi.isIndecomposable_iff_addIrreducible`,
  `PaperLib.Pi.isIndecomposable_iff_mem_range_single_one`,
  `PaperLib.Pi.addIrreducible_iff_mem_range_single_one`: characterization of indecomposable and
  additively irreducible elements of $\iota \to \mathbb{N}$ as the standard basis vectors.
* `PaperLib.Pi.domCongr_indexEquiv`, `PaperLib.Pi.indexEquiv_domCongr`,
  `PaperLib.Finsupp.addEquivFunOnFinite_domCongr`,
  `PaperLib.Pi.indexEquiv_conj_addEquivFunOnFinite`,
  `PaperLib.Pi.addAutMulEquivPerm_eq_trans_finsupp`,
  `PaperLib.Pi.addAutMulEquivPerm_conj_addEquivFunOnFinite`: classification of additive
  equivalences and automorphisms of finite direct products of $\mathbb{N}$ and compatibility with
  `Finsupp` automorphisms.

## References

* L. Fuchs, *Abelian Groups*, Springer Monographs in Mathematics, Springer, Cham, 2015,
  `doi:10.1007/978-3-319-19422-6`.
* N. Bourbaki, *Algebra I. Chapters 1–3*, Springer-Verlag, Berlin, 1998, ISBN 3-540-64243-9.
* P. A. Grillet, *Commutative Semigroups*, Kluwer Academic Publishers, Dordrecht, 2001,
  `doi:10.1007/978-1-4757-3389-1`.
* E. Specker, *Additive Gruppen von Folgen ganzer Zahlen*, in *Ernst Specker Selecta*,
  Birkhäuser, Basel, 1990, `doi:10.1007/978-3-0348-9259-9_5`.
-/

public section

namespace PaperLib.Finsupp

open _root_.Finsupp (single onFinset mem_support_iff single_eq_same single_eq_of_ne
  single_ne_zero smul_single sub_add_single_one_cancel single_left_injective domCongr_apply
  equivMapDomain_single addHom_ext)

section IndecomposableUnits

/-- An element $x \in (\iota \to_0 M)$ is indecomposable if $x \neq 0$ and whenever $a + b = x$ in
$\iota \to_0 M$, either $a = 0$ or $b = 0$. -/
def IsIndecomposable {ι M : Type*} [AddZeroClass M] (x : ι →₀ M) : Prop :=
  x ≠ 0 ∧ ∀ a b : ι →₀ M, a + b = x → a = 0 ∨ b = 0

/-- Definitional characterization of `PaperLib.Finsupp.IsIndecomposable x`. -/
@[grind =]
theorem isIndecomposable_iff {ι M : Type*} [AddZeroClass M] (x : ι →₀ M) :
    IsIndecomposable x ↔ x ≠ 0 ∧ ∀ a b : ι →₀ M, a + b = x → a = 0 ∨ b = 0 :=
  Iff.rfl

/-- The zero finitely supported function $0 \in (\iota \to_0 M)$ is not indecomposable. -/
theorem not_isIndecomposable_zero (ι M : Type*) [AddZeroClass M] :
    ¬ IsIndecomposable (0 : ι →₀ M) :=
  fun h ↦ h.1 rfl

/-- Any additive equivalence $(\iota \to_0 M) \simeq_+ (\kappa \to_0 N)$ preserves
`PaperLib.Finsupp.IsIndecomposable`. -/
theorem IsIndecomposable.map_addEquiv {ι κ M N : Type*} [AddZeroClass M] [AddZeroClass N]
    {x : ι →₀ M} (hx : IsIndecomposable x) (e : (ι →₀ M) ≃+ (κ →₀ N)) :
    IsIndecomposable (e x) := by
  refine ⟨fun h0 ↦ hx.1 (e.injective (h0.trans (map_zero e).symm)), fun a b hab ↦ ?_⟩
  have hpre : e.symm a + e.symm b = x := by rw [← map_add, hab, e.symm_apply_apply]
  rcases hx.2 (e.symm a) (e.symm b) hpre with ha | hb
  · left; rw [← e.apply_symm_apply a, ha, map_zero]
  · right; rw [← e.apply_symm_apply b, hb, map_zero]

/-- Additive equivalences $(\iota \to_0 M) \simeq_+ (\kappa \to_0 N)$ preserve and reflect
`PaperLib.Finsupp.IsIndecomposable`. -/
theorem isIndecomposable_map_addEquiv_iff {ι κ M N : Type*} [AddZeroClass M] [AddZeroClass N]
    (e : (ι →₀ M) ≃+ (κ →₀ N)) (x : ι →₀ M) :
    IsIndecomposable (e x) ↔ IsIndecomposable x :=
  ⟨fun h ↦ by simpa using h.map_addEquiv e.symm, fun h ↦ h.map_addEquiv e⟩

/-- An element $x \in (\iota \to_0 M)$ of a finitely supported additive monoid is an additive unit
if and only if every coordinate $x(i) \in M$ is an additive unit. -/
theorem isAddUnit_iff {ι M : Type*} [AddMonoid M] {x : ι →₀ M} :
    IsAddUnit x ↔ ∀ i : ι, IsAddUnit (x i) := by
  constructor
  · rintro ⟨u, rfl⟩ i
    exact ⟨⟨u.val i, u.neg i, DFunLike.congr_fun u.val_neg i,
      DFunLike.congr_fun u.neg_val i⟩, rfl⟩
  · intro h
    classical
    refine ⟨⟨x, onFinset x.support (fun i ↦ (h i).addUnit.neg) fun i hi ↦ ?_,
      _root_.Finsupp.ext fun i ↦ (h i).addUnit.val_neg,
      _root_.Finsupp.ext fun i ↦ (h i).addUnit.neg_val⟩, rfl⟩
    rw [mem_support_iff]
    intro hx0
    apply hi
    have hval : (h i).addUnit.val = 0 := hx0
    have hneg := (h i).addUnit.val_neg
    rw [hval, zero_add] at hneg
    exact hneg

/-- If $0$ is the unique additive unit of $M$, then $0$ is the unique additive unit of
$\iota \to_0 M$. -/
theorem subsingleton_addUnits {ι M : Type*} [AddMonoid M] [Subsingleton (AddUnits M)] :
    Subsingleton (AddUnits (ι →₀ M)) :=
  Subsingleton.addUnits_of_isAddUnit fun _ hx ↦
    _root_.Finsupp.ext fun i ↦ (isAddUnit_iff.mp hx i).eq_zero

/-- Scoped instance witnessing `Subsingleton (AddUnits (ι →₀ M))` when
`Subsingleton (AddUnits M)` holds. -/
scoped instance instSubsingletonAddUnits {ι M : Type*} [AddMonoid M] [Subsingleton (AddUnits M)] :
    Subsingleton (AddUnits (ι →₀ M)) :=
  subsingleton_addUnits

/-- Over an additive monoid $M$ with trivial additive units, an element $x \in (\iota \to_0 M)$
satisfies `PaperLib.Finsupp.IsIndecomposable` if and only if it satisfies `AddIrreducible`. -/
theorem isIndecomposable_iff_addIrreducible {ι M : Type*} [AddMonoid M]
    [Subsingleton (AddUnits M)] (x : ι →₀ M) : IsIndecomposable x ↔ AddIrreducible x := by
  rw [isIndecomposable_iff, addIrreducible_iff, _root_.isAddUnit_iff_eq_zero]
  refine and_congr_right' ⟨fun h a b hab ↦ ?_, fun h a b hab ↦ ?_⟩
  · simpa only [_root_.isAddUnit_iff_eq_zero] using h a b hab.symm
  · simpa only [_root_.isAddUnit_iff_eq_zero] using h hab.symm

end IndecomposableUnits

section NatAutomorphisms

/-- For any index $i \in \iota$, the doubled standard generator $2 \cdot \mathrm{single}\,i\,1
\in (\iota \to_0 \mathbb{N})$ is not indecomposable. -/
theorem not_isIndecomposable_two_smul_single_one {ι : Type*} (i : ι) :
    ¬ IsIndecomposable (2 • single i (1 : ℕ)) := by
  rintro ⟨_, hdec⟩
  have hsum : single i (1 : ℕ) + single i 1 = 2 • single i 1 := (two_nsmul (single i 1)).symm
  rcases hdec (single i 1) (single i 1) hsum with h0 | h0 <;>
    exact single_ne_zero.mpr one_ne_zero h0

/-- Over any nonempty index type $\iota$, there exists a nonzero element in
$\iota \to_0 \mathbb{N}$ that is not indecomposable. -/
theorem exists_ne_zero_and_not_isIndecomposable (ι : Type*) [Nonempty ι] :
    ∃ x : ι →₀ ℕ, x ≠ 0 ∧ ¬ IsIndecomposable x := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨2 • single i₀ 1, ?_, not_isIndecomposable_two_smul_single_one i₀⟩
  rw [smul_single, smul_eq_mul]
  exact single_ne_zero.mpr (by omega)

/-- Every standard generator $\mathrm{single}\,i\,1 \in (\iota \to_0 \mathbb{N})$ is
indecomposable. -/
theorem isIndecomposable_single_one {ι : Type*} (i : ι) :
    IsIndecomposable (single i (1 : ℕ)) := by
  classical
  refine ⟨single_ne_zero.mpr one_ne_zero, fun a b hab ↦ ?_⟩
  have hi : a i + b i = 1 := by
    have h := DFunLike.congr_fun hab i
    rwa [add_apply, single_eq_same] at h
  have hj : ∀ j ≠ i, a j = 0 ∧ b j = 0 := fun j hne ↦ by
    have h := DFunLike.congr_fun hab j
    rw [add_apply, single_eq_of_ne hne] at h
    omega
  rcases (by omega : a i = 0 ∨ b i = 0) with ha0 | hb0
  · left; ext j
    by_cases hji : j = i
    · exact hji ▸ ha0
    · exact (hj j hji).1
  · right; ext j
    by_cases hji : j = i
    · exact hji ▸ hb0
    · exact (hj j hji).2

/-- Every standard generator $\mathrm{single}\,i\,1 \in (\iota \to_0 \mathbb{N})$ is additively
irreducible. -/
theorem addIrreducible_single_one {ι : Type*} (i : ι) :
    AddIrreducible (single i (1 : ℕ)) :=
  (isIndecomposable_iff_addIrreducible _).mp (isIndecomposable_single_one i)

/-- The indecomposable elements of the free commutative monoid $\iota \to_0 \mathbb{N}$ are
precisely the standard generators $\{\mathrm{single}\,i\,1 \mid i \in \iota\}$. -/
theorem isIndecomposable_iff_mem_range_single_one {ι : Type*} (x : ι →₀ ℕ) :
    IsIndecomposable x ↔ x ∈ Set.range fun i : ι ↦ single i (1 : ℕ) := by
  constructor
  · rintro ⟨hx0, hdec⟩
    have hex : ∃ i : ι, x i ≠ 0 := by
      by_contra! hall
      exact hx0 (_root_.Finsupp.ext hall)
    rcases hex with ⟨i, hxi⟩
    have hab : (x - single i 1) + single i 1 = x := sub_add_single_one_cancel hxi
    rcases hdec (x - single i 1) (single i 1) hab with ha | hb
    · rw [ha, zero_add] at hab
      exact ⟨i, hab⟩
    · exact absurd hb (single_ne_zero.mpr one_ne_zero)
  · rintro ⟨i, rfl⟩
    exact isIndecomposable_single_one i

/-- The additively irreducible elements of $\iota \to_0 \mathbb{N}$ are precisely the standard
generators $\{\mathrm{single}\,i\,1 \mid i \in \iota\}$. -/
theorem addIrreducible_iff_mem_range_single_one {ι : Type*} (x : ι →₀ ℕ) :
    AddIrreducible x ↔ x ∈ Set.range fun i : ι ↦ single i (1 : ℕ) :=
  (isIndecomposable_iff_addIrreducible x).symm.trans (isIndecomposable_iff_mem_range_single_one x)

/-- Every additive equivalence $e : (\iota \to_0 \mathbb{N}) \simeq_+ (\kappa \to_0 \mathbb{N})$
maps $\mathrm{single}\,i\,1$ into the range of $k \mapsto \mathrm{single}\,k\,1$. -/
theorem addEquiv_single_one_mem_range {ι κ : Type*} (e : (ι →₀ ℕ) ≃+ (κ →₀ ℕ)) (i : ι) :
    e (single i 1) ∈ Set.range fun k : κ ↦ single k (1 : ℕ) :=
  (addIrreducible_iff_mem_range_single_one _).mp ((addIrreducible_single_one i).map e)

/-- The index in $\kappa$ such that an additive equivalence
$e : (\iota \to_0 \mathbb{N}) \simeq_+ (\kappa \to_0 \mathbb{N})$ sends $\mathrm{single}\,i\,1$ to
$\mathrm{single}\,(\mathrm{indexFun}\,e\,i)\,1$. -/
noncomputable def indexFun {ι κ : Type*} (e : (ι →₀ ℕ) ≃+ (κ →₀ ℕ)) (i : ι) : κ :=
  Classical.choose (addEquiv_single_one_mem_range e i)

/-- Definitional formula for `PaperLib.Finsupp.indexFun e i` via `Classical.choose`. -/
theorem indexFun_def {ι κ : Type*} (e : (ι →₀ ℕ) ≃+ (κ →₀ ℕ)) (i : ι) :
    indexFun e i = Classical.choose (addEquiv_single_one_mem_range e i) := by
  rfl

/-- Characterization of `PaperLib.Finsupp.indexFun`:
$\mathrm{single}\,(\mathrm{indexFun}\,e\,i)\,1 = e(\mathrm{single}\,i\,1)$. -/
theorem single_indexFun {ι κ : Type*} (e : (ι →₀ ℕ) ≃+ (κ →₀ ℕ)) (i : ι) :
    single (indexFun e i) 1 = e (single i 1) := by
  exact Classical.choose_spec (addEquiv_single_one_mem_range e i)

/-- `PaperLib.Finsupp.indexFun` on `AddEquiv.refl` is the identity on $\iota$. -/
@[simp, grind =]
theorem indexFun_refl {ι : Type*} (i : ι) : indexFun (AddEquiv.refl (ι →₀ ℕ)) i = i :=
  single_left_injective one_ne_zero (single_indexFun (AddEquiv.refl (ι →₀ ℕ)) i)

/-- `PaperLib.Finsupp.indexFun` respects composition of additive equivalences. -/
theorem indexFun_trans {ι κ μ : Type*} (e₁ : (ι →₀ ℕ) ≃+ (κ →₀ ℕ)) (e₂ : (κ →₀ ℕ) ≃+ (μ →₀ ℕ))
    (i : ι) : indexFun (e₁.trans e₂) i = indexFun e₂ (indexFun e₁ i) :=
  single_left_injective one_ne_zero <| show single _ (1 : ℕ) = single _ (1 : ℕ) by
    rw [single_indexFun, AddEquiv.trans_apply, ← single_indexFun e₁ i, ← single_indexFun]

/-- The canonical bijection $\iota \simeq \kappa$ induced by an additive equivalence
$e : (\iota \to_0 \mathbb{N}) \simeq_+ (\kappa \to_0 \mathbb{N})$. -/
noncomputable def indexEquiv {ι κ : Type*} (e : (ι →₀ ℕ) ≃+ (κ →₀ ℕ)) : ι ≃ κ where
  toFun := indexFun e
  invFun := indexFun e.symm
  left_inv i := by rw [← indexFun_trans, e.self_trans_symm, indexFun_refl]
  right_inv k := by rw [← indexFun_trans, e.symm_trans_self, indexFun_refl]

/-- Definitional formula for `PaperLib.Finsupp.indexEquiv e`. -/
theorem indexEquiv_def {ι κ : Type*} (e : (ι →₀ ℕ) ≃+ (κ →₀ ℕ)) :
    indexEquiv e =
      { toFun := indexFun e
        invFun := indexFun e.symm
        left_inv := fun i ↦ by rw [← indexFun_trans, e.self_trans_symm, indexFun_refl]
        right_inv := fun k ↦ by rw [← indexFun_trans, e.symm_trans_self, indexFun_refl] } := by
  rfl

/-- Evaluation of `PaperLib.Finsupp.indexEquiv e` at `i : ι` agrees with
`PaperLib.Finsupp.indexFun e i`. -/
theorem indexEquiv_apply {ι κ : Type*} (e : (ι →₀ ℕ) ≃+ (κ →₀ ℕ)) (i : ι) :
    indexEquiv e i = indexFun e i := by
  rfl

/-- Evaluation of `(PaperLib.Finsupp.indexEquiv e).symm` at `k : κ` agrees with
`PaperLib.Finsupp.indexFun e.symm k`. -/
theorem indexEquiv_symm_apply {ι κ : Type*} (e : (ι →₀ ℕ) ≃+ (κ →₀ ℕ)) (k : κ) :
    (indexEquiv e).symm k = indexFun e.symm k := by
  rfl

/-- Action of $e : (\iota \to_0 \mathbb{N}) \simeq_+ (\kappa \to_0 \mathbb{N})$ on a standard
generator $\mathrm{single}\,i\,1$. -/
@[simp, grind =]
theorem apply_single_one_eq_indexEquiv {ι κ : Type*} (e : (ι →₀ ℕ) ≃+ (κ →₀ ℕ)) (i : ι) :
    e (single i 1) = single (indexEquiv e i) 1 :=
  (single_indexFun e i).symm

/-- `PaperLib.Finsupp.indexEquiv` maps `AddEquiv.refl` to `Equiv.refl`. -/
@[simp, grind =]
theorem indexEquiv_refl (ι : Type*) : indexEquiv (AddEquiv.refl (ι →₀ ℕ)) = Equiv.refl ι := by
  ext i; exact indexFun_refl i

/-- `PaperLib.Finsupp.indexEquiv` respects composition of additive equivalences. -/
theorem indexEquiv_trans {ι κ μ : Type*} (e₁ : (ι →₀ ℕ) ≃+ (κ →₀ ℕ))
    (e₂ : (κ →₀ ℕ) ≃+ (μ →₀ ℕ)) :
    indexEquiv (e₁.trans e₂) = (indexEquiv e₁).trans (indexEquiv e₂) := by
  ext i; exact indexFun_trans e₁ e₂ i

/-- `PaperLib.Finsupp.indexEquiv` commutes with `AddEquiv.symm` and `Equiv.symm`. -/
@[simp, grind =]
theorem indexEquiv_symm {ι κ : Type*} (e : (ι →₀ ℕ) ≃+ (κ →₀ ℕ)) :
    indexEquiv e.symm = (indexEquiv e).symm := by
  rfl

/-- `Finsupp.domCongr` maps `Finsupp.single i m` to `Finsupp.single (σ i) m`. -/
@[grind =]
theorem domCongr_single {ι κ M : Type*} [AddCommMonoid M] (σ : ι ≃ κ) (i : ι) (m : M) :
    _root_.Finsupp.domCongr σ (single i m) = single (σ i) m := by
  rw [domCongr_apply, equivMapDomain_single]

/-- Any two additive monoid homomorphisms $(\iota \to_0 \mathbb{N}) \to_+ M$ into an additive
monoid $M$ agreeing on all standard generators $\mathrm{single}\,i\,1$ are equal. -/
theorem addMonoidHom_ext_single_one {ι M : Type*} [AddMonoid M] {f g : (ι →₀ ℕ) →+ M}
    (h : ∀ i : ι, f (single i 1) = g (single i 1)) : f = g := by
  refine addHom_ext fun i n ↦ ?_
  have hn : single i n = n • single i (1 : ℕ) := by rw [smul_single, smul_eq_mul, mul_one]
  rw [hn, map_nsmul, map_nsmul, h i]

/-- `Finsupp.domCongr` is the left inverse of `PaperLib.Finsupp.indexEquiv`. -/
@[simp, grind =]
theorem domCongr_indexEquiv {ι κ : Type*} (e : (ι →₀ ℕ) ≃+ (κ →₀ ℕ)) :
    _root_.Finsupp.domCongr (indexEquiv e) = e := by
  apply AddEquiv.toAddMonoidHom_injective
  refine addMonoidHom_ext_single_one fun i ↦ ?_
  simp only [AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, domCongr_single,
    apply_single_one_eq_indexEquiv]

/-- `PaperLib.Finsupp.indexEquiv` is the left inverse of `Finsupp.domCongr` on
$\mathbb{N}$-valued finitely supported functions. -/
@[simp, grind =]
theorem indexEquiv_domCongr {ι κ : Type*} (σ : ι ≃ κ) :
    indexEquiv (_root_.Finsupp.domCongr (M := ℕ) σ) = σ := by
  ext i
  exact single_left_injective one_ne_zero <| show single _ (1 : ℕ) = single _ (1 : ℕ) by
    rw [← apply_single_one_eq_indexEquiv, domCongr_single]

/-- Canonical bijection between additive equivalences
$(\iota \to_0 \mathbb{N}) \simeq_+ (\kappa \to_0 \mathbb{N})$ and index bijections
$\iota \simeq \kappa$. -/
noncomputable def addEquivEquiv (ι κ : Type*) :
    ((ι →₀ ℕ) ≃+ (κ →₀ ℕ)) ≃ (ι ≃ κ) where
  toFun := indexEquiv
  invFun := _root_.Finsupp.domCongr
  left_inv := domCongr_indexEquiv
  right_inv := indexEquiv_domCongr

/-- Definitional formula for `PaperLib.Finsupp.addEquivEquiv ι κ`. -/
theorem addEquivEquiv_def (ι κ : Type*) :
    addEquivEquiv ι κ =
      { toFun := indexEquiv
        invFun := _root_.Finsupp.domCongr
        left_inv := domCongr_indexEquiv
        right_inv := indexEquiv_domCongr } := by
  rfl

/-- Evaluation of `PaperLib.Finsupp.addEquivEquiv ι κ` on an additive equivalence `e`. -/
@[simp, grind =]
theorem addEquivEquiv_apply {ι κ : Type*} (e : (ι →₀ ℕ) ≃+ (κ →₀ ℕ)) :
    addEquivEquiv ι κ e = indexEquiv e := by
  rfl

/-- Evaluation of `(PaperLib.Finsupp.addEquivEquiv ι κ).symm` on an index bijection
`σ : ι ≃ κ`. -/
@[simp, grind =]
theorem addEquivEquiv_symm_apply {ι κ : Type*} (σ : ι ≃ κ) :
    (addEquivEquiv ι κ).symm σ = _root_.Finsupp.domCongr σ := by
  rfl

/-- Canonical group isomorphism $\mathrm{Aut}(\iota \to_0 \mathbb{N}) \simeq
\mathrm{Perm}(\iota)$ for any index type $\iota$. -/
noncomputable def addAutMulEquivPerm (ι : Type*) :
    Multiplicative (AddAut (ι →₀ ℕ)) ≃* Equiv.Perm ι where
  toFun e := indexEquiv e.toAdd
  invFun σ := Multiplicative.ofAdd (_root_.Finsupp.domCongr σ)
  left_inv e := congrArg Multiplicative.ofAdd (domCongr_indexEquiv e.toAdd)
  right_inv σ := indexEquiv_domCongr σ
  map_mul' e₁ e₂ := indexEquiv_trans e₂.toAdd e₁.toAdd

/-- Definitional formula for `PaperLib.Finsupp.addAutMulEquivPerm ι`. -/
theorem addAutMulEquivPerm_def (ι : Type*) :
    addAutMulEquivPerm ι =
      { toFun := fun e ↦ indexEquiv e.toAdd
        invFun := fun σ ↦ Multiplicative.ofAdd (_root_.Finsupp.domCongr σ)
        left_inv := fun e ↦ congrArg Multiplicative.ofAdd (domCongr_indexEquiv e.toAdd)
        right_inv := indexEquiv_domCongr
        map_mul' := fun e₁ e₂ ↦ indexEquiv_trans e₂.toAdd e₁.toAdd } := by
  rfl

/-- Evaluation of `PaperLib.Finsupp.addAutMulEquivPerm ι` on `e`. -/
@[simp, grind =]
theorem addAutMulEquivPerm_apply (ι : Type*) (e : Multiplicative (AddAut (ι →₀ ℕ))) :
    addAutMulEquivPerm ι e = indexEquiv e.toAdd := by
  rfl

/-- Action of an automorphism $e \in \mathrm{Aut}(\iota \to_0 \mathbb{N})$ on a standard generator
via `PaperLib.Finsupp.addAutMulEquivPerm`. -/
theorem addAutMulEquivPerm_apply_single_one (ι : Type*) (e : AddAut (ι →₀ ℕ)) (i : ι) :
    e (single i 1) = single (addAutMulEquivPerm ι (Multiplicative.ofAdd e) i) 1 :=
  apply_single_one_eq_indexEquiv e i

/-- Evaluation of `(PaperLib.Finsupp.addAutMulEquivPerm ι).symm` on a permutation
`σ : Equiv.Perm ι`. -/
@[simp, grind =]
theorem addAutMulEquivPerm_symm_apply (ι : Type*) (σ : Equiv.Perm ι) :
    ((addAutMulEquivPerm ι).symm σ).toAdd = _root_.Finsupp.domCongr σ := by
  rfl

end NatAutomorphisms

end PaperLib.Finsupp

namespace PaperLib.Pi

section DomCongrAndIndecomposable

/-- Domain reindexing additive equivalence $(\iota \to M) \simeq_+ (\kappa \to M)$ induced by a
bijection $\sigma : \iota \simeq \kappa$, sending $x \mapsto x \circ \sigma^{-1}$. -/
def domCongr {ι κ M : Type*} [Add M] (σ : ι ≃ κ) : (ι → M) ≃+ (κ → M) :=
  AddEquiv.arrowCongr σ (AddEquiv.refl M)

/-- Definitional formula for `PaperLib.Pi.domCongr σ` via `AddEquiv.arrowCongr`. -/
theorem domCongr_def {ι κ M : Type*} [Add M] (σ : ι ≃ κ) :
    domCongr (M := M) σ = AddEquiv.arrowCongr σ (AddEquiv.refl M) := by
  rfl

/-- Evaluation of `PaperLib.Pi.domCongr σ` on a function `x : ι → M` at `k : κ`. -/
@[simp, grind =]
theorem domCongr_apply {ι κ M : Type*} [Add M] (σ : ι ≃ κ) (x : ι → M) (k : κ) :
    domCongr σ x k = x (σ.symm k) := by
  rfl

/-- Evaluation of `(PaperLib.Pi.domCongr σ).symm` on a function `y : κ → M` at `i : ι`. -/
@[grind =]
theorem domCongr_symm_apply {ι κ M : Type*} [Add M] (σ : ι ≃ κ) (y : κ → M) (i : ι) :
    (domCongr (M := M) σ).symm y i = y (σ i) := by
  rfl

/-- The inverse of `PaperLib.Pi.domCongr σ` is `PaperLib.Pi.domCongr σ.symm`. -/
@[simp, grind =]
theorem domCongr_symm {ι κ M : Type*} [Add M] (σ : ι ≃ κ) :
    (domCongr (M := M) σ).symm = domCongr σ.symm := by
  ext x i
  rfl

/-- `PaperLib.Pi.domCongr` sends `Equiv.refl ι` to `AddEquiv.refl (ι → M)`. -/
@[simp, grind =]
theorem domCongr_refl (ι M : Type*) [Add M] :
    domCongr (M := M) (Equiv.refl ι) = AddEquiv.refl (ι → M) := by
  rfl

/-- `PaperLib.Pi.domCongr` respects composition of bijections (`Equiv.trans` and
`AddEquiv.trans`). -/
theorem domCongr_trans {ι κ μ M : Type*} [Add M] (σ₁ : ι ≃ κ) (σ₂ : κ ≃ μ) :
    domCongr (M := M) (σ₁.trans σ₂) = (domCongr σ₁).trans (domCongr σ₂) := by
  rfl

/-- `PaperLib.Pi.domCongr` maps `Pi.single i m` to `Pi.single (σ i) m`. -/
@[simp, grind =]
theorem domCongr_single {ι κ M : Type*} [DecidableEq ι] [DecidableEq κ] [AddZeroClass M]
    (σ : ι ≃ κ) (i : ι) (m : M) :
    domCongr σ (Pi.single i m) = Pi.single (σ i) m := by
  ext k
  simp only [domCongr_apply, Pi.single_apply, Equiv.symm_apply_eq]

/-- An element $x \in (\iota \to M)$ is indecomposable if $x \neq 0$ and whenever $a + b = x$ in
$\iota \to M$, either $a = 0$ or $b = 0$. -/
def IsIndecomposable {ι M : Type*} [AddZeroClass M] (x : ι → M) : Prop :=
  x ≠ 0 ∧ ∀ a b : ι → M, a + b = x → a = 0 ∨ b = 0

/-- Definitional characterization of `PaperLib.Pi.IsIndecomposable x`. -/
theorem isIndecomposable_iff {ι M : Type*} [AddZeroClass M] (x : ι → M) :
    IsIndecomposable x ↔ x ≠ 0 ∧ ∀ a b : ι → M, a + b = x → a = 0 ∨ b = 0 :=
  Iff.rfl

/-- The zero function $0 \in (\iota \to M)$ is not indecomposable. -/
theorem not_isIndecomposable_zero (ι M : Type*) [AddZeroClass M] :
    ¬ IsIndecomposable (0 : ι → M) :=
  fun h ↦ h.1 rfl

/-- Any additive equivalence $(\iota \to M) \simeq_+ (\kappa \to N)$ preserves
`PaperLib.Pi.IsIndecomposable`. -/
theorem IsIndecomposable.map_addEquiv {ι κ M N : Type*} [AddZeroClass M] [AddZeroClass N]
    {x : ι → M} (hx : IsIndecomposable x) (e : (ι → M) ≃+ (κ → N)) :
    IsIndecomposable (e x) := by
  refine ⟨fun h0 ↦ hx.1 (e.injective (h0.trans (map_zero e).symm)), fun a b hab ↦ ?_⟩
  have hpre : e.symm a + e.symm b = x := by rw [← map_add, hab, e.symm_apply_apply]
  rcases hx.2 (e.symm a) (e.symm b) hpre with ha | hb
  · left; rw [← e.apply_symm_apply a, ha, map_zero]
  · right; rw [← e.apply_symm_apply b, hb, map_zero]

/-- Additive equivalences $(\iota \to M) \simeq_+ (\kappa \to N)$ preserve and reflect
`PaperLib.Pi.IsIndecomposable`. -/
theorem isIndecomposable_map_addEquiv_iff {ι κ M N : Type*} [AddZeroClass M] [AddZeroClass N]
    (e : (ι → M) ≃+ (κ → N)) (x : ι → M) :
    IsIndecomposable (e x) ↔ IsIndecomposable x :=
  ⟨fun h ↦ by simpa using h.map_addEquiv e.symm, fun h ↦ h.map_addEquiv e⟩

/-- Over an additive monoid $M$ with trivial additive units, an element $x \in (\iota \to M)$
satisfies `PaperLib.Pi.IsIndecomposable` if and only if it satisfies `AddIrreducible`. -/
theorem isIndecomposable_iff_addIrreducible {ι M : Type*} [AddMonoid M]
    [Subsingleton (AddUnits M)] (x : ι → M) : IsIndecomposable x ↔ AddIrreducible x := by
  rw [isIndecomposable_iff, addIrreducible_iff, isAddUnit_iff_eq_zero]
  refine and_congr_right' ⟨fun h a b hab ↦ ?_, fun h a b hab ↦ ?_⟩
  · simpa only [isAddUnit_iff_eq_zero] using h a b hab.symm
  · simpa only [isAddUnit_iff_eq_zero] using h hab.symm

end DomCongrAndIndecomposable

section NatAutomorphisms

/-- Over a finite index set $\iota$, every $x \in (\iota \to \mathbb{N})$ decomposes as
$\sum_{i \in \iota} x(i) \cdot \mathrm{Pi.single}\,i\,1 = x$. -/
theorem sum_nsmul_single_one {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℕ) :
    ∑ i : ι, x i • (Pi.single i 1 : ι → ℕ) = x := by
  ext j
  simp [Pi.single_apply]

/-- Over a finite index type $\iota$, any two additive monoid homomorphisms
$(\iota \to \mathbb{N}) \to_+ M$ into an additive commutative monoid $M$ agreeing on all standard
basis vectors $\mathrm{Pi.single}\,i\,1$ are equal. -/
theorem addMonoidHom_ext_single_one {ι M : Type*} [Finite ι] [DecidableEq ι] [AddCommMonoid M]
    {f g : (ι → ℕ) →+ M} (h : ∀ i : ι, f (Pi.single i 1) = g (Pi.single i 1)) : f = g := by
  cases nonempty_fintype ι
  apply DFunLike.ext
  intro x
  rw [← sum_nsmul_single_one x, map_sum, map_sum]
  simp only [map_nsmul, h]

/-- For any $i \in \iota$, the doubled standard basis vector $2 \cdot \mathrm{Pi.single}\,i\,1
\in (\iota \to \mathbb{N})$ is not indecomposable. -/
theorem not_isIndecomposable_two_smul_single_one {ι : Type*} [DecidableEq ι] (i : ι) :
    ¬ IsIndecomposable (2 • (Pi.single i 1 : ι → ℕ)) := by
  rintro ⟨_, hdec⟩
  have hsum : (Pi.single i 1 : ι → ℕ) + Pi.single i 1 = 2 • Pi.single i 1 :=
    (two_nsmul (Pi.single i 1 : ι → ℕ)).symm
  rcases hdec (Pi.single i 1) (Pi.single i 1) hsum with h0 | h0 <;>
    exact absurd (congrFun h0 i) (by simp)

/-- Over any nonempty index type $\iota$, there exists a nonzero function in $\iota \to \mathbb{N}$
that is not indecomposable. -/
theorem exists_ne_zero_and_not_isIndecomposable (ι : Type*) [Nonempty ι] :
    ∃ x : ι → ℕ, x ≠ 0 ∧ ¬ IsIndecomposable x := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨2 • Pi.single i₀ 1, ?_, not_isIndecomposable_two_smul_single_one i₀⟩
  intro h0
  have hi₀ : (2 • (Pi.single i₀ 1 : ι → ℕ)) i₀ = (0 : ι → ℕ) i₀ := congrFun h0 i₀
  rw [Pi.smul_apply, Pi.single_eq_same, Pi.zero_apply, smul_eq_mul] at hi₀
  omega

/-- Every standard basis vector $\mathrm{Pi.single}\,i\,1 \in (\iota \to \mathbb{N})$ is
indecomposable. -/
theorem isIndecomposable_single_one {ι : Type*} [DecidableEq ι] (i : ι) :
    IsIndecomposable (Pi.single i 1 : ι → ℕ) := by
  refine ⟨by simp [Pi.single_eq_zero_iff], fun a b hab ↦ ?_⟩
  have hi : a i + b i = 1 := by
    have h := congrFun hab i
    rwa [Pi.add_apply, Pi.single_eq_same] at h
  have hj : ∀ j ≠ i, a j = 0 ∧ b j = 0 := fun j hne ↦ by
    have h := congrFun hab j
    rw [Pi.add_apply, Pi.single_eq_of_ne hne] at h
    omega
  rcases (by omega : a i = 0 ∨ b i = 0) with ha0 | hb0
  · left; ext j
    by_cases hji : j = i
    · exact hji ▸ ha0
    · exact (hj j hji).1
  · right; ext j
    by_cases hji : j = i
    · exact hji ▸ hb0
    · exact (hj j hji).2

/-- Every standard basis vector $\mathrm{Pi.single}\,i\,1 \in (\iota \to \mathbb{N})$ is additively
irreducible. -/
theorem addIrreducible_single_one {ι : Type*} [DecidableEq ι] (i : ι) :
    AddIrreducible (Pi.single i 1 : ι → ℕ) :=
  (isIndecomposable_iff_addIrreducible _).mp (isIndecomposable_single_one i)

/-- The indecomposable elements of $\iota \to \mathbb{N}$ (for arbitrary $\iota$) are precisely the
standard basis vectors $\{\mathrm{Pi.single}\,i\,1 \mid i \in \iota\}$. -/
theorem isIndecomposable_iff_mem_range_single_one {ι : Type*} [DecidableEq ι] (x : ι → ℕ) :
    IsIndecomposable x ↔ x ∈ Set.range fun i : ι ↦ (Pi.single i 1 : ι → ℕ) := by
  constructor
  · rintro ⟨hx0, hdec⟩
    have hex : ∃ i : ι, x i ≠ 0 := by
      by_contra! hall
      exact hx0 (funext hall)
    rcases hex with ⟨i, hxi⟩
    let a : ι → ℕ := Pi.single i 1
    let b : ι → ℕ := x - a
    have hab : a + b = x := by
      ext j
      simp only [Pi.add_apply, Pi.sub_apply, a, b]
      by_cases hji : j = i
      · subst hji; rw [Pi.single_eq_same]; omega
      · rw [Pi.single_eq_of_ne hji]; omega
    rcases hdec a b hab with ha | hb
    · exact absurd ha (by simp [a, Pi.single_eq_zero_iff])
    · rw [hb, add_zero] at hab
      exact ⟨i, hab⟩
  · rintro ⟨i, rfl⟩
    exact isIndecomposable_single_one i

/-- The additively irreducible elements of $\iota \to \mathbb{N}$ (for arbitrary $\iota$) are
precisely the standard basis vectors $\{\mathrm{Pi.single}\,i\,1 \mid i \in \iota\}$. -/
theorem addIrreducible_iff_mem_range_single_one {ι : Type*} [DecidableEq ι] (x : ι → ℕ) :
    AddIrreducible x ↔ x ∈ Set.range fun i : ι ↦ (Pi.single i 1 : ι → ℕ) :=
  (isIndecomposable_iff_addIrreducible x).symm.trans (isIndecomposable_iff_mem_range_single_one x)

/-- Every additive equivalence $e : (\iota \to \mathbb{N}) \simeq_+ (\kappa \to \mathbb{N})$ maps
$\mathrm{Pi.single}\,i\,1$ into the range of $k \mapsto \mathrm{Pi.single}\,k\,1$. -/
theorem addEquiv_single_one_mem_range {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (e : (ι → ℕ) ≃+ (κ → ℕ)) (i : ι) :
    e (Pi.single i 1) ∈ Set.range fun k : κ ↦ (Pi.single k 1 : κ → ℕ) :=
  (addIrreducible_iff_mem_range_single_one _).mp ((addIrreducible_single_one i).map e)

private lemma exists_unique_coord_eq_one_of_addIrreducible {κ : Type*} {y : κ → ℕ}
    (hy : AddIrreducible y) :
    ∃ k : κ, y k = 1 ∧ ∀ j : κ, j ≠ k → y j = 0 := by
  classical
  rcases (addIrreducible_iff_mem_range_single_one y).mp hy with ⟨k, rfl⟩
  exact ⟨k, Pi.single_eq_same k 1, fun j hj ↦ Pi.single_eq_of_ne hj 1⟩

/-- Decidability-free coordinate existence of the standard basis vector at $i \in \iota$ and its
image coordinate under an additive equivalence
$e : (\iota \to \mathbb{N}) \simeq_+ (\kappa \to \mathbb{N})$. -/
theorem exists_coord_image_basis {ι κ : Type*} (e : (ι → ℕ) ≃+ (κ → ℕ)) (i : ι) :
    ∃ k : κ, ∃ x : ι → ℕ, (x i = 1 ∧ ∀ i' : ι, i' ≠ i → x i' = 0) ∧
      e x k = 1 ∧ ∀ j : κ, j ≠ k → e x j = 0 := by
  classical
  obtain ⟨k, hk⟩ :=
    exists_unique_coord_eq_one_of_addIrreducible ((addIrreducible_single_one i).map e)
  exact ⟨k, Pi.single i 1, ⟨Pi.single_eq_same i 1, fun i' hi' ↦ Pi.single_eq_of_ne hi' 1⟩, hk⟩

/-- The index in $\kappa$ such that an additive equivalence
$e : (\iota \to \mathbb{N}) \simeq_+ (\kappa \to \mathbb{N})$ maps the $i$-th standard basis vector
to the $(\mathrm{indexFun}\,e\,i)$-th standard basis vector. -/
noncomputable def indexFun {ι κ : Type*} (e : (ι → ℕ) ≃+ (κ → ℕ)) (i : ι) : κ :=
  Classical.choose (exists_coord_image_basis e i)

/-- Definitional formula for `PaperLib.Pi.indexFun e i` via `Classical.choose`. -/
theorem indexFun_def {ι κ : Type*} (e : (ι → ℕ) ≃+ (κ → ℕ)) (i : ι) :
    indexFun e i = Classical.choose (exists_coord_image_basis e i) := by
  rfl

/-- Characterization of `PaperLib.Pi.indexFun`:
$\mathrm{Pi.single}\,(\mathrm{indexFun}\,e\,i)\,1 = e(\mathrm{Pi.single}\,i\,1)$. -/
theorem single_indexFun {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (e : (ι → ℕ) ≃+ (κ → ℕ)) (i : ι) :
    (Pi.single (indexFun e i) 1 : κ → ℕ) = e (Pi.single i 1) := by
  obtain ⟨x, ⟨hxi, hxo⟩, hek, heo⟩ := Classical.choose_spec (exists_coord_image_basis e i)
  have hxeq : x = Pi.single i 1 := by
    ext i'
    by_cases h : i' = i
    · subst h; rw [hxi, Pi.single_eq_same]
    · rw [hxo i' h, Pi.single_eq_of_ne h]
  rw [← hxeq]
  ext j
  by_cases hj : j = indexFun e i
  · subst hj; rw [Pi.single_eq_same, indexFun_def, hek]
  · rw [Pi.single_eq_of_ne hj, heo j hj]

/-- `PaperLib.Pi.indexFun` on `AddEquiv.refl` is the identity on $\iota$. -/
@[simp, grind =]
theorem indexFun_refl {ι : Type*} (i : ι) : indexFun (AddEquiv.refl (ι → ℕ)) i = i := by
  classical
  exact Pi.single_left_injective one_ne_zero (single_indexFun (AddEquiv.refl (ι → ℕ)) i)

/-- `PaperLib.Pi.indexFun` respects composition of additive equivalences. -/
theorem indexFun_trans {ι κ μ : Type*} (e₁ : (ι → ℕ) ≃+ (κ → ℕ)) (e₂ : (κ → ℕ) ≃+ (μ → ℕ))
    (i : ι) : indexFun (e₁.trans e₂) i = indexFun e₂ (indexFun e₁ i) := by
  classical
  exact Pi.single_left_injective one_ne_zero <| show (Pi.single _ 1 : μ → ℕ) = Pi.single _ 1 by
    rw [single_indexFun, AddEquiv.trans_apply, ← single_indexFun e₁ i, ← single_indexFun]

/-- Canonical bijection $\iota \simeq \kappa$ induced by an additive equivalence
$e : (\iota \to \mathbb{N}) \simeq_+ (\kappa \to \mathbb{N})$ (without finiteness assumptions on
$\iota$ or $\kappa$). -/
noncomputable def indexEquiv {ι κ : Type*} (e : (ι → ℕ) ≃+ (κ → ℕ)) : ι ≃ κ where
  toFun := indexFun e
  invFun := indexFun e.symm
  left_inv i := by rw [← indexFun_trans, e.self_trans_symm, indexFun_refl]
  right_inv k := by rw [← indexFun_trans, e.symm_trans_self, indexFun_refl]

/-- Definitional formula for `PaperLib.Pi.indexEquiv e`. -/
theorem indexEquiv_def {ι κ : Type*} (e : (ι → ℕ) ≃+ (κ → ℕ)) :
    indexEquiv e =
      { toFun := indexFun e
        invFun := indexFun e.symm
        left_inv := fun i ↦ by rw [← indexFun_trans, e.self_trans_symm, indexFun_refl]
        right_inv := fun k ↦ by rw [← indexFun_trans, e.symm_trans_self, indexFun_refl] } := by
  rfl

/-- Evaluation of `PaperLib.Pi.indexEquiv e` at `i : ι` agrees with `PaperLib.Pi.indexFun e i`. -/
theorem indexEquiv_apply {ι κ : Type*} (e : (ι → ℕ) ≃+ (κ → ℕ)) (i : ι) :
    indexEquiv e i = indexFun e i := by
  rfl

/-- Evaluation of `(PaperLib.Pi.indexEquiv e).symm` at `k : κ` agrees with
`PaperLib.Pi.indexFun e.symm k`. -/
theorem indexEquiv_symm_apply {ι κ : Type*} (e : (ι → ℕ) ≃+ (κ → ℕ)) (k : κ) :
    (indexEquiv e).symm k = indexFun e.symm k := by
  rfl

/-- Action of $e : (\iota \to \mathbb{N}) \simeq_+ (\kappa \to \mathbb{N})$ on a standard basis
vector $\mathrm{Pi.single}\,i\,1$. -/
theorem apply_single_one_eq_indexEquiv {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (e : (ι → ℕ) ≃+ (κ → ℕ)) (i : ι) :
    e (Pi.single i 1) = Pi.single (indexEquiv e i) 1 :=
  (single_indexFun e i).symm

/-- `PaperLib.Pi.indexEquiv` maps `AddEquiv.refl` to `Equiv.refl`. -/
@[simp, grind =]
theorem indexEquiv_refl (ι : Type*) : indexEquiv (AddEquiv.refl (ι → ℕ)) = Equiv.refl ι := by
  ext i; exact indexFun_refl i

/-- `PaperLib.Pi.indexEquiv` respects composition of additive equivalences. -/
theorem indexEquiv_trans {ι κ μ : Type*} (e₁ : (ι → ℕ) ≃+ (κ → ℕ))
    (e₂ : (κ → ℕ) ≃+ (μ → ℕ)) :
    indexEquiv (e₁.trans e₂) = (indexEquiv e₁).trans (indexEquiv e₂) := by
  ext i; exact indexFun_trans e₁ e₂ i

/-- `PaperLib.Pi.indexEquiv` commutes with `AddEquiv.symm` and `Equiv.symm`. -/
@[simp, grind =]
theorem indexEquiv_symm {ι κ : Type*} (e : (ι → ℕ) ≃+ (κ → ℕ)) :
    indexEquiv e.symm = (indexEquiv e).symm := by
  rfl

/-- `PaperLib.Pi.indexEquiv` is the left inverse of `PaperLib.Pi.domCongr` on $\mathbb{N}$-valued
function spaces. -/
@[simp, grind =]
theorem indexEquiv_domCongr {ι κ : Type*} (σ : ι ≃ κ) :
    indexEquiv (domCongr (M := ℕ) σ) = σ := by
  classical
  ext i
  exact Pi.single_left_injective one_ne_zero <| show (Pi.single _ 1 : κ → ℕ) = Pi.single _ 1 by
    rw [← apply_single_one_eq_indexEquiv, domCongr_single]

/-- Over a finite index type $\iota$, `PaperLib.Pi.domCongr` is the left inverse of
`PaperLib.Pi.indexEquiv`. -/
@[simp, grind =]
theorem domCongr_indexEquiv {ι κ : Type*} [Finite ι] (e : (ι → ℕ) ≃+ (κ → ℕ)) :
    domCongr (indexEquiv e) = e := by
  classical
  apply AddEquiv.toAddMonoidHom_injective
  refine addMonoidHom_ext_single_one fun i ↦ ?_
  simp only [AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass]
  rw [domCongr_single, apply_single_one_eq_indexEquiv]

/-- Over a finite index type $\iota$, canonical bijection between additive equivalences
$(\iota \to \mathbb{N}) \simeq_+ (\kappa \to \mathbb{N})$ and index bijections
$\iota \simeq \kappa$. -/
noncomputable def addEquivEquiv (ι κ : Type*) [Finite ι] :
    ((ι → ℕ) ≃+ (κ → ℕ)) ≃ (ι ≃ κ) where
  toFun := indexEquiv
  invFun := domCongr
  left_inv := domCongr_indexEquiv
  right_inv := indexEquiv_domCongr

/-- Definitional formula for `PaperLib.Pi.addEquivEquiv ι κ`. -/
theorem addEquivEquiv_def (ι κ : Type*) [Finite ι] :
    addEquivEquiv ι κ =
      { toFun := indexEquiv
        invFun := domCongr
        left_inv := domCongr_indexEquiv
        right_inv := indexEquiv_domCongr } := by
  rfl

/-- Evaluation of `PaperLib.Pi.addEquivEquiv ι κ` on an additive equivalence `e`. -/
@[simp, grind =]
theorem addEquivEquiv_apply {ι κ : Type*} [Finite ι] (e : (ι → ℕ) ≃+ (κ → ℕ)) :
    addEquivEquiv ι κ e = indexEquiv e := by
  rfl

/-- Evaluation of `(PaperLib.Pi.addEquivEquiv ι κ).symm` on an index bijection `σ : ι ≃ κ`. -/
@[simp, grind =]
theorem addEquivEquiv_symm_apply {ι κ : Type*} [Finite ι] (σ : ι ≃ κ) :
    (addEquivEquiv ι κ).symm σ = domCongr σ := by
  rfl

end NatAutomorphisms

end PaperLib.Pi

namespace PaperLib.Finsupp

/-- Compatibility between `Finsupp.domCongr` and `PaperLib.Pi.domCongr` under
`Finsupp.addEquivFunOnFinite`. -/
theorem addEquivFunOnFinite_domCongr {ι κ M : Type*} [Finite ι] [Finite κ]
    [AddCommMonoid M] (σ : ι ≃ κ) :
    (_root_.Finsupp.domCongr (M := M) σ).trans _root_.Finsupp.addEquivFunOnFinite =
      _root_.Finsupp.addEquivFunOnFinite.trans (PaperLib.Pi.domCongr σ) := by
  ext x k
  rfl

end PaperLib.Finsupp

namespace PaperLib.Pi

section NatAutomorphisms

/-- Compatibility between `PaperLib.Pi.indexEquiv` and `PaperLib.Finsupp.indexEquiv` across
`Finsupp.addEquivFunOnFinite`. -/
theorem indexEquiv_conj_addEquivFunOnFinite {ι κ : Type*} [Finite ι] [Finite κ]
    (e : (ι →₀ ℕ) ≃+ (κ →₀ ℕ)) :
    indexEquiv (_root_.Finsupp.addEquivFunOnFinite.symm.trans
      (e.trans _root_.Finsupp.addEquivFunOnFinite)) = PaperLib.Finsupp.indexEquiv e := by
  let σ : ι ≃ κ := PaperLib.Finsupp.indexEquiv e
  have hEq :
      _root_.Finsupp.addEquivFunOnFinite.symm.trans
          (e.trans _root_.Finsupp.addEquivFunOnFinite) =
        domCongr σ := by
    have he : e = _root_.Finsupp.domCongr σ := (PaperLib.Finsupp.domCongr_indexEquiv e).symm
    rw [he]
    ext x k
    rfl
  rw [hEq, indexEquiv_domCongr]

/-- Conjugation group isomorphism $\mathrm{Aut}(\iota \to \mathbb{N}) \simeq
\mathrm{Aut}(\iota \to_0 \mathbb{N})$ induced by `Finsupp.addEquivFunOnFinite` for finite
$\iota$. -/
noncomputable def addAutEquivFinsupp (ι : Type*) [Finite ι] :
    Multiplicative (AddAut (ι → ℕ)) ≃* Multiplicative (AddAut (ι →₀ ℕ)) where
  toFun e := Multiplicative.ofAdd
    ((_root_.Finsupp.addEquivFunOnFinite.trans e.toAdd).trans
      _root_.Finsupp.addEquivFunOnFinite.symm)
  invFun e := Multiplicative.ofAdd
    ((_root_.Finsupp.addEquivFunOnFinite.symm.trans e.toAdd).trans
      _root_.Finsupp.addEquivFunOnFinite)
  left_inv e := by apply Multiplicative.toAdd.injective; ext x i; simp
  right_inv e := by apply Multiplicative.toAdd.injective; ext x i; simp
  map_mul' e₁ e₂ := by apply Multiplicative.toAdd.injective; ext x i; simp

/-- Definitional formula for `PaperLib.Pi.addAutEquivFinsupp ι`. -/
theorem addAutEquivFinsupp_def (ι : Type*) [Finite ι] :
    addAutEquivFinsupp ι =
      { toFun := fun e ↦ Multiplicative.ofAdd
          ((_root_.Finsupp.addEquivFunOnFinite.trans e.toAdd).trans
            _root_.Finsupp.addEquivFunOnFinite.symm)
        invFun := fun e ↦ Multiplicative.ofAdd
          ((_root_.Finsupp.addEquivFunOnFinite.symm.trans e.toAdd).trans
            _root_.Finsupp.addEquivFunOnFinite)
        left_inv := fun e ↦ by apply Multiplicative.toAdd.injective; ext x i; simp
        right_inv := fun e ↦ by apply Multiplicative.toAdd.injective; ext x i; simp
        map_mul' := fun e₁ e₂ ↦ by apply Multiplicative.toAdd.injective; ext x i; simp } := by
  rfl

/-- Evaluation of `PaperLib.Pi.addAutEquivFinsupp ι` on `e`. -/
@[simp, grind =]
theorem addAutEquivFinsupp_apply (ι : Type*) [Finite ι]
    (e : Multiplicative (AddAut (ι → ℕ))) :
    (addAutEquivFinsupp ι e).toAdd =
      (_root_.Finsupp.addEquivFunOnFinite.trans e.toAdd).trans
        _root_.Finsupp.addEquivFunOnFinite.symm := by
  rfl

/-- Evaluation of `(PaperLib.Pi.addAutEquivFinsupp ι).symm` on `e`. -/
@[simp, grind =]
theorem addAutEquivFinsupp_symm_apply (ι : Type*) [Finite ι]
    (e : Multiplicative (AddAut (ι →₀ ℕ))) :
    ((addAutEquivFinsupp ι).symm e).toAdd =
      (_root_.Finsupp.addEquivFunOnFinite.symm.trans e.toAdd).trans
        _root_.Finsupp.addEquivFunOnFinite := by
  rfl

/-- Over a finite index type $\iota$, canonical group isomorphism
$\mathrm{Aut}(\iota \to \mathbb{N}) \simeq \mathrm{Perm}(\iota)$, unified onto
`PaperLib.Finsupp.addAutMulEquivPerm` via conjugation along `Finsupp.addEquivFunOnFinite`. -/
noncomputable def addAutMulEquivPerm (ι : Type*) [Finite ι] :
    Multiplicative (AddAut (ι → ℕ)) ≃* Equiv.Perm ι :=
  (addAutEquivFinsupp ι).trans (PaperLib.Finsupp.addAutMulEquivPerm ι)

/-- Bridge between `PaperLib.Pi.addAutMulEquivPerm` and `PaperLib.Finsupp.addAutMulEquivPerm`
along `PaperLib.Pi.addAutEquivFinsupp`. -/
theorem addAutMulEquivPerm_eq_trans_finsupp (ι : Type*) [Finite ι] :
    addAutMulEquivPerm ι =
      (addAutEquivFinsupp ι).trans (PaperLib.Finsupp.addAutMulEquivPerm ι) := by
  rfl

/-- Compatibility of `PaperLib.Pi.addAutMulEquivPerm` and `PaperLib.Finsupp.addAutMulEquivPerm`
under conjugation by `Finsupp.addEquivFunOnFinite`. -/
theorem addAutMulEquivPerm_conj_addEquivFunOnFinite (ι : Type*) [Finite ι]
    (e : Multiplicative (AddAut (ι →₀ ℕ))) :
    addAutMulEquivPerm ι ((addAutEquivFinsupp ι).symm e) =
      PaperLib.Finsupp.addAutMulEquivPerm ι e := by
  simp [addAutMulEquivPerm_eq_trans_finsupp]

/-- Evaluation of `PaperLib.Pi.addAutMulEquivPerm ι` on `e`. -/
@[simp, grind =]
theorem addAutMulEquivPerm_apply (ι : Type*) [Finite ι] (e : Multiplicative (AddAut (ι → ℕ))) :
    addAutMulEquivPerm ι e = indexEquiv e.toAdd := by
  let g : (ι →₀ ℕ) ≃+ (ι →₀ ℕ) :=
    (_root_.Finsupp.addEquivFunOnFinite.trans e.toAdd).trans
      _root_.Finsupp.addEquivFunOnFinite.symm
  have hconj :
      _root_.Finsupp.addEquivFunOnFinite.symm.trans
          (g.trans _root_.Finsupp.addEquivFunOnFinite) =
        e.toAdd := by
    ext x i
    simp [g]
  calc
    addAutMulEquivPerm ι e = PaperLib.Finsupp.indexEquiv g := rfl
    _ = indexEquiv (_root_.Finsupp.addEquivFunOnFinite.symm.trans
          (g.trans _root_.Finsupp.addEquivFunOnFinite)) :=
        (indexEquiv_conj_addEquivFunOnFinite g).symm
    _ = indexEquiv e.toAdd := by rw [hconj]

/-- Definitional formula for `PaperLib.Pi.addAutMulEquivPerm ι`. -/
theorem addAutMulEquivPerm_def (ι : Type*) [Finite ι] :
    addAutMulEquivPerm ι =
      { toFun := fun e ↦ indexEquiv e.toAdd
        invFun := fun σ ↦ Multiplicative.ofAdd (domCongr σ)
        left_inv := fun e ↦ congrArg Multiplicative.ofAdd (domCongr_indexEquiv e.toAdd)
        right_inv := indexEquiv_domCongr
        map_mul' := fun e₁ e₂ ↦ indexEquiv_trans e₂.toAdd e₁.toAdd } := by
  ext e i
  simp [addAutMulEquivPerm_apply]

/-- Action of an automorphism $e \in \mathrm{Aut}(\iota \to \mathbb{N})$ on a standard basis vector
via `PaperLib.Pi.addAutMulEquivPerm`. -/
theorem addAutMulEquivPerm_apply_single_one (ι : Type*) [Finite ι] [DecidableEq ι]
    (e : AddAut (ι → ℕ)) (i : ι) :
    e (Pi.single i 1) = Pi.single (addAutMulEquivPerm ι (Multiplicative.ofAdd e) i) 1 := by
  rw [addAutMulEquivPerm_apply]
  exact apply_single_one_eq_indexEquiv e i

/-- Evaluation of `(PaperLib.Pi.addAutMulEquivPerm ι).symm` on a permutation
`σ : Equiv.Perm ι`. -/
@[simp, grind =]
theorem addAutMulEquivPerm_symm_apply (ι : Type*) [Finite ι] (σ : Equiv.Perm ι) :
    ((addAutMulEquivPerm ι).symm σ).toAdd = domCongr σ := by
  have h1 : ((addAutMulEquivPerm ι).symm σ).toAdd =
      _root_.Finsupp.addEquivFunOnFinite.symm.trans
        ((_root_.Finsupp.domCongr σ).trans _root_.Finsupp.addEquivFunOnFinite) := by
    ext x i
    rfl
  rw [h1, PaperLib.Finsupp.addEquivFunOnFinite_domCongr]
  ext x i
  simp

/-- Finite-rank specialization: canonical bijection between additive equivalences
$(\mathrm{Fin}\,r \to \mathbb{N}) \simeq_+ (\mathrm{Fin}\,s \to \mathbb{N})$ and bijections
$\mathrm{Fin}\,r \simeq \mathrm{Fin}\,s$. -/
noncomputable def finNatAddEquivEquiv (r s : ℕ) :
    ((Fin r → ℕ) ≃+ (Fin s → ℕ)) ≃ (Fin r ≃ Fin s) :=
  addEquivEquiv (Fin r) (Fin s)

/-- Definitional formula for `PaperLib.Pi.finNatAddEquivEquiv r s`. -/
theorem finNatAddEquivEquiv_def (r s : ℕ) :
    finNatAddEquivEquiv r s = addEquivEquiv (Fin r) (Fin s) := by
  rfl

/-- Evaluation of `PaperLib.Pi.finNatAddEquivEquiv r s` on an additive equivalence `e`. -/
@[simp, grind =]
theorem finNatAddEquivEquiv_apply {r s : ℕ} (e : (Fin r → ℕ) ≃+ (Fin s → ℕ)) :
    finNatAddEquivEquiv r s e = indexEquiv e := by
  rfl

/-- Evaluation of `(PaperLib.Pi.finNatAddEquivEquiv r s).symm` on a bijection
`σ : Fin r ≃ Fin s`. -/
@[simp, grind =]
theorem finNatAddEquivEquiv_symm_apply {r s : ℕ} (σ : Fin r ≃ Fin s) :
    (finNatAddEquivEquiv r s).symm σ = domCongr σ := by
  rfl

/-- Finite-rank specialization: canonical group isomorphism
$\mathrm{Aut}(\mathrm{Fin}\,r \to \mathbb{N}) \simeq \mathfrak{S}_r$. -/
noncomputable def addAutFinNatMulEquivPerm (r : ℕ) :
    Multiplicative (AddAut (Fin r → ℕ)) ≃* Equiv.Perm (Fin r) :=
  addAutMulEquivPerm (Fin r)

/-- Definitional formula for `PaperLib.Pi.addAutFinNatMulEquivPerm r`. -/
theorem addAutFinNatMulEquivPerm_def (r : ℕ) :
    addAutFinNatMulEquivPerm r = addAutMulEquivPerm (Fin r) := by
  rfl

/-- Evaluation of `PaperLib.Pi.addAutFinNatMulEquivPerm r` on `e`. -/
@[simp, grind =]
theorem addAutFinNatMulEquivPerm_apply (r : ℕ) (e : Multiplicative (AddAut (Fin r → ℕ))) :
    addAutFinNatMulEquivPerm r e = indexEquiv e.toAdd :=
  addAutMulEquivPerm_apply (Fin r) e

/-- Action of an automorphism $e \in \mathrm{Aut}(\mathrm{Fin}\,r \to \mathbb{N})$ on a standard
basis vector via `PaperLib.Pi.addAutFinNatMulEquivPerm`. -/
theorem addAutFinNatMulEquivPerm_apply_single_one (r : ℕ) (e : AddAut (Fin r → ℕ)) (i : Fin r) :
    e (Pi.single i 1) = Pi.single (addAutFinNatMulEquivPerm r (Multiplicative.ofAdd e) i) 1 :=
  addAutMulEquivPerm_apply_single_one (Fin r) e i

/-- Evaluation of `(PaperLib.Pi.addAutFinNatMulEquivPerm r).symm` on a permutation
`σ : Equiv.Perm (Fin r)`. -/
@[simp, grind =]
theorem addAutFinNatMulEquivPerm_symm_apply (r : ℕ) (σ : Equiv.Perm (Fin r)) :
    ((addAutFinNatMulEquivPerm r).symm σ).toAdd = domCongr σ :=
  addAutMulEquivPerm_symm_apply (Fin r) σ

end NatAutomorphisms

end PaperLib.Pi
