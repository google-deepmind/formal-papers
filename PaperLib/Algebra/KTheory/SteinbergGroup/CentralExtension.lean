module

public import PaperLib.Algebra.KTheory.SteinbergGroup.UnstableK2
public import PaperLib.GroupTheory.GroupExtension.SchurMultiplier
public import Mathlib.GroupTheory.FinitelyPresentedGroup

import PaperLib.Algebra.KTheory.SteinbergGroup.CentrallyClosed
import PaperLib.Algebra.KTheory.SteinbergGroup.FiniteFieldK2
import PaperLib.Algebra.KTheory.SteinbergGroup.FinitePresentation
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Unstable Central Extensions, Finite Presentability of `Stₙ`, and Vanishing of `K₂(𝔽_q)`

Building on `PaperLib.Algebra.KTheory.SteinbergGroup.UnstableK2`,
`PaperLib.Algebra.KTheory.SteinbergGroup.CentrallyClosed`,
`PaperLib.Algebra.KTheory.SteinbergGroup.FinitePresentation`, and
`PaperLib.Algebra.KTheory.SteinbergGroup.FiniteFieldK2`, this module records three core results
on unstable Steinberg groups and Milnor–Quillen `K₂`, all proved unconditionally under standard
Lean axioms:

1. **Central closedness and conditional universality in rank `n ≥ 5` (van der Kallen 1977,
   Theorem 1; Weibel 2013, Proposition III.5.5.1)**: van der Kallen (1977) and Weibel (2013,
   Proposition III.5.5.1) prove central closedness of `Stₙ(R)` (`UnstableSteinbergGroup n R`)
   for `n ≥ 5`, which is proved unconditionally in
   `PaperLib.Algebra.KTheory.SteinbergGroup.CentrallyClosed`. Consequently, universality of
   `toElementary n R : UnstableSteinbergGroup n R →* elementarySubgroup (Fin n) R` — and hence
   the identification of `UnstableK2 n R` with the homological Schur multiplier
   `Multiplicative (Group.SchurMultiplier ↥(elementarySubgroup (Fin n) R))` — reduces to the
   explicit centrality hypothesis `(hce : (toElementary n R).IsCentralExtension)`, i.e.,
   `(toElementary n R).ker ≤ Subgroup.center (PaperLib.Algebra.KTheory.UnstableSteinbergGroup n R)`.
2. **Finite presentability of `Stₙ(R)` for `n ≥ 4` (Krstić–McCool 1999, Theorem 3)**: proved
   unconditionally under standard Lean axioms in
   `PaperLib.Algebra.KTheory.SteinbergGroup.FinitePresentation` for every finitely presented
   associative unital ring `R` (`[Ring.IsFinitelyPresented R]`) and every `n ≥ 4`.
3. **Vanishing of `K₂` of finite fields (Steinberg 1962; Milnor 1971, Corollary 9.9; Weibel 2013,
   Corollary III.6.1.1)**: proved unconditionally under standard Lean axioms in
   `PaperLib.Algebra.KTheory.SteinbergGroup.FiniteFieldK2` for every finite field `F`.

## Main definitions

* `AlgebraicKTheory.unstableK2EquivSchurMultiplier`: canonical group isomorphism identifying
  `UnstableK2 n R` (`5 ≤ n`) with
  `Multiplicative (Group.SchurMultiplier ↥(TauCeti.elementarySubgroup (Fin n) R))` under the
  centrality hypothesis `(hce : (toElementary n R).IsCentralExtension)`.

## Main results

* `AlgebraicKTheory.isCentralExtension_toElementary_iff`: equivalence between
  `(toElementary n R).IsCentralExtension` and
  `(toElementary n R).ker ≤ Subgroup.center (PaperLib.Algebra.KTheory.UnstableSteinbergGroup n R)`.
* `AlgebraicKTheory.isUniversalCentralExtension_toElementary_of_isCentralExtension`,
  `AlgebraicKTheory.isUniversalCentralExtension_toElementary_of_ker_le_center`,
  `AlgebraicKTheory.isUniversalCentralExtension_toElementary_iff_isCentralExtension`: reduction
  of `(toElementary n R).IsUniversalCentralExtension` (`5 ≤ n`) to
  `(toElementary n R).IsCentralExtension` (or centrality of its kernel).
* `AlgebraicKTheory.unstableK2EquivSchurMultiplier_symm_apply`: inverse Schur transgression
  evaluation for `AlgebraicKTheory.unstableK2EquivSchurMultiplier`.
* `AlgebraicKTheory.isFinitelyPresented_unstableSteinbergGroup`: unconditional proof under
  standard Lean axioms for `UnstableSteinbergGroup n R` (`4 ≤ n`, `[Ring.IsFinitelyPresented R]`).
* `AlgebraicKTheory.isFinitelyPresented_unstableSteinbergGroup_leavittAlgebra_of_finite`:
  unconditional finite presentability of `Stₙ(L_K(1, d))` (`4 ≤ n`, `[Finite K]`).
* `AlgebraicKTheory.subsingleton_algebraicK2_of_finite_field`: unconditional proof under standard
  Lean axioms for `Subsingleton (PaperLib.Algebra.KTheory.AlgebraicK2 F)` (`[Field F] [Finite F]`).
* `AlgebraicKTheory.isCentralExtension_toElementary_modTwo`,
  `AlgebraicKTheory.isFinitelyPresented_unstableSteinbergGroup_of_finite`,
  `AlgebraicKTheory.subsingleton_algebraicK2_modTwo`,
  `AlgebraicKTheory.not_isFinitelyPresented_unstableSteinbergGroup_rat`: unconditional base-case
  and hypothesis-sharpness witnesses proved under standard Lean axioms.

## References

* W. van der Kallen, *Another presentation for Steinberg groups*, Indagationes Mathematicae 39(4)
  (1977), 304–312, Theorem 1.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics, vol. 145, American Mathematical Society, Providence, RI, 2013, Chapter III,
  Proposition 5.5.1 and Corollary 6.1.1.
* S. Krstić and J. McCool, *Presenting `GL_n(k⟨T⟩)`*, Journal of Pure and Applied Algebra 141(2)
  (1999), 175–183, Theorem 3.
* R. Steinberg, *Générateurs, relations et revêtements de groupes algébriques*, in Colloque sur la
  Théorie des Groupes Algébriques (Bruxelles, 1962), Librairie Universitaire, Louvain, and
  Gauthier-Villars, Paris, 1962, pp. 113–127.
* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72, Princeton
  University Press, 1971, Corollary 9.9.
* Huynh Viet Khanh, Vo Hoang Thanh, *Matrix generators for the unit groups of $L_K(1,d)$*,
  arXiv:2607.10351 (2026) (source licensed under CC BY 4.0).
-/

public section

open PaperLib.Algebra.KTheory

open scoped commutatorElement
open Matrix

universe u w

namespace AlgebraicKTheory

/-- For every associative unital ring `R` and `n : ℕ`, `toElementary n R` is a central extension
if and only if its kernel lies in the center of `PaperLib.Algebra.KTheory.UnstableSteinbergGroup n
R`. -/
theorem isCentralExtension_toElementary_iff (R : Type u) [Ring R] (n : ℕ) :
    (toElementary n R).IsCentralExtension ↔
      (toElementary n R).ker ≤ Subgroup.center (UnstableSteinbergGroup n R) :=
  ⟨fun h ↦ h.ker_le_center, fun h ↦ ⟨toElementary_surjective n R, h⟩⟩

/-- **Van der Kallen–Weibel Conditional Unstable Universal Central Extension Theorem.** For every
associative unital ring `R` and integer `n ≥ 5`, if `toElementary n R` is a central extension, then
it is a universal central extension of `TauCeti.elementarySubgroup (Fin n) R`. Proved
unconditionally under standard Lean axioms via central closedness of `Stₙ(R)` in
`PaperLib.AlgebraicKTheory.isUniversalCentralExtension_toElementary_of_isCentralExtension`.

Literature citation:
* W. van der Kallen, *Another presentation for Steinberg groups*, Indagationes Mathematicae 39(4)
  (1977), 304–312, Theorem 1.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics, vol. 145, American Mathematical Society, Providence, RI, 2013, Chapter III,
  Proposition 5.5.1. -/
theorem isUniversalCentralExtension_toElementary_of_isCentralExtension {R : Type u} [Ring R]
    {n : ℕ} (hn : 5 ≤ n) (hce : (toElementary n R).IsCentralExtension) :
    (toElementary n R).IsUniversalCentralExtension.{w} :=
  PaperLib.AlgebraicKTheory.isUniversalCentralExtension_toElementary_of_isCentralExtension hn hce

/-- Variant of `isUniversalCentralExtension_toElementary_of_isCentralExtension` taking centrality
of the kernel `(toElementary n R).ker ≤ Subgroup.center
(PaperLib.Algebra.KTheory.UnstableSteinbergGroup n R)`
directly. -/
theorem isUniversalCentralExtension_toElementary_of_ker_le_center {R : Type u} [Ring R] {n : ℕ}
    (hn : 5 ≤ n)
    (hker : (toElementary n R).ker ≤ Subgroup.center (UnstableSteinbergGroup n R)) :
    (toElementary n R).IsUniversalCentralExtension.{w} :=
  isUniversalCentralExtension_toElementary_of_isCentralExtension hn
    ((isCentralExtension_toElementary_iff R n).mpr hker)

/-- For every associative unital ring `R` and integer `n ≥ 5`, `toElementary n R` is a universal
central extension if and only if it is a central extension. -/
theorem isUniversalCentralExtension_toElementary_iff_isCentralExtension {R : Type u} [Ring R]
    {n : ℕ} (hn : 5 ≤ n) :
    (toElementary n R).IsUniversalCentralExtension.{w} ↔
      (toElementary n R).IsCentralExtension :=
  ⟨fun hu ↦ hu.isCentralExtension,
    fun hce ↦ isUniversalCentralExtension_toElementary_of_isCentralExtension hn hce⟩

/-- Canonical group isomorphism identifying `UnstableK2 n R` (`n ≥ 5`) with the homological Schur
multiplier `Multiplicative (Group.SchurMultiplier ↥(TauCeti.elementarySubgroup (Fin n) R))` via
the inverse Schur transgression, assuming `toElementary n R` is a central extension. -/
noncomputable def unstableK2EquivSchurMultiplier (R : Type u) [Ring R] {n : ℕ} (hn : 5 ≤ n)
    (hce : (toElementary n R).IsCentralExtension) :
    UnstableK2 n R ≃*
      Multiplicative (Group.SchurMultiplier ↥(TauCeti.elementarySubgroup (Fin n) R)) :=
  have : Group.IsPerfect ↥(TauCeti.elementarySubgroup (Fin n) R) :=
    isPerfect_elementarySubgroup R (by omega)
  (isUniversalCentralExtension_toElementary_of_isCentralExtension.{u, u} hn
    hce).schurTransgressionEquiv.symm

/-- Evaluation of `(unstableK2EquivSchurMultiplier R hn hce).symm` as the canonical Schur
transgression `hce.schurTransgression`. -/
@[simp]
theorem unstableK2EquivSchurMultiplier_symm_apply (R : Type u) [Ring R] {n : ℕ} (hn : 5 ≤ n)
    (hce : (toElementary n R).IsCentralExtension)
    (x : Multiplicative (Group.SchurMultiplier ↥(TauCeti.elementarySubgroup (Fin n) R))) :
    (unstableK2EquivSchurMultiplier R hn hce).symm x = hce.schurTransgression x := by
  simp only [unstableK2EquivSchurMultiplier, MulEquiv.symm_symm,
    MonoidHom.IsUniversalCentralExtension.schurTransgressionEquiv_apply]

/-- **Krstić–McCool Theorem.** For every finitely presented associative unital ring `R` and every
integer `n ≥ 4`, the unstable Steinberg group `PaperLib.Algebra.KTheory.UnstableSteinbergGroup n R`
is finitely
presented. Proved unconditionally under standard Lean axioms via
`PaperLib.AlgebraicKTheory.isFinitelyPresented_unstableSteinbergGroup_of_ringIsFinitelyPresented`.

Literature citation:
* S. Krstić and J. McCool, *Presenting `GL_n(k⟨T⟩)`*, Journal of Pure and Applied Algebra 141(2)
  (1999), 175–183, Theorem 3. -/
theorem isFinitelyPresented_unstableSteinbergGroup (R : Type u) [Ring R]
    [Ring.IsFinitelyPresented R] {n : ℕ} (hn : 4 ≤ n) :
    Group.IsFinitelyPresented (PaperLib.Algebra.KTheory.UnstableSteinbergGroup n R) :=
  PaperLib.AlgebraicKTheory.isFinitelyPresented_unstableSteinbergGroup_of_ringIsFinitelyPresented R
    hn

/-- Over any finite commutative ring `K`, for every `d : ℕ` and every `n ≥ 4`, the unstable
Steinberg group `PaperLib.Algebra.KTheory.UnstableSteinbergGroup n (TauCeti.leavittAlgebra K d)` is
finitely
presented. -/
theorem isFinitelyPresented_unstableSteinbergGroup_leavittAlgebra_of_finite (K : Type u)
    [CommRing K] [Finite K] (d : ℕ) {n : ℕ} (hn : 4 ≤ n) :
    Group.IsFinitelyPresented (UnstableSteinbergGroup n (TauCeti.leavittAlgebra K d)) := by
  have := Ring.isFinitelyPresented_leavittAlgebra_of_finite K d
  exact isFinitelyPresented_unstableSteinbergGroup (TauCeti.leavittAlgebra K d) hn

/-- **Steinberg's Theorem on `K₂` of Finite Fields.** For every finite field `F`, the algebraic
`K₂`-group `PaperLib.Algebra.KTheory.AlgebraicK2 F` is trivial. Proved unconditionally under
standard Lean axioms via
`PaperLib.AlgebraicKTheory.subsingleton_algebraicK2_of_finite_field_proof`.

Literature citation:
* R. Steinberg, *Générateurs, relations et revêtements de groupes algébriques*, in Colloque sur la
  Théorie des Groupes Algébriques (Bruxelles, 1962), Librairie Universitaire, Louvain, and
  Gauthier-Villars, Paris, 1962, pp. 113–127.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics, vol. 145, American Mathematical Society, Providence, RI, 2013, Chapter III,
  Corollary 6.1.1. -/
theorem subsingleton_algebraicK2_of_finite_field (F : Type u) [Field F] [Finite F] :
    Subsingleton (PaperLib.Algebra.KTheory.AlgebraicK2 F) :=
  PaperLib.AlgebraicKTheory.subsingleton_algebraicK2_of_finite_field_proof F

/-! ### Base-case and hypothesis-sharpness witnesses under standard Lean axioms -/

/-- Unconditional base case under standard Lean axioms: for `3 ≤ n`, `toElementary n (ZMod 2)`
is a central extension since `UnstableK2 n (ZMod 2)` is trivial. -/
theorem isCentralExtension_toElementary_modTwo {n : ℕ} (hn : 3 ≤ n) :
    (toElementary n (ZMod 2)).IsCentralExtension := by
  rw [isCentralExtension_toElementary_iff]
  intro x hx
  have hsub := subsingleton_unstableK2_modTwo hn
  have hx1 : (⟨x, hx⟩ : UnstableK2 n (ZMod 2)) = 1 := hsub.elim _ _
  have hxeq : x = 1 := congrArg Subtype.val hx1
  rw [hxeq]
  exact Subgroup.one_mem _

example :
    (toElementary 5 (ZMod 2)).IsUniversalCentralExtension.{0} ∧
      Nonempty (UnstableK2 5 (ZMod 2) ≃*
        Multiplicative (Group.SchurMultiplier ↥(TauCeti.elementarySubgroup (Fin 5) (ZMod 2)))) :=
  ⟨isUniversalCentralExtension_toElementary_of_isCentralExtension (by decide : 5 ≤ 5)
      (isCentralExtension_toElementary_modTwo (by decide : 3 ≤ 5)),
    ⟨unstableK2EquivSchurMultiplier (ZMod 2) (by decide : 5 ≤ 5)
      (isCentralExtension_toElementary_modTwo (by decide : 3 ≤ 5))⟩⟩

/-- Unconditional base case under standard Lean axioms: over any finite associative unital ring `R`
and for every `n : ℕ`, `PaperLib.Algebra.KTheory.UnstableSteinbergGroup n R` has a finite Steinberg
generator set
and finite Steinberg relator set, hence is finitely presented. -/
theorem isFinitelyPresented_unstableSteinbergGroup_of_finite (R : Type u) [Ring R] [Finite R]
    (n : ℕ) : Group.IsFinitelyPresented (PaperLib.Algebra.KTheory.UnstableSteinbergGroup n R) := by
  classical
  cases nonempty_fintype R
  let Gen := PaperLib.Algebra.KTheory.IndexedSteinbergGen (Fin n) R
  have : Fintype Gen := Fintype.ofEquiv ({p : Fin n × Fin n // p.1 ≠ p.2} × R)
    { toFun := fun x ↦ ⟨x.1.property, x.2⟩, invFun := fun g ↦ (⟨(g.row, g.col), g.ne⟩, g.val),
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  let m : ℕ := Fintype.card Gen
  let e : Fin m ≃ Gen := (Fintype.equivFin Gen).symm
  let ι : FreeGroup (Fin m) →* FreeGroup Gen := FreeGroup.map e
  let ιInv : FreeGroup Gen →* FreeGroup (Fin m) := FreeGroup.map e.symm
  have hι_inv : ∀ w : FreeGroup Gen, ι (ιInv w) = w := fun w ↦ by
    have hcomp : ι.comp ιInv = MonoidHom.id _ := by
      ext g
      simp [ι, ιInv]
    exact DFunLike.congr_fun hcomp w
  have hιInv_inv : ∀ u : FreeGroup (Fin m), ιInv (ι u) = u := fun u ↦ by
    have hcomp : ιInv.comp ι = MonoidHom.id _ := by
      ext i
      simp [ι, ιInv]
    exact DFunLike.congr_fun hcomp u
  have hι_surj : Function.Surjective ι := fun w ↦ ⟨ιInv w, hι_inv w⟩
  let π : FreeGroup (Fin m) →* PaperLib.Algebra.KTheory.UnstableSteinbergGroup n R :=
    (PresentedGroup.mk (stRelSet (Fin n) R)).comp ι
  have hπ_surj : Function.Surjective π :=
    (QuotientGroup.mk'_surjective _).comp hι_surj
  have hrel_fin : (stRelSet (Fin n) R).Finite := by
    let P2 := {p : Fin n × Fin n // p.1 ≠ p.2}
    let S1 : Set (FreeGroup Gen) :=
      Set.range fun q : P2 × R × R ↦
        FreeGroup.of (PaperLib.Algebra.KTheory.IndexedSteinbergGen.mk q.1.property q.2.1) *
          FreeGroup.of (PaperLib.Algebra.KTheory.IndexedSteinbergGen.mk q.1.property q.2.2) *
          (FreeGroup.of (PaperLib.Algebra.KTheory.IndexedSteinbergGen.mk q.1.property (q.2.1 +
              q.2.2)))⁻¹
    let P4 := {q : P2 × P2 // q.1.val.2 ≠ q.2.val.1 ∧ q.1.val.1 ≠ q.2.val.2}
    let S2 : Set (FreeGroup Gen) :=
      Set.range fun q : P4 × R × R ↦
        ⁅FreeGroup.of (PaperLib.Algebra.KTheory.IndexedSteinbergGen.mk q.1.val.1.property q.2.1),
          FreeGroup.of (PaperLib.Algebra.KTheory.IndexedSteinbergGen.mk q.1.val.2.property q.2.2)⁆
    let P3 := {t : Fin n × Fin n × Fin n // t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2}
    let S3 : Set (FreeGroup Gen) :=
      Set.range fun q : P3 × R × R ↦
        ⁅FreeGroup.of (PaperLib.Algebra.KTheory.IndexedSteinbergGen.mk q.1.property.1 q.2.1),
          FreeGroup.of (PaperLib.Algebra.KTheory.IndexedSteinbergGen.mk q.1.property.2.1 q.2.2)⁆ *
          (FreeGroup.of (PaperLib.Algebra.KTheory.IndexedSteinbergGen.mk q.1.property.2.2 (q.2.1 *
          q.2.2)))⁻¹
    have hfin : (S1 ∪ S2 ∪ S3).Finite :=
      ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)
    refine hfin.subset ?_
    intro w hw
    rw [stRelSet_def] at hw
    rcases hw with (⟨i, j, hij, r, s, rfl⟩ | ⟨i, j, k, l, hij, hkl, hjk, hil, r, s, rfl⟩) |
      ⟨i, j, k, hij, hjk, hik, r, s, rfl⟩
    · exact Or.inl (Or.inl ⟨(⟨(i, j), hij⟩, r, s), rfl⟩)
    · exact Or.inl (Or.inr ⟨(⟨(⟨(i, j), hij⟩, ⟨(k, l), hkl⟩), ⟨hjk, hil⟩⟩, r, s), rfl⟩)
    · exact Or.inr ⟨(⟨(i, j, k), ⟨hij, hjk, hik⟩⟩, r, s), rfl⟩
  let Rset : Set (FreeGroup (Fin m)) := ιInv '' stRelSet (Fin n) R
  refine Group.IsFinitelyPresented.of_surjective π hπ_surj ⟨Rset, hrel_fin.image ιInv, ?_⟩
  have hmap_nc : (Subgroup.normalClosure Rset).map ι =
      Subgroup.normalClosure (stRelSet (Fin n) R) := by
    rw [Subgroup.map_normalClosure Rset ι hι_surj]
    congr 1
    ext w
    simp only [Rset, Set.mem_image]
    exact ⟨fun ⟨u, ⟨w', hw', hu⟩, hw⟩ ↦ by rwa [← hw, ← hu, hι_inv],
      fun hw ↦ ⟨ιInv w, ⟨w, hw, rfl⟩, hι_inv w⟩⟩
  ext u
  have hker_mk :
      (PresentedGroup.mk (stRelSet (Fin n) R)).ker =
        Subgroup.normalClosure (stRelSet (Fin n) R) :=
    QuotientGroup.ker_mk' _
  have hπ_iff : u ∈ π.ker ↔ ι u ∈ Subgroup.normalClosure (stRelSet (Fin n) R) := by
    rw [← hker_mk, MonoidHom.mem_ker, MonoidHom.mem_ker]
    rfl
  rw [hπ_iff, ← hmap_nc, Subgroup.mem_map]
  exact ⟨fun hu ↦ ⟨u, hu, rfl⟩, fun ⟨u', hu', heq⟩ ↦ by
    have : u' = u := by rw [← hιInv_inv u', ← hιInv_inv u, heq]
    exact this ▸ hu'⟩

/-- Unconditional base case under standard Lean axioms: `K₂(𝔽₂) = 1`
(`Subsingleton (PaperLib.Algebra.KTheory.AlgebraicK2 (ZMod 2))`), deduced from the direct-limit
presentation of
`SteinbergGroup (ZMod 2)` and `subsingleton_unstableK2_modTwo`. -/
theorem subsingleton_algebraicK2_modTwo :
    Subsingleton (PaperLib.Algebra.KTheory.AlgebraicK2 (ZMod 2)) := by
  refine subsingleton_of_forall_eq 1 fun ⟨x, hx⟩ ↦ Subtype.ext ?_
  obtain ⟨d, hd⟩ := (PaperLib.Algebra.KTheory.SteinbergGroup.directLimitEquiv (ZMod 2)).surjective x
  obtain ⟨⟨n, y⟩, rfl⟩ := Quot.exists_rep d
  change PaperLib.Algebra.KTheory.SteinbergGroup.directLimitEquiv (ZMod 2) ⟦⟨n, y⟩⟧ = x at hd
  rw [PaperLib.Algebra.KTheory.SteinbergGroup.directLimitEquiv_mk] at hd
  let m : ℕ := max n 3
  have hnm : n ≤ m := le_max_left n 3
  have hm3 : 3 ≤ m := le_max_right n 3
  let y' : PaperLib.Algebra.KTheory.UnstableSteinbergGroup m (ZMod 2) :=
    PaperLib.Algebra.KTheory.UnstableSteinbergGroup.stabilize hnm y
  have hy' : PaperLib.Algebra.KTheory.SteinbergGroup.ofUnstable (ZMod 2) m y' = x := by
    rw [← hd]
    exact PaperLib.Algebra.KTheory.SteinbergGroup.ofUnstable_stabilize hnm y
  have hstab : PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL (ZMod 2)
      (PaperLib.Algebra.KTheory.SteinbergGroup.ofUnstable (ZMod 2) m y') =
      TauCeti.StableGeneralLinearGroup.of (ZMod 2) m
        ((TauCeti.elementarySubgroup (Fin m) (ZMod 2)).subtype
          (toElementary m (ZMod 2) y')) := by
    have hcomp :
        (PaperLib.Algebra.KTheory.SteinbergGroup.toStableGL (ZMod 2)).comp
          (PaperLib.Algebra.KTheory.SteinbergGroup.ofUnstable (ZMod 2) m) =
        ((TauCeti.StableGeneralLinearGroup.of (ZMod 2) m).comp
          (TauCeti.elementarySubgroup (Fin m) (ZMod 2)).subtype).comp
          (toElementary m (ZMod 2)) := by
      ext i j hij r
      simp only [MonoidHom.comp_apply, PaperLib.Algebra.KTheory.SteinbergGroup.ofUnstable_gen,
        Subgroup.coe_subtype, toElementary_gen]
      exact SteinbergGroup.toStableGL_gen_of_lt i.isLt j.isLt (Fin.val_injective.ne hij) r
    exact DFunLike.congr_fun hcomp y'
  have hgl1 : TauCeti.StableGeneralLinearGroup.of (ZMod 2) m
      ((TauCeti.elementarySubgroup (Fin m) (ZMod 2)).subtype (toElementary m (ZMod 2) y')) = 1 := by
    rw [← hstab, hy']
    exact MonoidHom.mem_ker.mp hx
  have hel1 : (TauCeti.elementarySubgroup (Fin m) (ZMod 2)).subtype
      (toElementary m (ZMod 2) y') = 1 :=
    TauCeti.StableGeneralLinearGroup.of_injective m (by simpa only [map_one] using hgl1)
  have hy'_ker : y' ∈ (toElementary m (ZMod 2)).ker :=
    MonoidHom.mem_ker.mpr (Subtype.ext (by simpa using hel1))
  have hsub := subsingleton_unstableK2_modTwo hm3
  have hy'1 : (⟨y', hy'_ker⟩ : UnstableK2 m (ZMod 2)) = 1 := hsub.elim _ _
  have hy'val : y' = 1 := congrArg Subtype.val hy'1
  change x = 1
  rw [← hy', hy'val, map_one]

/-- Hypothesis-sharpness witness under standard Lean axioms: dropping `[Ring.IsFinitelyPresented R]`
in Krstić–McCool's theorem fails at every rank `n ≥ 2` (in particular for `n ≥ 4`), since
`UnstableSteinbergGroup n ℚ` is not even finitely generated. -/
theorem not_isFinitelyPresented_unstableSteinbergGroup_rat {n : ℕ} (hn : 2 ≤ n) :
    ¬ Group.IsFinitelyPresented (PaperLib.Algebra.KTheory.UnstableSteinbergGroup n ℚ) := by
  classical
  intro hfp
  obtain ⟨m, φ, hφ_surj, _⟩ := hfp.out
  let ψ : FreeGroup (Fin m) →* GL (Fin n) ℚ :=
    (TauCeti.elementarySubgroup (Fin n) ℚ).subtype.comp ((toElementary n ℚ).comp φ)
  let genGL : Fin m → GL (Fin n) ℚ := fun k ↦ ψ (FreeGroup.of k)
  let denMat (M : Matrix (Fin n) (Fin n) ℚ) : ℕ :=
    ∏ p : Fin n × Fin n, (M p.1 p.2).den
  have hdenMat_pos (M : Matrix (Fin n) (Fin n) ℚ) : 0 < denMat M :=
    Finset.prod_pos fun p _ ↦ (M p.1 p.2).pos
  have hdenMat_clear (M : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
      ∃ a : ℤ, M i j * (denMat M : ℚ) = (a : ℚ) := by
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem
      (fun p : Fin n × Fin n ↦ (M p.1 p.2).den) (Finset.mem_univ (i, j))
    refine ⟨(M i j).num * (q : ℤ), ?_⟩
    have hd_ne : ((M i j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (M i j).den_nz
    have hD_eq : (denMat M : ℚ) = (((M i j).den * q : ℕ) : ℚ) := by
      dsimp only [denMat]
      rw [hq]
    calc
      M i j * (denMat M : ℚ)
          = (((M i j).num : ℚ) / ((M i j).den : ℚ)) * (denMat M : ℚ) :=
        congrArg (· * (denMat M : ℚ)) (Rat.num_div_den (M i j)).symm
      _ = (((M i j).num : ℚ) / ((M i j).den : ℚ)) * (((M i j).den * q : ℕ) : ℚ) := by
        rw [hD_eq]
      _ = (((M i j).num * (q : ℤ) : ℤ) : ℚ) := by
        push_cast
        field_simp [hd_ne]
  let D : ℕ := ∏ k : Fin m, (denMat (genGL k).val * denMat (genGL k).inv)
  have hD_pos : 0 < D := Finset.prod_pos fun k _ ↦
    Nat.mul_pos (hdenMat_pos (genGL k).val) (hdenMat_pos (genGL k).inv)
  have hentry_clear (M : Matrix (Fin n) (Fin n) ℚ) (hM : denMat M ∣ D) (i j : Fin n) :
      ∃ a : ℤ, M i j * (D : ℚ) = (a : ℚ) := by
    obtain ⟨q, hq⟩ := hM
    obtain ⟨a₀, ha₀⟩ := hdenMat_clear M i j
    refine ⟨a₀ * (q : ℤ), ?_⟩
    have hD_eq : (D : ℚ) = ((denMat M : ℚ) * (q : ℚ)) := by exact_mod_cast hq
    calc
      M i j * (D : ℚ) = (M i j * (denMat M : ℚ)) * (q : ℚ) := by rw [hD_eq, mul_assoc]
      _ = ((a₀ * (q : ℤ) : ℤ) : ℚ) := by rw [ha₀]; push_cast; rfl
  let P : FreeGroup (Fin m) → Prop := fun w ↦
    ∃ t : ℕ, ∀ i j : Fin n, ∃ a : ℤ, ((ψ w : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ) i j *
      (D : ℚ) ^ t = (a : ℚ)
  have hP : ∀ w : FreeGroup (Fin m), P w := by
    intro w
    refine @FreeGroup.induction_on _ P w ?_ ?_ ?_ ?_
    · refine ⟨0, fun i j ↦ ?_⟩
      by_cases hij : i = j
      · subst hij; exact ⟨1, by simp⟩
      · exact ⟨0, by simp [hij]⟩
    · intro k
      have hdvd : denMat (genGL k).val ∣ D :=
        dvd_trans ⟨denMat (genGL k).inv, rfl⟩
          (Finset.dvd_prod_of_mem (fun l : Fin m ↦ denMat (genGL l).val * denMat (genGL l).inv)
            (Finset.mem_univ k))
      refine ⟨1, fun i j ↦ ?_⟩
      obtain ⟨a, ha⟩ := hentry_clear (genGL k).val hdvd i j
      exact ⟨a, by simpa [genGL, pow_one] using ha⟩
    · intro k _
      have hdvd : denMat (genGL k).inv ∣ D :=
        dvd_trans ⟨denMat (genGL k).val, Nat.mul_comm _ _⟩
          (Finset.dvd_prod_of_mem (fun l : Fin m ↦ denMat (genGL l).val * denMat (genGL l).inv)
            (Finset.mem_univ k))
      refine ⟨1, fun i j ↦ ?_⟩
      obtain ⟨a, ha⟩ := hentry_clear (genGL k).inv hdvd i j
      refine ⟨a, ?_⟩
      have hinv : ((ψ (FreeGroup.of k)⁻¹ : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ) =
          (genGL k).inv := by
        rw [map_inv]
        rfl
      rw [hinv, pow_one]
      exact ha
    · intro u v ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
      choose a₁ ha₁ using ht₁
      choose a₂ ha₂ using ht₂
      refine ⟨t₁ + t₂, fun i j ↦ ⟨∑ l : Fin n, a₁ i l * a₂ l j, ?_⟩⟩
      rw [map_mul, Units.val_mul, Matrix.mul_apply, Finset.sum_mul]
      push_cast
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      calc
        ((ψ u : Matrix (Fin n) (Fin n) ℚ) i l * (ψ v : Matrix (Fin n) (Fin n) ℚ) l j) *
            (D : ℚ) ^ (t₁ + t₂)
            = ((ψ u : Matrix (Fin n) (Fin n) ℚ) i l * (D : ℚ) ^ t₁) *
                ((ψ v : Matrix (Fin n) (Fin n) ℚ) l j * (D : ℚ) ^ t₂) := by
          rw [pow_add]
          ring
        _ = (a₁ i l : ℚ) * (a₂ l j : ℚ) := by rw [ha₁ i l, ha₂ l j]
  obtain ⟨p, hp_gt, hp_prime⟩ := Nat.exists_infinite_primes (D + 1)
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  let i₀ : Fin n := ⟨0, by omega⟩
  let j₁ : Fin n := ⟨1, by omega⟩
  have hij01 : i₀ ≠ j₁ := Fin.ne_of_val_ne (show (0 : ℕ) ≠ 1 by decide)
  obtain ⟨w, hw⟩ := hφ_surj (IndexedSteinbergGroup.gen hij01 ((1 : ℚ) / (p : ℚ)))
  obtain ⟨t, ht⟩ := hP w
  obtain ⟨a, ha⟩ := ht i₀ j₁
  have hψw : ψ w = TauCeti.transvectionUnit hij01 ((1 : ℚ) / (p : ℚ)) := by
    change ((toElementary n ℚ (φ w)) : GL (Fin n) ℚ) = _
    rw [hw, toElementary_gen]
  have hentry : ((ψ w : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ) i₀ j₁ = (1 : ℚ) / (p : ℚ) := by
    rw [hψw, TauCeti.coe_transvectionUnit_eq_one_add_single, Matrix.add_apply,
      Matrix.one_apply_ne hij01, Matrix.single_apply_same, zero_add]
  rw [hentry] at ha
  have hdivZ : ((D : ℤ) ^ t) = a * (p : ℤ) := by
    apply Int.cast_injective (α := ℚ)
    calc
      (((D : ℤ) ^ t : ℤ) : ℚ) = ((1 : ℚ) / (p : ℚ) * (D : ℚ) ^ t) * (p : ℚ) := by
        push_cast
        field_simp [hpQ]
      _ = (a : ℚ) * (p : ℚ) := by rw [ha]
      _ = ((a * (p : ℤ) : ℤ) : ℚ) := by push_cast; rfl
  have hp_dvd_pow : p ∣ D ^ t := by
    rw [← Int.ofNat_dvd]
    exact ⟨a, by simpa [mul_comm] using hdivZ⟩
  have hp_le : p ≤ D := Nat.le_of_dvd hD_pos (hp_prime.dvd_of_dvd_pow hp_dvd_pow)
  omega

end AlgebraicKTheory

end
