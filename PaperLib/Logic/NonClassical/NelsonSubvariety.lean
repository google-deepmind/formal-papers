/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.NonClassical.NelsonTwist
public import Mathlib.Data.List.TFAE

import Mathlib.Order.Heyting.Regular
import Mathlib.Tactic.TFAE

/-!
# Normal and $\varphi$-Regular Subvarieties of Nelson Lattices

Develops the Busaniche–Cignoli unary term operators (`Order.NelsonLattice.nabla`,
`Order.NelsonLattice.delta`, `Order.NelsonLattice.phi`), their twist-structure coordinate
formulas, the fixed-point $\varphi$-regular quotient (`Order.NelsonLattice.PhiAlg`,
`Order.NelsonLattice.phiHom`), the four-way dense-filter characterization
(`Order.denseFilter_tfae`), normal and $\varphi$-regular Nelson lattices
(`Order.NelsonLattice.IsNormal`, `Order.NelsonLattice.IsPhiRegular`), Stone's identity, and
finite separating witnesses (`Order.AsNelson`, `Order.NelsonThree`). All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Order.NelsonLattice.nabla`, `Order.NelsonLattice.delta`, `Order.NelsonLattice.phi`:
  Busaniche–Cignoli unary term operators on a Nelson lattice `A`.
* `Order.NelsonLattice.PhiAlg`: the Nelson lattice $A_\varphi$ of fixed points of `phi` with
  induced meet and join `phi (u ⊓ v)` and `phi (u ⊔ v)`.
* `Order.NelsonLattice.phiHom`: canonical surjective Nelson lattice homomorphism
  `A → PhiAlg A`.
* `Order.NelsonLattice.IsNormal`: predicate characterizing normal Nelson lattices (`nabla x =
  delta x`).
* `Order.NelsonLattice.IsPhiRegular`: predicate characterizing $\varphi$-regular Nelson lattices
  (`phi` preserves binary joins and meets).
* `Order.NelsonLattice.phiSubalgebra`, `Order.NelsonLattice.phiEndo`: the subalgebra of
  `phi`-fixed points and endomorphism `phi : A → A` when `A` is `phi`-regular.

## Main results

* `Order.compl_himp_self`, `Order.denseFilter_tfae`: four-way dense-filter characterization for
  disjoint pairs in a Heyting algebra (Busaniche–Cignoli Lemma 6.2).
* `Order.NelsonTwist.fst_nabla`, `Order.NelsonTwist.snd_nabla`, `Order.NelsonTwist.fst_delta`,
  `Order.NelsonTwist.snd_delta`, `Order.NelsonTwist.fst_phi`, `Order.NelsonTwist.snd_phi`:
  coordinate formulas in `Order.NelsonTwist F`.
* `Order.NelsonLattice.phi_idem`, `Order.NelsonLattice.phi_mul`, `Order.NelsonLattice.phi_himp`,
  `Order.NelsonLattice.phi_sup_phi`, `Order.NelsonLattice.phi_inf_phi`,
  `Order.NelsonLattice.nabla_eq_sneg_sq_himp_sq`, `Order.NelsonLattice.delta_eq_sneg_himp_sq`:
  algebraic identities governing `phi`, `nabla`, and `delta`.
* `Order.NelsonLattice.PhiAlg.phi_eq_self`, `Order.NelsonLattice.phiHom_surjective`:
  structure and quotient surjectivity of `PhiAlg A` (Busaniche–Cignoli Theorem 5.4).
* `Order.NelsonLattice.isNormal_iff_equiv`, `Order.NelsonLattice.isNormal_nelsonTwist_iff`,
  `Order.NelsonLattice.isNormal_iff_exists_twist_denseBooleanFilter`: characterizations of normal
  Nelson lattices via equations and twist-structures over `Order.denseBooleanFilter H`
  (Busaniche–Cignoli Theorem 6.3).
* `Order.NelsonLattice.isPhiRegular_iff_sup`, `Order.NelsonLattice.isPhiRegular_iff_inf`,
  `Order.NelsonLattice.isPhiRegular_iff_heyting_stone`,
  `Order.NelsonLattice.isPhiRegular_iff_stone_eq`, `Order.NelsonLattice.PhiAlg.isPhiRegular`:
  Stone's-identity characterizations of $\varphi$-regularity (Busaniche–Cignoli Theorem 5.12).
* `Order.NelsonLattice.exists_nontrivial_isNormal`,
  `Order.NelsonLattice.exists_nontrivial_not_isNormal`,
  `Order.NelsonLattice.exists_nontrivial_isNormal_not_isPhiRegular`: separating finite witnesses
  showing independence of normality and $\varphi$-regularity.

## References

* M. Busaniche and R. Cignoli, "Constructive logic with strong negation as a substructural
  logic," *J. Logic Comput.* **20** (2010), no. 4, 761–793,
  `doi:10.1093/logcom/exn081`.
* A. Sendlewski, "Nelson algebras through Heyting ones: I," *Studia Logica* **49** (1990),
  no. 1, 105–126, `doi:10.1007/bf00401557`.
* N. Galatos, P. Jipsen, T. Kowalski, and H. Ono, *Residuated Lattices: An Algebraic Glimpse at
  Substructural Logics*, Studies in Logic and the Foundations of Mathematics, Elsevier, 2007,
  ISBN `978-0-444-52141-5`, `doi:10.1016/s0049-237x(07)x8002-9`.
* S. P. Odintsov (2004), On representation of N4-lattices, Studia Logica 76(3):385-405 —
  Odintsov's subalgebra theorem in NelsonTwist.lean lacks a bibliographic citation.
* Paula Menchón, Ricardo O. Rodriguez, *Twist-structures isomorphic to modal Nelson lattices*,
  arXiv:2504.08109 (2025) (source licensed under CC BY 4.0).

## Tags

Nelson lattice, normal Nelson lattice, phi-regular, dense filter, Stone identity, twist-structure
-/

public section
namespace Order
open FLewAlgebra

/-- In any Heyting algebra, `xᶜ ⇨ x = xᶜᶜ`. -/
theorem compl_himp_self {H : Type*} [HeytingAlgebra H] (x : H) : xᶜ ⇨ x = xᶜᶜ :=
  le_antisymm
    (le_compl_iff_disjoint_right.mpr
      (disjoint_iff.mpr (le_bot_iff.mp ((le_inf himp_inf_le inf_le_right).trans
        (inf_compl_self x).le))))
    (le_himp_iff.mpr ((compl_inf_self xᶜ).le.trans bot_le))

/-- Busaniche–Cignoli Lemma 6.2: four-way characterization of membership of `x ⊔ y` in the dense
filter when `x ⊓ y = ⊥`. -/
theorem denseFilter_tfae {H : Type*} [HeytingAlgebra H] (x y : H) :
    List.TFAE [x ⊓ y = ⊥ ∧ x ⊔ y ∈ denseFilter H, x ⊓ y = ⊥ ∧ xᶜ ⊓ yᶜ = ⊥,
      xᶜ = yᶜᶜ, xᶜ ⇨ x = yᶜ] := by
  -- Step 1: Close the forward implications `(1) → (2) → (3) → (4)`.
  tfae_have 1 → 2 := fun ⟨hxy, hm⟩ ↦ by
    refine ⟨hxy, ?_⟩
    simpa [compl_sup] using mem_denseFilter_iff.mp hm
  tfae_have 2 → 3 := fun ⟨hxy, hc⟩ ↦ by
    refine le_antisymm (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr hc)) ?_
    have hyx : y ≤ xᶜ := le_compl_iff_disjoint_left.mpr (disjoint_iff.mpr hxy)
    have hccc := compl_le_compl (compl_le_compl hyx)
    rwa [compl_compl_compl] at hccc
  tfae_have 3 → 4 := fun h ↦ by
    rw [compl_himp_self, ← compl_compl_compl y, ← h]
  -- Step 2: Close the backward implication `(4) → (1)`.
  tfae_have 4 → 1 := fun h ↦ by
    have hxy : x ⊓ y = ⊥ := disjoint_iff.mp (le_compl_iff_disjoint_right.mp (h ▸ le_himp))
    have hcc : xᶜᶜ = yᶜ := by rwa [← compl_himp_self]
    refine ⟨hxy, mem_denseFilter_iff.mpr ?_⟩
    rw [compl_sup, ← hcc, inf_compl_self]
  tfae_finish

namespace NelsonLattice
section UnaryOps
variable {A : Type*} [NelsonLattice A]

/-- Busaniche–Cignoli operator `∇ a := sneg ((sneg (a ^ 2)) ^ 2)`. -/
def nabla (a : A) : A := sneg ((sneg (a ^ 2)) ^ 2)

/-- Function-level definitional identity for `Order.NelsonLattice.nabla`. -/
lemma nabla_def : (nabla : A → A) = fun a ↦ sneg ((sneg (a ^ 2)) ^ 2) := by rfl

/-- Pointwise definitional identity for `Order.NelsonLattice.nabla`. -/
@[grind =] lemma nabla_eq (a : A) : nabla a = sneg ((sneg (a ^ 2)) ^ 2) := by rfl

/-- Busaniche–Cignoli operator `Δ a := (sneg ((sneg a) ^ 2)) ^ 2`. -/
def delta (a : A) : A := (sneg ((sneg a) ^ 2)) ^ 2

/-- Function-level definitional identity for `Order.NelsonLattice.delta`. -/
lemma delta_def : (delta : A → A) = fun a ↦ (sneg ((sneg a) ^ 2)) ^ 2 := by rfl

/-- Pointwise definitional identity for `Order.NelsonLattice.delta`. -/
@[grind =] lemma delta_eq (a : A) : delta a = (sneg ((sneg a) ^ 2)) ^ 2 := by rfl

/-- Busaniche–Cignoli double-negation operator `φ a := delta a ⊓ (nabla (a ⊔ sneg a) ⊔ a)`. -/
def phi (a : A) : A := delta a ⊓ (nabla (a ⊔ sneg a) ⊔ a)

/-- Function-level definitional identity for `Order.NelsonLattice.phi`. -/
lemma phi_def : (phi : A → A) = fun a ↦ delta a ⊓ (nabla (a ⊔ sneg a) ⊔ a) := by rfl

/-- Pointwise definitional identity for `Order.NelsonLattice.phi`. -/
@[grind =] lemma phi_eq (a : A) : phi a = delta a ⊓ (nabla (a ⊔ sneg a) ⊔ a) := by rfl

/-- Strong negation conjugates `nabla` to `delta`. -/
theorem sneg_nabla_sneg (a : A) : sneg (nabla (sneg a)) = delta a := by
  rw [nabla_eq, delta_eq, sneg_sneg]

/-- Strong negation conjugates `delta` to `nabla`. -/
theorem sneg_delta_sneg (a : A) : sneg (delta (sneg a)) = nabla a := by
  rw [delta_eq, nabla_eq, sneg_sneg]

end UnaryOps
end NelsonLattice

namespace NelsonHom
variable {A B : Type*} [NelsonLattice A] [NelsonLattice B]

/-- Every Nelson homomorphism preserves `Order.NelsonLattice.nabla`. -/
@[simp] theorem map_nabla (f : NelsonHom A B) (a : A) :
    f (NelsonLattice.nabla a) = NelsonLattice.nabla (f a) := by
  simp [NelsonLattice.nabla_eq, f.map_sneg, f.map_pow]

/-- Every Nelson homomorphism preserves `Order.NelsonLattice.delta`. -/
@[simp] theorem map_delta (f : NelsonHom A B) (a : A) :
    f (NelsonLattice.delta a) = NelsonLattice.delta (f a) := by
  simp [NelsonLattice.delta_eq, f.map_sneg, f.map_pow]

/-- Every Nelson homomorphism preserves `Order.NelsonLattice.phi`. -/
@[simp] theorem map_phi (f : NelsonHom A B) (a : A) :
    f (NelsonLattice.phi a) = NelsonLattice.phi (f a) := by
  simp [NelsonLattice.phi_eq, f.map_inf, f.map_sup, f.map_sneg, f.map_delta, f.map_nabla]

end NelsonHom

namespace NelsonEquiv
variable {A B : Type*} [NelsonLattice A] [NelsonLattice B]

/-- Every Nelson isomorphism preserves powers `· ^ n`. -/
@[simp] theorem map_pow (e : NelsonEquiv A B) (a : A) (n : ℕ) : e (a ^ n) = e a ^ n :=
  e.toNelsonHom.map_pow a n

/-- Every Nelson isomorphism preserves `Order.NelsonLattice.nabla`. -/
@[simp] theorem map_nabla (e : NelsonEquiv A B) (a : A) :
    e (NelsonLattice.nabla a) = NelsonLattice.nabla (e a) :=
  e.toNelsonHom.map_nabla a

/-- Every Nelson isomorphism preserves `Order.NelsonLattice.delta`. -/
@[simp] theorem map_delta (e : NelsonEquiv A B) (a : A) :
    e (NelsonLattice.delta a) = NelsonLattice.delta (e a) :=
  e.toNelsonHom.map_delta a

/-- Every Nelson isomorphism preserves `Order.NelsonLattice.phi`. -/
@[simp] theorem map_phi (e : NelsonEquiv A B) (a : A) :
    e (NelsonLattice.phi a) = NelsonLattice.phi (e a) :=
  e.toNelsonHom.map_phi a

end NelsonEquiv

namespace NelsonTwist
section TwistUnaryOps
variable {H : Type*} [HeytingAlgebra H] {F : BooleanFilter H}

/-- First coordinate of `nabla p` in a Nelson twist-structure is `p.fstᶜᶜ`. -/
@[simp, grind =] theorem fst_nabla (p : NelsonTwist F) :
    (NelsonLattice.nabla p).fst = p.fstᶜᶜ := by
  rw [NelsonLattice.nabla_eq, fst_sneg, snd_sq, fst_sneg, snd_sq]

/-- Second coordinate of `nabla p` in a Nelson twist-structure is `p.fstᶜ`. -/
@[simp, grind =] theorem snd_nabla (p : NelsonTwist F) :
    (NelsonLattice.nabla p).snd = p.fstᶜ := by
  rw [NelsonLattice.nabla_eq, snd_sneg, fst_sq, fst_sneg, snd_sq]

/-- First coordinate of `delta p` in a Nelson twist-structure is `p.sndᶜ`. -/
@[simp, grind =] theorem fst_delta (p : NelsonTwist F) :
    (NelsonLattice.delta p).fst = p.sndᶜ := by
  rw [← NelsonLattice.sneg_nabla_sneg, fst_sneg, snd_nabla, fst_sneg]

/-- Second coordinate of `delta p` in a Nelson twist-structure is `p.sndᶜᶜ`. -/
@[simp, grind =] theorem snd_delta (p : NelsonTwist F) :
    (NelsonLattice.delta p).snd = p.sndᶜᶜ := by
  rw [← NelsonLattice.sneg_nabla_sneg, snd_sneg, fst_nabla, fst_sneg]

private lemma fst_phi_aux {x y : H} (hxy : x ⊓ y = ⊥) : yᶜ ⊓ ((x ⊔ y)ᶜᶜ ⊔ x) = xᶜᶜ := by
  rw [sup_eq_left.mpr (le_sup_left.trans le_compl_compl)]
  refine le_antisymm ?_ (le_inf ?_ (compl_le_compl (compl_le_compl le_sup_left)))
  · have h1 : (yᶜ ⊓ (x ⊔ y)ᶜᶜ) ⊓ xᶜ ≤ (x ⊔ y)ᶜ := by
      rw [compl_sup]
      exact le_inf inf_le_right (inf_le_left.trans inf_le_left)
    exact le_compl_iff_disjoint_right.mpr
      (disjoint_iff.mpr (le_bot_iff.mp ((le_inf h1 (inf_le_left.trans inf_le_right)).trans
        (inf_compl_self _).le)))
  · have hle : x ≤ yᶜ := le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr hxy)
    have hcc := compl_le_compl (compl_le_compl hle)
    rwa [compl_compl_compl] at hcc

/-- First coordinate of `phi p` in a Nelson twist-structure is `p.fstᶜᶜ`. -/
@[simp, grind =] theorem fst_phi (p : NelsonTwist F) :
    (NelsonLattice.phi p).fst = p.fstᶜᶜ := by
  rw [NelsonLattice.phi_eq, fst_inf, fst_delta, fst_sup, fst_nabla, fst_sup, fst_sneg]
  exact fst_phi_aux p.disjoint

/-- Second coordinate of `phi p` in a Nelson twist-structure is `p.sndᶜᶜ`. -/
@[simp, grind =] theorem snd_phi (p : NelsonTwist F) :
    (NelsonLattice.phi p).snd = p.sndᶜᶜ := by
  rw [NelsonLattice.phi_eq, snd_inf, snd_delta, snd_sup, snd_nabla, fst_sup, fst_sneg]
  have hle : (p.fst ⊔ p.snd)ᶜ ⊓ p.snd ≤ ⊥ :=
    (inf_le_inf_right p.snd (compl_le_compl le_sup_right)).trans (compl_inf_self p.snd).le
  rw [le_bot_iff.mp hle, sup_bot_eq]

private lemma twist_sneg_sq_himp_sq (p : NelsonTwist F) :
    sneg (p ^ 2) ⇨ p ^ 2 = NelsonLattice.nabla p :=
  ext (by simp [compl_himp_self]) (by simp)

private lemma himp_eq_compl_of_disjoint {x y : H} (hxy : x ⊓ y = ⊥) : y ⇨ x = yᶜ :=
  le_antisymm
    (le_compl_iff_disjoint_right.mpr
      (disjoint_iff.mpr (le_bot_iff.mp ((le_inf himp_inf_le inf_le_right).trans hxy.le))))
    (le_himp_iff.mpr ((compl_inf_self y).le.trans bot_le))

private lemma twist_sneg_himp_sq (p : NelsonTwist F) :
    (sneg p ⇨ p) ^ 2 = NelsonLattice.delta p := by
  have heq := himp_eq_compl_of_disjoint p.disjoint
  exact ext (by simp [heq]) (by simp [heq])

private lemma twist_sq_mul_sneg_phi (p : NelsonTwist F) :
    p ^ 2 * sneg (NelsonLattice.phi p) = ⊥ := by
  have hle : p.snd ≤ p.fstᶜ := le_compl_iff_disjoint_left.mpr (disjoint_iff.mpr p.disjoint)
  have hle2 : p.sndᶜᶜ ≤ p.fstᶜ := by
    have hcc := compl_le_compl (compl_le_compl hle)
    rwa [compl_compl_compl] at hcc
  refine ext ?_ (by simp [le_compl_compl, hle2])
  simp only [fst_mul, fst_sq, fst_sneg, snd_phi, fst_bot]
  exact le_bot_iff.mp ((inf_le_inf_left _ hle2).trans (inf_compl_self _).le)

end TwistUnaryOps
end NelsonTwist

namespace NelsonLattice
section PhiIdentities
variable {A : Type*} [NelsonLattice A]

private lemma eq_of_canonicalEquiv {a b : A}
    (h : NelsonTwist.canonicalEquiv A a = NelsonTwist.canonicalEquiv A b) : a = b :=
  EquivLike.injective (NelsonTwist.canonicalEquiv A) h

/-- `phi` is idempotent on every Nelson lattice. -/
@[simp, grind =] theorem phi_idem (a : A) : phi (phi a) = phi a :=
  eq_of_canonicalEquiv (NelsonTwist.ext
    (by simp [compl_compl_compl]) (by simp [compl_compl_compl]))

/-- `phi` fixes `nabla a`. -/
@[simp, grind =] theorem phi_nabla (a : A) : phi (nabla a) = nabla a :=
  eq_of_canonicalEquiv (NelsonTwist.ext
    (by simp [compl_compl_compl]) (by simp [compl_compl_compl]))

/-- `phi` fixes `delta a`. -/
@[simp, grind =] theorem phi_delta (a : A) : phi (delta a) = delta a :=
  eq_of_canonicalEquiv (NelsonTwist.ext
    (by simp [compl_compl_compl]) (by simp [compl_compl_compl]))

/-- `phi` fixes `⊤`. -/
@[simp, grind =] theorem phi_top : phi (⊤ : A) = ⊤ :=
  eq_of_canonicalEquiv (NelsonTwist.ext (by simp) (by simp))

/-- `phi` fixes `⊥`. -/
@[simp, grind =] theorem phi_bot : phi (⊥ : A) = ⊥ :=
  eq_of_canonicalEquiv (NelsonTwist.ext (by simp) (by simp))

/-- `phi` fixes `1`. -/
theorem phi_one : phi (1 : A) = 1 := by
  rw [FLewAlgebra.one_eq_top, phi_top]

/-- `phi` commutes with strong negation `sneg`. -/
@[simp, grind =] theorem phi_sneg (a : A) : phi (sneg a) = sneg (phi a) :=
  eq_of_canonicalEquiv (NelsonTwist.ext (by simp) (by simp))

/-- `phi` preserves residuated multiplication `*`. -/
@[simp, grind =] theorem phi_mul (a b : A) : phi (a * b) = phi a * phi b :=
  eq_of_canonicalEquiv (NelsonTwist.ext
    (by simp [compl_compl_inf_distrib])
    (by simp [compl_compl_inf_distrib, compl_compl_himp_distrib]))

/-- `phi` preserves residuated implication `⇨`. -/
@[simp, grind =] theorem phi_himp (a b : A) : phi (a ⇨ b) = phi a ⇨ phi b :=
  eq_of_canonicalEquiv (NelsonTwist.ext
    (by simp [compl_compl_inf_distrib, compl_compl_himp_distrib])
    (by simp [compl_compl_inf_distrib]))

/-- `phi` commutes with squaring `· ^ 2`. -/
@[simp, grind =] theorem phi_sq (a : A) : phi (a ^ 2) = (phi a) ^ 2 := by
  rw [sq, sq, phi_mul]

/-- `phi` commutes with all natural powers `· ^ n`. -/
theorem phi_pow (a : A) : ∀ n : ℕ, phi (a ^ n) = (phi a) ^ n
  | 0 => by simp [phi_one]
  | n + 1 => by rw [pow_succ, pow_succ, phi_mul, phi_pow a n]

/-- `phi` is monotone. -/
theorem phi_mono : Monotone (phi : A → A) := by
  intro a b hab
  have htw := (NelsonTwist.canonicalEquiv A).map_le_map_iff.mpr hab
  rw [NelsonTwist.le_def] at htw
  refine (NelsonTwist.canonicalEquiv A).map_le_map_iff.mp ?_
  rw [NelsonTwist.le_def]
  simp only [NelsonEquiv.map_phi, NelsonTwist.fst_phi, NelsonTwist.snd_phi]
  exact ⟨compl_le_compl (compl_le_compl htw.1), compl_le_compl (compl_le_compl htw.2)⟩

/-- Applying `phi` to a join absorbs inner `phi` applications. -/
@[simp, grind =] theorem phi_sup_phi (a b : A) : phi (phi a ⊔ phi b) = phi (a ⊔ b) := by
  refine eq_of_canonicalEquiv (NelsonTwist.ext ?_ (by simp [compl_compl_inf_distrib]))
  simp only [NelsonEquiv.map_phi, NelsonEquiv.map_sup, NelsonTwist.fst_phi, NelsonTwist.fst_sup]
  exact congr_arg compl (by simp [compl_sup, compl_compl_compl])

/-- Applying `phi` to a meet absorbs inner `phi` applications. -/
@[simp, grind =] theorem phi_inf_phi (a b : A) : phi (phi a ⊓ phi b) = phi (a ⊓ b) := by
  refine eq_of_canonicalEquiv (NelsonTwist.ext (by simp [compl_compl_inf_distrib]) ?_)
  simp only [NelsonEquiv.map_phi, NelsonEquiv.map_inf, NelsonTwist.snd_phi, NelsonTwist.snd_inf]
  exact congr_arg compl (by simp [compl_sup, compl_compl_compl])

/-- Any element in the range of `phi` is fixed by `phi`. -/
theorem phi_eq_self_of_mem_range {b : A} (hb : b ∈ Set.range (phi : A → A)) : phi b = b := by
  rcases hb with ⟨a, rfl⟩
  exact phi_idem a

/-- Membership in the range of `phi` is equivalent to `phi b = b`. -/
theorem mem_range_phi_iff {b : A} : b ∈ Set.range (phi : A → A) ↔ phi b = b :=
  ⟨phi_eq_self_of_mem_range, fun h ↦ ⟨b, h⟩⟩

/-- `nabla a` coincides with `(phi a) ^ 2` in every Nelson lattice. -/
theorem nabla_eq_phi_sq (a : A) : nabla a = (phi a) ^ 2 :=
  eq_of_canonicalEquiv (NelsonTwist.ext (by simp) (by simp [compl_compl_compl]))

/-- `delta a` coincides with `sneg ((sneg (phi a)) ^ 2)` in every Nelson lattice. -/
theorem delta_eq_sneg_phi_sneg_sq (a : A) : delta a = sneg ((sneg (phi a)) ^ 2) := by
  rw [← phi_sneg, ← nabla_eq_phi_sq, sneg_nabla_sneg]

/-- `a ^ 2` and `sneg (phi a)` are multiplicatively orthogonal in every Nelson lattice. -/
theorem sq_mul_sneg_phi (a : A) : a ^ 2 * sneg (phi a) = ⊥ :=
  eq_of_canonicalEquiv (by simpa using NelsonTwist.twist_sq_mul_sneg_phi _)

/-- Alternative characterization `nabla a = sneg (a ^ 2) ⇨ a ^ 2`. -/
theorem nabla_eq_sneg_sq_himp_sq (a : A) : nabla a = sneg (a ^ 2) ⇨ a ^ 2 :=
  eq_of_canonicalEquiv (by simpa using (NelsonTwist.twist_sneg_sq_himp_sq _).symm)

/-- Alternative characterization `delta a = (sneg a ⇨ a) ^ 2`. -/
theorem delta_eq_sneg_himp_sq (a : A) : delta a = (sneg a ⇨ a) ^ 2 :=
  eq_of_canonicalEquiv (by simpa using (NelsonTwist.twist_sneg_himp_sq _).symm)

end PhiIdentities

section PhiAlgebra

/-- Fixed-point Nelson lattice `PhiAlg A` (`A_φ`) with `u ⊔ v = phi (u ⊔ v)` and
`u ⊓ v = phi (u ⊓ v)` (Busaniche–Cignoli Theorem 5.4). -/
structure PhiAlg (A : Type*) [NelsonLattice A] where
  /-- Underlying element of `A`. -/
  val : A
  /-- Fixed-point invariant `phi val = val`. -/
  isFixed : phi val = val

namespace PhiAlg
section API
variable {A : Type*} [NelsonLattice A]

/-- Extensionality for `Order.NelsonLattice.PhiAlg`: equality follows from equality of `val`. -/
@[ext] lemma ext {u v : PhiAlg A} (h : u.val = v.val) : u = v := by
  cases u
  cases v
  congr

/-- Coercion from `PhiAlg A` to the ambient Nelson lattice `A`. -/
instance instCoeOut : CoeOut (PhiAlg A) A := ⟨PhiAlg.val⟩

/-- The projection `PhiAlg.val` is injective. -/
lemma val_injective : Function.Injective (PhiAlg.val : PhiAlg A → A) := fun _ _ h ↦ ext h

/-- Bounded integral commutative residuated lattice (`FLewAlgebra`) structure on `PhiAlg A`. -/
instance instFLewAlgebra : FLewAlgebra (PhiAlg A) where
  toPartialOrder := PartialOrder.lift PhiAlg.val (fun _ _ ↦ ext)
  sup u v := ⟨phi (u.val ⊔ v.val), phi_idem _⟩
  inf u v := ⟨phi (u.val ⊓ v.val), phi_idem _⟩
  le_sup_left u _ := u.isFixed.symm.trans_le (phi_mono le_sup_left)
  le_sup_right _ v := v.isFixed.symm.trans_le (phi_mono le_sup_right)
  sup_le _ _ w hu hv := (phi_mono (sup_le hu hv)).trans_eq w.isFixed
  inf_le_left u _ := (phi_mono inf_le_left).trans_eq u.isFixed
  inf_le_right _ v := (phi_mono inf_le_right).trans_eq v.isFixed
  le_inf w _ _ hw1 hw2 := w.isFixed.symm.trans_le (phi_mono (le_inf hw1 hw2))
  top := ⟨⊤, phi_top⟩
  bot := ⟨⊥, phi_bot⟩
  le_top u := le_top (a := u.val)
  bot_le u := bot_le (a := u.val)
  one := ⟨1, phi_one⟩
  mul u v := ⟨u.val * v.val, by rw [phi_mul, u.isFixed, v.isFixed]⟩
  npow n u := ⟨u.val ^ n, by rw [phi_pow, u.isFixed]⟩
  himp u v := ⟨u.val ⇨ v.val, by rw [phi_himp, u.isFixed, v.isFixed]⟩
  mul_assoc _ _ _ := ext (mul_assoc _ _ _)
  one_mul _ := ext (one_mul _)
  mul_one _ := ext (mul_one _)
  mul_comm _ _ := ext (mul_comm _ _)
  npow_zero _ := ext (pow_zero _)
  npow_succ _ _ := ext (pow_succ _ _)
  one_eq_top := ext FLewAlgebra.one_eq_top
  mul_le_iff_le_himp := CommResiduatedLattice.mul_le_iff_le_himp

/-- Order characterization on `PhiAlg A` via `val`. -/
@[simp, grind =] lemma le_def {u v : PhiAlg A} : u ≤ v ↔ u.val ≤ v.val := by rfl

/-- Underlying value of `⊤` in `PhiAlg A`. -/
@[simp, grind =] lemma val_top : (⊤ : PhiAlg A).val = ⊤ := by rfl

/-- Underlying value of `⊥` in `PhiAlg A`. -/
@[simp, grind =] lemma val_bot : (⊥ : PhiAlg A).val = ⊥ := by rfl

/-- Underlying value of `1` in `PhiAlg A`. -/
@[simp, grind =] lemma val_one : (1 : PhiAlg A).val = 1 := by rfl

/-- Underlying value of `u ⊔ v` in `PhiAlg A`. -/
@[simp, grind =] lemma val_sup (u v : PhiAlg A) : (u ⊔ v).val = phi (u.val ⊔ v.val) := by rfl

/-- Underlying value of `u ⊓ v` in `PhiAlg A`. -/
@[simp, grind =] lemma val_inf (u v : PhiAlg A) : (u ⊓ v).val = phi (u.val ⊓ v.val) := by rfl

/-- Underlying value of `u * v` in `PhiAlg A`. -/
@[simp, grind =] lemma val_mul (u v : PhiAlg A) : (u * v).val = u.val * v.val := by rfl

/-- Underlying value of `u ⇨ v` in `PhiAlg A`. -/
@[simp, grind =] lemma val_himp (u v : PhiAlg A) : (u ⇨ v).val = u.val ⇨ v.val := by rfl

/-- Underlying value of `sneg u` in `PhiAlg A`. -/
@[simp, grind =] lemma val_sneg (u : PhiAlg A) : (sneg u).val = sneg u.val := by
  rw [sneg_eq_himp_bot, sneg_eq_himp_bot, val_himp, val_bot]

/-- Underlying value of `u ^ n` in `PhiAlg A`. -/
@[simp, grind =] lemma val_pow (u : PhiAlg A) (n : ℕ) : (u ^ n).val = u.val ^ n := by rfl

/-- Every `PhiAlg A` forms an involutive Nelson lattice (Busaniche–Cignoli Theorem 5.4). -/
instance instNelsonLattice : NelsonLattice (PhiAlg A) where
  sneg_sneg u := ext (by simp)
  nelson_ax u v := by
    rw [FLewAlgebra.himp_eq_top_iff, le_def, val_inf, val_himp, val_himp, val_himp,
      val_pow, val_pow, val_sneg, val_sneg]
    have h : (u.val ^ 2 ⇨ v.val) ⊓ (sneg v.val ^ 2 ⇨ sneg u.val) ≤ u.val ⇨ v.val :=
      FLewAlgebra.himp_eq_top_iff.mp (nelson_ax u.val v.val)
    exact (phi_mono h).trans_eq (by rw [phi_himp, u.isFixed, v.isFixed])

/-- Every element of `PhiAlg A` is fixed by the intrinsic `phi` of `PhiAlg A`. -/
@[simp] theorem phi_eq_self (u : PhiAlg A) : phi u = u := by
  -- Step 1: Project `nabla`, `delta`, and `phi u` down to `A`.
  apply ext
  have hnab : ∀ x : PhiAlg A, (nabla x).val = nabla x.val := fun x ↦ by simp [nabla_eq]
  have hdel : ∀ x : PhiAlg A, (delta x).val = delta x.val := fun x ↦ by simp [delta_eq]
  rw [phi_eq, val_inf, hdel, val_sup, hnab, val_sup, val_sneg]
  -- Step 2: Collapse nested `phi` applications using `nabla_eq_phi_sq` and `u.isFixed`.
  have hnb : nabla (phi (u.val ⊔ sneg u.val)) = nabla (u.val ⊔ sneg u.val) := by
    rw [nabla_eq_phi_sq, phi_idem, ← nabla_eq_phi_sq]
  rw [hnb, ← phi_delta u.val, phi_inf_phi, ← phi_eq, u.isFixed, u.isFixed]

end API
end PhiAlg

/-- Canonical Nelson homomorphism `phiHom A : A → PhiAlg A` (Busaniche–Cignoli Theorem 5.4). -/
def phiHom (A : Type*) [NelsonLattice A] : NelsonHom A (PhiAlg A) where
  toFun a := ⟨phi a, phi_idem a⟩
  map_sup' a b := PhiAlg.ext (phi_sup_phi a b).symm
  map_inf' a b := PhiAlg.ext (phi_inf_phi a b).symm
  map_mul' a b := PhiAlg.ext (phi_mul a b)
  map_himp' a b := PhiAlg.ext (phi_himp a b)
  map_bot' := PhiAlg.ext phi_bot

/-- Evaluation formula for `Order.NelsonLattice.phiHom`. -/
@[simp, grind =] lemma phiHom_apply {A : Type*} [NelsonLattice A] (a : A) :
    (phiHom A a).val = phi a := by rfl

/-- The homomorphism `Order.NelsonLattice.phiHom` is surjective onto `PhiAlg A`. -/
theorem phiHom_surjective (A : Type*) [NelsonLattice A] : Function.Surjective (phiHom A) :=
  fun u ↦ ⟨u.val, PhiAlg.ext u.isFixed⟩

end PhiAlgebra
end NelsonLattice

namespace NelsonTwist
private theorem isNormal_twist_iff {H : Type*} [HeytingAlgebra H] (F : BooleanFilter H) :
    (∀ p : NelsonTwist F, NelsonLattice.nabla p = NelsonLattice.delta p) ↔ F = ⊥ := by
  constructor
  · -- Step 1: Test normality on pairs `(x, ⊥)` for `x ∈ F` to force `F ≤ ⊥`.
    intro h
    refine le_bot_iff.mp fun x hx ↦ BooleanFilter.mem_bot.mpr ?_
    let p : NelsonTwist F := ⟨x, ⊥, inf_bot_eq x, by simpa using hx⟩
    have hp := congr_arg NelsonTwist.snd (h p)
    rw [snd_nabla, snd_delta] at hp
    dsimp only [p] at hp
    rwa [compl_bot, compl_top] at hp
  · -- Step 2: Deduce `nabla p = delta p` from `denseFilter_tfae` when `F = ⊥`.
    rintro rfl p
    have hm : p.fst ⊔ p.snd ∈ denseFilter H :=
      mem_denseFilter_iff.mpr (BooleanFilter.mem_bot.mp p.sup_mem)
    have ht : p.fstᶜ = p.sndᶜᶜ := ((denseFilter_tfae p.fst p.snd).out 1 3).mp
      (show p.fst ⊓ p.snd = ⊥ ∧ p.fst ⊔ p.snd ∈ denseFilter H from ⟨p.disjoint, hm⟩)
    have h1 : p.fstᶜᶜ = p.sndᶜ := (congr_arg compl ht).trans (compl_compl_compl p.snd)
    exact ext (by simp [h1]) (by simp [ht])

end NelsonTwist

namespace NelsonLattice
section Normal
universe u

/-- A Nelson lattice `A` is *normal* when `nabla x = delta x` for all `x : A`. -/
def IsNormal (A : Type*) [NelsonLattice A] : Prop := ∀ x : A, nabla x = delta x

/-- Definitional characterization of `Order.NelsonLattice.IsNormal`. -/
theorem isNormal_def (A : Type*) [NelsonLattice A] :
    IsNormal A ↔ ∀ x : A, nabla x = delta x := by rfl

/-- Expanded characterization of `Order.NelsonLattice.IsNormal`. -/
lemma isNormal_iff {A : Type*} [NelsonLattice A] :
    IsNormal A ↔ ∀ x : A, sneg ((sneg (x ^ 2)) ^ 2) = (sneg ((sneg x) ^ 2)) ^ 2 := by rfl

/-- Equational characterization `sneg (x ^ 2) ⇨ x ^ 2 = (sneg x ⇨ x) ^ 2` of normality
(Busaniche–Cignoli Theorem 6.3). -/
theorem isNormal_iff_equiv {A : Type*} [NelsonLattice A] :
    IsNormal A ↔ ∀ x : A, sneg (x ^ 2) ⇨ x ^ 2 = (sneg x ⇨ x) ^ 2 :=
  forall_congr' fun _ ↦ by rw [← nabla_eq_sneg_sq_himp_sq, ← delta_eq_sneg_himp_sq]

/-- Normality is preserved under Nelson lattice isomorphisms. -/
theorem isNormal_iff_of_nelsonEquiv {A B : Type*} [NelsonLattice A] [NelsonLattice B]
    (e : NelsonEquiv A B) : IsNormal A ↔ IsNormal B := by
  refine ⟨fun h y ↦ ?_, fun h x ↦ EquivLike.injective e
    (by rw [e.map_nabla, e.map_delta]; exact h _)⟩
  have h2 := congr_arg e (h (e.symm y))
  rwa [e.map_nabla, e.map_delta, e.apply_symm_apply] at h2

/-- A twist-structure `NelsonTwist F` is normal iff `F = ⊥` (`denseBooleanFilter H`). -/
theorem isNormal_nelsonTwist_iff {H : Type*} [HeytingAlgebra H] (F : BooleanFilter H) :
    IsNormal (NelsonTwist F) ↔ F = ⊥ :=
  NelsonTwist.isNormal_twist_iff F

/-- A Nelson lattice is normal iff its canonical Boolean filter equals `⊥` (`denseFilter`). -/
theorem isNormal_iff_canonicalBooleanFilter_eq_bot (A : Type*) [NelsonLattice A] :
    IsNormal A ↔ canonicalBooleanFilter A = ⊥ := by
  rw [isNormal_iff_of_nelsonEquiv (NelsonTwist.canonicalEquiv A), isNormal_nelsonTwist_iff]

/-- Busaniche–Cignoli Theorem 6.3: `A` is normal iff it is isomorphic to the twist-structure
over `denseBooleanFilter H` for some Heyting algebra `H`. -/
theorem isNormal_iff_exists_twist_denseBooleanFilter {A : Type u} [NelsonLattice A] :
    IsNormal A ↔ ∃ (H : Type u) (_ : HeytingAlgebra H),
      Nonempty (NelsonEquiv A (NelsonTwist (denseBooleanFilter H))) := by
  constructor
  · intro h
    have hbot : canonicalBooleanFilter A = denseBooleanFilter (IdempotentHeyting A) :=
      (isNormal_iff_canonicalBooleanFilter_eq_bot A).mp h
    refine ⟨IdempotentHeyting A, inferInstance, ?_⟩
    rw [← hbot]
    exact ⟨NelsonTwist.canonicalEquiv A⟩
  · rintro ⟨H, _, ⟨e⟩⟩
    rw [isNormal_iff_of_nelsonEquiv e, isNormal_nelsonTwist_iff]

end Normal

section PhiRegular

/-- A Nelson lattice `A` is `phi`-regular when `phi` preserves both `⊔` and `⊓`. -/
def IsPhiRegular (A : Type*) [NelsonLattice A] : Prop :=
  ∀ x y : A, phi (x ⊔ y) = phi x ⊔ phi y ∧ phi (x ⊓ y) = phi x ⊓ phi y

/-- Definitional characterization of `Order.NelsonLattice.IsPhiRegular`. -/
theorem isPhiRegular_def (A : Type*) [NelsonLattice A] :
    IsPhiRegular A ↔
      ∀ x y : A, phi (x ⊔ y) = phi x ⊔ phi y ∧ phi (x ⊓ y) = phi x ⊓ phi y := by rfl

/-- Split characterization of `Order.NelsonLattice.IsPhiRegular`. -/
lemma isPhiRegular_iff {A : Type*} [NelsonLattice A] :
    IsPhiRegular A ↔
      (∀ x y : A, phi (x ⊔ y) = phi x ⊔ phi y) ∧ (∀ x y : A, phi (x ⊓ y) = phi x ⊓ phi y) :=
  ⟨fun h ↦ ⟨fun x y ↦ (h x y).1, fun x y ↦ (h x y).2⟩, fun ⟨h1, h2⟩ x y ↦ ⟨h1 x y, h2 x y⟩⟩

/-- `phi`-regularity is equivalent to preservation of joins `⊔` alone. -/
theorem isPhiRegular_iff_sup {A : Type*} [NelsonLattice A] :
    IsPhiRegular A ↔ ∀ x y : A, phi (x ⊔ y) = phi x ⊔ phi y := by
  refine ⟨fun h x y ↦ (h x y).1, fun h x y ↦ ⟨h x y, ?_⟩⟩
  have h1 := congr_arg sneg (h (sneg x) (sneg y))
  rwa [← phi_sneg, sneg_sup, sneg_sneg, sneg_sneg, phi_sneg, phi_sneg, ← sneg_inf,
    sneg_sneg] at h1

/-- `phi`-regularity is equivalent to preservation of meets `⊓` alone. -/
theorem isPhiRegular_iff_inf {A : Type*} [NelsonLattice A] :
    IsPhiRegular A ↔ ∀ x y : A, phi (x ⊓ y) = phi x ⊓ phi y := by
  refine ⟨fun h x y ↦ (h x y).2, fun h ↦ isPhiRegular_iff_sup.mpr fun x y ↦ ?_⟩
  have h1 := congr_arg sneg (h (sneg x) (sneg y))
  rwa [← phi_sneg, sneg_inf, sneg_sneg, sneg_sneg, phi_sneg, phi_sneg, ← sneg_sup,
    sneg_sneg] at h1

/-- The `NelsonSubalgebra A` of `phi`-fixed points when `A` is `phi`-regular. -/
def phiSubalgebra {A : Type*} [NelsonLattice A] (h : IsPhiRegular A) : NelsonSubalgebra A where
  carrier := {a : A | phi a = a}
  top_mem' := phi_top
  bot_mem' := phi_bot
  sup_mem' {a b} ha hb := by change phi (a ⊔ b) = a ⊔ b; rw [(h a b).1, ha, hb]
  inf_mem' {a b} ha hb := by change phi (a ⊓ b) = a ⊓ b; rw [(h a b).2, ha, hb]
  mul_mem' {a b} ha hb := by change phi (a * b) = a * b; rw [phi_mul, ha, hb]
  himp_mem' {a b} ha hb := by change phi (a ⇨ b) = a ⇨ b; rw [phi_himp, ha, hb]

/-- Membership characterization of `Order.NelsonLattice.phiSubalgebra`. -/
@[simp, grind =] lemma mem_phiSubalgebra_iff {A : Type*} [NelsonLattice A] (h : IsPhiRegular A)
    {a : A} : a ∈ phiSubalgebra h ↔ phi a = a := by rfl

/-- Underlying set of `Order.NelsonLattice.phiSubalgebra`. -/
theorem coe_phiSubalgebra_eq {A : Type*} [NelsonLattice A] (h : IsPhiRegular A) :
    (phiSubalgebra h : Set A) = {a : A | phi a = a} := by rfl

/-- `phi` viewed as a Nelson endomorphism `A → A` when `A` is `phi`-regular. -/
def phiEndo {A : Type*} [NelsonLattice A] (h : IsPhiRegular A) : NelsonHom A A where
  toFun := phi
  map_sup' a b := (h a b).1
  map_inf' a b := (h a b).2
  map_mul' := phi_mul
  map_himp' := phi_himp
  map_bot' := phi_bot

/-- Evaluation formula for `Order.NelsonLattice.phiEndo`. -/
@[simp, grind =] lemma phiEndo_apply {A : Type*} [NelsonLattice A] (h : IsPhiRegular A)
    (a : A) : phiEndo h a = phi a := by rfl

/-- `IsPhiRegular A` iff the `phi`-fixed elements form a `NelsonSubalgebra A`. -/
theorem isPhiRegular_iff_phiSubalgebra {A : Type*} [NelsonLattice A] :
    IsPhiRegular A ↔ ∃ S : NelsonSubalgebra A, (S : Set A) = {a : A | phi a = a} := by
  refine ⟨fun h ↦ ⟨phiSubalgebra h, rfl⟩, fun ⟨S, hS⟩ ↦ isPhiRegular_iff_sup.mpr fun x y ↦ ?_⟩
  have hx : phi x ∈ S := by rw [← SetLike.mem_coe, hS]; exact phi_idem x
  have hy : phi y ∈ S := by rw [← SetLike.mem_coe, hS]; exact phi_idem y
  have hsup : phi x ⊔ phi y ∈ S := S.sup_mem hx hy
  rw [← SetLike.mem_coe, hS] at hsup
  exact (phi_sup_phi x y).symm.trans hsup

/-- `IsPhiRegular A` iff `phi` defines a `NelsonHom A A`. -/
theorem isPhiRegular_iff_nelsonHom {A : Type*} [NelsonLattice A] :
    IsPhiRegular A ↔ ∃ f : NelsonHom A A, ∀ a : A, f a = phi a :=
  ⟨fun h ↦ ⟨phiEndo h, fun _ ↦ rfl⟩,
    fun ⟨f, hf⟩ x y ↦ ⟨by rw [← hf, f.map_sup, hf, hf], by rw [← hf, f.map_inf, hf, hf]⟩⟩

/-- `phi`-regularity is preserved under Nelson lattice isomorphisms. -/
theorem isPhiRegular_iff_of_nelsonEquiv {A B : Type*} [NelsonLattice A] [NelsonLattice B]
    (e : NelsonEquiv A B) : IsPhiRegular A ↔ IsPhiRegular B := by
  constructor
  · intro h x y
    have h1 := h (e.symm x) (e.symm y)
    refine ⟨EquivLike.injective e.symm ?_, EquivLike.injective e.symm ?_⟩
    · rw [e.symm.map_phi, e.symm.map_sup, h1.1, e.symm.map_sup, e.symm.map_phi, e.symm.map_phi]
    · rw [e.symm.map_phi, e.symm.map_inf, h1.2, e.symm.map_inf, e.symm.map_phi, e.symm.map_phi]
  · intro h x y
    have h1 := h (e x) (e y)
    refine ⟨EquivLike.injective e ?_, EquivLike.injective e ?_⟩
    · rw [e.map_phi, e.map_sup, h1.1, e.map_sup, e.map_phi, e.map_phi]
    · rw [e.map_phi, e.map_inf, h1.2, e.map_inf, e.map_phi, e.map_phi]

private lemma double_compl_sup_of_stone {H : Type*} [HeytingAlgebra H]
    (hstone : ∀ z : H, zᶜ ⊔ zᶜᶜ = ⊤) (x y : H) : (x ⊔ y)ᶜᶜ = xᶜᶜ ⊔ yᶜᶜ := by
  refine le_antisymm ?_ (sup_le (compl_le_compl (compl_le_compl le_sup_left))
    (compl_le_compl (compl_le_compl le_sup_right)))
  have h1 : (x ⊔ y)ᶜᶜ ⊓ xᶜᶜᶜ ≤ yᶜᶜ := by
    refine le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr (le_bot_iff.mp ?_))
    rw [compl_compl_compl, inf_assoc, ← compl_sup, inf_comm]
    exact (inf_compl_self _).le
  have htop : (x ⊔ y)ᶜᶜ ⊓ (xᶜᶜ ⊔ xᶜᶜᶜ) = (x ⊔ y)ᶜᶜ := by
    rw [hstone xᶜ, inf_top_eq]
  calc
    (x ⊔ y)ᶜᶜ = (x ⊔ y)ᶜᶜ ⊓ (xᶜᶜ ⊔ xᶜᶜᶜ) := htop.symm
    _ = ((x ⊔ y)ᶜᶜ ⊓ xᶜᶜ) ⊔ ((x ⊔ y)ᶜᶜ ⊓ xᶜᶜᶜ) := _root_.inf_sup_left _ _ _
    _ ≤ xᶜᶜ ⊔ yᶜᶜ := sup_le (inf_le_right.trans le_sup_left) (h1.trans le_sup_right)

/-- A twist-structure `NelsonTwist F` is `phi`-regular iff `H` satisfies Stone's identity. -/
theorem isPhiRegular_nelsonTwist_iff {H : Type*} [HeytingAlgebra H] (F : BooleanFilter H) :
    IsPhiRegular (NelsonTwist F) ↔ ∀ a : H, aᶜ ⊔ aᶜᶜ = ⊤ := by
  constructor
  · -- Step 1: Test join preservation of `phi` at `(aᶜ, aᶜᶜ)` to recover Stone's identity.
    intro h a
    let p : NelsonTwist F := ⟨aᶜ, aᶜᶜ, inf_compl_self aᶜ, F.sup_compl_mem aᶜ⟩
    have hsup := congr_arg NelsonTwist.fst (h p (sneg p)).1
    simp only [NelsonTwist.fst_phi, NelsonTwist.fst_sup, NelsonTwist.fst_sneg] at hsup
    dsimp only [p] at hsup
    rw [compl_compl_compl] at hsup
    have htop : (aᶜ ⊔ aᶜᶜ)ᶜᶜ = ⊤ := by
      rw [← compl_compl_compl (aᶜ ⊔ aᶜᶜ)]
      simp [compl_sup, compl_inf_self]
    exact hsup.symm.trans htop
  · -- Step 2: Derive join preservation of `phi` in `NelsonTwist F` from Stone's identity.
    intro hstone
    refine isPhiRegular_iff_sup.mpr fun p q ↦ NelsonTwist.ext ?_ ?_
    · rw [NelsonTwist.fst_phi, NelsonTwist.fst_sup, NelsonTwist.fst_sup, NelsonTwist.fst_phi,
        NelsonTwist.fst_phi, double_compl_sup_of_stone hstone]
    · simp [compl_compl_inf_distrib]

/-- Busaniche–Cignoli Theorem 5.12 (skeleton Stone form): `A` is `phi`-regular iff its
idempotent skeleton `IdempotentHeyting A` satisfies Stone's identity `aᶜ ⊔ aᶜᶜ = ⊤`. -/
theorem isPhiRegular_iff_heyting_stone (A : Type*) [NelsonLattice A] :
    IsPhiRegular A ↔ ∀ a : IdempotentHeyting A, aᶜ ⊔ aᶜᶜ = ⊤ := by
  rw [isPhiRegular_iff_of_nelsonEquiv (NelsonTwist.canonicalEquiv A),
    isPhiRegular_nelsonTwist_iff]

/-- Busaniche–Cignoli Theorem 5.12 (equational form): `A` is `phi`-regular iff
`(sneg (x ^ 2)) ^ 2 ⊔ (sneg ((sneg (x ^ 2)) ^ 2)) ^ 2 = ⊤` for all `x : A`. -/
theorem isPhiRegular_iff_stone_eq (A : Type*) [NelsonLattice A] :
    IsPhiRegular A ↔
      ∀ x : A, (sneg (x ^ 2)) ^ 2 ⊔ (sneg ((sneg (x ^ 2)) ^ 2)) ^ 2 = ⊤ := by
  rw [isPhiRegular_iff_heyting_stone]
  refine ⟨fun h x ↦ ?_, fun h a ↦ IdempotentHeyting.ext ?_⟩
  · simpa [IdempotentHeyting.val_sup, IdempotentHeyting.val_compl,
      IdempotentHeyting.val_top] using congr_arg IdempotentHeyting.val (h ⟨x ^ 2, sq_idem x⟩)
  · simpa [IdempotentHeyting.val_sup, IdempotentHeyting.val_compl,
      IdempotentHeyting.val_top, a.property] using h a.val

/-- For every Nelson lattice `A`, `PhiAlg A` is `phi`-regular. -/
theorem PhiAlg.isPhiRegular (A : Type*) [NelsonLattice A] : IsPhiRegular (PhiAlg A) :=
  fun _ _ ↦ by simp [PhiAlg.phi_eq_self]

end PhiRegular
end NelsonLattice

namespace AsNelson
section Examples
variable {B : Type*} [BooleanAlgebra B]

/-- In `AsNelson B`, `nabla` is the identity. -/
@[simp, grind =] theorem nabla_eq_self (x : AsNelson B) : NelsonLattice.nabla x = x := by
  rw [NelsonLattice.nabla_eq, sq_eq_self, sq_eq_self, NelsonLattice.sneg_sneg]

/-- In `AsNelson B`, `delta` is the identity. -/
@[simp, grind =] theorem delta_eq_self (x : AsNelson B) : NelsonLattice.delta x = x := by
  rw [NelsonLattice.delta_eq, sq_eq_self, sq_eq_self, NelsonLattice.sneg_sneg]

/-- In `AsNelson B`, `phi` is the identity. -/
@[simp, grind =] theorem phi_eq_self (x : AsNelson B) : NelsonLattice.phi x = x := by
  rw [NelsonLattice.phi_eq, delta_eq_self, nabla_eq_self]
  exact inf_eq_left.mpr (le_sup_of_le_right le_rfl)

/-- Every Boolean-algebra Nelson lattice `AsNelson B` is normal. -/
theorem isNormal : NelsonLattice.IsNormal (AsNelson B) := fun _ ↦ by simp

/-- Every Boolean-algebra Nelson lattice `AsNelson B` is `phi`-regular. -/
theorem isPhiRegular : NelsonLattice.IsPhiRegular (AsNelson B) := fun _ _ ↦ by simp

end Examples
end AsNelson

namespace NelsonThree

private lemma trichotomy {a : NelsonThree} (h1 : a ≠ ⊥) (h2 : a ≠ ⊤) (x : NelsonThree) :
    x = ⊥ ∨ x = a ∨ x = ⊤ := by
  have hbt : (⊥ : NelsonThree) ≠ ⊤ := bot_ne_top
  generalize (⊥ : NelsonThree) = b₀ at h1 hbt ⊢
  generalize (⊤ : NelsonThree) = t₀ at h2 hbt ⊢
  cases x <;> cases a <;> cases b₀ <;> cases t₀ <;> simp_all

private lemma mid_witness_props :
    ∃ a : NelsonThree, a ≠ ⊥ ∧ a ≠ ⊤ ∧ sneg a = a ∧ a ^ 2 = ⊥ := by
  rcases exists_sq_ne_self with ⟨a, hsq, _⟩
  have h1 : a ≠ ⊥ := fun h ↦ hsq (by rw [h, sq, bot_mul])
  have h2 : a ≠ ⊤ := fun h ↦ hsq (by rw [h, top_pow])
  refine ⟨a, h1, h2, ?_, ?_⟩
  · -- Step 1: Identify `sneg a = a` by ruling out `⊥` and `⊤` via involution.
    rcases trichotomy h1 h2 (sneg a) with hs | hs | hs
    · exact False.elim (h2 (by simpa [hs] using (NelsonLattice.sneg_sneg a).symm))
    · exact hs
    · exact False.elim (h1 (by simpa [hs] using (NelsonLattice.sneg_sneg a).symm))
  · -- Step 2: Deduce `a ^ 2 = ⊥` since `a ^ 2 ≤ a` and `a ^ 2 ≠ a`.
    rcases trichotomy h1 h2 (a ^ 2) with h | h | h
    · exact h
    · exact False.elim (hsq h)
    · exact False.elim (h2 (top_le_iff.mp (h ▸ sq_le_self a)))

/-- `NelsonThree` is not normal. -/
theorem not_isNormal : ¬ NelsonLattice.IsNormal NelsonThree := by
  intro h
  rcases mid_witness_props with ⟨a, _, _, hsneg, ha2⟩
  have h1 : NelsonLattice.nabla a = ⊥ := by
    rw [NelsonLattice.nabla_eq, ha2, sneg_bot, top_pow, sneg_top]
  have h2 : NelsonLattice.delta a = ⊤ := by
    rw [NelsonLattice.delta_eq, hsneg, ha2, sneg_bot, top_pow]
  exact bot_ne_top (h1.symm.trans ((h a).trans h2))

/-- `phi` is the identity on `NelsonThree`. -/
@[simp] theorem phi_eq_self (x : NelsonThree) : NelsonLattice.phi x = x := by
  rcases mid_witness_props with ⟨a, h1, h2, hsneg, ha2⟩
  rcases trichotomy h1 h2 x with hx | hx | hx
  · rw [hx, NelsonLattice.phi_bot]
  · have hnab : NelsonLattice.nabla a = ⊥ := by
      rw [NelsonLattice.nabla_eq, ha2, sneg_bot, top_pow, sneg_top]
    have hdel : NelsonLattice.delta a = ⊤ := by
      rw [NelsonLattice.delta_eq, hsneg, ha2, sneg_bot, top_pow]
    rw [hx, NelsonLattice.phi_eq, hsneg, sup_idem, hnab, hdel, bot_sup_eq, top_inf_eq]
  · rw [hx, NelsonLattice.phi_top]

/-- `NelsonThree` is `phi`-regular. -/
theorem isPhiRegular : NelsonLattice.IsPhiRegular NelsonThree := fun _ _ ↦ by simp

end NelsonThree

namespace NelsonLattice
section Witnesses

private inductive NonStoneHeyting : Type
  | bot
  | a
  | b
  | mid
  | top
  deriving DecidableEq

private def nshLe : NonStoneHeyting → NonStoneHeyting → Bool
  | .bot, _ | _, .top | .a, .a | .a, .mid | .b, .b | .b, .mid | .mid, .mid => true
  | _, _ => false

private def nshSup : NonStoneHeyting → NonStoneHeyting → NonStoneHeyting
  | .bot, z | z, .bot => z
  | .top, _ | _, .top => .top
  | .mid, _ | _, .mid => .mid
  | .a, .a => .a
  | .b, .b => .b
  | .a, .b | .b, .a => .mid

private def nshInf : NonStoneHeyting → NonStoneHeyting → NonStoneHeyting
  | .top, z | z, .top => z
  | .bot, _ | _, .bot => .bot
  | .mid, z | z, .mid => z
  | .a, .a => .a
  | .b, .b => .b
  | .a, .b | .b, .a => .bot

private def nshHImp : NonStoneHeyting → NonStoneHeyting → NonStoneHeyting
  | .bot, _ | _, .top | .a, .a | .a, .mid | .b, .b | .b, .mid | .mid, .mid => .top
  | .top, z => z
  | .mid, .bot => .bot
  | .mid, .a => .a
  | .mid, .b => .b
  | .a, .bot | .a, .b => .b
  | .b, .bot | .b, .a => .a

private instance instHeytingAlgebraNonStoneHeyting : HeytingAlgebra NonStoneHeyting where
  le x y := nshLe x y = true
  lt x y := nshLe x y = true ∧ x ≠ y
  le_refl x := by cases x <;> decide
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  lt_iff_le_not_ge x y := by cases x <;> cases y <;> decide
  sup := nshSup
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf := nshInf
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide
  top := .top
  le_top x := by cases x <;> decide
  bot := .bot
  bot_le x := by cases x <;> decide
  himp := nshHImp
  le_himp_iff x y z := by cases x <;> cases y <;> cases z <;> decide
  compl x := nshHImp x .bot
  himp_bot _ := rfl

/-- There exists a nontrivial Nelson lattice that is both normal and `phi`-regular. -/
theorem exists_nontrivial_isNormal :
    ∃ (A : Type) (_ : NelsonLattice A), Nontrivial A ∧ IsNormal A ∧ IsPhiRegular A :=
  ⟨AsNelson Bool, inferInstance, inferInstance, AsNelson.isNormal, AsNelson.isPhiRegular⟩

/-- There exists a nontrivial Nelson lattice that is `phi`-regular but not normal. -/
theorem exists_nontrivial_not_isNormal :
    ∃ (A : Type) (_ : NelsonLattice A), Nontrivial A ∧ ¬ IsNormal A ∧ IsPhiRegular A :=
  ⟨NelsonThree, inferInstance, inferInstance, NelsonThree.not_isNormal, NelsonThree.isPhiRegular⟩

/-- There exists a nontrivial Nelson lattice that is normal but not `phi`-regular. -/
theorem exists_nontrivial_isNormal_not_isPhiRegular :
    ∃ (A : Type) (_ : NelsonLattice A), Nontrivial A ∧ IsNormal A ∧ ¬ IsPhiRegular A := by
  refine ⟨NelsonTwist (denseBooleanFilter NonStoneHeyting), inferInstance, ?_, ?_, ?_⟩
  · refine ⟨⟨⊥, ⊤, fun h ↦ ?_⟩⟩
    have hf := congr_arg NelsonTwist.fst h
    rw [NelsonTwist.fst_bot, NelsonTwist.fst_top] at hf
    cases hf
  · exact (isNormal_nelsonTwist_iff _).mpr rfl
  · rw [isPhiRegular_nelsonTwist_iff]
    intro hstone
    have hbad := hstone NonStoneHeyting.a
    revert hbad
    decide

end Witnesses
end NelsonLattice
end Order
