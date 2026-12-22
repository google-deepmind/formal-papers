module

public import PaperLib.RepresentationTheory.RepresentationRing.Augmentation
public import TauCeti.RepresentationTheory.Induction.Brauer.Characterization

import PaperLib.RepresentationTheory.Induction.Monomial
import TauCeti.RepresentationTheory.Induction.Artin.Basic
import TauCeti.RepresentationTheory.RepresentationRing.Injective

/-!
# Character Pairing, Frobenius Reciprocity, Orthogonality, and Artin–Brauer Ideals in $R_k(G)$

This module develops the contragredient character pairing, Frobenius reciprocity, simple-class
orthonormality, characteristic-zero positive-definite integrality and norm-one irreducibility, and
family induction ideals (Artin and Brauer theorems) on the representation ring $R_k(G)$
(`TauCeti.repRing k G`):

1. **Class-function character map and contragredient pairing (`TauCeti.repRingToClassFunction`,
   `TauCeti.repRingPairing`)**: the additive homomorphism
   $\widetilde{\chi}_{k, G} : R_k(G) \to+ \mathrm{CF}_k(G)$ compatible with restriction
   (`ClassFunction.comap`), contragredient duality (`ClassFunction.invMap`), and scalar extension
   (`ClassFunction.map`), together with the biadditive normalized character pairing
   $\langle x, y \rangle_G = |G|^{-1} \sum_{g \in G} \chi_{k, G}(x)(g)\,\chi_{k, G}(y)(g^{-1})$
   for finite groups $G$.
2. **Adjunctions, orthonormality, and characteristic-zero positivity
   (`TauCeti.repRingPairing_mul_left`, `TauCeti.repRingPairing_repRingInd_left`,
   `TauCeti.existsUnique_natCast_eq_repRingPairing_self`,
   `TauCeti.exists_simple_of_repRingPairing_self_eq_one`)**: symmetry, contragredient invariance,
   tensor-dual adjunction $\langle x z, y \rangle_G = \langle x, y z^* \rangle_G$, scalar-extension
   invariance, Frobenius reciprocity $\langle \mathrm{Ind}_S^G w, y \rangle_G = \langle w,
   \mathrm{Res}_S^G y \rangle_S$, intertwiner and invariant dimension formulas on object classes,
   orthonormality and $\mathbb{Z}$-linear independence of simple classes, and—over **arbitrary**
   fields of characteristic zero via `AlgebraicClosure k`—unique natural-number self-pairings,
   anisotropy $\langle x, x \rangle_G = 0 \iff x = 0$, nondegeneracy, and norm-one irreducibility.
3. **Subgroup-family induction ideals and Artin–Brauer theorems (`TauCeti.repRingFamilyIndIdeal`,
   `TauCeti.natCard_nsmul_mem_repRingFamilyIndIdeal_isCyclic`,
   `TauCeti.repRingFamilyIndIdeal_isElementary_eq_top`)**: the ideal
   $I_{\mathcal{F}}(G) = \bigsqcup_{S \in \mathcal{F}} \mathrm{im}(\mathrm{Ind}_S^G)
   \trianglelefteq R_k(G)$, exact bridge to `TauCeti.ClassFunction.indVirtualCharacters`, Artin's
   theorem $|G| \cdot x \in I_{\mathrm{cyc}}(G)$, Brauer's theorem $I_{\mathrm{elem}}(G) = \top$
   and local character characterization, and unconditional separation
   $I_{\mathrm{cyc}}(V_4) \subsetneq \top = I_{\mathrm{elem}}(V_4)$ on the Klein four-group
   $V_4 = \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z})$ over every
   field $k$.

## Main declarations

- `TauCeti.repRingToClassFunction`, `TauCeti.repRingPairing`: bundled class-function character map
  and biadditive contragredient pairing on `TauCeti.repRing k G`.
- `TauCeti.repRingPairing_mul_left`, `TauCeti.repRingPairing_repRingInd_left`,
  `TauCeti.repRingPairing_of_of_eq_finrank`, `TauCeti.repRingPairing_of_simple_orthonormal`,
  `TauCeti.linearIndependent_int_of_simple`: tensor-dual adjunction, Frobenius reciprocity,
  intertwiner dimension, simple orthonormality, and $\mathbb{Z}$-linear independence.
- `TauCeti.existsUnique_natCast_eq_repRingPairing_self`, `TauCeti.repRingPairing_self_eq_zero_iff`,
  `TauCeti.eq_zero_of_forall_repRingPairing_eq_zero`,
  `TauCeti.exists_simple_of_repRingPairing_self_eq_one`: characteristic-zero positivity and
  norm-one irreducibility over arbitrary characteristic-zero fields.
- `TauCeti.repRingFamilyIndIdeal`, `TauCeti.map_repRingCharacter_repRingFamilyIndIdeal`,
  `TauCeti.natCard_nsmul_mem_repRingFamilyIndIdeal_isCyclic`,
  `TauCeti.repRingFamilyIndIdeal_isElementary_eq_top`,
  `TauCeti.mem_range_repRingCharacter_iff_forall_isElementary`,
  `TauCeti.repRingFamilyIndIdeal_kleinFour_isCyclic_ne_top`,
  `TauCeti.repRingFamilyIndIdeal_kleinFour_isElementary_eq_top`: family induction ideals, Artin and
  Brauer induction theorems in $R_k(G)$, and Klein four-group separation.

## References

* Ramanujan Srihari, *Non-Induced Representations of Finite Cyclic Groups*, arXiv:2110.07987
  (2021) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory MonoidalCategory

universe u v v'

namespace TauCeti

/-! ### Bundled class-function character map -/

section ClassFunctionMap

variable {k : Type u} {G : Type v} {H : Type v'} [Field k] [Group G] [Group H]

variable (k G) in
/-- Bundled additive homomorphism $\widetilde{\chi}_{k, G} : R_k(G) \to+ \mathrm{CF}_k(G)$ sending
each virtual representation $x \in R_k(G)$ to its conjugation-invariant virtual character. -/
noncomputable def repRingToClassFunction : repRing k G →+ ClassFunction k G where
  toFun x := ⟨repRingCharacter k G x, repRingCharacter_mem_classFunction x⟩
  map_zero' := Subtype.ext (map_zero (repRingCharacter k G))
  map_add' x y := Subtype.ext (map_add (repRingCharacter k G) x y)

/-- Unfolding `TauCeti.repRingToClassFunction` on $x \in R_k(G)$. -/
theorem repRingToClassFunction_def (x : repRing k G) :
    repRingToClassFunction k G x = ⟨repRingCharacter k G x, repRingCharacter_mem_classFunction x⟩ :=
  (rfl)

/-- Evaluating `TauCeti.repRingToClassFunction k G x` at $g \in G$ gives
`repRingCharacter k G x g`. -/
@[simp, grind =]
theorem coe_repRingToClassFunction_apply (x : repRing k G) (g : G) :
    (repRingToClassFunction k G x : G → k) g = repRingCharacter k G x g := (rfl)

/-- Coercing `TauCeti.repRingToClassFunction k G x` to a function `G → k` yields
`repRingCharacter k G x`. -/
theorem coe_repRingToClassFunction (x : repRing k G) :
    (repRingToClassFunction k G x : G → k) = repRingCharacter k G x := (rfl)

/-- `TauCeti.repRingToClassFunction` sends $[V]$ to `ClassFunction.ofFDRep V`. -/
@[simp, grind =]
theorem repRingToClassFunction_of (V : FDRep k G) :
    repRingToClassFunction k G (SplitK0.of V) = ClassFunction.ofFDRep V :=
  Subtype.ext <| funext fun g ↦ by
    rw [coe_repRingToClassFunction_apply, ClassFunction.ofFDRep_apply, repRingCharacter_of]

/-- Compatibility of `TauCeti.repRingToClassFunction` with `TauCeti.repRingRes` and
`ClassFunction.comap`. -/
@[simp]
theorem repRingToClassFunction_repRingRes (φ : G →* H) (y : repRing k H) :
    repRingToClassFunction k G (repRingRes k φ y) =
      ClassFunction.comap φ (repRingToClassFunction k H y) :=
  Subtype.ext <| funext fun g ↦ by
    rw [coe_repRingToClassFunction_apply, ClassFunction.comap_apply,
      coe_repRingToClassFunction_apply, repRingCharacter_repRingRes_apply]

/-- Compatibility of `TauCeti.repRingToClassFunction` with `TauCeti.repRingDual` and
`ClassFunction.invMap`. -/
@[simp]
theorem repRingToClassFunction_repRingDual (x : repRing k G) :
    repRingToClassFunction k G (repRingDual k G x) =
      ClassFunction.invMap (repRingToClassFunction k G x) :=
  Subtype.ext <| funext fun g ↦ by
    rw [coe_repRingToClassFunction_apply, ClassFunction.invMap_apply,
      coe_repRingToClassFunction_apply, repRingCharacter_repRingDual_apply]

/-- Compatibility of `TauCeti.repRingToClassFunction` with `TauCeti.repRingBaseChange` and
`ClassFunction.map`. -/
@[simp]
theorem repRingToClassFunction_repRingBaseChange (k' : Type u) [Field k'] [Algebra k k']
    (x : repRing k G) :
    repRingToClassFunction k' G (repRingBaseChange k' x) =
      ClassFunction.map (algebraMap k k') (repRingToClassFunction k G x) :=
  Subtype.ext <| funext fun g ↦ by
    rw [coe_repRingToClassFunction_apply, ClassFunction.map_apply,
      coe_repRingToClassFunction_apply, repRingCharacter_repRingBaseChange_apply]

/-- Compatibility of `TauCeti.repRingToClassFunction` with `TauCeti.repRingInd` and
`Subgroup.indClassFunction`. -/
@[simp]
theorem repRingToClassFunction_repRingInd (S : Subgroup G) [S.FiniteIndex] (z : repRing k S) :
    repRingToClassFunction k G (repRingInd k S z) =
      Subgroup.indClassFunction S (repRingToClassFunction k S z) :=
  Subtype.ext <| funext fun g ↦ by
    rw [coe_repRingToClassFunction_apply, Subgroup.indClassFunction_apply,
      coe_repRingToClassFunction, repRingCharacter_repRingInd]

/-- In characteristic zero on a finite group, `TauCeti.repRingToClassFunction` is injective. -/
theorem repRingToClassFunction_injective [Finite G] [CharZero k] :
    Function.Injective (repRingToClassFunction k G) :=
  fun _ _ h ↦ repRingCharacter_injective (congrArg Subtype.val h)

end ClassFunctionMap

/-! ### Contragredient character pairing on $R_k(G)$ -/

section PairingDef

variable (k : Type u) (G : Type v) [Field k] [Group G] [Finite G]

/-- The biadditive contragredient character pairing $\langle -, - \rangle_G : R_k(G) \to+ R_k(G)
\to+ k$ on the representation ring of a finite group $G$, sending $(x, y)$ to
$|G|^{-1} \sum_{g \in G} \chi_{k, G}(x)(g)\,\chi_{k, G}(y)(g^{-1})$. -/
noncomputable def repRingPairing : repRing k G →+ repRing k G →+ k :=
  let _ : Fintype G := Fintype.ofFinite G
  AddMonoidHom.mk'
    (fun x ↦
      (ClassFunction.characterPairing (repRingToClassFunction k G x)).toAddMonoidHom.comp
        (repRingToClassFunction k G))
    fun x₁ x₂ ↦ by
      ext y
      simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, map_add,
        LinearMap.add_apply, AddMonoidHom.add_apply]

end PairingDef

section PairingFintype

variable {k : Type u} {G : Type v} [Field k] [Group G] [Fintype G]

/-- Defining bridge identifying `TauCeti.repRingPairing` with `ClassFunction.characterPairing`
under any `Fintype G` instance. -/
@[simp]
theorem repRingPairing_eq_characterPairing (x y : repRing k G) :
    repRingPairing k G x y =
      ClassFunction.characterPairing (repRingToClassFunction k G x)
        (repRingToClassFunction k G y) := by
  have h : repRingPairing k G x y =
      (@ClassFunction.characterPairing k G _ (Fintype.ofFinite G) _)
        (repRingToClassFunction k G x) (repRingToClassFunction k G y) := rfl
  rw [h]
  congr
  exact Subsingleton.elim _ _

/-- Explicit normalized character-sum formula for `TauCeti.repRingPairing` under `[Fintype G]`. -/
theorem repRingPairing_apply (x y : repRing k G) :
    repRingPairing k G x y =
      (Nat.card G : k)⁻¹ * ∑ g : G, repRingCharacter k G x g * repRingCharacter k G y g⁻¹ := by
  rw [repRingPairing_eq_characterPairing, ClassFunction.characterPairing_apply]
  rfl

end PairingFintype

section Pairing

variable {k : Type u} {G : Type v} {H : Type v'} [Field k] [Group G] [Finite G]

/-- `Fintype`-free unfolding of `TauCeti.repRingPairing` via `finsum`. -/
theorem repRingPairing_def (x y : repRing k G) :
    repRingPairing k G x y =
      (Nat.card G : k)⁻¹ * ∑ᶠ g : G, repRingCharacter k G x g * repRingCharacter k G y g⁻¹ := by
  let _ : Fintype G := Fintype.ofFinite G
  rw [repRingPairing_apply, finsum_eq_sum_of_fintype]

/-- Symmetry of the representation-ring character pairing: $\langle x, y \rangle_G =
\langle y, x \rangle_G$. -/
theorem repRingPairing_symm (x y : repRing k G) :
    repRingPairing k G x y = repRingPairing k G y x := by
  let _ : Fintype G := Fintype.ofFinite G
  rw [repRingPairing_eq_characterPairing, repRingPairing_eq_characterPairing]
  exact ClassFunction.characterPairing_symm _ _

/-- Contragredient duality is an isometry of `TauCeti.repRingPairing`:
$\langle x^*, y^* \rangle_G = \langle x, y \rangle_G$. -/
@[simp, grind =]
theorem repRingPairing_repRingDual (x y : repRing k G) :
    repRingPairing k G (repRingDual k G x) (repRingDual k G y) = repRingPairing k G x y := by
  let _ : Fintype G := Fintype.ofFinite G
  rw [repRingPairing_eq_characterPairing, repRingPairing_eq_characterPairing,
    repRingToClassFunction_repRingDual, repRingToClassFunction_repRingDual,
    ClassFunction.characterPairing_invMap_invMap]

/-- Tensor-dual adjunction on the left: $\langle x \cdot z, y \rangle_G = \langle x, y \cdot z^*
\rangle_G$. -/
theorem repRingPairing_mul_left (x z y : repRing k G) :
    repRingPairing k G (x * z) y = repRingPairing k G x (y * repRingDual k G z) := by
  let _ : Fintype G := Fintype.ofFinite G
  rw [repRingPairing_apply, repRingPairing_apply]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [map_mul, map_mul, Pi.mul_apply, Pi.mul_apply, repRingCharacter_repRingDual_apply, inv_inv]
  ring

/-- Tensor-dual adjunction on the right: $\langle x, y \cdot z \rangle_G = \langle x \cdot z^*, y
\rangle_G$. -/
theorem repRingPairing_mul_right (x y z : repRing k G) :
    repRingPairing k G x (y * z) = repRingPairing k G (x * repRingDual k G z) y := by
  rw [repRingPairing_mul_left, repRingDual_apply_repRingDual]

/-- Invariance of `TauCeti.repRingPairing` under group isomorphisms via `TauCeti.repRingResEquiv`.
-/
theorem repRingPairing_repRingResEquiv [Group H] [Finite H] (e : G ≃* H) (x y : repRing k H) :
    repRingPairing k G (repRingResEquiv e x) (repRingResEquiv e y) = repRingPairing k H x y := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype H := Fintype.ofFinite H
  rw [repRingPairing_apply, repRingPairing_apply, Nat.card_congr e.toEquiv]
  congr 1
  exact Fintype.sum_equiv e.toEquiv _ _ fun g ↦ by simp [repRingResEquiv_apply, map_inv]

/-- Invariance of `TauCeti.repRingPairing` under restriction along a group isomorphism
`e : G ≃* H`. -/
@[simp]
theorem repRingPairing_repRingRes_mulEquiv [Group H] [Finite H] (e : G ≃* H) (x y : repRing k H) :
    repRingPairing k G (repRingRes k (e : G →* H) x) (repRingRes k (e : G →* H) y) =
      repRingPairing k H x y := by
  simpa only [repRingResEquiv_apply, MulEquiv.toMonoidHom_eq_coe] using
    repRingPairing_repRingResEquiv e x y

/-- Scalar extension preserves `TauCeti.repRingPairing` along `algebraMap k k'`. -/
@[simp, grind =]
theorem repRingPairing_repRingBaseChange (k' : Type u) [Field k'] [Algebra k k']
    (x y : repRing k G) :
    repRingPairing k' G (repRingBaseChange k' x) (repRingBaseChange k' y) =
      algebraMap k k' (repRingPairing k G x y) := by
  let _ : Fintype G := Fintype.ofFinite G
  rw [repRingPairing_eq_characterPairing, repRingPairing_eq_characterPairing,
    repRingToClassFunction_repRingBaseChange, repRingToClassFunction_repRingBaseChange,
    ClassFunction.characterPairing_map]

/-- Frobenius reciprocity in $R_k(G)$ (left induction form): for any subgroup $S \le G$,
$\langle \mathrm{Ind}_S^G(w), y \rangle_G = \langle w, \mathrm{Res}_S^G(y) \rangle_S$. -/
theorem repRingPairing_repRingInd_left [Invertible (Nat.card G : k)] (S : Subgroup G)
    (w : repRing k S) (y : repRing k G) :
    repRingPairing k G (repRingInd k S w) y =
      repRingPairing k S w (repRingRes k S.subtype y) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  rw [repRingPairing_eq_characterPairing, repRingPairing_eq_characterPairing,
    repRingToClassFunction_repRingInd, repRingToClassFunction_repRingRes]
  exact characterPairing_ind (isUnit_of_invertible _) (repRingToClassFunction k S w)
    (repRingToClassFunction k G y)

/-- Frobenius reciprocity in $R_k(G)$ (right induction form):
$\langle y, \mathrm{Ind}_S^G(w) \rangle_G = \langle \mathrm{Res}_S^G(y), w \rangle_S$. -/
theorem repRingPairing_repRingInd_right [Invertible (Nat.card G : k)] (S : Subgroup G)
    (y : repRing k G) (w : repRing k S) :
    repRingPairing k G y (repRingInd k S w) =
      repRingPairing k S (repRingRes k S.subtype y) w := by
  have hS : IsUnit (Nat.card S : k) := isUnit_natCard_subgroup S (isUnit_of_invertible _)
  let _ : Invertible (Nat.card S : k) := hS.invertible
  rw [repRingPairing_symm, repRingPairing_repRingInd_left, repRingPairing_symm]

/-- On representation classes $[V], [W] \in R_k(G)$, the character pairing computes the intertwiner
dimension $\dim_k \mathrm{Hom}_{k[G]}(W, V)$. -/
theorem repRingPairing_of_of_eq_finrank [Invertible (Nat.card G : k)] (V W : FDRep k G) :
    repRingPairing k G (SplitK0.of V) (SplitK0.of W) = (Module.finrank k (W ⟶ V) : k) := by
  let _ : Fintype G := Fintype.ofFinite G
  rw [repRingPairing_eq_characterPairing, repRingToClassFunction_of, repRingToClassFunction_of,
    ClassFunction.characterPairing_ofFDRep_eq_finrank]

/-- Pairing a representation class $[V]$ with $1 \in R_k(G)$ computes the invariant-subspace
dimension $\dim_k V^G$. -/
theorem repRingPairing_of_one_eq_finrank_invariants [Invertible (Nat.card G : k)]
    (V : FDRep k G) :
    repRingPairing k G (SplitK0.of V) 1 =
      (Module.finrank k (Representation.invariants V.ρ) : k) := by
  let _ : Fintype G := Fintype.ofFinite G
  rw [repRingPairing_apply]
  simp only [repRingCharacter_of, map_one, Pi.one_apply, mul_one]
  exact FDRep.average_char_eq_finrank_invariants V

/-- Non-isomorphic simple objects $V, W \in \mathrm{FDRep}_k(G)$ have orthogonal classes in
$R_k(G)$ over any field $k$. -/
theorem repRingPairing_of_simple_eq_zero (V W : FDRep k G) [Simple V] [Simple W]
    (h : IsEmpty (V ≅ W)) :
    repRingPairing k G (SplitK0.of V) (SplitK0.of W) = 0 := by
  let _ : Fintype G := Fintype.ofFinite G
  rw [repRingPairing_eq_characterPairing, repRingToClassFunction_of, repRingToClassFunction_of]
  exact ClassFunction.characterPairing_ofFDRep_eq_zero V W h

/-- Over an algebraically closed field in which $|G|$ is invertible, every simple object class
$[V] \in R_k(G)$ has self-pairing $1$. -/
@[simp]
theorem repRingPairing_of_simple_self [Invertible (Nat.card G : k)] [IsAlgClosed k]
    (V : FDRep k G) [Simple V] :
    repRingPairing k G (SplitK0.of V) (SplitK0.of V) = 1 := by
  let _ : Fintype G := Fintype.ofFinite G
  rw [repRingPairing_eq_characterPairing, repRingToClassFunction_of,
    ClassFunction.characterPairing_ofFDRep_self]

/-- Over an algebraically closed field in which $|G|$ is invertible, simple object classes in
$R_k(G)$ are Kronecker orthonormal under `TauCeti.repRingPairing`. -/
theorem repRingPairing_of_simple_orthonormal [Invertible (Nat.card G : k)] [IsAlgClosed k]
    (V W : FDRep k G) [Simple V] [Simple W] [Decidable (Nonempty (V ≅ W))] :
    repRingPairing k G (SplitK0.of V) (SplitK0.of W) =
      if Nonempty (V ≅ W) then 1 else 0 := by
  let _ : Fintype G := Fintype.ofFinite G
  rw [repRingPairing_eq_characterPairing, repRingToClassFunction_of, repRingToClassFunction_of,
    ClassFunction.characterPairing_ofFDRep_orthonormal V W]
  congr

/-- Over any field $k$, the character pairing of any two virtual classes $x, y \in R_k(G)$ lies in
the image of $\mathbb{Z} \to k$ (with $|G|$ invertible this computes an alternating sum of
intertwiner dimensions). -/
theorem exists_intCast_eq_repRingPairing (x y : repRing k G) :
    ∃ m : ℤ, (m : k) = repRingPairing k G x y := by
  let _ : Fintype G := Fintype.ofFinite G
  have hx : (repRingToClassFunction k G x : G → k) ∈ virtualCharacters k G :=
    repRingCharacter_mem_virtualCharacters x
  have hy : (repRingToClassFunction k G y : G → k) ∈ virtualCharacters k G :=
    repRingCharacter_mem_virtualCharacters y
  obtain ⟨m, hm⟩ := exists_characterPairing_eq_intCast hx hy
  exact ⟨m, hm.symm.trans (repRingPairing_eq_characterPairing x y).symm⟩

/-- Over an algebraically closed field of characteristic zero, the classes $\{[V_i]\}_{i \in \iota}$
of any family of pairwise non-isomorphic simple objects in $\mathrm{FDRep}_k(G)$ are
$\mathbb{Z}$-linearly independent in $R_k(G)$. -/
theorem linearIndependent_int_of_simple [CharZero k] [IsAlgClosed k] {ι : Type*}
    (V : ι → FDRep k G) [∀ i, Simple (V i)] (hV : Pairwise fun i j ↦ IsEmpty (V i ≅ V j)) :
    LinearIndependent ℤ (fun i : ι ↦ (SplitK0.of (V i) : repRing k G)) := by
  classical
  let _ : Invertible (Nat.card G : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  refine linearIndependent_iff'.mpr fun s c hc i hi ↦ ?_
  let φ : repRing k G →+ k := (repRingPairing k G).flip (SplitK0.of (V i))
  have hpair := congrArg φ hc
  rw [map_sum, map_zero] at hpair
  have hterm (j : ι) :
      φ (c j • SplitK0.of (V j)) = if j = i then (c i : k) else 0 := by
    rw [map_zsmul]
    change c j • repRingPairing k G (SplitK0.of (V j)) (SplitK0.of (V i)) = _
    by_cases hji : j = i
    · subst hji; simp
    · rw [repRingPairing_of_simple_eq_zero (V j) (V i) (hV hji), zsmul_zero]
      exact (ite_eq_right_iff.mpr fun h ↦ (hji h).elim).symm
  simp_rw [hterm] at hpair
  rw [Finset.sum_ite_eq' s i, ite_eq_left_iff.mpr fun h ↦ (h hi).elim, Int.cast_eq_zero] at hpair
  exact hpair

end Pairing

/-! ### Characteristic-zero positive-definiteness and norm-one irreducibility over general fields -/

section CharZeroPairing

variable {k : Type u} {G : Type v} [Field k] [CharZero k] [Group G] [Finite G]

/-- Over an **arbitrary** field $k$ of characteristic zero (without assuming algebraic closure),
the self-pairing $\langle x, x \rangle_G$ of every $x \in R_k(G)$ is the cast of a unique natural
number $n \in \mathbb{N}$. -/
theorem existsUnique_natCast_eq_repRingPairing_self (x : repRing k G) :
    ∃! n : ℕ, (n : k) = repRingPairing k G x x := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Invertible (Nat.card G : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let K := AlgebraicClosure k
  let _ : Invertible (Nat.card G : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  set xK : repRing K G := repRingBaseChange K x
  have hxK : (repRingToClassFunction K G xK : G → K) ∈ virtualCharacters K G :=
    repRingCharacter_mem_virtualCharacters xK
  obtain ⟨c, hc⟩ := mem_virtualCharacters_iff.mp hxK
  have hpairK : repRingPairing K G xK xK = ((∑ i, c i * c i : ℤ) : K) := by
    rw [repRingPairing_eq_characterPairing]
    exact characterPairing_eq_intCast_sum hc hc
  have hnn : 0 ≤ ∑ i, c i * c i := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (c i)
  refine ⟨(∑ i, c i * c i).toNat, ?_, fun m hm ↦ ?_⟩
  · apply (algebraMap k K).injective
    rw [map_natCast, ← repRingPairing_repRingBaseChange K x x, hpairK,
      ← Int.cast_natCast (R := K), Int.toNat_of_nonneg hnn]
  · refine Nat.cast_injective (R := k) (hm.trans ?_)
    apply (algebraMap k K).injective
    rw [← repRingPairing_repRingBaseChange K x x, map_natCast, hpairK,
      ← Int.cast_natCast (R := K), Int.toNat_of_nonneg hnn]

/-- Over an arbitrary field $k$ of characteristic zero, the character pairing on $R_k(G)$ is
anisotropic: $\langle x, x \rangle_G = 0 \iff x = 0$. -/
@[simp, grind =]
theorem repRingPairing_self_eq_zero_iff (x : repRing k G) :
    repRingPairing k G x x = 0 ↔ x = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hx ↦ by subst hx; simp⟩
  let _ : Fintype G := Fintype.ofFinite G
  let K := AlgebraicClosure k
  let _ : Invertible (Nat.card G : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let _ : Invertible (Nat.card G : K) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  set xK : repRing K G := repRingBaseChange K x
  have hxK : (repRingToClassFunction K G xK : G → K) ∈ virtualCharacters K G :=
    repRingCharacter_mem_virtualCharacters xK
  obtain ⟨c, hc⟩ := mem_virtualCharacters_iff.mp hxK
  have hK0 : repRingPairing K G xK xK = 0 := by
    rw [repRingPairing_repRingBaseChange K x x, h0, map_zero]
  have hsumK : ((∑ i, c i * c i : ℤ) : K) = 0 := by
    rw [← characterPairing_eq_intCast_sum hc hc, ← repRingPairing_eq_characterPairing, hK0]
  have hsum : ∑ i, c i * c i = 0 := Int.cast_eq_zero.mp hsumK
  have hc0 : ∀ i, c i = 0 := fun i ↦
    mul_self_eq_zero.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (c j)).mp hsum i
        (Finset.mem_univ i)
  have hchar0 : repRingCharacter K G xK =
      repRingCharacter K G (repRingBaseChange (k := k) K 0) := by
    rw [map_zero, map_zero, ← coe_repRingToClassFunction, hc]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hc0 i]; simp
  exact repRingBaseChange_injective K (repRingCharacter_injective hchar0)

/-- Over an arbitrary field $k$ of characteristic zero, `TauCeti.repRingPairing` is nondegenerate:
if $\langle x, y \rangle_G = 0$ for every $y \in R_k(G)$, then $x = 0$. -/
theorem eq_zero_of_forall_repRingPairing_eq_zero {x : repRing k G}
    (h : ∀ y : repRing k G, repRingPairing k G x y = 0) : x = 0 :=
  (repRingPairing_self_eq_zero_iff x).mp (h x)

/-- **Norm-one irreducibility in $R_k(G)$ over arbitrary fields of characteristic zero**: if
$\langle x, x \rangle_G = 1$ and $\varepsilon_{k, G}(x) \ge 0$, then $x = [V]$ for a simple
representation $V \in \mathrm{FDRep}_k(G)$ whose endomorphism algebra is one-dimensional
($\dim_k \mathrm{End}_{k[G]}(V) = 1$). -/
theorem exists_simple_of_repRingPairing_self_eq_one {x : repRing k G}
    (hnorm : repRingPairing k G x x = 1) (hrank : 0 ≤ repRingRank k G x) :
    ∃ V : FDRep k G, Simple V ∧ Module.finrank k (V ⟶ V) = 1 ∧ x = SplitK0.of V := by
  let _ : Fintype G := Fintype.ofFinite G
  have hdeg : (repRingToClassFunction k G x : G → k) 1 = ((repRingRank k G x).toNat : k) := by
    rw [coe_repRingToClassFunction_apply, repRingCharacter_apply_one, ← Int.cast_natCast,
      Int.toNat_of_nonneg hrank]
  have hnorm' :
      ClassFunction.characterPairing (repRingToClassFunction k G x)
        (repRingToClassFunction k G x) = 1 :=
    (repRingPairing_eq_characterPairing x x).symm.trans hnorm
  have hvirt : (repRingToClassFunction k G x : G → k) ∈ virtualCharacters k G :=
    repRingCharacter_mem_virtualCharacters x
  obtain ⟨V, hsimple, hend, hchar⟩ :=
    exists_simple_character_eq_of_characterPairing_self_eq_one hvirt hnorm' hdeg
  refine ⟨V, hsimple, hend, repRingCharacter_injective ?_⟩
  rw [repRingCharacter_of, hchar, coe_repRingToClassFunction]

end CharZeroPairing

/-! ### Subgroup-family induction ideals and Artin–Brauer theorems in $R_k(G)$ -/

section FamilyIndIdeal

variable {k G : Type u} [Field k] [Group G] [Finite G]

variable (k G) in
/-- The $\mathcal{F}$-induction ideal $I_{\mathcal{F}}(G) := \bigsqcup_{S \in \mathcal{F}}
\mathrm{im}(\mathrm{Ind}_S^G) \trianglelefteq R_k(G)$ of a finite group $G$ generated by classes
induced from subgroups satisfying $P$. -/
noncomputable def repRingFamilyIndIdeal (P : Subgroup G → Prop) : Ideal (repRing k G) :=
  ⨆ (S : Subgroup G) (_ : P S), repRingIndIdeal k S

/-- Unfolding `TauCeti.repRingFamilyIndIdeal`. -/
lemma repRingFamilyIndIdeal_def (P : Subgroup G → Prop) :
    repRingFamilyIndIdeal k G P = ⨆ (S : Subgroup G) (_ : P S), repRingIndIdeal k S := (rfl)

/-- For every subgroup $S \le G$ satisfying $P S$, `TauCeti.repRingIndIdeal k S` is contained in
`TauCeti.repRingFamilyIndIdeal k G P`. -/
theorem repRingIndIdeal_le_repRingFamilyIndIdeal {P : Subgroup G → Prop} {S : Subgroup G}
    (hS : P S) : repRingIndIdeal k S ≤ repRingFamilyIndIdeal k G P :=
  le_iSup₂ (f := fun (S : Subgroup G) (_ : P S) ↦ repRingIndIdeal k S) S hS

/-- Any induced class $\mathrm{Ind}_S^G(z)$ from a subgroup $S$ satisfying $P S$ belongs to
`TauCeti.repRingFamilyIndIdeal k G P`. -/
theorem repRingInd_mem_repRingFamilyIndIdeal {P : Subgroup G → Prop} {S : Subgroup G}
    (hS : P S) (z : repRing k S) :
    repRingInd k S z ∈ repRingFamilyIndIdeal k G P :=
  repRingIndIdeal_le_repRingFamilyIndIdeal hS (mem_repRingIndIdeal_iff.mpr ⟨z, rfl⟩)

/-- Monotonicity of `TauCeti.repRingFamilyIndIdeal` in the subgroup predicate $P$. -/
theorem repRingFamilyIndIdeal_mono {P Q : Subgroup G → Prop}
    (hPQ : ∀ S : Subgroup G, P S → Q S) :
    repRingFamilyIndIdeal k G P ≤ repRingFamilyIndIdeal k G Q :=
  iSup₂_le fun S hS ↦ repRingIndIdeal_le_repRingFamilyIndIdeal (hPQ S hS)

/-- Unit criterion: $I_{\mathcal{F}}(G) = \top$ if and only if $1 \in I_{\mathcal{F}}(G)$. -/
theorem repRingFamilyIndIdeal_eq_top_iff (P : Subgroup G → Prop) :
    repRingFamilyIndIdeal k G P = ⊤ ↔ (1 : repRing k G) ∈ repRingFamilyIndIdeal k G P :=
  Ideal.eq_top_iff_one (repRingFamilyIndIdeal k G P)

/-- Exact character-lattice bridge: the additive image of `TauCeti.repRingFamilyIndIdeal k G P`
under `TauCeti.repRingCharacter k G` equals `TauCeti.ClassFunction.indVirtualCharacters k G P`. -/
theorem map_repRingCharacter_repRingFamilyIndIdeal (P : Subgroup G → Prop) :
    AddSubgroup.map (repRingCharacter k G).toAddMonoidHom
        (repRingFamilyIndIdeal k G P).toAddSubgroup =
      ClassFunction.indVirtualCharacters k G P := by
  apply le_antisymm
  · rw [AddSubgroup.map_le_iff_le_comap]
    let J : Ideal (repRing k G) :=
      { carrier := {x | repRingCharacter k G x ∈ ClassFunction.indVirtualCharacters k G P}
        add_mem' := fun {a b} ha hb ↦ by
          change repRingCharacter k G (a + b) ∈ ClassFunction.indVirtualCharacters k G P
          rw [map_add]
          exact add_mem ha hb
        zero_mem' := by
          change repRingCharacter k G 0 ∈ ClassFunction.indVirtualCharacters k G P
          rw [map_zero]
          exact zero_mem _
        smul_mem' := fun r {x} hx ↦ by
          change repRingCharacter k G (r * x) ∈ ClassFunction.indVirtualCharacters k G P
          rw [map_mul]
          exact ClassFunction.mul_mem_indVirtualCharacters
            (repRingCharacter_mem_virtualCharacters r) hx }
    have hle : repRingFamilyIndIdeal k G P ≤ J := by
      rw [repRingFamilyIndIdeal_def]
      refine iSup₂_le fun S hS z hz ↦ ?_
      obtain ⟨w, rfl⟩ := mem_repRingIndIdeal_iff.mp hz
      change repRingCharacter k G (repRingInd k S w) ∈ ClassFunction.indVirtualCharacters k G P
      rw [repRingCharacter_repRingInd]
      exact ClassFunction.indClassFun_mem_indVirtualCharacters hS
        (repRingCharacter_mem_virtualCharacters w)
    exact fun x hx ↦ hle hx
  · refine ClassFunction.indVirtualCharacters_le_iff.mpr fun S hS ψ hψ ↦ ?_
    obtain ⟨w, rfl⟩ := (mem_range_repRingCharacter_iff (k := k) (G := S)).mpr hψ
    exact ⟨repRingInd k S w, repRingInd_mem_repRingFamilyIndIdeal hS w,
      repRingCharacter_repRingInd w⟩

/-- Every cyclic subgroup of a finite group is Brauer elementary, so
$I_{\mathrm{cyc}}(G) \le I_{\mathrm{elem}}(G)$. -/
theorem repRingFamilyIndIdeal_isCyclic_le_isElementary :
    repRingFamilyIndIdeal k G (fun C ↦ IsCyclic C) ≤
      repRingFamilyIndIdeal k G (fun E ↦ IsElementary E) :=
  repRingFamilyIndIdeal_mono fun C hC ↦ by
    let _ : IsCyclic C := hC
    exact isElementary_of_isCyclic

/-- **Artin's induction theorem in $R_k(G)$**: in characteristic zero, $|G| \cdot x \in
I_{\mathrm{cyc}}(G)$ for every virtual representation $x \in R_k(G)$. -/
theorem natCard_nsmul_mem_repRingFamilyIndIdeal_isCyclic [CharZero k] (x : repRing k G) :
    Nat.card G • x ∈ repRingFamilyIndIdeal k G (fun C ↦ IsCyclic C) := by
  have hchar : repRingCharacter k G (Nat.card G • (1 : repRing k G)) ∈
      ClassFunction.indVirtualCharacters k G (fun C ↦ IsCyclic C) := by
    rw [map_nsmul, map_one]
    exact ClassFunction.natCard_nsmul_one_mem_indVirtualCharacters_isCyclic
  rw [← map_repRingCharacter_repRingFamilyIndIdeal] at hchar
  obtain ⟨y, hy, hy_eq⟩ := hchar
  have h1 : Nat.card G • (1 : repRing k G) = y := repRingCharacter_injective hy_eq.symm
  have hmem1 : Nat.card G • (1 : repRing k G) ∈
      repRingFamilyIndIdeal k G (fun C ↦ IsCyclic C) := h1 ▸ hy
  have hmul : x * (Nat.card G • (1 : repRing k G)) = Nat.card G • x := by
    rw [nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_comm]
  rw [← hmul]
  exact Ideal.mul_mem_left _ x hmem1

/-- **Brauer's induction theorem in $R_k(G)$**: over an algebraically closed field of
characteristic zero, the elementary-subgroup induction ideal equals all of $R_k(G)$. -/
theorem repRingFamilyIndIdeal_isElementary_eq_top [CharZero k] [IsAlgClosed k] :
    repRingFamilyIndIdeal k G (fun E ↦ IsElementary E) = ⊤ := by
  rw [repRingFamilyIndIdeal_eq_top_iff]
  have hchar : repRingCharacter k G 1 ∈
      ClassFunction.indVirtualCharacters k G (fun E ↦ IsElementary E) := by
    rw [map_one, ClassFunction.indVirtualCharacters_eq_virtualCharacters_isElementary]
    exact one_mem_virtualCharacters
  rw [← map_repRingCharacter_repRingFamilyIndIdeal] at hchar
  obtain ⟨y, hy, hy_eq⟩ := hchar
  exact repRingCharacter_injective hy_eq ▸ hy

/-- **Brauer's characterization of virtual characters via $R_k(G)$**: over an algebraically closed
field of characteristic zero, a class function $f \in \mathrm{CF}_k(G)$ belongs to the range of
`TauCeti.repRingCharacter k G` if and only if for every Brauer elementary subgroup $E \le G$ its
restriction $f \circ E.\mathrm{subtype}$ belongs to the range of `TauCeti.repRingCharacter k E`. -/
theorem mem_range_repRingCharacter_iff_forall_isElementary [CharZero k] [IsAlgClosed k]
    {f : G → k} (hf : f ∈ ClassFunction k G) :
    f ∈ (repRingCharacter k G : repRing k G →+ (G → k)).range ↔
      ∀ E : Subgroup G, IsElementary E →
        f ∘ E.subtype ∈ (repRingCharacter k E : repRing k E →+ (E → k)).range := by
  simp_rw [mem_range_repRingCharacter_iff]
  exact mem_virtualCharacters_iff_forall_comp_subtype_isElementary hf

end FamilyIndIdeal

/-! ### Klein four-group separation between cyclic and elementary induction ideals -/

section KleinFour

private theorem sq_eq_one_kleinFour {G : Type*} [Group G]
    (e : G ≃* Multiplicative (ZMod 2 × ZMod 2)) (g : G) : g ^ 2 = 1 := by
  apply e.injective
  rw [map_pow, map_one]
  obtain ⟨p, hp⟩ : ∃ p : ZMod 2 × ZMod 2, Multiplicative.ofAdd p = e g := ⟨(e g).toAdd, rfl⟩
  rw [← hp, ← ofAdd_nsmul]
  have hp2 : 2 • p = 0 := by ext <;> simp [two_smul, CharTwo.add_self_eq_zero]
  rw [hp2, ofAdd_zero]

private theorem two_dvd_index_of_isCyclic_of_equiv_kleinFour {G : Type*} [Group G]
    (e : G ≃* Multiplicative (ZMod 2 × ZMod 2)) (C : Subgroup G) [IsCyclic C] : 2 ∣ C.index := by
  have : Finite G := Finite.of_equiv _ e.symm.toEquiv
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := C)
  have hord : orderOf g = Nat.card C := orderOf_eq_card_of_forall_mem_zpowers hg
  have hg2 : g ^ 2 = 1 := Subtype.ext (sq_eq_one_kleinFour e (g : G))
  have hdvd2 : Nat.card C ∣ 2 := hord ▸ orderOf_dvd_of_pow_eq_one hg2
  have hle : Nat.card C ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
  have hpos : 0 < Nat.card C := Nat.card_pos
  have hmul : Nat.card C * C.index = 4 := by
    rw [C.card_mul_index, Nat.card_congr e.toEquiv]
    simp
  interval_cases hcard : Nat.card C
  · refine ⟨2, ?_⟩; omega
  · refine ⟨1, ?_⟩; omega

/-- Over **every** field $k$ and any group $G$ isomorphic to the Klein four-group
$\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z})$, every element of
$I_{\mathrm{cyc}}(G)$ has even virtual dimension. -/
theorem two_dvd_repRingRank_of_mem_repRingFamilyIndIdeal_of_equiv_kleinFour {k G : Type u}
    [Field k] [Group G] [Finite G] (e : G ≃* Multiplicative (ZMod 2 × ZMod 2)) {x : repRing k G}
    (hx : x ∈ repRingFamilyIndIdeal k G (fun C ↦ IsCyclic C)) :
    (2 : ℤ) ∣ repRingRank k G x := by
  let E : Ideal (repRing k G) := Ideal.comap (repRingRank k G) (Ideal.span {(2 : ℤ)})
  have hle : repRingFamilyIndIdeal k G (fun C ↦ IsCyclic C) ≤ E := by
    rw [repRingFamilyIndIdeal_def]
    refine iSup₂_le fun C hC z hz ↦ ?_
    let _ : IsCyclic C := hC
    obtain ⟨w, rfl⟩ := mem_repRingIndIdeal_iff.mp hz
    rw [Ideal.mem_comap, Ideal.mem_span_singleton, repRingRank_repRingInd]
    exact dvd_mul_of_dvd_left
      (Int.natCast_dvd_natCast.mpr (two_dvd_index_of_isCyclic_of_equiv_kleinFour e C)) _
  simpa only [E, Ideal.mem_comap, Ideal.mem_span_singleton] using hle hx

/-- Over **every** field $k$, every virtual representation in the cyclic induction ideal
$I_{\mathrm{cyc}}(V_4)$ on $V_4 = \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z} \times
\mathbb{Z}/2\mathbb{Z})$ has even virtual dimension. -/
theorem two_dvd_repRingRank_of_mem_repRingFamilyIndIdeal_kleinFour_isCyclic {k : Type} [Field k]
    {x : repRing k (Multiplicative (ZMod 2 × ZMod 2))}
    (hx : x ∈ repRingFamilyIndIdeal k (Multiplicative (ZMod 2 × ZMod 2)) (fun C ↦ IsCyclic C)) :
    (2 : ℤ) ∣ repRingRank k (Multiplicative (ZMod 2 × ZMod 2)) x :=
  two_dvd_repRingRank_of_mem_repRingFamilyIndIdeal_of_equiv_kleinFour (MulEquiv.refl _) hx

/-- Over every field $k$, the multiplicative identity $1 \in R_k(V_4)$ does not lie in the cyclic
induction ideal $I_{\mathrm{cyc}}(V_4)$. -/
theorem one_notMem_repRingFamilyIndIdeal_kleinFour_isCyclic (k : Type) [Field k] :
    (1 : repRing k (Multiplicative (ZMod 2 × ZMod 2))) ∉
      repRingFamilyIndIdeal k (Multiplicative (ZMod 2 × ZMod 2)) (fun C ↦ IsCyclic C) := by
  intro h1
  have hdvd := two_dvd_repRingRank_of_mem_repRingFamilyIndIdeal_kleinFour_isCyclic h1
  rw [map_one] at hdvd
  exact (by decide : ¬ ((2 : ℤ) ∣ 1)) hdvd

/-- Over every field $k$, the cyclic induction ideal $I_{\mathrm{cyc}}(V_4)$ is a proper ideal of
$R_k(V_4)$: Artin's multiplier cannot be improved to $1$ on $V_4$. -/
theorem repRingFamilyIndIdeal_kleinFour_isCyclic_ne_top (k : Type) [Field k] :
    repRingFamilyIndIdeal k (Multiplicative (ZMod 2 × ZMod 2)) (fun C ↦ IsCyclic C) ≠ ⊤ := by
  rw [Ne, repRingFamilyIndIdeal_eq_top_iff]
  exact one_notMem_repRingFamilyIndIdeal_kleinFour_isCyclic k

/-- Over every field $k$, the elementary induction ideal $I_{\mathrm{elem}}(V_4)$ equals all of
$R_k(V_4)$ because $V_4$ itself is a $2$-group and hence $2$-elementary. -/
theorem repRingFamilyIndIdeal_kleinFour_isElementary_eq_top (k : Type) [Field k] :
    repRingFamilyIndIdeal k (Multiplicative (ZMod 2 × ZMod 2)) (fun E ↦ IsElementary E) = ⊤ := by
  rw [repRingFamilyIndIdeal_eq_top_iff]
  have hElem : IsElementary (⊤ : Subgroup (Multiplicative (ZMod 2 × ZMod 2))) := by
    refine isElementary_def.mpr ⟨2, Nat.prime_two, isPElementary_of_isPGroup (by decide) ?_⟩
    intro x
    refine ⟨1, Subtype.ext ?_⟩
    rw [pow_one, Subgroup.coe_pow, OneMemClass.coe_one]
    exact sq_eq_one_kleinFour (MulEquiv.refl _) x.val
  have h1 : repRingInd k (⊤ : Subgroup (Multiplicative (ZMod 2 × ZMod 2))) 1 = 1 := by
    rw [SplitK0.one_def, SplitK0.one_def, repRingInd_of]
    exact SplitK0.of_congr (FDRep.indFDRepTopResIso (𝟙_ (FDRep k _))).symm
  rw [← h1]
  exact repRingInd_mem_repRingFamilyIndIdeal hElem 1

/-- Strict inclusion $I_{\mathrm{cyc}}(V_4) < I_{\mathrm{elem}}(V_4)$ over every field $k$. -/
theorem repRingFamilyIndIdeal_kleinFour_isCyclic_lt_isElementary (k : Type) [Field k] :
    repRingFamilyIndIdeal k (Multiplicative (ZMod 2 × ZMod 2)) (fun C ↦ IsCyclic C) <
      repRingFamilyIndIdeal k (Multiplicative (ZMod 2 × ZMod 2)) (fun E ↦ IsElementary E) := by
  refine lt_of_le_of_ne repRingFamilyIndIdeal_isCyclic_le_isElementary ?_
  rw [repRingFamilyIndIdeal_kleinFour_isElementary_eq_top]
  exact repRingFamilyIndIdeal_kleinFour_isCyclic_ne_top k

/-- Concrete non-vacuity witness: over every field $k$, the representation ring $R_k(V_4)$ is
nontrivial and separates its cyclic and elementary induction ideals. -/
theorem nontrivial_repRing_kleinFour (k : Type) [Field k] :
    Nontrivial (repRing k (Multiplicative (ZMod 2 × ZMod 2))) ∧
      repRingFamilyIndIdeal k (Multiplicative (ZMod 2 × ZMod 2)) (fun C ↦ IsCyclic C) <
        repRingFamilyIndIdeal k (Multiplicative (ZMod 2 × ZMod 2)) (fun E ↦ IsElementary E) :=
  ⟨inferInstance, repRingFamilyIndIdeal_kleinFour_isCyclic_lt_isElementary k⟩

end KleinFour

end TauCeti
