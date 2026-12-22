module

public import PaperLib.GroupTheory.HomotopyBraid.ReducedMagnus
public import PaperLib.GroupTheory.HomotopyBraid.StrandDeletion

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# Homotopy Braid Groups, Habegger–Lin Combing, Faithfulness, and Strand Deletion

This module defines the $n$-strand homotopy braid group $hB_n$ (`HomotopyBraidGroup n`) via
Goldsmith's link-homotopy presentation as a quotient of `TauCeti.BraidGroup n`, constructs the
strand-permutation homomorphism and pure homotopy braid group $hPB_n$, proves in Lean with standard
axioms that the
homotopy Artin representation `HomotopyBraidGroup.artinRep : HomotopyBraidGroup n →*
MulAut (ReducedFreeGroup n)` is well-defined and injective, establishes the Habegger–Lin combing
isomorphism for $hPB_n$, proves that $hPB_n$ is torsion-free, and descends general strand deletion
to $hB_n$.

## Main declarations

- `HomotopyBraidGroup.castLeHom`, `HomotopyBraidGroup.graffPureLastGen`,
  `HomotopyBraidGroup.graffPureLastHom`: iterated braid strand inclusion and Graff-convention
  last-strand pure braid generators.
- `HomotopyBraidGroup.relSet`, `HomotopyBraidGroup.relNormal`, `HomotopyBraidGroup`,
  `HomotopyBraidGroup.mk`, `HomotopyBraidGroup.sigma`, `HomotopyBraidGroup.subsingleton_zero`,
  `HomotopyBraidGroup.subsingleton_one`, `HomotopyBraidGroup.hom_ext`,
  `HomotopyBraidGroup.induction_on`: Goldsmith's link-homotopy quotient presentation of $hB_n$.
- `HomotopyBraidGroup.relNormal_le_pureSubgroup`, `HomotopyBraidGroup.ker_mk_le_pureSubgroup`,
  `HomotopyBraidGroup.permHom`, `HomotopyBraidGroup.pureSubgroup`: strand-permutation homomorphism
  and pure homotopy braid group $hPB_n$.
- `HomotopyBraidGroup.braidToRFArtin`, `HomotopyBraidGroup.relNormal_le_ker_braidToRFArtin`,
  `HomotopyBraidGroup.artinRep`, `HomotopyBraidGroup.artinRep_orderedGenProd`,
  `HomotopyBraidGroup.exists_conj_artinRep_of`: homotopy Artin representation on
  `ReducedFreeGroup n` and its invariance properties.
- `HomotopyBraidGroup.castSuccHom`, `HomotopyBraidGroup.pureLastHom`,
  `HomotopyBraidGroup.artinRep_pureLastHom_last`,
  `HomotopyBraidGroup.killLast_artinRep_pureLastHom`,
  `HomotopyBraidGroup.killLast_artinRep_castSuccHom`, `HomotopyBraidGroup.artinRep_injective`,
  `HomotopyBraidGroup.pureArtinRep`, `HomotopyBraidGroup.pureBraidCombingEquiv`,
  `HomotopyBraidGroup.isMulTorsionFree_pureSubgroup`: Habegger–Lin combing, faithfulness of
  `artinRep`, and torsion-freeness of $hPB_n$.
- `HomotopyBraidGroup.strandStab`, `HomotopyBraidGroup.projReduced`,
  `HomotopyBraidGroup.forgetStrand`, `HomotopyBraidGroup.permHom_forgetStrand`: homotopy strand
  stabilizers and general strand-deletion homomorphisms.
- `HomotopyBraidGroup.sigma_zero_ne_one_two`, `HomotopyBraidGroup.sigma_zero_sq_ne_one_two`,
  `HomotopyBraidGroup.not_commute_sigma_three`: non-vacuity witnesses.

## References

* Emmanuel Graff, *Homotopy braid groups are torsion-free*, arXiv:2405.04422 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open scoped commutatorElement

namespace HomotopyBraidGroup

/-! ### 1. Iterated Strand Inclusion and Goldsmith's Link-Homotopy Presentation -/

section Presentation

/-- Iterated strand inclusion `TauCeti.BraidGroup m →* TauCeti.BraidGroup n` for `m ≤ n`,
sending each elementary crossing `sigma i` to `sigma ⟨i.1, _⟩`. -/
def castLeHom {m n : ℕ} (h : m ≤ n) : TauCeti.BraidGroup m →* TauCeti.BraidGroup n :=
  TauCeti.BraidGroup.lift (fun i : Fin (m - 1) ↦ TauCeti.BraidGroup.sigma ⟨i.val, by omega⟩)
    (fun hij ↦ TauCeti.BraidGroup.sigma_mul_sigma_comm (by simpa using hij))
    (fun hij ↦ TauCeti.BraidGroup.sigma_braid (by simpa using hij))

/-- Evaluating `castLeHom h` on an elementary crossing `sigma i` preserves the crossing index. -/
@[simp, grind =]
theorem castLeHom_sigma {m n : ℕ} (h : m ≤ n) (i : Fin (m - 1)) :
    castLeHom h (TauCeti.BraidGroup.sigma i) = TauCeti.BraidGroup.sigma ⟨i.val, by omega⟩ := by
  rw [castLeHom, TauCeti.BraidGroup.lift_sigma]

/-- On equal strand counts, `castLeHom (le_refl n)` is the identity homomorphism. -/
@[simp]
theorem castLeHom_rfl (n : ℕ) :
    castLeHom (le_refl n) = MonoidHom.id (TauCeti.BraidGroup n) :=
  TauCeti.BraidGroup.hom_ext fun i ↦ by simp

/-- Functorial composition law for iterated strand inclusions. -/
theorem castLeHom_comp {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    (castLeHom hmn).comp (castLeHom hkm) = castLeHom (hkm.trans hmn) :=
  TauCeti.BraidGroup.hom_ext fun i ↦ by simp

/-- One-step strand inclusion `castLeHom (Nat.le_succ m)` coincides with
`TauCeti.BraidGroup.castSuccHom m`. -/
@[simp, grind =]
theorem castLeHom_succ (m : ℕ) :
    castLeHom (Nat.le_succ m) = TauCeti.BraidGroup.castSuccHom m :=
  TauCeti.BraidGroup.hom_ext fun i ↦ by
    rw [castLeHom_sigma, TauCeti.BraidGroup.castSuccHom_sigma]

/-- Mirroring crossings commutes with `TauCeti.BraidGroup.castSuccHom`. -/
theorem mirrorAut_castSuccHom (n : ℕ) (b : TauCeti.BraidGroup n) :
    TauCeti.BraidGroup.mirrorAut (n + 1) (TauCeti.BraidGroup.castSuccHom n b) =
      TauCeti.BraidGroup.castSuccHom n (TauCeti.BraidGroup.mirrorAut n b) := by
  have h : (TauCeti.BraidGroup.mirrorAut (n + 1)).toMonoidHom.comp
      (TauCeti.BraidGroup.castSuccHom n) =
      (TauCeti.BraidGroup.castSuccHom n).comp (TauCeti.BraidGroup.mirrorAut n).toMonoidHom :=
    TauCeti.BraidGroup.hom_ext fun i ↦ by simp [TauCeti.BraidGroup.castSuccHom_sigma]
  exact DFunLike.congr_fun h b

/-- Iterated strand inclusion preserves pure braids. -/
theorem castLeHom_mem_pureSubgroup {m n : ℕ} (h : m ≤ n) {b : TauCeti.BraidGroup m}
    (hb : b ∈ TauCeti.BraidGroup.pureSubgroup m) :
    castLeHom h b ∈ TauCeti.BraidGroup.pureSubgroup n := by
  induction h with
  | refl => simpa using hb
  | step hle ih =>
    rw [← castLeHom_comp hle (Nat.le_succ _), MonoidHom.comp_apply, castLeHom_succ]
    exact (TauCeti.BraidGroup.mem_pureSubgroup_castSuccHom_iff _).mpr ih

/-- The `k`-th Graff-convention last-strand pure braid generator `mirrorAut (n + 1) (pureLastGen k)`
in `TauCeti.BraidGroup (n + 1)`. -/
def graffPureLastGen {n : ℕ} (k : Fin n) : TauCeti.BraidGroup (n + 1) :=
  TauCeti.BraidGroup.mirrorAut (n + 1) (TauCeti.BraidGroup.pureLastGen k)

/-- The Graff-convention last-strand pure braid homomorphism
`FreeGroup (Fin n) →* TauCeti.BraidGroup (n + 1)`. -/
def graffPureLastHom (n : ℕ) : FreeGroup (Fin n) →* TauCeti.BraidGroup (n + 1) :=
  (TauCeti.BraidGroup.mirrorAut (n + 1)).toMonoidHom.comp (TauCeti.BraidGroup.pureLastHom n)

/-- Evaluating `graffPureLastHom n` on `FreeGroup.of k` gives `graffPureLastGen k`. -/
@[simp, grind =]
theorem graffPureLastHom_of {n : ℕ} (k : Fin n) :
    graffPureLastHom n (FreeGroup.of k) = graffPureLastGen k := by
  rw [graffPureLastHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    TauCeti.BraidGroup.pureLastHom_of, graffPureLastGen]

/-- Every element in the image of `graffPureLastHom n` is a pure braid. -/
theorem graffPureLastHom_mem_pureSubgroup {n : ℕ} (u : FreeGroup (Fin n)) :
    graffPureLastHom n u ∈ TauCeti.BraidGroup.pureSubgroup (n + 1) := by
  rw [TauCeti.BraidGroup.mem_pureSubgroup, graffPureLastHom, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, TauCeti.BraidGroup.permHom_mirrorAut]
  exact TauCeti.BraidGroup.mem_pureSubgroup.mp (TauCeti.BraidGroup.pureLastHom_mem_pureSubgroup u)

/-- Under `graffArtinRep (n + 1)`, `graffPureLastHom n u` agrees with
`artinRep (n + 1) (pureLastHom n u)`. -/
@[simp, grind =]
theorem graffArtinRep_graffPureLastHom (n : ℕ) (u : FreeGroup (Fin n)) :
    TauCeti.BraidGroup.graffArtinRep (n + 1) (graffPureLastHom n u) =
      TauCeti.BraidGroup.artinRep (n + 1) (TauCeti.BraidGroup.pureLastHom n u) := by
  rw [TauCeti.BraidGroup.graffArtinRep_apply, graffPureLastHom, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, TauCeti.BraidGroup.mirrorAut_mirrorAut]

/-- Conjugation equivariance of `graffPureLastHom` under `castSuccHom` and `graffArtinRep`. -/
theorem castSuccHom_mul_graffPureLastHom_mul_inv (n : ℕ) (b : TauCeti.BraidGroup n)
    (u : FreeGroup (Fin n)) :
    TauCeti.BraidGroup.castSuccHom n b * graffPureLastHom n u *
        (TauCeti.BraidGroup.castSuccHom n b)⁻¹ =
      graffPureLastHom n (TauCeti.BraidGroup.graffArtinRep n b u) := by
  have h := congrArg (TauCeti.BraidGroup.mirrorAut (n + 1))
    (TauCeti.BraidGroup.castSuccHom_mul_pureLastHom_mul_inv n (TauCeti.BraidGroup.mirrorAut n b) u)
  rw [map_mul, map_mul, map_inv, mirrorAut_castSuccHom, TauCeti.BraidGroup.mirrorAut_mirrorAut] at h
  simpa only [graffPureLastHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    TauCeti.BraidGroup.graffArtinRep_apply] using h

/-- Goldsmith's defining self-crossing-change relator set in `TauCeti.BraidGroup n`. -/
def relSet (n : ℕ) : Set (TauCeti.BraidGroup n) :=
  { b | ∃ (m : ℕ) (hm : m + 1 ≤ n) (k : Fin m) (w : FreeGroup (Fin m)),
    b = castLeHom hm (graffPureLastHom m ⁅w * FreeGroup.of k * w⁻¹, FreeGroup.of k⁆) }

/-- Goldsmith's link-homotopy relation subgroup `Subgroup.normalClosure (relSet n)` of
`TauCeti.BraidGroup n`. -/
def relNormal (n : ℕ) : Subgroup (TauCeti.BraidGroup n) :=
  Subgroup.normalClosure (relSet n)

/-- Definitional formula for `relNormal n`. -/
lemma relNormal_def (n : ℕ) : relNormal n = Subgroup.normalClosure (relSet n) := (rfl)

/-- Normality of `relNormal n` in `TauCeti.BraidGroup n`. -/
instance instNormalRelNormal (n : ℕ) : (relNormal n).Normal := Subgroup.normalClosure_normal

end Presentation
end HomotopyBraidGroup

/-- The $n$-strand homotopy braid group $hB_n$, defined via Goldsmith's presentation as the
quotient of `TauCeti.BraidGroup n` by `HomotopyBraidGroup.relNormal n`. -/
abbrev HomotopyBraidGroup (n : ℕ) : Type :=
  TauCeti.BraidGroup n ⧸ HomotopyBraidGroup.relNormal n

namespace HomotopyBraidGroup

section Basic

/-- The canonical quotient homomorphism `TauCeti.BraidGroup n →* HomotopyBraidGroup n`. -/
def mk (n : ℕ) : TauCeti.BraidGroup n →* HomotopyBraidGroup n :=
  QuotientGroup.mk' (relNormal n)

/-- The canonical quotient homomorphism `mk n` is surjective. -/
theorem mk_surjective (n : ℕ) : Function.Surjective (mk n) :=
  QuotientGroup.mk'_surjective (relNormal n)

/-- A classical braid maps to `1` in `HomotopyBraidGroup n` iff it belongs to `relNormal n`. -/
theorem mk_eq_one_iff {n : ℕ} {b : TauCeti.BraidGroup n} : mk n b = 1 ↔ b ∈ relNormal n :=
  QuotientGroup.eq_one_iff b

/-- Induction principle for `HomotopyBraidGroup n` via `mk n`. -/
@[induction_eliminator]
theorem induction_on {n : ℕ} {P : HomotopyBraidGroup n → Prop} (b : HomotopyBraidGroup n)
    (h : ∀ x : TauCeti.BraidGroup n, P (mk n x)) : P b :=
  Quotient.inductionOn b h

/-- The `i`-th elementary Artin crossing generator of `HomotopyBraidGroup n`. -/
def sigma {n : ℕ} (i : Fin (n - 1)) : HomotopyBraidGroup n :=
  mk n (TauCeti.BraidGroup.sigma i)

/-- Definitional formula for `sigma i`. -/
lemma sigma_def {n : ℕ} (i : Fin (n - 1)) : sigma i = mk n (TauCeti.BraidGroup.sigma i) := (rfl)

/-- On zero strands, `HomotopyBraidGroup 0` is a subsingleton. -/
theorem subsingleton_zero : Subsingleton (HomotopyBraidGroup 0) :=
  ⟨fun a b ↦ by
    induction a with | h x => induction b with | h y =>
    rw [TauCeti.BraidGroup.eq_one_of_le_one (Nat.zero_le 1) x,
      TauCeti.BraidGroup.eq_one_of_le_one (Nat.zero_le 1) y]⟩

/-- On one strand, `HomotopyBraidGroup 1` is a subsingleton. -/
theorem subsingleton_one : Subsingleton (HomotopyBraidGroup 1) :=
  ⟨fun a b ↦ by
    induction a with | h x => induction b with | h y =>
    rw [TauCeti.BraidGroup.eq_one_of_le_one le_rfl x,
      TauCeti.BraidGroup.eq_one_of_le_one le_rfl y]⟩

/-- Two group homomorphisms out of `HomotopyBraidGroup n` agree if they agree on all `sigma i`. -/
@[ext]
theorem hom_ext {n : ℕ} {G : Type*} [Group G] {φ ψ : HomotopyBraidGroup n →* G}
    (h : ∀ i : Fin (n - 1), φ (sigma i) = ψ (sigma i)) : φ = ψ := by
  refine MonoidHom.ext fun b ↦ ?_
  induction b with | h x =>
  exact DFunLike.congr_fun (TauCeti.BraidGroup.hom_ext (f := φ.comp (mk n))
    (g := ψ.comp (mk n)) h) x

end Basic

/-! ### 2. Permutation Homomorphism and Pure Homotopy Braid Group -/

section PureSubgroup

/-- Every Goldsmith link-homotopy relation lies in the classical pure braid group. -/
theorem relNormal_le_pureSubgroup (n : ℕ) :
    relNormal n ≤ TauCeti.BraidGroup.pureSubgroup n := by
  rw [relNormal_def]
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ ⟨m, hm, k, w, rfl⟩
  exact castLeHom_mem_pureSubgroup hm (graffPureLastHom_mem_pureSubgroup _)

/-- The kernel of `mk n : TauCeti.BraidGroup n →* HomotopyBraidGroup n` is contained in the
classical pure braid group `TauCeti.BraidGroup.pureSubgroup n`. -/
theorem ker_mk_le_pureSubgroup (n : ℕ) :
    (mk n).ker ≤ TauCeti.BraidGroup.pureSubgroup n := by
  rw [mk, QuotientGroup.ker_mk']
  exact relNormal_le_pureSubgroup n

/-- The strand-permutation homomorphism `HomotopyBraidGroup n →* Equiv.Perm (Fin n)` descending
`TauCeti.BraidGroup.permHom n`. -/
def permHom (n : ℕ) : HomotopyBraidGroup n →* Equiv.Perm (Fin n) :=
  QuotientGroup.lift (relNormal n) (TauCeti.BraidGroup.permHom n) fun _ hb ↦
    TauCeti.BraidGroup.mem_pureSubgroup.mp (relNormal_le_pureSubgroup n hb)

/-- Evaluating `permHom n` on `mk n b` recovers `TauCeti.BraidGroup.permHom n b`. -/
@[simp, grind =]
theorem permHom_mk (n : ℕ) (b : TauCeti.BraidGroup n) :
    permHom n (mk n b) = TauCeti.BraidGroup.permHom n b := by rfl

/-- Evaluating `permHom n` on `sigma i` yields the adjacent transposition `transposition i`. -/
@[simp, grind =]
theorem permHom_sigma {n : ℕ} (i : Fin (n - 1)) :
    permHom n (sigma i) = TauCeti.BraidGroup.transposition i := by
  rw [sigma_def, permHom_mk, TauCeti.BraidGroup.permHom_sigma]

/-- The pure homotopy braid group $hPB_n$, defined as the kernel of `permHom n`. -/
def pureSubgroup (n : ℕ) : Subgroup (HomotopyBraidGroup n) := (permHom n).ker

/-- Membership in `pureSubgroup n` is triviality of the induced strand permutation. -/
@[simp, grind =]
theorem mem_pureSubgroup_iff {n : ℕ} {b : HomotopyBraidGroup n} :
    b ∈ pureSubgroup n ↔ permHom n b = 1 := by rfl

/-- A classical braid projects into `pureSubgroup n` iff it is classically pure. -/
theorem mk_mem_pureSubgroup_iff {n : ℕ} {b : TauCeti.BraidGroup n} :
    mk n b ∈ pureSubgroup n ↔ b ∈ TauCeti.BraidGroup.pureSubgroup n := by
  rw [mem_pureSubgroup_iff, permHom_mk, TauCeti.BraidGroup.mem_pureSubgroup]

end PureSubgroup

/-! ### 3. Homotopy Artin Representation and standard Lean axioms Descent -/

section ArtinRep

open ReducedMagnusAlg

/-- Classical-to-reduced Artin representation `TauCeti.BraidGroup n →* MulAut (ReducedFreeGroup n)`,
descending `TauCeti.BraidGroup.graffArtinRep n` via `ReducedFreeGroup.descendBasisConjAut`. -/
def braidToRFArtin (n : ℕ) : TauCeti.BraidGroup n →* MulAut (ReducedFreeGroup n) where
  toFun b := ReducedFreeGroup.descendBasisConjAut (TauCeti.BraidGroup.graffArtinRep n b)
    ⟨TauCeti.BraidGroup.permHom n b, TauCeti.BraidGroup.exists_conj_graffArtinRep_of b⟩
  map_one' := MulEquiv.toMonoidHom_injective <| ReducedFreeGroup.hom_ext fun i ↦ by
    rw [MulEquiv.coe_toMonoidHom, MulEquiv.coe_toMonoidHom, MulAut.one_apply,
      ReducedFreeGroup.of_def, ReducedFreeGroup.descendBasisConjAut_mk, map_one, MulAut.one_apply]
  map_mul' a b := MulEquiv.toMonoidHom_injective <| ReducedFreeGroup.hom_ext fun i ↦ by
    rw [MulEquiv.coe_toMonoidHom, MulEquiv.coe_toMonoidHom, MulAut.mul_apply,
      ReducedFreeGroup.of_def, ReducedFreeGroup.descendBasisConjAut_mk,
      ReducedFreeGroup.descendBasisConjAut_mk, ReducedFreeGroup.descendBasisConjAut_mk,
      map_mul, MulAut.mul_apply]

/-- Action of `braidToRFArtin n b` on quotient classes `ReducedFreeGroup.mk n x`. -/
@[simp, grind =]
theorem braidToRFArtin_mk (n : ℕ) (b : TauCeti.BraidGroup n) (x : FreeGroup (Fin n)) :
    braidToRFArtin n b (ReducedFreeGroup.mk n x) =
      ReducedFreeGroup.mk n (TauCeti.BraidGroup.graffArtinRep n b x) := by rfl

/-- On elementary crossings `sigma i`, `braidToRFArtin n` agrees with
`ReducedFreeGroup.graffArtinAut i`. -/
@[simp, grind =]
theorem braidToRFArtin_sigma {n : ℕ} (i : Fin (n - 1)) :
    braidToRFArtin n (TauCeti.BraidGroup.sigma i) = ReducedFreeGroup.graffArtinAut i := by
  refine MulEquiv.toMonoidHom_injective (ReducedFreeGroup.hom_ext fun k ↦ ?_)
  rw [MulEquiv.coe_toMonoidHom, MulEquiv.coe_toMonoidHom, ReducedFreeGroup.of_def,
    braidToRFArtin_mk, ← ReducedFreeGroup.of_def, ReducedFreeGroup.graffArtinAut_of]
  have hs : TauCeti.BraidGroup.strand i = ⟨i.val, by omega⟩ := Fin.ext (by simp)
  have hss : TauCeti.BraidGroup.strandSucc i = ⟨i.val + 1, by omega⟩ := Fin.ext (by simp)
  by_cases h1 : k = TauCeti.BraidGroup.strand i
  · subst h1; rw [TauCeti.BraidGroup.graffArtinRep_sigma_strand, ← ReducedFreeGroup.of_def, hs,
      hss]; simp
  · by_cases h2 : k = TauCeti.BraidGroup.strandSucc i
    · subst h2
      have hne : TauCeti.BraidGroup.strandSucc i ≠ TauCeti.BraidGroup.strand i :=
        (TauCeti.BraidGroup.strand_ne_strandSucc i).symm
      rw [TauCeti.BraidGroup.graffArtinRep_sigma_strandSucc, map_mul, map_mul, map_inv,
        ← ReducedFreeGroup.of_def, ← ReducedFreeGroup.of_def, ← hs, ← hss]; simp [hne]
    · rw [TauCeti.BraidGroup.graffArtinRep_sigma_of_ne i h1 h2, ← ReducedFreeGroup.of_def,
        ← hs, ← hss]; simp [h1, h2]

private lemma eq_of_of_eq_conj_of {n : ℕ} {i j : Fin n} {w : ReducedFreeGroup n}
    (h : ReducedFreeGroup.of i = w * ReducedFreeGroup.of j * w⁻¹) : i = j := by
  have hmul : (ReducedFreeGroup.magnusHom n w).val *
      ((ReducedFreeGroup.magnusHom n w)⁻¹).val = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hlet : HasLetter j (var i) := by
    have hv : var i = (ReducedFreeGroup.magnusHom n w).val * var j *
        ((ReducedFreeGroup.magnusHom n w)⁻¹).val := by
      have h1 : var i = (ReducedFreeGroup.magnusHom n (w * ReducedFreeGroup.of j * w⁻¹)).val - 1 :=
        by rw [← h, ReducedFreeGroup.magnusHom_of, val_genUnit]; abel
      rw [h1, map_mul, map_mul, map_inv, ReducedFreeGroup.magnusHom_of, Units.val_mul,
        Units.val_mul, val_genUnit, mul_add, add_mul, mul_one, hmul]; abel
    rw [hv]; exact hasLetter_mul_left (hasLetter_mul_right (hasLetter_var j))
  exact (List.mem_singleton.mp (hlet ⟨[i], List.nodup_singleton i⟩ (by simp))).symm

private noncomputable def evalWord {m n : ℕ} (f : Fin m → ReducedMagnusAlg n) :
    List (Fin m) → ReducedMagnusAlg n
  | [] => 1 | a :: t => f a * evalWord f t

private lemma evalWord_append {m n : ℕ} (f : Fin m → ReducedMagnusAlg n) (l₁ l₂ : List (Fin m)) :
    evalWord f (l₁ ++ l₂) = evalWord f l₁ * evalWord f l₂ := by
  induction l₁ with | nil => simp [evalWord] | cons a t ih => simp [evalWord, ih, mul_assoc]

private lemma evalWord_var {n : ℕ} (w : NodupeWord n) : evalWord var w.val = basis w := by
  rcases w with ⟨l, hl⟩; induction l with
  | nil => simp [evalWord]
  | cons a t ih =>
    rw [evalWord, ih (List.nodup_cons.mp hl).2,
      ← basis_cons a ⟨t, (List.nodup_cons.mp hl).2⟩ (List.nodup_cons.mp hl).1]

private lemma hasLetter_evalWord {m n : ℕ} {ι : Fin m → Fin n} {f : Fin m → ReducedMagnusAlg n}
    (hf : ∀ k, HasLetter (ι k) (f k)) {l : List (Fin m)} {k : Fin m} (hk : k ∈ l) :
    HasLetter (ι k) (evalWord f l) := by
  induction l with | nil => simp at hk | cons a t ih =>
    rcases List.mem_cons.mp hk with rfl | hkt
    exacts [hasLetter_mul_left (hf k), hasLetter_mul_right (ih hkt)]

private lemma hasLetter_zsmul {n : ℕ} {i : Fin n} {a : ReducedMagnusAlg n} (k : ℤ)
    (ha : HasLetter i a) : HasLetter i (k • a) := fun w hw ↦
  ha w (right_ne_zero_of_mul (by rwa [coeff_zsmul] at hw))

private lemma hasLetter_sum {n : ℕ} {ι : Type*} {i : Fin n} (s : Finset ι)
    (f : ι → ReducedMagnusAlg n) (hf : ∀ x ∈ s, HasLetter i (f x)) :
    HasLetter i (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasLetter_zero]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact hasLetter_add (hf x (Finset.mem_insert_self x s))
      (ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy))

private noncomputable def liftAlg {m n : ℕ} (ι : Fin m → Fin n) (f : Fin m → ReducedMagnusAlg n)
    (hf : ∀ k, HasLetter (ι k) (f k)) : ReducedMagnusAlg m →+* ReducedMagnusAlg n :=
  let F : ReducedMagnusAlg m →+ ReducedMagnusAlg n :=
    { toFun := fun a ↦ ∑ w : NodupeWord m, a.coeff w • evalWord f w.val
      map_zero' := by simp
      map_add' := fun a b ↦ by simp [coeff_add, add_smul, Finset.sum_add_distrib] }
  have hF : ∀ w : NodupeWord m, F (basis w) = evalWord f w.val := fun w ↦ by
    change (∑ u : NodupeWord m, (basis w).coeff u • evalWord f u.val) = _
    rw [Finset.sum_eq_single w (fun u _ hu ↦ by simp [hu]) (by simp)]; simp
  { toFun := F, map_zero' := F.map_zero', map_add' := F.map_add'
    map_one' := by rw [← basis_nil m, hF]; simp [evalWord]
    map_mul' := fun a b ↦ by
      have hmul : ∀ u v : NodupeWord m, F (basis u * basis v) =
          evalWord f u.val * evalWord f v.val :=
        fun u v ↦ by
          by_cases h : u.val.Disjoint v.val
          · rw [basis_mul_basis_of_disjoint h, hF, evalWord_append]
          · rw [basis_mul_basis_of_not_disjoint h, map_zero]
            rw [List.disjoint_left] at h; push Not at h; obtain ⟨k, hk₁, hk₂⟩ := h
            exact (mul_eq_zero_of_hasLetter (hasLetter_evalWord hf hk₁)
              (hasLetter_evalWord hf hk₂)).symm
      conv_lhs => rw [eq_sum_coeff_smul_basis a, eq_sum_coeff_smul_basis b]
      rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, smul_mul_smul_comm, map_sum, map_zsmul, hmul]
      conv_rhs => rw [eq_sum_coeff_smul_basis a, eq_sum_coeff_smul_basis b]
      simp_rw [map_sum, map_zsmul, hF, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm] }

private lemma liftAlg_basis {m n : ℕ} {ι : Fin m → Fin n} {f : Fin m → ReducedMagnusAlg n}
    (hf : ∀ k, HasLetter (ι k) (f k)) (w : NodupeWord m) :
    liftAlg ι f hf (basis w) = evalWord f w.val := by
  change (∑ u : NodupeWord m, (basis w).coeff u • evalWord f u.val) = evalWord f w.val
  rw [Finset.sum_eq_single w (fun u _ hu ↦ by simp [hu]) (by simp)]; simp

private lemma liftAlg_var {m n : ℕ} {ι : Fin m → Fin n} {f : Fin m → ReducedMagnusAlg n}
    (hf : ∀ k, HasLetter (ι k) (f k)) (k : Fin m) : liftAlg ι f hf (var k) = f k := by
  have hv : basis (⟨[k], List.nodup_singleton k⟩ : NodupeWord m) = var k := by
    simpa using basis_cons k ⟨[], List.nodup_nil⟩ (by simp)
  simpa [hv, evalWord] using liftAlg_basis hf ⟨[k], List.nodup_singleton k⟩

private lemma ringHom_ext {n : ℕ} {f g : ReducedMagnusAlg n →+* ReducedMagnusAlg n}
    (h : ∀ k : Fin n, f (var k) = g (var k)) : f = g := by
  have hbasis : ∀ w : NodupeWord n, f (basis w) = g (basis w) := by
    rintro ⟨l, hl⟩; induction l with | nil => simp | cons a t ih =>
      rw [basis_cons a ⟨t, (List.nodup_cons.mp hl).2⟩ (List.nodup_cons.mp hl).1,
        map_mul, map_mul, h a, ih (List.nodup_cons.mp hl).2]
  refine RingHom.ext fun a ↦ ?_
  rw [eq_sum_coeff_smul_basis a, map_sum, map_sum]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [map_zsmul, map_zsmul, hbasis w]

private lemma hasLetter_braidToRFArtin_var {n : ℕ} (b : TauCeti.BraidGroup n) (k : Fin n) :
    HasLetter (TauCeti.BraidGroup.permHom n b k)
      ((ReducedFreeGroup.magnusHom n (braidToRFArtin n b (ReducedFreeGroup.of k))).val - 1) := by
  obtain ⟨w, hw⟩ := TauCeti.BraidGroup.exists_conj_graffArtinRep_of b k
  have hrf : braidToRFArtin n b (ReducedFreeGroup.of k) =
      ReducedFreeGroup.mk n w * ReducedFreeGroup.of (TauCeti.BraidGroup.permHom n b k) *
        (ReducedFreeGroup.mk n w)⁻¹ := by
    rw [ReducedFreeGroup.of_def, braidToRFArtin_mk, hw, map_mul, map_mul, map_inv,
      ← ReducedFreeGroup.of_def]
  have hmul : (ReducedFreeGroup.magnusHom n (ReducedFreeGroup.mk n w)).val *
      ((ReducedFreeGroup.magnusHom n (ReducedFreeGroup.mk n w))⁻¹).val = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [show (ReducedFreeGroup.magnusHom n (braidToRFArtin n b (ReducedFreeGroup.of k))).val - 1 =
      (ReducedFreeGroup.magnusHom n (ReducedFreeGroup.mk n w)).val *
        var (TauCeti.BraidGroup.permHom n b k) *
        ((ReducedFreeGroup.magnusHom n (ReducedFreeGroup.mk n w))⁻¹).val by
    rw [hrf, map_mul, map_mul, map_inv, ReducedFreeGroup.magnusHom_of, Units.val_mul,
      Units.val_mul, val_genUnit, mul_add, add_mul, mul_one, hmul]; abel]
  exact hasLetter_mul_left (hasLetter_mul_right (hasLetter_var _))

private noncomputable def magnusEnd (n : ℕ) (b : TauCeti.BraidGroup n) :
    ReducedMagnusAlg n →+* ReducedMagnusAlg n :=
  liftAlg (TauCeti.BraidGroup.permHom n b)
    (fun k ↦ (ReducedFreeGroup.magnusHom n (braidToRFArtin n b (ReducedFreeGroup.of k))).val - 1)
    (hasLetter_braidToRFArtin_var b)

private lemma magnusEnd_var {n : ℕ} (b : TauCeti.BraidGroup n) (k : Fin n) :
    magnusEnd n b (var k) =
      (ReducedFreeGroup.magnusHom n (braidToRFArtin n b (ReducedFreeGroup.of k))).val - 1 :=
  liftAlg_var (hasLetter_braidToRFArtin_var b) k

private lemma magnusEnd_magnusHom (n : ℕ) (b : TauCeti.BraidGroup n) (g : ReducedFreeGroup n) :
    magnusEnd n b (ReducedFreeGroup.magnusHom n g).val =
      (ReducedFreeGroup.magnusHom n (braidToRFArtin n b g)).val := by
  have h : (Units.map (magnusEnd n b).toMonoidHom).comp (ReducedFreeGroup.magnusHom n) =
      (ReducedFreeGroup.magnusHom n).comp (braidToRFArtin n b).toMonoidHom :=
    ReducedFreeGroup.hom_ext fun k ↦ Units.ext <| by
      simp only [MonoidHom.comp_apply, Units.coe_map, RingHom.toMonoidHom_eq_coe,
        MonoidHom.coe_ofClass, ReducedFreeGroup.magnusHom_of, val_genUnit, map_add, map_one,
        magnusEnd_var, MulEquiv.coe_toMonoidHom]; abel
  exact congrArg Units.val (DFunLike.congr_fun h g)

private lemma magnusEnd_one (n : ℕ) : magnusEnd n 1 = RingHom.id (ReducedMagnusAlg n) :=
  ringHom_ext fun k ↦ by
    rw [magnusEnd_var, map_one, MulAut.one_apply, ReducedFreeGroup.magnusHom_of, val_genUnit,
      RingHom.id_apply]; abel

private lemma magnusEnd_mul (n : ℕ) (a b : TauCeti.BraidGroup n) :
    magnusEnd n (a * b) = (magnusEnd n a).comp (magnusEnd n b) :=
  ringHom_ext fun k ↦ by
    rw [magnusEnd_var, map_mul, MulAut.mul_apply, ← magnusEnd_magnusHom, RingHom.comp_apply,
      magnusEnd_var, map_sub, map_one]

private lemma hasLetter_magnusEnd {n : ℕ} (b : TauCeti.BraidGroup n) {r : Fin n}
    {a : ReducedMagnusAlg n} (ha : HasLetter r a) :
    HasLetter (TauCeti.BraidGroup.permHom n b r) (magnusEnd n b a) := by
  rw [eq_sum_coeff_smul_basis a, map_sum]
  refine hasLetter_sum Finset.univ _ fun w _ ↦ ?_; rw [map_zsmul]
  by_cases hw : a.coeff w = 0
  · rw [hw, zero_smul]; exact hasLetter_zero _
  · rw [magnusEnd, liftAlg_basis]
    exact hasLetter_zsmul _ (hasLetter_evalWord (hasLetter_braidToRFArtin_var b) (ha w hw))

private lemma hasLetter_magnusEnd_of_pure {n : ℕ} {b : TauCeti.BraidGroup n}
    (hb : b ∈ TauCeti.BraidGroup.pureSubgroup n) {r : Fin n} {a : ReducedMagnusAlg n}
    (ha : HasLetter r a) : HasLetter r (magnusEnd n b a) := by
  simpa [TauCeti.BraidGroup.mem_pureSubgroup.mp hb] using hasLetter_magnusEnd b ha

private lemma braidToRFArtin_topSq_of (m : ℕ) (j : Fin (m + 2)) :
    braidToRFArtin (m + 2) (TauCeti.BraidGroup.sigma ⟨m, Nat.lt_succ_self m⟩ ^ 2)
        (ReducedFreeGroup.of j) =
      if j = (Fin.last m).castSucc then
        (ReducedFreeGroup.of (Fin.last (m + 1)))⁻¹ * ReducedFreeGroup.of (Fin.last m).castSucc *
          ReducedFreeGroup.of (Fin.last (m + 1))
      else if j = Fin.last (m + 1) then
        (ReducedFreeGroup.of (Fin.last m).castSucc)⁻¹ * ReducedFreeGroup.of (Fin.last (m + 1)) *
          ReducedFreeGroup.of (Fin.last m).castSucc
      else ReducedFreeGroup.of j := by
  set p : Fin (m + 2) := (Fin.last m).castSucc; set q : Fin (m + 2) := Fin.last (m + 1)
  have hp : (⟨m, by omega⟩ : Fin (m + 2)) = p := Fin.ext (by simp [p])
  have hq : (⟨m + 1, by omega⟩ : Fin (m + 2)) = q := Fin.ext (by simp [q])
  have hpq : p ≠ q := Fin.castSucc_ne_last _
  rw [sq, map_mul, MulAut.mul_apply, braidToRFArtin_sigma, ReducedFreeGroup.graffArtinAut_of,
    hp, hq]
  by_cases h1 : j = p
  · subst h1; simp [ReducedFreeGroup.graffArtinAut_of, hp, hq, hpq.symm]
  · by_cases h2 : j = q
    · subst h2
      simp only [h1, ↓reduceIte, map_mul, map_inv, ReducedFreeGroup.graffArtinAut_of, hp, hq]
      have hc : Commute ((ReducedFreeGroup.of p)⁻¹ * ReducedFreeGroup.of q * ReducedFreeGroup.of p)
          (ReducedFreeGroup.of q) := by
        simpa using ReducedFreeGroup.commute_conj_of q (ReducedFreeGroup.of p)⁻¹
      calc
        ((ReducedFreeGroup.of q)⁻¹ * ReducedFreeGroup.of p * ReducedFreeGroup.of q)⁻¹ *
            ReducedFreeGroup.of q *
            ((ReducedFreeGroup.of q)⁻¹ * ReducedFreeGroup.of p * ReducedFreeGroup.of q)
          = (ReducedFreeGroup.of q)⁻¹ *
              ((ReducedFreeGroup.of p)⁻¹ * ReducedFreeGroup.of q * ReducedFreeGroup.of p) *
              ReducedFreeGroup.of q := by group
        _ = (ReducedFreeGroup.of q)⁻¹ * ReducedFreeGroup.of q *
              ((ReducedFreeGroup.of p)⁻¹ * ReducedFreeGroup.of q * ReducedFreeGroup.of p) := by
            rw [mul_assoc, hc.eq, ← mul_assoc]
        _ = (ReducedFreeGroup.of p)⁻¹ * ReducedFreeGroup.of q * ReducedFreeGroup.of p := by group
    · simp [h1, h2, ReducedFreeGroup.graffArtinAut_of, hp, hq]

private lemma magnusEnd_topSq_var (m : ℕ) (j : Fin (m + 2)) :
    magnusEnd (m + 2) (TauCeti.BraidGroup.sigma ⟨m, Nat.lt_succ_self m⟩ ^ 2) (var j) =
      if j = (Fin.last m).castSucc then
        var (Fin.last m).castSucc + var (Fin.last m).castSucc * var (Fin.last (m + 1)) -
          var (Fin.last (m + 1)) * var (Fin.last m).castSucc
      else if j = Fin.last (m + 1) then
        var (Fin.last (m + 1)) + var (Fin.last (m + 1)) * var (Fin.last m).castSucc -
          var (Fin.last m).castSucc * var (Fin.last (m + 1))
      else var j := by
  set p : Fin (m + 2) := (Fin.last m).castSucc; set q : Fin (m + 2) := Fin.last (m + 1)
  rw [magnusEnd_var, braidToRFArtin_topSq_of]
  by_cases h1 : j = p
  · subst h1
    have hqpq : var q * var p * var q = 0 :=
      mul_eq_zero_of_hasLetter (hasLetter_mul_left (hasLetter_var q)) (hasLetter_var q)
    simp only [p, q, ↓reduceIte, map_mul, map_inv, ReducedFreeGroup.magnusHom_of, Units.val_mul,
      val_genUnit, inv_genUnit] at hqpq ⊢
    simp only [add_mul, mul_add, sub_mul, one_mul, mul_one, var_mul_var_self, hqpq]; abel
  · by_cases h2 : j = q
    · subst h2
      have hpqp : var p * var q * var p = 0 :=
        mul_eq_zero_of_hasLetter (hasLetter_mul_left (hasLetter_var p)) (hasLetter_var p)
      simp only [p, q, h1, ↓reduceIte, map_mul, map_inv, ReducedFreeGroup.magnusHom_of,
        Units.val_mul, val_genUnit, inv_genUnit] at hpqp ⊢
      simp only [add_mul, mul_add, sub_mul, one_mul, mul_one, var_mul_var_self, hpqp]; abel
    · simp only [p, q] at h1 h2 ⊢
      simp only [h1, h2, ↓reduceIte, ReducedFreeGroup.magnusHom_of, val_genUnit]; abel

private lemma hasLetter_topSq_sub_self (m : ℕ) (a : ReducedMagnusAlg (m + 2)) :
    HasLetter (Fin.last m).castSucc
        (magnusEnd (m + 2) (TauCeti.BraidGroup.sigma ⟨m, Nat.lt_succ_self m⟩ ^ 2) a - a) ∧
      HasLetter (Fin.last (m + 1))
        (magnusEnd (m + 2) (TauCeti.BraidGroup.sigma ⟨m, Nat.lt_succ_self m⟩ ^ 2) a - a) := by
  set p : Fin (m + 2) := (Fin.last m).castSucc; set q : Fin (m + 2) := Fin.last (m + 1)
  set E := magnusEnd (m + 2) (TauCeti.BraidGroup.sigma ⟨m, Nat.lt_succ_self m⟩ ^ 2)
  have hvar : ∀ j : Fin (m + 2), HasLetter p (E (var j) - var j) ∧
      HasLetter q (E (var j) - var j) := fun j ↦ by
    rw [show E (var j) = _ from magnusEnd_topSq_var m j]
    split_ifs with h1 h2
    · subst h1
      rw [show var p + var p * var q - var q * var p - var p =
          var p * var q - var q * var p by abel]
      exact ⟨hasLetter_sub (hasLetter_mul_left (hasLetter_var p))
          (hasLetter_mul_right (hasLetter_var p)),
        hasLetter_sub (hasLetter_mul_right (hasLetter_var q))
          (hasLetter_mul_left (hasLetter_var q))⟩
    · subst h2
      rw [show var q + var q * var p - var p * var q - var q =
          var q * var p - var p * var q by abel]
      exact ⟨hasLetter_sub (hasLetter_mul_right (hasLetter_var p))
          (hasLetter_mul_left (hasLetter_var p)),
        hasLetter_sub (hasLetter_mul_left (hasLetter_var q))
          (hasLetter_mul_right (hasLetter_var q))⟩
    · rw [sub_self]; exact ⟨hasLetter_zero p, hasLetter_zero q⟩
  have hbasis : ∀ w : NodupeWord (m + 2),
      HasLetter p (E (basis w) - basis w) ∧ HasLetter q (E (basis w) - basis w) := by
    rintro ⟨l, hl⟩; induction l with
    | nil => simp only [basis_nil, map_one, sub_self]; exact ⟨hasLetter_zero p, hasLetter_zero q⟩
    | cons c t ih =>
      have hdecomp : ∀ x y : ReducedMagnusAlg (m + 2),
          E (x * y) - x * y = (E x - x) * E y + x * (E y - y) := fun x y ↦ by
        rw [map_mul, sub_mul, mul_sub]; abel
      rw [basis_cons c ⟨t, (List.nodup_cons.mp hl).2⟩ (List.nodup_cons.mp hl).1, hdecomp]
      have hx := hvar c; have hy := ih (List.nodup_cons.mp hl).2
      exact ⟨hasLetter_add (hasLetter_mul_left hx.1) (hasLetter_mul_right hy.1),
        hasLetter_add (hasLetter_mul_left hx.2) (hasLetter_mul_right hy.2)⟩
  rw [eq_sum_coeff_smul_basis a, map_sum, ← Finset.sum_sub_distrib]
  exact ⟨hasLetter_sum Finset.univ _ fun w _ ↦ by
      rw [map_zsmul, ← smul_sub]; exact hasLetter_zsmul _ (hbasis w).1,
    hasLetter_sum Finset.univ _ fun w _ ↦ by
      rw [map_zsmul, ← smul_sub]; exact hasLetter_zsmul _ (hbasis w).2⟩

private lemma magnusEnd_topSq_eq_self_of_hasLetter (m : ℕ) {a : ReducedMagnusAlg (m + 2)}
    (hp : HasLetter (Fin.last m).castSucc a) (hq : HasLetter (Fin.last (m + 1)) a) :
    magnusEnd (m + 2) (TauCeti.BraidGroup.sigma ⟨m, Nat.lt_succ_self m⟩ ^ 2) a = a := by
  set p : Fin (m + 2) := (Fin.last m).castSucc; set q : Fin (m + 2) := Fin.last (m + 1)
  set E := magnusEnd (m + 2) (TauCeti.BraidGroup.sigma ⟨m, Nat.lt_succ_self m⟩ ^ 2)
  have hfix_list : ∀ l : List (Fin (m + 2)), p ∉ l → q ∉ l →
      E (evalWord var l) = evalWord var l := fun l hpl hql ↦ by
    induction l with | nil => simp [evalWord] | cons c t ih =>
      have hcp : c ≠ p := fun h ↦ hpl (h ▸ List.mem_cons_self)
      have hcq : c ≠ q := fun h ↦ hql (h ▸ List.mem_cons_self)
      have hEc : E (var c) = var c := by
        have h := magnusEnd_topSq_var m c; simp only [p, q] at hcp hcq; simpa [hcp, hcq] using h
      rw [evalWord, map_mul, hEc, ih (fun h ↦ hpl (List.mem_cons_of_mem c h))
        (fun h ↦ hql (List.mem_cons_of_mem c h))]
  have hmid : ∀ (u v : Fin (m + 2)) (c : ReducedMagnusAlg (m + 2)),
      (u = p ∧ v = q ∨ u = q ∧ v = p) → E c = c →
      E (var u * c * var v) = var u * c * var v := fun u v c huv hc ↦ by
    set δu := E (var u) - var u; set δv := E (var v) - var v
    have hdu := hasLetter_topSq_sub_self m (var u); have hdv := hasLetter_topSq_sub_self m (var v)
    have hdu_v : HasLetter v δu := huv.elim (fun h ↦ h.2 ▸ hdu.2) (fun h ↦ h.2 ▸ hdu.1)
    have hdu_u : HasLetter u δu := huv.elim (fun h ↦ h.1 ▸ hdu.1) (fun h ↦ h.1 ▸ hdu.2)
    have hdv_u : HasLetter u δv := huv.elim (fun h ↦ h.1 ▸ hdv.1) (fun h ↦ h.1 ▸ hdv.2)
    rw [map_mul, map_mul, hc, show E (var u) = var u + δu by simp [δu],
      show E (var v) = var v + δv by simp [δv]]
    simp only [add_mul, mul_add,
      mul_eq_zero_of_hasLetter (hasLetter_mul_left hdu_v) (hasLetter_var v),
      mul_eq_zero_of_hasLetter (hasLetter_mul_left (hasLetter_var u)) hdv_u,
      mul_eq_zero_of_hasLetter (hasLetter_mul_left hdu_u) hdv_u, add_zero]
  have hbasis : ∀ w : NodupeWord (m + 2), p ∈ w.val → q ∈ w.val → E (basis w) = basis w := by
    intro w hpw hqw
    have hpair : ∀ (u v : Fin (m + 2)) (l₁ l₂ l₃ : List (Fin (m + 2))),
        (u = p ∧ v = q ∨ u = q ∧ v = p) → w.val = l₁ ++ u :: (l₂ ++ v :: l₃) →
        E (basis w) = basis w := fun u v l₁ l₂ l₃ huv hw ↦ by
      have hnd : (l₁ ++ u :: (l₂ ++ v :: l₃)).Nodup := hw ▸ w.property
      have hdisj₁ := List.disjoint_iff_ne.mpr (List.nodup_append.mp hnd).2.2
      have hnd₂ := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).2
      have hu₂ := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
      have hdisj₂ := List.disjoint_iff_ne.mpr (List.nodup_append.mp hnd₂).2.2
      have hv₃ := (List.nodup_cons.mp (List.nodup_append.mp hnd₂).2.1).1
      have hnot : ∀ l : List (Fin (m + 2)), u ∉ l → v ∉ l → p ∉ l ∧ q ∉ l := fun l hu hv ↦
        huv.elim (fun h ↦ ⟨h.1 ▸ hu, h.2 ▸ hv⟩) (fun h ↦ ⟨h.2 ▸ hv, h.1 ▸ hu⟩)
      have hl₁ := hnot l₁ (fun h ↦ hdisj₁ h List.mem_cons_self)
        (fun h ↦ hdisj₁ h (List.mem_cons_of_mem u (List.mem_append_right l₂ List.mem_cons_self)))
      have hl₂ := hnot l₂ (fun h ↦ hu₂ (List.mem_append_left _ h))
        (fun h ↦ hdisj₂ h List.mem_cons_self)
      have hl₃ := hnot l₃ (fun h ↦ hu₂ (List.mem_append_right _ (List.mem_cons_of_mem v h))) hv₃
      rw [← evalWord_var, hw, evalWord_append, evalWord, evalWord_append, evalWord,
        show evalWord var l₁ * (var u * (evalWord var l₂ * (var v * evalWord var l₃))) =
          evalWord var l₁ * (var u * evalWord var l₂ * var v) * evalWord var l₃ by
          simp only [mul_assoc],
        map_mul, map_mul, hfix_list l₁ hl₁.1 hl₁.2, hfix_list l₃ hl₃.1 hl₃.2,
        hmid u v (evalWord var l₂) huv (hfix_list l₂ hl₂.1 hl₂.2)]
    obtain ⟨a, b, hab⟩ := List.append_of_mem hpw
    have hqab : q ∈ a ∨ q ∈ b := by
      rw [hab, List.mem_append, List.mem_cons] at hqw
      rcases hqw with h | h | h
      exacts [Or.inl h, absurd h.symm (Fin.castSucc_ne_last _), Or.inr h]
    rcases hqab with hqa | hqb
    · obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hqa
      exact hpair q p l₁ l₂ b (Or.inr ⟨rfl, rfl⟩) (by rw [hab, hl]; simp)
    · obtain ⟨l₂, l₃, hl⟩ := List.append_of_mem hqb
      exact hpair p q a l₂ l₃ (Or.inl ⟨rfl, rfl⟩) (by rw [hab, hl])
  conv_lhs => rw [eq_sum_coeff_smul_basis a]
  conv_rhs => rw [eq_sum_coeff_smul_basis a]
  rw [map_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_; rw [map_zsmul]
  by_cases hw : a.coeff w = 0; · simp [hw]
  · rw [hbasis w (hp w hw) (hq w hw)]

private lemma exists_conj_graffPureLastGen_succ {m : ℕ} (k : Fin (m + 1)) :
    ∃ gk' : TauCeti.BraidGroup (m + 1),
      TauCeti.BraidGroup.graffArtinRep (m + 1) gk' (FreeGroup.of (Fin.last m)) = FreeGroup.of k ∧
        graffPureLastGen k =
          TauCeti.BraidGroup.castSuccHom (m + 1) gk' *
            (TauCeti.BraidGroup.sigma ⟨m, Nat.lt_succ_self m⟩ ^ 2) *
            (TauCeti.BraidGroup.castSuccHom (m + 1) gk')⁻¹ := by
  obtain ⟨gk, hgk_y, hck⟩ := TauCeti.BraidGroup.exists_conj_pureLastGen_succ k
  refine ⟨TauCeti.BraidGroup.mirrorAut (m + 1) gk, ?_, ?_⟩
  · simpa [TauCeti.BraidGroup.graffArtinRep_apply] using hgk_y
  · have hmir := congrArg (TauCeti.BraidGroup.mirrorAut (m + 2)) hck
    rw [map_mul, map_mul, map_inv, map_pow, map_inv, TauCeti.BraidGroup.mirrorAut_sigma, inv_inv,
      mirrorAut_castSuccHom] at hmir
    exact hmir

private lemma magnusEnd_graffPureLastGen_comm_conj {m : ℕ} (k : Fin (m + 1))
    (w : FreeGroup (Fin (m + 1))) :
    magnusEnd (m + 2)
        (graffPureLastHom (m + 1) ⁅w * FreeGroup.of k * w⁻¹, FreeGroup.of k⁆) =
      RingHom.id (ReducedMagnusAlg (m + 2)) := by
  set topSq : TauCeti.BraidGroup (m + 2) := TauCeti.BraidGroup.sigma ⟨m, Nat.lt_succ_self m⟩ ^ 2
  set p : Fin (m + 2) := (Fin.last m).castSucc; set q : Fin (m + 2) := Fin.last (m + 1)
  obtain ⟨gk', hgk'_y, hgen⟩ := exists_conj_graffPureLastGen_succ k
  set g : TauCeti.BraidGroup (m + 2) := TauCeti.BraidGroup.castSuccHom (m + 1) gk'
  have hgk'_perm : TauCeti.BraidGroup.permHom (m + 1) gk' (Fin.last m) = k := by
    obtain ⟨v, hv⟩ := TauCeti.BraidGroup.exists_conj_graffArtinRep_of gk' (Fin.last m)
    rw [hgk'_y] at hv
    have hv' := congrArg (ReducedFreeGroup.mk (m + 1)) hv
    exact (eq_of_of_eq_conj_of (by simpa [ReducedFreeGroup.of_def] using hv')).symm
  have hgp : TauCeti.BraidGroup.permHom (m + 2) g p = k.castSucc := by
    rw [TauCeti.BraidGroup.permHom_castSuccHom_castSucc, hgk'_perm]
  have hgq : TauCeti.BraidGroup.permHom (m + 2) g q = q :=
    TauCeti.BraidGroup.permHom_castSuccHom_last gk'
  have hginv_k : TauCeti.BraidGroup.permHom (m + 2) g⁻¹ k.castSucc = p := by
    rw [map_inv, ← hgp, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
  have hginv_q : TauCeti.BraidGroup.permHom (m + 2) g⁻¹ q = q := by
    rw [map_inv]
    nth_rw 1 [← hgq]
    rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
  set Ek := magnusEnd (m + 2) (graffPureLastGen k)
  set G := magnusEnd (m + 2) g; set Ginv := magnusEnd (m + 2) g⁻¹
  have hGGinv : ∀ a, G (Ginv a) = a := fun a ↦ by
    change (G.comp Ginv) a = a
    rw [← magnusEnd_mul, mul_inv_cancel, magnusEnd_one, RingHom.id_apply]
  have hEk_eq : ∀ a, Ek a = G (magnusEnd (m + 2) topSq (Ginv a)) := fun a ↦ by
    change magnusEnd (m + 2) (graffPureLastGen k) a = _
    rw [hgen, magnusEnd_mul, magnusEnd_mul]; rfl
  have hDk_let : ∀ a, HasLetter k.castSucc (Ek a - a) ∧ HasLetter q (Ek a - a) := fun a ↦ by
    rw [show Ek a - a = G (magnusEnd (m + 2) topSq (Ginv a) - Ginv a) by
      rw [map_sub, hGGinv, hEk_eq]]
    have htop := hasLetter_topSq_sub_self m (Ginv a)
    exact ⟨hgp ▸ hasLetter_magnusEnd g htop.1, hgq ▸ hasLetter_magnusEnd g htop.2⟩
  have hDk_zero : ∀ a, HasLetter k.castSucc a → HasLetter q a → Ek a - a = 0 := fun a hk hq' ↦ by
    have h1 : HasLetter p (Ginv a) := hginv_k ▸ hasLetter_magnusEnd g⁻¹ hk
    have h2 : HasLetter q (Ginv a) := hginv_q ▸ hasLetter_magnusEnd g⁻¹ hq'
    rw [hEk_eq, magnusEnd_topSq_eq_self_of_hasLetter m h1 h2, hGGinv, sub_self]
  set u : TauCeti.BraidGroup (m + 2) := graffPureLastHom (m + 1) w
  have hu_pure := graffPureLastHom_mem_pureSubgroup w
  have huinv_pure := Subgroup.inv_mem _ hu_pure
  set W := magnusEnd (m + 2) u; set Winv := magnusEnd (m + 2) u⁻¹
  have hWWinv : ∀ a, W (Winv a) = a := fun a ↦ by
    change (W.comp Winv) a = a
    rw [← magnusEnd_mul, mul_inv_cancel, magnusEnd_one, RingHom.id_apply]
  set Ek' := magnusEnd (m + 2) (u * graffPureLastGen k * u⁻¹)
  have hEk'_sub : ∀ a, Ek' a - a = W (Ek (Winv a) - Winv a) := fun a ↦ by
    rw [map_sub, hWWinv]; change magnusEnd (m + 2) (u * graffPureLastGen k * u⁻¹) a - a = _
    rw [magnusEnd_mul, magnusEnd_mul]; rfl
  have hcomm : Ek'.comp Ek = Ek.comp Ek' := RingHom.ext fun a ↦ by
    change Ek' (Ek a) = Ek (Ek' a)
    have h1 : Ek' (Ek a - a) - (Ek a - a) = 0 := by
      rw [hEk'_sub, hDk_zero (Winv (Ek a - a))
        (hasLetter_magnusEnd_of_pure huinv_pure (hDk_let a).1)
        (hasLetter_magnusEnd_of_pure huinv_pure (hDk_let a).2), map_zero]
    have h2 : Ek (Ek' a - a) - (Ek' a - a) = 0 :=
      hDk_zero _ (hEk'_sub a ▸ hasLetter_magnusEnd_of_pure hu_pure (hDk_let (Winv a)).1)
        (hEk'_sub a ▸ hasLetter_magnusEnd_of_pure hu_pure (hDk_let (Winv a)).2)
    rw [map_sub] at h1 h2
    have h1' : Ek' (Ek a) = Ek' a + Ek a - a := by
      rw [← sub_eq_zero]; convert h1 using 1; abel
    have h2' : Ek (Ek' a) = Ek' a + Ek a - a := by
      rw [← sub_eq_zero]; convert h2 using 1; abel
    rw [h1', h2']
  have hrel : graffPureLastHom (m + 1) ⁅w * FreeGroup.of k * w⁻¹, FreeGroup.of k⁆ =
      (u * graffPureLastGen k * u⁻¹) * graffPureLastGen k *
        ((u * graffPureLastGen k * u⁻¹)⁻¹ * (graffPureLastGen k)⁻¹) := by
    rw [map_commutatorElement, map_mul, map_mul, map_inv, graffPureLastHom_of,
      commutatorElement_def, mul_assoc]
  rw [hrel, magnusEnd_mul, magnusEnd_mul, hcomm, ← magnusEnd_mul, ← magnusEnd_mul,
    show graffPureLastGen k * (u * graffPureLastGen k * u⁻¹) *
      ((u * graffPureLastGen k * u⁻¹)⁻¹ * (graffPureLastGen k)⁻¹) = 1 by group, magnusEnd_one]

private lemma braidToRFArtin_castSuccHom_castSucc (n : ℕ) (b : TauCeti.BraidGroup n)
    (u : ReducedFreeGroup n) :
    braidToRFArtin (n + 1) (TauCeti.BraidGroup.castSuccHom n b) (ReducedFreeGroup.castSucc n u) =
      ReducedFreeGroup.castSucc n (braidToRFArtin n b u) := by
  induction u using ReducedFreeGroup.induction_on with | h w =>
  rw [ReducedFreeGroup.castSucc_def, ReducedFreeGroup.map_mk, braidToRFArtin_mk, braidToRFArtin_mk,
    ReducedFreeGroup.map_mk, TauCeti.BraidGroup.graffArtinRep_apply,
    TauCeti.BraidGroup.graffArtinRep_apply, mirrorAut_castSuccHom,
    TauCeti.BraidGroup.artinRep_castSuccHom_map_castSucc]

private lemma braidToRFArtin_castSuccHom_of_last (n : ℕ) (b : TauCeti.BraidGroup n) :
    braidToRFArtin (n + 1) (TauCeti.BraidGroup.castSuccHom n b)
        (ReducedFreeGroup.of (Fin.last n)) =
      ReducedFreeGroup.of (Fin.last n) := by
  rw [ReducedFreeGroup.of_def, braidToRFArtin_mk, TauCeti.BraidGroup.graffArtinRep_apply,
    mirrorAut_castSuccHom, TauCeti.BraidGroup.artinRep_castSuccHom_of_last]

private lemma braidToRFArtin_castLeHom_eq_one {m n : ℕ} (h : m ≤ n) {b : TauCeti.BraidGroup m}
    (hb : braidToRFArtin m b = 1) : braidToRFArtin n (castLeHom h b) = 1 := by
  induction h with
  | refl => simpa using hb
  | step hle ih =>
    rw [← castLeHom_comp hle (Nat.le_succ _), MonoidHom.comp_apply, castLeHom_succ]
    refine MulEquiv.toMonoidHom_injective (ReducedFreeGroup.hom_ext fun j ↦ ?_)
    refine Fin.lastCases (by simpa using braidToRFArtin_castSuccHom_of_last _ _) (fun i ↦ ?_) j
    rw [MulEquiv.coe_toMonoidHom, MulEquiv.coe_toMonoidHom, MulAut.one_apply,
      ← ReducedFreeGroup.castSucc_of, braidToRFArtin_castSuccHom_castSucc, ih, MulAut.one_apply,
      ReducedFreeGroup.castSucc_of]

/-- Under standard Lean axioms, descent theorem: every Goldsmith link-homotopy relation acts
trivially on
`ReducedFreeGroup n` under `braidToRFArtin n`. -/
theorem relNormal_le_ker_braidToRFArtin (n : ℕ) : relNormal n ≤ (braidToRFArtin n).ker := by
  rw [relNormal_def]; refine Subgroup.normalClosure_le_normal ?_
  rintro _ ⟨m, hm, k, w, rfl⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker]
  cases m with
  | zero => exact k.elim0
  | succ m' =>
    refine braidToRFArtin_castLeHom_eq_one hm (MulEquiv.toMonoidHom_injective
      (ReducedFreeGroup.hom_ext fun j ↦ ReducedFreeGroup.magnusHom_injective (m' + 2)
        (Units.ext ?_)))
    rw [MulEquiv.coe_toMonoidHom, MulEquiv.coe_toMonoidHom, MulAut.one_apply,
      ← magnusEnd_magnusHom, magnusEnd_graffPureLastGen_comm_conj k w, RingHom.id_apply]

/-- The homotopy Artin representation `HomotopyBraidGroup n →* MulAut (ReducedFreeGroup n)`,
descending `braidToRFArtin n` to Goldsmith's quotient. -/
def artinRep (n : ℕ) : HomotopyBraidGroup n →* MulAut (ReducedFreeGroup n) :=
  QuotientGroup.lift (relNormal n) (braidToRFArtin n) (relNormal_le_ker_braidToRFArtin n)

/-- Evaluating `artinRep n` on `mk n b` gives `braidToRFArtin n b`. -/
@[simp, grind =]
theorem artinRep_mk (n : ℕ) (b : TauCeti.BraidGroup n) :
    artinRep n (mk n b) = braidToRFArtin n b := by rfl

/-- Evaluating `artinRep n` on `sigma i` gives `ReducedFreeGroup.graffArtinAut i`. -/
@[simp, grind =]
theorem artinRep_sigma {n : ℕ} (i : Fin (n - 1)) :
    artinRep n (sigma i) = ReducedFreeGroup.graffArtinAut i := by
  rw [sigma_def, artinRep_mk, braidToRFArtin_sigma]

/-- Every homotopy braid fixes the ordered generator product `ReducedFreeGroup.orderedGenProd n`
under `artinRep n`. -/
@[simp, grind =]
theorem artinRep_orderedGenProd (n : ℕ) (b : HomotopyBraidGroup n) :
    artinRep n b (ReducedFreeGroup.orderedGenProd n) = ReducedFreeGroup.orderedGenProd n := by
  induction b with | h x =>
  have hord : ReducedFreeGroup.mk n (TauCeti.BraidGroup.orderedGenProd n) =
      ReducedFreeGroup.orderedGenProd n := by
    rw [TauCeti.BraidGroup.orderedGenProd_def, ReducedFreeGroup.orderedGenProd_def,
      map_list_prod, List.map_map]; rfl
  rw [artinRep_mk, ← hord, braidToRFArtin_mk, TauCeti.BraidGroup.graffArtinRep_orderedGenProd]

/-- Under `artinRep n`, every homotopy braid `b` sends each generator `of i` to a conjugate of
`of (permHom n b i)`. -/
theorem exists_conj_artinRep_of {n : ℕ} (b : HomotopyBraidGroup n) (i : Fin n) :
    ∃ w : ReducedFreeGroup n,
      artinRep n b (ReducedFreeGroup.of i) =
        w * ReducedFreeGroup.of (permHom n b i) * w⁻¹ := by
  induction b with | h x =>
  obtain ⟨v, hv⟩ := TauCeti.BraidGroup.exists_conj_graffArtinRep_of x i
  refine ⟨ReducedFreeGroup.mk n v, ?_⟩
  rw [artinRep_mk, permHom_mk, ReducedFreeGroup.of_def, braidToRFArtin_mk, hv,
    map_mul, map_mul, map_inv, ← ReducedFreeGroup.of_def]

end ArtinRep

/-! ### 4. Habegger–Lin Combing, Faithfulness, Pure Torsion-Freeness, and Strand Deletion -/

section CombingAndFaithfulness

/-- Uniform strand inclusion `HomotopyBraidGroup n →* HomotopyBraidGroup (n + 1)` descending
`TauCeti.BraidGroup.castSuccHom n`. -/
def castSuccHom (n : ℕ) : HomotopyBraidGroup n →* HomotopyBraidGroup (n + 1) :=
  QuotientGroup.lift (relNormal n) ((mk (n + 1)).comp (TauCeti.BraidGroup.castSuccHom n)) <| by
    have hle : relNormal n ≤ ((mk (n + 1)).comp (TauCeti.BraidGroup.castSuccHom n)).ker := by
      rw [relNormal_def]; refine Subgroup.normalClosure_le_normal ?_
      rintro _ ⟨m, hm, k, w, rfl⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.comp_apply, mk_eq_one_iff, relNormal_def,
        ← castLeHom_succ, ← MonoidHom.comp_apply, castLeHom_comp]
      exact Subgroup.subset_normalClosure ⟨m, hm.trans (Nat.le_succ n), k, w, rfl⟩
    exact fun _ hx ↦ hle hx

/-- Evaluating `castSuccHom n` on `mk n b` gives `mk (n + 1) (TauCeti.BraidGroup.castSuccHom n b)`.
-/
@[simp, grind =]
theorem castSuccHom_mk (n : ℕ) (b : TauCeti.BraidGroup n) :
    castSuccHom n (mk n b) = mk (n + 1) (TauCeti.BraidGroup.castSuccHom n b) := by rfl

/-- Evaluating `castSuccHom n` on `sigma i` preserves the crossing index. -/
@[simp, grind =]
theorem castSuccHom_sigma {n : ℕ} (i : Fin (n - 1)) :
    castSuccHom n (sigma i) = sigma ⟨i.val, by omega⟩ := by
  rw [sigma_def, castSuccHom_mk, TauCeti.BraidGroup.castSuccHom_sigma, sigma_def]

/-- A homotopy braid `b` is pure iff `castSuccHom n b` is pure in `HomotopyBraidGroup (n + 1)`. -/
@[grind =]
theorem mem_pureSubgroup_castSuccHom_iff {n : ℕ} (b : HomotopyBraidGroup n) :
    castSuccHom n b ∈ pureSubgroup (n + 1) ↔ b ∈ pureSubgroup n := by
  induction b with | h x =>
  rw [castSuccHom_mk, mk_mem_pureSubgroup_iff, mk_mem_pureSubgroup_iff,
    TauCeti.BraidGroup.mem_pureSubgroup_castSuccHom_iff]

/-- The last-strand pure homotopy braid homomorphism
`ReducedFreeGroup n →* HomotopyBraidGroup (n + 1)` descending `graffPureLastHom n`. -/
def pureLastHom (n : ℕ) : ReducedFreeGroup n →* HomotopyBraidGroup (n + 1) :=
  QuotientGroup.lift (ReducedFreeGroup.relNormal n) ((mk (n + 1)).comp (graffPureLastHom n)) <| by
    have hle : ReducedFreeGroup.relNormal n ≤ ((mk (n + 1)).comp (graffPureLastHom n)).ker := by
      rw [ReducedFreeGroup.relNormal_def]; refine Subgroup.normalClosure_le_normal ?_
      rintro _ ⟨k, w, rfl⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.comp_apply, mk_eq_one_iff, relNormal_def]
      exact Subgroup.subset_normalClosure ⟨n, le_rfl, k, w, by simp⟩
    exact fun _ hx ↦ hle hx

/-- Evaluating `pureLastHom n` on `ReducedFreeGroup.mk n u` gives
`mk (n + 1) (graffPureLastHom n u)`. -/
@[simp, grind =]
theorem pureLastHom_mk (n : ℕ) (u : FreeGroup (Fin n)) :
    pureLastHom n (ReducedFreeGroup.mk n u) = mk (n + 1) (graffPureLastHom n u) := by rfl

/-- Evaluating `pureLastHom n` on `ReducedFreeGroup.of k` gives `mk (n + 1) (graffPureLastGen k)`.
-/
@[simp, grind =]
theorem pureLastHom_of {n : ℕ} (k : Fin n) :
    pureLastHom n (ReducedFreeGroup.of k) = mk (n + 1) (graffPureLastGen k) := by
  rw [ReducedFreeGroup.of_def, pureLastHom_mk, graffPureLastHom_of]

/-- Every element in the image of `pureLastHom n` is a pure homotopy braid. -/
theorem pureLastHom_mem_pureSubgroup {n : ℕ} (u : ReducedFreeGroup n) :
    pureLastHom n u ∈ pureSubgroup (n + 1) := by
  induction u using ReducedFreeGroup.induction_on with | h w =>
  rw [pureLastHom_mk, mk_mem_pureSubgroup_iff]; exact graffPureLastHom_mem_pureSubgroup w

/-- Conjugation equivariance of `pureLastHom` under `castSuccHom` and `artinRep`. -/
theorem castSuccHom_mul_pureLastHom_mul_inv (n : ℕ) (b : HomotopyBraidGroup n)
    (u : ReducedFreeGroup n) :
    castSuccHom n b * pureLastHom n u * (castSuccHom n b)⁻¹ = pureLastHom n (artinRep n b u) := by
  induction b with | h x =>
  induction u using ReducedFreeGroup.induction_on with | h w =>
  rw [castSuccHom_mk, pureLastHom_mk, artinRep_mk, braidToRFArtin_mk, pureLastHom_mk,
    ← map_inv, ← map_mul, ← map_mul, castSuccHom_mul_graffPureLastHom_mul_inv]

private lemma killLast_mk (n : ℕ) (z : FreeGroup (Fin (n + 1))) :
    ReducedFreeGroup.killLast n (ReducedFreeGroup.mk (n + 1) z) =
      ReducedFreeGroup.mk n (TauCeti.BraidGroup.killLastHom n z) := by
  have hcomp : (ReducedFreeGroup.killLast n).comp (ReducedFreeGroup.mk (n + 1)) =
      (ReducedFreeGroup.mk n).comp (TauCeti.BraidGroup.killLastHom n) := by
    ext j; refine Fin.lastCases (by simp [← ReducedFreeGroup.of_def])
      (fun i ↦ by simp [← ReducedFreeGroup.of_def]) j
  exact DFunLike.congr_fun hcomp z

/-- `pureLastHom n u` acts trivially modulo killing the last generator `Fin.last n`. -/
@[simp, grind =]
theorem killLast_artinRep_pureLastHom (n : ℕ) (u : ReducedFreeGroup n)
    (z : ReducedFreeGroup (n + 1)) :
    ReducedFreeGroup.killLast n (artinRep (n + 1) (pureLastHom n u) z) =
      ReducedFreeGroup.killLast n z := by
  induction u using ReducedFreeGroup.induction_on with | h w =>
  induction z using ReducedFreeGroup.induction_on with | h y =>
  rw [pureLastHom_mk, artinRep_mk, braidToRFArtin_mk, graffArtinRep_graffPureLastHom,
    killLast_mk, killLast_mk, TauCeti.BraidGroup.killLastHom_artinRep_pureLastHom]

/-- `ReducedFreeGroup.killLast n` intertwines `artinRep (n + 1) (castSuccHom n b)` with
`artinRep n b`. -/
@[simp, grind =]
theorem killLast_artinRep_castSuccHom (n : ℕ) (b : HomotopyBraidGroup n)
    (z : ReducedFreeGroup (n + 1)) :
    ReducedFreeGroup.killLast n (artinRep (n + 1) (castSuccHom n b) z) =
      artinRep n b (ReducedFreeGroup.killLast n z) := by
  have hcomp : (ReducedFreeGroup.killLast n).comp (artinRep (n + 1) (castSuccHom n b)).toMonoidHom =
      (artinRep n b).toMonoidHom.comp (ReducedFreeGroup.killLast n) := by
    apply ReducedFreeGroup.hom_ext; intro j; induction b with | h x =>
    refine Fin.lastCases (by simp [braidToRFArtin_castSuccHom_of_last]) (fun i ↦ ?_) j
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, castSuccHom_mk, artinRep_mk,
      ← ReducedFreeGroup.castSucc_of, braidToRFArtin_castSuccHom_castSucc,
      ReducedFreeGroup.killLast_castSucc]
  exact DFunLike.congr_fun hcomp z

/-- Under `artinRep (n + 1)`, `pureLastHom n u` conjugates the last generator `of (Fin.last n)`
by `(ReducedFreeGroup.castSucc n u)⁻¹`. -/
@[simp, grind =]
theorem artinRep_pureLastHom_last (n : ℕ) (u : ReducedFreeGroup n) :
    artinRep (n + 1) (pureLastHom n u) (ReducedFreeGroup.of (Fin.last n)) =
      (ReducedFreeGroup.castSucc n u)⁻¹ * ReducedFreeGroup.of (Fin.last n) *
        ReducedFreeGroup.castSucc n u := by
  cases n with
  | zero =>
    rw [@Subsingleton.elim _ ReducedFreeGroup.subsingleton_zero u 1]; simp
  | succ m =>
    have hgen : ∀ k : Fin (m + 1),
        artinRep (m + 2) (pureLastHom (m + 1) (ReducedFreeGroup.of k))
            (ReducedFreeGroup.of (Fin.last (m + 1))) =
          (ReducedFreeGroup.of k.castSucc)⁻¹ * ReducedFreeGroup.of (Fin.last (m + 1)) *
            ReducedFreeGroup.of k.castSucc := fun k ↦ by
      obtain ⟨gk', hgk'_y, hgen_eq⟩ := exists_conj_graffPureLastGen_succ k
      have hgk'_rf : braidToRFArtin (m + 1) gk' (ReducedFreeGroup.of (Fin.last m)) =
          ReducedFreeGroup.of k := by
        rw [ReducedFreeGroup.of_def, braidToRFArtin_mk, hgk'_y, ← ReducedFreeGroup.of_def]
      have hinv : braidToRFArtin (m + 2) (TauCeti.BraidGroup.castSuccHom (m + 1) gk')⁻¹
          (ReducedFreeGroup.of (Fin.last (m + 1))) = ReducedFreeGroup.of (Fin.last (m + 1)) := by
        rw [← map_inv (TauCeti.BraidGroup.castSuccHom (m + 1)), braidToRFArtin_castSuccHom_of_last]
      rw [pureLastHom_of, artinRep_mk, hgen_eq, map_mul, map_mul, MulAut.mul_apply,
        MulAut.mul_apply, hinv, braidToRFArtin_topSq_of]
      have hne : Fin.last (m + 1) ≠ (Fin.last m).castSucc := (Fin.castSucc_ne_last _).symm
      simp only [hne, ↓reduceIte]
      rw [map_mul, map_mul, map_inv, braidToRFArtin_castSuccHom_of_last,
        ← ReducedFreeGroup.castSucc_of, braidToRFArtin_castSuccHom_castSucc, hgk'_rf,
        ReducedFreeGroup.castSucc_of]
    have hconj_ker : ∀ (v : ReducedFreeGroup (m + 1)) (z : ReducedFreeGroup (m + 2))
        (a : ReducedFreeGroup (m + 1)), z ∈ (ReducedFreeGroup.killLast (m + 1)).ker →
        artinRep (m + 2) (pureLastHom (m + 1) v)
            ((ReducedFreeGroup.castSucc (m + 1) a)⁻¹ * z * ReducedFreeGroup.castSucc (m + 1) a) =
          (ReducedFreeGroup.castSucc (m + 1) a)⁻¹ *
            artinRep (m + 2) (pureLastHom (m + 1) v) z * ReducedFreeGroup.castSucc (m + 1) a := by
      intro v z a hz
      set φ := artinRep (m + 2) (pureLastHom (m + 1) v)
      set k := φ (ReducedFreeGroup.castSucc (m + 1) a) * (ReducedFreeGroup.castSucc (m + 1) a)⁻¹
      have hka : k ∈ (ReducedFreeGroup.killLast (m + 1)).ker := by simp [MonoidHom.mem_ker, k, φ]
      have hφz : φ z ∈ (ReducedFreeGroup.killLast (m + 1)).ker := by
        rw [MonoidHom.mem_ker, killLast_artinRep_pureLastHom, MonoidHom.mem_ker.mp hz]
      have hφa : φ (ReducedFreeGroup.castSucc (m + 1) a) =
          k * ReducedFreeGroup.castSucc (m + 1) a := by simp [k]
      rw [map_mul, map_mul, map_inv, hφa]
      calc (k * ReducedFreeGroup.castSucc (m + 1) a)⁻¹ * φ z *
            (k * ReducedFreeGroup.castSucc (m + 1) a)
          = (ReducedFreeGroup.castSucc (m + 1) a)⁻¹ * (k⁻¹ * (φ z * k)) *
              ReducedFreeGroup.castSucc (m + 1) a := by group
        _ = (ReducedFreeGroup.castSucc (m + 1) a)⁻¹ * (k⁻¹ * (k * φ z)) *
              ReducedFreeGroup.castSucc (m + 1) a := by
            rw [← (ReducedFreeGroup.commute_of_mem_ker_killLast hka hφz).eq]
        _ = (ReducedFreeGroup.castSucc (m + 1) a)⁻¹ * φ z *
              ReducedFreeGroup.castSucc (m + 1) a := by group
    have hlast_ker : ReducedFreeGroup.of (Fin.last (m + 1)) ∈
        (ReducedFreeGroup.killLast (m + 1)).ker := by simp [MonoidHom.mem_ker]
    induction u using ReducedFreeGroup.induction_on with | h w =>
    induction w using FreeGroup.induction_on with
    | one => simp
    | of k => simpa [← ReducedFreeGroup.of_def] using hgen k
    | inv_of k _ =>
      have hstep := congrArg (artinRep (m + 2) (pureLastHom (m + 1) (ReducedFreeGroup.of k))⁻¹)
        (hgen k)
      rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply,
        ← map_inv] at hstep
      have hrew := hconj_ker (ReducedFreeGroup.of k)⁻¹ (ReducedFreeGroup.of (Fin.last (m + 1)))
        (ReducedFreeGroup.of k) hlast_ker
      rw [ReducedFreeGroup.castSucc_of] at hrew; rw [hrew] at hstep
      have hres := congrArg (fun x ↦ ReducedFreeGroup.of k.castSucc * x *
        (ReducedFreeGroup.of k.castSucc)⁻¹) hstep.symm
      simpa [← ReducedFreeGroup.of_def, mul_assoc] using hres
    | mul w₁ w₂ ih₁ ih₂ =>
      rw [map_mul, map_mul, map_mul, MulAut.mul_apply, ih₂, hconj_ker _ _ _ hlast_ker, ih₁,
        map_mul]; group

/-- Every pure homotopy braid on `n + 1` strands decomposes as
`pureLastHom n u * castSuccHom n b` for some `u : ReducedFreeGroup n` and `b ∈ pureSubgroup n`. -/
theorem exists_pureLastHom_mul_castSuccHom_of_mem_pureSubgroup {n : ℕ}
    {g : HomotopyBraidGroup (n + 1)} (hg : g ∈ pureSubgroup (n + 1)) :
    ∃ (u : ReducedFreeGroup n) (b : HomotopyBraidGroup n),
      b ∈ pureSubgroup n ∧ g = pureLastHom n u * castSuccHom n b := by
  induction g with | h x =>
  have hx_mir : TauCeti.BraidGroup.mirrorAut (n + 1) x ∈
      TauCeti.BraidGroup.pureSubgroup (n + 1) := by
    rw [TauCeti.BraidGroup.mem_pureSubgroup, TauCeti.BraidGroup.permHom_mirrorAut]
    exact TauCeti.BraidGroup.mem_pureSubgroup.mp (mk_mem_pureSubgroup_iff.mp hg)
  obtain ⟨w, b₀, hb₀, hfac⟩ :=
    TauCeti.BraidGroup.exists_pureLastHom_mul_castSuccHom_of_mem_pureSubgroup hx_mir
  have hx_eq : x = graffPureLastHom n w *
      TauCeti.BraidGroup.castSuccHom n (TauCeti.BraidGroup.mirrorAut n b₀) := by
    have h := congrArg (TauCeti.BraidGroup.mirrorAut (n + 1)) hfac
    rw [TauCeti.BraidGroup.mirrorAut_mirrorAut, map_mul, mirrorAut_castSuccHom] at h; exact h
  refine ⟨ReducedFreeGroup.mk n w, mk n (TauCeti.BraidGroup.mirrorAut n b₀), ?_, ?_⟩
  · rw [mk_mem_pureSubgroup_iff, TauCeti.BraidGroup.mem_pureSubgroup,
      TauCeti.BraidGroup.permHom_mirrorAut]
    exact TauCeti.BraidGroup.mem_pureSubgroup.mp hb₀
  · rw [hx_eq, map_mul, pureLastHom_mk, castSuccHom_mk]

private lemma artinRep_eq_one_of_mul_castSuccHom {n : ℕ} {u : ReducedFreeGroup n}
    {b : HomotopyBraidGroup n} (h : artinRep (n + 1) (pureLastHom n u * castSuccHom n b) = 1) :
    artinRep n b = 1 :=
  MulEquiv.toMonoidHom_injective <| ReducedFreeGroup.hom_ext fun k ↦ by
    have hk := congrArg (fun φ : MulAut (ReducedFreeGroup (n + 1)) ↦
      ReducedFreeGroup.killLast n (φ (ReducedFreeGroup.of k.castSucc))) h
    simp only [map_mul, MulAut.mul_apply, killLast_artinRep_pureLastHom,
      killLast_artinRep_castSuccHom, ReducedFreeGroup.killLast_of_castSucc, MulAut.one_apply] at hk
    simpa using hk

private lemma eq_one_of_artinRep_pureLastHom_eq_one {n : ℕ} {u : ReducedFreeGroup n}
    (h : artinRep (n + 1) (pureLastHom n u) = 1) : u = 1 := by
  have hlast := congrArg (fun φ : MulAut (ReducedFreeGroup (n + 1)) ↦
    φ (ReducedFreeGroup.of (Fin.last n))) h
  rw [artinRep_pureLastHom_last, MulAut.one_apply, ← map_inv,
    ← inv_inv (ReducedFreeGroup.castSucc n u), ← map_inv] at hlast
  exact inv_eq_one.mp ((ReducedFreeGroup.conj_of_last_eq_self_iff u⁻¹).mp hlast)

/-- **Habegger–Lin Faithfulness Theorem**: the homotopy Artin representation
`artinRep n : HomotopyBraidGroup n →* MulAut (ReducedFreeGroup n)` is injective for every
`n : ℕ`. -/
theorem artinRep_injective (n : ℕ) : Function.Injective (artinRep n) := by
  induction n with
  | zero =>
    have := subsingleton_zero; exact Function.injective_of_subsingleton (artinRep 0)
  | succ m ih =>
    rw [injective_iff_map_eq_one]; intro g hg
    have hpure : g ∈ pureSubgroup (m + 1) := by
      rw [mem_pureSubgroup_iff]; refine Equiv.Perm.ext fun i ↦ ?_
      obtain ⟨w, hw⟩ := exists_conj_artinRep_of g i
      rw [hg, MulAut.one_apply] at hw; exact (eq_of_of_eq_conj_of hw).symm
    obtain ⟨u, b, _, rfl⟩ := exists_pureLastHom_mul_castSuccHom_of_mem_pureSubgroup hpure
    have hb : b = 1 := ih ((artinRep_eq_one_of_mul_castSuccHom hg).trans (map_one _).symm)
    subst hb; rw [map_one, mul_one] at hg ⊢
    rw [eq_one_of_artinRep_pureLastHom_eq_one hg, map_one]

/-- Reformulation of Habegger–Lin faithfulness: `artinRep n` has trivial kernel. -/
@[simp, grind =]
theorem ker_artinRep (n : ℕ) : (artinRep n).ker = ⊥ :=
  (MonoidHom.ker_eq_bot_iff _).mpr (artinRep_injective n)

/-- The last-strand pure homotopy braid homomorphism `pureLastHom n` is injective. -/
theorem pureLastHom_injective (n : ℕ) : Function.Injective (pureLastHom n) := by
  rw [injective_iff_map_eq_one]
  intro u hu
  exact eq_one_of_artinRep_pureLastHom_eq_one (by rw [hu, map_one])

/-- The uniform homotopy strand inclusion `castSuccHom n` is injective. -/
theorem castSuccHom_injective (n : ℕ) : Function.Injective (castSuccHom n) := by
  rw [injective_iff_map_eq_one]
  intro b hb
  exact artinRep_injective n
    ((artinRep_eq_one_of_mul_castSuccHom (u := 1) (by simp [hb])).trans (map_one _).symm)

/-- Restriction of `artinRep n` to `pureSubgroup n` for the Habegger–Lin combing isomorphism. -/
def pureArtinRep (n : ℕ) : pureSubgroup n →* MulAut (ReducedFreeGroup n) :=
  (artinRep n).comp (pureSubgroup n).subtype

/-- Evaluating `pureArtinRep n` on `p : pureSubgroup n` gives `artinRep n p.1`. -/
@[simp, grind =]
theorem pureArtinRep_apply {n : ℕ} (p : pureSubgroup n) : pureArtinRep n p = artinRep n p.val := by
  rfl

/-- **Habegger–Lin Pure Homotopy Braid Combing Isomorphism**:
`ReducedFreeGroup n ⋊[pureArtinRep n] pureSubgroup n ≃* pureSubgroup (n + 1)`, sending
`⟨u, p⟩ ↦ pureLastHom n u * castSuccHom n p.1`. -/
noncomputable def pureBraidCombingEquiv (n : ℕ) :
    ReducedFreeGroup n ⋊[pureArtinRep n] pureSubgroup n ≃* pureSubgroup (n + 1) :=
  MulEquiv.ofBijective
    ({ toFun := fun x ↦ ⟨pureLastHom n x.left * castSuccHom n x.right.val,
        Subgroup.mul_mem _ (pureLastHom_mem_pureSubgroup x.left)
          ((mem_pureSubgroup_castSuccHom_iff x.right.val).mpr x.right.property)⟩
       map_one' := Subtype.ext (by simp)
       map_mul' := fun x y ↦ Subtype.ext <| by
         change pureLastHom n (x.left * artinRep n x.right.val y.left) *
             castSuccHom n (x.right.val * y.right.val) =
           (pureLastHom n x.left * castSuccHom n x.right.val) *
             (pureLastHom n y.left * castSuccHom n y.right.val)
         rw [map_mul, map_mul, ← castSuccHom_mul_pureLastHom_mul_inv]; group } :
      ReducedFreeGroup n ⋊[pureArtinRep n] pureSubgroup n →* pureSubgroup (n + 1))
    ⟨by
      rw [injective_iff_map_eq_one]; intro x hx
      have hval : pureLastHom n x.left * castSuccHom n x.right.val = 1 := congrArg Subtype.val hx
      have hright : x.right = 1 := Subtype.ext (artinRep_injective n
        ((artinRep_eq_one_of_mul_castSuccHom (by rw [hval, map_one])).trans (map_one _).symm))
      have hleft : x.left = 1 := by
        rw [hright, Subgroup.coe_one, map_one, mul_one] at hval
        exact pureLastHom_injective n (hval.trans (map_one (pureLastHom n)).symm)
      ext; · exact hleft
      · exact congrArg Subtype.val hright,
     fun ⟨g, hg⟩ ↦ by
      obtain ⟨u, b, hb, rfl⟩ := exists_pureLastHom_mul_castSuccHom_of_mem_pureSubgroup hg
      exact ⟨⟨u, ⟨b, hb⟩⟩, rfl⟩⟩

/-- Forward evaluation of `pureBraidCombingEquiv n`. -/
@[simp, grind =]
theorem coe_pureBraidCombingEquiv_apply {n : ℕ}
    (x : ReducedFreeGroup n ⋊[pureArtinRep n] pureSubgroup n) :
    (pureBraidCombingEquiv n x : HomotopyBraidGroup (n + 1)) =
      pureLastHom n x.left * castSuccHom n x.right.val := by rfl

private lemma isMulTorsionFree_semidirectProduct {N G : Type*} [Group N] [Group G]
    {φ : G →* MulAut N} [IsMulTorsionFree N] [IsMulTorsionFree G] :
    IsMulTorsionFree (N ⋊[φ] G) := by
  refine IsMulTorsionFree.of_not_isOfFinOrder fun x hx hfin ↦ hx ?_
  have hright : x.right = 1 := (SemidirectProduct.rightHom.isOfFinOrder hfin).eq_one'
  have hxinl : SemidirectProduct.inl (φ := φ) x.left = x := by ext <;> simp [hright]
  obtain ⟨k, hkpos, hxk⟩ := hfin.exists_pow_eq_one
  have hleft : x.left = 1 := IsOfFinOrder.eq_one' (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨k, hkpos, SemidirectProduct.inl_injective (φ := φ) (by rw [map_pow, hxinl, hxk, map_one])⟩)
  ext <;> simp [hleft, hright]

/-- Every pure homotopy braid group `pureSubgroup n` is torsion-free (`IsMulTorsionFree`). -/
theorem isMulTorsionFree_pureSubgroup (n : ℕ) : IsMulTorsionFree (pureSubgroup n) := by
  induction n with
  | zero =>
    have : Subsingleton (pureSubgroup 0) :=
      ⟨fun a b ↦ Subtype.ext (@Subsingleton.elim _ subsingleton_zero a.val b.val)⟩
    infer_instance
  | succ m ih =>
    have := ReducedFreeGroup.isMulTorsionFree m; have := ih
    have : IsMulTorsionFree (ReducedFreeGroup m ⋊[pureArtinRep m] pureSubgroup m) :=
      isMulTorsionFree_semidirectProduct
    exact (pureBraidCombingEquiv m).symm.injective.isMulTorsionFree
      (pureBraidCombingEquiv m).symm.toMonoidHom

end CombingAndFaithfulness

/-! ### 5. Homotopy Strand Stabilizers, General Strand Deletion, and Non-Vacuity -/

section StrandDeletion

/-- The subgroup of `HomotopyBraidGroup n` consisting of homotopy braids whose underlying
permutation stabilizes `S : Finset (Fin n)` setwise. -/
def strandStab {n : ℕ} (S : Finset (Fin n)) : Subgroup (HomotopyBraidGroup n) where
  carrier := {b | ∀ i, i ∈ S ↔ permHom n b i ∈ S}
  one_mem' i := by simp
  mul_mem' {a b} ha hb i := by rw [map_mul, Equiv.Perm.mul_apply, ← ha, ← hb]
  inv_mem' {a} ha i := by
    rw [map_inv]; have h := ha ((permHom n a)⁻¹ i)
    rw [show permHom n a ((permHom n a)⁻¹ i) = i by
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]] at h
    exact h.symm

/-- Membership in `strandStab S` is equivalence of `i ∈ S` with `permHom n b i ∈ S`. -/
@[simp, grind =]
theorem mem_strandStab_iff {n : ℕ} {S : Finset (Fin n)} {b : HomotopyBraidGroup n} :
    b ∈ strandStab S ↔ ∀ i, i ∈ S ↔ permHom n b i ∈ S := by rfl

/-- A classical braid projects into `strandStab S` iff it lies in `TauCeti.BraidGroup.strandStab S`.
-/
theorem mk_mem_strandStab_iff {n : ℕ} {S : Finset (Fin n)} {b : TauCeti.BraidGroup n} :
    mk n b ∈ strandStab S ↔ b ∈ TauCeti.BraidGroup.strandStab S := by
  simp [TauCeti.BraidGroup.mem_strandStab_iff]

/-- Every pure homotopy braid stabilizes every strand subset `S`. -/
theorem pureSubgroup_le_strandStab {n : ℕ} (S : Finset (Fin n)) :
    pureSubgroup n ≤ strandStab S := fun _ hb i ↦ by
  rw [mem_pureSubgroup_iff.mp hb, Equiv.Perm.one_apply]

/-- The strand-forgetting homomorphism `ReducedFreeGroup n →* ReducedFreeGroup S.card` retaining
generators in `S` in order and killing generators outside `S`. -/
def projReduced {n : ℕ} (S : Finset (Fin n)) :
    ReducedFreeGroup n →* ReducedFreeGroup S.card :=
  ReducedFreeGroup.lift
    (fun k ↦ if hk : k ∈ S then ReducedFreeGroup.of ((S.orderIsoOfFin rfl).symm ⟨k, hk⟩) else 1)
    fun k _ ↦ by
      split_ifs with hk
      · exact ReducedFreeGroup.commute_conj_of _ _
      · exact Commute.one_right _

/-- Evaluating `projReduced S` on a retained generator `of k` (`k ∈ S`). -/
@[simp, grind =]
theorem projReduced_of_mem {n : ℕ} (S : Finset (Fin n)) {k : Fin n} (hk : k ∈ S) :
    projReduced S (ReducedFreeGroup.of k) =
      ReducedFreeGroup.of ((S.orderIsoOfFin rfl).symm ⟨k, hk⟩) := by simp [projReduced, hk]

/-- Evaluating `projReduced S` on a deleted generator `of k` (`k ∉ S`). -/
@[simp, grind =]
theorem projReduced_of_notMem {n : ℕ} (S : Finset (Fin n)) {k : Fin n} (hk : k ∉ S) :
    projReduced S (ReducedFreeGroup.of k) = 1 := by simp [projReduced, hk]

/-- `projReduced S` descends `TauCeti.BraidGroup.projFree S` to reduced free groups. -/
theorem projReduced_mk {n : ℕ} (S : Finset (Fin n)) (x : FreeGroup (Fin n)) :
    projReduced S (ReducedFreeGroup.mk n x) =
      ReducedFreeGroup.mk S.card (TauCeti.BraidGroup.projFree S x) := by
  have hcomp : (projReduced S).comp (ReducedFreeGroup.mk n) =
      (ReducedFreeGroup.mk S.card).comp (TauCeti.BraidGroup.projFree S) := by
    ext k; by_cases hk : k ∈ S <;> simp [← ReducedFreeGroup.of_def, hk]
  exact DFunLike.congr_fun hcomp x

private lemma projReduced_surjective {n : ℕ} (S : Finset (Fin n)) :
    Function.Surjective (projReduced S) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← ReducedFreeGroup.closure_range_of S.card,
    Subgroup.closure_le]
  rintro _ ⟨k, rfl⟩
  refine ⟨ReducedFreeGroup.of (S.orderEmbOfFin rfl k), ?_⟩
  rw [projReduced_of_mem S (Finset.orderEmbOfFin_mem S rfl k)]
  congr 1; apply (S.orderIsoOfFin rfl).injective
  rw [(S.orderIsoOfFin rfl).apply_symm_apply]
  exact Subtype.ext (Finset.coe_orderIsoOfFin_apply S rfl k)

private lemma forgetStrand_eq_one_of_mem_relNormal {n : ℕ} (S : Finset (Fin n))
    {b : TauCeti.BraidGroup n} (hb : b ∈ relNormal n)
    (hstab : b ∈ TauCeti.BraidGroup.strandStab S) :
    mk S.card (TauCeti.BraidGroup.forgetStrand S ⟨b, hstab⟩) = 1 := by
  refine artinRep_injective S.card
    ((MulEquiv.toMonoidHom_injective <| MonoidHom.ext fun y ↦ ?_).trans
      (map_one (artinRep S.card)).symm)
  obtain ⟨z, rfl⟩ := projReduced_surjective S y
  induction z using ReducedFreeGroup.induction_on with | h x =>
  rw [MulEquiv.coe_toMonoidHom, MulEquiv.coe_toMonoidHom, MulAut.one_apply, artinRep_mk,
    projReduced_mk, braidToRFArtin_mk, ← TauCeti.BraidGroup.projFree_graffArtinRep_forgetStrand,
    ← projReduced_mk, ← braidToRFArtin_mk,
    MonoidHom.mem_ker.mp (relNormal_le_ker_braidToRFArtin n hb), MulAut.one_apply, projReduced_mk]

private lemma exists_lift_strandStab {n : ℕ} (S : Finset (Fin n)) (b : strandStab S) :
    ∃ a : TauCeti.BraidGroup.strandStab S, mk n a.val = b.val := by
  obtain ⟨x, hx⟩ := mk_surjective n b.val
  exact ⟨⟨x, mk_mem_strandStab_iff.mp (hx.symm ▸ b.property)⟩, hx⟩

private lemma forgetStrand_mk_eq {n : ℕ} (S : Finset (Fin n))
    {a₁ a₂ : TauCeti.BraidGroup.strandStab S} (h : mk n a₁.val = mk n a₂.val) :
    mk S.card (TauCeti.BraidGroup.forgetStrand S a₁) =
      mk S.card (TauCeti.BraidGroup.forgetStrand S a₂) := by
  have hrel : a₁.val⁻¹ * a₂.val ∈ relNormal n := by
    rw [← mk_eq_one_iff, map_mul, map_inv, h, inv_mul_cancel]
  have h2 : mk S.card (TauCeti.BraidGroup.forgetStrand S (a₁⁻¹ * a₂)) = 1 :=
    forgetStrand_eq_one_of_mem_relNormal S hrel (a₁⁻¹ * a₂).property
  rw [map_mul, map_inv, map_mul, map_inv, inv_mul_eq_one] at h2; exact h2

/-- The general homotopy strand-deletion homomorphism
`forgetStrand S : strandStab S →* HomotopyBraidGroup S.card` descending
`TauCeti.BraidGroup.forgetStrand S`. -/
noncomputable def forgetStrand {n : ℕ} (S : Finset (Fin n)) :
    strandStab S →* HomotopyBraidGroup S.card where
  toFun b := mk S.card (TauCeti.BraidGroup.forgetStrand S
    (Classical.choose (exists_lift_strandStab S b)))
  map_one' := by
    simpa using forgetStrand_mk_eq S (a₂ := 1)
      ((Classical.choose_spec (exists_lift_strandStab S 1)).trans (map_one (mk n)).symm)
  map_mul' a b := by
    have hca := Classical.choose_spec (exists_lift_strandStab S a)
    have hcb := Classical.choose_spec (exists_lift_strandStab S b)
    have hcab := Classical.choose_spec (exists_lift_strandStab S (a * b))
    simpa [map_mul] using forgetStrand_mk_eq S
      (a₁ := Classical.choose (exists_lift_strandStab S (a * b)))
      (a₂ := Classical.choose (exists_lift_strandStab S a) *
        Classical.choose (exists_lift_strandStab S b))
      (hcab.trans (by rw [Subgroup.coe_mul, Subgroup.coe_mul, map_mul, hca, hcb]))

/-- Evaluating `forgetStrand S` on a classical strand-stabilizing braid agrees with
`TauCeti.BraidGroup.forgetStrand S` composed with `mk S.card`. -/
@[simp, grind =]
theorem forgetStrand_mk {n : ℕ} (S : Finset (Fin n)) (a : TauCeti.BraidGroup.strandStab S) :
    forgetStrand S ⟨mk n a.val, mk_mem_strandStab_iff.mpr a.property⟩ =
      mk S.card (TauCeti.BraidGroup.forgetStrand S a) :=
  forgetStrand_mk_eq S (Classical.choose_spec (exists_lift_strandStab S _))

/-- `forgetStrand S` intertwines `artinRep` with `projReduced S`. -/
theorem projReduced_artinRep_forgetStrand {n : ℕ} (S : Finset (Fin n)) (b : strandStab S)
    (x : ReducedFreeGroup n) :
    projReduced S (artinRep n b.val x) =
      artinRep S.card (forgetStrand S b) (projReduced S x) := by
  obtain ⟨a, ha⟩ := exists_lift_strandStab S b
  rw [show b = ⟨mk n a.val, mk_mem_strandStab_iff.mpr a.property⟩ from Subtype.ext ha.symm,
      forgetStrand_mk]
  induction x using ReducedFreeGroup.induction_on with | h w =>
  rw [artinRep_mk, artinRep_mk, braidToRFArtin_mk, projReduced_mk, projReduced_mk,
    braidToRFArtin_mk, TauCeti.BraidGroup.projFree_graffArtinRep_forgetStrand]

/-- Restricting the underlying permutation of `b ∈ strandStab S` along `S.orderEmbOfFin rfl`
equals the underlying permutation of `forgetStrand S b`. -/
theorem permHom_forgetStrand {n : ℕ} (S : Finset (Fin n)) (b : strandStab S) (k : Fin S.card) :
    S.orderEmbOfFin rfl (permHom S.card (forgetStrand S b) k) =
      permHom n b.val (S.orderEmbOfFin rfl k) := by
  obtain ⟨a, ha⟩ := exists_lift_strandStab S b
  rw [show b = ⟨mk n a.val, mk_mem_strandStab_iff.mpr a.property⟩ from Subtype.ext ha.symm,
    forgetStrand_mk, permHom_mk, permHom_mk]
  exact TauCeti.BraidGroup.permHom_forgetStrand S a k

/-- Homotopy strand deletion preserves purity: `forgetStrand S` maps `pureSubgroup n` into
`pureSubgroup S.card`. -/
theorem forgetStrand_mem_pureSubgroup {n : ℕ} (S : Finset (Fin n)) {b : HomotopyBraidGroup n}
    (hb : b ∈ pureSubgroup n) :
    forgetStrand S ⟨b, pureSubgroup_le_strandStab S hb⟩ ∈ pureSubgroup S.card := by
  rw [mem_pureSubgroup_iff]
  refine Equiv.Perm.ext fun k ↦ (S.orderEmbOfFin rfl).injective ?_
  rw [permHom_forgetStrand, mem_pureSubgroup_iff.mp hb, Equiv.Perm.one_apply, Equiv.Perm.one_apply]

/-- Non-vacuity witness on two strands: `sigma 0 ≠ 1` in `HomotopyBraidGroup 2`. -/
theorem sigma_zero_ne_one_two : sigma (n := 2) ⟨0, by decide⟩ ≠ 1 := fun h ↦ by
  have hp := congrArg (fun g : HomotopyBraidGroup 2 ↦ (permHom 2 g 0 : ℕ)) h
  simp [TauCeti.BraidGroup.val_transposition_apply] at hp

/-- Non-vacuity witness for pure homotopy braids: `sigma 0 ^ 2 ≠ 1` in `HomotopyBraidGroup 2`. -/
theorem sigma_zero_sq_ne_one_two : sigma (n := 2) ⟨0, by decide⟩ ^ 2 ≠ 1 := fun h ↦ by
  have hact := congrArg (fun g : HomotopyBraidGroup 2 ↦ artinRep 2 g (ReducedFreeGroup.of 0)) h
  rw [sigma_def, ← map_pow, artinRep_mk, braidToRFArtin_topSq_of 0 0, map_one,
    MulAut.one_apply] at hact
  rw [show (Fin.last 0).castSucc = (0 : Fin 2) by decide,
    show Fin.last 1 = (1 : Fin 2) by decide] at hact
  simp only [↓reduceIte] at hact
  exact ReducedFreeGroup.not_commute_of_two <| by
    have hm := congrArg (ReducedFreeGroup.of (1 : Fin 2) * ·) hact
    simpa [Commute, SemiconjBy, mul_assoc] using hm

/-- Non-vacuity witness on three strands: `HomotopyBraidGroup 3` is non-abelian
(`sigma 0` and `sigma 1` do not commute). -/
theorem not_commute_sigma_three :
    ¬ Commute (sigma (n := 3) ⟨0, by decide⟩) (sigma (n := 3) ⟨1, by decide⟩) := fun h ↦ by
  have hp := congrArg (fun g : HomotopyBraidGroup 3 ↦ (permHom 3 g 0 : ℕ)) h.eq
  simp [TauCeti.BraidGroup.val_transposition_apply] at hp

end StrandDeletion

end HomotopyBraidGroup
