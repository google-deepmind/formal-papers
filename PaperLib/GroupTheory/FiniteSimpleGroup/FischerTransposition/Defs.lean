/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Perm.ThreeTransposition.Basic
public import PaperLib.LinearAlgebra.BilinearForm.Transvection
public import PaperLib.LinearAlgebra.QuadraticForm.BinaryType
public import PaperLib.LinearAlgebra.SesquilinearForm.WittExtension
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Fischer.TwentyFour
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Fischer.TwentyThree
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Fischer.TwentyTwo
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic

import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Tactic.FinCases

/-!
# Canonical Carriers and Sharpness Witnesses for Fischer's 3-Transposition Classification

This module defines the concrete classical and sporadic 3-transposition carriers appearing in
Fischer's classification of finite 3-transposition groups with trivial center and simple derived
subgroup, together with local centralizer carriers, chain-lifting across single-transposition
centralizer quotients, and unconditional base-case and hypothesis-sharpness theorems under standard
Lean axioms.

## Main declarations

- `Group.Fi22Group`, `Group.fi22BaseTransposition`, `Group.fi22TranspositionSet`: concrete ATLAS
  presented carrier for $Fi_{22}$ and the conjugacy class of its class-`2A` generator.
- `Group.Fi23Group`, `Group.fi23BaseTransposition`, `Group.fi23TranspositionSet`: concrete Coxeter
  presented carrier for $Fi_{23}$ and its transposition conjugacy class.
- `Group.Fi24Group`, `Group.fi24BaseTransposition`, `Group.fi24TranspositionSet`: concrete
  Hall--Soicher presented carrier for $Fi_{24} = Fi_{24}' \cdot 2$ and its transposition class.
- `Group.not_exists_transpositionHom_fi23_to_fi24`: unconditional proof from the 63-letter relator
  of $Fi_{23}$ and `fi24ParityHom` that no group homomorphism `Fi23Group →* Fi24Group` maps
  `fi23TranspositionSet` into `fi24TranspositionSet`.
- `Group.transpositionCentralizerQuot`, `Group.transpositionCentralizerQuotSet`,
  `Group.exists_lift_chain_of_centralizerQuot`, `Group.generatedDoubleCentralizer`,
  `Group.generatedDoubleCentralizerSet`, `Group.doubleToSingleCentralizerQuot`: local centralizer
  3-transposition carriers and unconditional chain lifting.
- `Group.stdSymplecticFormZMod2`, `Group.stdSymplecticGroupZMod2`,
  `Group.stdSymplecticTransvectionSetZMod2`, `Group.SpecialUnitaryGroupF4`,
  `Group.specialUnitaryTransvectionSetF4`, `Group.ProjSpecialUnitaryGroupF4`,
  `Group.projSpecialUnitaryTransvectionSetF4`, `Group.IsLinearlyIndependentPSUChain`,
  `Group.orthTransvectionSetZMod2`, `Group.stdOrthPlusZMod3`, `Group.stdOrthMinusZMod3`,
  `Group.orthReflectionGenSetZMod3`, `Group.orthReflectionSubgroupZMod3`,
  `Group.ProjOrthGroupZMod3`, `Group.projOrthReflectionSetZMod3`: canonical classical projective
  3-transposition pairs.
- `Group.IsFischerClassicalOrSporadic`: disjunctive target predicate of Fischer's Theorem 2.1.1.
- `Group.isFischerClassicalOrSporadic_perm_three`,
  `Group.isFischerClassicalOrSporadic_perm_of_five_le`: unconditional standard-Lean-axioms cases of
  Fischer's classification for $\mathrm{Sym}(3)$ and $\mathrm{Sym}(n)$ ($n \ge 5$).
- `Group.not_isSimpleGroup_commutator_perm_four`,
  `Group.center_ne_bot_and_simple_commutator_perm_three_prod_two`: unconditional sharpness witnesses
  when either `IsSimpleGroup (commutator G)` or `Subgroup.center G = ⊥` is omitted.

## References

* Albert Gevorgyan, *Towards the standard Majorana representations of 3-transposition groups*,
  arXiv:2203.10801 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open PaperLib.Group

namespace Group

section SporadicCarriers

/-- Concrete presented group carrier for the first Fischer sporadic group $Fi_{22}$ (`M(22)`),
defined by the ATLAS presentation `TauCeti.Sporadic.fi22Presentation`. -/
abbrev Fi22Group : Type :=
  TauCeti.Sporadic.fi22Presentation.Group

/-- Distinguished ATLAS class-`2A` 3-transposition generator `a` (index `0`) in `Fi22Group`. -/
def fi22BaseTransposition : Fi22Group :=
  PresentedGroup.of ⟨0, by simp⟩

/-- Conjugacy class of `fi22BaseTransposition` in `Fi22Group`. -/
def fi22TranspositionSet : Set Fi22Group :=
  {g | ∃ x : Fi22Group, g = x * fi22BaseTransposition * x⁻¹}

@[simp]
theorem mem_fi22TranspositionSet_iff (g : Fi22Group) :
    g ∈ fi22TranspositionSet ↔ ∃ x : Fi22Group, g = x * fi22BaseTransposition * x⁻¹ :=
  Iff.rfl

theorem fi22BaseTransposition_mem : fi22BaseTransposition ∈ fi22TranspositionSet :=
  ⟨1, by simp⟩

theorem conj_mem_fi22TranspositionSet (g : Fi22Group) {d : Fi22Group}
    (hd : d ∈ fi22TranspositionSet) : g * d * g⁻¹ ∈ fi22TranspositionSet := by
  rcases hd with ⟨x, rfl⟩
  exact ⟨g * x, by group⟩

/-- Concrete presented group carrier for the second Fischer sporadic group $Fi_{23}$ (`M(23)`),
defined by the Praeger--Soicher Coxeter-extended presentation `TauCeti.Sporadic.fi23Presentation`.
-/
abbrev Fi23Group : Type :=
  TauCeti.Sporadic.fi23Presentation.Group

/-- Distinguished 3-transposition generator `a` (index `0`) in `Fi23Group`. -/
def fi23BaseTransposition : Fi23Group :=
  PresentedGroup.of ⟨0, by simp [TauCeti.Sporadic.fi23Presentation_generatorCount]⟩

/-- Conjugacy class of `fi23BaseTransposition` in `Fi23Group`. -/
def fi23TranspositionSet : Set Fi23Group :=
  {g | ∃ x : Fi23Group, g = x * fi23BaseTransposition * x⁻¹}

@[simp]
theorem mem_fi23TranspositionSet_iff (g : Fi23Group) :
    g ∈ fi23TranspositionSet ↔ ∃ x : Fi23Group, g = x * fi23BaseTransposition * x⁻¹ :=
  Iff.rfl

theorem fi23BaseTransposition_mem : fi23BaseTransposition ∈ fi23TranspositionSet :=
  ⟨1, by simp⟩

theorem conj_mem_fi23TranspositionSet (g : Fi23Group) {d : Fi23Group}
    (hd : d ∈ fi23TranspositionSet) : g * d * g⁻¹ ∈ fi23TranspositionSet := by
  rcases hd with ⟨x, rfl⟩
  exact ⟨g * x, by group⟩

/-- Concrete presented group carrier for the third Fischer 3-transposition group
$Fi_{24} = Fi_{24}' \cdot 2$ (`M(24)`), defined by Hall--Soicher's presentation
`TauCeti.Sporadic.Fi24AutomorphismGroup`. -/
abbrev Fi24Group : Type :=
  TauCeti.Sporadic.Fi24AutomorphismGroup

/-- Distinguished 3-transposition generator `a` (index `0`) in `Fi24Group`. -/
def fi24BaseTransposition : Fi24Group :=
  PresentedGroup.of 0

/-- Conjugacy class of `fi24BaseTransposition` in `Fi24Group`. -/
def fi24TranspositionSet : Set Fi24Group :=
  {g | ∃ x : Fi24Group, g = x * fi24BaseTransposition * x⁻¹}

@[simp]
theorem mem_fi24TranspositionSet_iff (g : Fi24Group) :
    g ∈ fi24TranspositionSet ↔ ∃ x : Fi24Group, g = x * fi24BaseTransposition * x⁻¹ :=
  Iff.rfl

theorem fi24BaseTransposition_mem : fi24BaseTransposition ∈ fi24TranspositionSet :=
  ⟨1, by simp⟩

theorem conj_mem_fi24TranspositionSet (g : Fi24Group) {d : Fi24Group}
    (hd : d ∈ fi24TranspositionSet) : g * d * g⁻¹ ∈ fi24TranspositionSet := by
  rcases hd with ⟨x, rfl⟩
  exact ⟨g * x, by group⟩

theorem fi24BaseTransposition_mul_self :
    fi24BaseTransposition * fi24BaseTransposition = 1 :=
  TauCeti.Sporadic.fi24AutomorphismGroup_of_mul_of_self 0

theorem fi24ParityHom_eq_of_mem_fi24TranspositionSet {d : Fi24Group}
    (hd : d ∈ fi24TranspositionSet) :
    TauCeti.Sporadic.fi24ParityHom d = Multiplicative.ofAdd (1 : ZMod 2) := by
  rcases hd with ⟨x, rfl⟩
  rw [map_mul, map_mul, map_inv, CommGroup.mul_comm (TauCeti.Sporadic.fi24ParityHom x),
    mul_assoc, mul_inv_cancel, mul_one]
  exact TauCeti.Sporadic.fi24ParityHom_of 0

/-- The derived subgroup `commutator Fi24Group` (`Fi₂₄'`) is a proper normal subgroup of
`Fi24Group` (`Fi₂₄'·2`), witnessed unconditionally via `fi24ParityHom`. -/
theorem commutator_fi24Group_ne_top : commutator Fi24Group ≠ ⊤ := by
  rw [TauCeti.Sporadic.commutator_fi24AutomorphismGroup_eq_ker_fi24ParityHom]
  intro htop
  have hmem : fi24BaseTransposition ∈ TauCeti.Sporadic.fi24ParityHom.ker :=
    htop ▸ Subgroup.mem_top _
  rw [MonoidHom.mem_ker, fi24ParityHom_eq_of_mem_fi24TranspositionSet fi24BaseTransposition_mem]
    at hmem
  exact absurd (Multiplicative.ofAdd.injective hmem) (by decide)

private lemma mul_zmod2_self (z : Multiplicative (ZMod 2)) : z * z = 1 :=
  Multiplicative.toAdd.injective (by rw [toAdd_mul, toAdd_one, CharTwo.add_self_eq_zero])

/-- Every homomorphism from `Fi23Group` to `Multiplicative (ZMod 2)` is trivial, proved directly
from the connected order-3 Coxeter diagram and the odd-length (`63`-letter) relator
`(a b c d e f h)^9 = 1` of `fi23Presentation`. -/
theorem hom_fi23Group_zmod2_eq_one (ψ : Fi23Group →* Multiplicative (ZMod 2)) :
    ψ = 1 := by
  let f := (TauCeti.Sporadic.fi23Presentation.homEquiv ψ).val
  have hf := (TauCeti.Sporadic.fi23Presentation.homEquiv ψ).property
  have hlen : TauCeti.Sporadic.fi23Presentation.generatorCount = 10 :=
    TauCeti.Sporadic.fi23Presentation_generatorCount
  let idx (k : ℕ) (hk : k < 10) : Fin TauCeti.Sporadic.fi23Presentation.generatorCount :=
    ⟨k, hlen.symm ▸ hk⟩
  have hrel (t : TauCeti.Relator (Fin TauCeti.Sporadic.fi23Presentation.generatorCount))
      (ht : t ∈ TauCeti.Sporadic.fi23Presentation.transcribed) :
      FreeGroup.lift f t.toFreeGroup = 1 := hf t ht
  have hedge (u v : ℕ) (hu : u < 10) (hv : v < 10)
      (hmem : (TauCeti.Relator.gen (idx u hu) |>.mul (.gen (idx v hv))).pow 3 ∈
        TauCeti.Sporadic.fi23Presentation.transcribed) :
      f (idx u hu) = f (idx v hv) := by
    have h1 := hrel _ hmem
    simp only [TauCeti.Relator.toFreeGroup_pow, TauCeti.Relator.toFreeGroup_mul,
      TauCeti.Relator.toFreeGroup_gen, map_pow, map_mul, FreeGroup.lift_apply_of] at h1
    have hsq : (f (idx u hu) * f (idx v hv)) ^ 2 = 1 := by
      rw [sq]; exact mul_zmod2_self _
    rw [pow_succ _ 2, hsq, one_mul] at h1
    calc f (idx u hu) = f (idx u hu) * (f (idx v hv) * f (idx v hv)) := by
          rw [mul_zmod2_self, mul_one]
      _ = (f (idx u hu) * f (idx v hv)) * f (idx v hv) := by rw [mul_assoc]
      _ = f (idx v hv) := by rw [h1, one_mul]
  have htr := TauCeti.Sporadic.fi23Presentation_transcribed
  have h01 := hedge 0 1 (by omega) (by omega) (by rw [htr]; simp [idx])
  have h12 := hedge 1 2 (by omega) (by omega) (by rw [htr]; simp [idx])
  have h23 := hedge 2 3 (by omega) (by omega) (by rw [htr]; simp [idx])
  have h34 := hedge 3 4 (by omega) (by omega) (by rw [htr]; simp [idx])
  have h45 := hedge 4 5 (by omega) (by omega) (by rw [htr]; simp [idx])
  have h56 := hedge 5 6 (by omega) (by omega) (by rw [htr]; simp [idx])
  have h69 := hedge 6 9 (by omega) (by omega) (by rw [htr]; simp [idx])
  have h37 := hedge 3 7 (by omega) (by omega) (by rw [htr]; simp [idx])
  have h78 := hedge 7 8 (by omega) (by omega) (by rw [htr]; simp [idx])
  let w63 := ((((((TauCeti.Relator.gen (idx 0 (by omega))).mul
    (.gen (idx 1 (by omega)))).mul (.gen (idx 2 (by omega)))).mul
    (.gen (idx 3 (by omega)))).mul (.gen (idx 4 (by omega)))).mul
    (.gen (idx 5 (by omega)))).mul (.gen (idx 7 (by omega)))
  have hw63 : w63.pow 9 ∈ TauCeti.Sporadic.fi23Presentation.transcribed := by
    rw [htr]; simp [w63, idx]
  have h9 := hrel _ hw63
  simp only [w63, TauCeti.Relator.toFreeGroup_pow, TauCeti.Relator.toFreeGroup_mul,
    TauCeti.Relator.toFreeGroup_gen, map_pow, map_mul, FreeGroup.lift_apply_of] at h9
  rw [← h01, ← h01.trans h12, ← h01.trans (h12.trans h23),
    ← h01.trans (h12.trans (h23.trans h34)),
    ← h01.trans (h12.trans (h23.trans (h34.trans h45))),
    ← h01.trans (h12.trans (h23.trans h37))] at h9
  have h7eq : f (idx 0 (by omega)) * f (idx 0 (by omega)) * f (idx 0 (by omega)) *
      f (idx 0 (by omega)) * f (idx 0 (by omega)) *
      f (idx 0 (by omega)) * f (idx 0 (by omega)) = f (idx 0 (by omega)) := by
    simp only [mul_zmod2_self, one_mul]
  rw [h7eq] at h9
  have h9eq : f (idx 0 (by omega)) ^ 9 = f (idx 0 (by omega)) := by
    have hsq : f (idx 0 (by omega)) ^ 2 = 1 := by rw [sq]; exact mul_zmod2_self _
    calc f (idx 0 (by omega)) ^ 9
        = (f (idx 0 (by omega)) ^ 2) ^ 4 * f (idx 0 (by omega)) := by
            rw [← pow_mul, ← pow_succ]
      _ = f (idx 0 (by omega)) := by rw [hsq, one_pow, one_mul]
  rw [h9eq] at h9
  have hall : ∀ k : Fin 10, f (idx k.val k.isLt) = 1 := fun k ↦ by
    fin_cases k
    · exact h9
    · exact h01.symm.trans h9
    · exact h12.symm.trans (h01.symm.trans h9)
    · exact h23.symm.trans (h12.symm.trans (h01.symm.trans h9))
    · exact h34.symm.trans (h23.symm.trans (h12.symm.trans (h01.symm.trans h9)))
    · exact h45.symm.trans (h34.symm.trans (h23.symm.trans (h12.symm.trans (h01.symm.trans h9))))
    · exact h56.symm.trans (h45.symm.trans (h34.symm.trans (h23.symm.trans
        (h12.symm.trans (h01.symm.trans h9)))))
    · exact h37.symm.trans (h23.symm.trans (h12.symm.trans (h01.symm.trans h9)))
    · exact h78.symm.trans (h37.symm.trans (h23.symm.trans (h12.symm.trans (h01.symm.trans h9))))
    · exact h69.symm.trans (h56.symm.trans (h45.symm.trans (h34.symm.trans
        (h23.symm.trans (h12.symm.trans (h01.symm.trans h9))))))
  refine TauCeti.Sporadic.fi23Presentation.homEquiv.injective (Subtype.ext ?_)
  ext i
  rw [TauCeti.Sporadic.fi23Presentation.homEquiv_apply 1]
  change f i = 1
  have hi : i = idx (Fin.cast hlen i).val (Fin.cast hlen i).isLt := by ext; rfl
  rw [hi]; exact hall _

/-- **No 3-transposition homomorphism `Fi23Group →* Fi24Group` exists**: every transposition in
`Fi24Group` has odd parity (`1 ∈ ZMod 2`) under `fi24ParityHom`, whereas every homomorphism
`Fi23Group →* Multiplicative (ZMod 2)` is trivial. -/
theorem not_exists_transpositionHom_fi23_to_fi24 :
    ¬ ∃ φ : Fi23Group →* Fi24Group,
      ∀ d ∈ fi23TranspositionSet, φ d ∈ fi24TranspositionSet := by
  rintro ⟨φ, hφ⟩
  have h1 : TauCeti.Sporadic.fi24ParityHom.comp φ = 1 :=
    hom_fi23Group_zmod2_eq_one _
  have heval := DFunLike.congr_fun h1 fi23BaseTransposition
  simp only [MonoidHom.comp_apply, MonoidHom.one_apply] at heval
  rw [fi24ParityHom_eq_of_mem_fi24TranspositionSet (hφ _ fi23BaseTransposition_mem)] at heval
  exact absurd (Multiplicative.ofAdd.injective heval) (by decide)

end SporadicCarriers

section CentralizerCarriers

/-- Quotient `C_G(d) ⧸ ⟨d⟩` of the centralizer of a single element `d : G` by the cyclic central
subgroup generated by `d`. -/
abbrev transpositionCentralizerQuot (G : Type*) [Group G] (d : G) : Type _ :=
  Subgroup.centralizer ({d} : Set G) ⧸
    Subgroup.zpowers
      (⟨d, Subgroup.mem_centralizer_iff.mpr fun _ hy ↦ by subst hy; rfl⟩ :
        Subgroup.centralizer ({d} : Set G))

/-- Distinguished non-identity transposition cosets `(mk '' (D ∩ C_G(d))) \ {1}` in
`transpositionCentralizerQuot G d`. -/
def transpositionCentralizerQuotSet {G : Type*} [Group G] (D : Set G) (d : G) :
    Set (transpositionCentralizerQuot G d) :=
  (QuotientGroup.mk'
      (Subgroup.zpowers
        (⟨d, Subgroup.mem_centralizer_iff.mpr fun _ hy ↦ by subst hy; rfl⟩ :
          Subgroup.centralizer ({d} : Set G))) ''
    {x : Subgroup.centralizer ({d} : Set G) | (x : G) ∈ D}) \ {1}

/-- **Unconditional chain-lifting from `C_G(l) ⧸ ⟨l⟩` to `G`**: in any 3-transposition group
`(G, D)` and for any `l ∈ D`, every transposition chain of length `m` in
`(transpositionCentralizerQuot G l, transpositionCentralizerQuotSet D l)` lifts to a transposition
chain of length `m` in `(G, D)` all of whose entries commute with `l` and are distinct from `l`. -/
theorem exists_lift_chain_of_centralizerQuot {G : Type*} [Group G] {D : Set G}
    (hG : IsThreeTranspositionGroup G D) {l : G} (hl : l ∈ D) {m : ℕ}
    {cQuot : Fin m → transpositionCentralizerQuot G l}
    (hc : IsTranspositionChain (transpositionCentralizerQuotSet D l) cQuot) :
    ∃ (c : Fin m → G) (hl_comm : ∀ i, Commute l (c i)),
      IsTranspositionChain D c ∧ (∀ i, c i ≠ l) ∧
      ∀ i, QuotientGroup.mk' _ ⟨c i, Subgroup.mem_centralizer_iff.mpr fun _ hy ↦ by
        subst hy; exact hl_comm i⟩ = cQuot i := by
  classical
  set C := Subgroup.centralizer ({l} : Set G)
  set l₀ : C := ⟨l, Subgroup.mem_centralizer_iff.mpr fun _ hy ↦ by subst hy; rfl⟩
  have hl0_sq : l₀ ^ 2 = 1 := Subtype.ext (hG.sq_eq_one hl)
  have hZ_mem : ∀ x : C, x ∈ Subgroup.zpowers l₀ ↔ x = 1 ∨ x = l₀ := fun x ↦ by
    rw [Subgroup.mem_zpowers_iff]
    refine ⟨fun ⟨n, hn⟩ ↦ ?_, ?_⟩
    · subst hn
      have hpow : l₀ ^ n = l₀ ^ (n % 2) := by
        calc l₀ ^ n = l₀ ^ (2 * (n / 2) + n % 2) := by rw [Int.mul_ediv_add_emod]
          _ = (l₀ ^ 2) ^ (n / 2) * l₀ ^ (n % 2) := by rw [zpow_add, zpow_mul, zpow_ofNat]
          _ = l₀ ^ (n % 2) := by rw [hl0_sq, one_zpow, one_mul]
      rcases Int.emod_two_eq n with h0 | h1
      · left; rw [hpow, h0, zpow_zero]
      · right; rw [hpow, h1, zpow_one]
    · rintro (rfl | rfl); exacts [⟨0, zpow_zero _⟩, ⟨1, zpow_one _⟩]
  have hex : ∀ i : Fin m, ∃ x : C, (x : G) ∈ D ∧
      QuotientGroup.mk' (Subgroup.zpowers l₀) x = cQuot i ∧ (x : G) ≠ l := fun i ↦ by
    obtain ⟨⟨x, hxD, hmk⟩, hne1⟩ := hc.1 i
    refine ⟨x, hxD, hmk, fun hxl ↦ hne1 ?_⟩
    rw [Set.mem_singleton_iff, ← hmk]
    change QuotientGroup.mk x = (1 : transpositionCentralizerQuot G l)
    rw [QuotientGroup.eq_one_iff, hZ_mem]
    exact Or.inr (Subtype.ext hxl)
  choose x hxD hxmk hxne using hex
  refine ⟨fun i ↦ (x i : G), fun i ↦ Subgroup.mem_centralizer_iff.mp (x i).property l rfl,
    ⟨fun i ↦ hxD i, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩, hxne, fun i ↦ ?_⟩
  · exact hc.2.1 (by rw [← hxmk i, ← hxmk j, Subtype.ext hij])
  · constructor
    · intro hcomm
      have hcommC : Commute (x i) (x j) := Subtype.ext hcomm.eq
      exact (hc.2.2 i j hij).mp (by
        rw [← hxmk i, ← hxmk j]
        exact hcommC.map (QuotientGroup.mk' (Subgroup.zpowers l₀)))
    · intro hnonadj
      have hcommQ : Commute (cQuot i) (cQuot j) := (hc.2.2 i j hij).mpr hnonadj
      rw [← hxmk i, ← hxmk j] at hcommQ
      by_contra hnc
      have ho3 := (hG.orderOf_mul_eq_three_iff (hxD i) (hxD j)).mpr hnc
      have hsq_q : (QuotientGroup.mk' (Subgroup.zpowers l₀) (x i) *
          QuotientGroup.mk' (Subgroup.zpowers l₀) (x j)) ^ 2 = 1 := by
        have hxi2 : (QuotientGroup.mk' (Subgroup.zpowers l₀) (x i)) ^ 2 = 1 := by
          rw [← map_pow, show x i ^ 2 = 1 from Subtype.ext (hG.sq_eq_one (hxD i)), map_one]
        have hxj2 : (QuotientGroup.mk' (Subgroup.zpowers l₀) (x j)) ^ 2 = 1 := by
          rw [← map_pow, show x j ^ 2 = 1 from Subtype.ext (hG.sq_eq_one (hxD j)), map_one]
        rw [hcommQ.mul_pow 2, hxi2, hxj2, mul_one]
      have hmemZ : (x i * x j) ^ 2 ∈ Subgroup.zpowers l₀ :=
        (QuotientGroup.eq_one_iff _).mp (by
          change QuotientGroup.mk' (Subgroup.zpowers l₀) ((x i * x j) ^ 2) = 1
          rw [map_pow, map_mul]; exact hsq_q)
      have hpow4 : ((x i : G) * (x j : G)) ^ 4 = 1 := by
        have hz4 : ((x i * x j) ^ 2) ^ 2 = 1 := by
          rcases (hZ_mem _).mp hmemZ with h1 | hl0'
          · rw [h1, one_pow]
          · rw [hl0', hl0_sq]
        simpa [← pow_mul] using congrArg Subtype.val hz4
      have hdvd : 3 ∣ 4 := ho3 ▸ orderOf_dvd_of_pow_eq_one hpow4
      omega
  · exact hxmk i

/-- Subgroup `G_{d₁, d₂} = Subgroup.closure (D ∩ C_G({d₁, d₂}))` generated by all transpositions
commuting with both `d₁` and `d₂`. -/
def generatedDoubleCentralizer (G : Type*) [Group G] (D : Set G) (d₁ d₂ : G) : Subgroup G :=
  Subgroup.closure {x : G | x ∈ D ∧ x ∈ Subgroup.centralizer ({d₁, d₂} : Set G)}

theorem generatedDoubleCentralizer_def (G : Type*) [Group G] (D : Set G) (d₁ d₂ : G) :
    generatedDoubleCentralizer G D d₁ d₂ =
      Subgroup.closure {x : G | x ∈ D ∧ x ∈ Subgroup.centralizer ({d₁, d₂} : Set G)} :=
  rfl

/-- Distinguished transposition set `{g : generatedDoubleCentralizer G D d₁ d₂ | (g : G) ∈ D}`. -/
def generatedDoubleCentralizerSet {G : Type*} [Group G] (D : Set G) (d₁ d₂ : G) :
    Set (generatedDoubleCentralizer G D d₁ d₂) :=
  {g | (g : G) ∈ D}

@[simp]
theorem mem_generatedDoubleCentralizerSet_iff {G : Type*} [Group G] (D : Set G) (d₁ d₂ : G)
    (g : generatedDoubleCentralizer G D d₁ d₂) :
    g ∈ generatedDoubleCentralizerSet D d₁ d₂ ↔ (g : G) ∈ D :=
  Iff.rfl

/-- Every element of `generatedDoubleCentralizer G D d₁ d₂` lies in `C_G({d₁, d₂})`. -/
theorem generatedDoubleCentralizer_le_centralizer {G : Type*} [Group G] (D : Set G) (d₁ d₂ : G) :
    generatedDoubleCentralizer G D d₁ d₂ ≤ Subgroup.centralizer ({d₁, d₂} : Set G) :=
  (Subgroup.closure_le _).mpr fun _ hx ↦ hx.2

/-- Canonical homomorphism
`generatedDoubleCentralizer G D d₁ d₂ →* transpositionCentralizerQuot G d₁`
mapping a transposition commuting with `{d₁, d₂}` to its coset in `C_G(d₁) ⧸ ⟨d₁⟩`. -/
def doubleToSingleCentralizerQuot {G : Type*} [Group G] (D : Set G) (d₁ d₂ : G) :
    generatedDoubleCentralizer G D d₁ d₂ →* transpositionCentralizerQuot G d₁ :=
  (QuotientGroup.mk' _).comp
    { toFun := fun g ↦ ⟨(g : G), Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
        rw [Set.mem_singleton_iff] at hy; subst y
        exact Subgroup.mem_centralizer_iff.mp
          (generatedDoubleCentralizer_le_centralizer D d₁ d₂ g.property) d₁ (Or.inl rfl)⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }

/-- Restriction of a length-`k + 3` transposition chain `c` in `(G, D)` to a length-`k`
transposition chain in `generatedDoubleCentralizer G D (c 0) (c 1)` on indices `3, ..., k + 2`. -/
theorem isTranspositionChain_generatedDoubleCentralizer {G : Type*} [Group G] {D : Set G}
    {k : ℕ} {c : Fin (k + 3) → G} (hc : IsTranspositionChain D c) :
    IsTranspositionChain (generatedDoubleCentralizerSet D (c 0) (c 1))
      (fun i : Fin k ↦ ⟨c ⟨i.val + 3, by omega⟩, Subgroup.subset_closure ⟨hc.1 _,
        Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
          rcases hy with rfl | rfl
          · exact ((hc.2.2 _ _ (by simp)).mpr (by simp)).eq
          · exact ((hc.2.2 _ _ (by simp)).mpr (by simp)).eq⟩⟩) := by
  refine ⟨fun i ↦ hc.1 _, fun i j h ↦ ?_, fun i j hij ↦ ?_⟩
  · have := hc.2.1 (congrArg Subtype.val h)
    simp only [Fin.ext_iff] at this
    exact Fin.ext (by omega)
  · have hne : (⟨i.val + 3, by omega⟩ : Fin (k + 3)) ≠ ⟨j.val + 3, by omega⟩ := by
      simp only [ne_eq, Fin.ext_iff]; exact fun h ↦ hij (Fin.ext (by omega))
    have hiff := hc.2.2 _ _ hne; simp only at hiff
    exact ⟨fun hcomm ↦ by
        have := hiff.mp (hcomm.map (generatedDoubleCentralizer G D (c 0) (c 1)).subtype); omega,
      fun hnonadj ↦ Subtype.ext (hiff.mpr (by omega)).eq⟩

/-- For non-commuting `d₁, d₂ ∈ D`, `doubleToSingleCentralizerQuot D d₁ d₂` preserves transposition
chains injectively from `generatedDoubleCentralizer G D d₁ d₂` into
`transpositionCentralizerQuot G d₁`. -/
theorem isTranspositionChain_doubleToSingleCentralizerQuot {G : Type*} [Group G] {D : Set G}
    (hG : IsThreeTranspositionGroup G D) {d₁ d₂ : G} (hd₁ : d₁ ∈ D)
    (hnc : ¬ Commute d₁ d₂) {m : ℕ}
    {c : Fin m → generatedDoubleCentralizer G D d₁ d₂}
    (hc : IsTranspositionChain (generatedDoubleCentralizerSet D d₁ d₂) c) :
    IsTranspositionChain (transpositionCentralizerQuotSet D d₁)
      (fun i ↦ doubleToSingleCentralizerQuot D d₁ d₂ (c i)) := by
  set C := Subgroup.centralizer ({d₁} : Set G)
  set d₁C : C := ⟨d₁, Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
    rw [Set.mem_singleton_iff] at hy; subst y; rfl⟩
  have hd1_sq : d₁C ^ 2 = 1 := Subtype.ext (hG.sq_eq_one hd₁)
  have hZ_mem : ∀ x : C, x ∈ Subgroup.zpowers d₁C ↔ x = 1 ∨ x = d₁C := fun x ↦ by
    rw [Subgroup.mem_zpowers_iff]
    refine ⟨fun ⟨n, hn⟩ ↦ ?_, ?_⟩
    · subst hn
      have hpow : d₁C ^ n = d₁C ^ (n % 2) := by
        calc d₁C ^ n = d₁C ^ (2 * (n / 2) + n % 2) := by rw [Int.mul_ediv_add_emod]
          _ = (d₁C ^ 2) ^ (n / 2) * d₁C ^ (n % 2) := by rw [zpow_add, zpow_mul, zpow_ofNat]
          _ = d₁C ^ (n % 2) := by rw [hd1_sq, one_zpow, one_mul]
      rcases Int.emod_two_eq n with h0 | h1
      · left; rw [hpow, h0, zpow_zero]
      · right; rw [hpow, h1, zpow_one]
    · rintro (rfl | rfl); exacts [⟨0, zpow_zero _⟩, ⟨1, zpow_one _⟩]
  have hcomm_d2 : ∀ i : Fin m, Commute d₂ (c i : G) := fun i ↦
    Subgroup.mem_centralizer_iff.mp
      (generatedDoubleCentralizer_le_centralizer D d₁ d₂ (c i).property) d₂ (Or.inr rfl)
  let cC (i : Fin m) : C := ⟨(c i : G), Subgroup.mem_centralizer_iff.mpr fun y hy ↦ by
    rw [Set.mem_singleton_iff] at hy; subst y
    exact Subgroup.mem_centralizer_iff.mp
      (generatedDoubleCentralizer_le_centralizer D d₁ d₂ (c i).property) d₁ (Or.inl rfl)⟩
  have hmap_eq : ∀ i : Fin m,
      doubleToSingleCentralizerQuot D d₁ d₂ (c i) =
        QuotientGroup.mk' (Subgroup.zpowers d₁C) (cC i) := fun _ ↦ rfl
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · refine ⟨⟨cC i, hc.1 i, (hmap_eq i).symm⟩, fun h1 ↦ ?_⟩
    dsimp only at h1
    rw [Set.mem_singleton_iff, hmap_eq i] at h1
    change QuotientGroup.mk (cC i) = 1 at h1
    rw [QuotientGroup.eq_one_iff, hZ_mem] at h1
    rcases h1 with h1' | hd1'
    · exact hG.ne_one (hc.1 i) (congrArg Subtype.val h1')
    · have hc_eq : (c i : G) = d₁ := congrArg Subtype.val hd1'
      exact hnc (hc_eq ▸ (hcomm_d2 i).symm)
  · dsimp only at hij
    rw [hmap_eq i, hmap_eq j] at hij
    change QuotientGroup.mk (cC i) = QuotientGroup.mk (cC j) at hij
    have hmem : (cC i)⁻¹ * cC j ∈ Subgroup.zpowers d₁C :=
      QuotientGroup.eq.mp hij
    rw [hZ_mem] at hmem
    rcases hmem with h1 | hd1'
    · apply hc.2.1; apply Subtype.ext
      simpa [cC, inv_mul_eq_one] using congrArg Subtype.val h1
    · exfalso
      have hprod : (c i : G) * (c j : G) = d₁ := by
        simpa [cC, hG.inv_eq_self (hc.1 i)] using congrArg Subtype.val hd1'
      exact hnc (hprod ▸ ((hcomm_d2 i).symm.mul_left (hcomm_d2 j).symm))
  · constructor
    · intro hcommQ
      by_contra hbad
      have hnc_ij : ¬ Commute (c i : G) (c j : G) := fun hcommG ↦
        hbad ((hc.2.2 i j hij).mp (Subtype.ext hcommG.eq))
      have ho3 := (hG.orderOf_mul_eq_three_iff (hc.1 i) (hc.1 j)).mpr hnc_ij
      have hsq_q : (doubleToSingleCentralizerQuot D d₁ d₂ (c i) *
          doubleToSingleCentralizerQuot D d₁ d₂ (c j)) ^ 2 = 1 := by
        have hsq_c : ∀ k : Fin m,
            (doubleToSingleCentralizerQuot D d₁ d₂ (c k)) ^ 2 = 1 := fun k ↦ by
          rw [← map_pow, show c k ^ 2 = 1 from Subtype.ext (hG.sq_eq_one (hc.1 k)), map_one]
        rw [hcommQ.mul_pow 2, hsq_c i, hsq_c j, mul_one]
      have hmemZ : (cC i * cC j) ^ 2 ∈ Subgroup.zpowers d₁C :=
        (QuotientGroup.eq_one_iff _).mp (by
          change QuotientGroup.mk' (Subgroup.zpowers d₁C) ((cC i * cC j) ^ 2) = 1
          rw [map_pow, map_mul, ← hmap_eq i, ← hmap_eq j]; exact hsq_q)
      have hpow4 : ((c i : G) * (c j : G)) ^ 4 = 1 := by
        have hz4 : ((cC i * cC j) ^ 2) ^ 2 = 1 := by
          rcases (hZ_mem _).mp hmemZ with h1 | hd1'
          · rw [h1, one_pow]
          · rw [hd1', hd1_sq]
        simpa [cC, ← pow_mul] using congrArg Subtype.val hz4
      have hdvd : 3 ∣ 4 := ho3 ▸ orderOf_dvd_of_pow_eq_one hpow4
      omega
    · intro hnonadj
      exact ((hc.2.2 i j hij).mpr hnonadj).map (doubleToSingleCentralizerQuot D d₁ d₂)

end CentralizerCarriers

section ClassicalCarriers

private lemma fact_prime_two_defs : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
attribute [local instance] fact_prime_two_defs

/-- Standard symplectic partner involution `2r ↔ 2r + 1` on `Fin (2 * m)`. -/
def stdSymplecticPartner {m : ℕ} (i : Fin (2 * m)) : Fin (2 * m) :=
  ⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1, by split_ifs <;> omega⟩

theorem stdSymplecticPartner_val {m : ℕ} (i : Fin (2 * m)) :
    (stdSymplecticPartner i).val = if i.val % 2 = 0 then i.val + 1 else i.val - 1 :=
  rfl

@[simp]
theorem stdSymplecticPartner_involutive {m : ℕ} (i : Fin (2 * m)) :
    stdSymplecticPartner (stdSymplecticPartner i) = i := by
  ext; dsimp [stdSymplecticPartner]; split_ifs <;> omega

/-- Standard nondegenerate alternating bilinear form on `Fin (2 * m) → ZMod 2`. -/
def stdSymplecticFormZMod2 (m : ℕ) : LinearMap.BilinForm (ZMod 2) (Fin (2 * m) → ZMod 2) :=
  LinearMap.mk₂ (ZMod 2) (fun x y ↦ ∑ i : Fin (2 * m), x i * y (stdSymplecticPartner i))
    (fun _ _ _ ↦ by simp [add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [smul_eq_mul, mul_assoc, Finset.mul_sum])
    (fun _ _ _ ↦ by simp [mul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [smul_eq_mul, mul_left_comm, Finset.mul_sum])

@[simp]
theorem stdSymplecticFormZMod2_apply (m : ℕ) (x y : Fin (2 * m) → ZMod 2) :
    stdSymplecticFormZMod2 m x y = ∑ i : Fin (2 * m), x i * y (stdSymplecticPartner i) :=
  rfl

/-- `stdSymplecticFormZMod2 m` is alternating. -/
theorem isAlt_stdSymplecticFormZMod2 (m : ℕ) : (stdSymplecticFormZMod2 m).IsAlt := by
  intro x; rw [stdSymplecticFormZMod2_apply]
  let e : Fin (2 * m) ≃ Fin (2 * m) :=
    { toFun := stdSymplecticPartner, invFun := stdSymplecticPartner
      left_inv := stdSymplecticPartner_involutive, right_inv := stdSymplecticPartner_involutive }
  let evenTerm : Fin (2 * m) → ZMod 2 := fun i ↦
    if i.val % 2 = 0 then x i * x (stdSymplecticPartner i) else 0
  have hpair (i : Fin (2 * m)) :
      evenTerm i + evenTerm (stdSymplecticPartner i) = x i * x (stdSymplecticPartner i) := by
    by_cases hi : i.val % 2 = 0
    · have hp : (stdSymplecticPartner i).val % 2 ≠ 0 := by
        dsimp [stdSymplecticPartner]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]; omega
      simp [evenTerm, hi, hp]
    · have hp : (stdSymplecticPartner i).val % 2 = 0 := by
        dsimp [stdSymplecticPartner]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]; omega
      simp [evenTerm, hi, hp, stdSymplecticPartner_involutive, mul_comm]
  have hsum_eq : ∑ i : Fin (2 * m), x i * x (stdSymplecticPartner i) =
      (∑ i : Fin (2 * m), evenTerm i) + (∑ i : Fin (2 * m), evenTerm (e i)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ (hpair i).symm
  rw [hsum_eq, e.sum_comp evenTerm]; exact CharTwo.add_self_eq_zero _

/-- Symplectic group $Sp_{2m}(2)$ on `Fin (2 * m) → ZMod 2`. -/
abbrev stdSymplecticGroupZMod2 (m : ℕ) : Type :=
  (stdSymplecticFormZMod2 m).isometryGroup

/-- Set of nontrivial symplectic transvections in `stdSymplecticGroupZMod2 m`. -/
def stdSymplecticTransvectionSetZMod2 (m : ℕ) : Set (stdSymplecticGroupZMod2 m) :=
  {g | ∃ v : Fin (2 * m) → ZMod 2, v ≠ 0 ∧
    (g : (Fin (2 * m) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * m) → ZMod 2)) =
      (isAlt_stdSymplecticFormZMod2 m).symplecticTransvection v 1}

@[simp]
theorem mem_stdSymplecticTransvectionSetZMod2_iff (m : ℕ) (g : stdSymplecticGroupZMod2 m) :
    g ∈ stdSymplecticTransvectionSetZMod2 m ↔
      ∃ v : Fin (2 * m) → ZMod 2, v ≠ 0 ∧
        (g : (Fin (2 * m) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * m) → ZMod 2)) =
          (isAlt_stdSymplecticFormZMod2 m).symplecticTransvection v 1 :=
  Iff.rfl

/-- Special unitary group $SU_n(2)$ of `LinearMap.stdHermitianFormF4 n` over $\mathbb{F}_4$. -/
noncomputable abbrev SpecialUnitaryGroupF4 (n : ℕ) : Type :=
  (LinearMap.stdHermitianFormF4 n).specialSesqIsometryGroup

/-- Set of nontrivial singular unitary transvections in `SpecialUnitaryGroupF4 n`. -/
noncomputable def specialUnitaryTransvectionSetF4 (n : ℕ) : Set (SpecialUnitaryGroupF4 n) :=
  {g | ∃ (v : Fin n → GaloisField 2 2) (hv : LinearMap.stdHermitianFormF4 n v v = 0),
    v ≠ 0 ∧ (g : (Fin n → GaloisField 2 2) ≃ₗ[GaloisField 2 2] (Fin n → GaloisField 2 2)) =
      LinearMap.unitaryTransvection (LinearMap.stdHermitianFormF4 n) v 1 hv}

@[simp]
theorem mem_specialUnitaryTransvectionSetF4_iff (n : ℕ) (g : SpecialUnitaryGroupF4 n) :
    g ∈ specialUnitaryTransvectionSetF4 n ↔
      ∃ (v : Fin n → GaloisField 2 2) (hv : LinearMap.stdHermitianFormF4 n v v = 0),
        v ≠ 0 ∧ (g : (Fin n → GaloisField 2 2) ≃ₗ[GaloisField 2 2] (Fin n → GaloisField 2 2)) =
          LinearMap.unitaryTransvection (LinearMap.stdHermitianFormF4 n) v 1 hv :=
  Iff.rfl

/-- Projective special unitary group $PSU_n(2) = SU_n(2) / Z(SU_n(2))$ over $\mathbb{F}_4$. -/
noncomputable abbrev ProjSpecialUnitaryGroupF4 (n : ℕ) : Type :=
  SpecialUnitaryGroupF4 n ⧸ Subgroup.center (SpecialUnitaryGroupF4 n)

/-- Projective image of singular unitary transvections in `ProjSpecialUnitaryGroupF4 n`. -/
noncomputable def projSpecialUnitaryTransvectionSetF4 (n : ℕ) : Set (ProjSpecialUnitaryGroupF4 n) :=
  QuotientGroup.mk '' specialUnitaryTransvectionSetF4 n

theorem projSpecialUnitaryTransvectionSetF4_def (n : ℕ) :
    projSpecialUnitaryTransvectionSetF4 n = QuotientGroup.mk '' specialUnitaryTransvectionSetF4 n :=
  rfl

/-- Predicate that a tuple of projective unitary transvections in `ProjSpecialUnitaryGroupF4 n`
lifts to `𝔽₄`-linearly independent isotropic transvection centers. -/
def IsLinearlyIndependentPSUChain (n : ℕ) {m : ℕ}
    (c : Fin m → ProjSpecialUnitaryGroupF4 n) : Prop :=
  ∃ (v : Fin m → (Fin n → GaloisField 2 2))
    (hv : ∀ i, LinearMap.stdHermitianFormF4 n (v i) (v i) = 0),
    LinearIndependent (GaloisField 2 2) v ∧ (∀ i, v i ≠ 0) ∧
    ∀ i, c i = QuotientGroup.mk ⟨LinearMap.unitaryTransvection (LinearMap.stdHermitianFormF4 n)
      (v i) 1 (hv i),
      LinearMap.unitaryTransvection_stdHermitianFormF4_mem_specialSesqIsometryGroup (hv i)⟩

theorem isLinearlyIndependentPSUChain_iff (n : ℕ) {m : ℕ}
    (c : Fin m → ProjSpecialUnitaryGroupF4 n) :
    IsLinearlyIndependentPSUChain n c ↔
      ∃ (v : Fin m → (Fin n → GaloisField 2 2))
        (hv : ∀ i, LinearMap.stdHermitianFormF4 n (v i) (v i) = 0),
        LinearIndependent (GaloisField 2 2) v ∧ (∀ i, v i ≠ 0) ∧
        ∀ i, c i = QuotientGroup.mk ⟨LinearMap.unitaryTransvection (LinearMap.stdHermitianFormF4 n)
          (v i) 1 (hv i),
          LinearMap.unitaryTransvection_stdHermitianFormF4_mem_specialSesqIsometryGroup (hv i)⟩ :=
  Iff.rfl

/-- Set of orthogonal transvections $t_v(x) = x + B_Q(v, x) v$ (`Q v = 1`) in
`TauCeti.QuadraticMap.orthogonalGroup Q` over `ZMod 2`. -/
def orthTransvectionSetZMod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (Q : QuadraticForm (ZMod 2) V) : Set (TauCeti.QuadraticMap.orthogonalGroup Q) :=
  {g | ∃ v : V, Q v = 1 ∧ ∀ x : V, (g : V ≃ₗ[ZMod 2] V) x = x + (Q.polarBilin v x) • v}

@[simp]
theorem mem_orthTransvectionSetZMod2_iff {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (Q : QuadraticForm (ZMod 2) V) (g : TauCeti.QuadraticMap.orthogonalGroup Q) :
    g ∈ orthTransvectionSetZMod2 Q ↔
      ∃ v : V, Q v = 1 ∧ ∀ x : V, (g : V ≃ₗ[ZMod 2] V) x = x + (Q.polarBilin v x) • v :=
  Iff.rfl

/-- Standard quadratic form $Q(x) = -\sum_i x_i^2$ of discriminant $+1$ over `ZMod 3`. -/
def stdOrthPlusZMod3 (n : ℕ) : QuadraticForm (ZMod 3) (Fin n → ZMod 3) :=
  -∑ i : Fin n, QuadraticMap.sq.comp (LinearMap.proj i)

theorem stdOrthPlusZMod3_def (n : ℕ) :
    stdOrthPlusZMod3 n = -∑ i : Fin n, QuadraticMap.sq.comp (LinearMap.proj i) :=
  rfl

/-- Standard quadratic form of discriminant $-1$ (for $n \ge 1$) over `ZMod 3`. -/
def stdOrthMinusZMod3 (n : ℕ) : QuadraticForm (ZMod 3) (Fin n → ZMod 3) :=
  -∑ i : Fin n,
    (if i.val + 1 = n then (-1 : ZMod 3) else 1) • QuadraticMap.sq.comp (LinearMap.proj i)

theorem stdOrthMinusZMod3_def (n : ℕ) :
    stdOrthMinusZMod3 n =
      -∑ i : Fin n,
        (if i.val + 1 = n then (-1 : ZMod 3) else 1) • QuadraticMap.sq.comp (LinearMap.proj i) :=
  rfl

/-- Set of orthogonal reflections of norm `π` in `TauCeti.QuadraticMap.orthogonalGroup Q` over
`ZMod 3`. -/
def orthReflectionGenSetZMod3 {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    (Q : QuadraticForm (ZMod 3) V) (π : (ZMod 3)ˣ) :
    Set (TauCeti.QuadraticMap.orthogonalGroup Q) :=
  {g | ∃ v : V, Q v = (π : ZMod 3) ∧
    ∀ x : V, (g : V ≃ₗ[ZMod 3] V) x = x - ((π : ZMod 3) * Q.polarBilin v x) • v}

@[simp]
theorem mem_orthReflectionGenSetZMod3_iff {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    (Q : QuadraticForm (ZMod 3) V) (π : (ZMod 3)ˣ) (g : TauCeti.QuadraticMap.orthogonalGroup Q) :
    g ∈ orthReflectionGenSetZMod3 Q π ↔
      ∃ v : V, Q v = (π : ZMod 3) ∧
        ∀ x : V, (g : V ≃ₗ[ZMod 3] V) x = x - ((π : ZMod 3) * Q.polarBilin v x) • v :=
  Iff.rfl

/-- Subgroup $O^{\mu, \pi}(3)$ generated by reflections of norm `π` over `ZMod 3`. -/
def orthReflectionSubgroupZMod3 {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    (Q : QuadraticForm (ZMod 3) V) (π : (ZMod 3)ˣ) :
    Subgroup (TauCeti.QuadraticMap.orthogonalGroup Q) :=
  Subgroup.closure (orthReflectionGenSetZMod3 Q π)

theorem orthReflectionSubgroupZMod3_def {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    (Q : QuadraticForm (ZMod 3) V) (π : (ZMod 3)ˣ) :
    orthReflectionSubgroupZMod3 Q π = Subgroup.closure (orthReflectionGenSetZMod3 Q π) :=
  rfl

/-- Projective reflection group $PO^{\mu, \pi}(3) = O^{\mu, \pi}(3) / Z(O^{\mu, \pi}(3))$. -/
abbrev ProjOrthGroupZMod3 {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    (Q : QuadraticForm (ZMod 3) V) (π : (ZMod 3)ˣ) : Type _ :=
  orthReflectionSubgroupZMod3 Q π ⧸ Subgroup.center (orthReflectionSubgroupZMod3 Q π)

/-- Distinguished projective reflection set in `ProjOrthGroupZMod3 Q π`. -/
def projOrthReflectionSetZMod3 {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    (Q : QuadraticForm (ZMod 3) V) (π : (ZMod 3)ˣ) : Set (ProjOrthGroupZMod3 Q π) :=
  QuotientGroup.mk ''
    {g : orthReflectionSubgroupZMod3 Q π |
      (g : TauCeti.QuadraticMap.orthogonalGroup Q) ∈ orthReflectionGenSetZMod3 Q π}

theorem projOrthReflectionSetZMod3_def {V : Type*} [AddCommGroup V] [Module (ZMod 3) V]
    (Q : QuadraticForm (ZMod 3) V) (π : (ZMod 3)ˣ) :
    projOrthReflectionSetZMod3 Q π =
      QuotientGroup.mk ''
        {g : orthReflectionSubgroupZMod3 Q π |
          (g : TauCeti.QuadraticMap.orthogonalGroup Q) ∈ orthReflectionGenSetZMod3 Q π} :=
  rfl

/-- Target classification predicate of Fischer's Theorem 2.1.1 (*Invent. Math.* 13, 1971):
`(G, D)` is transposition-isomorphic (`Group.TranspositionMulEquiv`) to one of the centerless
simple-commutator classical or sporadic 3-transposition groups:
1. Symmetric groups `(Equiv.Perm (Fin n), {τ | τ.IsSwap})` with `n = 3 ∨ 5 ≤ n`;
2. Symplectic groups $Sp_{2m}(2)$ (`2 ≤ m`);
3. Projective special unitary groups $PSU_n(2)$ (`4 ≤ n`);
4. Orthogonal groups $O_{2k}^+(2)$ (`3 ≤ k`) or $O_{2k+2}^-(2)$ (`2 ≤ k`);
5. Projective orthogonal groups $PO_n^{+,+}(3)$ (`5 ≤ n`) or $PO_n^{-,+}(3)$ (`4 ≤ n`);
6. Fischer sporadic 3-transposition groups $Fi_{22}$, $Fi_{23}$, or $Fi_{24}$. -/
def IsFischerClassicalOrSporadic (G : Type*) [Group G] (D : Set G) : Prop :=
  (∃ n : ℕ, (n = 3 ∨ 5 ≤ n) ∧
    Nonempty (TranspositionMulEquiv G D (Equiv.Perm (Fin n)) {τ | τ.IsSwap})) ∨
  (∃ m : ℕ, 2 ≤ m ∧
    Nonempty (TranspositionMulEquiv G D (stdSymplecticGroupZMod2 m)
      (stdSymplecticTransvectionSetZMod2 m))) ∨
  (∃ n : ℕ, 4 ≤ n ∧
    Nonempty (TranspositionMulEquiv G D (ProjSpecialUnitaryGroupF4 n)
      (projSpecialUnitaryTransvectionSetF4 n))) ∨
  (∃ k : ℕ, 3 ≤ k ∧
    Nonempty (TranspositionMulEquiv G D
      (TauCeti.QuadraticMap.orthogonalGroup (QuadraticForm.stdPlusZMod2 k))
      (orthTransvectionSetZMod2 (QuadraticForm.stdPlusZMod2 k)))) ∨
  (∃ k : ℕ, 2 ≤ k ∧
    Nonempty (TranspositionMulEquiv G D
      (TauCeti.QuadraticMap.orthogonalGroup (QuadraticForm.stdMinusZMod2 k))
      (orthTransvectionSetZMod2 (QuadraticForm.stdMinusZMod2 k)))) ∨
  (∃ n : ℕ, 5 ≤ n ∧
    Nonempty (TranspositionMulEquiv G D (ProjOrthGroupZMod3 (stdOrthPlusZMod3 n) 1)
      (projOrthReflectionSetZMod3 (stdOrthPlusZMod3 n) 1))) ∨
  (∃ n : ℕ, 4 ≤ n ∧
    Nonempty (TranspositionMulEquiv G D (ProjOrthGroupZMod3 (stdOrthMinusZMod3 n) 1)
      (projOrthReflectionSetZMod3 (stdOrthMinusZMod3 n) 1))) ∨
  Nonempty (TranspositionMulEquiv G D Fi22Group fi22TranspositionSet) ∨
  Nonempty (TranspositionMulEquiv G D Fi23Group fi23TranspositionSet) ∨
  Nonempty (TranspositionMulEquiv G D Fi24Group fi24TranspositionSet)

theorem isFischerClassicalOrSporadic_iff (G : Type*) [Group G] (D : Set G) :
    IsFischerClassicalOrSporadic G D ↔
      (∃ n : ℕ, (n = 3 ∨ 5 ≤ n) ∧
        Nonempty (TranspositionMulEquiv G D (Equiv.Perm (Fin n)) {τ | τ.IsSwap})) ∨
      (∃ m : ℕ, 2 ≤ m ∧
        Nonempty (TranspositionMulEquiv G D (stdSymplecticGroupZMod2 m)
          (stdSymplecticTransvectionSetZMod2 m))) ∨
      (∃ n : ℕ, 4 ≤ n ∧
        Nonempty (TranspositionMulEquiv G D (ProjSpecialUnitaryGroupF4 n)
          (projSpecialUnitaryTransvectionSetF4 n))) ∨
      (∃ k : ℕ, 3 ≤ k ∧
        Nonempty (TranspositionMulEquiv G D
          (TauCeti.QuadraticMap.orthogonalGroup (QuadraticForm.stdPlusZMod2 k))
          (orthTransvectionSetZMod2 (QuadraticForm.stdPlusZMod2 k)))) ∨
      (∃ k : ℕ, 2 ≤ k ∧
        Nonempty (TranspositionMulEquiv G D
          (TauCeti.QuadraticMap.orthogonalGroup (QuadraticForm.stdMinusZMod2 k))
          (orthTransvectionSetZMod2 (QuadraticForm.stdMinusZMod2 k)))) ∨
      (∃ n : ℕ, 5 ≤ n ∧
        Nonempty (TranspositionMulEquiv G D (ProjOrthGroupZMod3 (stdOrthPlusZMod3 n) 1)
          (projOrthReflectionSetZMod3 (stdOrthPlusZMod3 n) 1))) ∨
      (∃ n : ℕ, 4 ≤ n ∧
        Nonempty (TranspositionMulEquiv G D (ProjOrthGroupZMod3 (stdOrthMinusZMod3 n) 1)
          (projOrthReflectionSetZMod3 (stdOrthMinusZMod3 n) 1))) ∨
      Nonempty (TranspositionMulEquiv G D Fi22Group fi22TranspositionSet) ∨
      Nonempty (TranspositionMulEquiv G D Fi23Group fi23TranspositionSet) ∨
      Nonempty (TranspositionMulEquiv G D Fi24Group fi24TranspositionSet) :=
  Iff.rfl

end ClassicalCarriers

section BaseCasesAndSharpness

private lemma perm_center_eq_bot {n : ℕ} (hn : 3 ≤ n) :
    Subgroup.center (Equiv.Perm (Fin n)) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_bot]
  apply Equiv.Perm.ext
  intro i
  change g i = i
  by_contra hgi
  have hk_ex : ∃ k : Fin n, k ≠ i ∧ k ≠ g i := by
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let i2 : Fin n := ⟨2, by omega⟩
    by_cases h0 : i0 ≠ i ∧ i0 ≠ g i
    · exact ⟨i0, h0⟩
    · by_cases h1 : i1 ≠ i ∧ i1 ≠ g i
      · exact ⟨i1, h1⟩
      · refine ⟨i2, ?_, ?_⟩ <;> intro h <;>
          simp only [not_and_or, not_ne_iff, i0, i1, i2, Fin.ext_iff] at h0 h1 h <;> omega
  obtain ⟨k, hki, hkgi⟩ := hk_ex
  have hcomm := Subgroup.mem_center_iff.mp hg (Equiv.swap (g i) k)
  have heval := Equiv.Perm.ext_iff.mp hcomm i
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne (Ne.symm hgi) hki.symm] at heval
  exact hkgi heval

private lemma card_commutator_perm_three :
    Nat.card (commutator (Equiv.Perm (Fin 3))) = 3 := by
  have hle : commutator (Equiv.Perm (Fin 3)) ≤ alternatingGroup (Fin 3) :=
    alternatingGroup.commutator_perm_le
  have hcardA3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hdvd : Nat.card (commutator (Equiv.Perm (Fin 3))) ∣ 3 :=
    (Subgroup.card_dvd_of_le hle).trans (dvd_of_eq hcardA3)
  let a0 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let b0 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hc0_mem : a0 * b0 * a0⁻¹ * b0⁻¹ ∈ commutator (Equiv.Perm (Fin 3)) := by
    rw [commutator_def]
    simpa [commutatorElement_def] using
      Subgroup.commutator_mem_commutator (Subgroup.mem_top a0) (Subgroup.mem_top b0)
  have hc0_ne : (⟨a0 * b0 * a0⁻¹ * b0⁻¹, hc0_mem⟩ : commutator (Equiv.Perm (Fin 3))) ≠ 1 := by
    intro h
    have hval : a0 * b0 * a0⁻¹ * b0⁻¹ = 1 := congrArg Subtype.val h
    exact absurd hval (by decide)
  have hgt1 : 1 < Nat.card (commutator (Equiv.Perm (Fin 3))) := by
    let _ : Nontrivial (commutator (Equiv.Perm (Fin 3))) :=
      ⟨⟨⟨a0 * b0 * a0⁻¹ * b0⁻¹, hc0_mem⟩, 1, hc0_ne⟩⟩
    exact Finite.one_lt_card
  exact (Nat.dvd_prime Nat.prime_three).mp hdvd |>.resolve_left (by omega)

/-- **Unconditional base case (`n = 3`)**: `(Equiv.Perm (Fin 3), {τ | τ.IsSwap})` is a finite
3-transposition group with trivial center, simple commutator subgroup (`A₃ ≅ C₃`), and satisfies
`IsFischerClassicalOrSporadic`. -/
theorem isFischerClassicalOrSporadic_perm_three :
    IsThreeTranspositionGroup (Equiv.Perm (Fin 3)) {τ : Equiv.Perm (Fin 3) | τ.IsSwap} ∧
    Subgroup.center (Equiv.Perm (Fin 3)) = ⊥ ∧
    IsSimpleGroup (commutator (Equiv.Perm (Fin 3))) ∧
    IsFischerClassicalOrSporadic (Equiv.Perm (Fin 3)) {τ : Equiv.Perm (Fin 3) | τ.IsSwap} :=
  ⟨PaperLib.Group.Equiv.Perm.isThreeTranspositionGroup_isSwap 3, perm_center_eq_bot (by decide),
    isSimpleGroup_of_prime_card (p := 3) card_commutator_perm_three,
    Or.inl ⟨3, Or.inl rfl, ⟨TranspositionMulEquiv.refl _ _⟩⟩⟩

/-- **Unconditional infinite family (`n ≥ 5`)**: for every `5 ≤ n`, `(Equiv.Perm (Fin n), isSwap)`
satisfies all hypotheses of Fischer's classification (`IsThreeTranspositionGroup`, trivial center,
and simple derived subgroup `A_n`) and satisfies `IsFischerClassicalOrSporadic`. -/
theorem isFischerClassicalOrSporadic_perm_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    IsThreeTranspositionGroup (Equiv.Perm (Fin n)) {τ : Equiv.Perm (Fin n) | τ.IsSwap} ∧
    Subgroup.center (Equiv.Perm (Fin n)) = ⊥ ∧
    IsSimpleGroup (commutator (Equiv.Perm (Fin n))) ∧
    IsFischerClassicalOrSporadic (Equiv.Perm (Fin n)) {τ : Equiv.Perm (Fin n) | τ.IsSwap} := by
  refine ⟨PaperLib.Group.Equiv.Perm.isThreeTranspositionGroup_isSwap n,
    perm_center_eq_bot (by omega), ?_,
    Or.inl ⟨n, Or.inr hn, ⟨TranspositionMulEquiv.refl _ _⟩⟩⟩
  rw [alternatingGroup.commutator_perm_eq (by simp; omega)]
  exact alternatingGroup.isSimpleGroup (by simp; omega)

/-- **Hypothesis-sharpness witness 1 (omitting `IsSimpleGroup (commutator G)`)**:
`(Equiv.Perm (Fin 4), {τ | τ.IsSwap})` is a finite 3-transposition group with trivial center, yet
`commutator (Equiv.Perm (Fin 4)) = alternatingGroup (Fin 4)` is **not** simple (its Klein
four-subgroup is a proper nontrivial normal subgroup). -/
theorem not_isSimpleGroup_commutator_perm_four :
    IsThreeTranspositionGroup (Equiv.Perm (Fin 4)) {τ : Equiv.Perm (Fin 4) | τ.IsSwap} ∧
    Subgroup.center (Equiv.Perm (Fin 4)) = ⊥ ∧
    ¬ IsSimpleGroup (commutator (Equiv.Perm (Fin 4))) := by
  refine ⟨PaperLib.Group.Equiv.Perm.isThreeTranspositionGroup_isSwap 4,
    perm_center_eq_bot (by decide), ?_⟩
  intro hsimple
  have hmul_even : ∀ a b : Equiv.Perm (Fin 4),
      Equiv.Perm.sign a = 1 → Equiv.Perm.sign b = 1 →
      a ^ 2 = 1 → b ^ 2 = 1 → (a * b) ^ 2 = 1 := by decide
  let K : Subgroup (commutator (Equiv.Perm (Fin 4))) :=
    { carrier := {g | (g : Equiv.Perm (Fin 4)) ^ 2 = 1}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb ↦ hmul_even a.val b.val
        (Equiv.Perm.mem_alternatingGroup.mp (alternatingGroup.commutator_perm_le a.property))
        (Equiv.Perm.mem_alternatingGroup.mp (alternatingGroup.commutator_perm_le b.property)) ha hb
      inv_mem' := fun {a} ha ↦ by change (a.val⁻¹) ^ 2 = 1; rw [inv_pow, ha, inv_one] }
  let _ : K.Normal := ⟨fun n hn g ↦ by
    change ((g * n * g⁻¹ : commutator (Equiv.Perm (Fin 4))) : Equiv.Perm (Fin 4)) ^ 2 = 1
    have hn2 : (n : Equiv.Perm (Fin 4)) ^ 2 = 1 := hn
    calc (g.val * n.val * g.val⁻¹) ^ 2 = g.val * n.val ^ 2 * g.val⁻¹ := by rw [sq, sq]; group
      _ = 1 := by rw [hn2, mul_one, mul_inv_cancel]⟩
  rcases hsimple.eq_bot_or_eq_top_of_normal K with hbot | htop
  · let a1 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
    let b1 : Equiv.Perm (Fin 4) := Equiv.swap 1 2 * Equiv.swap 2 3
    have hv0_mem : a1 * b1 * a1⁻¹ * b1⁻¹ ∈ commutator (Equiv.Perm (Fin 4)) := by
      rw [commutator_def]
      simpa [commutatorElement_def] using
        Subgroup.commutator_mem_commutator (Subgroup.mem_top a1) (Subgroup.mem_top b1)
    have hvK : (⟨a1 * b1 * a1⁻¹ * b1⁻¹, hv0_mem⟩ : commutator (Equiv.Perm (Fin 4))) ∈ K := by
      change (a1 * b1 * a1⁻¹ * b1⁻¹) ^ 2 = 1; decide
    rw [hbot, Subgroup.mem_bot] at hvK
    have hv_val : a1 * b1 * a1⁻¹ * b1⁻¹ = 1 := congrArg Subtype.val hvK
    exact absurd hv_val (by decide)
  · let a2 : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    let b2 : Equiv.Perm (Fin 4) := Equiv.swap 1 2
    have hc0_mem : a2 * b2 * a2⁻¹ * b2⁻¹ ∈ commutator (Equiv.Perm (Fin 4)) := by
      rw [commutator_def]
      simpa [commutatorElement_def] using
        Subgroup.commutator_mem_commutator (Subgroup.mem_top a2) (Subgroup.mem_top b2)
    have hcK : (⟨a2 * b2 * a2⁻¹ * b2⁻¹, hc0_mem⟩ : commutator (Equiv.Perm (Fin 4))) ∈ K :=
      htop ▸ Subgroup.mem_top _
    have hc_sq : (a2 * b2 * a2⁻¹ * b2⁻¹) ^ 2 = 1 := hcK
    exact absurd hc_sq (by decide)

/-- **Hypothesis-sharpness witness 2 (omitting `Subgroup.center G = ⊥`)**:
`G = Equiv.Perm (Fin 3) × Equiv.Perm (Fin 2)` with `D = {(τ, 1) | τ.IsSwap} ∪ {(1, swap 0 1)}`
is a finite 3-transposition group whose derived subgroup `commutator G ≅ A₃` **is** simple, yet
`Subgroup.center G ≠ ⊥` and `(1, swap 0 1) ∈ D ∩ Subgroup.center G`. -/
theorem center_ne_bot_and_simple_commutator_perm_three_prod_two :
    let G := Equiv.Perm (Fin 3) × Equiv.Perm (Fin 2)
    let D : Set G := {p | (p.1.IsSwap ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = Equiv.swap 0 1)}
    IsThreeTranspositionGroup G D ∧
    IsSimpleGroup (commutator G) ∧
    Subgroup.center G ≠ ⊥ ∧
    ∃ z ∈ D, z ∈ Subgroup.center G := by
  intro G D
  have hS3 := PaperLib.Group.Equiv.Perm.isThreeTranspositionGroup_isSwap 3
  have hz_mem_D : ((1 : Equiv.Perm (Fin 3)), Equiv.swap (0 : Fin 2) 1) ∈ D :=
    Or.inr ⟨rfl, rfl⟩
  have hcomm_fin2 : ∀ u v : Equiv.Perm (Fin 2), u * v = v * u := by decide
  have hz_center : ((1 : Equiv.Perm (Fin 3)), Equiv.swap (0 : Fin 2) 1) ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro g
    exact Prod.ext (by simp) (hcomm_fin2 g.2 (Equiv.swap 0 1))
  refine ⟨⟨by omega, ?_, ?_, ?_, ?_⟩, ?_, ?_, ⟨_, hz_mem_D, hz_center⟩⟩
  · rintro ⟨a, b⟩ (⟨ha, rfl⟩ | ⟨rfl, rfl⟩)
    · exact orderOf_eq_prime
        (Prod.ext (hS3.sq_eq_one ha) rfl)
        (fun h1 ↦ hS3.ne_one ha (congrArg Prod.fst h1))
    · exact orderOf_eq_prime (by decide) (by decide)
  · rintro ⟨g₁, g₂⟩ ⟨a, b⟩ (⟨ha, rfl⟩ | ⟨rfl, rfl⟩)
    · refine Or.inl ⟨hS3.conj_mem g₁ ha, ?_⟩
      change g₂ * 1 * g₂⁻¹ = 1; group
    · refine Or.inr ⟨by change g₁ * 1 * g₁⁻¹ = 1; group, ?_⟩
      change g₂ * Equiv.swap 0 1 * g₂⁻¹ = Equiv.swap 0 1
      rw [hcomm_fin2 g₂ (Equiv.swap 0 1), mul_inv_cancel_right]
  · rw [eq_top_iff]; rintro ⟨g₁, g₂⟩ _
    have hg1 : g₁ ∈ Subgroup.closure {τ : Equiv.Perm (Fin 3) | τ.IsSwap} :=
      hS3.closure_eq_top ▸ Subgroup.mem_top _
    have hfst : (g₁, (1 : Equiv.Perm (Fin 2))) ∈ Subgroup.closure D := by
      refine Subgroup.closure_induction (p := fun x _ ↦ (x, (1 : Equiv.Perm (Fin 2))) ∈
          Subgroup.closure D)
        (fun τ hτ ↦ Subgroup.subset_closure (Or.inl ⟨hτ, rfl⟩))
        (one_mem _)
        (fun x y _ _ hx hy ↦ by simpa using mul_mem hx hy)
        (fun x _ hx ↦ by simpa using inv_mem hx) hg1
    have hsnd : ((1 : Equiv.Perm (Fin 3)), g₂) ∈ Subgroup.closure D := by
      have hg2_all : ∀ u : Equiv.Perm (Fin 2), u = 1 ∨ u = Equiv.swap 0 1 := by decide
      rcases hg2_all g₂ with rfl | rfl
      · exact one_mem _
      · exact Subgroup.subset_closure hz_mem_D
    simpa using mul_mem hfst hsnd
  · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂
    have hswap_sq : (Equiv.swap (0 : Fin 2) 1) ^ 2 = 1 := by decide
    have hswap_ne : Equiv.swap (0 : Fin 2) 1 ≠ 1 := by decide
    rcases h₁ with ⟨ha₁, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨ha₂, rfl⟩ | ⟨rfl, rfl⟩
    · let inl : Equiv.Perm (Fin 3) →* G := MonoidHom.inl _ _
      have hinj : Function.Injective inl := fun _ _ h ↦ congrArg Prod.fst h
      have heq : ((a₁, (1 : Equiv.Perm (Fin 2))) * (a₂, 1) : G) = inl (a₁ * a₂) :=
        Prod.ext rfl (mul_one 1).symm
      rw [heq, orderOf_injective inl hinj]
      exact ⟨hS3.orderOf_mul_pos ha₁ ha₂, hS3.orderOf_mul_le ha₁ ha₂⟩
    · have h2 : (((a₁, (1 : Equiv.Perm (Fin 2))) * (1, Equiv.swap 0 1) : G)) ^ 2 = 1 :=
        Prod.ext (by change (a₁ * 1) ^ 2 = 1; rw [mul_one]; exact hS3.sq_eq_one ha₁)
          (by change (1 * Equiv.swap (0 : Fin 2) 1) ^ 2 = 1; rw [one_mul]; exact hswap_sq)
      have hne : ((a₁, (1 : Equiv.Perm (Fin 2))) * (1, Equiv.swap 0 1) : G) ≠ 1 := fun h ↦ by
        have hs : (1 : Equiv.Perm (Fin 2)) * Equiv.swap 0 1 = 1 := congrArg Prod.snd h
        rw [one_mul] at hs; exact hswap_ne hs
      rw [orderOf_eq_prime h2 hne]; omega
    · have h2 : (((1 : Equiv.Perm (Fin 3)), Equiv.swap (0 : Fin 2) 1) * (a₂, 1)) ^ 2 = 1 :=
        Prod.ext (by change (1 * a₂) ^ 2 = 1; rw [one_mul]; exact hS3.sq_eq_one ha₂)
          (by change (Equiv.swap (0 : Fin 2) 1 * 1) ^ 2 = 1; rw [mul_one]; exact hswap_sq)
      have hne : (((1 : Equiv.Perm (Fin 3)), Equiv.swap (0 : Fin 2) 1) * (a₂, 1)) ≠ 1 := fun h ↦ by
        have hs : Equiv.swap (0 : Fin 2) 1 * 1 = 1 := congrArg Prod.snd h
        rw [mul_one] at hs; exact hswap_ne hs
      rw [orderOf_eq_prime h2 hne]; omega
    · have h1 : (((1 : Equiv.Perm (Fin 3)), Equiv.swap (0 : Fin 2) 1) *
          (1, Equiv.swap 0 1)) = 1 := by decide
      rw [h1, orderOf_one]; omega
  · have hsnd1 : ∀ p ∈ commutator G, p.2 = 1 := fun p hp ↦ by
      rw [commutator_eq_closure] at hp
      refine Subgroup.closure_induction (p := fun y _ ↦ y.2 = 1)
        (by
          rintro _ ⟨u, v, rfl⟩
          change (u.2 * v.2 * u.2⁻¹ * v.2⁻¹ : Equiv.Perm (Fin 2)) = 1
          rw [hcomm_fin2 u.2 v.2, mul_inv_cancel_right, mul_inv_cancel])
        rfl
        (fun x y _ _ hx hy ↦ by change x.2 * y.2 = 1; rw [hx, hy, mul_one])
        (fun x _ hx ↦ by change x.2⁻¹ = 1; rw [hx, inv_one]) hp
    have hfst_mem : ∀ p ∈ commutator G, p.1 ∈ commutator (Equiv.Perm (Fin 3)) := fun p hp ↦ by
      rw [commutator_eq_closure] at hp
      refine Subgroup.closure_induction (p := fun y _ ↦ y.1 ∈ commutator (Equiv.Perm (Fin 3)))
        (by
          rintro _ ⟨u, v, rfl⟩
          rw [commutator_def]
          change u.1 * v.1 * u.1⁻¹ * v.1⁻¹ ∈ ⁅⊤, ⊤⁆
          simpa [commutatorElement_def] using
            Subgroup.commutator_mem_commutator (Subgroup.mem_top u.1) (Subgroup.mem_top v.1))
        (one_mem _)
        (fun x y _ _ hx hy ↦ mul_mem hx hy)
        (fun x _ hx ↦ inv_mem hx) hp
    have hinl_mem : ∀ q ∈ commutator (Equiv.Perm (Fin 3)), (q, (1 : Equiv.Perm (Fin 2))) ∈
        commutator G := fun q hq ↦ by
      rw [commutator_eq_closure] at hq
      refine Subgroup.closure_induction
        (p := fun y _ ↦ (y, (1 : Equiv.Perm (Fin 2))) ∈ commutator G)
        (by
          rintro _ ⟨u, v, rfl⟩
          rw [commutator_def]
          have hm := Subgroup.commutator_mem_commutator
            (Subgroup.mem_top ((u, 1) : G)) (Subgroup.mem_top ((v, 1) : G))
          rw [commutatorElement_def] at hm
          exact (show (u, (1 : Equiv.Perm (Fin 2))) * (v, 1) * (u, 1)⁻¹ * (v, 1)⁻¹ =
              (u * v * u⁻¹ * v⁻¹, 1) from Prod.ext rfl
                (by change (1 : Equiv.Perm (Fin 2)) * 1 * 1⁻¹ * 1⁻¹ = 1; group)) ▸ hm)
        (one_mem _)
        (fun x y _ _ hx hy ↦ by simpa using mul_mem hx hy)
        (fun x _ hx ↦ by simpa using inv_mem hx) hq
    let eComm : commutator G ≃ commutator (Equiv.Perm (Fin 3)) :=
      { toFun := fun p ↦ ⟨p.val.1, hfst_mem p.val p.property⟩
        invFun := fun q ↦ ⟨(q.val, 1), hinl_mem q.val q.property⟩
        left_inv := fun p ↦ Subtype.ext (Prod.ext rfl (hsnd1 p.val p.property).symm)
        right_inv := fun _ ↦ Subtype.ext rfl }
    have hcard : Nat.card (commutator G) = 3 :=
      (Nat.card_congr eComm).trans card_commutator_perm_three
    exact isSimpleGroup_of_prime_card (p := 3) hcard
  · intro hbot
    rw [hbot, Subgroup.mem_bot] at hz_center
    exact absurd (congrArg Prod.snd hz_center) (by decide)

end BaseCasesAndSharpness

end Group
