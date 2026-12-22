/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import TauCeti.Combinatorics.SimpleGraph.ExtensionProperty
public import TauCeti.ModelTheory.Scott.RandomGraph

import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# The Rado Graph: Extension-Property Invariance and Quadratic-Residue Prime Construction

Foundational combinatorics and number-theoretic realization of the countable random (Rado) graph
on top of `TauCeti.Combinatorics.SimpleGraph.ExtensionProperty` and
`TauCeti.ModelTheory.Scott.RandomGraph`:

1. **Extension-property invariance (`SimpleGraph.HasExtensionProperty`)**: every graph with the
   extension property is nonempty and infinite, and the extension property transfers across graph
   isomorphisms `G ≃g H` (`SimpleGraph.HasExtensionProperty.iso`,
   `SimpleGraph.Iso.hasExtensionProperty_iff`).
2. **Quadratic-residue Rado graph on primes `p ≡ 1 (mod 4)` (`SimpleGraph.RadoPrime`,
   `SimpleGraph.radoPrimesGraph`)**: Rado's arithmetic construction on primes congruent to `1`
   modulo `4`, with adjacency defined by quadratic reciprocity (`IsSquare (p.1 : ZMod q.1)`).
   Combining the Chinese remainder theorem, Dirichlet's theorem on primes in arithmetic
   progressions, and quadratic reciprocity establishes
   `SimpleGraph.hasExtensionProperty_radoPrimesGraph`, and `TauCeti.nonempty_iso_radoGraph_iff`
   yields an explicit isomorphism existence `SimpleGraph.nonempty_iso_radoPrimesGraph_radoGraph`.

## Main declarations

- `SimpleGraph.HasExtensionProperty.nonempty`,
  `SimpleGraph.HasExtensionProperty.iso`, `SimpleGraph.Iso.hasExtensionProperty_iff`.
- `SimpleGraph.RadoPrime`, `SimpleGraph.radoPrimesGraph`, `SimpleGraph.radoPrimesGraph_adj`,
  `SimpleGraph.hasExtensionProperty_radoPrimesGraph`,
  `SimpleGraph.nonempty_iso_radoPrimesGraph_radoGraph`.

## References

* Husam Ismaeel, *Rado's Graph has no Quantum Symmetry*, arXiv:2511.17536 (2025) (source
  licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Extension-Property Consequences and Isomorphism Invariance -/

section ExtensionPropertyAPI

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Every simple graph satisfying the extension property has at least one vertex. -/
theorem HasExtensionProperty.nonempty (hG : G.HasExtensionProperty) : Nonempty V := by
  obtain ⟨z, -⟩ := hasExtensionProperty_def.mp hG ∅ ∅ (Finset.disjoint_empty_left ∅)
  exact ⟨z⟩

/-- The extension property is preserved by graph isomorphisms. -/
theorem HasExtensionProperty.iso (hG : G.HasExtensionProperty) (e : G ≃g H) :
    H.HasExtensionProperty := by
  classical
  rw [hasExtensionProperty_def] at hG ⊢
  intro s t hst
  have hdisj : Disjoint (s.map e.symm.toEquiv.toEmbedding)
      (t.map e.symm.toEquiv.toEmbedding) := by
    rw [Finset.disjoint_left]
    intro v hvs hvt
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hvs
    obtain ⟨w, hw, hwv⟩ := Finset.mem_map.mp hvt
    have huw : u = w := e.symm.injective hwv.symm
    exact Finset.disjoint_left.mp hst hu (huw ▸ hw)
  obtain ⟨z, hzt, hzs, hznt⟩ := hG _ _ hdisj
  refine ⟨e z, fun hmem ↦ hzt (Finset.mem_map.mpr ⟨e z, hmem, e.symm_apply_apply z⟩),
    fun u hu ↦ ?_, fun w hw ↦ ?_⟩
  · have hadj := hzs (e.symm u) (Finset.mem_map.mpr ⟨u, hu, rfl⟩)
    rw [← e.apply_symm_apply u, e.map_adj_iff]
    exact hadj
  · have hnadj := hznt (e.symm w) (Finset.mem_map.mpr ⟨w, hw, rfl⟩)
    rw [← e.apply_symm_apply w, e.map_adj_iff]
    exact hnadj

/-- A graph isomorphism transfers the extension property in both directions. -/
theorem Iso.hasExtensionProperty_iff (e : G ≃g H) :
    G.HasExtensionProperty ↔ H.HasExtensionProperty :=
  ⟨fun h ↦ h.iso e, fun h ↦ h.iso e.symm⟩

end ExtensionPropertyAPI

/-! ### 2. Quadratic-Residue Rado Graph on Primes Congruent to `1` Modulo `4` -/

section RadoPrimesGraph

/-- Prime natural numbers congruent to `1` modulo `4`. -/
abbrev RadoPrime : Type := {p : ℕ // p.Prime ∧ p % 4 = 1}

/-- The arithmetic Rado graph on primes `p ≡ 1 (mod 4)`: two distinct primes `p` and `q` are
adjacent iff `p` is a quadratic residue modulo `q`. -/
def radoPrimesGraph : SimpleGraph RadoPrime where
  Adj p q := p ≠ q ∧ IsSquare (p.val : ZMod q.val)
  symm := ⟨fun p q h ↦ by
    refine ⟨h.1.symm, ?_⟩
    have : Fact p.val.Prime := ⟨p.property.1⟩
    have : Fact q.val.Prime := ⟨q.property.1⟩
    have hq2 : q.val ≠ 2 := fun h2 ↦ by have := q.property.2; omega
    exact (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one p.property.2 hq2).mpr h.2⟩
  loopless := ⟨fun p h ↦ h.1 rfl⟩

/-- Adjacency characterization for `SimpleGraph.radoPrimesGraph`. -/
@[simp]
theorem radoPrimesGraph_adj (p q : RadoPrime) :
    radoPrimesGraph.Adj p q ↔ p ≠ q ∧ IsSquare (p.val : ZMod q.val) :=
  Iff.rfl

private lemma coprime_four_of_mod_four_eq_one {p : ℕ} (hp : p % 4 = 1) :
    Nat.Coprime 4 p := by
  have h2 : ¬ 2 ∣ p := by omega
  have hc : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr h2
  simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using hc.pow_left 2

private lemma exists_nonsquare_zmod (p : RadoPrime) :
    ∃ a : ZMod p.val, ¬ IsSquare a := by
  have : Fact p.val.Prime := ⟨p.property.1⟩
  have hp2 : p.val ≠ 2 := fun h2 ↦ by have := p.property.2; omega
  exact FiniteField.exists_nonsquare (by rwa [ZMod.ringChar_zmod_n])

/-- The quadratic-residue graph on primes `p ≡ 1 (mod 4)` has the extension property. -/
theorem hasExtensionProperty_radoPrimesGraph : radoPrimesGraph.HasExtensionProperty := by
  classical
  rw [hasExtensionProperty_def]
  intro s t hst
  let S : Finset RadoPrime := s ∪ t
  let ns : ∀ p : S, ZMod p.val.val := fun p ↦ Classical.choose (exists_nonsquare_zmod p.val)
  have hns : ∀ p : S, ¬ IsSquare (ns p) :=
    fun p ↦ Classical.choose_spec (exists_nonsquare_zmod p.val)
  let modFn : Option S → ℕ := fun i ↦ match i with
    | none => 4
    | some p => p.val.val
  let remFn : Option S → ℕ := fun i ↦ match i with
    | none => 1
    | some p => if p.val ∈ s then 1 else (ns p).val
  have hmod_ne : ∀ i ∈ (Finset.univ : Finset (Option S)), modFn i ≠ 0 := by
    rintro (_ | p) _
    · norm_num [modFn]
    · exact p.val.property.1.ne_zero
  have hmod_pair :
      Set.Pairwise (Finset.univ : Finset (Option S)) (Function.onFun Nat.Coprime modFn) := by
    rintro (_ | p) _ (_ | q) _ hne
    · exact absurd rfl hne
    · exact coprime_four_of_mod_four_eq_one q.val.property.2
    · exact (coprime_four_of_mod_four_eq_one p.val.property.2).symm
    · have hpq : p.val.val ≠ q.val.val := fun heq ↦
        hne (congrArg some (Subtype.ext (Subtype.ext heq)))
      exact (Nat.coprime_primes p.val.property.1 q.val.property.1).mpr hpq
  let cr := Nat.chineseRemainderOfFinset remFn modFn Finset.univ hmod_ne hmod_pair
  let r : ℕ := cr.val
  let M : ℕ := ∏ i : Option S, modFn i
  have hM_ne : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi ↦ hmod_ne i hi
  have hcop : Nat.Coprime r M := by
    refine Nat.coprime_prod_right_iff.mpr fun i _ ↦ ?_
    have hmod_eq := cr.property i (Finset.mem_univ i)
    cases i with
    | none =>
      have hr4 : r % 4 = 1 % 4 := hmod_eq
      have hr2 : ¬ 2 ∣ r := by omega
      change Nat.Coprime r 4
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr hr2).symm.pow_right 2
    | some p =>
      have : Fact p.val.val.Prime := ⟨p.val.property.1⟩
      have : NeZero p.val.val := ⟨p.val.property.1.ne_zero⟩
      have hcast : (r : ZMod p.val.val) = (remFn (some p) : ZMod p.val.val) :=
        (ZMod.natCast_eq_natCast_iff r (remFn (some p)) p.val.val).mpr hmod_eq
      have hndvd : ¬ p.val.val ∣ r := by
        rw [← ZMod.natCast_eq_zero_iff, hcast]
        dsimp only [remFn]
        split_ifs
        · simp
        · rw [ZMod.natCast_zmod_val]
          intro h0
          exact hns p (h0 ▸ ⟨0, by simp⟩)
      exact (p.val.property.1.coprime_iff_not_dvd.mpr hndvd).symm
  let N : ℕ := S.sup (fun p ↦ p.val) + 1
  obtain ⟨q, hqN, hq_prime, hq_modM⟩ := Nat.forall_exists_prime_gt_and_modEq N hM_ne hcop
  have hq_mod : ∀ i : Option S, q ≡ remFn i [MOD modFn i] := fun i ↦
    (hq_modM.of_dvd (Finset.dvd_prod_of_mem modFn (Finset.mem_univ i))).trans
      (cr.property i (Finset.mem_univ i))
  have hq4 : q % 4 = 1 := by simpa [modFn, remFn, Nat.ModEq] using hq_mod none
  let q' : RadoPrime := ⟨q, hq_prime, hq4⟩
  have hq_gt : ∀ p ∈ S, p.val < q := fun p hp ↦
    lt_of_le_of_lt (Finset.le_sup (f := fun x : RadoPrime ↦ x.val) hp)
      (lt_trans (Nat.lt_succ_self _) hqN)
  refine ⟨q', fun hqt ↦ (hq_gt q' (Finset.mem_union_right s hqt)).false, fun u hu ↦ ?_,
    fun w hw ↦ ?_⟩
  · have huS : u ∈ S := Finset.mem_union_left t hu
    have hqu : q ≡ 1 [MOD u.val] := by
      simpa [modFn, remFn, hu] using hq_mod (some ⟨u, huS⟩)
    have hsq_u : IsSquare (q : ZMod u.val) := by
      have : (q : ZMod u.val) = 1 := by
        simpa using (ZMod.natCast_eq_natCast_iff q 1 u.val).mpr hqu
      rw [this]
      exact ⟨1, by simp⟩
    have hne : q' ≠ u := fun heq ↦ (hq_gt u huS).ne (congrArg Subtype.val heq).symm
    exact ⟨hne, hsq_u⟩
  · have hwS : w ∈ S := Finset.mem_union_right s hw
    have hws : w ∉ s := Finset.disjoint_right.mp hst hw
    have hqw : q ≡ (ns ⟨w, hwS⟩).val [MOD w.val] := by
      simpa [modFn, remFn, hws] using hq_mod (some ⟨w, hwS⟩)
    have : NeZero w.val := ⟨w.property.1.ne_zero⟩
    have hq_eq : (q : ZMod w.val) = ns ⟨w, hwS⟩ := by
      rw [(ZMod.natCast_eq_natCast_iff q (ns ⟨w, hwS⟩).val w.val).mpr hqw, ZMod.natCast_zmod_val]
    have hnsq_w : ¬ IsSquare (q : ZMod w.val) := by rw [hq_eq]; exact hns ⟨w, hwS⟩
    rintro ⟨_, hsq⟩
    exact hnsq_w hsq

/-- The quadratic-residue graph on primes `p ≡ 1 (mod 4)` is isomorphic to `TauCeti.radoGraph`. -/
theorem nonempty_iso_radoPrimesGraph_radoGraph :
    Nonempty (radoPrimesGraph ≃g TauCeti.radoGraph) :=
  TauCeti.nonempty_iso_radoGraph_iff.mpr hasExtensionProperty_radoPrimesGraph

end RadoPrimesGraph

end SimpleGraph
