module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ENat.Lattice
public import Mathlib.NumberTheory.LegendreSymbol.Complex
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import TauCeti.InformationTheory.Coding.CharacterSum

/-!
# Qudit Quantum Error-Correcting Codes and the Calderbank–Shor–Steane Construction

Hilbert-space foundations for $q$-ary qudit quantum error-correcting codes and the CSS construction:
1. **Minimum Hamming weight and distance** (`Set.hammingMinWeightENat`, `Set.hammingMinWeight`,
   `Set.hammingMinDistENat`): `ℕ∞`- and `ℕ`-valued weights/distances and subcode-difference bounds.
2. **Qudit spaces, Weyl–Heisenberg Pauli operators, and local support** (`Coding.QuditSpace`,
   `Coding.quditPauli`, `Coding.stdQuditPauli`, `Coding.quditZModTwoEquiv`,
   `Coding.IsSupportedOnSites`): unitarity, binary bridge, and finite Fourier local span.
3. **Knill–Laflamme error detection and $\llbracket n, k, d \rrbracket_q$ codes**
   (`Coding.IsQuantumErrorDetecting`, `Coding.IsQuditQuantumCode`,
   `Coding.IsExactQuditQuantumCode`).
4. **CSS construction, stabilizer subspace, sharpness, and benchmarks** (`Coding.cssCosetVector`,
   `Coding.cssQuantumCode`, `Coding.cssStabilizerSubspace`, `Coding.cssDistanceENat`,
   `Coding.cssDistance`, `Coding.IsDegenerateCSS`, `Coding.isExactQuditQuantumCode_cssQuantumCode`,
   plus $\llbracket 4,2,2\rrbracket_2$ and degenerate $\llbracket 5,2,2\rrbracket_2$ witnesses).

## References

* Alix Barraud, *Dual of Algebraic Geometry codes from Hirzebruch surfaces*, arXiv:2509.07761
  (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped BigOperators InnerProductSpace

/-! ### 1. Minimum Hamming weight of arbitrary codeword sets and subcode differences -/

namespace Submodule

variable {R ι : Type*} [Semiring R]

/-- For any strict inclusion `C₁ < C₂` of submodules, `(C₂ : Set (ι → R)) \ C₁` is nonempty. -/
theorem coe_diff_nonempty_of_lt {C₁ C₂ : Submodule R (ι → R)} (h : C₁ < C₂) :
    ((C₂ : Set (ι → R)) \ C₁).Nonempty :=
  let ⟨x, hx₂, hx₁⟩ := exists_mem_notMem_of_lt h; ⟨x, hx₂, hx₁⟩

variable {F : Type*} [Field F] [Fintype ι]

/-- Over a field, Euclidean duality strictly reverses strict inclusion of linear codes. -/
theorem euclideanDual_lt_euclideanDual_iff {C₁ C₂ : Submodule F (ι → F)} :
    C₁.euclideanDual < C₂.euclideanDual ↔ C₂ < C₁ := by
  simp only [lt_iff_le_not_ge, euclideanDual_le_euclideanDual_iff]

/-- Whenever `C₁ < C₂` over a field, `(C₁⊥ : Set (ι → F)) \ C₂⊥` is nonempty. -/
theorem coe_euclideanDual_diff_nonempty_of_lt {C₁ C₂ : Submodule F (ι → F)} (h : C₁ < C₂) :
    ((C₁.euclideanDual : Set (ι → F)) \ C₂.euclideanDual).Nonempty :=
  coe_diff_nonempty_of_lt (euclideanDual_lt_euclideanDual_iff.mpr h)

end Submodule

namespace Set

section General

variable {ι : Type*} {β : ι → Type*} [Fintype ι] [∀ i, DecidableEq (β i)] [∀ i, Zero (β i)]

/-- The extended-natural minimum Hamming weight of a set of words `E` (`⊤` on `∅`). -/
noncomputable def hammingMinWeightENat (E : Set (∀ i, β i)) : ℕ∞ :=
  sInf ((fun x ↦ (hammingNorm x : ℕ∞)) '' E)

/-- Definitional expansion of `Set.hammingMinWeightENat`. -/
theorem hammingMinWeightENat_def (E : Set (∀ i, β i)) :
    E.hammingMinWeightENat = sInf ((fun x ↦ (hammingNorm x : ℕ∞)) '' E) := by rfl

/-- `E.hammingMinWeightENat = ⊤` iff `E = ∅`. -/
theorem hammingMinWeightENat_eq_top_iff {E : Set (∀ i, β i)} :
    E.hammingMinWeightENat = ⊤ ↔ E = ∅ := by
  rw [hammingMinWeightENat_def, sInf_eq_top, Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h x hx ↦ ENat.natCast_ne_top _ (h _ ⟨x, hx, rfl⟩),
    fun h _ ⟨x, hx, _⟩ ↦ absurd hx (h x)⟩

/-- The extended-natural minimum Hamming weight of `∅` is `⊤`. -/
@[simp] theorem hammingMinWeightENat_empty : (∅ : Set (∀ i, β i)).hammingMinWeightENat = ⊤ :=
  hammingMinWeightENat_eq_top_iff.mpr rfl

variable {E E₁ E₂ : Set (∀ i, β i)}

/-- `E.hammingMinWeightENat` is bounded above by the Hamming weight of any element of `E`. -/
theorem hammingMinWeightENat_le {x : ∀ i, β i} (hx : x ∈ E) :
    E.hammingMinWeightENat ≤ hammingNorm x := sInf_le ⟨x, hx, rfl⟩

/-- Lower-bound characterization of `E.hammingMinWeightENat` without nonemptiness hypotheses. -/
theorem le_hammingMinWeightENat_iff {d : ℕ∞} :
    d ≤ E.hammingMinWeightENat ↔ ∀ x ∈ E, d ≤ hammingNorm x := by
  rw [hammingMinWeightENat_def, le_sInf_iff]
  exact ⟨fun h x hx ↦ h _ ⟨x, hx, rfl⟩, fun h _ ⟨x, hx, hx'⟩ ↦ hx' ▸ h x hx⟩

/-- Anti-monotonicity of `hammingMinWeightENat` under set inclusion. -/
theorem hammingMinWeightENat_antitone (hSub : E₁ ⊆ E₂) :
    E₂.hammingMinWeightENat ≤ E₁.hammingMinWeightENat :=
  le_hammingMinWeightENat_iff.mpr fun _ hx ↦ hammingMinWeightENat_le (hSub hx)

/-- The minimum Hamming weight of a set of words `E`, defined via `hammingMinWeightENat`. -/
noncomputable def hammingMinWeight (E : Set (∀ i, β i)) : ℕ := E.hammingMinWeightENat.toNat

/-- Definitional expansion of `Set.hammingMinWeight` in terms of `hammingMinWeightENat`. -/
theorem hammingMinWeight_eq_toNat_hammingMinWeightENat (E : Set (∀ i, β i)) :
    E.hammingMinWeight = E.hammingMinWeightENat.toNat := by rfl

/-- On nonempty word sets, `hammingMinWeightENat` coerces from `hammingMinWeight`. -/
theorem hammingMinWeightENat_eq_coe (hE : E.Nonempty) :
    E.hammingMinWeightENat = (E.hammingMinWeight : ℕ∞) :=
  (ENat.natCast_toNat (by rw [ne_eq, hammingMinWeightENat_eq_top_iff]; exact hE.ne_empty)).symm

/-- Definitional expansion of `Set.hammingMinWeight` as `sInf (hammingNorm '' E)`. -/
theorem hammingMinWeight_def (E : Set (∀ i, β i)) :
    E.hammingMinWeight = sInf (hammingNorm '' E) := by
  rcases E.eq_empty_or_nonempty with rfl | hE
  · simp [hammingMinWeight_eq_toNat_hammingMinWeightENat]
  · obtain ⟨x, hx, hw⟩ := Nat.sInf_mem (hE.image hammingNorm)
    have hEq : E.hammingMinWeightENat = ((sInf (hammingNorm '' E) : ℕ) : ℕ∞) := le_antisymm
      (hw ▸ hammingMinWeightENat_le hx)
      (le_hammingMinWeightENat_iff.mpr fun y hy ↦ Nat.cast_le.mpr (Nat.sInf_le ⟨y, hy, rfl⟩))
    simp [hammingMinWeight_eq_toNat_hammingMinWeightENat, hEq]

/-- The minimum Hamming weight of the empty word set is `0`. -/
@[simp] theorem hammingMinWeight_empty : (∅ : Set (∀ i, β i)).hammingMinWeight = 0 := by
  simp [hammingMinWeight_def]

/-- `E.hammingMinWeight` is bounded above by the Hamming weight of any element of `E`. -/
theorem hammingMinWeight_le {x : ∀ i, β i} (hx : x ∈ E) : E.hammingMinWeight ≤ hammingNorm x :=
  (Nat.cast_le (α := ℕ∞)).mp <| (hammingMinWeightENat_eq_coe ⟨x, hx⟩) ▸ hammingMinWeightENat_le hx

/-- Every nonempty set of words attains its minimum Hamming weight at some word in the set. -/
theorem exists_mem_hammingNorm_eq_hammingMinWeight (hE : E.Nonempty) :
    ∃ x ∈ E, hammingNorm x = E.hammingMinWeight := by
  rw [hammingMinWeight_def]; exact Nat.sInf_mem (hE.image hammingNorm)

/-- Lower bounds on `E.hammingMinWeight` for nonempty `E` match `∀ x ∈ E, d ≤ hammingNorm x`. -/
theorem le_hammingMinWeight_iff (hE : E.Nonempty) {d : ℕ} :
    d ≤ E.hammingMinWeight ↔ ∀ x ∈ E, d ≤ hammingNorm x := by
  simp only [← Nat.cast_le (α := ℕ∞), ← hammingMinWeightENat_eq_coe hE, le_hammingMinWeightENat_iff]

/-- `E.hammingMinWeight` is positive iff `E` is nonempty and avoids `0`. -/
@[simp] theorem hammingMinWeight_pos_iff : 0 < E.hammingMinWeight ↔ E.Nonempty ∧ 0 ∉ E := by
  refine ⟨fun hpos ↦ ⟨?_, fun h0 ↦ absurd (hammingMinWeight_le h0) (by simp [hpos.ne'])⟩, ?_⟩
  · rcases E.eq_empty_or_nonempty with rfl | hne <;> [simp at hpos; exact hne]
  · rintro ⟨hne, h0⟩; rw [Nat.pos_iff_ne_zero]; intro hz
    obtain ⟨x, hx, hw⟩ := exists_mem_hammingNorm_eq_hammingMinWeight hne
    rw [hz, hammingNorm_eq_zero] at hw; exact h0 (hw ▸ hx)

/-- Anti-monotonicity of minimum Hamming weight: if `∅ ≠ E₁ ⊆ E₂`, then
`E₂.hammingMinWeight ≤ E₁.hammingMinWeight`. -/
theorem hammingMinWeight_anti (hE₁ : E₁.Nonempty) (hSub : E₁ ⊆ E₂) :
    E₂.hammingMinWeight ≤ E₁.hammingMinWeight := by
  rw [← Nat.cast_le (α := ℕ∞), ← hammingMinWeightENat_eq_coe hE₁,
    ← hammingMinWeightENat_eq_coe (hE₁.mono hSub)]
  exact hammingMinWeightENat_antitone hSub

end General

section HammingMinDistENat

variable {ι : Type*} {β : ι → Type*} [Fintype ι] [∀ i, DecidableEq (β i)]

/-- The extended-natural Hamming minimum distance of a set of words (`⊤` on subsingletons). -/
noncomputable def hammingMinDistENat (C : Set (∀ i, β i)) : ℕ∞ :=
  sInf {d : ℕ∞ | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ (hammingDist x y : ℕ∞) = d}

/-- Definitional expansion of `Set.hammingMinDistENat`. -/
theorem hammingMinDistENat_def (C : Set (∀ i, β i)) : hammingMinDistENat C =
    sInf {d : ℕ∞ | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ (hammingDist x y : ℕ∞) = d} := by rfl

/-- `hammingMinDistENat C = ⊤` iff `C` is a subsingleton. -/
theorem hammingMinDistENat_eq_top_iff {C : Set (∀ i, β i)} :
    hammingMinDistENat C = ⊤ ↔ C.Subsingleton := by
  rw [hammingMinDistENat_def, sInf_eq_top]
  exact ⟨fun h x hx y hy ↦ by_contra fun hxy ↦ ENat.natCast_ne_top _ (h _ ⟨x, hx, y, hy, hxy, rfl⟩),
    fun h _ ⟨x, hx, y, hy, hxy, _⟩ ↦ absurd (h hx hy) hxy⟩

@[simp] theorem hammingMinDistENat_empty : hammingMinDistENat (∅ : Set (∀ i, β i)) = ⊤ :=
  hammingMinDistENat_eq_top_iff.mpr Set.subsingleton_empty
@[simp] theorem hammingMinDistENat_singleton (x : ∀ i, β i) :
    hammingMinDistENat ({x} : Set (∀ i, β i)) = ⊤ :=
  hammingMinDistENat_eq_top_iff.mpr Set.subsingleton_singleton

/-- Every pair of distinct elements of `C` upper-bounds `hammingMinDistENat C`. -/
theorem hammingMinDistENat_le {C : Set (∀ i, β i)} {x y : ∀ i, β i}
    (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) : hammingMinDistENat C ≤ hammingDist x y :=
  sInf_le ⟨x, hx, y, hy, hxy, rfl⟩

/-- Lower-bound characterization of `hammingMinDistENat C` without nontriviality hypotheses. -/
theorem le_hammingMinDistENat_iff {C : Set (∀ i, β i)} {d : ℕ∞} :
    d ≤ hammingMinDistENat C ↔ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y := by
  rw [hammingMinDistENat_def, le_sInf_iff]
  exact ⟨fun h x hx y hy hxy ↦ h _ ⟨x, hx, y, hy, hxy, rfl⟩,
    fun h _ ⟨x, hx, y, hy, hxy, hdx⟩ ↦ hdx ▸ h x hx y hy hxy⟩

/-- Monotonicity of `hammingMinDistENat` under set inclusion (reversed). -/
theorem hammingMinDistENat_antitone {C D : Set (∀ i, β i)} (hCD : C ⊆ D) :
    hammingMinDistENat D ≤ hammingMinDistENat C :=
  le_hammingMinDistENat_iff.mpr fun _ hx _ hy hxy ↦ hammingMinDistENat_le (hCD hx) (hCD hy) hxy

/-- On nontrivial codes, `hammingMinDistENat` agrees with `(hammingMinDist C : ℕ∞)`. -/
theorem hammingMinDistENat_eq_coe {C : Set (∀ i, β i)} (hC : C.Nontrivial) :
    hammingMinDistENat C = (hammingMinDist C : ℕ∞) := by
  refine le_antisymm ?_ (le_hammingMinDistENat_iff.mpr fun _ hx _ hy hxy ↦
    Nat.cast_le.mpr (hammingMinDist_le hx hy hxy))
  obtain ⟨x, hx, y, hy, hxy, hdist⟩ := exists_hammingDist_eq_hammingMinDist hC
  exact hdist ▸ hammingMinDistENat_le hx hy hxy

/-- For linear codes, `hammingMinDistENat` equals `((E : Set _) \ {0}).hammingMinWeightENat`. -/
theorem hammingMinDistENat_eq_hammingMinWeightENat {R : Type*} [Ring R] [DecidableEq R]
    (E : Submodule R (ι → R)) :
    hammingMinDistENat (E : Set (ι → R)) = ((E : Set (ι → R)) \ {0}).hammingMinWeightENat := by
  refine le_antisymm ?_ (le_hammingMinDistENat_iff.mpr fun x hx y hy hxy ↦ ?_)
  · rw [le_hammingMinWeightENat_iff]; rintro x ⟨hx, hx0⟩
    simpa [hammingDist_zero_right] using hammingMinDistENat_le (C := (E : Set _)) hx E.zero_mem hx0
  · have hle := hammingMinWeightENat_le (E := (E : Set (ι → R)) \ {0})
      ⟨E.sub_mem hy hx, sub_ne_zero.mpr hxy.symm⟩
    rwa [hammingDist_eq_hammingNorm, neg_add_eq_sub]

/-- For linear codes, `hammingMinDistENat` is the infimum of nonzero codeword weights. -/
theorem hammingMinDistENat_eq_sInf_hammingNorm {R : Type*} [Ring R] [DecidableEq R]
    (E : Submodule R (ι → R)) : hammingMinDistENat (E : Set (ι → R)) =
      sInf {d : ℕ∞ | ∃ x ∈ E, x ≠ 0 ∧ (hammingNorm x : ℕ∞) = d} := by
  rw [hammingMinDistENat_eq_hammingMinWeightENat, hammingMinWeightENat_def]; congr 1; ext d
  simp [and_assoc]

/-- Lower bound for `hammingMinDistENat` of a linear code via nonzero codeword weights. -/
theorem le_hammingMinDistENat_iff_hammingNorm {R : Type*} [Ring R] [DecidableEq R]
    {E : Submodule R (ι → R)} {d : ℕ∞} :
    d ≤ hammingMinDistENat (E : Set (ι → R)) ↔ ∀ x ∈ E, x ≠ 0 → d ≤ hammingNorm x := by
  rw [hammingMinDistENat_eq_hammingMinWeightENat, le_hammingMinWeightENat_iff]; simp [and_imp]

end HammingMinDistENat

section AdditiveAndLinear
variable {ι : Type*} {β : ι → Type*} [Fintype ι] [∀ i, DecidableEq (β i)] [∀ i, AddGroup (β i)]
@[simp] theorem hammingMinWeight_diff_singleton_zero_addSubgroup (C : AddSubgroup (∀ i, β i)) :
    ((C : Set (∀ i, β i)) \ {0}).hammingMinWeight = (C : Set (∀ i, β i)).hammingMinDist := by
  rw [hammingMinWeight_def, hammingMinDist_eq_sInf_hammingNorm]; congr 1; ext d; simp [and_assoc]
end AdditiveAndLinear

section LinearCode
variable {R ι : Type*} [Ring R] [Fintype ι] [DecidableEq R]
@[simp] theorem hammingMinWeight_diff_singleton_zero (C : TauCeti.LinearCode R ι) :
    ((C : Set (ι → R)) \ {0}).hammingMinWeight = (C : Set (ι → R)).hammingMinDist :=
  hammingMinWeight_diff_singleton_zero_addSubgroup C.toAddSubgroup
theorem one_le_hammingMinWeight_diff_of_lt {C₁ C₂ : TauCeti.LinearCode R ι} (h : C₁ < C₂) :
    1 ≤ ((C₂ : Set (ι → R)) \ C₁).hammingMinWeight :=
  Nat.succ_le_of_lt <| hammingMinWeight_pos_iff.mpr
    ⟨Submodule.coe_diff_nonempty_of_lt h, fun h0 ↦ h0.2 C₁.zero_mem⟩
theorem hammingMinDist_le_hammingMinWeight_diff {C₁ C₂ : TauCeti.LinearCode R ι} (h : C₁ < C₂) :
    (C₂ : Set (ι → R)).hammingMinDist ≤ ((C₂ : Set (ι → R)) \ C₁).hammingMinWeight := by
  rw [← hammingMinWeight_diff_singleton_zero C₂]
  exact hammingMinWeight_anti (Submodule.coe_diff_nonempty_of_lt h) fun x ⟨hx₂, hx₁⟩ ↦
    ⟨hx₂, fun hx0 ↦ hx₁ ((mem_singleton_iff.mp hx0) ▸ C₁.zero_mem)⟩

/-- Whenever `C₁ = ⊥` or `d(C₂) < d(C₁)`, `((C₂ : Set _) \ C₁).hammingMinWeight = d(C₂)`. -/
theorem hammingMinWeight_diff_eq_hammingMinDist_of_lt {C₁ C₂ : TauCeti.LinearCode R ι}
    (hDist : C₁ = ⊥ ∨
      (C₂ : Set (ι → R)).hammingMinDist < (C₁ : Set (ι → R)).hammingMinDist) :
    ((C₂ : Set (ι → R)) \ C₁).hammingMinWeight = (C₂ : Set (ι → R)).hammingMinDist := by
  rcases eq_or_ne C₂ ⊥ with rfl | hC₂
  · have hEmpty : ({0} : Set (ι → R)) \ C₁ = ∅ :=
      eq_empty_of_forall_notMem fun x ⟨hx0, hx1⟩ ↦ hx1 ((by simpa using hx0 : x = 0) ▸ C₁.zero_mem)
    simp [hEmpty]
  · rcases hDist with rfl | hlt
    · simp
    · have hC₂Add : C₂.toAddSubgroup ≠ ⊥ := fun hbot ↦
        hC₂ (Submodule.ext fun x ↦ AddSubgroup.ext_iff.mp hbot x)
      obtain ⟨x, hx₂, hx0, hw⟩ :=
        exists_hammingNorm_eq_hammingMinDist (E := C₂.toAddSubgroup) hC₂Add
      have hx₁ : x ∉ C₁ := fun hx₁ ↦ by
        have hle := hammingMinDist_le_hammingNorm (C := (C₁ : Set (ι → R))) C₁.zero_mem hx₁ hx0
        change hammingNorm x = (C₂ : Set (ι → R)).hammingMinDist at hw; omega
      refine le_antisymm (hw ▸ hammingMinWeight_le ⟨hx₂, hx₁⟩) ?_
      rw [← hammingMinWeight_diff_singleton_zero C₂]
      exact hammingMinWeight_anti ⟨x, ⟨hx₂, hx₁⟩⟩ fun y ⟨hy₂, hy₁⟩ ↦
        ⟨hy₂, fun hy0 ↦ hy₁ ((mem_singleton_iff.mp hy0) ▸ C₁.zero_mem)⟩

end LinearCode

end Set

/-! ### 2. Qudit Hilbert space, Weyl–Heisenberg Pauli operators, and local site support -/

namespace Coding

open TauCeti

/-- The $n$-qudit complex Hilbert space $\ell^2(\iota \to F, \mathbb{C})$. -/
abbrev QuditSpace (F ι : Type*) : Type _ := EuclideanSpace ℂ (ι → F)

section PauliSupportAndWeight

variable {F ι : Type*} [Zero F] [Fintype ι] [DecidableEq F]

/-- The symplectic support of `(a, b)`, consisting of all sites `i` with `a i ≠ 0` or `b i ≠ 0`. -/
def pauliSupport (a b : ι → F) : Finset ι := Finset.univ.filter fun i ↦ a i ≠ 0 ∨ b i ≠ 0

/-- Definitional expansion of `Coding.pauliSupport`. -/
theorem pauliSupport_def (a b : ι → F) :
    pauliSupport a b = Finset.univ.filter fun i ↦ a i ≠ 0 ∨ b i ≠ 0 := by rfl

@[simp, grind =] theorem mem_pauliSupport_iff {a b : ι → F} {i : ι} :
    i ∈ pauliSupport a b ↔ a i ≠ 0 ∨ b i ≠ 0 := by simp [pauliSupport_def]
theorem pauliSupport_comm (a b : ι → F) : pauliSupport a b = pauliSupport b a := by
  ext i; simp [or_comm]
@[simp] theorem pauliSupport_zero_zero : pauliSupport (0 : ι → F) 0 = ∅ := by ext i; simp

/-- The symplectic Pauli weight `#(pauliSupport a b)`. -/
def pauliWeight (a b : ι → F) : ℕ := #(pauliSupport a b)

/-- Definitional expansion of `Coding.pauliWeight`. -/
theorem pauliWeight_def (a b : ι → F) : pauliWeight a b = #(pauliSupport a b) := by rfl

@[simp] theorem pauliWeight_zero_right (a : ι → F) : pauliWeight a 0 = hammingNorm a := by
  rw [pauliWeight_def, hammingNorm]; congr 1; ext i; simp
@[simp] theorem pauliWeight_zero_left (b : ι → F) : pauliWeight 0 b = hammingNorm b := by
  rw [pauliWeight_def, hammingNorm]; congr 1; ext i; simp
theorem pauliWeight_zero_zero : pauliWeight (0 : ι → F) 0 = 0 := by simp
@[simp] theorem pauliWeight_eq_zero_iff {a b : ι → F} : pauliWeight a b = 0 ↔ a = 0 ∧ b = 0 := by
  rw [pauliWeight_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  simp [funext_iff, forall_and]
theorem pauliWeight_comm (a b : ι → F) : pauliWeight a b = pauliWeight b a := by
  rw [pauliWeight_def, pauliWeight_def, pauliSupport_comm]
@[simp] theorem hammingNorm_le_pauliWeight_left (a b : ι → F) :
    hammingNorm a ≤ pauliWeight a b := by
  rw [hammingNorm, pauliWeight_def]
  exact Finset.card_le_card fun i hi ↦ mem_pauliSupport_iff.mpr (Or.inl (by simpa using hi))
@[simp] theorem hammingNorm_le_pauliWeight_right (a b : ι → F) :
    hammingNorm b ≤ pauliWeight a b := by
  rw [pauliWeight_comm]; exact hammingNorm_le_pauliWeight_left b a
theorem pauliWeight_le_card (a b : ι → F) : pauliWeight a b ≤ Fintype.card ι :=
  Finset.card_filter_le _ _

end PauliSupportAndWeight

section QuditPauli

variable {F ι : Type*} [Ring F] [Fintype ι]

/-- Generalized Pauli operator $(P_\psi(a, b) u)(x) = \psi(b \cdot x)\, u(x - a)$. -/
noncomputable def quditPauli (ψ : AddChar F ℂ) (a b : ι → F) :
    QuditSpace F ι →ₗ[ℂ] QuditSpace F ι where
  toFun u := WithLp.toLp 2 fun x ↦ ψ (b ⬝ᵥ x) * u.ofLp (x - a)
  map_add' u v := by ext x; simp [mul_add]
  map_smul' c u := by ext x; simp [mul_left_comm]

theorem quditPauli_def (ψ : AddChar F ℂ) (a b : ι → F) (u : QuditSpace F ι) :
    quditPauli ψ a b u = WithLp.toLp 2 fun x ↦ ψ (b ⬝ᵥ x) * u.ofLp (x - a) := by rfl
@[simp, grind =] theorem quditPauli_apply (ψ : AddChar F ℂ) (a b : ι → F)
    (u : QuditSpace F ι) (x : ι → F) :
    (quditPauli ψ a b u).ofLp x = ψ (b ⬝ᵥ x) * u.ofLp (x - a) := by rfl
@[simp] theorem quditPauli_zero_zero (ψ : AddChar F ℂ) :
    quditPauli ψ (0 : ι → F) 0 = LinearMap.id := by ext u x; simp

/-- Action of `quditPauli ψ a b` on a computational basis ket `EuclideanSpace.single z 1`. -/
theorem quditPauli_single [DecidableEq F] (ψ : AddChar F ℂ) (a b z : ι → F) :
    quditPauli ψ a b (EuclideanSpace.single z (1 : ℂ)) =
      ψ (b ⬝ᵥ (z + a)) • EuclideanSpace.single (z + a) (1 : ℂ) := by
  ext x; simp only [quditPauli_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  by_cases h : x - a = z
  · subst h; simp
  · simp [h, show x ≠ z + a from fun heq ↦ h (by rw [heq, add_sub_cancel_right])]

/-- Weyl–Heisenberg composition law:
$P_\psi(a_1, b_1) \circ P_\psi(a_2, b_2) = \psi(- b_2 \cdot a_1)\, P_\psi(a_1 + a_2, b_1 + b_2)$. -/
theorem quditPauli_comp_quditPauli (ψ : AddChar F ℂ) (a₁ b₁ a₂ b₂ : ι → F) :
    (quditPauli ψ a₁ b₁).comp (quditPauli ψ a₂ b₂) =
      ψ (-(b₂ ⬝ᵥ a₁)) • quditPauli ψ (a₁ + a₂) (b₁ + b₂) := by
  ext u x; simp only [LinearMap.comp_apply, quditPauli_apply, LinearMap.smul_apply,
    PiLp.smul_apply, smul_eq_mul, sub_sub]
  have hdot : -(b₂ ⬝ᵥ a₁) + (b₁ + b₂) ⬝ᵥ x = b₁ ⬝ᵥ x + b₂ ⬝ᵥ (x - a₁) := by
    rw [add_dotProduct, dotProduct_sub]; abel
  rw [← mul_assoc, ← ψ.map_add_eq_mul, ← hdot, ψ.map_add_eq_mul, mul_assoc]

/-- Generalized Pauli operators `quditPauli ψ a b` are unitary on `QuditSpace F ι`. -/
theorem inner_quditPauli [Fintype F] [DecidableEq ι] (ψ : AddChar F ℂ) (a b : ι → F)
    (u v : QuditSpace F ι) : ⟪quditPauli ψ a b u, quditPauli ψ a b v⟫_ℂ = ⟪u, v⟫_ℂ := by
  have hunit : ∀ t : F, starRingEnd ℂ (ψ t) * ψ t = 1 := fun t ↦ by
    obtain ⟨n, hn, hnt⟩ := (isOfFinAddOrder_of_finite t).exists_nsmul_eq_zero
    have hnorm : ‖ψ t‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp
      (by rw [← norm_pow, ← ψ.map_nsmul_eq_pow, hnt, ψ.map_zero_eq_one, norm_one])
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
  simp only [PiLp.inner_apply, quditPauli_apply, RCLike.inner_apply, map_mul]
  calc ∑ x : ι → F, (ψ (b ⬝ᵥ x) * v.ofLp (x - a)) *
        (starRingEnd ℂ (ψ (b ⬝ᵥ x)) * starRingEnd ℂ (u.ofLp (x - a)))
      = ∑ x : ι → F, v.ofLp (x - a) * starRingEnd ℂ (u.ofLp (x - a)) :=
        Finset.sum_congr rfl fun x _ ↦ by
          rw [mul_mul_mul_comm _ (v.ofLp _), mul_comm (ψ _), hunit, one_mul]
    _ = ∑ x : ι → F, v.ofLp x * starRingEnd ℂ (u.ofLp x) :=
        Equiv.sum_comp (Equiv.subRight a) fun y ↦ v.ofLp y * starRingEnd ℂ (u.ofLp y)

/-- Twisted symplectic commutation law for generalized Pauli operators over a commutative ring. -/
theorem quditPauli_comm_quditPauli {F : Type*} [CommRing F] (ψ : AddChar F ℂ)
    (a₁ b₁ a₂ b₂ : ι → F) : (quditPauli ψ a₁ b₁).comp (quditPauli ψ a₂ b₂) =
      ψ (b₁ ⬝ᵥ a₂ - b₂ ⬝ᵥ a₁) • (quditPauli ψ a₂ b₂).comp (quditPauli ψ a₁ b₁) := by
  rw [quditPauli_comp_quditPauli, quditPauli_comp_quditPauli, add_comm a₂ a₁, add_comm b₂ b₁,
    smul_smul, ← ψ.map_add_eq_mul, show b₁ ⬝ᵥ a₂ - b₂ ⬝ᵥ a₁ + -(b₁ ⬝ᵥ a₂) = -(b₂ ⬝ᵥ a₁) by abel]

end QuditPauli

section StdQuditPauli

variable {F ι : Type*} [Field F] [Finite F] [Fintype ι]

/-- Standard generalized Pauli operator on `QuditSpace F ι` via `primitiveChar_to_Complex F`. -/
noncomputable def stdQuditPauli (a b : ι → F) : QuditSpace F ι →ₗ[ℂ] QuditSpace F ι :=
  quditPauli (AddChar.FiniteField.primitiveChar_to_Complex F) a b

theorem stdQuditPauli_def (a b : ι → F) :
    stdQuditPauli a b = quditPauli (AddChar.FiniteField.primitiveChar_to_Complex F) a b := by rfl
@[simp, grind =] theorem stdQuditPauli_apply (a b : ι → F) (u : QuditSpace F ι) (x : ι → F) :
    (stdQuditPauli a b u).ofLp x =
      AddChar.FiniteField.primitiveChar_to_Complex F (b ⬝ᵥ x) * u.ofLp (x - a) := by rfl
@[simp] theorem stdQuditPauli_zero_zero : stdQuditPauli (0 : ι → F) 0 = LinearMap.id :=
  quditPauli_zero_zero _
theorem inner_stdQuditPauli [Fintype F] [DecidableEq ι] (a b : ι → F) (u v : QuditSpace F ι) :
    ⟪stdQuditPauli a b u, stdQuditPauli a b v⟫_ℂ = ⟪u, v⟫_ℂ := inner_quditPauli _ a b u v

end StdQuditPauli

section BinaryQubitBridge

/-- Over `ZMod 2`, the canonical primitive additive character evaluates to `(-1) ^ x.val`. -/
@[simp] theorem primitiveChar_to_Complex_zmodTwo (x : ZMod 2) :
    AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2) x = (-1 : ℂ) ^ x.val := by
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2)
  have h1_sq : ψ 1 ^ 2 = 1 := by
    rw [sq, ← ψ.map_add_eq_mul, show (1 + 1 : ZMod 2) = 0 by decide, ψ.map_zero_eq_one]
  have h1_ne : ψ 1 ≠ 1 := fun h1_eq ↦ by
    obtain ⟨t, ht⟩ := AddChar.ne_one_iff.mp
      (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive (ZMod 2)
        (by decide : (1 : ZMod 2) ≠ 0))
    rcases (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) t with rfl | rfl <;>
      simp [h1_eq, ψ, ψ.map_zero_eq_one] at ht
  have h1 : ψ 1 = -1 := (sq_eq_one_iff.mp h1_sq).resolve_left h1_ne
  rcases (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) x with rfl | rfl <;>
    simp [ψ, h1, ψ.map_zero_eq_one, ZMod.val_one]

/-- Canonical equivalence `ZMod 2 ≃ Bool` sending `0 ↦ false` and `1 ↦ true`. -/
@[expose] def zmodTwoEquivBool : ZMod 2 ≃ Bool where
  toFun x := decide (x ≠ 0)
  invFun b := if b then 1 else 0
  left_inv x := by revert x; decide
  right_inv b := by cases b <;> decide

@[simp] theorem zmodTwoEquivBool_zero : zmodTwoEquivBool 0 = false := by decide
@[simp] theorem zmodTwoEquivBool_one : zmodTwoEquivBool 1 = true := by decide
@[simp] theorem zmodTwoEquivBool_symm_false : zmodTwoEquivBool.symm false = 0 := by decide
@[simp] theorem zmodTwoEquivBool_symm_true : zmodTwoEquivBool.symm true = 1 := by decide

/-- Canonical unitary isomorphism `QuditSpace (ZMod 2) ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι → Bool)`. -/
noncomputable def quditZModTwoEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] :
    QuditSpace (ZMod 2) ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι → Bool) where
  toFun u := WithLp.toLp 2 fun x ↦ u.ofLp (fun i ↦ zmodTwoEquivBool.symm (x i))
  invFun v := WithLp.toLp 2 fun y ↦ v.ofLp (fun i ↦ zmodTwoEquivBool (y i))
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv u := by ext y; simp
  right_inv v := by ext x; simp
  norm_map' u := by
    let e : (ι → Bool) ≃ (ι → ZMod 2) := Equiv.piCongrRight fun _ ↦ zmodTwoEquivBool.symm
    simp only [EuclideanSpace.norm_eq]; congr 1; exact e.sum_comp fun y ↦ ‖u.ofLp y‖ ^ 2

@[simp, grind =] theorem quditZModTwoEquiv_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : QuditSpace (ZMod 2) ι) (x : ι → Bool) :
    (quditZModTwoEquiv ι u).ofLp x = u.ofLp (fun i ↦ zmodTwoEquivBool.symm (x i)) := by
  unfold quditZModTwoEquiv; rfl
@[simp, grind =] theorem quditZModTwoEquiv_symm_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℂ (ι → Bool)) (y : ι → ZMod 2) :
    ((quditZModTwoEquiv ι).symm v).ofLp y = v.ofLp (fun i ↦ zmodTwoEquivBool (y i)) := by
  unfold quditZModTwoEquiv; rfl

end BinaryQubitBridge

section LocalSiteSupport

variable {F ι : Type*} [Fintype F] [Fintype ι] [DecidableEq ι] [DecidableEq F]

/-- A linear operator `E` on `QuditSpace F ι` is *supported on the site subset* `S` if its
computational-basis matrix entries vanish when input and output differ outside `S` and depend only
on the restrictions to `S` when they agree outside `S`. -/
def IsSupportedOnSites (S : Finset ι) (E : QuditSpace F ι →ₗ[ℂ] QuditSpace F ι) : Prop :=
  (∀ x y : ι → F, (∃ i ∉ S, x i ≠ y i) →
    ⟪EuclideanSpace.single y (1 : ℂ), E (EuclideanSpace.single x (1 : ℂ))⟫_ℂ = 0) ∧
  (∀ x x' y y' : ι → F,
    (∀ i ∈ S, x i = x' i ∧ y i = y' i) → (∀ i ∉ S, x i = y i ∧ x' i = y' i) →
    ⟪EuclideanSpace.single y (1 : ℂ), E (EuclideanSpace.single x (1 : ℂ))⟫_ℂ =
      ⟪EuclideanSpace.single y' (1 : ℂ), E (EuclideanSpace.single x' (1 : ℂ))⟫_ℂ)

/-- Unfolding characterization of `Coding.IsSupportedOnSites`. -/
theorem isSupportedOnSites_iff {S : Finset ι} {E : QuditSpace F ι →ₗ[ℂ] QuditSpace F ι} :
    IsSupportedOnSites S E ↔
      (∀ x y : ι → F, (∃ i ∉ S, x i ≠ y i) →
        ⟪EuclideanSpace.single y (1 : ℂ), E (EuclideanSpace.single x (1 : ℂ))⟫_ℂ = 0) ∧
      (∀ x x' y y' : ι → F,
        (∀ i ∈ S, x i = x' i ∧ y i = y' i) → (∀ i ∉ S, x i = y i ∧ x' i = y' i) →
        ⟪EuclideanSpace.single y (1 : ℂ), E (EuclideanSpace.single x (1 : ℂ))⟫_ℂ =
          ⟪EuclideanSpace.single y' (1 : ℂ), E (EuclideanSpace.single x' (1 : ℂ))⟫_ℂ) := Iff.rfl

private lemma inner_single_map_single (E : QuditSpace F ι →ₗ[ℂ] QuditSpace F ι) (x y : ι → F) :
    ⟪EuclideanSpace.single y (1 : ℂ), E (EuclideanSpace.single x (1 : ℂ))⟫_ℂ =
      (E (EuclideanSpace.single x (1 : ℂ))).ofLp y := by
  rw [EuclideanSpace.inner_single_left, map_one, one_mul]
@[simp] theorem isSupportedOnSites_zero (S : Finset ι) :
    IsSupportedOnSites S (0 : QuditSpace F ι →ₗ[ℂ] QuditSpace F ι) :=
  ⟨fun _ _ _ ↦ by simp, fun _ _ _ _ _ _ ↦ by simp⟩
theorem IsSupportedOnSites.add {S : Finset ι} {E₁ E₂ : QuditSpace F ι →ₗ[ℂ] QuditSpace F ι}
    (h₁ : IsSupportedOnSites S E₁) (h₂ : IsSupportedOnSites S E₂) :
    IsSupportedOnSites S (E₁ + E₂) :=
  ⟨fun x y hxy ↦ by simp [inner_add_right, h₁.1 x y hxy, h₂.1 x y hxy],
   fun x x' y y' hin hout ↦ by
     simp [inner_add_right, h₁.2 x x' y y' hin hout, h₂.2 x x' y y' hin hout]⟩
theorem IsSupportedOnSites.smul {S : Finset ι} {E : QuditSpace F ι →ₗ[ℂ] QuditSpace F ι}
    (c : ℂ) (h : IsSupportedOnSites S E) : IsSupportedOnSites S (c • E) :=
  ⟨fun x y hxy ↦ by simp [inner_smul_right, h.1 x y hxy],
   fun x x' y y' hin hout ↦ by simp [inner_smul_right, h.2 x x' y y' hin hout]⟩

/-- Site support is monotone with respect to enlarging the site subset. -/
theorem IsSupportedOnSites.mono {S₁ S₂ : Finset ι} {E : QuditSpace F ι →ₗ[ℂ] QuditSpace F ι}
    (hSub : S₁ ⊆ S₂) (hE : IsSupportedOnSites S₁ E) : IsSupportedOnSites S₂ E := by
  refine ⟨fun x y ⟨i, hi, hne⟩ ↦ hE.1 x y ⟨i, fun hi₁ ↦ hi (hSub hi₁), hne⟩,
    fun x x' y y' hin hout ↦ ?_⟩
  by_cases hdiff : ∃ i ∈ S₂, i ∉ S₁ ∧ x i ≠ y i
  · obtain ⟨i, hi₂, hi₁, hne⟩ := hdiff
    have hne' : x' i ≠ y' i := by rw [← (hin i hi₂).1, ← (hin i hi₂).2]; exact hne
    rw [hE.1 x y ⟨i, hi₁, hne⟩, hE.1 x' y' ⟨i, hi₁, hne'⟩]
  · push Not at hdiff
    refine hE.2 x x' y y' (fun i hi₁ ↦ hin i (hSub hi₁)) fun i hi₁ ↦ ?_
    by_cases hi₂ : i ∈ S₂
    · exact ⟨hdiff i hi₂ hi₁, (hin i hi₂).1.symm.trans ((hdiff i hi₂ hi₁).trans (hin i hi₂).2)⟩
    · exact hout i hi₂

end LocalSiteSupport

section FourierLocalSpan

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [DecidableEq F]

/-- Every `quditPauli ψ a b` with `pauliSupport a b ⊆ S` is supported on `S`. -/
theorem isSupportedOnSites_quditPauli (ψ : AddChar F ℂ) {S : Finset ι} {a b : ι → F}
    (hS : pauliSupport a b ⊆ S) : IsSupportedOnSites S (quditPauli ψ a b) := by
  have ha0 : ∀ i ∉ S, a i = 0 :=
    fun i hi ↦ by_contra fun h ↦ hi (hS (mem_pauliSupport_iff.mpr (.inl h)))
  have hb0 : ∀ i ∉ S, b i = 0 :=
    fun i hi ↦ by_contra fun h ↦ hi (hS (mem_pauliSupport_iff.mpr (.inr h)))
  refine ⟨fun x y ⟨i, hi, hne⟩ ↦ ?_, fun x x' y y' hin hout ↦ ?_⟩
  · rw [inner_single_map_single, quditPauli_apply, PiLp.single_apply]
    simp [show y - a ≠ x from
      fun heq ↦ hne <| by have hc := congr_fun heq i; simp [ha0 i hi] at hc; exact hc.symm]
  · rw [inner_single_map_single, inner_single_map_single, quditPauli_apply, quditPauli_apply,
      PiLp.single_apply, PiLp.single_apply]
    have heq_cond : (y - a = x) ↔ (y' - a = x') := by
      simp only [funext_iff, Pi.sub_apply]; refine forall_congr' fun i ↦ ?_
      by_cases hi : i ∈ S
      · rw [(hin i hi).1, (hin i hi).2]
      · simp [ha0 i hi, (hout i hi).1, (hout i hi).2]
    have hbdot : b ⬝ᵥ y = b ⬝ᵥ y' := Finset.sum_congr rfl fun i _ ↦
      if hi : i ∈ S then by rw [(hin i hi).2] else by simp [hb0 i hi]
    by_cases hyx : y - a = x
    · simp [hyx, heq_cond.mp hyx, hbdot]
    · simp [hyx, mt heq_cond.mpr hyx]

/-- Every `stdQuditPauli a b` is supported on `pauliSupport a b`. -/
theorem isSupportedOnSites_stdQuditPauli (a b : ι → F) :
    IsSupportedOnSites (pauliSupport a b) (stdQuditPauli a b) :=
  isSupportedOnSites_quditPauli _ Finset.Subset.rfl

private noncomputable def pauliFourierCoeff (ψ : AddChar F ℂ)
    (E : QuditSpace F ι →ₗ[ℂ] QuditSpace F ι) (a b : ι → F) : ℂ :=
  ((Fintype.card F : ℂ) ^ Fintype.card ι)⁻¹ * ∑ z : ι → F, ψ (-(b ⬝ᵥ z)) *
    ⟪EuclideanSpace.single z (1 : ℂ), E (EuclideanSpace.single (z - a) (1 : ℂ))⟫_ℂ

private lemma sum_pauliFourierCoeff_mul {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    (E : QuditSpace F ι →ₗ[ℂ] QuditSpace F ι) (a y : ι → F) :
    ∑ b : ι → F, pauliFourierCoeff ψ E a b * ψ (b ⬝ᵥ y) =
      ⟪EuclideanSpace.single y (1 : ℂ), E (EuclideanSpace.single (y - a) (1 : ℂ))⟫_ℂ := by
  have hcard : ((Fintype.card F : ℂ) ^ Fintype.card ι) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  unfold pauliFourierCoeff; simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ z : ι → F, (∑ b : ι → F, ψ (-(b ⬝ᵥ z)) *
      ⟪EuclideanSpace.single z (1 : ℂ), E (EuclideanSpace.single (z - a) (1 : ℂ))⟫_ℂ *
      ψ (b ⬝ᵥ y)) = ⟪EuclideanSpace.single z (1 : ℂ), E (EuclideanSpace.single (z - a) (1 : ℂ))⟫_ℂ *
        ∑ b : ι → F, ψ ((y - z) ⬝ᵥ b) := fun z ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [show (y - z) ⬝ᵥ b = -(b ⬝ᵥ z) + b ⬝ᵥ y by rw [dotProduct_comm, dotProduct_sub]; abel,
      ψ.map_add_eq_mul]; ring
  simp_rw [hinner, AddChar.sum_apply_dotProduct hψ, mul_ite, mul_zero, sub_eq_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [mul_comm _ ((Fintype.card F : ℂ) ^ Fintype.card ι), inv_mul_cancel_left₀ hcard]

private lemma eq_sum_pauliFourierCoeff {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    (E : QuditSpace F ι →ₗ[ℂ] QuditSpace F ι) :
    E = ∑ a : ι → F, ∑ b : ι → F, pauliFourierCoeff ψ E a b • quditPauli ψ a b := by
  ext u y
  have hu : u = ∑ x : ι → F, u.ofLp x • EuclideanSpace.single x (1 : ℂ) := by
    ext z; change (EuclideanSpace.projₗ z) u = (EuclideanSpace.projₗ z) _
    rw [map_sum]; simp [EuclideanSpace.projₗ]
  have hlhs : (E u).ofLp y = ∑ x : ι → F, u.ofLp x *
      ⟪EuclideanSpace.single y (1 : ℂ), E (EuclideanSpace.single x (1 : ℂ))⟫_ℂ := by
    conv_lhs => rw [hu, map_sum]
    change (EuclideanSpace.projₗ y) _ = _; rw [map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [LinearMap.map_smul, EuclideanSpace.projₗ, PiLp.projₗ_apply, PiLp.smul_apply, smul_eq_mul,
      inner_single_map_single]
  have hrhs : ((∑ a : ι → F, ∑ b : ι → F, pauliFourierCoeff ψ E a b • quditPauli ψ a b) u).ofLp y =
      ∑ a : ι → F, (∑ b : ι → F, pauliFourierCoeff ψ E a b * ψ (b ⬝ᵥ y)) * u.ofLp (y - a) := by
    rw [LinearMap.sum_apply]; change (EuclideanSpace.projₗ y) _ = _; rw [map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [LinearMap.sum_apply, map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [LinearMap.smul_apply, EuclideanSpace.projₗ, PiLp.projₗ_apply, PiLp.smul_apply,
      quditPauli_apply, smul_eq_mul]; ring
  rw [hlhs, hrhs]; simp_rw [sum_pauliFourierCoeff_mul hψ]; rw [← (Equiv.subLeft y).sum_comp]
  exact Finset.sum_congr rfl fun x _ ↦ by simp [Equiv.subLeft_apply, mul_comm]

private lemma pauliFourierCoeff_eq_zero_of_not_subset {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    {S : Finset ι} {E : QuditSpace F ι →ₗ[ℂ] QuditSpace F ι} (hE : IsSupportedOnSites S E)
    {a b : ι → F} (hnot : ¬ pauliSupport a b ⊆ S) : pauliFourierCoeff ψ E a b = 0 := by
  unfold pauliFourierCoeff
  let M : (ι → F) → ℂ := fun z ↦
    ⟪EuclideanSpace.single z (1 : ℂ), E (EuclideanSpace.single (z - a) (1 : ℂ))⟫_ℂ
  change ((Fintype.card F : ℂ) ^ Fintype.card ι)⁻¹ * ∑ z : ι → F, ψ (-(b ⬝ᵥ z)) * M z = 0
  by_cases ha : ∃ i₀ ∉ S, a i₀ ≠ 0
  · obtain ⟨i₀, hi₀, hai₀⟩ := ha
    simp [show ∀ z : ι → F, M z = 0 from
      fun z ↦ hE.1 (z - a) z ⟨i₀, hi₀, fun h ↦ hai₀ (sub_eq_self.mp h)⟩]
  · push Not at ha; obtain ⟨i₀, hi₀_supp, hi₀S⟩ := Finset.not_subset.mp hnot
    have hb : b i₀ ≠ 0 := (mem_pauliSupport_iff.mp hi₀_supp).resolve_left (not_not.mpr (ha i₀ hi₀S))
    obtain ⟨t, ht⟩ := AddChar.ne_one_iff.mp (hψ (neg_ne_zero.mpr hb))
    rw [AddChar.mulShift_apply] at ht; let w : ι → F := Pi.single i₀ t
    have hshift : ∀ z : ι → F, M z = M (z + w) := fun z ↦ hE.2 (z - a) (z + w - a) z (z + w)
      (fun i hi ↦ by simp [w, Pi.single_eq_of_ne (fun heq : i = i₀ ↦ hi₀S (heq ▸ hi))])
      (fun i hi ↦ by simp [ha i hi])
    have hT : (∑ z : ι → F, ψ (-(b ⬝ᵥ z)) * M z) =
        ψ (-b i₀ * t) * ∑ z : ι → F, ψ (-(b ⬝ᵥ z)) * M z := by
      conv_lhs => rw [← Fintype.sum_equiv (Equiv.addRight w)
        (fun z ↦ ψ (-(b ⬝ᵥ (z + w))) * M (z + w)) (fun z ↦ ψ (-(b ⬝ᵥ z)) * M z) (fun _ ↦ rfl)]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [← hshift z, show -(b ⬝ᵥ (z + w)) = -b i₀ * t + -(b ⬝ᵥ z) by
        rw [dotProduct_add, dotProduct_single]; ring, ψ.map_add_eq_mul, mul_assoc]
    have hmul : (ψ (-b i₀ * t) - 1) * ∑ z : ι → F, ψ (-(b ⬝ᵥ z)) * M z = 0 := by
      linear_combination hT.symm
    rw [(mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr ht), mul_zero]

/-- **Finite Fourier characterization of locally supported operators**: for any primitive additive
character `ψ` on a finite field `F`, `IsSupportedOnSites S E` holds iff `E` lies in the complex
span of `{quditPauli ψ a b | pauliSupport a b ⊆ S}`. -/
theorem isSupportedOnSites_iff_mem_span_quditPauli {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    (S : Finset ι) (E : QuditSpace F ι →ₗ[ℂ] QuditSpace F ι) :
    IsSupportedOnSites S E ↔
      E ∈ Submodule.span ℂ {P | ∃ a b : ι → F, pauliSupport a b ⊆ S ∧ quditPauli ψ a b = P} := by
  refine ⟨fun hE ↦ ?_, fun hmem ↦ ?_⟩
  · rw [eq_sum_pauliFourierCoeff hψ E]
    refine Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦ ?_
    by_cases hsub : pauliSupport a b ⊆ S
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, b, hsub, rfl⟩)
    · rw [pauliFourierCoeff_eq_zero_of_not_subset hψ hE hsub, zero_smul]; exact Submodule.zero_mem _
  · refine Submodule.span_induction ?_ (isSupportedOnSites_zero S)
      (fun _ _ _ _ ↦ IsSupportedOnSites.add) (fun c _ _ ↦ IsSupportedOnSites.smul c) hmem
    rintro P ⟨a, b, hsub, rfl⟩; exact isSupportedOnSites_quditPauli ψ hsub

/-- **Standard Pauli span characterization of local operators**: over a finite field `F`,
`IsSupportedOnSites S E` holds iff `E` belongs to the complex span of
`{stdQuditPauli a b | pauliSupport a b ⊆ S}`. -/
theorem isSupportedOnSites_iff_mem_span_stdQuditPauli (S : Finset ι)
    (E : QuditSpace F ι →ₗ[ℂ] QuditSpace F ι) :
    IsSupportedOnSites S E ↔
      E ∈ Submodule.span ℂ {P | ∃ a b : ι → F, pauliSupport a b ⊆ S ∧ stdQuditPauli a b = P} :=
  isSupportedOnSites_iff_mem_span_quditPauli
    (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F) S E

end FourierLocalSpan

/-! ### 3. Knill–Laflamme qudit quantum error-correcting codes -/

section KnillLaflamme

variable {F ι : Type*} [Fintype F] [Fintype ι] [DecidableEq ι] [DecidableEq F]

/-- A complex subspace `Q` of `QuditSpace F ι` is *$d$-error-detecting* (satisfies the
Knill–Laflamme $d$-criterion) if every operator `E` supported on fewer than `d` sites acts as a
scalar multiple of the identity when compressed to `Q`. -/
def IsQuantumErrorDetecting (Q : Submodule ℂ (QuditSpace F ι)) (d : ℕ) : Prop :=
  ∀ S : Finset ι, #S < d → ∀ E : QuditSpace F ι →ₗ[ℂ] QuditSpace F ι, IsSupportedOnSites S E →
    ∃ c : ℂ, ∀ u ∈ Q, ∀ v ∈ Q, ⟪u, E v⟫_ℂ = c * ⟪u, v⟫_ℂ

/-- Unfolding characterization of `Coding.IsQuantumErrorDetecting`. -/
theorem isQuantumErrorDetecting_iff {Q : Submodule ℂ (QuditSpace F ι)} {d : ℕ} :
    IsQuantumErrorDetecting Q d ↔ ∀ S : Finset ι, #S < d →
      ∀ E : QuditSpace F ι →ₗ[ℂ] QuditSpace F ι, IsSupportedOnSites S E →
        ∃ c : ℂ, ∀ u ∈ Q, ∀ v ∈ Q, ⟪u, E v⟫_ℂ = c * ⟪u, v⟫_ℂ := Iff.rfl

/-- Anti-monotonicity of `IsQuantumErrorDetecting` in the distance threshold `d`. -/
theorem IsQuantumErrorDetecting.mono {Q : Submodule ℂ (QuditSpace F ι)} {d₁ d₂ : ℕ}
    (hd : d₁ ≤ d₂) (hQ : IsQuantumErrorDetecting Q d₂) : IsQuantumErrorDetecting Q d₁ :=
  fun S hS E hE ↦ hQ S (hS.trans_le hd) E hE

@[simp] theorem isQuantumErrorDetecting_zero (Q : Submodule ℂ (QuditSpace F ι)) :
    IsQuantumErrorDetecting Q 0 := by simp [IsQuantumErrorDetecting]

/-- `Q` is an $\llbracket \lvert\iota\rvert, k, d \rrbracket_{\lvert F\rvert}$ qudit quantum code
if $\dim_{\mathbb{C}} Q = \lvert F\rvert^k$, $1 \le d$, and `Q` is $d$-error-detecting. -/
def IsQuditQuantumCode (Q : Submodule ℂ (QuditSpace F ι)) (k d : ℕ) : Prop :=
  Module.finrank ℂ Q = Fintype.card F ^ k ∧ 1 ≤ d ∧ IsQuantumErrorDetecting Q d

theorem isQuditQuantumCode_iff {Q : Submodule ℂ (QuditSpace F ι)} {k d : ℕ} :
    IsQuditQuantumCode Q k d ↔
      Module.finrank ℂ Q = Fintype.card F ^ k ∧ 1 ≤ d ∧ IsQuantumErrorDetecting Q d := Iff.rfl

theorem IsQuditQuantumCode.of_le {Q : Submodule ℂ (QuditSpace F ι)} {k d d' : ℕ}
    (hd' : 1 ≤ d') (hle : d' ≤ d) (hQ : IsQuditQuantumCode Q k d) :
    IsQuditQuantumCode Q k d' := ⟨hQ.1, hd', hQ.2.2.mono hle⟩

/-- `Q` is an *exact* $\llbracket \lvert\iota\rvert, k, d \rrbracket_{\lvert F\rvert}$ qudit quantum
code if `IsQuditQuantumCode Q k d` holds and `Q` fails $(d + 1)$-error detection. -/
def IsExactQuditQuantumCode (Q : Submodule ℂ (QuditSpace F ι)) (k d : ℕ) : Prop :=
  IsQuditQuantumCode Q k d ∧ ¬ IsQuantumErrorDetecting Q (d + 1)

theorem isExactQuditQuantumCode_iff {Q : Submodule ℂ (QuditSpace F ι)} {k d : ℕ} :
    IsExactQuditQuantumCode Q k d ↔
      IsQuditQuantumCode Q k d ∧ ¬ IsQuantumErrorDetecting Q (d + 1) := Iff.rfl

/-- Equivalence between Knill–Laflamme $d$-error detection for arbitrary local operators and
conformal compression of all standard generalized Pauli operators of symplectic weight `< d`. -/
theorem isQuantumErrorDetecting_iff_stdQuditPauli [Field F] {Q : Submodule ℂ (QuditSpace F ι)}
    {d : ℕ} : IsQuantumErrorDetecting Q d ↔ ∀ a b : ι → F, pauliWeight a b < d →
      ∃ c : ℂ, ∀ u ∈ Q, ∀ v ∈ Q, ⟪u, stdQuditPauli a b v⟫_ℂ = c * ⟪u, v⟫_ℂ := by
  refine ⟨fun hQ a b hw ↦
    hQ (pauliSupport a b) hw (stdQuditPauli a b) (isSupportedOnSites_stdQuditPauli a b),
    fun hPauli S hS E hE ↦ ?_⟩
  refine Submodule.span_induction ?_ ⟨0, fun u _ v _ ↦ by simp⟩ ?_ ?_
    ((isSupportedOnSites_iff_mem_span_stdQuditPauli S E).mp hE)
  · rintro P ⟨a, b, hsub, rfl⟩; exact hPauli a b ((Finset.card_le_card hsub).trans_lt hS)
  · rintro _ _ _ _ ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩; exact ⟨c₁ + c₂, fun u hu v hv ↦ by
      rw [LinearMap.add_apply, inner_add_right, hc₁ u hu v hv, hc₂ u hu v hv, add_mul]⟩
  · rintro α _ _ ⟨c₁, hc₁⟩; exact ⟨α * c₁, fun u hu v hv ↦ by
      rw [LinearMap.smul_apply, inner_smul_right, hc₁ u hu v hv, mul_assoc]⟩

/-- Every subspace `Q` is `1`-error-detecting, as weight-`0` errors are scalar multiples of `id`. -/
@[simp] theorem isQuantumErrorDetecting_one [Field F] (Q : Submodule ℂ (QuditSpace F ι)) :
    IsQuantumErrorDetecting Q 1 := by
  rw [isQuantumErrorDetecting_iff_stdQuditPauli]; intro a b hw
  rcases pauliWeight_eq_zero_iff.mp (Nat.lt_one_iff.mp hw) with ⟨rfl, rfl⟩
  exact ⟨1, fun u _ v _ ↦ by simp⟩

end KnillLaflamme

/-! ### 4. Calderbank–Shor–Steane (CSS) construction and exact distance theorem -/

section CSSCosetAndCode

variable {F ι : Type*} [Ring F]

/-- The normalized CSS coset state $|x + C_1\rangle \in \mathrm{QuditSpace}\; F\; \iota$ associated
with a linear code `C₁` and representative word `x : ι → F`, having amplitude
$\lvert C_1\rvert^{-1/2}$ on `x + C₁` and `0` elsewhere. -/
noncomputable def cssCosetVector (C₁ : LinearCode F ι) (x : ι → F) : QuditSpace F ι := by
  classical
  exact WithLp.toLp 2 fun y ↦ if y - x ∈ C₁ then ((Real.sqrt (Nat.card C₁) : ℝ) : ℂ)⁻¹ else 0

@[simp] theorem cssCosetVector_apply_of_mem {C₁ : LinearCode F ι} {x y : ι → F} (h : y - x ∈ C₁) :
    (cssCosetVector C₁ x).ofLp y = ((Real.sqrt (Nat.card C₁) : ℝ) : ℂ)⁻¹ := by
  unfold cssCosetVector; simp [h]
@[simp] theorem cssCosetVector_apply_of_notMem {C₁ : LinearCode F ι} {x y : ι → F}
    (h : y - x ∉ C₁) : (cssCosetVector C₁ x).ofLp y = 0 := by unfold cssCosetVector; simp [h]
theorem cssCosetVector_def (C₁ : LinearCode F ι) [DecidablePred (· ∈ C₁)] (x y : ι → F) :
    (cssCosetVector C₁ x).ofLp y =
      if y - x ∈ C₁ then ((Real.sqrt (Nat.card C₁) : ℝ) : ℂ)⁻¹ else 0 := by
  split_ifs with h <;> simp [h]

/-- `cssCosetVector C₁ x` depends only on the coset of `x` modulo `C₁`. -/
theorem cssCosetVector_eq_of_sub_mem {C₁ : LinearCode F ι} {x x' : ι → F}
    (h : x' - x ∈ C₁) : cssCosetVector C₁ x' = cssCosetVector C₁ x := by
  ext y
  have hiff : y - x' ∈ C₁ ↔ y - x ∈ C₁ := ⟨fun h1 ↦ by simpa using C₁.add_mem h1 h,
    fun h1 ↦ by rw [show y - x' = (y - x) - (x' - x) by abel]; exact C₁.sub_mem h1 h⟩
  by_cases hy : y - x ∈ C₁
  · rw [cssCosetVector_apply_of_mem (hiff.mpr hy), cssCosetVector_apply_of_mem hy]
  · rw [cssCosetVector_apply_of_notMem (mt hiff.mp hy), cssCosetVector_apply_of_notMem hy]

/-- The Calderbank–Shor–Steane (CSS) quantum code space $\mathrm{CSS}(C_1, C_2)$, defined as the
complex linear span of the coset states `cssCosetVector C₁ x` for `x ∈ C₂`. -/
noncomputable def cssQuantumCode (C₁ C₂ : LinearCode F ι) : Submodule ℂ (QuditSpace F ι) :=
  Submodule.span ℂ (cssCosetVector C₁ '' (C₂ : Set (ι → F)))

theorem cssQuantumCode_def (C₁ C₂ : LinearCode F ι) :
    cssQuantumCode C₁ C₂ = Submodule.span ℂ (cssCosetVector C₁ '' (C₂ : Set (ι → F))) := by rfl
theorem cssCosetVector_mem_cssQuantumCode {C₁ C₂ : LinearCode F ι} {x : ι → F} (hx : x ∈ C₂) :
    cssCosetVector C₁ x ∈ cssQuantumCode C₁ C₂ := Submodule.subset_span ⟨x, hx, rfl⟩

end CSSCosetAndCode

section CSSDistanceAndDegeneracy

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]

/-- The extended-natural CSS distance of `(C₁, C₂)`, equal to the minimum of the extended
minimum Hamming weights of `C₂ \ C₁` and `C₁⊥ \ C₂⊥`. -/
noncomputable def cssDistanceENat (C₁ C₂ : LinearCode F ι) : ℕ∞ :=
  min ((C₂ : Set (ι → F)) \ C₁).hammingMinWeightENat
    ((C₁.euclideanDual : Set (ι → F)) \ C₂.euclideanDual).hammingMinWeightENat

theorem cssDistanceENat_def (C₁ C₂ : LinearCode F ι) :
    cssDistanceENat C₁ C₂ = min ((C₂ : Set (ι → F)) \ C₁).hammingMinWeightENat
      ((C₁.euclideanDual : Set (ι → F)) \ C₂.euclideanDual).hammingMinWeightENat := by rfl
@[simp] theorem cssDistanceENat_euclideanDual_right (C₁ C₂ : LinearCode F ι) :
    cssDistanceENat C₁ C₂.euclideanDual =
      min ((C₂.euclideanDual : Set (ι → F)) \ C₁).hammingMinWeightENat
        ((C₁.euclideanDual : Set (ι → F)) \ C₂).hammingMinWeightENat := by
  simp [cssDistanceENat_def]

/-- Lower-bound characterization of `Coding.cssDistanceENat`. -/
theorem le_cssDistanceENat_iff {C₁ C₂ : LinearCode F ι} {d : ℕ∞} :
    d ≤ cssDistanceENat C₁ C₂ ↔ (∀ x ∈ C₂, x ∉ C₁ → d ≤ hammingNorm x) ∧
      (∀ z ∈ C₁.euclideanDual, z ∉ C₂.euclideanDual → d ≤ hammingNorm z) := by
  simp only [cssDistanceENat_def, le_min_iff, Set.le_hammingMinWeightENat_iff, Set.mem_sdiff,
    SetLike.mem_coe, and_imp]

/-- Characterization of `cssDistanceENat` as the infimum of symplectic Pauli weights over
`(C₂ × C₁⊥) \ (C₁ × C₂⊥)`. -/
theorem cssDistanceENat_eq_pauliWeight_sInf (C₁ C₂ : LinearCode F ι) :
    cssDistanceENat C₁ C₂ = sInf {d : ℕ∞ | ∃ a b, a ∈ C₂ ∧ b ∈ C₁.euclideanDual ∧
      ¬(a ∈ C₁ ∧ b ∈ C₂.euclideanDual) ∧ (pauliWeight a b : ℕ∞) = d} := by
  refine le_antisymm ?_ ?_
  · rw [le_sInf_iff]; rintro _ ⟨a, b, ha, hb, hnot, rfl⟩; rw [cssDistanceENat_def]
    by_cases ha₁ : a ∈ C₁
    · have hb' : b ∈ (C₁.euclideanDual : Set (ι → F)) \ C₂.euclideanDual :=
        ⟨hb, fun hb₂ ↦ hnot ⟨ha₁, hb₂⟩⟩
      exact (min_le_right _ _).trans ((Set.hammingMinWeightENat_le hb').trans
        (Nat.cast_le.mpr (hammingNorm_le_pauliWeight_right a b)))
    · have ha' : a ∈ (C₂ : Set (ι → F)) \ C₁ := ⟨ha, ha₁⟩
      exact (min_le_left _ _).trans ((Set.hammingMinWeightENat_le ha').trans
        (Nat.cast_le.mpr (hammingNorm_le_pauliWeight_left a b)))
  · rw [le_cssDistanceENat_iff]
    exact ⟨fun a ha₂ ha₁ ↦ sInf_le ⟨a, 0, ha₂, C₁.euclideanDual.zero_mem, fun h ↦ ha₁ h.1, by simp⟩,
      fun b hb₁ hb₂ ↦ sInf_le ⟨0, b, C₂.zero_mem, hb₁, fun h ↦ hb₂ h.2, by simp⟩⟩

/-- The CSS distance of `(C₁, C₂)`, equal to the minimum of the minimum Hamming weights of
`C₂ \ C₁` and `C₁⊥ \ C₂⊥`. -/
noncomputable def cssDistance (C₁ C₂ : LinearCode F ι) : ℕ :=
  min ((C₂ : Set (ι → F)) \ C₁).hammingMinWeight
    ((C₁.euclideanDual : Set (ι → F)) \ C₂.euclideanDual).hammingMinWeight

theorem cssDistance_def (C₁ C₂ : LinearCode F ι) :
    cssDistance C₁ C₂ = min ((C₂ : Set (ι → F)) \ C₁).hammingMinWeight
      ((C₁.euclideanDual : Set (ι → F)) \ C₂.euclideanDual).hammingMinWeight := by rfl
@[simp] theorem cssDistance_euclideanDual_right (C₁ C₂ : LinearCode F ι) :
    cssDistance C₁ C₂.euclideanDual =
      min ((C₂.euclideanDual : Set (ι → F)) \ C₁).hammingMinWeight
        ((C₁.euclideanDual : Set (ι → F)) \ C₂).hammingMinWeight := by simp [cssDistance_def]

/-- When `C₁ < C₂`, `cssDistanceENat C₁ C₂` is finite and coerces from `cssDistance C₁ C₂`. -/
theorem cssDistanceENat_eq_coe_cssDistance_of_lt {C₁ C₂ : LinearCode F ι} (h : C₁ < C₂) :
    cssDistanceENat C₁ C₂ = (cssDistance C₁ C₂ : ℕ∞) := by
  rw [cssDistanceENat_def, cssDistance_def,
    Set.hammingMinWeightENat_eq_coe (Submodule.coe_diff_nonempty_of_lt h),
    Set.hammingMinWeightENat_eq_coe (Submodule.coe_euclideanDual_diff_nonempty_of_lt h),
    Nat.mono_cast.map_min]

theorem cssDistance_eq_toNat_cssDistanceENat_of_lt {C₁ C₂ : LinearCode F ι} (h : C₁ < C₂) :
    cssDistance C₁ C₂ = (cssDistanceENat C₁ C₂).toNat := by
  rw [cssDistanceENat_eq_coe_cssDistance_of_lt h, ENat.toNat_natCast]
theorem cssDistanceENat_lt_top_of_lt {C₁ C₂ : LinearCode F ι} (h : C₁ < C₂) :
    cssDistanceENat C₁ C₂ < ⊤ := by
  rw [cssDistanceENat_eq_coe_cssDistance_of_lt h]; exact ENat.natCast_lt_top _

/-- A CSS code pair `(C₁, C₂)` is *degenerate* when `cssDistance C₁ C₂` strictly exceeds
`min d(C₂) d(C₁⊥)`. -/
def IsDegenerateCSS (C₁ C₂ : LinearCode F ι) : Prop :=
  min (C₂ : Set (ι → F)).hammingMinDist (C₁.euclideanDual : Set (ι → F)).hammingMinDist <
    cssDistance C₁ C₂

theorem isDegenerateCSS_iff {C₁ C₂ : LinearCode F ι} :
    IsDegenerateCSS C₁ C₂ ↔ min (C₂ : Set (ι → F)).hammingMinDist
      (C₁.euclideanDual : Set (ι → F)).hammingMinDist < cssDistance C₁ C₂ := Iff.rfl

theorem one_le_cssDistance {C₁ C₂ : LinearCode F ι} (h : C₁ < C₂) : 1 ≤ cssDistance C₁ C₂ :=
  le_min (Set.one_le_hammingMinWeight_diff_of_lt h)
    (Set.one_le_hammingMinWeight_diff_of_lt (Submodule.euclideanDual_lt_euclideanDual_iff.mpr h))

theorem min_hammingMinDist_le_cssDistance {C₁ C₂ : LinearCode F ι} (h : C₁ < C₂) :
    min (C₂ : Set (ι → F)).hammingMinDist (C₁.euclideanDual : Set (ι → F)).hammingMinDist ≤
      cssDistance C₁ C₂ :=
  min_le_min (Set.hammingMinDist_le_hammingMinWeight_diff h)
    (Set.hammingMinDist_le_hammingMinWeight_diff
      (Submodule.euclideanDual_lt_euclideanDual_iff.mpr h))

/-- For `C₁ < C₂`, `(C₁, C₂)` is non-degenerate iff `cssDistance C₁ C₂ = min d(C₂) d(C₁⊥)`. -/
theorem not_isDegenerateCSS_iff_cssDistance_eq {C₁ C₂ : LinearCode F ι} (h : C₁ < C₂) :
    ¬ IsDegenerateCSS C₁ C₂ ↔ cssDistance C₁ C₂ =
      min (C₂ : Set (ι → F)).hammingMinDist (C₁.euclideanDual : Set (ι → F)).hammingMinDist := by
  rw [isDegenerateCSS_iff, not_lt]
  exact ⟨fun hle ↦ le_antisymm hle (min_hammingMinDist_le_cssDistance h), fun heq ↦ heq.le⟩

end CSSDistanceAndDegeneracy

section CSSMatrixElements

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι]

private lemma inv_sqrt_natCard_mul_self {R κ : Type*} [Ring R] [Finite R] [Finite κ]
    (C₁ : LinearCode R κ) :
    starRingEnd ℂ (((Real.sqrt (Nat.card C₁) : ℝ) : ℂ)⁻¹) *
        (((Real.sqrt (Nat.card C₁) : ℝ) : ℂ)⁻¹) = (Nat.card C₁ : ℂ)⁻¹ := by
  rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_pos.mpr Nat.card_pos).le, Complex.ofReal_natCast]

/-- Master matrix-element identity for generalized Pauli operators between CSS coset states:
for primitive `ψ`, $\langle x + C_1 | P_\psi(a, b) | y + C_1 \rangle = \psi(b \cdot x)$ if
$y + a - x \in C_1$ and $b \in C_1^\perp$, and $0$ otherwise. -/
theorem inner_cssCosetVector_quditPauli {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    (C₁ : LinearCode F ι) [DecidablePred (· ∈ C₁)] [DecidablePred (· ∈ C₁.euclideanDual)]
    (x y a b : ι → F) :
    ⟪cssCosetVector C₁ x, quditPauli ψ a b (cssCosetVector C₁ y)⟫_ℂ =
      if y + a - x ∈ C₁ ∧ b ∈ C₁.euclideanDual then ψ (b ⬝ᵥ x) else 0 := by
  classical
  let fC : Fintype C₁ := Fintype.ofFinite C₁; rw [PiLp.inner_apply]
  by_cases hcoset : y + a - x ∈ C₁
  · have hiff : ∀ z : ι → F, z - a - y ∈ C₁ ↔ z - x ∈ C₁ := fun z ↦
      ⟨fun h1 ↦ by rw [show z - x = (z - a - y) + (y + a - x) by abel]; exact C₁.add_mem h1 hcoset,
       fun h1 ↦ by rw [show z - a - y = (z - x) - (y + a - x) by abel]; exact C₁.sub_mem h1 hcoset⟩
    have hterm : ∀ z : ι → F,
        ⟪(cssCosetVector C₁ x).ofLp z, (quditPauli ψ a b (cssCosetVector C₁ y)).ofLp z⟫_ℂ =
          if z - x ∈ C₁ then (Nat.card C₁ : ℂ)⁻¹ * ψ (b ⬝ᵥ z) else 0 := fun z ↦ by
      rw [quditPauli_apply, RCLike.inner_apply]; split_ifs with hz
      · rw [cssCosetVector_apply_of_mem hz, cssCosetVector_apply_of_mem ((hiff z).mpr hz)]
        linear_combination ψ (b ⬝ᵥ z) * inv_sqrt_natCard_mul_self C₁
      · rw [cssCosetVector_apply_of_notMem hz, cssCosetVector_apply_of_notMem (mt (hiff z).mp hz)]
        simp
    simp_rw [hterm, ← Finset.sum_filter]
    let e : C₁ ≃ {z : ι → F // z ∈ Finset.univ.filter fun z : ι → F ↦ z - x ∈ C₁} :=
      ⟨fun c ↦ ⟨x + c, by simp [c.property]⟩, fun z ↦ ⟨z - x, (Finset.mem_filter.mp z.property).2⟩,
       fun _ ↦ by ext; simp, fun _ ↦ by ext; simp⟩
    rw [← Finset.sum_attach, ← Finset.univ_eq_attach, ← e.sum_comp]
    simp only [e, Equiv.coe_fn_mk, ← Finset.mul_sum]
    have hsum_char :
        (∑ c : C₁, ψ (b ⬝ᵥ (x + c))) = ψ (b ⬝ᵥ x) * ∑ c : C₁, ψ ((c : ι → F) ⬝ᵥ b) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [dotProduct_add, dotProduct_comm b c, ψ.map_add_eq_mul]
    rw [hsum_char, Submodule.sum_addChar_dotProduct hψ b]
    by_cases hb : b ∈ C₁.euclideanDual
    · simp only [eq_true hb, eq_true hcoset, and_self, ↓reduceIte, ← Nat.card_eq_fintype_card]
      rw [mul_comm (ψ (b ⬝ᵥ x)), inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
    · simp only [eq_false hb, and_false, ↓reduceIte, mul_zero]
  · simp only [eq_false hcoset, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    rw [quditPauli_apply, RCLike.inner_apply]; by_cases hz : z - x ∈ C₁
    · rw [cssCosetVector_apply_of_notMem fun hzy ↦ hcoset <| by
        rw [show y + a - x = (z - x) - (z - a - y) by abel]; exact C₁.sub_mem hz hzy]; simp
    · rw [cssCosetVector_apply_of_notMem hz]; simp

/-- Orthonormality of CSS coset states: $\langle x + C_1 | y + C_1 \rangle = 1$ if $y - x \in C_1$
and $0$ otherwise. -/
theorem inner_cssCosetVector (C₁ : LinearCode F ι) [DecidablePred (· ∈ C₁)] (x y : ι → F) :
    ⟪cssCosetVector C₁ x, cssCosetVector C₁ y⟫_ℂ = if y - x ∈ C₁ then 1 else 0 := by
  classical
  simpa [C₁.euclideanDual.zero_mem] using inner_cssCosetVector_quditPauli
    (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F) C₁ x y 0 0

end CSSMatrixElements

section CSSFinrankAndStabilizer

private lemma mem_cssQuantumCode_const_coset {F ι : Type*} [Ring F] {C₁ C₂ : LinearCode F ι}
    (hSub : C₁ ≤ C₂) {u : QuditSpace F ι} (hu : u ∈ cssQuantumCode C₁ C₂) :
    (∀ v ∉ C₂, u.ofLp v = 0) ∧ ∀ {x y : ι → F}, y - x ∈ C₁ → u.ofLp y = u.ofLp x := by
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ⟨h1v, h1c⟩ ⟨h2v, h2c⟩ ↦
      ⟨fun v hv ↦ by simp [h1v v hv, h2v v hv], fun hyx ↦ by simp [h1c hyx, h2c hyx]⟩)
    (fun c _ _ ⟨hv, hc⟩ ↦ ⟨fun v hv₂ ↦ by simp [hv v hv₂], fun hyx ↦ by simp [hc hyx]⟩) hu
  rintro _ ⟨z, hz₂, rfl⟩
  refine ⟨fun v hv₂ ↦ cssCosetVector_apply_of_notMem fun hm ↦ hv₂
      (by rw [show v = (v - z) + z by abel]; exact C₂.add_mem (hSub hm) hz₂), fun {x y} hyx ↦ ?_⟩
  have hiff : y - z ∈ C₁ ↔ x - z ∈ C₁ :=
    ⟨fun h ↦ by rw [show x - z = (y - z) - (y - x) by abel]; exact C₁.sub_mem h hyx,
     fun h ↦ by rw [show y - z = (x - z) + (y - x) by abel]; exact C₁.add_mem h hyx⟩
  by_cases h : x - z ∈ C₁
  · rw [cssCosetVector_apply_of_mem (hiff.mpr h), cssCosetVector_apply_of_mem h]
  · rw [cssCosetVector_apply_of_notMem (mt hiff.mp h), cssCosetVector_apply_of_notMem h]

/-- Canonical `ℂ`-linear equivalence between `(C₂ ⧸ C₁.comap C₂.subtype) → ℂ` and
`cssQuantumCode C₁ C₂` when `C₁ ≤ C₂`. -/
noncomputable def cssCosetFunEquiv {F ι : Type*} [Field F] [Finite F] [Finite ι]
    {C₁ C₂ : LinearCode F ι} (hSub : C₁ ≤ C₂) :
    ((C₂ ⧸ C₁.comap C₂.subtype) → ℂ) ≃ₗ[ℂ] cssQuantumCode C₁ C₂ := by
  classical
  let fI : Fintype ι := Fintype.ofFinite ι; let fF : Fintype F := Fintype.ofFinite F
  let K : Submodule F C₂ := C₁.comap C₂.subtype
  have : Finite (C₂ ⧸ K) := Quotient.finite _; let fQ : Fintype (C₂ ⧸ K) := Fintype.ofFinite _
  let qOut : (C₂ ⧸ K) → C₂ := fun q ↦ Classical.choose (Quotient.exists_rep q)
  have hqOut : ∀ q : C₂ ⧸ K, Submodule.Quotient.mk (qOut q) = q :=
    fun q ↦ Classical.choose_spec (Quotient.exists_rep q)
  refine
    { toFun := fun g ↦
        ⟨WithLp.toLp 2 fun v ↦ if hv : v ∈ C₂ then g (Submodule.Quotient.mk ⟨v, hv⟩) else 0, by
          have hsum : WithLp.toLp 2 (fun v : ι → F ↦
              if hv : v ∈ C₂ then g (Submodule.Quotient.mk ⟨v, hv⟩) else 0) =
              ∑ q : C₂ ⧸ K, (((Real.sqrt (Nat.card C₁) : ℝ) : ℂ) * g q) •
                cssCosetVector C₁ (qOut q : ι → F) := by
            ext v; rw [WithLp.ofLp_sum, Finset.sum_apply]
            have hterm : ∀ q : C₂ ⧸ K, ((((Real.sqrt (Nat.card C₁) : ℝ) : ℂ) * g q) •
                cssCosetVector C₁ (qOut q : ι → F)).ofLp v = if hv : v ∈ C₂ then
                  if q = Submodule.Quotient.mk ⟨v, hv⟩ then g q else 0 else 0 := fun q ↦ by
              rw [PiLp.smul_apply, smul_eq_mul]; by_cases hv : v ∈ C₂
              · have hiff : v - (qOut q : ι → F) ∈ C₁ ↔ q = Submodule.Quotient.mk ⟨v, hv⟩ := by
                  rw [← show (⟨v, hv⟩ - qOut q : C₂) ∈ K ↔ v - (qOut q : ι → F) ∈ C₁ by simp [K],
                    ← Submodule.Quotient.eq, hqOut q, eq_comm]
                by_cases hq : q = Submodule.Quotient.mk ⟨v, hv⟩
                · rw [cssCosetVector_apply_of_mem (hiff.mpr hq)]
                  have hsqrt : ((Real.sqrt (Nat.card C₁) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
                    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Nat.card_pos)).ne'
                  rw [mul_right_comm, mul_inv_cancel₀ hsqrt, one_mul]; simp [hv, hq]
                · rw [cssCosetVector_apply_of_notMem (mt hiff.mp hq)]; simp [hv, hq]
              · rw [cssCosetVector_apply_of_notMem fun hm ↦ hv <| by
                  rw [show v = (v - (qOut q : ι → F)) + qOut q by abel]
                  exact C₂.add_mem (hSub hm) (qOut q).property]; simp [hv]
            simp_rw [hterm]; split_ifs with hv <;> simp
          rw [hsum]; exact Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _
            (cssCosetVector_mem_cssQuantumCode (qOut q).property)⟩
      invFun := fun u ↦ Quotient.lift (fun x : C₂ ↦ (u : QuditSpace F ι).ofLp x.val) fun x y hxy ↦
        (mem_cssQuantumCode_const_coset hSub u.property).2
          (by simpa [K] using (Submodule.Quotient.eq K).mp (Quotient.sound hxy))
      map_add' := fun _ _ ↦ by ext v; by_cases hv : v ∈ C₂ <;> simp [hv]
      map_smul' := fun _ _ ↦ by ext v; by_cases hv : v ∈ C₂ <;> simp [hv]
      left_inv := fun _ ↦ by
        ext q; induction q using Submodule.Quotient.induction_on with | _ x => simp; rfl
      right_inv := fun u ↦ by
        ext v; by_cases hv : v ∈ C₂
        · simp [hv]; rfl
        · simp [hv, (mem_cssQuantumCode_const_coset hSub u.property).1 v hv] }

@[simp] theorem cssCosetFunEquiv_apply_of_mem {F ι : Type*} [Field F] [Finite F] [Finite ι]
    {C₁ C₂ : LinearCode F ι} (hSub : C₁ ≤ C₂) (g : (C₂ ⧸ C₁.comap C₂.subtype) → ℂ)
    {v : ι → F} (hv : v ∈ C₂) :
    (cssCosetFunEquiv hSub g : QuditSpace F ι).ofLp v = g (Submodule.Quotient.mk ⟨v, hv⟩) := by
  classical
  unfold cssCosetFunEquiv; simp [hv]
@[simp] theorem cssCosetFunEquiv_apply_of_notMem {F ι : Type*} [Field F] [Finite F] [Finite ι]
    {C₁ C₂ : LinearCode F ι} (hSub : C₁ ≤ C₂) (g : (C₂ ⧸ C₁.comap C₂.subtype) → ℂ)
    {v : ι → F} (hv : v ∉ C₂) : (cssCosetFunEquiv hSub g : QuditSpace F ι).ofLp v = 0 := by
  classical
  unfold cssCosetFunEquiv; simp [hv]
@[simp] theorem cssCosetFunEquiv_symm_apply_mk {F ι : Type*} [Field F] [Finite F] [Finite ι]
    {C₁ C₂ : LinearCode F ι} (hSub : C₁ ≤ C₂) (u : cssQuantumCode C₁ C₂) (x : C₂) :
    (cssCosetFunEquiv hSub).symm u (Submodule.Quotient.mk x) = (u : QuditSpace F ι).ofLp x.val := by
  unfold cssCosetFunEquiv; rfl

/-- **CSS dimension formula**: for `C₁ ≤ C₂`,
`finrank ℂ (cssQuantumCode C₁ C₂) = |F| ^ (finrank F C₂ - finrank F C₁)`. -/
theorem finrank_cssQuantumCode {F ι : Type*} [Field F] [Fintype F] [Finite ι]
    {C₁ C₂ : LinearCode F ι} (hSub : C₁ ≤ C₂) :
    Module.finrank ℂ (cssQuantumCode C₁ C₂) =
      Fintype.card F ^ (Module.finrank F C₂ - Module.finrank F C₁) := by
  classical
  let K : Submodule F C₂ := C₁.comap C₂.subtype
  have : Finite (C₂ ⧸ K) := Quotient.finite _; let fQ : Fintype (C₂ ⧸ K) := Fintype.ofFinite _
  rw [← (cssCosetFunEquiv hSub).finrank_eq, Module.finrank_fintype_fun_eq_card,
    ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := C₂ ⧸ K),
    Nat.card_eq_fintype_card]
  have heq : K.map C₂.subtype = C₁ := Submodule.map_comap_eq_of_le (by simpa using hSub)
  have hfinK : Module.finrank F K = Module.finrank F C₁ := by
    conv_rhs => rw [← heq]
    exact (Submodule.equivMapOfInjective C₂.subtype Subtype.val_injective K).finrank_eq
  have hquot := Submodule.finrank_quotient_add_finrank K; congr 1; omega

section CSSStabilizer

variable {F ι : Type*} [Field F] [Finite F] [Fintype ι]

/-- The canonical Hilbert-space CSS stabilizer subspace associated with `X`-stabilizer code `C_X`
and `Z`-stabilizer code `C_Z` in `QuditSpace F ι`. -/
noncomputable def cssStabilizerSubspace (C_X C_Z : LinearCode F ι) :
    Submodule ℂ (QuditSpace F ι) where
  carrier := {u | (∀ a ∈ C_X, stdQuditPauli a 0 u = u) ∧ (∀ b ∈ C_Z, stdQuditPauli 0 b u = u)}
  add_mem' := fun ⟨huX, huZ⟩ ⟨hvX, hvZ⟩ ↦
    ⟨fun a ha ↦ by rw [map_add, huX a ha, hvX a ha], fun b hb ↦ by rw [map_add, huZ b hb, hvZ b hb]⟩
  zero_mem' := ⟨fun _ _ ↦ map_zero _, fun _ _ ↦ map_zero _⟩
  smul_mem' := fun _ _ ⟨hX, hZ⟩ ↦
    ⟨fun a ha ↦ by rw [map_smul, hX a ha], fun b hb ↦ by rw [map_smul, hZ b hb]⟩

theorem mem_cssStabilizerSubspace_iff (C_X C_Z : LinearCode F ι) (u : QuditSpace F ι) :
    u ∈ cssStabilizerSubspace C_X C_Z ↔
      (∀ a ∈ C_X, stdQuditPauli a 0 u = u) ∧ (∀ b ∈ C_Z, stdQuditPauli 0 b u = u) := Iff.rfl

/-- Equivalence between `cssStabilizerSubspace C₁ C₂⊥` and `cssQuantumCode C₁ C₂` when `C₁ ≤ C₂`. -/
theorem cssStabilizerSubspace_eq_cssQuantumCode {C₁ C₂ : LinearCode F ι} (hSub : C₁ ≤ C₂) :
    cssStabilizerSubspace C₁ C₂.euclideanDual = cssQuantumCode C₁ C₂ := by
  classical
  let fF : Fintype F := Fintype.ofFinite F
  have hprim := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro u hu
    have hu_out : ∀ v ∉ C₂, u.ofLp v = 0 := fun v hv ↦ by
      have hv' : v ∉ C₂.euclideanDual.euclideanDual := by simpa using hv
      rw [Submodule.mem_euclideanDual] at hv'; push Not at hv'; obtain ⟨b, hb, hvb⟩ := hv'
      obtain ⟨t, ht⟩ := AddChar.ne_one_iff.mp (hprim hvb); rw [AddChar.mulShift_apply] at ht
      have hZ := congrArg (fun w : QuditSpace F ι ↦ w.ofLp v)
        (hu.2 (t • b) (C₂.euclideanDual.smul_mem t hb))
      simp only [stdQuditPauli_apply, sub_zero, smul_dotProduct, smul_eq_mul, mul_comm t] at hZ
      exact (mul_eq_zero.mp (show (AddChar.FiniteField.primitiveChar_to_Complex F
        ((b ⬝ᵥ v) * t) - 1) * u.ofLp v = 0 by linear_combination hZ)).resolve_left
        (sub_ne_zero.mpr ht)
    have hu_coset : ∀ x y : ι → F, y - x ∈ C₁ → u.ofLp y = u.ofLp x := fun x y hyx ↦ by
      have hX := congrArg (fun w : QuditSpace F ι ↦ w.ofLp y) (hu.1 (y - x) hyx)
      simpa [stdQuditPauli_apply, zero_dotProduct] using hX.symm
    let K : Submodule F C₂ := C₁.comap C₂.subtype
    let g : (C₂ ⧸ K) → ℂ := Quotient.lift (fun x : C₂ ↦ u.ofLp x.val) fun x y hxy ↦
      hu_coset y.val x.val (by simpa [K] using (Submodule.Quotient.eq K).mp (Quotient.sound hxy))
    have heq : (cssCosetFunEquiv hSub g : QuditSpace F ι) = u := by
      ext v; by_cases hv : v ∈ C₂
      · rw [cssCosetFunEquiv_apply_of_mem hSub g hv]; rfl
      · rw [cssCosetFunEquiv_apply_of_notMem hSub g hv, hu_out v hv]
    exact heq ▸ (cssCosetFunEquiv hSub g).property
  · rintro _ ⟨x, hx₂, rfl⟩; refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · ext y; simp only [stdQuditPauli_apply, zero_dotProduct, AddChar.map_zero_eq_one, one_mul]
      have hiff : y - a - x ∈ C₁ ↔ y - x ∈ C₁ := by
        rw [show y - a - x = (y - x) - a by abel, C₁.sub_mem_iff_left ha]
      by_cases hy : y - x ∈ C₁
      · rw [cssCosetVector_apply_of_mem (hiff.mpr hy), cssCosetVector_apply_of_mem hy]
      · rw [cssCosetVector_apply_of_notMem (mt hiff.mp hy), cssCosetVector_apply_of_notMem hy]
    · ext y; simp only [stdQuditPauli_apply, sub_zero]; by_cases hy : y - x ∈ C₁
      · have hy₂ : y ∈ C₂ := by rw [show y = (y - x) + x by abel]; exact C₂.add_mem (hSub hy) hx₂
        rw [Submodule.mem_euclideanDual'.mp hb y hy₂, AddChar.map_zero_eq_one, one_mul]
      · rw [cssCosetVector_apply_of_notMem hy, mul_zero]

/-- Symmetric form: whenever `C_X ≤ C_Z.euclideanDual`, `cssStabilizerSubspace C_X C_Z` equals
`cssQuantumCode C_X C_Z.euclideanDual`. -/
theorem cssStabilizerSubspace_eq_cssQuantumCode_dual {C_X C_Z : LinearCode F ι}
    (hOrth : C_X ≤ C_Z.euclideanDual) :
    cssStabilizerSubspace C_X C_Z = cssQuantumCode C_X C_Z.euclideanDual := by
  simpa using cssStabilizerSubspace_eq_cssQuantumCode hOrth

/-- When `¬ C_X ≤ C_Z.euclideanDual`, `cssStabilizerSubspace C_X C_Z` collapses to `⊥`. -/
theorem cssStabilizerSubspace_eq_bot_of_not_le {C_X C_Z : LinearCode F ι}
    (hNot : ¬ C_X ≤ C_Z.euclideanDual) : cssStabilizerSubspace C_X C_Z = ⊥ := by
  rw [not_le_iff_exists_mem_notMem] at hNot; obtain ⟨a, haX, haZ⟩ := hNot
  rw [Submodule.mem_euclideanDual] at haZ; push Not at haZ; obtain ⟨b, hbZ, hab⟩ := haZ
  obtain ⟨t, ht⟩ := AddChar.ne_one_iff.mp
    (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F (show -(b ⬝ᵥ a) ≠ 0 by simpa))
  rw [AddChar.mulShift_apply] at ht
  let b' : ι → F := t • b; have hb' : b' ∈ C_Z := C_Z.smul_mem t hbZ
  have hcomm := quditPauli_comm_quditPauli (AddChar.FiniteField.primitiveChar_to_Complex F) a 0 0 b'
  rw [zero_dotProduct, zero_sub] at hcomm; rw [eq_bot_iff]; intro u hu
  have hval := LinearMap.congr_fun hcomm u
  change stdQuditPauli a 0 (stdQuditPauli 0 b' u) =
    AddChar.FiniteField.primitiveChar_to_Complex F (-(b' ⬝ᵥ a)) •
      stdQuditPauli 0 b' (stdQuditPauli a 0 u) at hval
  rw [hu.2 b' hb', hu.1 a haX, hu.2 b' hb',
    show -(b' ⬝ᵥ a) = -(b ⬝ᵥ a) * t by simp [b', smul_dotProduct, mul_comm]] at hval
  exact (smul_eq_zero.mp (show (AddChar.FiniteField.primitiveChar_to_Complex F (-(b ⬝ᵥ a) * t)
    - 1) • u = 0 by rw [sub_smul, one_smul, ← hval, sub_self])).resolve_left (sub_ne_zero.mpr ht)

/-- Complex dimension of `cssStabilizerSubspace C_X C_Z` when `C_X ≤ C_Z.euclideanDual`. -/
theorem finrank_cssStabilizerSubspace {C_X C_Z : LinearCode F ι} (hOrth : C_X ≤ C_Z.euclideanDual) :
    Module.finrank ℂ (cssStabilizerSubspace C_X C_Z) =
      Nat.card F ^ (Module.finrank F C_Z.euclideanDual - Module.finrank F C_X) := by
  classical
  let fF : Fintype F := Fintype.ofFinite F
  rw [cssStabilizerSubspace_eq_cssQuantumCode_dual hOrth, finrank_cssQuantumCode hOrth,
    Nat.card_eq_fintype_card]

/-- Whenever `C_X ≤ C_Z.euclideanDual`, `cssStabilizerSubspace C_X C_Z` is nontrivial (`≠ ⊥`). -/
theorem cssStabilizerSubspace_ne_bot {C_X C_Z : LinearCode F ι} (hOrth : C_X ≤ C_Z.euclideanDual) :
    cssStabilizerSubspace C_X C_Z ≠ ⊥ := by
  rw [cssStabilizerSubspace_eq_cssQuantumCode_dual hOrth]; intro hbot
  have hmem := cssCosetVector_mem_cssQuantumCode (C₁ := C_X) C_Z.euclideanDual.zero_mem
  rw [hbot, Submodule.mem_bot] at hmem
  have hnz := congrArg (fun u : QuditSpace F ι ↦ u.ofLp 0) hmem
  rw [cssCosetVector_apply_of_mem (by simp [C_X.zero_mem])] at hnz
  simp [Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.card_pos (α := C_X))) |>.ne'] at hnz

end CSSStabilizer

end CSSFinrankAndStabilizer

section CSSMainTheorem

private lemma inner_map_eq_mul_inner_of_mem_span {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {S : Set H} {E : H →ₗ[ℂ] H} {c : ℂ}
    (hS : ∀ u ∈ S, ∀ v ∈ S, ⟪u, E v⟫_ℂ = c * ⟪u, v⟫_ℂ)
    {u v : H} (hu : u ∈ Submodule.span ℂ S) (hv : v ∈ Submodule.span ℂ S) :
    ⟪u, E v⟫_ℂ = c * ⟪u, v⟫_ℂ := by
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ih₁ ih₂ ↦ by rw [inner_add_left, inner_add_left, ih₁, ih₂, mul_add])
    (fun _ _ _ ih ↦ by rw [inner_smul_left, inner_smul_left, ih, mul_left_comm]) hu
  intro u₀ hu₀; refine Submodule.span_induction (fun v₀ hv₀ ↦ hS u₀ hu₀ v₀ hv₀) (by simp)
    (fun _ _ _ _ ih₁ ih₂ ↦ by rw [map_add, inner_add_right, inner_add_right, ih₁, ih₂, mul_add])
    (fun _ _ _ ih ↦ by rw [map_smul, inner_smul_right, inner_smul_right, ih, mul_left_comm]) hv

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] [DecidableEq F]

/-- For `C₁ < C₂`, `cssQuantumCode C₁ C₂` is `(cssDistance C₁ C₂)`-error-detecting. -/
theorem isQuantumErrorDetecting_cssQuantumCode {C₁ C₂ : LinearCode F ι} (hLt : C₁ < C₂) :
    IsQuantumErrorDetecting (cssQuantumCode C₁ C₂) (cssDistance C₁ C₂) := by
  classical
  rw [isQuantumErrorDetecting_iff_stdQuditPauli]; intro a b hw
  have ha_not : a ∉ (C₂ : Set (ι → F)) \ C₁ := fun hm ↦ (Set.hammingMinWeight_le hm).not_gt
    ((hammingNorm_le_pauliWeight_left a b).trans_lt (hw.trans_le (min_le_left _ _)))
  have hb_not : b ∉ (C₁.euclideanDual : Set (ι → F)) \ C₂.euclideanDual := fun hm ↦
    (Set.hammingMinWeight_le hm).not_gt
      ((hammingNorm_le_pauliWeight_right a b).trans_lt (hw.trans_le (min_le_right _ _)))
  let hψ := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F
  by_cases hgood : a ∈ C₁ ∧ b ∈ C₁.euclideanDual
  · rcases hgood with ⟨ha₁, hb₁⟩
    have hb₂ : b ∈ C₂.euclideanDual := by by_contra hb₂; exact hb_not ⟨hb₁, hb₂⟩
    refine ⟨1, fun u hu v hv ↦ inner_map_eq_mul_inner_of_mem_span ?_ hu hv⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [stdQuditPauli_def, inner_cssCosetVector_quditPauli hψ, inner_cssCosetVector, one_mul,
      Submodule.mem_euclideanDual'.mp hb₂ x hx, AddChar.map_zero_eq_one]
    have hiff : y + a - x ∈ C₁ ↔ y - x ∈ C₁ := by
      rw [show y + a - x = (y - x) + a by abel, C₁.add_mem_iff_left ha₁]
    exact ite_congr (propext ⟨fun h ↦ hiff.mp h.1, fun h ↦ ⟨hiff.mpr h, hb₁⟩⟩)
      (fun _ ↦ rfl) (fun _ ↦ rfl)
  · refine ⟨0, fun u hu v hv ↦ inner_map_eq_mul_inner_of_mem_span ?_ hu hv⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [stdQuditPauli_def, inner_cssCosetVector_quditPauli hψ, zero_mul]
    have hfalse : ¬ (y + a - x ∈ C₁ ∧ b ∈ C₁.euclideanDual) := fun ⟨hyax, hb₁⟩ ↦
      hgood ⟨by by_contra ha₁; exact ha_not ⟨by
        rw [show a = (y + a - x) + x - y by abel]
        exact C₂.sub_mem (C₂.add_mem (hLt.le hyax) hx) hy, ha₁⟩, hb₁⟩
    simp only [eq_false hfalse, ↓reduceIte]

/-- **CSS distance sharpness**: for `C₁ < C₂`, `cssQuantumCode C₁ C₂` fails
`(cssDistance C₁ C₂ + 1)`-error detection. -/
theorem not_isQuantumErrorDetecting_cssQuantumCode_succ {C₁ C₂ : LinearCode F ι} (hLt : C₁ < C₂) :
    ¬ IsQuantumErrorDetecting (cssQuantumCode C₁ C₂) (cssDistance C₁ C₂ + 1) := by
  classical
  intro hDet; rw [isQuantumErrorDetecting_iff_stdQuditPauli] at hDet
  let hψ := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F
  have h0_mem : cssCosetVector C₁ 0 ∈ cssQuantumCode C₁ C₂ :=
    cssCosetVector_mem_cssQuantumCode C₂.zero_mem
  rcases min_choice ((C₂ : Set (ι → F)) \ C₁).hammingMinWeight
      ((C₁.euclideanDual : Set (ι → F)) \ C₂.euclideanDual).hammingMinWeight with
    hd_primal | hd_dual
  · obtain ⟨a, ⟨ha₂, ha₁⟩, hwa⟩ :=
      Set.exists_mem_hammingNorm_eq_hammingMinWeight (Submodule.coe_diff_nonempty_of_lt hLt)
    obtain ⟨c, hc⟩ := hDet a 0
      (by rw [pauliWeight_zero_right, hwa]; exact Nat.lt_succ_of_le hd_primal.ge)
    have hc0 : c = 0 := by
      have h00 := hc _ h0_mem _ h0_mem
      rw [stdQuditPauli_def, inner_cssCosetVector_quditPauli hψ, inner_cssCosetVector] at h00
      have hno : ¬ ((0 : ι → F) + a - 0 ∈ C₁ ∧ (0 : ι → F) ∈ C₁.euclideanDual) :=
        fun h ↦ ha₁ (by simpa using h.1)
      simp only [eq_false hno, sub_self, C₁.zero_mem, ↓reduceIte, mul_one] at h00; exact h00.symm
    have ha0 := hc _ (cssCosetVector_mem_cssQuantumCode ha₂) _ h0_mem
    rw [stdQuditPauli_def, inner_cssCosetVector_quditPauli hψ, hc0, zero_mul] at ha0
    have hyes : (0 : ι → F) + a - a ∈ C₁ ∧ (0 : ι → F) ∈ C₁.euclideanDual :=
      ⟨by simp [C₁.zero_mem], C₁.euclideanDual.zero_mem⟩
    simp only [eq_true hyes, ↓reduceIte, zero_dotProduct, AddChar.map_zero_eq_one] at ha0
    exact one_ne_zero ha0
  · obtain ⟨b, ⟨hb₁, hb₂⟩, hwb⟩ := Set.exists_mem_hammingNorm_eq_hammingMinWeight
      (Submodule.coe_euclideanDual_diff_nonempty_of_lt hLt)
    obtain ⟨c, hc⟩ := hDet 0 b
      (by rw [pauliWeight_zero_left, hwb]; exact Nat.lt_succ_of_le hd_dual.ge)
    have hc1 : c = 1 := by
      have h00 := hc _ h0_mem _ h0_mem
      rw [stdQuditPauli_def, inner_cssCosetVector_quditPauli hψ, inner_cssCosetVector] at h00
      have hyes : (0 : ι → F) + 0 - 0 ∈ C₁ ∧ b ∈ C₁.euclideanDual := ⟨by simp [C₁.zero_mem], hb₁⟩
      simp only [eq_true hyes, sub_self, C₁.zero_mem, ↓reduceIte, dotProduct_zero,
        AddChar.map_zero_eq_one, mul_one] at h00; exact h00.symm
    obtain ⟨w, hw₂, hwb_ne⟩ : ∃ w ∈ C₂, w ⬝ᵥ b ≠ 0 := by
      by_contra hall; push Not at hall; exact hb₂ (Submodule.mem_euclideanDual.mpr hall)
    obtain ⟨t, ht⟩ := AddChar.ne_one_iff.mp (hψ hwb_ne); rw [AddChar.mulShift_apply] at ht
    have hxx := hc _ (cssCosetVector_mem_cssQuantumCode (C₂.smul_mem t hw₂))
      _ (cssCosetVector_mem_cssQuantumCode (C₂.smul_mem t hw₂))
    rw [stdQuditPauli_def, inner_cssCosetVector_quditPauli hψ,
      inner_cssCosetVector, hc1, one_mul] at hxx
    have hyes : t • w + 0 - t • w ∈ C₁ ∧ b ∈ C₁.euclideanDual := ⟨by simp [C₁.zero_mem], hb₁⟩
    simp only [eq_true hyes, sub_self, C₁.zero_mem, ↓reduceIte, show b ⬝ᵥ (t • w) = (w ⬝ᵥ b) * t by
      simp [dotProduct_smul, dotProduct_comm b w, smul_eq_mul, mul_comm]] at hxx
    exact ht hxx

/-- **CSS exact quantum code theorem**: for `C₁ < C₂`, `cssQuantumCode C₁ C₂` is an exact qudit
quantum code of dimension `finrank F C₂ - finrank F C₁` and distance `cssDistance C₁ C₂`. -/
theorem isExactQuditQuantumCode_cssQuantumCode {C₁ C₂ : LinearCode F ι} (hLt : C₁ < C₂) :
    IsExactQuditQuantumCode (cssQuantumCode C₁ C₂)
      (Module.finrank F C₂ - Module.finrank F C₁) (cssDistance C₁ C₂) :=
  ⟨⟨finrank_cssQuantumCode hLt.le, one_le_cssDistance hLt,
      isQuantumErrorDetecting_cssQuantumCode hLt⟩,
    not_isQuantumErrorDetecting_cssQuantumCode_succ hLt⟩

/-- **CSS quantum code theorem**: for `C₁ < C₂`, `cssQuantumCode C₁ C₂` is a qudit quantum code
of dimension `finrank F C₂ - finrank F C₁` and distance `cssDistance C₁ C₂`. -/
theorem isQuditQuantumCode_cssQuantumCode {C₁ C₂ : LinearCode F ι} (hLt : C₁ < C₂) :
    IsQuditQuantumCode (cssQuantumCode C₁ C₂)
      (Module.finrank F C₂ - Module.finrank F C₁) (cssDistance C₁ C₂) :=
  (isExactQuditQuantumCode_cssQuantumCode hLt).1

/-- Orthogonal-pair CSS theorem: for `C₁ ≤ C₂⊥` and `finrank C₁ + finrank C₂ < |ι|`,
`cssQuantumCode C₁ C₂⊥` is an exact `[[|ι|, |ι| - finrank C₁ - finrank C₂, d]]_q` code. -/
theorem isExactQuditQuantumCode_cssQuantumCode_euclideanDual_right {C₁ C₂ : LinearCode F ι}
    (hOrth : C₁ ≤ C₂.euclideanDual)
    (hDim : Module.finrank F C₁ + Module.finrank F C₂ < Fintype.card ι) :
    IsExactQuditQuantumCode (cssQuantumCode C₁ C₂.euclideanDual)
      (Fintype.card ι - Module.finrank F C₁ - Module.finrank F C₂)
      (cssDistance C₁ C₂.euclideanDual) := by
  have hsum := Submodule.finrank_add_finrank_euclideanDual C₂
  have hLt : C₁ < C₂.euclideanDual := lt_of_le_of_ne hOrth fun heq ↦ by rw [← heq] at hsum; omega
  rw [show Fintype.card ι - Module.finrank F C₁ - Module.finrank F C₂ =
    Module.finrank F C₂.euclideanDual - Module.finrank F C₁ by omega]
  exact isExactQuditQuantumCode_cssQuantumCode hLt

end CSSMainTheorem

/-! ### 5. Concrete non-degenerate and degenerate binary CSS benchmarks -/

section Benchmarks

/-- The $4$-bit binary repetition code $\mathrm{span}_{\mathbb{F}_2}\{(1, 1, 1, 1)\}$. -/
def binaryCSSRep4 : LinearCode (ZMod 2) (Fin 4) := Submodule.span (ZMod 2) {fun _ ↦ 1}
/-- The $4$-bit binary single-parity-check code $C_1^\perp$. -/
def binaryCSSParity4 : LinearCode (ZMod 2) (Fin 4) := binaryCSSRep4.euclideanDual

private lemma mem_binaryCSSRep4_iff {x : Fin 4 → ZMod 2} :
    x ∈ binaryCSSRep4 ↔ x 0 = x 1 ∧ x 1 = x 2 ∧ x 2 = x 3 :=
  ⟨fun hx ↦ by rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩; simp,
   fun h ↦ Submodule.mem_span_singleton.mpr
     ⟨x 0, by ext i; fin_cases i <;> simp [h.1, h.2.1, h.2.2]⟩⟩
private lemma mem_binaryCSSParity4_iff {x : Fin 4 → ZMod 2} :
    x ∈ binaryCSSParity4 ↔ (fun _ : Fin 4 ↦ (1 : ZMod 2)) ⬝ᵥ x = 0 := by
  rw [binaryCSSParity4, binaryCSSRep4, Submodule.mem_euclideanDual_span]; simp
private lemma binaryCSSRep4_lt_parity4 : binaryCSSRep4 < binaryCSSParity4 := by
  refine lt_of_le_of_ne (fun x hx ↦ mem_binaryCSSParity4_iff.mpr <|
    (by decide : ∀ y : Fin 4 → ZMod 2, y 0 = y 1 ∧ y 1 = y 2 ∧ y 2 = y 3 →
      (fun _ : Fin 4 ↦ (1 : ZMod 2)) ⬝ᵥ y = 0) x (mem_binaryCSSRep4_iff.mp hx)) fun heq ↦ ?_
  have hr1 : Module.finrank (ZMod 2) binaryCSSRep4 = 1 :=
    finrank_span_singleton fun h ↦ absurd (congr_fun h 0) (by decide)
  have hsum := Submodule.finrank_add_finrank_euclideanDual binaryCSSRep4
  have hr_eq := congrArg (fun C : LinearCode (ZMod 2) (Fin 4) ↦ Module.finrank (ZMod 2) C) heq
  change Module.finrank (ZMod 2) binaryCSSRep4 =
    Module.finrank (ZMod 2) binaryCSSRep4.euclideanDual at hr_eq
  rw [Fintype.card_fin] at hsum; omega
private lemma hammingMinDist_binaryCSSRep4 :
    (binaryCSSRep4 : Set (Fin 4 → ZMod 2)).hammingMinDist = 4 := by
  have hmem : (fun _ : Fin 4 ↦ (1 : ZMod 2)) ∈ (binaryCSSRep4 : Set (Fin 4 → ZMod 2)) \ {0} :=
    ⟨Submodule.subset_span rfl, by decide⟩
  rw [← Set.hammingMinWeight_diff_singleton_zero]; refine le_antisymm
    ((Set.hammingMinWeight_le hmem).trans (by decide)) ?_
  rw [Set.le_hammingMinWeight_iff ⟨_, hmem⟩]; rintro x ⟨hx, hx0⟩
  have hx' := mem_binaryCSSRep4_iff.mp hx; have hx0' : x ≠ 0 := by simpa using hx0
  clear hx hx0 hmem; decide +revert
private lemma hammingMinDist_binaryCSSParity4 :
    (binaryCSSParity4 : Set (Fin 4 → ZMod 2)).hammingMinDist = 2 := by
  let w : Fin 4 → ZMod 2 := fun i ↦ if i.val < 2 then 1 else 0
  have hmem : w ∈ (binaryCSSParity4 : Set (Fin 4 → ZMod 2)) \ {0} :=
    ⟨mem_binaryCSSParity4_iff.mpr (by decide), by decide⟩
  rw [← Set.hammingMinWeight_diff_singleton_zero]; refine le_antisymm
    ((Set.hammingMinWeight_le hmem).trans (by decide)) ?_
  rw [Set.le_hammingMinWeight_iff ⟨w, hmem⟩]; rintro x ⟨hx, hx0⟩
  have hx' := mem_binaryCSSParity4_iff.mp hx; have hx0' : x ≠ 0 := by simpa using hx0
  clear hx hx0 hmem w; decide +revert

/-- Concrete non-degeneracy witness: `(binaryCSSRep4, binaryCSSParity4)` is non-degenerate. -/
theorem not_isDegenerateCSS_binaryCSS4 : ¬ IsDegenerateCSS binaryCSSRep4 binaryCSSParity4 := by
  rw [not_isDegenerateCSS_iff_cssDistance_eq binaryCSSRep4_lt_parity4]
  have hd_diff : ((binaryCSSParity4 : Set (Fin 4 → ZMod 2)) \ binaryCSSRep4).hammingMinWeight = 2 :=
    (Set.hammingMinWeight_diff_eq_hammingMinDist_of_lt
      (Or.inr (by rw [hammingMinDist_binaryCSSParity4, hammingMinDist_binaryCSSRep4]; omega))).trans
      hammingMinDist_binaryCSSParity4
  rw [cssDistance_def, show binaryCSSRep4.euclideanDual = binaryCSSParity4 from rfl,
    show binaryCSSParity4.euclideanDual = binaryCSSRep4 by simp [binaryCSSParity4],
    hd_diff, hammingMinDist_binaryCSSParity4, min_self]

/-- Concrete non-vacuity witness: `cssQuantumCode binaryCSSRep4 binaryCSSParity4` is an exact
$\llbracket 4, 2, 2 \rrbracket_2$ qubit quantum error-correcting code. -/
theorem isExactQuditQuantumCode_binaryCSS4 :
    IsExactQuditQuantumCode (cssQuantumCode binaryCSSRep4 binaryCSSParity4) 2 2 := by
  have hr1 : Module.finrank (ZMod 2) binaryCSSRep4 = 1 :=
    finrank_span_singleton fun h ↦ absurd (congr_fun h 0) (by decide)
  have hsum := Submodule.finrank_add_finrank_euclideanDual binaryCSSRep4
  have hk : Module.finrank (ZMod 2) binaryCSSParity4 -
      Module.finrank (ZMod 2) binaryCSSRep4 = 2 := by
    change Module.finrank (ZMod 2) binaryCSSRep4.euclideanDual - _ = 2
    rw [Fintype.card_fin] at hsum; omega
  have hd : cssDistance binaryCSSRep4 binaryCSSParity4 = 2 := by
    rw [(not_isDegenerateCSS_iff_cssDistance_eq binaryCSSRep4_lt_parity4).mp
      not_isDegenerateCSS_binaryCSS4, show binaryCSSRep4.euclideanDual = binaryCSSParity4 from rfl,
      hammingMinDist_binaryCSSParity4, min_self]
  simpa [hk, hd] using isExactQuditQuantumCode_cssQuantumCode binaryCSSRep4_lt_parity4

/-- The $2$-dimensional subcode
$\mathrm{span}_{\mathbb{F}_2}\{(1, 0, 0, 0, 0), (0, 1, 1, 1, 1)\} \le \mathbb{F}_2^5$. -/
def binaryDegenerateCSSSub5 : LinearCode (ZMod 2) (Fin 5) :=
  Submodule.span (ZMod 2) {Pi.single 0 1, fun i ↦ if i = 0 then 0 else 1}
/-- The $4$-dimensional supercode $\{x \in \mathbb{F}_2^5 : x_1 + x_2 + x_3 + x_4 = 0\}$. -/
def binaryDegenerateCSSSuper5 : LinearCode (ZMod 2) (Fin 5) :=
  (Submodule.span (ZMod 2) {fun i : Fin 5 ↦ if i = 0 then (0 : ZMod 2) else 1}).euclideanDual

private lemma mem_binaryDegenerateCSSSub5_iff {x : Fin 5 → ZMod 2} :
    x ∈ binaryDegenerateCSSSub5 ↔ x 1 = x 2 ∧ x 2 = x 3 ∧ x 3 = x 4 := by
  refine ⟨fun hx ↦ by rcases Submodule.mem_span_pair.mp hx with ⟨a, b, rfl⟩; simp, fun h ↦ ?_⟩
  rw [show x = x 0 • Pi.single 0 1 + x 1 • (fun i ↦ if i = 0 then 0 else 1) by
    ext i; fin_cases i <;> simp [h.1, h.2.1, h.2.2]]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (.inl rfl)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (.inr rfl)))
private lemma mem_binaryDegenerateCSSSuper5_iff {x : Fin 5 → ZMod 2} :
    x ∈ binaryDegenerateCSSSuper5 ↔
      (fun i : Fin 5 ↦ if i = 0 then (0 : ZMod 2) else 1) ⬝ᵥ x = 0 := by
  rw [binaryDegenerateCSSSuper5, Submodule.mem_euclideanDual_span]; simp
private lemma finrank_binaryDegenerateCSSSub5 :
    Module.finrank (ZMod 2) binaryDegenerateCSSSub5 = 2 := by
  let v : Fin 2 → (Fin 5 → ZMod 2) := ![Pi.single 0 1, fun i ↦ if i = 0 then 0 else 1]
  have hli : LinearIndependent (ZMod 2) v := Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
    have h0 := congr_fun hg 0; have h1 := congr_fun hg 1
    simp [Fin.sum_univ_two, v] at h0 h1; fin_cases i <;> assumption
  have hrange : Set.range v = {Pi.single 0 1, fun i ↦ if i = 0 then 0 else 1} := by
    ext x; simp only [Set.mem_range, Fin.exists_fin_two, v, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rw [binaryDegenerateCSSSub5, ← hrange, finrank_span_eq_card hli, Fintype.card_fin]
private lemma finrank_binaryDegenerateCSSSuper5 :
    Module.finrank (ZMod 2) binaryDegenerateCSSSuper5 = 4 := by
  let v₁ : Fin 5 → ZMod 2 := fun i ↦ if i = 0 then 0 else 1
  have hr1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {v₁}) = 1 :=
    finrank_span_singleton fun h ↦ absurd (congr_fun h 1) (by decide)
  have hsum := Submodule.finrank_add_finrank_euclideanDual (Submodule.span (ZMod 2) {v₁})
  change Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {v₁}).euclideanDual = 4
  rw [Fintype.card_fin] at hsum; omega
private lemma binaryDegenerateCSSSub5_lt_super5 :
    binaryDegenerateCSSSub5 < binaryDegenerateCSSSuper5 := by
  refine lt_of_le_of_ne (by
    rw [binaryDegenerateCSSSub5, Submodule.span_le]; rintro x (rfl | rfl) <;>
      · rw [SetLike.mem_coe, mem_binaryDegenerateCSSSuper5_iff]; decide) fun heq ↦ ?_
  have hr := congrArg (fun C : LinearCode (ZMod 2) (Fin 5) ↦ Module.finrank (ZMod 2) C) heq
  rw [finrank_binaryDegenerateCSSSub5, finrank_binaryDegenerateCSSSuper5] at hr; omega
private lemma cssDistance_binaryCSS5_eq_two :
    cssDistance binaryDegenerateCSSSub5 binaryDegenerateCSSSuper5 = 2 := by
  let w : Fin 5 → ZMod 2 := fun i ↦ if i = 1 ∨ i = 2 then 1 else 0
  have hmem1 : w ∈ (binaryDegenerateCSSSuper5 : Set (Fin 5 → ZMod 2)) \ binaryDegenerateCSSSub5 :=
    ⟨mem_binaryDegenerateCSSSuper5_iff.mpr (by decide),
     by rw [SetLike.mem_coe, mem_binaryDegenerateCSSSub5_iff]; decide⟩
  have hwt1 : ((binaryDegenerateCSSSuper5 : Set (Fin 5 → ZMod 2)) \
      binaryDegenerateCSSSub5).hammingMinWeight = 2 := by
    refine le_antisymm ((Set.hammingMinWeight_le hmem1).trans (by decide)) ?_
    rw [Set.le_hammingMinWeight_iff ⟨w, hmem1⟩]; rintro x ⟨hx_sup, hx_not_sub⟩
    have hsup' := mem_binaryDegenerateCSSSuper5_iff.mp hx_sup
    have hnsub' : ¬ (x 1 = x 2 ∧ x 2 = x 3 ∧ x 3 = x 4) := fun h ↦
      hx_not_sub (mem_binaryDegenerateCSSSub5_iff.mpr h)
    clear hx_sup hx_not_sub hmem1 w; decide +revert
  have hmem2 : w ∈ (binaryDegenerateCSSSub5.euclideanDual : Set (Fin 5 → ZMod 2)) \
      binaryDegenerateCSSSuper5.euclideanDual :=
    ⟨by rw [SetLike.mem_coe, binaryDegenerateCSSSub5, Submodule.mem_euclideanDual_span]
        rintro y (rfl | rfl) <;> decide,
     by rw [SetLike.mem_coe, binaryDegenerateCSSSuper5, Submodule.euclideanDual_euclideanDual,
          Submodule.mem_span_singleton]; rintro ⟨a, ha⟩
        exact absurd ((congr_fun ha 1).symm.trans (congr_fun ha 3)) (by decide)⟩
  have hwt2 : ((binaryDegenerateCSSSub5.euclideanDual : Set (Fin 5 → ZMod 2)) \
      binaryDegenerateCSSSuper5.euclideanDual).hammingMinWeight = 2 := by
    refine le_antisymm ((Set.hammingMinWeight_le hmem2).trans (by decide)) ?_
    rw [Set.le_hammingMinWeight_iff ⟨w, hmem2⟩]; rintro z ⟨hz_dual1, hz_not_dual2⟩
    have hz1 := Submodule.mem_euclideanDual.mp hz_dual1 _ (Submodule.subset_span (.inl rfl))
    have hz2 := Submodule.mem_euclideanDual.mp hz_dual1 _ (Submodule.subset_span (.inr rfl))
    have hnz : ¬ (z 1 = z 2 ∧ z 2 = z 3 ∧ z 3 = z 4) := fun hm ↦ hz_not_dual2 <| by
      rw [SetLike.mem_coe, binaryDegenerateCSSSuper5, Submodule.euclideanDual_euclideanDual,
        Submodule.mem_span_singleton]
      exact ⟨z 1, by
        ext i; fin_cases i <;> simp [show z 0 = 0 by simpa using hz1, hm.1, hm.2.1, hm.2.2]⟩
    clear hz_dual1 hz_not_dual2 hmem2 hwt1 hmem1 w hz1; decide +revert
  rw [cssDistance_def, hwt1, hwt2, min_self]

/-- Concrete degeneracy witness: `(binaryDegenerateCSSSub5, binaryDegenerateCSSSuper5)` is
degenerate (`min d(C₂) d(C₁⊥) = 1 < 2 = cssDistance`). -/
theorem isDegenerateCSS_binaryCSS5 :
    IsDegenerateCSS binaryDegenerateCSSSub5 binaryDegenerateCSSSuper5 := by
  rw [isDegenerateCSS_iff, cssDistance_binaryCSS5_eq_two]
  have hv₀ : (Pi.single 0 (1 : ZMod 2) : Fin 5 → ZMod 2) ∈ binaryDegenerateCSSSuper5 :=
    binaryDegenerateCSSSub5_lt_super5.le (Submodule.subset_span (Or.inl rfl))
  have hd_le : (binaryDegenerateCSSSuper5 : Set (Fin 5 → ZMod 2)).hammingMinDist ≤ 1 :=
    (Set.hammingMinDist_le_hammingNorm binaryDegenerateCSSSuper5.zero_mem hv₀
      (by decide)).trans (by decide)
  exact lt_of_le_of_lt (min_le_left _ _) (Nat.lt_of_le_of_lt hd_le (by omega))

/-- Concrete degenerate quantum-code witness:
`cssQuantumCode binaryDegenerateCSSSub5 binaryDegenerateCSSSuper5` is an exact
$\llbracket 5, 2, 2 \rrbracket_2$ qubit quantum error-correcting code. -/
theorem isExactQuditQuantumCode_binaryCSS5 :
    IsExactQuditQuantumCode
      (cssQuantumCode binaryDegenerateCSSSub5 binaryDegenerateCSSSuper5) 2 2 := by
  have hk : Module.finrank (ZMod 2) binaryDegenerateCSSSuper5 -
      Module.finrank (ZMod 2) binaryDegenerateCSSSub5 = 2 := by
    rw [finrank_binaryDegenerateCSSSuper5, finrank_binaryDegenerateCSSSub5]
  simpa [hk, cssDistance_binaryCSS5_eq_two] using
    isExactQuditQuantumCode_cssQuantumCode binaryDegenerateCSSSub5_lt_super5

end Benchmarks

end Coding
