module

public import PaperLib.Algebra.LieCharPoly.Basic
public import PaperLib.Algebra.LieCharPoly.LinearFactors
public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.Algebra.Lie.Weights.RootSystem
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.RootSystem.Reduced
public import TauCeti.Algebra.Lie.Nilradical
public import TauCeti.Algebra.Lie.Weights.Borel

import PaperLib.Algebra.LieCharPoly.Sl2CharPoly
import PaperLib.Algebra.LieCharPoly.SolvableSplitting
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.CartanExists
import Mathlib.Algebra.Lie.Weights.Killing
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas
import TauCeti.Algebra.Lie.Solvable.Basic
import TauCeti.Algebra.Lie.Weights.Dimension
import TauCeti.LinearAlgebra.RootSystem.Height

/-!
# Borel Subalgebras, Spectral Matrices, and Linear Splitting of Parabolic Subalgebras

This module develops Borel and parabolic subalgebras of Lie algebras together with spectral
matrices of Lie algebras whose adjoint multivariable characteristic polynomial splits linearly:

1. `LieSubalgebra.IsBorelSubalgebra` and `LieSubalgebra.IsParabolicSubalgebra`, proved to include
   `TauCeti.borelSubalgebra H b` for finite-dimensional Killing Lie algebras in characteristic zero
   with splitting Cartan subalgebra `H` and base `b`, plus nilradical and dimension formulas.
2. `LieModule.IsSpectralMatrix` and `LieModule.spectralMatrix`, rank invariance across spectral
   matrices and basis changes, the factorization `LieModule.charPoly_borelSubalgebra`, and the
   identity equating the spectral rank of `TauCeti.borelSubalgebra H b` to `finrank K H`.
3. Characterizations of Borel subalgebras among parabolic subalgebras in characteristic zero via
   linear splitting of multivariable characteristic polynomials over an algebraically closed field.
4. The Cartan integer bound `|P.pairingIn ℤ i j| ≤ 3` (`RootPairing.abs_pairingIn_le_three`).

## Main declarations

* `IsSl2Triple.not_isSolvable_toLieSubalgebra`
* `LieSubalgebra.IsBorelSubalgebra`, `LieSubalgebra.IsParabolicSubalgebra`
* `LieSubalgebra.isBorelSubalgebra_borelSubalgebra`, `LieSubalgebra.nilradical_borelSubalgebra`
* `LieSubalgebra.finrank_borelSubalgebra`, `LieSubalgebra.finrank_nilradical_borelSubalgebra`
* `LieModule.IsSpectralMatrix`, `LieModule.spectralMatrix`,
  `LieModule.rank_spectralMatrix_eq_of_isSpectralMatrix`
* `LieModule.charPoly_borelSubalgebra`, `LieModule.rank_spectralMatrix_borelSubalgebra`
* `LieModule.isBorelSubalgebra_iff_splitsLinear_map_charPoly_of_isParabolicSubalgebra`
* `RootPairing.abs_pairingIn_le_three`

## References

* Amin Geng, Shoumin Liu, Xumin Wang, *Characteristic polynomials and finitely dimensional
  representations of simple Lie Algebras*, arXiv:2211.00979 (2022) (source licensed under CC0
  1.0).
-/

public section

namespace IsSl2Triple

/-- Over any commutative ring `R` in which `2` is invertible, the Lie subalgebra spanned
by an `𝔰𝔩₂`-triple `(h, e, f)` is perfect and nonzero, hence not solvable. -/
theorem not_isSolvable_toLieSubalgebra {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {h e f : L} (t : IsSl2Triple h e f) (htwo : IsUnit (2 : R)) :
    ¬ LieAlgebra.IsSolvable (t.toLieSubalgebra R) := by
  intro hsolv
  let T := t.toLieSubalgebra R
  let hT : T := ⟨h, IsSl2Triple.mem_toLieSubalgebra_iff.mpr ⟨(0 : R), 0, 1, by simp [t.lie_e_f]⟩⟩
  let eT : T := ⟨e, IsSl2Triple.mem_toLieSubalgebra_iff.mpr ⟨(1 : R), 0, 0, by simp⟩⟩
  let fT : T := ⟨f, IsSl2Triple.mem_toLieSubalgebra_iff.mpr ⟨(0 : R), 1, 0, by simp⟩⟩
  obtain ⟨u, hu⟩ := htwo
  have hlie_mem : ∀ x y : T, ⁅x, y⁆ ∈ LieAlgebra.derivedSeries R T 1 := fun x y ↦ by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)
  have hh_mem : hT ∈ LieAlgebra.derivedSeries R T 1 :=
    (Subtype.ext t.lie_e_f : ⁅eT, fT⁆ = hT) ▸ hlie_mem eT fT
  have he_mem : eT ∈ LieAlgebra.derivedSeries R T 1 := by
    have hsmul := Submodule.smul_mem (LieAlgebra.derivedSeries R T 1).toSubmodule (↑u⁻¹ : R)
      ((Subtype.ext (t.lie_h_e_smul (R := R)) : ⁅hT, eT⁆ = (2 : R) • eT) ▸ hlie_mem hT eT)
    rwa [smul_smul, ← hu, Units.inv_mul, one_smul] at hsmul
  have hf_mem : fT ∈ LieAlgebra.derivedSeries R T 1 := by
    have hneg := neg_mem
      ((Subtype.ext (t.lie_lie_smul_f (R := R)) : ⁅hT, fT⁆ = -((2 : R) • fT)) ▸ hlie_mem hT fT)
    have hsmul := Submodule.smul_mem (LieAlgebra.derivedSeries R T 1).toSubmodule (↑u⁻¹ : R)
      (by simpa using hneg : (2 : R) • fT ∈ LieAlgebra.derivedSeries R T 1)
    rwa [smul_smul, ← hu, Units.inv_mul, one_smul] at hsmul
  have h1 : LieAlgebra.derivedSeries R T 1 = ⊤ := eq_top_iff.mpr fun ⟨x, hx⟩ _ ↦ by
    obtain ⟨c₁, c₂, c₃, rfl⟩ := IsSl2Triple.mem_toLieSubalgebra_iff.mp hx
    have hxeq : (⟨c₁ • e + c₂ • f + c₃ • ⁅e, f⁆, hx⟩ : T) = c₁ • eT + c₂ • fT + c₃ • hT :=
      Subtype.ext (by simp [eT, fT, hT, t.lie_e_f])
    rw [hxeq]
    exact add_mem (add_mem (Submodule.smul_mem _ _ he_mem) (Submodule.smul_mem _ _ hf_mem))
      (Submodule.smul_mem _ _ hh_mem)
  obtain ⟨k, hk⟩ := (LieAlgebra.isSolvable_iff R T).mp hsolv
  rw [LieIdeal.derivedSeries_eq_top k h1] at hk
  have hhT0 : hT = 0 := (LieSubmodule.mem_bot hT).mp (hk ▸ LieSubmodule.mem_top hT)
  exact t.h_ne_zero (congrArg Subtype.val hhT0)

end IsSl2Triple

namespace LieSubalgebra

section AbstractBorelParabolic

/-- A Lie subalgebra `B` of `L` over `R` is a **Borel subalgebra** if it is solvable and maximal
among solvable `R`-Lie subalgebras of `L`. -/
class IsBorelSubalgebra (R : Type*) {L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (B : LieSubalgebra R L) : Prop where
  /-- A Borel subalgebra is solvable. -/
  isSolvable : LieAlgebra.IsSolvable B
  /-- Maximality of `B` among solvable `R`-Lie subalgebras of `L`. -/
  maximal : ∀ S : LieSubalgebra R L, LieAlgebra.IsSolvable S → B ≤ S → S = B

/-- A Lie subalgebra `P` of `L` over `R` is a **parabolic subalgebra** if it contains a Borel
subalgebra of `L`. -/
def IsParabolicSubalgebra (R : Type*) {L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (P : LieSubalgebra R L) : Prop :=
  ∃ B : LieSubalgebra R L, B.IsBorelSubalgebra R ∧ B ≤ P

theorem isParabolicSubalgebra_def (R : Type*) {L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] :
    IsParabolicSubalgebra R (L := L) =
      fun P ↦ ∃ B : LieSubalgebra R L, B.IsBorelSubalgebra R ∧ B ≤ P := by
  rfl

@[simp, grind =]
theorem isParabolicSubalgebra_iff (R : Type*) {L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] (P : LieSubalgebra R L) :
    P.IsParabolicSubalgebra R ↔ ∃ B : LieSubalgebra R L, B.IsBorelSubalgebra R ∧ B ≤ P := by
  rfl

/-- Every Borel subalgebra is parabolic. -/
theorem isParabolicSubalgebra_of_isBorelSubalgebra {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {B : LieSubalgebra R L} (hB : B.IsBorelSubalgebra R) :
    B.IsParabolicSubalgebra R :=
  ⟨B, hB, le_rfl⟩

/-- A parabolic subalgebra is a Borel subalgebra if and only if it is solvable. -/
theorem isBorelSubalgebra_iff_isSolvable_of_isParabolicSubalgebra {R L : Type*} [CommRing R]
    [LieRing L] [LieAlgebra R L] {P : LieSubalgebra R L} (hP : P.IsParabolicSubalgebra R) :
    P.IsBorelSubalgebra R ↔ LieAlgebra.IsSolvable P := by
  refine ⟨fun h ↦ h.isSolvable, fun hsolv ↦ ?_⟩
  obtain ⟨B, hB, hBP⟩ := (isParabolicSubalgebra_iff R P).mp hP
  rwa [hB.maximal P hsolv hBP]

end AbstractBorelParabolic

section StandardBorel

open LieAlgebra LieModule

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (IsKilling.rootSystem H).Base)

private def heightAtLeastSet (k : ℕ) : Set H.root :=
  {α ∈ TauCeti.posRoots (IsKilling.rootSystem H) b | ((k + 1 : ℕ) : ℤ) ≤ b.height α}

/-- When two positive roots `α, β` have a nontrivial sum root space, their sum is a positive root
`γ` of height `b.height α + b.height β`. -/
protected theorem exists_posRoot_add_of_rootSpace_ne_bot {α β : H.root}
    (hα : α ∈ TauCeti.posRoots (IsKilling.rootSystem H) b)
    (hβ : β ∈ TauCeti.posRoots (IsKilling.rootSystem H) b)
    (hne : rootSpace H ((α : H → K) + (β : H → K)) ≠ ⊥) :
    ∃ γ : H.root, γ ∈ TauCeti.posRoots (IsKilling.rootSystem H) b ∧
      (γ : H → K) = (α : H → K) + (β : H → K) ∧ b.height γ = b.height α + b.height β := by
  have hpos := TauCeti.isSpecialClosedRootSet_posRoots (H := H) b
  have hnz : (⟨(α : H → K) + (β : H → K), hne⟩ : Weight K H L).IsNonZero := fun hzero ↦ by
    have hroot : (IsKilling.rootSystem H).root α = -(IsKilling.rootSystem H).root β := by
      ext z; have hz := congrFun hzero z
      simp only [Weight.coe_weight_mk, Pi.add_apply, Pi.zero_apply, Weight.toLinear_apply] at hz
      simp only [IsKilling.rootSystem_root_apply, LinearMap.neg_apply, Weight.toLinear_apply]
      linear_combination hz
    exact hpos.reflectionPerm_self_notMem β hβ
      (((RootPairing.root_eq_neg_iff (IsKilling.rootSystem H)).mp hroot) ▸ hα)
  let γ : H.root := ⟨⟨(α : H → K) + (β : H → K), hne⟩, by simpa [LieSubalgebra.root] using hnz⟩
  have hγroot : (IsKilling.rootSystem H).root γ =
      (IsKilling.rootSystem H).root α + (IsKilling.rootSystem H).root β := by ext z; simp [γ]
  have hht := TauCeti.heightLinearMap_root (IsKilling.rootSystem H) b γ
  rw [hγroot, map_add, TauCeti.heightLinearMap_root, TauCeti.heightLinearMap_root,
    ← Int.cast_add] at hht
  exact ⟨γ, hpos.add_mem α hα β hβ γ hγroot, rfl, Int.cast_injective hht.symm⟩

private theorem rootSpaceSpan_heightAtLeastSet_zero :
    TauCeti.rootSpaceSpan H (heightAtLeastSet H b 0) =
      TauCeti.rootSpaceSpan H (TauCeti.posRoots (IsKilling.rootSystem H) b) := by
  congr 1; ext α
  simp only [heightAtLeastSet, Set.mem_ofPred_eq, zero_add, Nat.cast_one, and_iff_left_iff_imp]
  exact TauCeti.one_le_height_of_mem_posRoots (IsKilling.rootSystem H) b

private theorem lie_mem_rootSpaceSpan_heightAtLeastSet {j k : ℕ} {x y : L}
    (hx : x ∈ TauCeti.rootSpaceSpan H (heightAtLeastSet H b j))
    (hy : y ∈ TauCeti.rootSpaceSpan H (heightAtLeastSet H b k)) :
    ⁅x, y⁆ ∈ TauCeti.rootSpaceSpan H (heightAtLeastSet H b (j + k + 1)) := by
  rw [TauCeti.rootSpaceSpan_eq_iSup] at hx hy
  refine LieSubmodule.iSup_induction
    (motive := fun x ↦ ⁅x, y⁆ ∈ TauCeti.rootSpaceSpan H (heightAtLeastSet H b (j + k + 1))) _ hx
    (fun α x hxα ↦ ?_) (by simp) (fun _ _ hu hv ↦ by rw [add_lie]; exact add_mem hu hv)
  refine LieSubmodule.iSup_induction
    (motive := fun y ↦ ⁅x, y⁆ ∈ TauCeti.rootSpaceSpan H (heightAtLeastSet H b (j + k + 1))) _ hy
    (fun β y hyβ ↦ ?_) (by simp) (fun _ _ hu hv ↦ by rw [lie_add]; exact add_mem hu hv)
  have hxy := lie_mem_genWeightSpace_of_mem_genWeightSpace hxα hyβ
  rcases eq_or_ne (rootSpace H ((α.val : H → K) + (β.val : H → K))) ⊥ with hbot | hne
  · change ⁅x, y⁆ ∈ rootSpace H ((α.val : H → K) + (β.val : H → K)) at hxy
    rw [hbot, LieSubmodule.mem_bot] at hxy; simp [hxy]
  · obtain ⟨γ, hγpos, hγcoe, hγht⟩ :=
      LieSubalgebra.exists_posRoot_add_of_rootSpace_ne_bot H b α.property.1 β.property.1 hne
    have hht : ((j + k + 1 + 1 : ℕ) : ℤ) ≤ b.height γ := by
      have hα := α.property.2; have hβ := β.property.2; push_cast at hα hβ ⊢; omega
    exact TauCeti.rootSpace_le_rootSpaceSpan (S := heightAtLeastSet H b (j + k + 1))
      (α := γ) ⟨hγpos, hht⟩ (hγcoe ▸ hxy)

/-- The positive nilradical viewed as a Lie ideal inside `TauCeti.borelSubalgebra H b`. -/
protected noncomputable def borelPosIdeal : LieIdeal K (TauCeti.borelSubalgebra H b) where
  toSubmodule :=
    ((TauCeti.positiveNilradical H b).comap (TauCeti.borelSubalgebra H b).incl).toSubmodule
  lie_mem {x _} hy := TauCeti.lie_mem_positiveNilradical_of_mem_borelSubalgebra H b x.property hy

private noncomputable def heightAtLeastSubmodule (k : ℕ) :
    LieSubmodule K (TauCeti.borelSubalgebra H b) (TauCeti.borelSubalgebra H b) where
  toSubmodule :=
    (TauCeti.rootSpaceSpan H (heightAtLeastSet H b k)).toSubmodule.comap
      (TauCeti.borelSubalgebra H b).incl.toLinearMap
  lie_mem {x y} hy := by
    change ⁅(x : L), (y : L)⁆ ∈ TauCeti.rootSpaceSpan H (heightAtLeastSet H b k)
    have hxsup : (x : L) ∈
        (H : Submodule K L) ⊔ (TauCeti.positiveNilradical H b : Submodule K L) := by
      rw [← TauCeti.borelSubalgebra_toSubmodule]; exact x.property
    obtain ⟨h₀, hh₀, n₀, hn₀, hxn⟩ := Submodule.mem_sup.mp hxsup
    rw [← hxn, add_lie]
    have hy' : (y : L) ∈ TauCeti.rootSpaceSpan H (heightAtLeastSet H b k) := hy
    have hh_mem : ⁅h₀, (y : L)⁆ ∈ TauCeti.rootSpaceSpan H (heightAtLeastSet H b k) :=
      (TauCeti.rootSpaceSpan H (heightAtLeastSet H b k)).lie_mem (x := (⟨h₀, hh₀⟩ : H)) hy'
    have hn0 : n₀ ∈ TauCeti.rootSpaceSpan H (heightAtLeastSet H b 0) := by
      rwa [rootSpaceSpan_heightAtLeastSet_zero, ← TauCeti.mem_positiveNilradical]
    have hn_mem : ⁅n₀, (y : L)⁆ ∈ TauCeti.rootSpaceSpan H (heightAtLeastSet H b k) :=
      TauCeti.rootSpaceSpan_mono
        (fun (γ : H.root) (hγ : γ ∈ heightAtLeastSet H b (0 + k + 1)) ↦
          show γ ∈ heightAtLeastSet H b k from
            ⟨hγ.1, by have h2 := hγ.2; push_cast at h2 ⊢; omega⟩)
        (lie_mem_rootSpaceSpan_heightAtLeastSet H b hn0 hy')
    exact add_mem hh_mem hn_mem

private theorem lcs_borelPosIdeal_le_heightAtLeastSubmodule (k : ℕ) :
    (LieSubalgebra.borelPosIdeal H b).lcs (TauCeti.borelSubalgebra H b) (k + 1) ≤
      heightAtLeastSubmodule H b k := by
  induction k with
  | zero =>
    rw [LieIdeal.lcs_succ, LieIdeal.lcs_zero]
    refine (LieSubmodule.lie_le_left _ _).trans fun z hz ↦ ?_
    change (z : L) ∈ TauCeti.rootSpaceSpan H (heightAtLeastSet H b 0)
    rw [rootSpaceSpan_heightAtLeastSet_zero, ← TauCeti.mem_positiveNilradical]
    exact hz
  | succ k ih =>
    rw [LieIdeal.lcs_succ, LieSubmodule.lie_le_iff]
    intro u hu v hv
    have hu0 : (u : L) ∈ TauCeti.rootSpaceSpan H (heightAtLeastSet H b 0) := by
      rw [rootSpaceSpan_heightAtLeastSet_zero, ← TauCeti.mem_positiveNilradical]; exact hu
    have hv' : (v : L) ∈ TauCeti.rootSpaceSpan H (heightAtLeastSet H b k) := ih hv
    change ((⁅u, v⁆ : TauCeti.borelSubalgebra H b) : L) ∈
      TauCeti.rootSpaceSpan H (heightAtLeastSet H b (k + 1))
    simpa [Nat.zero_add] using lie_mem_rootSpaceSpan_heightAtLeastSet H b hu0 hv'

private theorem lcs_borelPosIdeal_coe_mem (k : ℕ) {x : TauCeti.borelSubalgebra H b}
    (hx : x ∈ (LieSubalgebra.borelPosIdeal H b).lcs (TauCeti.borelSubalgebra H b) (k + 1)) :
    (x : L) ∈ TauCeti.rootSpaceSpan H (heightAtLeastSet H b k) :=
  lcs_borelPosIdeal_le_heightAtLeastSubmodule H b k hx

private theorem isNilpotent_borelPosIdeal :
    LieRing.IsNilpotent (LieSubalgebra.borelPosIdeal H b) := by
  rw [LieIdeal.isNilpotent_iff_exists_lcs_eq_bot]
  let M : ℕ := ∑ α : H.root, (b.height α).natAbs + 1
  refine ⟨M + 1, _root_.eq_bot_iff.mpr fun x hx ↦ ?_⟩
  have hmem := lcs_borelPosIdeal_coe_mem H b M hx
  have hempty : heightAtLeastSet H b M = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun α ⟨_, hα⟩ ↦ by
    have hle := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ α)
      (f := fun β : H.root ↦ (b.height β).natAbs)
    have hleZ : ((b.height α).natAbs : ℤ) ≤ ((∑ β : H.root, (b.height β).natAbs : ℕ) : ℤ) :=
      Int.ofNat_le.mpr hle
    have habs : b.height α ≤ ((b.height α).natAbs : ℤ) := Int.le_natAbs
    have hM : ((M + 1 : ℕ) : ℤ) = ((∑ β : H.root, (b.height β).natAbs : ℕ) : ℤ) + 2 := by
      dsimp only [M]; push_cast; ring
    rw [hM] at hα
    omega
  rw [hempty, TauCeti.rootSpaceSpan_eq_iSup, iSup_of_empty, LieSubmodule.mem_bot] at hmem
  exact (LieSubmodule.mem_bot _).mpr (Subtype.ext hmem)

private theorem ad_pow_sub_smul_mem_heightAtLeastSet {h : H} {n : L}
    (hn : n ∈ TauCeti.positiveNilradical H b) (hxB : (h : L) + n ∈ TauCeti.borelSubalgebra H b)
    {α : H.root} (hα : α ∈ TauCeti.posRoots (IsKilling.rootSystem H) b)
    {k : ℕ} (hk : b.height α = ((k + 1 : ℕ) : ℤ)) {v : L} (hv : v ∈ rootSpace H (α : H → K))
    (m : ℕ) :
    (((ad K (TauCeti.borelSubalgebra H b) ⟨(h : L) + n, hxB⟩ ^ m)
        ⟨v, TauCeti.positiveNilradical_le_borelSubalgebra H b
          (TauCeti.mem_positiveNilradical_of_mem_rootSpace H b hα hv)⟩ :
          TauCeti.borelSubalgebra H b) : L) -
      ((α : Weight K H L) h) ^ m • v ∈ TauCeti.rootSpaceSpan H (heightAtLeastSet H b (k + 1)) := by
  let xB : TauCeti.borelSubalgebra H b := ⟨(h : L) + n, hxB⟩
  let vB : TauCeti.borelSubalgebra H b := ⟨v, TauCeti.positiveNilradical_le_borelSubalgebra H b
    (TauCeti.mem_positiveNilradical_of_mem_rootSpace H b hα hv)⟩
  induction m with
  | zero => simp
  | succ m ih =>
    set w : L := ((ad K (TauCeti.borelSubalgebra H b) xB ^ m) vB : L)
    set u : L := w - ((α : Weight K H L) h) ^ m • v
    have hw_eq : w = ((α : Weight K H L) h) ^ m • v + u := by simp [u]
    have hstep : (((ad K (TauCeti.borelSubalgebra H b) xB ^ (m + 1)) vB :
        TauCeti.borelSubalgebra H b) : L) = ⁅(h : L) + n, w⁆ := by rw [pow_succ']; rfl
    have hlie_h : ⁅(h : L), v⁆ = ((α : Weight K H L) h) • v :=
      IsKilling.lie_eq_smul_of_mem_rootSpace hv h
    rw [hstep, hw_eq, add_lie, lie_add, lie_add, lie_smul, lie_smul,
      hlie_h, smul_smul, mul_comm, ← pow_succ']
    have hgoal : (((α : Weight K H L) h) ^ (m + 1) • v + ⁅(h : L), u⁆ +
        (((α : Weight K H L) h) ^ m • ⁅n, v⁆ + ⁅n, u⁆)) - ((α : Weight K H L) h) ^ (m + 1) • v =
        ⁅(h : L), u⁆ + (((α : Weight K H L) h) ^ m • ⁅n, v⁆ + ⁅n, u⁆) := by abel
    rw [hgoal]
    have hn0 : n ∈ TauCeti.rootSpaceSpan H (heightAtLeastSet H b 0) := by
      rwa [rootSpaceSpan_heightAtLeastSet_zero, ← TauCeti.mem_positiveNilradical]
    have hnv : ⁅n, v⁆ ∈ TauCeti.rootSpaceSpan H (heightAtLeastSet H b (k + 1)) := by
      simpa [Nat.zero_add] using lie_mem_rootSpaceSpan_heightAtLeastSet H b hn0
        (TauCeti.rootSpace_le_rootSpaceSpan (S := heightAtLeastSet H b k)
          ⟨hα, le_of_eq hk.symm⟩ hv)
    have hnu : ⁅n, u⁆ ∈ TauCeti.rootSpaceSpan H (heightAtLeastSet H b (k + 1)) :=
      TauCeti.rootSpaceSpan_mono
        (fun (β : H.root) (hβ : β ∈ heightAtLeastSet H b (0 + (k + 1) + 1)) ↦
          show β ∈ heightAtLeastSet H b (k + 1) from
            ⟨hβ.1, by have h2 := hβ.2; push_cast at h2 ⊢; omega⟩)
        (lie_mem_rootSpaceSpan_heightAtLeastSet H b hn0 ih)
    exact add_mem ((TauCeti.rootSpaceSpan H (heightAtLeastSet H b (k + 1))).lie_mem (x := h) ih)
      (add_mem (Submodule.smul_mem _ _ hnv) hnu)

/-- The nilradical of the standard Borel subalgebra `TauCeti.borelSubalgebra H b` coincides (as a
Lie subalgebra) with the pullback of `TauCeti.positiveNilradical H b`. -/
theorem nilradical_borelSubalgebra :
    (TauCeti.LieAlgebra.nilradical K (TauCeti.borelSubalgebra H b) :
        LieSubalgebra K (TauCeti.borelSubalgebra H b)) =
      (TauCeti.positiveNilradical H b).comap (TauCeti.borelSubalgebra H b).incl := by
  change (TauCeti.LieAlgebra.nilradical K (TauCeti.borelSubalgebra H b)).toLieSubalgebra =
    (LieSubalgebra.borelPosIdeal H b).toLieSubalgebra
  congr 1
  refine le_antisymm (fun x hx ↦ ?_)
    (LieIdeal.le_nilradical K (TauCeti.borelSubalgebra H b) (LieSubalgebra.borelPosIdeal H b)
      (isNilpotent_borelPosIdeal H b))
  obtain ⟨m, hm⟩ := TauCeti.LieAlgebra.isNilpotent_ad_of_mem_nilradical hx
  have hxsup : (x : L) ∈
      (H : Submodule K L) ⊔ (TauCeti.positiveNilradical H b : Submodule K L) := by
    rw [← TauCeti.borelSubalgebra_toSubmodule]; exact x.property
  obtain ⟨h₀, hh₀, n, hn, hxn⟩ := Submodule.mem_sup.mp hxsup
  let h : H := ⟨h₀, hh₀⟩
  have hx_coe : (h : L) + n ∈ TauCeti.borelSubalgebra H b := by
    change h₀ + n ∈ TauCeti.borelSubalgebra H b
    rw [hxn]
    exact x.property
  have hpos_zero : ∀ α ∈ TauCeti.posRoots (IsKilling.rootSystem H) b,
      (α : Weight K H L) h = 0 := fun α hα ↦ by
    have h1le := TauCeti.one_le_height_of_mem_posRoots (IsKilling.rootSystem H) b hα
    obtain ⟨k, hk⟩ : ∃ k : ℕ, b.height α = ((k + 1 : ℕ) : ℤ) := ⟨(b.height α - 1).toNat, by omega⟩
    obtain ⟨v, hv, hv0⟩ := Weight.exists_ne_zero (R := K) (L := H) (M := L) α.val
    have hx_eq : x = ⟨(h : L) + n, hx_coe⟩ := Subtype.ext hxn.symm
    have hpow0 : ((ad K (TauCeti.borelSubalgebra H b) ⟨(h : L) + n, hx_coe⟩ ^ m)
        ⟨v, TauCeti.positiveNilradical_le_borelSubalgebra H b
          (TauCeti.mem_positiveNilradical_of_mem_rootSpace H b hα hv)⟩ :
        TauCeti.borelSubalgebra H b) = 0 := by rw [← hx_eq, hm]; rfl
    have hmem := ad_pow_sub_smul_mem_heightAtLeastSet H b hn hx_coe hα hk hv m
    rw [hpow0, ZeroMemClass.coe_zero, zero_sub, neg_mem_iff] at hmem
    have hle_ne : TauCeti.rootSpaceSpan H (heightAtLeastSet H b (k + 1)) ≤
        TauCeti.genWeightSpaceSpan H L {ψ : H → K | ψ ≠ (α : H → K)} :=
      TauCeti.rootSpaceSpan_le_iff.mpr fun β hβ ↦ TauCeti.genWeightSpace_le_genWeightSpaceSpan
        fun hβα ↦ by
          have hβht := hβ.2
          rw [Subtype.ext (Weight.ext (congrFun hβα)), hk] at hβht; push_cast at hβht; omega
    have hdisj : Disjoint (genWeightSpace L (α : H → K))
        (TauCeti.genWeightSpaceSpan H L {ψ : H → K | ψ ≠ (α : H → K)}) :=
      TauCeti.disjoint_genWeightSpace_genWeightSpaceSpan H L (by simp)
    have hsmul0 : ((α : Weight K H L) h) ^ m • v = 0 :=
      Submodule.disjoint_def.mp (LieSubmodule.disjoint_toSubmodule.mpr hdisj) _
        (Submodule.smul_mem _ _ hv) (hle_ne hmem)
    exact (smul_eq_zero.mp hsmul0).elim eq_zero_of_pow_eq_zero fun hvf ↦ absurd hvf hv0
  have h_all : h ∈ ⨅ χ : Weight K H L, χ.ker := by
    rw [Submodule.mem_iInf]
    intro χ
    rw [LinearMap.mem_ker, Weight.toLinear_apply]
    by_cases hχ : χ.IsNonZero
    · let α : H.root := ⟨χ, by simpa [LieSubalgebra.root] using hχ⟩
      rcases TauCeti.mem_posRoots_or_mem_negRoots (IsKilling.rootSystem H) b α with hpos | hneg
      · exact hpos_zero α hpos
      · have hval := hpos_zero (-α) (TauCeti.neg_mem_posRoots_of_mem_negRoots b hneg)
        have hcoe : ((-α : H.root) : Weight K H L) = -χ := IsKilling.val_neg_root
        rwa [hcoe, Weight.coe_neg, Pi.neg_apply, neg_eq_zero] at hval
    · rw [not_not] at hχ; rw [hχ.eq]; rfl
  rw [IsKilling.iInf_ker_weight_eq_bot, Submodule.mem_bot] at h_all
  change (x : L) ∈ TauCeti.positiveNilradical H b
  have hh₀_zero : h₀ = 0 := congrArg Subtype.val h_all
  rw [← hxn, hh₀_zero, zero_add]; exact hn

/-- Membership in the nilradical of `TauCeti.borelSubalgebra H b` coincides with membership in
`TauCeti.positiveNilradical H b`. -/
theorem mem_nilradical_borelSubalgebra_iff {x : TauCeti.borelSubalgebra H b} :
    x ∈ TauCeti.LieAlgebra.nilradical K (TauCeti.borelSubalgebra H b) ↔
      (x : L) ∈ TauCeti.positiveNilradical H b := by
  rw [← LieIdeal.mem_toLieSubalgebra, nilradical_borelSubalgebra, LieSubalgebra.mem_comap]; rfl

/-- The standard Borel subalgebra `TauCeti.borelSubalgebra H b` is solvable. -/
theorem isSolvable_borelSubalgebra : LieAlgebra.IsSolvable (TauCeti.borelSubalgebra H b) := by
  rw [LieAlgebra.isSolvable_iff_ideal_quotient (LieSubalgebra.borelPosIdeal H b)]
  have _ : LieRing.IsNilpotent (LieSubalgebra.borelPosIdeal H b) := isNilpotent_borelPosIdeal H b
  refine ⟨inferInstance, ?_⟩
  have _ : IsLieAbelian (TauCeti.borelSubalgebra H b ⧸ LieSubalgebra.borelPosIdeal H b) :=
    ⟨fun p q ↦ by
      induction p using Submodule.Quotient.induction_on with | H x =>
      induction q using Submodule.Quotient.induction_on with | H y =>
      change LieSubmodule.Quotient.mk' (LieSubalgebra.borelPosIdeal H b) ⁅x, y⁆ = 0
      rw [LieSubmodule.Quotient.mk_eq_zero]
      exact TauCeti.lie_mem_positiveNilradical_of_mem_borelSubalgebra_of_mem_borelSubalgebra
        H b x.property y.property⟩
  infer_instance

/-- Over a field of characteristic zero, `TauCeti.borelSubalgebra H b` is a maximal solvable
subalgebra (`IsBorelSubalgebra K`). -/
theorem isBorelSubalgebra_borelSubalgebra :
    (TauCeti.borelSubalgebra H b).IsBorelSubalgebra K where
  isSolvable := isSolvable_borelSubalgebra H b
  maximal S hS hBS := le_antisymm (by
    let S_mod : LieSubmodule K H L :=
      { S.toSubmodule with
        lie_mem := fun {h _} hx ↦ S.lie_mem (hBS (TauCeti.le_borelSubalgebra H b h.property)) hx }
    change S_mod.toSubmodule ≤ (TauCeti.borelSubalgebra H b).toSubmodule
    conv_lhs => rw [LieModule.eq_iSup_inf_genWeightSpace K H L S_mod]
    rw [LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun χ ↦ ?_
    by_cases hχ : χ.IsNonZero
    · let α : H.root := ⟨χ, by simpa [LieSubalgebra.root] using hχ⟩
      rcases TauCeti.mem_posRoots_or_mem_negRoots (IsKilling.rootSystem H) b α with hpos | hneg
      · exact inf_le_right.trans fun x hx ↦ TauCeti.positiveNilradical_le_borelSubalgebra H b
          (TauCeti.mem_positiveNilradical_of_mem_rootSpace H b hpos hx)
      · refine (le_of_eq ((Submodule.eq_bot_iff _).mpr fun f₀ hf₀ ↦ ?_)).trans bot_le
        by_contra hf₀_ne
        obtain ⟨h, e, f, t, he, hf⟩ :=
          IsKilling.exists_isSl2Triple_of_weight_isNonZero (Weight.IsNonZero.neg hχ)
        have hf_mem : f ∈ rootSpace H (χ : H → K) := by rwa [Weight.coe_neg, neg_neg] at hf
        have hspan := IsKilling.toSubmodule_rootSpace_eq_span χ hχ f₀ hf₀_ne hf₀.2
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp
          (hspan ▸ (show f ∈ (rootSpace H (χ : H → K)).toSubmodule from hf_mem))
        have hfS : c • f₀ ∈ S := S.smul_mem c hf₀.1
        have hcoe : ((-α : H.root) : H → K) = (-χ : Weight K H L) :=
          congrArg DFunLike.coe (IsKilling.val_neg_root (i := α))
        have heS : e ∈ S := hBS (TauCeti.positiveNilradical_le_borelSubalgebra H b
          (TauCeti.mem_positiveNilradical_of_mem_rootSpace H b
            (TauCeti.neg_mem_posRoots_of_mem_negRoots b hneg) (hcoe.symm ▸ he)))
        have hhS : h ∈ S := t.lie_e_f ▸ S.lie_mem heS hfS
        have hTS : t.toLieSubalgebra K ≤ S := fun z hz ↦ by
          obtain ⟨c₁, c₂, c₃, rfl⟩ := IsSl2Triple.mem_toLieSubalgebra_iff.mp hz
          rw [t.lie_e_f]
          exact add_mem (add_mem (S.smul_mem c₁ heS) (S.smul_mem c₂ hfS)) (S.smul_mem c₃ hhS)
        exact t.not_isSolvable_toLieSubalgebra (isUnit_iff_ne_zero.mpr two_ne_zero)
          (LieSubalgebra.inclusion_injective hTS).lieAlgebra_isSolvable
    · rw [not_not] at hχ
      refine inf_le_right.trans ?_
      rw [hχ.eq]
      exact ((congrArg LieSubmodule.toSubmodule (LieAlgebra.rootSpace_zero_eq K L H)).trans
        H.coe_toLieSubmodule).trans_le (TauCeti.le_borelSubalgebra H b)) hBS

/-- Every Lie subalgebra containing `TauCeti.borelSubalgebra H b` is parabolic. -/
theorem isParabolicSubalgebra_of_borelSubalgebra_le {P : LieSubalgebra K L}
    (hP : TauCeti.borelSubalgebra H b ≤ P) : P.IsParabolicSubalgebra K :=
  ⟨TauCeti.borelSubalgebra H b, isBorelSubalgebra_borelSubalgebra H b, hP⟩

/-- The dimension of `TauCeti.borelSubalgebra H b` equals `finrank K H` plus the number of positive
roots. -/
theorem finrank_borelSubalgebra :
    Module.finrank K (TauCeti.borelSubalgebra H b) =
      Module.finrank K H + (TauCeti.posRoots (IsKilling.rootSystem H) b).ncard := by
  have hcompl := Submodule.finrank_add_eq_of_isCompl
    (TauCeti.isCompl_negativeNilradical_borelSubalgebra H b)
  have hneg : Module.finrank K (TauCeti.negativeNilradical H b).toSubmodule =
      (TauCeti.posRoots (IsKilling.rootSystem H) b).ncard := by
    change Module.finrank K (TauCeti.negativeNilradical H b) = _
    rw [Module.finrank_eq_nat_card_basis (TauCeti.negativeNilradicalBasis H b),
      Nat.card_coe_set_eq]
  have hB : Module.finrank K (TauCeti.borelSubalgebra H b).toSubmodule =
      Module.finrank K (TauCeti.borelSubalgebra H b) := rfl
  have hL := TauCeti.finrank_eq_finrank_cartan_add_two_mul_ncard_posRoots (H := H) b
  omega

/-- The dimension of `TauCeti.positiveNilradical H b` equals the number of positive roots. -/
theorem finrank_positiveNilradical :
    Module.finrank K (TauCeti.positiveNilradical H b) =
      (TauCeti.posRoots (IsKilling.rootSystem H) b).ncard := by
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (H : Submodule K L)
    (TauCeti.positiveNilradical H b : Submodule K L)
  rw [← TauCeti.borelSubalgebra_toSubmodule,
    (TauCeti.disjoint_cartan_positiveNilradical H b).eq_bot, _root_.finrank_bot, add_zero] at hsup
  have hH : Module.finrank K (H : Submodule K L) = Module.finrank K H := rfl
  have hN : Module.finrank K (TauCeti.positiveNilradical H b : Submodule K L) =
      Module.finrank K (TauCeti.positiveNilradical H b) := rfl
  have hB : Module.finrank K (TauCeti.borelSubalgebra H b : Submodule K L) =
      Module.finrank K H + (TauCeti.posRoots (IsKilling.rootSystem H) b).ncard :=
    finrank_borelSubalgebra H b
  omega

/-- The dimension of the nilradical of `TauCeti.borelSubalgebra H b` equals the number of positive
roots. -/
theorem finrank_nilradical_borelSubalgebra :
    Module.finrank K (TauCeti.LieAlgebra.nilradical K (TauCeti.borelSubalgebra H b)) =
      (TauCeti.posRoots (IsKilling.rootSystem H) b).ncard := by
  let e : ↥(TauCeti.LieAlgebra.nilradical K (TauCeti.borelSubalgebra H b)) ≃ₗ[K]
      ↥(TauCeti.positiveNilradical H b) :=
    { toFun := fun x ↦ ⟨(x.val : L), (mem_nilradical_borelSubalgebra_iff H b).mp x.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun y ↦ ⟨⟨y.val, TauCeti.positiveNilradical_le_borelSubalgebra H b y.property⟩,
        (mem_nilradical_borelSubalgebra_iff H b).mpr y.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [LinearEquiv.finrank_eq e, finrank_positiveNilradical]

end StandardBorel

end LieSubalgebra

namespace LieModule

open scoped Matrix

section SpectralMatrix

/-- A matrix `M : Matrix ι ι K` is a **spectral matrix** of a finite-dimensional Lie algebra `L`
with respect to a basis `B : Module.Basis ι K L` if its rows give a complete linear factorization
of the adjoint characteristic polynomial `charPoly K L L B`. -/
def IsSpectralMatrix {K L ι : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [Fintype ι] (B : Module.Basis ι K L) (M : Matrix ι ι K) : Prop :=
  charPoly K L L B = ∏ i : ι, MvPolynomial.monicLinearPoly (M i)

theorem isSpectralMatrix_def {K L ι : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [Fintype ι] (B : Module.Basis ι K L) :
    IsSpectralMatrix B = fun M : Matrix ι ι K ↦
      charPoly K L L B = ∏ i : ι, MvPolynomial.monicLinearPoly (M i) := by
  rfl

@[simp, grind =]
theorem isSpectralMatrix_iff {K L ι : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [Fintype ι] (B : Module.Basis ι K L) (M : Matrix ι ι K) :
    IsSpectralMatrix B M ↔ charPoly K L L B = ∏ i : ι, MvPolynomial.monicLinearPoly (M i) := by
  rfl

private theorem list_prod_get_map {α β : Type*} [CommMonoid β] (f : α → β) :
    ∀ l : List α, (∏ k : Fin l.length, f (l.get k)) = (l.map f).prod
  | [] => by simp
  | a :: l => by
    rw [List.map_cons, List.prod_cons]
    dsimp only [List.length_cons]
    rw [Fin.prod_univ_succ]
    simp

/-- The adjoint characteristic polynomial `charPoly K L L B` splits into linear factors over `K` if
and only if `B` admits a spectral matrix over `K`. -/
theorem splitsLinear_charPoly_adjoint_iff_exists_isSpectralMatrix {K L ι : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [Fintype ι] (B : Module.Basis ι K L) :
    MvPolynomial.SplitsLinear (charPoly K L L B) ↔ ∃ M : Matrix ι ι K, IsSpectralMatrix B M := by
  refine ⟨fun hsplit ↦ ?_, fun ⟨M, hM⟩ ↦ ?_⟩
  · classical
    have hev : MvPolynomial.eval (Option.elim' (1 : K) 0) (charPoly K L L B) = 1 := by
      have heq : (Option.elim' (1 : K) 0 : Option ι → K) = fun x ↦ Option.elim x 1 0 :=
        funext fun x ↦ by cases x <;> rfl
      rw [heq]; exact eval_charPoly_optionElim_one (V := L) B
    obtain ⟨μ, hμ⟩ := (MvPolynomial.splitsLinear_iff_exists_weightPoly
      (isHomogeneous_charPoly (V := L) B) hev).mp hsplit
    let s : Multiset (ι → K) :=
      μ.coeff.support.val.bind fun w ↦ Multiset.replicate (μ.coeff w) w
    have hcard : s.card = Fintype.card ι := by
      have hdeg := congrArg MvPolynomial.totalDegree hμ
      rw [totalDegree_charPoly (V := L) B, MvPolynomial.totalDegree_weightPoly,
        Module.finrank_eq_card_basis B] at hdeg
      dsimp only [s, Finsupp.sum] at hdeg ⊢
      rw [Multiset.card_bind]
      simpa [Multiset.card_replicate] using hdeg.symm
    have hprod : (s.map MvPolynomial.monicLinearPoly).prod = MvPolynomial.weightPoly μ := by
      dsimp only [s]
      rw [MvPolynomial.weightPoly_def, Finset.prod, Multiset.map_bind, Multiset.prod_bind]
      simp
    let l : List (ι → K) := s.toList
    have hlen : l.length = Fintype.card ι := (Multiset.length_toList s).trans hcard
    let e : ι ≃ Fin l.length := (Fintype.equivFin ι).trans (finCongr hlen.symm)
    refine ⟨Matrix.of fun i ↦ l.get (e i), ?_⟩
    rw [isSpectralMatrix_iff, hμ, ← hprod, ← Multiset.coe_toList s, Multiset.map_coe,
      Multiset.prod_coe, ← list_prod_get_map MvPolynomial.monicLinearPoly l]
    exact (Equiv.prod_comp e (fun k ↦ MvPolynomial.monicLinearPoly (l.get k))).symm
  · rw [(isSpectralMatrix_iff B M).mp hM]
    exact MvPolynomial.splitsLinear_finsetProd _ _ fun i _ ↦
      MvPolynomial.splitsLinear_monicLinearPoly (M i)

/-- Canonical choice of a spectral matrix for a Lie algebra `L` with basis `B` when
`charPoly K L L B` splits linearly over `K`, defaulting to `0` otherwise. -/
noncomputable def spectralMatrix {K L ι : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [Fintype ι] (B : Module.Basis ι K L) : Matrix ι ι K :=
  let _ := Classical.propDecidable (∃ M : Matrix ι ι K, IsSpectralMatrix B M)
  if h : ∃ M : Matrix ι ι K, IsSpectralMatrix B M then h.choose else 0

theorem spectralMatrix_def {K L ι : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [Fintype ι] (B : Module.Basis ι K L) :
    spectralMatrix B =
      (let _ := Classical.propDecidable (∃ M : Matrix ι ι K, IsSpectralMatrix B M)
       if h : ∃ M : Matrix ι ι K, IsSpectralMatrix B M then h.choose else 0) := by
  rfl

/-- Whenever `charPoly K L L B` splits linearly over `K`, `spectralMatrix B` is a spectral matrix
for `B`. -/
theorem isSpectralMatrix_spectralMatrix {K L ι : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [Fintype ι] {B : Module.Basis ι K L}
    (h : MvPolynomial.SplitsLinear (charPoly K L L B)) :
    IsSpectralMatrix B (spectralMatrix B) := by
  classical
  have hex := (splitsLinear_charPoly_adjoint_iff_exists_isSpectralMatrix B).mp h
  rw [spectralMatrix_def]
  dsimp only
  rw [dite_eq_left hex]
  exact hex.choose_spec

/-- When `charPoly K L L B` does not split linearly over `K`, `spectralMatrix B = 0`. -/
theorem spectralMatrix_eq_zero_of_not_splitsLinear {K L ι : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] [Fintype ι] {B : Module.Basis ι K L}
    (h : ¬ MvPolynomial.SplitsLinear (charPoly K L L B)) :
    spectralMatrix B = 0 := by
  classical
  have hne := mt (splitsLinear_charPoly_adjoint_iff_exists_isSpectralMatrix B).mpr h
  rw [spectralMatrix_def]
  dsimp only
  rw [dite_eq_right hne]

private theorem charPolyRename_monicLinearPoly {R ι₁ ι₂ : Type*} [CommRing R] [Fintype ι₁]
    [Fintype ι₂] (P : Matrix ι₂ ι₁ R) (w : ι₁ → R) :
    MvPolynomial.charPolyRename P (MvPolynomial.monicLinearPoly w) =
      MvPolynomial.monicLinearPoly (Matrix.vecMul w Pᵀ) := by
  rw [MvPolynomial.monicLinearPoly_def, MvPolynomial.monicLinearPoly_def, map_add,
    MvPolynomial.charPolyRename_X_none, map_sum]
  congr 1
  simp_rw [map_mul, MvPolynomial.charPolyRename_def, MvPolynomial.aeval_C,
    MvPolynomial.algebraMap_eq, ← MvPolynomial.charPolyRename_def,
    MvPolynomial.charPolyRename_X_some, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    ∑ j : ι₁, MvPolynomial.C (w j) * (MvPolynomial.C (P i j) * MvPolynomial.X (some i))
      = ∑ j : ι₁, MvPolynomial.C (w j * P i j) * MvPolynomial.X (some i) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, ← map_mul]
    _ = MvPolynomial.C (Matrix.vecMul w Pᵀ i) * MvPolynomial.X (some i) := by
        rw [← Finset.sum_mul, ← map_sum]; rfl

private theorem range_row_eq_of_prod_monicLinearPoly_eq {K ι : Type*} [Field K] [Fintype ι]
    {M₁ M₂ : Matrix ι ι K}
    (h : (∏ i : ι, MvPolynomial.monicLinearPoly (M₁ i)) =
      ∏ i : ι, MvPolynomial.monicLinearPoly (M₂ i)) :
    Set.range M₁.row = Set.range M₂.row := by
  classical
  rw [MvPolynomial.weightPoly_eq_prod_monicLinearPoly (fun i ↦ M₁ i),
    MvPolynomial.weightPoly_eq_prod_monicLinearPoly (fun i ↦ M₂ i)] at h
  have hμ := MvPolynomial.weightPoly_injective h
  have hmem : ∀ (M : Matrix ι ι K) (w : ι → K),
      (∑ i : ι, AddMonoidAlgebra.single (M i) (1 : ℕ)).coeff w ≠ 0 ↔
        w ∈ Set.range M.row := fun M w ↦ by
    have happly : (∑ i : ι, AddMonoidAlgebra.single (M i) (1 : ℕ)).coeff w =
        ∑ i : ι, if w = M i then 1 else 0 := by
      rw [AddMonoidAlgebra.coeff_sum, sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [happly, Ne, Finset.sum_eq_zero_iff]
    push Not; simp [Matrix.row_def, eq_comm]
  ext w; rw [← hmem M₁ w, ← hmem M₂ w, hμ]

/-- **Uniqueness and basis invariance of spectral-matrix rank**: any two spectral matrices `M₁`
(with respect to basis `B₁`) and `M₂` (with respect to basis `B₂`) of `L` have the same rank. -/
theorem rank_eq_of_isSpectralMatrix {K L ι₁ ι₂ : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [Fintype ι₁] [Fintype ι₂] {B₁ : Module.Basis ι₁ K L}
    {B₂ : Module.Basis ι₂ K L} {M₁ : Matrix ι₁ ι₁ K} {M₂ : Matrix ι₂ ι₂ K}
    (h₁ : IsSpectralMatrix B₁ M₁) (h₂ : IsSpectralMatrix B₂ M₂) :
    M₁.rank = M₂.rank := by
  classical
  let A : Matrix ι₁ ι₂ K := B₁.toMatrix B₂
  let A_inv : Matrix ι₂ ι₁ K := B₂.toMatrix B₁
  have hAA : A * A_inv = 1 := Module.Basis.toMatrix_mul_toMatrix_flip B₁ B₂
  have hAA' : A_inv * A = 1 := Module.Basis.toMatrix_mul_toMatrix_flip B₂ B₁
  let φ : (ι₁ → K) ≃ₗ[K] (ι₂ → K) :=
    { toFun := fun w ↦ Matrix.vecMul w A
      map_add' := fun u v ↦ Matrix.add_vecMul A u v
      map_smul' := fun c u ↦ Matrix.smul_vecMul c u A
      invFun := fun z ↦ Matrix.vecMul z A_inv
      left_inv := fun w ↦ by dsimp only; rw [Matrix.vecMul_vecMul, hAA, Matrix.vecMul_one]
      right_inv := fun z ↦ by dsimp only; rw [Matrix.vecMul_vecMul, hAA', Matrix.vecMul_one] }
  let e : ι₂ ≃ ι₁ := B₂.indexEquiv B₁
  let M' : Matrix ι₂ ι₂ K := Matrix.of fun r ↦ φ (M₁ (e r))
  have hM' : IsSpectralMatrix B₂ M' := by
    rw [isSpectralMatrix_iff, charPoly_basisChange B₁ B₂, (isSpectralMatrix_iff B₁ M₁).mp h₁,
      map_prod]
    refine (Finset.prod_congr rfl fun i _ ↦ ?_).trans
      (Equiv.prod_comp e (fun i ↦ MvPolynomial.monicLinearPoly (φ (M₁ i)))).symm
    rw [charPolyRename_monicLinearPoly, Matrix.transpose_transpose]; rfl
  have hrange_M' : Set.range M'.row = φ '' Set.range M₁.row := by
    ext z; simp only [Matrix.row_def, M', Set.mem_range, Set.mem_image]
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨M₁ (e r), ⟨e r, rfl⟩, hr⟩,
      fun ⟨_, ⟨i, rfl⟩, hz⟩ ↦
        ⟨e.symm i, by change φ (M₁ (e (e.symm i))) = z; rw [e.apply_symm_apply]; exact hz⟩⟩
  have hrange_eq := range_row_eq_of_prod_monicLinearPoly_eq
    ((isSpectralMatrix_iff B₂ M').mp hM' |>.symm.trans ((isSpectralMatrix_iff B₂ M₂).mp h₂))
  rw [← Matrix.finrank_span_range_row M₁, ← Matrix.finrank_span_range_row M₂, ← hrange_eq,
    hrange_M', show (⇑φ '' Set.range M₁.row) = (φ.toLinearMap '' Set.range M₁.row) from rfl,
    ← Submodule.map_span]
  exact (φ.finrank_map_eq _).symm

/-- For any spectral matrix `M` with respect to `B`, `(spectralMatrix B).rank = M.rank`. -/
theorem rank_spectralMatrix_eq_of_isSpectralMatrix {K L ι : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] [Fintype ι] {B : Module.Basis ι K L}
    {M : Matrix ι ι K} (hM : IsSpectralMatrix B M) :
    (spectralMatrix B).rank = M.rank :=
  rank_eq_of_isSpectralMatrix (isSpectralMatrix_spectralMatrix
    ((splitsLinear_charPoly_adjoint_iff_exists_isSpectralMatrix B).mpr ⟨M, hM⟩)) hM

/-- Unconditional basis invariance of `(spectralMatrix B).rank`. -/
theorem rank_spectralMatrix_basisChange {K L ι₁ ι₂ : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [Fintype ι₁] [Fintype ι₂] (B₁ : Module.Basis ι₁ K L)
    (B₂ : Module.Basis ι₂ K L) :
    (spectralMatrix B₁).rank = (spectralMatrix B₂).rank := by
  by_cases h₁ : MvPolynomial.SplitsLinear (charPoly K L L B₁)
  · have h₂ : MvPolynomial.SplitsLinear (charPoly K L L B₂) := by
      have h1' :
          MvPolynomial.SplitsLinear (MvPolynomial.map (RingHom.id K) (charPoly K L L B₁)) := by
        simpa [MvPolynomial.map_id] using h₁
      have h2' :=
        (splitsLinear_map_charPoly_basisChange_iff (V := L) (RingHom.id K) B₁ B₂).mpr h1'
      simpa [MvPolynomial.map_id] using h2'
    exact rank_eq_of_isSpectralMatrix (isSpectralMatrix_spectralMatrix h₁)
      (isSpectralMatrix_spectralMatrix h₂)
  · have h₂ : ¬ MvPolynomial.SplitsLinear (charPoly K L L B₂) := fun h ↦ h₁ <| by
      have h2' :
          MvPolynomial.SplitsLinear (MvPolynomial.map (RingHom.id K) (charPoly K L L B₂)) := by
        simpa [MvPolynomial.map_id] using h
      have h1' :=
        (splitsLinear_map_charPoly_basisChange_iff (V := L) (RingHom.id K) B₁ B₂).mp h2'
      simpa [MvPolynomial.map_id] using h1'
    rw [spectralMatrix_eq_zero_of_not_splitsLinear h₁,
      spectralMatrix_eq_zero_of_not_splitsLinear h₂, Matrix.rank_zero, Matrix.rank_zero]

end SpectralMatrix

section BorelCharPolyAndRank

open LieAlgebra

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (IsKilling.rootSystem H).Base)

private noncomputable def posRootVec (α : TauCeti.posRoots (IsKilling.rootSystem H) b) : L :=
  (Weight.exists_ne_zero (R := K) (L := H) (M := L) α.val.val).choose

private theorem posRootVec_mem_rootSpace (α : TauCeti.posRoots (IsKilling.rootSystem H) b) :
    posRootVec H b α ∈ rootSpace H ((α.val : Weight K H L) : H → K) :=
  (Weight.exists_ne_zero (R := K) (L := H) (M := L) α.val.val).choose_spec.1

private theorem posRootVec_ne_zero (α : TauCeti.posRoots (IsKilling.rootSystem H) b) :
    posRootVec H b α ≠ 0 :=
  (Weight.exists_ne_zero (R := K) (L := H) (M := L) α.val.val).choose_spec.2

private noncomputable def posRootBasis :
    Module.Basis (TauCeti.posRoots (IsKilling.rootSystem H) b) K
      (LieSubalgebra.borelPosIdeal H b) := by
  let I := LieSubalgebra.borelPosIdeal H b
  let vec : TauCeti.posRoots (IsKilling.rootSystem H) b → I := fun α ↦
    ⟨⟨posRootVec H b α, TauCeti.positiveNilradical_le_borelSubalgebra H b
      (TauCeti.mem_positiveNilradical_of_mem_rootSpace H b α.property
          (posRootVec_mem_rootSpace H b α))⟩,
      TauCeti.mem_positiveNilradical_of_mem_rootSpace H b α.property
          (posRootVec_mem_rootSpace H b α)⟩
  let inclL : I →ₗ[K] L :=
    (TauCeti.borelSubalgebra H b).toSubmodule.subtype.comp I.toSubmodule.subtype
  have hli : LinearIndependent K vec := by
    refine LinearIndependent.of_comp inclL ?_
    have hind : iSupIndep fun α : TauCeti.posRoots (IsKilling.rootSystem H) b ↦
        (rootSpace H (((α : H.root) : Weight K H L) : H → K) : Submodule K L) :=
      (LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace K H L)).comp
        fun _ _ hαβ ↦ Subtype.ext (Subtype.ext (Weight.ext (congrFun hαβ)))
    exact hind.linearIndependent _ (posRootVec_mem_rootSpace H b) (posRootVec_ne_zero H b)
  have hspan : ⊤ ≤ Submodule.span K (Set.range vec) := by
    rintro ⟨⟨x, hxB⟩, hxN⟩ -
    have hx' : x ∈ ⨆ α : TauCeti.posRoots (IsKilling.rootSystem H) b,
        (rootSpace H ((α : H.root) : H → K)).toSubmodule := by
      rw [← LieSubmodule.iSup_toSubmodule, ← TauCeti.rootSpaceSpan_eq_iSup]
      exact (TauCeti.mem_positiveNilradical H b x).mp hxN
    have hle : (⨆ α : TauCeti.posRoots (IsKilling.rootSystem H) b,
        (rootSpace H ((α : H.root) : H → K)).toSubmodule) ≤
        (Submodule.span K (Set.range vec)).map inclL := by
      rw [Submodule.map_span, ← Set.range_comp]
      refine iSup_le fun α ↦ (IsKilling.toSubmodule_rootSpace_eq_span α.val.val
        (LieSubalgebra.isNonZero_coe_root α.val) (posRootVec H b α) (posRootVec_ne_zero H b α)
        (posRootVec_mem_rootSpace H b α)).trans_le
        (Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨α, rfl⟩))
    obtain ⟨w, hw, hwx⟩ := hle hx'
    obtain rfl : w = ⟨⟨x, hxB⟩, hxN⟩ := Subtype.ext (Subtype.ext hwx)
    exact hw
  exact Module.Basis.mk hli hspan

private theorem posRootBasis_coe (α : TauCeti.posRoots (IsKilling.rootSystem H) b) :
    ((posRootBasis H b α : TauCeti.borelSubalgebra H b) : L) = posRootVec H b α := by
  simp [posRootBasis]

/-- **Adjoint multivariable characteristic polynomial of a standard Borel subalgebra**: for any
basis `B` of `TauCeti.borelSubalgebra H b`, `charPoly` factors as `X none ^ finrank K H` times the
product over all positive roots `α` of `monicLinearPoly` evaluated at `borelCharacter H b α ∘ B`. -/
theorem charPoly_borelSubalgebra {ι : Type*} [Fintype ι]
    (B : Module.Basis ι K (TauCeti.borelSubalgebra H b)) :
    charPoly K (TauCeti.borelSubalgebra H b) (TauCeti.borelSubalgebra H b) B =
      MvPolynomial.X none ^ Module.finrank K H *
        ∏ α ∈ TauCeti.posRootsFinset (IsKilling.rootSystem H) b,
          MvPolynomial.monicLinearPoly
            (fun i ↦ TauCeti.borelCharacter H b (α : Module.Dual K H) (B i)) := by
  classical
  let B₀ := TauCeti.borelSubalgebra H b
  let I := LieSubalgebra.borelPosIdeal H b
  rw [charPoly_eq_mul_of_exact B I, mul_comm]
  congr 1
  · have _ : LieModule.IsTrivial B₀ (B₀ ⧸ I) := ⟨fun x q ↦ by
      induction q using Submodule.Quotient.induction_on with | H y =>
      change LieSubmodule.Quotient.mk' I ⁅x, y⁆ = 0
      rw [LieSubmodule.Quotient.mk_eq_zero]
      exact TauCeti.lie_mem_positiveNilradical_of_mem_borelSubalgebra_of_mem_borelSubalgebra
        H b x.property y.property⟩
    rw [charPoly_of_isTrivial B]
    have hadd : Module.finrank K (B₀ ⧸ I) + Module.finrank K I.toSubmodule =
        Module.finrank K (TauCeti.borelSubalgebra H b) :=
      Submodule.finrank_quotient_add_finrank I.toSubmodule
    have hI : Module.finrank K I.toSubmodule =
        (TauCeti.posRoots (IsKilling.rootSystem H) b).ncard := by
      change Module.finrank K I = _
      rw [Module.finrank_eq_nat_card_basis (posRootBasis H b), Nat.card_coe_set_eq]
    have hB₀ := LieSubalgebra.finrank_borelSubalgebra H b
    rw [hI, hB₀] at hadd
    rw [show Module.finrank K (B₀ ⧸ I) = Module.finrank K H by omega]
  · let P := IsKilling.rootSystem H
    let m := Fintype.card (TauCeti.posRoots P b)
    let e₀ : Fin m ≃ TauCeti.posRoots P b := (Fintype.equivFin (TauCeti.posRoots P b)).symm
    let σ : Equiv.Perm (Fin m) :=
      Tuple.sort fun k : Fin m ↦ OrderDual.toDual (b.height (e₀ k).val)
    let α : Fin m ≃ TauCeti.posRoots P b := σ.trans e₀
    have hα_anti : ∀ {k₁ k₂ : Fin m}, k₁ ≤ k₂ → b.height (α k₂).val ≤ b.height (α k₁).val :=
      fun hk ↦ Tuple.monotone_sort (fun k : Fin m ↦ OrderDual.toDual (b.height (e₀ k).val)) hk
    let u : Module.Basis (Fin m) K I := (posRootBasis H b).reindex α.symm
    have hu_coe : ∀ k : Fin m, ((u k : B₀) : L) = posRootVec H b (α k) := fun k ↦ by
      simp [u, posRootBasis_coe]
    let Ssub : Fin (m + 1) → Submodule K I := fun j ↦
      Submodule.span K (u '' {k : Fin m | k.val < j.val})
    have hact_vec : ∀ (k : Fin m) (x : B₀),
        ⁅x, u k⁆ - TauCeti.borelCharacter H b ((α k).val : Module.Dual K H) x • u k ∈
          Ssub k.castSucc := fun k x ↦ by
      have hxsup : (x : L) ∈
          (H : Submodule K L) ⊔ (TauCeti.positiveNilradical H b : Submodule K L) := by
        rw [← TauCeti.borelSubalgebra_toSubmodule]; exact x.property
      obtain ⟨h₀, hh₀, n₀, hn₀, hxn⟩ := Submodule.mem_sup.mp hxsup
      have hchar : TauCeti.borelCharacter H b ((α k).val : Module.Dual K H) x =
          ((α k).val : Weight K H L) ⟨h₀, hh₀⟩ := by
        have hdecomp : x = ⟨h₀, TauCeti.le_borelSubalgebra H b hh₀⟩ +
            ⟨n₀, TauCeti.positiveNilradical_le_borelSubalgebra H b hn₀⟩ := Subtype.ext hxn.symm
        rw [hdecomp, map_add, TauCeti.borelCharacter_apply_of_mem_cartan H b _ hh₀,
          TauCeti.borelCharacter_apply_of_mem_positiveNilradical H b _ hn₀, add_zero]
        rfl
      have hval : ((⁅x, u k⁆ -
          TauCeti.borelCharacter H b ((α k).val : Module.Dual K H) x • u k : I) : L) =
          ⁅n₀, posRootVec H b (α k)⁆ := by
        change ⁅(x : L), ((u k : B₀) : L)⁆ - _ • ((u k : B₀) : L) = _
        have hlie_h : ⁅h₀, posRootVec H b (α k)⁆ =
            ((α k).val : Weight K H L) ⟨h₀, hh₀⟩ • posRootVec H b (α k) :=
          IsKilling.lie_eq_smul_of_mem_rootSpace (posRootVec_mem_rootSpace H b (α k)) ⟨h₀, hh₀⟩
        rw [hu_coe, hchar, ← hxn, add_lie, hlie_h, add_sub_cancel_left]
      have hn_mem : ∀ z ∈ TauCeti.rootSpaceSpan H (TauCeti.posRoots P b),
          ∃ w ∈ Ssub k.castSucc, ((w : B₀) : L) = ⁅z, posRootVec H b (α k)⁆ := fun z hz ↦ by
        rw [TauCeti.rootSpaceSpan_eq_iSup] at hz
        refine LieSubmodule.iSup_induction
          (motive := fun z ↦ ∃ w ∈ Ssub k.castSucc, ((w : B₀) : L) = ⁅z, posRootVec H b (α k)⁆)
          _ hz (fun β z hzβ ↦ ?_) ⟨0, zero_mem _, by simp⟩
          (fun z₁ z₂ ⟨w₁, hw₁, heq₁⟩ ⟨w₂, hw₂, heq₂⟩ ↦ ⟨w₁ + w₂, add_mem hw₁ hw₂, by
            change ((w₁ : B₀) : L) + ((w₂ : B₀) : L) = _; rw [heq₁, heq₂, add_lie]⟩)
        have hzw := lie_mem_genWeightSpace_of_mem_genWeightSpace hzβ
          (posRootVec_mem_rootSpace H b (α k))
        rcases eq_or_ne (rootSpace H ((β.val : H → K) + ((α k).val : H → K))) ⊥ with hbot | hne
        · change ⁅z, posRootVec H b (α k)⁆ ∈ rootSpace H ((β.val : H → K) + ((α k).val : H →
            K)) at hzw
          rw [hbot, LieSubmodule.mem_bot] at hzw; exact ⟨0, zero_mem _, hzw.symm⟩
        · obtain ⟨γ, hγpos, hγcoe, hγht⟩ :=
            LieSubalgebra.exists_posRoot_add_of_rootSpace_ne_bot H b β.property (α k).property hne
          obtain ⟨k', hk'⟩ := α.surjective ⟨γ, hγpos⟩
          have hk'1 : (α k').val = γ := congrArg Subtype.val hk'
          have hk'lt : k'.val < k.val := by
            by_contra hge
            have hht_le := hα_anti (Fin.le_def.mpr (not_lt.mp hge))
            have hβ1 := TauCeti.one_le_height_of_mem_posRoots P b β.property
            rw [hk'1, hγht] at hht_le; omega
          have hspan1 := IsKilling.toSubmodule_rootSpace_eq_span (α k').val.val
            (LieSubalgebra.isNonZero_coe_root (α k').val) (posRootVec H b (α k'))
            (posRootVec_ne_zero H b (α k')) (posRootVec_mem_rootSpace H b (α k'))
          have hzw' : ⁅z, posRootVec H b (α k)⁆ ∈
              (rootSpace H ((α k').val.val : H → K)).toSubmodule := by
            change ⁅z, posRootVec H b (α k)⁆ ∈ rootSpace H ((α k').val : H → K)
            rwa [hk'1, hγcoe]
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan1 ▸ hzw')
          refine ⟨c • u k', Submodule.smul_mem _ c (Submodule.subset_span ⟨k', hk'lt, rfl⟩), ?_⟩
          change c • ((u k' : B₀) : L) = _; rw [hu_coe, hc]
      obtain ⟨w, hw, hweq⟩ := hn_mem n₀ ((TauCeti.mem_positiveNilradical H b n₀).mp hn₀)
      have hweq' : w =
          ⁅x, u k⁆ - TauCeti.borelCharacter H b ((α k).val : Module.Dual K H) x • u k :=
        Subtype.ext (Subtype.ext (hweq.trans hval.symm))
      rwa [← hweq']
    have hS_mono : Monotone Ssub := fun _ _ hij ↦
      Submodule.span_mono (Set.image_mono fun k (hk : k.val < _) ↦
        Nat.lt_of_lt_of_le hk (Fin.le_def.mp hij))
    let F : Fin (m + 1) → LieSubmodule K B₀ I := fun j ↦
      { Ssub j with
        lie_mem := fun {x v} hv ↦ by
          change v ∈ Ssub j at hv
          change ⁅x, v⁆ ∈ Ssub j
          induction hv using Submodule.span_induction with
          | mem _ hmem =>
            obtain ⟨k, hk, rfl⟩ := hmem
            have hsub := hS_mono (Fin.le_def.mpr (Nat.le_of_lt hk)) (hact_vec k x)
            rw [← sub_add_cancel ⁅x, u k⁆
              (TauCeti.borelCharacter H b ((α k).val : Module.Dual K H) x • u k)]
            exact add_mem hsub (Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩))
          | zero => simp
          | add _ _ _ _ hy₁ hy₂ => rw [lie_add]; exact add_mem hy₁ hy₂
          | smul c _ _ hy => rw [lie_smul]; exact Submodule.smul_mem _ c hy }
    have hF0 : F 0 = ⊥ := LieSubmodule.toSubmodule_injective (by change Ssub 0 = ⊥; simp [Ssub])
    have hFtop : F (Fin.last m) = ⊤ := LieSubmodule.toSubmodule_injective (by
      change Ssub (Fin.last m) = ⊤
      dsimp only [Ssub]
      rw [show {k : Fin m | k.val < (Fin.last m).val} = Set.univ from
        Set.eq_univ_of_forall fun k ↦ k.isLt, Set.image_univ, u.span_eq])
    have hF_finrank : ∀ j : Fin (m + 1), Module.finrank K (F j) = j.val := fun j ↦ by
      let f : {k : Fin m // k.val < j.val} → I := fun k ↦ u k.val
      have hli : LinearIndependent K f := u.linearIndependent.comp Subtype.val Subtype.val_injective
      have hrange : Set.range f = u '' {k : Fin m | k.val < j.val} := by ext v; simp [f]
      change Module.finrank K (Submodule.span K (u '' {k : Fin m | k.val < j.val})) = j.val
      rw [← hrange, finrank_span_eq_card hli,
        Fintype.card_of_subtype (Finset.univ.filter fun k : Fin m ↦ k.val < j.val) (by simp)]
      refine (Finset.card_bij (fun k _ ↦ k.val)
        (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun r hr ↦ ⟨⟨r, lt_of_lt_of_le (Finset.mem_range.mp hr) j.is_le⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩)).trans
        (Finset.card_range j.val)
    have hstep : ∀ k : Fin m,
        Module.finrank K (↥(F k.succ) ⧸ (F k.castSucc).comap (F k.succ).incl) = 1 := fun k ↦ by
      let N : Submodule K ↥(F k.succ) := ((F k.castSucc).comap (F k.succ).incl).toSubmodule
      have hadd := Submodule.finrank_quotient_add_finrank N
      have hmap : N.map (F k.succ).toSubmodule.subtype = (F k.castSucc).toSubmodule := by
        ext v
        simp only [N, Submodule.mem_map, Submodule.coe_subtype]
        refine ⟨?_, fun hv ↦ ⟨⟨v, hS_mono k.castSucc_le_succ hv⟩, hv, rfl⟩⟩
        rintro ⟨⟨w, _⟩, hw, rfl⟩
        exact hw
      have hN : Module.finrank K N = Module.finrank K (F k.castSucc) := by
        change Module.finrank K N = Module.finrank K (F k.castSucc).toSubmodule
        rw [← hmap, Submodule.finrank_map_subtype_eq]; rfl
      have hQ : Module.finrank K (↥(F k.succ) ⧸ N) =
          Module.finrank K (↥(F k.succ) ⧸ (F k.castSucc).comap (F k.succ).incl) := rfl
      rw [hQ, hN, hF_finrank k.castSucc, hF_finrank k.succ] at hadd
      simp only [Fin.val_castSucc, Fin.val_succ] at hadd; omega
    have hact : ∀ (k : Fin m) (x : B₀), ∀ v ∈ F k.succ,
        ⁅x, v⁆ - TauCeti.borelCharacter H b ((α k).val : Module.Dual K H) x • v ∈ F k.castSucc :=
      fun k x v hv ↦ by
        change v ∈ Ssub k.succ at hv
        induction hv using Submodule.span_induction with
        | mem _ hmem =>
          obtain ⟨r, hr, rfl⟩ := hmem
          rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
          · have hur : u r ∈ F k.castSucc := Submodule.subset_span ⟨r, hlt, rfl⟩
            exact sub_mem ((F k.castSucc).lie_mem hur) (Submodule.smul_mem _ _ hur)
          · obtain rfl : r = k := Fin.ext heq; exact hact_vec r x
        | zero => simp
        | add v₁ v₂ _ _ hv₁ hv₂ =>
          have heq : ⁅x, v₁ + v₂⁆ -
              TauCeti.borelCharacter H b ((α k).val : Module.Dual K H) x • (v₁ + v₂) =
              (⁅x, v₁⁆ - TauCeti.borelCharacter H b ((α k).val : Module.Dual K H) x • v₁) +
              (⁅x, v₂⁆ - TauCeti.borelCharacter H b ((α k).val : Module.Dual K H) x • v₂) := by
            rw [lie_add, smul_add]; abel
          rw [heq]; exact add_mem hv₁ hv₂
        | smul c y _ hy =>
          rw [lie_smul, smul_comm, ← smul_sub]; exact Submodule.smul_mem _ c hy
    rw [charPoly_eq_prod_of_flag B F hF0 hFtop hS_mono
      (fun k x ↦ TauCeti.borelCharacter H b ((α k).val : Module.Dual K H) x) hstep hact,
      Equiv.prod_comp α (fun β : TauCeti.posRoots P b ↦ MvPolynomial.monicLinearPoly
        (fun i ↦ TauCeti.borelCharacter H b (β.val : Module.Dual K H) (B i)))]
    exact Finset.prod_bij (fun β _ ↦ β.val)
      (fun β _ ↦ (TauCeti.mem_posRootsFinset P b β.val).mpr β.property)
          (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun γ hγ ↦ ⟨⟨γ, (TauCeti.mem_posRootsFinset P b γ).mp hγ⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)

/-- The adjoint characteristic polynomial of `TauCeti.borelSubalgebra H b` splits into linear
factors over `K` itself. -/
theorem splitsLinear_charPoly_borelSubalgebra {ι : Type*} [Fintype ι]
    (B : Module.Basis ι K (TauCeti.borelSubalgebra H b)) :
    MvPolynomial.SplitsLinear
      (charPoly K (TauCeti.borelSubalgebra H b) (TauCeti.borelSubalgebra H b) B) := by
  rw [charPoly_borelSubalgebra H b B]
  exact ((MvPolynomial.splitsLinear_X none).pow _).mul
    (MvPolynomial.splitsLinear_finsetProd _ _ fun _ _ ↦ MvPolynomial.splitsLinear_monicLinearPoly _)

/-- Every spectral matrix of `TauCeti.borelSubalgebra H b` (with respect to any basis `B`) has
rank equal to `Module.finrank K H`. -/
theorem rank_of_isSpectralMatrix_borelSubalgebra {ι : Type*} [Fintype ι]
    {B : Module.Basis ι K (TauCeti.borelSubalgebra H b)} {M : Matrix ι ι K}
    (hM : IsSpectralMatrix B M) :
    M.rank = Module.finrank K H := by
  classical
  let B₀ := TauCeti.borelSubalgebra H b
  let N₀ := TauCeti.positiveNilradical H b
  let P := IsKilling.rootSystem H
  let bH : Module.Basis (Fin (Module.finrank K H)) K H := Module.finBasis K H
  let eN : TauCeti.posRoots P b ≃ (TauCeti.posRootsFinset P b) :=
    { toFun := fun α ↦ ⟨α.val, (TauCeti.mem_posRootsFinset P b α.val).mpr α.property⟩
      invFun := fun α ↦ ⟨α.val, (TauCeti.mem_posRootsFinset P b α.val).mp α.property⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let eI_N : LieSubalgebra.borelPosIdeal H b ≃ₗ[K] N₀ :=
    { toFun := fun x ↦ ⟨(x.val : L), x.property⟩, map_add' := fun _ _ ↦ rfl, map_smul' :=
        fun _ _ ↦ rfl
      invFun := fun y ↦ ⟨⟨y.val, TauCeti.positiveNilradical_le_borelSubalgebra H b y.property⟩,
          y.property⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let bN : Module.Basis (TauCeti.posRootsFinset P b) K N₀ :=
    ((posRootBasis H b).reindex eN).map eI_N
  let fHN : (H × N₀) →ₗ[K] B₀ :=
    { toFun := fun p ↦ ⟨(p.1 : L) + (p.2 : L), by
        rw [← LieSubalgebra.mem_toSubmodule, TauCeti.borelSubalgebra_toSubmodule]
        exact Submodule.mem_sup.mpr ⟨p.1, p.1.property, p.2, p.2.property, rfl⟩⟩
      map_add' := fun p q ↦ Subtype.ext (by
        change ((p.1 : L) + (q.1 : L)) + ((p.2 : L) + (q.2 : L)) =
          ((p.1 : L) + (p.2 : L)) + ((q.1 : L) + (q.2 : L)); abel)
      map_smul' := fun c p ↦ Subtype.ext (smul_add c (p.1 : L) (p.2 : L)).symm }
  have hfHN_inj : Function.Injective fHN := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨h, n⟩ hker
    have hsum0 : (h : L) + (n : L) = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hker)
    have hh0 : (h : L) = 0 := Submodule.disjoint_def.mp
      (TauCeti.disjoint_cartan_positiveNilradical H b) _ h.property
      (eq_neg_of_add_eq_zero_left hsum0 ▸ neg_mem n.property)
    exact Prod.ext (Subtype.ext hh0) (Subtype.ext (by rw [hh0, zero_add] at hsum0; exact hsum0))
  have hfHN_surj : Function.Surjective fHN := fun x ↦ by
    have hxsup : (x : L) ∈ (H : Submodule K L) ⊔ (N₀ : Submodule K L) := by
      rw [← TauCeti.borelSubalgebra_toSubmodule]; exact x.property
    obtain ⟨h, hh, n, hn, hxn⟩ := Submodule.mem_sup.mp hxsup
    exact ⟨(⟨h, hh⟩, ⟨n, hn⟩), Subtype.ext hxn⟩
  have hfHN_bij : Function.Bijective fHN := ⟨hfHN_inj, hfHN_surj⟩
  let eHN : (H × N₀) ≃ₗ[K] B₀ := LinearEquiv.ofBijective fHN hfHN_bij
  let B_std := (bH.prod bN).map eHN
  have hB_inl : ∀ j, (B_std (.inl j) : L) = (bH j : L) := fun j ↦ by
    change (eHN ((bH.prod bN) (.inl j)) : L) = (bH j : L)
    dsimp only [eHN]
    rw [LinearEquiv.ofBijective_apply]
    simp [fHN]
  have hB_inr : ∀ α, (B_std (.inr α) : L) = (bN α : L) := fun α ↦ by
    change (eHN ((bH.prod bN) (.inr α)) : L) = (bN α : L)
    dsimp only [eHN]
    rw [LinearEquiv.ofBijective_apply]
    simp [fHN]
  let M_std : Matrix (Fin (Module.finrank K H) ⊕ TauCeti.posRootsFinset P b)
      (Fin (Module.finrank K H) ⊕ TauCeti.posRootsFinset P b) K :=
    Matrix.of fun r ↦ match r with
      | .inl _ => 0
      | .inr α => fun i ↦ TauCeti.borelCharacter H b (α.val : Module.Dual K H) (B_std i)
  have hM_std : IsSpectralMatrix B_std M_std := by
    rw [isSpectralMatrix_iff, charPoly_borelSubalgebra H b B_std, Fintype.prod_sum_type]
    congr 1
    · have hrow_inl : ∀ x, M_std (.inl x) = 0 := fun _ ↦ rfl
      simp [hrow_inl, MvPolynomial.monicLinearPoly_zero]
    · dsimp only [M_std]
      exact (Finset.prod_coe_sort (TauCeti.posRootsFinset P b) fun α ↦
        MvPolynomial.monicLinearPoly
          (fun i ↦ TauCeti.borelCharacter H b (α : Module.Dual K H) (B_std i))).symm
  let embedH : Module.Dual K H →ₗ[K]
      (Fin (Module.finrank K H) ⊕ TauCeti.posRootsFinset P b → K) :=
    { toFun := fun φ i ↦ match i with | .inl j => φ (bH j) | .inr _ => 0
      map_add' := fun _ _ ↦ by ext i; cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; cases i <;> simp }
  have hembed_inj : Function.Injective embedH := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro φ hφ
    exact bH.ext fun j ↦ by simpa [embedH] using congrFun (LinearMap.mem_ker.mp hφ) (.inl j)
  have hrow_inr : ∀ α : TauCeti.posRootsFinset P b,
      M_std (.inr α) = embedH (α.val : Module.Dual K H) := fun α ↦ funext fun i ↦ by
    cases i with
    | inl j =>
      dsimp only [M_std, Matrix.of_apply, embedH, LinearMap.coe_mk, AddHom.coe_mk]
      have hmem : (B_std (.inl j) : L) ∈ H := by rw [hB_inl]; exact (bH j).property
      rw [TauCeti.borelCharacter_apply_of_mem_cartan H b _ hmem]
      congr 1; exact Subtype.ext (hB_inl j)
    | inr β =>
      dsimp only [M_std, Matrix.of_apply, embedH, LinearMap.coe_mk, AddHom.coe_mk]
      have hmem : (B_std (.inr β) : L) ∈ N₀ := by rw [hB_inr]; exact (bN β).property
      exact TauCeti.borelCharacter_apply_of_mem_positiveNilradical H b _ hmem
  have hspan_eq : Submodule.span K (Set.range M_std.row) = LinearMap.range embedH := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨r, rfl⟩
      cases r with
      | inl _ => exact ⟨0, by ext i; cases i <;> rfl⟩
      | inr α => exact ⟨(α.val : Module.Dual K H), (hrow_inr α).symm⟩
    · rw [← Submodule.map_top, ← IsKilling.span_weight_isNonZero_eq_top K L H,
        Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨χ, hχ, rfl⟩, rfl⟩
      let γ : H.root := ⟨χ, by simpa [LieSubalgebra.root] using hχ⟩
      rcases TauCeti.mem_posRoots_or_mem_negRoots P b γ with hpos | hneg
      · let α : TauCeti.posRootsFinset P b := ⟨γ, (TauCeti.mem_posRootsFinset P b γ).mpr hpos⟩
        exact Submodule.subset_span ⟨.inr α, hrow_inr α⟩
      · have hneg_pos := TauCeti.neg_mem_posRoots_of_mem_negRoots b hneg
        let α : TauCeti.posRootsFinset P b :=
          ⟨-γ, (TauCeti.mem_posRootsFinset P b (-γ)).mpr hneg_pos⟩
        have hlin : (α.val : Module.Dual K H) = -Weight.toLinear K H L χ := by
          change Weight.toLinear K H L ((-γ : H.root) : Weight K H L) = _
          rw [IsKilling.val_neg_root, Weight.toLinear_neg]
        have heq : embedH (Weight.toLinear K H L χ) = -M_std (.inr α) := by
          rw [hrow_inr α, hlin, map_neg, neg_neg]
        rw [heq]; exact neg_mem (Submodule.subset_span ⟨.inr α, rfl⟩)
  rw [rank_eq_of_isSpectralMatrix hM hM_std, ← Matrix.finrank_span_range_row M_std, hspan_eq,
    LinearMap.finrank_range_of_inj hembed_inj, Subspace.dual_finrank_eq]

/-- Every spectral matrix of `TauCeti.borelSubalgebra H b` has rank equal to
`finrank (borelSubalgebra H b) - finrank (nilradical (borelSubalgebra H b))`. -/
theorem rank_of_isSpectralMatrix_borelSubalgebra_eq_sub {ι : Type*} [Fintype ι]
    {B : Module.Basis ι K (TauCeti.borelSubalgebra H b)} {M : Matrix ι ι K}
    (hM : IsSpectralMatrix B M) :
    M.rank = Module.finrank K (TauCeti.borelSubalgebra H b) -
      Module.finrank K (TauCeti.LieAlgebra.nilradical K (TauCeti.borelSubalgebra H b)) := by
  rw [rank_of_isSpectralMatrix_borelSubalgebra H b hM, LieSubalgebra.finrank_borelSubalgebra H b,
    LieSubalgebra.finrank_nilradical_borelSubalgebra H b, Nat.add_sub_cancel]

/-- The rank of `spectralMatrix B` for any basis `B` of `TauCeti.borelSubalgebra H b` equals both
`Module.finrank K H` and
`finrank (borelSubalgebra H b) - finrank (nilradical (borelSubalgebra H b))`. -/
theorem rank_spectralMatrix_borelSubalgebra {ι : Type*} [Fintype ι]
    (B : Module.Basis ι K (TauCeti.borelSubalgebra H b)) :
    (spectralMatrix B).rank = Module.finrank K H ∧
      (spectralMatrix B).rank = Module.finrank K (TauCeti.borelSubalgebra H b) -
        Module.finrank K (TauCeti.LieAlgebra.nilradical K (TauCeti.borelSubalgebra H b)) := by
  have hM := isSpectralMatrix_spectralMatrix (splitsLinear_charPoly_borelSubalgebra H b B)
  exact ⟨rank_of_isSpectralMatrix_borelSubalgebra H b hM,
    rank_of_isSpectralMatrix_borelSubalgebra_eq_sub H b hM⟩

end BorelCharPolyAndRank

section ParabolicSplitting

open scoped TensorProduct

private theorem isSolvable_of_splitsLinear_map_charPoly_dvd
    {K E L V ι : Type*} [Field K] [CharZero K] [Field E] [IsAlgClosed E] [Algebra K E]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V] [FiniteDimensional K V]
    [Fintype ι] (B : Module.Basis ι K L)
    (hdvd : charPoly K L L B ∣ charPoly K L V B)
    (hsplit : MvPolynomial.SplitsLinear (MvPolynomial.map (algebraMap K E) (charPoly K L V B))) :
    LieAlgebra.IsSolvable L := by
  classical
  have _ : CharZero E := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective K E)
  by_contra hnot_solv
  let q := E ⊗[K] L
  let W := E ⊗[K] V
  let Bq := B.baseChange E
  have _ : FiniteDimensional E q := Module.Finite.of_basis Bq
  have hnot_q : ¬ LieAlgebra.IsSolvable q := by rwa [LieAlgebra.isSolvable_tensorProduct_iff]
  have hsplit_W : MvPolynomial.SplitsLinear (charPoly E q W Bq) := by
    rwa [← map_charPoly_baseChange (R := K) (A := E) B]
  have hdvd_E : charPoly E q q Bq ∣ charPoly E q W Bq := by
    rw [← map_charPoly_baseChange (R := K) (A := E) B,
      ← map_charPoly_baseChange (R := K) (A := E) B]
    exact map_dvd (MvPolynomial.map (algebraMap K E)) hdvd
  let R : LieIdeal E q := LieAlgebra.radical E q
  let s := q ⧸ R
  have _ : LieAlgebra.HasTrivialRadical E s := LieAlgebra.hasTrivialRadical_quotient_radical E q
  have _ : LieAlgebra.IsKilling E s := inferInstance
  have hs_nontriv : Nontrivial s := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have hR_top : R = ⊤ := eq_top_iff.mpr fun x _ ↦
      (LieSubmodule.Quotient.mk_eq_zero R).mp (Subsingleton.elim (LieSubmodule.Quotient.mk' R x) 0)
    have _ : LieAlgebra.IsSolvable R := inferInstance
    exact hnot_q ((LieAlgebra.solvable_iff_equiv_solvable LieIdeal.topEquiv (R := E)).mp
      (hR_top ▸ inferInstance))
  obtain ⟨x₀, hx₀⟩ := LieAlgebra.exists_isCartanSubalgebra_engel E s
  let H : LieSubalgebra E s := LieSubalgebra.engel E x₀
  have _ : H.IsCartanSubalgebra := hx₀
  have _ : LieModule.IsTriangularizable E H s := inferInstance
  have hH_ne : H ≠ ⊥ := fun hH0 ↦ by
    have hnorm : H.normalizer = H := LieSubalgebra.IsCartanSubalgebra.self_normalizing
    rw [hH0] at hnorm
    have htop_le : (⊤ : LieSubalgebra E s) ≤ (⊥ : LieSubalgebra E s).normalizer := fun y _ ↦ by
      rw [LieSubalgebra.mem_normalizer_iff]
      intro z hz; rw [LieSubalgebra.mem_bot] at hz ⊢; rw [hz, lie_zero]
    obtain ⟨y, hy⟩ := exists_ne (0 : s)
    exact hy ((LieSubalgebra.mem_bot _).mp (by
      rw [← le_antisymm (htop_le.trans hnorm.le) bot_le]; trivial))
  have _ : Nontrivial ↥H := (Submodule.nontrivial_iff_ne_bot (p := H.toSubmodule)).mpr
    (fun h ↦ hH_ne (LieSubalgebra.toSubmodule_injective h))
  have hspan_top := LieAlgebra.IsKilling.span_weight_isNonZero_eq_top E s H
  have hnonempty : ({α : Weight E H s | α.IsNonZero}).Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Set.image_empty, Submodule.span_empty] at hspan_top
    obtain ⟨φ, hφ⟩ := exists_ne (0 : Module.Dual E ↥H)
    have hmem : φ ∈ (⊤ : Submodule E (Module.Dual E ↥H)) := trivial
    rw [← hspan_top, Submodule.mem_bot] at hmem; exact hφ hmem
  obtain ⟨α, hα⟩ := hnonempty
  obtain ⟨h, e, f, t, _, _⟩ := LieAlgebra.IsKilling.exists_isSl2Triple_of_weight_isNonZero hα
  obtain ⟨N, hN, hform⟩ := charPoly_compLieHom_isSl2Triple_eq (K := E) (L := s) (V := s) t
  have he_mem : e ∈ (toEnd E s s h).eigenspace (2 : E) := by
    rw [Module.End.mem_eigenspace_iff]; exact t.lie_h_e_smul (R := E)
  have hfin2 : 0 < Module.finrank E ((toEnd E s s h).eigenspace (2 : E)) :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr fun hb ↦
      t.e_ne_zero ((Submodule.mem_bot E).mp (hb ▸ he_mem)))
  have h2le : 2 ≤ N := by
    by_contra hgt
    have hb := hN 2 (by omega)
    rw [Nat.cast_ofNat] at hb
    rw [hb, finrank_bot] at hfin2
    omega
  let ψ := t.isSl2TripleOrZero.toLieHom E
  let sl2 := LieAlgebra.SpecialLinear.sl (Fin 2) E
  let bSl2 := LieAlgebra.SpecialLinear.sl2StandardBasis E
  have hdvd_sl2 : MvPolynomial.sl2QuadPoly ((2 : E) ^ 2) ∣
      (let _ := LieRingModule.compLieHom s ψ
       let _ := LieModule.compLieHom s ψ
       charPoly E sl2 s bSl2) := by
    rw [hform]
    refine dvd_mul_of_dvd_right (dvd_trans ?_
      (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨by omega, h2le⟩))) _
    rw [Nat.cast_ofNat]
    exact dvd_pow_self _ hfin2.ne'
  let u : Fin 3 → q := fun k ↦
    (Submodule.Quotient.mk_surjective R.toSubmodule (ψ (bSl2 k))).choose
  have hu : ∀ k, LieSubmodule.Quotient.mk' R (u k) = ψ (bSl2 k) := fun k ↦
    (Submodule.Quotient.mk_surjective R.toSubmodule (ψ (bSl2 k))).choose_spec
  let m : Matrix (Fin 3) ι E := Matrix.of fun k j ↦ Bq.repr (u k) j
  have hren_s : MvPolynomial.charPolyRename m (charPoly E q s Bq) =
      (let _ := LieRingModule.compLieHom s ψ
       let _ := LieModule.compLieHom s ψ
       charPoly E sl2 s bSl2) := by
    let c := Module.Free.chooseBasis E s
    let _ := LieRingModule.compLieHom s ψ
    let _ := LieModule.compLieHom s ψ
    rw [charPoly_eq_det_genericCharMatrix Bq c,
      charPoly_eq_det_genericCharMatrix bSl2 c, ← AlgHom.coe_toRingHom, RingHom.map_det]
    congr 1
    refine Matrix.ext fun a b ↦ ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, RingHom.coe_coe,
      genericCharMatrix_apply, map_add, map_sum, map_mul, MvPolynomial.charPolyRename_X_some]
    congr 1
    · split_ifs <;> simp
    · simp_rw [MvPolynomial.charPolyRename_def, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hu_sum : ∑ j : ι, m k j • Bq j = u k := Bq.sum_repr (u k)
      have hact_eq : toEnd E q s (u k) =
          (let _ := LieRingModule.compLieHom s ψ
           let _ := LieModule.compLieHom s ψ
           toEnd E sl2 s (bSl2 k)) := by
        ext v
        induction v using Submodule.Quotient.induction_on with | H y =>
        change LieSubmodule.Quotient.mk' R ⁅u k, y⁆ =
          ⁅ψ (bSl2 k), LieSubmodule.Quotient.mk' R y⁆
        rw [← hu k]
        rfl
      have hmat_sum : ∑ j : ι, m k j * LinearMap.toMatrix c c (toEnd E q s (Bq j)) a b =
          LinearMap.toMatrix c c (toEnd E q s (u k)) a b := by
        rw [← hu_sum, map_sum, map_sum, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [map_smul]
      calc
        ∑ j : ι, MvPolynomial.C (m k j) * MvPolynomial.X (some k) *
            MvPolynomial.C (LinearMap.toMatrix c c (toEnd E q s (Bq j)) a b)
          = ∑ j : ι, MvPolynomial.X (some k) *
              MvPolynomial.C (m k j * LinearMap.toMatrix c c (toEnd E q s (Bq j)) a b) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [map_mul]; ring
        _ = MvPolynomial.X (some k) * MvPolynomial.C
              (∑ j : ι, m k j * LinearMap.toMatrix c c (toEnd E q s (Bq j)) a b) := by
            rw [← Finset.mul_sum, map_sum]
        _ = MvPolynomial.X (some k) * MvPolynomial.C
              ((let _ := LieRingModule.compLieHom s ψ
                let _ := LieModule.compLieHom s ψ
                LinearMap.toMatrix c c (toEnd E sl2 s (bSl2 k))) a b) := by
            rw [hmat_sum, hact_eq]
  have hdvd_W : charPoly E q s Bq ∣ charPoly E q W Bq := by
    have hq_mul : charPoly E q s Bq ∣ charPoly E q q Bq := by
      rw [charPoly_eq_mul_of_exact Bq R]; exact dvd_mul_left _ _
    exact hq_mul.trans hdvd_E
  have hdvd_ren : MvPolynomial.sl2QuadPoly ((2 : E) ^ 2) ∣
      MvPolynomial.charPolyRename m (charPoly E q W Bq) :=
    hdvd_sl2.trans (hren_s ▸ map_dvd (MvPolynomial.charPolyRename m) hdvd_W)
  let g : Option ι → MvPolynomial (Option (Fin 3)) E := fun x ↦
    Option.elim x (MvPolynomial.X none)
      fun j ↦ ∑ k : Fin 3, MvPolynomial.C (m k j) * MvPolynomial.X (some k)
  have hren_eq : MvPolynomial.charPolyRename m (charPoly E q W Bq) =
      MvPolynomial.aeval g (charPoly E q W Bq) := by
    have hcomp : MvPolynomial.charPolyRename m = MvPolynomial.aeval g :=
      MvPolynomial.algHom_ext fun x ↦ by cases x <;> simp [g]
    exact AlgHom.congr_fun hcomp _
  rw [hren_eq] at hdvd_ren
  have hg_deg : ∀ x, (g x).totalDegree ≤ 1 := fun x ↦ by
    cases x with
    | none => simp [g]
    | some j =>
      dsimp only [g]
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ ↦ ?_)
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have hne : MvPolynomial.aeval g (charPoly E q W Bq) ≠ 0 := by
    intro h0
    have hev0 : MvPolynomial.eval (fun x : Option (Fin 3) ↦ Option.elim x (1 : E) 0)
        (MvPolynomial.aeval g (charPoly E q W Bq)) = 0 := by rw [h0, map_zero]
    have hcomp_ev :
        (MvPolynomial.aeval (fun x : Option (Fin 3) ↦ Option.elim x (1 : E) 0)).comp
          (MvPolynomial.aeval g) =
          MvPolynomial.aeval (fun x : Option ι ↦ Option.elim x (1 : E) 0) :=
      MvPolynomial.algHom_ext fun x ↦ by cases x <;> simp [g]
    have hev1 : MvPolynomial.eval (fun x : Option (Fin 3) ↦ Option.elim x (1 : E) 0)
        (MvPolynomial.aeval g (charPoly E q W Bq)) = 1 := by
      have h1 := AlgHom.congr_fun hcomp_ev (charPoly E q W Bq)
      simpa [MvPolynomial.aeval_eq_eval] using h1.trans (eval_charPoly_optionElim_one (V := W) Bq)
    exact zero_ne_one (hev0.symm.trans hev1)
  exact MvPolynomial.not_sl2QuadPoly_dvd_aeval_of_splitsLinear (by norm_num) hsplit_W g hg_deg
    hne hdvd_ren

/-- **Adjoint splitting criterion for Borel subalgebras among parabolic subalgebras**: over a field
`K` of characteristic zero and an algebraically closed extension `E / K`, a parabolic subalgebra
`P : LieSubalgebra K L` of a finite-dimensional Lie algebra `L` with basis `BP` is a Borel
subalgebra if and only if its adjoint characteristic polynomial splits into linear factors over
`E`. -/
theorem isBorelSubalgebra_iff_splitsLinear_map_charPoly_of_isParabolicSubalgebra
    {K E L ι : Type*} [Field K] [CharZero K] [Field E] [IsAlgClosed E] [Algebra K E]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] {P : LieSubalgebra K L}
    (hP : P.IsParabolicSubalgebra K) [Fintype ι] (BP : Module.Basis ι K P) :
    P.IsBorelSubalgebra K ↔
      MvPolynomial.SplitsLinear (MvPolynomial.map (algebraMap K E) (charPoly K P P BP)) := by
  rw [LieSubalgebra.isBorelSubalgebra_iff_isSolvable_of_isParabolicSubalgebra hP]
  exact ⟨fun _ ↦ splitsLinear_map_charPoly_of_isSolvable BP,
    isSolvable_of_splitsLinear_map_charPoly_dvd BP dvd_rfl⟩

/-- **Representation-family splitting criterion for Borel subalgebras**: over a field `K` of
characteristic zero and an algebraically closed extension `E / K`, a parabolic subalgebra
`P : LieSubalgebra K L` (with `L : Type u`) of a finite-dimensional Lie algebra `L` with basis `BP`
is a Borel subalgebra if and only if the characteristic polynomial of every finite-dimensional
`P`-representation in `Type u` splits into linear factors over `E`. -/
theorem isBorelSubalgebra_iff_forall_splitsLinear_of_isParabolicSubalgebra.{u}
    {K E ι : Type*} {L : Type u} [Field K] [CharZero K] [Field E] [IsAlgClosed E] [Algebra K E]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] {P : LieSubalgebra K L}
    (hP : P.IsParabolicSubalgebra K) [Fintype ι] (BP : Module.Basis ι K P) :
    P.IsBorelSubalgebra K ↔
      ∀ (V : Type u) [AddCommGroup V] [Module K V] [LieRingModule P V] [LieModule K P V]
        [FiniteDimensional K V],
        MvPolynomial.SplitsLinear (MvPolynomial.map (algebraMap K E) (charPoly K P V BP)) := by
  refine ⟨fun hB V _ _ _ _ _ ↦ ?_, fun h ↦ ?_⟩
  · have _ : LieAlgebra.IsSolvable P := hB.isSolvable
    exact splitsLinear_map_charPoly_of_isSolvable BP
  · exact (isBorelSubalgebra_iff_splitsLinear_map_charPoly_of_isParabolicSubalgebra hP BP).mpr
      (h P)

/-- **Ambient-representation splitting criterion for Borel subalgebras**: over a field `K` of
characteristic zero and an algebraically closed extension `E / K`, for any finite-dimensional Lie
algebra `L` (in particular any finite-dimensional Killing Lie algebra `L`), a parabolic subalgebra
`P : LieSubalgebra K L` with basis `BP` is a Borel subalgebra if and only if `charPoly K P L BP`
splits into linear factors over `E`. -/
theorem isBorelSubalgebra_iff_splitsLinear_ambient_of_isParabolicSubalgebra
    {K E L ι : Type*} [Field K] [CharZero K] [Field E] [IsAlgClosed E] [Algebra K E]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] {P : LieSubalgebra K L}
    (hP : P.IsParabolicSubalgebra K) [Fintype ι] (BP : Module.Basis ι K P) :
    P.IsBorelSubalgebra K ↔
      MvPolynomial.SplitsLinear (MvPolynomial.map (algebraMap K E) (charPoly K P L BP)) := by
  rw [LieSubalgebra.isBorelSubalgebra_iff_isSolvable_of_isParabolicSubalgebra hP]
  refine ⟨fun _ ↦ splitsLinear_map_charPoly_of_isSolvable BP, fun hsplit ↦ ?_⟩
  let P_mod : LieSubmodule K P L :=
    { P.toSubmodule with lie_mem := fun {x _} hy ↦ P.lie_mem x.property hy }
  let e : ↥P_mod ≃ₗ⁅K,P⁆ ↥P :=
    { toFun := fun x ↦ ⟨x.val, x.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := fun {_ _} ↦ rfl
      invFun := fun x ↦ ⟨x.val, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hdvd : charPoly K P P BP ∣ charPoly K P L BP := by
    rw [charPoly_eq_mul_of_exact BP P_mod, charPoly_congr BP e]
    exact dvd_mul_right _ _
  exact isSolvable_of_splitsLinear_map_charPoly_dvd BP hdvd hsplit

end ParabolicSplitting

end LieModule

namespace RootPairing

/-- In any finite reduced crystallographic root pairing over a characteristic-zero domain (in
particular `LieAlgebra.IsKilling.rootSystem H` over any characteristic-zero field), every Cartan
integer satisfies `|P.pairingIn ℤ i j| ≤ 3`. -/
theorem abs_pairingIn_le_three {ι R M N : Type*} [CommRing R] [IsDomain R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)
    [Finite ι] [P.IsCrystallographic] [P.IsReduced] (i j : ι) :
    |P.pairingIn ℤ i j| ≤ 3 := by
  have hmem := P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed i j
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
  rcases hmem with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
      ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
    · rw [h]; decide

end RootPairing
