module

public import PaperLib.RepresentationTheory.AlgebraRepresentation.RepresentationTrace
public import PaperLib.RepresentationTheory.AlgebraRepresentation.SimultaneousDensity
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.RepresentationTheory.GrothendieckGroup.CompositionFactors

import TauCeti.RingTheory.Semisimple.Trace.Basic

/-!
# Frobenius–Schur Trace Linear Independence and the Brauer–Nesbitt Theorem

Let $k$ be a field and let $A$ be an associative unital $k$-algebra (not necessarily
finite-dimensional or Artinian). Building on `SimultaneousDensity` and `RepresentationTrace`, this
module establishes Frobenius–Schur linear independence and characteristic-free simple trace rigidity
over arbitrary fields, followed by the modular and characteristic-zero Brauer–Nesbitt theorems and
their sharp modular and non-semisimple obstructions:

1. **Frobenius–Schur linear independence and characteristic-free simple trace rigidity**:
   over any field $k$ and arbitrary (not necessarily finite) index set $\iota$, proves that the
   representation traces $\{\tau_{S_i}\}_{i \in \iota}$ and cyclic representation traces
   $\{\overline{\tau}_{S_i}\}_{i \in \iota}$ of pairwise non-isomorphic finite-dimensional
   Schur-split left $A$-modules are linearly independent over $k$
   (`Module.IsSchurSplit.linearIndependent_repTrace`,
   `Module.IsSchurSplit.linearIndependent_cyclicRepTrace`), specializes to simple modules over
   algebraically closed fields (`IsSimpleModule.linearIndependent_repTrace_of_isAlgClosed`,
   `IsSimpleModule.linearIndependent_cyclicRepTrace_of_isAlgClosed`), and deduces that two
   finite-dimensional Schur-split modules $V, W$ (even in distinct universes and even when
   $\mathrm{char}(k) \mid \dim_k V$) satisfy $\tau_V = \tau_W$ if and only if $V \simeq_A W$
   (`Module.IsSchurSplit.repTrace_eq_iff_nonempty_linearEquiv`,
   `Module.IsSchurSplit.cyclicRepTrace_eq_iff_nonempty_linearEquiv`,
   `IsSimpleModule.repTrace_eq_iff_nonempty_linearEquiv_of_isAlgClosed`).
2. **The Brauer–Nesbitt theorem for associative algebras**:
   over an algebraically closed field $k$ and an arbitrary $k$-algebra $A$ (with no Artinian or
   finiteness assumption on $A$), proves for finite-dimensional left $A$-modules $M$ and $N$ the
   characteristic-free scalar multiplicity criterion
   (`Algebra.repTrace_eq_iff_natCast_jordanHolderMultiplicity_eq`), the prime-characteristic
   modular congruence $\tau_M = \tau_N \iff \forall S,\, [M : S] \equiv [N : S] \pmod p$
   (`Algebra.repTrace_eq_iff_jordanHolderMultiplicity_modEq`), the characteristic-zero equivalence
   with exact Jordan–Hölder multiplicity equality
   (`Algebra.repTrace_eq_iff_jordanHolderMultiplicity_eq`,
   `Algebra.brauerNesbitt_charZero_tfae`), the bridge to equality in `TauCeti.ExactK0` when $A$ is
   left Artinian (`Algebra.repTrace_eq_iff_exactK0_of_eq`,
   `Algebra.brauerNesbitt_charZero_isArtinianRing_tfae`), and the characteristic-zero semisimple
   isomorphism equivalence both over arbitrary fields
   (`IsSemisimpleModule.repTrace_eq_iff_nonempty_linearEquiv`) and in the four-way `List.TFAE` over
   algebraically closed fields (`IsSemisimpleModule.brauerNesbitt_charZero_tfae`).
3. **Sharp modular and non-semisimple obstructions**:
   proves on $T_2(k)$ over any field $k$ (and concretely over $\mathbb{Q}$ and
   $\overline{\mathbb{Q}}$) that $k^2$ and its semisimple direct sum $L \times (k^2 / L)$ have
   equal representation traces, equal cyclic representation traces, and equal Jordan–Hölder
   multiplicities yet are not $T_2(k)$-isomorphic
   (`Submodule.repTrace_upperTriangular_eq_semisimplification`,
   `Submodule.upperTriangular_brauerNesbitt_nonsplit_witness`,
   `Submodule.upperTriangular_brauerNesbitt_nonsplit_witness_rat`,
   `Submodule.upperTriangular_brauerNesbitt_nonsplit_witness_algClosure_rat`); and proves in
   characteristic $p > 0$ (and concretely at $p = 2$ over $\overline{\mathbb{F}_2}$) that
   $k^{\oplus p}$ and `PUnit` both have vanishing representation trace on $k$, whereas
   $[k^{\oplus p} : k] = p \ne 0 = [\{0\} : k]$
   (`Algebra.repTrace_fin_fun_charP_eq_zero`,
   `Algebra.charP_brauerNesbitt_multiplicity_obstruction`,
   `Algebra.charTwo_brauerNesbitt_multiplicity_obstruction_algClosure`).

## Main declarations

* `Module.IsSchurSplit.linearIndependent_repTrace`,
  `Module.IsSchurSplit.linearIndependent_cyclicRepTrace`,
  `IsSimpleModule.linearIndependent_repTrace_of_isAlgClosed`,
  `IsSimpleModule.linearIndependent_cyclicRepTrace_of_isAlgClosed`: Frobenius–Schur linear
  independence of simple representation traces and cyclic representation traces.
* `Module.IsSchurSplit.repTrace_eq_iff_nonempty_linearEquiv`,
  `Module.IsSchurSplit.cyclicRepTrace_eq_iff_nonempty_linearEquiv`,
  `IsSimpleModule.repTrace_eq_iff_nonempty_linearEquiv_of_isAlgClosed`: characteristic-free trace
  determination of finite-dimensional Schur-split simple modules.
* `Algebra.repTrace_eq_iff_natCast_jordanHolderMultiplicity_eq`,
  `Algebra.repTrace_eq_iff_jordanHolderMultiplicity_modEq`,
  `Algebra.repTrace_eq_iff_jordanHolderMultiplicity_eq`,
  `Algebra.brauerNesbitt_charZero_tfae`,
  `Algebra.repTrace_eq_iff_exactK0_of_eq`,
  `Algebra.brauerNesbitt_charZero_isArtinianRing_tfae`,
  `IsSemisimpleModule.repTrace_eq_iff_nonempty_linearEquiv`,
  `IsSemisimpleModule.brauerNesbitt_charZero_tfae`: modular and characteristic-zero Brauer–Nesbitt
  theorems, Grothendieck-group class characterization, and semisimple trace rigidity.
* `Submodule.repTrace_upperTriangular_eq_semisimplification`,
  `Submodule.upperTriangular_brauerNesbitt_nonsplit_witness`,
  `Submodule.upperTriangular_brauerNesbitt_nonsplit_witness_rat`,
  `Submodule.upperTriangular_brauerNesbitt_nonsplit_witness_algClosure_rat`,
  `Algebra.repTrace_fin_fun_charP_eq_zero`,
  `Algebra.charP_brauerNesbitt_multiplicity_obstruction`,
  `Algebra.charTwo_brauerNesbitt_multiplicity_obstruction_algClosure`: sharp non-semisimple and
  positive-characteristic Brauer–Nesbitt counterexamples.

## References

* Shubhanshi Gupta, *On the restriction of some irreducible mod $p$ representations*,
  arXiv:2405.20007 (2025) (source licensed under CC BY 4.0).
-/

public section

universe u v w w₁ w₂ z

/-! ### 1. Frobenius–Schur linear independence and characteristic-free simple trace rigidity -/

namespace Module

section FrobeniusSchurLinearIndependence

variable {k : Type u} {A : Type v} {ι : Type z} {S : ι → Type w}
  [Field k] [Ring A] [Algebra k A]
  [∀ i, AddCommGroup (S i)] [∀ i, Module k (S i)] [∀ i, Module A (S i)]
  [∀ i, IsScalarTower k A (S i)] [∀ i, FiniteDimensional k (S i)]

/-- **Frobenius–Schur linear independence of representation traces.** Over an arbitrary field $k$
(of arbitrary characteristic, not necessarily algebraically closed) and for an arbitrary (not
necessarily finite) index set $\iota$, the representation traces $\{\tau_{S_i}\}_{i \in \iota}$ of
pairwise non-isomorphic finite-dimensional Schur-split left $A$-modules are linearly independent
over $k$. -/
theorem IsSchurSplit.linearIndependent_repTrace
    (hsplit : ∀ i : ι, IsSchurSplit k A (S i))
    (hnoniso : Pairwise fun i j ↦ IsEmpty (S i ≃ₗ[A] S j)) :
    LinearIndependent k (fun i : ι ↦ Algebra.repTrace k A (S i)) := by
  classical
  rw [linearIndependent_iff_linearIndepOn_finset]
  intro s
  rw [LinearIndepOn, Fintype.linearIndependent_iff]
  intro c hc i₀
  have : Nontrivial (S i₀.val) := (hsplit i₀.val).nontrivial
  obtain ⟨P, -, hP⟩ := exists_isIdempotentElem_end_trace_eq_one (k := k) (V := S i₀.val)
  have hsplit_s : ∀ j : ↥s, IsSchurSplit k A (S j.val) := fun j ↦ hsplit j.val
  have hnoniso_s : Pairwise fun x y : ↥s ↦ IsEmpty (S x.val ≃ₗ[A] S y.val) :=
    fun x y hxy ↦ hnoniso (Subtype.coe_ne_coe.mpr hxy)
  obtain ⟨a, ha₀, ha_ne⟩ :=
    IsSchurSplit.exists_lsmul_eq_and_eq_zero_of_ne hsplit_s hnoniso_s i₀ P
  have heval := LinearMap.congr_fun hc a
  rw [LinearMap.sum_apply, LinearMap.zero_apply, Finset.sum_eq_single i₀] at heval
  · rw [LinearMap.smul_apply, Algebra.repTrace_apply, ha₀, hP, smul_eq_mul, mul_one] at heval
    exact heval
  · intro j _ hji
    rw [LinearMap.smul_apply, Algebra.repTrace_apply, ha_ne j hji, map_zero, smul_zero]
  · intro hi₀
    exact (hi₀ (Finset.mem_univ i₀)).elim

/-- **Frobenius–Schur linear independence of cyclic representation traces.** Over an arbitrary
field $k$ and for any index type $\iota$, the descended cyclic representation traces
$\{\overline{\tau}_{S_i}\}_{i \in \iota} \subseteq \mathrm{Hom}_k(A / [A, A]_k, k)$ of pairwise
non-isomorphic finite-dimensional Schur-split left $A$-modules are linearly independent over $k$. -/
theorem IsSchurSplit.linearIndependent_cyclicRepTrace
    (hsplit : ∀ i : ι, IsSchurSplit k A (S i))
    (hnoniso : Pairwise fun i j ↦ IsEmpty (S i ≃ₗ[A] S j)) :
    LinearIndependent k (fun i : ι ↦ Algebra.cyclicRepTrace k A (S i)) := by
  let pre : (TauCeti.cyclicQuotient k A →ₗ[k] k) →ₗ[k] (A →ₗ[k] k) :=
    { toFun := fun g ↦ g.comp (TauCeti.cyclicQuotientMk k A)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcomp : pre ∘ (fun i : ι ↦ Algebra.cyclicRepTrace k A (S i)) =
      fun i : ι ↦ Algebra.repTrace k A (S i) := by
    ext i a
    exact Algebra.cyclicRepTrace_mk k A (S i) a
  exact LinearIndependent.of_comp pre
    (hcomp.symm ▸ IsSchurSplit.linearIndependent_repTrace hsplit hnoniso)

end FrobeniusSchurLinearIndependence

section CharacteristicFreeSimpleRigidity

private abbrev twoModFam (V : Type w) (W : Type w) : Bool → Type w
  | false => V
  | true => W

private instance instAddCommGroupTwoModFam {V W : Type w} [AddCommGroup V] [AddCommGroup W] :
    ∀ b : Bool, AddCommGroup (twoModFam V W b)
  | false => inferInstanceAs (AddCommGroup V)
  | true => inferInstanceAs (AddCommGroup W)

private instance instModuleTwoModFam {R : Type*} {V W : Type w} [Semiring R]
    [AddCommGroup V] [AddCommGroup W] [Module R V] [Module R W] :
    ∀ b : Bool, Module R (twoModFam V W b)
  | false => inferInstanceAs (Module R V)
  | true => inferInstanceAs (Module R W)

private instance instIsScalarTowerTwoModFam {k : Type u} {A : Type v} {V W : Type w}
    [CommSemiring k] [Ring A] [Algebra k A]
    [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
    [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W] :
    ∀ b : Bool, IsScalarTower k A (twoModFam V W b)
  | false => inferInstanceAs (IsScalarTower k A V)
  | true => inferInstanceAs (IsScalarTower k A W)

private instance instFiniteDimensionalTwoModFam {k : Type u} {V W : Type w} [Field k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] :
    ∀ b : Bool, FiniteDimensional k (twoModFam V W b)
  | false => inferInstanceAs (FiniteDimensional k V)
  | true => inferInstanceAs (FiniteDimensional k W)

private def twoSign (k : Type u) [Ring k] : Bool → k
  | false => 1
  | true => -1

variable {k : Type u} {A : Type v} {V : Type w₁} {W : Type w₂}
  [Field k] [Ring A] [Algebra k A]
  [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W] [FiniteDimensional k W]

/-- **Characteristic-free trace determination of Schur-split simple modules.** Over an arbitrary
field $k$ (even when $\mathrm{char}(k) \mid \dim_k V$), two finite-dimensional Schur-split left
$A$-modules $V$ and $W$ have equal representation traces $\tau_V = \tau_W$ if and only if
$V \simeq_A W$. -/
theorem IsSchurSplit.repTrace_eq_iff_nonempty_linearEquiv
    (hV : IsSchurSplit k A V) (hW : IsSchurSplit k A W) :
    Algebra.repTrace k A V = Algebra.repTrace k A W ↔ Nonempty (V ≃ₗ[A] W) := by
  refine ⟨fun htr ↦ ?_, fun ⟨e⟩ ↦ Algebra.repTrace_congr e⟩
  by_contra hno
  rw [not_nonempty_iff] at hno
  let eV : ULift.{w₂} V ≃ₗ[A] V := ULift.moduleEquiv
  let eW : ULift.{w₁} W ≃ₗ[A] W := ULift.moduleEquiv
  have : FiniteDimensional k (ULift.{w₂} V) :=
    Module.Finite.equiv (ULift.moduleEquiv (R := k) (M := V)).symm
  have : FiniteDimensional k (ULift.{w₁} W) :=
    Module.Finite.equiv (ULift.moduleEquiv (R := k) (M := W)).symm
  have hsplit : ∀ b : Bool, IsSchurSplit k A (twoModFam (ULift.{w₂} V) (ULift.{w₁} W) b)
    | false => hV.congr eV.symm
    | true => hW.congr eW.symm
  have hnoniso : Pairwise fun i j : Bool ↦
      IsEmpty (twoModFam (ULift.{w₂} V) (ULift.{w₁} W) i ≃ₗ[A]
        twoModFam (ULift.{w₂} V) (ULift.{w₁} W) j) := by
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact ⟨fun e ↦ hno.false (eV.symm.trans (e.trans eW))⟩
    · exact ⟨fun e ↦ hno.false (eV.symm.trans (e.symm.trans eW))⟩
    · exact (hij rfl).elim
  have hli := IsSchurSplit.linearIndependent_repTrace
    (S := twoModFam (ULift.{w₂} V) (ULift.{w₁} W)) hsplit hnoniso
  rw [Fintype.linearIndependent_iff] at hli
  have htrV : Algebra.repTrace k A (twoModFam (ULift.{w₂} V) (ULift.{w₁} W) false) =
      Algebra.repTrace k A V := Algebra.repTrace_congr eV
  have htrW : Algebra.repTrace k A (twoModFam (ULift.{w₂} V) (ULift.{w₁} W) true) =
      Algebra.repTrace k A W := Algebra.repTrace_congr eW
  have hrel : ∑ b : Bool, twoSign k b •
      Algebra.repTrace k A (twoModFam (ULift.{w₂} V) (ULift.{w₁} W) b) = 0 := by
    ext a
    rw [LinearMap.sum_apply, LinearMap.zero_apply, Fintype.sum_bool,
      LinearMap.smul_apply, LinearMap.smul_apply, htrW, htrV, htr]
    change (-1 : k) * Algebra.repTrace k A W a + (1 : k) * Algebra.repTrace k A W a = 0
    ring
  exact one_ne_zero (hli (twoSign k) hrel false)

/-- **Characteristic-free cyclic trace determination of Schur-split simple modules.** Two
finite-dimensional Schur-split left $A$-modules $V$ and $W$ over any field $k$ satisfy
$\overline{\tau}_V = \overline{\tau}_W$ if and only if $V \simeq_A W$. -/
theorem IsSchurSplit.cyclicRepTrace_eq_iff_nonempty_linearEquiv
    (hV : IsSchurSplit k A V) (hW : IsSchurSplit k A W) :
    Algebra.cyclicRepTrace k A V = Algebra.cyclicRepTrace k A W ↔ Nonempty (V ≃ₗ[A] W) := by
  rw [Algebra.cyclicRepTrace_eq_iff, hV.repTrace_eq_iff_nonempty_linearEquiv hW]

end CharacteristicFreeSimpleRigidity

end Module

namespace IsSimpleModule

section AlgClosedFrobeniusSchur

variable {k : Type u} {A : Type v} {ι : Type z} {S : ι → Type w}
  [Field k] [IsAlgClosed k] [Ring A] [Algebra k A]
  [∀ i, AddCommGroup (S i)] [∀ i, Module k (S i)] [∀ i, Module A (S i)]
  [∀ i, IsScalarTower k A (S i)] [∀ i, FiniteDimensional k (S i)] [∀ i, IsSimpleModule A (S i)]

/-- Over an algebraically closed field $k$, the representation traces $\{\tau_{S_i}\}_{i \in \iota}$
of any pairwise non-isomorphic family of finite-dimensional simple left $A$-modules are linearly
independent over $k$. -/
theorem linearIndependent_repTrace_of_isAlgClosed
    (hnoniso : Pairwise fun i j ↦ IsEmpty (S i ≃ₗ[A] S j)) :
    LinearIndependent k (fun i : ι ↦ Algebra.repTrace k A (S i)) :=
  Module.IsSchurSplit.linearIndependent_repTrace (fun _ ↦ Module.IsSchurSplit.of_isAlgClosed)
    hnoniso

/-- Over an algebraically closed field $k$, the cyclic representation traces
$\{\overline{\tau}_{S_i}\}_{i \in \iota}$ of any pairwise non-isomorphic family of
finite-dimensional simple left $A$-modules are linearly independent over $k$. -/
theorem linearIndependent_cyclicRepTrace_of_isAlgClosed
    (hnoniso : Pairwise fun i j ↦ IsEmpty (S i ≃ₗ[A] S j)) :
    LinearIndependent k (fun i : ι ↦ Algebra.cyclicRepTrace k A (S i)) :=
  Module.IsSchurSplit.linearIndependent_cyclicRepTrace (fun _ ↦ Module.IsSchurSplit.of_isAlgClosed)
    hnoniso

end AlgClosedFrobeniusSchur

section AlgClosedSimpleRigidity

variable {k : Type u} {A : Type v} {V : Type w₁} {W : Type w₂}
  [Field k] [IsAlgClosed k] [Ring A] [Algebra k A]
  [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
  [FiniteDimensional k V] [IsSimpleModule A V]
  [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
  [FiniteDimensional k W] [IsSimpleModule A W]

/-- Over an algebraically closed field $k$ of arbitrary characteristic (even when
$\mathrm{char}(k) \mid \dim_k V$), two finite-dimensional simple left $A$-modules $V$ and $W$
satisfy $\tau_V = \tau_W$ if and only if $V \simeq_A W$. -/
theorem repTrace_eq_iff_nonempty_linearEquiv_of_isAlgClosed :
    Algebra.repTrace k A V = Algebra.repTrace k A W ↔ Nonempty (V ≃ₗ[A] W) :=
  Module.IsSchurSplit.of_isAlgClosed.repTrace_eq_iff_nonempty_linearEquiv
    Module.IsSchurSplit.of_isAlgClosed

end AlgClosedSimpleRigidity

end IsSimpleModule

/-! ### 2. The Brauer–Nesbitt theorem for associative algebras -/

namespace Algebra

section MasterMultiplicityCriterion

variable {k : Type u} {A : Type v} {M N : Type w}
  [Field k] [IsAlgClosed k] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] [FiniteDimensional k M]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N] [FiniteDimensional k N]

private theorem repTrace_eq_iff_natCast_jordanHolderMultiplicity_eq_core
    [IsNoetherian A M] [IsArtinian A M] [IsNoetherian A N] [IsArtinian A N] :
    repTrace k A M = repTrace k A N ↔
      ∀ (S : Type (max v z)) [AddCommGroup S] [Module A S] [IsSimpleModule A S],
        (TauCeti.jordanHolderMultiplicity A M S : k) =
          (TauCeti.jordanHolderMultiplicity A N S : k) := by
  have : IsNoetherian A (M × N) := isNoetherian_of_tower k inferInstance
  have : IsArtinian A (M × N) := isArtinian_of_tower k inferInstance
  obtain ⟨s, hs_bot, hs_top⟩ := exists_compositionSeries_of_isNoetherian_isArtinian A (M × N)
  obtain ⟨I, hpair, hrep⟩ := CompositionSeries.exists_pairwise_noniso_finset s
  let Q : ↥I → Type w := fun i ↦
    ↥(s i.val.succ) ⧸ Submodule.comap (s i.val.succ).subtype (s i.val.castSucc)
  have hQ_simple : ∀ i : ↥I, IsSimpleModule A (Q i) :=
    fun i ↦ TauCeti.isSimpleModule_subquotient s i.val
  have hQ_fd : ∀ i : ↥I, FiniteDimensional k (Q i) :=
    fun i ↦ CompositionSeries.finiteDimensional_subquotient k s i.val
  have hQ_noniso : Pairwise fun i j : ↥I ↦ IsEmpty (Q i ≃ₗ[A] Q j) :=
    fun i j hij ↦ hpair i.property j.property (Subtype.coe_ne_coe.mpr hij)
  have hcovM : ∀ (T : Type w) [AddCommGroup T] [Module A T] [IsSimpleModule A T],
      TauCeti.jordanHolderMultiplicity A M T ≠ 0 → ∃ i : ↥I, Nonempty (T ≃ₗ[A] Q i) := by
    intro T _ _ _ hT
    have hMN : TauCeti.jordanHolderMultiplicity A (M × N) T ≠ 0 := by
      rw [TauCeti.jordanHolderMultiplicity_prod]; omega
    obtain ⟨i, hi, ⟨e⟩⟩ :=
      (CompositionSeries.jordanHolderMultiplicity_ne_zero_iff_exists_mem
        hs_bot hs_top hrep T).mp hMN
    exact ⟨⟨i, hi⟩, ⟨e.symm⟩⟩
  have hcovN : ∀ (T : Type w) [AddCommGroup T] [Module A T] [IsSimpleModule A T],
      TauCeti.jordanHolderMultiplicity A N T ≠ 0 → ∃ i : ↥I, Nonempty (T ≃ₗ[A] Q i) := by
    intro T _ _ _ hT
    have hMN : TauCeti.jordanHolderMultiplicity A (M × N) T ≠ 0 := by
      rw [TauCeti.jordanHolderMultiplicity_prod]; omega
    obtain ⟨i, hi, ⟨e⟩⟩ :=
      (CompositionSeries.jordanHolderMultiplicity_ne_zero_iff_exists_mem
        hs_bot hs_top hrep T).mp hMN
    exact ⟨⟨i, hi⟩, ⟨e.symm⟩⟩
  have htrM : repTrace k A M =
      ∑ j : ↥I, (TauCeti.jordanHolderMultiplicity A M (Q j) : k) • repTrace k A (Q j) :=
    repTrace_eq_sum_jordanHolderMultiplicity (k := k) (A := A) (M := M) Q hQ_noniso hcovM
  have htrN : repTrace k A N =
      ∑ j : ↥I, (TauCeti.jordanHolderMultiplicity A N (Q j) : k) • repTrace k A (Q j) :=
    repTrace_eq_sum_jordanHolderMultiplicity (k := k) (A := A) (M := N) Q hQ_noniso hcovN
  have hli := IsSimpleModule.linearIndependent_repTrace_of_isAlgClosed (k := k) (S := Q) hQ_noniso
  rw [Fintype.linearIndependent_iff] at hli
  refine ⟨fun htr S _ _ _ ↦ ?_, fun hall ↦ ?_⟩
  · have hdiff : ∑ i : ↥I,
        ((TauCeti.jordanHolderMultiplicity A M (Q i) : k) -
          (TauCeti.jordanHolderMultiplicity A N (Q i) : k)) • repTrace k A (Q i) = 0 := by
      ext a
      rw [LinearMap.sum_apply, LinearMap.zero_apply]
      simp_rw [LinearMap.smul_apply, smul_eq_mul, sub_mul]
      rw [Finset.sum_sub_distrib]
      have hMa := LinearMap.congr_fun htrM a
      have hNa := LinearMap.congr_fun htrN a
      rw [LinearMap.sum_apply] at hMa hNa
      simp_rw [LinearMap.smul_apply, smul_eq_mul] at hMa hNa
      rw [← hMa, ← hNa, htr, sub_self]
    have hQi : ∀ i : ↥I, (TauCeti.jordanHolderMultiplicity A M (Q i) : k) =
        (TauCeti.jordanHolderMultiplicity A N (Q i) : k) :=
      fun i ↦ sub_eq_zero.mp (hli _ hdiff i)
    by_cases hMN : TauCeti.jordanHolderMultiplicity A (M × N) S = 0
    · rw [TauCeti.jordanHolderMultiplicity_prod, Nat.add_eq_zero_iff] at hMN
      rw [hMN.1, hMN.2]
    · obtain ⟨i, hi, ⟨e⟩⟩ :=
        (CompositionSeries.jordanHolderMultiplicity_ne_zero_iff_exists_mem
          hs_bot hs_top hrep S).mp hMN
      rw [← TauCeti.jordanHolderMultiplicity_congr (M := M) e,
        ← TauCeti.jordanHolderMultiplicity_congr (M := N) e]
      exact hQi ⟨i, hi⟩
  · rw [htrM, htrN]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨J, hJ, ⟨eJ⟩⟩ := isSimpleModule_iff_quot_maximal.mp (hQ_simple i)
    have : IsSimpleModule A (A ⧸ J) := isSimpleModule_iff_isCoatom.mpr hJ.out
    let eLift : ULift.{z} (A ⧸ J) ≃ₗ[A] A ⧸ J := ULift.moduleEquiv
    have : IsSimpleModule A (ULift.{z} (A ⧸ J)) := IsSimpleModule.congr eLift
    have hi_eq := hall (ULift.{z} (A ⧸ J))
    rw [TauCeti.jordanHolderMultiplicity_congr (M := M) (eLift.trans eJ.symm),
      TauCeti.jordanHolderMultiplicity_congr (M := N) (eLift.trans eJ.symm)] at hi_eq
    rw [hi_eq]

/-- **Characteristic-free Brauer–Nesbitt scalar multiplicity criterion.** Over an algebraically
closed field $k$ of arbitrary characteristic and any unital associative $k$-algebra $A$ (not
necessarily finite-dimensional or Artinian), two finite-dimensional left $A$-modules $M$ and $N$
have equal representation traces $\tau_M = \tau_N$ if and only if at every simple left $A$-module
$S$ (in an arbitrary universe), their Jordan–Hölder multiplicities cast to the same scalar in $k$:
$([M : S] : k) = ([N : S] : k)$. -/
theorem repTrace_eq_iff_natCast_jordanHolderMultiplicity_eq :
    have _ : IsNoetherian A M := isNoetherian_of_tower k inferInstance
    have _ : IsArtinian A M := isArtinian_of_tower k inferInstance
    have _ : IsNoetherian A N := isNoetherian_of_tower k inferInstance
    have _ : IsArtinian A N := isArtinian_of_tower k inferInstance
    repTrace k A M = repTrace k A N ↔
      ∀ (S : Type (max v z)) [AddCommGroup S] [Module A S] [IsSimpleModule A S],
        (TauCeti.jordanHolderMultiplicity A M S : k) =
          (TauCeti.jordanHolderMultiplicity A N S : k) := by
  have : IsNoetherian A M := isNoetherian_of_tower k inferInstance
  have : IsArtinian A M := isArtinian_of_tower k inferInstance
  have : IsNoetherian A N := isNoetherian_of_tower k inferInstance
  have : IsArtinian A N := isArtinian_of_tower k inferInstance
  exact repTrace_eq_iff_natCast_jordanHolderMultiplicity_eq_core.{u, v, w, z}

end MasterMultiplicityCriterion

section ModularBrauerNesbitt

variable {k : Type u} {A : Type v} {M N : Type w}
  [Field k] [IsAlgClosed k] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] [FiniteDimensional k M]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N] [FiniteDimensional k N]

private theorem repTrace_eq_iff_jordanHolderMultiplicity_modEq_core (p : ℕ) [CharP k p]
    [IsNoetherian A M] [IsArtinian A M] [IsNoetherian A N] [IsArtinian A N] :
    repTrace k A M = repTrace k A N ↔
      ∀ (S : Type (max v z)) [AddCommGroup S] [Module A S] [IsSimpleModule A S],
        TauCeti.jordanHolderMultiplicity A M S ≡
          TauCeti.jordanHolderMultiplicity A N S [MOD p] := by
  refine repTrace_eq_iff_natCast_jordanHolderMultiplicity_eq_core.{u, v, w, z}.trans ?_
  refine forall_congr' fun S ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  exact CharP.natCast_eq_natCast k p

/-- **Modular Brauer–Nesbitt theorem in characteristic $p$.** Over an algebraically closed field $k$
of characteristic $p$ (in particular prime characteristic $p > 0$) and any unital associative
$k$-algebra $A$, two finite-dimensional left $A$-modules $M$ and $N$ satisfy $\tau_M = \tau_N$ if
and only if $[M : S] \equiv [N : S] \pmod p$ for every simple left $A$-module $S$. -/
theorem repTrace_eq_iff_jordanHolderMultiplicity_modEq (p : ℕ) [CharP k p] :
    have _ : IsNoetherian A M := isNoetherian_of_tower k inferInstance
    have _ : IsArtinian A M := isArtinian_of_tower k inferInstance
    have _ : IsNoetherian A N := isNoetherian_of_tower k inferInstance
    have _ : IsArtinian A N := isArtinian_of_tower k inferInstance
    repTrace k A M = repTrace k A N ↔
      ∀ (S : Type (max v z)) [AddCommGroup S] [Module A S] [IsSimpleModule A S],
        TauCeti.jordanHolderMultiplicity A M S ≡
          TauCeti.jordanHolderMultiplicity A N S [MOD p] := by
  have : IsNoetherian A M := isNoetherian_of_tower k inferInstance
  have : IsArtinian A M := isArtinian_of_tower k inferInstance
  have : IsNoetherian A N := isNoetherian_of_tower k inferInstance
  have : IsArtinian A N := isArtinian_of_tower k inferInstance
  exact repTrace_eq_iff_jordanHolderMultiplicity_modEq_core.{u, v, w, z} p

end ModularBrauerNesbitt

section CharZeroBrauerNesbitt

variable {k : Type u} {A : Type v} {M N : Type w}
  [Field k] [IsAlgClosed k] [CharZero k] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] [FiniteDimensional k M]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N] [FiniteDimensional k N]

private theorem repTrace_eq_iff_jordanHolderMultiplicity_eq_core
    [IsNoetherian A M] [IsArtinian A M] [IsNoetherian A N] [IsArtinian A N] :
    repTrace k A M = repTrace k A N ↔
      ∀ (S : Type (max v z)) [AddCommGroup S] [Module A S] [IsSimpleModule A S],
        TauCeti.jordanHolderMultiplicity A M S = TauCeti.jordanHolderMultiplicity A N S := by
  refine repTrace_eq_iff_natCast_jordanHolderMultiplicity_eq_core.{u, v, w, z}.trans ?_
  refine forall_congr' fun S ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  exact Nat.cast_inj

/-- **Characteristic-zero Brauer–Nesbitt multiplicity theorem.** Over an algebraically closed field
$k$ of characteristic zero and any unital associative $k$-algebra $A$ (with no finiteness or
Artinian hypothesis on $A$), two finite-dimensional left $A$-modules $M$ and $N$ have equal
representation traces $\tau_M = \tau_N$ if and only if $[M : S] = [N : S]$ for every simple left
$A$-module $S$ (in any universe). -/
theorem repTrace_eq_iff_jordanHolderMultiplicity_eq :
    have _ : IsNoetherian A M := isNoetherian_of_tower k inferInstance
    have _ : IsNoetherian A N := isNoetherian_of_tower k inferInstance
    have _ : IsArtinian A M := isArtinian_of_tower k inferInstance
    have _ : IsArtinian A N := isArtinian_of_tower k inferInstance
    repTrace k A M = repTrace k A N ↔
      ∀ (S : Type (max v z)) [AddCommGroup S] [Module A S] [IsSimpleModule A S],
        TauCeti.jordanHolderMultiplicity A M S = TauCeti.jordanHolderMultiplicity A N S := by
  have : IsNoetherian A M := isNoetherian_of_tower k inferInstance
  have : IsNoetherian A N := isNoetherian_of_tower k inferInstance
  have : IsArtinian A M := isArtinian_of_tower k inferInstance
  have : IsArtinian A N := isArtinian_of_tower k inferInstance
  exact repTrace_eq_iff_jordanHolderMultiplicity_eq_core.{u, v, w, z}

private theorem brauerNesbitt_charZero_tfae_core
    [IsNoetherian A M] [IsArtinian A M] [IsNoetherian A N] [IsArtinian A N] :
    List.TFAE
      [ repTrace k A M = repTrace k A N,
        cyclicRepTrace k A M = cyclicRepTrace k A N,
        ∀ (S : Type (max v z)) [AddCommGroup S] [Module A S] [IsSimpleModule A S],
          TauCeti.jordanHolderMultiplicity A M S = TauCeti.jordanHolderMultiplicity A N S ] := by
  tfae_have 1 ↔ 2 := (cyclicRepTrace_eq_iff (k := k) (A := A) (M := M) (N := N)).symm
  tfae_have 1 ↔ 3 := repTrace_eq_iff_jordanHolderMultiplicity_eq_core.{u, v, w, z}
  tfae_finish

variable (k A M N) in
/-- **Three-way characteristic-zero Brauer–Nesbitt equivalence.** Over an algebraically closed field
$k$ of characteristic zero and an arbitrary unital associative $k$-algebra $A$, equality of
representation traces, equality of cyclic representation traces on $A / [A, A]_k$, and equality of
Jordan–Hölder multiplicities at every simple left $A$-module are equivalent. -/
theorem brauerNesbitt_charZero_tfae :
    have _ : IsNoetherian A M := isNoetherian_of_tower k inferInstance
    have _ : IsArtinian A M := isArtinian_of_tower k inferInstance
    have _ : IsNoetherian A N := isNoetherian_of_tower k inferInstance
    have _ : IsArtinian A N := isArtinian_of_tower k inferInstance
    List.TFAE
      [ repTrace k A M = repTrace k A N,
        cyclicRepTrace k A M = cyclicRepTrace k A N,
        ∀ (S : Type (max v z)) [AddCommGroup S] [Module A S] [IsSimpleModule A S],
          TauCeti.jordanHolderMultiplicity A M S = TauCeti.jordanHolderMultiplicity A N S ] := by
  have : IsNoetherian A M := isNoetherian_of_tower k inferInstance
  have : IsArtinian A M := isArtinian_of_tower k inferInstance
  have : IsNoetherian A N := isNoetherian_of_tower k inferInstance
  have : IsArtinian A N := isArtinian_of_tower k inferInstance
  exact brauerNesbitt_charZero_tfae_core.{u, v, w, z}

end CharZeroBrauerNesbitt

section CharZeroArtinianGrothendieck

variable {k : Type u} {A M N : Type v}
  [Field k] [IsAlgClosed k] [CharZero k] [Ring A] [Algebra k A] [IsArtinianRing A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] [FiniteDimensional k M]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N] [FiniteDimensional k N]

private theorem repTrace_eq_iff_exactK0_of_eq_core [Module.Finite A M] [Module.Finite A N] :
    repTrace k A M = repTrace k A N ↔
      (TauCeti.ExactK0.of (FGModuleCat.of A M) :
        TauCeti.ExactK0 (TauCeti.finiteModulesExactStructure A)) =
        TauCeti.ExactK0.of (FGModuleCat.of A N) := by
  rw [repTrace_eq_iff_jordanHolderMultiplicity_eq_core.{u, v, v, v},
    TauCeti.ExactK0.of_eq_of_iff_jordanHolderMultiplicity_eq
      (FGModuleCat.of A M) (FGModuleCat.of A N)]
  refine ⟨fun h S hS ↦ ?_, fun h S _ _ hS ↦ ?_⟩
  · let _ : IsSimpleModule A S := hS
    exact h S
  · obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hS
    have : IsSimpleModule A (A ⧸ I) := isSimpleModule_iff_isCoatom.mpr hI.out
    have hquot := h (FGModuleCat.of A (A ⧸ I)) inferInstance
    change TauCeti.jordanHolderMultiplicity A M (A ⧸ I) =
      TauCeti.jordanHolderMultiplicity A N (A ⧸ I) at hquot
    rwa [← TauCeti.jordanHolderMultiplicity_congr (M := M) e,
      ← TauCeti.jordanHolderMultiplicity_congr (M := N) e] at hquot

/-- **Characteristic-zero Brauer–Nesbitt characterization of exact Grothendieck classes.** Over an
algebraically closed field $k$ of characteristic zero and a left Artinian $k$-algebra $A$ (for
instance when $\dim_k A < \infty$), two finite-dimensional left $A$-modules $M$ and $N$ satisfy
$\tau_M = \tau_N$ if and only if $[M] = [N]$ in the exact Grothendieck group $G_0(A)$ of finitely
generated left $A$-modules. -/
theorem repTrace_eq_iff_exactK0_of_eq :
    have _ : Module.Finite A M := Module.Finite.of_restrictScalars_finite k A M
    have _ : Module.Finite A N := Module.Finite.of_restrictScalars_finite k A N
    repTrace k A M = repTrace k A N ↔
      (TauCeti.ExactK0.of (FGModuleCat.of A M) :
        TauCeti.ExactK0 (TauCeti.finiteModulesExactStructure A)) =
        TauCeti.ExactK0.of (FGModuleCat.of A N) :=
  @repTrace_eq_iff_exactK0_of_eq_core.{u, v} k A M N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Module.Finite.of_restrictScalars_finite k A M)
    (Module.Finite.of_restrictScalars_finite k A N)

private theorem brauerNesbitt_charZero_isArtinianRing_tfae_core
    [Module.Finite A M] [Module.Finite A N] :
    List.TFAE
      [ repTrace k A M = repTrace k A N,
        cyclicRepTrace k A M = cyclicRepTrace k A N,
        ∀ (S : Type (max v z)) [AddCommGroup S] [Module A S] [IsSimpleModule A S],
          TauCeti.jordanHolderMultiplicity A M S = TauCeti.jordanHolderMultiplicity A N S,
        (TauCeti.ExactK0.of (FGModuleCat.of A M) :
          TauCeti.ExactK0 (TauCeti.finiteModulesExactStructure A)) =
          TauCeti.ExactK0.of (FGModuleCat.of A N) ] := by
  tfae_have 1 ↔ 2 := (cyclicRepTrace_eq_iff (k := k) (A := A) (M := M) (N := N)).symm
  tfae_have 1 ↔ 3 := repTrace_eq_iff_jordanHolderMultiplicity_eq_core.{u, v, v, z}
  tfae_have 1 ↔ 4 := repTrace_eq_iff_exactK0_of_eq_core
  tfae_finish

variable (k A M N) in
/-- **Four-way characteristic-zero Brauer–Nesbitt equivalence over a left Artinian $k$-algebra**,
linking representation traces, cyclic representation traces, Jordan–Hölder multiplicities, and
classes in the exact Grothendieck group $G_0(A)$. -/
theorem brauerNesbitt_charZero_isArtinianRing_tfae :
    have _ : Module.Finite A M := Module.Finite.of_restrictScalars_finite k A M
    have _ : Module.Finite A N := Module.Finite.of_restrictScalars_finite k A N
    List.TFAE
      [ repTrace k A M = repTrace k A N,
        cyclicRepTrace k A M = cyclicRepTrace k A N,
        ∀ (S : Type (max v z)) [AddCommGroup S] [Module A S] [IsSimpleModule A S],
          TauCeti.jordanHolderMultiplicity A M S = TauCeti.jordanHolderMultiplicity A N S,
        (TauCeti.ExactK0.of (FGModuleCat.of A M) :
          TauCeti.ExactK0 (TauCeti.finiteModulesExactStructure A)) =
          TauCeti.ExactK0.of (FGModuleCat.of A N) ] :=
  @brauerNesbitt_charZero_isArtinianRing_tfae_core.{u, v, z} k A M N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Module.Finite.of_restrictScalars_finite k A M)
    (Module.Finite.of_restrictScalars_finite k A N)

end CharZeroArtinianGrothendieck

end Algebra

namespace IsSemisimpleModule

section ArbitraryFieldCharZero

variable {k : Type u} {A : Type v} {M : Type w₁} {N : Type w₂}
  [Field k] [CharZero k] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  [FiniteDimensional k M] [IsSemisimpleModule A M]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
  [FiniteDimensional k N] [IsSemisimpleModule A N]

/-- **Characteristic-zero trace determination of finite-dimensional semisimple modules** over an
arbitrary field $k$ of characteristic zero (not necessarily algebraically closed) and any unital
associative $k$-algebra $A$ (with no finiteness assumption on $A$): $\tau_M = \tau_N$ holds if and
only if $M \simeq_A N$. -/
theorem repTrace_eq_iff_nonempty_linearEquiv :
    Algebra.repTrace k A M = Algebra.repTrace k A N ↔ Nonempty (M ≃ₗ[A] N) :=
  ⟨fun h ↦ nonempty_linearEquiv_of_trace_eq (k := k) M N fun a ↦ by
      have ha := LinearMap.congr_fun h a
      rwa [Algebra.repTrace_apply, Algebra.repTrace_apply] at ha,
    fun ⟨e⟩ ↦ Algebra.repTrace_congr e⟩

end ArbitraryFieldCharZero

section AlgClosedCharZero

variable {k : Type u} {A : Type v} {M N : Type w}
  [Field k] [IsAlgClosed k] [CharZero k] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  [FiniteDimensional k M] [IsSemisimpleModule A M]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
  [FiniteDimensional k N] [IsSemisimpleModule A N]

private theorem brauerNesbitt_charZero_tfae_core
    [IsNoetherian A M] [IsArtinian A M] [IsNoetherian A N] [IsArtinian A N] :
    List.TFAE
      [ Algebra.repTrace k A M = Algebra.repTrace k A N,
        Algebra.cyclicRepTrace k A M = Algebra.cyclicRepTrace k A N,
        ∀ (S : Type (max v z)) [AddCommGroup S] [Module A S] [IsSimpleModule A S],
          TauCeti.jordanHolderMultiplicity A M S = TauCeti.jordanHolderMultiplicity A N S,
        Nonempty (M ≃ₗ[A] N) ] := by
  tfae_have 1 ↔ 2 := (Algebra.cyclicRepTrace_eq_iff (k := k) (A := A) (M := M) (N := N)).symm
  tfae_have 1 ↔ 3 := by
    have h := Algebra.repTrace_eq_iff_jordanHolderMultiplicity_eq.{u, v, w, z}
      (k := k) (A := A) (M := M) (N := N)
    exact h
  tfae_have 1 ↔ 4 := repTrace_eq_iff_nonempty_linearEquiv
  tfae_finish

variable (k A M N) in
/-- **Four-way characteristic-zero Brauer–Nesbitt equivalence for finite-dimensional semisimple
modules** over an algebraically closed field $k$ of characteristic zero (with no finiteness or
Artinian assumption on $A$): equal representation traces, equal cyclic representation traces, equal
Jordan–Hölder multiplicities, and $A$-linear isomorphism $M \simeq_A N$ are equivalent. -/
theorem brauerNesbitt_charZero_tfae :
    have _ : IsNoetherian A M := isNoetherian_of_tower k inferInstance
    have _ : IsNoetherian A N := isNoetherian_of_tower k inferInstance
    have _ : IsArtinian A M := isArtinian_of_tower k inferInstance
    have _ : IsArtinian A N := isArtinian_of_tower k inferInstance
    List.TFAE
      [ Algebra.repTrace k A M = Algebra.repTrace k A N,
        Algebra.cyclicRepTrace k A M = Algebra.cyclicRepTrace k A N,
        ∀ (S : Type (max v z)) [AddCommGroup S] [Module A S] [IsSimpleModule A S],
          TauCeti.jordanHolderMultiplicity A M S = TauCeti.jordanHolderMultiplicity A N S,
        Nonempty (M ≃ₗ[A] N) ] := by
  have : IsNoetherian A M := isNoetherian_of_tower k inferInstance
  have : IsNoetherian A N := isNoetherian_of_tower k inferInstance
  have : IsArtinian A M := isArtinian_of_tower k inferInstance
  have : IsArtinian A N := isArtinian_of_tower k inferInstance
  exact brauerNesbitt_charZero_tfae_core.{u, v, w, z}

end AlgClosedCharZero

end IsSemisimpleModule

/-! ### 3. Sharp modular and non-semisimple obstructions -/

namespace Submodule

section UpperTriangularObstruction

variable (k : Type u) [Field k]

/-- Over any field $k$, the $2$-dimensional upper-triangular module $k^2$ and its semisimple direct
sum $L \times (k^2 / L)$ have identical representation traces on $T_2(k)$. -/
theorem repTrace_upperTriangular_eq_semisimplification :
    Algebra.repTrace k
        (PaperLib.Submodule.compatibleEndSubalgebra
          (Submodule.span k {![(1 : k), 0]} : Submodule k (Fin 2 → k)))
        (Fin 2 → k) =
      Algebra.repTrace k
        (PaperLib.Submodule.compatibleEndSubalgebra
          (Submodule.span k {![(1 : k), 0]} : Submodule k (Fin 2 → k)))
        ((Submodule.span k {![(1 : k), 0]} : Submodule k (Fin 2 → k)).toCompatibleEndSubmodule ×
          ((Fin 2 → k) ⧸
            (Submodule.span k {![(1 : k), 0]} :
              Submodule k (Fin 2 → k)).toCompatibleEndSubmodule)) := by
  let L := (Submodule.span k {![(1 : k), 0]} : Submodule k (Fin 2 → k)).toCompatibleEndSubmodule
  let eL : ↥L ≃ₗ[k] ↥(L.restrictScalars k) := LinearEquiv.refl k _
  let eQ : ((Fin 2 → k) ⧸ L) ≃ₗ[k] ((Fin 2 → k) ⧸ L.restrictScalars k) :=
    { AddEquiv.refl _ with map_smul' := fun _ _ ↦ rfl }
  have : Module.Free k ↥L := Module.Free.of_equiv eL.symm
  have : Module.Finite k ↥L := Module.Finite.equiv eL.symm
  have : Module.Free k ((Fin 2 → k) ⧸ L) := Module.Free.of_equiv eQ.symm
  have : Module.Finite k ((Fin 2 → k) ⧸ L) := Module.Finite.equiv eQ.symm
  change Algebra.repTrace k _ (Fin 2 → k) = Algebra.repTrace k _ (↥L × ((Fin 2 → k) ⧸ L))
  rw [Algebra.repTrace_submodule_add_quotient L, Algebra.repTrace_prod]

/-- **Sharp non-semisimple obstruction to isomorphism in Brauer–Nesbitt.** Over any field $k$
(including characteristic zero and algebraically closed fields), on the upper-triangular matrix
algebra $T_2(k)$, the indecomposable $2$-dimensional module $k^2$ and its semisimple direct sum
$L \times (k^2 / L)$ have identical representation traces, identical cyclic representation traces,
and identical Jordan–Hölder multiplicities at every $T_2(k)$-module, yet are not
$T_2(k)$-isomorphic. -/
theorem upperTriangular_brauerNesbitt_nonsplit_witness :
    let T₂ := PaperLib.Submodule.compatibleEndSubalgebra
      (Submodule.span k {![(1 : k), 0]} : Submodule k (Fin 2 → k))
    let L := (Submodule.span k {![(1 : k), 0]} : Submodule k (Fin 2 → k)).toCompatibleEndSubmodule
    Algebra.repTrace k T₂ (Fin 2 → k) = Algebra.repTrace k T₂ (L × ((Fin 2 → k) ⧸ L)) ∧
      Algebra.cyclicRepTrace k T₂ (Fin 2 → k) =
        Algebra.cyclicRepTrace k T₂ (L × ((Fin 2 → k) ⧸ L)) ∧
      (∀ (S : Type z) [AddCommGroup S] [Module T₂ S],
        TauCeti.jordanHolderMultiplicity T₂ (Fin 2 → k) S =
          TauCeti.jordanHolderMultiplicity T₂ (L × ((Fin 2 → k) ⧸ L)) S) ∧
      IsEmpty ((Fin 2 → k) ≃ₗ[T₂] (L × ((Fin 2 → k) ⧸ L))) := by
  have htr := repTrace_upperTriangular_eq_semisimplification k
  exact ⟨htr, Algebra.cyclicRepTrace_eq_iff.mpr htr,
    fun S _ _ ↦ jordanHolderMultiplicity_upperTriangular_eq_semisimplification k S,
    isEmpty_upperTriangular_linearEquiv_semisimplification k⟩

/-- Concrete characteristic-zero non-semisimple Brauer–Nesbitt witness over $\mathbb{Q}$. -/
theorem upperTriangular_brauerNesbitt_nonsplit_witness_rat :
    let T₂ := PaperLib.Submodule.compatibleEndSubalgebra
      (Submodule.span ℚ {![(1 : ℚ), 0]} : Submodule ℚ (Fin 2 → ℚ))
    let L := (Submodule.span ℚ {![(1 : ℚ), 0]} : Submodule ℚ (Fin 2 → ℚ)).toCompatibleEndSubmodule
    Algebra.repTrace ℚ T₂ (Fin 2 → ℚ) = Algebra.repTrace ℚ T₂ (L × ((Fin 2 → ℚ) ⧸ L)) ∧
      (∀ (S : Type) [AddCommGroup S] [Module T₂ S],
        TauCeti.jordanHolderMultiplicity T₂ (Fin 2 → ℚ) S =
          TauCeti.jordanHolderMultiplicity T₂ (L × ((Fin 2 → ℚ) ⧸ L)) S) ∧
      IsEmpty ((Fin 2 → ℚ) ≃ₗ[T₂] (L × ((Fin 2 → ℚ) ⧸ L))) := by
  obtain ⟨h₁, -, h₂, h₃⟩ := upperTriangular_brauerNesbitt_nonsplit_witness.{0, 0} ℚ
  exact ⟨h₁, h₂, h₃⟩

/-- Concrete algebraically closed characteristic-zero non-semisimple Brauer–Nesbitt witness over
$\overline{\mathbb{Q}} = \mathrm{AlgebraicClosure}\,\mathbb{Q}$, matching all hypotheses of the
characteristic-zero Brauer–Nesbitt theorem except semisimplicity. -/
theorem upperTriangular_brauerNesbitt_nonsplit_witness_algClosure_rat :
    let K := AlgebraicClosure ℚ
    let T₂ := PaperLib.Submodule.compatibleEndSubalgebra
      (Submodule.span K {![(1 : K), 0]} : Submodule K (Fin 2 → K))
    let L := (Submodule.span K {![(1 : K), 0]} : Submodule K (Fin 2 → K)).toCompatibleEndSubmodule
    Algebra.repTrace K T₂ (Fin 2 → K) = Algebra.repTrace K T₂ (L × ((Fin 2 → K) ⧸ L)) ∧
      (∀ (S : Type) [AddCommGroup S] [Module T₂ S],
        TauCeti.jordanHolderMultiplicity T₂ (Fin 2 → K) S =
          TauCeti.jordanHolderMultiplicity T₂ (L × ((Fin 2 → K) ⧸ L)) S) ∧
      IsEmpty ((Fin 2 → K) ≃ₗ[T₂] (L × ((Fin 2 → K) ⧸ L))) := by
  obtain ⟨h₁, -, h₂, h₃⟩ :=
    upperTriangular_brauerNesbitt_nonsplit_witness.{0, 0} (AlgebraicClosure ℚ)
  exact ⟨h₁, h₂, h₃⟩

end UpperTriangularObstruction

end Submodule

namespace Algebra

section PositiveCharacteristicObstruction

/-- Over any field $k$ of characteristic $p$, the representation trace of the $p$-dimensional free
$k$-module $k^p = (\mathrm{Fin}\,p \to k)$ over $A = k$ vanishes identically. -/
theorem repTrace_fin_fun_charP_eq_zero (k : Type u) [Field k] (p : ℕ) [CharP k p] :
    repTrace k k (Fin p → k) = 0 := by
  refine LinearMap.ext fun c ↦ ?_
  have hc : c = algebraMap k k c := rfl
  rw [hc, repTrace_algebraMap, Module.finrank_fin_fun, CharP.cast_eq_zero, mul_zero,
    LinearMap.zero_apply]

/-- **Sharp positive-characteristic obstruction to exact multiplicity equality in Brauer–Nesbitt.**
Over any field $k$ of prime characteristic $p > 0$, the $p$-fold direct sum $k^p$ and the zero
$k$-module `PUnit` both have identically zero representation trace on $A = k$, whereas
$[k^p : k] = p \ne 0 = [\{0\} : k]$. -/
theorem charP_brauerNesbitt_multiplicity_obstruction
    (k : Type u) [Field k] (p : ℕ) [CharP k p] [Fact p.Prime] :
    repTrace k k (Fin p → k) = 0 ∧
      repTrace k k PUnit.{z + 1} = 0 ∧
      repTrace k k (Fin p → k) = repTrace k k PUnit.{z + 1} ∧
      TauCeti.jordanHolderMultiplicity k (Fin p → k) k = p ∧
      TauCeti.jordanHolderMultiplicity k PUnit.{z + 1} k = 0 ∧
      TauCeti.jordanHolderMultiplicity k (Fin p → k) k ≠
        TauCeti.jordanHolderMultiplicity k PUnit.{z + 1} k := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hfp : repTrace k k (Fin p → k) = 0 := repTrace_fin_fun_charP_eq_zero k p
  have hpu : repTrace k k PUnit.{z + 1} = 0 := repTrace_subsingleton
  have hmfp : TauCeti.jordanHolderMultiplicity k (Fin p → k) k = p :=
    Module.jordanHolderMultiplicity_fin_fun_self k p
  have hmpu : TauCeti.jordanHolderMultiplicity k PUnit.{z + 1} k = 0 :=
    Module.jordanHolderMultiplicity_punit_self k
  exact ⟨hfp, hpu, hfp.trans hpu.symm, hmfp, hmpu, by rw [hmfp, hmpu]; exact hp0⟩

/-- Concrete algebraically closed characteristic-$2$ Brauer–Nesbitt multiplicity obstruction over
$\overline{\mathbb{F}_2} = \mathrm{AlgebraicClosure}\,(\mathrm{ZMod}\,2)$:
$(\overline{\mathbb{F}_2})^2$ and `PUnit` are semisimple $\overline{\mathbb{F}_2}$-modules with
identical (zero) representation trace, yet their Jordan–Hölder multiplicities at
$\overline{\mathbb{F}_2}$ are $2 \ne 0$. -/
theorem charTwo_brauerNesbitt_multiplicity_obstruction_algClosure :
    let K := AlgebraicClosure (ZMod 2)
    repTrace K K (Fin 2 → K) = 0 ∧
      repTrace K K PUnit.{1} = 0 ∧
      repTrace K K (Fin 2 → K) = repTrace K K PUnit.{1} ∧
      TauCeti.jordanHolderMultiplicity K (Fin 2 → K) K = 2 ∧
      TauCeti.jordanHolderMultiplicity K PUnit.{1} K = 0 ∧
      TauCeti.jordanHolderMultiplicity K (Fin 2 → K) K ≠
        TauCeti.jordanHolderMultiplicity K PUnit.{1} K :=
  charP_brauerNesbitt_multiplicity_obstruction.{0, 0} (AlgebraicClosure (ZMod 2)) 2

end PositiveCharacteristicObstruction

end Algebra

end
