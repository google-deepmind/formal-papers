module

public import PaperLib.Algebra.Module.ProjectiveCover
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.ZMod.LocalRing

import Mathlib.Algebra.Category.ModuleCat.Descent
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Nakayama
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
import TauCeti.Algebra.Category.ModuleCat.Projective.SequentialColimit
import TauCeti.Algebra.Module.Projective.Quotient
import TauCeti.Algebra.Module.ProjectiveCover.Basic
import TauCeti.Algebra.Module.Submodule.Superfluous
import TauCeti.RingTheory.Flat.Colimit
import TauCeti.RingTheory.Flat.LocalCriterion
import TauCeti.RingTheory.Idempotents.BaseChange
import TauCeti.RingTheory.Idempotents.Corner.Basic
import TauCeti.RingTheory.Idempotents.Jacobson
import TauCeti.RingTheory.Idempotents.Semiperfect
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.Jacobson.Semiprimary

/-!
# T-Nilpotence, Bass's Theorem P, and Local Projective Nakayama

This module develops the commutative theory of T-nilpotent ideals, Nakayama's lemma for arbitrary
projective modules over local rings, and Bass's characterization of perfect rings:

1. **T-nilpotence (`Ideal.IsTNilpotent`)**: an ideal `I` of a commutative ring `R` is T-nilpotent
   when every sequence `a : ℕ → R` in `I` has a vanishing initial product. We prove that nilpotent
   ideals are T-nilpotent, T-nilpotent ideals are nil and contained in the Jacobson radical,
   T-nilpotence is closed under subideals, binary joins, and surjective ring homomorphisms, and
   satisfies Nakayama's lemma, superfluity of `I • ⊤`, and nonzero socle/annihilator existence
   for *arbitrary* modules (no finite generation needed).
2. **Projective Nakayama over local rings (Bass)**: for any projective module `P` over a
   commutative local ring `R`, `maximalIdeal R • ⊤ = ⊤` forces `Subsingleton P`; consequently, a
   nontrivial module on which an element of the maximal ideal acts surjectively is never projective.
3. **Bass's Theorem P for commutative rings**: we prove `Ring.isLeftPerfect_tfae`
   connecting `Ring.IsLeftPerfect R`, projectivity of all flat `R`-modules, projectivity of all
   modules of projective dimension `≤ 1`, DCC on principal ideals, semisimplicity of
   `R ⧸ Ideal.jacobson ⊥` with T-nilpotent Jacobson radical, and finite product decompositions into
   local rings with T-nilpotent maximal ideals. We also establish closure under local T-nilpotent
   rings, finite products, surjective quotients, and nilpotent-kernel extensions, together with
   universe-polymorphic projectivity of flat modules and modules of finite projective dimension
   over a commutative perfect ring.
4. **Non-vacuity witnesses**: `ZMod 4` is perfect with T-nilpotent maximal ideal, while `ℤ` is not
   perfect.

## Main declarations

- `Ideal.IsTNilpotent`, `Ideal.isTNilpotent_def`, `Ideal.isTNilpotent_iff`,
  `Ideal.IsTNilpotent.of_isNilpotent`, `Ideal.IsTNilpotent.isNil`,
  `Ideal.IsTNilpotent.le_jacobson`, `Ideal.IsTNilpotent.of_le`, `Ideal.IsTNilpotent.sup`,
  `Ideal.IsTNilpotent.map`, `Ideal.IsTNilpotent.nakayama`, `Ideal.IsTNilpotent.isSuperfluous`,
  `Ideal.IsTNilpotent.exists_annihilator_ne_zero`
- `Module.Projective.subsingleton_of_maximalIdeal_smul_eq_top`,
  `Module.not_projective_of_surjective_smul_of_mem_maximalIdeal`
- `Ring.isLeftPerfect_tfae`, `Ring.IsLeftPerfect.of_isLocalRing_of_isTNilpotent`,
  `Ring.IsLeftPerfect.prod`, `Ring.IsLeftPerfect.of_surjective`,
  `Ring.IsLeftPerfect.of_isNilpotent_ker`, `Ring.IsLeftPerfect.projective_of_flat`,
  `Ring.IsLeftPerfect.projective_of_hasProjectiveDimensionLE`
- `Ideal.isTNilpotent_maximalIdeal_zmod_four`, `Ring.isLeftPerfect_zmod_four`,
  `Ring.not_isLeftPerfect_int_of_perfect`
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

/-! ### 1. T-nilpotent ideals -/

namespace Ideal

section TNilpotent

variable {R : Type*} [CommRing R]

/-- An ideal `I` of a commutative ring `R` is **T-nilpotent** if every sequence `a : ℕ → R` of
elements of `I` has a vanishing initial product `∏ i ∈ Finset.range N, a i = 0`. -/
def IsTNilpotent (I : Ideal R) : Prop :=
  ∀ a : ℕ → R, (∀ n, a n ∈ I) → ∃ N : ℕ, (Finset.range N).prod a = 0

/-- Definitional expansion of `Ideal.IsTNilpotent`. -/
theorem isTNilpotent_def (I : Ideal R) :
    I.IsTNilpotent = (∀ a : ℕ → R, (∀ n, a n ∈ I) → ∃ N : ℕ, (Finset.range N).prod a = 0) :=
  rfl

/-- Equivalence characterization of `Ideal.IsTNilpotent`. -/
@[grind =]
theorem isTNilpotent_iff {I : Ideal R} :
    I.IsTNilpotent ↔ ∀ a : ℕ → R, (∀ n, a n ∈ I) → ∃ N : ℕ, (Finset.range N).prod a = 0 :=
  Iff.rfl

/-- Every nilpotent ideal is T-nilpotent. -/
theorem IsTNilpotent.of_isNilpotent {I : Ideal R} (hI : IsNilpotent I) : I.IsTNilpotent := by
  obtain ⟨N, hN⟩ := hI
  refine fun a ha ↦ ⟨N, Ideal.mem_bot.mp ?_⟩
  rw [← Ideal.zero_eq_bot, ← hN]
  clear hN
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.prod_range_succ, pow_succ]; exact Ideal.mul_mem_mul ih (ha n)

/-- Every element of a T-nilpotent ideal is nilpotent. -/
theorem IsTNilpotent.isNil {I : Ideal R} (hI : I.IsTNilpotent) :
    ∀ x ∈ I, IsNilpotent x := fun x hx ↦
  let ⟨N, hN⟩ := hI (fun _ ↦ x) (fun _ ↦ hx); ⟨N, by simpa using hN⟩

/-- Every T-nilpotent ideal is contained in the Jacobson radical `Ideal.jacobson ⊥`. -/
theorem IsTNilpotent.le_jacobson {I : Ideal R} (hI : I.IsTNilpotent) :
    I ≤ Ideal.jacobson ⊥ := fun x hx ↦ by
  rw [Ideal.jacobson_bot, Ring.mem_jacobson_iff]
  exact fun y ↦ add_comm (x * y) 1 ▸ (hI.isNil (x * y) (I.mul_mem_right y hx)).isUnit_one_add

/-- Any ideal contained in a T-nilpotent ideal is T-nilpotent. -/
theorem IsTNilpotent.of_le {I J : Ideal R} (hJ : J.IsTNilpotent) (hIJ : I ≤ J) :
    I.IsTNilpotent := fun a ha ↦ hJ a fun n ↦ hIJ (ha n)

/-- The zero ideal is T-nilpotent. -/
@[simp]
theorem isTNilpotent_bot : (⊥ : Ideal R).IsTNilpotent :=
  IsTNilpotent.of_isNilpotent ⟨1, by simp⟩

/-- T-nilpotence is preserved under surjective ring homomorphisms. -/
theorem IsTNilpotent.map {S : Type*} [CommRing S] {f : R →+* S} (hf : Function.Surjective f)
    {I : Ideal R} (hI : I.IsTNilpotent) : (I.map f).IsTNilpotent := fun b hb ↦ by
  choose a ha hfa using fun n ↦ (Ideal.mem_map_iff_of_surjective f hf).mp (hb n)
  obtain ⟨N, hN⟩ := hI a ha
  refine ⟨N, ?_⟩
  rw [show (Finset.range N).prod b = f ((Finset.range N).prod a) from
    (Finset.prod_congr rfl fun n _ ↦ (hfa n).symm).trans (map_prod f a _).symm, hN, map_zero]

private lemma isTNilpotent_of_quotient {I J : Ideal R}
    (hI : I.IsTNilpotent) (hJ : (J.map (Ideal.Quotient.mk I)).IsTNilpotent) :
    J.IsTNilpotent := fun a ha ↦ by
  have hblock (m : ℕ) : ∃ n ≥ m, (Finset.Ico m n).prod a ∈ I := by
    obtain ⟨N, hN⟩ := hJ (fun j ↦ Ideal.Quotient.mk I (a (m + j))) fun j ↦
      Ideal.mem_map_of_mem _ (ha (m + j))
    refine ⟨m + N, Nat.le_add_right m N, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    change Ideal.Quotient.mk I ((Finset.Ico m (m + N)).prod a) = 0
    rw [map_prod, ← hN]
    exact Finset.prod_bij (fun j _ ↦ j - m)
      (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hj; omega))
      (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_Ico] at hj₁ hj₂; omega)
      (fun j hj ↦ ⟨m + j, Finset.mem_Ico.mpr
        ⟨Nat.le_add_right m j, by rw [Finset.mem_range] at hj; omega⟩, by omega⟩)
      (fun j hj ↦ by rw [Finset.mem_Ico] at hj; congr 1; congr 1; omega)
  let idx : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ (hblock prev).choose
  let b : ℕ → R := fun j ↦ (Finset.Ico (idx j) (idx (j + 1))).prod a
  obtain ⟨K, hK⟩ := hI b fun j ↦ (hblock (idx j)).choose_spec.2
  have hprod (k : ℕ) : (Finset.range (idx k)).prod a = (Finset.range k).prod b := by
    induction k with
    | zero => simp [idx]
    | succ k ih =>
      rw [Finset.prod_range_succ, ← ih]
      have hle : idx k ≤ idx (k + 1) := (hblock (idx k)).choose_spec.1
      have hsplit : Finset.range (idx (k + 1)) =
          Finset.range (idx k) ∪ Finset.Ico (idx k) (idx (k + 1)) := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      rw [hsplit, Finset.prod_union (Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
        rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega)]
  exact ⟨idx K, (hprod K).trans hK⟩

/-- T-nilpotence is preserved by binary joins of ideals. -/
theorem IsTNilpotent.sup {I J : Ideal R} (hI : I.IsTNilpotent) (hJ : J.IsTNilpotent) :
    (I ⊔ J).IsTNilpotent :=
  isTNilpotent_of_quotient hI <| by
    rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq]
    exact hJ.map Ideal.Quotient.mk_surjective

/-- **T-nilpotent Nakayama lemma for arbitrary modules**: if `I` is T-nilpotent and `I • ⊤ = ⊤`
for an `R`-module `M` (not assumed finitely generated), then `M` is subsingleton. -/
theorem IsTNilpotent.nakayama {I : Ideal R} (hI : I.IsTNilpotent)
    {M : Type*} [AddCommGroup M] [Module R M]
    (hM : I • (⊤ : Submodule R M) = ⊤) : Subsingleton M := by
  by_contra hnt; rw [not_subsingleton_iff_nontrivial] at hnt
  obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
  have hstep : ∀ (r : R) (x : M), r • x ≠ 0 → ∃ a ∈ I, ∃ y : M, (r * a) • y ≠ 0 := by
    intro r x hrx; by_contra hall; push Not at hall
    have hkill : I • (⊤ : Submodule R M) ≤ LinearMap.ker (LinearMap.lsmul R M r) :=
      Submodule.smul_le.mpr fun a ha y _ ↦ by
        rw [LinearMap.mem_ker, LinearMap.lsmul_apply, ← mul_smul]; exact hall a ha y
    exact hrx (LinearMap.mem_ker.mp ((hM ▸ hkill) Submodule.mem_top))
  let step : ∀ (_ : ℕ) (p : {p : R × M // p.1 • p.2 ≠ 0}),
      Σ' (a : R) (_ : a ∈ I) (y : M), (p.val.1 * a) • y ≠ 0 := fun _ p ↦
    let h := hstep p.val.1 p.val.2 p.property
    ⟨h.choose, h.choose_spec.1, h.choose_spec.2.choose, h.choose_spec.2.choose_spec⟩
  let recSeq : ℕ → {p : R × M // p.1 • p.2 ≠ 0} :=
    Nat.rec ⟨(1, m₀), by simpa using hm₀⟩ fun n prev ↦
      let s := step n prev; ⟨(prev.val.1 * s.1, s.2.2.1), s.2.2.2⟩
  let a : ℕ → R := fun n ↦ (step n (recSeq n)).1
  have hprod (n : ℕ) : (recSeq n).val.1 = (Finset.range n).prod a := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Finset.prod_range_succ]; exact congrArg (· * a n) ih
  obtain ⟨N, hN⟩ := hI a fun n ↦ (step n (recSeq n)).2.1
  have hne := (recSeq N).property; rw [hprod N, hN, zero_smul] at hne; exact hne rfl

/-- If `I` is T-nilpotent, then `I • ⊤` is superfluous in every `R`-module `M`. -/
theorem IsTNilpotent.isSuperfluous {I : Ideal R} (hI : I.IsTNilpotent)
    (M : Type*) [AddCommGroup M] [Module R M] :
    TauCeti.IsSuperfluous (I • (⊤ : Submodule R M)) :=
  TauCeti.isSuperfluous_iff.mpr fun K hK ↦ by
    have hq : I • (⊤ : Submodule R (M ⧸ K)) = ⊤ := eq_top_iff.mpr fun z _ ↦ by
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective K z
      obtain ⟨x, hx, k, hk, rfl⟩ := Submodule.mem_sup.mp (hK ▸ Submodule.mem_top (x := m))
      rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero K).mpr hk, add_zero]
      have hmap : Submodule.map K.mkQ (I • (⊤ : Submodule R M)) ≤
          I • (⊤ : Submodule R (M ⧸ K)) := by
        rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
      exact hmap ⟨x, hx, rfl⟩
    have := hI.nakayama hq
    exact eq_top_iff.mpr fun m _ ↦ (Submodule.Quotient.mk_eq_zero K).mp (Subsingleton.elim _ 0)

/-- If `I` is T-nilpotent and `M` is a nontrivial `R`-module, then `M` has a nonzero element
annihilated by `I`. -/
theorem IsTNilpotent.exists_annihilator_ne_zero {I : Ideal R} (hI : I.IsTNilpotent)
    {M : Type*} [AddCommGroup M] [Module R M] [Nontrivial M] :
    ∃ m : M, m ≠ 0 ∧ ∀ r ∈ I, r • m = 0 := by
  by_contra hno; push Not at hno
  obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
  let recSeq : ℕ → {x : M // x ≠ 0} := Nat.rec ⟨m₀, hm₀⟩ fun _ prev ↦
    let h := hno prev.val prev.property; ⟨h.choose • prev.val, h.choose_spec.2⟩
  let a : ℕ → R := fun n ↦ (hno (recSeq n).val (recSeq n).property).choose
  have hval (n : ℕ) : (recSeq n).val = ((Finset.range n).prod a) • m₀ := by
    induction n with
    | zero => simp [recSeq]
    | succ n ih =>
      change a n • (recSeq n).val = ((Finset.range (n + 1)).prod a) • m₀
      rw [ih, smul_smul, Finset.prod_range_succ, mul_comm]
  obtain ⟨N, hN⟩ := hI a fun n ↦ (hno (recSeq n).val (recSeq n).property).choose_spec.1
  have hne := (recSeq N).property; rw [hval N, hN, zero_smul] at hne; exact hne rfl

end TNilpotent

end Ideal

/-! ### 2. Nakayama's lemma for arbitrary projective modules over local rings -/

namespace Module

section LocalProjectiveNakayama

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- **Bass's Nakayama Lemma for arbitrary projective modules over a local ring**: if `P` is a
projective module over a commutative local ring `R` and `IsLocalRing.maximalIdeal R • ⊤ = ⊤`, then
`P` is subsingleton (no finite generation hypothesis is needed). -/
theorem Projective.subsingleton_of_maximalIdeal_smul_eq_top
    {P : Type*} [AddCommGroup P] [Module R P] [Module.Projective R P]
    (hP : IsLocalRing.maximalIdeal R • (⊤ : Submodule R P) = ⊤) : Subsingleton P := by
  classical
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨s, hs⟩ := Module.projective_def.mp ‹Module.Projective R P›
  let S : Finset P := (s x).support
  have hs_mem (p q : P) : s p q ∈ IsLocalRing.maximalIdeal R := by
    have hp : p ∈ IsLocalRing.maximalIdeal R • (⊤ : Submodule R P) := by
      rw [hP]; exact Submodule.mem_top
    have hsp : s p ∈ IsLocalRing.maximalIdeal R • Submodule.map s ⊤ := by
      rw [← Submodule.map_smul'']; exact ⟨p, hp, rfl⟩
    have hle : IsLocalRing.maximalIdeal R • Submodule.map s ⊤ ≤
        LinearMap.ker ((IsLocalRing.maximalIdeal R).mkQ ∘ₗ FunLike.evalLinearMap R (P →₀ R) q) :=
      Submodule.smul_le.mpr fun r hr y _ ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, FunLike.evalLinearMap_apply, smul_apply,
          smul_eq_mul, Submodule.mkQ_apply, Ideal.Quotient.mk_eq_mk,
          Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mul_mem_right _ _ hr
    have hk := LinearMap.mem_ker.mp (hle hsp)
    rwa [LinearMap.comp_apply, FunLike.evalLinearMap_apply, Submodule.mkQ_apply,
      Ideal.Quotient.mk_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at hk
  let J : Ideal R := Ideal.span ((fun p ↦ s x p) '' (S : Set P))
  have hx_eq : ∑ p ∈ S, s x p • p = x := by
    simpa [S, Finsupp.linearCombination_apply, Finsupp.sum] using hs x
  have hJle : J ≤ IsLocalRing.maximalIdeal R • J := Ideal.span_le.mpr <| by
    rintro _ ⟨q, _, rfl⟩
    have hq_eq : (s x) q = ∑ p ∈ S, s p q * s x p := by
      have h1 : s x = ∑ p ∈ S, s x p • s p := by
        calc s x = s (∑ p ∈ S, s x p • p) := congrArg s hx_eq.symm
          _ = ∑ p ∈ S, s x p • s p := by rw [map_sum]; simp_rw [map_smul]
      nth_rw 1 [h1]; change (∑ p ∈ S, s x p • s p) q = _
      rw [sum_apply]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [smul_apply, smul_eq_mul, mul_comm]
    change (s x) q ∈ (IsLocalRing.maximalIdeal R • J : Submodule R R)
    rw [hq_eq]
    exact Submodule.sum_mem _ fun p hp ↦
      Submodule.smul_mem_smul (hs_mem p q) (Ideal.subset_span ⟨p, hp, rfl⟩)
  have hJbot : J = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson (IsLocalRing.maximalIdeal R) J
    ⟨S.image (fun p ↦ s x p), by simp [J]⟩ hJle
    (by rw [← Ideal.jacobson_bot]; exact IsLocalRing.maximalIdeal_le_jacobson ⊥)
  rw [← hx_eq]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have h0 : s x p = 0 := Ideal.mem_bot.mp (hJbot ▸ Ideal.subset_span ⟨p, hp, rfl⟩)
  rw [h0, zero_smul]

/-- If `R` is a commutative local ring and an element `s ∈ IsLocalRing.maximalIdeal R` acts
surjectively on a nontrivial `R`-module `M`, then `M` is not projective. -/
theorem not_projective_of_surjective_smul_of_mem_maximalIdeal
    {M : Type*} [AddCommGroup M] [Module R M] [Nontrivial M]
    {s : R} (hs : s ∈ IsLocalRing.maximalIdeal R)
    (hsurj : Function.Surjective (fun m : M ↦ s • m)) : ¬ Module.Projective R M := fun _ ↦
  not_subsingleton M <| Projective.subsingleton_of_maximalIdeal_smul_eq_top <|
    eq_top_iff.mpr fun m _ ↦ by
      obtain ⟨_, rfl⟩ := hsurj m; exact Submodule.smul_mem_smul hs Submodule.mem_top

end LocalProjectiveNakayama

end Module

/-! ### 3. Bass's Theorem P for commutative rings -/

namespace Ring

section BassTheoremP

universe u v

private lemma exists_isProjectiveCover_of_isLocalRing_of_isTNilpotent
    {R : Type u} [CommRing R] [IsLocalRing R]
    (hJ : (IsLocalRing.maximalIdeal R).IsTNilpotent)
    (M : Type v) [AddCommGroup M] [Module R M] :
    ∃ (ι : Type v) (f : (ι →₀ R) →ₗ[R] M), TauCeti.IsProjectiveCover f := by
  classical
  let m := IsLocalRing.maximalIdeal R
  let V := M ⧸ m • (⊤ : Submodule R M)
  let _ : Field (R ⧸ m) := Ideal.Quotient.field m
  let B := Module.Basis.ofVectorSpace (R ⧸ m) V
  let ι := Module.Basis.ofVectorSpaceIndex (R ⧸ m) V
  choose v hv using fun i : ι ↦ Submodule.Quotient.mk_surjective _ (B i)
  let f : (ι →₀ R) →ₗ[R] M := Finsupp.linearCombination R v
  have hf_surj : Function.Surjective f := LinearMap.range_eq_top.mp <|
    (hJ.isSuperfluous M).eq_top_of_sup_eq_top <| eq_top_iff.mpr fun x _ ↦ by
      let c := B.repr (Submodule.Quotient.mk x : V)
      choose r hr using fun i : ι ↦ Ideal.Quotient.mk_surjective (c i)
      let y : M := ∑ i ∈ c.support, r i • v i
      refine Submodule.mem_sup.mpr ⟨x - y, ?_, y,
        ⟨∑ i ∈ c.support, Finsupp.single i (r i), by simp [f, y, map_sum]⟩, sub_add_cancel x y⟩
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
      calc (Submodule.Quotient.mk x : V) = ∑ i ∈ c.support, c i • B i := by
            simpa [c, Finsupp.linearCombination_apply, Finsupp.sum] using
              (B.linearCombination_repr (Submodule.Quotient.mk x : V)).symm
        _ = ∑ i ∈ c.support, Submodule.Quotient.mk (r i • v i) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [← hr i, ← hv i]; rfl
        _ = Submodule.Quotient.mk y := (map_sum (m • (⊤ : Submodule R M)).mkQ _ _).symm
  have hf_ker : LinearMap.ker f ≤ m • (⊤ : Submodule R (ι →₀ R)) := fun g hg ↦ by
    have hsum_zero : ∑ i ∈ g.support, g i • v i = 0 := by
      simpa [f, LinearMap.mem_ker, Finsupp.linearCombination_apply, Finsupp.sum] using hg
    have hlin : (Finsupp.linearCombination (R ⧸ m) B)
        (Finsupp.mapRange (Ideal.Quotient.mk m) (map_zero _) g) = 0 := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_subset Finsupp.support_mapRange
        (fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi])]
      calc ∑ i ∈ g.support, (Ideal.Quotient.mk m (g i)) • B i
          = ∑ i ∈ g.support, (Submodule.Quotient.mk (g i • v i) : V) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [← hv i]; rfl
        _ = Submodule.Quotient.mk (∑ i ∈ g.support, g i • v i) :=
            (map_sum (m • (⊤ : Submodule R M)).mkQ _ _).symm
        _ = 0 := by rw [hsum_zero]; rfl
    have hmap_zero := (linearIndependent_iff.mp B.linearIndependent) _ hlin
    rw [← g.sum_single]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hgi : g i ∈ m := Ideal.Quotient.eq_zero_iff_mem.mp <| by
      simpa using DFunLike.congr_fun hmap_zero i
    rw [show Finsupp.single i (g i) = g i • Finsupp.single i (1 : R) by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]]
    exact Submodule.smul_mem_smul hgi Submodule.mem_top
  exact ⟨ι, f, inferInstance, hf_surj, (hJ.isSuperfluous (ι →₀ R)).mono hf_ker⟩

/-- A commutative local ring with T-nilpotent maximal ideal is left perfect. -/
theorem IsLeftPerfect.of_isLocalRing_of_isTNilpotent {R : Type u} [CommRing R] [IsLocalRing R]
    (hJ : (IsLocalRing.maximalIdeal R).IsTNilpotent) : IsLeftPerfect R where
  exists_isProjectiveCover M _ _ :=
    let ⟨ι, f, hf⟩ := exists_isProjectiveCover_of_isLocalRing_of_isTNilpotent hJ M
    ⟨ι →₀ R, inferInstance, inferInstance, f, hf⟩

private lemma exists_isProjectiveCover_of_pi_local_isTNilpotent
    {n : ℕ} {S : Fin n → Type u} [∀ i, CommRing (S i)] [∀ i, IsLocalRing (S i)]
    (hS : ∀ i, (IsLocalRing.maximalIdeal (S i)).IsTNilpotent)
    (M : Type v) [AddCommGroup M] [Module (∀ i, S i) M] :
    ∃ (P : Type (max u v)) (_ : AddCommGroup P) (_ : Module (∀ i, S i) P)
      (f : P →ₗ[∀ i, S i] M), TauCeti.IsProjectiveCover f := by
  classical
  let R := ∀ i, S i
  let e (i : Fin n) : R := Pi.single i 1
  have hsingle_mul (i : Fin n) (s t : S i) :
      (Pi.single i (s * t) : R) = Pi.single i s * Pi.single i t := by
    ext j; rw [Pi.mul_apply]; by_cases h : j = i
    · subst h; simp
    · simp [h]
  have hsingle_proj (i : Fin n) (r : R) : (Pi.single i (r i) : R) = r * e i := by
    ext j; rw [Pi.mul_apply]; by_cases h : j = i
    · subst h; simp [e]
    · simp [e, h]
  have he_idem (i : Fin n) : e i * e i = e i := by rw [← hsingle_mul, one_mul]
  have he_ortho {i j : Fin n} (hij : i ≠ j) : e i * e j = 0 := by
    ext k; rw [Pi.mul_apply, Pi.zero_apply]; by_cases hk : k = i
    · subst hk; simp [e, hij]
    · simp [e, hk]
  have he_sum : ∑ i : Fin n, e i = 1 := by
    ext j; rw [Finset.sum_apply, Pi.one_apply]; simp [e]
  let Mcomp (i : Fin n) : Submodule R M := LinearMap.range (LinearMap.lsmul R M (e i))
  have hMi_fix (i : Fin n) (x : Mcomp i) : e i • x.val = x.val := by
    obtain ⟨m, hm⟩ := x.property; rw [← hm, LinearMap.lsmul_apply, ← mul_smul, he_idem]
  have hMi_ortho {i j : Fin n} (hij : i ≠ j) (x : Mcomp i) : e j • x.val = 0 := by
    obtain ⟨m, hm⟩ := x.property
    rw [← hm, LinearMap.lsmul_apply, ← mul_smul, he_ortho hij.symm, zero_smul]
  let instModSi (i : Fin n) : Module (S i) (Mcomp i) :=
    { smul := fun s x ↦ ⟨(Pi.single i s : R) • x.val, ⟨(Pi.single i s : R) • x.val, by
        rw [LinearMap.lsmul_apply, ← mul_smul,
          show e i * Pi.single i s = Pi.single i s by rw [← hsingle_mul, one_mul]]⟩⟩
      one_smul := fun x ↦ Subtype.ext (hMi_fix i x)
      mul_smul := fun s t x ↦ Subtype.ext (by
        change (Pi.single i (s * t) : R) • x.val =
          (Pi.single i s : R) • ((Pi.single i t : R) • x.val)
        rw [hsingle_mul, mul_smul])
      smul_zero := fun _ ↦ Subtype.ext (smul_zero _)
      smul_add := fun _ _ _ ↦ Subtype.ext (smul_add _ _ _)
      add_smul := fun s t x ↦ Subtype.ext (by
        change (Pi.single i (s + t) : R) • x.val =
          (Pi.single i s : R) • x.val + (Pi.single i t : R) • x.val
        rw [Pi.single_add, add_smul])
      zero_smul := fun x ↦ Subtype.ext (by change (Pi.single i (0 : S i) : R) • x.val = 0; simp) }
  have hcov (i : Fin n) :
      ∃ (ι : Type v) (f : @LinearMap (S i) (S i) _ _ (RingHom.id (S i)) (ι →₀ S i) (Mcomp i)
          _ _ inferInstance (instModSi i)),
        @TauCeti.IsProjectiveCover (S i) (Mcomp i) (ι →₀ S i) _ _ (instModSi i) _ _ f :=
    let _ := instModSi i; exists_isProjectiveCover_of_isLocalRing_of_isTNilpotent (hS i) (Mcomp i)
  choose ι f hf using hcov
  let P_i (i : Fin n) := ι i →₀ S i
  let instModPi (i : Fin n) : Module R (P_i i) := Module.compHom (P_i i) (Pi.evalRingHom S i)
  have hproj_Pi (i : Fin n) : @Module.Projective R _ (P_i i) _ (instModPi i) := by
    let _ := instModPi i; let _ : Module R (S i) := Module.compHom (S i) (Pi.evalRingHom S i)
    let ret : P_i i →ₗ[R] (ι i →₀ R) := Finsupp.mapRange.linearMap
      { toFun := (Pi.single i : S i → R), map_add' := Pi.single_add i
        map_smul' := fun r s ↦ by
          change (Pi.single i (r i * s) : R) = r * Pi.single i s
          ext j; rw [Pi.mul_apply]; by_cases h : j = i
          · subst h; simp
          · simp [h] }
    let sec : (ι i →₀ R) →ₗ[R] P_i i := Finsupp.mapRange.linearMap
      { toFun := fun r ↦ r i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact Module.Projective.of_split ret sec (LinearMap.ext fun g ↦ Finsupp.ext fun a ↦ by
      change (Pi.single i (g a) : R) i = g a; simp)
  let fR (i : Fin n) : @LinearMap R R _ _ (RingHom.id R) (P_i i) (Mcomp i) _ _
      (instModPi i) inferInstance :=
    let _ := instModSi i; let _ := instModPi i
    { toFun := f i, map_add' := map_add (f i)
      map_smul' := fun r x ↦ by
        change f i (r i • x) = r • f i x; rw [LinearMap.map_smul]; apply Subtype.ext
        change (Pi.single i (r i) : R) • (f i x).val = r • (f i x).val
        rw [hsingle_proj, mul_smul, hMi_fix] }
  have hfR (i : Fin n) : @TauCeti.IsProjectiveCover R (Mcomp i) (P_i i) _ _ inferInstance
      _ (instModPi i) (fR i) := by
    let _ := instModSi i; let _ := instModPi i
    refine ⟨hproj_Pi i, (hf i).surjective, TauCeti.isSuperfluous_iff.mpr fun K hK ↦ ?_⟩
    let K' : Submodule (S i) (P_i i) :=
      { carrier := K, add_mem' := K.add_mem, zero_mem' := K.zero_mem
        smul_mem' := fun s x hx ↦
          (show ((Pi.single i s : R) • x : P_i i) = s • x by
            ext a; change (Pi.single i s : R) i * x a = s * x a; simp) ▸
            K.smul_mem (Pi.single i s) hx }
    have hK' : LinearMap.ker (f i) ⊔ K' = ⊤ := eq_top_iff.mpr fun x _ ↦ by
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (hK ▸ Submodule.mem_top (x := x))
      exact Submodule.mem_sup.mpr ⟨y, hy, z, hz, rfl⟩
    exact eq_top_iff.mpr fun x _ ↦ show x ∈ K' from
      (hf i).isSuperfluous_ker.eq_top_of_sup_eq_top hK' ▸ Submodule.mem_top
  let _ : ∀ i, Module R (P_i i) := instModPi
  let P_all : Type (max u v) := ∀ i : Fin n, P_i i
  let _ : Module R P_all := Pi.module (Fin n) P_i R
  let _ : Module R (∀ i : Fin n, Mcomp i) := Pi.module (Fin n) (fun i ↦ Mcomp i) R
  let eM : (∀ i : Fin n, Mcomp i) ≃ₗ[R] M :=
    { toFun := fun x ↦ ∑ i : Fin n, (x i).val
      map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum]
      invFun := fun m i ↦ ⟨e i • m, ⟨m, rfl⟩⟩
      left_inv := fun x ↦ funext fun j ↦ Subtype.ext <| by
        change e j • ∑ i : Fin n, (x i).val = (x j).val
        rw [Finset.smul_sum, Finset.sum_eq_single j]
        · exact hMi_fix j (x j)
        · exact fun i _ hij ↦ hMi_ortho hij (x i)
        · exact fun hj ↦ absurd (Finset.mem_univ j) hj
      right_inv := fun m ↦ by change ∑ i, e i • m = m; rw [← Finset.sum_smul, he_sum, one_smul] }
  exact ⟨P_all, inferInstance, inferInstance,
    eM.toLinearMap ∘ₗ LinearMap.pi fun i ↦ fR i ∘ₗ LinearMap.proj i,
    (TauCeti.IsProjectiveCover.pi hfR).comp eM.surjective
      (by rw [eM.ker]; exact TauCeti.isSuperfluous_bot)⟩

private lemma exists_isProjectiveCover_of_ringEquiv_pi_local_isTNilpotent
    {R : Type u} [CommRing R] {n : ℕ} {S : Fin n → Type u} [∀ i, CommRing (S i)]
    [∀ i, IsLocalRing (S i)] (hS : ∀ i, (IsLocalRing.maximalIdeal (S i)).IsTNilpotent)
    (e : R ≃+* ∀ i, S i) (M : Type v) [AddCommGroup M] [Module R M] :
    ∃ (P : Type (max u v)) (_ : AddCommGroup P) (_ : Module R P) (f : P →ₗ[R] M),
      TauCeti.IsProjectiveCover f := by
  have : RingHomInvPair e.symm.toRingHom e.toRingHom :=
    ⟨RingHom.ext e.apply_symm_apply, RingHom.ext e.symm_apply_apply⟩
  have : RingHomInvPair e.toRingHom e.symm.toRingHom :=
    ⟨RingHom.ext e.symm_apply_apply, RingHom.ext e.apply_symm_apply⟩
  let instMS : Module (∀ i, S i) M := Module.compHom M e.symm.toRingHom
  obtain ⟨P, hAddP, hModP, f, hf⟩ :=
    @exists_isProjectiveCover_of_pi_local_isTNilpotent.{u, v} n S _ _ hS M _ instMS
  let _ : AddCommGroup P := hAddP; let _ : Module (∀ i, S i) P := hModP
  let instPR : Module R P := Module.compHom P e.toRingHom
  let eP : @LinearEquiv (∀ i, S i) R _ _ e.symm.toRingHom e.toRingHom _ _ P P _ _ hModP instPR :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun s p ↦ by change s • p = e (e.symm s) • p; rw [e.apply_symm_apply] }
  let eM : @LinearEquiv (∀ i, S i) R _ _ e.symm.toRingHom e.toRingHom _ _ M M _ _
      instMS inferInstance :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let fR : @LinearMap R R _ _ (RingHom.id R) P M _ _ instPR inferInstance :=
    { toFun := f, map_add' := map_add f
      map_smul' := fun r p ↦ by
        change f (e r • p) = r • f p; rw [f.map_smul]
        change e.symm (e r) • f p = r • f p; rw [e.symm_apply_apply] }
  exact ⟨P, hAddP, instPR, fR, TauCeti.IsProjectiveCover.of_semilinearEquiv eP eM (fun _ ↦ rfl) hf⟩

private lemma projective_of_flat_of_isProjectiveCover {R : Type u} [CommRing R]
    {P M : Type*} [AddCommGroup P] [Module R P] [AddCommGroup M] [Module R M]
    [Module.Flat R M] {f : P →ₗ[R] M} (hf : TauCeti.IsProjectiveCover f) :
    Module.Projective R M := by
  have : Module.Projective R P := hf.projective
  have hker_bot : LinearMap.ker f = ⊥ := eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot _).mpr <| by
    by_contra hx0
    obtain ⟨s, hs⟩ := Module.projective_def.mp hf.projective
    classical
    let S : Finset P := (s x).support
    let incl : (S →₀ R) →ₗ[R] P := Finsupp.linearCombination R fun q : S ↦ q.val
    let sx_S : S →₀ R := ∑ q ∈ S.attach, Finsupp.single q (s x q.val)
    have hincl_sx : incl sx_S = x := by
      simp only [incl, sx_S, map_sum, Finsupp.linearCombination_single]
      rw [Finset.sum_attach S (fun p ↦ s x p • p)]
      simpa [S, Finsupp.linearCombination_apply, Finsupp.sum] using hs x
    obtain ⟨k, a, y, hya, has⟩ := Module.Flat.exists_factorization_of_apply_eq_zero_of_free
      (show (f ∘ₗ incl) sx_S = 0 by rw [LinearMap.comp_apply, hincl_sx, hx])
    obtain ⟨u, hfu⟩ := Module.projective_lifting_property f y hf.surjective
    let ψ : (P →₀ R) →ₗ[R] P := Finsupp.linearCombination R fun q : P ↦
      if hq : q ∈ S then u (a (Finsupp.single ⟨q, hq⟩ 1)) else q
    have hfψ : f ∘ₗ ψ = f ∘ₗ Finsupp.linearCombination R id := by
      ext q; simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, ψ,
        Finsupp.linearCombination_single, one_smul, id_eq]
      split_ifs with hq
      · calc f (u (a (Finsupp.single ⟨q, hq⟩ 1))) = y (a (Finsupp.single ⟨q, hq⟩ 1)) :=
            LinearMap.congr_fun hfu _
          _ = (f ∘ₗ incl) (Finsupp.single ⟨q, hq⟩ 1) := (LinearMap.congr_fun hya _).symm
          _ = f q := by rw [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul]
      · rfl
    have hfφ : f ∘ₗ (ψ ∘ₗ s) = f := LinearMap.ext fun p ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply,
        show f (ψ (s p)) = f (Finsupp.linearCombination R id (s p)) from
          LinearMap.congr_fun hfψ (s p), hs p]
    have hφx : (ψ ∘ₗ s) x = 0 := by
      change ψ (s x) = 0; rw [← (s x).sum_single, Finsupp.sum, map_sum]
      calc ∑ q ∈ S, ψ (Finsupp.single q (s x q))
          = ∑ q ∈ S.attach, s x q.val • u (a (Finsupp.single q 1)) := by
            rw [← Finset.sum_attach S]; exact Finset.sum_congr rfl fun q _ ↦ by simp [ψ, q.property]
        _ = u (a sx_S) := by
            simp only [sx_S, map_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [← map_smul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
        _ = 0 := by rw [has, map_zero]
    exact hx0 ((hf.bijective_of_comp_eq hf hfφ).1 (hφx.trans (map_zero _).symm))
  exact Module.Projective.of_equiv' (LinearEquiv.ofBijective f
    ⟨LinearMap.ker_eq_bot.mp hker_bot, hf.surjective⟩)

private lemma dcc_principal_of_surjective {R S : Type*} [CommRing R] [CommRing S]
    {f : R →+* S} (hf : Function.Surjective f)
    (hdcc : ∀ a : ℕ → R, (∀ n, Ideal.span {a (n + 1)} ≤ Ideal.span {a n}) →
      ∃ N : ℕ, Ideal.span {a (N + 1)} = Ideal.span {a N})
    (b : ℕ → S) (hdesc : ∀ n, Ideal.span {b (n + 1)} ≤ Ideal.span {b n}) :
    ∃ N : ℕ, Ideal.span {b (N + 1)} = Ideal.span {b N} := by
  choose c hc using fun n ↦ Ideal.mem_span_singleton'.mp (hdesc n (Ideal.mem_span_singleton_self _))
  obtain ⟨b₀, hb₀⟩ := hf (b 0); choose cl hcl using fun n ↦ hf (c n)
  let a : ℕ → R := fun n ↦ (Finset.range n).prod cl * b₀
  have ha_map (n : ℕ) : f (a n) = b n := by
    induction n with
    | zero => simpa [a] using hb₀
    | succ n ih => rw [← hc n, ← ih]; simp only [a, Finset.prod_range_succ, map_mul, hcl]; ring
  obtain ⟨N, hN⟩ := hdcc a fun n ↦ Ideal.span_singleton_le_span_singleton.mpr
    ⟨cl n, by simp only [a, Finset.prod_range_succ]; ring⟩
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (hN ▸ Ideal.mem_span_singleton_self (a N))
  refine ⟨N, le_antisymm (hdesc N) (Ideal.span_singleton_le_span_singleton.mpr ⟨f r, ?_⟩)⟩
  have := congrArg f hr; rw [map_mul, ha_map N, ha_map (N + 1)] at this
  exact this.symm.trans (mul_comm _ _)

private lemma isUnit_ringEquiv_iff {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) {x : R} :
    IsUnit (e x) ↔ IsUnit x :=
  ⟨fun h ↦ by simpa using h.map e.symm.toRingHom, fun h ↦ h.map e.toRingHom⟩

private lemma dcc_principal_of_flat_pd1_projective {R : Type u} [CommRing R]
    (h : ∀ (a : ℕ → R),
      let F : ℕ ⥤ ModuleCat.{u} R :=
        CategoryTheory.Functor.ofSequence (fun n ↦ ModuleCat.ofHom (LinearMap.lsmul R R (a n)))
      Module.Projective R (Limits.colimit F : ModuleCat.{u} R))
    (a : ℕ → R) (hdesc : ∀ n, Ideal.span {a (n + 1)} ≤ Ideal.span {a n}) :
    ∃ N : ℕ, Ideal.span {a (N + 1)} = Ideal.span {a N} := by
  choose c hc using fun n ↦ Ideal.mem_span_singleton'.mp (hdesc n (Ideal.mem_span_singleton_self _))
  let F : ℕ ⥤ ModuleCat.{u} R :=
    CategoryTheory.Functor.ofSequence (fun n ↦ ModuleCat.ofHom (LinearMap.lsmul R R (c n)))
  let S := ModuleCat.telescopeShortComplex F (Limits.colimit.cocone F)
  have hS : S.ShortExact :=
    ModuleCat.shortExact_telescopeShortComplex F (Limits.colimit.isColimit F)
  have : Module.Projective R (Limits.colimit F : ModuleCat.{u} R) := h c
  have : Module.Projective R (Limits.colimit.cocone F).pt :=
    Module.Projective.of_equiv'
      (Limits.colimit.isoColimitCocone ⟨_, Limits.colimit.isColimit F⟩).toLinearEquiv
  let e₁ := eqToIso (ModuleCat.telescopeShortComplex_X₁ F (Limits.colimit.cocone F))
  let e₂ := eqToIso (ModuleCat.telescopeShortComplex_X₂ F (Limits.colimit.cocone F))
  let e₃ := eqToIso (ModuleCat.telescopeShortComplex_X₃ F (Limits.colimit.cocone F))
  have hg_surj : Function.Surjective (e₃.hom.hom ∘ₗ S.g.hom ∘ₗ e₂.inv.hom) :=
    (ConcreteCategory.bijective_of_isIso e₃.hom).2.comp
      (((ModuleCat.epi_iff_surjective S.g).mp hS.epi_g).comp
        (ConcreteCategory.bijective_of_isIso e₂.inv).2)
  obtain ⟨σ₀, hσ₀⟩ := Module.projective_lifting_property
    (e₃.hom.hom ∘ₗ S.g.hom ∘ₗ e₂.inv.hom) LinearMap.id hg_surj
  let σ : (DirectSum ℕ fun k ↦ F.obj k) →ₗ[R] (DirectSum ℕ fun k ↦ F.obj k) :=
    σ₀ ∘ₗ (e₃.hom.hom ∘ₗ S.g.hom ∘ₗ e₂.inv.hom)
  have hσ_idem : (e₃.hom.hom ∘ₗ S.g.hom ∘ₗ e₂.inv.hom) ∘ₗ σ =
      e₃.hom.hom ∘ₗ S.g.hom ∘ₗ e₂.inv.hom := by
    dsimp [σ]; rw [← LinearMap.comp_assoc, hσ₀, LinearMap.id_comp]
  let oneF (k : ℕ) : F.obj k := (1 : R)
  let e_n (n : ℕ) : DirectSum ℕ (fun k ↦ F.obj k) :=
    DirectSum.lof R ℕ (fun k ↦ F.obj k) n (oneF n)
  have hSf_eq : S.f = e₁.hom ≫ ModuleCat.ofHom (ModuleCat.telescopeDiff F) ≫ e₂.inv :=
    ModuleCat.telescopeShortComplex_f F (Limits.colimit.cocone F)
  have hdg_df (x : DirectSum ℕ fun k ↦ F.obj k) :
      S.g.hom (e₂.inv.hom (ModuleCat.telescopeDiff F x)) = 0 := by
    have hf : ModuleCat.ofHom (ModuleCat.telescopeDiff F) ≫ e₂.inv = e₁.inv ≫ S.f := by
      rw [hSf_eq, Iso.inv_hom_id_assoc]
    have hcomp : ModuleCat.ofHom (ModuleCat.telescopeDiff F) ≫ e₂.inv ≫ S.g = 0 := by
      rw [← Category.assoc, hf, Category.assoc, S.zero, Limits.comp_zero]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hcomp) x
  have hpre (n : ℕ) : ∃ v : DirectSum ℕ (fun k ↦ F.obj k),
      ModuleCat.telescopeDiff F v = e_n n - σ (e_n n) := by
    have hzero : S.g.hom (e₂.inv.hom (e_n n - σ (e_n n))) = 0 := by
      apply (ConcreteCategory.bijective_of_isIso e₃.hom).1
      rw [map_zero]; change (e₃.hom.hom ∘ₗ S.g.hom ∘ₗ e₂.inv.hom) (e_n n - σ (e_n n)) = 0
      rw [map_sub, sub_eq_zero]; exact (LinearMap.congr_fun hσ_idem (e_n n)).symm
    obtain ⟨y, hy⟩ :=
      (((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact) _).mp hzero
    refine ⟨e₁.hom.hom y, ?_⟩
    have hf : e₁.hom ≫ ModuleCat.ofHom (ModuleCat.telescopeDiff F) = S.f ≫ e₂.hom := by
      rw [hSf_eq, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    simpa using (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hf) y).trans
      (congrArg e₂.hom.hom hy)
  choose v hv using hpre
  have hprod_a (n : ℕ) : a n = (Finset.range n).prod c * a 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [← hc n, ih, Finset.prod_range_succ]; ring
  have hSf_en (n : ℕ) : ModuleCat.telescopeDiff F (e_n n) = e_n n - c n • e_n (n + 1) := by
    change ModuleCat.telescopeDiff F (DirectSum.lof R ℕ (fun k ↦ F.obj k) n (oneF n)) = _
    rw [ModuleCat.telescopeDiff_lof,
      show (F.map (homOfLE (n.le_add_right 1))).hom (oneF n) = c n • oneF (n + 1) by
        rw [CategoryTheory.Functor.ofSequence_map_homOfLE_succ]; rfl, map_smul]
  have hSg_prod (n : ℕ) : S.g.hom (e₂.inv.hom (e_n 0)) =
      (Finset.range n).prod c • S.g.hom (e₂.inv.hom (e_n n)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h0 := hdg_df (e_n n)
      rw [hSf_en, map_sub, map_smul, map_sub, map_smul, sub_eq_zero] at h0
      rw [ih, h0, smul_smul, Finset.prod_range_succ]
  have htele (n : ℕ) :
      ModuleCat.telescopeDiff F (∑ k ∈ Finset.range n, (Finset.range k).prod c • e_n k) =
        e_n 0 - (Finset.range n).prod c • e_n n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, map_add, ih, map_smul, hSf_en, smul_sub, smul_smul,
        Finset.prod_range_succ]; abel
  have hEq (n : ℕ) : v 0 - (Finset.range n).prod c • v n =
      ∑ k ∈ Finset.range n, (Finset.range k).prod c • e_n k := by
    apply ModuleCat.telescopeDiff_injective F
    rw [map_sub, map_smul, hv 0, hv n, htele n, smul_sub,
      show (Finset.range n).prod c • σ (e_n n) = σ (e_n 0) by
        dsimp only [σ, LinearMap.comp_apply]; rw [← map_smul, ← map_smul, ← hSg_prod n]]; abel
  classical
  let N : ℕ := (v 0).support.sup id + 1
  have hv0N : (v 0 : DirectSum ℕ (fun k ↦ F.obj k)) N = 0 := by
    by_contra hne
    have hle : N ≤ (v 0).support.sup id :=
      Finset.le_sup (f := id) (DFinsupp.mem_support_iff.mpr hne)
    omega
  let evalN : (DirectSum ℕ fun k ↦ F.obj k) →ₗ[R] R :=
    (LinearMap.id : F.obj N →ₗ[R] R) ∘ₗ DirectSum.component R ℕ _ N
  have hcoord := congrArg evalN (hEq (N + 1))
  have hlhs : evalN (v 0 - (Finset.range (N + 1)).prod c • v (N + 1)) =
      -((Finset.range (N + 1)).prod c * evalN (v (N + 1))) := by
    rw [map_sub, map_smul, smul_eq_mul, show evalN (v 0) = 0 from hv0N, zero_sub]
  have hrhs : evalN (∑ k ∈ Finset.range (N + 1), (Finset.range k).prod c • e_n k) =
      (Finset.range N).prod c := by
    rw [map_sum, Finset.sum_eq_single N]
    · rw [map_smul, smul_eq_mul, show evalN (e_n N) = 1 by
        change (DirectSum.lof R ℕ (fun k ↦ ↑(F.obj k)) N (oneF N)) N = (1 : R)
        rw [DirectSum.lof_eq_of, DirectSum.of_eq_same], mul_one]
    · intro k _ hkN
      rw [map_smul, smul_eq_mul, show evalN (e_n k) = 0 by
        change (DirectSum.lof R ℕ (fun k ↦ ↑(F.obj k)) k (oneF k)) N = (0 : R)
        rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hkN.symm], mul_zero]
    · exact fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self N)) hmem
  rw [hlhs, hrhs] at hcoord
  refine ⟨N, le_antisymm (hdesc N) (Ideal.span_singleton_le_span_singleton.mpr
    ⟨-(evalN (v (N + 1))), ?_⟩)⟩
  rw [hprod_a N, hprod_a (N + 1), ← hcoord]; ring

private lemma isLeftPerfect_of_dcc_principal_step {R : Type u} [CommRing R]
    (hdcc : ∀ a : ℕ → R, (∀ n, Ideal.span {a (n + 1)} ≤ Ideal.span {a n}) →
      ∃ N : ℕ, Ideal.span {a (N + 1)} = Ideal.span {a N}) :
    IsSemisimpleRing (R ⧸ Ideal.jacobson (⊥ : Ideal R)) ∧
      (Ideal.jacobson (⊥ : Ideal R)).IsTNilpotent := by
  have hJ : (Ideal.jacobson (⊥ : Ideal R)).IsTNilpotent := fun a ha ↦ by
    let p : ℕ → R := fun n ↦ (Finset.range n).prod a
    obtain ⟨N, hN⟩ := hdcc p fun n ↦ Ideal.span_singleton_le_span_singleton.mpr
      ⟨a n, by simp [p, Finset.prod_range_succ]⟩
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (hN ▸ Ideal.mem_span_singleton_self (p N))
    have hprod_eq : (1 - r * a N) * p N = 0 := by
      have : r * (p N * a N) = p N := by simpa [p, Finset.prod_range_succ] using hr
      calc (1 - r * a N) * p N = p N - r * (p N * a N) := by ring
        _ = 0 := by rw [this, sub_self]
    exact ⟨N, (by convert (Ring.mem_jacobson_iff.mp
      (Ideal.jacobson_bot (R := R) ▸ ha N)) (-r) using 1; ring :
        IsUnit (1 - r * a N)).mul_right_eq_zero.mp hprod_eq⟩
  let Rbar := R ⧸ Ideal.jacobson (⊥ : Ideal R)
  have hdcc_bar :=
    dcc_principal_of_surjective (Ideal.Quotient.mk_surjective (I := Ideal.jacobson ⊥)) hdcc
  have hJbar : Ring.jacobson Rbar = ⊥ := by
    let eqv : Rbar ≃+* R ⧸ Ring.jacobson R := Ideal.quotEquivOfEq (Ideal.jacobson_bot (R := R))
    refine eq_bot_iff.mpr fun x hx ↦ Ideal.mem_bot.mpr <| eqv.injective <| by
      have hx' : eqv x ∈ Ring.jacobson (R ⧸ Ring.jacobson R) :=
        Ring.mem_jacobson_iff.mpr fun y ↦ by
          have hu := Ring.mem_jacobson_iff.mp hx (eqv.symm y)
          rwa [← isUnit_ringEquiv_iff eqv, map_add, map_mul, map_one, eqv.apply_symm_apply] at hu
      rw [Ring.jacobson_quotient_jacobson R, Ideal.mem_bot] at hx'; rwa [map_zero]
  have hvnr (x : Rbar) : ∃ y : Rbar, x * x * y = x := by
    obtain ⟨N, hN⟩ := hdcc_bar (fun n ↦ x ^ (n + 1)) fun n ↦
      Ideal.span_singleton_le_span_singleton.mpr ⟨x, by simp [pow_succ]⟩
    obtain ⟨r, hr⟩ :=
      Ideal.mem_span_singleton'.mp (hN ▸ Ideal.mem_span_singleton_self (x ^ (N + 1)))
    have hkill : x ^ (N + 1) * (1 - x * r) = 0 := by
      calc x ^ (N + 1) * (1 - x * r) = x ^ (N + 1) - r * x ^ (N + 2) := by ring
        _ = 0 := by rw [hr, sub_self]
    have hmemJ : x * (1 - x * r) ∈ Ring.jacobson Rbar := Ring.mem_jacobson_iff.mpr fun z ↦ by
      rw [add_comm]; refine IsNilpotent.isUnit_one_add ⟨N + 1, ?_⟩
      rw [mul_pow, mul_pow, pow_succ (1 - x * r) N]
      calc x ^ (N + 1) * ((1 - x * r) ^ N * (1 - x * r)) * z ^ (N + 1)
          = (x ^ (N + 1) * (1 - x * r)) * ((1 - x * r) ^ N * z ^ (N + 1)) := by ring
        _ = 0 := by rw [hkill, zero_mul]
    rw [hJbar, Ideal.mem_bot] at hmemJ
    exact ⟨r, by calc x * x * r = x - x * (1 - x * r) := by ring
      _ = x := by rw [hmemJ, sub_zero]⟩
  have hidem_of_fg (I : Ideal Rbar) (hfg : I.FG) :
      ∃ e : Rbar, IsIdempotentElem e ∧ I = Ideal.span {e} := by
    obtain ⟨s, rfl⟩ := hfg; classical
    induction s using Finset.induction_on with
    | empty => exact ⟨0, IsIdempotentElem.zero, by simp⟩
    | @insert a s _ ih =>
      obtain ⟨e, he, hse⟩ := ih; obtain ⟨y, hy⟩ := hvnr a
      let f : Rbar := a * y
      have hf : IsIdempotentElem f := by
        change (a * y) * (a * y) = a * y; calc _ = (a * a * y) * y := by ring
          _ = a * y := by rw [hy]
      have hspan_a : Ideal.span ({a} : Set Rbar) = Ideal.span {f} := le_antisymm
        (Ideal.span_singleton_le_span_singleton.mpr ⟨a, by
          calc a = a * a * y := hy.symm
            _ = f * a := by dsimp [f]; ring⟩)
        (Ideal.span_singleton_le_span_singleton.mpr ⟨y, rfl⟩)
      let g : Rbar := e + f - e * f
      have hg : IsIdempotentElem g := by
        change g * g = g
        calc g * g = e * e + f * f + (e * e) * (f * f) + 2 * e * f - 2 * (e * e) * f -
              2 * e * (f * f) := by dsimp [g]; ring
          _ = g := by rw [he.eq, hf.eq]; dsimp [g]; ring
      refine ⟨g, hg, ?_⟩
      rw [Finset.coe_insert, Ideal.span_insert, hse]
      refine le_antisymm (sup_le ?_ ?_) ?_
      · rw [hspan_a, Ideal.span_singleton_le_span_singleton]
        exact ⟨f, by calc f = f * e + f * f - e * (f * f) := by rw [hf.eq]; ring
          _ = g * f := by dsimp [g]; ring⟩
      · exact Ideal.span_singleton_le_span_singleton.mpr
          ⟨e, by calc e = e * e + e * f - (e * e) * f := by rw [he.eq]; ring
            _ = g * e := by dsimp [g]; ring⟩
      · rw [Ideal.span_singleton_le_iff_mem]
        have hf_in : f ∈ Ideal.span {a} ⊔ Ideal.span {e} :=
          Ideal.mem_sup_left (hspan_a ▸ Ideal.mem_span_singleton_self f)
        have he_in : e ∈ Ideal.span {a} ⊔ Ideal.span {e} :=
          Ideal.mem_sup_right (Ideal.mem_span_singleton_self e)
        exact sub_mem (add_mem he_in hf_in) (Ideal.mul_mem_left _ e hf_in)
  have hfg_all (I : Ideal Rbar) : I.FG := by
    classical
    by_contra hnot
    have hnext : ∀ (e : Rbar), IsIdempotentElem e → e ∈ I →
        ∃ e' : Rbar, IsIdempotentElem e' ∧ e' ∈ I ∧
          Ideal.span {1 - e'} < Ideal.span {1 - e} := fun e he heI ↦ by
      obtain ⟨x, hxI, hxnot⟩ := exists_mem_notMem_of_lt <| lt_of_le_of_ne
        ((Ideal.span_singleton_le_iff_mem I).mpr heI) fun heq ↦
          hnot (heq ▸ Submodule.fg_span_singleton e)
      obtain ⟨e', he', he'span⟩ := hidem_of_fg (Ideal.span ({e, x} : Set Rbar)) ⟨{e, x}, by simp⟩
      have he'I : e' ∈ I := (he'span ▸ Ideal.span_le.mpr fun z hz ↦ by
        rcases Set.mem_insert_iff.mp hz with rfl | hz'
        · exact heI
        · exact Set.mem_singleton_iff.mp hz' ▸ hxI) (Ideal.mem_span_singleton_self e')
      have he_mul_e' : e * e' = e := by
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp
          ((he'span ▸ Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert e {x})))
            (Ideal.mem_span_singleton_self e))
        calc e * e' = r * (e' * e') := by rw [← mul_assoc, hr]
          _ = e := by rw [he'.eq, hr]
      have hcomp_le : Ideal.span {1 - e'} ≤ Ideal.span {1 - e} :=
        Ideal.span_singleton_le_span_singleton.mpr ⟨1 - e', by
          calc 1 - e' = 1 - e' - e + e * e' := by rw [he_mul_e']; ring
            _ = (1 - e) * (1 - e') := by ring⟩
      refine ⟨e', he', he'I, lt_of_le_of_ne hcomp_le fun heq ↦ ?_⟩
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (heq ▸ Ideal.mem_span_singleton_self (1 - e))
      have he'_mul : (1 - e) * e' = 0 := by
        calc (1 - e) * e' = r * (e' - e' * e') := by rw [← hr]; ring
          _ = 0 := by rw [he'.eq, sub_self, mul_zero]
      have he'_eq : e' = e := by
        calc e' = e * e' + (1 - e) * e' := by ring
          _ = e := by rw [he_mul_e', he'_mul, add_zero]
      exact hxnot (he'_eq ▸ (he'span ▸ Ideal.subset_span (Set.mem_insert_of_mem e rfl)))
    let seq : ℕ → {e : Rbar // IsIdempotentElem e ∧ e ∈ I} :=
      Nat.rec ⟨0, IsIdempotentElem.zero, I.zero_mem⟩ fun _ p ↦
        let h := hnext p.val p.property.1 p.property.2
        ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1⟩
    have hstrict (n : ℕ) : Ideal.span {1 - (seq (n + 1)).val} < Ideal.span {1 - (seq n).val} :=
      (hnext (seq n).val (seq n).property.1 (seq n).property.2).choose_spec.2.2
    obtain ⟨N, hN⟩ := hdcc_bar (fun n ↦ 1 - (seq n).val) fun n ↦ (hstrict n).le
    exact (hstrict N).ne hN
  have : ComplementedLattice (Ideal Rbar) := ⟨fun I ↦ by
    obtain ⟨e, he, rfl⟩ := hidem_of_fg I (hfg_all I)
    refine ⟨Ideal.span {1 - e}, disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨hx1, hx2⟩ ↦ ?_),
      codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ Submodule.mem_sup.mpr
        ⟨x * e, Ideal.mem_span_singleton'.mpr ⟨x, rfl⟩,
          x * (1 - e), Ideal.mem_span_singleton'.mpr ⟨x, rfl⟩, by ring⟩)⟩
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx1
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hx2
    rw [Submodule.mem_bot]; calc r * e = (r * e) * e := by rw [mul_assoc, he.eq]
      _ = s * (e - e * e) := by rw [← hs]; ring
      _ = 0 := by rw [he.eq, sub_self, mul_zero]⟩
  exact ⟨IsSemisimpleModule.mk, hJ⟩

private lemma exists_ringEquiv_pi_local_isTNilpotent_of_semisimple_isTNilpotent
    {R : Type u} [CommRing R]
    (hss : IsSemisimpleRing (R ⧸ Ideal.jacobson (⊥ : Ideal R)))
    (hJ : (Ideal.jacobson (⊥ : Ideal R)).IsTNilpotent) :
    ∃ (n : ℕ) (S : Fin n → Type u) (_ : ∀ i, CommRing (S i)) (_ : ∀ i, IsLocalRing (S i)),
      (∀ i, (IsLocalRing.maximalIdeal (S i)).IsTNilpotent) ∧ Nonempty (R ≃+* ∀ i, S i) := by
  have : TauCeti.IsSemiperfectRing R :=
    { isSemisimpleRing :=
        (Ideal.quotEquivOfEq (Ideal.jacobson_bot (R := R))).isSemisimpleRing_iff.mp hss
      exists_isIdempotentElem_eq := fun ē hē ↦ exists_isIdempotentElem_eq_of_ker_isNilpotent _
        (fun x hx ↦ hJ.isNil x <| by
          rwa [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem, ← Ideal.jacobson_bot] at hx)
        ē (Ideal.Quotient.mk_surjective ē) hē }
  obtain ⟨n, e, he, hloc⟩ :=
    TauCeti.IsSemiperfectRing.exists_completeOrthogonalIdempotents_isLocalRing_corner (A := R)
  let S (i : Fin n) : Type u := (he.idem i).Corner
  let _ : ∀ i, IsLocalRing (S i) := hloc
  have hS_tnil (i : Fin n) : (IsLocalRing.maximalIdeal (S i)).IsTNilpotent := by
    let φ : R →+* S i :=
      { toFun := (he.idem i).compress
        map_one' := Subtype.ext (by simp)
        map_mul' := fun x y ↦ Subtype.ext (by
          rw [IsIdempotentElem.Corner.val_mul, IsIdempotentElem.val_compress,
            IsIdempotentElem.val_compress, IsIdempotentElem.val_compress]
          calc e i * (x * y) * e i = (e i * e i) * x * y * (e i * e i) := by
                rw [(he.idem i).eq]; ring
            _ = (e i * x * e i) * (e i * y * e i) := by ring)
        map_zero' := (he.idem i).compress_zero, map_add' := (he.idem i).compress_add }
    have hφ_surj : Function.Surjective φ := fun x ↦ ⟨x.val, (he.idem i).compress_val x⟩
    refine (hJ.map hφ_surj).of_le fun x hx ↦ (Ideal.mem_map_iff_of_surjective φ hφ_surj).mpr
      ⟨x.val, ?_, (he.idem i).compress_val x⟩
    rw [Ideal.jacobson_bot, Ring.mem_jacobson_iff]
    intro y; rw [← isUnit_ringEquiv_iff he.ringEquivOfComm, Pi.isUnit_iff]; intro j
    rw [show he.ringEquivOfComm (x.val * y + 1) j = (he.idem j).compress (x.val * y + 1) from
      Subtype.ext (IsIdempotentElem.val_compress _ _).symm]
    by_cases hji : j = i
    · subst hji
      have hcomp : (he.idem j).compress (x.val * y + 1) = x * φ y + 1 := Subtype.ext <| by
        change ((he.idem j).compress (x.val * y + 1)).val = (x * φ y + 1).val
        rw [IsIdempotentElem.val_compress, IsIdempotentElem.Corner.val_add,
          IsIdempotentElem.Corner.val_mul, IsIdempotentElem.Corner.val_one]
        change e j * (x.val * y + 1) * e j = x.val * ((he.idem j).compress y).val + e j
        rw [IsIdempotentElem.val_compress]
        calc e j * (x.val * y + 1) * e j = (e j * x.val) * y * e j + e j * e j := by ring
          _ = (x.val * e j) * y * e j + e j := by
                rw [(he.idem j).mul_corner_val, (he.idem j).corner_val_mul, (he.idem j).eq]
          _ = x.val * (e j * y * e j) + e j := by ring
      rw [hcomp]; exact Ring.mem_jacobson_iff.mp
        (Ideal.jacobson_bot (R := S j) ▸ IsLocalRing.maximalIdeal_le_jacobson ⊥ hx) (φ y)
    · rw [show (he.idem j).compress (x.val * y + 1) = 1 from Subtype.ext <| by
        rw [IsIdempotentElem.val_compress, IsIdempotentElem.Corner.val_one]
        calc e j * (x.val * y + 1) * e j = ((e j * e i) * x.val) * y * e j + e j * e j := by
              rw [mul_assoc (e j) (e i), (he.idem i).mul_corner_val x]; ring
          _ = e j := by rw [he.ortho hji, zero_mul, zero_mul, zero_mul, zero_add, (he.idem j).eq]]
      exact isUnit_one
  exact ⟨n, S, fun _ ↦ inferInstance, hloc, hS_tnil, ⟨he.ringEquivOfComm⟩⟩

private lemma projective_of_hasProjectiveDimensionLE_one_of_ringEquiv_pi_local
    {R : Type u} [CommRing R] [Small.{v} R] {n : ℕ} {S : Fin n → Type u}
    [∀ i, CommRing (S i)] [∀ i, IsLocalRing (S i)]
    (hS : ∀ i, (IsLocalRing.maximalIdeal (S i)).IsTNilpotent)
    (e : R ≃+* ∀ i, S i) (M : Type v) [AddCommGroup M] [Module R M]
    (hpd1 : HasProjectiveDimensionLE (ModuleCat.of R M) 1) :
    Module.Projective R M := by
  classical
  let Mu := ULift.{u} M
  have hpd1_u : HasProjectiveDimensionLE (ModuleCat.of R Mu) 1 :=
    ModuleCat.hasProjectiveDimensionLE_of_linearEquiv (M := ModuleCat.of R M)
      (N := ModuleCat.of R Mu) ULift.moduleEquiv.symm 1
  obtain ⟨P, _, _, f, hf⟩ := exists_isProjectiveCover_of_ringEquiv_pi_local_isTNilpotent hS e Mu
  have hprojP : Module.Projective R P := hf.projective
  have hprojK : Module.Projective R (LinearMap.ker f) :=
    (IsProjective.iff_projective (LinearMap.ker f)).mpr
      (projective_iff_hasProjectiveDimensionLT_one.mpr
        ((f.hasProjectiveDimensionLE_succ_iff_ker hf.surjective 0).mp hpd1_u))
  have hmemJ_iff (r : R) : r ∈ Ring.jacobson R ↔ ∀ i, e r i ∈ IsLocalRing.maximalIdeal (S i) := by
    rw [Ring.mem_jacobson_iff]
    refine ⟨fun hr i ↦ ?_, fun hr y ↦ ?_⟩
    · by_contra hnot
      have hu : IsUnit (e r i) := IsLocalRing.notMem_maximalIdeal.mp hnot
      have hi := (Pi.isUnit_iff.mp ((isUnit_ringEquiv_iff e).mpr
        (hr (e.symm (Pi.single i (-(↑hu.unit⁻¹ : S i))))))) i
      simp only [map_add, map_mul, map_one, e.apply_symm_apply, Pi.add_apply, Pi.mul_apply,
        Pi.one_apply, Pi.single_eq_same, mul_neg, IsUnit.mul_val_inv hu, neg_add_cancel] at hi
      exact not_isUnit_zero hi
    · rw [← isUnit_ringEquiv_iff e, Pi.isUnit_iff]; intro i
      simpa [map_add, map_mul, map_one] using Ring.mem_jacobson_iff.mp
        (Ideal.jacobson_bot (R := S i) ▸ IsLocalRing.maximalIdeal_le_jacobson ⊥ (hr i)) (e y i)
  have hJbar_ss : IsSemisimpleRing (R ⧸ Ring.jacobson R) := by
    let φ : R →+* ∀ i, S i ⧸ IsLocalRing.maximalIdeal (S i) :=
      RingHom.pi fun i ↦ (Ideal.Quotient.mk _).comp ((Pi.evalRingHom S i).comp e.toRingHom)
    have hsurj : Function.Surjective φ := fun y ↦ by
      choose s hs using fun i ↦ Ideal.Quotient.mk_surjective (y i)
      exact ⟨e.symm s, funext fun i ↦ by simp [φ, e.apply_symm_apply, hs i]⟩
    have hker_eq : RingHom.ker φ = Ring.jacobson R := by
      ext r; simp only [RingHom.mem_ker, funext_iff, φ, RingHom.pi_apply, RingHom.comp_apply,
        Pi.evalRingHom_apply, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem, hmemJ_iff]; rfl
    have (i : Fin n) : IsSemisimpleRing (S i ⧸ IsLocalRing.maximalIdeal (S i)) := by
      let _ : Field (S i ⧸ IsLocalRing.maximalIdeal (S i)) := Ideal.Quotient.field _; infer_instance
    exact ((Ideal.quotEquivOfEq hker_eq.symm).trans
      (RingHom.quotientKerEquivOfSurjective hsurj)).symm.isSemisimpleRing
  have hker_le_J : LinearMap.ker f ≤ Ring.jacobson R • (⊤ : Submodule R P) := by
    have := TauCeti.isSemisimpleModule_quotient_smul_top R (Ring.jacobson R) P
    refine le_trans hf.isSuperfluous_ker.le_jacobson fun x hx ↦ ?_
    have hmap := Module.map_jacobson_le (Ring.jacobson R • (⊤ : Submodule R P)).mkQ
    rw [IsSemisimpleModule.jacobson_eq_bot R (P ⧸ Ring.jacobson R • (⊤ : Submodule R P)),
      le_bot_iff] at hmap
    exact (Submodule.Quotient.mk_eq_zero _).mp <|
      (Submodule.mem_bot _).mp (hmap ▸ Submodule.mem_map_of_mem hx)
  choose t ht0 htann using fun i ↦ (hS i).exists_annihilator_ne_zero (M := S i)
  let tR : R := e.symm t
  have htR_ann (r : R) (hr : r ∈ Ring.jacobson R) : tR * r = 0 := e.injective <| by
    rw [map_mul, map_zero]; ext i; simp only [tR, e.apply_symm_apply, Pi.mul_apply, Pi.zero_apply]
    rw [mul_comm]; exact htann i (e r i) ((hmemJ_iff r).mp hr i)
  have htR_ker (k : LinearMap.ker f) : tR • k = 0 := Subtype.ext <| by
    have hle : Ring.jacobson R • (⊤ : Submodule R P) ≤ LinearMap.ker (LinearMap.lsmul R P tR) :=
      Submodule.smul_le.mpr fun r hr p _ ↦ by
        rw [LinearMap.mem_ker, LinearMap.lsmul_apply, ← mul_smul, htR_ann r hr, zero_smul]
    exact LinearMap.mem_ker.mp (hle (hker_le_J k.property))
  have hmem_J_of_kill (r : R) (hr : tR * r = 0) : r ∈ Ring.jacobson R :=
    (hmemJ_iff r).mpr fun i ↦ by
      by_contra hnot
      have hkill : e r i * t i = 0 := by
        rw [mul_comm]; simpa [tR, e.apply_symm_apply] using congrArg (fun z ↦ e z i) hr
      exact ht0 i ((IsLocalRing.notMem_maximalIdeal.mp hnot).mul_right_eq_zero.mp hkill)
  obtain ⟨s, hs⟩ := Module.projective_def.mp hprojK
  have hK_eq : Ring.jacobson R • (⊤ : Submodule R (LinearMap.ker f)) = ⊤ :=
    eq_top_iff.mpr fun k _ ↦ by
      rw [← show ∑ q ∈ (s k).support, (s k q) • q = k by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hs k]
      refine Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem_smul (hmem_J_of_kill (s k q) ?_)
        Submodule.mem_top
      have h0 : tR • s k = 0 := by rw [← map_smul, htR_ker k, map_zero]
      simpa [smul_apply, smul_eq_mul] using congrArg (fun g : LinearMap.ker f →₀ R ↦ g q) h0
  have hJ_tnil : (Ring.jacobson R).IsTNilpotent := fun a ha ↦ by
    choose N hN using fun i ↦ (hS i) (fun k ↦ e (a k) i) fun k ↦ (hmemJ_iff (a k)).mp (ha k) i
    refine ⟨Finset.univ.sup N, e.injective ?_⟩
    rw [map_prod, map_zero]; ext i; rw [Finset.prod_apply, Pi.zero_apply]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := N) (Finset.mem_univ i))
    rw [hd, Finset.prod_range_add, hN i, zero_mul]
  have hsubK : Subsingleton (LinearMap.ker f) := hJ_tnil.nakayama hK_eq
  have hker_bot : LinearMap.ker f = ⊥ := eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot _).mpr <|
    congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : LinearMap.ker f) 0)
  have hprojMu : Module.Projective R Mu := Module.Projective.of_equiv'
    (LinearEquiv.ofBijective f ⟨LinearMap.ker_eq_bot.mp hker_bot, hf.surjective⟩)
  exact Module.Projective.of_equiv' (ULift.moduleEquiv (R := R) (M := M))

/-- **Bass's Theorem P for commutative rings (`TFAE`)**: for a commutative ring `R : Type u`, the
following six conditions are equivalent:
1. `R` is left perfect (`Ring.IsLeftPerfect R`);
2. every flat `R`-module in `Type u` is projective;
3. every `R`-module `M : Type u` with `HasProjectiveDimensionLE (ModuleCat.of R M) 1` is
   projective;
4. `R` satisfies DCC on principal ideals;
5. `R ⧸ Ideal.jacobson ⊥` is a semisimple ring and `Ideal.jacobson ⊥` is T-nilpotent;
6. `R` is ring-isomorphic to a finite product of local rings with T-nilpotent maximal ideals. -/
theorem isLeftPerfect_tfae (R : Type u) [CommRing R] :
    List.TFAE [
      IsLeftPerfect R,
      ∀ (M : Type u) [AddCommGroup M] [Module R M], Module.Flat R M → Module.Projective R M,
      ∀ (M : Type u) [AddCommGroup M] [Module R M],
        HasProjectiveDimensionLE (ModuleCat.of R M) 1 → Module.Projective R M,
      ∀ a : ℕ → R, (∀ n, Ideal.span {a (n + 1)} ≤ Ideal.span {a n}) →
        ∃ N : ℕ, Ideal.span {a (N + 1)} = Ideal.span {a N},
      IsSemisimpleRing (R ⧸ Ideal.jacobson (⊥ : Ideal R)) ∧
        (Ideal.jacobson (⊥ : Ideal R)).IsTNilpotent,
      ∃ (n : ℕ) (S : Fin n → Type u) (_ : ∀ i, CommRing (S i)) (_ : ∀ i, IsLocalRing (S i)),
        (∀ i, (IsLocalRing.maximalIdeal (S i)).IsTNilpotent) ∧
          Nonempty (R ≃+* ∀ i, S i)] := by
  tfae_have 1 → 2 := fun h M _ _ _ ↦ by
    obtain ⟨_, _, _, _, hf⟩ := h.exists_isProjectiveCover M
    exact projective_of_flat_of_isProjectiveCover hf
  tfae_have 2 → 4 := fun h ↦ dcc_principal_of_flat_pd1_projective fun a ↦ by
    let F : ℕ ⥤ ModuleCat.{u} R :=
      CategoryTheory.Functor.ofSequence (fun n ↦ ModuleCat.ofHom (LinearMap.lsmul R R (a n)))
    let F' : ULift.{u, 0} ℕ ⥤ ModuleCat.{u} R :=
      { obj := fun j ↦ F.obj j.down, map := fun f ↦ F.map (homOfLE f.down.down)
        map_id := fun j ↦ F.map_id j.down, map_comp := fun _ _ ↦ F.map_comp _ _ }
    have (j : ULift.{u, 0} ℕ) : Module.Flat R (F'.obj j) := inferInstanceAs (Module.Flat R R)
    let c : Limits.Cocone F' :=
      { pt := Limits.colimit F
        ι := { app := fun j ↦ Limits.colimit.ι F j.down
               naturality := fun _ _ _ ↦ by dsimp [F']; rw [Limits.colimit.w, Category.comp_id] } }
    let descCocone (s : Limits.Cocone F') : Limits.Cocone F :=
      { pt := s.pt
        ι := { app := fun n ↦ s.ι.app ⟨n⟩
               naturality := fun {m n} f ↦ by
                 have hnat := s.ι.naturality (⟨PLift.up f.le⟩ : (⟨m⟩ : ULift.{u, 0} ℕ) ⟶ ⟨n⟩)
                 dsimp [F'] at hnat; rw [Subsingleton.elim f (homOfLE f.le)]; simpa using hnat } }
    exact h _ (Module.Flat.of_isColimit (c := c)
      { desc := fun s ↦ Limits.colimit.desc F (descCocone s)
        fac := fun s j ↦ Limits.colimit.ι_desc (descCocone s) j.down
        uniq := fun s m hm ↦ Limits.colimit.hom_ext fun n ↦
          (hm ⟨n⟩).trans (Limits.colimit.ι_desc (descCocone s) n).symm })
  tfae_have 3 → 4 := fun h ↦ dcc_principal_of_flat_pd1_projective fun a ↦
    let F : ℕ ⥤ ModuleCat.{u} R :=
      CategoryTheory.Functor.ofSequence (fun n ↦ ModuleCat.ofHom (LinearMap.lsmul R R (a n)))
    h _ (ModuleCat.hasProjectiveDimensionLT_succ_of_isColimit F (Limits.colimit.isColimit F) 1
      fun _ ↦ projective_iff_hasProjectiveDimensionLT_one.mp
        (inferInstanceAs (Projective (ModuleCat.of R R))))
  tfae_have 4 → 5 := isLeftPerfect_of_dcc_principal_step
  tfae_have 5 → 6 := fun ⟨hss, hJ⟩ ↦
    exists_ringEquiv_pi_local_isTNilpotent_of_semisimple_isTNilpotent hss hJ
  tfae_have 6 → 1 := fun ⟨_, _, _, _, hS, ⟨e⟩⟩ ↦
    ⟨fun M _ _ ↦ exists_isProjectiveCover_of_ringEquiv_pi_local_isTNilpotent hS e M⟩
  tfae_have 6 → 3 := fun ⟨_, _, _, _, hS, ⟨e⟩⟩ M _ _ hpd1 ↦
    projective_of_hasProjectiveDimensionLE_one_of_ringEquiv_pi_local hS e M hpd1
  tfae_finish

/-- Over a commutative left perfect ring `R : Type u`, **every** flat `R`-module in **any**
universe `Type v` is projective. -/
theorem IsLeftPerfect.projective_of_flat {R : Type u} [CommRing R] [IsLeftPerfect R]
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Flat R M] : Module.Projective R M := by
  obtain ⟨_, _, _, _, hS, ⟨e⟩⟩ := ((isLeftPerfect_tfae R).out 1 6).mp ‹IsLeftPerfect R›
  obtain ⟨_, _, _, _, hf⟩ := exists_isProjectiveCover_of_ringEquiv_pi_local_isTNilpotent hS e M
  exact projective_of_flat_of_isProjectiveCover hf

/-- Over a commutative left perfect ring `R : Type u`, **every** `R`-module `M : Type v` (in any
universe `v` with `[Small.{v} R]`) of finite projective dimension is projective. -/
theorem IsLeftPerfect.projective_of_hasProjectiveDimensionLE {R : Type u} [CommRing R]
    [IsLeftPerfect R] [Small.{v} R] (M : Type v) [AddCommGroup M] [Module R M]
    (d : ℕ) [HasProjectiveDimensionLE (ModuleCat.of R M) d] : Module.Projective R M := by
  obtain ⟨_, _, _, _, hS, ⟨e⟩⟩ := ((isLeftPerfect_tfae R).out 1 6).mp ‹IsLeftPerfect R›
  induction d generalizing M with
  | zero =>
    exact (IsProjective.iff_projective M).mpr
      (projective_iff_hasProjectiveDimensionLT_one.mpr inferInstance)
  | succ d ih =>
    let eR : Shrink.{v} R ≃ₗ[R] R := Shrink.linearEquiv R R
    let π : (M →₀ Shrink.{v} R) →ₗ[R] M :=
      Finsupp.linearCombination R id ∘ₗ Finsupp.mapRange.linearMap eR.toLinearMap
    have hprojP : Module.Projective R (M →₀ Shrink.{v} R) :=
      Module.Projective.of_equiv' (Finsupp.mapRange.linearEquiv eR).symm
    have hπ : Function.Surjective π := fun m ↦ ⟨Finsupp.single m (eR.symm 1), by simp [π]⟩
    have := (π.hasProjectiveDimensionLE_succ_iff_ker hπ d).mp inferInstance
    have := ih (LinearMap.ker π)
    have hker_pd0 : HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.ker π)) 0 :=
      projective_iff_hasProjectiveDimensionLT_one.mp
        ((IsProjective.iff_projective (LinearMap.ker π)).mp inferInstance)
    exact projective_of_hasProjectiveDimensionLE_one_of_ringEquiv_pi_local hS e M
      ((π.hasProjectiveDimensionLE_succ_iff_ker hπ 0).mpr hker_pd0)

/-- A binary product of commutative left perfect rings is left perfect. -/
theorem IsLeftPerfect.prod {R S : Type u} [CommRing R] [CommRing S]
    [IsLeftPerfect R] [IsLeftPerfect S] : IsLeftPerfect (R × S) := by
  have hR := ((isLeftPerfect_tfae R).out 1 4).mp ‹IsLeftPerfect R›
  have hS := ((isLeftPerfect_tfae S).out 1 4).mp ‹IsLeftPerfect S›
  refine ((isLeftPerfect_tfae (R × S)).out 1 4).mpr fun a hdesc ↦ ?_
  by_contra hno; push Not at hno
  have h1 (n : ℕ) : Ideal.span {(a (n + 1)).1} ≤ Ideal.span {(a n).1} := by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hdesc n (Ideal.mem_span_singleton_self _))
    exact Ideal.span_singleton_le_span_singleton.mpr
      ⟨c.1, (congrArg Prod.fst hc).symm.trans (mul_comm _ _)⟩
  have h2 (n : ℕ) : Ideal.span {(a (n + 1)).2} ≤ Ideal.span {(a n).2} := by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hdesc n (Ideal.mem_span_singleton_self _))
    exact Ideal.span_singleton_le_span_singleton.mpr
      ⟨c.2, (congrArg Prod.snd hc).symm.trans (mul_comm _ _)⟩
  have hstrict (n : ℕ) :
      Ideal.span {(a (n + 1)).1} < Ideal.span {(a n).1} ∨
      Ideal.span {(a (n + 1)).2} < Ideal.span {(a n).2} := by
    by_contra hneither; rw [not_or] at hneither
    have he1 : Ideal.span {(a (n + 1)).1} = Ideal.span {(a n).1} := by
      by_contra hne; exact hneither.1 (lt_of_le_of_ne (h1 n) hne)
    have he2 : Ideal.span {(a (n + 1)).2} = Ideal.span {(a n).2} := by
      by_contra hne; exact hneither.2 (lt_of_le_of_ne (h2 n) hne)
    obtain ⟨r₁, hr₁⟩ := Ideal.mem_span_singleton'.mp (he1 ▸ Ideal.mem_span_singleton_self (a n).1)
    obtain ⟨r₂, hr₂⟩ := Ideal.mem_span_singleton'.mp (he2 ▸ Ideal.mem_span_singleton_self (a n).2)
    exact hno n (le_antisymm (hdesc n) (Ideal.span_singleton_le_span_singleton.mpr ⟨(r₁, r₂),
      Prod.ext (hr₁.symm.trans (mul_comm _ _)) (hr₂.symm.trans (mul_comm _ _))⟩))
  by_cases hinf1 : ∀ M : ℕ, ∃ k ≥ M, Ideal.span {(a (k + 1)).1} < Ideal.span {(a k).1}
  · let seq : ℕ → ℕ := Nat.rec (hinf1 0).choose fun _ prev ↦ (hinf1 (prev + 1)).choose
    have hmono (n : ℕ) : seq n + 1 ≤ seq (n + 1) := (hinf1 (seq n + 1)).choose_spec.1
    have hle_prod : Antitone fun n ↦ Ideal.span {(a n).1} := antitone_nat_of_succ_le h1
    have hlt_seq (n : ℕ) : Ideal.span {(a (seq (n + 1))).1} < Ideal.span {(a (seq n)).1} :=
      lt_of_le_of_lt (hle_prod (hmono n)) <| by
        cases n with
        | zero => exact (hinf1 0).choose_spec.2
        | succ n => exact (hinf1 (seq n + 1)).choose_spec.2
    obtain ⟨N, hN⟩ := hR (fun n ↦ (a (seq n)).1) fun n ↦ (hlt_seq n).le
    exact (hlt_seq N).ne hN
  · push Not at hinf1; obtain ⟨M, hM⟩ := hinf1
    have hlt2 (n : ℕ) : Ideal.span {(a (M + n + 1)).2} < Ideal.span {(a (M + n)).2} :=
      (hstrict (M + n)).resolve_left (hM (M + n) (Nat.le_add_right M n))
    obtain ⟨N, hN⟩ := hS (fun n ↦ (a (M + n)).2) fun n ↦ (hlt2 n).le
    exact (hlt2 N).ne hN

/-- Every surjective homomorphic image of a commutative left perfect ring is left perfect. -/
theorem IsLeftPerfect.of_surjective {R S : Type u} [CommRing R] [CommRing S]
    [IsLeftPerfect R] {f : R →+* S} (hf : Function.Surjective f) : IsLeftPerfect S :=
  ((isLeftPerfect_tfae S).out 1 4).mpr <|
    dcc_principal_of_surjective hf (((isLeftPerfect_tfae R).out 1 4).mp ‹IsLeftPerfect R›)

/-- **Lifting perfectness across a nilpotent ideal**: if `I : Ideal R` is nilpotent and `R ⧸ I` is
left perfect, then `R` is left perfect. -/
theorem IsLeftPerfect.of_isNilpotent_ker {R : Type u} [CommRing R] {I : Ideal R}
    (hI : IsNilpotent I) [IsLeftPerfect (R ⧸ I)] : IsLeftPerfect R := by
  obtain ⟨hssQ, hJQ⟩ := ((isLeftPerfect_tfae (R ⧸ I)).out 1 5).mp ‹IsLeftPerfect (R ⧸ I)›
  have hI_tnil : I.IsTNilpotent := Ideal.IsTNilpotent.of_isNilpotent hI
  let πI : R →+* R ⧸ I := Ideal.Quotient.mk I
  have hcomap : Ideal.comap πI (Ideal.jacobson (⊥ : Ideal (R ⧸ I))) = Ideal.jacobson ⊥ := by
    rw [Ideal.comap_jacobson_of_surjective Ideal.Quotient.mk_surjective,
      show Ideal.comap πI ⊥ = I by ext r; simp [πI, Ideal.Quotient.eq_zero_iff_mem]]
    refine le_antisymm ?_ (Ideal.jacobson_mono bot_le)
    rw [← Ideal.jacobson_idem (I := (⊥ : Ideal R))]; exact Ideal.jacobson_mono hI_tnil.le_jacobson
  let φ : R →+* (R ⧸ I) ⧸ Ideal.jacobson (⊥ : Ideal (R ⧸ I)) := (Ideal.Quotient.mk _).comp πI
  have hφ_ker : RingHom.ker φ = Ideal.jacobson (⊥ : Ideal R) := by
    ext r; simp only [RingHom.mem_ker, φ, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    rw [← hcomap, Ideal.mem_comap]
  refine ((isLeftPerfect_tfae R).out 1 5).mpr ?_
  exact ⟨((Ideal.quotEquivOfEq hφ_ker.symm).trans (RingHom.quotientKerEquivOfSurjective
    (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective))).symm.isSemisimpleRing,
    Ideal.isTNilpotent_of_quotient hI_tnil (hJQ.of_le (Ideal.map_le_iff_le_comap.mpr hcomap.ge))⟩

end BassTheoremP

end Ring

/-! ### 4. Non-vacuity witnesses -/

section NonVacuity

/-- The maximal ideal of the local ring `ZMod (2 ^ 2)` (`ZMod 4`) is T-nilpotent (indeed
nilpotent of square zero). -/
theorem Ideal.isTNilpotent_maximalIdeal_zmod_four :
    (IsLocalRing.maximalIdeal (ZMod (2 ^ 2))).IsTNilpotent := by
  refine Ideal.IsTNilpotent.of_isNilpotent ⟨2, eq_bot_iff.mpr fun x hx ↦ Ideal.mem_bot.mpr ?_⟩
  have hle : IsLocalRing.maximalIdeal (ZMod (2 ^ 2)) ≤ Ideal.span {(2 : ZMod (2 ^ 2))} := by
    intro y hy
    have hnot : ¬ IsUnit y := (IsLocalRing.mem_maximalIdeal y).mp hy
    fin_cases y
    · exact Ideal.zero_mem _
    · exact absurd isUnit_one hnot
    · exact Ideal.mem_span_singleton_self _
    · exact absurd (show IsUnit (3 : ZMod (2 ^ 2)) from ⟨⟨3, 3, by decide, by decide⟩, rfl⟩) hnot
  have hsq : Ideal.span {(2 : ZMod (2 ^ 2))} ^ 2 = ⊥ := by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot]; decide
  exact Ideal.mem_bot.mp (hsq ▸ Ideal.pow_right_mono hle 2 hx)

/-- `ZMod 4` is a commutative left perfect ring. -/
theorem Ring.isLeftPerfect_zmod_four : Ring.IsLeftPerfect (ZMod 4) :=
  let _ : IsLocalRing (ZMod 4) := inferInstanceAs (IsLocalRing (ZMod (2 ^ 2)))
  Ring.IsLeftPerfect.of_isLocalRing_of_isTNilpotent Ideal.isTNilpotent_maximalIdeal_zmod_four

/-- `ℤ` is not left perfect (the descending chain `(2^n)ℤ` never stabilizes). -/
theorem Ring.not_isLeftPerfect_int_of_perfect : ¬ Ring.IsLeftPerfect ℤ := fun h ↦ by
  have hdcc := ((Ring.isLeftPerfect_tfae ℤ).out 1 4).mp h
  obtain ⟨N, hN⟩ := hdcc (fun n ↦ (2 : ℤ) ^ n) fun n ↦
    Ideal.span_singleton_le_span_singleton.mpr ⟨2, by rw [pow_succ]⟩
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (hN ▸ Ideal.mem_span_singleton_self ((2 : ℤ) ^ N))
  have hpow : (2 : ℤ) ^ N ≠ 0 := pow_ne_zero N (by decide)
  have hr2 : r * 2 = 1 := mul_right_cancel₀ hpow <| by
    calc (r * 2) * 2 ^ N = r * 2 ^ (N + 1) := by rw [pow_succ', mul_assoc]
      _ = 1 * 2 ^ N := by rw [hr, one_mul]
  omega

end NonVacuity
