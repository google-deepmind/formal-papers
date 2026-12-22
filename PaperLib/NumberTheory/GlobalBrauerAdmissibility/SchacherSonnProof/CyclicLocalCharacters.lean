module

public import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic
public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.Permanence
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.RingTheory.Frobenius
public import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Transport
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

import PaperLib.NumberTheory.GlobalBrauerAdmissibility.CyclicRealization
import Mathlib.Data.ZMod.Aut
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.ZMod.UnitsCyclic
import TauCeti.GroupTheory.SpecificGroups.Affine.Basic
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.Cyclotomic.Adjoin
import TauCeti.NumberTheory.NumberField.Cyclotomic.Compositum
import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius.Coset
import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius.Subfield
import TauCeti.NumberTheory.NumberField.Cyclotomic.MaximalRealSubfield
import TauCeti.NumberTheory.NumberField.Cyclotomic.RamifiedPrimes
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Split-Metacyclic Covers, Cyclic Subfields, Chebotarev Primes, and Local Tame Characters

This module develops four arithmetic and group-theoretic building blocks for J. Sonn's rational
solvable admissibility theorem (*$\mathbb{Q}$-admissibility of solvable groups*, Journal of Algebra
**84** (1983), 411–419):

1. **Split-metacyclic covers of finite metacyclic `p`-groups**:
   `exists_surjective_splitMetacyclicGroup_of_isPGroup_isMetacyclic` (and its `2`-group wrapper
   `exists_surjective_splitMetacyclicGroup_two`) realizes every finite metacyclic `p`-group `P` as
   a surjective homomorphic image of `SplitMetacyclicGroup (p ^ m) (p ^ (m + n)) u hu`.
2. **Unramified totally real cyclic prime-power realizations over `ℚ`**:
   `exists_cyclic_primePow_subfield_unramified` cuts out a totally real Brauer-admissible cyclic
   subfield `L/ℚ` of degree `p ^ k` unramified at any prescribed finite set `B` of primes inside
   `ℚ(ζ_q)` for a prime `q ≡ 1 (mod 2 * p ^ k)` outside `B`.
3. **Chebotarev prime sequences with prescribed Frobenius and cyclotomic congruences**:
   `ratPrimePlace` (with `primesEquiv_ratPrimePlace`, `absNorm_ratPrimePlace`, and
   `liesOver_span_iff_liesOver_ratPrimePlace`) gives the transparent rational height-one prime for
   a prime `p`, and `exists_chebotarev_prime_seq_of_unramified` constructs strictly increasing
   sequences of primes `q n` avoiding `B` and `S`, unramified in `K`, satisfying
   `(q n : ZMod M) = u`, and admitting a prime `w` of `𝓞 K` above `ratPrimePlace (q n) (hq n)` with
   arithmetic Frobenius `σ₀`.
4. **Local tame characters on completion unit groups and Frobenius equivariance**:
   `adicCompletionIntegersUnitsToResidueUnits` reduces local integral units modulo the maximal ideal
   with open kernel (`isOpen_ker_comp_adicCompletionIntegersUnitsToResidueUnits`),
   `exists_surjective_local_tame_character` builds surjective open-kernel `ZMod M`-valued local tame
   characters when `M ∣ Nat.card 𝓀[w.adicCompletion K] - 1`, and
   `local_tame_character_stabilizer_frobenius_pow` proves that any stabilizer element `τ` with
   `IsArithFrobAt (𝓞 ℚ) τ w.asIdeal` above `ratPrimePlace q hq` acts on any residue-factored local
   character by raising to the `q`-th power.

## Main declarations

- `exists_surjective_splitMetacyclicGroup_of_isPGroup_isMetacyclic`
- `exists_surjective_splitMetacyclicGroup_two`
- `exists_cyclic_primePow_subfield_unramified`
- `ratPrimePlace`, `primesEquiv_ratPrimePlace`, `absNorm_ratPrimePlace`,
  `liesOver_span_iff_liesOver_ratPrimePlace`
- `exists_chebotarev_prime_seq_of_unramified`
- `adicCompletionIntegersUnitsToResidueUnits`,
  `adicCompletionIntegersUnitsToResidueUnits_def`,
  `coe_adicCompletionIntegersUnitsToResidueUnits_eq_residue`,
  `adicCompletionIntegersUnitsToResidueUnits_surjective`
- `isOpen_ker_comp_adicCompletionIntegersUnitsToResidueUnits`
- `exists_surjective_local_tame_character`
- `local_tame_character_stabilizer_frobenius_pow`
-/

public section

noncomputable section

open IntermediateField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Module NumberField
open scoped NumberField AdicCompletionExtension Pointwise ValuativeRel

namespace TauCeti.Algebra.SchacherSonnProof

/-! ### 1. Split-metacyclic surjection onto any finite metacyclic `p`-group -/

private def zmodPowHom {G : Type*} [Group G] {k : ℕ} [NeZero k] (g : G) (hg : g ^ k = 1) :
    Multiplicative (ZMod k) →* G where
  toFun z := g ^ z.toAdd.val
  map_one' := by change g ^ (0 : ZMod k).val = 1; simp
  map_mul' x y := by
    have hmod : ∀ t : ℕ, g ^ (t % k) = g ^ t := fun t ↦ by
      conv_rhs => rw [← Nat.div_add_mod t k, pow_add, pow_mul, hg, one_pow, one_mul]
    change g ^ (x.toAdd + y.toAdd).val = g ^ x.toAdd.val * g ^ y.toAdd.val
    rw [ZMod.val_add, hmod, pow_add]

private lemma zmodPowHom_surjective_of_zpowers_eq_top {G : Type*} [Group G] {k : ℕ} [NeZero k]
    {g : G} (hg : g ^ k = 1) (hgen : Subgroup.zpowers g = ⊤) :
    Function.Surjective (zmodPowHom g hg) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← hgen, Subgroup.zpowers_le]
  refine ⟨Multiplicative.ofAdd (1 : ZMod k), ?_⟩
  change g ^ (1 : ZMod k).val = g
  have hmod : g ^ (1 % k) = g ^ 1 := by
    conv_rhs => rw [← Nat.div_add_mod 1 k, pow_add, pow_mul, hg, one_pow, one_mul]
  rw [ZMod.val_one_eq_one_mod, hmod, pow_one]

private def mulAutMultiplicativeZModEquivUnits (N : ℕ) :
    MulAut (Multiplicative (ZMod N)) ≃* (ZMod N)ˣ :=
  (MulAutMultiplicative (ZMod N)).trans (ZMod.AddAutEquivUnits N).toMultiplicative

private lemma affineAction_mulAutMultiplicativeZModEquivUnits (N : ℕ)
    (f : MulAut (Multiplicative (ZMod N))) :
    TauCeti.affineAction (ZMod N) (mulAutMultiplicativeZModEquivUnits N f) = f := by
  obtain ⟨u, rfl⟩ := (mulAutMultiplicativeZModEquivUnits N).symm.surjective f
  rw [MulEquiv.apply_symm_apply]
  ext x
  apply Multiplicative.toAdd.injective
  rw [TauCeti.affineAction_apply_toAdd]
  change (u : ZMod N) * x.toAdd =
    ((ZMod.AddAutEquivUnits N).symm (Additive.ofMul u)) x.toAdd
  simp [Units.smul_def]

/-- **Split-metacyclic cover of a finite metacyclic `p`-group**: every finite metacyclic `p`-group
`P` is a surjective homomorphic image of `SplitMetacyclicGroup (p ^ m) (p ^ (m + n)) u hu` for
suitable `m, n : ℕ` and `u : (ZMod (p ^ m))ˣ` with `u ^ (p ^ (m + n)) = 1`. -/
theorem exists_surjective_splitMetacyclicGroup_of_isPGroup_isMetacyclic
    {p : ℕ} (hp : p.Prime) (P : Type*) [Group P] [Finite P]
    (hP : IsPGroup p P) [Group.IsMetacyclic P] :
    ∃ (m n : ℕ) (u : (ZMod (p ^ m))ˣ) (hu : u ^ (p ^ (m + n)) = 1)
      (π : SplitMetacyclicGroup (p ^ m) (p ^ (m + n)) u hu →* P),
      Function.Surjective π := by
  have _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨A, hAnorm, hAcyc, hQcyc⟩ := Group.isMetacyclic_iff.mp ‹Group.IsMetacyclic P›
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp (hP.to_subgroup A)
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp (hP.to_quotient A)
  have _ : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have _ : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have _ : NeZero (p ^ (m + n)) := ⟨pow_ne_zero (m + n) hp.ne_zero⟩
  obtain ⟨a, ha_gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hAcyc
  have ha_pow : a ^ (p ^ m) = 1 := hm ▸ pow_card_eq_one'
  have hfA_surj : Function.Surjective (zmodPowHom a ha_pow) :=
    zmodPowHom_surjective_of_zpowers_eq_top ha_pow ha_gen
  have hfA_bij : Function.Bijective (zmodPowHom a ha_pow) := by
    let _ := Fintype.ofFinite A
    have hcard : Fintype.card (Multiplicative (ZMod (p ^ m))) = Fintype.card A := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, hm]
    exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hfA_surj, hcard⟩
  let eA : Multiplicative (ZMod (p ^ m)) ≃* A := MulEquiv.ofBijective (zmodPowHom a ha_pow) hfA_bij
  obtain ⟨q₀, hq₀_gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hQcyc
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q₀
  have hb_qn : (b : P ⧸ A) ^ (p ^ n) = 1 := hn ▸ pow_card_eq_one'
  have hb_memA : b ^ (p ^ n) ∈ A := (QuotientGroup.eq_one_iff _).mp hb_qn
  have hb_pow : b ^ (p ^ (m + n)) = 1 := by
    rw [add_comm, pow_add, pow_mul]
    exact congrArg Subtype.val (hm ▸ pow_card_eq_one' (x := (⟨b ^ (p ^ n), hb_memA⟩ : A)))
  let conjb : MulAut (Multiplicative (ZMod (p ^ m))) :=
    (MulAut.congr eA.symm) (MulAut.conjNormal b)
  let u : (ZMod (p ^ m))ˣ := mulAutMultiplicativeZModEquivUnits (p ^ m) conjb
  have hconjb_eq : TauCeti.affineAction (ZMod (p ^ m)) u = conjb :=
    affineAction_mulAutMultiplicativeZModEquivUnits (p ^ m) conjb
  have hu : u ^ (p ^ (m + n)) = 1 := by
    change (mulAutMultiplicativeZModEquivUnits (p ^ m) conjb) ^ (p ^ (m + n)) = 1
    rw [← map_pow]
    suffices h1 : conjb ^ (p ^ (m + n)) = 1 by rw [h1, map_one]
    change (MulAut.congr eA.symm (MulAut.conjNormal b)) ^ (p ^ (m + n)) = 1
    rw [← map_pow, ← map_pow, hb_pow, map_one, map_one]
  let fl : Multiplicative (ZMod (p ^ m)) →* P := A.subtype.comp eA.toMonoidHom
  let fr : Multiplicative (ZMod (p ^ (m + n))) →* P := zmodPowHom b hb_pow
  have hact_eq (y : Multiplicative (ZMod (p ^ (m + n)))) :
      SplitMetacyclicGroup.action (p ^ m) (p ^ (m + n)) u hu y = conjb ^ y.toAdd.val := by
    rw [← hconjb_eq, ← map_pow]
    ext x
    apply Multiplicative.toAdd.injective
    have hy : y = Multiplicative.ofAdd ((y.toAdd.val : ℤ) : ZMod (p ^ (m + n))) := by
      apply Multiplicative.toAdd.injective
      simp
    have hx : x = Multiplicative.ofAdd x.toAdd := (ofAdd_toAdd x).symm
    have hlhs : SplitMetacyclicGroup.action (p ^ m) (p ^ (m + n)) u hu y x =
        Multiplicative.ofAdd (((u ^ y.toAdd.val : (ZMod (p ^ m))ˣ) : ZMod (p ^ m)) * x.toAdd) := by
      conv_lhs => rw [hy, hx]
      rw [SplitMetacyclicGroup.action_ofAdd_intCast hu (y.toAdd.val : ℤ) x.toAdd, zpow_natCast]
    rw [hlhs, toAdd_ofAdd, TauCeti.affineAction_apply_toAdd]
  let π : SplitMetacyclicGroup (p ^ m) (p ^ (m + n)) u hu →* P :=
    SemidirectProduct.lift fl fr fun y ↦ by
      refine MonoidHom.ext fun z ↦ ?_
      rw [hact_eq y]
      change (eA ((((MulAut.congr eA.symm) (MulAut.conjNormal b)) ^ y.toAdd.val) z) : P) =
        (b ^ y.toAdd.val) * (eA z : P) * (b ^ y.toAdd.val)⁻¹
      rw [← map_pow, ← map_pow]
      change (eA (eA.symm (MulAut.conjNormal (b ^ y.toAdd.val) (eA z))) : P) = _
      rw [eA.apply_symm_apply]
      rfl
  refine ⟨m, n, u, hu, π, fun g ↦ ?_⟩
  obtain ⟨y₀, hy₀⟩ := zmodPowHom_surjective_of_zpowers_eq_top hb_qn hq₀_gen (g : P ⧸ A)
  let k : ℕ := y₀.toAdd.val
  have hk_lt : k < p ^ (m + n) :=
    lt_of_lt_of_le (ZMod.val_lt y₀.toAdd) (Nat.pow_le_pow_right hp.pos (Nat.le_add_left n m))
  have hbk_q : ((b ^ k : P) : P ⧸ A) = (g : P ⧸ A) := by simpa [zmodPowHom, k] using hy₀
  have hu_mem : g * (b ^ k)⁻¹ ∈ A := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hbk_q,
      mul_inv_cancel]
  let z : Multiplicative (ZMod (p ^ m)) := eA.symm ⟨g * (b ^ k)⁻¹, hu_mem⟩
  let y : Multiplicative (ZMod (p ^ (m + n))) := Multiplicative.ofAdd (k : ZMod (p ^ (m + n)))
  refine ⟨SemidirectProduct.inl z * SemidirectProduct.inr y, ?_⟩
  rw [map_mul, SemidirectProduct.lift_inl, SemidirectProduct.lift_inr]
  have hfl : fl z = g * (b ^ k)⁻¹ := by
    change (eA (eA.symm ⟨g * (b ^ k)⁻¹, hu_mem⟩) : P) = _
    rw [eA.apply_symm_apply]
  have hfr : fr y = b ^ k := by
    simp [fr, zmodPowHom, y, ZMod.val_natCast_of_lt hk_lt]
  rw [hfl, hfr, inv_mul_cancel_right]

/-- Specialization of `exists_surjective_splitMetacyclicGroup_of_isPGroup_isMetacyclic` to finite
metacyclic `2`-groups. -/
theorem exists_surjective_splitMetacyclicGroup_two
    (P : Type*) [Group P] [Finite P] (hP : IsPGroup 2 P) [Group.IsMetacyclic P] :
    ∃ (m n : ℕ) (u : (ZMod (2 ^ m))ˣ) (hu : u ^ (2 ^ (m + n)) = 1)
      (π : SplitMetacyclicGroup (2 ^ m) (2 ^ (m + n)) u hu →* P),
      Function.Surjective π :=
  exists_surjective_splitMetacyclicGroup_of_isPGroup_isMetacyclic Nat.prime_two P hP

/-! ### 2. Unramified totally real cyclic prime-power realization over `ℚ` -/

private theorem isCyclotomicExtension_adjoin_nth_roots_rat {M : ℕ} [NeZero M] :
    IsCyclotomicExtension {M} ℚ
      (IntermediateField.adjoin ℚ {b : SeparableClosure ℚ | b ^ M = 1}) := by
  have _ : NeZero ((M : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne M)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (SeparableClosure ℚ) M
  exact hζ.isCyclotomicExtension_adjoin_nth_roots

private theorem isUnramifiedAtPrime_of_not_prime
    (E : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ E]
    {r : ℕ} (hr : ¬ r.Prime) : IsUnramifiedAtPrime E r := by
  rw [isUnramifiedAtPrime_iff]
  dsimp only
  let _ : NumberField E := NumberField.of_module_finite ℚ E
  rcases eq_or_ne r 0 with rfl | hr0
  · simpa using _root_.Algebra.isUnramifiedIn_bot (R := ℤ) (S := 𝓞 E)
  · rcases eq_or_ne r 1 with rfl | _
    · intro P hP hPover
      have hover : Ideal.span {((1 : ℕ) : ℤ)} = P.under ℤ := hPover.over
      rw [show Ideal.span {((1 : ℕ) : ℤ)} = ⊤ by simp] at hover
      exact absurd hover.symm (Ideal.IsPrime.ne_top (hP.under ℤ))
    · intro P hP hPover
      have hover : Ideal.span {(r : ℤ)} = P.under ℤ := hPover.over
      have hpr : (Ideal.span {(r : ℤ)}).IsPrime := hover ▸ hP.under ℤ
      have hrp : Prime (r : ℤ) :=
        (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hr0)).mp hpr
      exact absurd (Nat.prime_iff_prime_int.mpr hrp) hr

/-- **Unramified totally real cyclic prime-power realization over `ℚ`**: for every prime `p`,
every `k : ℕ`, and every finite set `B : Finset ℕ` of rational primes, there exists a finite Galois
subextension `L` of `SeparableClosure ℚ / ℚ` with Galois group isomorphic to
`Multiplicative (ZMod (p ^ k))` such that `L` satisfies Schacher's double Sylow places condition,
is totally real, and is unramified at every prime `r ∈ B`. -/
theorem exists_cyclic_primePow_subfield_unramified
    {p : ℕ} (hp : p.Prime) (k : ℕ) (B : Finset ℕ) :
    ∃ (L : IntermediateField ℚ (SeparableClosure ℚ))
      (_ : FiniteDimensional ℚ L) (_ : IsGalois ℚ L)
      (_ : Multiplicative (ZMod (p ^ k)) ≃* (L ≃ₐ[ℚ] L)),
      HasDoubleSylowPlaces L ∧
      IsTotallyReal L ∧
      ∀ r ∈ B, IsUnramifiedAtPrime L r := by
  have h2pk_ne : 2 * p ^ k ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero k hp.ne_zero)
  obtain ⟨q, hq_gt, hq, hq_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max (B.sup id) 2) h2pk_ne (Nat.coprime_one_left _)
  have hq_gt2 : 2 < q := (le_max_right _ _).trans_lt hq_gt
  have hq_not_B : q ∉ B := fun h ↦
    ((Finset.le_sup (f := id) h).trans (le_max_left _ _)).not_gt hq_gt
  have hdiv : 2 * p ^ k ∣ q - 1 := (Nat.modEq_iff_dvd' hq.pos).mp hq_mod.symm
  obtain ⟨t, ht⟩ := hdiv
  have ht_pos : 0 < t := by
    rcases eq_or_ne t 0 with rfl | ht0
    · omega
    · exact Nat.pos_of_ne_zero ht0
  have _ : Fact q.Prime := ⟨hq⟩
  have _ : NeZero q := ⟨hq.ne_zero⟩
  set E : IntermediateField ℚ (SeparableClosure ℚ) :=
    IntermediateField.adjoin ℚ {b : SeparableClosure ℚ | b ^ q = 1}
  have _ : IsCyclotomicExtension {q} ℚ E := isCyclotomicExtension_adjoin_nth_roots_rat
  have _ : FiniteDimensional ℚ E := IsCyclotomicExtension.finiteDimensional {q} ℚ E
  have _ : IsGalois ℚ E := IsCyclotomicExtension.isGalois {q} ℚ E
  let _ : NumberField E := NumberField.of_module_finite ℚ E
  let eGal : (E ≃ₐ[ℚ] E) ≃* (ZMod q)ˣ := IsCyclotomicExtension.Rat.galEquivZMod q E
  have _ : IsCyclic (ZMod q)ˣ := ZMod.isCyclic_units_prime hq
  have _ : IsCyclic (E ≃ₐ[ℚ] E) := eGal.isCyclic.mpr inferInstance
  have hcardU : Nat.card (ZMod q)ˣ = q - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hq]
  obtain ⟨g₀, hg₀_ord⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod q)ˣ)
  rw [hcardU] at hg₀_ord
  have hg₀_top : Subgroup.zpowers g₀ = ⊤ :=
    Subgroup.eq_top_of_card_eq _ ((Nat.card_zpowers g₀).trans hg₀_ord ▸ hcardU.symm)
  let H_U : Subgroup (ZMod q)ˣ := Subgroup.zpowers (g₀ ^ ((p ^ k : ℕ) : ℤ))
  let N : Subgroup (E ≃ₐ[ℚ] E) := H_U.comap eGal.toMonoidHom
  have _ : N.Normal := Subgroup.normal_of_isMulCommutative N
  let F : IntermediateField ℚ E := IntermediateField.fixedField N
  let eqFL : F ≃ₐ[ℚ] IntermediateField.lift F := IntermediateField.liftAlgEquiv F
  let L : IntermediateField ℚ (SeparableClosure ℚ) := IntermediateField.lift F
  have _ : FiniteDimensional ℚ L := eqFL.toLinearEquiv.finiteDimensional
  have _ : IsGalois ℚ L := IsGalois.of_algEquiv eqFL
  let _ : NumberField L := NumberField.of_module_finite ℚ L
  let eQuotF : ((E ≃ₐ[ℚ] E) ⧸ N) ≃* (F ≃ₐ[ℚ] F) := IsGalois.normalAutEquivQuotient N
  let eGalL : ((E ≃ₐ[ℚ] E) ⧸ N) ≃* (L ≃ₐ[ℚ] L) := eQuotF.trans eqFL.autCongr
  have _ : IsCyclic ((E ≃ₐ[ℚ] E) ⧸ N) :=
    isCyclic_of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
  have hcycL : IsCyclic (L ≃ₐ[ℚ] L) := isCyclic_of_surjective eGalL eGalL.surjective
  have hpk_dvd : p ^ k ∣ q - 1 := ⟨2 * t, by rw [ht]; ring⟩
  have hN_idx : N.index = H_U.index := Subgroup.index_comap_of_surjective H_U eGal.surjective
  have hcardL : Nat.card (L ≃ₐ[ℚ] L) = p ^ k := by
    rw [← Nat.card_congr eGalL.toEquiv, ← Subgroup.index_eq_card, hN_idx,
      Subgroup.index_zpowers_zpow hg₀_top ((p ^ k : ℕ) : ℤ), hg₀_ord, Int.gcd_natCast_natCast,
      Nat.gcd_eq_left hpk_dvd]
  have _ : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  obtain ⟨γ, hγ_gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcycL
  have hγ_pow : γ ^ (p ^ k) = 1 := hcardL ▸ pow_card_eq_one'
  have hγ_surj : Function.Surjective (zmodPowHom γ hγ_pow) :=
    zmodPowHom_surjective_of_zpowers_eq_top hγ_pow hγ_gen
  have hγ_bij : Function.Bijective (zmodPowHom γ hγ_pow) := by
    let _ := Fintype.ofFinite (L ≃ₐ[ℚ] L)
    have hcard : Fintype.card (Multiplicative (ZMod (p ^ k))) = Fintype.card (L ≃ₐ[ℚ] L) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, hcardL]
    exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hγ_surj, hcard⟩
  let eZMod : Multiplicative (ZMod (p ^ k)) ≃* (L ≃ₐ[ℚ] L) :=
    MulEquiv.ofBijective (zmodPowHom γ hγ_pow) hγ_bij
  have hAdmissible : IsBrauerAdmissibleExtension ℚ L :=
    PaperLib.Algebra.isBrauerAdmissibleExtension_of_isCyclic ℚ L
  have hDouble : HasDoubleSylowPlaces L := by
    rw [hasDoubleSylowPlaces_iff]
    intro r hr hrL
    rw [hasDoubleSylowPlace_iff]
    exact (isBrauerAdmissibleExtension_iff_forall_prime_dvd_finrank_forall_liesOver ℚ L).mp
      hAdmissible r hr hrL
  have hneg1_mem : (-1 : (ZMod q)ˣ) ∈ H_U := by
    have hpow_neg1 : g₀ ^ (p ^ k * t) = -1 := by
      have hsq : (g₀ ^ (p ^ k * t)) ^ 2 = 1 := by
        rw [← pow_mul, show p ^ k * t * 2 = q - 1 by rw [ht]; ring, ← hg₀_ord, pow_orderOf_eq_one]
      have hval_sq : ((g₀ ^ (p ^ k * t) : (ZMod q)ˣ) : ZMod q) ^ 2 = 1 := by
        rw [← Units.val_pow_eq_pow_val, hsq, Units.val_one]
      rcases sq_eq_one_iff.mp hval_sq with h1 | hn1
      · exfalso
        have hu1 : g₀ ^ (p ^ k * t) = 1 := Units.ext h1
        have hdvd_ord : q - 1 ∣ p ^ k * t := hg₀_ord ▸ orderOf_dvd_of_pow_eq_one hu1
        have hpkt_pos : 0 < p ^ k * t := mul_pos (pow_pos hp.pos k) ht_pos
        have hle_qm1 : q - 1 ≤ p ^ k * t := Nat.le_of_dvd hpkt_pos hdvd_ord
        have hlt_qm1 : p ^ k * t < q - 1 := by
          rw [ht]
          exact lt_of_lt_of_eq (lt_two_mul_self hpkt_pos) (by ring)
        exact hle_qm1.not_gt hlt_qm1
      · exact Units.ext hn1
    rw [← hpow_neg1, Subgroup.mem_zpowers_iff]
    refine ⟨(t : ℤ), ?_⟩
    rw [← zpow_mul, ← Nat.cast_mul, zpow_natCast]
  have hτ_mem : eGal.symm (-1) ∈ N := by
    change eGal (eGal.symm (-1)) ∈ H_U
    rwa [eGal.apply_symm_apply]
  have hF_le_real : F.toSubfield ≤ _root_.NumberField.maximalRealSubfield E := by
    intro x hx
    have hxF : x ∈ F := hx
    have hfix : eGal.symm (-1) x = x := (mem_fixedField_iff N x).mp hxF _ hτ_mem
    exact (TauCeti.IsCyclotomicExtension.Rat.galEquivZMod_symm_neg_one_apply_eq_self_iff q x).mp
      hfix
  have _ : _root_.NumberField.IsTotallyReal F :=
    (_root_.NumberField.isTotallyReal_iff_le_maximalRealSubfield (E := F.toSubfield)).mpr hF_le_real
  have hL_totReal : IsTotallyReal L :=
    (isTotallyReal_iff_numberField L).mpr
      (_root_.NumberField.IsTotallyReal.ofRingEquiv eqFL.toRingEquiv)
  have hUnramE : ∀ r ∈ B, IsUnramifiedAtPrime E r := by
    intro r hrB
    have hr_ne_q : r ≠ q := fun heq ↦ hq_not_B (heq ▸ hrB)
    by_cases hr : r.Prime
    · rw [isUnramifiedAtPrime_iff]
      have hnot_ram : r ∉ _root_.NumberField.ramifiedPrimes E := by
        rw [IsCyclotomicExtension.Rat.mem_ramifiedPrimes_iff (n := q)]
        rintro ⟨-, hdvd, -⟩
        exact hr_ne_q ((Nat.prime_dvd_prime_iff_eq hr hq).mp hdvd)
      rw [_root_.NumberField.mem_ramifiedPrimes_iff, not_and, not_not] at hnot_ram
      exact hnot_ram hr
    · exact isUnramifiedAtPrime_of_not_prime E hr
  have hUnramL : ∀ r ∈ B, IsUnramifiedAtPrime L r := fun r hrB ↦
    isUnramifiedAtPrime_of_le (IntermediateField.lift_le F) (hUnramE r hrB)
  exact ⟨L, inferInstance, inferInstance, eZMod, hDouble, hL_totReal, hUnramL⟩

/-! ### 3. Chebotarev prime sequence with prescribed Frobenius and cyclotomic congruence -/

/-- Transparent rational height-one prime of `𝓞 ℚ` associated to a natural prime `p`, defined as
`(Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩`. -/
abbrev ratPrimePlace (p : ℕ) (hp : p.Prime) : HeightOneSpectrum (𝓞 ℚ) :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩

/-- `Rat.HeightOneSpectrum.primesEquiv` sends `ratPrimePlace p hp` back to `⟨p, hp⟩`. -/
@[simp, grind =]
theorem primesEquiv_ratPrimePlace (p : ℕ) (hp : p.Prime) :
    Rat.HeightOneSpectrum.primesEquiv (ratPrimePlace p hp) = ⟨p, hp⟩ :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p, hp⟩

/-- The natural prime generator of `ratPrimePlace p hp` is `p`. -/
@[simp, grind =]
theorem natGenerator_ratPrimePlace (p : ℕ) (hp : p.Prime) :
    Rat.HeightOneSpectrum.natGenerator (ratPrimePlace p hp) = p :=
  congrArg Subtype.val (primesEquiv_ratPrimePlace p hp)

/-- The absolute norm of `(ratPrimePlace p hp).asIdeal` is `p`. -/
theorem absNorm_ratPrimePlace (p : ℕ) (hp : p.Prime) :
    Ideal.absNorm (ratPrimePlace p hp).asIdeal = p := by
  rw [Rat.HeightOneSpectrum.absNorm_asIdeal, natGenerator_ratPrimePlace]

/-- Equivalence between `Q.LiesOver (Ideal.span {(p : ℤ)})` and
`Q.LiesOver (ratPrimePlace p hp).asIdeal` for any ideal `Q` of a number-field ring of integers. -/
theorem liesOver_span_iff_liesOver_ratPrimePlace
    {N : Type*} [Field N] [NumberField N] {p : ℕ} (hp : p.Prime) (Q : Ideal (𝓞 N)) :
    Q.LiesOver (Ideal.span {(p : ℤ)}) ↔ Q.LiesOver (ratPrimePlace p hp).asIdeal := by
  have hspan : Ideal.span {(p : 𝓞 ℚ)} = (ratPrimePlace p hp).asIdeal := by
    conv_lhs => rw [← absNorm_ratPrimePlace p hp]
    exact Rat.RingOfIntegers.ideal_span_absNorm_eq_self _
  rw [Ideal.liesOver_iff, Ideal.liesOver_iff, Ideal.under_ringOfIntegers_rat_eq_map]
  constructor
  · intro h
    rw [← h, Ideal.map_span, Set.image_singleton, map_natCast, hspan]
  · intro h
    have h1 : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 ℚ)) =
        (Q.under ℤ).map (algebraMap ℤ (𝓞 ℚ)) := by
      rw [← h, Ideal.map_span, Set.image_singleton, map_natCast, hspan]
    have h2 := congrArg (Ideal.comap (algebraMap ℤ (𝓞 ℚ))) h1
    rwa [Ideal.comap_map_of_bijective _ Rat.algebraMap_int_ringOfIntegers_bijective,
      Ideal.comap_map_of_bijective _ Rat.algebraMap_int_ringOfIntegers_bijective] at h2

/-- **Chebotarev prime sequence unramified outside `B` and `S` with prescribed Frobenius and
cyclotomic congruence**: given a finite Galois extension
`K : IntermediateField ℚ (SeparableClosure ℚ)`, `σ₀ : K ≃ₐ[ℚ] K`, `M ≥ 1` whose prime divisors are
all unramified in `K`, `u : (ZMod M)ˣ`, `B : Finset ℕ`, and `S : Finset (HeightOneSpectrum (𝓞 ℚ))`,
there exists a strictly increasing sequence of primes `q : ℕ → ℕ` avoiding `B` and `S` (via
`ratPrimePlace`), congruent to `u` modulo `M`, unramified in `K`, and admitting a prime `w` of
`𝓞 K` above `ratPrimePlace (q n) (hq n)` with arithmetic Frobenius `σ₀`. -/
theorem exists_chebotarev_prime_seq_of_unramified
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (σ₀ : K ≃ₐ[ℚ] K) {M : ℕ} (hM : 1 ≤ M)
    (hunrM : ∀ p : ℕ, p.Prime → p ∣ M → IsUnramifiedAtPrime K p)
    (u : (ZMod M)ˣ)
    (B : Finset ℕ) (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))) :
    let _ : NumberField K := NumberField.of_module_finite ℚ K
    ∃ (q : ℕ → ℕ) (hq : ∀ n, (q n).Prime),
      StrictMono q ∧
      (∀ n, q n ∉ B) ∧
      (∀ n, ratPrimePlace (q n) (hq n) ∉ S) ∧
      (∀ n, ((q n : ℕ) : ZMod M) = (u : ZMod M)) ∧
      (∀ n, IsUnramifiedAtPrime K (q n)) ∧
      (∀ n, ∃ w : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
        w.asIdeal.LiesOver (ratPrimePlace (q n) (hq n)).asIdeal ∧
        IsArithFrobAt (𝓞 ℚ) σ₀ w.asIdeal) := by
  let _ : NumberField K := NumberField.of_module_finite ℚ K
  have _ : NeZero M := ⟨Nat.one_le_iff_ne_zero.mp hM⟩
  have _ : NeZero ((M : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne M)⟩
  obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (SeparableClosure ℚ) M
  set Z : IntermediateField ℚ (SeparableClosure ℚ) :=
    IntermediateField.adjoin ℚ {b : SeparableClosure ℚ | b ^ M = 1}
  have _ : IsCyclotomicExtension {M} ℚ Z := hζ₀.isCyclotomicExtension_adjoin_nth_roots
  have _ : FiniteDimensional ℚ Z := IsCyclotomicExtension.finiteDimensional {M} ℚ Z
  have _ : IsGalois ℚ Z := IsCyclotomicExtension.isGalois {M} ℚ Z
  let _ : NumberField Z := NumberField.of_module_finite ℚ Z
  set E : IntermediateField ℚ (SeparableClosure ℚ) := K ⊔ Z
  have _ : FiniteDimensional ℚ E := finiteDimensional_sup K Z
  have _ : IsGalois ℚ E := isGalois_sup K Z
  let _ : NumberField E := NumberField.of_module_finite ℚ E
  let _ : _root_.Algebra K E := (IntermediateField.inclusion (le_sup_left : K ≤ E)).toAlgebra
  have _ : IsScalarTower ℚ K E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : _root_.Algebra Z E := (IntermediateField.inclusion (le_sup_right : Z ≤ E)).toAlgebra
  have _ : IsScalarTower ℚ Z E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hζ₀_Z : ζ₀ ∈ Z := IntermediateField.subset_adjoin ℚ _ hζ₀.pow_eq_one
  have hζ₀_E : ζ₀ ∈ E := (le_sup_right : Z ≤ E) hζ₀_Z
  let ζE : E := ⟨ζ₀, hζ₀_E⟩
  have hζE : IsPrimitiveRoot ζE M := by
    rw [← IsPrimitiveRoot.map_iff_of_injective (f := E.val.toRingHom) Subtype.val_injective]
    exact hζ₀
  have hadj_E : IntermediateField.adjoin K {ζE} = (⊤ : IntermediateField K E) := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    have hx_sup : x ∈ K ⊔ IntermediateField.adjoin ℚ {ζ₀} := by
      rwa [hζ₀.adjoin_singleton_eq_adjoin_nth_roots]
    let subQ : IntermediateField ℚ E := (IntermediateField.adjoin K {ζE}).restrictScalars ℚ
    let subE : IntermediateField ℚ (SeparableClosure ℚ) := IntermediateField.lift subQ
    have hK_sub : K ≤ subE := fun y hy ↦ by
      have hy_subQ : (algebraMap K E ⟨y, hy⟩ : E) ∈ subQ :=
        (IntermediateField.adjoin K {ζE}).algebraMap_mem ⟨y, hy⟩
      exact (IntermediateField.mem_lift _).mpr hy_subQ
    have hZ_sub : IntermediateField.adjoin ℚ {ζ₀} ≤ subE := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      have hζ_subQ : ζE ∈ subQ := IntermediateField.mem_adjoin_simple_self K ζE
      exact (IntermediateField.mem_lift ζE).mpr hζ_subQ
    have hx_subE : x ∈ subE := sup_le hK_sub hZ_sub hx_sup
    exact (IntermediateField.mem_lift (⟨x, hx⟩ : E)).mp hx_subE
  have _ : IsCyclotomicExtension {M} K E := by
    rw [IsCyclotomicExtension.iff_singleton]
    refine ⟨⟨ζE, hζE⟩, fun x ↦ ?_⟩
    have hx : x ∈ _root_.Algebra.adjoin K ({ζE} : Set E) := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (hζE.isIntegral (NeZero.pos M)).tower_top.isAlgebraic, hadj_E]
      trivial
    exact _root_.Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hζE.pow_eq_one) hx
  have hcop : (NumberField.discr K).natAbs.Coprime M := by
    refine Nat.coprime_of_dvd fun p hp hp_discr hp_M ↦ ?_
    have hunr_p : _root_.Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(p : ℤ)}) :=
      (isUnramifiedAtPrime_iff K p).mp (hunrM p hp hp_M)
    have hcop_p : (NumberField.discr K).natAbs.Coprime p :=
      (NumberField.coprime_natAbs_discr_iff_isUnramifiedIn hp).mpr hunr_p
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hp_discr, dvd_rfl⟩) hcop_p
  let eGalE : (E ≃ₐ[ℚ] E) ≃* (K ≃ₐ[ℚ] K) × (ZMod M)ˣ :=
    IsCyclotomicExtension.galEquivProd ℚ K E M hcop hζE
  let τ₀ : E ≃ₐ[ℚ] E := eGalE.symm (σ₀, u)
  have hτ₀_K : τ₀.restrictNormal K = σ₀ :=
    IsCyclotomicExtension.restrictNormal_galEquivProd_symm ℚ K E M hcop hζE (σ₀, u)
  have hτ₀_pow : hζE.autToPow ℚ τ₀ = u :=
    IsCyclotomicExtension.autToPow_galEquivProd_symm ℚ K E M hcop hζE (σ₀, u)
  have hinf_places : (NumberField.Chebotarev.frobeniusPrimeSet ℚ E (ConjClasses.mk τ₀)).Infinite :=
    NumberField.Chebotarev.infinite_frobeniusPrimeSet ℚ E (ConjClasses.mk τ₀)
  let normFn : HeightOneSpectrum (𝓞 ℚ) → ℕ := fun v ↦ Ideal.absNorm v.asIdeal
  have hinj_absNorm : Function.Injective normFn := by
    intro v₁ v₂ heq
    have heq' : Ideal.absNorm v₁.asIdeal = Ideal.absNorm v₂.asIdeal := heq
    apply HeightOneSpectrum.ext
    rw [← Rat.RingOfIntegers.ideal_span_absNorm_eq_self v₁.asIdeal,
      ← Rat.RingOfIntegers.ideal_span_absNorm_eq_self v₂.asIdeal, heq']
  let badFinset : Finset ℕ := B ∪ M.primeFactors ∪ S.image normFn
  set goodPlaces : Set (HeightOneSpectrum (𝓞 ℚ)) :=
    {v ∈ NumberField.Chebotarev.frobeniusPrimeSet ℚ E (ConjClasses.mk τ₀) |
      normFn v ∉ badFinset}
  have hinf_good : goodPlaces.Infinite := by
    refine (hinf_places.sdiff (badFinset.finite_toSet.preimage hinj_absNorm.injOn)).mono ?_
    rintro v ⟨hv, hv_not⟩
    exact ⟨hv, hv_not⟩
  have hinf_primes : (normFn '' goodPlaces).Infinite :=
    hinf_good.image hinj_absNorm.injOn
  let Pset : Set ℕ := normFn '' goodPlaces
  let q : ℕ → ℕ := Nat.nth (· ∈ Pset)
  have hq_mono : StrictMono q := Nat.nth_strictMono hinf_primes
  have hq_mem : ∀ n : ℕ, q n ∈ Pset := Nat.nth_mem_of_infinite hinf_primes
  have hplace_eq (v : HeightOneSpectrum (𝓞 ℚ)) {p : ℕ} (hp : p.Prime)
      (hpv : Ideal.absNorm v.asIdeal = p) : ratPrimePlace p hp = v :=
    hinj_absNorm ((absNorm_ratPrimePlace p hp).trans hpv.symm)
  have hq_prime (n : ℕ) : (q n).Prime := by
    obtain ⟨v, -, hv_eq⟩ := hq_mem n
    have hv_eq' : Ideal.absNorm v.asIdeal = q n := hv_eq
    rw [← hv_eq', Rat.HeightOneSpectrum.absNorm_asIdeal]
    exact Rat.HeightOneSpectrum.prime_natGenerator v
  refine ⟨q, hq_prime, hq_mono, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hnB
    obtain ⟨v, ⟨-, hv_bad⟩, hv_eq⟩ := hq_mem n
    have hmem : normFn v ∈ badFinset :=
      hv_eq.symm ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hnB)
    exact hv_bad hmem
  · intro n hnS
    obtain ⟨v, ⟨-, hv_bad⟩, hv_eq⟩ := hq_mem n
    have hv_rat : ratPrimePlace (q n) (hq_prime n) = v := hplace_eq v (hq_prime n) hv_eq
    rw [hv_rat] at hnS
    exact hv_bad (Finset.mem_union_right _ (Finset.mem_image_of_mem normFn hnS))
  · intro n
    obtain ⟨v, ⟨hv_frob, hv_bad⟩, hv_eq⟩ := hq_mem n
    have hv_eq' : Ideal.absNorm v.asIdeal = q n := hv_eq
    have hnot_dvd_M : ¬ Ideal.absNorm v.asIdeal ∣ M := by
      intro hdvd
      have hpv : (Ideal.absNorm v.asIdeal).Prime := hv_eq' ▸ hq_prime n
      have hmem_pf : normFn v ∈ M.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hpv, hdvd, NeZero.ne M⟩
      exact hv_bad (Finset.mem_union_left _ (Finset.mem_union_right _ hmem_pf))
    have hm_not_v : (M : 𝓞 ℚ) ∉ v.asIdeal := by
      rwa [Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd]
    obtain ⟨⟨Q, hQp, hQover⟩, hτ_frob⟩ :=
      NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hv_frob
    have _ : Q.IsPrime := hQp
    have _ : Q.LiesOver v.asIdeal := hQover
    have hpow_norm := hτ_frob.autToPow_eq_absNorm hζE v hm_not_v Q
    rw [hτ₀_pow, hv_eq'] at hpow_norm
    exact hpow_norm.symm
  · intro n
    obtain ⟨v, ⟨hv_frob, -⟩, hv_eq⟩ := hq_mem n
    have hv_eq' : Ideal.absNorm v.asIdeal = q n := hv_eq
    rw [isUnramifiedAtPrime_iff]
    dsimp only
    have _ : IsScalarTower (𝓞 ℚ) (𝓞 K) (𝓞 E) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ by apply NumberField.RingOfIntegers.ext; rfl
    have _ : IsScalarTower ℤ (𝓞 K) (𝓞 E) := IsScalarTower.of_algebraMap_eq fun _ ↦ by simp
    have hur_v_E : ∀ (Q : Ideal (𝓞 E)) [Q.IsPrime] [Q.LiesOver v.asIdeal],
        _root_.Algebra.IsUnramifiedAt (𝓞 ℚ) Q :=
      fun Q _ _ ↦ NumberField.Chebotarev.isUnramifiedAt_of_mem_frobeniusPrimeSet hv_frob Q
    intro P hPp hPover
    have hP_over_v : P.LiesOver v.asIdeal := by
      rw [Ideal.liesOver_iff, Ideal.under_ringOfIntegers_rat_eq_map, ← hPover.over, ← hv_eq',
        Rat.algebraMap_int_ringOfIntegers_eq, Ideal.map_span, Set.image_singleton,
        RingHom.coe_coe, map_natCast, Rat.RingOfIntegers.ideal_span_absNorm_eq_self]
    have hP_ne_bot : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P
    have _ : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hP_ne_bot hPp
    obtain ⟨Q, hQmax, hQ_over_P⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) P
    have _ : Q.IsPrime := hQmax.isPrime
    have _ : Q.LiesOver P := hQ_over_P
    have _ : Q.LiesOver v.asIdeal := Ideal.LiesOver.trans Q P v.asIdeal
    have _ : _root_.Algebra.IsUnramifiedAt (𝓞 ℚ) Q := hur_v_E Q
    have _ : _root_.Algebra.IsUnramifiedAt ℤ Q := by
      rw [← Ideal.ramificationIdx_eq_one_iff (R := ℤ) (q := Q),
        ← Ideal.ramificationIdx_ringOfIntegers_rat_eq_int Q,
        Ideal.ramificationIdx_eq_one_iff (R := 𝓞 ℚ) (q := Q)]
      infer_instance
    exact _root_.Algebra.IsUnramifiedAt.of_liesOver ℤ P Q
  · intro n
    obtain ⟨v, ⟨hv_frob, -⟩, hv_eq⟩ := hq_mem n
    have hv_rat : ratPrimePlace (q n) (hq_prime n) = v := hplace_eq v (hq_prime n) hv_eq
    rw [hv_rat]
    obtain ⟨⟨Q, hQp, hQover⟩, hτ_frob⟩ :=
      NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hv_frob
    have _ : Q.IsPrime := hQp
    have _ : Q.LiesOver v.asIdeal := hQover
    have _ : IsScalarTower (𝓞 ℚ) (𝓞 K) (𝓞 E) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ by apply NumberField.RingOfIntegers.ext; rfl
    let P_ideal : Ideal (𝓞 K) := Q.under (𝓞 K)
    have hP_ne_bot : P_ideal ≠ ⊥ :=
      Ideal.IsIntegral.under_ne_bot (𝓞 K) (Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q)
    let w : HeightOneSpectrum (𝓞 K) := ⟨P_ideal, inferInstance, hP_ne_bot⟩
    have hw_over : w.asIdeal.LiesOver v.asIdeal := by
      refine ⟨?_⟩
      change v.asIdeal = (Q.under (𝓞 K)).under (𝓞 ℚ)
      rw [Ideal.under_under]
      exact hQover.over
    have hfrob_K : IsArithFrobAt (𝓞 ℚ) (τ₀.restrictNormal K) w.asIdeal :=
      hτ_frob.restrictNormal (M := K)
    rw [hτ₀_K] at hfrob_K
    exact ⟨w, hw_over, hfrob_K⟩

/-! ### 4. Local tame characters on completion units and Frobenius equivariance -/

section LocalTameCharacters

/-- Canonical reduction homomorphism `(w.adicCompletionIntegers K)ˣ →* 𝓀[w.adicCompletion K]ˣ`
sending a local integral unit to its residue-field unit. -/
@[expose] def adicCompletionIntegersUnitsToResidueUnits
    {K : Type*} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)) :
    (w.adicCompletionIntegers K)ˣ →* 𝓀[w.adicCompletion K]ˣ :=
  Units.map <|
    (IsLocalRing.residue 𝒪[w.adicCompletion K]).toMonoidHom.comp
      (w.integerEquivAdicCompletionIntegers (K := K)).symm.toRingHom.toMonoidHom

/-- Definitional unfolding of `adicCompletionIntegersUnitsToResidueUnits`. -/
theorem adicCompletionIntegersUnitsToResidueUnits_def
    {K : Type*} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)) :
    adicCompletionIntegersUnitsToResidueUnits w =
      Units.map ((IsLocalRing.residue 𝒪[w.adicCompletion K]).toMonoidHom.comp
        (w.integerEquivAdicCompletionIntegers (K := K)).symm.toRingHom.toMonoidHom) :=
  rfl

/-- Residue evaluation of `adicCompletionIntegersUnitsToResidueUnits`. -/
@[simp, grind =]
theorem coe_adicCompletionIntegersUnitsToResidueUnits_eq_residue
    {K : Type*} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K))
    (u : (w.adicCompletionIntegers K)ˣ) :
    (adicCompletionIntegersUnitsToResidueUnits w u : 𝓀[w.adicCompletion K]) =
      IsLocalRing.residue 𝒪[w.adicCompletion K]
        ((w.integerEquivAdicCompletionIntegers (K := K)).symm (u : w.adicCompletionIntegers K)) :=
  rfl

/-- Surjectivity of `adicCompletionIntegersUnitsToResidueUnits w`. -/
theorem adicCompletionIntegersUnitsToResidueUnits_surjective
    {K : Type*} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)) :
    Function.Surjective (adicCompletionIntegersUnitsToResidueUnits w) := by
  intro y
  obtain ⟨x₀, hx₀⟩ :=
    IsLocalRing.residue_surjective (R := 𝒪[w.adicCompletion K]) (y : 𝓀[w.adicCompletion K])
  have hx₀_unit : IsUnit x₀ := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff, hx₀]
    exact y.ne_zero
  obtain ⟨u₀, rfl⟩ := hx₀_unit
  let u : (w.adicCompletionIntegers K)ˣ :=
    Units.mapEquiv (w.integerEquivAdicCompletionIntegers (K := K)).toMulEquiv u₀
  refine ⟨u, Units.ext ?_⟩
  rw [coe_adicCompletionIntegersUnitsToResidueUnits_eq_residue]
  have hsymm :
      (w.integerEquivAdicCompletionIntegers (K := K)).symm (u : w.adicCompletionIntegers K) = u₀ :=
    (w.integerEquivAdicCompletionIntegers (K := K)).symm_apply_apply u₀
  rw [hsymm, hx₀]

/-- **Openness of the kernel of any residue-factored local unit homomorphism**: for any group `G`
and any homomorphism `χ : 𝓀[w.adicCompletion K]ˣ →* G`, the composite
`χ.comp (adicCompletionIntegersUnitsToResidueUnits w)` has open kernel in
`(w.adicCompletionIntegers K)ˣ`. -/
theorem isOpen_ker_comp_adicCompletionIntegersUnitsToResidueUnits
    {K : Type*} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K))
    {G : Type*} [Group G] (χ : 𝓀[w.adicCompletion K]ˣ →* G) :
    IsOpen ((χ.comp (adicCompletionIntegersUnitsToResidueUnits w)).ker :
      Set (w.adicCompletionIntegers K)ˣ) := by
  let H_one : Subgroup (w.adicCompletionIntegers K)ˣ :=
    (adicCompletionIntegersUnitsToResidueUnits w).ker
  have hH_le : H_one ≤ (χ.comp (adicCompletionIntegersUnitsToResidueUnits w)).ker := by
    intro u hu
    rw [MonoidHom.mem_ker] at hu ⊢
    rw [MonoidHom.comp_apply, hu, map_one]
  refine Subgroup.isOpen_mono hH_le ?_
  have hset : (H_one : Set (w.adicCompletionIntegers K)ˣ) =
      (fun u : (w.adicCompletionIntegers K)ˣ ↦ (u : w.adicCompletionIntegers K) - 1) ⁻¹'
        ((IsLocalRing.maximalIdeal (w.adicCompletionIntegers K) ^ 1 :
          Ideal (w.adicCompletionIntegers K)) : Set (w.adicCompletionIntegers K)) := by
    ext u
    rw [SetLike.mem_coe, MonoidHom.mem_ker, Units.ext_iff,
      coe_adicCompletionIntegersUnitsToResidueUnits_eq_residue, Units.val_one,
      ← map_one (IsLocalRing.residue 𝒪[w.adicCompletion K]), ← sub_eq_zero, ← map_sub,
      IsLocalRing.residue_eq_zero_iff, ← pow_one (IsLocalRing.maximalIdeal _),
      w.mem_maximalIdeal_integer_pow_iff, Set.mem_preimage, SetLike.mem_coe,
      w.mem_maximalIdeal_pow_iff]
    simp
  rw [hset]
  exact (w.isOpen_maximalIdeal_pow_adicCompletionIntegers (K := K) 1).preimage
    (Units.continuous_val.sub continuous_const)

/-- **Existence of a surjective open-kernel local tame character**: if `M ≥ 1` divides
`Nat.card 𝓀[w.adicCompletion K] - 1`, there exists a residue-unit character
`χ : 𝓀[w.adicCompletion K]ˣ →* Multiplicative (ZMod M)` such that the local unit character
`φ = χ.comp (adicCompletionIntegersUnitsToResidueUnits w)` is surjective and has open kernel. -/
theorem exists_surjective_local_tame_character
    {K : Type*} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K))
    {M : ℕ} (hM : 1 ≤ M) (hdvd : M ∣ Nat.card 𝓀[w.adicCompletion K] - 1) :
    ∃ χ : 𝓀[w.adicCompletion K]ˣ →* Multiplicative (ZMod M),
      Function.Surjective (χ.comp (adicCompletionIntegersUnitsToResidueUnits w)) ∧
      IsOpen ((χ.comp (adicCompletionIntegersUnitsToResidueUnits w)).ker :
        Set (w.adicCompletionIntegers K)ˣ) := by
  have _ : Finite (𝓞 K ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  have _ : Finite 𝓀[w.adicCompletion K] :=
    Finite.of_equiv _ (w.residueFieldEquivAdicCompletion (K := K)).toEquiv
  let _ : Fintype 𝓀[w.adicCompletion K]ˣ := Fintype.ofFinite _
  have _ : NeZero M := ⟨Nat.one_le_iff_ne_zero.mp hM⟩
  have hcardU : Nat.card 𝓀[w.adicCompletion K]ˣ = Nat.card 𝓀[w.adicCompletion K] - 1 :=
    Nat.card_units 𝓀[w.adicCompletion K]
  obtain ⟨g₀, hg₀_ord⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := 𝓀[w.adicCompletion K]ˣ)
  have hg₀_top : Subgroup.zpowers g₀ = ⊤ :=
    Subgroup.eq_top_of_card_eq _ ((Nat.card_zpowers g₀).trans hg₀_ord)
  rw [hcardU] at hg₀_ord
  obtain ⟨t, ht⟩ := hdvd
  let eCyc :
      𝓀[w.adicCompletion K]ˣ ≃* Multiplicative (ZMod (Nat.card 𝓀[w.adicCompletion K]ˣ)) := by
    have _ : NeZero (Nat.card 𝓀[w.adicCompletion K]ˣ) := ⟨Nat.card_pos.ne'⟩
    have hg₀_pow : g₀ ^ Nat.card 𝓀[w.adicCompletion K]ˣ = 1 := pow_card_eq_one'
    have hsurj := zmodPowHom_surjective_of_zpowers_eq_top hg₀_pow hg₀_top
    have hbij : Function.Bijective (zmodPowHom g₀ hg₀_pow) := by
      refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, ?_⟩
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    exact (MulEquiv.ofBijective (zmodPowHom g₀ hg₀_pow) hbij).symm
  have hdvd_card : M ∣ Nat.card 𝓀[w.adicCompletion K]ˣ := hcardU ▸ ⟨t, ht⟩
  let proj :
      Multiplicative (ZMod (Nat.card 𝓀[w.adicCompletion K]ˣ)) →* Multiplicative (ZMod M) :=
    AddMonoidHom.toMultiplicative (ZMod.castHom hdvd_card (ZMod M)).toAddMonoidHom
  have hproj_surj : Function.Surjective proj := fun z ↦ by
    obtain ⟨a, ha⟩ := ZMod.castHom_surjective hdvd_card z.toAdd
    exact ⟨Multiplicative.ofAdd a, Multiplicative.toAdd.injective ha⟩
  let χ : 𝓀[w.adicCompletion K]ˣ →* Multiplicative (ZMod M) := proj.comp eCyc.toMonoidHom
  have hχ_surj : Function.Surjective χ := hproj_surj.comp eCyc.surjective
  exact ⟨χ, hχ_surj.comp (adicCompletionIntegersUnitsToResidueUnits_surjective w),
    isOpen_ker_comp_adicCompletionIntegersUnitsToResidueUnits w χ⟩

/-- **Frobenius action on residue-factored local tame characters**: if `w` is a height-one prime
of `𝓞 K` lying above `v = ratPrimePlace q hq` and `τ : K ≃ₐ[ℚ] K` satisfies
`IsArithFrobAt (𝓞 ℚ) τ w.asIdeal`, then `τ` stabilizes `w` and for any commutative group `G`, any
`χ : 𝓀[w.adicCompletion K]ˣ →* G`, and any local integral unit `u : (w.adicCompletionIntegers K)ˣ`
mapped by `τ`'s completion isomorphism `adicCompletionCongr`, we have
`χ (adicCompletionIntegersUnitsToResidueUnits w (τ_w u)) =
  (χ (adicCompletionIntegersUnitsToResidueUnits w u)) ^ q`. -/
theorem local_tame_character_stabilizer_frobenius_pow
    {K : Type*} [Field K] [NumberField K]
    {q : ℕ} (hq : q.Prime) (w : HeightOneSpectrum (𝓞 K))
    [hw_over : w.asIdeal.LiesOver (ratPrimePlace q hq).asIdeal]
    {τ : K ≃ₐ[ℚ] K} (hτ : IsArithFrobAt (𝓞 ℚ) τ w.asIdeal)
    {G : Type*} [CommGroup G] (χ : 𝓀[w.adicCompletion K]ˣ →* G)
    (u : (w.adicCompletionIntegers K)ˣ) :
    let hstab : w.asIdeal = τ • w.asIdeal :=
      (MulAction.mem_stabilizer_iff.mp hτ.mem_stabilizer).symm
    let f : w.adicCompletion K ≃+* w.adicCompletion K :=
      adicCompletionCongr w w τ.toRingEquiv (valuation_apply_eq_of_asIdeal_eq_smul τ hstab)
    let u' : (w.adicCompletionIntegers K)ˣ :=
      ⟨⟨f (u : w.adicCompletionIntegers K).val, by
          rw [mem_adicCompletionIntegers, valued_adicCompletionCongr]
          exact (mem_adicCompletionIntegers (𝓞 K) K w).mp
              (u : w.adicCompletionIntegers K).property⟩,
       ⟨f ((u⁻¹ : (w.adicCompletionIntegers K)ˣ) : w.adicCompletionIntegers K).val, by
          rw [mem_adicCompletionIntegers, valued_adicCompletionCongr]
          exact (mem_adicCompletionIntegers (𝓞 K) K w).mp
            ((u⁻¹ : (w.adicCompletionIntegers K)ˣ) : w.adicCompletionIntegers K).property⟩,
       Subtype.ext (by
          change f (u : w.adicCompletionIntegers K).val *
            f ((u⁻¹ : (w.adicCompletionIntegers K)ˣ) : w.adicCompletionIntegers K).val = 1
          rw [← map_mul, show (u : w.adicCompletionIntegers K).val *
            ((u⁻¹ : (w.adicCompletionIntegers K)ˣ) : w.adicCompletionIntegers K).val = 1 from
            congrArg Subtype.val u.mul_inv, map_one]),
       Subtype.ext (by
          change f ((u⁻¹ : (w.adicCompletionIntegers K)ˣ) : w.adicCompletionIntegers K).val *
            f (u : w.adicCompletionIntegers K).val = 1
          rw [← map_mul, show
            ((u⁻¹ : (w.adicCompletionIntegers K)ˣ) : w.adicCompletionIntegers K).val *
            (u : w.adicCompletionIntegers K).val = 1 from
            congrArg Subtype.val u.inv_mul, map_one])⟩
    χ (adicCompletionIntegersUnitsToResidueUnits w u') =
      (χ (adicCompletionIntegersUnitsToResidueUnits w u)) ^ q := by
  intro hstab f u'
  rw [← map_pow]
  congr 1
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, coe_adicCompletionIntegersUnitsToResidueUnits_eq_residue,
    coe_adicCompletionIntegersUnitsToResidueUnits_eq_residue]
  obtain ⟨a, ha⟩ := w.exists_valued_sub_le (K := K) (u : w.adicCompletionIntegers K) 1
  have ha_mem : (w.integerEquivAdicCompletionIntegers (K := K)).symm
      (u : w.adicCompletionIntegers K) -
      ⟨algebraMap (𝓞 K) (w.adicCompletion K) a, w.algebraMap_mem_integer_adicCompletion a⟩ ∈
      IsLocalRing.maximalIdeal 𝒪[w.adicCompletion K] := by
    rw [← pow_one (IsLocalRing.maximalIdeal 𝒪[w.adicCompletion K]),
      w.mem_maximalIdeal_integer_pow_iff, AddSubgroupClass.coe_sub,
      w.coe_integerEquivAdicCompletionIntegers_symm]
    exact ha
  have hres_u : IsLocalRing.residue 𝒪[w.adicCompletion K]
      ((w.integerEquivAdicCompletionIntegers (K := K)).symm (u : w.adicCompletionIntegers K)) =
      w.residueFieldEquivAdicCompletion (K := K) (Ideal.Quotient.mk w.asIdeal a) := by
    rw [w.residueFieldEquivAdicCompletion_apply_mk a, ← sub_eq_zero, ← map_sub,
      IsLocalRing.residue_eq_zero_iff]
    exact ha_mem
  have ha'_val : Valued.v ((u' : w.adicCompletionIntegers K).val -
      algebraMap (𝓞 K) (w.adicCompletion K) (τ • a)) ≤ WithZero.exp (-(1 : ℤ)) := by
    have hfa : f (algebraMap (𝓞 K) (w.adicCompletion K) a) =
        algebraMap (𝓞 K) (w.adicCompletion K) (τ • a) := by
      rw [IsScalarTower.algebraMap_apply (𝓞 K) K (w.adicCompletion K) a,
        IsScalarTower.algebraMap_apply (𝓞 K) K (w.adicCompletion K) (τ • a),
        adicCompletionCongr_algebraMap, AlgEquiv.coe_toRingEquiv,
        NumberField.algebraMap_smul_eq_apply]
    change Valued.v (f (u : w.adicCompletionIntegers K).val -
      algebraMap (𝓞 K) (w.adicCompletion K) (τ • a)) ≤ WithZero.exp (-(1 : ℤ))
    rw [← hfa, ← map_sub, valued_adicCompletionCongr]
    exact ha
  have ha'_mem : (w.integerEquivAdicCompletionIntegers (K := K)).symm
      (u' : w.adicCompletionIntegers K) -
      ⟨algebraMap (𝓞 K) (w.adicCompletion K) (τ • a),
        w.algebraMap_mem_integer_adicCompletion (τ • a)⟩ ∈
      IsLocalRing.maximalIdeal 𝒪[w.adicCompletion K] := by
    rw [← pow_one (IsLocalRing.maximalIdeal 𝒪[w.adicCompletion K]),
      w.mem_maximalIdeal_integer_pow_iff, AddSubgroupClass.coe_sub,
      w.coe_integerEquivAdicCompletionIntegers_symm]
    exact ha'_val
  have hres_u' : IsLocalRing.residue 𝒪[w.adicCompletion K]
      ((w.integerEquivAdicCompletionIntegers (K := K)).symm (u' : w.adicCompletionIntegers K)) =
      w.residueFieldEquivAdicCompletion (K := K) (Ideal.Quotient.mk w.asIdeal (τ • a)) := by
    rw [w.residueFieldEquivAdicCompletion_apply_mk (τ • a), ← sub_eq_zero, ← map_sub,
      IsLocalRing.residue_eq_zero_iff]
    exact ha'_mem
  rw [hres_u', hres_u, ← map_pow]
  congr 1
  have hcard_rat : Nat.card (𝓞 ℚ ⧸ w.asIdeal.under (𝓞 ℚ)) = q := by
    rw [← hw_over.over, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
    exact absNorm_ratPrimePlace q hq
  have hfrob_a : τ • a - a ^ q ∈ w.asIdeal := by
    rw [← hcard_rat]
    exact hτ a
  rw [← map_pow, Ideal.Quotient.eq]
  exact hfrob_a

end LocalTameCharacters

end TauCeti.Algebra.SchacherSonnProof
