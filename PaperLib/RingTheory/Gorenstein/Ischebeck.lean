module

public import Mathlib.CategoryTheory.Abelian.Injective.Dimension
public import TauCeti.RingTheory.Depth.Basic

import PaperLib.RingTheory.Depth.Bass
import TauCeti.Algebra.Homology.Ext.Presentation

/-!
# Bass Residue-Field Detection and Ischebeck's $\mathrm{Ext}$ Formula

For finitely generated modules `M` and `E` over a commutative Noetherian local ring `(R, 𝔪)`, this
module establishes contravariant `Ext` congruence and dimension-shifting helpers, regular-element
Nakayama `Ext` descent, Bass's residue-field criterion for bounded injective dimension, and
Ischebeck's $\mathrm{Ext}$ vanishing and nonvanishing formula.

## Main declarations

- `ModuleCat.ext_subsingleton_congr`, `ModuleCat.ext_succ_subsingleton_iff_of_projective`:
  isomorphism invariance and projective dimension shifting for `Ext` vanishing in `ModuleCat`.
- `ModuleCat.subsingleton_ext_of_isSMulRegular_of_subsingleton_quot`,
  `ModuleCat.subsingleton_ext_quotient_prime_of_ne_maximalIdeal`: Nakayama `Ext` descent along
  `M`-regular elements and prime-quotient `Ext` vanishing away from the maximal ideal.
- `ModuleCat.hasInjectiveDimensionLT_of_subsingleton_ext_residue`,
  `ModuleCat.nontrivial_ext_residue_of_injectiveDimension_eq`,
  `ModuleCat.hasInjectiveDimensionLE_iff_forall_gt_subsingleton_ext_quotient_maximalIdeal`:
  Bass's residue-field detection of injective dimension.
- `ModuleCat.le_of_depth_eq_of_injectiveDimension_eq`, `ModuleCat.subsingleton_ext_of_depth_eq`,
  `ModuleCat.nontrivial_ext_of_depth_eq`, `ModuleCat.ischebeck_ext_formula`: Ischebeck's depth
  bound and sharp $\mathrm{Ext}$ vanishing/nonvanishing threshold `n - t`.
-/

public section

universe u v

section ExtCongrAndShift

open CategoryTheory Abelian

/-- Vanishing of `Ext` in `ModuleCat` is invariant under isomorphisms in both arguments. -/
theorem ModuleCat.ext_subsingleton_congr {R : Type u} [Ring R] [Small.{v} R]
    {X₁ X₂ Y₁ Y₂ : ModuleCat.{v} R} (eX : X₁ ≅ X₂) (eY : Y₁ ≅ Y₂) (n : ℕ) :
    Subsingleton (Ext X₁ Y₁ n) ↔ Subsingleton (Ext X₂ Y₂ n) :=
  (TauCeti.extAddEquivOfIso eX eY n).toEquiv.subsingleton_congr

/-- Contravariant `Ext` dimension shifting along `0 → K → P → M → 0` with `P` projective. -/
theorem ModuleCat.ext_succ_subsingleton_iff_of_projective {A : Type u} [Ring A] [Small.{v} A]
    {T : ShortComplex (ModuleCat.{v} A)} (hT : T.ShortExact) [Projective T.X₂]
    (E : ModuleCat.{v} A) (m : ℕ) :
    Subsingleton (Ext T.X₁ E (m + 1)) ↔ Subsingleton (Ext T.X₃ E (m + 2)) :=
  (Equiv.ofBijective _ (TauCeti.precomp_extClass_bijective hT E m)).subsingleton_congr

end ExtCongrAndShift

section IschebeckFormula

open CategoryTheory Abelian IsLocalRing Pointwise

section LocalNoetherian

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

/-- Regular-element Nakayama `Ext` descent: if `x ∈ maximalIdeal R` is `M`-regular on finite `M`,
`E` is finite, and `Ext (QuotSMulTop x M) E (j + 1)` vanishes, then `Ext M E j` vanishes. -/
theorem ModuleCat.subsingleton_ext_of_isSMulRegular_of_subsingleton_quot
    {M E : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup E] [Module R E] [Module.Finite R E] {x : R} (hx : x ∈ maximalIdeal R)
    (hreg : IsSMulRegular M x) (j : ℕ)
    (hquot : Subsingleton (Ext (ModuleCat.of R (QuotSMulTop x M)) (ModuleCat.of R E) (j + 1))) :
    Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R E) j) := by
  have hS := IsSMulRegular.smulShortComplex_shortExact (M := ModuleCat.of R M) hreg
  by_contra! hntr
  apply Submodule.top_ne_pointwise_smul_of_mem_jacobson_annihilator
    ((maximalIdeal_le_jacobson (Module.annihilator R (Ext (ModuleCat.of R M) (ModuleCat.of R E) j)))
      hx)
  rw [eq_comm, eq_top_iff]
  intro y _
  obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₁ hS (ModuleCat.of R E) y (add_comm 1 j)
    (@Subsingleton.elim _ hquot _ _)
  let z' : Ext (ModuleCat.of R M) (ModuleCat.of R E) j := z
  have hz' : (Ext.mk₀ (x • 𝟙 (ModuleCat.of R M))).comp z' (zero_add j) = y := hz
  rw [Ext.mk₀_smul, Ext.smul_comp, Ext.mk₀_id_comp] at hz'
  exact hz' ▸ Submodule.smul_mem_pointwise_smul z' x ⊤ Submodule.mem_top

/-- Over a Noetherian local ring `R`, if `E` is finite with injective dimension `≤ n` and
`p ≠ maximalIdeal R` is prime, then `Ext (R ⧸ p) E n` vanishes. -/
theorem ModuleCat.subsingleton_ext_quotient_prime_of_ne_maximalIdeal
    (E : Type u) [AddCommGroup E] [Module R E] [Module.Finite R E] (n : ℕ)
    [HasInjectiveDimensionLE (ModuleCat.of R E) n] {p : Ideal R} [hp : p.IsPrime]
    (hp_ne : p ≠ maximalIdeal R) :
    Subsingleton (Ext (ModuleCat.of R (R ⧸ p)) (ModuleCat.of R E) n) := by
  obtain ⟨y, hxm, hyp⟩ :=
    exists_mem_notMem_of_lt (lt_of_le_of_ne (le_maximalIdeal hp.ne_top) hp_ne)
  have hreg : IsSMulRegular (R ⧸ p) y := fun a b hab ↦ by
    obtain ⟨ra, rfl⟩ := Submodule.Quotient.mk_surjective p a
    obtain ⟨rb, rfl⟩ := Submodule.Quotient.mk_surjective p b
    exact (Submodule.Quotient.eq p).mpr
      ((hp.mem_or_mem (mul_sub y ra rb ▸ (Submodule.Quotient.eq p).mp hab)).resolve_left hyp)
  exact ModuleCat.subsingleton_ext_of_isSMulRegular_of_subsingleton_quot hxm hreg n
    (HasInjectiveDimensionLT.subsingleton (ModuleCat.of R E) (n + 1) (n + 1) le_rfl _)

/-- Residue-field criterion for injective dimension: over a Noetherian local ring `R`, finite `E`
has injective dimension `≤ n` iff `Ext (R ⧸ maximalIdeal R) E j` vanishes for all `j > n`. -/
theorem ModuleCat.hasInjectiveDimensionLE_iff_forall_gt_subsingleton_ext_quotient_maximalIdeal
    (E : Type u) [AddCommGroup E] [Module R E] [Module.Finite R E] (n : ℕ) :
    HasInjectiveDimensionLE (ModuleCat.of R E) n ↔
      ∀ j > n, Subsingleton (Ext (ModuleCat.of R (R ⧸ maximalIdeal R)) (ModuleCat.of R E) j) := by
  rw [IsLocalRing.hasInjectiveDimensionLE_iff_forall_bassNumber_eq_zero]
  refine forall₂_congr fun j _ ↦ (IsLocalRing.bassNumber_eq_zero_iff j (ModuleCat.of R E)).trans ?_
  exact ModuleCat.ext_subsingleton_congr
    (Shrink.linearEquiv R (R ⧸ maximalIdeal R)).toModuleIso (Iso.refl _) j

/-- Bass's residue-field detection: if `E` is finite with injective dimension `≤ n` and
`Ext (R ⧸ maximalIdeal R) E n` vanishes, then `E` has injective dimension `< n`. -/
theorem ModuleCat.hasInjectiveDimensionLT_of_subsingleton_ext_residue
    (E : Type u) [AddCommGroup E] [Module R E] [Module.Finite R E] (n : ℕ)
    [HasInjectiveDimensionLE (ModuleCat.of R E) n]
    (hres : Subsingleton (Ext (ModuleCat.of R (R ⧸ maximalIdeal R)) (ModuleCat.of R E) n)) :
    HasInjectiveDimensionLT (ModuleCat.of R E) n := by
  cases n with
  | zero =>
    refine (hasInjectiveDimensionLT_zero_iff_isZero _).mpr ((injectiveDimension_eq_bot_iff _).mp
      (le_bot_iff.mp ?_))
    rw [IsLocalRing.injectiveDimension_eq_sSup_bassNumber_ne_zero]
    refine sSup_le fun _ ⟨i, hi, _⟩ ↦ (hi ?_).elim
    cases i with
    | zero =>
      exact (IsLocalRing.bassNumber_eq_zero_iff 0 (ModuleCat.of R E)).mpr
        ((ModuleCat.ext_subsingleton_congr
          (Shrink.linearEquiv R (R ⧸ maximalIdeal R)).toModuleIso (Iso.refl _) 0).mpr hres)
    | succ k =>
      exact (IsLocalRing.hasInjectiveDimensionLE_iff_forall_bassNumber_eq_zero _ 0).mp
        inferInstance (k + 1) (Nat.succ_pos k)
  | succ m =>
    exact (ModuleCat.hasInjectiveDimensionLE_iff_forall_gt_subsingleton_ext_quotient_maximalIdeal
      E m).mpr fun j hj ↦ if hjn : j = m + 1 then hjn ▸ hres else
        HasInjectiveDimensionLT.subsingleton (ModuleCat.of R E) (m + 2) j (by omega) _

/-- If a finite module `E` over a Noetherian local ring `R` has `injectiveDimension E = n`, then
`Ext (R ⧸ maximalIdeal R) E n` is nontrivial. -/
theorem ModuleCat.nontrivial_ext_residue_of_injectiveDimension_eq
    {E : Type u} [AddCommGroup E] [Module R E] [Module.Finite R E] {n : ℕ}
    (hinj : injectiveDimension (ModuleCat.of R E) = (n : WithBot ℕ∞)) :
    Nontrivial (Ext (ModuleCat.of R (R ⧸ maximalIdeal R)) (ModuleCat.of R E) n) :=
  (TauCeti.extAddEquivOfIso (Shrink.linearEquiv R (R ⧸ maximalIdeal R)).toModuleIso
    (Iso.refl _) n).toEquiv.nontrivial_congr.mp
    ((IsLocalRing.bassNumber_ne_zero_iff n (ModuleCat.of R E)).mp
      (IsLocalRing.bassNumber_ne_zero_of_injectiveDimension_eq_natCast (ModuleCat.of R E) hinj))

section FinitePair

variable {M E : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
  [AddCommGroup E] [Module R E] [Module.Finite R E]

/-- Ischebeck's depth bound: if `E` is finite of injective dimension `n : ℕ` and `M` is finite of
depth `t : ℕ`, then `t ≤ n`. -/
theorem ModuleCat.le_of_depth_eq_of_injectiveDimension_eq {n t : ℕ}
    (hinj : injectiveDimension (ModuleCat.of R E) = (n : WithBot ℕ∞))
    (hdepth : IsLocalRing.depth (ModuleCat.of R M) = (t : ℕ∞)) : t ≤ n :=
  IsLocalRing.depth_le_of_injectiveDimension_eq_natCast (ModuleCat.of R E) (ModuleCat.of R M)
    hinj hdepth

/-- Ischebeck's `Ext` vanishing: if `E` is finite of injective dimension `n : ℕ` and `M` is finite
of depth `t : ℕ`, then `Ext M E i` vanishes for all `i > n - t`. -/
theorem ModuleCat.subsingleton_ext_of_depth_eq {n t : ℕ}
    (hinj : injectiveDimension (ModuleCat.of R E) = (n : WithBot ℕ∞))
    (hdepth : IsLocalRing.depth (ModuleCat.of R M) = (t : ℕ∞)) {i : ℕ} (hi : i > n - t) :
    Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R E) i) :=
  IsLocalRing.subsingleton_ext_of_gt_sub_of_injectiveDimension_eq (ModuleCat.of R E)
    (ModuleCat.of R M) hinj hdepth hi

/-- Ischebeck's `Ext` nonvanishing: if `E` is finite of injective dimension `n : ℕ` and `M` is
finite of depth `t : ℕ`, then `Ext M E (n - t)` is nontrivial. -/
theorem ModuleCat.nontrivial_ext_of_depth_eq {n t : ℕ}
    (hinj : injectiveDimension (ModuleCat.of R E) = (n : WithBot ℕ∞))
    (hdepth : IsLocalRing.depth (ModuleCat.of R M) = (t : ℕ∞)) :
    Nontrivial (Ext (ModuleCat.of R M) (ModuleCat.of R E) (n - t)) :=
  IsLocalRing.nontrivial_ext_sub_of_injectiveDimension_eq (ModuleCat.of R E) (ModuleCat.of R M)
    hinj hdepth

/-- **Ischebeck's $\mathrm{Ext}$ formula**: when `E` is finite with `injectiveDimension E = n` and
finite `M` has `IsLocalRing.depth M = t`, one has `t ≤ n`, `Ext M E i = 0` for `i > n - t`, and
`Ext M E (n - t) ≠ 0`. -/
theorem ModuleCat.ischebeck_ext_formula {n t : ℕ}
    (hinj : injectiveDimension (ModuleCat.of R E) = (n : WithBot ℕ∞))
    (hdepth : IsLocalRing.depth (ModuleCat.of R M) = (t : ℕ∞)) :
    t ≤ n ∧ (∀ i > n - t, Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R E) i)) ∧
      Nontrivial (Ext (ModuleCat.of R M) (ModuleCat.of R E) (n - t)) :=
  IsLocalRing.ischebeck (ModuleCat.of R E) (ModuleCat.of R M) hinj hdepth

end FinitePair

end LocalNoetherian

end IschebeckFormula
